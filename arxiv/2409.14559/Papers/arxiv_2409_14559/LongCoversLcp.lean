module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Radoszewski, Wiktor Zuba, "Computing
   String Covers in Sublinear Time", arXiv:2409.14559, https://arxiv.org/abs/2409.14559, DOI:
   https://doi.org/10.1007/978-3-031-72200-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_14559.LongCoversTables
public import Papers.arxiv_2409_14559.LinearZ
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith


/-!
# Packed LCP Extension (`arXiv:2409.14559`)

This module implements sublinear-time LCP extension on a `b`-bit packed text `T` of length `n`
using the Four-Russians `firstDiff` table (`LongCoversTables`) for chunk length `c`:
`packedLcpExtendProg` extends an existing match length `k0` at position `i` (`i + k0 ≤ n`) to
`k0 + lcp (T.drop k0) (T.drop (i + k0))` in `O(1 + dist / c)` Word RAM time by comparing
`c`-symbol packed chunks with `readBlockProg` and `firstDiff`.

## Main definitions

* `Papers.arxiv_2409_14559.packedLcpDist`: pure character-by-character extension length on packed
  memory `mem`.
* `Papers.arxiv_2409_14559.packedLcpExtendProg`: `O(1 + dist / c)` packed LCP extension.

## Main results

* `Papers.arxiv_2409_14559.packedLcpExtendProg_spec`, `realizes_packedLcpExtendProg`: exact
  extension correctness and uniform `Realizes .exact` (`¬ReadsWidth`) certificate.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Pure Packed-LCP and Short-Chunk Helpers -/

/-- Extension length `lcp (T_mem[k0..n)) (T_mem[i+k0..n))` computed directly on packed memory. -/
@[expose] def packedLcpDist (base b w n i k0 : ℕ) (mem : ℕ → ℕ) : ℕ :=
  arrLcpAux (fun j ↦ readPacked base b w mem j) n i (n - (i + k0)) k0

private theorem readBitSlice_lt_pow (base wOff bOff kb w : ℕ) (mem : ℕ → ℕ) :
    readBitSlice base wOff bOff kb w mem < 2 ^ kb := by
  unfold readBitSlice; dsimp only
  set k₀ := min kb (w - bOff)
  set k₁ := kb - k₀
  have hlo : (mem (base + wOff) >>> bOff) &&& (2 ^ k₀ - 1) < 2 ^ kb :=
    (Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos k₀) one_pos)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.min_le_left _ _))
  have hhi : ((mem (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1)) <<< k₀ < 2 ^ kb := by
    rw [Nat.shiftLeft_eq]
    have h1 : (mem (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1) < 2 ^ k₁ :=
      Nat.and_le_right.trans_lt (Nat.sub_lt (Nat.two_pow_pos k₁) one_pos)
    calc ((mem (base + wOff + 1) >>> 0) &&& (2 ^ k₁ - 1)) * 2 ^ k₀
        < 2 ^ k₁ * 2 ^ k₀ := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos k₀)
      _ = 2 ^ (k₁ + k₀) := (Nat.pow_add 2 k₁ k₀).symm
      _ = 2 ^ kb := by congr 1; exact Nat.sub_add_cancel (Nat.min_le_left _ _)
  exact Nat.xor_lt_two_pow hlo hhi

private theorem readPacked_lt_pow (base b w : ℕ) (mem : ℕ → ℕ) (j : ℕ) :
    readPacked base b w mem j < 2 ^ b :=
  readBitSlice_lt_pow base (wordOffset b w j) (bitOffset b w j) b w mem

private theorem packFactor_append_replicate_zero (b : ℕ) (S : List ℕ) (k : ℕ) :
    packFactor b (S ++ List.replicate k 0) = packFactor b S := by
  induction S with
  | nil =>
    simp only [List.nil_append, packFactor_nil]
    induction k with
    | zero => rfl
    | succ k ihk => simp [List.replicate_succ, packFactor_cons, ihk]
  | cons a tl ih =>
    simp [List.cons_append, packFactor_cons, ih]

/-- For equal-length factors `S₁, S₂` of length `rem ≤ c`, clamping `firstNonzeroChunk b c` of
their XOR to `rem` yields the exact `lcp S₁ S₂`. -/
theorem firstNonzeroChunk_xor_short_lcp {b c rem : ℕ} (hb : 0 < b) (hrc : rem ≤ c)
    {S₁ S₂ : List ℕ} (h1 : S₁.length = rem) (h2 : S₂.length = rem)
    (hS₁ : ∀ a ∈ S₁, a < 2 ^ b) (hS₂ : ∀ a ∈ S₂, a < 2 ^ b) :
    min (firstNonzeroChunk b c (packFactor b S₁ ^^^ packFactor b S₂)) rem = lcp S₁ S₂ := by
  set S₁' := S₁ ++ List.replicate (c - rem) 0
  set S₂' := S₂ ++ List.replicate (c - rem) 0
  have h1' : S₁'.length = c := by simp [S₁', h1]; omega
  have h2' : S₂'.length = c := by simp [S₂', h2]; omega
  have hS₁' : ∀ a ∈ S₁', a < 2 ^ b := fun a ha ↦ by
    rcases List.mem_append.mp ha with h | h
    · exact hS₁ a h
    · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos b
  have hS₂' : ∀ a ∈ S₂', a < 2 ^ b := fun a ha ↦ by
    rcases List.mem_append.mp ha with h | h
    · exact hS₂ a h
    · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos b
  have hp1 : packFactor b S₁' = packFactor b S₁ := packFactor_append_replicate_zero b S₁ (c - rem)
  have hp2 : packFactor b S₂' = packFactor b S₂ := packFactor_append_replicate_zero b S₂ (c - rem)
  rw [← hp1, ← hp2, firstNonzeroChunk_xor_eq_lcp hb h1' h2' hS₁' hS₂']
  symm; rw [lcp_eq_iff]
  have hsp := (lcp_eq_iff (X := S₁') (Y := S₂') (k := lcp S₁' S₂')).mp rfl
  refine ⟨by omega, by omega, ?_, ?_⟩
  · refine List.ext_getElem (by simp; omega) fun u hu1 _ ↦ ?_
    simp only [List.length_take, lt_min_iff] at hu1
    have hu_lt : u < lcp S₁' S₂' := hu1.1.1
    have hu_r : u < rem := hu1.1.2
    have heq := congrArg (fun L ↦ L[u]?) hsp.2.2.1
    simp only [List.getElem?_take, hu_lt, ↓reduceIte, S₁', S₂',
      List.getElem?_append_left (show u < S₁.length by omega),
      List.getElem?_append_left (show u < S₂.length by omega),
      List.getElem?_eq_getElem (show u < S₁.length by omega),
      List.getElem?_eq_getElem (show u < S₂.length by omega), Option.some.injEq] at heq
    simp only [List.getElem_take]
    exact heq
  · intro hX hY
    have hlt_r : lcp S₁' S₂' < rem := by omega
    have hne := hsp.2.2.2 (by omega) (by omega)
    simp only [S₁', S₂', List.getElem_append_left (show lcp S₁' S₂' < S₁.length by omega),
      List.getElem_append_left (show lcp S₁' S₂' < S₂.length by omega)] at hne
    simpa [Nat.min_eq_left hlt_r.le] using hne

private theorem arrLcpAux_chunk_eq {f : ℕ → ℕ} {n i k len : ℕ}
    (hik : i + k + len ≤ n) :
    let S₁ := List.ofFn fun u : Fin len ↦ f (k + u.val)
    let S₂ := List.ofFn fun u : Fin len ↦ f (i + k + u.val)
    let d := lcp S₁ S₂
    (d = len → arrLcpAux f n i (n - (i + k)) k = len + arrLcpAux f n i (n - (i + (k + len)))
      (k + len)) ∧
    (d < len → arrLcpAux f n i (n - (i + k)) k = d) := by
  dsimp only
  set S₁ := List.ofFn fun u : Fin len ↦ f (k + u.val)
  set S₂ := List.ofFn fun u : Fin len ↦ f (i + k + u.val)
  set d := lcp S₁ S₂
  have hd_sp := (lcp_eq_iff (X := S₁) (Y := S₂) (k := d)).mp rfl
  simp only [S₁, S₂, List.length_ofFn] at hd_sp
  have hmatch : ∀ u < d, f (k + u) = f (i + k + u) := fun u hu ↦ by
    have heq := congrArg (fun L ↦ L[u]?) hd_sp.2.2.1
    simp only [List.getElem?_take, hu, ↓reduceIte,
      List.getElem?_ofFn, show u < len by omega, ↓reduceDIte, Option.some.injEq] at heq
    exact heq
  have hstep : ∀ t, t ≤ d →
      arrLcpAux f n i (n - (i + k)) k = t + arrLcpAux f n i (n - (i + (k + t))) (k + t) := by
    intro t; induction t with
    | zero => intro _; simp
    | succ t iht =>
      intro ht
      rw [iht (by omega)]
      have hfuel_pos : n - (i + (k + t)) = (n - (i + (k + (t + 1)))) + 1 := by omega
      rw [hfuel_pos]
      have hmt := hmatch t (by omega)
      have hidx : i + (k + t) = i + k + t := by omega
      rw [arrLcpAux_succ_of_eq (by omega) (by rwa [hidx])]
      have hkt : k + t + 1 = k + (t + 1) := by omega
      rw [hkt]; omega
  refine ⟨fun hdl ↦ hstep len (by omega), fun hdl ↦ ?_⟩
  rw [hstep d le_rfl]
  have hne := hd_sp.2.2.2 hdl hdl
  simp only [S₁, S₂, List.getElem_ofFn] at hne
  have hfuel_pos : n - (i + (k + d)) = (n - (i + (k + d)) - 1) + 1 := by omega
  rw [hfuel_pos]
  have hidx : i + (k + d) = i + k + d := by omega
  rw [arrLcpAux_succ_of_ne (by rwa [hidx])]
  omega

/-! ## 1. `packedLcpExtendProg` (`O(1 + dist / c)` Packed LCP Extension) -/

/-- One `c`-symbol chunk step of `packedLcpExtendProg`. -/
@[expose] def packedLcpStep
    (p : ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (((((base, n), (b, w)), (c, fdTbl)), i), (k, _cont)) := p
  if i + k + c ≤ n then do
    let x ← readBlockProg (((base, k), (b, w)), c * b)
    let y ← readBlockProg (((base, i + k), (b, w)), c * b)
    let d ← Memory.read (fdTbl + (x ^^^ y))
    if d = c then pure (k + c, 1)
    else pure (k + d, 0)
  else if i + k < n then do
    let rem := n - (i + k)
    let x ← readBlockProg (((base, k), (b, w)), rem * b)
    let y ← readBlockProg (((base, i + k), (b, w)), rem * b)
    let d ← Memory.read (fdTbl + (x ^^^ y))
    if d < rem then pure (k + d, 0)
    else pure (k + rem, 0)
  else pure (k, 0)

/-- Extends a prefix match from offset `k0` at position `i` (`i + k0 ≤ n`) using `c`-symbol chunks
and the `firstDiff` table `fdTbl`, returning `k0 + lcp (T[k0..n)) (T[i+k0..n))` in `O(1 + dist/c)`
time. -/
@[expose] def packedLcpExtendProg
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let ((((base, n), (b, w)), (c, fdTbl)), (i, k0)) := d
  do
    let res ← boundedWhile
      (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
      packedLcpStep ((((base, n), (b, w)), (c, fdTbl)), i) (n / c + 2) (k0, 1)
    pure res.1

private theorem packedLcpLoop_spec {w base n b c fdTbl i : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) :
    ∀ fuel k, i + k ≤ n → (n - (i + k)) / c + 1 ≤ fuel →
      let p := boundedWhile
        (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
        packedLcpStep ((((base, n), (b, w)), (c, fdTbl)), i) fuel (k, 1)
      let dist := packedLcpDist base b w n i k s.mem
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 5 * (dist / c + 1) ∧
      (Memory.spec 0).clientState s p = s ∧
      ((Memory.spec 0).clientResult s p).1 = k + dist ∧
      whileWork (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
        packedLcpStep (fun _ _ ↦ 0) ((((base, n), (b, w)), (c, fdTbl)), i) fuel (k, 1) s =
        dist / c + 1 := by
  set f := fun j ↦ readPacked base b w s.mem j
  set T_m := List.ofFn fun j : Fin n ↦ f j.val
  have hTm_len : T_m.length = n := List.length_ofFn
  have hTm_lt : ∀ a ∈ T_m, a < 2 ^ b := fun a ha ↦ by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    simp only [T_m, List.getElem_ofFn]; exact readPacked_lt_pow base b w s.mem j
  have hTm_read : ∀ j (hj : j < T_m.length),
      readPacked base b w s.mem j = T_m[j]'hj := fun j hj ↦ by
    simp [T_m, f]
  have hsub_ofFn : ∀ pos len, pos + len ≤ n →
      subword T_m pos (pos + len) = List.ofFn (fun u : Fin len ↦ f (pos + u.val)) :=
    fun pos len h ↦ by
    apply List.ext_getElem
    · rw [length_subword_of_le (by omega), List.length_ofFn]; omega
    · intro u hu1 hu2
      rw [getElem_subword hu1, List.getElem_ofFn]
      simp
  have hchunk_eval : ∀ k len, 1 ≤ len → len ≤ c → i + k + len ≤ n →
      let x := (Memory.spec 0).clientResult s (readBlockProg (((base, k), (b, w)), len * b))
      let y := (Memory.spec 0).clientResult s (readBlockProg (((base, i + k), (b, w)), len * b))
      x ^^^ y < 2 ^ (c * b) ∧
      min (s.mem (fdTbl + (x ^^^ y))) len =
        lcp (List.ofFn fun u : Fin len ↦ f (k + u.val))
          (List.ofFn fun u : Fin len ↦ f (i + k + u.val)) ∧
      s.mem (fdTbl + (x ^^^ y)) ≤ c := by
    intro k len hlen1 hlenc hik
    dsimp only
    have hlb : len * b ≤ c * b := Nat.mul_le_mul_right b hlenc
    have hx_eq : (Memory.spec 0).clientResult s (readBlockProg (((base, k), (b, w)), len * b)) =
        packFactor b (List.ofFn fun u : Fin len ↦ f (k + u.val)) := by
      rw [clientResult_readBlockProg,
        readBitSlice_eq_packFactor hb (by omega) (by omega) (by omega) hTm_lt hTm_read,
        hsub_ofFn k len (by omega)]
    have hy_eq : (Memory.spec 0).clientResult s (readBlockProg (((base, i + k), (b, w)), len * b)) =
        packFactor b (List.ofFn fun u : Fin len ↦ f (i + k + u.val)) := by
      rw [clientResult_readBlockProg,
        readBitSlice_eq_packFactor hb (by omega) (by omega) (by omega) hTm_lt hTm_read,
        hsub_ofFn (i + k) len (by omega)]
    have hS1 : ∀ a ∈ List.ofFn (fun u : Fin len ↦ f (k + u.val)), a < 2 ^ b := fun a ha ↦ by
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha; simp only [List.getElem_ofFn]
      exact readPacked_lt_pow base b w s.mem _
    have hS2 : ∀ a ∈ List.ofFn (fun u : Fin len ↦ f (i + k + u.val)), a < 2 ^ b := fun a ha ↦ by
      obtain ⟨u, hu, rfl⟩ := List.getElem_of_mem ha; simp only [List.getElem_ofFn]
      exact readPacked_lt_pow base b w s.mem _
    have hx_lt : packFactor b (List.ofFn fun u : Fin len ↦ f (k + u.val)) < 2 ^ (c * b) := by
      have h1 := packFactor_lt hS1; rw [List.length_ofFn] at h1
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) hlb)
    have hy_lt : packFactor b (List.ofFn fun u : Fin len ↦ f (i + k + u.val)) < 2 ^ (c * b) := by
      have h1 := packFactor_lt hS2; rw [List.length_ofFn] at h1
      exact h1.trans_le (Nat.pow_le_pow_right (by decide) hlb)
    have hxor_lt : packFactor b (List.ofFn fun u : Fin len ↦ f (k + u.val)) ^^^
        packFactor b (List.ofFn fun u : Fin len ↦ f (i + k + u.val)) < 2 ^ (c * b) :=
      Nat.xor_lt_two_pow hx_lt hy_lt
    rw [hx_eq, hy_eq, hfd _ hxor_lt]
    exact ⟨hxor_lt,
      firstNonzeroChunk_xor_short_lcp hb hlenc List.length_ofFn List.length_ofFn hS1 hS2,
      (firstNonzeroChunk_spec).1⟩
  intro fuel; induction fuel with
  | zero => intro k _ hfuel; exact absurd hfuel (Nat.not_succ_le_zero _)
  | succ fuel ih =>
    intro k hik hfuel
    dsimp only
    have hstop : ∀ v, (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
          (boundedWhile (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
            packedLcpStep ((((base, n), (b, w)), (c, fdTbl)), i) fuel (v, 0))) ∧
        memoryCost (boundedWhile
          (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          packedLcpStep ((((base, n), (b, w)), (c, fdTbl)), i) fuel (v, 0)) s = 0 ∧
        (Memory.spec 0).clientState s (boundedWhile
          (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          packedLcpStep ((((base, n), (b, w)), (c, fdTbl)), i) fuel (v, 0)) = s ∧
        (Memory.spec 0).clientResult s (boundedWhile
          (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          packedLcpStep ((((base, n), (b, w)), (c, fdTbl)), i) fuel (v, 0)) = (v, 0) ∧
        whileWork (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          packedLcpStep (fun _ _ ↦ 0) ((((base, n), (b, w)), (c, fdTbl)), i) fuel (v, 0) s = 0 := by
      intro v; cases fuel with
      | zero =>
        exact ⟨validHistory_pure w s _, memoryCost_pure _ s,
          by rw [boundedWhile, StateTransitionSpec.clientState_pure],
          by rw [boundedWhile, StateTransitionSpec.clientResult_pure], rfl⟩
      | succ fuel' =>
        simp only [boundedWhile, whileWork, lt_self_iff_false, ↓reduceIte]
        exact ⟨validHistory_pure w s _, memoryCost_pure _ s,
          by rw [StateTransitionSpec.clientState_pure],
          by rw [StateTransitionSpec.clientResult_pure], trivial⟩
    simp only [boundedWhile, whileWork, Nat.zero_lt_one, ↓reduceIte]
    by_cases hfull : i + k + c ≤ n
    · obtain ⟨hxor_lt, hmin_eq, hd_le⟩ := hchunk_eval k c hc le_rfl hfull
      set x := (Memory.spec 0).clientResult s (readBlockProg (((base, k), (b, w)), c * b))
      set y := (Memory.spec 0).clientResult s (readBlockProg (((base, i + k), (b, w)), c * b))
      set d := s.mem (fdTbl + (x ^^^ y))
      have hd_eq : d = lcp (List.ofFn fun u : Fin c ↦ f (k + u.val))
          (List.ofFn fun u : Fin c ↦ f (i + k + u.val)) := by
        simpa [Nat.min_eq_left hd_le] using hmin_eq
      have hce := arrLcpAux_chunk_eq (f := f) (n := n) (i := i) (k := k) (len := c) hfull
      have hst_hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
          (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1)))) := by
        unfold packedLcpStep; dsimp only; simp only [hfull, ↓reduceIte]
        refine validHistory_bind_step (validHistory_readBlockProg (N := n) (by omega)
          (by omega) hpack) ?_
        rw [clientState_readBlockProg]
        refine validHistory_bind_step (validHistory_readBlockProg (N := n) (by omega)
          (by omega) hpack) ?_
        rw [clientState_readBlockProg]
        have hxy : x ^^^ y < 2 ^ (c * b) := hxor_lt
        refine validHistory_read_bind (by change fdTbl + (x ^^^ y) < s.frontier; omega) ?_
        split_ifs <;> exact validHistory_pure w _ _
      have hst_cost : memoryCost (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1)))
          s ≤ 5 := by
        unfold packedLcpStep; dsimp only; simp only [hfull, ↓reduceIte]
        rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
          memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs <;> rw [memoryCost_pure]
      have hst_st : (Memory.spec 0).clientState s
          (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1))) = s := by
        unfold packedLcpStep; dsimp only; simp only [hfull, ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
          StateTransitionSpec.clientState_bind, clientState_readBlockProg,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
        split_ifs <;> rw [StateTransitionSpec.clientState_pure]
      have hst_res : (Memory.spec 0).clientResult s
          (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1))) =
          if d = c then (k + c, 1) else (k + d, 0) := by
        unfold packedLcpStep; dsimp only; simp only [hfull, ↓reduceIte]
        rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
          StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
      by_cases hdc : d = c
      · have hdist_rec : packedLcpDist base b w n i k s.mem =
            c + packedLcpDist base b w n i (k + c) s.mem := by
          unfold packedLcpDist; exact hce.1 (hd_eq.symm.trans hdc)
        have hdiv_rec : packedLcpDist base b w n i k s.mem / c =
            packedLcpDist base b w n i (k + c) s.mem / c + 1 := by
          rw [hdist_rec, Nat.add_comm c, Nat.add_div_right _ hc]
        have hrem_div : (n - (i + (k + c))) / c + 1 ≤ fuel := by
          have hsub : n - (i + k) = (n - (i + (k + c))) + c := by omega
          rw [hsub, Nat.add_div_right _ hc] at hfuel; omega
        have ih' := ih (k + c) (by omega) hrem_div
        rw [hst_st, hst_res]; simp only [hdc, ↓reduceIte]
        refine ⟨validHistory_bind_step hst_hv
            (by rw [hst_st, hst_res]; simp only [hdc, ↓reduceIte]; exact ih'.1),
          by rw [memoryCost_bind', hst_st, hst_res]; simp only [hdc, ↓reduceIte]
             have c2 := ih'.2.1; rw [hdiv_rec]; omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte]; exact ih'.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte, ih'.2.2.2.1, hdist_rec]; omega,
          by rw [ih'.2.2.2.2, hdiv_rec]; omega⟩
      · have hdist_eq : packedLcpDist base b w n i k s.mem = d := by
          unfold packedLcpDist; exact (hce.2 (by omega)).trans hd_eq.symm
        have hdiv0 : packedLcpDist base b w n i k s.mem / c = 0 :=
          Nat.div_eq_of_lt (by omega)
        have hs0 := hstop (k + d)
        rw [hst_st, hst_res]; simp only [hdc, ↓reduceIte]
        refine ⟨validHistory_bind_step hst_hv
            (by rw [hst_st, hst_res]; simp only [hdc, ↓reduceIte]; exact hs0.1),
          by rw [memoryCost_bind', hst_st, hst_res]; simp only [hdc, ↓reduceIte]
             rw [hs0.2.1, hdiv0]; omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res]
             simp only [hdc, ↓reduceIte, hs0.2.2.2.1, hdist_eq],
          by rw [hs0.2.2.2.2, hdiv0]⟩
    · by_cases hlt : i + k < n
      · set rem := n - (i + k)
        obtain ⟨hxor_lt, hmin_eq, _⟩ := hchunk_eval k rem (by omega) (by omega) (by omega)
        set x := (Memory.spec 0).clientResult s (readBlockProg (((base, k), (b, w)), rem * b))
        set y := (Memory.spec 0).clientResult s (readBlockProg (((base, i + k), (b, w)), rem * b))
        set d := s.mem (fdTbl + (x ^^^ y))
        have hce := arrLcpAux_chunk_eq (f := f) (n := n) (i := i) (k := k) (len := rem) (by omega)
        have hdist_eq : packedLcpDist base b w n i k s.mem = min d rem := by
          unfold packedLcpDist
          by_cases hdm : d < rem
          · rw [Nat.min_eq_left hdm.le]
            have hlcp : lcp (List.ofFn fun u : Fin rem ↦ f (k + u.val))
                (List.ofFn fun u : Fin rem ↦ f (i + k + u.val)) = d := by
              rw [← hmin_eq, Nat.min_eq_left hdm.le]
            exact (hce.2 (by omega)).trans hlcp
          · rw [Nat.min_eq_right (by omega)]
            have hlcp : lcp (List.ofFn fun u : Fin rem ↦ f (k + u.val))
                (List.ofFn fun u : Fin rem ↦ f (i + k + u.val)) = rem := by
              rw [← hmin_eq, Nat.min_eq_right (by omega)]
            have h0 := hce.1 hlcp
            have hzero : arrLcpAux f n i (n - (i + (k + rem))) (k + rem) = 0 := by
              have : n - (i + (k + rem)) = 0 := by omega
              rw [this]; rfl
            exact h0.trans (by rw [hzero, Nat.add_zero])
        have hdiv0 : packedLcpDist base b w n i k s.mem / c = 0 :=
          Nat.div_eq_of_lt (by rw [hdist_eq]; omega)
        have hst_hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
            (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1)))) := by
          unfold packedLcpStep; dsimp only; simp only [hfull, hlt, ↓reduceIte]
          have hrb : rem * b < w :=
            lt_of_le_of_lt (Nat.mul_le_mul_right b (show rem ≤ c by omega)) hcb
          refine validHistory_bind_step (validHistory_readBlockProg (N := n) (by omega)
            (by omega) hpack) ?_
          rw [clientState_readBlockProg]
          refine validHistory_bind_step (validHistory_readBlockProg (N := n) (by omega)
            (by omega) hpack) ?_
          rw [clientState_readBlockProg]
          have hxy : x ^^^ y < 2 ^ (c * b) := hxor_lt
          refine validHistory_read_bind (by change fdTbl + (x ^^^ y) < s.frontier; omega) ?_
          split_ifs <;> exact validHistory_pure w _ _
        have hst_cost : memoryCost (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1)))
            s ≤ 5 := by
          unfold packedLcpStep; dsimp only; simp only [hfull, hlt, ↓reduceIte]
          rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
            memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
            memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
          split_ifs <;> rw [memoryCost_pure]
        have hst_st : (Memory.spec 0).clientState s
            (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1))) = s := by
          unfold packedLcpStep; dsimp only; simp only [hfull, hlt, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
          split_ifs <;> rw [StateTransitionSpec.clientState_pure]
        have hst_res : (Memory.spec 0).clientResult s
            (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1))) =
            (k + min d rem, 0) := by
          unfold packedLcpStep; dsimp only; simp only [hfull, hlt, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          split_ifs with hdm
          · have hdm' : d < rem := hdm
            rw [StateTransitionSpec.clientResult_pure, Nat.min_eq_left hdm'.le]
          · have hdm' : ¬ d < rem := hdm
            rw [StateTransitionSpec.clientResult_pure, Nat.min_eq_right (by omega)]
        have hs0 := hstop (k + min d rem)
        rw [hst_st, hst_res]
        refine ⟨validHistory_bind_step hst_hv (by rw [hst_st, hst_res]; exact hs0.1),
          by rw [memoryCost_bind', hst_st, hst_res, hs0.2.1, hdiv0]; omega,
          by rw [StateTransitionSpec.clientState_bind, hst_st, hst_res]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, hst_st, hst_res, hs0.2.2.2.1, hdist_eq],
          by rw [hs0.2.2.2.2, hdiv0]⟩
      · have hdist0 : packedLcpDist base b w n i k s.mem = 0 := by
          unfold packedLcpDist; rw [show n - (i + k) = 0 by omega, arrLcpAux_zero]
        have hst_eq : packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), (k, 1)) =
            pure (k, 0) := by
          unfold packedLcpStep; dsimp only; simp only [hfull, hlt, ↓reduceIte]
        have hs0 := hstop k
        rw [hst_eq, StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
        refine ⟨validHistory_bind_step (validHistory_pure w s _)
            (by rw [StateTransitionSpec.clientState_pure, StateTransitionSpec.clientResult_pure]
                exact hs0.1),
          by rw [memoryCost_bind', memoryCost_pure, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure, hs0.2.1, hdist0]; simp,
          by rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure]; exact hs0.2.2.1,
          by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_pure,
              StateTransitionSpec.clientResult_pure, hs0.2.2.2.1, hdist0]; omega,
          by rw [hs0.2.2.2.2, hdist0]; simp⟩

/-- Exact specification of `packedLcpExtendProg`: read-only, `O(1 + dist / c)` memory cost, and
returns `k0 + packedLcpDist base b w n i k0 s.mem`. -/
theorem packedLcpExtendProg_spec {w base n b c fdTbl i k0 : ℕ} {s : Memory.State}
    (hb : 0 < b) (hc : 1 ≤ c) (hcb : c * b < w) (hik : i + k0 ≤ n)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfd_front : fdTbl + 2 ^ (c * b) ≤ s.frontier)
    (hfd : ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x) :
    let d := (((base, n), (b, w)), (c, fdTbl))
    let p := packedLcpExtendProg (d, (i, k0))
    let dist := packedLcpDist base b w n i k0 s.mem
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
    memoryCost p s ≤ 5 * (dist / c + 1) ∧
    (Memory.spec 0).clientState s p = s ∧
    (Memory.spec 0).clientResult s p = k0 + dist := by
  have hfuel : (n - (i + k0)) / c + 1 ≤ n / c + 2 :=
    Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1 |>.trans (by omega)
  have hL := packedLcpLoop_spec hb hc hcb hpack hfd_front hfd (n / c + 2) k0 hik hfuel
  unfold packedLcpExtendProg; dsimp only
  refine ⟨validHistory_bind_step hL.1 (validHistory_pure w _ _),
    by rw [memoryCost_bind', hL.2.2.1, memoryCost_pure, Nat.add_zero]; exact hL.2.1,
    by rw [StateTransitionSpec.clientState_bind, hL.2.2.1, StateTransitionSpec.clientState_pure],
    by rw [StateTransitionSpec.clientResult_bind, hL.2.2.1, StateTransitionSpec.clientResult_pure,
        hL.2.2.2.1]⟩

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `packedLcpStep`. -/
private theorem realizes_packedLcpStep :
    Realizes .exact packedLcpStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w p s ↦
        let (((((base, n), (b, ww)), (c, fdTbl)), i), (k, _cont)) := p
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ i + k ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (fdTbl + 2 ^ (c * b) + 2) ∧
        Fits w (n + c + 2) ∧
        ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
      (fun _ _ ↦ 0) := by
  unfold packedLcpStep
  realize [realizes_readBlockProg]
  all_goals
    rcases d with ⟨⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨c, fdTbl⟩⟩, i⟩, ⟨k, cont⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hc1, hcb, hik, hfitB, hfitFd, hfitN, hfd⟩
    dsimp only at *
    have hcb_fit : c * b < 2 ^ w := lt_trans hcb Nat.lt_two_pow_self
    have hb_lt : b < w := by
      have : 1 * b ≤ c * b := Nat.mul_le_mul_right b hc1; omega
    first
      | omega
      | exact Nat.one_lt_two_pow (by omega)
      | exact (show Fits w (c * b) by unfold Fits; exact hcb_fit)
      | exact hfitN.of_le (by omega)
      | exact ⟨n, rfl, hw1, by omega, hcb, by omega, hfitB⟩
      | (have hrem_b : (n - (i + k)) * b < w :=
           lt_of_le_of_lt (Nat.mul_le_mul_right b (by omega)) hcb
         have hrem_fit : (n - (i + k)) * b < 2 ^ w := lt_trans hrem_b Nat.lt_two_pow_self
         first
           | exact (show Fits w ((n - (i + k)) * b) by unfold Fits; exact hrem_fit)
           | exact ⟨n, rfl, hw1, by omega, hrem_b, by omega, hfitB⟩)
      | (repeat rw [clientState_readBlockProg] at *
         have hx : (Memory.spec 0).clientResult s
             (readBlockProg (((base, k), (b, w)), c * b)) < 2 ^ (c * b) := by
           rw [clientResult_readBlockProg]; exact readBitSlice_lt_pow _ _ _ _ _ _
         have hy : (Memory.spec 0).clientResult s
             (readBlockProg (((base, i + k), (b, w)), c * b)) < 2 ^ (c * b) := by
           rw [clientResult_readBlockProg]; exact readBitSlice_lt_pow _ _ _ _ _ _
         have hxor : (Memory.spec 0).clientResult s (readBlockProg (((base, k), (b, w)), c * b)) ^^^
             (Memory.spec 0).clientResult s (readBlockProg (((base, i + k), (b, w)), c * b)) <
             2 ^ (c * b) := Nat.xor_lt_two_pow hx hy
         have hd_le : s.mem (fdTbl +
             ((Memory.spec 0).clientResult s (readBlockProg (((base, k), (b, w)), c * b)) ^^^
              (Memory.spec 0).clientResult s (readBlockProg (((base, i + k), (b, w)), c * b)))) ≤
             c := by rw [hfd _ hxor]; exact (firstNonzeroChunk_spec).1
         first
           | exact hfitFd.of_le (by omega)
           | exact hfitN.of_le (by omega))
      | (repeat rw [clientState_readBlockProg] at *
         have hrem_b : (n - (i + k)) * b ≤ c * b := Nat.mul_le_mul_right b (by omega)
         have hx : (Memory.spec 0).clientResult s
             (readBlockProg (((base, k), (b, w)), (n - (i + k)) * b)) < 2 ^ (c * b) := by
           rw [clientResult_readBlockProg]
           exact (readBitSlice_lt_pow _ _ _ _ _ _).trans_le
             (Nat.pow_le_pow_right (by decide) hrem_b)
         have hy : (Memory.spec 0).clientResult s
             (readBlockProg (((base, i + k), (b, w)), (n - (i + k)) * b)) < 2 ^ (c * b) := by
           rw [clientResult_readBlockProg]
           exact (readBitSlice_lt_pow _ _ _ _ _ _).trans_le
             (Nat.pow_le_pow_right (by decide) hrem_b)
         have hxor : (Memory.spec 0).clientResult s
               (readBlockProg (((base, k), (b, w)), (n - (i + k)) * b)) ^^^
             (Memory.spec 0).clientResult s
               (readBlockProg (((base, i + k), (b, w)), (n - (i + k)) * b)) < 2 ^ (c * b) :=
           Nat.xor_lt_two_pow hx hy
         exact hfitFd.of_le (by omega))

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `packedLcpExtendProg` with work
`packedLcpDist base b w n i k0 s.mem / c + 1`. -/
theorem realizes_packedLcpExtendProg :
    Realizes .exact packedLcpExtendProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((((base, n), (b, ww)), (c, fdTbl)), (i, k0)) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ 1 ≤ c ∧ c * b < w ∧ i + k0 ≤ n ∧
        Fits w (base + packedWords n b w) ∧
        Fits w (fdTbl + 2 ^ (c * b) + 2) ∧
        Fits w (n + c + 2) ∧
        ∀ x < 2 ^ (c * b), s.mem (fdTbl + x) = firstNonzeroChunk b c x)
      (fun d s ↦
        let ((((base, n), (b, w)), (c, _)), (i, k0)) := d
        packedLcpDist base b w n i k0 s.mem / c + 1) := by
  unfold packedLcpExtendProg
  realize [realizes_packedLcpStep]
  all_goals
    rcases d with ⟨⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨c, fdTbl⟩⟩, ⟨i, k0⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hc1, hcb, hik, hfitB, hfitFd, hfitN, hfd⟩
    try dsimp only
  all_goals
    try first
      | omega
      | exact Nat.one_lt_two_pow (by omega)
  · apply whileSafe_of_measure
      (guard := fun _ (st : ℕ × ℕ) ↦ 0 < st.2)
      (I := fun (st : ℕ × ℕ) sc ↦ i + st.1 ≤ n ∧ sc.mem = s.mem)
      (rank := fun (st : ℕ × ℕ) _ ↦ if 0 < st.2 then (n - (i + st.1)) / c + 1 else 0)
    · intro st _ _ hr; split_ifs at hr with hpos
      · omega
    · intro st sc ⟨hik', hmeq⟩ hgd _
      refine ⟨⟨rfl, hw1, hb1, hc1, hcb, hik', hfitB, hfitFd, hfitN,
        fun x hx ↦ by rw [hmeq]; exact hfd x hx⟩, ⟨?_, ?_⟩, ?_⟩
      · unfold packedLcpStep; dsimp only
        by_cases hfull : i + st.1 + c ≤ n
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          set x := (Memory.spec 0).clientResult sc (readBlockProg (((base, st.1), (b, w)), c * b))
          set y := (Memory.spec 0).clientResult sc
            (readBlockProg (((base, i + st.1), (b, w)), c * b))
          have hxor : x ^^^ y < 2 ^ (c * b) := Nat.xor_lt_two_pow
            (by dsimp only [x]; rw [clientResult_readBlockProg]
                exact readBitSlice_lt_pow _ _ _ _ _ _)
            (by dsimp only [y]; rw [clientResult_readBlockProg]
                exact readBitSlice_lt_pow _ _ _ _ _ _)
          have hd_le : sc.mem (fdTbl + (x ^^^ y)) ≤ c := by
            rw [hmeq, hfd _ hxor]; exact (firstNonzeroChunk_spec).1
          split_ifs <;> (rw [StateTransitionSpec.clientResult_pure]; omega)
        · by_cases hlt : i + st.1 < n
          · simp only [hfull, hlt, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
            split_ifs <;> (rw [StateTransitionSpec.clientResult_pure]; omega)
          · simp only [hfull, hlt, ↓reduceIte, StateTransitionSpec.clientResult_pure]; omega
      · unfold packedLcpStep; dsimp only
        by_cases hfull : i + st.1 + c ≤ n
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_readBlockProg,
            StateTransitionSpec.clientState_bind, clientState_read]
          split_ifs <;> (rw [StateTransitionSpec.clientState_pure]; exact hmeq)
        · by_cases hlt : i + st.1 < n
          · simp only [hfull, hlt, ↓reduceIte]
            rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
              StateTransitionSpec.clientState_bind, clientState_readBlockProg,
              StateTransitionSpec.clientState_bind, clientState_read]
            split_ifs <;> (rw [StateTransitionSpec.clientState_pure]; exact hmeq)
          · simp only [hfull, hlt, ↓reduceIte]; exact hmeq
      · simp only [hgd, ↓reduceIte]
        unfold packedLcpStep; dsimp only
        by_cases hfull : i + st.1 + c ≤ n
        · simp only [hfull, ↓reduceIte]
          rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
            StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
          by_cases hdc : sc.mem (fdTbl +
              ((Memory.spec 0).clientResult sc (readBlockProg (((base, st.1), (b, w)), c * b)) ^^^
               (Memory.spec 0).clientResult sc
                 (readBlockProg (((base, i + st.1), (b, w)), c * b)))) = c
          · simp only [eq_true hdc, ↓reduceIte, StateTransitionSpec.clientResult_pure,
              Nat.zero_lt_one]
            have : (n - (i + st.1)) / c = (n - (i + (st.1 + c))) / c + 1 := by
              rw [show n - (i + st.1) = (n - (i + (st.1 + c))) + c by omega,
                Nat.add_div_right _ (by omega)]
            omega
          · simp only [eq_false hdc, ↓reduceIte, StateTransitionSpec.clientResult_pure,
              Nat.not_lt_zero, Nat.zero_lt_succ]
        · by_cases hlt : i + st.1 < n
          · simp only [hfull, hlt, ↓reduceIte]
            rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
              StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
            by_cases hdm : sc.mem (fdTbl +
                ((Memory.spec 0).clientResult sc
                    (readBlockProg (((base, st.1), (b, w)), (n - (i + st.1)) * b)) ^^^
                  (Memory.spec 0).clientResult sc
                    (readBlockProg (((base, i + st.1), (b, w)), (n - (i + st.1)) * b)))) <
                n - (i + st.1)
            · simp only [eq_true hdm, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                Nat.not_lt_zero, Nat.zero_lt_succ]
            · simp only [eq_false hdm, ↓reduceIte, StateTransitionSpec.clientResult_pure,
                Nat.not_lt_zero, Nat.zero_lt_succ]
          · simp only [hfull, hlt, ↓reduceIte, StateTransitionSpec.clientResult_pure,
              Nat.not_lt_zero, Nat.zero_lt_succ]
    · exact ⟨hik, rfl⟩
    · simp only [Nat.zero_lt_one, ↓reduceIte]
      exact (Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1).trans (by omega)
  · set frDummy := max (base + packedWords n b w) (fdTbl + 2 ^ (c * b))
    have hL := packedLcpLoop_spec (w := w) (base := base) (n := n) (b := b) (c := c)
      (fdTbl := fdTbl) (i := i) (s := ⟨s.mem, frDummy⟩) (by omega) hc1 hcb
      (le_max_left _ _) (le_max_right _ _) hfd (n / c + 2) k0 hik
      ((Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le _ _)) 1).trans (by omega))
    have hww_irrel : ∀ fuel st (s1 s2 : Memory.State), s1.mem = s2.mem →
        whileWork (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          packedLcpStep (fun _ _ ↦ 0) ((((base, n), (b, w)), (c, fdTbl)), i) fuel st s1 =
        whileWork (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          packedLcpStep (fun _ _ ↦ 0) ((((base, n), (b, w)), (c, fdTbl)), i) fuel st s2 := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _; rfl
      | succ fuel ih =>
        intro st s1 s2 hmeq
        simp only [whileWork]; split_ifs
        · have hstep_st : ∀ sc : Memory.State, (Memory.spec 0).clientState sc
              (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), st)) = sc := by
            intro sc; unfold packedLcpStep; dsimp only
            split_ifs
            · rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                StateTransitionSpec.clientState_bind, clientState_read]
              split_ifs <;> rw [StateTransitionSpec.clientState_pure]
            · rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                StateTransitionSpec.clientState_bind, clientState_read]
              split_ifs <;> rw [StateTransitionSpec.clientState_pure]
            · rw [StateTransitionSpec.clientState_pure]
          have hstep_res : (Memory.spec 0).clientResult s1
              (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), st)) =
              (Memory.spec 0).clientResult s2
              (packedLcpStep (((((base, n), (b, w)), (c, fdTbl)), i), st)) := by
            unfold packedLcpStep; dsimp only
            split_ifs
            · rw [StateTransitionSpec.clientResult_bind, clientResult_readBlockProg,
                clientState_readBlockProg, StateTransitionSpec.clientResult_bind,
                clientResult_readBlockProg, clientState_readBlockProg,
                StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
                StateTransitionSpec.clientResult_bind, clientResult_readBlockProg,
                clientState_readBlockProg, StateTransitionSpec.clientResult_bind,
                clientResult_readBlockProg, clientState_readBlockProg,
                StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
                hmeq]
              split_ifs <;> rw [StateTransitionSpec.clientResult_pure,
                StateTransitionSpec.clientResult_pure]
            · rw [StateTransitionSpec.clientResult_bind, clientResult_readBlockProg,
                clientState_readBlockProg, StateTransitionSpec.clientResult_bind,
                clientResult_readBlockProg, clientState_readBlockProg,
                StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
                StateTransitionSpec.clientResult_bind, clientResult_readBlockProg,
                clientState_readBlockProg, StateTransitionSpec.clientResult_bind,
                clientResult_readBlockProg, clientState_readBlockProg,
                StateTransitionSpec.clientResult_bind, clientResult_read, clientState_read,
                hmeq]
              split_ifs <;> rw [StateTransitionSpec.clientResult_pure,
                StateTransitionSpec.clientResult_pure]
            · rfl
          rw [hstep_st s1, hstep_st s2, hstep_res, ih _ s1 s2 hmeq]
        · rfl
    simpa only [Nat.add_zero] using
      le_of_eq ((hww_irrel (n / c + 2) (k0, 1) s ⟨s.mem, frDummy⟩ rfl).trans hL.2.2.2.2)

/-- `packedLcpExtendProg` depends only on `s.mem` (not `s.frontier`). -/
theorem clientResult_packedLcpExtendProg_mem_congr
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) (i k0 : ℕ) {s1 s2 : Memory.State}
    (hmeq : s1.mem = s2.mem) :
    (Memory.spec 0).clientResult s1 (packedLcpExtendProg (d, (i, k0))) =
      (Memory.spec 0).clientResult s2 (packedLcpExtendProg (d, (i, k0))) := by
  rcases d with ⟨⟨⟨base, n⟩, ⟨b, w⟩⟩, ⟨c, fdTbl⟩⟩
  have hloop : ∀ fuel st (u1 u2 : Memory.State), u1.mem = u2.mem →
      (Memory.spec 0).clientResult u1
        (boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedLcpStep
          ((((base, n), (b, w)), (c, fdTbl)), i) fuel st) =
      (Memory.spec 0).clientResult u2
        (boundedWhile (fun _ (st : ℕ × ℕ) ↦ 0 < st.2) packedLcpStep
          ((((base, n), (b, w)), (c, fdTbl)), i) fuel st) := by
    intro fuel; induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro st u1 u2 hme; simp only [boundedWhile]; split_ifs
      · have hst1 : ∀ sc : Memory.State, (Memory.spec 0).clientState sc (packedLcpStep
            (((((base, n), (b, w)), (c, fdTbl)), i), st)) = sc := by
          intro sc; unfold packedLcpStep; dsimp only; split_ifs <;> first
            | rw [StateTransitionSpec.clientState_pure]
            | (rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientState_bind, clientState_readBlockProg,
                 StateTransitionSpec.clientState_bind, clientState_read]
               split_ifs <;> rw [StateTransitionSpec.clientState_pure])
        have hres1 : (Memory.spec 0).clientResult u1 (packedLcpStep
            (((((base, n), (b, w)), (c, fdTbl)), i), st)) =
            (Memory.spec 0).clientResult u2 (packedLcpStep
            (((((base, n), (b, w)), (c, fdTbl)), i), st)) := by
          unfold packedLcpStep; dsimp only; split_ifs <;> first
            | rfl
            | (repeat rw [StateTransitionSpec.clientResult_bind]
               repeat rw [clientState_readBlockProg]
               repeat rw [clientResult_readBlockProg]
               repeat rw [clientState_read]; repeat rw [clientResult_read]
               rw [hme]; split_ifs <;> simp only [StateTransitionSpec.clientResult_pure])
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
          hst1 u1, hst1 u2, hres1]; exact ih _ u1 u2 hme
      · rfl
  unfold packedLcpExtendProg; dsimp only
  simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
  rw [hloop _ _ s1 s2 hmeq]


end Papers.arxiv_2409_14559

end
