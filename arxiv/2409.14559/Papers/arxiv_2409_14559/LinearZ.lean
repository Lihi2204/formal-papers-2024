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

public import Papers.arxiv_2409_14559.PackedPrimitives
public import Papers.arxiv_2409_14559.RadixSort
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Packed-String Unpacking and Gusfield Z-Algorithm (`arXiv:2409.14559`)

This module implements `O(n)` Word RAM unpacking (`unpackTextProg`) and Gusfield's `O(n)`
Z-algorithm (`zExtendProg`, `linearZProg`), used by `LinearCovers.lean` for the small-`c` /
large-alphabet fallback in Theorem `\label{thm:main1}` and Lemmas `\label{lem:short}` /
`\label{lem:long}`.

## Main definitions

* `Papers.arxiv_2409_14559.arrLcp`: pure array-backed LCP length matching `lcp T (T.drop i)`.
* `Papers.arxiv_2409_14559.unpackTextProg`: unpacks a `b`-bit packed string into `textArr[0..n)`.
* `Papers.arxiv_2409_14559.zExtendProg`: character-by-character LCP extension loop.
* `Papers.arxiv_2409_14559.linearZProg`: Gusfield's `O(n)` Z-algorithm producing `(pos, Z)`.

## Main results

* `Papers.arxiv_2409_14559.gusfield_zbox_step`: pure Z-box invariant lemma.
* `Papers.arxiv_2409_14559.unpackTextProg_spec`, `realizes_unpackTextProg`: correctness and
  `O(n)` uniform Word RAM realization of `unpackTextProg`.
* `Papers.arxiv_2409_14559.linearZProg_spec`, `realizes_linearZProg`: exact correctness and
  telescoping `O(n)` work / memory-cost certificates for Gusfield's Z-algorithm.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Pure Array-Backed LCP Specification (`arrLcp`) -/

/-- Longest common prefix length between `f[0..)` and `f[i..)` bounded by `n`, starting from offset
`k`, evaluated by structural recursion on `fuel`. -/
@[expose] def arrLcpAux (f : ℕ → ℕ) (n i : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, k =>
    if i + k < n ∧ f k = f (i + k) then 1 + arrLcpAux f n i fuel (k + 1)
    else 0

/-- Exact array-backed LCP `lcp(f[0..n), f[i..n))`. -/
@[expose] def arrLcp (f : ℕ → ℕ) (n i : ℕ) : ℕ :=
  arrLcpAux f n i n 0

theorem arrLcpAux_le_sub (f : ℕ → ℕ) (n i : ℕ) :
    ∀ fuel k, arrLcpAux f n i fuel k ≤ n - (i + k) := by
  intro fuel; induction fuel with
  | zero => intro _; exact Nat.zero_le _
  | succ fuel ih =>
    intro k; unfold arrLcpAux; split_ifs with h
    · have := ih (k + 1); omega
    · exact Nat.zero_le _

theorem arrLcpAux_spec (f : ℕ → ℕ) (n i : ℕ) :
    ∀ fuel k, n - (i + k) ≤ fuel →
      (∀ t < arrLcpAux f n i fuel k, i + k + t < n ∧ f (k + t) = f (i + k + t)) ∧
      (n ≤ i + k + arrLcpAux f n i fuel k ∨
        (i + k + arrLcpAux f n i fuel k < n ∧
          f (k + arrLcpAux f n i fuel k) ≠ f (i + k + arrLcpAux f n i fuel k))) := by
  intro fuel; induction fuel with
  | zero =>
    intro k hle
    have h0 : arrLcpAux f n i 0 k = 0 := rfl
    rw [h0]
    refine ⟨fun t ht ↦ by omega, ?_⟩
    by_cases hlt : i + k < n
    · omega
    · left; omega
  | succ fuel ih =>
    intro k hle
    unfold arrLcpAux; split_ifs with h
    · obtain ⟨h1, h2⟩ := ih (k + 1) (by omega)
      refine ⟨fun t ht ↦ ?_, ?_⟩
      · cases t with
        | zero => simpa using h
        | succ t' =>
          have ht' := h1 t' (by omega)
          simpa only [show k + (t' + 1) = k + 1 + t' by omega,
            show i + k + (t' + 1) = i + (k + 1) + t' by omega] using ht'
      · rcases h2 with heq | ⟨hlt, hne⟩
        · left; omega
        · right
          refine ⟨by omega, ?_⟩
          simpa only [show k + (1 + arrLcpAux f n i fuel (k + 1)) =
              k + 1 + arrLcpAux f n i fuel (k + 1) by omega,
            show i + k + (1 + arrLcpAux f n i fuel (k + 1)) =
              i + (k + 1) + arrLcpAux f n i fuel (k + 1) by omega] using hne
    · refine ⟨fun t ht ↦ by omega, ?_⟩
      by_cases hlt : i + k < n
      · right; refine ⟨by omega, fun heq ↦ h ⟨hlt, ?_⟩⟩
        simpa using heq
      · left; omega

theorem arrLcpAux_fuel_irrel (f : ℕ → ℕ) (n i : ℕ) :
    ∀ f1 f2 k, n - (i + k) ≤ f1 → n - (i + k) ≤ f2 →
      arrLcpAux f n i f1 k = arrLcpAux f n i f2 k := by
  intro f1; induction f1 with
  | zero =>
    intro f2 k h1 h2
    have hge : n ≤ i + k := by omega
    cases f2 with
    | zero => rfl
    | succ f2 => unfold arrLcpAux; simp [show ¬ (i + k < n ∧ f k = f (i + k)) by omega]
  | succ f1 ih =>
    intro f2 k h1 h2
    cases f2 with
    | zero =>
      have hge : n ≤ i + k := by omega
      unfold arrLcpAux; simp [show ¬ (i + k < n ∧ f k = f (i + k)) by omega]
    | succ f2 =>
      unfold arrLcpAux; split_ifs with h
      · rw [ih f2 (k + 1) (by omega) (by omega)]
      · rfl

theorem arrLcp_eq_add_arrLcpAux {f : ℕ → ℕ} {n i k fuel : ℕ}
    (hmatch : ∀ t < k, i + t < n ∧ f t = f (i + t)) (hfuel : n - (i + k) ≤ fuel) :
    arrLcp f n i = k + arrLcpAux f n i fuel k := by
  by_cases hk0 : k = 0
  · subst k; simp only [Nat.zero_add]; unfold arrLcp
    exact arrLcpAux_fuel_irrel f n i n fuel 0 (by omega) (by simpa using hfuel)
  have hik : i + k ≤ n := by have := (hmatch (k - 1) (by omega)).1; omega
  have h1 := arrLcpAux_spec f n i n 0 (by omega)
  have h2 := arrLcpAux_spec f n i fuel k hfuel
  have hle1 := arrLcpAux_le_sub f n i n 0
  have hle2 := arrLcpAux_le_sub f n i fuel k
  unfold arrLcp
  set a := arrLcpAux f n i n 0
  set b := arrLcpAux f n i fuel k
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases h1.2 with ha_n | ⟨ha_lt, ha_ne⟩
    · omega
    · by_cases hak : a < k
      · have := (hmatch a hak).2; simp only [Nat.zero_add, Nat.add_zero] at ha_ne; exact ha_ne this
      · have := (h2.1 (a - k) (by omega)).2
        simp only [Nat.zero_add, Nat.add_zero] at ha_ne
        have h1' : k + (a - k) = a := by omega
        have h2' : i + k + (a - k) = i + a := by omega
        rw [h1', h2'] at this
        exact ha_ne this
  · rcases h2.2 with hb_n | ⟨hb_lt, hb_ne⟩
    · omega
    · have := (h1.1 (k + b) (by omega)).2
      simp only [Nat.zero_add, Nat.add_zero] at this
      have h3' : i + (k + b) = i + k + b := by omega
      rw [h3'] at this
      exact hb_ne this

/-- Zero-fuel evaluation of `arrLcpAux`. -/
theorem arrLcpAux_zero (f : ℕ → ℕ) (n i k : ℕ) : arrLcpAux f n i 0 k = 0 := rfl

/-- Step equation of `arrLcpAux` on a matching symbol within bounds. -/
theorem arrLcpAux_succ_of_eq {f : ℕ → ℕ} {n i fuel k : ℕ}
    (hlt : i + k < n) (heq : f k = f (i + k)) :
    arrLcpAux f n i (fuel + 1) k = 1 + arrLcpAux f n i fuel (k + 1) := by
  conv_lhs => unfold arrLcpAux
  simp only [hlt, heq, and_self, ↓reduceIte]

/-- Step equation of `arrLcpAux` on a mismatching symbol. -/
theorem arrLcpAux_succ_of_ne {f : ℕ → ℕ} {n i fuel k : ℕ} (hne : f k ≠ f (i + k)) :
    arrLcpAux f n i (fuel + 1) k = 0 := by
  unfold arrLcpAux
  simp only [show ¬ (i + k < n ∧ f k = f (i + k)) from fun h ↦ hne h.2, ↓reduceIte]

/-- Upper bound `arrLcp f n i ≤ n - i`. -/
theorem arrLcp_le_sub (f : ℕ → ℕ) (n i : ℕ) : arrLcp f n i ≤ n - i := by
  simpa [arrLcp] using arrLcpAux_le_sub f n i n 0

/-- Complete matching and maximality specification of `arrLcp`. -/
theorem arrLcp_spec (f : ℕ → ℕ) (n i : ℕ) :
    (∀ t < arrLcp f n i, i + t < n ∧ f t = f (i + t)) ∧
    (n ≤ i + arrLcp f n i ∨
      (i + arrLcp f n i < n ∧ f (arrLcp f n i) ≠ f (i + arrLcp f n i))) := by
  simpa [arrLcp] using arrLcpAux_spec f n i n 0 (by omega)

/-- `arrLcp f n 0 = n`. -/
theorem arrLcp_zero (f : ℕ → ℕ) (n : ℕ) : arrLcp f n 0 = n := by
  have hspec := arrLcp_spec f n 0
  have hle := arrLcp_le_sub f n 0
  rcases hspec.2 with h1 | ⟨_, h2⟩
  · omega
  · simp only [Nat.zero_add] at h2; exact absurd rfl h2

/-- Congruence for `arrLcp` when two arrays agree on `[0 .. n)`. -/
theorem arrLcp_congr {f g : ℕ → ℕ} {n q : ℕ} (hq : q < n) (hfg : ∀ t < n, f t = g t) :
    arrLcp f n q = arrLcp g n q := by
  have haux : ∀ fuel k, q + k + fuel ≤ n → arrLcpAux f n q fuel k = arrLcpAux g n q fuel k := by
    intro fuel; induction fuel with
    | zero => intro _ _; rfl
    | succ fuel ih =>
      intro k hle; unfold arrLcpAux
      rw [hfg k (by omega), hfg (q + k) (by omega)]
      split_ifs
      · rw [ih (k + 1) (by omega)]
      · rfl
  unfold arrLcp
  rw [arrLcpAux_fuel_irrel f n q n (n - q) 0 (by omega) (by omega),
    arrLcpAux_fuel_irrel g n q n (n - q) 0 (by omega) (by omega)]
  exact haux (n - q) 0 (by omega)

/-- Gusfield Z-box invariant lemma: if `f[0 .. R - L) = f[L .. R)` and `L < i < R`, then
`k0 = min (arrLcp f n (i - L)) (R - i)` satisfies `f[0 .. k0) = f[i .. i + k0)`, and whenever
`arrLcp f n (i - L) < R - i`, no extension beyond `k0` occurs (`arrLcpAux = 0`). -/
theorem gusfield_zbox_step {f : ℕ → ℕ} {n L R i : ℕ}
    (hLR : L ≤ R) (hRn : R ≤ n) (hLi : L < i) (hiR : i < R)
    (hbox : ∀ t < R - L, f t = f (L + t)) :
    let zM := arrLcp f n (i - L)
    let k0 := min zM (R - i)
    (∀ t < k0, i + t < n ∧ f t = f (i + t)) ∧
    (zM < R - i → arrLcpAux f n i n k0 = 0) := by
  dsimp only
  set zM := arrLcp f n (i - L)
  set k0 := min zM (R - i)
  have hzM_spec := arrLcpAux_spec f n (i - L) n 0 (by omega)
  refine ⟨fun t ht ↦ ?_, fun hlt ↦ ?_⟩
  · have ht_z : t < zM := lt_of_lt_of_le ht (Nat.min_le_left _ _)
    have ht_R : t < R - i := lt_of_lt_of_le ht (Nat.min_le_right _ _)
    have h1 := (hzM_spec.1 t ht_z).2
    simp only [Nat.zero_add] at h1
    have h2 := hbox (i - L + t) (by omega)
    have hidx : L + (i - L + t) = i + t := by omega
    rw [hidx] at h2
    exact ⟨by omega, h1.trans h2⟩
  · have hk0_eq : k0 = zM := Nat.min_eq_left (by omega)
    rw [hk0_eq]
    have h2 := hbox (i - L + zM) (by omega)
    have hidx : L + (i - L + zM) = i + zM := by omega
    rw [hidx] at h2
    rcases hzM_spec.2 with hzn | ⟨_, hz_ne⟩
    · have hzM_def : zM = arrLcpAux f n (i - L) n 0 := rfl
      omega
    · simp only [Nat.zero_add] at hz_ne
      have hne : f zM ≠ f (i + zM) := fun heq ↦ hz_ne (heq.trans h2.symm)
      cases n with
      | zero => omega
      | succ n' =>
        unfold arrLcpAux
        simp [hne]

/-- Agreement of `arrLcp` with `lcp T (T.drop i)` when `f[0..n)` stores `T`. -/
theorem arrLcp_eq_lcp_drop {f : ℕ → ℕ} {T : List ℕ} {i : ℕ}
    (hi : i < T.length) (hf : ∀ j (hj : j < T.length), f j = T[j]'hj) :
    arrLcp f T.length i = lcp T (T.drop i) := by
  have hspec := arrLcpAux_spec f T.length i T.length 0 (by omega)
  have hle := arrLcpAux_le_sub f T.length i T.length 0
  unfold arrLcp
  set k := arrLcpAux f T.length i T.length 0
  symm
  rw [lcp_eq_iff]
  refine ⟨by omega, by rw [List.length_drop]; omega, ?_, ?_⟩
  · refine List.ext_getElem (by simp [List.length_drop]; omega) fun t ht1 _ ↦ ?_
    simp only [List.length_take, lt_min_iff] at ht1
    have hm := (hspec.1 t ht1.1).2
    simp only [Nat.zero_add, Nat.add_zero] at hm
    simp only [List.getElem_take, List.getElem_drop]
    rw [← hf t (by omega), ← hf (i + t) (by omega)]
    exact hm
  · intro hX hY
    rw [List.length_drop] at hY
    rcases hspec.2 with hkn | ⟨_, hk_ne⟩
    · omega
    · simp only [Nat.zero_add, Nat.add_zero] at hk_ne
      rw [List.getElem_drop, ← hf k (by omega), ← hf (i + k) (by omega)]
      exact hk_ne

/-! ## Step 1: Unpacking `T` (`unpackTextProg`) -/

/-- Loop step copying one `b`-bit symbol from packed text `base` into `textArr[i]`. -/
@[expose] def unpackTextStep (p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) : Memory.Prog ℕ :=
  let (((base, textArr), (b, w)), i) := p
  do
    let sym ← readBlockProg (((base, i), (b, w)), b)
    Memory.write (textArr + i) sym
    pure (i + 1)

/-- `O(n)` Word RAM program unpacking `n` `b`-bit symbols from `base` into a newly allocated array
`textArr[0 .. n)`. -/
@[expose] def unpackTextProg (d : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let ((base, n), (b, w)) := d
  do
    let textArr ← Memory.alloc n
    let _ ← iterate unpackTextStep ((base, textArr), (b, w)) n 0
    pure textArr

private theorem unpackTextStep_eq :
    unpackTextStep =
      (fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ do
        let sym ← readBlockProg (((p.1.1.1, p.2), (p.1.2.1, p.1.2.2)), p.1.2.1)
        Memory.write (p.1.1.2 + p.2) sym
        pure (p.2 + 1)) := by
  funext ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, _⟩; rfl

/-- Exact specification of `unpackTextProg`. -/
theorem unpackTextProg_spec {T : List ℕ} {w base n b : ℕ} {s : Memory.State}
    (hn : n = T.length) (hb : 0 < b) (hbw : b < w)
    (hT : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfitF : Fits w (s.frontier + n + 1)) :
    let textArr := (Memory.spec 0).clientResult s (unpackTextProg ((base, n), (b, w)))
    let s' := (Memory.spec 0).clientState s (unpackTextProg ((base, n), (b, w)))
    (Memory.spec w).ValidHistory s
      ((Memory.spec w).clientHistory s (unpackTextProg ((base, n), (b, w)))) ∧
    memoryCost (unpackTextProg ((base, n), (b, w))) s ≤ 4 * n + 1 ∧
    textArr = s.frontier ∧
    s'.frontier = s.frontier + n ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    ∀ j (hj : j < T.length), s'.mem (textArr + j) = T[j]'hj := by
  set textArr := s.frontier
  set s1 := (Memory.spec 0).clientState s (Memory.alloc n)
  have hs1_fr : s1.frontier = s.frontier + n := rfl
  have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem s.frontier n a = s.mem a; unfold clear; split_ifs <;> omega
  have hsym_eq : ∀ (mem : ℕ → ℕ), (∀ a < s.frontier, mem a = s.mem a) →
      ∀ i (hi : i < n),
        readBitSlice base (wordOffset b w i) (bitOffset b w i) b w mem = T[i]'(by omega) := by
    intro mem hmem i hi
    have hread_m : ∀ j (hj : j < T.length), readPacked base b w mem j = T[j]'hj := fun j hj ↦ by
      rw [← hread j hj]; unfold readPacked readBitSlice
      have hwo := wordOffset_add_one_lt_packedWords (N := n) (k := b) (w := w)
        (by omega) (show j < n by omega)
      rw [hmem _ (by omega), hmem _ (by omega)]
    have hrb := readBitSlice_eq_packFactor (base := base) (b := b) (w := w) (pos := i) (k := 1)
      hb (by omega) (by omega) (by omega) hT hread_m
    simp only [Nat.one_mul] at hrb
    rw [hrb]
    have hsub : subword T i (i + 1) = [T[i]'(by omega)] := by
      apply List.ext_getElem
      · rw [length_subword_of_le (by omega)]; simp
      · intro r hr1 hr2
        have hr0 : r = 0 := by simp at hr2; omega
        subst hr0; rw [getElem_subword hr1]; simp
    rw [hsub, packFactor_cons, packFactor_nil]; simp
  have hloop : ∀ rem i (sc : Memory.State), i + rem = n → sc.frontier = s.frontier + n →
      (∀ a < s.frontier, sc.mem a = s.mem a) →
      (∀ j < i, ∀ (hj : j < T.length), sc.mem (textArr + j) = T[j]'hj) →
      let p := iterate unpackTextStep ((base, textArr), (b, w)) rem i
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 3 * rem ∧
      sEnd.frontier = s.frontier + n ∧
      (∀ a < s.frontier, sEnd.mem a = s.mem a) ∧
      ∀ j < i + rem, ∀ (hj : j < T.length), sEnd.mem (textArr + j) = T[j]'hj := by
    intro rem; induction rem with
    | zero =>
      intro i sc _ hfr hp hdone
      exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure], hfr, hp,
        fun j hj1 hj2 ↦ by
          rw [iterate, StateTransitionSpec.clientState_pure]; exact hdone j (by omega) hj2⟩
    | succ rem ih =>
      intro i sc hirem hfr hp hdone
      have hi_lt : i < n := by omega
      have hsym : (Memory.spec 0).clientResult sc (readBlockProg (((base, i), (b, w)), b)) =
          T[i]'(by omega) := by
        rw [clientResult_readBlockProg]; exact hsym_eq sc.mem hp i hi_lt
      have hsym_fit : Fits w (T[i]'(by omega)) :=
        (hT _ (List.getElem_mem _)).trans (Nat.pow_lt_pow_right (by decide) hbw)
      have hhv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc (unpackTextStep (((base, textArr), (b, w)), i))) := by
        unfold unpackTextStep; dsimp only
        refine validHistory_bind_step
          (validHistory_readBlockProg (N := n) (by omega) hi_lt (by omega)) ?_
        rw [clientState_readBlockProg, hsym]
        exact validHistory_write_bind (by omega) hsym_fit (validHistory_pure w _ _)
      have hst : (Memory.spec 0).clientState sc (unpackTextStep (((base, textArr), (b, w)), i)) =
          ⟨Function.update sc.mem (textArr + i) (T[i]'(by omega)), sc.frontier⟩ := by
        unfold unpackTextStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg, hsym,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc
          (unpackTextStep (((base, textArr), (b, w)), i)) = i + 1 := by
        unfold unpackTextStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, clientState_readBlockProg,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost (unpackTextStep (((base, textArr), (b, w)), i)) sc = 3 := by
        unfold unpackTextStep; dsimp only
        rw [memoryCost_bind', memoryCost_readBlockProg, clientState_readBlockProg,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
      set sNext : Memory.State :=
        ⟨Function.update sc.mem (textArr + i) (T[i]'(by omega)), sc.frontier⟩
      have ih' := ih (i + 1) sNext (by omega) hfr
        (fun a ha ↦ by dsimp only [sNext]; rw [Function.update_of_ne (by omega)]; exact hp a ha)
        (fun j hj1 hj2 ↦ by
          dsimp only [sNext]
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega) hj2)
      rw [show iterate unpackTextStep ((base, textArr), (b, w)) (rem + 1) i =
            unpackTextStep (((base, textArr), (b, w)), i) >>=
              iterate unpackTextStep ((base, textArr), (b, w)) rem from rfl]
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hcost, hst, hres]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.1,
        fun a ha ↦ by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.1 a ha,
        fun j hj1 hj2 ↦ by
          rw [StateTransitionSpec.clientState_bind, hst, hres]
          exact ih'.2.2.2.2 j (by omega) hj2⟩
  have hL := hloop n 0 s1 (Nat.zero_add n) hs1_fr hs1_pres (fun _ h _ ↦ by omega)
  have ha1 : (Memory.spec 0).clientResult s (Memory.alloc n) = textArr := rfl
  have hres_all :
      (Memory.spec 0).clientResult s (unpackTextProg ((base, n), (b, w))) = textArr := by
    unfold unpackTextProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, ha1, StateTransitionSpec.clientResult_bind,
      StateTransitionSpec.clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s (unpackTextProg ((base, n), (b, w))) =
      (Memory.spec 0).clientState s1 (iterate unpackTextStep ((base, textArr), (b, w)) n 0) := by
    unfold unpackTextProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, ha1, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_pure]
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_⟩
  · unfold unpackTextProg; dsimp only
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by omega))) ?_
    change (Memory.spec w).ValidHistory s1 _
    exact validHistory_bind_step hL.1 (validHistory_pure w _ _)
  · unfold unpackTextProg; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, ha1]
    change (n + 1) + memoryCost _ s1 ≤ _
    rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have := hL.2.1; omega
  · rw [hst_all, hL.2.2.1]
  · intro a ha; rw [hst_all]; exact hL.2.2.2.1 a ha
  · intro j hj; rw [hres_all, hst_all]; exact hL.2.2.2.2 j (by omega) hj

/-- Unconditional return pointer, frontier, and low-memory preservation of `unpackTextProg`. -/
theorem unpackTextProg_state_basic (base n b w : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (unpackTextProg ((base, n), (b, w))) = s.frontier ∧
    ((Memory.spec 0).clientState s (unpackTextProg ((base, n), (b, w)))).frontier =
      s.frontier + n ∧
    ∀ a < s.frontier,
      ((Memory.spec 0).clientState s (unpackTextProg ((base, n), (b, w)))).mem a = s.mem a := by
  refine ⟨by unfold unpackTextProg; dsimp only
             rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_bind,
               StateTransitionSpec.clientResult_pure]; rfl, ?_⟩
  unfold unpackTextProg; dsimp only
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
    StateTransitionSpec.clientState_pure]
  set s1 := (Memory.spec 0).clientState s (Memory.alloc n)
  have hs1_fr : s1.frontier = s.frontier + n := rfl
  have hs1_pres : ∀ a < s.frontier, s1.mem a = s.mem a := fun a ha ↦ by
    change clear s.mem s.frontier n a = s.mem a; unfold clear; split_ifs <;> omega
  have hind : ∀ rem i (sc : Memory.State), sc.frontier = s.frontier + n →
      (∀ a < s.frontier, sc.mem a = s.mem a) →
      ((Memory.spec 0).clientState sc
        (iterate unpackTextStep ((base, s.frontier), (b, w)) rem i)).frontier = s.frontier + n ∧
      ∀ a < s.frontier,
        ((Memory.spec 0).clientState sc
          (iterate unpackTextStep ((base, s.frontier), (b, w)) rem i)).mem a = s.mem a := by
    intro rem; induction rem with
    | zero => intro _ _ hfr hp; exact ⟨hfr, hp⟩
    | succ rem ih =>
      intro i sc hfr hp
      rw [show iterate unpackTextStep ((base, s.frontier), (b, w)) (rem + 1) i =
            unpackTextStep (((base, s.frontier), (b, w)), i) >>=
              iterate unpackTextStep ((base, s.frontier), (b, w)) rem from rfl,
          StateTransitionSpec.clientState_bind]
      have hst1 : (Memory.spec 0).clientState sc
          (unpackTextStep (((base, s.frontier), (b, w)), i)) =
          ⟨Function.update sc.mem (s.frontier + i)
            ((Memory.spec 0).clientResult sc (readBlockProg (((base, i), (b, w)), b))),
            sc.frontier⟩ := by
        unfold unpackTextStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, clientState_readBlockProg,
          StateTransitionSpec.clientState_bind, clientState_write,
          StateTransitionSpec.clientState_pure]
      rw [hst1]
      exact ih _ _ hfr fun a ha ↦ by
        dsimp only; rw [Function.update_of_ne (by omega)]; exact hp a ha
  exact hind n 0 s1 hs1_fr hs1_pres

/-- Uniform `Realizes .exact` certificate for `unpackTextProg` (`work = n`). -/
theorem realizes_unpackTextProg :
    Realizes .exact unpackTextProg
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w d s ↦
        let ((base, n), (b, ww)) := d
        w = ww ∧ 1 ≤ w ∧ 1 ≤ b ∧ b < w ∧
        Fits w (base + packedWords n b w) ∧ Fits w (s.frontier + n + 1))
      (fun d _ ↦ d.1.2) := by
  unfold unpackTextProg unpackTextStep
  realize [realizes_readBlockProg]
  · rcases d with ⟨⟨base, n⟩, ⟨b, ww⟩⟩
    rcases h with ⟨rfl, hw1, hb1, hbw, hfitB, hfitF⟩
    apply iterationSafe_of_stepInv (I := fun rem (i : ℕ) _ ↦ i + rem = n)
    · intro rem i s' hi
      refine ⟨?_, ?_⟩
      · dsimp only
        refine ⟨⟨n, rfl, hw1, by omega, hbw, by omega, hfitB⟩,
          hfitF.of_le (by omega), hfitF.of_le (by omega)⟩
      · simp only [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
        omega
    · exact Nat.zero_add n

/-! ## Step 2: Gusfield's `O(n)` Z-Algorithm (`zExtendProg`, `linearZProg`) -/

/-- Single comparison step of `zExtendProg`: checks `i + k < n` and `textArr[k] = textArr[i+k]`. -/
@[expose] def zExtendStep (p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) :=
  let (((textArr, n), i), (k, _go)) := p
  if i + k < n then do
    let a ← Memory.read (textArr + k)
    let b ← Memory.read (textArr + (i + k))
    if a = b then pure (k + 1, 1)
    else pure (k, 0)
  else
    pure (k, 0)

/-- Character-by-character LCP extension starting from offset `k0` with fuel `n + 1`. -/
@[expose] def zExtendProg (d : ((ℕ × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  let (((textArr, n), i), k0) := d
  do
    let res ← boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
      zExtendStep ((textArr, n), i) (n + 1) (k0, 1)
    pure res.1

private theorem zExtendLoop_spec {w textArr n i : ℕ} {s : Memory.State}
    (hfront : textArr + n ≤ s.frontier) :
    ∀ fuel k, n - (i + k) < fuel →
      let p := boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
        zExtendStep ((textArr, n), i) fuel (k, 1)
      let dist := arrLcpAux (fun j ↦ s.mem (textArr + j)) n i (n - (i + k)) k
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 2 * (dist + 1) ∧
      (Memory.spec 0).clientState s p = s ∧
      ((Memory.spec 0).clientResult s p).1 = k + dist ∧
      whileWork (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
        zExtendStep (fun _ _ ↦ 0) ((textArr, n), i) fuel (k, 1) s = dist + 1 := by
  intro fuel; induction fuel with
  | zero => intro k hlt; omega
  | succ fuel ih =>
    intro k hlt
    have hstep_hv : (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s
        (zExtendStep (((textArr, n), i), (k, 1)))) := by
      unfold zExtendStep; dsimp only
      by_cases hlt' : i + k < n
      · simp only [hlt', ↓reduceIte]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        split_ifs <;> exact validHistory_pure w _ _
      · simp only [hlt', ↓reduceIte]; exact validHistory_pure w _ _
    have hstep_st :
        (Memory.spec 0).clientState s (zExtendStep (((textArr, n), i), (k, 1))) = s := by
      unfold zExtendStep; dsimp only
      by_cases hlt' : i + k < n
      · simp only [hlt', ↓reduceIte]
        rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
        split_ifs <;> rw [StateTransitionSpec.clientState_pure]
      · simp only [hlt', ↓reduceIte]; rw [StateTransitionSpec.clientState_pure]
    have hstep_res : (Memory.spec 0).clientResult s (zExtendStep (((textArr, n), i), (k, 1))) =
        if i + k < n ∧ s.mem (textArr + k) = s.mem (textArr + (i + k)) then (k + 1, 1)
        else (k, 0) := by
      unfold zExtendStep; dsimp only
      by_cases hlt' : i + k < n
      · simp only [hlt', ↓reduceIte, true_and]
        rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
          StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read]
        split_ifs <;> simp only [StateTransitionSpec.clientResult_pure]
      · simp only [hlt', ↓reduceIte, false_and]; rw [StateTransitionSpec.clientResult_pure]
    have hstep_cost : memoryCost (zExtendStep (((textArr, n), i), (k, 1))) s ≤ 2 := by
      unfold zExtendStep; dsimp only
      by_cases hlt' : i + k < n
      · simp only [hlt', ↓reduceIte]
        rw [memoryCost_bind', memoryCost_read, clientState_read, clientResult_read,
          memoryCost_bind', memoryCost_read, clientState_read, clientResult_read]
        split_ifs <;> rw [memoryCost_pure]
      · simp only [hlt', ↓reduceIte, memoryCost_pure]; omega
    have hbw_unfold : boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          zExtendStep ((textArr, n), i) (fuel + 1) (k, 1) =
        zExtendStep (((textArr, n), i), (k, 1)) >>=
          boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
            zExtendStep ((textArr, n), i) fuel := by
      simp [boundedWhile]
    have hww_unfold : whileWork (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          zExtendStep (fun _ _ ↦ 0) ((textArr, n), i) (fuel + 1) (k, 1) s =
        0 + whileWork (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          zExtendStep (fun _ _ ↦ 0) ((textArr, n), i) fuel
          ((Memory.spec 0).clientResult s (zExtendStep (((textArr, n), i), (k, 1))))
          ((Memory.spec 0).clientState s (zExtendStep (((textArr, n), i), (k, 1)))) + 1 := by
      simp [whileWork]
    by_cases hcond : i + k < n ∧ s.mem (textArr + k) = s.mem (textArr + (i + k))
    · have hsub_eq : n - (i + k) = (n - (i + (k + 1))) + 1 := by omega
      have hdist : arrLcpAux (fun j ↦ s.mem (textArr + j)) n i (n - (i + k)) k =
          1 + arrLcpAux (fun j ↦ s.mem (textArr + j)) n i (n - (i + (k + 1))) (k + 1) := by
        rw [hsub_eq]; simp only [arrLcpAux, hcond.1, hcond.2, and_self, ↓reduceIte]
      have hstep_res' : (Memory.spec 0).clientResult s
          (zExtendStep (((textArr, n), i), (k, 1))) = (k + 1, 1) := by
        rw [hstep_res]; simp only [hcond.1, hcond.2, and_self, ↓reduceIte]
      have ih' := ih (k + 1) (by omega)
      rw [hdist]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hbw_unfold]; refine validHistory_bind_step hstep_hv ?_
        rw [hstep_st, hstep_res']; exact ih'.1
      · rw [hbw_unfold, memoryCost_bind', hstep_st, hstep_res']
        have := ih'.2.1; omega
      · rw [hbw_unfold, StateTransitionSpec.clientState_bind, hstep_st, hstep_res']
        exact ih'.2.2.1
      · rw [hbw_unfold, StateTransitionSpec.clientResult_bind, hstep_st, hstep_res', ih'.2.2.2.1]
        omega
      · rw [hww_unfold, hstep_st, hstep_res', ih'.2.2.2.2]; omega
    · have hdist : arrLcpAux (fun j ↦ s.mem (textArr + j)) n i (n - (i + k)) k = 0 := by
        cases hq : n - (i + k) with
        | zero => rfl
        | succ m => unfold arrLcpAux; simp [hcond]
      have hstep_res' :
          (Memory.spec 0).clientResult s (zExtendStep (((textArr, n), i), (k, 1))) = (k, 0) := by
        rw [hstep_res]; simp only [hcond, ↓reduceIte]
      have hstop_bw : boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
            zExtendStep ((textArr, n), i) fuel (k, 0) = pure (k, 0) := by
        cases fuel <;> simp [boundedWhile]
      have hstop_ww : whileWork (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
            zExtendStep (fun _ _ ↦ 0) ((textArr, n), i) fuel (k, 0) s = 0 := by
        cases fuel <;> simp [whileWork]
      rw [hdist]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hbw_unfold]; refine validHistory_bind_step hstep_hv ?_
        rw [hstep_st, hstep_res', hstop_bw]; exact validHistory_pure w _ _
      · rw [hbw_unfold, memoryCost_bind', hstep_st, hstep_res', hstop_bw, memoryCost_pure]; omega
      · rw [hbw_unfold, StateTransitionSpec.clientState_bind, hstep_st, hstep_res',
          hstop_bw, StateTransitionSpec.clientState_pure]
      · rw [hbw_unfold, StateTransitionSpec.clientResult_bind, hstep_st, hstep_res',
          hstop_bw, StateTransitionSpec.clientResult_pure]; omega
      · rw [hww_unfold, hstep_st, hstep_res', hstop_ww]

/-- Exact specification of `zExtendProg`. -/
theorem zExtendProg_spec {w textArr n i k0 : ℕ} {s : Memory.State}
    (hfront : textArr + n ≤ s.frontier) :
    let d := (((textArr, n), i), k0)
    let dist := arrLcpAux (fun j ↦ s.mem (textArr + j)) n i (n - (i + k0)) k0
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (zExtendProg d)) ∧
    memoryCost (zExtendProg d) s ≤ 2 * (dist + 1) ∧
    (Memory.spec 0).clientState s (zExtendProg d) = s ∧
    (Memory.spec 0).clientResult s (zExtendProg d) = k0 + dist := by
  have h := zExtendLoop_spec (w := w) (textArr := textArr) (n := n) (i := i) (s := s)
    hfront (n + 1) k0 (by omega)
  unfold zExtendProg; dsimp only
  refine ⟨validHistory_bind_step h.1 (validHistory_pure w _ _),
    by rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact h.2.1,
    by rw [StateTransitionSpec.clientState_bind, h.2.2.1, StateTransitionSpec.clientState_pure],
    by rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
       exact h.2.2.2.1⟩

private theorem clientState_zExtendStep (textArr n i : ℕ) (st : ℕ × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (zExtendStep (((textArr, n), i), st)) = s := by
  unfold zExtendStep; dsimp only; split_ifs
  · rw [StateTransitionSpec.clientState_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientState_bind, clientState_read, clientResult_read]
    split_ifs <;> rw [StateTransitionSpec.clientState_pure]
  · rw [StateTransitionSpec.clientState_pure]

private theorem clientResult_zExtendStep_eq_of_mem (textArr n i : ℕ) (st : ℕ × ℕ)
    {s1 s2 : Memory.State} (h : s1.mem = s2.mem) :
    (Memory.spec 0).clientResult s1 (zExtendStep (((textArr, n), i), st)) =
      (Memory.spec 0).clientResult s2 (zExtendStep (((textArr, n), i), st)) := by
  unfold zExtendStep; dsimp only; split_ifs
  · rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
      StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read, h]
    split_ifs <;> simp only [StateTransitionSpec.clientResult_pure]
  · rfl

private theorem clientState_zExtendProg (d : ((ℕ × ℕ) × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (zExtendProg d) = s := by
  rcases d with ⟨⟨⟨textArr, n⟩, i⟩, k0⟩
  unfold zExtendProg; dsimp only
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]
  have hind : ∀ fuel st,
      (Memory.spec 0).clientState s
        (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
          zExtendStep ((textArr, n), i) fuel st) = s := by
    intro fuel; induction fuel with
    | zero => intro _; rfl
    | succ fuel ih =>
      intro st; simp only [boundedWhile]; split_ifs
      · rw [StateTransitionSpec.clientState_bind, clientState_zExtendStep]; exact ih _
      · rfl
  exact hind _ _

private theorem clientResult_zExtendProg_eq (textArr n i k0 : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientResult s (zExtendProg (((textArr, n), i), k0)) =
      k0 + arrLcpAux (fun j ↦ s.mem (textArr + j)) n i (n - (i + k0)) k0 := by
  have hsp := (zExtendProg_spec (w := 0) (textArr := textArr) (n := n) (i := i) (k0 := k0)
    (s := ⟨s.mem, textArr + n⟩) le_rfl).2.2.2
  have hmem_ind : (Memory.spec 0).clientResult s (zExtendProg (((textArr, n), i), k0)) =
      (Memory.spec 0).clientResult ⟨s.mem, textArr + n⟩ (zExtendProg (((textArr, n), i), k0)) := by
    unfold zExtendProg; dsimp only
    rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure,
      StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientResult_pure]
    congr 1
    have hind : ∀ fuel st (sA sB : Memory.State), sA.mem = sB.mem →
        (Memory.spec 0).clientResult sA
          (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
            zExtendStep ((textArr, n), i) fuel st) =
        (Memory.spec 0).clientResult sB
          (boundedWhile (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2)
            zExtendStep ((textArr, n), i) fuel st) := by
      intro fuel; induction fuel with
      | zero => intro _ _ _ _; rfl
      | succ fuel ihf =>
        intro st sA sB hmeq
        simp only [boundedWhile]; split_ifs
        · rw [StateTransitionSpec.clientResult_bind, clientState_zExtendStep,
            StateTransitionSpec.clientResult_bind, clientState_zExtendStep,
            clientResult_zExtendStep_eq_of_mem textArr n i st hmeq]
          exact ihf _ sA sB hmeq
        · rfl
    exact hind _ _ s ⟨s.mem, textArr + n⟩ rfl
  exact hmem_ind.trans hsp

/-- Uniform `Realizes .exact` certificate for `zExtendProg`. -/
theorem realizes_zExtendProg :
    Realizes .exact zExtendProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d _ ↦
        let (((textArr, n), i), k0) := d
        1 ≤ w ∧ i + k0 ≤ n ∧ Fits w (textArr + n + 1))
      (fun d s ↦
        let (((textArr, n), i), k0) := d
        arrLcpAux (fun j ↦ s.mem (textArr + j)) n i (n - (i + k0)) k0 + 1) := by
  unfold zExtendProg zExtendStep
  realize
  · rcases d with ⟨⟨⟨textArr, n⟩, i⟩, k0⟩
    rcases h with ⟨hw1, _, hfit⟩
    exact hfit.of_le (by omega)
  · rcases d with ⟨⟨⟨textArr, n⟩, i⟩, k0⟩
    rcases h with ⟨hw1, hik, hfit⟩
    apply whileSafe_of_measure (δ := (ℕ × ℕ) × ℕ) (σ := ℕ × ℕ)
      (guard := fun _ st ↦ 0 < st.2)
      (body := fun p ↦
        if p.1.2 + p.2.1 < p.1.1.2 then do
          let a ← Memory.read (p.1.1.1 + p.2.1)
          let b ← Memory.read (p.1.1.1 + (p.1.2 + p.2.1))
          if a = b then pure (p.2.1 + 1, 1) else pure (p.2.1, 0)
        else pure (p.2.1, 0))
      (I := fun st _ ↦ i + st.1 ≤ n ∧ st.2 ≤ 1)
      (rank := fun st _ ↦ (n - (i + st.1)) + st.2)
    · intro st _ ⟨_, _⟩ hrank; omega
    · intro st s' ⟨hI1, hI2⟩ hgd _
      refine ⟨?_, ?_, ?_⟩
      · dsimp only
        refine ⟨hfit.of_le (by omega), ?_⟩
        by_cases hlt : i + st.1 < n
        · simp only [hlt, ↓reduceIte]
          refine ⟨hfit.of_le (by omega), hfit.of_le (by omega), ?_⟩
          by_cases heq : s'.mem (textArr + st.1) = s'.mem (textArr + (i + st.1))
          · simp only [heq, ↓reduceIte]
            repeat' first
              | apply And.intro
              | exact Nat.one_lt_two_pow (by omega)
              | exact hfit.of_le (by omega)
          · simp only [heq, ↓reduceIte]
        · simp only [hlt, ↓reduceIte]
      · dsimp only
        by_cases hlt : i + st.1 < n
        · simp only [hlt, ↓reduceIte, StateTransitionSpec.clientResult_bind, clientResult_read]
          split_ifs <;> simp only [StateTransitionSpec.clientResult_pure] <;> omega
        · simp only [hlt, ↓reduceIte, StateTransitionSpec.clientResult_pure]; omega
      · dsimp only
        by_cases hlt : i + st.1 < n
        · simp only [hlt, ↓reduceIte, StateTransitionSpec.clientResult_bind, clientResult_read]
          split_ifs <;> simp only [StateTransitionSpec.clientResult_pure] <;> omega
        · simp only [hlt, ↓reduceIte, StateTransitionSpec.clientResult_pure]; omega
    · exact ⟨hik, le_rfl⟩
    · dsimp only; omega
  · rcases d with ⟨⟨⟨textArr, n⟩, i⟩, k0⟩
    rcases h with ⟨_, hik, _⟩
    dsimp only
    have hstep_eq : (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) ↦
          if p.1.2 + p.2.1 < p.1.1.2 then do
            let a ← Memory.read (p.1.1.1 + p.2.1)
            let b ← Memory.read (p.1.1.1 + (p.1.2 + p.2.1))
            if a = b then pure (p.2.1 + 1, 1) else pure (p.2.1, 0)
          else pure (p.2.1, 0)) = zExtendStep := by
      funext ⟨⟨⟨_, _⟩, _⟩, ⟨_, _⟩⟩; rfl
    rw [hstep_eq]
    exact le_of_eq (by
      have hdummy := (zExtendLoop_spec (w := 0) (textArr := textArr) (n := n) (i := i)
        (s := ⟨s.mem, textArr + n⟩) le_rfl (n + 1) k0 (by omega)).2.2.2.2
      have hind : ∀ fuel st (s1 s2 : Memory.State), s1.mem = s2.mem →
          whileWork (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2) zExtendStep (fun _ _ ↦ 0)
            ((textArr, n), i) fuel st s1 =
          whileWork (fun (_ : (ℕ × ℕ) × ℕ) (st : ℕ × ℕ) ↦ 0 < st.2) zExtendStep (fun _ _ ↦ 0)
            ((textArr, n), i) fuel st s2 := by
        intro fuel; induction fuel with
        | zero => intro _ _ _ _; rfl
        | succ fuel ih =>
          intro st s1 s2 hmeq
          simp only [whileWork]; split_ifs
          · rw [clientState_zExtendStep, clientState_zExtendStep,
              clientResult_zExtendStep_eq_of_mem textArr n i st hmeq, ih _ s1 s2 hmeq]
          · rfl
      exact (hind (n + 1) (k0, 1) s ⟨s.mem, textArr + n⟩ rfl).trans hdummy)

/-- Helper computing the Z-box initial match length `k0` at index `i`. -/
@[expose] def linearZK0Prog (p : (ℕ × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ :=
  let ((Zval, i), (L, R)) := p
  if i < R then do
    let zM ← Memory.read (Zval + (i - L))
    pure (min zM (R - i))
  else pure 0

/-- Uniform `Realizes .exact` certificate for `linearZK0Prog`. -/
private theorem realizes_linearZK0Prog :
    Realizes .exact linearZK0Prog
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w p _ ↦
        let ((Zval, i), (L, R)) := p
        1 ≤ w ∧ (i < R → L ≤ i ∧ Fits w (Zval + (i - L) + 1) ∧ Fits w (R - i + 1)))
      (fun _ _ ↦ 0) := by
  unfold linearZK0Prog
  realize
  all_goals
    rcases d with ⟨⟨Zval, i⟩, ⟨L, R⟩⟩
    rcases h with ⟨hw1, hcond⟩
    dsimp only at *
    obtain ⟨hLi, hfitA, hfitR⟩ := hcond (by assumption)
    first
      | omega
      | exact hfitA.of_le (by omega)

/-- One outer iteration of Gusfield's `O(n)` Z-algorithm at index `i`, maintaining `(i, (L, R))`. -/
@[expose] def linearZStep (p : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ))) : Memory.Prog (ℕ × (ℕ × ℕ)) :=
  let (((textArr, Zval), n), (i, (L, R))) := p
  do
    let k0 ← linearZK0Prog ((Zval, i), (L, R))
    let k ← zExtendProg (((textArr, n), i), k0)
    Memory.write (Zval + i) k
    if R < i + k then pure (i + 1, (i, i + k))
    else pure (i + 1, (L, R))

/-- Gusfield's `O(n)` Z-algorithm: allocates `pos[0..n)` (`pos[i] = i`) and `Z[0..n)` (`Z[i] =
arrLcp (textArr[·]) n i`), returning `(pos, Z)`. -/
@[expose] def linearZProg (d : ℕ × ℕ) : Memory.Prog (ℕ × ℕ) :=
  let (textArr, n) := d
  do
    let pos ← Memory.alloc n
    let Zval ← Memory.alloc n
    let _ ← initRangeProg (pos, n)
    Memory.write Zval n
    let _ ← iterate linearZStep ((textArr, Zval), n) (n - 1) (1, (0, 0))
    pure (pos, Zval)

/-- Exact specification of `linearZProg` on any unpacked array `textArr[0..n)`. -/
theorem linearZProg_spec {w textArr n : ℕ} {s : Memory.State}
    (hn1 : 1 ≤ n) (hfront : textArr + n ≤ s.frontier)
    (hfitF : Fits w (s.frontier + 2 * n + 2)) :
    let res := (Memory.spec 0).clientResult s (linearZProg (textArr, n))
    let s' := (Memory.spec 0).clientState s (linearZProg (textArr, n))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (linearZProg (textArr, n))) ∧
    memoryCost (linearZProg (textArr, n)) s ≤ 10 * n + 4 ∧
    res = (s.frontier, s.frontier + n) ∧
    s'.frontier = s.frontier + 2 * n ∧
    (∀ a < s.frontier, s'.mem a = s.mem a) ∧
    (∀ i < n, s'.mem (res.1 + i) = i) ∧
    ∀ i < n, s'.mem (res.2 + i) = arrLcp (fun j ↦ s.mem (textArr + j)) n i := by
  set pos := s.frontier
  set Zval := s.frontier + n
  set s1 := (Memory.spec 0).clientState s (Memory.alloc n)
  set s2 := (Memory.spec 0).clientState s1 (Memory.alloc n)
  set s3 := (Memory.spec 0).clientState s2 (iterate initRangeStep pos n 0)
  set s4 := (Memory.spec 0).clientState s3 (Memory.write Zval n)
  have hs1_fr : s1.frontier = s.frontier + n := rfl
  have hs2_fr : s2.frontier = s.frontier + 2 * n := by change s.frontier + n + n = _; omega
  have hs2_pres : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦ by
    have h1 : s1.mem a = s.mem a := by
      change clear s.mem s.frontier n a = s.mem a; unfold clear; split_ifs <;> omega
    have h2 : s2.mem a = s1.mem a := by
      change clear s1.mem s1.frontier n a = s1.mem a; unfold clear; rw [hs1_fr]; split_ifs <;> omega
    exact h2.trans h1
  have hIr := initRange_spec (w := w) (ord := pos) (M := n) (s := s2) (by omega)
    (hfitF.of_le (by omega))
  have hIm := initRange_mem pos n s2
  have hs3_fr : s3.frontier = s.frontier + 2 * n := hIm.1.trans hs2_fr
  have hs4_fr : s4.frontier = s.frontier + 2 * n := hs3_fr
  have hs4_pres : ∀ a < s.frontier, s4.mem a = s.mem a := fun a ha ↦ by
    change Function.update s3.mem Zval n a = s.mem a
    rw [Function.update_of_ne (by omega)]
    exact (hIm.2.1 a (Or.inl ha)).trans (hs2_pres a ha)
  have hs4_pos : ∀ j < n, s4.mem (pos + j) = j := fun j hj ↦ by
    change Function.update s3.mem Zval n (pos + j) = j
    rw [Function.update_of_ne (by omega)]; exact hIm.2.2 j hj
  have hs4_Z0 : s4.mem Zval = arrLcp (fun j ↦ s.mem (textArr + j)) n 0 := by
    have hself : arrLcp (fun j ↦ s.mem (textArr + j)) n 0 = n := by
      have hsp := arrLcpAux_spec (fun j ↦ s.mem (textArr + j)) n 0 n 0 (by omega)
      have hle := arrLcpAux_le_sub (fun j ↦ s.mem (textArr + j)) n 0 n 0
      unfold arrLcp
      rcases hsp.2 with h1 | ⟨_, h2⟩
      · omega
      · exact absurd rfl h2
    rw [hself]; change Function.update s3.mem Zval n Zval = n; exact Function.update_self _ _ _
  set f := fun j ↦ s.mem (textArr + j)
  have hloop : ∀ rem i L R (sc : Memory.State),
      1 ≤ i → i + rem = n → L ≤ R → R ≤ n → (0 < R → 1 ≤ L ∧ L < i) →
      (∀ t < R - L, f t = f (L + t)) →
      sc.frontier = s.frontier + 2 * n →
      (∀ a < s.frontier + n, sc.mem a = s4.mem a) →
      (∀ j < i, sc.mem (Zval + j) = arrLcp f n j) →
      let p := iterate linearZStep ((textArr, Zval), n) rem (i, (L, R))
      let sEnd := (Memory.spec 0).clientState sc p
      (Memory.spec w).ValidHistory sc ((Memory.spec w).clientHistory sc p) ∧
      memoryCost p sc ≤ 4 * rem + 2 * (n - R) ∧
      sEnd.frontier = s.frontier + 2 * n ∧
      (∀ a < s.frontier + n, sEnd.mem a = s4.mem a) ∧
      ∀ j < n, sEnd.mem (Zval + j) = arrLcp f n j := by
    intro rem; induction rem with
    | zero =>
      intro i L R sc hi1 hir _ _ _ _ hfr hpre hZ
      have hin : i = n := by omega
      subst hin
      exact ⟨validHistory_pure w sc _, by simp [iterate, memoryCost_pure], hfr, hpre, hZ⟩
    | succ rem ih =>
      intro i L R sc hi1 hir hLR hRn hLi hbox hfr hpre hZ
      have hi_lt : i < n := by omega
      have hf_eq : ∀ j < n, sc.mem (textArr + j) = f j := fun j hj ↦
        (hpre _ (by omega)).trans (hs4_pres _ (by omega))
      have haux_eq : ∀ k fuel,
          arrLcpAux (fun j ↦ sc.mem (textArr + j)) n i fuel k = arrLcpAux f n i fuel k := by
        intro k fuel; induction fuel generalizing k with
        | zero => rfl
        | succ fuel ihf =>
          unfold arrLcpAux
          by_cases hlt : i + k < n
          · rw [hf_eq k (by omega), hf_eq (i + k) hlt]
            split_ifs
            · rw [ihf (k + 1)]
            · rfl
          · simp [hlt]
      set k0 := if i < R then min (arrLcp f n (i - L)) (R - i) else 0
      have hk0_spec : (∀ t < k0, i + t < n ∧ f t = f (i + t)) ∧
          (i < R → arrLcp f n (i - L) < R - i → arrLcpAux f n i n k0 = 0) := by
        dsimp only [k0]; split_ifs with hiR
        · have hL_lt : L < i := (hLi (by omega)).2
          have hg := gusfield_zbox_step hLR hRn hL_lt hiR hbox
          exact ⟨hg.1, fun _ hlt ↦ hg.2 hlt⟩
        · exact ⟨fun t ht ↦ by omega, fun h ↦ absurd h hiR⟩
      set dist := arrLcpAux f n i (n - (i + k0)) k0
      have hdist_eq : arrLcpAux (fun j ↦ sc.mem (textArr + j)) n i (n - (i + k0)) k0 = dist :=
        haux_eq k0 (n - (i + k0))
      have hk_eq : k0 + dist = arrLcp f n i :=
        (arrLcp_eq_add_arrLcpAux hk0_spec.1 le_rfl).symm
      have hk_le_n : k0 + dist ≤ n := by
        have hle0 := arrLcpAux_le_sub f n i n 0
        have hdef : arrLcp f n i = arrLcpAux f n i n 0 := rfl
        omega
      have hdist_tele : dist ≤ max R (i + (k0 + dist)) - R := by
        by_cases hiR : i < R
        · by_cases hlt : arrLcp f n (i - L) < R - i
          · have h0 := hk0_spec.2 hiR hlt
            have h0' : dist = 0 :=
              (arrLcpAux_fuel_irrel f n i (n - (i + k0)) n k0 le_rfl (by omega)).trans h0
            omega
          · have hk0_eq' : k0 = R - i := by
              dsimp only [k0]; simp only [hiR, ↓reduceIte]; exact Nat.min_eq_right (by omega)
            omega
        · have hk0_eq' : k0 = 0 := by dsimp only [k0]; simp only [hiR, ↓reduceIte]
          omega
      have hk0_prog_hv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc (linearZK0Prog ((Zval, i), (L, R)))) := by
        unfold linearZK0Prog; dsimp only; split_ifs with hiR
        · have hL_lt := hLi (by omega)
          exact validHistory_read_bind (by omega) (validHistory_pure w _ _)
        · exact validHistory_pure w _ _
      have hk0_prog_st : (Memory.spec 0).clientState sc (linearZK0Prog ((Zval, i), (L, R))) =
          sc := by
        unfold linearZK0Prog; dsimp only; split_ifs
        · rw [StateTransitionSpec.clientState_bind, clientState_read,
            StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientState_pure]
      have hk0_prog_res : (Memory.spec 0).clientResult sc (linearZK0Prog ((Zval, i), (L, R))) =
          k0 := by
        unfold linearZK0Prog; dsimp only [k0]; split_ifs with hiR
        · have hL_lt := hLi (by omega)
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientResult_pure, hZ (i - L) (by omega)]
        · rw [StateTransitionSpec.clientResult_pure]
      have hk0_prog_cost : memoryCost (linearZK0Prog ((Zval, i), (L, R))) sc ≤ 1 := by
        unfold linearZK0Prog; dsimp only; split_ifs
        · rw [memoryCost_bind', memoryCost_read, clientState_read, memoryCost_pure]
        · rw [memoryCost_pure]; exact Nat.zero_le 1
      have hext := zExtendProg_spec (w := w) (textArr := textArr) (n := n) (i := i) (k0 := k0)
        (s := sc) (by omega)
      rw [hdist_eq] at hext
      set L' := if R < i + (k0 + dist) then i else L
      set R' := if R < i + (k0 + dist) then i + (k0 + dist) else R
      have hhv : (Memory.spec w).ValidHistory sc
          ((Memory.spec w).clientHistory sc (linearZStep (((textArr, Zval), n), (i, (L, R))))) := by
        unfold linearZStep; dsimp only
        refine validHistory_bind_step hk0_prog_hv ?_
        rw [hk0_prog_st, hk0_prog_res]
        refine validHistory_bind_step hext.1 ?_
        rw [hext.2.2.1, hext.2.2.2]
        refine validHistory_write_bind (by omega) (hfitF.of_le (by omega)) ?_
        split_ifs <;> exact validHistory_pure w _ _
      have hst : (Memory.spec 0).clientState sc
          (linearZStep (((textArr, Zval), n), (i, (L, R)))) =
          ⟨Function.update sc.mem (Zval + i) (arrLcp f n i), sc.frontier⟩ := by
        unfold linearZStep; dsimp only
        rw [StateTransitionSpec.clientState_bind, hk0_prog_st, hk0_prog_res,
          StateTransitionSpec.clientState_bind, hext.2.2.1, hext.2.2.2, hk_eq,
          StateTransitionSpec.clientState_bind, clientState_write]
        split_ifs <;> rw [StateTransitionSpec.clientState_pure]
      have hres : (Memory.spec 0).clientResult sc
          (linearZStep (((textArr, Zval), n), (i, (L, R)))) = (i + 1, (L', R')) := by
        unfold linearZStep; dsimp only
        rw [StateTransitionSpec.clientResult_bind, hk0_prog_st, hk0_prog_res,
          StateTransitionSpec.clientResult_bind, hext.2.2.1, hext.2.2.2,
          StateTransitionSpec.clientResult_bind, clientState_write]
        dsimp only [L', R']; split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
      have hcost : memoryCost (linearZStep (((textArr, Zval), n), (i, (L, R)))) sc ≤
          4 + 2 * (R' - R) := by
        unfold linearZStep; dsimp only
        rw [memoryCost_bind', hk0_prog_st, hk0_prog_res,
          memoryCost_bind', hext.2.2.1, hext.2.2.2,
          memoryCost_bind', memoryCost_write, clientState_write]
        have hc2 := hext.2.1
        have hR'_eq : R' = max R (i + (k0 + dist)) := by dsimp only [R']; split_ifs <;> omega
        split_ifs <;> (rw [memoryCost_pure]; omega)
      have hbox' : ∀ t < R' - L', f t = f (L' + t) := by
        dsimp only [L', R']; split_ifs with hlt
        · intro t ht
          have hsp := arrLcpAux_spec f n i n 0 (by omega)
          have ht' : t < arrLcp f n i := by omega
          simpa using (hsp.1 t ht').2
        · exact hbox
      have hRn' : R' ≤ n := by
        dsimp only [R']; split_ifs
        · have hle0 := arrLcpAux_le_sub f n i n 0
          have hdef : arrLcp f n i = arrLcpAux f n i n 0 := rfl
          omega
        · exact hRn
      set sNext : Memory.State :=
        ⟨Function.update sc.mem (Zval + i) (arrLcp f n i), sc.frontier⟩
      have ih' := ih (i + 1) L' R' sNext (by omega) (by omega)
        (by dsimp only [L', R']; split_ifs <;> omega) hRn'
        (fun hpos ↦ by dsimp only [L', R'] at hpos ⊢; split_ifs at hpos ⊢ <;> omega)
        hbox' hfr
        (fun a ha ↦ by dsimp only [sNext]; rw [Function.update_of_ne (by omega)]; exact hpre a ha)
        (fun j hj ↦ by
          dsimp only [sNext]
          by_cases hji : j = i
          · subst hji; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hZ j (by omega))
      rw [show iterate linearZStep ((textArr, Zval), n) (rem + 1) (i, (L, R)) =
            linearZStep (((textArr, Zval), n), (i, (L, R))) >>=
              iterate linearZStep ((textArr, Zval), n) rem from rfl]
      have hRR' : R ≤ R' := by dsimp only [R']; split_ifs <;> omega
      exact ⟨validHistory_bind_step hhv (by rw [hst, hres]; exact ih'.1),
        by rw [memoryCost_bind', hst, hres]; have := ih'.2.1; omega,
        by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.1,
        fun a ha ↦ by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.1 a ha,
        fun j hj ↦ by rw [StateTransitionSpec.clientState_bind, hst, hres]; exact ih'.2.2.2.2 j hj⟩
  have hL := hloop (n - 1) 1 0 0 s4 le_rfl (by omega) le_rfl (Nat.zero_le n) (fun h ↦ by omega)
    (fun _ h ↦ by omega) hs4_fr (fun _ _ ↦ rfl) (fun j hj ↦ by
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hs4_Z0)
  have ha1 : (Memory.spec 0).clientResult s (Memory.alloc n) = pos := rfl
  have ha2 : (Memory.spec 0).clientResult s1 (Memory.alloc n) = Zval := rfl
  have hres_all : (Memory.spec 0).clientResult s (linearZProg (textArr, n)) = (pos, Zval) := by
    unfold linearZProg; dsimp only
    repeat (rw [StateTransitionSpec.clientResult_bind])
    exact StateTransitionSpec.clientResult_pure _ _
  have hst_all : (Memory.spec 0).clientState s (linearZProg (textArr, n)) =
      (Memory.spec 0).clientState s4
        (iterate linearZStep ((textArr, Zval), n) (n - 1) (1, (0, 0))) := by
    unfold linearZProg; dsimp only
    rw [StateTransitionSpec.clientState_bind, ha1, StateTransitionSpec.clientState_bind, ha2,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_pure]; rfl
  refine ⟨?_, ?_, hres_all, ?_, ?_, ?_, ?_⟩
  · unfold linearZProg; dsimp only
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by omega))) ?_
    change (Memory.spec w).ValidHistory s1 _
    refine validHistory_bind_step (validHistory_alloc (hfitF.of_le (by rw [hs1_fr]; omega))) ?_
    change (Memory.spec w).ValidHistory s2 _
    refine validHistory_bind_step hIr.1 ?_
    change (Memory.spec w).ValidHistory s3 _
    refine validHistory_write_bind (by omega) (hfitF.of_le (by omega)) ?_
    change (Memory.spec w).ValidHistory s4 _
    exact validHistory_bind_step hL.1 (validHistory_pure w _ _)
  · unfold linearZProg; dsimp only
    rw [memoryCost_bind', memoryCost_alloc, ha1, memoryCost_bind', memoryCost_alloc, ha2,
      memoryCost_bind', memoryCost_bind', memoryCost_write, memoryCost_bind',
      memoryCost_pure, Nat.add_zero]
    change (n + 1) + ((n + 1) + (memoryCost _ s2 + (1 + memoryCost _ s4))) ≤ _
    have c1 : memoryCost (initRangeProg (pos, n)) s2 ≤ n := hIr.2
    have c2 := hL.2.1; omega
  · rw [hst_all, hL.2.2.1]
  · intro a ha; rw [hst_all]; exact (hL.2.2.2.1 a (by omega)).trans (hs4_pres a ha)
  · intro i hi; rw [hres_all, hst_all]; exact (hL.2.2.2.1 _ (by omega)).trans (hs4_pos i hi)
  · intro i hi; rw [hres_all, hst_all]; exact hL.2.2.2.2 i hi

/-- Uniform `Realizes .exact` certificate for `linearZProg` (`work = 4 * n`). -/
theorem realizes_linearZProg :
    Realizes .exact linearZProg
      (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w d s ↦
        let (textArr, n) := d
        1 ≤ w ∧ 1 ≤ n ∧ textArr + n ≤ s.frontier ∧ Fits w (s.frontier + 2 * n + 2))
      (fun d _ ↦ 4 * d.2) := by
  unfold linearZProg linearZStep
  realize [realizes_initRangeProg, realizes_linearZK0Prog, realizes_zExtendProg]
  all_goals
    try (
      rcases d with ⟨textArr, n⟩
      rcases h with ⟨hw1, hn1, hfront, hfitF⟩
      try dsimp only
      first
        | exact Nat.one_lt_two_pow (by omega)
        | exact hfitF.of_le (by omega)
        | omega)
  -- Main Gusfield loop (`linearZStep`) safety
  · rcases d with ⟨textArr, n⟩
    rcases h with ⟨hw1, hn1, hfront, hfitF⟩
    set pos := s.frontier
    set Zval := s.frontier + n
    set s1 := (Memory.spec 0).clientState s (Memory.alloc n)
    set s2 := (Memory.spec 0).clientState s1 (Memory.alloc n)
    set s3 := (Memory.spec 0).clientState s2 (iterate initRangeStep pos n 0)
    set s4 := (Memory.spec 0).clientState s3 (Memory.write Zval n)
    change iterationSafe _ _ _ _ _ _ s4
    set f := fun j ↦ s.mem (textArr + j)
    have hs1_fr : s1.frontier = s.frontier + n := rfl
    have hs2_pres : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦ by
      have h1 : s1.mem a = s.mem a := by
        change clear s.mem s.frontier n a = s.mem a; unfold clear; split_ifs <;> omega
      have h2 : s2.mem a = s1.mem a := by
        change clear s1.mem s1.frontier n a = s1.mem a; unfold clear; rw [hs1_fr]
        split_ifs <;> omega
      exact h2.trans h1
    have hIm := initRange_mem pos n s2
    have hs4_pres : ∀ a < s.frontier, s4.mem a = s.mem a := fun a ha ↦ by
      change Function.update s3.mem Zval n a = s.mem a
      rw [Function.update_of_ne (by omega)]
      exact (hIm.2.1 a (Or.inl ha)).trans (hs2_pres a ha)
    have hs4_Z0 : s4.mem Zval = arrLcp f n 0 := by
      have hself : arrLcp f n 0 = n := by
        have hsp := arrLcpAux_spec f n 0 n 0 (by omega)
        have hle := arrLcpAux_le_sub f n 0 n 0
        unfold arrLcp
        rcases hsp.2 with h1 | ⟨_, h2⟩
        · omega
        · exact absurd rfl h2
      rw [hself]; change Function.update s3.mem Zval n Zval = n; exact Function.update_self _ _ _
    apply iterationSafe_of_stepInv (I := fun rem (st : ℕ × (ℕ × ℕ)) sc ↦
      1 ≤ st.1 ∧ st.1 + rem = n ∧ st.2.1 ≤ st.2.2 ∧ st.2.2 ≤ n ∧
      (0 < st.2.2 → 1 ≤ st.2.1 ∧ st.2.1 < st.1) ∧ (∀ t < st.2.2 - st.2.1, f t = f (st.2.1 + t)) ∧
      (∀ a < s.frontier, sc.mem a = s.mem a) ∧
      (∀ j < st.1, sc.mem (Zval + j) = arrLcp f n j))
    · intro rem ⟨i, L, R⟩ sc ⟨hi1, hir, hLR, hRn, hLi, hbox, hpre, hZ⟩
      dsimp only at hi1 hir hLR hRn hLi hbox hZ
      have hi_lt : i < n := by omega
      have hf_eq : ∀ j < n, sc.mem (textArr + j) = f j := fun j hj ↦ hpre _ (by omega)
      have haux_eq : ∀ k fuel,
          arrLcpAux (fun j ↦ sc.mem (textArr + j)) n i fuel k = arrLcpAux f n i fuel k := by
        intro k fuel; induction fuel generalizing k with
        | zero => rfl
        | succ fuel ihf =>
          unfold arrLcpAux
          by_cases hlt : i + k < n
          · rw [hf_eq k (by omega), hf_eq (i + k) hlt]
            split_ifs
            · rw [ihf (k + 1)]
            · rfl
          · simp [hlt]
      set k0 := if i < R then min (arrLcp f n (i - L)) (R - i) else 0
      have hk0_prog_st : (Memory.spec 0).clientState sc (linearZK0Prog ((Zval, i), (L, R))) =
          sc := by
        unfold linearZK0Prog; dsimp only; split_ifs
        · rw [StateTransitionSpec.clientState_bind, clientState_read,
            StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientState_pure]
      have hk0_prog_res : (Memory.spec 0).clientResult sc (linearZK0Prog ((Zval, i), (L, R))) =
          k0 := by
        unfold linearZK0Prog; dsimp only [k0]; split_ifs with hiR
        · have hL_lt := hLi (by omega)
          rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
            StateTransitionSpec.clientResult_pure, hZ (i - L) (by omega)]
        · rw [StateTransitionSpec.clientResult_pure]
      have hk0_match : ∀ t < k0, i + t < n ∧ f t = f (i + t) := by
        dsimp only [k0]; split_ifs with hiR
        · exact (gusfield_zbox_step hLR hRn (hLi (by omega)).2 hiR hbox).1
        · intro t ht; omega
      have hk_res : (Memory.spec 0).clientResult sc (zExtendProg (((textArr, n), i), k0)) =
          arrLcp f n i := by
        rw [clientResult_zExtendProg_eq, haux_eq k0 (n - (i + k0))]
        exact (arrLcp_eq_add_arrLcpAux hk0_match le_rfl).symm
      have hk_le : i + arrLcp f n i ≤ n := by
        have hle0 := arrLcpAux_le_sub f n i n 0
        have hdef : arrLcp f n i = arrLcpAux f n i n 0 := rfl
        omega
      have hk0_le : i + k0 ≤ n := by dsimp only [k0]; split_ifs <;> omega
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hk0_prog_st, hk0_prog_res, hk_res]
        refine ⟨⟨hw1, fun hiR ↦ ?_⟩, ⟨hw1, hk0_le, hfitF.of_le (by omega)⟩,
          hfitF.of_le (by omega), hfitF.of_le (by omega), ?_⟩
        · have hL_lt := hLi (by omega)
          exact ⟨by omega, hfitF.of_le (by omega), hfitF.of_le (by omega)⟩
        · split_ifs
          · exact ⟨hfitF.of_le (by omega), hfitF.of_le (by omega)⟩
          · exact hfitF.of_le (by omega)
      · dsimp only
        rw [StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
          hk0_prog_st, hk0_prog_res, StateTransitionSpec.clientResult_bind,
          StateTransitionSpec.clientState_bind, clientState_zExtendProg, hk_res,
          StateTransitionSpec.clientResult_bind, StateTransitionSpec.clientState_bind,
          clientState_write]
        set L' := if R < i + arrLcp f n i then i else L
        set R' := if R < i + arrLcp f n i then i + arrLcp f n i else R
        have hres_if : (Memory.spec 0).clientResult
            ⟨Function.update sc.mem (Zval + i) (arrLcp f n i), sc.frontier⟩
            (if R < i + arrLcp f n i then pure (i + 1, (i, i + arrLcp f n i))
             else pure (i + 1, (L, R))) = (i + 1, (L', R')) := by
          dsimp only [L', R']; split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
        have hst_if : (Memory.spec 0).clientState
            ⟨Function.update sc.mem (Zval + i) (arrLcp f n i), sc.frontier⟩
            (if R < i + arrLcp f n i then pure (i + 1, (i, i + arrLcp f n i))
             else pure (i + 1, (L, R))) =
            ⟨Function.update sc.mem (Zval + i) (arrLcp f n i), sc.frontier⟩ := by
          split_ifs <;> rw [StateTransitionSpec.clientState_pure]
        rw [hres_if, hst_if]; dsimp only
        refine ⟨by omega, by omega, by dsimp only [L', R']; split_ifs <;> omega,
          by dsimp only [R']; split_ifs <;> omega,
          fun hpos ↦ by dsimp only [L', R'] at hpos ⊢; split_ifs at hpos ⊢ <;> omega,
          fun t ht ↦ ?_,
          fun a ha ↦ by rw [Function.update_of_ne (by omega)]; exact hpre a ha,
          fun j hj ↦ ?_⟩
        · dsimp only [L', R'] at ht ⊢; split_ifs at ht ⊢
          · have hsp := arrLcpAux_spec f n i n 0 (by omega)
            have hdef : arrLcp f n i = arrLcpAux f n i n 0 := rfl
            simpa using (hsp.1 t (by omega)).2
          · exact hbox t ht
        · by_cases hji : j = i
          · subst hji; rw [Function.update_self]
          · rw [Function.update_of_ne (by omega)]; exact hZ j (by omega)
    · refine ⟨le_rfl, by omega, le_rfl, Nat.zero_le n, fun h ↦ by dsimp only at h; omega,
        fun _ h ↦ by dsimp only at h; omega, hs4_pres, fun j hj ↦ ?_⟩
      dsimp only at hj
      have hj0 : j = 0 := by omega
      subst hj0; simpa using hs4_Z0
  -- Telescoping work bound: `n + iterationWork linearZStep ≤ 4 * n`.
  · rcases d with ⟨textArr, n⟩
    rcases h with ⟨hw1, hn1, hfront, hfitF⟩
    dsimp only
    set pos := s.frontier
    set Zval := s.frontier + n
    set s1 := (Memory.spec 0).clientState s (Memory.alloc n)
    set s2 := (Memory.spec 0).clientState s1 (Memory.alloc n)
    set s3 := (Memory.spec 0).clientState s2 (iterate initRangeStep pos n 0)
    set s4 := (Memory.spec 0).clientState s3 (Memory.write Zval n)
    set f := fun j ↦ s.mem (textArr + j)
    have hs1_fr : s1.frontier = s.frontier + n := rfl
    have hs2_pres : ∀ a < s.frontier, s2.mem a = s.mem a := fun a ha ↦ by
      have h1 : s1.mem a = s.mem a := by
        change clear s.mem s.frontier n a = s.mem a; unfold clear; split_ifs <;> omega
      have h2 : s2.mem a = s1.mem a := by
        change clear s1.mem s1.frontier n a = s1.mem a; unfold clear; rw [hs1_fr]
        split_ifs <;> omega
      exact h2.trans h1
    have hIm := initRange_mem pos n s2
    have hs4_pres : ∀ a < s.frontier, s4.mem a = s.mem a := fun a ha ↦ by
      change Function.update s3.mem Zval n a = s.mem a
      rw [Function.update_of_ne (by omega)]
      exact (hIm.2.1 a (Or.inl ha)).trans (hs2_pres a ha)
    have hs4_Z0 : s4.mem Zval = arrLcp f n 0 := by
      have hself : arrLcp f n 0 = n := by
        have hsp := arrLcpAux_spec f n 0 n 0 (by omega)
        have hle := arrLcpAux_le_sub f n 0 n 0
        unfold arrLcp
        rcases hsp.2 with h1 | ⟨_, h2⟩
        · omega
        · exact absurd rfl h2
      rw [hself]; change Function.update s3.mem Zval n Zval = n; exact Function.update_self _ _ _
    have hstep_eq : (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) ↦ do
          let k0 ← linearZK0Prog ((p.1.1.2, p.2.1), (p.2.2.1, p.2.2.2))
          let k ← zExtendProg (((p.1.1.1, p.1.2), p.2.1), k0)
          Memory.write (p.1.1.2 + p.2.1) k
          if p.2.2.2 < p.2.1 + k then pure (p.2.1 + 1, (p.2.1, p.2.1 + k))
          else pure (p.2.1 + 1, (p.2.2.1, p.2.2.2))) = linearZStep := by
      funext ⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨_, _⟩⟩⟩; rfl
    rw [hstep_eq]
    have htele : ∀ rem i L R (sc : Memory.State),
        1 ≤ i → i + rem = n → L ≤ R → R ≤ n → (0 < R → 1 ≤ L ∧ L < i) →
        (∀ t < R - L, f t = f (L + t)) →
        (∀ a < s.frontier, sc.mem a = s.mem a) →
        (∀ j < i, sc.mem (Zval + j) = arrLcp f n j) →
        iterationWork linearZStep
          (fun p sc' ↦
            arrLcpAux (fun j ↦ sc'.mem (textArr + j)) n p.2.1
              (n - (p.2.1 + (Memory.spec 0).clientResult sc'
                (linearZK0Prog ((Zval, p.2.1), (p.2.2.1, p.2.2.2)))))
              ((Memory.spec 0).clientResult sc'
                (linearZK0Prog ((Zval, p.2.1), (p.2.2.1, p.2.2.2)))) + 1)
          ((textArr, Zval), n) rem (i, (L, R)) sc ≤ 2 * rem + (n - R) := by
      intro rem; induction rem with
      | zero => intro _ _ _ _ _ _ _ _ _ _ _ _; simp [iterationWork]
      | succ rem ih =>
        intro i L R sc hi1 hir hLR hRn hLi hbox hpre hZ
        have hi_lt : i < n := by omega
        have hf_eq : ∀ j < n, sc.mem (textArr + j) = f j := fun j hj ↦ hpre _ (by omega)
        have haux_eq : ∀ k fuel,
            arrLcpAux (fun j ↦ sc.mem (textArr + j)) n i fuel k = arrLcpAux f n i fuel k := by
          intro k fuel; induction fuel generalizing k with
          | zero => rfl
          | succ fuel ihf =>
            unfold arrLcpAux
            by_cases hlt : i + k < n
            · rw [hf_eq k (by omega), hf_eq (i + k) hlt]
              split_ifs
              · rw [ihf (k + 1)]
              · rfl
            · simp [hlt]
        set k0 := if i < R then min (arrLcp f n (i - L)) (R - i) else 0
        have hk0_prog_st : (Memory.spec 0).clientState sc (linearZK0Prog ((Zval, i), (L, R))) =
            sc := by
          unfold linearZK0Prog; dsimp only; split_ifs
          · rw [StateTransitionSpec.clientState_bind, clientState_read,
              StateTransitionSpec.clientState_pure]
          · rw [StateTransitionSpec.clientState_pure]
        have hk0_prog_res : (Memory.spec 0).clientResult sc (linearZK0Prog ((Zval, i), (L, R))) =
            k0 := by
          unfold linearZK0Prog; dsimp only [k0]; split_ifs with hiR
          · have hL_lt := hLi (by omega)
            rw [StateTransitionSpec.clientResult_bind, clientState_read, clientResult_read,
              StateTransitionSpec.clientResult_pure, hZ (i - L) (by omega)]
          · rw [StateTransitionSpec.clientResult_pure]
        have hk0_spec : (∀ t < k0, i + t < n ∧ f t = f (i + t)) ∧
            (i < R → arrLcp f n (i - L) < R - i → arrLcpAux f n i n k0 = 0) := by
          dsimp only [k0]; split_ifs with hiR
          · have hg := gusfield_zbox_step hLR hRn (hLi (by omega)).2 hiR hbox
            exact ⟨hg.1, fun _ hlt ↦ hg.2 hlt⟩
          · exact ⟨fun t ht ↦ by omega, fun h ↦ absurd h hiR⟩
        set dist := arrLcpAux f n i (n - (i + k0)) k0
        have hk_eq : k0 + dist = arrLcp f n i :=
          (arrLcp_eq_add_arrLcpAux hk0_spec.1 le_rfl).symm
        have hk_res : (Memory.spec 0).clientResult sc (zExtendProg (((textArr, n), i), k0)) =
            arrLcp f n i := by
          rw [clientResult_zExtendProg_eq, haux_eq k0 (n - (i + k0))]; exact hk_eq
        set L' := if R < i + arrLcp f n i then i else L
        set R' := if R < i + arrLcp f n i then i + arrLcp f n i else R
        have hdist_tele : dist ≤ R' - R := by
          have hmax : dist ≤ max R (i + arrLcp f n i) - R := by
            by_cases hiR : i < R
            · by_cases hltM : arrLcp f n (i - L) < R - i
              · have h0 := hk0_spec.2 hiR hltM
                have h0' : dist = 0 :=
                  (arrLcpAux_fuel_irrel f n i (n - (i + k0)) n k0 le_rfl (by omega)).trans h0
                omega
              · have hk0_eq' : k0 = R - i := by
                  dsimp only [k0]; simp only [hiR, ↓reduceIte]; exact Nat.min_eq_right (by omega)
                omega
            · have hk0_eq' : k0 = 0 := by dsimp only [k0]; simp only [hiR, ↓reduceIte]
              omega
          dsimp only [R']; split_ifs <;> omega
        have hst : (Memory.spec 0).clientState sc
            (linearZStep (((textArr, Zval), n), (i, (L, R)))) =
            ⟨Function.update sc.mem (Zval + i) (arrLcp f n i), sc.frontier⟩ := by
          unfold linearZStep; dsimp only
          rw [StateTransitionSpec.clientState_bind, hk0_prog_st, hk0_prog_res,
            StateTransitionSpec.clientState_bind, clientState_zExtendProg, hk_res,
            StateTransitionSpec.clientState_bind, clientState_write]
          split_ifs <;> rw [StateTransitionSpec.clientState_pure]
        have hres : (Memory.spec 0).clientResult sc
            (linearZStep (((textArr, Zval), n), (i, (L, R)))) = (i + 1, (L', R')) := by
          unfold linearZStep; dsimp only
          rw [StateTransitionSpec.clientResult_bind, hk0_prog_st, hk0_prog_res,
            StateTransitionSpec.clientResult_bind, clientState_zExtendProg, hk_res,
            StateTransitionSpec.clientResult_bind, clientState_write]
          dsimp only [L', R']; split_ifs <;> rw [StateTransitionSpec.clientResult_pure]
        have hk_le : i + arrLcp f n i ≤ n := by
          have hle0 := arrLcpAux_le_sub f n i n 0
          have hdef : arrLcp f n i = arrLcpAux f n i n 0 := rfl
          omega
        have hRn' : R' ≤ n := by dsimp only [R']; split_ifs <;> omega
        have hRR' : R ≤ R' := by dsimp only [R']; split_ifs <;> omega
        set sNext : Memory.State :=
          ⟨Function.update sc.mem (Zval + i) (arrLcp f n i), sc.frontier⟩
        have ih' := ih (i + 1) L' R' sNext (by omega) (by omega)
          (by dsimp only [L', R']; split_ifs <;> omega) hRn'
          (fun hpos ↦ by dsimp only [L', R'] at hpos ⊢; split_ifs at hpos ⊢ <;> omega)
          (fun t ht ↦ by
            dsimp only [L', R'] at ht ⊢; split_ifs at ht ⊢
            · have hsp := arrLcpAux_spec f n i n 0 (by omega)
              have hdef : arrLcp f n i = arrLcpAux f n i n 0 := rfl
              simpa using (hsp.1 t (by omega)).2
            · exact hbox t ht)
          (fun a ha ↦ by dsimp only [sNext]; rw [Function.update_of_ne (by omega)]; exact hpre a ha)
          (fun j hj ↦ by
            dsimp only [sNext]
            by_cases hji : j = i
            · subst hji; rw [Function.update_self]
            · rw [Function.update_of_ne (by omega)]; exact hZ j (by omega))
        simp only [iterationWork]
        rw [hk0_prog_res, haux_eq k0 (n - (i + k0)), hst, hres]
        have hd_def : arrLcpAux f n i (n - (i + k0)) k0 = dist := rfl
        omega
    have hT := htele (n - 1) 1 0 0 s4 le_rfl (by omega) le_rfl (Nat.zero_le n) (fun h ↦ by omega)
      (fun _ h ↦ by omega) hs4_pres (fun j hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0; simpa using hs4_Z0)
    have hfn_eq : (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) ↦ fun sc' : Memory.State ↦
          arrLcpAux (fun j ↦ ((Memory.spec 0).clientState sc'
              (linearZK0Prog ((Zval, p.2.1), (p.2.2.1, p.2.2.2)))).mem (textArr + j))
            n p.2.1
            (n - (p.2.1 + (Memory.spec 0).clientResult sc'
              (linearZK0Prog ((Zval, p.2.1), (p.2.2.1, p.2.2.2)))))
            ((Memory.spec 0).clientResult sc'
              (linearZK0Prog ((Zval, p.2.1), (p.2.2.1, p.2.2.2)))) + 1) =
        (fun p : ((ℕ × ℕ) × ℕ) × (ℕ × (ℕ × ℕ)) ↦ fun sc' : Memory.State ↦
          arrLcpAux (fun j ↦ sc'.mem (textArr + j)) n p.2.1
            (n - (p.2.1 + (Memory.spec 0).clientResult sc'
              (linearZK0Prog ((Zval, p.2.1), (p.2.2.1, p.2.2.2)))))
            ((Memory.spec 0).clientResult sc'
              (linearZK0Prog ((Zval, p.2.1), (p.2.2.1, p.2.2.2)))) + 1) := by
      funext p sc'
      have hcs : (Memory.spec 0).clientState sc'
          (linearZK0Prog ((Zval, p.2.1), (p.2.2.1, p.2.2.2))) = sc' := by
        unfold linearZK0Prog; dsimp only; split_ifs
        · rw [StateTransitionSpec.clientState_bind, clientState_read,
            StateTransitionSpec.clientState_pure]
        · rw [StateTransitionSpec.clientState_pure]
      rw [hcs]
    change n + iterationWork linearZStep _ ((textArr, Zval), n) (n - 1) (1, (0, 0)) s4 ≤ 4 * n
    rw [hfn_eq]
    omega


end Papers.arxiv_2409_14559

end
