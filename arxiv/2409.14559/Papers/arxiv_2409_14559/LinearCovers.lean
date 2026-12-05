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

public import Papers.arxiv_2409_14559.LinearZ
public import Papers.arxiv_2409_14559.RadixSort
public import Papers.arxiv_2409_14559.SparseZCovers
import CslibFrontier.Computability.WordRAM.Realization.ProgFrame
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Packed-String Cover Collector (`arXiv:2409.14559`)

This module combines `unpackTextProg`, `linearZProg` (`LinearZ`), `radixSortIdxProg` (`RadixSort`),
and `dllCoversProg` (`SparseZCovers`) into the `O(n)` Word RAM cover-finding algorithm
`linearCoversProg`, used as the small-`c` / large-alphabet fallback when
`Nat.log 2 n / (6 * charBits σ) < 2`.

## Main definitions

* `Papers.arxiv_2409_14559.linearCoversProg`: combines `unpackTextProg`, `linearZProg`,
  `radixSortIdxProg`, and `dllCoversProg` to fill a dyadic AP buffer with all covers of `T`.

## Main results

* `Papers.arxiv_2409_14559.linearCoversProg_spec`, `realizes_linearCoversProg`: exact `APBufInv`
  correctness and uniform `Realizes .exact` (`¬ReadsWidth`) `O(n)` time certificate.
-/

public section

namespace Papers.arxiv_2409_14559

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped Cslib.WordRAM
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray

/-! ## Step 3: Full `O(n)` Cover Collector (`linearCoversProg`) -/

/-- Full `O(n)` Word RAM cover collector: unpacks `T`, computes `Z[0..n)` via Gusfield's
algorithm, radix-sorts indices by `Z`-value with base `B = 2^(logn / 2 + 1)`, and collects all
covers into the dyadic AP buffer `apBuf`. -/
@[expose] def linearCoversProg
    (d : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)) : Memory.Prog Unit :=
  let (((base, n), (b, w)), (apBuf, logn)) := d
  let B := 1 <<< (logn / 2 + 1)
  do
    let textArr ← unpackTextProg ((base, n), (b, w))
    let pz ← linearZProg (textArr, n)
    let ord ← radixSortIdxProg ((pz.2, n), B)
    dllCoversProg ((((pz.1, pz.2), (ord, n)), ((n, 0), (apBuf, logn))))

private theorem base_sq_gt_n {n logn : ℕ} (hlogn : logn = Nat.log 2 n) :
    n < (2 ^ (logn / 2 + 1)) * (2 ^ (logn / 2 + 1)) := by
  have hlt : n < 2 ^ (logn + 1) := by rw [hlogn]; exact Nat.lt_pow_succ_log_self (by decide) n
  have hmul : 2 ^ (logn / 2 + 1) * 2 ^ (logn / 2 + 1) = 2 ^ (2 * (logn / 2 + 1)) := by
    rw [← Nat.pow_add, show logn / 2 + 1 + (logn / 2 + 1) = 2 * (logn / 2 + 1) by omega]
  rw [hmul]
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))

private theorem base_le_two_n {n logn : ℕ} (hn1 : 1 ≤ n) (hlogn : logn = Nat.log 2 n) :
    2 ^ (logn / 2 + 1) ≤ 2 * n := by
  have hle : 2 ^ logn ≤ n := by rw [hlogn]; exact Nat.pow_log_le_self 2 (by omega)
  have h1 : 2 ^ (logn / 2) ≤ 2 ^ logn := Nat.pow_le_pow_right (by decide) (Nat.div_le_self _ _)
  rw [Nat.pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (h1.trans hle)

/-- Exact specification of `linearCoversProg`: starting from an empty dyadic AP buffer
(`APBufInv T apBuf (logn + 1) 0 s.mem`), establishes `APBufInv T apBuf (logn + 1) n s'.mem`
in `O(n)` memory operations. -/
theorem linearCoversProg_spec {T : List ℕ} {w base n b apBuf logn : ℕ} {s : Memory.State}
    (hn : n = T.length) (hn1 : 1 ≤ n) (hb : 0 < b) (hbw : b < w)
    (hlogn : logn = Nat.log 2 n)
    (hT : ∀ a ∈ T, a < 2 ^ b)
    (hread : ∀ j (hj : j < T.length), readPacked base b w s.mem j = T[j]'hj)
    (hpack : base + packedWords n b w ≤ s.frontier)
    (hfrontBuf : apBuf + 3 * (logn + 1) ≤ s.frontier)
    (hinv0 : APBufInv T apBuf (logn + 1) 0 s.mem)
    (hfitF : Fits w (s.frontier + 10 * n + 8)) :
    let d := (((base, n), (b, w)), (apBuf, logn))
    let s' := (Memory.spec 0).clientState s (linearCoversProg d)
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (linearCoversProg d)) ∧
    memoryCost (linearCoversProg d) s ≤ 72 * n + 20 ∧
    s'.frontier = s.frontier + 7 * n + 2 ^ (logn / 2 + 1) + 2 ∧
    (∀ a < s.frontier, (a < apBuf ∨ apBuf + 3 * (logn + 1) ≤ a) → s'.mem a = s.mem a) ∧
    APBufInv T apBuf (logn + 1) n s'.mem := by
  set B := 2 ^ (logn / 2 + 1)
  have hB_eq : 1 <<< (logn / 2 + 1) = B := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hB_pos : 0 < B := Nat.two_pow_pos _
  have hB_le : B ≤ 2 * n := base_le_two_n hn1 hlogn
  have hB_sq : n < B * B := base_sq_gt_n hlogn
  have hU := unpackTextProg_spec (T := T) (w := w) (base := base) (n := n) (b := b) (s := s)
    hn hb hbw hT hread hpack (hfitF.of_le (by omega))
  set textArr := (Memory.spec 0).clientResult s (unpackTextProg ((base, n), (b, w)))
  set s1 := (Memory.spec 0).clientState s (unpackTextProg ((base, n), (b, w)))
  have hZ := linearZProg_spec (w := w) (textArr := textArr) (n := n) (s := s1)
    hn1 (by rw [hU.2.2.1, hU.2.2.2.1]) (hfitF.of_le (by rw [hU.2.2.2.1]; omega))
  set pz := (Memory.spec 0).clientResult s1 (linearZProg (textArr, n))
  set s2 := (Memory.spec 0).clientState s1 (linearZProg (textArr, n))
  have hs2_fr : s2.frontier = s.frontier + 3 * n := by
    rw [hZ.2.2.2.1, hU.2.2.2.1]; omega
  have hZ_eq_lcp : ∀ i < n, s2.mem (pz.2 + i) = lcp T (T.drop i) := fun i hi ↦ by
    rw [hZ.2.2.2.2.2.2 i hi, hn]
    exact arrLcp_eq_lcp_drop (by omega) (fun j hj ↦ hU.2.2.2.2.2 j hj)
  have hZ_lt_B2 : ∀ k < n, s2.mem (pz.2 + k) < B * B := fun k hk ↦ by
    rw [hZ_eq_lcp k hk]
    exact (List.lcpLen_le_length_left _ _).trans_lt (by omega)
  have hR := radixSortIdxProg_spec (w := w) (Zval := pz.2) (M := n) (B := B) (s := s2)
    hB_pos (by rw [hZ.2.2.1, hs2_fr, hU.2.2.2.1]; omega) hZ_lt_B2
    (hfitF.of_le (by rw [hs2_fr]; omega))
  rw [clientResult_width, clientState_width] at hR
  set ord := (Memory.spec 0).clientResult s2 (radixSortIdxProg ((pz.2, n), B))
  set s3 := (Memory.spec 0).clientState s2 (radixSortIdxProg ((pz.2, n), B))
  have hord_eq : ord = s2.frontier + B + n := hR.2.2.1
  have hs3_fr' : s3.frontier = s2.frontier + B + 2 * n := hR.2.2.2.1
  have hs3_fr : s3.frontier = s.frontier + 5 * n + B := by rw [hs3_fr', hs2_fr]; omega
  have hs3_pres_s2 : ∀ a < s.frontier + 3 * n, s3.mem a = s2.mem a := fun a ha ↦
    hR.2.2.2.2.1 a (by rw [hs2_fr]; exact ha)
  have hs3_pres_s : ∀ a < s.frontier, s3.mem a = s.mem a := fun a ha ↦
    (hs3_pres_s2 a (by omega)).trans ((hZ.2.2.2.2.1 a (by rw [hU.2.2.2.1]; omega)).trans
      (hU.2.2.2.2.1 a ha))
  have hpos_s3 : ∀ i < n, s3.mem (pz.1 + i) = i := fun i hi ↦
    (hs3_pres_s2 _ (by rw [hZ.2.2.1, hU.2.2.2.1]; omega)).trans (hZ.2.2.2.2.2.1 i hi)
  have hZ_s3 : ∀ k < n, s3.mem (pz.2 + k) = lcp T (T.drop (s3.mem (pz.1 + k))) := fun k hk ↦ by
    rw [hpos_s3 k hk, hs3_pres_s2 _ (by rw [hZ.2.2.1, hU.2.2.2.1]; omega)]
    exact hZ_eq_lcp k hk
  have hinv_s3 : APBufInv T apBuf (logn + 1) 0 s3.mem := fun j hj ↦ by
    have heq : readAPSlot s3.mem apBuf j = readAPSlot s.mem apBuf j :=
      readAPSlot_congr (hs3_pres_s _ (by omega)) (hs3_pres_s _ (by omega)) (hs3_pres_s _ (by omega))
    rw [heq]; exact hinv0 j hj
  have hord_perm : (List.ofFn fun j : Fin n ↦ s3.mem (ord + j.val)).Perm (List.range n) :=
    hR.2.2.2.2.2.1
  have hord_sorted_s3 : ∀ i j, i ≤ j → j < n →
      s3.mem (pz.2 + s3.mem (ord + i)) ≤ s3.mem (pz.2 + s3.mem (ord + j)) := by
    intro i j hij hj
    have hlt := ordPerm_lt hord_perm
    rw [hs3_pres_s2 (pz.2 + s3.mem (ord + i))
          (by rw [hZ.2.2.1, hU.2.2.2.1]; have := hlt i (by omega); omega),
        hs3_pres_s2 (pz.2 + s3.mem (ord + j))
          (by rw [hZ.2.2.1, hU.2.2.2.1]; have := hlt j hj; omega)]
    exact hR.2.2.2.2.2.2 i j hij hj
  have hD := dllCoversProg_spec (T := T) (w := w) (pos := pz.1) (Zval := pz.2) (ord := ord)
    (M := n) (n := n) (lo := 0) (apBuf := apBuf) (logn := logn) (s := s3)
    hn hn1 (Nat.zero_le n) hlogn
    (by rw [hZ.2.2.1, hU.2.2.2.1, hs3_fr]; omega)
    (by rw [hZ.2.2.1, hU.2.2.2.1, hs3_fr]; omega)
    (by rw [hord_eq, hs2_fr, hs3_fr]; omega)
    (by rw [hs3_fr]; omega)
    (Or.inl (by rw [hZ.2.2.1, hU.2.2.2.1]; omega))
    (Or.inl (by rw [hZ.2.2.1, hU.2.2.2.1]; omega))
    (Or.inl (by rw [hord_eq, hs2_fr]; omega))
    (by simpa using hpos_s3 0 hn1)
    (fun i hi ↦ by rw [hpos_s3 i hi]; exact hi)
    (fun i j hij hj ↦ by rw [hpos_s3 i (by omega), hpos_s3 j hj]; exact hij)
    hZ_s3
    (fun p hp _ _ _ _ ↦ ⟨p, hp, hpos_s3 p hp⟩)
    hord_perm hord_sorted_s3 hinv_s3
    (hfitF.of_le (by rw [hs3_fr]; omega))
    (hfitF.of_le (by omega))
  have hst_all : (Memory.spec 0).clientState s
      (linearCoversProg (((base, n), (b, w)), (apBuf, logn))) =
      (Memory.spec 0).clientState s3
        (dllCoversProg ((((pz.1, pz.2), (ord, n)), ((n, 0), (apBuf, logn))))) := by
    unfold linearCoversProg; dsimp only; rw [hB_eq]
    rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind,
      StateTransitionSpec.clientState_bind]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold linearCoversProg; dsimp only; rw [hB_eq]
    refine validHistory_bind_step hU.1 ?_
    refine validHistory_bind_step hZ.1 ?_
    refine validHistory_bind_step hR.1 ?_
    exact hD.1
  · unfold linearCoversProg; dsimp only; rw [hB_eq]
    rw [memoryCost_bind', memoryCost_bind', memoryCost_bind']
    have cU := hU.2.1; have cZ := hZ.2.1; have cR := hR.2.1; have cD := hD.2.1
    dsimp only [textArr, s1, pz, s2, ord, s3] at cZ cR cD
    omega
  · rw [hst_all, hD.2.2.1, hs3_fr]; omega
  · intro a ha1 ha2; rw [hst_all]
    exact (hD.2.2.2.1 a (by rw [hs3_fr]; omega) ha2).trans (hs3_pres_s a ha1)
  · rw [hst_all]; exact hD.2.2.2.2

/-- Uniform `Realizes .exact` (`¬ReadsWidth`) certificate for `linearCoversProg` (`O(n)` work). -/
theorem realizes_linearCoversProg :
    Realizes .exact linearCoversProg
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w d s ↦
        let (((base, n), (b, ww)), (apBuf, logn)) := d
        w = ww ∧ 2 ≤ w ∧ 1 ≤ n ∧ 1 ≤ b ∧ b < w ∧ logn = Nat.log 2 n ∧
        base + packedWords n b w ≤ s.frontier ∧
        apBuf + 3 * (logn + 1) ≤ s.frontier ∧
        (∀ j < logn + 1, s.mem (apBuf + 3 * j + 2) = 0) ∧
        Fits w (s.frontier + 10 * n + 8) ∧
        Fits w (2 ^ (logn + 1) + 2))
      (fun d _ ↦ 22 * d.1.1.2 + d.2.2) := by
  unfold linearCoversProg
  realize [realizes_unpackTextProg, realizes_linearZProg, realizes_radixSortIdxProg,
    realizes_dllCoversProg]
  all_goals
    rcases d with ⟨⟨⟨base, n⟩, ⟨b, ww⟩⟩, ⟨apBuf, logn⟩⟩
    rcases h with ⟨hw_eq, hw2, hn1, hb1, hbw, hlogn, hpack, hfrontBuf, hap0, hfitF, hfitLog⟩
    subst ww
    try dsimp only
  all_goals
    have hB_eq : 1 <<< (logn / 2 + 1) = 2 ^ (logn / 2 + 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hB_pos : 0 < 2 ^ (logn / 2 + 1) := Nat.two_pow_pos _
    have hB_le : 2 ^ (logn / 2 + 1) ≤ 2 * n := base_le_two_n hn1 hlogn
    have hlogn_lt : logn / 2 + 1 < w := by
      have h1 : 2 ^ (logn / 2 + 1) < 2 ^ w := hfitF.of_le (by omega)
      exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h1
    have h4 : 4 ≤ 2 ^ w :=
      le_trans (show 4 = 2 ^ 2 by decide).le (Nat.pow_le_pow_right (by decide) hw2)
    first
      | omega
      | exact (show Fits w _ by unfold Fits; omega)
      | exact hfitF.of_le (by omega)
      | (rw [hB_eq]; omega)
      | (have hB_sq : n < 2 ^ (logn / 2 + 1) * 2 ^ (logn / 2 + 1) := base_sq_gt_n hlogn
         obtain ⟨hU_res, hU_fr, hU_pres⟩ := unpackTextProg_state_basic base n b w s
         have hU_fr_pres :
             ((Memory.spec 0).clientState s (unpackTextProg ((base, n), (b, w)))).frontier =
               s.frontier + n ∧
             ∀ a < s.frontier,
               ((Memory.spec 0).clientState s (unpackTextProg ((base, n), (b, w)))).mem a =
                 s.mem a := ⟨hU_fr, hU_pres⟩
         try rw [hU_res]
         try rw [hB_eq]
         set s1 := (Memory.spec 0).clientState s (unpackTextProg ((base, n), (b, w)))
         have hZ := linearZProg_spec (w := w) (textArr := s.frontier) (n := n) (s := s1)
           hn1 (by rw [hU_fr_pres.1]) (hfitF.of_le (by rw [hU_fr_pres.1]; omega))
         set pz := (Memory.spec 0).clientResult s1 (linearZProg (s.frontier, n))
         set s2 := (Memory.spec 0).clientState s1 (linearZProg (s.frontier, n))
         have hs2_fr : s2.frontier = s.frontier + 3 * n := by
           rw [hZ.2.2.2.1, hU_fr_pres.1]; omega
         have hZ_le_n : ∀ k < n, s2.mem (pz.2 + k) ≤ n := fun k hk ↦ by
           rw [hZ.2.2.2.2.2.2 k hk]
           exact (arrLcp_le_sub (fun j ↦ s1.mem (s.frontier + j)) n k).trans (Nat.sub_le _ _)
         have hZ_lt_B2 : ∀ k < n, s2.mem (pz.2 + k) < 2 ^ (logn / 2 + 1) * 2 ^ (logn / 2 + 1) :=
           fun k hk ↦ lt_of_le_of_lt (hZ_le_n k hk) hB_sq
         have hR := radixSortIdxProg_spec (w := w) (Zval := pz.2) (M := n)
           (B := 2 ^ (logn / 2 + 1)) (s := s2) hB_pos
           (by rw [hZ.2.2.1, hU_fr_pres.1, hs2_fr]; omega) hZ_lt_B2
           (hfitF.of_le (by rw [hs2_fr]; omega))
         rw [clientResult_width, clientState_width] at hR
         set ord := (Memory.spec 0).clientResult s2
           (radixSortIdxProg ((pz.2, n), 2 ^ (logn / 2 + 1)))
         set s3 := (Memory.spec 0).clientState s2
           (radixSortIdxProg ((pz.2, n), 2 ^ (logn / 2 + 1)))
         have hord_eq : ord = s2.frontier + 2 ^ (logn / 2 + 1) + n := hR.2.2.1
         have hs3_fr' : s3.frontier = s2.frontier + 2 ^ (logn / 2 + 1) + 2 * n := hR.2.2.2.1
         have hs3_fr : s3.frontier = s.frontier + 5 * n + 2 ^ (logn / 2 + 1) := by
           rw [hs3_fr', hs2_fr]; omega
         have hs3_pres_s2 : ∀ a < s.frontier + 3 * n, s3.mem a = s2.mem a := fun a ha ↦
           hR.2.2.2.2.1 a (by rw [hs2_fr]; exact ha)
         have hs3_pres_s : ∀ a < s.frontier, s3.mem a = s.mem a := fun a ha ↦
           (hs3_pres_s2 a (by omega)).trans
             ((hZ.2.2.2.2.1 a (by rw [hU_fr_pres.1]; omega)).trans (hU_fr_pres.2 a ha))
         have hpos_s3 : ∀ i < n, s3.mem (pz.1 + i) = i := fun i hi ↦
           (hs3_pres_s2 _ (by rw [hZ.2.2.1, hU_fr_pres.1]; omega)).trans (hZ.2.2.2.2.2.1 i hi)
         have hord_perm : (List.ofFn fun j : Fin n ↦ s3.mem (ord + j.val)).Perm (List.range n) :=
           hR.2.2.2.2.2.1
         have hord_lt := ordPerm_lt hord_perm
         first
           | omega
           | (rw [hU_fr_pres.1]; omega)
           | exact hfitF.of_le (by rw [hU_fr_pres.1]; omega)
           | (rw [hZ.2.2.1, hU_fr_pres.1, hs2_fr]; omega)
           | exact hfitF.of_le (by rw [hs2_fr]; omega)
           | (rw [hZ.2.2.1, hU_fr_pres.1, hs3_fr]; omega)
           | (rw [hs3_fr]; omega)
           | exact Or.inl (by rw [hZ.2.2.1, hU_fr_pres.1]; omega)
           | exact hfitF.of_le (by rw [hs3_fr]; omega)
           | (intro i hi; rw [hpos_s3 i hi]; exact hi)
           | (intro i j hij hj; rw [hpos_s3 i (by omega), hpos_s3 j hj]; exact hij)
           | (intro k hk; rw [hs3_pres_s2 (pz.2 + k) (by rw [hZ.2.2.1, hU_fr_pres.1]; omega)]
              exact hZ_le_n k hk)
           | (intro i j hij hj
              have hiM := hord_lt i (by omega)
              have hjM := hord_lt j hj
              rw [hs3_pres_s2 (pz.2 + s3.mem (ord + i)) (by rw [hZ.2.2.1, hU_fr_pres.1]; omega),
                hs3_pres_s2 (pz.2 + s3.mem (ord + j)) (by rw [hZ.2.2.1, hU_fr_pres.1]; omega)]
              exact hR.2.2.2.2.2.2 i j hij hj)
           | (intro j (hj : j < logn + 1)
              rw [hs3_pres_s _ (by omega), hap0 j hj]
              exact ⟨Nat.zero_le _, fun h1 ↦ by omega⟩))

end Papers.arxiv_2409_14559

end
