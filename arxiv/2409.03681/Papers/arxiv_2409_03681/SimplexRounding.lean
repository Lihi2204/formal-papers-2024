module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lars Rohwedder, Karol Węgrzycki,
   "Space-Efficient Algorithm for Integer Programming with Few Constraints", arXiv:2409.03681,
   https://arxiv.org/abs/2409.03681. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2409_03681/README.md.
-/

public import Papers.arxiv_2409_03681.SimplexRoundingCore
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lenstra Simplex Rounding Convergence and Ball-Inclusion Theorem

Completes the mathematical analysis of Lenstra's (1983) simplex rounding algorithm defined in
`SimplexRoundingCore.lean`: proves `swapStep_spec` (`> 3/2` determinant growth or `|α_i(x)| ≤ 3/2`
fixed point), the uniform determinant bounds `det_lower_bound` and `det_upper_bound`, and the
headline rounding theorem `simplexRound_spec` (`B₂(0, 1) ⊆ T(P) ⊆ B₂(0, 4 d^{5/2})`).

## Main results

* `Papers.arxiv_2409_03681.simplexRound_spec`
-/

public section

namespace Papers.arxiv_2409_03681

open Matrix Cslib.LinearAlgebra
open scoped BigOperators

section RoundingProofs

private lemma ite_neg_eq_abs (q : ℚ) : (if decide (q < 0) then -q else q) = |q| := by
  by_cases h : q < 0
  · simp [h, abs_of_neg h]
  · simp [h, abs_of_nonneg (not_lt.mp h)]

private lemma swapStep_spec (P : IntLPIneq) (verts : List (List ℚ))
    (hlen : verts.length = P.numCols + 1)
    (hfeas : ∀ v ∈ verts, P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec P.numCols v ≤
      fun i ↦ (P.toRhs i : ℚ))
    (hdet : (listToRatMat P.numCols P.numCols (simplexEdgeMatList P.numCols verts)).det ≠ 0)
    (hbdd : ∃ M : ℝ, ∀ x : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      ∀ j : Fin P.numCols, |x j| ≤ M) :
    let verts' := swapStep P verts
    verts'.length = P.numCols + 1 ∧
    (∀ v ∈ verts', P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec P.numCols v ≤
      fun i ↦ (P.toRhs i : ℚ)) ∧
    (((3 : ℚ) / 2) * |(listToRatMat P.numCols P.numCols (simplexEdgeMatList P.numCols verts)).det| <
        |(listToRatMat P.numCols P.numCols (simplexEdgeMatList P.numCols verts')).det| ∨
     (verts' = verts ∧
      ∀ x : Fin P.numCols → ℝ,
        P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
        let Minv := (listToRatMat P.numCols P.numCols
          (invertRatMat P.numCols (simplexEdgeMatList P.numCols verts))).map (Rat.cast : ℚ → ℝ)
        let v0R : Fin P.numCols → ℝ := fun r ↦ ((verts.getD 0 []).getD r.val 0 : ℝ)
        let α : Fin P.numCols → ℝ := Minv *ᵥ (x - v0R)
        |1 - ∑ r : Fin P.numCols, α r| ≤ (3 : ℝ) / 2 ∧
        ∀ k : Fin P.numCols, |α k| ≤ (3 : ℝ) / 2)) := by
  set d := P.numCols
  set v0 := verts.getD 0 []
  set MList := simplexEdgeMatList d verts
  set MQ := listToRatMat d d MList
  set MinvList := invertRatMat d MList
  set MinvQ := listToRatMat d d MinvList
  obtain ⟨hMMi, hMiM⟩ := invertRatMat_spec MList hdet
  have hfeasQ : ∃ x : Fin d → ℚ,
      P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ x ≤ fun i ↦ (P.toRhs i : ℚ) := by
    refine ⟨listToRatVec d v0, hfeas v0 ?_⟩
    have h0 : 0 < verts.length := by omega
    dsimp only [v0]; rw [List.getD_eq_getElem _ _ h0]; exact List.getElem_mem h0
  -- Formula for `evalBary` in terms of `α = MinvQ *ᵥ (v - v0)`.
  have heval_bary : ∀ (i : Fin (d + 1)) (v : List ℚ),
      let α : Fin d → ℚ := MinvQ *ᵥ (listToRatVec d v - listToRatVec d v0)
      evalBary d v0 (baryFunc d MinvList i.val) v i.val =
        if hi : i.val = 0 then 1 - ∑ k : Fin d, α k else α ⟨i.val - 1, by omega⟩ := by
    intro i v α
    rw [evalBary_eq, ratListSum_eq_sum, sum_map_range_rat_sr]
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte, ↓reduceDIte]
      have hterm : ∀ r : Fin d,
          (baryFunc d MinvList 0).getD r.val 0 = -∑ k : Fin d, MinvQ k r := fun r ↦ by
        rw [baryFunc_getD_zero d MinvList r.isLt, ratListSum_eq_sum, sum_map_range_rat_sr]; rfl
      have hsum : ∑ r : Fin d, (-∑ k : Fin d, MinvQ k r) * (v.getD r.val 0 - v0.getD r.val 0) =
          -∑ k : Fin d, α k := by
        simp only [α, mulVec, dotProduct, Pi.sub_apply, listToRatVec_apply, neg_mul,
          Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
      simp only [hterm, hsum]; ring
    · simp only [hi, ↓reduceIte, ↓reduceDIte, zero_add]
      have hterm : ∀ r : Fin d,
          (baryFunc d MinvList i.val).getD r.val 0 = MinvQ ⟨i.val - 1, by omega⟩ r := fun r ↦ by
        rw [baryFunc_getD_ne_zero d MinvList hi r.isLt]; rfl
      simp only [hterm]; rfl
  -- Helper characterizing the foldl in `swapStep`.
  set hit := (List.range (d + 1)).foldl
    (fun acc i ↦
      Option.elim acc
        (Option.elim (findSwapForIdx P v0 MinvList i) none fun vNew ↦ some (i, vNew))
        fun prev ↦ some prev)
    none
  have hfold_spec : ∀ (l : List ℕ),
      let res := l.foldl
        (fun acc i ↦
          Option.elim acc
            (Option.elim (findSwapForIdx P v0 MinvList i) none fun vNew ↦ some (i, vNew))
            fun prev ↦ some prev)
        none
      (∀ p, res = some p → p.1 ∈ l ∧ findSwapForIdx P v0 MinvList p.1 = some p.2) ∧
      (res = none → ∀ i ∈ l, findSwapForIdx P v0 MinvList i = none) := by
    intro l
    suffices ∀ (acc : Option (ℕ × List ℚ)),
        (∀ p, acc = some p → p.1 ∈ l ∨ True) →
        let res := l.foldl
          (fun a i ↦ Option.elim a
            (Option.elim (findSwapForIdx P v0 MinvList i) none fun vNew ↦ some (i, vNew))
            fun prev ↦ some prev)
          acc
        (acc = none →
          (∀ p, res = some p → p.1 ∈ l ∧ findSwapForIdx P v0 MinvList p.1 = some p.2) ∧
          (res = none → ∀ i ∈ l, findSwapForIdx P v0 MinvList i = none)) ∧
        (∀ q, acc = some q → res = some q) by
      exact (this none (fun _ _ ↦ Or.inr trivial)).1 rfl
    induction l with
    | nil =>
      intro acc _
      refine ⟨fun hnone ↦ ?_, fun q hq ↦ by subst hq; rfl⟩
      subst hnone
      exact ⟨(fun _ h ↦ by cases h), (fun _ _ h ↦ by cases h)⟩
    | cons hd tl ih =>
      intro acc _
      simp only [List.foldl_cons]
      refine ⟨fun hnone ↦ ?_, fun q hq ↦ ?_⟩
      · subst hnone
        simp only [Option.elim_none]
        rcases hhd : findSwapForIdx P v0 MinvList hd with _ | vNew
        · simp only [Option.elim_none]
          obtain ⟨h1, h2⟩ := (ih none (fun _ _ ↦ Or.inr trivial)).1 rfl
          refine ⟨fun p hp ↦ ?_, fun hn i hi ↦ ?_⟩
          · obtain ⟨hm, hf⟩ := h1 p hp; exact ⟨List.mem_cons_of_mem _ hm, hf⟩
          · rcases List.mem_cons.mp hi with rfl | htl
            · exact hhd
            · exact h2 hn i htl
        · simp only [Option.elim_some]
          have hstay := (ih (some (hd, vNew)) (fun _ _ ↦ Or.inr trivial)).2 (hd, vNew) rfl
          rw [hstay]
          exact ⟨fun p hp ↦ by cases hp; exact ⟨List.mem_cons_self, hhd⟩, fun h ↦ by cases h⟩
      · subst hq
        simp only [Option.elim_some]
        exact (ih (some q) (fun _ _ ↦ Or.inr trivial)).2 q rfl
  have hswap_eq : swapStep P verts = Option.elim hit verts fun p ↦ verts.set p.1 p.2 := rfl
  rcases hhit : hit with _ | ⟨idx, vNew⟩
  · -- Fixed point: no index triggered a swap, hence `|α_i(x)| ≤ 3/2` for ALL `x ∈ P_ℝ`!
    have hnone_all : ∀ i ∈ List.range (d + 1), findSwapForIdx P v0 MinvList i = none :=
      (hfold_spec (List.range (d + 1))).2 hhit
    have hfixed : swapStep P verts = verts := by rw [hswap_eq, hhit]; rfl
    refine ⟨by rw [hfixed]; exact hlen, by rw [hfixed]; exact hfeas, Or.inr ⟨hfixed, ?_⟩⟩
    intro x hx
    set MR := MQ.map (Rat.cast : ℚ → ℝ)
    set MinvR := MinvQ.map (Rat.cast : ℚ → ℝ)
    set v0R : Fin d → ℝ := fun r ↦ ((v0.getD r.val 0) : ℝ)
    set α : Fin d → ℝ := MinvR *ᵥ (x - v0R)
    -- Show `|α_i(x)| ≤ 3/2` for every `i : Fin (d + 1)`.
    have hbound_i : ∀ i : Fin (d + 1),
        |if hi : i.val = 0 then 1 - ∑ k : Fin d, α k else α ⟨i.val - 1, by omega⟩| ≤
          (3 : ℝ) / 2 := by
      intro i
      have hfi_none := hnone_all i.val (List.mem_range.mpr i.isLt)
      obtain ⟨habsP, habsM⟩ := findSwapForIdx_eq_none_bounds P v0 MinvList i.val hfi_none
      set φi := baryFunc d MinvList i.val
      set cZ := clearRow φi
      set vP := optClean P cZ
      set vM := optClean P (cZ.map (-·))
      set aP := evalBary d v0 φi vP i.val
      set aM := evalBary d v0 φi vM i.val
      have haP_le : aP ≤ (3 : ℚ) / 2 := (le_abs_self aP).trans habsP
      have haM_ge : -((3 : ℚ) / 2) ≤ aM := by linarith [neg_le_abs aM, habsM]
      have hφi_len : φi.length = d := baryFunc_length d MinvList i.val
      have hcZ_cast : ∀ r : Fin d, (cZ.getD r.val 0 : ℝ) =
          (rowDenomProd φi : ℝ) * (φi.getD r.val 0 : ℝ) := by
        intro r
        have hr : r.val < φi.length := by omega
        have hQ : (cZ.getD r.val 0 : ℚ) = (rowDenomProd φi : ℚ) * φi.getD r.val 0 := by
          dsimp only [cZ, clearRow]
          rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map,
            List.getD_eq_getElem _ _ hr]
          exact cast_clearRow_mem (List.getElem_mem hr)
        exact_mod_cast hQ
      have hs_pos : (0 : ℝ) < (rowDenomProd φi : ℝ) := Nat.cast_pos.mpr (rowDenomProd_pos φi)
      have hoptP := (optClean_spec_real P cZ hfeasQ hbdd).2.2 x hx
      have hoptM := (optClean_spec_real P (cZ.map (-·)) hfeasQ hbdd).2.2 x hx
      have hneg_get : ∀ r : Fin d, ((cZ.map (-·)).getD r.val 0 : ℝ) = -(cZ.getD r.val 0 : ℝ) := by
        intro r
        by_cases hr : r.val < cZ.length
        · rw [List.getD_eq_getElem _ _ (by simp [hr]), List.getElem_map,
            List.getD_eq_getElem _ _ hr, Int.cast_neg]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]; simp
      have hsum_eq : ∀ y : Fin d → ℝ,
          (fun r : Fin d ↦ (cZ.getD r.val 0 : ℝ)) ⬝ᵥ y =
          (rowDenomProd φi : ℝ) * ((fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ y) := fun y ↦ by
        simp only [dotProduct, hcZ_cast, mul_assoc, ← Finset.mul_sum]
      have hdot_leP : (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ x ≤
          (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ (fun r ↦ (vP.getD r.val 0 : ℝ)) := by
        have hmul : (rowDenomProd φi : ℝ) * ((fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ x) ≤
            (rowDenomProd φi : ℝ) *
              ((fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ (fun r ↦ (vP.getD r.val 0 : ℝ))) := by
          rw [← hsum_eq, ← hsum_eq]; exact hoptP
        exact le_of_mul_le_mul_left hmul hs_pos
      have hdot_geM : (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ (fun r ↦ (vM.getD r.val 0 : ℝ)) ≤
          (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ x := by
        simp only [dotProduct, hneg_get, neg_mul, Finset.sum_neg_distrib] at hoptM
        have hoptM' : (fun r : Fin d ↦ (cZ.getD r.val 0 : ℝ)) ⬝ᵥ (fun r ↦ (vM.getD r.val 0 : ℝ)) ≤
            (fun r : Fin d ↦ (cZ.getD r.val 0 : ℝ)) ⬝ᵥ x := by
          simp only [dotProduct]; linarith
        have hmul : (rowDenomProd φi : ℝ) *
              ((fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ (fun r ↦ (vM.getD r.val 0 : ℝ))) ≤
            (rowDenomProd φi : ℝ) * ((fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ x) := by
          rw [← hsum_eq, ← hsum_eq]; exact hoptM'
        exact le_of_mul_le_mul_left hmul hs_pos
      -- Express `α_i(x)` as `base + φi ⬝ᵥ (x - v0R)`.
      have hα_form : (if hi : i.val = 0 then 1 - ∑ k : Fin d, α k else α ⟨i.val - 1, by omega⟩) =
          (if i.val = 0 then (1 : ℝ) else 0) +
            (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ (x - v0R) := by
        by_cases hi : i.val = 0
        · simp only [hi, ↓reduceDIte, ↓reduceIte]
          have hterm : ∀ r : Fin d, (φi.getD r.val 0 : ℝ) = -∑ k : Fin d, MinvR k r := fun r ↦ by
            have hQ : φi.getD r.val 0 = -∑ k : Fin d, MinvQ k r := by
              dsimp only [φi]
              rw [hi, baryFunc_getD_zero d MinvList r.isLt, ratListSum_eq_sum, sum_map_range_rat_sr]
              rfl
            rw [hQ]; simp [MinvR]
          simp only [α, dotProduct, mulVec, Pi.sub_apply, hterm, neg_mul, Finset.sum_neg_distrib,
            Finset.sum_mul]
          rw [Finset.sum_comm]; ring
        · simp only [hi, ↓reduceDIte, ↓reduceIte, zero_add]
          have hterm : ∀ r : Fin d, (φi.getD r.val 0 : ℝ) = MinvR ⟨i.val - 1, by omega⟩ r := by
            intro r
            have hQ : φi.getD r.val 0 = MinvQ ⟨i.val - 1, by omega⟩ r := by
              dsimp only [φi]
              rw [baryFunc_getD_ne_zero d MinvList hi r.isLt]; rfl
            rw [hQ]; simp [MinvR]
          simp only [α, dotProduct, mulVec, Pi.sub_apply, hterm]
      have haP_R : (aP : ℝ) = (if i.val = 0 then (1 : ℝ) else 0) +
          (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ ((fun r ↦ (vP.getD r.val 0 : ℝ)) - v0R) := by
        dsimp only [aP]
        rw [evalBary_eq, ratListSum_eq_sum, sum_map_range_rat_sr]
        by_cases hi : i.val = 0
        · simp [hi, dotProduct, v0R]
        · simp [hi, dotProduct, v0R]
      have haM_R : (aM : ℝ) = (if i.val = 0 then (1 : ℝ) else 0) +
          (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ ((fun r ↦ (vM.getD r.val 0 : ℝ)) - v0R) := by
        dsimp only [aM]
        rw [evalBary_eq, ratListSum_eq_sum, sum_map_range_rat_sr]
        by_cases hi : i.val = 0
        · simp [hi, dotProduct, v0R]
        · simp [hi, dotProduct, v0R]
      rw [hα_form, abs_le]
      have hle_aP : (if i.val = 0 then (1 : ℝ) else 0) +
          (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ (x - v0R) ≤ (aP : ℝ) := by
        rw [haP_R, dotProduct_sub, dotProduct_sub]; linarith
      have hge_aM : (aM : ℝ) ≤ (if i.val = 0 then (1 : ℝ) else 0) +
          (fun r : Fin d ↦ (φi.getD r.val 0 : ℝ)) ⬝ᵥ (x - v0R) := by
        rw [haM_R, dotProduct_sub, dotProduct_sub]; linarith
      have haP_leR : (aP : ℝ) ≤ (3 : ℝ) / 2 := by simpa using (Rat.cast_le (K := ℝ)).mpr haP_le
      have haM_geR : -((3 : ℝ) / 2) ≤ (aM : ℝ) := by simpa using (Rat.cast_le (K := ℝ)).mpr haM_ge
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, fun k ↦ ?_⟩
    · simpa using hbound_i ⟨0, Nat.zero_lt_succ d⟩
    · have hk := hbound_i ⟨k.val + 1, by omega⟩
      have hne : k.val + 1 ≠ 0 := Nat.succ_ne_zero _
      simpa [hne] using hk
  · -- Swap occurred at `idx < d + 1` with `vNew`: determinant grew by `> 3/2`!
    obtain ⟨hmem_idx, hfi⟩ := (hfold_spec (List.range (d + 1))).1 (idx, vNew) hhit
    have hidx_lt : idx < d + 1 := List.mem_range.mp hmem_idx
    have hswap_val : swapStep P verts = verts.set idx vNew := by rw [hswap_eq, hhit]; rfl
    -- Extract feasibility and `|α_idx(vNew)| > 3/2` from `findSwapForIdx`.
    have hvNew_spec :
        P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec d vNew ≤ (fun i ↦ (P.toRhs i : ℚ)) ∧
        (3 : ℚ) / 2 < |evalBary d v0 (baryFunc d MinvList idx) vNew idx| := by
      obtain ⟨hcase, hgt⟩ := findSwapForIdx_eq_some_cases P v0 MinvList idx hfi
      refine ⟨?_, hgt⟩
      rcases hcase with rfl | rfl
      · exact (optClean_spec_real P _ hfeasQ hbdd).2.1
      · exact (optClean_spec_real P _ hfeasQ hbdd).2.1
    refine ⟨by rw [hswap_val, List.length_set]; exact hlen, fun v hv ↦ ?_, Or.inl ?_⟩
    · rw [hswap_val] at hv
      rcases mem_of_mem_set hv with h1 | rfl
      · exact hfeas v h1
      · exact hvNew_spec.1
    · rw [hswap_val]
      set α : Fin d → ℚ := MinvQ *ᵥ (listToRatVec d vNew - listToRatVec d v0)
      have hMα : MQ *ᵥ α = listToRatVec d vNew - listToRatVec d v0 := by
        dsimp only [α]; rw [mulVec_mulVec, hMMi, one_mulVec]
      have hbary := heval_bary ⟨idx, hidx_lt⟩ vNew
      have hgt : (3 : ℚ) / 2 < |if hi : idx = 0 then 1 - ∑ k : Fin d, α k
          else α ⟨idx - 1, by omega⟩| := by
        rw [← hbary]; exact hvNew_spec.2
      have hdet_new :
          (listToRatMat d d (simplexEdgeMatList d (verts.set idx vNew))).det =
          (if hi : idx = 0 then 1 - ∑ k : Fin d, α k else α ⟨idx - 1, by omega⟩) * MQ.det := by
        by_cases h0 : idx = 0
        · subst h0
          simp only [↓reduceDIte]
          have hmat : listToRatMat d d (simplexEdgeMatList d (verts.set 0 vNew)) =
              Matrix.of fun r c : Fin d ↦ MQ r c - (MQ *ᵥ α) r := by
            ext r c
            rw [simplexEdgeMat_apply, hMα]
            have hc1 : (verts.set 0 vNew).getD (c.val + 1) [] = verts.getD (c.val + 1) [] := by
              rw [List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_set_ne (by omega), List.getD_eq_getElem _ _ (by omega)]
            have hc0 : (verts.set 0 vNew).getD 0 [] = vNew := by
              rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]
            rw [hc1, hc0]
            simp only [Matrix.of_apply, MQ, MList, simplexEdgeMat_apply, Pi.sub_apply,
              listToRatVec_apply, v0]
            ring
          rw [hmat]; exact det_replace_origin MQ α
        · simp only [h0, ↓reduceDIte]
          set k : Fin d := ⟨idx - 1, by omega⟩
          have hmat : listToRatMat d d (simplexEdgeMatList d (verts.set idx vNew)) =
              Matrix.of fun r c : Fin d ↦ if c = k then (MQ *ᵥ α) r else MQ r c := by
            ext r c
            rw [simplexEdgeMat_apply, hMα]
            have hc0 : (verts.set idx vNew).getD 0 [] = verts.getD 0 [] := by
              rw [List.getD_eq_getElem _ _ (by simp; omega),
                List.getElem_set_ne (by omega), List.getD_eq_getElem _ _ (by omega)]
            rw [hc0]
            by_cases hck : c = k
            · subst hck
              have hidx_eq : k.val + 1 = idx := by dsimp only [k]; omega
              have hck_get : (verts.set idx vNew).getD (k.val + 1) [] = vNew := by
                rw [hidx_eq, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]
              rw [hck_get]; simp [listToRatVec_apply, v0]
            · have hne : idx ≠ c.val + 1 := by
                intro heq; apply hck; apply Fin.ext; dsimp only [k]; omega
              have hcc_get : (verts.set idx vNew).getD (c.val + 1) [] =
                  verts.getD (c.val + 1) [] := by
                rw [List.getD_eq_getElem _ _ (by simp; omega),
                  List.getElem_set_ne hne, List.getD_eq_getElem _ _ (by omega)]
              rw [hcc_get]; simp [hck, MQ, MList, simplexEdgeMat_apply]
          rw [hmat]; exact det_replace_col MQ α k
      rw [hdet_new, abs_mul]
      exact mul_lt_mul_of_pos_right hgt (abs_pos.mpr hdet)

/-- Lower bound on `|det M|` for any invertible edge matrix of `vertexEntryBound P`-bounded
vertices: `|det M| ≥ 1 / B_V^{2 d^2}`. -/
private lemma det_lower_bound (P : IntLPIneq) (verts : List (List ℚ))
    (hb : VertsBounded P verts) (hlen : verts.length = P.numCols + 1)
    (hdet : (listToRatMat P.numCols P.numCols (simplexEdgeMatList P.numCols verts)).det ≠ 0) :
    (1 : ℚ) ≤ ((vertexEntryBound P : ℚ) ^ (2 * P.numCols * P.numCols)) *
      |(listToRatMat P.numCols P.numCols (simplexEdgeMatList P.numCols verts)).det| := by
  set d := P.numCols
  set B := vertexEntryBound P
  have hB_pos : 0 < B := one_le_stageEntryBound _ _ _
  set M := listToRatMat d d (simplexEdgeMatList d verts)
  have hentry_den : ∀ r c : Fin d, (M r c).den ≤ B * B := by
    intro r c
    dsimp only [M]; rw [simplexEdgeMat_apply]
    have hv_den : ∀ (k : ℕ), k < d + 1 → ((verts.getD k []).getD r.val 0).den ≤ B := by
      intro k hk
      have hv_mem : verts.getD k [] ∈ verts := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      obtain ⟨hvlen, hvbd⟩ := hb _ hv_mem
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact (hvbd _ (List.getElem_mem (by omega))).2
    have h1 := hv_den (c.val + 1) (by omega)
    have h2 := hv_den 0 (by omega)
    set q1 := (verts.getD (c.val + 1) []).getD r.val 0
    set q2 := (verts.getD 0 []).getD r.val 0
    have hsub_den : (q1 - q2).den ≤ q1.den * q2.den := by
      have hp : 0 < q1.den * q2.den := Nat.mul_pos q1.den_pos q2.den_pos
      have hne : ((q1.den * q2.den : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hp.ne'
      rw [sub_eq_add_neg, Rat.add_def', Rat.mkRat_eq_divInt, Rat.den_divInt, Rat.den_neg_eq_den]
      simp only [hne, ↓reduceIte, Int.natAbs_natCast]
      exact Nat.div_le_self _ _
    exact hsub_den.trans (Nat.mul_le_mul h1 h2)
  -- Clear each column `c` by `D c = ∏ r, (M r c).den ≤ B^{2 d}`.
  let D : Fin d → ℕ := fun c ↦ ∏ r : Fin d, (M r c).den
  have hD_pos : ∀ c : Fin d, 0 < D c := fun c ↦ Finset.prod_pos fun r _ ↦ (M r c).den_pos
  have hD_le : ∀ c : Fin d, D c ≤ B ^ (2 * d) := fun c ↦ by
    calc D c = ∏ r : Fin d, (M r c).den := rfl
      _ ≤ ∏ _r : Fin d, (B * B) := Finset.prod_le_prod fun r _ ↦ hentry_den r c
      _ = (B * B) ^ d := by simp
      _ = B ^ (2 * d) := by rw [← sq, ← pow_mul]
  let MZ : Matrix (Fin d) (Fin d) ℤ :=
    Matrix.of fun r c ↦ (M r c).num * ((D c / (M r c).den : ℕ) : ℤ)
  have hMZ_cast : ∀ r c : Fin d, (MZ r c : ℚ) = (D c : ℚ) * M r c := fun r c ↦ by
    have hdvd : (M r c).den ∣ D c := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
    have hden0 : ((M r c).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M r c).den_pos.ne'
    simp only [MZ, Matrix.of_apply, Int.cast_mul, Int.cast_natCast]
    rw [Nat.cast_div hdvd hden0, mul_div_left_comm, Rat.num_div_den]
  have hdet_eq : (MZ.det : ℚ) = (∏ c : Fin d, (D c : ℚ)) * M.det := by
    have hmat : MZ.map (Int.cast : ℤ → ℚ) = M * Matrix.diagonal (fun c ↦ (D c : ℚ)) := by
      ext r c; simp [Matrix.mul_diagonal, hMZ_cast, mul_comm]
    have hcast : (MZ.det : ℚ) = (MZ.map (Int.cast : ℤ → ℚ)).det := by
      simpa using RingHom.map_det (Int.castRingHom ℚ) MZ
    rw [hcast, hmat, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  have hMZ_det_ne : MZ.det ≠ 0 := by
    intro h0
    have hprod_ne : (∏ c : Fin d, (D c : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (hD_pos c).ne'
    rw [h0, Int.cast_zero] at hdet_eq
    exact (mul_eq_zero.mp hdet_eq.symm).elim hprod_ne hdet
  have h1_le_Z : (1 : ℤ) ≤ |MZ.det| := Int.one_le_abs hMZ_det_ne
  have h1_le_Q : (1 : ℚ) ≤ |(MZ.det : ℚ)| := by exact_mod_cast h1_le_Z
  rw [hdet_eq, abs_mul] at h1_le_Q
  have hprod_pos : 0 ≤ ∏ c : Fin d, (D c : ℚ) :=
    Finset.prod_nonneg fun c _ ↦ Nat.cast_nonneg _
  rw [abs_of_nonneg hprod_pos] at h1_le_Q
  have hprod_le : (∏ c : Fin d, (D c : ℚ)) ≤ (B : ℚ) ^ (2 * d * d) := by
    calc (∏ c : Fin d, (D c : ℚ))
        ≤ ∏ _c : Fin d, ((B : ℚ) ^ (2 * d)) :=
          Finset.prod_le_prod₀ (fun c _ ↦ Nat.cast_nonneg _)
            (fun c _ ↦ by exact_mod_cast hD_le c)
      _ = ((B : ℚ) ^ (2 * d)) ^ d := by simp
      _ = (B : ℚ) ^ (2 * d * d) := by rw [← pow_mul]
  exact h1_le_Q.trans (mul_le_mul_of_nonneg_right hprod_le (abs_nonneg _))

/-- Upper bound on `|det M|` via Leibniz formula for `vertexEntryBound P`-bounded vertices:
`|det M| ≤ (2 d B_V)^d`. -/
private lemma det_upper_bound (P : IntLPIneq) (verts : List (List ℚ))
    (hb : VertsBounded P verts) (hlen : verts.length = P.numCols + 1) :
    |(listToRatMat P.numCols P.numCols (simplexEdgeMatList P.numCols verts)).det| ≤
      ((2 * P.numCols * vertexEntryBound P : ℕ) : ℚ) ^ P.numCols := by
  set d := P.numCols
  set B := vertexEntryBound P
  set M := listToRatMat d d (simplexEdgeMatList d verts)
  have hentry_le : ∀ r c : Fin d, |M r c| ≤ 2 * (B : ℚ) := by
    intro r c
    dsimp only [M]; rw [simplexEdgeMat_apply]
    have hv_abs : ∀ (k : ℕ), k < d + 1 → |(verts.getD k []).getD r.val 0| ≤ (B : ℚ) := by
      intro k hk
      have hv_mem : verts.getD k [] ∈ verts := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      obtain ⟨hvlen, hvbd⟩ := hb _ hv_mem
      rw [List.getD_eq_getElem _ _ (by omega)]
      set q := (verts.getD k [])[r.val]'(by omega)
      have hnum : q.num.natAbs ≤ B := (hvbd q (List.getElem_mem (by omega))).1
      have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
      have hq_eq : |q| = (q.num.natAbs : ℚ) / (q.den : ℚ) := by
        conv_lhs => rw [← Rat.num_div_den q]
        rw [abs_div, abs_of_pos (show (0 : ℚ) < (q.den : ℚ) by exact_mod_cast q.den_pos)]
        congr 1
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hq_eq]
      exact (div_le_self (Nat.cast_nonneg _) hden1).trans (by exact_mod_cast hnum)
    calc |(verts.getD (c.val + 1) []).getD r.val 0 - (verts.getD 0 []).getD r.val 0|
        ≤ |(verts.getD (c.val + 1) []).getD r.val 0| + |(verts.getD 0 []).getD r.val 0| :=
          abs_sub _ _
      _ ≤ (B : ℚ) + (B : ℚ) := add_le_add (hv_abs (c.val + 1) (by omega)) (hv_abs 0 (by omega))
      _ = 2 * (B : ℚ) := by ring
  rw [Matrix.det_apply]
  calc |∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, M (σ i) i|
      ≤ ∑ σ : Equiv.Perm (Fin d), |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin d, M (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin d), (2 * (B : ℚ)) ^ d := by
        refine Finset.sum_le_sum fun σ _ ↦ ?_
        rw [zsmul_eq_mul, abs_mul, Finset.abs_prod]
        have hsign : |((Equiv.Perm.sign σ : ℤ) : ℚ)| = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
        rw [hsign, one_mul]
        calc ∏ i : Fin d, |M (σ i) i|
            ≤ ∏ _i : Fin d, (2 * (B : ℚ)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hentry_le (σ i) i
          _ = (2 * (B : ℚ)) ^ d := by simp
    _ = (d.factorial : ℚ) * (2 * (B : ℚ)) ^ d := by simp [Fintype.card_perm]
    _ ≤ (d : ℚ) ^ d * (2 * (B : ℚ)) ^ d := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hfac : d.factorial ≤ d ^ d := by
          clear * -
          induction d with
          | zero => simp
          | succ n ih =>
            rw [Nat.factorial_succ, pow_succ']
            exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ n) n))
        exact_mod_cast hfac
    _ = ((2 * d * B : ℕ) : ℚ) ^ d := by push_cast; rw [← mul_pow]; congr 1; ring

/-- **Lenstra Simplex Rounding Theorem**: For any bounded full-dimensional polytope
`P = { x ∈ ℝ^d : A x ≤ b }` (`d ≥ 1`) with a strictly interior rational point, `simplexRound P`
produces rational matrices `T_lin, T_inv` and rational center `c ∈ P` satisfying
`T_lin * T_inv = 1`, `B₂(0, 1) ⊆ T(P)`, and `T(P) ⊆ B₂(0, 4 d^{5/2})`. -/
theorem simplexRound_spec (P : IntLPIneq)
    (hd : 1 ≤ P.numCols)
    (wInt : Fin P.numCols → ℚ)
    (hwInt : ∀ i : Fin P.numRows,
      (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ wInt) i < (P.toRhs i : ℚ))
    (hbdd : ∃ M : ℝ, ∀ x : Fin P.numCols → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      ∀ j : Fin P.numCols, |x j| ≤ M) :
    let d := P.numCols
    let res := simplexRound P
    let TlinQ := listToRatMat d d res.linMap
    let TinvQ := listToRatMat d d res.invLinMap
    let TlinR := TlinQ.map (Rat.cast : ℚ → ℝ)
    let TinvR := TinvQ.map (Rat.cast : ℚ → ℝ)
    let cQ := listToRatVec d res.center
    let cR : Fin d → ℝ := fun j ↦ (cQ j : ℝ)
    TlinQ * TinvQ = 1 ∧ TinvQ * TlinQ = 1 ∧
    TlinR * TinvR = 1 ∧ TinvR * TlinR = 1 ∧
    (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ cQ ≤ fun i ↦ (P.toRhs i : ℚ)) ∧
    (∀ y : Fin d → ℝ, (∑ j : Fin d, y j ^ 2) ≤ 1 →
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ (cR + TinvR *ᵥ y) ≤ fun i ↦ (P.toRhs i : ℝ)) ∧
    (∀ x : Fin d → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      ∑ j : Fin d, (TlinR *ᵥ (x - cR)) j ^ 2 ≤ 16 * (d : ℝ) ^ 5) := by
  let d := P.numCols
  set b := intLPMaxBits P
  set B := vertexEntryBound P
  obtain ⟨h0_len, h0_feas, h0_det⟩ := initSimplex_spec P wInt hwInt hbdd
  obtain ⟨_, h0_bd⟩ := initSimplex_uncond_bounds P
  -- Define iterate `verts_t := swapStep^[t] (initSimplex P)`.
  let vertsAt : ℕ → List (List ℚ) := fun t ↦
    (List.range t).foldl (fun vs _ ↦ swapStep P vs) (initSimplex P)
  have hvertsAt_succ : ∀ t, vertsAt (t + 1) = swapStep P (vertsAt t) := fun t ↦ by
    dsimp only [vertsAt]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
  -- Every iterate stays valid (length `d + 1`, feasible, bounded, nonzero det) and either grows
  -- `|det|` by `> 3/2` or reaches a fixed point with `|α_i(x)| ≤ 3/2` for all `x ∈ P_ℝ`.
  let IsRounded : List (List ℚ) → Prop := fun vs ↦
    ∀ x : Fin d → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      let MinvR := (listToRatMat d d (invertRatMat d (simplexEdgeMatList d vs))).map
        (Rat.cast : ℚ → ℝ)
      let v0R : Fin d → ℝ := fun r ↦ ((vs.getD 0 []).getD r.val 0 : ℝ)
      let α : Fin d → ℝ := MinvR *ᵥ (x - v0R)
      |1 - ∑ r : Fin d, α r| ≤ (3 : ℝ) / 2 ∧ ∀ k : Fin d, |α k| ≤ (3 : ℝ) / 2
  have hiter : ∀ t : ℕ,
      (vertsAt t).length = d + 1 ∧
      VertsBounded P (vertsAt t) ∧
      (∀ v ∈ vertsAt t, P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec d v ≤
        fun i ↦ (P.toRhs i : ℚ)) ∧
      (listToRatMat d d (simplexEdgeMatList d (vertsAt t))).det ≠ 0 ∧
      (((3 : ℚ) / 2) ^ t * |(listToRatMat d d (simplexEdgeMatList d (initSimplex P))).det| ≤
          |(listToRatMat d d (simplexEdgeMatList d (vertsAt t))).det| ∨
        (swapStep P (vertsAt t) = vertsAt t ∧ IsRounded (vertsAt t))) := by
    intro t
    induction t with
    | zero => exact ⟨h0_len, h0_bd, h0_feas, h0_det, Or.inl (by simp [vertsAt])⟩
    | succ m ih =>
      obtain ⟨hlen, hbd, hfeas, hdet, hprog⟩ := ih
      rw [hvertsAt_succ m]
      rcases hprog with hpow | ⟨hfix_m, hrm⟩
      · obtain ⟨_, hbd'⟩ := swapStep_uncond_bounds P hbd
        obtain ⟨hlen', hfeas', hstep⟩ := swapStep_spec P (vertsAt m) hlen hfeas hdet hbdd
        rcases hstep with hgrow | ⟨hfix, hround⟩
        · have hdet' :
              (listToRatMat d d (simplexEdgeMatList d (swapStep P (vertsAt m)))).det ≠ 0 := by
            intro h0
            rw [h0, abs_zero] at hgrow
            have : (0 : ℚ) <
                (3 / 2) * |(listToRatMat d d (simplexEdgeMatList d (vertsAt m))).det| :=
              mul_pos (by norm_num) (abs_pos.mpr hdet)
            linarith
          refine ⟨hlen', hbd', hfeas', hdet', Or.inl ?_⟩
          rw [pow_succ', mul_assoc]
          calc (3 / 2 : ℚ) *
                ((3 / 2) ^ m * |(listToRatMat d d (simplexEdgeMatList d (initSimplex P))).det|)
              ≤ (3 / 2) * |(listToRatMat d d (simplexEdgeMatList d (vertsAt m))).det| :=
                mul_le_mul_of_nonneg_left hpow (by norm_num)
            _ ≤ |(listToRatMat d d (simplexEdgeMatList d (swapStep P (vertsAt m)))).det| :=
                hgrow.le
        · refine ⟨hlen', hbd', hfeas', hfix.symm ▸ hdet, Or.inr ⟨?_, hfix.symm ▸ hround⟩⟩
          rw [hfix, hfix]
      · rw [hfix_m]
        exact ⟨hlen, hbd, hfeas, hdet, Or.inr ⟨hfix_m, hrm⟩⟩
  -- At `T = maxSwaps P`, the growth branch is impossible by `det_lower_bound` + `det_upper_bound`.
  set T := maxSwaps P
  set verts := roundedSimplex P
  have hverts_eq : verts = vertsAt T := rfl
  obtain ⟨hT_len, hT_bd, hT_feas, hT_det, hT_disj⟩ := hiter T
  rw [← hverts_eq] at hT_len hT_bd hT_feas hT_det hT_disj
  have hround : IsRounded verts := by
    rcases hT_disj with hpow | ⟨_, hr⟩
    · exfalso
      set sBV := (d + 2) * ((d + 2) + ((d + 2) * b + 2)) + 2
      have hB_size : B.size ≤ sBV := by
        have h1 := size_stageEntryBound_le (d + 1) (d + 1) (2 ^ ((d + 2) * b))
        have hmin : min (d + 1) (d + 1) = d + 1 := min_self _
        rw [hmin] at h1
        have hs1 : (d + 2).size ≤ d + 2 := Nat.size_le_self _
        have hs2 : (2 ^ ((d + 2) * b) + 1).size ≤ (d + 2) * b + 2 := by
          refine Nat.size_le.mpr ?_
          have hpow1 : 1 ≤ 2 ^ ((d + 2) * b) := Nat.one_le_two_pow
          rw [pow_succ, pow_succ]; omega
        have hmul : (d + 2) * ((d + 2).size + (2 ^ ((d + 2) * b) + 1).size) ≤
            (d + 2) * ((d + 2) + ((d + 2) * b + 2)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hs1 hs2)
        have h1' : B.size ≤ (d + 2) * ((d + 2).size + (2 ^ ((d + 2) * b) + 1).size) + 2 := by
          simpa only [B, b, d, vertexEntryBound_eq, Nat.add_assoc] using h1
        dsimp only [sBV]
        omega
      have hB_le2 : (B : ℚ) ≤ (2 : ℚ) ^ sBV := by
        have hlt : B < 2 ^ sBV := Nat.size_le.mp hB_size
        exact_mod_cast hlt.le
      have hlow := det_lower_bound P (initSimplex P) h0_bd h0_len h0_det
      have hup := det_upper_bound P verts hT_bd hT_len
      have hB_posQ : (0 : ℚ) ≤ (B : ℚ) := Nat.cast_nonneg B
      have hpow_le : ((3 : ℚ) / 2) ^ T ≤
          ((2 * d : ℕ) : ℚ) ^ d * (B : ℚ) ^ (2 * d * d + d) := by
        have h1 : ((3 : ℚ) / 2) ^ T ≤
            ((3 : ℚ) / 2) ^ T * ((B : ℚ) ^ (2 * d * d) *
              |(listToRatMat d d (simplexEdgeMatList d (initSimplex P))).det|) :=
          le_mul_of_one_le_right (by positivity) hlow
        have h2 : ((3 : ℚ) / 2) ^ T * ((B : ℚ) ^ (2 * d * d) *
              |(listToRatMat d d (simplexEdgeMatList d (initSimplex P))).det|) =
            (B : ℚ) ^ (2 * d * d) * (((3 : ℚ) / 2) ^ T *
              |(listToRatMat d d (simplexEdgeMatList d (initSimplex P))).det|) := by ring
        have h3 : (B : ℚ) ^ (2 * d * d) * (((3 : ℚ) / 2) ^ T *
              |(listToRatMat d d (simplexEdgeMatList d (initSimplex P))).det|) ≤
            (B : ℚ) ^ (2 * d * d) *
              |(listToRatMat d d (simplexEdgeMatList d verts)).det| :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
        have h4 : (B : ℚ) ^ (2 * d * d) *
              |(listToRatMat d d (simplexEdgeMatList d verts)).det| ≤
            (B : ℚ) ^ (2 * d * d) * (((2 * d * B : ℕ) : ℚ) ^ d) :=
          mul_le_mul_of_nonneg_left hup (by positivity)
        have h5 : (B : ℚ) ^ (2 * d * d) * (((2 * d * B : ℕ) : ℚ) ^ d) =
            ((2 * d : ℕ) : ℚ) ^ d * (B : ℚ) ^ (2 * d * d + d) := by
          push_cast; rw [mul_pow, pow_add]; ring
        linarith
      set E := d * (d + 1) + (2 * d * d + d) * sBV
      have hT_eq : T = 2 * E + 1 := rfl
      have h2d_le : ((2 * d : ℕ) : ℚ) ^ d ≤ (2 : ℚ) ^ (d * (d + 1)) := by
        have hd_pow : 2 * d ≤ 2 ^ (d + 1) := by
          have := Nat.lt_two_pow_self (n := d)
          rw [pow_succ']; omega
        have hpow_nat : (2 * d) ^ d ≤ (2 ^ (d + 1)) ^ d := Nat.pow_le_pow_left hd_pow d
        rw [← pow_mul, mul_comm (d + 1) d] at hpow_nat
        exact_mod_cast hpow_nat
      have hB_pow : (B : ℚ) ^ (2 * d * d + d) ≤ (2 : ℚ) ^ ((2 * d * d + d) * sBV) := by
        calc (B : ℚ) ^ (2 * d * d + d)
            ≤ ((2 : ℚ) ^ sBV) ^ (2 * d * d + d) := pow_le_pow_left₀ hB_posQ hB_le2 _
          _ = (2 : ℚ) ^ ((2 * d * d + d) * sBV) := by rw [← pow_mul, mul_comm sBV]
      have hle2E : ((3 : ℚ) / 2) ^ T ≤ (2 : ℚ) ^ E := by
        calc ((3 : ℚ) / 2) ^ T
            ≤ ((2 * d : ℕ) : ℚ) ^ d * (B : ℚ) ^ (2 * d * d + d) := hpow_le
          _ ≤ (2 : ℚ) ^ (d * (d + 1)) * (2 : ℚ) ^ ((2 * d * d + d) * sBV) :=
              mul_le_mul h2d_le hB_pow (by positivity) (by positivity)
          _ = (2 : ℚ) ^ E := by rw [← pow_add]
      have hsq : (((3 : ℚ) / 2) ^ T) ^ 2 ≤ ((2 : ℚ) ^ E) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hle2E 2
      have h94 : (2 : ℚ) ^ T < (((3 : ℚ) / 2) ^ T) ^ 2 := by
        rw [← pow_mul, mul_comm T 2, pow_mul]
        have h94_gt : (2 : ℚ) < ((3 : ℚ) / 2) ^ 2 := by norm_num
        exact pow_lt_pow_left₀ h94_gt (by norm_num) (by omega)
      have h2_lt : ((2 : ℚ) ^ E) ^ 2 < (2 : ℚ) ^ T := by
        rw [← pow_mul, hT_eq, pow_succ, mul_comm E 2]
        have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 * E) := by positivity
        linarith
      linarith
    · exact hr
  -- Now establish the exact inverse and ball inclusions for `simplexRound P`.
  set MList := simplexEdgeMatList d verts
  set MQ := listToRatMat d d MList
  set MinvList := invertRatMat d MList
  set MinvQ := listToRatMat d d MinvList
  obtain ⟨hMMi, hMiM⟩ := invertRatMat_spec MList hT_det
  set scaleQ : ℚ := ((d * (d + 1) : ℕ) : ℚ)
  have hscale_posQ : (0 : ℚ) < scaleQ := by
    have : 0 < d * (d + 1) := Nat.mul_pos (by omega) (Nat.succ_pos d)
    dsimp only [scaleQ]; exact_mod_cast this
  have hscale_neQ : scaleQ ≠ 0 := hscale_posQ.ne'
  set res := simplexRound P
  have hTlinQ : listToRatMat d d res.linMap = scaleQ • MinvQ := by
    ext i j
    change ((res.linMap.getD i.val []).getD j.val 0) = scaleQ * MinvQ i j
    dsimp only [res]; rw [simplexRound_linMap]
    rw [getD_map_range_sr _ _ _ [] i.isLt, getD_map_range_sr _ _ _ 0 j.isLt]; rfl
  have hTinvQ : listToRatMat d d res.invLinMap = scaleQ⁻¹ • MQ := by
    ext i j
    change ((res.invLinMap.getD i.val []).getD j.val 0) = scaleQ⁻¹ * MQ i j
    dsimp only [res]; rw [simplexRound_invLinMap]
    rw [getD_map_range_sr _ _ _ [] i.isLt, getD_map_range_sr _ _ _ 0 j.isLt, div_eq_inv_mul]; rfl
  have hmulQ1 : listToRatMat d d res.linMap * listToRatMat d d res.invLinMap = 1 := by
    rw [hTlinQ, hTinvQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hscale_neQ,
      one_smul, hMiM]
  have hmulQ2 : listToRatMat d d res.invLinMap * listToRatMat d d res.linMap = 1 := by
    rw [hTinvQ, hTlinQ, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hscale_neQ,
      one_smul, hMMi]
  have hcast_mul : ∀ A B : Matrix (Fin d) (Fin d) ℚ, A * B = 1 →
      A.map (Rat.cast : ℚ → ℝ) * B.map (Rat.cast : ℚ → ℝ) = 1 := by
    intro A B hAB
    ext i j
    have hij := congrFun (congrFun hAB i) j
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.one_apply] at hij ⊢
    by_cases h : i = j
    · subst h; simp only [↓reduceIte] at hij ⊢; exact_mod_cast hij
    · simp only [h, ↓reduceIte] at hij ⊢; exact_mod_cast hij
  -- Barycenter `cQ` equals `(1 / (d + 1)) ∑_{k : Fin (d + 1)} v_k = v_0 + (1 / (d + 1)) (MQ *ᵥ 1)`.
  set v0 := verts.getD 0 []
  set v0Q := listToRatVec d v0
  set v0R : Fin d → ℝ := fun r ↦ (v0Q r : ℝ)
  set cQ := listToRatVec d res.center
  set cR : Fin d → ℝ := fun r ↦ (cQ r : ℝ)
  have hcQ_sum : ∀ r : Fin d, cQ r =
      (∑ k : Fin (d + 1), (verts.getD k.val []).getD r.val 0) / ((d + 1 : ℕ) : ℚ) := by
    intro r
    change res.center.getD r.val 0 = _
    dsimp only [res]; rw [simplexRound_center]
    rw [getD_map_range_sr _ _ _ 0 r.isLt, ratListSum_eq_sum]
    congr 1
    have hsum_list : ∀ (l : List (List ℚ)),
        (l.map fun v ↦ v.getD r.val 0).sum =
          ∑ k : Fin l.length, (l.getD k.val []).getD r.val 0 := by
      intro l
      induction l with
      | nil => simp
      | cons hd tl ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp [Fin.sum_univ_succ]
    rw [hsum_list verts]
    exact Finset.sum_equiv (finCongr hT_len) (fun _ ↦ by simp) (fun _ _ ↦ rfl)
  have hcQ_affine : cQ = v0Q + (((d + 1 : ℕ) : ℚ)⁻¹) • (MQ *ᵥ fun _ : Fin d ↦ (1 : ℚ)) := by
    funext r
    rw [hcQ_sum r, Fin.sum_univ_succ]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_one,
      MQ, MList, simplexEdgeMat_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hd1 : ((d + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    have h0 : verts.getD (0 : Fin (d + 1)).val [] = v0 := rfl
    have hsucc : ∀ k : Fin d, verts.getD k.succ.val [] = verts.getD (k.val + 1) [] := fun _ ↦ rfl
    simp only [h0, hsucc, v0Q, listToRatVec_apply]
    field_simp [hd1]
    push_cast; ring
  have hcQ_feas : P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ cQ ≤ fun i ↦ (P.toRhs i : ℚ) := by
    intro i
    have hd1_pos : (0 : ℚ) < ((d + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos d)
    have hmul : (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ cQ) i =
        (∑ k : Fin (d + 1),
          (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec d (verts.getD k.val [])) i) /
          ((d + 1 : ℕ) : ℚ) := by
      simp only [mulVec, dotProduct, Matrix.map_apply, hcQ_sum, listToRatVec_apply]
      rw [Finset.sum_div]
      have h1 : ∑ j : Fin d, (P.toMatrix i j : ℚ) *
          ((∑ k : Fin (d + 1), (verts.getD k.val []).getD j.val 0) / ((d + 1 : ℕ) : ℚ)) =
          (∑ j : Fin d, ∑ k : Fin (d + 1),
            (P.toMatrix i j : ℚ) * (verts.getD k.val []).getD j.val 0) / ((d + 1 : ℕ) : ℚ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_div_assoc, Finset.mul_sum]
      rw [h1, Finset.sum_comm, Finset.sum_div]
    rw [hmul, div_le_iff₀ hd1_pos]
    have hle : ∑ k : Fin (d + 1),
        (P.toMatrix.map (Int.cast : ℤ → ℚ) *ᵥ listToRatVec d (verts.getD k.val [])) i ≤
        ∑ _k : Fin (d + 1), (P.toRhs i : ℚ) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hmem : verts.getD k.val [] ∈ verts := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      exact hT_feas _ hmem i
    refine hle.trans_eq ?_
    simp [mul_comm]
  -- Inclusion 1: `B₂(0, 1) ⊆ T(P)`.
  have hball_in : ∀ y : Fin d → ℝ, (∑ j : Fin d, y j ^ 2) ≤ 1 →
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
        (cR + (listToRatMat d d res.invLinMap).map (Rat.cast : ℚ → ℝ) *ᵥ y) ≤
        fun i ↦ (P.toRhs i : ℝ) := by
    intro y hy
    have hd_posR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hd1_posR : (0 : ℝ) < (d : ℝ) + 1 := by linarith
    let α : Fin d → ℝ := fun k ↦ 1 / ((d : ℝ) + 1) + y k / ((d : ℝ) * ((d : ℝ) + 1))
    let α0 : ℝ := 1 - ∑ k : Fin d, α k
    have hα_nonneg : ∀ k : Fin d, 0 ≤ α k := fun k ↦ by
      have hyk_sq : y k ^ 2 ≤ 1 :=
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ k)).trans hy
      have hyk_ge : -1 ≤ y k := by nlinarith
      have hnum : 0 ≤ (d : ℝ) + y k := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have heq : α k = ((d : ℝ) + y k) / ((d : ℝ) * ((d : ℝ) + 1)) := by
        dsimp only [α]; field_simp [hd_posR.ne', hd1_posR.ne']
      rw [heq]; exact div_nonneg hnum (mul_nonneg hd_posR.le hd1_posR.le)
    have hα0_nonneg : 0 ≤ α0 := by
      have hcs : (∑ k : Fin d, y k) ^ 2 ≤ (d : ℝ) * ∑ k : Fin d, y k ^ 2 := by
        simpa [Fintype.card_fin] using
          sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin d))) (f := y)
      have hsum_sq : (∑ k : Fin d, y k) ^ 2 ≤ (d : ℝ) ^ 2 := by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      have hsum_le : ∑ k : Fin d, y k ≤ (d : ℝ) := by nlinarith
      have heq : α0 = ((d : ℝ) - ∑ k : Fin d, y k) / ((d : ℝ) * ((d : ℝ) + 1)) := by
        dsimp only [α0, α]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        set Sy := ∑ k : Fin d, y k
        field_simp [hd_posR.ne', hd1_posR.ne']; ring
      rw [heq]; exact div_nonneg (by linarith) (mul_nonneg hd_posR.le hd1_posR.le)
    have hpt_eq : cR + (listToRatMat d d res.invLinMap).map (Rat.cast : ℚ → ℝ) *ᵥ y =
        α0 • v0R + ∑ k : Fin d, α k • (fun r ↦ ((verts.getD (k.val + 1) []).getD r.val 0 : ℝ)) := by
      funext r
      have hcR_r : cR r = v0R r + (1 / ((d : ℝ) + 1)) *
          ∑ k : Fin d, (((verts.getD (k.val + 1) []).getD r.val 0 : ℝ) - v0R r) := by
        have hq := congrFun hcQ_affine r
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, mul_one,
          MQ, MList, simplexEdgeMat_apply, v0Q, listToRatVec_apply] at hq
        have hqR : (cQ r : ℝ) =
            (v0.getD r.val 0 : ℝ) + ((((d + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) *
              ∑ k : Fin d,
                (((verts.getD (k.val + 1) []).getD r.val 0 : ℝ) - (v0.getD r.val 0 : ℝ)) := by
          exact_mod_cast hq
        simpa [cR, v0R, v0Q, listToRatVec_apply, one_div] using hqR
      have hTinv_r : ((listToRatMat d d res.invLinMap).map (Rat.cast : ℚ → ℝ) *ᵥ y) r =
          (1 / ((d : ℝ) * ((d : ℝ) + 1))) *
            ∑ k : Fin d, (((verts.getD (k.val + 1) []).getD r.val 0 : ℝ) - v0R r) * y k := by
        rw [hTinvQ]
        simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
          MQ, MList, simplexEdgeMat_apply, Rat.cast_mul, Rat.cast_inv, Rat.cast_sub,
          Rat.cast_natCast, scaleQ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, v0R, v0Q,
          listToRatVec_apply, v0, one_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        push_cast; field_simp [hd_posR.ne', hd1_posR.ne']
      have hα_sub : cR r + ((listToRatMat d d res.invLinMap).map (Rat.cast : ℚ → ℝ) *ᵥ y) r =
          v0R r + ∑ k : Fin d, α k * (((verts.getD (k.val + 1) []).getD r.val 0 : ℝ) - v0R r) := by
        rw [hcR_r, hTinv_r, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [α]; ring
      change cR r + ((listToRatMat d d res.invLinMap).map (Rat.cast : ℚ → ℝ) *ᵥ y) r = _
      rw [hα_sub]
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, α0, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul]
      ring
    rw [hpt_eq, mulVec_add, mulVec_smul, mulVec_sum]
    intro i
    have hv_feasR : ∀ k : ℕ, k < d + 1 →
        (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
          fun r : Fin d ↦ ((verts.getD k []).getD r.val 0 : ℝ)) i ≤ (P.toRhs i : ℝ) := by
      intro k hk
      have hmem : verts.getD k [] ∈ verts := by
        rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
      have hq := hT_feas _ hmem i
      simp only [mulVec, dotProduct, Matrix.map_apply, listToRatVec_apply] at hq ⊢
      exact_mod_cast hq
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, mulVec_smul, smul_eq_mul]
    calc α0 * (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ v0R) i +
          ∑ k : Fin d, α k * (P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ
            fun r ↦ ((verts.getD (k.val + 1) []).getD r.val 0 : ℝ)) i
        ≤ α0 * (P.toRhs i : ℝ) + ∑ k : Fin d, α k * (P.toRhs i : ℝ) :=
          add_le_add
            (mul_le_mul_of_nonneg_left (hv_feasR 0 (by omega)) hα0_nonneg)
            (Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (hv_feasR (k.val + 1) (by omega)) (hα_nonneg k))
      _ = (α0 + ∑ k : Fin d, α k) * (P.toRhs i : ℝ) := by rw [← Finset.sum_mul, add_mul]
      _ = (P.toRhs i : ℝ) := by dsimp only [α0]; ring
  -- Inclusion 2: `T(P) ⊆ B₂(0, 4 d^{5/2})`.
  have hball_out : ∀ x : Fin d → ℝ,
      P.toMatrix.map (Int.cast : ℤ → ℝ) *ᵥ x ≤ (fun i ↦ (P.toRhs i : ℝ)) →
      ∑ j : Fin d, ((listToRatMat d d res.linMap).map (Rat.cast : ℚ → ℝ) *ᵥ (x - cR)) j ^ 2 ≤
        16 * (d : ℝ) ^ 5 := by
    intro x hx
    have hα_bd := (hround x hx).2
    set MinvR := MinvQ.map (Rat.cast : ℚ → ℝ)
    set α : Fin d → ℝ := MinvR *ᵥ (x - v0R)
    have hMinv_c : MinvR *ᵥ (cR - v0R) = fun _ : Fin d ↦ 1 / ((d : ℝ) + 1) := by
      have hQ : MinvQ *ᵥ (cQ - v0Q) = fun _ : Fin d ↦ ((d + 1 : ℕ) : ℚ)⁻¹ := by
        rw [hcQ_affine, add_sub_cancel_left, mulVec_smul, mulVec_mulVec, hMiM, one_mulVec]
        funext j; simp
      funext j
      have hj := congrFun hQ j
      simp only [MinvR, mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply, cR, v0R] at hj ⊢
      have hjR : ∑ k : Fin d, (MinvQ j k : ℝ) * ((cQ k : ℝ) - (v0Q k : ℝ)) =
          ((((d + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) := by exact_mod_cast hj
      rw [hjR]; push_cast; rw [one_div]
    have hcoord : ∀ j : Fin d,
        ((listToRatMat d d res.linMap).map (Rat.cast : ℚ → ℝ) *ᵥ (x - cR)) j =
          (d : ℝ) * ((d : ℝ) + 1) * (α j - 1 / ((d : ℝ) + 1)) := by
      intro j
      have hxc : x - cR = (x - v0R) - (cR - v0R) := by ext r; simp
      have hmap : (listToRatMat d d res.linMap).map (Rat.cast : ℚ → ℝ) =
          ((d : ℝ) * ((d : ℝ) + 1)) • MinvR := by
        ext r c; rw [hTlinQ]
        simp [MinvR, scaleQ]
      rw [hxc, hmap, smul_mulVec, mulVec_sub, hMinv_c]
      simp [α]
    calc ∑ j : Fin d, ((listToRatMat d d res.linMap).map (Rat.cast : ℚ → ℝ) *ᵥ (x - cR)) j ^ 2
        ≤ ∑ _j : Fin d, (4 * (d : ℝ) ^ 2) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [hcoord j]
          have hαj : |α j| ≤ (3 : ℝ) / 2 := hα_bd j
          have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          have hinv_le : 1 / ((d : ℝ) + 1) ≤ (1 : ℝ) / 2 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          have hinv_pos : (0 : ℝ) ≤ 1 / ((d : ℝ) + 1) := by positivity
          have hdiff : |α j - 1 / ((d : ℝ) + 1)| ≤ 2 := by
            calc |α j - 1 / ((d : ℝ) + 1)|
                ≤ |α j| + |1 / ((d : ℝ) + 1)| := abs_sub _ _
              _ = |α j| + 1 / ((d : ℝ) + 1) := by rw [abs_of_nonneg hinv_pos]
              _ ≤ 3 / 2 + 1 / 2 := add_le_add hαj hinv_le
              _ = 2 := by norm_num
          have hprod : |(d : ℝ) * ((d : ℝ) + 1) * (α j - 1 / ((d : ℝ) + 1))| ≤
              4 * (d : ℝ) ^ 2 := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
            have hd2 : (d : ℝ) * ((d : ℝ) + 1) ≤ 2 * (d : ℝ) ^ 2 := by nlinarith
            calc (d : ℝ) * ((d : ℝ) + 1) * |α j - 1 / ((d : ℝ) + 1)|
                ≤ (2 * (d : ℝ) ^ 2) * 2 := mul_le_mul hd2 hdiff (abs_nonneg _) (by positivity)
              _ = 4 * (d : ℝ) ^ 2 := by ring
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hprod 2
      _ = 16 * (d : ℝ) ^ 5 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact ⟨hmulQ1, hmulQ2, hcast_mul _ _ hmulQ1, hcast_mul _ _ hmulQ2, hcQ_feas, hball_in, hball_out⟩

end RoundingProofs

end Papers.arxiv_2409_03681
