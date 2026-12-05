module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Hori, Kazuyuki Sekitani, "Variants
   of the slacks-based measure with assurance region and zeros in input-output data",
   arXiv:2404.14820, https://arxiv.org/abs/2404.14820. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14820.FrontiersAndRays

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Least-Distance Inefficiency Measures: Lemmas 3 and 8

Formalizes Briec (1999) Corollary 3 specializations and frontier-equivalence identities for the
least-distance inefficiency measures from Sections 3–4 of Hori and Sekitani (`arXiv:2404.14820`):

- `lemma8` (`\eqref{natrualDm}`–`\eqref{natrualminmaxDp}`): invariance of `D^{♮-}` and `D^{♮+}`
  under `∂^w(T)` vs `∂^s(T)` and coordinatewise ray-max minima over `I(x)` and `I(y)`.
- `lemma3` / `lemma3_of_nonneg` (`\eqref{BriecDm}`–`\eqref{CompDp}`): specialization over
  `T ∩ ℝ^{m+s}_{++}` under repaired `\eqref{Vcon}` + `VconNonempty` + `\eqref{Ucon}`.
- `DMinus_eq_DNatMinus_of_pos`, `DPlus_eq_DNatPlus_of_pos`, `F_S_eq_F_SNat_of_pos`,
  `F_B_eq_F_BNat_of_pos`: coincidence of positive-data and natural zero-handling formulations.
- `DNatMinus_nonneg`, `DNatPlus_nonneg`, `DNatMinus_eq_zero_iff_mem_strongFrontier`,
  `DNatPlus_eq_zero_iff_mem_strongFrontier`, and positive-data analogues.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2404_14820

section Lemmas8And3

private lemma dual_in_bound_of_weakFrontier {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (hx : IsNonnegVec x) (hxNe : x ≠ 0) (hy : IsNonnegVec y) (hyNe : y ≠ 0)
    {deltaMinus : Fin m → ℝ} (hd : IsNonnegVec deltaMinus)
    (hdSupp : ∀ i, i ∉ supportIdx x → deltaMinus i = 0)
    (hW : (fun i ↦ x i - deltaMinus i * x i, y) ∈ weakFrontier (pps X Y P Q)) :
    let hxS : (supportIdx x).Nonempty := supportIdx_nonempty_of_isNonnegVec_ne_zero hx hxNe
    (supportIdx x).inf' hxS (rayMaxIn X Y P Q x y) ≤ ∑ i ∈ supportIdx x, deltaMinus i := by
  intro hxS
  let x' : Fin m → ℝ := fun i ↦ x i - deltaMinus i * x i
  obtain ⟨v, u, hvPos, _, hCone, hEq⟩ :=
    exists_pos_separating_weights_of_mem_weakFrontier hX hV hU hy hyNe hW
  obtain ⟨iStar, hiStarMem, hiStarMax⟩ :=
    Finset.exists_max_image (supportIdx x) (fun i ↦ v i * x i) hxS
  have hxiStar : 0 < x iStar := (mem_supportIdx_iff.mp hiStarMem)
  have hcPos : 0 < v iStar * x iStar := mul_pos (hvPos iStar) hxiStar
  have hDiffEq : v ⬝ᵥ x - u ⬝ᵥ y = ∑ i ∈ supportIdx x, deltaMinus i * (v i * x i) := by
    have h1 : v ⬝ᵥ x - v ⬝ᵥ x' = ∑ i : Fin m, deltaMinus i * (v i * x i) := by
      simp only [dotProduct, x']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h2 : ∑ i : Fin m, deltaMinus i * (v i * x i) =
        ∑ i ∈ supportIdx x, deltaMinus i * (v i * x i) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
      rw [hdSupp i hi, zero_mul]
    linarith
  let vTilt : Fin m → ℝ := (1 / v iStar) • v
  let uTilt : Fin s → ℝ := (1 / v iStar) • u
  have hTiltValid : ConeDualValid X Y P Q vTilt uTilt := by
    have hScale : 0 ≤ 1 / v iStar := div_nonneg zero_le_one (hvPos iStar).le
    refine ⟨fun i ↦ mul_nonneg hScale (hCone.1 i), fun r ↦ mul_nonneg hScale (hCone.2.1 r),
      fun j ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
    · have h1 : uTilt ⬝ᵥ Y j = (1 / v iStar) * (u ⬝ᵥ Y j) := by
        simp [uTilt, dotProduct, Finset.mul_sum, mul_assoc]
      have h2 : vTilt ⬝ᵥ X j = (1 / v iStar) * (v ⬝ᵥ X j) := by
        simp [vTilt, dotProduct, Finset.mul_sum, mul_assoc]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hCone.2.2.1 j) hScale
    · rw [Matrix.mulVec_smul]
      exact mul_nonpos_of_nonneg_of_nonpos hScale (hCone.2.2.2.1 a)
    · rw [Matrix.mulVec_smul]
      exact mul_nonpos_of_nonneg_of_nonpos hScale (hCone.2.2.2.2 b)
  obtain ⟨_, vOpt, uOpt, _, _, hUnitEq, hUnitMin⟩ :=
    rayMaxInUnit_eq_dual (fun j ↦ (hX j).1) hV hVne hxT iStar
  have hUnitLe : rayMaxInUnit X Y P Q x y iStar ≤ vTilt ⬝ᵥ x - uTilt ⬝ᵥ y := by
    rw [hUnitEq]
    exact hUnitMin vTilt uTilt hTiltValid (by simp [vTilt, (hvPos iStar).ne'])
  have hRayLe : rayMaxIn X Y P Q x y iStar ≤ ∑ i ∈ supportIdx x, deltaMinus i := by
    rw [rayMaxIn_eq_rayMaxInUnit_div (fun j ↦ (hX j).1) hV hVne hxT hxiStar]
    have hTiltObj : vTilt ⬝ᵥ x - uTilt ⬝ᵥ y = (v ⬝ᵥ x - u ⬝ᵥ y) / v iStar := by
      simp [vTilt, uTilt, dotProduct, Finset.mul_sum, mul_assoc, div_eq_inv_mul, mul_sub]
    calc rayMaxInUnit X Y P Q x y iStar / x iStar
        ≤ ((v ⬝ᵥ x - u ⬝ᵥ y) / v iStar) / x iStar :=
          div_le_div_of_nonneg_right (hUnitLe.trans_eq hTiltObj) hxiStar.le
      _ = (∑ i ∈ supportIdx x, deltaMinus i * (v i * x i)) / (v iStar * x iStar) := by
          rw [hDiffEq, div_div]
      _ ≤ (∑ i ∈ supportIdx x, deltaMinus i * (v iStar * x iStar)) / (v iStar * x iStar) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun i hi ↦ ?_) hcPos.le
          exact mul_le_mul_of_nonneg_left (hiStarMax i hi) (hd i)
      _ = ∑ i ∈ supportIdx x, deltaMinus i := by
          rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hcPos.ne']
  exact (Finset.inf'_le (rayMaxIn X Y P Q x y) hiStarMem).trans hRayLe

private lemma dual_out_bound_of_weakFrontier {n m s p q : ℕ}
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxT : (x, y) ∈ pps X Y P Q)
    (hy : IsNonnegVec y) (hyNe : y ≠ 0)
    {deltaPlus : Fin s → ℝ} (hd : IsNonnegVec deltaPlus)
    (hdSupp : ∀ r, r ∉ supportIdx y → deltaPlus r = 0)
    (hW : (x, fun r ↦ y r + deltaPlus r * y r) ∈ weakFrontier (pps X Y P Q)) :
    let hyS : (supportIdx y).Nonempty := supportIdx_nonempty_of_isNonnegVec_ne_zero hy hyNe
    (supportIdx y).inf' hyS (rayMaxOut X Y P Q x y) ≤ ∑ r ∈ supportIdx y, deltaPlus r := by
  intro hyS
  let y' : Fin s → ℝ := fun r ↦ y r + deltaPlus r * y r
  have hy'Nonneg : IsNonnegVec y' := fun r ↦ by
    dsimp [y']; nlinarith [hy r, hd r]
  have hy'Ne : y' ≠ 0 := by
    intro h0
    apply hyNe
    ext r
    rw [Pi.zero_apply]
    have hr0 := congrFun h0 r
    dsimp [y'] at hr0
    have hPosProd : 0 ≤ deltaPlus r * y r := mul_nonneg (hd r) (hy r)
    exact le_antisymm (by linarith) (hy r)
  obtain ⟨v, u, _, huPos, hCone, hEq⟩ :=
    exists_pos_separating_weights_of_mem_weakFrontier hX hV hU hy'Nonneg hy'Ne hW
  obtain ⟨rStar, hrStarMem, hrStarMax⟩ :=
    Finset.exists_max_image (supportIdx y) (fun r ↦ u r * y r) hyS
  have hyrStar : 0 < y rStar := (mem_supportIdx_iff.mp hrStarMem)
  have hcPos : 0 < u rStar * y rStar := mul_pos (huPos rStar) hyrStar
  have hDiffEq : v ⬝ᵥ x - u ⬝ᵥ y = ∑ r ∈ supportIdx y, deltaPlus r * (u r * y r) := by
    have h1 : u ⬝ᵥ y' - u ⬝ᵥ y = ∑ r : Fin s, deltaPlus r * (u r * y r) := by
      simp only [dotProduct, y']
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      ring
    have h2 : ∑ r : Fin s, deltaPlus r * (u r * y r) =
        ∑ r ∈ supportIdx y, deltaPlus r * (u r * y r) := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ ?_
      rw [hdSupp r hr, zero_mul]
    linarith
  let vTilt : Fin m → ℝ := (1 / u rStar) • v
  let uTilt : Fin s → ℝ := (1 / u rStar) • u
  have hTiltValid : ConeDualValid X Y P Q vTilt uTilt := by
    have hScale : 0 ≤ 1 / u rStar := div_nonneg zero_le_one (huPos rStar).le
    refine ⟨fun i ↦ mul_nonneg hScale (hCone.1 i), fun r ↦ mul_nonneg hScale (hCone.2.1 r),
      fun j ↦ ?_, fun a ↦ ?_, fun b ↦ ?_⟩
    · have h1 : uTilt ⬝ᵥ Y j = (1 / u rStar) * (u ⬝ᵥ Y j) := by
        simp [uTilt, dotProduct, Finset.mul_sum, mul_assoc]
      have h2 : vTilt ⬝ᵥ X j = (1 / u rStar) * (v ⬝ᵥ X j) := by
        simp [vTilt, dotProduct, Finset.mul_sum, mul_assoc]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left (hCone.2.2.1 j) hScale
    · rw [Matrix.mulVec_smul]
      exact mul_nonpos_of_nonneg_of_nonpos hScale (hCone.2.2.2.1 a)
    · rw [Matrix.mulVec_smul]
      exact mul_nonpos_of_nonneg_of_nonpos hScale (hCone.2.2.2.2 b)
  obtain ⟨_, vOpt, uOpt, _, _, hUnitEq, hUnitMin⟩ :=
    rayMaxOutUnit_eq_dual hX hV hVne hU hxT rStar
  have hUnitLe : rayMaxOutUnit X Y P Q x y rStar ≤ vTilt ⬝ᵥ x - uTilt ⬝ᵥ y := by
    rw [hUnitEq]
    exact hUnitMin vTilt uTilt hTiltValid (by simp [uTilt, (huPos rStar).ne'])
  have hRayLe : rayMaxOut X Y P Q x y rStar ≤ ∑ r ∈ supportIdx y, deltaPlus r := by
    rw [rayMaxOut_eq_rayMaxOutUnit_div hX hV hVne hU hxT hyrStar]
    have hTiltObj : vTilt ⬝ᵥ x - uTilt ⬝ᵥ y = (v ⬝ᵥ x - u ⬝ᵥ y) / u rStar := by
      simp [vTilt, uTilt, dotProduct, Finset.mul_sum, mul_assoc, div_eq_inv_mul, mul_sub]
    calc rayMaxOutUnit X Y P Q x y rStar / y rStar
        ≤ ((v ⬝ᵥ x - u ⬝ᵥ y) / u rStar) / y rStar :=
          div_le_div_of_nonneg_right (hUnitLe.trans_eq hTiltObj) hyrStar.le
      _ = (∑ r ∈ supportIdx y, deltaPlus r * (u r * y r)) / (u rStar * y rStar) := by
          rw [hDiffEq, div_div]
      _ ≤ (∑ r ∈ supportIdx y, deltaPlus r * (u rStar * y rStar)) / (u rStar * y rStar) := by
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun r hr ↦ ?_) hcPos.le
          exact mul_le_mul_of_nonneg_left (hrStarMax r hr) (hd r)
      _ = ∑ r ∈ supportIdx y, deltaPlus r := by
          rw [← Finset.sum_mul, mul_div_cancel_right₀ _ hcPos.ne']
  exact (Finset.inf'_le (rayMaxOut X Y P Q x y) hrStarMem).trans hRayLe

/-- **Lemma 8** (`\label{Lemma8}`, `\eqref{natrualDm}`–`\eqref{natrualminmaxDp}`,
`manuscript_0419.tex:589-609`):
Both `D^{♮-}` and `D^{♮+}` are invariant when replacing `∂^s(T)` with `∂^w(T)` and equal
the coordinatewise ray-max minima over `I(x)` and `I(y)`. -/
theorem lemma8 {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ}
    (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    let hxS : (supportIdx x).Nonempty :=
      supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.1 hxy.2.2.1
    let hyS : (supportIdx y).Nonempty :=
      supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.2.2.1 hxy.2.2.2.2
    (DNatMinus X Y P Q x y =
        sInf {val : ℝ | ∃ deltaMinus : Fin m → ℝ,
          IsNonnegVec deltaMinus ∧
          (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
          (fun i ↦ x i - deltaMinus i * x i, y) ∈ weakFrontier (pps X Y P Q) ∧
          val = ∑ i ∈ supportIdx x, deltaMinus i} ∧
      DNatMinus X Y P Q x y = (supportIdx x).inf' hxS (rayMaxIn X Y P Q x y)) ∧
    (DNatPlus X Y P Q x y =
        sInf {val : ℝ | ∃ deltaPlus : Fin s → ℝ,
          IsNonnegVec deltaPlus ∧
          (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
          (x, fun r ↦ y r + deltaPlus r * y r) ∈ weakFrontier (pps X Y P Q) ∧
          val = ∑ r ∈ supportIdx y, deltaPlus r} ∧
      DNatPlus X Y P Q x y = (supportIdx y).inf' hyS (rayMaxOut X Y P Q x y)) := by
  intro hxS hyS
  obtain ⟨hxT, hx, hxNe, hy, hyNe⟩ := hxy
  have hIn : DNatMinus X Y P Q x y = (supportIdx x).inf' hxS (rayMaxIn X Y P Q x y) ∧
      sInf {val : ℝ | ∃ deltaMinus : Fin m → ℝ,
        IsNonnegVec deltaMinus ∧
        (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
        (fun i ↦ x i - deltaMinus i * x i, y) ∈ weakFrontier (pps X Y P Q) ∧
        val = ∑ i ∈ supportIdx x, deltaMinus i} =
        (supportIdx x).inf' hxS (rayMaxIn X Y P Q x y) := by
    obtain ⟨iMin, hiMinMem, hiMinEq⟩ :=
      Finset.exists_mem_eq_inf' hxS (rayMaxIn X Y P Q x y)
    have hxiMin : 0 < x iMin := mem_supportIdx_iff.mp hiMinMem
    obtain ⟨hNonneg, hStrong, _⟩ :=
      rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyNe hxiMin
    let deltaStar : Fin m → ℝ := (rayMaxIn X Y P Q x y iMin) • Pi.single iMin 1
    have hPtEq : (fun i ↦ x i - deltaStar i * x i) =
        x - (rayMaxIn X Y P Q x y iMin * x iMin) • Pi.single iMin 1 := by
      ext i
      by_cases hi : i = iMin
      · subst hi; simp [deltaStar]
      · simp [deltaStar, hi]
    have hdNonneg : IsNonnegVec deltaStar := fun i ↦ by
      by_cases hi : i = iMin
      · subst hi; simpa [deltaStar] using hNonneg
      · simp [deltaStar, hi]
    have hdSupp : ∀ i, i ∉ supportIdx x → deltaStar i = 0 := fun i hi ↦ by
      have hne : i ≠ iMin := fun hEq ↦ hi (hEq ▸ hiMinMem)
      simp [deltaStar, hne]
    have hdStrong : (fun i ↦ x i - deltaStar i * x i, y) ∈ strongFrontier (pps X Y P Q) := by
      rwa [hPtEq]
    have hdWeak : (fun i ↦ x i - deltaStar i * x i, y) ∈ weakFrontier (pps X Y P Q) :=
      strongFrontier_subset_weakFrontier (pps X Y P Q) hdStrong
    have hSum : ∑ i ∈ supportIdx x, deltaStar i =
        (supportIdx x).inf' hxS (rayMaxIn X Y P Q x y) := by
      classical
      simp only [deltaStar, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', hiMinMem, ↓reduceIte]
      exact hiMinEq.symm
    have hStrongBdd : ∀ val ∈ {val : ℝ | ∃ deltaMinus : Fin m → ℝ,
        IsNonnegVec deltaMinus ∧ (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
        (fun i ↦ x i - deltaMinus i * x i, y) ∈ strongFrontier (pps X Y P Q) ∧
        val = ∑ i ∈ supportIdx x, deltaMinus i},
        (supportIdx x).inf' hxS (rayMaxIn X Y P Q x y) ≤ val := by
      rintro _ ⟨dM, hdM, hdMSupp, hSF, rfl⟩
      exact dual_in_bound_of_weakFrontier hX hV hVne hU hxT hx hxNe hy hyNe hdM hdMSupp
        (strongFrontier_subset_weakFrontier _ hSF)
    have hWeakBdd : ∀ val ∈ {val : ℝ | ∃ deltaMinus : Fin m → ℝ,
        IsNonnegVec deltaMinus ∧ (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
        (fun i ↦ x i - deltaMinus i * x i, y) ∈ weakFrontier (pps X Y P Q) ∧
        val = ∑ i ∈ supportIdx x, deltaMinus i},
        (supportIdx x).inf' hxS (rayMaxIn X Y P Q x y) ≤ val := by
      rintro _ ⟨dM, hdM, hdMSupp, hWF, rfl⟩
      exact dual_in_bound_of_weakFrontier hX hV hVne hU hxT hx hxNe hy hyNe hdM hdMSupp hWF
    constructor
    · rw [DNatMinus_def]
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨_, hStrongBdd⟩ ⟨deltaStar, hdNonneg, hdSupp, hdStrong, hSum.symm⟩
      · exact le_csInf ⟨_, deltaStar, hdNonneg, hdSupp, hdStrong, hSum.symm⟩ hStrongBdd
    · refine le_antisymm ?_ ?_
      · exact csInf_le ⟨_, hWeakBdd⟩ ⟨deltaStar, hdNonneg, hdSupp, hdWeak, hSum.symm⟩
      · exact le_csInf ⟨_, deltaStar, hdNonneg, hdSupp, hdWeak, hSum.symm⟩ hWeakBdd
  have hOut : DNatPlus X Y P Q x y = (supportIdx y).inf' hyS (rayMaxOut X Y P Q x y) ∧
      sInf {val : ℝ | ∃ deltaPlus : Fin s → ℝ,
        IsNonnegVec deltaPlus ∧
        (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
        (x, fun r ↦ y r + deltaPlus r * y r) ∈ weakFrontier (pps X Y P Q) ∧
        val = ∑ r ∈ supportIdx y, deltaPlus r} =
        (supportIdx y).inf' hyS (rayMaxOut X Y P Q x y) := by
    obtain ⟨rMin, hrMinMem, hrMinEq⟩ :=
      Finset.exists_mem_eq_inf' hyS (rayMaxOut X Y P Q x y)
    have hyrMin : 0 < y rMin := mem_supportIdx_iff.mp hrMinMem
    obtain ⟨hNonneg, hStrong, _⟩ :=
      rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hxT hy hyrMin
    let deltaStar : Fin s → ℝ := (rayMaxOut X Y P Q x y rMin) • Pi.single rMin 1
    have hPtEq : (fun r ↦ y r + deltaStar r * y r) =
        y + (rayMaxOut X Y P Q x y rMin * y rMin) • Pi.single rMin 1 := by
      ext r
      by_cases hr : r = rMin
      · subst hr; simp [deltaStar]
      · simp [deltaStar, hr]
    have hdNonneg : IsNonnegVec deltaStar := fun r ↦ by
      by_cases hr : r = rMin
      · subst hr; simpa [deltaStar] using hNonneg
      · simp [deltaStar, hr]
    have hdSupp : ∀ r, r ∉ supportIdx y → deltaStar r = 0 := fun r hr ↦ by
      have hne : r ≠ rMin := fun hEq ↦ hr (hEq ▸ hrMinMem)
      simp [deltaStar, hne]
    have hdStrong : (x, fun r ↦ y r + deltaStar r * y r) ∈ strongFrontier (pps X Y P Q) := by
      rwa [hPtEq]
    have hdWeak : (x, fun r ↦ y r + deltaStar r * y r) ∈ weakFrontier (pps X Y P Q) :=
      strongFrontier_subset_weakFrontier (pps X Y P Q) hdStrong
    have hSum : ∑ r ∈ supportIdx y, deltaStar r =
        (supportIdx y).inf' hyS (rayMaxOut X Y P Q x y) := by
      classical
      simp only [deltaStar, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', hrMinMem, ↓reduceIte]
      exact hrMinEq.symm
    have hStrongBdd : ∀ val ∈ {val : ℝ | ∃ deltaPlus : Fin s → ℝ,
        IsNonnegVec deltaPlus ∧ (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
        (x, fun r ↦ y r + deltaPlus r * y r) ∈ strongFrontier (pps X Y P Q) ∧
        val = ∑ r ∈ supportIdx y, deltaPlus r},
        (supportIdx y).inf' hyS (rayMaxOut X Y P Q x y) ≤ val := by
      rintro _ ⟨dP, hdP, hdPSupp, hSF, rfl⟩
      exact dual_out_bound_of_weakFrontier hX hV hVne hU hxT hy hyNe hdP hdPSupp
        (strongFrontier_subset_weakFrontier _ hSF)
    have hWeakBdd : ∀ val ∈ {val : ℝ | ∃ deltaPlus : Fin s → ℝ,
        IsNonnegVec deltaPlus ∧ (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
        (x, fun r ↦ y r + deltaPlus r * y r) ∈ weakFrontier (pps X Y P Q) ∧
        val = ∑ r ∈ supportIdx y, deltaPlus r},
        (supportIdx y).inf' hyS (rayMaxOut X Y P Q x y) ≤ val := by
      rintro _ ⟨dP, hdP, hdPSupp, hWF, rfl⟩
      exact dual_out_bound_of_weakFrontier hX hV hVne hU hxT hy hyNe hdP hdPSupp hWF
    constructor
    · rw [DNatPlus_def]
      refine le_antisymm ?_ ?_
      · exact csInf_le ⟨_, hStrongBdd⟩ ⟨deltaStar, hdNonneg, hdSupp, hdStrong, hSum.symm⟩
      · exact le_csInf ⟨_, deltaStar, hdNonneg, hdSupp, hdStrong, hSum.symm⟩ hStrongBdd
    · refine le_antisymm ?_ ?_
      · exact csInf_le ⟨_, hWeakBdd⟩ ⟨deltaStar, hdNonneg, hdSupp, hdWeak, hSum.symm⟩
      · exact le_csInf ⟨_, deltaStar, hdNonneg, hdSupp, hdWeak, hSum.symm⟩ hWeakBdd
  exact ⟨⟨hIn.1.trans hIn.2.symm, hIn.1⟩, ⟨hOut.1.trans hOut.2.symm, hOut.1⟩⟩

/-- On strictly positive inputs `x > 0`, `D^- = D^{♮-}`. -/
lemma DMinus_eq_DNatMinus_of_pos {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    {x : Fin m → ℝ} (y : Fin s → ℝ) (hx : IsPosVec x) :
    DMinus X Y P Q x y = DNatMinus X Y P Q x y := by
  have hSupp : supportIdx x = Finset.univ := supportIdx_eq_univ_of_isPosVec hx
  rw [DMinus_def, DNatMinus_def]
  congr 1; ext val
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨dM, hdM, hFront, rfl⟩
    refine ⟨fun i ↦ dM i / x i, fun i ↦ div_nonneg (hdM i) (hx i).le,
      fun i hi ↦ absurd (by simp [hSupp]) hi, ?_, by simp [hSupp]⟩
    have hEq : (fun i ↦ x i - dM i / x i * x i) = x - dM := by
      ext i; simp [div_mul_cancel₀ _ (hx i).ne']
    rwa [hEq]
  · rintro ⟨deltaM, hdM, _, hFront, rfl⟩
    refine ⟨fun i ↦ deltaM i * x i, fun i ↦ mul_nonneg (hdM i) (hx i).le, hFront, ?_⟩
    simp only [hSupp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_div_cancel_right₀ _ (hx i).ne']

/-- On strictly positive outputs `y > 0`, `D^+ = D^{♮+}`. -/
lemma DPlus_eq_DNatPlus_of_pos {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    (x : Fin m → ℝ) {y : Fin s → ℝ} (hy : IsPosVec y) :
    DPlus X Y P Q x y = DNatPlus X Y P Q x y := by
  have hSupp : supportIdx y = Finset.univ := supportIdx_eq_univ_of_isPosVec hy
  rw [DPlus_def, DNatPlus_def]
  congr 1; ext val
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨dP, hdP, hFront, rfl⟩
    refine ⟨fun r ↦ dP r / y r, fun r ↦ div_nonneg (hdP r) (hy r).le,
      fun r hr ↦ absurd (by simp [hSupp]) hr, ?_, by simp [hSupp]⟩
    have hEq : (fun r ↦ y r + dP r / y r * y r) = y + dP := by
      ext r; simp [div_mul_cancel₀ _ (hy r).ne']
    rwa [hEq]
  · rintro ⟨deltaP, hdP, _, hFront, rfl⟩
    refine ⟨fun r ↦ deltaP r * y r, fun r ↦ mul_nonneg (hdP r) (hy r).le, hFront, ?_⟩
    simp only [hSupp]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [mul_div_cancel_right₀ _ (hy r).ne']

private lemma gPlus_eq_gNatPlus_div {s : ℕ} (y dP : Fin s → ℝ)
    (hSy : supportIdx y = Finset.univ) :
    gPlus y dP = gNatPlus y (fun r ↦ dP r / y r) := by
  rw [gPlus_def, gNatPlus_def, hSy]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

private lemma gPlus_mul_eq_gNatPlus {s : ℕ} {y deltaP : Fin s → ℝ} (hy : IsPosVec y)
    (hSy : supportIdx y = Finset.univ) :
    gPlus y (fun r ↦ deltaP r * y r) = gNatPlus y deltaP := by
  rw [gPlus_def, gNatPlus_def, hSy]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ mul_div_cancel_right₀ _ (hy r).ne'

private lemma hPlus_eq_hNatPlus_div {s : ℕ} [NeZero s] (y dP : Fin s → ℝ)
    (hSy : supportIdx y = Finset.univ) :
    hPlus y dP = hNatPlus y (fun r ↦ dP r / y r) := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [hPlus_def, hNatPlus_def, hSy, Finset.card_univ, Fintype.card_fin, div_self hs,
    add_sub_cancel_right]

private lemma hPlus_mul_eq_hNatPlus {s : ℕ} [NeZero s] {y deltaP : Fin s → ℝ} (hy : IsPosVec y)
    (hSy : supportIdx y = Finset.univ) :
    hPlus y (fun r ↦ deltaP r * y r) = hNatPlus y deltaP := by
  have hs : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne s)
  rw [hPlus_def, hNatPlus_def, hSy, Finset.card_univ, Fintype.card_fin, div_self hs,
    add_sub_cancel_right]
  congr 1
  exact Finset.sum_congr rfl fun r _ ↦ by rw [mul_div_cancel_right₀ _ (hy r).ne']

/-- On strictly positive data `(x, y) ∈ ℝ^{m+s}_{++}`, `F_S = F_S^♮`. -/
lemma F_S_eq_F_SNat_of_pos {n m s p q : ℕ}
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hx : IsPosVec x) (hy : IsPosVec y) :
    F_S X Y P Q x y = F_SNat X Y P Q x y := by
  have hSx : supportIdx x = Finset.univ := supportIdx_eq_univ_of_isPosVec hx
  have hSy : supportIdx y = Finset.univ := supportIdx_eq_univ_of_isPosVec hy
  rw [F_S_def, F_SNat_def]
  congr 1; ext val
  simp only [Set.mem_ofPred_eq, frontierSlackFeasible_iff, natSlackFeasible_iff]
  constructor
  · rintro ⟨dM, dP, ⟨hdM, hdP, hFront⟩, rfl⟩
    refine ⟨fun i ↦ dM i / x i, fun r ↦ dP r / y r,
      ⟨fun i ↦ div_nonneg (hdM i) (hx i).le, fun r ↦ div_nonneg (hdP r) (hy r).le,
        fun i hi ↦ absurd (by simp [hSx]) hi, fun r hr ↦ absurd (by simp [hSy]) hr, ?_⟩, ?_⟩
    · have hEqX : (fun i ↦ x i - dM i / x i * x i) = x - dM := by
        ext i; simp [div_mul_cancel₀ _ (hx i).ne']
      have hEqY : (fun r ↦ y r + dP r / y r * y r) = y + dP := by
        ext r; simp [div_mul_cancel₀ _ (hy r).ne']
      rwa [hEqX, hEqY]
    · rw [gMinus_def, gNatMinus_def, hSx, gPlus_eq_gNatPlus_div y dP hSy]
  · rintro ⟨deltaM, deltaP, ⟨hdM, hdP, _, _, hFront⟩, rfl⟩
    refine ⟨fun i ↦ deltaM i * x i, fun r ↦ deltaP r * y r,
      ⟨fun i ↦ mul_nonneg (hdM i) (hx i).le, fun r ↦ mul_nonneg (hdP r) (hy r).le, hFront⟩, ?_⟩
    rw [gMinus_def, gNatMinus_def, hSx, gPlus_mul_eq_gNatPlus hy hSy]
    congr 1
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ (mul_div_cancel_right₀ _ (hx i).ne').symm

/-- On strictly positive data `(x, y) ∈ ℝ^{m+s}_{++}`, `F_B = F_B^♮`. -/
lemma F_B_eq_F_BNat_of_pos {n m s p q : ℕ} [NeZero s]
    (X : Fin n → Fin m → ℝ) (Y : Fin n → Fin s → ℝ)
    (P : Matrix (Fin m) (Fin p) ℝ) (Q : Matrix (Fin s) (Fin q) ℝ)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hx : IsPosVec x) (hy : IsPosVec y) :
    F_B X Y P Q x y = F_BNat X Y P Q x y := by
  have hSx : supportIdx x = Finset.univ := supportIdx_eq_univ_of_isPosVec hx
  have hSy : supportIdx y = Finset.univ := supportIdx_eq_univ_of_isPosVec hy
  rw [F_B_def, F_BNat_def]
  congr 1; ext val
  simp only [Set.mem_ofPred_eq, frontierSlackFeasible_iff, natSlackFeasible_iff]
  constructor
  · rintro ⟨dM, dP, ⟨hdM, hdP, hFront⟩, rfl⟩
    refine ⟨fun i ↦ dM i / x i, fun r ↦ dP r / y r,
      ⟨fun i ↦ div_nonneg (hdM i) (hx i).le, fun r ↦ div_nonneg (hdP r) (hy r).le,
        fun i hi ↦ absurd (by simp [hSx]) hi, fun r hr ↦ absurd (by simp [hSy]) hr, ?_⟩, ?_⟩
    · have hEqX : (fun i ↦ x i - dM i / x i * x i) = x - dM := by
        ext i; simp [div_mul_cancel₀ _ (hx i).ne']
      have hEqY : (fun r ↦ y r + dP r / y r * y r) = y + dP := by
        ext r; simp [div_mul_cancel₀ _ (hy r).ne']
      rwa [hEqX, hEqY]
    · rw [gMinus_def, gNatMinus_def, hSx, hPlus_eq_hNatPlus_div y dP hSy]
  · rintro ⟨deltaM, deltaP, ⟨hdM, hdP, _, _, hFront⟩, rfl⟩
    refine ⟨fun i ↦ deltaM i * x i, fun r ↦ deltaP r * y r,
      ⟨fun i ↦ mul_nonneg (hdM i) (hx i).le, fun r ↦ mul_nonneg (hdP r) (hy r).le, hFront⟩, ?_⟩
    rw [gMinus_def, gNatMinus_def, hSx, hPlus_mul_eq_hNatPlus hy hSy]
    congr 1
    congr 2
    exact Finset.sum_congr rfl fun i _ ↦ (mul_div_cancel_right₀ _ (hx i).ne').symm

/-- **Lemma 3** (`\label{Le3}`, `\eqref{BriecDm}`–`\eqref{CompDp}`, `manuscript_0419.tex:452-471`)
under repaired `\eqref{Vcon}` + `VconNonempty` + `\eqref{Ucon}`, generalized to nonnegative
nonzero DMUs `(X j ≥ 0, X j ≠ 0)`:
over `T ∩ ℝ^{m+s}_{++}`, `D^-` and `D^+` are invariant under replacing `∂^s(T)` with `∂^w(T)`
and equal the coordinatewise ray-max minima. -/
theorem lemma3_of_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    (DMinus X Y P Q x y =
        sInf {val : ℝ | ∃ dMinus : Fin m → ℝ,
          IsNonnegVec dMinus ∧ (x - dMinus, y) ∈ weakFrontier (pps X Y P Q) ∧
          val = ∑ i : Fin m, dMinus i / x i} ∧
      DMinus X Y P Q x y = Finset.univ.inf' Finset.univ_nonempty (rayMaxIn X Y P Q x y)) ∧
    (DPlus X Y P Q x y =
        sInf {val : ℝ | ∃ dPlus : Fin s → ℝ,
          IsNonnegVec dPlus ∧ (x, y + dPlus) ∈ weakFrontier (pps X Y P Q) ∧
          val = ∑ r : Fin s, dPlus r / y r} ∧
      DPlus X Y P Q x y = Finset.univ.inf' Finset.univ_nonempty (rayMaxOut X Y P Q x y)) := by
  have hx := hxy.2.1
  have hy := hxy.2.2
  have hSx : supportIdx x = Finset.univ := supportIdx_eq_univ_of_isPosVec hx
  have hSy : supportIdx y = Finset.univ := supportIdx_eq_univ_of_isPosVec hy
  have h8 := lemma8 hX hV hVne hU (posDomain_subset_nonnegNzDomain X Y P Q hxy)
  dsimp only at h8
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y hx, DPlus_eq_DNatPlus_of_pos X Y P Q x hy]
  have hWeakIn :
      sInf {val : ℝ | ∃ dMinus : Fin m → ℝ,
        IsNonnegVec dMinus ∧ (x - dMinus, y) ∈ weakFrontier (pps X Y P Q) ∧
        val = ∑ i : Fin m, dMinus i / x i} =
      sInf {val : ℝ | ∃ deltaMinus : Fin m → ℝ,
        IsNonnegVec deltaMinus ∧ (∀ i, i ∉ supportIdx x → deltaMinus i = 0) ∧
        (fun i ↦ x i - deltaMinus i * x i, y) ∈ weakFrontier (pps X Y P Q) ∧
        val = ∑ i ∈ supportIdx x, deltaMinus i} := by
    congr 1; ext val
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨dM, hdM, hW, rfl⟩
      refine ⟨fun i ↦ dM i / x i, fun i ↦ div_nonneg (hdM i) (hx i).le,
        fun i hi ↦ absurd (by simp [hSx]) hi, ?_, by simp [hSx]⟩
      have hEq : (fun i ↦ x i - dM i / x i * x i) = x - dM := by
        ext i; simp [div_mul_cancel₀ _ (hx i).ne']
      rwa [hEq]
    · rintro ⟨deltaM, hdM, _, hW, rfl⟩
      refine ⟨fun i ↦ deltaM i * x i, fun i ↦ mul_nonneg (hdM i) (hx i).le, hW, ?_⟩
      simp only [hSx]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_div_cancel_right₀ _ (hx i).ne']
  have hWeakOut :
      sInf {val : ℝ | ∃ dPlus : Fin s → ℝ,
        IsNonnegVec dPlus ∧ (x, y + dPlus) ∈ weakFrontier (pps X Y P Q) ∧
        val = ∑ r : Fin s, dPlus r / y r} =
      sInf {val : ℝ | ∃ deltaPlus : Fin s → ℝ,
        IsNonnegVec deltaPlus ∧ (∀ r, r ∉ supportIdx y → deltaPlus r = 0) ∧
        (x, fun r ↦ y r + deltaPlus r * y r) ∈ weakFrontier (pps X Y P Q) ∧
        val = ∑ r ∈ supportIdx y, deltaPlus r} := by
    congr 1; ext val
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨dP, hdP, hW, rfl⟩
      refine ⟨fun r ↦ dP r / y r, fun r ↦ div_nonneg (hdP r) (hy r).le,
        fun r hr ↦ absurd (by simp [hSy]) hr, ?_, by simp [hSy]⟩
      have hEq : (fun r ↦ y r + dP r / y r * y r) = y + dP := by
        ext r; simp [div_mul_cancel₀ _ (hy r).ne']
      rwa [hEq]
    · rintro ⟨deltaP, hdP, _, hW, rfl⟩
      refine ⟨fun r ↦ deltaP r * y r, fun r ↦ mul_nonneg (hdP r) (hy r).le, hW, ?_⟩
      simp only [hSy]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [mul_div_cancel_right₀ _ (hy r).ne']
  have hInfIn : (supportIdx x).inf' (supportIdx_nonempty_of_isNonnegVec_ne_zero hx.to_isNonnegVec
      hx.ne_zero) (rayMaxIn X Y P Q x y) =
      Finset.univ.inf' Finset.univ_nonempty (rayMaxIn X Y P Q x y) := by
    simp [hSx]
  have hInfOut : (supportIdx y).inf' (supportIdx_nonempty_of_isNonnegVec_ne_zero hy.to_isNonnegVec
      hy.ne_zero) (rayMaxOut X Y P Q x y) =
      Finset.univ.inf' Finset.univ_nonempty (rayMaxOut X Y P Q x y) := by
    simp [hSy]
  exact ⟨⟨h8.1.1.trans hWeakIn.symm, h8.1.2.trans hInfIn⟩,
    ⟨h8.2.1.trans hWeakOut.symm, h8.2.2.trans hInfOut⟩⟩

/-- **Lemma 3** (`\label{Le3}`, `\eqref{BriecDm}`–`\eqref{CompDp}`, `manuscript_0419.tex:452-471`)
under standing positive data `(∀ j, IsPosVec (X j))` and repaired `\eqref{Vcon}` + `VconNonempty`
+ `\eqref{Ucon}`. -/
theorem lemma3 {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsPosVec (X j))
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    (DMinus X Y P Q x y =
        sInf {val : ℝ | ∃ dMinus : Fin m → ℝ,
          IsNonnegVec dMinus ∧ (x - dMinus, y) ∈ weakFrontier (pps X Y P Q) ∧
          val = ∑ i : Fin m, dMinus i / x i} ∧
      DMinus X Y P Q x y = Finset.univ.inf' Finset.univ_nonempty (rayMaxIn X Y P Q x y)) ∧
    (DPlus X Y P Q x y =
        sInf {val : ℝ | ∃ dPlus : Fin s → ℝ,
          IsNonnegVec dPlus ∧ (x, y + dPlus) ∈ weakFrontier (pps X Y P Q) ∧
          val = ∑ r : Fin s, dPlus r / y r} ∧
      DPlus X Y P Q x y = Finset.univ.inf' Finset.univ_nonempty (rayMaxOut X Y P Q x y)) :=
  lemma3_of_nonneg (fun j ↦ ⟨(hX j).to_isNonnegVec, (hX j).ne_zero⟩) hV hVne hU hxy

/-- Nonnegativity of `D^{♮-}` on `nonnegNzDomain`. -/
lemma DNatMinus_nonneg {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    0 ≤ DNatMinus X Y P Q x y := by
  have h8 := lemma8 hX hV hVne hU hxy
  dsimp only at h8
  rw [h8.1.2, Finset.le_inf'_iff]
  intro i hi
  exact (rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hxy.1 hxy.2.2.2.1 hxy.2.2.2.2
    (mem_supportIdx_iff.mp hi)).1

/-- Nonnegativity of `D^{♮+}` on `nonnegNzDomain`. -/
lemma DNatPlus_nonneg {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    0 ≤ DNatPlus X Y P Q x y := by
  have h8 := lemma8 hX hV hVne hU hxy
  dsimp only at h8
  rw [h8.2.2, Finset.le_inf'_iff]
  intro r hr
  exact (rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hxy.1 hxy.2.2.2.1
    (mem_supportIdx_iff.mp hr)).1

/-- Characterization `D^{♮-}(x, y) = 0 ↔ (x, y) ∈ ∂^s(T)` on `nonnegNzDomain`. -/
lemma DNatMinus_eq_zero_iff_mem_strongFrontier {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    DNatMinus X Y P Q x y = 0 ↔ (x, y) ∈ strongFrontier (pps X Y P Q) := by
  have h8 := lemma8 hX hV hVne hU hxy
  dsimp only at h8
  constructor
  · intro h0
    rw [h8.1.2] at h0
    let hxS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.1 hxy.2.2.1
    obtain ⟨i₀, hi₀, hi₀Eq⟩ := Finset.exists_mem_eq_inf' hxS (rayMaxIn X Y P Q x y)
    have hRay0 : rayMaxIn X Y P Q x y i₀ = 0 := by linarith
    have hFront := (rayMaxIn_attained_and_mem_strongFrontier hX hV hVne hU hxy.1
      hxy.2.2.2.1 hxy.2.2.2.2 (mem_supportIdx_iff.mp hi₀)).2.1
    simpa [hRay0] using hFront
  · intro hFront
    have hNonneg := DNatMinus_nonneg hX hV hVne hU hxy
    refine le_antisymm ?_ hNonneg
    rw [DNatMinus_def]
    refine csInf_le ⟨0, ?_⟩ ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, ?_, by simp⟩
    · rintro _ ⟨dM, hdM, _, _, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ hdM i
    · simpa using hFront

/-- Characterization `D^{♮+}(x, y) = 0 ↔ (x, y) ∈ ∂^s(T)` on `nonnegNzDomain`. -/
lemma DNatPlus_eq_zero_iff_mem_strongFrontier {n m s p q : ℕ} [NeZero m]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ nonnegNzDomain X Y P Q) :
    DNatPlus X Y P Q x y = 0 ↔ (x, y) ∈ strongFrontier (pps X Y P Q) := by
  have h8 := lemma8 hX hV hVne hU hxy
  dsimp only at h8
  constructor
  · intro h0
    rw [h8.2.2] at h0
    let hyS := supportIdx_nonempty_of_isNonnegVec_ne_zero hxy.2.2.2.1 hxy.2.2.2.2
    obtain ⟨r₀, hr₀, hr₀Eq⟩ := Finset.exists_mem_eq_inf' hyS (rayMaxOut X Y P Q x y)
    have hRay0 : rayMaxOut X Y P Q x y r₀ = 0 := by linarith
    have hFront := (rayMaxOut_attained_and_mem_strongFrontier hX hV hVne hU hxy.1
      hxy.2.2.2.1 (mem_supportIdx_iff.mp hr₀)).2.1
    simpa [hRay0] using hFront
  · intro hFront
    have hNonneg := DNatPlus_nonneg hX hV hVne hU hxy
    refine le_antisymm ?_ hNonneg
    rw [DNatPlus_def]
    refine csInf_le ⟨0, ?_⟩ ⟨0, fun _ ↦ le_rfl, fun _ _ ↦ rfl, ?_, by simp⟩
    · rintro _ ⟨dP, hdP, _, _, rfl⟩
      exact Finset.sum_nonneg fun r _ ↦ hdP r
    · simpa using hFront

/-- Nonnegativity of `D^-` on `posDomain`. -/
lemma DMinus_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    0 ≤ DMinus X Y P Q x y := by
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y hxy.2.1]
  exact DNatMinus_nonneg hX hV hVne hU (posDomain_subset_nonnegNzDomain X Y P Q hxy)

/-- Nonnegativity of `D^+` on `posDomain`. -/
lemma DPlus_nonneg {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    0 ≤ DPlus X Y P Q x y := by
  rw [DPlus_eq_DNatPlus_of_pos X Y P Q x hxy.2.2]
  exact DNatPlus_nonneg hX hV hVne hU (posDomain_subset_nonnegNzDomain X Y P Q hxy)

/-- Characterization `D^-(x, y) = 0 ↔ (x, y) ∈ ∂^s(T)` on `posDomain`. -/
lemma DMinus_eq_zero_iff_mem_strongFrontier {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    DMinus X Y P Q x y = 0 ↔ (x, y) ∈ strongFrontier (pps X Y P Q) := by
  rw [DMinus_eq_DNatMinus_of_pos X Y P Q y hxy.2.1]
  exact DNatMinus_eq_zero_iff_mem_strongFrontier hX hV hVne hU
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)

/-- Characterization `D^+(x, y) = 0 ↔ (x, y) ∈ ∂^s(T)` on `posDomain`. -/
lemma DPlus_eq_zero_iff_mem_strongFrontier {n m s p q : ℕ} [NeZero m] [NeZero s]
    {X : Fin n → Fin m → ℝ} {Y : Fin n → Fin s → ℝ}
    {P : Matrix (Fin m) (Fin p) ℝ} {Q : Matrix (Fin s) (Fin q) ℝ}
    (hX : ∀ j, IsNonnegVec (X j) ∧ X j ≠ 0)
    (hV : SatisfiesVcon P) (hVne : SatisfiesVconNonempty P) (hU : SatisfiesUcon Q)
    {x : Fin m → ℝ} {y : Fin s → ℝ} (hxy : (x, y) ∈ posDomain X Y P Q) :
    DPlus X Y P Q x y = 0 ↔ (x, y) ∈ strongFrontier (pps X Y P Q) := by
  rw [DPlus_eq_DNatPlus_of_pos X Y P Q x hxy.2.2]
  exact DNatPlus_eq_zero_iff_mem_strongFrontier hX hV hVne hU
    (posDomain_subset_nonnegNzDomain X Y P Q hxy)

end Lemmas8And3

end Papers.arxiv_2404_14820
