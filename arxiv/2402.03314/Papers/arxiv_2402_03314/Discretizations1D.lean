module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03314.InterpWirtinger1D

import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Standard `C^0-P^1` and Saddle-Point Least Squares Discretizations in 1D

Formalization of Sections 4.1 and 4.2 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».dirichletInner_p1Expand_hatH10`,
  `Papers.«arxiv-2402.03314».convectionInner_p1Expand_hatH10`,
  `Papers.«arxiv-2402.03314».dVF_iff_linearSystem`,
  `Papers.«arxiv-2402.03314».existsUnique_dVF`: stiffness/convection Gram formulas, equivalence
  between `dVF` and `((ε / h) S + C) U = F`, and unique solvability for `ε > 0`.
* `Papers.«arxiv-2402.03314».simplifiedVF1d_existsUnique_iff`,
  `Papers.«arxiv-2402.03314».reducedLeftSol`, `Papers.«arxiv-2402.03314».reducedRightSol`:
  `∫₀¹ f = 0` solvability criterion for the simplified `ε = 0` problem in `H¹₀(0, 1)` and unique
  `H¹(0, 1)` solutions of the reduced IVPs `w' = f, w(0) = 0` and `θ' = f, θ(1) = 0`.
* `Papers.«arxiv-2402.03314».mulVec_convectionMatrix_eq_iff_nodalPad_sub`,
  `Papers.«arxiv-2402.03314».existsUnique_convectionMatrix_odd`,
  `Papers.«arxiv-2402.03314».nodalPad_even_of_convectionMatrix_odd`,
  `Papers.«arxiv-2402.03314».nodalPad_odd_of_convectionMatrix_odd`,
  `Papers.«arxiv-2402.03314».exists_convectionMatrix_even_iff`: even/odd decoupling of `C U = F`,
  forward/backward closed form for `n = 2m + 1` (including `f = 1`), and odd-node kernel and
  solvability criterion for `n = 2m`.
* `Papers.«arxiv-2402.03314».IsContinuousSPLSSolution` and
  `Papers.«arxiv-2402.03314».IsDiscreteSPLSSolution`: continuous and discrete SPLS saddle-point
  formulations (`ε > 0` and `ε = 0`).

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Standard `P¹` Galerkin system (`\label{dVF}`, `\label{1d-LS}`, `L636–656`):
  `dirichletInner_p1Expand_hatH10`, `convectionInner_p1Expand_hatH10`, `dVF_iff_linearSystem`,
  `existsUnique_linearSystem`, `existsUnique_dVF`.
* Simplified `ε = 0` problem and reduced `H¹(0, 1)` IVPs (`\label{VF1d-simplified-w}`,
  `\label{VF1d-reduced}`, `\label{VF1d-reduced2}`, `L659–670`, `L712–715`, `L768`):
  `simplifiedVF1d_exists_iff`, `simplifiedVF1d_existsUnique_iff`, `reducedLeftSol`,
  `existsUnique_reducedLeft`, `reducedRightSol`, `existsUnique_reducedRight`.
* Simplified discrete system `C U = F` and parity behavior (`\label{lin-reduced}`,
  `\label{sys-even}`, `\label{sys-odd}`, `\label{sys-sol-odd}`, `\label{sys-sol-odd-f1}`,
  `L679–710`, `L770`): `simplifiedDiscreteVF_iff_convectionMatrix`,
  `mulVec_convectionMatrix_odd_iff_decoupled`, `nodalPad_even_of_convectionMatrix_odd`,
  `nodalPad_odd_of_convectionMatrix_odd`, `nodalPad_even_convectionMatrix_odd_constOneL2`,
  `nodalPad_odd_convectionMatrix_odd_constOneL2`, `evenMeshOddKernelVec`,
  `exists_convectionMatrix_even_iff`, `not_exists_convectionMatrix_even_constOneL2`.
* Continuous and discrete SPLS (`\label{SPLS4model2}`, `\label{SPLS4model-h}`,
  `\label{SPLS4model-h-R}`, `L780–822`): `IsContinuousSPLSSolution`,
  `existsUnique_continuousSPLS`, `exists_continuousSPLS_zero_iff`, `IsDiscreteSPLSSolution`,
  `isDiscreteSPLSSolution_zero_iff`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2402_03314

local instance instIsFiniteMeasureRestrictUnitIntervalOpen :
    IsFiniteMeasure (volume.restrict (unitIntervalOpen : Set ℝ)) :=
  ⟨by simp⟩

/-! ### Section 4.1: Gram Entries and Standard Linear System (`\label{dVF}` ↔ `\label{1d-LS}`) -/

/-- Basis element `hatH10 n hn j` as `p1Expand` of the unit coordinate vector `Pi.single j 1`. -/
theorem hatH10_eq_p1Expand_single (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    hatH10 n hn j = p1Expand n hn (Pi.single j 1) := by
  rw [p1Expand_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [Pi.single_eq_of_ne hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma mulVec_poissonTridiag_eq_nodalPad (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) :
    (Matrix.poissonTridiag (n - 1) *ᵥ c) j =
      2 * nodalPad n c (j.1 + 1) - nodalPad n c j.1 - nodalPad n c (j.1 + 2) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ i : Fin (n - 1), Matrix.poissonTridiag (n - 1) j i * c i =
      (if j.1 = i.1 then 2 * c i else 0) - (if i.1 + 1 = j.1 then c i else 0) -
        (if j.1 + 1 = i.1 then c i else 0) := by
    intro i; rw [Matrix.poissonTridiag_apply]
    by_cases h0 : j.1 = i.1
    · have h1 : i.1 + 1 ≠ j.1 := by omega
      have h2 : j.1 + 1 ≠ i.1 := by omega
      rw [ite_eq_left_iff.2 fun h ↦ absurd h0 h, ite_eq_left_iff.2 fun h ↦ absurd h0 h,
        ite_eq_right_iff.2 fun h ↦ absurd h h1, ite_eq_right_iff.2 fun h ↦ absurd h h2]
      ring
    · by_cases h1 : i.1 + 1 = j.1
      · have h2 : j.1 + 1 ≠ i.1 := by omega
        simp [h0, h1, h2]
      · by_cases h2 : j.1 + 1 = i.1 <;> simp [h0, h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs0 : (∑ i : Fin (n - 1), if j.1 = i.1 then 2 * c i else 0) =
      2 * nodalPad n c (j.1 + 1) := by
    rw [nodalPad_interior, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [show j.1 ≠ i.1 from fun h ↦ hij (Fin.ext h.symm)]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hs1 : (∑ i : Fin (n - 1), if i.1 + 1 = j.1 then c i else 0) = nodalPad n c j.1 := by
    by_cases hj : 1 ≤ j.1
    · let i₀ : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
      have hi₀ : i₀.1 + 1 = j.1 := by dsimp [i₀]; omega
      rw [← hi₀, nodalPad_interior, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hij; simp [show i.1 ≠ i₀.1 from fun h ↦ hij (Fin.ext h)]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · rw [show j.1 = 0 by omega, nodalPad_zero_index]; simp
  have hs2 : (∑ i : Fin (n - 1), if j.1 + 1 = i.1 then c i else 0) = nodalPad n c (j.1 + 2) := by
    by_cases hj : j.1 + 1 < n - 1
    · let i₁ : Fin (n - 1) := ⟨j.1 + 1, hj⟩
      have hi₁ : j.1 + 2 = i₁.1 + 1 := rfl
      rw [hi₁, nodalPad_interior, Finset.sum_eq_single i₁]
      · simp [i₁]
      · intro i _ hij; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hij (Fin.ext h.symm)]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · rw [show j.1 + 2 = n by omega, nodalPad_self_index hn]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]
  rw [hs0, hs1, hs2]

/-- Explicit node-difference action of `convectionMatrix (n - 1)` (`L684–695`):
`(C U)_j = (1 / 2) * (u_{j+2} - u_j)` with `u_0 = u_n = 0`. -/
theorem mulVec_convectionMatrix_apply (n : ℕ) (hn : 1 ≤ n) (U : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) :
    (convectionMatrix (n - 1) *ᵥ U) j =
      (1 / 2 : ℝ) * (nodalPad n U (j.1 + 2) - nodalPad n U j.1) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ i : Fin (n - 1), convectionMatrix (n - 1) j i * U i =
      (if j.1 + 1 = i.1 then (1 / 2 : ℝ) * U i else 0) -
        (if i.1 + 1 = j.1 then (1 / 2 : ℝ) * U i else 0) := by
    intro i; rw [convectionMatrix_apply]
    by_cases h1 : j.1 + 1 = i.1
    · simp [h1, show i.1 + 1 ≠ j.1 by omega]
    · by_cases h2 : i.1 + 1 = j.1 <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hs1 : (∑ i : Fin (n - 1), if j.1 + 1 = i.1 then (1 / 2 : ℝ) * U i else 0) =
      (1 / 2 : ℝ) * nodalPad n U (j.1 + 2) := by
    by_cases hj : j.1 + 1 < n - 1
    · let i₁ : Fin (n - 1) := ⟨j.1 + 1, hj⟩
      have hi₁ : j.1 + 2 = i₁.1 + 1 := rfl
      rw [hi₁, nodalPad_interior, Finset.sum_eq_single i₁]
      · simp [i₁]
      · intro i _ hij; simp [show j.1 + 1 ≠ i.1 from fun h ↦ hij (Fin.ext h.symm)]
      · intro hi; exact absurd (Finset.mem_univ i₁) hi
    · rw [show j.1 + 2 = n by omega, nodalPad_self_index hn, mul_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show j.1 + 1 ≠ i.1 by omega]
  have hs2 : (∑ i : Fin (n - 1), if i.1 + 1 = j.1 then (1 / 2 : ℝ) * U i else 0) =
      (1 / 2 : ℝ) * nodalPad n U j.1 := by
    by_cases hj : 1 ≤ j.1
    · let i₀ : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
      have hi₀ : i₀.1 + 1 = j.1 := by dsimp [i₀]; omega
      rw [← hi₀, nodalPad_interior, Finset.sum_eq_single i₀]
      · simp
      · intro i _ hij; simp [show i.1 ≠ i₀.1 from fun h ↦ hij (Fin.ext h)]
      · intro hi; exact absurd (Finset.mem_univ i₀) hi
    · rw [show j.1 = 0 by omega, nodalPad_zero_index, mul_zero]; simp
  rw [hs1, hs2]; ring

private lemma sum_two_adjacent_cells {n : ℕ} (j : Fin (n - 1)) (g : Fin n → ℝ)
    (hg : ∀ x : Fin n, x.1 ≠ j.1 → x.1 ≠ j.1 + 1 → g x = 0) :
    (∑ x : Fin n, g x) = g ⟨j.1, by omega⟩ + g ⟨j.1 + 1, by omega⟩ := by
  let k₀ : Fin n := ⟨j.1, by omega⟩
  let k₁ : Fin n := ⟨j.1 + 1, by omega⟩
  have hk01 : k₀ ≠ k₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [k₀, k₁] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hk01.symm, Finset.mem_univ k₁⟩)]
  have hrest : ∑ x ∈ (Finset.univ.erase k₀).erase k₁, g x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases Finset.mem_erase.1 hx with ⟨hx1, hx0⟩
    rcases Finset.mem_erase.1 hx0 with ⟨hx0', _⟩
    exact hg x (fun h ↦ hx0' (Fin.ext h)) (fun h ↦ hx1 (Fin.ext h))
  rw [hrest, add_zero]

/-- Stiffness action `a₀(u_h, φ_j) = (1 / h) (S c)_j` (`L645–655`). -/
theorem dirichletInner_p1Expand_hatH10 (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) :
    dirichletInner (p1Expand n hn c) (hatH10 n hn j) =
      (1 / meshStep n) * (Matrix.poissonTridiag (n - 1) *ᵥ c) j := by
  rw [dirichletInner_symm, dirichletInner_p1Expand_right, mulVec_poissonTridiag_eq_nodalPad n hn,
    sum_two_adjacent_cells j _ fun x hne1 hne2 ↦ by
      rw [contRep_hatH10_meshNode, contRep_hatH10_meshNode]
      simp [hne1.symm, hne2.symm]]
  simp only [contRep_hatH10_meshNode, p1CellSlope_def, meshStep_def, one_div_one_div]
  have hne_a : j.1 + 1 ≠ j.1 := by omega
  have hne_b : j.1 + 1 ≠ j.1 + 1 + 1 := by omega
  have hj2 : j.1 + 1 + 1 = j.1 + 2 := by omega
  simp only [↓reduceIte, hne_a, hne_b, hj2]; ring

/-- Stiffness Gram matrix entry `a₀(φ_i, φ_j) = (1 / h) S_{i,j}` (`L655`). -/
theorem dirichletInner_hatH10 (n : ℕ) (hn : 1 ≤ n) (i j : Fin (n - 1)) :
    dirichletInner (hatH10 n hn i) (hatH10 n hn j) =
      (1 / meshStep n) * Matrix.poissonTridiag (n - 1) i j := by
  rw [hatH10_eq_p1Expand_single n hn i, dirichletInner_p1Expand_hatH10,
    Matrix.mulVec_single_one, Matrix.col_apply, (Matrix.isSymm_poissonTridiag (n - 1)).apply]

private lemma intervalIntegral_hatFun_cell {n : ℕ} (hn : 1 ≤ n) (j : Fin (n - 1)) (k : Fin n) :
    ∫ x in meshNode n k.1..meshNode n (k.1 + 1), hatFun n (j.1 + 1) x =
      if k.1 = j.1 ∨ k.1 = j.1 + 1 then meshStep n / 2 else 0 := by
  set a := meshNode n k.1
  set b := meshNode n (k.1 + 1)
  have hab : a < b := meshNode_strictMono hn (Nat.lt_succ_self k.1)
  have hba : b - a = meshStep n := meshNode_succ_sub n k.1
  have hh_pos : 0 < meshStep n := meshStep_pos hn
  have hh_ne : meshStep n ≠ 0 := hh_pos.ne'
  by_cases hkj : k.1 = j.1
  · simp only [show k.1 = j.1 ∨ k.1 = j.1 + 1 from Or.inl hkj, ↓reduceIte]
    have hcongr : ∫ x in a..b, hatFun n (j.1 + 1) x = ∫ x in a..b, (x - a) / meshStep n := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le hab.le] at hx
      rw [hatFun_apply, Real.hatBasisFun_def, ← meshStep_eq_uniformMeshStep,
        ← meshNode_eq_uniformMeshNode, ← hkj, abs_of_nonpos (sub_nonpos.2 hx.2)]
      have hlin : 1 - -(x - b) / meshStep n = (x - a) / meshStep n := by
        rw [eq_div_iff hh_ne]; linarith [div_mul_cancel₀ (-(x - b)) hh_ne, hba]
      rw [hlin, max_eq_right (div_nonneg (sub_nonneg.2 hx.1) hh_pos.le)]
    rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ (t - a) * (t - a) / (2 * meshStep n))
      (fun x _ ↦ by
        have hd : HasDerivAt (fun t ↦ t - a) 1 x := (hasDerivAt_id' x).sub_const a
        have hq : HasDerivAt (fun t ↦ (t - a) * (t - a)) (1 * (x - a) + (x - a) * 1) x :=
          hd.mul hd
        convert hq.div_const (2 * meshStep n) using 1
        field_simp [hh_ne]; ring)
      ((by fun_prop : Continuous fun x ↦ (x - a) / meshStep n).intervalIntegrable a b)]
    rw [sub_self, zero_mul, zero_div, sub_zero, hba]; field_simp [hh_ne]
  · by_cases hkj1 : k.1 = j.1 + 1
    · simp only [show k.1 = j.1 ∨ k.1 = j.1 + 1 from Or.inr hkj1, ↓reduceIte]
      have hcongr : ∫ x in a..b, hatFun n (j.1 + 1) x = ∫ x in a..b, (b - x) / meshStep n := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hab.le] at hx
        rw [hatFun_apply, Real.hatBasisFun_def, ← meshStep_eq_uniformMeshStep,
          ← meshNode_eq_uniformMeshNode, ← hkj1, abs_of_nonneg (sub_nonneg.2 hx.1)]
        have hlin : 1 - (x - a) / meshStep n = (b - x) / meshStep n := by
          rw [eq_div_iff hh_ne]; linarith [div_mul_cancel₀ (x - a) hh_ne, hba]
        rw [hlin, max_eq_right (div_nonneg (sub_nonneg.2 hx.2) hh_pos.le)]
      rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ -((b - t) * (b - t)) / (2 * meshStep n))
        (fun x _ ↦ by
          have hd : HasDerivAt (fun t ↦ b - t) (-1) x := (hasDerivAt_id' x).const_sub b
          have hq : HasDerivAt (fun t ↦ -((b - t) * (b - t)))
              (-((-1) * (b - x) + (b - x) * (-1))) x := (hd.mul hd).neg
          convert hq.div_const (2 * meshStep n) using 1
          field_simp [hh_ne]; ring)
        ((by fun_prop : Continuous fun x ↦ (b - x) / meshStep n).intervalIntegrable a b)]
      rw [sub_self, zero_mul, neg_zero, zero_div, zero_sub, neg_div, neg_neg, hba]
      field_simp [hh_ne]
    · simp only [show ¬ (k.1 = j.1 ∨ k.1 = j.1 + 1) by omega, ↓reduceIte]
      have hcongr : ∫ x in a..b, hatFun n (j.1 + 1) x = ∫ _ in a..b, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le hab.le] at hx; rw [hatFun_apply]
        rcases lt_or_gt_of_ne hkj with hlt | hgt
        · have hle : b ≤ Real.uniformMeshNode 0 1 n (j.1 + 1 - 1) := by
            rw [← meshNode_eq_uniformMeshNode]; exact meshNode_mono n (by omega)
          exact Real.hatBasisFun_eq_zero_of_le_pred zero_lt_one hn (by omega) (hx.2.trans hle)
        · have hle : Real.uniformMeshNode 0 1 n (j.1 + 1 + 1) ≤ a := by
            rw [← meshNode_eq_uniformMeshNode]; exact meshNode_mono n (by omega)
          exact Real.hatBasisFun_eq_zero_of_succ_le zero_lt_one hn (j.1 + 1) (hle.trans hx.1)
      rw [hcongr, intervalIntegral.integral_zero]

/-- Convection action `(u_h', φ_j) = (C c)_j` (`L645–656`). -/
theorem convectionInner_p1Expand_hatH10 (n : ℕ) (hn : 1 ≤ n) (c : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) :
    convectionInner (p1Expand n hn c) (hatH10 n hn j) =
      (convectionMatrix (n - 1) *ᵥ c) j := by
  have hint : IntervalIntegrable
      (fun x ↦ TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x *
        TauCeti.W1p.value (hatH10 n hn j : H1Unit) x) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    have h1 := MeasureTheory.L2.integrable_inner (𝕜 := ℝ)
      (TauCeti.W1p.gradient (p1Expand n hn c : H1Unit))
      (TauCeti.W1p.value (hatH10 n hn j : H1Unit))
    have h2 : Integrable (fun x ↦ TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x *
        TauCeti.W1p.value (hatH10 n hn j : H1Unit) x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
      simpa [RCLike.inner_apply, mul_comm] using h1
    exact h2
  rw [convectionInner_eq_integral, intervalIntegral_zero_one_eq_sum_cells hint n hn,
    mulVec_convectionMatrix_apply n hn]
  have hcell : ∀ k : Fin n,
      ∫ x in meshNode n k.1..meshNode n (k.1 + 1),
        TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x *
          TauCeti.W1p.value (hatH10 n hn j : H1Unit) x =
        p1CellSlope n c k * (if k.1 = j.1 ∨ k.1 = j.1 + 1 then meshStep n / 2 else 0) := by
    intro k
    have hab : meshNode n k.1 ≤ meshNode n (k.1 + 1) := meshNode_mono n (Nat.le_succ k.1)
    have hsub : Ioo (meshNode n k.1) (meshNode n (k.1 + 1)) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦
      ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (by omega)).1 hx.1,
        lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (by omega)).2⟩
    have hae : (fun x ↦ TauCeti.W1p.gradient (p1Expand n hn c : H1Unit) x *
          TauCeti.W1p.value (hatH10 n hn j : H1Unit) x)
        =ᵐ[volume.restrict (Ioo (meshNode n k.1) (meshNode n (k.1 + 1)))]
        fun x ↦ p1CellSlope n c k * hatFun n (j.1 + 1) x := by
      have hg := ae_imp_of_ae_restrict (gradient_p1Expand_ae n hn c)
      have hv := ae_imp_of_ae_restrict (value_hatH10_ae n hn j)
      change ∀ᵐ x ∂volume.restrict (Ioo (meshNode n k.1) (meshNode n (k.1 + 1))), _
      rw [ae_restrict_iff' measurableSet_Ioo]
      filter_upwards [hg, hv] with x hxg hxv hxk
      rw [hxg (hsub hxk) k hxk, hxv (hsub hxk)]
    rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const_mul,
      intervalIntegral_hatFun_cell hn j k]
  simp_rw [hcell]
  rw [sum_two_adjacent_cells j _ fun x h1 h2 ↦ by simp [h1, h2]]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hj2 : j.1 + 1 + 1 = j.1 + 2 := by omega
  simp only [true_or, or_true, ↓reduceIte, p1CellSlope_def, meshStep_def, hj2]
  field_simp [hn0]; ring

/-- Convection Gram matrix entry `(φ_i', φ_j) = C_{j,i}` (`L656`). -/
theorem convectionInner_hatH10 (n : ℕ) (hn : 1 ≤ n) (i j : Fin (n - 1)) :
    convectionInner (hatH10 n hn i) (hatH10 n hn j) = convectionMatrix (n - 1) j i := by
  rw [hatH10_eq_p1Expand_single n hn i, convectionInner_p1Expand_hatH10,
    Matrix.mulVec_single_one, Matrix.col_apply]

/-- Row-`j` evaluation `b(φ_j, u_h) = (((ε / h) S + C) U)_j` (`L644–647`). -/
theorem cdBilin_hatH10_p1Expand (ε : ℝ) (n : ℕ) (hn : 1 ≤ n) (U : Fin (n - 1) → ℝ)
    (j : Fin (n - 1)) :
    cdBilin ε (hatH10 n hn j) (p1Expand n hn U) =
      (((ε / meshStep n) • Matrix.poissonTridiag (n - 1) + convectionMatrix (n - 1)) *ᵥ U) j := by
  rw [cdBilin_apply, dirichletInner_p1Expand_hatH10, convectionInner_p1Expand_hatH10,
    Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Equivalence between `\eqref{dVF}` and `\eqref{1d-LS}` (`L637–647`)**: `u_h = ∑ U_i φ_i ∈ M_h`
solves `b(v_h, u_h) = (f, v_h)` for all `v_h ∈ M_h` iff `((ε / h) S + C) U = F`. -/
theorem dVF_iff_linearSystem (ε : ℝ) (n : ℕ) (hn : 1 ≤ n) (f : L2Unit)
    (U : Fin (n - 1) → ℝ) :
    (∀ v_h ∈ p1TrialSpace n hn, cdBilin ε v_h (p1Expand n hn U) = rhsFunctional f v_h) ↔
      ((ε / meshStep n) • Matrix.poissonTridiag (n - 1) + convectionMatrix (n - 1)) *ᵥ U =
        loadVec n hn f := by
  constructor
  · intro h; ext j
    have hmem : hatH10 n hn j ∈ p1TrialSpace n hn := by
      rw [p1TrialSpace_def]; exact Submodule.subset_span ⟨j, rfl⟩
    rw [← cdBilin_hatH10_p1Expand ε n hn, h _ hmem, loadVec_apply]
  · intro hSys v_h hv_h
    rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hv_h with ⟨c, rfl⟩
    let L₁ : H10Unit →L[ℝ] ℝ := (cdBilin ε).flip (p1Expand n hn U)
    have hL₁ : ∀ w : H10Unit, L₁ w = cdBilin ε w (p1Expand n hn U) := fun _ ↦ rfl
    rw [← hL₁, p1Expand_def, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, hL₁, cdBilin_hatH10_p1Expand, congrFun hSys j, loadVec_apply]

/-- Skew-symmetry quadratic identity `Uᵀ C U = 0` for `convectionMatrix m`. -/
theorem dotProduct_mulVec_convectionMatrix_self (m : ℕ) (U : Fin m → ℝ) :
    dotProduct U (convectionMatrix m *ᵥ U) = 0 := by
  have h1 : dotProduct U (convectionMatrix m *ᵥ U) =
      dotProduct ((convectionMatrix m)ᵀ *ᵥ U) U := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  rw [transpose_convectionMatrix, Matrix.neg_mulVec, neg_dotProduct,
    dotProduct_comm (convectionMatrix m *ᵥ U) U] at h1
  linarith

/-- For `α > 0`, `α • poissonTridiag m + convectionMatrix m` acts bijectively on `ℝ^m`. -/
theorem mulVec_smul_poissonTridiag_add_convectionMatrix_bijective {m : ℕ} {α : ℝ}
    (hα : 0 < α) :
    Function.Bijective ((α • Matrix.poissonTridiag m + convectionMatrix m).mulVec) := by
  let A := α • Matrix.poissonTridiag m + convectionMatrix m
  change Function.Bijective (Matrix.mulVecLin A)
  have hinj : Function.Injective (Matrix.mulVecLin A) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro U hU
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hU
    have hdot : dotProduct U (A *ᵥ U) = 0 := by rw [hU, dotProduct_zero]
    have hexp : dotProduct U (A *ᵥ U) = α * dotProduct U (Matrix.poissonTridiag m *ᵥ U) := by
      dsimp [A]
      rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
        dotProduct_mulVec_convectionMatrix_self, smul_eq_mul, add_zero]
    rw [hexp] at hdot
    have hS0 : dotProduct U (Matrix.poissonTridiag m *ᵥ U) = 0 :=
      (mul_eq_zero.1 hdot).resolve_left hα.ne'
    by_contra hUne
    have hpos := (Matrix.posDef_poissonTridiag m).dotProduct_mulVec_pos hUne
    simp only [star_trivial] at hpos
    exact hpos.ne' hS0
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- **Unique solvability of `\eqref{1d-LS}` (`L645–647`)** for `ε > 0`. -/
theorem existsUnique_linearSystem {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n)
    (F : Fin (n - 1) → ℝ) :
    ∃! U : Fin (n - 1) → ℝ,
      ((ε / meshStep n) • Matrix.poissonTridiag (n - 1) + convectionMatrix (n - 1)) *ᵥ U = F :=
  (mulVec_smul_poissonTridiag_add_convectionMatrix_bijective
    (div_pos hε (meshStep_pos hn))).existsUnique F

/-- **Unique solvability of `\eqref{dVF}` (`L637–639`)** for `ε > 0`. -/
theorem existsUnique_dVF {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : 1 ≤ n) (f : L2Unit) :
    ∃! u_h : H10Unit,
      u_h ∈ p1TrialSpace n hn ∧
        ∀ v_h ∈ p1TrialSpace n hn, cdBilin ε v_h u_h = rhsFunctional f v_h := by
  obtain ⟨U, hU, hU_uniq⟩ := existsUnique_linearSystem hε n hn (loadVec n hn f)
  refine ⟨p1Expand n hn U, ⟨p1Expand_mem n hn U, (dVF_iff_linearSystem ε n hn f U).2 hU⟩, ?_⟩
  rintro u_h ⟨hu_mem, hu_eq⟩
  rcases mem_p1TrialSpace_iff_exists_p1Expand.1 hu_mem with ⟨V, rfl⟩
  rw [hU_uniq V ((dVF_iff_linearSystem ε n hn f V).1 hu_eq)]

/-! ### Simplified `ε = 0` Problem and Reduced `H¹(0, 1)` IVPs (`L659–670`, `L712–715`, `L768`) -/

private lemma integrableOn_l2Unit (f : L2Unit) : IntegrableOn (f : ℝ → ℝ) (Ioo 0 1) :=
  (Lp.memLp f).integrable (by norm_num : (1 : ENNReal) ≤ 2)

private lemma intervalIntegrable_l2Unit (f : L2Unit) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (f : ℝ → ℝ) volume a b := by
  have hint : IntervalIntegrable (f : ℝ → ℝ) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrableOn_l2Unit f)
  exact hint.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le zero_le_one])
    (by rwa [uIcc_of_le zero_le_one]))

/-- Solution `w(x) = ∫₀ˣ f(s) ds ∈ H¹(0, 1)` of the left-anchored reduced IVP `\eqref{VF1d-reduced}`
(`w' = f` on `(0, 1)`, `w(0) = 0`, `L666–669`). -/
def reducedLeftSol (f : L2Unit) : H1Unit := by
  let F : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, (f : ℝ → ℝ) s
  have hF_cont : ContinuousOn F (Icc 0 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (integrableOn_l2Unit f) (left_mem_Icc.2 zero_le_one)
  have hF_mem : MemLp F 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MeasureTheory.memLp_unitInterval_of_continuousOn hF_cont
  have hw_line : TauCeti.HasWeakLineDerivOn volume unitIntervalOpen F (f : ℝ → ℝ) 1 :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left (integrableOn_l2Unit f)
  have hw_fderiv : TauCeti.HasWeakFDerivOn volume unitIntervalOpen F
      (fun x ↦ innerSL ℝ (f x)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hsmul := hw_line.smul_direction v
    rw [show v • (1 : ℝ) = v from (smul_eq_mul v 1).trans (mul_one v)] at hsmul
    exact hsmul.congr_ae_deriv (Filter.Eventually.of_forall fun x ↦ by simp [smul_eq_mul])
  exact TauCeti.W1p.mk (hF_mem.toLp F) f (hw_fderiv.congr_ae hF_mem.coeFn_toLp.symm)

/-- Weak derivative identity `w' = f` in `L²(0, 1)` for `reducedLeftSol f` (`L667`). -/
@[simp]
theorem gradient_reducedLeftSol (f : L2Unit) :
    TauCeti.W1p.gradient (reducedLeftSol f) = f := by
  unfold reducedLeftSol
  exact TauCeti.W1p.gradient_mk _ _ _

/-- Almost-everywhere evaluation `reducedLeftSol f x = ∫₀ˣ f` on `(0, 1)`. -/
theorem value_reducedLeftSol_ae (f : L2Unit) :
    (TauCeti.W1p.value (reducedLeftSol f) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∫ s in (0 : ℝ)..x, (f : ℝ → ℝ) s := by
  unfold reducedLeftSol
  rw [TauCeti.W1p.value_mk]
  exact (MeasureTheory.memLp_unitInterval_of_continuousOn
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (integrableOn_l2Unit f) (left_mem_Icc.2 zero_le_one))).coeFn_toLp

/-- Pointwise integral formula `w(x) = ∫₀ˣ f(s) ds` for the continuous representative of
`reducedLeftSol f` on `[0, 1]` (`L669`). -/
theorem intervalRepresentativeL_reducedLeftSol (f : L2Unit) (x : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedLeftSol f) x =
      ∫ s in (0 : ℝ)..x.1, (f : ℝ → ℝ) s :=
  TauCeti.W1p.intervalRepresentativeL_apply_eq_of_continuousOn zero_lt_one (reducedLeftSol f)
    (TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      (integrableOn_l2Unit f) (left_mem_Icc.2 zero_le_one))
    (value_reducedLeftSol_ae f) x.2

/-- Left boundary value `w(0) = 0` for `reducedLeftSol f`. -/
theorem intervalRepresentativeL_reducedLeftSol_zero (f : L2Unit) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedLeftSol f) 0 = 0 := by
  rw [intervalRepresentativeL_reducedLeftSol]; simp

/-- Right boundary value `w(1) = ∫₀¹ f(s) ds` for `reducedLeftSol f`. -/
theorem intervalRepresentativeL_reducedLeftSol_one (f : L2Unit) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedLeftSol f) 1 =
      ∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s := by
  rw [intervalRepresentativeL_reducedLeftSol]; simp

/-- **Existence and uniqueness for the reduced IVP `\eqref{VF1d-reduced}` (`L666–669`)**: there is a
unique `w ∈ H¹(0, 1)` with `w' = f` and `w(0) = 0`, namely `reducedLeftSol f`. -/
theorem existsUnique_reducedLeft (f : L2Unit) :
    ∃! w : H1Unit,
      TauCeti.W1p.gradient w = f ∧
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w 0 = 0 := by
  refine ⟨reducedLeftSol f, ⟨gradient_reducedLeftSol f,
    intervalRepresentativeL_reducedLeftSol_zero f⟩, ?_⟩
  rintro w ⟨hwg, hw0⟩
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  ext t
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one w 0 t
  rw [hw0, sub_zero, hwg, Icc.coe_zero] at hftc
  rw [← hftc, intervalRepresentativeL_reducedLeftSol]

/-- Solution `θ(x) = w(x) - ∫₀¹ f = -∫ₓ¹ f ∈ H¹(0, 1)` of the right-anchored reduced IVP
`\eqref{VF1d-reduced2}` (`θ' = f` on `(0, 1)`, `θ(1) = 0`, `L712–715`, `L768`). -/
def reducedRightSol (f : L2Unit) : H1Unit :=
  reducedLeftSol f - TauCeti.W1p.const (∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s)

theorem reducedRightSol_def (f : L2Unit) :
    reducedRightSol f =
      reducedLeftSol f - TauCeti.W1p.const (∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s) := by
  rfl

/-- Weak derivative identity `θ' = f` in `L²(0, 1)` for `reducedRightSol f` (`L714`). -/
@[simp]
theorem gradient_reducedRightSol (f : L2Unit) :
    TauCeti.W1p.gradient (reducedRightSol f) = f := by
  rw [reducedRightSol_def, TauCeti.W1p.gradient_sub, gradient_reducedLeftSol,
    TauCeti.W1p.gradient_const, sub_zero]

/-- Shift identity `θ(x) = w(x) - ∫₀¹ f(s) ds` (`L712`, `L768`). -/
theorem intervalRepresentativeL_reducedRightSol_eq_sub (f : L2Unit) (x : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedRightSol f) x =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedLeftSol f) x -
        ∫ s in (0 : ℝ)..1, (f : ℝ → ℝ) s := by
  rw [reducedRightSol_def, map_sub, ContinuousMap.sub_apply,
    TauCeti.W1p.intervalRepresentativeL_const, ContinuousMap.const_apply]

/-- Integral formula `θ(x) = -∫ₓ¹ f(s) ds` on `[0, 1]` (`L768`). -/
theorem intervalRepresentativeL_reducedRightSol (f : L2Unit) (x : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedRightSol f) x =
      -∫ s in x.1..1, (f : ℝ → ℝ) s := by
  rw [intervalRepresentativeL_reducedRightSol_eq_sub, intervalRepresentativeL_reducedLeftSol]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_l2Unit f (left_mem_Icc.2 zero_le_one) x.2)
    (intervalIntegrable_l2Unit f x.2 (right_mem_Icc.2 zero_le_one))
  linarith

/-- Right boundary value `θ(1) = 0` for `reducedRightSol f`. -/
theorem intervalRepresentativeL_reducedRightSol_one (f : L2Unit) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedRightSol f) 1 = 0 := by
  rw [intervalRepresentativeL_reducedRightSol]; simp

/-- **Existence and uniqueness for the reduced IVP `\eqref{VF1d-reduced2}` (`L713–715`, `L768`)**:
there is a unique `θ ∈ H¹(0, 1)` with `θ' = f` and `θ(1) = 0`, namely `reducedRightSol f`. -/
theorem existsUnique_reducedRight (f : L2Unit) :
    ∃! θ : H1Unit,
      TauCeti.W1p.gradient θ = f ∧
        TauCeti.W1p.intervalRepresentativeL zero_lt_one θ 1 = 0 := by
  refine ⟨reducedRightSol f, ⟨gradient_reducedRightSol f,
    intervalRepresentativeL_reducedRightSol_one f⟩, ?_⟩
  rintro θ ⟨hθg, hθ1⟩
  apply TauCeti.W1p.intervalRepresentativeL_injective zero_lt_one
  ext t
  have hftc := TauCeti.W1p.integral_gradient_eq_intervalRepresentativeL_sub zero_lt_one θ t 1
  rw [hθ1, zero_sub, hθg, Icc.coe_one] at hftc
  rw [intervalRepresentativeL_reducedRightSol]; linarith

private lemma eq_zero_of_gradient_eq_zero {w : H10Unit}
    (hw : TauCeti.W1p.gradient (w : H1Unit) = 0) : w = 0 := by
  apply Subtype.ext
  have hw0 : TauCeti.W1p.intervalRepresentativeL zero_lt_one (w : H1Unit) 0 = 0 := by
    simpa [contRep_def] using contRep_zero w
  have h00 : TauCeti.W1p.intervalRepresentativeL zero_lt_one ((0 : H10Unit) : H1Unit) 0 = 0 := by
    simp
  have hg0 : TauCeti.W1p.gradient ((0 : H10Unit) : H1Unit) = 0 := by
    rw [Submodule.coe_zero, ← TauCeti.W1p.gradientL_apply, map_zero]
  exact (existsUnique_reducedLeft 0).unique ⟨hw, hw0⟩ ⟨hg0, h00⟩

/-- Variational equivalence for `\eqref{VF1d-simplified-w}`: `(w', v) = (f, v)` for all
`v ∈ H¹₀(0, 1)` iff `w' = f` in `L²(0, 1)`. -/
theorem simplifiedVF1d_iff_gradient_eq (f : L2Unit) (w : H10Unit) :
    (∀ v : H10Unit, convectionInner w v = rhsFunctional f v) ↔
      TauCeti.W1p.gradient (w : H1Unit) = f := by
  have hid : ∀ v : H10Unit,
      convectionInner w v = rhsFunctional (TauCeti.W1p.gradient (w : H1Unit)) v := fun v ↦ by
    rw [convectionInner_eq_integral, rhsFunctional_apply]
  constructor
  · intro h
    have h0 : ∀ v : H10Unit, rhsFunctional (TauCeti.W1p.gradient (w : H1Unit) - f) v = 0 :=
      fun v ↦ by rw [rhsFunctional_sub_left, ← hid v, h v, sub_self]
    exact sub_eq_zero.1 ((rhsFunctional_eq_zero_iff _).1 h0)
  · rintro rfl v; exact hid v

/-- **Solvability of the simplified problem `\eqref{VF1d-simplified-w}` (`L660–665`)**: there exists
`w ∈ H¹₀(0, 1)` solving `(w', v) = (f, v)` for all `v ∈ H¹₀(0, 1)` iff `∫₀¹ f(x) dx = 0`. -/
theorem simplifiedVF1d_exists_iff (f : L2Unit) :
    (∃ w : H10Unit, ∀ v : H10Unit, convectionInner w v = rhsFunctional f v) ↔
      ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x = 0 := by
  constructor
  · rintro ⟨w, hw⟩
    rw [← (simplifiedVF1d_iff_gradient_eq f w).1 hw]
    exact integral_gradient_eq_zero w
  · intro hf0
    have hmem : reducedLeftSol f ∈ TauCeti.w1p0Submodule volume unitIntervalOpen 2 := by
      rw [TauCeti.W1p.mem_w1p0Submodule_iff_intervalTraceL_eq_zero
        (by norm_num : (2 : ENNReal) ≠ ⊤) zero_lt_one, TauCeti.W1p.intervalTraceL_apply]
      ext
      · exact intervalRepresentativeL_reducedLeftSol_zero f
      · exact (intervalRepresentativeL_reducedLeftSol_one f).trans hf0
    exact ⟨⟨reducedLeftSol f, hmem⟩,
      (simplifiedVF1d_iff_gradient_eq f _).2 (gradient_reducedLeftSol f)⟩

/-- **Unique solvability characterization for `\eqref{VF1d-simplified-w}` (`L660–665`)**: the
simplified problem has a unique solution in `H¹₀(0, 1)` iff `∫₀¹ f(x) dx = 0`. -/
theorem simplifiedVF1d_existsUnique_iff (f : L2Unit) :
    (∃! w : H10Unit, ∀ v : H10Unit, convectionInner w v = rhsFunctional f v) ↔
      ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x = 0 := by
  constructor
  · rintro ⟨w, hw, _⟩; exact (simplifiedVF1d_exists_iff f).1 ⟨w, hw⟩
  · intro hf0
    obtain ⟨w, hw⟩ := (simplifiedVF1d_exists_iff f).2 hf0
    refine ⟨w, hw, fun w' hw' ↦ Subtype.ext ?_⟩
    have hw0 : TauCeti.W1p.intervalRepresentativeL zero_lt_one (w : H1Unit) 0 = 0 := by
      simpa [contRep_def] using contRep_zero w
    have hw'0 : TauCeti.W1p.intervalRepresentativeL zero_lt_one (w' : H1Unit) 0 = 0 := by
      simpa [contRep_def] using contRep_zero w'
    exact (existsUnique_reducedLeft f).unique
      ⟨(simplifiedVF1d_iff_gradient_eq f w').1 hw', hw'0⟩
      ⟨(simplifiedVF1d_iff_gradient_eq f w).1 hw, hw0⟩

/-! ### Simplified Discrete System `C U = F`, Decoupling, `f = 1`, and Parity (`L679–770`) -/

/-- Equivalence between the simplified discrete variational problem and `\eqref{lin-reduced}`
(`C U = F`, `L679–682`). -/
theorem simplifiedDiscreteVF_iff_convectionMatrix (n : ℕ) (hn : 1 ≤ n) (f : L2Unit)
    (U : Fin (n - 1) → ℝ) :
    (∀ v_h ∈ p1TrialSpace n hn, convectionInner (p1Expand n hn U) v_h = rhsFunctional f v_h) ↔
      convectionMatrix (n - 1) *ᵥ U = loadVec n hn f := by
  simpa using dVF_iff_linearSystem 0 n hn f U

/-- Row-wise node-difference characterization of `C U = F` (`\label{sys-even}`, `\label{sys-odd}`,
`L684–695`): `(C U = F)` iff `u_{j+2} - u_j = 2 F_j` for all `0 ≤ j < n - 1` (`u_0 = u_n = 0`). -/
theorem mulVec_convectionMatrix_eq_iff_nodalPad_sub (n : ℕ) (hn : 1 ≤ n)
    (U F : Fin (n - 1) → ℝ) :
    convectionMatrix (n - 1) *ᵥ U = F ↔
      ∀ j : Fin (n - 1), nodalPad n U (j.1 + 2) - nodalPad n U j.1 = 2 * F j := by
  rw [funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [mulVec_convectionMatrix_apply n hn U j]
  constructor <;> intro h <;> linarith

/-- Explicit decoupling of `C U = F` for `n = 2m + 1` into the even-node system `\eqref{sys-even}`
(`L684–688`) and odd-node system `\eqref{sys-odd}` (`L690–694`). -/
theorem mulVec_convectionMatrix_odd_iff_decoupled (m : ℕ) (U F : Fin (2 * m) → ℝ) :
    convectionMatrix (2 * m) *ᵥ U = F ↔
      (∀ r : Fin m,
        nodalPad (2 * m + 1) U (2 * r.1 + 2) - nodalPad (2 * m + 1) U (2 * r.1) =
          2 * F ⟨2 * r.1, by omega⟩) ∧
      (∀ r : Fin m,
        nodalPad (2 * m + 1) U (2 * r.1 + 3) - nodalPad (2 * m + 1) U (2 * r.1 + 1) =
          2 * F ⟨2 * r.1 + 1, by omega⟩) := by
  have hn : 1 ≤ 2 * m + 1 := by omega
  have hsub : convectionMatrix (2 * m) *ᵥ U = F ↔
      ∀ j : Fin (2 * m), nodalPad (2 * m + 1) U (j.1 + 2) - nodalPad (2 * m + 1) U j.1 =
        2 * F j := mulVec_convectionMatrix_eq_iff_nodalPad_sub (2 * m + 1) hn U F
  rw [hsub]
  constructor
  · intro h; exact ⟨fun r ↦ h ⟨2 * r.1, by omega⟩, fun r ↦ h ⟨2 * r.1 + 1, by omega⟩⟩
  · rintro ⟨heven, hodd⟩ j
    by_cases hp : j.1 % 2 = 0
    · let r : Fin m := ⟨j.1 / 2, by omega⟩
      have hj : j = ⟨2 * r.1, by omega⟩ := by ext; dsimp [r]; omega
      rw [show j.1 + 2 = 2 * r.1 + 2 by dsimp [r]; omega,
        show j.1 = 2 * r.1 by dsimp [r]; omega, hj]
      exact heven r
    · let r : Fin m := ⟨j.1 / 2, by omega⟩
      have hj : j = ⟨2 * r.1 + 1, by omega⟩ := by ext; dsimp [r]; omega
      rw [show j.1 + 2 = 2 * r.1 + 3 by dsimp [r]; omega,
        show j.1 = 2 * r.1 + 1 by dsimp [r]; omega, hj]
      exact hodd r

private lemma sum_fin_eq_of_eq {n₁ n₂ : ℕ} (h : n₁ = n₂) {g₁ : Fin n₁ → ℝ} {g₂ : Fin n₂ → ℝ}
    (hg : ∀ (x : ℕ) (hx₁ : x < n₁) (hx₂ : x < n₂), g₁ ⟨x, hx₁⟩ = g₂ ⟨x, hx₂⟩) :
    (∑ j : Fin n₁, g₁ j) = ∑ j : Fin n₂, g₂ j := by
  subst h
  exact Finset.sum_congr rfl fun j _ ↦ hg j.1 j.2 j.2

/-- Explicit forward/backward closed-form solution vector (`\label{sys-sol-odd}`, `L697–700`) of
`convectionMatrix (2 * m) *ᵥ U = F` for odd mesh count `n = 2m + 1`. -/
def oddMeshReducedSol (m : ℕ) (F : Fin (2 * m) → ℝ) : Fin (2 * m) → ℝ :=
  fun i ↦
    if i.1 % 2 = 1 then
      2 * ∑ j : Fin ((i.1 + 1) / 2), F ⟨2 * j.1, by omega⟩
    else
      -2 * ∑ j : Fin (m - i.1 / 2), F ⟨2 * m - 2 * j.1 - 1, by omega⟩

theorem oddMeshReducedSol_def (m : ℕ) (F : Fin (2 * m) → ℝ) :
    oddMeshReducedSol m F = fun i ↦
      if i.1 % 2 = 1 then
        2 * ∑ j : Fin ((i.1 + 1) / 2), F ⟨2 * j.1, by omega⟩
      else
        -2 * ∑ j : Fin (m - i.1 / 2), F ⟨2 * m - 2 * j.1 - 1, by omega⟩ := by
  rfl

@[simp]
theorem oddMeshReducedSol_apply (m : ℕ) (F : Fin (2 * m) → ℝ) (i : Fin (2 * m)) :
    oddMeshReducedSol m F i =
      if i.1 % 2 = 1 then
        2 * ∑ j : Fin ((i.1 + 1) / 2), F ⟨2 * j.1, by omega⟩
      else
        -2 * ∑ j : Fin (m - i.1 / 2), F ⟨2 * m - 2 * j.1 - 1, by omega⟩ := by
  rfl

/-- **Forward even-node formula `\eqref{sys-sol-odd}` (`L698`)**: for `n = 2m + 1`, any solution
`U` of `C U = F` satisfies `u_{2k} = 2 ∑_{j=0}^{k-1} F_{2j}` for all `0 ≤ k ≤ m`. -/
theorem nodalPad_even_of_convectionMatrix_odd {m : ℕ} {U F : Fin (2 * m) → ℝ}
    (hU : convectionMatrix (2 * m) *ᵥ U = F) {k : ℕ} (hk : k ≤ m) :
    nodalPad (2 * m + 1) U (2 * k) = 2 * ∑ j : Fin k, F ⟨2 * j.1, by omega⟩ := by
  have heven := ((mulVec_convectionMatrix_odd_iff_decoupled m U F).1 hU).1
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := heven ⟨k, by omega⟩
    rw [show 2 * (k + 1) = 2 * k + 2 by omega, eq_add_of_sub_eq hstep, ih (by omega),
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- **Backward odd-node formula `\eqref{sys-sol-odd}` (`L699`)**: for `n = 2m + 1`, any solution
`U` of `C U = F` satisfies `u_{2m - 2k + 1} = -2 ∑_{j=0}^{k-1} F_{2m - 2j - 1}` for all
`0 ≤ k ≤ m`. -/
theorem nodalPad_odd_of_convectionMatrix_odd {m : ℕ} {U F : Fin (2 * m) → ℝ}
    (hU : convectionMatrix (2 * m) *ᵥ U = F) {k : ℕ} (hk : k ≤ m) :
    nodalPad (2 * m + 1) U (2 * m - 2 * k + 1) =
      -2 * ∑ j : Fin k, F ⟨2 * m - 2 * j.1 - 1, by omega⟩ := by
  have hodd := ((mulVec_convectionMatrix_odd_iff_decoupled m U F).1 hU).2
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := hodd ⟨m - k - 1, by omega⟩
    have hfidx : (⟨2 * (m - k - 1) + 1, by omega⟩ : Fin (2 * m)) =
        ⟨2 * m - 2 * k - 1, by omega⟩ := by ext; dsimp; omega
    dsimp only at hstep
    rw [hfidx, show 2 * (m - k - 1) + 3 = 2 * m - 2 * k + 1 by omega,
      show 2 * (m - k - 1) + 1 = 2 * m - 2 * (k + 1) + 1 by omega] at hstep
    have hsub : nodalPad (2 * m + 1) U (2 * m - 2 * (k + 1) + 1) =
        nodalPad (2 * m + 1) U (2 * m - 2 * k + 1) - 2 * F ⟨2 * m - 2 * k - 1, by omega⟩ := by
      linarith
    rw [hsub, ih (by omega), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- `oddMeshReducedSol m F` solves `convectionMatrix (2 * m) *ᵥ U = F`. -/
theorem mulVec_convectionMatrix_oddMeshReducedSol (m : ℕ) (F : Fin (2 * m) → ℝ) :
    convectionMatrix (2 * m) *ᵥ oddMeshReducedSol m F = F := by
  have heven_pad : ∀ (k : ℕ) (hk : k ≤ m),
      nodalPad (2 * m + 1) (oddMeshReducedSol m F) (2 * k) =
        2 * ∑ j : Fin k, F ⟨2 * j.1, by omega⟩ := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · let i : Fin (2 * m) := ⟨2 * k - 1, by omega⟩
      have hi1 : 2 * k = i.1 + 1 := by dsimp [i]; omega
      have hmod : i.1 % 2 = 1 := by dsimp [i]; omega
      have hdiv : (i.1 + 1) / 2 = k := by dsimp [i]; omega
      rw [hi1, nodalPad_interior, oddMeshReducedSol_apply,
        ite_eq_left_iff.2 fun h ↦ absurd hmod h]
      exact congrArg (2 * ·) (sum_fin_eq_of_eq hdiv fun _ _ _ ↦ rfl)
  have hodd_pad : ∀ (k : ℕ) (hk : k ≤ m),
      nodalPad (2 * m + 1) (oddMeshReducedSol m F) (2 * m - 2 * k + 1) =
        -2 * ∑ j : Fin k, F ⟨2 * m - 2 * j.1 - 1, by omega⟩ := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · let i : Fin (2 * m) := ⟨2 * (m - k), by omega⟩
      have hi1 : 2 * m - 2 * k + 1 = i.1 + 1 := by dsimp [i]; omega
      have hnmod : i.1 % 2 ≠ 1 := by dsimp [i]; omega
      have hdiv : m - i.1 / 2 = k := by dsimp [i]; omega
      rw [hi1, nodalPad_interior, oddMeshReducedSol_apply,
        ite_eq_right_iff.2 fun h ↦ absurd h hnmod]
      exact congrArg (-2 * ·) (sum_fin_eq_of_eq hdiv fun _ _ _ ↦ rfl)
  rw [mulVec_convectionMatrix_odd_iff_decoupled]
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · have h1 := heven_pad (r.1 + 1) (by omega)
    have h0 := heven_pad r.1 (by omega)
    rw [show 2 * (r.1 + 1) = 2 * r.1 + 2 by omega] at h1
    rw [h1, h0, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]; ring
  · let k : ℕ := m - r.1 - 1
    have h1 := hodd_pad k (by omega)
    have h2 := hodd_pad (k + 1) (by omega)
    have hfidx : (⟨2 * m - 2 * k - 1, by omega⟩ : Fin (2 * m)) = ⟨2 * r.1 + 1, by omega⟩ := by
      ext; dsimp [k]; omega
    rw [show 2 * m - 2 * k + 1 = 2 * r.1 + 3 by dsimp [k]; omega] at h1
    rw [show 2 * m - 2 * (k + 1) + 1 = 2 * r.1 + 1 by dsimp [k]; omega] at h2
    rw [h1, h2, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, hfidx]; ring

/-- **Unique solvability of `C U = F` for odd `n = 2m + 1` (`L695–700`)**. -/
theorem existsUnique_convectionMatrix_odd (m : ℕ) (F : Fin (2 * m) → ℝ) :
    ∃! U : Fin (2 * m) → ℝ, convectionMatrix (2 * m) *ᵥ U = F := by
  refine ⟨oddMeshReducedSol m F, mulVec_convectionMatrix_oddMeshReducedSol m F, fun U hU ↦ ?_⟩
  ext i
  rw [← nodalPad_interior (2 * m + 1) U i,
    ← nodalPad_interior (2 * m + 1) (oddMeshReducedSol m F) i]
  by_cases hp : i.1 % 2 = 1
  · let k : ℕ := (i.1 + 1) / 2
    rw [show i.1 + 1 = 2 * k by dsimp [k]; omega,
      nodalPad_even_of_convectionMatrix_odd hU (by dsimp [k]; omega),
      nodalPad_even_of_convectionMatrix_odd (mulVec_convectionMatrix_oddMeshReducedSol m F)
        (by dsimp [k]; omega)]
  · let k : ℕ := m - i.1 / 2
    rw [show i.1 + 1 = 2 * m - 2 * k + 1 by dsimp [k]; omega,
      nodalPad_odd_of_convectionMatrix_odd hU (by dsimp [k]; omega),
      nodalPad_odd_of_convectionMatrix_odd (mulVec_convectionMatrix_oddMeshReducedSol m F)
        (by dsimp [k]; omega)]

/-- Constant function `1` on `(0, 1)` as an element of `L²(0, 1)` (`L702`). -/
def constOneL2 : L2Unit :=
  (MeasureTheory.memLp_unitInterval_of_continuousOn continuousOn_const).toLp (fun _ ↦ (1 : ℝ))

theorem constOneL2_def :
    constOneL2 =
      (MeasureTheory.memLp_unitInterval_of_continuousOn continuousOn_const).toLp
        (fun _ ↦ (1 : ℝ)) := by
  rfl

/-- Almost-everywhere evaluation `constOneL2 = 1` on `(0, 1)`. -/
theorem constOneL2_ae :
    (constOneL2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) :=
  (MeasureTheory.memLp_unitInterval_of_continuousOn continuousOn_const).coeFn_toLp

@[simp]
theorem integral_constOneL2 : ∫ x in (0 : ℝ)..1, (constOneL2 : ℝ → ℝ) x = 1 := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae constOneL2_ae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp

/-- For `f = 1`, the left-anchored reduced solution is `w(x) = x` (`L708`). -/
theorem intervalRepresentativeL_reducedLeftSol_constOneL2 (x : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedLeftSol constOneL2) x = x.1 := by
  rw [intervalRepresentativeL_reducedLeftSol, intervalIntegral.integral_of_le x.2.1,
    integral_Ioc_eq_integral_Ioo]
  have hae : (constOneL2 : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) x.1)] fun _ ↦ (1 : ℝ) :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right x.2.2) constOneL2_ae
  rw [integral_congr_ae hae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le x.2.1]
  simp

/-- For `f = 1`, the right-anchored reduced solution is `θ(x) = x - 1` (`L708`). -/
theorem intervalRepresentativeL_reducedRightSol_constOneL2 (x : Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedRightSol constOneL2) x = x.1 - 1 := by
  rw [intervalRepresentativeL_reducedRightSol_eq_sub,
    intervalRepresentativeL_reducedLeftSol_constOneL2, integral_constOneL2]

/-- Load entry `(1, φ_j) = h` for `f = 1` on `[0, 1]` (`L702`). -/
@[simp]
theorem rhsFunctional_constOneL2_hatH10 (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    rhsFunctional constOneL2 (hatH10 n hn j) = meshStep n := by
  rw [rhsFunctional_apply]
  have hcongr : ∫ x in (0 : ℝ)..1,
      (constOneL2 : ℝ → ℝ) x * TauCeti.W1p.value (hatH10 n hn j : H1Unit) x =
      ∫ x in (0 : ℝ)..1, hatFun n (j.1 + 1) x := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [constOneL2_ae, value_hatH10_ae n hn j] with x hx1 hxh
    rw [hx1, hxh, one_mul]
  rw [hcongr, intervalIntegral_zero_one_eq_sum_cells
    ((lipschitzWith_hatFun hn (j.1 + 1)).continuous.intervalIntegrable 0 1) n hn]
  simp_rw [intervalIntegral_hatFun_cell hn j]
  rw [sum_two_adjacent_cells j _ fun x h1 h2 ↦ by simp [h1, h2]]
  simp only [true_or, or_true, ↓reduceIte]; ring

/-- Entry evaluation `loadVec n hn constOneL2 j = meshStep n` (`L702`). -/
theorem loadVec_constOneL2_apply (n : ℕ) (hn : 1 ≤ n) (j : Fin (n - 1)) :
    loadVec n hn constOneL2 j = meshStep n := by
  rw [loadVec_apply, rhsFunctional_constOneL2_hatH10]

/-- **Even-node interpolation of `x` for `f = 1` (`\label{sys-sol-odd-f1}`, `L703–708`)**: for
`n = 2m + 1`, `u_{2k} = 2 k h = x_{2k}` for all `0 ≤ k ≤ m`. -/
theorem nodalPad_even_convectionMatrix_odd_constOneL2 {m : ℕ} (hn : 1 ≤ 2 * m + 1)
    {U : Fin (2 * m) → ℝ} (hU : convectionMatrix (2 * m) *ᵥ U = loadVec (2 * m + 1) hn constOneL2)
    {k : ℕ} (hk : k ≤ m) :
    nodalPad (2 * m + 1) U (2 * k) = 2 * (k : ℝ) * meshStep (2 * m + 1) ∧
      nodalPad (2 * m + 1) U (2 * k) = meshNode (2 * m + 1) (2 * k) := by
  have heq := nodalPad_even_of_convectionMatrix_odd hU hk
  have hsum : (∑ j : Fin k, loadVec (2 * m + 1) hn constOneL2 ⟨2 * j.1, by omega⟩) =
      (k : ℝ) * meshStep (2 * m + 1) := by simp
  rw [hsum] at heq
  refine ⟨by linarith, ?_⟩
  rw [heq, meshStep_def, meshNode_def]; push_cast; ring

/-- **Odd-node interpolation of `x - 1` for `f = 1` (`\label{sys-sol-odd-f1}`, `L703–708`)**: for
`n = 2m + 1`, `u_{2m - 2k + 1} = -2 k h = x_{2m - 2k + 1} - 1` for all `0 ≤ k ≤ m`. -/
theorem nodalPad_odd_convectionMatrix_odd_constOneL2 {m : ℕ} (hn : 1 ≤ 2 * m + 1)
    {U : Fin (2 * m) → ℝ} (hU : convectionMatrix (2 * m) *ᵥ U = loadVec (2 * m + 1) hn constOneL2)
    {k : ℕ} (hk : k ≤ m) :
    nodalPad (2 * m + 1) U (2 * m - 2 * k + 1) = -(2 * (k : ℝ) * meshStep (2 * m + 1)) ∧
      nodalPad (2 * m + 1) U (2 * m - 2 * k + 1) =
        meshNode (2 * m + 1) (2 * m - 2 * k + 1) - 1 := by
  have heq := nodalPad_odd_of_convectionMatrix_odd hU hk
  have hsum : (∑ j : Fin k, loadVec (2 * m + 1) hn constOneL2 ⟨2 * m - 2 * j.1 - 1, by omega⟩) =
      (k : ℝ) * meshStep (2 * m + 1) := by simp
  rw [hsum] at heq
  refine ⟨by linarith, ?_⟩
  rw [heq, meshStep_def, meshNode_def]
  have hn0 : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hcast : ((2 * m - 2 * k + 1 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) - 2 * (k : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub (show 2 * k ≤ 2 * m by omega)]; push_cast; ring
  rw [hcast]; field_simp [hn0]; ring

/-- Non-trivial odd-node kernel vector `(1, 0, 1, 0, ..., 1)` of `convectionMatrix (2 * m - 1)`
on an even mesh `n = 2m` (`L770`). -/
def evenMeshOddKernelVec (m : ℕ) : Fin (2 * m - 1) → ℝ :=
  fun r ↦ if r.1 % 2 = 0 then 1 else 0

theorem evenMeshOddKernelVec_def (m : ℕ) :
    evenMeshOddKernelVec m = fun r ↦ if r.1 % 2 = 0 then 1 else 0 := by
  rfl

@[simp]
theorem evenMeshOddKernelVec_apply (m : ℕ) (r : Fin (2 * m - 1)) :
    evenMeshOddKernelVec m r = if r.1 % 2 = 0 then 1 else 0 := by
  rfl

/-- For `1 ≤ m`, `evenMeshOddKernelVec m` is non-zero. -/
theorem evenMeshOddKernelVec_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    evenMeshOddKernelVec m ≠ 0 := by
  intro h; have h0 := congrFun h ⟨0, by omega⟩; simp at h0

/-- `evenMeshOddKernelVec m` lies in the kernel of `convectionMatrix (2 * m - 1)` (`L770`). -/
theorem mulVec_convectionMatrix_evenMeshOddKernelVec (m : ℕ) :
    convectionMatrix (2 * m - 1) *ᵥ evenMeshOddKernelVec m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · ext ⟨r, hr⟩; omega
  · have hn : 1 ≤ 2 * m := by omega
    rw [mulVec_convectionMatrix_eq_iff_nodalPad_sub (2 * m) hn]
    intro j; simp only [Pi.zero_apply, mul_zero]
    by_cases hp : j.1 % 2 = 0
    · have hpad_even : ∀ t : ℕ, nodalPad (2 * m) (evenMeshOddKernelVec m) (2 * t) = 0 := by
        intro t; rw [nodalPad_def]; split_ifs with ht
        · rw [evenMeshOddKernelVec_apply]; simp [show (2 * t - 1) % 2 ≠ 0 by omega]
        · rfl
      rw [show j.1 + 2 = 2 * (j.1 / 2 + 1) by omega, show j.1 = 2 * (j.1 / 2) by omega,
        hpad_even, hpad_even, sub_self]
    · let r₀ : Fin (2 * m - 1) := ⟨j.1 - 1, by omega⟩
      let r₁ : Fin (2 * m - 1) := ⟨j.1 + 1, by omega⟩
      have h1 : nodalPad (2 * m) (evenMeshOddKernelVec m) j.1 = 1 := by
        rw [show j.1 = r₀.1 + 1 by dsimp [r₀]; omega, nodalPad_interior,
          evenMeshOddKernelVec_apply, ite_eq_left_iff.2 fun h ↦ absurd (by dsimp [r₀]; omega) h]
      have h2 : nodalPad (2 * m) (evenMeshOddKernelVec m) (j.1 + 2) = 1 := by
        rw [show j.1 + 2 = r₁.1 + 1 from rfl, nodalPad_interior,
          evenMeshOddKernelVec_apply, ite_eq_left_iff.2 fun h ↦ absurd (by dsimp [r₁]; omega) h]
      rw [h2, h1, sub_self]

/-- Non-uniqueness of solutions on an even mesh `n = 2m` (`L770`): adding any scalar multiple of
`evenMeshOddKernelVec m` preserves `convectionMatrix (2 * m - 1) *ᵥ U = F`. -/
theorem mulVec_convectionMatrix_even_add_smul_kernel {m : ℕ} {U F : Fin (2 * m - 1) → ℝ}
    (hU : convectionMatrix (2 * m - 1) *ᵥ U = F) (c : ℝ) :
    convectionMatrix (2 * m - 1) *ᵥ (U + c • evenMeshOddKernelVec m) = F := by
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_convectionMatrix_evenMeshOddKernelVec,
    smul_zero, add_zero, hU]

/-- **Solvability criterion on an even mesh `n = 2m` (`1 ≤ m`, `L770`)**: `C U = F` has a solution
iff `∑_{i=0}^{m-1} F_{2i} = 0`. -/
theorem exists_convectionMatrix_even_iff {m : ℕ} (hm : 1 ≤ m) (F : Fin (2 * m - 1) → ℝ) :
    (∃ U : Fin (2 * m - 1) → ℝ, convectionMatrix (2 * m - 1) *ᵥ U = F) ↔
      ∑ i : Fin m, F ⟨2 * i.1, by omega⟩ = 0 := by
  have hn : 1 ≤ 2 * m := by omega
  constructor
  · rintro ⟨U, hU⟩
    have hsub := (mulVec_convectionMatrix_eq_iff_nodalPad_sub (2 * m) hn U F).1 hU
    have htel : ∀ (k : ℕ) (hk : k ≤ m),
        nodalPad (2 * m) U (2 * k) = 2 * ∑ i : Fin k, F ⟨2 * i.1, by omega⟩ := by
      intro k hk; induction k with
      | zero => simp
      | succ k ih =>
        have hstep := hsub ⟨2 * k, by omega⟩
        rw [show 2 * (k + 1) = 2 * k + 2 by omega, eq_add_of_sub_eq hstep, ih (by omega),
          Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]; ring
    have hm_end := htel m le_rfl
    rw [nodalPad_self_index hn U] at hm_end; linarith
  · intro hsum0
    let U : Fin (2 * m - 1) → ℝ := fun r ↦
      if r.1 % 2 = 1 then 2 * ∑ s : Fin ((r.1 + 1) / 2), F ⟨2 * s.1, by omega⟩
      else 2 * ∑ s : Fin (r.1 / 2), F ⟨2 * s.1 + 1, by omega⟩
    refine ⟨U, (mulVec_convectionMatrix_eq_iff_nodalPad_sub (2 * m) hn U F).2 ?_⟩
    have heven_pad : ∀ (k : ℕ) (hk : k ≤ m),
        nodalPad (2 * m) U (2 * k) = 2 * ∑ s : Fin k, F ⟨2 * s.1, by omega⟩ := by
      intro k hk; rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simp
      · rcases lt_or_eq_of_le hk with hlt | rfl
        · let r : Fin (2 * m - 1) := ⟨2 * k - 1, by omega⟩
          have hr1 : 2 * k = r.1 + 1 := by dsimp [r]; omega
          have hmod : r.1 % 2 = 1 := by dsimp [r]; omega
          have hdiv : (r.1 + 1) / 2 = k := by dsimp [r]; omega
          rw [hr1, nodalPad_interior]; dsimp only [U]
          rw [ite_eq_left_iff.2 fun h ↦ absurd hmod h]
          exact congrArg (2 * ·) (sum_fin_eq_of_eq hdiv fun _ _ _ ↦ rfl)
        · rw [nodalPad_self_index hn U, hsum0, mul_zero]
    have hodd_pad : ∀ (k : ℕ) (hk : k < m),
        nodalPad (2 * m) U (2 * k + 1) = 2 * ∑ s : Fin k, F ⟨2 * s.1 + 1, by omega⟩ := by
      intro k hk
      let r : Fin (2 * m - 1) := ⟨2 * k, by omega⟩
      have hr1 : 2 * k + 1 = r.1 + 1 := rfl
      have hnmod : r.1 % 2 ≠ 1 := by dsimp [r]; omega
      have hdiv : r.1 / 2 = k := by dsimp [r]; omega
      rw [hr1, nodalPad_interior]; dsimp only [U]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hnmod]
      exact congrArg (2 * ·) (sum_fin_eq_of_eq hdiv fun _ _ _ ↦ rfl)
    intro j
    by_cases hp : j.1 % 2 = 0
    · let k : ℕ := j.1 / 2
      have h1 := heven_pad (k + 1) (by dsimp [k]; omega)
      have h0 := heven_pad k (by dsimp [k]; omega)
      have hfj : j = ⟨2 * k, by omega⟩ := by ext; dsimp [k]; omega
      rw [show j.1 + 2 = 2 * (k + 1) by dsimp [k]; omega,
        show j.1 = 2 * k by dsimp [k]; omega, h1, h0, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ← hfj]; ring
    · let k : ℕ := j.1 / 2
      have h1 := hodd_pad (k + 1) (by dsimp [k]; omega)
      have h0 := hodd_pad k (by dsimp [k]; omega)
      have hfj : j = ⟨2 * k + 1, by omega⟩ := by ext; dsimp [k]; omega
      rw [show j.1 + 2 = 2 * (k + 1) + 1 by dsimp [k]; omega,
        show j.1 = 2 * k + 1 by dsimp [k]; omega, h1, h0, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ← hfj]; ring

/-- **Inconsistency of `C U = F` on an even mesh `n = 2m` (`1 ≤ m`) for `f = 1` (`L770`)**. -/
theorem not_exists_convectionMatrix_even_constOneL2 {m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ 2 * m) :
    ¬ ∃ U : Fin (2 * m - 1) → ℝ,
      convectionMatrix (2 * m - 1) *ᵥ U = loadVec (2 * m) hn constOneL2 := by
  rw [exists_convectionMatrix_even_iff hm]
  have hsum : (∑ i : Fin m, loadVec (2 * m) hn constOneL2 ⟨2 * i.1, by omega⟩) =
      (m : ℝ) * meshStep (2 * m) := by simp
  rw [hsum]
  exact (mul_pos (Nat.cast_pos.2 hm) (meshStep_pos hn)).ne'

/-! ### Section 4.2: Continuous and Discrete SPLS Discretization (`L780–822`) -/

/-- Continuous SPLS saddle-point formulation `\eqref{SPLS4model2}` (`L783–790`) on
`V = Q = H¹₀(0, 1)`. -/
def IsContinuousSPLSSolution (ε : ℝ) (f : L2Unit) (w u : H10Unit) : Prop :=
  (∀ v : H10Unit, dirichletInner w v + cdBilin ε v u = rhsFunctional f v) ∧
    (∀ q : H10Unit, cdBilin ε w q = 0)

theorem IsContinuousSPLSSolution_def (ε : ℝ) (f : L2Unit) (w u : H10Unit) :
    IsContinuousSPLSSolution ε f w u =
      ((∀ v : H10Unit, dirichletInner w v + cdBilin ε v u = rhsFunctional f v) ∧
        (∀ q : H10Unit, cdBilin ε w q = 0)) := by
  rfl

/-- For `ε > 0`, `(w, u)` solves `\eqref{SPLS4model2}` iff `w = 0` and `u` solves `VF1d`
(`L783–790`). -/
theorem isContinuousSPLSSolution_iff_of_pos {ε : ℝ} (hε : 0 < ε) (f : L2Unit)
    (w u : H10Unit) :
    IsContinuousSPLSSolution ε f w u ↔
      w = 0 ∧ ∀ v : H10Unit, cdBilin ε v u = rhsFunctional f v := by
  rw [IsContinuousSPLSSolution_def]
  constructor
  · rintro ⟨h1, h2⟩
    have hww := h2 w
    rw [cdBilin_self] at hww
    have hds0 : dirichletSeminorm w = 0 :=
      sq_eq_zero_iff.1 ((mul_eq_zero.1 hww).resolve_left hε.ne')
    have hw0 : w = 0 := eq_zero_of_gradient_eq_zero
      (norm_eq_zero.1 (by rwa [← dirichletSeminorm_def]))
    exact ⟨hw0, fun v ↦ by simpa [hw0] using h1 v⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨fun v ↦ by simpa using hu v, fun q ↦ by simp⟩

/-- **Unique solvability of continuous SPLS `\eqref{SPLS4model2}` (`L783–790`)** for `ε > 0`. -/
theorem existsUnique_continuousSPLS {ε : ℝ} (hε : 0 < ε) (f : L2Unit) :
    ∃! p : H10Unit × H10Unit, IsContinuousSPLSSolution ε f p.1 p.2 := by
  obtain ⟨u, hu, hu_uniq⟩ := existsUnique_vf1d hε f
  refine ⟨(0, u), (isContinuousSPLSSolution_iff_of_pos hε f 0 u).2 ⟨rfl, hu⟩, ?_⟩
  rintro ⟨w', u'⟩ hwu'
  rcases (isContinuousSPLSSolution_iff_of_pos hε f w' u').1 hwu' with ⟨rfl, hu'⟩
  exact Prod.ext rfl (hu_uniq u' hu')

/-- At `ε = 0`, `(w, u)` solves the simplified SPLS problem (`L813`) iff `w = 0` and `u` solves
`\eqref{VF1d-simplified-w}`. -/
theorem isContinuousSPLSSolution_zero_iff (f : L2Unit) (w u : H10Unit) :
    IsContinuousSPLSSolution 0 f w u ↔
      w = 0 ∧ ∀ v : H10Unit, convectionInner u v = rhsFunctional f v := by
  rw [IsContinuousSPLSSolution_def]
  constructor
  · rintro ⟨h1, h2⟩
    have hw_conv : ∀ q : H10Unit, convectionInner w q = rhsFunctional 0 q := by
      intro q
      have hq := h2 q
      simp only [cdBilin_apply, zero_mul, zero_add] at hq
      rw [convectionInner_skew, hq, neg_zero, rhsFunctional_zero_left]
    have hw0 : w = 0 :=
      eq_zero_of_gradient_eq_zero ((simplifiedVF1d_iff_gradient_eq 0 w).1 hw_conv)
    exact ⟨hw0, fun v ↦ by simpa [hw0] using h1 v⟩
  · rintro ⟨rfl, hu⟩
    exact ⟨fun v ↦ by simpa using hu v, fun q ↦ by simp⟩

/-- **Ill-posedness of simplified continuous SPLS when `∫₀¹ f ≠ 0` (`L813`)**: at `ε = 0`,
`\eqref{SPLS4model2}` admits a solution iff `∫₀¹ f(x) dx = 0`. -/
theorem exists_continuousSPLS_zero_iff (f : L2Unit) :
    (∃ w u : H10Unit, IsContinuousSPLSSolution 0 f w u) ↔
      ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x = 0 := by
  simp_rw [isContinuousSPLSSolution_zero_iff]
  constructor
  · rintro ⟨w, u, _, hu⟩; exact (simplifiedVF1d_exists_iff f).1 ⟨u, hu⟩
  · intro hf0
    obtain ⟨u, hu⟩ := (simplifiedVF1d_exists_iff f).2 hf0
    exact ⟨0, u, rfl, hu⟩

/-- Unique solvability of simplified continuous SPLS at `ε = 0` holds iff `∫₀¹ f(x) dx = 0`
(`L813`). -/
theorem existsUnique_continuousSPLS_zero_iff (f : L2Unit) :
    (∃! p : H10Unit × H10Unit, IsContinuousSPLSSolution 0 f p.1 p.2) ↔
      ∫ x in (0 : ℝ)..1, (f : ℝ → ℝ) x = 0 := by
  constructor
  · rintro ⟨⟨w, u⟩, hwu, _⟩; exact (exists_continuousSPLS_zero_iff f).1 ⟨w, u, hwu⟩
  · intro hf0
    obtain ⟨u, hu, hu_uniq⟩ := (simplifiedVF1d_existsUnique_iff f).2 hf0
    refine ⟨(0, u), (isContinuousSPLSSolution_zero_iff f 0 u).2 ⟨rfl, hu⟩, ?_⟩
    rintro ⟨w', u'⟩ hwu'
    rcases (isContinuousSPLSSolution_zero_iff f w' u').1 hwu' with ⟨rfl, hu'⟩
    exact Prod.ext rfl (hu_uniq u' hu')

/-- Discrete SPLS saddle-point formulation `\eqref{SPLS4model-h}` (`L794–800`) on subspaces
`V_h, M_h ⊆ H¹₀(0, 1)`. -/
def IsDiscreteSPLSSolution (ε : ℝ) (V_h M_h : Submodule ℝ H10Unit) (f : L2Unit)
    (w_h u_h : H10Unit) : Prop :=
  w_h ∈ V_h ∧ u_h ∈ M_h ∧
    (∀ v_h ∈ V_h, dirichletInner w_h v_h + cdBilin ε v_h u_h = rhsFunctional f v_h) ∧
    (∀ q_h ∈ M_h, cdBilin ε w_h q_h = 0)

theorem IsDiscreteSPLSSolution_def (ε : ℝ) (V_h M_h : Submodule ℝ H10Unit) (f : L2Unit)
    (w_h u_h : H10Unit) :
    IsDiscreteSPLSSolution ε V_h M_h f w_h u_h =
      (w_h ∈ V_h ∧ u_h ∈ M_h ∧
        (∀ v_h ∈ V_h, dirichletInner w_h v_h + cdBilin ε v_h u_h = rhsFunctional f v_h) ∧
        (∀ q_h ∈ M_h, cdBilin ε w_h q_h = 0)) := by
  rfl

/-- Simplified discrete SPLS system `\eqref{SPLS4model-h-R}` (`L814–819`) at `ε = 0`. -/
theorem isDiscreteSPLSSolution_zero_iff (V_h M_h : Submodule ℝ H10Unit) (f : L2Unit)
    (w_h u_h : H10Unit) :
    IsDiscreteSPLSSolution 0 V_h M_h f w_h u_h ↔
      w_h ∈ V_h ∧ u_h ∈ M_h ∧
        (∀ v_h ∈ V_h, dirichletInner w_h v_h + convectionInner u_h v_h = rhsFunctional f v_h) ∧
        (∀ q_h ∈ M_h, convectionInner q_h w_h = 0) := by
  simp [IsDiscreteSPLSSolution_def]

/-- Mid-curve `(w(x) + θ(x)) / 2 = x - 1 / 2` for `f = 1` (`L820`). -/
theorem average_reducedLeftSol_reducedRightSol_constOneL2 (x : Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) *
      (TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedLeftSol constOneL2) x +
        TauCeti.W1p.intervalRepresentativeL zero_lt_one (reducedRightSol constOneL2) x) =
      x.1 - 1 / 2 := by
  rw [intervalRepresentativeL_reducedLeftSol_constOneL2,
    intervalRepresentativeL_reducedRightSol_constOneL2]
  ring

end Papers.arxiv_2402_03314

end
