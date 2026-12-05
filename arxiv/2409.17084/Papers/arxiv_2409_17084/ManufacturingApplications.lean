module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miltiadis Poursanidis, Patrick Link, Jochen
   Schmid, Uwe Teicher, "Incorporating Shape Knowledge into Regression Models",
   arXiv:2409.17084 (v1), https://arxiv.org/abs/2409.17084v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17084.ShapeConstrainedSIP
public import Papers.arxiv_2409_17084.AnisotropicPolynomials

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Manufacturing Applications of Shape-Constrained Regression

This module formalizes, under standard Lean axioms, the manufacturing application theory and
concrete semi-infinite programming (SIP) problem instances studied in *Incorporating Shape
Knowledge into Regression Models* (`arXiv:2409.17084v1`):

1. **Grid vs. continuum separation**: anisotropic polynomial witnesses in `symmParamBox _ 1`
   satisfying bound, monotonicity, and convexity SIP constraints on `equidistantGrid d 20` (SIAMOR)
   while strictly violating them at `(1 / 38) • coordBasis d j ∈ unitCube d` (SIASCOR).
2. **Min--max box scaling**: equivalences relating all six qualitative shape predicates on
   `[0, 1]^d` to pullbacks along `scaleToUnitCube lo hi` on `inputBox lo hi` and `millingInputBox`.
3. **Press hardening**: four-dimensional SIASCOR problem (`deg = (4, 1, 3, 4)`, `54` basis terms,
   `W = [-10^5, 10^5]^{54}`, `λ = 10^{-4}`, `δ = 10^{-4}`), Slater witness, unique optimality, and
   `δ`-optimal finite discretization.
4. **Brushing**: five-dimensional SIASCOR family (`deg = (1, 5, 2, 2, 2)`, `136` basis terms,
   `W = [-10^5, 10^5]^{136}`, `λ = 10^{-2}`, `δ = 10^{-4}`) for affine-in-parameters shape
   constraints, with a non-vacuous strictly feasible `10`-constraint instance.
5. **Milling and ISI `μ`-constraint removal**: all six `(alloy, output)` milling tasks
   (`deg = (3, 2, 3)` with `19` basis terms, `λ = 10^{-5}`, `δ = 1` for `F_c` and `10^{-4}` for
   `R_a`), physical-box shape compliance, finite discretization, and ISI `μ`-constraint removal.

## Main declarations

- `Papers.arxiv_2409_17084.grid20_lowerBound_separation`,
  `Papers.arxiv_2409_17084.grid20_monoInc_separation`,
  `Papers.arxiv_2409_17084.grid20_coordConvex_separation`.
- `Papers.arxiv_2409_17084.isLowerBoundedOn_comp_scaleToUnitCube_iff`,
  `Papers.arxiv_2409_17084.isUpperBoundedOn_comp_scaleToUnitCube_iff`,
  `Papers.arxiv_2409_17084.isCoordMonoIncOn_comp_scaleToUnitCube_iff`,
  `Papers.arxiv_2409_17084.isCoordMonoDecOn_comp_scaleToUnitCube_iff`,
  `Papers.arxiv_2409_17084.isCoordConvexOn_comp_scaleToUnitCube_iff`,
  `Papers.arxiv_2409_17084.isCoordConcaveOn_comp_scaleToUnitCube_iff`.
- `Papers.arxiv_2409_17084.pressHardeningSIP`,
  `Papers.arxiv_2409_17084.existsUnique_isOptimal_pressHardeningSIP`,
  `Papers.arxiv_2409_17084.pressHardening_approx_optimal_discretization`.
- `Papers.arxiv_2409_17084.brushingAffineSIP`,
  `Papers.arxiv_2409_17084.existsUnique_isOptimal_brushingAffineSIP`,
  `Papers.arxiv_2409_17084.brushing_approx_optimal_discretization`,
  `Papers.arxiv_2409_17084.isStrictlyFeasible_brushingTenConstraintSIP`.
- `Papers.arxiv_2409_17084.MillingAlloy`, `Papers.arxiv_2409_17084.MillingOutput`,
  `Papers.arxiv_2409_17084.millingSIP`,
  `Papers.arxiv_2409_17084.existsUnique_isOptimal_millingSIP`,
  `Papers.arxiv_2409_17084.milling_approx_optimal_discretization`,
  `Papers.arxiv_2409_17084.milling_drop_mu_constraint_obj_le`.

## Source correspondence

Anchored to `author.tex` (`arXiv:2409.17084v1`):
- `\label{sec:realworldexamples}`: reference-grid vs. continuum separation and min--max scaling.
- `\label{sec:presshardening}`: press-hardening SIP, Slater witness, optimality, discretization.
- `\label{sec:brushing}`: brushing SIP family, optimality, discretization, `10`-constraint witness.
- `\label{sec:milling}`: six milling SIPs, physical-box shape compliance, ISI `μ`-constraint drop.

## Formalization Notes

In `author.tex`, `\label{sec:milling}` (line 323), the anisotropic polynomial feature map with
per-axis degree bounds `(3, 2, 3)` has `19` basis monomials (`card_millingMonomials`), whereas the
text writes `W = [-10^5, 10^5]^{20}`, matching the isotropic degree-`3` dimension `20`
(`card_isotropicDegreeThreeMonomials`). Accordingly, `millingParamBox` is indexed directly over
`↥(anisotropicMonomials millingDeg)` of cardinality `19`.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2409_17084

/-! ### Private Calculus, Parameter-Box, and Constraint Regularity Helpers -/

section PrivateHelpers

private lemma inner_single_anisotropicFeatureMap {d : ℕ} {deg : Fin d → ℕ}
    (α : Fin d → ℕ) (hα : α ∈ anisotropicMonomials deg) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (EuclideanSpace.single (⟨α, hα⟩ : ↥(anisotropicMonomials deg)) c)
      (anisotropicFeatureMap deg x) = c * evalMonomial α x := by simp [PiLp.inner_apply, mul_comm]

private lemma inner_single_partialDeriv {d : ℕ} {deg : Fin d → ℕ} (j : Fin d)
    (α : Fin d → ℕ) (hα : α ∈ anisotropicMonomials deg) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (EuclideanSpace.single (⟨α, hα⟩ : ↥(anisotropicMonomials deg)) c)
      (partialDeriv j (anisotropicFeatureMap deg) x) =
      c * fderiv ℝ (evalMonomial α) x (EuclideanSpace.single j 1) := by
  rw [partialDeriv_apply, coordBasis_def]; simp [PiLp.inner_apply, mul_comm]

private lemma inner_single_partialDeriv2 {d : ℕ} {deg : Fin d → ℕ} (j : Fin d)
    (α : Fin d → ℕ) (hα : α ∈ anisotropicMonomials deg) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (EuclideanSpace.single (⟨α, hα⟩ : ↥(anisotropicMonomials deg)) c)
      (partialDeriv2 j (anisotropicFeatureMap deg) x) =
      c * fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial α) y (EuclideanSpace.single j 1))
        x (EuclideanSpace.single j 1) := by
  have hfun : partialDeriv j (anisotropicFeatureMap deg) =
      fun y ↦ fderiv ℝ (anisotropicFeatureMap deg) y (EuclideanSpace.single j 1) := by
    rw [partialDeriv_def, coordBasis_def]
  rw [partialDeriv2_apply, partialDeriv_apply, hfun, coordBasis_def]
  simp [PiLp.inner_apply, mul_comm]

private lemma single_mem_symmParamBox {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ) :
    EuclideanSpace.single i c ∈ symmParamBox ι |c| := by
  rw [mem_symmParamBox_iff]; intro β
  by_cases hβ : β = i
  · subst hβ; simp [neg_abs_le, le_abs_self]
  · simp [hβ]

private lemma add_mem_symmParamBox {ι : Type*} {B₁ B₂ : ℝ} {u v : EuclideanSpace ℝ ι}
    (hu : u ∈ symmParamBox ι B₁) (hv : v ∈ symmParamBox ι B₂) :
    u + v ∈ symmParamBox ι (B₁ + B₂) := by
  rw [mem_symmParamBox_iff] at hu hv ⊢
  exact fun i ↦ ⟨by simp only [PiLp.add_apply]; linarith [(hu i).1, (hv i).1],
    by simp only [PiLp.add_apply]; linarith [(hu i).2, (hv i).2]⟩

private lemma add_single_mem_symmParamBox {ι : Type*} [DecidableEq ι] {B : ℝ}
    {u : EuclideanSpace ℝ ι} (hu : u ∈ symmParamBox ι B) (i : ι) (c : ℝ) :
    u + EuclideanSpace.single i c ∈ symmParamBox ι (B + |c|) :=
  add_mem_symmParamBox hu (single_mem_symmParamBox i c)

private lemma symmParamBox_mono {ι : Type*} {B₁ B₂ : ℝ} (hB : B₁ ≤ B₂) :
    symmParamBox ι B₁ ⊆ symmParamBox ι B₂ := fun w hw i ↦ by
  rw [mem_symmParamBox_iff] at hw; exact ⟨by linarith [(hw i).1], by linarith [(hw i).2]⟩

private lemma fderiv_evalMonomial_single_succ_single {d : ℕ} (k j : Fin d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (evalMonomial (Pi.single k (m + 1))) x (EuclideanSpace.single j 1) =
      if k = j then (m + 1 : ℝ) * (x k) ^ m else 0 := by
  rw [fderiv_evalMonomial_single]
  by_cases hkj : k = j
  · subst hkj
    have hprod : (∏ i ∈ Finset.univ.erase k, (x i) ^ (Pi.single k (m + 1) i)) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), pow_zero]
    simp [hprod]
  · simp [hkj]

private lemma second_fderiv_evalMonomial_single_three_single {d : ℕ} (k j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial (Pi.single k 3)) y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1) = if k = j then 6 * x k else 0 := by
  simp only [fderiv_evalMonomial_single_succ_single (m := 2)]
  by_cases hkj : k = j
  · subst hkj; simp only [ite_true]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ((2 : ℕ) + 1 : ℝ) * (y k) ^ 2) =
        fun y ↦ (3 : ℝ) * evalMonomial (Pi.single k 2) y := by
      ext y; rw [evalMonomial_single_two]; norm_num
    rw [hfun, fderiv_const_mul ((contDiff_evalMonomial _).differentiable (by simp) x),
      smul_apply, fderiv_evalMonomial_single_two_single]; simp only [ite_true, smul_eq_mul]; ring
  · simp [hkj]

private lemma second_fderiv_evalMonomial_single_four_single {d : ℕ} (k j : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (evalMonomial (Pi.single k 4)) y (EuclideanSpace.single j 1))
      x (EuclideanSpace.single j 1) = if k = j then 12 * (x k) ^ 2 else 0 := by
  simp only [fderiv_evalMonomial_single_succ_single (m := 3)]
  by_cases hkj : k = j
  · subst hkj; simp only [ite_true]
    have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ ((3 : ℕ) + 1 : ℝ) * (y k) ^ 3) =
        fun y ↦ (4 : ℝ) * evalMonomial (Pi.single k 3) y := by
      ext y; rw [evalMonomial_single]; norm_num
    rw [hfun, fderiv_const_mul ((contDiff_evalMonomial _).differentiable (by simp) x),
      smul_apply, fderiv_evalMonomial_single_succ_single (m := 2)]
    simp only [ite_true, smul_eq_mul]; norm_num; ring
  · simp [hkj]

private lemma continuousOn_lowerBoundConstraint_prod {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (c : ℝ) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} (hφ : Continuous φ) :
    ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦
      lowerBoundConstraint c φ p.1 p.2) (W ×ˢ X) := by
  rw [lowerBoundConstraint_eq_affineParamConstraint]
  exact continuousOn_affineParamConstraint_prod hφ.neg.continuousOn continuousOn_const

private lemma continuousOn_upperBoundConstraint_prod {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (C : ℝ) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} (hφ : Continuous φ) :
    ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦
      upperBoundConstraint C φ p.1 p.2) (W ×ˢ X) := by
  rw [upperBoundConstraint_eq_affineParamConstraint]
  exact continuousOn_affineParamConstraint_prod hφ.continuousOn continuousOn_const

private lemma continuousOn_monoIncConstraint_prod {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} (hφ : ContDiff ℝ 1 φ) :
    ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦
      monoIncConstraint j φ p.1 p.2) (W ×ˢ X) := by
  rw [monoIncConstraint_eq_affineParamConstraint]
  exact continuousOn_affineParamConstraint_prod
    (continuous_partialDeriv j hφ).neg.continuousOn continuousOn_const

private lemma continuousOn_monoDecConstraint_prod {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} (hφ : ContDiff ℝ 1 φ) :
    ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦
      monoDecConstraint j φ p.1 p.2) (W ×ˢ X) := by
  rw [monoDecConstraint_eq_affineParamConstraint]
  exact continuousOn_affineParamConstraint_prod
    (continuous_partialDeriv j hφ).continuousOn continuousOn_const

private lemma continuousOn_coordConvexConstraint_prod {d : ℕ} {ι : Type*} [Fintype ι]
    {W : Set (EuclideanSpace ℝ ι)} {X : Set (EuclideanSpace ℝ (Fin d))}
    (j : Fin d) {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ ι} (hφ : ContDiff ℝ 2 φ) :
    ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ (Fin d) ↦
      coordConvexConstraint j φ p.1 p.2) (W ×ˢ X) := by
  rw [coordConvexConstraint_eq_affineParamConstraint]
  exact continuousOn_affineParamConstraint_prod
    (continuous_partialDeriv2 j hφ).neg.continuousOn continuousOn_const

end PrivateHelpers

/-! ### 1. Grid vs. Continuum Feasibility Separation (`equidistantGrid d 20` vs. `unitCube d`) -/

section GridVsContinuumSeparation

private lemma grid20_quad_nonneg {t : ℝ} (ht : t ∈ equidistantAxisPoints 20) :
    0 ≤ t * (t - 1 / 19) := by
  rcases mem_equidistantAxisPoints_iff.mp ht with ⟨k, _, rfl⟩; norm_num
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · norm_num
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
    exact mul_nonneg (by positivity) (by linarith)

private lemma smul_coordBasis_mem_unitCube {d : ℕ} (j : Fin d) {c : ℝ}
    (hc : c ∈ Set.Icc (0 : ℝ) 1) : c • coordBasis d j ∈ unitCube d := by
  rw [mem_unitCube_iff]; intro k
  by_cases hkj : k = j
  · subst hkj; simpa [coordBasis_apply] using hc
  · simp [coordBasis_apply, hkj]

/-- Separation between `20`-point reference-grid lower-bound feasibility and continuum `[0, 1]^d`
lower-bound compliance via $p(x) = x_j (x_j - 1 / 19)$ when `2 ≤ deg j`. -/
theorem grid20_lowerBound_separation {d : ℕ} {deg : Fin d → ℕ} {j : Fin d} (hj : 2 ≤ deg j) :
    ∃ w ∈ symmParamBox ↥(anisotropicMonomials deg) 1,
      (∀ x : EuclideanSpace ℝ (Fin d),
        linearModel w (anisotropicFeatureMap deg) x = x j * (x j - 1 / 19)) ∧
      (∀ x ∈ equidistantGrid d 20,
        lowerBoundConstraint 0 (anisotropicFeatureMap deg) w x ≤ 0) ∧
      ((1 / 38 : ℝ) • coordBasis d j ∈ unitCube d ∧
        linearModel w (anisotropicFeatureMap deg) ((1 / 38 : ℝ) • coordBasis d j) = -1 / 1444 ∧
        0 < lowerBoundConstraint 0 (anisotropicFeatureMap deg) w
          ((1 / 38 : ℝ) • coordBasis d j)) ∧
      ¬ IsLowerBoundedOn 0 (linearModel w (anisotropicFeatureMap deg)) (unitCube d) ∧
      ∀ {n : ℕ} (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ) (lam : ℝ),
        w ∈ (shapeConstrainedSIP (symmParamBox ↥(anisotropicMonomials deg) 1)
          (equidistantGrid d 20) xData yData (anisotropicFeatureMap deg) lam
          (fun _ : Unit ↦ lowerBoundConstraint 0 (anisotropicFeatureMap deg))).feasibleSet ∧
        w ∉ (shapeConstrainedSIP (symmParamBox ↥(anisotropicMonomials deg) 1)
          (unitCube d) xData yData (anisotropicFeatureMap deg) lam
          (fun _ : Unit ↦ lowerBoundConstraint 0 (anisotropicFeatureMap deg))).feasibleSet := by
  have h1 : Pi.single j 1 ∈ anisotropicMonomials deg := single_mem_anisotropicMonomials (by omega)
  have h2 : Pi.single j 2 ∈ anisotropicMonomials deg := two_single_mem_anisotropicMonomials hj
  let w : EuclideanSpace ℝ ↥(anisotropicMonomials deg) :=
    EuclideanSpace.single ⟨Pi.single j 2, h2⟩ (1 : ℝ) +
      EuclideanSpace.single ⟨Pi.single j 1, h1⟩ (-1 / 19 : ℝ)
  have hw_mem : w ∈ symmParamBox ↥(anisotropicMonomials deg) 1 := by
    rw [mem_symmParamBox_iff]; intro β
    have hne : (⟨Pi.single j 2, h2⟩ : ↥(anisotropicMonomials deg)) ≠ ⟨Pi.single j 1, h1⟩ := by
      intro heq; have hval := congrArg (fun u : ↥(anisotropicMonomials deg) ↦ u.1 j) heq
      simp at hval
    by_cases hβ2 : β = ⟨Pi.single j 2, h2⟩
    · subst hβ2; simp [w, hne]
    · by_cases hβ1 : β = ⟨Pi.single j 1, h1⟩
      · subst hβ1; norm_num [w, hne.symm]
      · simp [w, hβ2, hβ1]
  have hw_eval : ∀ x : EuclideanSpace ℝ (Fin d),
      linearModel w (anisotropicFeatureMap deg) x = x j * (x j - 1 / 19) := fun x ↦ by
    rw [linearModel_apply, inner_add_left, inner_single_anisotropicFeatureMap,
      inner_single_anisotropicFeatureMap, evalMonomial_single_two, evalMonomial_single_one]; ring
  have hx₀_mem : (1 / 38 : ℝ) • coordBasis d j ∈ unitCube d :=
    smul_coordBasis_mem_unitCube j ⟨by norm_num, by norm_num⟩
  have hx₀_val :
      linearModel w (anisotropicFeatureMap deg) ((1 / 38 : ℝ) • coordBasis d j) = -1 / 1444 := by
    rw [hw_eval]; simp [coordBasis_apply]; norm_num
  have hx₀_pos : 0 < lowerBoundConstraint 0 (anisotropicFeatureMap deg) w
      ((1 / 38 : ℝ) • coordBasis d j) := by rw [lowerBoundConstraint_apply, hx₀_val]; norm_num
  have hgrid : ∀ x ∈ equidistantGrid d 20,
      lowerBoundConstraint 0 (anisotropicFeatureMap deg) w x ≤ 0 := fun x hx ↦ by
    rw [lowerBoundConstraint_apply, hw_eval]
    linarith [grid20_quad_nonneg (mem_equidistantGrid_iff.mp hx j)]
  refine ⟨w, hw_mem, hw_eval, hgrid, ⟨hx₀_mem, hx₀_val, hx₀_pos⟩, ?_, fun xData yData lam ↦ ?_⟩
  · rw [isLowerBoundedOn_linearModel_iff]; exact fun h ↦ not_lt_of_ge (h _ hx₀_mem) hx₀_pos
  · exact ⟨mem_feasibleSet_shapeConstrainedSIP_iff.mpr ⟨hw_mem, fun _ x hx ↦ hgrid x hx⟩,
      fun hfeas ↦ by linarith [(mem_feasibleSet_shapeConstrainedSIP_iff.mp hfeas).2 () _ hx₀_mem]⟩

/-- Separation between `20`-point reference-grid monotonicity feasibility and continuum `[0, 1]^d`
coordinate monotonicity via $p(x) = x_j^3 / 3 - x_j^2 / 38$ when `3 ≤ deg j`. -/
theorem grid20_monoInc_separation {d : ℕ} {deg : Fin d → ℕ} {j : Fin d} (hj : 3 ≤ deg j) :
    ∃ w ∈ symmParamBox ↥(anisotropicMonomials deg) 1,
      (∀ x : EuclideanSpace ℝ (Fin d),
        linearModel w (anisotropicFeatureMap deg) x = (x j) ^ 3 / 3 - (x j) ^ 2 / 38) ∧
      (∀ x ∈ equidistantGrid d 20,
        monoIncConstraint j (anisotropicFeatureMap deg) w x ≤ 0) ∧
      ((1 / 38 : ℝ) • coordBasis d j ∈ unitCube d ∧
        monoIncConstraint j (anisotropicFeatureMap deg) w
          ((1 / 38 : ℝ) • coordBasis d j) = 1 / 1444) ∧
      ¬ IsCoordMonoIncOn j (linearModel w (anisotropicFeatureMap deg)) (unitCube d) ∧
      ∀ {n : ℕ} (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ) (lam : ℝ),
        w ∈ (shapeConstrainedSIP (symmParamBox ↥(anisotropicMonomials deg) 1)
          (equidistantGrid d 20) xData yData (anisotropicFeatureMap deg) lam
          (fun _ : Unit ↦ monoIncConstraint j (anisotropicFeatureMap deg))).feasibleSet ∧
        w ∉ (shapeConstrainedSIP (symmParamBox ↥(anisotropicMonomials deg) 1)
          (unitCube d) xData yData (anisotropicFeatureMap deg) lam
          (fun _ : Unit ↦ monoIncConstraint j (anisotropicFeatureMap deg))).feasibleSet := by
  have h2 : Pi.single j 2 ∈ anisotropicMonomials deg :=
    two_single_mem_anisotropicMonomials (by omega)
  have h3 : Pi.single j 3 ∈ anisotropicMonomials deg := single_mem_anisotropicMonomials_of_le hj
  let w : EuclideanSpace ℝ ↥(anisotropicMonomials deg) :=
    EuclideanSpace.single ⟨Pi.single j 3, h3⟩ (1 / 3 : ℝ) +
      EuclideanSpace.single ⟨Pi.single j 2, h2⟩ (-1 / 38 : ℝ)
  have hw_mem : w ∈ symmParamBox ↥(anisotropicMonomials deg) 1 :=
    symmParamBox_mono (B₁ := |(1 / 3 : ℝ)| + |(-1 / 38 : ℝ)|) (by norm_num)
      (add_mem_symmParamBox (single_mem_symmParamBox _ _) (single_mem_symmParamBox _ _))
  have hw_eval : ∀ x : EuclideanSpace ℝ (Fin d),
      linearModel w (anisotropicFeatureMap deg) x = (x j) ^ 3 / 3 - (x j) ^ 2 / 38 := fun x ↦ by
    rw [linearModel_apply, inner_add_left, inner_single_anisotropicFeatureMap,
      inner_single_anisotropicFeatureMap, evalMonomial_single, evalMonomial_single_two]; ring
  have hw_deriv : ∀ x : EuclideanSpace ℝ (Fin d),
      monoIncConstraint j (anisotropicFeatureMap deg) w x = -(x j * (x j - 1 / 19)) := fun x ↦ by
    rw [monoIncConstraint_apply, inner_add_left, inner_single_partialDeriv,
      inner_single_partialDeriv, fderiv_evalMonomial_single_succ_single (m := 2),
      fderiv_evalMonomial_single_two_single]; simp only [ite_true]; norm_num; ring
  have hx₀_mem : (1 / 38 : ℝ) • coordBasis d j ∈ unitCube d :=
    smul_coordBasis_mem_unitCube j ⟨by norm_num, by norm_num⟩
  have hx₀_val : monoIncConstraint j (anisotropicFeatureMap deg) w
      ((1 / 38 : ℝ) • coordBasis d j) = 1 / 1444 := by
    rw [hw_deriv]; simp [coordBasis_apply]; norm_num
  have hgrid : ∀ x ∈ equidistantGrid d 20,
      monoIncConstraint j (anisotropicFeatureMap deg) w x ≤ 0 := fun x hx ↦ by
    rw [hw_deriv]; linarith [grid20_quad_nonneg (mem_equidistantGrid_iff.mp hx j)]
  refine ⟨w, hw_mem, hw_eval, hgrid, ⟨hx₀_mem, hx₀_val⟩, ?_, fun xData yData lam ↦ ?_⟩
  · rw [isCoordMonoIncOn_linearModel_iff j w (convex_unitCube d) (interior_unitCube_nonempty d)
      ((contDiff_anisotropicFeatureMap deg).of_le le_top)]
    exact fun hall ↦ by linarith [hall _ hx₀_mem, hx₀_val]
  · exact ⟨mem_feasibleSet_shapeConstrainedSIP_iff.mpr ⟨hw_mem, fun _ x hx ↦ hgrid x hx⟩,
      fun hfeas ↦ by linarith [(mem_feasibleSet_shapeConstrainedSIP_iff.mp hfeas).2 () _ hx₀_mem,
        hx₀_val]⟩

/-- Separation between `20`-point reference-grid convexity feasibility and continuum `[0, 1]^d`
coordinate convexity via $p(x) = x_j^4 / 12 - x_j^3 / 114$ when `4 ≤ deg j`. -/
theorem grid20_coordConvex_separation {d : ℕ} {deg : Fin d → ℕ} {j : Fin d} (hj : 4 ≤ deg j) :
    ∃ w ∈ symmParamBox ↥(anisotropicMonomials deg) 1,
      (∀ x : EuclideanSpace ℝ (Fin d),
        linearModel w (anisotropicFeatureMap deg) x = (x j) ^ 4 / 12 - (x j) ^ 3 / 114) ∧
      (∀ x ∈ equidistantGrid d 20,
        coordConvexConstraint j (anisotropicFeatureMap deg) w x ≤ 0) ∧
      ((1 / 38 : ℝ) • coordBasis d j ∈ unitCube d ∧
        coordConvexConstraint j (anisotropicFeatureMap deg) w
          ((1 / 38 : ℝ) • coordBasis d j) = 1 / 1444) ∧
      ¬ IsCoordConvexOn j (linearModel w (anisotropicFeatureMap deg)) (unitCube d) ∧
      ∀ {n : ℕ} (xData : Fin n → EuclideanSpace ℝ (Fin d)) (yData : Fin n → ℝ) (lam : ℝ),
        w ∈ (shapeConstrainedSIP (symmParamBox ↥(anisotropicMonomials deg) 1)
          (equidistantGrid d 20) xData yData (anisotropicFeatureMap deg) lam
          (fun _ : Unit ↦ coordConvexConstraint j (anisotropicFeatureMap deg))).feasibleSet ∧
        w ∉ (shapeConstrainedSIP (symmParamBox ↥(anisotropicMonomials deg) 1)
          (unitCube d) xData yData (anisotropicFeatureMap deg) lam
          (fun _ : Unit ↦ coordConvexConstraint j (anisotropicFeatureMap deg))).feasibleSet := by
  have h3 : Pi.single j 3 ∈ anisotropicMonomials deg :=
    single_mem_anisotropicMonomials_of_le (by omega)
  have h4 : Pi.single j 4 ∈ anisotropicMonomials deg := single_mem_anisotropicMonomials_of_le hj
  let w : EuclideanSpace ℝ ↥(anisotropicMonomials deg) :=
    EuclideanSpace.single ⟨Pi.single j 4, h4⟩ (1 / 12 : ℝ) +
      EuclideanSpace.single ⟨Pi.single j 3, h3⟩ (-1 / 114 : ℝ)
  have hw_mem : w ∈ symmParamBox ↥(anisotropicMonomials deg) 1 :=
    symmParamBox_mono (B₁ := |(1 / 12 : ℝ)| + |(-1 / 114 : ℝ)|) (by norm_num)
      (add_mem_symmParamBox (single_mem_symmParamBox _ _) (single_mem_symmParamBox _ _))
  have hw_eval : ∀ x : EuclideanSpace ℝ (Fin d),
      linearModel w (anisotropicFeatureMap deg) x = (x j) ^ 4 / 12 - (x j) ^ 3 / 114 := fun x ↦ by
    rw [linearModel_apply, inner_add_left, inner_single_anisotropicFeatureMap,
      inner_single_anisotropicFeatureMap, evalMonomial_single, evalMonomial_single]; ring
  have hw_deriv2 : ∀ x : EuclideanSpace ℝ (Fin d),
      coordConvexConstraint j (anisotropicFeatureMap deg) w x =
        -(x j * (x j - 1 / 19)) := fun x ↦ by
    rw [coordConvexConstraint_apply, inner_add_left, inner_single_partialDeriv2,
      inner_single_partialDeriv2, second_fderiv_evalMonomial_single_four_single,
      second_fderiv_evalMonomial_single_three_single]; simp only [ite_true]; ring
  have hx₀_mem : (1 / 38 : ℝ) • coordBasis d j ∈ unitCube d :=
    smul_coordBasis_mem_unitCube j ⟨by norm_num, by norm_num⟩
  have hx₀_val : coordConvexConstraint j (anisotropicFeatureMap deg) w
      ((1 / 38 : ℝ) • coordBasis d j) = 1 / 1444 := by
    rw [hw_deriv2]; simp [coordBasis_apply]; norm_num
  have hgrid : ∀ x ∈ equidistantGrid d 20,
      coordConvexConstraint j (anisotropicFeatureMap deg) w x ≤ 0 := fun x hx ↦ by
    rw [hw_deriv2]; linarith [grid20_quad_nonneg (mem_equidistantGrid_iff.mp hx j)]
  refine ⟨w, hw_mem, hw_eval, hgrid, ⟨hx₀_mem, hx₀_val⟩, ?_, fun xData yData lam ↦ ?_⟩
  · rw [isCoordConvexOn_linearModel_iff j w (convex_unitCube d) (interior_unitCube_nonempty d)
      ((contDiff_anisotropicFeatureMap deg).of_le le_top)]
    exact fun hall ↦ by linarith [hall _ hx₀_mem, hx₀_val]
  · exact ⟨mem_feasibleSet_shapeConstrainedSIP_iff.mpr ⟨hw_mem, fun _ x hx ↦ hgrid x hx⟩,
      fun hfeas ↦ by linarith [(mem_feasibleSet_shapeConstrainedSIP_iff.mp hfeas).2 () _ hx₀_mem,
        hx₀_val]⟩

end GridVsContinuumSeparation

/-! ### 2. Shape Preservation Under Affine Min–Max Box Scaling -/

section MinMaxScalingShapePreservation

private lemma scaleToUnitCube_combo {d : ℕ} (lo hi : Fin d → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a + b = 1) :
    scaleToUnitCube lo hi (a • x + b • y) =
      a • scaleToUnitCube lo hi x + b • scaleToUnitCube lo hi y := by
  ext k; simp only [scaleToUnitCube_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc (a * x k + b * y k - lo k) / (hi k - lo k)
      = (a * x k + b * y k - (a + b) * lo k) / (hi k - lo k) := by rw [hab, one_mul]
    _ = a * ((x k - lo k) / (hi k - lo k)) + b * ((y k - lo k) / (hi k - lo k)) := by ring

private lemma scaleFromUnitCube_combo {d : ℕ} (lo hi : Fin d → ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) {a b : ℝ} (hab : a + b = 1) :
    scaleFromUnitCube lo hi (a • u + b • v) =
      a • scaleFromUnitCube lo hi u + b • scaleFromUnitCube lo hi v := by
  ext k; simp only [scaleFromUnitCube_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc lo k + (hi k - lo k) * (a * u k + b * v k)
      = (a + b) * lo k + (hi k - lo k) * (a * u k + b * v k) := by rw [hab, one_mul]
    _ = a * (lo k + (hi k - lo k) * u k) + b * (lo k + (hi k - lo k) * v k) := by ring

/-- Lower-bound preservation under coordinatewise min--max scaling between `inputBox lo hi` and
`unitCube d`. -/
theorem isLowerBoundedOn_comp_scaleToUnitCube_iff {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLowerBoundedOn c (f ∘ scaleToUnitCube lo hi) (inputBox lo hi) ↔
      IsLowerBoundedOn c f (unitCube d) := by
  rw [isLowerBoundedOn_def, isLowerBoundedOn_def]
  refine ⟨fun hlo u hu ↦ ?_, fun hlo x hx ↦ hlo _ (mapsTo_scaleToUnitCube h hx)⟩
  simpa [Function.comp_apply, scaleToUnitCube_scaleFromUnitCube h] using
    hlo _ (mapsTo_scaleFromUnitCube (fun j ↦ (h j).le) hu)

/-- Upper-bound preservation under coordinatewise min--max scaling between `inputBox lo hi` and
`unitCube d`. -/
theorem isUpperBoundedOn_comp_scaleToUnitCube_iff {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) (C : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsUpperBoundedOn C (f ∘ scaleToUnitCube lo hi) (inputBox lo hi) ↔
      IsUpperBoundedOn C f (unitCube d) := by
  rw [isUpperBoundedOn_def, isUpperBoundedOn_def]
  refine ⟨fun hhi u hu ↦ ?_, fun hhi x hx ↦ hhi _ (mapsTo_scaleToUnitCube h hx)⟩
  simpa [Function.comp_apply, scaleToUnitCube_scaleFromUnitCube h] using
    hhi _ (mapsTo_scaleFromUnitCube (fun j ↦ (h j).le) hu)

/-- Coordinatewise monotonic increasingness is preserved under min--max scaling when every box
width is strictly positive. -/
theorem isCoordMonoIncOn_comp_scaleToUnitCube_iff {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCoordMonoIncOn j (f ∘ scaleToUnitCube lo hi) (inputBox lo hi) ↔
      IsCoordMonoIncOn j f (unitCube d) := by
  rw [isCoordMonoIncOn_def, isCoordMonoIncOn_def]
  refine ⟨fun hmono u v hu hv hcoord huv ↦ ?_, fun hmono x y hx hy hcoord hxy ↦ ?_⟩
  · have hpos : 0 ≤ hi j - lo j := sub_nonneg.mpr (h j).le
    have hstep := hmono (mapsTo_scaleFromUnitCube (fun k ↦ (h k).le) hu)
      (mapsTo_scaleFromUnitCube (fun k ↦ (h k).le) hv)
      (fun k hk ↦ by simp [scaleFromUnitCube_apply, hcoord k hk])
      (by simp only [scaleFromUnitCube_apply]; linarith [mul_le_mul_of_nonneg_left huv hpos])
    simpa [Function.comp_apply, scaleToUnitCube_scaleFromUnitCube h] using hstep
  · have hpos : 0 < hi j - lo j := sub_pos.mpr (h j)
    exact hmono (mapsTo_scaleToUnitCube h hx) (mapsTo_scaleToUnitCube h hy)
      (fun k hk ↦ by simp [scaleToUnitCube_apply, hcoord k hk])
      (by simp only [scaleToUnitCube_apply]; exact div_le_div_of_nonneg_right (by linarith) hpos.le)

/-- Coordinatewise monotonic decreasingness is preserved under min--max scaling when every box
width is strictly positive. -/
theorem isCoordMonoDecOn_comp_scaleToUnitCube_iff {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCoordMonoDecOn j (f ∘ scaleToUnitCube lo hi) (inputBox lo hi) ↔
      IsCoordMonoDecOn j f (unitCube d) := by
  rw [isCoordMonoDecOn_iff_neg, isCoordMonoDecOn_iff_neg]
  exact isCoordMonoIncOn_comp_scaleToUnitCube_iff h j (fun u ↦ -f u)

/-- Coordinatewise convexity is preserved under min--max scaling when every box width is strictly
positive. -/
theorem isCoordConvexOn_comp_scaleToUnitCube_iff {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCoordConvexOn j (f ∘ scaleToUnitCube lo hi) (inputBox lo hi) ↔
      IsCoordConvexOn j f (unitCube d) := by
  rw [isCoordConvexOn_def, isCoordConvexOn_def]
  refine ⟨fun hconv u v hu hv hcoord a b ha hb hab ↦ ?_,
    fun hconv x y hx hy hcoord a b ha hb hab ↦ ?_⟩
  · have hstep := hconv (mapsTo_scaleFromUnitCube (fun k ↦ (h k).le) hu)
      (mapsTo_scaleFromUnitCube (fun k ↦ (h k).le) hv)
      (fun k hk ↦ by simp [scaleFromUnitCube_apply, hcoord k hk]) ha hb hab
    rw [← scaleFromUnitCube_combo lo hi u v hab] at hstep
    simpa [Function.comp_apply, scaleToUnitCube_scaleFromUnitCube h] using hstep
  · have hstep := hconv (mapsTo_scaleToUnitCube h hx) (mapsTo_scaleToUnitCube h hy)
      (fun k hk ↦ by simp [scaleToUnitCube_apply, hcoord k hk]) ha hb hab
    simpa [Function.comp_apply, scaleToUnitCube_combo lo hi x y hab] using hstep

/-- Coordinatewise concavity is preserved under min--max scaling when every box width is strictly
positive. -/
theorem isCoordConcaveOn_comp_scaleToUnitCube_iff {d : ℕ} {lo hi : Fin d → ℝ}
    (h : ∀ j : Fin d, lo j < hi j) (j : Fin d) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsCoordConcaveOn j (f ∘ scaleToUnitCube lo hi) (inputBox lo hi) ↔
      IsCoordConcaveOn j f (unitCube d) := by
  rw [isCoordConcaveOn_iff_neg, isCoordConcaveOn_iff_neg]
  exact isCoordConvexOn_comp_scaleToUnitCube_iff h j (fun u ↦ -f u)

/-- Specialization of lower-bound min--max scaling preservation to `millingInputBox`. -/
theorem isLowerBoundedOn_millingInputBox_iff (c : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsLowerBoundedOn c (f ∘ scaleToUnitCube millingLo millingHi) millingInputBox ↔
      IsLowerBoundedOn c f (unitCube 3) :=
  isLowerBoundedOn_comp_scaleToUnitCube_iff millingLo_lt_millingHi c f

/-- Specialization of upper-bound min--max scaling preservation to `millingInputBox`. -/
theorem isUpperBoundedOn_millingInputBox_iff (C : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsUpperBoundedOn C (f ∘ scaleToUnitCube millingLo millingHi) millingInputBox ↔
      IsUpperBoundedOn C f (unitCube 3) :=
  isUpperBoundedOn_comp_scaleToUnitCube_iff millingLo_lt_millingHi C f

/-- Specialization of coordinate monotonic-increasing preservation to `millingInputBox`. -/
theorem isCoordMonoIncOn_millingInputBox_iff (j : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsCoordMonoIncOn j (f ∘ scaleToUnitCube millingLo millingHi) millingInputBox ↔
      IsCoordMonoIncOn j f (unitCube 3) :=
  isCoordMonoIncOn_comp_scaleToUnitCube_iff millingLo_lt_millingHi j f

/-- Specialization of coordinate monotonic-decreasing preservation to `millingInputBox`. -/
theorem isCoordMonoDecOn_millingInputBox_iff (j : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsCoordMonoDecOn j (f ∘ scaleToUnitCube millingLo millingHi) millingInputBox ↔
      IsCoordMonoDecOn j f (unitCube 3) :=
  isCoordMonoDecOn_comp_scaleToUnitCube_iff millingLo_lt_millingHi j f

/-- Specialization of coordinate convexity preservation to `millingInputBox`. -/
theorem isCoordConvexOn_millingInputBox_iff (j : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsCoordConvexOn j (f ∘ scaleToUnitCube millingLo millingHi) millingInputBox ↔
      IsCoordConvexOn j f (unitCube 3) :=
  isCoordConvexOn_comp_scaleToUnitCube_iff millingLo_lt_millingHi j f

/-- Specialization of coordinate concavity preservation to `millingInputBox`. -/
theorem isCoordConcaveOn_millingInputBox_iff (j : Fin 3) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsCoordConcaveOn j (f ∘ scaleToUnitCube millingLo millingHi) millingInputBox ↔
      IsCoordConcaveOn j f (unitCube 3) :=
  isCoordConcaveOn_comp_scaleToUnitCube_iff millingLo_lt_millingHi j f

end MinMaxScalingShapePreservation

/-! ### 3. Press Hardening Application -/

section PressHardening

/-- Per-axis polynomial degree bounds `(4, 1, 3, 4)` for `(T_f, Δt_h, F_p, t_q)`. -/
def pressHardeningDeg : Fin 4 → ℕ := ![4, 1, 3, 4]
theorem pressHardeningDeg_def : pressHardeningDeg = ![4, 1, 3, 4] := rfl
@[simp, grind =] theorem pressHardeningDeg_apply (j : Fin 4) :
    pressHardeningDeg j = (![4, 1, 3, 4] : Fin 4 → ℕ) j := rfl

/-- Exact dimension `54` of the press-hardening anisotropic polynomial basis. -/
theorem card_anisotropicMonomials_pressHardeningDeg :
    (anisotropicMonomials pressHardeningDeg).card = 54 := card_pressHardeningMonomials

/-- Anisotropic polynomial feature map for press hardening on `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def pressHardeningFeatureMap :
    EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg) :=
  anisotropicFeatureMap pressHardeningDeg
theorem pressHardeningFeatureMap_def :
    pressHardeningFeatureMap = anisotropicFeatureMap pressHardeningDeg := rfl
@[simp, grind =] theorem pressHardeningFeatureMap_apply (x : EuclideanSpace ℝ (Fin 4))
    (α : ↥(anisotropicMonomials pressHardeningDeg)) :
    pressHardeningFeatureMap x α = evalMonomial α.1 x :=
  anisotropicFeatureMap_apply pressHardeningDeg x α

/-- Parameter box `[-10^5, 10^5]^{54}` for press hardening. -/
def pressHardeningParamBox : Set (EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg)) :=
  symmParamBox ↥(anisotropicMonomials pressHardeningDeg) (10 ^ 5)
theorem pressHardeningParamBox_def :
    pressHardeningParamBox = symmParamBox ↥(anisotropicMonomials pressHardeningDeg) (10 ^ 5) := rfl
@[simp, grind =] theorem mem_pressHardeningParamBox_iff
    {w : EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg)} :
    w ∈ pressHardeningParamBox ↔
      ∀ α : ↥(anisotropicMonomials pressHardeningDeg), w α ∈ Set.Icc (-(10 ^ 5 : ℝ)) (10 ^ 5) :=
  Iff.rfl

/-- Ridge regularization parameter `λ = 0.0001` for press hardening. -/
noncomputable def pressHardeningLam : ℝ := 1 / 10000
theorem pressHardeningLam_def : pressHardeningLam = 1 / 10000 := rfl
theorem pressHardeningLam_pos : 0 < pressHardeningLam := by norm_num [pressHardeningLam_def]

/-- Target optimality precision `δ = 0.0001` for press hardening. -/
noncomputable def pressHardeningDelta : ℝ := 1 / 10000
theorem pressHardeningDelta_def : pressHardeningDelta = 1 / 10000 := rfl
theorem pressHardeningDelta_pos : 0 < pressHardeningDelta := by norm_num [pressHardeningDelta_def]

/-- The three monotonicity constraints for press hardening on `(T_f, Δt_h, F_p, t_q)`. -/
noncomputable def pressHardeningConstraints :
    Fin 3 → EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg) →
      EuclideanSpace ℝ (Fin 4) → ℝ :=
  ![monoIncConstraint 0 pressHardeningFeatureMap, monoDecConstraint 1 pressHardeningFeatureMap,
    monoIncConstraint 3 pressHardeningFeatureMap]
theorem pressHardeningConstraints_def :
    pressHardeningConstraints =
      ![monoIncConstraint 0 pressHardeningFeatureMap, monoDecConstraint 1 pressHardeningFeatureMap,
        monoIncConstraint 3 pressHardeningFeatureMap] := rfl
@[simp, grind =] theorem pressHardeningConstraints_zero :
    pressHardeningConstraints 0 = monoIncConstraint 0 pressHardeningFeatureMap := rfl
@[simp, grind =] theorem pressHardeningConstraints_one :
    pressHardeningConstraints 1 = monoDecConstraint 1 pressHardeningFeatureMap := rfl
@[simp, grind =] theorem pressHardeningConstraints_two :
    pressHardeningConstraints 2 = monoIncConstraint 3 pressHardeningFeatureMap := rfl

/-- Shape-constrained ridge regression SIP for the press-hardening process. -/
noncomputable def pressHardeningSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 4)) (yData : Fin n → ℝ) :
    Optimization.SemiInfiniteProgram
      (EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg))
      (Fin 3 × EuclideanSpace ℝ (Fin 4)) :=
  shapeConstrainedSIP pressHardeningParamBox (unitCube 4) xData yData
    pressHardeningFeatureMap pressHardeningLam pressHardeningConstraints
theorem pressHardeningSIP_def {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 4)) (yData : Fin n → ℝ) :
    pressHardeningSIP xData yData =
      shapeConstrainedSIP pressHardeningParamBox (unitCube 4) xData yData
        pressHardeningFeatureMap pressHardeningLam pressHardeningConstraints := rfl
@[simp, grind =] theorem pressHardeningSIP_obj {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 4)) (yData : Fin n → ℝ) :
    (pressHardeningSIP xData yData).obj =
      ridgeObj xData yData pressHardeningFeatureMap pressHardeningLam := rfl

/-- Explicit Slater strict-feasibility witness realizing $p(x) = x_0 - x_1 + x_3$. -/
noncomputable def pressHardeningStrictWitness :
    EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg) :=
  EuclideanSpace.single ⟨Pi.single 0 1, single_mem_anisotropicMonomials (by decide)⟩ (1 : ℝ) +
  EuclideanSpace.single ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩ (-1 : ℝ) +
  EuclideanSpace.single ⟨Pi.single 3 1, single_mem_anisotropicMonomials (by decide)⟩ (1 : ℝ)
theorem pressHardeningStrictWitness_def :
    pressHardeningStrictWitness =
      EuclideanSpace.single ⟨Pi.single 0 1, single_mem_anisotropicMonomials (by decide)⟩ (1 : ℝ) +
      EuclideanSpace.single ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩ (-1 : ℝ) +
      EuclideanSpace.single ⟨Pi.single 3 1, single_mem_anisotropicMonomials (by decide)⟩ (1 : ℝ) :=
  rfl
@[grind =] theorem linearModel_pressHardeningStrictWitness (x : EuclideanSpace ℝ (Fin 4)) :
    linearModel pressHardeningStrictWitness pressHardeningFeatureMap x = x 0 - x 1 + x 3 := by
  rw [pressHardeningStrictWitness_def, pressHardeningFeatureMap_def, linearModel_apply]
  simp only [inner_add_left, inner_single_anisotropicFeatureMap, evalMonomial_single_one]; ring

/-- Slater strict feasibility of `pressHardeningStrictWitness` for `pressHardeningSIP`. -/
theorem isStrictlyFeasible_pressHardeningSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 4)) (yData : Fin n → ℝ) :
    IsStrictlyFeasible (pressHardeningSIP xData yData) pressHardeningStrictWitness := by
  rw [pressHardeningSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff]
  refine ⟨?_, fun i x _ ↦ ?_⟩
  · rw [pressHardeningParamBox_def, pressHardeningStrictWitness_def]
    refine symmParamBox_mono (B₁ := |(1 : ℝ)| + |(-1 : ℝ)| + |(1 : ℝ)|) (by norm_num) ?_
    exact add_mem_symmParamBox
      (add_mem_symmParamBox (single_mem_symmParamBox _ _) (single_mem_symmParamBox _ _))
      (single_mem_symmParamBox _ _)
  · match i with
    | 0 => simp only [pressHardeningConstraints_zero, monoIncConstraint_apply,
             pressHardeningFeatureMap_def, pressHardeningStrictWitness_def, inner_add_left,
             inner_single_partialDeriv, fderiv_evalMonomial_single_one_single]; norm_num
    | 1 => simp only [pressHardeningConstraints_one, monoDecConstraint_apply,
             pressHardeningFeatureMap_def, pressHardeningStrictWitness_def, inner_add_left,
             inner_single_partialDeriv, fderiv_evalMonomial_single_one_single]; norm_num
    | 2 => simp only [pressHardeningConstraints_two, monoIncConstraint_apply,
             pressHardeningFeatureMap_def, pressHardeningStrictWitness_def, inner_add_left,
             inner_single_partialDeriv, fderiv_evalMonomial_single_one_single]; norm_num

private lemma pressHardening_cont_prod (i : Fin 3) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg) ×
          EuclideanSpace ℝ (Fin 4) ↦ pressHardeningConstraints i p.1 p.2)
      (pressHardeningParamBox ×ˢ unitCube 4) := by
  have hφ : ContDiff ℝ 1 pressHardeningFeatureMap :=
    (contDiff_anisotropicFeatureMap pressHardeningDeg).of_le le_top
  fin_cases i <;> dsimp [pressHardeningConstraints]
  · exact continuousOn_monoIncConstraint_prod 0 hφ
  · exact continuousOn_monoDecConstraint_prod 1 hφ
  · exact continuousOn_monoIncConstraint_prod 3 hφ

private lemma pressHardening_conv (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    ConvexOn ℝ pressHardeningParamBox (fun w ↦ pressHardeningConstraints i w x) := by
  have hW : Convex ℝ pressHardeningParamBox := convex_symmParamBox _ _
  match i with
  | 0 => rw [pressHardeningConstraints_zero, monoIncConstraint_eq_affineParamConstraint]
         exact convexOn_affineParamConstraint hW _ _ x
  | 1 => rw [pressHardeningConstraints_one, monoDecConstraint_eq_affineParamConstraint]
         exact convexOn_affineParamConstraint hW _ _ x
  | 2 => rw [pressHardeningConstraints_two, monoIncConstraint_eq_affineParamConstraint]
         exact convexOn_affineParamConstraint hW _ _ x

/-- Every feasible parameter `w` of `pressHardeningSIP` induces a regression model satisfying all
three qualitative monotonicity properties on `unitCube 4`. -/
theorem pressHardeningSIP_shape_of_feasible {n : ℕ}
    {xData : Fin n → EuclideanSpace ℝ (Fin 4)} {yData : Fin n → ℝ}
    {w : EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg)}
    (hw : w ∈ (pressHardeningSIP xData yData).feasibleSet) :
    IsCoordMonoIncOn 0 (linearModel w pressHardeningFeatureMap) (unitCube 4) ∧
      IsCoordMonoDecOn 1 (linearModel w pressHardeningFeatureMap) (unitCube 4) ∧
      IsCoordMonoIncOn 3 (linearModel w pressHardeningFeatureMap) (unitCube 4) := by
  rw [pressHardeningSIP_def, mem_feasibleSet_shapeConstrainedSIP_iff] at hw
  have hdiff : Differentiable ℝ pressHardeningFeatureMap :=
    (contDiff_anisotropicFeatureMap pressHardeningDeg).differentiable (by simp)
  exact ⟨isCoordMonoIncOn_linearModel_of_constraint 0 w (convex_unitCube 4) hdiff (hw.2 0),
    isCoordMonoDecOn_linearModel_of_constraint 1 w (convex_unitCube 4) hdiff (hw.2 1),
    isCoordMonoIncOn_linearModel_of_constraint 3 w (convex_unitCube 4) hdiff (hw.2 2)⟩

/-- Unique global optimality and certified coordinate monotonicity on `unitCube 4` for
`pressHardeningSIP`. -/
theorem existsUnique_isOptimal_pressHardeningSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 4)) (yData : Fin n → ℝ) :
    (∃! wStar, (pressHardeningSIP xData yData).IsOptimal wStar) ∧
      ∀ wStar, (pressHardeningSIP xData yData).IsOptimal wStar →
        IsCoordMonoIncOn 0 (linearModel wStar pressHardeningFeatureMap) (unitCube 4) ∧
          IsCoordMonoDecOn 1 (linearModel wStar pressHardeningFeatureMap) (unitCube 4) ∧
          IsCoordMonoIncOn 3 (linearModel wStar pressHardeningFeatureMap) (unitCube 4) := by
  have hstrict := isStrictlyFeasible_pressHardeningSIP xData yData
  rw [pressHardeningSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff] at hstrict
  refine ⟨existsUnique_isOptimal_shapeConstrainedSIP xData yData pressHardeningFeatureMap
    (isCompact_symmParamBox _ _) (convex_symmParamBox _ _) pressHardeningLam_pos
    (fun i x hx ↦ (pressHardening_cont_prod i).comp
      (continuous_id.prodMk continuous_const).continuousOn fun w hw ↦ ⟨hw, hx⟩)
    (fun i x _ ↦ pressHardening_conv i x)
    ⟨pressHardeningStrictWitness, hstrict.1, fun i x hx ↦ (hstrict.2 i x hx).le⟩,
    fun wStar hwStar ↦ pressHardeningSIP_shape_of_feasible hwStar.1⟩

/-- Adaptive finite-discretization guarantee for press hardening at precision `pressHardeningDelta`,
yielding a finite subset `S ⊆ unitCube 4` whose tightened SIP has a unique optimal solution `wHat`
that is globally shape-compliant on `unitCube 4` and `pressHardeningDelta`-optimal. -/
theorem pressHardening_approx_optimal_discretization {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 4)) (yData : Fin n → ℝ) :
    ∃ (τ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 4)))
        (wHat : EuclideanSpace ℝ ↥(anisotropicMonomials pressHardeningDeg)),
      0 < τ ∧ (↑S : Set (EuclideanSpace ℝ (Fin 4))) ⊆ unitCube 4 ∧
      (∀ w, (shapeConstrainedSIP pressHardeningParamBox (↑S) xData yData
        pressHardeningFeatureMap pressHardeningLam
        (tightenShapeConstraint τ pressHardeningConstraints)).IsOptimal w ↔ w = wHat) ∧
      wHat ∈ (pressHardeningSIP xData yData).feasibleSet ∧
      (IsCoordMonoIncOn 0 (linearModel wHat pressHardeningFeatureMap) (unitCube 4) ∧
        IsCoordMonoDecOn 1 (linearModel wHat pressHardeningFeatureMap) (unitCube 4) ∧
        IsCoordMonoIncOn 3 (linearModel wHat pressHardeningFeatureMap) (unitCube 4)) ∧
      ∀ w ∈ (pressHardeningSIP xData yData).feasibleSet,
        ridgeObj xData yData pressHardeningFeatureMap pressHardeningLam wHat ≤
          ridgeObj xData yData pressHardeningFeatureMap pressHardeningLam w +
            pressHardeningDelta := by
  have hstrict := isStrictlyFeasible_pressHardeningSIP xData yData
  rw [pressHardeningSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff] at hstrict
  obtain ⟨τ, S, wHat, hτ, hS, huniq, hfeas, hopt⟩ :=
    exists_finite_tightened_feasible_approx_optimal xData yData pressHardeningFeatureMap
      (isCompact_symmParamBox _ _) (convex_symmParamBox _ _)
      (isCompact_unitCube 4) (nonempty_unitCube 4) pressHardeningLam_pos
      pressHardening_cont_prod (fun i x _ ↦ pressHardening_conv i x)
      ⟨pressHardeningStrictWitness, hstrict.1, hstrict.2⟩ pressHardeningDelta_pos
  exact ⟨τ, S, wHat, hτ, hS, huniq, hfeas, pressHardeningSIP_shape_of_feasible hfeas, hopt⟩

end PressHardening

/-! ### 4. Brushing Application -/

section Brushing

/-- Per-axis polynomial degree bounds `(1, 5, 2, 2, 2)` for `(Dia, t_c, n_b, n_w, a_e)` in
brushing. -/
def brushingDeg : Fin 5 → ℕ := ![1, 5, 2, 2, 2]
theorem brushingDeg_def : brushingDeg = ![1, 5, 2, 2, 2] := rfl
@[simp, grind =]
theorem brushingDeg_apply (j : Fin 5) : brushingDeg j = (![1, 5, 2, 2, 2] : Fin 5 → ℕ) j := rfl

/-- Exact dimension `136` of the brushing anisotropic polynomial basis. -/
theorem card_anisotropicMonomials_brushingDeg : (anisotropicMonomials brushingDeg).card = 136 :=
  card_brushingMonomials

/-- Anisotropic polynomial feature map for brushing on `EuclideanSpace ℝ (Fin 5)`. -/
noncomputable def brushingFeatureMap :
    EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg) :=
  anisotropicFeatureMap brushingDeg
theorem brushingFeatureMap_def : brushingFeatureMap = anisotropicFeatureMap brushingDeg := rfl
@[simp, grind =]
theorem brushingFeatureMap_apply (x : EuclideanSpace ℝ (Fin 5))
    (α : ↥(anisotropicMonomials brushingDeg)) :
    brushingFeatureMap x α = evalMonomial α.1 x := anisotropicFeatureMap_apply brushingDeg x α

/-- Parameter box `[-10^5, 10^5]^{136}` for brushing. -/
def brushingParamBox : Set (EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg)) :=
  symmParamBox ↥(anisotropicMonomials brushingDeg) (10 ^ 5)
theorem brushingParamBox_def :
    brushingParamBox = symmParamBox ↥(anisotropicMonomials brushingDeg) (10 ^ 5) := rfl
@[simp, grind =]
theorem mem_brushingParamBox_iff {w : EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg)} :
    w ∈ brushingParamBox ↔
      ∀ α : ↥(anisotropicMonomials brushingDeg), w α ∈ Set.Icc (-(10 ^ 5 : ℝ)) (10 ^ 5) := Iff.rfl

/-- Ridge regularization parameter `λ = 0.01` for brushing. -/
noncomputable def brushingLam : ℝ := 1 / 100
theorem brushingLam_def : brushingLam = 1 / 100 := rfl
theorem brushingLam_pos : 0 < brushingLam := by norm_num [brushingLam_def]

/-- Target optimality precision `δ = 0.0001` for brushing. -/
noncomputable def brushingDelta : ℝ := 1 / 10000
theorem brushingDelta_def : brushingDelta = 1 / 10000 := rfl
theorem brushingDelta_pos : 0 < brushingDelta := by norm_num [brushingDelta_def]

/-- Shape-constrained ridge regression SIP for the brushing process over any constraint index type
`I` of affine-in-parameters shape constraints `affineParamConstraint (ψ i) (c i)`. -/
noncomputable def brushingAffineSIP {n : ℕ} {I : Type*}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    (ψ : I → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg))
    (c : I → EuclideanSpace ℝ (Fin 5) → ℝ) :
    Optimization.SemiInfiniteProgram
      (EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg)) (I × EuclideanSpace ℝ (Fin 5)) :=
  shapeConstrainedSIP brushingParamBox (unitCube 5) xData yData brushingFeatureMap brushingLam
    (fun i ↦ affineParamConstraint (ψ i) (c i))

theorem brushingAffineSIP_def {n : ℕ} {I : Type*}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    (ψ : I → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg))
    (c : I → EuclideanSpace ℝ (Fin 5) → ℝ) :
    brushingAffineSIP xData yData ψ c =
      shapeConstrainedSIP brushingParamBox (unitCube 5) xData yData brushingFeatureMap brushingLam
        (fun i ↦ affineParamConstraint (ψ i) (c i)) := rfl

@[simp, grind =]
theorem brushingAffineSIP_obj {n : ℕ} {I : Type*}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    (ψ : I → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg))
    (c : I → EuclideanSpace ℝ (Fin 5) → ℝ) :
    (brushingAffineSIP xData yData ψ c).obj =
      ridgeObj xData yData brushingFeatureMap brushingLam := rfl

/-- Unique global optimal solution for `brushingAffineSIP` whenever the affine shape constraint
family is feasible on `unitCube 5`. -/
theorem existsUnique_isOptimal_brushingAffineSIP {n : ℕ} {I : Type*}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    (ψ : I → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg))
    (c : I → EuclideanSpace ℝ (Fin 5) → ℝ)
    (hfeas : ∃ w ∈ brushingParamBox,
      ∀ i : I, ∀ x ∈ unitCube 5, affineParamConstraint (ψ i) (c i) w x ≤ 0) :
    ∃! wStar, (brushingAffineSIP xData yData ψ c).IsOptimal wStar :=
  existsUnique_isOptimal_affineShapeSIP xData yData brushingFeatureMap ψ c
    (isCompact_symmParamBox _ _) (convex_symmParamBox _ _) brushingLam_pos hfeas

/-- Adaptive `brushingDelta`-optimal finite-discretization guarantee for `brushingAffineSIP` under
finite `I`, continuity of `ψ i` and `c i` on `unitCube 5`, and Slater strict feasibility. -/
theorem brushing_approx_optimal_discretization {n : ℕ} {I : Type*} [Finite I]
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ)
    (ψ : I → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg))
    (c : I → EuclideanSpace ℝ (Fin 5) → ℝ)
    (hψ : ∀ i : I, ContinuousOn (ψ i) (unitCube 5))
    (hc : ∀ i : I, ContinuousOn (c i) (unitCube 5))
    (hstrict : ∃ wStrict, IsStrictlyFeasible (brushingAffineSIP xData yData ψ c) wStrict) :
    ∃ (τ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 5)))
        (wHat : EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg)),
      0 < τ ∧ (↑S : Set (EuclideanSpace ℝ (Fin 5))) ⊆ unitCube 5 ∧
      (∀ w, (shapeConstrainedSIP brushingParamBox (↑S) xData yData brushingFeatureMap brushingLam
        (tightenShapeConstraint τ (fun i ↦ affineParamConstraint (ψ i) (c i)))).IsOptimal w ↔
          w = wHat) ∧
      wHat ∈ (brushingAffineSIP xData yData ψ c).feasibleSet ∧
      ∀ w ∈ (brushingAffineSIP xData yData ψ c).feasibleSet,
        ridgeObj xData yData brushingFeatureMap brushingLam wHat ≤
          ridgeObj xData yData brushingFeatureMap brushingLam w + brushingDelta := by
  obtain ⟨wStrict, hwStrict⟩ := hstrict
  rw [brushingAffineSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff] at hwStrict
  exact exists_finite_tightened_feasible_approx_optimal xData yData brushingFeatureMap
    (isCompact_symmParamBox _ _) (convex_symmParamBox _ _)
    (isCompact_unitCube 5) (nonempty_unitCube 5) brushingLam_pos
    (fun i ↦ continuousOn_affineParamConstraint_prod (hψ i) (hc i))
    (fun i x _ ↦ convexOn_affineParamConstraint (convex_symmParamBox _ _) (ψ i) (c i) x)
    ⟨wStrict, hwStrict.1, hwStrict.2⟩ brushingDelta_pos

/-- Representative `10`-constraint linear-functional family on the brushing carrier, combining range
bounds (`[0, 1]`), monotonicity along axes `0, 1, 2, 4`, and convexity along axes `1, 2, 3, 4`
(providing a concrete non-vacuity instance on the brushing carrier, as the numerical constants of
Link et al. (2022) are cited externally rather than printed in the source text). -/
noncomputable def brushingTenPsi :
    Fin 10 → EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg)
  | 0 => fun x ↦ -brushingFeatureMap x
  | 1 => brushingFeatureMap
  | 2 => fun x ↦ -partialDeriv 0 brushingFeatureMap x
  | 3 => partialDeriv 1 brushingFeatureMap
  | 4 => fun x ↦ -partialDeriv2 1 brushingFeatureMap x
  | 5 => fun x ↦ -partialDeriv 2 brushingFeatureMap x
  | 6 => fun x ↦ -partialDeriv2 2 brushingFeatureMap x
  | 7 => fun x ↦ -partialDeriv2 3 brushingFeatureMap x
  | 8 => partialDeriv 4 brushingFeatureMap
  | 9 => fun x ↦ -partialDeriv2 4 brushingFeatureMap x

theorem brushingTenPsi_def (i : Fin 10) :
    brushingTenPsi i = match i with
      | 0 => fun x ↦ -brushingFeatureMap x | 1 => brushingFeatureMap
      | 2 => fun x ↦ -partialDeriv 0 brushingFeatureMap x | 3 => partialDeriv 1 brushingFeatureMap
      | 4 => fun x ↦ -partialDeriv2 1 brushingFeatureMap x
      | 5 => fun x ↦ -partialDeriv 2 brushingFeatureMap x
      | 6 => fun x ↦ -partialDeriv2 2 brushingFeatureMap x
      | 7 => fun x ↦ -partialDeriv2 3 brushingFeatureMap x
      | 8 => partialDeriv 4 brushingFeatureMap
      | 9 => fun x ↦ -partialDeriv2 4 brushingFeatureMap x := rfl

/-- Offset terms accompanying `brushingTenPsi` (`-1` at index `1` for upper bound `1`, else `0`). -/
def brushingTenOffset (i : Fin 10) (_ : EuclideanSpace ℝ (Fin 5)) : ℝ := if i = 1 then -1 else 0
theorem brushingTenOffset_def (i : Fin 10) :
    brushingTenOffset i = fun _ ↦ if i = 1 then -1 else 0 := rfl
@[simp, grind =]
theorem brushingTenOffset_apply (i : Fin 10) (x : EuclideanSpace ℝ (Fin 5)) :
    brushingTenOffset i x = if i = 1 then -1 else 0 := rfl

/-- Explicit Slater strict-feasibility witness on the brushing carrier realizing
$p(x) = \tfrac{1}{4} + \tfrac{x_0}{20} - \tfrac{x_1}{10} + \tfrac{x_1^2}{40} + \tfrac{x_2}{20}
+ \tfrac{x_2^2}{40} + \tfrac{x_3^2}{40} - \tfrac{x_4}{10} + \tfrac{x_4^2}{40}$. -/
noncomputable def brushingStrictWitness :
    EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg) :=
  let s := EuclideanSpace.single (𝕜 := ℝ) (ι := ↥(anisotropicMonomials brushingDeg))
  s ⟨0, zero_mem_anisotropicMonomials brushingDeg⟩ (1 / 4) +
  s ⟨Pi.single 0 1, single_mem_anisotropicMonomials (by decide)⟩ (1 / 20) +
  s ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩ (-1 / 10) +
  s ⟨Pi.single 1 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 40) +
  s ⟨Pi.single 2 1, single_mem_anisotropicMonomials (by decide)⟩ (1 / 20) +
  s ⟨Pi.single 2 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 40) +
  s ⟨Pi.single 3 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 40) +
  s ⟨Pi.single 4 1, single_mem_anisotropicMonomials (by decide)⟩ (-1 / 10) +
  s ⟨Pi.single 4 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 40)

theorem brushingStrictWitness_def :
    brushingStrictWitness =
      let s := EuclideanSpace.single (𝕜 := ℝ) (ι := ↥(anisotropicMonomials brushingDeg))
      s ⟨0, zero_mem_anisotropicMonomials brushingDeg⟩ (1 / 4) +
      s ⟨Pi.single 0 1, single_mem_anisotropicMonomials (by decide)⟩ (1 / 20) +
      s ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩ (-1 / 10) +
      s ⟨Pi.single 1 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 40) +
      s ⟨Pi.single 2 1, single_mem_anisotropicMonomials (by decide)⟩ (1 / 20) +
      s ⟨Pi.single 2 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 40) +
      s ⟨Pi.single 3 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 40) +
      s ⟨Pi.single 4 1, single_mem_anisotropicMonomials (by decide)⟩ (-1 / 10) +
      s ⟨Pi.single 4 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 40) := rfl

@[grind =]
theorem linearModel_brushingStrictWitness (x : EuclideanSpace ℝ (Fin 5)) :
    linearModel brushingStrictWitness brushingFeatureMap x =
      1 / 4 + x 0 / 20 - x 1 / 10 + (x 1) ^ 2 / 40 + x 2 / 20 + (x 2) ^ 2 / 40 +
        (x 3) ^ 2 / 40 - x 4 / 10 + (x 4) ^ 2 / 40 := by
  rw [brushingStrictWitness_def, brushingFeatureMap_def, linearModel_apply]
  simp only [inner_add_left, inner_single_anisotropicFeatureMap, evalMonomial_zero,
    evalMonomial_single_one, evalMonomial_single_two]; ring

private lemma brushingStrictWitness_deriv1 (j : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ brushingStrictWitness (partialDeriv j brushingFeatureMap x) =
      (if 0 = j then 1 / 20 else 0) - (if 1 = j then 1 / 10 else 0) +
      (if 1 = j then x 1 / 20 else 0) + (if 2 = j then 1 / 20 else 0) +
      (if 2 = j then x 2 / 20 else 0) + (if 3 = j then x 3 / 20 else 0) -
      (if 4 = j then 1 / 10 else 0) + (if 4 = j then x 4 / 20 else 0) := by
  rw [brushingStrictWitness_def, brushingFeatureMap_def]
  simp only [inner_add_left, inner_single_partialDeriv, fderiv_evalMonomial_zero_single,
    fderiv_evalMonomial_single_one_single, fderiv_evalMonomial_single_two_single]
  fin_cases j <;> norm_num <;> ring

private lemma brushingStrictWitness_deriv2 (j : Fin 5) (x : EuclideanSpace ℝ (Fin 5)) :
    inner ℝ brushingStrictWitness (partialDeriv2 j brushingFeatureMap x) =
      if 1 = j ∨ 2 = j ∨ 3 = j ∨ 4 = j then 1 / 20 else 0 := by
  rw [brushingStrictWitness_def, brushingFeatureMap_def]
  simp only [inner_add_left, inner_single_partialDeriv2, second_fderiv_evalMonomial_zero_single,
    second_fderiv_evalMonomial_single_one_single, second_fderiv_evalMonomial_single_two_single]
  fin_cases j <;> norm_num

/-- Non-vacuous Slater strict feasibility of `brushingStrictWitness` on the `10`-constraint
brushing SIP instance (`brushingParamBox`, `unitCube 5`, `brushingFeatureMap`). -/
theorem isStrictlyFeasible_brushingTenConstraintSIP {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    IsStrictlyFeasible (brushingAffineSIP xData yData brushingTenPsi brushingTenOffset)
      brushingStrictWitness := by
  rw [brushingAffineSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff]
  refine ⟨?_, fun i x hx ↦ ?_⟩
  · rw [brushingParamBox_def, brushingStrictWitness_def]; dsimp only
    refine symmParamBox_mono
      (B₁ := |(1 / 4 : ℝ)| + |(1 / 20 : ℝ)| + |(-1 / 10 : ℝ)| + |(1 / 40 : ℝ)| +
        |(1 / 20 : ℝ)| + |(1 / 40 : ℝ)| + |(1 / 40 : ℝ)| + |(-1 / 10 : ℝ)| + |(1 / 40 : ℝ)|)
      (by norm_num) ?_
    exact add_single_mem_symmParamBox (add_single_mem_symmParamBox (add_single_mem_symmParamBox
      (add_single_mem_symmParamBox (add_single_mem_symmParamBox (add_single_mem_symmParamBox
        (add_single_mem_symmParamBox (add_single_mem_symmParamBox
          (single_mem_symmParamBox _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _) _ _
  · rcases mem_unitCube_iff.mp hx 0 with ⟨hx0a, hx0b⟩
    rcases mem_unitCube_iff.mp hx 1 with ⟨hx1a, hx1b⟩
    rcases mem_unitCube_iff.mp hx 2 with ⟨hx2a, hx2b⟩
    rcases mem_unitCube_iff.mp hx 3 with ⟨hx3a, hx3b⟩
    rcases mem_unitCube_iff.mp hx 4 with ⟨hx4a, hx4b⟩
    have hsq : (x 1) ^ 2 ≤ 1 ∧ (x 2) ^ 2 ≤ 1 ∧ (x 3) ^ 2 ≤ 1 ∧ (x 4) ^ 2 ≤ 1 :=
      ⟨pow_le_one₀ hx1a hx1b, pow_le_one₀ hx2a hx2b, pow_le_one₀ hx3a hx3b, pow_le_one₀ hx4a hx4b⟩
    rw [affineParamConstraint_apply, brushingTenOffset_apply]
    match i with
    | 0 => dsimp only [brushingTenPsi]; rw [inner_neg_right, ← linearModel_apply,
             linearModel_brushingStrictWitness]
           norm_num; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3), sq_nonneg (x 4)]
    | 1 => dsimp only [brushingTenPsi]; rw [← linearModel_apply, linearModel_brushingStrictWitness]
           norm_num; linarith
    | 2 => dsimp only [brushingTenPsi]; rw [inner_neg_right, brushingStrictWitness_deriv1]; norm_num
    | 3 => dsimp only [brushingTenPsi]; rw [brushingStrictWitness_deriv1]; norm_num; linarith
    | 4 => dsimp only [brushingTenPsi]; rw [inner_neg_right, brushingStrictWitness_deriv2]; norm_num
    | 5 => dsimp only [brushingTenPsi]; rw [inner_neg_right, brushingStrictWitness_deriv1]
           norm_num; linarith
    | 6 => dsimp only [brushingTenPsi]; rw [inner_neg_right, brushingStrictWitness_deriv2]; norm_num
    | 7 => dsimp only [brushingTenPsi]; rw [inner_neg_right, brushingStrictWitness_deriv2]; norm_num
    | 8 => dsimp only [brushingTenPsi]; rw [brushingStrictWitness_deriv1]; norm_num; linarith
    | 9 => dsimp only [brushingTenPsi]; rw [inner_neg_right, brushingStrictWitness_deriv2]
           norm_num

/-- Non-vacuous joint instantiation of `existsUnique_isOptimal_brushingAffineSIP` and
`brushing_approx_optimal_discretization` on the `10`-constraint brushing SIP. -/
theorem brushingTenConstraintSIP_optimal_and_discretization {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 5)) (yData : Fin n → ℝ) :
    (∃! wStar, (brushingAffineSIP xData yData brushingTenPsi brushingTenOffset).IsOptimal wStar) ∧
    ∃ (τ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 5)))
        (wHat : EuclideanSpace ℝ ↥(anisotropicMonomials brushingDeg)),
      0 < τ ∧ (↑S : Set (EuclideanSpace ℝ (Fin 5))) ⊆ unitCube 5 ∧
      (∀ w, (shapeConstrainedSIP brushingParamBox (↑S) xData yData brushingFeatureMap brushingLam
        (tightenShapeConstraint τ
          (fun i ↦ affineParamConstraint (brushingTenPsi i) (brushingTenOffset i)))).IsOptimal w ↔
            w = wHat) ∧
      wHat ∈ (brushingAffineSIP xData yData brushingTenPsi brushingTenOffset).feasibleSet ∧
      ∀ w ∈ (brushingAffineSIP xData yData brushingTenPsi brushingTenOffset).feasibleSet,
        ridgeObj xData yData brushingFeatureMap brushingLam wHat ≤
          ridgeObj xData yData brushingFeatureMap brushingLam w + brushingDelta := by
  have hstrict := isStrictlyFeasible_brushingTenConstraintSIP xData yData
  have hstrict' := hstrict
  rw [brushingAffineSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff] at hstrict'
  have hφ : ContDiff ℝ ⊤ brushingFeatureMap := contDiff_anisotropicFeatureMap brushingDeg
  have hψ : ∀ i : Fin 10, ContinuousOn (brushingTenPsi i) (unitCube 5) := fun i ↦ by
    fin_cases i <;> dsimp only [brushingTenPsi] <;> first
      | exact hφ.continuous.neg.continuousOn
      | exact hφ.continuous.continuousOn
      | exact (continuous_partialDeriv _ (hφ.of_le le_top)).neg.continuousOn
      | exact (continuous_partialDeriv _ (hφ.of_le le_top)).continuousOn
      | exact (continuous_partialDeriv2 _ (hφ.of_le le_top)).neg.continuousOn
  refine ⟨existsUnique_isOptimal_brushingAffineSIP xData yData brushingTenPsi brushingTenOffset
      ⟨brushingStrictWitness, hstrict'.1, fun i x hx ↦ (hstrict'.2 i x hx).le⟩,
    brushing_approx_optimal_discretization xData yData brushingTenPsi brushingTenOffset hψ
      (fun _ ↦ continuousOn_const) ⟨brushingStrictWitness, hstrict⟩⟩

end Brushing

/-! ### 5. Milling Application and ISI $\mu$-Constraint Removal -/

section Milling

/-- The three aluminum alloys studied in the milling quality-prediction experiments. -/
inductive MillingAlloy : Type | aw5754 | aw6082 | aw7075 deriving DecidableEq, Repr

/-- The two milling target quantities: cutting force `fc` ($F_c$) and surface roughness `ra`
($R_a$). -/
inductive MillingOutput : Type | fc | ra deriving DecidableEq, Repr

/-- Per-axis polynomial degree bounds `(3, 2, 3)` for `(μ, v_c, f_z)` in milling. -/
def millingDeg : Fin 3 → ℕ := ![3, 2, 3]
theorem millingDeg_def : millingDeg = ![3, 2, 3] := rfl
@[simp, grind =] theorem millingDeg_apply (j : Fin 3) : millingDeg j = (![3, 2, 3] : Fin 3 → ℕ) j :=
  rfl

/-- Exact dimension `19` of the anisotropic `(3, 2, 3)` milling polynomial basis (contrasting with
the isotropic degree-`3` count `20` from `card_isotropicDegreeThreeMonomials`). -/
theorem card_anisotropicMonomials_millingDeg : (anisotropicMonomials millingDeg).card = 19 :=
  card_millingMonomials

/-- Anisotropic polynomial feature map for milling on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def millingFeatureMap :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) :=
  anisotropicFeatureMap millingDeg
theorem millingFeatureMap_def : millingFeatureMap = anisotropicFeatureMap millingDeg := rfl
@[simp, grind =]
theorem millingFeatureMap_apply (x : EuclideanSpace ℝ (Fin 3))
    (α : ↥(anisotropicMonomials millingDeg)) :
    millingFeatureMap x α = evalMonomial α.1 x := anisotropicFeatureMap_apply millingDeg x α

/-- Parameter box `[-10^5, 10^5]^{19}` indexed over `↥(anisotropicMonomials millingDeg)`. -/
def millingParamBox : Set (EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg)) :=
  symmParamBox ↥(anisotropicMonomials millingDeg) (10 ^ 5)
theorem millingParamBox_def :
    millingParamBox = symmParamBox ↥(anisotropicMonomials millingDeg) (10 ^ 5) := rfl
@[simp, grind =]
theorem mem_millingParamBox_iff {w : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg)} :
    w ∈ millingParamBox ↔
      ∀ α : ↥(anisotropicMonomials millingDeg), w α ∈ Set.Icc (-(10 ^ 5 : ℝ)) (10 ^ 5) := Iff.rfl

/-- Ridge regularization parameter `λ = 0.00001` for all milling models. -/
noncomputable def millingLam : ℝ := 1 / 100000
theorem millingLam_def : millingLam = 1 / 100000 := rfl
theorem millingLam_pos : 0 < millingLam := by norm_num [millingLam_def]

/-- Target optimality precision `δ` for milling: `1` for `F_c` and `0.0001` for `R_a`. -/
noncomputable def millingDelta : MillingOutput → ℝ | .fc => 1 | .ra => 1 / 10000
theorem millingDelta_def (output : MillingOutput) :
    millingDelta output = match output with | .fc => 1 | .ra => 1 / 10000 := rfl
@[simp, grind =] theorem millingDelta_apply_fc : millingDelta .fc = 1 := rfl
@[simp, grind =] theorem millingDelta_apply_ra : millingDelta .ra = 1 / 10000 := rfl
theorem millingDelta_pos (output : MillingOutput) : 0 < millingDelta output := by
  cases output <;> norm_num

/-- Output upper-bound thresholds for milling: `180` for `F_c` and `6` for `R_a`. -/
noncomputable def millingUpperBound : MillingOutput → ℝ | .fc => 180 | .ra => 6
theorem millingUpperBound_def (output : MillingOutput) :
    millingUpperBound output = match output with | .fc => 180 | .ra => 6 := rfl
@[simp, grind =] theorem millingUpperBound_apply_fc : millingUpperBound .fc = 180 := rfl
@[simp, grind =] theorem millingUpperBound_apply_ra : millingUpperBound .ra = 6 := rfl

/-- Exact shape-constraint counts across the six `(alloy, output)` milling tasks (`6, 7, 7` for
`F_c` and `6, 5, 7` for `R_a`). -/
def millingConstraintCount : MillingAlloy → MillingOutput → ℕ
  | .aw5754, .fc => 6 | .aw6082, .fc => 7 | .aw7075, .fc => 7
  | .aw5754, .ra => 6 | .aw6082, .ra => 5 | .aw7075, .ra => 7
theorem millingConstraintCount_def (alloy : MillingAlloy) (output : MillingOutput) :
    millingConstraintCount alloy output =
      match alloy, output with
      | .aw5754, .fc => 6 | .aw6082, .fc => 7 | .aw7075, .fc => 7
      | .aw5754, .ra => 6 | .aw6082, .ra => 5 | .aw7075, .ra => 7 := rfl
@[simp, grind =]
theorem millingConstraintCount_apply (alloy : MillingAlloy) (output : MillingOutput) :
    millingConstraintCount alloy output =
      (match alloy, output with
      | .aw5754, .fc => 6 | .aw6082, .fc => 7 | .aw7075, .fc => 7
      | .aw5754, .ra => 6 | .aw6082, .ra => 5 | .aw7075, .ra => 7) := rfl

/-- Shape constraint families for each of the six `(alloy, output)` milling tasks on `(μ, v_c, f_z)`
(`j = 0, 1, 2`). -/
noncomputable def millingConstraints (alloy : MillingAlloy) (output : MillingOutput) :
    Fin (millingConstraintCount alloy output) →
      EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) → EuclideanSpace ℝ (Fin 3) → ℝ :=
  let lb := lowerBoundConstraint 0 millingFeatureMap
  let ub180 := upperBoundConstraint 180 millingFeatureMap
  let ub6 := upperBoundConstraint 6 millingFeatureMap
  let md1 := monoDecConstraint 1 millingFeatureMap
  let mi2 := monoIncConstraint 2 millingFeatureMap
  let cv := fun j : Fin 3 ↦ coordConvexConstraint j millingFeatureMap
  match alloy, output with
  | .aw5754, .fc => ![lb, ub180, md1, cv 0, cv 1, cv 2]
  | .aw6082, .fc => ![lb, ub180, md1, cv 0, cv 1, cv 2, mi2]
  | .aw7075, .fc => ![lb, ub180, md1, cv 0, cv 1, cv 2, mi2]
  | .aw5754, .ra => ![lb, ub6, cv 0, cv 1, cv 2, mi2]
  | .aw6082, .ra => ![lb, ub6, cv 0, cv 1, cv 2]
  | .aw7075, .ra => ![lb, ub6, cv 0, cv 1, cv 2, mi2, md1]

theorem millingConstraints_def (alloy : MillingAlloy) (output : MillingOutput) :
    millingConstraints alloy output =
      let lb := lowerBoundConstraint 0 millingFeatureMap
      let ub180 := upperBoundConstraint 180 millingFeatureMap
      let ub6 := upperBoundConstraint 6 millingFeatureMap
      let md1 := monoDecConstraint 1 millingFeatureMap
      let mi2 := monoIncConstraint 2 millingFeatureMap
      let cv := fun j : Fin 3 ↦ coordConvexConstraint j millingFeatureMap
      match alloy, output with
      | .aw5754, .fc => ![lb, ub180, md1, cv 0, cv 1, cv 2]
      | .aw6082, .fc => ![lb, ub180, md1, cv 0, cv 1, cv 2, mi2]
      | .aw7075, .fc => ![lb, ub180, md1, cv 0, cv 1, cv 2, mi2]
      | .aw5754, .ra => ![lb, ub6, cv 0, cv 1, cv 2, mi2]
      | .aw6082, .ra => ![lb, ub6, cv 0, cv 1, cv 2]
      | .aw7075, .ra => ![lb, ub6, cv 0, cv 1, cv 2, mi2, md1] := rfl

/-- Shape-constrained ridge regression SIP for a `(alloy, output)` milling task. -/
noncomputable def millingSIP (alloy : MillingAlloy) (output : MillingOutput) {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 3)) (yData : Fin n → ℝ) :
    Optimization.SemiInfiniteProgram
      (EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg))
      (Fin (millingConstraintCount alloy output) × EuclideanSpace ℝ (Fin 3)) :=
  shapeConstrainedSIP millingParamBox (unitCube 3) xData yData millingFeatureMap millingLam
    (millingConstraints alloy output)

theorem millingSIP_def (alloy : MillingAlloy) (output : MillingOutput) {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 3)) (yData : Fin n → ℝ) :
    millingSIP alloy output xData yData =
      shapeConstrainedSIP millingParamBox (unitCube 3) xData yData millingFeatureMap millingLam
        (millingConstraints alloy output) := rfl

@[simp, grind =] theorem millingSIP_obj (alloy : MillingAlloy) (output : MillingOutput) {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 3)) (yData : Fin n → ℝ) :
    (millingSIP alloy output xData yData).obj =
      ridgeObj xData yData millingFeatureMap millingLam := rfl

/-- Shared Slater strict-feasibility witness for all six milling tasks, realizing
$p(x) = 3 + \tfrac{x_0^2}{4} - x_1 + \tfrac{x_1^2}{4} + x_2 + \tfrac{x_2^2}{4}$. -/
noncomputable def millingStrictWitness :
    EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) :=
  let s := EuclideanSpace.single (𝕜 := ℝ) (ι := ↥(anisotropicMonomials millingDeg))
  s ⟨0, zero_mem_anisotropicMonomials millingDeg⟩ 3 +
  s ⟨Pi.single 0 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 4) +
  s ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩ (-1) +
  s ⟨Pi.single 1 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 4) +
  s ⟨Pi.single 2 1, single_mem_anisotropicMonomials (by decide)⟩ 1 +
  s ⟨Pi.single 2 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 4)

theorem millingStrictWitness_def :
    millingStrictWitness =
      let s := EuclideanSpace.single (𝕜 := ℝ) (ι := ↥(anisotropicMonomials millingDeg))
      s ⟨0, zero_mem_anisotropicMonomials millingDeg⟩ 3 +
      s ⟨Pi.single 0 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 4) +
      s ⟨Pi.single 1 1, single_mem_anisotropicMonomials (by decide)⟩ (-1) +
      s ⟨Pi.single 1 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 4) +
      s ⟨Pi.single 2 1, single_mem_anisotropicMonomials (by decide)⟩ 1 +
      s ⟨Pi.single 2 2, two_single_mem_anisotropicMonomials (by decide)⟩ (1 / 4) := rfl

@[grind =]
theorem linearModel_millingStrictWitness (x : EuclideanSpace ℝ (Fin 3)) :
    linearModel millingStrictWitness millingFeatureMap x =
      3 + (x 0) ^ 2 / 4 - x 1 + (x 1) ^ 2 / 4 + x 2 + (x 2) ^ 2 / 4 := by
  rw [millingStrictWitness_def, millingFeatureMap_def, linearModel_apply]
  simp only [inner_add_left, inner_single_anisotropicFeatureMap, evalMonomial_zero,
    evalMonomial_single_one, evalMonomial_single_two]; ring

private lemma millingStrictWitness_bounds {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ unitCube 3) :
    lowerBoundConstraint 0 millingFeatureMap millingStrictWitness x < 0 ∧
      upperBoundConstraint 6 millingFeatureMap millingStrictWitness x < 0 ∧
      upperBoundConstraint 180 millingFeatureMap millingStrictWitness x < 0 ∧
      monoDecConstraint 1 millingFeatureMap millingStrictWitness x < 0 ∧
      monoIncConstraint 2 millingFeatureMap millingStrictWitness x < 0 ∧
      ∀ j : Fin 3, coordConvexConstraint j millingFeatureMap millingStrictWitness x < 0 := by
  rcases mem_unitCube_iff.mp hx 0 with ⟨hx0a, hx0b⟩
  rcases mem_unitCube_iff.mp hx 1 with ⟨hx1a, hx1b⟩
  rcases mem_unitCube_iff.mp hx 2 with ⟨hx2a, hx2b⟩
  have hsq : (x 0) ^ 2 ≤ 1 ∧ (x 1) ^ 2 ≤ 1 ∧ (x 2) ^ 2 ≤ 1 :=
    ⟨pow_le_one₀ hx0a hx0b, pow_le_one₀ hx1a hx1b, pow_le_one₀ hx2a hx2b⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j ↦ ?_⟩
  · rw [lowerBoundConstraint_apply, linearModel_millingStrictWitness]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  · rw [upperBoundConstraint_apply, linearModel_millingStrictWitness]; linarith
  · rw [upperBoundConstraint_apply, linearModel_millingStrictWitness]; linarith
  · rw [monoDecConstraint_apply, millingStrictWitness_def, millingFeatureMap_def]
    simp only [inner_add_left, inner_single_partialDeriv, fderiv_evalMonomial_zero_single,
      fderiv_evalMonomial_single_one_single, fderiv_evalMonomial_single_two_single]
    norm_num; linarith
  · rw [monoIncConstraint_apply, millingStrictWitness_def, millingFeatureMap_def]
    simp only [inner_add_left, inner_single_partialDeriv, fderiv_evalMonomial_zero_single,
      fderiv_evalMonomial_single_one_single, fderiv_evalMonomial_single_two_single]
    norm_num; linarith
  · rw [coordConvexConstraint_apply, millingStrictWitness_def, millingFeatureMap_def]
    simp only [inner_add_left, inner_single_partialDeriv2, second_fderiv_evalMonomial_zero_single,
      second_fderiv_evalMonomial_single_one_single, second_fderiv_evalMonomial_single_two_single]
    fin_cases j <;> norm_num

/-- `millingStrictWitness` satisfies Slater strict feasibility simultaneously across all six
`(alloy, output)` milling SIPs. -/
theorem isStrictlyFeasible_millingSIP (alloy : MillingAlloy) (output : MillingOutput) {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 3)) (yData : Fin n → ℝ) :
    IsStrictlyFeasible (millingSIP alloy output xData yData) millingStrictWitness := by
  rw [millingSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff]
  refine ⟨?_, fun i x hx ↦ ?_⟩
  · rw [millingParamBox_def, millingStrictWitness_def]; dsimp only
    refine symmParamBox_mono
      (B₁ := |(3 : ℝ)| + |(1 / 4 : ℝ)| + |(-1 : ℝ)| + |(1 / 4 : ℝ)| + |(1 : ℝ)| + |(1 / 4 : ℝ)|)
      (by norm_num) ?_
    exact add_single_mem_symmParamBox (add_single_mem_symmParamBox (add_single_mem_symmParamBox
      (add_single_mem_symmParamBox (add_single_mem_symmParamBox
        (single_mem_symmParamBox _ _) _ _) _ _) _ _) _ _) _ _
  · obtain ⟨hlb, hub6, hub180, hmd1, hmi2, hcv⟩ := millingStrictWitness_bounds hx
    have hcv0 := hcv 0; have hcv1 := hcv 1; have hcv2 := hcv 2
    cases alloy <;> cases output <;> fin_cases i <;> dsimp [millingConstraints] <;> assumption

private lemma milling_cont_prod (alloy : MillingAlloy) (output : MillingOutput)
    (i : Fin (millingConstraintCount alloy output)) :
    ContinuousOn
      (fun p : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) × EuclideanSpace ℝ (Fin 3) ↦
        millingConstraints alloy output i p.1 p.2)
      (millingParamBox ×ˢ unitCube 3) := by
  have hφ : ContDiff ℝ ⊤ millingFeatureMap := contDiff_anisotropicFeatureMap millingDeg
  cases alloy <;> cases output <;> fin_cases i <;> dsimp [millingConstraints] <;> first
    | exact continuousOn_lowerBoundConstraint_prod 0 hφ.continuous
    | exact continuousOn_upperBoundConstraint_prod _ hφ.continuous
    | exact continuousOn_monoDecConstraint_prod _ (hφ.of_le le_top)
    | exact continuousOn_monoIncConstraint_prod _ (hφ.of_le le_top)
    | exact continuousOn_coordConvexConstraint_prod _ (hφ.of_le le_top)

private lemma milling_conv (alloy : MillingAlloy) (output : MillingOutput)
    (i : Fin (millingConstraintCount alloy output)) (x : EuclideanSpace ℝ (Fin 3)) :
    ConvexOn ℝ millingParamBox (fun w ↦ millingConstraints alloy output i w x) := by
  have hW : Convex ℝ millingParamBox := convex_symmParamBox _ _
  have hlb : ConvexOn ℝ millingParamBox (fun w ↦ lowerBoundConstraint 0 millingFeatureMap w x) := by
    rw [lowerBoundConstraint_eq_affineParamConstraint]
    exact convexOn_affineParamConstraint hW _ _ x
  have hub (C : ℝ) :
      ConvexOn ℝ millingParamBox (fun w ↦ upperBoundConstraint C millingFeatureMap w x) := by
    rw [upperBoundConstraint_eq_affineParamConstraint]
    exact convexOn_affineParamConstraint hW _ _ x
  have hmd : ConvexOn ℝ millingParamBox (fun w ↦ monoDecConstraint 1 millingFeatureMap w x) := by
    rw [monoDecConstraint_eq_affineParamConstraint]; exact convexOn_affineParamConstraint hW _ _ x
  have hmi : ConvexOn ℝ millingParamBox (fun w ↦ monoIncConstraint 2 millingFeatureMap w x) := by
    rw [monoIncConstraint_eq_affineParamConstraint]; exact convexOn_affineParamConstraint hW _ _ x
  have hcv (j : Fin 3) :
      ConvexOn ℝ millingParamBox (fun w ↦ coordConvexConstraint j millingFeatureMap w x) := by
    rw [coordConvexConstraint_eq_affineParamConstraint]
    exact convexOn_affineParamConstraint hW _ _ x
  cases alloy <;> cases output <;> fin_cases i <;> dsimp [millingConstraints] <;>
    first | exact hlb | exact hub _ | exact hmd | exact hmi | exact hcv _

/-- Every feasible parameter `w` of `millingSIP alloy output xData yData` satisfies all imposed
qualitative shape properties both on `unitCube 3` and, after min--max rescaling, on the physical
milling box `millingInputBox`. -/
theorem millingSIP_shape_of_feasible {alloy : MillingAlloy} {output : MillingOutput} {n : ℕ}
    {xData : Fin n → EuclideanSpace ℝ (Fin 3)} {yData : Fin n → ℝ}
    {w : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg)}
    (hw : w ∈ (millingSIP alloy output xData yData).feasibleSet) :
    let f := linearModel w millingFeatureMap
    let fPhys := f ∘ scaleToUnitCube millingLo millingHi
    (IsLowerBoundedOn 0 f (unitCube 3) ∧
      IsUpperBoundedOn (millingUpperBound output) f (unitCube 3) ∧
      IsCoordConvexOn 0 f (unitCube 3) ∧ IsCoordConvexOn 1 f (unitCube 3) ∧
      IsCoordConvexOn 2 f (unitCube 3) ∧
      ((output = .fc ∨ alloy = .aw7075) → IsCoordMonoDecOn 1 f (unitCube 3)) ∧
      (((output = .fc ∧ alloy ≠ .aw5754) ∨ (output = .ra ∧ alloy ≠ .aw6082)) →
        IsCoordMonoIncOn 2 f (unitCube 3))) ∧
    (IsLowerBoundedOn 0 fPhys millingInputBox ∧
      IsUpperBoundedOn (millingUpperBound output) fPhys millingInputBox ∧
      IsCoordConvexOn 0 fPhys millingInputBox ∧ IsCoordConvexOn 1 fPhys millingInputBox ∧
      IsCoordConvexOn 2 fPhys millingInputBox ∧
      ((output = .fc ∨ alloy = .aw7075) → IsCoordMonoDecOn 1 fPhys millingInputBox) ∧
      (((output = .fc ∧ alloy ≠ .aw5754) ∨ (output = .ra ∧ alloy ≠ .aw6082)) →
        IsCoordMonoIncOn 2 fPhys millingInputBox)) := by
  dsimp only
  rw [millingSIP_def, mem_feasibleSet_shapeConstrainedSIP_iff] at hw
  have hφ2 : ContDiff ℝ 2 millingFeatureMap :=
    (contDiff_anisotropicFeatureMap millingDeg).of_le le_top
  have hdiff : Differentiable ℝ millingFeatureMap :=
    (contDiff_anisotropicFeatureMap millingDeg).differentiable (by simp)
  let cU := convex_unitCube 3
  let cv (j : Fin 3) := isCoordConvexOn_linearModel_of_constraint j w cU hφ2
  let f := linearModel w millingFeatureMap
  have hunit : IsLowerBoundedOn 0 f (unitCube 3) ∧
      IsUpperBoundedOn (millingUpperBound output) f (unitCube 3) ∧
      IsCoordConvexOn 0 f (unitCube 3) ∧ IsCoordConvexOn 1 f (unitCube 3) ∧
      IsCoordConvexOn 2 f (unitCube 3) ∧
      ((output = .fc ∨ alloy = .aw7075) → IsCoordMonoDecOn 1 f (unitCube 3)) ∧
      (((output = .fc ∧ alloy ≠ .aw5754) ∨ (output = .ra ∧ alloy ≠ .aw6082)) →
        IsCoordMonoIncOn 2 f (unitCube 3)) := by
    cases alloy <;> cases output <;>
      dsimp only [millingConstraintCount, millingConstraints, millingUpperBound] at hw ⊢
    · exact ⟨(isLowerBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 0),
        (isUpperBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 1), cv 0 (hw.2 3), cv 1 (hw.2 4),
        cv 2 (hw.2 5), fun _ ↦ isCoordMonoDecOn_linearModel_of_constraint 1 w cU hdiff (hw.2 2),
        by simp⟩
    · exact ⟨(isLowerBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 0),
        (isUpperBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 1), cv 0 (hw.2 2), cv 1 (hw.2 3),
        cv 2 (hw.2 4), by simp,
        fun _ ↦ isCoordMonoIncOn_linearModel_of_constraint 2 w cU hdiff (hw.2 5)⟩
    · exact ⟨(isLowerBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 0),
        (isUpperBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 1), cv 0 (hw.2 3), cv 1 (hw.2 4),
        cv 2 (hw.2 5), fun _ ↦ isCoordMonoDecOn_linearModel_of_constraint 1 w cU hdiff (hw.2 2),
        fun _ ↦ isCoordMonoIncOn_linearModel_of_constraint 2 w cU hdiff (hw.2 6)⟩
    · exact ⟨(isLowerBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 0),
        (isUpperBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 1), cv 0 (hw.2 2), cv 1 (hw.2 3),
        cv 2 (hw.2 4), by simp, by simp⟩
    · exact ⟨(isLowerBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 0),
        (isUpperBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 1), cv 0 (hw.2 3), cv 1 (hw.2 4),
        cv 2 (hw.2 5), fun _ ↦ isCoordMonoDecOn_linearModel_of_constraint 1 w cU hdiff (hw.2 2),
        fun _ ↦ isCoordMonoIncOn_linearModel_of_constraint 2 w cU hdiff (hw.2 6)⟩
    · exact ⟨(isLowerBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 0),
        (isUpperBoundedOn_linearModel_iff _ _ _ _).mpr (hw.2 1), cv 0 (hw.2 2), cv 1 (hw.2 3),
        cv 2 (hw.2 4), fun _ ↦ isCoordMonoDecOn_linearModel_of_constraint 1 w cU hdiff (hw.2 6),
        fun _ ↦ isCoordMonoIncOn_linearModel_of_constraint 2 w cU hdiff (hw.2 5)⟩
  refine ⟨hunit, ?_⟩
  rw [isLowerBoundedOn_millingInputBox_iff, isUpperBoundedOn_millingInputBox_iff,
    isCoordConvexOn_millingInputBox_iff, isCoordConvexOn_millingInputBox_iff,
    isCoordConvexOn_millingInputBox_iff, isCoordMonoDecOn_millingInputBox_iff,
    isCoordMonoIncOn_millingInputBox_iff]
  exact hunit

/-- Existence and uniqueness of the optimal parameter `wStar` for all six milling SIPs, together
with global shape compliance on both `unitCube 3` and the physical box `millingInputBox`. -/
theorem existsUnique_isOptimal_millingSIP (alloy : MillingAlloy) (output : MillingOutput) {n : ℕ}
    (xData : Fin n → EuclideanSpace ℝ (Fin 3)) (yData : Fin n → ℝ) :
    (∃! wStar, (millingSIP alloy output xData yData).IsOptimal wStar) ∧
      ∀ wStar, (millingSIP alloy output xData yData).IsOptimal wStar →
        let fPhys := linearModel wStar millingFeatureMap ∘ scaleToUnitCube millingLo millingHi
        IsLowerBoundedOn 0 fPhys millingInputBox ∧
        IsUpperBoundedOn (millingUpperBound output) fPhys millingInputBox ∧
        IsCoordConvexOn 0 fPhys millingInputBox ∧ IsCoordConvexOn 1 fPhys millingInputBox ∧
        IsCoordConvexOn 2 fPhys millingInputBox := by
  have hstrict := isStrictlyFeasible_millingSIP alloy output xData yData
  rw [millingSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff] at hstrict
  refine ⟨existsUnique_isOptimal_shapeConstrainedSIP xData yData millingFeatureMap
    (isCompact_symmParamBox _ _) (convex_symmParamBox _ _) millingLam_pos
    (fun i x hx ↦ (milling_cont_prod alloy output i).comp
      (continuous_id.prodMk continuous_const).continuousOn fun w hw ↦ ⟨hw, hx⟩)
    (fun i x _ ↦ milling_conv alloy output i x)
    ⟨millingStrictWitness, hstrict.1, fun i x hx ↦ (hstrict.2 i x hx).le⟩, fun wStar hwStar ↦ ?_⟩
  have hphys := (millingSIP_shape_of_feasible hwStar.1).2
  exact ⟨hphys.1, hphys.2.1, hphys.2.2.1, hphys.2.2.2.1, hphys.2.2.2.2.1⟩

/-- Adaptive `(millingDelta output)`-optimal finite-discretization guarantee across all six
`(alloy, output)` milling tasks. -/
theorem milling_approx_optimal_discretization (alloy : MillingAlloy) (output : MillingOutput)
    {n : ℕ} (xData : Fin n → EuclideanSpace ℝ (Fin 3)) (yData : Fin n → ℝ) :
    ∃ (τ : ℝ) (S : Finset (EuclideanSpace ℝ (Fin 3)))
        (wHat : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg)),
      0 < τ ∧ (↑S : Set (EuclideanSpace ℝ (Fin 3))) ⊆ unitCube 3 ∧
      (∀ w, (shapeConstrainedSIP millingParamBox (↑S) xData yData millingFeatureMap millingLam
        (tightenShapeConstraint τ (millingConstraints alloy output))).IsOptimal w ↔ w = wHat) ∧
      wHat ∈ (millingSIP alloy output xData yData).feasibleSet ∧
      ∀ w ∈ (millingSIP alloy output xData yData).feasibleSet,
        ridgeObj xData yData millingFeatureMap millingLam wHat ≤
          ridgeObj xData yData millingFeatureMap millingLam w + millingDelta output := by
  have hstrict := isStrictlyFeasible_millingSIP alloy output xData yData
  rw [millingSIP_def, isStrictlyFeasible_shapeConstrainedSIP_iff] at hstrict
  exact exists_finite_tightened_feasible_approx_optimal xData yData millingFeatureMap
    (isCompact_symmParamBox _ _) (convex_symmParamBox _ _)
    (isCompact_unitCube 3) (nonempty_unitCube 3) millingLam_pos
    (milling_cont_prod alloy output) (fun i x _ ↦ milling_conv alloy output i x)
    ⟨millingStrictWitness, hstrict.1, hstrict.2⟩ (millingDelta_pos output)

/-- Augmented milling constraint family adjoining an initial $\mu$-axis (`j = 0`) shape constraint
`gMu` at index `none` alongside `millingConstraints alloy output` at `some i`. -/
noncomputable def millingWithMuConstraint (alloy : MillingAlloy) (output : MillingOutput)
    (gMu : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    Option (Fin (millingConstraintCount alloy output)) →
      EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) → EuclideanSpace ℝ (Fin 3) → ℝ
  | none => gMu | some i => millingConstraints alloy output i

theorem millingWithMuConstraint_def (alloy : MillingAlloy) (output : MillingOutput)
    (gMu : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    millingWithMuConstraint alloy output gMu =
      fun o ↦ match o with | none => gMu | some i => millingConstraints alloy output i := rfl

@[simp, grind =]
theorem millingWithMuConstraint_none (alloy : MillingAlloy) (output : MillingOutput)
    (gMu : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    millingWithMuConstraint alloy output gMu none = gMu := rfl

@[simp, grind =]
theorem millingWithMuConstraint_some (alloy : MillingAlloy) (output : MillingOutput)
    (gMu : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (i : Fin (millingConstraintCount alloy output)) :
    millingWithMuConstraint alloy output gMu (some i) = millingConstraints alloy output i := rfl

/-- ISI $\mu$-constraint removal theorem: dropping an initial convex-in-parameters $\mu$-axis
constraint `gMu` from `millingWithMuConstraint alloy output gMu` never increases the optimal ridge
objective, with equality iff the $\mu$-unconstrained optimum `wDropped` already satisfies `gMu` on
`unitCube 3` (iff `wDropped = wWithMu`). -/
theorem milling_drop_mu_constraint_obj_le (alloy : MillingAlloy) (output : MillingOutput) {n : ℕ}
    {xData : Fin n → EuclideanSpace ℝ (Fin 3)} {yData : Fin n → ℝ}
    {gMu : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg) → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hgMu_conv : ∀ x ∈ unitCube 3, ConvexOn ℝ millingParamBox (fun w ↦ gMu w x))
    {wDropped wWithMu : EuclideanSpace ℝ ↥(anisotropicMonomials millingDeg)}
    (hwDropped : (millingSIP alloy output xData yData).IsOptimal wDropped)
    (hwWithMu : (shapeConstrainedSIP millingParamBox (unitCube 3) xData yData millingFeatureMap
      millingLam (millingWithMuConstraint alloy output gMu)).IsOptimal wWithMu) :
    ridgeObj xData yData millingFeatureMap millingLam wDropped ≤
        ridgeObj xData yData millingFeatureMap millingLam wWithMu ∧
      (ridgeObj xData yData millingFeatureMap millingLam wDropped =
          ridgeObj xData yData millingFeatureMap millingLam wWithMu ↔
        ∀ x ∈ unitCube 3, gMu wDropped x ≤ 0) ∧
      ((∀ x ∈ unitCube 3, gMu wDropped x ≤ 0) ↔ wDropped = wWithMu) := by
  let P := shapeConstrainedSIP millingParamBox (unitCube 3) xData yData millingFeatureMap
    millingLam (millingWithMuConstraint alloy output gMu)
  let S₁ : Set (Option (Fin (millingConstraintCount alloy output)) × EuclideanSpace ℝ (Fin 3)) :=
    (Option.some '' Set.univ) ×ˢ unitCube 3
  have hS : S₁ ⊆ P.indexSet := prod_mono (subset_univ _) Subset.rfl
  have hfeas_eq : P.feasibleOn S₁ = (millingSIP alloy output xData yData).feasibleSet := by
    ext w
    rw [Optimization.SemiInfiniteProgram.mem_feasibleOn_iff, millingSIP_def,
      mem_feasibleSet_shapeConstrainedSIP_iff]
    exact ⟨fun ⟨hwW, hg⟩ ↦ ⟨hwW, fun i x hx ↦ hg (some i, x) ⟨⟨i, mem_univ i, rfl⟩, hx⟩⟩,
      fun ⟨hwW, hg⟩ ↦ ⟨hwW, by rintro ⟨_, x⟩ ⟨⟨i, _, rfl⟩, hx⟩; exact hg i x hx⟩⟩
  have hwDropped' : P.IsOptimalOn S₁ wDropped := by
    rw [Optimization.SemiInfiniteProgram.isOptimalOn_iff, hfeas_eq]; exact hwDropped
  have hW_conv : Convex ℝ millingParamBox := convex_symmParamBox _ _
  have hg_conv : ∀ p ∈ P.indexSet,
      ConvexOn ℝ millingParamBox (fun w ↦ millingWithMuConstraint alloy output gMu p.1 w p.2) := by
    rintro ⟨o, x⟩ ⟨-, hx⟩
    cases o with | none => exact hgMu_conv x hx | some i => exact milling_conv alloy output i x
  have hisi := isi_ridgeObj_le_and_eq_iff (W := millingParamBox) hS hW_conv millingLam_pos hg_conv
    hwDropped' hwWithMu
  have hmem_full :
      wDropped ∈ (shapeConstrainedSIP millingParamBox (unitCube 3) xData yData millingFeatureMap
        millingLam (millingWithMuConstraint alloy output gMu)).feasibleOn P.indexSet ↔
          ∀ x ∈ unitCube 3, gMu wDropped x ≤ 0 := by
    have hw_sub : wDropped ∈ (millingSIP alloy output xData yData).feasibleSet := hwDropped.1
    rw [millingSIP_def, mem_feasibleSet_shapeConstrainedSIP_iff] at hw_sub
    simp only [P, shapeConstrainedSIP_indexSet,
      Optimization.SemiInfiniteProgram.mem_feasibleOn_iff, shapeConstrainedSIP_baseSet,
      shapeConstrainedSIP_constraint, Prod.forall, mem_prod, mem_univ, true_and, Option.forall,
      millingWithMuConstraint_none, millingWithMuConstraint_some]
    exact ⟨fun h ↦ h.2.1, fun hmu ↦ ⟨hw_sub.1, hmu, hw_sub.2⟩⟩
  rw [hmem_full] at hisi
  exact ⟨hisi.2.1, hisi.2.2.1, hisi.2.2.2⟩

end Milling

end Papers.arxiv_2409_17084
