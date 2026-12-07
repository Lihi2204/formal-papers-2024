module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan He, Honglin Wen, Yufan Zhang, Yize
   Chen, Danny H. K. Tsang, "Efficient Unit Commitment Constraint Screening under Uncertainty",
   arXiv:2408.05185 (v1), https://arxiv.org/abs/2408.05185v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Gaussian Chance-Constraint Reformulation and Symmetric Box Constraint Screening

Provides the local Gaussian linear-projection variance/standard-deviation helpers, exact quantile
reformulations of linear Gaussian chance constraints, and abstract convex symmetric-box constraint
screening lemmas used across `Papers.arxiv_2408_05185`.
-/

public section

open MeasureTheory Set
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2408_05185

namespace ProbabilityTheory

open _root_.ProbabilityTheory

section GaussianProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Directional variance `qᵀ S q` of a linear projection `x ↦ ⟪q, x⟫` under covariance `S`. -/
noncomputable def gaussianProjVar (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) : ℝ :=
  ⟪q, S.toEuclideanLin q⟫

/-- Evaluation formula for `ProbabilityTheory.gaussianProjVar`. -/
theorem gaussianProjVar_apply (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjVar S q = ⟪q, S.toEuclideanLin q⟫ := by rfl

/-- Explicit double-sum expansion of `ProbabilityTheory.gaussianProjVar`. -/
theorem gaussianProjVar_eq_sum (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjVar S q = ∑ i, ∑ j, q i * S i j * q j := by
  rw [gaussianProjVar_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Nonnegativity of `ProbabilityTheory.gaussianProjVar` for positive-semidefinite `S`. -/
theorem gaussianProjVar_nonneg {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (q : EuclideanSpace ℝ ι) : 0 ≤ gaussianProjVar S q :=
  (Matrix.isPositive_toEuclideanLin_iff.mpr hS).inner_nonneg_right q

/-- Directional standard deviation `√(qᵀ S q)` of a linear projection under covariance `S`. -/
noncomputable def gaussianProjStd (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) : ℝ :=
  √(gaussianProjVar S q)

/-- Evaluation formula for `ProbabilityTheory.gaussianProjStd`. -/
theorem gaussianProjStd_apply (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjStd S q = √(gaussianProjVar S q) := by rfl

/-- Homogeneity of `ProbabilityTheory.gaussianProjStd` under scalar multiplication. -/
theorem gaussianProjStd_smul (S : Matrix ι ι ℝ) (c : ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjStd S (c • q) = |c| * gaussianProjStd S q := by
  rw [gaussianProjStd_apply, gaussianProjStd_apply, gaussianProjVar_apply, gaussianProjVar_apply,
    map_smul, inner_smul_left, inner_smul_right]
  simp only [RCLike.conj_to_real]
  rw [show c * (c * ⟪q, S.toEuclideanLin q⟫) = c ^ 2 * ⟪q, S.toEuclideanLin q⟫ by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- Even symmetry of `ProbabilityTheory.gaussianProjStd`. -/
theorem gaussianProjStd_neg (S : Matrix ι ι ℝ) (q : EuclideanSpace ℝ ι) :
    gaussianProjStd S (-q) = gaussianProjStd S q := by
  have h := gaussianProjStd_smul S (-1) q
  simpa only [neg_one_smul, abs_neg, abs_one, one_mul] using h

/-- For `ε ∈ (0, 1 / 2]`, the standard normal `(1 - ε)`-quantile is nonnegative. -/
theorem quantile_gaussianReal_zero_one_one_sub_nonneg {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    0 ≤ (gaussianReal 0 1).quantile (1 - ε) := by
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hε.2], by linarith [hε.1]⟩
  rw [TauCeti.Probability.quantile_gaussianReal_zero_one h1ε]
  refine mul_nonneg (Real.sqrt_nonneg 2) ?_
  have hy : 2 * (1 - ε) - 1 ∈ Set.Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hε.2], by linarith [hε.1]⟩
  exact (Real.le_erfInv_iff hy).mpr (by rw [TauCeti.Real.erf_zero]; linarith [hε.2])

/-- Exact deterministic reformulation of the upper Gaussian linear chance constraint
`Pr(b + ⟪q, ω⟫ ≤ c) ≥ 1 - ε`. -/
theorem prob_add_inner_le_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hω : HasLaw ω (multivariateGaussian m S) P)
    (q : EuclideanSpace ℝ ι) (b c : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    P.real {ω' | b + ⟪q, ω ω'⟫ ≤ c} ≥ 1 - ε ↔
      b + ⟪q, m⟫ + gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ c := by
  have h1ε : 1 - ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hε.2, sub_lt_self 1 hε.1⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫) := by fun_prop
  have hevent : {ω' : Ω | b + ⟪q, ω ω'⟫ ≤ c} = {ω' : Ω | (fun x ↦ ⟪q, x⟫) (ω ω') ≤ c - b} := by
    ext ω'
    simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  let ν : Measure ℝ := (multivariateGaussian m S).map (fun x ↦ ⟪q, x⟫)
  have hmap : P.real {ω' | b + ⟪q, ω ω'⟫ ≤ c} = cdf ν (c - b) := by
    rw [hevent, hω.measureReal_eq (p := fun x : EuclideanSpace ℝ ι ↦ ⟪q, x⟫ ≤ c - b)
      (measurableSet_Iic.preimage hcont.measurable), cdf_eq_real,
      MeasureTheory.map_measureReal_apply hcont.measurable measurableSet_Iic]
    rfl
  rw [ge_iff_le, hmap, ← Measure.quantile_le_iff ν h1ε.1 h1ε.2,
    EuclideanSpace.quantile_map_inner_multivariateGaussian m q hS h1ε,
    ← gaussianProjVar_apply, ← gaussianProjStd_apply]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact deterministic reformulation of the lower Gaussian linear chance constraint
`Pr(c ≤ b + ⟪q, ω⟫) ≥ 1 - ε`. -/
theorem prob_le_add_inner_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ ι} {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hω : HasLaw ω (multivariateGaussian m S) P)
    (q : EuclideanSpace ℝ ι) (b c : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    P.real {ω' | c ≤ b + ⟪q, ω ω'⟫} ≥ 1 - ε ↔
      c + gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ b + ⟪q, m⟫ := by
  have hevent : {ω' : Ω | c ≤ b + ⟪q, ω ω'⟫} = {ω' : Ω | (-b) + ⟪-q, ω ω'⟫ ≤ -c} := by
    ext ω'
    simp only [Set.mem_ofPred_eq, inner_neg_left]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hevent, prob_add_inner_le_iff_of_hasLaw hS hω (-q) (-b) (-c) hε, inner_neg_left,
    gaussianProjStd_neg]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Exact deterministic reformulation of two-sided symmetric centered Gaussian chance constraints
`Pr(-r ≤ ⟪q, ω⟫) ≥ 1 - ε ∧ Pr(⟪q, ω⟫ ≤ r) ≥ 1 - ε`. -/
theorem prob_symm_inner_le_iff_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ω : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hω : HasLaw ω (multivariateGaussian 0 S) P)
    (q : EuclideanSpace ℝ ι) (r : ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioc 0 (1 / 2)) :
    (P.real {ω' | -r ≤ ⟪q, ω ω'⟫} ≥ 1 - ε ∧ P.real {ω' | ⟪q, ω ω'⟫ ≤ r} ≥ 1 - ε) ↔
      gaussianProjStd S q * (gaussianReal 0 1).quantile (1 - ε) ≤ r := by
  have hε' : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hlo := prob_le_add_inner_iff_of_hasLaw hS hω q 0 (-r) hε'
  have hhi := prob_add_inner_le_iff_of_hasLaw hS hω q 0 r hε'
  simp only [zero_add, inner_zero_right] at hlo hhi
  rw [hlo, hhi]
  exact ⟨fun ⟨h1, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, by linarith⟩⟩

end GaussianProjection

end ProbabilityTheory

namespace Optimization

section ConstraintScreening

variable {E F X α ι : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Points in `Q` satisfying symmetric two-sided affine bounds `-b j ≤ f j x ≤ b j` for all
`j ∈ S`. -/
def symmBoxFeasible (Q : Set E) (f : ι → E →ᵃ[ℝ] ℝ) (b : ι → ℝ) (S : Finset ι) : Set E :=
  {x ∈ Q | ∀ j ∈ S, -b j ≤ f j x ∧ f j x ≤ b j}

/-- Membership characterization for `Optimization.symmBoxFeasible`. -/
theorem mem_symmBoxFeasible_iff {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ} {S : Finset ι}
    {x : E} :
    x ∈ symmBoxFeasible Q f b S ↔ x ∈ Q ∧ ∀ j ∈ S, -b j ≤ f j x ∧ f j x ≤ b j := by rfl

/-- Screened active constraint indices whose two-sided bound `-b j ≤ f j x ≤ b j` is not strictly
implied on `Q` by all other constraints `k ≠ j`. -/
noncomputable def screenedActiveSet [Fintype ι] (Q : Set E) (f : ι → E →ᵃ[ℝ] ℝ)
    (b : ι → ℝ) : Finset ι := by
  classical
  exact Finset.univ.filter fun j ↦
    ¬ (∀ x ∈ Q, (∀ k ≠ j, -b k ≤ f k x ∧ f k x ≤ b k) → -b j < f j x ∧ f j x < b j)

/-- Membership characterization for `Optimization.screenedActiveSet`. -/
theorem mem_screenedActiveSet_iff [Fintype ι] {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ}
    {j : ι} :
    j ∈ screenedActiveSet Q f b ↔
      ¬ (∀ x ∈ Q, (∀ k ≠ j, -b k ≤ f k x ∧ f k x ≤ b k) → -b j < f j x ∧ f j x < b j) := by
  classical
  simp [screenedActiveSet]

/-- Existential witness characterization for `Optimization.screenedActiveSet`. -/
theorem mem_screenedActiveSet_iff_exists [Fintype ι] {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ}
    {j : ι} :
    j ∈ screenedActiveSet Q f b ↔
      ∃ x ∈ Q, (∀ k ≠ j, -b k ≤ f k x ∧ f k x ≤ b k) ∧ (f j x ≤ -b j ∨ b j ≤ f j x) := by
  rw [mem_screenedActiveSet_iff]
  push Not
  simp only [imp_iff_not_or, not_lt]

/-- Monotonicity of `Optimization.screenedActiveSet` with respect to domain inclusion. -/
theorem screenedActiveSet_mono_domain [Fintype ι] {P Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ}
    (hPQ : P ⊆ Q) :
    screenedActiveSet P f b ⊆ screenedActiveSet Q f b := by
  intro j hj
  rw [mem_screenedActiveSet_iff_exists] at hj ⊢
  rcases hj with ⟨x, hxP, hother, hviol⟩
  exact ⟨x, hPQ hxP, hother, hviol⟩

/-- Monotonicity of `Optimization.screenedActiveSet` under a constraint-preserving map `π`. -/
theorem screenedActiveSet_subset_of_proj [Fintype ι] {P : Set E} {Q : Set F}
    {f : ι → E →ᵃ[ℝ] ℝ} {g : ι → F →ᵃ[ℝ] ℝ} {b : ι → ℝ} (π : E → F)
    (hπ : ∀ x ∈ P, π x ∈ Q ∧ ∀ k, f k x = g k (π x)) :
    screenedActiveSet P f b ⊆ screenedActiveSet Q g b := by
  intro j hj
  rw [mem_screenedActiveSet_iff_exists] at hj ⊢
  rcases hj with ⟨x, hxP, hother, hviol⟩
  obtain ⟨hπQ, hπeq⟩ := hπ x hxP
  refine ⟨π x, hπQ, fun k hk ↦ ?_, ?_⟩
  · simpa only [hπeq k] using hother k hk
  · simpa only [hπeq j] using hviol

private lemma affine_lineMap_eval
    (f : E →ᵃ[ℝ] ℝ) (x₀ x₁ : E) (t : ℝ) :
    f ((1 - t) • x₀ + t • x₁) = (1 - t) * f x₀ + t * f x₁ := by
  have hsmul : (1 - t) • x₀ + t • x₁ = AffineMap.lineMap x₀ x₁ t := by
    rw [AffineMap.lineMap_apply_module]
  rw [hsmul, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]

/-- Dropping all constraints outside `S ⊇ screenedActiveSet Q f b` leaves the convex symmetric-box
feasible region unchanged whenever the full feasible region is nonempty. -/
theorem symmBoxFeasible_eq_univ_of_subset [Fintype ι] {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ}
    {b : ι → ℝ} {S : Finset ι} (hQ : Convex ℝ Q)
    (hne : (symmBoxFeasible Q f b Finset.univ).Nonempty)
    (hsub : screenedActiveSet Q f b ⊆ S) :
    symmBoxFeasible Q f b S = symmBoxFeasible Q f b Finset.univ := by
  classical
  refine Set.Subset.antisymm ?_ (fun x hx ↦ ⟨hx.1, fun j _ ↦ hx.2 j (Finset.mem_univ j)⟩)
  intro x₁ hx₁
  refine ⟨hx₁.1, fun j _ ↦ ?_⟩
  by_contra hnot
  obtain ⟨x₀, hx₀⟩ := hne
  have hstrict0 : ∀ k, k ∉ S → -b k < f k x₀ ∧ f k x₀ < b k := by
    intro k hkS
    have hkNot : k ∉ screenedActiveSet Q f b := fun hkA ↦ hkS (hsub hkA)
    rw [mem_screenedActiveSet_iff, not_not] at hkNot
    exact hkNot x₀ hx₀.1 (fun k' _ ↦ hx₀.2 k' (Finset.mem_univ k'))
  let V : Finset ι := Finset.univ.filter fun k ↦ f k x₁ < -b k ∨ b k < f k x₁
  have hVne : V.Nonempty := by
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩⟩
    push Not at hnot
    by_cases hlo : -b j ≤ f j x₁
    · exact Or.inr (hnot hlo)
    · exact Or.inl (lt_of_not_ge hlo)
  have hVnotS : ∀ k ∈ V, k ∉ S := by
    intro k hkV hkS
    have hsat := hx₁.2 k hkS
    rcases (Finset.mem_filter.mp hkV).2 with hlt | hgt <;> linarith
  let hit : ι → ℝ := fun k ↦
    if b k < f k x₁ then (b k - f k x₀) / (f k x₁ - f k x₀)
    else (-b k - f k x₀) / (f k x₁ - f k x₀)
  have hhit_pos : ∀ k ∈ V, 0 < hit k := by
    intro k hkV
    have h0 := hstrict0 k (hVnotS k hkV)
    rcases (Finset.mem_filter.mp hkV).2 with hlt | hgt
    · have hnotgt : ¬ b k < f k x₁ := by linarith
      simp only [hit, hnotgt, ↓reduceIte]
      exact div_pos_of_neg_of_neg (by linarith) (by linarith)
    · simp only [hit, hgt, ↓reduceIte]
      exact div_pos (by linarith) (by linarith)
  have hhit_lt_one : ∀ k ∈ V, hit k < 1 := by
    intro k hkV
    have h0 := hstrict0 k (hVnotS k hkV)
    rcases (Finset.mem_filter.mp hkV).2 with hlt | hgt
    · have hnotgt : ¬ b k < f k x₁ := by linarith
      simp only [hit, hnotgt, ↓reduceIte]
      rw [div_lt_one_of_neg (by linarith)]
      linarith
    · simp only [hit, hgt, ↓reduceIte]
      rw [div_lt_one (by linarith)]
      linarith
  obtain ⟨jstar, hjstarV, hjstarMin⟩ := Finset.exists_min_image V hit hVne
  let tstar : ℝ := hit jstar
  have ht0 : 0 ≤ tstar := (hhit_pos jstar hjstarV).le
  have ht1 : tstar ≤ 1 := (hhit_lt_one jstar hjstarV).le
  let xstar : E := (1 - tstar) • x₀ + tstar • x₁
  have hxstarQ : xstar ∈ Q := hQ hx₀.1 hx₁.1 (by linarith) ht0 (by ring)
  have hall : ∀ k, -b k ≤ f k xstar ∧ f k xstar ≤ b k := by
    intro k
    rw [affine_lineMap_eval]
    have h0 := hx₀.2 k (Finset.mem_univ k)
    by_cases hkV : k ∈ V
    · have hle : tstar ≤ hit k := hjstarMin k hkV
      have h0s := hstrict0 k (hVnotS k hkV)
      rcases (Finset.mem_filter.mp hkV).2 with hlt | hgt
      · have hnotgt : ¬ b k < f k x₁ := by linarith
        simp only [hit, hnotgt, ↓reduceIte] at hle
        have hden : f k x₁ - f k x₀ < 0 := by linarith
        have hmul : (-b k - f k x₀) ≤ tstar * (f k x₁ - f k x₀) := by
          have := mul_le_mul_of_nonpos_right hle hden.le
          rwa [div_mul_cancel₀ _ hden.ne] at this
        constructor <;> nlinarith
      · simp only [hit, hgt, ↓reduceIte] at hle
        have hden : 0 < f k x₁ - f k x₀ := by linarith
        have hmul : tstar * (f k x₁ - f k x₀) ≤ b k - f k x₀ := by
          have := mul_le_mul_of_nonneg_right hle hden.le
          rwa [div_mul_cancel₀ _ hden.ne'] at this
        constructor <;> nlinarith
    · have hk1 : -b k ≤ f k x₁ ∧ f k x₁ ≤ b k := by
        simp only [V, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_lt] at hkV
        exact hkV
      constructor <;> nlinarith
  have hjstarNotA : jstar ∉ screenedActiveSet Q f b := fun hA ↦ hVnotS jstar hjstarV (hsub hA)
  rw [mem_screenedActiveSet_iff, not_not] at hjstarNotA
  have hstrictStar := hjstarNotA xstar hxstarQ (fun k _ ↦ hall k)
  rw [affine_lineMap_eval] at hstrictStar
  have h0s := hstrict0 jstar (hVnotS jstar hjstarV)
  rcases (Finset.mem_filter.mp hjstarV).2 with hlt | hgt
  · have hnotgt : ¬ b jstar < f jstar x₁ := by linarith
    have htval : tstar = (-b jstar - f jstar x₀) / (f jstar x₁ - f jstar x₀) := by
      simp [tstar, hit, hnotgt]
    have hden : f jstar x₁ - f jstar x₀ ≠ 0 := by linarith
    have heq : (1 - tstar) * f jstar x₀ + tstar * f jstar x₁ = -b jstar := by
      rw [htval]
      field_simp
      ring
    linarith
  · have htval : tstar = (b jstar - f jstar x₀) / (f jstar x₁ - f jstar x₀) := by
      simp [tstar, hit, hgt]
    have hden : f jstar x₁ - f jstar x₀ ≠ 0 := by linarith
    have heq : (1 - tstar) * f jstar x₀ + tstar * f jstar x₁ = b jstar := by
      rw [htval]
      field_simp
      ring
    linarith

/-- Pulling back symmetric-box screening invariance along a relaxation map `π : X → E`. -/
theorem pullback_feasible_eq_of_subset [Fintype ι] {P : Set X} {g : X → ι → ℝ} {Q : Set E}
    {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ} {S : Finset ι} (π : X → E)
    (hπ : ∀ x ∈ P, π x ∈ Q ∧ ∀ j, g x j = f j (π x)) (hQ : Convex ℝ Q)
    (hne : (symmBoxFeasible Q f b Finset.univ).Nonempty)
    (hsub : screenedActiveSet Q f b ⊆ S) :
    {x ∈ P | ∀ j ∈ S, -b j ≤ g x j ∧ g x j ≤ b j} =
      {x ∈ P | ∀ j, -b j ≤ g x j ∧ g x j ≤ b j} := by
  have heq := symmBoxFeasible_eq_univ_of_subset hQ hne hsub
  ext x
  refine ⟨fun ⟨hxP, hxS⟩ ↦ ⟨hxP, fun j ↦ ?_⟩, fun ⟨hxP, hxAll⟩ ↦ ⟨hxP, fun j _ ↦ hxAll j⟩⟩
  obtain ⟨hπQ, hπeq⟩ := hπ x hxP
  have hmemS : π x ∈ symmBoxFeasible Q f b S :=
    ⟨hπQ, fun k hk ↦ by simpa only [← hπeq k] using hxS k hk⟩
  have hmemUniv : π x ∈ symmBoxFeasible Q f b Finset.univ := heq ▸ hmemS
  simpa only [hπeq j] using hmemUniv.2 j (Finset.mem_univ j)

/-- Pulling back symmetric-box screening invariance along an indexed family of relaxation maps
`π : α → X → E`. -/
theorem family_pullback_feasible_eq_of_subset [Fintype ι] {P : Set X} {g : α → X → ι → ℝ}
    {Q : Set E} {f : ι → E →ᵃ[ℝ] ℝ} {b : ι → ℝ} {S : Finset ι} (π : α → X → E)
    (hπ : ∀ a x, x ∈ P → π a x ∈ Q ∧ ∀ j, g a x j = f j (π a x)) (hQ : Convex ℝ Q)
    (hne : (symmBoxFeasible Q f b Finset.univ).Nonempty)
    (hsub : screenedActiveSet Q f b ⊆ S) :
    {x ∈ P | ∀ a, ∀ j ∈ S, -b j ≤ g a x j ∧ g a x j ≤ b j} =
      {x ∈ P | ∀ a j, -b j ≤ g a x j ∧ g a x j ≤ b j} := by
  have heq := symmBoxFeasible_eq_univ_of_subset hQ hne hsub
  ext x
  refine ⟨fun ⟨hxP, hxS⟩ ↦ ⟨hxP, fun a j ↦ ?_⟩, fun ⟨hxP, hxAll⟩ ↦ ⟨hxP, fun a j _ ↦ hxAll a j⟩⟩
  obtain ⟨hπQ, hπeq⟩ := hπ a x hxP
  have hmemS : π a x ∈ symmBoxFeasible Q f b S :=
    ⟨hπQ, fun k hk ↦ by simpa only [← hπeq k] using hxS a k hk⟩
  have hmemUniv : π a x ∈ symmBoxFeasible Q f b Finset.univ := heq ▸ hmemS
  simpa only [hπeq j] using hmemUniv.2 j (Finset.mem_univ j)

end ConstraintScreening

end Optimization

end Papers.arxiv_2408_05185
