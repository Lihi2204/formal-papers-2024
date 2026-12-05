module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Ciarlet, Axel Modave, "Analysis of
   time-harmonic electromagnetic problems with elliptic material coefficients",
   arXiv:2407.09834, https://arxiv.org/abs/2407.09834. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Electromagnetism.RadialPushforward
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2407_09834.MaxwellSpaces
public import Papers.arxiv_2407_09834.ScalarAndNormalFields

/-!
# Geometric Electromagnetic Media: Spherical Cloaks and PMLs

Formalizes Section 5.2 of Ciarlet and Modave (arXiv:2407.09834) in Lean with standard axioms:
general spherical radial-angular tensors, explicit unitary diagonalization, push-forward bridge
from `Electromagnetism.pushforward_one_radialBlowUp`, non-ellipticity of the singular spherical
cloak, ellipticity of the regularized spherical cloak, a spherical PML counterexample refuting the
unqualified global-ellipticity claim, and repaired PML ellipticity under monotone or moderate
absorption.

## Source correspondence

Corresponds to `5_applications.tex` lines 303–345:
* `annulus3`, `realToComplexMat3`, `sphericalLambda`, `sphericalLambdaUnitary`,
  `sphericalLambda_unitary_diagonal`, `sphericalLambda_isStarNormal`.
* `cloakS1`, `cloakS2`, `pushforward_one_radialBlowUp_eq_sphericalLambda`,
  `cloak_hermitian_posDef_and_not_elliptic`.
* `modifiedCloakS2`, `modifiedCloak_elliptic`.
* `pmlS1`, `pmlS2`, `pmlSigmaCounter`, `pml_counterexample_not_elliptic`,
  `pml_elliptic_of_monotone`, `pml_elliptic_of_moderate_absorption`.

## Formalization Notes

* Spherical PML ellipticity (`5_applications.tex` lines 340–343): pointwise phase separation
  $2|\varphi_2(r) - \varphi_1(r)| < \pi$ for bounded positive $\sigma$ does not guarantee global
  ellipticity across the shell (`pml_counterexample_not_elliptic`). Adding monotonicity of $\sigma$
  (`pml_elliptic_of_monotone`) or moderate absorption $M / \kappa < \sqrt{3}$
  (`pml_elliptic_of_moderate_absorption`) yields global ellipticity.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_09834

open MeasureTheory Filter Set Metric
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator NNReal Topology Interval
open scoped ComplexOrder

section GeometricMedia

/-- Open spherical annulus $\{x \in \mathbb{R}^3 \mid R_1 < \|x\| < R_2\}$. -/
def annulus3 (R₁ R₂ : ℝ) : Set Euclid3 := {x : Euclid3 | R₁ < ‖x‖ ∧ ‖x‖ < R₂}
lemma annulus3_def (R₁ R₂ : ℝ) :
    annulus3 R₁ R₂ = {x : Euclid3 | R₁ < ‖x‖ ∧ ‖x‖ < R₂} := rfl
@[simp, grind =] lemma mem_annulus3_iff (R₁ R₂ : ℝ) (x : Euclid3) :
    x ∈ annulus3 R₁ R₂ ↔ R₁ < ‖x‖ ∧ ‖x‖ < R₂ := Iff.rfl

lemma isOpen_annulus3 (R₁ R₂ : ℝ) : IsOpen (annulus3 R₁ R₂) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

lemma isBounded_annulus3 (R₁ R₂ : ℝ) : Bornology.IsBounded (annulus3 R₁ R₂) :=
  isBounded_ball.subset fun _ hx ↦ by
    rw [mem_ball_zero_iff]; exact hx.2.trans_le (le_max_left R₂ 1)

lemma nonempty_annulus3 {R₁ R₂ : ℝ} (h1 : 0 ≤ R₁) (h12 : R₁ < R₂) :
    (annulus3 R₁ R₂).Nonempty := by
  let r : ℝ := (R₁ + R₂) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  refine ⟨r • EuclideanSpace.single 0 (1 : ℝ), ?_⟩
  have hnorm : ‖r • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, PiLp.norm_single, norm_one, mul_one]
  rw [mem_annulus3_iff, hnorm]
  dsimp [r]; exact ⟨by linarith, by linarith⟩

lemma euclidNormR_ofLp (x : Euclid3) : Electromagnetism.euclidNormR x.ofLp = ‖x‖ := by
  have h1 : (Electromagnetism.euclidNormR x.ofLp) ^ 2 = ‖x‖ ^ 2 := by
    rw [Electromagnetism.euclidNormR_sq, Electromagnetism.normSqR_eq_sum_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [← Real.sqrt_sq (Electromagnetism.euclidNormR_nonneg x.ofLp), ← Real.sqrt_sq (norm_nonneg x),
    h1]

lemma unitRadialNormal_ofLp (x : Euclid3) :
    Electromagnetism.unitRadialNormal x.ofLp = (‖x‖⁻¹ • x).ofLp := by
  rw [Electromagnetism.unitRadialNormal_def, euclidNormR_ofLp]; rfl

lemma mem_annulus3_iff_mem_sphericalAnnulus (R₁ R₂ : ℝ) (x : Euclid3) :
    x ∈ annulus3 R₁ R₂ ↔ x.ofLp ∈ Electromagnetism.sphericalAnnulus R₁ R₂ := by
  rw [mem_annulus3_iff, Electromagnetism.mem_sphericalAnnulus_iff, euclidNormR_ofLp]

/-- Entrywise conversion of a real $3 \times 3$ matrix into $\mathbb{C}^{3 \times 3}$. -/
def realToComplexMat3 (A : Electromagnetism.Mat3R) : Matrix (Fin 3) (Fin 3) ℂ :=
  Electromagnetism.realToComplexMat A
lemma realToComplexMat3_def (A : Electromagnetism.Mat3R) :
    realToComplexMat3 A = Electromagnetism.realToComplexMat A := rfl
@[simp, grind =] lemma realToComplexMat3_apply (A : Electromagnetism.Mat3R) (i j : Fin 3) :
    realToComplexMat3 A i j = (A i j : ℂ) := rfl

/-- Spherical radial-angular tensor
$(s_2(\|x\|)^2 / s_1(\|x\|)) P_r(x) + s_1(\|x\|) P_\theta(x)$. -/
def sphericalLambda (s₁ s₂ : ℝ → ℂ) (x : Euclid3) : Matrix (Fin 3) (Fin 3) ℂ :=
  (s₂ ‖x‖ ^ 2 / s₁ ‖x‖) • realToComplexMat3 (Electromagnetism.radialProj x.ofLp) +
    (s₁ ‖x‖) • realToComplexMat3 (Electromagnetism.angularProj x.ofLp)
lemma sphericalLambda_def (s₁ s₂ : ℝ → ℂ) (x : Euclid3) :
    sphericalLambda s₁ s₂ x =
      (s₂ ‖x‖ ^ 2 / s₁ ‖x‖) • realToComplexMat3 (Electromagnetism.radialProj x.ofLp) +
        (s₁ ‖x‖) • realToComplexMat3 (Electromagnetism.angularProj x.ofLp) := rfl
@[simp, grind =] lemma sphericalLambda_apply (s₁ s₂ : ℝ → ℂ) (x : Euclid3) (i j : Fin 3) :
    sphericalLambda s₁ s₂ x i j =
      (s₂ ‖x‖ ^ 2 / s₁ ‖x‖) * (Electromagnetism.radialProj x.ofLp i j : ℂ) +
        (s₁ ‖x‖) * (Electromagnetism.angularProj x.ofLp i j : ℂ) := rfl

/-- Explicit radial-tangential unitary matrix $U(x)$ at $x \in \mathbb{R}^3 \setminus \{0\}$. -/
def sphericalLambdaUnitary (x : Euclid3) : Matrix (Fin 3) (Fin 3) ℂ :=
  let ν : Euclid3 := ‖x‖⁻¹ • x
  let b : Fin 3 → Euclid3 := ![ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν]
  Matrix.of fun i j ↦ (b j i : ℂ)
lemma sphericalLambdaUnitary_def (x : Euclid3) :
    sphericalLambdaUnitary x =
      let ν : Euclid3 := ‖x‖⁻¹ • x
      let b : Fin 3 → Euclid3 := ![ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν]
      Matrix.of fun i j ↦ (b j i : ℂ) := rfl
@[simp, grind =] lemma sphericalLambdaUnitary_apply (x : Euclid3) (i j : Fin 3) :
    sphericalLambdaUnitary x i j =
      ((![‖x‖⁻¹ • x, canonicalTangentVec1 (‖x‖⁻¹ • x),
        canonicalTangentVec2 (‖x‖⁻¹ • x)] j i : ℝ) : ℂ) := rfl

private lemma inner_euclid3_eq_sum (u v : Euclid3) :
    ⟪u, v⟫_ℝ = ∑ k : Fin 3, u k * v k := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- For any nonzero $x \in \mathbb{R}^3$, the radial-tangential frame matrix
`sphericalLambdaUnitary x` belongs to the complex unitary group $\mathrm{U}(3)$. -/
theorem sphericalLambdaUnitary_mem_unitaryGroup {x : Euclid3} (hx : x ≠ 0) :
    sphericalLambdaUnitary x ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  let ν : Euclid3 := ‖x‖⁻¹ • x
  have hν_norm : ‖ν‖ = 1 := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have horth := canonicalTangentFrame_orthonormal_of_norm_eq_one hν_norm
  let b : Fin 3 → Euclid3 := ![ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν]
  have hdot : ∀ i j : Fin 3, ⟪b i, b j⟫_ℝ = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [b, hν_norm, horth.1, horth.2.1, horth.2.2.1, horth.2.2.2.1, horth.2.2.2.2,
        real_inner_comm]
  have hstar_mul : star (sphericalLambdaUnitary x) * sphericalLambdaUnitary x = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.star_apply, sphericalLambdaUnitary_apply, RCLike.star_def,
      Complex.conj_ofReal, Matrix.one_apply]
    change ∑ k : Fin 3, (b i k : ℂ) * (b j k : ℂ) = if i = j then 1 else 0
    have hsum : (∑ k : Fin 3, (b i k : ℂ) * (b j k : ℂ)) = ((⟪b i, b j⟫_ℝ : ℝ) : ℂ) := by
      rw [inner_euclid3_eq_sum]; push_cast; rfl
    rw [hsum, hdot i j]; split_ifs <;> simp
  exact (Matrix.mem_unitaryGroup_iff').mpr hstar_mul

/-- Unitary diagonalization of `sphericalLambda s₁ s₂ x` for $x \neq 0$ by
`sphericalLambdaUnitary x`, yielding eigenvalues $s_2(\|x\|)^2 / s_1(\|x\|)$, $s_1(\|x\|)$, and
$s_1(\|x\|)$. -/
theorem sphericalLambda_unitary_diagonal (s₁ s₂ : ℝ → ℂ) {x : Euclid3} (hx : x ≠ 0) :
    star (sphericalLambdaUnitary x) * sphericalLambda s₁ s₂ x * sphericalLambdaUnitary x =
      Matrix.diagonal ![s₂ ‖x‖ ^ 2 / s₁ ‖x‖, s₁ ‖x‖, s₁ ‖x‖] := by
  let U := sphericalLambdaUnitary x
  let ν : Euclid3 := ‖x‖⁻¹ • x
  have hν_norm : ‖ν‖ = 1 := by
    have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
  have horth := canonicalTangentFrame_orthonormal_of_norm_eq_one hν_norm
  let b : Fin 3 → Euclid3 := ![ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν]
  have hdot0 : ∀ j : Fin 3, ⟪ν, b j⟫_ℝ = if j = 0 then 1 else 0 := fun j ↦ by
    fin_cases j <;> simp [b, hν_norm, horth.2.2.1, horth.2.2.2.1]
  have hPr_eq : Electromagnetism.radialProj x.ofLp = Matrix.of fun p q ↦ ν p * ν q := by
    ext p q; simp [Electromagnetism.radialProj_apply, unitRadialNormal_ofLp, ν]
  have hPr_diag : star U * realToComplexMat3 (Electromagnetism.radialProj x.ofLp) * U =
      Matrix.diagonal ![1, 0, 0] := by
    ext i j
    simp only [U, Matrix.mul_apply, Matrix.star_apply, sphericalLambdaUnitary_apply,
      RCLike.star_def, Complex.conj_ofReal, realToComplexMat3_apply, hPr_eq, Matrix.of_apply]
    have hsum : (∑ k_1 : Fin 3, (∑ k : Fin 3,
        ((![ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν] i).ofLp k : ℂ) *
          ((ν.ofLp k * ν.ofLp k_1 : ℝ) : ℂ)) *
        ((![ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν] j).ofLp k_1 : ℂ)) =
        ((⟪ν, b i⟫_ℝ : ℝ) : ℂ) * ((⟪ν, b j⟫_ℝ : ℝ) : ℂ) := by
      have hinner : ∀ k_1 : Fin 3, (∑ k : Fin 3,
          ((b i).ofLp k : ℂ) * ((ν.ofLp k * ν.ofLp k_1 : ℝ) : ℂ)) =
          ((⟪ν, b i⟫_ℝ : ℝ) : ℂ) * (ν.ofLp k_1 : ℂ) := fun k_1 ↦ by
        rw [inner_euclid3_eq_sum]; push_cast; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      change (∑ k_1 : Fin 3, (∑ k : Fin 3,
        ((b i).ofLp k : ℂ) * ((ν.ofLp k * ν.ofLp k_1 : ℝ) : ℂ)) * ((b j).ofLp k_1 : ℂ)) = _
      simp_rw [hinner, mul_assoc]
      rw [← Finset.mul_sum]; congr 1
      rw [inner_euclid3_eq_sum]; push_cast; rfl
    change (∑ k_1 : Fin 3, (∑ k : Fin 3,
        ((![ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν] i).ofLp k : ℂ) *
          ((ν.ofLp k * ν.ofLp k_1 : ℝ) : ℂ)) *
        ((![ν, canonicalTangentVec1 ν, canonicalTangentVec2 ν] j).ofLp k_1 : ℂ)) = _
    rw [hsum, hdot0 i, hdot0 j]
    fin_cases i <;> fin_cases j <;> simp
  have hU_mul : star U * U = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp (sphericalLambdaUnitary_mem_unitaryGroup hx)
  have hPθ_eq : realToComplexMat3 (Electromagnetism.angularProj x.ofLp) =
      1 - realToComplexMat3 (Electromagnetism.radialProj x.ofLp) := by
    ext i j; simp [Electromagnetism.angularProj_apply, Matrix.one_apply]; split_ifs <;> simp
  have hPθ_diag : star U * realToComplexMat3 (Electromagnetism.angularProj x.ofLp) * U =
      Matrix.diagonal ![0, 1, 1] := by
    rw [hPθ_eq, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_mul, hPr_diag]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [sphericalLambda_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, hPr_diag, hPθ_diag]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For arbitrary radial-angular profiles `s₁` and `s₂` and every $x \in \mathbb{R}^3$, the
tensor `sphericalLambda s₁ s₂ x` is normal (`IsStarNormal`). -/
theorem sphericalLambda_isStarNormal (s₁ s₂ : ℝ → ℂ) (x : Euclid3) :
    IsStarNormal (sphericalLambda s₁ s₂ x) := by
  by_cases hx : x = 0
  · subst hx
    have heq : sphericalLambda s₁ s₂ 0 = (s₁ 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
      ext i j
      simp only [sphericalLambda_apply, norm_zero, WithLp.ofLp_zero,
        Electromagnetism.radialProj_apply, Electromagnetism.unitRadialNormal_zero, Pi.zero_apply,
        mul_zero, Complex.ofReal_zero, Electromagnetism.angularProj_apply, sub_zero, zero_add,
        Matrix.smul_apply, smul_eq_mul, mul_eq_mul_left_iff]
      left; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    rw [heq]; refine ⟨?_⟩
    change star ((s₁ 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        ((s₁ 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      ((s₁ 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) *
        star ((s₁ 0) • (1 : Matrix (Fin 3) (Fin 3) ℂ))
    simp only [star_smul, star_one, Matrix.mul_smul, mul_one, smul_smul, mul_comm]
  · have hU := sphericalLambdaUnitary_mem_unitaryGroup hx
    have hd := sphericalLambda_unitary_diagonal s₁ s₂ hx
    let U := sphericalLambdaUnitary x
    let D := Matrix.diagonal ![s₂ ‖x‖ ^ 2 / s₁ ‖x‖, s₁ ‖x‖, s₁ ‖x‖]
    have hU1 : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    have hU2 : star U * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
    have hA : sphericalLambda s₁ s₂ x = U * D * star U := by
      calc sphericalLambda s₁ s₂ x
        _ = (U * star U) * sphericalLambda s₁ s₂ x * (U * star U) := by
            rw [hU1, Matrix.one_mul, Matrix.mul_one]
        _ = U * (star U * sphericalLambda s₁ s₂ x * U) * star U := by
            simp only [Matrix.mul_assoc]
        _ = U * D * star U := by rw [hd]
    have hstarA : star (sphericalLambda s₁ s₂ x) = U * star D * star U := by
      rw [hA]; simp only [star_mul, star_star, Matrix.mul_assoc]
    have hD_comm : D * star D = star D * D := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [D, mul_comm]
    refine ⟨?_⟩
    change star (sphericalLambda s₁ s₂ x) * sphericalLambda s₁ s₂ x =
      sphericalLambda s₁ s₂ x * star (sphericalLambda s₁ s₂ x)
    calc star (sphericalLambda s₁ s₂ x) * sphericalLambda s₁ s₂ x
      _ = (U * star D * star U) * (U * D * star U) := by rw [hstarA, hA]
      _ = U * (star D * (star U * U) * D) * star U := by simp only [Matrix.mul_assoc]
      _ = U * (star D * D) * star U := by rw [hU2, Matrix.mul_one]
      _ = U * (D * star D) * star U := by rw [← hD_comm]
      _ = U * (D * (star U * U) * star D) * star U := by rw [hU2, Matrix.mul_one]
      _ = (U * D * star U) * (U * star D * star U) := by simp only [Matrix.mul_assoc]
      _ = sphericalLambda s₁ s₂ x * star (sphericalLambda s₁ s₂ x) := by rw [← hA, ← hstarA]

private lemma norm_toVecC_mulVec_of_unitary {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (v : EuclideanSpace ℂ (Fin d)) :
    ‖toVecC (U *ᵥ v.ofLp)‖ = ‖v‖ := by
  let z : EuclideanSpace ℂ (Fin d) := toVecC (U *ᵥ v.ofLp)
  have h1 : star U * 1 * U = Matrix.diagonal (fun _ ↦ (1 : ℂ)) := by
    rw [Matrix.mul_one, (Matrix.mem_unitaryGroup_iff').mp hU]
    ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
  have hnorm := (re_exp_mul_inner_mulVec_of_unitary_diagonal hU h1 0 z).1
  have hinv : toVecC (star U *ᵥ z.ofLp) = v := by
    apply WithLp.ofLp_injective
    rw [ofLp_toVecC, ofLp_toVecC, Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff').mp hU,
      Matrix.one_mulVec]
  rw [hinv] at hnorm
  exact hnorm.symm

lemma norm_sphericalLambda_le {s₁ s₂ : ℝ → ℂ} {x : Euclid3} (hx : x ≠ 0) {M : ℝ}
    (h1 : ‖s₂ ‖x‖ ^ 2 / s₁ ‖x‖‖ ≤ M) (h2 : ‖s₁ ‖x‖‖ ≤ M) :
    ‖sphericalLambda s₁ s₂ x‖ ≤ M := by
  have hM : 0 ≤ M := (norm_nonneg _).trans h2
  refine opNorm_le_of_mulVec_bound hM fun z ↦ ?_
  let U := sphericalLambdaUnitary x
  have hU := sphericalLambdaUnitary_mem_unitaryGroup hx
  have hd := sphericalLambda_unitary_diagonal s₁ s₂ hx
  let eig : Fin 3 → ℂ := ![s₂ ‖x‖ ^ 2 / s₁ ‖x‖, s₁ ‖x‖, s₁ ‖x‖]
  let w : Vec3C := toVecC (star U *ᵥ z.ofLp)
  have hw_norm : ‖w‖ = ‖z‖ := (re_exp_mul_inner_mulVec_of_unitary_diagonal hU hd 0 z).1
  have hU1 : U * star U = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hAU : sphericalLambda s₁ s₂ x * U = U * Matrix.diagonal eig := by
    rw [← hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hU1, Matrix.one_mul]
  have hact : toVecC (sphericalLambda s₁ s₂ x *ᵥ z.ofLp) =
      toVecC (U *ᵥ (toVecC (Matrix.diagonal eig *ᵥ w.ofLp)).ofLp) := by
    apply WithLp.ofLp_injective
    calc (toVecC (sphericalLambda s₁ s₂ x *ᵥ z.ofLp)).ofLp
      _ = (sphericalLambda s₁ s₂ x * 1) *ᵥ z.ofLp := by rw [ofLp_toVecC, Matrix.mul_one]
      _ = (sphericalLambda s₁ s₂ x * (U * star U)) *ᵥ z.ofLp := by rw [hU1]
      _ = (U * Matrix.diagonal eig * star U) *ᵥ z.ofLp := by rw [← Matrix.mul_assoc, hAU]
      _ = _ := by simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have heig_le : ‖eig‖ ≤ M := (pi_norm_le_iff_of_nonneg hM).mpr fun i ↦ by
    fin_cases i
    · simpa [eig] using h1
    · simpa [eig] using h2
    · simpa [eig] using h2
  rw [hact, norm_toVecC_mulVec_of_unitary hU]
  calc ‖toVecC (Matrix.diagonal eig *ᵥ w.ofLp)‖
    _ ≤ ‖Matrix.diagonal eig‖ * ‖w‖ := norm_toVecC_mulVec_le (Matrix.diagonal eig) w
    _ = ‖eig‖ * ‖z‖ := by rw [Matrix.l2_opNorm_diagonal, hw_norm]
    _ ≤ M * ‖z‖ := mul_le_mul_of_nonneg_right heig_le (norm_nonneg z)

private lemma aestronglyMeasurable_sphericalLambda {D : Set Euclid3} {s₁ s₂ : ℝ → ℂ}
    (hs₁ : Measurable s₁) (hs₂ : Measurable s₂) :
    AEStronglyMeasurable (sphericalLambda s₁ s₂) (volume.restrict D) := by
  have hnorm : Measurable (fun x : Euclid3 ↦ ‖x‖) := continuous_norm.measurable
  have hcomp : ∀ k : Fin 3, Measurable (fun x : Euclid3 ↦ (‖x‖⁻¹ * x k : ℂ)) := fun k ↦
    (Complex.continuous_ofReal.measurable.comp hnorm.inv).mul
      (Complex.continuous_ofReal.measurable.comp
        (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).measurable)
  have hrad_e : ∀ i j : Fin 3, Measurable (fun x : Euclid3 ↦
      (Electromagnetism.radialProj x.ofLp i j : ℂ)) := fun i j ↦ by
    have heq : (fun x : Euclid3 ↦ (Electromagnetism.radialProj x.ofLp i j : ℂ)) =
        fun x ↦ (‖x‖⁻¹ * x i : ℂ) * (‖x‖⁻¹ * x j : ℂ) := by
      ext x; simp [Electromagnetism.radialProj_apply, unitRadialNormal_ofLp]
    rw [heq]; exact (hcomp i).mul (hcomp j)
  have hang_e : ∀ i j : Fin 3, Measurable (fun x : Euclid3 ↦
      (Electromagnetism.angularProj x.ofLp i j : ℂ)) := fun i j ↦ by
    have heq : (fun x : Euclid3 ↦ (Electromagnetism.angularProj x.ofLp i j : ℂ)) =
        fun x ↦ ((1 : Electromagnetism.Mat3R) i j : ℂ) -
          (Electromagnetism.radialProj x.ofLp i j : ℂ) := by
      ext x; simp [Electromagnetism.angularProj_apply]
    rw [heq]; exact measurable_const.sub (hrad_e i j)
  have hentry : Measurable (fun x : Euclid3 ↦ fun i j : Fin 3 ↦
      sphericalLambda s₁ s₂ x i j) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [sphericalLambda_apply]
    exact ((((hs₂.comp hnorm).pow_const 2).div (hs₁.comp hnorm)).mul (hrad_e i j)).add
      ((hs₁.comp hnorm).mul (hang_e i j))
  have hcont : Continuous (Matrix.of : (Fin 3 → Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact (hcont.comp_aestronglyMeasurable hentry.aestronglyMeasurable).congr
    (ae_of_all _ fun _ ↦ rfl)

/-- Cloak radial coefficient $s_1(r) = 1 / (1 - R_1 / R_2)$. -/
def cloakS1 (R₁ R₂ _r : ℝ) : ℝ := 1 / (1 - R₁ / R₂)
lemma cloakS1_def (R₁ R₂ r : ℝ) : cloakS1 R₁ R₂ r = 1 / (1 - R₁ / R₂) := rfl
@[simp, grind =] lemma cloakS1_apply (R₁ R₂ r : ℝ) :
    cloakS1 R₁ R₂ r = 1 / (1 - R₁ / R₂) := rfl

/-- Cloak angular coefficient $s_2(r) = (1 - R_1 / r) / (1 - R_1 / R_2)$. -/
def cloakS2 (R₁ R₂ r : ℝ) : ℝ := (1 - R₁ / r) / (1 - R₁ / R₂)
lemma cloakS2_def (R₁ R₂ r : ℝ) : cloakS2 R₁ R₂ r = (1 - R₁ / r) / (1 - R₁ / R₂) := rfl
@[simp, grind =] lemma cloakS2_apply (R₁ R₂ r : ℝ) :
    cloakS2 R₁ R₂ r = (1 - R₁ / r) / (1 - R₁ / R₂) := rfl

/-- On the spherical annulus $R_1 < \|x\| < R_2$ (with $0 < R_1 < R_2$), the radial blow-up
push-forward of the identity tensor coincides with `sphericalLambda` for the cloak profiles
`cloakS1` and `cloakS2`. -/
theorem pushforward_one_radialBlowUp_eq_sphericalLambda {R₁ R₂ : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) {x : Euclid3} (hx : x.ofLp ∈ Electromagnetism.sphericalAnnulus R₁ R₂) :
    realToComplexMat3 (Electromagnetism.pushforwardTensor
      (Electromagnetism.radialBlowUpInv R₁ (1 - R₁ / R₂))
      (Electromagnetism.radialBlowUpJacobian R₁ (1 - R₁ / R₂))
      (fun _ ↦ 1) x.ofLp) =
      sphericalLambda (fun r ↦ (cloakS1 R₁ R₂ r : ℂ))
        (fun r ↦ (cloakS2 R₁ R₂ r : ℂ)) x := by
  have hx_mem : x ∈ annulus3 R₁ R₂ := (mem_annulus3_iff_mem_sphericalAnnulus R₁ R₂ x).mpr hx
  have hx_pos : 0 < ‖x‖ := hR₁.trans hx_mem.1
  have hx_ne : x.ofLp ≠ 0 := fun h0 ↦ by
    have : x = 0 := WithLp.ofLp_injective (p := 2) h0; rw [this, norm_zero] at hx_pos; linarith
  have hb_pos : 0 < 1 - R₁ / R₂ := sub_pos.mpr ((div_lt_one (hR₁.trans hR₁₂)).mpr hR₁₂)
  have hxa : R₁ < Electromagnetism.euclidNormR x.ofLp := by rw [euclidNormR_ofLp]; exact hx_mem.1
  rw [Electromagnetism.pushforward_one_radialBlowUp hx_ne hb_pos hxa, realToComplexMat3_def,
    Electromagnetism.realToComplexMat_add, Electromagnetism.realToComplexMat_smul,
    Electromagnetism.realToComplexMat_smul, sphericalLambda_def, realToComplexMat3_def,
    realToComplexMat3_def, euclidNormR_ofLp]
  have hc1 : (((1 - R₁ / R₂) * ((‖x‖ - R₁) / ((1 - R₁ / R₂) * ‖x‖)) ^ 2 : ℝ) : ℂ) =
      (cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ) := by
    norm_cast; simp only [cloakS2_apply, cloakS1_apply]; field_simp [hb_pos.ne', hx_pos.ne']
  have hc2 : (((1 - R₁ / R₂)⁻¹ : ℝ) : ℂ) = (cloakS1 R₁ R₂ ‖x‖ : ℂ) := by
    simp [cloakS1_apply]
  rw [hc1, hc2]

private lemma hermitian_eigenvalues_bounds_of_unitary_diagonal {d : ℕ}
    {A U : Matrix (Fin d) (Fin d) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {eig : Fin d → ℝ} (hdiag : star U * A * U = Matrix.diagonal (fun i ↦ (eig i : ℂ)))
    (hH : A.IsHermitian) {c_min c_max : ℝ} (hbd : ∀ i : Fin d, eig i ∈ Set.Icc c_min c_max)
    (i : Fin d) : hH.eigenvalues i ∈ Set.Icc c_min c_max := by
  let z : EuclideanSpace ℂ (Fin d) :=
    toVecC ((hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ
      (EuclideanSpace.single i (1 : ℂ)).ofLp)
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_toVecC_mulVec_of_unitary hH.eigenvectorUnitary.2]; simp
  have hHd : star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) * A *
      (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) =
      Matrix.diagonal (fun j ↦ (hH.eigenvalues j : ℂ)) := by
    simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have hqH := (re_exp_mul_inner_mulVec_of_unitary_diagonal hH.eigenvectorUnitary.2 hHd 0 z).2
  have hwH : toVecC (star (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) *ᵥ z.ofLp) =
      EuclideanSpace.single i 1 := by
    apply WithLp.ofLp_injective
    rw [ofLp_toVecC, ofLp_toVecC, Matrix.mulVec_mulVec,
      (Matrix.mem_unitaryGroup_iff').mp hH.eigenvectorUnitary.2, Matrix.one_mulVec]
  rw [hwH] at hqH
  have heig_eq : Complex.re (Complex.exp (Complex.I * (0 : ℝ)) *
      ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ) = hH.eigenvalues i := by
    rw [hqH, Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]; simp
  obtain ⟨hw_norm, hqU⟩ := re_exp_mul_inner_mulVec_of_unitary_diagonal hU hdiag 0 z
  let w := toVecC (star U *ᵥ z.ofLp)
  have hw_sum : ∑ j : Fin d, ‖w j‖ ^ 2 = 1 := by
    rw [← EuclideanSpace.norm_sq_eq w, hw_norm, hz_norm, one_pow]
  have hqU' : Complex.re (Complex.exp (Complex.I * (0 : ℝ)) * ⟪z, toVecC (A *ᵥ z.ofLp)⟫_ℂ) =
      ∑ j : Fin d, ‖w j‖ ^ 2 * eig j := by
    rw [hqU]; exact Finset.sum_congr rfl fun j _ ↦ by simp [w]
  rw [← heig_eq, hqU']
  refine ⟨?_, ?_⟩
  · calc c_min = ∑ j : Fin d, ‖w j‖ ^ 2 * c_min := by rw [← Finset.sum_mul, hw_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbd j).1 (sq_nonneg _)
  · calc _ ≤ ∑ j : Fin d, ‖w j‖ ^ 2 * c_max :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hbd j).2 (sq_nonneg _)
      _ = c_max := by rw [← Finset.sum_mul, hw_sum, one_mul]

private lemma sphericalLambda_isHermitian_of_real {s₁ s₂ : ℝ → ℂ} {x : Euclid3}
    (h1 : (s₁ ‖x‖).im = 0) (h2 : (s₂ ‖x‖).im = 0) :
    (sphericalLambda s₁ s₂ x).IsHermitian := by
  have hs1 : star (s₁ ‖x‖) = s₁ ‖x‖ := Complex.ext (by simp) (by simp [h1])
  have hs2 : star (s₂ ‖x‖) = s₂ ‖x‖ := Complex.ext (by simp) (by simp [h2])
  have hrad_conj : star (s₂ ‖x‖ ^ 2 / s₁ ‖x‖) = s₂ ‖x‖ ^ 2 / s₁ ‖x‖ := by
    rw [star_div₀, star_pow, hs1, hs2]
  ext i j
  simp only [Matrix.conjTranspose_apply, sphericalLambda_apply, star_add, star_mul,
    RCLike.star_def, Complex.conj_ofReal]
  have hr_sym : Electromagnetism.radialProj x.ofLp j i = Electromagnetism.radialProj x.ofLp i j :=
    congrFun (congrFun (Electromagnetism.radialProj_transpose x.ofLp) i) j
  have ha_sym : Electromagnetism.angularProj x.ofLp j i = Electromagnetism.angularProj x.ofLp i j :=
    congrFun (congrFun (Electromagnetism.angularProj_transpose x.ofLp) i) j
  rw [hr_sym, ha_sym]
  change (Electromagnetism.radialProj x.ofLp i j : ℂ) * star (s₂ ‖x‖ ^ 2 / s₁ ‖x‖) +
      (Electromagnetism.angularProj x.ofLp i j : ℂ) * star (s₁ ‖x‖) = _
  rw [hrad_conj, hs1]; ring

/-- On the spherical annulus $R_1 < \|x\| < R_2$ ($0 < R_1 < R_2$), the ideal cloak tensor built
from `cloakS1` and `cloakS2` is pointwise Hermitian positive definite and belongs to $L^\infty$,
yet is not elliptic on the shell. -/
theorem cloak_hermitian_posDef_and_not_elliptic {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) :
    let D := annulus3 R₁ R₂
    let Λ := sphericalLambda (fun r ↦ (cloakS1 R₁ R₂ r : ℂ))
      (fun r ↦ (cloakS2 R₁ R₂ r : ℂ))
    (∀ x ∈ D, (Λ x).IsHermitian ∧ (Λ x).PosDef ∧
      (∀ h : (Λ x).IsHermitian, ∀ i : Fin 3, 0 < h.eigenvalues i)) ∧
      MemTensorLInf D Λ ∧ ¬ IsEllipticTensor D Λ := by
  intro D Λ
  have hb_pos : 0 < 1 - R₁ / R₂ := sub_pos.mpr ((div_lt_one (hR₁.trans hR₁₂)).mpr hR₁₂)
  have hherm : ∀ x ∈ D, (Λ x).IsHermitian := fun x _ ↦
    sphericalLambda_isHermitian_of_real (Complex.ofReal_im _) (Complex.ofReal_im _)
  have heig_pos : ∀ x ∈ D, ∀ h : (Λ x).IsHermitian, ∀ i : Fin 3, 0 < h.eigenvalues i := by
    intro x hx hH i
    have hx_pos : 0 < ‖x‖ := hR₁.trans hx.1
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    let eig : Fin 3 → ℝ :=
      ![cloakS2 R₁ R₂ ‖x‖ ^ 2 / cloakS1 R₁ R₂ ‖x‖, cloakS1 R₁ R₂ ‖x‖, cloakS1 R₁ R₂ ‖x‖]
    have hs1_pos : 0 < cloakS1 R₁ R₂ ‖x‖ := div_pos zero_lt_one hb_pos
    have hs2_pos : 0 < cloakS2 R₁ R₂ ‖x‖ :=
      div_pos (sub_pos.mpr ((div_lt_one hx_pos).mpr hx.1)) hb_pos
    have hdiag : star (sphericalLambdaUnitary x) * Λ x * sphericalLambdaUnitary x =
        Matrix.diagonal (fun j ↦ (eig j : ℂ)) := by
      convert sphericalLambda_unitary_diagonal (fun r ↦ (cloakS1 R₁ R₂ r : ℂ))
        (fun r ↦ (cloakS2 R₁ R₂ r : ℂ)) hx_ne using 2
      ext j; fin_cases j <;> simp [eig]
    let c_min := min (eig 0) (min (eig 1) (eig 2))
    let c_max := max (eig 0) (max (eig 1) (eig 2))
    have hc_pos : 0 < c_min := lt_min (div_pos (sq_pos_of_pos hs2_pos) hs1_pos)
      (lt_min hs1_pos hs1_pos)
    have hmem_Icc := hermitian_eigenvalues_bounds_of_unitary_diagonal
      (sphericalLambdaUnitary_mem_unitaryGroup hx_ne) hdiag hH (c_min := c_min) (c_max := c_max)
      (fun j ↦ by fin_cases j <;> simp [c_min, c_max]) i
    exact hc_pos.trans_le hmem_Icc.1
  have hmem : MemTensorLInf D Λ := by
    have hs1_meas : Measurable (fun r ↦ (cloakS1 R₁ R₂ r : ℂ)) := by
      simp only [cloakS1_apply]; exact measurable_const
    have hs2_meas : Measurable (fun r ↦ (cloakS2 R₁ R₂ r : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((measurable_const.sub (measurable_const.div measurable_id)).div_const _)
    refine memTensorLInfOn_iff_exists_ae_le.mpr
      ⟨aestronglyMeasurable_sphericalLambda hs1_meas hs2_meas,
        max 1 (1 / (1 - R₁ / R₂)), ?_⟩
    filter_upwards [ae_restrict_mem (isOpen_annulus3 R₁ R₂).measurableSet] with x hx
    have hx_pos : 0 < ‖x‖ := hR₁.trans hx.1
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hs2_nn : 0 ≤ cloakS2 R₁ R₂ ‖x‖ :=
      (div_pos (sub_pos.mpr ((div_lt_one hx_pos).mpr hx.1)) hb_pos).le
    have hs2_le : cloakS2 R₁ R₂ ‖x‖ ≤ 1 := by
      rw [cloakS2_apply, div_le_one hb_pos]
      exact sub_le_sub_left (div_le_div_of_nonneg_left hR₁.le hx_pos hx.2.le) 1
    have hrad_le : ‖(cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ)‖ ≤
        max 1 (1 / (1 - R₁ / R₂)) := by
      have hb_ne : (1 - R₁ / R₂) ≠ 0 := hb_pos.ne'
      have hval : (cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ) =
          (((1 - R₁ / ‖x‖) ^ 2 / (1 - R₁ / R₂) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
        congr 1; simp only [cloakS2_apply, cloakS1_apply]; field_simp [hb_ne]
      have hsub_nn : 0 ≤ 1 - R₁ / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr hx.1.le)
      have hsub_le : 1 - R₁ / ‖x‖ ≤ 1 := sub_le_self _ (div_nonneg hR₁.le hx_pos.le)
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hb_pos.le)]
      calc (1 - R₁ / ‖x‖) ^ 2 / (1 - R₁ / R₂)
        _ ≤ 1 / (1 - R₁ / R₂) :=
            div_le_div_of_nonneg_right (pow_le_one₀ (n := 2) hsub_nn hsub_le) hb_pos.le
        _ ≤ max 1 (1 / (1 - R₁ / R₂)) := le_max_right _ _
    have hang_le : ‖(cloakS1 R₁ R₂ ‖x‖ : ℂ)‖ ≤ max 1 (1 / (1 - R₁ / R₂)) := by
      rw [cloakS1_apply, Complex.norm_real, Real.norm_of_nonneg (div_pos zero_lt_one hb_pos).le]
      exact le_max_right _ _
    exact norm_sphericalLambda_le hx_ne hrad_le hang_le
  refine ⟨fun x hx ↦ ⟨hherm x hx, (hherm x hx).posDef_iff_eigenvalues_pos.mpr
    (heig_pos x hx (hherm x hx)), heig_pos x hx⟩, hmem, ?_⟩
  rintro ⟨_, θ, c, hc_pos, hae⟩
  let b : ℝ := 1 - R₁ / R₂
  let ε₁ : ℝ := min ((R₂ - R₁) / 2) (R₁ * Real.sqrt (c * b / 2))
  have hε₁_pos : 0 < ε₁ := lt_min (by linarith)
    (mul_pos hR₁ (Real.sqrt_pos.mpr (div_pos (mul_pos hc_pos hb_pos) two_pos)))
  have hε₁_le : ε₁ ≤ (R₂ - R₁) / 2 := min_le_left _ _
  let U_small : Set Euclid3 := {x : Euclid3 | R₁ < ‖x‖ ∧ ‖x‖ < R₁ + ε₁}
  have hU_open : IsOpen U_small :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU_sub : U_small ⊆ D := fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩
  have hU_meas : volume.restrict D U_small ≠ 0 := by
    rw [Measure.restrict_apply hU_open.measurableSet, Set.inter_eq_left.mpr hU_sub]
    exact (hU_open.measure_pos volume (nonempty_annulus3 hR₁.le (by linarith))).ne'
  have hex : ∃ x ∈ U_small, ∀ z : Vec3C,
      c * ‖z‖ ^ 2 ≤ Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (Λ x *ᵥ z.ofLp)⟫_ℂ) := by
    by_contra hno; push Not at hno
    exact hU_meas (measure_mono_null (fun x hx ↦ by simpa using hno x hx) (ae_iff.mp hae))
  obtain ⟨x, hxU, hxz⟩ := hex
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hR₁.trans hxU.1)
  let U := sphericalLambdaUnitary x
  have hU_unit := sphericalLambdaUnitary_mem_unitaryGroup hx_ne
  let z : Vec3C := toVecC (U *ᵥ (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)).ofLp)
  have hz_norm : ‖z‖ = 1 := by
    rw [norm_toVecC_mulVec_of_unitary hU_unit]; simp
  have hdiag := sphericalLambda_unitary_diagonal (fun r ↦ (cloakS1 R₁ R₂ r : ℂ))
    (fun r ↦ (cloakS2 R₁ R₂ r : ℂ)) hx_ne
  have hquad := (re_exp_mul_inner_mulVec_of_unitary_diagonal hU_unit hdiag θ z).2
  have hw_eq : toVecC (star U *ᵥ z.ofLp) = EuclideanSpace.single 0 1 := by
    apply WithLp.ofLp_injective
    rw [ofLp_toVecC, ofLp_toVecC, Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff').mp hU_unit,
      Matrix.one_mulVec]
  rw [hw_eq, Fin.sum_univ_three] at hquad
  have hle_eig : c ≤ ‖(cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ)‖ := by
    have h1 := hxz z
    have hsum1 : Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (Λ x *ᵥ z.ofLp)⟫_ℂ) =
        Complex.re (Complex.exp (Complex.I * θ) *
          ((cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ))) := by
      rw [hquad]; simp
    rw [hz_norm, one_pow, mul_one, hsum1] at h1
    calc c ≤ Complex.re (Complex.exp (Complex.I * θ) *
          ((cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ))) := h1
      _ ≤ ‖Complex.exp (Complex.I * θ) *
          ((cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ))‖ := Complex.re_le_norm _
      _ = ‖(cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ)‖ := by
          rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hnorm_eig : ‖(cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ)‖ =
      (1 - R₁ / ‖x‖) ^ 2 / b := by
    have hb_ne : b ≠ 0 := hb_pos.ne'
    have hval : (cloakS2 R₁ R₂ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ) =
        (((1 - R₁ / ‖x‖) ^ 2 / b : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
      congr 1; simp only [cloakS2_apply, cloakS1_apply]; dsimp only [b]; field_simp [hb_ne]
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hb_pos.le)]
  have hbound : 1 - R₁ / ‖x‖ < Real.sqrt (c * b / 2) := by
    have h1 : 1 - R₁ / ‖x‖ = (‖x‖ - R₁) / ‖x‖ := by field_simp [(hR₁.trans hxU.1).ne']
    have h2 : (‖x‖ - R₁) / ‖x‖ < ε₁ / R₁ :=
      (div_lt_div_of_pos_right (by linarith [hxU.2]) (hR₁.trans hxU.1)).trans_le
        (div_le_div_of_nonneg_left hε₁_pos.le hR₁ hxU.1.le)
    exact h1 ▸ h2.trans_le ((div_le_iff₀ hR₁).mpr (by rw [mul_comm]; exact min_le_right _ _))
  have hsq_lt : (1 - R₁ / ‖x‖) ^ 2 < c * b / 2 := by
    have hnn : 0 ≤ 1 - R₁ / ‖x‖ := sub_nonneg.mpr ((div_le_one (hR₁.trans hxU.1)).mpr hxU.1.le)
    calc (1 - R₁ / ‖x‖) ^ 2 < (Real.sqrt (c * b / 2)) ^ 2 :=
          pow_lt_pow_left₀ hbound hnn (by norm_num)
      _ = c * b / 2 := Real.sq_sqrt (div_pos (mul_pos hc_pos hb_pos) two_pos).le
  have hfinal : (1 - R₁ / ‖x‖) ^ 2 / b < c / 2 :=
    (div_lt_iff₀ hb_pos).mpr (by linarith [hsq_lt])
  rw [hnorm_eig] at hle_eig; linarith

/-- Regularized angular cloak coefficient $\tilde{s}_2(r) = \max(s_2(r), \varepsilon_0)$. -/
def modifiedCloakS2 (R₁ R₂ ε₀ r : ℝ) : ℝ := max (cloakS2 R₁ R₂ r) ε₀
lemma modifiedCloakS2_def (R₁ R₂ ε₀ r : ℝ) :
    modifiedCloakS2 R₁ R₂ ε₀ r = max (cloakS2 R₁ R₂ r) ε₀ := rfl
@[simp, grind =] lemma modifiedCloakS2_apply (R₁ R₂ ε₀ r : ℝ) :
    modifiedCloakS2 R₁ R₂ ε₀ r = max (cloakS2 R₁ R₂ r) ε₀ := rfl

/-- Regularizing the angular cloak coefficient by `modifiedCloakS2 R₁ R₂ ε₀` ($\varepsilon_0 > 0$)
yields strictly positive uniform eigenvalue bounds and global ellipticity (with ellipticity
direction $0 \in \Theta$) on the spherical annulus for positive base scalars `ε_base` and
`μ_base`. -/
theorem modifiedCloak_elliptic {R₁ R₂ ε₀ ε_base μ_base : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (hε₀ : 0 < ε₀) (hε_base : 0 < ε_base) (hμ_base : 0 < μ_base) :
    let D := annulus3 R₁ R₂
    let b := 1 - R₁ / R₂
    let c_min := min (b * ε₀ ^ 2) b⁻¹
    let c_max := max (b * (max 1 ε₀) ^ 2) b⁻¹
    let Λ_mod := sphericalLambda (fun r ↦ (cloakS1 R₁ R₂ r : ℂ))
      (fun r ↦ (modifiedCloakS2 R₁ R₂ ε₀ r : ℂ))
    let EPS := fun x ↦ (ε_base : ℂ) • Λ_mod x
    let MU := fun x ↦ (μ_base : ℂ) • Λ_mod x
    0 < c_min ∧ c_min ≤ c_max ∧
      (∀ x ∈ D, ∀ h : (EPS x).IsHermitian, ∀ i : Fin 3,
        ε_base * c_min ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ ε_base * c_max) ∧
      (∀ x ∈ D, ∀ h : (MU x).IsHermitian, ∀ i : Fin 3,
        μ_base * c_min ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ μ_base * c_max) ∧
      IsEllipticTensor D EPS ∧ IsEllipticTensor D MU ∧
      (0 : ℝ) ∈ thetaSet D EPS ∧ (0 : ℝ) ∈ thetaSet D MU := by
  intro D b c_min c_max Λ_mod EPS MU
  have hb_pos : 0 < b := sub_pos.mpr ((div_lt_one (hR₁.trans hR₁₂)).mpr hR₁₂)
  have hcmin_pos : 0 < c_min := lt_min (mul_pos hb_pos (sq_pos_of_pos hε₀)) (inv_pos.mpr hb_pos)
  have hc_le : c_min ≤ c_max := le_trans (min_le_right _ _) (le_max_right _ _)
  have hΛ_mem : MemTensorLInf D Λ_mod := by
    have hs1_meas : Measurable (fun r ↦ (cloakS1 R₁ R₂ r : ℂ)) := by
      simp only [cloakS1_apply]; exact measurable_const
    have hs2_meas : Measurable (fun r ↦ (modifiedCloakS2 R₁ R₂ ε₀ r : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (((measurable_const.sub (measurable_const.div measurable_id)).div_const _).max
          measurable_const)
    refine memTensorLInfOn_iff_exists_ae_le.mpr
      ⟨aestronglyMeasurable_sphericalLambda hs1_meas hs2_meas, c_max, ?_⟩
    filter_upwards [ae_restrict_mem (isOpen_annulus3 R₁ R₂).measurableSet] with x hx
    have hx_pos : 0 < ‖x‖ := hR₁.trans hx.1
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hs2_le : modifiedCloakS2 R₁ R₂ ε₀ ‖x‖ ≤ max 1 ε₀ := by
      refine max_le (le_trans ?_ (le_max_left 1 ε₀)) (le_max_right _ _)
      rw [cloakS2_apply, div_le_one hb_pos]
      exact sub_le_sub_left (div_le_div_of_nonneg_left hR₁.le hx_pos hx.2.le) 1
    have hrad_le : ‖(modifiedCloakS2 R₁ R₂ ε₀ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ)‖ ≤
        c_max := by
      have hb_ne : b ≠ 0 := hb_pos.ne'
      have hval : (modifiedCloakS2 R₁ R₂ ε₀ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ) =
          (((modifiedCloakS2 R₁ R₂ ε₀ ‖x‖) ^ 2 * b : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
        congr 1; simp only [cloakS1_apply]; dsimp only [b]; field_simp [hb_ne]
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hb_pos.le)]
      calc (modifiedCloakS2 R₁ R₂ ε₀ ‖x‖) ^ 2 * b = b * (modifiedCloakS2 R₁ R₂ ε₀ ‖x‖) ^ 2 := by
            ring
        _ ≤ b * (max 1 ε₀) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
            (le_trans hε₀.le (le_max_right _ _)) hs2_le 2) hb_pos.le
        _ ≤ c_max := le_max_left _ _
    have hang_le : ‖(cloakS1 R₁ R₂ ‖x‖ : ℂ)‖ ≤ c_max := by
      rw [cloakS1_apply, one_div, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hb_pos).le]
      exact le_max_right _ _
    exact norm_sphericalLambda_le hx_ne hrad_le hang_le
  have hΛ_dir : IsEllipticityDirectionWith D Λ_mod 0 c_min := by
    refine ⟨hcmin_pos, ?_⟩
    filter_upwards [ae_restrict_mem (isOpen_annulus3 R₁ R₂).measurableSet] with x hx z
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hR₁.trans hx.1)
    have hdiag := sphericalLambda_unitary_diagonal (fun r ↦ (cloakS1 R₁ R₂ r : ℂ))
      (fun r ↦ (modifiedCloakS2 R₁ R₂ ε₀ r : ℂ)) hx_ne
    obtain ⟨hw_norm, hquad⟩ := re_exp_mul_inner_mulVec_of_unitary_diagonal
      (sphericalLambdaUnitary_mem_unitaryGroup hx_ne) hdiag 0 z
    let w := toVecC (star (sphericalLambdaUnitary x) *ᵥ z.ofLp)
    have h0_re : c_min ≤ Complex.re (Complex.exp (Complex.I * (0 : ℝ)) *
        ((modifiedCloakS2 R₁ R₂ ε₀ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ))) := by
      have hb_ne : b ≠ 0 := hb_pos.ne'
      have hval : (modifiedCloakS2 R₁ R₂ ε₀ ‖x‖ : ℂ) ^ 2 / (cloakS1 R₁ R₂ ‖x‖ : ℂ) =
          ((b * (modifiedCloakS2 R₁ R₂ ε₀ ‖x‖) ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_div]
        congr 1; simp only [cloakS1_apply]; dsimp only [b]; field_simp [hb_ne]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hval, Complex.ofReal_re]
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε₀.le (le_max_right _ _) 2) hb_pos.le)
    have h1_re : c_min ≤ Complex.re (Complex.exp (Complex.I * (0 : ℝ)) *
        (cloakS1 R₁ R₂ ‖x‖ : ℂ)) := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_re,
        cloakS1_apply, one_div]
      exact min_le_right _ _
    rw [hquad]
    calc c_min * ‖z‖ ^ 2
      _ = ∑ i : Fin 3, ‖w i‖ ^ 2 * c_min := by
          rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq w, hw_norm, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by fin_cases i <;> [exact h0_re; exact h1_re; exact h1_re]) (sq_nonneg _)
  have hscaled : ∀ {s : ℝ} (hs : 0 < s),
      let M := fun x ↦ (s : ℂ) • Λ_mod x
      (∀ x ∈ D, ∀ h : (M x).IsHermitian, ∀ i : Fin 3,
        s * c_min ≤ h.eigenvalues i ∧ h.eigenvalues i ≤ s * c_max) ∧
        IsEllipticTensor D M ∧ (0 : ℝ) ∈ thetaSet D M := fun {s} hs ↦ by
    intro M
    have hM_mem : MemTensorLInf D M := memTensorLInfOn_smul (s : ℂ) hΛ_mem
    have hM_dir : IsEllipticityDirectionWith D M 0 (s * c_min) := by
      have hsm := isEllipticityDirectionWithOn_smul (Complex.ofReal_ne_zero.mpr hs.ne') hΛ_dir
      have harg : (0 : ℝ) - Complex.arg (s : ℂ) = 0 := by
        rw [Complex.arg_ofReal_of_nonneg hs.le, sub_zero]
      have hnorm : ‖(s : ℂ)‖ * c_min = s * c_min := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs.le]
      rwa [harg, hnorm] at hsm
    refine ⟨fun x hx hH i ↦ ?_, ⟨hM_mem, 0, _, hM_dir⟩,
      ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, _, hM_dir⟩⟩
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hR₁.trans hx.1)
    let eig : Fin 3 → ℝ :=
      ![s * (b * (modifiedCloakS2 R₁ R₂ ε₀ ‖x‖) ^ 2), s * b⁻¹, s * b⁻¹]
    have hdiag_M : star (sphericalLambdaUnitary x) * M x * sphericalLambdaUnitary x =
        Matrix.diagonal (fun j ↦ (eig j : ℂ)) := by
      have hdiag := sphericalLambda_unitary_diagonal (fun r ↦ (cloakS1 R₁ R₂ r : ℂ))
        (fun r ↦ (modifiedCloakS2 R₁ R₂ ε₀ r : ℂ)) hx_ne
      have heq : M x = (s : ℂ) • Λ_mod x := rfl
      have hb_ne : b ≠ 0 := hb_pos.ne'
      rw [heq, Matrix.mul_smul, Matrix.smul_mul, hdiag]
      ext p q
      by_cases hpq : p = q
      · subst hpq
        simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul]
        fin_cases p
        · change (s : ℂ) * ((modifiedCloakS2 R₁ R₂ ε₀ ‖x‖ : ℂ) ^ 2 /
              (cloakS1 R₁ R₂ ‖x‖ : ℂ)) =
            ((s * (b * (modifiedCloakS2 R₁ R₂ ε₀ ‖x‖) ^ 2) : ℝ) : ℂ)
          rw [← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_mul]
          congr 1; simp only [cloakS1_apply]; dsimp only [b]; field_simp [hb_ne]
        · dsimp only [eig]; simp [cloakS1_apply, b]
        · dsimp only [eig]; simp [cloakS1_apply, b]
      · simp [Matrix.diagonal_apply_ne _ hpq]
    have hs2_le : modifiedCloakS2 R₁ R₂ ε₀ ‖x‖ ≤ max 1 ε₀ := by
      refine max_le (le_trans ?_ (le_max_left 1 ε₀)) (le_max_right _ _)
      rw [cloakS2_apply, div_le_one hb_pos]
      exact sub_le_sub_left (div_le_div_of_nonneg_left hR₁.le (hR₁.trans hx.1) hx.2.le) 1
    have hbd : ∀ j : Fin 3, eig j ∈ Set.Icc (s * c_min) (s * c_max) := fun j ↦ by
      fin_cases j
      · refine ⟨mul_le_mul_of_nonneg_left ((min_le_left _ _).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε₀.le (le_max_right _ _) 2)
              hb_pos.le)) hs.le,
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_trans hε₀.le (le_max_right _ _)) hs2_le 2)
            hb_pos.le).trans (le_max_left _ _)) hs.le⟩
      · exact ⟨mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le,
          mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le⟩
      · exact ⟨mul_le_mul_of_nonneg_left (min_le_right _ _) hs.le,
          mul_le_mul_of_nonneg_left (le_max_right _ _) hs.le⟩
    exact hermitian_eigenvalues_bounds_of_unitary_diagonal
      (sphericalLambdaUnitary_mem_unitaryGroup hx_ne) hdiag_M hH hbd i
  obtain ⟨hε_eigs, hε_ell, hε_th⟩ := hscaled hε_base
  obtain ⟨hμ_eigs, hμ_ell, hμ_th⟩ := hscaled hμ_base
  exact ⟨hcmin_pos, hc_le, hε_eigs, hμ_eigs, hε_ell, hμ_ell, hε_th, hμ_th⟩

/-- Spherical PML coefficient $s_1(r) = 1 + i \sigma(r) / \kappa$. -/
def pmlS1 (κ : ℝ) (σ : ℝ → ℝ) (r : ℝ) : ℂ := 1 + Complex.I * ((σ r / κ : ℝ) : ℂ)
lemma pmlS1_def (κ : ℝ) (σ : ℝ → ℝ) (r : ℝ) :
    pmlS1 κ σ r = 1 + Complex.I * ((σ r / κ : ℝ) : ℂ) := rfl
@[simp, grind =] lemma pmlS1_apply (κ : ℝ) (σ : ℝ → ℝ) (r : ℝ) :
    pmlS1 κ σ r = 1 + Complex.I * ((σ r / κ : ℝ) : ℂ) := rfl

/-- Spherical PML coefficient $s_2(r) = 1 + \frac{i}{\kappa r} \int_{R_1}^r \sigma(t)\,dt$. -/
def pmlS2 (R₁ κ : ℝ) (σ : ℝ → ℝ) (r : ℝ) : ℂ :=
  1 + Complex.I * (((∫ t in R₁..r, σ t) / (κ * r) : ℝ) : ℂ)
lemma pmlS2_def (R₁ κ : ℝ) (σ : ℝ → ℝ) (r : ℝ) :
    pmlS2 R₁ κ σ r = 1 + Complex.I * (((∫ t in R₁..r, σ t) / (κ * r) : ℝ) : ℂ) := rfl
@[simp, grind =] lemma pmlS2_apply (R₁ κ : ℝ) (σ : ℝ → ℝ) (r : ℝ) :
    pmlS2 R₁ κ σ r = 1 + Complex.I * (((∫ t in R₁..r, σ t) / (κ * r) : ℝ) : ℂ) := rfl

/-- Continuous positive bounded absorbing profile refuting global PML ellipticity from pointwise
phase separation alone. -/
def pmlSigmaCounter (r : ℝ) : ℝ := max (1 / 100) (min 100 (100 - (9999 / 10) * (r - 12 / 10)))
lemma pmlSigmaCounter_def (r : ℝ) :
    pmlSigmaCounter r = max (1 / 100) (min 100 (100 - (9999 / 10) * (r - 12 / 10))) := rfl
@[simp, grind =] lemma pmlSigmaCounter_apply (r : ℝ) :
    pmlSigmaCounter r = max (1 / 100) (min 100 (100 - (9999 / 10) * (r - 12 / 10))) := rfl

private lemma pmlSigmaCounter_continuous : Continuous pmlSigmaCounter :=
  continuous_const.max (continuous_const.min (continuous_const.sub
    (continuous_const.mul (continuous_id.sub continuous_const))))

private lemma pmlSigmaCounter_bounds (r : ℝ) :
    (1 / 100 : ℝ) ≤ pmlSigmaCounter r ∧ pmlSigmaCounter r ≤ 100 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private lemma pmlSigmaCounter_eq_high {r : ℝ} (hr : r ≤ 12 / 10) : pmlSigmaCounter r = 100 := by
  have h1 : 100 ≤ 100 - (9999 / 10) * (r - 12 / 10) := by linarith
  rw [pmlSigmaCounter_apply, min_eq_left h1, max_eq_right (by norm_num)]

private lemma pmlSigmaCounter_eq_low {r : ℝ} (hr : 13 / 10 ≤ r) :
    pmlSigmaCounter r = 1 / 100 := by
  have h1 : 100 - (9999 / 10) * (r - 12 / 10) ≤ 1 / 100 := by linarith
  have h2 : min 100 (100 - (9999 / 10) * (r - 12 / 10)) ≤ 1 / 100 := (min_le_right _ _).trans h1
  rw [pmlSigmaCounter_apply, max_eq_left h2]

private lemma continuousOn_intervalIntegral_primitive {R₁ R₂ M : ℝ} {σ : ℝ → ℝ}
    (hR : R₁ ≤ R₂) (hσ_int : IntervalIntegrable σ volume R₁ R₂)
    (hσ_bd : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ σ r ∧ σ r ≤ M) :
    ContinuousOn (fun r ↦ ∫ t in R₁..r, σ t) (Set.Icc R₁ R₂) := by
  have hM : 0 ≤ M := (hσ_bd R₁ ⟨le_rfl, hR⟩).1.trans (hσ_bd R₁ ⟨le_rfl, hR⟩).2
  refine Metric.continuousOn_iff.mpr fun r hr ε hε ↦ ⟨ε / (M + 1), div_pos hε (by linarith), ?_⟩
  intro r' hr' hdist
  have hsub : (∫ t in R₁..r', σ t) - (∫ t in R₁..r, σ t) = ∫ t in r..r', σ t :=
    intervalIntegral.integral_interval_sub_left
      (hσ_int.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hR ▸ hr')))
      (hσ_int.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hR ▸ hr)))
  rw [Real.dist_eq, hsub]
  have hnorm : ‖∫ t in r..r', σ t‖ ≤ M * |r' - r| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht_cc : t ∈ Set.Icc R₁ R₂ := (Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hr hr')) ht
    rw [Real.norm_of_nonneg (hσ_bd t ht_cc).1]
    exact (hσ_bd t ht_cc).2
  have hlt : M * |r' - r| < ε := by
    have hd : |r' - r| < ε / (M + 1) := by simpa [Real.dist_eq] using hdist
    calc M * |r' - r| ≤ M * (ε / (M + 1)) := mul_le_mul_of_nonneg_left hd.le hM
      _ < (M + 1) * (ε / (M + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by linarith))
      _ = ε := mul_div_cancel₀ _ (by linarith)
  exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hnorm) hlt

private lemma arg_one_add_I_mul_mem_Ioo {y : ℝ} (hy : 0 < y) :
    Complex.arg (1 + Complex.I * (y : ℂ)) ∈ Set.Ioo 0 (Real.pi / 2) := by
  let z : ℂ := 1 + Complex.I * (y : ℂ)
  have hz_ne : z ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [z] at this
  have hre : z.re = 1 := by simp [z]
  have him : z.im = y := by simp [z]
  have hcos : 0 < Real.cos z.arg := by rw [Complex.cos_arg hz_ne, hre]; positivity
  have hsin : 0 < Real.sin z.arg := by rw [Complex.sin_arg, him]; positivity
  have hIoc := Complex.arg_mem_Ioc z
  have hpos : 0 < z.arg := by
    by_contra hle; push Not at hle
    have hneg_mem : -z.arg ∈ Set.Icc 0 Real.pi := ⟨by linarith, by linarith [hIoc.1]⟩
    have hsn := Real.sin_nonneg_of_nonneg_of_le_pi hneg_mem.1 hneg_mem.2
    rw [Real.sin_neg] at hsn; linarith
  have hlt : z.arg < Real.pi / 2 := by
    by_contra hge; push Not at hge
    have hcp := Real.cos_nonpos_of_pi_div_two_le_of_le hge
      (hIoc.2.trans (by linarith [Real.pi_pos]))
    linarith
  exact ⟨hpos, hlt⟩

private lemma pml_memTensorLInf {R₁ R₂ κ M : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hκ : 0 < κ)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Set.Icc R₁ R₂))
    (hσ_bd : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ σ r ∧ σ r ≤ M) :
    MemTensorLInf (annulus3 R₁ R₂) (sphericalLambda (pmlS1 κ σ) (pmlS2 R₁ κ σ)) ∧
      (∀ r ∈ Set.Icc R₁ R₂, 0 ≤ σ r / κ ∧ σ r / κ ≤ M / κ ∧
        0 ≤ (∫ t in R₁..r, σ t) / (κ * r) ∧ (∫ t in R₁..r, σ t) / (κ * r) ≤ M / κ) := by
  have hσ_int : IntervalIntegrable σ volume R₁ R₂ :=
    hσ_cont.intervalIntegrable_of_Icc hR₁₂.le
  have hprim_cont : ContinuousOn (fun r ↦ ∫ t in R₁..r, σ t) (Set.Icc R₁ R₂) :=
    continuousOn_intervalIntegral_primitive hR₁₂.le hσ_int hσ_bd
  have h_cont : ContinuousOn (sphericalLambda (pmlS1 κ σ) (pmlS2 R₁ κ σ)) (annulus3 R₁ R₂) := by
    have hnorm : Continuous (fun x : Euclid3 ↦ ‖x‖) := continuous_norm
    have hmaps : MapsTo (fun x : Euclid3 ↦ ‖x‖) (annulus3 R₁ R₂) (Set.Icc R₁ R₂) :=
      fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩
    have hs₁_cont : ContinuousOn (fun x : Euclid3 ↦ pmlS1 κ σ ‖x‖) (annulus3 R₁ R₂) :=
      continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.continuousOn.comp
          ((hσ_cont.comp hnorm.continuousOn hmaps).div_const κ) (mapsTo_univ _ _)))
    have hs₂_cont : ContinuousOn (fun x : Euclid3 ↦ pmlS2 R₁ κ σ ‖x‖) (annulus3 R₁ R₂) :=
      continuousOn_const.add (continuousOn_const.mul
        (Complex.continuous_ofReal.continuousOn.comp
          ((hprim_cont.comp hnorm.continuousOn hmaps).div
            (continuousOn_const.mul hnorm.continuousOn)
            fun x hx ↦ (mul_pos hκ (hR₁.trans hx.1)).ne') (mapsTo_univ _ _)))
    have hs₁_ne : ∀ x ∈ annulus3 R₁ R₂, pmlS1 κ σ ‖x‖ ≠ 0 := fun x _ h0 ↦ by
      have := congrArg Complex.re h0; simp [pmlS1_apply] at this
    have hnorm_on : ContinuousOn (fun x : Euclid3 ↦ ‖x‖) (annulus3 R₁ R₂) := hnorm.continuousOn
    have hcomp_cont : ∀ k : Fin 3, ContinuousOn (fun x : Euclid3 ↦ (‖x‖⁻¹ * x k : ℂ))
        (annulus3 R₁ R₂) := fun k ↦
      (Complex.continuous_ofReal.continuousOn.comp
        (hnorm_on.inv₀ fun x hx ↦ (hR₁.trans hx.1).ne') (mapsTo_univ _ _)).mul
        (Complex.continuous_ofReal.continuousOn.comp
          (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).continuousOn (mapsTo_univ _ _))
    have hrad_e : ∀ i j : Fin 3, ContinuousOn (fun x : Euclid3 ↦
        (Electromagnetism.radialProj x.ofLp i j : ℂ)) (annulus3 R₁ R₂) := fun i j ↦ by
      have heq : (fun x : Euclid3 ↦ (Electromagnetism.radialProj x.ofLp i j : ℂ)) =
          fun x ↦ (‖x‖⁻¹ * x i : ℂ) * (‖x‖⁻¹ * x j : ℂ) := by
        ext x; simp [Electromagnetism.radialProj_apply, unitRadialNormal_ofLp]
      rw [heq]; exact (hcomp_cont i).mul (hcomp_cont j)
    have hang_e : ∀ i j : Fin 3, ContinuousOn (fun x : Euclid3 ↦
        (Electromagnetism.angularProj x.ofLp i j : ℂ)) (annulus3 R₁ R₂) := fun i j ↦ by
      have heq : (fun x : Euclid3 ↦ (Electromagnetism.angularProj x.ofLp i j : ℂ)) =
          fun x ↦ ((1 : Electromagnetism.Mat3R) i j : ℂ) -
            (Electromagnetism.radialProj x.ofLp i j : ℂ) := by
        ext x; simp [Electromagnetism.angularProj_apply]
      rw [heq]; exact continuousOn_const.sub (hrad_e i j)
    have hmat_cont : Continuous (Matrix.of : (Fin 3 → Fin 3 → ℂ) → Matrix (Fin 3) (Fin 3) ℂ) :=
      continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
    refine hmat_cont.comp_continuousOn (continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_)
    exact (((hs₂_cont.pow 2).div hs₁_cont hs₁_ne).mul (hrad_e i j)).add
      (hs₁_cont.mul (hang_e i j))
  have h_aes : AEStronglyMeasurable (sphericalLambda (pmlS1 κ σ) (pmlS2 R₁ κ σ))
      (volume.restrict (annulus3 R₁ R₂)) :=
    h_cont.aestronglyMeasurable (isOpen_annulus3 R₁ R₂).measurableSet
  have hy_bd : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ σ r / κ ∧ σ r / κ ≤ M / κ ∧
      0 ≤ (∫ t in R₁..r, σ t) / (κ * r) ∧ (∫ t in R₁..r, σ t) / (κ * r) ≤ M / κ := by
    intro r hr
    have hr_pos : 0 < r := hR₁.trans_le hr.1
    have h1 := hσ_bd r hr
    have hint_int : IntervalIntegrable σ volume R₁ r :=
      hσ_int.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hR₁₂.le ▸ hr))
    have hint_nn : 0 ≤ ∫ t in R₁..r, σ t :=
      intervalIntegral.integral_nonneg hr.1 fun t ht ↦ (hσ_bd t ⟨ht.1, ht.2.trans hr.2⟩).1
    have hint_le : ∫ t in R₁..r, σ t ≤ (r - R₁) * M := by
      calc ∫ t in R₁..r, σ t
        _ ≤ ∫ _ in R₁..r, M := intervalIntegral.integral_mono_on hr.1 hint_int
            (intervalIntegrable_const (μ := volume))
            fun t ht ↦ (hσ_bd t ⟨ht.1, ht.2.trans hr.2⟩).2
        _ = (r - R₁) * M := by simp
    have hM_nn : 0 ≤ M := h1.1.trans h1.2
    have hy2_le : (∫ t in R₁..r, σ t) / (κ * r) ≤ M / κ := by
      calc (∫ t in R₁..r, σ t) / (κ * r)
        _ ≤ ((r - R₁) * M) / (κ * r) := div_le_div_of_nonneg_right hint_le (mul_pos hκ hr_pos).le
        _ ≤ (r * M) / (κ * r) := by gcongr; linarith [hR₁.le]
        _ = M / κ := by field_simp [hκ.ne', hr_pos.ne']
    exact ⟨div_nonneg h1.1 hκ.le, div_le_div_of_nonneg_right h1.2 hκ.le,
      div_nonneg hint_nn (mul_pos hκ hr_pos).le, hy2_le⟩
  refine ⟨memTensorLInfOn_iff_exists_ae_le.mpr ⟨h_aes, (1 + M / κ) ^ 2, ?_⟩, hy_bd⟩
  filter_upwards [ae_restrict_mem (isOpen_annulus3 R₁ R₂).measurableSet] with x hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hR₁.trans hx.1)
  obtain ⟨hy1_nn, hy1_le, hy2_nn, hy2_le⟩ := hy_bd ‖x‖ ⟨hx.1.le, hx.2.le⟩
  have hs1_ge : 1 ≤ ‖pmlS1 κ σ ‖x‖‖ := by
    have hre : (pmlS1 κ σ ‖x‖).re = 1 := by simp [pmlS1_apply]
    simpa [hre] using Complex.abs_re_le_norm (pmlS1 κ σ ‖x‖)
  have hs1_le : ‖pmlS1 κ σ ‖x‖‖ ≤ 1 + M / κ := by
    have hle := norm_add_le (1 : ℂ) (Complex.I * ((σ ‖x‖ / κ : ℝ) : ℂ))
    rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hy1_nn] at hle
    exact hle.trans (by linarith)
  have hs2_le : ‖pmlS2 R₁ κ σ ‖x‖‖ ≤ 1 + M / κ := by
    have hle := norm_add_le (1 : ℂ) (Complex.I * (((∫ t in R₁..‖x‖, σ t) / (κ * ‖x‖) : ℝ) : ℂ))
    rw [norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hy2_nn] at hle
    exact hle.trans (by linarith)
  have h1_le_sq : 1 + M / κ ≤ (1 + M / κ) ^ 2 := by
    have hnn : 0 ≤ M / κ := hy1_nn.trans hy1_le
    nlinarith only [hnn]
  have hrad_le : ‖pmlS2 R₁ κ σ ‖x‖ ^ 2 / pmlS1 κ σ ‖x‖‖ ≤ (1 + M / κ) ^ 2 := by
    rw [norm_div, norm_pow]
    exact (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hs2_le 2)
      zero_lt_one hs1_ge).trans (by simp)
  exact norm_sphericalLambda_le hx_ne hrad_le (hs1_le.trans h1_le_sq)

private lemma pml_quad_form_eval {R₁ κ : ℝ} {σ : ℝ → ℝ} {x : Euclid3} (hx : x ≠ 0)
    (θ : ℝ) (j : Fin 3) :
    let Λ := sphericalLambda (pmlS1 κ σ) (pmlS2 R₁ κ σ)
    let U := sphericalLambdaUnitary x
    let z : Vec3C := toVecC (U *ᵥ (EuclideanSpace.single j (1 : ℂ)).ofLp)
    ‖z‖ = 1 ∧ Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (Λ x *ᵥ z.ofLp)⟫_ℂ) =
      Complex.re (Complex.exp (Complex.I * θ) *
        ![pmlS2 R₁ κ σ ‖x‖ ^ 2 / pmlS1 κ σ ‖x‖, pmlS1 κ σ ‖x‖, pmlS1 κ σ ‖x‖] j) := by
  intro Λ U z
  have hU := sphericalLambdaUnitary_mem_unitaryGroup hx
  have hz_norm : ‖z‖ = 1 := by rw [norm_toVecC_mulVec_of_unitary hU]; simp
  have hdiag := sphericalLambda_unitary_diagonal (pmlS1 κ σ) (pmlS2 R₁ κ σ) hx
  have hq := (re_exp_mul_inner_mulVec_of_unitary_diagonal hU hdiag θ z).2
  have hw : toVecC (star U *ᵥ z.ofLp) = EuclideanSpace.single j 1 := by
    apply WithLp.ofLp_injective
    rw [ofLp_toVecC, ofLp_toVecC, Matrix.mulVec_mulVec, (Matrix.mem_unitaryGroup_iff').mp hU,
      Matrix.one_mulVec]
  rw [hw] at hq
  refine ⟨hz_norm, ?_⟩
  rw [hq, Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
  simp

private lemma re_exp_mul_one_add_I (θ x y : ℝ) :
    Complex.re (Complex.exp (Complex.I * θ) * ((x : ℂ) + Complex.I * (y : ℂ))) =
      Real.cos θ * x - Real.sin θ * y := by
  rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private lemma pml_rad_eig_parts (y₁ y₂ : ℝ) :
    let d := (1 + Complex.I * (y₂ : ℂ)) ^ 2 / (1 + Complex.I * (y₁ : ℂ))
    d.re = (1 - y₂ ^ 2 + 2 * y₁ * y₂) / (1 + y₁ ^ 2) ∧
      d.im = (2 * y₂ - y₁ + y₁ * y₂ ^ 2) / (1 + y₁ ^ 2) := by
  intro d
  have hden : (1 : ℝ) + y₁ ^ 2 ≠ 0 := by positivity
  have hne : (1 : ℂ) + Complex.I * (y₁ : ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have hmul : (1 + Complex.I * (y₂ : ℂ)) ^ 2 =
      ((((1 - y₂ ^ 2 + 2 * y₁ * y₂) / (1 + y₁ ^ 2) : ℝ) : ℂ) +
        Complex.I * (((2 * y₂ - y₁ + y₁ * y₂ ^ 2) / (1 + y₁ ^ 2) : ℝ) : ℂ)) *
        (1 + Complex.I * (y₁ : ℂ)) := by
    apply Complex.ext
    · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      field_simp [hden]; ring
    · simp only [sq, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im]
      field_simp [hden]; ring
  have hz : d = (((1 - y₂ ^ 2 + 2 * y₁ * y₂) / (1 + y₁ ^ 2) : ℝ) : ℂ) +
      Complex.I * (((2 * y₂ - y₁ + y₁ * y₂ ^ 2) / (1 + y₁ ^ 2) : ℝ) : ℂ) :=
    (div_eq_iff hne).mpr hmul
  rw [hz]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by ring, by ring⟩

private lemma pmlCounter_inner_y2_bounds {r : ℝ} (hr1 : 1 < r) (hr2 : r < 1001 / 1000) :
    0 < (∫ t in (1 : ℝ)..r, pmlSigmaCounter t) / (1 * r) ∧
      (∫ t in (1 : ℝ)..r, pmlSigmaCounter t) / (1 * r) < 1 / 10 := by
  have hr_pos : 0 < r := lt_trans zero_lt_one hr1
  have hint : ∫ t in (1 : ℝ)..r, pmlSigmaCounter t = 100 * (r - 1) := by
    have heq : Set.EqOn pmlSigmaCounter (fun _ ↦ (100 : ℝ)) (Set.uIcc 1 r) := by
      intro t ht
      have ht' : t ∈ Set.Icc (1 : ℝ) r := Set.uIcc_of_le hr1.le ▸ ht
      exact pmlSigmaCounter_eq_high (by linarith [ht'.2, hr2])
    rw [intervalIntegral.integral_congr heq]; simp [mul_comm]
  rw [hint, one_mul]
  exact ⟨div_pos (by linarith) hr_pos, (div_lt_iff₀ hr_pos).mpr (by nlinarith only [hr1, hr2])⟩

private lemma pmlCounter_outer_y2_bounds {r : ℝ} (hr1 : 3 / 2 < r) (hr2 : r < 8 / 5) :
    25 / 2 ≤ (∫ t in (1 : ℝ)..r, pmlSigmaCounter t) / (1 * r) ∧
      (∫ t in (1 : ℝ)..r, pmlSigmaCounter t) / (1 * r) ≤ 21 := by
  have hσ_cont := pmlSigmaCounter_continuous
  have hr_pos : 0 < r := by linarith
  have hint_lo : 20 ≤ ∫ t in (1 : ℝ)..r, pmlSigmaCounter t := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hσ_cont.intervalIntegrable (μ := volume) 1 (12 / 10))
      (hσ_cont.intervalIntegrable (μ := volume) (12 / 10) r)
    have h1 : ∫ t in (1 : ℝ)..(12 / 10 : ℝ), pmlSigmaCounter t = 20 := by
      have heq : Set.EqOn pmlSigmaCounter (fun _ ↦ (100 : ℝ))
          (Set.uIcc 1 (12 / 10 : ℝ)) := fun t ht ↦
        pmlSigmaCounter_eq_high ((Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 12 / 10) ▸ ht).2)
      rw [intervalIntegral.integral_congr heq]; norm_num
    have h2 : 0 ≤ ∫ t in (12 / 10 : ℝ)..r, pmlSigmaCounter t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ ↦
        le_trans (by norm_num) (pmlSigmaCounter_bounds t).1
    linarith
  have hint_hi : ∫ t in (1 : ℝ)..r, pmlSigmaCounter t ≤ 31 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hσ_cont.intervalIntegrable (μ := volume) 1 (13 / 10))
      (hσ_cont.intervalIntegrable (μ := volume) (13 / 10) r)
    have h1 : ∫ t in (1 : ℝ)..(13 / 10 : ℝ), pmlSigmaCounter t ≤ 30 := by
      calc ∫ t in (1 : ℝ)..(13 / 10 : ℝ), pmlSigmaCounter t
        _ ≤ ∫ _ in (1 : ℝ)..(13 / 10 : ℝ), (100 : ℝ) := intervalIntegral.integral_mono_on
            (by norm_num) (hσ_cont.intervalIntegrable (μ := volume) 1 (13 / 10))
            (intervalIntegrable_const (μ := volume)) fun t _ ↦ (pmlSigmaCounter_bounds t).2
        _ = 30 := by norm_num
    have h2 : ∫ t in (13 / 10 : ℝ)..r, pmlSigmaCounter t ≤ 1 := by
      have hle : (13 / 10 : ℝ) ≤ r := by linarith
      have heq : Set.EqOn pmlSigmaCounter (fun _ ↦ (1 / 100 : ℝ))
          (Set.uIcc (13 / 10 : ℝ) r) := fun t ht ↦
        pmlSigmaCounter_eq_low ((Set.mem_Icc.mp (Set.uIcc_of_le hle ▸ ht)).1)
      rw [intervalIntegral.integral_congr heq]; simp; linarith
    linarith
  rw [one_mul]
  exact ⟨(le_div_iff₀ hr_pos).mpr (by linarith), (div_le_iff₀ hr_pos).mpr (by linarith)⟩

private lemma pmlCounter_radial_quad_num_pos {θ c y₁ y₂ : ℝ} (hc : 0 < c) {x : Euclid3}
    (hx : x ≠ 0) (hy₁ : pmlSigmaCounter ‖x‖ = y₁)
    (hy₂ : (∫ t in (1 : ℝ)..‖x‖, pmlSigmaCounter t) / (1 * ‖x‖) = y₂)
    (hxz : ∀ z : Vec3C, c * ‖z‖ ^ 2 ≤ Complex.re (Complex.exp (Complex.I * θ) *
      ⟪z, toVecC (sphericalLambda (pmlS1 1 pmlSigmaCounter) (pmlS2 1 1 pmlSigmaCounter) x *ᵥ
        z.ofLp)⟫_ℂ)) :
    0 < Real.cos θ * (1 - y₂ ^ 2 + 2 * y₁ * y₂) +
      (-Real.sin θ) * (2 * y₂ - y₁ + y₁ * y₂ ^ 2) := by
  obtain ⟨hz, hq⟩ := pml_quad_form_eval (R₁ := 1) (κ := 1) (σ := pmlSigmaCounter) hx θ 0
  have h := hxz (toVecC (sphericalLambdaUnitary x *ᵥ
    (EuclideanSpace.single (0 : Fin 3) (1 : ℂ)).ofLp))
  rw [hz, one_pow, mul_one, hq] at h
  simp only [Matrix.cons_val_zero] at h
  have hd_eq : pmlS2 1 1 pmlSigmaCounter ‖x‖ ^ 2 / pmlS1 1 pmlSigmaCounter ‖x‖ =
      (1 + Complex.I * (y₂ : ℂ)) ^ 2 / (1 + Complex.I * (y₁ : ℂ)) := by
    simp only [pmlS2_apply, pmlS1_apply, hy₁, div_one, hy₂]
  set d := (1 + Complex.I * (y₂ : ℂ)) ^ 2 / (1 + Complex.I * (y₁ : ℂ))
  have hd : d = ((d.re : ℝ) : ℂ) + Complex.I * ((d.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp
  rw [hd_eq, hd, re_exp_mul_one_add_I] at h
  obtain ⟨hre, him⟩ := pml_rad_eig_parts y₁ y₂
  have hlt : 0 < Real.cos θ * d.re + (-Real.sin θ) * d.im := by linarith
  rw [hre, him] at hlt
  have hpos : (0 : ℝ) < 1 + y₁ ^ 2 := by positivity
  have hmul := mul_pos hlt hpos
  have heq : (Real.cos θ * ((1 - y₂ ^ 2 + 2 * y₁ * y₂) / (1 + y₁ ^ 2)) +
      (-Real.sin θ) * ((2 * y₂ - y₁ + y₁ * y₂ ^ 2) / (1 + y₁ ^ 2))) * (1 + y₁ ^ 2) =
      Real.cos θ * (1 - y₂ ^ 2 + 2 * y₁ * y₂) +
      (-Real.sin θ) * (2 * y₂ - y₁ + y₁ * y₂ ^ 2) := by field_simp [hpos.ne']
  linarith

/-- On the spherical shell $1 < \|x\| < 4$ with $\kappa = 1$, the continuous profile
`pmlSigmaCounter` satisfies $1/100 \le \sigma(r) \le 100$ and the pointwise phase separation
$2|\arg s_2(\|x\|) - \arg s_1(\|x\|)| < \pi$, gives an $L^\infty$ tensor, yet fails global
ellipticity across the shell. -/
theorem pml_counterexample_not_elliptic :
    let D := annulus3 1 4
    let Λ := sphericalLambda (pmlS1 1 pmlSigmaCounter) (pmlS2 1 1 pmlSigmaCounter)
    Continuous pmlSigmaCounter ∧
      (∀ r : ℝ, (1 / 100 : ℝ) ≤ pmlSigmaCounter r ∧ pmlSigmaCounter r ≤ 100) ∧
      MemTensorLInf D Λ ∧
      (∀ x ∈ D, 2 * |Complex.arg (pmlS2 1 1 pmlSigmaCounter ‖x‖) -
        Complex.arg (pmlS1 1 pmlSigmaCounter ‖x‖)| < Real.pi) ∧
      ¬ IsEllipticTensor D Λ := by
  intro D Λ
  have hσ_cont := pmlSigmaCounter_continuous
  have hσ_bd : ∀ r ∈ Set.Icc (1 : ℝ) 4, 0 ≤ pmlSigmaCounter r ∧ pmlSigmaCounter r ≤ 100 :=
    fun r _ ↦ ⟨le_trans (by norm_num) (pmlSigmaCounter_bounds r).1, (pmlSigmaCounter_bounds r).2⟩
  have hmem := (pml_memTensorLInf (R₁ := 1) (R₂ := 4) (κ := 1) (M := 100)
    (by norm_num) (by norm_num) (by norm_num) hσ_cont.continuousOn hσ_bd).1
  refine ⟨hσ_cont, pmlSigmaCounter_bounds, hmem, fun x hx ↦ ?_, ?_⟩
  · have hy1_pos : 0 < pmlSigmaCounter ‖x‖ / 1 := by
      linarith [(pmlSigmaCounter_bounds ‖x‖).1]
    have hint_pos : 0 < ∫ t in (1 : ℝ)..‖x‖, pmlSigmaCounter t := by
      have h1 : (1 / 100 : ℝ) * (‖x‖ - 1) ≤ ∫ t in (1 : ℝ)..‖x‖, pmlSigmaCounter t := by
        have hmo := intervalIntegral.integral_mono_on hx.1.le
          (intervalIntegrable_const (μ := volume)) (hσ_cont.intervalIntegrable 1 ‖x‖)
          fun t _ ↦ (pmlSigmaCounter_bounds t).1
        simpa [mul_comm] using hmo
      nlinarith only [h1, hx.1]
    have hy2_pos : 0 < (∫ t in (1 : ℝ)..‖x‖, pmlSigmaCounter t) / (1 * ‖x‖) :=
      div_pos hint_pos (mul_pos one_pos (lt_trans zero_lt_one hx.1))
    have ha1 : Complex.arg (pmlS1 1 pmlSigmaCounter ‖x‖) ∈ Set.Ioo 0 (Real.pi / 2) :=
      arg_one_add_I_mul_mem_Ioo hy1_pos
    have ha2 : Complex.arg (pmlS2 1 1 pmlSigmaCounter ‖x‖) ∈ Set.Ioo 0 (Real.pi / 2) :=
      arg_one_add_I_mul_mem_Ioo hy2_pos
    have hdiff : |Complex.arg (pmlS2 1 1 pmlSigmaCounter ‖x‖) -
        Complex.arg (pmlS1 1 pmlSigmaCounter ‖x‖)| < Real.pi / 2 :=
      abs_sub_lt_iff.mpr ⟨by linarith [ha2.2, ha1.1], by linarith [ha1.2, ha2.1]⟩
    linarith
  · rintro ⟨_, θ, c, hc_pos, hae⟩
    have hex_on : ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 4 →
        ∃ x ∈ annulus3 a b, ∀ z : Vec3C, c * ‖z‖ ^ 2 ≤
          Complex.re (Complex.exp (Complex.I * θ) * ⟪z, toVecC (Λ x *ᵥ z.ofLp)⟫_ℂ) := by
      intro a b ha hab hb
      have hsub : annulus3 a b ⊆ D := fun x hx ↦ ⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩
      have hmeas : volume.restrict D (annulus3 a b) ≠ 0 := by
        rw [Measure.restrict_apply (isOpen_annulus3 a b).measurableSet, Set.inter_eq_left.mpr hsub]
        exact ((isOpen_annulus3 a b).measure_pos volume
          (nonempty_annulus3 (by linarith) hab)).ne'
      by_contra hno; push Not at hno
      exact hmeas (measure_mono_null (fun x hx ↦ by simpa using hno x hx) (ae_iff.mp hae))
    obtain ⟨x₁, hx₁, hxz₁⟩ := hex_on 1 (1001 / 1000) le_rfl (by norm_num) (by norm_num)
    obtain ⟨x₂, hx₂, hxz₂⟩ := hex_on (3 / 2) (8 / 5) (by norm_num) (by norm_num) (by norm_num)
    have hx₁_ne : x₁ ≠ 0 := norm_pos_iff.mp (lt_trans zero_lt_one hx₁.1)
    have hx₂_ne : x₂ ≠ 0 := norm_pos_iff.mp (by linarith [hx₂.1])
    have hσ₁ : pmlSigmaCounter ‖x₁‖ = 100 := pmlSigmaCounter_eq_high (by linarith [hx₁.2])
    have hσ₂ : pmlSigmaCounter ‖x₂‖ = 1 / 100 := pmlSigmaCounter_eq_low (by linarith [hx₂.1])
    obtain ⟨hy₂₁_pos, hy₂₁_lt⟩ := pmlCounter_inner_y2_bounds hx₁.1 hx₁.2
    obtain ⟨hy₂₂_lo, hy₂₂_hi⟩ := pmlCounter_outer_y2_bounds hx₂.1 hx₂.2
    have hA : 0 < Real.cos θ + 100 * (-Real.sin θ) := by
      obtain ⟨hz, hq⟩ := pml_quad_form_eval (R₁ := 1) (κ := 1) (σ := pmlSigmaCounter) hx₁_ne θ 1
      have h := hxz₁ (toVecC (sphericalLambdaUnitary x₁ *ᵥ
        (EuclideanSpace.single (1 : Fin 3) (1 : ℂ)).ofLp))
      rw [hz, one_pow, mul_one, hq] at h
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, pmlS1_apply, hσ₁, div_one] at h
      have hre := re_exp_mul_one_add_I θ 1 100
      rw [Complex.ofReal_one] at hre
      linarith
    set y₂₁ := (∫ t in (1 : ℝ)..‖x₁‖, pmlSigmaCounter t) / (1 * ‖x₁‖)
    set y₂₂ := (∫ t in (1 : ℝ)..‖x₂‖, pmlSigmaCounter t) / (1 * ‖x₂‖)
    have hB_num : 0 < Real.cos θ * (1 - y₂₁ ^ 2 + 200 * y₂₁) +
        (-Real.sin θ) * (2 * y₂₁ - 100 + 100 * y₂₁ ^ 2) :=
      lt_of_lt_of_eq (pmlCounter_radial_quad_num_pos hc_pos hx₁_ne hσ₁ rfl hxz₁) (by ring)
    have hC_num : 0 < Real.cos θ * (1 - y₂₂ ^ 2 + (1 / 50) * y₂₂) +
        (-Real.sin θ) * (2 * y₂₂ - 1 / 100 + (1 / 100) * y₂₂ ^ 2) :=
      lt_of_lt_of_eq (pmlCounter_radial_quad_num_pos hc_pos hx₂_ne hσ₂ rfl hxz₂) (by ring)
    have hB_re_pos : 0 < 1 - y₂₁ ^ 2 + 200 * y₂₁ := by nlinarith only [hy₂₁_pos, hy₂₁_lt]
    have hB_re_le : 1 - y₂₁ ^ 2 + 200 * y₂₁ ≤ 21 := by nlinarith only [hy₂₁_pos, hy₂₁_lt]
    have hB_im_le : 2 * y₂₁ - 100 + 100 * y₂₁ ^ 2 ≤ -98 := by nlinarith only [hy₂₁_pos, hy₂₁_lt]
    have hC_re_le : 1 - y₂₂ ^ 2 + (1 / 50) * y₂₂ ≤ -150 := by nlinarith only [hy₂₂_lo, hy₂₂_hi]
    have hC_im_pos : 0 < 2 * y₂₂ - 1 / 100 + (1 / 100) * y₂₂ ^ 2 := by nlinarith only [hy₂₂_lo]
    have hC_im_le : 2 * y₂₂ - 1 / 100 + (1 / 100) * y₂₂ ^ 2 ≤ 47 := by
      nlinarith only [hy₂₂_lo, hy₂₂_hi]
    set u := Real.cos θ
    set v := -Real.sin θ
    rcases le_or_gt u 0 with hu | hu <;> rcases le_or_gt v 0 with hv | hv
    · nlinarith only [hA, hu, hv]
    · nlinarith only [hB_num, hB_re_pos, hB_im_le, hu, hv]
    · nlinarith only [hC_num, hC_re_le, hC_im_pos, hu, hv]
    · have huv1 : 98 * v < 21 * u := by nlinarith only [hB_num, hB_re_le, hB_im_le, hu, hv]
      have huv2 : 150 * u < 47 * v := by nlinarith only [hC_num, hC_re_le, hC_im_le, hu, hv]
      linarith

/-- On the spherical annulus $R_1 < \|x\| < R_2$ ($0 < R_1 < R_2$, $\kappa > 0$), if $\sigma$ is
continuous, nondecreasing, and takes values in $[0, M]$ on $[R_1, R_2]$, then the spherical PML
tensor belongs to $L^\infty$ and is globally elliptic in direction $0$ with constant
$1 / (1 + (M / \kappa)^2)$. -/
theorem pml_elliptic_of_monotone {R₁ R₂ κ M : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (hκ : 0 < κ)
    {σ : ℝ → ℝ} (hσ_cont : ContinuousOn σ (Set.Icc R₁ R₂))
    (hσ_mono : MonotoneOn σ (Set.Icc R₁ R₂))
    (hσ_bd : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ σ r ∧ σ r ≤ M) :
    let D := annulus3 R₁ R₂
    let Λ := sphericalLambda (pmlS1 κ σ) (pmlS2 R₁ κ σ)
    MemTensorLInf D Λ ∧ IsEllipticityDirectionWith D Λ 0 (1 / (1 + (M / κ) ^ 2)) ∧
      IsEllipticTensor D Λ ∧ (0 : ℝ) ∈ thetaSet D Λ := by
  intro D Λ
  obtain ⟨hmem, hy_bd⟩ := pml_memTensorLInf hR₁ hR₁₂ hκ hσ_cont hσ_bd
  have hσ_int : IntervalIntegrable σ volume R₁ R₂ :=
    hσ_cont.intervalIntegrable_of_Icc hR₁₂.le
  let c : ℝ := 1 / (1 + (M / κ) ^ 2)
  have hc_pos : 0 < c := by positivity
  have hdir : IsEllipticityDirectionWith D Λ 0 c := by
    refine ⟨hc_pos, ?_⟩
    filter_upwards [ae_restrict_mem (isOpen_annulus3 R₁ R₂).measurableSet] with x hx z
    have hx_pos : 0 < ‖x‖ := hR₁.trans hx.1
    have hx_ne : x ≠ 0 := norm_pos_iff.mp hx_pos
    have hx_cc : ‖x‖ ∈ Set.Icc R₁ R₂ := ⟨hx.1.le, hx.2.le⟩
    obtain ⟨hy1_nn, hy1_le, hy2_nn, _⟩ := hy_bd ‖x‖ hx_cc
    have hint_le : ∫ t in R₁..‖x‖, σ t ≤ (‖x‖ - R₁) * σ ‖x‖ := by
      calc ∫ t in R₁..‖x‖, σ t
        _ ≤ ∫ _ in R₁..‖x‖, σ ‖x‖ := intervalIntegral.integral_mono_on hx.1.le
            (hσ_int.mono_set (Set.uIcc_subset_uIcc_left (Set.uIcc_of_le hR₁₂.le ▸ hx_cc)))
            (intervalIntegrable_const (μ := volume))
            fun t ht ↦ hσ_mono ⟨ht.1, ht.2.trans hx.2.le⟩ hx_cc ht.2
        _ = (‖x‖ - R₁) * σ ‖x‖ := by simp
    set y₁ := σ ‖x‖ / κ
    set y₂ := (∫ t in R₁..‖x‖, σ t) / (κ * ‖x‖)
    have hy2_le_y1 : y₂ ≤ y₁ := by
      dsimp [y₁, y₂]
      calc (∫ t in R₁..‖x‖, σ t) / (κ * ‖x‖)
        _ ≤ ((‖x‖ - R₁) * σ ‖x‖) / (κ * ‖x‖) :=
            div_le_div_of_nonneg_right hint_le (mul_pos hκ hx_pos).le
        _ ≤ (‖x‖ * σ ‖x‖) / (κ * ‖x‖) := by
            gcongr
            · exact (hσ_bd ‖x‖ hx_cc).1
            · linarith [hR₁.le]
        _ = σ ‖x‖ / κ := by field_simp [hκ.ne', hx_pos.ne']
    have hdiag := sphericalLambda_unitary_diagonal (pmlS1 κ σ) (pmlS2 R₁ κ σ) hx_ne
    obtain ⟨hw_norm, hquad⟩ := re_exp_mul_inner_mulVec_of_unitary_diagonal
      (sphericalLambdaUnitary_mem_unitaryGroup hx_ne) hdiag 0 z
    let w := toVecC (star (sphericalLambdaUnitary x) *ᵥ z.ofLp)
    have h0_re : c ≤ Complex.re (Complex.exp (Complex.I * (0 : ℝ)) *
        (pmlS2 R₁ κ σ ‖x‖ ^ 2 / pmlS1 κ σ ‖x‖)) := by
      have hd_eq : pmlS2 R₁ κ σ ‖x‖ ^ 2 / pmlS1 κ σ ‖x‖ =
          (1 + Complex.I * (y₂ : ℂ)) ^ 2 / (1 + Complex.I * (y₁ : ℂ)) := by
        simp [pmlS2_apply, pmlS1_apply, y₁, y₂]
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hd_eq,
        (pml_rad_eig_parts y₁ y₂).1]
      have hden1 : 0 < 1 + y₁ ^ 2 := by positivity
      have hdenM : 1 + y₁ ^ 2 ≤ 1 + (M / κ) ^ 2 := by gcongr
      have hnum : 1 ≤ 1 - y₂ ^ 2 + 2 * y₁ * y₂ := by nlinarith only [hy2_nn, hy2_le_y1]
      calc c = 1 / (1 + (M / κ) ^ 2) := rfl
        _ ≤ 1 / (1 + y₁ ^ 2) := div_le_div_of_nonneg_left zero_le_one hden1 hdenM
        _ ≤ (1 - y₂ ^ 2 + 2 * y₁ * y₂) / (1 + y₁ ^ 2) :=
            div_le_div_of_nonneg_right hnum hden1.le
    have h1_re : c ≤ Complex.re (Complex.exp (Complex.I * (0 : ℝ)) * pmlS1 κ σ ‖x‖) := by
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      have hre : (pmlS1 κ σ ‖x‖).re = 1 := by simp [pmlS1_apply]
      rw [hre]; exact (div_le_one (by positivity : (0 : ℝ) < 1 + (M / κ) ^ 2)).mpr (by nlinarith)
    rw [hquad]
    calc c * ‖z‖ ^ 2
      _ = ∑ i : Fin 3, ‖w i‖ ^ 2 * c := by
          rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq w, hw_norm, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by fin_cases i <;> [exact h0_re; exact h1_re; exact h1_re]) (sq_nonneg _)
  exact ⟨hmem, hdir, ⟨hmem, 0, c, hdir⟩, ⟨⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩, c, hdir⟩⟩

/-- On the spherical annulus $R_1 < \|x\| < R_2$ ($0 < R_1 < R_2$, $\kappa > 0$), if $\sigma$ is
continuous with $0 \le \sigma(r) \le M$ on $[R_1, R_2]$ and moderate absorption
$M / \kappa < \sqrt{3}$, then the spherical PML tensor is in $L^\infty$ and is globally elliptic
in direction $-\pi / 6$ with constant $(\sqrt{3} - M / \kappa) / (2(1 + (M / \kappa)^2))$. -/
theorem pml_elliptic_of_moderate_absorption {R₁ R₂ κ M : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂)
    (hκ : 0 < κ) (hM_lt : M / κ < Real.sqrt 3) {σ : ℝ → ℝ}
    (hσ_cont : ContinuousOn σ (Set.Icc R₁ R₂))
    (hσ_bd : ∀ r ∈ Set.Icc R₁ R₂, 0 ≤ σ r ∧ σ r ≤ M) :
    let D := annulus3 R₁ R₂
    let Λ := sphericalLambda (pmlS1 κ σ) (pmlS2 R₁ κ σ)
    let c := (Real.sqrt 3 - M / κ) / (2 * (1 + (M / κ) ^ 2))
    MemTensorLInf D Λ ∧ IsEllipticityDirectionWith D Λ (-Real.pi / 6) c ∧
      IsEllipticTensor D Λ ∧ (-Real.pi / 6 : ℝ) ∈ thetaSet D Λ := by
  intro D Λ c
  obtain ⟨hmem, hy_bd⟩ := pml_memTensorLInf hR₁ hR₁₂ hκ hσ_cont hσ_bd
  have hM_nn : 0 ≤ M / κ := by
    have := hy_bd R₁ ⟨le_rfl, hR₁₂.le⟩; exact this.1.trans this.2.1
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hM_lt) (by positivity)
  have hdir : IsEllipticityDirectionWith D Λ (-Real.pi / 6) c := by
    refine ⟨hc_pos, ?_⟩
    filter_upwards [ae_restrict_mem (isOpen_annulus3 R₁ R₂).measurableSet] with x hx z
    have hx_ne : x ≠ 0 := norm_pos_iff.mp (hR₁.trans hx.1)
    obtain ⟨hy1_nn, hy1_le, hy2_nn, hy2_le⟩ := hy_bd ‖x‖ ⟨hx.1.le, hx.2.le⟩
    set y₁ := σ ‖x‖ / κ
    set y₂ := (∫ t in R₁..‖x‖, σ t) / (κ * ‖x‖)
    have hdiag := sphericalLambda_unitary_diagonal (pmlS1 κ σ) (pmlS2 R₁ κ σ) hx_ne
    obtain ⟨hw_norm, hquad⟩ := re_exp_mul_inner_mulVec_of_unitary_diagonal
      (sphericalLambdaUnitary_mem_unitaryGroup hx_ne) hdiag (-Real.pi / 6) z
    let w := toVecC (star (sphericalLambdaUnitary x) *ᵥ z.ofLp)
    have hcos_eq : Real.cos (-Real.pi / 6) = Real.sqrt 3 / 2 := by
      rw [neg_div, Real.cos_neg, Real.cos_pi_div_six]
    have hsin_eq : Real.sin (-Real.pi / 6) = -(1 / 2) := by
      rw [neg_div, Real.sin_neg, Real.sin_pi_div_six]
    have h0_re : c ≤ Complex.re (Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ)) *
        (pmlS2 R₁ κ σ ‖x‖ ^ 2 / pmlS1 κ σ ‖x‖)) := by
      have hd_s : pmlS2 R₁ κ σ ‖x‖ ^ 2 / pmlS1 κ σ ‖x‖ =
          (1 + Complex.I * (y₂ : ℂ)) ^ 2 / (1 + Complex.I * (y₁ : ℂ)) := by
        simp [pmlS2_apply, pmlS1_apply, y₁, y₂]
      have h := pml_rad_eig_parts y₁ y₂
      rw [hd_s, ← Complex.re_add_im ((1 + Complex.I * (y₂ : ℂ)) ^ 2 / (1 + Complex.I * (y₁ : ℂ))),
        mul_comm _ Complex.I, re_exp_mul_one_add_I, h.1, h.2, hcos_eq, hsin_eq]
      have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hsqrt3_gt : 1 < Real.sqrt 3 := by nlinarith only [hsqrt3_sq, Real.sqrt_nonneg 3]
      have hsqrt3_lt2 : Real.sqrt 3 < 2 := by nlinarith only [hsqrt3_sq, Real.sqrt_nonneg 3]
      have hnum_ge : Real.sqrt 3 - M / κ ≤
          Real.sqrt 3 * (1 - y₂ ^ 2 + 2 * y₁ * y₂) + (2 * y₂ - y₁ + y₁ * y₂ ^ 2) := by
        have hpos_extra : 0 ≤ 2 * Real.sqrt 3 * y₁ * y₂ := by positivity
        have hexp : Real.sqrt 3 * (1 - y₂ ^ 2 + 2 * y₁ * y₂) + (2 * y₂ - y₁ + y₁ * y₂ ^ 2) =
            (Real.sqrt 3 - y₁) * (1 - y₂ ^ 2) + 2 * y₂ + 2 * Real.sqrt 3 * y₁ * y₂ := by ring
        rw [hexp]
        rcases le_or_gt y₂ 1 with hy2_1 | hy2_1
        · calc Real.sqrt 3 - M / κ
            _ ≤ (Real.sqrt 3 - M / κ) * (1 - y₂) + 2 * y₂ := by
                nlinarith only [hy2_nn, hM_nn, hM_lt, hsqrt3_lt2]
            _ ≤ (Real.sqrt 3 - y₁) * (1 - y₂) + 2 * y₂ := by
                have hsub : 0 ≤ 1 - y₂ := sub_nonneg.mpr hy2_1
                have hle : Real.sqrt 3 - M / κ ≤ Real.sqrt 3 - y₁ := by linarith
                nlinarith only [hsub, hle]
            _ ≤ (Real.sqrt 3 - y₁) * (1 - y₂ ^ 2) + 2 * y₂ := by
                have h1 : 1 - y₂ ≤ 1 - y₂ ^ 2 := by nlinarith only [hy2_nn, hy2_1]
                have h2 : 0 ≤ Real.sqrt 3 - y₁ := sub_nonneg.mpr (hy1_le.trans hM_lt.le)
                nlinarith only [h1, h2]
            _ ≤ (Real.sqrt 3 - y₁) * (1 - y₂ ^ 2) + 2 * y₂ +
                  2 * Real.sqrt 3 * y₁ * y₂ := by linarith
        · have hy2_sq : 0 ≤ y₂ ^ 2 - 1 := by nlinarith only [hy2_1]
          have h1 : Real.sqrt 3 * (1 - y₂ ^ 2) ≤ (Real.sqrt 3 - y₁) * (1 - y₂ ^ 2) := by
            have hd : 0 ≤ y₁ * (y₂ ^ 2 - 1) := mul_nonneg hy1_nn hy2_sq
            linarith
          have h2 : (Real.sqrt 3 - y₂) * (1 + Real.sqrt 3 * y₂) =
              Real.sqrt 3 * (1 - y₂ ^ 2) + 2 * y₂ := by
            calc (Real.sqrt 3 - y₂) * (1 + Real.sqrt 3 * y₂)
              _ = Real.sqrt 3 + (Real.sqrt 3 * Real.sqrt 3 - 1) * y₂ - Real.sqrt 3 * y₂ ^ 2 := by
                  ring
              _ = Real.sqrt 3 * (1 - y₂ ^ 2) + 2 * y₂ := by rw [← sq, hsqrt3_sq]; ring
          have h3 : Real.sqrt 3 - M / κ ≤ (Real.sqrt 3 - y₂) * (1 + Real.sqrt 3 * y₂) :=
            calc Real.sqrt 3 - M / κ = (Real.sqrt 3 - M / κ) * 1 := (mul_one _).symm
              _ ≤ (Real.sqrt 3 - y₂) * (1 + Real.sqrt 3 * y₂) :=
                  mul_le_mul (by linarith) (by nlinarith only [hy2_nn, hsqrt3_gt])
                    zero_le_one (by linarith [hM_lt, hy2_le])
          linarith
      have hden1 : 0 < 1 + y₁ ^ 2 := by positivity
      have hdenM : 1 + y₁ ^ 2 ≤ 1 + (M / κ) ^ 2 := by gcongr
      calc c = (Real.sqrt 3 - M / κ) / (2 * (1 + (M / κ) ^ 2)) := rfl
        _ ≤ (Real.sqrt 3 - M / κ) / (2 * (1 + y₁ ^ 2)) :=
            div_le_div_of_nonneg_left (sub_pos.mpr hM_lt).le (by positivity) (by linarith)
        _ ≤ (Real.sqrt 3 * (1 - y₂ ^ 2 + 2 * y₁ * y₂) +
              (2 * y₂ - y₁ + y₁ * y₂ ^ 2)) / (2 * (1 + y₁ ^ 2)) :=
            div_le_div_of_nonneg_right hnum_ge (by positivity)
        _ = (Real.sqrt 3 / 2) * ((1 - y₂ ^ 2 + 2 * y₁ * y₂) / (1 + y₁ ^ 2)) -
              (-(1 / 2)) * ((2 * y₂ - y₁ + y₁ * y₂ ^ 2) / (1 + y₁ ^ 2)) := by
            field_simp [hden1.ne']; ring
    have h1_re : c ≤ Complex.re (Complex.exp (Complex.I * ((-Real.pi / 6 : ℝ) : ℂ)) *
        pmlS1 κ σ ‖x‖) := by
      have hs1_eq : pmlS1 κ σ ‖x‖ = ((1 : ℝ) : ℂ) + Complex.I * (y₁ : ℂ) := by
        simp [pmlS1_apply, y₁]
      rw [hs1_eq, re_exp_mul_one_add_I, hcos_eq, hsin_eq]
      have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have h1 : Real.sqrt 3 - M / κ ≤ Real.sqrt 3 := by linarith
      calc c = (Real.sqrt 3 - M / κ) / (2 * (1 + (M / κ) ^ 2)) := rfl
        _ ≤ Real.sqrt 3 / 2 := div_le_div₀ hsqrt3_nn h1 two_pos (by nlinarith)
        _ ≤ (Real.sqrt 3 / 2) * 1 - (-(1 / 2)) * y₁ := by linarith
    rw [hquad]
    calc c * ‖z‖ ^ 2
      _ = ∑ i : Fin 3, ‖w i‖ ^ 2 * c := by
          rw [← Finset.sum_mul, ← EuclideanSpace.norm_sq_eq w, hw_norm, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (by fin_cases i <;> [exact h0_re; exact h1_re; exact h1_re]) (sq_nonneg _)
  exact ⟨hmem, hdir, ⟨hmem, -Real.pi / 6, c, hdir⟩,
    ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, c, hdir⟩⟩

end GeometricMedia

end Papers.arxiv_2407_09834

end
