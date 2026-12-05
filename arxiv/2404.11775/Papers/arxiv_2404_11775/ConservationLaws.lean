module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evan Habbershaw, Cory D. Hauck, Jingwei Hu,
   Jeffrey R. Haack, "A Nonlinear, Conservative, Entropic Fokker-Planck Model for Multi-Species
   Collisions", arXiv:2404.11775 (v1), https://arxiv.org/abs/2404.11775. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2404_11775.AdmissibleDensity
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
/-!
# Conservation Laws, Symmetry Constraints, and Moment Relaxation Rates
Velocity moment identities, pairwise conservation and symmetry equivalence, symmetric mixture
weights, macroscopic moment ODEs, global invariants (`u^∞`, `T^∞ > 0`), and binary-pair
relaxation rates (`arXiv:2404.11775v1`, Section 3 and Appendix B).
## Main declarations

* `Papers.arxiv_2404_11775.integral_linearFokkerPlanckOp_eq_zero`,
  `Papers.arxiv_2404_11775.integral_linearFokkerPlanckOp_smul_id`,
  `Papers.arxiv_2404_11775.integral_norm_sq_mul_linearFokkerPlanckOp`,
  `Papers.arxiv_2404_11775.integral_pairwiseCollisionOp_smul_id`, and
  `Papers.arxiv_2404_11775.integral_norm_sq_mul_pairwiseCollisionOp`: velocity moments of
  `linearFokkerPlanckOp` and `pairwiseCollisionOp`.
* `Papers.arxiv_2404_11775.IsPairwiseConservative`,
  `Papers.arxiv_2404_11775.IsConservationParameterRelations`,
  `Papers.arxiv_2404_11775.isModelSymmetric_iff_isConservationParameterRelations`,
  `Papers.arxiv_2404_11775.isPairwiseConservative_iff_parameterRelations_ne`, and
  `Papers.arxiv_2404_11775.symmetricMixtureTemperature`: pairwise conservation laws,
  parameter symmetry equivalence, and symmetric mixture specialization.
* `Papers.arxiv_2404_11775.hasDerivWithinAt_speciesDensity`,
  `Papers.arxiv_2404_11775.hasDerivWithinAt_speciesMomentum`,
  `Papers.arxiv_2404_11775.hasDerivWithinAt_speciesKineticEnergy`,
  `Papers.arxiv_2404_11775.hasDerivWithinAt_speciesTemperature`,
  `Papers.arxiv_2404_11775.hasDerivWithinAt_temperature`,
  `Papers.arxiv_2404_11775.totalMomentum_eq`, `Papers.arxiv_2404_11775.totalKineticEnergy_eq`,
  `Papers.arxiv_2404_11775.equilibriumVelocity_eq`,
  `Papers.arxiv_2404_11775.equilibriumTemperature_eq`,
  `Papers.arxiv_2404_11775.equilibriumTemperature_pos`,
  `Papers.arxiv_2404_11775.derivWithin_speciesMomentumDiff`, and
  `Papers.arxiv_2404_11775.derivWithin_speciesTemperatureDiff`: moment ODEs, global invariants,
  and binary-pair relaxation rates.

## Source correspondence
* `main.tex` (`arXiv:2404.11775v1`), Section 3 and Appendix B.
## Formalization Notes
None.
-/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2404_11775
open Filter InnerProductSpace MeasureTheory Real
open scoped ContDiff Gradient RealInnerProductSpace
/-! ### 1. Moment Identities for Fokker-Planck and Pairwise Collision Operators -/
section MomentIdentities
variable {d : ℕ}
private lemma fpFlux_eq_grad_add {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f) {n θ : ℝ}
    (hn : 0 < n) (hθ : 0 < θ) (u w : Vel d) : maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n
      u θ z) w = ∇ f w + θ⁻¹ • (f w • (w - u)) := by
  rw [maxwellian_smul_gradient_div_eq ((maxwellian_contDiff u).differentiable (by simp) w)
    (hf.contDiff.differentiable (by simp) w) (maxwellian_pos hn hθ u w),
    gradient_log_maxwellian hn hθ u w, neg_smul, smul_neg, sub_neg_eq_add, smul_comm]
private lemma differentiable_fpFlux {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f) {n θ : ℝ}
    (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) : Differentiable ℝ (fun w ↦ maxwellian n u θ w •
      ∇ (fun z ↦ f z / maxwellian n u θ z) w) := (funext (fpFlux_eq_grad_add hf hn hθ u)) ▸
  ((hf.contDiff.gradient_right (m := 1) (by simp)).differentiable one_ne_zero).fun_add
    (((hf.contDiff.differentiable (by simp)).fun_smul (differentiable_fun_id.fun_sub
      (differentiable_const u))).const_smul θ⁻¹)
private lemma pairwiseCollisionOp_eq_mul_fp {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f)
    {θ : ℝ} (hθ : 0 < θ) (lam : ℝ) (u : Vel d) : pairwiseCollisionOp lam θ u f = fun v ↦
      (lam * θ) * linearFokkerPlanckOp (maxwellian 1 u θ) f v := funext
  (pairwiseCollisionOp_eq_linearFokkerPlanckOp zero_lt_one hθ lam u (hf.contDiff.of_le (by simp)))
private lemma integral_smul_id_eq {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f) {m : ℝ}
    (hm : m ≠ 0) : ∫ v, f v • v = numberDensity f • bulkVelocity m f := by
  rw [bulkVelocity_eq_inv_numberDensity_smul hm f, smul_smul,
    mul_inv_cancel₀ hf.numberDensity_pos.ne', one_smul]
/-- Zeroth velocity moment of `linearFokkerPlanckOp (maxwellian n u θ) f` vanishes. -/
theorem integral_linearFokkerPlanckOp_eq_zero {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f)
    {n θ : ℝ} (hn : 0 < n) (hθ : 0 < θ) (u : Vel d) : ∫ v, linearFokkerPlanckOp (maxwellian n u θ)
      f v = 0 := by simpa [linearFokkerPlanckOp_def] using
  integral_vecDivergence_eq_zero (hf.hasZeroBoundaryFlux_fpFlux hn hθ u)
/-- Zeroth velocity moment of `pairwiseCollisionOp lam θ u f` vanishes. -/
theorem integral_pairwiseCollisionOp_eq_zero {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f)
    {θ : ℝ} (hθ : 0 < θ) (lam : ℝ) (u : Vel d) : ∫ v, pairwiseCollisionOp lam θ u f v = 0 := by
  rw [pairwiseCollisionOp_eq_mul_fp hf hθ lam u, integral_const_mul,
    integral_linearFokkerPlanckOp_eq_zero hf zero_lt_one hθ u, mul_zero]
/-- First velocity moment of `m * linearFokkerPlanckOp (maxwellian n u θ) f`. -/
theorem integral_linearFokkerPlanckOp_smul_id {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f)
    {n θ m : ℝ} (hn : 0 < n) (hθ : 0 < θ) (hm : m ≠ 0) (u : Vel d) : ∫ v, (m *
      linearFokkerPlanckOp (maxwellian n u θ) f v) • v = (-(massDensity m f / θ)) •
        (bulkVelocity m f - u) := by
  have hint : Integrable (fun v ↦ θ⁻¹ • (f v • v - f v • u)) := (hf.integrable_smul_id.sub
    (hf.integrable.smul_const u)).smul θ⁻¹
  rw [show (fun v : Vel d ↦ (m * linearFokkerPlanckOp (maxwellian n u θ) f v) • v) = fun v ↦ m •
      (vecDivergence _ v • v) from funext fun _ ↦ by rw [linearFokkerPlanckOp_def, mul_smul],
    integral_smul, integral_vecDivergence_smul_id_eq_neg (differentiable_fpFlux hf hn hθ u)
      (hf.hasZeroBoundaryFlux_coord_fpFlux hn hθ u) (hf.integrable_linearFokkerPlanckOp_smul_id
      hn hθ u), smul_neg, show (fun w ↦ maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z)
      w) = fun v ↦ ∇ f v + θ⁻¹ • (f v • v - f v • u) from funext fun v ↦ by rw [fpFlux_eq_grad_add
      hf hn hθ u v, smul_sub], integral_add hf.integrable_gradient hint, integral_smul,
    integral_sub hf.integrable_smul_id (hf.integrable.smul_const u), hf.integral_gradient_eq_zero,
    zero_add, integral_smul_id_eq hf hm, integral_smul_const, ← numberDensity_def, ← smul_sub,
    smul_smul, smul_smul, ← neg_smul, massDensity_def]; congr 1; field_simp [hθ.ne']
/-- First velocity moment of `m * pairwiseCollisionOp lam θ u f`. -/
theorem integral_pairwiseCollisionOp_smul_id {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f)
    {θ m : ℝ} (hθ : 0 < θ) (hm : m ≠ 0) (lam : ℝ) (u : Vel d) : ∫ v, (m * pairwiseCollisionOp
      lam θ u f v) • v = (massDensity m f * lam) • (u - bulkVelocity m f) := by
  rw [show (fun v : Vel d ↦ (m * pairwiseCollisionOp lam θ u f v) • v) = fun v ↦ (lam * θ) •
      ((m * linearFokkerPlanckOp (maxwellian 1 u θ) f v) • v) from funext fun v ↦ by
        rw [congrFun (pairwiseCollisionOp_eq_mul_fp hf hθ lam u) v, mul_left_comm, mul_smul],
    integral_smul, integral_linearFokkerPlanckOp_smul_id hf zero_lt_one hθ hm u, smul_smul,
    ← neg_sub u (bulkVelocity m f), smul_neg, ← neg_smul]; congr 1; field_simp [hθ.ne']
/-- Second velocity moment of `(m * ‖v‖^2 / 2) * linearFokkerPlanckOp (maxwellian n u θ) f`. -/
theorem integral_norm_sq_mul_linearFokkerPlanckOp {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : d ≠ 0) {n θ m : ℝ} (hn : 0 < n) (hθ : 0 < θ)
    (hm : m ≠ 0) (u : Vel d) : ∫ v, (m * (‖v‖ ^ 2 / 2)) * linearFokkerPlanckOp (maxwellian n u θ)
      f v = -(massDensity m f * ⟪bulkVelocity m f, bulkVelocity m f - u⟫) / θ - (d : ℝ) *
        massDensity m f * (temperature d m f / m - θ) / θ := by
  let F := fun w ↦ maxwellian n u θ w • ∇ (fun z ↦ f z / maxwellian n u θ z) w
  have hsplit (v) : ⟪v, F v⟫ = ⟪v, ∇ f v⟫ + θ⁻¹ * (‖v‖ ^ 2 * f v - ⟪f v • v, u⟫) := by
    dsimp [F]; rw [fpFlux_eq_grad_add hf hn hθ u v, inner_add_right, real_inner_smul_right,
      smul_sub, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_smul_left]; ring
  have hint : Integrable (fun v ↦ θ⁻¹ * (‖v‖ ^ 2 * f v - ⟪f v • v, u⟫)) :=
    (hf.integrable_norm_sq.sub (hf.integrable_smul_id.inner_const u)).const_mul θ⁻¹
  have hgrad : Integrable (fun v ↦ ⟪v, ∇ f v⟫) := ((hf.integrable_inner_fpFlux hn hθ u).sub
    hint).congr (ae_of_all _ fun v ↦ by change ⟪v, F v⟫ - _ = _; rw [hsplit v]; ring)
  have hE := kineticEnergyDensity_eq hm hd hf.integrable hf.integrable_smul_id hf.integrable_norm_sq
    hf.numberDensity_pos.ne'
  rw [kineticEnergyDensity_def, massDensity_def] at hE; simp_rw [mul_assoc] at hE
  rw [integral_const_mul] at hE
  have hnorm2 : ∫ v, ‖v‖ ^ 2 * f v = numberDensity f * ‖bulkVelocity m f‖ ^ 2 + (d : ℝ) *
      numberDensity f * (temperature d m f / m) := by field_simp [hm] at hE ⊢; linarith
  have hinner_u : ∫ v, ⟪f v • v, u⟫ = numberDensity f * ⟪bulkVelocity m f, u⟫ := by rw [show
    (fun v ↦ ⟪f v • v, u⟫) = fun v ↦ ⟪u, f v • v⟫ from funext fun _ ↦ real_inner_comm _ _,
    integral_inner hf.integrable_smul_id u, integral_smul_id_eq hf hm, real_inner_smul_right,
    real_inner_comm]
  rw [show (fun v : Vel d ↦ (m * (‖v‖ ^ 2 / 2)) * linearFokkerPlanckOp (maxwellian n u θ) f v) =
      fun v ↦ (m / 2) * (‖id v‖ ^ 2 * vecDivergence F v) from funext fun _ ↦ by
        rw [linearFokkerPlanckOp_def]; dsimp only [id]; ring, integral_const_mul,
    integral_mul_vecDivergence_eq_neg ((contDiff_id.norm_sq ℝ (n := 1)).differentiable one_ne_zero)
      (differentiable_fpFlux hf hn hθ u) (hf.hasZeroBoundaryFlux_norm_sq_fpFlux hn hθ u)
      (hf.integrable_norm_sq_linearFokkerPlanckOp hn hθ u), show (fun v : Vel d ↦ ⟪∇ (fun y : Vel d
        ↦ ‖id y‖ ^ 2) v, _⟫) = fun v ↦ (2 : ℝ) * ⟪v, F v⟫ from funext fun v ↦ by rw [show (fun y :
          Vel d ↦ ‖id y‖ ^ 2) = fun y ↦ ‖y - 0‖ ^ 2 from funext fun _ ↦ by simp,
          TauCeti.gradient_norm_sq_sub (0 : Vel d) v, sub_zero, real_inner_smul_left],
    integral_const_mul, funext hsplit, integral_add hgrad hint, integral_const_mul, integral_sub
      hf.integrable_norm_sq (hf.integrable_smul_id.inner_const u), hf.integral_inner_gradient_eq,
    hnorm2, hinner_u, massDensity_def, inner_sub_right, real_inner_self_eq_norm_sq]
  field_simp [hm, hθ.ne']; ring
/-- Second velocity moment of `(m * ‖v‖^2 / 2) * pairwiseCollisionOp lam θ u f`. -/
theorem integral_norm_sq_mul_pairwiseCollisionOp {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) (hd : d ≠ 0) {θ m : ℝ} (hθ : 0 < θ) (hm : m ≠ 0)
    (lam : ℝ) (u : Vel d) : ∫ v, (m * (‖v‖ ^ 2 / 2)) * pairwiseCollisionOp lam θ u f v =
      massDensity m f * lam * ⟪bulkVelocity m f, u - bulkVelocity m f⟫ + (d : ℝ) * numberDensity f
        * lam * (m * θ - temperature d m f) := by
  rw [show (fun v : Vel d ↦ (m * (‖v‖ ^ 2 / 2)) * pairwiseCollisionOp lam θ u f v) = fun v ↦
      (lam * θ) * ((m * (‖v‖ ^ 2 / 2)) * linearFokkerPlanckOp (maxwellian 1 u θ) f v) from
        funext fun v ↦ by rw [congrFun (pairwiseCollisionOp_eq_mul_fp hf hθ lam u) v]; ring,
    integral_const_mul, integral_norm_sq_mul_linearFokkerPlanckOp hf hd zero_lt_one hθ hm u,
    massDensity_def, ← neg_sub u (bulkVelocity m f), inner_neg_right]; field_simp [hm, hθ.ne']; ring
end MomentIdentities
/-! ### 2. Pairwise Conservation, Parameter Symmetry Relations, and Symmetric Mixtures -/
section PairwiseConservation
variable {d N : ℕ}
private lemma mixtureBulkVelocity_sub (α : Fin N → Fin N → ℝ) (u : Fin N → Vel d) (a b : Fin N) :
    mixtureBulkVelocity α u a b - u a = (1 - α a b) • (u b - u a) := by
  rw [mixtureBulkVelocity_def]; module
private lemma mixtureTemperature_sub (β γ : Fin N → Fin N → ℝ) (u : Fin N → Vel d) (T : Fin N → ℝ)
    (a b : Fin N) : mixtureTemperature d β γ u T a b - T a = (1 - β a b) * (T b - T a) +
      (1 / (d : ℝ)) * γ a b * ‖u a - u b‖ ^ 2 := by rw [mixtureTemperature_def]; ring
/-- Pairwise momentum and kinetic-energy conservation for M-LB collision operators. -/
def IsPairwiseConservative (d N : ℕ) (m : Fin N → ℝ) (lam α β γ : Fin N → Fin N → ℝ)
    (f : Fin N → Vel d → ℝ) : Prop := ∀ i j : Fin N, let u := fun k ↦ bulkVelocity (m k) (f k)
  let T := fun k ↦ temperature d (m k) (f k)
  ((∫ v, (m i * pairwiseCollisionOp (lam i j) (mixtureTheta (m i) (mixtureTemperature d β γ u T
    i j)) (mixtureBulkVelocity α u i j) (f i) v) • v) + (∫ v, (m j * pairwiseCollisionOp (lam j i)
    (mixtureTheta (m j) (mixtureTemperature d β γ u T j i)) (mixtureBulkVelocity α u j i) (f j) v)
    • v) = 0) ∧ ((∫ v, (m i * (‖v‖ ^ 2 / 2)) * pairwiseCollisionOp (lam i j) (mixtureTheta (m i)
    (mixtureTemperature d β γ u T i j)) (mixtureBulkVelocity α u i j) (f i) v) + (∫ v, (m j *
    (‖v‖ ^ 2 / 2)) * pairwiseCollisionOp (lam j i) (mixtureTheta (m j) (mixtureTemperature d β γ u
    T j i)) (mixtureBulkVelocity α u j i) (f j) v) = 0)
theorem isPairwiseConservative_iff (d N : ℕ) (m : Fin N → ℝ) (lam α β γ : Fin N → Fin N → ℝ)
    (f : Fin N → Vel d → ℝ) : IsPairwiseConservative d N m lam α β γ f ↔ ∀ i j : Fin N,
      let u := fun k ↦ bulkVelocity (m k) (f k); let T := fun k ↦ temperature d (m k) (f k)
      ((∫ v, (m i * pairwiseCollisionOp (lam i j) (mixtureTheta (m i) (mixtureTemperature d β γ u
        T i j)) (mixtureBulkVelocity α u i j) (f i) v) • v) + (∫ v, (m j * pairwiseCollisionOp
        (lam j i) (mixtureTheta (m j) (mixtureTemperature d β γ u T j i)) (mixtureBulkVelocity α u
        j i) (f j) v) • v) = 0) ∧ ((∫ v, (m i * (‖v‖ ^ 2 / 2)) * pairwiseCollisionOp (lam i j)
        (mixtureTheta (m i) (mixtureTemperature d β γ u T i j)) (mixtureBulkVelocity α u i j) (f i)
        v) + (∫ v, (m j * (‖v‖ ^ 2 / 2)) * pairwiseCollisionOp (lam j i) (mixtureTheta (m j)
        (mixtureTemperature d β γ u T j i)) (mixtureBulkVelocity α u j i) (f j) v) = 0) := Iff.rfl
/-- Explicit `(j, i)` conservation parameter relations for `α`, `β`, `γ`. -/
def IsConservationParameterRelations (m n : Fin N → ℝ) (lam α β γ : Fin N → Fin N → ℝ) : Prop :=
  ∀ i j : Fin N, α j i = 1 - ((m i * n i * lam i j) / (m j * n j * lam j i)) * (1 - α i j) ∧
    β j i = 1 - ((n i * lam i j) / (n j * lam j i)) * (1 - β i j) ∧ γ j i = (1 / (n j * lam j i))
      * (m i * n i * lam i j * (1 - α i j) - n i * lam i j * γ i j)
theorem isConservationParameterRelations_iff (m n : Fin N → ℝ) (lam α β γ : Fin N → Fin N → ℝ) :
    IsConservationParameterRelations m n lam α β γ ↔ ∀ i j : Fin N, α j i = 1 - ((m i * n i *
      lam i j) / (m j * n j * lam j i)) * (1 - α i j) ∧ β j i = 1 - ((n i * lam i j) / (n j *
      lam j i)) * (1 - β i j) ∧ γ j i = (1 / (n j * lam j i)) * (m i * n i * lam i j * (1 - α i j)
      - n i * lam i j * γ i j) := Iff.rfl
/-- Equivalence between `IsModelSymmetric` and `IsConservationParameterRelations`. -/
theorem isModelSymmetric_iff_isConservationParameterRelations {m n : Fin N → ℝ}
    {lam α β γ : Fin N → Fin N → ℝ} (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0) (hlam : ∀ i j,
      lam i j ≠ 0) : IsModelSymmetric m n lam α β γ ↔ IsConservationParameterRelations m n lam α β γ
      := by
  rw [isModelSymmetric_iff, isConservationParameterRelations_iff]
  refine ⟨fun ⟨hδ, hβ, hγ⟩ i j ↦ ?_, fun h ↦ ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩⟩
  · have h1 := hδ i j; have h2 := hβ i j; have h3 := hγ i j; simp only [deltaParam_def] at h1 h3
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [hm j, hn j, hlam j i] <;> linarith
  all_goals rcases h i j with ⟨hα, hβ, hγ⟩; try simp only [deltaParam_def]
  all_goals field_simp [hm j, hn j, hlam j i] at hα hβ hγ; linarith
private lemma pairwiseMoment_sums_eq {f : Fin N → Vel d → ℝ} {m : Fin N → ℝ}
    (lam α : Fin N → Fin N → ℝ) {β γ : Fin N → Fin N → ℝ} (hd : d ≠ 0) (hm : ∀ i, m i ≠ 0)
    (hf : ∀ i, IsAdmissibleVelocityDensity d (f i)) (hθ : ∀ i j, 0 < mixtureTheta (m i)
      (mixtureTemperature d β γ (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k)
        (f k)) i j)) (i j : Fin N) : let n := fun k ↦ numberDensity (f k)
    let u := fun k ↦ bulkVelocity (m k) (f k); let T := fun k ↦ temperature d (m k) (f k)
    ((∫ v, (m i * pairwiseCollisionOp (lam i j) (mixtureTheta (m i) (mixtureTemperature d β γ u T
      i j)) (mixtureBulkVelocity α u i j) (f i) v) • v) + (∫ v, (m j * pairwiseCollisionOp (lam j i)
      (mixtureTheta (m j) (mixtureTemperature d β γ u T j i)) (mixtureBulkVelocity α u j i) (f j) v)
      • v) = (deltaParam m n lam α i j - deltaParam m n lam α j i) • (u j - u i)) ∧
    ((∫ v, (m i * (‖v‖ ^ 2 / 2)) * pairwiseCollisionOp (lam i j) (mixtureTheta (m i)
      (mixtureTemperature d β γ u T i j)) (mixtureBulkVelocity α u i j) (f i) v) + (∫ v, (m j *
      (‖v‖ ^ 2 / 2)) * pairwiseCollisionOp (lam j i) (mixtureTheta (m j) (mixtureTemperature d β γ
      u T j i)) (mixtureBulkVelocity α u j i) (f j) v) = deltaParam m n lam α i j * ⟪u i, u j - u i⟫
      + deltaParam m n lam α j i * ⟪u j, u i - u j⟫ + (d : ℝ) * (n i * lam i j * (1 - β i j) -
      n j * lam j i * (1 - β j i)) * (T j - T i) + (n i * lam i j * γ i j + n j * lam j i * γ j i)
      * ‖u i - u j‖ ^ 2) := by
  intro n u T; refine ⟨?_, ?_⟩
  · rw [integral_pairwiseCollisionOp_smul_id (hf i) (hθ i j) (hm i) (lam i j),
      integral_pairwiseCollisionOp_smul_id (hf j) (hθ j i) (hm j) (lam j i)]; simp only [u,
      mixtureBulkVelocity_sub, smul_smul, massDensity_def]
    rw [← deltaParam_def m n lam α i j, ← deltaParam_def m n lam α j i]; module
  · rw [integral_norm_sq_mul_pairwiseCollisionOp (hf i) hd (hθ i j) (hm i) (lam i j),
      integral_norm_sq_mul_pairwiseCollisionOp (hf j) hd (hθ j i) (hm j) (lam j i),
      mixtureTheta_def, mul_div_cancel₀ _ (hm i), mixtureTheta_def, mul_div_cancel₀ _ (hm j)]
    simp only [n, u, T, mixtureBulkVelocity_sub, mixtureTemperature_sub, real_inner_smul_right,
      massDensity_def, ← mul_assoc, norm_sub_rev (u j) (u i), ← deltaParam_def m n lam α]
    field_simp [Nat.cast_ne_zero.mpr hd]; ring
private lemma kinetic_cross_eq_neg_norm_sq {δ₁ δ₂ : ℝ} {u₁ u₂ : Vel d} (hmom : (δ₁ - δ₂) •
    (u₂ - u₁) = 0) : δ₁ * ⟪u₁, u₂ - u₁⟫ + δ₂ * ⟪u₂, u₁ - u₂⟫ = -δ₁ * ‖u₁ - u₂‖ ^ 2 := by
  have hmeq : δ₁ • (u₂ - u₁) = δ₂ • (u₂ - u₁) := by rwa [sub_smul, sub_eq_zero] at hmom
  have hid : δ₂ * ⟪u₂, u₁ - u₂⟫ = -(δ₁ * ⟪u₂, u₂ - u₁⟫) := by rw [← real_inner_smul_right,
    ← neg_sub u₂ u₁, smul_neg, inner_neg_right, ← hmeq, real_inner_smul_right]
  rw [hid, ← sub_eq_add_neg, ← mul_sub, ← inner_sub_left, ← neg_sub u₁ u₂, inner_neg_right,
    real_inner_self_eq_norm_sq]; ring
/-- Fixed-distribution reduction of `IsPairwiseConservative` to species moment differences. -/
theorem isPairwiseConservative_iff_moment_relations {d N : ℕ} (hd : d ≠ 0) {m : Fin N → ℝ}
    (hm : ∀ i, m i ≠ 0) {lam α β γ : Fin N → Fin N → ℝ} {f : Fin N → Vel d → ℝ}
    (hf : ∀ i, IsAdmissibleVelocityDensity d (f i)) (hθ : ∀ i j, 0 < mixtureTheta (m i)
      (mixtureTemperature d β γ (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k)
        (f k)) i j)) : IsPairwiseConservative d N m lam α β γ f ↔ ∀ i j : Fin N,
      ((deltaParam m (fun k ↦ numberDensity (f k)) lam α i j - deltaParam m
        (fun k ↦ numberDensity (f k)) lam α j i) • (bulkVelocity (m j) (f j) -
        bulkVelocity (m i) (f i)) = 0) ∧ ((d : ℝ) * (numberDensity (f i) * lam i j * (1 - β i j)
        - numberDensity (f j) * lam j i * (1 - β j i)) * (temperature d (m j) (f j) -
        temperature d (m i) (f i)) + (numberDensity (f i) * lam i j * γ i j + numberDensity (f j)
        * lam j i * γ j i - deltaParam m (fun k ↦ numberDensity (f k)) lam α i j) *
        ‖bulkVelocity (m i) (f i) - bulkVelocity (m j) (f j)‖ ^ 2 = 0) := by
  rw [isPairwiseConservative_iff]; refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩ <;> obtain ⟨hmom,
    hene⟩ := pairwiseMoment_sums_eq lam α hd hm hf hθ i j <;> rcases h i j with ⟨h1, h2⟩
  · rw [hmom] at h1; rw [hene, kinetic_cross_eq_neg_norm_sq h1] at h2; exact ⟨h1, by linarith⟩
  · dsimp only; rw [hmom, hene, kinetic_cross_eq_neg_norm_sq h1]; exact ⟨h1, by linarith⟩
/-- `IsModelSymmetric` implies `IsPairwiseConservative` for matching-density profiles. -/
theorem isPairwiseConservative_of_isModelSymmetric {d N : ℕ} (hd : d ≠ 0) {m n : Fin N → ℝ}
    (hm : ∀ i, m i ≠ 0) {lam α β γ : Fin N → Fin N → ℝ} (hsym : IsModelSymmetric m n lam α β γ)
    {f : Fin N → Vel d → ℝ} (hf : ∀ i, IsAdmissibleVelocityDensity d (f i))
    (hnf : ∀ i, numberDensity (f i) = n i) (hθ : ∀ i j, 0 < mixtureTheta (m i) (mixtureTemperature
      d β γ (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k) (f k)) i j)) :
    IsPairwiseConservative d N m lam α β γ f := by
  rw [isPairwiseConservative_iff_moment_relations hd hm hf hθ]; intro i j; have hδ :=
    hsym.delta_symm i j; have hγ := hsym.gamma_symm i j; simp_rw [show (fun k ↦ numberDensity
    (f k)) = n from funext hnf, hnf, hδ, hsym.beta_symm i j]; exact ⟨by simp, by rw [show n i *
    lam i j * γ i j + n j * lam j i * γ j i - deltaParam m n lam α j i = 0 by linarith]; simp⟩
/-- Parameter conservation relations imply `IsPairwiseConservative` for admissible profiles. -/
theorem isPairwiseConservative_of_isConservationParameterRelations {d N : ℕ} (hd : d ≠ 0)
    {m n : Fin N → ℝ} (hm : ∀ i, m i ≠ 0) (hn : ∀ i, n i ≠ 0) {lam α β γ : Fin N → Fin N → ℝ}
    (hlam : ∀ i j, lam i j ≠ 0) (hrel : IsConservationParameterRelations m n lam α β γ)
    {f : Fin N → Vel d → ℝ} (hf : ∀ i, IsAdmissibleVelocityDensity d (f i))
    (hnf : ∀ i, numberDensity (f i) = n i) (hθ : ∀ i j, 0 < mixtureTheta (m i) (mixtureTemperature d
      β γ (fun k ↦ bulkVelocity (m k) (f k)) (fun k ↦ temperature d (m k) (f k)) i j)) :
    IsPairwiseConservative d N m lam α β γ f := isPairwiseConservative_of_isModelSymmetric hd hm
  ((isModelSymmetric_iff_isConservationParameterRelations hm hn hlam).mpr hrel) hf hnf hθ
private lemma testMaxwellian_props {d N : ℕ} (hd : 0 < d) {m n : Fin N → ℝ} (hm : ∀ i, 0 < m i)
    (hn : ∀ i, 0 < n i) {β γ : Fin N → Fin N → ℝ} {B : ℝ} (hB : ∀ a b, |β a b| + |1 - β a b| +
      |γ a b| ≤ B) (hB1 : 1 ≤ B) (u : Fin N → Vel d) (T : Fin N → ℝ) (hT : ∀ k, |T k - 1| ≤
      (2 * B)⁻¹) (hu : ∀ a b, ‖u a - u b‖ ^ 2 ≤ (2 * B)⁻¹) :
    let g := fun k ↦ maxwellian (n k) (u k) (T k / m k); (∀ k, IsAdmissibleVelocityDensity d (g k)
      ∧ numberDensity (g k) = n k) ∧ (∀ k, bulkVelocity (m k) (g k) = u k ∧ temperature d (m k)
      (g k) = T k) ∧ (∀ a b, 0 < mixtureTheta (m a) (mixtureTemperature d β γ (fun k ↦ bulkVelocity
      (m k) (g k)) (fun k ↦ temperature d (m k) (g k)) a b)) := by
  intro g; have hTp (k) : 0 < T k := by
    linarith [(abs_le.mp (hT k)).1, (inv_eq_one_div (2 * B)).trans_le
      (one_div_le_one_div_of_le (by norm_num) (by linarith : (2 : ℝ) ≤ 2 * B))]
  have hmom (k) := moments_maxwellian (hn k) (hm k).ne' (div_pos (hTp k) (hm k)) hd.ne' (u k)
  have hu_eq : (fun k ↦ bulkVelocity (m k) (g k)) = u := funext fun k ↦ (hmom k).2.1
  have hT_eq : (fun k ↦ temperature d (m k) (g k)) = T := funext fun k ↦ by
    rw [(hmom k).2.2.1, mul_div_cancel₀ _ (hm k).ne']
  refine ⟨fun k ↦ ⟨isAdmissibleVelocityDensity_maxwellian (hn k) (div_pos (hTp k) (hm k)) (u k),
    (hmom k).1⟩, fun k ↦ ⟨congrFun hu_eq k, congrFun hT_eq k⟩, fun a b ↦ ?_⟩
  rw [hu_eq, hT_eq, mixtureTheta_def, mixtureTemperature_def]; refine div_pos ?_ (hm a)
  have hd1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hd) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right (hB a b) (by positivity : 0 ≤ (2 * B)⁻¹)
  rw [show B * (2 * B)⁻¹ = 1 / 2 by field_simp [show B ≠ 0 by linarith]] at h4
  have ha1 := mul_le_mul_of_nonneg_left (hT a) (abs_nonneg (β a b))
  have hb1 := mul_le_mul_of_nonneg_left (hT b) (abs_nonneg (1 - β a b))
  have hc1 : (1 / (d : ℝ)) * |γ a b| * ‖u a - u b‖ ^ 2 ≤ |γ a b| * (2 * B)⁻¹ := by
    simpa only [one_mul] using mul_le_mul (mul_le_mul_of_nonneg_right hd1 (abs_nonneg (γ a b)))
      (hu a b) (sq_nonneg _) (by positivity)
  have hterm : |β a b * (T a - 1) + (1 - β a b) * (T b - 1) + (1 / (d : ℝ)) * γ a b *
      ‖u a - u b‖ ^ 2| ≤ 1 / 2 := ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _)
    le_rfl)).trans (by simp_rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / (d : ℝ)),
      abs_of_nonneg (sq_nonneg ‖u a - u b‖)]; linarith)
  linarith [(abs_le.mp hterm).1]
/-- Off-diagonal equivalence between universal pairwise conservation across admissible profiles with
prescribed number densities and the `(j, i)` conservation parameter relations. -/
theorem isPairwiseConservative_iff_parameterRelations_ne {d N : ℕ} (hd : 0 < d) {m n : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) {lam α β γ : Fin N → Fin N → ℝ}
    (hlam : ∀ i j, lam i j ≠ 0) : (∀ f : Fin N → Vel d → ℝ,
      (∀ i, IsAdmissibleVelocityDensity d (f i) ∧ numberDensity (f i) = n i) →
      (∀ i j, 0 < mixtureTheta (m i) (mixtureTemperature d β γ (fun k ↦ bulkVelocity (m k) (f k))
        (fun k ↦ temperature d (m k) (f k)) i j)) → IsPairwiseConservative d N m lam α β γ f) ↔
      ∀ i j : Fin N, i ≠ j → α j i = 1 - ((m i * n i * lam i j) / (m j * n j * lam j i)) *
        (1 - α i j) ∧ β j i = 1 - ((n i * lam i j) / (n j * lam j i)) * (1 - β i j) ∧ γ j i =
        (1 / (n j * lam j i)) * (m i * n i * lam i j * (1 - α i j) - n i * lam i j * γ i j) := by
  refine ⟨fun hcons i j hij ↦ ?_, fun hrel f hf hθ ↦ ?_⟩
  · let w (a b : Fin N) := |β a b| + |1 - β a b| + |γ a b|; let B := 1 + ∑ a, ∑ b, w a b
    have hB1 : 1 ≤ B := le_add_of_nonneg_right <| Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg
      fun _ _ ↦ by positivity
    have hle_B (a b) : w a b ≤ B := (Finset.single_le_sum (f := w a) (fun _ _ ↦ by positivity)
      (Finset.mem_univ b)).trans ((Finset.single_le_sum (fun x _ ↦ Finset.sum_nonneg fun y _ ↦
      by dsimp [w]; positivity) (Finset.mem_univ a)).trans (by dsimp [B]; linarith))
    let eps := (2 * B)⁻¹; have heps : 0 < eps := inv_pos.mpr (by linarith)
    have hprobe (u : Fin N → Vel d) (T : Fin N → ℝ) (hT : ∀ k, |T k - 1| ≤ eps) (hu : ∀ a b,
        ‖u a - u b‖ ^ 2 ≤ eps) := by
      obtain ⟨had, hmom, hθ⟩ := testMaxwellian_props hd hm hn hle_B hB1 u T hT hu
      simpa [(had _).2, (hmom _).1, (hmom _).2] using (isPairwiseConservative_iff_moment_relations
        hd.ne' (fun k ↦ (hm k).ne') (fun k ↦ (had k).1) hθ).mp (hcons _ had hθ) i j
    have he1 := (hprobe 0 (fun k ↦ if k = j then 1 + eps else 1) (fun k ↦ by
      split_ifs <;> simp [abs_of_pos heps, heps.le]) (fun _ _ ↦ by simpa using heps.le)).2
    simp only [ite_true, hij, ite_false, Pi.zero_apply, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero, add_sub_cancel_left] at he1
    have hβ_eq : n i * lam i j * (1 - β i j) = n j * lam j i * (1 - β j i) := sub_eq_zero.mp
      ((mul_eq_zero.mp ((mul_eq_zero.mp he1).resolve_right heps.ne')).resolve_left
        (Nat.cast_ne_zero.mpr hd.ne'))
    let e0 : Vel d := EuclideanSpace.single ⟨0, hd⟩ 1; have he0 : ‖e0‖ = 1 := by simp [e0]
    let eta := min 1 eps; have heta : 0 < eta := lt_min zero_lt_one heps
    let u2 : Fin N → Vel d := fun k ↦ if k = j then eta • e0 else 0
    have hu2 : u2 j - u2 i = eta • e0 := by simp [u2, hij]
    have hc2 := hprobe u2 (fun _ ↦ 1) (fun _ ↦ by simpa using heps.le) fun a b ↦ (pow_le_pow_left₀
      (norm_nonneg _) (show ‖u2 a - u2 b‖ ≤ eta by dsimp [u2]; split_ifs <;> simp [norm_smul,
        Real.norm_of_nonneg heta.le, he0, heta.le]) 2).trans
      (by nlinarith [min_le_left (1 : ℝ) eps, min_le_right (1 : ℝ) eps])
    have hδ_eq : deltaParam m n lam α i j = deltaParam m n lam α j i := sub_eq_zero.mp
      (hc2.1.resolve_right fun h ↦ by have := congrArg norm h; rw [hu2, norm_smul,
        Real.norm_of_nonneg heta.le, he0, norm_zero] at this; linarith)
    have hγ_eq : n i * lam i j * γ i j + n j * lam j i * γ j i = deltaParam m n lam α i j := by
      have he2 := hc2.2; rw [sub_self, mul_zero, zero_add, norm_sub_rev, hu2, norm_smul,
        Real.norm_of_nonneg heta.le, he0, mul_one] at he2
      exact sub_eq_zero.mp ((mul_eq_zero.mp he2).resolve_right (pow_ne_zero 2 heta.ne'))
    simp only [deltaParam_def] at hδ_eq hγ_eq
    refine ⟨?_, ?_, ?_⟩ <;> field_simp [(hm j).ne', (hn j).ne', hlam j i] <;> linarith
  · rw [isPairwiseConservative_iff_moment_relations hd.ne' (fun k ↦ (hm k).ne') (fun k ↦ (hf k).1)
      hθ]; intro i j; by_cases hij : i = j; · subst hij; simp
    rcases hrel i j hij with ⟨hα, hβ, hγ⟩; simp_rw [(hf _).2]
    have hδ : deltaParam m n lam α i j = deltaParam m n lam α j i := by
      simp only [deltaParam_def]; field_simp [(hm j).ne', (hn j).ne', hlam j i] at hα; linarith
    refine ⟨by rw [hδ, sub_self, zero_smul], ?_⟩; rw [show n i * lam i j * (1 - β i j) - n j *
      lam j i * (1 - β j i) = 0 by field_simp [(hn j).ne', hlam j i] at hβ; linarith,
      show n i * lam i j * γ i j + n j * lam j i * γ j i - deltaParam m n lam α i j = 0 by
        rw [deltaParam_def]; field_simp [(hn j).ne', hlam j i] at hγ; linarith]; ring
/-- Full equivalence between universal pairwise conservation and `IsConservationParameterRelations`
under diagonal compatibility `2 * γ i i = m i * (1 - α i i)`. -/
theorem isPairwiseConservative_iff_isConservationParameterRelations {d N : ℕ} (hd : 0 < d)
    {m n : Fin N → ℝ} (hm : ∀ i, 0 < m i) (hn : ∀ i, 0 < n i) {lam α β γ : Fin N → Fin N → ℝ}
    (hlam : ∀ i j, lam i j ≠ 0) (hdiag : ∀ i, 2 * γ i i = m i * (1 - α i i)) : (∀ f : Fin N →
      Vel d → ℝ, (∀ i, IsAdmissibleVelocityDensity d (f i) ∧ numberDensity (f i) = n i) → (∀ i j,
        0 < mixtureTheta (m i) (mixtureTemperature d β γ (fun k ↦ bulkVelocity (m k) (f k))
          (fun k ↦ temperature d (m k) (f k)) i j)) → IsPairwiseConservative d N m lam α β γ f) ↔
      IsConservationParameterRelations m n lam α β γ := by
  rw [isPairwiseConservative_iff_parameterRelations_ne hd hm hn hlam,
    isConservationParameterRelations_iff]; refine ⟨fun h i j ↦ ?_, fun h i j _ ↦ h i j⟩
  by_cases hij : i = j
  · subst hij; have := hdiag i; exact ⟨by field_simp [(hm i).ne', (hn i).ne', hlam i i]; ring,
      by field_simp [(hn i).ne', hlam i i]; ring, by field_simp [(hn i).ne', hlam i i]; linarith⟩
  · exact h i j hij
/-- Symmetric mixture velocity weight `α^sym_{i,j}`. -/
def symmetricMixtureAlpha (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  (m i * n i * lam i j) / (m i * n i * lam i j + m j * n j * lam j i)
theorem symmetricMixtureAlpha_def (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (i j : Fin N) :
    symmetricMixtureAlpha m n lam i j = (m i * n i * lam i j) /
      (m i * n i * lam i j + m j * n j * lam j i) := rfl
/-- Symmetric mixture temperature weight `β^sym_{i,j}`. -/
def symmetricMixtureBeta (n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  (n i * lam i j) / (n i * lam i j + n j * lam j i)
theorem symmetricMixtureBeta_def (n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (i j : Fin N) :
    symmetricMixtureBeta n lam i j = (n i * lam i j) / (n i * lam i j + n j * lam j i) := rfl
/-- Symmetric mixture momentum-transfer coupling `δ^sym_{i,j}`. -/
def symmetricMixtureDelta (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  (m i * n i * (m j * n j) * lam i j * lam j i) / (m i * n i * lam i j + m j * n j * lam j i)
theorem symmetricMixtureDelta_def (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (i j : Fin N) :
    symmetricMixtureDelta m n lam i j = (m i * n i * (m j * n j) * lam i j * lam j i) /
      (m i * n i * lam i j + m j * n j * lam j i) := rfl
/-- Symmetric mixture friction-heating weight `γ^sym_{i,j}`. -/
def symmetricMixtureGamma (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (i j : Fin N) : ℝ :=
  symmetricMixtureDelta m n lam i j / (n i * lam i j + n j * lam j i)
theorem symmetricMixtureGamma_def (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ) (i j : Fin N) :
    symmetricMixtureGamma m n lam i j = symmetricMixtureDelta m n lam i j / (n i * lam i j +
      n j * lam j i) := rfl
/-- Explicit symmetric mixture temperature formula. -/
def symmetricMixtureTemperature (d : ℕ) (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (u : Fin N → Vel d) (T : Fin N → ℝ) (i j : Fin N) : ℝ := (n i * lam i j * T i + n j * lam j i *
    T j) / (n i * lam i j + n j * lam j i) + (1 / (d : ℝ)) * (m i * n i * (m j * n j) * lam i j *
    lam j i) / ((m i * n i * lam i j + m j * n j * lam j i) * (n i * lam i j + n j * lam j i)) *
    ‖u i - u j‖ ^ 2
theorem symmetricMixtureTemperature_def (d : ℕ) (m n : Fin N → ℝ) (lam : Fin N → Fin N → ℝ)
    (u : Fin N → Vel d) (T : Fin N → ℝ) (i j : Fin N) : symmetricMixtureTemperature d m n lam u T
      i j = (n i * lam i j * T i + n j * lam j i * T j) / (n i * lam i j + n j * lam j i) +
        (1 / (d : ℝ)) * (m i * n i * (m j * n j) * lam i j * lam j i) / ((m i * n i * lam i j +
          m j * n j * lam j i) * (n i * lam i j + n j * lam j i)) * ‖u i - u j‖ ^ 2 := rfl
/-- Symmetry `u_{i,j} = u_{j,i}` of `mixtureBulkVelocity` under `symmetricMixtureAlpha`. -/
theorem mixtureBulkVelocity_symmetricMixtureAlpha_comm {m n : Fin N → ℝ} {lam : Fin N → Fin N → ℝ}
    (u : Fin N → Vel d) {i j : Fin N} (hρ : m i * n i * lam i j + m j * n j * lam j i ≠ 0) :
    mixtureBulkVelocity (symmetricMixtureAlpha m n lam) u i j =
      mixtureBulkVelocity (symmetricMixtureAlpha m n lam) u j i := by
  have h1 : 1 - symmetricMixtureAlpha m n lam i j = symmetricMixtureAlpha m n lam j i := by
    simp only [symmetricMixtureAlpha_def]
    field_simp [hρ, add_comm _ (m i * n i * lam i j) ▸ hρ]; ring
  rw [mixtureBulkVelocity_def, mixtureBulkVelocity_def, h1, show 1 - symmetricMixtureAlpha m n lam
    j i = symmetricMixtureAlpha m n lam i j by linarith, add_comm]
/-- Equality of symmetric `mixtureTemperature` and `symmetricMixtureTemperature`. -/
theorem mixtureTemperature_symmetricMixture_eq {m n : Fin N → ℝ} {lam : Fin N → Fin N → ℝ}
    (u : Fin N → Vel d) (T : Fin N → ℝ) {i j : Fin N} (hn : n i * lam i j + n j * lam j i ≠ 0) :
    mixtureTemperature d (symmetricMixtureBeta n lam) (symmetricMixtureGamma m n lam) u T i j =
      symmetricMixtureTemperature d m n lam u T i j := by
  simp only [mixtureTemperature_def, symmetricMixtureBeta_def, symmetricMixtureGamma_def,
    symmetricMixtureDelta_def, symmetricMixtureTemperature_def]; field_simp [hn]; ring
/-- Symmetry `T_{i,j} = T_{j,i}` of symmetric `mixtureTemperature`. -/
theorem mixtureTemperature_symmetricMixture_comm {m n : Fin N → ℝ} {lam : Fin N → Fin N → ℝ}
    (u : Fin N → Vel d) (T : Fin N → ℝ) {i j : Fin N} (hn : n i * lam i j + n j * lam j i ≠ 0) :
    mixtureTemperature d (symmetricMixtureBeta n lam) (symmetricMixtureGamma m n lam) u T i j =
      mixtureTemperature d (symmetricMixtureBeta n lam) (symmetricMixtureGamma m n lam) u T j i :=
  by rw [mixtureTemperature_symmetricMixture_eq u T hn, mixtureTemperature_symmetricMixture_eq u T
    (by rwa [add_comm]), symmetricMixtureTemperature_def, symmetricMixtureTemperature_def,
    norm_sub_rev (u i) (u j), add_comm (n i * lam i j * T i), add_comm (n i * lam i j),
    add_comm (m i * n i * lam i j)]; congr 1; ring
/-- The symmetric mixture parameters satisfy `IsModelSymmetric` when denominators are nonzero. -/
theorem isModelSymmetric_symmetricMixture {m n : Fin N → ℝ} {lam : Fin N → Fin N → ℝ}
    (hρ : ∀ i j, m i * n i * lam i j + m j * n j * lam j i ≠ 0) (hn : ∀ i j, n i * lam i j +
      n j * lam j i ≠ 0) : IsModelSymmetric m n lam (symmetricMixtureAlpha m n lam)
      (symmetricMixtureBeta n lam) (symmetricMixtureGamma m n lam) := by
  rw [isModelSymmetric_iff]; refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩ <;> simp only
    [deltaParam_def, symmetricMixtureAlpha_def, symmetricMixtureBeta_def, symmetricMixtureGamma_def,
    symmetricMixtureDelta_def] <;> field_simp [hρ i j, hρ j i, hn i j, hn j i] <;> ring
end PairwiseConservation
/-! ### 3. Moment ODE System and Global Conservation Laws -/
section MomentODEs
variable {d N : ℕ}
private lemma const_of_forall_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {I : Set ℝ} (hI : Convex ℝ I) {g : ℝ → E}
    (hg : ∀ t ∈ I, HasDerivWithinAt g 0 I t) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    g t = g t₀ := by
  have hle :=
    hI.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg (fun _ _ ↦ by simp) ht₀ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  exact hle
private lemma sum_sum_eq_zero_of_skew {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A : Fin N → Fin N → E) (hskew : ∀ i j, A j i = -A i j) : ∑ i, ∑ j, A i j = 0 :=
  (smul_eq_zero.mp (show (2 : ℝ) • ∑ i, ∑ j, A i j = 0 by
    rw [two_smul]; (conv_lhs => rhs; rw [Finset.sum_comm]); simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      simp [hskew i j])).resolve_left two_ne_zero
private lemma integrable_mul_pairwiseCollisionOp_smul_id {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) {θ : ℝ} (hθ : 0 < θ) (c lam : ℝ) (u : Vel d) :
    Integrable (fun v ↦ (c * pairwiseCollisionOp lam θ u f v) • v) := (show (fun v ↦ (c *
      pairwiseCollisionOp lam θ u f v) • v) = fun v ↦ (c * (lam * θ)) • (linearFokkerPlanckOp
      (maxwellian 1 u θ) f v • v) from funext fun v ↦ by rw [congrFun (pairwiseCollisionOp_eq_mul_fp
        hf hθ lam u) v, ← mul_assoc, mul_smul]) ▸ ((hf.integrable_linearFokkerPlanckOp_smul_id
    zero_lt_one hθ u).smul (c * (lam * θ)))
private lemma integrable_mul_norm_sq_pairwiseCollisionOp {f : Vel d → ℝ}
    (hf : IsAdmissibleVelocityDensity d f) {θ : ℝ} (hθ : 0 < θ) (c lam : ℝ) (u : Vel d) :
    Integrable (fun v ↦ c * ‖v‖ ^ 2 * pairwiseCollisionOp lam θ u f v) := by
  rw [pairwiseCollisionOp_eq_mul_fp hf hθ lam u]; simpa only [mul_left_comm, ← mul_assoc] using
    (hf.integrable_norm_sq_linearFokkerPlanckOp zero_lt_one hθ u).const_mul (c * (lam * θ))
private lemma thermalEnergy_eq {f : Vel d → ℝ} (hf : IsAdmissibleVelocityDensity d f) (hd : d ≠ 0)
    {m : ℝ} (hm : m ≠ 0) : ((d : ℝ) / 2) * (numberDensity f * temperature d m f) =
      kineticEnergyDensity m f - (1 / 2 : ℝ) * massDensity m f * ‖bulkVelocity m f‖ ^ 2 := by
  linarith [kineticEnergyDensity_eq hm hd hf.integrable hf.integrable_smul_id hf.integrable_norm_sq
    hf.numberDensity_pos.ne']
section Evolution
variable {I : Set ℝ} {f : Fin N → ℝ → Vel d → ℝ} {m : Fin N → ℝ}
  {lam α β γ : ℝ → Fin N → Fin N → ℝ}
  (hf_smooth : IsSmoothTimeEvolution d N I f) (hsol : IsMLBSolution I m lam α β γ f)
  (hθ : ∀ i j, ∀ s ∈ I, 0 < mixtureTheta (m i) (mixtureTemperature d (β s) (γ s)
    (fun k ↦ bulkVelocity (m k) (f k s)) (fun k ↦ temperature d (m k) (f k s)) i j))
include hf_smooth hsol hθ
/-- Conservation of species number density: `(d/dt) n_i(t) = 0` within `I`. -/
theorem hasDerivWithinAt_speciesDensity (i : Fin N) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ numberDensity (f i s)) 0 I t := by
  let ha := hf_smooth.admissible i t ht
  refine (hf_smooth.hasDerivWithinAt_numberDensity i t ht).congr_deriv ?_
  simp_rw [(isMLBSolution_iff I m lam α β γ f).mp hsol i t ht]
  rw [integral_finsetSum _ fun j _ ↦ by
    rw [pairwiseCollisionOp_eq_mul_fp ha (hθ i j t ht)]
    exact (ha.hasZeroBoundaryFlux_fpFlux zero_lt_one (hθ i j t ht) _).integrable_div.const_mul _]
  exact Finset.sum_eq_zero fun j _ ↦
    integral_pairwiseCollisionOp_eq_zero ha (hθ i j t ht) (lam t i j) _
/-- Species number density of an admissible M-LB solution is constant on convex `I`. -/
theorem numberDensity_eq (hI : Convex ℝ I) (i : Fin N) {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    numberDensity (f i t) = numberDensity (f i t₀) :=
  const_of_forall_hasDerivWithinAt_zero hI
    (fun _ hs ↦ hasDerivWithinAt_speciesDensity hf_smooth hsol hθ i hs) ht₀ ht
/-- Species momentum evolution in terms of mixture bulk velocities `u_{i,j}` within `I`. -/
theorem hasDerivWithinAt_speciesMomentum_mixture (hm : ∀ i, 0 < m i) (i : Fin N) {t : ℝ}
    (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ massDensity (m i) (f i s) • bulkVelocity (m i) (f i s)) (∑ j : Fin N,
      (massDensity (m i) (f i t) * lam t i j) • (mixtureBulkVelocity (α t) (fun k ↦ bulkVelocity
        (m k) (f k t)) i j - bulkVelocity (m i) (f i t))) I t := by
  refine (hf_smooth.hasDerivWithinAt_momentum i t ht (m i)).congr_deriv ?_
  simp_rw [(isMLBSolution_iff I m lam α β γ f).mp hsol i t ht, Finset.mul_sum, Finset.sum_smul]
  rw [integral_finsetSum _ fun j _ ↦ integrable_mul_pairwiseCollisionOp_smul_id
    (hf_smooth.admissible i t ht) (hθ i j t ht) (m i) (lam t i j) _]
  exact Finset.sum_congr rfl fun j _ ↦ integral_pairwiseCollisionOp_smul_id
    (hf_smooth.admissible i t ht) (hθ i j t ht) (hm i).ne' (lam t i j) _
/-- Species momentum ODE `(d/dt)(ρ_i u_i) = ∑ j, δ_{i,j} • (u_j - u_i)` within `I`. -/
theorem hasDerivWithinAt_speciesMomentum (hm : ∀ i, 0 < m i) (i : Fin N) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ massDensity (m i) (f i s) • bulkVelocity (m i) (f i s)) (∑ j : Fin N,
      deltaParam m (fun k ↦ numberDensity (f k t)) (lam t) (α t) i j • (bulkVelocity (m j)
        (f j t) - bulkVelocity (m i) (f i t))) I t :=
  (hasDerivWithinAt_speciesMomentum_mixture hf_smooth hsol hθ hm i ht).congr_deriv
    (Finset.sum_congr rfl fun j _ ↦ by
      rw [mixtureBulkVelocity_sub, smul_smul, massDensity_def, deltaParam_def])
/-- Species kinetic energy evolution in terms of `u_{i,j}` and `T_{i,j}` within `I`. -/
theorem hasDerivWithinAt_speciesKineticEnergy_mixture (hd_pos : 0 < d) (hm : ∀ i, 0 < m i)
    (i : Fin N) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ kineticEnergyDensity (m i) (f i s)) (∑ j : Fin N, (massDensity
      (m i) (f i t) * lam t i j * ⟪bulkVelocity (m i) (f i t), mixtureBulkVelocity (α t) (fun k ↦
        bulkVelocity (m k) (f k t)) i j - bulkVelocity (m i) (f i t)⟫ + (d : ℝ) * numberDensity
      (f i t) * lam t i j * (mixtureTemperature d (β t) (γ t) (fun k ↦ bulkVelocity (m k) (f k t))
      (fun k ↦ temperature d (m k) (f k t)) i j - temperature d (m i) (f i t)))) I t := by
  refine (hf_smooth.hasDerivWithinAt_kineticEnergyDensity i t ht (m i)).congr_deriv ?_
  simp_rw [(isMLBSolution_iff I m lam α β γ f).mp hsol i t ht, Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ ↦ integrable_mul_norm_sq_pairwiseCollisionOp
    (hf_smooth.admissible i t ht) (hθ i j t ht) (m i) (lam t i j) _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← integral_const_mul]
  convert integral_norm_sq_mul_pairwiseCollisionOp (hf_smooth.admissible i t ht) hd_pos.ne'
    (hθ i j t ht) (hm i).ne' (lam t i j) _ using 2
  · ext v; ring
  · rw [mixtureTheta_def, mul_div_cancel₀ _ (hm i).ne']
/-- Species kinetic energy ODE under pairwise symmetry `IsModelSymmetric` at `t ∈ I`. -/
theorem hasDerivWithinAt_speciesKineticEnergy (hd_pos : 0 < d) (hm : ∀ i, 0 < m i) (i : Fin N)
    {t : ℝ} (ht : t ∈ I)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    HasDerivWithinAt (fun s ↦ kineticEnergyDensity (m i) (f i s)) ((d : ℝ) * ∑ j : Fin N,
      numberDensity (f i t) * lam t i j * (1 - β t i j) * (temperature d (m j) (f j t) -
        temperature d (m i) (f i t)) + ∑ j : Fin N, ((deltaParam m (fun k ↦ numberDensity (f k t))
        (lam t) (α t) i j - numberDensity (f i t) * lam t i j * γ t i j) * ⟪bulkVelocity (m i)
        (f i t), bulkVelocity (m j) (f j t) - bulkVelocity (m i) (f i t)⟫ - (deltaParam m (fun k ↦
        numberDensity (f k t)) (lam t) (α t) j i - numberDensity (f j t) * lam t j i * γ t j i) *
        ⟪bulkVelocity (m j) (f j t), bulkVelocity (m i) (f i t) - bulkVelocity (m j) (f j t)⟫))
      I t := by
  refine (hasDerivWithinAt_speciesKineticEnergy_mixture hf_smooth hsol hθ hd_pos hm i
    ht).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  let n := fun k ↦ numberDensity (f k t); let u := fun k ↦ bulkVelocity (m k) (f k t)
  have hδ := hsym.delta_symm i j; have hγ := hsym.gamma_symm i j
  have hnorm : ‖u i - u j‖ ^ 2 = -⟪u i, u j - u i⟫ - ⟪u j, u i - u j⟫ := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, ← neg_sub (u j) (u i), inner_neg_right]
  rw [mixtureBulkVelocity_sub, mixtureTemperature_sub, real_inner_smul_right, massDensity_def,
    ← mul_assoc, ← deltaParam_def m n (lam t) (α t) i j, show deltaParam m n (lam t) (α t) j i -
      n j * lam t j i * γ t j i = n i * lam t i j * γ t i j by linarith, hnorm]
  field_simp [Nat.cast_ne_zero.mpr hd_pos.ne']; ring
/-- Species thermal energy evolution in terms of mixture temperatures `T_{i,j}` within `I`. -/
theorem hasDerivWithinAt_speciesTemperature_mixture (hd_pos : 0 < d) (hm : ∀ i, 0 < m i)
    (i : Fin N) {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ((d : ℝ) / 2) * (numberDensity (f i s) * temperature d (m i)
      (f i s))) ((d : ℝ) * ∑ j : Fin N, numberDensity (f i t) * lam t i j * (mixtureTemperature d
      (β t) (γ t) (fun k ↦ bulkVelocity (m k) (f k t)) (fun k ↦ temperature d (m k) (f k t)) i j -
      temperature d (m i) (f i t))) I t := by
  let u := fun k ↦ bulkVelocity (m k) (f k t)
  let ρ : ℝ → ℝ := fun s ↦ massDensity (m i) (f i s)
  let P : ℝ → Vel d := fun s ↦ ρ s • bulkVelocity (m i) (f i s)
  have hρ_pos : ∀ s ∈ I, 0 < ρ s := fun s hs ↦ by
    rw [show ρ s = m i * numberDensity (f i s) from massDensity_def _ _]
    exact mul_pos (hm i) (hf_smooth.admissible i s hs).numberDensity_pos
  let p' : Vel d := ∑ j : Fin N, (ρ t * lam t i j) • (mixtureBulkVelocity (α t) u i j - u i)
  have hρ_deriv : HasDerivWithinAt (fun s ↦ 2 * ρ s) 0 I t := by
    have h := (hasDerivWithinAt_speciesDensity hf_smooth hsol hθ i ht).const_mul (2 * m i)
    rw [mul_zero] at h
    refine h.congr_of_mem (fun s _ ↦ ?_) ht
    dsimp only [ρ]; rw [massDensity_def]; ring
  have hinv_deriv : HasDerivWithinAt (fun s ↦ (2 * ρ s)⁻¹) 0 I t := by
    have h := hρ_deriv.inv (mul_ne_zero two_ne_zero (hρ_pos t ht).ne')
    rwa [neg_zero, zero_div] at h
  have hdm : HasDerivWithinAt P p' I t :=
    hasDerivWithinAt_speciesMomentum_mixture hf_smooth hsol hθ hm i ht
  have hkin : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ρ s * ‖bulkVelocity (m i) (f i s)‖ ^ 2)
      (∑ j : Fin N, ρ t * lam t i j * ⟪u i, mixtureBulkVelocity (α t) u i j - u i⟫) I t := by
    refine ((hinv_deriv.fun_mul hdm.norm_sq).congr_of_mem (fun s hs ↦ ?_) ht).congr_deriv ?_
    · have hρs : ρ s ≠ 0 := (hρ_pos s hs).ne'
      dsimp only [P]
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp [hρs]
    · dsimp only [P]
      rw [zero_mul, zero_add, real_inner_smul_left, inner_sum]
      have hρt : ρ t ≠ 0 := (hρ_pos t ht).ne'
      calc (2 * ρ t)⁻¹ * (2 * (ρ t * ∑ j, ⟪u i, (ρ t * lam t i j) •
            (mixtureBulkVelocity (α t) u i j - u i)⟫))
          = ∑ j, (2 * ρ t)⁻¹ * (2 * (ρ t * ⟪u i, (ρ t * lam t i j) •
              (mixtureBulkVelocity (α t) u i j - u i)⟫)) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        _ = ∑ j, ρ t * lam t i j * ⟪u i, mixtureBulkVelocity (α t) u i j - u i⟫ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [real_inner_smul_right]; field_simp [hρt]
  refine (((hasDerivWithinAt_speciesKineticEnergy_mixture hf_smooth hsol hθ hd_pos hm i ht).fun_sub
    hkin).congr_of_mem (fun s hs ↦ thermalEnergy_eq (hf_smooth.admissible i s hs) hd_pos.ne'
      (hm i).ne') ht).congr_deriv ?_
  dsimp only [ρ, massDensity_def]; rw [Finset.sum_add_distrib, add_sub_cancel_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Species thermal energy ODE within `I`. -/
theorem hasDerivWithinAt_speciesTemperature (hd_pos : 0 < d) (hm : ∀ i, 0 < m i) (i : Fin N)
    {t : ℝ} (ht : t ∈ I) :
    HasDerivWithinAt (fun s ↦ ((d : ℝ) / 2) * (numberDensity (f i s) * temperature d (m i)
      (f i s))) ((d : ℝ) * ∑ j : Fin N, numberDensity (f i t) * lam t i j * (1 - β t i j) *
        (temperature d (m j) (f j t) - temperature d (m i) (f i t)) + ∑ j : Fin N, numberDensity
        (f i t) * lam t i j * γ t i j * ‖bulkVelocity (m i) (f i t) - bulkVelocity (m j)
        (f j t)‖ ^ 2) I t :=
  (hasDerivWithinAt_speciesTemperature_mixture hf_smooth hsol hθ hd_pos hm i ht).congr_deriv (by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl
      fun j _ ↦ by rw [mixtureTemperature_sub]; field_simp [Nat.cast_ne_zero.mpr hd_pos.ne'])
/-- Species temperature ODE within `I`. -/
theorem hasDerivWithinAt_temperature (hd_pos : 0 < d) (hm : ∀ i, 0 < m i) (i : Fin N)
    {t : ℝ} (ht : t ∈ I) :
    let rhs : ℝ := (d : ℝ) * ∑ j : Fin N, numberDensity (f i t) * lam t i j * (1 - β t i j) *
        (temperature d (m j) (f j t) - temperature d (m i) (f i t)) +
      ∑ j : Fin N, numberDensity (f i t) * lam t i j * γ t i j *
        ‖bulkVelocity (m i) (f i t) - bulkVelocity (m j) (f j t)‖ ^ 2
    HasDerivWithinAt (fun s ↦ temperature d (m i) (f i s))
      (rhs / (((d : ℝ) / 2) * numberDensity (f i t))) I t := by
  intro rhs
  have hdn (s : ℝ) (hs : s ∈ I) : ((d : ℝ) / 2) * numberDensity (f i s) ≠ 0 :=
    mul_ne_zero (div_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') two_ne_zero)
      (hf_smooth.admissible i s hs).numberDensity_pos.ne'
  have hinv : HasDerivWithinAt (fun s ↦ (((d : ℝ) / 2) * numberDensity (f i s))⁻¹) 0 I t := by
    have h := ((hasDerivWithinAt_speciesDensity hf_smooth hsol hθ i ht).const_mul
      ((d : ℝ) / 2)).inv (hdn t ht)
    rwa [mul_zero, neg_zero, zero_div] at h
  refine ((hinv.fun_mul (hasDerivWithinAt_speciesTemperature hf_smooth hsol hθ hd_pos hm i ht)
    ).congr_of_mem (fun s hs ↦ ?_) ht).congr_deriv ?_
  · have hns := (hf_smooth.admissible i s hs).numberDensity_pos.ne'
    have hds : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
    field_simp [hns, hds]
  · rw [zero_mul, zero_add, inv_mul_eq_div]
/-- Conservation of total momentum within `I` under `IsModelSymmetric` at `t ∈ I`. -/
theorem hasDerivWithinAt_totalMomentum (hm : ∀ i, 0 < m i) {t : ℝ} (ht : t ∈ I)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    HasDerivWithinAt (fun s ↦ ∑ i : Fin N, massDensity (m i) (f i s) • bulkVelocity (m i)
      (f i s)) 0 I t :=
  (HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_speciesMomentum hf_smooth hsol hθ hm i
    ht).congr_deriv (sum_sum_eq_zero_of_skew (fun i j ↦ deltaParam m (fun k ↦ numberDensity
      (f k t)) (lam t) (α t) i j • (bulkVelocity (m j) (f j t) - bulkVelocity (m i) (f i t)))
      fun i j ↦ by rw [hsym.delta_symm i j, ← neg_sub (bulkVelocity (m j) (f j t)) _, smul_neg])
/-- Total momentum of a symmetric admissible M-LB solution is constant on convex `I`. -/
theorem totalMomentum_eq (hI : Convex ℝ I) (hm : ∀ i, 0 < m i)
    (hsym : ∀ s ∈ I, IsModelSymmetric m (fun k ↦ numberDensity (f k s)) (lam s) (α s) (β s) (γ s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    (∑ i : Fin N, massDensity (m i) (f i t) • bulkVelocity (m i) (f i t)) =
      ∑ i : Fin N, massDensity (m i) (f i t₀) • bulkVelocity (m i) (f i t₀) :=
  const_of_forall_hasDerivWithinAt_zero hI
    (fun s hs ↦ hasDerivWithinAt_totalMomentum hf_smooth hsol hθ hm hs (hsym s hs)) ht₀ ht
/-- Conservation of total kinetic energy within `I` under `IsModelSymmetric` at `t ∈ I`. -/
theorem hasDerivWithinAt_totalKineticEnergy (hd_pos : 0 < d) (hm : ∀ i, 0 < m i) {t : ℝ}
    (ht : t ∈ I)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    HasDerivWithinAt (fun s ↦ ∑ i : Fin N, kineticEnergyDensity (m i) (f i s)) 0 I t := by
  refine (HasDerivWithinAt.fun_sum fun i _ ↦ hasDerivWithinAt_speciesKineticEnergy hf_smooth hsol
    hθ hd_pos hm i ht hsym).congr_deriv ?_
  let n := fun k ↦ numberDensity (f k t); let u := fun k ↦ bulkVelocity (m k) (f k t)
  let C : Fin N → Fin N → ℝ := fun i j ↦ (deltaParam m n (lam t) (α t) i j - n i * lam t i j *
    γ t i j) * ⟪u i, u j - u i⟫
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_sum_eq_zero_of_skew (fun i j ↦ n i * lam t i j
    * (1 - β t i j) * (temperature d (m j) (f j t) - temperature d (m i) (f i t))) fun i j ↦ by
      rw [hsym.beta_symm i j]; ring, mul_zero, zero_add]
  simp_rw [Finset.sum_sub_distrib]; rw [Finset.sum_comm (f := fun i j ↦ C j i), sub_self]
/-- Total kinetic energy of a symmetric admissible M-LB solution is constant on convex `I`. -/
theorem totalKineticEnergy_eq (hI : Convex ℝ I) (hd_pos : 0 < d) (hm : ∀ i, 0 < m i)
    (hsym : ∀ s ∈ I, IsModelSymmetric m (fun k ↦ numberDensity (f k s)) (lam s) (α s) (β s) (γ s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    (∑ i : Fin N, kineticEnergyDensity (m i) (f i t)) =
      ∑ i : Fin N, kineticEnergyDensity (m i) (f i t₀) :=
  const_of_forall_hasDerivWithinAt_zero hI
    (fun s hs ↦ hasDerivWithinAt_totalKineticEnergy hf_smooth hsol hθ hd_pos hm hs (hsym s hs))
    ht₀ ht
/-- Time-invariance of the equilibrium velocity `u^∞` on convex `I`. -/
theorem equilibriumVelocity_eq (hI : Convex ℝ I) (hm : ∀ i, 0 < m i)
    (hsym : ∀ s ∈ I, IsModelSymmetric m (fun k ↦ numberDensity (f k s)) (lam s) (α s) (β s) (γ s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    equilibriumVelocity m (fun i ↦ f i t) = equilibriumVelocity m (fun i ↦ f i t₀) := by
  rw [equilibriumVelocity_def, equilibriumVelocity_def,
    totalMomentum_eq hf_smooth hsol hθ hI hm hsym ht₀ ht]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [massDensity_def, massDensity_def, numberDensity_eq hf_smooth hsol hθ hI i ht₀ ht]
/-- Zero time derivative of the equilibrium velocity `u^∞` within `I`. -/
theorem hasDerivWithinAt_equilibriumVelocity (hm : ∀ i, 0 < m i) {t : ℝ} (ht : t ∈ I)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    HasDerivWithinAt (fun s ↦ equilibriumVelocity m (fun i ↦ f i s)) 0 I t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [equilibriumVelocity_def] using hasDerivWithinAt_const t I (0 : Vel d)
  · have hρ_pos : 0 < ∑ i : Fin N, massDensity (m i) (f i t) := Finset.sum_pos
      (fun i _ ↦ massDensity_def (m i) (f i t) ▸
        mul_pos (hm i) (hf_smooth.admissible i t ht).numberDensity_pos) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hρ_i (i : Fin N) : HasDerivWithinAt (fun s ↦ massDensity (m i) (f i s)) 0 I t := by
      have h := (hasDerivWithinAt_speciesDensity hf_smooth hsol hθ i ht).const_mul (m i)
      rw [mul_zero] at h
      exact h.congr_of_mem (fun s _ ↦ (massDensity_def _ _).symm) ht
    have hρ_d : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, massDensity (m i) (f i s)) 0 I t :=
      (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hρ_i i).congr_deriv (by simp)
    refine ((hρ_d.inv hρ_pos.ne').fun_smul
      (hasDerivWithinAt_totalMomentum hf_smooth hsol hθ hm ht hsym)).congr_of_mem
      (fun s _ ↦ (equilibriumVelocity_def _ _).symm) ht |>.congr_deriv ?_
    simp
/-- Time-invariance of the equilibrium temperature `T^∞` on convex `I`. -/
theorem equilibriumTemperature_eq (hI : Convex ℝ I) (hd_pos : 0 < d) (hm : ∀ i, 0 < m i)
    (hsym : ∀ s ∈ I, IsModelSymmetric m (fun k ↦ numberDensity (f k s)) (lam s) (α s) (β s) (γ s))
    {t₀ t : ℝ} (ht₀ : t₀ ∈ I) (ht : t ∈ I) :
    equilibriumTemperature d m (fun i ↦ f i t) = equilibriumTemperature d m (fun i ↦ f i t₀) := by
  have hexpr {s : ℝ} (hs : s ∈ I) : equilibriumTemperature d m (fun i ↦ f i s) =
      (2 * ∑ i, kineticEnergyDensity (m i) (f i s) - (∑ i, massDensity (m i) (f i s)) *
        ‖equilibriumVelocity m (fun i ↦ f i s)‖ ^ 2) /
        ((d : ℝ) * ∑ i, numberDensity (f i s)) := by
    have h2E : (∑ i, massDensity (m i) (f i s) * ‖bulkVelocity (m i) (f i s)‖ ^ 2) + (d : ℝ) *
        ∑ i, numberDensity (f i s) * temperature d (m i) (f i s) =
        2 * ∑ i, kineticEnergyDensity (m i) (f i s) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        linarith [thermalEnergy_eq (hf_smooth.admissible i s hs) hd_pos.ne' (hm i).ne']
    rw [equilibriumTemperature_def]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    by_cases hn0 : (∑ i, numberDensity (f i s)) = 0
    · simp [hn0]
    · field_simp [Nat.cast_ne_zero.mpr hd_pos.ne', hn0]; linarith [h2E]
  rw [hexpr ht, hexpr ht₀, totalKineticEnergy_eq hf_smooth hsol hθ hI hd_pos hm hsym ht₀ ht,
    equilibriumVelocity_eq hf_smooth hsol hθ hI hm hsym ht₀ ht]
  simp_rw [massDensity_def, numberDensity_eq hf_smooth hsol hθ hI _ ht₀ ht]
/-- Zero time derivative of the equilibrium temperature `T^∞` within `I`. -/
theorem hasDerivWithinAt_equilibriumTemperature (hd_pos : 0 < d) (hm : ∀ i, 0 < m i) {t : ℝ}
    (ht : t ∈ I)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    HasDerivWithinAt (fun s ↦ equilibriumTemperature d m (fun i ↦ f i s)) 0 I t := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa [equilibriumTemperature_def] using hasDerivWithinAt_const t I (0 : ℝ)
  · have hn_sum : 0 < ∑ i : Fin N, numberDensity (f i t) := Finset.sum_pos
      (fun i _ ↦ (hf_smooth.admissible i t ht).numberDensity_pos) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
    have hden_ne : (d : ℝ) * ∑ i : Fin N, numberDensity (f i t) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hd_pos.ne') hn_sum.ne'
    have hn_d : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, numberDensity (f i s)) 0 I t :=
      (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦
        hasDerivWithinAt_speciesDensity hf_smooth hsol hθ i ht).congr_deriv (by simp)
    have hρ_i (i : Fin N) : HasDerivWithinAt (fun s ↦ massDensity (m i) (f i s)) 0 I t := by
      have h := (hasDerivWithinAt_speciesDensity hf_smooth hsol hθ i ht).const_mul (m i)
      rw [mul_zero] at h
      exact h.congr_of_mem (fun s _ ↦ (massDensity_def _ _).symm) ht
    have hρ_d : HasDerivWithinAt (fun s ↦ ∑ i : Fin N, massDensity (m i) (f i s)) 0 I t :=
      (HasDerivWithinAt.fun_sum (u := Finset.univ) fun i _ ↦ hρ_i i).congr_deriv (by simp)
    have hu_d : HasDerivWithinAt (fun s ↦ ‖equilibriumVelocity m (fun i ↦ f i s)‖ ^ 2) 0 I t :=
      (hasDerivWithinAt_equilibriumVelocity hf_smooth hsol hθ hm ht hsym).norm_sq.congr_deriv
        (by simp)
    have hE_d : HasDerivWithinAt (fun s ↦ 2 * ∑ i : Fin N, kineticEnergyDensity (m i) (f i s))
        0 I t :=
      ((hasDerivWithinAt_totalKineticEnergy hf_smooth hsol hθ hd_pos hm ht hsym).const_mul
        2).congr_deriv (by simp)
    have hnum : HasDerivWithinAt (fun s ↦ 2 * ∑ i, kineticEnergyDensity (m i) (f i s) -
        (∑ i, massDensity (m i) (f i s)) * ‖equilibriumVelocity m (fun i ↦ f i s)‖ ^ 2) 0 I t :=
      (hE_d.fun_sub (hρ_d.fun_mul hu_d)).congr_deriv (by simp)
    have hden : HasDerivWithinAt (fun s ↦ (d : ℝ) * ∑ i, numberDensity (f i s)) 0 I t :=
      (hn_d.const_mul (d : ℝ)).congr_deriv (by simp)
    refine ((hnum.fun_div hden hden_ne).congr_of_mem (fun s hs ↦ ?_) ht).congr_deriv (by simp)
    have h2E : (∑ i, massDensity (m i) (f i s) * ‖bulkVelocity (m i) (f i s)‖ ^ 2) + (d : ℝ) *
        ∑ i, numberDensity (f i s) * temperature d (m i) (f i s) =
        2 * ∑ i, kineticEnergyDensity (m i) (f i s) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        linarith [thermalEnergy_eq (hf_smooth.admissible i s hs) hd_pos.ne' (hm i).ne']
    have hns : (∑ i : Fin N, numberDensity (f i s)) ≠ 0 := (Finset.sum_pos
      (fun i _ ↦ (hf_smooth.admissible i s hs).numberDensity_pos)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩).ne'
    rw [equilibriumTemperature_def]; simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp [Nat.cast_ne_zero.mpr hd_pos.ne', hns]; linarith [h2E]
end Evolution
/-- Strict positivity `T^∞ > 0` for any nonempty family of admissible velocity densities. -/
theorem equilibriumTemperature_pos {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) {g : Fin N → Vel d → ℝ} (hg : ∀ i, IsAdmissibleVelocityDensity d (g i)) :
    0 < equilibriumTemperature d m g := by
  have hm0 : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hρ (i : Fin N) := massDensity_def (m i) (g i) ▸ mul_pos (hm i) (hg i).numberDensity_pos
  have hn_sum := Finset.sum_pos (fun i _ ↦ (hg i).numberDensity_pos) hm0
  let uinf := equilibriumVelocity m g
  have hmom0 : ∑ i, massDensity (m i) (g i) • (bulkVelocity (m i) (g i) - uinf) = 0 := by
    simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, show uinf =
      equilibriumVelocity m g from rfl, equilibriumVelocity_def, smul_smul, mul_inv_cancel₀
      (Finset.sum_pos (fun i _ ↦ hρ i) hm0).ne', one_smul, sub_self]
  have hquad_eq : ∑ i, massDensity (m i) (g i) * ‖bulkVelocity (m i) (g i) - uinf‖ ^ 2 = ∑ i,
      massDensity (m i) (g i) * (‖bulkVelocity (m i) (g i)‖ ^ 2 - ‖uinf‖ ^ 2) := by
    simp_rw [fun i ↦ show massDensity (m i) (g i) * ‖bulkVelocity (m i) (g i) - uinf‖ ^ 2 =
      massDensity (m i) (g i) * (‖bulkVelocity (m i) (g i)‖ ^ 2 - ‖uinf‖ ^ 2) - 2 * ⟪massDensity
        (m i) (g i) • (bulkVelocity (m i) (g i) - uinf), uinf⟫ by rw [norm_sub_sq_real,
        real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq]; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, hmom0, inner_zero_left, mul_zero,
      sub_zero]
  rw [equilibriumTemperature_def]; exact add_pos_of_pos_of_nonneg (div_pos (Finset.sum_pos
    (fun i _ ↦ mul_pos (hg i).numberDensity_pos ((hg i).temperature_pos hd (hm i))) hm0) hn_sum)
    (div_nonneg (hquad_eq ▸ Finset.sum_nonneg fun i _ ↦ mul_nonneg (hρ i).le (sq_nonneg _))
      (mul_nonneg (Nat.cast_nonneg d) hn_sum.le))
/-- Strict positivity `T^∞(t) > 0` along any smooth time evolution on `I` for `t ∈ I`. -/
theorem equilibriumTemperature_time_pos {d N : ℕ} (hd : 0 < d) (hN : 0 < N) {m : Fin N → ℝ}
    (hm : ∀ i, 0 < m i) {I : Set ℝ} {f : Fin N → ℝ → Vel d → ℝ}
    (hf_smooth : IsSmoothTimeEvolution d N I f) {t : ℝ} (ht : t ∈ I) :
    0 < equilibriumTemperature d m (fun i ↦ f i t) :=
  equilibriumTemperature_pos hd hN hm fun i ↦ hf_smooth.admissible i t ht
end MomentODEs
/-! ### 4. Pairwise Momentum and Temperature Relaxation Rates (Appendix B) -/
section RelaxationRatesAppendix
variable {d N : ℕ}
private lemma sum_pair_eq_single {E : Type*} [AddCommMonoid E] (i j : Fin N) (g : Fin N → E)
    (hi : g i = 0) (hoff : ∀ k, k ≠ i → k ≠ j → g k = 0) : ∑ k : Fin N, g k = g j :=
  Finset.sum_eq_single j (fun k _ hkj ↦ if hki : k = i then hki ▸ hi else hoff k hki hkj)
    (fun h ↦ False.elim (h (Finset.mem_univ j)))
private lemma sum_pair_mul4 (a : ℝ) (lam : Fin N → Fin N → ℝ) (r s : Fin N → ℝ) {i j : Fin N}
    (hs : s i = 0) (hlam : ∀ k, k ≠ i → k ≠ j → lam i k = 0) :
    ∑ k : Fin N, a * lam i k * r k * s k = a * lam i j * r j * s j :=
  sum_pair_eq_single i j _ (by simp [hs]) fun k x y ↦ by simp [hlam k x y]
section PairRates
variable {I : Set ℝ} {f : Fin N → ℝ → Vel d → ℝ} {m : Fin N → ℝ}
  {lam α β γ : ℝ → Fin N → Fin N → ℝ}
  (hf_smooth : IsSmoothTimeEvolution d N I f) (hsol : IsMLBSolution I m lam α β γ f)
  (hθ : ∀ a b, ∀ s ∈ I, 0 < mixtureTheta (m a) (mixtureTemperature d (β s) (γ s)
    (fun k ↦ bulkVelocity (m k) (f k s)) (fun k ↦ temperature d (m k) (f k s)) a b))
include hf_smooth hsol hθ
/-- Pairwise momentum difference time derivative under binary-pair restriction within `I`. -/
theorem hasDerivWithinAt_speciesMomentumDiff (hm : ∀ k, 0 < m k) {i j : Fin N} {t : ℝ}
    (ht_mem : t ∈ I) (hpair : ∀ k, k ≠ i → k ≠ j → lam t i k = 0 ∧ lam t j k = 0)
    (hδ : deltaParam m (fun k ↦ numberDensity (f k t)) (lam t) (α t) i j =
      deltaParam m (fun k ↦ numberDensity (f k t)) (lam t) (α t) j i) :
    HasDerivWithinAt (fun s ↦ massDensity (m i) (f i s) • bulkVelocity (m i) (f i s) -
      massDensity (m j) (f j s) • bulkVelocity (m j) (f j s))
      ((2 * m i * numberDensity (f i t) * lam t i j * (1 - α t i j)) •
        (bulkVelocity (m j) (f j t) - bulkVelocity (m i) (f i t))) I t := by
  refine ((hasDerivWithinAt_speciesMomentum hf_smooth hsol hθ hm i ht_mem).fun_sub
    (hasDerivWithinAt_speciesMomentum hf_smooth hsol hθ hm j ht_mem)).congr_deriv ?_
  rw [sum_pair_eq_single i j _ (by simp) fun k a b ↦ by simp [deltaParam_def, (hpair k a b).1],
    sum_pair_eq_single j i _ (by simp) fun k a b ↦ by simp [deltaParam_def, (hpair k b a).2],
    ← hδ, deltaParam_def, ← neg_sub (bulkVelocity (m j) (f j t)) _, smul_neg, sub_neg_eq_add,
    ← add_smul]
  congr 1; ring
/-- Derivative equality form of the pairwise momentum relaxation rate within `I`. -/
theorem derivWithin_speciesMomentumDiff (hm : ∀ k, 0 < m k) {i j : Fin N} {t : ℝ}
    (ht_mem : t ∈ I) (ht : UniqueDiffWithinAt ℝ I t)
    (hpair : ∀ k, k ≠ i → k ≠ j → lam t i k = 0 ∧ lam t j k = 0)
    (hδ : deltaParam m (fun k ↦ numberDensity (f k t)) (lam t) (α t) i j =
      deltaParam m (fun k ↦ numberDensity (f k t)) (lam t) (α t) j i) :
    derivWithin (fun s ↦ massDensity (m i) (f i s) • bulkVelocity (m i) (f i s) -
      massDensity (m j) (f j s) • bulkVelocity (m j) (f j s)) I t =
      (2 * m i * numberDensity (f i t) * lam t i j * (1 - α t i j)) •
        (bulkVelocity (m j) (f j t) - bulkVelocity (m i) (f i t)) :=
  (hasDerivWithinAt_speciesMomentumDiff hf_smooth hsol hθ hm ht_mem hpair hδ).derivWithin ht
/-- Pairwise thermal-energy difference time derivative under binary-pair restriction within `I`. -/
theorem hasDerivWithinAt_speciesTemperatureDiff (hd_pos : 0 < d) (hm : ∀ k, 0 < m k) {i j : Fin N}
    {t : ℝ} (ht_mem : t ∈ I) (hpair : ∀ k, k ≠ i → k ≠ j → lam t i k = 0 ∧ lam t j k = 0)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    HasDerivWithinAt (fun s ↦ ((d : ℝ) / 2) * (numberDensity (f i s) * temperature d (m i) (f i s)
      - numberDensity (f j s) * temperature d (m j) (f j s))) (2 * (d : ℝ) * numberDensity (f i t)
      * lam t i j * (1 - β t i j) * (temperature d (m j) (f j t) - temperature d (m i) (f i t)) +
      (2 * numberDensity (f i t) * lam t i j * γ t i j - deltaParam m (fun k ↦ numberDensity
        (f k t)) (lam t) (α t) i j) * ‖bulkVelocity (m i) (f i t) -
          bulkVelocity (m j) (f j t)‖ ^ 2) I t := by
  let n := fun k ↦ numberDensity (f k t); let u := fun k ↦ bulkVelocity (m k) (f k t)
  let T := fun k ↦ temperature d (m k) (f k t)
  refine (((hasDerivWithinAt_speciesTemperature hf_smooth hsol hθ hd_pos hm i ht_mem).fun_sub
    (hasDerivWithinAt_speciesTemperature hf_smooth hsol hθ hd_pos hm j ht_mem)).congr_of_mem
    (fun _ _ ↦ by ring) ht_mem).congr_deriv ?_
  have hβs := hsym.beta_symm i j; have hδs := hsym.delta_symm i j; have hγs := hsym.gamma_symm i j
  rw [sum_pair_mul4 (n i) (lam t) _ _ (sub_self (T i)) fun k a b ↦ (hpair k a b).1,
    sum_pair_mul4 (n j) (lam t) _ _ (sub_self (T j)) fun k a b ↦ (hpair k b a).2,
    sum_pair_mul4 (n i) (lam t) (γ t i) _ (by simp) fun k a b ↦ (hpair k a b).1,
    sum_pair_mul4 (n j) (lam t) (γ t j) _ (by simp) fun k a b ↦ (hpair k b a).2,
    norm_sub_rev (u j) (u i), show n j * lam t j i * (1 - β t j i) * (T i - T j) =
      -(n i * lam t i j * (1 - β t i j) * (T j - T i)) by rw [← hβs]; ring,
    show n j * lam t j i * γ t j i = deltaParam m n (lam t) (α t) i j -
      n i * lam t i j * γ t i j by dsimp [n] at hδs hγs ⊢; linarith]
  ring
/-- Derivative equality form of the pairwise thermal-energy relaxation rate within `I`. -/
theorem derivWithin_speciesTemperatureDiff (hd_pos : 0 < d) (hm : ∀ k, 0 < m k) {i j : Fin N}
    {t : ℝ} (ht_mem : t ∈ I) (ht : UniqueDiffWithinAt ℝ I t)
    (hpair : ∀ k, k ≠ i → k ≠ j → lam t i k = 0 ∧ lam t j k = 0)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    derivWithin (fun s ↦ ((d : ℝ) / 2) * (numberDensity (f i s) * temperature d (m i) (f i s) -
      numberDensity (f j s) * temperature d (m j) (f j s))) I t = 2 * (d : ℝ) * numberDensity
      (f i t) * lam t i j * (1 - β t i j) * (temperature d (m j) (f j t) - temperature d (m i)
      (f i t)) + (2 * numberDensity (f i t) * lam t i j * γ t i j - deltaParam m (fun k ↦
      numberDensity (f k t)) (lam t) (α t) i j) * ‖bulkVelocity (m i) (f i t) -
        bulkVelocity (m j) (f j t)‖ ^ 2 :=
  (hasDerivWithinAt_speciesTemperatureDiff hf_smooth hsol hθ hd_pos hm ht_mem hpair
    hsym).derivWithin ht
end PairRates
/-- Two-species specialization (`N = 2`) of the pairwise momentum relaxation rate within `I`. -/
theorem derivWithin_speciesMomentumDiff_twoSpecies {I : Set ℝ} {f : Fin 2 → ℝ → Vel d → ℝ}
    {m : Fin 2 → ℝ} {lam α β γ : ℝ → Fin 2 → Fin 2 → ℝ} (hm : ∀ k, 0 < m k)
    (hf_smooth : IsSmoothTimeEvolution d 2 I f) (hsol : IsMLBSolution I m lam α β γ f)
    (hθ : ∀ a b, ∀ s ∈ I, 0 < mixtureTheta (m a) (mixtureTemperature d (β s) (γ s)
      (fun k ↦ bulkVelocity (m k) (f k s)) (fun k ↦ temperature d (m k) (f k s)) a b))
    {i j : Fin 2} (hij : i ≠ j) {t : ℝ} (ht_mem : t ∈ I) (ht : UniqueDiffWithinAt ℝ I t)
    (hδ : deltaParam m (fun k ↦ numberDensity (f k t)) (lam t) (α t) i j =
      deltaParam m (fun k ↦ numberDensity (f k t)) (lam t) (α t) j i) :
    derivWithin (fun s ↦ massDensity (m i) (f i s) • bulkVelocity (m i) (f i s) -
      massDensity (m j) (f j s) • bulkVelocity (m j) (f j s)) I t =
      (2 * m i * numberDensity (f i t) * lam t i j * (1 - α t i j)) •
        (bulkVelocity (m j) (f j t) - bulkVelocity (m i) (f i t)) :=
  derivWithin_speciesMomentumDiff hf_smooth hsol hθ hm ht_mem ht (fun k _ _ ↦ by omega) hδ
/-- Two-species specialization (`N = 2`) of the pairwise thermal-energy relaxation rate within `I`.
-/
theorem derivWithin_speciesTemperatureDiff_twoSpecies {I : Set ℝ} {f : Fin 2 → ℝ → Vel d → ℝ}
    {m : Fin 2 → ℝ} {lam α β γ : ℝ → Fin 2 → Fin 2 → ℝ} (hd_pos : 0 < d) (hm : ∀ k, 0 < m k)
    (hf_smooth : IsSmoothTimeEvolution d 2 I f) (hsol : IsMLBSolution I m lam α β γ f)
    (hθ : ∀ a b, ∀ s ∈ I, 0 < mixtureTheta (m a) (mixtureTemperature d (β s) (γ s)
      (fun k ↦ bulkVelocity (m k) (f k s)) (fun k ↦ temperature d (m k) (f k s)) a b))
    {i j : Fin 2} (hij : i ≠ j) {t : ℝ} (ht_mem : t ∈ I) (ht : UniqueDiffWithinAt ℝ I t)
    (hsym : IsModelSymmetric m (fun k ↦ numberDensity (f k t)) (lam t) (α t) (β t) (γ t)) :
    derivWithin (fun s ↦ ((d : ℝ) / 2) * (numberDensity (f i s) * temperature d (m i) (f i s) -
      numberDensity (f j s) * temperature d (m j) (f j s))) I t = 2 * (d : ℝ) * numberDensity
      (f i t) * lam t i j * (1 - β t i j) * (temperature d (m j) (f j t) - temperature d (m i)
      (f i t)) + (2 * numberDensity (f i t) * lam t i j * γ t i j - deltaParam m (fun k ↦
      numberDensity (f k t)) (lam t) (α t) i j) * ‖bulkVelocity (m i) (f i t) -
        bulkVelocity (m j) (f j t)‖ ^ 2 :=
  derivWithin_speciesTemperatureDiff hf_smooth hsol hθ hd_pos hm ht_mem ht
    (fun k _ _ ↦ by omega) hsym
end RelaxationRatesAppendix
end Papers.arxiv_2404_11775
