module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingwei Hu, Samuel Q. Van Fleet, Andy T. S.
   Wan, "Fully Discrete Energy-Dissipative and Conservative Discrete Gradient Particle Methods
   for a Class of Continuity Equations", arXiv:2407.00533, https://arxiv.org/abs/2407.00533,
   DOI: https://doi.org/10.1137/24m1674054. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00533.DiscreteSchemes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Compiled-Source Discrepancy Counterexamples

Formalizes two concrete counterexamples under standard Lean axioms showing why the compiled source
text required two repaired formulations:

1. **Global integrability discrepancy (`not_integrableOn_const_half_prod`,
   `not_integrableOn_aggDiff_Gy`)**: the global `(0, ∞) × ℝ^d × ℝ` integrability hypothesis
   fails for `G(t, x, y) = V(x) + y / 2` because `G_y = 1 / 2` is a non-zero constant on an
   infinite-measure domain. The repaired statements `compatibility_generalRegEnergy`,
   `compatibility_aggDiffRegEnergy_log`, `compatibility_aggDiffRegEnergy_power`, and
   `compatibility_landauRegEnergy` in `ParticleCompatibility` instead use spatial dominated
   integrability.
2. **Discrete Landau `E_A^ε` discrepancy (`discreteLandau_not_dissipates_aggDiffEnergy`)**:
   an explicit `N = 3`, `d = 2` Maxwell (`γ = 0`) step satisfying the exact discrete Landau scheme
   with a consistent discrete gradient of `E_L^ε`, conserving mass, momentum, and kinetic energy,
   and strictly dissipating `E_L^ε`, simultaneously yields `E_A^ε(X₀) < E_A^ε(X₁)` for a smooth
   external potential `V(x) = -M * (x 0) ^ 3` (`W = 0`).

## Main declarations

* `not_integrableOn_const_half_prod`, `not_integrableOn_aggDiff_Gy`
* `discreteLandau_not_dissipates_aggDiffEnergy`

## Source correspondence

Counterexamples to the literal compiled statements in `main.tex`
(`arXiv:2407.00533`) at Section 2 `\label{lem:compCond}` (line 324) and Section 3.3
`\eqref{eq: discLandau}` (line 515).

## Formalization Notes

See `README.md#formalization-notes` for full mathematical details and repaired theorems.
-/

@[expose] public section

namespace Papers.arxiv_2407_00533

open MeasureTheory Filter Set Real InformationTheory NumericalAnalysis
open scoped InnerProductSpace

local notation "ℝ^(" d ")" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Global Integrability Discrepancy in the Compatibility Lemma -/

/-- The constant function `1 / 2` is not integrable on `(0, ∞) × ℝ¹ × ℝ` with respect to
Lebesgue measure, refuting the global product-integrability assumption for `G_y(t, x, y) = 1 / 2`.
-/
theorem not_integrableOn_const_half_prod :
    ¬ IntegrableOn (fun _ : ℝ × ℝ^(1) × ℝ ↦ (1 / 2 : ℝ)) (Ioi 0 ×ˢ univ ×ˢ univ) := by
  intro h
  rcases (integrableOn_const_iff (C := (1 / 2 : ℝ)) (by finiteness)).mp h with h0 | hlt
  · exact absurd (eNorm_eq_zero.mp h0) (by norm_num)
  · have hpos : volume (univ : Set (ℝ^(1) × ℝ)) ≠ 0 :=
      (isOpen_univ.measure_pos volume Set.univ_nonempty).ne'
    have hvol : volume (Ioi (0 : ℝ) ×ˢ (univ : Set (ℝ^(1) × ℝ))) = ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi, ENNReal.top_mul hpos]
    rw [Set.univ_prod_univ, hvol] at hlt
    exact lt_irrefl ⊤ hlt

/-- For any external potential `V : ℝ¹ → ℝ`, the partial derivative `y ↦ deriv (G x) y = 1 / 2` of
`G(t, x, y) = V(x) + y / 2` is not integrable on `(0, ∞) × ℝ¹ × ℝ`. -/
theorem not_integrableOn_aggDiff_Gy (V : ℝ^(1) → ℝ) :
    ¬ IntegrableOn (fun p : ℝ × ℝ^(1) × ℝ ↦ deriv (fun y ↦ V p.2.1 + y / 2) p.2.2)
      (Ioi 0 ×ˢ univ ×ˢ univ) := by
  have heq : (fun p : ℝ × ℝ^(1) × ℝ ↦ deriv (fun y ↦ V p.2.1 + y / 2) p.2.2) =
      fun _ ↦ (1 / 2 : ℝ) := funext fun p ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ V p.2.1 + y / 2) (1 / 2 : ℝ) p.2.2 := by
      simpa using ((hasDerivAt_id p.2.2).div_const 2).const_add (V p.2.1)
    exact hd.deriv
  rw [heq]
  exact not_integrableOn_const_half_prod

/-! ### 2. Explicit `N = 3, d = 2` Counterexample States, Invariants, and Landau Step -/

private def ceWeight : Fin 3 → ℝ := fun _ ↦ 1
private noncomputable def ceState₀ : ParticleState 3 2 :=
  packParticles ![!₂[-4, 0], !₂[-4, 0], !₂[8, 0]]
private noncomputable def ceState₁ : ParticleState 3 2 :=
  packParticles ![!₂[6, 2], !₂[-6, 2], !₂[0, -4]]
private noncomputable def ceAdjoint : ParticleState 3 2 :=
  packParticles ![!₂[-64 / 3, 32 / 9], !₂[32 / 9, 0], !₂[0, 0]]

private lemma ceState_ne : ceState₁ ≠ ceState₀ := fun h ↦ by
  have h00 := congrArg (fun X : ParticleState 3 2 ↦ X (0, 0)) h
  simp [ceState₁, ceState₀] at h00; norm_num at h00

private lemma ceInvariants :
    particleMass ceWeight ceState₁ = particleMass ceWeight ceState₀ ∧
      (∀ a : Fin 2, particleMomentumComp ceWeight a ceState₁ =
        particleMomentumComp ceWeight a ceState₀) ∧
      particleKineticEnergy ceWeight ceState₁ = particleKineticEnergy ceWeight ceState₀ := by
  refine ⟨rfl, fun a ↦ ?_, ?_⟩
  · change (∑ p : Fin 3, ceWeight p * ceState₁ (p, a)) =
      ∑ p : Fin 3, ceWeight p * ceState₀ (p, a)
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases a <;> simp [ceWeight, ceState₁, ceState₀] <;> norm_num
  · change (1 / 2 : ℝ) * ∑ p : Fin 3, ceWeight p * ‖stateBlock ceState₁ p‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ p : Fin 3, ceWeight p * ‖stateBlock ceState₀ p‖ ^ 2
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two,
      ceWeight, ceState₁, ceState₀, stateBlock_packParticles]
    norm_num

private lemma ceLandauStep_eq :
    landauOperator (1 / 16) 0 ceWeight ((1 / 2 : ℝ) • (ceState₀ + ceState₁)) ceAdjoint =
      ceState₁ - ceState₀ := by
  have hwne : ∀ p : Fin 3, ceWeight p ≠ 0 := fun _ ↦ one_ne_zero
  rw [← packParticles_stateBlock
      (landauOperator (1 / 16) 0 ceWeight ((1 / 2 : ℝ) • (ceState₀ + ceState₁)) ceAdjoint),
    ← packParticles_stateBlock (ceState₁ - ceState₀)]
  congr 1; funext p; ext a
  rw [stateBlock_landauOperator (1 / 16) 0 hwne, PiLp.neg_apply, Fin.sum_univ_three]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    landauKernelMatrix_apply, Real.rpow_zero, mul_one, stateBlock_apply,
    EuclideanSpace.real_norm_sq_eq]
  fin_cases p <;> fin_cases a <;>
    simp [ceWeight, ceState₀, ceState₁, ceAdjoint] <;> norm_num

private lemma ceAdjoint_inner_eq : ⟪ceAdjoint, ceState₁ - ceState₀⟫_ℝ = -640 / 3 := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  simp_rw [Fin.sum_univ_two]
  simp [ceAdjoint, ceState₁, ceState₀, RCLike.inner_apply]; norm_num

/-! ### 3. Strict Dissipation of `E_L^ε` between `ceState₀` and `ceState₁` -/

private lemma ceMollifier_apply (z : ℝ^(2)) :
    gaussianMollifier (1 / 20) z = (Real.pi / 10)⁻¹ * Real.exp (-10 * ‖z‖ ^ 2) := by
  rw [gaussianMollifier_apply (by positivity : (0 : ℝ) < 1 / 20),
    show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one]
  congr 1 <;> [congr 1; congr 1] <;> ring

private lemma ceMollifier_eq_wide (z : ℝ^(2)) :
    gaussianMollifier (1 / 20) z =
      4 * Real.exp (-(15 / 2 : ℝ) * ‖z‖ ^ 2) * gaussianMollifier (1 / 5) z := by
  rw [ceMollifier_apply, gaussianMollifier_apply (by positivity : (0 : ℝ) < 1 / 5),
    show (-((2 : ℕ) : ℝ) / 2) = -1 by norm_num, Real.rpow_neg_one,
    show 2 * Real.pi * (1 / 5 : ℝ) = 4 * (Real.pi / 10) by ring, mul_inv,
    show -‖z‖ ^ 2 / (2 * (1 / 5 : ℝ)) = -(5 / 2 : ℝ) * ‖z‖ ^ 2 by ring,
    show -10 * ‖z‖ ^ 2 = -(15 / 2 : ℝ) * ‖z‖ ^ 2 + -(5 / 2 : ℝ) * ‖z‖ ^ 2 by ring,
    Real.exp_add]
  ring

private lemma ceMollifier_le_four_wide (z : ℝ^(2)) :
    gaussianMollifier (1 / 20) z ≤ 4 * gaussianMollifier (1 / 5) z := by
  rw [ceMollifier_eq_wide]
  have hexp : Real.exp (-(15 / 2 : ℝ) * ‖z‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖z‖])
  nlinarith [(gaussianMollifier_pos (by positivity : (0 : ℝ) < 1 / 5) z).le]

private lemma integrable_ceMollifier_mul_log_self :
    Integrable (fun x : ℝ^(2) ↦
      gaussianMollifier (1 / 20) x * Real.log (gaussianMollifier (1 / 20) x)) volume := by
  have hrew : (fun x : ℝ^(2) ↦
      gaussianMollifier (1 / 20) x * Real.log (gaussianMollifier (1 / 20) x)) =
      fun x ↦ Real.log ((Real.pi / 10)⁻¹) * gaussianMollifier (1 / 20) x -
        10 * (‖x‖ ^ 2 * gaussianMollifier (1 / 20) x) := funext fun x ↦ by
    rw [ceMollifier_apply, Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne',
      Real.log_exp]; ring
  rw [hrew]
  exact ((integrable_isotropicGaussianPDF (1 / 20)).const_mul _).sub
    ((integrable_norm_sq_mul_isotropicGaussianPDF (1 / 20)).const_mul 10)

private lemma ceBlobDensity_le_three_const (Y : Fin 3 → ℝ^(2)) (x : ℝ^(2)) :
    blobDensity (1 / 20) ceWeight Y x ≤ 3 * (Real.pi / 10)⁻¹ := by
  rw [blobDensity_def]
  refine (Finset.sum_le_sum (g := fun _ ↦ (Real.pi / 10)⁻¹) fun r _ ↦ ?_).trans_eq ?_
  · rw [ceWeight, one_mul, ceMollifier_apply]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖x - Y r‖]))
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

private lemma integrable_ceMollifier_mul_log_blob (Y : Fin 3 → ℝ^(2)) (q : Fin 3) :
    Integrable (fun x : ℝ^(2) ↦
      gaussianMollifier (1 / 20) (x - Y q) *
        Real.log (blobDensity (1 / 20) ceWeight Y x)) volume := by
  have hε : (0 : ℝ) < 1 / 20 := by positivity
  have hw0 : ∀ r : Fin 3, 0 ≤ ceWeight r := fun _ ↦ zero_le_one
  have hpos : ∃ r₀ : Fin 3, 0 < ceWeight r₀ := ⟨0, zero_lt_one⟩
  have hcont : Continuous (fun x : ℝ^(2) ↦
      gaussianMollifier (1 / 20) (x - Y q) *
        Real.log (blobDensity (1 / 20) ceWeight Y x)) :=
    ((contDiff_gaussianMollifier (1 / 20) (k := 1)).continuous.comp
      (continuous_id.sub continuous_const)).mul
      ((contDiff_blobDensity (1 / 20) ceWeight Y (k := 1)).continuous.log fun x ↦
        (blobDensity_pos hε hw0 hpos Y x).ne')
  let c : ℝ := (Real.pi / 10)⁻¹
  let Mlog : ℝ := |Real.log (3 * c)| + |Real.log c|
  have hint : Integrable (fun x : ℝ^(2) ↦
      Mlog * gaussianMollifier (1 / 20) (x - Y q) +
        10 * (‖x - Y q‖ ^ 2 * gaussianMollifier (1 / 20) (x - Y q))) volume :=
    (((integrable_isotropicGaussianPDF (1 / 20)).comp_sub_right (Y q)).const_mul Mlog).add
      (((integrable_norm_sq_mul_isotropicGaussianPDF (1 / 20)).comp_sub_right (Y q)).const_mul 10)
  refine hint.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have hblob_lo : gaussianMollifier (1 / 20) (x - Y q) ≤ blobDensity (1 / 20) ceWeight Y x := by
    rw [blobDensity_def]
    simpa [ceWeight] using Finset.single_le_sum
      (f := fun r : Fin 3 ↦ ceWeight r * gaussianMollifier (1 / 20) (x - Y r))
      (fun r _ ↦ mul_nonneg (hw0 r) (isotropicGaussianPDF_nonneg _ _)) (Finset.mem_univ q)
  have hlog_lo : Real.log c - 10 * ‖x - Y q‖ ^ 2 ≤
      Real.log (blobDensity (1 / 20) ceWeight Y x) := by
    have h1 := Real.log_le_log (gaussianMollifier_pos hε (x - Y q)) hblob_lo
    rw [ceMollifier_apply, Real.log_mul (inv_ne_zero (by positivity)) (Real.exp_pos _).ne',
      Real.log_exp] at h1
    exact (le_of_eq (by dsimp [c]; ring)).trans h1
  have hlog_hi : Real.log (blobDensity (1 / 20) ceWeight Y x) ≤ Real.log (3 * c) :=
    Real.log_le_log (blobDensity_pos hε hw0 hpos Y x) (ceBlobDensity_le_three_const Y x)
  have habs : |Real.log (blobDensity (1 / 20) ceWeight Y x)| ≤ Mlog + 10 * ‖x - Y q‖ ^ 2 := by
    rw [abs_le]; constructor
    · linarith [neg_abs_le (Real.log c), abs_nonneg (Real.log (3 * c))]
    · linarith [le_abs_self (Real.log (3 * c)), abs_nonneg (Real.log c), sq_nonneg ‖x - Y q‖]
  rw [norm_mul, Real.norm_of_nonneg (gaussianMollifier_pos hε (x - Y q)).le, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left habs (gaussianMollifier_pos hε (x - Y q)).le).trans_eq
    (by ring)

private lemma ceLandauEnergy_sub_three_I0 (Y : Fin 3 → ℝ^(2)) :
    landauRegEnergy_particle (1 / 20) ceWeight Y -
      3 * ∫ x : ℝ^(2), gaussianMollifier (1 / 20) x * Real.log (gaussianMollifier (1 / 20) x) =
      ∑ p : Fin 3, ∫ x : ℝ^(2),
        (gaussianMollifier (1 / 20) (x - Y p) * Real.log (blobDensity (1 / 20) ceWeight Y x) -
          gaussianMollifier (1 / 20) (x - Y p) *
            Real.log (gaussianMollifier (1 / 20) (x - Y p))) := by
  let I₀ : ℝ := ∫ x : ℝ^(2),
    gaussianMollifier (1 / 20) x * Real.log (gaussianMollifier (1 / 20) x)
  have hE : landauRegEnergy_particle (1 / 20) ceWeight Y =
      ∑ p : Fin 3, ∫ x : ℝ^(2), gaussianMollifier (1 / 20) (x - Y p) *
        Real.log (blobDensity (1 / 20) ceWeight Y x) := by
    change (∫ x : ℝ^(2), blobDensity (1 / 20) ceWeight Y x *
      Real.log (blobDensity (1 / 20) ceWeight Y x)) = _
    have hsum : (fun x : ℝ^(2) ↦ blobDensity (1 / 20) ceWeight Y x *
        Real.log (blobDensity (1 / 20) ceWeight Y x)) =
        fun x ↦ ∑ p : Fin 3, gaussianMollifier (1 / 20) (x - Y p) *
          Real.log (blobDensity (1 / 20) ceWeight Y x) := funext fun x ↦ by
      rw [blobDensity_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [ceWeight]
    rw [hsum, integral_finsetSum Finset.univ fun p _ ↦ integrable_ceMollifier_mul_log_blob Y p]
  have hp (p : Fin 3) : ∫ x : ℝ^(2),
      gaussianMollifier (1 / 20) (x - Y p) *
        Real.log (gaussianMollifier (1 / 20) (x - Y p)) = I₀ :=
    integral_sub_right_eq_self (fun z : ℝ^(2) ↦
      gaussianMollifier (1 / 20) z * Real.log (gaussianMollifier (1 / 20) z)) (Y p)
  have hI : 3 * I₀ = ∑ p : Fin 3, ∫ x : ℝ^(2),
      gaussianMollifier (1 / 20) (x - Y p) *
        Real.log (gaussianMollifier (1 / 20) (x - Y p)) := by
    simp_rw [hp]; simp [Finset.sum_const, nsmul_eq_mul]
  rw [hE, hI, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ (integral_sub (integrable_ceMollifier_mul_log_blob Y p)
    (integrable_ceMollifier_mul_log_self.comp_sub_right (Y p))).symm

private lemma ceLandauEnergy_state0_ge :
    2 * Real.log 2 ≤ landauStateEnergy (1 / 20) ceWeight ceState₀ -
      3 * ∫ x : ℝ^(2), gaussianMollifier (1 / 20) x * Real.log (gaussianMollifier (1 / 20) x) := by
  let Y₀ := stateBlock ceState₀
  have hε : (0 : ℝ) < 1 / 20 := by positivity
  have hY01 : Y₀ 0 = Y₀ 1 := by ext a; fin_cases a <;> simp [Y₀, ceState₀]
  have hterm_pair (p : Fin 3) (hp : p = 0 ∨ p = 1) :
      Real.log 2 ≤ ∫ x : ℝ^(2),
        (gaussianMollifier (1 / 20) (x - Y₀ p) * Real.log (blobDensity (1 / 20) ceWeight Y₀ x) -
          gaussianMollifier (1 / 20) (x - Y₀ p) *
            Real.log (gaussianMollifier (1 / 20) (x - Y₀ p))) := by
    have hpt (x : ℝ^(2)) : Real.log 2 * gaussianMollifier (1 / 20) (x - Y₀ p) ≤
        gaussianMollifier (1 / 20) (x - Y₀ p) * Real.log (blobDensity (1 / 20) ceWeight Y₀ x) -
          gaussianMollifier (1 / 20) (x - Y₀ p) *
            Real.log (gaussianMollifier (1 / 20) (x - Y₀ p)) := by
      have h2le : 2 * gaussianMollifier (1 / 20) (x - Y₀ p) ≤
          blobDensity (1 / 20) ceWeight Y₀ x := by
        rw [blobDensity_def, Fin.sum_univ_three]
        have hp2 := (gaussianMollifier_pos hε (x - Y₀ 2)).le
        have heq01 : gaussianMollifier (1 / 20) (x - Y₀ 0) =
            gaussianMollifier (1 / 20) (x - Y₀ 1) := by rw [hY01]
        rcases hp with rfl | rfl <;> simp only [ceWeight, one_mul] <;> linarith
      have hlog : Real.log 2 + Real.log (gaussianMollifier (1 / 20) (x - Y₀ p)) ≤
          Real.log (blobDensity (1 / 20) ceWeight Y₀ x) := by
        have h := Real.log_le_log (mul_pos two_pos (gaussianMollifier_pos hε (x - Y₀ p))) h2le
        rwa [Real.log_mul two_ne_zero (gaussianMollifier_pos hε (x - Y₀ p)).ne'] at h
      nlinarith [(gaussianMollifier_pos hε (x - Y₀ p)).le]
    have hint1 : Integrable (fun x : ℝ^(2) ↦
        Real.log 2 * gaussianMollifier (1 / 20) (x - Y₀ p)) volume :=
      ((integrable_isotropicGaussianPDF (1 / 20)).comp_sub_right (Y₀ p)).const_mul _
    have hint2 := (integrable_ceMollifier_mul_log_blob Y₀ p).sub
      (integrable_ceMollifier_mul_log_self.comp_sub_right (Y₀ p))
    have hmono := integral_mono hint1 hint2 hpt
    rwa [integral_const_mul, integral_sub_right_eq_self (gaussianMollifier (1 / 20)) (Y₀ p),
      integral_gaussianMollifier hε, mul_one] at hmono
  have hterm2 : 0 ≤ ∫ x : ℝ^(2),
      (gaussianMollifier (1 / 20) (x - Y₀ 2) * Real.log (blobDensity (1 / 20) ceWeight Y₀ x) -
        gaussianMollifier (1 / 20) (x - Y₀ 2) *
          Real.log (gaussianMollifier (1 / 20) (x - Y₀ 2))) := by
    refine integral_nonneg fun x ↦ ?_
    have hle : gaussianMollifier (1 / 20) (x - Y₀ 2) ≤ blobDensity (1 / 20) ceWeight Y₀ x := by
      rw [blobDensity_def]
      simpa [ceWeight] using Finset.single_le_sum
        (f := fun r : Fin 3 ↦ ceWeight r * gaussianMollifier (1 / 20) (x - Y₀ r))
        (fun r _ ↦ mul_nonneg zero_le_one (isotropicGaussianPDF_nonneg _ _)) (Finset.mem_univ 2)
    have hlog := Real.log_le_log (gaussianMollifier_pos hε (x - Y₀ 2)) hle
    rw [← mul_sub]
    exact mul_nonneg (gaussianMollifier_pos hε (x - Y₀ 2)).le (sub_nonneg.mpr hlog)
  change _ ≤ landauRegEnergy_particle (1 / 20) ceWeight Y₀ - _
  rw [ceLandauEnergy_sub_three_I0 Y₀, Fin.sum_univ_three]
  linarith [hterm_pair 0 (Or.inl rfl), hterm_pair 1 (Or.inr rfl), hterm2]

private lemma ceState1_pair_norm_ge {p q : Fin 3} (hpq : p ≠ q) :
    (8 : ℝ) ≤ ‖stateBlock ceState₁ p - stateBlock ceState₁ q‖ := by
  have hsq : (64 : ℝ) ≤ ‖stateBlock ceState₁ p - stateBlock ceState₁ q‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases p <;> fin_cases q
    all_goals first | exact absurd rfl hpq | (simp [ceState₁]; norm_num)
  nlinarith [norm_nonneg (stateBlock ceState₁ p - stateBlock ceState₁ q)]

private lemma ceState1_pt_bound (p : Fin 3) (x : ℝ^(2)) :
    gaussianMollifier (1 / 20) (x - stateBlock ceState₁ p) *
        Real.log (blobDensity (1 / 20) ceWeight (stateBlock ceState₁) x) -
      gaussianMollifier (1 / 20) (x - stateBlock ceState₁ p) *
        Real.log (gaussianMollifier (1 / 20) (x - stateBlock ceState₁ p)) ≤
      44 * (2 ^ 15 : ℝ)⁻¹ * gaussianMollifier (1 / 5) (x - stateBlock ceState₁ p) := by
  let Y₁ := stateBlock ceState₁
  have hε : (0 : ℝ) < 1 / 20 := by positivity
  have hw0 : ∀ r : Fin 3, 0 ≤ ceWeight r := fun _ ↦ zero_le_one
  have hpos : ∃ r₀ : Fin 3, 0 < ceWeight r₀ := ⟨0, zero_lt_one⟩
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp15 : (2 : ℝ) ^ 15 ≤ Real.exp 15 := by
    rw [show (15 : ℝ) = (15 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) h2e 15
  have hexp_neg15 : Real.exp (-15) ≤ (2 ^ 15 : ℝ)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by positivity) hexp15
  have hp_pos := gaussianMollifier_pos hε (x - Y₁ p)
  have hpw_pos := gaussianMollifier_pos (by positivity : (0 : ℝ) < 1 / 5) (x - Y₁ p)
  by_cases hz : ‖x - Y₁ p‖ ≤ 3
  · have hq_bound : ∀ q ∈ Finset.univ.erase p,
        gaussianMollifier (1 / 20) (x - Y₁ q) ≤
          Real.exp (-160) * gaussianMollifier (1 / 20) (x - Y₁ p) := by
      intro q hq
      have h8 := ceState1_pair_norm_ge (Finset.ne_of_mem_erase hq).symm
      have htri : ‖Y₁ p - Y₁ q‖ ≤ ‖x - Y₁ p‖ + ‖x - Y₁ q‖ := by
        calc ‖Y₁ p - Y₁ q‖ = ‖(Y₁ p - x) - (Y₁ q - x)‖ := by congr 1; abel
          _ ≤ ‖Y₁ p - x‖ + ‖Y₁ q - x‖ := norm_sub_le _ _
          _ = ‖x - Y₁ p‖ + ‖x - Y₁ q‖ := by
            rw [norm_sub_rev (Y₁ p) x, norm_sub_rev (Y₁ q) x]
      have h5 : 5 ≤ ‖x - Y₁ q‖ := by linarith
      have h25 : 25 ≤ ‖x - Y₁ q‖ ^ 2 := by nlinarith
      have h9 : ‖x - Y₁ p‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg (x - Y₁ p)]
      have hexp : -10 * ‖x - Y₁ q‖ ^ 2 ≤ -160 + -10 * ‖x - Y₁ p‖ ^ 2 := by linarith
      rw [ceMollifier_apply, ceMollifier_apply,
        show Real.exp (-160) * ((Real.pi / 10)⁻¹ * Real.exp (-10 * ‖x - Y₁ p‖ ^ 2)) =
          (Real.pi / 10)⁻¹ * Real.exp (-160 + -10 * ‖x - Y₁ p‖ ^ 2) by rw [Real.exp_add]; ring]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity)
    have hblob : blobDensity (1 / 20) ceWeight Y₁ x ≤
        (1 + 2 * Real.exp (-160)) * gaussianMollifier (1 / 20) (x - Y₁ p) := by
      rw [blobDensity_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ p)]
      have hsum := Finset.sum_le_sum hq_bound
      have hcard : (Finset.univ.erase p).card = 2 := by simp [Finset.card_erase_of_mem]
      simp only [ceWeight, one_mul, Finset.sum_const, nsmul_eq_mul, hcard] at hsum ⊢
      linarith
    have hlog : Real.log (blobDensity (1 / 20) ceWeight Y₁ x) -
        Real.log (gaussianMollifier (1 / 20) (x - Y₁ p)) ≤ 2 * Real.exp (-160) := by
      have h1 := Real.log_le_log (blobDensity_pos hε hw0 hpos Y₁ x) hblob
      rw [Real.log_mul (by positivity) hp_pos.ne'] at h1
      linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2 * Real.exp (-160))]
    have hexp_le : Real.exp (-160) ≤ (2 ^ 15 : ℝ)⁻¹ :=
      (Real.exp_le_exp.mpr (by norm_num)).trans hexp_neg15
    have h1 := mul_le_mul_of_nonneg_left hlog hp_pos.le
    have h2 := mul_le_mul_of_nonneg_left (ceMollifier_le_four_wide (x - Y₁ p))
      (by positivity : 0 ≤ 2 * Real.exp (-160))
    nlinarith [hexp_le, hpw_pos]
  · have h3 : 3 < ‖x - Y₁ p‖ := lt_of_not_ge hz
    have h9 : 9 < ‖x - Y₁ p‖ ^ 2 := by nlinarith
    have hblob : blobDensity (1 / 20) ceWeight Y₁ x ≤
        3 * Real.exp (10 * ‖x - Y₁ p‖ ^ 2) * gaussianMollifier (1 / 20) (x - Y₁ p) := by
      refine (ceBlobDensity_le_three_const Y₁ x).trans_eq ?_
      rw [ceMollifier_apply, show 3 * Real.exp (10 * ‖x - Y₁ p‖ ^ 2) *
          ((Real.pi / 10)⁻¹ * Real.exp (-10 * ‖x - Y₁ p‖ ^ 2)) =
          3 * (Real.pi / 10)⁻¹ * Real.exp (10 * ‖x - Y₁ p‖ ^ 2 + -10 * ‖x - Y₁ p‖ ^ 2) by
        rw [Real.exp_add]; ring,
        show 10 * ‖x - Y₁ p‖ ^ 2 + -10 * ‖x - Y₁ p‖ ^ 2 = 0 by ring, Real.exp_zero, mul_one]
    have hlog : Real.log (blobDensity (1 / 20) ceWeight Y₁ x) -
        Real.log (gaussianMollifier (1 / 20) (x - Y₁ p)) ≤ 11 * ‖x - Y₁ p‖ ^ 2 := by
      have h1 := Real.log_le_log (blobDensity_pos hε hw0 hpos Y₁ x) hblob
      rw [Real.log_mul (by positivity) hp_pos.ne', Real.log_mul three_ne_zero (Real.exp_pos _).ne',
        Real.log_exp] at h1
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have htexp : ‖x - Y₁ p‖ ^ 2 * Real.exp (-(15 / 2 : ℝ) * ‖x - Y₁ p‖ ^ 2) ≤ (2 ^ 15 : ℝ)⁻¹ := by
      have hlin : ‖x - Y₁ p‖ ^ 2 * Real.exp (-‖x - Y₁ p‖ ^ 2) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (‖x - Y₁ p‖ ^ 2)]
      have htail : Real.exp (-(13 / 2 : ℝ) * ‖x - Y₁ p‖ ^ 2) ≤ (2 ^ 15 : ℝ)⁻¹ :=
        (Real.exp_le_exp.mpr (by linarith)).trans hexp_neg15
      rw [show -(15 / 2 : ℝ) * ‖x - Y₁ p‖ ^ 2 =
        -‖x - Y₁ p‖ ^ 2 + -(13 / 2 : ℝ) * ‖x - Y₁ p‖ ^ 2 by ring, Real.exp_add]
      nlinarith [Real.exp_pos (-(13 / 2 : ℝ) * ‖x - Y₁ p‖ ^ 2)]
    have hstep := mul_le_mul_of_nonneg_left hlog hp_pos.le
    rw [← mul_sub]
    calc gaussianMollifier (1 / 20) (x - Y₁ p) *
          (Real.log (blobDensity (1 / 20) ceWeight Y₁ x) -
            Real.log (gaussianMollifier (1 / 20) (x - Y₁ p)))
        ≤ gaussianMollifier (1 / 20) (x - Y₁ p) * (11 * ‖x - Y₁ p‖ ^ 2) := hstep
      _ = 44 * (‖x - Y₁ p‖ ^ 2 * Real.exp (-(15 / 2 : ℝ) * ‖x - Y₁ p‖ ^ 2)) *
            gaussianMollifier (1 / 5) (x - Y₁ p) := by rw [ceMollifier_eq_wide]; ring
      _ ≤ 44 * (2 ^ 15 : ℝ)⁻¹ * gaussianMollifier (1 / 5) (x - Y₁ p) := by gcongr

private lemma ceLandauEnergy_strict_decrease :
    landauStateEnergy (1 / 20) ceWeight ceState₁ <
      landauStateEnergy (1 / 20) ceWeight ceState₀ := by
  let Y₁ := stateBlock ceState₁
  have hterm (p : Fin 3) : ∫ x : ℝ^(2),
      (gaussianMollifier (1 / 20) (x - Y₁ p) * Real.log (blobDensity (1 / 20) ceWeight Y₁ x) -
        gaussianMollifier (1 / 20) (x - Y₁ p) *
          Real.log (gaussianMollifier (1 / 20) (x - Y₁ p))) ≤ 44 * (2 ^ 15 : ℝ)⁻¹ := by
    have hint1 := (integrable_ceMollifier_mul_log_blob Y₁ p).sub
      (integrable_ceMollifier_mul_log_self.comp_sub_right (Y₁ p))
    have hint2 : Integrable (fun x : ℝ^(2) ↦
        44 * (2 ^ 15 : ℝ)⁻¹ * gaussianMollifier (1 / 5) (x - Y₁ p)) volume :=
      ((integrable_isotropicGaussianPDF (1 / 5)).comp_sub_right (Y₁ p)).const_mul _
    have hmono := integral_mono hint1 hint2 (ceState1_pt_bound p)
    rwa [integral_const_mul, integral_sub_right_eq_self (gaussianMollifier (1 / 5)) (Y₁ p),
      integral_gaussianMollifier (by positivity : (0 : ℝ) < 1 / 5), mul_one] at hmono
  have hupper : landauStateEnergy (1 / 20) ceWeight ceState₁ -
      3 * ∫ x : ℝ^(2), gaussianMollifier (1 / 20) x * Real.log (gaussianMollifier (1 / 20) x) ≤
      3 * (44 * (2 ^ 15 : ℝ)⁻¹) := by
    change landauRegEnergy_particle (1 / 20) ceWeight Y₁ - _ ≤ _
    rw [ceLandauEnergy_sub_three_I0 Y₁, Fin.sum_univ_three]
    linarith [hterm 0, hterm 1, hterm 2]
  linarith [ceLandauEnergy_state0_ge, Real.log_two_gt_d9]

/-! ### 4. Main Counterexample Theorem for the Discrete Landau Scheme -/

/-- Counterexample to the discrete Landau `E_A^ε`-preservation claim: there exist `N = 3`,
`d = 2`, Maxwell parameters `0 < C` (`γ = 0`), mollifier width `0 < ε`, step size `0 < Δt`,
positive weights `w`, distinct states `X₀ ≠ X₁`, a consistent discrete gradient `g` of `E_L^ε`,
and a smooth potential `V` (with `W = 0`) satisfying the exact discrete Landau scheme, conserving
mass, momentum, and kinetic energy, strictly dissipating `E_L^ε`, and strictly increasing `E_A^ε`.
-/
theorem discreteLandau_not_dissipates_aggDiffEnergy :
    ∃ (C γ ε Δt : ℝ) (w : Fin 3 → ℝ) (X₀ X₁ : ParticleState 3 2)
      (g : ParticleState 3 2 → ParticleState 3 2 → ParticleState 3 2)
      (V : ℝ^(2) → ℝ),
      0 < C ∧ 0 < ε ∧ 0 < Δt ∧ (∀ p, 0 < w p) ∧ X₁ ≠ X₀ ∧ ContDiff ℝ ⊤ V ∧
        IsDiscreteGrad (landauStateEnergy ε w) g ∧
        IsConsistentDiscreteGrad (landauStateEnergy ε w) g ∧
        Δt⁻¹ • (X₁ - X₀) =
          landauOperator C γ w ((1 / 2 : ℝ) • (X₀ + X₁)) (g X₁ X₀) ∧
        particleMass w X₁ = particleMass w X₀ ∧
        (∀ a : Fin 2, particleMomentumComp w a X₁ = particleMomentumComp w a X₀) ∧
        particleKineticEnergy w X₁ = particleKineticEnergy w X₀ ∧
        landauStateEnergy ε w X₁ < landauStateEnergy ε w X₀ ∧
        aggDiffStateEnergy (fun y ↦ y * Real.log y) V (fun _ ↦ 0) ε w X₀ <
          aggDiffStateEnergy (fun y ↦ y * Real.log y) V (fun _ ↦ 0) ε w X₁ := by
  classical
  let E : ParticleState 3 2 → ℝ := landauStateEnergy (1 / 20) ceWeight
  let α : ℝ := (E ceState₁ - E ceState₀) / ⟪ceAdjoint, ceState₁ - ceState₀⟫_ℝ
  have hEL_lt : E ceState₁ < E ceState₀ := ceLandauEnergy_strict_decrease
  have hα_pos : 0 < α :=
    div_pos_of_neg_of_neg (sub_neg.mpr hEL_lt) (by rw [ceAdjoint_inner_eq]; norm_num)
  let Δt : ℝ := α⁻¹
  have hΔt_pos : 0 < Δt := inv_pos.mpr hα_pos
  let g : ParticleState 3 2 → ParticleState 3 2 → ParticleState 3 2 := fun Y X ↦
    if Y = ceState₁ ∧ X = ceState₀ then α • ceAdjoint
    else if Y = ceState₀ ∧ X = ceState₁ then α • ceAdjoint
    else gonzalezDiscreteGradient E Y X
  let M : ℝ := 1 + |E ceState₁ - E ceState₀|
  let V : ℝ^(2) → ℝ := fun x ↦ -M * (x 0) ^ 3
  have hg_disc : IsDiscreteGrad E g := fun Y X ↦ by
    dsimp only [g]; split_ifs with h1 h2
    · rw [h1.1, h1.2, real_inner_smul_left]
      exact div_mul_cancel₀ _ (by rw [ceAdjoint_inner_eq]; norm_num)
    · rw [h2.1, h2.2, show ceState₀ - ceState₁ = -(ceState₁ - ceState₀) by abel, inner_neg_right,
        real_inner_smul_left, div_mul_cancel₀ _ (by rw [ceAdjoint_inner_eq]; norm_num), neg_sub]
    · exact isDiscreteGrad_gonzalezDiscreteGradient E Y X
  have hg_cons : IsConsistentDiscreteGrad E g := fun X ↦ by
    dsimp only [g]; split_ifs with h1 h2
    · exact absurd (h1.1.symm.trans h1.2) ceState_ne
    · exact absurd (h2.2.symm.trans h2.1) ceState_ne
    · exact isConsistentDiscreteGrad_gonzalezDiscreteGradient E X
  have hstep : Δt⁻¹ • (ceState₁ - ceState₀) =
      landauOperator (1 / 16) 0 ceWeight ((1 / 2 : ℝ) • (ceState₀ + ceState₁))
        (g ceState₁ ceState₀) := by
    have hg10 : g ceState₁ ceState₀ = α • ceAdjoint :=
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨rfl, rfl⟩ h
    rw [hg10, map_smul, ceLandauStep_eq, inv_inv]
  have hV_smooth : ContDiff ℝ ⊤ V :=
    contDiff_const.mul ((EuclideanSpace.proj (0 : Fin 2) : ℝ^(2) →L[ℝ] ℝ).contDiff.pow 3)
  have hEA (X : ParticleState 3 2) :
      aggDiffStateEnergy (fun y ↦ y * Real.log y) V (fun _ ↦ 0) (1 / 20) ceWeight X =
        E X + ∑ p : Fin 3, ceWeight p * V (stateBlock X p) := by
    change (∫ x, blobDensity (1 / 20) ceWeight (stateBlock X) x *
          Real.log (blobDensity (1 / 20) ceWeight (stateBlock X) x)) +
        (∑ p : Fin 3, ceWeight p * V (stateBlock X p)) +
        (1 / 2 : ℝ) * ∑ p : Fin 3, ∑ q : Fin 3, ceWeight p * ceWeight q * (0 : ℝ) =
      (∫ x, blobDensity (1 / 20) ceWeight (stateBlock X) x *
          Real.log (blobDensity (1 / 20) ceWeight (stateBlock X) x)) +
        ∑ p : Fin 3, ceWeight p * V (stateBlock X p)
    simp
  have hV0 : ∑ p : Fin 3, ceWeight p * V (stateBlock ceState₀ p) = -384 * M := by
    rw [Fin.sum_univ_three]; simp [V, ceWeight, ceState₀]; ring
  have hV1 : ∑ p : Fin 3, ceWeight p * V (stateBlock ceState₁ p) = 0 := by
    rw [Fin.sum_univ_three]; simp [V, ceWeight, ceState₁]; ring
  have hEA_lt :
      aggDiffStateEnergy (fun y ↦ y * Real.log y) V (fun _ ↦ 0) (1 / 20) ceWeight ceState₀ <
        aggDiffStateEnergy (fun y ↦ y * Real.log y) V (fun _ ↦ 0) (1 / 20) ceWeight ceState₁ := by
    rw [hEA, hEA, hV0, hV1]
    have hM : 1 ≤ M := by linarith [abs_nonneg (E ceState₁ - E ceState₀)]
    linarith [neg_abs_le (E ceState₁ - E ceState₀)]
  obtain ⟨hmass, hmom, hkin⟩ := ceInvariants
  exact ⟨1 / 16, 0, 1 / 20, Δt, ceWeight, ceState₀, ceState₁, g, V, by norm_num, by norm_num,
    hΔt_pos, fun _ ↦ zero_lt_one, ceState_ne, hV_smooth, hg_disc, hg_cons, hstep, hmass, hmom,
    hkin, hEL_lt, hEA_lt⟩

end Papers.arxiv_2407_00533
