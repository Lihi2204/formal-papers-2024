module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v1), https://arxiv.org/abs/2405.15593v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.Lemmas

/-!
# Virtual Iterate Dynamics and Shared One-Step Expected Descent for Analytical MicroAdam

Virtual iterate recurrences ($\theta'_t$ and $x_t$), drift and iterate norm bounds, prefix and step
factorizations, objective integrability, conditional quantization-noise orthogonality, and the
shared one-step expected descent inequality for `arXiv:2405.15593v1`, formalized under standard Lean
axioms.

## Main declarations

- **Prefix & step factorizations**: `microAdamVHatPre`, `microAdamExtendPrefix`,
  `microAdamVHatStep`, `microAdamXVirtPre`, `microAdamXVirt_eq_prefix`.
- **Virtual iterate recurrences & drift**: `microAdamThetaPrime_succ`, `microAdamXVirt_succ`,
  `norm_microAdamXVirt_sub_theta_le`, `norm_microAdamTheta_le`, `norm_microAdamXVirt_le`,
  `norm_gradient_xVirt_sub_theta_le`.
- **Expected descent & orthogonality**: `integral_inner_xVirt_zeta_precond_eq_zero`,
  `integral_norm_grad_add_zeta_sq_le`, `integral_f_xVirt_succ_sub_le`.

## Source correspondence

- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v1`):
  - Appendix E.2 (lines 1065–1162) and Appendix E.3 (`\label{eq0-pl}`, lines 1238–1293).

## Formalization Notes

None.
-/

@[expose] public section
namespace Papers.arxiv_2405_15593
open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Gradient

/-- Symmetry of `adamPrecond` with respect to the Euclidean inner product. -/
theorem inner_adamPrecond_symm {d : ℕ} (u v vHat : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    ⟪u, adamPrecond v vHat ε⟫_ℝ = ⟪adamPrecond u vHat ε, v⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, adamPrecond_apply]; ring
/-- Squared Euclidean norm bound $\|d_{\mathrm{vec}} \otimes w\|^2 \le
\|w\|^2 \|d_{\mathrm{vec}}\|^2$. -/
theorem norm_vecMul_sq_le {d : ℕ} (dVec w : EuclideanSpace ℝ (Fin d)) :
    ‖vecMul dVec w‖ ^ 2 ≤ ‖w‖ ^ 2 * ‖dVec‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, mul_comm, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hw : (w i) ^ 2 ≤ ‖w‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_apply_le_norm w i) 2
  simp only [vecMul_apply, Real.norm_eq_abs, sq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_left hw (sq_nonneg _)
/-- Nonnegativity of $C_1$ for $\beta_1 \in [0, 1)$, $q, \omega \ge 0$, and $q_\omega < 1$. -/
theorem constC1_nonneg_of_nonneg {β₁ q ω : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hq : 0 ≤ q) (hω : 0 ≤ ω) (hqω : qOmega q ω < 1) : 0 ≤ constC1 β₁ q ω := by
  rw [constC1_def]
  have := qOmega_nonneg hq hω; have := one_sub_qOmega_sq_pos hq hω hqω
  have := constC2_nonneg hq hω hqω; have : 0 < 1 - β₁ := sub_pos.mpr hβ₁1; positivity

private lemma integrable_comp_of_smooth_bounded {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : EuclideanSpace ℝ (Fin d) → ℝ} {fStar L : ℝ}
    (hf : IsSmoothLowerBounded f fStar L) {Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hY : Measurable Y) {B : ℝ} (hB : ∀ ω, ‖Y ω‖ ≤ B) : Integrable (fun ω ↦ f (Y ω)) P := by
  let R := max B 0; have hR0 : 0 ≤ R := le_max_right B 0; have hL0 : 0 ≤ L := hf.1.le
  refine Integrable.of_bound
    (hf.hasLipschitzGrad.continuous.measurable.comp hY).stronglyMeasurable.aestronglyMeasurable
    (|f 0| + ‖gradient f 0‖ * R + L / 2 * R ^ 2) (ae_of_all _ fun ω ↦ ?_)
  have hYw : ‖Y ω‖ ≤ R := (hB ω).trans (le_max_left B 0)
  have hquad := hf.hasLipschitzGrad.abs_sub_sub_inner_le 0 (Y ω); rw [sub_zero] at hquad
  have hin : |⟪gradient f 0, Y ω⟫_ℝ| ≤ ‖gradient f 0‖ * R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hYw (norm_nonneg _))
  have hsq : L / 2 * ‖Y ω‖ ^ 2 ≤ L / 2 * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hYw 2) (by positivity)
  have h1 := abs_add_le (f 0 + ⟪gradient f 0, Y ω⟫_ℝ) (f (Y ω) - f 0 - ⟪gradient f 0, Y ω⟫_ℝ)
  rw [show f 0 + ⟪gradient f 0, Y ω⟫_ℝ + (f (Y ω) - f 0 - ⟪gradient f 0, Y ω⟫_ℝ) = f (Y ω) by
    ring] at h1
  rw [Real.norm_eq_abs]; linarith [abs_add_le (f 0) (⟪gradient f 0, Y ω⟫_ℝ)]
private lemma integral_le_of_le_sum5 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {g f₁ f₂ f₃ f₄ f₅ : Ω → ℝ} (hg : Integrable g P) (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P)
    (h₃ : Integrable f₃ P) (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P)
    (hle : ∀ ω, g ω ≤ f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω) :
    ∫ ω, g ω ∂P ≤ ∫ ω, f₁ ω ∂P + ∫ ω, f₂ ω ∂P + ∫ ω, f₃ ω ∂P +
      ∫ ω, f₄ ω ∂P + ∫ ω, f₅ ω ∂P := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h123 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω) P := h12.add h₃
  have h1234 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω) P := h123.add h₄
  have h12345 : Integrable (fun ω ↦ f₁ ω + f₂ ω + f₃ ω + f₄ ω + f₅ ω) P := h1234.add h₅
  refine (integral_mono hg h12345 hle).trans_eq ?_
  rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

/-- Prefix-factored second moment $\hat{v}_n$ on `Finset.range n → Ξ_g × Ξ_q`. -/
noncomputable def microAdamVHatPre {d : ℕ} {Ξ_g Ξ_q : Type*}
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (h : Finset.range n → Ξ_g × Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ n h).2.2.2.2
/-- Sample extension of a finite noise prefix `h : Finset.range n → Ξ_g × Ξ_q` by `ξ₀`. -/
def microAdamExtendPrefix {Ξ_g Ξ_q : Type*} (n : ℕ) (ξ₀ : Ξ_g × Ξ_q)
    (h : Finset.range n → Ξ_g × Ξ_q) : MicroAdamSample Ξ_g Ξ_q :=
  fun k ↦ if hk : k < n then h ⟨k, Finset.mem_range.mpr hk⟩ else ξ₀
/-- Step-factored second moment $\hat{v}_t$ ($t \ge 1$) on $(\omega_{< t-1}, \xi_{g,t})$. -/
noncomputable def microAdamVHatStep {d : ℕ} {Ξ_g Ξ_q : Type*}
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (h : Finset.range (t - 1) → Ξ_g × Ξ_q) (ξ_g : Ξ_g) : EuclideanSpace ℝ (Fin d) :=
  let st := microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) h
  vecMaxEntry (β₂ • st.2.2.2.1 + (1 - β₂) • vecSq (C (gradOracle t ξ_g st.1 + st.2.1))) st.2.2.2.2
/-- Prefix-factored virtual iterate $x_t$ on `Finset.range (t - 1) → Ξ_g × Ξ_q`. -/
noncomputable def microAdamXVirtPre {d : ℕ} {Ξ_g Ξ_q : Type*}
    [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q]
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (μ_g : Measure Ξ_g) (μ_q : Measure Ξ_q) [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
    (β₁ β₂ ε η : ℝ) (θ₁ : EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (h : Finset.range (t - 1) → Ξ_g × Ξ_q) : EuclideanSpace ℝ (Fin d) :=
  microAdamXVirt C Q gradOracle β₁ β₂ ε η θ₁ t (microAdamExtendPrefix (t - 1)
    (Classical.choice (Measure.nonempty_of_neZero μ_g),
      Classical.choice (Measure.nonempty_of_neZero μ_q)) h)

section SharedVirtual

variable {d : ℕ} {Ξ_g Ξ_q : Type*}
  {C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {Q : Ξ_q → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {gradOracle : ℕ → Ξ_g → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {β₁ β₂ ε η q ω_q G L M σ fStar : ℝ} {θ₁ : EuclideanSpace ℝ (Fin d)}
  {f : EuclideanSpace ℝ (Fin d) → ℝ} {N : ℕ}

local notation "maTheta" => microAdamTheta C Q gradOracle β₁ β₂ ε η θ₁
local notation "maErr" => microAdamError C Q gradOracle β₁ β₂ ε η θ₁
local notation "maM" => microAdamM C Q gradOracle β₁ β₂ ε η θ₁
local notation "maVHat" => microAdamVHat C Q gradOracle β₁ β₂ ε η θ₁
local notation "maGrad" => microAdamGrad C Q gradOracle β₁ β₂ ε η θ₁
local notation "maZeta" => microAdamZeta C Q gradOracle β₁ β₂ ε η θ₁
local notation "maMPrime" => microAdamMPrime C Q gradOracle β₁ β₂ ε η θ₁
local notation "maBigE" => microAdamBigE C Q gradOracle β₁ β₂ ε η θ₁
local notation "maBigZ" => microAdamBigZ C Q gradOracle β₁ β₂ ε η θ₁
local notation "maDiag" => microAdamDiagDiff C Q gradOracle β₁ β₂ ε η θ₁
local notation "maThetaP" => microAdamThetaPrime C Q gradOracle β₁ β₂ ε η θ₁
local notation "maXVirt" => microAdamXVirt C Q gradOracle β₁ β₂ ε η θ₁

/-- Definitional unfolding of `microAdamVHatPre`. -/
theorem microAdamVHatPre_def (n : ℕ) (h : Finset.range n → Ξ_g × Ξ_q) :
    microAdamVHatPre C Q gradOracle β₁ β₂ ε η θ₁ n h =
      (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ n h).2.2.2.2 := rfl
/-- Definitional unfolding of `microAdamExtendPrefix`. -/
theorem microAdamExtendPrefix_def (n : ℕ) (ξ₀ : Ξ_g × Ξ_q)
    (h : Finset.range n → Ξ_g × Ξ_q) (k : ℕ) :
    microAdamExtendPrefix n ξ₀ h k =
      if hk : k < n then h ⟨k, Finset.mem_range.mpr hk⟩ else ξ₀ := rfl
/-- Definitional unfolding of `microAdamVHatStep`. -/
theorem microAdamVHatStep_def (t : ℕ) (h : Finset.range (t - 1) → Ξ_g × Ξ_q) (ξ_g : Ξ_g) :
    microAdamVHatStep C Q gradOracle β₁ β₂ ε η θ₁ t h ξ_g =
      let st := microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) h
      vecMaxEntry (β₂ • st.2.2.2.1 + (1 - β₂) • vecSq (C (gradOracle t ξ_g st.1 + st.2.1)))
        st.2.2.2.2 := rfl
/-- One-step recurrence for the first virtual iterate $\theta'_t$ eliminating accumulated
quantization error. -/
theorem microAdamThetaPrime_succ {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maThetaP (t + 1) ω = maThetaP t ω -
      η • adamPrecond (maMPrime t ω + maBigZ t ω) (maVHat t ω) ε +
      η • vecMul (maDiag t ω) (maBigE t ω) := by
  rw [microAdamThetaPrime_def (t + 1), Nat.add_sub_cancel, microAdamTheta_succ ht,
    microAdamM_eq_mPrime_add_bigZ_add_sub_bigE, microAdamThetaPrime_def t,
    ← adamPrecond_sub_adamPrecond_eq_vecMul_diagDiff ht, adamPrecond_sub, adamPrecond_add]; module
/-- One-step recurrence for the second virtual iterate $x_t$ eliminating momentum lag. -/
theorem microAdamXVirt_succ {t : ℕ} (ht : 1 ≤ t) (hβ₁ : β₁ ≠ 1) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maXVirt (t + 1) ω = maXVirt t ω -
      η • adamPrecond (maGrad t ω + maZeta t ω) (maVHat t ω) ε +
      (η * β₁ / (1 - β₁)) • vecMul (maDiag t ω) (maMPrime (t - 1) ω + maBigZ (t - 1) ω) +
      η • vecMul (maDiag t ω) (maBigE t ω) := by
  have h1β_ne : 1 - β₁ ≠ 0 := sub_ne_zero.mpr hβ₁.symm
  have hM' : maMPrime t ω = β₁ • maMPrime (t - 1) ω + (1 - β₁) • maGrad t ω := by
    simpa only [Nat.sub_add_cancel ht] using microAdamMPrime_succ (C := C) (Q := Q)
      (gradOracle := gradOracle) (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁) (t - 1) ω
  have hZ : maBigZ t ω = β₁ • maBigZ (t - 1) ω + (1 - β₁) • maZeta t ω := by
    simpa only [Nat.sub_add_cancel ht] using microAdamBigZ_succ (C := C) (Q := Q)
      (gradOracle := gradOracle) (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁) (t - 1) ω
  rw [microAdamXVirt_def (t + 1), Nat.add_sub_cancel, microAdamThetaPrime_succ ht,
    microAdamXVirt_def t, hM', hZ]
  ext i; rw [microAdamDiagDiff_of_pos ht]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    adamPrecond_apply, vecMul_apply]; field_simp [h1β_ne]; ring
/-- Prefix factorization of $\hat{v}_n$. -/
theorem microAdamVHat_eq_prefix (n : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maVHat n ω = microAdamVHatPre C Q gradOracle β₁ β₂ ε η θ₁ n ((Finset.range n).restrict ω) := by
  rw [microAdamVHat_def, microAdamCore_eq_prefix]; rfl
/-- Coordinatewise nonnegativity of `microAdamVHatPre`. -/
theorem microAdamVHatPre_nonneg (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (n : ℕ)
    (h : Finset.range n → Ξ_g × Ξ_q) (i : Fin d) :
    0 ≤ microAdamVHatPre C Q gradOracle β₁ β₂ ε η θ₁ n h i := by
  rcases n with _ | m
  · change 0 ≤ (0 : EuclideanSpace ℝ (Fin d)) i; simp
  · let ω₀ := microAdamExtendPrefix (m + 1) (h ⟨0, Finset.mem_range.mpr (Nat.succ_pos m)⟩) h
    have hrest : (Finset.range (m + 1)).restrict ω₀ = h := by
      funext ⟨k, hk⟩; simp [ω₀, microAdamExtendPrefix_def, Finset.mem_range.mp hk]
    rw [← hrest, ← microAdamVHat_eq_prefix]; exact microAdamVHat_nonneg hβ₂0 hβ₂1 (m + 1) ω₀ i
/-- Step factorization of $\hat{v}_t$ for $t \ge 1$. -/
theorem microAdamVHat_eq_step {t : ℕ} (ht : 1 ≤ t) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maVHat t ω = microAdamVHatStep C Q gradOracle β₁ β₂ ε η θ₁ t
      ((Finset.range (t - 1)).restrict ω) (ω (t - 1)).1 := by
  rw [microAdamVHat_of_pos ht, microAdamV_of_pos ht, microAdamCompGrad_of_pos ht,
    microAdamGrad_of_pos ht, microAdamTheta_def, microAdamError_def, microAdamV_def,
    microAdamVHat_def, microAdamCore_eq_prefix]; rfl
/-- Coordinatewise nonnegativity of `microAdamVHatStep`. -/
theorem microAdamVHatStep_nonneg (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (t : ℕ)
    (h : Finset.range (t - 1) → Ξ_g × Ξ_q) (ξ_g : Ξ_g) (i : Fin d) :
    0 ≤ microAdamVHatStep C Q gradOracle β₁ β₂ ε η θ₁ t h ξ_g i :=
  le_max_of_le_right (microAdamVHatPre_nonneg hβ₂0 hβ₂1 (t - 1) h i)
private lemma xVirt_eq_of_eq_lt {t : ℕ} {ω₁ ω₂ : MicroAdamSample Ξ_g Ξ_q}
    (hω : ∀ k < t - 1, ω₁ k = ω₂ k) : maXVirt t ω₁ = maXVirt t ω₂ := by
  have hcore : ∀ m ≤ t - 1, microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ m ω₁ =
      microAdamCore C Q gradOracle β₁ β₂ ε η θ₁ m ω₂ :=
    fun _ hm ↦ microAdamCore_eq_of_eq_lt (t - 1) hω hm
  have hθ : ∀ s ≤ t, maTheta s ω₁ = maTheta s ω₂ := fun _ _ ↦
    congrArg Prod.fst (hcore _ (by omega))
  have he : ∀ s ≤ t, maErr s ω₁ = maErr s ω₂ := fun _ _ ↦
    congrArg (fun p ↦ p.2.1) (hcore _ (by omega))
  have hg : ∀ τ ∈ Finset.Icc 1 (t - 1), maGrad τ ω₁ = maGrad τ ω₂ := fun τ hτ ↦ by
    have hτ1 := (Finset.mem_Icc.mp hτ).1; have hτ2 := (Finset.mem_Icc.mp hτ).2
    rw [microAdamGrad_of_pos hτ1, microAdamGrad_of_pos hτ1, hω (τ - 1) (by omega), hθ τ (by omega)]
  have hE : maBigE t ω₁ = maBigE t ω₂ := by
    rw [microAdamBigE_def, microAdamBigE_def]; congr 1
    exact Finset.sum_congr rfl fun τ hτ ↦ by rw [he τ (Finset.mem_Icc.mp hτ).2]
  have hM' : maMPrime (t - 1) ω₁ = maMPrime (t - 1) ω₂ := by
    rw [microAdamMPrime_def, microAdamMPrime_def]; congr 1
    exact Finset.sum_congr rfl fun τ hτ ↦ by rw [hg τ hτ]
  have hZ : maBigZ (t - 1) ω₁ = maBigZ (t - 1) ω₂ := by
    rw [microAdamBigZ_def, microAdamBigZ_def]; congr 1
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτ1 := (Finset.mem_Icc.mp hτ).1; have hτ2 := (Finset.mem_Icc.mp hτ).2
    rw [microAdamZeta_of_pos hτ1, microAdamZeta_of_pos hτ1, microAdamCompGrad_of_pos hτ1,
      microAdamCompGrad_of_pos hτ1, hg τ hτ, he τ (by omega), he (τ + 1) (by omega)]
  rw [microAdamXVirt_def, microAdamXVirt_def, microAdamThetaPrime_def, microAdamThetaPrime_def,
    hθ t le_rfl, microAdamVHat_def, microAdamVHat_def, hcore _ le_rfl, hE, hM', hZ]

section VirtualBounds

variable [MeasurableSpace Ξ_g] [MeasurableSpace Ξ_q] {μ_g : Measure Ξ_g} {μ_q : Measure Ξ_q}

/-- Borel measurability of $\theta'_t$. -/
theorem measurable_microAdamThetaPrime (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) : Measurable (maThetaP t) :=
  (measurable_microAdamTheta hC hQ hg t).sub
    (((measurable_adamPrecond (ε := ε)).comp ((measurable_microAdamBigE hC hQ hg t).prodMk
      (measurable_microAdamVHat hC hQ hg (t - 1)))).const_smul η)
/-- Borel measurability of $x_t$. -/
theorem measurable_microAdamXVirt (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) : Measurable (maXVirt t) :=
  (measurable_microAdamThetaPrime hC hQ hg t).sub
    (((measurable_adamPrecond (ε := ε)).comp (((measurable_microAdamMPrime hC hQ hg (t - 1)).add
      (measurable_microAdamBigZ hC hQ hg (t - 1))).prodMk
        (measurable_microAdamVHat hC hQ hg (t - 1)))).const_smul (η * β₁ / (1 - β₁)))
/-- Strong measurability of `microAdamVHatPre`. -/
theorem stronglyMeasurable_microAdamVHatPre (hC : Measurable C)
    (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (n : ℕ) :
    StronglyMeasurable (microAdamVHatPre C Q gradOracle β₁ β₂ ε η θ₁ n) :=
  (measurable_microAdamCorePrefix hC hQ hg n).snd.snd.snd.snd.stronglyMeasurable
/-- Strong measurability of uncurried `microAdamVHatStep`. -/
theorem stronglyMeasurable_uncurry_microAdamVHatStep (hC : Measurable C)
    (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    StronglyMeasurable
      (Function.uncurry (microAdamVHatStep C Q gradOracle β₁ β₂ ε η θ₁ t)) := by
  let Dom := (Finset.range (t - 1) → Ξ_g × Ξ_q) × Ξ_g
  have hst : Measurable (fun p : Dom ↦
      microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) p.1) :=
    (measurable_microAdamCorePrefix hC hQ hg (t - 1)).comp measurable_fst
  have hgt := (hg t).comp (measurable_snd.prodMk hst.fst)
  have hvt := (hst.snd.snd.snd.fst.const_smul β₂).add
    ((continuous_vecSq.measurable.comp (hC.comp (hgt.add hst.snd.fst))).const_smul (1 - β₂))
  exact (continuous_vecMaxEntry.measurable.comp
    (hvt.prodMk hst.snd.snd.snd.snd)).stronglyMeasurable

private lemma norm_driftVec_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N + 1)
    (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maBigE t ω + (β₁ / (1 - β₁)) • (maMPrime (t - 1) ω + maBigZ (t - 1) ω)‖ ≤
      constC1 β₁ q ω_q * G := by
  have ht_pred : t - 1 ≤ N := by omega
  have hcoef : 0 ≤ β₁ / (1 - β₁) := div_nonneg hβ₁0 (sub_pos.mpr hβ₁1).le
  have hsmul : ‖(β₁ / (1 - β₁)) • (maMPrime (t - 1) ω + maBigZ (t - 1) ω)‖ ≤
      β₁ / (1 - β₁) * (G + constC2 q ω_q * G) := by
    rw [norm_smul, Real.norm_of_nonneg hcoef]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
      (norm_microAdamMPrime_le hGrad hβ₁0 hβ₁1 ht_pred ω)
      (norm_microAdamBigZ_le hC hQ hGrad hβ₁0 hβ₁1 hqω ht_pred ω))) hcoef
  exact ((norm_add_le _ _).trans (add_le_add
    (norm_microAdamBigE_le hC hQ hGrad hβ₁0 hβ₁1 hqω htN ω) hsmul)).trans_eq
    (by rw [constC1_def]; ring)
/-- Virtual iterate drift bound $\|x_t - \theta_t\| \le \eta C_1 G / \sqrt{\epsilon}$
($t \le N + 1$). -/
theorem norm_microAdamXVirt_sub_theta_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1)
    {t : ℕ} (htN : t ≤ N + 1) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maXVirt t ω - maTheta t ω‖ ≤ η * constC1 β₁ q ω_q * G / Real.sqrt ε := by
  set num := maBigE t ω + (β₁ / (1 - β₁)) • (maMPrime (t - 1) ω + maBigZ (t - 1) ω)
  have hdiff : maXVirt t ω - maTheta t ω = -(η • adamPrecond num (maVHat (t - 1) ω) ε) := by
    ext i; simp only [microAdamXVirt_def, microAdamThetaPrime_def, num, PiLp.sub_apply,
      PiLp.neg_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, adamPrecond_apply]; ring
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη]
  exact (mul_le_mul_of_nonneg_left ((norm_adamPrecond_le (microAdamVHat_nonneg hβ₂0 hβ₂1 (t - 1) ω)
    hε).trans (div_le_div_of_nonneg_right (norm_driftVec_le hC hQ hGrad hβ₁0 hβ₁1 hqω htN ω)
      (Real.sqrt_nonneg ε))) hη).trans_eq (by ring)
/-- Uniform norm bound on the parameter iterate $\theta_t$ along $t \le N + 1$. -/
theorem norm_microAdamTheta_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hqω : qOmega q ω_q < 1) :
    ∀ t ≤ N + 1, ∀ ω : MicroAdamSample Ξ_g Ξ_q,
      ‖maTheta t ω‖ ≤ ‖θ₁‖ +
        (t : ℝ) * (|η| * ((1 + constC2 q ω_q + 4 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2)) * G) /
          Real.sqrt ε)
  | 0, _, _ => by simp
  | s + 1, hsN, ω => by
    let B_m := (1 + constC2 q ω_q + 4 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2)) * G
    have := qOmega_nonneg hC.2.1 hQ.1; have := one_sub_qOmega_sq_pos hC.2.1 hQ.1 hqω
    have := constC2_nonneg hC.2.1 hQ.1 hqω; have := hGrad.1
    have hBm_nn : 0 ≤ B_m := by change 0 ≤ (_ + _ + _) * G; positivity
    by_cases hs0 : s = 0
    · subst hs0; rw [microAdamTheta_one, Nat.zero_add, Nat.cast_one, one_mul]
      exact le_add_of_nonneg_right (by positivity)
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0; have hs_le : s ≤ N := Nat.le_of_succ_le_succ hsN
      have ih := norm_microAdamTheta_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω s (by omega) ω
      have hm : ‖maM s ω‖ ≤ B_m := by
        rw [microAdamM_eq_mPrime_add_bigZ_add_sub_bigE]
        have htri : ‖maMPrime s ω + maBigZ s ω + maBigE s ω - maBigE (s + 1) ω‖ ≤
            ‖maMPrime s ω‖ + ‖maBigZ s ω‖ + ‖maBigE s ω‖ + ‖maBigE (s + 1) ω‖ :=
          (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
            (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
        change _ ≤ (1 + constC2 q ω_q + 4 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2)) * G
        linarith [norm_microAdamMPrime_le hGrad hβ₁0 hβ₁1 hs_le ω,
          norm_microAdamBigZ_le hC hQ hGrad hβ₁0 hβ₁1 hqω hs_le ω,
          norm_microAdamBigE_le hC hQ hGrad hβ₁0 hβ₁1 hqω (by omega) (t := s) ω,
          norm_microAdamBigE_le hC hQ hGrad hβ₁0 hβ₁1 hqω hsN ω,
          show 2 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2) * G +
              2 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2) * G =
            4 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2) * G by ring]
      rw [microAdamTheta_succ hs1]
      have hstep : ‖η • adamPrecond (maM s ω) (maVHat s ω) ε‖ ≤ |η| * B_m / Real.sqrt ε := by
        rw [norm_smul, Real.norm_eq_abs, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left ((norm_adamPrecond_le (microAdamVHat_nonneg hβ₂0 hβ₂1 s ω)
          hε).trans (div_le_div_of_nonneg_right hm (Real.sqrt_nonneg ε))) (abs_nonneg η)
      refine (norm_sub_le _ _).trans ?_; push_cast; linarith
/-- Uniform norm bound on the virtual iterate $x_t$ along $t \le N + 1$. -/
theorem norm_microAdamXVirt_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1)
    {t : ℕ} (htN : t ≤ N + 1) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖maXVirt t ω‖ ≤ ‖θ₁‖ +
      (t : ℝ) * (|η| * ((1 + constC2 q ω_q + 4 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2)) * G) /
        Real.sqrt ε) + η * constC1 β₁ q ω_q * G / Real.sqrt ε := by
  have htri : ‖maXVirt t ω‖ ≤ ‖maTheta t ω‖ + ‖maXVirt t ω - maTheta t ω‖ := by
    simpa only [add_sub_cancel] using norm_add_le (maTheta t ω) (maXVirt t ω - maTheta t ω)
  exact htri.trans (add_le_add (norm_microAdamTheta_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω t htN
    ω) (norm_microAdamXVirt_sub_theta_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω htN ω))
/-- Smoothness gradient drift bound $\|\nabla f(x_t) - \nabla f(\theta_t)\| \le
L \eta C_1 G / \sqrt{\epsilon}$ ($t \le N + 1$). -/
theorem norm_gradient_xVirt_sub_theta_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1)
    {t : ℕ} (htN : t ≤ N + 1) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖gradient f (maXVirt t ω) - gradient f (maTheta t ω)‖ ≤
      L * (η * constC1 β₁ q ω_q * G / Real.sqrt ε) :=
  (hf.2.2.2 _ _).trans (mul_le_mul_of_nonneg_left
    (norm_microAdamXVirt_sub_theta_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω htN ω) hf.1.le)

section ExpectedDescent
variable [IsProbabilityMeasure μ_g] [IsProbabilityMeasure μ_q]
local notation "maP" => microAdamMeasure μ_g μ_q
/-- Definitional unfolding of `microAdamXVirtPre`. -/
theorem microAdamXVirtPre_def (t : ℕ) (h : Finset.range (t - 1) → Ξ_g × Ξ_q) :
    microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t h =
      maXVirt t (microAdamExtendPrefix (t - 1)
        (Classical.choice (Measure.nonempty_of_neZero μ_g),
          Classical.choice (Measure.nonempty_of_neZero μ_q)) h) := rfl
omit [IsProbabilityMeasure μ_q] in
/-- Uniform gradient norm bound $\|\nabla f(x_t)\| \le G + L \eta C_1 G / \sqrt{\epsilon}$
($1 \le t \le N$). -/
theorem norm_gradient_microAdamXVirt_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) (ω : MicroAdamSample Ξ_g Ξ_q) :
    ‖gradient f (maXVirt t ω)‖ ≤ G + L * (η * constC1 β₁ q ω_q * G / Real.sqrt ε) := by
  have htri : ‖gradient f (maXVirt t ω)‖ ≤
      ‖gradient f (maTheta t ω)‖ + ‖gradient f (maXVirt t ω) - gradient f (maTheta t ω)‖ := by
    simpa only [add_sub_cancel] using norm_add_le (gradient f (maTheta t ω))
      (gradient f (maXVirt t ω) - gradient f (maTheta t ω))
  exact htri.trans (add_le_add (norm_gradient_theta_le hGrad ht1 htN ω)
    (norm_gradient_xVirt_sub_theta_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω
      (htN.trans (Nat.le_succ N)) ω))
private lemma measurable_microAdamExtendPrefix (n : ℕ) (ξ₀ : Ξ_g × Ξ_q) :
    Measurable (microAdamExtendPrefix n ξ₀) := by
  refine measurable_pi_iff.mpr fun k ↦ ?_
  by_cases hk : k < n
  · simpa only [microAdamExtendPrefix_def, hk, ↓reduceDIte] using
      measurable_pi_apply (⟨k, Finset.mem_range.mpr hk⟩ : Finset.range n)
  · simpa only [microAdamExtendPrefix_def, hk, ↓reduceDIte] using measurable_const
/-- Prefix factorization $x_t(\omega) = x^{\mathrm{pre}}_t(\omega_{< t-1})$. -/
theorem microAdamXVirt_eq_prefix (t : ℕ) (ω : MicroAdamSample Ξ_g Ξ_q) :
    maXVirt t ω = microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t
      ((Finset.range (t - 1)).restrict ω) := by
  rw [microAdamXVirtPre_def]
  exact xVirt_eq_of_eq_lt fun k hk ↦ by simp [microAdamExtendPrefix_def, hk]
/-- Strong measurability of `microAdamXVirtPre`. -/
theorem stronglyMeasurable_microAdamXVirtPre (hC : Measurable C)
    (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t))) (t : ℕ) :
    StronglyMeasurable (microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t) :=
  ((measurable_microAdamXVirt hC hQ hg t).comp
    (measurable_microAdamExtendPrefix (t - 1) _)).stronglyMeasurable
/-- Uniform norm bound on `microAdamXVirtPre` along $t \le N + 1$. -/
theorem norm_microAdamXVirtPre_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1)
    {t : ℕ} (htN : t ≤ N + 1) (h : Finset.range (t - 1) → Ξ_g × Ξ_q) :
    ‖microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t h‖ ≤ ‖θ₁‖ +
      (t : ℝ) * (|η| * ((1 + constC2 q ω_q + 4 * qOmega q ω_q / (1 - qOmega q ω_q ^ 2)) * G) /
        Real.sqrt ε) + η * constC1 β₁ q ω_q * G / Real.sqrt ε := by
  rw [microAdamXVirtPre_def]
  exact norm_microAdamXVirt_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω htN _
/-- Uniform gradient norm bound on `microAdamXVirtPre` along $1 \le t \le N$. -/
theorem norm_gradient_microAdamXVirtPre_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hLip : ∀ θ θ', ‖gradient f θ - gradient f θ'‖ ≤ M * ‖θ - θ'‖)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1)
    {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) (h : Finset.range (t - 1) → Ξ_g × Ξ_q) :
    ‖gradient f (microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t h)‖ ≤
      G + max M 0 * (η * constC1 β₁ q ω_q * G / Real.sqrt ε) := by
  rw [microAdamXVirtPre_def]
  let ω₀ := microAdamExtendPrefix (t - 1) (Classical.choice (Measure.nonempty_of_neZero μ_g),
    Classical.choice (Measure.nonempty_of_neZero μ_q)) h
  have htri : ‖gradient f (maXVirt t ω₀)‖ ≤
      ‖gradient f (maTheta t ω₀)‖ + ‖gradient f (maXVirt t ω₀) - gradient f (maTheta t ω₀)‖ := by
    simpa only [add_sub_cancel] using norm_add_le (gradient f (maTheta t ω₀))
      (gradient f (maXVirt t ω₀) - gradient f (maTheta t ω₀))
  refine htri.trans (add_le_add (norm_gradient_theta_le hGrad ht1 htN ω₀) ?_)
  exact (hLip _ _).trans ((mul_le_mul_of_nonneg_right (le_max_left M 0) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (norm_microAdamXVirt_sub_theta_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
      hε hη hqω (htN.trans (Nat.le_succ N)) ω₀) (le_max_right M 0)))

/-- Integrability of $f(\theta_t(\omega))$ on `microAdamMeasure` for $t \le N + 1$. -/
theorem integrable_f_microAdamTheta
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N + 1) :
    Integrable (fun ω ↦ f (maTheta t ω)) maP :=
  integrable_comp_of_smooth_bounded hf
    (measurable_microAdamTheta hC.1 hQ.2.1.measurable hGrad.2.1 t)
    (norm_microAdamTheta_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hqω t htN)
/-- Integrability of $f(x_t(\omega))$ on `microAdamMeasure` for $t \le N + 1$. -/
theorem integrable_f_microAdamXVirt
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1) {t : ℕ} (htN : t ≤ N + 1) :
    Integrable (fun ω ↦ f (maXVirt t ω)) maP :=
  integrable_comp_of_smooth_bounded hf
    (measurable_microAdamXVirt hC.1 hQ.2.1.measurable hGrad.2.1 t)
    (norm_microAdamXVirt_le hC hQ hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω htN)
/-- Integrability of $\|\nabla f(x_t(\omega))\|^2$ on `microAdamMeasure` for $1 \le t \le N$. -/
theorem integrable_norm_gradient_xVirt_sq
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    Integrable (fun ω ↦ ‖gradient f (maXVirt t ω)‖ ^ 2) maP := by
  have hm : Measurable (fun ω ↦ gradient f (maXVirt t ω)) :=
    hf.hasLipschitzGrad.continuous_grad.measurable.comp
      (measurable_microAdamXVirt hC.1 hQ.2.1.measurable hGrad.2.1 t)
  refine Integrable.of_bound
    ((continuous_norm.measurable.comp hm).pow_const 2).stronglyMeasurable.aestronglyMeasurable
    ((G + L * (η * constC1 β₁ q ω_q * G / Real.sqrt ε)) ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_gradient_microAdamXVirt_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω ht1 htN ω) 2
private lemma integrable_inner_adamPrecond_of_le
    (hC : Measurable C) (hQ : Measurable (Function.uncurry Q))
    (hg : ∀ t, Measurable (Function.uncurry (gradOracle t)))
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) (t : ℕ)
    {U V : MicroAdamSample Ξ_g Ξ_q → EuclideanSpace ℝ (Fin d)} {BU BV : ℝ}
    (hBU0 : 0 ≤ BU) (hU_m : Measurable U) (hV_m : Measurable V)
    (hU : ∀ ω, ‖U ω‖ ≤ BU) (hV : ∀ ω, ‖V ω‖ ≤ BV) :
    Integrable (fun ω ↦ ⟪U ω, adamPrecond (V ω) (maVHat t ω) ε⟫_ℝ) maP := by
  have h2 : StronglyMeasurable (fun ω ↦ adamPrecond (V ω) (maVHat t ω) ε) :=
    ((measurable_adamPrecond (ε := ε)).comp
      (hV_m.prodMk (measurable_microAdamVHat hC hQ hg t))).stronglyMeasurable
  refine Integrable.of_bound (hU_m.stronglyMeasurable.inner h2).aestronglyMeasurable
    (BU * (BV / Real.sqrt ε)) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hU ω)
    ((norm_adamPrecond_le (microAdamVHat_nonneg hβ₂0 hβ₂1 t ω) hε).trans
      (div_le_div_of_nonneg_right (hV ω) (Real.sqrt_nonneg ε))) (norm_nonneg _) hBU0)
/-- Integrability of `⟪∇f(θ_t), adamPrecond g_t vHat_t ε⟫_ℝ` for $1 \le t \le N$. -/
theorem integrable_inner_theta_grad_precond
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1) (hε : 0 < ε) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    Integrable (fun ω ↦
      ⟪gradient f (maTheta t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ) maP :=
  integrable_inner_adamPrecond_of_le hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t hGrad.1
    (hf.hasLipschitzGrad.continuous_grad.measurable.comp
      (measurable_microAdamTheta hC.1 hQ.2.1.measurable hGrad.2.1 t))
    (measurable_microAdamGrad hC.1 hQ.2.1.measurable hGrad.2.1 t)
    (norm_gradient_theta_le hGrad ht1 htN) (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩))
/-- Integrability of `⟪∇f(x_t), adamPrecond g_t vHat_t ε⟫_ℝ` for $1 \le t \le N$. -/
theorem integrable_inner_xVirt_grad_precond
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    Integrable (fun ω ↦
      ⟪gradient f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ) maP := by
  have := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have := hGrad.1; have := hf.1.le
  exact integrable_inner_adamPrecond_of_le hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t
    (by positivity) (hf.hasLipschitzGrad.continuous_grad.measurable.comp
      (measurable_microAdamXVirt hC.1 hQ.2.1.measurable hGrad.2.1 t))
    (measurable_microAdamGrad hC.1 hQ.2.1.measurable hGrad.2.1 t)
    (norm_gradient_microAdamXVirt_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω ht1 htN)
    (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩))
private lemma integrable_inner_xVirt_zeta_precond
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    Integrable (fun ω ↦
      ⟪gradient f (maXVirt t ω), adamPrecond (maZeta t ω) (maVHat t ω) ε⟫_ℝ) maP := by
  have := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω; have := hGrad.1; have := hf.1.le
  exact integrable_inner_adamPrecond_of_le hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t
    (by positivity) (hf.hasLipschitzGrad.continuous_grad.measurable.comp
      (measurable_microAdamXVirt hC.1 hQ.2.1.measurable hGrad.2.1 t))
    (measurable_microAdamZeta hC.1 hQ.2.1.measurable hGrad.2.1 t)
    (norm_gradient_microAdamXVirt_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω ht1 htN)
    (norm_microAdamZeta_le hC hQ hGrad hqω htN)
/-- Conditional orthogonality $\mathbb{E}[\langle \nabla f(x_t), \zeta_t / \sqrt{\hat{v}_t +
\epsilon} \rangle] = 0$ ($1 \le t \le N$). -/
theorem integral_inner_xVirt_zeta_precond_eq_zero
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ∫ ω, ⟪gradient f (maXVirt t ω), adamPrecond (maZeta t ω) (maVHat t ω) ε⟫_ℝ ∂maP = 0 := by
  let Dom := (Finset.range (t - 1) → Ξ_g × Ξ_q) × Ξ_g
  let W : (Finset.range (t - 1) → Ξ_g × Ξ_q) → Ξ_g → EuclideanSpace ℝ (Fin d) := fun h ξ_g ↦
    adamPrecond (gradient f (microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t h))
      (microAdamVHatStep C Q gradOracle β₁ β₂ ε η θ₁ t h ξ_g) ε
  have hW_meas : StronglyMeasurable (Function.uncurry W) := by
    have hx : Measurable (fun p : Dom ↦
        gradient f (microAdamXVirtPre C Q gradOracle μ_g μ_q β₁ β₂ ε η θ₁ t p.1)) :=
      hf.hasLipschitzGrad.continuous_grad.measurable.comp
        ((stronglyMeasurable_microAdamXVirtPre hC.1 hQ.2.1.measurable hGrad.2.1 t).measurable.comp
          measurable_fst)
    exact ((measurable_adamPrecond (ε := ε)).comp (hx.prodMk
      (stronglyMeasurable_uncurry_microAdamVHatStep
        hC.1 hQ.2.1.measurable hGrad.2.1 t).measurable)).stronglyMeasurable
  have hW_bdd : ∀ h ξ_g,
      ‖W h ξ_g‖ ≤ (G + max L 0 * (η * constC1 β₁ q ω_q * G / Real.sqrt ε)) / Real.sqrt ε :=
    fun h ξ_g ↦ (norm_adamPrecond_le (microAdamVHatStep_nonneg hβ₂0 hβ₂1 t h ξ_g) hε).trans
      (div_le_div_of_nonneg_right (norm_gradient_microAdamXVirtPre_le hC hQ hf.2.2.2 hGrad
        hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω ht1 htN h) (Real.sqrt_nonneg ε))
  have horth := integral_inner_step_zeta_eq_zero hC hQ hGrad ht1 htN
    (norm_microAdamError_le hC hQ hGrad hqω (htN.trans (Nat.le_succ N))) W hW_meas hW_bdd
  have heq : ∀ ω, ⟪gradient f (maXVirt t ω), adamPrecond (maZeta t ω) (maVHat t ω) ε⟫_ℝ =
      ⟪W ((Finset.range (t - 1)).restrict ω) (ω (t - 1)).1, maZeta t ω⟫_ℝ := fun ω ↦ by
    rw [inner_adamPrecond_symm]; dsimp only [W]
    rw [← microAdamXVirt_eq_prefix, ← microAdamVHat_eq_step ht1]
  simp_rw [heq]; exact horth
/-- Orthogonality-sharpened bound
$\mathbb{E}[\|g_t + \zeta_t\|^2] \le \mathbb{E}[\|\nabla f(\theta_t)\|^2] + \sigma^2 + C_2^2 G^2$
($1 \le t \le N$). -/
theorem integral_norm_grad_add_zeta_sq_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ)
    (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ∫ ω, ‖maGrad t ω + maZeta t ω‖ ^ 2 ∂maP ≤
      ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP + σ ^ 2 + constC2 q ω_q ^ 2 * G ^ 2 := by
  let W : (Finset.range (t - 1) → Ξ_g × Ξ_q) → Ξ_g → EuclideanSpace ℝ (Fin d) := fun h ξ_g ↦
    gradOracle t ξ_g (microAdamCorePrefix C Q gradOracle β₁ β₂ ε η θ₁ (t - 1) h).1
  have hW_meas : StronglyMeasurable (Function.uncurry W) := ((hGrad.2.1 t).comp
    (measurable_snd.prodMk (((measurable_microAdamCorePrefix hC.1 hQ.2.1.measurable hGrad.2.1
      (t - 1)).fst).comp measurable_fst))).stronglyMeasurable
  have hW_bdd : ∀ h ξ_g, ‖W h ξ_g‖ ≤ G := fun h ξ_g ↦ by
    let ω₀ := microAdamExtendPrefix (t - 1)
      (ξ_g, Classical.choice (Measure.nonempty_of_neZero μ_q)) h
    have hrest : (Finset.range (t - 1)).restrict ω₀ = h := by
      funext ⟨k, hk⟩; simp [ω₀, microAdamExtendPrefix_def, Finset.mem_range.mp hk]
    have hgeq : maGrad t ω₀ = W h ξ_g := by
      rw [microAdamGrad_of_pos ht1, microAdamTheta_def, microAdamCore_eq_prefix, hrest]
      simp [W, ω₀, microAdamExtendPrefix_def]
    rw [← hgeq]; exact hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω₀
  have horth := integral_inner_step_zeta_eq_zero hC hQ hGrad ht1 htN
    (norm_microAdamError_le hC hQ hGrad hqω (htN.trans (Nat.le_succ N))) W hW_meas hW_bdd
  have hW_eq : ∀ ω, W ((Finset.range (t - 1)).restrict ω) (ω (t - 1)).1 = maGrad t ω := fun _ ↦ by
    rw [microAdamGrad_of_pos ht1, microAdamTheta_def, microAdamCore_eq_prefix]
  simp_rw [hW_eq] at horth
  have hmg := measurable_microAdamGrad (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁)
    hC.1 hQ.2.1.measurable hGrad.2.1 t
  have hmz := measurable_microAdamZeta (β₁ := β₁) (β₂ := β₂) (ε := ε) (η := η) (θ₁ := θ₁)
    hC.1 hQ.2.1.measurable hGrad.2.1 t
  have hint_g := integrable_norm_microAdamGrad_sq (μ_q := μ_q) hC.1 hQ.2.1.measurable hGrad htN
  have hint_z : Integrable (fun ω ↦ ‖maZeta t ω‖ ^ 2) maP := Integrable.of_bound
    ((continuous_norm.measurable.comp hmz).pow_const 2).stronglyMeasurable.aestronglyMeasurable
    ((constC2 q ω_q * G) ^ 2) (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_microAdamZeta_le hC hQ hGrad hqω htN ω) 2)
  have hint_in : Integrable (fun ω ↦ ⟪maGrad t ω, maZeta t ω⟫_ℝ) maP :=
    Integrable.of_bound (hmg.stronglyMeasurable.inner hmz.stronglyMeasurable).aestronglyMeasurable
      (G * (constC2 q ω_q * G)) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
          (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω)
          (norm_microAdamZeta_le hC hQ hGrad hqω htN ω) (norm_nonneg _) hGrad.1))
  have hexp : ∀ ω, ‖maGrad t ω + maZeta t ω‖ ^ 2 =
      (‖maGrad t ω‖ ^ 2 + ‖maZeta t ω‖ ^ 2) + 2 * ⟪maGrad t ω, maZeta t ω⟫_ℝ := fun ω ↦ by
    linarith [norm_add_sq_real (maGrad t ω) (maZeta t ω)]
  have h12 : Integrable (fun ω ↦ ‖maGrad t ω‖ ^ 2 + ‖maZeta t ω‖ ^ 2) maP := hint_g.add hint_z
  have h3 : Integrable (fun ω ↦ 2 * ⟪maGrad t ω, maZeta t ω⟫_ℝ) maP := hint_in.const_mul 2
  have hid : ∫ ω, ‖maGrad t ω + maZeta t ω‖ ^ 2 ∂maP =
      ∫ ω, ‖maGrad t ω‖ ^ 2 ∂maP + ∫ ω, ‖maZeta t ω‖ ^ 2 ∂maP := by
    simp_rw [hexp]; rw [integral_add h12 h3, integral_add hint_g hint_z, integral_const_mul, horth,
      mul_zero, add_zero]
  have hz_le : ∫ ω, ‖maZeta t ω‖ ^ 2 ∂maP ≤ constC2 q ω_q ^ 2 * G ^ 2 :=
    (integral_mono hint_z (integrable_const _) fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (norm_microAdamZeta_le hC hQ hGrad hqω htN ω) 2).trans_eq
      (by simp [integral_const, mul_pow])
  linarith [integral_norm_grad_sq_le hC.1 hQ.2.1.measurable hf.2.2.2 hGrad hVar ht1 htN]
/-- One-step expected smoothness descent inequality on the virtual iterate $x_t$ ($1 \le t \le N$),
incorporating conditional orthogonality of $\zeta_t$ and diagonal preconditioner differences. -/
theorem integral_f_xVirt_succ_sub_le
    (hC : IsContractiveGradCompressor C q) (hQ : IsUnbiasedErrorCompressor Q μ_q ω_q)
    (hf : IsSmoothLowerBounded f fStar L)
    (hGrad : IsUnbiasedBoundedGradOn C Q gradOracle μ_g f β₁ β₂ ε η θ₁ N G)
    (hVar : HasBoundedGradVarianceOn C Q gradOracle μ_g μ_q f β₁ β₂ ε η θ₁ N σ)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (hε : 0 < ε) (hη : 0 ≤ η) (hqω : qOmega q ω_q < 1) {t : ℕ} (ht1 : 1 ≤ t) (htN : t ≤ N) :
    ∫ ω, f (maXVirt (t + 1) ω) ∂maP - ∫ ω, f (maXVirt t ω) ∂maP ≤
      -η * ∫ ω, ⟪gradient f (maXVirt t ω),
          adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ ∂maP +
        (η * constC1 β₁ q ω_q * G ^ 2 +
          η ^ 2 * constC1 β₁ q ω_q ^ 2 * L * G ^ 2 / Real.sqrt ε) *
          ∫ ω, l1Norm (maDiag t ω) ∂maP +
        η ^ 2 * L / ε * ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP +
        η ^ 2 * L * (σ ^ 2 + constC2 q ω_q ^ 2 * G ^ 2) / ε +
        η ^ 2 * constC1 β₁ q ω_q ^ 2 * L * G ^ 2 * ∫ ω, ‖maDiag t ω‖ ^ 2 ∂maP := by
  have hC1_nn := constC1_nonneg_of_nonneg hβ₁0 hβ₁1 hC.2.1 hQ.1 hqω
  have hL_nn : 0 ≤ L := hf.1.le; have hG_nn : 0 ≤ G := hGrad.1
  let cD1 := η * constC1 β₁ q ω_q * G ^ 2 + η ^ 2 * constC1 β₁ q ω_q ^ 2 * L * G ^ 2 / Real.sqrt ε
  let cGZ := η ^ 2 * L / ε; let cD2 := η ^ 2 * constC1 β₁ q ω_q ^ 2 * L * G ^ 2
  have hpt : ∀ ω, f (maXVirt (t + 1) ω) - f (maXVirt t ω) ≤
      -η * ⟪gradient f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ +
      (-η * ⟪gradient f (maXVirt t ω), adamPrecond (maZeta t ω) (maVHat t ω) ε⟫_ℝ) +
      cD1 * l1Norm (maDiag t ω) + cGZ * ‖maGrad t ω + maZeta t ω‖ ^ 2 +
      cD2 * ‖maDiag t ω‖ ^ 2 := fun ω ↦ by
    let u := maBigE t ω + (β₁ / (1 - β₁)) • (maMPrime (t - 1) ω + maBigZ (t - 1) ω)
    let A := adamPrecond (maGrad t ω + maZeta t ω) (maVHat t ω) ε
    let B := vecMul (maDiag t ω) u
    have hstep : maXVirt (t + 1) ω - maXVirt t ω = η • B - η • A := by
      rw [microAdamXVirt_succ ht1 hβ₁1.ne ω]; ext i
      simp only [B, A, u, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vecMul_apply]; ring
    have hsm := hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq
      (maXVirt t ω) (maXVirt (t + 1) ω)
    have hu_le := norm_driftVec_le hC hQ hGrad hβ₁0 hβ₁1 hqω (htN.trans (Nat.le_succ N)) ω
    have hB_l1 : ‖B‖ ≤ constC1 β₁ q ω_q * G * l1Norm (maDiag t ω) :=
      (norm_vecMul_le_norm_mul_l1Norm (maDiag t ω) u).trans
        (mul_le_mul_of_nonneg_right hu_le (l1Norm_nonneg _))
    have hB_sq : ‖B‖ ^ 2 ≤ (constC1 β₁ q ω_q * G) ^ 2 * ‖maDiag t ω‖ ^ 2 :=
      (norm_vecMul_sq_le (maDiag t ω) u).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu_le 2) (sq_nonneg _))
    have hA_sq : ‖A‖ ^ 2 ≤ ‖maGrad t ω + maZeta t ω‖ ^ 2 / ε :=
      norm_adamPrecond_sq_le (microAdamVHat_nonneg hβ₂0 hβ₂1 t ω) hε
    have hin_split : ⟪gradient f (maXVirt t ω), maXVirt (t + 1) ω - maXVirt t ω⟫_ℝ =
        -η * ⟪gradient f (maXVirt t ω), adamPrecond (maGrad t ω) (maVHat t ω) ε⟫_ℝ +
        (-η * ⟪gradient f (maXVirt t ω), adamPrecond (maZeta t ω) (maVHat t ω) ε⟫_ℝ) +
        η * ⟪gradient f (maXVirt t ω), B⟫_ℝ := by
      rw [hstep, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        show A = adamPrecond (maGrad t ω) (maVHat t ω) ε +
          adamPrecond (maZeta t ω) (maVHat t ω) ε from adamPrecond_add _ _ _ _,
        inner_add_right]; ring
    have hin_B : η * ⟪gradient f (maXVirt t ω), B⟫_ℝ ≤ cD1 * l1Norm (maDiag t ω) := by
      have hcs := (real_inner_le_norm (gradient f (maXVirt t ω)) B).trans (mul_le_mul
        (norm_gradient_microAdamXVirt_le hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω ht1 htN ω)
        hB_l1 (norm_nonneg _) (by positivity))
      exact (mul_le_mul_of_nonneg_left hcs hη).trans_eq (by dsimp [cD1]; ring)
    have hdiff_sq : ‖maXVirt (t + 1) ω - maXVirt t ω‖ ^ 2 ≤
        2 * η ^ 2 * ‖A‖ ^ 2 + 2 * η ^ 2 * ‖B‖ ^ 2 := by
      rw [hstep, ← smul_sub, norm_smul, Real.norm_of_nonneg hη, mul_pow]
      have hba : ‖B - A‖ ^ 2 ≤ 2 * ‖A‖ ^ 2 + 2 * ‖B‖ ^ 2 := by
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le B A) 2, sq_nonneg (‖A‖ - ‖B‖)]
      nlinarith [sq_nonneg η]
    have hnorm_sq : L / 2 * ‖maXVirt (t + 1) ω - maXVirt t ω‖ ^ 2 ≤
        cGZ * ‖maGrad t ω + maZeta t ω‖ ^ 2 + cD2 * ‖maDiag t ω‖ ^ 2 :=
      ((mul_le_mul_of_nonneg_left hdiff_sq (by positivity)).trans
        ((by ring : L / 2 * (2 * η ^ 2 * ‖A‖ ^ 2 + 2 * η ^ 2 * ‖B‖ ^ 2) =
          η ^ 2 * L * ‖A‖ ^ 2 + η ^ 2 * L * ‖B‖ ^ 2).trans_le
          (add_le_add (mul_le_mul_of_nonneg_left hA_sq (by positivity))
            (mul_le_mul_of_nonneg_left hB_sq (by positivity))))).trans_eq
        (by dsimp [cGZ, cD2]; ring)
    linarith
  have hint_f1 := integrable_f_microAdamXVirt hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω
    (Nat.succ_le_succ htN)
  have hint_f0 := integrable_f_microAdamXVirt hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω
    (htN.trans (Nat.le_succ N))
  have hint_1 := (integrable_inner_xVirt_grad_precond hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hη hqω ht1 htN).const_mul (-η)
  have hint_2 := (integrable_inner_xVirt_zeta_precond hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hη hqω ht1 htN).const_mul (-η)
  have hint_3 : Integrable (fun ω ↦ cD1 * l1Norm (maDiag t ω)) maP :=
    (integrable_l1Norm_microAdamDiagDiff (β₁ := β₁) (η := η) (θ₁ := θ₁)
      hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t).const_mul cD1
  have hint_gz : Integrable (fun ω ↦ ‖maGrad t ω + maZeta t ω‖ ^ 2) maP := by
    have hm : Measurable (fun ω ↦ maGrad t ω + maZeta t ω) :=
      (measurable_microAdamGrad hC.1 hQ.2.1.measurable hGrad.2.1 t).add
        (measurable_microAdamZeta hC.1 hQ.2.1.measurable hGrad.2.1 t)
    refine Integrable.of_bound
      ((continuous_norm.measurable.comp hm).pow_const 2).stronglyMeasurable.aestronglyMeasurable
      ((G + constC2 q ω_q * G) ^ 2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans (add_le_add
      (hGrad.2.2.2 t (Finset.mem_Icc.mpr ⟨ht1, htN⟩) ω)
      (norm_microAdamZeta_le hC hQ hGrad hqω htN ω))) 2
  have hint_5 : Integrable (fun ω ↦ cD2 * ‖maDiag t ω‖ ^ 2) maP :=
    (integrable_norm_microAdamDiagDiff_sq (β₁ := β₁) (η := η) (θ₁ := θ₁)
      hC.1 hQ.2.1.measurable hGrad.2.1 hβ₂0 hβ₂1 hε t).const_mul cD2
  have hint_sub : Integrable (fun ω ↦ f (maXVirt (t + 1) ω) - f (maXVirt t ω)) maP :=
    hint_f1.sub hint_f0
  rw [← integral_sub hint_f1 hint_f0]
  have hsum := integral_le_of_le_sum5 hint_sub hint_1 hint_2 hint_3
    (hint_gz.const_mul cGZ) hint_5 hpt
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul,
    integral_inner_xVirt_zeta_precond_eq_zero hC hQ hf hGrad hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hη hqω ht1 htN,
    mul_zero, add_zero] at hsum
  have hgz_le := mul_le_mul_of_nonneg_left
    (integral_norm_grad_add_zeta_sq_le hC hQ hf hGrad hVar hqω ht1 htN)
    (by dsimp [cGZ]; positivity : 0 ≤ cGZ)
  dsimp only [cD1, cGZ, cD2] at hsum hgz_le
  linarith [show η ^ 2 * L / ε * (∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP + σ ^ 2 +
      constC2 q ω_q ^ 2 * G ^ 2) =
      η ^ 2 * L / ε * ∫ ω, ‖gradient f (maTheta t ω)‖ ^ 2 ∂maP +
        η ^ 2 * L * (σ ^ 2 + constC2 q ω_q ^ 2 * G ^ 2) / ε by ring]

end ExpectedDescent
end VirtualBounds
end SharedVirtual

end Papers.arxiv_2405_15593
