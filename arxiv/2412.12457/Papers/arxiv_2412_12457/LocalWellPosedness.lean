module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457v1, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2412_12457.Distributions
public import Papers.arxiv_2412_12457.LocalExistence

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# Distributional PDE, Weak Continuity, and Uniqueness for Quasiperiodic Benjamin-Ono

This module formalizes the next three parts of Section 4 of Aitzhan–Ambrose
(`arXiv:2412.12457v1`):

1. Distributional Benjamin–Ono equation in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ (`L1667`):
   `QPSobolev.toTemperedDistribution_derivOp`, `boVectorFieldDist`,
   `boVectorFieldDist_eq_toTemperedDistribution`, `isBOSolution_dist_integral_eq`, and
   `isBOSolution_dist_hasDerivWithinAt` valid for all $s > N/2 + 1$ (even when
   $N/2 + 1 < s \le N/2 + 3/2$, where $s - 2 \le (N - 1)/2$ and $H u_{xx}$ is defined via
   `TemperedDistribution.derivCLM ℂ` on $H u_x \in H^{s - 1}_{qp} \subset \mathcal{S}'$).
2. Weak continuity in $H^s_{qp}$ (`L1670–1701`): `WeaklyContinuousOn`, `rieszDualRep`,
   dual $H^{-m}_{qp}$ truncation `exists_dual_truncation`,
   `weaklyContinuousOn_of_tendstoUniformlyOn_lower`, and `weaklyContinuousOn_boSol`.
3. Uniqueness and $L^2$ stability (`L1704–1728`): `inner_toL2_sub_boVectorField_le`,
   `norm_toL2_sub_isBOSolution_le`, `eqOn_of_isBOSolution`, and `eval_eq_of_isBOSolution`.

## Source correspondence

Formalizes Section 4 distributional equation (`L1667`), Proposition `[Weak continuity in time]`
(`L1670–1701`), and Proposition `[Uniqueness]` (`L1704–1728`) of Aitzhan–Ambrose,
`arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

At `L1667`, the source text prints `$N/2 \geq s > N/2 - 1$` (a typo for $s - 2 > N/2 - 1$, and note
also that $(N - 1)/2 > N/2 - 1$, so $H^{s - 2}_{qp}$ fails to embed into
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$ by Proposition 4 when $s \le (N + 3)/2$). We resolve this
canonically by writing $H u_{xx} = \partial_x (H u_x)$ in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ via
`TemperedDistribution.derivCLM`, which is well-defined for all $s > N/2 + 1$ since
$s - 1 > N/2 > (N - 1)/2$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Distributions FourierTransform InnerProductSpace Real SchwartzMap Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Section 4 (`L1667`): Distributional Benjamin–Ono PDE in `𝓢'(ℝ, ℂ)` -/

section DistributionalPDE

private lemma spatialFourier_derivCLM (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    spatialFourier (SchwartzMap.derivCLM ℂ ℂ ψ) ξ =
      -(Complex.I * (ξ : ℂ)) * spatialFourier ψ ξ := by
  have hfun : (SchwartzMap.derivCLM ℂ ℂ ψ : ℝ → ℂ) = deriv (ψ : ℝ → ℂ) := rfl
  have hfourier : 𝓕 (SchwartzMap.derivCLM ℂ ℂ ψ : ℝ → ℂ) =
      fun x : ℝ ↦ (2 * (π : ℂ) * Complex.I * (x : ℂ)) • 𝓕 (ψ : ℝ → ℂ) x := by
    rw [hfun]
    exact Real.fourier_deriv ψ.integrable (fun x ↦ ψ.differentiableAt)
      (by simpa [← hfun] using (SchwartzMap.derivCLM ℂ ℂ ψ).integrable)
  rw [spatialFourier_eq_fourier, spatialFourier_eq_fourier, SchwartzMap.fourier_coe,
    SchwartzMap.fourier_coe, congrFun hfourier (-ξ / (2 * π)), smul_eq_mul]
  have hpi : (2 * π : ℂ) ≠ 0 := by
    have : (2 * π : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hcast : ((-ξ / (2 * π) : ℝ) : ℂ) = -(ξ : ℂ) / (2 * (π : ℂ)) := by push_cast; ring
  rw [hcast, show 2 * (π : ℂ) * Complex.I * (-(ξ : ℂ) / (2 * (π : ℂ))) =
    -(Complex.I * (ξ : ℂ)) from by field_simp [hpi]]

private lemma spatialFourier_neg_derivCLM (ψ : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    spatialFourier (-SchwartzMap.derivCLM ℂ ℂ ψ) ξ =
      (Complex.I * (ξ : ℂ)) * spatialFourier ψ ξ := by
  have hneg : (-SchwartzMap.derivCLM ℂ ℂ ψ) = (-1 : ℂ) • SchwartzMap.derivCLM ℂ ℂ ψ := by
    ext x; simp
  rw [hneg, spatialFourier_smul, spatialFourier_derivCLM]
  ring

/-- Tempered-distribution compatibility of spatial differentiation: for $r > (N - 1)/2$,
$f \in H^{r + 1}_{qp}$, and non-resonant $\alpha$, `(QPSobolev.derivOp α f).toTemperedDistribution`
equals `TemperedDistribution.derivCLM ℂ (f.toTemperedDistribution)`. -/
theorem QPSobolev.toTemperedDistribution_derivOp {N : ℕ} {r : ℝ} (hN : 1 ≤ N)
    (hr : ((N : ℝ) - 1) / 2 < r) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (f : QPSobolev N (r + 1)) (ψ : 𝓢(ℝ, ℂ)) :
    (QPSobolev.derivOp α f).toTemperedDistribution hN
        (by linarith : ((N : ℝ) - 1) / 2 < r + 1 - 1) hα ψ =
      TemperedDistribution.derivCLM ℂ (f.toTemperedDistribution hN (by linarith) hα) ψ := by
  rw [QPSobolev.toTemperedDistribution_apply, TemperedDistribution.derivCLM_apply_apply,
    QPSobolev.toTemperedDistribution_apply]
  refine tsum_congr fun k ↦ ?_
  rw [QPSobolev.derivOp_coeff, spatialFourier_neg_derivCLM]
  ring

/-- Evaluation of `QPSobolev.toTemperedDistribution hN hs hα · ψ` as a bounded `ℝ`-linear
functional `QPSobolev N s →L[ℝ] ℂ` for `(N - 1)/2 < s`. -/
def QPSobolev.toTemperedDistributionEvalCLM {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs : ((N : ℝ) - 1) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α) (ψ : 𝓢(ℝ, ℂ)) :
    QPSobolev N s →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.toTemperedDistribution hN hs hα ψ
      map_add' := fun f g ↦ by
        simp only [QPSobolev.toTemperedDistribution_apply]
        have hf := QPSobolev.summable_fourierPairing hN hs hα f ψ
        have hg := QPSobolev.summable_fourierPairing hN hs hα g ψ
        rw [← hf.tsum_add hg]
        exact tsum_congr fun k ↦ by rw [QPSobolev.add_coeff, add_mul]
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply, QPSobolev.toTemperedDistribution_apply, QPSobolev.smul_coeff,
          Complex.real_smul, mul_assoc, tsum_mul_left] }
    (Real.sqrt (∑' k : Fin N → ℤ,
      jpBracket k ^ (-2 * s) * ‖spatialFourier ψ (freqDot α k)‖ ^ 2))
    (fun f ↦ by
      change ‖f.toTemperedDistribution hN hs hα ψ‖ ≤ _ * ‖f‖
      rw [QPSobolev.toTemperedDistribution_apply, mul_comm]
      exact QPSobolev.norm_tsum_fourierPairing_le hN hs hα f ψ)

@[simp] lemma QPSobolev.toTemperedDistributionEvalCLM_apply {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs : ((N : ℝ) - 1) / 2 < s) {α : Fin N → ℝ} (hα : IsNonresonant α) (ψ : 𝓢(ℝ, ℂ))
    (f : QPSobolev N s) :
    QPSobolev.toTemperedDistributionEvalCLM hN hs hα ψ f =
      f.toTemperedDistribution hN hs hα ψ := by
  show QPSobolev.toTemperedDistributionEvalCLM hN hs hα ψ f = _
  simp [QPSobolev.toTemperedDistributionEvalCLM]

/-- Benjamin–Ono vector field $u u_x + \partial_x (H u_x)$ viewed in
$\mathcal{S}'(\mathbb{R}, \mathbb{C})$ for every $N \ge 1$, $s > N/2 + 1$, and non-resonant
$\alpha$, including $N/2 + 1 < s \le (N + 3)/2$. -/
def boVectorFieldDist {N : ℕ} {s : ℝ} (hN : 1 ≤ N) (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) : 𝓢'(ℝ, ℂ) :=
  (boNonlinear hs α u).toTemperedDistribution hN (by linarith) hα +
    TemperedDistribution.derivCLM ℂ
      ((QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).toTemperedDistribution
        hN (by linarith) hα)

lemma boVectorFieldDist_apply {N : ℕ} {s : ℝ} (hN : 1 ≤ N) (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) (ψ : 𝓢(ℝ, ℂ)) :
    boVectorFieldDist hN hs hα u ψ =
      (boNonlinear hs α u).toTemperedDistribution hN (by linarith) hα ψ +
        (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)).toTemperedDistribution
          hN (by linarith) hα (-SchwartzMap.derivCLM ℂ ℂ ψ) := by
  show boVectorFieldDist hN hs hα u ψ = _
  simp [boVectorFieldDist]

/-- Above the threshold $s - 2 > (N - 1)/2$, `boVectorFieldDist` coincides with the direct
embedding `(boVectorField hs α u).toTemperedDistribution`. -/
theorem boVectorFieldDist_eq_toTemperedDistribution {N : ℕ} {s : ℝ} (hN : 1 ≤ N)
    (hs_dist : ((N : ℝ) - 1) / 2 < s - 2) (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} (hα : IsNonresonant α) (u : QPSobolev N s) :
    boVectorFieldDist hN hs hα u =
      (boVectorField hs α u).toTemperedDistribution hN hs_dist hα := by
  ext ψ
  change boVectorFieldDist hN hs hα u ψ =
    (boVectorField hs α u).toTemperedDistribution hN hs_dist hα ψ
  rw [boVectorFieldDist_apply, QPSobolev.toTemperedDistribution_apply,
    QPSobolev.toTemperedDistribution_apply, QPSobolev.toTemperedDistribution_apply]
  have h1 := QPSobolev.summable_fourierPairing hN (by linarith : ((N : ℝ) - 1) / 2 < s - 1) hα
    (boNonlinear hs α u) ψ
  have h2 := QPSobolev.summable_fourierPairing hN (by linarith : ((N : ℝ) - 1) / 2 < s - 1) hα
    (QPSobolev.hilbertTransform α (QPSobolev.derivOp α u)) (-SchwartzMap.derivCLM ℂ ℂ ψ)
  rw [← h1.tsum_add h2]
  refine tsum_congr fun k ↦ ?_
  rw [spatialFourier_neg_derivCLM, boVectorField_def, QPSobolev.add_coeff, QPSobolev.castLE_coeff,
    boLinear_def, QPSobolev.hilbertTransform_coeff, QPSobolev.hilbertTransform_coeff,
    QPSobolev.deriv2Op_coeff, QPSobolev.derivOp_coeff]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -spatialFourier ψ (freqDot α k) * Complex.I *
    (Real.sign (freqDot α k) : ℂ) * (freqDot α k : ℂ) ^ 2 * u.coeff k * hI2

private lemma continuous_boNonlinear_aux {N : ℕ} {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) : Continuous (boNonlinear (N := N) hs α) := by
  have hs1 : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have heq : boNonlinear (N := N) hs α = fun u ↦
      (QPSobolev.mulCLM hs1 (QPSobolev.castLE (sub_le_self s zero_le_one) u))
        (QPSobolev.derivOp α u) := by
    ext u k; simp [boNonlinear_def]
  rw [heq]
  exact ((QPSobolev.mulCLM hs1).continuous.comp
    (QPSobolev.castLE (N := N) (sub_le_self s zero_le_one)).continuous).clm_apply
    (QPSobolev.derivOp α).continuous

private lemma continuousOn_castLE_middle {N : ℕ} (hN : 2 ≤ N) {s p : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) (hp : (N : ℝ) / 2 + 1 < p) (hps : p < s)
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ContinuousOn (fun τ ↦ QPSobolev.castLE hps.le (u τ)) (Icc 0 T) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hp_nn : 0 ≤ p := by linarith
  have hL2 : ContinuousOn (fun τ ↦ QPSobolev.toL2 (hp_nn.trans hps.le) (u τ)) (Icc 0 T) := by
    have hcomp := (QPSobolev.toL2 (N := N) (by linarith : 0 ≤ s - 2)).continuous.comp_continuousOn
      hu.continuousOn_sub_two
    exact hcomp.congr fun τ _ ↦ by ext k; simp
  exact continuousOn_castLE_of_bddAbove_of_continuousOn_toL2 hp_nn hps hu.bddAbove hL2

private lemma boVectorFieldDist_eq_evalCLM {N : ℕ} {s p : ℝ} (hN1 : 1 ≤ N)
    (hs : (N : ℝ) / 2 + 1 < s) (hp : (N : ℝ) / 2 + 1 < p) (hps : p < s)
    (hp1 : ((N : ℝ) - 1) / 2 < p - 1) {α : Fin N → ℝ} (hα : IsNonresonant α)
    (ψ : 𝓢(ℝ, ℂ)) (v : QPSobolev N s) :
    boVectorFieldDist hN1 hs hα v ψ =
      QPSobolev.toTemperedDistributionEvalCLM hN1 hp1 hα ψ
          (boNonlinear hp α (QPSobolev.castLE hps.le v)) +
        QPSobolev.toTemperedDistributionEvalCLM hN1 hp1 hα (-SchwartzMap.derivCLM ℂ ℂ ψ)
          (QPSobolev.hilbertTransform α (QPSobolev.derivOp α (QPSobolev.castLE hps.le v))) := by
  simp only [boVectorFieldDist_apply, QPSobolev.toTemperedDistributionEvalCLM_apply,
    QPSobolev.toTemperedDistribution_apply]
  congr 1
  · refine tsum_congr fun k ↦ ?_; simp [boNonlinear_def, QPSobolev.algebraMul_coeff]
  · refine tsum_congr fun k ↦ ?_; simp

/-- Continuity in time of the distributional vector field pairing
`τ ↦ boVectorFieldDist ... (u τ) ψ` on `[0, T]` for every `IsBOSolution` (`L1667`). -/
theorem continuousOn_boVectorFieldDist {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) (ψ : 𝓢(ℝ, ℂ)) :
    ContinuousOn (fun τ ↦ boVectorFieldDist (Nat.one_le_of_lt (by omega : 0 < N)) hs hα (u τ) ψ)
      (Icc 0 T) := by
  have hN1 : 1 ≤ N := by omega
  let p : ℝ := ((N : ℝ) / 2 + 1 + s) / 2
  have hp : (N : ℝ) / 2 + 1 < p := by dsimp only [p]; linarith
  have hps : p < s := by dsimp only [p]; linarith
  have hp1 : ((N : ℝ) - 1) / 2 < p - 1 := by linarith
  have hcont_p := continuousOn_castLE_middle hN hs hp hps hu
  let L₁ := QPSobolev.toTemperedDistributionEvalCLM hN1 hp1 hα ψ
  let L₂ := QPSobolev.toTemperedDistributionEvalCLM hN1 hp1 hα (-SchwartzMap.derivCLM ℂ ℂ ψ)
  have hcont₁ := L₁.continuous.comp_continuousOn
    ((continuous_boNonlinear_aux hp α).comp_continuousOn hcont_p)
  have hlin_cont : Continuous (fun v : QPSobolev N p ↦
      QPSobolev.hilbertTransform α (QPSobolev.derivOp α v)) :=
    (QPSobolev.hilbertTransform α).continuous.comp (QPSobolev.derivOp α).continuous
  have hcont₂ := L₂.continuous.comp_continuousOn (hlin_cont.comp_continuousOn hcont_p)
  refine (hcont₁.add hcont₂).congr fun τ _ ↦ ?_
  exact boVectorFieldDist_eq_evalCLM hN1 hs hp hps hp1 hα ψ (u τ)

/-- Distributional integral equation in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ (`L1667`): for
every $N \ge 2$, $s > N/2 + 1$, non-resonant $\alpha$, every `IsBOSolution` `u`, every
$t \in [0, T]$, and every Schwartz test function $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$\langle u(t), \psi \rangle = \langle u_0, \psi \rangle +
\int_0^t \langle u u_x + \partial_x(H u_x), \psi \rangle\, d\tau$. -/
theorem isBOSolution_dist_integral_eq {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) (ψ : 𝓢(ℝ, ℂ)) :
    (u t).toTemperedDistribution (Nat.one_le_of_lt (by omega : 0 < N)) (by linarith) hα ψ =
      u₀.toTemperedDistribution (Nat.one_le_of_lt (by omega : 0 < N)) (by linarith) hα ψ +
        ∫ τ in (0 : ℝ)..t,
          boVectorFieldDist (Nat.one_le_of_lt (by omega : 0 < N)) hs hα (u τ) ψ := by
  have hN1 : 1 ≤ N := by omega
  let p : ℝ := ((N : ℝ) / 2 + 1 + s) / 2
  have hp : (N : ℝ) / 2 + 1 < p := by dsimp only [p]; linarith
  have hps : p < s := by dsimp only [p]; linarith
  have hp1 : ((N : ℝ) - 1) / 2 < p - 1 := by linarith
  have hsub : Icc 0 t ⊆ Icc 0 T := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hcont_p := continuousOn_castLE_middle hN hs hp hps hu
  have hcont_nl := (continuous_boNonlinear_aux hp α).comp_continuousOn hcont_p
  have hlin_cont : Continuous (fun v : QPSobolev N p ↦
      QPSobolev.hilbertTransform α (QPSobolev.derivOp α v)) :=
    (QPSobolev.hilbertTransform α).continuous.comp (QPSobolev.derivOp α).continuous
  have hcont_lin := hlin_cont.comp_continuousOn hcont_p
  have hint_nl : IntervalIntegrable
      (fun τ ↦ boNonlinear hp α (QPSobolev.castLE hps.le (u τ))) volume 0 t :=
    (hcont_nl.mono hsub).intervalIntegrable_of_Icc ht.1
  have hint_lin : IntervalIntegrable (fun τ ↦
      QPSobolev.hilbertTransform α (QPSobolev.derivOp α (QPSobolev.castLE hps.le (u τ))))
      volume 0 t :=
    (hcont_lin.mono hsub).intervalIntegrable_of_Icc ht.1
  let W₁ : QPSobolev N (p - 1) :=
    ∫ τ in (0 : ℝ)..t, boNonlinear hp α (QPSobolev.castLE hps.le (u τ))
  let W₂ : QPSobolev N (p - 1) := ∫ τ in (0 : ℝ)..t,
    QPSobolev.hilbertTransform α (QPSobolev.derivOp α (QPSobolev.castLE hps.le (u τ)))
  let C₁ : QPSobolev N (p - 1) →L[ℝ] QPSobolev N (p - 2) :=
    QPSobolev.castLE (by linarith : p - 2 ≤ p - 1)
  let C₂ : QPSobolev N (p - 1) →L[ℝ] QPSobolev N (p - 2) :=
    (QPSobolev.castLE (by linarith : p - 2 ≤ p - 1 - 1)).comp (QPSobolev.derivOp α)
  have hint_C₁ : IntervalIntegrable
      (fun τ ↦ C₁ (boNonlinear hp α (QPSobolev.castLE hps.le (u τ)))) volume 0 t :=
    (C₁.continuous.comp_continuousOn (hcont_nl.mono hsub)).intervalIntegrable_of_Icc ht.1
  have hint_C₂ : IntervalIntegrable (fun τ ↦ C₂ (QPSobolev.hilbertTransform α
      (QPSobolev.derivOp α (QPSobolev.castLE hps.le (u τ))))) volume 0 t :=
    (C₂.continuous.comp_continuousOn (hcont_lin.mono hsub)).intervalIntegrable_of_Icc ht.1
  have hF_split : (fun τ ↦ boVectorField hp α (QPSobolev.castLE hps.le (u τ))) =
      fun τ ↦ C₁ (boNonlinear hp α (QPSobolev.castLE hps.le (u τ))) +
        C₂ (QPSobolev.hilbertTransform α
          (QPSobolev.derivOp α (QPSobolev.castLE hps.le (u τ)))) := by
    ext τ k
    simp only [boVectorField_def, QPSobolev.add_coeff, C₁, C₂, ContinuousLinearMap.comp_apply,
      QPSobolev.castLE_coeff, boLinear_def, QPSobolev.hilbertTransform_coeff,
      QPSobolev.deriv2Op_coeff, QPSobolev.derivOp_coeff]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination (Real.sign (freqDot α k) : ℂ) * (freqDot α k : ℂ) ^ 2 *
      (u τ).coeff k * Complex.I * hI2
  have hW_eq : QPSobolev.castLE (by linarith : p - 2 ≤ s) (u t - u₀) = C₁ W₁ + C₂ W₂ := by
    have hsub_u := sub_eq_iff_eq_add'.mpr (hu.integral_eq_lower hN hp hps ht)
    rw [← map_sub] at hsub_u
    rw [hsub_u, hF_split, intervalIntegral.integral_add hint_C₁ hint_C₂,
      C₁.intervalIntegral_comp_comm hint_nl, C₂.intervalIntegral_comp_comm hint_lin]
  let L₁ := QPSobolev.toTemperedDistributionEvalCLM hN1 hp1 hα ψ
  let L₂ := QPSobolev.toTemperedDistributionEvalCLM hN1 hp1 hα (-SchwartzMap.derivCLM ℂ ℂ ψ)
  have hL_sum : (u t).toTemperedDistribution hN1 (by linarith) hα ψ -
      u₀.toTemperedDistribution hN1 (by linarith) hα ψ = L₁ W₁ + L₂ W₂ := by
    have hcoeff : ∀ k : Fin N → ℤ, (u t - u₀).coeff k =
        W₁.coeff k + (Complex.I * (freqDot α k : ℂ)) * W₂.coeff k := fun k ↦ by
      have hk := congrArg (fun z : QPSobolev N (p - 2) ↦ z.coeff k) hW_eq
      simpa only [QPSobolev.castLE_coeff, QPSobolev.add_coeff, C₁, C₂,
        ContinuousLinearMap.comp_apply, QPSobolev.derivOp_coeff] using hk
    have h1 := QPSobolev.summable_fourierPairing hN1 hp1 hα W₁ ψ
    have h2 := QPSobolev.summable_fourierPairing hN1 hp1 hα W₂ (-SchwartzMap.derivCLM ℂ ℂ ψ)
    have hsub_t := QPSobolev.summable_fourierPairing hN1 (by linarith : ((N : ℝ) - 1) / 2 < s) hα
      (u t) ψ
    have hsub_0 := QPSobolev.summable_fourierPairing hN1 (by linarith : ((N : ℝ) - 1) / 2 < s) hα
      u₀ ψ
    rw [QPSobolev.toTemperedDistribution_apply, QPSobolev.toTemperedDistribution_apply,
      ← hsub_t.tsum_sub hsub_0]
    simp only [L₁, L₂, QPSobolev.toTemperedDistributionEvalCLM_apply,
      QPSobolev.toTemperedDistribution_apply]
    rw [← h1.tsum_add h2]
    refine tsum_congr fun k ↦ ?_
    rw [← sub_mul, ← QPSobolev.sub_coeff, hcoeff k, spatialFourier_neg_derivCLM]
    ring
  have hint_L₁ : IntervalIntegrable
      (fun τ ↦ L₁ (boNonlinear hp α (QPSobolev.castLE hps.le (u τ)))) volume 0 t :=
    (L₁.continuous.comp_continuousOn (hcont_nl.mono hsub)).intervalIntegrable_of_Icc ht.1
  have hint_L₂ : IntervalIntegrable (fun τ ↦ L₂ (QPSobolev.hilbertTransform α
      (QPSobolev.derivOp α (QPSobolev.castLE hps.le (u τ))))) volume 0 t :=
    (L₂.continuous.comp_continuousOn (hcont_lin.mono hsub)).intervalIntegrable_of_Icc ht.1
  have hRHS : L₁ W₁ + L₂ W₂ = ∫ τ in (0 : ℝ)..t, boVectorFieldDist hN1 hs hα (u τ) ψ := by
    rw [← L₁.intervalIntegral_comp_comm hint_nl, ← L₂.intervalIntegral_comp_comm hint_lin,
      ← intervalIntegral.integral_add hint_L₁ hint_L₂]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact (boVectorFieldDist_eq_evalCLM hN1 hs hp hps hp1 hα ψ (u τ)).symm
  rw [hRHS] at hL_sum
  exact eq_add_of_sub_eq' hL_sum

/-- Distributional time derivative in $\mathcal{S}'(\mathbb{R}, \mathbb{C})$ (`L1667`): for
every `IsBOSolution` `u`, $t \in [0, T]$, and $\psi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$,
$\frac{d}{dt}\langle u(t), \psi \rangle = \langle u u_x + \partial_x(H u_x), \psi \rangle$. -/
theorem isBOSolution_dist_hasDerivWithinAt {N : ℕ} (hN : 2 ≤ N) {s : ℝ}
    (hs : (N : ℝ) / 2 + 1 < s) {α : Fin N → ℝ} (hα : IsNonresonant α)
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Icc 0 T) (ψ : 𝓢(ℝ, ℂ)) :
    HasDerivWithinAt
      (fun τ ↦ (u τ).toTemperedDistribution (Nat.one_le_of_lt (by omega : 0 < N))
        (by linarith) hα ψ)
      (boVectorFieldDist (Nat.one_le_of_lt (by omega : 0 < N)) hs hα (u t) ψ) (Icc 0 T) t := by
  have hcont_F := continuousOn_boVectorFieldDist hN hs hα hu ψ
  have hint : IntervalIntegrable
      (fun τ ↦ boVectorFieldDist (Nat.one_le_of_lt (by omega : 0 < N)) hs hα (u τ) ψ)
      volume 0 t :=
    (hcont_F.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
  have : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hmeas : StronglyMeasurableAtFilter
      (fun τ ↦ boVectorFieldDist (Nat.one_le_of_lt (by omega : 0 < N)) hs hα (u τ) ψ)
      (𝓝[Icc 0 T] t) :=
    hcont_F.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t
  have hderiv := (intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T) hint hmeas
    (hcont_F.continuousWithinAt ht)).const_add
    (u₀.toTemperedDistribution (Nat.one_le_of_lt (by omega : 0 < N)) (by linarith) hα ψ)
  exact hderiv.congr (fun τ hτ ↦ isBOSolution_dist_integral_eq hN hs hα hu hτ ψ)
    (isBOSolution_dist_integral_eq hN hs hα hu ht ψ)

end DistributionalPDE

/-! ### Section 4 (`L1670–1701`): Weak Continuity in $H^s_{qp}$ -/

section WeakContinuity

/-- Weak continuity of a curve `u : ℝ → E` on `S : Set ℝ`: `t ↦ ℓ (u t)` is continuous on `S`
for every continuous real-linear functional `ℓ : E →L[ℝ] ℝ` (`C_w(S; E)`, `L1700`). -/
def WeaklyContinuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℝ → E) (S : Set ℝ) : Prop :=
  ∀ ℓ : E →L[ℝ] ℝ, ContinuousOn (fun t ↦ ℓ (u t)) S

lemma WeaklyContinuousOn.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {S₁ S₂ : Set ℝ} (hu : WeaklyContinuousOn u S₂) (hS : S₁ ⊆ S₂) :
    WeaklyContinuousOn u S₁ := fun ℓ ↦ (hu ℓ).mono hS

lemma ContinuousOn.weaklyContinuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {S : Set ℝ} (hu : ContinuousOn u S) : WeaklyContinuousOn u S :=
  fun ℓ ↦ ℓ.continuous.comp_continuousOn hu

/-- Riesz representative in `QPSobolev N s` of a continuous real-linear functional
`ℓ : QPSobolev N s →L[ℝ] ℝ`. -/
def rieszDualRep {N : ℕ} {s : ℝ} (ℓ : QPSobolev N s →L[ℝ] ℝ) : QPSobolev N s :=
  (InnerProductSpace.toDual ℝ (QPSobolev N s)).symm ℓ

lemma rieszDualRep_inner {N : ℕ} {s : ℝ} (ℓ : QPSobolev N s →L[ℝ] ℝ) (v : QPSobolev N s) :
    ⟪rieszDualRep ℓ, v⟫_ℝ = ℓ v := by
  show ⟪rieszDualRep ℓ, v⟫_ℝ = ℓ v
  simp [rieszDualRep]

/-- Dual truncation lemma (`L1684–1694`): for any `m ≤ s`, continuous functional
`ℓ : QPSobolev N s →L[ℝ] ℝ`, and `η > 0`, there exists a lower-regularity functional
`ℓtilde : QPSobolev N m →L[ℝ] ℝ` satisfying
`|ℓ v - ℓtilde (QPSobolev.castLE hms v)| ≤ η * ‖v‖` for all `v : QPSobolev N s`. -/
theorem exists_dual_truncation {N : ℕ} {s m : ℝ} (hms : m ≤ s)
    (ℓ : QPSobolev N s →L[ℝ] ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ ℓtilde : QPSobolev N m →L[ℝ] ℝ,
      ∀ v : QPSobolev N s, |ℓ v - ℓtilde (QPSobolev.castLE hms v)| ≤ η * ‖v‖ := by
  let g : QPSobolev N s := rieszDualRep ℓ
  obtain ⟨δ, hδ⟩ := Metric.tendsto_atTop.mp (QPSobolev.tendsto_dataReg_self g) η hη
  let C : ℝ := (1 + max δ 0 ^ 2) ^ (s - m)
  have hC : 0 ≤ C := Real.rpow_nonneg (by positivity) _
  let g_lift : QPSobolev N m :=
    QPSobolev.ofMultiplier
      (fun k ↦ if latticeNorm k ≤ δ then ((jpBracket k ^ (2 * (s - m)) : ℝ) : ℂ) else 0)
      C hC
      (fun k ↦ by simp only [latticeNorm_neg, jpBracket_neg]; split_ifs <;> simp)
      (fun k ↦ by
        split_ifs with hk
        · have hj_pos : 0 < jpBracket k := jpBracket_pos k
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hj_pos.le _),
            ← Real.rpow_add hj_pos,
            show jpBracket k ^ (m + 2 * (s - m)) = jpBracket k ^ (s - m) * jpBracket k ^ s from by
              rw [← Real.rpow_add hj_pos]; congr 1; ring]
          refine mul_le_mul_of_nonneg_right ?_ (jpBracket_rpow_pos k s).le
          have h2 : latticeNormSq k ≤ max δ 0 ^ 2 := by
            rw [← latticeNorm_sq]
            exact pow_le_pow_left₀ (latticeNorm_nonneg k) (hk.trans (le_max_left δ 0)) 2
          have h3 : jpBracket k ^ 2 ≤ (1 + max δ 0 ^ 2) ^ 2 := by
            rw [jpBracket_sq]; nlinarith [sq_nonneg (max δ 0 ^ 2)]
          exact Real.rpow_le_rpow hj_pos.le
            (nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa [sq] using h3))
            (sub_nonneg.mpr hms)
        · simp only [norm_zero, mul_zero]
          exact mul_nonneg hC (jpBracket_rpow_pos k s).le)
      g
  refine ⟨innerSL ℝ g_lift, fun v ↦ ?_⟩
  have hinner_eq : innerSL ℝ g_lift (QPSobolev.castLE hms v) = ⟪QPSobolev.dataReg δ g, v⟫_ℝ := by
    rw [innerSL_apply_apply, QPSobolev.inner_def, QPSobolev.inner_def]
    refine tsum_congr fun k ↦ ?_
    simp only [g_lift, QPSobolev.ofMultiplier_coeff, QPSobolev.castLE_coeff,
      QPSobolev.dataReg_coeff]
    split_ifs
    · have hreal : (((jpBracket k ^ (2 * (s - m)) : ℝ) : ℂ) * g.coeff k * star (v.coeff k)).re =
          jpBracket k ^ (2 * (s - m)) * (g.coeff k * star (v.coeff k)).re := by
        rw [mul_assoc, Complex.re_ofReal_mul]
      rw [hreal, ← mul_assoc, ← Real.rpow_add (jpBracket_pos k)]
      congr 2; ring
    · simp
  rw [← rieszDualRep_inner ℓ v, hinner_eq, ← inner_sub_left]
  refine (abs_real_inner_le_norm (g - QPSobolev.dataReg δ g) v).trans ?_
  rw [← dist_eq_norm, dist_comm]
  exact mul_le_mul_of_nonneg_right (hδ δ le_rfl).le (norm_nonneg v)

/-- Weak continuity from lower-regularity uniform approximation (`L1675–1700`): if
`u_i ∈ C(S; H^s_{qp})` is uniformly bounded in $H^s_{qp}$ and `castLE hms ∘ u_i` converges
uniformly on `S` to `castLE hms ∘ u` in $H^m_{qp}$ ($m \le s$), then `u` is weakly continuous on
`S` in $H^s_{qp}$. -/
theorem weaklyContinuousOn_of_tendstoUniformlyOn_lower {N : ℕ} {s m : ℝ} (hms : m ≤ s)
    {ι : Type*} {l : Filter ι} [NeBot l] {S : Set ℝ} {uₙ : ι → ℝ → QPSobolev N s}
    {u : ℝ → QPSobolev N s} {B : ℝ} (hB : 0 ≤ B)
    (hcont : ∀ i, ContinuousOn (uₙ i) S)
    (hbdd_n : ∀ᶠ i in l, ∀ t ∈ S, ‖uₙ i t‖ ≤ B)
    (hbdd : ∀ t ∈ S, ‖u t‖ ≤ B)
    (htend : TendstoUniformlyOn (fun i t ↦ QPSobolev.castLE hms (uₙ i t))
      (fun t ↦ QPSobolev.castLE hms (u t)) l S) :
    WeaklyContinuousOn u S := by
  intro ℓ
  refine Metric.continuousOn_iff.mpr fun t₀ ht₀ ε hε ↦ ?_
  let η : ℝ := ε / (12 * (B + 1))
  have hη : 0 < η := by positivity
  obtain ⟨ℓtilde, hℓtilde⟩ := exists_dual_truncation hms ℓ hη
  have h_unif_m := (Metric.tendstoUniformlyOn_iff.mp htend)
    (ε / (6 * (‖ℓtilde‖ + 1))) (by positivity)
  obtain ⟨i, hi_bd, hi_unif⟩ := (hbdd_n.and h_unif_m).exists
  have hcont_i : ContinuousOn (fun t ↦ ℓ (uₙ i t)) S := ℓ.continuous.comp_continuousOn (hcont i)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont_i t₀ ht₀ (ε / 3) (by positivity)
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have happrox : ∀ τ ∈ S, |ℓ (u τ) - ℓ (uₙ i τ)| ≤ ε / 3 := fun τ hτ ↦ by
    have ht1 := hℓtilde (u τ - uₙ i τ)
    have hnorm_sub : ‖u τ - uₙ i τ‖ ≤ 2 * B :=
      (norm_sub_le (u τ) (uₙ i τ)).trans (by linarith [hbdd τ hτ, hi_bd τ hτ])
    have hmid : |ℓtilde (QPSobolev.castLE hms (u τ - uₙ i τ))| ≤ ε / 6 := by
      have h1 := ℓtilde.le_opNorm (QPSobolev.castLE hms (u τ - uₙ i τ))
      have h2 := hi_unif τ hτ
      rw [Real.norm_eq_abs] at h1
      rw [map_sub, map_sub] at h1 ⊢
      rw [dist_eq_norm] at h2
      have hdiv : ‖ℓtilde‖ / (‖ℓtilde‖ + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hcalc : ‖ℓtilde‖ * (ε / (6 * (‖ℓtilde‖ + 1))) =
          (ε / 6) * (‖ℓtilde‖ / (‖ℓtilde‖ + 1)) := by
        have hne : ‖ℓtilde‖ + 1 ≠ 0 := by positivity
        field_simp [hne]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)).trans
        (hcalc ▸ mul_le_of_le_one_right (by positivity) hdiv))
    have herr : η * ‖u τ - uₙ i τ‖ ≤ ε / 6 := by
      have hBdiv : B / (B + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hcalc : η * (2 * B) = (ε / 6) * (B / (B + 1)) := by
        dsimp only [η]
        have hBne : B + 1 ≠ 0 := by positivity
        field_simp [hBne]; ring
      exact (mul_le_mul_of_nonneg_left hnorm_sub hη.le).trans
        (hcalc ▸ mul_le_of_le_one_right (by positivity) hBdiv)
    have htri : |ℓ (u τ - uₙ i τ)| ≤
        |ℓ (u τ - uₙ i τ) - ℓtilde (QPSobolev.castLE hms (u τ - uₙ i τ))| +
          |ℓtilde (QPSobolev.castLE hms (u τ - uₙ i τ))| := by
      simpa using abs_add_le
        (ℓ (u τ - uₙ i τ) - ℓtilde (QPSobolev.castLE hms (u τ - uₙ i τ)))
        (ℓtilde (QPSobolev.castLE hms (u τ - uₙ i τ)))
    rw [← map_sub]
    exact htri.trans (by linarith [ht1, hmid, herr])
  have hmid_dist : |ℓ (uₙ i t) - ℓ (uₙ i t₀)| < ε / 3 := by
    simpa [Real.dist_eq] using hδ t ht hdist
  have habs : |ℓ (u t) - ℓ (u t₀)| ≤
      |ℓ (u t) - ℓ (uₙ i t)| + |ℓ (uₙ i t) - ℓ (uₙ i t₀)| + |ℓ (uₙ i t₀) - ℓ (u t₀)| := by
    rw [show ℓ (u t) - ℓ (u t₀) =
      (ℓ (u t) - ℓ (uₙ i t)) + (ℓ (uₙ i t) - ℓ (uₙ i t₀)) + (ℓ (uₙ i t₀) - ℓ (u t₀)) by ring]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  rw [abs_sub_comm (ℓ (uₙ i t₀)) (ℓ (u t₀))] at habs
  rw [Real.dist_eq]
  linarith [happrox t ht, happrox t₀ ht₀, habs]

/-- Proposition `[Weak continuity in time]` (`L1670–1701`): `boSol hs α u₀` is weakly continuous
on `[0, uniformExistTime N s α ‖u₀‖]` in $H^s_{qp}$. -/
theorem weaklyContinuousOn_boSol {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) :
    WeaklyContinuousOn (boSol hs α u₀) (Icc 0 (uniformExistTime N s α ‖u₀‖)) := by
  let m : ℝ := ((N : ℝ) / 2 + 1 + s) / 2
  have hms : m ≤ s := by dsimp only [m]; linarith
  let B : ℝ := uniformHsBound s * ‖u₀‖
  have hB : 0 ≤ B := mul_nonneg (uniformHsBound_pos s).le (norm_nonneg _)
  have htend_s := tendstoUniformlyOn_boApprox hN hs α u₀
  have htend_m : TendstoUniformlyOn
      (fun δ t ↦ QPSobolev.castLE hms (boApprox hs α u₀ δ t))
      (fun t ↦ QPSobolev.castLE hms (boSol hs α u₀ t)) atTop
      (Icc 0 (uniformExistTime N s α ‖u₀‖)) := by
    rw [Metric.tendstoUniformlyOn_iff] at htend_s ⊢
    intro ε hε
    filter_upwards [htend_s ε hε] with δ hδ t ht
    rw [dist_eq_norm, ← map_sub]
    exact (QPSobolev.norm_castLE_le hms _).trans_lt (by simpa [dist_eq_norm] using hδ t ht)
  exact weaklyContinuousOn_of_tendstoUniformlyOn_lower hms hB
    (fun δ ↦ (isRegBOSolution_boApprox hs α u₀ δ).continuousOn)
    (Filter.Eventually.of_forall fun δ t ht ↦ norm_boApprox_le hs α u₀ δ ht)
    (norm_boSol_le hN hs α u₀) htend_m

theorem continuousOn_clm_of_weaklyContinuousOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {S : Set ℝ} (hu : WeaklyContinuousOn u S) (ℓ : E →L[ℝ] ℝ) :
    ContinuousOn (fun t ↦ ℓ (u t)) S := hu ℓ

theorem continuousOn_clm_boSol {N : ℕ} (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u₀ : QPSobolev N s) (ℓ : QPSobolev N s →L[ℝ] ℝ) :
    ContinuousOn (fun t ↦ ℓ (boSol hs α u₀ t)) (Icc 0 (uniformExistTime N s α ‖u₀‖)) :=
  weaklyContinuousOn_boSol hN hs α u₀ ℓ

end WeakContinuity

/-! ### Section 4 (`L1704–1728`): $L^2$ Stability and Uniqueness -/

section Uniqueness

variable {N : ℕ}

/-- Key $L^2$ difference inner product bound for uniqueness (`L1716–1718`): for $N \ge 2$ and
$s > N/2 + 1$,
$\langle u - v, F(u) - F(v) \rangle_{L^2_{qp}} \le \frac{3}{2} C_{N, s - 1} |\alpha|
\max(\|u\|_{H^s_{qp}}, \|v\|_{H^s_{qp}}) \|u - v\|_{L^2_{qp}}^2$. -/
theorem inner_toL2_sub_boVectorField_le (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    (α : Fin N → ℝ) (u v : QPSobolev N s) :
    ⟪QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)) (u - v),
        QPSobolev.toL2 (by
          have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith : 0 ≤ s - 2) (boVectorField hs α u - boVectorField hs α v)⟫_ℝ ≤
      (3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * max ‖u‖ ‖v‖ *
        ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (u - v)‖ ^ 2 := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs_alg : (N : ℝ) / 2 < s := lt_trans (lt_add_one _) hs
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt hs_alg
  have hs1 : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  have hs1_nn : 0 ≤ s - 1 := QPSobolev.nonneg_of_div_two_lt hs1
  have hs2_nn : 0 ≤ s - 2 := by linarith
  let w : QPSobolev N s := u - v
  let wL2 : QPSobolev N 0 := QPSobolev.toL2 hs_nn w
  have hlin0 : ⟪wL2, QPSobolev.toL2 hs2_nn (boLinear α u - boLinear α v)⟫_ℝ = 0 := by
    rw [QPSobolev.inner_def]
    have hzero : (fun k : Fin N → ℤ ↦ jpBracket k ^ (2 * (0 : ℝ)) *
        (wL2.coeff k * star ((QPSobolev.toL2 hs2_nn (boLinear α u - boLinear α v)).coeff k)).re) =
        fun _ ↦ 0 := funext fun k ↦ by
      simp only [wL2, w, QPSobolev.toL2_coeff, map_sub, QPSobolev.sub_coeff, boLinear_def,
        QPSobolev.hilbertTransform_coeff, QPSobolev.deriv2Op_coeff]
      have hprod : (u.coeff k - v.coeff k) * star (-Complex.I * (Real.sign (freqDot α k) : ℂ) *
          (-((freqDot α k : ℂ) ^ 2) * u.coeff k) -
          -Complex.I * (Real.sign (freqDot α k) : ℂ) *
          (-((freqDot α k : ℂ) ^ 2) * v.coeff k)) =
          Complex.I * ((-((Real.sign (freqDot α k) * freqDot α k ^ 2 : ℝ) : ℂ)) *
            ((u.coeff k - v.coeff k) * star (u.coeff k - v.coeff k))) := by
        simp only [map_sub, map_mul, map_neg, map_pow, Complex.star_def, Complex.conj_I,
          Complex.conj_ofReal]
        push_cast; ring
      have him : ((-((Real.sign (freqDot α k) * freqDot α k ^ 2 : ℝ) : ℂ)) *
          ((u.coeff k - v.coeff k) * star (u.coeff k - v.coeff k))).im = 0 := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
          Complex.ofReal_im]
      rw [hprod, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, him,
        neg_zero, mul_zero]
    rw [hzero, tsum_zero]
  have hnl_split :
      QPSobolev.toL2 hs2_nn (QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
          (boNonlinear hs α u - boNonlinear hs α v)) =
        QPSobolev.l1L2Mul hs1 (QPSobolev.derivOp α u) wL2 +
        QPSobolev.l1L2Mul hs1 (QPSobolev.castLE (by linarith : s - 1 ≤ s) v)
          (QPSobolev.toL2 (by norm_num : (0 : ℝ) ≤ 1 - 1)
            (QPSobolev.derivOp α (QPSobolev.castLE (by linarith : 1 ≤ s) w))) := by
    ext k
    simp only [QPSobolev.toL2_coeff, QPSobolev.castLE_coeff, QPSobolev.sub_coeff,
      QPSobolev.add_coeff, boNonlinear_def, QPSobolev.algebraMul_coeff, QPSobolev.l1L2Mul_coeff,
      QPSobolev.derivOp_coeff, wL2, w]
    have h1 := summable_conv_term
      (QPSobolev.castLE (sub_le_self s zero_le_one) u).coeff (QPSobolev.derivOp α u).coeff
      (QPSobolev.summable_norm_coeff hs1 _) (QPSobolev.summable_norm_sq_of_nonneg hs1_nn _) k
    have h2 := summable_conv_term
      (QPSobolev.castLE (sub_le_self s zero_le_one) v).coeff (QPSobolev.derivOp α v).coeff
      (QPSobolev.summable_norm_coeff hs1 _) (QPSobolev.summable_norm_sq_of_nonneg hs1_nn _) k
    have h4 := summable_conv_term
      (QPSobolev.castLE (by linarith : s - 1 ≤ s) v).coeff
      (QPSobolev.toL2 (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (QPSobolev.derivOp α (QPSobolev.castLE (by linarith : 1 ≤ s) w))).coeff
      (QPSobolev.summable_norm_coeff hs1 _) (QPSobolev.summable_norm_sq_of_nonneg le_rfl _) k
    have hswap : (∑' j : Fin N → ℤ,
        (QPSobolev.derivOp α u).coeff j * wL2.coeff (k - j)) =
        ∑' j : Fin N → ℤ, wL2.coeff j * (QPSobolev.derivOp α u).coeff (k - j) := by
      rw [← (Equiv.subLeft k).tsum_eq]
      refine tsum_congr fun j ↦ ?_
      change (QPSobolev.derivOp α u).coeff (k - j) * wL2.coeff (k - (k - j)) = _
      rw [sub_sub_cancel, mul_comm]
    have h5 := summable_conv_term wL2.coeff (QPSobolev.derivOp α u).coeff
      (by simpa [wL2] using QPSobolev.summable_norm_coeff hs_alg w)
      (QPSobolev.summable_norm_sq_of_nonneg hs1_nn _) k
    simp only [QPSobolev.castLE_coeff, QPSobolev.toL2_coeff, QPSobolev.derivOp_coeff,
      QPSobolev.sub_coeff, wL2, w] at h1 h2 h4 h5 hswap
    rw [← h1.tsum_sub h2, hswap, ← h5.tsum_add h4]
    exact tsum_congr fun j ↦ by ring
  have hI_bd : ⟪wL2, QPSobolev.l1L2Mul hs1 (QPSobolev.castLE (by linarith : s - 1 ≤ s) v)
      (QPSobolev.toL2 (by norm_num : (0 : ℝ) ≤ 1 - 1)
        (QPSobolev.derivOp α (QPSobolev.castLE (by linarith : 1 ≤ s) w)))⟫_ℝ ≤
      (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * ‖v‖ * ‖wL2‖ ^ 2 := by
    let v' : QPSobolev N ((s - 1) + 1) := QPSobolev.castLE (by linarith : s - 1 + 1 ≤ s) v
    let w1 : QPSobolev N 1 := QPSobolev.castLE (by linarith : 1 ≤ s) w
    have hts_eq : (⟪QPSobolev.l1L2Mul hs1 (QPSobolev.castLE (by linarith : s - 1 ≤ s - 1 + 1) v')
          (QPSobolev.toL2 (by norm_num : (0 : ℝ) ≤ 1 - 1) (QPSobolev.derivOp α w1)),
          QPSobolev.toL2 zero_le_one w1⟫_ℝ : ℂ) =
        -(1 / 2 : ℂ) * (⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
            (QPSobolev.derivOp α v') (QPSobolev.toL2 zero_le_one w1),
          QPSobolev.toL2 zero_le_one w1⟫_ℝ : ℂ) := by
      rw [← QPSobolev.tsum_coeff_mul_neg_zero, ← QPSobolev.tsum_coeff_mul_neg_zero]
      exact QPSobolev.tsum_mul_derivOp_eq hs1 α v' w1
    have hreal : ⟪wL2, QPSobolev.l1L2Mul hs1 (QPSobolev.castLE (by linarith : s - 1 ≤ s) v)
          (QPSobolev.toL2 (by norm_num : (0 : ℝ) ≤ 1 - 1) (QPSobolev.derivOp α w1))⟫_ℝ =
        -(1 / 2 : ℝ) * ⟪QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
            (QPSobolev.derivOp α v') wL2, wL2⟫_ℝ := by
      apply Complex.ofReal_injective
      have hL : wL2 = QPSobolev.toL2 zero_le_one w1 := by ext k; simp [wL2, w1]
      have hcast : QPSobolev.castLE (by linarith : s - 1 ≤ s) v =
          QPSobolev.castLE (by linarith : s - 1 ≤ s - 1 + 1) v' := by ext k; simp [v']
      rw [hL, hcast, real_inner_comm]
      push_cast; exact hts_eq
    rw [hreal]
    have hcs := abs_real_inner_le_norm
      (QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1) (QPSobolev.derivOp α v') wL2)
      wL2
    have hmul := QPSobolev.norm_l1L2Mul_le
      (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1) (QPSobolev.derivOp α v') wL2
    rw [show sobolevConst N (s - 1 + 1 - 1) = sobolevConst N (s - 1) by congr 1; ring] at hmul
    have hdv : ‖QPSobolev.derivOp α v'‖ ≤ freqNorm α * ‖v‖ :=
      (QPSobolev.norm_derivOp_le α v').trans
        (mul_le_mul_of_nonneg_left (QPSobolev.norm_castLE_le _ v) (freqNorm_nonneg α))
    have hnorm : ‖QPSobolev.l1L2Mul (by linarith : (N : ℝ) / 2 < s - 1 + 1 - 1)
        (QPSobolev.derivOp α v') wL2‖ ≤ sobolevConst N (s - 1) * freqNorm α * ‖v‖ * ‖wL2‖ :=
      hmul.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdv (sobolevConst_nonneg N (s - 1))) (norm_nonneg wL2)).trans_eq
        (by ring))
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hnorm
      (norm_nonneg _))) (by norm_num)).trans_eq (by ring)
  have hII_bd : ⟪wL2, QPSobolev.l1L2Mul hs1 (QPSobolev.derivOp α u) wL2⟫_ℝ ≤
      sobolevConst N (s - 1) * freqNorm α * ‖u‖ * ‖wL2‖ ^ 2 := by
    have hnorm := (QPSobolev.norm_l1L2Mul_le hs1 (QPSobolev.derivOp α u) wL2).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (QPSobolev.norm_derivOp_le α u) (sobolevConst_nonneg N (s - 1)))
        (norm_nonneg wL2))
    exact (real_inner_le_norm wL2 _).trans
      ((mul_le_mul_of_nonneg_left hnorm (norm_nonneg wL2)).trans_eq (by ring))
  have hF_split : QPSobolev.toL2 hs2_nn (boVectorField hs α u - boVectorField hs α v) =
      QPSobolev.toL2 hs2_nn (QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
          (boNonlinear hs α u - boNonlinear hs α v)) +
        QPSobolev.toL2 hs2_nn (boLinear α u - boLinear α v) := by
    rw [boVectorField_def, boVectorField_def, ← map_add]
    congr 1; rw [map_sub]; abel
  rw [hF_split, inner_add_right, hlin0, add_zero, hnl_split, inner_add_right]
  have hsc : 0 ≤ sobolevConst N (s - 1) * freqNorm α * ‖wL2‖ ^ 2 :=
    mul_nonneg (mul_nonneg (sobolevConst_nonneg N (s - 1)) (freqNorm_nonneg α)) (sq_nonneg _)
  have hle1 : sobolevConst N (s - 1) * freqNorm α * ‖u‖ * ‖wL2‖ ^ 2 ≤
      sobolevConst N (s - 1) * freqNorm α * max ‖u‖ ‖v‖ * ‖wL2‖ ^ 2 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right (le_max_left ‖u‖ ‖v‖) hsc
  have hle2 : (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * ‖v‖ * ‖wL2‖ ^ 2 ≤
      (1 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * max ‖u‖ ‖v‖ * ‖wL2‖ ^ 2 := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right (le_max_right ‖u‖ ‖v‖)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hsc)
  linarith [hII_bd, hI_bd, hle1, hle2]

/-- $L^2_{qp}$ stability estimate for any two `IsBOSolution`s on `[0, T]` (`L1716–1724`). -/
theorem norm_toL2_sub_isBOSolution_le (hN : 2 ≤ N) {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s)
    {α : Fin N → ℝ} {u₀ v₀ : QPSobolev N s} {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) (hv : IsBOSolution hs α v₀ T v)
    {B : ℝ} (hBu : ∀ t ∈ Icc 0 T, ‖u t‖ ≤ B) (hBv : ∀ t ∈ Icc 0 T, ‖v t‖ ≤ B) :
    ∀ t ∈ Icc 0 T,
      ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (u t - v t)‖ ≤
        ‖QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs))
          (u₀ - v₀)‖ *
          Real.exp ((3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B * t) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hs_nn : 0 ≤ s := QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)
  let L : QPSobolev N (s - 2) →L[ℝ] QPSobolev N 0 := QPSobolev.toL2 (by linarith : 0 ≤ s - 2)
  let wL2 : ℝ → QPSobolev N 0 := fun t ↦ QPSobolev.toL2 hs_nn (u t - v t)
  let wL2' : ℝ → QPSobolev N 0 := fun t ↦ L (boVectorField hs α (u t) - boVectorField hs α (v t))
  have hw_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt wL2 (wL2' t) (Icc 0 T) t := fun t ht ↦ by
    have hcomp := L.hasFDerivAt.comp_hasDerivWithinAt t
      ((hu.hasDerivWithinAt ht).sub (hv.hasDerivWithinAt ht))
    have hfun : (L ∘ ((fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ)) -
          fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (v τ))) = wL2 := by
      ext τ k; simp [L, wL2]
    rwa [hfun] at hcomp
  have hcoeff0 : 0 ≤ (3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α :=
    mul_nonneg (mul_nonneg (by norm_num) (sobolevConst_nonneg N (s - 1))) (freqNorm_nonneg α)
  have hinner : ∀ t ∈ Icc 0 T,
      ⟪wL2 t, wL2' t⟫_ℝ ≤
        ((3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B) * ‖wL2 t‖ ^ 2 + 0 * ‖wL2 t‖ := by
    intro t ht
    rw [zero_mul, add_zero]
    have hbd := inner_toL2_sub_boVectorField_le hN hs α (u t) (v t)
    have hmax : max ‖u t‖ ‖v t‖ ≤ B := max_le (hBu t ht) (hBv t ht)
    have hfac := mul_nonneg hcoeff0 (sq_nonneg ‖wL2 t‖)
    have h1 : (3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * max ‖u t‖ ‖v t‖ *
        ‖wL2 t‖ ^ 2 =
        max ‖u t‖ ‖v t‖ * ((3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * ‖wL2 t‖ ^ 2) := by
      ring
    have h2 : B * ((3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * ‖wL2 t‖ ^ 2) =
        ((3 / 2 : ℝ) * sobolevConst N (s - 1) * freqNorm α * B) * ‖wL2 t‖ ^ 2 := by ring
    exact hbd.trans (h1 ▸ (mul_le_mul_of_nonneg_right hmax hfac).trans_eq h2)
  have hK := mul_nonneg hcoeff0 ((norm_nonneg (u 0)).trans (hBu 0 ⟨le_rfl, hT⟩))
  intro t ht
  simpa [wL2, hu.init, hv.init] using norm_le_add_mul_exp_of_inner_le hK le_rfl hw_deriv hinner t ht

/-- Proposition `[Uniqueness]` (`L1704–1728`): for $N \ge 2$ and $s > N/2 + 1$, any two
`IsBOSolution`s with the same initial datum $u_0$ agree identically in $H^s_{qp}$ on $[0, T]$. -/
theorem eqOn_of_isBOSolution (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u v : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) (hv : IsBOSolution hs α u₀ T v) : EqOn u v (Icc 0 T) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨Bu, hBu⟩ := hu.bddAbove
    obtain ⟨Bv, hBv⟩ := hv.bddAbove
    have hst := norm_toL2_sub_isBOSolution_le hN hs hT hu hv
      (fun t ht ↦ (hBu ⟨t, ht, rfl⟩).trans (le_max_left Bu Bv))
      (fun t ht ↦ (hBv ⟨t, ht, rfl⟩).trans (le_max_right Bu Bv))
    intro t ht
    have h0 := hst t ht
    rw [sub_self, map_zero, norm_zero, zero_mul] at h0
    have hs_nn := QPSobolev.nonneg_of_div_two_lt (lt_trans (lt_add_one _) hs)
    have hnorm0 : ‖QPSobolev.toL2 hs_nn (u t - v t)‖ = 0 := le_antisymm h0 (norm_nonneg _)
    have heq0 : QPSobolev.castLE hs_nn (u t - v t) = QPSobolev.castLE hs_nn 0 := by
      ext k
      have hk := congrArg (fun z : QPSobolev N 0 ↦ z.coeff k) (norm_eq_zero.mp hnorm0)
      simpa [QPSobolev.toL2_coeff, QPSobolev.castLE_coeff] using hk
    exact sub_eq_zero.mp (QPSobolev.castLE_injective hs_nn heq0)
  · intro t ht; exfalso; linarith [ht.1, ht.2]

/-- Pointwise spatial uniqueness (`L1725–1727`): any two `IsBOSolution`s starting from $u_0$
agree everywhere in space and time on $[0, T] \times \mathbb{R}$. -/
theorem eval_eq_of_isBOSolution (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} {u v : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) (hv : IsBOSolution hs α u₀ T v)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) : (u t).eval α x = (v t).eval α x := by
  rw [eqOn_of_isBOSolution hN hu hv ht]

theorem eqOn_boSol_of_isBOSolution (hN : 2 ≤ N) {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s}
    {α : Fin N → ℝ} {u₀ : QPSobolev N s} {T : ℝ} (hT : T ≤ uniformExistTime N s α ‖u₀‖)
    {u : ℝ → QPSobolev N s} (hu : IsBOSolution hs α u₀ T u) :
    EqOn u (boSol hs α u₀) (Icc 0 T) :=
  eqOn_of_isBOSolution hN hu ((isBOSolution_boSol hN hs α u₀).mono hT)

end Uniqueness

end Papers.arxiv_2412_12457

end
