module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe-André Luneau,
   "Conservative Surrogate Models for Optimization with the Active Subspace Method",
   arXiv:2403.15678 (v1), https://arxiv.org/abs/2403.15678
   (DOI: 10.1080/0305215X.2025.2453542). Original paper copyright (c) 2024
   Philippe-André Luneau, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in
   Lean 4; no endorsement by the original author is implied.
   See README.md. -/
public import Papers.arxiv_2403_15678.Bisection
public import Papers.arxiv_2403_15678.ChernoffBootstrap
public import Papers.arxiv_2403_15678.ConservativeCalibration

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# CASM Sample Reuse, Bisection Calibration, and Synthetic Quadratic Constraint Benchmark

Population Chernoff conservativeness bridges, reused-sample margin shifts, unsaturated strict
monotonicity and bisection root calibration for $\psi(\beta)$, and unconditional instantiation on
the two-dimensional synthetic quadratic constraint $G(x) = (x_1 + 2 x_2)^2 + x_1 - x_2 - 3$ over
$[-1, 1]^2$ from Sections 3.2–3.4 and 4.1 of `arXiv:2403.15678v1`, formalized in Lean under
standard Lean axioms.

## Main declarations

* `ActiveSubspace.one_sub_centeredChernoffPop_signedMargin_le_conservativenessProb`.
* `ActiveSubspace.reusedMarginSample`,
  `ActiveSubspace.reusedMarginSample_eq_zero_add_mul_gprBiasGain`,
  `ActiveSubspace.empiricalPosProb_reusedMarginSample_mono`,
  `ActiveSubspace.bootstrapPosProb_reusedMarginSample_mono`,
  `ActiveSubspace.empiricalPosProb_reusedMarginSample_eq_one_of_large_bias`,
  `ActiveSubspace.bootstrapPosProb_reusedMarginSample_eq_one_of_large_bias`.
* `ActiveSubspace.strictMonoOn_conservativenessProb_Ioo`,
  `ActiveSubspace.exists_tendsto_bisectionIter_conservativenessProb`,
  `ActiveSubspace.existsUnique_tendsto_bisectionIter_conservativenessProb`,
  `ActiveSubspace.exists_nat_abs_conservativenessProb_sub_le`.
* `ActiveSubspace.luneauSynDomain`, `ActiveSubspace.luneauSynDensity`,
  `ActiveSubspace.luneauSynConstraint`, `ActiveSubspace.gradCovMatrix_luneauSynConstraint`,
  `ActiveSubspace.gradCovMatrix_luneauSynConstraint_eigenvalues`,
  `ActiveSubspace.luneauSynConstraint_slice_ncard_le_two_and_volume_zero`,
  `ActiveSubspace.luneauSynConstraint_casm_full_instantiation`.

## Source correspondence

* Sections 3.2–3.4 (`\label{eq:approxMoment}`, `\label{algo:casm}`, `\label{algo:casmsamp}`,
  `draft.tex:369-454`):
  `ActiveSubspace.one_sub_centeredChernoffPop_signedMargin_le_conservativenessProb`,
  `ActiveSubspace.reusedMarginSample`,
  `ActiveSubspace.reusedMarginSample_eq_zero_add_mul_gprBiasGain`,
  `ActiveSubspace.empiricalPosProb_reusedMarginSample_mono`,
  `ActiveSubspace.bootstrapPosProb_reusedMarginSample_mono`,
  `ActiveSubspace.strictMonoOn_conservativenessProb_Ioo`,
  `ActiveSubspace.exists_tendsto_bisectionIter_conservativenessProb`,
  `ActiveSubspace.existsUnique_tendsto_bisectionIter_conservativenessProb`,
  `ActiveSubspace.exists_nat_abs_conservativenessProb_sub_le`.
* Section 4.1 (`draft.tex:464-497`): `ActiveSubspace.luneauSynDomain`,
  `ActiveSubspace.luneauSynDensity`, `ActiveSubspace.luneauSynConstraint`,
  `ActiveSubspace.gradCovMatrix_luneauSynConstraint`,
  `ActiveSubspace.gradCovMatrix_luneauSynConstraint_eigenvalues`,
  `ActiveSubspace.luneauSynConstraint_slice_ncard_le_two_and_volume_zero`,
  `ActiveSubspace.luneauSynConstraint_casm_full_instantiation`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Matrix Real Topology ENNReal

namespace Papers.arxiv_2403_15678

namespace ActiveSubspace
private theorem integrable_of_integral_eq_one {D : ℕ} {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_int : ∫ x, ρ x = 1) : Integrable ρ volume := by by_contra hni; linarith [integral_undef hni]
private theorem rhoMeasure_eq_zero_of_forall_rho_eq_zero {D : ℕ}
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_meas : AEMeasurable ρ volume)
    {S : Set (EuclideanSpace ℝ (Fin D))} (hS : ∀ x ∈ S, ρ x = 0) : (rhoMeasure ρ) S = 0 := by
  let g : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (ρ x)
  have hnull : NullMeasurableSet {x | g x = 0} volume :=
    hρ_meas.ennreal_ofReal.nullMeasurable (measurableSet_singleton 0)
  have hz : (rhoMeasure ρ) {x | g x = 0} = 0 := by
    rw [rhoMeasure_def, withDensity_apply₀ _ hnull,
      lintegral_congr_ae ((ae_restrict_mem₀ hnull).mono fun _ hx ↦ hx)]; simp
  exact measure_mono_null (fun x hx ↦ by simp [g, hS x hx]) hz
private theorem measureReal_eq_one_of_compl_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {S : Set Ω} (hcompl : P Sᶜ = 0) : P.real S = 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ P S := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P (S ∪ Sᶜ) := by rw [Set.union_compl_self]
      _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
      _ = P S := by rw [hcompl, add_zero]
  simp [Measure.real, le_antisymm ((measure_mono (Set.subset_univ S)).trans_eq measure_univ) h1]
private theorem nonempty_of_integral_rho_eq_one {D : ℕ} {X : Set (EuclideanSpace ℝ (Fin D))}
    {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_int : ∫ x, ρ x = 1) (hρ_supp : ∀ x ∉ X, ρ x = 0) :
    X.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hρ0 : ρ = 0 := funext fun x ↦ hρ_supp x (by simp [hemp])
  rw [hρ0, Pi.zero_def, integral_zero] at hρ_int; norm_num at hρ_int

/-! ### 4. CASM Chernoff Bridge, Reused Margin Samples, and Bisection Calibration -/

section CASMChernoffAndSampleReuse

variable {α : Type*} {d D s B K : ℕ}
/-- **Population centered Chernoff underestimation of `ActiveSubspace.conservativenessProb`** on
bounded $X$: when $\rho$ is a probability density supported in $X$, $f$ is continuous on
$\overline{X}$, each $y \mapsto k(y, y_{\mathrm{tr}, i})$ is continuous, and
$\varepsilon \le \mathbb{E}_{\mu_\rho}[S^{(\beta)}]$, all positive exponential tilt rates are
integrable and $1 - \chi_{\mathrm{pop}}(\varepsilon) \le \psi(\beta)$. -/
theorem one_sub_centeredChernoffPop_signedMargin_le_conservativenessProb (hd : d ≤ D)
    (W : Matrix (Fin D) (Fin D) ℝ) {X : Set (EuclideanSpace ℝ (Fin D))}
    (hX : Bornology.IsBounded X) {ρ : EuclideanSpace ℝ (Fin D) → ℝ} (hρ_nonneg : ∀ x, 0 ≤ ρ x)
    (hρ_int : ∫ x, ρ x = 1) (hρ_supp : ∀ x ∉ X, ρ x = 0)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {σ : ℝ}
    (hk : ∀ i : Fin s, Continuous (fun y ↦ k y (yTr i))) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContinuousOn f (closure X)) {β ε : ℝ}
    (hε : ε ≤ ∫ x, signedMargin hd W k yTr σ fTr f β x ∂(rhoMeasure ρ)) :
    1 - Chernoff.centeredChernoffPop (signedMargin hd W k yTr σ fTr f β)
        (rhoMeasure ρ) ε ≤ conservativenessProb hd W ρ k yTr σ fTr f β := by
  let P : Measure (EuclideanSpace ℝ (Fin D)) := rhoMeasure ρ
  let S : EuclideanSpace ℝ (Fin D) → ℝ := signedMargin hd W k yTr σ fTr f β
  have hρ_integrable : Integrable ρ volume := integrable_of_integral_eq_one hρ_int
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_rhoMeasure hρ_nonneg hρ_int
  have hae_mem : ∀ᵐ x ∂P, x ∈ closure X := ae_iff.mpr
    (rhoMeasure_eq_zero_of_forall_rho_eq_zero hρ_integrable.aemeasurable
      fun x hx ↦ hρ_supp x fun hxX ↦ hx (subset_closure hxX))
  have hS_cont : ContinuousOn S (closure X) := by
    rw [show S = fun x ↦ biasedGprMean k yTr σ fTr β (activeProj hd W x) - f x from
      funext fun x ↦ signedMargin_def hd W k yTr σ fTr f β x]
    exact (((continuous_biasedGprMean hk σ fTr β).comp
      (activeProj hd W).continuous).continuousOn).sub hf
  have hS_aem : AEMeasurable S P := by
    rw [← Measure.restrict_eq_self_of_ae_mem hae_mem]
    exact (hS_cont.aestronglyMeasurable isClosed_closure.measurableSet).aemeasurable
  let dev : EuclideanSpace ℝ (Fin D) → ℝ := fun x ↦ |S x - ∫ x', S x' ∂P|
  obtain ⟨x₀, _, hx₀_max⟩ := hX.isCompact_closure.exists_isMaxOn
    (nonempty_of_integral_rho_eq_one hρ_int hρ_supp).closure
    (continuous_abs.comp_continuousOn (hS_cont.sub continuousOn_const))
  have hrates : Chernoff.integrablePosRates dev P = Set.Ioi 0 :=
    Chernoff.integrablePosRates_eq_Ioi_of_mem_Icc
      (continuous_abs.measurable.comp_aemeasurable (hS_aem.sub_const _))
      (hae_mem.mono fun x hx ↦ ⟨abs_nonneg _, hx₀_max hx⟩)
  rw [conservativenessProb_def]
  exact Chernoff.one_sub_centeredChernoffPop_le_measureReal_pos hS_aem hε
    (hrates.symm ▸ Set.nonempty_Ioi)
/-- Tabulated signed-margin sample $s_j^{(\beta)} = \mu^{(\beta)}(y_j) - f_{\mathrm{tab}, j}$. -/
noncomputable def reusedMarginSample (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ) (fTr : Fin s → ℝ)
    (ySample : Fin K → α) (fTab : Fin K → ℝ) (β : ℝ) (j : Fin K) : ℝ :=
  biasedGprMean k yTr σ fTr β (ySample j) - fTab j

@[grind =] theorem reusedMarginSample_def (k : α → α → ℝ) (yTr : Fin s → α) (σ : ℝ)
    (fTr : Fin s → ℝ) (ySample : Fin K → α) (fTab : Fin K → ℝ) (β : ℝ) (j : Fin K) :
    reusedMarginSample k yTr σ fTr ySample fTab β j =
      biasedGprMean k yTr σ fTr β (ySample j) - fTab j := rfl
/-- **Affine bias update of `ActiveSubspace.reusedMarginSample`**:
$s_j^{(\beta)} = s_j^{(0)} + \beta V(y_j)$, requiring zero new evaluations of $f$. -/
theorem reusedMarginSample_eq_zero_add_mul_gprBiasGain (k : α → α → ℝ) (yTr : Fin s → α)
    (σ : ℝ) (fTr : Fin s → ℝ) (ySample : Fin K → α) (fTab : Fin K → ℝ) (β : ℝ) (j : Fin K) :
    reusedMarginSample k yTr σ fTr ySample fTab β j =
      reusedMarginSample k yTr σ fTr ySample fTab 0 j + β * gprBiasGain k yTr σ (ySample j) := by
  rw [reusedMarginSample_def, reusedMarginSample_def, biasedGprMean_zero,
    biasedGprMean_eq_add_mul_gprBiasGain]; ring
/-- Monotonicity of `Chernoff.empiricalPosProb` on reused margin samples in $\beta$. -/
theorem empiricalPosProb_reusedMarginSample_mono {k : α → α → ℝ} {yTr : Fin s → α} {σ : ℝ}
    (hpos : HasNonnegPrecisionRowSums k yTr σ) {ySample : Fin K → α}
    (hk : ∀ (j : Fin K) (i : Fin s), 0 ≤ k (ySample j) (yTr i))
    (fTr : Fin s → ℝ) (fTab : Fin K → ℝ) :
    Monotone (fun β ↦
      Chernoff.empiricalPosProb (reusedMarginSample k yTr σ fTr ySample fTab β)) := by
  intro β₁ β₂ hβ; dsimp only
  rw [Chernoff.empiricalPosProb_def, Chernoff.empiricalPosProb_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity)
  have hgain : 0 ≤ gprBiasGain k yTr σ (ySample j) := gprBiasGain_nonneg hpos (hk j)
  have hle : reusedMarginSample k yTr σ fTr ySample fTab β₁ j ≤
      reusedMarginSample k yTr σ fTr ySample fTab β₂ j := by
    rw [reusedMarginSample_eq_zero_add_mul_gprBiasGain k yTr σ fTr ySample fTab β₁ j,
      reusedMarginSample_eq_zero_add_mul_gprBiasGain k yTr σ fTr ySample fTab β₂ j]; nlinarith
  split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans_le hle) h2
  · norm_num
  · exact le_rfl
/-- Monotonicity of `Chernoff.bootstrapPosProb` on resampled reused margin samples. -/
theorem bootstrapPosProb_reusedMarginSample_mono {k : α → α → ℝ} {yTr : Fin s → α} {σ : ℝ}
    (hpos : HasNonnegPrecisionRowSums k yTr σ) {ySample : Fin K → α}
    (hk : ∀ (j : Fin K) (i : Fin s), 0 ≤ k (ySample j) (yTr i))
    (fTr : Fin s → ℝ) (fTab : Fin K → ℝ) (idx : Fin B → Fin K → Fin K) :
    Monotone (fun β ↦ Chernoff.bootstrapPosProb
      (fun b m ↦ reusedMarginSample k yTr σ fTr ySample fTab β (idx b m))) := by
  intro β₁ β₂ hβ; dsimp only
  rw [Chernoff.bootstrapPosProb_def, Chernoff.bootstrapPosProb_def]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ ?_) (by positivity)
  exact empiricalPosProb_reusedMarginSample_mono hpos (fun m i ↦ hk (idx b m) i)
    fTr (fun m ↦ fTab (idx b m)) hβ
/-- Large-bias saturation of `Chernoff.empiricalPosProb` on reused margin samples for
`ActiveSubspace.squaredExpKernel` ($s, K \ge 1$, $\theta \ge 0$, $\sigma \ne 0$). -/
theorem empiricalPosProb_reusedMarginSample_eq_one_of_large_bias [NeZero s] [NeZero K]
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0)
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) (fTr : Fin s → ℝ)
    (ySample : Fin K → EuclideanSpace ℝ (Fin d)) (fTab : Fin K → ℝ) :
    ∃ β₀ : ℝ, ∀ β > β₀,
      (∀ j : Fin K, 0 < reusedMarginSample (squaredExpKernel θ) yTr σ fTr ySample fTab β j) ∧
      Chernoff.empiricalPosProb
        (reusedMarginSample (squaredExpKernel θ) yTr σ fTr ySample fTab β) = 1 := by
  have huniv : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty
  let c : ℝ := Finset.univ.inf' huniv
    fun j : Fin K ↦ gprBiasGain (squaredExpKernel θ) yTr σ (ySample j)
  have hc_pos : 0 < c := (Finset.lt_inf'_iff huniv).mpr fun j _ ↦
    gprBiasGain_squaredExpKernel_pos hθ hσ hpos (ySample j)
  let M : ℝ := max 0 (Finset.univ.sup' huniv
    fun j : Fin K ↦ -reusedMarginSample (squaredExpKernel θ) yTr σ fTr ySample fTab 0 j)
  refine ⟨M / c, fun β hβ ↦ ?_⟩
  have hβ_pos : 0 < β := (div_nonneg (le_max_left _ _) hc_pos.le).trans_lt hβ
  have hMc : M < β * c := (div_lt_iff₀ hc_pos).mp hβ
  have hpt : ∀ j : Fin K,
      0 < reusedMarginSample (squaredExpKernel θ) yTr σ fTr ySample fTab β j := fun j ↦ by
    have h0_le : -reusedMarginSample (squaredExpKernel θ) yTr σ fTr ySample fTab 0 j ≤ M :=
      (Finset.le_sup' (fun m : Fin K ↦
        -reusedMarginSample (squaredExpKernel θ) yTr σ fTr ySample fTab 0 m)
        (Finset.mem_univ j)).trans (le_max_right _ _)
    have hgain := mul_le_mul_of_nonneg_left
      (show c ≤ gprBiasGain (squaredExpKernel θ) yTr σ (ySample j) from
        Finset.inf'_le _ (Finset.mem_univ j)) hβ_pos.le
    rw [reusedMarginSample_eq_zero_add_mul_gprBiasGain]; linarith
  exact ⟨hpt, Chernoff.empiricalPosProb_eq_one_of_forall_pos hpt⟩
/-- Large-bias saturation of `Chernoff.bootstrapPosProb` on resampled reused margin
samples for `ActiveSubspace.squaredExpKernel` ($s, B, K \ge 1$, $\theta \ge 0$, $\sigma \ne 0$). -/
theorem bootstrapPosProb_reusedMarginSample_eq_one_of_large_bias [NeZero s] [NeZero B] [NeZero K]
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0)
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) (fTr : Fin s → ℝ)
    (ySample : Fin K → EuclideanSpace ℝ (Fin d)) (fTab : Fin K → ℝ)
    (idx : Fin B → Fin K → Fin K) :
    ∃ β₀ : ℝ, ∀ β > β₀, Chernoff.bootstrapPosProb
      (fun b m ↦ reusedMarginSample (squaredExpKernel θ) yTr σ fTr ySample fTab β (idx b m)) =
        1 := by
  obtain ⟨β₀, hβ₀⟩ := empiricalPosProb_reusedMarginSample_eq_one_of_large_bias hθ hσ hpos
    fTr ySample fTab
  refine ⟨β₀, fun β hβ ↦ ?_⟩
  have hBne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne B)
  rw [Chernoff.bootstrapPosProb_def]
  have heach : ∀ b : Fin B, Chernoff.empiricalPosProb
      (fun m ↦ reusedMarginSample (squaredExpKernel θ) yTr σ fTr ySample fTab β (idx b m)) = 1 :=
    fun b ↦ Chernoff.empiricalPosProb_eq_one_of_forall_pos fun m ↦ (hβ₀ β hβ).1 (idx b m)
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hBne]

end CASMChernoffAndSampleReuse

section BisectionConservativeness

variable {d D s : ℕ} (hd : d ≤ D)
/-- **Strict monotonicity of `ActiveSubspace.conservativenessProb` on the unsaturated locus**
$\{\beta \mid \psi(\beta) \in (0, 1)\}$ when $\rho > 0$ on an open bounded preconnected set $U$,
$\rho = 0$ almost everywhere outside $U$, and $f$ is continuous on $U$. -/
theorem strictMonoOn_conservativenessProb_Ioo [NeZero s] (W : Matrix (Fin D) (Fin D) ℝ)
    {U : Set (EuclideanSpace ℝ (Fin D))} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x = 1) (hρ_pos : ∀ x ∈ U, 0 < ρ x)
    (hρ_out : ∀ᵐ x ∂volume, x ∉ U → ρ x = 0)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0)
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : ContinuousOn f U) :
    StrictMonoOn (conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f)
      {β : ℝ | conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f β ∈ Set.Ioo 0 1} := by
  let P : Measure (EuclideanSpace ℝ (Fin D)) := rhoMeasure ρ
  have hρ_integrable : Integrable ρ volume := integrable_of_integral_eq_one hρ_int
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_rhoMeasure hρ_nonneg hρ_int
  have hPUc : P Uᶜ = 0 := by
    dsimp only [P]; rw [rhoMeasure_def, withDensity_apply _ hU_open.isClosed_compl.measurableSet]
    have hae : (fun x ↦ ENNReal.ofReal (ρ x)) =ᵐ[volume.restrict Uᶜ] 0 := by
      filter_upwards [ae_restrict_of_ae hρ_out,
        ae_restrict_mem hU_open.isClosed_compl.measurableSet] with x hx hxUc
      simp [hx hxUc]
    rw [lintegral_congr_ae hae]; simp
  obtain ⟨c, hc_pos, hc_le⟩ :=
    exists_pos_le_gprBiasGain_squaredExpKernel_on_isBounded hd W hU_bdd hθ hσ hpos
  rintro β₁ ⟨hψ₁_pos, _⟩ β₂ ⟨_, hψ₂_lt⟩ hβ
  let S₁ := signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β₁
  let S₂ := signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β₂
  have hS_cont : ∀ β : ℝ, ContinuousOn
      (signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β) U := fun β ↦ by
    rw [show signedMargin hd W (squaredExpKernel θ) yTr σ fTr f β =
        fun x ↦ biasedGprMean (squaredExpKernel θ) yTr σ fTr β (activeProj hd W x) - f x from
      funext fun x ↦ signedMargin_def _ _ _ _ _ _ _ _ x]
    exact (((continuous_biasedGprMean_squaredExpKernel θ yTr σ fTr β).comp
      (activeProj hd W).continuous).continuousOn).sub hf
  let Δ : ℝ := (β₂ - β₁) * c
  have hΔ_pos : 0 < Δ := mul_pos (sub_pos.mpr hβ) hc_pos
  have hdiff_ge : ∀ x ∈ U, Δ ≤ S₂ x - S₁ x := fun x hx ↦ by
    have h1 := signedMargin_eq_zero_add_mul_gprBiasGain hd W (squaredExpKernel θ) yTr σ fTr f β₁ x
    have h2 := signedMargin_eq_zero_add_mul_gprBiasGain hd W (squaredExpKernel θ) yTr σ fTr f β₂ x
    have h3 := mul_le_mul_of_nonneg_left (hc_le x hx) (sub_pos.mpr hβ).le
    dsimp only [S₁, S₂, Δ] at *; linarith
  have hex_pos : ∃ xp ∈ U, 0 < S₁ xp := by
    by_contra hnone; push Not at hnone
    have hsub : {x | 0 < S₁ x} ⊆ Uᶜ := fun x (hx : 0 < S₁ x) hxU ↦ not_lt.mpr (hnone x hxU) hx
    have h0 : P.real {x | 0 < S₁ x} = 0 := by simp [Measure.real, measure_mono_null hsub hPUc]
    rw [conservativenessProb_def] at hψ₁_pos; linarith
  have hex_nonpos : ∃ xm ∈ U, S₂ xm ≤ 0 := by
    by_contra hnone; push Not at hnone
    have hsub : {x | 0 < S₂ x}ᶜ ⊆ Uᶜ := fun x hx hxU ↦ hx (hnone x hxU)
    have h1 : P.real {x | 0 < S₂ x} = 1 :=
      measureReal_eq_one_of_compl_eq_zero P (measure_mono_null hsub hPUc)
    rw [conservativenessProb_def] at hψ₂_lt; linarith
  obtain ⟨xp, hxpU, hxp_pos⟩ := hex_pos; obtain ⟨xm, hxmU, hxm_le⟩ := hex_nonpos
  have hS₂_pos : 0 < S₂ xp := by linarith [hdiff_ge xp hxpU]
  let yVal : ℝ := min (Δ / 2) (S₂ xp / 2)
  have hyVal_pos : 0 < yVal := lt_min (half_pos hΔ_pos) (half_pos hS₂_pos)
  obtain ⟨x₁, hx₁U, hx₁_eq⟩ : yVal ∈ S₂ '' U :=
    (hU_conn.image S₂ (hS_cont β₂)).ordConnected.out ⟨xm, hxmU, rfl⟩ ⟨xp, hxpU, rfl⟩
      ⟨hxm_le.trans hyVal_pos.le, (min_le_right _ _).trans (by linarith)⟩
  have hx₁_S₁ : S₁ x₁ < 0 := by
    have hle := min_le_left (Δ / 2) (S₂ xp / 2); linarith [hdiff_ge x₁ hx₁U]
  let A₁ : Set (EuclideanSpace ℝ (Fin D)) := {x ∈ U | 0 < S₁ x}
  let O : Set (EuclideanSpace ℝ (Fin D)) := {x ∈ U | S₁ x < 0 ∧ 0 < S₂ x}
  have hO_open : IsOpen O := by
    rw [isOpen_iff_mem_nhds]; rintro x ⟨hxU, hx1, hx2⟩
    have hnhds : 𝓝[U] x = 𝓝 x := nhdsWithin_eq_nhds.mpr (hU_open.mem_nhds hxU)
    exact Filter.inter_mem (hU_open.mem_nhds hxU) (Filter.inter_mem
      (hnhds ▸ hS_cont β₁ x hxU (isOpen_Iio.mem_nhds hx1))
      (hnhds ▸ hS_cont β₂ x hxU (isOpen_Ioi.mem_nhds hx2)))
  have hPO_pos : 0 < P O := by
    have hvol_pos : 0 < volume O :=
      hO_open.measure_pos volume ⟨x₁, hx₁U, hx₁_S₁, hx₁_eq ▸ hyVal_pos⟩
    rw [pos_iff_ne_zero]; intro hzero; dsimp only [P] at hzero
    rw [rhoMeasure_def, withDensity_apply _ hO_open.measurableSet] at hzero
    have hae0 :=
      (lintegral_eq_zero_iff' hρ_integrable.aemeasurable.ennreal_ofReal.restrict).mp hzero
    have hfalse : ∀ᵐ x ∂volume.restrict O, False := by
      filter_upwards [hae0, ae_restrict_mem hO_open.measurableSet] with x hx0 hxO
      exact (ENNReal.ofReal_pos.mpr (hρ_pos x hxO.1)).ne' hx0
    have hvol_zero : volume O = 0 := by rw [ae_iff] at hfalse; simpa using hfalse
    exact hvol_pos.ne' hvol_zero
  have hPO_real : 0 < P.real O := ENNReal.toReal_pos hPO_pos.ne' (measure_ne_top P O)
  have hPA₁_eq : P.real A₁ = P.real {x | 0 < S₁ x} := by
    have hle1 : P A₁ ≤ P {x | 0 < S₁ x} := measure_mono fun _ hx ↦ hx.2
    have hle2 : P {x | 0 < S₁ x} ≤ P A₁ := by
      calc P {x | 0 < S₁ x} ≤ P (A₁ ∪ Uᶜ) := measure_mono fun x (hx : 0 < S₁ x) ↦
            (Classical.em (x ∈ U)).imp (fun hxU ↦ ⟨hxU, hx⟩) id
        _ ≤ P A₁ + P Uᶜ := measure_union_le A₁ Uᶜ
        _ = P A₁ := by rw [hPUc, add_zero]
    simp [Measure.real, le_antisymm hle1 hle2]
  have hdisj : Disjoint A₁ O := Set.disjoint_left.mpr fun _ hxA hxO ↦ by linarith [hxA.2, hxO.2.1]
  have hunion_le : P.real (A₁ ∪ O) ≤ P.real {x | 0 < S₂ x} := by
    refine measureReal_mono (fun x hx ↦ ?_) (measure_ne_top P _)
    rcases hx with ⟨hxU, hx1⟩ | ⟨_, _, hx2⟩
    · change 0 < S₂ x; linarith [hdiff_ge x hxU]
    · exact hx2
  rw [measureReal_union hdisj hO_open.measurableSet, hPA₁_eq] at hunion_le
  rw [conservativenessProb_def, conservativenessProb_def]; linarith
/-- **Geometric bisection convergence for `ActiveSubspace.conservativenessProb`** on $[0, \beta_m]$
when $\psi(0) \le \tau \le \psi(\beta_m)$. -/
theorem exists_tendsto_bisectionIter_conservativenessProb {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ}
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Measurable f)
    (hslice : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c : ℝ, volume {z : EuclideanSpace ℝ (Fin (D - d)) | f (reconstruct hd W y z) = c} = 0)
    {τ βm : ℝ} (hβm : 0 ≤ βm)
    (hτ0 : conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f 0 ≤ τ)
    (hτβm : τ ≤ conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f βm) :
    let ψ := conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f
    ∃ βStar ∈ Set.Icc 0 βm, ψ βStar = τ ∧
      Tendsto (fun n ↦ Bisection.bisectionMid
        (Bisection.bisectionIter ψ τ βm n)) atTop (𝓝 βStar) ∧
      ∀ n, |Bisection.bisectionMid
        (Bisection.bisectionIter ψ τ βm n) - βStar| ≤ βm / 2 ^ (n + 1) :=
  Bisection.exists_tendsto_bisectionIter_of_monotoneOn_continuousOn hβm
    ((conservativenessProb_mono hd W hρ_nonneg hρ_int hpos
      (fun y i ↦ (squaredExpKernel_pos θ y (yTr i)).le) fTr f).monotoneOn _)
    ((continuous_conservativenessProb_of_slice_zero hd hW hρ_nonneg hρ_int
      (fun i ↦ continuous_squaredExpKernel_left θ (yTr i)) fTr hf hslice).continuousOn)
    hτ0 hτβm
/-- **Unique bisection root and geometric convergence for `ActiveSubspace.conservativenessProb`**
when $\tau \in (0, 1)$, $\psi(0) \le \tau \le \psi(\beta_m)$, and $\rho > 0$ on open bounded
preconnected $U$ with $\rho = 0$ almost everywhere outside $U$. -/
theorem existsUnique_tendsto_bisectionIter_conservativenessProb [NeZero s]
    {W : Matrix (Fin D) (Fin D) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ)
    {U : Set (EuclideanSpace ℝ (Fin D))} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hU_bdd : Bornology.IsBounded U) {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : ∫ x, ρ x = 1) (hρ_pos : ∀ x ∈ U, 0 < ρ x)
    (hρ_out : ∀ᵐ x ∂volume, x ∉ U → ρ x = 0)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ} (hθ : 0 ≤ θ) (hσ : σ ≠ 0)
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Continuous f)
    (hslice : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c : ℝ, volume {z : EuclideanSpace ℝ (Fin (D - d)) | f (reconstruct hd W y z) = c} = 0)
    {τ βm : ℝ} (hβm : 0 ≤ βm) (hτ : τ ∈ Set.Ioo 0 1)
    (hτ0 : conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f 0 ≤ τ)
    (hτβm : τ ≤ conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f βm) :
    let ψ := conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f
    ∃! βStar, βStar ∈ Set.Icc 0 βm ∧ ψ βStar = τ ∧
      Tendsto (fun n ↦ Bisection.bisectionMid
        (Bisection.bisectionIter ψ τ βm n)) atTop (𝓝 βStar) ∧
      ∀ n, |Bisection.bisectionMid
        (Bisection.bisectionIter ψ τ βm n) - βStar| ≤ βm / 2 ^ (n + 1) := by
  intro ψ
  have hρ_integrable : Integrable ρ volume := integrable_of_integral_eq_one hρ_int
  have hstrict_all := strictMonoOn_conservativenessProb_Ioo hd W hU_open hU_conn hU_bdd
    hρ_nonneg hρ_int hρ_pos hρ_out hθ hσ hpos fTr hf.continuousOn
  exact Bisection.existsUnique_tendsto_bisectionIter_of_strictMonoOn_Ioo hβm
    ((conservativenessProb_mono hd W hρ_nonneg hρ_integrable hpos
      (fun y i ↦ (squaredExpKernel_pos θ y (yTr i)).le) fTr f).monotoneOn _)
    ((continuous_conservativenessProb_of_slice_zero hd hW hρ_nonneg hρ_integrable
      (fun i ↦ continuous_squaredExpKernel_left θ (yTr i)) fTr hf.measurable hslice).continuousOn)
    (hstrict_all.mono fun _ hx ↦ hx.2) hτ hτ0 hτβm

/-- **Finite-step tolerance stopping guarantee for `ActiveSubspace.conservativenessProb`** under
bisection calibration: for every $\delta > 0$, eventually $|\psi(\beta_n) - \tau| \le \delta$. -/
theorem exists_nat_abs_conservativenessProb_sub_le {W : Matrix (Fin D) (Fin D) ℝ}
    (hW : W ∈ Matrix.orthogonalGroup (Fin D) ℝ) {ρ : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ_nonneg : ∀ x, 0 ≤ ρ x) (hρ_int : Integrable ρ volume)
    {yTr : Fin s → EuclideanSpace ℝ (Fin d)} {θ σ : ℝ}
    (hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ) (fTr : Fin s → ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : Measurable f)
    (hslice : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      ∀ c : ℝ, volume {z : EuclideanSpace ℝ (Fin (D - d)) | f (reconstruct hd W y z) = c} = 0)
    {τ βm : ℝ} (hβm : 0 ≤ βm)
    (hτ0 : conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f 0 ≤ τ)
    (hτβm : τ ≤ conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f βm)
    {δ : ℝ} (hδ : 0 < δ) :
    let ψ := conservativenessProb hd W ρ (squaredExpKernel θ) yTr σ fTr f
    ∃ N : ℕ, ∀ n ≥ N,
      |ψ (Bisection.bisectionMid (Bisection.bisectionIter ψ τ βm n)) - τ| ≤ δ :=
  Bisection.exists_nat_abs_g_bisectionMid_sub_le hβm
    ((conservativenessProb_mono hd W hρ_nonneg hρ_int hpos
      (fun y i ↦ (squaredExpKernel_pos θ y (yTr i)).le) fTr f).monotoneOn _)
    ((continuous_conservativenessProb_of_slice_zero hd hW hρ_nonneg hρ_int
      (fun i ↦ continuous_squaredExpKernel_left θ (yTr i)) fTr hf hslice).continuousOn)
    hτ0 hτβm hδ

end BisectionConservativeness

/-! ### 5. Two-Dimensional Quadratic Constraint Benchmark -/

section SyntheticQuadraticBenchmark

/-- Two-dimensional design box $X = [-1, 1]^2 \subseteq \mathbb{R}^2$. -/
def luneauSynDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 ∈ Set.Icc (-1) 1}

@[grind =] theorem luneauSynDomain_def :
    luneauSynDomain = {x | x 0 ∈ Set.Icc (-1) 1 ∧ x 1 ∈ Set.Icc (-1) 1} := rfl
@[simp, grind =] theorem mem_luneauSynDomain_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ luneauSynDomain ↔ x 0 ∈ Set.Icc (-1) 1 ∧ x 1 ∈ Set.Icc (-1) 1 := Iff.rfl

/-- Uniform probability density $\rho(x) = \frac{1}{4} \mathbf{1}_{[-1, 1]^2}(x)$ on $[-1, 1]^2$. -/
noncomputable def luneauSynDensity (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 4 : ℝ) * luneauSynDomain.indicator (fun _ ↦ 1) x

@[grind =] theorem luneauSynDensity_def (x : EuclideanSpace ℝ (Fin 2)) :
    luneauSynDensity x = (1 / 4 : ℝ) * luneauSynDomain.indicator (fun _ ↦ 1) x := rfl

/-- Synthetic quadratic inequality constraint $G(x) = (x_1 + 2 x_2)^2 + x_1 - x_2 - 3$. -/
def luneauSynConstraint (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0 + 2 * x 1) ^ 2 + x 0 - x 1 - 3

@[grind =] theorem luneauSynConstraint_def (x : EuclideanSpace ℝ (Fin 2)) :
    luneauSynConstraint x = (x 0 + 2 * x 1) ^ 2 + x 0 - x 1 - 3 := rfl
private theorem isClosed_luneauSynDomain : IsClosed luneauSynDomain := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  exact (isClosed_Icc.preimage L₀.continuous).inter (isClosed_Icc.preimage L₁.continuous)
private theorem isBounded_luneauSynDomain : Bornology.IsBounded luneauSynDomain := by
  rw [Metric.isBounded_iff_subset_closedBall 0]; refine ⟨2, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
  exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa only [sq] using hsq)
private theorem luneauSynDensity_nonneg (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ luneauSynDensity x := by
  classical
  by_cases hx : x ∈ luneauSynDomain <;> simp [luneauSynDensity_def, hx]
private theorem luneauSynDensity_eq_zero_of_notMem {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ luneauSynDomain) : luneauSynDensity x = 0 := by
  rw [luneauSynDensity_def, Set.indicator_of_notMem hx, mul_zero]
private theorem continuous_luneauSynConstraint : Continuous luneauSynConstraint := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  rw [show luneauSynConstraint = fun x ↦ (L₀ x + 2 * L₁ x) ^ 2 + L₀ x - L₁ x - 3 from rfl]; fun_prop
private theorem integral_mul_luneauSynDensity {F : ℝ → ℝ → ℝ}
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2) :
    ∫ x : EuclideanSpace ℝ (Fin 2), F (x 0) (x 1) * luneauSynDensity x =
      (1 / 4 : ℝ) * ∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1, F a b := by
  classical
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have he : MeasurePreserving e volume (volume.prod volume) :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  have hpre : e ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) = luneauSynDomain := by
    ext x; simp only [Set.mem_preimage, Set.mem_prod, MeasurableEquiv.trans_apply,
      MeasurableEquiv.toLp_symm_apply, MeasurableEquiv.finTwoArrow_apply, e,
      mem_luneauSynDomain_iff]
  have hind : (fun x : EuclideanSpace ℝ (Fin 2) ↦ F (x 0) (x 1) * luneauSynDensity x) =
      fun x ↦ (1 / 4 : ℝ) * luneauSynDomain.indicator (fun y ↦ F (y 0) (y 1)) x := by
    ext x
    by_cases hx : x ∈ luneauSynDomain
    · simp [luneauSynDensity_def, hx]; ring
    · simp [luneauSynDensity_def, hx]
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [hind, integral_const_mul, integral_indicator isClosed_luneauSynDomain.measurableSet, ← hpre]
  change (1 / 4 : ℝ) * (∫ x in e ⁻¹' (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1),
      F (e x).1 (e x).2) = _
  rw [he.setIntegral_preimage_emb e.measurableEmbedding (fun p : ℝ × ℝ ↦ F p.1 p.2)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1),
    MeasureTheory.setIntegral_prod _ hint,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
  congr 1; refine setIntegral_congr_fun measurableSet_Icc fun a _ ↦ ?_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), ← integral_Icc_eq_integral_Ioc]
private theorem integral_luneauSynDensity : ∫ x, luneauSynDensity x = 1 := by
  have h1 := integral_mul_luneauSynDensity (F := fun _ _ ↦ (1 : ℝ)) continuous_const
  simp only [one_mul, intervalIntegral.integral_const, smul_eq_mul] at h1; linarith
private theorem hasFDerivAt_luneauSynConstraint (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt luneauSynConstraint
      ((2 * (x 0 + 2 * x 1) + 1) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) +
        (4 * (x 0 + 2 * x 1) - 1) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))
      x := by
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 + 2 * y 1)
      (L₀ + (2 : ℝ) • L₁) x := L₀.hasFDerivAt.add (L₁.hasFDerivAt.const_mul 2)
  refine ((((hlin.pow 2).add L₀.hasFDerivAt).sub L₁.hasFDerivAt).sub
      (hasFDerivAt_const (3 : ℝ) x)).congr_fderiv ?_
  ext v; simp [L₀, L₁]; ring
private theorem iterated_quad_integral (p q r s t u : ℝ) :
    (1 / 4 : ℝ) * (∫ a in (-1 : ℝ)..1, ∫ b in (-1 : ℝ)..1,
      (p * a ^ 2 + q * b ^ 2 + r * a * b + s * a + t * b + u)) = p / 3 + q / 3 + u := by
  have hp1 : IntervalIntegrable (fun x : ℝ ↦ x) volume (-1) 1 :=
    continuous_id.intervalIntegrable _ _
  have hp2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume (-1) 1 :=
    (continuous_pow 2).intervalIntegrable _ _
  have hinner : ∀ a : ℝ, (∫ b in (-1 : ℝ)..1,
      (p * a ^ 2 + q * b ^ 2 + r * a * b + s * a + t * b + u)) =
      (2 * p) * a ^ 2 + (2 * s) * a + (2 * q / 3 + 2 * u) := fun a ↦ by
    rw [show (fun b : ℝ ↦ p * a ^ 2 + q * b ^ 2 + r * a * b + s * a + t * b + u) =
        fun b ↦ (p * a ^ 2 + s * a + u) + q * b ^ 2 + (r * a + t) * b by ext b; ring,
      intervalIntegral.integral_add
        (intervalIntegrable_const.add (hp2.const_mul q)) (hp1.const_mul (r * a + t)),
      intervalIntegral.integral_add intervalIntegrable_const (hp2.const_mul q),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, integral_pow, integral_id]; norm_num; ring
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
      ((hp2.const_mul (2 * p)).add (hp1.const_mul (2 * s))) intervalIntegrable_const,
    intervalIntegral.integral_add (hp2.const_mul (2 * p)) (hp1.const_mul (2 * s)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, integral_pow, integral_id]; norm_num; ring

/-- **Closed-form gradient covariance matrix of `ActiveSubspace.luneauSynConstraint`** under
`ActiveSubspace.luneauSynDensity`: $\Sigma_G = \frac{1}{3}\bigl[\begin{smallmatrix} 23 & 37 \\
37 & 83 \end{smallmatrix}\bigr]$. -/
theorem gradCovMatrix_luneauSynConstraint :
    gradCovMatrix luneauSynDensity luneauSynConstraint 0 0 = 23 / 3 ∧
      gradCovMatrix luneauSynDensity luneauSynConstraint 0 1 = 37 / 3 ∧
      gradCovMatrix luneauSynDensity luneauSynConstraint 1 0 = 37 / 3 ∧
      gradCovMatrix luneauSynDensity luneauSynConstraint 1 1 = 83 / 3 := by
  have hd0 : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ luneauSynConstraint x (EuclideanSpace.single 0 1) = 2 * x 0 + 4 * x 1 + 1 := by
    intro x; rw [(hasFDerivAt_luneauSynConstraint x).fderiv]; simp; ring
  have hd1 : ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ luneauSynConstraint x (EuclideanSpace.single 1 1) = 4 * x 0 + 8 * x 1 - 1 := by
    intro x; rw [(hasFDerivAt_luneauSynConstraint x).fderiv]; simp; ring
  have hquad : ∀ p q r s t u : ℝ, ∫ x : EuclideanSpace ℝ (Fin 2),
      (p * (x 0) ^ 2 + q * (x 1) ^ 2 + r * x 0 * x 1 + s * x 0 + t * x 1 + u) *
        luneauSynDensity x = p / 3 + q / 3 + u := fun p q r s t u ↦ by
    rw [integral_mul_luneauSynDensity
      (F := fun a b ↦ p * a ^ 2 + q * b ^ 2 + r * a * b + s * a + t * b + u) (by fun_prop),
      iterated_quad_integral]
  have h00 : gradCovMatrix luneauSynDensity luneauSynConstraint 0 0 = 23 / 3 := by
    rw [gradCovMatrix_apply]; simp_rw [hd0]
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (2 * x 0 + 4 * x 1 + 1) * (2 * x 0 + 4 * x 1 + 1) * luneauSynDensity x) =
      fun x ↦ (4 * (x 0) ^ 2 + 16 * (x 1) ^ 2 + 16 * x 0 * x 1 + 4 * x 0 + 8 * x 1 + 1) *
        luneauSynDensity x by ext x; ring, hquad]; norm_num
  have h01 : gradCovMatrix luneauSynDensity luneauSynConstraint 0 1 = 37 / 3 := by
    rw [gradCovMatrix_apply]; simp_rw [hd0, hd1]
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (2 * x 0 + 4 * x 1 + 1) * (4 * x 0 + 8 * x 1 - 1) * luneauSynDensity x) =
      fun x ↦ (8 * (x 0) ^ 2 + 32 * (x 1) ^ 2 + 32 * x 0 * x 1 + 2 * x 0 + 4 * x 1 + (-1)) *
        luneauSynDensity x by ext x; ring, hquad]; norm_num
  have h10 : gradCovMatrix luneauSynDensity luneauSynConstraint 1 0 = 37 / 3 := by
    have hsym := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ ↦ A 0 1)
      (isSymm_gradCovMatrix luneauSynDensity luneauSynConstraint).eq
    dsimp only [Matrix.transpose_apply] at hsym; exact hsym.trans h01
  have h11 : gradCovMatrix luneauSynDensity luneauSynConstraint 1 1 = 83 / 3 := by
    rw [gradCovMatrix_apply]; simp_rw [hd1]
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (4 * x 0 + 8 * x 1 - 1) * (4 * x 0 + 8 * x 1 - 1) * luneauSynDensity x) =
      fun x ↦ (16 * (x 0) ^ 2 + 64 * (x 1) ^ 2 + 64 * x 0 * x 1 + (-8) * x 0 + (-16) * x 1 + 1) *
        luneauSynDensity x by ext x; ring, hquad]; norm_num
  exact ⟨h00, h01, h10, h11⟩

/-- **Spectral characterization of `gradCovMatrix luneauSynDensity luneauSynConstraint`**:
eigenvalues $(53 + \sqrt{2269}) / 3 > 33$ and $(53 - \sqrt{2269}) / 3 \in (1, 2)$ satisfy the
trace, determinant, characteristic equation, and orthogonal diagonalization. -/
theorem gradCovMatrix_luneauSynConstraint_eigenvalues :
    let covG := gradCovMatrix luneauSynDensity luneauSynConstraint
    let lam1 := (53 + √2269) / 3
    let lam2 := (53 - √2269) / 3
    33 < lam1 ∧ lam2 ∈ Set.Ioo 1 2 ∧
      Matrix.trace covG = lam1 + lam2 ∧ covG.det = lam1 * lam2 ∧
      Matrix.det (lam1 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - covG) = 0 ∧
      Matrix.det (lam2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) - covG) = 0 ∧
      ∃ W ∈ Matrix.orthogonalGroup (Fin 2) ℝ, Wᵀ * covG * W = Matrix.diagonal ![lam1, lam2] := by
  intro covG lam1 lam2
  obtain ⟨h00, h01, h10, h11⟩ := gradCovMatrix_luneauSynConstraint
  have hsq : √2269 ^ 2 = 2269 := Real.sq_sqrt (by norm_num)
  have h47 : (47 : ℝ) < √2269 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h48 : √2269 < 48 :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 48)) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htr : Matrix.trace covG = lam1 + lam2 := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, covG, lam1, lam2, h00, h11]; ring
  have hdet : covG.det = lam1 * lam2 := by
    rw [Matrix.det_fin_two]; simp only [covG, lam1, lam2, h00, h01, h10, h11]; nlinarith [hsq]
  have hchar : ∀ μ : ℝ, μ = lam1 ∨ μ = lam2 →
      Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) - covG) = 0 := by
    rintro μ (rfl | rfl) <;> rw [Matrix.det_fin_two] <;>
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
        (by decide : (0 : Fin 2) ≠ 1), (by decide : (1 : Fin 2) ≠ 0), smul_eq_mul, mul_one,
        mul_zero, zero_sub, covG, lam1, lam2, h00, h01, h10, h11] <;> nlinarith [hsq]
  let b : ℝ := 37 / 3; let dSub : ℝ := lam1 - 23 / 3; let r : ℝ := √(b ^ 2 + dSub ^ 2)
  have hr_sq : r ^ 2 = b ^ 2 + dSub ^ 2 := Real.sq_sqrt (by positivity)
  have hr0 : r ≠ 0 := fun h ↦ by
    have hb_pos : 0 < b ^ 2 := by positivity
    rw [h, zero_pow two_ne_zero] at hr_sq; linarith [sq_nonneg dSub]
  let c : ℝ := b / r; let s : ℝ := dSub / r
  have hcs_sq : c ^ 2 + s ^ 2 = 1 := by
    simp only [c, s, div_pow]; rw [← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr0)]
  let W : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then c else -s) else (if j = 0 then s else c)
  have hW_orth : W ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W, Matrix.mul_apply, Fin.sum_univ_two] <;> nlinarith [hcs_sq]
  have hdiag : Wᵀ * covG * W = Matrix.diagonal ![lam1, lam2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one, W, Matrix.of_apply, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0),
        Matrix.diagonal_apply, (by decide : (0 : Fin 2) ≠ 1), Matrix.cons_val_zero,
        Matrix.cons_val_one, covG, h00, h01, h10, h11, c, s] <;>
      field_simp [hr0] <;> simp only [b, dSub, lam1, lam2] at hr_sq ⊢ <;> nlinarith [hsq, hr_sq]
  exact ⟨by dsimp [lam1]; linarith, ⟨by dsimp [lam2]; linarith, by dsimp [lam2]; linarith⟩,
    htr, hdet, hchar lam1 (Or.inl rfl), hchar lam2 (Or.inr rfl), W, hW_orth, hdiag⟩

/-- **Universal inactive-slice level-set bound for `ActiveSubspace.luneauSynConstraint`**: for
every $W \in O(2)$, $y \in \mathbb{R}^1$, and $c \in \mathbb{R}$, the 1D inactive slice level set
$\{z \mid G(W_1 y + W_2 z) = c\}$ is finite with cardinality at most $2$ and measure $0$. -/
theorem luneauSynConstraint_slice_ncard_le_two_and_volume_zero
    {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 1)) (c : ℝ) :
    let S := {z : EuclideanSpace ℝ (Fin (2 - 1)) |
      luneauSynConstraint (reconstruct (by decide : 1 ≤ 2) W y z) = c}
    S.Finite ∧ S.ncard ≤ 2 ∧ volume S = 0 := by
  intro S
  have hWtW : Wᵀ * W = 1 := by simpa [Matrix.star_eq_conjTranspose] using hW.1
  have hcol1 : W 0 1 ^ 2 + W 1 1 ^ 2 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, sq] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hWtW
  let u₀ : ℝ := W 0 0 * y 0; let u₁ : ℝ := W 1 0 * y 0
  let α : ℝ := W 0 1 + 2 * W 1 1; let γ : ℝ := W 0 1 - W 1 1
  let A : ℝ := α ^ 2; let B : ℝ := 2 * (u₀ + 2 * u₁) * α + γ
  let C : ℝ := (u₀ + 2 * u₁) ^ 2 + u₀ - u₁ - 3 - c
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_cases hα : α = 0
    · exact Or.inr (by simpa [B, hα] using (fun hγ0 : γ = 0 ↦ by
        dsimp [α, γ] at hα hγ0; nlinarith [hcol1]))
    · exact Or.inl (pow_ne_zero 2 hα)
  have hpoly : ∀ z : EuclideanSpace ℝ (Fin (2 - 1)),
      luneauSynConstraint (reconstruct (by decide : 1 ≤ 2) W y z) - c =
        A * (z 0) ^ 2 + B * (z 0) + C := fun z ↦ by
    have hx0 : reconstruct (by decide : 1 ≤ 2) W y z 0 = u₀ + W 0 1 * z 0 := by
      simp [reconstruct_def, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        u₀]
    have hx1 : reconstruct (by decide : 1 ≤ 2) W y z 1 = u₁ + W 1 1 * z 0 := by
      simp [reconstruct_def, Matrix.ofLp_toLpLin, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
        u₁]
    rw [luneauSynConstraint_def, hx0, hx1]; dsimp [A, B, C, α, γ]; ring
  by_cases hSne : S.Nonempty
  · obtain ⟨z₁, hz₁⟩ := hSne
    have hz₁_eq : A * (z₁ 0) ^ 2 + B * (z₁ 0) + C = 0 :=
      (hpoly z₁).symm.trans (sub_eq_zero.mpr hz₁)
    let z₂ : EuclideanSpace ℝ (Fin (2 - 1)) :=
      if A = 0 then z₁ else EuclideanSpace.single 0 (-B / A - z₁ 0)
    have hsub : S ⊆ {z₁, z₂} := fun z hz ↦ by
      have hz_eq : A * (z 0) ^ 2 + B * (z 0) + C = 0 :=
        (hpoly z).symm.trans (sub_eq_zero.mpr hz)
      have hfac : (z 0 - z₁ 0) * (A * (z 0 + z₁ 0) + B) = 0 := by nlinarith [hz_eq, hz₁_eq]
      rcases mul_eq_zero.mp hfac with hdiff | hsum
      · left; ext i; fin_cases i; exact sub_eq_zero.mp hdiff
      · right; by_cases hA0 : A = 0
        · exfalso; rw [hA0, zero_mul, zero_add] at hsum; exact hAB.elim (· hA0) (· hsum)
        · ext i; fin_cases i
          have hz0 : z 0 = -B / A - z₁ 0 := by field_simp [hA0]; nlinarith [hsum]
          simp [z₂, hA0, hz0]
    have hfin : S.Finite := ((Set.finite_singleton z₂).insert z₁).subset hsub
    exact ⟨hfin, (Set.ncard_le_ncard hsub ((Set.finite_singleton z₂).insert z₁)).trans
      ((Set.ncard_insert_le z₁ {z₂}).trans (by simp)), hfin.measure_zero volume⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hSne; simp [hSne]

/-- **Unconditional instantiation of the CASM calibration pipeline on
`ActiveSubspace.luneauSynConstraint`** for all $W \in O(2)$, $\theta > 0$, $\sigma \ne 0$, and
distinct 1D training points $y_{\mathrm{tr}, 0} \ne y_{\mathrm{tr}, 1}$. -/
theorem luneauSynConstraint_casm_full_instantiation
    {W : Matrix (Fin 2) (Fin 2) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin 2) ℝ)
    {θ σ : ℝ} (hθ : 0 < θ) (hσ : σ ≠ 0)
    {yTr : Fin 2 → EuclideanSpace ℝ (Fin 1)} (hne : yTr 0 ≠ yTr 1) (fTr : Fin 2 → ℝ) :
    let hd : 1 ≤ 2 := by decide
    let ψ := conservativenessProb hd W luneauSynDensity (squaredExpKernel θ)
      yTr σ fTr luneauSynConstraint
    HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ ∧
      Monotone ψ ∧ (∃ β₀ : ℝ, ∀ β > β₀, ψ β = 1) ∧ Continuous ψ ∧
      (∃ a b : ℝ, 0 < a ∧ ∀ ε > 0,
        ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr luneauSynConstraint
            (a * ε + b) x * luneauSynDensity x = ε ∧
          ∀ β ≥ a * ε + b,
            ε ≤ ∫ x, signedMargin hd W (squaredExpKernel θ) yTr σ fTr luneauSynConstraint
              β x * luneauSynDensity x) ∧
      ∀ τ ∈ Set.Icc (ψ 0) 1, ∃ βm > 0, ∃ βStar ∈ Set.Icc 0 βm, ψ βStar = τ ∧
        Tendsto (fun n ↦ Bisection.bisectionMid
          (Bisection.bisectionIter ψ τ βm n)) atTop (𝓝 βStar) ∧
        ∀ n, |Bisection.bisectionMid (Bisection.bisectionIter ψ τ βm n) - βStar| ≤
          βm / 2 ^ (n + 1) := by
  classical
  intro hd ψ
  have hpos : HasNonnegPrecisionRowSums (squaredExpKernel θ) yTr σ :=
    hasNonnegPrecisionRowSums_fin_two_squaredExpKernel hθ.le (Or.inr ⟨hθ, hne⟩)
  have hslice : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      ∀ c : ℝ, volume {z : EuclideanSpace ℝ (Fin (2 - 1)) |
        luneauSynConstraint (reconstruct hd W y z) = c} = 0 :=
    Eventually.of_forall fun y c ↦
      (luneauSynConstraint_slice_ncard_le_two_and_volume_zero hW y c).2.2
  obtain ⟨hmono, ⟨β₀, hβ₀⟩, hcont⟩ :=
    conservativenessProb_monotone_eventually_one_continuous hd hW isBounded_luneauSynDomain
      luneauSynDensity_nonneg integral_luneauSynDensity
      (fun _ hx ↦ luneauSynDensity_eq_zero_of_notMem hx) hθ.le hσ hpos fTr
      continuous_luneauSynConstraint hslice
  have hGρ_int : Integrable (fun x ↦ luneauSynConstraint x * luneauSynDensity x) volume := by
    have hind : (fun x ↦ luneauSynConstraint x * luneauSynDensity x) =
        luneauSynDomain.indicator fun x ↦ (1 / 4 : ℝ) * luneauSynConstraint x := by
      ext x
      by_cases hx : x ∈ luneauSynDomain
      · simp [luneauSynDensity_def, hx]; ring
      · simp [luneauSynDensity_def, hx]
    rw [hind, integrable_indicator_iff isClosed_luneauSynDomain.measurableSet]
    have hcomp : IsCompact luneauSynDomain := by
      simpa only [isClosed_luneauSynDomain.closure_eq] using
        isBounded_luneauSynDomain.isCompact_closure
    exact (continuous_const.mul continuous_luneauSynConstraint).continuousOn.integrableOn_compact
      hcomp
  obtain ⟨a, b, ha, hlin⟩ := exists_linear_bias_integral_signedMargin_ge hd W
    luneauSynDensity_nonneg integral_luneauSynDensity hGρ_int hθ.le hσ hpos fTr
  refine ⟨hpos, hmono, ⟨β₀, hβ₀⟩, hcont, ⟨a, b, ha, fun ε hε ↦ ⟨(hlin ε hε).1,
    fun β hβ ↦ ((hlin ε hε).2 β hβ).1⟩⟩, fun τ hτ ↦ ?_⟩
  let βm : ℝ := max 1 (β₀ + 1)
  have hβm_pos : 0 < βm := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hψ_βm : ψ βm = 1 := hβ₀ βm (lt_of_lt_of_le (lt_add_one β₀) (le_max_right _ _))
  obtain ⟨βStar, hmem, hroot, htend, herr⟩ := exists_tendsto_bisectionIter_conservativenessProb
    hd hW luneauSynDensity_nonneg (integrable_of_integral_eq_one integral_luneauSynDensity)
    hpos fTr continuous_luneauSynConstraint.measurable hslice hβm_pos.le hτ.1
    (hτ.2.trans_eq hψ_βm.symm)
  exact ⟨βm, hβm_pos, βStar, hmem, hroot, htend, herr⟩

end SyntheticQuadraticBenchmark

end ActiveSubspace

end Papers.arxiv_2403_15678
