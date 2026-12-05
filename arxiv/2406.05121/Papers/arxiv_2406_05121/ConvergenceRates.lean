module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
import PaperLib.Analysis.Fourier.RadialTruncatedPower.Askey
import PaperLib.Analysis.Fourier.RadialTruncatedPower.EuclidHat
import Papers.arxiv_2406_05121.EnergyDecomposition
import Papers.arxiv_2406_05121.FourierOperators
import Papers.arxiv_2406_05121.IntegralBounds
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.SmoothWavelets
import Papers.arxiv_2406_05121.WeightCriteria

/-!
# Scattering Energy Decay Rates and Sobolev Inclusion Theorems

Proofs of the general asymptotic and repaired explicit (`Moreover`) scattering energy convergence
rates for weakly and strongly $t^k$-dominated weights (Theorem 3.9), the Fourier-weighted $L^2$ to
decomposition-space embedding (Lemma 3.11), asymptotic Sobolev and logarithmic Sobolev convergence
rates (Corollary 3.12), and explicit non-asymptotic bounds via Euclid's hat radial truncated power
kernel (Remark 3.13) for `arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.energyRemainder_order_of_isWeaklyDomWeight`: general asymptotic decay
  rate $W_N[\Psi](f) \in \mathcal{O}(\omega^{-2}(\alpha^{-N}))$ for weakly $t^k$-dominated
  weights (Theorem 3.9).
* `Papers.arxiv_2406_05121.energyRemainder_le_of_isStronglyDomWeight`: sharp repaired explicit
  bound for strongly $t^k$-dominated weights and $N \ge 2$ with prefactor
  $\max\{1, C \widetilde{C}^k \alpha^{-2k}\}$ (Theorem 3.9 `Moreover`).
* `Papers.arxiv_2406_05121.fourierWeightedL2_subset_decompSpace`: inclusion
  $\mathcal{F}L_\omega^2(\mathbb{R}^d) \subseteq \mathcal{D}_\omega(\Psi; L^2(\mathbb{R}^d))$
  (Lemma 3.11).
* `Papers.arxiv_2406_05121.energyRemainder_order_sobolevH`,
  `Papers.arxiv_2406_05121.energyRemainder_order_logSobolevH`: asymptotic convergence rates for
  $H^s(\mathbb{R}^d)$ and $H^s_{\log}(\mathbb{R}^d)$ (Corollary 3.12).
* `Papers.arxiv_2406_05121.energyRemainder_le_sobolev_explicit`,
  `Papers.arxiv_2406_05121.energyRemainder_le_logSobolev_explicit`: explicit non-asymptotic
  bounds for $H^s(\mathbb{R}^d)$ and $H^s_{\log}(\mathbb{R}^d)$ (Remark 3.13).

## Source correspondence

* Section 3 (`ACHA_FuGe25.tex`, lines 1354–1534): Theorem 3.9, Lemma 3.11,
  Corollary 3.12, and the following
  remark (lines 1506–1534).

## Formalization notes

* Theorem 3.9 `Moreover` (`thm: Convergence rates for W_N(f)`, `ACHA_FuGe25.tex`, line 1366):
  applying Theorem 3.5 at depth $N - 1$ contributes $\alpha^{N-2}$ rather than $\alpha^{N-1}$, so
  the sharp prefactor is $\max\{1, C \widetilde{C}^k \alpha^{-2k}\}$ (see
  `Theorem39Counterexample.lean` for refutation of the $\alpha^{-k}$ prefactor).
* Proof of Corollary 3.12(a) (`ACHA_FuGe25.tex`, line 1488): $\omega_1(t) = (1 + t^2)^{1/2}$ is
  not $t^2$-dominated (`not_isWeaklyDomWeight_sobolevWeight_half`); the $s \ge 1$ case of
  `energyRemainder_order_sobolevH` instead follows directly from Theorem 3.5 with `gaussianKernel`
  and $H^s \subseteq H^1$.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal

/-! ### Auxiliary Geometric and Kernel Helpers -/

private lemma decayFactor_mem_Ioo_of_isConeAnnulusLocalized {d : ℕ} [NeZero d]
    {Ψ : Set (FilterFun d)} {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) :
    decayFactor γ ρ ∈ Ioo 0 1 :=
  (exists_center_coneAnnulusLocalized hloc).1

private lemma tsupport_subset_closedBall_of_isConeAnnulusLocalized {d : ℕ}
    {Ψ : Set (FilterFun d)} {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) {ψ : FilterFun d} (hψ : ψ ∈ Ψ) :
    ∃ j ≥ 1,
      tsupport (𝓕 (⇑ψ.1)) ⊆ sphericalShell 0 (r j) (r (j + κ)) ∧
      tsupport (𝓕 (⇑ψ.1)) ⊆ Metric.closedBall (0 : Eucl d) (r (j + κ)) := by
  rw [isConeAnnulusLocalized_def] at hloc
  rcases hloc with ⟨-, -, -, -, -, -, -, Ψpart, -, hΨ_eq, hsupp⟩
  rw [hΨ_eq, mem_iUnion₂] at hψ
  rcases hψ with ⟨j, hj, hψj⟩
  have hj1 : 1 ≤ j := mem_Ici.mp hj
  rcases hsupp j hj1 ψ hψj with ⟨A, hA⟩
  refine ⟨j, hj1, fun ξ hξ ↦ (hA hξ).2, fun ξ hξ ↦ ?_⟩
  have hmem := (hA hξ).2
  rw [mem_sphericalShell_zero_iff] at hmem
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hmem.2

private lemma exists_center_freqRadius_of_isConeAnnulusLocalized {d : ℕ}
    {Ψ : Set (FilterFun d)} {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (ψ : Ψ) :
    ∃ ξ_ψ : Eucl d, ∀ ξ ∈ tsupport (𝓕 (⇑ψ.1.1)), ‖ξ - ξ_ψ‖ ≤ freqRadius ψ.1 := by
  obtain ⟨j, _, _, hball⟩ := tsupport_subset_closedBall_of_isConeAnnulusLocalized hloc ψ.2
  exact exists_min_freqRadius ψ.1 hball

private lemma weightAux_le_on_Ioc_of_isWeaklyDomWeight {k : ℝ} {ω : ℝ → ℝ}
    (hdom : IsWeaklyDomWeight k ω) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Ioc 0 (α ^ (-(N : ℤ))),
      weightAux k ω t ≤ weightAux k ω (α ^ (-(N : ℤ))) := by
  rw [isWeaklyDomWeight_def] at hdom
  rcases hdom with ⟨_, _, _, T, hT, hbdd, hmono_Ici, hten⟩
  obtain ⟨M, hM⟩ := hbdd
  have hten_inv : Tendsto (fun N : ℕ ↦ α ^ (-(N : ℤ))) atTop atTop := by
    have heq : (fun N : ℕ ↦ α ^ (-(N : ℤ))) = fun N : ℕ ↦ α⁻¹ ^ N := by
      ext N; rw [← zpow_natCast, inv_zpow, zpow_neg]
    rw [heq]
    exact tendsto_pow_atTop_atTop_of_one_lt ((one_lt_inv₀ hα0).mpr hα1)
  have hcomp : Tendsto (fun N : ℕ ↦ weightAux k ω (α ^ (-(N : ℤ)))) atTop atTop :=
    hten.comp hten_inv
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (3 : ℕ)).and
      ((hten_inv.eventually_ge_atTop T).and (hcomp.eventually_ge_atTop M)))
  refine ⟨N₀, (hN₀ N₀ le_rfl).1, fun N hN t ht ↦ ?_⟩
  have hTN : T ≤ α ^ (-(N : ℤ)) := (hN₀ N hN).2.1
  have hMN : M ≤ weightAux k ω (α ^ (-(N : ℤ))) := (hN₀ N hN).2.2
  rcases lt_or_ge t T with htT | hTt
  · exact (hM ⟨t, ⟨ht.1, htT⟩, rfl⟩).trans hMN
  · exact hmono_Ici hTt hTN ht.2

/-! ### Pointwise Small/Large-Scale Splitting for Theorem 3.9 -/

private lemma one_sub_fourier_shift_le_of_aux_bound {d : ℕ} (ϑ : Eucl d → ℂ)
    (η : ℝ → ℝ) (hη0 : η 0 = 1)
    (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖) {k C c_N α_N rad : ℝ}
    (hC : 0 < C) (hcN : 0 < c_N) (hαN : 0 < α_N)
    (hbound : ∀ ξ : Eucl d, 1 - ‖𝓕 ϑ ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ k)
    {ω : ℝ → ℝ} (hω_pos : ∀ t > 0, 0 < ω t) (hω_mono : MonotoneOn ω (Ioi 0))
    (haux_bound : ∀ t ∈ Ioc 0 α_N, weightAux k ω t ≤ weightAux k ω α_N)
    {ξ ξ_ψ : Eucl d} (hdist : ‖ξ - ξ_ψ‖ ≤ rad) :
    1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ))‖ ^ 2 ≤
      max 1 (C * (c_N * α_N) ^ k) * ω rad ^ 2 * (ω α_N) ^ (-2 : ℤ) := by
  have hM_ge1 : 1 ≤ max 1 (C * (c_N * α_N) ^ k) := le_max_left _ _
  by_cases h0 : ξ - ξ_ψ = 0
  · have hω_sq_nn : 0 ≤ ω rad ^ 2 := sq_nonneg _
    have hω_inv_nn : 0 ≤ (ω α_N) ^ (-2 : ℤ) := (zpow_pos (hω_pos α_N hαN) _).le
    rw [h0, smul_zero, hϑ_rad, norm_zero, hη0, one_pow, sub_self]
    exact mul_nonneg (mul_nonneg (zero_le_one.trans hM_ge1) hω_sq_nn) hω_inv_nn
  · have hξ_pos : 0 < ‖ξ - ξ_ψ‖ := norm_pos_iff.mpr h0
    have hrad_pos : 0 < rad := hξ_pos.trans_le hdist
    have hω_le_rad : ω ‖ξ - ξ_ψ‖ ≤ ω rad := hω_mono hξ_pos hrad_pos hdist
    have hω_sq_le : ω ‖ξ - ξ_ψ‖ ^ 2 ≤ ω rad ^ 2 :=
      pow_le_pow_left₀ (hω_pos _ hξ_pos).le hω_le_rad 2
    by_cases hsmall : ‖ξ - ξ_ψ‖ ≤ α_N
    · have h1 := hbound (c_N • (ξ - ξ_ψ))
      have hnorm : ‖c_N • (ξ - ξ_ψ)‖ ^ k = c_N ^ k * ‖ξ - ξ_ψ‖ ^ k := by
        rw [norm_smul, Real.norm_of_nonneg hcN.le, Real.mul_rpow hcN.le hξ_pos.le]
      have haux := haux_bound ‖ξ - ξ_ψ‖ ⟨hξ_pos, hsmall⟩
      have hpow_eq : ‖ξ - ξ_ψ‖ ^ k = ω ‖ξ - ξ_ψ‖ ^ 2 * weightAux k ω ‖ξ - ξ_ψ‖ := by
        rw [weightAux_apply, zpow_neg]
        norm_cast
        rw [← mul_assoc, mul_comm (ω ‖ξ - ξ_ψ‖ ^ 2), mul_assoc,
          mul_inv_cancel₀ (sq_pos_of_pos (hω_pos _ hξ_pos)).ne', mul_one]
      have haux_α : weightAux k ω α_N = α_N ^ k * (ω α_N) ^ (-2 : ℤ) :=
        weightAux_apply k ω α_N
      calc 1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ))‖ ^ 2
          ≤ C * (c_N ^ k * (ω ‖ξ - ξ_ψ‖ ^ 2 * weightAux k ω ‖ξ - ξ_ψ‖)) := by
              rw [hnorm, hpow_eq] at h1; exact h1
        _ ≤ C * (c_N ^ k * (ω rad ^ 2 * weightAux k ω α_N)) := by
              refine mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hcN.le k)) hC.le
              refine mul_le_mul hω_sq_le haux ?_ (sq_nonneg _)
              rw [weightAux_apply]
              exact mul_nonneg (Real.rpow_pos_of_pos hξ_pos k).le
                (zpow_pos (hω_pos _ hξ_pos) _).le
        _ = (C * (c_N ^ k * α_N ^ k)) * ω rad ^ 2 * (ω α_N) ^ (-2 : ℤ) := by
              rw [haux_α]; ring
        _ = (C * (c_N * α_N) ^ k) * ω rad ^ 2 * (ω α_N) ^ (-2 : ℤ) := by
              rw [Real.mul_rpow hcN.le hαN.le]
        _ ≤ max 1 (C * (c_N * α_N) ^ k) * ω rad ^ 2 * (ω α_N) ^ (-2 : ℤ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
                (zpow_pos (hω_pos α_N hαN) _).le
    · push Not at hsmall
      have hω_α_le : ω α_N ≤ ω rad := hω_mono hαN hrad_pos (hsmall.le.trans hdist)
      have hω_sq : 1 ≤ ω rad ^ 2 * (ω α_N) ^ (-2 : ℤ) := by
        rw [zpow_neg]
        norm_cast
        rw [← div_eq_mul_inv, one_le_div (sq_pos_of_pos (hω_pos α_N hαN))]
        exact pow_le_pow_left₀ (hω_pos α_N hαN).le hω_α_le 2
      have hsub1 : 1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ))‖ ^ 2 ≤ 1 := by
        linarith [sq_nonneg ‖𝓕 ϑ (c_N • (ξ - ξ_ψ))‖]
      calc 1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ))‖ ^ 2 ≤ 1 := hsub1
        _ ≤ ω rad ^ 2 * (ω α_N) ^ (-2 : ℤ) := hω_sq
        _ = 1 * ω rad ^ 2 * (ω α_N) ^ (-2 : ℤ) := by ring
        _ ≤ max 1 (C * (c_N * α_N) ^ k) * ω rad ^ 2 * (ω α_N) ^ (-2 : ℤ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hM_ge1 (sq_nonneg _))
                (zpow_pos (hω_pos α_N hαN) _).le

private lemma step_sum_le_of_integral_bound {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (ϑ : Eucl d → ℂ)
    (hϑ_int : Integrable ϑ volume)
    (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0)
    (η : ℝ → ℝ) (hη0 : η 0 = 1)
    (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖) {k C c_N α_N : ℝ} (hC : 0 < C)
    (hcN : 0 < c_N) (hαN : 0 < α_N) (hbound : ∀ ξ : Eucl d, 1 - ‖𝓕 ϑ ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ k)
    {ω : ℝ → ℝ} (hω_pos : ∀ t > 0, 0 < ω t) (hω_mono : MonotoneOn ω (Ioi 0))
    (haux_bound : ∀ t ∈ Ioc 0 α_N, weightAux k ω t ≤ weightAux k ω α_N)
    (N : ℕ)
    (hinteg_bd : ∀ g : L2Signal d, energyRemainder Ψ N g ≤
      ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (c_N • ξ)‖ ^ 2))
    {f : L2Signal d} (hf : f ∈ decompSpace Ψ ω) :
    energyRemainder Ψ (N + 1) f ≤
      max 1 (C * (c_N * α_N) ^ k) *
        (∑' ψ : Ψ, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) *
        (ω α_N) ^ (-2 : ℤ) := by
  have : Countable Ψ := (IsScatteringFilterBank.countable_filters (χ := χ)).to_subtype
  let ϑc : Eucl d → ℂ := fun x ↦ ((c_N ^ (-(d : ℤ)) : ℝ) : ℂ) * ϑ (c_N⁻¹ • x)
  have hϑc_int : Integrable ϑc volume := (hϑ_int.comp_smul (inv_ne_zero hcN.ne')).const_mul _
  have hϑc_nn : ∀ x : Eucl d, 0 ≤ (ϑc x).re ∧ (ϑc x).im = 0 := fun x ↦ by
    dsimp only [ϑc]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, (hϑ_nn _).2,
      mul_zero]
    exact ⟨mul_nonneg (zpow_pos hcN _).le (hϑ_nn _).1, rfl⟩
  have hϑc_F : ∀ ξ : Eucl d, 𝓕 ϑc ξ = 𝓕 ϑ (c_N • ξ) := fun ξ ↦ by
    rw [Real.fourier_eq, Real.fourier_eq]
    have hfun : (fun x : Eucl d ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • ϑc x) =
        fun x : Eucl d ↦ ((c_N ^ (-(d : ℤ)) : ℝ) : ℂ) *
          (𝐞 (-⟪c_N⁻¹ • x, c_N • ξ⟫_ℝ) • ϑ (c_N⁻¹ • x)) := by
      ext x
      have hinner : ⟪c_N⁻¹ • x, c_N • ξ⟫_ℝ = ⟪x, ξ⟫_ℝ := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc,
          inv_mul_cancel₀ hcN.ne', one_mul]
      rw [hinner, Circle.smul_def, Circle.smul_def, smul_eq_mul, smul_eq_mul]
      dsimp only [ϑc]
      ring
    rw [hfun, integral_const_mul,
      Measure.integral_comp_smul volume (fun y : Eucl d ↦ 𝐞 (-⟪y, c_N • ξ⟫_ℝ) • ϑ y) c_N⁻¹]
    rw [finrank_euclideanSpace_fin, inv_pow, inv_inv, abs_of_pos (pow_pos hcN d), zpow_neg,
      zpow_natCast, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_pos hcN d).ne', Complex.ofReal_one, one_mul]
  let M_pref : ℝ := max 1 (C * (c_N * α_N) ^ k)
  let tail : ℝ := (ω α_N) ^ (-2 : ℤ)
  have hper_psi : ∀ ψ : Ψ,
      energyRemainder Ψ N (stepPropagator ψ.1 f) ≤
        M_pref * (ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) * tail := by
    intro ψ
    obtain ⟨ξ_ψ, hξ_ψ⟩ := exists_center_freqRadius_of_isConeAnnulusLocalized hloc ψ
    have hstep1 : energyRemainder Ψ N (stepPropagator ψ.1 f) ≤
        ∫ ξ : Eucl d, ‖(𝓕 (modulusL2 (convL2 f ψ.1)) : L2Signal d) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑc ξ‖ ^ 2) := by
      rw [stepPropagator_apply]
      refine (hinteg_bd (modulusL2 (convL2 f ψ.1))).trans_eq ?_
      exact integral_congr_ae (Eventually.of_forall fun ξ ↦ by dsimp only; rw [hϑc_F])
    have hmal := mallat_integral_le (convL2 f ψ.1) ϑc hϑc_int hϑc_nn ξ_ψ
    have hint_rhs : Integrable (fun ξ : Eucl d ↦
        ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ))‖ ^ 2)) volume := by
      refine hmal.2.1.congr ((fourier_convL2 f ψ.1).mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, norm_mul, mul_pow, hϑc_F]
    have hint_rhs_eq : (∫ ξ : Eucl d, ‖(𝓕 (convL2 f ψ.1) : L2Signal d) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑc (ξ - ξ_ψ)‖ ^ 2)) =
        ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
          (1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ))‖ ^ 2) := by
      refine integral_congr_ae ((fourier_convL2 f ψ.1).mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [hξ, norm_mul, mul_pow, hϑc_F]
    have hconst_int : Integrable (fun ξ : Eucl d ↦
        (M_pref * ω (freqRadius ψ.1) ^ 2 * tail) *
          (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) volume :=
      (integrable_fourier_sq_mul_filter_sq f ψ.1).const_mul _
    have hmono := integral_mono hint_rhs hconst_int fun ξ ↦ by
      by_cases hψ0 : 𝓕 (⇑ψ.1.1) ξ = 0
      · simp [hψ0]
      · have hdist := hξ_ψ ξ (subset_tsupport _ (Function.mem_support.mpr hψ0))
        have hpt := one_sub_fourier_shift_le_of_aux_bound ϑ η hη0 hϑ_rad hC hcN hαN hbound
          hω_pos hω_mono haux_bound hdist
        calc ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
              (1 - ‖𝓕 ϑ (c_N • (ξ - ξ_ψ))‖ ^ 2)
            ≤ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 *
                (M_pref * ω (freqRadius ψ.1) ^ 2 * tail) :=
              mul_le_mul_of_nonneg_left hpt (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = (M_pref * ω (freqRadius ψ.1) ^ 2 * tail) *
                (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) := by ring
    have hconst_eq : (∫ ξ : Eucl d, (M_pref * ω (freqRadius ψ.1) ^ 2 * tail) *
          (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) =
        M_pref * (ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) * tail := by
      rw [integral_const_mul, ← norm_convL2_sq f ψ.1]
      ring
    exact ((hstep1.trans hmal.2.2).trans_eq hint_rhs_eq).trans (hmono.trans_eq hconst_eq)
  have hsumm_lhs : Summable (fun ψ : Ψ ↦ energyRemainder Ψ N (stepPropagator ψ.1 f)) :=
    Summable.of_nonneg_of_le (fun _ ↦ energyRemainder_nonneg Ψ N _)
      (fun ψ ↦ energyRemainder_le_norm_sq χ Ψ (subset_insert χ Ψ) N _)
      (summable_stepPropagator_norm_sq χ Ψ (subset_insert χ Ψ) f).1
  rw [mem_decompSpace_iff] at hf
  have hsumm_rhs : Summable (fun ψ : Ψ ↦
      M_pref * (ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) * tail) :=
    (hf.mul_left M_pref).mul_right tail
  rw [energyRemainder_succ_cons χ Ψ (subset_insert χ Ψ) N f]
  calc ∑' ψ : Ψ, energyRemainder Ψ N (stepPropagator ψ.1 f)
      ≤ ∑' ψ : Ψ, M_pref * (ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) * tail :=
        hsumm_lhs.tsum_le_tsum hper_psi hsumm_rhs
    _ = M_pref * (∑' ψ : Ψ, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) * tail := by
        rw [tsum_mul_right, tsum_mul_left]

/-! ### Theorem 3.9: General Asymptotic and Repaired Explicit Convergence Rates -/

/-- General convergence-rate theorem (`Theorem 3.9`, `thm: Convergence rates for W_N(f)`):
for a cone-annulus localized scattering filter bank $\Psi$, a nonnegative kernel $\vartheta \in
L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$ with $|\widehat{\vartheta}| = \eta(\|\cdot\|_2)$
satisfying $1 - |\widehat{\vartheta}(\xi)|^2 \le C \|\xi\|_2^k$, and a weakly $t^k$-dominated
weight $\omega$, every $f \in \mathcal{D}_\omega(\Psi; L^2(\mathbb{R}^d))$ satisfies
$W_N[\Psi](f) \in \mathcal{O}(\omega^{-2}(\alpha(\gamma, \rho)^{-N}))$. -/
theorem energyRemainder_order_of_isWeaklyDomWeight {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (ϑ : Eucl d → ℂ)
    (hϑ_int : Integrable ϑ volume) (hϑ_l2 : MemLp ϑ 2 volume)
    (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0)
    (η : ℝ → ℝ) (hη_anti : AntitoneOn η (Ici 0)) (hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1)
    (hη0 : η 0 = 1) (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖)
    {k C : ℝ} (_hk : 0 < k) (hC : 0 < C)
    (hbound : ∀ ξ : Eucl d, 1 - ‖𝓕 ϑ ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ k)
    {ω : ℝ → ℝ} (hdom : IsWeaklyDomWeight k ω)
    {f : L2Signal d} (hf : f ∈ decompSpace Ψ ω) :
    IsOrderSeq (fun N ↦ energyRemainder Ψ N f)
      (fun N ↦ (ω (decayFactor γ ρ ^ (-(N : ℤ)))) ^ (-2 : ℤ)) := by
  have hα := decayFactor_mem_Ioo_of_isConeAnnulusLocalized hloc
  let α : ℝ := decayFactor γ ρ
  obtain ⟨C₀, hC₀, hle⟩ := energyRemainder_le_integral χ Ψ hloc ϑ hϑ_int hϑ_l2 hϑ_nn η
    hη_anti hη_range hη0 hϑ_rad
  obtain ⟨N₀, hN₀_ge, haux⟩ := weightAux_le_on_Ioc_of_isWeaklyDomWeight hdom hα.1 hα.2
  have hdom' := hdom
  rw [isWeaklyDomWeight_def] at hdom'
  rcases hdom' with ⟨_, hω_pos, hω_mono, -⟩
  let S_decomp : ℝ := ∑' ψ : Ψ, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2
  let K_pref : ℝ := max 1 (C * (C₀ * α ^ (-2 : ℝ)) ^ k)
  let C_out : ℝ := K_pref * (S_decomp + 1)
  have hS_nn : 0 ≤ S_decomp := tsum_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hC_out : 0 < C_out := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) (by linarith)
  rw [isOrderSeq_iff]
  refine ⟨C_out, hC_out, N₀, by omega, fun N hN ↦ ?_⟩
  have hN3 : 3 ≤ N := hN₀_ge.trans hN
  have hN2 : 2 ≤ N - 1 := by omega
  have hN_succ : (N - 1) + 1 = N := by omega
  let c_N : ℝ := C₀ * α ^ (N - 1 - 1)
  let α_N : ℝ := α ^ (-(N : ℤ))
  have hcN : 0 < c_N := mul_pos hC₀ (pow_pos hα.1 _)
  have hαN : 0 < α_N := zpow_pos hα.1 _
  have hc_prod : c_N * α_N = C₀ * α ^ (-2 : ℝ) := by
    dsimp only [c_N, α_N]
    rw [mul_assoc, ← zpow_natCast α (N - 1 - 1), ← zpow_add₀ hα.1.ne',
      show ((N - 1 - 1 : ℕ) : ℤ) + -(N : ℤ) = (-2 : ℤ) by omega, ← Real.rpow_intCast α (-2 : ℤ)]
    norm_num
  have hstep := step_sum_le_of_integral_bound χ Ψ hloc ϑ hϑ_int hϑ_nn η hη0 hϑ_rad hC hcN hαN
    hbound hω_pos hω_mono (haux N hN) (N - 1) (fun g ↦ (hle g (N - 1) hN2).2) hf
  rw [hN_succ, hc_prod] at hstep
  have hS_le : S_decomp ≤ S_decomp + 1 := by linarith
  have htail_nn : 0 ≤ (ω α_N) ^ (-2 : ℤ) := (zpow_pos (hω_pos α_N hαN) _).le
  have hK_nn : 0 ≤ K_pref := zero_le_one.trans (le_max_left _ _)
  calc energyRemainder Ψ N f
      ≤ K_pref * S_decomp * (ω α_N) ^ (-2 : ℤ) := hstep
    _ ≤ K_pref * (S_decomp + 1) * (ω α_N) ^ (-2 : ℤ) := by gcongr
    _ = C_out * (ω α_N) ^ (-2 : ℤ) := rfl

/-- Repaired explicit convergence-rate bound (`Theorem 3.9`, `Moreover` branch): under the a.e.
window-domination condition $\|\widehat{\vartheta}(\widetilde{C} \xi)\| \le \|\widehat{\chi}(\xi)\|$
and a strongly $t^k$-dominated weight $\omega$, for all
$f \in \mathcal{D}_\omega(\Psi; L^2(\mathbb{R}^d))$ and all $N \ge 2$,
$W_N[\Psi](f) \le \max\{1, C \widetilde{C}^k \alpha^{-2k}\}
(\sum_{\psi \in \Psi} \omega^2(d_\psi) \|f * \psi\|_2^2) \omega^{-2}(\alpha^{-N})$. -/
theorem energyRemainder_le_of_isStronglyDomWeight {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) (ϑ : Eucl d → ℂ)
    (hϑ_int : Integrable ϑ volume)
    (hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0)
    (η : ℝ → ℝ) (hη_anti : AntitoneOn η (Ici 0)) (hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1)
    (hη0 : η 0 = 1) (hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖)
    {k C Ctilde : ℝ} (_hk : 0 < k) (hC : 0 < C)
    (hbound : ∀ ξ : Eucl d, 1 - ‖𝓕 ϑ ξ‖ ^ 2 ≤ C * ‖ξ‖ ^ k)
    (hCtilde : 0 < Ctilde)
    (hle_chi : ∀ ξ : Eucl d, ‖𝓕 ϑ (Ctilde • ξ)‖ ≤ ‖𝓕 (⇑χ.1) ξ‖)
    {ω : ℝ → ℝ} (hdom : IsStronglyDomWeight k ω)
    {f : L2Signal d} (hf : f ∈ decompSpace Ψ ω) {N : ℕ} (hN : 2 ≤ N) :
    let α : ℝ := decayFactor γ ρ
    energyRemainder Ψ N f ≤
      max 1 (C * Ctilde ^ k * α ^ (-2 * k)) *
        (∑' ψ : Ψ, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) *
        (ω (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) := by
  intro α
  have hα := decayFactor_mem_Ioo_of_isConeAnnulusLocalized hloc
  rw [isStronglyDomWeight_iff, isWeaklyDomWeight_def] at hdom
  rcases hdom with ⟨⟨_, hω_pos, hω_mono, -⟩, haux_mono⟩
  have hN1 : 1 ≤ N - 1 := by omega
  have hN_succ : (N - 1) + 1 = N := by omega
  let c_N : ℝ := Ctilde * α ^ (N - 1 - 1)
  let α_N : ℝ := α ^ (-(N : ℤ))
  have hcN : 0 < c_N := mul_pos hCtilde (pow_pos hα.1 _)
  have hαN : 0 < α_N := zpow_pos hα.1 _
  have haux_bd : ∀ t ∈ Ioc 0 α_N, weightAux k ω t ≤ weightAux k ω α_N := fun t ht ↦
    haux_mono ht.1 hαN ht.2
  have hc_pow : (c_N * α_N) ^ k = Ctilde ^ k * α ^ (-2 * k) := by
    have hprod : c_N * α_N = Ctilde * α ^ (-2 : ℝ) := by
      dsimp only [c_N, α_N]
      rw [mul_assoc, ← zpow_natCast α (N - 1 - 1), ← zpow_add₀ hα.1.ne',
        show ((N - 1 - 1 : ℕ) : ℤ) + -(N : ℤ) = (-2 : ℤ) by omega,
        ← Real.rpow_intCast α (-2 : ℤ)]
      norm_num
    rw [hprod, Real.mul_rpow hCtilde.le (Real.rpow_nonneg hα.1.le _),
      ← Real.rpow_mul hα.1.le, show (-2 : ℝ) * k = -2 * k by ring]
  have hinteg : ∀ g : L2Signal d, energyRemainder Ψ (N - 1) g ≤
      ∫ ξ : Eucl d, ‖(𝓕 g : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (c_N • ξ)‖ ^ 2) := fun g ↦
    (energyRemainder_le_integral_of_le χ Ψ hloc ϑ hϑ_int hϑ_nn η hη_anti hη_range hη0
      hϑ_rad hCtilde hle_chi g hN1).2
  have hstep := step_sum_le_of_integral_bound χ Ψ hloc ϑ hϑ_int hϑ_nn η hη0 hϑ_rad hC hcN hαN
    hbound hω_pos hω_mono haux_bd (N - 1) hinteg hf
  rw [hN_succ, hc_pow, ← mul_assoc C (Ctilde ^ k) (α ^ (-2 * k))] at hstep
  exact hstep

/-! ### Lemma 3.11: $\mathcal{F}L_\omega^2(\mathbb{R}^d) \subseteq \mathcal{D}_\omega$ -/

/-- Embedding of the Fourier-weighted $L^2$ space into the decomposition space (`Lemma 3.11`,
`lem: Inclusion relation between Fourier-weighted L2 space and decomp space`): under cone-annulus
localization, for every weakly $t^k$-dominated weight $\omega$ ($k > 0$),
$\mathcal{F}L_\omega^2(\mathbb{R}^d) \subseteq \mathcal{D}_\omega(\Psi; L^2(\mathbb{R}^d))$. -/
theorem fourierWeightedL2_subset_decompSpace {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) {k : ℝ} (_hk : 0 < k) {ω : ℝ → ℝ}
    (hdom : IsWeaklyDomWeight k ω) :
    fourierWeightedL2 d ω ⊆ decompSpace Ψ ω := by
  have hloc' := hloc
  rw [isConeAnnulusLocalized_def] at hloc'
  rcases hloc' with ⟨hκ, _, _, hr_pos, hr_mono, hγ_eq, hγ_pos, Ψpart, _, hΨ_eq, hsupp⟩
  have hdom' := hdom
  rw [isWeaklyDomWeight_def] at hdom'
  rcases hdom' with ⟨_, hω_pos, hω_mono, T, hT, _, haux_mono, _⟩
  have hten_r := tendsto_scale_atTop_of_isConeAnnulusLocalized χ Ψ hloc
  obtain ⟨J, hJ⟩ := eventually_atTop.mp ((eventually_ge_atTop (1 : ℕ)).and
    (hten_r.eventually_ge_atTop T))
  have hJ1 : 1 ≤ J := (hJ J le_rfl).1
  have hTJ : T ≤ r J := (hJ J le_rfl).2
  have hr_ratio : ∀ j ≥ 1, r (j + κ) ≤ γ⁻¹ * r j := fun j hj ↦ by
    have hbdd : BddBelow ((fun i : ℕ ↦ r i / r (i + κ)) '' Ici 1) :=
      ⟨0, by rintro _ ⟨i, hi, rfl⟩; exact div_nonneg (hr_pos i hi).le (hr_pos _ (by omega)).le⟩
    have hle : γ ≤ r j / r (j + κ) := by
      rw [hγ_eq]
      exact csInf_le hbdd ⟨j, mem_Ici.mpr hj, rfl⟩
    have hrjk : 0 < r (j + κ) := hr_pos (j + κ) (by omega)
    have hmul : γ * r (j + κ) ≤ r j := (le_div_iff₀ hrjk).mp hle
    exact (le_inv_mul_iff₀ hγ_pos).mpr hmul
  have hγ_le_one : γ ≤ 1 := by
    have hbdd : BddBelow ((fun i : ℕ ↦ r i / r (i + κ)) '' Ici 1) :=
      ⟨0, by rintro _ ⟨i, hi, rfl⟩; exact div_nonneg (hr_pos i hi).le (hr_pos _ (by omega)).le⟩
    have hle : γ ≤ r 1 / r (1 + κ) := by
      rw [hγ_eq]; exact csInf_le hbdd ⟨1, mem_Ici.mpr le_rfl, rfl⟩
    have hlt : r 1 < r (1 + κ) := hr_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr (by omega)) (by omega)
    exact hle.trans ((div_le_one (hr_pos (1 + κ) (by omega))).mpr hlt.le)
  let C_w : ℝ := max (ω (r (J + κ)) ^ 2 / ω (r 1) ^ 2) (γ ^ (-k))
  have hCw_pos : 0 < C_w := lt_of_lt_of_le (Real.rpow_pos_of_pos hγ_pos _) (le_max_right _ _)
  intro f hf
  rw [mem_fourierWeightedL2_iff] at hf
  rw [mem_decompSpace_iff]
  have hpt_bd : ∀ ψ : Ψ, ∀ ξ : Eucl d, 𝓕 (⇑ψ.1.1) ξ ≠ 0 →
      ω (freqRadius ψ.1) ^ 2 ≤ C_w * ω ‖ξ‖ ^ 2 := by
    intro ψ ξ hξ
    have hψ_ne : ψ.1.1 ≠ 0 := by
      intro h0
      apply hξ
      have hae : (⇑ψ.1.1 : Eucl d → ℂ) =ᵐ[volume] 0 :=
        h0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d))
      rw [fourier_congr_ae hae ξ]
      simp [Real.fourier_eq]
    have hΨ_mem : (ψ.1 : FilterFun d) ∈ ⋃ j ∈ Ici 1, Ψpart j := hΨ_eq ▸ ψ.2
    rw [mem_iUnion₂] at hΨ_mem
    rcases hΨ_mem with ⟨j, hj, hψj⟩
    have hj1 : 1 ≤ j := mem_Ici.mp hj
    rcases hsupp j hj1 ψ.1 hψj with ⟨A, hA⟩
    have hball : tsupport (𝓕 (⇑ψ.1.1)) ⊆ Metric.closedBall (0 : Eucl d) (r (j + κ)) :=
      fun ζ hζ ↦ by
        have hmem := (hA hζ).2
        rw [mem_sphericalShell_zero_iff] at hmem
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hmem.2
    have hrad_pos : 0 < freqRadius ψ.1 := freqRadius_pos_of_ne_zero ψ.1 hψ_ne hball
    have hrad_le : freqRadius ψ.1 ≤ r (j + κ) :=
      freqRadius_le_of_tsupport_subset_closedBall ψ.1 0 (hr_pos (j + κ) (by omega)).le hball
    have hω_rad : ω (freqRadius ψ.1) ^ 2 ≤ ω (r (j + κ)) ^ 2 :=
      pow_le_pow_left₀ (hω_pos _ hrad_pos).le (hω_mono hrad_pos (hr_pos _ (by omega)) hrad_le) 2
    have hξ_mem := (hA (subset_tsupport _ (Function.mem_support.mpr hξ))).2
    rw [mem_sphericalShell_zero_iff] at hξ_mem
    have hrj_le_ξ : r j ≤ ‖ξ‖ := hξ_mem.1
    have hr1_le_ξ : r 1 ≤ ‖ξ‖ :=
      (hr_mono.monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hj1) hj1).trans hrj_le_ξ
    have hξ_pos : 0 < ‖ξ‖ := (hr_pos 1 le_rfl).trans_le hr1_le_ξ
    rcases le_or_gt j J with hjJ | hJj
    · have hmono_Jk : r (j + κ) ≤ r (J + κ) :=
        hr_mono.monotoneOn (mem_Ici.mpr (by omega)) (mem_Ici.mpr (by omega)) (by omega)
      have hω_Jk : ω (r (j + κ)) ^ 2 ≤ ω (r (J + κ)) ^ 2 :=
        pow_le_pow_left₀ (hω_pos _ (hr_pos _ (by omega))).le
          (hω_mono (hr_pos _ (by omega)) (hr_pos _ (by omega)) hmono_Jk) 2
      have hω_r1 : ω (r 1) ^ 2 ≤ ω ‖ξ‖ ^ 2 :=
        pow_le_pow_left₀ (hω_pos _ (hr_pos 1 le_rfl)).le
          (hω_mono (hr_pos 1 le_rfl) hξ_pos hr1_le_ξ) 2
      have hdiv_eq : ω (r (J + κ)) ^ 2 = (ω (r (J + κ)) ^ 2 / ω (r 1) ^ 2) * ω (r 1) ^ 2 :=
        (div_mul_cancel₀ _ (sq_pos_of_pos (hω_pos _ (hr_pos 1 le_rfl))).ne').symm
      calc ω (freqRadius ψ.1) ^ 2
          ≤ ω (r (J + κ)) ^ 2 := hω_rad.trans hω_Jk
        _ = (ω (r (J + κ)) ^ 2 / ω (r 1) ^ 2) * ω (r 1) ^ 2 := hdiv_eq
        _ ≤ C_w * ω ‖ξ‖ ^ 2 := mul_le_mul (le_max_left _ _) hω_r1
            (sq_nonneg _) hCw_pos.le
    · have hTj : T ≤ r j :=
        hTJ.trans (hr_mono.monotoneOn (mem_Ici.mpr hJ1) (mem_Ici.mpr hj1) hJj.le)
      have hrj_le_inv : r j ≤ γ⁻¹ * r j :=
        le_mul_of_one_le_left (hr_pos j hj1).le ((one_le_inv₀ hγ_pos).mpr hγ_le_one)
      have haux_le : weightAux k ω (r j) ≤ weightAux k ω (γ⁻¹ * r j) :=
        haux_mono hTj (hTj.trans hrj_le_inv) hrj_le_inv
      have hinv_r : ω (r (j + κ)) ^ 2 ≤ ω (γ⁻¹ * r j) ^ 2 :=
        pow_le_pow_left₀ (hω_pos _ (hr_pos _ (by omega))).le
          (hω_mono (hr_pos _ (by omega)) (mul_pos (inv_pos.mpr hγ_pos) (hr_pos j hj1))
            (hr_ratio j hj1)) 2
      have hω_inv_le : ω (γ⁻¹ * r j) ^ 2 ≤ γ ^ (-k) * ω (r j) ^ 2 := by
        rw [weightAux_apply, weightAux_apply, zpow_neg, zpow_neg] at haux_le
        norm_cast at haux_le
        rw [Real.mul_rpow (inv_pos.mpr hγ_pos).le (hr_pos j hj1).le,
          Real.inv_rpow hγ_pos.le] at haux_le
        rw [Real.rpow_neg hγ_pos.le]
        have hrjk_pos : 0 < (r j) ^ k := Real.rpow_pos_of_pos (hr_pos j hj1) k
        have hω1_pos' : 0 < ω (r j) := hω_pos _ (hr_pos j hj1)
        have hω2_pos' : 0 < ω (γ⁻¹ * r j) := hω_pos _ (mul_pos (inv_pos.mpr hγ_pos) (hr_pos j hj1))
        have hω1_pos : 0 < ω (r j) ^ 2 := sq_pos_of_pos hω1_pos'
        have hω2_pos : 0 < ω (γ⁻¹ * r j) ^ 2 := sq_pos_of_pos hω2_pos'
        have h1 : ω (γ⁻¹ * r j) ^ 2 * ((r j) ^ k * (ω (r j) ^ 2)⁻¹) ≤
            (γ ^ k)⁻¹ * (r j) ^ k := by
          calc ω (γ⁻¹ * r j) ^ 2 * ((r j) ^ k * (ω (r j) ^ 2)⁻¹)
              ≤ ω (γ⁻¹ * r j) ^ 2 * ((γ ^ k)⁻¹ * (r j) ^ k * (ω (γ⁻¹ * r j) ^ 2)⁻¹) :=
                mul_le_mul_of_nonneg_left haux_le hω2_pos.le
            _ = (γ ^ k)⁻¹ * (r j) ^ k * (ω (γ⁻¹ * r j) ^ 2 * (ω (γ⁻¹ * r j) ^ 2)⁻¹) := by ring
            _ = (γ ^ k)⁻¹ * (r j) ^ k := by rw [mul_inv_cancel₀ hω2_pos.ne', mul_one]
        have h2 := mul_le_mul_of_nonneg_left h1 hω1_pos.le
        have h3 : ω (γ⁻¹ * r j) ^ 2 * (r j) ^ k ≤
            (γ ^ k)⁻¹ * ω (r j) ^ 2 * (r j) ^ k := by
          calc ω (γ⁻¹ * r j) ^ 2 * (r j) ^ k
              = ω (γ⁻¹ * r j) ^ 2 * (r j) ^ k * (ω (r j) ^ 2 * (ω (r j) ^ 2)⁻¹) := by
                rw [mul_inv_cancel₀ hω1_pos.ne', mul_one]
            _ = ω (r j) ^ 2 * (ω (γ⁻¹ * r j) ^ 2 * ((r j) ^ k * (ω (r j) ^ 2)⁻¹)) := by ring
            _ ≤ ω (r j) ^ 2 * ((γ ^ k)⁻¹ * (r j) ^ k) := h2
            _ = (γ ^ k)⁻¹ * ω (r j) ^ 2 * (r j) ^ k := by ring
        exact le_of_mul_le_mul_right h3 hrjk_pos
      have hω_rj_le : ω (r j) ^ 2 ≤ ω ‖ξ‖ ^ 2 :=
        pow_le_pow_left₀ (hω_pos _ (hr_pos j hj1)).le
          (hω_mono (hr_pos j hj1) hξ_pos hrj_le_ξ) 2
      calc ω (freqRadius ψ.1) ^ 2
          ≤ ω (γ⁻¹ * r j) ^ 2 := hω_rad.trans hinv_r
        _ ≤ γ ^ (-k) * ω (r j) ^ 2 := hω_inv_le
        _ ≤ C_w * ω ‖ξ‖ ^ 2 := mul_le_mul (le_max_right _ _) hω_rj_le
            (sq_nonneg _) hCw_pos.le
  have hf_int_sq : Integrable (fun ξ : Eucl d ↦
      ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hfin_bound : ∀ s : Finset Ψ,
      (∑ ψ ∈ s, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) ≤
        C_w * ∫ ξ : Eucl d, ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 := by
    intro s
    have hsum_eq : (∑ ψ ∈ s, ω (freqRadius ψ.1) ^ 2 * ‖convL2 f ψ.1‖ ^ 2) =
        ∫ ξ : Eucl d, ∑ ψ ∈ s,
          ω (freqRadius ψ.1) ^ 2 * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) := by
      have hint : ∀ ψ ∈ s, Integrable (fun ξ : Eucl d ↦
          ω (freqRadius ψ.1) ^ 2 * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) volume :=
        fun ψ _ ↦ (integrable_fourier_sq_mul_filter_sq f ψ.1).const_mul _
      rw [integral_finsetSum s hint]
      exact Finset.sum_congr rfl fun ψ _ ↦ by
        rw [integral_const_mul, ← norm_convL2_sq f ψ.1]
    have hsum_int : Integrable (fun ξ : Eucl d ↦ ∑ ψ ∈ s,
        ω (freqRadius ψ.1) ^ 2 * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) volume :=
      integrable_finsetSum s fun ψ _ ↦ (integrable_fourier_sq_mul_filter_sq f ψ.1).const_mul _
    rw [hsum_eq, ← integral_const_mul]
    refine integral_mono_ae hsum_int (hf_int_sq.const_mul C_w) ?_
    filter_upwards [littlewoodPaley_ae χ Ψ] with ξ hlp
    have hterm_le : ∀ ψ : Ψ,
        ω (freqRadius ψ.1) ^ 2 * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) ≤
          (C_w * ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := by
      intro ψ
      by_cases hψ0 : 𝓕 (⇑ψ.1.1) ξ = 0
      · simp [hψ0]
      · have hbd := hpt_bd ψ ξ hψ0
        have hnorm_ω : ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 =
            ω ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        rw [hnorm_ω]
        calc ω (freqRadius ψ.1) ^ 2 * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)
            ≤ (C_w * ω ‖ξ‖ ^ 2) * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hbd (mul_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = C_w * (ω ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := by ring
    have hsum_le_1 : (∑ ψ ∈ s, ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) ≤ 1 := by
      have hle := sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) hlp
      linarith [sq_nonneg ‖𝓕 (⇑χ.1) ξ‖]
    calc ∑ ψ ∈ s, ω (freqRadius ψ.1) ^ 2 * (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)
        ≤ ∑ ψ ∈ s, (C_w * ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) *
            ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 :=
          Finset.sum_le_sum fun ψ _ ↦ hterm_le ψ
      _ = (C_w * ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) *
            ∑ ψ ∈ s, ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ (C_w * ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) * 1 :=
          mul_le_mul_of_nonneg_left hsum_le_1 (mul_nonneg hCw_pos.le (sq_nonneg _))
      _ = C_w * ‖((ω ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 := mul_one _
  exact summable_of_sum_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) hfin_bound

/-! ### Corollary 3.12: Asymptotic Rates for Sobolev and Logarithmic Sobolev Signals -/

private lemma sobolevH_subset_one {d : ℕ} {s : ℝ} (hs : 1 ≤ s) :
    sobolevH d s ⊆ sobolevH d 1 := by
  intro f hf
  rw [sobolevH_def, mem_fourierWeightedL2_iff] at hf ⊢
  have hcont : Continuous fun ξ : Eucl d ↦ ((sobolevWeight 1 ‖ξ‖ : ℝ) : ℂ) := by
    simp only [sobolevWeight_apply]
    exact Complex.continuous_ofReal.comp
      ((continuous_const.add (continuous_norm.pow 2)).rpow_const fun _ ↦ Or.inr (by norm_num))
  refine hf.mono (hcont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, sobolevWeight_apply,
    sobolevWeight_apply]
  have h1 : 1 ≤ 1 + ‖ξ‖ ^ 2 := by linarith [sq_nonneg ‖ξ‖]
  have hr1 : (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) :=
    Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
  have hpos1 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hpos2 : 0 ≤ (1 + ‖ξ‖ ^ 2) ^ (s / 2) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg hpos1, Real.norm_of_nonneg hpos2]
  exact mul_le_mul_of_nonneg_right hr1 (norm_nonneg _)

/-- Asymptotic scattering energy decay for fractional Sobolev signals (`Corollary 3.12(a)`,
`cor: Decay rates for (Log)Sobolev functions`): for any $s > 0$ and $f \in H^s(\mathbb{R}^d)$,
$W_N[\Psi](f) \in \mathcal{O}(\alpha(\gamma, \rho)^{2 \min\{s, 1\} N})$. -/
theorem energyRemainder_order_sobolevH {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) {s : ℝ} (hs : 0 < s)
    {f : L2Signal d} (hf : f ∈ sobolevH d s) :
    IsOrderSeq (fun N ↦ energyRemainder Ψ N f)
      (fun N ↦ decayFactor γ ρ ^ (2 * min s 1 * (N : ℝ))) := by
  have hα := decayFactor_mem_Ioo_of_isConeAnnulusLocalized hloc
  let α : ℝ := decayFactor γ ρ
  have hα_pos : 0 < α := hα.1
  let η : ℝ → ℝ := fun t ↦ Real.exp (-Real.pi * t ^ 2)
  have hη_anti : AntitoneOn η (Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [η]
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (mem_Ici.mp hx) hxy 2
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1 := fun t _ ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg t])⟩
  have hη0 : η 0 = 1 := by simp [η]
  have hg_rad : ∀ ξ : Eucl d, ‖𝓕 (gaussianKernel d) ξ‖ = η ‖ξ‖ :=
    norm_fourier_gaussianKernel d
  have hg_bd : ∀ ξ : Eucl d, 1 - ‖𝓕 (gaussianKernel d) ξ‖ ^ 2 ≤ (2 * Real.pi) * ‖ξ‖ ^ (2 : ℝ) :=
    fun ξ ↦ by simpa [Real.rpow_two] using one_sub_norm_fourier_gaussianKernel_sq_le d ξ
  rcases lt_or_ge s 1 with hs1 | hs1
  · rw [min_eq_left hs1.le]
    have hdom : IsStronglyDomWeight 2 (sobolevWeight s) :=
      isStronglyDomWeight_sobolevWeight two_pos hs (by linarith)
    have hdom_w : IsWeaklyDomWeight 2 (sobolevWeight s) := (isStronglyDomWeight_iff.mp hdom).1
    rw [sobolevH_def] at hf
    have hf_decomp : f ∈ decompSpace Ψ (sobolevWeight s) :=
      fourierWeightedL2_subset_decompSpace χ Ψ hloc two_pos hdom_w hf
    have hord := energyRemainder_order_of_isWeaklyDomWeight χ Ψ hloc (gaussianKernel d)
      (integrable_gaussianKernel d) (memLp_gaussianKernel d) (gaussianKernel_nonneg d)
      η hη_anti hη_range hη0 hg_rad two_pos (by positivity) hg_bd hdom_w hf_decomp
    rw [isOrderSeq_iff] at hord ⊢
    obtain ⟨C, hC, N₀, hN₀, hbd⟩ := hord
    refine ⟨C, hC, N₀, hN₀, fun N hN ↦ ?_⟩
    have hω_le : (sobolevWeight s (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) ≤ α ^ (2 * s * (N : ℝ)) := by
      have hpos_base : 0 < 1 + (α ^ (-(N : ℤ))) ^ 2 := by positivity
      rw [sobolevWeight_apply, zpow_neg]
      norm_cast
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos_base.le,
        show (s / 2) * (2 : ℕ) = s by norm_num, ← Real.rpow_neg hpos_base.le]
      have hbase_ge : α ^ (-(2 * (N : ℝ))) ≤ 1 + (α ^ (-(N : ℤ))) ^ 2 := by
        have heq : α ^ (-(2 * (N : ℝ))) = (α ^ (-(N : ℤ))) ^ 2 := by
          rw [← Real.rpow_intCast α (-(N : ℤ)), ← Real.rpow_natCast _ 2, ← Real.rpow_mul hα_pos.le]
          congr 1; push_cast; ring
        linarith
      have hr : (1 + (α ^ (-(N : ℤ))) ^ 2) ^ (-s) ≤ (α ^ (-(2 * (N : ℝ)))) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hα_pos _) hbase_ge (by linarith)
      refine hr.trans_eq ?_
      rw [← Real.rpow_mul hα_pos.le]
      congr 1; ring
    exact (hbd N hN).trans (mul_le_mul_of_nonneg_left hω_le hC.le)
  · rw [min_eq_right hs1]
    have hf1 : f ∈ sobolevH d 1 := sobolevH_subset_one hs1 hf
    obtain ⟨C₀, hC₀, hle⟩ := energyRemainder_le_integral χ Ψ hloc (gaussianKernel d)
      (integrable_gaussianKernel d) (memLp_gaussianKernel d) (gaussianKernel_nonneg d)
      η hη_anti hη_range hη0 hg_rad
    have hf1_int : Integrable (fun ξ : Eucl d ↦
        ‖((sobolevWeight 1 ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) volume := by
      rw [sobolevH_def, mem_fourierWeightedL2_iff] at hf1
      exact (memLp_two_iff_integrable_sq_norm hf1.aestronglyMeasurable).mp hf1
    let I₁ : ℝ := ∫ ξ : Eucl d, ‖((sobolevWeight 1 ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2
    have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ sq_nonneg _
    let C_out : ℝ := (2 * Real.pi * C₀ ^ 2 * α ^ (-2 : ℝ)) * (I₁ + 1)
    have hC_out : 0 < C_out :=
      mul_pos (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_pos hC₀))
        (Real.rpow_pos_of_pos hα_pos _)) (by linarith)
    rw [isOrderSeq_iff]
    refine ⟨C_out, hC_out, 2, by omega, fun N hN ↦ ?_⟩
    obtain ⟨hint, hbd⟩ := hle f N hN
    have hconst_int : Integrable (fun ξ : Eucl d ↦
        (2 * Real.pi * C₀ ^ 2 * α ^ (-2 : ℝ) * α ^ (2 * (1 : ℝ) * (N : ℝ))) *
          ‖((sobolevWeight 1 ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2) volume :=
      hf1_int.const_mul _
    have hmono := integral_mono hint hconst_int fun ξ ↦ by
      have hg1 := one_sub_norm_fourier_gaussianKernel_sq_le d ((C₀ * α ^ (N - 1)) • ξ)
      have hnorm : ‖(C₀ * α ^ (N - 1)) • ξ‖ ^ 2 = C₀ ^ 2 * α ^ (2 * (N - 1)) * ‖ξ‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hC₀.le (pow_nonneg hα_pos.le _)),
          mul_pow, mul_pow, ← pow_mul, mul_comm (N - 1) 2]
      have hα_eq : α ^ (2 * (N - 1)) = α ^ (-2 : ℝ) * α ^ (2 * (1 : ℝ) * (N : ℝ)) := by
        rw [← Real.rpow_natCast α (2 * (N - 1)), ← Real.rpow_add hα_pos]
        congr 1
        have hN1 : (N : ℝ) ≥ 2 := by exact_mod_cast hN
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        ring
      have hnorm_ω : ‖((sobolevWeight 1 ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 =
          (1 + ‖ξ‖ ^ 2) * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, sobolevWeight_apply, Real.norm_of_nonneg
          (Real.rpow_nonneg (by positivity) _), mul_pow,
          ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2)]
        norm_num
      have hle_1ξ : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by linarith
      calc ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (gaussianKernel d) ((C₀ * α ^ (N - 1)) • ξ)‖ ^ 2)
          ≤ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
              (2 * Real.pi * (C₀ ^ 2 * α ^ (2 * (N - 1)) * ‖ξ‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (hnorm ▸ hg1) (sq_nonneg _)
        _ = ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
              (2 * Real.pi * (C₀ ^ 2 * (α ^ (-2 : ℝ) * α ^ (2 * (1 : ℝ) * (N : ℝ))) *
                ‖ξ‖ ^ 2)) := by
            rw [hα_eq]
        _ ≤ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 *
              (2 * Real.pi * (C₀ ^ 2 * (α ^ (-2 : ℝ) * α ^ (2 * (1 : ℝ) * (N : ℝ))) *
                (1 + ‖ξ‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hle_1ξ
                  (mul_nonneg (sq_nonneg _)
                    (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg hα_pos.le _))))
                (by positivity))
              (sq_nonneg _)
        _ = (2 * Real.pi * C₀ ^ 2 * α ^ (-2 : ℝ) * α ^ (2 * (1 : ℝ) * (N : ℝ))) *
              ‖((sobolevWeight 1 ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ‖ ^ 2 := by
            rw [hnorm_ω]; ring
    rw [integral_const_mul] at hmono
    have hcoeff_nn : 0 ≤ 2 * Real.pi * C₀ ^ 2 * α ^ (-2 : ℝ) * α ^ (2 * (1 : ℝ) * (N : ℝ)) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg two_pos.le Real.pi_pos.le) (sq_nonneg _))
        (Real.rpow_nonneg hα_pos.le _)) (Real.rpow_nonneg hα_pos.le _)
    calc energyRemainder Ψ N f
        ≤ (2 * Real.pi * C₀ ^ 2 * α ^ (-2 : ℝ) * α ^ (2 * (1 : ℝ) * (N : ℝ))) * I₁ :=
          hbd.trans hmono
      _ ≤ (2 * Real.pi * C₀ ^ 2 * α ^ (-2 : ℝ) * α ^ (2 * (1 : ℝ) * (N : ℝ))) * (I₁ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) hcoeff_nn
      _ = C_out * α ^ (2 * (1 : ℝ) * (N : ℝ)) := by dsimp only [C_out]; ring

/-- Asymptotic scattering energy decay for logarithmic Sobolev signals (`Corollary 3.12(b)`,
`cor: Decay rates for (Log)Sobolev functions`): for any $s > 0$ and
$f \in H^s_{\log}(\mathbb{R}^d)$, $W_N[\Psi](f) \in \mathcal{O}(N^{-2 s})$. -/
theorem energyRemainder_order_logSobolevH {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) {s : ℝ} (hs : 0 < s)
    {f : L2Signal d} (hf : f ∈ logSobolevH d s) :
    IsOrderSeq (fun N ↦ energyRemainder Ψ N f) (fun N : ℕ ↦ (N : ℝ) ^ (-2 * s)) := by
  have hα := decayFactor_mem_Ioo_of_isConeAnnulusLocalized hloc
  let α : ℝ := decayFactor γ ρ
  have hα_pos : 0 < α := hα.1
  let η : ℝ → ℝ := fun t ↦ Real.exp (-Real.pi * t ^ 2)
  have hη_anti : AntitoneOn η (Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [η]
    have hsq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (mem_Ici.mp hx) hxy 2
    exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1 := fun t _ ↦
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg t])⟩
  have hη0 : η 0 = 1 := by simp [η]
  have hg_rad : ∀ ξ : Eucl d, ‖𝓕 (gaussianKernel d) ξ‖ = η ‖ξ‖ :=
    norm_fourier_gaussianKernel d
  have hg_bd : ∀ ξ : Eucl d, 1 - ‖𝓕 (gaussianKernel d) ξ‖ ^ 2 ≤ (2 * Real.pi) * ‖ξ‖ ^ (2 : ℝ) :=
    fun ξ ↦ by simpa [Real.rpow_two] using one_sub_norm_fourier_gaussianKernel_sq_le d ξ
  have hdom : IsWeaklyDomWeight 2 (logSobolevWeight s) :=
    isWeaklyDomWeight_logSobolevWeight two_pos hs
  rw [logSobolevH_def] at hf
  have hf_decomp : f ∈ decompSpace Ψ (logSobolevWeight s) :=
    fourierWeightedL2_subset_decompSpace χ Ψ hloc two_pos hdom hf
  have hord := energyRemainder_order_of_isWeaklyDomWeight χ Ψ hloc (gaussianKernel d)
    (integrable_gaussianKernel d) (memLp_gaussianKernel d) (gaussianKernel_nonneg d)
    η hη_anti hη_range hη0 hg_rad two_pos (by positivity) hg_bd hdom hf_decomp
  rw [isOrderSeq_iff] at hord ⊢
  obtain ⟨C, hC, N₀, hN₀, hbd⟩ := hord
  have hlog_α_pos : 0 < Real.log α⁻¹ := Real.log_pos ((one_lt_inv₀ hα_pos).mpr hα.2)
  let K_log : ℝ := (Real.log α⁻¹) ^ (-2 * s)
  have hK_log_pos : 0 < K_log := Real.rpow_pos_of_pos hlog_α_pos _
  refine ⟨C * K_log, mul_pos hC hK_log_pos, max N₀ 1, by omega, fun N hN ↦ ?_⟩
  have hN_ge : N₀ ≤ N := (le_max_left _ _).trans hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_right N₀ 1).trans hN
  have hN_pos : 0 < (N : ℝ) := zero_lt_one.trans_le hN1
  have hω_le : (logSobolevWeight s (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) ≤
      K_log * (N : ℝ) ^ (-2 * s) := by
    have hlog_ge : (N : ℝ) * Real.log α⁻¹ ≤ Real.log (Real.exp 1 + α ^ (-(N : ℤ))) := by
      have hpow_eq : (α⁻¹) ^ N = α ^ (-(N : ℤ)) := by rw [← zpow_natCast, inv_zpow, zpow_neg]
      have hpow_le : (α⁻¹) ^ N ≤ Real.exp 1 + α ^ (-(N : ℤ)) := by
        rw [hpow_eq]; linarith [Real.exp_pos 1]
      calc (N : ℝ) * Real.log α⁻¹ = Real.log ((α⁻¹) ^ N) := by rw [Real.log_pow]
        _ ≤ Real.log (Real.exp 1 + α ^ (-(N : ℤ))) :=
          Real.log_le_log (pow_pos (inv_pos.mpr hα_pos) N) hpow_le
    have hlog_pos : 0 < (N : ℝ) * Real.log α⁻¹ := mul_pos hN_pos hlog_α_pos
    have hr := Real.rpow_le_rpow_of_nonpos hlog_pos hlog_ge (by linarith : -2 * s ≤ 0)
    have hbase_log_pos : 0 < Real.log (Real.exp 1 + α ^ (-(N : ℤ))) := hlog_pos.trans_le hlog_ge
    rw [logSobolevWeight_apply, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_log_pos.le,
      ← Real.rpow_neg hbase_log_pos.le, Nat.cast_ofNat, show -(s * 2) = -2 * s by ring]
    refine hr.trans_eq ?_
    rw [Real.mul_rpow hN_pos.le hlog_α_pos.le, mul_comm]
  calc energyRemainder Ψ N f
      ≤ C * (logSobolevWeight s (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) := hbd N hN_ge
    _ ≤ C * (K_log * (N : ℝ) ^ (-2 * s)) := mul_le_mul_of_nonneg_left hω_le hC.le
    _ = (C * K_log) * (N : ℝ) ^ (-2 * s) := by ring

/-! ### Remark 3.13: Explicit Bounds via Euclid's Hat Radial Truncated Power Kernel -/

private lemma floor_half_add_one_eq (d : ℕ) :
    (⌊(d : ℝ) / 2⌋ : ℝ) + 1 = ((d / 2 + 1 : ℕ) : ℝ) := by
  have hfl : ⌊(d : ℝ) / 2⌋ = ((d / 2 : ℕ) : ℤ) := by
    rw [Int.floor_eq_iff]
    constructor
    · exact (le_div_iff₀ (by positivity : (0 : ℝ) < 2)).mpr
        (by exact_mod_cast (by omega : d / 2 * 2 ≤ d))
    · exact (div_lt_iff₀ (by positivity : (0 : ℝ) < 2)).mpr
        (by exact_mod_cast (by omega : d < (d / 2 + 1) * 2))
  rw [hfl, Int.cast_natCast, Nat.cast_add, Nat.cast_one]

private lemma one_sub_radialTruncatedPower_sq_le (d : ℕ) (ξ : Eucl d) :
    1 - (FourierAnalysis.radialTruncatedPower (Eucl d) ((d / 2 + 1 : ℕ) : ℝ) ξ) ^ 2 ≤
      2 * ((d / 2 + 1 : ℕ) : ℝ) * ‖ξ‖ := by
  let ℓ : ℕ := d / 2 + 1
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  by_cases h1 : 1 ≤ ‖ξ‖
  · rw [FourierAnalysis.radialTruncatedPower_of_one_le_norm hℓ_pos h1,
      zero_pow two_ne_zero, sub_zero]
    have h2ℓ : (1 : ℝ) ≤ 2 * (ℓ : ℝ) := by
      have : (1 : ℕ) ≤ ℓ := by dsimp only [ℓ]; omega
      have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast this
      linarith
    nlinarith
  · push Not at h1
    rw [FourierAnalysis.radialTruncatedPower_of_norm_le_one (ℓ : ℝ) h1.le]
    have hnorm_nn : 0 ≤ ‖ξ‖ := norm_nonneg ξ
    have hsub_nn : 0 ≤ 1 - ‖ξ‖ := by linarith
    have hpow_eq : ((1 - ‖ξ‖) ^ (ℓ : ℝ)) ^ 2 = (1 - ‖ξ‖) ^ (2 * ℓ) := by
      rw [Real.rpow_natCast (1 - ‖ξ‖) ℓ, ← pow_mul, mul_comm ℓ 2]
    have hbern : 1 - ((2 * ℓ : ℕ) : ℝ) * ‖ξ‖ ≤ (1 - ‖ξ‖) ^ (2 * ℓ) := by
      have h := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -‖ξ‖) (2 * ℓ)
      simpa only [← sub_eq_add_neg, mul_neg] using h
    rw [hpow_eq]
    push_cast at hbern
    linarith

private lemma radialTruncatedPower_ae_gap_le {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) :
    let ℓ : ℕ := d / 2 + 1
    ∀ᵐ ξ : Eucl d ∂volume,
      (FourierAnalysis.radialTruncatedPower (Eucl d) (ℓ : ℝ) ((r 1)⁻¹ • ξ)) ^ 2 ≤
        ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
  intro ℓ
  have hℓ_pos : (0 : ℝ) < ℓ := by positivity
  have hr₁ : 0 < r 1 := by
    rw [isConeAnnulusLocalized_def] at hloc
    exact hloc.2.2.2.1 1 le_rfl
  filter_upwards [(frequencyGap_ae_vanish χ Ψ hloc).2] with ξ hξ_ball
  by_cases hmem : ξ ∈ Metric.ball (0 : Eucl d) (r 1)
  · rw [hξ_ball hmem]
    exact pow_le_one₀ (FourierAnalysis.radialTruncatedPower_nonneg _ _ _)
      (FourierAnalysis.radialTruncatedPower_le_one hℓ_pos.le _)
  · have hle : r 1 ≤ ‖ξ‖ := by simpa [Metric.mem_ball, dist_zero_right] using hmem
    have hnorm1 : 1 ≤ ‖(r 1)⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₁.le), ← div_eq_inv_mul,
        one_le_div hr₁]
      exact hle
    rw [FourierAnalysis.radialTruncatedPower_of_one_le_norm hℓ_pos hnorm1,
      zero_pow two_ne_zero]
    exact sq_nonneg _

private lemma rpow_le_rpow_theta {t θ : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) : t ≤ t ^ θ := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp [hθ0.ne']
  · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge ht_pos ht1 hθ1

/-- Explicit non-asymptotic Sobolev convergence bound (`Remark 3.13(a)`): using Euclid's hat
radial truncated power kernel $\widehat{\vartheta}(\xi) = (1 - \|\xi\|_2)_+^{\lfloor d/2 \rfloor
+ 1}$, for all $s > 0$, $f \in H^s(\mathbb{R}^d)$, and $N \in \mathbb{N}$,
$W_N[\Psi](f) \le \max\{1, \frac{2(\lfloor d/2 \rfloor + 1)}{\alpha r_1}\}
\|f\|_{H^s(\mathbb{R}^d)}^2 \alpha^{\min\{2s, 1\} N}$. -/
theorem energyRemainder_le_sobolev_explicit {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) {s : ℝ} (hs : 0 < s)
    {f : L2Signal d} (hf : f ∈ sobolevH d s) (N : ℕ) :
    let α : ℝ := decayFactor γ ρ
    energyRemainder Ψ N f ≤
      max 1 (2 * ((⌊(d : ℝ) / 2⌋ : ℝ) + 1) / (α * r 1)) *
        sobolevNormSq s f * α ^ (min (2 * s) 1 * (N : ℝ)) := by
  intro α
  rw [floor_half_add_one_eq d]
  have hα := decayFactor_mem_Ioo_of_isConeAnnulusLocalized hloc
  have hα_pos : 0 < α := hα.1
  have hr₁ : 0 < r 1 := by
    rw [isConeAnnulusLocalized_def] at hloc
    exact hloc.2.2.2.1 1 le_rfl
  let ℓ : ℕ := d / 2 + 1
  let θ : ℝ := min (2 * s) 1
  have hθ0 : 0 < θ := lt_min (by linarith) zero_lt_one
  have hθ1 : θ ≤ 1 := min_le_right _ _
  have hθ_2s : θ ≤ 2 * s := min_le_left _ _
  have hM_ge1 : 1 ≤ max 1 (2 * (ℓ : ℝ) / (α * r 1)) := le_max_left _ _
  have hf_int : Integrable (fun ξ : Eucl d ↦
      sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) volume := by
    rw [sobolevH_def, mem_fourierWeightedL2_iff] at hf
    have h2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    refine h2.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hsobolev_ge : ∀ ξ : Eucl d, ‖ξ‖ ^ θ ≤ sobolevWeight s ‖ξ‖ ^ 2 := fun ξ ↦ by
    rw [sobolevWeight_apply]
    have h1 : 0 ≤ 1 + ‖ξ‖ ^ 2 := by positivity
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul h1, show (s / 2) * (2 : ℕ) = s by norm_num]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with h0 | hpos
    · rw [← h0, Real.zero_rpow hθ0.ne']
      exact Real.rpow_nonneg (by positivity) s
    · have hpow_sq : ‖ξ‖ ^ θ = (‖ξ‖ ^ 2) ^ (θ / 2) := by
        rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul hpos.le,
          show (2 : ℕ) * (θ / 2) = θ by push_cast; ring]
      rw [hpow_sq]
      have hbase_le : ‖ξ‖ ^ 2 ≤ 1 + ‖ξ‖ ^ 2 := by linarith
      have hstep1 : (‖ξ‖ ^ 2) ^ (θ / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ (θ / 2) :=
        Real.rpow_le_rpow (sq_nonneg _) hbase_le (by linarith)
      have hstep2 : (1 + ‖ξ‖ ^ 2) ^ (θ / 2) ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
        Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg ‖ξ‖]) (by linarith)
      exact hstep1.trans hstep2
  cases N with
  | zero =>
    rw [energyRemainder_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one,
      ← Lp.norm_fourier_eq f, norm_sq_l2Signal, sobolevNormSq_def, fourierWeightedNormSq_def]
    have hnorm_le : (∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) ≤
        ∫ ξ : Eucl d, sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 := by
      refine integral_mono (integrable_norm_sq_l2Signal (𝓕 f)) hf_int fun ξ ↦ ?_
      have h1 : 1 ≤ sobolevWeight s ‖ξ‖ ^ 2 := by
        rw [sobolevWeight_apply, ← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 1 + ‖ξ‖ ^ 2),
          show (s / 2) * (2 : ℕ) = s by norm_num]
        exact Real.one_le_rpow (by linarith [sq_nonneg ‖ξ‖]) hs.le
      exact le_mul_of_one_le_left (sq_nonneg _) h1
    have hsob_nn : 0 ≤ ∫ ξ : Eucl d, sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 :=
      integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    calc ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2
        ≤ ∫ ξ : Eucl d, sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 := hnorm_le
      _ ≤ max 1 (2 * (ℓ : ℝ) / (α * r 1)) *
            ∫ ξ : Eucl d, sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 :=
          le_mul_of_one_le_left hsob_nn hM_ge1
  | succ m =>
    let N : ℕ := m + 1
    have hN : 1 ≤ N := by omega
    obtain ⟨ϑ₀, _, hϑ₀_nn, hϑ₀_int, _, hϑ₀_F⟩ :=
      FourierAnalysis.exists_nonneg_integrable_fourier_eq_radialTruncatedPower d ℓ le_rfl
    let ϑ : Eucl d → ℂ := fun x ↦ (ϑ₀ x : ℂ)
    have hϑ_int : Integrable ϑ volume := Complex.ofRealCLM.integrable_comp hϑ₀_int
    have hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0 := fun x ↦ ⟨hϑ₀_nn x, rfl⟩
    let η : ℝ → ℝ := fun t ↦ (max 0 (1 - t)) ^ (ℓ : ℝ)
    have hη_anti : AntitoneOn η (Ici 0) := fun x hx y hy hxy ↦ by
      dsimp only [η]
      exact Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left 0 (sub_le_sub_left hxy 1))
        (by positivity)
    have hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1 := fun t _ ↦
      ⟨Real.rpow_nonneg (le_max_left _ _) _,
        Real.rpow_le_one (le_max_left _ _) (max_le zero_le_one (by linarith [show 0 ≤ t from ‹_›]))
          (by positivity)⟩
    have hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖ := fun ξ ↦ by
      rw [hϑ₀_F ξ, Complex.norm_real,
        Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ ξ),
        FourierAnalysis.radialTruncatedPower_apply]
    have hae_gap : ∀ᵐ ξ : Eucl d ∂volume, ‖𝓕 ϑ ((r 1)⁻¹ • ξ)‖ ^ 2 ≤ ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
      filter_upwards [radialTruncatedPower_ae_gap_le χ Ψ hloc] with ξ hξ
      rwa [hϑ₀_F, Complex.norm_real,
        Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ _)]
    obtain ⟨hint, hbd⟩ := energyRemainder_le_integral_of_ae_gap_le χ Ψ hloc ϑ hϑ_int hϑ_nn η
      hη_anti hη_range hϑ_rad (inv_pos.mpr hr₁) hae_gap f hN
    let C_pre : ℝ := max 1 (2 * (ℓ : ℝ) / (α * r 1))
    have hC_pre_nn : 0 ≤ C_pre := zero_le_one.trans (le_max_left _ _)
    have hrhs_int : Integrable (fun ξ : Eucl d ↦
        C_pre * α ^ (θ * (N : ℝ)) * (sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2))
        volume := hf_int.const_mul _
    have hmono := integral_mono hint hrhs_int fun ξ ↦ by
      have hF_norm : ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ =
          FourierAnalysis.radialTruncatedPower (Eucl d) ℓ (((r 1)⁻¹ * α ^ (N - 1)) • ξ) := by
        rw [hϑ₀_F, Complex.norm_real,
          Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ _)]
      have h1sub : 1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2 ≤
          C_pre * sobolevWeight s ‖ξ‖ ^ 2 * α ^ (θ * (N : ℝ)) := by
        by_cases hsmall : ‖ξ‖ ≤ α ^ (-(N : ℤ))
        · have hbound1 := one_sub_radialTruncatedPower_sq_le d (((r 1)⁻¹ * α ^ (N - 1)) • ξ)
          have hnorm : ‖((r 1)⁻¹ * α ^ (N - 1)) • ξ‖ = (r 1)⁻¹ * α ^ (N - 1) * ‖ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hr₁.le)
              (pow_nonneg hα_pos.le _)), mul_assoc]
          have hαN_pow : α ^ (N - 1) = α⁻¹ * α ^ N := by
            have : (N : ℕ) = (N - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ', ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
          have hscaled_le1 : α ^ N * ‖ξ‖ ≤ 1 := by
            calc α ^ N * ‖ξ‖ ≤ α ^ N * α ^ (-(N : ℤ)) :=
                  mul_le_mul_of_nonneg_left hsmall (pow_nonneg hα_pos.le _)
              _ = 1 := by rw [← zpow_natCast α N, ← zpow_add₀ hα_pos.ne', add_neg_cancel, zpow_zero]
          have hrpow_le := rpow_le_rpow_theta (mul_nonneg (pow_nonneg hα_pos.le _) (norm_nonneg ξ))
            hscaled_le1 hθ0 hθ1
          have hθ_eq : (α ^ N * ‖ξ‖) ^ θ = α ^ (θ * (N : ℝ)) * ‖ξ‖ ^ θ := by
            rw [Real.mul_rpow (pow_nonneg hα_pos.le N) (norm_nonneg ξ),
              ← Real.rpow_natCast α N, ← Real.rpow_mul hα_pos.le, mul_comm (N : ℝ) θ]
          calc 1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2
              ≤ (2 * (ℓ : ℝ) / (α * r 1)) * (α ^ N * ‖ξ‖) := by
                rw [hF_norm]
                exact hbound1.trans_eq (by rw [hnorm, hαN_pow]; ring)
            _ ≤ C_pre * (α ^ (θ * (N : ℝ)) * ‖ξ‖ ^ θ) := by
                refine mul_le_mul (le_max_right _ _) (hrpow_le.trans_eq hθ_eq)
                  (mul_nonneg (pow_nonneg hα_pos.le _) (norm_nonneg _)) hC_pre_nn
            _ ≤ C_pre * (α ^ (θ * (N : ℝ)) * sobolevWeight s ‖ξ‖ ^ 2) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hsobolev_ge ξ) (Real.rpow_nonneg hα_pos.le _))
                  hC_pre_nn
            _ = C_pre * sobolevWeight s ‖ξ‖ ^ 2 * α ^ (θ * (N : ℝ)) := by ring
        · push Not at hsmall
          have hαN_lt : α ^ (-(N : ℤ)) < ‖ξ‖ := hsmall
          have h1 : 1 ≤ α ^ N * ‖ξ‖ := by
            have h := mul_le_mul_of_nonneg_left hαN_lt.le (pow_nonneg hα_pos.le N)
            rwa [← zpow_natCast α N, ← zpow_add₀ hα_pos.ne', add_neg_cancel, zpow_zero] at h
          have h1θ : 1 ≤ (α ^ N * ‖ξ‖) ^ θ := Real.one_le_rpow h1 hθ0.le
          have hθ_eq : (α ^ N * ‖ξ‖) ^ θ = α ^ (θ * (N : ℝ)) * ‖ξ‖ ^ θ := by
            rw [Real.mul_rpow (pow_nonneg hα_pos.le N) (norm_nonneg ξ),
              ← Real.rpow_natCast α N, ← Real.rpow_mul hα_pos.le, mul_comm (N : ℝ) θ]
          have hsub : 1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2 ≤ 1 := by
            linarith [sq_nonneg ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖]
          calc 1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2
              ≤ 1 := hsub
            _ ≤ 1 * (α ^ (θ * (N : ℝ)) * ‖ξ‖ ^ θ) := by linarith [h1θ.trans_eq hθ_eq]
            _ ≤ C_pre * (α ^ (θ * (N : ℝ)) * sobolevWeight s ‖ξ‖ ^ 2) :=
                mul_le_mul (le_max_left _ _)
                  (mul_le_mul_of_nonneg_left (hsobolev_ge ξ) (Real.rpow_nonneg hα_pos.le _))
                  (mul_nonneg (Real.rpow_nonneg hα_pos.le _) (Real.rpow_nonneg (norm_nonneg _) _))
                  hC_pre_nn
            _ = C_pre * sobolevWeight s ‖ξ‖ ^ 2 * α ^ (θ * (N : ℝ)) := by ring
      calc ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2)
          ≤ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (C_pre * sobolevWeight s ‖ξ‖ ^ 2 * α ^ (θ * (N : ℝ))) :=
            mul_le_mul_of_nonneg_left h1sub (sq_nonneg _)
        _ = C_pre * α ^ (θ * (N : ℝ)) * (sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) :=
            by ring
    rw [integral_const_mul] at hmono
    rw [sobolevNormSq_def, fourierWeightedNormSq_def]
    calc energyRemainder Ψ N f
        ≤ C_pre * α ^ (θ * (N : ℝ)) *
            ∫ ξ : Eucl d, sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 :=
          hbd.trans hmono
      _ = C_pre * (∫ ξ : Eucl d, sobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) *
            α ^ (θ * (N : ℝ)) := by ring

/-- Explicit non-asymptotic logarithmic Sobolev convergence bound (`Remark 3.13(b)`): using
Euclid's hat radial truncated power kernel, for all $s > 0$, $f \in H^s_{\log}(\mathbb{R}^d)$,
and $N \ge 1$,
$W_N[\Psi](f) \le \max\{1, \frac{2(\lfloor d/2 \rfloor + 1)}{\alpha r_1}\}
\ln^{-\min\{2s, 1\}}(\alpha^{-1}) \|f\|_{H^s_{\log}(\mathbb{R}^d)}^2 N^{-\min\{2s, 1\}}$. -/
theorem energyRemainder_le_logSobolev_explicit {d : ℕ} [NeZero d] (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) [IsScatteringFilterBank χ Ψ] {κ : ℕ} {r : ℕ → ℝ} {γ ρ : ℝ}
    (hloc : IsConeAnnulusLocalized Ψ κ r γ ρ) {s : ℝ} (hs : 0 < s)
    {f : L2Signal d} (hf : f ∈ logSobolevH d s) {N : ℕ} (hN : 1 ≤ N) :
    let α : ℝ := decayFactor γ ρ
    energyRemainder Ψ N f ≤
      max 1 (2 * ((⌊(d : ℝ) / 2⌋ : ℝ) + 1) / (α * r 1)) *
        (Real.log α⁻¹) ^ (-min (2 * s) 1) *
        logSobolevNormSq s f * (N : ℝ) ^ (-min (2 * s) 1) := by
  intro α
  rw [floor_half_add_one_eq d]
  have hα := decayFactor_mem_Ioo_of_isConeAnnulusLocalized hloc
  have hα_pos : 0 < α := hα.1
  have hr₁ : 0 < r 1 := by
    rw [isConeAnnulusLocalized_def] at hloc
    exact hloc.2.2.2.1 1 le_rfl
  let ℓ : ℕ := d / 2 + 1
  let θ : ℝ := min (2 * s) 1
  let s' : ℝ := θ / 2
  have hθ0 : 0 < θ := lt_min (by linarith) zero_lt_one
  have hθ1 : θ ≤ 1 := min_le_right _ _
  have hθ_2s : θ ≤ 2 * s := min_le_left _ _
  have hs'0 : 0 < s' := by dsimp only [s']; linarith
  have hdom' : IsStronglyDomWeight 1 (logSobolevWeight s') :=
    isStronglyDomWeight_logSobolevWeight zero_lt_one hs'0 (by dsimp only [s']; linarith)
  have haux_mono : MonotoneOn (weightAux 1 (logSobolevWeight s')) (Ioi 0) :=
    (isStronglyDomWeight_iff.mp hdom').2
  obtain ⟨ϑ₀, _, hϑ₀_nn, hϑ₀_int, _, hϑ₀_F⟩ :=
    FourierAnalysis.exists_nonneg_integrable_fourier_eq_radialTruncatedPower d ℓ le_rfl
  let ϑ : Eucl d → ℂ := fun x ↦ (ϑ₀ x : ℂ)
  have hϑ_int : Integrable ϑ volume := Complex.ofRealCLM.integrable_comp hϑ₀_int
  have hϑ_nn : ∀ x : Eucl d, 0 ≤ (ϑ x).re ∧ (ϑ x).im = 0 := fun x ↦ ⟨hϑ₀_nn x, rfl⟩
  let η : ℝ → ℝ := fun t ↦ (max 0 (1 - t)) ^ (ℓ : ℝ)
  have hη_anti : AntitoneOn η (Ici 0) := fun x hx y hy hxy ↦ by
    dsimp only [η]
    exact Real.rpow_le_rpow (le_max_left _ _) (max_le_max_left 0 (sub_le_sub_left hxy 1))
      (by positivity)
  have hη_range : ∀ t ≥ 0, η t ∈ Icc 0 1 := fun t _ ↦
    ⟨Real.rpow_nonneg (le_max_left _ _) _,
      Real.rpow_le_one (le_max_left _ _) (max_le zero_le_one (by linarith [show 0 ≤ t from ‹_›]))
        (by positivity)⟩
  have hϑ_rad : ∀ ξ : Eucl d, ‖𝓕 ϑ ξ‖ = η ‖ξ‖ := fun ξ ↦ by
    rw [hϑ₀_F ξ, Complex.norm_real,
      Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ ξ),
      FourierAnalysis.radialTruncatedPower_apply]
  have hae_gap : ∀ᵐ ξ : Eucl d ∂volume, ‖𝓕 ϑ ((r 1)⁻¹ • ξ)‖ ^ 2 ≤ ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
    filter_upwards [radialTruncatedPower_ae_gap_le χ Ψ hloc] with ξ hξ
    rwa [hϑ₀_F, Complex.norm_real,
      Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ _)]
  obtain ⟨hint, hbd⟩ := energyRemainder_le_integral_of_ae_gap_le χ Ψ hloc ϑ hϑ_int hϑ_nn η
    hη_anti hη_range hϑ_rad (inv_pos.mpr hr₁) hae_gap f hN
  have hf_int : Integrable (fun ξ : Eucl d ↦
      logSobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) volume := by
    rw [logSobolevH_def, mem_fourierWeightedL2_iff] at hf
    have h2 := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
    refine h2.congr (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hlog_α_pos : 0 < Real.log α⁻¹ := Real.log_pos ((one_lt_inv₀ hα_pos).mpr hα.2)
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hαN_pos : 0 < α ^ (-(N : ℤ)) := zpow_pos hα_pos _
  have hlog_sub : 1 ≤ Real.log (Real.exp 1 + α ^ (-(N : ℤ))) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + α ^ (-(N : ℤ))) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog_ge : (N : ℝ) * Real.log α⁻¹ ≤ Real.log (Real.exp 1 + α ^ (-(N : ℤ))) := by
    have hpow_eq : (α⁻¹) ^ N = α ^ (-(N : ℤ)) := by rw [← zpow_natCast, inv_zpow, zpow_neg]
    calc (N : ℝ) * Real.log α⁻¹ = Real.log ((α⁻¹) ^ N) := by rw [Real.log_pow]
      _ ≤ Real.log (Real.exp 1 + α ^ (-(N : ℤ))) :=
        Real.log_le_log (pow_pos (inv_pos.mpr hα_pos) N)
          (by rw [hpow_eq]; linarith [Real.exp_pos 1])
  have hω_inv_le : (logSobolevWeight s' (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) ≤
      (Real.log α⁻¹) ^ (-θ) * (N : ℝ) ^ (-θ) := by
    have hL_pos : 0 < Real.log (Real.exp 1 + α ^ (-(N : ℤ))) := zero_lt_one.trans_le hlog_sub
    have hr := Real.rpow_le_rpow_of_nonpos (mul_pos hN_pos hlog_α_pos) hlog_ge
      (by linarith : -θ ≤ 0)
    rw [logSobolevWeight_apply, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_neg hL_pos.le,
      Nat.cast_ofNat, show -(s' * 2) = -θ by dsimp only [s']; ring]
    refine hr.trans_eq ?_
    rw [Real.mul_rpow hN_pos.le hlog_α_pos.le, mul_comm]
  have hω_sq_le : ∀ t ≥ 0, logSobolevWeight s' t ^ 2 ≤ logSobolevWeight s t ^ 2 := fun t ht ↦ by
    have hL1 : 1 ≤ Real.log (Real.exp 1 + t) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + t) := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hL_pos : 0 < Real.log (Real.exp 1 + t) := zero_lt_one.trans_le hL1
    rw [logSobolevWeight_apply, logSobolevWeight_apply, ← Real.rpow_natCast _ 2,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hL_pos.le, ← Real.rpow_mul hL_pos.le,
      Nat.cast_ofNat, show s' * 2 = θ by dsimp only [s']; ring]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  let C_pre : ℝ := max 1 (2 * (ℓ : ℝ) / (α * r 1))
  have hC_pre_nn : 0 ≤ C_pre := zero_le_one.trans (le_max_left _ _)
  let factor : ℝ := C_pre * (Real.log α⁻¹) ^ (-θ) * (N : ℝ) ^ (-θ)
  have hrhs_int : Integrable (fun ξ : Eucl d ↦
      factor * (logSobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2)) volume :=
    hf_int.const_mul _
  have hmono := integral_mono hint hrhs_int fun ξ ↦ by
    have hF_norm : ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ =
        FourierAnalysis.radialTruncatedPower (Eucl d) ℓ (((r 1)⁻¹ * α ^ (N - 1)) • ξ) := by
      rw [hϑ₀_F, Complex.norm_real,
        Real.norm_of_nonneg (FourierAnalysis.radialTruncatedPower_nonneg (Eucl d) ℓ _)]
    have h1sub : 1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2 ≤
        factor * logSobolevWeight s ‖ξ‖ ^ 2 := by
      have hω'_pos : ∀ t ≥ 0, 0 < logSobolevWeight s' t := fun t ht ↦ by
        rw [logSobolevWeight_apply]
        have hL : 0 < Real.log (Real.exp 1 + t) := by
          calc (0 : ℝ) < 1 := zero_lt_one
            _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log (Real.exp 1 + t) := Real.log_le_log (Real.exp_pos 1) (by linarith)
        exact Real.rpow_pos_of_pos hL _
      by_cases h0 : ξ = 0
      · have hlog_nn : 0 ≤ logSobolevWeight s 0 ^ 2 := sq_nonneg _
        have hfac_nn : 0 ≤ factor :=
          mul_nonneg (mul_nonneg hC_pre_nn (Real.rpow_nonneg hlog_α_pos.le _))
            (Real.rpow_nonneg hN_pos.le _)
        rw [hF_norm, h0, smul_zero, FourierAnalysis.radialTruncatedPower_zero_apply, one_pow,
          sub_self, norm_zero]
        exact mul_nonneg hfac_nn hlog_nn
      · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr h0
        by_cases hsmall : ‖ξ‖ ≤ α ^ (-(N : ℤ))
        · have hbound1 := one_sub_radialTruncatedPower_sq_le d (((r 1)⁻¹ * α ^ (N - 1)) • ξ)
          have hnorm : ‖((r 1)⁻¹ * α ^ (N - 1)) • ξ‖ = (r 1)⁻¹ * α ^ (N - 1) * ‖ξ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hr₁.le)
              (pow_nonneg hα_pos.le _)), mul_assoc]
          have hαN_pow : α ^ (N - 1) = α⁻¹ * α ^ N := by
            have : (N : ℕ) = (N - 1) + 1 := by omega
            conv_rhs => rw [this, pow_succ', ← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
          have haux_le := haux_mono hξ_pos hαN_pos hsmall
          have hξ_eq : ‖ξ‖ =
              logSobolevWeight s' ‖ξ‖ ^ 2 * weightAux 1 (logSobolevWeight s') ‖ξ‖ := by
            rw [weightAux_apply, Real.rpow_one, zpow_neg]
            norm_cast
            rw [← mul_assoc, mul_comm (logSobolevWeight s' ‖ξ‖ ^ 2), mul_assoc,
              mul_inv_cancel₀ (sq_pos_of_pos (hω'_pos ‖ξ‖ hξ_pos.le)).ne', mul_one]
          have hαN_pow_eq : α ^ N * α ^ (-(N : ℤ)) = 1 := by
            rw [← zpow_natCast α N, ← zpow_add₀ hα_pos.ne', add_neg_cancel, zpow_zero]
          have haux_α : weightAux 1 (logSobolevWeight s') (α ^ (-(N : ℤ))) =
              α ^ (-(N : ℤ)) * (logSobolevWeight s' (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) := by
            rw [weightAux_apply, Real.rpow_one]
          have haux_nn : 0 ≤ weightAux 1 (logSobolevWeight s') ‖ξ‖ := by
            rw [weightAux_apply, Real.rpow_one]
            exact mul_nonneg hξ_pos.le (zpow_pos (hω'_pos _ hξ_pos.le) _).le
          calc 1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2
              ≤ (2 * (ℓ : ℝ) / (α * r 1)) * (α ^ N * ‖ξ‖) := by
                rw [hF_norm]
                exact hbound1.trans_eq (by rw [hnorm, hαN_pow]; ring)
            _ = (2 * (ℓ : ℝ) / (α * r 1)) * (α ^ N *
                  (logSobolevWeight s' ‖ξ‖ ^ 2 * weightAux 1 (logSobolevWeight s') ‖ξ‖)) := by
                rw [← hξ_eq]
            _ ≤ C_pre * (α ^ N * (logSobolevWeight s' ‖ξ‖ ^ 2 *
                  weightAux 1 (logSobolevWeight s') (α ^ (-(N : ℤ))))) :=
                mul_le_mul (le_max_right _ _)
                  (mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left haux_le (sq_nonneg _))
                    (pow_nonneg hα_pos.le _))
                  (mul_nonneg (pow_nonneg hα_pos.le _) (mul_nonneg (sq_nonneg _) haux_nn))
                  hC_pre_nn
            _ = C_pre * (α ^ N * α ^ (-(N : ℤ))) * logSobolevWeight s' ‖ξ‖ ^ 2 *
                  (logSobolevWeight s' (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) := by
                rw [haux_α]; ring
            _ = C_pre * logSobolevWeight s' ‖ξ‖ ^ 2 *
                  (logSobolevWeight s' (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) := by
                rw [hαN_pow_eq, mul_one]
            _ ≤ C_pre * logSobolevWeight s ‖ξ‖ ^ 2 * ((Real.log α⁻¹) ^ (-θ) * (N : ℝ) ^ (-θ)) :=
                mul_le_mul
                  (mul_le_mul_of_nonneg_left (hω_sq_le ‖ξ‖ hξ_pos.le) hC_pre_nn)
                  hω_inv_le
                  (zpow_pos (hω'_pos _ hαN_pos.le) _).le
                  (mul_nonneg hC_pre_nn (sq_nonneg _))
            _ = factor * logSobolevWeight s ‖ξ‖ ^ 2 := by dsimp only [factor]; ring
        · push Not at hsmall
          have hω_mono' : logSobolevWeight s' (α ^ (-(N : ℤ))) ≤ logSobolevWeight s' ‖ξ‖ :=
            (isWeaklyDomWeight_def 1 (logSobolevWeight s')).mp
              (isStronglyDomWeight_iff.mp hdom').1 |>.2.2.1 hαN_pos hξ_pos hsmall.le
          have hω_sq1 : 1 ≤ logSobolevWeight s' ‖ξ‖ ^ 2 *
              (logSobolevWeight s' (α ^ (-(N : ℤ)))) ^ (-2 : ℤ) := by
            rw [zpow_neg]
            norm_cast
            rw [← div_eq_mul_inv, one_le_div (sq_pos_of_pos (hω'_pos _ hαN_pos.le))]
            exact pow_le_pow_left₀ (hω'_pos _ hαN_pos.le).le hω_mono' 2
          have hsub : 1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2 ≤ 1 := by
            linarith [sq_nonneg ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖]
          calc 1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2
              ≤ 1 := hsub
            _ ≤ 1 * (logSobolevWeight s' ‖ξ‖ ^ 2 *
                  (logSobolevWeight s' (α ^ (-(N : ℤ)))) ^ (-2 : ℤ)) := by linarith
            _ ≤ C_pre * (logSobolevWeight s ‖ξ‖ ^ 2 * ((Real.log α⁻¹) ^ (-θ) * (N : ℝ) ^ (-θ))) :=
                mul_le_mul (le_max_left _ _)
                  (mul_le_mul (hω_sq_le ‖ξ‖ hξ_pos.le) hω_inv_le
                    (zpow_pos (hω'_pos _ hαN_pos.le) _).le (sq_nonneg _))
                  (mul_nonneg (sq_nonneg _) (zpow_pos (hω'_pos _ hαN_pos.le) _).le)
                  hC_pre_nn
            _ = factor * logSobolevWeight s ‖ξ‖ ^ 2 := by dsimp only [factor]; ring
    calc ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 ϑ (((r 1)⁻¹ * α ^ (N - 1)) • ξ)‖ ^ 2)
        ≤ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (factor * logSobolevWeight s ‖ξ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1sub (sq_nonneg _)
      _ = factor * (logSobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) := by ring
  rw [integral_const_mul] at hmono
  rw [logSobolevNormSq_def, fourierWeightedNormSq_def]
  calc energyRemainder Ψ N f
      ≤ factor * ∫ ξ : Eucl d, logSobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 :=
        hbd.trans hmono
    _ = C_pre * (Real.log α⁻¹) ^ (-θ) *
          (∫ ξ : Eucl d, logSobolevWeight s ‖ξ‖ ^ 2 * ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) *
          (N : ℝ) ^ (-θ) := by dsimp only [factor]; ring

end Papers.arxiv_2406_05121
