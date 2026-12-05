module

public import Papers.arxiv_2409_10817.MomentBlockEstimates

import Mathlib.Analysis.Fourier.FourierTransform
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Remainder Sequence `R^j` (`lmm:R`) (`arXiv:2409.10817v1`, Section 3)

This module proves Lemma 3.1 (`lmm:R`) and the vanishing polynomial-moment identity for
nonnegative Littlewood–Paley shells from Section 3 of Masato Hoshino's *"A note on the Taylor
estimates of iterated paraproducts"* (`arXiv:2409.10817v1`):

* `momentKernelIntegral_eq_zero_of_nonneg`: for `0 ≤ j : ℤ`, the moment integrals
  $\int (\mathcal{F}^{-1} \rho_j)(z) \frac{(-z)^k}{k!}\,dz = 0$ vanish for every multi-index $k$.
* `remainderBlockSeq`, `isDyadicBlockSeq_remainderBlockSeq`: **Lemma 3.1 (`lmm:R`)**, proving
  that $R^j := \Delta_{j-1}(f \prec g) - \sum_{|k| < \alpha} \Delta_{< j - 2}(\partial^k f)
  \Delta_{j-1}^k g$ defines a dyadic sequence in $\mathbb{B}^{\alpha + \beta}$ with norm
  $\lesssim \|f\|_{B^\alpha_{\infty,\infty}} \|g\|_{B^\beta_{\infty,\infty}}$ (handling `j = 0`
  separately so no zero-moment identity is used for $\rho_{-1} = \chi$).
-/

@[expose] public section

noncomputable section

open Distribution Filter FourierTransform MeasureTheory Metric ProbabilityTheory
open SchwartzMap TauCeti TemperedDistribution Topology
open scoped ContDiff Convolution ENNReal LineDeriv NNReal SchwartzMap

namespace Papers.arxiv_2409_10817

section MomentKernelZero

variable {d : ℕ}

/-- **Vanishing of polynomial moments against `𝓕⁻¹ ρ_j` for `0 ≤ j`**:
$\int (\mathcal{F}^{-1} \rho_j)(z) \frac{(-z)^k}{k!}\,dz = 0$ for every multi-index $k$.
Note that for $j = -1$ (`ρ_{-1} = χ`) and $k = 0$ this integral equals $\chi(0) = 1 \neq 0$. -/
theorem momentKernelIntegral_eq_zero_of_nonneg {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {j : ℤ} (hj : 0 ≤ j) (k : MultiIndex d) :
    ∫ z : CoordinateSpace d,
      ((𝓕⁻ (lpSymbolSchwartz hLP j) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z *
        (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (-z).ofLp k : ℝ) : ℂ) = 0 := by
  have hint_eq : (fun z : CoordinateSpace d ↦
      ((𝓕⁻ (lpSymbolSchwartz hLP j) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) z *
        (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (-z).ofLp k : ℝ) : ℂ)) =
      (𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j)) : 𝓢(CoordinateSpace d, ℂ)) := by
    ext z
    rw [fourierInv_momentSymbol]
    push_cast
    ring
  rw [hint_eq]
  have hfour0 : ∫ z : CoordinateSpace d,
      ((𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j)) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) z =
      (𝓕 (𝓕⁻ (momentSymbol k (lpSymbolSchwartz hLP j))) : 𝓢(CoordinateSpace d, ℂ)) 0 := by
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp
  rw [hfour0, FourierTransform.fourier_fourierInv_eq]
  by_contra hne
  have h0_mem : (0 : CoordinateSpace d) ∈
      tsupport (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) :=
    tsupport_momentSymbol_subset k _ (subset_tsupport _ hne)
  have hvan : (lpSymbolSchwartz hLP j : CoordinateSpace d → ℂ) =ᶠ[𝓝 0] 0 := by
    have hball : ball (0 : CoordinateSpace d) ((3 / 4 : ℝ) * (2 : ℝ) ^ j) ∈
        𝓝 (0 : CoordinateSpace d) :=
      isOpen_ball.mem_nhds (mem_ball_self (by positivity))
    filter_upwards [hball] with ξ hξ
    rw [coe_lpSymbolSchwartz, lpSymbol_nonneg_eq_zero_of_norm_le hLP hj
      ((mem_ball_zero_iff.1 hξ).le), Complex.ofReal_zero, Pi.zero_apply]
  exact (notMem_tsupport_iff_eventuallyEq.2 hvan) h0_mem

private theorem mul_monomial_div_factorial (v : CoordinateSpace d) (k ℓ : MultiIndex d) :
    ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp k) *
        ((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp ℓ) =
      (MultiIndex.choose (k + ℓ) k : ℝ) *
        (((k + ℓ).factorial : ℝ)⁻¹ * MultiIndex.monomial v.ofLp (k + ℓ)) := by
  have hch := MultiIndex.cast_choose_eq_div (𝕜 := ℝ) (σ := k + ℓ) (ρ := k) le_self_add
  have hsub : k + ℓ - k = ℓ := funext fun i ↦ Nat.add_sub_cancel_left (k i) (ℓ i)
  rw [hsub] at hch
  rw [MultiIndex.monomial_add_right, hch]
  have hk0 : (k.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero k
  have hℓ0 : (ℓ.factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero ℓ
  have hkl0 : ((k + ℓ).factorial : ℝ) ≠ 0 := MultiIndex.cast_factorial_ne_zero (k + ℓ)
  field_simp

end MomentKernelZero

section RemainderSequenceLemma

variable {d : ℕ}

private theorem continuous_monomial_neg (k : MultiIndex d) :
    Continuous (fun z : CoordinateSpace d ↦ MultiIndex.monomial (-z).ofLp k) := by
  simp only [MultiIndex.monomial_def]
  have hprod : ∀ s : Finset (Fin d),
      Continuous (fun z : CoordinateSpace d ↦ ∏ i ∈ s, (-z).ofLp i ^ k i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert a s has ih =>
      simp only [Finset.prod_insert has]
      exact (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp continuous_neg).pow _).mul ih
  exact hprod Finset.univ

private theorem integrable_sub_left_iff {E : Type*} [NormedAddCommGroup E]
    (x : CoordinateSpace d) (f : CoordinateSpace d → E) :
    Integrable (fun z ↦ f (x - z)) volume ↔ Integrable f volume :=
  (Measure.measurePreserving_sub_left volume x).integrable_comp_emb
    (measurableEmbedding_subLeft x)

/-- Remainder block sequence $R^j$:
$R^j := \Delta_{j-1}(f \prec g) - \sum_{|k| < \alpha} \Delta_{< j - 2}(\partial^k f)
\Delta_{j-1}^k g$. -/
def remainderBlockSeq {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) {f g : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hβ : 0 < β) : ℕ → CoordinateSpace d → ℂ :=
  let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
    ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1
  let fgBlk := (memLPBesov_iff.1 hfg).choose
  let fSeq := lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose
  let gRep := besovRep hLP hβ hg
  fun j x ↦
    lpSmoothSeq hLP fgBlk j x -
      ∑ k ∈ multiIndexLt d α,
        bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) j x

/-- Pointwise evaluation of `remainderBlockSeq`. -/
theorem remainderBlockSeq_apply {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) {f g : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (hβ : 0 < β) (j : ℕ) (x : CoordinateSpace d) :
    remainderBlockSeq hLP hα hf hg hβ j x =
      lpSmoothSeq hLP
        (memLPBesov_iff.1
          ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1).choose
        j x -
        ∑ k ∈ multiIndexLt d α,
          bpairProd 1 (partialDerivSeq k (lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose))
            (momentBlockSeq hLP k (besovRep hLP hβ hg)) j x :=
  rfl

private theorem omegaTwo_eq_explicit {χ ϱ : CoordinateSpace d → ℝ} (hLP : IsLPPartition d χ ϱ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {f g : 𝓢'(CoordinateSpace d, ℂ)}
    (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
    (y x : CoordinateSpace d) :
    let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
      ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1
    omegaTwo hLP hα hβ hf hg y x =
      besovRep hLP hβ hfg y -
        ∑ k ∈ multiIndexLt d (α + β),
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • DTwoFunc hLP hf hg k x -
        ∑ k ∈ multiIndexLt d α,
          ((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x *
              taylorRemainder β (besovRep hLP hβ hg) y x) :=
  rfl

private theorem lpSmoothSeq_eq_conv_besovRep {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {s : ℝ} (hs : 0 < s) {u : 𝓢'(CoordinateSpace d, ℂ)}
    (hu : MemLPBesov χ ϱ s ∞ ∞ u) {uBlk : ℕ → Lp ℂ ∞ (volume : Measure (CoordinateSpace d))}
    (huBlk : ∀ j : ℕ, lpBlock χ ϱ ((j : ℤ) - 1) u = uBlk j) (j : ℕ) :
    lpSmoothSeq hLP uBlk j =
      ((𝓕⁻ (lpSymbolSchwartz hLP ((j : ℤ) - 1)) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
          besovRep hLP hs hu := by
  obtain ⟨hmem_rep, hrep_eq⟩ := memLp_besovRep_and_toDistr_eq hLP hs hu
  let uRep := hmem_rep.toLp (besovRep hLP hs hu)
  have hgb : ∀ᵐ t ∂volume, ‖besovRep hLP hs hu t‖ ≤ ‖uRep‖ := by
    filter_upwards [hmem_rep.coeFn_toLp, Lp.ae_norm_le_norm_top uRep] with t ht hnt
    rw [← ht]; exact hnt
  have hcont_c : Continuous
      (((𝓕⁻ (lpSymbolSchwartz hLP ((j : ℤ) - 1)) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
          besovRep hLP hs hu) :=
    (contDiff_schwartz_convolution _ hmem_rep.aestronglyMeasurable hgb).continuous
  have hseq := (isDyadicBlockSeq_lpSmoothSeq hLP hu huBlk).1
  have hcont_s : Continuous (lpSmoothSeq hLP uBlk j) := (hseq.2.1 j).continuous
  obtain ⟨gLp, hgLp_eq, hgLp_ae⟩ := lpBlock_toLp_top_ae_eq_conv hLP ((j : ℤ) - 1) uRep
  have hvan_j : IsVanishingOn (𝓕 (uBlk j : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
      (closedBall (0 : CoordinateSpace d) ((4 / 3 : ℝ) * 2 ^ j))ᶜ := by
    rw [← huBlk j]; exact isVanishingOn_fourier_lpBlock_shifted hLP j u
  have hs_ae : lpSmoothSeq hLP uBlk j =ᵐ[volume] uBlk j := by
    rw [lpSmoothSeq_apply]
    exact smoothBandRep_ae_eq (by positivity) hvan_j
  have hg_eq_u : gLp = uBlk j :=
    LinearMap.ker_eq_bot.1 Lp.ker_toTemperedDistributionCLM_eq_bot <| by
      rw [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply,
        Lp.toTemperedDistributionCLM_apply, ← hgLp_eq, ← huBlk j, hrep_eq]
  have hconv_ae :
      (((𝓕⁻ (lpSymbolSchwartz hLP ((j : ℤ) - 1)) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
          besovRep hLP hs hu) =ᵐ[volume] (gLp : CoordinateSpace d → ℂ) := by
    refine EventuallyEq.trans ?_ hgLp_ae.symm
    refine Filter.Eventually.of_forall fun x ↦ ?_
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul,
      SchwartzMap.fourierInv_coe]
    refine integral_congr_ae ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      hmem_rep.coeFn_toLp] with t ht
    rw [ht]
  have hae : lpSmoothSeq hLP uBlk j =ᵐ[volume]
      (((𝓕⁻ (lpSymbolSchwartz hLP ((j : ℤ) - 1)) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) ⋆[ContinuousLinearMap.lsmul ℂ ℂ, volume]
          besovRep hLP hs hu) :=
    hs_ae.trans ((EventuallyEq.of_eq
      (congrArg (fun z : Lp ℂ ∞ volume ↦ (z : CoordinateSpace d → ℂ)) hg_eq_u.symm)).trans
        hconv_ae.symm)
  exact (hcont_s.ae_eq_iff_eq volume hcont_c).1 hae

private theorem remainder_main_part_eq_integral_omegaTwo {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f g : 𝓢'(CoordinateSpace d, ℂ)} (hf : MemLPBesov χ ϱ α ∞ ∞ f)
    (hg : MemLPBesov χ ϱ β ∞ ∞ g) {m : ℕ} (x : CoordinateSpace d) :
    let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) :=
      ((bonyParaproduct_memLPBesov_of_pos hLP hα).choose_spec.2 hf hg).2.1
    let fgBlk := (memLPBesov_iff.1 hfg).choose
    lpSmoothSeq hLP fgBlk (m + 1) x -
        ∑ k ∈ multiIndexLt d α,
          partialDeriv k (besovRep hLP hα hf) x *
            momentBlockSeq hLP k (besovRep hLP hβ hg) (m + 1) x =
      ∫ y : CoordinateSpace d,
        ((𝓕⁻ (lpSymbolSchwartz hLP (m : ℤ)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) (x - y) * omegaTwo hLP hα hβ hf hg y x := by
  intro hfg fgBlk
  let K : 𝓢(CoordinateSpace d, ℂ) := 𝓕⁻ (lpSymbolSchwartz hLP (m : ℤ))
  have hm_int : (((m + 1 : ℕ) : ℤ) - 1 : ℤ) = (m : ℤ) := by omega
  have hm0 : (0 : ℤ) ≤ (m : ℤ) := Int.natCast_nonneg m
  obtain ⟨hmem_fg, _⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hfg
  obtain ⟨hmem_g, _⟩ := memLp_besovRep_and_toDistr_eq hLP hβ hg
  have hfg_bd : ∀ᵐ t ∂volume, ‖besovRep hLP hβ hfg t‖ ≤
      ‖hmem_fg.toLp (besovRep hLP hβ hfg)‖ := by
    filter_upwards [hmem_fg.coeFn_toLp,
      Lp.ae_norm_le_norm_top (hmem_fg.toLp (besovRep hLP hβ hfg))] with t ht hnt
    rw [← ht]; exact hnt
  have hg_bd : ∀ᵐ t ∂volume, ‖besovRep hLP hβ hg t‖ ≤
      ‖hmem_g.toLp (besovRep hLP hβ hg)‖ := by
    filter_upwards [hmem_g.coeFn_toLp,
      Lp.ae_norm_le_norm_top (hmem_g.toLp (besovRep hLP hβ hg))] with t ht hnt
    rw [← ht]; exact hnt
  have hint_fg : Integrable (fun y : CoordinateSpace d ↦
      (K : CoordinateSpace d → ℂ) (x - y) * besovRep hLP hβ hfg y) volume := by
    refine (integrable_sub_left_iff x _).1 ?_
    have hae : AEStronglyMeasurable (fun z : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) z * besovRep hLP hβ hfg (x - z)) volume :=
      K.continuous.aestronglyMeasurable.mul
        (hmem_fg.aestronglyMeasurable.comp_quasiMeasurePreserving
          (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)
    have hae' : AEStronglyMeasurable (fun z : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - (x - z)) * besovRep hLP hβ hfg (x - z)) volume := by
      simpa only [sub_sub_cancel] using hae
    refine (K.integrable.norm.mul_const (‖hmem_fg.toLp (besovRep hLP hβ hfg)‖)).mono' hae' ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      hfg_bd] with z hz
    simp only [sub_sub_cancel, norm_mul]
    exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
  have hint_mon_const (k : MultiIndex d) (c : ℂ) :
      Integrable (fun y : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - y) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • c)) volume := by
    refine (integrable_sub_left_iff x _).1 ?_
    have hpow : Integrable (fun z : CoordinateSpace d ↦
        (‖z‖ ^ k.degree * ‖(K : CoordinateSpace d → ℂ) z‖) *
          ((k.factorial : ℝ)⁻¹ * ‖c‖)) volume :=
      (K.integrable_pow_mul volume k.degree).mul_const _
    have hae : AEStronglyMeasurable (fun z : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) z *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (-z).ofLp k) • c)) volume :=
      K.continuous.aestronglyMeasurable.mul
        ((continuous_const.mul (continuous_monomial_neg k)).aestronglyMeasurable.smul
          aestronglyMeasurable_const)
    have hae' : AEStronglyMeasurable (fun z : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - (x - z)) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (x - z - x).ofLp k) • c)) volume := by
      simpa only [sub_sub_cancel, show ∀ z : CoordinateSpace d, x - z - x = -z by intro z; abel]
        using hae
    refine hpow.mono' hae' (.of_forall fun z ↦ ?_)
    simp only [sub_sub_cancel, show x - z - x = -z by abel, norm_mul, norm_smul, Real.norm_eq_abs]
    have hmon : |MultiIndex.monomial (-z).ofLp k| ≤ ‖z‖ ^ k.degree := by
      simpa [Real.norm_eq_abs, norm_neg] using norm_monomial_le (-z) k
    have hkf : 0 ≤ (k.factorial : ℝ)⁻¹ := by positivity
    calc ‖(K : CoordinateSpace d → ℂ) z‖ *
          (|(k.factorial : ℝ)⁻¹| * |MultiIndex.monomial (-z).ofLp k| * ‖c‖)
        = (|(k.factorial : ℝ)⁻¹| * |MultiIndex.monomial (-z).ofLp k| * ‖c‖) *
            ‖(K : CoordinateSpace d → ℂ) z‖ := by ring
      _ ≤ ((k.factorial : ℝ)⁻¹ * ‖z‖ ^ k.degree * ‖c‖) * ‖(K : CoordinateSpace d → ℂ) z‖ := by
          rw [abs_of_nonneg hkf]; gcongr
      _ = (‖z‖ ^ k.degree * ‖(K : CoordinateSpace d → ℂ) z‖) *
            ((k.factorial : ℝ)⁻¹ * ‖c‖) := by ring
  have hint_mon_g (k : MultiIndex d) :
      Integrable (fun y : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - y) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x * besovRep hLP hβ hg y))) volume := by
    refine (integrable_sub_left_iff x _).1 ?_
    have hpow : Integrable (fun z : CoordinateSpace d ↦
        (‖z‖ ^ k.degree * ‖(K : CoordinateSpace d → ℂ) z‖) *
          ((k.factorial : ℝ)⁻¹ * ‖partialDeriv k (besovRep hLP hα hf) x‖ *
            ‖hmem_g.toLp (besovRep hLP hβ hg)‖)) volume :=
      (K.integrable_pow_mul volume k.degree).mul_const _
    have hae : AEStronglyMeasurable (fun z : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) z *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (-z).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x * besovRep hLP hβ hg (x - z)))) volume :=
      K.continuous.aestronglyMeasurable.mul
        ((continuous_const.mul (continuous_monomial_neg k)).aestronglyMeasurable.smul
          (aestronglyMeasurable_const.mul (hmem_g.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving)))
    have hae' : AEStronglyMeasurable (fun z : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - (x - z)) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (x - z - x).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x * besovRep hLP hβ hg (x - z)))) volume := by
      simpa only [sub_sub_cancel, show ∀ z : CoordinateSpace d, x - z - x = -z by intro z; abel]
        using hae
    refine hpow.mono' hae' ?_
    filter_upwards [(Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving.ae
      hg_bd] with z hz
    simp only [sub_sub_cancel, show x - z - x = -z by abel, norm_mul, norm_smul, Real.norm_eq_abs]
    have hmon : |MultiIndex.monomial (-z).ofLp k| ≤ ‖z‖ ^ k.degree := by
      simpa [Real.norm_eq_abs, norm_neg] using norm_monomial_le (-z) k
    have hkf : 0 ≤ (k.factorial : ℝ)⁻¹ := by positivity
    calc ‖(K : CoordinateSpace d → ℂ) z‖ *
          (|(k.factorial : ℝ)⁻¹| * |MultiIndex.monomial (-z).ofLp k| *
            (‖partialDeriv k (besovRep hLP hα hf) x‖ * ‖besovRep hLP hβ hg (x - z)‖))
        = (|(k.factorial : ℝ)⁻¹| * |MultiIndex.monomial (-z).ofLp k| *
            ‖partialDeriv k (besovRep hLP hα hf) x‖ * ‖besovRep hLP hβ hg (x - z)‖) *
            ‖(K : CoordinateSpace d → ℂ) z‖ := by ring
      _ ≤ ((k.factorial : ℝ)⁻¹ * ‖z‖ ^ k.degree *
            ‖partialDeriv k (besovRep hLP hα hf) x‖ * ‖hmem_g.toLp (besovRep hLP hβ hg)‖) *
            ‖(K : CoordinateSpace d → ℂ) z‖ := by
          rw [abs_of_nonneg hkf]; gcongr
      _ = (‖z‖ ^ k.degree * ‖(K : CoordinateSpace d → ℂ) z‖) *
            ((k.factorial : ℝ)⁻¹ * ‖partialDeriv k (besovRep hLP hα hf) x‖ *
              ‖hmem_g.toLp (besovRep hLP hβ hg)‖) := by ring
  have hint_mon_rem (k : MultiIndex d) :
      Integrable (fun y : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - y) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x *
              taylorRemainder β (besovRep hLP hβ hg) y x))) volume := by
    have heq : (fun y : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - y) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x *
              taylorRemainder β (besovRep hLP hβ hg) y x))) =
        fun y ↦
          ((K : CoordinateSpace d → ℂ) (x - y) *
            (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
              (partialDeriv k (besovRep hLP hα hf) x * besovRep hLP hβ hg y))) -
          ∑ ℓ ∈ multiIndexLt d β,
            ((K : CoordinateSpace d → ℂ) (x - y) *
              ((((k + ℓ).factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp (k + ℓ)) •
                ((MultiIndex.choose (k + ℓ) k : ℝ) •
                  (partialDeriv k (besovRep hLP hα hf) x *
                    partialDeriv ℓ (besovRep hLP hβ hg) x)))) := by
      ext y
      simp only [taylorRemainder_def, taylorPoly_def, mul_sub, Finset.mul_sum, Complex.real_smul]
      congr 1
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      have hmm := mul_monomial_div_factorial (y - x) k ℓ
      have hmmC : (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k : ℝ) : ℂ) *
            (((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ : ℝ) : ℂ) =
          (((MultiIndex.choose (k + ℓ) k : ℝ) *
            (((k + ℓ).factorial : ℝ)⁻¹ *
              MultiIndex.monomial (y - x).ofLp (k + ℓ)) : ℝ) : ℂ) := by
        exact_mod_cast hmm
      push_cast at hmmC ⊢
      linear_combination (K : CoordinateSpace d → ℂ) (x - y) *
        partialDeriv k (besovRep hLP hα hf) x * partialDeriv ℓ (besovRep hLP hβ hg) x * hmmC
    rw [heq]
    exact (hint_mon_g k).sub (integrable_finsetSum _ fun ℓ _ ↦ hint_mon_const (k + ℓ) _)
  have hint_t1 : Integrable (fun y : CoordinateSpace d ↦
      ∑ k ∈ multiIndexLt d (α + β), (K : CoordinateSpace d → ℂ) (x - y) *
        (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
          DTwoFunc hLP hf hg k x)) volume :=
    integrable_finsetSum _ fun k _ ↦ hint_mon_const k _
  have hint_t2 : Integrable (fun y : CoordinateSpace d ↦
      ∑ k ∈ multiIndexLt d α, (K : CoordinateSpace d → ℂ) (x - y) *
        (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
          (partialDeriv k (besovRep hLP hα hf) x *
            taylorRemainder β (besovRep hLP hβ hg) y x))) volume :=
    integrable_finsetSum _ fun k _ ↦ hint_mon_rem k
  have hzero_const (k : MultiIndex d) (c : ℂ) :
      ∫ y : CoordinateSpace d, (K : CoordinateSpace d → ℂ) (x - y) *
        (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) • c) = 0 := by
    rw [← MeasureTheory.integral_sub_left_eq_self _ volume x]
    have hsplit : (fun z : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - (x - z)) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (x - z - x).ofLp k) • c)) =
        fun z ↦
          ((K : CoordinateSpace d → ℂ) z *
            (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (-z).ofLp k : ℝ) : ℂ)) * c := by
      ext z
      simp only [sub_sub_cancel, show x - z - x = -z by abel, Complex.real_smul]
      ring
    rw [hsplit, integral_mul_const, momentKernelIntegral_eq_zero_of_nonneg hLP hm0 k, zero_mul]
  have hterm_g (k : MultiIndex d) :
      ∫ y : CoordinateSpace d, (K : CoordinateSpace d → ℂ) (x - y) *
        (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
          (partialDeriv k (besovRep hLP hα hf) x *
            taylorRemainder β (besovRep hLP hβ hg) y x)) =
        partialDeriv k (besovRep hLP hα hf) x *
          momentBlockSeq hLP k (besovRep hLP hβ hg) (m + 1) x := by
    have heq : (fun y : CoordinateSpace d ↦
        (K : CoordinateSpace d → ℂ) (x - y) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x *
              taylorRemainder β (besovRep hLP hβ hg) y x))) =
        fun y ↦
          partialDeriv k (besovRep hLP hα hf) x *
            ((K : CoordinateSpace d → ℂ) (x - y) *
              ((((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k : ℝ) : ℂ) *
                besovRep hLP hβ hg y)) -
          ∑ ℓ ∈ multiIndexLt d β,
            ((K : CoordinateSpace d → ℂ) (x - y) *
              ((((k + ℓ).factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp (k + ℓ)) •
                ((MultiIndex.choose (k + ℓ) k : ℝ) •
                  (partialDeriv k (besovRep hLP hα hf) x *
                    partialDeriv ℓ (besovRep hLP hβ hg) x)))) := by
      ext y
      simp only [taylorRemainder_def, taylorPoly_def, mul_sub, Finset.mul_sum, Complex.real_smul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        have hmm := mul_monomial_div_factorial (y - x) k ℓ
        have hmmC : (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k : ℝ) : ℂ) *
              (((ℓ.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp ℓ : ℝ) : ℂ) =
            (((MultiIndex.choose (k + ℓ) k : ℝ) *
              (((k + ℓ).factorial : ℝ)⁻¹ *
                MultiIndex.monomial (y - x).ofLp (k + ℓ)) : ℝ) : ℂ) := by
          exact_mod_cast hmm
        push_cast at hmmC ⊢
        linear_combination (K : CoordinateSpace d → ℂ) (x - y) *
          partialDeriv k (besovRep hLP hα hf) x * partialDeriv ℓ (besovRep hLP hβ hg) x * hmmC
    have hint_g : Integrable (fun y : CoordinateSpace d ↦
        partialDeriv k (besovRep hLP hα hf) x *
          ((K : CoordinateSpace d → ℂ) (x - y) *
            ((((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k : ℝ) : ℂ) *
              besovRep hLP hβ hg y))) volume := by
      simpa only [Complex.real_smul, mul_left_comm, mul_assoc] using hint_mon_g k
    rw [heq, integral_sub hint_g (integrable_finsetSum _ fun ℓ _ ↦ hint_mon_const (k + ℓ) _),
      integral_finsetSum _ fun ℓ _ ↦ hint_mon_const (k + ℓ) _,
      Finset.sum_eq_zero (fun ℓ _ ↦ hzero_const (k + ℓ) _), sub_zero, integral_const_mul,
      momentBlockSeq_apply, hm_int, momentBlock_eq_integral]
    congr 2
    ext y
    push_cast
    ring
  have hfg_conv : lpSmoothSeq hLP fgBlk (m + 1) x =
      ∫ y : CoordinateSpace d, (K : CoordinateSpace d → ℂ) (x - y) * besovRep hLP hβ hfg y := by
    rw [lpSmoothSeq_eq_conv_besovRep hLP hβ hfg (memLPBesov_iff.1 hfg).choose_spec.1 (m + 1)]
    rw [MeasureTheory.convolution_def, ← MeasureTheory.integral_sub_left_eq_self _ volume x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [hm_int, K, ContinuousLinearMap.lsmul_apply, smul_eq_mul, sub_sub_cancel]
  have hsplit_int :
      (fun y : CoordinateSpace d ↦ (K : CoordinateSpace d → ℂ) (x - y) *
        omegaTwo hLP hα hβ hf hg y x) =
      fun y ↦
        ((K : CoordinateSpace d → ℂ) (x - y) * besovRep hLP hβ hfg y -
          ∑ k ∈ multiIndexLt d (α + β), (K : CoordinateSpace d → ℂ) (x - y) *
            (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
              DTwoFunc hLP hf hg k x)) -
        ∑ k ∈ multiIndexLt d α, (K : CoordinateSpace d → ℂ) (x - y) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            (partialDeriv k (besovRep hLP hα hf) x *
              taylorRemainder β (besovRep hLP hβ hg) y x)) := by
    ext y
    rw [omegaTwo_eq_explicit hLP hα hβ hf hg y x]
    simp only [mul_sub, Finset.mul_sum]
  have hint_lhs : Integrable (fun y : CoordinateSpace d ↦
      (K : CoordinateSpace d → ℂ) (x - y) * besovRep hLP hβ hfg y -
        ∑ k ∈ multiIndexLt d (α + β), (K : CoordinateSpace d → ℂ) (x - y) *
          (((k.factorial : ℝ)⁻¹ * MultiIndex.monomial (y - x).ofLp k) •
            DTwoFunc hLP hf hg k x)) volume :=
    hint_fg.sub hint_t1
  rw [hsplit_int, integral_sub hint_lhs hint_t2, integral_sub hint_fg hint_t1,
    integral_finsetSum _ fun k _ ↦ hint_mon_const k _,
    integral_finsetSum _ fun k _ ↦ hint_mon_rem k,
    Finset.sum_eq_zero (fun k _ ↦ hzero_const k _), sub_zero, hfg_conv]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ (hterm_g k).symm

private theorem integral_norm_lpSymbol_mul_rpow (χ ϱ : CoordinateSpace d → ℝ)
    (hLP : IsLPPartition d χ ϱ) (s : ℝ) (m : ℕ) :
    ∫ z : CoordinateSpace d,
        ‖((𝓕⁻ (lpSymbolSchwartz hLP (m : ℤ)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z‖ * ‖z‖ ^ s ∂volume =
      (2 : ℝ) ^ (-((m : ℝ) * s)) *
        ∫ u : CoordinateSpace d,
          ‖((𝓕⁻ (lpSymbolSchwartz hLP 0) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) u‖ * ‖u‖ ^ s ∂volume := by
  let c : ℝ := (2 : ℝ) ^ (-(m : ℤ))
  have hc0 : 0 < c := zpow_pos two_pos _
  have hsym : ((lpSymbolSchwartz hLP (m : ℤ) : 𝓢(CoordinateSpace d, ℂ)) :
      CoordinateSpace d → ℂ) =
      fun ξ : CoordinateSpace d ↦
        ((lpSymbolSchwartz hLP 0 : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) (c • ξ) := by
    ext ξ
    rw [coe_lpSymbolSchwartz, coe_lpSymbolSchwartz, lpSymbol_of_nonneg χ ϱ (Int.natCast_nonneg m),
      lpSymbol_of_nonneg χ ϱ le_rfl]
    simp [c]
  have hinv (z : CoordinateSpace d) :
      ‖((𝓕⁻ (lpSymbolSchwartz hLP (m : ℤ)) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) z‖ =
        |(c : ℝ) ^ Module.finrank ℝ (CoordinateSpace d)|⁻¹ *
          ‖((𝓕⁻ (lpSymbolSchwartz hLP 0) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) (c⁻¹ • z)‖ := by
    rw [SchwartzMap.fourierInv_coe, hsym, TauCeti.fourierInv_comp_smul _ c z, norm_smul,
      Real.norm_eq_abs, abs_inv, abs_abs, SchwartzMap.fourierInv_coe]
  let F : CoordinateSpace d → ℝ := fun u ↦
    ‖((𝓕⁻ (lpSymbolSchwartz hLP 0) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) u‖ *
      (c * ‖u‖) ^ s
  have hcov : ∫ z : CoordinateSpace d,
      ‖((𝓕⁻ (lpSymbolSchwartz hLP 0) : 𝓢(CoordinateSpace d, ℂ)) :
        CoordinateSpace d → ℂ) (c⁻¹ • z)‖ * ‖z‖ ^ s ∂volume =
      |(c : ℝ) ^ Module.finrank ℝ (CoordinateSpace d)| * ∫ u : CoordinateSpace d, F u ∂volume := by
    have hpt : (fun z : CoordinateSpace d ↦
        ‖((𝓕⁻ (lpSymbolSchwartz hLP 0) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) (c⁻¹ • z)‖ * ‖z‖ ^ s) =
        fun z ↦ F (c⁻¹ • z) := by
      ext z
      dsimp only [F]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hc0.le), ← mul_assoc,
        mul_inv_cancel₀ hc0.ne', one_mul]
    rw [hpt, ← smul_eq_mul]
    exact Measure.integral_comp_inv_smul volume F c
  calc ∫ z : CoordinateSpace d,
        ‖((𝓕⁻ (lpSymbolSchwartz hLP (m : ℤ)) : 𝓢(CoordinateSpace d, ℂ)) :
          CoordinateSpace d → ℂ) z‖ * ‖z‖ ^ s ∂volume
      = |(c : ℝ) ^ Module.finrank ℝ (CoordinateSpace d)|⁻¹ *
          ∫ z : CoordinateSpace d,
            ‖((𝓕⁻ (lpSymbolSchwartz hLP 0) : 𝓢(CoordinateSpace d, ℂ)) :
              CoordinateSpace d → ℂ) (c⁻¹ • z)‖ * ‖z‖ ^ s ∂volume := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only
        rw [hinv z, mul_assoc]
    _ = (|(c : ℝ) ^ Module.finrank ℝ (CoordinateSpace d)|⁻¹ *
          |(c : ℝ) ^ Module.finrank ℝ (CoordinateSpace d)|) *
          ∫ u : CoordinateSpace d, F u ∂volume := by rw [hcov, mul_assoc]
    _ = ∫ u : CoordinateSpace d, F u ∂volume := by
        rw [inv_mul_cancel₀ (abs_ne_zero.2 (pow_ne_zero _ hc0.ne')), one_mul]
    _ = c ^ s * ∫ u : CoordinateSpace d,
          ‖((𝓕⁻ (lpSymbolSchwartz hLP 0) : 𝓢(CoordinateSpace d, ℂ)) :
            CoordinateSpace d → ℂ) u‖ * ‖u‖ ^ s ∂volume := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only [F]
        rw [Real.mul_rpow hc0.le (norm_nonneg u)]
        ring
    _ = _ := by
        congr 1
        dsimp only [c]
        rw [← Real.rpow_intCast (2 : ℝ) (-(m : ℤ)), ← Real.rpow_mul zero_le_two]
        congr 1
        push_cast
        ring

private theorem norm_remainder_tail_term_le {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (k : MultiIndex d) (hk : k ∈ multiIndexLt d α) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g)
        (j : ℕ) (x : CoordinateSpace d),
        ‖(partialDeriv k (besovRep hLP hα hf) x -
            partialSumLt 1 (partialDerivSeq k (lpSmoothSeq hLP (memLPBesov_iff.1 hf).choose))
              j x) *
            momentBlockSeq hLP k (besovRep hLP hβ hg) j x‖ ≤
          C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
            (2 : ℝ) ^ (-((j : ℝ) * (α + β))) := by
  have hk_lt : (k.degree : ℝ) < α := mem_multiIndexLt_iff.1 hk
  have hak : 0 < α - k.degree := sub_pos.2 hk_lt
  have hr : (2 : ℝ) ^ (-(α - k.degree)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_neg_of_pos hak)
  obtain ⟨Cm, hCm0, hCm⟩ := isDyadicBlockSeq_momentBlockSeq hLP hβ k
  let C_f : ℝ :=
    (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ * (2 : ℝ) ^ (α - k.degree) *
      (bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree * (2 : ℝ) ^ α)
  have hCf0 : 0 ≤ C_f :=
    mul_nonneg (mul_nonneg (inv_nonneg.2 (sub_nonneg.2 hr.le)) (by positivity))
      (mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k) (by positivity)) (by positivity))
  refine ⟨C_f * Cm, mul_nonneg hCf0 hCm0, fun {f g} hf hg j x ↦ ?_⟩
  let fBlk := (memLPBesov_iff.1 hf).choose
  let fSeq := lpSmoothSeq hLP fBlk
  have hfSeq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hpd := isDyadicBlockSeq_partialDerivSeq k hfSeq.1
  have hsum : Summable (fun i : ℕ ↦ partialDerivSeq k fSeq i x) := by
    refine .of_norm_bounded ((summable_geometric_of_lt_one (by positivity) hr).mul_left
      (dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq))) fun i ↦ ?_
    refine (norm_dyadicBlock_le hpd.1 i x).trans_eq ?_
    rw [← Real.rpow_mul_natCast zero_le_two, mul_comm (-(α - k.degree)) (i : ℝ), mul_neg, mul_comm]
  have htail :
      partialDeriv k (besovRep hLP hα hf) x - partialSumLt 1 (partialDerivSeq k fSeq) j x =
        ∑' s : ℕ, partialDerivSeq k fSeq ((j - 1) + s) x := by
    rw [besovRep_eq_dyadicSum hLP hα hf (memLPBesov_iff.1 hf).choose_spec.1,
      partialDeriv_dyadicSum_eq_tsum hα hfSeq.1 hk_lt x, partialSumLt_apply]
    change ∑' i : ℕ, partialDerivSeq k fSeq i x -
        ∑ i ∈ Finset.range (j - 1), partialDerivSeq k fSeq i x = _
    rw [← hsum.sum_add_tsum_nat_add (j - 1), add_sub_cancel_left]
    refine tsum_congr fun s ↦ ?_
    rw [add_comm]
  have hsum_s : Summable (fun s : ℕ ↦
      (dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq) *
        ((2 : ℝ) ^ (-(α - k.degree))) ^ (j - 1)) * ((2 : ℝ) ^ (-(α - k.degree))) ^ s) :=
    (summable_geometric_of_lt_one (by positivity) hr).mul_left _
  have hdiff_bd : ‖partialDeriv k (besovRep hLP hα hf) x -
        partialSumLt 1 (partialDerivSeq k fSeq) j x‖ ≤
      C_f * lpBesovNorm χ ϱ α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - k.degree))) := by
    rw [htail]
    refine (norm_tsum_le_tsum_norm (hsum.norm.comp_injective (add_right_injective (j - 1)))).trans
      ?_
    refine ((hsum.norm.comp_injective (add_right_injective (j - 1))).tsum_le_tsum
      (fun s ↦ ?_) hsum_s).trans ?_
    · refine (norm_dyadicBlock_le hpd.1 ((j - 1) + s) x).trans_eq ?_
      dsimp only [fSeq, fBlk]
      rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_mul_natCast zero_le_two,
        mul_assoc (dyadicNorm (α - k.degree) ∞ ∞ _), ← Real.rpow_add two_pos]
      have hexp : -((((j - 1) + s : ℕ) : ℝ) * (α - k.degree)) =
          -(α - k.degree) * ((j - 1 : ℕ) : ℝ) + -(α - k.degree) * (s : ℝ) := by
        push_cast; ring
      rw [hexp, mul_comm]
    · rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hr]
      have hdn : dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq) ≤
          bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree *
            ((2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ f) :=
        hpd.2.trans (mul_le_mul_of_nonneg_left hfSeq.2
          (mul_nonneg (bernsteinConst_nonneg d k) (by positivity)))
      have hj_pow : ((2 : ℝ) ^ (-(α - k.degree))) ^ (j - 1) ≤
          (2 : ℝ) ^ (α - k.degree) * (2 : ℝ) ^ (-((j : ℝ) * (α - k.degree))) := by
        rw [← Real.rpow_mul_natCast zero_le_two, ← Real.rpow_add two_pos]
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        rcases j with _ | m
        · simp [hak.le]
        · simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
          linarith
      calc (dyadicNorm (α - k.degree) ∞ ∞ (partialDerivSeq k fSeq) *
              ((2 : ℝ) ^ (-(α - k.degree))) ^ (j - 1)) * (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹
          ≤ ((bernsteinConst d k * (4 / 3 : ℝ) ^ k.degree *
                ((2 : ℝ) ^ α * lpBesovNorm χ ϱ α ∞ ∞ f)) *
              ((2 : ℝ) ^ (α - k.degree) * (2 : ℝ) ^ (-((j : ℝ) * (α - k.degree))))) *
              (1 - (2 : ℝ) ^ (-(α - k.degree)))⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hdn hj_pow (by positivity)
                (mul_nonneg (mul_nonneg (bernsteinConst_nonneg d k) (by positivity))
                  (mul_nonneg (by positivity) (lpBesovNorm_nonneg _ _ _ _ _ f))))
              (inv_nonneg.2 (sub_nonneg.2 hr.le))
        _ = C_f * lpBesovNorm χ ϱ α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - k.degree))) := by
            dsimp only [C_f]; ring
  have hm_bd : ‖momentBlockSeq hLP k (besovRep hLP hβ hg) j x‖ ≤
      Cm * lpBesovNorm χ ϱ β ∞ ∞ g * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) := by
    refine (norm_dyadicBlock_le (hCm hg).1 j x).trans ?_
    calc (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) *
          dyadicNorm (β + k.degree) ∞ ∞ (momentBlockSeq hLP k (besovRep hLP hβ hg))
        ≤ (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree))) * (Cm * lpBesovNorm χ ϱ β ∞ ∞ g) :=
          mul_le_mul_of_nonneg_left (hCm hg).2 (by positivity)
      _ = _ := by ring
  rw [norm_mul]
  calc ‖partialDeriv k (besovRep hLP hα hf) x - partialSumLt 1 (partialDerivSeq k fSeq) j x‖ *
        ‖momentBlockSeq hLP k (besovRep hLP hβ hg) j x‖
      ≤ (C_f * lpBesovNorm χ ϱ α ∞ ∞ f * (2 : ℝ) ^ (-((j : ℝ) * (α - k.degree)))) *
          (Cm * lpBesovNorm χ ϱ β ∞ ∞ g * (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree)))) :=
        mul_le_mul hdiff_bd hm_bd (norm_nonneg _)
          (mul_nonneg (mul_nonneg hCf0 (lpBesovNorm_nonneg _ _ _ _ _ f)) (by positivity))
    _ = C_f * Cm * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
          ((2 : ℝ) ^ (-((j : ℝ) * (α - k.degree))) *
            (2 : ℝ) ^ (-((j : ℝ) * (β + k.degree)))) := by ring
    _ = C_f * Cm * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
          (2 : ℝ) ^ (-((j : ℝ) * (α + β))) := by
        rw [← Real.rpow_add two_pos]
        congr 2; ring

/-- **Dyadic block bound for `remainderBlockSeq`**: for $\alpha, \beta \in (0, \infty) \setminus
\mathbb{N}$ with $\alpha + \beta \notin \mathbb{N}$ and $f \in B^\alpha_{\infty,\infty},
g \in B^\beta_{\infty,\infty}$, the remainder sequence `remainderBlockSeq` belongs to
$\mathbb{B}^{\alpha + \beta}$ with norm $\lesssim \|f\|_{B^\alpha_{\infty,\infty}}
\|g\|_{B^\beta_{\infty,\infty}}$. -/
theorem isDyadicBlockSeq_remainderBlockSeq {χ ϱ : CoordinateSpace d → ℝ}
    (hLP : IsLPPartition d χ ϱ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hα_not : ∀ n : ℕ, α ≠ n) (hβ_not : ∀ n : ℕ, β ≠ n)
    (hαβ_not : ∀ n : ℕ, α + β ≠ n) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f g : 𝓢'(CoordinateSpace d, ℂ)}
        (hf : MemLPBesov χ ϱ α ∞ ∞ f) (hg : MemLPBesov χ ϱ β ∞ ∞ g),
        IsDyadicBlockSeq (8 / 3) (α + β) ∞ ∞ (remainderBlockSeq hLP hα hf hg hβ) ∧
          dyadicNorm (α + β) ∞ ∞ (remainderBlockSeq hLP hα hf hg hβ) ≤
            C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g := by
  obtain ⟨Cfg, hCfg0, hfg_mem⟩ := bonyParaproduct_memLPBesov_of_pos hLP hα
    (p₁ := ∞) (p₂ := ∞) (p := ∞) (q₁ := ∞) (q₂ := ∞)
  obtain ⟨C₁, hC₁0, hω⟩ := norm_omegaTwo_le hLP hα hβ hα_not hβ_not hαβ_not
  let I₀ : ℝ := ∫ u : CoordinateSpace d,
    ‖((𝓕⁻ (lpSymbolSchwartz hLP 0) : 𝓢(CoordinateSpace d, ℂ)) : CoordinateSpace d → ℂ) u‖ *
      ‖u‖ ^ (α + β) ∂volume
  have hI₀0 : 0 ≤ I₀ := integral_nonneg fun u ↦ mul_nonneg (norm_nonneg _) (by positivity)
  let CA : ℝ := C₁ * ((2 : ℝ) ^ (α + β) * I₀)
  have hCA0 : 0 ≤ CA := by positivity
  let C0 : ℝ := (2 : ℝ) ^ β * Cfg
  have hC00 : 0 ≤ C0 := mul_nonneg (by positivity) hCfg0
  let Ct_fn : MultiIndex d → ℝ := fun k ↦
    if hk : k ∈ multiIndexLt d α then
      (norm_remainder_tail_term_le hLP hα hβ k hk).choose
    else 0
  have hCt_nonneg (k : MultiIndex d) : 0 ≤ Ct_fn k := by
    dsimp only [Ct_fn]
    split_ifs with hk
    · exact (norm_remainder_tail_term_le hLP hα hβ k hk).choose_spec.1
    · exact le_rfl
  let CB : ℝ := ∑ k ∈ multiIndexLt d α, Ct_fn k
  have hCB0 : 0 ≤ CB := Finset.sum_nonneg fun k _ ↦ hCt_nonneg k
  let C : ℝ := max C0 (CA + CB)
  have hC0' : 0 ≤ C := le_max_of_le_left hC00
  refine ⟨C, hC0', fun {f g} hf hg ↦ ?_⟩
  let hfg : MemLPBesov χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) := (hfg_mem hf hg).2.1
  let fgBlk := (memLPBesov_iff.1 hfg).choose
  let fBlk := (memLPBesov_iff.1 hf).choose
  let fgSeq := lpSmoothSeq hLP fgBlk
  let fSeq := lpSmoothSeq hLP fBlk
  let gRep := besovRep hLP hβ hg
  have hfg_seq := isDyadicBlockSeq_lpSmoothSeq hLP hfg (memLPBesov_iff.1 hfg).choose_spec.1
  have hf_seq := isDyadicBlockSeq_lpSmoothSeq hLP hf (memLPBesov_iff.1 hf).choose_spec.1
  have hcd (j : ℕ) : ContDiff ℝ ∞ (remainderBlockSeq hLP hα hf hg hβ j) := by
    refine (hfg_seq.1.2.1 j).sub (ContDiff.sum fun k hk ↦ ?_)
    have hk_lt : (k.degree : ℝ) < α := mem_multiIndexLt_iff.1 hk
    have hak : 0 < α - k.degree := sub_pos.2 hk_lt
    have hk_seq := isDyadicBlockSeq_partialDerivSeq k hf_seq.1
    obtain ⟨_, _, hm⟩ := isDyadicBlockSeq_momentBlockSeq hLP hβ k
    exact (isDyadicBlockSeq_bpairProd 1 hak hk_seq.1 (hm hg).1).1.2.1 j
  have hbd (j : ℕ) (x : CoordinateSpace d) :
      ‖remainderBlockSeq hLP hα hf hg hβ j x‖ ≤
        (C * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g) *
          (2 : ℝ) ^ (-((j : ℝ) * (α + β))) := by
    rcases j with _ | m
    · rw [remainderBlockSeq_apply]
      have h0 : ∑ k ∈ multiIndexLt d α,
          bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) 0 x = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by simp
      rw [h0, sub_zero]
      have hfg0 : ‖fgSeq 0 x‖ ≤
          (2 : ℝ) ^ β * lpBesovNorm χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) := by
        dsimp only [fgSeq, fgBlk]
        have hblk0 := norm_dyadicBlock_le hfg_seq.1 0 x
        simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, one_mul] at hblk0
        exact hblk0.trans hfg_seq.2
      have hnorm : lpBesovNorm χ ϱ β ∞ ∞ (bonyParaproduct χ ϱ f g) ≤
          Cfg * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g := (hfg_mem hf hg).2.2
      have h0' : ‖fgSeq 0 x‖ ≤ C0 * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g :=
        hfg0.trans ((mul_le_mul_of_nonneg_left hnorm (by positivity)).trans_eq (by
          dsimp only [C0]; ring))
      simp only [Nat.cast_zero, zero_mul, neg_zero, Real.rpow_zero, mul_one]
      exact h0'.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C0 (CA + CB))
          (lpBesovNorm_nonneg _ _ _ _ _ f))
        (lpBesovNorm_nonneg _ _ _ _ _ g))
    · have hsplit : remainderBlockSeq hLP hα hf hg hβ (m + 1) x =
          (fgSeq (m + 1) x - ∑ k ∈ multiIndexLt d α,
            partialDeriv k (besovRep hLP hα hf) x * momentBlockSeq hLP k gRep (m + 1) x) +
          ∑ k ∈ multiIndexLt d α,
            (partialDeriv k (besovRep hLP hα hf) x -
              partialSumLt 1 (partialDerivSeq k fSeq) (m + 1) x) *
              momentBlockSeq hLP k gRep (m + 1) x := by
        rw [remainderBlockSeq_apply]
        dsimp only [fgSeq, fgBlk, fSeq, fBlk, gRep]
        simp only [bpairProd_apply, sub_mul, Finset.sum_sub_distrib]
        abel
      rw [hsplit]
      have hA_int := remainder_main_part_eq_integral_omegaTwo hLP hα hβ hf hg (m := m) x
      have hA_bd : ‖fgSeq (m + 1) x - ∑ k ∈ multiIndexLt d α,
            partialDeriv k (besovRep hLP hα hf) x * momentBlockSeq hLP k gRep (m + 1) x‖ ≤
          CA * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
            (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β))) := by
        rw [hA_int]
        let K : 𝓢(CoordinateSpace d, ℂ) := 𝓕⁻ (lpSymbolSchwartz hLP (m : ℤ))
        have hdom_int : Integrable (fun y : CoordinateSpace d ↦
            ‖(K : CoordinateSpace d → ℂ) (x - y)‖ *
              (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                ‖x - y‖ ^ (α + β))) volume := by
          refine (integrable_sub_left_iff x _).1 ?_
          let N : ℕ := Nat.ceil (α + β)
          have hN : α + β ≤ N := Nat.le_ceil _
          have hint_pow : Integrable (fun z : CoordinateSpace d ↦
              ((‖z‖ ^ 0 * ‖(K : CoordinateSpace d → ℂ) z‖) +
                (‖z‖ ^ N * ‖(K : CoordinateSpace d → ℂ) z‖)) *
                (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g)) volume :=
            ((K.integrable_pow_mul volume 0).add (K.integrable_pow_mul volume N)).mul_const _
          have hae_dom0 : AEStronglyMeasurable (fun z : CoordinateSpace d ↦
              ‖(K : CoordinateSpace d → ℂ) z‖ *
                (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                  ‖z‖ ^ (α + β))) volume :=
            K.continuous.norm.aestronglyMeasurable.mul
              (continuous_const.mul (continuous_norm.rpow_const fun _ ↦
                Or.inr (add_pos hα hβ).le)).aestronglyMeasurable
          have hae_dom : AEStronglyMeasurable (fun z : CoordinateSpace d ↦
              ‖(K : CoordinateSpace d → ℂ) (x - (x - z))‖ *
                (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                  ‖x - (x - z)‖ ^ (α + β))) volume := by
            simpa only [sub_sub_cancel] using hae_dom0
          refine hint_pow.mono' hae_dom (.of_forall fun z ↦ ?_)
          simp only [sub_sub_cancel]
          have hC1_nn : 0 ≤ C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g :=
            mul_nonneg (mul_nonneg hC₁0 (lpBesovNorm_nonneg _ _ _ _ _ f))
              (lpBesovNorm_nonneg _ _ _ _ _ g)
          rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _)
            (mul_nonneg hC1_nn (by positivity)))]
          have hz_rpow : ‖z‖ ^ (α + β) ≤ 1 + ‖z‖ ^ N := by
            rcases le_or_gt ‖z‖ 1 with hz1 | hz1
            · exact (Real.rpow_le_one (norm_nonneg z) hz1 (add_pos hα hβ).le).trans
                (le_add_of_nonneg_right (by positivity))
            · exact (Real.rpow_le_rpow_of_exponent_le hz1.le hN).trans
                (by rw [Real.rpow_natCast]; exact le_add_of_nonneg_left zero_le_one)
          have h1 : ‖(K : CoordinateSpace d → ℂ) z‖ *
                (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g * ‖z‖ ^ (α + β)) ≤
              ‖(K : CoordinateSpace d → ℂ) z‖ *
                (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g * (1 + ‖z‖ ^ N)) := by
            gcongr
          refine h1.trans_eq ?_
          simp only [pow_zero, one_mul]
          ring
        have hle_pt : ∀ᵐ y ∂volume,
            ‖(K : CoordinateSpace d → ℂ) (x - y) * omegaTwo hLP hα hβ hf hg y x‖ ≤
              ‖(K : CoordinateSpace d → ℂ) (x - y)‖ *
                (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                  ‖x - y‖ ^ (α + β)) := .of_forall fun y ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left ((hω hf hg y x).trans_eq (by rw [norm_sub_rev]))
            (norm_nonneg _)
        refine (norm_integral_le_of_norm_le hdom_int hle_pt).trans ?_
        rw [← MeasureTheory.integral_sub_left_eq_self _ volume x]
        have hcov_r : (fun z : CoordinateSpace d ↦
            ‖(K : CoordinateSpace d → ℂ) (x - (x - z))‖ *
              (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                ‖x - (x - z)‖ ^ (α + β))) =
            fun z ↦ (C₁ * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g) *
              (‖(K : CoordinateSpace d → ℂ) z‖ * ‖z‖ ^ (α + β)) := by
          ext z; simp only [sub_sub_cancel]; ring
        rw [hcov_r, integral_const_mul, integral_norm_lpSymbol_mul_rpow χ ϱ hLP (α + β) m]
        have hexp : (2 : ℝ) ^ (-((m : ℝ) * (α + β))) =
            (2 : ℝ) ^ (α + β) * (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β))) := by
          rw [← Real.rpow_add two_pos]; congr 1; push_cast; ring
        rw [hexp]
        dsimp only [CA, I₀, K]
        ring_nf
        exact le_rfl
      have hB_bd : ‖∑ k ∈ multiIndexLt d α,
            (partialDeriv k (besovRep hLP hα hf) x -
              partialSumLt 1 (partialDerivSeq k fSeq) (m + 1) x) *
              momentBlockSeq hLP k gRep (m + 1) x‖ ≤
          CB * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
            (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β))) := by
        refine (norm_sum_le _ _).trans ?_
        calc ∑ k ∈ multiIndexLt d α,
              ‖(partialDeriv k (besovRep hLP hα hf) x -
                partialSumLt 1 (partialDerivSeq k fSeq) (m + 1) x) *
                momentBlockSeq hLP k gRep (m + 1) x‖
            ≤ ∑ k ∈ multiIndexLt d α,
                Ct_fn k * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                  (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              dsimp only [Ct_fn]
              rw [dite_eq_left hk]
              exact (norm_remainder_tail_term_le hLP hα hβ k hk).choose_spec.2 hf hg (m + 1) x
          _ = CB * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
                (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β))) := by
              dsimp only [CB]
              rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      refine (norm_add_le _ _).trans ((add_le_add hA_bd hB_bd).trans ?_)
      have hle_c : CA + CB ≤ C := le_max_right _ _
      have hnn : 0 ≤ lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
          (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β))) :=
        mul_nonneg (mul_nonneg (lpBesovNorm_nonneg _ _ _ _ _ f)
          (lpBesovNorm_nonneg _ _ _ _ _ g)) (by positivity)
      calc CA * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
              (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β))) +
            CB * lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
              (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β)))
          = (CA + CB) * (lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
              (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β)))) := by ring
        _ ≤ C * (lpBesovNorm χ ϱ α ∞ ∞ f * lpBesovNorm χ ϱ β ∞ ∞ g *
              (2 : ℝ) ^ (-(((m + 1 : ℕ) : ℝ) * (α + β)))) :=
            mul_le_mul_of_nonneg_right hle_c hnn
        _ = _ := by ring
  have hvan : ∀ (j : ℕ) (w : Lp ℂ ∞ (volume : Measure (CoordinateSpace d))),
      (w : CoordinateSpace d → ℂ) =ᵐ[volume] remainderBlockSeq hLP hα hf hg hβ j →
      IsVanishingOn (𝓕 (w : 𝓢'(CoordinateSpace d, ℂ)) : 𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) ((8 / 3 : ℝ) * 2 ^ j))ᶜ := by
    intro j w hw
    have hfg_van : IsVanishingOn
        (𝓕 ((memLp_dyadicBlock hfg_seq.1 j).toLp (fgSeq j) : 𝓢'(CoordinateSpace d, ℂ)) :
          𝓢'(CoordinateSpace d, ℂ))
        (closedBall (0 : CoordinateSpace d) ((8 / 3 : ℝ) * 2 ^ j))ᶜ := by
      have hfg_mono := hfg_seq.1.mono_radius (show (4 / 3 : ℝ) ≤ 8 / 3 by norm_num)
      have hvan0 := hfg_mono.2.2.choose_spec.2.1 j
      have hae0 := hfg_mono.2.2.choose_spec.1 j
      have hlp_eq : hfg_mono.2.2.choose j =
          (memLp_dyadicBlock hfg_seq.1 j).toLp (fgSeq j) :=
        Lp.ext (hae0.trans (memLp_dyadicBlock hfg_seq.1 j).coeFn_toLp.symm)
      rw [← hlp_eq]
      exact hvan0
    have hterm_seq (k : MultiIndex d) (hk : k ∈ multiIndexLt d α) :
        IsDyadicBlockSeq (8 / 3) (β + k.degree) ∞ ∞
          (bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep)) := by
      have hk_lt : (k.degree : ℝ) < α := mem_multiIndexLt_iff.1 hk
      have hak : 0 < α - k.degree := sub_pos.2 hk_lt
      have hk_seq := isDyadicBlockSeq_partialDerivSeq k hf_seq.1
      obtain ⟨_, _, hm⟩ := isDyadicBlockSeq_momentBlockSeq hLP hβ k
      simpa only [show (4 / 3 : ℝ) + 4 / 3 = 8 / 3 by norm_num] using
        (isDyadicBlockSeq_bpairProd 1 hak hk_seq.1 (hm hg).1).1
    let termLp : MultiIndex d → Lp ℂ ∞ (volume : Measure (CoordinateSpace d)) := fun k ↦
      if hk : k ∈ multiIndexLt d α then
        (memLp_dyadicBlock (hterm_seq k hk) j).toLp
          (bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) j)
      else 0
    have hw_eq_lp : w = (memLp_dyadicBlock hfg_seq.1 j).toLp (fgSeq j) -
        ∑ k ∈ multiIndexLt d α, termLp k := by
      refine Lp.ext (hw.trans ?_)
      have hae_sum :
          ((∑ k ∈ multiIndexLt d α, termLp k : Lp ℂ ∞ volume) : CoordinateSpace d → ℂ) =ᵐ[volume]
            fun y ↦ ∑ k ∈ multiIndexLt d α,
              bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) j y := by
        refine (coeFn_lp_finsetSum_multiIndex (multiIndexLt d α) termLp).trans ?_
        have hae_k : ∀ᵐ y ∂volume, ∀ k ∈ multiIndexLt d α,
            (termLp k : CoordinateSpace d → ℂ) y =
              bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) j y := by
          rw [ae_all_iff]
          intro k
          by_cases hk : k ∈ multiIndexLt d α
          · dsimp only [termLp]
            rw [dite_eq_left hk]
            exact (memLp_dyadicBlock (hterm_seq k hk) j).coeFn_toLp.mono fun y hy _ ↦ hy
          · exact .of_forall fun _ hmem ↦ absurd hmem hk
        filter_upwards [hae_k] with y hy
        exact Finset.sum_congr rfl fun k hk ↦ hy k hk
      filter_upwards [Lp.coeFn_sub ((memLp_dyadicBlock hfg_seq.1 j).toLp (fgSeq j)) _,
        (memLp_dyadicBlock hfg_seq.1 j).coeFn_toLp, hae_sum] with y hsub hfg_y hsum_y
      rw [remainderBlockSeq_apply, hsub, Pi.sub_apply, hfg_y, hsum_y]
    rw [hw_eq_lp, Lp.toTemperedDistribution_sub, Lp.toTemperedDistribution_sum]
    intro ψ hψ
    change (𝓕 (((memLp_dyadicBlock hfg_seq.1 j).toLp (fgSeq j) : 𝓢'(CoordinateSpace d, ℂ)) -
        ∑ k ∈ multiIndexLt d α, (termLp k : 𝓢'(CoordinateSpace d, ℂ))) :
      𝓢'(CoordinateSpace d, ℂ)) ψ = 0
    have hfour_sub :
        (𝓕 (((memLp_dyadicBlock hfg_seq.1 j).toLp (fgSeq j) : 𝓢'(CoordinateSpace d, ℂ)) -
            ∑ k ∈ multiIndexLt d α, (termLp k : 𝓢'(CoordinateSpace d, ℂ))) :
          𝓢'(CoordinateSpace d, ℂ)) =
          (𝓕 ((memLp_dyadicBlock hfg_seq.1 j).toLp (fgSeq j) : 𝓢'(CoordinateSpace d, ℂ)) :
            𝓢'(CoordinateSpace d, ℂ)) -
          ∑ k ∈ multiIndexLt d α, (𝓕 (termLp k : 𝓢'(CoordinateSpace d, ℂ)) :
            𝓢'(CoordinateSpace d, ℂ)) := by
      rw [← fourierCLM_apply (R := ℂ) (E := 𝓢'(CoordinateSpace d, ℂ)), map_sub, map_sum]
      simp only [fourierCLM_apply]
    rw [hfour_sub, _root_.sub_apply]
    have h1 := hfg_van ψ hψ
    have h2 :
        (∑ k ∈ multiIndexLt d α, (𝓕 (termLp k : 𝓢'(CoordinateSpace d, ℂ)) :
          𝓢'(CoordinateSpace d, ℂ))) ψ = 0 := by
      rw [_root_.sum_apply]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      dsimp only [termLp]
      rw [dite_eq_left hk]
      have hs_van := (hterm_seq k hk).2.2.choose_spec.2.1 j
      have hs_eq : (hterm_seq k hk).2.2.choose j =
          (memLp_dyadicBlock (hterm_seq k hk) j).toLp
            (bpairProd 1 (partialDerivSeq k fSeq) (momentBlockSeq hLP k gRep) j) :=
        Lp.ext (((hterm_seq k hk).2.2.choose_spec.1 j).trans
          (memLp_dyadicBlock (hterm_seq k hk) j).coeFn_toLp.symm)
      rw [← hs_eq]
      exact hs_van ψ hψ
    rw [h1, h2, sub_zero]
  exact isDyadicBlockSeq_and_dyadicNorm_le_of_top (by norm_num)
    (mul_nonneg (mul_nonneg hC0' (lpBesovNorm_nonneg _ _ _ _ _ f))
      (lpBesovNorm_nonneg _ _ _ _ _ g)) hcd hbd hvan

end RemainderSequenceLemma

end Papers.arxiv_2409_10817
