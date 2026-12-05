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
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import TauCeti.Analysis.Convolution.Young
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Fourier, Convolution, Dilation, Involution, and Modulus Operators on $L^2(\mathbb{R}^d)$

Algebraic, continuity, Plancherel, and Fourier-intertwining properties of spatial convolution
$f * \psi$, pointwise modulus $|f|$, filter involution $\psi^*(x) = \overline{\psi(-x)}$, and
matrix dilations $D_A^1$, $D_A^2$ on $L^2(\mathbb{R}^d; \mathbb{C})$ for `arXiv:2406.05121v2`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.convL2_zero`, `convL2_add`, `convL2_smul`, `convL2_sub`,
  `norm_convL2_le_l1`, `continuous_convL2`, `fourier_convL2`, `norm_convL2_sq`,
  `norm_convL2_le_sup`: $L^2 \times L^1$ convolution linearity, Young & Plancherel identities.
* `Papers.arxiv_2406_05121.fourier_involutionFilter`, `dilateL2_one`, `dilateL2_mul`,
  `dilateL2_symm`, `dilateSignal1_mul`, `dilateFilter1_mul`, `fourier_dilateFilter1`,
  `fourier_dilateL2`: involution and $\mathrm{GL}_d(\mathbb{R})$ dilation Fourier intertwining.
* `Papers.arxiv_2406_05121.norm_modulusL2`, `norm_modulusL2_sub_le`,
  `tendsto_fourier_filter_cocompact`, `fourier_L2_ae_eq_fourier_L1`, `norm_sq_l2Signal`:
  modulus, Riemann–Lebesgue decay, and shared $L^2$/Fourier helpers.

## Source correspondence

* Sections 1.4–1.5 (`ACHA_FuGe25.tex`, lines 270–350): matrix dilations,
  involution, convolution, modulus, and Riemann–Lebesgue filter decay.

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Convolution SchwartzMap

/-! ### Convolution, Fourier Transform, Dilation, Involution, and Modulus APIs -/

/-- Spatial convolution of the zero signal with any filter $\psi$ vanishes. -/
@[simp]
theorem convL2_zero {d : ℕ} (ψ : FilterFun d) : convL2 (0 : L2Signal d) ψ = 0 := by
  have hcongr := convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ)
    (Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d))) (ae_eq_refl (⇑ψ.1))
  rw [Lp.ext_iff]
  filter_upwards [coeFn_convL2 (0 : L2Signal d) ψ,
    Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d))] with x hx h0
  rw [hx, h0, Pi.zero_apply, congrFun hcongr x, zero_convolution, Pi.zero_apply]

/-- Spatial convolution `convL2 · ψ` is additive in the input signal. -/
theorem convL2_add {d : ℕ} (f g : L2Signal d) (ψ : FilterFun d) :
    convL2 (f + g) ψ = convL2 f ψ + convL2 g ψ := by
  have hf : ConvolutionExists (⇑f) (⇑ψ.1) (ContinuousLinearMap.mul ℂ ℂ) volume :=
    ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℂ ℂ)
      (Lp.memLp f) (Lp.memLp ψ.1)
  have hg : ConvolutionExists (⇑g) (⇑ψ.1) (ContinuousLinearMap.mul ℂ ℂ) volume :=
    ConvolutionExists.of_memLp_memLp (L := ContinuousLinearMap.mul ℂ ℂ)
      (Lp.memLp g) (Lp.memLp ψ.1)
  have hcongr := convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ)
    (Lp.coeFn_add f g) (ae_eq_refl (⇑ψ.1))
  rw [Lp.ext_iff]
  filter_upwards [coeFn_convL2 (f + g) ψ, Lp.coeFn_add (convL2 f ψ) (convL2 g ψ),
    coeFn_convL2 f ψ, coeFn_convL2 g ψ] with x hfg hadd hfx hgx
  rw [hfg, hadd, Pi.add_apply, hfx, hgx, congrFun hcongr x, hf.add_distrib hg, Pi.add_apply]

/-- Spatial convolution `convL2 · ψ` commutes with complex scalar multiplication. -/
theorem convL2_smul {d : ℕ} (c : ℂ) (f : L2Signal d) (ψ : FilterFun d) :
    convL2 (c • f) ψ = c • convL2 f ψ := by
  have hcongr := convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ)
    (Lp.coeFn_smul c f) (ae_eq_refl (⇑ψ.1))
  rw [Lp.ext_iff]
  filter_upwards [coeFn_convL2 (c • f) ψ, Lp.coeFn_smul c (convL2 f ψ),
    coeFn_convL2 f ψ] with x hcf hsmul hfx
  rw [hcf, hsmul, Pi.smul_apply, hfx, congrFun hcongr x, smul_convolution, Pi.smul_apply]

/-- Spatial convolution `convL2 · ψ` respects subtraction in the input signal. -/
theorem convL2_sub {d : ℕ} (f g : L2Signal d) (ψ : FilterFun d) :
    convL2 (f - g) ψ = convL2 f ψ - convL2 g ψ := by
  rw [sub_eq_add_neg, convL2_add, ← neg_one_smul ℂ g, convL2_smul, neg_one_smul, ← sub_eq_add_neg]

/-- Young's $L^2 \times L^1 \to L^2$ norm estimate $\|f * \psi\|_2 \le \|\psi\|_1 \|f\|_2$. -/
theorem norm_convL2_le_l1 {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) :
    ‖convL2 f ψ‖ ≤ (∫ x : Eucl d, ‖ψ.1 x‖) * ‖f‖ := by
  have hsymm : ((⇑f) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) =
      ((⇑ψ.1) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑f)) :=
    convolution_symm (ContinuousLinearMap.mul ℂ ℂ)
      (ContinuousLinearMap.ext fun a ↦ ContinuousLinearMap.ext fun b ↦ mul_comm b a)
  have hmul_le : ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ ≤ 1 := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.mpr (ContinuousLinearMap.opNorm_mul_le ℂ ℂ)
  have he : eLpNorm (⇑(convL2 f ψ)) 2 volume ≤
      eLpNorm (⇑ψ.1) 1 volume * eLpNorm (⇑f) 2 volume := by
    calc eLpNorm (⇑(convL2 f ψ)) 2 volume
        = eLpNorm ((⇑ψ.1) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑f)) 2 volume := by
          rw [eLpNorm_congr_ae (coeFn_convL2 f ψ), hsymm]
      _ ≤ ‖ContinuousLinearMap.mul ℂ ℂ‖ₑ * eLpNorm (⇑ψ.1) 1 volume *
            eLpNorm (⇑f) 2 volume :=
          eLpNorm_convolution_le (L := ContinuousLinearMap.mul ℂ ℂ) ψ.2.aestronglyMeasurable
            (Lp.aestronglyMeasurable f) (by norm_num)
      _ ≤ 1 * eLpNorm (⇑ψ.1) 1 volume * eLpNorm (⇑f) 2 volume := by gcongr
      _ = eLpNorm (⇑ψ.1) 1 volume * eLpNorm (⇑f) 2 volume := by rw [one_mul]
  have hfin : eLpNorm (⇑ψ.1) 1 volume * eLpNorm (⇑f) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (memLp_one_iff_integrable.mpr ψ.2).eLpNorm_lt_top.ne
      (Lp.memLp f).eLpNorm_lt_top.ne
  rw [Lp.norm_def, Lp.norm_def]
  have h1 : (eLpNorm (⇑ψ.1) 1 volume).toReal = ∫ x : Eucl d, ‖ψ.1 x‖ := by
    rw [integral_norm_eq_lintegral_eNorm ψ.2.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm ψ.2.aestronglyMeasurable]
  rw [← h1, ← ENNReal.toReal_mul]
  exact (ENNReal.toReal_le_toReal (Lp.memLp _).eLpNorm_lt_top.ne hfin).mpr he

private def convL2CLM {d : ℕ} (ψ : FilterFun d) : L2Signal d →L[ℂ] L2Signal d :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ convL2 f ψ
      map_add' := fun f g ↦ convL2_add f g ψ
      map_smul' := fun c f ↦ convL2_smul c f ψ }
    (∫ x : Eucl d, ‖ψ.1 x‖)
    (fun f ↦ norm_convL2_le_l1 f ψ)

/-- Continuity of spatial convolution `f ↦ convL2 f ψ` on $L^2(\mathbb{R}^d)$. -/
theorem continuous_convL2 {d : ℕ} (ψ : FilterFun d) :
    Continuous (fun f : L2Signal d ↦ convL2 f ψ) :=
  (convL2CLM ψ).continuous

/-- Continuity of the Fourier integral $\widehat{f}$ for any integrable function
$f \in L^1(\mathbb{R}^d; \mathbb{C})$. -/
theorem continuous_fourier_L1 {d : ℕ} {f : Eucl d → ℂ} (hf : Integrable f volume) :
    Continuous (𝓕 f) :=
  hf.continuous_fourier

/-- Continuity of the Fourier transform $\widehat{\psi}$ of a filter
$\psi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
theorem continuous_fourier_filter {d : ℕ} (ψ : FilterFun d) :
    Continuous (𝓕 (⇑ψ.1)) :=
  ψ.2.continuous_fourier

/-- Agreement almost everywhere of the unitary $L^2(\mathbb{R}^d)$ Fourier transform and the
pointwise $L^1(\mathbb{R}^d)$ Fourier integral for signals in
$L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
theorem fourier_L2_ae_eq_fourier_L1 {d : ℕ} (h : L2Signal d)
    (hh : Integrable (⇑h) volume) :
    (𝓕 h : L2Signal d) =ᵐ[volume] 𝓕 (⇑h) := by
  have htoLp : h = (Lp.memLp h).toLp (⇑h) :=
    Lp.ext_iff.mpr (Lp.memLp h).coeFn_toLp.symm
  conv_lhs => rw [htoLp]
  exact hh.coeFn_fourier_toLp (Lp.memLp h)

private lemma memLp_fourier_filter_top {d : ℕ} (ψ : FilterFun d) :
    MemLp (𝓕 (⇑ψ.1)) ∞ (volume : Measure (Eucl d)) :=
  memLp_iff.mpr <| (TauCeti.eLpNorm_fourier_top_le (⇑ψ.1)).trans_lt
    (memLp_one_iff_integrable.mpr ψ.2).eLpNorm_lt_top

private lemma convL2_eq_fourierMultiplierCLM {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) :
    convL2 f ψ =
      Lp.fourierMultiplierCLM ℂ ((memLp_fourier_filter_top ψ).toLp (𝓕 (⇑ψ.1))) f := by
  let m : Lp ℂ ∞ (volume : Measure (Eucl d)) := (memLp_fourier_filter_top ψ).toLp (𝓕 (⇑ψ.1))
  change convL2CLM ψ f = Lp.fourierMultiplierCLM ℂ m f
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq (convL2CLM ψ).continuous (Lp.fourierMultiplierCLM ℂ m).continuous) fun φ ↦ ?_
  apply (Lp.fourierTransformₗᵢ (Eucl d) ℂ).injective
  change 𝓕 (convL2 (φ.toLp 2) ψ) = 𝓕 (Lp.fourierMultiplierCLM ℂ m (φ.toLp 2))
  rw [Lp.fourier_fourierMultiplierCLM, SchwartzMap.toLp_fourier_eq]
  have hconv_eq : ((⇑(φ.toLp 2)) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) =
      ((⇑φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) :=
    convolution_congr (L := ContinuousLinearMap.mul ℂ ℂ) (φ.coeFn_toLp 2) (ae_eq_refl (⇑ψ.1))
  have hint_conv : Integrable ((⇑φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) volume :=
    φ.integrable.integrable_convolution (L := ContinuousLinearMap.mul ℂ ℂ) ψ.2
  have hae_conv : (convL2 (φ.toLp 2) ψ : Eucl d → ℂ) =ᵐ[volume]
      ((⇑φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) :=
    hconv_eq ▸ coeFn_convL2 (φ.toLp 2) ψ
  have hmem_conv : MemLp ((⇑φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) 2 volume :=
    (Lp.memLp (convL2 (φ.toLp 2) ψ)).ae_eq hae_conv
  have htoLp_eq : convL2 (φ.toLp 2) ψ =
      hmem_conv.toLp ((⇑φ) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (⇑ψ.1)) := by
    rw [Lp.ext_iff]
    exact hae_conv.trans hmem_conv.coeFn_toLp.symm
  rw [htoLp_eq, Lp.ext_iff]
  filter_upwards [hint_conv.coeFn_fourier_toLp hmem_conv,
    Lp.coeFn_lpSMul (r := 2) m ((𝓕 φ).toLp 2),
    (memLp_fourier_filter_top ψ).coeFn_toLp, (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply', h3, h4, smul_eq_mul, mul_comm,
    Real.fourier_mul_convolution_eq φ.integrable ψ.2 ξ]
  rfl

/-- Convolution theorem for $f \in L^2(\mathbb{R}^d)$ and
$\psi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$:
$\widehat{f * \psi}(\xi) = \widehat{f}(\xi) \widehat{\psi}(\xi)$ almost everywhere. -/
theorem fourier_convL2 {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) :
    (𝓕 (convL2 f ψ) : L2Signal d) =ᵐ[volume]
      fun ξ : Eucl d ↦ (𝓕 f : L2Signal d) ξ * 𝓕 (⇑ψ.1) ξ := by
  rw [convL2_eq_fourierMultiplierCLM f ψ, Lp.fourier_fourierMultiplierCLM]
  filter_upwards [Lp.coeFn_lpSMul (r := 2)
      ((memLp_fourier_filter_top ψ).toLp (𝓕 (⇑ψ.1))) (𝓕 f),
    (memLp_fourier_filter_top ψ).coeFn_toLp] with ξ h1 h2
  rw [h1, Pi.smul_apply', h2, smul_eq_mul, mul_comm]

private lemma re_inner_self_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : E) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  change RCLike.re ⟪v, v⟫_ℂ = ‖v‖ ^ 2
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Square-integrability of $x \mapsto \|g(x)\|^2$ for any $g \in L^2(\mathbb{R}^d)$. -/
theorem integrable_norm_sq_l2Signal {d : ℕ} (g : L2Signal d) :
    Integrable (fun x : Eucl d ↦ ‖g x‖ ^ 2) volume :=
  (Complex.reCLM.integrable_comp (L2.integrable_inner g g)).congr
    (Eventually.of_forall fun x ↦ re_inner_self_eq (g x))

/-- Explicit $L^2(\mathbb{R}^d)$ norm-squared integral identity
$\|g\|_2^2 = \int_{\mathbb{R}^d} \|g(\xi)\|^2\,\mathrm{d}\xi$. -/
theorem norm_sq_l2Signal {d : ℕ} (g : L2Signal d) :
    ‖g‖ ^ 2 = ∫ ξ : Eucl d, ‖g ξ‖ ^ 2 := by
  rw [← re_inner_self_eq g, L2.inner_def]
  change Complex.reCLM (∫ a : Eucl d, ⟪g a, g a⟫_ℂ) = ∫ x : Eucl d, ‖g x‖ ^ 2
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ re_inner_self_eq (g x))

/-- Integrability of $\xi \mapsto |\widehat{f}(\xi)|^2 |\widehat{\psi}(\xi)|^2$ for
$f \in L^2(\mathbb{R}^d)$ and $\psi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
theorem integrable_fourier_sq_mul_filter_sq {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) :
    Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1) ξ‖ ^ 2) volume := by
  have hf_int : Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) volume :=
    integrable_norm_sq_l2Signal (𝓕 f)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ ξ : Eucl d, ‖𝓕 (⇑ψ.1) ξ‖ ^ 2 ≤ M :=
    ⟨(∫ x : Eucl d, ‖ψ.1 x‖) ^ 2, fun ξ ↦
      pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm _ ξ) 2⟩
  refine Integrable.mono' (hf_int.mul_const M)
    (hf_int.aestronglyMeasurable.mul
      ((continuous_fourier_filter ψ).norm.pow 2).aestronglyMeasurable)
    (Eventually.of_forall fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hM ξ) (by positivity)

/-- Plancherel-convolution norm identity
$\|f * \psi\|_2^2 =
\int_{\mathbb{R}^d} |\widehat{f}(\xi)|^2 |\widehat{\psi}(\xi)|^2\,\mathrm{d}\xi$. -/
theorem norm_convL2_sq {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) :
    ‖convL2 f ψ‖ ^ 2 = ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1) ξ‖ ^ 2 := by
  rw [← Lp.norm_fourier_eq (convL2 f ψ), norm_sq_l2Signal]
  refine integral_congr_ae ?_
  filter_upwards [fourier_convL2 f ψ] with ξ hξ
  rw [hξ, norm_mul, mul_pow]

/-- Frequency-domain multiplier bound: if $\|\widehat{\psi}(\xi)\| \le M$ for all $\xi$, then
$\|f * \psi\|_2 \le M \|f\|_2$. -/
theorem norm_convL2_le_sup {d : ℕ} {M : ℝ} (f : L2Signal d) (ψ : FilterFun d)
    (hM : ∀ ξ : Eucl d, ‖𝓕 (⇑ψ.1) ξ‖ ≤ M) (hM0 : 0 ≤ M) :
    ‖convL2 f ψ‖ ≤ M * ‖f‖ := by
  have hsq : ‖convL2 f ψ‖ ^ 2 ≤ (M * ‖f‖) ^ 2 := by
    rw [norm_convL2_sq, mul_pow, ← Lp.norm_fourier_eq f, norm_sq_l2Signal, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      ((integrable_norm_sq_l2Signal (𝓕 f)).const_mul (M ^ 2))
      (Eventually.of_forall fun ξ ↦ ?_)
    have hξ : ‖𝓕 (⇑ψ.1) ξ‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hM ξ) 2
    nlinarith [sq_nonneg ‖(𝓕 f : L2Signal d) ξ‖]
  exact le_of_sq_le_sq hsq (mul_nonneg hM0 (norm_nonneg f))

/-- Fourier transform of the filter involution $\psi^*(x) = \overline{\psi(-x)}$:
$\widehat{\psi^*}(\xi) = \overline{\widehat{\psi}(\xi)}$ for all $\xi \in \mathbb{R}^d$. -/
theorem fourier_involutionFilter {d : ℕ} (ψ : FilterFun d) (ξ : Eucl d) :
    𝓕 (⇑(involutionFilter ψ).1) ξ = starRingEnd ℂ (𝓕 (⇑ψ.1) ξ) := by
  rw [Real.fourier_eq, Real.fourier_eq]
  have hcongr : (∫ x : Eucl d, 𝐞 (-⟪x, ξ⟫_ℝ) • (involutionFilter ψ).1 x) =
      ∫ x : Eucl d, 𝐞 (-⟪x, ξ⟫_ℝ) • starRingEnd ℂ (ψ.1 (-x)) :=
    integral_congr_ae ((coeFn_involutionFilter ψ).mono fun _ hx ↦ by dsimp only; rw [hx])
  rw [hcongr,
    ← integral_neg_eq_self (fun x : Eucl d ↦ 𝐞 (-⟪x, ξ⟫_ℝ) • starRingEnd ℂ (ψ.1 (-x))),
    ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp only [neg_neg, inner_neg_left, Circle.smul_def, smul_eq_mul, map_mul]
  congr 1
  simp [Real.fourierChar_apply, ← Complex.exp_conj, map_ofNat]

/-- Almost-everywhere congruence of the pointwise $L^1(\mathbb{R}^d)$ Fourier integral
$\widehat{f}(\xi)$. -/
theorem fourier_congr_ae {d : ℕ} {f g : Eucl d → ℂ} (h : f =ᵐ[volume] g) (ξ : Eucl d) :
    𝓕 f ξ = 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq]
  exact integral_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Almost-everywhere precomposition invariance under the invertible matrix action
$x \mapsto B x$ for $B \in \mathrm{GL}_d(\mathbb{R})$. -/
theorem ae_comp_glEquiv {d : ℕ} (B : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {p : Eucl d → Prop} (hp : ∀ᵐ y : Eucl d ∂volume, p y) :
    ∀ᵐ x : Eucl d ∂volume, p ((B : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x) := by
  obtain ⟨t, hsub, ht_meas, ht_zero⟩ := exists_measurable_superset_of_null (mem_ae_iff.mp hp)
  have hdet : LinearMap.det (glEquiv B : Eucl d →ₗ[ℝ] Eucl d) ≠ 0 := by
    rw [det_glEquiv]; exact Matrix.GeneralLinearGroup.det_ne_zero B
  have hmap : Measure.map (glEquiv B) (volume : Measure (Eucl d)) =
      ENNReal.ofReal |((B : Matrix (Fin d) (Fin d) ℝ).det)⁻¹| • volume := by
    simpa [det_glEquiv] using Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hpre_zero : (volume : Measure (Eucl d)) (glEquiv B ⁻¹' t) = 0 := by
    rw [← Measure.map_apply (glEquiv B).continuous.measurable ht_meas, hmap,
      smul_apply, ht_zero, smul_zero]
  refine mem_ae_iff.mpr (measure_mono_null (fun x hx ↦ ?_) hpre_zero)
  change glEquiv B x ∈ t; rw [glEquiv_apply]; exact hsub hx

/-- Multiplicativity of `Matrix.toEuclideanLin` on $d \times d$ real matrices. -/
theorem toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (x : Eucl d) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply, map_mul]
  rfl

/-- Almost-everywhere pointwise evaluation of a finite sum in $L^2(\mathbb{R}^d)$. -/
theorem coeFn_finset_sum_l2 {d : ℕ} {ι : Type*} (s : Finset ι) (h : ι → L2Signal d) :
    (∑ i ∈ s, h i : L2Signal d) =ᵐ[volume] fun ξ : Eucl d ↦ ∑ i ∈ s, (h i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Lp.coeFn_zero ℂ 2 (volume : Measure (Eucl d))).mono fun _ hξ ↦ by
      simp only [Finset.sum_empty]
      rw [hξ]
      simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (h a) (∑ i ∈ s, h i), ih] with ξ hadd hs
    rw [hadd, Pi.add_apply, hs, Finset.sum_insert ha]

/-- Action of $L^2$-normalized dilation by the identity $1 \in \mathrm{GL}_d(\mathbb{R})$. -/
@[simp]
theorem dilateL2_one {d : ℕ} (f : L2Signal d) :
    dilateL2 (1 : Matrix.GeneralLinearGroup (Fin d) ℝ) f = f := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_dilateL2 1 f] with x hx
  rw [hx]; simp

/-- Contravariant group action of $L^2$-normalized matrix dilation:
$D_{A B}^2 f = D_B^2 (D_A^2 f)$. -/
theorem dilateL2_mul {d : ℕ} (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    dilateL2 (A * B) f = dilateL2 B (dilateL2 A f) := by
  have hApos : 0 ≤ |(A : Matrix (Fin d) (Fin d) ℝ).det| := abs_nonneg _
  have hBpos : 0 ≤ |(B : Matrix (Fin d) (Fin d) ℝ).det| := abs_nonneg _
  rw [Lp.ext_iff]
  filter_upwards [coeFn_dilateL2 (A * B) f, coeFn_dilateL2 B (dilateL2 A f),
    ae_comp_glEquiv B (coeFn_dilateL2 A f)] with x hAB hB hA
  rw [hAB, hB, hA]
  simp only [Units.val_mul, Matrix.det_mul, abs_mul, Real.mul_rpow hApos hBpos,
    Complex.ofReal_mul, toEuclideanLin_mul_apply]
  ring

/-- Inverse of the unitary $L^2$-dilation `dilateL2 A` is `dilateL2 A⁻¹`. -/
@[simp]
theorem dilateL2_symm {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    (dilateL2 A).symm = dilateL2 A⁻¹ := by
  ext f : 1
  apply (dilateL2 A).injective
  rw [LinearIsometryEquiv.apply_symm_apply, ← dilateL2_mul, inv_mul_cancel, dilateL2_one]

/-- Action of $L^1$-normalized signal dilation by the identity matrix. -/
@[simp]
theorem dilateSignal1_one {d : ℕ} (f : L2Signal d) :
    dilateSignal1 (1 : Matrix.GeneralLinearGroup (Fin d) ℝ) f = f := by
  rw [dilateSignal1_def, dilateL2_one]; simp

/-- Contravariant group action of $L^1$-normalized signal dilation:
$D_{A B}^1 f = D_B^1 (D_A^1 f)$. -/
theorem dilateSignal1_mul {d : ℕ} (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    dilateSignal1 (A * B) f = dilateSignal1 B (dilateSignal1 A f) := by
  have hApos : 0 ≤ |(A : Matrix (Fin d) (Fin d) ℝ).det| := abs_nonneg _
  have hBpos : 0 ≤ |(B : Matrix (Fin d) (Fin d) ℝ).det| := abs_nonneg _
  rw [dilateSignal1_def, dilateSignal1_def, dilateSignal1_def, map_smul, dilateL2_mul, smul_smul]
  congr 1
  simp only [Units.val_mul, Matrix.det_mul, abs_mul, Real.mul_rpow hApos hBpos,
    Complex.ofReal_mul]
  ring

/-- Action of $L^1$-normalized filter dilation by the identity matrix. -/
@[simp]
theorem dilateFilter1_one {d : ℕ} (ψ : FilterFun d) :
    dilateFilter1 (1 : Matrix.GeneralLinearGroup (Fin d) ℝ) ψ = ψ := by
  ext1; simp

/-- Contravariant group action of $L^1$-normalized filter dilation:
$D_{A B}^1 \psi = D_B^1 (D_A^1 \psi)$. -/
theorem dilateFilter1_mul {d : ℕ} (A B : Matrix.GeneralLinearGroup (Fin d) ℝ) (ψ : FilterFun d) :
    dilateFilter1 (A * B) ψ = dilateFilter1 B (dilateFilter1 A ψ) := by
  ext1; simp [dilateSignal1_mul]

/-- Injectivity of $L^1$-normalized filter dilation `dilateFilter1 A` for
$A \in \mathrm{GL}_d(\mathbb{R})$. -/
theorem dilateFilter1_injective {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    Function.Injective (dilateFilter1 A : FilterFun d → FilterFun d) := by
  intro ψ₁ ψ₂ h
  have h' := congrArg (dilateFilter1 A⁻¹) h
  simpa only [← dilateFilter1_mul, mul_inv_cancel, dilateFilter1_one] using h'

private lemma coe_glEquiv_eq_toEuclideanCLM {d : ℕ} (B : Matrix.GeneralLinearGroup (Fin d) ℝ) :
    ((glEquiv B : Eucl d ≃L[ℝ] Eucl d) : Eucl d →L[ℝ] Eucl d) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (B : Matrix (Fin d) (Fin d) ℝ) := by
  ext x : 1
  simp [Matrix.toEuclideanCLM_apply]

/-- Fourier transform of an $L^1$-normalized dilated filter:
$\widehat{D_A^1 \psi}(\xi) = \widehat{\psi}(A^{-T} \xi)$. -/
theorem fourier_dilateFilter1 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (ψ : FilterFun d)
    (ξ : Eucl d) :
    𝓕 (⇑(dilateFilter1 A ψ).1) ξ =
      𝓕 (⇑ψ.1) ((transposeGL A⁻¹ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ) := by
  rw [val_dilateFilter1, fourier_congr_ae (coeFn_dilateSignal1 A ψ.1) ξ]
  have hsmul : (fun x : Eucl d ↦ ((|(A : Matrix (Fin d) (Fin d) ℝ).det| : ℝ) : ℂ) *
      ψ.1 ((A : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x)) =
      ((|(A : Matrix (Fin d) (Fin d) ℝ).det| : ℝ) : ℂ) • ((⇑ψ.1) ∘ ⇑(glEquiv A)) := by
    ext x
    simp [Function.comp_def]
  rw [hsmul, Real.fourier_const_smul, Pi.smul_apply, ContinuousLinearEquiv.fourier_comp]
  have hdet : (glEquiv A).toLinearEquiv.toLinearMap.det = (A : Matrix (Fin d) (Fin d) ℝ).det :=
    det_glEquiv A
  have hdet_ne : |(A : Matrix (Fin d) (Fin d) ℝ).det| ≠ 0 :=
    abs_ne_zero.mpr (Matrix.GeneralLinearGroup.det_ne_zero A)
  have hadj : ContinuousLinearMap.adjoint ((glEquiv A).symm : Eucl d →L[ℝ] Eucl d) ξ =
      (transposeGL A⁻¹ : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ξ := by
    rw [glEquiv_symm, coe_glEquiv_eq_toEuclideanCLM, Matrix.adjoint_toEuclideanCLM,
      Matrix.toEuclideanCLM_apply, coe_transposeGL, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hdet, hadj, Complex.real_smul, smul_eq_mul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hdet_ne, Complex.ofReal_one, one_mul]

/-- Fourier transform intertwining for unitary $L^2$-normalized matrix dilation:
$\mathcal{F}(D_A^2 f) = D_{A^{-T}}^2 (\mathcal{F} f)$. -/
theorem fourier_dilateL2 {d : ℕ} (A : Matrix.GeneralLinearGroup (Fin d) ℝ) (f : L2Signal d) :
    𝓕 (dilateL2 A f) = dilateL2 (transposeGL A⁻¹) (𝓕 f) := by
  let T₁ : L2Signal d →L[ℂ] L2Signal d :=
    (Lp.fourierTransformₗᵢ (Eucl d) ℂ).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (dilateL2 A).toContinuousLinearEquiv.toContinuousLinearMap
  let T₂ : L2Signal d →L[ℂ] L2Signal d :=
    (dilateL2 (transposeGL A⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap ∘L
      (Lp.fourierTransformₗᵢ (Eucl d) ℂ).toContinuousLinearEquiv.toContinuousLinearMap
  change T₁ f = T₂ f
  refine DenseRange.induction_on
    (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top) f
    (isClosed_eq T₁.continuous T₂.continuous) fun φ ↦ ?_
  change 𝓕 (dilateL2 A (φ.toLp 2 volume)) =
    dilateL2 (transposeGL A⁻¹) (𝓕 (φ.toLp 2 volume))
  let ψφ : FilterFun d := ⟨φ.toLp 2 volume, φ.integrable.congr (φ.coeFn_toLp 2 volume).symm⟩
  let c : ℝ := |(A : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2)
  have hpos : 0 < |(A : Matrix (Fin d) (Fin d) ℝ).det| :=
    abs_pos.mpr (Matrix.GeneralLinearGroup.det_ne_zero A)
  have hc_ne : ((c : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hpos _).ne'
  let g : Eucl d → ℂ := fun x ↦ ((c : ℝ) : ℂ)⁻¹ * (dilateFilter1 A ψφ).1 x
  have hdil_ae : (dilateL2 A (φ.toLp 2 volume) : L2Signal d) =ᵐ[volume] g := by
    have hdil_eq : dilateL2 A (φ.toLp 2 volume) =
        ((c : ℝ) : ℂ)⁻¹ • (dilateFilter1 A ψφ).1 := by
      rw [val_dilateFilter1, dilateSignal1_def, inv_smul_smul₀ hc_ne]
    rw [hdil_eq]
    filter_upwards [Lp.coeFn_smul ((c : ℝ) : ℂ)⁻¹ (dilateFilter1 A ψφ).1] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
  have hg_int : Integrable g volume := (dilateFilter1 A ψφ).2.const_mul _
  have hg_mem : MemLp g 2 volume := (Lp.memLp (dilateL2 A (φ.toLp 2 volume))).ae_eq hdil_ae
  have htoLp : dilateL2 A (φ.toLp 2 volume) = hg_mem.toLp g := by
    rw [Lp.ext_iff]
    exact hdil_ae.trans hg_mem.coeFn_toLp.symm
  have hdet_inv : |(transposeGL A⁻¹ : Matrix (Fin d) (Fin d) ℝ).det| ^ ((1 : ℝ) / 2) = c⁻¹ := by
    have hmul : (A : Matrix (Fin d) (Fin d) ℝ).det *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ).det = 1 := by
      rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [coe_transposeGL, Matrix.det_transpose, eq_inv_of_mul_eq_one_right hmul, abs_inv,
      Real.inv_rpow hpos.le]
  rw [htoLp, SchwartzMap.toLp_fourier_eq, Lp.ext_iff]
  filter_upwards [hg_int.coeFn_fourier_toLp hg_mem,
    coeFn_dilateL2 (transposeGL A⁻¹) ((𝓕 φ).toLp 2 volume),
    ae_comp_glEquiv (transposeGL A⁻¹) ((𝓕 φ).coeFn_toLp 2 volume)] with ξ h1 h2 h3
  have hg_smul : g = ((c : ℝ) : ℂ)⁻¹ • ⇑(dilateFilter1 A ψφ).1 := by
    ext x
    simp [g]
  rw [h1, hg_smul, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul, fourier_dilateFilter1,
    fourier_congr_ae (φ.coeFn_toLp 2 volume) _, h2, h3, hdet_inv, Complex.ofReal_inv]
  rfl

/-- Pointwise modulus preserves the $L^2(\mathbb{R}^d)$ norm: $\||f|\|_2 = \|f\|_2$. -/
@[simp]
theorem norm_modulusL2 {d : ℕ} (f : L2Signal d) : ‖modulusL2 f‖ = ‖f‖ := by
  have hsq : ‖modulusL2 f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [norm_sq_l2Signal, norm_sq_l2Signal]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_modulusL2 f] with x hx
    rw [hx, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Pointwise modulus is non-expansive on $L^2(\mathbb{R}^d)$:
$\||f| - |g|\|_2 \le \|f - g\|_2$. -/
theorem norm_modulusL2_sub_le {d : ℕ} (f g : L2Signal d) :
    ‖modulusL2 f - modulusL2 g‖ ≤ ‖f - g‖ := by
  have hsq : ‖modulusL2 f - modulusL2 g‖ ^ 2 ≤ ‖f - g‖ ^ 2 := by
    rw [norm_sq_l2Signal, norm_sq_l2Signal]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ by positivity)
      (integrable_norm_sq_l2Signal (f - g)) ?_
    filter_upwards [Lp.coeFn_sub (modulusL2 f) (modulusL2 g), coeFn_modulusL2 f,
      coeFn_modulusL2 g, Lp.coeFn_sub f g] with x hsub_m hmf hmg hsub
    rw [hsub_m, Pi.sub_apply, hmf, hmg, hsub, Pi.sub_apply, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le (f x) (g x)) 2
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Riemann–Lebesgue lemma for filters $\psi \in L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$:
$\widehat{\psi}(\xi) \to 0$ along the cocompact filter on $\mathbb{R}^d$. -/
theorem tendsto_fourier_filter_cocompact {d : ℕ} (ψ : FilterFun d) :
    Tendsto (𝓕 (⇑ψ.1)) (cocompact (Eucl d)) (𝓝 0) := by
  have hfun : 𝓕 (⇑ψ.1) = fun w : Eucl d ↦ ∫ v : Eucl d, 𝐞 (-⟪v, w⟫_ℝ) • ψ.1 v :=
    funext (Real.fourier_eq (⇑ψ.1))
  rw [hfun]
  exact tendsto_integral_exp_inner_smul_cocompact (⇑ψ.1)

end Papers.arxiv_2406_05121
