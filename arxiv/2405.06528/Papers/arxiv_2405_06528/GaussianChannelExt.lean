module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikrant Malik, Taylan Kargin, Victoria
   Kostina, Babak Hassibi, "A Distributionally Robust Approach to Shannon Limits using the
   Wasserstein Distance", arXiv:2405.06528 (v1), https://arxiv.org/abs/2405.06528. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06528.GaussianChannel
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Moments.Covariance
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Compactness
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous

/-!
# Extended Bures–Wasserstein, Compactness, Loewner, and LMMSE Channel Lemmas

Gaussian $L^{2+\varepsilon}$ moments (`memLp_two_add_of_isGaussian`), Gelbrich equality,
convexity and weak compactness of Bures–Wasserstein and 2-Wasserstein balls, Loewner
determinant-ratio antitonicity, DPI, regularized Diggavi–Cover, and LMMSE Schur bounds.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter InformationTheory TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2405_06528

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev V (ι : Type*) := EuclideanSpace ℝ ι

/-! ### 1. Gaussian `L^(2+ε)` moments and exponent monotonicity -/

omit [DecidableEq ι] in
/-- Every multivariate Gaussian measure on $\mathbb{R}^d$ lies in $L^{2 + \varepsilon}$. -/
theorem memLp_two_add_of_isGaussian {μ : Measure (EuclideanSpace ℝ ι)} [IsGaussian μ]
    (ε : ℝ) : MemLp id (ENNReal.ofReal (2 + ε)) μ :=
  IsGaussian.memLp_id μ _ ENNReal.ofReal_ne_top

omit [DecidableEq ι] in
/-- Every finite measure in $L^{2 + \varepsilon}$ ($\varepsilon \ge 0$) lies in $L^2$. -/
theorem memLp_two_of_memLp_two_add {P : Measure (EuclideanSpace ℝ ι)} [IsFiniteMeasure P]
    {ε : ℝ} (hε : 0 ≤ ε) (hP : MemLp id (ENNReal.ofReal (2 + ε)) P) : MemLp id 2 P :=
  hP.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal (by linarith : (2 : ℝ) ≤ 2 + ε))

/-! ### 2. Gelbrich equality for arbitrary Gaussian means -/

/-- **Gelbrich equality**: $\mathrm{BW}(S_1, S_2)^2 + \|m_2 - m_1\|^2 =
\mathrm{W}_2(\mathcal{N}(m_1, S_1), \mathcal{N}(m_2, S_2))^2$. -/
theorem buresWasserstein_sq_add_norm_sub_sq_eq_wassersteinEDist_sq_multivariateGaussian
    (m₁ m₂ : EuclideanSpace ℝ ι) {S₁ S₂ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef) :
    buresWasserstein S₁ S₂ ^ 2 + ‖m₂ - m₁‖ ^ 2 = (TauCeti.wassersteinEDist 2
      (multivariateGaussian m₁ S₁) (multivariateGaussian m₂ S₂)).toReal ^ 2 := by
  rw [wassersteinEDist_two_multivariateGaussian_toReal_sq_of_posSemidef hS₁ hS₂ m₁ m₂,
    gaussianWassersteinSq_eq_norm_sub_sq_add_zero, ← buresWasserstein_sq hS₁ hS₂,
    norm_sub_rev, add_comm]

/-! ### 3. Convexity and compactness of Bures–Wasserstein and Wasserstein balls -/

omit [DecidableEq ι] in
private lemma memLp_proj {μ : Measure (V ι)} (hμ : MemLp id 2 μ) (k : ι) :
    MemLp (fun x : V ι ↦ x k) 2 μ := (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hμ

omit [Fintype ι] [DecidableEq ι] in
private lemma cov_map_proj {E : Type*} [MeasurableSpace E] [Finite ι] (ν : Measure E)
    {f : E → V ι} (hf : Measurable f) (i j : ι) :
    cov[fun z ↦ f z i, fun z ↦ f z j; ν] = TauCeti.covMatrix (ν.map f) i j := by
  have := Fintype.ofFinite ι
  exact (covariance_map (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.aestronglyMeasurable
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable
    hf.aemeasurable).symm.trans (TauCeti.covMatrix_apply _ i j).symm

private lemma optimal_gaussian_coupling {S₁ S₀ : Matrix ι ι ℝ}
    (hS₁ : S₁.PosSemidef) (hS₀ : S₀.PosSemidef) :
    ∃ γ : Measure (V ι × V ι), TauCeti.IsCoupling γ (multivariateGaussian 0 S₁)
      (multivariateGaussian 0 S₀) ∧ Integrable (fun z : V ι × V ι ↦ ‖z.1 - z.2‖ ^ 2) γ ∧
      ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ = buresWasserstein S₁ S₀ ^ 2 := by
  set μ₁ := multivariateGaussian (0 : V ι) S₁; set μ₀ := multivariateGaussian (0 : V ι) S₀
  obtain ⟨γ, hγ, hval⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist (p := 2)
    two_ne_zero ENNReal.ofNat_ne_top μ₁ μ₀ ⟨μ₁.prod μ₀, TauCeti.isCoupling_prod μ₁ μ₀⟩
  let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hint := ((IsGaussian.memLp_two_id (μ := μ₁)).comp_measurePreserving
    hγ.measurePreserving_fst |>.sub ((IsGaussian.memLp_two_id (μ := μ₀)).comp_measurePreserving
      hγ.measurePreserving_snd)).norm.integrable_sq
  refine ⟨γ, hγ, hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (sq_nonneg _)).mp ?_⟩
  rw [← TauCeti.lintegral_edist_sq_eq_ofReal_integral hint, ← show
      eLpNorm (fun z : V ι × V ι ↦ edist z.1 z.2) 2 γ ^ (2 : ℝ) = ∫⁻ z, edist z.1 z.2 ^ 2 ∂γ by
      rw [← ENNReal.toReal_ofNat 2, TauCeti.eLpNorm_rpow_eq_lintegral two_ne_zero
        ENNReal.ofNat_ne_top measurable_edist.aemeasurable, ENNReal.toReal_ofNat]
      exact lintegral_congr fun z ↦ ENNReal.rpow_two _,
    hval, wassersteinEDist_multivariateGaussian_zero_eq_buresWasserstein hS₁ hS₀,
    ENNReal.rpow_two, ENNReal.ofReal_pow (buresWasserstein_nonneg S₁ S₀)]

/-- **Convexity of squared Bures–Wasserstein distance**: for $S_0, S_1, S_2 \succeq 0$ and
$t \in [0, 1]$, $\mathrm{BW}((1 - t) S_1 + t S_2, S_0)^2 \le (1 - t)\,\mathrm{BW}(S_1, S_0)^2 +
t\,\mathrm{BW}(S_2, S_0)^2$. -/
theorem buresWasserstein_sq_convex_comb {S₀ S₁ S₂ : Matrix ι ι ℝ}
    (hS₀ : S₀.PosSemidef) (hS₁ : S₁.PosSemidef) (hS₂ : S₂.PosSemidef)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    buresWasserstein ((1 - t) • S₁ + t • S₂) S₀ ^ 2 ≤
      (1 - t) * buresWasserstein S₁ S₀ ^ 2 + t * buresWasserstein S₂ S₀ ^ 2 := by
  set μ₁ := multivariateGaussian (0 : V ι) S₁; set μ₂ := multivariateGaussian (0 : V ι) S₂
  obtain ⟨γ₁, hγ₁, hint₁, hval₁⟩ := optimal_gaussian_coupling hS₁ hS₀
  obtain ⟨γ₂, hγ₂, hint₂, hval₂⟩ := optimal_gaussian_coupling hS₂ hS₀
  set a := ENNReal.ofReal (1 - t); set b := ENNReal.ofReal t
  set γ := a • γ₁ + b • γ₂; set μ := a • μ₁ + b • μ₂; have ha1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hab : a + b = 1 := by
    dsimp only [a, b]; rw [← ENNReal.ofReal_add ha1 ht0, sub_add_cancel, ENNReal.ofReal_one]
  have hprob : IsProbabilityMeasure μ := ⟨by dsimp [μ]; rw [add_apply, smul_apply, smul_apply,
    measure_univ, measure_univ, smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]⟩
  have hmem : MemLp id 2 μ := (IsGaussian.memLp_two_id.smul_measure ENNReal.ofReal_ne_top)
    |>.add_measure (IsGaussian.memLp_two_id.smul_measure ENNReal.ofReal_ne_top)
  have hmean : ∫ x, x ∂μ = 0 := by
    have hi {S : Matrix ι ι ℝ} : Integrable (fun x : V ι ↦ x) (multivariateGaussian 0 S) :=
      IsGaussian.memLp_two_id.integrable one_le_two
    rw [show μ = a • μ₁ + b • μ₂ from rfl, integral_add_measure (hi.smul_measure
      ENNReal.ofReal_ne_top) (hi.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, integral_id_multivariateGaussian, integral_id_multivariateGaussian,
      smul_zero, smul_zero, add_zero]
  have hcov : TauCeti.covMatrix μ = (1 - t) • S₁ + t • S₂ := by
    have hg {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
        ∫ x : V ι, x i * x j ∂(multivariateGaussian 0 S) = S i j := by
      have hmS := IsGaussian.memLp_two_id (μ := multivariateGaussian (0 : V ι) S)
      simpa only [Pi.mul_apply, integral_eval_multivariateGaussian, PiLp.zero_apply, mul_zero,
        sub_zero, ← TauCeti.covMatrix_apply, covMatrix_multivariateGaussian 0 hS] using
        (covariance_eq_sub (memLp_proj hmS i) (memLp_proj hmS j)).symm
    have hcm (k : ι) : ∫ x : V ι, x k ∂μ = 0 := by
      have hc := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hmem.integrable one_le_two)
      change (∫ x, x k ∂μ) = (∫ x, x ∂μ) k at hc; rw [hc, hmean, PiLp.zero_apply]
    ext i j; rw [TauCeti.covMatrix_apply, covariance_eq_sub (memLp_proj hmem i)
      (memLp_proj hmem j), hcm i, hcm j, mul_zero, sub_zero]
    have hm {S : Matrix ι ι ℝ} :
        Integrable (fun x : V ι ↦ x i * x j) (multivariateGaussian 0 S) := by
      simpa only [Pi.mul_def] using (memLp_proj IsGaussian.memLp_two_id i).integrable_mul
        (memLp_proj IsGaussian.memLp_two_id j)
    change ∫ x : V ι, x i * x j ∂(a • μ₁ + b • μ₂) = ((1 - t) • S₁ + t • S₂) i j
    rw [integral_add_measure (hm.smul_measure ENNReal.ofReal_ne_top)
      (hm.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha1, ENNReal.toReal_ofReal ht0,
      hg hS₁ i j, hg hS₂ i j]; rfl
  have hfst : γ.fst = μ := by
    ext s hs; rw [Measure.fst_apply hs, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, ← Measure.fst_apply hs, ← Measure.fst_apply hs, hγ₁.fst_eq, hγ₂.fst_eq]; rfl
  have hsnd : γ.snd = multivariateGaussian 0 S₀ := by
    ext s hs; rw [Measure.snd_apply hs, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, ← Measure.snd_apply hs, ← Measure.snd_apply hs, hγ₁.snd_eq, hγ₂.snd_eq,
      ← add_mul, hab, one_mul]
  have hgel := gelbrich_le_integral_norm_sub_sq ⟨hfst, hsnd⟩ hmem IsGaussian.memLp_two_id
  rw [hcov, hmean, integral_id_multivariateGaussian, covMatrix_multivariateGaussian 0 hS₀,
    ← buresWasserstein_sq ((hS₁.smul ha1).add (hS₂.smul ht0)) hS₀] at hgel
  have hint_eq : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ =
      (1 - t) * buresWasserstein S₁ S₀ ^ 2 + t * buresWasserstein S₂ S₀ ^ 2 := by
    rw [integral_add_measure (hint₁.smul_measure ENNReal.ofReal_ne_top)
        (hint₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
      integral_smul_measure, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha1,
      ENNReal.toReal_ofReal ht0, hval₁, hval₂]
  linarith

/-- Any Bures–Wasserstein ball $\{S \succeq 0 \mid \mathrm{BW}(S, S_0) \le r\}$ is convex. -/
theorem convex_buresWasserstein_ball {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (r : ℝ) :
    Convex ℝ {S : Matrix ι ι ℝ | S.PosSemidef ∧ buresWasserstein S S₀ ≤ r} := by
  intro S₁ h₁ S₂ h₂ a b ha hb hab; have ha_eq : a = 1 - b := eq_sub_of_add_eq hab; subst ha_eq
  refine ⟨(h₁.1.smul ha).add (h₂.1.smul hb), ?_⟩
  have hr : 0 ≤ r := (buresWasserstein_nonneg S₁ S₀).trans h₁.2
  have hsq₁ := pow_le_pow_left₀ (buresWasserstein_nonneg S₁ S₀) h₁.2 2
  have hsq₂ := pow_le_pow_left₀ (buresWasserstein_nonneg S₂ S₀) h₂.2 2
  have hconv := buresWasserstein_sq_convex_comb hS₀ h₁.1 h₂.1 hb (by linarith)
  nlinarith [buresWasserstein_nonneg ((1 - b) • S₁ + b • S₂) S₀]

private lemma continuousOn_buresWasserstein (S₀ : Matrix ι ι ℝ) (hS₀ : S₀.PosSemidef) :
    ContinuousOn (fun S : Matrix ι ι ℝ ↦ buresWasserstein S S₀) {S | S.PosSemidef} := by
  have hcfc : ContinuousOn (cfc Real.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosSemidef} :=
    (TauCeti.continuousOn_matrix_cfc Real.continuous_sqrt).mono fun _ hA ↦ hA.isHermitian
  have hcont_sqrt : ContinuousOn (CFC.sqrt : Matrix ι ι ℝ → Matrix ι ι ℝ) {A | A.PosSemidef} :=
    hcfc.congr fun A hA ↦ (CFC.sqrt_eq_real_sqrt A (Matrix.nonneg_iff_posSemidef.mpr hA)).trans
      (cfcₙ_eq_cfc (a := A) (f := Real.sqrt))
  have hcont_tr : Continuous (Matrix.trace : Matrix ι ι ℝ → ℝ) :=
    continuous_finsetSum _ fun i _ ↦ continuous_id.matrix_elem i i
  have hprod_psd {A : Matrix ι ι ℝ} : (CFC.sqrt A * S₀ * CFC.sqrt A).PosSemidef := by
    have hconj : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
    simpa only [Matrix.mul_assoc, hconj] using hS₀.mul_mul_conjTranspose_same (CFC.sqrt A)
  exact (Real.continuous_sqrt.comp_continuousOn
    ((hcont_tr.continuousOn.add continuousOn_const).sub
      (continuousOn_const.mul (hcont_tr.comp_continuousOn (hcont_sqrt.comp
        ((hcont_sqrt.mul continuousOn_const).mul hcont_sqrt) fun _ _ ↦ hprod_psd))))).congr
    fun S _ ↦ buresWasserstein_eq_sqrt_trace S S₀

/-- Every Bures–Wasserstein ball $\{S \succeq 0 \mid \mathrm{BW}(S, S_0) \le r\}$ is compact. -/
theorem isCompact_buresWasserstein_ball {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosSemidef) (r : ℝ) :
    IsCompact {S : Matrix ι ι ℝ | S.PosSemidef ∧ buresWasserstein S S₀ ≤ r} := by
  let K : Set (Matrix ι ι ℝ) := Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦
    Set.Icc (-(2 * r ^ 2 + 2 * S₀.trace)) (2 * r ^ 2 + 2 * S₀.trace)
  refine (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc : IsCompact K)
    |>.of_isClosed_subset ((continuousOn_buresWasserstein S₀ hS₀).preimage_isClosed_of_isClosed
      isClosed_setOfPred_posSemidef isClosed_Iic) fun (S : Matrix ι ι ℝ) ⟨hS, hBW⟩ ↦ ?_
  obtain ⟨γ, hγ, _, hval⟩ := optimal_gaussian_coupling hS hS₀
  let _ : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have h1 := (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S)).comp_measurePreserving
    hγ.measurePreserving_fst
  have h2 := (IsGaussian.memLp_two_id (μ := multivariateGaussian 0 S₀)).comp_measurePreserving
    hγ.measurePreserving_snd
  have hint_le : ∫ z, ‖z.1‖ ^ 2 ∂γ ≤ 2 * ∫ z, ‖z.1 - z.2‖ ^ 2 ∂γ + 2 * ∫ z, ‖z.2‖ ^ 2 ∂γ := by
    have hs : Integrable (fun z : V ι × V ι ↦ ‖z.1 - z.2‖ ^ 2) γ := (h1.sub h2).norm.integrable_sq
    have h2i : Integrable (fun z : V ι × V ι ↦ ‖z.2‖ ^ 2) γ := h2.norm.integrable_sq
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hs.const_mul 2) (h2i.const_mul 2)]
    refine integral_mono h1.norm.integrable_sq ((hs.const_mul 2).add (h2i.const_mul 2))
      fun z ↦ ?_
    have := pow_le_pow_left₀ (norm_nonneg z.1)
      (by simpa only [sub_add_cancel] using norm_add_le (z.1 - z.2) z.2) 2
    change ‖z.1‖ ^ 2 ≤ 2 * ‖z.1 - z.2‖ ^ 2 + 2 * ‖z.2‖ ^ 2
    nlinarith [sq_nonneg (‖z.1 - z.2‖ - ‖z.2‖)]
  have hmar {A : Matrix ι ι ℝ} {f : V ι × V ι → V ι} (hA : A.PosSemidef)
      (hf : γ.map f = multivariateGaussian 0 A) (hm : Measurable f) :
      ∫ z, ‖f z‖ ^ 2 ∂γ = A.trace := by
    have hsq : ∫ x : V ι, ‖x‖ ^ 2 ∂(multivariateGaussian 0 A) = A.trace := by
      rw [integral_norm_sq_eq_trace_covMatrix_add_norm_integral_sq IsGaussian.memLp_two_id,
        covMatrix_multivariateGaussian 0 hA, integral_id_multivariateGaussian, norm_zero, sq,
        mul_zero, add_zero]
    rw [← hsq, ← hf]; exact (integral_map hm.aemeasurable
      (continuous_norm.pow 2).aestronglyMeasurable).symm
  have htr_le : S.trace ≤ 2 * r ^ 2 + 2 * S₀.trace := by
    rw [hmar hS hγ.fst_eq measurable_fst, hmar hS₀ hγ.snd_eq measurable_snd, hval] at hint_le
    linarith [pow_le_pow_left₀ (buresWasserstein_nonneg S S₀) hBW 2]
  intro i _ j _
  have habs : |S i j| ≤ S.trace := by
    have hdiag (k : ι) : S k k ≤ S.trace :=
      Finset.single_le_sum (fun m _ ↦ hS.diag_nonneg (i := m)) (Finset.mem_univ k)
    have hsym : S j i = S i j := ((hS.isHermitian.apply i j).symm.trans (star_trivial _)).symm
    have hpos := hS.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) + Pi.single j 1)
    have hneg := hS.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ) - Pi.single j 1)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.single_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul, mul_add,
      mul_sub, mul_ite, ite_mul, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hsym] at hpos hneg
    rw [abs_le]; constructor <;> linarith [hdiag i, hdiag j]
  exact abs_le.mp (habs.trans htr_le)

omit [DecidableEq ι] in
/-- **Weak compactness of 2-Wasserstein balls (Yue–Kuhn–Wiesemann)**: for $P_\circ \in L^2$ and
$r \in \mathbb{R}$, $\{P \in \mathcal{P}(\mathbb{R}^d) \mid \mathrm{W}_2(P, P_\circ) \le r\}$ is
weakly compact. -/
theorem isCompact_wassersteinBall_prob {P₀ : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P₀] (hP₀ : MemLp id 2 P₀) (r : ℝ) :
    IsCompact {P : ProbabilityMeasure (EuclideanSpace ℝ ι) |
      TauCeti.wassersteinEDist 2 (P : Measure _) P₀ ≤ ENNReal.ofReal r} := by
  let S : Set (ProbabilityMeasure (V ι)) :=
    {P | TauCeti.wassersteinEDist 2 (P : Measure _) P₀ ≤ ENNReal.ofReal r}
  have hclosed : IsClosed S := (by
    simpa only [Function.comp_def, id_eq, Measure.coe_toProbabilityMeasure] using
      (TauCeti.lowerSemicontinuous_wassersteinEDist 2).comp
        (continuous_id.prodMk (continuous_const (y := P₀.toProbabilityMeasure))) :
      LowerSemicontinuous fun P : ProbabilityMeasure (V ι) ↦
        TauCeti.wassersteinEDist 2 (P : Measure _) P₀).isClosed_preimage (ENNReal.ofReal r)
  have hdirac_fin : TauCeti.wassersteinEDist 2 (Measure.dirac (0 : V ι)) P₀ ≠ ∞ := by
    rw [TauCeti.wassersteinEDist_dirac_left measurable_edist 2 0 P₀]
    exact ((memLp_congr_eNorm measurable_edist_right.aestronglyMeasurable aestronglyMeasurable_id
      (.of_forall fun y ↦ by rw [eNorm_eq_self, edist_zero_left]; rfl)).mpr hP₀).eLpNorm_lt_top.ne
  have htight : IsTightMeasureSet {((P : ProbabilityMeasure (V ι)) : Measure (V ι)) | P ∈ S} := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; intro ε hε
    rcases eq_or_ne ε ∞ with rfl | hε_top
    · exact ⟨Metric.closedBall 0 1, isCompact_closedBall 0 1, fun _ _ ↦ le_top⟩
    let M := TauCeti.wassersteinEDist 2 (Measure.dirac (0 : V ι)) P₀ + ENNReal.ofReal r
    have hM_top : M ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hdirac_fin, ENNReal.ofReal_ne_top⟩
    let R : ℝ := max 1 (M.toReal / ε.toReal)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have hM_le : M ≤ ENNReal.ofReal R * ε := by
      rw [← ENNReal.ofReal_toReal hM_top, ← ENNReal.ofReal_toReal hε_top,
        ← ENNReal.ofReal_mul hR_pos.le]
      exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hε_pos).mp (le_max_right _ _))
    refine ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, ?_⟩; rintro μ ⟨P, hP, rfl⟩
    have htri := TauCeti.wassersteinEDist_triangle (p := 2) measurable_edist one_le_two
      (Measure.dirac (0 : V ι)) P₀ (P : Measure (V ι))
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hR_pos).ne'
      ENNReal.ofReal_ne_top).mp ((TauCeti.ofReal_mul_measure_compl_closedBall_le_wassersteinEDist
        (p := 2) (0 : V ι) P R).trans (htri.trans ((add_le_add le_rfl
          ((TauCeti.wassersteinEDist_comm measurable_edist 2 P₀
            (P : Measure (V ι))).trans_le hP)).trans hM_le)))
  simpa only [hclosed.closure_eq] using isCompact_closure_of_isTightMeasureSet htight

/-! ### 4. PSD trace zero and Loewner / determinant antitone lemma -/

omit [DecidableEq ι] in
/-- A positive-semidefinite real matrix with nonpositive trace is zero. -/
theorem posSemidef_eq_zero_of_trace_le_zero {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    (htr : S.trace ≤ 0) : S = 0 :=
  hS.trace_eq_zero_iff.mp (le_antisymm htr (Finset.sum_nonneg fun _ _ ↦ hS.diag_nonneg))

private lemma det_add_div_eq_det_one_add_sqrt_mul_inv_mul_sqrt
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (A + B).det / A.det = (1 + CFC.sqrt B * A⁻¹ * CFC.sqrt B).det := by
  set L := CFC.sqrt A; set R := CFC.sqrt B
  have hLL : L * L = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hL_det_sq : L.det * L.det = A.det := by rw [← Matrix.det_mul, hLL]
  have hL_ne : L.det ≠ 0 := fun h0 ↦ hA.det_pos.ne' (by rw [← hL_det_sq, h0, mul_zero])
  have hL_mul : L * L⁻¹ = 1 := Matrix.mul_nonsing_inv L (isUnit_iff_ne_zero.mpr hL_ne)
  have hL_inv : L⁻¹ * L = 1 := Matrix.nonsing_inv_mul L (isUnit_iff_ne_zero.mpr hL_ne)
  have hA_inv : L⁻¹ * L⁻¹ = A⁻¹ := (Matrix.inv_eq_right_inv (by
    rw [← hLL, Matrix.mul_assoc L L (L⁻¹ * L⁻¹), ← Matrix.mul_assoc L L⁻¹, hL_mul,
      Matrix.one_mul, hL_mul])).symm
  have hprod : L * (1 + L⁻¹ * B * L⁻¹) * L = A + B := by
    calc L * (1 + L⁻¹ * B * L⁻¹) * L = L * L + (L * L⁻¹) * B * (L⁻¹ * L) := by noncomm_ring
      _ = A + B := by rw [hLL, hL_mul, hL_inv, Matrix.one_mul, Matrix.mul_one]
  have hdet : (A + B).det = (1 + L⁻¹ * B * L⁻¹).det * A.det := by
    rw [← hprod, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← hL_det_sq, mul_comm]
  rw [hdet, mul_div_cancel_right₀ _ hA.det_pos.ne', ← CFC.sqrt_mul_sqrt_self B hB.nonneg,
    show L⁻¹ * (R * R) * L⁻¹ = (L⁻¹ * R) * (R * L⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.det_one_add_mul_comm,
    show (R * L⁻¹) * (L⁻¹ * R) = R * (L⁻¹ * L⁻¹) * R by simp only [Matrix.mul_assoc], hA_inv]

/-- **Regularized determinant ratio antitonicity**: for $M \succ 0$, $B \succeq 0$, and
$0 \le \delta_1 \le \delta_2$,
$\det(M+\delta_2 I+B)/\det(M+\delta_2 I) \le \det(M+\delta_1 I+B)/\det(M+\delta_1 I)$. -/
theorem det_add_delta_div_anti {M B : Matrix ι ι ℝ} (hM : M.PosDef) (hB : B.PosSemidef)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) :
    (M + δ₂ • 1 + B).det / (M + δ₂ • 1).det ≤ (M + δ₁ • 1 + B).det / (M + δ₁ • 1).det := by
  have hM₁ : (M + δ₁ • 1).PosDef := hM.add_posSemidef (Matrix.PosSemidef.one.smul hδ₁)
  have hM₂ : (M + δ₂ • 1).PosDef := hM.add_posSemidef (Matrix.PosSemidef.one.smul (hδ₁.trans hδ))
  rw [det_add_div_eq_det_one_add_sqrt_mul_inv_mul_sqrt hM₁ hB,
    det_add_div_eq_det_one_add_sqrt_mul_inv_mul_sqrt hM₂ hB]
  set R := CFC.sqrt B
  have hR_conj : Rᴴ = R := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq
  have hinv_le : (M + δ₂ • 1)⁻¹ ≤ (M + δ₁ • 1)⁻¹ := hM₁.inv_le_inv (by
    rw [Matrix.le_iff,
      show (M + δ₂ • 1) - (M + δ₁ • 1) = (δ₂ - δ₁) • (1 : Matrix ι ι ℝ) by rw [sub_smul]; abel]
    exact Matrix.PosSemidef.one.smul (sub_nonneg.mpr hδ))
  refine (Matrix.PosSemidef.one.add (by
    simpa only [Matrix.mul_assoc, hR_conj] using
      hM₂.inv.posSemidef.mul_mul_conjTranspose_same R)).det_le_det ?_
  rw [Matrix.le_iff, show (1 + R * (M + δ₁ • 1)⁻¹ * R) - (1 + R * (M + δ₂ • 1)⁻¹ * R) =
    R * ((M + δ₁ • 1)⁻¹ - (M + δ₂ • 1)⁻¹) * R by noncomm_ring]
  simpa only [Matrix.mul_assoc, hR_conj] using
    (Matrix.le_iff.mp hinv_le).mul_mul_conjTranspose_same R

/-! ### 5. Data processing inequality and regularized Diggavi–Cover -/

omit [Fintype ι] [DecidableEq ι] in
private lemma map_add_snd_fst_snd {E : Type*} [MeasurableSpace E] [AddMonoid E]
    [MeasurableAdd₂ E] (ρ : Measure (E × E)) (η : Measure E) [IsProbabilityMeasure η] :
    ((ρ.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2))).fst = ρ.fst ∧
      ((ρ.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2))).snd = ρ.snd ∗ η := by
  have hm_pair : Measurable (fun p : (E × E) × E ↦ (p.1.1, p.1.2 + p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  refine ⟨?_, ?_⟩
  · rw [Measure.fst, Measure.fst, Measure.map_map measurable_fst hm_pair]
    change (ρ.prod η).map (Prod.fst ∘ Prod.fst) = ρ.map Prod.fst
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul]
  · rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd hm_pair, Measure.conv]
    rw [show (Prod.snd ∘ fun p : (E × E) × E ↦ (p.1.1, p.1.2 + p.2)) =
        (fun q : E × E ↦ q.1 + q.2) ∘ Prod.map Prod.snd id from rfl,
      ← Measure.map_map measurable_add (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map ρ η measurable_snd measurable_id, Measure.map_id]

omit [Fintype ι] [DecidableEq ι] in
private lemma mutualInfo_add_snd_noise_le {E : Type*} [MeasurableSpace E] [AddMonoid E]
    [MeasurableAdd₂ E] (ρ : Measure (E × E)) [IsProbabilityMeasure ρ]
    (η : Measure E) [IsProbabilityMeasure η] :
    mutualInfo ((ρ.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2))) ≤ mutualInfo ρ := by
  have hm_pair : Measurable (fun p : (E × E) × E ↦ (p.1.1, p.1.2 + p.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd)
  set ρ' := (ρ.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2))
  let K : Kernel (E × E) (E × E) :=
    (Kernel.id ×ₖ Kernel.const _ η).map (fun p ↦ (p.1.1, p.1.2 + p.2))
  have _ : IsMarkovKernel K := Kernel.IsMarkovKernel.map _ hm_pair
  have hK_bind : ∀ (ν : Measure (E × E)) [IsProbabilityMeasure ν],
      K ∘ₘ ν = (ν.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2)) := fun ν _ ↦ by
    ext s hs; rw [Measure.bind_apply hs K.aemeasurable, Measure.map_apply hm_pair hs,
      Measure.prod_apply (hs.preimage hm_pair)]
    refine lintegral_congr fun z ↦ ?_
    rw [Kernel.map_apply _ hm_pair, Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply,
      Measure.dirac_prod, Measure.map_map hm_pair measurable_prodMk_left,
      Measure.map_apply (hm_pair.comp measurable_prodMk_left) hs]; rfl
  obtain ⟨hfst, hsnd⟩ := map_add_snd_fst_snd ρ η
  have hprod_bind : K ∘ₘ (ρ.fst.prod ρ.snd) = ρ'.fst.prod ρ'.snd := by
    rw [hK_bind, show ρ'.fst = ρ.fst from hfst, show ρ'.snd = ρ.snd ∗ η from hsnd,
      Measure.conv, ← Measure.map_id (μ := ρ.fst), Measure.map_prod_map ρ.fst (ρ.snd.prod η)
        measurable_id measurable_add, Measure.map_id, ← Measure.prodAssoc_prod,
      Measure.map_map (measurable_id.prodMap measurable_add) MeasurableEquiv.prodAssoc.measurable]
    congr 1
  rw [mutualInfo_def, mutualInfo_def, ← hprod_bind, ← show K ∘ₘ ρ = ρ' from hK_bind ρ]
  exact InformationTheory.klDiv_comp_right_le ρ (ρ.fst.prod ρ.snd) K

private lemma additiveChannelJoint_add_noise (H : Matrix ι ι ℝ)
    (P_X P_Z P_W : Measure (V ι)) [IsProbabilityMeasure P_X]
    [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_W] :
    additiveChannelJoint H P_X (P_Z ∗ P_W) =
      ((additiveChannelJoint H P_X P_Z).prod P_W).map (fun p ↦ (p.1.1, p.1.2 + p.2)) := by
  have hm_add : Measurable (fun q : V ι × V ι ↦ q.1 + q.2) :=
    (continuous_fst.add continuous_snd).measurable
  conv_lhs => rw [additiveChannelJoint_def, Measure.conv, ← Measure.map_id (μ := P_X),
    Measure.map_prod_map P_X (P_Z.prod P_W) measurable_id hm_add, ← Measure.prodAssoc_prod,
    Measure.map_map (measurable_id.prodMap hm_add) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map (by fun_prop)
      ((measurable_id.prodMap hm_add).comp MeasurableEquiv.prodAssoc.measurable)]
  conv_rhs => rw [additiveChannelJoint_def, ← Measure.map_id (μ := P_W), Measure.map_prod_map
    (P_X.prod P_Z) P_W (by fun_prop) measurable_id,
    Measure.map_map (by fun_prop) ((by fun_prop : Measurable _).prodMap measurable_id)]
  congr 1; funext p; simp [MeasurableEquiv.prodAssoc, add_assoc]

/-- **DPI**: adding $W \sim \mathcal{N}(0, S_Z')$ does not increase $I(X; H X + Z)$. -/
theorem additiveChannelMutualInfo_add_gaussian_le (H : Matrix ι ι ℝ)
    (P_X P_Z : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P_X]
    [IsProbabilityMeasure P_Z] (SZ' : Matrix ι ι ℝ) :
    additiveChannelMutualInfo H P_X (P_Z ∗ multivariateGaussian 0 SZ') ≤
      additiveChannelMutualInfo H P_X P_Z := by
  rw [additiveChannelMutualInfo_eq_mutualInfo, additiveChannelMutualInfo_eq_mutualInfo,
    additiveChannelJoint_add_noise H P_X P_Z (multivariateGaussian 0 SZ')]
  exact mutualInfo_add_snd_noise_le (additiveChannelJoint H P_X P_Z) (multivariateGaussian 0 SZ')

omit [DecidableEq ι] in
/-- Covariance additivity: $\mathrm{Cov}(P_Z * P_W) = \mathrm{Cov}(P_Z) + \mathrm{Cov}(P_W)$. -/
theorem covMatrix_conv_of_memLp {P_Z P_W : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P_Z] [IsProbabilityMeasure P_W]
    (hZ : MemLp id 2 P_Z) (hW : MemLp id 2 P_W) :
    TauCeti.covMatrix (P_Z ∗ P_W) = TauCeti.covMatrix P_Z + TauCeti.covMatrix P_W := by
  have h1_k (k : ι) : MemLp (fun p : V ι × V ι ↦ p.1 k) 2 (P_Z.prod P_W) :=
    (memLp_proj hZ k).comp_measurePreserving measurePreserving_fst
  have h2_k (k : ι) : MemLp (fun p : V ι × V ι ↦ p.2 k) 2 (P_Z.prod P_W) :=
    (memLp_proj hW k).comp_measurePreserving measurePreserving_snd
  ext i j; rw [Measure.conv, ← cov_map_proj (P_Z.prod P_W) (f := fun p : V ι × V ι ↦ p.1 + p.2)
    (continuous_fst.add continuous_snd).measurable, Matrix.add_apply]
  change cov[(fun p : V ι × V ι ↦ p.1 i) + (fun p ↦ p.2 i),
    (fun p ↦ p.1 j) + (fun p ↦ p.2 j); P_Z.prod P_W] = _
  rw [covariance_add_left (h1_k i) (h2_k i) ((h1_k j).add (h2_k j)), covariance_add_right (h1_k i)
      (h1_k j) (h2_k j), covariance_add_right (h2_k i) (h1_k j) (h2_k j),
    covariance_fst_snd_prod (memLp_proj hZ i) (memLp_proj hW j), covariance_comm
      (fun p : V ι × V ι ↦ p.2 i), covariance_fst_snd_prod (memLp_proj hZ j) (memLp_proj hW i),
    add_zero, zero_add, cov_map_proj (P_Z.prod P_W) measurable_fst, Measure.map_fst_prod,
    measure_univ, one_smul, cov_map_proj (P_Z.prod P_W) measurable_snd, Measure.map_snd_prod,
    measure_univ, one_smul]

/-- **Regularized Diggavi–Cover inequality**: for $S \succeq 0$, $P_Z \in L^2$, and $\delta > 0$,
$I(X_g; H X_g + \mathcal{N}(0, \mathrm{Cov}(P_Z) + \delta I)) \le I(X_g; H X_g + Z)$. -/
theorem multivariateGaussian_le_additiveChannelMutualInfo_add_delta (H : Matrix ι ι ℝ)
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef)
    {P_Z : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_Z] (hZ : MemLp id 2 P_Z)
    {δ : ℝ} (hδ : 0 < δ) :
    additiveChannelMutualInfo H (multivariateGaussian 0 S)
        (multivariateGaussian 0 (TauCeti.covMatrix P_Z + δ • 1)) ≤
      additiveChannelMutualInfo H (multivariateGaussian 0 S) P_Z := by
  let η := multivariateGaussian (0 : V ι) (δ • (1 : Matrix ι ι ℝ))
  have hconv_cov : TauCeti.covMatrix (P_Z ∗ η) = TauCeti.covMatrix P_Z + δ • 1 := by
    rw [covMatrix_conv_of_memLp hZ IsGaussian.memLp_two_id,
      covMatrix_multivariateGaussian 0 (Matrix.PosSemidef.one.smul hδ.le)]
  have hconv_mem : MemLp id 2 (P_Z ∗ η) := by
    rw [Measure.conv]
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (continuous_fst.add continuous_snd).measurable.aemeasurable).mpr
      ((hZ.comp_measurePreserving measurePreserving_fst).add
        (IsGaussian.memLp_two_id.comp_measurePreserving measurePreserving_snd))
  have hconv_pd : (TauCeti.covMatrix (P_Z ∗ η)).PosDef := by
    rw [hconv_cov, add_comm]
    exact (Matrix.PosDef.one.smul hδ).add_posSemidef (TauCeti.posSemidef_covMatrix P_Z hZ)
  have hdc := multivariateGaussian_le_additiveChannelMutualInfo H hS hconv_mem hconv_pd
  rw [hconv_cov] at hdc
  exact hdc.trans (additiveChannelMutualInfo_add_gaussian_le H (multivariateGaussian 0 S) P_Z _)

/-! ### 6. LMMSE covariance & Schur complement identities for general joint laws -/

private lemma covMatrix_sub_linear_eq {ν : Measure (V ι × V ι)} [IsProbabilityMeasure ν]
    (hν₁ : MemLp Prod.fst 2 ν) (hν₂ : MemLp Prod.snd 2 ν) (B : Matrix ι ι ℝ) :
    TauCeti.covMatrix (ν.map fun z ↦ z.1 - B.toEuclideanLin z.2) =
      TauCeti.covMatrix ν.fst - crossCovMatrix ν Prod.fst Prod.snd * Bᵀ -
        B * (crossCovMatrix ν Prod.fst Prod.snd)ᵀ + B * TauCeti.covMatrix ν.snd * Bᵀ := by
  have h1_k (k : ι) : MemLp (fun z : V ι × V ι ↦ z.1 k) 2 ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hν₁
  have h2_k (k : ι) : MemLp (fun z : V ι × V ι ↦ z.2 k) 2 ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hν₂
  have hB_k (k : ι) : MemLp (fun z : V ι × V ι ↦ (B.toEuclideanLin z.2) k) 2 ν :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp'
      (B.toEuclideanLin.toContinuousLinearMap.comp_memLp' hν₂)
  have hB_sum (k : ι) (z : V ι × V ι) : (B.toEuclideanLin z.2) k = ∑ l : ι, B k l * z.2 l := by
    have h := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) B z.2) k
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h
  ext i j; rw [← cov_map_proj ν (by fun_prop : Measurable fun z ↦ z.1 - B.toEuclideanLin z.2)]
  change cov[(fun z : V ι × V ι ↦ z.1 i) - (fun z ↦ (B.toEuclideanLin z.2) i),
    (fun z ↦ z.1 j) - (fun z ↦ (B.toEuclideanLin z.2) j); ν] = _
  rw [covariance_sub_sub (h1_k i) (hB_k i) (h1_k j) (hB_k j), cov_map_proj ν measurable_fst]
  have h1B : cov[fun z : V ι × V ι ↦ z.1 i, fun z ↦ (B.toEuclideanLin z.2) j; ν] =
      (crossCovMatrix ν Prod.fst Prod.snd * Bᵀ) i j := by
    simp_rw [hB_sum j, covariance_fun_sum_right (fun l ↦ (h2_k l).const_mul (B j l)) (h1_k i),
      Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [covariance_const_mul_right, crossCovMatrix_apply,
      mul_comm]
  have hB1 : cov[fun z : V ι × V ι ↦ (B.toEuclideanLin z.2) i, fun z ↦ z.1 j; ν] =
      (B * (crossCovMatrix ν Prod.fst Prod.snd)ᵀ) i j := by
    simp_rw [hB_sum i, covariance_fun_sum_left (fun k ↦ (h2_k k).const_mul (B i k)) (h1_k j),
      Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [covariance_const_mul_left, covariance_comm,
      crossCovMatrix_apply]
  have hBB : cov[fun z : V ι × V ι ↦ (B.toEuclideanLin z.2) i,
      fun z ↦ (B.toEuclideanLin z.2) j; ν] = (B * TauCeti.covMatrix ν.snd * Bᵀ) i j := by
    simp_rw [hB_sum i, hB_sum j, covariance_fun_sum_fun_sum (fun k ↦ (h2_k k).const_mul (B i k))
      (fun l ↦ (h2_k l).const_mul (B j l)), Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [covariance_const_mul_left,
      covariance_const_mul_right, cov_map_proj ν measurable_snd k l, ← Measure.snd]; ring
  rw [h1B, hB1, hBB]; rfl

omit [DecidableEq ι] in
private lemma crossCovMatrix_add_snd_noise {ρ : Measure (V ι × V ι)} [IsProbabilityMeasure ρ]
    (hρ₁ : MemLp Prod.fst 2 ρ) (hρ₂ : MemLp Prod.snd 2 ρ)
    (η : Measure (V ι)) [IsProbabilityMeasure η] (hη : MemLp id 2 η) :
    crossCovMatrix ((ρ.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2))) Prod.fst Prod.snd =
      crossCovMatrix ρ Prod.fst Prod.snd := by
  have h1_k (k : ι) : MemLp (fun z : V ι × V ι ↦ z.1 k) 2 ρ :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp_memLp' hρ₁
  ext i j; rw [crossCovMatrix_apply, crossCovMatrix_apply, covariance_map (by fun_prop)
    (by fun_prop) (by fun_prop : Measurable fun p : (V ι × V ι) × V ι ↦
      (p.1.1, p.1.2 + p.2)).aemeasurable]
  have hmap_fst := covariance_map (μ := ρ.prod η) (Z := Prod.fst)
    (X := fun z : V ι × V ι ↦ z.1 i) (Y := fun z : V ι × V ι ↦ z.2 j)
    (by fun_prop) (by fun_prop) measurable_fst.aemeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at hmap_fst; rw [hmap_fst]
  have h1_i : MemLp (fun p : (V ι × V ι) × V ι ↦ p.1.1 i) 2 (ρ.prod η) :=
    (h1_k i).comp_measurePreserving measurePreserving_fst
  have h2_j : MemLp (fun p : (V ι × V ι) × V ι ↦ p.1.2 j) 2 (ρ.prod η) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' hρ₂).comp_measurePreserving
      measurePreserving_fst
  have hη_j : MemLp (fun p : (V ι × V ι) × V ι ↦ p.2 j) 2 (ρ.prod η) :=
    (memLp_proj hη j).comp_measurePreserving measurePreserving_snd
  have hcs : cov[fun p : (V ι × V ι) × V ι ↦ p.1.1 i, fun p ↦ p.2 j; ρ.prod η] = 0 :=
    covariance_fst_snd_prod (h1_k i) (memLp_proj hη j)
  change cov[fun p ↦ p.1.1 i, (fun p ↦ p.1.2 j) + (fun p ↦ p.2 j); ρ.prod η] =
    cov[fun p ↦ p.1.1 i, fun p ↦ p.1.2 j; ρ.prod η]
  rw [covariance_add_right h1_i h2_j hη_j, hcs, add_zero]

private lemma posDef_schur_add_posDef {S C S₂ SY SE : Matrix ι ι ℝ}
    (hS : S.PosDef) (hM₀ : (Matrix.fromBlocks S C Cᵀ S₂).PosSemidef)
    {δ : ℝ} (hδ : 0 < δ) (hSY_eq : SY = S₂ + δ • 1) (hSY_pd : SY.PosDef)
    (hSE_eq : SE = S - C * SY⁻¹ * Cᵀ) (hSE_herm : SE.IsHermitian) : SE.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSE_herm fun x hx ↦ ?_
  have hSY_mul_inv : SY * SY⁻¹ = 1 :=
    Matrix.mul_nonsing_inv SY (isUnit_iff_ne_zero.mpr hSY_pd.det_pos.ne')
  let y : ι → ℝ := -(SY⁻¹ *ᵥ (Cᵀ *ᵥ x))
  have hSy : SY *ᵥ y = -(Cᵀ *ᵥ x) := by
    dsimp [y]; rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, hSY_mul_inv, Matrix.one_mulVec]
  by_cases hy : y = 0
  · have hCtx : Cᵀ *ᵥ x = 0 := by rw [← neg_eq_zero, ← hSy, hy, Matrix.mulVec_zero]
    rw [star_trivial, hSE_eq, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hCtx, Matrix.mulVec_zero,
      sub_zero]; simpa only [star_trivial, RCLike.re_to_real] using hS.re_dotProduct_pos hx
  · have hblk_quad (A : Matrix ι ι ℝ) :
        (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks S C Cᵀ A) *ᵥ (Sum.elim x y) =
          x ⬝ᵥ (S *ᵥ x) + x ⬝ᵥ (C *ᵥ y) + y ⬝ᵥ (Cᵀ *ᵥ x) + y ⬝ᵥ (A *ᵥ y) := by
      simp only [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec, Sum.elim_inl,
        Sum.elim_inr]; simp [Function.comp_def, Finset.sum_add_distrib, mul_add, add_assoc]
    have hCT : y ⬝ᵥ (Cᵀ *ᵥ x) = x ⬝ᵥ (C *ᵥ y) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum]; rw
        [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        ring
    have hquad_split : (Sum.elim x y) ⬝ᵥ (Matrix.fromBlocks S C Cᵀ S₂) *ᵥ (Sum.elim x y) +
        δ * (y ⬝ᵥ y) = x ⬝ᵥ SE *ᵥ x := by
      have hCy : x ⬝ᵥ (C *ᵥ y) = -(x ⬝ᵥ (C *ᵥ (SY⁻¹ *ᵥ (Cᵀ *ᵥ x)))) := by
        dsimp [y]; rw [Matrix.mulVec_neg, dotProduct_neg]
      have hSYy : y ⬝ᵥ SY *ᵥ y = -(x ⬝ᵥ (C *ᵥ y)) := by rw [hSy, dotProduct_neg, hCT]
      rw [hblk_quad S₂, add_assoc _ (y ⬝ᵥ S₂ *ᵥ y), show y ⬝ᵥ S₂ *ᵥ y + δ * (y ⬝ᵥ y) =
          y ⬝ᵥ SY *ᵥ y by rw [hSY_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul],
        hSYy, hCT, hCy, hSE_eq, Matrix.sub_mulVec, dotProduct_sub, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec]; ring
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy; rw [star_trivial, ← hquad_split]
    exact add_pos_of_nonneg_of_pos (by
      simpa only [star_trivial] using hM₀.dotProduct_mulVec_nonneg (Sum.elim x y))
      (mul_pos hδ (Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (y i))
        ⟨i₀, Finset.mem_univ i₀, mul_self_pos.mpr hi₀⟩))

/-- **Regularized LMMSE Schur bounds**: for square-integrable $\rho$ with $S \succ 0$ and
$\delta > 0$, adding $\mathcal{N}(0, \delta I)$ gives $S_E \succ 0$, $S - S_E \succeq 0$, and
$\mathrm{tr}(S_E) \le \int \|z.1 - z.2\|^2\,d\rho + d\,\delta$. -/
theorem lmmse_residual_posDef_and_trace
    {ρ : Measure (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)} [IsProbabilityMeasure ρ]
    (hρ₁ : MemLp Prod.fst 2 ρ) (hρ₂ : MemLp Prod.snd 2 ρ)
    (hS : (TauCeti.covMatrix ρ.fst).PosDef) {δ : ℝ} (hδ : 0 < δ) :
    let η := multivariateGaussian (0 : EuclideanSpace ℝ ι) (δ • 1)
    let ρ_δ := (ρ.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2))
    let S := TauCeti.covMatrix ρ.fst
    let SY := TauCeti.covMatrix ρ_δ.snd
    let C := crossCovMatrix ρ_δ Prod.fst Prod.snd
    let B := C * SY⁻¹
    let SE := TauCeti.covMatrix (ρ_δ.map fun z ↦ z.1 - B.toEuclideanLin z.2)
    IsProbabilityMeasure ρ_δ ∧ ρ_δ.fst = ρ.fst ∧
      MemLp Prod.fst 2 ρ_δ ∧ MemLp Prod.snd 2 ρ_δ ∧
      mutualInfo ρ_δ ≤ mutualInfo ρ ∧
      SY = TauCeti.covMatrix ρ.snd + δ • 1 ∧ SY.PosDef ∧
      SE = S - C * SY⁻¹ * Cᵀ ∧
      SE.PosDef ∧
      (S - SE).PosSemidef ∧
      SE.trace ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ + (Fintype.card ι : ℝ) * δ := by
  dsimp only; set η := multivariateGaussian (0 : V ι) (δ • (1 : Matrix ι ι ℝ))
  set ρ_δ := (ρ.prod η).map (fun p ↦ (p.1.1, p.1.2 + p.2)); set S := TauCeti.covMatrix ρ.fst
  set SY := TauCeti.covMatrix ρ_δ.snd; set C := crossCovMatrix ρ_δ Prod.fst Prod.snd
  set B := C * SY⁻¹; set SE := TauCeti.covMatrix (ρ_δ.map fun z ↦ z.1 - B.toEuclideanLin z.2)
  have hm_pair : Measurable (fun p : (V ι × V ι) × V ι ↦ (p.1.1, p.1.2 + p.2)) :=
    (continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd)).measurable
  obtain ⟨hfst_eq, hsnd_map⟩ := map_add_snd_fst_snd ρ η
  have hδ₁ : MemLp Prod.fst 2 ρ_δ := (memLp_map_measure_iff measurable_fst.aestronglyMeasurable
    hm_pair.aemeasurable).mpr (show MemLp (fun p : (V ι × V ι) × V ι ↦ p.1.1) 2 (ρ.prod η) from
      hρ₁.comp_measurePreserving measurePreserving_fst)
  have hδ₂ : MemLp Prod.snd 2 ρ_δ := (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    hm_pair.aemeasurable).mpr (show MemLp (fun p : (V ι × V ι) × V ι ↦ p.1.2 + p.2) 2 (ρ.prod η)
      from (hρ₂.comp_measurePreserving measurePreserving_fst).add
        (IsGaussian.memLp_two_id.comp_measurePreserving measurePreserving_snd))
  have hρsnd_mem : MemLp id 2 ρ.snd :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hρ₂
  have hSY_eq : SY = TauCeti.covMatrix ρ.snd + δ • 1 := by
    dsimp only [SY]; rw [show ρ_δ.snd = ρ.snd ∗ η from hsnd_map, covMatrix_conv_of_memLp hρsnd_mem
      IsGaussian.memLp_two_id,
      covMatrix_multivariateGaussian 0 (Matrix.PosSemidef.one.smul hδ.le)]
  have hSY_pd : SY.PosDef := by
    rw [hSY_eq, add_comm]; exact (Matrix.PosDef.one.smul hδ).add_posSemidef
      (TauCeti.posSemidef_covMatrix ρ.snd hρsnd_mem)
  have hu : IsUnit SY.det := isUnit_iff_ne_zero.mpr hSY_pd.det_pos.ne'
  have hSY_mul_inv : SY * SY⁻¹ = 1 := Matrix.mul_nonsing_inv SY hu
  have hSY_inv_mul : SY⁻¹ * SY = 1 := Matrix.nonsing_inv_mul SY hu
  have hBSY : B * SY = C := by dsimp only [B]; rw [Matrix.mul_assoc, hSY_inv_mul, Matrix.mul_one]
  have hBt : Bᵀ = SY⁻¹ * Cᵀ := by
    dsimp only [B]; rw [Matrix.transpose_mul, show (SY⁻¹)ᵀ = SY⁻¹ by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hSY_pd.inv.isHermitian.eq]
  have hSE_eq : SE = S - C * SY⁻¹ * Cᵀ := by
    have hcov := covMatrix_sub_linear_eq hδ₁ hδ₂ B
    change SE = TauCeti.covMatrix ρ_δ.fst - C * Bᵀ - B * Cᵀ + B * SY * Bᵀ at hcov
    rw [hcov, hfst_eq, hBSY]; dsimp only [B]; abel
  have hM₀ : (Matrix.fromBlocks S C Cᵀ (TauCeti.covMatrix ρ.snd)).PosSemidef := by
    rw [show C = crossCovMatrix ρ Prod.fst Prod.snd from crossCovMatrix_add_snd_noise hρ₁ hρ₂ η
      IsGaussian.memLp_two_id]; exact posSemidef_fromBlocks_covMatrix_of_isCoupling ⟨rfl, rfl⟩
      ((memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hρ₁)
      hρsnd_mem
  have hSE_pd : SE.PosDef := posDef_schur_add_posDef hS hM₀ hδ hSY_eq hSY_pd hSE_eq
    (TauCeti.isHermitian_covMatrix _)
  have hdiff_psd : (S - SE).PosSemidef := by
    rw [hSE_eq, sub_sub_cancel]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hSY_pd.inv.posSemidef.mul_mul_conjTranspose_same C
  have htr_le : SE.trace ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ + (Fintype.card ι : ℝ) * δ := by
    set D := TauCeti.covMatrix (ρ_δ.map fun z ↦ z.1 - z.2)
    have hD_eq : D = S - C - Cᵀ + SY := by
      have hcov := covMatrix_sub_linear_eq hδ₁ hδ₂ (1 : Matrix ι ι ℝ)
      rw [hfst_eq] at hcov
      simpa only [D, S, C, SY, Matrix.toLpLin_one, LinearMap.id_coe, id_eq, Matrix.transpose_one,
        Matrix.mul_one, Matrix.one_mul] using hcov
    have hD_sub : D - SE = (1 - B) * SY * (1 - B)ᵀ := by
      rw [hD_eq, hSE_eq, Matrix.transpose_sub, Matrix.transpose_one, hBt]
      have h1 : (1 - B) * SY * (1 - SY⁻¹ * Cᵀ) =
          SY - SY * SY⁻¹ * Cᵀ - B * SY + B * SY * SY⁻¹ * Cᵀ := by noncomm_ring
      rw [h1, hSY_mul_inv, Matrix.one_mul, hBSY]; abel
    have hSE_tr : SE.trace ≤ D.trace := by
      have hD_psd : (D - SE).PosSemidef := by
        rw [hD_sub]; simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hSY_pd.posSemidef.mul_mul_conjTranspose_same (1 - B)
      have hnn : 0 ≤ (D - SE).trace := Finset.sum_nonneg fun _ _ ↦ hD_psd.diag_nonneg
      linarith [Matrix.trace_sub D SE]
    have hD_tr : D.trace ≤ ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ_δ := by
      have hle := trace_covMatrix_le_integral_norm_sq ((memLp_map_measure_iff (f := fun z : V ι ×
        V ι ↦ z.1 - z.2) aestronglyMeasurable_id (by fun_prop)).mpr (hδ₁.sub hδ₂))
      rwa [integral_map (by fun_prop) (by fun_prop)] at hle
    have hint_ρδ : ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ_δ =
        ∫ z, ‖z.1 - z.2‖ ^ 2 ∂ρ + (Fintype.card ι : ℝ) * δ := by
      have hint_prod : Integrable (fun p : (V ι × V ι) × V ι ↦ ‖p.2 - (p.1.1 - p.1.2)‖ ^ 2)
          (ρ.prod η) := ((IsGaussian.memLp_two_id.comp_measurePreserving
        measurePreserving_snd).sub ((hρ₁.sub hρ₂).comp_measurePreserving
          measurePreserving_fst)).norm.integrable_sq
      rw [integral_map hm_pair.aemeasurable (by fun_prop)]
      simp_rw [sub_add_eq_sub_sub, fun p : (V ι × V ι) × V ι ↦ norm_sub_rev (p.1.1 - p.1.2) p.2]
      rw [integral_prod _ hint_prod]
      simp_rw [show ∀ z : V ι × V ι, ∫ y, ‖y - (z.1 - z.2)‖ ^ 2 ∂η =
          ‖z.1 - z.2‖ ^ 2 + (Fintype.card ι : ℝ) * δ by
        intro z; rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix η
            IsGaussian.memLp_two_id (z.1 - z.2), integral_id_multivariateGaussian, zero_sub,
          norm_neg, covMatrix_multivariateGaussian 0 (Matrix.PosSemidef.one.smul hδ.le),
          Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, mul_comm δ]]
      rw [integral_add (show Integrable (fun z : V ι × V ι ↦ ‖z.1 - z.2‖ ^ 2) ρ from
            (hρ₁.sub hρ₂).norm.integrable_sq) (integrable_const ((Fintype.card ι : ℝ) * δ)),
        integral_const, probReal_univ, one_smul]
    linarith
  exact ⟨by dsimp only [ρ_δ]; infer_instance, hfst_eq, hδ₁, hδ₂, mutualInfo_add_snd_noise_le ρ η,
    hSY_eq, hSY_pd, hSE_eq, hSE_pd, hdiff_psd, htr_le⟩

/-! ### 7. General positive-semidefinite Gaussian optimality -/

private lemma mutualInfo_gaussianReal_diag_eq_top {v : ℝ≥0} (hv : v ≠ 0) :
    mutualInfo ((gaussianReal 0 v).map fun t : ℝ ↦ (t, t)) = ⊤ := by
  let μ := gaussianReal (0 : ℝ) v
  let ρ := μ.map fun t : ℝ ↦ (t, t)
  have hm : Measurable fun t : ℝ ↦ (t, t) := measurable_id.prodMk measurable_id
  have hfst : ρ.fst = μ := by
    rw [Measure.fst, Measure.map_map measurable_fst hm]; exact Measure.map_id
  have hsnd : ρ.snd = μ := by
    rw [Measure.snd, Measure.map_map measurable_snd hm]; exact Measure.map_id
  have hΔ : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hρ_diag : ρ {p : ℝ × ℝ | p.1 = p.2} = 1 := by
    rw [Measure.map_apply hm hΔ]
    have hpre : (fun t : ℝ ↦ (t, t)) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = Set.univ := by ext t; simp
    rw [hpre, measure_univ]
  have hprod_diag : (ρ.fst.prod ρ.snd) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    rw [hfst, hsnd, Measure.prod_apply hΔ]
    have : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
    have hpre (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
    simp_rw [hpre, measure_singleton, lintegral_zero]
  have hnot_ac : ¬ ρ ≪ ρ.fst.prod ρ.snd := fun h_ac ↦ by
    have h0 := h_ac hprod_diag
    rw [hρ_diag] at h0
    exact one_ne_zero h0
  rw [mutualInfo_def]
  exact klDiv_of_not_ac hnot_ac

private lemma memLp_toEuclideanLin_proj {P : Measure (V ι)} (hP : MemLp id 2 P)
    (L : Matrix ι ι ℝ) (i : ι) : MemLp (fun x : V ι ↦ (L.toEuclideanLin x) i) 2 P :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp'
    (L.toEuclideanLin.toContinuousLinearMap.comp_memLp' hP)

private lemma variance_toEuclideanLin_proj {P : Measure (V ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (L : Matrix ι ι ℝ) (i : ι) :
    Var[fun x : V ι ↦ (L.toEuclideanLin x) i; P] = (L * TauCeti.covMatrix P * Lᵀ) i i := by
  have hsum (x : V ι) : (L.toEuclideanLin x) i = ∑ j : ι, L i j * x j := by
    have h := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) L x) i
    simpa only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct] using h
  have hmem (j : ι) : MemLp (fun x : V ι ↦ L i j * x j) 2 P :=
    (memLp_proj hP j).const_mul (L i j)
  rw [← covariance_self (memLp_toEuclideanLin_proj hP L i).aemeasurable]
  simp_rw [hsum]
  rw [covariance_fun_sum_fun_sum hmem hmem]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, ← TauCeti.covMatrix_apply]
  ring

private lemma integral_toEuclideanLin_proj {P : Measure (V ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (L : Matrix ι ι ℝ) (i : ι) :
    ∫ x : V ι, (L.toEuclideanLin x) i ∂P = (L.toEuclideanLin (∫ x : V ι, x ∂P)) i :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    L.toEuclideanLin.toContinuousLinearMap).integral_comp_comm (hP.integrable one_le_two)

private lemma toEuclideanLin_mul_apply (B C : Matrix ι ι ℝ) (x : V ι) :
    (B * C).toEuclideanLin x = B.toEuclideanLin (C.toEuclideanLin x) := by
  change (Matrix.toLpLin 2 2 (B * C)) x = _
  rw [Matrix.toLpLin_mul 2 2 2 B C]
  rfl

private lemma toEuclideanLin_one_apply (x : V ι) :
    (1 : Matrix ι ι ℝ).toEuclideanLin x = x := by
  change (Matrix.toLpLin 2 2 (1 : Matrix ι ι ℝ)) x = x
  rw [Matrix.toLpLin_one 2, LinearMap.id_apply]

private lemma additiveChannelMutualInfo_gaussian_eq_top_of_null_noise_pos_signal
    (A : Matrix ι ι ℝ) {S SZ U : Matrix ι ι ℝ} {lam : ι → ℝ}
    (hS : S.PosSemidef) (hSZ : SZ.PosSemidef)
    (hSZ_spec : SZ = U * Matrix.diagonal lam * Uᵀ) (hUtU : Uᵀ * U = 1)
    (hlam : ∀ i, 0 ≤ lam i) {i₀ : ι} (hlam0 : lam i₀ = 0)
    (hpos : 0 < (Uᵀ * (A * S * Aᵀ) * U) i₀ i₀) :
    additiveChannelMutualInfo A (multivariateGaussian 0 S) (multivariateGaussian 0 SZ) = ⊤ := by
  set P_Xg := multivariateGaussian (0 : V ι) S
  set P_Z := multivariateGaussian (0 : V ι) SZ
  set L : Matrix ι ι ℝ := Uᵀ * A
  let f : V ι → ℝ := fun x ↦ (L.toEuclideanLin x) i₀
  let g : V ι → ℝ := fun y ↦ (Uᵀ.toEuclideanLin y) i₀
  have hf_meas : Measurable f :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).comp
      L.toEuclideanLin.toContinuousLinearMap).continuous.measurable
  have hg_meas : Measurable g :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i₀).comp
      Uᵀ.toEuclideanLin.toContinuousLinearMap).continuous.measurable
  have hg_add (x z : V ι) : g (A.toEuclideanLin x + z) = f x + g z := by
    dsimp only [f, g, L]
    rw [map_add, PiLp.add_apply, toEuclideanLin_mul_apply]
  have hUtSZU : Uᵀ * SZ * U = Matrix.diagonal lam := by
    rw [hSZ_spec]
    calc Uᵀ * (U * Matrix.diagonal lam * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal lam * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam := by rw [hUtU, Matrix.one_mul, Matrix.mul_one]
  have hPZ_map : P_Z.map g = Measure.dirac 0 := by
    have hmap1 : P_Z.map Uᵀ.toEuclideanLin = multivariateGaussian 0 (Matrix.diagonal lam) := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : V ι) hSZ Uᵀ 0
      simpa only [add_zero, map_zero, Matrix.transpose_transpose, hUtSZU] using h
    have hmap2 := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : V ι)) (Matrix.PosSemidef.diagonal hlam) (i := i₀)).map_eq
    have hm_proj : Measurable (fun x : V ι ↦ x i₀) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.measurable
    have hm_Ut : Measurable Uᵀ.toEuclideanLin :=
      Uᵀ.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    rw [show g = (fun x : V ι ↦ x i₀) ∘ Uᵀ.toEuclideanLin from rfl,
      ← Measure.map_map hm_proj hm_Ut, hmap1, hmap2, Matrix.diagonal_apply_eq, hlam0,
      Real.toNNReal_zero, gaussianReal_zero_var, PiLp.zero_apply]
  have hg_ae : ∀ᵐ z ∂P_Z, g z = 0 := by
    have hpre : {z : V ι | ¬g z = 0} = g ⁻¹' ({0}ᶜ) := rfl
    rw [ae_iff, hpre, ← Measure.map_apply hg_meas (measurableSet_singleton (0 : ℝ)).compl,
      hPZ_map]
    simp
  have hjoint_map : (additiveChannelJoint A P_Xg P_Z).map (Prod.map f g) =
      (P_Xg.map f).map (fun t : ℝ ↦ (t, t)) := by
    have hm1 : Measurable (fun p : V ι × V ι ↦ (p.1, A.toEuclideanLin p.1 + p.2)) := by fun_prop
    have hm2 : Measurable (Prod.map f g) := hf_meas.prodMap hg_meas
    rw [additiveChannelJoint_def, Measure.map_map hm2 hm1]
    have hcongr : (fun p : V ι × V ι ↦ (f p.1, g (A.toEuclideanLin p.1 + p.2))) =ᵐ[P_Xg.prod P_Z]
        fun p ↦ (f p.1, f p.1) := by
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hg_ae] with p hp
      rw [hg_add, hp, add_zero]
    dsimp only [Function.comp_def, Prod.map_apply]
    rw [Measure.map_congr hcongr]
    have hfst : (P_Xg.prod P_Z).map Prod.fst = P_Xg := by
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [show (fun p : V ι × V ι ↦ (f p.1, f p.1)) = (fun x ↦ (f x, f x)) ∘ Prod.fst from rfl,
      ← Measure.map_map (hf_meas.prodMk hf_meas) measurable_fst, hfst]
    exact (Measure.map_map (measurable_id.prodMk measurable_id) hf_meas).symm
  have hLS_psd : (L * S * Lᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same L
  have hLS_eq : L * S * Lᵀ = Uᵀ * (A * S * Aᵀ) * U := by
    dsimp only [L]
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
  have hPXg_map : P_Xg.map f = gaussianReal 0 ((L * S * Lᵀ) i₀ i₀).toNNReal := by
    have hmap1 : P_Xg.map L.toEuclideanLin = multivariateGaussian 0 (L * S * Lᵀ) := by
      have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : V ι) hS L 0
      simpa only [add_zero, map_zero] using h
    have hmap2 := (measurePreserving_eval_multivariateGaussian
      (μ := (0 : V ι)) hLS_psd (i := i₀)).map_eq
    have hm_proj : Measurable (fun x : V ι ↦ x i₀) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i₀).continuous.measurable
    have hm_L : Measurable L.toEuclideanLin :=
      L.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    rw [show f = (fun x : V ι ↦ x i₀) ∘ L.toEuclideanLin from rfl,
      ← Measure.map_map hm_proj hm_L, hmap1, hmap2, PiLp.zero_apply]
  have hv_ne : ((L * S * Lᵀ) i₀ i₀).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.mpr (hLS_eq ▸ hpos)).ne'
  have htop : mutualInfo ((additiveChannelJoint A P_Xg P_Z).map (Prod.map f g)) = ⊤ := by
    rw [hjoint_map, hPXg_map]
    exact mutualInfo_gaussianReal_diag_eq_top hv_ne
  rw [additiveChannelMutualInfo_eq_mutualInfo]
  exact top_le_iff.mp (htop ▸ mutualInfo_map_prodMap_le _ hf_meas hg_meas)

private lemma additiveChannelMutualInfo_le_multivariateGaussian_of_aligned_kernel
    (A : Matrix ι ι ℝ) {P_X : Measure (V ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    {SZ U : Matrix ι ι ℝ} {lam : ι → ℝ} (hSZ : SZ.PosSemidef)
    (hSZ_spec : SZ = U * Matrix.diagonal lam * Uᵀ)
    (hUUt : U * Uᵀ = 1) (hUtU : Uᵀ * U = 1) (hlam : ∀ i, 0 ≤ lam i)
    (hzero : ∀ i : ι, lam i = 0 → (Uᵀ * (A * TauCeti.covMatrix P_X * Aᵀ) * U) i i = 0) :
    additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) ≤
      additiveChannelMutualInfo A (multivariateGaussian 0 (TauCeti.covMatrix P_X))
        (multivariateGaussian 0 SZ) := by
  set S := TauCeti.covMatrix P_X
  let d_z : ι → ℝ := fun i ↦ if lam i = 0 then 1 else 0
  let d_nz : ι → ℝ := fun i ↦ if lam i = 0 then 0 else 1
  set P_z : Matrix ι ι ℝ := Matrix.diagonal d_z
  set P_nz : Matrix ι ι ℝ := Matrix.diagonal d_nz
  set ΔSZ : Matrix ι ι ℝ := U * P_z * Uᵀ
  set SZ' : Matrix ι ι ℝ := SZ + ΔSZ
  have hPz_psd : P_z.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by
    dsimp only [d_z]; split_ifs <;> norm_num
  have hΔSZ_psd : ΔSZ.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hPz_psd.mul_mul_conjTranspose_same U
  have hSZ'_spec : SZ' = U * Matrix.diagonal (fun i ↦ lam i + d_z i) * Uᵀ := by
    dsimp only [SZ', ΔSZ, P_z]
    rw [hSZ_spec, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  have hSZ'_pd : SZ'.PosDef := by
    have hdiag_pd : (Matrix.diagonal (fun i ↦ lam i + d_z i)).PosDef := by
      refine Matrix.PosDef.diagonal fun i ↦ ?_
      dsimp only [d_z]
      split_ifs with hi
      · rw [hi, zero_add]; exact zero_lt_one
      · rw [add_zero]; exact lt_of_le_of_ne (hlam i) (Ne.symm hi)
    have hU_inj : Function.Injective fun v : ι → ℝ ↦ Matrix.vecMul v U := by
      intro v₁ v₂ hv
      have h := congrArg (fun w ↦ Matrix.vecMul w Uᵀ) hv
      simpa only [Matrix.vecMul_vecMul, hUUt, Matrix.vecMul_one] using h
    rw [hSZ'_spec]
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag_pd.mul_mul_conjTranspose_same hU_inj
  set c : V ι := Uᵀ.toEuclideanLin (A.toEuclideanLin (∫ x, x ∂P_X))
  let Q : Matrix ι ι ℝ := U * P_nz * Uᵀ
  let projAff : V ι → V ι := fun y ↦
    Q.toEuclideanLin y + U.toEuclideanLin (P_z.toEuclideanLin c)
  have hprojAff_meas : Measurable projAff :=
    (Q.toEuclideanLin.toContinuousLinearMap.continuous.add continuous_const).measurable
  have hPX_ae : ∀ᵐ x ∂P_X, ∀ i : ι, lam i = 0 →
      (Uᵀ.toEuclideanLin (A.toEuclideanLin x)) i = c i := by
    rw [ae_all_iff]
    intro i
    by_cases hi : lam i = 0
    · set L := Uᵀ * A
      have hvar : Var[fun x : V ι ↦ (L.toEuclideanLin x) i; P_X] = 0 := by
        rw [variance_toEuclideanLin_proj hX L i]
        have hmul : L * S * Lᵀ = Uᵀ * (A * S * Aᵀ) * U := by
          dsimp only [L]
          rw [Matrix.transpose_mul, Matrix.transpose_transpose]
          simp only [Matrix.mul_assoc]
        rw [hmul, hzero i hi]
      have hae := ae_eq_integral_of_variance_eq_zero (memLp_toEuclideanLin_proj hX L i) hvar
      filter_upwards [hae] with x hx _
      rw [← toEuclideanLin_mul_apply, hx, integral_toEuclideanLin_proj hX L i]
      simp only [L, c, toEuclideanLin_mul_apply]
    · exact .of_forall fun _ h ↦ False.elim (hi h)
  have hprojAff_apply (x z' : V ι)
      (hx : ∀ i : ι, lam i = 0 → (Uᵀ.toEuclideanLin (A.toEuclideanLin x)) i = c i) :
      projAff (A.toEuclideanLin x + z') = A.toEuclideanLin x + Q.toEuclideanLin z' := by
    dsimp only [projAff]
    rw [map_add]
    have h1 : Q.toEuclideanLin (A.toEuclideanLin x) + U.toEuclideanLin (P_z.toEuclideanLin c) =
        A.toEuclideanLin x := by
      have hP_sum : P_nz + P_z = 1 := by
        ext i j; dsimp only [P_nz, P_z, d_nz, d_z]
        simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
        split_ifs <;> ring
      have hPz_eq : P_z.toEuclideanLin c =
          P_z.toEuclideanLin (Uᵀ.toEuclideanLin (A.toEuclideanLin x)) := by
        ext i
        have hc_sum := congrFun (Matrix.ofLp_toLpLin (p := 2) (q := 2) P_z c) i
        have hx_sum := congrFun
          (Matrix.ofLp_toLpLin (p := 2) (q := 2) P_z (Uᵀ.toEuclideanLin (A.toEuclideanLin x))) i
        change (P_z.toEuclideanLin c) i =
          (P_z.toEuclideanLin (Uᵀ.toEuclideanLin (A.toEuclideanLin x))) i
        rw [hc_sum, hx_sum]
        simp only [Matrix.toLin'_apply, Matrix.mulVec_diagonal, P_z, d_z]
        split_ifs with hi
        · rw [hx i hi]
        · ring
      dsimp only [Q]
      rw [hPz_eq, toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, ← map_add,
        ← LinearMap.add_apply, ← LinearEquiv.map_add, hP_sum, toEuclideanLin_one_apply,
        ← toEuclideanLin_mul_apply, hUUt, toEuclideanLin_one_apply]
    rw [add_right_comm, h1]
  have hQ_push : (multivariateGaussian (0 : V ι) SZ').map Q.toEuclideanLin =
      multivariateGaussian (0 : V ι) SZ := by
    have hQ_cov : Q * SZ' * Qᵀ = SZ := by
      have hQt : Qᵀ = Q := by
        dsimp only [Q, P_nz]
        rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
          Matrix.diagonal_transpose]
        simp only [Matrix.mul_assoc]
      rw [hQt, hSZ'_spec, hSZ_spec]
      dsimp only [Q]
      calc (U * P_nz * Uᵀ) * (U * Matrix.diagonal (fun i ↦ lam i + d_z i) * Uᵀ) * (U * P_nz * Uᵀ)
          = U * (P_nz * (Uᵀ * U) * Matrix.diagonal (fun i ↦ lam i + d_z i) * (Uᵀ * U) * P_nz) *
              Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (P_nz * Matrix.diagonal (fun i ↦ lam i + d_z i) * P_nz) * Uᵀ := by
            rw [hUtU, Matrix.mul_one, Matrix.mul_one]
        _ = U * Matrix.diagonal lam * Uᵀ := by
            congr 1; congr 1
            dsimp only [P_nz]
            rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
            congr 1; ext i; dsimp only [d_nz, d_z]
            split_ifs with hi <;> simp [hi]
    have h := TauCeti.Probability.map_affine_multivariateGaussian (0 : V ι)
      hSZ'_pd.posSemidef Q 0
    simpa only [add_zero, map_zero, hQ_cov] using h
  have hjoint_push :
      (additiveChannelJoint A P_X (multivariateGaussian 0 SZ')).map (Prod.map id projAff) =
        additiveChannelJoint A P_X (multivariateGaussian 0 SZ) := by
    have hm1 : Measurable (fun p : V ι × V ι ↦ (p.1, A.toEuclideanLin p.1 + p.2)) := by fun_prop
    have hm2 : Measurable (Prod.map (id : V ι → V ι) projAff) :=
      measurable_id.prodMap hprojAff_meas
    rw [additiveChannelJoint_def, Measure.map_map hm2 hm1]
    have hcongr : (fun p : V ι × V ι ↦ (p.1, projAff (A.toEuclideanLin p.1 + p.2))) =ᵐ[
        P_X.prod (multivariateGaussian 0 SZ')]
        fun p ↦ (p.1, A.toEuclideanLin p.1 + Q.toEuclideanLin p.2) := by
      filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hPX_ae] with p hp
      exact Prod.ext rfl (hprojAff_apply p.1 p.2 hp)
    dsimp only [Function.comp_def, Prod.map_apply, id_eq]
    rw [Measure.map_congr hcongr]
    have hm_Q : Measurable Q.toEuclideanLin :=
      Q.toEuclideanLin.toContinuousLinearMap.continuous.measurable
    have hmQ : Measurable (Prod.map (id : V ι → V ι) Q.toEuclideanLin) :=
      measurable_id.prodMap hm_Q
    rw [← show ((fun p : V ι × V ι ↦ (p.1, A.toEuclideanLin p.1 + p.2)) ∘
        Prod.map id Q.toEuclideanLin) =
        fun p ↦ (p.1, A.toEuclideanLin p.1 + Q.toEuclideanLin p.2) from rfl,
      ← Measure.map_map hm1 hmQ, ← Measure.map_prod_map _ _ measurable_id hm_Q,
      Measure.map_id, hQ_push, ← additiveChannelJoint_def]
  have hle₁ : additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) ≤
      additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ') := by
    rw [additiveChannelMutualInfo_eq_mutualInfo, additiveChannelMutualInfo_eq_mutualInfo,
      ← hjoint_push]
    exact mutualInfo_map_prodMap_le _ measurable_id hprojAff_meas
  have hle₂ : additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ') ≤
      additiveChannelMutualInfo A (multivariateGaussian 0 S) (multivariateGaussian 0 SZ') :=
    additiveChannelMutualInfo_le_multivariateGaussian A hX hSZ'_pd
  have hconv : multivariateGaussian 0 SZ ∗ multivariateGaussian 0 ΔSZ =
      multivariateGaussian 0 SZ' := by
    have h1 : (multivariateGaussian (0 : V ι) SZ) ∗ (multivariateGaussian (0 : V ι) ΔSZ) =
        additiveChannelOutput (1 : Matrix ι ι ℝ) (multivariateGaussian 0 SZ)
          (multivariateGaussian 0 ΔSZ) := by
      rw [additiveChannelOutput_def, Measure.conv]
      congr 1; funext p; simp only [toEuclideanLin_one_apply]
    rw [h1, additiveChannelOutput_multivariateGaussian 1 0 0 hSZ hΔSZ_psd,
      toEuclideanLin_one_apply, add_zero, Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one]
  have hle₃ : additiveChannelMutualInfo A (multivariateGaussian 0 S) (multivariateGaussian 0 SZ') ≤
      additiveChannelMutualInfo A (multivariateGaussian 0 S) (multivariateGaussian 0 SZ) := by
    rw [← hconv]
    exact additiveChannelMutualInfo_add_gaussian_le A (multivariateGaussian 0 S)
      (multivariateGaussian 0 SZ) ΔSZ
  exact hle₁.trans (hle₂.trans hle₃)

/-- **Gaussian optimality for additive channels (general PSD noise)**: for any $S_Z \succeq 0$
and square-integrable input $P_X$, $I(X; A X + Z) \le I(X_g; A X_g + Z)$ where
$X_g \sim \mathcal{N}(0, \mathrm{Cov}(P_X))$ and $Z \sim \mathcal{N}(0, S_Z)$. -/
theorem additiveChannelMutualInfo_le_multivariateGaussian_of_posSemidef
    (A : Matrix ι ι ℝ)
    {P_X : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X)
    {SZ : Matrix ι ι ℝ} (hSZ : SZ.PosSemidef) :
    additiveChannelMutualInfo A P_X (multivariateGaussian 0 SZ) ≤
      additiveChannelMutualInfo A (multivariateGaussian 0 (TauCeti.covMatrix P_X))
        (multivariateGaussian 0 SZ) := by
  set S := TauCeti.covMatrix P_X
  have hS : S.PosSemidef := TauCeti.posSemidef_covMatrix P_X hX
  have hHerm : SZ.IsHermitian := hSZ.isHermitian
  set U : Matrix ι ι ℝ := (hHerm.eigenvectorUnitary : Matrix ι ι ℝ)
  set lam : ι → ℝ := hHerm.eigenvalues
  have hlam : ∀ i, 0 ≤ lam i := hSZ.eigenvalues_nonneg
  have hUUt : U * Uᵀ = 1 := by
    have h := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := Unitary.coe_star_mul_self hHerm.eigenvectorUnitary
    simpa only [U, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hSZ_spec : SZ = U * Matrix.diagonal lam * Uᵀ := by
    have h := hHerm.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    simpa only [U, lam, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using h
  by_cases hcase : ∃ i₀ : ι, lam i₀ = 0 ∧ 0 < (Uᵀ * (A * S * Aᵀ) * U) i₀ i₀
  · rcases hcase with ⟨i₀, hlam0, hpos⟩
    rw [additiveChannelMutualInfo_gaussian_eq_top_of_null_noise_pos_signal A hS hSZ
      hSZ_spec hUtU hlam hlam0 hpos]
    exact le_top
  · have hM_psd : (Uᵀ * (A * S * Aᵀ) * U).PosSemidef := by
      have hASA : (A * S * Aᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hS.mul_mul_conjTranspose_same A
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
        hASA.mul_mul_conjTranspose_same Uᵀ
    have hzero : ∀ i : ι, lam i = 0 → (Uᵀ * (A * S * Aᵀ) * U) i i = 0 := by
      intro i hi
      by_contra hne
      exact hcase ⟨i, hi, lt_of_le_of_ne hM_psd.diag_nonneg (Ne.symm hne)⟩
    exact additiveChannelMutualInfo_le_multivariateGaussian_of_aligned_kernel A hX hSZ
      hSZ_spec hUUt hUtU hlam hzero

end Papers.arxiv_2405_06528

end
