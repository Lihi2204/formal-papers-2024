module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Ivo Couckuyt, Juergen
   Branke, "Bayesian Optimization for Non-Convex Two-Stage Stochastic Optimization Problems",
   arXiv:2408.17387 (v1), https://arxiv.org/abs/2408.17387. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_17387.PosteriorProcess

import PaperLib.Probability.Distributions.GaussianGammaRadonifying.GammaRadonifying
import PaperLib.Probability.Martingale.BanachLevyUpward
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Uniform Convergence of Posterior Mean and Covariance Processes (Appendix A.3)

Formalization of Appendix A.3 of `arXiv:2408.17387v1` under standard Lean axioms: limiting
posterior mean and covariance processes (`condCov`, `limitMean`, `limitCov`) with regularity and
limiting two-stage Fubini identities; uniform a.s. and $L^p$ ($1 \le p < \infty$) convergence of
$(\mu^n, k^n)$ (`thm:app-mu-k-uniform-convergence`) and $(\bar{\mu}^n, \bar{k}^n)$
(`thm:app-mubar-kbar-uniform-convergence`) for general filtrations and sequential kriging; a.s.
`IsSymmetricPSD` of `limitCov`; and finiteness of all moments of $\sup_{x, g} |\bar{f}(x, g)|$
(`thm:app-supfbar-finite-expectation`).
-/

public section

namespace Papers.arxiv_2408_17387

open MeasureTheory ProbabilityTheory TopologicalSpace Filter
open scoped ENNReal NNReal Real Topology ProbabilityTheory

section PrivateHelpers

private lemma le_iSup_of_le {α : Type*} {f : α → ℝ} {C : ℝ} (hC : ∀ a, f a ≤ C) (a : α) :
    f a ≤ ⨆ b, f b := le_ciSup ⟨C, by rintro _ ⟨b, rfl⟩; exact hC b⟩ a

private lemma le_iSup₂_of_le {α β : Type*} {f : α → β → ℝ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ a b, f a b ≤ C) (a : α) (b : β) : f a b ≤ ⨆ a', ⨆ b', f a' b' :=
  (le_iSup_of_le (hC a) b).trans (le_iSup_of_le (fun a' ↦ Real.iSup_le (hC a') hC0) a)

private lemma norm_prodMul_le {T : Type*} [TopologicalSpace T] [CompactSpace T] (a b : C(T, ℝ)) :
    ‖a.prodMul b‖ ≤ ‖a‖ * ‖b‖ := (ContinuousMap.norm_le _ (by positivity)).mpr fun p ↦ by
  rw [ContinuousMap.prodMul_apply, norm_mul]
  exact mul_le_mul (a.norm_coe_le_norm p.1) (b.norm_coe_le_norm p.2)
    (norm_nonneg _) (norm_nonneg _)

private lemma prodMul_sub_prodMul {T : Type*} [TopologicalSpace T] (a b : C(T, ℝ)) :
    a.prodMul a - b.prodMul b = (a - b).prodMul a + b.prodMul (a - b) := by
  ext p; simp only [ContinuousMap.coe_sub, ContinuousMap.coe_add, Pi.sub_apply, Pi.add_apply,
    ContinuousMap.prodMul_apply]; ring

private lemma continuous_prodMul {T : Type*} [TopologicalSpace T] [CompactSpace T] :
    Continuous (fun p : C(T, ℝ) × C(T, ℝ) ↦ p.1.prodMul p.2) := by
  have hcomp : ∀ (proj : C(T × T, T)), Continuous (fun g : C(T, ℝ) ↦ g.comp proj) := fun proj ↦
    LipschitzWith.continuous (K := 1) fun g₁ g₂ ↦ by
      rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist, dist_eq_norm, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal <| (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun q ↦ by
        simpa using (g₁ - g₂).norm_coe_le_norm (proj q)
  simpa only [ContinuousMap.prodMul_def, Pi.mul_def, Function.comp_def] using
    ((hcomp ContinuousMap.fst).comp continuous_fst).mul
      ((hcomp ContinuousMap.snd).comp continuous_snd)

private lemma continuous_prodMul_self {T : Type*} [TopologicalSpace T] [CompactSpace T] :
    Continuous (fun g : C(T, ℝ) ↦ g.prodMul g) :=
  continuous_prodMul.comp (continuous_id.prodMk continuous_id)

private lemma holderTriple_two_mul (p : ℝ≥0∞) : ENNReal.HolderTriple (2 * p) (2 * p) p :=
  ⟨by rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top), ← two_mul,
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]⟩

private lemma eLpNorm_prodMul_self_sub_le {Ω T : Type*} [TopologicalSpace T] [CompactSpace T]
    [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {a b : Ω → C(T, ℝ)} (ha : AEStronglyMeasurable a P) (hb : AEStronglyMeasurable b P) :
    eLpNorm (fun ω ↦ (a ω).prodMul (a ω) - (b ω).prodMul (b ω)) p P ≤
      eLpNorm (fun ω ↦ a ω - b ω) (2 * p) P * (eLpNorm a (2 * p) P + eLpNorm b (2 * p) P) := by
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
  have hab : AEStronglyMeasurable (fun ω ↦ a ω - b ω) P := by
    simpa only [Pi.sub_def] using ha.sub hb
  have hbilin : ∀ {u v : Ω → C(T, ℝ)}, AEStronglyMeasurable u P → AEStronglyMeasurable v P →
      eLpNorm (fun ω ↦ (u ω).prodMul (v ω)) p P ≤ eLpNorm u (2 * p) P * eLpNorm v (2 * p) P := by
    intro u v hu hv; simpa only [ENNReal.coe_one, one_mul] using
      eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (fun x y : C(T, ℝ) ↦ x.prodMul y) 1 continuous_prodMul
        hu hv (ae_of_all P fun ω ↦ by simpa using norm_prodMul_le (u ω) (v ω))
  rw [show (fun ω ↦ (a ω).prodMul (a ω) - (b ω).prodMul (b ω)) =
      (fun ω ↦ (a ω - b ω).prodMul (a ω)) + (fun ω ↦ (b ω).prodMul (a ω - b ω)) from
    funext fun ω ↦ prodMul_sub_prodMul (a ω) (b ω)]
  exact (eLpNorm_add_le hp1).trans <| (add_le_add (hbilin hab ha) (hbilin hb hab)).trans_eq <| by
    rw [mul_comm (eLpNorm b (2 * p) P), ← mul_add]

private lemma continuous_of_sub_le_norm {E : Type*} [NormedAddCommGroup E] {F : E → ℝ}
    (h : ∀ x y, F x ≤ F y + ‖x - y‖) : Continuous F :=
  LipschitzWith.continuous (K := 1) fun x y ↦ by
    rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (by rw [Real.dist_eq, dist_eq_norm, abs_le]; exact
      ⟨by linarith [h y x, norm_sub_rev x y], by linarith [h x y]⟩)

section SupHelpers

variable {X Y U : Type*} [TopologicalSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
  [TopologicalSpace U] [MeasurableSpace U]

private lemma iSup_abs_twoStageObj_nonneg (ν : Measure U) (h : C(X × Y × U, ℝ)) :
    0 ≤ ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, |twoStageObj ν h x g.1| :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma iSup_abs_twoStageCov_nonneg (ν : Measure U) (K : C((X × Y × U) × (X × Y × U), ℝ)) :
    0 ≤ ⨆ x : X, ⨆ x' : X, ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
      |twoStageCov ν K x x' g.1 g'.1| :=
  Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
    Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _

variable [CompactSpace X] [CompactSpace Y] [CompactSpace U]

private lemma iSup_abs_twoStageObj_le_norm (ν : Measure U) [IsProbabilityMeasure ν]
    (h : C(X × Y × U, ℝ)) :
    (⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, |twoStageObj ν h x g.1|) ≤ ‖h‖ :=
  Real.iSup_le (fun x ↦ Real.iSup_le (fun g ↦ abs_twoStageObj_le_norm ν h x g.1) (norm_nonneg _))
    (norm_nonneg _)

private lemma iSup_abs_twoStageCov_le_norm (ν : Measure U) [IsProbabilityMeasure ν]
    (K : C((X × Y × U) × (X × Y × U), ℝ)) :
    (⨆ x : X, ⨆ x' : X, ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
      |twoStageCov ν K x x' g.1 g'.1|) ≤ ‖K‖ :=
  Real.iSup_le (fun x ↦ Real.iSup_le (fun x' ↦ Real.iSup_le (fun g ↦ Real.iSup_le
    (fun g' ↦ abs_twoStageCov_le_norm ν K x x' g.1 g'.1) (norm_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)) (norm_nonneg _)

end SupHelpers

end PrivateHelpers

/-! ### Limiting Posterior Mean and Covariance Processes (Appendix A.3) -/

section LimitingProcesses

section BasicDefs

variable {Ω T : Type*} [TopologicalSpace T] [CompactSpace T] [mΩ : MeasurableSpace Ω]

/-- Conditional covariance kernel
$P[f \otimes f \mid \mathcal{F}_n] - P[f \mid \mathcal{F}_n]^{\otimes 2}$. -/
noncomputable def condCov (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ))
    (n : ℕ) (ω : Ω) : C(T × T, ℝ) :=
  P[fun ω' ↦ (f ω').prodMul (f ω') | ℱ n] ω - (P[f | ℱ n] ω).prodMul (P[f | ℱ n] ω)

theorem condCov_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ)) (n : ℕ) (ω : Ω) :
    condCov P ℱ f n ω =
      P[fun ω' ↦ (f ω').prodMul (f ω') | ℱ n] ω - (P[f | ℱ n] ω).prodMul (P[f | ℱ n] ω) := by rfl

/-- Limiting posterior mean process $\mu^\infty = P[f \mid \bigvee_n \mathcal{F}_n]$. -/
noncomputable def limitMean (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ))
    (ω : Ω) : C(T, ℝ) := P[f | ⨆ n, ℱ n] ω

theorem limitMean_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ)) (ω : Ω) :
    limitMean P ℱ f ω = P[f | ⨆ n, ℱ n] ω := by rfl

/-- Limiting posterior covariance kernel
$k^\infty = P[f \otimes f \mid \bigvee_n \mathcal{F}_n] - (\mu^\infty)^{\otimes 2}$. -/
noncomputable def limitCov (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ))
    (ω : Ω) : C(T × T, ℝ) :=
  P[fun ω' ↦ (f ω').prodMul (f ω') | ⨆ n, ℱ n] ω - (limitMean P ℱ f ω).prodMul (limitMean P ℱ f ω)

theorem limitCov_def (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ)) (ω : Ω) :
    limitCov P ℱ f ω = P[fun ω' ↦ (f ω').prodMul (f ω') | ⨆ n, ℱ n] ω -
      (limitMean P ℱ f ω).prodMul (limitMean P ℱ f ω) := by rfl

theorem continuous_limitMean (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ)) (ω : Ω) :
    Continuous (limitMean P ℱ f ω) := (limitMean P ℱ f ω).continuous

theorem continuous_limitCov (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ)) (ω : Ω) :
    Continuous (limitCov P ℱ f ω) := (limitCov P ℱ f ω).continuous

theorem stronglyMeasurable_limitMean (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ)) :
    StronglyMeasurable[⨆ n, ℱ n] (limitMean P ℱ f) := stronglyMeasurable_condExp

theorem stronglyMeasurable_condCov (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ))
    (n : ℕ) : StronglyMeasurable[ℱ n] (condCov P ℱ f n) :=
  stronglyMeasurable_condExp.sub
    (continuous_prodMul_self.comp_stronglyMeasurable stronglyMeasurable_condExp)

theorem stronglyMeasurable_limitCov (P : Measure Ω) (ℱ : Filtration ℕ mΩ) (f : Ω → C(T, ℝ)) :
    StronglyMeasurable[⨆ n, ℱ n] (limitCov P ℱ f) :=
  stronglyMeasurable_condExp.sub
    (continuous_prodMul_self.comp_stronglyMeasurable (stronglyMeasurable_limitMean P ℱ f))

end BasicDefs

section Regularity

variable {Ω T : Type*} [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T]
  [LocallyCompactSpace T] [mΩ : MeasurableSpace Ω] {P : Measure Ω}

private lemma memLp_condExp_sub_prodMul (m : MeasurableSpace Ω) {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ P[fun ω' ↦ (f ω').prodMul (f ω') | m] ω -
      (P[f | m] ω).prodMul (P[f | m] ω)) p P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have : ENNReal.HolderTriple (2 * p) (2 * p) p := holderTriple_two_mul p
  have hp2 : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
  have h1 : MemLp (P[fun ω' ↦ (f ω').prodMul (f ω') | m]) p P :=
    ((hf.memLp_prod_continuousMap (max_lt hp.lt_top ENNReal.one_lt_top).ne).condExp
      le_sup_right).mono_exponent le_sup_left
  have hμ : MemLp (P[f | m]) (2 * p) P :=
    ((hf.memLp_continuousMap (max_lt hp2.lt_top ENNReal.one_lt_top).ne).condExp
      le_sup_right).mono_exponent le_sup_left
  exact h1.sub (hμ.of_bilin (fun x y : C(T, ℝ) ↦ x.prodMul y) 1 hμ continuous_prodMul
    (ae_of_all P fun ω ↦ by
      simpa only [one_mul, ← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnNorm] using
        norm_prodMul_le (P[f | m] ω) (P[f | m] ω)))

theorem memLp_limitMean (ℱ : Filtration ℕ mΩ) {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (limitMean P ℱ f) p P := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  exact ((hf.memLp_continuousMap (max_lt hp.lt_top ENNReal.one_lt_top).ne).condExp
    le_sup_right).mono_exponent le_sup_left

theorem memLp_condCov (ℱ : Filtration ℕ mΩ) {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (n : ℕ) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (condCov P ℱ f n) p P := memLp_condExp_sub_prodMul (ℱ n) hf hp

theorem memLp_limitCov (ℱ : Filtration ℕ mΩ) {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (limitCov P ℱ f) p P := memLp_condExp_sub_prodMul (⨆ n, ℱ n) hf hp

end Regularity

end LimitingProcesses

/-! ### Uniform Convergence of $\mu^n$ and $k^n$ (`thm:app-mu-k-uniform-convergence`) -/

section UniformConvergenceMuK

/-- Uniform norm estimate $\|a \otimes a - b \otimes b\|_\infty \le (\|a\|_\infty + \|b\|_\infty)\,
\|a - b\|_\infty$. -/
theorem norm_prodMul_sub_prodMul_le {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (a b : C(T, ℝ)) : ‖a.prodMul a - b.prodMul b‖ ≤ (‖a‖ + ‖b‖) * ‖a - b‖ := by
  rw [prodMul_sub_prodMul]
  exact (norm_add_le _ _).trans <|
    (add_le_add (norm_prodMul_le (a - b) a) (norm_prodMul_le b (a - b))).trans_eq (by ring)

/-- Pointwise limit of symmetric positive semidefinite kernels is symmetric PSD. -/
theorem isSymmetricPSD_of_tendsto {T : Type*} [TopologicalSpace T]
    {k : ℕ → C(T × T, ℝ)} {kInf : C(T × T, ℝ)}
    (hpsd : ∀ n, IsSymmetricPSD (k n)) (hlim : Tendsto k atTop (𝓝 kInf)) :
    IsSymmetricPSD kInf := by
  have heval : ∀ p : T × T, Tendsto (fun n ↦ k n p) atTop (𝓝 (kInf p)) := fun p ↦
    ((ContinuousMap.evalCLM ℝ p).continuous.tendsto kInf).comp hlim
  refine (isSymmetricPSD_iff kInf).mpr ⟨fun s t ↦ tendsto_nhds_unique (heval (s, t))
      ((heval (t, s)).congr fun n ↦ (hpsd n).symm t s), fun I ξ ↦ ge_of_tendsto'
    (tendsto_finsetSum Finset.univ fun s _ ↦ tendsto_finsetSum Finset.univ fun t _ ↦
      (heval (s.1, t.1)).const_mul (ξ s * ξ t))
    fun n ↦ (hpsd n).quad_nonneg I ξ⟩

section GeneralFiltrationAE

variable {Ω T : Type*} [TopologicalSpace T] [CompactSpace T] [mΩ : MeasurableSpace Ω]
  {P : Measure Ω}

/-- Almost-sure uniform convergence of $P[f \mid \mathcal{F}_n]$ to `limitMean P ℱ f`. -/
theorem tendsto_ae_condExp_limitMean (ℱ : Filtration ℕ mΩ) {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[f | ℱ n] ω) atTop (𝓝 (limitMean P ℱ f ω)) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  exact MeasureTheory.tendsto_ae_condExp_banach (μ := P) (ℱ := ℱ) f

/-- Almost-sure uniform convergence of `condCov P ℱ f n` to `limitCov P ℱ f`. -/
theorem tendsto_ae_condCov_limitCov (ℱ : Filtration ℕ mΩ) {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ condCov P ℱ f n ω) atTop (𝓝 (limitCov P ℱ f ω)) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  filter_upwards [MeasureTheory.tendsto_ae_condExp_banach (μ := P) (ℱ := ℱ)
      (fun ω ↦ (f ω).prodMul (f ω)), tendsto_ae_condExp_limitMean ℱ hf] with ω h2ω h1ω
  simpa only [condCov_def, limitCov_def, Function.comp_apply] using
    h2ω.sub ((continuous_prodMul_self.tendsto (limitMean P ℱ f ω)).comp h1ω)

end GeneralFiltrationAE

section GeneralFiltrationLp

variable {Ω T : Type*} [TopologicalSpace T] [CompactSpace T] [SecondCountableTopology T]
  [LocallyCompactSpace T] [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- $L^p$ uniform convergence of $P[f \mid \mathcal{F}_n]$ to `limitMean P ℱ f`. -/
theorem tendsto_eLpNorm_condExp_limitMean (ℱ : Filtration ℕ mΩ) {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ P[f | ℱ n] ω - limitMean P ℱ f ω) p P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  exact (hf.memLp_continuousMap hp).tendsto_eLpNorm_condExp_banach (ℱ := ℱ) hp1 hp

/-- $L^p$ uniform convergence of `condCov P ℱ f n` to `limitCov P ℱ f`. -/
theorem tendsto_eLpNorm_condCov_limitCov (ℱ : Filtration ℕ mΩ) {f : Ω → C(T, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ condCov P ℱ f n ω - limitCov P ℱ f ω) p P) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure
  have hp2 : 2 * p ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hp
  have hp2_one : 1 ≤ 2 * p := hp1.trans <| (one_mul p).symm.trans_le (by gcongr; norm_num)
  have hC_ne : eLpNorm f (2 * p) P + eLpNorm f (2 * p) P ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨(hf.memLp_continuousMap hp2).eLpNorm_lt_top.ne,
      (hf.memLp_continuousMap hp2).eLpNorm_lt_top.ne⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [add_zero, zero_mul] using
        ((hf.memLp_prod_continuousMap hp).tendsto_eLpNorm_condExp_banach (ℱ := ℱ) hp1 hp).add
          (ENNReal.Tendsto.mul_const
            (tendsto_eLpNorm_condExp_limitMean ℱ hf hp2_one hp2) (Or.inr hC_ne)))
    (fun _ ↦ zero_le) fun n ↦ ?_
  dsimp only
  have hprod_le : eLpNorm (fun ω ↦ (P[f | ℱ n] ω).prodMul (P[f | ℱ n] ω) -
        (limitMean P ℱ f ω).prodMul (limitMean P ℱ f ω)) p P ≤
      eLpNorm (fun ω ↦ P[f | ℱ n] ω - limitMean P ℱ f ω) (2 * p) P *
        (eLpNorm f (2 * p) P + eLpNorm f (2 * p) P) :=
    (eLpNorm_prodMul_self_sub_le hp1 integrable_condExp.aestronglyMeasurable
      integrable_condExp.aestronglyMeasurable).trans
      (by gcongr <;> exact eLpNorm_condExp_le_eLpNorm f hp2_one)
  rw [show (fun ω ↦ condCov P ℱ f n ω - limitCov P ℱ f ω) =
      (P[fun ω' ↦ (f ω').prodMul (f ω') | ℱ n] - P[fun ω' ↦ (f ω').prodMul (f ω') | ⨆ k, ℱ k]) -
      (fun ω ↦ (P[f | ℱ n] ω).prodMul (P[f | ℱ n] ω) -
        (limitMean P ℱ f ω).prodMul (limitMean P ℱ f ω)) from funext fun ω ↦ by
      simp only [condCov_def, limitCov_def, Pi.sub_apply]; exact sub_sub_sub_comm ..]
  exact (eLpNorm_sub_le hp1).trans (add_le_add_right hprod_le _)

end GeneralFiltrationLp

end UniformConvergenceMuK

/-! ### Two-Stage Fubini Limits, Uniform Convergence of $\bar{\mu}^n, \bar{k}^n$, and Moments -/

section TwoStageUniformAndMoments

variable {X Y U : Type*}
  [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]

/-- Deterministic domination $\sup_{x, g} |\bar{h}_1(x, g) - \bar{h}_2(x, g)| \le \|h_1 - h_2\|$. -/
theorem iSup_abs_twoStageObj_sub_le (ν : Measure U) [IsProbabilityMeasure ν]
    (h₁ h₂ : C(X × Y × U, ℝ)) :
    (⨆ x : X, ⨆ g : {g : U → Y // Measurable g},
      |twoStageObj ν h₁ x g.1 - twoStageObj ν h₂ x g.1|) ≤ ‖h₁ - h₂‖ :=
  Real.iSup_le (fun x ↦ Real.iSup_le (fun g ↦ abs_twoStageObj_sub_le ν h₁ h₂ x g.2)
    (norm_nonneg _)) (norm_nonneg _)

/-- Deterministic domination
$\sup_{x, x', g, g'} |\bar{K}_1(x, g; x', g') - \bar{K}_2(x, g; x', g')| \le \|K_1 - K_2\|$. -/
theorem iSup_abs_twoStageCov_sub_le (ν : Measure U) [IsProbabilityMeasure ν]
    (K₁ K₂ : C((X × Y × U) × (X × Y × U), ℝ)) :
    (⨆ x : X, ⨆ x' : X, ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
      |twoStageCov ν K₁ x x' g.1 g'.1 - twoStageCov ν K₂ x x' g.1 g'.1|) ≤ ‖K₁ - K₂‖ :=
  Real.iSup_le (fun x ↦ Real.iSup_le (fun x' ↦ Real.iSup_le (fun g ↦ Real.iSup_le
    (fun g' ↦ abs_twoStageCov_sub_le ν K₁ K₂ x x' g.2 g'.2) (norm_nonneg _)) (norm_nonneg _))
    (norm_nonneg _)) (norm_nonneg _)

/-- Continuity ($1$-Lipschitzness) of $h \mapsto \sup_{x, g} |\bar{h}(x, g)|$. -/
theorem continuous_iSup_abs_twoStageObj (ν : Measure U) [IsProbabilityMeasure ν] :
    Continuous (fun h : C(X × Y × U, ℝ) ↦
      ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, |twoStageObj ν h x g.1|) :=
  continuous_of_sub_le_norm fun h₁ h₂ ↦ by
    have hnn := add_nonneg (iSup_abs_twoStageObj_nonneg ν h₂) (norm_nonneg (h₁ - h₂))
    refine Real.iSup_le (fun x ↦ Real.iSup_le (fun g ↦ ?_) hnn) hnn
    have htri : |twoStageObj ν h₁ x g.1| ≤
        |twoStageObj ν h₂ x g.1| + |twoStageObj ν h₁ x g.1 - twoStageObj ν h₂ x g.1| := by
      linarith [abs_sub_abs_le_abs_sub (twoStageObj ν h₁ x g.1) (twoStageObj ν h₂ x g.1)]
    exact htri.trans (add_le_add (le_iSup₂_of_le (norm_nonneg h₂)
      (fun z q ↦ abs_twoStageObj_le_norm ν h₂ z q.1) x g) (abs_twoStageObj_sub_le ν h₁ h₂ x g.2))

/-- Continuity ($1$-Lipschitzness) of $K \mapsto \sup_{x, x', g, g'} |\bar{K}(x, g; x', g')|$. -/
theorem continuous_iSup_abs_twoStageCov (ν : Measure U) [IsProbabilityMeasure ν] :
    Continuous (fun K : C((X × Y × U) × (X × Y × U), ℝ) ↦
      ⨆ x : X, ⨆ x' : X, ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
        |twoStageCov ν K x x' g.1 g'.1|) :=
  continuous_of_sub_le_norm fun K₁ K₂ ↦ by
    have hnn := add_nonneg (iSup_abs_twoStageCov_nonneg ν K₂) (norm_nonneg (K₁ - K₂))
    refine Real.iSup_le (fun x ↦ Real.iSup_le (fun x' ↦ Real.iSup_le (fun g ↦ Real.iSup_le
      (fun g' ↦ ?_) hnn) hnn) hnn) hnn
    have hb : ∀ (z z' : X) (q q' : {g : U → Y // Measurable g}),
        |twoStageCov ν K₂ z z' q.1 q'.1| ≤ ‖K₂‖ := fun z z' q q' ↦
      abs_twoStageCov_le_norm ν K₂ z z' q.1 q'.1
    have h12 := (le_iSup₂_of_le (norm_nonneg K₂) (hb x x') g g').trans
      (le_iSup₂_of_le (norm_nonneg K₂) (fun z z' ↦ Real.iSup_le
        (fun q ↦ Real.iSup_le (hb z z' q) (norm_nonneg K₂)) (norm_nonneg K₂)) x x')
    have htri : |twoStageCov ν K₁ x x' g.1 g'.1| ≤ |twoStageCov ν K₂ x x' g.1 g'.1| +
        |twoStageCov ν K₁ x x' g.1 g'.1 - twoStageCov ν K₂ x x' g.1 g'.1| := by
      linarith [abs_sub_abs_le_abs_sub (twoStageCov ν K₁ x x' g.1 g'.1)
        (twoStageCov ν K₂ x x' g.1 g'.1)]
    exact htri.trans (add_le_add h12 (abs_twoStageCov_sub_le ν K₁ K₂ x x' g.2 g'.2))

private lemma tendsto_iSup_abs_twoStageObj_of_tendsto (ν : Measure U) [IsProbabilityMeasure ν]
    {a : ℕ → C(X × Y × U, ℝ)} {b : C(X × Y × U, ℝ)} (hlim : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n ↦ ⨆ x : X, ⨆ g : {g : U → Y // Measurable g},
      |twoStageObj ν (a n) x g.1 - twoStageObj ν b x g.1|) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    (fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    (fun n ↦ iSup_abs_twoStageObj_sub_le ν (a n) b)

private lemma tendsto_iSup_abs_twoStageCov_of_tendsto (ν : Measure U) [IsProbabilityMeasure ν]
    {K : ℕ → C((X × Y × U) × (X × Y × U), ℝ)} {KInf : C((X × Y × U) × (X × Y × U), ℝ)}
    (hlim : Tendsto K atTop (𝓝 KInf)) :
    Tendsto (fun n ↦ ⨆ x : X, ⨆ x' : X,
      ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
      |twoStageCov ν (K n) x x' g.1 g'.1 - twoStageCov ν KInf x x' g.1 g'.1|) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_iff_norm_sub_tendsto_zero.mp hlim)
    (fun _ ↦ Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦
      Real.iSup_nonneg fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
    (fun n ↦ iSup_abs_twoStageCov_sub_le ν (K n) KInf)

/-- Exact extremal identity
$\sup_{x, g} |\bar{h}(x, g)| = \max(\max_{x, g} \bar{h}(x, g), -\min_{x, g} \bar{h}(x, g))$. -/
theorem iSup_abs_twoStageObj_eq_max [Nonempty X] [Nonempty Y] (ν : Measure U)
    [IsProbabilityMeasure ν] (h : C(X × Y × U, ℝ)) :
    (⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, |twoStageObj ν h x g.1|) =
      max (twoStageMax ν h) (-twoStageMin ν h) := by
  have hmax_nn : 0 ≤ max (twoStageMax ν h) (-twoStageMin ν h) := by
    have h1 := twoStageMin_le_twoStageObj ν h (Classical.arbitrary X)
      (fun _ ↦ Classical.arbitrary Y) measurable_const
    have h2 := twoStageObj_le_twoStageMax ν h (Classical.arbitrary X)
      (fun _ ↦ Classical.arbitrary Y) measurable_const
    rcases le_total 0 (twoStageMax ν h) with hpos | hneg
    · exact hpos.trans (le_max_left _ _)
    · exact (by linarith : 0 ≤ -twoStageMin ν h).trans (le_max_right _ _)
  have hle := fun x (g : {g : U → Y // Measurable g}) ↦
    le_iSup₂_of_le (norm_nonneg h) (fun z q ↦ abs_twoStageObj_le_norm ν h z q.1) x g
  refine le_antisymm (Real.iSup_le (fun x ↦ Real.iSup_le (fun g ↦ ?_) hmax_nn) hmax_nn)
    (max_le ?_ ?_)
  · rw [abs_eq_max_neg]; exact max_le_max (twoStageObj_le_twoStageMax ν h x g.1 g.2)
      (neg_le_neg (twoStageMin_le_twoStageObj ν h x g.1 g.2))
  · obtain ⟨x, g, hg, hval, -⟩ := exists_measurable_maximizer_twoStageObj ν h
    exact le_trans (by rw [← hval]; exact le_abs_self _) (hle x ⟨g, hg⟩)
  · obtain ⟨x, g, hg, hval, -⟩ := exists_measurable_minimizer_twoStageObj ν h
    exact le_trans (by rw [← hval]; exact neg_le_abs _) (hle x ⟨g, hg⟩)

section StochasticTwoStage

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-- Limiting two-stage Fubini identity for the conditional mean given $\bigvee_n \mathcal{F}_n$. -/
theorem condExp_twoStageObj_limitMean (ν : Measure U) [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ mΩ) {f : Ω → C(X × Y × U, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (x : X) {g : U → Y} (hg : Measurable g) :
    P[fun ω ↦ twoStageObj ν (f ω) x g | ⨆ n, ℱ n] =ᵐ[P]
      fun ω ↦ twoStageObj ν (limitMean P ℱ f ω) x g := by
  simpa only [limitMean_def] using condExp_twoStageObj_eq_condExp ν (m := ⨆ n, ℱ n) hf x hg

/-- Limiting two-stage Fubini identity for conditional covariance given
$\bigvee_n \mathcal{F}_n$. -/
theorem condExp_twoStageCov_limitCov (ν : Measure U) [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ mΩ) {f : Ω → C(X × Y × U, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) (x x' : X)
    {g g' : U → Y} (hg : Measurable g) (hg' : Measurable g') :
    P[fun ω ↦
        (twoStageObj ν (f ω) x g - twoStageObj ν (limitMean P ℱ f ω) x g) *
        (twoStageObj ν (f ω) x' g' - twoStageObj ν (limitMean P ℱ f ω) x' g') | ⨆ n, ℱ n] =ᵐ[P]
      fun ω ↦ twoStageCov ν (limitCov P ℱ f ω) x x' g g' := by
  simpa only [limitMean_def, limitCov_def] using
    condExp_twoStageCov_eq_condExp ν (iSup_le fun n ↦ ℱ.le n) hf x x' hg hg'

/-- Almost-sure uniform convergence of $\overline{P[f \mid \mathcal{F}_n]}$ to
$\overline{\mu^\infty}$ over all designs and measurable control policies. -/
theorem tendsto_ae_iSup_abs_twoStageObj_condExp (ν : Measure U) [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ mΩ) {f : Ω → C(X × Y × U, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ x : X, ⨆ g : {g : U → Y // Measurable g},
      |twoStageObj ν (P[f | ℱ n] ω) x g.1 - twoStageObj ν (limitMean P ℱ f ω) x g.1|)
      atTop (𝓝 0) :=
  (tendsto_ae_condExp_limitMean ℱ hf).mono fun _ ↦ tendsto_iSup_abs_twoStageObj_of_tendsto ν

/-- $L^p$ uniform convergence of $\overline{P[f \mid \mathcal{F}_n]}$ to $\overline{\mu^\infty}$
for $1 \le p < \infty$. -/
theorem tendsto_eLpNorm_iSup_abs_twoStageObj_condExp (ν : Measure U) [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ mΩ) {f : Ω → C(X × Y × U, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ⨆ x : X, ⨆ g : {g : U → Y // Measurable g},
      |twoStageObj ν (P[f | ℱ n] ω) x g.1 - twoStageObj ν (limitMean P ℱ f ω) x g.1|) p P)
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_condExp_limitMean ℱ hf hp1 hp) (fun _ ↦ zero_le) fun n ↦ by
    dsimp only; simp_rw [← twoStageObj_sub ν (P[f | ℱ n] _) (limitMean P ℱ f _) _ (Subtype.prop _)]
    refine eLpNorm_mono ((continuous_iSup_abs_twoStageObj ν).comp_stronglyMeasurable
      ((stronglyMeasurable_condExp.mono (ℱ.le n)).sub
        ((stronglyMeasurable_limitMean P ℱ f).mono (iSup_le fun k ↦ ℱ.le k)))).aestronglyMeasurable
      fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (iSup_abs_twoStageObj_nonneg ν _)]
    exact iSup_abs_twoStageObj_le_norm ν _

/-- Almost-sure uniform convergence of $\overline{\mathrm{condCov}_n}$ to $\overline{k^\infty}$
over all pairs of designs and measurable control policies. -/
theorem tendsto_ae_iSup_abs_twoStageCov_condCov (ν : Measure U) [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ mΩ) {f : Ω → C(X × Y × U, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ x : X, ⨆ x' : X,
      ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
      |twoStageCov ν (condCov P ℱ f n ω) x x' g.1 g'.1 -
        twoStageCov ν (limitCov P ℱ f ω) x x' g.1 g'.1|) atTop (𝓝 0) :=
  (tendsto_ae_condCov_limitCov ℱ hf).mono fun _ ↦ tendsto_iSup_abs_twoStageCov_of_tendsto ν

/-- $L^p$ uniform convergence of $\overline{\mathrm{condCov}_n}$ to $\overline{k^\infty}$
for $1 \le p < \infty$. -/
theorem tendsto_eLpNorm_iSup_abs_twoStageCov_condCov (ν : Measure U) [IsProbabilityMeasure ν]
    (ℱ : Filtration ℕ mΩ) {f : Ω → C(X × Y × U, ℝ)}
    (hf : IsGaussianProcess (fun t ω ↦ f ω t) P) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ⨆ x : X, ⨆ x' : X,
      ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
      |twoStageCov ν (condCov P ℱ f n ω) x x' g.1 g'.1 -
        twoStageCov ν (limitCov P ℱ f ω) x x' g.1 g'.1|) p P) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_eLpNorm_condCov_limitCov ℱ hf hp1 hp) (fun _ ↦ zero_le) fun n ↦ by
    dsimp only
    simp_rw [← twoStageCov_sub ν (condCov P ℱ f n _) (limitCov P ℱ f _) _ _ (Subtype.prop _)
      (Subtype.prop _)]
    refine eLpNorm_mono ((continuous_iSup_abs_twoStageCov ν).comp_stronglyMeasurable
      (((stronglyMeasurable_condCov P ℱ f n).mono (ℱ.le n)).sub
        ((stronglyMeasurable_limitCov P ℱ f).mono (iSup_le fun k ↦ ℱ.le k)))).aestronglyMeasurable
      fun ω ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (iSup_abs_twoStageCov_nonneg ν _)]
    exact iSup_abs_twoStageCov_le_norm ν _

/-- Integrability of $(\sup_{x, g} |\bar{f}(x, g)|)^p$ for all $p \ge 0$. -/
theorem integrable_iSup_abs_twoStageObj_rpow (ν : Measure U) [IsProbabilityMeasure ν]
    {f : Ω → C(X × Y × U, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {p : ℝ} (hp : 0 ≤ p) :
    Integrable (fun ω ↦
      (⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, |twoStageObj ν (f ω) x g.1|) ^ p) P :=
  (hf.integrable_norm_rpow_continuousMap hp).mono'
    (((Real.continuous_rpow_const hp).comp
      (continuous_iSup_abs_twoStageObj ν)).comp_aestronglyMeasurable
      hf.aestronglyMeasurable_continuousMap)
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (iSup_abs_twoStageObj_nonneg ν (f ω)) p)]
      exact Real.rpow_le_rpow (iSup_abs_twoStageObj_nonneg ν _)
        (iSup_abs_twoStageObj_le_norm ν _) hp)

/-- Finiteness of $\int^- (\sup_{x, g} |\bar{f}(x, g)|)^p\, dP$ for all $p \ge 0$. -/
theorem lintegral_iSup_abs_twoStageObj_rpow_lt_top (ν : Measure U) [IsProbabilityMeasure ν]
    {f : Ω → C(X × Y × U, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {p : ℝ} (hp : 0 ≤ p) :
    ∫⁻ ω, ENNReal.ofReal
      ((⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, |twoStageObj ν (f ω) x g.1|) ^ p) ∂P < ⊤ := by
  simpa only [HasFiniteIntegral, ← funext fun ω ↦ Real.eNorm_eq_ofReal
    (Real.rpow_nonneg (iSup_abs_twoStageObj_nonneg ν (f ω)) p)] using
    (integrable_iSup_abs_twoStageObj_rpow ν hf hp).2

/-- $\mathcal{L}^p$-integrability of $\omega \mapsto \sup_{x, g} |\bar{f}(\omega)(x, g)|$ for
$p \ne \infty$. -/
theorem memLp_iSup_abs_twoStageObj (ν : Measure U) [IsProbabilityMeasure ν]
    {f : Ω → C(X × Y × U, ℝ)} (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
    {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω ↦ ⨆ x : X, ⨆ g : {g : U → Y // Measurable g}, |twoStageObj ν (f ω) x g.1|)
      p P :=
  (hf.memLp_continuousMap hp).norm.mono'
    ((continuous_iSup_abs_twoStageObj ν).comp_aestronglyMeasurable
      hf.aestronglyMeasurable_continuousMap)
    (ae_of_all P fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (iSup_abs_twoStageObj_nonneg ν _)]
      exact iSup_abs_twoStageObj_le_norm ν _)

end StochasticTwoStage

section KrigingSpecialization

variable [Nonempty X] [Nonempty Y] [Nonempty U]
  {Ω : Type*} {ℱ₀ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  (hℱ₀ : ℱ₀ ≤ mΩ) {f : Ω → C(X × Y × U, ℝ)} (hf_meas : Measurable[mΩ] f)
  (hf : IsGaussianProcess (fun t ω ↦ f ω t) P)
  {xDesign : ℕ → Ω → X × Y × U} (hx : ∀ k, Measurable[mΩ] (xDesign k))
  {ε : ℕ → Ω → ℝ} (hε : ∀ k, Measurable[mΩ] (ε k)) {σ : ℝ}
  (hε_law : ∀ k, HasLaw (ε k) (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) P)
  (h_init : Indep (MeasurableSpace.comap f inferInstance ⊔
    ⨆ k, MeasurableSpace.comap (ε k) inferInstance) ℱ₀ P)
  (h_fε : IndepFun f (fun ω k ↦ ε k ω) P) (h_ε : iIndepFun ε P)
  (hadapt : ∀ k, Measurable[seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε k] (xDesign k))

include hf hε_law h_init h_fε h_ε hadapt

/-- Almost-sure equality of `krigingCov` and `condCov` along `seqFiltration`. -/
theorem krigingCov_ae_eq_condCov (n : ℕ) :
    krigingCov hf.covarianceContinuousMap σ xDesign n =ᵐ[P]
      condCov P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f n := by
  filter_upwards [krigingCov_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n
      (fun k _ ↦ hadapt k), krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n
      (fun k _ ↦ hadapt k)] with ω hk hμ
  rw [condCov_def, hk, hμ]

/-- Almost-sure uniform convergence of `krigingMean` to `limitMean` in $C(X \times Y \times U,
\mathbb{R})$. -/
theorem tendsto_ae_krigingMean_limitMean :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)
      atTop (𝓝 (limitMean P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω)) := by
  filter_upwards [ae_all_iff.mpr fun n ↦
      krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n (fun k _ ↦ hadapt k),
    tendsto_ae_condExp_limitMean (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) hf] with ω heq hl
  exact hl.congr fun n ↦ (heq n).symm

/-- $L^p$ uniform convergence of `krigingMean` to `limitMean` for $1 \le p < \infty$. -/
theorem tendsto_eLpNorm_krigingMean_limitMean {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm
      (fun ω ↦ krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω -
        limitMean P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) p P) atTop (𝓝 0) :=
  (tendsto_eLpNorm_condExp_limitMean (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) hf hp1
    hp).congr fun n ↦ eLpNorm_congr_ae <| (krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law
      h_init h_fε h_ε n (fun k _ ↦ hadapt k)).mono fun _ hω ↦ by simp only [hω]

/-- Almost-sure uniform convergence of `krigingCov` to `limitCov` in
$C((X \times Y \times U)^2, \mathbb{R})$. -/
theorem tendsto_ae_krigingCov_limitCov :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ krigingCov hf.covarianceContinuousMap σ xDesign n ω)
      atTop (𝓝 (limitCov P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω)) := by
  filter_upwards [ae_all_iff.mpr fun n ↦
      krigingCov_ae_eq_condCov hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε hadapt n,
    tendsto_ae_condCov_limitCov (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) hf] with ω heq hl
  exact hl.congr fun n ↦ (heq n).symm

/-- $L^p$ uniform convergence of `krigingCov` to `limitCov` for $1 \le p < \infty$. -/
theorem tendsto_eLpNorm_krigingCov_limitCov {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm
      (fun ω ↦ krigingCov hf.covarianceContinuousMap σ xDesign n ω -
        limitCov P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) p P) atTop (𝓝 0) :=
  (tendsto_eLpNorm_condCov_limitCov (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) hf hp1
    hp).congr fun n ↦ eLpNorm_congr_ae <| (krigingCov_ae_eq_condCov hℱ₀ hf_meas hf hx hε hε_law
      h_init h_fε h_ε hadapt n).mono fun _ hω ↦ by simp only [hω]

/-- Almost-sure symmetric positive semidefiniteness of `limitCov` along `seqFiltration`. -/
theorem isSymmetricPSD_limitCov_ae :
    ∀ᵐ ω ∂P, IsSymmetricPSD (limitCov P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) :=
  (tendsto_ae_krigingCov_limitCov hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε hadapt).mono
    fun ω ↦ isSymmetricPSD_of_tendsto
      (fun n ↦ isSymmetricPSD_krigingCov (isSymmetricPSD_covarianceContinuousMap hf) σ xDesign n ω)

/-- Almost-sure uniform convergence of $\overline{\mu^n}$ to $\overline{\mu^\infty}$ over all
designs and measurable control policies. -/
theorem tendsto_ae_iSup_abs_twoStageObj_krigingMean (ν : Measure U) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ x : X, ⨆ g : {g : U → Y // Measurable g},
      |twoStageObj ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)
        x g.1 -
        twoStageObj ν (limitMean P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) x g.1|)
      atTop (𝓝 0) :=
  (tendsto_ae_krigingMean_limitMean hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε hadapt).mono
    fun _ ↦ tendsto_iSup_abs_twoStageObj_of_tendsto ν

/-- $L^p$ uniform convergence of $\overline{\mu^n}$ to $\overline{\mu^\infty}$ for
$1 \le p < \infty$. -/
theorem tendsto_eLpNorm_iSup_abs_twoStageObj_krigingMean (ν : Measure U) [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ⨆ x : X, ⨆ g : {g : U → Y // Measurable g},
      |twoStageObj ν (krigingMean hf.meanContinuousMap hf.covarianceContinuousMap σ f xDesign ε n ω)
        x g.1 -
        twoStageObj ν (limitMean P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω) x g.1|)
      p P) atTop (𝓝 0) :=
  (tendsto_eLpNorm_iSup_abs_twoStageObj_condExp ν
    (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) hf hp1 hp).congr fun n ↦
    eLpNorm_congr_ae <| (krigingMean_ae_eq_condExp hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε n
      (fun k _ ↦ hadapt k)).mono fun _ hω ↦ by simp only [hω]

/-- Almost-sure uniform convergence of $\overline{k^n}$ to $\overline{k^\infty}$ over all pairs
of designs and measurable control policies. -/
theorem tendsto_ae_iSup_abs_twoStageCov_krigingCov (ν : Measure U) [IsProbabilityMeasure ν] :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ x : X, ⨆ x' : X,
      ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
      |twoStageCov ν (krigingCov hf.covarianceContinuousMap σ xDesign n ω) x x' g.1 g'.1 -
        twoStageCov ν (limitCov P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω)
          x x' g.1 g'.1|) atTop (𝓝 0) :=
  (tendsto_ae_krigingCov_limitCov hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε hadapt).mono
    fun _ ↦ tendsto_iSup_abs_twoStageCov_of_tendsto ν

/-- $L^p$ uniform convergence of $\overline{k^n}$ to $\overline{k^\infty}$ for
$1 \le p < \infty$. -/
theorem tendsto_eLpNorm_iSup_abs_twoStageCov_krigingCov (ν : Measure U) [IsProbabilityMeasure ν]
    {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) :
    Tendsto (fun n ↦ eLpNorm (fun ω ↦ ⨆ x : X, ⨆ x' : X,
      ⨆ g : {g : U → Y // Measurable g}, ⨆ g' : {g : U → Y // Measurable g},
      |twoStageCov ν (krigingCov hf.covarianceContinuousMap σ xDesign n ω) x x' g.1 g'.1 -
        twoStageCov ν (limitCov P (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) f ω)
          x x' g.1 g'.1|) p P) atTop (𝓝 0) :=
  (tendsto_eLpNorm_iSup_abs_twoStageCov_condCov ν
    (seqFiltration ℱ₀ hℱ₀ f hf_meas xDesign hx ε hε) hf hp1 hp).congr fun n ↦
    eLpNorm_congr_ae <| (krigingCov_ae_eq_condCov hℱ₀ hf_meas hf hx hε hε_law h_init h_fε h_ε
      hadapt n).mono fun _ hω ↦ by simp only [hω]

end KrigingSpecialization

end TwoStageUniformAndMoments

end Papers.arxiv_2408_17387
