module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorios Pavliotis, Renato Spacek, Gabriel
   Stoltz, Urbain Vaes, "Neural network approaches for variance reduction in fluctuation
   formulas", arXiv:2410.00278, https://arxiv.org/abs/2410.00278. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.CommutingPerturbation
public import PaperLib.Analysis.Semigroups.Constructions
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.Probability.Diffusion.Generator
public import PaperLib.Probability.StochasticCalculus.MultiIto
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation

/-!
# Stationary Itô Diffusions, Mean-Zero $L^p_0(\mu)$ Spaces, and Carré du Champ Operators

This module establishes the core analytical and probabilistic carriers for `arXiv:2410.00278v2`
(*Neural network approaches for variance reduction in fluctuation formulas* by G. A. Pavliotis,
R. Spacek, G. Stoltz, and U. Vaes):

1. **Mean-zero $L^p_0(\mu)$ observables and centering projection $\Pi$**:
   `MemLpZero`, `meanZeroProjFun`, `constLpTwo`, and `meanZeroProjLp` onto
   `MeasureTheory.meanZeroLp ℝ μ`.
2. **Stationary time-homogeneous Itô diffusions (`StationaryItoDiffusion`)**:
   Markov contraction semigroups $(e^{t\mathcal{L}})_{t \ge 0}$ on $L^2(\mu)$, generator
   $\mathcal{L}$ and $L^2(\mu)$-adjoint $\mathcal{L}^*$, invariant subspaces $L^2_0(\mu)$,
   first-order diffusion gradient $D_\sigma = \sigma^\mathsf{T}\nabla$, carré du champ $\Gamma$,
   $\chi_F = 2\Gamma(F, F)$, Dirichlet energy $\mathcal{E}$,
   $\overline{\chi}_F = 2\mathcal{E}(F, F)$, and the Euclidean SDE bridge to
   `multivariateDiffusionGenerator`.
3. **Pathwise stationarity, Tonelli null-set lifting, and Markov correlation inner products**:
   Almost-sure pathwise replacement of $L^p(\mu)$ observables along stationary trajectories without
   pointwise measurability hypotheses, and the stationary time-correlation identity
   $\mathbf{E}[f(X_s) g(X_t)] = \langle f, e^{(t-s)\mathcal{L}} g \rangle_{L^2(\mu)}$.

## Main declarations

* `Papers.«arxiv-2410.00278».MemLpZero`
* `Papers.«arxiv-2410.00278».meanZeroProjFun`, `Papers.«arxiv-2410.00278».meanZeroProjLp`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.carreDuChamp`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.chi`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.chiBar`
* `Papers.«arxiv-2410.00278».bilinearCarreDuChamp_sdeGenerator_eq`
* `Papers.«arxiv-2410.00278».StationaryItoDiffusion.integral_traj_mul_eq_inner_semigroup`

## Source correspondence

* `main.tex` (`arXiv:2410.00278v2`), Section 1 (`\eqref{eq:generic_SDE}`) and Section 2
  (`L^p_0(\mu)`, `\Pi`, `\eqref{eq:carre_du_champ}`, `\eqref{eq:chibar_ip}`).

## Formalization notes

None in this module (see `README.md` under `## Formalization Notes` for downstream notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_00278

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability TauCeti.Semigroups
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Mean-zero $L^p_0(\mu)$ observables and centering projection $\Pi$ -/

section MeanZeroSpaces

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- Membership in the mean-zero subspace $L^p_0(\mu) = \{\varphi \in L^p(\mu) \mid
\int_{\mathcal{X}} \varphi\,\mathrm{d}\mu = 0\}$. -/
def MemLpZero (f : 𝒳 → ℝ) (p : ℝ≥0∞) (μ : Measure 𝒳) : Prop :=
  MemLp f p μ ∧ ∫ x, f x ∂μ = 0

lemma memLpZero_def (f : 𝒳 → ℝ) (p : ℝ≥0∞) (μ : Measure 𝒳) :
    MemLpZero f p μ = (MemLp f p μ ∧ ∫ x, f x ∂μ = 0) := by
  rfl

@[simp, grind =]
lemma memLpZero_iff {f : 𝒳 → ℝ} {p : ℝ≥0∞} {μ : Measure 𝒳} :
    MemLpZero f p μ ↔ MemLp f p μ ∧ ∫ x, f x ∂μ = 0 := by
  rfl

lemma MemLpZero.memLp {f : 𝒳 → ℝ} {p : ℝ≥0∞} {μ : Measure 𝒳} (hf : MemLpZero f p μ) :
    MemLp f p μ :=
  hf.1

lemma MemLpZero.integral_eq_zero {f : 𝒳 → ℝ} {p : ℝ≥0∞} {μ : Measure 𝒳} (hf : MemLpZero f p μ) :
    ∫ x, f x ∂μ = 0 :=
  hf.2

lemma MemLpZero.mono_exponent {f : 𝒳 → ℝ} {p q : ℝ≥0∞} {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (hf : MemLpZero f q μ) (hpq : p ≤ q) : MemLpZero f p μ :=
  ⟨hf.1.mono_exponent hpq, hf.2⟩

lemma MemLpZero.to_two {f : 𝒳 → ℝ} {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (hf : MemLpZero f 4 μ) : MemLpZero f 2 μ :=
  hf.mono_exponent (by norm_num)

lemma memLpZero_zero (p : ℝ≥0∞) (μ : Measure 𝒳) : MemLpZero (0 : 𝒳 → ℝ) p μ :=
  ⟨MemLp.zero, by simp⟩

lemma MemLpZero.neg {f : 𝒳 → ℝ} {p : ℝ≥0∞} {μ : Measure 𝒳} (hf : MemLpZero f p μ) :
    MemLpZero (-f) p μ :=
  ⟨hf.1.neg, by change ∫ x, -f x ∂μ = 0; rw [integral_neg, hf.2, neg_zero]⟩

lemma MemLpZero.add {f g : 𝒳 → ℝ} {p : ℝ≥0∞} {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (hp : 1 ≤ p) (hf : MemLpZero f p μ) (hg : MemLpZero g p μ) :
    MemLpZero (f + g) p μ := by
  refine ⟨hf.1.add hg.1, ?_⟩
  change ∫ x, (f x + g x) ∂μ = 0
  rw [integral_add (hf.1.integrable hp) (hg.1.integrable hp), hf.2, hg.2, add_zero]

lemma MemLpZero.sub {f g : 𝒳 → ℝ} {p : ℝ≥0∞} {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (hp : 1 ≤ p) (hf : MemLpZero f p μ) (hg : MemLpZero g p μ) :
    MemLpZero (f - g) p μ := by
  refine ⟨hf.1.sub hg.1, ?_⟩
  change ∫ x, (f x - g x) ∂μ = 0
  rw [integral_sub (hf.1.integrable hp) (hg.1.integrable hp), hf.2, hg.2, sub_zero]

lemma MemLpZero.const_mul {f : 𝒳 → ℝ} {p : ℝ≥0∞} {μ : Measure 𝒳}
    (c : ℝ) (hf : MemLpZero f p μ) : MemLpZero (fun x ↦ c * f x) p μ :=
  ⟨hf.1.const_mul c, by rw [integral_const_mul, hf.2, mul_zero]⟩

/-- Canonical `meanZeroLp ℝ μ` element associated with a `MemLpZero f 2 μ` observable. -/
def MemLpZero.toMeanZeroLp {f : 𝒳 → ℝ} {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (hf : MemLpZero f 2 μ) : meanZeroLp ℝ μ :=
  ⟨hf.memLp.toLp f, (mem_meanZeroLp_iff ℝ μ).mpr (by
    rw [integral_congr_ae hf.memLp.coeFn_toLp, hf.integral_eq_zero])⟩

@[simp]
lemma MemLpZero.coe_toMeanZeroLp {f : 𝒳 → ℝ} {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (hf : MemLpZero f 2 μ) :
    ((hf.toMeanZeroLp : meanZeroLp ℝ μ) : Lp ℝ 2 μ) = hf.memLp.toLp f := by
  rfl

lemma MemLpZero.coeFn_toMeanZeroLp {f : 𝒳 → ℝ} {μ : Measure 𝒳} [IsFiniteMeasure μ]
    (hf : MemLpZero f 2 μ) :
    ((hf.toMeanZeroLp : meanZeroLp ℝ μ) : 𝒳 → ℝ) =ᵐ[μ] f :=
  hf.memLp.coeFn_toLp

/-- Pointwise centering operator $\Pi f(x) = f(x) - \int_{\mathcal{X}} f\,\mathrm{d}\mu$. -/
def meanZeroProjFun (μ : Measure 𝒳) (f : 𝒳 → ℝ) (x : 𝒳) : ℝ :=
  f x - ∫ y, f y ∂μ

lemma meanZeroProjFun_def (μ : Measure 𝒳) (f : 𝒳 → ℝ) :
    meanZeroProjFun μ f = fun x ↦ f x - ∫ y, f y ∂μ := by
  rfl

@[simp, grind =]
lemma meanZeroProjFun_apply (μ : Measure 𝒳) (f : 𝒳 → ℝ) (x : 𝒳) :
    meanZeroProjFun μ f x = f x - ∫ y, f y ∂μ := by
  rfl

lemma memLpZero_meanZeroProjFun {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {f : 𝒳 → ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p μ) :
    MemLpZero (meanZeroProjFun μ f) p μ := by
  refine ⟨hf.sub (memLp_const (∫ y, f y ∂μ)), ?_⟩
  simp only [meanZeroProjFun_apply]
  rw [integral_sub (hf.integrable hp) (integrable_const _), integral_const, probReal_univ,
    one_smul, sub_self]

/-- Complete-space structure on the closed subspace $L^2_0(\mu) \subseteq L^2(\mu)$. -/
scoped instance instCompleteSpaceMeanZeroLp (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    CompleteSpace (meanZeroLp ℝ μ) :=
  (isClosed_meanZeroLp ℝ μ).completeSpace_coe

/-- Continuous linear centering projection $\Pi : L^2(\mu) \to L^2_0(\mu)$ on a probability
space. -/
def meanZeroProjLp (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    Lp ℝ 2 μ →L[ℝ] meanZeroLp ℝ μ :=
  (meanZeroLp ℝ μ).orthogonalProjectionOnto

lemma meanZeroProjLp_def (μ : Measure 𝒳) [IsProbabilityMeasure μ] :
    meanZeroProjLp μ = (meanZeroLp ℝ μ).orthogonalProjectionOnto := by
  rfl

/-- Constant function $c$ as an element of $L^2(\mu)$ on a finite measure space. -/
def constLpTwo (μ : Measure 𝒳) [IsFiniteMeasure μ] (c : ℝ) : Lp ℝ 2 μ :=
  (memLp_const c).toLp (fun _ ↦ c)

lemma constLpTwo_def (μ : Measure 𝒳) [IsFiniteMeasure μ] (c : ℝ) :
    constLpTwo μ c = (memLp_const c).toLp (fun _ ↦ c) := by
  rfl

lemma coeFn_constLpTwo (μ : Measure 𝒳) [IsFiniteMeasure μ] (c : ℝ) :
    (constLpTwo μ c : 𝒳 → ℝ) =ᵐ[μ] fun _ ↦ c :=
  (memLp_const c).coeFn_toLp

@[simp]
lemma constLpTwo_zero (μ : Measure 𝒳) [IsFiniteMeasure μ] :
    constLpTwo μ 0 = 0 := by
  rw [constLpTwo_def]
  exact MemLp.toLp_zero _

lemma constLpTwo_smul (μ : Measure 𝒳) [IsFiniteMeasure μ] (c : ℝ) :
    constLpTwo μ c = c • constLpTwo μ 1 := by
  apply Lp.ext_iff.mpr
  filter_upwards [coeFn_constLpTwo μ c, Lp.coeFn_smul c (constLpTwo μ 1),
    coeFn_constLpTwo μ 1] with x hx1 hx2 hx3
  rw [hx1, hx2, Pi.smul_apply, hx3, smul_eq_mul, mul_one]

lemma inner_constLpTwo_one (μ : Measure 𝒳) [IsFiniteMeasure μ] (φ : Lp ℝ 2 μ) :
    ⟪φ, constLpTwo μ 1⟫_ℝ = ∫ x, φ x ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_constLpTwo μ 1] with x hx
  simp [hx]

/-- Orthogonal centering projection in $L^2(\mu)$ subtracts the $\mu$-mean. -/
theorem coe_meanZeroProjLp_eq_sub (μ : Measure 𝒳) [IsProbabilityMeasure μ] (φ : Lp ℝ 2 μ) :
    ((meanZeroProjLp μ φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      φ - constLpTwo μ (∫ x, φ x ∂μ) := by
  let u : Lp ℝ 2 μ := φ - constLpTwo μ (∫ x, φ x ∂μ)
  have hu_mem : u ∈ meanZeroLp ℝ μ := by
    rw [mem_meanZeroLp_iff]
    have hsub : (u : 𝒳 → ℝ) =ᵐ[μ] fun x ↦ φ x - ∫ y, φ y ∂μ := by
      filter_upwards [Lp.coeFn_sub φ (constLpTwo μ (∫ x, φ x ∂μ)),
        coeFn_constLpTwo μ (∫ x, φ x ∂μ)] with x hx1 hx2
      rw [hx1, Pi.sub_apply, hx2]
    rw [integral_congr_ae hsub, integral_sub ((Lp.memLp φ).integrable one_le_two)
      (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have horth : φ - u ∈ (meanZeroLp ℝ μ)ᗮ := by
    have hdiff : φ - u = (∫ x, φ x ∂μ) • constLpTwo μ 1 := by
      rw [← constLpTwo_smul]
      simp [u]
    rw [hdiff, Submodule.mem_orthogonal]
    intro ψ hψ
    rw [inner_smul_right, inner_constLpTwo_one, (mem_meanZeroLp_iff ℝ μ).mp hψ, mul_zero]
  rw [meanZeroProjLp_def, Submodule.coe_orthogonalProjectionOnto_apply]
  exact Submodule.eq_starProjection_of_mem_orthogonal hu_mem horth

/-- Almost-everywhere representative of the $L^2(\mu)$ centering projection agrees with
`meanZeroProjFun`. -/
theorem coeFn_meanZeroProjLp (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {f : 𝒳 → ℝ} (hf : MemLp f 2 μ) :
    ((meanZeroProjLp μ (hf.toLp f) : meanZeroLp ℝ μ) : 𝒳 → ℝ) =ᵐ[μ] meanZeroProjFun μ f := by
  have hint : ∫ x, (hf.toLp f) x ∂μ = ∫ x, f x ∂μ := integral_congr_ae hf.coeFn_toLp
  rw [coe_meanZeroProjLp_eq_sub μ (hf.toLp f)]
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (constLpTwo μ (∫ x, (hf.toLp f) x ∂μ)),
    hf.coeFn_toLp, coeFn_constLpTwo μ (∫ x, (hf.toLp f) x ∂μ)] with x hx1 hx2 hx3
  rw [hx1, Pi.sub_apply, hx2, hx3, hint, meanZeroProjFun_apply]

/-- The $L^2(\mu)$ centering projection is a contraction. -/
theorem norm_meanZeroProjLp_le (μ : Measure 𝒳) [IsProbabilityMeasure μ] (φ : Lp ℝ 2 μ) :
    ‖((meanZeroProjLp μ φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ)‖ ≤ ‖φ‖ := by
  rw [Submodule.norm_coe, meanZeroProjLp_def]
  exact Submodule.norm_orthogonalProjectionOnto_apply_le (meanZeroLp ℝ μ) φ

end MeanZeroSpaces

/-! ### 2. Stationary Itô diffusions and carré du champ operators -/

section StationaryDiffusion

/-- A stationary time-homogeneous Itô diffusion on a measurable state space $(\mathcal{X}, \mu)$
driven by a finite family of independent filtered Brownian motions $(W^{(k)})_{k \in \kappa}$ on
$(\Omega, \mathcal{F}, (\mathcal{F}_t)_{t \ge 0}, \mathbf{P})$. -/
structure StationaryItoDiffusion
    {𝒳 : Type*} [MeasurableSpace 𝒳] (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {κ : Type*} [Fintype κ]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (W : κ → ℝ≥0 → Ω → ℝ) (P : Measure Ω) where
  /-- Driving family `W` is an `ℱ`-filtered independent Brownian motion under `P`. -/
  isFilteredIndepPreBrownian : IsFilteredIndepPreBrownian ℱ W P
  /-- Almost-sure sample-path continuity of each driving Brownian coordinate. -/
  ae_continuous_W : ∀ k : κ, ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ W k t ω)
  /-- Strongly continuous contraction semigroup $(e^{t\mathcal{L}})_{t \ge 0}$ on $L^2(\mu)$. -/
  semigroup : ContractionSemigroup (Lp ℝ 2 μ)
  /-- Conservation of constants $e^{t\mathcal{L}} \mathbf{1} = \mathbf{1}$ in $L^2(\mu)$. -/
  semigroup_const_one : ∀ t : ℝ≥0, semigroup t (constLpTwo μ 1) = constLpTwo μ 1
  /-- Stationarity of $\mu$: $\int (e^{t\mathcal{L}} \varphi)\,\mathrm{d}\mu =
  \int \varphi\,\mathrm{d}\mu$. -/
  integral_semigroup : ∀ (t : ℝ≥0) (φ : Lp ℝ 2 μ), ∫ x, semigroup t φ x ∂μ = ∫ x, φ x ∂μ
  /-- Positivity preservation of $(e^{t\mathcal{L}})_{t \ge 0}$ on $L^2(\mu)$. -/
  semigroup_nonneg : ∀ (t : ℝ≥0) {φ : Lp ℝ 2 μ}, 0 ≤ φ → 0 ≤ semigroup t φ
  /-- First-order diffusion gradient $\Phi \mapsto \sigma^\mathsf{T}\nabla \Phi$ on
  $\mathcal{D}(\mathcal{L}) \subseteq L^2(\mu)$. -/
  diffGrad : ↥semigroup.toStronglyContinuousSemigroup.domain →ₗ[ℝ] (κ → Lp ℝ 2 μ)
  /-- Dirichlet identity $\int_{\mathcal{X}} \chi_\Phi\,\mathrm{d}\mu =
  2\langle \Phi, -\mathcal{L}\Phi \rangle_{L^2(\mu)}$. -/
  integral_chi_eq : ∀ Φ : ↥semigroup.toStronglyContinuousSemigroup.domain,
    (∫ x, (∑ k : κ, (diffGrad Φ k x) ^ 2) ∂μ) =
      2 * ⟪(Φ : Lp ℝ 2 μ),
        -semigroup.toStronglyContinuousSemigroup.generator
          ⟨(Φ : Lp ℝ 2 μ), semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ Φ.2⟩⟫_ℝ
  /-- Stationary reference trajectory $(X_t)_{t \ge 0}$ on $(\Omega, \mathcal{F}, \mathbf{P})$. -/
  traj : ℝ≥0 → Ω → 𝒳
  /-- Adaptedness of $(X_t)_{t \ge 0}$ to the filtration $\mathcal{F}$. -/
  adapted_traj : Adapted ℱ traj
  /-- Predictable measurability of $(t, \omega) \mapsto X_t(\omega)$. -/
  measurable_predictable_traj : @Measurable (ℝ≥0 × Ω) 𝒳 ℱ.predictable _ (Function.uncurry traj)
  /-- Stationarity $X_t \sim \mu$ for all $t \ge 0$. -/
  hasLaw_traj : ∀ t : ℝ≥0, HasLaw (traj t) μ P
  /-- Conditional Markov expectation $\mathbf{E}[\varphi(X_t) \mid \mathcal{F}_s] =
  (e^{(t-s)\mathcal{L}}\varphi)(X_s)$ $\mathbf{P}$-almost surely for $0 \le s \le t$. -/
  condExp_traj : ∀ ⦃s t : ℝ≥0⦄, s ≤ t → ∀ (φ : 𝒳 → ℝ) (hφ : MemLp φ 2 μ),
    P[fun ω ↦ φ (traj t ω) | ℱ s] =ᵐ[P] fun ω ↦ (semigroup (t - s) (hφ.toLp φ)) (traj s ω)
  /-- Itô–Dynkin trajectory decomposition for every $\Phi \in \mathcal{D}(\mathcal{L})$:
  $\Phi(X_t)$ admits a continuous $L^2$ multi-Brownian Itô modification with drift
  $(\mathcal{L}\Phi)(X_s)$ and diffusion integrand $(\sigma^\mathsf{T}\nabla \Phi)(X_s)$. -/
  exists_ito_modification : ∀ Φ : ↥semigroup.toStronglyContinuousSemigroup.domain,
    ∃ Y : ℝ≥0 → Ω → ℝ,
      (∀ t : ℝ≥0, Y t =ᵐ[P] fun ω ↦ (Φ : Lp ℝ 2 μ) (traj t ω)) ∧
      IsMultiItoProcess ℱ W P
        (fun k ↦ isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal k)
        Y (fun ω ↦ (Φ : Lp ℝ 2 μ) (traj 0 ω))
        (fun s ω ↦ (semigroup.toStronglyContinuousSemigroup.generator
          ⟨(Φ : Lp ℝ 2 μ),
            semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ Φ.2⟩) (traj s ω))
        (fun k s ω ↦ (diffGrad Φ k) (traj s ω))

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
  {κ : Type*} [Fintype κ]
  {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ℱ : Filtration ℝ≥0 mΩ} {W : κ → ℝ≥0 → Ω → ℝ} {P : Measure Ω}

/-- Underlying probability-measure proof on $(\Omega, \mathbf{P})$. -/
lemma StationaryItoDiffusion.isProbabilityMeasure
    (D : StationaryItoDiffusion μ ℱ W P) : IsProbabilityMeasure P :=
  D.isFilteredIndepPreBrownian.isProbabilityMeasure

/-- Joint measurability of $(t, \omega) \mapsto X_t(\omega)$ on $\mathbb{R}_{\ge 0} \times \Omega$.
-/
lemma StationaryItoDiffusion.measurable_uncurry_traj
    (D : StationaryItoDiffusion μ ℱ W P) : Measurable (Function.uncurry D.traj) :=
  D.measurable_predictable_traj.mono ℱ.predictable_le_prod le_rfl

/-- Domain $\mathcal{D}(\mathcal{L}) \subseteq L^2(\mu)$ of the infinitesimal generator
$\mathcal{L}$. -/
abbrev StationaryItoDiffusion.generatorDomain
    (D : StationaryItoDiffusion μ ℱ W P) : Submodule ℝ (Lp ℝ 2 μ) :=
  D.semigroup.toStronglyContinuousSemigroup.domain

/-- Action of the infinitesimal generator $\mathcal{L}$ on $\Phi \in \mathcal{D}(\mathcal{L})$. -/
def StationaryItoDiffusion.genApply
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) : Lp ℝ 2 μ :=
  D.semigroup.toStronglyContinuousSemigroup.generator
    ⟨(Φ : Lp ℝ 2 μ), D.semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ Φ.2⟩

lemma StationaryItoDiffusion.genApply_def
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    D.genApply Φ = D.semigroup.toStronglyContinuousSemigroup.generator
      ⟨(Φ : Lp ℝ 2 μ), D.semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ Φ.2⟩ := by
  rfl

lemma StationaryItoDiffusion.genApply_add
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.generatorDomain) :
    D.genApply (Φ + Ψ) = D.genApply Φ + D.genApply Ψ := by
  let u : ↥D.semigroup.toStronglyContinuousSemigroup.generator.domain :=
    ⟨(Φ : Lp ℝ 2 μ), D.semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ Φ.2⟩
  let v : ↥D.semigroup.toStronglyContinuousSemigroup.generator.domain :=
    ⟨(Ψ : Lp ℝ 2 μ), D.semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ Ψ.2⟩
  have huv : (⟨((Φ + Ψ : ↥D.generatorDomain) : Lp ℝ 2 μ),
      D.semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ (Φ + Ψ).2⟩ :
        ↥D.semigroup.toStronglyContinuousSemigroup.generator.domain) = u + v := Subtype.ext rfl
  rw [genApply_def, genApply_def, genApply_def, huv]
  exact D.semigroup.toStronglyContinuousSemigroup.generator.map_add u v

lemma StationaryItoDiffusion.genApply_smul
    (D : StationaryItoDiffusion μ ℱ W P) (c : ℝ) (Φ : ↥D.generatorDomain) :
    D.genApply (c • Φ) = c • D.genApply Φ := by
  let u : ↥D.semigroup.toStronglyContinuousSemigroup.generator.domain :=
    ⟨(Φ : Lp ℝ 2 μ), D.semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ Φ.2⟩
  have hcu : (⟨((c • Φ : ↥D.generatorDomain) : Lp ℝ 2 μ),
      D.semigroup.toStronglyContinuousSemigroup.generator_domain.symm ▸ (c • Φ).2⟩ :
        ↥D.semigroup.toStronglyContinuousSemigroup.generator.domain) = c • u := Subtype.ext rfl
  rw [genApply_def, genApply_def, hcu]
  exact D.semigroup.toStronglyContinuousSemigroup.generator.map_smul c u

lemma StationaryItoDiffusion.genApply_neg
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    D.genApply (-Φ) = -D.genApply Φ := by
  have h := D.genApply_smul (-1 : ℝ) Φ
  simpa using h

lemma StationaryItoDiffusion.genApply_sub
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.generatorDomain) :
    D.genApply (Φ - Ψ) = D.genApply Φ - D.genApply Ψ := by
  rw [sub_eq_add_neg, D.genApply_add, D.genApply_neg, sub_eq_add_neg]

/-- Domain $\mathcal{D}(\mathcal{L}^*) \subseteq L^2(\mu)$ of the $L^2(\mu)$-adjoint generator
$\mathcal{L}^*$. -/
abbrev StationaryItoDiffusion.adjointDomain
    (D : StationaryItoDiffusion μ ℱ W P) : Submodule ℝ (Lp ℝ 2 μ) :=
  D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.domain

/-- Action of the $L^2(\mu)$-adjoint generator $\mathcal{L}^*$ on
$\Psi \in \mathcal{D}(\mathcal{L}^*)$. -/
def StationaryItoDiffusion.adjGenApply
    (D : StationaryItoDiffusion μ ℱ W P) (Ψ : ↥D.adjointDomain) : Lp ℝ 2 μ :=
  D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator
    ⟨(Ψ : Lp ℝ 2 μ),
      D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator_domain.symm ▸ Ψ.2⟩

lemma StationaryItoDiffusion.adjGenApply_def
    (D : StationaryItoDiffusion μ ℱ W P) (Ψ : ↥D.adjointDomain) :
    D.adjGenApply Ψ = D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator
      ⟨(Ψ : Lp ℝ 2 μ),
        D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator_domain.symm ▸ Ψ.2⟩ := by
  rfl

lemma StationaryItoDiffusion.adjGenApply_add
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.adjointDomain) :
    D.adjGenApply (Φ + Ψ) = D.adjGenApply Φ + D.adjGenApply Ψ := by
  let u : ↥D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator.domain :=
    ⟨(Φ : Lp ℝ 2 μ),
      D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator_domain.symm ▸ Φ.2⟩
  let v : ↥D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator.domain :=
    ⟨(Ψ : Lp ℝ 2 μ),
      D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator_domain.symm ▸ Ψ.2⟩
  have huv : (⟨((Φ + Ψ : ↥D.adjointDomain) : Lp ℝ 2 μ),
      D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator_domain.symm ▸ (Φ + Ψ).2⟩ :
        ↥D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator.domain) = u + v :=
    Subtype.ext rfl
  rw [adjGenApply_def, adjGenApply_def, adjGenApply_def, huv]
  exact D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator.map_add u v

lemma StationaryItoDiffusion.adjGenApply_smul
    (D : StationaryItoDiffusion μ ℱ W P) (c : ℝ) (Ψ : ↥D.adjointDomain) :
    D.adjGenApply (c • Ψ) = c • D.adjGenApply Ψ := by
  let u : ↥D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator.domain :=
    ⟨(Ψ : Lp ℝ 2 μ),
      D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator_domain.symm ▸ Ψ.2⟩
  have hcu : (⟨((c • Ψ : ↥D.adjointDomain) : Lp ℝ 2 μ),
      D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator_domain.symm ▸ (c • Ψ).2⟩ :
        ↥D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator.domain) = c • u :=
    Subtype.ext rfl
  rw [adjGenApply_def, adjGenApply_def, hcu]
  exact D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator.map_smul c u

/-- Adjoint duality $\langle \mathcal{L}\Phi, \Psi \rangle_{L^2(\mu)} =
\langle \Phi, \mathcal{L}^*\Psi \rangle_{L^2(\mu)}$. -/
theorem StationaryItoDiffusion.inner_genApply_eq_inner_adjGenApply
    (D : StationaryItoDiffusion μ ℱ W P)
    (Φ : ↥D.generatorDomain) (Ψ : ↥D.adjointDomain) :
    ⟪D.genApply Φ, (Ψ : Lp ℝ 2 μ)⟫_ℝ = ⟪(Φ : Lp ℝ 2 μ), D.adjGenApply Ψ⟫_ℝ :=
  D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint_generator_inner Φ.2 Ψ.2

/-- The semigroup $e^{t\mathcal{L}}$ leaves $L^2_0(\mu)$ invariant. -/
theorem StationaryItoDiffusion.semigroup_mem_meanZeroLp
    (D : StationaryItoDiffusion μ ℱ W P) (t : ℝ≥0) {φ : Lp ℝ 2 μ}
    (hφ : φ ∈ meanZeroLp ℝ μ) : D.semigroup t φ ∈ meanZeroLp ℝ μ := by
  rw [mem_meanZeroLp_iff] at hφ ⊢
  rw [D.integral_semigroup t φ, hφ]

/-- The $L^2(\mu)$-adjoint semigroup $e^{t\mathcal{L}^*}$ leaves $L^2_0(\mu)$ invariant. -/
theorem StationaryItoDiffusion.hilbertAdjoint_mem_meanZeroLp
    (D : StationaryItoDiffusion μ ℱ W P) (t : ℝ≥0) {φ : Lp ℝ 2 μ}
    (hφ : φ ∈ meanZeroLp ℝ μ) : D.semigroup.hilbertAdjoint t φ ∈ meanZeroLp ℝ μ := by
  rw [mem_meanZeroLp_iff] at hφ ⊢
  rw [← inner_constLpTwo_one, ContractionSemigroup.hilbertAdjoint_apply,
    ContinuousLinearMap.adjoint_inner_left, D.semigroup_const_one t, inner_constLpTwo_one, hφ]

/-- Restriction of $(e^{t\mathcal{L}})_{t \ge 0}$ to a contraction semigroup on $L^2_0(\mu)$. -/
def StationaryItoDiffusion.meanZeroSemigroup
    (D : StationaryItoDiffusion μ ℱ W P) : ContractionSemigroup (meanZeroLp ℝ μ) :=
  D.semigroup.restrict (meanZeroLp ℝ μ) (fun t _ hφ ↦ D.semigroup_mem_meanZeroLp t hφ)

lemma StationaryItoDiffusion.meanZeroSemigroup_def
    (D : StationaryItoDiffusion μ ℱ W P) :
    D.meanZeroSemigroup =
      D.semigroup.restrict (meanZeroLp ℝ μ) (fun t _ hφ ↦ D.semigroup_mem_meanZeroLp t hφ) := by
  rfl

@[simp]
lemma StationaryItoDiffusion.coe_meanZeroSemigroup_apply
    (D : StationaryItoDiffusion μ ℱ W P) (t : ℝ≥0) (φ : meanZeroLp ℝ μ) :
    ((D.meanZeroSemigroup t φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) = D.semigroup t φ :=
  D.semigroup.coe_restrict_apply (meanZeroLp ℝ μ) _ t φ

/-- Domain membership for the mean-zero restricted semigroup coincides with membership in
`D.generatorDomain`. -/
theorem StationaryItoDiffusion.mem_meanZeroSemigroup_domain_iff
    (D : StationaryItoDiffusion μ ℱ W P) (φ : meanZeroLp ℝ μ) :
    φ ∈ D.meanZeroSemigroup.toStronglyContinuousSemigroup.domain ↔
      (φ : Lp ℝ 2 μ) ∈ D.generatorDomain := by
  rw [meanZeroSemigroup_def, ContractionSemigroup.restrict_toStronglyContinuousSemigroup]
  exact D.semigroup.toStronglyContinuousSemigroup.mem_restrict_domain_iff
    (meanZeroLp ℝ μ) _ (isClosed_meanZeroLp ℝ μ) φ

/-- Action of the restricted mean-zero semigroup generator agrees with `D.genApply`. -/
theorem StationaryItoDiffusion.coe_meanZeroSemigroup_generator_apply
    (D : StationaryItoDiffusion μ ℱ W P)
    (φ : ↥D.meanZeroSemigroup.toStronglyContinuousSemigroup.generator.domain) :
    ((D.meanZeroSemigroup.toStronglyContinuousSemigroup.generator φ : meanZeroLp ℝ μ) :
      Lp ℝ 2 μ) =
      D.genApply ⟨((φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ),
        (D.mem_meanZeroSemigroup_domain_iff (φ : meanZeroLp ℝ μ)).mp
          (D.meanZeroSemigroup.toStronglyContinuousSemigroup.generator_domain ▸ φ.2)⟩ := by
  have hdomR : (φ : meanZeroLp ℝ μ) ∈ D.meanZeroSemigroup.toStronglyContinuousSemigroup.domain :=
    D.meanZeroSemigroup.toStronglyContinuousSemigroup.generator_domain ▸ φ.2
  have hdomX : ((φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) ∈ D.generatorDomain :=
    (D.mem_meanZeroSemigroup_domain_iff (φ : meanZeroLp ℝ μ)).mp hdomR
  symm
  rw [genApply_def]
  refine D.semigroup.toStronglyContinuousSemigroup.generator_eq_of_tendsto hdomX ?_
  have htend := ((meanZeroLp ℝ μ).subtypeL.continuous.tendsto _).comp
    (D.meanZeroSemigroup.toStronglyContinuousSemigroup.generator_tendsto
      ⟨(φ : meanZeroLp ℝ μ), hdomR⟩)
  refine htend.congr' (Eventually.of_forall fun t ↦ ?_)
  simp [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]

/-- Restriction of $(e^{t\mathcal{L}^*})_{t \ge 0}$ to a contraction semigroup on $L^2_0(\mu)$. -/
def StationaryItoDiffusion.meanZeroAdjointSemigroup
    (D : StationaryItoDiffusion μ ℱ W P) : ContractionSemigroup (meanZeroLp ℝ μ) :=
  D.semigroup.hilbertAdjoint.restrict (meanZeroLp ℝ μ)
    (fun t _ hφ ↦ D.hilbertAdjoint_mem_meanZeroLp t hφ)

lemma StationaryItoDiffusion.meanZeroAdjointSemigroup_def
    (D : StationaryItoDiffusion μ ℱ W P) :
    D.meanZeroAdjointSemigroup =
      D.semigroup.hilbertAdjoint.restrict (meanZeroLp ℝ μ)
        (fun t _ hφ ↦ D.hilbertAdjoint_mem_meanZeroLp t hφ) := by
  rfl

@[simp]
lemma StationaryItoDiffusion.coe_meanZeroAdjointSemigroup_apply
    (D : StationaryItoDiffusion μ ℱ W P) (t : ℝ≥0) (φ : meanZeroLp ℝ μ) :
    ((D.meanZeroAdjointSemigroup t φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) =
      D.semigroup.hilbertAdjoint t φ :=
  D.semigroup.hilbertAdjoint.coe_restrict_apply (meanZeroLp ℝ μ) _ t φ

/-- Domain membership for the mean-zero restricted adjoint semigroup coincides with membership in
`D.adjointDomain`. -/
theorem StationaryItoDiffusion.mem_meanZeroAdjointSemigroup_domain_iff
    (D : StationaryItoDiffusion μ ℱ W P) (φ : meanZeroLp ℝ μ) :
    φ ∈ D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.domain ↔
      (φ : Lp ℝ 2 μ) ∈ D.adjointDomain := by
  change φ ∈ D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.domain ↔
    (φ : Lp ℝ 2 μ) ∈ D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.domain
  rw [meanZeroAdjointSemigroup_def, ContractionSemigroup.restrict_toStronglyContinuousSemigroup,
    ← ContractionSemigroup.hilbertAdjoint_toStronglyContinuousSemigroup D.semigroup]
  exact D.semigroup.hilbertAdjoint.toStronglyContinuousSemigroup.mem_restrict_domain_iff
    (meanZeroLp ℝ μ) _ (isClosed_meanZeroLp ℝ μ) φ

/-- Action of the restricted mean-zero adjoint semigroup generator agrees with `D.adjGenApply`. -/
theorem StationaryItoDiffusion.coe_meanZeroAdjointSemigroup_generator_apply
    (D : StationaryItoDiffusion μ ℱ W P)
    (φ : ↥D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.generator.domain) :
    ((D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.generator φ : meanZeroLp ℝ μ) :
      Lp ℝ 2 μ) =
      D.adjGenApply ⟨((φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ),
        (D.mem_meanZeroAdjointSemigroup_domain_iff (φ : meanZeroLp ℝ μ)).mp
          (D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.generator_domain ▸ φ.2)⟩ := by
  have hdomR :
      (φ : meanZeroLp ℝ μ) ∈ D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.domain :=
    D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.generator_domain ▸ φ.2
  have hdomX : ((φ : meanZeroLp ℝ μ) : Lp ℝ 2 μ) ∈ D.adjointDomain :=
    (D.mem_meanZeroAdjointSemigroup_domain_iff (φ : meanZeroLp ℝ μ)).mp hdomR
  symm
  rw [adjGenApply_def]
  refine D.semigroup.toStronglyContinuousSemigroup.hilbertAdjoint.generator_eq_of_tendsto hdomX ?_
  have htend := ((meanZeroLp ℝ μ).subtypeL.continuous.tendsto _).comp
    (D.meanZeroAdjointSemigroup.toStronglyContinuousSemigroup.generator_tendsto
      ⟨(φ : meanZeroLp ℝ μ), hdomR⟩)
  refine htend.congr' (Eventually.of_forall fun t ↦ ?_)
  simp [StronglyContinuousSemigroup.realOperator_def,
    ContractionSemigroup.toStronglyContinuousSemigroup_apply]

/-- The constant function $\mathbf{1}$ belongs to $\mathcal{D}(\mathcal{L})$ and satisfies
$\mathcal{L}\mathbf{1} = 0$. -/
theorem StationaryItoDiffusion.constLpTwo_one_mem_generatorDomain
    (D : StationaryItoDiffusion μ ℱ W P) :
    constLpTwo μ 1 ∈ D.generatorDomain := by
  rw [StronglyContinuousSemigroup.mem_domain_iff_tendsto]
  refine ⟨0, ?_⟩
  have hzero : (fun t : ℝ ↦ (1 / t) •
      (D.semigroup.toStronglyContinuousSemigroup.realOperator t (constLpTwo μ 1) -
        constLpTwo μ 1)) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
    simp only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    rw [D.semigroup_const_one t.toNNReal, sub_self, smul_zero]; rfl
  exact tendsto_const_nhds.congr' hzero.symm

/-- The generator annihilates the constant function $\mathbf{1}$: $\mathcal{L}\mathbf{1} = 0$. -/
theorem StationaryItoDiffusion.genApply_constLpTwo_one
    (D : StationaryItoDiffusion μ ℱ W P) :
    D.genApply ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩ = 0 := by
  rw [genApply_def]
  apply D.semigroup.toStronglyContinuousSemigroup.generator_eq_of_tendsto
    D.constLpTwo_one_mem_generatorDomain
  have hzero : (fun t : ℝ ↦ (1 / t) •
      (D.semigroup.toStronglyContinuousSemigroup.realOperator t (constLpTwo μ 1) -
        constLpTwo μ 1)) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [self_mem_nhdsWithin] with t _
    simp only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    rw [D.semigroup_const_one t.toNNReal, sub_self, smul_zero]; rfl
  exact tendsto_const_nhds.congr' hzero.symm

/-- Every element $\mathcal{L}\Phi$ in the range of $\mathcal{L}$ has $\mu$-average $0$. -/
theorem StationaryItoDiffusion.integral_genApply_eq_zero
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    ∫ x, D.genApply Φ x ∂μ = 0 := by
  rw [← inner_constLpTwo_one]
  have htend := D.semigroup.toStronglyContinuousSemigroup.generator_tendsto Φ
  have hinner : Tendsto (fun t : ℝ ↦
      ⟪(1 / t) • (D.semigroup.toStronglyContinuousSemigroup.realOperator t (Φ : Lp ℝ 2 μ) -
        (Φ : Lp ℝ 2 μ)), constLpTwo μ 1⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪D.genApply Φ, constLpTwo μ 1⟫_ℝ) :=
    Filter.Tendsto.inner htend tendsto_const_nhds
  have hzero : (fun t : ℝ ↦
      ⟪(1 / t) • (D.semigroup.toStronglyContinuousSemigroup.realOperator t (Φ : Lp ℝ 2 μ) -
        (Φ : Lp ℝ 2 μ)), constLpTwo μ 1⟫_ℝ) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [inner_smul_left, inner_sub_left, inner_constLpTwo_one, inner_constLpTwo_one]
    simp only [StronglyContinuousSemigroup.realOperator_def,
      ContractionSemigroup.toStronglyContinuousSemigroup_apply]
    rw [D.integral_semigroup t.toNNReal, sub_self, mul_zero]; rfl
  exact tendsto_nhds_unique hinner (tendsto_const_nhds.congr' hzero.symm)

/-- Every generator image $\mathcal{L}\Phi$ belongs to $L^2_0(\mu)$. -/
theorem StationaryItoDiffusion.memLpZero_genApply
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    MemLpZero (D.genApply Φ : 𝒳 → ℝ) 2 μ :=
  ⟨Lp.memLp (D.genApply Φ), D.integral_genApply_eq_zero Φ⟩

/-- Every element $\mathcal{L}^*\Psi$ in the range of $\mathcal{L}^*$ has $\mu$-average $0$. -/
theorem StationaryItoDiffusion.integral_adjGenApply_eq_zero
    (D : StationaryItoDiffusion μ ℱ W P) (Ψ : ↥D.adjointDomain) :
    ∫ x, D.adjGenApply Ψ x ∂μ = 0 := by
  let oneDom : ↥D.generatorDomain := ⟨constLpTwo μ 1, D.constLpTwo_one_mem_generatorDomain⟩
  rw [← inner_constLpTwo_one, real_inner_comm,
    ← D.inner_genApply_eq_inner_adjGenApply oneDom Ψ,
    D.genApply_constLpTwo_one, inner_zero_left]

/-- Every adjoint generator image $\mathcal{L}^*\Psi$ belongs to $L^2_0(\mu)$. -/
theorem StationaryItoDiffusion.memLpZero_adjGenApply
    (D : StationaryItoDiffusion μ ℱ W P) (Ψ : ↥D.adjointDomain) :
    MemLpZero (D.adjGenApply Ψ : 𝒳 → ℝ) 2 μ :=
  ⟨Lp.memLp (D.adjGenApply Ψ), D.integral_adjGenApply_eq_zero Ψ⟩

/-- Pointwise carré du champ $\Gamma(\Phi, \Psi)(x) =
\frac{1}{2} \sum_{k \in \kappa} (D_\sigma \Phi)_k(x) (D_\sigma \Psi)_k(x)$. -/
def StationaryItoDiffusion.carreDuChamp
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.generatorDomain) (x : 𝒳) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : κ, D.diffGrad Φ k x * D.diffGrad Ψ k x

lemma StationaryItoDiffusion.carreDuChamp_def
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.generatorDomain) :
    D.carreDuChamp Φ Ψ = fun x ↦ (1 / 2 : ℝ) * ∑ k : κ, D.diffGrad Φ k x * D.diffGrad Ψ k x := by
  rfl

@[simp, grind =]
lemma StationaryItoDiffusion.carreDuChamp_apply
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.generatorDomain) (x : 𝒳) :
    D.carreDuChamp Φ Ψ x = (1 / 2 : ℝ) * ∑ k : κ, D.diffGrad Φ k x * D.diffGrad Ψ k x := by
  rfl

/-- Diagonal doubled carré du champ $\chi_\Phi(x) = 2\Gamma(\Phi, \Phi)(x) =
\sum_{k \in \kappa} ((D_\sigma \Phi)_k(x))^2$. -/
def StationaryItoDiffusion.chi
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) (x : 𝒳) : ℝ :=
  ∑ k : κ, (D.diffGrad Φ k x) ^ 2

lemma StationaryItoDiffusion.chi_def
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    D.chi Φ = fun x ↦ ∑ k : κ, (D.diffGrad Φ k x) ^ 2 := by
  rfl

@[simp, grind =]
lemma StationaryItoDiffusion.chi_apply
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) (x : 𝒳) :
    D.chi Φ x = ∑ k : κ, (D.diffGrad Φ k x) ^ 2 := by
  rfl

lemma StationaryItoDiffusion.chi_eq_two_mul_carreDuChamp
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) (x : 𝒳) :
    D.chi Φ x = 2 * D.carreDuChamp Φ Φ x := by
  simp only [chi_apply, carreDuChamp_apply, ← sq]; ring

lemma StationaryItoDiffusion.chi_nonneg
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) (x : 𝒳) :
    0 ≤ D.chi Φ x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma StationaryItoDiffusion.measurable_chi
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    Measurable (D.chi Φ) := by
  rw [chi_def]
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (Lp.stronglyMeasurable (D.diffGrad Φ k)).measurable.pow_const 2

lemma StationaryItoDiffusion.integrable_chi
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    Integrable (D.chi Φ) μ :=
  integrable_finsetSum Finset.univ fun k _ ↦ (Lp.memLp (D.diffGrad Φ k)).integrable_sq

/-- Pointwise parallelogram bound $\chi_{\Phi \pm \Psi} \le 2\chi_\Phi + 2\chi_\Psi$ a.e. under
$\mu$, yielding stability of $\chi_\Phi \in L^p(\mu)$ under sums and differences. -/
theorem StationaryItoDiffusion.memLp_chi_sub
    (D : StationaryItoDiffusion μ ℱ W P) {Φ Ψ : ↥D.generatorDomain} {p : ℝ≥0∞}
    (hΦ : MemLp (D.chi Φ) p μ) (hΨ : MemLp (D.chi Ψ) p μ) :
    MemLp (D.chi (Φ - Ψ)) p μ := by
  refine MemLp.mono' ((hΦ.const_mul 2).add (hΨ.const_mul 2))
    (D.measurable_chi (Φ - Ψ)).aestronglyMeasurable ?_
  have hsub (k : κ) : (D.diffGrad (Φ - Ψ) k : 𝒳 → ℝ) =ᵐ[μ]
      fun x ↦ D.diffGrad Φ k x - D.diffGrad Ψ k x := by
    rw [map_sub, Pi.sub_apply]
    exact Lp.coeFn_sub _ _
  filter_upwards [ae_all_iff.mpr hsub] with x hx
  rw [Real.norm_of_nonneg (D.chi_nonneg (Φ - Ψ) x), chi_apply, Pi.add_apply]
  have hpt : ∑ k : κ, (D.diffGrad (Φ - Ψ) k x) ^ 2 ≤
      2 * (∑ k : κ, (D.diffGrad Φ k x) ^ 2) + 2 * (∑ k : κ, (D.diffGrad Ψ k x) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [hx k]
    nlinarith [sq_nonneg (D.diffGrad Φ k x + D.diffGrad Ψ k x)]
  simpa [chi_apply] using hpt

/-- Dirichlet energy $\mathcal{E}(\Phi, \Psi) =
\int_{\mathcal{X}} \Gamma(\Phi, \Psi)\,\mathrm{d}\mu$. -/
def StationaryItoDiffusion.dirichletEnergy
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.generatorDomain) : ℝ :=
  ∫ x, D.carreDuChamp Φ Ψ x ∂μ

lemma StationaryItoDiffusion.dirichletEnergy_def
    (D : StationaryItoDiffusion μ ℱ W P) (Φ Ψ : ↥D.generatorDomain) :
    D.dirichletEnergy Φ Ψ = ∫ x, D.carreDuChamp Φ Ψ x ∂μ := by
  rfl

/-- Integrated doubled Dirichlet energy $\overline{\chi}_\Phi = \int_{\mathcal{X}} \chi_\Phi\,
\mathrm{d}\mu = 2\mathcal{E}(\Phi, \Phi)$. -/
def StationaryItoDiffusion.chiBar
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) : ℝ :=
  ∫ x, D.chi Φ x ∂μ

lemma StationaryItoDiffusion.chiBar_def
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    D.chiBar Φ = ∫ x, D.chi Φ x ∂μ := by
  rfl

/-- Dirichlet energy identity $\overline{\chi}_\Phi = 2\langle \Phi, -\mathcal{L}\Phi\rangle$. -/
theorem StationaryItoDiffusion.chiBar_eq_two_mul_inner
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    D.chiBar Φ = 2 * ⟪(Φ : Lp ℝ 2 μ), -D.genApply Φ⟫_ℝ :=
  D.integral_chi_eq Φ

/-- Nonnegativity of the integrated doubled Dirichlet energy $\overline{\chi}_\Phi \ge 0$. -/
theorem StationaryItoDiffusion.chiBar_nonneg
    (D : StationaryItoDiffusion μ ℱ W P) (Φ : ↥D.generatorDomain) :
    0 ≤ D.chiBar Φ :=
  integral_nonneg fun x ↦ D.chi_nonneg Φ x

/-- Euclidean SDE bridge: for $F, G \in C^2(\iota \to \mathbb{R})$ and diffusion matrix
$\sigma : (\iota \to \mathbb{R}) \to \mathrm{Matrix}\,\iota\,\kappa\,\mathbb{R}$,
the algebraic carré du champ of $\mathcal{L} = b^\mathsf{T}\nabla +
\frac{1}{2}\sigma\sigma^\mathsf{T} : \nabla^2$ equals
$\frac{1}{2}\nabla F^\mathsf{T}\sigma\sigma^\mathsf{T}\nabla G$. -/
theorem bilinearCarreDuChamp_sdeGenerator_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : (ι → ℝ) → ι → ℝ) (σ : (ι → ℝ) → Matrix ι κ ℝ)
    {F G : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) (x : ι → ℝ) :
    bilinearCarreDuChamp
        (multivariateDiffusionGenerator b (fun y ↦ σ y * (σ y).transpose)) F G x =
      (1 / 2 : ℝ) * ∑ k : κ,
        (∑ i : ι, coordPartial i F x * σ x i k) *
          (∑ j : ι, coordPartial j G x * σ x j k) := by
  rw [bilinearCarreDuChamp_multivariateDiffusionGenerator b _ hF hG x]
  have hsymm (i j : ι) :
      (σ x * (σ x).transpose) i j + (σ x * (σ x).transpose) j i =
        2 * ∑ k : κ, σ x i k * σ x j k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [← Finset.sum_add_distrib]
    have hcomm : ∀ k : κ, σ x i k * σ x j k + σ x j k * σ x i k =
        2 * (σ x i k * σ x j k) := fun k ↦ by ring
    simp_rw [hcomm, ← Finset.mul_sum]
  simp_rw [hsymm]
  have hsum :
      (∑ i : ι, ∑ j : ι, (2 * ∑ k : κ, σ x i k * σ x j k) *
        coordPartial i F x * coordPartial j G x) =
      2 * ∑ k : κ, (∑ i : ι, coordPartial i F x * σ x i k) *
        (∑ j : ι, coordPartial j G x * σ x j k) := by
    calc (∑ i : ι, ∑ j : ι, (2 * ∑ k : κ, σ x i k * σ x j k) *
            coordPartial i F x * coordPartial j G x)
        = ∑ i : ι, ∑ j : ι, ∑ k : κ,
            2 * (coordPartial i F x * σ x i k) * (coordPartial j G x * σ x j k) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : ι, ∑ k : κ, ∑ j : ι,
            2 * (coordPartial i F x * σ x i k) * (coordPartial j G x * σ x j k) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      _ = ∑ k : κ, ∑ i : ι, ∑ j : ι,
            2 * (coordPartial i F x * σ x i k) * (coordPartial j G x * σ x j k) :=
          Finset.sum_comm
      _ = 2 * ∑ k : κ, (∑ i : ι, coordPartial i F x * σ x i k) *
            (∑ j : ι, coordPartial j G x * σ x j k) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith [hsum]

/-! ### 3. Stationary trajectory lifting and Markov correlation inner products -/

omit [IsProbabilityMeasure μ] in
/-- Pullback of a $\mu$-almost-everywhere equality along a random variable with law $\mu$. -/
theorem ae_eq_comp_of_hasLaw {Ω₀ β : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    {X : Ω₀ → 𝒳} (hX : HasLaw X μ P₀) {f g : 𝒳 → β} (hfg : f =ᵐ[μ] g) :
    (fun ω ↦ f (X ω)) =ᵐ[P₀] fun ω ↦ g (X ω) := by
  apply ae_of_ae_map (p := fun y ↦ f y = g y) hX.aemeasurable
  rwa [hX.map_eq]

/-- Pullback of a $\mu$-almost-everywhere equality along the stationary trajectory at time $t$. -/
theorem StationaryItoDiffusion.ae_eq_traj_of_ae_eq
    (D : StationaryItoDiffusion μ ℱ W P) (t : ℝ≥0) {β : Type*} {f g : 𝒳 → β}
    (hfg : f =ᵐ[μ] g) :
    (fun ω ↦ f (D.traj t ω)) =ᵐ[P] fun ω ↦ g (D.traj t ω) :=
  ae_eq_comp_of_hasLaw (D.hasLaw_traj t) hfg

/-- Tonelli null-set lifting along `D.traj`: if $f = g$ $\mu$-a.e., then for $\mathbf{P}$-a.e.
$\omega$, $f(X_{t_+}(\omega)) = g(X_{t_+}(\omega))$ holds for Lebesgue-a.e. $t \in \mathbb{R}$
(without requiring measurability of $f$ or $g$). -/
theorem StationaryItoDiffusion.ae_ae_traj_eq_of_ae_eq
    (D : StationaryItoDiffusion μ ℱ W P) {β : Type*} {f g : 𝒳 → β}
    (hfg : f =ᵐ[μ] g) :
    ∀ᵐ ω ∂P, ∀ᵐ t : ℝ ∂volume, f (D.traj t.toNNReal ω) = g (D.traj t.toNNReal ω) := by
  have := D.isProbabilityMeasure
  let N : Set 𝒳 := toMeasurable μ {x | f x ≠ g x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable μ _
  have hN_zero : μ N = 0 := by
    rw [measure_toMeasurable]
    exact hfg
  have hsub : {x | f x ≠ g x} ⊆ N := subset_toMeasurable μ _
  let ψ : Ω × ℝ → 𝒳 := fun p ↦ D.traj p.2.toNNReal p.1
  have hψ_meas : Measurable ψ :=
    D.measurable_uncurry_traj.comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hB_meas : MeasurableSet (ψ ⁻¹' N) := hN_meas.preimage hψ_meas
  have hprod_zero : (P.prod volume) (ψ ⁻¹' N) = 0 := by
    rw [Measure.prod_apply_symm hB_meas]
    have hsec (t : ℝ) : P ((fun ω ↦ (ω, t)) ⁻¹' (ψ ⁻¹' N)) = 0 := by
      have hpre : (fun ω ↦ (ω, t)) ⁻¹' (ψ ⁻¹' N) = D.traj t.toNNReal ⁻¹' N := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable (D.hasLaw_traj t.toNNReal).aemeasurable hN_meas,
        (D.hasLaw_traj t.toNNReal).map_eq, hN_zero]
    simp [hsec]
  have hae : ∀ᵐ p : Ω × ℝ ∂(P.prod volume), p ∉ ψ ⁻¹' N :=
    compl_mem_ae_iff.mpr hprod_zero
  rw [Measure.ae_prod_iff_ae_ae hB_meas.compl] at hae
  filter_upwards [hae] with ω hω
  filter_upwards [hω] with t ht
  by_contra hne
  exact ht (hsub hne)

/-- Stationary two-time correlation identity: for $0 \le s \le t$ and $f, g \in L^2(\mu)$,
$\mathbf{E}[f(X_s) g(X_t)] = \langle f, e^{(t-s)\mathcal{L}} g \rangle_{L^2(\mu)}$. -/
theorem StationaryItoDiffusion.integral_traj_mul_eq_inner_semigroup
    (D : StationaryItoDiffusion μ ℱ W P) {s t : ℝ≥0} (hst : s ≤ t)
    {f g : 𝒳 → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ ω, f (D.traj s ω) * g (D.traj t ω) ∂P =
      ⟪hf.toLp f, D.semigroup (t - s) (hg.toLp g)⟫_ℝ := by
  have := D.isProbabilityMeasure
  let f' : 𝒳 → ℝ := (hf.toLp f : 𝒳 → ℝ)
  have hf'_meas : Measurable f' := (Lp.stronglyMeasurable _).measurable
  have hf_ae : (fun ω ↦ f (D.traj s ω)) =ᵐ[P] fun ω ↦ f' (D.traj s ω) :=
    D.ae_eq_traj_of_ae_eq s hf.coeFn_toLp.symm
  have hmul_ae : (fun ω ↦ f (D.traj s ω) * g (D.traj t ω)) =ᵐ[P]
      fun ω ↦ f' (D.traj s ω) * g (D.traj t ω) := by
    filter_upwards [hf_ae] with ω hω; rw [hω]
  rw [integral_congr_ae hmul_ae]
  have hf_memP : MemLp (fun ω ↦ f' (D.traj s ω)) 2 P :=
    (D.hasLaw_traj s).memLp_comp (Lp.memLp (hf.toLp f))
  have hg_memP : MemLp (fun ω ↦ g (D.traj t ω)) 2 P :=
    (D.hasLaw_traj t).memLp_comp hg
  have hint_prod : Integrable (fun ω ↦ f' (D.traj s ω) * g (D.traj t ω)) P :=
    hf_memP.integrable_mul hg_memP
  have hf_meas_Fs : StronglyMeasurable[ℱ s] (fun ω ↦ f' (D.traj s ω)) :=
    (hf'_meas.comp (D.adapted_traj s)).stronglyMeasurable
  rw [← integral_condExp (ℱ.le s)]
  have hpull : P[fun ω ↦ f' (D.traj s ω) * g (D.traj t ω) | ℱ s] =ᵐ[P]
      fun ω ↦ f' (D.traj s ω) * P[fun ω' ↦ g (D.traj t ω') | ℱ s] ω :=
    condExp_mul_of_stronglyMeasurable_left hf_meas_Fs hint_prod (hg_memP.integrable one_le_two)
  have hcond : (fun ω ↦ f' (D.traj s ω) * P[fun ω' ↦ g (D.traj t ω') | ℱ s] ω) =ᵐ[P]
      fun ω ↦ f' (D.traj s ω) * (D.semigroup (t - s) (hg.toLp g)) (D.traj s ω) := by
    filter_upwards [D.condExp_traj hst g hg] with ω hω
    rw [hω]
  rw [integral_congr_ae (hpull.trans hcond)]
  have hcomp_meas : AEStronglyMeasurable
      (fun x ↦ f' x * (D.semigroup (t - s) (hg.toLp g)) x) μ :=
    ((Lp.memLp (hf.toLp f)).integrable_mul (Lp.memLp _)).1
  have hlaw_int := (D.hasLaw_traj s).integral_comp hcomp_meas
  rw [L2.inner_def]
  exact hlaw_int.trans (integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _))

end StationaryDiffusion

end Papers.arxiv_2410_00278

end
end
