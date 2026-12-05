module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ingvar Ziemann, "A Vector Bernstein
   Inequality for Self-Normalized Martingales", arXiv:2412.20949 (v1, 2024-12-30),
   https://arxiv.org/abs/2412.20949v1. Original paper copyright (c) 2024 Ingvar Ziemann, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2412_20949.Defs
import Mathlib.Probability.Martingale.OptionalStopping
import TauCeti.Analysis.SpecialFunctions.Exp.QuadraticBound

/-!
# Bernstein Exponential Supermartingale and Stopped MGF Bound

This file formalizes the bounded vector martingale difference condition, the scalar and conditional
Bernstein moment inequalities, the tilted Bernstein exponential supermartingale, and the stopped
moment-generating function bound via optional stopping and Fatou's lemma in Lean with standard
axioms for arXiv:2412.20949v1.

## Main declarations

* `Papers.arxiv_2412_20949.IsBoundedMartingaleProcess`: the bounded vector martingale difference
  hypothesis $|W_k| \le B_W$ and $X_k X_k^\top \preceq B_X^2$ with predictable covariates $X_k$ and
  centered adapted noise $W_k$.
* `Papers.arxiv_2412_20949.exp_le_one_add_add_div_two_mul_one_sub`: deterministic scalar
  Bernstein exponential upper bound $\exp(u) \le 1 + u + u^2 / (2(1 - c))$ for $|u| \le c < 1$.
* `Papers.arxiv_2412_20949.abs_inner_mul_le_mahalanobisNorm`: deterministic Mahalanobis bound
  $|\langle \lambda, x\rangle| B_W \le \|\lambda\|_{B_W^2 B_X^2}$ under $x x^\top \preceq B_X^2$.
* `Papers.arxiv_2412_20949.condExp_exp_inner_mul_ae_le`,
  `Papers.arxiv_2412_20949.condExp_exp_inner_mul_ae_le_tilted`: conditional Bernstein moment
  inequalities given $\mathcal{F}_{k-1}$.
* `Papers.arxiv_2412_20949.bernsteinExpProcess`: the tilted Bernstein exponential process
  $M_t(\lambda) = \exp(\langle \lambda, S_t\rangle - \sigma_{\mathrm{var},\varepsilon}^2
  \|\lambda\|_{V_t}^2 / 2)$.
* `Papers.arxiv_2412_20949.supermartingale_bernsteinExpProcess`,
  `Papers.arxiv_2412_20949.integral_bernsteinExpProcess_le_one`: supermartingale property and
  unit expectation bound $\mathbb{E}[M_t(\lambda)] \le 1$ on the ellipsoid
  $\|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2$.
* `Papers.arxiv_2412_20949.stopped_bernstein_mgf_le_one`: integrability and unit MGF bound
  $\mathbb{E}[M_\tau(\lambda)] \le 1$ at any almost surely finite stopping time $\tau$, together
  with bounded and $\mathbb{N}$-valued specializations and joint measurability helpers for
  `pacBayes_deviation_event`.

## Source correspondence

* Boundedness assumptions $|W_k| \le B_W$ and $X_k X_k^\top \preceq B_X^2$: Section 1.1,
  equation `\label{eq:boundedness}`.
* Conditional Bernstein moment bounds and exponential supermartingale MGF inequality at stopping
  times: Section 3, Lemma 2.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Matrix Filter Set
open scoped MatrixOrder RealInnerProductSpace ENNReal

namespace Papers.arxiv_2412_20949

/-! ### Bounded vector martingale difference processes -/

section BoundedProcess

/-- Bounded vector martingale difference process: $B_W > 0$, $B_X \succ 0$, and for every $k \ge 1$
the covariate $X_k$ is $\mathcal{F}_{k-1}$-strongly measurable while the scalar noise $W_k$ is
$\mathcal{F}_k$-strongly measurable, satisfies $\mathbb{E}[W_k \mid \mathcal{F}_{k-1}] = 0$ almost
surely, $|W_k| \le B_W$ almost surely, and $X_k X_k^\top \preceq B_X^2$ almost surely. -/
def IsBoundedMartingaleProcess {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (B_W : ℝ) (B_X : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  0 < B_W ∧ B_X.PosDef ∧
  (∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) ∧
  (∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) ∧
  (∀ k ≥ 1, μ[W k | ℱ (k - 1)] =ᵐ[μ] 0) ∧
  (∀ k ≥ 1, ∀ᵐ ω ∂μ, |W k ω| ≤ B_W) ∧
  (∀ k ≥ 1, ∀ᵐ ω ∂μ, vecOuter (X k ω) ≤ B_X ^ 2)

lemma isBoundedMartingaleProcess_def {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (B_W : ℝ) (B_X : Matrix (Fin d) (Fin d) ℝ) :
    IsBoundedMartingaleProcess ℱ μ X W B_W B_X =
      (0 < B_W ∧ B_X.PosDef ∧
        (∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) ∧
        (∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) ∧
        (∀ k ≥ 1, μ[W k | ℱ (k - 1)] =ᵐ[μ] 0) ∧
        (∀ k ≥ 1, ∀ᵐ ω ∂μ, |W k ω| ≤ B_W) ∧
        (∀ k ≥ 1, ∀ᵐ ω ∂μ, vecOuter (X k ω) ≤ B_X ^ 2)) :=
  rfl

lemma isBoundedMartingaleProcess_iff {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ} :
    IsBoundedMartingaleProcess ℱ μ X W B_W B_X ↔
      0 < B_W ∧ B_X.PosDef ∧
        (∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k)) ∧
        (∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) ∧
        (∀ k ≥ 1, μ[W k | ℱ (k - 1)] =ᵐ[μ] 0) ∧
        (∀ k ≥ 1, ∀ᵐ ω ∂μ, |W k ω| ≤ B_W) ∧
        (∀ k ≥ 1, ∀ᵐ ω ∂μ, vecOuter (X k ω) ≤ B_X ^ 2) :=
  Iff.rfl

namespace IsBoundedMartingaleProcess

section Projections

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
  {ℱ : Filtration ℕ m0} {μ : Measure Ω}
  {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
  {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}

lemma B_W_pos (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) : 0 < B_W := h.1

lemma B_W_nonneg (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) : 0 ≤ B_W := h.1.le

lemma posDef_B_X (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) : B_X.PosDef := h.2.1

lemma stronglyMeasurable_X (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) :
    ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k) := h.2.2.1

lemma stronglyMeasurable_W (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) :
    ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k) := h.2.2.2.1

lemma condExp_W (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) :
    ∀ k ≥ 1, μ[W k | ℱ (k - 1)] =ᵐ[μ] 0 := h.2.2.2.2.1

lemma ae_abs_W_le (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) :
    ∀ k ≥ 1, ∀ᵐ ω ∂μ, |W k ω| ≤ B_W := h.2.2.2.2.2.1

lemma ae_vecOuter_X_le (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) :
    ∀ k ≥ 1, ∀ᵐ ω ∂μ, vecOuter (X k ω) ≤ B_X ^ 2 := h.2.2.2.2.2.2

lemma stronglyMeasurable_X_ambient (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {k : ℕ} (hk : 1 ≤ k) : StronglyMeasurable (X k) :=
  (h.stronglyMeasurable_X k hk).mono (ℱ.le (k - 1))

lemma stronglyMeasurable_W_ambient (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {k : ℕ} (hk : 1 ≤ k) : StronglyMeasurable (W k) :=
  (h.stronglyMeasurable_W k hk).mono (ℱ.le k)

lemma stronglyAdapted_martingaleSum (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) :
    StronglyAdapted ℱ (martingaleSum X W) :=
  Papers.arxiv_2412_20949.stronglyAdapted_martingaleSum h.stronglyMeasurable_X
    h.stronglyMeasurable_W

lemma stronglyAdapted_designCov (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) :
    StronglyAdapted ℱ (designCov X) :=
  Papers.arxiv_2412_20949.stronglyAdapted_designCov h.stronglyMeasurable_X

/-- Under `IsBoundedMartingaleProcess` on a probability space, each covariate $X_k$ ($k \ge 1$) is
square-integrable. -/
theorem memLp_X [IsProbabilityMeasure μ] (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {k : ℕ} (hk : 1 ≤ k) : MemLp (X k) 2 μ :=
  memLp_two_of_vecOuter_ae_le_sq h.posDef_B_X (h.stronglyMeasurable_X_ambient hk)
    (h.ae_vecOuter_X_le k hk)

/-- Under `IsBoundedMartingaleProcess` on a probability space, each noise variable $W_k$ ($k \ge 1$)
is square-integrable. -/
theorem memLp_W [IsProbabilityMeasure μ] (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {k : ℕ} (hk : 1 ≤ k) : MemLp (W k) 2 μ :=
  memLp_two_of_ae_abs_le (h.stronglyMeasurable_W_ambient hk) (h.ae_abs_W_le k hk)

/-- Under `IsBoundedMartingaleProcess` on a probability space, each noise variable $W_k$ ($k \ge 1$)
is integrable. -/
theorem integrable_W [IsProbabilityMeasure μ] (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {k : ℕ} (hk : 1 ≤ k) : Integrable (W k) μ :=
  (h.memLp_W hk).integrable one_le_two

/-- Under `IsBoundedMartingaleProcess` on a probability space, each squared noise $W_k^2$
($k \ge 1$) is integrable. -/
theorem integrable_sq_W [IsProbabilityMeasure μ] (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {k : ℕ} (hk : 1 ≤ k) : Integrable (fun ω ↦ (W k ω) ^ 2) μ :=
  (h.memLp_W hk).integrable_sq

/-- Under `IsBoundedMartingaleProcess` on a finite measure space, the conditional variance supremum
satisfies $\sigma_{\mathrm{var}}^2 \le B_W^2$. -/
theorem condVarSup_le_sq [IsFiniteMeasure μ] (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X) :
    condVarSup ℱ μ W ≤ B_W ^ 2 :=
  condVarSup_le_sq_of_ae_abs_le h.B_W_nonneg h.ae_abs_W_le

/-- Under `IsBoundedMartingaleProcess` on a finite measure space, every conditional second moment
$\mathbb{E}[W_k^2 \mid \mathcal{F}_{k-1}]$ ($k \ge 1$) is almost surely bounded by
$\sigma_{\mathrm{var}}^2$. -/
theorem condExp_sq_ae_le [IsFiniteMeasure μ] (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] ≤ᵐ[μ] fun _ ↦ condVarSup ℱ μ W :=
  condExp_sq_ae_le_condVarSup_of_ae_abs_le h.B_W_nonneg h.ae_abs_W_le k hk

end Projections

end IsBoundedMartingaleProcess

/-- The zero process satisfies `IsBoundedMartingaleProcess` in every dimension $d \in \mathbb{N}$
with $B_W = 1$ and $B_X = I_d$. -/
theorem isBoundedMartingaleProcess_zero {Ω : Type*} {m0 : MeasurableSpace Ω}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω) (d : ℕ) :
    IsBoundedMartingaleProcess ℱ μ (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (fun _ _ ↦ 0)
      1 (1 : Matrix (Fin d) (Fin d) ℝ) := by
  refine ⟨zero_lt_one, PosDef.one, fun _ _ ↦ stronglyMeasurable_const,
    fun _ _ ↦ stronglyMeasurable_const, fun k _ ↦ ?_,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ by simp,
    fun _ _ ↦ Eventually.of_forall fun _ ↦ ?_⟩
  · change μ[(0 : Ω → ℝ) | ℱ (k - 1)] =ᵐ[μ] 0
    rw [condExp_zero]
  · rw [vecOuter_zero, one_pow]
    exact Matrix.le_iff.mpr (by simpa using PosDef.one.posSemidef)

end BoundedProcess

/-! ### Deterministic and conditional Bernstein moment inequalities -/

section BernsteinMoment

/-- Deterministic scalar Bernstein exponential inequality: for $|u| \le c$ and $c < 1$,
$\exp(u) \le 1 + u + \frac{u^2}{2(1 - c)}$. -/
theorem exp_le_one_add_add_div_two_mul_one_sub {u c : ℝ} (huc : |u| ≤ c) (hc : c < 1) :
    Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - c)) := by
  have hc0 : 0 ≤ c := (abs_nonneg u).trans huc
  have h1 : Real.exp u ≤ 1 + u + u ^ 2 / (2 * (1 - c / 3)) :=
    Real.exp_le_one_add_add_sq_div_of_le ((le_abs_self u).trans huc) hc0 (by linarith)
  refine h1.trans ?_
  gcongr
  linarith

/-- Under $x x^\top \preceq B_X^2$, the squared scaled inner product satisfies
$(|\langle \lambda, x\rangle| B_W)^2 \le \|\lambda\|_{B_W^2 B_X^2}^2$. -/
theorem sq_abs_inner_mul_le_mahalanobisSq {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {B_X : Matrix (Fin d) (Fin d) ℝ} (hx : vecOuter x ≤ B_X ^ 2)
    (B_W : ℝ) (lam : EuclideanSpace ℝ (Fin d)) :
    (|⟪lam, x⟫| * B_W) ^ 2 ≤ mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam := by
  have hmono : mahalanobisSq (vecOuter x) lam ≤ mahalanobisSq (B_X ^ 2) lam :=
    mahalanobisSq_mono hx lam
  rw [mahalanobisSq_vecOuter] at hmono
  calc (|⟪lam, x⟫| * B_W) ^ 2 = B_W ^ 2 * ⟪lam, x⟫ ^ 2 := by rw [mul_pow, sq_abs, mul_comm]
    _ ≤ B_W ^ 2 * mahalanobisSq (B_X ^ 2) lam :=
        mul_le_mul_of_nonneg_left hmono (sq_nonneg B_W)
    _ = mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam := (mahalanobisSq_smul_left _ _ _).symm

/-- Under $x x^\top \preceq B_X^2$, $|\langle \lambda, x\rangle| B_W \le
\|\lambda\|_{B_W^2 B_X^2}$. -/
theorem abs_inner_mul_le_mahalanobisNorm {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    {B_X : Matrix (Fin d) (Fin d) ℝ} (hx : vecOuter x ≤ B_X ^ 2)
    (B_W : ℝ) (lam : EuclideanSpace ℝ (Fin d)) :
    |⟪lam, x⟫| * B_W ≤ mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam := by
  rw [mahalanobisNorm_def]
  exact Real.le_sqrt_of_sq_le (sq_abs_inner_mul_le_mahalanobisSq hx B_W lam)

/-- Under $x x^\top \preceq B_X^2$ and $|w| \le B_W$,
$|\langle \lambda, x\rangle w| \le |\langle \lambda, x\rangle| B_W \le
\|\lambda\|_{B_W^2 B_X^2}$. -/
lemma abs_inner_mul_noise_le {d : ℕ} {x lam : EuclideanSpace ℝ (Fin d)}
    {B_X : Matrix (Fin d) (Fin d) ℝ} {w B_W : ℝ}
    (hx : vecOuter x ≤ B_X ^ 2) (hw : |w| ≤ B_W) :
    |⟪lam, x⟫ * w| ≤ |⟪lam, x⟫| * B_W ∧
      |⟪lam, x⟫| * B_W ≤ mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam :=
  ⟨by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _),
    abs_inner_mul_le_mahalanobisNorm hx B_W lam⟩

private lemma stronglyMeasurable_inner_X {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ m0} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (lam : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ ⟪lam, X k ω⟫) :=
  (continuous_const.inner continuous_id).comp_stronglyMeasurable (hX k hk)

/-- Under `IsBoundedMartingaleProcess` on a probability space, the single-step exponential
$\exp(\langle \lambda, X_k\rangle W_k)$ is integrable for every $k \ge 1$ and every
$\lambda \in \mathbb{R}^d$. -/
theorem IsBoundedMartingaleProcess.integrable_exp_inner_mul {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    (lam : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : 1 ≤ k) :
    Integrable (fun ω ↦ Real.exp (⟪lam, X k ω⟫ * W k ω)) μ := by
  have hmeas : StronglyMeasurable (fun ω ↦ Real.exp (⟪lam, X k ω⟫ * W k ω)) :=
    Real.continuous_exp.comp_stronglyMeasurable
      (((stronglyMeasurable_inner_X h.stronglyMeasurable_X lam hk).mono
        (ℱ.le (k - 1))).mul (h.stronglyMeasurable_W_ambient hk))
  refine Integrable.of_bound hmeas.aestronglyMeasurable
    (Real.exp (mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam)) ?_
  filter_upwards [h.ae_vecOuter_X_le k hk, h.ae_abs_W_le k hk] with ω hx hw
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  have hb := abs_inner_mul_noise_le (lam := lam) hx hw
  exact (le_abs_self _).trans (hb.1.trans hb.2)

/-- Conditional Bernstein moment inequality: under `IsBoundedMartingaleProcess` on a probability
space, if $\|\lambda\|_{B_W^2 B_X^2}^2 < 1$, then for every $k \ge 1$, almost surely
$\mathbb{E}[\exp(\langle \lambda, X_k\rangle W_k) \mid \mathcal{F}_{k-1}] \le
\exp\left(\frac{\|\lambda\|_{X_k X_k^\top}^2 \sigma_{\mathrm{var}}^2}{2(1 -
|\langle \lambda, X_k\rangle| B_W)}\right)$. -/
theorem condExp_exp_inner_mul_ae_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam < 1)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[fun ω ↦ Real.exp (⟪lam, X k ω⟫ * W k ω) | ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ Real.exp (mahalanobisSq (vecOuter (X k ω)) lam * condVarSup ℱ μ W /
        (2 * (1 - |⟪lam, X k ω⟫| * B_W))) := by
  let r : ℝ := mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam
  have hr_lt_one : r < 1 := by
    dsimp [r]
    rw [mahalanobisNorm_def, ← Real.sqrt_one]
    refine Real.sqrt_lt_sqrt ?_ hlam
    rw [mahalanobisSq_smul_left]
    exact mul_nonneg (sq_nonneg B_W) (mahalanobisSq_nonneg (h.posDef_B_X.posSemidef.pow 2) lam)
  let α : Ω → ℝ := fun ω ↦ ⟪lam, X k ω⟫
  let β : Ω → ℝ := fun ω ↦ α ω ^ 2 / (2 * (1 - |α ω| * B_W))
  have hα_sm : StronglyMeasurable[ℱ (k - 1)] α :=
    stronglyMeasurable_inner_X h.stronglyMeasurable_X lam hk
  have hβ_sm : StronglyMeasurable[ℱ (k - 1)] β := by
    have hf_meas : Measurable (fun x : ℝ ↦ x ^ 2 / (2 * (1 - |x| * B_W))) :=
      (continuous_pow 2).measurable.div
        (measurable_const.mul
          (measurable_const.sub (continuous_abs.mul continuous_const).measurable))
    exact (hf_meas.comp hα_sm.measurable).stronglyMeasurable
  have hα_amb : StronglyMeasurable α := hα_sm.mono (ℱ.le (k - 1))
  have hβ_amb : StronglyMeasurable β := hβ_sm.mono (ℱ.le (k - 1))
  have hαW_int : Integrable (α * W k) μ := by
    refine Integrable.of_bound (hα_amb.mul (h.stronglyMeasurable_W_ambient hk)).aestronglyMeasurable
      r ?_
    filter_upwards [h.ae_vecOuter_X_le k hk, h.ae_abs_W_le k hk] with ω hx hw
    rw [Pi.mul_apply, Real.norm_eq_abs]
    have hb := abs_inner_mul_noise_le (lam := lam) hx hw
    exact hb.1.trans hb.2
  have hβ_bdd : ∀ᵐ ω ∂μ, 0 ≤ β ω ∧ β ω ≤ mahalanobisSq (B_X ^ 2) lam / (2 * (1 - r)) := by
    filter_upwards [h.ae_vecOuter_X_le k hk] with ω hx
    have hc_le : |α ω| * B_W ≤ r := abs_inner_mul_le_mahalanobisNorm hx B_W lam
    have hden_pos : 0 < 2 * (1 - |α ω| * B_W) := by linarith
    have hnum_le : α ω ^ 2 ≤ mahalanobisSq (B_X ^ 2) lam := by
      rw [← mahalanobisSq_vecOuter]
      exact mahalanobisSq_mono hx lam
    refine ⟨div_nonneg (sq_nonneg _) hden_pos.le, ?_⟩
    exact (div_le_div_of_nonneg_right hnum_le hden_pos.le).trans
      (div_le_div_of_nonneg_left
        (mahalanobisSq_nonneg (h.posDef_B_X.posSemidef.pow 2) lam) (by linarith) (by linarith))
  have hβW2_int : Integrable (β * fun ω ↦ (W k ω) ^ 2) μ := by
    refine Integrable.of_bound
      (hβ_amb.mul ((h.stronglyMeasurable_W_ambient hk).pow 2)).aestronglyMeasurable
      ((mahalanobisSq (B_X ^ 2) lam / (2 * (1 - r))) * B_W ^ 2) ?_
    filter_upwards [hβ_bdd, h.ae_abs_W_le k hk] with ω hβω hw
    rw [Pi.mul_apply, Real.norm_of_nonneg (mul_nonneg hβω.1 (sq_nonneg _))]
    exact mul_le_mul hβω.2 (sq_le_sq.mpr (by rwa [abs_of_nonneg h.B_W_nonneg]))
      (sq_nonneg _) (div_nonneg (mahalanobisSq_nonneg (h.posDef_B_X.posSemidef.pow 2) lam)
        (by linarith))
  have h_pw : (fun ω ↦ Real.exp (⟪lam, X k ω⟫ * W k ω)) ≤ᵐ[μ]
      (fun _ ↦ (1 : ℝ)) + α * W k + β * fun ω ↦ (W k ω) ^ 2 := by
    filter_upwards [h.ae_vecOuter_X_le k hk, h.ae_abs_W_le k hk] with ω hx hw
    simp only [Pi.add_apply, Pi.mul_apply]
    have hb := abs_inner_mul_noise_le (lam := lam) hx hw
    have hexp := exp_le_one_add_add_div_two_mul_one_sub hb.1 (hb.2.trans_lt hr_lt_one)
    have hsq : (α ω * W k ω) ^ 2 / (2 * (1 - |α ω| * B_W)) = β ω * (W k ω) ^ 2 := by
      dsimp [β]; ring
    linarith
  have h1_int : Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := integrable_const 1
  have h_rhs_int : Integrable ((fun _ ↦ (1 : ℝ)) + α * W k + β * fun ω ↦ (W k ω) ^ 2) μ :=
    (h1_int.add hαW_int).add hβW2_int
  have hce_mono := condExp_mono (m := ℱ (k - 1)) (h.integrable_exp_inner_mul lam hk) h_rhs_int h_pw
  have hce_add1 := condExp_add (h1_int.add hαW_int) hβW2_int (ℱ (k - 1))
  have hce_add2 := condExp_add h1_int hαW_int (ℱ (k - 1))
  have hce_αW : μ[α * W k | ℱ (k - 1)] =ᵐ[μ] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hα_sm hαW_int (h.integrable_W hk),
      h.condExp_W k hk] with ω h1 h2
    simp [h1, h2]
  have hce_βW2 : μ[β * (fun ω ↦ (W k ω) ^ 2) | ℱ (k - 1)] =ᵐ[μ]
      β * μ[fun ω ↦ (W k ω) ^ 2 | ℱ (k - 1)] :=
    condExp_mul_of_stronglyMeasurable_left hβ_sm hβW2_int (h.integrable_sq_W hk)
  filter_upwards [hce_mono, hce_add1, hce_add2, hce_αW, hce_βW2, hβ_bdd,
    h.condExp_sq_ae_le hk] with ω hmono hadd1 hadd2 h0 hmul2 hβω hvar
  have h1_const : (μ[fun _ : Ω ↦ (1 : ℝ) | ℱ (k - 1)]) ω = 1 := by
    rw [condExp_const (ℱ.le (k - 1))]
  have hstep1 : (μ[fun ω' ↦ Real.exp (⟪lam, X k ω'⟫ * W k ω') | ℱ (k - 1)]) ω ≤
      1 + β ω * condVarSup ℱ μ W := by
    have hprod : β ω * (μ[fun ω' ↦ (W k ω') ^ 2 | ℱ (k - 1)]) ω ≤ β ω * condVarSup ℱ μ W :=
      mul_le_mul_of_nonneg_left hvar hβω.1
    simp only [Pi.add_apply, Pi.mul_apply, Pi.zero_apply] at hadd1 hadd2 h0 hmul2
    linarith
  have hstep2 : β ω * condVarSup ℱ μ W =
      mahalanobisSq (vecOuter (X k ω)) lam * condVarSup ℱ μ W /
        (2 * (1 - |⟪lam, X k ω⟫| * B_W)) := by
    dsimp [β, α]
    rw [mahalanobisSq_vecOuter]
    ring
  rw [hstep2] at hstep1
  have hexp_ge := Real.add_one_le_exp (mahalanobisSq (vecOuter (X k ω)) lam *
    condVarSup ℱ μ W / (2 * (1 - |⟪lam, X k ω⟫| * B_W)))
  linarith

/-- Tilted conditional Bernstein moment inequality: under `IsBoundedMartingaleProcess` on a
probability space, for $\varepsilon \in (0, 1)$ and $\|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2$,
every $k \ge 1$ satisfies almost surely
$\mathbb{E}[\exp(\langle \lambda, X_k\rangle W_k) \mid \mathcal{F}_{k-1}] \le
\exp\left(\frac{\|\lambda\|_{X_k X_k^\top}^2 \sigma_{\mathrm{var},\varepsilon}^2}{2}\right)$. -/
theorem condExp_exp_inner_mul_ae_le_tilted {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    μ[fun ω ↦ Real.exp (⟪lam, X k ω⟫ * W k ω) | ℱ (k - 1)] ≤ᵐ[μ]
      fun ω ↦ Real.exp (mahalanobisSq (vecOuter (X k ω)) lam *
        tiltedCondVarSup ℱ μ W ε / 2) := by
  have hε_sq_lt_one : ε ^ 2 < 1 := by nlinarith [hε.1, hε.2]
  have hnorm_le_ε : mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam ≤ ε := by
    rw [mahalanobisNorm_def, ← Real.sqrt_sq hε.1.le]
    exact Real.sqrt_le_sqrt hlam
  filter_upwards [condExp_exp_inner_mul_ae_le h (hlam.trans_lt hε_sq_lt_one) hk,
    h.ae_vecOuter_X_le k hk] with ω hce hx
  refine hce.trans (Real.exp_le_exp.mpr ?_)
  have hc_le : |⟪lam, X k ω⟫| * B_W ≤ ε :=
    (abs_inner_mul_le_mahalanobisNorm hx B_W lam).trans hnorm_le_ε
  have hnum_nonneg : 0 ≤ mahalanobisSq (vecOuter (X k ω)) lam * condVarSup ℱ μ W :=
    mul_nonneg (mahalanobisSq_nonneg (posSemidef_vecOuter _) lam) (condVarSup_nonneg ℱ μ W)
  have hdiv : mahalanobisSq (vecOuter (X k ω)) lam * condVarSup ℱ μ W /
        (2 * (1 - |⟪lam, X k ω⟫| * B_W)) ≤
      mahalanobisSq (vecOuter (X k ω)) lam * condVarSup ℱ μ W / (2 * (1 - ε)) :=
    div_le_div_of_nonneg_left hnum_nonneg (by linarith [hε.2]) (by linarith)
  refine hdiv.trans_eq ?_
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.2.ne'
  rw [tiltedCondVarSup_def]
  field_simp [h1ε]

end BernsteinMoment

/-! ### Bernstein exponential supermartingale and optional stopping -/

section ExponentialSupermartingale

private lemma mahalanobisSq_eq_sum_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    mahalanobisSq M v = ∑ i : Fin d, v.ofLp i * ∑ j : Fin d, M i j * v.ofLp j := by
  rw [mahalanobisSq_def, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, mul_comm]

private lemma continuous_mahalanobisSq_of_continuous {α : Type*} [TopologicalSpace α] {d : ℕ}
    {f : α → Matrix (Fin d) (Fin d) ℝ} {g : α → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ mahalanobisSq (f a) (g a)) := by
  have heq : (fun a ↦ mahalanobisSq (f a) (g a)) =
      fun a ↦ ∑ i : Fin d, (g a).ofLp i * ∑ j : Fin d, f a i j * (g a).ofLp j :=
    funext fun a ↦ mahalanobisSq_eq_sum_apply (f a) (g a)
  rw [heq]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hgi : Continuous (fun a ↦ (g a).ofLp i) :=
    (continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hg)
  refine hgi.mul (continuous_finsetSum _ fun j _ ↦ ?_)
  have hfj : Continuous (fun a ↦ f a i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hf)
  have hgj : Continuous (fun a ↦ (g a).ofLp j) :=
    (continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp hg)
  exact hfj.mul hgj

private lemma measurable_mahalanobisSq_of_measurable {α : Type*} [MeasurableSpace α] {d : ℕ}
    {f : α → Matrix (Fin d) (Fin d) ℝ} {g : α → EuclideanSpace ℝ (Fin d)}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun a ↦ mahalanobisSq (f a) (g a)) := by
  have heq : (fun a ↦ mahalanobisSq (f a) (g a)) =
      fun a ↦ ∑ i : Fin d, (g a).ofLp i * ∑ j : Fin d, f a i j * (g a).ofLp j :=
    funext fun a ↦ mahalanobisSq_eq_sum_apply (f a) (g a)
  rw [heq]
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  have hgi : Measurable (fun a ↦ (g a).ofLp i) :=
    ((measurable_pi_apply i).comp (PiLp.continuous_ofLp 2 _).measurable).comp hg
  refine hgi.mul (Finset.measurable_sum _ fun j _ ↦ ?_)
  have hfj : Measurable (fun a ↦ f a i j) := hf.eval_matrix
  have hgj : Measurable (fun a ↦ (g a).ofLp j) :=
    ((measurable_pi_apply j).comp (PiLp.continuous_ofLp 2 _).measurable).comp hg
  exact hfj.mul hgj

/-- Joint continuity of $(M, v) \mapsto \langle v, M v\rangle$ on
$\mathbb{R}^{d \times d} \times \mathbb{R}^d$. -/
theorem continuous_mahalanobisSq {d : ℕ} :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      mahalanobisSq p.1 p.2) :=
  continuous_mahalanobisSq_of_continuous continuous_fst continuous_snd

/-- Continuity of $v \mapsto \|v\|_M^2$ for fixed $M \in \mathbb{R}^{d \times d}$. -/
theorem continuous_mahalanobisSq_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (mahalanobisSq M) :=
  continuous_mahalanobisSq_of_continuous continuous_const continuous_id

/-- Sublevel ellipsoids $\{v \in \mathbb{R}^d : \|v\|_M^2 \le c\}$ are closed. -/
theorem isClosed_mahalanobisSq_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    IsClosed {v : EuclideanSpace ℝ (Fin d) | mahalanobisSq M v ≤ c} :=
  isClosed_le (continuous_mahalanobisSq_right M) continuous_const

/-- Sublevel ellipsoids $\{v \in \mathbb{R}^d : \|v\|_M^2 \le c\}$ are Borel measurable. -/
theorem measurableSet_mahalanobisSq_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    MeasurableSet {v : EuclideanSpace ℝ (Fin d) | mahalanobisSq M v ≤ c} :=
  (isClosed_mahalanobisSq_le M c).measurableSet

/-- Joint continuity of $(s, A, \lambda) \mapsto \mathrm{selfNormQuadForm}(s, A, \lambda)$. -/
theorem continuous_selfNormQuadForm {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
      EuclideanSpace ℝ (Fin d) ↦ selfNormQuadForm p.1 p.2.1 p.2.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
      EuclideanSpace ℝ (Fin d) ↦ selfNormQuadForm p.1 p.2.1 p.2.2) =
      fun p ↦ ⟪p.2.2, p.1⟫ - 2⁻¹ * mahalanobisSq p.2.1 p.2.2 := by
    ext p; exact selfNormQuadForm_def p.1 p.2.1 p.2.2
  rw [heq]
  exact ((continuous_snd.comp continuous_snd).inner continuous_fst).sub
    (continuous_const.mul
      (continuous_mahalanobisSq_of_continuous (continuous_fst.comp continuous_snd)
        (continuous_snd.comp continuous_snd)))

/-- Continuity of $\lambda \mapsto \mathrm{selfNormQuadForm}(s, A, \lambda)$ for fixed $(s, A)$. -/
theorem continuous_selfNormQuadForm_right {d : ℕ} (s : EuclideanSpace ℝ (Fin d))
    (A : Matrix (Fin d) (Fin d) ℝ) :
    Continuous (selfNormQuadForm s A) := by
  have heq : selfNormQuadForm s A = fun lam ↦ ⟪lam, s⟫ - 2⁻¹ * mahalanobisSq A lam :=
    funext fun lam ↦ selfNormQuadForm_def s A lam
  rw [heq]
  exact (continuous_id.inner continuous_const).sub
    (continuous_const.mul (continuous_mahalanobisSq_right A))

/-- Joint measurability of $(\lambda, \omega) \mapsto \mathrm{selfNormQuadForm}(S(\omega),
A(\omega), \lambda)$ for measurable $S$ and $A$. -/
theorem measurable_uncurry_selfNormQuadForm {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {S : Ω → EuclideanSpace ℝ (Fin d)} {A : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hS : Measurable S) (hA : Measurable A) :
    Measurable (Function.uncurry fun (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      selfNormQuadForm (S ω) (A ω) lam) := by
  have heq : (Function.uncurry fun (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      selfNormQuadForm (S ω) (A ω) lam) =
      fun p ↦ ⟪p.1, S p.2⟫ - 2⁻¹ * mahalanobisSq (A p.2) p.1 := by
    ext ⟨lam, ω⟩; exact selfNormQuadForm_def (S ω) (A ω) lam
  rw [heq]
  have hinner : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ ⟪p.1, S p.2⟫) :=
    continuous_inner.measurable.comp (measurable_fst.prodMk (hS.comp measurable_snd))
  have hquad : Measurable (fun p : EuclideanSpace ℝ (Fin d) × Ω ↦ mahalanobisSq (A p.2) p.1) :=
    measurable_mahalanobisSq_of_measurable (hA.comp measurable_snd) measurable_fst
  exact hinner.sub (measurable_const.mul hquad)

/-- The tilted Bernstein exponential process
$M_t(\omega) = \exp\left(\langle \lambda, S_t(\omega)\rangle -
\frac{1}{2} \sigma_{\mathrm{var},\varepsilon}^2 \|\lambda\|_{V_t(\omega)}^2\right)$. -/
noncomputable def bernsteinExpProcess {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  Real.exp (⟪lam, martingaleSum X W t ω⟫ -
    tiltedCondVarSup ℱ μ W ε * mahalanobisSq (designCov X t ω) lam / 2)

lemma bernsteinExpProcess_def {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    bernsteinExpProcess ℱ μ X W ε lam t ω =
      Real.exp (⟪lam, martingaleSum X W t ω⟫ -
        tiltedCondVarSup ℱ μ W ε * mahalanobisSq (designCov X t ω) lam / 2) :=
  rfl

@[simp]
lemma bernsteinExpProcess_zero {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    bernsteinExpProcess ℱ μ X W ε lam 0 ω = 1 := by
  simp [bernsteinExpProcess, martingaleSum_zero, designCov_zero, mahalanobisSq_zero_left]

@[simp]
lemma bernsteinExpProcess_zero_lam {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (ε : ℝ) (t : ℕ) (ω : Ω) :
    bernsteinExpProcess ℱ μ X W ε 0 t ω = 1 := by
  simp [bernsteinExpProcess, mahalanobisSq_zero_right]

lemma bernsteinExpProcess_pos {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    0 < bernsteinExpProcess ℱ μ X W ε lam t ω :=
  Real.exp_pos _

lemma bernsteinExpProcess_nonneg {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    0 ≤ bernsteinExpProcess ℱ μ X W ε lam t ω :=
  (Real.exp_pos _).le

/-- Multiplicative one-step decomposition of `bernsteinExpProcess`. -/
lemma bernsteinExpProcess_succ {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    bernsteinExpProcess ℱ μ X W ε lam (t + 1) ω =
      (bernsteinExpProcess ℱ μ X W ε lam t ω *
        Real.exp (- (mahalanobisSq (vecOuter (X (t + 1) ω)) lam *
          tiltedCondVarSup ℱ μ W ε / 2))) *
      Real.exp (⟪lam, X (t + 1) ω⟫ * W (t + 1) ω) := by
  rw [bernsteinExpProcess_def, bernsteinExpProcess_def, ← Real.exp_add, ← Real.exp_add,
    martingaleSum_succ, designCov_succ, inner_add_right, real_inner_smul_right,
    mahalanobisSq_add_left]
  congr 1
  ring

/-- Representation of `bernsteinExpProcess` as the exponential of `selfNormQuadForm` with covariance
scaled by $\sigma_{\mathrm{var},\varepsilon}^2$. -/
lemma bernsteinExpProcess_eq_exp_selfNormQuadForm {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    (ℱ : Filtration ℕ m0) (μ : Measure Ω)
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (W : ℕ → Ω → ℝ)
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    bernsteinExpProcess ℱ μ X W ε lam t ω =
      Real.exp (selfNormQuadForm (martingaleSum X W t ω)
        (tiltedCondVarSup ℱ μ W ε • designCov X t ω) lam) := by
  rw [bernsteinExpProcess_def, selfNormQuadForm_def, mahalanobisSq_smul_left]
  congr 1
  ring

/-- When $\sigma_{\mathrm{var},\varepsilon}^2 = 1$, `bernsteinExpProcess` equals
$\exp(\mathrm{selfNormQuadForm}(S_t, V_t, \lambda))$. -/
lemma bernsteinExpProcess_eq_exp_selfNormQuadForm_of_eq_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    {d : ℕ} {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ} {ε : ℝ}
    (hvar : tiltedCondVarSup ℱ μ W ε = 1)
    (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    bernsteinExpProcess ℱ μ X W ε lam t ω =
      Real.exp (selfNormQuadForm (martingaleSum X W t ω) (designCov X t ω) lam) := by
  rw [bernsteinExpProcess_eq_exp_selfNormQuadForm, hvar, one_smul]

/-- Rescaling identity: when $\sigma = \sqrt{\sigma_{\mathrm{var},\varepsilon}^2} > 0$, evaluating
`bernsteinExpProcess` at $\sigma^{-1} \lambda$ equals
$\exp(\mathrm{selfNormQuadForm}(\sigma^{-1} S_t, V_t, \lambda))$. -/
lemma bernsteinExpProcess_smul_eq_exp_selfNormQuadForm {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ} {ε : ℝ}
    (hpos : 0 < tiltedCondVarSup ℱ μ W ε)
    (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    bernsteinExpProcess ℱ μ X W ε ((√(tiltedCondVarSup ℱ μ W ε))⁻¹ • lam) t ω =
      Real.exp (selfNormQuadForm ((√(tiltedCondVarSup ℱ μ W ε))⁻¹ • martingaleSum X W t ω)
        (designCov X t ω) lam) := by
  have hsq : √(tiltedCondVarSup ℱ μ W ε) ^ 2 = tiltedCondVarSup ℱ μ W ε :=
    Real.sq_sqrt hpos.le
  have hcancel : tiltedCondVarSup ℱ μ W ε * ((√(tiltedCondVarSup ℱ μ W ε))⁻¹ ^ 2) = 1 := by
    rw [inv_pow, hsq, mul_inv_cancel₀ hpos.ne']
  rw [bernsteinExpProcess_def, selfNormQuadForm_def, real_inner_smul_left, real_inner_smul_right,
    mahalanobisSq_smul_right]
  congr 1
  linear_combination - (mahalanobisSq (designCov X t ω) lam / 2) * hcancel

/-- Strong adaptedness of `bernsteinExpProcess` under predictability of $X$ and adaptedness of
$W$. -/
theorem stronglyAdapted_bernsteinExpProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} (μ : Measure Ω) {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k))
    (ε : ℝ) (lam : EuclideanSpace ℝ (Fin d)) :
    StronglyAdapted ℱ (bernsteinExpProcess ℱ μ X W ε lam) := by
  intro t
  have hS : StronglyMeasurable[ℱ t] (fun ω ↦ ⟪lam, martingaleSum X W t ω⟫) :=
    (continuous_const.inner continuous_id).comp_stronglyMeasurable
      (stronglyAdapted_martingaleSum hX hW t)
  have hV : StronglyMeasurable[ℱ t] (fun ω ↦ mahalanobisSq (designCov X t ω) lam) := by
    have heq : (fun ω ↦ mahalanobisSq (designCov X t ω) lam) =
        fun ω ↦ ∑ k ∈ Finset.Icc 1 t, ⟪lam, X k ω⟫ ^ 2 :=
      funext fun ω ↦ mahalanobisSq_designCov X t ω lam
    rw [heq]
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    exact (((continuous_const.inner continuous_id).comp_stronglyMeasurable
      ((hX k hk.1).mono (ℱ.mono (by omega)))).pow 2)
  have hdiv : StronglyMeasurable[ℱ t]
      (fun ω ↦ tiltedCondVarSup ℱ μ W ε * mahalanobisSq (designCov X t ω) lam / 2) :=
    (continuous_id.div_const (2 : ℝ)).comp_stronglyMeasurable (stronglyMeasurable_const.mul hV)
  exact Real.continuous_exp.comp_stronglyMeasurable (hS.sub hdiv)

private lemma ae_bernsteinExpProcess_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {ε : ℝ} (hε : ε < 1) (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    ∀ᵐ ω ∂μ, bernsteinExpProcess ℱ μ X W ε lam t ω ≤
      Real.exp (t * mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam) := by
  have hall : ∀ᵐ ω ∂μ, ∀ k ∈ Finset.Icc 1 t,
      vecOuter (X k ω) ≤ B_X ^ 2 ∧ |W k ω| ≤ B_W :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
      (h.ae_vecOuter_X_le k (Finset.mem_Icc.mp hk).1).and
        (h.ae_abs_W_le k (Finset.mem_Icc.mp hk).1)
  filter_upwards [hall] with ω hω
  rw [bernsteinExpProcess_def, Real.exp_le_exp]
  have hsub_nonneg :
      0 ≤ tiltedCondVarSup ℱ μ W ε * mahalanobisSq (designCov X t ω) lam / 2 :=
    div_nonneg (mul_nonneg (tiltedCondVarSup_nonneg ℱ μ W hε)
      (mahalanobisSq_nonneg (posSemidef_designCov X t ω) lam)) zero_le_two
  have hsum_le : ⟪lam, martingaleSum X W t ω⟫ ≤
      t * mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam := by
    rw [martingaleSum_def, inner_sum]
    calc ∑ k ∈ Finset.Icc 1 t, ⟪lam, W k ω • X k ω⟫
        ≤ ∑ _k ∈ Finset.Icc 1 t, mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [real_inner_smul_right, mul_comm]
          have hb := abs_inner_mul_noise_le (lam := lam) (hω k hk).1 (hω k hk).2
          exact (le_abs_self _).trans (hb.1.trans hb.2)
      _ = t * mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam := by
          simp [Nat.card_Icc]
  linarith

/-- Under `IsBoundedMartingaleProcess` on a probability space with $\varepsilon < 1$,
`bernsteinExpProcess` is integrable at every deterministic time $t \in \mathbb{N}$. -/
theorem integrable_bernsteinExpProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {ε : ℝ} (hε : ε < 1) (lam : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (bernsteinExpProcess ℱ μ X W ε lam t) μ := by
  have hsm_t : StronglyMeasurable[ℱ t] (bernsteinExpProcess ℱ μ X W ε lam t) :=
    stronglyAdapted_bernsteinExpProcess μ h.stronglyMeasurable_X h.stronglyMeasurable_W ε lam t
  have hsm : StronglyMeasurable (bernsteinExpProcess ℱ μ X W ε lam t) := hsm_t.mono (ℱ.le t)
  refine Integrable.of_bound hsm.aestronglyMeasurable
    (Real.exp (t * mahalanobisNorm (B_W ^ 2 • B_X ^ 2) lam)) ?_
  filter_upwards [ae_bernsteinExpProcess_le h hε lam t] with ω hω
  rwa [Real.norm_of_nonneg (bernsteinExpProcess_nonneg ℱ μ X W ε lam t ω)]

/-- Under `IsBoundedMartingaleProcess` on a probability space, for $\varepsilon \in (0, 1)$ and
$\|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2$, the Bernstein exponential process is a
nonnegative supermartingale with respect to $\mathcal{F}$. -/
theorem supermartingale_bernsteinExpProcess {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2) :
    Supermartingale (bernsteinExpProcess ℱ μ X W ε lam) ℱ μ := by
  have hadp := stronglyAdapted_bernsteinExpProcess μ h.stronglyMeasurable_X
    h.stronglyMeasurable_W ε lam
  have hint := integrable_bernsteinExpProcess h hε.2 lam
  refine supermartingale_nat hadp hint fun t ↦ ?_
  let A : Ω → ℝ := fun ω ↦ bernsteinExpProcess ℱ μ X W ε lam t ω *
    Real.exp (- (mahalanobisSq (vecOuter (X (t + 1) ω)) lam * tiltedCondVarSup ℱ μ W ε / 2))
  let B : Ω → ℝ := fun ω ↦ Real.exp (⟪lam, X (t + 1) ω⟫ * W (t + 1) ω)
  have hX_t : StronglyMeasurable[ℱ t] (X (t + 1)) := by
    simpa using h.stronglyMeasurable_X (t + 1) (Nat.le_add_left 1 t)
  have hV_t : StronglyMeasurable[ℱ t] (fun ω ↦ mahalanobisSq (vecOuter (X (t + 1) ω)) lam) := by
    have heq : (fun ω ↦ mahalanobisSq (vecOuter (X (t + 1) ω)) lam) =
        fun ω ↦ ⟪lam, X (t + 1) ω⟫ ^ 2 := by
      ext ω; exact mahalanobisSq_vecOuter (X (t + 1) ω) lam
    rw [heq]
    exact ((continuous_const.inner continuous_id).comp_stronglyMeasurable hX_t).pow 2
  have hdiv_t : StronglyMeasurable[ℱ t]
      (fun ω ↦ mahalanobisSq (vecOuter (X (t + 1) ω)) lam * tiltedCondVarSup ℱ μ W ε / 2) :=
    (continuous_id.div_const (2 : ℝ)).comp_stronglyMeasurable (hV_t.mul stronglyMeasurable_const)
  have hA_sm : StronglyMeasurable[ℱ t] A :=
    (hadp t).mul (Real.continuous_exp.comp_stronglyMeasurable hdiv_t.neg)
  have hAB_eq : bernsteinExpProcess ℱ μ X W ε lam (t + 1) = A * B := by
    ext ω; exact bernsteinExpProcess_succ ℱ μ X W ε lam t ω
  have hpull : μ[bernsteinExpProcess ℱ μ X W ε lam (t + 1) | ℱ t] =ᵐ[μ] A * μ[B | ℱ t] := by
    rw [hAB_eq]
    exact condExp_mul_of_stronglyMeasurable_left hA_sm (hAB_eq ▸ hint (t + 1))
      (h.integrable_exp_inner_mul lam (Nat.le_add_left 1 t))
  have hB_le : μ[B | ℱ t] ≤ᵐ[μ] fun ω ↦
      Real.exp (mahalanobisSq (vecOuter (X (t + 1) ω)) lam * tiltedCondVarSup ℱ μ W ε / 2) := by
    simpa using condExp_exp_inner_mul_ae_le_tilted h hε hlam (k := t + 1) (Nat.le_add_left 1 t)
  filter_upwards [hpull, hB_le] with ω hp hb
  rw [hp, Pi.mul_apply]
  have hA_nonneg : 0 ≤ A ω :=
    mul_nonneg (bernsteinExpProcess_nonneg ℱ μ X W ε lam t ω) (Real.exp_pos _).le
  calc A ω * (μ[B | ℱ t]) ω
      ≤ A ω * Real.exp (mahalanobisSq (vecOuter (X (t + 1) ω)) lam *
          tiltedCondVarSup ℱ μ W ε / 2) :=
        mul_le_mul_of_nonneg_left hb hA_nonneg
    _ = bernsteinExpProcess ℱ μ X W ε lam t ω := by
        dsimp [A]
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- Fixed-time Bernstein exponential MGF bound: under `IsBoundedMartingaleProcess` on a probability
space, for $\varepsilon \in (0, 1)$, $\|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2$, and every
$t \in \mathbb{N}$,
$\mathbb{E}\left[\exp\left(\langle \lambda, S_t\rangle -
\frac{1}{2}\sigma_{\mathrm{var},\varepsilon}^2 \|\lambda\|_{V_t}^2\right)\right] \le 1$. -/
theorem integral_bernsteinExpProcess_le_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2)
    (t : ℕ) :
    ∫ ω, bernsteinExpProcess ℱ μ X W ε lam t ω ∂μ ≤ 1 := by
  have hsm := supermartingale_bernsteinExpProcess h hε hlam
  have hle := hsm.setIntegral_le (Nat.zero_le t) MeasurableSet.univ
  simpa [setIntegral_univ, bernsteinExpProcess_zero] using hle

/-- Bounded-stopping-time Bernstein MGF bound without requiring separate finiteness hypotheses: if
$\tau(\omega) \le N$ everywhere, then $M_\tau$ is integrable and $\mathbb{E}[M_\tau] \le 1$. -/
theorem stopped_bernstein_mgf_le_one_of_le {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2) :
    Integrable (fun ω ↦ Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
      tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2)) μ ∧
    ∫ ω, Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
      tiltedCondVarSup ℱ μ W ε *
        mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2) ∂μ ≤ 1 := by
  let M := bernsteinExpProcess ℱ μ X W ε lam
  have hsm : Supermartingale M ℱ μ := supermartingale_bernsteinExpProcess h hε hlam
  have hint : Integrable (stoppedValue M τ) μ :=
    integrable_stoppedValue ℕ hτ hsm.integrable hbdd
  have hmono : ∫ ω, stoppedValue (-M) (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂μ ≤
      ∫ ω, stoppedValue (-M) τ ω ∂μ :=
    hsm.neg.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : ℕ)) hτ
      (fun ω ↦ by simp) hbdd
  have h0 : ∫ ω, stoppedValue (-M) (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂μ = -1 := by
    have hconst : stoppedValue (-M) (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) = fun _ ↦ (-1 : ℝ) := by
      ext ω; simp [M, stoppedValue]
    rw [hconst, integral_const]
    simp
  have hneg : ∫ ω, stoppedValue (-M) τ ω ∂μ = - ∫ ω, stoppedValue M τ ω ∂μ := integral_neg _
  rw [h0, hneg] at hmono
  have hle : ∫ ω, stoppedValue M τ ω ∂μ ≤ 1 := by linarith
  exact ⟨hint, hle⟩

/-- Stopped Bernstein exponential MGF bound: under `IsBoundedMartingaleProcess` on a probability
space, for any almost surely finite stopping time $\tau$, any $\varepsilon \in (0, 1)$, and any
$\lambda \in \mathbb{R}^d$ with $\|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2$, the stopped
exponential $\exp(\langle \lambda, S_\tau\rangle - \frac{1}{2}\sigma_{\mathrm{var},\varepsilon}^2
\|\lambda\|_{V_\tau}^2)$ is integrable and has expectation at most $1$. -/
theorem stopped_bernstein_mgf_le_one {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2) :
    Integrable (fun ω ↦ Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
      tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2)) μ ∧
    ∫ ω, Real.exp (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
      tiltedCondVarSup ℱ μ W ε *
        mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2) ∂μ ≤ 1 := by
  let M := bernsteinExpProcess ℱ μ X W ε lam
  have hsm : Supermartingale M ℱ μ := supermartingale_bernsteinExpProcess h hε hlam
  let g : ℕ → Ω → ℝ≥0∞ := fun T ω ↦
    ENNReal.ofReal (stoppedValue M (fun ω' ↦ min (τ ω') T) ω)
  have hg_meas : ∀ T : ℕ, Measurable (g T) := fun T ↦
    ENNReal.measurable_ofReal.comp
      ((stronglyMeasurable_stoppedValue_of_le
        hsm.stronglyAdapted.isStronglyProgressive_of_discrete (hτ.min_const T)
        fun _ ↦ min_le_right _ _).mono (ℱ.le T)).measurable
  have hg_lintegral : ∀ T : ℕ, ∫⁻ ω, g T ω ∂μ ≤ 1 := fun T ↦ by
    have hT := stopped_bernstein_mgf_le_one_of_le h (hτ.min_const T)
      (fun ω ↦ min_le_right (τ ω) T) hε hlam
    exact lintegral_ofReal_exp_le_one_of_integral_le_one hT
  have h_ae_lim : (fun ω ↦ ENNReal.ofReal (stoppedValue M τ ω)) =ᵐ[μ]
      fun ω ↦ Filter.liminf (fun T ↦ g T ω) atTop := by
    filter_upwards [hτ_fin] with ω hω
    lift τ ω to ℕ using hω with n hn
    have hev : (fun T : ℕ ↦ g T ω) =ᶠ[atTop] fun _ ↦ ENNReal.ofReal (stoppedValue M τ ω) := by
      filter_upwards [eventually_ge_atTop n] with T hT
      have hle_T : τ ω ≤ (T : WithTop ℕ) := by
        rw [← hn, Nat.cast_withTop]
        exact WithTop.coe_le_coe.mpr hT
      have hmin : min (τ ω) (T : WithTop ℕ) = τ ω := min_eq_left hle_T
      simp only [g, stoppedValue, hmin]
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  have hfatou : ∫⁻ ω, ENNReal.ofReal (stoppedValue M τ ω) ∂μ ≤ 1 := by
    rw [lintegral_congr_ae h_ae_lim]
    refine (lintegral_liminf_le hg_meas).trans ?_
    exact Filter.liminf_le_of_frequently_le' (Eventually.of_forall hg_lintegral).frequently
  have hM_meas : StronglyMeasurable (stoppedValue M τ) :=
    ((measurable_stoppedValue hsm.stronglyAdapted.isStronglyProgressive_of_discrete hτ).mono
      hτ.measurableSpace_le le_rfl).stronglyMeasurable
  have hnonneg : ∀ ω, 0 ≤ stoppedValue M τ ω := fun ω ↦
    bernsteinExpProcess_nonneg ℱ μ X W ε lam (τ ω).untopA ω
  have hint : Integrable (stoppedValue M τ) μ :=
    ⟨hM_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnonneg)).mpr
        (lt_of_le_of_lt hfatou ENNReal.one_lt_top)⟩
  have hint_le : ∫ ω, stoppedValue M τ ω ∂μ ≤ 1 := by
    have heq := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
      (by simpa [ENNReal.ofReal_one] using heq.trans_le hfatou)
  exact ⟨hint, hint_le⟩

/-- Specialization of `stopped_bernstein_mgf_le_one` to $\mathbb{N}$-valued stopping times
$\tau : \Omega \to \mathbb{N}$. -/
theorem stopped_bernstein_mgf_le_one_nat {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : WithTop ℕ)))
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {lam : EuclideanSpace ℝ (Fin d)} (hlam : mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2) :
    Integrable (fun ω ↦ Real.exp (⟪lam, martingaleSum X W (τ ω) ω⟫ -
      tiltedCondVarSup ℱ μ W ε * mahalanobisSq (designCov X (τ ω) ω) lam / 2)) μ ∧
    ∫ ω, Real.exp (⟪lam, martingaleSum X W (τ ω) ω⟫ -
      tiltedCondVarSup ℱ μ W ε * mahalanobisSq (designCov X (τ ω) ω) lam / 2) ∂μ ≤ 1 :=
  stopped_bernstein_mgf_le_one h hτ (Eventually.of_forall fun _ ↦ WithTop.coe_ne_top) hε hlam

/-- Joint measurability of the stopped scaled quadratic form
$(\lambda, \omega) \mapsto \mathrm{selfNormQuadForm}(a S_\tau(\omega), b V_\tau(\omega), \lambda)$
at any stopping time $\tau$. -/
theorem measurable_uncurry_stopped_selfNormQuadForm {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {d : ℕ} {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) (hτ : IsStoppingTime ℱ τ) (a b : ℝ) :
    Measurable (Function.uncurry fun (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      selfNormQuadForm (a • stoppedValue (martingaleSum X W) τ ω)
        (b • stoppedValue (designCov X) τ ω) lam) := by
  have hS : Measurable (fun ω ↦ a • stoppedValue (martingaleSum X W) τ ω) :=
    ((measurable_stoppedValue_martingaleSum hX hW hτ).mono
      hτ.measurableSpace_le le_rfl).const_smul a
  have hV : Measurable (fun ω ↦ b • stoppedValue (designCov X) τ ω) :=
    ((measurable_stoppedValue_designCov hX hτ).mono
      hτ.measurableSpace_le le_rfl).const_smul b
  exact measurable_uncurry_selfNormQuadForm hS hV

/-- Joint measurability of the stopped Bernstein log-MGF process
$(\lambda, \omega) \mapsto \langle \lambda, S_\tau(\omega)\rangle -
\frac{1}{2}\sigma_{\mathrm{var},\varepsilon}^2 \|\lambda\|_{V_\tau(\omega)}^2$. -/
theorem measurable_uncurry_stopped_bernsteinLogMGF {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} {μ : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {τ : Ω → WithTop ℕ} (hX : ∀ k ≥ 1, StronglyMeasurable[ℱ (k - 1)] (X k))
    (hW : ∀ k ≥ 1, StronglyMeasurable[ℱ k] (W k)) (hτ : IsStoppingTime ℱ τ) (ε : ℝ) :
    Measurable (Function.uncurry fun (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      ⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
        tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2) := by
  have heq : (Function.uncurry fun (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
      ⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
        tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2) =
      Function.uncurry fun (lam : EuclideanSpace ℝ (Fin d)) (ω : Ω) ↦
        selfNormQuadForm ((1 : ℝ) • stoppedValue (martingaleSum X W) τ ω)
          (tiltedCondVarSup ℱ μ W ε • stoppedValue (designCov X) τ ω) lam := by
    ext ⟨lam, ω⟩
    simp only [Function.uncurry_apply_pair, selfNormQuadForm_def, one_smul,
      mahalanobisSq_smul_left]
    ring
  rw [heq]
  exact measurable_uncurry_stopped_selfNormQuadForm hX hW hτ 1 (tiltedCondVarSup ℱ μ W ε)

/-- Direct PAC-Bayesian deviation event for the stopped Bernstein process on any measurable subset
$\Lambda \subseteq \{\lambda : \|\lambda\|_{B_W^2 B_X^2}^2 \le \varepsilon^2\}$. -/
theorem pacBayes_bernstein_stopped_event {Ω : Type*} {m0 : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m0} (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ}
    {X : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {W : ℕ → Ω → ℝ}
    {B_W : ℝ} {B_X : Matrix (Fin d) (Fin d) ℝ}
    (h : IsBoundedMartingaleProcess ℱ μ X W B_W B_X)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : MeasurableSet Λ)
    (hΛ_sub : ∀ lam ∈ Λ, mahalanobisSq (B_W ^ 2 • B_X ^ 2) lam ≤ ε ^ 2)
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure π] (hπ : π Λᶜ = 0)
    {u : ℝ} (hu : 0 ≤ u) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - Real.exp (-u) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ],
        klDiv ρ π ≠ ⊤ →
        Integrable (fun lam ↦ ⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
          tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2) ρ →
        ρ Λᶜ = 0 ∧
        (∫ lam, (⟪lam, stoppedValue (martingaleSum X W) τ ω⟫ -
          tiltedCondVarSup ℱ μ W ε * mahalanobisSq (stoppedValue (designCov X) τ ω) lam / 2) ∂ρ ≤
            (klDiv ρ π).toReal + u) :=
  pacBayes_deviation_event μ hΛ
    (measurable_uncurry_stopped_bernsteinLogMGF h.stronglyMeasurable_X h.stronglyMeasurable_W hτ ε)
    (fun lam hlam ↦ stopped_bernstein_mgf_le_one h hτ hτ_fin hε (hΛ_sub lam hlam))
    π hπ hu

end ExponentialSupermartingale

end Papers.arxiv_2412_20949
