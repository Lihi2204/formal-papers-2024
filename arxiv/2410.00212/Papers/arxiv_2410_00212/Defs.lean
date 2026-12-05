module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Monmarché, Renato Spacek, Gabriel
   Stoltz, "Transient subtraction: A control variate method for computing transport
   coefficients", arXiv:2410.00212v2, https://arxiv.org/abs/2410.00212v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Core Definitions for the Transient Subtraction Method

This module defines the functional-analytic setting, coupling assumptions, initial-condition
perturbation maps, $L^2(\mu)$-adjoint partial differential equation conditions, and Monte Carlo
transport coefficient estimators from Monmarché, Spacek, and Stoltz (`arXiv:2410.00212`).

## Main declarations

* `IsZeroMean`: zero-mean condition $\int \varphi \, d\mu = 0$ for observables and responses.
* `IsOneSidedLipschitz`: one-sided Lipschitz (contractivity/dissipativity) drift condition.
* `IsLyapunovFamily`, `weightedSupNorm`, `InWeightedBInfty`, `InWeightedSchwartz`: weighted
  supremum norms and smooth rapidly-tempered function spaces associated with a Lyapunov family.
* `firstOrderMap`, `secondOrderMap`: first- and second-order deterministic initial-condition
  perturbation maps $\Phi_\eta^1$ and $\Phi_\eta^2$.
* `SolvesFirstOrderAdjointPDE`, `SolvesSecondOrderAdjointPDE`: weak $L^2(\mu)$-adjoint PDE
  conditions determining $\varphi_1$ and $\varphi_2$.
* `HasSemigroupDecay`, `IsGeneratorInvertible`: exponential weighted decay of the Markov
  semigroup and invertibility of the generator on zero-mean smooth functions.
* `gkEstimator`, `transientEstimator`, `ttcfEstimator`, `ttcfCenteredEstimator`,
  `transientSubtractionEstimator`: finite-time Monte Carlo transport coefficient estimators.

## Source correspondence

* Section 2 (`subsec:gen_setting`--`subsec:TTCF`, `main.tex:194-366`): `IsZeroMean`, `gkEstimator`,
  `transientEstimator`, `ttcfEstimator`.
* Section 3.1 (`subsec:constructing_method`, `main.tex:374-486`): `transientSubtractionEstimator`,
  `IsOneSidedLipschitz` (`as:contractivity`), `firstOrderMap`.
* Section 3.2 (`subsec:num_anal_ts`, `main.tex:495-822`): `weightedSupNorm`, `InWeightedBInfty`,
  `InWeightedSchwartz`, `IsLyapunovFamily` (`as:lyapunov`), `HasSemigroupDecay`
  (`as:decay_semigroup`), `SolvesFirstOrderAdjointPDE`, `SolvesSecondOrderAdjointPDE`,
  `secondOrderMap`, `IsGeneratorInvertible` (`as:L_stability`).
* Section 3.3 (`sec:error_TTCF`, `main.tex:825-859`): `ttcfCenteredEstimator`.
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2410_00212

section StateSpace

variable {d : ℕ}

/-- An observable or response function $\varphi : \mathbb{R}^d \to \mathbb{R}$ has zero mean
with respect to a measure $\mu$. -/
def IsZeroMean (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∫ x, φ x ∂μ = 0

lemma isZeroMean_def {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsZeroMean μ φ ↔ ∫ x, φ x ∂μ = 0 := Iff.rfl

/-- One-sided Lipschitz condition on a drift vector field $b : \mathbb{R}^d \to \mathbb{R}^d$
with constant $B \in \mathbb{R}$: $\langle x - y, b(x) - b(y) \rangle \le B \|x - y\|^2$ for
all $x, y \in \mathbb{R}^d$. When $B < 0$, the drift is globally dissipative. -/
def IsOneSidedLipschitz (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (B : ℝ) : Prop :=
  ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ (x - y) (b x - b y) ≤ B * ‖x - y‖ ^ 2

lemma isOneSidedLipschitz_def {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {B : ℝ} :
    IsOneSidedLipschitz b B ↔
      ∀ x y : EuclideanSpace ℝ (Fin d), inner ℝ (x - y) (b x - b y) ≤ B * ‖x - y‖ ^ 2 :=
  Iff.rfl

/-- Weighted supremum seminorm $\|\varphi\|_{B_n^\infty} = \sup_{x \in \mathbb{R}^d}
|\varphi(x)| / \mathcal{K}(x)$ of a function $\varphi$ relative to a positive weight
$\mathcal{K} : \mathbb{R}^d \to \mathbb{R}$. -/
noncomputable def weightedSupNorm (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup (Set.range fun x => |φ x| / K x)

lemma weightedSupNorm_def {K φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    weightedSupNorm K φ = sSup (Set.range fun x => |φ x| / K x) := rfl

/-- Membership of $\varphi : \mathbb{R}^d \to \mathbb{R}$ in the weighted space
$B^\infty(\mathcal{K})$, meaning the ratio $|\varphi(x)| / \mathcal{K}(x)$ is bounded above on
$\mathbb{R}^d$. -/
def InWeightedBInfty (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  BddAbove (Set.range fun x => |φ x| / K x)

lemma inWeightedBInfty_def {K φ : EuclideanSpace ℝ (Fin d) → ℝ} :
    InWeightedBInfty K φ ↔ BddAbove (Set.range fun x => |φ x| / K x) := Iff.rfl

/-- Pointwise domination $|\varphi(x)| \le \|\varphi\|_{B^\infty(\mathcal{K})} \mathcal{K}(x)$ for
any function $\varphi \in B^\infty(\mathcal{K})$ when $\mathcal{K} \ge 1$. -/
lemma abs_le_weightedSupNorm_mul {K φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hK : ∀ x, 1 ≤ K x) (hφ : InWeightedBInfty K φ) (x : EuclideanSpace ℝ (Fin d)) :
    |φ x| ≤ weightedSupNorm K φ * K x := by
  have hKx : 0 < K x := lt_of_lt_of_le zero_lt_one (hK x)
  have hle : |φ x| / K x ≤ weightedSupNorm K φ := le_csSup hφ (mem_range_self x)
  exact (div_le_iff₀ hKx).mp hle

/-- Membership of $f : \mathbb{R}^d \to \mathbb{R}$ in the weighted smooth function space
$\mathscr{S}$ associated with a family of weights $(\mathcal{K}_n)_{n \in \mathbb{N}}$: $f$ is
$C^\infty$ and for every derivative order $k \in \mathbb{N}$ there exists $n \in \mathbb{N}$ such
that $\|D^k f(\cdot)\| \in B_n^\infty$. -/
def InWeightedSchwartz (K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧
    ∀ k : ℕ, ∃ n : ℕ, InWeightedBInfty (K n) (fun x => ‖iteratedFDeriv ℝ k f x‖)

lemma inWeightedSchwartz_def {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    InWeightedSchwartz K f ↔
      ContDiff ℝ ⊤ f ∧
        ∀ k : ℕ, ∃ n : ℕ, InWeightedBInfty (K n) (fun x => ‖iteratedFDeriv ℝ k f x‖) :=
  Iff.rfl

/-- Structural assumptions on a nondecreasing family of Lyapunov weights
$(\mathcal{K}_n)_{n \in \mathbb{N}}$ on $\mathbb{R}^d$ with respect to a measure $\mu$:
values in $[1, +\infty)$, monotonicity in $n$, linear growth domination, $L^1(\mu)$-integrability,
stability under products, stability under compositions with bounded positive multiples, and
coordinatewise monotonicity. -/
structure IsLyapunovFamily (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  one_le : ∀ n x, 1 ≤ K n x
  mono_index : ∀ n x, K n x ≤ K (n + 1) x
  linear_growth : ∃ n C, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * K n x
  integrable : ∀ n, Integrable (K n) μ
  prod_stable : ∀ n n', ∃ m C, 0 ≤ C ∧ ∀ x, K n x * K n' x ≤ C * K m x
  comp_stable : ∀ n n' αStar, 0 ≤ αStar →
    ∃ m C, 0 ≤ C ∧
      ∀ α ∈ Icc (0 : ℝ) αStar, ∀ x, K n (WithLp.toLp 2 (fun _ => α * K n' x)) ≤ C * K m x
  mono_coord : ∀ n (y z : EuclideanSpace ℝ (Fin d)), (∀ i, |y i| ≤ |z i|) → K n y ≤ K n z

/-- First-order initial-condition perturbation map $\Phi_\eta^1(x) = x + \eta \varphi_1(x)$. -/
noncomputable def firstOrderMap
    (φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + η • φ₁ x

@[simp]
lemma firstOrderMap_apply {φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    firstOrderMap φ₁ η x = x + η • φ₁ x := rfl

/-- Second-order initial-condition perturbation map
$\Phi_\eta^2(x) = x + \eta \varphi_1(x) + \eta^2 \varphi_2(x)$. -/
noncomputable def secondOrderMap
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (η : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + η • φ₁ x + (η ^ 2) • φ₂ x

@[simp]
lemma secondOrderMap_apply {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {η : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    secondOrderMap φ₁ φ₂ η x = x + η • φ₁ x + (η ^ 2) • φ₂ x := rfl

/-- Weak $L^2(\mu)$-adjoint formulation of the first-order perturbation PDE
$\nabla^* \varphi_1 = S$: for every $f \in \mathscr{S}$,
$\int_{\mathbb{R}^d} Df(x)(\varphi_1(x)) \, d\mu(x) = \int_{\mathbb{R}^d} f(x) S(x) \, d\mu(x)$. -/
def SolvesFirstOrderAdjointPDE (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, InWeightedSchwartz K f →
    ∫ x, fderiv ℝ f x (φ₁ x) ∂μ = ∫ x, f x * S x ∂μ

lemma solvesFirstOrderAdjointPDE_def {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ} {S : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    SolvesFirstOrderAdjointPDE μ K S φ₁ ↔
      ∀ f, InWeightedSchwartz K f → ∫ x, fderiv ℝ f x (φ₁ x) ∂μ = ∫ x, f x * S x ∂μ :=
  Iff.rfl

/-- Weak $L^2(\mu)$-adjoint formulation of the second-order perturbation PDE
$\nabla^* \varphi_2 = -\frac{1}{2} (\nabla^*)^2 : \varphi_1 \otimes \varphi_1$: for every
$f \in \mathscr{S}$,
$\int_{\mathbb{R}^d} \bigl(Df(x)(\varphi_2(x)) +
\tfrac{1}{2} D^2 f(x)(\varphi_1(x), \varphi_1(x))\bigr) \, d\mu(x) = 0$. -/
def SolvesSecondOrderAdjointPDE (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, InWeightedSchwartz K f →
    ∫ x, (fderiv ℝ f x (φ₂ x) +
      (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]) ∂μ = 0

lemma solvesSecondOrderAdjointPDE_def {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    SolvesSecondOrderAdjointPDE μ K φ₁ φ₂ ↔
      ∀ f, InWeightedSchwartz K f →
        ∫ x, (fderiv ℝ f x (φ₂ x) +
          (1 / 2 : ℝ) * iteratedFDeriv ℝ 2 f x ![φ₁ x, φ₁ x]) ∂μ = 0 :=
  Iff.rfl

/-- Exponential decay of a Markov semigroup $(P_t)_{t \ge 0}$ on zero-mean subspaces
$B_{n,0}^\infty$: for every $n \in \mathbb{N}$, there exist $L_n \ge 0$ and $\lambda_n > 0$ such
that $\|P_t \varphi\|_{B_n^\infty} \le L_n \mathrm{e}^{-\lambda_n t} \|\varphi\|_{B_n^\infty}$
for all $t \ge 0$ and all $\varphi \in B_{n,0}^\infty$. -/
def HasSemigroupDecay (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) : Prop :=
  ∀ n : ℕ, ∃ L lam : ℝ, 0 ≤ L ∧ 0 < lam ∧
    ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, InWeightedBInfty (K n) φ → IsZeroMean μ φ →
      ∀ t : ℝ, 0 ≤ t →
        InWeightedBInfty (K n) (P t φ) ∧
        weightedSupNorm (K n) (P t φ) ≤ L * Real.exp (-lam * t) * weightedSupNorm (K n) φ

/-- Invertibility of the infinitesimal generator $\mathcal{L}$ on $\mathscr{S}_0$ with Poisson
representation $-\mathcal{L}^{-1} \phi = \int_0^{+\infty} P_t \phi \, dt$: for every
$\phi \in \mathscr{S}_0$, there exists $\Psi \in \mathscr{S}_0$ solving $-\mathcal{L}\Psi = \phi$
and realizing the improper time integral of $P_t \phi$. -/
def IsGeneratorInvertible (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (K : ℕ → EuclideanSpace ℝ (Fin d) → ℝ)
    (P : ℝ → (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ))
    (L : (EuclideanSpace ℝ (Fin d) → ℝ) → (EuclideanSpace ℝ (Fin d) → ℝ)) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, InWeightedSchwartz K φ → IsZeroMean μ φ →
    ∃ Ψ : EuclideanSpace ℝ (Fin d) → ℝ, InWeightedSchwartz K Ψ ∧ IsZeroMean μ Ψ ∧
      (∀ x, -L Ψ x = φ x) ∧
      (∀ x, (∫ t in Ioi (0 : ℝ), P t φ x) = Ψ x)

end StateSpace

section Estimators

variable {Ω : Type*} {d : ℕ}

/-- Finite-time Green--Kubo Monte Carlo estimator
$\widehat{\rho}_{\mathrm{GK}}^{T,K}(\omega) =
\frac{1}{K} \sum_{k=1}^K \int_0^T R(X_t^k(\omega)) S(X_0^k(\omega)) \, dt$. -/
noncomputable def gkEstimator (R S : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (K : ℕ) (X : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, R (X k ω t) * S (X k ω 0)

lemma gkEstimator_def {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {K : ℕ} {X : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {ω : Ω} :
    gkEstimator R S T K X ω =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, R (X k ω t) * S (X k ω 0) :=
  rfl

/-- Naive transient relaxation-to-equilibrium estimator
$\widehat{\rho}_{\mathrm{trans}}^{T,K,\eta}(\omega) =
\frac{1}{\eta K} \sum_{k=1}^K \int_0^T R(X_t^{\eta,k}(\omega)) \, dt$. -/
noncomputable def transientEstimator (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (T η : ℝ) (K : ℕ) (X : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  (1 / (η * (K : ℝ))) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, R (X k ω t)

lemma transientEstimator_def {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {T η : ℝ} {K : ℕ} {X : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {ω : Ω} :
    transientEstimator R T η K X ω =
      (1 / (η * (K : ℝ))) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, R (X k ω t) :=
  rfl

/-- Transient-time correlation function (TTCF) estimator
$\widehat{\rho}_{\mathrm{TTCF}}^{T,K,\eta}(\omega) =
\frac{1}{K} \sum_{k=1}^K \int_0^T R(Y_t^{\eta,k}(\omega)) S(Y_0^{\eta,k}(\omega)) \, dt$. -/
noncomputable def ttcfEstimator (R S : EuclideanSpace ℝ (Fin d) → ℝ)
    (T : ℝ) (K : ℕ) (Y : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, R (Y k ω t) * S (Y k ω 0)

lemma ttcfEstimator_def {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {T : ℝ} {K : ℕ} {Y : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {ω : Ω} :
    ttcfEstimator R S T K Y ω =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, R (Y k ω t) * S (Y k ω 0) :=
  rfl

/-- Recentered transient-time correlation function estimator
$\widehat{\rho}_{\mathrm{center}}^{T,K,\eta}(\omega) =
\frac{1}{K} \sum_{k=1}^K \int_0^T (R(Y_t^{\eta,k}(\omega)) - \bar{R}_\eta)
S(Y_0^{\eta,k}(\omega)) \, dt$. -/
noncomputable def ttcfCenteredEstimator (R S : EuclideanSpace ℝ (Fin d) → ℝ)
    (Rbar T : ℝ) (K : ℕ) (Y : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, (R (Y k ω t) - Rbar) * S (Y k ω 0)

lemma ttcfCenteredEstimator_def {R S : EuclideanSpace ℝ (Fin d) → ℝ}
    {Rbar T : ℝ} {K : ℕ} {Y : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {ω : Ω} :
    ttcfCenteredEstimator R S Rbar T K Y ω =
      (1 / (K : ℝ)) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, (R (Y k ω t) - Rbar) * S (Y k ω 0) :=
  rfl

/-- Transient subtraction estimator with control variate trajectories $(Y_t^{0,k})_{t \ge 0}$:
$\widehat{\rho}_{\mathrm{sub}}^{T,K,\eta}(\omega) =
\frac{1}{\eta K} \sum_{k=1}^K \int_0^T (R(X_t^{\eta,k}(\omega)) - R(Y_t^{0,k}(\omega))) \, dt$. -/
noncomputable def transientSubtractionEstimator (R : EuclideanSpace ℝ (Fin d) → ℝ)
    (T η : ℝ) (K : ℕ) (X Y : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)) (ω : Ω) : ℝ :=
  (1 / (η * (K : ℝ))) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t))

lemma transientSubtractionEstimator_def {R : EuclideanSpace ℝ (Fin d) → ℝ}
    {T η : ℝ} {K : ℕ} {X Y : Fin K → Ω → ℝ → EuclideanSpace ℝ (Fin d)} {ω : Ω} :
    transientSubtractionEstimator R T η K X Y ω =
      (1 / (η * (K : ℝ))) * ∑ k : Fin K, ∫ t in Ioc (0 : ℝ) T, (R (X k ω t) - R (Y k ω t)) :=
  rfl

end Estimators

end Papers.arxiv_2410_00212
