module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orazbek Narbek, Samat A. Kassabek, Targyn
   Nauryz, "A collocation heat polynomials method for one-dimensional inverse Stefan problems",
   arXiv:2410.19397v1, https://arxiv.org/abs/2410.19397v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.HeatPolynomial.Basic
public import PaperLib.Analysis.PDE.HeatPolynomial.LateralCauchy
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# One-Dimensional One-Phase Direct and Inverse Stefan Problems

Formalization of Sections 1 and 2 of Orazbek Narbek, Samat A. Kassabek, and Targyn Nauryz,
*A collocation heat polynomials method for one-dimensional inverse Stefan problems*
(`arXiv:2410.19397v1`), built on `PaperLib.PDE` heat polynomials and lateral Cauchy uniqueness.

## Main declarations

- `Papers.arxiv_2410_19397.heatGeneratingKernel`, `Papers.arxiv_2410_19397.heatPolyApprox`,
  and `Papers.arxiv_2410_19397.reconstructedHeatFlux`: the Appell generating kernel
  $g(x, t, z; a) = \exp(x z + t a^2 z^2)$, finite heat-polynomial expansion
  $u_N(x, t) = \sum_{n=0}^N c_n v_n(x, t; a)$, and reconstructed left-boundary heat flux
  $P(t) = -\lambda \partial_x u(0, t)$, together with exact 1D heat equation verification
  (`deriv_time_heatGeneratingKernel_eq`, `deriv_time_heatPolyApprox_eq`).
- `Papers.arxiv_2410_19397.stefanOpenDomain`, `Papers.arxiv_2410_19397.stefanClosedDomain`,
  and `Papers.arxiv_2410_19397.stefanParabolicDomain`: the moving spatial-temporal heat
  conduction domains $D$, $\overline{D}$, and $D_T = \{(x, t) : 0 < x < s(t),\, 0 < t \le T\}$.
- `Papers.arxiv_2410_19397.IsOnePhaseStefanSolution` and
  `Papers.arxiv_2410_19397.IsInverseStefanSolution`: classical regularity and boundary-value
  predicates for the 1D one-phase direct and inverse Stefan problems (Eqs. (3)–(8)).
- `Papers.arxiv_2410_19397.inverseStefan_unique_on_closure` and
  `Papers.arxiv_2410_19397.inverseStefan_flux_unique`: uniqueness of the temperature distribution
  $u(x, t)$ on $\overline{D}$ and the reconstructed heat flux $P(t)$ on $(0, T]$ from prescribed
  moving boundary $s(t)$ and initial data $f(x)$.

## Source correspondence

* `Solution_of_the_inverse_Stefan_problems_by_HPM.tex`:
  * Section 1 (Eqs. (1)–(2)): `heatGeneratingKernel`, `deriv_time_heatGeneratingKernel_eq`.
  * Section 2 (Eqs. (3)–(8)): `stefanOpenDomain`, `stefanClosedDomain`, `stefanParabolicDomain`,
    `reconstructedHeatFlux`, `IsOnePhaseStefanSolution`, `IsInverseStefanSolution`,
    `inverseStefan_unique_on_closure`, `inverseStefan_flux_unique`.
  * Section 3 (heat-polynomial expansion display): `heatPolyApprox`,
    `deriv_time_heatPolyApprox_eq`.
-/

public section

noncomputable section

open scoped ContDiff

namespace Papers.arxiv_2410_19397

/-! ### Section 1: Heat Generating Kernel, Finite Approximations, and Boundary Flux -/

/-- The exponential heat generating kernel $g(x, t, z; a) = \exp(x z + t a^2 z^2)$ with thermal
diffusivity $a \in \mathbb{R}$. -/
def heatGeneratingKernel (a x t z : ℝ) : ℝ :=
  PaperLib.PDE.heatGenFun a x t z

theorem heatGeneratingKernel_def (a x t z : ℝ) :
    heatGeneratingKernel a x t z = PaperLib.PDE.heatGenFun a x t z := by
  rw [heatGeneratingKernel]

@[simp, grind =]
theorem heatGeneratingKernel_apply (a x t z : ℝ) :
    heatGeneratingKernel a x t z = Real.exp (x * z + t * a ^ 2 * z ^ 2) := by
  rw [heatGeneratingKernel_def, PaperLib.PDE.heatGenFun_def]

/-- The heat generating kernel satisfies the one-dimensional heat equation
$\partial_t g = a^2 \partial_{xx} g$ identically on $\mathbb{R}^2$. -/
theorem deriv_time_heatGeneratingKernel_eq (a x t z : ℝ) :
    deriv (fun τ ↦ heatGeneratingKernel a x τ z) t =
      a ^ 2 * iteratedDeriv 2 (fun y ↦ heatGeneratingKernel a y t z) x := by
  simp only [heatGeneratingKernel_def]
  exact PaperLib.PDE.deriv_time_heatGenFun_eq_sq_mul_iteratedDeriv_two_space a x t z

/-- Finite linear combination of Appell–Rosenbloom–Widder heat polynomials of degree at most $N$:
$u_N(x, t) = \sum_{n=0}^N c_n v_n(x, t; a)$. -/
def heatPolyApprox (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x t : ℝ) : ℝ :=
  PaperLib.PDE.heatPolyCombo a N c x t

theorem heatPolyApprox_def (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x t : ℝ) :
    heatPolyApprox a N c x t = PaperLib.PDE.heatPolyCombo a N c x t := by
  rw [heatPolyApprox]

@[simp, grind =]
theorem heatPolyApprox_apply (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x t : ℝ) :
    heatPolyApprox a N c x t =
      ∑ n ∈ Finset.range (N + 1), c n * PaperLib.PDE.heatPolynomial a n x t := by
  rw [heatPolyApprox_def, PaperLib.PDE.heatPolyCombo_def]

@[grind =]
theorem heatPolyApprox_zero_time (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x : ℝ) :
    heatPolyApprox a N c x 0 = ∑ n ∈ Finset.range (N + 1), c n * x ^ n := by
  rw [heatPolyApprox_def, PaperLib.PDE.heatPolyCombo_zero_time]

/-- Joint $C^\infty$ smoothness of any finite heat-polynomial approximation
$(x, t) \mapsto u_N(x, t)$ on $\mathbb{R}^2$. -/
theorem contDiff_heatPolyApprox (a : ℝ) (N : ℕ) (c : ℕ → ℝ) :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ heatPolyApprox a N c p.1 p.2) := by
  simp only [heatPolyApprox_def]
  exact PaperLib.PDE.contDiff_heatPolyCombo a N c

/-- Every finite heat-polynomial approximation $u_N(x, t) = \sum_{n=0}^N c_n v_n(x, t; a)$
satisfies the one-dimensional heat equation $\partial_t u_N = a^2 \partial_{xx} u_N$ identically on
$\mathbb{R}^2$. -/
theorem deriv_time_heatPolyApprox_eq (a : ℝ) (N : ℕ) (c : ℕ → ℝ) (x t : ℝ) :
    deriv (fun τ ↦ heatPolyApprox a N c x τ) t =
      a ^ 2 * iteratedDeriv 2 (fun y ↦ heatPolyApprox a N c y t) x := by
  simp only [heatPolyApprox_def]
  exact PaperLib.PDE.deriv_time_heatPolyCombo_eq a N c x t

/-- The reconstructed boundary heat flux $P(t) = -\lambda \partial_x u(0, t)$ at the fixed
boundary $x = 0$ with thermal conductivity $\lambda \in \mathbb{R}$. -/
def reconstructedHeatFlux (lam : ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) : ℝ :=
  -lam * deriv (fun y ↦ u (y, t)) 0

theorem reconstructedHeatFlux_def (lam : ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) :
    reconstructedHeatFlux lam u t = -lam * deriv (fun y ↦ u (y, t)) 0 := by
  rw [reconstructedHeatFlux]

@[simp, grind =]
theorem reconstructedHeatFlux_apply (lam : ℝ) (u : ℝ × ℝ → ℝ) (t : ℝ) :
    reconstructedHeatFlux lam u t = -lam * deriv (fun y ↦ u (y, t)) 0 := by
  rw [reconstructedHeatFlux_def]

/-! ### Section 2: Moving Heat-Conduction Domains and One-Phase Stefan Problems -/

/-- Open one-phase moving space-time domain
$D^\circ = \{(x, t) \in \mathbb{R}^2 : 0 < t < T,\; 0 < x < s(t)\}$. -/
def stefanOpenDomain (T : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  PaperLib.PDE.movingOpenDomain s T

theorem stefanOpenDomain_def (T : ℝ) (s : ℝ → ℝ) :
    stefanOpenDomain T s = PaperLib.PDE.movingOpenDomain s T := by
  rw [stefanOpenDomain]

@[simp, grind =]
theorem mem_stefanOpenDomain {T : ℝ} {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stefanOpenDomain T s ↔ p.2 ∈ Set.Ioo 0 T ∧ p.1 ∈ Set.Ioo 0 (s p.2) := by
  rw [stefanOpenDomain_def, PaperLib.PDE.mem_movingOpenDomain]

/-- Parabolic upper-closed moving domain
$D = \{(x, t) \in \mathbb{R}^2 : 0 < t \le T,\; 0 < x < s(t)\}$ from Eq. (3). -/
def stefanParabolicDomain (T : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Ioo 0 (s p.2)}

theorem stefanParabolicDomain_def (T : ℝ) (s : ℝ → ℝ) :
    stefanParabolicDomain T s = {p : ℝ × ℝ | p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Ioo 0 (s p.2)} := by
  rw [stefanParabolicDomain]

@[simp, grind =]
theorem mem_stefanParabolicDomain {T : ℝ} {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stefanParabolicDomain T s ↔ p.2 ∈ Set.Ioc 0 T ∧ p.1 ∈ Set.Ioo 0 (s p.2) := by
  rw [stefanParabolicDomain_def, Set.mem_ofPred_eq]

/-- Closed one-phase moving space-time domain
$\overline{D} = \{(x, t) \in \mathbb{R}^2 : 0 \le t \le T,\; 0 \le x \le s(t)\}$. -/
def stefanClosedDomain (T : ℝ) (s : ℝ → ℝ) : Set (ℝ × ℝ) :=
  PaperLib.PDE.movingClosedDomain s T

theorem stefanClosedDomain_def (T : ℝ) (s : ℝ → ℝ) :
    stefanClosedDomain T s = PaperLib.PDE.movingClosedDomain s T := by
  rw [stefanClosedDomain]

@[simp, grind =]
theorem mem_stefanClosedDomain {T : ℝ} {s : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ stefanClosedDomain T s ↔ p.2 ∈ Set.Icc 0 T ∧ p.1 ∈ Set.Icc 0 (s p.2) := by
  rw [stefanClosedDomain_def, PaperLib.PDE.mem_movingClosedDomain]

theorem stefanOpenDomain_subset_stefanParabolicDomain (T : ℝ) (s : ℝ → ℝ) :
    stefanOpenDomain T s ⊆ stefanParabolicDomain T s := fun _ hp ↦ by
  rw [mem_stefanOpenDomain] at hp
  rw [mem_stefanParabolicDomain]
  exact ⟨Set.Ioo_subset_Ioc_self hp.1, hp.2⟩

theorem stefanParabolicDomain_subset_stefanClosedDomain (T : ℝ) (s : ℝ → ℝ) :
    stefanParabolicDomain T s ⊆ stefanClosedDomain T s := fun _ hp ↦ by
  rw [mem_stefanParabolicDomain] at hp
  rw [mem_stefanClosedDomain]
  exact ⟨Set.Ioc_subset_Icc_self hp.1, Set.Ioo_subset_Icc_self hp.2⟩

/-- Classical solution predicate for the one-dimensional one-phase direct Stefan problem
(Eqs. (3)–(8)):
- `0 < T`, `a ≠ 0`, `lam ≠ 0`, `s ∈ C^1([0, T])`, `s(t) > 0` on `[0, T]`, and `s(0) = s₀`
  (Eq. (8));
- `u` is continuous on $\overline{D}$, $C^1$ in $x$ up to $x = s(t)$ for $0 < t \le T$, and
  possesses continuous derivatives $\partial_t u$ and $\partial_{xx} u$ on $D^\circ$;
- Heat equation (Eq. (3)): $\partial_t u(x, t) = a^2 \partial_{xx} u(x, t)$ on $D^\circ$;
- Initial condition (Eq. (4)): $u(x, 0) = f(x)$ on $[0, s(0)]$;
- Fixed-boundary Neumann flux (Eq. (5)): $-\lambda \partial_x u(0, t) = P(t)$ for $0 < t \le T$;
- Moving-boundary Dirichlet condition (Eq. (6)): $u(s(t), t) = u^*$ for $0 < t \le T$;
- Moving-boundary Stefan condition (Eq. (7)): $-\lambda \partial_x u(s(t), t) = L \gamma s'(t)$
  for $0 < t \le T$. -/
def IsOnePhaseStefanSolution (a lam L gamma T s₀ uStar : ℝ)
    (s f P : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ a ≠ 0 ∧ lam ≠ 0 ∧
  ContDiffOn ℝ 1 s (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Icc 0 T, 0 < s t) ∧
  s 0 = s₀ ∧
  ContinuousOn u (stefanClosedDomain T s) ∧
  (∀ p ∈ stefanOpenDomain T s, DifferentiableAt ℝ (fun τ ↦ u (p.1, τ)) p.2) ∧
  (∀ p ∈ stefanOpenDomain T s, ContDiffAt ℝ 2 (fun y ↦ u (y, p.2)) p.1) ∧
  (∀ p ∈ stefanOpenDomain T s,
    deriv (fun τ ↦ u (p.1, τ)) p.2 = a ^ 2 * iteratedDeriv 2 (fun y ↦ u (y, p.2)) p.1) ∧
  (∀ x ∈ Set.Icc 0 (s 0), u (x, 0) = f x) ∧
  (∀ t ∈ Set.Ioc 0 T,
    DifferentiableAt ℝ (fun y ↦ u (y, t)) 0 ∧ -lam * deriv (fun y ↦ u (y, t)) 0 = P t) ∧
  (∀ t ∈ Set.Ioc 0 T, u (s t, t) = uStar) ∧
  (∀ t ∈ Set.Ioc 0 T,
    HasDerivWithinAt (fun y ↦ u (y, t)) (-(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t)
      (Set.Iic (s t)) (s t))

theorem isOnePhaseStefanSolution_def (a lam L gamma T s₀ uStar : ℝ)
    (s f P : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsOnePhaseStefanSolution a lam L gamma T s₀ uStar s f P u =
      (0 < T ∧ a ≠ 0 ∧ lam ≠ 0 ∧
      ContDiffOn ℝ 1 s (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < s t) ∧
      s 0 = s₀ ∧
      ContinuousOn u (stefanClosedDomain T s) ∧
      (∀ p ∈ stefanOpenDomain T s, DifferentiableAt ℝ (fun τ ↦ u (p.1, τ)) p.2) ∧
      (∀ p ∈ stefanOpenDomain T s, ContDiffAt ℝ 2 (fun y ↦ u (y, p.2)) p.1) ∧
      (∀ p ∈ stefanOpenDomain T s,
        deriv (fun τ ↦ u (p.1, τ)) p.2 = a ^ 2 * iteratedDeriv 2 (fun y ↦ u (y, p.2)) p.1) ∧
      (∀ x ∈ Set.Icc 0 (s 0), u (x, 0) = f x) ∧
      (∀ t ∈ Set.Ioc 0 T,
        DifferentiableAt ℝ (fun y ↦ u (y, t)) 0 ∧ -lam * deriv (fun y ↦ u (y, t)) 0 = P t) ∧
      (∀ t ∈ Set.Ioc 0 T, u (s t, t) = uStar) ∧
      (∀ t ∈ Set.Ioc 0 T,
        HasDerivWithinAt (fun y ↦ u (y, t)) (-(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t)
          (Set.Iic (s t)) (s t))) := by
  rw [IsOnePhaseStefanSolution]

/-- Solution predicate for the one-dimensional one-phase **inverse Stefan problem** (Section 2):
given a prescribed moving boundary $s(t) \in C^1([0, T])$ with $s(t) > 0$, $s(0) = s_0$, initial
data $f(x)$, and moving-boundary data $(u^*, L \gamma s'(t))$, $u(x, t)$ satisfies Eqs. (3), (4),
(6), (7), and (8), with reconstructed left-boundary heat flux
$P(t) = -\lambda \partial_x u(0, t)$. -/
def IsInverseStefanSolution (a lam L gamma T s₀ uStar : ℝ)
    (s f : ℝ → ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  0 < T ∧ a ≠ 0 ∧ lam ≠ 0 ∧
  ContDiffOn ℝ 1 s (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Icc 0 T, 0 < s t) ∧
  s 0 = s₀ ∧
  ContinuousOn u (stefanClosedDomain T s) ∧
  (∀ p ∈ stefanOpenDomain T s, DifferentiableAt ℝ (fun τ ↦ u (p.1, τ)) p.2) ∧
  (∀ p ∈ stefanOpenDomain T s, ContDiffAt ℝ 2 (fun y ↦ u (y, p.2)) p.1) ∧
  (∀ p ∈ stefanOpenDomain T s,
    deriv (fun τ ↦ u (p.1, τ)) p.2 = a ^ 2 * iteratedDeriv 2 (fun y ↦ u (y, p.2)) p.1) ∧
  (∀ x ∈ Set.Icc 0 (s 0), u (x, 0) = f x) ∧
  (∀ t ∈ Set.Ioc 0 T, u (s t, t) = uStar) ∧
  (∀ t ∈ Set.Ioc 0 T,
    HasDerivWithinAt (fun y ↦ u (y, t)) (-(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t)
      (Set.Iic (s t)) (s t))

theorem isInverseStefanSolution_def (a lam L gamma T s₀ uStar : ℝ)
    (s f : ℝ → ℝ) (u : ℝ × ℝ → ℝ) :
    IsInverseStefanSolution a lam L gamma T s₀ uStar s f u =
      (0 < T ∧ a ≠ 0 ∧ lam ≠ 0 ∧
      ContDiffOn ℝ 1 s (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, 0 < s t) ∧
      s 0 = s₀ ∧
      ContinuousOn u (stefanClosedDomain T s) ∧
      (∀ p ∈ stefanOpenDomain T s, DifferentiableAt ℝ (fun τ ↦ u (p.1, τ)) p.2) ∧
      (∀ p ∈ stefanOpenDomain T s, ContDiffAt ℝ 2 (fun y ↦ u (y, p.2)) p.1) ∧
      (∀ p ∈ stefanOpenDomain T s,
        deriv (fun τ ↦ u (p.1, τ)) p.2 = a ^ 2 * iteratedDeriv 2 (fun y ↦ u (y, p.2)) p.1) ∧
      (∀ x ∈ Set.Icc 0 (s 0), u (x, 0) = f x) ∧
      (∀ t ∈ Set.Ioc 0 T, u (s t, t) = uStar) ∧
      (∀ t ∈ Set.Ioc 0 T,
        HasDerivWithinAt (fun y ↦ u (y, t)) (-(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t)
          (Set.Iic (s t)) (s t))) := by
  rw [IsInverseStefanSolution]

/-- Any direct one-phase Stefan solution is in particular an inverse one-phase Stefan solution. -/
theorem IsOnePhaseStefanSolution.isInverseStefanSolution
    {a lam L gamma T s₀ uStar : ℝ} {s f P : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsOnePhaseStefanSolution a lam L gamma T s₀ uStar s f P u) :
    IsInverseStefanSolution a lam L gamma T s₀ uStar s f u := by
  rw [isOnePhaseStefanSolution_def] at hu
  rw [isInverseStefanSolution_def]
  rcases hu with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, _, h13, h14⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, h14⟩

/-- Conversely, an inverse one-phase Stefan solution differentiable at $x = 0$ solves the direct
Stefan problem with reconstructed heat flux $P(t) = -\lambda \partial_x u(0, t)$. -/
theorem IsInverseStefanSolution.isOnePhaseStefanSolution_reconstructedFlux
    {a lam L gamma T s₀ uStar : ℝ} {s f : ℝ → ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u)
    (hdiff0 : ∀ t ∈ Set.Ioc 0 T, DifferentiableAt ℝ (fun y ↦ u (y, t)) 0) :
    IsOnePhaseStefanSolution a lam L gamma T s₀ uStar s f (reconstructedHeatFlux lam u) u := by
  rw [isInverseStefanSolution_def] at hu
  rw [isOnePhaseStefanSolution_def]
  rcases hu with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    fun t ht ↦ ⟨hdiff0 t ht, rfl⟩, h12, h13⟩

/-- **Uniqueness of the inverse one-phase Stefan temperature distribution**: for prescribed moving
boundary $s(t)$ and initial/lateral data, any two inverse Stefan solutions $u_1, u_2$ coincide
identically throughout $\overline{D}$. -/
theorem inverseStefan_unique_on_closure
    {a lam L gamma T s₀ uStar : ℝ} {s f : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u₁)
    (hu₂ : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u₂) :
    ∀ p ∈ stefanClosedDomain T s, u₁ p = u₂ p := by
  rw [isInverseStefanSolution_def] at hu₁ hu₂
  rcases hu₁ with
    ⟨hT, ha, _, hs_c1, hs_pos, _, hu₁_cont, hu₁_t, hu₁_x, hu₁_pde, _, hu₁_dir, hu₁_neu⟩
  rcases hu₂ with ⟨_, _, _, _, _, _, hu₂_cont, hu₂_t, hu₂_x, hu₂_pde, _, hu₂_dir, hu₂_neu⟩
  have hs_cont : ContinuousOn s (Set.Icc 0 T) := hs_c1.continuousOn
  have hs_diff : DifferentiableOn ℝ s (Set.Ioo 0 T) :=
    (hs_c1.differentiableOn one_ne_zero).mono Set.Ioo_subset_Icc_self
  have h_eq := PaperLib.PDE.eqOn_movingClosedDomain_of_lateral_cauchy hT ha hs_cont hs_diff
    hs_pos
    (u₁ := fun x t ↦ u₁ (x, t)) (u₂ := fun x t ↦ u₂ (x, t))
    hu₁_cont hu₂_cont hu₁_t hu₂_t hu₁_x hu₂_x
    hu₁_pde hu₂_pde
    (fun t ht ↦ (hu₁_dir t (Set.Ioo_subset_Ioc_self ht)).trans
      (hu₂_dir t (Set.Ioo_subset_Ioc_self ht)).symm)
    (fun t ht ↦ ⟨-(L * gamma / lam) * derivWithin s (Set.Icc 0 T) t,
      hu₁_neu t (Set.Ioo_subset_Ioc_self ht), hu₂_neu t (Set.Ioo_subset_Ioc_self ht)⟩)
  exact fun p hp ↦ h_eq p hp

/-- **Uniqueness of the one-sided boundary heat flux**: any two inverse one-phase Stefan
solutions with the same moving boundary $s(t)$ and boundary data yield identical right-hand
spatial flux $-\lambda \partial_x^+ u_1(0, t) = -\lambda \partial_x^+ u_2(0, t)$ for all
$t \in (0, T)$. -/
theorem inverseStefan_oneSidedFlux_unique
    {a lam L gamma T s₀ uStar : ℝ} {s f : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u₁)
    (hu₂ : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u₂)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    -lam * derivWithin (fun y ↦ u₁ (y, t)) (Set.Ici 0) 0 =
      -lam * derivWithin (fun y ↦ u₂ (y, t)) (Set.Ici 0) 0 := by
  have heq := inverseStefan_unique_on_closure hu₁ hu₂
  have hs_pos : 0 < s t := by
    rw [isInverseStefanSolution_def] at hu₁
    exact hu₁.2.2.2.2.1 t (Set.Ioo_subset_Icc_self ht)
  have h_ev : (fun y ↦ u₁ (y, t)) =ᶠ[nhdsWithin 0 (Set.Ici 0)] (fun y ↦ u₂ (y, t)) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hs_pos), self_mem_nhdsWithin] with y hy_lt hy0
    exact heq (y, t) (mem_stefanClosedDomain.mpr ⟨Set.Ioo_subset_Icc_self ht, ⟨hy0, hy_lt.le⟩⟩)
  have h0_eq : u₁ (0, t) = u₂ (0, t) :=
    heq (0, t) (mem_stefanClosedDomain.mpr ⟨Set.Ioo_subset_Icc_self ht, ⟨le_rfl, hs_pos.le⟩⟩)
  rw [h_ev.derivWithin_eq]
  exact h0_eq

/-- **Uniqueness of the reconstructed heat flux**: any two inverse one-phase Stefan solutions
differentiable up to $x = 0$ with the same moving boundary $s(t)$ and boundary data yield
identical left-boundary heat flux $P_1(t) = P_2(t)$ for all $t \in (0, T)$. -/
theorem inverseStefan_flux_unique
    {a lam L gamma T s₀ uStar : ℝ} {s f : ℝ → ℝ} {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u₁)
    (hu₂ : IsInverseStefanSolution a lam L gamma T s₀ uStar s f u₂)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T)
    (hdiff₁ : DifferentiableAt ℝ (fun y ↦ u₁ (y, t)) 0)
    (hdiff₂ : DifferentiableAt ℝ (fun y ↦ u₂ (y, t)) 0) :
    reconstructedHeatFlux lam u₁ t = reconstructedHeatFlux lam u₂ t := by
  rw [reconstructedHeatFlux_apply, reconstructedHeatFlux_apply,
    ← (hdiff₁.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici 0),
    ← (hdiff₂.hasDerivAt.hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ici 0)]
  exact inverseStefan_oneSidedFlux_unique hu₁ hu₂ ht

end Papers.arxiv_2410_19397
