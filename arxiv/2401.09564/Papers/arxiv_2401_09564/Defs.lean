module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Alonso-Orán, Rafael
   Granero-Belinchón, "Well-posedness and decay for a nonlinear propagation wave model in
   atmospheric flows", arXiv:2401.09564, https://arxiv.org/abs/2401.09564. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Domain, Operators, and Solution Notions for the Atmospheric Morning-Glory Wave Model

This module formalizes the geometric domain, differential operators, nonlocal vertical-integration
operator `T`, Sobolev and Lebesgue energy functionals, and classical/strong solution structure for
the nonlinear atmospheric wave propagation model studied in Diego Alonso-Orán and Rafael
Granero-Belinchón, *Well-posedness and decay for a nonlinear propagation wave model in atmospheric
flows*, `arXiv:2401.09564v1`.

## Main declarations

* `Papers.arxiv_2401_09564.channelDomain`: the fundamental spatial domain
  $\Omega = (0, 2\pi) \times (0, 1)$.
* `Papers.arxiv_2401_09564.closedChannelDomain`: the closed spatial fundamental domain
  $\overline{\Omega} = [0, 2\pi] \times [0, 1]$.
* `Papers.arxiv_2401_09564.IsXPeriodic`: $2\pi$-periodicity in the horizontal coordinate $x$.
* `Papers.arxiv_2401_09564.HasChannelDirichletBC`: homogeneous Dirichlet boundary condition
  $u(x, 0) = u(x, 1) = 0$ on $\partial \Omega$.
* `Papers.arxiv_2401_09564.channelIntegral`: spatial integral $\int_0^{2\pi} \int_0^1 f(x, y)$
  over $\Omega$.
* `Papers.arxiv_2401_09564.HasZeroMean`: zero-mean condition $\int_\Omega f(z) \, dz = 0$.
* `Papers.arxiv_2401_09564.partX`, `Papers.arxiv_2401_09564.partY`,
  `Papers.arxiv_2401_09564.partXX`, `Papers.arxiv_2401_09564.partYY`,
  `Papers.arxiv_2401_09564.partXY`, `Papers.arxiv_2401_09564.laplacian2D`: spatial partial
  derivatives and 2D Laplacian on $\Omega$.
* `Papers.arxiv_2401_09564.nonlocalT`: the nonlocal operator
  $Tf(x, y) = \int_0^y \partial_x f(x, \xi) \, d\xi$.
* `Papers.arxiv_2401_09564.l2Inner`, `Papers.arxiv_2401_09564.l2NormSq`,
  `Papers.arxiv_2401_09564.dotH1NormSq`, `Papers.arxiv_2401_09564.h1NormSq`,
  `Papers.arxiv_2401_09564.dotH2NormSq`, `Papers.arxiv_2401_09564.h2NormSq`,
  `Papers.arxiv_2401_09564.l4NormPow4`, `Papers.arxiv_2401_09564.linfNorm`: spatial norms and
  energy functionals on $\Omega$.
* `Papers.arxiv_2401_09564.IsAtmosphericWaveSolution`,
  `Papers.arxiv_2401_09564.IsPositiveTimeClassicalSol`,
  `Papers.arxiv_2401_09564.HasGlobalH1L2H2Regularity`: solution predicates and global energy
  regularity for the reduced initial-boundary value problem Eqs. (5a)–(5b) and (6).

## Source correspondence

* Eqs. (1)–(3) (`main.tex`:147–165): incompressible 2D atmospheric velocity-forcing system and
  recovery $v = -Tu$.
* Eqs. (4), (5a)–(5b), and (6) (`main.tex`:172–193): nonlocal operator $T$ and reduced
  initial-boundary value problem.
* Subsection *Notation* (`main.tex`:213–217): $L^2$ inner product and inhomogeneous/homogeneous
  Sobolev norms $H^m(\Omega)$, $\dot{H}^m(\Omega)$.
-/

public section

namespace Papers.arxiv_2401_09564

open MeasureTheory Set Real intervalIntegral Topology

/-! ### Spatial Channel Domain and Boundary Conditions -/

/-- The open two-dimensional periodic channel fundamental domain
$\Omega = (0, 2\pi) \times (0, 1)$. -/
noncomputable def channelDomain : Set (ℝ × ℝ) :=
  Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1

theorem channelDomain_def :
    channelDomain = Ioo (0 : ℝ) (2 * π) ×ˢ Ioo (0 : ℝ) 1 := by
  rfl

@[simp]
theorem mem_channelDomain_iff {z : ℝ × ℝ} :
    z ∈ channelDomain ↔ (0 < z.1 ∧ z.1 < 2 * π) ∧ (0 < z.2 ∧ z.2 < 1) := by
  rfl

/-- The closed two-dimensional periodic channel fundamental domain
$\overline{\Omega} = [0, 2\pi] \times [0, 1]$. -/
noncomputable def closedChannelDomain : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1

theorem closedChannelDomain_def :
    closedChannelDomain = Icc (0 : ℝ) (2 * π) ×ˢ Icc (0 : ℝ) 1 := by
  rfl

@[simp]
theorem mem_closedChannelDomain_iff {z : ℝ × ℝ} :
    z ∈ closedChannelDomain ↔ (0 ≤ z.1 ∧ z.1 ≤ 2 * π) ∧ (0 ≤ z.2 ∧ z.2 ≤ 1) := by
  rfl

/-- The closed channel fundamental domain $\overline{\Omega} = [0, 2\pi] \times [0, 1]$ is
nonempty. -/
theorem closedChannelDomain_nonempty : closedChannelDomain.Nonempty := by
  refine ⟨(0, 0), ?_⟩
  rw [mem_closedChannelDomain_iff]
  refine ⟨⟨le_rfl, by positivity⟩, ⟨le_rfl, zero_le_one⟩⟩

/-- The open channel fundamental domain $\Omega = (0, 2\pi) \times (0, 1)$ is nonempty. -/
theorem channelDomain_nonempty : channelDomain.Nonempty := by
  refine ⟨(π, 1 / 2), ?_⟩
  rw [mem_channelDomain_iff]
  refine ⟨⟨pi_pos, by linarith [pi_pos]⟩, ⟨by norm_num, by norm_num⟩⟩

/-- The open channel domain $\Omega$ is contained in $\overline{\Omega}$. -/
theorem channelDomain_subset_closedChannelDomain :
    channelDomain ⊆ closedChannelDomain := by
  intro z hz
  rw [mem_channelDomain_iff] at hz
  rw [mem_closedChannelDomain_iff]
  exact ⟨⟨le_of_lt hz.1.1, le_of_lt hz.1.2⟩, ⟨le_of_lt hz.2.1, le_of_lt hz.2.2⟩⟩

/-- The closed channel fundamental domain $\overline{\Omega} = [0, 2\pi] \times [0, 1]$ is
compact. -/
theorem isCompact_closedChannelDomain : IsCompact closedChannelDomain :=
  isCompact_Icc.prod isCompact_Icc

/-- A function $f : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ is $2\pi$-periodic in the
horizontal variable $x$. -/
def IsXPeriodic (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, f (x + 2 * π, y) = f (x, y)

theorem isXPeriodic_def (f : ℝ × ℝ → ℝ) :
    IsXPeriodic f = ∀ x y : ℝ, f (x + 2 * π, y) = f (x, y) := by
  rfl

@[simp]
theorem isXPeriodic_iff {f : ℝ × ℝ → ℝ} :
    IsXPeriodic f ↔ ∀ x y : ℝ, f (x + 2 * π, y) = f (x, y) := by
  rfl

/-- A horizontally $2\pi$-periodic function takes equal values at $x = 0$ and $x = 2\pi$. -/
theorem IsXPeriodic.eval_two_pi {f : ℝ × ℝ → ℝ} (hf : IsXPeriodic f) (y : ℝ) :
    f (2 * π, y) = f (0, y) := by
  simpa using hf 0 y

/-- Homogeneous Dirichlet boundary condition $f(x, 0) = 0$ and $f(x, 1) = 0$ on the top and bottom
walls $\partial \Omega = \mathbb{T} \times \{0, 1\}$ (equation `\label{bc:3}`). -/
def HasChannelDirichletBC (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ, f (x, 0) = 0 ∧ f (x, 1) = 0

theorem hasChannelDirichletBC_def (f : ℝ × ℝ → ℝ) :
    HasChannelDirichletBC f = ∀ x : ℝ, f (x, 0) = 0 ∧ f (x, 1) = 0 := by
  rfl

@[simp]
theorem hasChannelDirichletBC_iff {f : ℝ × ℝ → ℝ} :
    HasChannelDirichletBC f ↔ ∀ x : ℝ, f (x, 0) = 0 ∧ f (x, 1) = 0 := by
  rfl

theorem HasChannelDirichletBC.eval_zero {f : ℝ × ℝ → ℝ} (hf : HasChannelDirichletBC f) (x : ℝ) :
    f (x, 0) = 0 :=
  (hf x).1

theorem HasChannelDirichletBC.eval_one {f : ℝ × ℝ → ℝ} (hf : HasChannelDirichletBC f) (x : ℝ) :
    f (x, 1) = 0 :=
  (hf x).2

/-- Boundary condition $v(x, 0) = 0$ on the bottom wall $\{y = 0\}$ (equation `\label{bc:eq1}`b). -/
def HasBottomZeroBC (v : ℝ × ℝ → ℝ) : Prop :=
  ∀ x : ℝ, v (x, 0) = 0

theorem hasBottomZeroBC_def (v : ℝ × ℝ → ℝ) :
    HasBottomZeroBC v = ∀ x : ℝ, v (x, 0) = 0 := by
  rfl

@[simp]
theorem hasBottomZeroBC_iff {v : ℝ × ℝ → ℝ} :
    HasBottomZeroBC v ↔ ∀ x : ℝ, v (x, 0) = 0 := by
  rfl

/-! ### Spatial Integration and Zero-Mean Condition -/

/-- Spatial integral over the channel domain $\Omega = \mathbb{T} \times (0, 1)$,
defined as $\int_0^{2\pi} \left(\int_0^1 f(x, y) \, dy\right) dx$. -/
noncomputable def channelIntegral (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..1, f (x, y)

theorem channelIntegral_def (f : ℝ × ℝ → ℝ) :
    channelIntegral f = ∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..1, f (x, y) := by
  rfl

@[simp]
theorem channelIntegral_zero : channelIntegral (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [channelIntegral]

theorem channelIntegral_const_mul (c : ℝ) (f : ℝ × ℝ → ℝ) :
    channelIntegral (fun z ↦ c * f z) = c * channelIntegral f := by
  simp only [channelIntegral, intervalIntegral.integral_const_mul]

/-- A function $f$ on $\Omega$ has zero spatial mean if $\int_\Omega f(z) \, dz = 0$. -/
def HasZeroMean (f : ℝ × ℝ → ℝ) : Prop :=
  channelIntegral f = 0

theorem hasZeroMean_def (f : ℝ × ℝ → ℝ) :
    HasZeroMean f = (channelIntegral f = 0) := by
  rfl

@[simp]
theorem hasZeroMean_iff {f : ℝ × ℝ → ℝ} :
    HasZeroMean f ↔ channelIntegral f = 0 := by
  rfl

theorem hasZeroMean_zero : HasZeroMean (fun _ ↦ (0 : ℝ)) := by
  simp [HasZeroMean]

/-! ### Differential Operators and Nonlocal Operator `T` -/

/-- Partial derivative $\partial_x f(x, y)$ with respect to the horizontal coordinate $x$. -/
noncomputable def partX (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ f (x, z.2)) z.1

theorem partX_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partX f z = deriv (fun x ↦ f (x, z.2)) z.1 := by
  rfl

@[simp]
theorem partX_zero : partX (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  ext z
  simp [partX]

/-- Partial derivative $\partial_y f(x, y)$ with respect to the vertical coordinate $y$. -/
noncomputable def partY (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun y ↦ f (z.1, y)) z.2

theorem partY_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partY f z = deriv (fun y ↦ f (z.1, y)) z.2 := by
  rfl

@[simp]
theorem partY_zero : partY (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  ext z
  simp [partY]

/-- Second partial derivative $\partial_{xx} f(x, y)$. -/
noncomputable def partXX (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partX (partX f) z

theorem partXX_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partXX f z = partX (partX f) z := by
  rfl

/-- Second partial derivative $\partial_{yy} f(x, y)$. -/
noncomputable def partYY (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partY (partY f) z

theorem partYY_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partYY f z = partY (partY f) z := by
  rfl

/-- Mixed second partial derivative $\partial_{xy} f(x, y) = \partial_x (\partial_y f)(x, y)$. -/
noncomputable def partXY (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partX (partY f) z

theorem partXY_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    partXY f z = partX (partY f) z := by
  rfl

/-- Two-dimensional Laplacian $\Delta f = \partial_{xx} f + \partial_{yy} f$. -/
noncomputable def laplacian2D (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  partXX f z + partYY f z

theorem laplacian2D_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    laplacian2D f z = partXX f z + partYY f z := by
  rfl

@[simp]
theorem laplacian2D_zero : laplacian2D (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  ext z
  simp [laplacian2D, partXX, partYY]

/-- Time derivative $\partial_t u(t, z)$ of a time-dependent scalar field $u : \mathbb{R} \to
(\mathbb{R} \times \mathbb{R}) \to \mathbb{R}$. -/
noncomputable def partT (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) : ℝ :=
  deriv (fun s ↦ u s z) t

theorem partT_def (u : ℝ → ℝ × ℝ → ℝ) (t : ℝ) (z : ℝ × ℝ) :
    partT u t z = deriv (fun s ↦ u s z) t := by
  rfl

/-- The nonlocal vertical integration operator
$Tf(x, y) := \int_0^y \partial_x f(x, \xi) \, d\xi$ (equations (4b) and `\label{eq:new32}`). -/
noncomputable def nonlocalT (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  ∫ ξ in (0 : ℝ)..z.2, partX f (z.1, ξ)

theorem nonlocalT_def (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    nonlocalT f z = ∫ ξ in (0 : ℝ)..z.2, partX f (z.1, ξ) := by
  rfl

@[simp]
theorem nonlocalT_at_zero (f : ℝ × ℝ → ℝ) (x : ℝ) :
    nonlocalT f (x, 0) = 0 := by
  simp [nonlocalT]

@[simp]
theorem nonlocalT_zero : nonlocalT (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
  ext z
  simp [nonlocalT]

/-- The vertical velocity $v(x, y) := -Tu(x, y)$ recovered from the incompressibility condition
$u_x + v_y = 0$ and bottom boundary condition $v(x, 0) = 0$ (`main.tex`:171). -/
noncomputable def recoveredVerticalVel (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  -nonlocalT u z

theorem recoveredVerticalVel_def (u : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    recoveredVerticalVel u z = -nonlocalT u z := by
  rfl

theorem recoveredVerticalVel_hasBottomZeroBC (u : ℝ × ℝ → ℝ) :
    HasBottomZeroBC (recoveredVerticalVel u) := by
  intro x
  simp [recoveredVerticalVel]

/-- By the Fundamental Theorem of Calculus, $\partial_y (Tf)(x, y) = \partial_x f(x, y)$ whenever
$\xi \mapsto \partial_x f(x, \xi)$ is continuous (`main.tex`:171–174). -/
theorem partY_nonlocalT {f : ℝ × ℝ → ℝ} (z : ℝ × ℝ)
    (hcont : Continuous fun ξ ↦ partX f (z.1, ξ)) :
    partY (nonlocalT f) z = partX f z := by
  have hderiv : HasDerivAt (fun y ↦ nonlocalT f (z.1, y)) (partX f z) z.2 :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 z.2)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 z.2))
      hcont.continuousAt
  exact hderiv.deriv

/-- The horizontal velocity $u$ and the recovered vertical velocity $v = -Tu$ satisfy the
incompressibility equation $\partial_x u + \partial_y v = 0$ (equation `\label{eq:1}`b). -/
theorem incompressibility_recoveredVerticalVel {u : ℝ × ℝ → ℝ} (z : ℝ × ℝ)
    (hcont : Continuous fun ξ ↦ partX u (z.1, ξ)) :
    partX u z + partY (recoveredVerticalVel u) z = 0 := by
  have hderiv : HasDerivAt (fun y ↦ nonlocalT u (z.1, y)) (partX u z) z.2 :=
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 z.2)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 z.2))
      hcont.continuousAt
  have hneg : deriv (fun y ↦ -nonlocalT u (z.1, y)) z.2 = -partX u z :=
    (HasDerivAt.neg hderiv).deriv
  change partX u z + deriv (fun y ↦ -nonlocalT u (z.1, y)) z.2 = 0
  rw [hneg]
  ring

/-! ### Spatial Norms and Sobolev Energy Functionals -/

/-- The $L^2(\Omega)$ inner product $(f, g) = \int_\Omega f(z) g(z) \, dz$ (`main.tex`:214). -/
noncomputable def l2Inner (f g : ℝ × ℝ → ℝ) : ℝ :=
  channelIntegral (fun z ↦ f z * g z)

theorem l2Inner_def (f g : ℝ × ℝ → ℝ) :
    l2Inner f g = channelIntegral (fun z ↦ f z * g z) := by
  rfl

theorem l2Inner_comm (f g : ℝ × ℝ → ℝ) :
    l2Inner f g = l2Inner g f := by
  simp only [l2Inner, mul_comm]

/-- The squared $L^2(\Omega)$ norm $\|f\|_{L^2(\Omega)}^2 = \int_\Omega f(z)^2 \, dz$. -/
noncomputable def l2NormSq (f : ℝ × ℝ → ℝ) : ℝ :=
  channelIntegral (fun z ↦ f z ^ 2)

theorem l2NormSq_def (f : ℝ × ℝ → ℝ) :
    l2NormSq f = channelIntegral (fun z ↦ f z ^ 2) := by
  rfl

theorem l2NormSq_eq_l2Inner (f : ℝ × ℝ → ℝ) :
    l2NormSq f = l2Inner f f := by
  simp only [l2NormSq, l2Inner, sq]

@[simp]
theorem l2NormSq_zero : l2NormSq (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [l2NormSq]

theorem l2NormSq_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ l2NormSq f := by
  rw [l2NormSq_def, channelIntegral_def]
  refine intervalIntegral.integral_nonneg (by positivity) fun x _ ↦ ?_
  exact intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ sq_nonneg (f (x, y))

/-- The $L^2(\Omega)$ norm $\|f\|_{L^2(\Omega)} = \sqrt{\|f\|_{L^2(\Omega)}^2}$. -/
noncomputable def l2Norm (f : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (l2NormSq f)

theorem l2Norm_def (f : ℝ × ℝ → ℝ) :
    l2Norm f = Real.sqrt (l2NormSq f) := by
  rfl

@[simp]
theorem l2Norm_zero : l2Norm (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [l2Norm]

theorem l2Norm_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ l2Norm f :=
  Real.sqrt_nonneg _

@[simp]
theorem sq_l2Norm (f : ℝ × ℝ → ℝ) : l2Norm f ^ 2 = l2NormSq f :=
  Real.sq_sqrt (l2NormSq_nonneg f)

/-- The homogeneous $\dot{H}^1(\Omega)$ norm squared
$\|f\|_{\dot{H}^1(\Omega)}^2 = \|\nabla f\|_{L^2(\Omega)}^2 =
\|\partial_x f\|_{L^2(\Omega)}^2 + \|\partial_y f\|_{L^2(\Omega)}^2$ (`main.tex`:215). -/
noncomputable def dotH1NormSq (f : ℝ × ℝ → ℝ) : ℝ :=
  l2NormSq (partX f) + l2NormSq (partY f)

theorem dotH1NormSq_def (f : ℝ × ℝ → ℝ) :
    dotH1NormSq f = l2NormSq (partX f) + l2NormSq (partY f) := by
  rfl

@[simp]
theorem dotH1NormSq_zero : dotH1NormSq (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [dotH1NormSq]

theorem dotH1NormSq_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ dotH1NormSq f :=
  add_nonneg (l2NormSq_nonneg _) (l2NormSq_nonneg _)

/-- The inhomogeneous $H^1(\Omega)$ norm squared
$\|f\|_{H^1(\Omega)}^2 = \|f\|_{L^2(\Omega)}^2 + \|f\|_{\dot{H}^1(\Omega)}^2$ (`main.tex`:215). -/
noncomputable def h1NormSq (f : ℝ × ℝ → ℝ) : ℝ :=
  l2NormSq f + dotH1NormSq f

theorem h1NormSq_def (f : ℝ × ℝ → ℝ) :
    h1NormSq f = l2NormSq f + dotH1NormSq f := by
  rfl

@[simp]
theorem h1NormSq_zero : h1NormSq (fun _ ↦ (0 : ℝ)) = 0 := by
  simp [h1NormSq]

theorem h1NormSq_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ h1NormSq f :=
  add_nonneg (l2NormSq_nonneg _) (dotH1NormSq_nonneg _)

/-- The homogeneous $\dot{H}^2(\Omega)$ norm squared
$\|f\|_{\dot{H}^2(\Omega)}^2 = \|\partial_{xx} f\|_{L^2(\Omega)}^2 +
2 \|\partial_{xy} f\|_{L^2(\Omega)}^2 + \|\partial_{yy} f\|_{L^2(\Omega)}^2$ (`main.tex`:215). -/
noncomputable def dotH2NormSq (f : ℝ × ℝ → ℝ) : ℝ :=
  l2NormSq (partXX f) + 2 * l2NormSq (partXY f) + l2NormSq (partYY f)

theorem dotH2NormSq_def (f : ℝ × ℝ → ℝ) :
    dotH2NormSq f = l2NormSq (partXX f) + 2 * l2NormSq (partXY f) + l2NormSq (partYY f) := by
  rfl

theorem dotH2NormSq_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ dotH2NormSq f := by
  rw [dotH2NormSq_def]
  have h1 := l2NormSq_nonneg (partXX f)
  have h2 := l2NormSq_nonneg (partXY f)
  have h3 := l2NormSq_nonneg (partYY f)
  linarith

/-- The inhomogeneous $H^2(\Omega)$ norm squared
$\|f\|_{H^2(\Omega)}^2 = \|f\|_{L^2(\Omega)}^2 + \|f\|_{\dot{H}^2(\Omega)}^2$ (`main.tex`:215). -/
noncomputable def h2NormSq (f : ℝ × ℝ → ℝ) : ℝ :=
  l2NormSq f + dotH2NormSq f

theorem h2NormSq_def (f : ℝ × ℝ → ℝ) :
    h2NormSq f = l2NormSq f + dotH2NormSq f := by
  rfl

theorem h2NormSq_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ h2NormSq f :=
  add_nonneg (l2NormSq_nonneg _) (dotH2NormSq_nonneg _)

/-- The fourth power of the $L^4(\Omega)$ norm
$\|f\|_{L^4(\Omega)}^4 = \int_\Omega f(z)^4 \, dz$. -/
noncomputable def l4NormPow4 (f : ℝ × ℝ → ℝ) : ℝ :=
  channelIntegral (fun z ↦ f z ^ 4)

theorem l4NormPow4_def (f : ℝ × ℝ → ℝ) :
    l4NormPow4 f = channelIntegral (fun z ↦ f z ^ 4) := by
  rfl

theorem l4NormPow4_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ l4NormPow4 f := by
  rw [l4NormPow4_def, channelIntegral_def]
  refine intervalIntegral.integral_nonneg (by positivity) fun x _ ↦ ?_
  refine intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ ?_
  positivity

/-- The $L^4(\Omega)$ norm $\|f\|_{L^4(\Omega)} = (\int_\Omega f(z)^4 \, dz)^{1/4}$. -/
noncomputable def l4Norm (f : ℝ × ℝ → ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (l4NormPow4 f))

theorem l4Norm_def (f : ℝ × ℝ → ℝ) :
    l4Norm f = Real.sqrt (Real.sqrt (l4NormPow4 f)) := by
  rfl

theorem l4Norm_nonneg (f : ℝ × ℝ → ℝ) : 0 ≤ l4Norm f :=
  Real.sqrt_nonneg _

theorem sq_l4Norm (f : ℝ × ℝ → ℝ) :
    l4Norm f ^ 2 = Real.sqrt (l4NormPow4 f) :=
  Real.sq_sqrt (Real.sqrt_nonneg _)

theorem pow_four_l4Norm (f : ℝ × ℝ → ℝ) :
    l4Norm f ^ 4 = l4NormPow4 f := by
  have h : l4Norm f ^ 4 = (l4Norm f ^ 2) ^ 2 := by ring
  rw [h, sq_l4Norm, Real.sq_sqrt (l4NormPow4_nonneg f)]

/-- The supremum norm $\|f\|_{L^\infty(\Omega)} = \sup_{z \in \overline{\Omega}} |f(z)|$. -/
noncomputable def linfNorm (f : ℝ × ℝ → ℝ) : ℝ :=
  sSup ((fun z ↦ |f z|) '' closedChannelDomain)

theorem linfNorm_def (f : ℝ × ℝ → ℝ) :
    linfNorm f = sSup ((fun z ↦ |f z|) '' closedChannelDomain) := by
  rfl

theorem linfNorm_nonneg {f : ℝ × ℝ → ℝ}
    (hbdd : BddAbove ((fun z ↦ |f z|) '' closedChannelDomain)) :
    0 ≤ linfNorm f := by
  obtain ⟨z₀, hz₀⟩ := closedChannelDomain_nonempty
  exact le_trans (abs_nonneg (f z₀)) (le_csSup hbdd ⟨z₀, hz₀, rfl⟩)

theorem abs_le_linfNorm {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ} (hz : z ∈ closedChannelDomain)
    (hbdd : BddAbove ((fun z ↦ |f z|) '' closedChannelDomain)) :
    |f z| ≤ linfNorm f :=
  le_csSup hbdd ⟨z, hz, rfl⟩

/-! ### Classical/Strong Solution Predicate for the Atmospheric Wave Model -/

/-- A function $u : \mathbb{R} \to (\mathbb{R} \times \mathbb{R}) \to \mathbb{R}$ is a classical
solution on $[0, \infty) \times \overline{\Omega}$ to the reduced nonlinear atmospheric wave
propagation model (equations `\label{eq:new31}`, `\label{eq:new32}`, `\label{bc:3}`):
$$u_t + u u_x - Tu \, u_y = \mu \Delta u + \alpha u - \beta Tu \quad \text{in } \Omega, \ t > 0,$$
with $Tu(x, y) = \int_0^y u_x(x, \xi) \, d\xi$, $2\pi$-periodicity in $x$, Dirichlet boundary
condition $u = 0$ on $\partial \Omega$, and initial condition $u(0, z) = u_0(z)$. -/
structure IsAtmosphericWaveSolution (μ α β : ℝ) (u₀ : ℝ × ℝ → ℝ)
    (u : ℝ → ℝ × ℝ → ℝ) : Prop where
  /-- Initial condition $u(0, z) = u_0(z)$ for all $z \in \mathbb{R} \times \mathbb{R}$. -/
  init : ∀ z : ℝ × ℝ, u 0 z = u₀ z
  /-- Horizontal $2\pi$-periodicity of $u(t, \cdot)$ at every time $t \ge 0$. -/
  xPeriodic : ∀ t : ℝ, 0 ≤ t → IsXPeriodic (u t)
  /-- Homogeneous Dirichlet boundary condition $u(t, x, 0) = u(t, x, 1) = 0$ for all $t \ge 0$. -/
  dirichletBC : ∀ t : ℝ, 0 ≤ t → HasChannelDirichletBC (u t)
  /-- Smoothness of the spatial profile $z \mapsto u(t, z)$ for each $t \ge 0$. -/
  spatialSmooth : ∀ t : ℝ, 0 ≤ t → ContDiff ℝ 3 (u t)
  /-- Time differentiability of $t \mapsto u(t, z)$ at each point $z$ and time $t \ge 0$. -/
  timeDifferentiable : ∀ z : ℝ × ℝ, ∀ t : ℝ, 0 ≤ t → DifferentiableAt ℝ (fun s ↦ u s z) t
  /-- Joint continuity of the time derivative $(t, z) \mapsto \partial_t u(t, z)$. -/
  continuous_partT : Continuous fun p : ℝ × (ℝ × ℝ) ↦ partT u p.1 p.2
  /-- Pointwise satisfaction of the reduced PDE `\label{eq:new31}` for all $t \ge 0$ and
  $z \in \overline{\Omega}$. -/
  pde : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ closedChannelDomain,
    partT u t z + u t z * partX (u t) z - nonlocalT (u t) z * partY (u t) z =
      μ * laplacian2D (u t) z + α * u t z - β * nonlocalT (u t) z

/-- Positive-time interior-$\Omega$ classical solution predicate (`main.tex`:186, 192), requiring
$u(0, z) = u_0(z)$, $x$-periodicity, Dirichlet boundary condition, and $C^2$ regularity for
$t > 0$, interior PDE in $\Omega = (0, 2\pi) \times (0, 1)$ for $t > 0$,
$C^0((0, \infty) \times \overline{\Omega})$ time derivative, and $t \to 0^+$ continuity of
$(u_x, u_y)$ on $[0, \infty) \times \overline{\Omega}$ — with no PDE constraint at $t = 0$ or on
$\partial\Omega$. -/
structure IsPositiveTimeClassicalSol (μ α β : ℝ) (u₀ : ℝ × ℝ → ℝ)
    (u : ℝ → ℝ × ℝ → ℝ) : Prop where
  /-- Initial condition $u(0, z) = u_0(z)$ for all $z \in \mathbb{R} \times \mathbb{R}$. -/
  init : ∀ z : ℝ × ℝ, u 0 z = u₀ z
  /-- Horizontal $2\pi$-periodicity of $u(t, \cdot)$ for $t > 0$. -/
  xPeriodic_pos : ∀ t : ℝ, 0 < t → IsXPeriodic (u t)
  /-- Homogeneous Dirichlet boundary condition on $\partial\Omega$ for $t > 0$. -/
  dirichletBC_pos : ∀ t : ℝ, 0 < t → HasChannelDirichletBC (u t)
  /-- Spatial $C^2$ smoothness for $t > 0$. -/
  spatialSmooth_pos : ∀ t : ℝ, 0 < t → ContDiff ℝ 2 (u t)
  /-- Time differentiability of $t \mapsto u(t, z)$ for $t > 0$. -/
  timeDifferentiable_pos : ∀ z : ℝ × ℝ, ∀ t : ℝ, 0 < t → DifferentiableAt ℝ (fun s ↦ u s z) t
  /-- Joint continuity of $\partial_t u$ on $(0, \infty) \times \overline{\Omega}$. -/
  continuousOn_partT_pos :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ partT u p.1 p.2) (Ioi 0 ×ˢ closedChannelDomain)
  /-- Joint continuity of $\partial_x u$ on $[0, \infty) \times \overline{\Omega}$. -/
  continuousOn_partX_Ici :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ partX (u p.1) p.2) (Ici 0 ×ˢ closedChannelDomain)
  /-- Joint continuity of $\partial_y u$ on $[0, \infty) \times \overline{\Omega}$. -/
  continuousOn_partY_Ici :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) ↦ partY (u p.1) p.2) (Ici 0 ×ˢ closedChannelDomain)
  /-- Pointwise satisfaction of the reduced PDE `\label{eq:new31}` on open $\Omega$ for $t > 0$. -/
  pde_pos : ∀ t : ℝ, 0 < t → ∀ z ∈ channelDomain,
    partT u t z + u t z * partX (u t) z - nonlocalT (u t) z * partY (u t) z =
      μ * laplacian2D (u t) z + α * u t z - β * nonlocalT (u t) z

/-- Global $C([0, \infty), H^1(\Omega)) \cap L^2(0, \infty; H^2(\Omega))$ energy regularity for a
time-dependent field $u$ on $\Omega$ (`Theorem 1`, `main.tex`:202). -/
structure HasGlobalH1L2H2Regularity (u : ℝ → ℝ × ℝ → ℝ) : Prop where
  /-- Continuity of the $H^1(\Omega)$ norm squared on $[0, \infty)$. -/
  continuous_h1 : ContinuousOn (fun t ↦ h1NormSq (u t)) (Ici 0)
  /-- Strong $H^1(\Omega)$-metric continuity: $\|u(t) - u(t_0)\|_{H^1(\Omega)}^2 \to 0$ as
  $t \to t_0$ in $[0, \infty)$. -/
  continuous_h1_diff : ∀ t₀ ∈ Ici (0 : ℝ),
    Filter.Tendsto (fun t ↦ h1NormSq (fun z ↦ u t z - u t₀ z)) (𝓝[Ici 0] t₀) (𝓝 0)
  /-- Uniform bound on $\|u(t)\|_{H^1(\Omega)}^2$ over $t \in [0, \infty)$. -/
  bdd_h1 : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t → h1NormSq (u t) ≤ M
  /-- Finite $L^2(0, T; H^2(\Omega))$ integral on every finite interval $[0, T]$ with uniform
  global bound. -/
  bdd_l2_h2 : ∃ B : ℝ, 0 ≤ B ∧
    (∀ T : ℝ, 0 ≤ T → IntervalIntegrable (fun t ↦ h2NormSq (u t)) volume 0 T) ∧
    (∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, h2NormSq (u t)) ≤ B)

end Papers.arxiv_2401_09564
