module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo M. G. Vila, Eric C. Kerrigan, Paul
   Bruce, "Tight Bounds on Polynomials and Its Application to Dynamic Optimization Problems",
   arXiv:2403.07707 (v4), https://arxiv.org/abs/2403.07707, DOI:
   https://doi.org/10.1109/TAC.2026.3678437. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_07707.LagrangeBernstein

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Flexible Pseudo-Spectral Dynamic Optimization and Rigorous Constraint Satisfaction

Formalization of Sections III–V and Appendix B of Vila, Kerrigan, and Bruce
(`arXiv:2403.07707v4`):
1. Continuous-time Dynamic Optimization Problems (`(P)`), box constraint sets
   $\mathbb{X}, \mathbb{U}$, and slack-variable equivalence for general path inequalities.
2. Flexible sub-interval grids (Eqs. (28)–(30)), recovery of fixed grids at
   $\phi = 0\%$, monotonicity of the feasible grid set in $\phi$, and affine time mapping
   $\gamma(\tau; \stackrel{\leftrightarrow}{t}_{i-1}, \stackrel{\leftrightarrow}{t}_i)$ (Eq. (31)).
3. Legendre–Gauss–Radau (LGR) state and input interpolation $\tilde{x}_n, \tilde{u}_n$
   (Eqs. (32)–(34)), inter-interval $C^0$ continuity (`continuousOn_piecewiseStateInterp`), and a
   counterexample to the index-swapped Eq. (33) (`eq20_index_swap_counterexample`).
4. The discretized problem `(\text{P}_n)` and the main rigorous constraint satisfaction theorem
   (`discretizedSolution_satisfies_box_constraints`).
5. Assessment violation norms (Eqs. (47)–(49)), the Bryson–Denham problem and its analytical
   solution, the constrained cart-pole swing-up formulation, and the Appendix B LGL sine
   approximation problem (Eqs. (50)–(51)).

## Main declarations

- `Papers.arxiv_2403_07707.DynamicOptProblem`,
  `Papers.arxiv_2403_07707.DynamicOptProblem.IsFeasible`,
  `Papers.arxiv_2403_07707.path_ineq_iff_slack_eq`:
  continuous-time DOP `(P)` and path-inequality slack reformulation.
- `Papers.arxiv_2403_07707.IsFlexiblyBoundedGrid`,
  `Papers.arxiv_2403_07707.isFlexiblyBoundedGrid_zero_iff`,
  `Papers.arxiv_2403_07707.isFlexiblyBoundedGrid_mono`: flexible sub-interval constraints.
- `Papers.arxiv_2403_07707.continuousOn_piecewiseStateInterp`,
  `Papers.arxiv_2403_07707.eq20_index_swap_counterexample`: inter-interval state continuity and
  witness to the literal index swap in Eq. (33).
- `Papers.arxiv_2403_07707.DiscretizedDOP`, `Papers.arxiv_2403_07707.DiscretizedSolution`,
  `Papers.arxiv_2403_07707.discretizedSolution_satisfies_box_constraints`: discretized problem
  `(\text{P}_n)` and continuous-time box constraint guarantee across $[t_0, t_f]$.
- `Papers.arxiv_2403_07707.totalInequalityViolation_eq_zero_of_feasible`,
  `Papers.arxiv_2403_07707.dynamicViolationNorm`,
  `Papers.arxiv_2403_07707.dynamicViolationNorm_eq_zero_of_isFeasible`,
  `Papers.arxiv_2403_07707.brysonDenhamAnalytical_feasible_and_cost`,
  `Papers.arxiv_2403_07707.brysonDenhamAnalytical_optimal`,
  `Papers.arxiv_2403_07707.cartPoleProblem`,
  `Papers.arxiv_2403_07707.sineApproxLGLQuadratureObj`:
  violation metrics, benchmark DOPs, and Appendix B LGL quadrature objective.

## Source correspondence

From `brief.tex` (`arXiv:2403.07707v4`, Sections III–V, Appendix B):
- Section III (`(P)`, Eqs. (24)–(27)): `boxSet`, `DynamicOptProblem`,
  `DynamicOptProblem.IsFeasible`, `path_ineq_iff_slack_eq`.
- Section IV-A–B (Eqs. (28)–(34)): `FixedGrid`, `FlexibleGrid`,
  `IsFlexiblyBoundedGrid`, `isFlexiblyBoundedGrid_zero_iff`, `isFlexiblyBoundedGrid_mono`,
  `affineSubintervalMap`, `lgrStateNodes`, `lgrStateInterp`, `lgrInputInterp`,
  `continuousOn_piecewiseStateInterp`, `eq20_index_swap_counterexample`.
- Section IV-C–G (`(\text{P}_n)`, Eqs. (35)–(43)): `DiscretizedDOP`, `DiscretizedSolution`,
  `discretizedSolution_satisfies_box_constraints`.
- Section V & Appendix B (Eqs. (44)–(51)): `pointwiseViolation`, `totalInequalityViolation`,
  `totalInequalityViolation_eq_zero_of_feasible`, `dynamicViolationNorm`,
  `dynamicViolationNorm_eq_zero_of_isFeasible`, `brysonDenhamProblem`,
  `brysonDenhamAnalytical_feasible_and_cost`, `brysonDenhamAnalytical_optimal`,
  `cartPoleProblem`, `sineApproxIntegralObj`, `sineApproxLGLQuadratureObj`.

## Formalization Notes

- Section IV-B, Eq. (33) (`brief.tex` line 471): the source writes
  $\tilde{x}_n(1, x_i) = \tilde{x}_n(-1; x_{i-1})$ for $i \in \{2, \dots, n_h\}$, swapping $i$
  and $i-1$ relative to Figure 6 (`dynamic_variables.pdf`). Formalized in
  `eq20_index_swap_counterexample` and corrected in `DiscretizedSolution.IsFeasible`.
-/

public section

namespace Papers.arxiv_2403_07707

open MeasureTheory Polynomial
open scoped Polynomial

section ContinuousDOP

/-- Box constraint set $\mathbb{X} = \{z \in \mathbb{R}^n \mid x_\ell \le z \le x_u\}$ (Eqs.
(24)–(25)). -/
@[expose] def boxSet (n : ℕ) (x_l x_u : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ k : Fin n, z k ∈ Set.Icc (x_l k) (x_u k)}

lemma mem_boxSet_iff {n : ℕ} {x_l x_u z : Fin n → ℝ} :
    z ∈ boxSet n x_l x_u ↔ ∀ k : Fin n, x_l k ≤ z k ∧ z k ≤ x_u k :=
  Iff.rfl

/-- Continuous-time Dynamic Optimization Problem `(P)` (Section III) on $[t_0, t_f]$
with $n_x$ states, $n_u$ inputs, $n_b$ boundary conditions, and $n_r$ dynamic equations. -/
structure DynamicOptProblem (n_x n_u n_b n_r : ℕ) where
  /-- Initial time $t_0$. -/
  t₀ : ℝ
  /-- Final time $t_f$. -/
  tf : ℝ
  /-- Strict ordering $t_0 < t_f$. -/
  ht : t₀ < tf
  /-- Boundary cost $m(x(t_0), x(t_f))$. -/
  m : (Fin n_x → ℝ) → (Fin n_x → ℝ) → ℝ
  /-- Time-integrated running cost $\ell(x(t), u(t), t)$. -/
  l : (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ → ℝ
  /-- Boundary equality constraints $b(x(t_0), x(t_f)) = 0$. -/
  b : (Fin n_x → ℝ) → (Fin n_x → ℝ) → Fin n_b → ℝ
  /-- Dynamic equations $r(\dot{x}(t), x(t), u(t), t) = 0$. -/
  r : (Fin n_x → ℝ) → (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ → Fin n_r → ℝ
  /-- Lower state box bounds $x_\ell$. -/
  xLower : Fin n_x → ℝ
  /-- Upper state box bounds $x_u$. -/
  xUpper : Fin n_x → ℝ
  /-- Lower input box bounds $u_\ell$. -/
  uLower : Fin n_u → ℝ
  /-- Upper input box bounds $u_u$. -/
  uUpper : Fin n_u → ℝ

/-- Feasibility of a state-input pair $(x, u)$ for a continuous-time DOP
(`(P)`, Section III), requiring $x$ continuous on $[t_0, t_f]$, boundary conditions
$b(x(t_0), x(t_f)) = 0$, differentiability of $x$ and dynamic equations
$r(\dot{x}(t), x(t), u(t), t) = 0$ almost everywhere ($\widetilde{\forall}$) on $[t_0, t_f]$,
and box constraints $x(t) \in \mathbb{X}, u(t) \in \mathbb{U}$ everywhere on $[t_0, t_f]$. -/
@[expose] def DynamicOptProblem.IsFeasible {n_x n_u n_b n_r : ℕ}
    (P : DynamicOptProblem n_x n_u n_b n_r)
    (x : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) : Prop :=
  ContinuousOn x (Set.Icc P.t₀ P.tf) ∧
    P.b (x P.t₀) (x P.tf) = 0 ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc P.t₀ P.tf),
      DifferentiableAt ℝ x t ∧ P.r (deriv x t) (x t) (u t) t = 0) ∧
    ∀ t ∈ Set.Icc P.t₀ P.tf,
      x t ∈ boxSet n_x P.xLower P.xUpper ∧ u t ∈ boxSet n_u P.uLower P.uUpper

/-- Total objective functional $m(x(t_0), x(t_f)) + \int_{t_0}^{t_f} \ell(x(t), u(t), t)\,dt$
(`(P)`). -/
@[expose] noncomputable def DynamicOptProblem.cost {n_x n_u n_b n_r : ℕ}
    (P : DynamicOptProblem n_x n_u n_b n_r)
    (x : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) : ℝ :=
  P.m (x P.t₀) (x P.tf) + ∫ t in P.t₀..P.tf, P.l (x t) (u t) t

/-- Slack-variable reformulation of general path inequality constraints (Section III, Eqs.
(26)–(27)): when $g_\ell \le g_u$, $g_\ell \le g(\dot{x}(t), x(t), u(t), t) \le g_u$ holds
almost everywhere on $[t_0, t_f]$ if and only if there exists a slack input trajectory
$s : \mathbb{R} \to \mathbb{R}^{n_g}$ with $g(\dot{x}(t), x(t), u(t), t) - s(t) = 0$ a.e.\ on
$[t_0, t_f]$ and $s(t) \in \mathrm{boxSet}\ n_g\ g_\ell\ g_u$ for all $t \in [t_0, t_f]$. -/
theorem path_ineq_iff_slack_eq {n_x n_u n_g : ℕ} {t₀ tf : ℝ}
    (g : (Fin n_x → ℝ) → (Fin n_x → ℝ) → (Fin n_u → ℝ) → ℝ → Fin n_g → ℝ)
    (g_l g_u : Fin n_g → ℝ) (hgl_le : ∀ k, g_l k ≤ g_u k)
    (x dx : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) :
    (∀ᵐ t ∂volume.restrict (Set.Icc t₀ tf),
      g (dx t) (x t) (u t) t ∈ boxSet n_g g_l g_u) ↔
    ∃ s : ℝ → Fin n_g → ℝ,
      (∀ᵐ t ∂volume.restrict (Set.Icc t₀ tf), g (dx t) (x t) (u t) t - s t = 0) ∧
      ∀ t ∈ Set.Icc t₀ tf, s t ∈ boxSet n_g g_l g_u := by
  classical
  constructor
  · intro hae
    let good : Set ℝ := {t | g (dx t) (x t) (u t) t ∈ boxSet n_g g_l g_u}
    refine ⟨fun t k ↦ if t ∈ good then g (dx t) (x t) (u t) t k else g_l k, ?_, ?_⟩
    · filter_upwards [hae] with t ht
      funext k
      have htg : t ∈ good := ht
      simp [htg]
    · intro t _ k
      by_cases htg : t ∈ good
      · simpa [htg] using htg k
      · simp [htg, hgl_le k]
  · rintro ⟨s, hsub, hsbox⟩
    rw [ae_restrict_iff' measurableSet_Icc] at hsub ⊢
    filter_upwards [hsub] with t ht htIcc
    have heq : g (dx t) (x t) (u t) t = s t := sub_eq_zero.mp (ht htIcc)
    rw [heq]
    exact hsbox t htIcc

end ContinuousDOP

section FlexibleDiscretization

/-- Fixed partition $t_0 < t_1 < \dots < t_{n_h - 1} < t_f$ of $[t_0, t_f]$ into $n_h$
sub-intervals (Eq. (28)). -/
structure FixedGrid (t₀ tf : ℝ) (n_h : ℕ) where
  /-- Fixed grid nodes $t_0, t_1, \dots, t_{n_h}$. -/
  nodes : Fin (n_h + 1) → ℝ
  /-- Strict monotonicity of the fixed grid nodes. -/
  strictMono : StrictMono nodes
  /-- Left endpoint equals $t_0$. -/
  left_eq : nodes 0 = t₀
  /-- Right endpoint equals $t_f$. -/
  right_eq : nodes (Fin.last n_h) = tf

/-- Flexible partition $t_0 < \stackrel{\leftrightarrow}{t}_1 < \dots < t_f$ of $[t_0, t_f]$
into $n_h$ sub-intervals (Section IV-A). -/
structure FlexibleGrid (t₀ tf : ℝ) (n_h : ℕ) where
  /-- Flexible grid nodes
  $\stackrel{\leftrightarrow}{t}_0, \dots, \stackrel{\leftrightarrow}{t}_{n_h}$. -/
  nodes : Fin (n_h + 1) → ℝ
  /-- Strict monotonicity of the flexible grid nodes. -/
  strictMono : StrictMono nodes
  /-- Left endpoint equals $t_0$. -/
  left_eq : nodes 0 = t₀
  /-- Right endpoint equals $t_f$. -/
  right_eq : nodes (Fin.last n_h) = tf

/-- Sub-interval flexibility constraints (Section IV-A, Eq. (30)):
$(1 - \phi_i)(t_i - t_{i-1}) \le
\stackrel{\leftrightarrow}{t}_i - \stackrel{\leftrightarrow}{t}_{i-1}
\le \phi_i(t_f - t_0) + (1 - \phi_i)(t_i - t_{i-1})$. -/
@[expose] def IsFlexiblyBoundedGrid {t₀ tf : ℝ} {n_h : ℕ}
    (t_fixed : FixedGrid t₀ tf n_h) (φ : Fin n_h → ℝ) (t_flex : FlexibleGrid t₀ tf n_h) : Prop :=
  ∀ i : Fin n_h,
    t_flex.nodes i.succ - t_flex.nodes i.castSucc ∈
      Set.Icc ((1 - φ i) * (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc))
        (φ i * (tf - t₀) + (1 - φ i) * (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc))

/-- Zero flexibility ($\phi_i = 0$ for all $i$) recovers the fixed partition
$\stackrel{\leftrightarrow}{t}_i = t_i$ (Eq. (28)). -/
theorem isFlexiblyBoundedGrid_zero_iff {t₀ tf : ℝ} {n_h : ℕ}
    (t_fixed : FixedGrid t₀ tf n_h) (t_flex : FlexibleGrid t₀ tf n_h) :
    IsFlexiblyBoundedGrid t_fixed (fun _ ↦ 0) t_flex ↔ t_flex.nodes = t_fixed.nodes := by
  constructor
  · intro hbound
    funext idx
    obtain ⟨k, hk⟩ := idx
    induction k with
    | zero =>
      change t_flex.nodes 0 = t_fixed.nodes 0
      rw [t_flex.left_eq, t_fixed.left_eq]
    | succ m ih =>
      have hm : m < n_h := Nat.lt_of_succ_lt_succ hk
      have hstep := hbound ⟨m, hm⟩
      simp only [sub_zero, one_mul, zero_mul, zero_add, Set.mem_Icc] at hstep
      have hdiff : t_flex.nodes (⟨m, hm⟩ : Fin n_h).succ -
          t_flex.nodes (⟨m, hm⟩ : Fin n_h).castSucc =
          t_fixed.nodes (⟨m, hm⟩ : Fin n_h).succ -
            t_fixed.nodes (⟨m, hm⟩ : Fin n_h).castSucc := le_antisymm hstep.2 hstep.1
      have hprev : t_flex.nodes ⟨m, Nat.lt_succ_of_lt hm⟩ =
          t_fixed.nodes ⟨m, Nat.lt_succ_of_lt hm⟩ := ih (Nat.lt_succ_of_lt hm)
      change t_flex.nodes (⟨m, hm⟩ : Fin n_h).succ = t_fixed.nodes (⟨m, hm⟩ : Fin n_h).succ
      change t_flex.nodes (⟨m, hm⟩ : Fin n_h).castSucc =
        t_fixed.nodes (⟨m, hm⟩ : Fin n_h).castSucc at hprev
      linarith
  · intro heq i
    rw [heq]
    simp only [sub_zero, one_mul, zero_mul, zero_add, Set.mem_Icc]
    exact ⟨le_rfl, le_rfl⟩

/-- Monotonicity of the flexible grid feasible set in $\phi$: increasing $\phi_i \le \psi_i$
relaxes the sub-interval width bounds because $t_i - t_{i-1} \le t_f - t_0$. -/
theorem isFlexiblyBoundedGrid_mono {t₀ tf : ℝ} {n_h : ℕ}
    (t_fixed : FixedGrid t₀ tf n_h) {φ ψ : Fin n_h → ℝ} (hφψ : ∀ i, φ i ≤ ψ i)
    (t_flex : FlexibleGrid t₀ tf n_h) (hbound : IsFlexiblyBoundedGrid t_fixed φ t_flex) :
    IsFlexiblyBoundedGrid t_fixed ψ t_flex := by
  intro i
  have hi := hbound i
  have hsub_pos : 0 < t_fixed.nodes i.succ - t_fixed.nodes i.castSucc :=
    sub_pos.mpr (t_fixed.strictMono Fin.castSucc_lt_succ)
  have hsub_le_tot : t_fixed.nodes i.succ - t_fixed.nodes i.castSucc ≤ tf - t₀ := by
    have h0 := t_fixed.strictMono.monotone (Fin.zero_le i.castSucc)
    have hf := t_fixed.strictMono.monotone (Fin.le_last i.succ)
    linarith [t_fixed.left_eq, t_fixed.right_eq]
  have hdiff : 0 ≤ (ψ i - φ i) * ((tf - t₀) - (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc)) :=
    mul_nonneg (sub_nonneg.mpr (hφψ i)) (sub_nonneg.mpr hsub_le_tot)
  exact ⟨le_trans (mul_le_mul_of_nonneg_right (by linarith [hφψ i]) hsub_pos.le) hi.1,
    by linarith [hi.2]⟩

/-- Non-degenerate witness that `FixedGrid`, `FlexibleGrid`, and `IsFlexiblyBoundedGrid` are
jointly inhabited with positive flexibility $\phi_i = 1/2$ and a non-equispaced flexible grid
`![0, 1/3, 1] ≠ ![0, 1/2, 1]`. -/
theorem isFlexiblyBoundedGrid_witness :
    ∃ (t_fixed : FixedGrid 0 1 2) (φ : Fin 2 → ℝ) (t_flex : FlexibleGrid 0 1 2),
      (∀ i, φ i ∈ Set.Ioo (0 : ℝ) 1) ∧ t_flex.nodes ≠ t_fixed.nodes ∧
        IsFlexiblyBoundedGrid t_fixed φ t_flex := by
  let t_fixed : FixedGrid 0 1 2 :=
    { nodes := ![0, 1 / 2, 1]
      strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num
      left_eq := rfl
      right_eq := rfl }
  let t_flex : FlexibleGrid 0 1 2 :=
    { nodes := ![0, 1 / 3, 1]
      strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num
      left_eq := rfl
      right_eq := rfl }
  refine ⟨t_fixed, fun _ ↦ 1 / 2, t_flex, fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_, fun i ↦ ?_⟩
  · intro heq; have h1 := congrFun heq 1; norm_num [t_fixed, t_flex] at h1
  · fin_cases i <;> simp [t_fixed, t_flex] <;> constructor <;> norm_num

/-- Affine time map $\gamma(\tau; a, b) = \frac{b - a}{2} \tau + \frac{a + b}{2}$ sending
$[-1, 1]$ onto $[a, b]$ (Eq. (31)). -/
@[expose] noncomputable def affineSubintervalMap (τ a b : ℝ) : ℝ :=
  ((b - a) / 2) * τ + ((a + b) / 2)

/-- Inverse affine time map $\gamma^{-1}(t; a, b) = \frac{2 t - (a + b)}{b - a}$ sending $[a, b]$
onto $[-1, 1]$. -/
@[expose] noncomputable def invAffineSubintervalMap (t a b : ℝ) : ℝ :=
  (2 * t - (a + b)) / (b - a)

@[simp]
lemma affineSubintervalMap_neg_one (a b : ℝ) : affineSubintervalMap (-1) a b = a := by
  simp only [affineSubintervalMap]; ring

@[simp]
lemma affineSubintervalMap_one (a b : ℝ) : affineSubintervalMap 1 a b = b := by
  simp only [affineSubintervalMap]; ring

lemma affineSubintervalMap_mem_Icc {τ a b : ℝ} (hab : a ≤ b) (hτ : τ ∈ Set.Icc (-1 : ℝ) 1) :
    affineSubintervalMap τ a b ∈ Set.Icc a b := by
  simp only [affineSubintervalMap, Set.mem_Icc] at hτ ⊢
  constructor <;> nlinarith [hτ.1, hτ.2]

lemma invAffineSubintervalMap_mem_Icc {t a b : ℝ} (hab : a < b) (ht : t ∈ Set.Icc a b) :
    invAffineSubintervalMap t a b ∈ Set.Icc (-1 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  simp only [invAffineSubintervalMap, Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba] at ht ⊢
  constructor <;> linarith [ht.1, ht.2]

lemma affineSubintervalMap_invAffineSubintervalMap {t a b : ℝ} (hab : a < b) :
    affineSubintervalMap (invAffineSubintervalMap t a b) a b = t := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [affineSubintervalMap, invAffineSubintervalMap]
  field_simp [hba]
  ring

lemma invAffineSubintervalMap_affineSubintervalMap {τ a b : ℝ} (hab : a < b) :
    invAffineSubintervalMap (affineSubintervalMap τ a b) a b = τ := by
  have hba : b - a ≠ 0 := (sub_pos.mpr hab).ne'
  simp only [affineSubintervalMap, invAffineSubintervalMap]
  field_simp [hba]
  ring

lemma hasDerivAt_affineSubintervalMap (τ a b : ℝ) :
    HasDerivAt (fun s ↦ affineSubintervalMap s a b) ((b - a) / 2) τ := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ((b - a) / 2) * s) (((b - a) / 2) * 1) τ :=
    (hasDerivAt_id τ).const_mul ((b - a) / 2)
  simpa [affineSubintervalMap] using h1.add_const ((a + b) / 2)

end FlexibleDiscretization

section LGRInterpolationAndContinuity

/-- The $n + 1$ state interpolation nodes for degree-$n$ LGR collocation ($n = m + 1 \ge 1$):
the $n$ LGR collocation points `Quadrature.lgrNode (m + 1)` in $[-1, 1)$ together with the
extra right endpoint $\tau_n = 1$ (Section IV-B). -/
@[expose] noncomputable def lgrStateNodes (m : ℕ) : Fin (m + 2) → ℝ :=
  Fin.snoc (Quadrature.lgrNode (m + 1)) 1

@[simp]
lemma lgrStateNodes_castSucc (m : ℕ) (j : Fin (m + 1)) :
    lgrStateNodes m j.castSucc = Quadrature.lgrNode (m + 1) j := by
  simp [lgrStateNodes]

@[simp]
lemma lgrStateNodes_last (m : ℕ) :
    lgrStateNodes m (Fin.last (m + 1)) = 1 := by
  simp [lgrStateNodes]

@[simp]
lemma lgrStateNodes_zero (m : ℕ) :
    lgrStateNodes m 0 = -1 := by
  have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
  rw [h0, lgrStateNodes_castSucc, Quadrature.lgrNode_zero]

/-- The $m + 2$ LGR state interpolation nodes in $[-1, 1]$ are pairwise distinct. -/
theorem injective_lgrStateNodes (m : ℕ) : Function.Injective (lgrStateNodes m) := by
  intro i j hij
  dsimp only [lgrStateNodes] at hij
  revert hij
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
  · rfl
  · exfalso
    rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
    have hlt := (Quadrature.lgrNode_mem_Ico (m + 1) j').2
    linarith
  · exfalso
    rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
    have hlt := (Quadrature.lgrNode_mem_Ico (m + 1) i').2
    linarith
  · rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
    exact congrArg Fin.castSucc (Quadrature.injective_lgrNode (m + 1) hij)

/-- Every LGR state interpolation node lies in $[-1, 1]$. -/
theorem lgrStateNodes_mem_Icc (m : ℕ) (j : Fin (m + 2)) :
    lgrStateNodes m j ∈ Set.Icc (-1 : ℝ) 1 := by
  refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp only [lgrStateNodes_castSucc]
    have h := Quadrature.lgrNode_mem_Ico (m + 1) j'
    exact ⟨h.1, h.2.le⟩

/-- State Lagrange interpolating polynomial $\tilde{x}_n(\tau; x_i)$ of degree $n = m + 1$ on
$[-1, 1]$ (Eq. (32)). -/
@[expose] noncomputable def lgrStateInterp {m n_x : ℕ}
    (x_i : Fin (m + 2) → Fin n_x → ℝ) (τ : ℝ) : Fin n_x → ℝ :=
  fun k ↦ Lagrange.nodalReconstruct (lgrStateNodes m) (fun j ↦ x_i j k) τ

/-- Input Lagrange interpolating polynomial $\tilde{u}_n(\tau; u_i)$ of degree $n - 1 = m$ on
$[-1, 1]$ (Eq. (34)). -/
@[expose] noncomputable def lgrInputInterp {m n_u : ℕ}
    (u_i : Fin (m + 1) → Fin n_u → ℝ) (τ : ℝ) : Fin n_u → ℝ :=
  fun k ↦ Lagrange.nodalReconstruct (Quadrature.lgrNode (m + 1)) (fun j ↦ u_i j k) τ

lemma lgrStateInterp_neg_one {m n_x : ℕ} (x_i : Fin (m + 2) → Fin n_x → ℝ) :
    lgrStateInterp x_i (-1) = x_i 0 := by
  funext k
  simpa only [lgrStateInterp, lgrStateNodes_zero] using
    Lagrange.nodalReconstruct_node (injective_lgrStateNodes m) (fun j ↦ x_i j k) 0

lemma lgrStateInterp_one {m n_x : ℕ} (x_i : Fin (m + 2) → Fin n_x → ℝ) :
    lgrStateInterp x_i 1 = x_i (Fin.last (m + 1)) := by
  funext k
  simpa only [lgrStateInterp, lgrStateNodes_last] using
    Lagrange.nodalReconstruct_node (injective_lgrStateNodes m) (fun j ↦ x_i j k) (Fin.last (m + 1))

lemma continuous_lgrStateInterp {m n_x : ℕ} (x_i : Fin (m + 2) → Fin n_x → ℝ) :
    Continuous (lgrStateInterp x_i) := by
  refine continuous_pi fun k ↦ ?_
  simpa only [lgrStateInterp] using
    (Lagrange.contDiff_nodalReconstruct (ξ := lgrStateNodes m) (v := fun j ↦ x_i j k)
      (n := 0)).continuous

/-- Fuel-indexed recursive sub-interval lookup assigning each $t \in [t_0, t_f]$ to a
sub-interval index $i \in \{0, \dots, n_h - 1\}$. -/
@[expose] noncomputable def gridIntervalAux {n_h : ℕ} (nodes : Fin (n_h + 1) → ℝ) (t : ℝ) :
    ℕ → (k : ℕ) → k < n_h → Fin n_h
  | 0, k, hk => ⟨k, hk⟩
  | fuel + 1, k, hk =>
    if hk1 : k + 1 < n_h then
      if t ≤ nodes ⟨k + 1, by omega⟩ then ⟨k, hk⟩
      else gridIntervalAux nodes t fuel (k + 1) hk1
    else ⟨k, hk⟩

/-- Sub-interval index $i \in \mathrm{Fin}\ n_h$ containing $t \in [t_0, t_f]$. -/
@[expose] noncomputable def gridInterval {t₀ tf : ℝ} {n_h : ℕ} (t_flex : FlexibleGrid t₀ tf n_h)
    (hn_h : 1 ≤ n_h) (t : ℝ) : Fin n_h :=
  gridIntervalAux t_flex.nodes t n_h 0 hn_h

lemma gridIntervalAux_mem_Icc {n_h : ℕ} {nodes : Fin (n_h + 1) → ℝ}
    {t : ℝ} {fuel k : ℕ} (hk : k < n_h) (hfuel : n_h ≤ k + fuel)
    (hleft : nodes ⟨k, Nat.lt_succ_of_lt hk⟩ ≤ t)
    (hright : t ≤ nodes (Fin.last n_h)) :
    t ∈ Set.Icc (nodes (gridIntervalAux nodes t fuel k hk).castSucc)
      (nodes (gridIntervalAux nodes t fuel k hk).succ) := by
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    unfold gridIntervalAux
    split_ifs with hk1 hle
    · exact ⟨hleft, hle⟩
    · exact ih hk1 (by omega) (le_of_not_ge hle)
    · have hlast_eq : (⟨k, hk⟩ : Fin n_h).succ = Fin.last n_h :=
        Fin.ext (by dsimp only [Fin.succ, Fin.last]; omega)
      rw [hlast_eq]
      exact ⟨hleft, hright⟩

lemma gridIntervalAux_eq_of_mem_Ioo {n_h : ℕ} {nodes : Fin (n_h + 1) → ℝ}
    (hmono : StrictMono nodes) {t : ℝ} {i : Fin n_h}
    (ht : t ∈ Set.Ioo (nodes i.castSucc) (nodes i.succ)) {fuel k : ℕ}
    (hk : k < n_h) (hfuel : n_h ≤ k + fuel) (hki : k ≤ i.1) :
    gridIntervalAux nodes t fuel k hk = i := by
  have hi_lt : i.1 < n_h := i.2
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    unfold gridIntervalAux
    split_ifs with hk1 hle
    · ext
      dsimp only
      by_contra hne
      have h1 : k + 1 ≤ i.1 := by omega
      have hle_i : nodes ⟨k + 1, by omega⟩ ≤ nodes i.castSucc :=
        hmono.monotone (by simp [Fin.le_iff_val_le_val, h1])
      linarith [ht.1]
    · exact ih hk1 (by omega) (by
        by_contra hlt
        have hik : i.1 = k := by omega
        have hsucc : i.succ = ⟨k + 1, by omega⟩ :=
          Fin.ext (by dsimp only [Fin.succ, Fin.val_mk]; omega)
        rw [hsucc] at ht
        exact hle ht.2.le)
    · ext
      dsimp only
      omega

lemma gridIntervalAux_eq_of_eq_succ {n_h : ℕ} {nodes : Fin (n_h + 1) → ℝ}
    (hmono : StrictMono nodes) {i : Fin n_h} {fuel k : ℕ}
    (hk : k < n_h) (hfuel : n_h ≤ k + fuel) (hki : k ≤ i.1) :
    gridIntervalAux nodes (nodes i.succ) fuel k hk = i := by
  have hi_lt : i.1 < n_h := i.2
  induction fuel generalizing k with
  | zero => omega
  | succ f ih =>
    unfold gridIntervalAux
    split_ifs with hk1 hle
    · ext
      dsimp only
      by_contra hne
      have hlt : nodes ⟨k + 1, by omega⟩ < nodes i.succ :=
        hmono (Fin.mk_lt_mk.mpr (by omega))
      linarith
    · exact ih hk1 (by omega) (by
        by_contra hlt
        have hik : i.1 = k := by omega
        have hsucc : i.succ = ⟨k + 1, by omega⟩ :=
          Fin.ext (by dsimp only [Fin.succ, Fin.val_mk]; omega)
        rw [hsucc] at hle
        exact hle le_rfl)
    · ext
      dsimp only
      omega

lemma gridIntervalAux_zero {n_h : ℕ} {nodes : Fin (n_h + 1) → ℝ}
    (hmono : StrictMono nodes) (hn_h : 1 ≤ n_h) :
    gridIntervalAux nodes (nodes 0) n_h 0 hn_h = ⟨0, hn_h⟩ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n_h ≠ 0)
  unfold gridIntervalAux
  split_ifs with hk1 hle
  · rfl
  · exfalso
    exact hle (hmono.monotone (Fin.zero_le _))
  · rfl

/-- Piecewise continuous state trajectory $x_{\mathrm{pw}} : [t_0, t_f] \to \mathbb{R}^{n_x}$
defined on each sub-interval
$[\stackrel{\leftrightarrow}{t}_i, \stackrel{\leftrightarrow}{t}_{i+1}]$ by
$\tilde{x}_n(\gamma^{-1}(t; \stackrel{\leftrightarrow}{t}_i, \stackrel{\leftrightarrow}{t}_{i+1});
x_i)$. -/
@[expose] noncomputable def piecewiseStateInterp {t₀ tf : ℝ} {n_h m n_x : ℕ}
    (t_flex : FlexibleGrid t₀ tf n_h) (hn_h : 1 ≤ n_h)
    (x : Fin n_h → Fin (m + 2) → Fin n_x → ℝ) (t : ℝ) : Fin n_x → ℝ :=
  let i := gridInterval t_flex hn_h t
  lgrStateInterp (x i)
    (invAffineSubintervalMap t (t_flex.nodes i.castSucc) (t_flex.nodes i.succ))

/-- Piecewise polynomial input trajectory $u_{\mathrm{pw}} : [t_0, t_f] \to \mathbb{R}^{n_u}$
defined on each sub-interval by
$\tilde{u}_n(\gamma^{-1}(t; \stackrel{\leftrightarrow}{t}_i, \stackrel{\leftrightarrow}{t}_{i+1});
u_i)$. -/
@[expose] noncomputable def piecewiseInputInterp {t₀ tf : ℝ} {n_h m n_u : ℕ}
    (t_flex : FlexibleGrid t₀ tf n_h) (hn_h : 1 ≤ n_h)
    (u : Fin n_h → Fin (m + 1) → Fin n_u → ℝ) (t : ℝ) : Fin n_u → ℝ :=
  let i := gridInterval t_flex hn_h t
  lgrInputInterp (u i)
    (invAffineSubintervalMap t (t_flex.nodes i.castSucc) (t_flex.nodes i.succ))

lemma gridInterval_mem_Icc {t₀ tf : ℝ} {n_h : ℕ}
    (t_flex : FlexibleGrid t₀ tf n_h) (hn_h : 1 ≤ n_h) {t : ℝ} (ht : t ∈ Set.Icc t₀ tf) :
    t ∈ Set.Icc (t_flex.nodes (gridInterval t_flex hn_h t).castSucc)
      (t_flex.nodes (gridInterval t_flex hn_h t).succ) := by
  refine gridIntervalAux_mem_Icc hn_h (by omega) ?_ ?_
  · have h0 : (⟨0, Nat.lt_succ_of_lt hn_h⟩ : Fin (n_h + 1)) = 0 := Fin.ext rfl
    rw [h0, t_flex.left_eq]
    exact ht.1
  · rw [t_flex.right_eq]
    exact ht.2

/-- Under the inter-interval continuity condition
$\tilde{x}_n(1; x_i) = \tilde{x}_n(-1; x_{i+1})$, `piecewiseStateInterp` coincides with the
$i$-th sub-interval polynomial across the entire closed sub-interval
$[\stackrel{\leftrightarrow}{t}_i, \stackrel{\leftrightarrow}{t}_{i+1}]$. -/
theorem piecewiseStateInterp_eqOn_subinterval {t₀ tf : ℝ} {n_h m n_x : ℕ}
    (t_flex : FlexibleGrid t₀ tf n_h) (hn_h : 1 ≤ n_h)
    (x : Fin n_h → Fin (m + 2) → Fin n_x → ℝ)
    (hcont : ∀ (i : ℕ) (hi : i + 1 < n_h),
      lgrStateInterp (x ⟨i + 1, hi⟩) (-1) = lgrStateInterp (x ⟨i, by omega⟩) 1)
    (i : Fin n_h) :
    Set.EqOn (piecewiseStateInterp t_flex hn_h x)
      (fun t ↦ lgrStateInterp (x i)
        (invAffineSubintervalMap t (t_flex.nodes i.castSucc) (t_flex.nodes i.succ)))
      (Set.Icc (t_flex.nodes i.castSucc) (t_flex.nodes i.succ)) := by
  intro t ht
  dsimp only [piecewiseStateInterp, gridInterval]
  rcases eq_or_lt_of_le ht.1 with hleft | hgt_left
  · obtain ⟨k, hk⟩ := i
    cases k with
    | zero =>
      have hcast0 : (⟨0, hk⟩ : Fin n_h).castSucc = 0 := Fin.ext rfl
      have hidx : gridIntervalAux t_flex.nodes t n_h 0 hn_h = ⟨0, hk⟩ := by
        rw [← hleft, hcast0]
        exact gridIntervalAux_zero t_flex.strictMono hn_h
      rw [hidx]
    | succ r =>
      let i_prev : Fin n_h := ⟨r, by omega⟩
      have hnode_eq : t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).castSucc = t_flex.nodes i_prev.succ :=
        congrArg t_flex.nodes (Fin.ext rfl)
      have hidx : gridIntervalAux t_flex.nodes t n_h 0 hn_h = i_prev := by
        rw [← hleft, hnode_eq]
        exact gridIntervalAux_eq_of_eq_succ t_flex.strictMono hn_h (by omega) (Nat.zero_le _)
      rw [hidx, ← hleft, hnode_eq]
      have hab_prev : t_flex.nodes i_prev.castSucc < t_flex.nodes i_prev.succ :=
        t_flex.strictMono Fin.castSucc_lt_succ
      have hab_curr : t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).castSucc <
          t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).succ :=
        t_flex.strictMono Fin.castSucc_lt_succ
      have hinv_right : invAffineSubintervalMap (t_flex.nodes i_prev.succ)
          (t_flex.nodes i_prev.castSucc) (t_flex.nodes i_prev.succ) = 1 := by
        simpa only [affineSubintervalMap_one] using
          invAffineSubintervalMap_affineSubintervalMap (τ := 1) hab_prev
      have hinv_left : invAffineSubintervalMap (t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).castSucc)
          (t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).castSucc)
          (t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).succ) = -1 := by
        simpa only [affineSubintervalMap_neg_one] using
          invAffineSubintervalMap_affineSubintervalMap (τ := -1) hab_curr
      rw [hinv_right, ← hnode_eq, hinv_left]
      exact (hcont r hk).symm
  · rcases eq_or_lt_of_le ht.2 with hright | hlt_right
    · have hidx : gridIntervalAux t_flex.nodes t n_h 0 hn_h = i := by
        rw [hright]
        exact gridIntervalAux_eq_of_eq_succ t_flex.strictMono hn_h (by omega) (Nat.zero_le _)
      rw [hidx]
    · have hidx : gridIntervalAux t_flex.nodes t n_h 0 hn_h = i :=
        gridIntervalAux_eq_of_mem_Ioo t_flex.strictMono ⟨hgt_left, hlt_right⟩
          hn_h (by omega) (Nat.zero_le _)
      rw [hidx]

/-- **Continuous-time state continuity theorem**: if inter-interval continuity
$\tilde{x}_n(1; x_i) = \tilde{x}_n(-1; x_{i+1})$ holds for all $i$, then the reconstructed
piecewise trajectory `piecewiseStateInterp` is continuous on $[t_0, t_f]$. -/
theorem continuousOn_piecewiseStateInterp {t₀ tf : ℝ} {n_h m n_x : ℕ}
    (t_flex : FlexibleGrid t₀ tf n_h) (hn_h : 1 ≤ n_h)
    (x : Fin n_h → Fin (m + 2) → Fin n_x → ℝ)
    (hcont : ∀ (i : ℕ) (hi : i + 1 < n_h),
      lgrStateInterp (x ⟨i + 1, hi⟩) (-1) = lgrStateInterp (x ⟨i, by omega⟩) 1) :
    ContinuousOn (piecewiseStateInterp t_flex hn_h x) (Set.Icc t₀ tf) := by
  have hsub_cont : ∀ i : Fin n_h, ContinuousOn (piecewiseStateInterp t_flex hn_h x)
      (Set.Icc (t_flex.nodes i.castSucc) (t_flex.nodes i.succ)) := by
    intro i
    refine ContinuousOn.congr ?_ (piecewiseStateInterp_eqOn_subinterval t_flex hn_h x hcont i)
    have hcomp : Continuous (fun t : ℝ ↦ lgrStateInterp (x i)
        (invAffineSubintervalMap t (t_flex.nodes i.castSucc) (t_flex.nodes i.succ))) :=
      (continuous_lgrStateInterp (x i)).comp
        (((continuous_id.const_mul 2).sub continuous_const).div_const _)
    exact hcomp.continuousOn
  have hprefix : ∀ (k : ℕ) (hk : k ≤ n_h),
      ContinuousOn (piecewiseStateInterp t_flex hn_h x)
        (Set.Icc t₀ (t_flex.nodes ⟨k, Nat.lt_succ_of_le hk⟩)) := by
    intro k hk
    induction k with
    | zero =>
      have h0 : t_flex.nodes ⟨0, Nat.lt_succ_of_le hk⟩ = t₀ := t_flex.left_eq
      rw [h0, Set.Icc_self]
      exact continuousOn_singleton (f := piecewiseStateInterp t_flex hn_h x) (a := t₀)
    | succ r ih =>
      have hr : r < n_h := Nat.lt_of_succ_le hk
      have hprev := ih hr.le
      have hcurr := hsub_cont ⟨r, hr⟩
      have hmid : t₀ ≤ t_flex.nodes ⟨r, Nat.lt_succ_of_le hr.le⟩ := by
        have hle0 : t_flex.nodes 0 ≤ t_flex.nodes ⟨r, Nat.lt_succ_of_le hr.le⟩ :=
          t_flex.strictMono.monotone (Fin.zero_le _)
        linarith [t_flex.left_eq]
      have hend : t_flex.nodes ⟨r, Nat.lt_succ_of_le hr.le⟩ ≤
          t_flex.nodes ⟨r + 1, Nat.lt_succ_of_le hk⟩ :=
        t_flex.strictMono.monotone (by simp [Fin.le_iff_val_le_val])
      have hunion : Set.Icc t₀ (t_flex.nodes ⟨r + 1, Nat.lt_succ_of_le hk⟩) =
          Set.Icc t₀ (t_flex.nodes ⟨r, Nat.lt_succ_of_le hr.le⟩) ∪
            Set.Icc (t_flex.nodes (⟨r, hr⟩ : Fin n_h).castSucc)
              (t_flex.nodes (⟨r, hr⟩ : Fin n_h).succ) :=
        (Set.Icc_union_Icc_eq_Icc hmid hend).symm
      rw [hunion]
      exact ContinuousOn.union_of_isClosed hprev hcurr isClosed_Icc isClosed_Icc
  have hfull := hprefix n_h le_rfl
  have hlast : (⟨n_h, Nat.lt_succ_of_le le_rfl⟩ : Fin (n_h + 1)) = Fin.last n_h := Fin.ext rfl
  rwa [hlast, t_flex.right_eq] at hfull

/-- Counterexample to the literal index-swapped Eq. (33) in Section IV-B (`brief.tex` line 471),
which writes $\tilde{x}_n(1, x_i) = \tilde{x}_n(-1; x_{i-1})$ for $i \in \{2, \dots, n_h\}$:
on 2 sub-intervals with degree $n = 1$ ($m = 0$), nodal states $x_0 = (0, 1)$ and $x_1 = (2, 0)$
satisfy $\tilde{x}_1(1; x_1) = 0 = \tilde{x}_1(-1; x_0)$, yet leave a jump discontinuity
$\tilde{x}_1(1; x_0) = 1 \ne 2 = \tilde{x}_1(-1; x_1)$ at the interior grid node. -/
theorem eq20_index_swap_counterexample :
    let x₀ : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1]
    let x₁ : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ 2, fun _ ↦ 0]
    lgrStateInterp x₁ 1 = lgrStateInterp x₀ (-1) ∧
      lgrStateInterp x₀ 1 ≠ lgrStateInterp x₁ (-1) := by
  dsimp only
  rw [lgrStateInterp_one, lgrStateInterp_neg_one, lgrStateInterp_one, lgrStateInterp_neg_one]
  refine ⟨rfl, fun heq ↦ ?_⟩
  have h0 : (![fun _ : Fin 1 ↦ (0 : ℝ), fun _ : Fin 1 ↦ (1 : ℝ)] : Fin 2 → Fin 1 → ℝ)
      (Fin.last 1) 0 = 1 := rfl
  have h1 : (![fun _ : Fin 1 ↦ (2 : ℝ), fun _ : Fin 1 ↦ (0 : ℝ)] : Fin 2 → Fin 1 → ℝ)
      0 0 = 2 := rfl
  have hval := congrFun heq 0
  linarith

end LGRInterpolationAndContinuity

section DiscretizedDOPAndGuarantee

/-- Discretized Dynamic Optimization Problem `(\text{P}_n)` (Section IV-G) of degree
$n = m + 1 \ge 1$ on $n_h$ flexible sub-intervals. -/
structure DiscretizedDOP (n_x n_u n_b n_r m n_h : ℕ) where
  /-- Underlying continuous-time DOP `(P)`. -/
  prob : DynamicOptProblem n_x n_u n_b n_r
  /-- Fixed reference grid $t_0 < t_1 < \dots < t_f$ (Eq. (28)). -/
  tFixed : FixedGrid prob.t₀ prob.tf n_h
  /-- Sub-interval flexibility parameters $\phi_i \in [0, 1)$. -/
  φ : Fin n_h → ℝ
  /-- Flexibility parameter bounds $\phi_i \in [0, 1)$. -/
  hφ : ∀ i : Fin n_h, φ i ∈ Set.Ico (0 : ℝ) 1

/-- Decision variables $(x, u, \stackrel{\leftrightarrow}{t})$ of the discretized optimization
problem `(\text{P}_n)`. -/
structure DiscretizedSolution {n_x n_u n_b n_r m n_h : ℕ}
    (D : DiscretizedDOP n_x n_u n_b n_r m n_h) where
  /-- Flexible grid variables $\stackrel{\leftrightarrow}{t}$. -/
  tFlex : FlexibleGrid D.prob.t₀ D.prob.tf n_h
  /-- State interpolation values $x_{i, j, k_x}$ at the $m + 2$ LGR state points on each
  interval. -/
  x : Fin n_h → Fin (m + 2) → Fin n_x → ℝ
  /-- Input interpolation values $u_{i, j, k_u}$ at the $m + 1$ LGR collocation points on each
  interval. -/
  u : Fin n_h → Fin (m + 1) → Fin n_u → ℝ

/-- Discretized objective function of `(\text{P}_n)` using LGR quadrature weights
$\{w_j\}_{j=0}^{n-1}$ (Section IV-C, Eqs. (35)–(36)). -/
@[expose] noncomputable def DiscretizedSolution.cost {n_x n_u n_b n_r m n_h : ℕ}
    {D : DiscretizedDOP n_x n_u n_b n_r m n_h}
    (sol : DiscretizedSolution D) (hn_h : 1 ≤ n_h) : ℝ :=
  D.prob.m (lgrStateInterp (sol.x ⟨0, hn_h⟩) (-1))
    (lgrStateInterp (sol.x ⟨n_h - 1, Nat.sub_lt hn_h zero_lt_one⟩) 1) +
  ∑ i : Fin n_h,
    ((sol.tFlex.nodes i.succ - sol.tFlex.nodes i.castSucc) / 2) *
      ∑ j : Fin (m + 1), Quadrature.lgrWeight (m + 1) j *
        D.prob.l (lgrStateInterp (sol.x i) (Quadrature.lgrNode (m + 1) j))
          (lgrInputInterp (sol.u i) (Quadrature.lgrNode (m + 1) j))
          (affineSubintervalMap (Quadrature.lgrNode (m + 1) j)
            (sol.tFlex.nodes i.castSucc) (sol.tFlex.nodes i.succ))

/-- Feasibility of a discretized solution $(x, u, \stackrel{\leftrightarrow}{t})$ for `(\text{P}_n)`
(Section IV-D–G): boundary conditions, inter-interval state continuity, collocation dynamics,
Bernstein coefficient box constraints (Eq. (42)), and sub-interval flexibility
bounds (Eq. (30)). -/
@[expose] def DiscretizedSolution.IsFeasible {n_x n_u n_b n_r m n_h : ℕ}
    {D : DiscretizedDOP n_x n_u n_b n_r m n_h}
    (sol : DiscretizedSolution D) (hn_h : 1 ≤ n_h) : Prop :=
  D.prob.b (lgrStateInterp (sol.x ⟨0, hn_h⟩) (-1))
      (lgrStateInterp (sol.x ⟨n_h - 1, Nat.sub_lt hn_h zero_lt_one⟩) 1) = 0 ∧
    (∀ (i : ℕ) (hi : i + 1 < n_h),
      lgrStateInterp (sol.x ⟨i + 1, hi⟩) (-1) = lgrStateInterp (sol.x ⟨i, by omega⟩) 1) ∧
    (∀ (i : Fin n_h) (j : Fin (m + 1)),
      D.prob.r
        (fun k ↦ (2 / (sol.tFlex.nodes i.succ - sol.tFlex.nodes i.castSucc)) *
          deriv (fun τ ↦ lgrStateInterp (sol.x i) τ k) (Quadrature.lgrNode (m + 1) j))
        (lgrStateInterp (sol.x i) (Quadrature.lgrNode (m + 1) j))
        (lgrInputInterp (sol.u i) (Quadrature.lgrNode (m + 1) j))
        (affineSubintervalMap (Quadrature.lgrNode (m + 1) j)
          (sol.tFlex.nodes i.castSucc) (sol.tFlex.nodes i.succ)) = 0) ∧
    (∀ (i : Fin n_h) (k_x : Fin n_x) (j : Fin (m + 2)),
      (lagrangeToBernsteinMatrix (m + 1) (lgrStateNodes m)).mulVec (fun r ↦ sol.x i r k_x) j ∈
        Set.Icc (D.prob.xLower k_x) (D.prob.xUpper k_x)) ∧
    (∀ (i : Fin n_h) (k_u : Fin n_u) (j : Fin (m + 1)),
      (lagrangeToBernsteinMatrix m (Quadrature.lgrNode (m + 1))).mulVec
        (fun r ↦ sol.u i r k_u) j ∈
        Set.Icc (D.prob.uLower k_u) (D.prob.uUpper k_u)) ∧
    IsFlexiblyBoundedGrid D.tFixed D.φ sol.tFlex

/-- **Main Rigorous Constraint Satisfaction Theorem (Sections IV-E–G)**:
if $(x, u, \stackrel{\leftrightarrow}{t})$ is feasible for the discretized problem `(\text{P}_n)`,
then the reconstructed continuous-time state trajectory $x_{\mathrm{pw}}(t)$ is continuous on
$[t_0, t_f]$ and both $x_{\mathrm{pw}}(t) \in \mathbb{X}$ and $u_{\mathrm{pw}}(t) \in \mathbb{U}$
hold for **every** $t \in [t_0, t_f]$. -/
theorem discretizedSolution_satisfies_box_constraints {n_x n_u n_b n_r m n_h : ℕ}
    {D : DiscretizedDOP n_x n_u n_b n_r m n_h}
    (sol : DiscretizedSolution D) (hn_h : 1 ≤ n_h)
    (hfeas : sol.IsFeasible hn_h) :
    ContinuousOn (piecewiseStateInterp sol.tFlex hn_h sol.x) (Set.Icc D.prob.t₀ D.prob.tf) ∧
      ∀ t ∈ Set.Icc D.prob.t₀ D.prob.tf,
        piecewiseStateInterp sol.tFlex hn_h sol.x t ∈ boxSet n_x D.prob.xLower D.prob.xUpper ∧
          piecewiseInputInterp sol.tFlex hn_h sol.u t ∈
            boxSet n_u D.prob.uLower D.prob.uUpper := by
  rcases hfeas with ⟨_, hcont, _, hbx, hbu, _⟩
  refine ⟨continuousOn_piecewiseStateInterp sol.tFlex hn_h sol.x hcont, fun t ht ↦ ?_⟩
  set i := gridInterval sol.tFlex hn_h t
  have ht_sub := gridInterval_mem_Icc sol.tFlex hn_h ht
  have hab : sol.tFlex.nodes i.castSucc < sol.tFlex.nodes i.succ :=
    sol.tFlex.strictMono Fin.castSucc_lt_succ
  have hτ : invAffineSubintervalMap t (sol.tFlex.nodes i.castSucc) (sol.tFlex.nodes i.succ) ∈
      Set.Icc (-1 : ℝ) 1 := invAffineSubintervalMap_mem_Icc hab ht_sub
  refine ⟨fun k_x ↦ ?_, fun k_u ↦ ?_⟩
  · exact lagrange_mem_Icc_of_coeff_mem_Icc (injective_lgrStateNodes m)
      (fun r ↦ sol.x i r k_x) (hbx i k_x) hτ
  · exact lagrange_mem_Icc_of_coeff_mem_Icc (Quadrature.injective_lgrNode (m + 1))
      (fun r ↦ sol.u i r k_u) (hbu i k_u) hτ

/-- Non-degenerate witness showing `DiscretizedDOP` and `DiscretizedSolution.IsFeasible` are
jointly inhabited on a 2-subinterval ($n_h = 2$), degree-2 ($m = 1$) flexible discretization
with $\phi_i = 1/2$, flexed grid `![0, 1/3, 1] ≠ ![0, 1/2, 1]`, non-constant state $x(t) = t$,
and control $u(t) = 1$. -/
theorem discretizedSolution_isFeasible_witness :
    ∃ (D : DiscretizedDOP 1 1 1 1 1 2) (sol : DiscretizedSolution D),
      (∀ i, D.φ i = 1 / 2) ∧ sol.tFlex.nodes ≠ D.tFixed.nodes ∧
        sol.IsFeasible (by decide) ∧
        piecewiseStateInterp sol.tFlex (by decide) sol.x 0 0 ≠
          piecewiseStateInterp sol.tFlex (by decide) sol.x 1 0 := by
  let P : DynamicOptProblem 1 1 1 1 :=
    { t₀ := 0, tf := 1, ht := zero_lt_one, m := fun _ _ ↦ 0, l := fun x u _ ↦ (x 0) ^ 2 + (u 0) ^ 2
      b := fun x₀ xf _ ↦ xf 0 - x₀ 0 - 1, r := fun dx _ u _ _ ↦ dx 0 - u 0
      xLower := ![0], xUpper := ![1], uLower := ![0], uUpper := ![2] }
  let tFixed : FixedGrid 0 1 2 :=
    { nodes := ![0, 1 / 2, 1]
      strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num
      left_eq := rfl, right_eq := rfl }
  let D : DiscretizedDOP 1 1 1 1 1 2 :=
    { prob := P, tFixed := tFixed, φ := fun _ ↦ 1 / 2, hφ := fun _ ↦ ⟨by norm_num, by norm_num⟩ }
  let tFlex : FlexibleGrid 0 1 2 :=
    { nodes := ![0, 1 / 3, 1]
      strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all; norm_num
      left_eq := rfl, right_eq := rfl }
  let sol : DiscretizedSolution D :=
    { tFlex := tFlex
      x := fun i j _ ↦
        affineSubintervalMap (lgrStateNodes 1 j) (tFlex.nodes i.castSucc) (tFlex.nodes i.succ)
      u := fun _ _ _ ↦ 1 }
  have hx_interp : ∀ (i : Fin 2) (τ : ℝ), lgrStateInterp (sol.x i) τ 0 =
      affineSubintervalMap τ (tFlex.nodes i.castSucc) (tFlex.nodes i.succ) := by
    intro i τ
    let a := tFlex.nodes i.castSucc; let b := tFlex.nodes i.succ
    let p : ℝ[X] := Polynomial.C ((a + b) / 2) + Polynomial.C ((b - a) / 2) * Polynomial.X
    have hp : p.natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    have hp_eval : ∀ s, p.eval s = affineSubintervalMap s a b := fun s ↦ by
      simp [p, affineSubintervalMap]; ring
    have hpy : (fun j : Fin 3 ↦ sol.x i j 0) = fun j ↦ p.eval (lgrStateNodes 1 j) := by
      ext j; rw [hp_eval]
    rw [lgrStateInterp, hpy, Lagrange.nodalReconstruct_eval_poly (injective_lgrStateNodes 1) hp τ,
      hp_eval]
  have hcont : ∀ (i : ℕ) (hi : i + 1 < 2),
      lgrStateInterp (sol.x ⟨i + 1, hi⟩) (-1) = lgrStateInterp (sol.x ⟨i, by omega⟩) 1 := by
    intro i hi; obtain rfl : i = 0 := by omega
    funext k; fin_cases k
    change lgrStateInterp (sol.x 1) (-1) 0 = lgrStateInterp (sol.x 0) 1 0
    rw [hx_interp 1, hx_interp 0, affineSubintervalMap_neg_one, affineSubintervalMap_one]; rfl
  have hfeas : sol.IsFeasible (by decide) := by
    refine ⟨?_, hcont, ?_, ?_, ?_, ?_⟩
    · ext k; fin_cases k; simp only [D, P, Pi.zero_apply]
      change lgrStateInterp (sol.x 1) 1 0 - lgrStateInterp (sol.x 0) (-1) 0 - 1 = 0
      rw [hx_interp 0, hx_interp 1, affineSubintervalMap_neg_one, affineSubintervalMap_one]
      simp [tFlex]
    · intro i j; ext k; fin_cases k
      have hu : lgrInputInterp (sol.u i) (Quadrature.lgrNode 2 j) 0 = 1 :=
        Lagrange.nodalReconstruct_const (Quadrature.injective_lgrNode 2) 1 _
      dsimp only [D, P]; rw [hu]; dsimp only [sol]
      let a := tFlex.nodes i.castSucc; let b := tFlex.nodes i.succ
      have hfn : (fun τ ↦ lgrStateInterp (sol.x i) τ 0) = fun τ ↦ affineSubintervalMap τ a b :=
        funext (hx_interp i)
      have hne : b - a ≠ 0 := (sub_pos.mpr (tFlex.strictMono Fin.castSucc_lt_succ)).ne'
      rw [hfn, (hasDerivAt_affineSubintervalMap (Quadrature.lgrNode 2 j) a b).deriv,
        show tFlex.nodes i.succ = b from rfl, show tFlex.nodes i.castSucc = a from rfl]
      simp only [Pi.zero_apply]; field_simp [hne]; ring
    · intro i k_x j; fin_cases k_x
      let a := tFlex.nodes i.castSucc; let b := tFlex.nodes i.succ
      have hV : (scaledVandermonde 2 (lgrStateNodes 1)).mulVec ![a, b - a, 0] =
          fun r ↦ sol.x i r 0 := by
        ext r; fin_cases r <;>
          (simp [scaledVandermonde_def, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply,
            scaledNodes_apply, sol, affineSubintervalMap, Fin.sum_univ_succ]; ring)
      have hC : (lagrangeToBernsteinMatrix 2 (lgrStateNodes 1)).mulVec (fun r ↦ sol.x i r 0) =
          ![a, (a + b) / 2, b] := by
        rw [lagrangeToBernsteinMatrix_def, ← hV, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          nonsing_inv_mul_scaledVandermonde (injective_lgrStateNodes 1), Matrix.mul_one]
        ext q; fin_cases q <;>
          simp [Matrix.mulVec, dotProduct, bernsteinCoeffMatrix_def, Fin.sum_univ_three]
        ring
      rw [hC]; fin_cases i <;> fin_cases j <;> simp [D, P, a, b, tFlex] <;> norm_num
    · intro i k_u j; fin_cases k_u
      have hV : (scaledVandermonde 1 (Quadrature.lgrNode 2)).mulVec ![1, 0] =
          fun r ↦ sol.u i r 0 := by
        ext r; fin_cases r <;> simp [scaledVandermonde_def, Matrix.mulVec, dotProduct,
          Matrix.vandermonde_apply, sol]
      have hC : (lagrangeToBernsteinMatrix 1 (Quadrature.lgrNode 2)).mulVec (fun r ↦ sol.u i r 0) =
          ![1, 1] := by
        rw [lagrangeToBernsteinMatrix_def, ← hV, Matrix.mulVec_mulVec, Matrix.mul_assoc,
          nonsing_inv_mul_scaledVandermonde (Quadrature.injective_lgrNode 2), Matrix.mul_one]
        ext q; fin_cases q <;> simp [Matrix.mulVec, dotProduct, bernsteinCoeffMatrix_def]
      rw [hC]; fin_cases j <;> simp [D, P]
    · intro i; fin_cases i <;>
        simp only [D, sol, tFixed, tFlex, Set.mem_Icc] <;> constructor <;> norm_num
  have hval : ∀ (i : Fin 2) (t : ℝ), t ∈ Set.Icc (tFlex.nodes i.castSucc) (tFlex.nodes i.succ) →
      piecewiseStateInterp sol.tFlex (by decide) sol.x t 0 = t := by
    intro i t ht
    have h := congrFun
      (piecewiseStateInterp_eqOn_subinterval sol.tFlex (by decide) sol.x hcont i ht) 0
    dsimp only at h
    rw [show sol.tFlex = tFlex from rfl] at h
    rw [h, hx_interp i, affineSubintervalMap_invAffineSubintervalMap
      (tFlex.strictMono Fin.castSucc_lt_succ)]
  have h0 : piecewiseStateInterp sol.tFlex (by decide) sol.x 0 0 = 0 :=
    hval 0 0 (by simp [tFlex])
  have h1 : piecewiseStateInterp sol.tFlex (by decide) sol.x 1 0 = 1 :=
    hval 1 1 (by simp [tFlex]; norm_num)
  refine ⟨D, sol, fun _ ↦ rfl, ?_, hfeas, ?_⟩
  · intro heq; have h := congrFun heq 1; norm_num [D, sol, tFixed, tFlex] at h
  · rw [h0, h1]; norm_num

end DiscretizedDOPAndGuarantee

section AssessmentCriteriaAndBenchmarks

/-- Pointwise inequality constraint violation $v(t; y, y_\ell, y_u)$ (Section V-C2, Eq. (47)). -/
@[expose] noncomputable def pointwiseViolation (y : ℝ → ℝ) (y_l y_u t : ℝ) : ℝ :=
  if y t < y_l then y_l - y t
  else if y_u < y t then y t - y_u
  else 0

lemma pointwiseViolation_nonneg (y : ℝ → ℝ) (y_l y_u t : ℝ) :
    0 ≤ pointwiseViolation y y_l y_u t := by
  unfold pointwiseViolation; split_ifs <;> linarith

lemma pointwiseViolation_eq_zero_of_mem_Icc {y : ℝ → ℝ} {y_l y_u t : ℝ}
    (ht : y t ∈ Set.Icc y_l y_u) : pointwiseViolation y y_l y_u t = 0 := by
  unfold pointwiseViolation; simp [not_lt.mpr ht.1, not_lt.mpr ht.2]

/-- Total inequality constraint violation norm (Section V-C2, Eq. (48)):
$\sum_{k_u} \| v(\cdot; u^*_{k_u}, u_{\ell, k_u}, u_{u, k_u}) \|_2 +
 \sum_{k_x} \| v(\cdot; x^*_{k_x}, x_{\ell, k_x}, x_{u, k_x}) \|_2$. -/
@[expose] noncomputable def totalInequalityViolation {n_x n_u : ℕ} (t₀ tf : ℝ)
    (x_l x_u : Fin n_x → ℝ) (u_l u_u : Fin n_u → ℝ)
    (x : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) : ℝ :=
  (∑ k_u : Fin n_u, Real.sqrt (∫ t in t₀..tf,
    (pointwiseViolation (fun s ↦ u s k_u) (u_l k_u) (u_u k_u) t) ^ 2)) +
  (∑ k_x : Fin n_x, Real.sqrt (∫ t in t₀..tf,
    (pointwiseViolation (fun s ↦ x s k_x) (x_l k_x) (x_u k_x) t) ^ 2))

/-- Any feasible solution of `(\text{P}_n)` has zero total inequality constraint violation
(Section V-B–C2). -/
theorem totalInequalityViolation_eq_zero_of_feasible {n_x n_u n_b n_r m n_h : ℕ}
    {D : DiscretizedDOP n_x n_u n_b n_r m n_h}
    (sol : DiscretizedSolution D) (hn_h : 1 ≤ n_h) (hfeas : sol.IsFeasible hn_h) :
    totalInequalityViolation D.prob.t₀ D.prob.tf
      D.prob.xLower D.prob.xUpper D.prob.uLower D.prob.uUpper
      (piecewiseStateInterp sol.tFlex hn_h sol.x)
      (piecewiseInputInterp sol.tFlex hn_h sol.u) = 0 := by
  have hbox := (discretizedSolution_satisfies_box_constraints sol hn_h hfeas).2
  have huIcc : Set.uIcc D.prob.t₀ D.prob.tf = Set.Icc D.prob.t₀ D.prob.tf :=
    Set.uIcc_of_le D.prob.ht.le
  unfold totalInequalityViolation
  have hu0 : ∀ k_u : Fin n_u,
      ∫ t in D.prob.t₀..D.prob.tf,
        (pointwiseViolation (fun s ↦ piecewiseInputInterp sol.tFlex hn_h sol.u s k_u)
          (D.prob.uLower k_u) (D.prob.uUpper k_u) t) ^ 2 = 0 := fun k_u ↦ by
    have hc : ∫ t in D.prob.t₀..D.prob.tf,
        (pointwiseViolation (fun s ↦ piecewiseInputInterp sol.tFlex hn_h sol.u s k_u)
          (D.prob.uLower k_u) (D.prob.uUpper k_u) t) ^ 2 =
        ∫ _ in D.prob.t₀..D.prob.tf, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [huIcc] at ht
        rw [pointwiseViolation_eq_zero_of_mem_Icc
          (y := fun s ↦ piecewiseInputInterp sol.tFlex hn_h sol.u s k_u) ((hbox t ht).2 k_u),
          sq, mul_zero]
    rw [hc, intervalIntegral.integral_zero]
  have hx0 : ∀ k_x : Fin n_x,
      ∫ t in D.prob.t₀..D.prob.tf,
        (pointwiseViolation (fun s ↦ piecewiseStateInterp sol.tFlex hn_h sol.x s k_x)
          (D.prob.xLower k_x) (D.prob.xUpper k_x) t) ^ 2 = 0 := fun k_x ↦ by
    have hc : ∫ t in D.prob.t₀..D.prob.tf,
        (pointwiseViolation (fun s ↦ piecewiseStateInterp sol.tFlex hn_h sol.x s k_x)
          (D.prob.xLower k_x) (D.prob.xUpper k_x) t) ^ 2 =
        ∫ _ in D.prob.t₀..D.prob.tf, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [huIcc] at ht
        rw [pointwiseViolation_eq_zero_of_mem_Icc
          (y := fun s ↦ piecewiseStateInterp sol.tFlex hn_h sol.x s k_x) ((hbox t ht).1 k_x),
          sq, mul_zero]
    rw [hc, intervalIntegral.integral_zero]
  simp [hu0, hx0]

/-- Nonzero evaluation witness showing `totalInequalityViolation` does not trivially collapse:
for $x(t) = 2$ violating $x \in [0, 1]$ and $u(t) = 0 \in [0, 1]$ on $[0, 1]$,
`totalInequalityViolation = 1`. -/
theorem totalInequalityViolation_nonzero_witness :
    totalInequalityViolation (0 : ℝ) 1 ![0] ![1] ![0] ![1]
      (fun _ _ ↦ 2) (fun _ _ ↦ 0) = 1 := by
  unfold totalInequalityViolation pointwiseViolation
  simp [intervalIntegral.integral_const]; norm_num

/-- Dynamic constraint violation norm (Section V-C3, Eq. (49)):
$\frac{1}{n_x} \sum_{k=1}^{n_x} \| r_k(\dot{x}^*(\cdot), x^*(\cdot), u^*(\cdot), \cdot) \|_2$,
evaluated using the derivative $\dot{x}^*(t) = \mathrm{deriv}\ x^*\ t$. -/
@[expose] noncomputable def dynamicViolationNorm {n_x n_u n_b : ℕ}
    (P : DynamicOptProblem n_x n_u n_b n_x)
    (x : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) : ℝ :=
  (1 / (n_x : ℝ)) * ∑ k : Fin n_x,
    Real.sqrt (∫ t in P.t₀..P.tf, (P.r (deriv x t) (x t) (u t) t k) ^ 2)

/-- Any continuous-time feasible state-input pair $(x, u)$ has zero dynamic constraint violation
norm (Section V-C3). -/
theorem dynamicViolationNorm_eq_zero_of_isFeasible {n_x n_u n_b : ℕ}
    (P : DynamicOptProblem n_x n_u n_b n_x)
    {x : ℝ → Fin n_x → ℝ} {u : ℝ → Fin n_u → ℝ}
    (hfeas : P.IsFeasible x u) :
    dynamicViolationNorm P x u = 0 := by
  have hae_uIoc : ∀ᵐ t ∂volume.restrict (Set.uIoc P.t₀ P.tf),
      P.r (deriv x t) (x t) (u t) t = 0 := by
    rw [Set.uIoc_of_le P.ht.le]
    exact ae_restrict_of_ae_restrict_of_subset Set.Ioc_subset_Icc_self
      (hfeas.2.2.1.mono fun _ ht ↦ ht.2)
  unfold dynamicViolationNorm
  have hk0 : ∀ k : Fin n_x,
      ∫ t in P.t₀..P.tf, (P.r (deriv x t) (x t) (u t) t k) ^ 2 = 0 := fun k ↦ by
    have hc : ∫ t in P.t₀..P.tf, (P.r (deriv x t) (x t) (u t) t k) ^ 2 =
        ∫ _ in P.t₀..P.tf, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_uIoc] at hae_uIoc
      filter_upwards [hae_uIoc] with t ht hmem
      simp [congrFun (ht hmem) k]
    rw [hc, intervalIntegral.integral_zero]
  simp [hk0]

/-- Nonzero evaluation witness showing `dynamicViolationNorm` does not trivially collapse:
for $\dot{x} - u = 0$ on $[0, 1]$, evaluating at $x(t) = t$ and $u(t) = 0$ yields
`dynamicViolationNorm P x u = 1`. -/
theorem dynamicViolationNorm_nonzero_witness :
    ∃ (P : DynamicOptProblem 1 1 1 1) (x : ℝ → Fin 1 → ℝ) (u : ℝ → Fin 1 → ℝ),
      P.t₀ = 0 ∧ P.tf = 1 ∧ dynamicViolationNorm P x u = 1 := by
  let P : DynamicOptProblem 1 1 1 1 :=
    { t₀ := 0, tf := 1, ht := zero_lt_one, m := fun _ _ ↦ 0, l := fun _ _ _ ↦ 0
      b := fun x₀ _ ↦ x₀, r := fun dx _ u _ _ ↦ dx 0 - u 0
      xLower := ![0], xUpper := ![1], uLower := ![0], uUpper := ![1] }
  let x : ℝ → Fin 1 → ℝ := fun t _ ↦ t
  let u : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
  refine ⟨P, x, u, rfl, rfl, ?_⟩
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (fun _ : Fin 1 ↦ (1 : ℝ)) t :=
    fun t ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_id t
  have hd : ∀ t : ℝ, deriv x t 0 = 1 := fun t ↦ congrFun (hx_deriv t).deriv 0
  unfold dynamicViolationNorm
  simp [P, x, u, hd, intervalIntegral.integral_const]

/-- Bryson–Denham double-integrator DOP (`\cite[Sect. 3.11]{bryson_applied_1975}`, Section V-A,
Eqs. (44) and (46)): state $x = (r, v)$ on $[0, 1]$, single input $u$, dynamics
$\dot{r} = v, \dot{v} = u$, boundary conditions $r(0) = 0, v(0) = 1, r(1) = 0, v(1) = -1$,
state path constraint $r(t) \le \ell$ (with $\ell = 0.2 = 1/5$), and cost
$\int_0^1 \frac{1}{2} u(t)^2 \, dt$. -/
@[expose] noncomputable def brysonDenhamProblem (l_bound : ℝ) (r_min v_min v_max u_min u_max : ℝ) :
    DynamicOptProblem 2 1 4 2 where
  t₀ := 0; tf := 1; ht := zero_lt_one; m := fun _ _ ↦ 0; l := fun _ u _ ↦ (1 / 2 : ℝ) * (u 0) ^ 2
  b := fun x₀ xf ↦ ![x₀ 0, x₀ 1 - 1, xf 0, xf 1 + 1]
  r := fun dx x u _ ↦ ![dx 0 - x 1, dx 1 - u 0]
  xLower := ![r_min, v_min]; xUpper := ![l_bound, v_max]; uLower := ![u_min]; uUpper := ![u_max]

/-- Analytical optimal state trajectory $x^*(t) = (r^*(t), v^*(t))$ for the Bryson–Denham problem
with upper position bound $\ell = 1/5 \in [1/6, 1/4]$ and midpoint touch at $t = 1/2$
(`\cite[Sect. 3.11]{bryson_applied_1975}`). -/
@[expose] noncomputable def brysonDenhamAnalyticalState (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ (1 / 2 : ℝ) then
    ![t - (8 / 5 : ℝ) * t ^ 2 + (4 / 5 : ℝ) * t ^ 3,
      (1 - 2 * t) * (1 - (6 / 5 : ℝ) * t)]
  else
    ![(1 - t) - (8 / 5 : ℝ) * (1 - t) ^ 2 + (4 / 5 : ℝ) * (1 - t) ^ 3,
      -(2 * t - 1) * ((6 / 5 : ℝ) * t - 1 / 5)]

/-- Analytical optimal control $u^*(t)$ for the Bryson–Denham problem with $\ell = 1/5$. -/
@[expose] noncomputable def brysonDenhamAnalyticalControl (t : ℝ) : Fin 1 → ℝ :=
  if t ≤ (1 / 2 : ℝ) then
    ![-(16 / 5 : ℝ) + (24 / 5 : ℝ) * t]
  else
    ![(8 / 5 : ℝ) - (24 / 5 : ℝ) * t]

private lemma hasDerivAt_piecewise_half {f₁ f₂ : ℝ → ℝ} {d₁ d₂ : ℝ} (t : ℝ)
    (hf₁ : HasDerivAt f₁ d₁ t) (hf₂ : HasDerivAt f₂ d₂ t)
    (hval : f₁ (1 / 2) = f₂ (1 / 2)) (hder : t = 1 / 2 → d₁ = d₂) :
    HasDerivAt (fun s ↦ if s ≤ (1 / 2 : ℝ) then f₁ s else f₂ s)
      (if t ≤ (1 / 2 : ℝ) then d₁ else d₂) t := by
  rcases lt_trichotomy t (1 / 2 : ℝ) with hlt | rfl | hgt
  · simp only [hlt.le, ↓reduceIte]
    exact hf₁.congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      simp only [(Set.mem_Iio.mp hs).le, ↓reduceIte])
  · simp only [le_rfl, ↓reduceIte]
    have hL : HasDerivWithinAt (fun s ↦ if s ≤ (1 / 2 : ℝ) then f₁ s else f₂ s) d₁
        (Set.Iic (1 / 2 : ℝ)) (1 / 2 : ℝ) :=
      hf₁.hasDerivWithinAt.congr (fun s hs ↦ by simp only [Set.mem_Iic.mp hs, ↓reduceIte])
        (by simp only [le_rfl, ↓reduceIte])
    have hR : HasDerivWithinAt (fun s ↦ if s ≤ (1 / 2 : ℝ) then f₁ s else f₂ s) d₁
        (Set.Ici (1 / 2 : ℝ)) (1 / 2 : ℝ) := by
      refine (hder rfl ▸ hf₂.hasDerivWithinAt).congr (fun s hs ↦ ?_)
        (by simp only [le_rfl, ↓reduceIte, hval])
      split_ifs with h
      · rw [le_antisymm h (Set.mem_Ici.mp hs), hval]
      · rfl
    exact hasDerivWithinAt_univ.mp (by simpa only [Set.Iic_union_Ici] using hL.union hR)
  · simp only [not_le.mpr hgt, ↓reduceIte]
    exact hf₂.congr_of_eventuallyEq (by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      simp only [not_le.mpr (Set.mem_Ioi.mp hs), ↓reduceIte])

private lemma hasDerivAt_brysonDenhamAnalyticalState_r (t : ℝ) :
    HasDerivAt (fun s ↦ brysonDenhamAnalyticalState s 0)
      (brysonDenhamAnalyticalState t 1) t := by
  let f₁ : ℝ → ℝ := fun s ↦ s - (8 / 5 : ℝ) * s ^ 2 + (4 / 5 : ℝ) * s ^ 3
  let f₂ : ℝ → ℝ := fun s ↦ (1 - s) - (8 / 5 : ℝ) * (1 - s) ^ 2 + (4 / 5 : ℝ) * (1 - s) ^ 3
  have hf₁ : HasDerivAt f₁ ((1 - 2 * t) * (1 - (6 / 5 : ℝ) * t)) t :=
    (((hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).const_mul (8 / 5 : ℝ))).add
      ((hasDerivAt_pow 3 t).const_mul (4 / 5 : ℝ))).congr_deriv (by ring)
  have hf₂ : HasDerivAt f₂ (-(2 * t - 1) * ((6 / 5 : ℝ) * t - 1 / 5)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by simpa using (hasDerivAt_id t).const_sub 1
    exact ((h1.sub ((h1.pow 2).const_mul (8 / 5 : ℝ))).add
      ((h1.pow 3).const_mul (4 / 5 : ℝ))).congr_deriv (by ring)
  have hp := hasDerivAt_piecewise_half t hf₁ hf₂ (by dsimp [f₁, f₂]; norm_num)
    (fun h ↦ by subst h; norm_num)
  refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_ <;>
    (dsimp only [brysonDenhamAnalyticalState]; split_ifs <;> rfl)

private lemma hasDerivAt_brysonDenhamAnalyticalState_v (t : ℝ) :
    HasDerivAt (fun s ↦ brysonDenhamAnalyticalState s 1)
      (brysonDenhamAnalyticalControl t 0) t := by
  let f₁ : ℝ → ℝ := fun s ↦ (1 - 2 * s) * (1 - (6 / 5 : ℝ) * s)
  let f₂ : ℝ → ℝ := fun s ↦ -(2 * s - 1) * ((6 / 5 : ℝ) * s - 1 / 5)
  have hf₁ : HasDerivAt f₁ (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * t) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1
    have hb : HasDerivAt (fun s : ℝ ↦ 1 - (6 / 5 : ℝ) * s) (-(6 / 5 : ℝ)) t := by
      simpa using ((hasDerivAt_id t).const_mul (6 / 5 : ℝ)).const_sub 1
    exact (ha.mul hb).congr_deriv (by ring)
  have hf₂ : HasDerivAt f₂ ((8 / 5 : ℝ) - (24 / 5 : ℝ) * t) t := by
    have ha : HasDerivAt (fun s : ℝ ↦ -(2 * s - 1)) (-2) t :=
      (by simpa using ((hasDerivAt_id t).const_mul 2).const_sub 1 :
        HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ by ring)
    have hb : HasDerivAt (fun s : ℝ ↦ (6 / 5 : ℝ) * s - 1 / 5) (6 / 5 : ℝ) t := by
      simpa using ((hasDerivAt_id t).const_mul (6 / 5 : ℝ)).sub_const (1 / 5 : ℝ)
    exact (ha.mul hb).congr_deriv (by ring)
  have hp := hasDerivAt_piecewise_half t hf₁ hf₂ (by dsimp [f₁, f₂]; norm_num)
    (fun h ↦ by subst h; norm_num)
  refine (hp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only [brysonDenhamAnalyticalState]; split_ifs <;> rfl
  · dsimp only [brysonDenhamAnalyticalControl]; split_ifs <;> rfl

private lemma hasDerivAt_brysonDenhamAnalyticalState (t : ℝ) :
    HasDerivAt brysonDenhamAnalyticalState
      ![brysonDenhamAnalyticalState t 1, brysonDenhamAnalyticalControl t 0] t := by
  rw [hasDerivAt_pi]; intro k; fin_cases k
  · simpa using hasDerivAt_brysonDenhamAnalyticalState_r t
  · simpa using hasDerivAt_brysonDenhamAnalyticalState_v t

private lemma continuous_brysonDenhamAnalyticalControl_zero :
    Continuous (fun t ↦ brysonDenhamAnalyticalControl t 0) := by
  have hc : Continuous (fun t : ℝ ↦
      if t ≤ (1 / 2 : ℝ) then -(16 / 5 : ℝ) + (24 / 5 : ℝ) * t
      else (8 / 5 : ℝ) - (24 / 5 : ℝ) * t) :=
    Continuous.if_le (by continuity) (by continuity) continuous_id continuous_const
      (fun t ht ↦ by rw [ht]; norm_num)
  exact hc.congr fun t ↦ by dsimp only [brysonDenhamAnalyticalControl]; split_ifs <;> rfl

private lemma ac_of_continuous_hasDerivAt {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : Continuous f') : AbsolutelyContinuousOnInterval f 0 1 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'.continuousOn
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC 0 ⟨le_rfl, zero_le_one⟩)
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal C) ?_
  rw [Set.uIcc_of_le zero_le_one]
  refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t _ ↦ (hf t).hasDerivWithinAt) fun t ht ↦ NNReal.coe_le_coe.mp ?_
  rw [coe_nnNorm, Real.coe_toNNReal C hC0]; exact hC t ht

/-- Optimality of the analytical Bryson–Denham solution `(brysonDenhamAnalyticalState,
brysonDenhamAnalyticalControl)` among all continuous-time feasible trajectories $(x, u)$ with
absolutely continuous state components on $[0, 1]$ (`\cite[Sect. 3.11]{bryson_applied_1975}`). -/
theorem brysonDenhamAnalytical_optimal
    {x : ℝ → Fin 2 → ℝ} {u : ℝ → Fin 1 → ℝ}
    (hfeas : (brysonDenhamProblem (1 / 5) (-1) (-2) 2 (-4) 4).IsFeasible x u)
    (hx_ac : ∀ k : Fin 2, AbsolutelyContinuousOnInterval (fun t ↦ x t k) 0 1) :
    (brysonDenhamProblem (1 / 5) (-1) (-2) 2 (-4) 4).cost
        brysonDenhamAnalyticalState brysonDenhamAnalyticalControl ≤
      (brysonDenhamProblem (1 / 5) (-1) (-2) 2 (-4) 4).cost x u := by
  set P := brysonDenhamProblem (1 / 5) (-1) (-2) 2 (-4) 4
  let r : ℝ → ℝ := fun t ↦ x t 0; let v : ℝ → ℝ := fun t ↦ x t 1
  let u₀ : ℝ → ℝ := fun t ↦ u t 0
  let r_s : ℝ → ℝ := fun t ↦ brysonDenhamAnalyticalState t 0
  let v_s : ℝ → ℝ := fun t ↦ brysonDenhamAnalyticalState t 1
  let u_s : ℝ → ℝ := fun t ↦ brysonDenhamAnalyticalControl t 0
  let dr : ℝ → ℝ := fun t ↦ r t - r_s t
  let dv : ℝ → ℝ := fun t ↦ v t - v_s t
  let du : ℝ → ℝ := fun t ↦ u₀ t - u_s t
  have hb := hfeas.2.1; dsimp only [P, brysonDenhamProblem] at hb
  have hb0 : r 0 = 0 := congrFun hb 0
  have hb2 : r 1 = 0 := congrFun hb 2
  have hb1 : v 0 = 1 := by have h := congrFun hb 1; simp at h; linarith [show v 0 = x 0 1 from rfl]
  have hb3 : v 1 = -1 := by have h := congrFun hb 3; simp at h; linarith [show v 1 = x 1 1 from rfl]
  have hdr0 : dr 0 = 0 := by simp [dr, hb0, r_s, brysonDenhamAnalyticalState]
  have hdv0 : dv 0 = 0 := by simp [dv, hb1, v_s, brysonDenhamAnalyticalState]
  have hdr1 : dr 1 = 0 := by simp [dr, hb2, r_s, brysonDenhamAnalyticalState]; norm_num
  have hdv1 : dv 1 = 0 := by simp [dv, hb3, v_s, brysonDenhamAnalyticalState]; norm_num
  have hdr_half : dr (1 / 2) ≤ 0 := by
    have hmem : (1 / 2 : ℝ) ∈ Set.Icc P.t₀ P.tf := by
      dsimp only [P, brysonDenhamProblem, Set.mem_Icc]; constructor <;> norm_num
    have hbox := (hfeas.2.2.2 (1 / 2) hmem).1 0
    dsimp only [P, brysonDenhamProblem, Set.mem_Icc, Matrix.cons_val_zero] at hbox
    have hrs : r_s (1 / 2) = 1 / 5 := by dsimp [r_s, brysonDenhamAnalyticalState]; norm_num
    dsimp [dr, r]; linarith [hbox.2]
  have hcont_v_s : Continuous v_s := (continuous_apply 1).comp
    (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_brysonDenhamAnalyticalState t).continuousAt)
  have hdr_ac : AbsolutelyContinuousOnInterval dr 0 1 := (hx_ac 0).sub
    (ac_of_continuous_hasDerivAt hasDerivAt_brysonDenhamAnalyticalState_r hcont_v_s)
  have hdv_ac : AbsolutelyContinuousOnInterval dv 0 1 := (hx_ac 1).sub
    (ac_of_continuous_hasDerivAt hasDerivAt_brysonDenhamAnalyticalState_v
      continuous_brysonDenhamAnalyticalControl_zero)
  have hsub1 : Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_right (by norm_num)
  have hsub2 : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc 0 1 := by
    rw [Set.uIcc_of_le (by norm_num), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc_left (by norm_num)
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) 1),
      deriv dr t = dv t ∧ deriv dv t = du t := by
    filter_upwards [hfeas.2.2.1] with t ⟨hdiff, hr0⟩
    dsimp only [P, brysonDenhamProblem] at hr0
    have hd0 : deriv x t 0 = deriv r t := (hasDerivAt_pi.mp hdiff.hasDerivAt 0).deriv.symm
    have hd1 : deriv x t 1 = deriv v t := (hasDerivAt_pi.mp hdiff.hasDerivAt 1).deriv.symm
    have hode0 : deriv r t = v t := by
      have h := congrFun hr0 0; simp only [Matrix.cons_val_zero, Pi.zero_apply] at h; linarith
    have hode1 : deriv v t = u₀ t := by
      have h := congrFun hr0 1; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply]
        at h; linarith [show u₀ t = u t 0 from rfl]
    have hdr' : deriv dr t = deriv r t - brysonDenhamAnalyticalState t 1 := by
      simpa [Pi.sub_def] using ((differentiableAt_pi.mp hdiff 0).hasDerivAt.sub
        (hasDerivAt_brysonDenhamAnalyticalState_r t)).deriv
    have hdv' : deriv dv t = deriv v t - brysonDenhamAnalyticalControl t 0 := by
      simpa [Pi.sub_def] using ((differentiableAt_pi.mp hdiff 1).hasDerivAt.sub
        (hasDerivAt_brysonDenhamAnalyticalState_v t)).deriv
    exact ⟨by dsimp [dv, r_s, v_s]; linarith, by dsimp [du, u_s]; linarith⟩
  have hae_sub : ∀ {a b : ℝ}, a ≤ b → Set.Ioc a b ⊆ Set.Icc 0 1 →
      ∀ᵐ t ∂volume.restrict (Set.uIoc a b), deriv dr t = dv t ∧ deriv dv t = du t :=
    fun hab hsub ↦ Set.uIoc_of_le hab ▸ ae_restrict_of_ae_restrict_of_subset hsub hae_deriv
  have hae_uIoc := hae_sub zero_le_one Set.Ioc_subset_Icc_self
  have hae_uIoc1 := hae_sub (a := 0) (b := 1 / 2) (by norm_num)
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right (by norm_num)))
  have hae_uIoc2 := hae_sub (a := 1 / 2) (b := 1) (by norm_num)
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num)))
  let uL : ℝ → ℝ := fun t ↦ -(16 / 5 : ℝ) + (24 / 5 : ℝ) * t
  let uR : ℝ → ℝ := fun t ↦ (8 / 5 : ℝ) - (24 / 5 : ℝ) * t
  have huL_ac : AbsolutelyContinuousOnInterval uL 0 (1 / 2) :=
    ((contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffOn
      : ContDiffOn ℝ 1 uL _).absolutelyContinuousOnInterval
  have huR_ac : AbsolutelyContinuousOnInterval uR (1 / 2) 1 :=
    ((contDiff_const.sub (contDiff_const.mul contDiff_id)).contDiffOn
      : ContDiffOn ℝ 1 uR _).absolutelyContinuousOnInterval
  have huL_deriv : ∀ t : ℝ, deriv uL t = 24 / 5 := fun t ↦
    (((hasDerivAt_id t).const_mul (24 / 5 : ℝ)).const_add _).congr_deriv (by ring) |>.deriv
  have huR_deriv : ∀ t : ℝ, deriv uR t = -(24 / 5 : ℝ) := fun t ↦
    (((hasDerivAt_id t).const_mul (24 / 5 : ℝ)).const_sub _).congr_deriv (by ring) |>.deriv
  have hI1 : ∫ t in (0 : ℝ)..(1 / 2), u_s t * du t =
      (-4 / 5 : ℝ) * dv (1 / 2) - (24 / 5 : ℝ) * dr (1 / 2) := by
    rw [ae_restrict_iff' measurableSet_uIoc] at hae_uIoc1
    have hc1 : ∫ t in (0 : ℝ)..(1 / 2), u_s t * du t =
        ∫ t in (0 : ℝ)..(1 / 2), uL t * deriv dv t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_uIoc1] with t ht hmem
      have hm : t ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
        Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ hmem
      have hus : u_s t = uL t := by
        dsimp only [u_s, uL, brysonDenhamAnalyticalControl]; split_ifs <;> [rfl; linarith [hm.2]]
      rw [hus, (ht hmem).2]
    have hc2 : ∫ t in (0 : ℝ)..(1 / 2), deriv uL t * dv t =
        ∫ t in (0 : ℝ)..(1 / 2), (24 / 5 : ℝ) * deriv dr t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_uIoc1] with t ht hmem; rw [huL_deriv t, (ht hmem).1]
    rw [hc1, huL_ac.integral_mul_deriv_eq_deriv_mul (hdv_ac.mono hsub1), hc2,
      intervalIntegral.integral_const_mul, (hdr_ac.mono hsub1).integral_deriv_eq_sub, hdr0, hdv0]
    dsimp only [uL]; ring
  have hI2 : ∫ t in (1 / 2 : ℝ)..1, u_s t * du t =
      (4 / 5 : ℝ) * dv (1 / 2) - (24 / 5 : ℝ) * dr (1 / 2) := by
    rw [ae_restrict_iff' measurableSet_uIoc] at hae_uIoc2
    have hc1 : ∫ t in (1 / 2 : ℝ)..1, u_s t * du t =
        ∫ t in (1 / 2 : ℝ)..1, uR t * deriv dv t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_uIoc2] with t ht hmem
      have hm : t ∈ Set.Ioc (1 / 2 : ℝ) 1 :=
        Set.uIoc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1) ▸ hmem
      have hus : u_s t = uR t := by
        dsimp only [u_s, uR, brysonDenhamAnalyticalControl]; split_ifs <;> [linarith [hm.1]; rfl]
      rw [hus, (ht hmem).2]
    have hc2 : ∫ t in (1 / 2 : ℝ)..1, deriv uR t * dv t =
        ∫ t in (1 / 2 : ℝ)..1, (-(24 / 5 : ℝ)) * deriv dr t := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hae_uIoc2] with t ht hmem; rw [huR_deriv t, (ht hmem).1]
    rw [hc1, huR_ac.integral_mul_deriv_eq_deriv_mul (hdv_ac.mono hsub2), hc2,
      intervalIntegral.integral_const_mul, (hdr_ac.mono hsub2).integral_deriv_eq_sub, hdr1, hdv1]
    dsimp only [uR]; ring
  have hdu_int : IntervalIntegrable du volume 0 1 := by
    refine hdv_ac.intervalIntegrable_deriv.congr_ae ?_
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    rw [ae_restrict_iff' measurableSet_uIoc] at hae_uIoc
    filter_upwards [hae_uIoc] with t ht hmem; exact (ht hmem).2
  have hdu_bound : ∀ t ∈ Set.uIoc (0 : ℝ) 1, ‖du t‖ ≤ 8 := fun t ht ↦ by
    rw [Set.uIoc_of_le zero_le_one] at ht
    have ht_icc := Set.Ioc_subset_Icc_self ht
    have hu_box := (hfeas.2.2.2 t ht_icc).2 0
    dsimp only [P, brysonDenhamProblem, Set.mem_Icc, Matrix.cons_val_zero] at hu_box
    have hus_bound : |u_s t| ≤ 4 := by
      dsimp only [u_s, brysonDenhamAnalyticalControl]; split_ifs <;> rw [abs_le] <;>
        simp only [Matrix.cons_val_zero] <;> constructor <;> linarith [ht_icc.1, ht_icc.2]
    rw [Real.norm_eq_abs]; dsimp only [du, u₀]
    linarith [abs_sub (u t 0) (u_s t), abs_le.mpr hu_box]
  have hprod_int : IntervalIntegrable (fun t ↦ u_s t * du t) volume 0 1 :=
    hdu_int.continuousOn_mul continuous_brysonDenhamAnalyticalControl_zero.continuousOn
  have hI_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, u_s t * du t := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hprod_int.mono_set hsub1) (hprod_int.mono_set hsub2), hI1, hI2]
    nlinarith [hdr_half]
  have hdu_sq_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (du t) ^ 2) volume 0 1 := by
    refine (hdu_int.abs.const_mul 4).mono_fun
      (by rw [Set.uIoc_of_le zero_le_one]
          exact ((hdu_int.1.aestronglyMeasurable).pow 2).const_mul (1 / 2 : ℝ)) ?_
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.of_forall fun t ht ↦ ?_
    have hbt := hdu_bound t ht; rw [Real.norm_eq_abs] at hbt
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    nlinarith [abs_nonneg (du t)]
  have hdu_sq_nonneg : 0 ≤ ∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * (du t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ ↦ by positivity
  have hus_sq_int : IntervalIntegrable (fun t ↦ (1 / 2 : ℝ) * (u_s t) ^ 2) volume 0 1 :=
    ((continuous_brysonDenhamAnalyticalControl_zero.pow 2).const_mul _).intervalIntegrable 0 1
  have hcost_diff :
      P.cost x u - P.cost brysonDenhamAnalyticalState brysonDenhamAnalyticalControl =
        (∫ t in (0 : ℝ)..1, u_s t * du t) + (∫ t in (0 : ℝ)..1, (1 / 2 : ℝ) * (du t) ^ 2) := by
    unfold DynamicOptProblem.cost; dsimp only [P, brysonDenhamProblem]; rw [zero_add, zero_add]
    have heq_fn : (fun t : ℝ ↦ (1 / 2 : ℝ) * (u t 0) ^ 2) =
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (u_s t) ^ 2 + (u_s t * du t + (1 / 2 : ℝ) * (du t) ^ 2)) :=
      funext fun t ↦ by dsimp only [du, u₀, u_s]; ring
    rw [heq_fn, intervalIntegral.integral_add hus_sq_int (hprod_int.add hdu_sq_int),
      intervalIntegral.integral_add hprod_int hdu_sq_int]; ring
  linarith

/-- Exact verification of continuous-time feasibility (`P.IsFeasible`, including continuity of
`brysonDenhamAnalyticalState`, boundary conditions, ODE dynamics $\dot{r} = v, \dot{v} = u$
a.e.\ on $[0, 1]$, and box constraints), cost
$\int_0^1 \frac{1}{2} u^*(t)^2 \, dt = 2 + 96(1/4 - \ell)^2 = \frac{56}{25}$, and global optimality
for the analytical Bryson–Denham solution with $\ell = 1/5$. -/
theorem brysonDenhamAnalytical_feasible_and_cost :
    let P := brysonDenhamProblem (1 / 5) (-1) (-2) 2 (-4) 4
    P.IsFeasible brysonDenhamAnalyticalState brysonDenhamAnalyticalControl ∧
      P.cost brysonDenhamAnalyticalState brysonDenhamAnalyticalControl = 56 / 25 ∧
      ∀ (x : ℝ → Fin 2 → ℝ) (u : ℝ → Fin 1 → ℝ),
        P.IsFeasible x u →
        (∀ k : Fin 2, AbsolutelyContinuousOnInterval (fun t ↦ x t k) 0 1) →
        P.cost brysonDenhamAnalyticalState brysonDenhamAnalyticalControl ≤ P.cost x u := by
  dsimp only
  set P := brysonDenhamProblem (1 / 5) (-1) (-2) 2 (-4) 4
  have hfeas : P.IsFeasible brysonDenhamAnalyticalState brysonDenhamAnalyticalControl := by
    refine ⟨(continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_brysonDenhamAnalyticalState t).continuousAt).continuousOn, ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [P, brysonDenhamProblem, brysonDenhamAnalyticalState] <;> norm_num
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hd := hasDerivAt_brysonDenhamAnalyticalState t
      refine ⟨hd.differentiableAt, ?_⟩
      rw [hd.deriv]; ext i; fin_cases i <;> simp [P, brysonDenhamProblem]
    · intro t ht
      dsimp only [P, brysonDenhamProblem] at ht; simp only [Set.mem_Icc] at ht
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · fin_cases k
        · dsimp only [P, brysonDenhamProblem, brysonDenhamAnalyticalState]
          split_ifs with hle
          · have h1 : 0 ≤ t * ((1 - (4 / 5 : ℝ) * t) ^ 2 + (4 / 25 : ℝ) * t ^ 2) :=
              mul_nonneg ht.1 (by positivity)
            have h2 : 0 ≤ (1 / 5 : ℝ) * (1 - 2 * t) ^ 2 * (1 - t) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr ht.2)
            simp only [Set.mem_Icc, Fin.zero_eta, Matrix.cons_val_zero]; constructor <;> linarith
          · push Not at hle; set s := 1 - t
            have hs0 : 0 ≤ s := sub_nonneg.mpr ht.2
            have hs1 : s ≤ 1 := by linarith [ht.1]
            have h1 : 0 ≤ s * ((1 - (4 / 5 : ℝ) * s) ^ 2 + (4 / 25 : ℝ) * s ^ 2) := by positivity
            have h2 : 0 ≤ (1 / 5 : ℝ) * (1 - 2 * s) ^ 2 * (1 - s) :=
              mul_nonneg (by positivity) (sub_nonneg.mpr hs1)
            simp only [Set.mem_Icc, Fin.zero_eta, Matrix.cons_val_zero]; constructor <;> linarith
        · dsimp only [P, brysonDenhamProblem, brysonDenhamAnalyticalState]
          split_ifs with hle <;>
            simp only [Set.mem_Icc, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] <;>
            constructor <;> nlinarith [ht.1, ht.2]
      · fin_cases k; dsimp only [P, brysonDenhamProblem, brysonDenhamAnalyticalControl]
        split_ifs <;> simp only [Set.mem_Icc, Fin.zero_eta, Matrix.cons_val_zero] <;>
          constructor <;> linarith [ht.1, ht.2]
  refine ⟨hfeas, ?_, fun _ _ hfeas_x hx_ac ↦ brysonDenhamAnalytical_optimal hfeas_x hx_ac⟩
  unfold DynamicOptProblem.cost; dsimp only [P, brysonDenhamProblem]; rw [zero_add]
  have hint : ∀ a b : ℝ, IntervalIntegrable
      (fun t : ℝ ↦ (1 / 2 : ℝ) * (brysonDenhamAnalyticalControl t 0) ^ 2) volume a b :=
    fun a b ↦ ((continuous_brysonDenhamAnalyticalControl_zero.pow 2).const_mul _).intervalIntegrable
      a b
  have hd1 : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
      HasDerivAt (fun s : ℝ ↦ (5 / 144 : ℝ) * (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * s) ^ 3)
        ((1 / 2 : ℝ) * (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * x) ^ 2) x := fun x _ ↦
    (((((hasDerivAt_id x).const_mul (24 / 5 : ℝ)).const_add (-(16 / 5 : ℝ))).pow 3).const_mul
      (5 / 144 : ℝ)).congr_deriv (by simp only [id_eq]; ring)
  have hd2 : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -(5 / 144 : ℝ) * ((8 / 5 : ℝ) - (24 / 5 : ℝ) * s) ^ 3)
        ((1 / 2 : ℝ) * ((8 / 5 : ℝ) - (24 / 5 : ℝ) * x) ^ 2) x := fun x _ ↦
    (((((hasDerivAt_id x).const_mul (24 / 5 : ℝ)).const_sub (8 / 5 : ℝ)).pow 3).const_mul
      (-(5 / 144 : ℝ))).congr_deriv (by simp only [id_eq]; ring)
  have h1 : ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ) * (brysonDenhamAnalyticalControl t 0) ^ 2 =
      28 / 25 := by
    have hc : ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ) * (brysonDenhamAnalyticalControl t 0) ^ 2 =
        ∫ t in (0 : ℝ)..(1 / 2), (1 / 2 : ℝ) * (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * t) ^ 2 :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp only [brysonDenhamAnalyticalControl, ht.2, ↓reduceIte, Matrix.cons_val_zero]
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      (Continuous.intervalIntegrable (by continuity) _ _)]; norm_num
  have h2 : ∫ t in (1 / 2 : ℝ)..1, (1 / 2 : ℝ) * (brysonDenhamAnalyticalControl t 0) ^ 2 =
      28 / 25 := by
    have hc : ∫ t in (1 / 2 : ℝ)..1, (1 / 2 : ℝ) * (brysonDenhamAnalyticalControl t 0) ^ 2 =
        ∫ t in (1 / 2 : ℝ)..1, (1 / 2 : ℝ) * ((8 / 5 : ℝ) - (24 / 5 : ℝ) * t) ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [brysonDenhamAnalyticalControl, not_le.mpr ht.1, ↓reduceIte, Matrix.cons_val_zero]
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
      (Continuous.intervalIntegrable (by continuity) _ _)]; norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 2)) (hint (1 / 2) 1), h1, h2]
  norm_num

/-- Constrained cart-pole swing-up DOP (`\cite[Sect. 6, App. E.1]{kelly_introduction_2017}`,
Section V-A, Eqs. (45) and (46)): four states $x = (q_1, q_2, \dot{q}_1, \dot{q}_2)$, single
input $u$, cart position path constraint $0 \le q_1(t) \le 1$, and running cost
$\int_{t_0}^{t_f} u(t)^2 \, dt$. -/
@[expose] noncomputable def cartPoleProblem (t₀ tf : ℝ) (ht : t₀ < tf)
    (m_c m_p L g d_f : ℝ) (v_min v_max ω_min ω_max u_min u_max : ℝ) :
    DynamicOptProblem 4 1 8 4 where
  t₀ := t₀; tf := tf; ht := ht; m := fun _ _ ↦ 0; l := fun _ u _ ↦ (u 0) ^ 2
  b := fun x₀ xf ↦ ![x₀ 0, x₀ 1, x₀ 2, x₀ 3, xf 0 - d_f, xf 1 - Real.pi, xf 2, xf 3]
  r := fun dx x u _ ↦
    let denom := m_c + m_p * (Real.sin (x 1)) ^ 2
    let ddq₁ := (u 0 + m_p * Real.sin (x 1) * (L * (x 3) ^ 2 + g * Real.cos (x 1))) / denom
    let ddq₂ := (-u 0 * Real.cos (x 1) - m_p * L * (x 3) ^ 2 * Real.cos (x 1) * Real.sin (x 1) -
      (m_c + m_p) * g * Real.sin (x 1)) / (L * denom)
    ![dx 0 - x 2, dx 1 - x 3, dx 2 - ddq₁, dx 3 - ddq₂]
  xLower := ![0, -2 * Real.pi, v_min, ω_min]; xUpper := ![1, 2 * Real.pi, v_max, ω_max]
  uLower := ![u_min]; uUpper := ![u_max]

/-- Continuous-time $L^2$ objective $\int_0^1 (\sin(2\pi t) - y(t))^2 \, dt$ for the Appendix B
sine approximation problem (Eqs. (2) and (50)). -/
@[expose] noncomputable def sineApproxIntegralObj (y : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (Real.sin (2 * Real.pi * t) - y t) ^ 2

/-- Three-subinterval Legendre–Gauss–Lobatto (LGL) quadrature objective (Appendix B, Eq. (51))
with $n_q = n_p + 2$ LGL nodes and weights (`Quadrature.gaussLobattoNodes (n_p + 2)`,
`Quadrature.gaussLobattoWeights (n_p + 2)`). -/
@[expose] noncomputable def sineApproxLGLQuadratureObj (n_p : ℕ)
    (t_flex : FlexibleGrid 0 1 3) (y_nodes : Fin 3 → Fin (n_p + 1) → ℝ) : ℝ :=
  let n_q := n_p + 2
  ∑ i : Fin 3,
    ((t_flex.nodes i.succ - t_flex.nodes i.castSucc) / 2) *
      ∑ q : Fin (n_q + 1), Quadrature.gaussLobattoWeights n_q q *
        (Real.sin (2 * Real.pi *
          affineSubintervalMap (Quadrature.gaussLobattoNodes n_q q)
            (t_flex.nodes i.castSucc) (t_flex.nodes i.succ)) -
          Lagrange.nodalReconstruct (Quadrature.gaussLobattoNodes n_p) (y_nodes i)
            (Quadrature.gaussLobattoNodes n_q q)) ^ 2

/-- Non-negativity of the 3-subinterval LGL sine approximation quadrature objective
(Appendix B, Eq. (51)). -/
theorem sineApproxLGLQuadratureObj_nonneg (n_p : ℕ)
    (t_flex : FlexibleGrid 0 1 3) (y_nodes : Fin 3 → Fin (n_p + 1) → ℝ) :
    0 ≤ sineApproxLGLQuadratureObj n_p t_flex y_nodes := by
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (half_pos (sub_pos.mpr (t_flex.strictMono Fin.castSucc_lt_succ))).le
    (Finset.sum_nonneg fun q _ ↦ mul_nonneg
      (Quadrature.gaussLobattoWeights_pos (p := n_p + 2) (by omega) q).le (sq_nonneg _))

end AssessmentCriteriaAndBenchmarks

attribute [nolint defsWithUnderscore]
  boxSet DynamicOptProblem.t₀ DynamicOptProblem.tf DynamicOptProblem.m DynamicOptProblem.l
  DynamicOptProblem.b DynamicOptProblem.r DynamicOptProblem.xLower DynamicOptProblem.xUpper
  DynamicOptProblem.uLower DynamicOptProblem.uUpper DynamicOptProblem.IsFeasible
  DynamicOptProblem.cost FixedGrid.nodes FlexibleGrid.nodes IsFlexiblyBoundedGrid
  affineSubintervalMap invAffineSubintervalMap lgrStateNodes lgrStateInterp lgrInputInterp
  gridIntervalAux gridInterval piecewiseStateInterp piecewiseInputInterp DiscretizedDOP.prob
  DiscretizedDOP.tFixed DiscretizedDOP.φ DiscretizedSolution.tFlex DiscretizedSolution.x
  DiscretizedSolution.u DiscretizedSolution.cost DiscretizedSolution.IsFeasible
  pointwiseViolation totalInequalityViolation dynamicViolationNorm brysonDenhamProblem
  brysonDenhamAnalyticalState brysonDenhamAnalyticalControl cartPoleProblem
  sineApproxIntegralObj sineApproxLGLQuadratureObj

end Papers.arxiv_2403_07707
