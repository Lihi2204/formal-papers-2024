module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo M. G. Vila, Eric C. Kerrigan, Paul
   Bruce, "Tight Bounds on Polynomials and Its Application to Dynamic Optimization Problems",
   arXiv:2403.07707 (v1), https://arxiv.org/abs/2403.07707, DOI:
   https://doi.org/10.1109/TAC.2026.3678437. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussLobattoLebesgue
public import PaperLib.NumericalAnalysis.Quadrature.GaussRadau
public import PaperLib.NumericalAnalysis.Quadrature.LagrangeInterpolation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2403_07707.LagrangeBernstein

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Flexible Pseudo-Spectral Dynamic Optimization and Rigorous Constraint Satisfaction

Formalization of Sections III–V and Appendix B of Vila, Kerrigan, and Bruce
(`arXiv:2403.07707v1`):
1. Continuous-time Dynamic Optimization Problems (`\eqref{eq:dop}`), box constraint sets
   $\mathbb{X}, \mathbb{U}$, and slack-variable equivalence for general path inequalities.
2. Flexible sub-interval grids (`\eqref{eq:rigid}`–`(18)`), recovery of fixed grids at
   $\phi = 0\%$, monotonicity of the feasible grid set in $\phi$, and affine time mapping
   $\gamma(\tau; \stackrel{\leftrightarrow}{t}_{i-1}, \stackrel{\leftrightarrow}{t}_i)$.
3. Legendre–Gauss–Radau (LGR) state and input interpolation $\tilde{x}_n, \tilde{u}_n$,
   inter-interval $C^0$ continuity (`continuousOn_piecewiseStateInterp`), and a counterexample
   to the index-swapped Eq. (20) (`eq20_index_swap_counterexample`).
4. The discretized problem `(\text{P}_n)` and the main rigorous constraint satisfaction theorem
   (`discretizedSolution_satisfies_box_constraints`).
5. Assessment violation norms (Eqs. (28)–(30)), the Bryson–Denham problem and its analytical
   solution, the constrained cart-pole swing-up formulation, and the Appendix B LGL sine
   approximation problem.

## Main declarations

- `Papers.arxiv_2403_07707.DynamicOptProblem`, `Papers.arxiv_2403_07707.path_ineq_iff_slack_eq`:
  continuous-time DOP `\eqref{eq:dop}` and path-inequality slack reformulation.
- `Papers.arxiv_2403_07707.IsFlexiblyBoundedGrid`,
  `Papers.arxiv_2403_07707.isFlexiblyBoundedGrid_zero_iff`,
  `Papers.arxiv_2403_07707.isFlexiblyBoundedGrid_mono`: flexible sub-interval constraints.
- `Papers.arxiv_2403_07707.continuousOn_piecewiseStateInterp`,
  `Papers.arxiv_2403_07707.eq20_index_swap_counterexample`: inter-interval state continuity and
  witness to the literal index swap in Eq. (20).
- `Papers.arxiv_2403_07707.DiscretizedDOP`, `Papers.arxiv_2403_07707.DiscretizedSolution`,
  `Papers.arxiv_2403_07707.discretizedSolution_satisfies_box_constraints`: discretized problem
  `(\text{P}_n)` and continuous-time box constraint guarantee across $[t_0, t_f]$.
- `Papers.arxiv_2403_07707.totalInequalityViolation_eq_zero_of_feasible`,
  `Papers.arxiv_2403_07707.brysonDenhamAnalytical_feasible_and_cost`,
  `Papers.arxiv_2403_07707.cartPoleProblem`,
  `Papers.arxiv_2403_07707.sineApproxLGLQuadratureObj`:
  violation metrics, benchmark DOPs, and Appendix B LGL quadrature objective.

## Source correspondence

From `brief.tex` (`arXiv:2403.07707v1`, Sections III–V, Appendix B):
- Section III (`\eqref{eq:dop}`, Eqs. (13)–(17)): `boxSet`, `DynamicOptProblem`,
  `path_ineq_iff_slack_eq`.
- Section IV-A–B (`\eqref{eq:rigid}`–`(21)`): `FixedGrid`, `FlexibleGrid`,
  `IsFlexiblyBoundedGrid`, `isFlexiblyBoundedGrid_zero_iff`, `isFlexiblyBoundedGrid_mono`,
  `affineSubintervalMap`, `lgrStateNodes`, `lgrStateInterp`, `lgrInputInterp`,
  `continuousOn_piecewiseStateInterp`, `eq20_index_swap_counterexample`.
- Section IV-C–G (`(\text{P}_n)`): `DiscretizedDOP`, `DiscretizedSolution`,
  `discretizedSolution_satisfies_box_constraints`.
- Section V & Appendix B (Eqs. (26)–(32)): `pointwiseViolation`, `totalInequalityViolation`,
  `totalInequalityViolation_eq_zero_of_feasible`, `dynamicViolationNorm`, `brysonDenhamProblem`,
  `brysonDenhamAnalytical_feasible_and_cost`, `cartPoleProblem`, `sineApproxIntegralObj`,
  `sineApproxLGLQuadratureObj`.

## Formalization Notes

- Section IV-B, Eq. (20) (`brief.tex` line 523): the source writes
  $\tilde{x}_n(1, x_i) = \tilde{x}_n(-1; x_{i-1})$ for $i \in \{2, \dots, n_h\}$, swapping $i$
  and $i-1$ relative to Figure 6 (`dynamic_variables.pdf`). Formalized in
  `eq20_index_swap_counterexample` and corrected in `DiscretizedSolution.IsFeasible`.
-/

@[expose] public section

namespace Papers.arxiv_2403_07707

open MeasureTheory Polynomial
open scoped Polynomial

section ContinuousDOP

/-- Box constraint set $\mathbb{X} = \{z \in \mathbb{R}^n \mid x_\ell \le z \le x_u\}$ (Eqs.
(14)–(15)). -/
def boxSet (n : ℕ) (x_l x_u : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {z | ∀ k : Fin n, z k ∈ Set.Icc (x_l k) (x_u k)}

lemma mem_boxSet_iff {n : ℕ} {x_l x_u z : Fin n → ℝ} :
    z ∈ boxSet n x_l x_u ↔ ∀ k : Fin n, x_l k ≤ z k ∧ z k ≤ x_u k :=
  Iff.rfl

/-- Continuous-time Dynamic Optimization Problem (`\eqref{eq:dop}`, Section III) on $[t_0, t_f]$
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
  x_l : Fin n_x → ℝ
  /-- Upper state box bounds $x_u$. -/
  x_u : Fin n_x → ℝ
  /-- Lower input box bounds $u_\ell$. -/
  u_l : Fin n_u → ℝ
  /-- Upper input box bounds $u_u$. -/
  u_u : Fin n_u → ℝ

/-- Feasibility of a state-derivative-input triple $(x, \dot{x}, u)$ for a continuous-time DOP
(`\eqref{eq:dop}`), with dynamic equations enforced almost everywhere ($\widetilde{\forall}$) on
$[t_0, t_f]$ and box constraints enforced everywhere on $[t_0, t_f]$. -/
def DynamicOptProblem.IsFeasible {n_x n_u n_b n_r : ℕ}
    (P : DynamicOptProblem n_x n_u n_b n_r)
    (x : ℝ → Fin n_x → ℝ) (dx : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) : Prop :=
  ContinuousOn x (Set.Icc P.t₀ P.tf) ∧
    P.b (x P.t₀) (x P.tf) = 0 ∧
    (∀ᵐ t ∂volume.restrict (Set.Icc P.t₀ P.tf), P.r (dx t) (x t) (u t) t = 0) ∧
    ∀ t ∈ Set.Icc P.t₀ P.tf,
      x t ∈ boxSet n_x P.x_l P.x_u ∧ u t ∈ boxSet n_u P.u_l P.u_u

/-- Total objective functional $m(x(t_0), x(t_f)) + \int_{t_0}^{t_f} \ell(x(t), u(t), t)\,dt$
(`\eqref{eq:dop}`). -/
noncomputable def DynamicOptProblem.cost {n_x n_u n_b n_r : ℕ}
    (P : DynamicOptProblem n_x n_u n_b n_r)
    (x : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) : ℝ :=
  P.m (x P.t₀) (x P.tf) + ∫ t in P.t₀..P.tf, P.l (x t) (u t) t

/-- Slack-variable reformulation of general path inequality constraints (Section III, Eqs.
(16)–(17)): when $g_\ell \le g_u$, $g_\ell \le g(\dot{x}(t), x(t), u(t), t) \le g_u$ holds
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
sub-intervals (`\eqref{eq:rigid}`). -/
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

/-- Sub-interval flexibility constraints (Section IV-A, Eq. (18)):
$(1 - \phi_i)(t_i - t_{i-1}) \le
\stackrel{\leftrightarrow}{t}_i - \stackrel{\leftrightarrow}{t}_{i-1}
\le \phi_i(t_f - t_0) + (1 - \phi_i)(t_i - t_{i-1})$. -/
def IsFlexiblyBoundedGrid {t₀ tf : ℝ} {n_h : ℕ}
    (t_fixed : FixedGrid t₀ tf n_h) (φ : Fin n_h → ℝ) (t_flex : FlexibleGrid t₀ tf n_h) : Prop :=
  ∀ i : Fin n_h,
    t_flex.nodes i.succ - t_flex.nodes i.castSucc ∈
      Set.Icc ((1 - φ i) * (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc))
        (φ i * (tf - t₀) + (1 - φ i) * (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc))

/-- Zero flexibility ($\phi_i = 0$ for all $i$) recovers the fixed partition
$\stackrel{\leftrightarrow}{t}_i = t_i$ (`\eqref{eq:rigid}`). -/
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
    have h0 : t_fixed.nodes 0 ≤ t_fixed.nodes i.castSucc :=
      t_fixed.strictMono.monotone (Fin.zero_le _)
    have hf : t_fixed.nodes i.succ ≤ t_fixed.nodes (Fin.last n_h) :=
      t_fixed.strictMono.monotone (Fin.le_last _)
    linarith [t_fixed.left_eq, t_fixed.right_eq]
  have hle_left : (1 - ψ i) * (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc) ≤
      (1 - φ i) * (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc) :=
    mul_le_mul_of_nonneg_right (by linarith [hφψ i]) hsub_pos.le
  have hle_right :
      φ i * (tf - t₀) + (1 - φ i) * (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc) ≤
      ψ i * (tf - t₀) + (1 - ψ i) * (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc) := by
    have hdiff : (ψ i - φ i) * ((tf - t₀) -
        (t_fixed.nodes i.succ - t_fixed.nodes i.castSucc)) ≥ 0 :=
      mul_nonneg (sub_nonneg.mpr (hφψ i)) (sub_nonneg.mpr hsub_le_tot)
    linarith
  exact ⟨le_trans hle_left hi.1, le_trans hi.2 hle_right⟩

/-- Affine time map $\gamma(\tau; a, b) = \frac{b - a}{2} \tau + \frac{a + b}{2}$ sending
$[-1, 1]$ onto $[a, b]$ (Eq. (19)). -/
noncomputable def affineSubintervalMap (τ a b : ℝ) : ℝ :=
  ((b - a) / 2) * τ + ((a + b) / 2)

/-- Inverse affine time map $\gamma^{-1}(t; a, b) = \frac{2 t - (a + b)}{b - a}$ sending $[a, b]$
onto $[-1, 1]$. -/
noncomputable def invAffineSubintervalMap (t a b : ℝ) : ℝ :=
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
noncomputable def lgrStateNodes (m : ℕ) : Fin (m + 2) → ℝ :=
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
$[-1, 1]$ (Eq. (20)). -/
noncomputable def lgrStateInterp {m n_x : ℕ}
    (x_i : Fin (m + 2) → Fin n_x → ℝ) (τ : ℝ) : Fin n_x → ℝ :=
  fun k ↦ Lagrange.nodalReconstruct (lgrStateNodes m) (fun j ↦ x_i j k) τ

/-- Input Lagrange interpolating polynomial $\tilde{u}_n(\tau; u_i)$ of degree $n - 1 = m$ on
$[-1, 1]$ (Eq. (21)). -/
noncomputable def lgrInputInterp {m n_u : ℕ}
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
noncomputable def gridIntervalAux {n_h : ℕ} (nodes : Fin (n_h + 1) → ℝ) (t : ℝ) :
    ℕ → (k : ℕ) → k < n_h → Fin n_h
  | 0, k, hk => ⟨k, hk⟩
  | fuel + 1, k, hk =>
    if hk1 : k + 1 < n_h then
      if t ≤ nodes ⟨k + 1, by omega⟩ then ⟨k, hk⟩
      else gridIntervalAux nodes t fuel (k + 1) hk1
    else ⟨k, hk⟩

/-- Sub-interval index $i \in \mathrm{Fin}\ n_h$ containing $t \in [t_0, t_f]$. -/
noncomputable def gridInterval {t₀ tf : ℝ} {n_h : ℕ} (t_flex : FlexibleGrid t₀ tf n_h)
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
noncomputable def piecewiseStateInterp {t₀ tf : ℝ} {n_h m n_x : ℕ}
    (t_flex : FlexibleGrid t₀ tf n_h) (hn_h : 1 ≤ n_h)
    (x : Fin n_h → Fin (m + 2) → Fin n_x → ℝ) (t : ℝ) : Fin n_x → ℝ :=
  let i := gridInterval t_flex hn_h t
  lgrStateInterp (x i)
    (invAffineSubintervalMap t (t_flex.nodes i.castSucc) (t_flex.nodes i.succ))

/-- Piecewise polynomial input trajectory $u_{\mathrm{pw}} : [t_0, t_f] \to \mathbb{R}^{n_u}$
defined on each sub-interval by
$\tilde{u}_n(\gamma^{-1}(t; \stackrel{\leftrightarrow}{t}_i, \stackrel{\leftrightarrow}{t}_{i+1});
u_i)$. -/
noncomputable def piecewiseInputInterp {t₀ tf : ℝ} {n_h m n_u : ℕ}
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
      have hinv_right :
          invAffineSubintervalMap (t_flex.nodes i_prev.succ)
            (t_flex.nodes i_prev.castSucc) (t_flex.nodes i_prev.succ) = 1 := by
        have h := invAffineSubintervalMap_affineSubintervalMap (τ := 1) hab_prev
        simpa only [affineSubintervalMap_one] using h
      have hinv_left :
          invAffineSubintervalMap (t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).castSucc)
            (t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).castSucc)
            (t_flex.nodes (⟨r + 1, hk⟩ : Fin n_h).succ) = -1 := by
        have h := invAffineSubintervalMap_affineSubintervalMap (τ := -1) hab_curr
        simpa only [affineSubintervalMap_neg_one] using h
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

/-- Counterexample to the literal index-swapped Eq. (20) in Section IV-B (`brief.tex` line 523),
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
  /-- Underlying continuous-time DOP `\eqref{eq:dop}`. -/
  prob : DynamicOptProblem n_x n_u n_b n_r
  /-- Fixed reference grid $t_0 < t_1 < \dots < t_f$ (`\eqref{eq:rigid}`). -/
  t_fixed : FixedGrid prob.t₀ prob.tf n_h
  /-- Sub-interval flexibility parameters $\phi_i \in [0, 1)$. -/
  φ : Fin n_h → ℝ
  /-- Flexibility parameter bounds $\phi_i \in [0, 1)$. -/
  hφ : ∀ i : Fin n_h, φ i ∈ Set.Ico (0 : ℝ) 1

/-- Decision variables $(x, u, \stackrel{\leftrightarrow}{t})$ of the discretized optimization
problem `(\text{P}_n)`. -/
structure DiscretizedSolution {n_x n_u n_b n_r m n_h : ℕ}
    (D : DiscretizedDOP n_x n_u n_b n_r m n_h) where
  /-- Flexible grid variables $\stackrel{\leftrightarrow}{t}$. -/
  t_flex : FlexibleGrid D.prob.t₀ D.prob.tf n_h
  /-- State interpolation values $x_{i, j, k_x}$ at the $m + 2$ LGR state points on each
  interval. -/
  x : Fin n_h → Fin (m + 2) → Fin n_x → ℝ
  /-- Input interpolation values $u_{i, j, k_u}$ at the $m + 1$ LGR collocation points on each
  interval. -/
  u : Fin n_h → Fin (m + 1) → Fin n_u → ℝ

/-- Discretized objective function of `(\text{P}_n)` using LGR quadrature weights
$\{w_j\}_{j=0}^{n-1}$ (Section IV-C, Eq. (22)). -/
noncomputable def DiscretizedSolution.cost {n_x n_u n_b n_r m n_h : ℕ}
    {D : DiscretizedDOP n_x n_u n_b n_r m n_h}
    (sol : DiscretizedSolution D) (hn_h : 1 ≤ n_h) : ℝ :=
  D.prob.m (lgrStateInterp (sol.x ⟨0, hn_h⟩) (-1))
    (lgrStateInterp (sol.x ⟨n_h - 1, Nat.sub_lt hn_h zero_lt_one⟩) 1) +
  ∑ i : Fin n_h,
    ((sol.t_flex.nodes i.succ - sol.t_flex.nodes i.castSucc) / 2) *
      ∑ j : Fin (m + 1), Quadrature.lgrWeight (m + 1) j *
        D.prob.l (lgrStateInterp (sol.x i) (Quadrature.lgrNode (m + 1) j))
          (lgrInputInterp (sol.u i) (Quadrature.lgrNode (m + 1) j))
          (affineSubintervalMap (Quadrature.lgrNode (m + 1) j)
            (sol.t_flex.nodes i.castSucc) (sol.t_flex.nodes i.succ))

/-- Feasibility of a discretized solution $(x, u, \stackrel{\leftrightarrow}{t})$ for `(\text{P}_n)`
(Section IV-D–G): boundary conditions, inter-interval state continuity, collocation dynamics,
Bernstein coefficient box constraints (`\eqref{eq:good_bounds}`), and sub-interval flexibility
bounds (Eq. (18)). -/
def DiscretizedSolution.IsFeasible {n_x n_u n_b n_r m n_h : ℕ}
    {D : DiscretizedDOP n_x n_u n_b n_r m n_h}
    (sol : DiscretizedSolution D) (hn_h : 1 ≤ n_h) : Prop :=
  D.prob.b (lgrStateInterp (sol.x ⟨0, hn_h⟩) (-1))
      (lgrStateInterp (sol.x ⟨n_h - 1, Nat.sub_lt hn_h zero_lt_one⟩) 1) = 0 ∧
    (∀ (i : ℕ) (hi : i + 1 < n_h),
      lgrStateInterp (sol.x ⟨i + 1, hi⟩) (-1) = lgrStateInterp (sol.x ⟨i, by omega⟩) 1) ∧
    (∀ (i : Fin n_h) (j : Fin (m + 1)),
      D.prob.r
        (fun k ↦ (2 / (sol.t_flex.nodes i.succ - sol.t_flex.nodes i.castSucc)) *
          deriv (fun τ ↦ lgrStateInterp (sol.x i) τ k) (Quadrature.lgrNode (m + 1) j))
        (lgrStateInterp (sol.x i) (Quadrature.lgrNode (m + 1) j))
        (lgrInputInterp (sol.u i) (Quadrature.lgrNode (m + 1) j))
        (affineSubintervalMap (Quadrature.lgrNode (m + 1) j)
          (sol.t_flex.nodes i.castSucc) (sol.t_flex.nodes i.succ)) = 0) ∧
    (∀ (i : Fin n_h) (k_x : Fin n_x) (j : Fin (m + 2)),
      (lagrangeToBernsteinMatrix (m + 1) (lgrStateNodes m)).mulVec (fun r ↦ sol.x i r k_x) j ∈
        Set.Icc (D.prob.x_l k_x) (D.prob.x_u k_x)) ∧
    (∀ (i : Fin n_h) (k_u : Fin n_u) (j : Fin (m + 1)),
      (lagrangeToBernsteinMatrix m (Quadrature.lgrNode (m + 1))).mulVec
        (fun r ↦ sol.u i r k_u) j ∈
        Set.Icc (D.prob.u_l k_u) (D.prob.u_u k_u)) ∧
    IsFlexiblyBoundedGrid D.t_fixed D.φ sol.t_flex

/-- **Main Rigorous Constraint Satisfaction Theorem (Sections IV-E–G)**:
if $(x, u, \stackrel{\leftrightarrow}{t})$ is feasible for the discretized problem `(\text{P}_n)`,
then the reconstructed continuous-time state trajectory $x_{\mathrm{pw}}(t)$ is continuous on
$[t_0, t_f]$ and both $x_{\mathrm{pw}}(t) \in \mathbb{X}$ and $u_{\mathrm{pw}}(t) \in \mathbb{U}$
hold for **every** $t \in [t_0, t_f]$. -/
theorem discretizedSolution_satisfies_box_constraints {n_x n_u n_b n_r m n_h : ℕ}
    {D : DiscretizedDOP n_x n_u n_b n_r m n_h}
    (sol : DiscretizedSolution D) (hn_h : 1 ≤ n_h)
    (hfeas : sol.IsFeasible hn_h) :
    ContinuousOn (piecewiseStateInterp sol.t_flex hn_h sol.x) (Set.Icc D.prob.t₀ D.prob.tf) ∧
      ∀ t ∈ Set.Icc D.prob.t₀ D.prob.tf,
        piecewiseStateInterp sol.t_flex hn_h sol.x t ∈ boxSet n_x D.prob.x_l D.prob.x_u ∧
          piecewiseInputInterp sol.t_flex hn_h sol.u t ∈ boxSet n_u D.prob.u_l D.prob.u_u := by
  rcases hfeas with ⟨_, hcont, _, hbx, hbu, _⟩
  refine ⟨continuousOn_piecewiseStateInterp sol.t_flex hn_h sol.x hcont, fun t ht ↦ ?_⟩
  set i := gridInterval sol.t_flex hn_h t
  have ht_sub := gridInterval_mem_Icc sol.t_flex hn_h ht
  have hab : sol.t_flex.nodes i.castSucc < sol.t_flex.nodes i.succ :=
    sol.t_flex.strictMono Fin.castSucc_lt_succ
  have hτ : invAffineSubintervalMap t (sol.t_flex.nodes i.castSucc) (sol.t_flex.nodes i.succ) ∈
      Set.Icc (-1 : ℝ) 1 := invAffineSubintervalMap_mem_Icc hab ht_sub
  refine ⟨fun k_x ↦ ?_, fun k_u ↦ ?_⟩
  · exact lagrange_mem_Icc_of_coeff_mem_Icc (injective_lgrStateNodes m)
      (fun r ↦ sol.x i r k_x) (hbx i k_x) hτ
  · exact lagrange_mem_Icc_of_coeff_mem_Icc (Quadrature.injective_lgrNode (m + 1))
      (fun r ↦ sol.u i r k_u) (hbu i k_u) hτ

end DiscretizedDOPAndGuarantee

section AssessmentCriteriaAndBenchmarks

/-- Pointwise inequality constraint violation $v(t; y, y_\ell, y_u)$ (Section V-C2, Eq. (28)). -/
noncomputable def pointwiseViolation (y : ℝ → ℝ) (y_l y_u t : ℝ) : ℝ :=
  if y t < y_l then y_l - y t
  else if y_u < y t then y t - y_u
  else 0

lemma pointwiseViolation_nonneg (y : ℝ → ℝ) (y_l y_u t : ℝ) :
    0 ≤ pointwiseViolation y y_l y_u t := by
  unfold pointwiseViolation
  split_ifs with h1 h2
  · linarith
  · linarith
  · exact le_rfl

lemma pointwiseViolation_eq_zero_of_mem_Icc {y : ℝ → ℝ} {y_l y_u t : ℝ}
    (ht : y t ∈ Set.Icc y_l y_u) :
    pointwiseViolation y y_l y_u t = 0 := by
  unfold pointwiseViolation
  have h1 : ¬ (y t < y_l) := not_lt.mpr ht.1
  have h2 : ¬ (y_u < y t) := not_lt.mpr ht.2
  simp [h1, h2]

/-- Total inequality constraint violation norm (Section V-C2, Eq. (29)):
$\sum_{k_u} \| v(\cdot; u^*_{k_u}, u_{\ell, k_u}, u_{u, k_u}) \|_2 +
 \sum_{k_x} \| v(\cdot; x^*_{k_x}, x_{\ell, k_x}, x_{u, k_x}) \|_2$. -/
noncomputable def totalInequalityViolation {n_x n_u : ℕ} (t₀ tf : ℝ)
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
    totalInequalityViolation D.prob.t₀ D.prob.tf D.prob.x_l D.prob.x_u D.prob.u_l D.prob.u_u
      (piecewiseStateInterp sol.t_flex hn_h sol.x)
      (piecewiseInputInterp sol.t_flex hn_h sol.u) = 0 := by
  have hbox := (discretizedSolution_satisfies_box_constraints sol hn_h hfeas).2
  have huIcc : Set.uIcc D.prob.t₀ D.prob.tf = Set.Icc D.prob.t₀ D.prob.tf :=
    Set.uIcc_of_le D.prob.ht.le
  unfold totalInequalityViolation
  have hu0 : ∀ k_u : Fin n_u,
      ∫ t in D.prob.t₀..D.prob.tf,
        (pointwiseViolation (fun s ↦ piecewiseInputInterp sol.t_flex hn_h sol.u s k_u)
          (D.prob.u_l k_u) (D.prob.u_u k_u) t) ^ 2 = 0 := by
    intro k_u
    have hcongr : ∫ t in D.prob.t₀..D.prob.tf,
        (pointwiseViolation (fun s ↦ piecewiseInputInterp sol.t_flex hn_h sol.u s k_u)
          (D.prob.u_l k_u) (D.prob.u_u k_u) t) ^ 2 =
        ∫ _ in D.prob.t₀..D.prob.tf, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [huIcc] at ht
      rw [pointwiseViolation_eq_zero_of_mem_Icc ((hbox t ht).2 k_u)]
      norm_num
    rw [hcongr, intervalIntegral.integral_zero]
  have hx0 : ∀ k_x : Fin n_x,
      ∫ t in D.prob.t₀..D.prob.tf,
        (pointwiseViolation (fun s ↦ piecewiseStateInterp sol.t_flex hn_h sol.x s k_x)
          (D.prob.x_l k_x) (D.prob.x_u k_x) t) ^ 2 = 0 := by
    intro k_x
    have hcongr : ∫ t in D.prob.t₀..D.prob.tf,
        (pointwiseViolation (fun s ↦ piecewiseStateInterp sol.t_flex hn_h sol.x s k_x)
          (D.prob.x_l k_x) (D.prob.x_u k_x) t) ^ 2 =
        ∫ _ in D.prob.t₀..D.prob.tf, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [huIcc] at ht
      rw [pointwiseViolation_eq_zero_of_mem_Icc ((hbox t ht).1 k_x)]
      norm_num
    rw [hcongr, intervalIntegral.integral_zero]
  simp [hu0, hx0]

/-- Dynamic constraint violation norm (Section V-C3, Eq. (30)):
$\frac{1}{n_x} \sum_{k=1}^{n_x} \| r_k(\dot{x}^*(\cdot), x^*(\cdot), u^*(\cdot), \cdot) \|_2$. -/
noncomputable def dynamicViolationNorm {n_x n_u n_b : ℕ}
    (P : DynamicOptProblem n_x n_u n_b n_x)
    (x dx : ℝ → Fin n_x → ℝ) (u : ℝ → Fin n_u → ℝ) : ℝ :=
  (1 / (n_x : ℝ)) * ∑ k : Fin n_x,
    Real.sqrt (∫ t in P.t₀..P.tf, (P.r (dx t) (x t) (u t) t k) ^ 2)

/-- Bryson–Denham double-integrator DOP (`\cite[Sect. 3.11]{bryson_applied_1975}`, Section V-A,
Eqs. (24) and (27)): state $x = (r, v)$ on $[0, 1]$, single input $u$, dynamics
$\dot{r} = v, \dot{v} = u$, boundary conditions $r(0) = 0, v(0) = 1, r(1) = 0, v(1) = -1$,
state path constraint $r(t) \le \ell$ (with $\ell = 0.2 = 1/5$), and cost
$\int_0^1 \frac{1}{2} u(t)^2 \, dt$. -/
noncomputable def brysonDenhamProblem (l_bound : ℝ) (r_min v_min v_max u_min u_max : ℝ) :
    DynamicOptProblem 2 1 4 2 where
  t₀ := 0
  tf := 1
  ht := zero_lt_one
  m := fun _ _ ↦ 0
  l := fun _ u _ ↦ (1 / 2 : ℝ) * (u 0) ^ 2
  b := fun x₀ xf ↦ ![x₀ 0, x₀ 1 - 1, xf 0, xf 1 + 1]
  r := fun dx x u _ ↦ ![dx 0 - x 1, dx 1 - u 0]
  x_l := ![r_min, v_min]
  x_u := ![l_bound, v_max]
  u_l := ![u_min]
  u_u := ![u_max]

/-- Analytical optimal state trajectory $x^*(t) = (r^*(t), v^*(t))$ for the Bryson–Denham problem
with upper position bound $\ell = 1/5 \in [1/6, 1/4]$ and midpoint touch at $t = 1/2$
(`\cite[Sect. 3.11]{bryson_applied_1975}`). -/
noncomputable def brysonDenhamAnalyticalState (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ (1 / 2 : ℝ) then
    ![t - (8 / 5 : ℝ) * t ^ 2 + (4 / 5 : ℝ) * t ^ 3,
      (1 - 2 * t) * (1 - (6 / 5 : ℝ) * t)]
  else
    ![(1 - t) - (8 / 5 : ℝ) * (1 - t) ^ 2 + (4 / 5 : ℝ) * (1 - t) ^ 3,
      -(2 * t - 1) * ((6 / 5 : ℝ) * t - 1 / 5)]

/-- Analytical optimal control $u^*(t)$ for the Bryson–Denham problem with $\ell = 1/5$. -/
noncomputable def brysonDenhamAnalyticalControl (t : ℝ) : Fin 1 → ℝ :=
  if t ≤ (1 / 2 : ℝ) then
    ![-(16 / 5 : ℝ) + (24 / 5 : ℝ) * t]
  else
    ![(8 / 5 : ℝ) - (24 / 5 : ℝ) * t]

/-- Exact verification of boundary conditions, state path bound $0 \le r^*(t) \le 1/5$, and cost
$\int_0^1 \frac{1}{2} u^*(t)^2 \, dt = 2 + 96(1/4 - \ell)^2 = \frac{56}{25}$ for the analytical
Bryson–Denham solution with $\ell = 1/5$. -/
theorem brysonDenhamAnalytical_feasible_and_cost :
    let P := brysonDenhamProblem (1 / 5) (-1) (-2) 2 (-4) 4
    P.b (brysonDenhamAnalyticalState 0) (brysonDenhamAnalyticalState 1) = 0 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        brysonDenhamAnalyticalState t ∈ boxSet 2 P.x_l P.x_u ∧
          brysonDenhamAnalyticalControl t ∈ boxSet 1 P.u_l P.u_u) ∧
      P.cost brysonDenhamAnalyticalState brysonDenhamAnalyticalControl = 56 / 25 := by
  dsimp only
  set P := brysonDenhamProblem (1 / 5) (-1) (-2) 2 (-4) 4
  refine ⟨?_, ?_, ?_⟩
  · ext i
    fin_cases i <;> simp [P, brysonDenhamProblem, brysonDenhamAnalyticalState] <;> norm_num
  · intro t ht
    simp only [Set.mem_Icc] at ht
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · fin_cases k
      · dsimp only [P, brysonDenhamProblem, brysonDenhamAnalyticalState]
        split_ifs with hle
        · have h1 : 0 ≤ t * ((1 - (4 / 5 : ℝ) * t) ^ 2 + (4 / 25 : ℝ) * t ^ 2) :=
            mul_nonneg ht.1 (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
          have h2 : 0 ≤ (1 / 5 : ℝ) * (1 - 2 * t) ^ 2 * (1 - t) :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr ht.2)
          simp only [Set.mem_Icc, Fin.zero_eta, Matrix.cons_val_zero]
          constructor <;> linarith
        · push Not at hle
          set s := 1 - t
          have hs0 : 0 ≤ s := sub_nonneg.mpr ht.2
          have hs1 : s ≤ 1 := by linarith [ht.1]
          have h1 : 0 ≤ s * ((1 - (4 / 5 : ℝ) * s) ^ 2 + (4 / 25 : ℝ) * s ^ 2) :=
            mul_nonneg hs0 (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
          have h2 : 0 ≤ (1 / 5 : ℝ) * (1 - 2 * s) ^ 2 * (1 - s) :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hs1)
          simp only [Set.mem_Icc, Fin.zero_eta, Matrix.cons_val_zero]
          constructor <;> linarith
      · dsimp only [P, brysonDenhamProblem, brysonDenhamAnalyticalState]
        split_ifs with hle
        · have ha : 0 ≤ 1 - 2 * t := by linarith
          have hb : 0 ≤ 1 - (6 / 5 : ℝ) * t := by linarith
          simp only [Set.mem_Icc, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          constructor <;> nlinarith
        · push Not at hle
          have ha : 0 ≤ 2 * t - 1 := by linarith
          have hb : 0 ≤ (6 / 5 : ℝ) * t - 1 / 5 := by linarith
          simp only [Set.mem_Icc, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
          constructor <;> nlinarith
    · fin_cases k
      dsimp only [P, brysonDenhamProblem, brysonDenhamAnalyticalControl]
      split_ifs with hle
      · simp only [Set.mem_Icc, Fin.zero_eta, Matrix.cons_val_zero]
        constructor <;> linarith [ht.1]
      · push Not at hle
        simp only [Set.mem_Icc, Fin.zero_eta, Matrix.cons_val_zero]
        constructor <;> linarith [ht.2]
  · unfold DynamicOptProblem.cost
    have hm0 : P.m (brysonDenhamAnalyticalState P.t₀) (brysonDenhamAnalyticalState P.tf) = 0 := rfl
    rw [hm0, zero_add]
    dsimp only [P, brysonDenhamProblem]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := volume) (a := (0 : ℝ)) (b := 1 / 2) (c := 1)
      (f := fun t : ℝ ↦ (1 / 2 : ℝ) * (brysonDenhamAnalyticalControl t 0) ^ 2)
      ?_ ?_
    · rw [← hsplit]
      have h1 : ∫ t in (0 : ℝ)..(1 / 2),
          (1 / 2 : ℝ) * (brysonDenhamAnalyticalControl t 0) ^ 2 =
          ∫ t in (0 : ℝ)..(1 / 2), ((1 / 2 : ℝ) * (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * t) ^ 2) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by norm_num)] at ht
        simp only [brysonDenhamAnalyticalControl, ht.2, ↓reduceIte, Matrix.cons_val_zero]
      have h2 : ∫ t in (1 / 2 : ℝ)..1,
          (1 / 2 : ℝ) * (brysonDenhamAnalyticalControl t 0) ^ 2 =
          ∫ t in (1 / 2 : ℝ)..1, ((1 / 2 : ℝ) * ((8 / 5 : ℝ) - (24 / 5 : ℝ) * t) ^ 2) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le (by norm_num)] at ht
        have hnot : ¬ (t ≤ 1 / 2) := not_le.mpr ht.1
        simp only [brysonDenhamAnalyticalControl, hnot, ↓reduceIte, Matrix.cons_val_zero]
      have hd1 : ∀ x ∈ Set.uIcc (0 : ℝ) (1 / 2),
          HasDerivAt (fun s : ℝ ↦ (5 / 144 : ℝ) * (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * s) ^ 3)
            ((1 / 2 : ℝ) * (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * x) ^ 2) x := by
        intro x _
        have hlin : HasDerivAt (fun s : ℝ ↦ -(16 / 5 : ℝ) + (24 / 5 : ℝ) * s) (24 / 5 : ℝ) x := by
          simpa using ((hasDerivAt_id x).const_mul (24 / 5 : ℝ)).const_add (-(16 / 5 : ℝ))
        have hpow : HasDerivAt (fun s : ℝ ↦ (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * s) ^ 3)
            ((3 : ℕ) * (-(16 / 5 : ℝ) + (24 / 5 : ℝ) * x) ^ 2 * (24 / 5 : ℝ)) x :=
          hlin.pow 3
        exact (hpow.const_mul (5 / 144 : ℝ)).congr_deriv (by norm_num; ring)
      have hd2 : ∀ x ∈ Set.uIcc (1 / 2 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -(5 / 144 : ℝ) * ((8 / 5 : ℝ) - (24 / 5 : ℝ) * s) ^ 3)
            ((1 / 2 : ℝ) * ((8 / 5 : ℝ) - (24 / 5 : ℝ) * x) ^ 2) x := by
        intro x _
        have hlin : HasDerivAt (fun s : ℝ ↦ (8 / 5 : ℝ) - (24 / 5 : ℝ) * s) (-(24 / 5 : ℝ)) x := by
          simpa using ((hasDerivAt_id x).const_mul (24 / 5 : ℝ)).const_sub (8 / 5 : ℝ)
        have hpow : HasDerivAt (fun s : ℝ ↦ ((8 / 5 : ℝ) - (24 / 5 : ℝ) * s) ^ 3)
            ((3 : ℕ) * ((8 / 5 : ℝ) - (24 / 5 : ℝ) * x) ^ 2 * (-(24 / 5 : ℝ))) x :=
          hlin.pow 3
        exact (hpow.const_mul (-(5 / 144 : ℝ))).congr_deriv (by norm_num; ring)
      rw [h1, h2,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
          ((Continuous.const_mul (by continuity) _).intervalIntegrable 0 (1 / 2)),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd2
          ((Continuous.const_mul (by continuity) _).intervalIntegrable (1 / 2) 1)]
      norm_num
    · have hc1 : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * (-(16 / 5 : ℝ) + 24 / 5 * t) ^ 2) :=
        by continuity
      refine (hc1.intervalIntegrable (0 : ℝ) (1 / 2)).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht
      simp only [brysonDenhamAnalyticalControl, ht.2, ↓reduceIte, Matrix.cons_val_zero]
    · have hc2 : Continuous (fun t : ℝ ↦ (1 / 2 : ℝ) * ((8 / 5 : ℝ) - 24 / 5 * t) ^ 2) :=
        by continuity
      refine (hc2.intervalIntegrable (1 / 2 : ℝ) 1).congr fun t ht ↦ ?_
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have hnot : ¬ (t ≤ 1 / 2) := not_le.mpr ht.1
      simp only [brysonDenhamAnalyticalControl, hnot, ↓reduceIte, Matrix.cons_val_zero]

/-- Constrained cart-pole swing-up DOP (`\cite[Sect. 6, App. E.1]{kelly_introduction_2017}`,
Section V-A, Eqs. (25) and (27)): four states $x = (q_1, q_2, \dot{q}_1, \dot{q}_2)$, single
input $u$, cart position path constraint $0 \le q_1(t) \le 1$, and running cost
$\int_{t_0}^{t_f} u(t)^2 \, dt$. -/
noncomputable def cartPoleProblem (t₀ tf : ℝ) (ht : t₀ < tf)
    (m_c m_p L g d_f : ℝ) (v_min v_max ω_min ω_max u_min u_max : ℝ) :
    DynamicOptProblem 4 1 8 4 where
  t₀ := t₀
  tf := tf
  ht := ht
  m := fun _ _ ↦ 0
  l := fun _ u _ ↦ (u 0) ^ 2
  b := fun x₀ xf ↦
    ![x₀ 0, x₀ 1, x₀ 2, x₀ 3, xf 0 - d_f, xf 1 - Real.pi, xf 2, xf 3]
  r := fun dx x u _ ↦
    let denom := m_c + m_p * (Real.sin (x 1)) ^ 2
    let ddq₁ := (u 0 + m_p * Real.sin (x 1) * (L * (x 3) ^ 2 + g * Real.cos (x 1))) / denom
    let ddq₂ := (-u 0 * Real.cos (x 1) - m_p * L * (x 3) ^ 2 * Real.cos (x 1) * Real.sin (x 1) -
      (m_c + m_p) * g * Real.sin (x 1)) / (L * denom)
    ![dx 0 - x 2, dx 1 - x 3, dx 2 - ddq₁, dx 3 - ddq₂]
  x_l := ![0, -2 * Real.pi, v_min, ω_min]
  x_u := ![1, 2 * Real.pi, v_max, ω_max]
  u_l := ![u_min]
  u_u := ![u_max]

/-- Continuous-time $L^2$ objective $\int_0^1 (\sin(2\pi t) - y(t))^2 \, dt$ for the Appendix B
sine approximation problem (`\eqref{eq:sine}`, `\eqref{eq:sine_integral}`). -/
noncomputable def sineApproxIntegralObj (y : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (Real.sin (2 * Real.pi * t) - y t) ^ 2

/-- Three-subinterval Legendre–Gauss–Lobatto (LGL) quadrature objective (Appendix B, Eq. (32))
with $n_q = n_p + 2$ LGL nodes and weights (`Quadrature.gaussLobattoNodes (n_p + 2)`,
`Quadrature.gaussLobattoWeights (n_p + 2)`). -/
noncomputable def sineApproxLGLQuadratureObj (n_p : ℕ)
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
(Appendix B, Eq. (32)). -/
theorem sineApproxLGLQuadratureObj_nonneg (n_p : ℕ)
    (t_flex : FlexibleGrid 0 1 3) (y_nodes : Fin 3 → Fin (n_p + 1) → ℝ) :
    0 ≤ sineApproxLGLQuadratureObj n_p t_flex y_nodes := by
  unfold sineApproxLGLQuadratureObj
  dsimp only
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hlen : 0 < (t_flex.nodes i.succ - t_flex.nodes i.castSucc) / 2 :=
    half_pos (sub_pos.mpr (t_flex.strictMono Fin.castSucc_lt_succ))
  refine mul_nonneg hlen.le (Finset.sum_nonneg fun q _ ↦ ?_)
  exact mul_nonneg
    (Quadrature.gaussLobattoWeights_pos (p := n_p + 2) (by omega) q).le (sq_nonneg _)

end AssessmentCriteriaAndBenchmarks

end Papers.arxiv_2403_07707
