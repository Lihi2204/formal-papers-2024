module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julio Cesar Agustin Sangay, Alexis
   Rodriguez Carranza, George J. Bautista, Juan Carlos Ponte Bejarano, Jose Luis Ponte Bejarano,
   Eddy Cristiam Miranda Ramos, "Numerical approximation of the insitu combustion model using
   the nonlinear mixed complementarity method", arXiv:2409.19502 (v1),
   https://arxiv.org/abs/2409.19502. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_19502.PhysicalModel
public import Papers.arxiv_2409_19502.MatrixComplementarity

/-!
# Crank–Nicolson Spatial-Temporal Discretization and Boundary Assembly

This module formalizes under standard Lean axioms the Crank–Nicolson finite difference operators,
left Dirichlet and right homogeneous Neumann boundary eliminations, assembled thermal and fuel
maps $G^n$ and $Q^n$, exact nodal and vector scaling equivalences between the matrix-vector mixed
complementarity operators and the Crank–Nicolson discrete differential inequalities/equations, and
the numerical benchmark parameters together with standing-assumption-compliant counterexamples for
the printed typos in `arXiv:2409.19502v1`.

## Main declarations

- `Papers.arxiv_2409_19502.cnTimeDiff`, `Papers.arxiv_2409_19502.cnSecondSpaceDiff`,
  `Papers.arxiv_2409_19502.cnCentralFluxDiff`, `Papers.arxiv_2409_19502.cnReactionAvg`:
  Crank–Nicolson temporal forward difference, spatial second-order central difference average,
  spatial convective-flux central difference average, and midpoint reaction average.
- `Papers.arxiv_2409_19502.dirichlet_step_eq`,
  `Papers.arxiv_2409_19502.IsDirichletLeftCond.step_eq`,
  `Papers.arxiv_2409_19502.neumann_ghost_eq_iff`,
  `Papers.arxiv_2409_19502.neumann_flux_ghost_eq`,
  `Papers.arxiv_2409_19502.extendGridVec`:
  discrete left Dirichlet time-invariance, right homogeneous Neumann ghost-node reflection, and
  extended $(M + 2)$-node spatial vector embedding both boundary conditions.
- `Papers.arxiv_2409_19502.fluxDiffVec`, `Papers.arxiv_2409_19502.reactionVec`,
  `Papers.arxiv_2409_19502.boundaryVecUR`, `Papers.arxiv_2409_19502.thermalRhsLD`,
  `Papers.arxiv_2409_19502.discreteThermalMapG`,
  `Papers.arxiv_2409_19502.discreteThermalMapG_eq_diffusionMatrixA_add`,
  `Papers.arxiv_2409_19502.fuelRhsLDQ`, `Papers.arxiv_2409_19502.discreteFuelMapQ`:
  assembled convective difference vector $P$, Arrhenius reaction vector $\Phi$ (and $\varphi$),
  Dirichlet boundary offset $UR$, explicit right-hand sides $LD$ and $LDQ$, and implicit step maps
  $G^n$ and $Q^n$.
- `Papers.arxiv_2409_19502.fluxDiffVec_eq_extendGridVec_sub`,
  `Papers.arxiv_2409_19502.nonneg_discreteThermalMapG_of_val_eq_zero_iff`,
  `Papers.arxiv_2409_19502.nonneg_discreteThermalMapG_of_interior_iff`,
  `Papers.arxiv_2409_19502.nonneg_discreteThermalMapG_of_val_add_one_eq_iff`,
  `Papers.arxiv_2409_19502.discreteThermalMapG_eq_four_mul_k_cn`,
  `Papers.arxiv_2409_19502.nonneg_discreteThermalMapG_iff_cn`,
  `Papers.arxiv_2409_19502.discreteFuelMapQ_eq_two_mul_k_cn`,
  `Papers.arxiv_2409_19502.discreteFuelMapQ_eq_zero_iff_cn`:
  row-by-row boundary/interior characterizations and exact $4 k$ and $2 k$ Crank–Nicolson scaling
  equivalences.
- `Papers.arxiv_2409_19502.benchmarkM`, `Papers.arxiv_2409_19502.benchmarkHorizonN`,
  `Papers.arxiv_2409_19502.benchmarkDt`, `Papers.arxiv_2409_19502.benchmarkDx`,
  `Papers.arxiv_2409_19502.benchmarkPeT`, `Papers.arxiv_2409_19502.benchmarkBeta`,
  `Papers.arxiv_2409_19502.benchmarkE`, `Papers.arxiv_2409_19502.benchmarkTheta0`,
  `Papers.arxiv_2409_19502.benchmarkU`,
  `Papers.arxiv_2409_19502.printedInteriorThermalRhs`,
  `Papers.arxiv_2409_19502.printed_interior_thermal_ineq_counterexample`,
  `Papers.arxiv_2409_19502.printed_courant_one_counterexample`,
  `Papers.arxiv_2409_19502.printed_step2_superscript_counterexample`:
  simulation constants and counterexamples witnessing the source typographical discrepancies on
  nonnegative physical profiles.

## Source correspondence

Corresponds to `articlecomplehiper.tex` (`arXiv:2409.19502v1`),
Sections 3 and 4:
- Crank–Nicolson mesh difference approximations: `\label{malha-insitu}`, `\label{phi-insitu}`.
- Left Dirichlet and right Neumann discrete boundary eliminations: `\label{direchelt-insitu}`,
  `\label{5.18ang-insitu}`.
- Discrete thermal inequality and matrix-vector assembly: `\label{discrete-F ensitu}`,
  `\label{P e phi ensitu}`.
- Discrete fuel balance equation and matrix-vector assembly: `\label{discrete-Q ensitu}`,
  `\label{fi}`.
- Time-stepping summary and simulation constants: `\label{implementaofda-mncp para insitu}` and
  Section 4 benchmark parameter specification.

## Formalization notes

1. In `\label{discrete-F ensitu}`, the explicit convective flux difference on the right-hand side
   is printed with a plus sign $+\lambda [F^n_{m+1} - F^n_{m-1}]$ rather than
   $-\lambda [F^n_{m+1} - F^n_{m-1}]$ (whereas the boundary specialization
   `\label{F com m=1 ensitu}` and the assembled vector $LD$ in `\label{Fdiscre ensitu}` carry the
   $-\lambda$ sign obtained by moving the Crank–Nicolson flux average to the right-hand side after
   multiplying by $4 k$), and the accompanying inline parameter formula reads $\lambda = h / h$
   rather than the Courant ratio $\lambda = k / h$. Both discrepancies are witnessed on the
   Section 4 benchmark parameters by `printed_interior_thermal_ineq_counterexample` and
   `printed_courant_one_counterexample`, and repaired in
   `nonneg_discreteThermalMapG_of_interior_iff` and `discreteThermalMapG_eq_four_mul_k_cn`.
2. In Step 2 of Algorithm `\label{implementaofda-mncp para insitu}`, the known previous-step
   vectors are written with superscript $n + 1$ on $\eta$ as $LD(\theta^n, \eta^{n+1})$ and
   $LDQ(\theta^n, \eta^{n+1})$ instead of $LD(\theta^n, \eta^n)$ and $LDQ(\theta^n, \eta^n)$ as
   defined in `\label{Fdiscre ensitu}` and `\label{Qdiscre ensitu}`; this is witnessed on the
   Section 4 benchmark parameters by `printed_step2_superscript_counterexample`.
See `Papers/arxiv_2409_19502/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2409_19502

/-! ### 1. Crank–Nicolson Mesh Difference Operators -/

/-- Forward temporal difference quotient $(u_{\mathrm{next}}(i) - u_{\mathrm{curr}}(i)) / k$ at
unknown mesh node $i \in \mathrm{Fin}\,M$. -/
noncomputable def cnTimeDiff {M : ℕ} (k : ℝ) (u_curr u_next : Fin M → ℝ) (i : Fin M) : ℝ :=
  (u_next i - u_curr i) / k

/-- Function-level unfolding identity for `cnTimeDiff`. -/
lemma cnTimeDiff_def {M : ℕ} (k : ℝ) (u_curr u_next : Fin M → ℝ) :
    cnTimeDiff k u_curr u_next = fun i ↦ (u_next i - u_curr i) / k := rfl

/-- Nodal evaluation of `cnTimeDiff`. -/
@[simp, grind =]
lemma cnTimeDiff_apply {M : ℕ} (k : ℝ) (u_curr u_next : Fin M → ℝ) (i : Fin M) :
    cnTimeDiff k u_curr u_next i = (u_next i - u_curr i) / k := rfl

/-- Crank–Nicolson second-order spatial central difference average
$\frac{\theta^{n+1}_{m+1} - 2 \theta^{n+1}_m + \theta^{n+1}_{m-1}}{2 h^2} +
\frac{\theta^n_{m+1} - 2 \theta^n_m + \theta^n_{m-1}}{2 h^2}$ at interior/right-boundary node
$m = i.1 + 1$ on extended $(M + 2)$-node vectors. -/
noncomputable def cnSecondSpaceDiff {M : ℕ} (h : ℝ)
    (θ_curr_ext θ_next_ext : Fin (M + 2) → ℝ) (i : Fin M) : ℝ :=
  (θ_next_ext ⟨i.1 + 2, by omega⟩ - 2 * θ_next_ext ⟨i.1 + 1, by omega⟩ +
      θ_next_ext ⟨i.1, by omega⟩) / (2 * h ^ 2) +
    (θ_curr_ext ⟨i.1 + 2, by omega⟩ - 2 * θ_curr_ext ⟨i.1 + 1, by omega⟩ +
      θ_curr_ext ⟨i.1, by omega⟩) / (2 * h ^ 2)

/-- Function-level unfolding identity for `cnSecondSpaceDiff`. -/
lemma cnSecondSpaceDiff_def {M : ℕ} (h : ℝ) (θ_curr_ext θ_next_ext : Fin (M + 2) → ℝ) :
    cnSecondSpaceDiff h θ_curr_ext θ_next_ext = fun i ↦
      (θ_next_ext ⟨i.1 + 2, by omega⟩ - 2 * θ_next_ext ⟨i.1 + 1, by omega⟩ +
          θ_next_ext ⟨i.1, by omega⟩) / (2 * h ^ 2) +
        (θ_curr_ext ⟨i.1 + 2, by omega⟩ - 2 * θ_curr_ext ⟨i.1 + 1, by omega⟩ +
          θ_curr_ext ⟨i.1, by omega⟩) / (2 * h ^ 2) := rfl

/-- Nodal evaluation of `cnSecondSpaceDiff`. -/
@[simp, grind =]
lemma cnSecondSpaceDiff_apply {M : ℕ} (h : ℝ)
    (θ_curr_ext θ_next_ext : Fin (M + 2) → ℝ) (i : Fin M) :
    cnSecondSpaceDiff h θ_curr_ext θ_next_ext i =
      (θ_next_ext ⟨i.1 + 2, by omega⟩ - 2 * θ_next_ext ⟨i.1 + 1, by omega⟩ +
          θ_next_ext ⟨i.1, by omega⟩) / (2 * h ^ 2) +
        (θ_curr_ext ⟨i.1 + 2, by omega⟩ - 2 * θ_curr_ext ⟨i.1 + 1, by omega⟩ +
          θ_curr_ext ⟨i.1, by omega⟩) / (2 * h ^ 2) := rfl

/-- Crank–Nicolson central spatial flux difference average
$\frac{F^{n+1}_{m+1} - F^{n+1}_{m-1}}{4 h} + \frac{F^n_{m+1} - F^n_{m-1}}{4 h}$ at node
$m = i.1 + 1$ on extended $(M + 2)$-node flux vectors. -/
noncomputable def cnCentralFluxDiff {M : ℕ} (h : ℝ)
    (F_curr_ext F_next_ext : Fin (M + 2) → ℝ) (i : Fin M) : ℝ :=
  (F_next_ext ⟨i.1 + 2, by omega⟩ - F_next_ext ⟨i.1, by omega⟩) / (4 * h) +
    (F_curr_ext ⟨i.1 + 2, by omega⟩ - F_curr_ext ⟨i.1, by omega⟩) / (4 * h)

/-- Function-level unfolding identity for `cnCentralFluxDiff`. -/
lemma cnCentralFluxDiff_def {M : ℕ} (h : ℝ) (F_curr_ext F_next_ext : Fin (M + 2) → ℝ) :
    cnCentralFluxDiff h F_curr_ext F_next_ext = fun i ↦
      (F_next_ext ⟨i.1 + 2, by omega⟩ - F_next_ext ⟨i.1, by omega⟩) / (4 * h) +
        (F_curr_ext ⟨i.1 + 2, by omega⟩ - F_curr_ext ⟨i.1, by omega⟩) / (4 * h) := rfl

/-- Nodal evaluation of `cnCentralFluxDiff`. -/
@[simp, grind =]
lemma cnCentralFluxDiff_apply {M : ℕ} (h : ℝ)
    (F_curr_ext F_next_ext : Fin (M + 2) → ℝ) (i : Fin M) :
    cnCentralFluxDiff h F_curr_ext F_next_ext i =
      (F_next_ext ⟨i.1 + 2, by omega⟩ - F_next_ext ⟨i.1, by omega⟩) / (4 * h) +
        (F_curr_ext ⟨i.1 + 2, by omega⟩ - F_curr_ext ⟨i.1, by omega⟩) / (4 * h) := rfl

/-- Crank–Nicolson midpoint reaction average $(\Phi_{\mathrm{next}}(i) + \Phi_{\mathrm{curr}}(i)) /
2$ at node $i \in \mathrm{Fin}\,M$. -/
noncomputable def cnReactionAvg {M : ℕ} (Φ_curr Φ_next : Fin M → ℝ) (i : Fin M) : ℝ :=
  (Φ_next i + Φ_curr i) / 2

/-- Function-level unfolding identity for `cnReactionAvg`. -/
lemma cnReactionAvg_def {M : ℕ} (Φ_curr Φ_next : Fin M → ℝ) :
    cnReactionAvg Φ_curr Φ_next = fun i ↦ (Φ_next i + Φ_curr i) / 2 := rfl

/-- Nodal evaluation of `cnReactionAvg`. -/
@[simp, grind =]
lemma cnReactionAvg_apply {M : ℕ} (Φ_curr Φ_next : Fin M → ℝ) (i : Fin M) :
    cnReactionAvg Φ_curr Φ_next i = (Φ_next i + Φ_curr i) / 2 := rfl

/-! ### 2. Discrete Dirichlet and Neumann Boundary Reductions and Extended Grid Vector -/

/-- Discrete left injection Dirichlet time-invariance: if $\theta_0^n = 0$ and $\eta_0^n = 1$ at
every step $n \in \mathbb{N}$, then $\theta_0^{n+1} = \theta_0^n$ and $\eta_0^{n+1} = \eta_0^n$ for
all $n \in \mathbb{N}$. -/
theorem dirichlet_step_eq {θ_left η_left : ℕ → ℝ}
    (hbc : ∀ n : ℕ, θ_left n = 0 ∧ η_left n = 1) (n : ℕ) :
    θ_left (n + 1) = θ_left n ∧ η_left (n + 1) = η_left n :=
  ⟨(hbc (n + 1)).1.trans (hbc n).1.symm, (hbc (n + 1)).2.trans (hbc n).2.symm⟩

/-- Sampling continuous fields satisfying `IsDirichletLeftCond x₀ θ η` at any sequence of
nonnegative discrete time instants $t_n \ge 0$ yields $\theta(x_0, t_{n+1}) = \theta(x_0, t_n)$ and
$\eta(x_0, t_{n+1}) = \eta(x_0, t_n)$. -/
theorem IsDirichletLeftCond.step_eq {x₀ : ℝ} {θ η : ℝ → ℝ → ℝ}
    (hbc : IsDirichletLeftCond x₀ θ η) {t : ℕ → ℝ} (ht : ∀ n : ℕ, 0 ≤ t n) (n : ℕ) :
    θ x₀ (t (n + 1)) = θ x₀ (t n) ∧ η x₀ (t (n + 1)) = η x₀ (t n) :=
  hbc.eq_at_times (ht (n + 1)) (ht n)

/-- Discrete right homogeneous Neumann central-difference characterization: for nonzero mesh width
$h \ne 0$, $(\theta_{\mathrm{ghost}} - \theta_{\mathrm{prev}}) / (2 h) = 0$ holds if and only if
$\theta_{\mathrm{ghost}} = \theta_{\mathrm{prev}}$. -/
theorem neumann_ghost_eq_iff {h θ_ghost θ_prev : ℝ} (hh : h ≠ 0) :
    (θ_ghost - θ_prev) / (2 * h) = 0 ↔ θ_ghost = θ_prev := by
  rw [div_eq_zero_iff, or_iff_left (mul_ne_zero two_ne_zero hh), sub_eq_zero]

/-- Equality of ghost-node and interior-neighbor temperatures implies equality of any constitutive
flux $F$ at those nodes. -/
theorem neumann_flux_ghost_eq (F : ℝ → ℝ) {θ_ghost θ_prev : ℝ} (hθ : θ_ghost = θ_prev) :
    F θ_ghost = F θ_prev :=
  congrArg F hθ

/-- Vanishing of the discrete right Neumann central difference $(\theta_{\mathrm{ghost}} -
\theta_{\mathrm{prev}}) / (2 h) = 0$ for $h \ne 0$ implies $F(\theta_{\mathrm{ghost}}) =
F(\theta_{\mathrm{prev}})$. -/
theorem neumann_flux_ghost_eq_of_centralDiff_eq_zero (F : ℝ → ℝ) {h θ_ghost θ_prev : ℝ}
    (hh : h ≠ 0) (hdiff : (θ_ghost - θ_prev) / (2 * h) = 0) :
    F θ_ghost = F θ_prev :=
  neumann_flux_ghost_eq F ((neumann_ghost_eq_iff hh).mp hdiff)

/-- Extended nodal vector on $\mathrm{Fin}\,(M + 2)$ ($m = 0, 1, \dots, M + 1$) embedding the
prescribed left Dirichlet value $\theta_{0,\mathrm{bnd}}$ at $m = 0$, the unknown nodal vector
$\theta : \mathrm{Fin}\,M \to \mathbb{R}$ at $m = 1, \dots, M$, and the reflected interior value
$\theta_{M-1} = \theta(M - 2)$ at the right Neumann ghost node $m = M + 1$ (when $2 \le M$). -/
def extendGridVec {M : ℕ} (θ₀_bnd : ℝ) (θ : Fin M → ℝ) (m : Fin (M + 2)) : ℝ :=
  if m.1 = 0 then θ₀_bnd
  else if hm : m.1 - 1 < M then θ ⟨m.1 - 1, hm⟩
  else if hM2 : M - 2 < M then θ ⟨M - 2, hM2⟩
  else θ₀_bnd

/-- Function-level unfolding identity for `extendGridVec`. -/
lemma extendGridVec_def {M : ℕ} (θ₀_bnd : ℝ) (θ : Fin M → ℝ) :
    extendGridVec θ₀_bnd θ = fun m ↦
      if m.1 = 0 then θ₀_bnd
      else if hm : m.1 - 1 < M then θ ⟨m.1 - 1, hm⟩
      else if hM2 : M - 2 < M then θ ⟨M - 2, hM2⟩
      else θ₀_bnd := rfl

/-- Entrywise unfolding identity for `extendGridVec`. -/
lemma extendGridVec_apply {M : ℕ} (θ₀_bnd : ℝ) (θ : Fin M → ℝ) (m : Fin (M + 2)) :
    extendGridVec θ₀_bnd θ m =
      if m.1 = 0 then θ₀_bnd
      else if hm : m.1 - 1 < M then θ ⟨m.1 - 1, hm⟩
      else if hM2 : M - 2 < M then θ ⟨M - 2, hM2⟩
      else θ₀_bnd := rfl

/-- Evaluation of `extendGridVec` at the left boundary node $0 \in \mathrm{Fin}\,(M + 2)$. -/
@[simp, grind =]
theorem extendGridVec_zero {M : ℕ} (θ₀_bnd : ℝ) (θ : Fin M → ℝ) :
    extendGridVec θ₀_bnd θ 0 = θ₀_bnd := rfl

/-- Evaluation of `extendGridVec` at $\langle 0, h_0 \rangle \in \mathrm{Fin}\,(M + 2)$. -/
@[grind =]
theorem extendGridVec_mk_zero {M : ℕ} (θ₀_bnd : ℝ) (θ : Fin M → ℝ) (h0 : 0 < M + 2) :
    extendGridVec θ₀_bnd θ ⟨0, h0⟩ = θ₀_bnd := rfl

/-- Evaluation of `extendGridVec` at unknown node $m = i.1 + 1$ ($i \in \mathrm{Fin}\,M$). -/
@[grind =]
theorem extendGridVec_succ {M : ℕ} (θ₀_bnd : ℝ) (θ : Fin M → ℝ) (i : Fin M)
    (hi : i.1 + 1 < M + 2 := by omega) :
    extendGridVec θ₀_bnd θ ⟨i.1 + 1, hi⟩ = θ i := by
  have hiM : i.1 < M := i.2
  dsimp only [extendGridVec]
  split_ifs
  all_goals first | contradiction | congr 1

/-- Evaluation of `extendGridVec` at node $m = M - 1$ for $2 \le M$. -/
@[grind =]
theorem extendGridVec_penultimate {M : ℕ} (hM : 2 ≤ M) (θ₀_bnd : ℝ) (θ : Fin M → ℝ)
    (hm : M - 1 < M + 2 := by omega) :
    extendGridVec θ₀_bnd θ ⟨M - 1, hm⟩ = θ ⟨M - 2, by omega⟩ := by
  dsimp only [extendGridVec]
  split_ifs
  all_goals first | rfl | omega

/-- Evaluation of `extendGridVec` at the right Neumann ghost node $m = M + 1$ for $2 \le M$. -/
@[grind =]
theorem extendGridVec_ghost {M : ℕ} (hM : 2 ≤ M) (θ₀_bnd : ℝ) (θ : Fin M → ℝ)
    (hm : M + 1 < M + 2 := by omega) :
    extendGridVec θ₀_bnd θ ⟨M + 1, hm⟩ = θ ⟨M - 2, by omega⟩ := by
  dsimp only [extendGridVec]
  split_ifs
  all_goals first | contradiction | rfl | omega

/-- Symmetry $\tilde{\theta}_{M+1} = \tilde{\theta}_{M-1}$ of `extendGridVec` across the right
boundary node $m = M$ for $2 \le M$. -/
theorem extendGridVec_ghost_eq_penultimate {M : ℕ} (hM : 2 ≤ M) (θ₀_bnd : ℝ) (θ : Fin M → ℝ) :
    extendGridVec θ₀_bnd θ ⟨M + 1, by omega⟩ = extendGridVec θ₀_bnd θ ⟨M - 1, by omega⟩ := by
  rw [extendGridVec_ghost hM, extendGridVec_penultimate hM]

/-- `extendGridVec` satisfies the discrete homogeneous Neumann central-difference condition
$(\tilde{\theta}_{M+1} - \tilde{\theta}_{M-1}) / (2 h) = 0$ at $m = M$ for $2 \le M$. -/
@[simp, grind =]
theorem extendGridVec_neumann_centralDiff_eq_zero {M : ℕ} (hM : 2 ≤ M) (h θ₀_bnd : ℝ)
    (θ : Fin M → ℝ) :
    (extendGridVec θ₀_bnd θ ⟨M + 1, by omega⟩ -
        extendGridVec θ₀_bnd θ ⟨M - 1, by omega⟩) / (2 * h) = 0 := by
  rw [extendGridVec_ghost_eq_penultimate hM, sub_self, zero_div]

/-! ### 3. Assembled Vectors and Step Maps `P`, `Φ`, `UR`, `LD`, `G^n`, `LDQ`, `Q^n` -/

/-- Assembled convective flux central-difference vector $P(\theta) \in \mathbb{R}^M$: equals
$F(\theta_2) - F(\theta_{0,\mathrm{bnd}})$ at $i = 0$, $F(\theta_{i+2}) - F(\theta_i)$ at interior
nodes $0 < i < M - 1$, and $0$ at the right Neumann boundary node $i = M - 1$. -/
def fluxDiffVec (M : ℕ) (F : ℝ → ℝ) (θ₀_bnd : ℝ) (θ : Fin M → ℝ) (i : Fin M) : ℝ :=
  if hlast : i.1 + 1 < M then
    if hi0 : i.1 = 0 then F (θ ⟨1, by omega⟩) - F θ₀_bnd
    else F (θ ⟨i.1 + 1, hlast⟩) - F (θ ⟨i.1 - 1, by omega⟩)
  else 0

/-- Function-level unfolding identity for `fluxDiffVec`. -/
lemma fluxDiffVec_def (M : ℕ) (F : ℝ → ℝ) (θ₀_bnd : ℝ) (θ : Fin M → ℝ) :
    fluxDiffVec M F θ₀_bnd θ = fun i ↦
      if hlast : i.1 + 1 < M then
        if hi0 : i.1 = 0 then F (θ ⟨1, by omega⟩) - F θ₀_bnd
        else F (θ ⟨i.1 + 1, hlast⟩) - F (θ ⟨i.1 - 1, by omega⟩)
      else 0 := rfl

/-- Nodal unfolding identity for `fluxDiffVec`. -/
lemma fluxDiffVec_apply (M : ℕ) (F : ℝ → ℝ) (θ₀_bnd : ℝ) (θ : Fin M → ℝ) (i : Fin M) :
    fluxDiffVec M F θ₀_bnd θ i =
      if hlast : i.1 + 1 < M then
        if hi0 : i.1 = 0 then F (θ ⟨1, by omega⟩) - F θ₀_bnd
        else F (θ ⟨i.1 + 1, hlast⟩) - F (θ ⟨i.1 - 1, by omega⟩)
      else 0 := rfl

/-- First-row ($i.1 = 0$) evaluation of `fluxDiffVec` for $2 \le M$. -/
@[grind =]
theorem fluxDiffVec_of_val_eq_zero {M : ℕ} (hM : 2 ≤ M) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ : Fin M → ℝ) {i : Fin M} (hi : i.1 = 0) :
    fluxDiffVec M F θ₀_bnd θ i = F (θ ⟨1, by omega⟩) - F θ₀_bnd := by
  dsimp only [fluxDiffVec]
  split_ifs
  all_goals first | rfl | omega

/-- Interior-row ($0 < i.1$ and $i.1 + 1 < M$) evaluation of `fluxDiffVec`. -/
@[grind =]
theorem fluxDiffVec_of_interior {M : ℕ} (F : ℝ → ℝ) (θ₀_bnd : ℝ) (θ : Fin M → ℝ)
    {i : Fin M} (hi₀ : 0 < i.1) (hlt : i.1 + 1 < M) :
    fluxDiffVec M F θ₀_bnd θ i =
      F (θ ⟨i.1 + 1, hlt⟩) - F (θ ⟨i.1 - 1, by omega⟩) := by
  dsimp only [fluxDiffVec]
  split_ifs
  all_goals first | rfl | omega

/-- Last-row ($i.1 + 1 = M$) evaluation of `fluxDiffVec`, vanishing by Neumann reflection. -/
@[grind =]
theorem fluxDiffVec_of_val_add_one_eq {M : ℕ} (F : ℝ → ℝ) (θ₀_bnd : ℝ) (θ : Fin M → ℝ)
    {i : Fin M} (hiM : i.1 + 1 = M) :
    fluxDiffVec M F θ₀_bnd θ i = 0 := by
  dsimp only [fluxDiffVec]
  split_ifs
  all_goals first | rfl | omega

/-- Unified representation of `fluxDiffVec` via `extendGridVec`: for $2 \le M$ and every node
$i \in \mathrm{Fin}\,M$, $P(\theta)_i = F(\tilde{\theta}_{i+2}) - F(\tilde{\theta}_i)$. -/
theorem fluxDiffVec_eq_extendGridVec_sub {M : ℕ} (hM : 2 ≤ M) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ : Fin M → ℝ) (i : Fin M) :
    fluxDiffVec M F θ₀_bnd θ i =
      F (extendGridVec θ₀_bnd θ ⟨i.1 + 2, by omega⟩) -
        F (extendGridVec θ₀_bnd θ ⟨i.1, by omega⟩) := by
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · rw [fluxDiffVec_of_val_eq_zero hM F θ₀_bnd θ hi]
    have h2 : (⟨i.1 + 2, by omega⟩ : Fin (M + 2)) = ⟨(⟨1, by omega⟩ : Fin M).1 + 1, by omega⟩ := by
      ext; dsimp; omega
    have h0 : (⟨i.1, by omega⟩ : Fin (M + 2)) = ⟨0, by omega⟩ := by ext; dsimp; omega
    rw [h2, extendGridVec_succ, h0, extendGridVec_mk_zero]
  · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
    · rw [fluxDiffVec_of_interior F θ₀_bnd θ hi hlt]
      have h2 : (⟨i.1 + 2, by omega⟩ : Fin (M + 2)) =
          ⟨(⟨i.1 + 1, hlt⟩ : Fin M).1 + 1, by omega⟩ := by ext; dsimp
      have h0 : (⟨i.1, by omega⟩ : Fin (M + 2)) =
          ⟨(⟨i.1 - 1, by omega⟩ : Fin M).1 + 1, by omega⟩ := by ext; dsimp; omega
      rw [h2, extendGridVec_succ, h0, extendGridVec_succ]
    · rw [fluxDiffVec_of_val_add_one_eq F θ₀_bnd θ heq]
      have h2 : (⟨i.1 + 2, by omega⟩ : Fin (M + 2)) = ⟨M + 1, by omega⟩ := by ext; dsimp; omega
      have h0 : (⟨i.1, by omega⟩ : Fin (M + 2)) = ⟨M - 1, by omega⟩ := by ext; dsimp; omega
      rw [h2, h0, extendGridVec_ghost_eq_penultimate hM, sub_self]

/-- Nodal reaction rate vector $\Phi(\theta, \eta) \in \mathbb{R}^M$ with entries
`dimlessReactionRate β E θ₀ (θ i) (η i)`. -/
noncomputable def reactionVec (M : ℕ) (β E θ₀ : ℝ) (θ η : Fin M → ℝ) : Fin M → ℝ :=
  fun i ↦ dimlessReactionRate β E θ₀ (θ i) (η i)

/-- Function-level unfolding identity for `reactionVec`. -/
lemma reactionVec_def (M : ℕ) (β E θ₀ : ℝ) (θ η : Fin M → ℝ) :
    reactionVec M β E θ₀ θ η = fun i ↦ dimlessReactionRate β E θ₀ (θ i) (η i) := rfl

/-- Nodal evaluation of `reactionVec`. -/
@[simp, grind =]
lemma reactionVec_apply (M : ℕ) (β E θ₀ : ℝ) (θ η : Fin M → ℝ) (i : Fin M) :
    reactionVec M β E θ₀ θ η i = dimlessReactionRate β E θ₀ (θ i) (η i) := rfl

/-- Left Dirichlet boundary diffusion offset vector $UR \in \mathbb{R}^M$ carrying
$4 \mu H \theta_{0,\mathrm{bnd}}$ in component $0$ and $0$ elsewhere. -/
def boundaryVecUR (M : ℕ) (μ H θ₀_bnd : ℝ) : Fin M → ℝ :=
  fun i ↦ if i.1 = 0 then 4 * μ * H * θ₀_bnd else 0

/-- Function-level unfolding identity for `boundaryVecUR`. -/
lemma boundaryVecUR_def (M : ℕ) (μ H θ₀_bnd : ℝ) :
    boundaryVecUR M μ H θ₀_bnd = fun i ↦ if i.1 = 0 then 4 * μ * H * θ₀_bnd else 0 := rfl

/-- Nodal evaluation of `boundaryVecUR`. -/
@[simp, grind =]
lemma boundaryVecUR_apply (M : ℕ) (μ H θ₀_bnd : ℝ) (i : Fin M) :
    boundaryVecUR M μ H θ₀_bnd i = if i.1 = 0 then 4 * μ * H * θ₀_bnd else 0 := rfl

/-- Explicit previous-step thermal right-hand side vector
$LD(\theta_{\mathrm{curr}}, \eta_{\mathrm{curr}}) = B \theta_{\mathrm{curr}} -
\lambda P(\theta_{\mathrm{curr}}) + 2 k \Phi(\theta_{\mathrm{curr}}, \eta_{\mathrm{curr}}) + UR$. -/
noncomputable def thermalRhsLD (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr : Fin M → ℝ) : Fin M → ℝ :=
  diffusionMatrixB M μ H *ᵥ θ_curr - lam • fluxDiffVec M F θ₀_bnd θ_curr +
    (2 * k) • reactionVec M β E θ₀ θ_curr η_curr + boundaryVecUR M μ H θ₀_bnd

/-- Function-level unfolding identity for `thermalRhsLD`. -/
lemma thermalRhsLD_def (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr : Fin M → ℝ) :
    thermalRhsLD M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr =
      diffusionMatrixB M μ H *ᵥ θ_curr - lam • fluxDiffVec M F θ₀_bnd θ_curr +
        (2 * k) • reactionVec M β E θ₀ θ_curr η_curr + boundaryVecUR M μ H θ₀_bnd := rfl

/-- Nodal evaluation of `thermalRhsLD`. -/
@[simp, grind =]
lemma thermalRhsLD_apply (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr : Fin M → ℝ) (i : Fin M) :
    thermalRhsLD M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr i =
      (diffusionMatrixB M μ H *ᵥ θ_curr) i - lam * fluxDiffVec M F θ₀_bnd θ_curr i +
        2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i) +
        boundaryVecUR M μ H θ₀_bnd i := rfl

/-- Assembled discrete Crank–Nicolson thermal complementarity operator
$G^n(\theta_{\mathrm{next}}, \eta_{\mathrm{next}}) = A \theta_{\mathrm{next}} +
\lambda P(\theta_{\mathrm{next}}) - 2 k \Phi(\theta_{\mathrm{next}}, \eta_{\mathrm{next}}) -
LD(\theta_{\mathrm{curr}}, \eta_{\mathrm{curr}})$. -/
noncomputable def discreteThermalMapG (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) : Fin M → ℝ :=
  diffusionMatrixA M μ H *ᵥ θ_next + lam • fluxDiffVec M F θ₀_bnd θ_next -
    (2 * k) • reactionVec M β E θ₀ θ_next η_next -
    thermalRhsLD M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr

/-- Function-level unfolding identity for `discreteThermalMapG`. -/
lemma discreteThermalMapG_def (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next =
      diffusionMatrixA M μ H *ᵥ θ_next + lam • fluxDiffVec M F θ₀_bnd θ_next -
        (2 * k) • reactionVec M β E θ₀ θ_next η_next -
        thermalRhsLD M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr := rfl

/-- Nodal evaluation of `discreteThermalMapG`. -/
@[simp, grind =]
lemma discreteThermalMapG_apply (M : ℕ) (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) (i : Fin M) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i =
      (diffusionMatrixA M μ H *ᵥ θ_next) i + lam * fluxDiffVec M F θ₀_bnd θ_next i -
        2 * k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i) -
        thermalRhsLD M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr i := rfl

/-- Decomposition of `discreteThermalMapG` into its principal linear diffusion part
`diffusionMatrixA M μ H *ᵥ θ_next` plus the nonlinear convective-reaction perturbation. -/
theorem discreteThermalMapG_eq_diffusionMatrixA_add (M : ℕ) (μ H lam k β E θ₀ : ℝ)
    (F : ℝ → ℝ) (θ₀_bnd : ℝ) (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next =
      diffusionMatrixA M μ H *ᵥ θ_next +
        (lam • fluxDiffVec M F θ₀_bnd θ_next -
          (2 * k) • reactionVec M β E θ₀ θ_next η_next -
          thermalRhsLD M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr) := by
  ext i
  simp only [discreteThermalMapG_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    reactionVec_apply]
  ring

/-- Explicit previous-step fuel right-hand side vector
$LDQ(\theta_{\mathrm{curr}}, \eta_{\mathrm{curr}}) = \mathrm{Diag}(2) \eta_{\mathrm{curr}} +
k \varphi(\theta_{\mathrm{curr}}, \eta_{\mathrm{curr}})$. -/
noncomputable def fuelRhsLDQ (M : ℕ) (k β E θ₀ : ℝ) (θ_curr η_curr : Fin M → ℝ) : Fin M → ℝ :=
  diagTwoMatrix M *ᵥ η_curr + k • reactionVec M β E θ₀ θ_curr η_curr

/-- Function-level unfolding identity for `fuelRhsLDQ`. -/
lemma fuelRhsLDQ_def (M : ℕ) (k β E θ₀ : ℝ) (θ_curr η_curr : Fin M → ℝ) :
    fuelRhsLDQ M k β E θ₀ θ_curr η_curr =
      diagTwoMatrix M *ᵥ η_curr + k • reactionVec M β E θ₀ θ_curr η_curr := rfl

/-- Nodal evaluation of `fuelRhsLDQ`. -/
@[simp, grind =]
theorem fuelRhsLDQ_apply (M : ℕ) (k β E θ₀ : ℝ) (θ_curr η_curr : Fin M → ℝ) (i : Fin M) :
    fuelRhsLDQ M k β E θ₀ θ_curr η_curr i =
      2 * η_curr i + k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i) := by
  simp [fuelRhsLDQ_def, diagTwoMatrix_mulVec]

/-- Assembled discrete Crank–Nicolson fuel balance operator
$Q^n(\theta_{\mathrm{next}}, \eta_{\mathrm{next}}) = \mathrm{Diag}(2) \eta_{\mathrm{next}} -
k \varphi(\theta_{\mathrm{next}}, \eta_{\mathrm{next}}) -
LDQ(\theta_{\mathrm{curr}}, \eta_{\mathrm{curr}})$. -/
noncomputable def discreteFuelMapQ (M : ℕ) (k β E θ₀ : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) : Fin M → ℝ :=
  diagTwoMatrix M *ᵥ η_next - k • reactionVec M β E θ₀ θ_next η_next -
    fuelRhsLDQ M k β E θ₀ θ_curr η_curr

/-- Function-level unfolding identity for `discreteFuelMapQ`. -/
lemma discreteFuelMapQ_def (M : ℕ) (k β E θ₀ : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next =
      diagTwoMatrix M *ᵥ η_next - k • reactionVec M β E θ₀ θ_next η_next -
        fuelRhsLDQ M k β E θ₀ θ_curr η_curr := rfl

/-- Nodal evaluation of `discreteFuelMapQ`. -/
@[simp, grind =]
theorem discreteFuelMapQ_apply (M : ℕ) (k β E θ₀ : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) (i : Fin M) :
    discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next i =
      2 * η_next i - k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i) -
        (2 * η_curr i + k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i)) := by
  simp [discreteFuelMapQ_def, diagTwoMatrix_mulVec]

/-! ### 4. Crank–Nicolson Discretization Equivalence Theorems -/

/-- Closed-form evaluation of `discreteThermalMapG` at the left-adjacent node $i.1 = 0$ ($m = 1$)
for $2 \le M$. -/
theorem discreteThermalMapG_apply_of_val_eq_zero {M : ℕ} (hM : 2 ≤ M)
    (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) {i : Fin M} (hi : i.1 = 0) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i =
      ((4 + 4 * μ * H) * θ_next i - 2 * μ * H * θ_next ⟨1, by omega⟩ +
          lam * (F (θ_next ⟨1, by omega⟩) - F θ₀_bnd) -
          2 * k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i)) -
        ((4 - 4 * μ * H) * θ_curr i + 2 * μ * H * θ_curr ⟨1, by omega⟩ -
          lam * (F (θ_curr ⟨1, by omega⟩) - F θ₀_bnd) +
          2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i) +
          4 * μ * H * θ₀_bnd) := by
  rw [discreteThermalMapG_apply, thermalRhsLD_apply,
    diffusionMatrixA_mulVec_of_val_eq_zero hM μ H θ_next hi,
    diffusionMatrixB_mulVec_of_val_eq_zero hM μ H θ_curr hi,
    fluxDiffVec_of_val_eq_zero hM F θ₀_bnd θ_next hi,
    fluxDiffVec_of_val_eq_zero hM F θ₀_bnd θ_curr hi,
    boundaryVecUR_apply, ite_eq_left hi]

/-- Closed-form evaluation of `discreteThermalMapG` at an interior node ($0 < i.1$ and
$i.1 + 1 < M$, i.e. $2 \le m \le M - 1$). -/
theorem discreteThermalMapG_apply_of_interior {M : ℕ}
    (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) {i : Fin M}
    (hi₀ : 0 < i.1) (hlt : i.1 + 1 < M) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i =
      (-2 * μ * H * θ_next ⟨i.1 - 1, by omega⟩ + (4 + 4 * μ * H) * θ_next i -
          2 * μ * H * θ_next ⟨i.1 + 1, hlt⟩ +
          lam * (F (θ_next ⟨i.1 + 1, hlt⟩) - F (θ_next ⟨i.1 - 1, by omega⟩)) -
          2 * k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i)) -
        (2 * μ * H * θ_curr ⟨i.1 - 1, by omega⟩ + (4 - 4 * μ * H) * θ_curr i +
          2 * μ * H * θ_curr ⟨i.1 + 1, hlt⟩ -
          lam * (F (θ_curr ⟨i.1 + 1, hlt⟩) - F (θ_curr ⟨i.1 - 1, by omega⟩)) +
          2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i)) := by
  have hne : i.1 ≠ 0 := by omega
  rw [discreteThermalMapG_apply, thermalRhsLD_apply,
    diffusionMatrixA_mulVec_of_interior μ H θ_next hi₀ hlt,
    diffusionMatrixB_mulVec_of_interior μ H θ_curr hi₀ hlt,
    fluxDiffVec_of_interior F θ₀_bnd θ_next hi₀ hlt,
    fluxDiffVec_of_interior F θ₀_bnd θ_curr hi₀ hlt,
    boundaryVecUR_apply, ite_eq_right hne, add_zero]

/-- Closed-form evaluation of `discreteThermalMapG` at the right Neumann boundary node
$i.1 + 1 = M$ ($m = M$) for $2 \le M$. -/
theorem discreteThermalMapG_apply_of_val_add_one_eq {M : ℕ} (hM : 2 ≤ M)
    (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) {i : Fin M} (hiM : i.1 + 1 = M) :
    discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i =
      (-4 * μ * H * θ_next ⟨i.1 - 1, by omega⟩ + (4 + 4 * μ * H) * θ_next i -
          2 * k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i)) -
        (4 * μ * H * θ_curr ⟨i.1 - 1, by omega⟩ + (4 - 4 * μ * H) * θ_curr i +
          2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i)) := by
  have hne : i.1 ≠ 0 := by omega
  rw [discreteThermalMapG_apply, thermalRhsLD_apply,
    diffusionMatrixA_mulVec_of_val_add_one_eq hM μ H θ_next hiM,
    diffusionMatrixB_mulVec_of_val_add_one_eq hM μ H θ_curr hiM,
    fluxDiffVec_of_val_add_one_eq F θ₀_bnd θ_next hiM,
    fluxDiffVec_of_val_add_one_eq F θ₀_bnd θ_curr hiM,
    boundaryVecUR_apply, ite_eq_right hne]
  ring

/-- Left-adjacent node ($i.1 = 0$, $m = 1$) discrete thermal inequality characterization for
$2 \le M$. -/
theorem nonneg_discreteThermalMapG_of_val_eq_zero_iff {M : ℕ} (hM : 2 ≤ M)
    (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) {i : Fin M} (hi : i.1 = 0) :
    0 ≤ discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i ↔
      (4 - 4 * μ * H) * θ_curr i + 2 * μ * H * θ_curr ⟨1, by omega⟩ -
          lam * (F (θ_curr ⟨1, by omega⟩) - F θ₀_bnd) +
          2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i) +
          4 * μ * H * θ₀_bnd ≤
        (4 + 4 * μ * H) * θ_next i - 2 * μ * H * θ_next ⟨1, by omega⟩ +
          lam * (F (θ_next ⟨1, by omega⟩) - F θ₀_bnd) -
          2 * k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i) := by
  rw [discreteThermalMapG_apply_of_val_eq_zero hM μ H lam k β E θ₀ F θ₀_bnd
    θ_curr η_curr θ_next η_next hi, sub_nonneg]

/-- Interior node ($0 < i.1$ and $i.1 + 1 < M$, $2 \le m \le M - 1$) discrete thermal inequality
characterization with the Crank–Nicolson $-\lambda$ sign on the explicit flux difference. -/
theorem nonneg_discreteThermalMapG_of_interior_iff {M : ℕ}
    (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) {i : Fin M}
    (hi₀ : 0 < i.1) (hlt : i.1 + 1 < M) :
    0 ≤ discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i ↔
      2 * μ * H * θ_curr ⟨i.1 - 1, by omega⟩ + (4 - 4 * μ * H) * θ_curr i +
          2 * μ * H * θ_curr ⟨i.1 + 1, hlt⟩ -
          lam * (F (θ_curr ⟨i.1 + 1, hlt⟩) - F (θ_curr ⟨i.1 - 1, by omega⟩)) +
          2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i) ≤
        -2 * μ * H * θ_next ⟨i.1 - 1, by omega⟩ + (4 + 4 * μ * H) * θ_next i -
          2 * μ * H * θ_next ⟨i.1 + 1, hlt⟩ +
          lam * (F (θ_next ⟨i.1 + 1, hlt⟩) - F (θ_next ⟨i.1 - 1, by omega⟩)) -
          2 * k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i) := by
  rw [discreteThermalMapG_apply_of_interior μ H lam k β E θ₀ F θ₀_bnd
    θ_curr η_curr θ_next η_next hi₀ hlt, sub_nonneg]

/-- Right Neumann boundary node ($i.1 + 1 = M$, $m = M$) discrete thermal inequality
characterization for $2 \le M$. -/
theorem nonneg_discreteThermalMapG_of_val_add_one_eq_iff {M : ℕ} (hM : 2 ≤ M)
    (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) {i : Fin M} (hiM : i.1 + 1 = M) :
    0 ≤ discreteThermalMapG M μ H lam k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i ↔
      4 * μ * H * θ_curr ⟨i.1 - 1, by omega⟩ + (4 - 4 * μ * H) * θ_curr i +
          2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i) ≤
        -4 * μ * H * θ_next ⟨i.1 - 1, by omega⟩ + (4 + 4 * μ * H) * θ_next i -
          2 * k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i) := by
  rw [discreteThermalMapG_apply_of_val_add_one_eq hM μ H lam k β E θ₀ F θ₀_bnd
    θ_curr η_curr θ_next η_next hiM, sub_nonneg]

private lemma diffusion_time_split_extendGridVec {M : ℕ} (hM : 2 ≤ M) (μ H θ₀_bnd : ℝ)
    (θ_curr θ_next : Fin M → ℝ) (i : Fin M) :
    (diffusionMatrixA M μ H *ᵥ θ_next) i - (diffusionMatrixB M μ H *ᵥ θ_curr) i -
        boundaryVecUR M μ H θ₀_bnd i =
      4 * (θ_next i - θ_curr i) -
        2 * μ * H *
          ((extendGridVec θ₀_bnd θ_next ⟨i.1 + 2, by omega⟩ -
              2 * extendGridVec θ₀_bnd θ_next ⟨i.1 + 1, by omega⟩ +
              extendGridVec θ₀_bnd θ_next ⟨i.1, by omega⟩) +
            (extendGridVec θ₀_bnd θ_curr ⟨i.1 + 2, by omega⟩ -
              2 * extendGridVec θ₀_bnd θ_curr ⟨i.1 + 1, by omega⟩ +
              extendGridVec θ₀_bnd θ_curr ⟨i.1, by omega⟩)) := by
  have hmid_n : extendGridVec θ₀_bnd θ_next ⟨i.1 + 1, by omega⟩ = θ_next i :=
    extendGridVec_succ θ₀_bnd θ_next i
  have hmid_c : extendGridVec θ₀_bnd θ_curr ⟨i.1 + 1, by omega⟩ = θ_curr i :=
    extendGridVec_succ θ₀_bnd θ_curr i
  rcases Nat.eq_zero_or_pos i.1 with hi | hi
  · have h2 : (⟨i.1 + 2, by omega⟩ : Fin (M + 2)) = ⟨(⟨1, by omega⟩ : Fin M).1 + 1, by omega⟩ := by
      ext; dsimp; omega
    have h0 : (⟨i.1, by omega⟩ : Fin (M + 2)) = ⟨0, by omega⟩ := by ext; dsimp; omega
    rw [diffusionMatrixA_mulVec_of_val_eq_zero hM μ H θ_next hi,
      diffusionMatrixB_mulVec_of_val_eq_zero hM μ H θ_curr hi,
      boundaryVecUR_apply, ite_eq_left hi, hmid_n, hmid_c, h2, h0,
      extendGridVec_succ, extendGridVec_succ, extendGridVec_mk_zero, extendGridVec_mk_zero]
    ring
  · have hne : i.1 ≠ 0 := by omega
    rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt i.2) with hlt | heq
    · have h2 : (⟨i.1 + 2, by omega⟩ : Fin (M + 2)) =
          ⟨(⟨i.1 + 1, hlt⟩ : Fin M).1 + 1, by omega⟩ := by ext; dsimp
      have h0 : (⟨i.1, by omega⟩ : Fin (M + 2)) =
          ⟨(⟨i.1 - 1, by omega⟩ : Fin M).1 + 1, by omega⟩ := by ext; dsimp; omega
      rw [diffusionMatrixA_mulVec_of_interior μ H θ_next hi hlt,
        diffusionMatrixB_mulVec_of_interior μ H θ_curr hi hlt,
        boundaryVecUR_apply, ite_eq_right hne, hmid_n, hmid_c, h2, h0,
        extendGridVec_succ, extendGridVec_succ, extendGridVec_succ, extendGridVec_succ]
      ring
    · have h2 : (⟨i.1 + 2, by omega⟩ : Fin (M + 2)) = ⟨M + 1, by omega⟩ := by ext; dsimp; omega
      have h0 : (⟨i.1, by omega⟩ : Fin (M + 2)) = ⟨M - 1, by omega⟩ := by ext; dsimp; omega
      have hidx : (⟨M - 2, by omega⟩ : Fin M) = ⟨i.1 - 1, by omega⟩ := by ext; dsimp; omega
      rw [diffusionMatrixA_mulVec_of_val_add_one_eq hM μ H θ_next heq,
        diffusionMatrixB_mulVec_of_val_add_one_eq hM μ H θ_curr heq,
        boundaryVecUR_apply, ite_eq_right hne, hmid_n, hmid_c, h2, h0,
        extendGridVec_ghost hM, extendGridVec_ghost hM,
        extendGridVec_penultimate hM, extendGridVec_penultimate hM, hidx]
      ring

/-- **Main thermal Crank–Nicolson scaling identity**: for $2 \le M$, $h \ne 0$, and $k \ne 0$,
with parabolic ratio $\mu = k / h^2$ and Courant ratio $\lambda = k / h$, every component $i$ of
`discreteThermalMapG` equals $4 k$ times the Crank–Nicolson discrete heat residual on
`extendGridVec`. -/
theorem discreteThermalMapG_eq_four_mul_k_cn {M : ℕ} (hM : 2 ≤ M) {h k : ℝ}
    (hh : h ≠ 0) (hk : k ≠ 0) (H β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) (i : Fin M) :
    discreteThermalMapG M (k / h ^ 2) H (k / h) k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i =
      4 * k *
        (cnTimeDiff k θ_curr θ_next i +
          cnCentralFluxDiff h (F ∘ extendGridVec θ₀_bnd θ_curr)
            (F ∘ extendGridVec θ₀_bnd θ_next) i -
          H * cnSecondSpaceDiff h (extendGridVec θ₀_bnd θ_curr)
            (extendGridVec θ₀_bnd θ_next) i -
          cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
            (reactionVec M β E θ₀ θ_next η_next) i) := by
  have hdiff := diffusion_time_split_extendGridVec hM (k / h ^ 2) H θ₀_bnd θ_curr θ_next i
  have hfn := fluxDiffVec_eq_extendGridVec_sub hM F θ₀_bnd θ_next i
  have hfc := fluxDiffVec_eq_extendGridVec_sub hM F θ₀_bnd θ_curr i
  have hrearr :
      discreteThermalMapG M (k / h ^ 2) H (k / h) k β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i =
        ((diffusionMatrixA M (k / h ^ 2) H *ᵥ θ_next) i -
            (diffusionMatrixB M (k / h ^ 2) H *ᵥ θ_curr) i -
            boundaryVecUR M (k / h ^ 2) H θ₀_bnd i) +
          (k / h) * (fluxDiffVec M F θ₀_bnd θ_next i + fluxDiffVec M F θ₀_bnd θ_curr i) -
          2 * k * (dimlessReactionRate β E θ₀ (θ_next i) (η_next i) +
            dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i)) := by
    rw [discreteThermalMapG_apply, thermalRhsLD_apply]
    ring
  rw [hrearr, hdiff, hfn, hfc, cnTimeDiff_apply, cnCentralFluxDiff_apply, cnSecondSpaceDiff_apply,
    cnReactionAvg_apply, reactionVec_apply, reactionVec_apply]
  simp only [Function.comp_apply]
  field_simp
  ring

/-- Nodal equivalence between `0 ≤ discreteThermalMapG ... i` and the Crank–Nicolson discrete
thermal differential inequality for $2 \le M$, $h \ne 0$, and $k > 0$. -/
theorem nonneg_discreteThermalMapG_apply_iff_cn {M : ℕ} (hM : 2 ≤ M) {h k : ℝ}
    (hh : h ≠ 0) (hk : 0 < k) (H β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) (i : Fin M) :
    0 ≤ discreteThermalMapG M (k / h ^ 2) H (k / h) k β E θ₀ F θ₀_bnd
          θ_curr η_curr θ_next η_next i ↔
      0 ≤ cnTimeDiff k θ_curr θ_next i +
        cnCentralFluxDiff h (F ∘ extendGridVec θ₀_bnd θ_curr)
          (F ∘ extendGridVec θ₀_bnd θ_next) i -
        H * cnSecondSpaceDiff h (extendGridVec θ₀_bnd θ_curr)
          (extendGridVec θ₀_bnd θ_next) i -
        cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
          (reactionVec M β E θ₀ θ_next η_next) i := by
  rw [discreteThermalMapG_eq_four_mul_k_cn hM hh hk.ne',
    mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * k)]

/-- **Main thermal Crank–Nicolson inequality equivalence**: for $2 \le M$, $h \ne 0$, and $k > 0$,
componentwise nonnegativity of `discreteThermalMapG` holds if and only if the Crank–Nicolson
discrete thermal differential inequality holds at every unknown node $i \in \mathrm{Fin}\,M$. -/
theorem nonneg_discreteThermalMapG_iff_cn {M : ℕ} (hM : 2 ≤ M) {h k : ℝ}
    (hh : h ≠ 0) (hk : 0 < k) (H β E θ₀ : ℝ) (F : ℝ → ℝ) (θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    (∀ i : Fin M,
        0 ≤ discreteThermalMapG M (k / h ^ 2) H (k / h) k β E θ₀ F θ₀_bnd
              θ_curr η_curr θ_next η_next i) ↔
      ∀ i : Fin M,
        0 ≤ cnTimeDiff k θ_curr θ_next i +
          cnCentralFluxDiff h (F ∘ extendGridVec θ₀_bnd θ_curr)
            (F ∘ extendGridVec θ₀_bnd θ_next) i -
          H * cnSecondSpaceDiff h (extendGridVec θ₀_bnd θ_curr)
            (extendGridVec θ₀_bnd θ_next) i -
          cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
            (reactionVec M β E θ₀ θ_next η_next) i :=
  forall_congr' fun i ↦
    nonneg_discreteThermalMapG_apply_iff_cn hM hh hk H β E θ₀ F θ₀_bnd θ_curr η_curr θ_next η_next i

/-- Specialization of `nonneg_discreteThermalMapG_iff_cn` to the dimensionless in-situ combustion
parameters $H = 1 / P_{e_T}$ and $F = \mathrm{convectiveFlux}\,u\,\theta_0$. -/
theorem nonneg_discreteThermalMapG_convectiveFlux_iff_cn {M : ℕ} (hM : 2 ≤ M) {h k : ℝ}
    (hh : h ≠ 0) (hk : 0 < k) (u P_e_T β E θ₀ θ₀_bnd : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    (∀ i : Fin M,
        0 ≤ discreteThermalMapG M (k / h ^ 2) (1 / P_e_T) (k / h) k β E θ₀
              (convectiveFlux u θ₀) θ₀_bnd θ_curr η_curr θ_next η_next i) ↔
      ∀ i : Fin M,
        0 ≤ cnTimeDiff k θ_curr θ_next i +
          cnCentralFluxDiff h (convectiveFlux u θ₀ ∘ extendGridVec θ₀_bnd θ_curr)
            (convectiveFlux u θ₀ ∘ extendGridVec θ₀_bnd θ_next) i -
          (1 / P_e_T) * cnSecondSpaceDiff h (extendGridVec θ₀_bnd θ_curr)
            (extendGridVec θ₀_bnd θ_next) i -
          cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
            (reactionVec M β E θ₀ θ_next η_next) i :=
  nonneg_discreteThermalMapG_iff_cn hM hh hk (1 / P_e_T) β E θ₀ (convectiveFlux u θ₀) θ₀_bnd
    θ_curr η_curr θ_next η_next

/-- Nodal equivalence between `discreteFuelMapQ ... i = 0` and the scalar Crank–Nicolson fuel
balance equation $2 \eta^{n+1}_m - k \Phi^{n+1}_m = 2 \eta^n_m + k \Phi^n_m$. -/
theorem discreteFuelMapQ_apply_eq_zero_iff (M : ℕ) (k β E θ₀ : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) (i : Fin M) :
    discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next i = 0 ↔
      2 * η_next i - k * dimlessReactionRate β E θ₀ (θ_next i) (η_next i) =
        2 * η_curr i + k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i) := by
  rw [discreteFuelMapQ_apply, sub_eq_zero]

/-- **Main fuel Crank–Nicolson scaling identity**: for $k \ne 0$, every component $i$ of
`discreteFuelMapQ` equals $2 k$ times the Crank–Nicolson discrete fuel residual. -/
theorem discreteFuelMapQ_eq_two_mul_k_cn (M : ℕ) {k : ℝ} (hk : k ≠ 0) (β E θ₀ : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) (i : Fin M) :
    discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next i =
      2 * k *
        (cnTimeDiff k η_curr η_next i -
          cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
            (reactionVec M β E θ₀ θ_next η_next) i) := by
  rw [discreteFuelMapQ_apply, cnTimeDiff_apply, cnReactionAvg_apply, reactionVec_apply,
    reactionVec_apply]
  field_simp
  ring

/-- **Main fuel Crank–Nicolson equation equivalence**: for $k \ne 0$, `discreteFuelMapQ = 0` holds
if and only if the Crank–Nicolson discrete fuel equation holds at every node
$i \in \mathrm{Fin}\,M$. -/
theorem discreteFuelMapQ_eq_zero_iff_cn (M : ℕ) {k : ℝ} (hk : k ≠ 0) (β E θ₀ : ℝ)
    (θ_curr η_curr θ_next η_next : Fin M → ℝ) :
    discreteFuelMapQ M k β E θ₀ θ_curr η_curr θ_next η_next = 0 ↔
      ∀ i : Fin M,
        cnTimeDiff k η_curr η_next i -
          cnReactionAvg (reactionVec M β E θ₀ θ_curr η_curr)
            (reactionVec M β E θ₀ θ_next η_next) i = 0 := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Pi.zero_apply, discreteFuelMapQ_eq_two_mul_k_cn M hk β E θ₀ θ_curr η_curr θ_next η_next i,
    mul_eq_zero, or_iff_right (mul_ne_zero two_ne_zero hk)]

/-! ### 5. Benchmark Constants and Standing-Assumption-Compliant Discrepancy Counterexamples -/

/-- Coarse benchmark number of spatial subintervals $M = 50$. -/
def benchmarkM : ℕ := 50

/-- Unfolding identity for `benchmarkM`. -/
lemma benchmarkM_def : benchmarkM = 50 := rfl

/-- Benchmark number of temporal subintervals $N = 10^5$ on $[0, 1]$. -/
def benchmarkHorizonN : ℕ := 100000

/-- Unfolding identity for `benchmarkHorizonN`. -/
lemma benchmarkHorizonN_def : benchmarkHorizonN = 100000 := rfl

/-- Benchmark time step size $k = \Delta t = 10^{-5}$. -/
noncomputable def benchmarkDt : ℝ := 1 / 100000

/-- Unfolding identity for `benchmarkDt`. -/
lemma benchmarkDt_def : benchmarkDt = 1 / 100000 := rfl

/-- Coarse benchmark spatial mesh width $h = 0.05 / 50 = 10^{-3}$ on $[0, 0.05]$. -/
noncomputable def benchmarkDx : ℝ := (1 / 20) / 50

/-- Unfolding identity for `benchmarkDx`. -/
lemma benchmarkDx_def : benchmarkDx = (1 / 20) / 50 := rfl

/-- Simplified value $1 / 1000$ of `benchmarkDx`. -/
lemma benchmarkDx_eq : benchmarkDx = 1 / 1000 := by
  norm_num [benchmarkDx_def]

/-- Benchmark thermal Péclet number $P_{e_T} = 1406$. -/
def benchmarkPeT : ℝ := 1406

/-- Unfolding identity for `benchmarkPeT`. -/
lemma benchmarkPeT_def : benchmarkPeT = 1406 := rfl

/-- Benchmark dimensionless pre-exponential reaction parameter $\beta = 7.44 \times 10^{10}$. -/
noncomputable def benchmarkBeta : ℝ := 7.44 * 10 ^ 10

/-- Unfolding identity for `benchmarkBeta`. -/
lemma benchmarkBeta_def : benchmarkBeta = 7.44 * 10 ^ 10 := rfl

/-- Benchmark dimensionless activation energy $E = 93.8$. -/
noncomputable def benchmarkE : ℝ := 93.8

/-- Unfolding identity for `benchmarkE`. -/
lemma benchmarkE_def : benchmarkE = 93.8 := rfl

/-- Benchmark dimensionless reservoir temperature $\theta_0 = 3.67$. -/
noncomputable def benchmarkTheta0 : ℝ := 3.67

/-- Unfolding identity for `benchmarkTheta0`. -/
lemma benchmarkTheta0_def : benchmarkTheta0 = 3.67 := rfl

/-- Benchmark dimensionless thermal wave velocity $u = 3.76$. -/
noncomputable def benchmarkU : ℝ := 3.76

/-- Unfolding identity for `benchmarkU`. -/
lemma benchmarkU_def : benchmarkU = 3.76 := rfl

/-- Literally printed interior thermal right-hand side carrying $+\lambda (F(\theta_{\mathrm{curr}}
(i + 1)) - F(\theta_{\mathrm{curr}}(i - 1)))$ instead of $-\lambda (F(\theta_{\mathrm{curr}}(i +
1)) - F(\theta_{\mathrm{curr}}(i - 1)))$ at an interior node $0 < i.1$ with $i.1 + 1 < M$. -/
noncomputable def printedInteriorThermalRhs {M : ℕ} (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ)
    (θ_curr η_curr : Fin M → ℝ) (i : Fin M) (hi₀ : 0 < i.1) (hlt : i.1 + 1 < M) : ℝ :=
  2 * μ * H * θ_curr ⟨i.1 - 1, by omega⟩ + (4 - 4 * μ * H) * θ_curr i +
    2 * μ * H * θ_curr ⟨i.1 + 1, hlt⟩ +
    lam * (F (θ_curr ⟨i.1 + 1, hlt⟩) - F (θ_curr ⟨i.1 - 1, by omega⟩)) +
    2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i)

/-- Unfolding identity for `printedInteriorThermalRhs`. -/
lemma printedInteriorThermalRhs_def {M : ℕ} (μ H lam k β E θ₀ : ℝ) (F : ℝ → ℝ)
    (θ_curr η_curr : Fin M → ℝ) (i : Fin M) (hi₀ : 0 < i.1) (hlt : i.1 + 1 < M) :
    printedInteriorThermalRhs μ H lam k β E θ₀ F θ_curr η_curr i hi₀ hlt =
      2 * μ * H * θ_curr ⟨i.1 - 1, by omega⟩ + (4 - 4 * μ * H) * θ_curr i +
        2 * μ * H * θ_curr ⟨i.1 + 1, hlt⟩ +
        lam * (F (θ_curr ⟨i.1 + 1, hlt⟩) - F (θ_curr ⟨i.1 - 1, by omega⟩)) +
        2 * k * dimlessReactionRate β E θ₀ (θ_curr i) (η_curr i) := rfl

/-- **Counterexample to the printed $+\lambda$ sign on the interior thermal right-hand side**:
under the exact benchmark parameters ($M = 50$, $h = 10^{-3}$, $k = 10^{-5}$, $H = 1 / 1406$,
$\mu = k / h^2$, $\lambda = k / h$, $F = \mathrm{convectiveFlux}\,3.76\,3.67$,
$\theta_{0,\mathrm{bnd}} = 0$), there exist nonnegative temperature vectors
$\theta_{\mathrm{curr}}, \theta_{\mathrm{next}}$ and physical fuel conversion vectors
$\eta_{\mathrm{curr}}, \eta_{\mathrm{next}} \in [0, 1]^M$ for which `0 ≤ discreteThermalMapG`
holds at every node (including interior node $i = 1$, $m = 2$) while the printed interior
inequality with $+\lambda [F_3^n - F_1^n]$ fails at $i = 1$. -/
theorem printed_interior_thermal_ineq_counterexample :
    let h := benchmarkDx
    let k := benchmarkDt
    let H := 1 / benchmarkPeT
    let μ := k / h ^ 2
    let lam := k / h
    let F := convectiveFlux benchmarkU benchmarkTheta0
    let i : Fin benchmarkM := ⟨1, by decide⟩
    ∃ θ_curr θ_next η_curr η_next : Fin benchmarkM → ℝ,
      (∀ j : Fin benchmarkM, 0 ≤ θ_curr j ∧ 0 ≤ θ_next j) ∧
      (∀ j : Fin benchmarkM,
        0 ≤ η_curr j ∧ η_curr j ≤ 1 ∧ 0 ≤ η_next j ∧ η_next j ≤ 1) ∧
      (∀ j : Fin benchmarkM,
        0 ≤ discreteThermalMapG benchmarkM μ H lam k
              benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ_curr η_curr θ_next η_next j) ∧
      0 ≤ discreteThermalMapG benchmarkM μ H lam k
            benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ_curr η_curr θ_next η_next i ∧
      ¬ (printedInteriorThermalRhs μ H lam k benchmarkBeta benchmarkE benchmarkTheta0 F
            θ_curr η_curr i (by decide) (by decide) ≤
          -2 * μ * H * θ_next ⟨0, by decide⟩ + (4 + 4 * μ * H) * θ_next i -
            2 * μ * H * θ_next ⟨2, by decide⟩ +
            lam * (F (θ_next ⟨2, by decide⟩) - F (θ_next ⟨0, by decide⟩)) -
            2 * k * dimlessReactionRate benchmarkBeta benchmarkE benchmarkTheta0
              (θ_next i) (η_next i)) := by
  intro h k H μ lam F i
  let θ : Fin benchmarkM → ℝ := fun j ↦ if 2 ≤ j.1 then 1 else 0
  let η : Fin benchmarkM → ℝ := fun _ ↦ 1
  have hM : 2 ≤ benchmarkM := by decide
  have hF0 : F 0 = 0 := convectiveFlux_zero benchmarkU benchmarkTheta0
  have hF1 : F 1 = 3.76 * (3.67 / (1 + 3.67) * 1) := by
    dsimp only [F]
    rw [convectiveFlux_def, unitConvectiveFlux_def, dimlessGasDensity_def,
      benchmarkU_def, benchmarkTheta0_def]
  have hμ : μ = 10 := by norm_num [μ, k, h, benchmarkDt_def, benchmarkDx_def]
  have hlam : lam = 1 / 100 := by norm_num [lam, k, h, benchmarkDt_def, benchmarkDx_def]
  have hH : H = 1 / 1406 := by norm_num [H, benchmarkPeT_def]
  have hall : ∀ j : Fin benchmarkM,
      0 ≤ discreteThermalMapG benchmarkM μ H lam k
            benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ η θ η j := by
    intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [discreteThermalMapG_apply_of_val_eq_zero hM μ H lam k
        benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ η θ η hj0]
      have hθj : θ j = 0 := by simp [θ, hj0]
      have hθ1 : θ ⟨1, by omega⟩ = 0 := by simp [θ]
      simp only [hθj, hθ1, η, dimlessReactionRate_one, hF0]
      norm_num
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with hlt | heq
      · rw [discreteThermalMapG_apply_of_interior μ H lam k
          benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ η θ η hjpos hlt]
        by_cases hj1 : j.1 = 1
        · have hprev : θ ⟨j.1 - 1, by omega⟩ = 0 := by simp [θ, hj1]
          have hcurr : θ j = 0 := by simp [θ, hj1]
          have hnext : θ ⟨j.1 + 1, hlt⟩ = 1 := by simp [θ, hj1]
          simp only [hprev, hcurr, hnext, η, dimlessReactionRate_one, hF0, hF1, hμ, hlam, hH]
          norm_num
        · by_cases hj2 : j.1 = 2
          · have hprev : θ ⟨j.1 - 1, by omega⟩ = 0 := by simp [θ, hj2]
            have hcurr : θ j = 1 := by simp [θ, hj2]
            have hnext : θ ⟨j.1 + 1, hlt⟩ = 1 := by simp [θ, hj2]
            simp only [hprev, hcurr, hnext, η, dimlessReactionRate_one, hF0, hF1, hμ, hlam, hH]
            norm_num
          · have hprev : θ ⟨j.1 - 1, by omega⟩ = 1 := by simp [θ]; omega
            have hcurr : θ j = 1 := by simp [θ]; omega
            have hnext : θ ⟨j.1 + 1, hlt⟩ = 1 := by simp [θ]; omega
            simp only [hprev, hcurr, hnext, η, dimlessReactionRate_one]
            linarith
      · rw [discreteThermalMapG_apply_of_val_add_one_eq hM μ H lam k
          benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ η θ η heq]
        have hbm : benchmarkM = 50 := benchmarkM_def
        have hj49 : j.1 = 49 := by omega
        have hprev : θ ⟨j.1 - 1, by omega⟩ = 1 := by simp [θ, hj49]
        have hcurr : θ j = 1 := by simp [θ, hj49]
        simp only [hprev, hcurr, η, dimlessReactionRate_one]
        linarith
  refine ⟨θ, θ, η, η, ?_, ?_, hall, hall i, ?_⟩
  · intro j
    constructor <;> · dsimp [θ]; split_ifs <;> norm_num
  · intro _
    dsimp [η]
    norm_num
  · rw [printedInteriorThermalRhs_def]
    have h0 : θ ⟨0, by decide⟩ = 0 := by simp [θ]
    have h1 : θ i = 0 := by simp [θ, i]
    have h2 : θ ⟨2, by decide⟩ = 1 := by simp [θ]
    have hprev_eq : (⟨i.1 - 1, by omega⟩ : Fin benchmarkM) = ⟨0, by decide⟩ := rfl
    have hnext_eq : (⟨i.1 + 1, by decide⟩ : Fin benchmarkM) = ⟨2, by decide⟩ := rfl
    rw [hprev_eq, hnext_eq]
    simp only [h0, h1, h2, η, dimlessReactionRate_one, hF0, hF1, hμ, hlam, hH]
    norm_num

/-- **Counterexample to the printed Courant formula $\lambda = h / h = 1$**: under the exact
benchmark parameters ($k = 10^{-5}$, $h = 10^{-3}$, so $k / h = 10^{-2} \ne 1 = h / h$), there
exist nonnegative temperature vectors $\theta_{\mathrm{curr}}, \theta_{\mathrm{next}}$ and physical
fuel conversion vectors $\eta_{\mathrm{curr}}, \eta_{\mathrm{next}} \in [0, 1]^M$ for which
`0 ≤ discreteThermalMapG` holds at every node with the true Courant ratio $\lambda = k / h$,
whereas `0 ≤ discreteThermalMapG` fails at node $i = 1$ ($m = 2$) under $\lambda = h / h$. -/
theorem printed_courant_one_counterexample :
    let h := benchmarkDx
    let k := benchmarkDt
    let H := 1 / benchmarkPeT
    let μ := k / h ^ 2
    let F := convectiveFlux benchmarkU benchmarkTheta0
    let i : Fin benchmarkM := ⟨1, by decide⟩
    k / h ≠ h / h ∧
    ∃ θ_curr θ_next η_curr η_next : Fin benchmarkM → ℝ,
      (∀ j : Fin benchmarkM, 0 ≤ θ_curr j ∧ 0 ≤ θ_next j) ∧
      (∀ j : Fin benchmarkM,
        0 ≤ η_curr j ∧ η_curr j ≤ 1 ∧ 0 ≤ η_next j ∧ η_next j ≤ 1) ∧
      (∀ j : Fin benchmarkM,
        0 ≤ discreteThermalMapG benchmarkM μ H (k / h) k
              benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ_curr η_curr θ_next η_next j) ∧
      ¬ (0 ≤ discreteThermalMapG benchmarkM μ H (h / h) k
              benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ_curr η_curr θ_next η_next i) := by
  intro h k H μ F i
  have hkh : k / h = 1 / 100 := by norm_num [k, h, benchmarkDt_def, benchmarkDx_def]
  have hhh : h / h = 1 := by norm_num [h, benchmarkDx_def]
  refine ⟨by linarith, ?_⟩
  let θ_curr : Fin benchmarkM → ℝ := fun _ ↦ 0
  let θ_next : Fin benchmarkM → ℝ := fun j ↦ if j.1 = 0 then 1 else 1 / 10
  let η : Fin benchmarkM → ℝ := fun _ ↦ 1
  have hM : 2 ≤ benchmarkM := by decide
  have hF0 : F 0 = 0 := convectiveFlux_zero benchmarkU benchmarkTheta0
  have hF1 : F 1 = 3.76 * (3.67 / (1 + 3.67) * 1) := by
    dsimp only [F]
    rw [convectiveFlux_def, unitConvectiveFlux_def, dimlessGasDensity_def,
      benchmarkU_def, benchmarkTheta0_def]
  have hF10 : F (1 / 10) = 3.76 * (3.67 / (1 / 10 + 3.67) * (1 / 10)) := by
    dsimp only [F]
    rw [convectiveFlux_def, unitConvectiveFlux_def, dimlessGasDensity_def,
      benchmarkU_def, benchmarkTheta0_def]
  have hμ : μ = 10 := by norm_num [μ, k, h, benchmarkDt_def, benchmarkDx_def]
  have hH : H = 1 / 1406 := by norm_num [H, benchmarkPeT_def]
  refine ⟨θ_curr, θ_next, η, η, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨le_rfl, ?_⟩
    dsimp [θ_next]; split_ifs <;> norm_num
  · intro _
    dsimp [η]; norm_num
  · intro j
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
    · rw [discreteThermalMapG_apply_of_val_eq_zero hM μ H (k / h) k
        benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ_curr η θ_next η hj0]
      have hn0 : θ_next j = 1 := by simp [θ_next, hj0]
      have hn1 : θ_next ⟨1, by omega⟩ = 1 / 10 := by simp [θ_next]
      simp only [θ_curr, hn0, hn1, η, dimlessReactionRate_one, hF0, hF10, hμ, hH, hkh]
      norm_num
    · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt j.2) with hlt | heq
      · rw [discreteThermalMapG_apply_of_interior μ H (k / h) k
          benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ_curr η θ_next η hjpos hlt]
        by_cases hj1 : j.1 = 1
        · have hprev : θ_next ⟨j.1 - 1, by omega⟩ = 1 := by simp [θ_next, hj1]
          have hcurr : θ_next j = 1 / 10 := by simp [θ_next, hj1]
          have hnext : θ_next ⟨j.1 + 1, hlt⟩ = 1 / 10 := by simp [θ_next, hj1]
          simp only [θ_curr, hprev, hcurr, hnext, η, dimlessReactionRate_one, hF0, hF1, hF10,
            hμ, hH, hkh]
          norm_num
        · have hprev : θ_next ⟨j.1 - 1, by omega⟩ = 1 / 10 := by simp [θ_next]; omega
          have hcurr : θ_next j = 1 / 10 := by simp [θ_next]; omega
          have hnext : θ_next ⟨j.1 + 1, hlt⟩ = 1 / 10 := by simp [θ_next]
          simp only [θ_curr, hprev, hcurr, hnext, η, dimlessReactionRate_one, hF0, hμ, hH, hkh]
          norm_num
      · rw [discreteThermalMapG_apply_of_val_add_one_eq hM μ H (k / h) k
          benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ_curr η θ_next η heq]
        have hbm : benchmarkM = 50 := benchmarkM_def
        have hj49 : j.1 = 49 := by omega
        have hprev : θ_next ⟨j.1 - 1, by omega⟩ = 1 / 10 := by simp [θ_next, hj49]
        have hcurr : θ_next j = 1 / 10 := by simp [θ_next, hj49]
        simp only [θ_curr, hprev, hcurr, η, dimlessReactionRate_one, hμ, hH]
        norm_num
  · rw [discreteThermalMapG_apply_of_interior μ H (h / h) k
      benchmarkBeta benchmarkE benchmarkTheta0 F 0 θ_curr η θ_next η (by decide) (by decide)]
    have hprev : θ_next ⟨i.1 - 1, by omega⟩ = 1 := by simp [θ_next, i]
    have hcurr : θ_next i = 1 / 10 := by simp [θ_next, i]
    have hnext : θ_next ⟨i.1 + 1, by decide⟩ = 1 / 10 := by simp [θ_next, i]
    simp only [θ_curr, hprev, hcurr, hnext, η, dimlessReactionRate_one, hF0, hF1, hF10,
      hμ, hH, hhh]
    norm_num

/-- **Counterexample to the superscript slip $LD(\theta^n, \eta^{n+1})$ and
$LDQ(\theta^n, \eta^{n+1})$**: under the exact benchmark parameters, there exist physical profiles
$\theta_{\mathrm{curr}}, \eta_{\mathrm{curr}}, \eta_{\mathrm{next}} \in [0, 1]^M$ for which both
`thermalRhsLD ... θ_curr η_next ≠ thermalRhsLD ... θ_curr η_curr` and
`fuelRhsLDQ ... θ_curr η_next ≠ fuelRhsLDQ ... θ_curr η_curr`. -/
theorem printed_step2_superscript_counterexample :
    let h := benchmarkDx
    let k := benchmarkDt
    let H := 1 / benchmarkPeT
    let μ := k / h ^ 2
    let lam := k / h
    let F := convectiveFlux benchmarkU benchmarkTheta0
    ∃ θ_curr η_curr η_next : Fin benchmarkM → ℝ,
      (∀ j : Fin benchmarkM,
        0 ≤ θ_curr j ∧ θ_curr j ≤ 1 ∧
        0 ≤ η_curr j ∧ η_curr j ≤ 1 ∧
        0 ≤ η_next j ∧ η_next j ≤ 1) ∧
      thermalRhsLD benchmarkM μ H lam k benchmarkBeta benchmarkE benchmarkTheta0 F 0
          θ_curr η_next ≠
        thermalRhsLD benchmarkM μ H lam k benchmarkBeta benchmarkE benchmarkTheta0 F 0
          θ_curr η_curr ∧
      fuelRhsLDQ benchmarkM k benchmarkBeta benchmarkE benchmarkTheta0 θ_curr η_next ≠
        fuelRhsLDQ benchmarkM k benchmarkBeta benchmarkE benchmarkTheta0 θ_curr η_curr := by
  intro h k H μ lam F
  let θ_curr : Fin benchmarkM → ℝ := fun _ ↦ 0
  let η_curr : Fin benchmarkM → ℝ := fun _ ↦ 0
  let η_next : Fin benchmarkM → ℝ := fun _ ↦ 1 / 2
  let i₀ : Fin benchmarkM := ⟨0, by decide⟩
  have hψ_pos : 0 < arrheniusFactor benchmarkBeta benchmarkE benchmarkTheta0 0 :=
    arrheniusFactor_pos (by norm_num [benchmarkBeta_def]) benchmarkE benchmarkTheta0 0
  have hk_pos : 0 < k := by norm_num [k, benchmarkDt_def]
  have hkψ_lt : k * arrheniusFactor benchmarkBeta benchmarkE benchmarkTheta0 0 < 2 := by
    dsimp only [k]
    rw [arrheniusFactor_def, benchmarkDt_def, benchmarkBeta_def, benchmarkE_def,
      benchmarkTheta0_def]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hpow : (2 : ℝ) ^ 25 ≤ Real.exp 25 := by
      calc
        (2 : ℝ) ^ 25 ≤ (Real.exp 1) ^ 25 := pow_le_pow_left₀ (by norm_num) h2 25
        _ = Real.exp (25 * 1) := (Real.exp_nat_mul 1 25).symm
        _ = Real.exp 25 := by ring_nf
    have hexp_lt : Real.exp (-93.8 / (0 + 3.67)) < Real.exp (-25) :=
      Real.exp_lt_exp.mpr (by norm_num)
    have hexp_inv : Real.exp (-25) ≤ (1 : ℝ) / (2 ^ 25 : ℝ) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (by positivity) hpow
    have hbound : Real.exp (-93.8 / (0 + 3.67)) < (1 : ℝ) / (2 ^ 25 : ℝ) :=
      hexp_lt.trans_le hexp_inv
    calc
      1 / 100000 * (7.44 * 10 ^ 10 * Real.exp (-93.8 / (0 + 3.67)))
          < 1 / 100000 * (7.44 * 10 ^ 10 * ((1 : ℝ) / (2 ^ 25 : ℝ))) := by nlinarith
      _ < 2 := by norm_num
  refine ⟨θ_curr, η_curr, η_next, ?_, ?_, ?_⟩
  · intro _
    dsimp [θ_curr, η_curr, η_next]
    norm_num
  · intro heq
    have hi := congrFun heq i₀
    simp only [thermalRhsLD_apply, θ_curr, η_curr, η_next,
      dimlessReactionRate_eq_arrheniusFactor_mul] at hi
    nlinarith
  · intro heq
    have hi := congrFun heq i₀
    simp only [fuelRhsLDQ_apply, θ_curr, η_curr, η_next,
      dimlessReactionRate_eq_arrheniusFactor_mul] at hi
    nlinarith

end Papers.arxiv_2409_19502
