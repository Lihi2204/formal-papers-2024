module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brooks A. Butler, Philip E. Paré,
   "Resilience to Non-Compliance in Coupled Cooperating Systems", arXiv:2410.16280,
   https://arxiv.org/abs/2410.16280v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2410_16280.CollaborativeSafety

import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Constrained Capability Optimization, Boundary Maximizers, and the Resilience Boundary

This module formalizes constrained safety-capability optimization, outgoing-neighbor allowable
control sets, boundary and box uniqueness of true-safety maximizers, asymptotic convergence of
communicated capability maximizers, and the exact resilience boundary under standard Lean axioms
for coupled control-affine multi-agent networks.

## Mathematical overview

1. **Capability and true-safety programs**: for linear comparison functions $\eta_i(z) = \eta_i z$
   and $\kappa_i(z) = \kappa_i z$ with $\nu_i = \eta_i + \kappa_i$, maximizing
   $c_i(\mathbf{x}_i^+, u_i)$ is equivalent to maximizing `quadCapabilityObjective`
   (`baseCapabilityObjective` plus $\nu_i \langle \mathcal{L}_{g_i} h_i(x_i), u_i
   \rangle_{\mathbb{R}}$), and maximizing $\psi_i^1(\mathbf{x}_i, u_i)$ is equivalent to maximizing
   `trueSafetyObjective`. We also formalize `AllEntriesNonzero`, `outNeighborHalfSpace`, and
   `allowableControlSet`.
2. **Boundary location, box uniqueness, 1D reduction, and counterexamples**: when
   $\|\mathcal{L}_{g_i} h_i(x_i)\| > 0$, every maximizer of `trueSafetyObjective` lies in
   `frontier Ubar`, and compact nonempty control sets admit a frontier maximizer. On
   `boxControlSet`, `AllEntriesNonzero` gives a quantitative linear growth bound and unique
   maximizer `boxTrueMaximizer`, applying automatically to nonempty compact convex allowable sets
   when $M_i = 1$. Two concrete networks witness non-existence on unbounded closed sets and
   non-uniqueness on coupled 2D polytopes.
3. **Asymptotic convergence and exact resilience boundary**: on any compact set with a unique
   true-safety maximizer $u_i^*$, communicated maximizers $u_i^c(\nu_i)$ converge to $u_i^*$ as
   $\nu_i \to \infty$. Via `resilienceRatioSet` and `resilienceBoundary`, on any box under
   `LocallyLipschitz d` and `AllEntriesNonzero`, $\nu_i^*$ is finite, nonnegative, and the least
   $\nu_i \ge 0$ where $u_i^*$ maximizes `quadCapabilityObjective`, with $u_i^c = u_i^*$ for all
   $\nu_i > \nu_i^*$. A unit-disk witness shows no finite threshold need exist on smooth domains.

## Main declarations

* `Papers.arxiv_2410_16280.quadCapabilityObjective`,
  `Papers.arxiv_2410_16280.baseCapabilityObjective`,
  `Papers.arxiv_2410_16280.trueSafetyObjective`,
  `Papers.arxiv_2410_16280.isMaxOn_nodeCapability_linear_iff_quadCapabilityObjective`,
  `Papers.arxiv_2410_16280.exists_isMaxOn_quadCapabilityObjective`,
  `Papers.arxiv_2410_16280.isMaxOn_psi1_iff_trueSafetyObjective`
* `Papers.arxiv_2410_16280.AllEntriesNonzero`, `Papers.arxiv_2410_16280.outNeighborHalfSpace`,
  `Papers.arxiv_2410_16280.allowableControlSet`,
  `Papers.arxiv_2410_16280.isClosed_allowableControlSet`,
  `Papers.arxiv_2410_16280.isCompact_allowableControlSet`,
  `Papers.arxiv_2410_16280.convex_allowableControlSet`
* `Papers.arxiv_2410_16280.mem_frontier_of_isMaxOn_trueSafetyObjective`,
  `Papers.arxiv_2410_16280.exists_mem_frontier_isMaxOn_trueSafetyObjective`,
  `Papers.arxiv_2410_16280.boxControlSet`, `Papers.arxiv_2410_16280.boxTrueMaximizer`,
  `Papers.arxiv_2410_16280.minAbsEntry`,
  `Papers.arxiv_2410_16280.inner_lieActuationH_sub_boxTrueMaximizer_ge`,
  `Papers.arxiv_2410_16280.existsUnique_isMaxOn_trueSafetyObjective_of_box`,
  `Papers.arxiv_2410_16280.allowableControlSet_eq_boxControlSet_of_dim_one`,
  `Papers.arxiv_2410_16280.existsUnique_isMaxOn_trueSafetyObjective_allowable_dim_one`,
  `Papers.arxiv_2410_16280.counterexample_lemma1_unbounded_closed`,
  `Papers.arxiv_2410_16280.counterexample_lemma1_polytope_nonunique`
* `Papers.arxiv_2410_16280.tendsto_quadMaximizer_atTop`,
  `Papers.arxiv_2410_16280.resilienceRatioSet`, `Papers.arxiv_2410_16280.resilienceBoundary`,
  `Papers.arxiv_2410_16280.bddAbove_resilienceRatioSet_of_box`,
  `Papers.arxiv_2410_16280.resilienceBoundary_nonneg_of_box`,
  `Papers.arxiv_2410_16280.isLeast_resilienceBoundary_of_box`,
  `Papers.arxiv_2410_16280.eq_uStar_of_isMaxOn_of_gt_resilienceBoundary_of_box`,
  `Papers.arxiv_2410_16280.counterexample_lemma2_smooth_disk_no_finite_threshold`

## Source correspondence

* `main.tex`, `\label{sec:resiliance}`:
  - `\label{assumne:linear_class_K}`, Eq. (17), `\label{eq:max_prob_quad}` (Eq. 18):
    `quadCapabilityObjective`, `baseCapabilityObjective`, `quadCapabilityObjective_eq_base_add_nu`,
    `nodeCapability_linear_eq_const_add_quadCapabilityObjective`,
    `isMaxOn_nodeCapability_linear_iff_quadCapabilityObjective`,
    `exists_isMaxOn_quadCapabilityObjective`.
  - `\label{assume:U_i_closed}`, `\label{eq:max_prob_true}` (Eq. 19),
    `\label{assume:non-zero_L_gihi}`: `trueSafetyObjective`,
    `isMaxOn_psi1_iff_trueSafetyObjective`, `AllEntriesNonzero`, `AllEntriesNonzero.norm_pos`,
    `outNeighborHalfSpace`, `allowableControlSet`, `isClosed_allowableControlSet`,
    `isCompact_allowableControlSet`, `convex_allowableControlSet`.
  - `\label{lem:unique_max}`, `\label{eq:u_i_m-star}` (Eq. 20):
    `mem_frontier_of_isMaxOn_trueSafetyObjective`,
    `exists_mem_frontier_isMaxOn_trueSafetyObjective`, `boxControlSet`, `boxTrueMaximizer`,
    `minAbsEntry`, `inner_lieActuationH_sub_boxTrueMaximizer_ge`,
    `existsUnique_isMaxOn_trueSafetyObjective_of_box`,
    `allowableControlSet_eq_boxControlSet_of_dim_one`,
    `existsUnique_isMaxOn_trueSafetyObjective_allowable_dim_one`.
  - `\label{lem:nu_star}`, `\label{eq:argmax_true}` (Eq. 21), `\label{eq:argmax_quad}` (Eq. 22),
    and line 406 ($\nu_i^*$): `tendsto_quadMaximizer_atTop`, `resilienceRatioSet`,
    `resilienceBoundary`, `bddAbove_resilienceRatioSet_of_box`, `resilienceBoundary_nonneg_of_box`,
    `isLeast_resilienceBoundary_of_box`, `eq_uStar_of_isMaxOn_of_gt_resilienceBoundary_of_box`.

## Formalization Notes

* `\label{lem:unique_max}` (`arXiv:2410.16280v1`): merely closed $\mathcal{U}_i$ permits unbounded
  half-lines with no maximizer (`counterexample_lemma1_unbounded_closed`), and outgoing-neighbor
  half-spaces on a compact box in dimension $M_i \ge 2$ can cut non-product polytopes with multiple
  maximizers under `AllEntriesNonzero` (`counterexample_lemma1_polytope_nonunique`). Existence holds
  on compact sets and uniqueness holds on boxes (automatically when $M_i = 1$).
* `\label{lem:nu_star}` and line 406 (`arXiv:2410.16280v1`): asymptotic convergence
  $u_i^c(\nu_i) \to u_i^*$ holds on any compact allowable set (`tendsto_quadMaximizer_atTop`), while
  finite-$\nu_i^*$ attainment holds on boxes (`isLeast_resilienceBoundary_of_box`) and can fail on
  smooth strictly convex domains (`counterexample_lemma2_smooth_disk_no_finite_threshold`).
-/

@[expose] public section

namespace Papers.arxiv_2410_16280

open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

/-! ### 1. Constrained Capability Optimization and Allowable Control Sets -/

section CapabilityPrograms

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Constrained nonlinear-quadratic capability objective
$u_i^\top Q_i(x_i) u_i + \langle q_i(\mathbf{x}_i) + \nu_i \mathcal{L}_{g_i} h_i(x_i), u_i
\rangle_{\mathbb{R}} + \langle \mathcal{L}_{g_i} h_i(x_i), d(u_i) \rangle_{\mathbb{R}}$. -/
noncomputable def quadCapabilityObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (ν_i : ℝ) (u_i : ControlVec M i) : ℝ :=
  quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) u_i +
    ⟪crossLinearTerm net i h_i x1 + ν_i • lieActuationH net i h_i x1.ofLp.1, u_i⟫_ℝ +
    ⟪lieActuationH net i h_i x1.ofLp.1, d u_i⟫_ℝ
/-- Definitional unfolding of `quadCapabilityObjective`. -/
theorem quadCapabilityObjective_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (ν_i : ℝ) (u_i : ControlVec M i) :
    quadCapabilityObjective net i h_i d x1 ν_i u_i =
      quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) u_i +
        ⟪crossLinearTerm net i h_i x1 + ν_i • lieActuationH net i h_i x1.ofLp.1, u_i⟫_ℝ +
        ⟪lieActuationH net i h_i x1.ofLp.1, d u_i⟫_ℝ := rfl

/-- Gain-independent base part $u_i^\top Q_i(x_i) u_i + \langle q_i(\mathbf{x}_i), u_i
\rangle_{\mathbb{R}} + \langle \mathcal{L}_{g_i} h_i(x_i), d(u_i) \rangle_{\mathbb{R}}$. -/
noncomputable def baseCapabilityObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (u_i : ControlVec M i) : ℝ :=
  quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) u_i +
    ⟪crossLinearTerm net i h_i x1, u_i⟫_ℝ + ⟪lieActuationH net i h_i x1.ofLp.1, d u_i⟫_ℝ
/-- Definitional unfolding of `baseCapabilityObjective`. -/
theorem baseCapabilityObjective_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (u_i : ControlVec M i) :
    baseCapabilityObjective net i h_i d x1 u_i =
      quadFormEval (lieActuationSqH net i h_i x1.ofLp.1) u_i +
        ⟪crossLinearTerm net i h_i x1, u_i⟫_ℝ + ⟪lieActuationH net i h_i x1.ofLp.1, d u_i⟫_ℝ := rfl

/-- Separation of `quadCapabilityObjective` into `baseCapabilityObjective` plus
$\nu_i \langle \mathcal{L}_{g_i} h_i(x_i), u_i \rangle_{\mathbb{R}}$. -/
theorem quadCapabilityObjective_eq_base_add_nu (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (ν_i : ℝ) (u_i : ControlVec M i) :
    quadCapabilityObjective net i h_i d x1 ν_i u_i =
      baseCapabilityObjective net i h_i d x1 u_i +
        ν_i * ⟪lieActuationH net i h_i x1.ofLp.1, u_i⟫_ℝ := by
  simp only [quadCapabilityObjective, baseCapabilityObjective, inner_add_left, real_inner_smul_left]
  ring

/-- Relation between `nodeCapability` under linear comparison functions $\eta(z) = \eta_i z$,
$\kappa(z) = \kappa_i z$ and `quadCapabilityObjective` at $\nu_i = \eta_i + \kappa_i$. -/
theorem nodeCapability_linear_eq_const_add_quadCapabilityObjective
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ)
    (x2 : TwoHopState net.edges N i) (u_i : ControlVec M i) :
    nodeCapability net i h_i d (fun z ↦ η_i * z) (fun z ↦ κ_i * z) x2 u_i =
      ((∑ j : inNeighbors net.edges i, neighborLieDriftH net i h_i x2 j) +
        lieDriftSqH net i h_i x2.ofLp.1 + κ_i * η_i * h_i x2.ofLp.1.ofLp.1 +
        (η_i + κ_i) * lieDriftH net i h_i x2.ofLp.1) +
        quadCapabilityObjective net i h_i d x2.ofLp.1 (η_i + κ_i) u_i := by
  rw [nodeCapability_linear, quadCapabilityObjective_def]; ring

/-- Maximizing `nodeCapability` over `Ubar` for linear comparison functions $\eta(z) = \eta_i z$,
$\kappa(z) = \kappa_i z$ is equivalent to maximizing `quadCapabilityObjective` at
$\nu_i = \eta_i + \kappa_i$. -/
theorem isMaxOn_nodeCapability_linear_iff_quadCapabilityObjective
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (d : ControlVec M i → ControlVec M i) (η_i κ_i : ℝ)
    (x2 : TwoHopState net.edges N i) (Ubar : Set (ControlVec M i)) (u_i : ControlVec M i) :
    IsMaxOn (nodeCapability net i h_i d (fun z ↦ η_i * z) (fun z ↦ κ_i * z) x2) Ubar u_i ↔
      IsMaxOn (quadCapabilityObjective net i h_i d x2.ofLp.1 (η_i + κ_i)) Ubar u_i := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal,
    nodeCapability_linear_eq_const_add_quadCapabilityObjective, add_le_add_iff_left]

/-- Continuity of `baseCapabilityObjective` under `LocallyLipschitz d`. -/
theorem continuous_baseCapabilityObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (x1 : OneHopState net.edges N i) (hd : LocallyLipschitz d) :
    Continuous (baseCapabilityObjective net i h_i d x1) :=
  ((continuous_quadFormEval _).add (continuous_const.inner continuous_id)).add
    (continuous_const.inner hd.continuous)

/-- Continuity of `quadCapabilityObjective` under `LocallyLipschitz d`. -/
theorem continuous_quadCapabilityObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (x1 : OneHopState net.edges N i) (ν_i : ℝ) (hd : LocallyLipschitz d) :
    Continuous (quadCapabilityObjective net i h_i d x1 ν_i) :=
  ((continuous_quadFormEval _).add (continuous_const.inner continuous_id)).add
    (continuous_const.inner hd.continuous)

/-- Attainment of a maximizer for `quadCapabilityObjective` on any nonempty compact `Ubar` under
`LocallyLipschitz d`. -/
theorem exists_isMaxOn_quadCapabilityObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (x1 : OneHopState net.edges N i) (ν_i : ℝ) {Ubar : Set (ControlVec M i)}
    (hcomp : IsCompact Ubar) (hne : Ubar.Nonempty) (hd : LocallyLipschitz d) :
    ∃ u_c ∈ Ubar, IsMaxOn (quadCapabilityObjective net i h_i d x1 ν_i) Ubar u_c :=
  hcomp.exists_isMaxOn hne (continuous_quadCapabilityObjective net i h_i x1 ν_i hd).continuousOn

/-- Linear true-safety objective $\langle \mathcal{L}_{g_i} h_i(x_i), u_i \rangle_{\mathbb{R}}$
isolating the local control contribution to $\psi_i^1(\mathbf{x}_i, u_i)$. -/
noncomputable def trueSafetyObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) (u_i : ControlVec M i) : ℝ :=
  ⟪lieActuationH net i h_i x_i, u_i⟫_ℝ
/-- Definitional unfolding of `trueSafetyObjective`. -/
theorem trueSafetyObjective_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) (u_i : ControlVec M i) :
    trueSafetyObjective net i h_i x_i u_i = ⟪lieActuationH net i h_i x_i, u_i⟫_ℝ := rfl
/-- Continuity of `trueSafetyObjective`. -/
theorem continuous_trueSafetyObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) :
    Continuous (trueSafetyObjective net i h_i x_i) := continuous_const.inner continuous_id

/-- Decomposition of $\psi_i^1(\mathbf{x}_i, u_i)$ into `trueSafetyObjective` plus a control-free
drift and barrier offset. -/
theorem psi1_eq_trueSafetyObjective_add (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ)
    (x1 : OneHopState net.edges N i) (u_i : ControlVec M i) :
    psi1 net i h_i η_i x1 u_i = trueSafetyObjective net i h_i x1.ofLp.1 u_i +
      (lieDriftH net i h_i x1 + η_i (h_i x1.ofLp.1)) := by
  change (lieDriftH net i h_i x1 + ⟪lieActuationH net i h_i x1.ofLp.1, u_i⟫_ℝ) +
      η_i (h_i x1.ofLp.1) =
    ⟪lieActuationH net i h_i x1.ofLp.1, u_i⟫_ℝ + (lieDriftH net i h_i x1 + η_i (h_i x1.ofLp.1))
  ring

/-- Maximizing $\psi_i^1(\mathbf{x}_i, u_i)$ over `Ubar` is equivalent to maximizing
`trueSafetyObjective` over `Ubar`. -/
theorem isMaxOn_psi1_iff_trueSafetyObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (η_i : ℝ → ℝ) (x1 : OneHopState net.edges N i)
    (Ubar : Set (ControlVec M i)) (u_i : ControlVec M i) :
    IsMaxOn (psi1 net i h_i η_i x1) Ubar u_i ↔
      IsMaxOn (trueSafetyObjective net i h_i x1.ofLp.1) Ubar u_i := by
  simp only [IsMaxOn, IsMaxFilter, Filter.eventually_principal,
    psi1_eq_trueSafetyObjective_add, add_le_add_iff_right]

/-- Componentwise nonvanishing condition $v_m \ne 0$ for all $m$ on $v \in \mathbb{R}^d$. -/
def AllEntriesNonzero {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) : Prop := ∀ m : Fin d, v m ≠ 0
/-- Definitional unfolding of `AllEntriesNonzero`. -/
theorem allEntriesNonzero_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    AllEntriesNonzero v = (∀ m : Fin d, v m ≠ 0) := rfl
@[simp, grind =]
theorem allEntriesNonzero_iff {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    AllEntriesNonzero v ↔ ∀ m : Fin d, v m ≠ 0 := Iff.rfl
/-- In positive dimension $d > 0$, `AllEntriesNonzero v` implies $0 < \|v\|$. -/
theorem AllEntriesNonzero.norm_pos {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    (hd : 0 < d) (hv : AllEntriesNonzero v) : 0 < ‖v‖ :=
  norm_pos_iff.mpr fun hv0 ↦ hv ⟨0, hd⟩ (by rw [hv0, PiLp.zero_apply])
/-- Typeclass variant of `AllEntriesNonzero.norm_pos` under `[NeZero d]`. -/
theorem AllEntriesNonzero.norm_pos_of_neZero {d : ℕ} [NeZero d]
    {v : EuclideanSpace ℝ (Fin d)} (hv : AllEntriesNonzero v) : 0 < ‖v‖ :=
  hv.norm_pos (NeZero.pos d)

/-- Closed half-space $\overline{\mathcal{U}}_{ki} = \{u_i : \langle a_{ki}(\mathbf{x}_k), u_i
\rangle_{\mathbb{R}} + \bar{c}_{ki} + \delta_{ki} \ge 0\}$ imposed by $k \in \mathcal{N}_i^-$. -/
noncomputable def outNeighborHalfSpace (net : ControlAffineNetwork n N M) (i : Fin n)
    (k : outNeighbors net.edges i) (h_k : NodeState N k.1 → ℝ)
    (x1_k : OneHopState net.edges N k.1) (cBar_ki δ_ki : ℝ) : Set (ControlVec M i) :=
  {u_i | 0 ≤ ⟪neighborControlEffect net k.1 h_k x1_k
      ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩, u_i⟫_ℝ + cBar_ki + δ_ki}
/-- Definitional unfolding of `outNeighborHalfSpace`. -/
theorem outNeighborHalfSpace_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (k : outNeighbors net.edges i) (h_k : NodeState N k.1 → ℝ)
    (x1_k : OneHopState net.edges N k.1) (cBar_ki δ_ki : ℝ) :
    outNeighborHalfSpace net i k h_k x1_k cBar_ki δ_ki =
      {u_i | 0 ≤ ⟪neighborControlEffect net k.1 h_k x1_k
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩, u_i⟫_ℝ + cBar_ki + δ_ki} := rfl
@[simp, grind =]
theorem mem_outNeighborHalfSpace_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (k : outNeighbors net.edges i) (h_k : NodeState N k.1 → ℝ)
    (x1_k : OneHopState net.edges N k.1) (cBar_ki δ_ki : ℝ) {u_i : ControlVec M i} :
    u_i ∈ outNeighborHalfSpace net i k h_k x1_k cBar_ki δ_ki ↔
      0 ≤ ⟪neighborControlEffect net k.1 h_k x1_k
          ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩, u_i⟫_ℝ + cBar_ki + δ_ki := Iff.rfl
/-- Every outgoing-neighbor half-space `outNeighborHalfSpace` is closed. -/
theorem isClosed_outNeighborHalfSpace (net : ControlAffineNetwork n N M) (i : Fin n)
    (k : outNeighbors net.edges i) (h_k : NodeState N k.1 → ℝ)
    (x1_k : OneHopState net.edges N k.1) (cBar_ki δ_ki : ℝ) :
    IsClosed (outNeighborHalfSpace net i k h_k x1_k cBar_ki δ_ki) :=
  isClosed_le continuous_const
    (((continuous_const.inner continuous_id).add continuous_const).add continuous_const)
/-- Every outgoing-neighbor half-space `outNeighborHalfSpace` is convex. -/
theorem convex_outNeighborHalfSpace (net : ControlAffineNetwork n N M) (i : Fin n)
    (k : outNeighbors net.edges i) (h_k : NodeState N k.1 → ℝ)
    (x1_k : OneHopState net.edges N k.1) (cBar_ki δ_ki : ℝ) :
    Convex ℝ (outNeighborHalfSpace net i k h_k x1_k cBar_ki δ_ki) := by
  intro u hu w hw a b ha hb hab
  simp only [mem_outNeighborHalfSpace_iff] at hu hw ⊢
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hsum : a * (cBar_ki + δ_ki) + b * (cBar_ki + δ_ki) = cBar_ki + δ_ki := by
    rw [← add_mul, hab, one_mul]
  linarith [mul_nonneg ha hu, mul_nonneg hb hw]

/-- Allowable control set $\overline{\mathcal{U}}_i = \mathcal{U}_i \cap \bigcap_{k \in
\mathcal{N}_i^-} \overline{\mathcal{U}}_{ki}$ returned by collaborative safety negotiation. -/
noncomputable def allowableControlSet (net : ControlAffineNetwork n N M) (i : Fin n)
    (U_i : Set (ControlVec M i)) (h_out : (k : outNeighbors net.edges i) → NodeState N k.1 → ℝ)
    (x1_out : (k : outNeighbors net.edges i) → OneHopState net.edges N k.1)
    (cBar_out δ_out : outNeighbors net.edges i → ℝ) : Set (ControlVec M i) :=
  U_i ∩ ⋂ k : outNeighbors net.edges i,
    outNeighborHalfSpace net i k (h_out k) (x1_out k) (cBar_out k) (δ_out k)
/-- Definitional unfolding of `allowableControlSet`. -/
theorem allowableControlSet_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (U_i : Set (ControlVec M i)) (h_out : (k : outNeighbors net.edges i) → NodeState N k.1 → ℝ)
    (x1_out : (k : outNeighbors net.edges i) → OneHopState net.edges N k.1)
    (cBar_out δ_out : outNeighbors net.edges i → ℝ) :
    allowableControlSet net i U_i h_out x1_out cBar_out δ_out =
      U_i ∩ ⋂ k : outNeighbors net.edges i,
        outNeighborHalfSpace net i k (h_out k) (x1_out k) (cBar_out k) (δ_out k) := rfl
@[simp, grind =]
theorem mem_allowableControlSet_iff (net : ControlAffineNetwork n N M) (i : Fin n)
    (U_i : Set (ControlVec M i)) (h_out : (k : outNeighbors net.edges i) → NodeState N k.1 → ℝ)
    (x1_out : (k : outNeighbors net.edges i) → OneHopState net.edges N k.1)
    (cBar_out δ_out : outNeighbors net.edges i → ℝ) {u_i : ControlVec M i} :
    u_i ∈ allowableControlSet net i U_i h_out x1_out cBar_out δ_out ↔
      u_i ∈ U_i ∧ ∀ k : outNeighbors net.edges i,
        0 ≤ ⟪neighborControlEffect net k.1 (h_out k) (x1_out k)
            ⟨i, mem_inNeighbors_iff_mem_outNeighbors.mpr k.2⟩, u_i⟫_ℝ +
          cBar_out k + δ_out k := by simp [allowableControlSet]
/-- If `U_i` is closed, then `allowableControlSet` is closed. -/
theorem isClosed_allowableControlSet (net : ControlAffineNetwork n N M) (i : Fin n)
    {U_i : Set (ControlVec M i)} (hU : IsClosed U_i)
    (h_out : (k : outNeighbors net.edges i) → NodeState N k.1 → ℝ)
    (x1_out : (k : outNeighbors net.edges i) → OneHopState net.edges N k.1)
    (cBar_out δ_out : outNeighbors net.edges i → ℝ) :
    IsClosed (allowableControlSet net i U_i h_out x1_out cBar_out δ_out) :=
  hU.inter (isClosed_iInter fun k ↦
    isClosed_outNeighborHalfSpace net i k (h_out k) (x1_out k) (cBar_out k) (δ_out k))
/-- If `U_i` is compact, then `allowableControlSet` is compact. -/
theorem isCompact_allowableControlSet (net : ControlAffineNetwork n N M) (i : Fin n)
    {U_i : Set (ControlVec M i)} (hU : IsCompact U_i)
    (h_out : (k : outNeighbors net.edges i) → NodeState N k.1 → ℝ)
    (x1_out : (k : outNeighbors net.edges i) → OneHopState net.edges N k.1)
    (cBar_out δ_out : outNeighbors net.edges i → ℝ) :
    IsCompact (allowableControlSet net i U_i h_out x1_out cBar_out δ_out) :=
  hU.of_isClosed_subset
    (isClosed_allowableControlSet net i hU.isClosed h_out x1_out cBar_out δ_out)
    Set.inter_subset_left
/-- If `U_i` is convex, then `allowableControlSet` is convex. -/
theorem convex_allowableControlSet (net : ControlAffineNetwork n N M) (i : Fin n)
    {U_i : Set (ControlVec M i)} (hU : Convex ℝ U_i)
    (h_out : (k : outNeighbors net.edges i) → NodeState N k.1 → ℝ)
    (x1_out : (k : outNeighbors net.edges i) → OneHopState net.edges N k.1)
    (cBar_out δ_out : outNeighbors net.edges i → ℝ) :
    Convex ℝ (allowableControlSet net i U_i h_out x1_out cBar_out δ_out) :=
  hU.inter (convex_iInter fun k ↦
    convex_outNeighborHalfSpace net i k (h_out k) (x1_out k) (cBar_out k) (δ_out k))

end CapabilityPrograms

/-! ### 2. Boundary Location, Box Uniqueness, 1D Reduction, and Counterexamples -/

section BoundaryAndBoxMaximizers

variable {n : ℕ} {N M : Fin n → ℕ}

private lemma euclidean_inner_eq_sum {d : ℕ} (v w : EuclideanSpace ℝ (Fin d)) :
    ⟪v, w⟫_ℝ = ∑ m : Fin d, v m * w m := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun m _ ↦ by simp only [RCLike.inner_apply, conj_trivial]; ring

private lemma euclidean_norm_le_sum_abs {d : ℕ} (w : EuclideanSpace ℝ (Fin d)) :
    ‖w‖ ≤ ∑ m : Fin d, |w m| := by
  have hw : w = ∑ m : Fin d, w m • EuclideanSpace.single m (1 : ℝ) := by
    ext k
    change w k = (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) k)
      (∑ m : Fin d, w m • EuclideanSpace.single m (1 : ℝ))
    rw [map_sum, Finset.sum_eq_single k]
    · simp
    · intro m _ hmk; simp [hmk]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  calc
    ‖w‖ = ‖∑ m : Fin d, w m • EuclideanSpace.single m (1 : ℝ)‖ := by rw [← hw]
    _ ≤ ∑ m : Fin d, ‖w m • EuclideanSpace.single m (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ m : Fin d, |w m| := Finset.sum_congr rfl fun m _ ↦ by
        rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one]

/-- Unconditional boundary theorem: whenever $\|\mathcal{L}_{g_i} h_i(x_i)\| > 0$, any maximizer of
`trueSafetyObjective` on an arbitrary subset `Ubar` lies in `frontier Ubar`. -/
theorem mem_frontier_of_isMaxOn_trueSafetyObjective (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) {Ubar : Set (ControlVec M i)}
    {u_i : ControlVec M i} (hv : 0 < ‖lieActuationH net i h_i x_i‖)
    (hu_mem : u_i ∈ Ubar) (hmax : IsMaxOn (trueSafetyObjective net i h_i x_i) Ubar u_i) :
    u_i ∈ frontier Ubar := by
  refine ⟨subset_closure hu_mem, fun hint ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  let v := lieActuationH net i h_i x_i
  let t : ℝ := r / (2 * ‖v‖)
  have ht_pos : 0 < t := div_pos hr (mul_pos zero_lt_two hv)
  let w : ControlVec M i := u_i + t • v
  have hw_ball : w ∈ Metric.ball u_i r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left u_i (t • v), norm_smul,
      Real.norm_of_nonneg ht_pos.le]
    have hcalc : t * ‖v‖ = r / 2 := by dsimp [t]; have hne : ‖v‖ ≠ 0 := hv.ne'; field_simp
    linarith
  have hw_le : trueSafetyObjective net i h_i x_i w ≤ trueSafetyObjective net i h_i x_i u_i :=
    hmax (hball hw_ball)
  have hw_val : trueSafetyObjective net i h_i x_i w =
      trueSafetyObjective net i h_i x_i u_i + t * ‖v‖ ^ 2 := by
    simp only [trueSafetyObjective, w, inner_add_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, v]
  linarith [mul_pos ht_pos (sq_pos_of_pos hv)]

/-- Existence of a boundary maximizer of `trueSafetyObjective` on any nonempty compact `Ubar`
whenever $\|\mathcal{L}_{g_i} h_i(x_i)\| > 0$. -/
theorem exists_mem_frontier_isMaxOn_trueSafetyObjective
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ) (x_i : NodeState N i)
    {Ubar : Set (ControlVec M i)} (hcomp : IsCompact Ubar) (hne : Ubar.Nonempty)
    (hv : 0 < ‖lieActuationH net i h_i x_i‖) :
    ∃ uStar ∈ Ubar ∩ frontier Ubar, IsMaxOn (trueSafetyObjective net i h_i x_i) Ubar uStar := by
  obtain ⟨uStar, hu_mem, hmax⟩ :=
    hcomp.exists_isMaxOn hne (continuous_trueSafetyObjective net i h_i x_i).continuousOn
  exact ⟨uStar, ⟨hu_mem, mem_frontier_of_isMaxOn_trueSafetyObjective net i h_i x_i hv hu_mem hmax⟩,
    hmax⟩

/-- Coordinatewise box control set $\prod_{m=0}^{d-1} [\mathrm{lo}_m, \mathrm{hi}_m] \subseteq
\mathbb{R}^d$. -/
def boxControlSet {d : ℕ} (lo hi : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {u | ∀ m : Fin d, lo m ≤ u m ∧ u m ≤ hi m}
/-- Definitional unfolding of `boxControlSet`. -/
theorem boxControlSet_def {d : ℕ} (lo hi : Fin d → ℝ) :
    boxControlSet lo hi = {u | ∀ m : Fin d, lo m ≤ u m ∧ u m ≤ hi m} := rfl
@[simp, grind =]
theorem mem_boxControlSet_iff {d : ℕ} {lo hi : Fin d → ℝ} {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ boxControlSet lo hi ↔ ∀ m : Fin d, lo m ≤ u m ∧ u m ≤ hi m := Iff.rfl
/-- A box control set `boxControlSet lo hi` is nonempty iff `∀ m, lo m ≤ hi m`. -/
theorem boxControlSet_nonempty_iff {d : ℕ} {lo hi : Fin d → ℝ} :
    (boxControlSet lo hi).Nonempty ↔ ∀ m : Fin d, lo m ≤ hi m :=
  ⟨fun ⟨_, hu⟩ m ↦ (hu m).1.trans (hu m).2, fun h ↦ ⟨WithLp.toLp 2 lo, fun m ↦ ⟨le_rfl, h m⟩⟩⟩

/-- Every box control set `boxControlSet lo hi` is closed. -/
theorem isClosed_boxControlSet {d : ℕ} (lo hi : Fin d → ℝ) : IsClosed (boxControlSet lo hi) := by
  have heq : boxControlSet lo hi = ⋂ m : Fin d,
      {u : EuclideanSpace ℝ (Fin d) | lo m ≤ u m} ∩ {u | u m ≤ hi m} := by ext u; simp
  rw [heq]; refine isClosed_iInter fun m ↦ ?_
  have hproj := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) m).continuous
  exact (isClosed_le continuous_const hproj).inter (isClosed_le hproj continuous_const)

/-- Every box control set `boxControlSet lo hi` is compact. -/
theorem isCompact_boxControlSet {d : ℕ} (lo hi : Fin d → ℝ) : IsCompact (boxControlSet lo hi) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d))
      (∑ m : Fin d, max |lo m| |hi m|)).of_isClosed_subset
    (isClosed_boxControlSet lo hi) fun u hu ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (euclidean_norm_le_sum_abs u).trans (Finset.sum_le_sum fun m _ ↦ abs_le.mpr ⟨?_, ?_⟩)
  · exact (neg_le_neg (le_max_left |lo m| |hi m|)).trans ((neg_abs_le (lo m)).trans (hu m).1)
  · exact (hu m).2.trans ((le_abs_self (hi m)).trans (le_max_right |lo m| |hi m|))

/-- Every box control set `boxControlSet lo hi` is convex. -/
theorem convex_boxControlSet {d : ℕ} (lo hi : Fin d → ℝ) : Convex ℝ (boxControlSet lo hi) := by
  intro u hu w hw a b ha hb hab m
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 := add_le_add (mul_le_mul_of_nonneg_left (hu m).1 ha)
    (mul_le_mul_of_nonneg_left (hw m).1 hb)
  have h2 := add_le_add (mul_le_mul_of_nonneg_left (hu m).2 ha)
    (mul_le_mul_of_nonneg_left (hw m).2 hb)
  rw [← add_mul, hab, one_mul] at h1 h2; exact ⟨h1, h2⟩

/-- Explicit coordinatewise linear-objective maximizer on `boxControlSet lo hi`, choosing `hi m`
where $v_m > 0$ and `lo m` otherwise. -/
noncomputable def boxTrueMaximizer {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (lo hi : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun m : Fin d ↦ if 0 < v m then hi m else lo m)
/-- Definitional unfolding of `boxTrueMaximizer`. -/
theorem boxTrueMaximizer_def {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (lo hi : Fin d → ℝ) :
    boxTrueMaximizer v lo hi = WithLp.toLp 2 (fun m : Fin d ↦ if 0 < v m then hi m else lo m) :=
  rfl
@[simp, grind =]
theorem boxTrueMaximizer_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (lo hi : Fin d → ℝ)
    (m : Fin d) : boxTrueMaximizer v lo hi m = if 0 < v m then hi m else lo m := rfl
/-- Whenever `∀ m, lo m ≤ hi m`, `boxTrueMaximizer v lo hi` belongs to `boxControlSet lo hi`. -/
theorem boxTrueMaximizer_mem_boxControlSet {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    {lo hi : Fin d → ℝ} (hlo_hi : ∀ m : Fin d, lo m ≤ hi m) :
    boxTrueMaximizer v lo hi ∈ boxControlSet lo hi := fun m ↦ by
  simp only [boxTrueMaximizer_apply]
  split_ifs <;> exact ⟨by linarith [hlo_hi m], by linarith [hlo_hi m]⟩

/-- Minimum absolute coordinate $\min_m |v_m|$ of $v \in \mathbb{R}^d$ when $0 < d$. -/
noncomputable def minAbsEntry {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ.image fun m : Fin d ↦ |v m|).min' ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩).image _)
/-- Definitional unfolding of `minAbsEntry`. -/
theorem minAbsEntry_def {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) :
    minAbsEntry hd v = (Finset.univ.image fun m : Fin d ↦ |v m|).min'
      ((Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩).image _) := rfl
/-- `minAbsEntry hd v` bounds every coordinate magnitude `|v m|` from below. -/
theorem minAbsEntry_le_abs {d : ℕ} (hd : 0 < d) (v : EuclideanSpace ℝ (Fin d)) (m : Fin d) :
    minAbsEntry hd v ≤ |v m| :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ m))
/-- Under `AllEntriesNonzero v` and `0 < d`, `minAbsEntry hd v` is strictly positive. -/
theorem AllEntriesNonzero.minAbsEntry_pos {d : ℕ} (hd : 0 < d)
    {v : EuclideanSpace ℝ (Fin d)} (hv : AllEntriesNonzero v) : 0 < minAbsEntry hd v := by
  rw [minAbsEntry_def, Finset.lt_min'_iff]
  rintro y hy; obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hy; exact abs_pos.mpr (hv m)

private lemma inner_sub_boxTrueMaximizer_eq_sum_abs {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d)) {lo hi : Fin d → ℝ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ boxControlSet lo hi) :
    ⟪v, boxTrueMaximizer v lo hi - u⟫_ℝ =
      ∑ m : Fin d, |v m| * |boxTrueMaximizer v lo hi m - u m| := by
  rw [euclidean_inner_eq_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [PiLp.sub_apply, boxTrueMaximizer_apply]; split_ifs with hpos
  · rw [abs_of_pos hpos, abs_of_nonneg (sub_nonneg.mpr (hu m).2)]
  · rcases lt_or_eq_of_le (not_lt.mp hpos) with hneg | hzero
    · rw [abs_of_neg hneg, abs_of_nonpos (sub_nonpos.mpr (hu m).1)]; ring
    · rw [hzero]; simp

/-- Quantitative polyhedral linear growth bound on `boxControlSet lo hi` when $0 < M_i$. -/
theorem inner_lieActuationH_sub_boxTrueMaximizer_ge
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x_i : NodeState N i) {lo hi : Fin (M i) → ℝ} (hM : 0 < M i)
    {u : ControlVec M i} (hu : u ∈ boxControlSet lo hi) :
    minAbsEntry hM (lieActuationH net i h_i x_i) *
        ‖boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi - u‖ ≤
      ⟪lieActuationH net i h_i x_i,
        boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi - u⟫_ℝ := by
  let v := lieActuationH net i h_i x_i
  have hnonneg : 0 ≤ minAbsEntry hM v := (Finset.le_min'_iff _ _).mpr fun y hy ↦ by
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.mp hy; exact abs_nonneg (v m)
  calc
    minAbsEntry hM v * ‖boxTrueMaximizer v lo hi - u‖
      ≤ minAbsEntry hM v * ∑ m : Fin (M i), |(boxTrueMaximizer v lo hi - u) m| :=
        mul_le_mul_of_nonneg_left (euclidean_norm_le_sum_abs _) hnonneg
    _ = ∑ m : Fin (M i), minAbsEntry hM v * |boxTrueMaximizer v lo hi m - u m| := by
        rw [Finset.mul_sum]; rfl
    _ ≤ ∑ m : Fin (M i), |v m| * |boxTrueMaximizer v lo hi m - u m| :=
        Finset.sum_le_sum fun m _ ↦
          mul_le_mul_of_nonneg_right (minAbsEntry_le_abs hM v m) (abs_nonneg _)
    _ = ⟪v, boxTrueMaximizer v lo hi - u⟫_ℝ := (inner_sub_boxTrueMaximizer_eq_sum_abs v hu).symm

/-- `boxTrueMaximizer` maximizes `trueSafetyObjective` on `boxControlSet lo hi`. -/
theorem isMaxOn_trueSafetyObjective_boxTrueMaximizer
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x_i : NodeState N i) (lo hi : Fin (M i) → ℝ) :
    IsMaxOn (trueSafetyObjective net i h_i x_i) (boxControlSet lo hi)
      (boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi) := by
  rw [isMaxOn_iff]; intro u hu
  have hdiff : 0 ≤ ⟪lieActuationH net i h_i x_i,
      boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi - u⟫_ℝ := by
    rw [inner_sub_boxTrueMaximizer_eq_sum_abs _ hu]
    exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
  rw [inner_sub_right] at hdiff; simp only [trueSafetyObjective]; linarith

/-- Under `AllEntriesNonzero (lieActuationH net i h_i x_i)` and `lo m ≤ hi m`, every maximizer of
`trueSafetyObjective` on `boxControlSet lo hi` equals `boxTrueMaximizer`. -/
theorem eq_boxTrueMaximizer_of_isMaxOn_trueSafetyObjective
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x_i : NodeState N i) {lo hi : Fin (M i) → ℝ} (hlo_hi : ∀ m, lo m ≤ hi m)
    (hv : AllEntriesNonzero (lieActuationH net i h_i x_i))
    {u : ControlVec M i} (hu : u ∈ boxControlSet lo hi)
    (hmax : IsMaxOn (trueSafetyObjective net i h_i x_i) (boxControlSet lo hi) u) :
    u = boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi := by
  let v := lieActuationH net i h_i x_i
  let uStar := boxTrueMaximizer v lo hi
  have hle : trueSafetyObjective net i h_i x_i uStar ≤ trueSafetyObjective net i h_i x_i u :=
    hmax (boxTrueMaximizer_mem_boxControlSet v hlo_hi)
  have hsum_nonpos : ∑ m : Fin (M i), |v m| * |uStar m - u m| ≤ 0 := by
    rw [← inner_sub_boxTrueMaximizer_eq_sum_abs v hu, inner_sub_right]
    simp only [trueSafetyObjective] at hle; linarith
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg
    (fun m _ ↦ mul_nonneg (abs_nonneg (v m)) (abs_nonneg (uStar m - u m)))).mp
    (le_antisymm hsum_nonpos (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  ext m
  rcases mul_eq_zero.mp (hall_zero m (Finset.mem_univ m)) with hvm | hdiff
  · exact absurd (abs_eq_zero.mp hvm) (hv m)
  · linarith [abs_eq_zero.mp hdiff]

/-- Unique existence and frontier location of the `trueSafetyObjective` maximizer on any nonempty
`boxControlSet lo hi` under `AllEntriesNonzero (lieActuationH net i h_i x_i)`. -/
theorem existsUnique_isMaxOn_trueSafetyObjective_of_box
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (x_i : NodeState N i) {lo hi : Fin (M i) → ℝ} (hlo_hi : ∀ m, lo m ≤ hi m)
    (hv : AllEntriesNonzero (lieActuationH net i h_i x_i)) :
    (∃! uStar : ControlVec M i, uStar ∈ boxControlSet lo hi ∧
        IsMaxOn (trueSafetyObjective net i h_i x_i) (boxControlSet lo hi) uStar) ∧
      (0 < M i → boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi ∈
        frontier (boxControlSet lo hi)) := by
  let uStar := boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi
  have hu_mem := boxTrueMaximizer_mem_boxControlSet (lieActuationH net i h_i x_i) hlo_hi
  have hu_max := isMaxOn_trueSafetyObjective_boxTrueMaximizer net i h_i x_i lo hi
  exact ⟨⟨uStar, ⟨hu_mem, hu_max⟩, fun u ⟨hu, hmax⟩ ↦
      eq_boxTrueMaximizer_of_isMaxOn_trueSafetyObjective net i h_i x_i hlo_hi hv hu hmax⟩,
    fun hM ↦ mem_frontier_of_isMaxOn_trueSafetyObjective net i h_i x_i (hv.norm_pos hM)
      hu_mem hu_max⟩

/-- Coordinatewise infimum $\underline{u}_m = \inf \{u_m : u \in S\}$ of a control subset $S$. -/
noncomputable def controlSetInf {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (m : Fin d) : ℝ :=
  sInf ((fun u : EuclideanSpace ℝ (Fin d) ↦ u m) '' S)
/-- Coordinatewise supremum $\bar{u}_m = \sup \{u_m : u \in S\}$ of a control subset $S$. -/
noncomputable def controlSetSup {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (m : Fin d) : ℝ :=
  sSup ((fun u : EuclideanSpace ℝ (Fin d) ↦ u m) '' S)

/-- Every nonempty compact convex subset of a 1D Euclidean space ($d = 1$) coincides with
`boxControlSet (controlSetInf S) (controlSetSup S)`. -/
theorem eq_boxControlSet_of_dim_one {d : ℕ} (hd : d = 1) {S : Set (EuclideanSpace ℝ (Fin d))}
    (hcomp : IsCompact S) (hconv : Convex ℝ S) (hne : S.Nonempty) :
    (∀ m : Fin d, controlSetInf S m ≤ controlSetSup S m) ∧
      S = boxControlSet (controlSetInf S) (controlSetSup S) := by
  have hproj_cont : ∀ m : Fin d, Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ u m) := fun m ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) m).continuous
  have hle_bounds : ∀ u ∈ S, ∀ m : Fin d,
      controlSetInf S m ≤ u m ∧ u m ≤ controlSetSup S m := fun u hu m ↦ by
    have himg := hcomp.image (hproj_cont m)
    exact ⟨csInf_le himg.bddBelow ⟨u, hu, rfl⟩, le_csSup himg.bddAbove ⟨u, hu, rfl⟩⟩
  have ⟨u₀, hu₀⟩ := hne
  refine ⟨fun m ↦ (hle_bounds u₀ hu₀ m).1.trans (hle_bounds u₀ hu₀ m).2,
    Set.Subset.antisymm (fun u hu m ↦ hle_bounds u hu m) fun u hu ↦ ?_⟩
  let m₀ : Fin d := ⟨0, by omega⟩
  have hm_eq : ∀ m : Fin d, m = m₀ := fun m ↦ Fin.ext (by omega)
  have himg₀ := hcomp.image (hproj_cont m₀)
  obtain ⟨uMin, huMin_S, huMin_eq⟩ := himg₀.sInf_mem (hne.image _)
  obtain ⟨uMax, huMax_S, huMax_eq⟩ := himg₀.sSup_mem (hne.image _)
  have hbounds₀ : uMin m₀ ≤ u m₀ ∧ u m₀ ≤ uMax m₀ := by
    change uMin m₀ = controlSetInf S m₀ at huMin_eq
    change uMax m₀ = controlSetSup S m₀ at huMax_eq
    simpa only [huMin_eq, huMax_eq] using hu m₀
  by_cases heq : uMin m₀ = uMax m₀
  · have hu_eq : u = uMin := by ext m; rw [hm_eq m]; linarith [hbounds₀.1, hbounds₀.2]
    exact hu_eq ▸ huMin_S
  · have hlt : uMin m₀ < uMax m₀ := lt_of_le_of_ne (hbounds₀.1.trans hbounds₀.2) heq
    let t : ℝ := (u m₀ - uMin m₀) / (uMax m₀ - uMin m₀)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hbounds₀.1) (sub_pos.mpr hlt).le
    have hle1 : t ≤ 1 := (div_le_one (sub_pos.mpr hlt)).mpr (sub_le_sub_right hbounds₀.2 _)
    have hcomb_mem := hconv huMin_S huMax_S (sub_nonneg.mpr hle1) ht0 (sub_add_cancel 1 t)
    have hcomb_eq : (1 - t) • uMin + t • uMax = u := by
      ext m; rw [hm_eq m]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      have hne_sub : uMax m₀ - uMin m₀ ≠ 0 := sub_ne_zero.mpr hlt.ne'
      field_simp [hne_sub]; ring
    exact hcomb_eq ▸ hcomb_mem

/-- In 1D control dimension $M_i = 1$, any nonempty `allowableControlSet` built from a compact
convex `U_i` reduces to a compact interval `boxControlSet lo' hi'`. -/
theorem allowableControlSet_eq_boxControlSet_of_dim_one
    (net : ControlAffineNetwork n N M) (i : Fin n) (hM : M i = 1)
    {U_i : Set (ControlVec M i)} (hU_comp : IsCompact U_i) (hU_conv : Convex ℝ U_i)
    (h_out : (k : outNeighbors net.edges i) → NodeState N k.1 → ℝ)
    (x1_out : (k : outNeighbors net.edges i) → OneHopState net.edges N k.1)
    (cBar_out δ_out : outNeighbors net.edges i → ℝ)
    (hne : (allowableControlSet net i U_i h_out x1_out cBar_out δ_out).Nonempty) :
    (∀ m : Fin (M i),
      controlSetInf (allowableControlSet net i U_i h_out x1_out cBar_out δ_out) m ≤
        controlSetSup (allowableControlSet net i U_i h_out x1_out cBar_out δ_out) m) ∧
      allowableControlSet net i U_i h_out x1_out cBar_out δ_out =
        boxControlSet
          (controlSetInf (allowableControlSet net i U_i h_out x1_out cBar_out δ_out))
          (controlSetSup (allowableControlSet net i U_i h_out x1_out cBar_out δ_out)) :=
  eq_boxControlSet_of_dim_one hM
    (isCompact_allowableControlSet net i hU_comp h_out x1_out cBar_out δ_out)
    (convex_allowableControlSet net i hU_conv h_out x1_out cBar_out δ_out) hne

/-- Automatic 1D uniqueness corollary: when $M_i = 1$, $U_i$ is compact and convex,
`allowableControlSet` is nonempty, and `AllEntriesNonzero (lieActuationH net i h_i x_i)` holds,
`trueSafetyObjective` has a unique maximizer on `allowableControlSet` lying on its frontier. -/
theorem existsUnique_isMaxOn_trueSafetyObjective_allowable_dim_one
    (net : ControlAffineNetwork n N M) (i : Fin n) (hM : M i = 1)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i)
    {U_i : Set (ControlVec M i)} (hU_comp : IsCompact U_i) (hU_conv : Convex ℝ U_i)
    (h_out : (k : outNeighbors net.edges i) → NodeState N k.1 → ℝ)
    (x1_out : (k : outNeighbors net.edges i) → OneHopState net.edges N k.1)
    (cBar_out δ_out : outNeighbors net.edges i → ℝ)
    (hne : (allowableControlSet net i U_i h_out x1_out cBar_out δ_out).Nonempty)
    (hv : AllEntriesNonzero (lieActuationH net i h_i x_i)) :
    ∃! uStar : ControlVec M i,
      uStar ∈ allowableControlSet net i U_i h_out x1_out cBar_out δ_out ∧
        uStar ∈ frontier (allowableControlSet net i U_i h_out x1_out cBar_out δ_out) ∧
        IsMaxOn (trueSafetyObjective net i h_i x_i)
          (allowableControlSet net i U_i h_out x1_out cBar_out δ_out) uStar := by
  obtain ⟨hlo_hi, hUbar_eq⟩ := allowableControlSet_eq_boxControlSet_of_dim_one net i hM
    hU_comp hU_conv h_out x1_out cBar_out δ_out hne
  obtain ⟨⟨uStar, ⟨hu_mem, hu_max⟩, hu_uniq⟩, -⟩ :=
    existsUnique_isMaxOn_trueSafetyObjective_of_box net i h_i x_i hlo_hi hv
  rw [← hUbar_eq] at hu_mem hu_max hu_uniq
  exact ⟨uStar, ⟨hu_mem, mem_frontier_of_isMaxOn_trueSafetyObjective net i h_i x_i
      (hv.norm_pos (by omega)) hu_mem hu_max, hu_max⟩,
    fun u ⟨hu, _, hmax⟩ ↦ hu_uniq u ⟨hu, hmax⟩⟩

/-! #### Counterexamples on Genuine `ControlAffineNetwork`s for Unbounded Closed Sets & Polytopes -/

/-- Single-node 1D control-affine network $\dot{x}_0 = u_0$ witnessing unbounded closed control-set
non-existence. -/
def unboundedCounterexampleNet : ControlAffineNetwork 1 (fun _ ↦ 1) (fun _ ↦ 1) where
  edges := ∅
  drift _ _ := 0
  actuation _ _ := Matrix.of fun _ _ ↦ (1 : ℝ)
/-- Smooth linear barrier $h_0(x_0) = x_{0,0}$ on `unboundedCounterexampleNet`. -/
def unboundedCounterexampleBarrier (x0 : NodeState (fun _ : Fin 1 ↦ 1) 0) : ℝ := x0 0
/-- Closed unbounded half-line control set $\mathcal{U}_0 = [0, \infty) \subseteq \mathbb{R}^1$. -/
def unboundedCounterexampleControlSet : Set (ControlVec (fun _ : Fin 1 ↦ 1) 0) := {u | 0 ≤ u 0}

private lemma lieActuationH_unboundedCounterexampleNet (x0 : NodeState (fun _ : Fin 1 ↦ 1) 0) :
    lieActuationH unboundedCounterexampleNet 0 unboundedCounterexampleBarrier x0 =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
  ext m; fin_cases m
  have hf : fderiv ℝ unboundedCounterexampleBarrier x0 =
      PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.fderiv
  rw [lieActuationH_apply, hf]; simp [unboundedCounterexampleNet]

/-- Counterexample showing that merely closed $\mathcal{U}_0$ (without compactness) does not
guarantee existence of a maximizer of `trueSafetyObjective` on `allowableControlSet`. -/
theorem counterexample_lemma1_unbounded_closed :
    let net := unboundedCounterexampleNet
    let h0 := unboundedCounterexampleBarrier
    let U0 := unboundedCounterexampleControlSet
    let h_out : (k : outNeighbors net.edges 0) → NodeState (fun _ ↦ 1) k.1 → ℝ := fun _ _ ↦ 0
    let x1_out : (k : outNeighbors net.edges 0) → OneHopState net.edges (fun _ ↦ 1) k.1 :=
      fun _ ↦ 0
    let cBar_out : outNeighbors net.edges 0 → ℝ := fun _ ↦ 0
    let δ_out : outNeighbors net.edges 0 → ℝ := fun _ ↦ 0
    IsLocallyLipschitzNetwork net ∧ ContDiff ℝ 2 h0 ∧ IsClosed U0 ∧
      (allowableControlSet net 0 U0 h_out x1_out cBar_out δ_out).Nonempty ∧
      AllEntriesNonzero (lieActuationH net 0 h0 0) ∧ 0 < ‖lieActuationH net 0 h0 0‖ ∧
      ¬ ∃ uStar ∈ allowableControlSet net 0 U0 h_out x1_out cBar_out δ_out,
        IsMaxOn (trueSafetyObjective net 0 h0 0)
          (allowableControlSet net 0 U0 h_out x1_out cBar_out δ_out) uStar := by
  intro net h0 U0 h_out x1_out cBar_out δ_out
  have h_empty : IsEmpty (outNeighbors net.edges 0) :=
    ⟨fun ⟨_, hk⟩ ↦ by simp [net, unboundedCounterexampleNet] at hk⟩
  have hUbar_eq : allowableControlSet net 0 U0 h_out x1_out cBar_out δ_out = U0 := by
    ext u; simp only [mem_allowableControlSet_iff, IsEmpty.forall_iff, and_true]
  have hv : AllEntriesNonzero (lieActuationH net 0 h0 0) := fun m ↦ by
    fin_cases m; dsimp only [net, h0]; rw [lieActuationH_unboundedCounterexampleNet]
    exact one_ne_zero
  let hproj := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0
  refine ⟨fun _ ↦ ⟨LocallyLipschitz.const 0, LocallyLipschitz.const _⟩, hproj.contDiff,
    isClosed_le continuous_const hproj.continuous,
    hUbar_eq ▸ ⟨0, by simp [U0, unboundedCounterexampleControlSet]⟩,
    hv, hv.norm_pos Nat.one_pos, ?_⟩
  rw [hUbar_eq]; rintro ⟨uStar, huStar, hmax⟩
  let w : ControlVec (fun _ : Fin 1 ↦ 1) 0 := WithLp.toLp 2 (fun _ : Fin 1 ↦ uStar 0 + 1)
  have hw_mem : w ∈ U0 := by change 0 ≤ uStar 0 + 1; have hu0 : 0 ≤ uStar 0 := huStar; linarith
  have hw_le : trueSafetyObjective unboundedCounterexampleNet 0 unboundedCounterexampleBarrier 0 w ≤
      trueSafetyObjective unboundedCounterexampleNet 0 unboundedCounterexampleBarrier 0 uStar :=
    hmax hw_mem
  rw [trueSafetyObjective_def, trueSafetyObjective_def, lieActuationH_unboundedCounterexampleNet,
    euclidean_inner_eq_sum, euclidean_inner_eq_sum, Fin.sum_univ_one, Fin.sum_univ_one] at hw_le
  change 1 * (uStar 0 + 1) ≤ 1 * uStar 0 at hw_le; linarith

/-- Directed edge set `{(1, 0)}` making node `1` an outgoing neighbor of node `0`. -/
def polytopeCounterexampleEdges : Finset (Fin 2 × Fin 2) := {(1, 0)}
/-- Node `0` is an incoming neighbor of node `1` in `polytopeCounterexampleEdges`. -/
theorem mem_polytopeCounterexample_inNeighbors :
    (0 : Fin 2) ∈ inNeighbors polytopeCounterexampleEdges 1 := by decide
/-- Node `1` is an outgoing neighbor of node `0` in `polytopeCounterexampleEdges`. -/
theorem mem_polytopeCounterexample_outNeighbors :
    (1 : Fin 2) ∈ outNeighbors polytopeCounterexampleEdges 0 := by decide

/-- Two-node, two-input coupled control-affine network on `Fin 2`:
$\dot{x}_0 = u_{0,0} + u_{0,1}$, $\dot{x}_1 = -x_0$. -/
def polytopeCounterexampleNet : ControlAffineNetwork 2 (fun _ ↦ 1) (fun _ ↦ 2) where
  edges := polytopeCounterexampleEdges
  drift i x1 :=
    if h : i = 1 then
      WithLp.toLp 2 (fun _ : Fin 1 ↦
        -(x1.ofLp.2 ⟨0, h ▸ mem_polytopeCounterexample_inNeighbors⟩ 0))
    else 0
  actuation i _ := if i = 0 then Matrix.of fun _ _ ↦ (1 : ℝ) else 0
/-- Smooth linear barrier $h_0(x_0) = x_{0,0}$ for node `0` of `polytopeCounterexampleNet`. -/
def polytopeCounterexampleBarrier0 (x0 : NodeState (fun _ : Fin 2 ↦ 1) 0) : ℝ := x0 0
/-- Smooth linear barrier $h_1(x_1) = x_{1,0}$ for node `1` of `polytopeCounterexampleNet`. -/
def polytopeCounterexampleBarrier1 (x1 : NodeState (fun _ : Fin 2 ↦ 1) 1) : ℝ := x1 0
/-- First corner maximizer $u^{(1)} = (1, 0)^\top \in \mathbb{R}^2$ on the coupled simplex. -/
def polytopePoint1 : ControlVec (fun _ : Fin 2 ↦ 2) 0 := WithLp.toLp 2 ![1, 0]
/-- Second corner maximizer $u^{(2)} = (0, 1)^\top \in \mathbb{R}^2$ on the coupled simplex. -/
def polytopePoint2 : ControlVec (fun _ : Fin 2 ↦ 2) 0 := WithLp.toLp 2 ![0, 1]

private lemma lieActuationH_polytopeCounterexampleNet (x0 : NodeState (fun _ : Fin 2 ↦ 1) 0) :
    lieActuationH polytopeCounterexampleNet 0 polytopeCounterexampleBarrier0 x0 =
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  ext m
  have hf : fderiv ℝ polytopeCounterexampleBarrier0 x0 =
      PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0 :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.fderiv
  rw [lieActuationH_apply, hf]; simp [polytopeCounterexampleNet]

private lemma neighborControlEffect_polytopeCounterexampleNet
    (x1_1 : OneHopState polytopeCounterexampleNet.edges (fun _ ↦ 1) 1) :
    neighborControlEffect polytopeCounterexampleNet 1 polytopeCounterexampleBarrier1 x1_1
      ⟨0, mem_polytopeCounterexample_inNeighbors⟩ =
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
  let j0 : inNeighbors polytopeCounterexampleNet.edges 1 :=
    ⟨0, mem_polytopeCounterexample_inNeighbors⟩
  ext m
  have hslice : (fun y : NodeState (fun _ : Fin 2 ↦ 1) 0 ↦
      lieDriftH polytopeCounterexampleNet 1 polytopeCounterexampleBarrier1
        (WithLp.toLp 2 (x1_1.ofLp.1, updateInNeighbor x1_1.ofLp.2 j0 y))) = fun y ↦ -(y 0) := by
    ext y
    have hf1 : fderiv ℝ polytopeCounterexampleBarrier1 x1_1.ofLp.1 =
        PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0 :=
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.fderiv
    change fderiv ℝ polytopeCounterexampleBarrier1 x1_1.ofLp.1 (polytopeCounterexampleNet.drift 1
      (WithLp.toLp 2 (x1_1.ofLp.1, updateInNeighbor x1_1.ofLp.2 j0 y))) = -(y 0)
    rw [hf1]; change -(Function.update x1_1.ofLp.2.ofLp j0 y j0 0) = -(y 0)
    rw [Function.update_self]
  have hfslice : fderiv ℝ (fun y : NodeState (fun _ : Fin 2 ↦ 1) 0 ↦ -(y 0)) (x1_1.ofLp.2 j0) =
      -(PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0) :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.neg.fderiv
  change fderiv ℝ (fun y : NodeState (fun _ : Fin 2 ↦ 1) 0 ↦
      lieDriftH polytopeCounterexampleNet 1 polytopeCounterexampleBarrier1
        (WithLp.toLp 2 (x1_1.ofLp.1, updateInNeighbor x1_1.ofLp.2 j0 y)))
    (x1_1.ofLp.2 j0) (polytopeCounterexampleNet.actuationCol 0 m (x1_1.ofLp.2 j0)) = -1
  rw [hslice, hfslice]; simp [polytopeCounterexampleNet]

/-- Counterexample on a compact 2-input box $\mathcal{U}_0 = [0, 1]^2$ where outgoing-neighbor
constraints cut $\overline{\mathcal{U}}_0$ into $\{u \in [0, 1]^2 : u_0 + u_1 \le 1\}$, yielding
two distinct maximizers $(1, 0)^\top \ne (0, 1)^\top$ despite `AllEntriesNonzero`. -/
theorem counterexample_lemma1_polytope_nonunique :
    let net := polytopeCounterexampleNet
    let h0 := polytopeCounterexampleBarrier0
    let U0 := boxControlSet (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))
    let h_out : (k : outNeighbors net.edges 0) → NodeState (fun _ ↦ 1) k.1 → ℝ :=
      fun k ↦ if hk : k.1 = 1 then hk ▸ polytopeCounterexampleBarrier1 else fun _ ↦ 0
    let x1_out : (k : outNeighbors net.edges 0) → OneHopState net.edges (fun _ ↦ 1) k.1 :=
      fun _ ↦ 0
    let cBar_out : outNeighbors net.edges 0 → ℝ := fun _ ↦ 1
    let δ_out : outNeighbors net.edges 0 → ℝ := fun _ ↦ 0
    let Ubar := allowableControlSet net 0 U0 h_out x1_out cBar_out δ_out
    IsLocallyLipschitzNetwork net ∧ ContDiff ℝ 2 h0 ∧ ContDiff ℝ 2 polytopeCounterexampleBarrier1 ∧
      IsCompact U0 ∧ IsCompact Ubar ∧ Ubar.Nonempty ∧
      AllEntriesNonzero (lieActuationH net 0 h0 0) ∧ polytopePoint1 ≠ polytopePoint2 ∧
      polytopePoint1 ∈ Ubar ∧ polytopePoint2 ∈ Ubar ∧
      IsMaxOn (trueSafetyObjective net 0 h0 0) Ubar polytopePoint1 ∧
      IsMaxOn (trueSafetyObjective net 0 h0 0) Ubar polytopePoint2 := by
  intro net h0 U0 h_out x1_out cBar_out δ_out Ubar
  have hlip : IsLocallyLipschitzNetwork net := by
    intro i; refine ⟨?_, LocallyLipschitz.const _⟩
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · have hd0 : net.drift 0 = 0 := by ext x1 r; simp [net, polytopeCounterexampleNet]
      rw [hd0]; exact LocallyLipschitz.const 0
    · refine (LipschitzWith.of_dist_le_mul (K := 1) fun x1 y1 ↦ ?_).locallyLipschitz
      simp only [NNReal.coe_one, one_mul, dist_eq_norm]
      let j0 : inNeighbors polytopeCounterexampleEdges 1 :=
        ⟨0, mem_polytopeCounterexample_inNeighbors⟩
      have hsq : ‖net.drift 1 x1 - net.drift 1 y1‖ ^ 2 = |(x1 - y1).ofLp.2 j0 0| ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; simp only [Fin.sum_univ_one, PiLp.sub_apply, Real.norm_eq_abs,
          sq_abs, net, polytopeCounterexampleNet, ↓reduceDIte]
        change (-(x1.ofLp.2 j0 0) - -(y1.ofLp.2 j0 0)) ^ 2 = (x1.ofLp.2 j0 0 - y1.ofLp.2 j0 0) ^ 2
        ring
      rw [(sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq]
      have h1 : |(x1 - y1).ofLp.2 j0 0| ≤ ‖(x1 - y1).ofLp.2 j0‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le ((x1 - y1).ofLp.2 j0) 0
      have h3 : ‖(x1 - y1).ofLp.2‖ ≤ ‖x1 - y1‖ := by
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_left (sq_nonneg _)
      exact (h1.trans (PiLp.norm_apply_le (x1 - y1).ofLp.2 j0)).trans h3
  let k1 : outNeighbors net.edges 0 := ⟨1, mem_polytopeCounterexample_outNeighbors⟩
  have hk1_eff : neighborControlEffect net k1.1 (h_out k1) (x1_out k1)
      ⟨0, mem_inNeighbors_iff_mem_outNeighbors.mpr k1.2⟩ =
      WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ)) := by
    simpa [k1, h_out, net] using neighborControlEffect_polytopeCounterexampleNet (x1_out k1)
  have hUbar_char : ∀ u : ControlVec (fun _ : Fin 2 ↦ 2) 0,
      u ∈ Ubar ↔ (0 ≤ u 0 ∧ u 0 ≤ 1) ∧ (0 ≤ u 1 ∧ u 1 ≤ 1) ∧ u 0 + u 1 ≤ 1 := fun u ↦ by
    simp only [Ubar, mem_allowableControlSet_iff, U0, mem_boxControlSet_iff, Fin.forall_fin_two]
    refine ⟨fun ⟨⟨hu0, hu1⟩, hout⟩ ↦ ⟨hu0, hu1, ?_⟩, fun ⟨hu0, hu1, hsum⟩ ↦ ⟨⟨hu0, hu1⟩, ?_⟩⟩
    · have hk := hout k1; rw [hk1_eff] at hk
      simp only [euclidean_inner_eq_sum, Fin.sum_univ_two, cBar_out, δ_out] at hk
      change 0 ≤ (-1 * u 0 + -1 * u 1) + 1 + 0 at hk; linarith
    · intro k; have hk_mem := k.2
      simp only [net, polytopeCounterexampleNet, polytopeCounterexampleEdges, mem_outNeighbors_iff,
        Finset.mem_singleton, Prod.mk.injEq, and_true] at hk_mem
      have hk_eq : k = k1 := Subtype.ext hk_mem.2
      rw [hk_eq, hk1_eff]; simp only [euclidean_inner_eq_sum, Fin.sum_univ_two, cBar_out, δ_out]
      change 0 ≤ (-1 * u 0 + -1 * u 1) + 1 + 0; linarith
  have hp1_mem : polytopePoint1 ∈ Ubar := (hUbar_char _).mpr (by simp [polytopePoint1])
  have hp2_mem : polytopePoint2 ∈ Ubar := (hUbar_char _).mpr (by simp [polytopePoint2])
  have hp_ne : polytopePoint1 ≠ polytopePoint2 := fun heq ↦ by
    have h0_eq := congrArg (fun u ↦ u 0) heq; simp [polytopePoint1, polytopePoint2] at h0_eq
  have hobj : ∀ u : ControlVec (fun _ : Fin 2 ↦ 2) 0,
      trueSafetyObjective net 0 h0 0 u = u 0 + u 1 := fun u ↦ by
    dsimp only [net, h0]; rw [trueSafetyObjective_def, lieActuationH_polytopeCounterexampleNet,
      euclidean_inner_eq_sum, Fin.sum_univ_two]
    change 1 * u 0 + 1 * u 1 = u 0 + u 1; ring
  have hv : AllEntriesNonzero (lieActuationH net 0 h0 0) := fun m ↦ by
    dsimp only [net, h0]; rw [lieActuationH_polytopeCounterexampleNet]; exact one_ne_zero
  let hproj := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 1 ↦ ℝ) 0
  refine ⟨hlip, hproj.contDiff, hproj.contDiff, isCompact_boxControlSet _ _,
    isCompact_allowableControlSet net 0 (isCompact_boxControlSet _ _) h_out x1_out cBar_out δ_out,
    ⟨polytopePoint1, hp1_mem⟩, hv, hp_ne, hp1_mem, hp2_mem, ?_, ?_⟩
  · rw [isMaxOn_iff]; intro u hu; rw [hobj u, hobj polytopePoint1]
    simp [polytopePoint1, ((hUbar_char u).mp hu).2.2]
  · rw [isMaxOn_iff]; intro u hu; rw [hobj u, hobj polytopePoint2]
    simp [polytopePoint2, ((hUbar_char u).mp hu).2.2]

end BoundaryAndBoxMaximizers

/-! ### 3. Asymptotic Convergence, Exact Resilience Boundary, and Smooth-Disk Sharpness -/

section ResilienceBoundary

variable {n : ℕ} {N M : Fin n → ℕ}

/-- Asymptotic convergence of communicated capability maximizers: on any compact allowable set
`Ubar` where `trueSafetyObjective` has a unique maximizer `uStar ∈ Ubar`, and under
`LocallyLipschitz d`, every eventually-maximizing selection `u_c ν ∈ Ubar` of
`quadCapabilityObjective` converges to `uStar` as $\nu \to +\infty$. -/
theorem tendsto_quadMaximizer_atTop (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (x1 : OneHopState net.edges N i) {Ubar : Set (ControlVec M i)} {uStar : ControlVec M i}
    (hcomp : IsCompact Ubar) (hd : LocallyLipschitz d) (huStar_mem : uStar ∈ Ubar)
    (huStar_max : IsMaxOn (trueSafetyObjective net i h_i x1.ofLp.1) Ubar uStar)
    (huStar_uniq : ∀ u ∈ Ubar, IsMaxOn (trueSafetyObjective net i h_i x1.ofLp.1) Ubar u →
      u = uStar)
    {u_c : ℝ → ControlVec M i}
    (hu_c : ∀ᶠ ν in Filter.atTop,
      u_c ν ∈ Ubar ∧ IsMaxOn (quadCapabilityObjective net i h_i d x1 ν) Ubar (u_c ν)) :
    Filter.Tendsto u_c Filter.atTop (nhds uStar) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let K : Set (ControlVec M i) := Ubar ∩ {u | ε ≤ dist u uStar}
  have hK_comp : IsCompact K := hcomp.of_isClosed_subset
    (hcomp.isClosed.inter (isClosed_le continuous_const (continuous_id.dist continuous_const)))
    Set.inter_subset_left
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · filter_upwards [hu_c] with ν ⟨hmem, _⟩
    by_contra hge
    have hmem_K : u_c ν ∈ K := ⟨hmem, not_lt.mp hge⟩; rw [hK_empty] at hmem_K; exact hmem_K
  · let g : ControlVec M i → ℝ := fun u ↦ ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u⟫_ℝ
    have hg_cont : Continuous g := continuous_const.inner (continuous_const.sub continuous_id)
    obtain ⟨u₀, hu₀_K, hu₀_min⟩ := hK_comp.exists_isMinOn hK_ne hg_cont.continuousOn
    let δ : ℝ := g u₀
    have hδ_pos : 0 < δ := by
      have hge0 : 0 ≤ δ := by
        have hle : trueSafetyObjective net i h_i x1.ofLp.1 u₀ ≤
            trueSafetyObjective net i h_i x1.ofLp.1 uStar := huStar_max hu₀_K.1
        change 0 ≤ ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u₀⟫_ℝ
        rw [inner_sub_right]; simp only [trueSafetyObjective] at hle; linarith
      refine lt_of_le_of_ne hge0 fun hzero ↦ ?_
      have hu₀_max : IsMaxOn (trueSafetyObjective net i h_i x1.ofLp.1) Ubar u₀ := by
        rw [isMaxOn_iff]; intro w hw
        have hw_le : trueSafetyObjective net i h_i x1.ofLp.1 w ≤
            trueSafetyObjective net i h_i x1.ofLp.1 uStar := huStar_max hw
        have hz : ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u₀⟫_ℝ = 0 := hzero.symm
        rw [inner_sub_right] at hz; simp only [trueSafetyObjective] at hw_le ⊢; linarith
      have hdist_ge : ε ≤ dist u₀ uStar := hu₀_K.2
      rw [huStar_uniq u₀ hu₀_K.1 hu₀_max, dist_self] at hdist_ge; linarith
    let F := baseCapabilityObjective net i h_i d x1
    obtain ⟨u₁, _, hu₁_max⟩ := hcomp.exists_isMaxOn ⟨uStar, huStar_mem⟩
      (((continuous_baseCapabilityObjective net i h_i x1 hd).sub continuous_const).abs).continuousOn
    let B : ℝ := |F u₁ - F uStar|
    filter_upwards [hu_c, Filter.eventually_gt_atTop (B / δ)] with ν ⟨hmem, hmax⟩ hν_gt
    by_contra hge
    have hg_ge : δ ≤ g (u_c ν) := hu₀_min ⟨hmem, not_lt.mp hge⟩
    have hB_max : |F (u_c ν) - F uStar| ≤ B := hu₁_max hmem
    have hF_le : F (u_c ν) - F uStar ≤ B := (le_abs_self _).trans hB_max
    have hν_pos : 0 < ν := lt_of_le_of_lt (div_nonneg (abs_nonneg _) hδ_pos.le) hν_gt
    have hB_lt : B < ν * δ := (div_lt_iff₀ hδ_pos).mp hν_gt
    have hνg_ge : ν * δ ≤ ν * g (u_c ν) := mul_le_mul_of_nonneg_left hg_ge hν_pos.le
    have hquad_le : quadCapabilityObjective net i h_i d x1 ν uStar ≤
        quadCapabilityObjective net i h_i d x1 ν (u_c ν) := hmax huStar_mem
    rw [quadCapabilityObjective_eq_base_add_nu, quadCapabilityObjective_eq_base_add_nu] at hquad_le
    have hg_def : ν * g (u_c ν) = ν * ⟪lieActuationH net i h_i x1.ofLp.1, uStar⟫_ℝ -
        ν * ⟪lieActuationH net i h_i x1.ofLp.1, u_c ν⟫_ℝ := by simp only [g, inner_sub_right]; ring
    linarith

/-- Set of nonnegative capability difference quotients
$\{0\} \cup \left\{ \frac{F(u) - F(u_i^*)}{\langle \mathcal{L}_{g_i} h_i(x_i), u_i^* - u
\rangle_{\mathbb{R}}} : u \in \overline{\mathcal{U}}_i \setminus \{u_i^*\} \right\}$. -/
noncomputable def resilienceRatioSet (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (Ubar : Set (ControlVec M i))
    (uStar : ControlVec M i) : Set ℝ :=
  insert (0 : ℝ) ((fun u ↦ (baseCapabilityObjective net i h_i d x1 u -
      baseCapabilityObjective net i h_i d x1 uStar) /
      ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u⟫_ℝ) '' (Ubar \ {uStar}))
/-- Definitional unfolding of `resilienceRatioSet`. -/
theorem resilienceRatioSet_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (Ubar : Set (ControlVec M i)) (uStar : ControlVec M i) :
    resilienceRatioSet net i h_i d x1 Ubar uStar =
      insert (0 : ℝ) ((fun u ↦ (baseCapabilityObjective net i h_i d x1 u -
          baseCapabilityObjective net i h_i d x1 uStar) /
          ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u⟫_ℝ) '' (Ubar \ {uStar})) := rfl
/-- Zero always belongs to `resilienceRatioSet`. -/
theorem zero_mem_resilienceRatioSet (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (Ubar : Set (ControlVec M i)) (uStar : ControlVec M i) :
    (0 : ℝ) ∈ resilienceRatioSet net i h_i d x1 Ubar uStar := Set.mem_insert 0 _

/-- Exact nonnegative resilience boundary $\nu_i^* = \sup \text{resilienceRatioSet}$. -/
noncomputable def resilienceBoundary (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (Ubar : Set (ControlVec M i)) (uStar : ControlVec M i) : ℝ :=
  sSup (resilienceRatioSet net i h_i d x1 Ubar uStar)
/-- Definitional unfolding of `resilienceBoundary`. -/
theorem resilienceBoundary_def (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) (Ubar : Set (ControlVec M i)) (uStar : ControlVec M i) :
    resilienceBoundary net i h_i d x1 Ubar uStar =
      sSup (resilienceRatioSet net i h_i d x1 Ubar uStar) := rfl
/-- Abstract nonnegativity of `resilienceBoundary` when `resilienceRatioSet` is bounded above. -/
theorem resilienceBoundary_nonneg_of_bddAbove (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) {Ubar : Set (ControlVec M i)} {uStar : ControlVec M i}
    (hbdd : BddAbove (resilienceRatioSet net i h_i d x1 Ubar uStar)) :
    0 ≤ resilienceBoundary net i h_i d x1 Ubar uStar :=
  le_csSup hbdd (zero_mem_resilienceRatioSet net i h_i d x1 Ubar uStar)

/-- Abstract characterization of `resilienceBoundary` as the least $\nu \ge 0$ where `uStar`
maximizes `quadCapabilityObjective` on `Ubar`. -/
theorem isLeast_resilienceBoundary_of_bddAbove (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (d : ControlVec M i → ControlVec M i)
    (x1 : OneHopState net.edges N i) {Ubar : Set (ControlVec M i)} {uStar : ControlVec M i}
    (hbdd : BddAbove (resilienceRatioSet net i h_i d x1 Ubar uStar))
    (hpos : ∀ u ∈ Ubar, u ≠ uStar → 0 < ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u⟫_ℝ) :
    IsLeast {ν : ℝ | 0 ≤ ν ∧ IsMaxOn (quadCapabilityObjective net i h_i d x1 ν) Ubar uStar}
      (resilienceBoundary net i h_i d x1 Ubar uStar) := by
  refine ⟨⟨resilienceBoundary_nonneg_of_bddAbove net i h_i d x1 hbdd, ?_⟩, ?_⟩
  · rw [isMaxOn_iff]; intro u hu
    by_cases heq : u = uStar
    · subst heq; exact le_rfl
    · have hle_sup := le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨u, ⟨hu, heq⟩, rfl⟩)
      rw [← resilienceBoundary_def] at hle_sup
      have hmul := (div_le_iff₀ (hpos u hu heq)).mp hle_sup
      rw [inner_sub_right] at hmul
      rw [quadCapabilityObjective_eq_base_add_nu, quadCapabilityObjective_eq_base_add_nu]; linarith
  · rintro ν ⟨hν0, hmax⟩
    refine csSup_le ⟨0, zero_mem_resilienceRatioSet net i h_i d x1 Ubar uStar⟩ ?_
    rintro r (rfl | ⟨u, ⟨hu, hne⟩, rfl⟩)
    · exact hν0
    · have hquad : quadCapabilityObjective net i h_i d x1 ν u ≤
          quadCapabilityObjective net i h_i d x1 ν uStar := hmax hu
      rw [quadCapabilityObjective_eq_base_add_nu, quadCapabilityObjective_eq_base_add_nu] at hquad
      refine (div_le_iff₀ (hpos u hu hne)).mpr ?_; rw [inner_sub_right]; linarith

/-- For every $\nu \ge \text{resilienceBoundary}$, `uStar` maximizes `quadCapabilityObjective` on
`Ubar`. -/
theorem isMaxOn_quadCapabilityObjective_of_ge_resilienceBoundary
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (d : ControlVec M i → ControlVec M i) (x1 : OneHopState net.edges N i)
    {Ubar : Set (ControlVec M i)} {uStar : ControlVec M i}
    (hbdd : BddAbove (resilienceRatioSet net i h_i d x1 Ubar uStar))
    (hpos : ∀ u ∈ Ubar, u ≠ uStar → 0 < ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u⟫_ℝ)
    {ν : ℝ} (hν : resilienceBoundary net i h_i d x1 Ubar uStar ≤ ν) :
    IsMaxOn (quadCapabilityObjective net i h_i d x1 ν) Ubar uStar := by
  rw [isMaxOn_iff]; intro u hu
  by_cases heq : u = uStar
  · subst heq; exact le_rfl
  · have hmax_star : quadCapabilityObjective net i h_i d x1
        (resilienceBoundary net i h_i d x1 Ubar uStar) u ≤
        quadCapabilityObjective net i h_i d x1
          (resilienceBoundary net i h_i d x1 Ubar uStar) uStar :=
      (isLeast_resilienceBoundary_of_bddAbove net i h_i d x1 hbdd hpos).1.2 hu
    have hgap := mul_nonneg (sub_nonneg.mpr hν) (hpos u hu heq).le
    rw [inner_sub_right] at hgap
    rw [quadCapabilityObjective_eq_base_add_nu, quadCapabilityObjective_eq_base_add_nu]
      at hmax_star ⊢
    linarith

/-- Strict uniqueness above `resilienceBoundary`: for every $\nu > \text{resilienceBoundary}$, if
`uStar ∈ Ubar`, then `uStar` is the unique maximizer of `quadCapabilityObjective` on `Ubar`. -/
theorem eq_uStar_of_isMaxOn_of_gt_resilienceBoundary
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    (d : ControlVec M i → ControlVec M i) (x1 : OneHopState net.edges N i)
    {Ubar : Set (ControlVec M i)} {uStar u_c : ControlVec M i}
    (hbdd : BddAbove (resilienceRatioSet net i h_i d x1 Ubar uStar))
    (hpos : ∀ u ∈ Ubar, u ≠ uStar → 0 < ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u⟫_ℝ)
    (huStar_mem : uStar ∈ Ubar) {ν : ℝ} (hν : resilienceBoundary net i h_i d x1 Ubar uStar < ν)
    (hu_c : u_c ∈ Ubar) (hmax : IsMaxOn (quadCapabilityObjective net i h_i d x1 ν) Ubar u_c) :
    u_c = uStar := by
  by_contra hne
  have hmax_star : quadCapabilityObjective net i h_i d x1
      (resilienceBoundary net i h_i d x1 Ubar uStar) u_c ≤
      quadCapabilityObjective net i h_i d x1
        (resilienceBoundary net i h_i d x1 Ubar uStar) uStar :=
    (isLeast_resilienceBoundary_of_bddAbove net i h_i d x1 hbdd hpos).1.2 hu_c
  have hgap := mul_pos (sub_pos.mpr hν) (hpos u_c hu_c hne)
  rw [inner_sub_right] at hgap
  have hle_uc : quadCapabilityObjective net i h_i d x1 ν uStar ≤
      quadCapabilityObjective net i h_i d x1 ν u_c := hmax huStar_mem
  rw [quadCapabilityObjective_eq_base_add_nu, quadCapabilityObjective_eq_base_add_nu]
    at hmax_star hle_uc
  linarith

private lemma abs_quadFormEval_sub_le_on_ball {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {R : ℝ} (hR : 0 ≤ R) {u w : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ ≤ R) (hw : ‖w‖ ≤ R) :
    |quadFormEval Q u - quadFormEval Q w| ≤
      (2 * R * ∑ m : Fin d, ∑ ℓ : Fin d, |Q m ℓ|) * ‖u - w‖ := by
  have hsum_eq : ∀ z : EuclideanSpace ℝ (Fin d),
      quadFormEval Q z = ∑ m : Fin d, ∑ ℓ : Fin d, Q m ℓ * z m * z ℓ := fun z ↦ by
    change ∑ m : Fin d, z m * (∑ ℓ : Fin d, Q m ℓ * z ℓ) = _
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hsum_eq u, hsum_eq w, ← Finset.sum_sub_distrib]
  have hcoord : ∀ (z : EuclideanSpace ℝ (Fin d)) (k : Fin d), |z k| ≤ ‖z‖ := fun z k ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z k
  refine (Finset.abs_sum_le_sum_abs
    (fun m : Fin d ↦ ∑ ℓ : Fin d, Q m ℓ * u m * u ℓ - ∑ ℓ : Fin d, Q m ℓ * w m * w ℓ)
    Finset.univ).trans ?_
  calc
    ∑ m : Fin d, |∑ ℓ : Fin d, Q m ℓ * u m * u ℓ - ∑ ℓ : Fin d, Q m ℓ * w m * w ℓ|
      ≤ ∑ m : Fin d, ∑ ℓ : Fin d, |Q m ℓ * u m * u ℓ - Q m ℓ * w m * w ℓ| := by
        simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_le_sum fun m _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m : Fin d, ∑ ℓ : Fin d, |Q m ℓ| * (2 * R * ‖u - w‖) := by
        refine Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun ℓ _ ↦ ?_
        have hid : Q m ℓ * u m * u ℓ - Q m ℓ * w m * w ℓ =
            Q m ℓ * ((u m - w m) * u ℓ + w m * (u ℓ - w ℓ)) := by ring
        rw [hid, abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have h1 : |(u m - w m) * u ℓ| ≤ ‖u - w‖ * R := by
          rw [abs_mul]; exact mul_le_mul (hcoord (u - w) m) ((hcoord u ℓ).trans hu)
            (abs_nonneg _) (norm_nonneg _)
        have h2 : |w m * (u ℓ - w ℓ)| ≤ R * ‖u - w‖ := by
          rw [abs_mul]; exact mul_le_mul ((hcoord w m).trans hw) (hcoord (u - w) ℓ)
            (abs_nonneg _) hR
        linarith [abs_add_le ((u m - w m) * u ℓ) (w m * (u ℓ - w ℓ))]
    _ = (2 * R * ∑ m : Fin d, ∑ ℓ : Fin d, |Q m ℓ|) * ‖u - w‖ := by
        simp only [← Finset.sum_mul]; ring

private lemma exists_lipschitz_baseCapabilityObjective_on_compact
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    {d : ControlVec M i → ControlVec M i} (x1 : OneHopState net.edges N i)
    {K : Set (ControlVec M i)} (hK : IsCompact K) (hd : LocallyLipschitz d) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ K, ∀ w ∈ K,
      |baseCapabilityObjective net i h_i d x1 u -
        baseCapabilityObjective net i h_i d x1 w| ≤ L * ‖u - w‖ := by
  obtain ⟨R, hR_ball⟩ := hK.isBounded.subset_closedBall (0 : ControlVec M i)
  have hK_norm : ∀ z ∈ K, ‖z‖ ≤ max 0 R := fun z hz ↦ by
    have hmem := hR_ball hz; rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_right 0 R)
  obtain ⟨Ld, hLd⟩ := hd.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK
  let Q := lieActuationSqH net i h_i x1.ofLp.1
  let q := crossLinearTerm net i h_i x1
  let v := lieActuationH net i h_i x1.ofLp.1
  let LQ : ℝ := 2 * max 0 R * ∑ m : Fin (M i), ∑ ℓ : Fin (M i), |Q m ℓ|
  have hLQ0 : 0 ≤ LQ := mul_nonneg (mul_nonneg zero_le_two (le_max_left 0 R))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨LQ + ‖q‖ + ‖v‖ * (Ld : ℝ), add_nonneg (add_nonneg hLQ0 (norm_nonneg q))
    (mul_nonneg (norm_nonneg v) Ld.coe_nonneg), fun u hu w hw ↦ ?_⟩
  have hsplit : baseCapabilityObjective net i h_i d x1 u -
      baseCapabilityObjective net i h_i d x1 w =
      (quadFormEval Q u - quadFormEval Q w) + ⟪q, u - w⟫_ℝ + ⟪v, d u - d w⟫_ℝ := by
    simp only [baseCapabilityObjective, inner_sub_right, Q, q, v]; ring
  rw [hsplit]
  have h1 := abs_quadFormEval_sub_le_on_ball Q (le_max_left 0 R) (hK_norm u hu) (hK_norm w hw)
  have h2 := abs_real_inner_le_norm q (u - w)
  have hd_dist : ‖d u - d w‖ ≤ (Ld : ℝ) * ‖u - w‖ := by
    simpa only [dist_eq_norm] using hLd.dist_le_mul u hu w hw
  have h3 : |⟪v, d u - d w⟫_ℝ| ≤ (‖v‖ * (Ld : ℝ)) * ‖u - w‖ :=
    (abs_real_inner_le_norm v (d u - d w)).trans
      ((mul_le_mul_of_nonneg_left hd_dist (norm_nonneg v)).trans_eq (mul_assoc _ _ _).symm)
  linarith [abs_add_le (quadFormEval Q u - quadFormEval Q w + ⟪q, u - w⟫_ℝ) ⟪v, d u - d w⟫_ℝ,
    abs_add_le (quadFormEval Q u - quadFormEval Q w) ⟪q, u - w⟫_ℝ]

/-- Boundedness above of `resilienceRatioSet` on any `boxControlSet lo hi` under
`LocallyLipschitz d` and `AllEntriesNonzero (lieActuationH net i h_i x1.ofLp.1)`. -/
theorem bddAbove_resilienceRatioSet_of_box (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (x1 : OneHopState net.edges N i) (lo hi : Fin (M i) → ℝ)
    (hd : LocallyLipschitz d) (hv : AllEntriesNonzero (lieActuationH net i h_i x1.ofLp.1)) :
    BddAbove (resilienceRatioSet net i h_i d x1 (boxControlSet lo hi)
      (boxTrueMaximizer (lieActuationH net i h_i x1.ofLp.1) lo hi)) := by
  let uStar := boxTrueMaximizer (lieActuationH net i h_i x1.ofLp.1) lo hi
  rcases Nat.eq_zero_or_pos (M i) with hM0 | hM
  · refine ⟨0, ?_⟩; rintro r (rfl | ⟨u, ⟨_, hne⟩, rfl⟩)
    · exact le_rfl
    · exact (hne (by ext m; exact Fin.elim0 (hM0 ▸ m))).elim
  · obtain ⟨L, hL0, hLip⟩ := exists_lipschitz_baseCapabilityObjective_on_compact net i h_i x1
      ((isCompact_boxControlSet lo hi).insert uStar) hd
    let c := minAbsEntry hM (lieActuationH net i h_i x1.ofLp.1)
    have hc_pos : 0 < c := hv.minAbsEntry_pos hM
    refine ⟨L / c, ?_⟩; rintro r (rfl | ⟨u, ⟨hu, hne⟩, rfl⟩)
    · exact div_nonneg hL0 hc_pos.le
    · have hnorm_pos : 0 < ‖uStar - u‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      have hden_ge := inner_lieActuationH_sub_boxTrueMaximizer_ge net i h_i x1.ofLp.1 hM hu
      have hden_pos := lt_of_lt_of_le (mul_pos hc_pos hnorm_pos) hden_ge
      have habs := hLip u (Set.mem_insert_of_mem uStar hu) uStar (Set.mem_insert uStar _)
      rw [norm_sub_rev] at habs; rw [div_le_div_iff₀ hden_pos hc_pos]
      calc
        (baseCapabilityObjective net i h_i d x1 u -
            baseCapabilityObjective net i h_i d x1 uStar) * c
          ≤ (L * ‖uStar - u‖) * c :=
            mul_le_mul_of_nonneg_right ((le_abs_self _).trans habs) hc_pos.le
        _ = L * (c * ‖uStar - u‖) := by ring
        _ ≤ L * ⟪lieActuationH net i h_i x1.ofLp.1, uStar - u⟫_ℝ :=
            mul_le_mul_of_nonneg_left hden_ge hL0

/-- Nonnegativity of `resilienceBoundary` on any `boxControlSet lo hi` under `LocallyLipschitz d`
and `AllEntriesNonzero (lieActuationH net i h_i x1.ofLp.1)`. -/
theorem resilienceBoundary_nonneg_of_box (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (x1 : OneHopState net.edges N i) (lo hi : Fin (M i) → ℝ)
    (hd : LocallyLipschitz d) (hv : AllEntriesNonzero (lieActuationH net i h_i x1.ofLp.1)) :
    0 ≤ resilienceBoundary net i h_i d x1 (boxControlSet lo hi)
      (boxTrueMaximizer (lieActuationH net i h_i x1.ofLp.1) lo hi) :=
  resilienceBoundary_nonneg_of_bddAbove net i h_i d x1
    (bddAbove_resilienceRatioSet_of_box net i h_i x1 lo hi hd hv)

private lemma inner_pos_of_mem_box_ne_uStar (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) (x_i : NodeState N i) (lo hi : Fin (M i) → ℝ)
    (hv : AllEntriesNonzero (lieActuationH net i h_i x_i))
    {u : ControlVec M i} (hu : u ∈ boxControlSet lo hi)
    (hne : u ≠ boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi) :
    0 < ⟪lieActuationH net i h_i x_i,
      boxTrueMaximizer (lieActuationH net i h_i x_i) lo hi - u⟫_ℝ := by
  rcases Nat.eq_zero_or_pos (M i) with hM0 | hM
  · exact (hne (by ext m; exact Fin.elim0 (hM0 ▸ m))).elim
  · exact lt_of_lt_of_le
      (mul_pos (hv.minAbsEntry_pos hM) (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))))
      (inner_lieActuationH_sub_boxTrueMaximizer_ge net i h_i x_i hM hu)

/-- Exact characterization of `resilienceBoundary` on `boxControlSet lo hi` as the minimum gain sum
$\nu_i \ge 0$ at which `boxTrueMaximizer` maximizes `quadCapabilityObjective`. -/
theorem isLeast_resilienceBoundary_of_box (net : ControlAffineNetwork n N M) (i : Fin n)
    (h_i : NodeState N i → ℝ) {d : ControlVec M i → ControlVec M i}
    (x1 : OneHopState net.edges N i) (lo hi : Fin (M i) → ℝ)
    (hd : LocallyLipschitz d) (hv : AllEntriesNonzero (lieActuationH net i h_i x1.ofLp.1)) :
    IsLeast {ν : ℝ | 0 ≤ ν ∧ IsMaxOn (quadCapabilityObjective net i h_i d x1 ν)
        (boxControlSet lo hi) (boxTrueMaximizer (lieActuationH net i h_i x1.ofLp.1) lo hi)}
      (resilienceBoundary net i h_i d x1 (boxControlSet lo hi)
        (boxTrueMaximizer (lieActuationH net i h_i x1.ofLp.1) lo hi)) :=
  isLeast_resilienceBoundary_of_bddAbove net i h_i d x1
    (bddAbove_resilienceRatioSet_of_box net i h_i x1 lo hi hd hv)
    (fun _ hu hne ↦ inner_pos_of_mem_box_ne_uStar net i h_i x1.ofLp.1 lo hi hv hu hne)

/-- Strict uniqueness of `boxTrueMaximizer` for `quadCapabilityObjective` at every $\nu > \nu_i^*$
on `boxControlSet lo hi`. -/
theorem eq_uStar_of_isMaxOn_of_gt_resilienceBoundary_of_box
    (net : ControlAffineNetwork n N M) (i : Fin n) (h_i : NodeState N i → ℝ)
    {d : ControlVec M i → ControlVec M i} (x1 : OneHopState net.edges N i) {lo hi : Fin (M i) → ℝ}
    (hd : LocallyLipschitz d) (hv : AllEntriesNonzero (lieActuationH net i h_i x1.ofLp.1))
    {ν : ℝ} (hν : resilienceBoundary net i h_i d x1 (boxControlSet lo hi)
      (boxTrueMaximizer (lieActuationH net i h_i x1.ofLp.1) lo hi) < ν)
    {u_c : ControlVec M i} (hu_c : u_c ∈ boxControlSet lo hi)
    (hmax : IsMaxOn (quadCapabilityObjective net i h_i d x1 ν) (boxControlSet lo hi) u_c) :
    u_c = boxTrueMaximizer (lieActuationH net i h_i x1.ofLp.1) lo hi :=
  eq_uStar_of_isMaxOn_of_gt_resilienceBoundary net i h_i d x1
    (bddAbove_resilienceRatioSet_of_box net i h_i x1 lo hi hd hv)
    (fun _ hu hne ↦ inner_pos_of_mem_box_ne_uStar net i h_i x1.ofLp.1 lo hi hv hu hne)
    (boxTrueMaximizer_mem_boxControlSet _ (boxControlSet_nonempty_iff.mp ⟨u_c, hu_c⟩))
    hν hu_c hmax

/-! #### Smooth Disk Counterexample Witnessing Absence of Any Finite Resilience Threshold -/

/-- One-node, two-state, two-input control-affine network $\dot{x}_{0,0} = x_{0,0} + u_{0,0}$,
$\dot{x}_{0,1} = -x_{0,1} + u_{0,1}$ for the smooth unit-disk sharpness witness. -/
def smoothDiskCounterexampleNet : ControlAffineNetwork 1 (fun _ ↦ 2) (fun _ ↦ 2) where
  edges := ∅
  drift _ x1 := WithLp.toLp 2 ![x1.ofLp.1 0, -(x1.ofLp.1 1)]
  actuation _ _ := 1
/-- Smooth linear barrier $h_0(x_0) = x_{0,0} + x_{0,1}$ on `smoothDiskCounterexampleNet`. -/
def smoothDiskCounterexampleBarrier (x0 : NodeState (fun _ : Fin 1 ↦ 2) 0) : ℝ := x0 0 + x0 1
/-- Unique linear maximizer $u^* = (1 / \sqrt{2}, 1 / \sqrt{2})^\top$ on the closed unit disk. -/
noncomputable def smoothDiskMaximizer : ControlVec (fun _ : Fin 1 ↦ 2) 0 :=
  WithLp.toLp 2 ![1 / Real.sqrt 2, 1 / Real.sqrt 2]

private lemma fderiv_smoothDiskCounterexampleBarrier (y : NodeState (fun _ : Fin 1 ↦ 2) 0) :
    fderiv ℝ smoothDiskCounterexampleBarrier y =
      PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0 +
        PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1 :=
  ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.add
    (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).fderiv

private lemma lieActuationH_smoothDiskCounterexampleNet (y : NodeState (fun _ : Fin 1 ↦ 2) 0) :
    lieActuationH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier y =
      WithLp.toLp 2 ![1, 1] := by
  ext m; rw [lieActuationH_apply, fderiv_smoothDiskCounterexampleBarrier]
  fin_cases m <;> simp [smoothDiskCounterexampleNet]

private lemma quadCapabilityObjective_smoothDiskCounterexampleNet
    (x1 : OneHopState smoothDiskCounterexampleNet.edges (fun _ ↦ 2) 0)
    (ν : ℝ) (u : ControlVec (fun _ : Fin 1 ↦ 2) 0) :
    quadCapabilityObjective smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier
      (fun _ ↦ 0) x1 ν u = (1 + ν) * u 0 + (-1 + ν) * u 1 := by
  have hact_fderiv0 : ∀ (m : Fin 2) (v : NodeState (fun _ : Fin 1 ↦ 2) 0),
      fderiv ℝ (fun y : NodeState (fun _ : Fin 1 ↦ 2) 0 ↦
        (lieActuationH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier y).ofLp m)
        x1.ofLp.1 v = 0 := fun m v ↦ by
    have hc : (fun y : NodeState (fun _ : Fin 1 ↦ 2) 0 ↦
        (lieActuationH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier y).ofLp m) =
        fun _ ↦ (1 : ℝ) := by
      ext y; rw [lieActuationH_smoothDiskCounterexampleNet]; fin_cases m <;> rfl
    rw [hc]; simp
  have hsq : lieActuationSqH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier
      x1.ofLp.1 = 0 := by ext m ℓ; exact hact_fderiv0 m _
  have hda : lieDriftActuationH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier
      x1 = 0 := by ext m; exact hact_fderiv0 m _
  have hslice : (fun y : NodeState (fun _ : Fin 1 ↦ 2) 0 ↦
      lieDriftH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier
        (WithLp.toLp 2 (y, x1.ofLp.2))) = fun y ↦ y 0 - y 1 := by
    ext y; change fderiv ℝ smoothDiskCounterexampleBarrier y
      (smoothDiskCounterexampleNet.drift 0 (WithLp.toLp 2 (y, x1.ofLp.2))) = y 0 - y 1
    rw [fderiv_smoothDiskCounterexampleBarrier]; simp [smoothDiskCounterexampleNet]; ring
  have hfslice : fderiv ℝ (fun y : NodeState (fun _ : Fin 1 ↦ 2) 0 ↦ y 0 - y 1) x1.ofLp.1 =
      PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0 -
        PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1 :=
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).hasFDerivAt.sub
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).hasFDerivAt).fderiv
  have had : lieActuationDriftH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier
      x1 = WithLp.toLp 2 ![1, -1] := by
    ext m; change fderiv ℝ (fun y : NodeState (fun _ : Fin 1 ↦ 2) 0 ↦
      lieDriftH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier
        (WithLp.toLp 2 (y, x1.ofLp.2))) x1.ofLp.1
      (smoothDiskCounterexampleNet.actuationCol 0 m x1.ofLp.1) = (![1, -1] : Fin 2 → ℝ) m
    rw [hslice, hfslice]; fin_cases m <;> simp [smoothDiskCounterexampleNet]
  have hcross : crossLinearTerm smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier x1 =
      WithLp.toLp 2 ![1, -1] := by
    change lieDriftActuationH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier x1 +
      lieActuationDriftH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier x1 = _
    rw [hda, had, zero_add]
  have hquad0 : quadFormEval
      (lieActuationSqH smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier x1.ofLp.1)
      u = 0 := by
    rw [hsq]
    change ∑ m : Fin 2, u m * ∑ ℓ : Fin 2, (0 : Matrix (Fin 2) (Fin 2) ℝ) m ℓ * u ℓ = 0; simp
  simp only [quadCapabilityObjective, hquad0, hcross, lieActuationH_smoothDiskCounterexampleNet,
    inner_zero_right, zero_add, add_zero, inner_add_left, real_inner_smul_left,
    euclidean_inner_eq_sum, Fin.sum_univ_two]
  change (1 * u 0 + (-1) * u 1) + ν * (1 * u 0 + 1 * u 1) = (1 + ν) * u 0 + (-1 + ν) * u 1; ring

private lemma mem_closedUnitDisk_iff (u : ControlVec (fun _ : Fin 1 ↦ 2) 0) :
    u ∈ Metric.closedBall (0 : ControlVec (fun _ : Fin 1 ↦ 2) 0) 1 ↔ u 0 ^ 2 + u 1 ^ 2 ≤ 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  exact ⟨fun h ↦ by nlinarith [norm_nonneg u], fun h ↦ le_of_sq_le_sq (by linarith) zero_le_one⟩

/-- Smooth unit-disk counterexample: on $\overline{\mathcal{U}}_0 = \overline{B}(0, 1) \subseteq
\mathbb{R}^2$, all regularity and `AllEntriesNonzero` hypotheses hold and $u^* =
(1/\sqrt{2}, 1/\sqrt{2})^\top$ uniquely maximizes `trueSafetyObjective` (so maximizers converge as
$\nu \to +\infty$), yet for every $\nu \in \mathbb{R}$, $u^*$ fails to maximize
`quadCapabilityObjective`. -/
theorem counterexample_lemma2_smooth_disk_no_finite_threshold :
    let net := smoothDiskCounterexampleNet
    let h0 := smoothDiskCounterexampleBarrier
    let Ubar : Set (ControlVec (fun _ : Fin 1 ↦ 2) 0) := Metric.closedBall 0 1
    IsLocallyLipschitzNetwork net ∧ ContDiff ℝ 2 h0 ∧ IsCompact Ubar ∧ Convex ℝ Ubar ∧
      AllEntriesNonzero (lieActuationH net 0 h0 0) ∧ smoothDiskMaximizer ∈ Ubar ∧
      IsMaxOn (trueSafetyObjective net 0 h0 0) Ubar smoothDiskMaximizer ∧
      (∀ u ∈ Ubar, IsMaxOn (trueSafetyObjective net 0 h0 0) Ubar u → u = smoothDiskMaximizer) ∧
      ∀ ν : ℝ, ¬ IsMaxOn (quadCapabilityObjective net 0 h0 (fun _ ↦ 0) 0 ν) Ubar
        smoothDiskMaximizer := by
  intro net h0 Ubar
  have hlip : IsLocallyLipschitzNetwork net := by
    intro i; fin_cases i; refine ⟨?_, LocallyLipschitz.const _⟩
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun x1 y1 ↦ ?_).locallyLipschitz
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsq1 : ‖net.drift 0 x1 - net.drift 0 y1‖ ^ 2 = ‖x1.ofLp.1 - y1.ofLp.1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, net,
        smoothDiskCounterexampleNet]
      change (x1.ofLp.1 0 - y1.ofLp.1 0) ^ 2 + (-(x1.ofLp.1 1) - -(y1.ofLp.1 1)) ^ 2 =
        (x1.ofLp.1 0 - y1.ofLp.1 0) ^ 2 + (x1.ofLp.1 1 - y1.ofLp.1 1) ^ 2; ring
    have hsq2 : ‖x1.ofLp.1 - y1.ofLp.1‖ ^ 2 ≤ ‖x1 - y1‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]; exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_sq_le_sq (hsq1 ▸ hsq2) (norm_nonneg _)
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  let s : ℝ := 1 / Real.sqrt 2
  have hs_mul : s * Real.sqrt 2 = 1 := div_mul_cancel₀ 1 hsqrt2_pos.ne'
  have hs_sq : s ^ 2 = 1 / 2 := by dsimp [s]; rw [div_pow, one_pow, hsqrt2_sq]
  have hs_id : ∀ u : ControlVec (fun _ : Fin 1 ↦ 2) 0,
      (u 0 - s) ^ 2 + (u 1 - s) ^ 2 =
        (u 0 ^ 2 + u 1 ^ 2 - 1) + Real.sqrt 2 * (Real.sqrt 2 - (u 0 + u 1)) := fun u ↦ by
    nlinarith [hs_mul, hs_sq, hsqrt2_sq]
  have huStar_mem : smoothDiskMaximizer ∈ Ubar := by
    rw [mem_closedUnitDisk_iff]; change s ^ 2 + s ^ 2 ≤ 1; linarith [hs_sq]
  have htrue_val : ∀ u : ControlVec (fun _ : Fin 1 ↦ 2) 0,
      trueSafetyObjective net 0 h0 0 u = u 0 + u 1 := fun u ↦ by
    dsimp only [net, h0]; rw [trueSafetyObjective_def, lieActuationH_smoothDiskCounterexampleNet,
      euclidean_inner_eq_sum, Fin.sum_univ_two]
    change 1 * u 0 + 1 * u 1 = u 0 + u 1; ring
  have huStar_true : trueSafetyObjective net 0 h0 0 smoothDiskMaximizer = Real.sqrt 2 := by
    rw [htrue_val]; change s + s = Real.sqrt 2; nlinarith [hs_mul, hsqrt2_sq]
  have huStar_max : IsMaxOn (trueSafetyObjective net 0 h0 0) Ubar smoothDiskMaximizer := by
    rw [isMaxOn_iff]; intro u hu; rw [htrue_val u, huStar_true]
    nlinarith [(mem_closedUnitDisk_iff u).mp hu, hs_id u, sq_nonneg (u 0 - s),
      sq_nonneg (u 1 - s), hsqrt2_pos]
  have huStar_uniq : ∀ u ∈ Ubar,
      IsMaxOn (trueSafetyObjective net 0 h0 0) Ubar u → u = smoothDiskMaximizer := by
    intro u hu hmax
    have hge : trueSafetyObjective net 0 h0 0 smoothDiskMaximizer ≤
        trueSafetyObjective net 0 h0 0 u := hmax huStar_mem
    rw [htrue_val u, huStar_true] at hge
    have h0_sq : (u 0 - s) ^ 2 ≤ 0 := by
      nlinarith [(mem_closedUnitDisk_iff u).mp hu, hs_id u, sq_nonneg (u 1 - s), hsqrt2_pos]
    have h1_sq : (u 1 - s) ^ 2 ≤ 0 := by
      nlinarith [(mem_closedUnitDisk_iff u).mp hu, hs_id u, sq_nonneg (u 0 - s), hsqrt2_pos]
    ext m; fin_cases m
    · change u 0 = s; linarith [sq_eq_zero_iff.mp (le_antisymm h0_sq (sq_nonneg _))]
    · change u 1 = s; linarith [sq_eq_zero_iff.mp (le_antisymm h1_sq (sq_nonneg _))]
  have hv : AllEntriesNonzero (lieActuationH net 0 h0 0) := fun m ↦ by
    dsimp only [net, h0]; rw [lieActuationH_smoothDiskCounterexampleNet]
    fin_cases m <;> exact one_ne_zero
  refine ⟨hlip,
    ((PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 0).contDiff.add
      (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) 1).contDiff),
    isCompact_closedBall 0 1, convex_closedBall 0 1,
    hv, huStar_mem, huStar_max, huStar_uniq, ?_⟩
  intro ν hmax
  let r : ℝ := Real.sqrt (2 * ν ^ 2 + 2)
  have hr_sq : r ^ 2 = 2 * ν ^ 2 + 2 := Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let uν : ControlVec (fun _ : Fin 1 ↦ 2) 0 := WithLp.toLp 2 ![(1 + ν) / r, (-1 + ν) / r]
  have huν_mem : uν ∈ Ubar := by
    rw [mem_closedUnitDisk_iff]; change ((1 + ν) / r) ^ 2 + ((-1 + ν) / r) ^ 2 ≤ 1
    rw [div_pow, div_pow, ← add_div, hr_sq, div_le_one (by positivity)]; linarith
  have hle : quadCapabilityObjective smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier
      (fun _ ↦ 0) 0 ν uν ≤
      quadCapabilityObjective smoothDiskCounterexampleNet 0 smoothDiskCounterexampleBarrier
        (fun _ ↦ 0) 0 ν smoothDiskMaximizer := hmax huν_mem
  rw [quadCapabilityObjective_smoothDiskCounterexampleNet,
    quadCapabilityObjective_smoothDiskCounterexampleNet] at hle
  have hval_uν : (1 + ν) * uν 0 + (-1 + ν) * uν 1 = r := by
    change (1 + ν) * ((1 + ν) / r) + (-1 + ν) * ((-1 + ν) / r) = r
    have hne : r ≠ 0 := hr_pos.ne'
    field_simp [hne]; linarith [hr_sq]
  have hval_star : (1 + ν) * smoothDiskMaximizer 0 + (-1 + ν) * smoothDiskMaximizer 1 =
      Real.sqrt 2 * ν := by
    change (1 + ν) * s + (-1 + ν) * s = Real.sqrt 2 * ν; nlinarith [hs_mul, hsqrt2_sq]
  rw [hval_uν, hval_star] at hle
  have hsq_le : r ^ 2 ≤ (Real.sqrt 2 * ν) ^ 2 := by
    by_cases hν0 : 0 ≤ Real.sqrt 2 * ν
    · exact pow_le_pow_left₀ hr_pos.le hle 2
    · linarith [hr_pos]
  rw [hr_sq, mul_pow, hsqrt2_sq] at hsq_le; linarith

end ResilienceBoundary

end Papers.arxiv_2410_16280
