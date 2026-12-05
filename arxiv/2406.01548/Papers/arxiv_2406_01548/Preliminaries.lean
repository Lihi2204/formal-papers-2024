module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadek Belamfedel Alaoui, Adnane Saoud, "How
   to discretize continuous state-action spaces in Q-learning: A symbolic control approach",
   arXiv:2406.01548 (v1), https://arxiv.org/abs/2406.01548. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Rel
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi

/-!
# Continuous Control Systems, Admissible Inputs, and Continuous Q-Iteration

Foundational definitions and regularity results for continuous-space discrete-time control systems
and continuous Q-value iteration, formalized under standard Lean axioms from
`main.tex` (`arXiv:2406.01548v1`, Sections III, IV, and V):

1. **Coordinate $\ell_\infty$ unit ball and uniform coordinate grids (Section III-A)**:
   `unitInfBall`, `gridPoints`, membership and simplification lemmas, nonemptiness on boxes
   `gridPoints_nonempty_of_box`, and finiteness on bounded sets `finite_gridPoints_of_isBounded`.
2. **Concrete control system and trajectories (Section III-B, Eq. (1); Section IV, Eqs. (7)–(8))**:
   state-dependent enabled inputs `enabledInputs`, deterministic transition relation
   `concreteTransRel`, open-loop rollout `openLoopTraj`, closed-loop rollout `closedLoopTraj`,
   compactness of `enabledInputs`, and state-invariance lemmas.
3. **Standing Lipschitz assumptions and admissible-input regularity (Assumptions 1–2, Lemma 1)**:
   `IsDynamicsLipschitz`, `IsAdmissibleHausdorffLipschitz`, `IsRewardLipschitz`, constant-input and
   finite-state input-Lipschitz results (`isAdmissibleHausdorffLipschitz_const`,
   `exists_input_lipschitz_of_finite`), the `[0, 1]` counterexample to un-repaired Lemma 1
   (`not_all_pairs_input_lipschitz_unitInterval`), and compact reward boundedness
   (`exists_reward_bound_of_compact`).
4. **Continuous Q-value iteration and Lipschitz propagation (Eqs. (2), (15), (20))**: discounted
   infinite-horizon return `contDiscountedReturn`, Bellman optimality operator `contBellmanOp`,
   iterative Q-functions `contQIter`, initial Q-Lipschitz predicate `IsQInitLipschitz`, recursive
   Lipschitz constants `contQLipState` and `contQLipAction`, boundedness and attainment
   (`contQIter_bddAbove`, `exists_mem_attains_contQIter`), and `contQIter_lipschitz`.
5. **Bellman contraction and uniform convergence**: geometric convergence of `contQIter` for
   $0 \le \gamma < 1$ to a unique bounded continuous solution of the continuous Bellman optimality
   equation (`exists_contOptQ_limit`), plus a two-dimensional nonlinear benchmark witness.

## Main declarations

* `unitInfBall`, `gridPoints`, `gridPoints_mono`, `gridPoints_nonempty_of_box`,
  `gridPoints_nonempty_of_box_le_inf'`, `gridPoints_nonempty_of_biUnion_box`,
  `finite_gridPoints_of_isBounded`, `enabledInputs`, `isCompact_enabledInputs`, `concreteTransRel`,
  `openLoopTraj`, `closedLoopTraj`.
* `IsDynamicsLipschitz`, `IsAdmissibleHausdorffLipschitz`, `isAdmissibleHausdorffLipschitz_const`,
  `exists_input_lipschitz_of_finite`, `not_all_pairs_input_lipschitz_unitInterval`,
  `IsRewardLipschitz`, `exists_reward_bound_of_compact`.
* `contDiscountedReturn`, `contBellmanOp`, `contQIter`, `IsQInitLipschitz`, `contQLipState`,
  `contQLipAction`, `contQIter_bddAbove`, `exists_mem_attains_contQIter`, `contQIter_lipschitz`,
  `exists_contOptQ_limit`, `exists_contOptQ_limit_of_compact`, `contDiscountedReturn_le_of_bellman`.

## Source correspondence

* Section III-A: `unitInfBall`, `gridPoints`, `gridPoints_mono`, `gridPoints_nonempty_of_box`,
  `gridPoints_nonempty_of_box_le_inf'`, `gridPoints_nonempty_of_biUnion_box`.
* Section III-B (Eq. (1), Assumption 1 `\label{Assum1}`, Assumption 2 `\label{Compact}`, Lemma 1
  `\label{Lemma1}`) & Section IV (Eqs. (7)–(8), Assumption 3 `\label{Assum2}`): `enabledInputs`,
  `concreteTransRel`, `openLoopTraj`, `closedLoopTraj`, `IsDynamicsLipschitz`,
  `IsAdmissibleHausdorffLipschitz`, `exists_input_lipschitz_of_finite`, `IsRewardLipschitz`,
  `exists_reward_bound_of_compact`.
* Section III-C (Eq. (2)) & Section V (Assumption 4 `\label{Assum4}`, Theorem 4 `\label{Eq15}`):
  `contDiscountedReturn`, `contQIter`, `IsQInitLipschitz`, `contQLipState`,
  `contQLipAction`, `contQIter_bddAbove`, `exists_mem_attains_contQIter`, `contQIter_lipschitz`,
  `exists_contOptQ_limit`.

## Formalization Notes

* In Section III-B (`\label{Lemma1}` of `arXiv:2406.01548v1`), the all-pairs inequality
  $\|v - \bar{v}\| \le L_{\mathcal{A}} \|\xi - \bar{\xi}\|$ for all $\xi \neq \bar{\xi}$ in
  $\mathcal{S}$ and all $v \in \mathcal{A}(\xi)$, $\bar{v} \in \mathcal{A}(\bar{\xi})$ does not
  hold on infinite compact state spaces such as $\mathcal{S} = [0, 1]$ with $\mathcal{A}(\xi) =
  [0, 1]$, because $\inf_{\xi \neq \bar{\xi}} \|\xi - \bar{\xi}\| = 0$
  (`not_all_pairs_input_lipschitz_unitInterval`). The inequality holds when $\mathcal{S}$ is finite
  (`exists_input_lipschitz_of_finite`), and the proof of Theorem 4 only requires the one-sided
  Hausdorff-Lipschitz property `IsAdmissibleHausdorffLipschitz` (which holds with
  $L_{\mathcal{A}} = 0$ whenever $\mathcal{A}(\xi)$ is constant on $\mathcal{S}$).
* In Section V (`\label{Eq21}` of `arXiv:2406.01548v1`), when $q^{(0)}$ depends on the action $v$
  with Lipschitz constant $L_v^{(0)} > 0$ and the admissible input set $\mathcal{A}(\xi)$ varies
  with Hausdorff-Lipschitz constant $L_{\mathcal{A}} > 0$, the step-$1$ Lipschitz constants carry
  the extra term $\gamma L_v^{(0)} L_{\mathcal{A}} L_{f\xi}$ and
  $\gamma L_v^{(0)} L_{\mathcal{A}} L_{fv}$ as captured by `contQLipState` and `contQLipAction`
  (reducing to $L_{g\xi}$ and $L_{gv}$ when $q^{(0)} = 0$ or $L_{\mathcal{A}} = 0$).
-/

@[expose] public section
noncomputable section

open PaperLib
open scoped BigOperators Topology

namespace Papers.arxiv_2406_01548

/-! ### Notation: Infinity Unit Ball and Uniform Coordinate Grids -/

section Notation

/-- The closed unit ball in `Fin n → ℝ` with respect to the default supremum ($\ell_\infty$)
norm. -/
def unitInfBall (n : ℕ) : Set (Fin n → ℝ) := Metric.closedBall 0 1

/-- Definitional unfolding of `unitInfBall`. -/
theorem unitInfBall_def (n : ℕ) : unitInfBall n = Metric.closedBall 0 1 := rfl

/-- Coordinatewise characterization of membership in `unitInfBall n`. -/
@[simp, grind =]
theorem mem_unitInfBall_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitInfBall n ↔ ∀ i, |x i| ≤ 1 := by
  rw [unitInfBall_def, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [Real.norm_eq_abs]

/-- The origin belongs to `unitInfBall n`. -/
theorem zero_mem_unitInfBall (n : ℕ) : (0 : Fin n → ℝ) ∈ unitInfBall n :=
  mem_unitInfBall_iff.mpr fun _ ↦ by simp

/-- The unit $\ell_\infty$ ball `unitInfBall n` is compact in `Fin n → ℝ`. -/
theorem isCompact_unitInfBall (n : ℕ) : IsCompact (unitInfBall n) := isCompact_closedBall 0 1

/-- Uniform coordinate grid of spacing `η` restricted to `S ⊆ Fin n → ℝ`, returning `S` itself
when `η = 0`. -/
def gridPoints {n : ℕ} (S : Set (Fin n → ℝ)) (η : ℝ) : Set (Fin n → ℝ) :=
  if η = 0 then S else {x ∈ S | ∀ i, ∃ k : ℤ, x i = (k : ℝ) * η}

/-- Definitional unfolding of `gridPoints`. -/
theorem gridPoints_def {n : ℕ} (S : Set (Fin n → ℝ)) (η : ℝ) :
    gridPoints S η = if η = 0 then S else {x ∈ S | ∀ i, ∃ k : ℤ, x i = (k : ℝ) * η} := rfl

/-- At zero spacing `η = 0`, `gridPoints S 0` reduces to `S`. -/
@[simp, grind =]
theorem gridPoints_zero {n : ℕ} (S : Set (Fin n → ℝ)) : gridPoints S 0 = S := by
  rw [gridPoints_def]; split_ifs with h <;> [rfl; exact False.elim (h rfl)]

/-- At nonzero spacing `η ≠ 0`, `gridPoints S η` consists of points in `S` whose coordinates are
integer multiples of `η`. -/
theorem gridPoints_of_ne_zero {n : ℕ} {S : Set (Fin n → ℝ)} {η : ℝ} (hη : η ≠ 0) :
    gridPoints S η = {x ∈ S | ∀ i, ∃ k : ℤ, x i = (k : ℝ) * η} := by
  rw [gridPoints_def]; split_ifs with h <;> [exact False.elim (hη h); rfl]

/-- Membership characterization for `gridPoints S η`. -/
theorem mem_gridPoints_iff {n : ℕ} {S : Set (Fin n → ℝ)} {η : ℝ} {x : Fin n → ℝ} :
    x ∈ gridPoints S η ↔ x ∈ S ∧ (η = 0 ∨ ∀ i, ∃ k : ℤ, x i = (k : ℝ) * η) := by
  by_cases hη : η = 0
  · subst hη; simp
  · rw [gridPoints_of_ne_zero hη]; simp [hη]

/-- Every point of `gridPoints S η` belongs to `S`. -/
theorem gridPoints_subset {n : ℕ} (S : Set (Fin n → ℝ)) (η : ℝ) :
    gridPoints S η ⊆ S := fun _ hx ↦ (mem_gridPoints_iff.mp hx).1

/-- A coordinate box $\prod_{i=1}^n [c_i, d_i]$ contains at least one grid point of spacing `η`
whenever $0 \le \eta \le d_i - c_i$ for every coordinate $i$. -/
theorem gridPoints_nonempty_of_box {n : ℕ} (c d : Fin n → ℝ) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : ∀ i, η ≤ d i - c i) :
    (gridPoints (Set.univ.pi fun i ↦ Set.Icc (c i) (d i)) η).Nonempty := by
  rcases eq_or_lt_of_le hη₀ with rfl | hηpos
  · exact ⟨c, mem_gridPoints_iff.mpr ⟨Set.mem_univ_pi.mpr fun i ↦
      ⟨le_rfl, by linarith [hη i]⟩, Or.inl rfl⟩⟩
  · refine ⟨fun i ↦ (⌈c i / η⌉ : ℝ) * η, mem_gridPoints_iff.mpr ⟨Set.mem_univ_pi.mpr fun i ↦ ?_,
      Or.inr fun i ↦ ⟨⌈c i / η⌉, rfl⟩⟩⟩
    refine ⟨(div_le_iff₀ hηpos).mp (Int.le_ceil (c i / η)), ?_⟩
    have hlt := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (c i / η)) hηpos
    have hdiv : (c i / η + 1) * η = c i + η := by
      rw [add_mul, div_mul_cancel₀ _ hηpos.ne', one_mul]
    linarith [hη i]

/-- A nonempty-indexed coordinate box $\prod_{i=1}^n [c_i, d_i]$ contains at least one grid point of
spacing `η` whenever $0 \le \eta \le \min_i (d_i - c_i)$. -/
theorem gridPoints_nonempty_of_box_le_inf' {n : ℕ} [NeZero n] (c d : Fin n → ℝ) {η : ℝ}
    (hη₀ : 0 ≤ η) (hη : η ≤ Finset.univ.inf' Finset.univ_nonempty fun i ↦ d i - c i) :
    (gridPoints (Set.univ.pi fun i ↦ Set.Icc (c i) (d i)) η).Nonempty :=
  gridPoints_nonempty_of_box c d hη₀ fun i ↦
    le_trans hη (Finset.inf'_le (fun j ↦ d j - c j) (Finset.mem_univ i))

/-- Monotonicity of `gridPoints` with respect to set inclusion. -/
theorem gridPoints_mono {n : ℕ} {S T : Set (Fin n → ℝ)} (hST : S ⊆ T) (η : ℝ) :
    gridPoints S η ⊆ gridPoints T η := fun _ hx ↦
  mem_gridPoints_iff.mpr ⟨hST (mem_gridPoints_iff.mp hx).1, (mem_gridPoints_iff.mp hx).2⟩

/-- A finite union of coordinate boxes $\bigcup_{j \in J} \prod_{i=1}^n [c_i^j, d_i^j]$ contains at
least one grid point of spacing `η` whenever $J$ is nonempty and $0 \le \eta \le \min_{j, i}
(d_i^j - c_i^j)$. -/
theorem gridPoints_nonempty_of_biUnion_box {n : ℕ} [NeZero n] {ι : Type*} (J : Finset ι)
    (hJ : J.Nonempty) (c d : ι → Fin n → ℝ) {η : ℝ} (hη₀ : 0 ≤ η)
    (hη : η ≤ J.inf' hJ fun j ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ d j i - c j i) :
    (gridPoints (⋃ j ∈ J, Set.univ.pi fun i ↦ Set.Icc (c j i) (d j i)) η).Nonempty := by
  obtain ⟨j₀, hj₀⟩ := hJ
  obtain ⟨x, hx⟩ := gridPoints_nonempty_of_box_le_inf' (c j₀) (d j₀) hη₀
    (hη.trans (Finset.inf'_le _ hj₀))
  exact ⟨x, gridPoints_mono (Set.subset_biUnion_of_mem hj₀) η hx⟩

/-- For any bounded subset `S ⊆ Fin n → ℝ` and nonzero spacing `η ≠ 0`, `gridPoints S η` is
finite. -/
theorem finite_gridPoints_of_isBounded {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS : Bornology.IsBounded S) {η : ℝ} (hη : η ≠ 0) : (gridPoints S η).Finite := by
  obtain ⟨R, hR⟩ := hS.exists_norm_le
  let K : ℤ := ⌈R / |η|⌉
  have hbox : (Set.univ.pi fun (_ : Fin n) ↦ (Finset.Icc (-K) K : Set ℤ)).Finite :=
    Set.Finite.pi fun _ ↦ Finset.finite_toSet _
  refine (hbox.image fun (k : Fin n → ℤ) i ↦ (k i : ℝ) * η).subset fun x hx ↦ ?_
  obtain ⟨hxS, hgrid⟩ := mem_gridPoints_iff.mp hx
  rcases hgrid with rfl | hk
  · exact False.elim (hη rfl)
  · choose k hk_eq using hk
    refine ⟨k, Set.mem_univ_pi.mpr fun i ↦ Finset.mem_coe.mpr (Finset.mem_Icc.mpr ?_),
      funext fun i ↦ (hk_eq i).symm⟩
    have hxi : |(k i : ℝ)| * |η| ≤ R := by
      rw [← abs_mul, ← hk_eq i]; exact (norm_le_pi_norm x i).trans (hR x hxS)
    have habs : |(k i : ℝ)| ≤ (K : ℝ) :=
      ((le_div_iff₀ (abs_pos.mpr hη)).mpr hxi).trans (Int.le_ceil (R / |η|))
    rw [← Int.cast_abs, Int.cast_le] at habs
    exact ⟨neg_le_of_abs_le habs, le_of_abs_le habs⟩

end Notation

/-! ### Continuous Plant, Enabled Inputs, Concrete Transition System, and Trajectories -/

section ControlPlant

/-- The set of enabled control inputs at state `ξ` for dynamics `f` with state constraint `S` and
input constraint `A`. -/
def enabledInputs {n m : ℕ} (S : Set (Fin n → ℝ)) (A : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (ξ : Fin n → ℝ) : Set (Fin m → ℝ) :=
  {v ∈ A | f ξ v ∈ S}

/-- Definitional unfolding of `enabledInputs`. -/
theorem enabledInputs_def {n m : ℕ} (S : Set (Fin n → ℝ)) (A : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (ξ : Fin n → ℝ) :
    enabledInputs S A f ξ = {v ∈ A | f ξ v ∈ S} := rfl

/-- Membership characterization of `enabledInputs`. -/
@[simp, grind =]
theorem mem_enabledInputs_iff {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {ξ : Fin n → ℝ} {v : Fin m → ℝ} :
    v ∈ enabledInputs S A f ξ ↔ v ∈ A ∧ f ξ v ∈ S := Iff.rfl

/-- Enabled inputs form a subset of the ambient action set `A`. -/
theorem enabledInputs_subset {n m : ℕ} (S : Set (Fin n → ℝ)) (A : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (ξ : Fin n → ℝ) :
    enabledInputs S A f ξ ⊆ A := fun _ hv ↦ hv.1

/-- When `S` is closed, `A` is compact, and `f ξ` is continuous on `A`, the enabled input set
`enabledInputs S A f ξ` is compact. -/
theorem isCompact_enabledInputs {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {ξ : Fin n → ℝ}
    (hS : IsClosed S) (hA : IsCompact A) (hf : ContinuousOn (f ξ) A) :
    IsCompact (enabledInputs S A f ξ) := by
  have heq : enabledInputs S A f ξ = A ∩ (A ∩ f ξ ⁻¹' S) := by
    ext v; simp only [mem_enabledInputs_iff, Set.mem_inter_iff, Set.mem_preimage]; tauto
  rw [heq]; exact hA.inter_right (hf.preimage_isClosed_of_isClosed hA.isClosed hS)

/-- The concrete transition relation `SetRel (Fin n → ℝ) (Fin n → ℝ)` indexed by action `v` for
state constraint `S`, input constraint `A`, and transition map `f`. -/
def concreteTransRel {n m : ℕ} (S : Set (Fin n → ℝ)) (A : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (v : Fin m → ℝ) :
    SetRel (Fin n → ℝ) (Fin n → ℝ) :=
  {p : (Fin n → ℝ) × (Fin n → ℝ) | p.1 ∈ S ∧ v ∈ enabledInputs S A f p.1 ∧ p.2 = f p.1 v}

/-- Definitional unfolding of `concreteTransRel`. -/
theorem concreteTransRel_def {n m : ℕ} (S : Set (Fin n → ℝ)) (A : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (v : Fin m → ℝ) :
    concreteTransRel S A f v =
      {p : (Fin n → ℝ) × (Fin n → ℝ) |
        p.1 ∈ S ∧ v ∈ enabledInputs S A f p.1 ∧ p.2 = f p.1 v} := rfl

/-- Membership characterization of `concreteTransRel`. -/
@[simp, grind =]
theorem mem_concreteTransRel_iff {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {v : Fin m → ℝ} {ξ ξ' : Fin n → ℝ} :
    (ξ, ξ') ∈ concreteTransRel S A f v ↔ ξ ∈ S ∧ v ∈ enabledInputs S A f ξ ∧ ξ' = f ξ v :=
  Iff.rfl

/-- Every concrete transition `(ξ, ξ') ∈ concreteTransRel S A f v` keeps both endpoints in `S`. -/
theorem concreteTransRel_mem_state {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {v : Fin m → ℝ}
    {ξ ξ' : Fin n → ℝ} (h : (ξ, ξ') ∈ concreteTransRel S A f v) : ξ ∈ S ∧ ξ' ∈ S :=
  ⟨h.1, (mem_concreteTransRel_iff.mp h).2.2 ▸ h.2.1.2⟩

/-- The concrete transition relation `concreteTransRel S A f v` is deterministic in its successor
state. -/
theorem concreteTransRel_deterministic {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {v : Fin m → ℝ} {ξ ξ₁ ξ₂ : Fin n → ℝ}
    (h₁ : (ξ, ξ₁) ∈ concreteTransRel S A f v) (h₂ : (ξ, ξ₂) ∈ concreteTransRel S A f v) :
    ξ₁ = ξ₂ := h₁.2.2.trans h₂.2.2.symm

/-- Open-loop trajectory starting at `ξ₀` under action sequence `π : ℕ → Fin m → ℝ`, defined
via `Dynamics.stateRollout`. -/
def openLoopTraj {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (ξ₀ : Fin n → ℝ) (π : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ :=
  Dynamics.stateRollout (fun _ ξ v ↦ f ξ v) ξ₀ π

/-- Definitional unfolding of `openLoopTraj`. -/
theorem openLoopTraj_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (ξ₀ : Fin n → ℝ) (π : ℕ → Fin m → ℝ) :
    openLoopTraj f ξ₀ π = Dynamics.stateRollout (fun _ ξ v ↦ f ξ v) ξ₀ π := rfl

/-- Initial state of an open-loop trajectory. -/
@[simp, grind =]
theorem openLoopTraj_zero {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (ξ₀ : Fin n → ℝ) (π : ℕ → Fin m → ℝ) : openLoopTraj f ξ₀ π 0 = ξ₀ := rfl

/-- One-step transition of an open-loop trajectory. -/
@[simp, grind =]
theorem openLoopTraj_succ {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (ξ₀ : Fin n → ℝ) (π : ℕ → Fin m → ℝ) (k : ℕ) :
    openLoopTraj f ξ₀ π (k + 1) = f (openLoopTraj f ξ₀ π k) (π k) := rfl

/-- State invariance of `openLoopTraj` in `S` when `ξ₀ ∈ S` and every applied action is
enabled. -/
theorem openLoopTraj_mem_of_enabled {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {ξ₀ : Fin n → ℝ} {π : ℕ → Fin m → ℝ}
    (hξ₀ : ξ₀ ∈ S) (hπ : ∀ k, π k ∈ enabledInputs S A f (openLoopTraj f ξ₀ π k)) :
    ∀ k, openLoopTraj f ξ₀ π k ∈ S
  | 0 => hξ₀
  | k + 1 => (hπ k).2

/-- Every step of an enabled open-loop trajectory is a valid transition in
`concreteTransRel S A f`. -/
theorem openLoopTraj_concreteTransRel {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {ξ₀ : Fin n → ℝ} {π : ℕ → Fin m → ℝ}
    (hξ₀ : ξ₀ ∈ S) (hπ : ∀ k, π k ∈ enabledInputs S A f (openLoopTraj f ξ₀ π k)) (k : ℕ) :
    (openLoopTraj f ξ₀ π k, openLoopTraj f ξ₀ π (k + 1)) ∈ concreteTransRel S A f (π k) :=
  ⟨openLoopTraj_mem_of_enabled hξ₀ hπ k, hπ k, rfl⟩

/-- Closed-loop state-feedback trajectory at step `k` starting from `ξ₀` under feedback controller
`π : (Fin n → ℝ) → (Fin m → ℝ)`, defined via `Dynamics.stateRollout`. -/
def closedLoopTraj {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (π : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) (ξ₀ : Fin n → ℝ) : Fin n → ℝ :=
  Dynamics.stateRollout (fun _ ξ (_ : Unit) ↦ f ξ (π ξ)) ξ₀ (fun _ ↦ ()) k

/-- Definitional unfolding of `closedLoopTraj`. -/
theorem closedLoopTraj_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (π : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) (ξ₀ : Fin n → ℝ) :
    closedLoopTraj f π k ξ₀ =
      Dynamics.stateRollout (fun _ ξ (_ : Unit) ↦ f ξ (π ξ)) ξ₀ (fun _ ↦ ()) k := rfl

/-- Initial state of a closed-loop trajectory. -/
@[simp, grind =]
theorem closedLoopTraj_zero {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (π : (Fin n → ℝ) → (Fin m → ℝ)) (ξ₀ : Fin n → ℝ) : closedLoopTraj f π 0 ξ₀ = ξ₀ := rfl

/-- One-step transition of a closed-loop trajectory. -/
@[simp, grind =]
theorem closedLoopTraj_succ {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (π : (Fin n → ℝ) → (Fin m → ℝ)) (k : ℕ) (ξ₀ : Fin n → ℝ) :
    closedLoopTraj f π (k + 1) ξ₀ =
      f (closedLoopTraj f π k ξ₀) (π (closedLoopTraj f π k ξ₀)) := rfl

/-- Bridge expressing `closedLoopTraj` as an `openLoopTraj` driven by
`t ↦ π (closedLoopTraj f π t ξ₀)`. -/
theorem closedLoopTraj_eq_openLoopTraj {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (π : (Fin n → ℝ) → (Fin m → ℝ)) (ξ₀ : Fin n → ℝ) (k : ℕ) :
    closedLoopTraj f π k ξ₀ = openLoopTraj f ξ₀ (fun t ↦ π (closedLoopTraj f π t ξ₀)) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [closedLoopTraj_succ, openLoopTraj_succ, ih]

/-- State invariance of `closedLoopTraj` in `S` when `ξ₀ ∈ S` and `π` selects enabled inputs on
`S`. -/
theorem closedLoopTraj_mem_of_enabled {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {π : (Fin n → ℝ) → (Fin m → ℝ)}
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S) (hπ : ∀ ξ ∈ S, π ξ ∈ enabledInputs S A f ξ) :
    ∀ k, closedLoopTraj f π k ξ₀ ∈ S
  | 0 => hξ₀
  | k + 1 => (hπ _ (closedLoopTraj_mem_of_enabled hξ₀ hπ k)).2

/-- Every step of an enabled closed-loop trajectory is a valid transition in
`concreteTransRel S A f`. -/
theorem closedLoopTraj_concreteTransRel {n m : ℕ} {S : Set (Fin n → ℝ)} {A : Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {π : (Fin n → ℝ) → (Fin m → ℝ)}
    {ξ₀ : Fin n → ℝ} (hξ₀ : ξ₀ ∈ S) (hπ : ∀ ξ ∈ S, π ξ ∈ enabledInputs S A f ξ) (k : ℕ) :
    (closedLoopTraj f π k ξ₀, closedLoopTraj f π (k + 1) ξ₀) ∈
      concreteTransRel S A f (π (closedLoopTraj f π k ξ₀)) :=
  ⟨closedLoopTraj_mem_of_enabled hξ₀ hπ k, hπ _ (closedLoopTraj_mem_of_enabled hξ₀ hπ k), rfl⟩

end ControlPlant

/-! ### Standing Lipschitz Assumptions and Admissible-Input Regularity -/

section Assumptions

/-- Joint state-and-action Lipschitz continuity of dynamics `f` on state set `S` and state-indexed
admissible input sets `A_adm` with constants `Lfξ` and `Lfv`. -/
def IsDynamicsLipschitz {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv : ℝ) : Prop :=
  0 ≤ Lfξ ∧ 0 ≤ Lfv ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
    ‖f ξ v - f ξ' v'‖ ≤ Lfξ * ‖ξ - ξ'‖ + Lfv * ‖v - v'‖

/-- Definitional unfolding of `IsDynamicsLipschitz`. -/
theorem isDynamicsLipschitz_def {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (Lfξ Lfv : ℝ) :
    IsDynamicsLipschitz S A_adm f Lfξ Lfv ↔
      0 ≤ Lfξ ∧ 0 ≤ Lfv ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
        ‖f ξ v - f ξ' v'‖ ≤ Lfξ * ‖ξ - ξ'‖ + Lfv * ‖v - v'‖ := Iff.rfl

/-- Nonnegativity of the state Lipschitz constant in `IsDynamicsLipschitz`. -/
theorem IsDynamicsLipschitz.nonneg_state {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv : ℝ}
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) : 0 ≤ Lfξ := hf.1

/-- Nonnegativity of the action Lipschitz constant in `IsDynamicsLipschitz`. -/
theorem IsDynamicsLipschitz.nonneg_action {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv : ℝ}
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) : 0 ≤ Lfv := hf.2.1

/-- Pointwise difference bound from `IsDynamicsLipschitz`. -/
theorem IsDynamicsLipschitz.bound {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv : ℝ}
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) {ξ ξ' : Fin n → ℝ} (hξ : ξ ∈ S) (hξ' : ξ' ∈ S)
    {v v' : Fin m → ℝ} (hv : v ∈ A_adm ξ) (hv' : v' ∈ A_adm ξ') :
    ‖f ξ v - f ξ' v'‖ ≤ Lfξ * ‖ξ - ξ'‖ + Lfv * ‖v - v'‖ := hf.2.2 ξ hξ ξ' hξ' v hv v' hv'

/-- For each `ξ ∈ S`, `IsDynamicsLipschitz` implies `f ξ` is continuous on `A_adm ξ`. -/
theorem IsDynamicsLipschitz.continuousOn_action {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)} {Lfξ Lfv : ℝ}
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) {ξ : Fin n → ℝ} (hξ : ξ ∈ S) :
    ContinuousOn (f ξ) (A_adm ξ) := by
  refine Metric.continuousOn_iff.mpr fun v hv ε hε ↦
    ⟨ε / (Lfv + 1), div_pos hε (by linarith [hf.nonneg_action]), fun v' hv' hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hle := hf.bound hξ hξ hv' hv
  rw [sub_self, norm_zero, mul_zero, zero_add] at hle
  have hLfv := mul_le_mul_of_nonneg_left hdist.le hf.nonneg_action
  have hlt : Lfv * (ε / (Lfv + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith [hf.nonneg_action])]; nlinarith [hf.nonneg_action]
  exact lt_of_le_of_lt (hle.trans hLfv) hlt

/-- One-sided Hausdorff-Lipschitz regularity of the state-indexed admissible input correspondence
`ξ ↦ A_adm ξ` on `S` with constant `LA ≥ 0`. -/
def IsAdmissibleHausdorffLipschitz {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)) (LA : ℝ) : Prop :=
  0 ≤ LA ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∃ v' ∈ A_adm ξ', ‖v - v'‖ ≤ LA * ‖ξ - ξ'‖

/-- Definitional unfolding of `IsAdmissibleHausdorffLipschitz`. -/
theorem isAdmissibleHausdorffLipschitz_def {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)) (LA : ℝ) :
    IsAdmissibleHausdorffLipschitz S A_adm LA ↔
      0 ≤ LA ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∃ v' ∈ A_adm ξ', ‖v - v'‖ ≤ LA * ‖ξ - ξ'‖ :=
  Iff.rfl

/-- Nonnegativity of the Hausdorff-Lipschitz constant `LA`. -/
theorem IsAdmissibleHausdorffLipschitz.nonneg {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {LA : ℝ}
    (hA : IsAdmissibleHausdorffLipschitz S A_adm LA) : 0 ≤ LA := hA.1

/-- Witness extraction from `IsAdmissibleHausdorffLipschitz`. -/
theorem IsAdmissibleHausdorffLipschitz.exists_near {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {LA : ℝ}
    (hA : IsAdmissibleHausdorffLipschitz S A_adm LA) {ξ ξ' : Fin n → ℝ} (hξ : ξ ∈ S)
    (hξ' : ξ' ∈ S) {v : Fin m → ℝ} (hv : v ∈ A_adm ξ) :
    ∃ v' ∈ A_adm ξ', ‖v - v'‖ ≤ LA * ‖ξ - ξ'‖ := hA.2 ξ hξ ξ' hξ' v hv

/-- When `A_adm` agrees with a fixed set `A` on `S`, `IsAdmissibleHausdorffLipschitz` holds with
constant `0`. -/
theorem isAdmissibleHausdorffLipschitz_const_set {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)) (A : Set (Fin m → ℝ))
    (hconst : ∀ ξ ∈ S, A_adm ξ = A) : IsAdmissibleHausdorffLipschitz S A_adm 0 := by
  refine ⟨le_rfl, fun ξ hξ ξ' hξ' v hv ↦ ⟨v, ?_, by simp⟩⟩
  rw [hconst ξ' hξ', ← hconst ξ hξ]; exact hv

/-- Constant admissible input correspondence `fun _ ↦ A` satisfies `IsAdmissibleHausdorffLipschitz`
with constant `0`. -/
theorem isAdmissibleHausdorffLipschitz_const {n m : ℕ} (S : Set (Fin n → ℝ))
    (A : Set (Fin m → ℝ)) : IsAdmissibleHausdorffLipschitz S (fun _ ↦ A) 0 :=
  isAdmissibleHausdorffLipschitz_const_set S (fun _ ↦ A) A fun _ _ ↦ rfl

/-- When `S` is forward invariant under `f` for all actions in `A`, `enabledInputs S A f` equals
`A` on `S` and satisfies `IsAdmissibleHausdorffLipschitz` with constant `0`. -/
theorem isAdmissibleHausdorffLipschitz_enabledInputs_of_invariant {n m : ℕ}
    (S : Set (Fin n → ℝ)) (A : Set (Fin m → ℝ))
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (hinv : ∀ ξ ∈ S, ∀ v ∈ A, f ξ v ∈ S) :
    IsAdmissibleHausdorffLipschitz S (enabledInputs S A f) 0 :=
  isAdmissibleHausdorffLipschitz_const_set S (enabledInputs S A f) A fun ξ hξ ↦ by
    ext v; simp only [mem_enabledInputs_iff, and_iff_left_iff_imp]; exact hinv ξ hξ v

/-- On a finite state set `S`, if `A` is compact and `A_adm ξ ⊆ A` for all `ξ ∈ S`, then there
exists `LA ≥ 0` bounding `‖v - v'‖ ≤ LA * ‖ξ - ξ'‖` across all distinct states `ξ ≠ ξ'` in `S`
and all `v ∈ A_adm ξ`, `v' ∈ A_adm ξ'`. -/
theorem exists_input_lipschitz_of_finite {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    (hS : S.Finite) (hA : IsCompact A) (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A) :
    ∃ LA : ℝ, 0 ≤ LA ∧
      ∀ ξ ∈ S, ∀ ξ' ∈ S, ξ ≠ ξ' → ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
        ‖v - v'‖ ≤ LA * ‖ξ - ξ'‖ := by
  classical
  obtain ⟨R, hRpos, hR⟩ := hA.isBounded.exists_pos_norm_le
  let C : ℝ := 2 * R
  have hC : 0 ≤ C := by positivity
  let pairs : Finset ((Fin n → ℝ) × (Fin n → ℝ)) :=
    (hS.toFinset ×ˢ hS.toFinset).filter fun p ↦ p.1 ≠ p.2
  by_cases hp : pairs.Nonempty
  · let M : ℝ := pairs.sup' hp fun p ↦ 1 / ‖p.1 - p.2‖
    have hM : 0 ≤ M := by
      obtain ⟨p₀, hp₀⟩ := hp
      exact le_trans (by positivity) (Finset.le_sup' (fun p ↦ 1 / ‖p.1 - p.2‖) hp₀)
    refine ⟨C * M, mul_nonneg hC hM, fun ξ hξ ξ' hξ' hne v hv v' hv' ↦ ?_⟩
    have hmem : (ξ, ξ') ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hS.mem_toFinset.mpr hξ, hS.mem_toFinset.mpr hξ'⟩, hne⟩
    have hinv_le : 1 / ‖ξ - ξ'‖ ≤ M := Finset.le_sup' (fun p ↦ 1 / ‖p.1 - p.2‖) hmem
    have hpos : 0 < ‖ξ - ξ'‖ := norm_sub_pos_iff.mpr hne
    have hvv' : ‖v - v'‖ ≤ C :=
      (norm_sub_le v v').trans (by linarith [hR v (hsub ξ hξ hv), hR v' (hsub ξ' hξ' hv')])
    calc ‖v - v'‖ ≤ C := hvv'
      _ = C * (1 / ‖ξ - ξ'‖) * ‖ξ - ξ'‖ := by rw [mul_assoc, one_div_mul_cancel hpos.ne', mul_one]
      _ ≤ (C * M) * ‖ξ - ξ'‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le hC) hpos.le
  · rw [Finset.not_nonempty_iff_eq_empty] at hp
    refine ⟨0, le_rfl, fun ξ hξ ξ' hξ' hne ↦ ?_⟩
    have hmem : (ξ, ξ') ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hS.mem_toFinset.mpr hξ, hS.mem_toFinset.mpr hξ'⟩, hne⟩
    rw [hp] at hmem; exact False.elim (Finset.notMem_empty _ hmem)

/-- On a finite state set `S` with nonempty admissible input sets `A_adm ξ ⊆ A` and compact `A`,
`IsAdmissibleHausdorffLipschitz S A_adm LA` holds for some `LA ≥ 0`. -/
theorem exists_admissibleHausdorffLipschitz_of_finite {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    (hS : S.Finite) (hA : IsCompact A) (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) : ∃ LA : ℝ, IsAdmissibleHausdorffLipschitz S A_adm LA := by
  obtain ⟨LA, hLA, hbound⟩ := exists_input_lipschitz_of_finite hS hA hsub
  refine ⟨LA, hLA, fun ξ hξ ξ' hξ' v hv ↦ ?_⟩
  by_cases heq : ξ = ξ'
  · subst heq; exact ⟨v, hv, by simp⟩
  · obtain ⟨v', hv'⟩ := hne ξ' hξ'; exact ⟨v', hv', hbound ξ hξ ξ' hξ' heq v hv v' hv'⟩

/-- Counterexample showing that the un-repaired all-pairs inequality fails on infinite compact
state-action spaces: on `S = [0, 1]` and `A = [0, 1]` in dimension `1`, no constant `LA` bounds
`‖v - v'‖ ≤ LA * ‖ξ - ξ'‖` for all distinct `ξ ≠ ξ'` in `S` and all `v, v' ∈ A`. -/
theorem not_all_pairs_input_lipschitz_unitInterval :
    let S : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    let A : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
    ¬ ∃ LA : ℝ, ∀ ξ ∈ S, ∀ ξ' ∈ S, ξ ≠ ξ' → ∀ v ∈ A, ∀ v' ∈ A,
      ‖v - v'‖ ≤ LA * ‖ξ - ξ'‖ := by
  intro S A ⟨LA, hLA⟩
  let c : ℝ := max LA 0 + 2
  have hc_pos : 0 < c := by positivity
  have hc_ge : 1 ≤ c := by linarith [le_max_right LA 0]
  let ξ : Fin 1 → ℝ := fun _ ↦ 0; let ξ' : Fin 1 → ℝ := fun _ ↦ 1 / c
  let v : Fin 1 → ℝ := fun _ ↦ 0; let v' : Fin 1 → ℝ := fun _ ↦ 1
  have hξ : ξ ∈ S := Set.mem_univ_pi.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hξ' : ξ' ∈ S := Set.mem_univ_pi.mpr fun _ ↦
    ⟨div_nonneg zero_le_one hc_pos.le, div_le_one_of_le₀ hc_ge hc_pos.le⟩
  have hne : ξ ≠ ξ' := fun h ↦ by
    have h0 := congrFun h 0; simp only [ξ, ξ', one_div] at h0
    exact (inv_pos.mpr hc_pos).ne' h0.symm
  have hv : v ∈ A := Set.mem_univ_pi.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  have hv' : v' ∈ A := Set.mem_univ_pi.mpr fun _ ↦ ⟨zero_le_one, le_rfl⟩
  have hbound := hLA ξ hξ ξ' hξ' hne v hv v' hv'
  have hnorm_v : ‖v - v'‖ = 1 :=
    le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [v, v'])
      (by simpa [v, v'] using norm_le_pi_norm (v - v') 0)
  have hnorm_ξ : ‖ξ - ξ'‖ = 1 / c := by
    have hnonneg : 0 ≤ 1 / c := div_nonneg zero_le_one hc_pos.le
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hnonneg).mpr fun _ ↦ ?_) ?_
    · simp [ξ, ξ', abs_of_pos hc_pos]
    · simpa [ξ, ξ', abs_of_pos hc_pos] using norm_le_pi_norm (ξ - ξ') 0
  rw [hnorm_v, hnorm_ξ, mul_one_div] at hbound
  have hlt : LA / c < 1 := (div_lt_one hc_pos).mpr (by linarith [le_max_left LA 0])
  linarith

/-- Joint state-and-action Lipschitz continuity of reward `g` on `S` and `A_adm` with constants
`Lgξ` and `Lgv`. -/
def IsRewardLipschitz {n m : ℕ} (S : Set (Fin n → ℝ)) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (Lgξ Lgv : ℝ) : Prop :=
  0 ≤ Lgξ ∧ 0 ≤ Lgv ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
    |g ξ v - g ξ' v'| ≤ Lgξ * ‖ξ - ξ'‖ + Lgv * ‖v - v'‖

/-- Definitional unfolding of `IsRewardLipschitz`. -/
theorem isRewardLipschitz_def {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)) (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (Lgξ Lgv : ℝ) :
    IsRewardLipschitz S A_adm g Lgξ Lgv ↔
      0 ≤ Lgξ ∧ 0 ≤ Lgv ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
        |g ξ v - g ξ' v'| ≤ Lgξ * ‖ξ - ξ'‖ + Lgv * ‖v - v'‖ := Iff.rfl

/-- Nonnegativity of the state Lipschitz constant in `IsRewardLipschitz`. -/
theorem IsRewardLipschitz.nonneg_state {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) : 0 ≤ Lgξ := hg.1

/-- Nonnegativity of the action Lipschitz constant in `IsRewardLipschitz`. -/
theorem IsRewardLipschitz.nonneg_action {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) : 0 ≤ Lgv := hg.2.1

/-- Pointwise difference bound from `IsRewardLipschitz`. -/
theorem IsRewardLipschitz.bound {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) {ξ ξ' : Fin n → ℝ} (hξ : ξ ∈ S) (hξ' : ξ' ∈ S)
    {v v' : Fin m → ℝ} (hv : v ∈ A_adm ξ) (hv' : v' ∈ A_adm ξ') :
    |g ξ v - g ξ' v'| ≤ Lgξ * ‖ξ - ξ'‖ + Lgv * ‖v - v'‖ := hg.2.2 ξ hξ ξ' hξ' v hv v' hv'

/-- Any Lipschitz function on `S` and `A_adm` with `A_adm ξ ⊆ A` is uniformly bounded whenever `S`
and `A` are compact. -/
theorem exists_admissible_bound_of_compact {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    (hS : IsCompact S) (hA : IsCompact A) (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A)
    {h : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lξ Lv : ℝ} (hLξ : 0 ≤ Lξ) (hLv : 0 ≤ Lv)
    (hlip : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
      |h ξ v - h ξ' v'| ≤ Lξ * ‖ξ - ξ'‖ + Lv * ‖v - v'‖) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |h ξ v| ≤ M := by
  by_cases hex : ∃ ξ₀ ∈ S, ∃ v₀ ∈ A_adm ξ₀, True
  · obtain ⟨ξ₀, hξ₀, v₀, hv₀, _⟩ := hex
    obtain ⟨RS, hRS⟩ := hS.isBounded.exists_norm_le
    obtain ⟨RA, hRA⟩ := hA.isBounded.exists_norm_le
    have hRS₀ : 0 ≤ RS := (norm_nonneg ξ₀).trans (hRS ξ₀ hξ₀)
    have hRA₀ : 0 ≤ RA := (norm_nonneg v₀).trans (hRA v₀ (hsub ξ₀ hξ₀ hv₀))
    refine ⟨|h ξ₀ v₀| + Lξ * (2 * RS) + Lv * (2 * RA), by positivity, fun ξ hξ v hv ↦ ?_⟩
    have hdiff := hlip ξ hξ ξ₀ hξ₀ v hv v₀ hv₀
    have hξnorm : ‖ξ - ξ₀‖ ≤ 2 * RS := (norm_sub_le ξ ξ₀).trans (by linarith [hRS ξ hξ, hRS ξ₀ hξ₀])
    have hvnorm : ‖v - v₀‖ ≤ 2 * RA :=
      (norm_sub_le v v₀).trans (by linarith [hRA v (hsub ξ hξ hv), hRA v₀ (hsub ξ₀ hξ₀ hv₀)])
    have habs : |h ξ v| ≤ |h ξ₀ v₀| + |h ξ v - h ξ₀ v₀| := by
      simpa using abs_add_le (h ξ₀ v₀) (h ξ v - h ξ₀ v₀)
    nlinarith
  · push Not at hex; exact ⟨0, le_rfl, fun ξ hξ v hv ↦ False.elim (hex ξ hξ v hv)⟩

/-- Boundedness of a Lipschitz reward `g` on `S ×ˢ A` when `S` and `A` are compact. -/
theorem exists_reward_bound_of_compact {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hS : IsCompact S) (hA : IsCompact A) (hg : IsRewardLipschitz S (fun _ ↦ A) g Lgξ Lgv) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ S, ∀ v ∈ A, |g ξ v| ≤ M :=
  exists_admissible_bound_of_compact hS hA (fun _ _ ↦ Set.Subset.rfl)
    hg.nonneg_state hg.nonneg_action hg.2.2

/-- Boundedness of an admissible-input Lipschitz reward `g` on `{(ξ, v) | ξ ∈ S ∧ v ∈ A_adm ξ}`
when `S` and `A` are compact and `A_adm ξ ⊆ A` on `S`. -/
theorem exists_admissible_reward_bound_of_compact {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    (hS : IsCompact S) (hA : IsCompact A) (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A)
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lgξ Lgv : ℝ}
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |g ξ v| ≤ M :=
  exists_admissible_bound_of_compact hS hA hsub hg.nonneg_state hg.nonneg_action hg.2.2

end Assumptions

/-! ### Continuous Q-Value Iteration and Lipschitz Propagation -/

section ContinuousQIteration

/-- Infinite-horizon discounted cumulative reward along state-action trajectories `ξ` and `v`. -/
def contDiscountedReturn {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (γ : ℝ) (ξ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) : ℝ :=
  ∑' i : ℕ, γ ^ i * g (ξ i) (v i)

/-- Definitional unfolding of `contDiscountedReturn`. -/
theorem contDiscountedReturn_def {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (γ : ℝ) (ξ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    contDiscountedReturn g γ ξ v = ∑' i : ℕ, γ ^ i * g (ξ i) (v i) := rfl

/-- Summability of the discounted reward series when `|γ| < 1` and rewards along the trajectory
are uniformly bounded. -/
theorem summable_contDiscountedReturn {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    {γ M : ℝ} (hγ : |γ| < 1) {ξ : ℕ → Fin n → ℝ} {v : ℕ → Fin m → ℝ}
    (hM : ∀ i, |g (ξ i) (v i)| ≤ M) : Summable fun i : ℕ ↦ γ ^ i * g (ξ i) (v i) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (abs_nonneg γ) hγ).mul_right M) fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_mul_of_nonneg_left (hM i) (pow_nonneg (abs_nonneg γ) i)

/-- One-step Bellman decomposition of `contDiscountedReturn` for summable trajectories. -/
theorem contDiscountedReturn_succ {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    (γ : ℝ) (ξ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (hsum : Summable fun i : ℕ ↦ γ ^ i * g (ξ i) (v i)) :
    contDiscountedReturn g γ ξ v =
      g (ξ 0) (v 0) + γ * contDiscountedReturn g γ (fun i ↦ ξ (i + 1)) (fun i ↦ v (i + 1)) := by
  rw [contDiscountedReturn_def, hsum.tsum_eq_zero_add]
  simp only [pow_zero, one_mul]; congr 1
  rw [contDiscountedReturn_def, ← tsum_mul_left]
  exact tsum_congr fun i ↦ by rw [pow_succ', mul_assoc]

/-- Absolute bound `|contDiscountedReturn g γ ξ v| ≤ M / (1 - γ)` for `0 ≤ γ < 1` and uniformly
bounded stage rewards `|g (ξ i) (v i)| ≤ M`. -/
theorem abs_contDiscountedReturn_le {n m : ℕ} (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ)
    {γ M : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {ξ : ℕ → Fin n → ℝ} {v : ℕ → Fin m → ℝ}
    (hM : ∀ i, |g (ξ i) (v i)| ≤ M) : |contDiscountedReturn g γ ξ v| ≤ M / (1 - γ) := by
  have hsum := summable_contDiscountedReturn g (abs_lt.mpr ⟨by linarith, hγ₁⟩) hM
  have hgeom : Summable fun i : ℕ ↦ γ ^ i * M := (summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M
  calc |contDiscountedReturn g γ ξ v|
      ≤ ∑' i : ℕ, ‖γ ^ i * g (ξ i) (v i)‖ := norm_tsum_le_tsum_norm hsum.norm
    _ ≤ ∑' i : ℕ, γ ^ i * M := hsum.norm.tsum_le_tsum (fun i ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ₀]
        exact mul_le_mul_of_nonneg_left (hM i) (pow_nonneg hγ₀ i)) hgeom
    _ = M / (1 - γ) := by rw [tsum_mul_right, tsum_geometric_of_lt_one hγ₀ hγ₁, inv_mul_eq_div]

/-- Continuous Bellman optimality operator on action-value functions. -/
def contBellmanOp {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (γ : ℝ) (q : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ξ : Fin n → ℝ) (v : Fin m → ℝ) : ℝ :=
  g ξ v + γ * sSup ((fun v' ↦ q (f ξ v) v') '' A_adm (f ξ v))

/-- Definitional unfolding of `contBellmanOp`. -/
theorem contBellmanOp_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (γ : ℝ) (q : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    contBellmanOp f g A_adm γ q =
      fun ξ v ↦ g ξ v + γ * sSup ((fun v' ↦ q (f ξ v) v') '' A_adm (f ξ v)) := rfl

/-- Pointwise evaluation of `contBellmanOp`. -/
@[simp, grind =]
theorem contBellmanOp_apply {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (γ : ℝ) (q : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (ξ : Fin n → ℝ) (v : Fin m → ℝ) :
    contBellmanOp f g A_adm γ q ξ v =
      g ξ v + γ * sSup ((fun v' ↦ q (f ξ v) v') '' A_adm (f ξ v)) := rfl

/-- Continuous Q-value iteration starting from initial action-value function `q₀`. -/
def contQIter {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (γ : ℝ) (q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) : ℕ → (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  | 0 => q₀
  | k + 1 => fun ξ v ↦
      g ξ v + γ * sSup ((fun v' ↦ contQIter f g A_adm γ q₀ k (f ξ v) v') '' A_adm (f ξ v))

/-- Structural `Nat.rec` characterization of `contQIter`. -/
theorem contQIter_def {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (γ : ℝ) (q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) :
    contQIter f g A_adm γ q₀ = Nat.rec q₀ (fun _ q ↦ contBellmanOp f g A_adm γ q) := by
  funext k ξ v; induction k generalizing ξ v with
  | zero => rfl
  | succ k ih => simp only [contQIter, contBellmanOp_apply, ih]

/-- At iteration `0`, `contQIter` equals the initial function `q₀`. -/
@[simp, grind =]
theorem contQIter_zero {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (γ : ℝ) (q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) : contQIter f g A_adm γ q₀ 0 = q₀ := rfl

/-- One-step Bellman recursion for `contQIter`. -/
@[simp, grind =]
theorem contQIter_succ {n m : ℕ} (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (γ : ℝ) (q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (k : ℕ) (ξ : Fin n → ℝ) (v : Fin m → ℝ) :
    contQIter f g A_adm γ q₀ (k + 1) ξ v =
      g ξ v +
        γ * sSup ((fun v' ↦ contQIter f g A_adm γ q₀ k (f ξ v) v') '' A_adm (f ξ v)) := rfl

/-- Joint state-and-action Lipschitz continuity of an initial action-value function `q₀` on `S`
and `A_adm` with constants `Lξ₀` and `Lv₀`. -/
def IsQInitLipschitz {n m : ℕ} (S : Set (Fin n → ℝ)) (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ))
    (q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (Lξ₀ Lv₀ : ℝ) : Prop :=
  0 ≤ Lξ₀ ∧ 0 ≤ Lv₀ ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
    |q₀ ξ v - q₀ ξ' v'| ≤ Lξ₀ * ‖ξ - ξ'‖ + Lv₀ * ‖v - v'‖

/-- Definitional unfolding of `IsQInitLipschitz`. -/
theorem isQInitLipschitz_def {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)) (q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ) (Lξ₀ Lv₀ : ℝ) :
    IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀ ↔
      0 ≤ Lξ₀ ∧ 0 ≤ Lv₀ ∧ ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
        |q₀ ξ v - q₀ ξ' v'| ≤ Lξ₀ * ‖ξ - ξ'‖ + Lv₀ * ‖v - v'‖ := Iff.rfl

/-- Constant initialization satisfies `IsQInitLipschitz` with constants `(0, 0)`. -/
theorem isQInitLipschitz_const {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)) (c : ℝ) :
    IsQInitLipschitz S A_adm (fun _ _ ↦ c) 0 0 := ⟨le_rfl, le_rfl, fun _ _ _ _ _ _ _ _ ↦ by simp⟩

/-- Zero initialization satisfies `IsQInitLipschitz` with constants `(0, 0)`. -/
theorem isQInitLipschitz_zero {n m : ℕ} (S : Set (Fin n → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)) : IsQInitLipschitz S A_adm (fun _ _ ↦ 0) 0 0 :=
  isQInitLipschitz_const S A_adm 0

/-- A state-independent initial Q-function that is `Lv₀`-Lipschitz in its action argument
satisfies `IsQInitLipschitz` with state Lipschitz constant `0`. -/
theorem isQInitLipschitz_of_state_indep {n m : ℕ} (S : Set (Fin n → ℝ)) (A : Set (Fin m → ℝ))
    (A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)) (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A)
    {q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {Lv₀ : ℝ} (hLv₀ : 0 ≤ Lv₀)
    (hindep : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ w ∈ A, q₀ ξ w = q₀ ξ' w)
    (hlip : ∀ ξ ∈ S, ∀ v ∈ A, ∀ v' ∈ A, |q₀ ξ v - q₀ ξ v'| ≤ Lv₀ * ‖v - v'‖) :
    IsQInitLipschitz S A_adm q₀ 0 Lv₀ := by
  refine ⟨le_rfl, hLv₀, fun ξ hξ ξ' hξ' v hv v' hv' ↦ ?_⟩
  rw [zero_mul, zero_add, hindep ξ' hξ' ξ hξ v' (hsub ξ' hξ' hv')]
  exact hlip ξ hξ v (hsub ξ hξ hv) v' (hsub ξ' hξ' hv')

/-- Coupled pair recurrence `(L_ξ^{(k)}, L_v^{(k)})` for continuous Q-value iteration. -/
def contQLipPair (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (Lξ₀, Lv₀)
  | k + 1 =>
      let p := contQLipPair γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k
      (γ * (p.1 + p.2 * LA) * Lfξ + Lgξ, γ * (p.1 + p.2 * LA) * Lfv + Lgv)

/-- Recursive state Lipschitz constant $L_\xi^{(k)}$ for continuous Q-value iteration. -/
def contQLipState (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) : ℝ :=
  (contQLipPair γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k).1

/-- Recursive action Lipschitz constant $L_v^{(k)}$ for continuous Q-value iteration. -/
def contQLipAction (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) : ℝ :=
  (contQLipPair γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k).2

/-- Base value of `contQLipState` at `k = 0`. -/
@[simp, grind =]
theorem contQLipState_zero (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) :
    contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ 0 = Lξ₀ := rfl

/-- Base value of `contQLipAction` at `k = 0`. -/
@[simp, grind =]
theorem contQLipAction_zero (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) :
    contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ 0 = Lv₀ := rfl

/-- Step recurrence for `contQLipState` at `k + 1`. -/
@[simp, grind =]
theorem contQLipState_succ (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) :
    contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) =
      γ * (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
        contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * Lfξ + Lgξ := rfl

/-- Step recurrence for `contQLipAction` at `k + 1`. -/
@[simp, grind =]
theorem contQLipAction_succ (γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ) (k : ℕ) :
    contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) =
      γ * (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
        contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * Lfv + Lgv := rfl

/-- Nonnegativity of `contQLipState` and `contQLipAction` when all input parameters are
nonnegative. -/
theorem contQLip_nonneg {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hLfξ : 0 ≤ Lfξ) (hLfv : 0 ≤ Lfv) (hLA : 0 ≤ LA)
    (hLgξ : 0 ≤ Lgξ) (hLgv : 0 ≤ Lgv) (hLξ₀ : 0 ≤ Lξ₀) (hLv₀ : 0 ≤ Lv₀) :
    ∀ k : ℕ, 0 ≤ contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k ∧
      0 ≤ contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k
  | 0 => ⟨hLξ₀, hLv₀⟩
  | k + 1 => by
      obtain ⟨ihξ, ihv⟩ := contQLip_nonneg hγ hLfξ hLfv hLA hLgξ hLgv hLξ₀ hLv₀ k
      rw [contQLipState_succ, contQLipAction_succ]
      exact ⟨by positivity, by positivity⟩

/-- Nonnegativity of `contQLipState`. -/
theorem contQLipState_nonneg {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hLfξ : 0 ≤ Lfξ) (hLfv : 0 ≤ Lfv) (hLA : 0 ≤ LA)
    (hLgξ : 0 ≤ Lgξ) (hLgv : 0 ≤ Lgv) (hLξ₀ : 0 ≤ Lξ₀) (hLv₀ : 0 ≤ Lv₀) (k : ℕ) :
    0 ≤ contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k :=
  (contQLip_nonneg hγ hLfξ hLfv hLA hLgξ hLgv hLξ₀ hLv₀ k).1

/-- Nonnegativity of `contQLipAction`. -/
theorem contQLipAction_nonneg {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hLfξ : 0 ≤ Lfξ) (hLfv : 0 ≤ Lfv) (hLA : 0 ≤ LA)
    (hLgξ : 0 ≤ Lgξ) (hLgv : 0 ≤ Lgv) (hLξ₀ : 0 ≤ Lξ₀) (hLv₀ : 0 ≤ Lv₀) (k : ℕ) :
    0 ≤ contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k :=
  (contQLip_nonneg hγ hLfξ hLfv hLA hLgξ hLgv hLξ₀ hLv₀ k).2

private theorem continuousOn_of_action_lip {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {q : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {Lξ Lv : ℝ} (hLv : 0 ≤ Lv)
    (hlip : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
      |q ξ v - q ξ' v'| ≤ Lξ * ‖ξ - ξ'‖ + Lv * ‖v - v'‖)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ S) : ContinuousOn (fun v ↦ q ξ v) (A_adm ξ) := by
  refine Metric.continuousOn_iff.mpr fun v hv ε hε ↦
    ⟨ε / (Lv + 1), div_pos hε (by linarith), fun v' hv' hdist ↦ ?_⟩
  rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
  have hle := hlip ξ hξ ξ hξ v' hv' v hv
  rw [sub_self, norm_zero, mul_zero, zero_add] at hle
  have hmul := mul_le_mul_of_nonneg_left hdist.le hLv
  have hlt : Lv * (ε / (Lv + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
  exact lt_of_le_of_lt (hle.trans hmul) hlt

private theorem contQIter_lipschitz_and_continuous {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀) :
    ∀ k : ℕ,
      (∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
        |contQIter f g A_adm γ q₀ k ξ v - contQIter f g A_adm γ q₀ k ξ' v'| ≤
          contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * ‖ξ - ξ'‖ +
            contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * ‖v - v'‖) ∧
      (∀ ξ ∈ S, ContinuousOn (fun v ↦ contQIter f g A_adm γ q₀ k ξ v) (A_adm ξ))
  | 0 => ⟨hq₀.2.2, fun _ hξ ↦ continuousOn_of_action_lip hq₀.2.1 hq₀.2.2 hξ⟩
  | k + 1 => by
      obtain ⟨ih_lip, ih_cont⟩ :=
        contQIter_lipschitz_and_continuous hγ hinv hne hcomp hf hA hg hq₀ k
      have hnonneg_k := contQLip_nonneg hγ hf.nonneg_state hf.nonneg_action hA.nonneg
        hg.nonneg_state hg.nonneg_action hq₀.1 hq₀.2.1 k
      have hlip_succ : ∀ ξ ∈ S, ∀ ξ' ∈ S, ∀ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ',
          |contQIter f g A_adm γ q₀ (k + 1) ξ v - contQIter f g A_adm γ q₀ (k + 1) ξ' v'| ≤
            contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) * ‖ξ - ξ'‖ +
              contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ (k + 1) * ‖v - v'‖ := by
        intro ξ hξ ξ' hξ' v hv v' hv'
        set ξ₁ := f ξ v
        set ξ₁' := f ξ' v'
        have hξ₁ : ξ₁ ∈ S := hinv ξ hξ v hv
        have hξ₁' : ξ₁' ∈ S := hinv ξ' hξ' v' hv'
        have hsup_eq : ∀ x ∈ S, ∃ w ∈ A_adm x,
            IsMaxOn (fun z ↦ contQIter f g A_adm γ q₀ k x z) (A_adm x) w ∧
            sSup ((fun u ↦ contQIter f g A_adm γ q₀ k x u) '' A_adm x) =
              contQIter f g A_adm γ q₀ k x w := by
          intro x hx
          obtain ⟨w, hw, hw_max⟩ := (hcomp x hx).exists_isMaxOn (hne x hx) (ih_cont x hx)
          exact ⟨w, hw, hw_max, le_antisymm
            (csSup_le ((hne x hx).image _) (by rintro _ ⟨u, hu, rfl⟩; exact hw_max hu))
            (le_csSup ((hcomp x hx).bddAbove_image (ih_cont x hx)) ⟨w, hw, rfl⟩)⟩
        obtain ⟨w₁, hw₁, hw₁_max, hsup₁⟩ := hsup_eq ξ₁ hξ₁
        obtain ⟨w₁', hw₁', hw₁'_max, hsup₁'⟩ := hsup_eq ξ₁' hξ₁'
        have hone : ∀ x ∈ S, ∀ x' ∈ S, ∀ u ∈ A_adm x, ∀ u' ∈ A_adm x',
            IsMaxOn (fun z ↦ contQIter f g A_adm γ q₀ k x z) (A_adm x) u →
            IsMaxOn (fun z ↦ contQIter f g A_adm γ q₀ k x' z) (A_adm x') u' →
            contQIter f g A_adm γ q₀ k x u - contQIter f g A_adm γ q₀ k x' u' ≤
              (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
                contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * ‖x - x'‖ := by
          intro x hx x' hx' u hu u' hu' _ hu'_max
          obtain ⟨z', hz', hzu⟩ := hA.exists_near hx hx' hu
          have hq_le : contQIter f g A_adm γ q₀ k x' z' ≤ contQIter f g A_adm γ q₀ k x' u' :=
            hu'_max hz'
          have hq_lip := (le_abs_self _).trans (ih_lip x hx x' hx' u hu z' hz')
          have hact := mul_le_mul_of_nonneg_left hzu hnonneg_k.2
          linarith
        have hsup_abs :
            |sSup ((fun u ↦ contQIter f g A_adm γ q₀ k ξ₁ u) '' A_adm ξ₁) -
              sSup ((fun u ↦ contQIter f g A_adm γ q₀ k ξ₁' u) '' A_adm ξ₁')| ≤
              (contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
                contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA) * ‖ξ₁ - ξ₁'‖ := by
          rw [hsup₁, hsup₁']
          refine abs_sub_le_iff.mpr ⟨hone ξ₁ hξ₁ ξ₁' hξ₁' w₁ hw₁ w₁' hw₁' hw₁_max hw₁'_max, ?_⟩
          rw [norm_sub_rev ξ₁ ξ₁']
          exact hone ξ₁' hξ₁' ξ₁ hξ₁ w₁' hw₁' w₁ hw₁ hw₁'_max hw₁_max
        have hC_nonneg : 0 ≤ contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k +
            contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * LA :=
          add_nonneg hnonneg_k.1 (mul_nonneg hnonneg_k.2 hA.nonneg)
        have hsup_bound :=
          hsup_abs.trans (mul_le_mul_of_nonneg_left (hf.bound hξ hξ' hv hv') hC_nonneg)
        have hg_bound := hg.bound hξ hξ' hv hv'
        set s₁ := sSup ((fun u ↦ contQIter f g A_adm γ q₀ k ξ₁ u) '' A_adm ξ₁)
        set s₁' := sSup ((fun u ↦ contQIter f g A_adm γ q₀ k ξ₁' u) '' A_adm ξ₁')
        have habs : |(g ξ v - g ξ' v') + γ * (s₁ - s₁')| ≤
            |g ξ v - g ξ' v'| + γ * |s₁ - s₁'| := by
          simpa only [abs_mul, abs_of_nonneg hγ] using
            abs_add_le (g ξ v - g ξ' v') (γ * (s₁ - s₁'))
        have hmul := mul_le_mul_of_nonneg_left hsup_bound hγ
        simp only [contQIter_succ, contQLipState_succ, contQLipAction_succ]
        have hring1 : (g ξ v + γ * s₁) - (g ξ' v' + γ * s₁') =
            (g ξ v - g ξ' v') + γ * (s₁ - s₁') := by ring
        rw [hring1]; linarith
      have hnonneg_succ := contQLip_nonneg hγ hf.nonneg_state hf.nonneg_action hA.nonneg
        hg.nonneg_state hg.nonneg_action hq₀.1 hq₀.2.1 (k + 1)
      exact ⟨hlip_succ, fun _ hξ ↦ continuousOn_of_action_lip hnonneg_succ.2 hlip_succ hξ⟩

/-- Action-continuity of `contQIter` on `A_adm ξ` for every `ξ ∈ S` and every iteration `k`. -/
theorem contQIter_continuousOn {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (k : ℕ) {ξ : Fin n → ℝ} (hξ : ξ ∈ S) :
    ContinuousOn (fun v ↦ contQIter f g A_adm γ q₀ k ξ v) (A_adm ξ) :=
  (contQIter_lipschitz_and_continuous hγ hinv hne hcomp hf hA hg hq₀ k).2 ξ hξ

/-- Boundedness from above of the action-value image `(contQIter ... k ξ) '' A_adm ξ` at every
state `ξ ∈ S` and iteration `k`. -/
theorem contQIter_bddAbove {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (k : ℕ) {ξ : Fin n → ℝ} (hξ : ξ ∈ S) :
    BddAbove ((fun v ↦ contQIter f g A_adm γ q₀ k ξ v) '' A_adm ξ) :=
  (hcomp ξ hξ).bddAbove_image (contQIter_continuousOn hγ hinv hne hcomp hf hA hg hq₀ k hξ)

/-- Extreme-value attainment: at every state `ξ ∈ S` and iteration `k`, there exists an admissible
action `v ∈ A_adm ξ` maximizing `contQIter f g A_adm γ q₀ k ξ` over `A_adm ξ`. -/
theorem exists_mem_attains_contQIter {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (k : ℕ) {ξ : Fin n → ℝ} (hξ : ξ ∈ S) :
    ∃ v ∈ A_adm ξ,
      ∀ v' ∈ A_adm ξ, contQIter f g A_adm γ q₀ k ξ v' ≤ contQIter f g A_adm γ q₀ k ξ v :=
  (hcomp ξ hξ).exists_isMaxOn (hne ξ hξ)
    (contQIter_continuousOn hγ hinv hne hcomp hf hA hg hq₀ k hξ)

/-- Any maximizer `v ∈ A_adm ξ` of `contQIter ... k ξ` realizes the supremum `sSup` over
`A_adm ξ`. -/
theorem sSup_contQIter_eq_of_isMaxOn {n m : ℕ} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ : ℝ} {k : ℕ} {ξ : Fin n → ℝ}
    (hbdd : BddAbove ((fun v' ↦ contQIter f g A_adm γ q₀ k ξ v') '' A_adm ξ))
    {v : Fin m → ℝ} (hv : v ∈ A_adm ξ)
    (hmax : ∀ v' ∈ A_adm ξ, contQIter f g A_adm γ q₀ k ξ v' ≤ contQIter f g A_adm γ q₀ k ξ v) :
    sSup ((fun v' ↦ contQIter f g A_adm γ q₀ k ξ v') '' A_adm ξ) =
      contQIter f g A_adm γ q₀ k ξ v :=
  le_antisymm (csSup_le ⟨_, ⟨v, hv, rfl⟩⟩ (by rintro _ ⟨v', hv', rfl⟩; exact hmax v' hv'))
    (le_csSup hbdd ⟨v, hv, rfl⟩)

/-- Joint state-and-action Lipschitz continuity of `contQIter f g A_adm γ q₀ k` for every `k : ℕ`
with recursive Lipschitz constants `contQLipState` and `contQLipAction`. -/
theorem contQIter_lipschitz {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (k : ℕ) {ξ ξ' : Fin n → ℝ} (hξ : ξ ∈ S) (hξ' : ξ' ∈ S)
    {v v' : Fin m → ℝ} (hv : v ∈ A_adm ξ) (hv' : v' ∈ A_adm ξ') :
    |contQIter f g A_adm γ q₀ k ξ v - contQIter f g A_adm γ q₀ k ξ' v'| ≤
      contQLipState γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * ‖ξ - ξ'‖ +
        contQLipAction γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ k * ‖v - v'‖ :=
  (contQIter_lipschitz_and_continuous hγ hinv hne hcomp hf hA hg hq₀ k).1 ξ hξ ξ' hξ' v hv v' hv'

/-- Specialization of `contQIter_lipschitz` to zero initial action-value function `q₀ = 0`. -/
theorem contQIter_lipschitz_zero_init {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv)
    (k : ℕ) {ξ ξ' : Fin n → ℝ} (hξ : ξ ∈ S) (hξ' : ξ' ∈ S)
    {v v' : Fin m → ℝ} (hv : v ∈ A_adm ξ) (hv' : v' ∈ A_adm ξ') :
    |contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ v -
        contQIter f g A_adm γ (fun _ _ ↦ 0) k ξ' v'| ≤
      contQLipState γ Lfξ Lfv LA Lgξ Lgv 0 0 k * ‖ξ - ξ'‖ +
        contQLipAction γ Lfξ Lfv LA Lgξ Lgv 0 0 k * ‖v - v'‖ :=
  contQIter_lipschitz hγ hinv hne hcomp hf hA hg (isQInitLipschitz_zero S A_adm) k hξ hξ' hv hv'

end ContinuousQIteration

/-! ### Bellman Contraction, Uniform Convergence, and Optimal Continuous Q-Function -/

section OptimalContinuousQ

/-- Supremum-norm $\gamma$-contraction of `contBellmanOp` on bounded-above action-value
functions over `{(ξ, v) | ξ ∈ S ∧ v ∈ A_adm ξ}`. -/
theorem contBellmanOp_sup_dist_le {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ M : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S) (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty)
    {q₁ q₂ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ}
    (hbdd₁ : ∀ ξ ∈ S, BddAbove ((fun v ↦ q₁ ξ v) '' A_adm ξ))
    (hbdd₂ : ∀ ξ ∈ S, BddAbove ((fun v ↦ q₂ ξ v) '' A_adm ξ))
    (hdist : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |q₁ ξ v - q₂ ξ v| ≤ M)
    {ξ : Fin n → ℝ} (hξ : ξ ∈ S) {v : Fin m → ℝ} (hv : v ∈ A_adm ξ) :
    |contBellmanOp f g A_adm γ q₁ ξ v - contBellmanOp f g A_adm γ q₂ ξ v| ≤ γ * M := by
  set ξ' := f ξ v
  have hξ' : ξ' ∈ S := hinv ξ hξ v hv
  have hone : ∀ qA qB : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
      BddAbove ((fun u ↦ qB ξ' u) '' A_adm ξ') → (∀ u ∈ A_adm ξ', qA ξ' u - qB ξ' u ≤ M) →
      sSup ((fun u ↦ qA ξ' u) '' A_adm ξ') - sSup ((fun u ↦ qB ξ' u) '' A_adm ξ') ≤ M := by
    intro qA qB hB hAB; rw [sub_le_iff_le_add]
    refine csSup_le ((hne ξ' hξ').image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 := hAB u hu
    have h2 : qB ξ' u ≤ sSup ((fun z ↦ qB ξ' z) '' A_adm ξ') := le_csSup hB ⟨u, hu, rfl⟩
    linarith
  have hsup :
      |sSup ((fun u ↦ q₁ ξ' u) '' A_adm ξ') - sSup ((fun u ↦ q₂ ξ' u) '' A_adm ξ')| ≤ M := by
    refine abs_sub_le_iff.mpr ⟨hone q₁ q₂ (hbdd₂ ξ' hξ') fun u hu ↦
      (le_abs_self _).trans (hdist ξ' hξ' u hu), hone q₂ q₁ (hbdd₁ ξ' hξ') fun u hu ↦ ?_⟩
    have h := (neg_le_abs (q₁ ξ' u - q₂ ξ' u)).trans (hdist ξ' hξ' u hu); linarith
  have heq : contBellmanOp f g A_adm γ q₁ ξ v - contBellmanOp f g A_adm γ q₂ ξ v =
      γ * (sSup ((fun u ↦ q₁ ξ' u) '' A_adm ξ') - sSup ((fun u ↦ q₂ ξ' u) '' A_adm ξ')) := by
    simp only [contBellmanOp_apply, ξ']; ring
  rw [heq, abs_mul, abs_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left hsup hγ

private theorem contQIter_succ_sub_le {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mg Mq₀ : ℝ}
    (hγ : 0 ≤ γ) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (hg_bound : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |g ξ v| ≤ Mg)
    (hq₀_bound : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |q₀ ξ v| ≤ Mq₀) :
    ∀ k : ℕ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
      |contQIter f g A_adm γ q₀ (k + 1) ξ v - contQIter f g A_adm γ q₀ k ξ v| ≤
        γ ^ k * (Mg + (1 + γ) * Mq₀)
  | 0, ξ, hξ, v, hv => by
      simp only [pow_zero, one_mul, contQIter_succ, contQIter_zero]
      set ξ' := f ξ v
      have hξ' : ξ' ∈ S := hinv ξ hξ v hv
      have hsup_le : sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ') ≤ Mq₀ :=
        csSup_le ((hne ξ' hξ').image _)
          (by rintro _ ⟨u, hu, rfl⟩; exact (le_abs_self _).trans (hq₀_bound ξ' hξ' u hu))
      have hle_sup : -Mq₀ ≤ sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ') := by
        obtain ⟨u₀, hu₀⟩ := hne ξ' hξ'
        have h1 : q₀ ξ' u₀ ≤ sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ') :=
          le_csSup (contQIter_bddAbove hγ hinv hne hcomp hf hA hg hq₀ 0 hξ') ⟨u₀, hu₀, rfl⟩
        have h2 := (neg_le_abs (q₀ ξ' u₀)).trans (hq₀_bound ξ' hξ' u₀ hu₀)
        linarith
      have hsup_abs : |sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ')| ≤ Mq₀ :=
        abs_le.mpr ⟨hle_sup, hsup_le⟩
      have habs : |(g ξ v - q₀ ξ v) + γ * sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ')| ≤
          |g ξ v - q₀ ξ v| + γ * |sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ')| := by
        simpa only [abs_mul, abs_of_nonneg hγ] using
          abs_add_le (g ξ v - q₀ ξ v) (γ * sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ'))
      have h1 : |g ξ v - q₀ ξ v| ≤ Mg + Mq₀ :=
        (abs_sub _ _).trans (add_le_add (hg_bound ξ hξ v hv) (hq₀_bound ξ hξ v hv))
      have h2 := mul_le_mul_of_nonneg_left hsup_abs hγ
      have hring : g ξ v + γ * sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ') - q₀ ξ v =
          (g ξ v - q₀ ξ v) + γ * sSup ((fun u ↦ q₀ ξ' u) '' A_adm ξ') := by ring
      rw [hring]; linarith
  | k + 1, ξ, hξ, v, hv => by
      have ih := contQIter_succ_sub_le hγ hinv hne hcomp hf hA hg hq₀ hg_bound hq₀_bound k
      have hstep := contBellmanOp_sup_dist_le (g := g) hγ hinv hne
        (fun ξ' hξ' ↦ contQIter_bddAbove hγ hinv hne hcomp hf hA hg hq₀ (k + 1) hξ')
        (fun ξ' hξ' ↦ contQIter_bddAbove hγ hinv hne hcomp hf hA hg hq₀ k hξ') ih hξ hv
      exact hstep.trans_eq (by rw [pow_succ', mul_assoc])

/-- Uniform convergence of continuous Q-value iteration for discount factor $0 \le \gamma < 1$
and bounded stage rewards and initial values to a unique bounded continuous solution `qStar`
of the continuous Bellman optimality equation. -/
theorem exists_contOptQ_limit {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ Mg Mq₀ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀)
    (hMg : 0 ≤ Mg) (hMq₀ : 0 ≤ Mq₀)
    (hg_bound : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |g ξ v| ≤ Mg)
    (hq₀_bound : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |q₀ ξ v| ≤ Mq₀) :
    ∃ qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
        |contQIter f g A_adm γ q₀ k ξ v - qStar ξ v| ≤ C * γ ^ k) ∧
      TendstoUniformlyOn
        (fun k (p : (Fin n → ℝ) × (Fin m → ℝ)) ↦ contQIter f g A_adm γ q₀ k p.1 p.2)
        (fun p ↦ qStar p.1 p.2) Filter.atTop
        {p : (Fin n → ℝ) × (Fin m → ℝ) | p.1 ∈ S ∧ p.2 ∈ A_adm p.1} ∧
      (∀ ξ ∈ S, ContinuousOn (fun v ↦ qStar ξ v) (A_adm ξ)) ∧
      (∀ ξ ∈ S, ∃ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ, qStar ξ v' ≤ qStar ξ v) ∧
      (∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
        qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A_adm (f ξ v))) ∧
      (∀ q' : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
        (∃ M' : ℝ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |q' ξ v| ≤ M') →
        (∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
          q' ξ v = g ξ v + γ * sSup ((fun v' ↦ q' (f ξ v) v') '' A_adm (f ξ v))) →
        ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, q' ξ v = qStar ξ v) := by
  let D₀ : ℝ := Mg + (1 + γ) * Mq₀
  have hD₀ : 0 ≤ D₀ := by positivity
  let C : ℝ := D₀ / (1 - γ)
  have hC : 0 ≤ C := div_nonneg hD₀ (sub_pos.mpr hγ₁).le
  let qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ :=
    fun ξ v ↦ Filter.limUnder Filter.atTop fun k ↦ contQIter f g A_adm γ q₀ k ξ v
  have hstep := contQIter_succ_sub_le hγ₀ hinv hne hcomp hf hA hg hq₀ hg_bound hq₀_bound
  have hconv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
      Filter.Tendsto (fun k ↦ contQIter f g A_adm γ q₀ k ξ v) Filter.atTop (𝓝 (qStar ξ v)) := by
    intro ξ hξ v hv
    refine CauchySeq.tendsto_limUnder (cauchySeq_of_le_geometric γ D₀ hγ₁ fun k ↦ ?_)
    rw [Real.dist_eq, abs_sub_comm, mul_comm D₀]; exact hstep k ξ hξ v hv
  have hrate : ∀ k : ℕ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
      |contQIter f g A_adm γ q₀ k ξ v - qStar ξ v| ≤ C * γ ^ k := by
    intro k ξ hξ v hv
    have hfin : ∀ m : ℕ,
        |contQIter f g A_adm γ q₀ k ξ v - contQIter f g A_adm γ q₀ (m + k) ξ v| ≤ C * γ ^ k := by
      intro m
      have hsum_le :
          |contQIter f g A_adm γ q₀ k ξ v - contQIter f g A_adm γ q₀ (m + k) ξ v| ≤
            ∑ j ∈ Finset.range m, D₀ * γ ^ (k + j) := by
        induction m with
        | zero => simp
        | succ m ih =>
            rw [Finset.sum_range_succ, Nat.succ_add]
            have htri := abs_sub_le (contQIter f g A_adm γ q₀ k ξ v)
              (contQIter f g A_adm γ q₀ (m + k) ξ v)
              (contQIter f g A_adm γ q₀ (m + k + 1) ξ v)
            have hs := hstep (m + k) ξ hξ v hv
            rw [abs_sub_comm] at hs
            have hpow : γ ^ (m + k) * (Mg + (1 + γ) * Mq₀) = D₀ * γ ^ (k + m) := by
              rw [Nat.add_comm m k]; ring
            linarith
      have hfac : (∑ j ∈ Finset.range m, D₀ * γ ^ (k + j)) =
          D₀ * γ ^ k * ∑ j ∈ Finset.range m, γ ^ j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
      have hpart : ∑ j ∈ Finset.range m, γ ^ j ≤ (1 - γ)⁻¹ := by
        have hs := (summable_geometric_of_lt_one hγ₀ hγ₁).sum_le_tsum (Finset.range m)
          fun j _ ↦ pow_nonneg hγ₀ j
        rwa [tsum_geometric_of_lt_one hγ₀ hγ₁] at hs
      have hgeom := mul_le_mul_of_nonneg_left hpart (mul_nonneg hD₀ (pow_nonneg hγ₀ k))
      have hCeq : D₀ * γ ^ k * (1 - γ)⁻¹ = C * γ ^ k := by simp only [C, div_eq_mul_inv]; ring
      linarith
    exact le_of_tendsto' (Filter.Tendsto.abs
      (tendsto_const_nhds.sub ((hconv ξ hξ v hv).comp (Filter.tendsto_add_atTop_nat k)))) hfin
  have ht0 : Filter.Tendsto (fun k : ℕ ↦ C * γ ^ k) Filter.atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁)
  have hunif : TendstoUniformlyOn
      (fun k (p : (Fin n → ℝ) × (Fin m → ℝ)) ↦ contQIter f g A_adm γ q₀ k p.1 p.2)
      (fun p ↦ qStar p.1 p.2) Filter.atTop
      {p : (Fin n → ℝ) × (Fin m → ℝ) | p.1 ∈ S ∧ p.2 ∈ A_adm p.1} := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [ht0.eventually (gt_mem_nhds hε)] with k hk p hp
    rw [Real.dist_eq, abs_sub_comm]; exact (hrate k p.1 hp.1 p.2 hp.2).trans_lt hk
  have hcontStar : ∀ ξ ∈ S, ContinuousOn (fun v ↦ qStar ξ v) (A_adm ξ) := by
    intro ξ hξ
    have hunif_ξ : TendstoUniformlyOn (fun k v ↦ contQIter f g A_adm γ q₀ k ξ v)
        (fun v ↦ qStar ξ v) Filter.atTop (A_adm ξ) := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [ht0.eventually (gt_mem_nhds hε)] with k hk v hv
      rw [Real.dist_eq, abs_sub_comm]; exact (hrate k ξ hξ v hv).trans_lt hk
    exact hunif_ξ.continuousOn (Filter.Eventually.of_forall fun k ↦
      contQIter_continuousOn hγ₀ hinv hne hcomp hf hA hg hq₀ k hξ).frequently
  have hbddStar : ∀ ξ ∈ S, BddAbove ((fun v ↦ qStar ξ v) '' A_adm ξ) :=
    fun ξ hξ ↦ (hcomp ξ hξ).bddAbove_image (hcontStar ξ hξ)
  have hattain : ∀ ξ ∈ S, ∃ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ, qStar ξ v' ≤ qStar ξ v :=
    fun ξ hξ ↦ (hcomp ξ hξ).exists_isMaxOn (hne ξ hξ) (hcontStar ξ hξ)
  have hbellman : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
      qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A_adm (f ξ v)) := by
    intro ξ hξ v hv
    have ht_lhs := (hconv ξ hξ v hv).comp (Filter.tendsto_add_atTop_nat 1)
    have ht_rhs : Filter.Tendsto (fun k ↦ contQIter f g A_adm γ q₀ (k + 1) ξ v)
        Filter.atTop (𝓝 (contBellmanOp f g A_adm γ qStar ξ v)) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      have htγ : Filter.Tendsto (fun k : ℕ ↦ γ * (C * γ ^ k)) Filter.atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul ht0
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htγ ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hbell := contBellmanOp_sup_dist_le (g := g) hγ₀ hinv hne
        (fun ξ' hξ' ↦ contQIter_bddAbove hγ₀ hinv hne hcomp hf hA hg hq₀ k hξ')
        hbddStar (hrate k) hξ hv
      have hN' := hN k hk
      rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hN'
      rw [Real.dist_eq]; exact hbell.trans_lt hN'
    exact tendsto_nhds_unique ht_lhs ht_rhs
  have huniq : ∀ q' : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
      (∃ M' : ℝ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |q' ξ v| ≤ M') →
      (∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
        q' ξ v = g ξ v + γ * sSup ((fun v' ↦ q' (f ξ v) v') '' A_adm (f ξ v))) →
      ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, q' ξ v = qStar ξ v := by
    intro q' ⟨M', hM'⟩ hq'bell
    let K : ℝ := max M' 0 + (Mq₀ + C)
    have hbdd' : ∀ ξ ∈ S, BddAbove ((fun v ↦ q' ξ v) '' A_adm ξ) :=
      fun ξ hξ ↦ ⟨M', by rintro _ ⟨v, hv, rfl⟩; exact (le_abs_self _).trans (hM' ξ hξ v hv)⟩
    have hiter_diff : ∀ k : ℕ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |q' ξ v - qStar ξ v| ≤ γ ^ k * K := by
      intro k; induction k with
      | zero =>
          intro ξ hξ v hv; rw [pow_zero, one_mul]
          have h1 : |q' ξ v| ≤ max M' 0 := (hM' ξ hξ v hv).trans (le_max_left M' 0)
          have h0 := hrate 0 ξ hξ v hv; rw [pow_zero, mul_one, contQIter_zero] at h0
          have h0' := hq₀_bound ξ hξ v hv
          have habs : |qStar ξ v| ≤ |q₀ ξ v| + |q₀ ξ v - qStar ξ v| := by
            rw [abs_sub_comm (q₀ ξ v)]; simpa using abs_add_le (q₀ ξ v) (qStar ξ v - q₀ ξ v)
          exact (abs_sub _ _).trans (by linarith)
      | succ k ih =>
          intro ξ hξ v hv; rw [hq'bell ξ hξ v hv, hbellman ξ hξ v hv]
          have hs := contBellmanOp_sup_dist_le (g := g) hγ₀ hinv hne hbdd' hbddStar ih hξ hv
          rw [pow_succ', mul_assoc]; exact hs
    intro ξ hξ v hv
    have htK : Filter.Tendsto (fun k : ℕ ↦ γ ^ k * K) Filter.atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul tendsto_const_nhds
    have hle0 : |q' ξ v - qStar ξ v| ≤ 0 :=
      ge_of_tendsto htK (Filter.Eventually.of_forall fun k ↦ hiter_diff k ξ hξ v hv)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  exact ⟨qStar, ⟨C, hC, hrate⟩, hunif, hcontStar, hattain, hbellman, huniq⟩

/-- Compact-domain version of `exists_contOptQ_limit` where uniform bounds on `g` and `q₀` are
inferred automatically from compactness of `S` and `A`. -/
theorem exists_contOptQ_limit_of_compact {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A : Set (Fin m → ℝ)} {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)}
    {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g q₀ : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Lfξ Lfv LA Lgξ Lgv Lξ₀ Lv₀ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hS : IsCompact S) (hAcomp : IsCompact A)
    (hsub : ∀ ξ ∈ S, A_adm ξ ⊆ A) (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hne : ∀ ξ ∈ S, (A_adm ξ).Nonempty) (hcomp : ∀ ξ ∈ S, IsCompact (A_adm ξ))
    (hf : IsDynamicsLipschitz S A_adm f Lfξ Lfv) (hA : IsAdmissibleHausdorffLipschitz S A_adm LA)
    (hg : IsRewardLipschitz S A_adm g Lgξ Lgv) (hq₀ : IsQInitLipschitz S A_adm q₀ Lξ₀ Lv₀) :
    ∃ qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ,
      (∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, ∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
        |contQIter f g A_adm γ q₀ k ξ v - qStar ξ v| ≤ C * γ ^ k) ∧
      TendstoUniformlyOn
        (fun k (p : (Fin n → ℝ) × (Fin m → ℝ)) ↦ contQIter f g A_adm γ q₀ k p.1 p.2)
        (fun p ↦ qStar p.1 p.2) Filter.atTop
        {p : (Fin n → ℝ) × (Fin m → ℝ) | p.1 ∈ S ∧ p.2 ∈ A_adm p.1} ∧
      (∀ ξ ∈ S, ContinuousOn (fun v ↦ qStar ξ v) (A_adm ξ)) ∧
      (∀ ξ ∈ S, ∃ v ∈ A_adm ξ, ∀ v' ∈ A_adm ξ, qStar ξ v' ≤ qStar ξ v) ∧
      (∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
        qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A_adm (f ξ v))) := by
  obtain ⟨Mg, hMg, hg_bound⟩ := exists_admissible_reward_bound_of_compact hS hAcomp hsub hg
  obtain ⟨Mq₀, hMq₀, hq₀_bound⟩ :=
    exists_admissible_bound_of_compact hS hAcomp hsub hq₀.1 hq₀.2.1 hq₀.2.2
  obtain ⟨qStar, h1, h2, h3, h4, h5, _⟩ :=
    exists_contOptQ_limit hγ₀ hγ₁ hinv hne hcomp hf hA hg hq₀ hMg hMq₀ hg_bound hq₀_bound
  exact ⟨qStar, h1, h2, h3, h4, h5⟩

/-- Bellman optimality upper bound: any bounded solution `qStar` of the continuous Bellman
optimality equation dominates `contDiscountedReturn g γ ξ_traj v_traj` along every admissible
trajectory starting at `(ξ_traj 0, v_traj 0)`. -/
theorem contDiscountedReturn_le_of_bellman {n m : ℕ} {S : Set (Fin n → ℝ)}
    {A_adm : (Fin n → ℝ) → Set (Fin m → ℝ)} {f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)}
    {g qStar : (Fin n → ℝ) → (Fin m → ℝ) → ℝ} {γ Mq : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (hinv : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, f ξ v ∈ S)
    (hbdd : ∀ ξ ∈ S, BddAbove ((fun v ↦ qStar ξ v) '' A_adm ξ))
    (hMq : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ, |qStar ξ v| ≤ Mq)
    (hbell : ∀ ξ ∈ S, ∀ v ∈ A_adm ξ,
      qStar ξ v = g ξ v + γ * sSup ((fun v' ↦ qStar (f ξ v) v') '' A_adm (f ξ v)))
    {ξ_traj : ℕ → Fin n → ℝ} {v_traj : ℕ → Fin m → ℝ}
    (hξ₀ : ξ_traj 0 ∈ S) (hv_adm : ∀ t, v_traj t ∈ A_adm (ξ_traj t))
    (hstep : ∀ t, ξ_traj (t + 1) = f (ξ_traj t) (v_traj t)) :
    contDiscountedReturn g γ ξ_traj v_traj ≤ qStar (ξ_traj 0) (v_traj 0) := by
  have hmem : ∀ t : ℕ, ξ_traj t ∈ S := fun t ↦ by
    induction t with
    | zero => exact hξ₀
    | succ t ih => rw [hstep t]; exact hinv (ξ_traj t) ih (v_traj t) (hv_adm t)
  have hfin : ∀ T : ℕ, (∑ t ∈ Finset.range T, γ ^ t * g (ξ_traj t) (v_traj t)) +
      γ ^ T * qStar (ξ_traj T) (v_traj T) ≤ qStar (ξ_traj 0) (v_traj 0) := fun T ↦ by
    induction T with
    | zero => simp
    | succ T ih =>
        have hbellT := hbell (ξ_traj T) (hmem T) (v_traj T) (hv_adm T)
        rw [← hstep T] at hbellT
        have hle_sup : qStar (ξ_traj (T + 1)) (v_traj (T + 1)) ≤
            sSup ((fun v' ↦ qStar (ξ_traj (T + 1)) v') '' A_adm (ξ_traj (T + 1))) :=
          le_csSup (hbdd (ξ_traj (T + 1)) (hmem (T + 1))) ⟨v_traj (T + 1), hv_adm (T + 1), rfl⟩
        have hstep_le : g (ξ_traj T) (v_traj T) +
            γ * qStar (ξ_traj (T + 1)) (v_traj (T + 1)) ≤ qStar (ξ_traj T) (v_traj T) := by
          nlinarith
        have hpow_le := mul_le_mul_of_nonneg_left hstep_le (pow_nonneg hγ₀ T)
        rw [Finset.sum_range_succ, pow_succ']; linarith
  have hg_bound : ∀ t : ℕ, |g (ξ_traj t) (v_traj t)| ≤ Mq + γ * Mq := fun t ↦ by
    have hbellt := hbell (ξ_traj t) (hmem t) (v_traj t) (hv_adm t)
    have ht1 := hinv (ξ_traj t) (hmem t) (v_traj t) (hv_adm t)
    have hvt1 := hv_adm (t + 1); rw [hstep t] at hvt1
    set S_next := (fun v' ↦ qStar (f (ξ_traj t) (v_traj t)) v') '' A_adm (f (ξ_traj t) (v_traj t))
    have hsup_abs : |sSup S_next| ≤ Mq := abs_le.mpr
      ⟨by linarith [le_csSup (hbdd _ ht1) ⟨v_traj (t + 1), hvt1, rfl⟩,
          (neg_le_abs (qStar (f (ξ_traj t) (v_traj t)) (v_traj (t + 1)))).trans
            (hMq _ ht1 (v_traj (t + 1)) hvt1)],
        csSup_le ⟨_, ⟨v_traj (t + 1), hvt1, rfl⟩⟩
          (by rintro _ ⟨u, hu, rfl⟩; exact (le_abs_self _).trans (hMq _ ht1 u hu))⟩
    have habs : |qStar (ξ_traj t) (v_traj t) - γ * sSup S_next| ≤
        |qStar (ξ_traj t) (v_traj t)| + γ * |sSup S_next| := by
      simpa only [abs_mul, abs_of_nonneg hγ₀] using
        abs_sub (qStar (ξ_traj t) (v_traj t)) (γ * sSup S_next)
    have hq_abs := hMq _ (hmem t) _ (hv_adm t)
    have hmul := mul_le_mul_of_nonneg_left hsup_abs hγ₀
    rw [show g (ξ_traj t) (v_traj t) = qStar (ξ_traj t) (v_traj t) - γ * sSup S_next by linarith]
    linarith
  have hsum := summable_contDiscountedReturn g (abs_lt.mpr ⟨by linarith, hγ₁⟩) hg_bound
  have ht_rem : Filter.Tendsto (fun T : ℕ ↦ γ ^ T * qStar (ξ_traj T) (v_traj T))
      Filter.atTop (𝓝 0) := by
    have hconst : Filter.Tendsto (fun _ : ℕ ↦ Mq) Filter.atTop (𝓝 Mq) := tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun T ↦ ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).mul hconst))
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hγ₀]
    exact mul_le_mul_of_nonneg_left (hMq (ξ_traj T) (hmem T) (v_traj T) (hv_adm T))
      (pow_nonneg hγ₀ T)
  have ht_tot := hsum.tendsto_sum_tsum_nat.add ht_rem
  simp only [add_zero] at ht_tot
  exact le_of_tendsto' ht_tot hfin

end OptimalContinuousQ

/-! ### Two-Dimensional Nonlinear Control Plant Witness -/

section BenchmarkWitness

/-- Compact two-dimensional state box `[-1, 1] × [-1, 1]` for the nonlinear benchmark plant. -/
def plant2DState : Set (Fin 2 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- Compact one-dimensional action box `[-1, 1]` for the nonlinear benchmark plant. -/
def plant2DAction : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1

/-- Two-dimensional nonlinear discrete-time dynamics with cosine coupling and bounded control. -/
def plant2DDyn (ξ : Fin 2 → ℝ) (v : Fin 1 → ℝ) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then 1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)
    else 1 / 2 * ξ 1 + 1 / 100 * v 0

/-- Quadratic state-regulation stage reward on `Fin 2 → ℝ`. -/
def plant2DReward (ξ : Fin 2 → ℝ) (_ : Fin 1 → ℝ) : ℝ := -(ξ 0 ^ 2 + ξ 1 ^ 2)

/-- Forward invariance of `plant2DState` under `plant2DDyn` for all controls in `plant2DAction`. -/
theorem plant2DDyn_mem_state {ξ : Fin 2 → ℝ} (hξ : ξ ∈ plant2DState)
    {v : Fin 1 → ℝ} (hv : v ∈ plant2DAction) : plant2DDyn ξ v ∈ plant2DState := by
  rw [plant2DState, Set.mem_univ_pi] at hξ ⊢; rw [plant2DAction, Set.mem_univ_pi] at hv
  have hcos := Real.abs_cos_le_one (3 * ξ 1); rw [abs_le] at hcos
  intro i; fin_cases i
  · change 1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1) ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨by linarith [(hξ 0).1, hcos.1], by linarith [(hξ 0).2, hcos.2]⟩
  · change 1 / 2 * ξ 1 + 1 / 100 * v 0 ∈ Set.Icc (-1 : ℝ) 1
    exact ⟨by linarith [(hξ 1).1, (hv 0).1], by linarith [(hξ 1).2, (hv 0).2]⟩

/-- Non-vacuity witness instantiating `gridPoints_nonempty_of_box`, `IsDynamicsLipschitz`,
`IsAdmissibleHausdorffLipschitz`, `IsRewardLipschitz`, `IsQInitLipschitz`,
`contQIter_lipschitz`, and `exists_contOptQ_limit_of_compact` on a concrete two-dimensional
nonlinear control system. -/
theorem plant2D_continuousQ_witness :
    (gridPoints plant2DState (1 / 2)).Nonempty ∧
    IsDynamicsLipschitz plant2DState (enabledInputs plant2DState plant2DAction plant2DDyn)
      plant2DDyn (4 / 5) (1 / 100) ∧
    IsAdmissibleHausdorffLipschitz plant2DState
      (enabledInputs plant2DState plant2DAction plant2DDyn) 0 ∧
    IsRewardLipschitz plant2DState (enabledInputs plant2DState plant2DAction plant2DDyn)
      plant2DReward 4 0 ∧
    ∃ qStar : (Fin 2 → ℝ) → (Fin 1 → ℝ) → ℝ,
      (∀ ξ ∈ plant2DState, ∀ v ∈ enabledInputs plant2DState plant2DAction plant2DDyn ξ,
        qStar ξ v = plant2DReward ξ v + (9 / 10 : ℝ) *
          sSup ((fun v' ↦ qStar (plant2DDyn ξ v) v') ''
            enabledInputs plant2DState plant2DAction plant2DDyn (plant2DDyn ξ v))) := by
  have hgrid : (gridPoints plant2DState (1 / 2)).Nonempty :=
    gridPoints_nonempty_of_box (fun _ ↦ -1) (fun _ ↦ 1) (by norm_num) fun _ ↦ by norm_num
  have h01 : ∀ ξ ξ' : Fin 2 → ℝ, |ξ 0 - ξ' 0| ≤ ‖ξ - ξ'‖ ∧ |ξ 1 - ξ' 1| ≤ ‖ξ - ξ'‖ := fun ξ ξ' ↦
    ⟨by simpa using norm_le_pi_norm (ξ - ξ') 0, by simpa using norm_le_pi_norm (ξ - ξ') 1⟩
  have hdyn : IsDynamicsLipschitz plant2DState
      (enabledInputs plant2DState plant2DAction plant2DDyn) plant2DDyn (4 / 5) (1 / 100) := by
    refine ⟨by norm_num, by norm_num, fun ξ _ ξ' _ v _ v' _ ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_⟩
    obtain ⟨h0, h1⟩ := h01 ξ ξ'
    have hu : |v 0 - v' 0| ≤ ‖v - v'‖ := by simpa using norm_le_pi_norm (v - v') 0
    fin_cases i
    · have hcos : |Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)| ≤ 3 * |ξ 1 - ξ' 1| := by
        simpa [← mul_sub, abs_mul] using Real.abs_cos_sub_cos_le (3 * ξ 1) (3 * ξ' 1)
      have habs : |1 / 2 * (ξ 0 - ξ' 0) + 1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1))| ≤
          1 / 2 * |ξ 0 - ξ' 0| + 1 / 10 * |Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)| := by
        simpa [abs_mul] using abs_add_le (1 / 2 * (ξ 0 - ξ' 0))
          (1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)))
      change |(1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)) -
          (1 / 2 * ξ' 0 + 1 / 10 * Real.cos (3 * ξ' 1))| ≤ 4 / 5 * ‖ξ - ξ'‖ + 1 / 100 * ‖v - v'‖
      rw [show (1 / 2 * ξ 0 + 1 / 10 * Real.cos (3 * ξ 1)) -
        (1 / 2 * ξ' 0 + 1 / 10 * Real.cos (3 * ξ' 1)) =
        1 / 2 * (ξ 0 - ξ' 0) + 1 / 10 * (Real.cos (3 * ξ 1) - Real.cos (3 * ξ' 1)) by ring]
      nlinarith [norm_nonneg (v - v')]
    · have habs : |1 / 2 * (ξ 1 - ξ' 1) + 1 / 100 * (v 0 - v' 0)| ≤
          1 / 2 * |ξ 1 - ξ' 1| + 1 / 100 * |v 0 - v' 0| := by
        simpa [abs_mul] using abs_add_le (1 / 2 * (ξ 1 - ξ' 1)) (1 / 100 * (v 0 - v' 0))
      change |(1 / 2 * ξ 1 + 1 / 100 * v 0) - (1 / 2 * ξ' 1 + 1 / 100 * v' 0)| ≤
        4 / 5 * ‖ξ - ξ'‖ + 1 / 100 * ‖v - v'‖
      rw [show (1 / 2 * ξ 1 + 1 / 100 * v 0) - (1 / 2 * ξ' 1 + 1 / 100 * v' 0) =
        1 / 2 * (ξ 1 - ξ' 1) + 1 / 100 * (v 0 - v' 0) by ring]
      nlinarith [norm_nonneg (ξ - ξ')]
  have hadm := isAdmissibleHausdorffLipschitz_enabledInputs_of_invariant
    plant2DState plant2DAction plant2DDyn fun ξ hξ v hv ↦ plant2DDyn_mem_state hξ hv
  have hrew : IsRewardLipschitz plant2DState
      (enabledInputs plant2DState plant2DAction plant2DDyn) plant2DReward 4 0 := by
    refine ⟨by norm_num, le_rfl, fun ξ hξ ξ' hξ' v _ v' _ ↦ ?_⟩
    rw [plant2DState, Set.mem_univ_pi] at hξ hξ'
    obtain ⟨hd0, hd1⟩ := h01 ξ ξ'
    have hξ0 := abs_le.mpr (hξ 0); have hξ1 := abs_le.mpr (hξ 1)
    have hξ'0 := abs_le.mpr (hξ' 0); have hξ'1 := abs_le.mpr (hξ' 1)
    have habs : |-(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2)| ≤
        |(ξ' 0 - ξ 0) * (ξ' 0 + ξ 0)| + |(ξ' 1 - ξ 1) * (ξ' 1 + ξ 1)| := by
      rw [show -(ξ 0 ^ 2 + ξ 1 ^ 2) - -(ξ' 0 ^ 2 + ξ' 1 ^ 2) =
        (ξ' 0 - ξ 0) * (ξ' 0 + ξ 0) + (ξ' 1 - ξ 1) * (ξ' 1 + ξ 1) by ring]
      exact abs_add_le _ _
    rw [abs_mul, abs_mul, abs_sub_comm (ξ' 0), abs_sub_comm (ξ' 1)] at habs
    have hm0 := mul_le_mul hd0 ((abs_add_le _ _).trans (by linarith) : |ξ' 0 + ξ 0| ≤ 2)
      (abs_nonneg _) (norm_nonneg _)
    have hm1 := mul_le_mul hd1 ((abs_add_le _ _).trans (by linarith) : |ξ' 1 + ξ 1| ≤ 2)
      (abs_nonneg _) (norm_nonneg _)
    exact habs.trans (by linarith)
  have hScomp : IsCompact plant2DState := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hAcomp : IsCompact plant2DAction := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨qStar, _, _, _, _, hbell⟩ :=
    exists_contOptQ_limit_of_compact (γ := 9 / 10) (by norm_num) (by norm_num) hScomp hAcomp
      (fun ξ _ ↦ enabledInputs_subset plant2DState plant2DAction plant2DDyn ξ)
      (fun _ _ _ hv ↦ hv.2)
      (fun ξ hξ ↦ ⟨0, Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩,
        plant2DDyn_mem_state hξ (Set.mem_univ_pi.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩)⟩)
      (fun ξ hξ ↦ isCompact_enabledInputs hScomp.isClosed hAcomp
        ((hdyn.continuousOn_action hξ).mono fun v hv ↦ ⟨hv, plant2DDyn_mem_state hξ hv⟩))
      hdyn hadm hrew (isQInitLipschitz_zero plant2DState _)
  exact ⟨hgrid, hdyn, hadm, hrew, qStar, hbell⟩

end BenchmarkWitness

end Papers.arxiv_2406_01548

end
