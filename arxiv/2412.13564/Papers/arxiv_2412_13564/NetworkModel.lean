module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Hoang Trinh, Nhat-Minh Le-Phan,
   Hyo-Sung Ahn, "The networked input-output economic problem", arXiv:2412.13564 (v2),
   https://arxiv.org/abs/2412.13564. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_13564.PerronDigraph

/-!
# Networked Leontief Input–Output Economic Model and Distributed Algorithm

Formalizes Sections I-B, I-C, and II-A of Minh Hoang Trinh, Nhat-Minh Le-Phan, and Hyo-Sung Ahn,
*The networked input-output economic problem* (`arXiv:2412.13564v2`):

1. **Single-economy Leontief input–output model (Section I-B)**: balance equations
   `z = A *ᵥ z + y` (open) and `z = A *ᵥ z` (closed), and productive matrices (`IsProductive`).
2. **Matrix-weighted networked input–output model (Section I-C)**: block-aggregated
   adjacency matrix `aggMatrix W A : Matrix (V × I) (V × I) ℝ` (with `finProdFinEquiv` bridge
   `aggMatrixFin` to `Fin (n * d)`), structural hypotheses `AssumptionOne`, `AssumptionTwo`,
   out-root self-loop condition `HasOutRootSelfLoop`, and the closed/open model specifications
   `ClosedModelHyp` and `OpenModelHyp`.
3. **Distributed matrix-weighted updating algorithm (Section II-A)**: discrete-time iteration
   `step` and trajectory `orbit`, agent-level and layer-decomposed update equations, fixed-point
   characterization, and explicit power-series trajectory formula.

## Main declarations

* `Papers.arxiv_2412_13564.leontiefBalanceEq`, `Papers.arxiv_2412_13564.leontiefClosedEq`,
  `Papers.arxiv_2412_13564.IsProductive`
* `Papers.arxiv_2412_13564.aggMatrix`, `Papers.arxiv_2412_13564.aggMatrixFin`
* `Papers.arxiv_2412_13564.AssumptionOne`, `Papers.arxiv_2412_13564.AssumptionTwo`,
  `Papers.arxiv_2412_13564.HasOutRootSelfLoop`, `Papers.arxiv_2412_13564.ClosedModelHyp`,
  `Papers.arxiv_2412_13564.OpenModelHyp`
* `Papers.arxiv_2412_13564.step`, `Papers.arxiv_2412_13564.orbit`,
  `Papers.arxiv_2412_13564.orbit_closed_eq`, `Papers.arxiv_2412_13564.orbit_eq_pow_add_sum`

## Source correspondence

* `draft.tex` (`arXiv:2412.13564v2`):
  * Section I-B (`eq:c15_input-output-model`, `eq:c15_input-output-model-matrix-form`,
    `def:c15_productive_matrix`): `leontiefBalanceEq`, `leontiefClosedEq`, `IsProductive`.
  * Section I-C (`assumption:c15_1`, `assumption:c15_2`, `eq:c15_networked_leontiff_model`,
    `eq:c15_networked_leontiff_model_matrix`, `c15_problem`): `aggMatrix`, `aggMatrixFin`,
    `AssumptionOne`, `AssumptionTwo`, `HasOutRootSelfLoop`, `ClosedModelHyp`, `OpenModelHyp`.
  * Section II-A (`eq:c15_dmwc`, `eq:c15_consensus`): `step`, `step_apply_agent`,
    `step_apply_layers`, `orbit`, `orbit_closed_eq`, `orbit_eq_pow_add_sum`.
-/

public section

namespace Papers.arxiv_2412_13564

open Filter Matrix

/-! ### 1. Single-economy Leontief input–output model (Section I-B) -/

section SingleLeontief

variable {I : Type*} [Fintype I]

/-- Static Leontief input–output balance equation `z = A *ᵥ z + y` for consumption matrix `A`,
demand vector `y`, and output/price vector `z`. -/
@[nolint defsWithUnderscore]
def leontiefBalanceEq (A : Matrix I I ℝ) (y z : I → ℝ) : Prop :=
  z = A *ᵥ z + y

/-- Unapplied propositional unfolding of `leontiefBalanceEq`. -/
theorem leontiefBalanceEq_def (A : Matrix I I ℝ) (y z : I → ℝ) :
    leontiefBalanceEq A y z ↔ z = A *ᵥ z + y := Iff.rfl

/-- `z` satisfies the open Leontief balance equation iff `z = A *ᵥ z + y`. -/
@[simp, grind =]
theorem leontiefBalanceEq_iff {A : Matrix I I ℝ} {y z : I → ℝ} :
    leontiefBalanceEq A y z ↔ z = A *ᵥ z + y := Iff.rfl

/-- Closed Leontief equilibrium equation `z = A *ᵥ z` (`y = 0`). -/
@[nolint defsWithUnderscore]
def leontiefClosedEq (A : Matrix I I ℝ) (z : I → ℝ) : Prop :=
  z = A *ᵥ z

/-- Unapplied propositional unfolding of `leontiefClosedEq`. -/
theorem leontiefClosedEq_def (A : Matrix I I ℝ) (z : I → ℝ) :
    leontiefClosedEq A z ↔ z = A *ᵥ z := Iff.rfl

/-- `z` satisfies the closed Leontief equation iff `z = A *ᵥ z`. -/
@[simp, grind =]
theorem leontiefClosedEq_iff {A : Matrix I I ℝ} {z : I → ℝ} :
    leontiefClosedEq A z ↔ z = A *ᵥ z := Iff.rfl

/-- **Definition 1 (`def:c15_productive_matrix`)**: a square real matrix `A : Matrix I I ℝ`
is **productive** if `A` is entrywise nonnegative and there exists a strictly positive vector
`r : I → ℝ` such that `r - A *ᵥ r` is strictly positive (`∀ p, 0 < r p - (A *ᵥ r) p`). -/
@[nolint defsWithUnderscore]
def IsProductive (A : Matrix I I ℝ) : Prop :=
  (∀ p q, 0 ≤ A p q) ∧ ∃ r : I → ℝ, (∀ p, 0 < r p) ∧ ∀ p, 0 < (r - A *ᵥ r) p

/-- Unapplied propositional unfolding of `IsProductive`. -/
theorem isProductive_def (A : Matrix I I ℝ) :
    IsProductive A ↔
      (∀ p q, 0 ≤ A p q) ∧ ∃ r : I → ℝ, (∀ p, 0 < r p) ∧ ∀ p, 0 < (r - A *ᵥ r) p := Iff.rfl

/-- `A` is productive iff `A ≥ 0` and `∃ r > 0, r - A *ᵥ r > 0`. -/
@[simp, grind =]
theorem isProductive_iff {A : Matrix I I ℝ} :
    IsProductive A ↔
      (∀ p q, 0 ≤ A p q) ∧ ∃ r : I → ℝ, (∀ p, 0 < r p) ∧ ∀ p, 0 < (r - A *ᵥ r) p := Iff.rfl

end SingleLeontief

/-! ### 2. Networked input–output economic model and assumptions (Section I-C) -/

section NetworkedModel

/-- The matrix-weighted block adjacency matrix `Ā = [w_{ij} A_{ij}]` on `V × I` associated with
inter-agent weight matrix `W : Matrix V V ℝ` and local consumption matrices
`A : V → V → Matrix I I ℝ`. -/
@[nolint defsWithUnderscore]
def aggMatrix {V I : Type*} (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) :
    Matrix (V × I) (V × I) ℝ :=
  fun ip jq ↦ W ip.1 jq.1 * A ip.1 jq.1 ip.2 jq.2

/-- Unapplied definitional unfolding of `aggMatrix`. -/
theorem aggMatrix_def {V I : Type*} (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) :
    aggMatrix W A = fun ip jq ↦ W ip.1 jq.1 * A ip.1 jq.1 ip.2 jq.2 := by
  unfold aggMatrix; rfl

/-- Entrywise evaluation of `aggMatrix W A` at `((i, p), (j, q))`. -/
@[simp, grind =]
theorem aggMatrix_apply {V I : Type*} (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ)
    (i j : V) (p q : I) :
    aggMatrix W A (i, p) (j, q) = W i j * A i j p q := by
  unfold aggMatrix; rfl

/-- Canonical `Fin (n * d)` matrix representation of `aggMatrix W A` via `finProdFinEquiv`. -/
@[nolint defsWithUnderscore]
def aggMatrixFin (n d : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (n * d)) (Fin (n * d)) ℝ :=
  (aggMatrix W A).reindex finProdFinEquiv finProdFinEquiv

/-- Entrywise evaluation of `aggMatrixFin n d W A` via `finProdFinEquiv.symm`. -/
theorem aggMatrixFin_apply (n d : ℕ) (W : Matrix (Fin n) (Fin n) ℝ)
    (A : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) (r c : Fin (n * d)) :
    aggMatrixFin n d W A r c =
      W (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1 *
        A (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm c).1
          (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm c).2 := by
  unfold aggMatrixFin aggMatrix; rfl

/-- **Assumption 1 (`assumption:c15_1`)**: `W : Matrix V V ℝ` is column-stochastic, its
support digraph `W.supportDigraph` has at least one out-root, and the principal submatrix of `W`
induced on the out-roots `outRoots W.supportDigraph` is aperiodic (hence strongly connected and
aperiodic). -/
@[nolint defsWithUnderscore]
def AssumptionOne {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) : Prop :=
  W ∈ colStochastic ℝ V ∧
    (outRoots W.supportDigraph).Nonempty ∧
    ∀ [Fintype (outRoots W.supportDigraph)],
      IsAperiodic (Matrix.submatrixClass W (outRoots W.supportDigraph))

/-- Unapplied propositional unfolding of `AssumptionOne`. -/
theorem assumptionOne_def {V : Type*} [Fintype V] [DecidableEq V] (W : Matrix V V ℝ) :
    AssumptionOne W ↔
      W ∈ colStochastic ℝ V ∧
        (outRoots W.supportDigraph).Nonempty ∧
        ∀ [Fintype (outRoots W.supportDigraph)],
          IsAperiodic (Matrix.submatrixClass W (outRoots W.supportDigraph)) := Iff.rfl

/-- Given `[Fintype (outRoots W.supportDigraph)]`, the principal submatrix on
`outRoots W.supportDigraph` is aperiodic under `AssumptionOne W`. -/
theorem AssumptionOne.isAperiodic_outRoots {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (h1 : AssumptionOne W) [Fintype (outRoots W.supportDigraph)] :
    IsAperiodic (Matrix.submatrixClass W (outRoots W.supportDigraph)) :=
  h1.2.2

/-- The induced subgraph of `W.supportDigraph` on `outRoots W.supportDigraph` is strongly
connected whenever `AssumptionOne W` holds. -/
theorem AssumptionOne.isStronglyConnected_outRoots {V : Type*} [Fintype V] [DecidableEq V]
    {W : Matrix V V ℝ} (_h1 : AssumptionOne W) :
    (W.supportDigraph.induce (outRoots W.supportDigraph)).IsStronglyConnected := by
  intro u v
  have hwalk : Relation.ReflTransGen W.supportDigraph.Adj u.1 v.1 := mem_outRoots_iff.mp u.2 v.1
  have hsub : ∀ {x y : V}, Relation.ReflTransGen W.supportDigraph.Adj x y →
      ∀ (hx : x ∈ outRoots W.supportDigraph) (hy : y ∈ outRoots W.supportDigraph),
        Relation.ReflTransGen (W.supportDigraph.induce (outRoots W.supportDigraph)).Adj
          ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro hx hy
      have heq : (⟨x, hx⟩ : outRoots W.supportDigraph) = ⟨x, hy⟩ := Subtype.ext rfl
      rw [heq]
    | @tail b c _ hbc ih =>
      intro hx hc
      have hb : b ∈ outRoots W.supportDigraph := mem_outRoots_of_adj hc hbc
      exact (ih hx hb).tail (Digraph.induce_adj.mpr hbc)
  exact hsub hwalk u.2 v.2

/-- **Assumption 2 (`assumption:c15_2`)**: for every active edge `(i, j)` (`0 < W i j`), the
matrix weight `A i j` is primitive (`(A i j).IsPrimitive`, in particular entrywise nonnegative with
strongly connected and aperiodic support digraph) and column-substochastic
(`∀ q, ∑ p, A i j p q ≤ 1`). -/
@[nolint defsWithUnderscore]
def AssumptionTwo {V I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) : Prop :=
  ∀ i j : V, 0 < W i j → (A i j).IsPrimitive ∧ ∀ q : I, ∑ p : I, A i j p q ≤ 1

/-- Unapplied propositional unfolding of `AssumptionTwo`. -/
theorem assumptionTwo_def {V I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) :
    AssumptionTwo W A ↔
      ∀ i j : V, 0 < W i j → (A i j).IsPrimitive ∧ ∀ q : I, ∑ p : I, A i j p q ≤ 1 := Iff.rfl

/-- Under `AssumptionTwo W A`, every active edge matrix `A i j` (`0 < W i j`) is
column-substochastic. -/
theorem AssumptionTwo.isColSubstochastic {V I : Type*} [Fintype I] [DecidableEq I]
    {W : Matrix V V ℝ} {A : V → V → Matrix I I ℝ} (h2 : AssumptionTwo W A)
    {i j : V} (hij : 0 < W i j) : IsColSubstochastic (A i j) :=
  isColSubstochastic_iff.mpr ⟨(h2 i j hij).1.nonneg, (h2 i j hij).2⟩

/-- Minimal structural self-loop condition on out-roots: at least one out-root `i₀` of
`W.supportDigraph` has a positive self-loop weight `0 < W i₀ i₀`, ensuring intra-agent mixing
across industry layers in the transposed aggregated digraph. -/
@[nolint defsWithUnderscore]
def HasOutRootSelfLoop {V : Type*} (W : Matrix V V ℝ) : Prop :=
  ∃ i₀ ∈ outRoots W.supportDigraph, 0 < W i₀ i₀

/-- Unapplied propositional unfolding of `HasOutRootSelfLoop`. -/
theorem hasOutRootSelfLoop_def {V : Type*} (W : Matrix V V ℝ) :
    HasOutRootSelfLoop W ↔ ∃ i₀ ∈ outRoots W.supportDigraph, 0 < W i₀ i₀ := Iff.rfl

/-- **Problem 1 (i) (`c15_problem`) — Closed networked input–output model**: every active
edge matrix `A i j` (`0 < W i j`) is column-stochastic, and the external demand vector `y` is
identically zero. -/
@[nolint defsWithUnderscore]
def ClosedModelHyp {V I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y : V × I → ℝ) : Prop :=
  (∀ i j : V, 0 < W i j → A i j ∈ colStochastic ℝ I) ∧ y = 0

/-- Unapplied propositional unfolding of `ClosedModelHyp`. -/
theorem closedModelHyp_def {V I : Type*} [Fintype I] [DecidableEq I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y : V × I → ℝ) :
    ClosedModelHyp W A y ↔
      (∀ i j : V, 0 < W i j → A i j ∈ colStochastic ℝ I) ∧ y = 0 := Iff.rfl

/-- **Problem 1 (ii) (`c15_problem`) — Open networked input–output model**: at least one
active edge `(i, j)` inside the out-root subgraph `outRoots W.supportDigraph` carries a strictly
column-substochastic matrix `A i j`, and the demand vector `y` is nonzero. -/
@[nolint defsWithUnderscore]
def OpenModelHyp {V I : Type*} [Fintype I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y : V × I → ℝ) : Prop :=
  (∃ i ∈ outRoots W.supportDigraph, ∃ j ∈ outRoots W.supportDigraph,
    0 < W i j ∧ IsStrictlyColSubstochastic (A i j)) ∧ y ≠ 0

/-- Unapplied propositional unfolding of `OpenModelHyp`. -/
theorem openModelHyp_def {V I : Type*} [Fintype I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y : V × I → ℝ) :
    OpenModelHyp W A y ↔
      (∃ i ∈ outRoots W.supportDigraph, ∃ j ∈ outRoots W.supportDigraph,
        0 < W i j ∧ IsStrictlyColSubstochastic (A i j)) ∧ y ≠ 0 := Iff.rfl

end NetworkedModel

/-! ### 3. Distributed matrix-weighted updating algorithm (Section II-A) -/

section DistributedAlgorithm

variable {V I : Type*} [Fintype V] [Fintype I]

/-- One discrete-time step (`eq:c15_dmwc`) of the distributed matrix-weighted consensus
updating algorithm: `x[k+1] = aggMatrix W A *ᵥ x[k] + y`. -/
@[nolint defsWithUnderscore]
def step (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ)
    (y x : V × I → ℝ) : V × I → ℝ :=
  aggMatrix W A *ᵥ x + y

/-- Unapplied definitional unfolding of `step`. -/
theorem step_def (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y x : V × I → ℝ) :
    step W A y x = aggMatrix W A *ᵥ x + y := by
  unfold step; rfl

/-- Agent-wise form (`eq:c15_dmwc`) of `step`:
`x_i[k+1] = ∑_j w_{ij} A_{ij} x_j[k] + y_i`. -/
theorem step_apply_agent (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ)
    (y x : V × I → ℝ) (i : V) (p : I) :
    step W A y x (i, p) =
      (∑ j : V, (W i j • A i j) *ᵥ fun q : I ↦ x (j, q)) p + y (i, p) := by
  simp only [step, Pi.add_apply, mulVec, dotProduct, aggMatrix_apply, Fintype.sum_prod_type,
    Finset.sum_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

/-- Layer-decomposed form (`eq:c15_consensus`) of `step` splitting domestic (`j = i`),
intra-industry cross-agent (`j ≠ i, q = p`), and cross-industry cross-agent (`j ≠ i, q ≠ p`)
interactions. -/
theorem step_apply_layers [DecidableEq V] [DecidableEq I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y x : V × I → ℝ) (i : V) (p : I) :
    step W A y x (i, p) =
      (∑ q : I, W i i * A i i p q * x (i, q)) +
        (∑ j ∈ Finset.univ.erase i, W i j * A i j p p * x (j, p)) +
        (∑ j ∈ Finset.univ.erase i, ∑ q ∈ Finset.univ.erase p, W i j * A i j p q * x (j, q)) +
        y (i, p) := by
  rw [step_apply_agent]
  congr 1
  simp only [Finset.sum_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hsplit : ∀ j : V,
      (∑ q : I, W i j * (A i j p q * x (j, q))) =
        W i j * (A i j p p * x (j, p)) +
          ∑ q ∈ Finset.univ.erase p, W i j * (A i j p q * x (j, q)) := fun j ↦
    (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p)).symm
  simp_rw [hsplit, Finset.sum_add_distrib]
  ring

/-- Fixed points of `step W A y` coincide with solutions of the networked Leontief equation
`x = aggMatrix W A *ᵥ x + y` (`eq:c15_networked_leontiff_model_matrix`). -/
theorem step_eq_self_iff (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y x : V × I → ℝ) :
    step W A y x = x ↔ x = aggMatrix W A *ᵥ x + y :=
  eq_comm

/-- Discrete-time trajectory `k ↦ x[k]` generated by `step W A y` from initial state `x₀`. -/
@[nolint defsWithUnderscore]
def orbit (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ)
    (y x₀ : V × I → ℝ) : ℕ → (V × I → ℝ)
  | 0 => x₀
  | k + 1 => step W A y (orbit W A y x₀ k)

/-- Initial condition `orbit W A y x₀ 0 = x₀`. -/
@[simp]
theorem orbit_zero (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y x₀ : V × I → ℝ) :
    orbit W A y x₀ 0 = x₀ := by
  conv_lhs => unfold orbit

/-- One-step recurrence `orbit W A y x₀ (k + 1) = step W A y (orbit W A y x₀ k)`. -/
@[simp]
theorem orbit_succ (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y x₀ : V × I → ℝ) (k : ℕ) :
    orbit W A y x₀ (k + 1) = step W A y (orbit W A y x₀ k) := by
  conv_lhs => unfold orbit

/-- Closed-form matrix-power trajectory (`eq:c15_mwc_closed`) for the closed model (`y = 0`):
`orbit W A 0 x₀ k = (aggMatrix W A ^ k) *ᵥ x₀`. -/
theorem orbit_closed_eq [DecidableEq V] [DecidableEq I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (x₀ : V × I → ℝ) (k : ℕ) :
    orbit W A 0 x₀ k = (aggMatrix W A ^ k) *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orbit_succ, step_def, ih, add_zero, pow_succ', ← mulVec_mulVec]

/-- Explicit affine power-series formula for `orbit W A y x₀ k`:
`x[k] = Ā^k x[0] + (∑_{m < k} Ā^m) y`. -/
theorem orbit_eq_pow_add_sum [DecidableEq V] [DecidableEq I]
    (W : Matrix V V ℝ) (A : V → V → Matrix I I ℝ) (y x₀ : V × I → ℝ) (k : ℕ) :
    orbit W A y x₀ k =
      (aggMatrix W A ^ k) *ᵥ x₀ + (∑ m ∈ Finset.range k, aggMatrix W A ^ m) *ᵥ y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [orbit_succ, step_def, ih, mulVec_add, pow_succ', ← mulVec_mulVec, Finset.sum_range_succ',
      pow_zero, add_mulVec, one_mulVec, add_assoc]
    congr 2
    rw [sum_mulVec, sum_mulVec, mulVec_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [pow_succ', ← mulVec_mulVec]

end DistributedAlgorithm

end Papers.arxiv_2412_13564
