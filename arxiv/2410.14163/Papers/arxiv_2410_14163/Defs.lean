module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Santanu S Dey, Dahye Han, Yang Wang,
   "Aggregation of Bilinear Bipartite Equality Constraints and its Application to Structural
   Model Updating Problem", arXiv:2410.14163, https://arxiv.org/abs/2410.14163v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear Bipartite Equality Sets and Aggregation Closures

Core definitions and foundational properties for bounded sets defined by two bilinear bipartite
equality constraints, their scalar aggregations, and aggregation closures, together with
coordinate-swap and zero-padding dimension-lifting invariance lemmas.

## Main declarations

- `Papers.arxiv_2410_14163.bbEval`: evaluation of a bilinear bipartite form
  $x^\top Q y + a^\top x + b^\top y + c$.
- `Papers.arxiv_2410_14163.unitBox`: the unit hypercube $[0, 1]^{n_1} \times [0, 1]^{n_2}$.
- `Papers.arxiv_2410_14163.bbSet`: the feasible set $S$ of two bilinear bipartite equality
  constraints over the unit hypercube.
- `Papers.arxiv_2410_14163.aggSet`: the aggregated single-constraint set $S_\lambda$.
- `Papers.arxiv_2410_14163.aggClosure`: the aggregation closure
  $\bigcap_{\lambda \in T} \mathrm{conv}(S_\lambda)$.
- `Papers.arxiv_2410_14163.ConstraintsIndependent`: linear independence of the two constraints.
- `Papers.arxiv_2410_14163.lift_one_two_infinite_agg` and
  `Papers.arxiv_2410_14163.lift_one_two_agg_failure`: dimension-lifting lemmas extending
  $(n_1, n_2) = (1, 2)$ counterexamples to all positive dimensions with $n_1 + n_2 \ge 3$.

## Source correspondence

- `aggregation_submit.tex` (`arXiv:2410.14163v1`):
  - `eq:bb_set` (`bbEval`, `unitBox`, `bbSet`)
  - Section 1.1 (`aggSet`, `eq:aggregation` = `aggClosure`, `convex_aggClosure`,
    `bbSet_subset_aggSet`, `convexHull_bbSet_subset_aggClosure`)
  - `assumption:1` (`Set.Nonempty`), `assumption:2` (`ConstraintsIndependent`)
  - Section 3.1 (`aggClosure_antitone`)
  - Section 7 closing remark (`lift_one_two_infinite_agg`, `lift_one_two_agg_failure`)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_14163

public section

/-- Evaluation of a bilinear bipartite constraint function
$x^\top Q y + a^\top x + b^\top y + c$ on $(x, y) \in \mathbb{R}^{n_1} \times \mathbb{R}^{n_2}$. -/
def bbEval {n₁ n₂ : ℕ} (Q : Matrix (Fin n₁) (Fin n₂) ℝ) (a : Fin n₁ → ℝ) (b : Fin n₂ → ℝ)
    (c : ℝ) (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) : ℝ :=
  dotProduct p.1 (Q.mulVec p.2) + dotProduct a p.1 + dotProduct b p.2 + c

theorem bbEval_def {n₁ n₂ : ℕ} (Q : Matrix (Fin n₁) (Fin n₂) ℝ) (a : Fin n₁ → ℝ)
    (b : Fin n₂ → ℝ) (c : ℝ) :
    bbEval Q a b c = fun p ↦
      dotProduct p.1 (Q.mulVec p.2) + dotProduct a p.1 + dotProduct b p.2 + c := by
  rfl

@[simp]
theorem bbEval_apply {n₁ n₂ : ℕ} (Q : Matrix (Fin n₁) (Fin n₂) ℝ) (a : Fin n₁ → ℝ)
    (b : Fin n₂ → ℝ) (c : ℝ) (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    bbEval Q a b c p =
      dotProduct p.1 (Q.mulVec p.2) + dotProduct a p.1 + dotProduct b p.2 + c := by
  rfl

/-- The unit hypercube $[0, 1]^{n_1} \times [0, 1]^{n_2}$. -/
def unitBox (n₁ n₂ : ℕ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {p | (∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, p.2 j ∈ Set.Icc (0 : ℝ) 1)}

theorem unitBox_def (n₁ n₂ : ℕ) :
    unitBox n₁ n₂ =
      {p | (∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, p.2 j ∈ Set.Icc (0 : ℝ) 1)} := by
  rfl

@[simp]
theorem mem_unitBox_iff {n₁ n₂ : ℕ} {p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    p ∈ unitBox n₁ n₂ ↔
      (∀ i, p.1 i ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ j, p.2 j ∈ Set.Icc (0 : ℝ) 1) := by
  rfl

/-- The unit box $[0, 1]^{n_1} \times [0, 1]^{n_2}$ is convex. -/
theorem convex_unitBox (n₁ n₂ : ℕ) : Convex ℝ (unitBox n₁ n₂) := by
  intro p hp q hq a b ha hb hab
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · have hpi := hp.1 i
    have hqi := hq.1 i
    simp only [Set.mem_Icc, Prod.smul_fst, Prod.fst_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hpi hqi ⊢
    constructor <;> nlinarith
  · have hpj := hp.2 j
    have hqj := hq.2 j
    simp only [Set.mem_Icc, Prod.smul_snd, Prod.snd_add, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hpj hqj ⊢
    constructor <;> nlinarith

/-- The feasible set $S$ defined by two bilinear bipartite equality constraints over
$[0, 1]^{n_1} \times [0, 1]^{n_2}$. -/
def bbSet {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁ a₂ : Fin n₁ → ℝ)
    (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {p | p ∈ unitBox n₁ n₂ ∧ bbEval Q₁ a₁ b₁ c₁ p = 0 ∧ bbEval Q₂ a₂ b₂ c₂ p = 0}

theorem bbSet_def {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁ a₂ : Fin n₁ → ℝ)
    (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) :
    bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ =
      {p | p ∈ unitBox n₁ n₂ ∧ bbEval Q₁ a₁ b₁ c₁ p = 0 ∧ bbEval Q₂ a₂ b₂ c₂ p = 0} := by
  rfl

@[simp]
theorem mem_bbSet_iff {n₁ n₂ : ℕ} {Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ} {a₁ a₂ : Fin n₁ → ℝ}
    {b₁ b₂ : Fin n₂ → ℝ} {c₁ c₂ : ℝ} {p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    p ∈ bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ ↔
      p ∈ unitBox n₁ n₂ ∧ bbEval Q₁ a₁ b₁ c₁ p = 0 ∧ bbEval Q₂ a₂ b₂ c₂ p = 0 := by
  rfl

/-- The aggregated single-constraint set $S_\lambda$ obtained by weighting the two constraints by
$\lambda = (\lambda_1, \lambda_2) \in \mathbb{R}^2$. -/
def aggSet {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁ a₂ : Fin n₁ → ℝ)
    (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (lam : ℝ × ℝ) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  {p | p ∈ unitBox n₁ n₂ ∧
    lam.1 * bbEval Q₁ a₁ b₁ c₁ p + lam.2 * bbEval Q₂ a₂ b₂ c₂ p = 0}

theorem aggSet_def {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁ a₂ : Fin n₁ → ℝ)
    (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (lam : ℝ × ℝ) :
    aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam =
      {p | p ∈ unitBox n₁ n₂ ∧
        lam.1 * bbEval Q₁ a₁ b₁ c₁ p + lam.2 * bbEval Q₂ a₂ b₂ c₂ p = 0} := by
  rfl

@[simp]
theorem mem_aggSet_iff {n₁ n₂ : ℕ} {Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ} {a₁ a₂ : Fin n₁ → ℝ}
    {b₁ b₂ : Fin n₂ → ℝ} {c₁ c₂ : ℝ} {lam : ℝ × ℝ} {p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    p ∈ aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam ↔
      p ∈ unitBox n₁ n₂ ∧
        lam.1 * bbEval Q₁ a₁ b₁ c₁ p + lam.2 * bbEval Q₂ a₂ b₂ c₂ p = 0 := by
  rfl

/-- The aggregation closure $\bigcap_{\lambda \in T} \mathrm{conv}(S_\lambda)$ over a set of
aggregation weights $T \subseteq \mathbb{R}^2$. -/
def aggClosure {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁ a₂ : Fin n₁ → ℝ)
    (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (T : Set (ℝ × ℝ)) : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
  ⋂ lam ∈ T, convexHull ℝ (aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam)

theorem aggClosure_def {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁ a₂ : Fin n₁ → ℝ)
    (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (T : Set (ℝ × ℝ)) :
    aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T =
      ⋂ lam ∈ T, convexHull ℝ (aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam) := by
  rfl

@[simp]
theorem mem_aggClosure_iff {n₁ n₂ : ℕ} {Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ} {a₁ a₂ : Fin n₁ → ℝ}
    {b₁ b₂ : Fin n₂ → ℝ} {c₁ c₂ : ℝ} {T : Set (ℝ × ℝ)} {p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} :
    p ∈ aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T ↔
      ∀ lam ∈ T, p ∈ convexHull ℝ (aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam) := by
  simp [aggClosure]

/-- Linear independence of the two bilinear bipartite equality constraints: neither constraint
function is a scalar multiple of the other. -/
def ConstraintsIndependent {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) : Prop :=
  (¬ ∃ lam : ℝ, ∀ p, bbEval Q₁ a₁ b₁ c₁ p = lam * bbEval Q₂ a₂ b₂ c₂ p) ∧
  (¬ ∃ lam : ℝ, ∀ p, bbEval Q₂ a₂ b₂ c₂ p = lam * bbEval Q₁ a₁ b₁ c₁ p)

theorem constraintsIndependent_def {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) :
    ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ =
      ((¬ ∃ lam : ℝ, ∀ p, bbEval Q₁ a₁ b₁ c₁ p = lam * bbEval Q₂ a₂ b₂ c₂ p) ∧
       (¬ ∃ lam : ℝ, ∀ p, bbEval Q₂ a₂ b₂ c₂ p = lam * bbEval Q₁ a₁ b₁ c₁ p)) := by
  rfl

@[simp]
theorem constraintsIndependent_iff {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) :
    ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ ↔
      (¬ ∃ lam : ℝ, ∀ p, bbEval Q₁ a₁ b₁ c₁ p = lam * bbEval Q₂ a₂ b₂ c₂ p) ∧
      (¬ ∃ lam : ℝ, ∀ p, bbEval Q₂ a₂ b₂ c₂ p = lam * bbEval Q₁ a₁ b₁ c₁ p) := by
  rfl

/-- Standard linear-independence characterization implying `ConstraintsIndependent`. -/
theorem constraintsIndependent_of_linear {n₁ n₂ : ℕ} {Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ}
    {a₁ a₂ : Fin n₁ → ℝ} {b₁ b₂ : Fin n₂ → ℝ} {c₁ c₂ : ℝ}
    (h : ∀ lam₁ lam₂ : ℝ,
      (∀ p, lam₁ * bbEval Q₁ a₁ b₁ c₁ p + lam₂ * bbEval Q₂ a₂ b₂ c₂ p = 0) →
        lam₁ = 0 ∧ lam₂ = 0) :
    ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, hlam⟩
    have h0 := (h 1 (-lam) (fun p ↦ by rw [hlam p]; ring)).1
    norm_num at h0
  · rintro ⟨lam, hlam⟩
    have h0 := (h (-lam) 1 (fun p ↦ by rw [hlam p]; ring)).2
    norm_num at h0

/-! ### Basic properties of aggregations and aggregation closures -/

/-- Every feasible point in $S$ satisfies every aggregated constraint $S_\lambda$. -/
theorem bbSet_subset_aggSet {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (lam : ℝ × ℝ) :
    bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ ⊆ aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam := by
  intro p hp
  exact ⟨hp.1, by rw [hp.2.1, hp.2.2]; ring⟩

/-- Every feasible point in $S$ lies inside the unit box. -/
theorem bbSet_subset_unitBox {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) :
    bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ ⊆ unitBox n₁ n₂ :=
  fun _ hp ↦ hp.1

/-- Every aggregated set $S_\lambda$ lies inside the unit box. -/
theorem aggSet_subset_unitBox {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (lam : ℝ × ℝ) :
    aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam ⊆ unitBox n₁ n₂ :=
  fun _ hp ↦ hp.1

/-- The convex hull of $S_\lambda$ lies inside the unit box. -/
theorem convexHull_aggSet_subset_unitBox {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (lam : ℝ × ℝ) :
    convexHull ℝ (aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam) ⊆ unitBox n₁ n₂ :=
  convexHull_min (aggSet_subset_unitBox Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam) (convex_unitBox n₁ n₂)

/-- The convex hull of $S$ lies inside the unit box. -/
theorem convexHull_bbSet_subset_unitBox {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) :
    convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) ⊆ unitBox n₁ n₂ :=
  convexHull_min (bbSet_subset_unitBox Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) (convex_unitBox n₁ n₂)

/-- The aggregation closure over any $T \subseteq \mathbb{R}^2$ is convex. -/
theorem convex_aggClosure {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (T : Set (ℝ × ℝ)) :
    Convex ℝ (aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T) :=
  convex_iInter fun _ ↦ convex_iInter fun _ ↦ convex_convexHull ℝ _

/-- The convex hull of $S$ is contained in the aggregation closure over any
$T \subseteq \mathbb{R}^2$. -/
theorem convexHull_bbSet_subset_aggClosure {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (T : Set (ℝ × ℝ)) :
    convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) ⊆
      aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T := by
  intro p hp
  rw [mem_aggClosure_iff]
  intro lam _
  exact convexHull_mono (bbSet_subset_aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam) hp

/-- Enlarging the set of aggregation weights $T$ yields a tighter aggregation closure. -/
theorem aggClosure_antitone {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) {T₁ T₂ : Set (ℝ × ℝ)}
    (h : T₂ ⊆ T₁) :
    aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T₁ ⊆ aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T₂ := by
  intro p hp
  rw [mem_aggClosure_iff] at hp ⊢
  exact fun lam hlam ↦ hp lam (h hlam)

/-- Rescaling the aggregation weights by a nonzero scalar preserves $S_\lambda$. -/
theorem aggSet_smul_eq {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) {t : ℝ} (ht : t ≠ 0)
    (lam : ℝ × ℝ) :
    aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ (t * lam.1, t * lam.2) =
      aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam := by
  ext p
  simp only [mem_aggSet_iff]
  constructor
  · rintro ⟨hbox, heq⟩
    refine ⟨hbox, ?_⟩
    have hfac : t * (lam.1 * bbEval Q₁ a₁ b₁ c₁ p + lam.2 * bbEval Q₂ a₂ b₂ c₂ p) = 0 := by
      linarith
    exact (mul_eq_zero.mp hfac).resolve_left ht
  · rintro ⟨hbox, heq⟩
    refine ⟨hbox, ?_⟩
    calc
      t * lam.1 * bbEval Q₁ a₁ b₁ c₁ p + t * lam.2 * bbEval Q₂ a₂ b₂ c₂ p
          = t * (lam.1 * bbEval Q₁ a₁ b₁ c₁ p + lam.2 * bbEval Q₂ a₂ b₂ c₂ p) := by ring
      _ = 0 := by rw [heq, mul_zero]

/-- The zero aggregation weight $(0, 0)$ yields the entire unit box. -/
theorem aggSet_zero_zero {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) :
    aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ (0, 0) = unitBox n₁ n₂ := by
  ext p
  simp

/-! ### Finite convex-combination helper lemmas -/

/-- A 2-point convex combination of points in `S` belongs to `convexHull ℝ S`. -/
theorem mem_convexHull_two {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {x₁ x₂ : E} {w₁ w₂ : ℝ} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hsum : w₁ + w₂ = 1) :
    w₁ • x₁ + w₂ • x₂ ∈ convexHull ℝ S :=
  convex_convexHull ℝ S (subset_convexHull ℝ S h₁) (subset_convexHull ℝ S h₂) hw₁ hw₂ hsum

/-- A 3-point convex combination of points in `S` belongs to `convexHull ℝ S`. -/
theorem mem_convexHull_three {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {x₁ x₂ x₃ : E} {w₁ w₂ w₃ : ℝ} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (h₃ : x₃ ∈ S)
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    w₁ • x₁ + w₂ • x₂ + w₃ • x₃ ∈ convexHull ℝ S := by
  have hmem :
      (Finset.univ : Finset (Fin 3)).centerMass ![w₁, w₂, w₃] ![x₁, x₂, x₃] ∈
        convexHull ℝ S :=
    Finset.centerMass_mem_convexHull _
      (fun i _ ↦ by fin_cases i <;> assumption)
      (by simp [Fin.sum_univ_three, hsum])
      (fun i _ ↦ by fin_cases i <;> assumption)
  have heq :
      (Finset.univ : Finset (Fin 3)).centerMass ![w₁, w₂, w₃] ![x₁, x₂, x₃] =
        w₁ • x₁ + w₂ • x₂ + w₃ • x₃ := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp [Fin.sum_univ_three, hsum])]
    simp [Fin.sum_univ_three, add_assoc]
  rwa [heq] at hmem

/-- A 4-point convex combination of points in `S` belongs to `convexHull ℝ S`. -/
theorem mem_convexHull_four {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    {x₁ x₂ x₃ x₄ : E} {w₁ w₂ w₃ w₄ : ℝ} (h₁ : x₁ ∈ S) (h₂ : x₂ ∈ S) (h₃ : x₃ ∈ S)
    (h₄ : x₄ ∈ S) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (hsum : w₁ + w₂ + w₃ + w₄ = 1) :
    w₁ • x₁ + w₂ • x₂ + w₃ • x₃ + w₄ • x₄ ∈ convexHull ℝ S := by
  have hmem :
      (Finset.univ : Finset (Fin 4)).centerMass ![w₁, w₂, w₃, w₄] ![x₁, x₂, x₃, x₄] ∈
        convexHull ℝ S :=
    Finset.centerMass_mem_convexHull _
      (fun i _ ↦ by fin_cases i <;> assumption)
      (by simp [Fin.sum_univ_four, hsum])
      (fun i _ ↦ by fin_cases i <;> assumption)
  have heq :
      (Finset.univ : Finset (Fin 4)).centerMass ![w₁, w₂, w₃, w₄] ![x₁, x₂, x₃, x₄] =
        w₁ • x₁ + w₂ • x₂ + w₃ • x₃ + w₄ • x₄ := by
    rw [Finset.centerMass_eq_of_sum_1 _ _ (by simp [Fin.sum_univ_four, hsum])]
    simp [Fin.sum_univ_four, add_assoc]
  rwa [heq] at hmem

/-! ### Coordinate swap and zero-padding dimension lifting -/

private theorem dotProduct_transpose_mulVec {n₁ n₂ : ℕ} (Q : Matrix (Fin n₁) (Fin n₂) ℝ)
    (x : Fin n₁ → ℝ) (y : Fin n₂ → ℝ) :
    dotProduct y (Q.transpose.mulVec x) = dotProduct x (Q.mulVec y) := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]

/-- Swapping $x$ and $y$ corresponds to transposing $Q$ and swapping $a$ and $b$. -/
theorem bbEval_transpose {n₁ n₂ : ℕ} (Q : Matrix (Fin n₁) (Fin n₂) ℝ) (a : Fin n₁ → ℝ)
    (b : Fin n₂ → ℝ) (c : ℝ) (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    bbEval Q.transpose b a c p.swap = bbEval Q a b c p := by
  simp only [bbEval_apply, Prod.fst_swap, Prod.snd_swap, dotProduct_transpose_mulVec]
  ring

/-- Swapping coordinates maps `bbSet` to the transposed instance. -/
theorem bbSet_transpose_eq {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) :
    bbSet Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂ =
      (LinearEquiv.prodComm ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)).toLinearMap ''
        bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ := by
  ext q
  constructor
  · intro hq
    refine ⟨q.swap, ?_, by ext <;> rfl⟩
    refine ⟨⟨hq.1.2, hq.1.1⟩, ?_, ?_⟩
    · have h1 := bbEval_transpose Q₁ a₁ b₁ c₁ q.swap
      simp only [Prod.swap_swap] at h1
      rw [← h1]
      exact hq.2.1
    · have h2 := bbEval_transpose Q₂ a₂ b₂ c₂ q.swap
      simp only [Prod.swap_swap] at h2
      rw [← h2]
      exact hq.2.2
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_, ?_⟩
    · change bbEval Q₁.transpose b₁ a₁ c₁ p.swap = 0
      rw [bbEval_transpose]
      exact hp.2.1
    · change bbEval Q₂.transpose b₂ a₂ c₂ p.swap = 0
      rw [bbEval_transpose]
      exact hp.2.2

/-- Swapping coordinates maps `aggSet` to the transposed instance. -/
theorem aggSet_transpose_eq {n₁ n₂ : ℕ} (Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ)
    (a₁ a₂ : Fin n₁ → ℝ) (b₁ b₂ : Fin n₂ → ℝ) (c₁ c₂ : ℝ) (lam : ℝ × ℝ) :
    aggSet Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂ lam =
      (LinearEquiv.prodComm ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)).toLinearMap ''
        aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam := by
  ext q
  constructor
  · intro hq
    refine ⟨q.swap, ?_, by ext <;> rfl⟩
    refine ⟨⟨hq.1.2, hq.1.1⟩, ?_⟩
    have h1 := bbEval_transpose Q₁ a₁ b₁ c₁ q.swap
    have h2 := bbEval_transpose Q₂ a₂ b₂ c₂ q.swap
    simp only [Prod.swap_swap] at h1 h2
    rw [← h1, ← h2]
    exact hq.2
  · rintro ⟨p, hp, rfl⟩
    refine ⟨⟨hp.1.2, hp.1.1⟩, ?_⟩
    change lam.1 * bbEval Q₁.transpose b₁ a₁ c₁ p.swap +
      lam.2 * bbEval Q₂.transpose b₂ a₂ c₂ p.swap = 0
    rw [bbEval_transpose, bbEval_transpose]
    exact hp.2

/-- Coordinate swap preserves constraint independence. -/
theorem constraintsIndependent_transpose {n₁ n₂ : ℕ} {Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ}
    {a₁ a₂ : Fin n₁ → ℝ} {b₁ b₂ : Fin n₂ → ℝ} {c₁ c₂ : ℝ}
    (h : ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) :
    ConstraintsIndependent Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, hlam⟩
    exact h.1 ⟨lam, fun p ↦ by
      have hp := hlam p.swap
      rwa [bbEval_transpose, bbEval_transpose] at hp⟩
  · rintro ⟨lam, hlam⟩
    exact h.2 ⟨lam, fun p ↦ by
      have hp := hlam p.swap
      rwa [bbEval_transpose, bbEval_transpose] at hp⟩

/-- Zero-pad a matrix from `(Fin m₁) × (Fin m₂)` to `(Fin n₁) × (Fin n₂)`. -/
def padMatrix {m₁ m₂ n₁ n₂ : ℕ} (Q : Matrix (Fin m₁) (Fin m₂) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.of fun i j ↦
    if h1 : i.1 < m₁ then
      if h2 : j.1 < m₂ then Q ⟨i.1, h1⟩ ⟨j.1, h2⟩ else 0
    else 0

theorem padMatrix_def {m₁ m₂ n₁ n₂ : ℕ} (Q : Matrix (Fin m₁) (Fin m₂) ℝ) :
    padMatrix (n₁ := n₁) (n₂ := n₂) Q = Matrix.of (fun i j ↦
      if h1 : i.1 < m₁ then
        if h2 : j.1 < m₂ then Q ⟨i.1, h1⟩ ⟨j.1, h2⟩ else 0
      else 0) := by
  rfl

@[simp]
theorem padMatrix_apply {m₁ m₂ n₁ n₂ : ℕ} (Q : Matrix (Fin m₁) (Fin m₂) ℝ)
    (i : Fin n₁) (j : Fin n₂) :
    padMatrix Q i j =
      if h1 : i.1 < m₁ then
        if h2 : j.1 < m₂ then Q ⟨i.1, h1⟩ ⟨j.1, h2⟩ else 0
      else 0 := by
  rfl

/-- Zero-pad a vector from `Fin m → ℝ` to `Fin n → ℝ`. -/
def padVec {m n : ℕ} (v : Fin m → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : i.1 < m then v ⟨i.1, h⟩ else 0

theorem padVec_def {m n : ℕ} (v : Fin m → ℝ) :
    padVec (n := n) v = fun i ↦ if h : i.1 < m then v ⟨i.1, h⟩ else 0 := by
  rfl

@[simp]
theorem padVec_apply {m n : ℕ} (v : Fin m → ℝ) (i : Fin n) :
    padVec v i = if h : i.1 < m then v ⟨i.1, h⟩ else 0 := by
  rfl

private def restrictLin {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂) :
    ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) →ₗ[ℝ] ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) where
  toFun p := (fun i ↦ p.1 (Fin.castLE h₁ i), fun j ↦ p.2 (Fin.castLE h₂ j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def padLin {m₁ m₂ n₁ n₂ : ℕ} :
    ((Fin m₁ → ℝ) × (Fin m₂ → ℝ)) →ₗ[ℝ] ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) where
  toFun p := (padVec p.1, padVec p.2)
  map_add' p q := by
    ext i <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, padVec_apply] <;> split_ifs <;>
      simp
  map_smul' r p := by
    ext i <;> simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply, padVec_apply] <;> split_ifs <;> simp

private theorem restrictLin_padLin {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    (p : (Fin m₁ → ℝ) × (Fin m₂ → ℝ)) :
    restrictLin h₁ h₂ (padLin (n₁ := n₁) (n₂ := n₂) p) = p := by
  ext i <;> simp [restrictLin, padLin]

private theorem dotProduct_padVec {m n : ℕ} (h : m ≤ n) (v : Fin m → ℝ) (x : Fin n → ℝ) :
    dotProduct (padVec v) x = dotProduct v (fun i ↦ x (Fin.castLE h i)) := by
  classical
  simp only [dotProduct, padVec_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < m)]
  have hzero :
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.1 < m),
        (if h' : i.1 < m then v ⟨i.1, h'⟩ else 0) * x i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp [hi]
  rw [hzero, add_zero]
  refine Finset.sum_bij
    (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < m)) ↦
      (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro i₁ _ i₂ _ heq
    exact Fin.ext (congrArg (Fin.val : Fin m → ℕ) heq)
  · intro j _
    refine ⟨Fin.castLE h j, ?_, ?_⟩
    · simp [j.isLt]
    · ext; rfl
  · intro i hi
    have hlt : i.1 < m := (Finset.mem_filter.mp hi).2
    simp only [hlt, ↓reduceDIte]
    rfl

private theorem bbEval_pad {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    (Q : Matrix (Fin m₁) (Fin m₂) ℝ) (a : Fin m₁ → ℝ) (b : Fin m₂ → ℝ) (c : ℝ)
    (p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :
    bbEval (padMatrix Q) (padVec a) (padVec b) c p =
      bbEval Q a b c (restrictLin h₁ h₂ p) := by
  classical
  simp only [bbEval_apply, restrictLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [dotProduct_padVec h₁ a p.1, dotProduct_padVec h₂ b p.2]
  congr 3
  have hmul :
      ∀ i : Fin n₁,
        (padMatrix Q).mulVec p.2 i =
          padVec (Q.mulVec (fun j ↦ p.2 (Fin.castLE h₂ j))) i := by
    intro i
    simp only [Matrix.mulVec, padVec_apply]
    by_cases hi : i.1 < m₁
    · simp only [hi, ↓reduceDIte]
      have hrow :
          (fun j : Fin n₂ ↦ padMatrix Q i j) = padVec (fun j : Fin m₂ ↦ Q ⟨i.1, hi⟩ j) := by
        ext j
        simp [hi]
      change dotProduct (fun j ↦ padMatrix Q i j) p.2 =
        dotProduct (fun j ↦ Q ⟨i.1, hi⟩ j) (fun j ↦ p.2 (Fin.castLE h₂ j))
      rw [hrow, dotProduct_padVec h₂]
    · simp only [hi, ↓reduceDIte]
      apply Finset.sum_eq_zero
      intro j _
      simp [hi]
  have hfun : (padMatrix Q).mulVec p.2 = padVec (Q.mulVec (fun j ↦ p.2 (Fin.castLE h₂ j))) :=
    funext hmul
  rw [hfun, dotProduct_comm, dotProduct_padVec h₁, dotProduct_comm]

private theorem mem_unitBox_padLin {m₁ m₂ n₁ n₂ : ℕ} {p : (Fin m₁ → ℝ) × (Fin m₂ → ℝ)}
    (hp : p ∈ unitBox m₁ m₂) :
    padLin (n₁ := n₁) (n₂ := n₂) p ∈ unitBox n₁ n₂ := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [padLin, LinearMap.coe_mk, AddHom.coe_mk, padVec_apply]
    split_ifs with hi
    · exact hp.1 ⟨i.1, hi⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · simp only [padLin, LinearMap.coe_mk, AddHom.coe_mk, padVec_apply]
    split_ifs with hj
    · exact hp.2 ⟨j.1, hj⟩
    · exact ⟨le_rfl, zero_le_one⟩

private theorem mem_unitBox_restrictLin {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    {p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ)} (hp : p ∈ unitBox n₁ n₂) :
    restrictLin h₁ h₂ p ∈ unitBox m₁ m₂ :=
  ⟨fun i ↦ hp.1 (Fin.castLE h₁ i), fun j ↦ hp.2 (Fin.castLE h₂ j)⟩

private theorem convexHull_preimage_restrict {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    {S : Set ((Fin m₁ → ℝ) × (Fin m₂ → ℝ))} (hS : S ⊆ unitBox m₁ m₂) :
    convexHull ℝ {p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) | p ∈ unitBox n₁ n₂ ∧ restrictLin h₁ h₂ p ∈ S} =
      {p | p ∈ unitBox n₁ n₂ ∧ restrictLin h₁ h₂ p ∈ convexHull ℝ S} := by
  set S' : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)) :=
    {p | p ∈ unitBox n₁ n₂ ∧ restrictLin h₁ h₂ p ∈ S}
  apply Set.Subset.antisymm
  · refine convexHull_min (fun p hp ↦ ⟨hp.1, subset_convexHull ℝ S hp.2⟩) ?_
    change Convex ℝ (unitBox n₁ n₂ ∩ (restrictLin h₁ h₂) ⁻¹' convexHull ℝ S)
    exact (convex_unitBox n₁ n₂).inter
      ((convex_convexHull ℝ S).linear_preimage (restrictLin h₁ h₂))
  · intro p ⟨hpbox, hpconv⟩
    rw [convexHull_eq] at hpconv
    rcases hpconv with ⟨ι, t, w, z, hw_nn, hw_sum, hz_mem, hcenter⟩
    let z' : ι → (Fin n₁ → ℝ) × (Fin n₂ → ℝ) := fun k ↦
      (fun i ↦ if hi : i.1 < m₁ then (z k).1 ⟨i.1, hi⟩ else p.1 i,
       fun j ↦ if hj : j.1 < m₂ then (z k).2 ⟨j.1, hj⟩ else p.2 j)
    have hz'_mem : ∀ k ∈ t, z' k ∈ S' := by
      intro k hk
      have hzk_box := hS (hz_mem k hk)
      refine ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · dsimp [z']; split_ifs with hi
        · exact hzk_box.1 ⟨i.1, hi⟩
        · exact hpbox.1 i
      · dsimp [z']; split_ifs with hj
        · exact hzk_box.2 ⟨j.1, hj⟩
        · exact hpbox.2 j
      · have hres : restrictLin h₁ h₂ (z' k) = z k := by
          ext i <;> simp [restrictLin, z']
        rw [hres]
        exact hz_mem k hk
    have hcenter' : t.centerMass w z' = p := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw_sum] at hcenter
      refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
      · simp only [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, z']
        split_ifs with hi
        · have hci := congrArg (fun q ↦ q.1 ⟨i.1, hi⟩) hcenter
          simpa [Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
            restrictLin] using hci
        · rw [← Finset.sum_mul, hw_sum, one_mul]
      · simp only [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, z']
        split_ifs with hj
        · have hcj := congrArg (fun q ↦ q.2 ⟨j.1, hj⟩) hcenter
          simpa [Prod.snd_sum, Finset.sum_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            restrictLin] using hcj
        · rw [← Finset.sum_mul, hw_sum, one_mul]
    rw [← hcenter']
    exact Finset.centerMass_mem_convexHull t hw_nn (by linarith) hz'_mem

private theorem bbSet_pad_eq {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    (Q₁ Q₂ : Matrix (Fin m₁) (Fin m₂) ℝ) (a₁ a₂ : Fin m₁ → ℝ)
    (b₁ b₂ : Fin m₂ → ℝ) (c₁ c₂ : ℝ) :
    bbSet (padMatrix (n₁ := n₁) (n₂ := n₂) Q₁) (padMatrix Q₂)
      (padVec a₁) (padVec a₂) (padVec b₁) (padVec b₂) c₁ c₂ =
    {p | p ∈ unitBox n₁ n₂ ∧ restrictLin h₁ h₂ p ∈ bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂} := by
  ext p
  simp only [mem_bbSet_iff, Set.mem_ofPred_eq, bbEval_pad h₁ h₂]
  exact ⟨fun ⟨hp, h1, h2⟩ ↦ ⟨hp, mem_unitBox_restrictLin h₁ h₂ hp, h1, h2⟩,
    fun ⟨hp, _, h1, h2⟩ ↦ ⟨hp, h1, h2⟩⟩

private theorem aggSet_pad_eq {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    (Q₁ Q₂ : Matrix (Fin m₁) (Fin m₂) ℝ) (a₁ a₂ : Fin m₁ → ℝ)
    (b₁ b₂ : Fin m₂ → ℝ) (c₁ c₂ : ℝ) (lam : ℝ × ℝ) :
    aggSet (padMatrix (n₁ := n₁) (n₂ := n₂) Q₁) (padMatrix Q₂)
      (padVec a₁) (padVec a₂) (padVec b₁) (padVec b₂) c₁ c₂ lam =
    {p | p ∈ unitBox n₁ n₂ ∧ restrictLin h₁ h₂ p ∈ aggSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam} := by
  ext p
  simp only [mem_aggSet_iff, Set.mem_ofPred_eq, bbEval_pad h₁ h₂]
  exact ⟨fun ⟨hp, h1⟩ ↦ ⟨hp, mem_unitBox_restrictLin h₁ h₂ hp, h1⟩,
    fun ⟨hp, _, h1⟩ ↦ ⟨hp, h1⟩⟩

/-- Zero-padding preserves `Nonempty` of `bbSet`. -/
theorem pad_bbSet_nonempty {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    {Q₁ Q₂ : Matrix (Fin m₁) (Fin m₂) ℝ} {a₁ a₂ : Fin m₁ → ℝ}
    {b₁ b₂ : Fin m₂ → ℝ} {c₁ c₂ : ℝ}
    (hne : (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂).Nonempty) :
    (bbSet (padMatrix (n₁ := n₁) (n₂ := n₂) Q₁) (padMatrix Q₂) (padVec a₁) (padVec a₂)
      (padVec b₁) (padVec b₂) c₁ c₂).Nonempty := by
  rcases hne with ⟨p, hp⟩
  refine ⟨padLin p, mem_unitBox_padLin hp.1, ?_, ?_⟩
  · rw [bbEval_pad h₁ h₂, restrictLin_padLin]; exact hp.2.1
  · rw [bbEval_pad h₁ h₂, restrictLin_padLin]; exact hp.2.2

/-- Zero-padding preserves constraint independence. -/
theorem pad_constraintsIndependent {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    {Q₁ Q₂ : Matrix (Fin m₁) (Fin m₂) ℝ} {a₁ a₂ : Fin m₁ → ℝ}
    {b₁ b₂ : Fin m₂ → ℝ} {c₁ c₂ : ℝ}
    (hind : ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) :
    ConstraintsIndependent (padMatrix (n₁ := n₁) (n₂ := n₂) Q₁) (padMatrix Q₂)
      (padVec a₁) (padVec a₂) (padVec b₁) (padVec b₂) c₁ c₂ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨lam, hlam⟩
    exact hind.1 ⟨lam, fun p ↦ by
      have hp := hlam (padLin p)
      rwa [bbEval_pad h₁ h₂, bbEval_pad h₁ h₂, restrictLin_padLin] at hp⟩
  · rintro ⟨lam, hlam⟩
    exact hind.2 ⟨lam, fun p ↦ by
      have hp := hlam (padLin p)
      rwa [bbEval_pad h₁ h₂, bbEval_pad h₁ h₂, restrictLin_padLin] at hp⟩

/-- Zero-padding preserves equality between $\mathrm{conv}(S)$ and the aggregation closure over a
nonempty weight set $T$. -/
theorem pad_convexHull_eq_aggClosure {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    {Q₁ Q₂ : Matrix (Fin m₁) (Fin m₂) ℝ} {a₁ a₂ : Fin m₁ → ℝ}
    {b₁ b₂ : Fin m₂ → ℝ} {c₁ c₂ : ℝ} {T : Set (ℝ × ℝ)} (hT : T.Nonempty)
    (heq : convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) =
      aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T) :
    convexHull ℝ (bbSet (padMatrix (n₁ := n₁) (n₂ := n₂) Q₁) (padMatrix Q₂)
      (padVec a₁) (padVec a₂) (padVec b₁) (padVec b₂) c₁ c₂) =
      aggClosure (padMatrix Q₁) (padMatrix Q₂) (padVec a₁) (padVec a₂)
        (padVec b₁) (padVec b₂) c₁ c₂ T := by
  apply Set.Subset.antisymm (convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ _)
  intro p hp
  rw [bbSet_pad_eq h₁ h₂,
    convexHull_preimage_restrict h₁ h₂ (bbSet_subset_unitBox Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂)]
  rw [mem_aggClosure_iff] at hp
  rcases hT with ⟨lam₀, hlam₀⟩
  have hpbox : p ∈ unitBox n₁ n₂ :=
    convexHull_aggSet_subset_unitBox _ _ _ _ _ _ _ _ lam₀ (hp lam₀ hlam₀)
  refine ⟨hpbox, ?_⟩
  rw [heq, mem_aggClosure_iff]
  intro lam hlam
  have hplam := hp lam hlam
  rw [aggSet_pad_eq h₁ h₂,
    convexHull_preimage_restrict h₁ h₂ (aggSet_subset_unitBox Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam)]
    at hplam
  exact hplam.2

/-- Zero-padding preserves strict inclusion $\mathrm{conv}(S) \subsetneq \mathrm{aggClosure}(T)$. -/
theorem pad_convexHull_ssubset_aggClosure {m₁ m₂ n₁ n₂ : ℕ} (h₁ : m₁ ≤ n₁) (h₂ : m₂ ≤ n₂)
    {Q₁ Q₂ : Matrix (Fin m₁) (Fin m₂) ℝ} {a₁ a₂ : Fin m₁ → ℝ}
    {b₁ b₂ : Fin m₂ → ℝ} {c₁ c₂ : ℝ} {T : Set (ℝ × ℝ)}
    (hss : convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) ⊂
      aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T) :
    convexHull ℝ (bbSet (padMatrix (n₁ := n₁) (n₂ := n₂) Q₁) (padMatrix Q₂)
      (padVec a₁) (padVec a₂) (padVec b₁) (padVec b₂) c₁ c₂) ⊂
      aggClosure (padMatrix Q₁) (padMatrix Q₂) (padVec a₁) (padVec a₂)
        (padVec b₁) (padVec b₂) c₁ c₂ T := by
  refine ⟨convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ _, ?_⟩
  rcases Set.exists_of_ssubset hss with ⟨q, hq_agg, hq_not⟩
  intro hsub
  have hqbox : q ∈ unitBox m₁ m₂ ∨ T = ∅ := by
    by_cases hT : T.Nonempty
    · rcases hT with ⟨lam₀, hlam₀⟩
      rw [mem_aggClosure_iff] at hq_agg
      exact Or.inl (convexHull_aggSet_subset_unitBox _ _ _ _ _ _ _ _ lam₀ (hq_agg lam₀ hlam₀))
    · exact Or.inr (Set.not_nonempty_iff_eq_empty.mp hT)
  rcases hqbox with hqbox | rfl
  · have hpad_mem :
        padLin (n₁ := n₁) (n₂ := n₂) q ∈
          aggClosure (padMatrix Q₁) (padMatrix Q₂) (padVec a₁) (padVec a₂)
            (padVec b₁) (padVec b₂) c₁ c₂ T := by
      rw [mem_aggClosure_iff] at hq_agg ⊢
      intro lam hlam
      rw [aggSet_pad_eq h₁ h₂,
        convexHull_preimage_restrict h₁ h₂ (aggSet_subset_unitBox Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ lam)]
      exact ⟨mem_unitBox_padLin hqbox, by rw [restrictLin_padLin]; exact hq_agg lam hlam⟩
    have hpad_conv := hsub hpad_mem
    rw [bbSet_pad_eq h₁ h₂,
      convexHull_preimage_restrict h₁ h₂ (bbSet_subset_unitBox Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂)]
      at hpad_conv
    have hq_conv := hpad_conv.2
    rw [restrictLin_padLin] at hq_conv
    exact hq_not hq_conv
  · have hq'_mem :
        padLin (n₁ := n₁) (n₂ := n₂) q ∈
          aggClosure (padMatrix Q₁) (padMatrix Q₂) (padVec a₁) (padVec a₂)
            (padVec b₁) (padVec b₂) c₁ c₂ ∅ := by
      simp
    have hq'_conv := hsub hq'_mem
    rw [bbSet_pad_eq h₁ h₂,
      convexHull_preimage_restrict h₁ h₂ (bbSet_subset_unitBox Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂)]
      at hq'_conv
    have hq_conv := hq'_conv.2
    rw [restrictLin_padLin] at hq_conv
    exact hq_not hq_conv

/-- Coordinate swap preserves equality between $\mathrm{conv}(S)$ and the aggregation closure. -/
theorem transpose_convexHull_eq_aggClosure {n₁ n₂ : ℕ}
    {Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ} {a₁ a₂ : Fin n₁ → ℝ}
    {b₁ b₂ : Fin n₂ → ℝ} {c₁ c₂ : ℝ} {T : Set (ℝ × ℝ)}
    (heq : convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) =
      aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T) :
    convexHull ℝ (bbSet Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂) =
      aggClosure Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂ T := by
  let e := LinearEquiv.prodComm ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)
  rw [bbSet_transpose_eq, ← LinearMap.image_convexHull e.toLinearMap, heq]
  ext q
  simp only [Set.mem_image, mem_aggClosure_iff]
  constructor
  · rintro ⟨p, hp, rfl⟩ lam hlam
    rw [aggSet_transpose_eq, ← LinearMap.image_convexHull e.toLinearMap]
    exact ⟨p, hp lam hlam, rfl⟩
  · intro hq
    refine ⟨e.symm q, fun lam hlam ↦ ?_, e.apply_symm_apply q⟩
    have hqlam := hq lam hlam
    rw [aggSet_transpose_eq, ← LinearMap.image_convexHull e.toLinearMap] at hqlam
    rcases hqlam with ⟨p, hp, hpq⟩
    have : p = e.symm q := by
      rw [← hpq]
      exact (e.symm_apply_apply p).symm
    rwa [← this]

/-- Coordinate swap preserves strict inclusion
$\mathrm{conv}(S) \subsetneq \mathrm{aggClosure}(T)$. -/
theorem transpose_convexHull_ssubset_aggClosure {n₁ n₂ : ℕ}
    {Q₁ Q₂ : Matrix (Fin n₁) (Fin n₂) ℝ} {a₁ a₂ : Fin n₁ → ℝ}
    {b₁ b₂ : Fin n₂ → ℝ} {c₁ c₂ : ℝ} {T : Set (ℝ × ℝ)}
    (hss : convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) ⊂
      aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T) :
    convexHull ℝ (bbSet Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂) ⊂
      aggClosure Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂ T := by
  let e := LinearEquiv.prodComm ℝ (Fin n₁ → ℝ) (Fin n₂ → ℝ)
  refine ⟨convexHull_bbSet_subset_aggClosure _ _ _ _ _ _ _ _ _, ?_⟩
  rcases Set.exists_of_ssubset hss with ⟨p, hp_agg, hp_not⟩
  intro hsub
  have he_agg :
      e.toLinearMap p ∈ aggClosure Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂ T := by
    rw [mem_aggClosure_iff] at hp_agg ⊢
    intro lam hlam
    rw [aggSet_transpose_eq, ← LinearMap.image_convexHull e.toLinearMap]
    exact ⟨p, hp_agg lam hlam, rfl⟩
  have he_conv := hsub he_agg
  rw [bbSet_transpose_eq, ← LinearMap.image_convexHull e.toLinearMap] at he_conv
  rcases he_conv with ⟨p', hp', hpp'⟩
  have : p' = p := e.injective hpp'
  rw [this] at hp'
  exact hp_not hp'

/-- Lift a $(1, 2)$ infinite-aggregation-needed witness to arbitrary positive dimensions
$(n_1, n_2)$ with $n_1 + n_2 \ge 3$. -/
theorem lift_one_two_infinite_agg {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn : 3 ≤ n₁ + n₂)
    {Q₁ Q₂ : Matrix (Fin 1) (Fin 2) ℝ} {a₁ a₂ : Fin 1 → ℝ}
    {b₁ b₂ : Fin 2 → ℝ} {c₁ c₂ : ℝ}
    (hne : (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂).Nonempty)
    (hind : ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂)
    (heq : convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) =
      aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ Set.univ)
    (hfin : ∀ T : Set (ℝ × ℝ), T.Finite →
      convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) ⊂
        aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ T) :
    ∃ (Q₁' Q₂' : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁' a₂' : Fin n₁ → ℝ)
      (b₁' b₂' : Fin n₂ → ℝ) (c₁' c₂' : ℝ),
      (bbSet Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂').Nonempty ∧
      ConstraintsIndependent Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂' ∧
      convexHull ℝ (bbSet Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂') =
        aggClosure Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂' Set.univ ∧
      ∀ T : Set (ℝ × ℝ), T.Finite →
        convexHull ℝ (bbSet Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂') ⊂
          aggClosure Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂' T := by
  by_cases h2 : 2 ≤ n₂
  · refine ⟨padMatrix Q₁, padMatrix Q₂, padVec a₁, padVec a₂, padVec b₁, padVec b₂, c₁, c₂,
      pad_bbSet_nonempty hn₁ h2 hne, pad_constraintsIndependent hn₁ h2 hind,
      pad_convexHull_eq_aggClosure hn₁ h2 Set.univ_nonempty heq,
      fun T hT ↦ pad_convexHull_ssubset_aggClosure hn₁ h2 (hfin T hT)⟩
  · have h1 : 2 ≤ n₁ := by omega
    have hneT : (bbSet Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂).Nonempty := by
      rw [bbSet_transpose_eq]
      exact hne.image _
    refine ⟨padMatrix Q₁.transpose, padMatrix Q₂.transpose, padVec b₁, padVec b₂,
      padVec a₁, padVec a₂, c₁, c₂,
      pad_bbSet_nonempty h1 hn₂ hneT,
      pad_constraintsIndependent h1 hn₂ (constraintsIndependent_transpose hind),
      pad_convexHull_eq_aggClosure h1 hn₂ Set.univ_nonempty
        (transpose_convexHull_eq_aggClosure heq),
      fun T hT ↦ pad_convexHull_ssubset_aggClosure h1 hn₂
        (transpose_convexHull_ssubset_aggClosure (hfin T hT))⟩

/-- Lift a $(1, 2)$ aggregation-failure witness to arbitrary positive dimensions
$(n_1, n_2)$ with $n_1 + n_2 \ge 3$. -/
theorem lift_one_two_agg_failure {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hn : 3 ≤ n₁ + n₂)
    {Q₁ Q₂ : Matrix (Fin 1) (Fin 2) ℝ} {a₁ a₂ : Fin 1 → ℝ}
    {b₁ b₂ : Fin 2 → ℝ} {c₁ c₂ : ℝ}
    (hne : (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂).Nonempty)
    (hind : ConstraintsIndependent Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂)
    (hss : convexHull ℝ (bbSet Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂) ⊂
      aggClosure Q₁ Q₂ a₁ a₂ b₁ b₂ c₁ c₂ Set.univ) :
    ∃ (Q₁' Q₂' : Matrix (Fin n₁) (Fin n₂) ℝ) (a₁' a₂' : Fin n₁ → ℝ)
      (b₁' b₂' : Fin n₂ → ℝ) (c₁' c₂' : ℝ),
      (bbSet Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂').Nonempty ∧
      ConstraintsIndependent Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂' ∧
      convexHull ℝ (bbSet Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂') ⊂
        aggClosure Q₁' Q₂' a₁' a₂' b₁' b₂' c₁' c₂' Set.univ := by
  by_cases h2 : 2 ≤ n₂
  · refine ⟨padMatrix Q₁, padMatrix Q₂, padVec a₁, padVec a₂, padVec b₁, padVec b₂, c₁, c₂,
      pad_bbSet_nonempty hn₁ h2 hne, pad_constraintsIndependent hn₁ h2 hind,
      pad_convexHull_ssubset_aggClosure hn₁ h2 hss⟩
  · have h1 : 2 ≤ n₁ := by omega
    have hneT : (bbSet Q₁.transpose Q₂.transpose b₁ b₂ a₁ a₂ c₁ c₂).Nonempty := by
      rw [bbSet_transpose_eq]
      exact hne.image _
    refine ⟨padMatrix Q₁.transpose, padMatrix Q₂.transpose, padVec b₁, padVec b₂,
      padVec a₁, padVec a₂, c₁, c₂,
      pad_bbSet_nonempty h1 hn₂ hneT,
      pad_constraintsIndependent h1 hn₂ (constraintsIndependent_transpose hind),
      pad_convexHull_ssubset_aggClosure h1 hn₂
        (transpose_convexHull_ssubset_aggClosure hss)⟩

end

end Papers.arxiv_2410_14163
