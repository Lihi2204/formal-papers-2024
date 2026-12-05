module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Jan
Pablo Burgard, Maria Eduarda Pinheiro, Martin Schmidt, "Mixed-Integer Linear Optimization for
Semi-Supervised Optimal Classification Trees", arXiv:2401.09848, https://arxiv.org/abs/2401.09848.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2401.09848/README.md. -/

public import PaperLib.Computability.DecisionTree.BreadthFirstIndexing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2401_09848.Defs

/-!
# Semi-Supervised Optimal Classification Trees: Tree Indexing, Branch/Leaf Errors, and Problem (P1)

Formalizes Section 2 (`preliminary-concepts.tex`, `\label{sec:chapter-1}`) of Jan Pablo Burgard,
Maria Eduarda Pinheiro, and Martin Schmidt, *Mixed-Integer Linear Optimization for Semi-Supervised
Optimal Classification Trees* (`arXiv:2401.09848`):

- 1-based complete binary tree indexing of depth $D \in \mathbb{N}$: branch nodes
  $\mathcal{T}_B = \{1, \dots, 2^D - 1\}$ (`branchNodes1`), leaf nodes
  $\mathcal{T}_L = \{2^D, \dots, 2^{D+1} - 1\}$ (`leafNodes1`), parity-partitioned class leaves
  $\mathcal{T}_L^{\mathcal{A}}$ (even) and $\mathcal{T}_L^{\mathcal{B}}$ (odd) (`classLeafNodes`),
  explicit bridge to `BinaryDecisionTree.branchNodes` and `BinaryDecisionTree.leafNodes`, and
  root-to-leaf ancestor sets $\mathcal{N}_L(t)$ (`leftAncestors`) and $\mathcal{N}_R(t)$
  (`rightAncestors`) with full cardinality, disjointness, and $D = 2$ Figure 1 verifications.
- Hyperplane margin evaluation $(\omega^b)^\top x - \gamma_b$ on `EuclideanSpace ℝ (Fin p)`
  (`margin`), margin classification predicates `\eqref{eq:classifyA}` (`IsCorrectlyClassified`)
  and `\eqref{eq:classifyXasA}` (`IsClassifiedAsA`), branch errors $(y_b^R)_i, (y_b^L)_i$
  (`branchErrorR`, `branchErrorL`), leaf error $\mathrm{LE}(x^i, t)$ (`leafError`,
  `leafErrorOfVars`), the exact characterization $\mathrm{LE}(x^i, t) = 0$ iff all path margin
  inequalities hold (`leafError_eq_zero_iff`), and unique leaf routing whenever all branch margins
  satisfy $|(\omega^b)^\top x - \gamma_b| \ge 1$ (`existsUnique_satisfiesLeafPath`).
- Exact routing indicator $\psi(x, t)$ (`leafIndicator`, `\eqref{psi}`) and the discontinuous
  semi-supervised optimization problem `(P1)` (`\label{eq:minimumerror}`: `IsP1Feasible`,
  `p1Objective`, `IsP1Optimal`).

## Main declarations

- `Papers.arxiv_2401_09848.branchNodes1`, `Papers.arxiv_2401_09848.leafNodes1`,
  `Papers.arxiv_2401_09848.classLeafNodes`, `Papers.arxiv_2401_09848.leftAncestors`,
  `Papers.arxiv_2401_09848.rightAncestors`.
- `Papers.arxiv_2401_09848.card_leftAncestors_add_rightAncestors`,
  `Papers.arxiv_2401_09848.disjoint_leftAncestors_rightAncestors`,
  `Papers.arxiv_2401_09848.leftAncestors_depth2`, `Papers.arxiv_2401_09848.rightAncestors_depth2`.
- `Papers.arxiv_2401_09848.margin`, `Papers.arxiv_2401_09848.branchErrorR`,
  `Papers.arxiv_2401_09848.branchErrorL`, `Papers.arxiv_2401_09848.leafError`,
  `Papers.arxiv_2401_09848.leafErrorOfVars`, `Papers.arxiv_2401_09848.leafError_eq_zero_iff`,
  `Papers.arxiv_2401_09848.isCorrectlyClassified_iff_exists_leafError_eq_zero`,
  `Papers.arxiv_2401_09848.isCorrectlyClassified_iff_min_leafError_eq_zero`,
  `Papers.arxiv_2401_09848.existsUnique_satisfiesLeafPath`.
- `Papers.arxiv_2401_09848.leafIndicator`, `Papers.arxiv_2401_09848.IsP1Feasible`,
  `Papers.arxiv_2401_09848.p1Objective`, `Papers.arxiv_2401_09848.IsP1Optimal`.

## Source correspondence

Corresponds to `preliminary-concepts.tex` (`\label{sec:chapter-1}`):
- Lines 24–90 (`\label{fig:DecisionTree}`): `branchNodes1`, `leafNodes1`, `classLeafNodes`,
  `leftAncestors`, `rightAncestors`, `leftAncestors_depth2`, `rightAncestors_depth2`.
- `\eqref{eq:classifyA}`, `\eqref{eq:classifyXasA}`: `SatisfiesLeafPath`, `IsCorrectlyClassified`,
  `IsClassifiedAsA`.
- Definition 1 (Branch Error, lines 150–172): `branchErrorR`, `branchErrorL`,
  `branchErrorR_eq_zero_iff`, `branchErrorL_eq_zero_iff`,
  `branchError_of_margin_ge_one`, `branchError_of_margin_le_neg_one`.
- Definition 2 (Leaf Error, `\eqref{eq:LEab}`, lines 178–199): `leafError`, `leafErrorOfVars`,
  `leafError_nonneg`, `leafError_eq_zero_iff`,
  `isCorrectlyClassified_iff_min_leafError_eq_zero`.
- Problem `(P1)` (`\label{eq:minimumerror}`, `\eqref{eq:minimumerrorob}`–`\eqref{psi}`):
  `leafIndicator`, `IsP1Feasible`, `p1Objective`, `IsP1Optimal`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2401_09848

section TreeIndexing

/-- The set of 1-based branch nodes $\mathcal{T}_B = \{1, \dots, 2^D - 1\}$ in a complete binary
classification tree of depth $D$. -/
def branchNodes1 (D : ℕ) : Finset ℕ :=
  Finset.Icc 1 (2 ^ D - 1)

/-- Definitional equality for `branchNodes1`. -/
lemma branchNodes1_def (D : ℕ) : branchNodes1 D = Finset.Icc 1 (2 ^ D - 1) := rfl

/-- Membership characterization for `branchNodes1`. -/
@[simp, grind =]
lemma mem_branchNodes1 {D b : ℕ} : b ∈ branchNodes1 D ↔ 1 ≤ b ∧ b ≤ 2 ^ D - 1 :=
  Finset.mem_Icc

/-- Cardinality of $\mathcal{T}_B$: $|\mathcal{T}_B| = 2^D - 1$. -/
@[simp]
lemma card_branchNodes1 (D : ℕ) : (branchNodes1 D).card = 2 ^ D - 1 := by
  rw [branchNodes1_def, Nat.card_Icc]
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  omega

/-- Bridge between 1-based branch nodes $\mathcal{T}_B$ and 0-based
`BinaryDecisionTree.branchNodes D`. -/
lemma mem_branchNodes1_iff_pred_mem {D b : ℕ} :
    b ∈ branchNodes1 D ↔ 1 ≤ b ∧ b - 1 ∈ BinaryDecisionTree.branchNodes D := by
  rw [mem_branchNodes1, BinaryDecisionTree.mem_branchNodes]
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  omega

/-- The set of 1-based leaf nodes $\mathcal{T}_L = \{2^D, \dots, 2^{D+1} - 1\}$ in a complete
binary classification tree of depth $D$. -/
def leafNodes1 (D : ℕ) : Finset ℕ :=
  Finset.Icc (2 ^ D) (2 ^ (D + 1) - 1)

/-- Definitional equality for `leafNodes1`. -/
lemma leafNodes1_def (D : ℕ) : leafNodes1 D = Finset.Icc (2 ^ D) (2 ^ (D + 1) - 1) := rfl

/-- Membership characterization for `leafNodes1`. -/
@[simp, grind =]
lemma mem_leafNodes1 {D t : ℕ} : t ∈ leafNodes1 D ↔ 2 ^ D ≤ t ∧ t ≤ 2 ^ (D + 1) - 1 :=
  Finset.mem_Icc

/-- Cardinality of $\mathcal{T}_L$: $|\mathcal{T}_L| = 2^D$. -/
@[simp]
lemma card_leafNodes1 (D : ℕ) : (leafNodes1 D).card = 2 ^ D := by
  rw [leafNodes1_def, Nat.card_Icc, pow_succ]
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  omega

/-- Bridge between 1-based leaf nodes $\mathcal{T}_L$ and 0-based
`BinaryDecisionTree.leafNodes D`. -/
lemma mem_leafNodes1_iff_pred_mem {D t : ℕ} :
    t ∈ leafNodes1 D ↔ 1 ≤ t ∧ t - 1 ∈ BinaryDecisionTree.leafNodes D := by
  rw [mem_leafNodes1, BinaryDecisionTree.mem_leafNodes]
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have h2 : 2 ^ D < 2 ^ (D + 1) := by rw [pow_succ]; omega
  omega

/-- The set of leaf nodes $\mathcal{T}_L^{c}$ assigned to class $c \in \{\mathcal{A},
\mathcal{B}\}$: even leaf indices for $\mathcal{A}$ and odd leaf indices for $\mathcal{B}$. -/
def classLeafNodes (D : ℕ) : ClassLabel → Finset ℕ
  | .A => (leafNodes1 D).filter (fun t ↦ t % 2 = 0)
  | .B => (leafNodes1 D).filter (fun t ↦ t % 2 = 1)

/-- Definitional equality for `classLeafNodes` on class $\mathcal{A}$. -/
lemma classLeafNodes_A_def (D : ℕ) :
    classLeafNodes D .A = (leafNodes1 D).filter (fun t ↦ t % 2 = 0) := rfl

/-- Definitional equality for `classLeafNodes` on class $\mathcal{B}$. -/
lemma classLeafNodes_B_def (D : ℕ) :
    classLeafNodes D .B = (leafNodes1 D).filter (fun t ↦ t % 2 = 1) := rfl

/-- Membership in $\mathcal{T}_L^{\mathcal{A}}$. -/
@[simp, grind =]
lemma mem_classLeafNodes_A {D t : ℕ} :
    t ∈ classLeafNodes D .A ↔ t ∈ leafNodes1 D ∧ t % 2 = 0 :=
  Finset.mem_filter

/-- Membership in $\mathcal{T}_L^{\mathcal{B}}$. -/
@[simp, grind =]
lemma mem_classLeafNodes_B {D t : ℕ} :
    t ∈ classLeafNodes D .B ↔ t ∈ leafNodes1 D ∧ t % 2 = 1 :=
  Finset.mem_filter

/-- Every class leaf node is a leaf node: $\mathcal{T}_L^c \subseteq \mathcal{T}_L$. -/
lemma classLeafNodes_subset (D : ℕ) (c : ClassLabel) :
    classLeafNodes D c ⊆ leafNodes1 D := by
  cases c <;> exact Finset.filter_subset _ _

/-- $\mathcal{T}_L^{\mathcal{A}}$ and $\mathcal{T}_L^{\mathcal{B}}$ are disjoint. -/
lemma disjoint_classLeafNodes (D : ℕ) :
    Disjoint (classLeafNodes D .A) (classLeafNodes D .B) := by
  rw [Finset.disjoint_left]
  intro t htA htB
  rw [mem_classLeafNodes_A] at htA
  rw [mem_classLeafNodes_B] at htB
  omega

/-- $\mathcal{T}_L^{\mathcal{A}} \cup \mathcal{T}_L^{\mathcal{B}} = \mathcal{T}_L$. -/
lemma classLeafNodes_union (D : ℕ) :
    classLeafNodes D .A ∪ classLeafNodes D .B = leafNodes1 D := by
  ext t
  simp only [Finset.mem_union, mem_classLeafNodes_A, mem_classLeafNodes_B]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases Nat.mod_two_eq_zero_or_one t with h0 | h1
    · exact Or.inl ⟨h, h0⟩
    · exact Or.inr ⟨h, h1⟩

/-- For $D \ge 1$, both $\mathcal{T}_L^{\mathcal{A}}$ and $\mathcal{T}_L^{\mathcal{B}}$ are
nonempty (containing $2^D$ and $2^D + 1$, respectively). -/
lemma classLeafNodes_nonempty {D : ℕ} (hD : 1 ≤ D) (c : ClassLabel) :
    (classLeafNodes D c).Nonempty := by
  have h2 : 2 ≤ 2 ^ D := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ D := Nat.pow_le_pow_right (by norm_num) hD
  have heven : 2 ^ D % 2 = 0 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
    rw [show 1 + k = k + 1 by omega, pow_succ]
    omega
  cases c with
  | A =>
    refine ⟨2 ^ D, mem_classLeafNodes_A.mpr ⟨mem_leafNodes1.mpr ⟨le_rfl, ?_⟩, heven⟩⟩
    rw [pow_succ]
    omega
  | B =>
    refine ⟨2 ^ D + 1, mem_classLeafNodes_B.mpr ⟨mem_leafNodes1.mpr ⟨by omega, ?_⟩, by omega⟩⟩
    rw [pow_succ]
    omega

/-- For $D \ge 1$, $|\mathcal{T}_L^{\mathcal{A}}| = |\mathcal{T}_L^{\mathcal{B}}| = 2^{D-1}$. -/
lemma card_classLeafNodes {D : ℕ} (hD : 1 ≤ D) (c : ClassLabel) :
    (classLeafNodes D c).card = 2 ^ (D - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  have hD' : 1 + k - 1 = k := by omega
  rw [hD']
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  cases c with
  | A =>
    have hbij : (classLeafNodes (1 + k) .A).card = (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := by
      refine Finset.card_bij (fun t _ ↦ t / 2) ?_ ?_ ?_
      · intro t ht
        rw [mem_classLeafNodes_A, mem_leafNodes1] at ht
        rw [Finset.mem_Ico]
        have h1 : 2 ^ (1 + k) = 2 * 2 ^ k := by rw [pow_add, pow_one]
        have h2 : 2 ^ (1 + k + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, pow_succ]; ring
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [mem_classLeafNodes_A] at ht₁ ht₂
        omega
      · intro u hu
        rw [Finset.mem_Ico] at hu
        refine ⟨2 * u, ?_, by omega⟩
        rw [mem_classLeafNodes_A, mem_leafNodes1]
        have h1 : 2 ^ (1 + k) = 2 * 2 ^ k := by rw [pow_add, pow_one]
        have h2 : 2 ^ (1 + k + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, pow_succ]; ring
        omega
    rw [hbij, Nat.card_Ico, pow_succ]
    omega
  | B =>
    have hbij : (classLeafNodes (1 + k) .B).card = (Finset.Ico (2 ^ k) (2 ^ (k + 1))).card := by
      refine Finset.card_bij (fun t _ ↦ t / 2) ?_ ?_ ?_
      · intro t ht
        rw [mem_classLeafNodes_B, mem_leafNodes1] at ht
        rw [Finset.mem_Ico]
        have h1 : 2 ^ (1 + k) = 2 * 2 ^ k := by rw [pow_add, pow_one]
        have h2 : 2 ^ (1 + k + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, pow_succ]; ring
        omega
      · intro t₁ ht₁ t₂ ht₂ heq
        rw [mem_classLeafNodes_B] at ht₁ ht₂
        omega
      · intro u hu
        rw [Finset.mem_Ico] at hu
        refine ⟨2 * u + 1, ?_, by omega⟩
        rw [mem_classLeafNodes_B, mem_leafNodes1]
        have h1 : 2 ^ (1 + k) = 2 * 2 ^ k := by rw [pow_add, pow_one]
        have h2 : 2 ^ (1 + k + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ, pow_succ]; ring
        omega
    rw [hbij, Nat.card_Ico, pow_succ]
    omega

/-- The set $\mathcal{N}_L(t)$ of 1-based branch nodes along the root-to-$t$ path where the left
(even child) branch is taken. -/
def leftAncestors : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | t + 2 =>
    if (t + 2) % 2 = 0 then
      insert ((t + 2) / 2) (leftAncestors ((t + 2) / 2))
    else
      leftAncestors ((t + 2) / 2)

/-- The set $\mathcal{N}_R(t)$ of 1-based branch nodes along the root-to-$t$ path where the right
(odd child) branch is taken. -/
def rightAncestors : ℕ → Finset ℕ
  | 0 => ∅
  | 1 => ∅
  | t + 2 =>
    if (t + 2) % 2 = 1 then
      insert ((t + 2) / 2) (rightAncestors ((t + 2) / 2))
    else
      rightAncestors ((t + 2) / 2)

/-- Unfolding of `leftAncestors` at a left child `2 * b` ($b \ge 1$). -/
lemma leftAncestors_two_mul {b : ℕ} (hb : 1 ≤ b) :
    leftAncestors (2 * b) = insert b (leftAncestors b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h : 2 * (1 + k) = 2 * k + 2 := by omega
  rw [h, leftAncestors]
  have hmod : (2 * k + 2) % 2 = 0 := by omega
  have hdiv : (2 * k + 2) / 2 = 1 + k := by omega
  simp [hmod, hdiv]

/-- Unfolding of `leftAncestors` at a right child `2 * b + 1` ($b \ge 1$). -/
lemma leftAncestors_two_mul_add_one {b : ℕ} (hb : 1 ≤ b) :
    leftAncestors (2 * b + 1) = leftAncestors b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h : 2 * (1 + k) + 1 = (2 * k + 1) + 2 := by omega
  rw [h, leftAncestors]
  have hmod : (2 * k + 1 + 2) % 2 = 1 := by omega
  have hdiv : (2 * k + 1 + 2) / 2 = 1 + k := by omega
  simp [hmod, hdiv]

/-- Unfolding of `rightAncestors` at a left child `2 * b` ($b \ge 1$). -/
lemma rightAncestors_two_mul {b : ℕ} (hb : 1 ≤ b) :
    rightAncestors (2 * b) = rightAncestors b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h : 2 * (1 + k) = 2 * k + 2 := by omega
  rw [h, rightAncestors]
  have hmod : (2 * k + 2) % 2 = 0 := by omega
  have hdiv : (2 * k + 2) / 2 = 1 + k := by omega
  simp [hmod, hdiv]

/-- Unfolding of `rightAncestors` at a right child `2 * b + 1` ($b \ge 1$). -/
lemma rightAncestors_two_mul_add_one {b : ℕ} (hb : 1 ≤ b) :
    rightAncestors (2 * b + 1) = insert b (rightAncestors b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h : 2 * (1 + k) + 1 = (2 * k + 1) + 2 := by omega
  rw [h, rightAncestors]
  have hmod : (2 * k + 1 + 2) % 2 = 1 := by omega
  have hdiv : (2 * k + 1 + 2) / 2 = 1 + k := by omega
  simp [hmod, hdiv]

/-- Every node in $\mathcal{N}_L(t) \cup \mathcal{N}_R(t)$ is strictly smaller than $t$ and at
least $1$. -/
lemma mem_ancestors_bounds :
    ∀ t b, (b ∈ leftAncestors t ∨ b ∈ rightAncestors t) → 1 ≤ b ∧ b < t := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => intro b hb; simp [leftAncestors, rightAncestors] at hb
    | 1 => intro b hb; simp [leftAncestors, rightAncestors] at hb
    | m + 2 =>
      intro b hb
      have hdiv_lt : (m + 2) / 2 < m + 2 := by omega
      have hdiv_ge : 1 ≤ (m + 2) / 2 := by omega
      rw [leftAncestors, rightAncestors] at hb
      by_cases hmod : (m + 2) % 2 = 0
      · simp only [hmod, ↓reduceIte, show ¬ ((0 : ℕ) = 1) by omega] at hb
        rcases hb with hL | hR
        · rw [Finset.mem_insert] at hL
          rcases hL with rfl | hL'
          · exact ⟨hdiv_ge, hdiv_lt⟩
          · obtain ⟨h1, h2⟩ := ih ((m + 2) / 2) hdiv_lt b (Or.inl hL')
            exact ⟨h1, lt_trans h2 hdiv_lt⟩
        · obtain ⟨h1, h2⟩ := ih ((m + 2) / 2) hdiv_lt b (Or.inr hR)
          exact ⟨h1, lt_trans h2 hdiv_lt⟩
      · have hmod1 : (m + 2) % 2 = 1 := by omega
        simp only [↓reduceIte, hmod1] at hb
        rcases hb with hL | hR
        · obtain ⟨h1, h2⟩ := ih ((m + 2) / 2) hdiv_lt b (Or.inl hL)
          exact ⟨h1, lt_trans h2 hdiv_lt⟩
        · rw [Finset.mem_insert] at hR
          rcases hR with rfl | hR'
          · exact ⟨hdiv_ge, hdiv_lt⟩
          · obtain ⟨h1, h2⟩ := ih ((m + 2) / 2) hdiv_lt b (Or.inr hR')
            exact ⟨h1, lt_trans h2 hdiv_lt⟩

/-- $\mathcal{N}_L(t)$ and $\mathcal{N}_R(t)$ are disjoint for every $t \in \mathbb{N}$. -/
theorem disjoint_leftAncestors_rightAncestors :
    ∀ t, Disjoint (leftAncestors t) (rightAncestors t) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 => simp [leftAncestors, rightAncestors]
    | 1 => simp [leftAncestors, rightAncestors]
    | m + 2 =>
      have hdiv_lt : (m + 2) / 2 < m + 2 := by omega
      have hdisj := ih ((m + 2) / 2) hdiv_lt
      rw [leftAncestors, rightAncestors]
      by_cases hmod : (m + 2) % 2 = 0
      · simp only [hmod, ↓reduceIte, show ¬ ((0 : ℕ) = 1) by omega]
        rw [Finset.disjoint_insert_left]
        refine ⟨fun hmem ↦ ?_, hdisj⟩
        have hlt := (mem_ancestors_bounds ((m + 2) / 2) ((m + 2) / 2) (Or.inr hmem)).2
        omega
      · have hmod1 : (m + 2) % 2 = 1 := by omega
        simp only [↓reduceIte, hmod1]
        rw [Finset.disjoint_insert_right]
        refine ⟨fun hmem ↦ ?_, hdisj⟩
        have hlt := (mem_ancestors_bounds ((m + 2) / 2) ((m + 2) / 2) (Or.inl hmem)).2
        omega

private lemma leafNodes1_div_two_mem {D t : ℕ} (ht : t ∈ leafNodes1 (D + 1)) :
    t / 2 ∈ leafNodes1 D ∧ 1 ≤ t / 2 ∧ t / 2 ∈ branchNodes1 (D + 1) := by
  rw [mem_leafNodes1] at ht
  have h1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
  have h2 : 2 ^ (D + 1 + 1) = 2 * 2 ^ (D + 1) := by rw [pow_succ]; ring
  have hmem : t / 2 ∈ leafNodes1 D := by rw [mem_leafNodes1]; omega
  have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  rw [mem_leafNodes1] at hmem
  exact ⟨mem_leafNodes1.mpr hmem, by omega, mem_branchNodes1.mpr (by omega)⟩

private lemma branchNodes1_mono {D : ℕ} : branchNodes1 D ⊆ branchNodes1 (D + 1) := by
  intro b hb
  rw [mem_branchNodes1] at hb ⊢
  have hle : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

private lemma ancestors_subset_branchNodes1_step {D t : ℕ} {anc : ℕ → Finset ℕ}
    (hstep_even : ∀ b, 1 ≤ b → anc (2 * b) ⊆ insert b (anc b))
    (hstep_odd : ∀ b, 1 ≤ b → anc (2 * b + 1) ⊆ insert b (anc b))
    (ht : t ∈ leafNodes1 (D + 1)) (ih : anc (t / 2) ⊆ branchNodes1 D) :
    anc t ⊆ branchNodes1 (D + 1) := by
  obtain ⟨_, hge1, hdiv_branch⟩ := leafNodes1_div_two_mem ht
  have hsub := ih.trans branchNodes1_mono
  by_cases hmod : t % 2 = 0
  · exact (show t = 2 * (t / 2) by omega) ▸ (hstep_even (t / 2) hge1).trans
      (Finset.insert_subset hdiv_branch hsub)
  · exact (show t = 2 * (t / 2) + 1 by omega) ▸ (hstep_odd (t / 2) hge1).trans
      (Finset.insert_subset hdiv_branch hsub)

/-- Every ancestor of a leaf $t \in \mathcal{T}_L$ belongs to the branch node set
$\mathcal{T}_B$. -/
theorem leftAncestors_subset_branchNodes1 {D t : ℕ} (ht : t ∈ leafNodes1 D) :
    leftAncestors t ⊆ branchNodes1 D := by
  induction D generalizing t with
  | zero =>
    rw [mem_leafNodes1] at ht; have : t = 1 := by omega
    subst this; simp [leftAncestors]
  | succ D ih =>
    exact ancestors_subset_branchNodes1_step
      (fun b hb ↦ (leftAncestors_two_mul hb).subset)
      (fun b hb ↦ (leftAncestors_two_mul_add_one hb).symm ▸ Finset.subset_insert _ _)
      ht (ih (leafNodes1_div_two_mem ht).1)

/-- Every right ancestor of a leaf $t \in \mathcal{T}_L$ belongs to $\mathcal{T}_B$. -/
theorem rightAncestors_subset_branchNodes1 {D t : ℕ} (ht : t ∈ leafNodes1 D) :
    rightAncestors t ⊆ branchNodes1 D := by
  induction D generalizing t with
  | zero =>
    rw [mem_leafNodes1] at ht; have : t = 1 := by omega
    subst this; simp [rightAncestors]
  | succ D ih =>
    exact ancestors_subset_branchNodes1_step
      (fun b hb ↦ (rightAncestors_two_mul hb).symm ▸ Finset.subset_insert _ _)
      (fun b hb ↦ (rightAncestors_two_mul_add_one hb).subset)
      ht (ih (leafNodes1_div_two_mem ht).1)

/-- For every leaf $t \in \mathcal{T}_L$ at depth $D$, the root-to-leaf path traverses exactly
$D$ branch nodes: $|\mathcal{N}_L(t)| + |\mathcal{N}_R(t)| = D$. -/
theorem card_leftAncestors_add_rightAncestors {D t : ℕ} (ht : t ∈ leafNodes1 D) :
    (leftAncestors t).card + (rightAncestors t).card = D := by
  induction D generalizing t with
  | zero =>
    rw [mem_leafNodes1] at ht
    have ht1 : t = 1 := by omega
    subst ht1
    simp [leftAncestors, rightAncestors]
  | succ D ih =>
    obtain ⟨hdiv_mem, hge1, _⟩ := leafNodes1_div_two_mem ht
    have hnotL : t / 2 ∉ leftAncestors (t / 2) := fun h ↦ by
      have hlt := (mem_ancestors_bounds (t / 2) (t / 2) (Or.inl h)).2
      omega
    have hnotR : t / 2 ∉ rightAncestors (t / 2) := fun h ↦ by
      have hlt := (mem_ancestors_bounds (t / 2) (t / 2) (Or.inr h)).2
      omega
    have hih := ih hdiv_mem
    by_cases hmod : t % 2 = 0
    · have ht_eq : t = 2 * (t / 2) := by omega
      rw [ht_eq, leftAncestors_two_mul hge1, rightAncestors_two_mul hge1,
        Finset.card_insert_of_notMem hnotL]
      omega
    · have ht_eq : t = 2 * (t / 2) + 1 := by omega
      rw [ht_eq, leftAncestors_two_mul_add_one hge1, rightAncestors_two_mul_add_one hge1,
        Finset.card_insert_of_notMem hnotR]
      omega

/-- Base case: `leftAncestors 1 = ∅`. -/
@[simp]
lemma leftAncestors_one : leftAncestors 1 = ∅ := by simp [leftAncestors]

/-- Base case: `rightAncestors 1 = ∅`. -/
@[simp]
lemma rightAncestors_one : rightAncestors 1 = ∅ := by simp [rightAncestors]

/-- Depth-$1$ left leaf: `leftAncestors 2 = {1}` and `rightAncestors 2 = ∅`. -/
lemma ancestors_two : leftAncestors 2 = {1} ∧ rightAncestors 2 = ∅ := by
  exact ⟨by simpa using leftAncestors_two_mul (b := 1) le_rfl,
    by simpa using rightAncestors_two_mul (b := 1) le_rfl⟩

/-- Depth-$1$ right leaf: `leftAncestors 3 = ∅` and `rightAncestors 3 = {1}`. -/
lemma ancestors_three : leftAncestors 3 = ∅ ∧ rightAncestors 3 = {1} := by
  exact ⟨by simpa using leftAncestors_two_mul_add_one (b := 1) le_rfl,
    by simpa using rightAncestors_two_mul_add_one (b := 1) le_rfl⟩

/-- Verification of the depth-$1$ node sets: $\mathcal{T}_B = \{1\}$,
$\mathcal{T}_L^{\mathcal{A}} = \{2\}$, $\mathcal{T}_L^{\mathcal{B}} = \{3\}$. -/
lemma depth1_node_sets :
    branchNodes1 1 = {1} ∧ classLeafNodes 1 .A = {2} ∧ classLeafNodes 1 .B = {3} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [mem_branchNodes1, Finset.mem_singleton]; omega
  · ext x; simp only [mem_classLeafNodes_A, mem_leafNodes1, Finset.mem_singleton]; omega
  · ext x; simp only [mem_classLeafNodes_B, mem_leafNodes1, Finset.mem_singleton]; omega

/-- Verification of the depth-$2$ root-to-leaf left-ancestor sets:
$\mathcal{N}_L(4) = \{1, 2\}$, $\mathcal{N}_L(5) = \{1\}$, $\mathcal{N}_L(6) = \{3\}$,
$\mathcal{N}_L(7) = \emptyset$. -/
theorem leftAncestors_depth2 :
    leftAncestors 4 = {1, 2} ∧ leftAncestors 5 = {1} ∧
      leftAncestors 6 = {3} ∧ leftAncestors 7 = ∅ := by
  obtain ⟨hL2, _⟩ := ancestors_two
  obtain ⟨hL3, _⟩ := ancestors_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h4 := leftAncestors_two_mul (b := 2) (by omega)
    rw [hL2] at h4
    ext x; rw [h4]; simp; omega
  · simpa [hL2] using leftAncestors_two_mul_add_one (b := 2) (by omega)
  · simpa [hL3] using leftAncestors_two_mul (b := 3) (by omega)
  · simpa [hL3] using leftAncestors_two_mul_add_one (b := 3) (by omega)

/-- Verification of the depth-$2$ root-to-leaf right-ancestor sets:
$\mathcal{N}_R(4) = \emptyset$, $\mathcal{N}_R(5) = \{2\}$, $\mathcal{N}_R(6) = \{1\}$,
$\mathcal{N}_R(7) = \{1, 3\}$. -/
theorem rightAncestors_depth2 :
    rightAncestors 4 = ∅ ∧ rightAncestors 5 = {2} ∧
      rightAncestors 6 = {1} ∧ rightAncestors 7 = {1, 3} := by
  obtain ⟨_, hR2⟩ := ancestors_two
  obtain ⟨_, hR3⟩ := ancestors_three
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hR2] using rightAncestors_two_mul (b := 2) (by omega)
  · simpa [hR2] using rightAncestors_two_mul_add_one (b := 2) (by omega)
  · simpa [hR3] using rightAncestors_two_mul (b := 3) (by omega)
  · have h7 := rightAncestors_two_mul_add_one (b := 3) (by omega)
    rw [hR3] at h7
    ext x; rw [h7]; simp; omega

/-- Verification of the depth-$2$ leaf sets: $\mathcal{T}_B = \{1, 2, 3\}$,
$\mathcal{T}_L^{\mathcal{A}} = \{4, 6\}$, $\mathcal{T}_L^{\mathcal{B}} = \{5, 7\}$. -/
theorem depth2_node_sets :
    branchNodes1 2 = {1, 2, 3} ∧ classLeafNodes 2 .A = {4, 6} ∧ classLeafNodes 2 .B = {5, 7} := by
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [mem_branchNodes1, Finset.mem_insert, Finset.mem_singleton]; omega
  · ext x
    simp only [mem_classLeafNodes_A, mem_leafNodes1, Finset.mem_insert, Finset.mem_singleton]
    omega
  · ext x
    simp only [mem_classLeafNodes_B, mem_leafNodes1, Finset.mem_insert, Finset.mem_singleton]
    omega

/-- Two distinct leaves $t_1 \ne t_2$ at the same depth $D$ differ at some branch node:
either some node lies in $\mathcal{N}_L(t_1) \cap \mathcal{N}_R(t_2)$ or in
$\mathcal{N}_R(t_1) \cap \mathcal{N}_L(t_2)$. -/
theorem exists_branch_separating_leaves {D t₁ t₂ : ℕ}
    (ht₁ : t₁ ∈ leafNodes1 D) (ht₂ : t₂ ∈ leafNodes1 D) (hne : t₁ ≠ t₂) :
    ∃ b ∈ branchNodes1 D,
      (b ∈ leftAncestors t₁ ∧ b ∈ rightAncestors t₂) ∨
      (b ∈ rightAncestors t₁ ∧ b ∈ leftAncestors t₂) := by
  induction D generalizing t₁ t₂ with
  | zero =>
    rw [mem_leafNodes1] at ht₁ ht₂
    omega
  | succ D ih =>
    rw [mem_leafNodes1] at ht₁ ht₂
    have h1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
    have h2 : 2 ^ (D + 1 + 1) = 2 * 2 ^ (D + 1) := by rw [pow_succ]; ring
    have hd₁ : t₁ / 2 ∈ leafNodes1 D := by rw [mem_leafNodes1]; omega
    have hd₂ : t₂ / 2 ∈ leafNodes1 D := by rw [mem_leafNodes1]; omega
    have hge₁ : 1 ≤ t₁ / 2 := by
      have hp : 1 ≤ 2 ^ D := Nat.one_le_two_pow; rw [mem_leafNodes1] at hd₁; omega
    have hge₂ : 1 ≤ t₂ / 2 := by
      have hp : 1 ≤ 2 ^ D := Nat.one_le_two_pow; rw [mem_leafNodes1] at hd₂; omega
    by_cases hdiv : t₁ / 2 = t₂ / 2
    · set b := t₁ / 2
      have hb_mem : b ∈ branchNodes1 (D + 1) := by
        rw [mem_branchNodes1]; rw [mem_leafNodes1] at hd₁; omega
      refine ⟨b, hb_mem, ?_⟩
      by_cases hm₁ : t₁ % 2 = 0
      · have hm₂ : t₂ % 2 = 1 := by omega
        have ht₁_eq : t₁ = 2 * b := by omega
        have ht₂_eq : t₂ = 2 * b + 1 := by omega
        left
        rw [ht₁_eq, ht₂_eq, leftAncestors_two_mul hge₁, rightAncestors_two_mul_add_one hge₁]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
      · have hm₁' : t₁ % 2 = 1 := by omega
        have hm₂ : t₂ % 2 = 0 := by omega
        have ht₁_eq : t₁ = 2 * b + 1 := by omega
        have ht₂_eq : t₂ = 2 * b := by omega
        right
        rw [ht₁_eq, ht₂_eq, rightAncestors_two_mul_add_one hge₁, leftAncestors_two_mul hge₁]
        exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩
    · obtain ⟨b, hb, hsep⟩ := ih hd₁ hd₂ hdiv
      have hb' : b ∈ branchNodes1 (D + 1) := by
        rw [mem_branchNodes1] at hb ⊢
        have hle : 2 ^ D ≤ 2 ^ (D + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      refine ⟨b, hb', ?_⟩
      have hL₁ : leftAncestors (t₁ / 2) ⊆ leftAncestors t₁ := by
        by_cases hm : t₁ % 2 = 0
        · conv_rhs => rw [show t₁ = 2 * (t₁ / 2) by omega, leftAncestors_two_mul hge₁]
          exact Finset.subset_insert _ _
        · conv_rhs => rw [show t₁ = 2 * (t₁ / 2) + 1 by omega, leftAncestors_two_mul_add_one hge₁]
      have hR₁ : rightAncestors (t₁ / 2) ⊆ rightAncestors t₁ := by
        by_cases hm : t₁ % 2 = 0
        · conv_rhs => rw [show t₁ = 2 * (t₁ / 2) by omega, rightAncestors_two_mul hge₁]
        · conv_rhs => rw [show t₁ = 2 * (t₁ / 2) + 1 by omega, rightAncestors_two_mul_add_one hge₁]
          exact Finset.subset_insert _ _
      have hL₂ : leftAncestors (t₂ / 2) ⊆ leftAncestors t₂ := by
        by_cases hm : t₂ % 2 = 0
        · conv_rhs => rw [show t₂ = 2 * (t₂ / 2) by omega, leftAncestors_two_mul hge₂]
          exact Finset.subset_insert _ _
        · conv_rhs => rw [show t₂ = 2 * (t₂ / 2) + 1 by omega, leftAncestors_two_mul_add_one hge₂]
      have hR₂ : rightAncestors (t₂ / 2) ⊆ rightAncestors t₂ := by
        by_cases hm : t₂ % 2 = 0
        · conv_rhs => rw [show t₂ = 2 * (t₂ / 2) by omega, rightAncestors_two_mul hge₂]
        · conv_rhs => rw [show t₂ = 2 * (t₂ / 2) + 1 by omega, rightAncestors_two_mul_add_one hge₂]
          exact Finset.subset_insert _ _
      rcases hsep with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hL₁ h1, hR₂ h2⟩
      · exact Or.inr ⟨hR₁ h1, hL₂ h2⟩

end TreeIndexing

/-! ### Hyperplane margins, branch errors, leaf errors, and routing -/

section MarginAndErrors

variable {p : ℕ}

/-- Affine hyperplane signed margin $(\omega^b)^\top x - \gamma_b$ on
`EuclideanSpace ℝ (Fin p)`. -/
noncomputable def margin (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  inner ℝ ω x - γ

/-- Definitional equality for `margin`. -/
lemma margin_def (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    margin ω γ x = inner ℝ ω x - γ := rfl

/-- Coordinate expansion of `margin`: $(\omega^b)^\top x - \gamma_b = \sum_j \omega_j x_j -
\gamma$. -/
lemma margin_eq_sum (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    margin ω γ x = ∑ j : Fin p, ω j * x j - γ := by
  rw [margin_def, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [mul_comm]

/-- A point $x$ satisfies all margin-1 hyperplane inequalities along the root-to-$t$ path:
$(\omega^b)^\top x - \gamma_b \ge 1$ for $b \in \mathcal{N}_R(t)$ and
$(\omega^b)^\top x - \gamma_b \le -1$ for $b \in \mathcal{N}_L(t)$. -/
def SatisfiesLeafPath (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) : Prop :=
  (∀ b ∈ rightAncestors t, margin (ω b) (γ b) x ≥ 1) ∧
    (∀ b ∈ leftAncestors t, margin (ω b) (γ b) x ≤ -1)

/-- Definitional equality for `SatisfiesLeafPath`. -/
lemma satisfiesLeafPath_def (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    SatisfiesLeafPath ω γ x t =
      ((∀ b ∈ rightAncestors t, margin (ω b) (γ b) x ≥ 1) ∧
        (∀ b ∈ leftAncestors t, margin (ω b) (γ b) x ≤ -1)) := rfl

/-- A point $x$ can satisfy the margin-1 path inequalities of at most one leaf $t \in \mathcal{T}_L$
at depth $D$. -/
theorem satisfiesLeafPath_unique {D t₁ t₂ : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (ht₁ : t₁ ∈ leafNodes1 D) (ht₂ : t₂ ∈ leafNodes1 D)
    (h₁ : SatisfiesLeafPath ω γ x t₁) (h₂ : SatisfiesLeafPath ω γ x t₂) :
    t₁ = t₂ := by
  by_contra hne
  obtain ⟨b, _, ⟨hbL, hbR⟩ | ⟨hbR, hbL⟩⟩ := exists_branch_separating_leaves ht₁ ht₂ hne
  · linarith [h₁.2 b hbL, h₂.1 b hbR]
  · linarith [h₁.1 b hbR, h₂.2 b hbL]

/-- Margin-1 correct classification predicate for a labeled point $x$ with class label
$c \in \{\mathcal{A}, \mathcal{B}\}$. -/
def IsCorrectlyClassified (D : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (c : ClassLabel) : Prop :=
  ∃ t ∈ classLeafNodes D c, SatisfiesLeafPath ω γ x t

/-- Definitional equality for `IsCorrectlyClassified`. -/
lemma isCorrectlyClassified_def (D : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (c : ClassLabel) :
    IsCorrectlyClassified D ω γ x c = ∃ t ∈ classLeafNodes D c, SatisfiesLeafPath ω γ x t := rfl

/-- Margin-1 classification as class $\mathcal{A}$ for an unlabeled point $x$. -/
def IsClassifiedAsA (D : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : Prop :=
  IsCorrectlyClassified D ω γ x .A

/-- Definitional equality for `IsClassifiedAsA`. -/
lemma isClassifiedAsA_def (D : ℕ) (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    IsClassifiedAsA D ω γ x = IsCorrectlyClassified D ω γ x .A := rfl

/-- Right branch error $(y_b^R)_i = [-(\omega^b)^\top x^i + \gamma_b + 1]^+$. -/
noncomputable def branchErrorR (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  max 0 (-margin ω γ x + 1)

/-- Definitional equality for `branchErrorR`. -/
lemma branchErrorR_def (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    branchErrorR ω γ x = max 0 (-margin ω γ x + 1) := rfl

/-- Left branch error $(y_b^L)_i = [(\omega^b)^\top x^i - \gamma_b + 1]^+$. -/
noncomputable def branchErrorL (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) : ℝ :=
  max 0 (margin ω γ x + 1)

/-- Definitional equality for `branchErrorL`. -/
lemma branchErrorL_def (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    branchErrorL ω γ x = max 0 (margin ω γ x + 1) := rfl

/-- Right branch error is always nonnegative. -/
lemma branchErrorR_nonneg (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ branchErrorR ω γ x :=
  le_max_left 0 _

/-- Left branch error is always nonnegative. -/
lemma branchErrorL_nonneg (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ branchErrorL ω γ x :=
  le_max_left 0 _

/-- $(y_b^R)_i = 0$ if and only if $(\omega^b)^\top x^i - \gamma_b \ge 1$. -/
@[simp, grind =]
lemma branchErrorR_eq_zero_iff (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    branchErrorR ω γ x = 0 ↔ margin ω γ x ≥ 1 := by
  rw [branchErrorR_def, max_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- $(y_b^L)_i = 0$ if and only if $(\omega^b)^\top x^i - \gamma_b \le -1$. -/
@[simp, grind =]
lemma branchErrorL_eq_zero_iff (ω : EuclideanSpace ℝ (Fin p)) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin p)) :
    branchErrorL ω γ x = 0 ↔ margin ω γ x ≤ -1 := by
  rw [branchErrorL_def, max_eq_left_iff]
  constructor <;> intro h <;> linarith

/-- If $(\omega^b)^\top x^i - \gamma_b \ge 1$, then $(y_b^R)_i = 0$ and $(y_b^L)_i > 0$. -/
theorem branchError_of_margin_ge_one {ω : EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {x : EuclideanSpace ℝ (Fin p)} (h : margin ω γ x ≥ 1) :
    branchErrorR ω γ x = 0 ∧ 0 < branchErrorL ω γ x := by
  refine ⟨(branchErrorR_eq_zero_iff ω γ x).mpr h, ?_⟩
  rw [branchErrorL_def]
  exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)

/-- If $(\omega^b)^\top x^i - \gamma_b \le -1$, then $(y_b^R)_i > 0$ and $(y_b^L)_i = 0$. -/
theorem branchError_of_margin_le_neg_one {ω : EuclideanSpace ℝ (Fin p)} {γ : ℝ}
    {x : EuclideanSpace ℝ (Fin p)} (h : margin ω γ x ≤ -1) :
    0 < branchErrorR ω γ x ∧ branchErrorL ω γ x = 0 := by
  refine ⟨?_, (branchErrorL_eq_zero_iff ω γ x).mpr h⟩
  rw [branchErrorR_def]
  exact lt_of_lt_of_le (by linarith) (le_max_right 0 _)

/-- Exact leaf error $\mathrm{LE}(x, t) = \sum_{b \in \mathcal{N}_R(t)} y_b^R(x) +
\sum_{b \in \mathcal{N}_L(t)} y_b^L(x)$. -/
noncomputable def leafError (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) : ℝ :=
  ∑ b ∈ rightAncestors t, branchErrorR (ω b) (γ b) x +
    ∑ b ∈ leftAncestors t, branchErrorL (ω b) (γ b) x

/-- Definitional equality for `leafError`. -/
lemma leafError_def (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    leafError ω γ x t =
      ∑ b ∈ rightAncestors t, branchErrorR (ω b) (γ b) x +
        ∑ b ∈ leftAncestors t, branchErrorL (ω b) (γ b) x := rfl

/-- Linear leaf-error expression $\mathrm{LE}(y^R, y^L; t) = \sum_{b \in \mathcal{N}_R(t)} y^R_b +
\sum_{b \in \mathcal{N}_L(t)} y^L_b$ in terms of epigraph decision variables $y^R, y^L$ in `(P1)`
and `(P2)`. -/
def leafErrorOfVars (yR yL : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ b ∈ rightAncestors t, yR b + ∑ b ∈ leftAncestors t, yL b

/-- Definitional equality for `leafErrorOfVars`. -/
lemma leafErrorOfVars_def (yR yL : ℕ → ℝ) (t : ℕ) :
    leafErrorOfVars yR yL t =
      ∑ b ∈ rightAncestors t, yR b + ∑ b ∈ leftAncestors t, yL b := rfl

/-- Evaluating `leafErrorOfVars` at the exact branch errors recovers `leafError`. -/
lemma leafErrorOfVars_branchError (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    leafErrorOfVars (fun b ↦ branchErrorR (ω b) (γ b) x)
      (fun b ↦ branchErrorL (ω b) (γ b) x) t = leafError ω γ x t := rfl

/-- Every exact leaf error is nonnegative: $\mathrm{LE}(x, t) \ge 0$. -/
theorem leafError_nonneg (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    0 ≤ leafError ω γ x t := by
  rw [leafError_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ branchErrorR_nonneg _ _ _)
    (Finset.sum_nonneg fun _ _ ↦ branchErrorL_nonneg _ _ _)

/-- $\mathrm{LE}(x, t) = 0$ if and only if $x$ satisfies all margin-1 path inequalities to leaf
$t$. -/
theorem leafError_eq_zero_iff (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    leafError ω γ x t = 0 ↔ SatisfiesLeafPath ω γ x t := by
  rw [leafError_def, satisfiesLeafPath_def]
  have hR_nn : 0 ≤ ∑ b ∈ rightAncestors t, branchErrorR (ω b) (γ b) x :=
    Finset.sum_nonneg fun _ _ ↦ branchErrorR_nonneg _ _ _
  have hL_nn : 0 ≤ ∑ b ∈ leftAncestors t, branchErrorL (ω b) (γ b) x :=
    Finset.sum_nonneg fun _ _ ↦ branchErrorL_nonneg _ _ _
  rw [add_eq_zero_iff_of_nonneg hR_nn hL_nn,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ branchErrorR_nonneg _ _ _),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ branchErrorL_nonneg _ _ _)]
  simp [branchErrorR_eq_zero_iff, branchErrorL_eq_zero_iff]

/-- A labeled point $x$ is correctly classified if and only if $\mathrm{LE}(x, t) = 0$ for some
$t \in \mathcal{T}_L^{c}$. -/
theorem isCorrectlyClassified_iff_exists_leafError_eq_zero (D : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (c : ClassLabel) :
    IsCorrectlyClassified D ω γ x c ↔ ∃ t ∈ classLeafNodes D c, leafError ω γ x t = 0 := by
  rw [isCorrectlyClassified_def]
  exact exists_congr fun t ↦ and_congr_right fun _ ↦ (leafError_eq_zero_iff ω γ x t).symm

/-- For $D \ge 1$, a labeled point $x$ is correctly classified if and only if
$\min_{t \in \mathcal{T}_L^{c}} \mathrm{LE}(x, t) = 0$. -/
theorem isCorrectlyClassified_iff_min_leafError_eq_zero {D : ℕ} (hD : 1 ≤ D)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (c : ClassLabel) :
    IsCorrectlyClassified D ω γ x c ↔
      (classLeafNodes D c).inf' (classLeafNodes_nonempty hD c) (leafError ω γ x) = 0 := by
  rw [isCorrectlyClassified_iff_exists_leafError_eq_zero]
  constructor
  · rintro ⟨t, ht, h0⟩
    have hle : (classLeafNodes D c).inf' (classLeafNodes_nonempty hD c) (leafError ω γ x) ≤ 0 :=
      h0 ▸ Finset.inf'_le (leafError ω γ x) ht
    have hge : 0 ≤ (classLeafNodes D c).inf' (classLeafNodes_nonempty hD c) (leafError ω γ x) :=
      (Finset.le_inf'_iff _ _).mpr fun s _ ↦ leafError_nonneg ω γ x s
    linarith
  · intro hmin
    obtain ⟨t, ht, ht_eq⟩ := Finset.exists_mem_eq_inf' (classLeafNodes_nonempty hD c)
      (leafError ω γ x)
    exact ⟨t, ht, by linarith⟩

/-- Leaf routing indicator $\psi(x, t) \in \{0, 1\}$: equals $1$ if $x$ satisfies all margin-1
path inequalities to leaf $t$, and $0$ otherwise. -/
noncomputable def leafIndicator (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) : ℝ :=
  by
    classical
    exact if SatisfiesLeafPath ω γ x t then 1 else 0

/-- Definitional equality for `leafIndicator`. -/
lemma leafIndicator_def (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    leafIndicator ω γ x t =
      @ite ℝ (SatisfiesLeafPath ω γ x t) (Classical.propDecidable _) 1 0 := by
  classical
  rfl

/-- `leafIndicator` equals `1` when `SatisfiesLeafPath` holds. -/
lemma leafIndicator_eq_one_of {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {t : ℕ} (h : SatisfiesLeafPath ω γ x t) :
    leafIndicator ω γ x t = 1 := by
  classical
  simp [leafIndicator, h]

/-- `leafIndicator` equals `0` when `SatisfiesLeafPath` fails. -/
lemma leafIndicator_eq_zero_of {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {x : EuclideanSpace ℝ (Fin p)} {t : ℕ} (h : ¬ SatisfiesLeafPath ω γ x t) :
    leafIndicator ω γ x t = 0 := by
  classical
  simp [leafIndicator, h]

/-- `leafIndicator` is always `0` or `1`. -/
lemma leafIndicator_eq_zero_or_one (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (x : EuclideanSpace ℝ (Fin p)) (t : ℕ) :
    leafIndicator ω γ x t = 0 ∨ leafIndicator ω γ x t = 1 := by
  by_cases h : SatisfiesLeafPath ω γ x t
  · exact Or.inr (leafIndicator_eq_one_of h)
  · exact Or.inl (leafIndicator_eq_zero_of h)

/-- Summing $\psi(x, t)$ over $t \in \mathcal{T}_L^{\mathcal{A}}$ equals `1` if `IsClassifiedAsA`
holds and `0` otherwise. -/
theorem sum_leafIndicator_A_eq_ite {D : ℕ}
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ) (x : EuclideanSpace ℝ (Fin p)) :
    ∑ t ∈ classLeafNodes D .A, leafIndicator ω γ x t =
      @ite ℝ (IsClassifiedAsA D ω γ x) (Classical.propDecidable _) 1 0 := by
  classical
  by_cases hA : IsClassifiedAsA D ω γ x
  · simp only [hA, ↓reduceIte]
    rw [isClassifiedAsA_def, isCorrectlyClassified_def] at hA
    obtain ⟨t₀, ht₀, hpath⟩ := hA
    rw [Finset.sum_eq_single t₀]
    · exact leafIndicator_eq_one_of hpath
    · intro t ht hne
      apply leafIndicator_eq_zero_of
      intro hpath'
      exact hne (satisfiesLeafPath_unique (classLeafNodes_subset D .A ht)
        (classLeafNodes_subset D .A ht₀) hpath' hpath)
    · intro hnot
      exact (hnot ht₀).elim
  · simp only [hA, ↓reduceIte]
    refine Finset.sum_eq_zero fun t ht ↦ leafIndicator_eq_zero_of fun hpath ↦ hA ?_
    exact ⟨t, ht, hpath⟩

private lemma exists_satisfiesLeafPath_of_abs_margin_ge_one {p : ℕ} :
    ∀ D : ℕ, ∀ {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
      {x : EuclideanSpace ℝ (Fin p)},
      (∀ b ∈ branchNodes1 D, 1 ≤ |margin (ω b) (γ b) x|) →
      ∃ t ∈ leafNodes1 D, SatisfiesLeafPath ω γ x t
  | 0, ω, γ, x, _ => by
    refine ⟨1, mem_leafNodes1.mpr ⟨by norm_num, by norm_num⟩, ?_⟩
    simp [SatisfiesLeafPath]
  | D + 1, ω, γ, x, hgap => by
    obtain ⟨t₀, ht₀, hp₀⟩ := exists_satisfiesLeafPath_of_abs_margin_ge_one D
      (fun b hb ↦ hgap b (branchNodes1_mono hb))
    have ht₀_bounds := mem_leafNodes1.mp ht₀
    have hpow : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    have h1 : 1 ≤ t₀ := by omega
    have ht₀_branch : t₀ ∈ branchNodes1 (D + 1) :=
      mem_branchNodes1.mpr ⟨h1, ht₀_bounds.2⟩
    have hpow1 : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [pow_succ]; ring
    have hpow2 : 2 ^ (D + 1 + 1) = 2 * 2 ^ (D + 1) := by rw [pow_succ]; ring
    rcases le_abs.mp (hgap t₀ ht₀_branch) with hge | hle
    · refine ⟨2 * t₀ + 1, mem_leafNodes1.mpr (by omega), ?_⟩
      rw [satisfiesLeafPath_def, rightAncestors_two_mul_add_one h1,
        leftAncestors_two_mul_add_one h1]
      refine ⟨fun b hb ↦ ?_, hp₀.2⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact hge
      · exact hp₀.1 b hb'
    · refine ⟨2 * t₀, mem_leafNodes1.mpr (by omega), ?_⟩
      rw [satisfiesLeafPath_def, rightAncestors_two_mul h1, leftAncestors_two_mul h1]
      refine ⟨hp₀.1, fun b hb ↦ ?_⟩
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · linarith
      · exact hp₀.2 b hb'

/-- Every point $x$ satisfying $|(\omega^b)^\top x - \gamma_b| \ge 1$ at all branch nodes
$b \in \mathcal{T}_B$ routes to a unique leaf $t \in \mathcal{T}_L$. -/
theorem existsUnique_satisfiesLeafPath {D : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hgap : ∀ b ∈ branchNodes1 D, 1 ≤ |margin (ω b) (γ b) x|) :
    ∃! t, t ∈ leafNodes1 D ∧ SatisfiesLeafPath ω γ x t := by
  obtain ⟨t₀, ht₀, hp₀⟩ := exists_satisfiesLeafPath_of_abs_margin_ge_one D hgap
  exact ⟨t₀, ⟨ht₀, hp₀⟩, fun t ⟨ht, hp⟩ ↦ satisfiesLeafPath_unique ht ht₀ hp hp₀⟩

/-- A point outside every branch margin band $(-1, 1)$ is classified as $\mathcal{A}$ if and
only if it is not classified as $\mathcal{B}$. -/
theorem isClassifiedAsA_iff_not_classifiedAsB {D : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ} {x : EuclideanSpace ℝ (Fin p)}
    (hgap : ∀ b ∈ branchNodes1 D, 1 ≤ |margin (ω b) (γ b) x|) :
    IsClassifiedAsA D ω γ x ↔ ¬ IsCorrectlyClassified D ω γ x .B := by
  constructor
  · rintro ⟨tA, htA, hpA⟩ ⟨tB, htB, hpB⟩
    have heq := satisfiesLeafPath_unique (classLeafNodes_subset D .A htA)
      (classLeafNodes_subset D .B htB) hpA hpB
    subst heq
    exact Finset.disjoint_left.mp (disjoint_classLeafNodes D) htA htB
  · intro hnB
    obtain ⟨t, ⟨ht, hp⟩, _⟩ := existsUnique_satisfiesLeafPath hgap
    have hunion : t ∈ classLeafNodes D .A ∪ classLeafNodes D .B := by
      rw [classLeafNodes_union]; exact ht
    rcases Finset.mem_union.mp hunion with htA | htB
    · exact ⟨t, htA, hp⟩
    · exact (hnB ⟨t, htB, hp⟩).elim

end MarginAndErrors

/-! ### Problem `(P1)` (`\label{eq:minimumerror}`) -/

section ProblemP1

variable {p n m : ℕ}

/-- Feasibility predicate for Problem `(P1)` on labeled data
`xL : Fin n → EuclideanSpace ℝ (Fin p)`, unlabeled data `xU : Fin m → EuclideanSpace ℝ (Fin p)`,
box bound `s : ℝ`, and target count `lam : ℕ`. -/
def IsP1Feasible (D : ℕ) (xL : Fin n → EuclideanSpace ℝ (Fin p))
    (xU : Fin m → EuclideanSpace ℝ (Fin p)) (s : ℝ) (lam : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ) : Prop :=
  (∀ b ∈ branchNodes1 D, ∀ i : Fin n, yR b i ≥ -margin (ω b) (γ b) (xL i) + 1) ∧
  (∀ b ∈ branchNodes1 D, ∀ i : Fin n, yL b i ≥ margin (ω b) (γ b) (xL i) + 1) ∧
  (∀ b ∈ branchNodes1 D, ∀ j : Fin p, -s ≤ ω b j ∧ ω b j ≤ s) ∧
  (∀ b ∈ branchNodes1 D, ∀ i : Fin n, 0 ≤ yR b i ∧ 0 ≤ yL b i) ∧
  ((lam : ℝ) - ξ ≤ ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, leafIndicator ω γ (xU i) t ∧
    ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, leafIndicator ω γ (xU i) t ≤ (lam : ℝ) + ξ) ∧
  0 ≤ ξ

/-- Definitional equality for `IsP1Feasible`. -/
lemma isP1Feasible_def (D : ℕ) (xL : Fin n → EuclideanSpace ℝ (Fin p))
    (xU : Fin m → EuclideanSpace ℝ (Fin p)) (s : ℝ) (lam : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ) :
    IsP1Feasible D xL xU s lam ω γ yR yL ξ =
      ((∀ b ∈ branchNodes1 D, ∀ i : Fin n, yR b i ≥ -margin (ω b) (γ b) (xL i) + 1) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin n, yL b i ≥ margin (ω b) (γ b) (xL i) + 1) ∧
      (∀ b ∈ branchNodes1 D, ∀ j : Fin p, -s ≤ ω b j ∧ ω b j ≤ s) ∧
      (∀ b ∈ branchNodes1 D, ∀ i : Fin n, 0 ≤ yR b i ∧ 0 ≤ yL b i) ∧
      ((lam : ℝ) - ξ ≤ ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, leafIndicator ω γ (xU i) t ∧
        ∑ i : Fin m, ∑ t ∈ classLeafNodes D .A, leafIndicator ω γ (xU i) t ≤ (lam : ℝ) + ξ) ∧
      0 ≤ ξ) := rfl

/-- Objective function of Problem `(P1)`:
$\sum_{i=1}^n \min_{t \in \mathcal{T}_L^{c_i}} \mathrm{LE}(y^R, y^L; t) + C \xi$. -/
noncomputable def p1Objective {D : ℕ} (hD : 1 ≤ D) (c : Fin n → ClassLabel) (C : ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ) : ℝ :=
  ∑ i : Fin n, (classLeafNodes D (c i)).inf' (classLeafNodes_nonempty hD (c i))
    (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) + C * ξ

/-- Definitional equality for `p1Objective`. -/
lemma p1Objective_def {D : ℕ} (hD : 1 ≤ D) (c : Fin n → ClassLabel) (C : ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ) :
    p1Objective hD c C yR yL ξ =
      ∑ i : Fin n, (classLeafNodes D (c i)).inf' (classLeafNodes_nonempty hD (c i))
        (fun t ↦ leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t) + C * ξ := rfl

/-- Global optimality predicate for Problem `(P1)`. -/
def IsP1Optimal {D : ℕ} (hD : 1 ≤ D) (xL : Fin n → EuclideanSpace ℝ (Fin p))
    (c : Fin n → ClassLabel) (xU : Fin m → EuclideanSpace ℝ (Fin p))
    (s C : ℝ) (lam : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ) : Prop :=
  IsP1Feasible D xL xU s lam ω γ yR yL ξ ∧
    ∀ ω' γ' yR' yL' ξ', IsP1Feasible D xL xU s lam ω' γ' yR' yL' ξ' →
      p1Objective hD c C yR yL ξ ≤ p1Objective hD c C yR' yL' ξ'

/-- Definitional equality for `IsP1Optimal`. -/
lemma isP1Optimal_def {D : ℕ} (hD : 1 ≤ D) (xL : Fin n → EuclideanSpace ℝ (Fin p))
    (c : Fin n → ClassLabel) (xU : Fin m → EuclideanSpace ℝ (Fin p))
    (s C : ℝ) (lam : ℕ)
    (ω : ℕ → EuclideanSpace ℝ (Fin p)) (γ : ℕ → ℝ)
    (yR yL : ℕ → Fin n → ℝ) (ξ : ℝ) :
    IsP1Optimal hD xL c xU s C lam ω γ yR yL ξ =
      (IsP1Feasible D xL xU s lam ω γ yR yL ξ ∧
        ∀ ω' γ' yR' yL' ξ', IsP1Feasible D xL xU s lam ω' γ' yR' yL' ξ' →
          p1Objective hD c C yR yL ξ ≤ p1Objective hD c C yR' yL' ξ') := rfl

/-- Any feasible solution of `(P1)` satisfies $(y_b^R)_i \ge y_b^R(x^i)$ and
$(y_b^L)_i \ge y_b^L(x^i)$ for every branch node $b \in \mathcal{T}_B$ and labeled point $i$. -/
theorem IsP1Feasible.branchError_le {D : ℕ} {xL : Fin n → EuclideanSpace ℝ (Fin p)}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    (hf : IsP1Feasible D xL xU s lam ω γ yR yL ξ)
    {b : ℕ} (hb : b ∈ branchNodes1 D) (i : Fin n) :
    branchErrorR (ω b) (γ b) (xL i) ≤ yR b i ∧ branchErrorL (ω b) (γ b) (xL i) ≤ yL b i := by
  refine ⟨max_le (hf.2.2.2.1 b hb i).1 (hf.1 b hb i),
    max_le (hf.2.2.2.1 b hb i).2 (hf.2.1 b hb i)⟩

/-- Replacing epigraph variables `(yR, yL)` in any feasible solution of `(P1)` by the exact branch
errors preserves feasibility and does not increase the `(P1)` objective. -/
theorem IsP1Feasible.tight_branchError {D : ℕ} (hD : 1 ≤ D)
    {xL : Fin n → EuclideanSpace ℝ (Fin p)} {c : Fin n → ClassLabel}
    {xU : Fin m → EuclideanSpace ℝ (Fin p)} {s C : ℝ} {lam : ℕ}
    {ω : ℕ → EuclideanSpace ℝ (Fin p)} {γ : ℕ → ℝ}
    {yR yL : ℕ → Fin n → ℝ} {ξ : ℝ}
    (hf : IsP1Feasible D xL xU s lam ω γ yR yL ξ) :
    let yR' : ℕ → Fin n → ℝ := fun b i ↦ branchErrorR (ω b) (γ b) (xL i)
    let yL' : ℕ → Fin n → ℝ := fun b i ↦ branchErrorL (ω b) (γ b) (xL i)
    IsP1Feasible D xL xU s lam ω γ yR' yL' ξ ∧
      p1Objective hD c C yR' yL' ξ ≤ p1Objective hD c C yR yL ξ := by
  intro yR' yL'
  refine ⟨⟨fun b _ i ↦ le_max_right 0 _, fun b _ i ↦ le_max_right 0 _,
    hf.2.2.1, fun b _ i ↦ ⟨branchErrorR_nonneg _ _ _, branchErrorL_nonneg _ _ _⟩,
    hf.2.2.2.2.1, hf.2.2.2.2.2⟩, ?_⟩
  rw [p1Objective_def, p1Objective_def]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) le_rfl
  refine (Finset.le_inf'_iff _ _).mpr fun t ht ↦ ?_
  have hle : leafErrorOfVars (fun b ↦ yR' b i) (fun b ↦ yL' b i) t ≤
      leafErrorOfVars (fun b ↦ yR b i) (fun b ↦ yL b i) t := by
    rw [leafErrorOfVars_def, leafErrorOfVars_def]
    have htL : t ∈ leafNodes1 D := classLeafNodes_subset D (c i) ht
    exact add_le_add
      (Finset.sum_le_sum fun b hb ↦
        (hf.branchError_le (rightAncestors_subset_branchNodes1 htL hb) i).1)
      (Finset.sum_le_sum fun b hb ↦
        (hf.branchError_le (leftAncestors_subset_branchNodes1 htL hb) i).2)
  exact (Finset.inf'_le
    (fun t ↦ leafErrorOfVars (fun b ↦ yR' b i) (fun b ↦ yL' b i) t) ht).trans hle

end ProblemP1

end Papers.arxiv_2401_09848
