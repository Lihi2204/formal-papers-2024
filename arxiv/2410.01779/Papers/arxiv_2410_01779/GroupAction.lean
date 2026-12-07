module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuandong Tian, "Composing Global Solutions
   to Reasoning Tasks via Algebraic Objects in Neural Nets", arXiv:2410.01779 (v4),
   https://arxiv.org/abs/2410.01779v4. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.EquiangularTightFrame.Basic
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.GroupAction.Transitive
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Extending CoGS to Group Action Prediction

This module formalizes the extension of Composing Global Solutions (CoGS) from Abelian group
multiplication to general group action prediction tasks (Appendices F, G, and H of
`arXiv:2410.01779v4`) under standard Lean axioms. Given a group $G$ acting on a state space $X$,
the prediction task maps $(g, x) \in G \times X$ to $g \cdot x \in X$.

## Main declarations

* `Papers.arxiv_2410_01779.IsTransitiveAction`: transitive group action condition on a state space
  $X$, shown equivalent to `MulAction.IsPretransitive G X`.
* `Papers.arxiv_2410_01779.actionMatrix`: the permutation representation matrix
  $R_g \in \mathbb{R}^{X \times X}$ with entries $(R_g)_{x', x} = 1$ if $g \cdot x = x'$ and $0$
  otherwise, together with `oneHot`, `actionMatrix_mulVec_oneHot`, `actionMatrix_one`,
  `actionMatrix_mul`, and `actionMatrixMonoidHom`.
* `Papers.arxiv_2410_01779.actionMatrix_eq_permMatrix`,
  `Papers.arxiv_2410_01779.actionMatrix_isPermutationMatrix`,
  `Papers.arxiv_2410_01779.actionMatrix_entry_zero_or_one`,
  `Papers.arxiv_2410_01779.actionMatrix_sum_col`,
  `Papers.arxiv_2410_01779.actionMatrix_sum_row`, and
  `Papers.arxiv_2410_01779.actionMatrix_transpose_mul_self`: canonical
  `Matrix.IsPermutationMatrix` characterization, row/column sums, and orthogonality of $R_g$.
* `Papers.arxiv_2410_01779.orbit_eq_or_disjoint` and
  `Papers.arxiv_2410_01779.iUnion_orbit_eq_univ`: partition of the state space $X$ into disjoint
  orbits under $G$.
* `Papers.arxiv_2410_01779.actionMatrix_eq_zero_of_orbit_ne`,
  `Papers.arxiv_2410_01779.orbitActionMatrix`,
  `Papers.arxiv_2410_01779.orbitActionMatrix_isPermutationMatrix`, and
  `Papers.arxiv_2410_01779.sum_orbitActionMatrix`: block-diagonality of $R_g$ across orbits and
  the orbit-restricted summation identity $\sum_{g \in G} R^{Y'}_g = \frac{|G|}{|Y'|} \mathbf{1}
  \mathbf{1}^\top$.
* `Papers.arxiv_2410_01779.sum_actionMatrix_of_isTransitive`: transitive summation formula
  $\sum_{g \in G} R_g = \frac{|G|}{|X|} \mathbf{1}\mathbf{1}^\top$.
* `Papers.arxiv_2410_01779.refMap`, `Papers.arxiv_2410_01779.refMap_eq_iff`,
  `Papers.arxiv_2410_01779.preimage_refMap_smul`,
  `Papers.arxiv_2410_01779.stateEquivQuotientStabilizer`, and
  `Papers.arxiv_2410_01779.refMapFibersEquivQuotientStabilizer`: the reference-point evaluation
  map $\iota_0(g) = g \cdot x_0$ and the bijection between its fibers (and states $X$) and left
  cosets $G / G_{x_0}$.
* `Papers.arxiv_2410_01779.refMap_mul_wellDefined`,
  `Papers.arxiv_2410_01779.stateMul`, `Papers.arxiv_2410_01779.TransitiveStateGroup`, and
  `Papers.arxiv_2410_01779.stateGroupMulEquiv`: well-definedness of coset multiplication when the
  stabilizer $G_{x_0}$ is normal, the induced state multiplication on $X$, and the group isomorphism
  $X \cong G / G_{x_0}$.
* `Papers.arxiv_2410_01779.smul_eq_stateMul_of_mem_preimage`: equivalence between the group action
  $g \cdot x'$ and state multiplication $x \cdot x'$ whenever $g \in \iota_0^{-1}(x)$.
* `Papers.arxiv_2410_01779.liftMatrix` and
  `Papers.arxiv_2410_01779.liftMatrix_transpose_mul_self`: the lifting matrix
  $P_0 \in \mathbb{R}^{G \times X}$ with $(P_0)_{g, x} = 1$ for $g \in \iota_0^{-1}(x)$ and its
  column orthogonality $P_0^\top P_0 = |G_{x_0}| I_X$, together with the orthogonal in-graph /
  out-of-graph weight decomposition.
* `Papers.arxiv_2410_01779.C4MainComponent`, `Papers.arxiv_2410_01779.C4Component`,
  `Papers.arxiv_2410_01779.C4FullSpace`, and
  `Papers.arxiv_2410_01779.c4FullSpace_sum_orbitActionMatrix`: the $6$-state Figure 6 $C_4$
  action decomposing into disjoint $4$-state and $2$-state orbits.

## Source correspondence

* Appendix F (`sec:extension-to-group-action-pred`, `neurips2025.tex:883-916`):
  - Definition 9 (Transitive group action, lines 891-893) -> `IsTransitiveAction`,
    `isTransitiveAction_iff_isPretransitive`.
  - Theorem 7 ($X \cong G / G_{x_0}$, `thm:y-struct`, lines 905-908) -> `TransitiveStateGroup`,
    `stateGroupMulEquiv`.
  - Lifting decomposition (`neurips2025.tex:910-915`) -> `liftMatrix`,
    `liftMatrix_transpose_mul_self`, `liftMatrix_mulVec_dotProduct_outOfGraphWeight_eq_zero`.
  - Figure 6 (`fig:graph-decomposition`, line 897) -> concrete $C_4$ benchmark on the $4$-state
    regular component `C4MainComponent`, $2$-state component `C4Component`, and $6$-state
    disjoint union `C4FullSpace` (`c4FullSpace_disjoint_orbits`,
    `c4FullSpace_actionMatrix_block_diagonal`).
* Appendix G (`neurips2025.tex:917-981`) & Appendix H (`neurips2025.tex:983-1021`):
  - Permutation representation $R_g$ (lines 918-920) -> `actionMatrix`, `oneHot`,
    `actionMatrix_mulVec_oneHot`, `actionMatrix_one`, `actionMatrix_mul`, `actionMatrixMonoidHom`.
  - Lemma 7 (`structrg`, lines 921-923, 984-991) -> `Matrix.IsPermutationMatrix`,
    `actionMatrix_eq_permMatrix`, `actionMatrix_isPermutationMatrix`,
    `actionMatrix_entry_zero_or_one`, `actionMatrix_sum_col`, `actionMatrix_sum_row`,
    `actionMatrix_transpose_mul_self`.
  - Lemma 8 (`lemma:summation_rg`, lines 925-928, 993-996) ->
    `sum_actionMatrix_of_isTransitive`, `sum_actionMatrix`.
  - Lemma 9 (`cosetmapping`, lines 932-934, 998-1012) -> `refMap`, `refMap_eq_iff`,
    `preimage_refMap_smul`, `stateEquivQuotientStabilizer`,
    `refMapFibersEquivQuotientStabilizer`.
  - Lemma 10 (`uniqymul`, lines 936-938) -> `refMap_mul_quotient_wellDefined`,
    `refMap_mul_wellDefined`.
  - Definition 10 (`def:y-mul`, lines 940-943) -> `stateMul`, `stateMul_smul`,
    `stateMul_one_left`, `stateMul_one_right`, `stateMul_assoc`.
  - Lemma 11 (`lemma:relyg`, lines 945-948, 1014-1021) -> `smul_eq_stateMul_of_mem_preimage`,
    `smul_eq_stateMul_refMap`.
  - Unlabelled Orbit Partition Lemma (lines 957-959) -> `orbit_eq_or_disjoint`,
    `iUnion_orbit_eq_univ`.
  - Lemma 12 (`lemma:direct-sum-group-action`, lines 962-981) ->
    `actionMatrix_eq_zero_of_orbit_ne`, `orbitActionMatrix`,
    `orbitActionMatrix_isPermutationMatrix`, `card_stabilizer_eq_of_mem_orbit`,
    `sum_orbitActionMatrix`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Pointwise

namespace Papers.arxiv_2410_01779

/-- Scoped finite-type instance on any $G$-orbit in a finite state space $X$. -/
noncomputable scoped instance instFintypeOrbit {G X : Type*} [SMul G X] [Fintype X] (y₀ : X) :
    Fintype (MulAction.orbit G y₀) := by
  classical
  infer_instance

/-- Scoped finite-type instance on any stabilizer subgroup $G_{y_0}$ of a finite group $G$. -/
noncomputable scoped instance instFintypeStabilizer {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] (y₀ : X) :
    Fintype (MulAction.stabilizer G y₀) := by
  classical
  infer_instance

/-! ### 1. Transitive Group Actions -/

/-- A group action of `G` on a state space `X` is transitive if for every pair of states
`x₁, x₂ : X`, there exists a group element `g : G` such that `g • x₁ = x₂`. -/
def IsTransitiveAction (G X : Type*) [SMul G X] : Prop :=
  ∀ x₁ x₂ : X, ∃ g : G, g • x₁ = x₂

lemma isTransitiveAction_def (G X : Type*) [SMul G X] :
    IsTransitiveAction G X ↔ ∀ x₁ x₂ : X, ∃ g : G, g • x₁ = x₂ :=
  Iff.rfl

/-- `IsTransitiveAction G X` is equivalent to Mathlib's `MulAction.IsPretransitive G X`. -/
@[simp, grind =]
lemma isTransitiveAction_iff_isPretransitive (G X : Type*) [SMul G X] :
    IsTransitiveAction G X ↔ MulAction.IsPretransitive G X :=
  ⟨fun h => ⟨h⟩, fun h => h.exists_smul_eq⟩

lemma IsTransitiveAction.isPretransitive {G X : Type*} [SMul G X]
    (h : IsTransitiveAction G X) : MulAction.IsPretransitive G X :=
  (isTransitiveAction_iff_isPretransitive G X).mp h

lemma isTransitiveAction_of_isPretransitive (G X : Type*) [SMul G X]
    [MulAction.IsPretransitive G X] : IsTransitiveAction G X :=
  (isTransitiveAction_iff_isPretransitive G X).mpr inferInstance

/-! ### 2. Permutation Matrix Representation and Structure of $R_g$ -/

/-- The permutation representation matrix $R_g \in \mathbb{R}^{X \times X}$ of an action element
`g : G` on `X`, defined by $(R_g)_{x', x} = 1$ if $g \cdot x = x'$ and $0$ otherwise. -/
def actionMatrix (G : Type*) {X : Type*} [SMul G X] [DecidableEq X] (g : G) :
    Matrix X X ℝ :=
  fun x' x => if g • x = x' then 1 else 0

lemma actionMatrix_def (G : Type*) {X : Type*} [SMul G X] [DecidableEq X] (g : G) :
    actionMatrix G (X := X) g = fun x' x => if g • x = x' then 1 else 0 :=
  rfl

@[simp, grind =]
lemma actionMatrix_apply {G X : Type*} [SMul G X] [DecidableEq X]
    (g : G) (x' x : X) :
    actionMatrix G g x' x = if g • x = x' then 1 else 0 :=
  rfl

/-- The one-hot standard basis vector $e_x \in \mathbb{R}^X$ associated with a state `x : X`. -/
def oneHot {X : Type*} [DecidableEq X] (x : X) : X → ℝ :=
  fun x' => if x' = x then 1 else 0

lemma oneHot_def {X : Type*} [DecidableEq X] (x : X) :
    oneHot x = fun x' => if x' = x then 1 else 0 :=
  rfl

@[simp, grind =]
lemma oneHot_apply {X : Type*} [DecidableEq X] (x x' : X) :
    oneHot x x' = if x' = x then 1 else 0 :=
  rfl

lemma oneHot_self {X : Type*} [DecidableEq X] (x : X) :
    oneHot x x = 1 := by
  simp

lemma oneHot_ne {X : Type*} [DecidableEq X] {x x' : X} (h : x' ≠ x) :
    oneHot x x' = 0 := by
  simp [h]

/-- Multiplying the permutation representation matrix $R_g$ by the one-hot vector $e_x$ produces
the one-hot vector $e_{g \cdot x}$. -/
@[simp]
lemma actionMatrix_mulVec_oneHot {G X : Type*} [SMul G X] [Fintype X] [DecidableEq X]
    (g : G) (x : X) :
    (actionMatrix G g).mulVec (oneHot x) = oneHot (g • x) := by
  ext x'
  simp only [Matrix.mulVec, dotProduct, actionMatrix_apply, oneHot_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : g • x = x'
  · simp [h]
  · have h' : x' ≠ g • x := Ne.symm h
    simp [h, h']

/-- The identity element $1 \in G$ acts as the identity matrix $R_1 = I_X$. -/
@[simp]
lemma actionMatrix_one {G X : Type*} [Monoid G] [MulAction G X] [DecidableEq X] :
    (actionMatrix G (1 : G) : Matrix X X ℝ) = 1 := by
  ext x' x
  simp only [actionMatrix_apply, one_smul, Matrix.one_apply]
  by_cases h : x = x'
  · subst h; simp
  · have h' : x' ≠ x := Ne.symm h
    simp [h, h']

/-- The permutation matrix representation respects group multiplication: $R_{g h} = R_g R_h$. -/
@[simp]
lemma actionMatrix_mul {G X : Type*} [Monoid G] [MulAction G X] [Fintype X] [DecidableEq X]
    (g h : G) :
    (actionMatrix G (g * h) : Matrix X X ℝ) = actionMatrix G g * actionMatrix G h := by
  ext x' x
  simp only [actionMatrix_apply, Matrix.mul_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_smul]

/-- The permutation representation $g \mapsto R_g$ bundled as a monoid homomorphism
$G \to \mathbb{R}^{X \times X}$. -/
def actionMatrixMonoidHom (G X : Type*) [Monoid G] [MulAction G X] [Fintype X] [DecidableEq X] :
    G →* Matrix X X ℝ where
  toFun := actionMatrix G
  map_one' := actionMatrix_one
  map_mul' := actionMatrix_mul

@[simp]
lemma actionMatrixMonoidHom_apply {G X : Type*} [Monoid G] [MulAction G X]
    [Fintype X] [DecidableEq X] (g : G) :
    actionMatrixMonoidHom G X g = actionMatrix G g :=
  rfl

/-- Every permutation representation matrix $R_g \in \mathbb{R}^{X \times X}$ equals the
canonical permutation matrix of `(MulAction.toPerm g)⁻¹`. -/
lemma actionMatrix_eq_permMatrix {G X : Type*} [Group G] [MulAction G X] [DecidableEq X] (g : G) :
    (actionMatrix G g : Matrix X X ℝ) = ((MulAction.toPerm g)⁻¹).permMatrix ℝ := by
  ext x' x
  simp only [actionMatrix_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq]
  by_cases h : g • x = x'
  · have h' : g⁻¹ • x' = x := by rw [← h, inv_smul_smul]
    simp [h, h']
  · have h' : g⁻¹ • x' ≠ x := fun hx => h (by rw [← hx, smul_inv_smul])
    simp [h, h']

/-- Every entry of the representation matrix $R_g$ lies in $\{0, 1\}$. -/
lemma actionMatrix_entry_zero_or_one {G X : Type*} [SMul G X] [DecidableEq X] (g : G) (i j : X) :
    actionMatrix G g i j = 0 ∨ actionMatrix G g i j = 1 := by
  simp only [actionMatrix_apply]
  split_ifs <;> simp

/-- Every column of the representation matrix $R_g$ sums to $1$ ($\mathbf{1}^\top R_g =
\mathbf{1}^\top$). -/
lemma actionMatrix_sum_col {G X : Type*} [SMul G X] [Fintype X] [DecidableEq X] (g : G) (j : X) :
    ∑ i : X, actionMatrix G g i j = 1 := by
  simp [actionMatrix_apply]

/-- Every row of the representation matrix $R_g$ sums to $1$ ($R_g \mathbf{1} = \mathbf{1}$). -/
lemma actionMatrix_sum_row {G X : Type*} [Group G] [MulAction G X] [Fintype X] [DecidableEq X]
    (g : G) (i : X) :
    ∑ j : X, actionMatrix G g i j = 1 := by
  have hsum : (∑ j : X, if g • j = i then (1 : ℝ) else 0) =
      ∑ j : X, if j = g⁻¹ • i then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : g • j = i
    · have h' : j = g⁻¹ • i := by rw [← h, inv_smul_smul]
      simp [h']
    · have h' : j ≠ g⁻¹ • i := fun hj => h (by rw [hj, smul_inv_smul])
      simp [h, h']
  simp [actionMatrix_apply, hsum]

/-- For any $g \in G$, the representation matrix $R_g$ is a permutation matrix in the canonical
`Matrix.IsPermutationMatrix` sense. -/
lemma actionMatrix_isPermutationMatrix {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq X] (g : G) :
    Matrix.IsPermutationMatrix (actionMatrix G g : Matrix X X ℝ) :=
  ⟨(MulAction.toPerm g)⁻¹, actionMatrix_eq_permMatrix g⟩

/-- The transpose of $R_g$ equals the representation matrix $R_{g^{-1}}$ of the inverse element. -/
lemma actionMatrix_transpose {G X : Type*} [Group G] [MulAction G X] [DecidableEq X] (g : G) :
    (actionMatrix G g : Matrix X X ℝ)ᵀ = actionMatrix G g⁻¹ := by
  ext x' x
  simp only [Matrix.transpose_apply, actionMatrix_apply]
  by_cases h : g • x' = x
  · have h' : g⁻¹ • x = x' := by rw [← h, inv_smul_smul]
    simp [h, h']
  · have h' : g⁻¹ • x ≠ x' := by
      intro hx
      apply h
      rw [← hx, smul_inv_smul]
    simp [h, h']

/-- Every representation matrix $R_g$ is orthogonal: $R_g^\top R_g = I_X$. -/
@[simp]
lemma actionMatrix_transpose_mul_self {G X : Type*} [Group G] [MulAction G X]
    [Fintype X] [DecidableEq X] (g : G) :
    (actionMatrix G g : Matrix X X ℝ)ᵀ * actionMatrix G g = 1 := by
  rw [actionMatrix_transpose, ← actionMatrix_mul, inv_mul_cancel, actionMatrix_one]

/-- Every representation matrix $R_g$ satisfies $R_g R_g^\top = I_X$. -/
@[simp]
lemma actionMatrix_mul_transpose_self {G X : Type*} [Group G] [MulAction G X]
    [Fintype X] [DecidableEq X] (g : G) :
    (actionMatrix G g : Matrix X X ℝ) * (actionMatrix G g)ᵀ = 1 := by
  rw [actionMatrix_transpose, ← actionMatrix_mul, mul_inv_cancel, actionMatrix_one]

/-! ### 3. Orbit Partition and Block-Diagonal Decomposition of $R_g$ -/

/-- For any two states $y, y' \in X$, their $G$-orbits are either identical or disjoint. -/
lemma orbit_eq_or_disjoint {G X : Type*} [Group G] [MulAction G X] (y y' : X) :
    MulAction.orbit G y = MulAction.orbit G y' ∨
      Disjoint (MulAction.orbit G y) (MulAction.orbit G y') := by
  by_cases h : MulAction.orbit G y = MulAction.orbit G y'
  · exact Or.inl h
  · refine Or.inr (Set.disjoint_left.mpr fun z hzy hzy' => h ?_)
    have hy : MulAction.orbit G z = MulAction.orbit G y :=
      MulAction.orbit_eq_iff.mpr hzy
    have hy' : MulAction.orbit G z = MulAction.orbit G y' :=
      MulAction.orbit_eq_iff.mpr hzy'
    exact hy.symm.trans hy'

/-- The union of all $G$-orbits over $y \in X$ covers the entire state space $X$. -/
lemma iUnion_orbit_eq_univ {G X : Type*} [Monoid G] [MulAction G X] :
    (⋃ y : X, MulAction.orbit G y) = Set.univ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  exact ⟨x, MulAction.mem_orbit_self x⟩

/-- Block-diagonality of $R_g$ across distinct orbits: if $y_1$ and $y_2$ belong to distinct
$G$-orbits, then $(R_g)_{y_1, y_2} = 0$. -/
lemma actionMatrix_eq_zero_of_orbit_ne {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (g : G) {y₁ y₂ : X} (h : MulAction.orbit G y₁ ≠ MulAction.orbit G y₂) :
    actionMatrix G g y₁ y₂ = 0 := by
  simp only [actionMatrix_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  intro hgy
  apply h
  rw [← hgy, MulAction.orbit_smul]

/-- The restriction $R^{Y'}_g$ of the permutation representation matrix $R_g$ to the orbit
$Y' = G \cdot y_0$. -/
def orbitActionMatrix (G : Type*) {X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (y₀ : X) (g : G) :
    Matrix (MulAction.orbit G y₀) (MulAction.orbit G y₀) ℝ :=
  fun x' x => actionMatrix G g x'.1 x.1

lemma orbitActionMatrix_def (G : Type*) {X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (y₀ : X) (g : G) :
    orbitActionMatrix G y₀ g = fun x' x => actionMatrix G g x'.1 x.1 :=
  rfl

@[simp, grind =]
lemma orbitActionMatrix_apply {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (y₀ : X) (g : G) (x' x : MulAction.orbit G y₀) :
    orbitActionMatrix G y₀ g x' x = actionMatrix G g x'.1 x.1 :=
  rfl

/-- The orbit-restricted matrix `orbitActionMatrix G y₀ g` coincides with `actionMatrix G g`
for the induced action of `G` on the subtype `MulAction.orbit G y₀`. -/
lemma orbitActionMatrix_eq_actionMatrix {G X : Type*} [Group G] [MulAction G X] [DecidableEq X]
    (y₀ : X) (g : G) :
    orbitActionMatrix G y₀ g = actionMatrix G (X := MulAction.orbit G y₀) g := by
  ext x' x
  simp [orbitActionMatrix_apply, actionMatrix_apply, Subtype.ext_iff]

/-- For every orbit $Y' = G \cdot y_0$ and group element $g \in G$, the orbit-restricted matrix
$R^{Y'}_g$ is a permutation matrix in the canonical `Matrix.IsPermutationMatrix` sense. -/
lemma orbitActionMatrix_isPermutationMatrix {G X : Type*} [Group G] [MulAction G X]
    [DecidableEq X] (y₀ : X) (g : G) :
    Matrix.IsPermutationMatrix (orbitActionMatrix G y₀ g) := by
  rw [orbitActionMatrix_eq_actionMatrix]
  exact actionMatrix_isPermutationMatrix g

/-- All elements in the same $G$-orbit have conjugate stabilizers of equal cardinality. -/
lemma card_stabilizer_eq_of_mem_orbit {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    {y₁ y₂ : X} (h : y₂ ∈ MulAction.orbit G y₁) :
    Fintype.card (MulAction.stabilizer G y₁) = Fintype.card (MulAction.stabilizer G y₂) := by
  rcases h with ⟨g, hg⟩
  exact Fintype.card_congr (MulAction.stabilizerEquivStabilizer hg.symm).toEquiv

/-- For any states $y, y'$ with $y'$ in the orbit of $y$, the number of group elements mapping
$y$ to $y'$ equals the cardinality of the stabilizer $G_y$. -/
lemma card_filter_smul_eq_card_stabilizer {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] [DecidableEq X] {y y' : X} (h : y' ∈ MulAction.orbit G y) :
    (Finset.univ.filter fun g : G => g • y = y').card =
      Fintype.card (MulAction.stabilizer G y) := by
  rcases h with ⟨g₀, rfl⟩
  have hcard : Fintype.card (MulAction.stabilizer G y) =
      (Finset.univ.filter fun g : G => g • y = y).card := by
    rw [← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun _ => MulAction.mem_stabilizer_iff)
  rw [hcard]
  refine Finset.card_bij (fun g _ => g₀⁻¹ * g) ?_ ?_ ?_
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [mul_smul, hg, inv_smul_smul]
  · intro g₁ _ g₂ _ hEq
    exact mul_left_cancel hEq
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨g₀ * k, ?_, by simp⟩
    rw [mul_smul, hk]

/-- Summation of the orbit-restricted representation matrices $R^{Y'}_g$ over $g \in G$:
$\sum_{g \in G} R^{Y'}_g = \frac{|G|}{|Y'|} \mathbf{1}\mathbf{1}^\top$. -/
lemma sum_orbitActionMatrix {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    [Fintype X] [DecidableEq X] (y₀ : X) :
    ∑ g : G, orbitActionMatrix G y₀ g =
      ((Fintype.card G : ℝ) / (Fintype.card (MulAction.orbit G y₀) : ℝ)) •
        (Matrix.allOnesMatrix (MulAction.orbit G y₀) (MulAction.orbit G y₀) :
          Matrix (MulAction.orbit G y₀) (MulAction.orbit G y₀) ℝ) := by
  ext x' x
  simp only [Matrix.sum_apply, orbitActionMatrix_apply, actionMatrix_apply, Matrix.smul_apply,
    Matrix.allOnesMatrix_apply, smul_eq_mul, mul_one, Finset.sum_boole]
  have hx' : x'.1 ∈ MulAction.orbit G x.1 := by
    have h1 : MulAction.orbit G x.1 = MulAction.orbit G y₀ :=
      MulAction.orbit_eq_iff.mpr x.2
    rw [h1]
    exact x'.2
  rw [card_filter_smul_eq_card_stabilizer hx',
    ← card_stabilizer_eq_of_mem_orbit x.2]
  have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G y₀
  have hne_orb : Nonempty (MulAction.orbit G y₀) := ⟨⟨y₀, MulAction.mem_orbit_self y₀⟩⟩
  have hpos : (Fintype.card (MulAction.orbit G y₀) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [eq_div_iff hpos, ← Nat.cast_mul, mul_comm, horb]

/-! ### 4. Summation of $R_g$ for Transitive Group Actions -/

/-- When the group action of $G$ on $X$ is transitive (`[MulAction.IsPretransitive G X]`),
summing the representation matrices over all $g \in G$ yields
$\sum_{g \in G} R_g = \frac{|G|}{|X|} \mathbf{1}\mathbf{1}^\top$. -/
lemma sum_actionMatrix {G X : Type*} [Group G] [Fintype G] [MulAction G X]
    [MulAction.IsPretransitive G X] [Fintype X] [DecidableEq X] :
    ∑ g : G, (actionMatrix G g : Matrix X X ℝ) =
      ((Fintype.card G : ℝ) / (Fintype.card X : ℝ)) •
        (Matrix.allOnesMatrix X X : Matrix X X ℝ) := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have : Nonempty X := ⟨x₀⟩
    ext x' x
    simp only [Matrix.sum_apply, actionMatrix_apply, Matrix.smul_apply, Matrix.allOnesMatrix_apply,
      smul_eq_mul, mul_one, Finset.sum_boole]
    have hx' : x' ∈ MulAction.orbit G x := by
      rw [MulAction.orbit_eq_univ G x]
      exact Set.mem_univ x'
    have hxx₀ : x ∈ MulAction.orbit G x₀ := by
      rw [MulAction.orbit_eq_univ G x₀]
      exact Set.mem_univ x
    rw [card_filter_smul_eq_card_stabilizer hx',
      ← card_stabilizer_eq_of_mem_orbit hxx₀]
    have hcard_orb : Fintype.card (MulAction.orbit G x₀) = Fintype.card X := by
      refine Fintype.card_congr ?_
      exact (Set.equivOfEq (MulAction.orbit_eq_univ G x₀)).trans (Equiv.Set.univ X)
    have horb := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G x₀
    rw [hcard_orb] at horb
    have hpos : (Fintype.card X : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [eq_div_iff hpos, ← Nat.cast_mul, mul_comm, horb]
  · have : IsEmpty X := not_nonempty_iff.mp hne
    ext x'
    exact IsEmpty.elim inferInstance x'

/-- Transitive summation formula for $R_g$ stated under `IsTransitiveAction G X`:
$\sum_{g \in G} R_g = \frac{|G|}{|X|} \mathbf{1}\mathbf{1}^\top$. -/
lemma sum_actionMatrix_of_isTransitive {G X : Type*} [Group G] [Fintype G]
    [MulAction G X] [Fintype X] [DecidableEq X] (h : IsTransitiveAction G X) :
    ∑ g : G, (actionMatrix G g : Matrix X X ℝ) =
      ((Fintype.card G : ℝ) / (Fintype.card X : ℝ)) •
        (Matrix.allOnesMatrix X X : Matrix X X ℝ) := by
  have : MulAction.IsPretransitive G X := h.isPretransitive
  exact sum_actionMatrix

/-! ### 5. Reference-Point Coset Mapping $\iota_0$, State Multiplication, and Isomorphism -/

/-- The reference-point mapping $\iota_0 : G \to X$ defined by $\iota_0(g) = g \cdot x_0$ for a
chosen base state $x_0 \in X$. -/
@[reducible]
def refMap (G : Type*) {X : Type*} [SMul G X] (x₀ : X) (g : G) : X :=
  g • x₀

lemma refMap_def (G : Type*) {X : Type*} [SMul G X] (x₀ : X) (g : G) :
    refMap G x₀ g = g • x₀ :=
  rfl

@[simp, grind =]
lemma refMap_apply {G X : Type*} [SMul G X] (x₀ : X) (g : G) :
    refMap G x₀ g = g • x₀ :=
  rfl

lemma refMap_one {G X : Type*} [Monoid G] [MulAction G X] (x₀ : X) :
    refMap G x₀ (1 : G) = x₀ :=
  one_smul G x₀

lemma refMap_mul {G X : Type*} [Monoid G] [MulAction G X] (x₀ : X) (g h : G) :
    refMap G x₀ (g * h) = g • refMap G x₀ h :=
  mul_smul g h x₀

/-- Two group elements $g, h \in G$ have the same image under $\iota_0$ if and only if
$g^{-1} h$ belongs to the stabilizer $G_{x_0}$. -/
lemma refMap_eq_iff {G X : Type*} [Group G] [MulAction G X] (x₀ : X) (g h : G) :
    refMap G x₀ g = refMap G x₀ h ↔ g⁻¹ * h ∈ MulAction.stabilizer G x₀ := by
  rw [refMap_apply, refMap_apply, MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- Two group elements $g, h \in G$ have the same image under $\iota_0$ if and only if they
determine the same left coset in $G / G_{x_0}$. -/
lemma refMap_eq_iff_quotientGroup_mk_eq {G X : Type*} [Group G] [MulAction G X]
    (x₀ : X) (g h : G) :
    refMap G x₀ g = refMap G x₀ h ↔
      (QuotientGroup.mk g : G ⧸ MulAction.stabilizer G x₀) = QuotientGroup.mk h := by
  rw [refMap_eq_iff, QuotientGroup.eq]

/-- The preimage fiber $\iota_0^{-1}(\{g \cdot x_0\})$ coincides with the left coset
$g G_{x_0}$. -/
lemma preimage_refMap_smul {G X : Type*} [Group G] [MulAction G X] (x₀ : X) (g : G) :
    (refMap G x₀) ⁻¹' {g • x₀} = g • (MulAction.stabilizer G x₀ : Set G) := by
  ext h
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  change refMap G x₀ h = refMap G x₀ g ↔ h ∈ g • (MulAction.stabilizer G x₀ : Set G)
  rw [eq_comm, refMap_eq_iff, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]

/-- For a transitive action of $G$ on $X$, the state space $X$ is in canonical bijection with the
quotient $G / G_{x_0}$ of left cosets of the stabilizer $G_{x_0}$. -/
noncomputable def stateEquivQuotientStabilizer {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) :
    X ≃ G ⧸ MulAction.stabilizer G x₀ :=
  (Equiv.ofBijective (MulAction.ofQuotientStabilizer G x₀)
    ⟨MulAction.injective_ofQuotientStabilizer G x₀, fun x => by
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
      exact ⟨QuotientGroup.mk g, rfl⟩⟩).symm

@[simp]
lemma stateEquivQuotientStabilizer_symm_mk {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) (g : G) :
    (stateEquivQuotientStabilizer x₀).symm (QuotientGroup.mk g) = g • x₀ :=
  rfl

@[simp]
lemma stateEquivQuotientStabilizer_smul {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) (g : G) :
    stateEquivQuotientStabilizer x₀ (g • x₀) = QuotientGroup.mk g := by
  apply (stateEquivQuotientStabilizer x₀).symm.injective
  simp

@[simp]
lemma stateEquivQuotientStabilizer_self {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) :
    stateEquivQuotientStabilizer (G := G) x₀ x₀ = QuotientGroup.mk 1 := by
  simpa using stateEquivQuotientStabilizer_smul x₀ (1 : G)

/-- The collection of preimage fibers $\{\iota_0^{-1}(\{x\})\}_{x \in X}$ is in canonical bijection
with the state space $X$. -/
noncomputable def stateEquivRefMapFibers {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) :
    X ≃ {S : Set G | ∃ x : X, S = (refMap G x₀) ⁻¹' {x}} :=
  Equiv.ofBijective
    (fun x => ⟨(refMap G x₀) ⁻¹' {x}, ⟨x, rfl⟩⟩)
    ⟨fun x₁ x₂ h => by
      have hset : (refMap G x₀) ⁻¹' {x₁} = (refMap G x₀) ⁻¹' {x₂} := Subtype.ext_iff.mp h
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x₁
      have hg : g ∈ (refMap G x₀) ⁻¹' {g • x₀} := rfl
      rw [hset] at hg
      exact hg,
     fun ⟨S, x, hS⟩ => ⟨x, Subtype.ext hS.symm⟩⟩

/-- Canonical bijection between the preimage fibers $\{\iota_0^{-1}(\{x\})\}_{x \in X}$ and the
left cosets $G / G_{x_0}$ of the stabilizer $G_{x_0}$. -/
noncomputable def refMapFibersEquivQuotientStabilizer {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) :
    {S : Set G | ∃ x : X, S = (refMap G x₀) ⁻¹' {x}} ≃ G ⧸ MulAction.stabilizer G x₀ :=
  (stateEquivRefMapFibers x₀).symm.trans (stateEquivQuotientStabilizer x₀)

@[simp]
lemma refMapFibersEquivQuotientStabilizer_apply_smul {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) (g : G) :
    refMapFibersEquivQuotientStabilizer x₀
      ⟨(refMap G x₀) ⁻¹' {g • x₀}, ⟨g • x₀, rfl⟩⟩ = QuotientGroup.mk g := by
  change stateEquivQuotientStabilizer x₀
    ((stateEquivRefMapFibers x₀).symm ((stateEquivRefMapFibers x₀) (g • x₀))) =
    QuotientGroup.mk g
  simp

/-- Uniqueness of the multiplication coset: when the stabilizer $G_{x_0}$ is a normal subgroup of
$G$, for any $g_1, g_1' \in \iota_0^{-1}(x_1)$ and $g_2, g_2' \in \iota_0^{-1}(x_2)$, the products
$g_1 g_2$ and $g_1' g_2'$ determine the same coset in $G / G_{x_0}$. -/
lemma refMap_mul_quotient_wellDefined {G X : Type*} [Group G] [MulAction G X]
    (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    {x₁ x₂ : X} {g₁ g₁' g₂ g₂' : G}
    (hg₁ : refMap G x₀ g₁ = x₁) (hg₁' : refMap G x₀ g₁' = x₁)
    (hg₂ : refMap G x₀ g₂ = x₂) (hg₂' : refMap G x₀ g₂' = x₂) :
    (QuotientGroup.mk (g₁ * g₂) : G ⧸ MulAction.stabilizer G x₀) =
      QuotientGroup.mk (g₁' * g₂') := by
  have h₁ : (QuotientGroup.mk g₁ : G ⧸ MulAction.stabilizer G x₀) = QuotientGroup.mk g₁' :=
    (refMap_eq_iff_quotientGroup_mk_eq x₀ g₁ g₁').mp (hg₁.trans hg₁'.symm)
  have h₂ : (QuotientGroup.mk g₂ : G ⧸ MulAction.stabilizer G x₀) = QuotientGroup.mk g₂' :=
    (refMap_eq_iff_quotientGroup_mk_eq x₀ g₂ g₂').mp (hg₂.trans hg₂'.symm)
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, h₁, h₂]

/-- When $G_{x_0}$ is a normal subgroup of $G$, the image $\iota_0(g_1 g_2)$ depends only on
$x_1 = \iota_0(g_1)$ and $x_2 = \iota_0(g_2)$. -/
lemma refMap_mul_wellDefined {G X : Type*} [Group G] [MulAction G X]
    (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    {x₁ x₂ : X} {g₁ g₁' g₂ g₂' : G}
    (hg₁ : refMap G x₀ g₁ = x₁) (hg₁' : refMap G x₀ g₁' = x₁)
    (hg₂ : refMap G x₀ g₂ = x₂) (hg₂' : refMap G x₀ g₂' = x₂) :
    refMap G x₀ (g₁ * g₂) = refMap G x₀ (g₁' * g₂') :=
  (refMap_eq_iff_quotientGroup_mk_eq x₀ (g₁ * g₂) (g₁' * g₂')).mpr
    (refMap_mul_quotient_wellDefined x₀ hg₁ hg₁' hg₂ hg₂')

/-- The state multiplication operation $X \times X \to X$ induced by a transitive group action with
normal stabilizer $G_{x_0}$, satisfying $(g_1 \cdot x_0) \cdot (g_2 \cdot x_0) = (g_1 g_2) \cdot
x_0$. -/
noncomputable def stateMul {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x₁ x₂ : X) : X :=
  (stateEquivQuotientStabilizer (G := G) x₀).symm
    (stateEquivQuotientStabilizer (G := G) x₀ x₁ *
      stateEquivQuotientStabilizer (G := G) x₀ x₂)

lemma stateMul_def {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x₁ x₂ : X) :
    stateMul (G := G) x₀ x₁ x₂ =
      (stateEquivQuotientStabilizer (G := G) x₀).symm
        (stateEquivQuotientStabilizer (G := G) x₀ x₁ *
          stateEquivQuotientStabilizer (G := G) x₀ x₂) :=
  rfl

/-- State multiplication on orbit elements acts by multiplying their group representatives:
$(g_1 \cdot x_0) \cdot (g_2 \cdot x_0) = (g_1 g_2) \cdot x_0$. -/
@[simp]
lemma stateMul_smul {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (g₁ g₂ : G) :
    stateMul (G := G) x₀ (g₁ • x₀) (g₂ • x₀) = (g₁ * g₂) • x₀ := by
  simp [stateMul, ← QuotientGroup.mk_mul]

/-- The reference point $x_0$ is the left identity element for state multiplication. -/
@[simp]
lemma stateMul_one_left {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x : X) :
    stateMul (G := G) x₀ x₀ x = x := by
  simp [stateMul, QuotientGroup.mk_one]

/-- The reference point $x_0$ is the right identity element for state multiplication. -/
@[simp]
lemma stateMul_one_right {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x : X) :
    stateMul (G := G) x₀ x x₀ = x := by
  simp [stateMul, QuotientGroup.mk_one]

/-- State multiplication on $X$ is associative. -/
lemma stateMul_assoc {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x₁ x₂ x₃ : X) :
    stateMul (G := G) x₀ (stateMul (G := G) x₀ x₁ x₂) x₃ =
      stateMul (G := G) x₀ x₁ (stateMul (G := G) x₀ x₂ x₃) := by
  simp [stateMul, mul_assoc]

/-- The state inverse operation on $X$ with respect to base point $x_0$. -/
noncomputable def stateInv {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x : X) : X :=
  (stateEquivQuotientStabilizer (G := G) x₀).symm
    (stateEquivQuotientStabilizer (G := G) x₀ x)⁻¹

@[simp]
lemma stateInv_smul {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (g : G) :
    stateInv (G := G) x₀ (g • x₀) = g⁻¹ • x₀ := by
  simp [stateInv, ← QuotientGroup.mk_inv]

@[simp]
lemma stateMul_left_inv {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x : X) :
    stateMul (G := G) x₀ (stateInv (G := G) x₀ x) x = x₀ := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  simp

@[simp]
lemma stateMul_right_inv {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x : X) :
    stateMul (G := G) x₀ x (stateInv (G := G) x₀ x) = x₀ := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x₀ x
  simp

/-- Type wrapper equipping a transitive state space $X$ with the group structure induced by
a base point $x_0 \in X$ with normal stabilizer $G_{x_0} \trianglelefteq G$. -/
def TransitiveStateGroup {_G : Type*} (X : Type*) (_x₀ : X) : Type _ :=
  X

/-- Conversion from `X` to `TransitiveStateGroup X x₀`. -/
def toTransitiveStateGroup {G : Type*} {X : Type*} (x₀ : X) (x : X) :
    TransitiveStateGroup (_G := G) X x₀ :=
  x

/-- Conversion from `TransitiveStateGroup X x₀` back to `X`. -/
def ofTransitiveStateGroup {G : Type*} {X : Type*} {x₀ : X}
    (x : TransitiveStateGroup (_G := G) X x₀) : X :=
  x

noncomputable instance instGroupTransitiveStateGroup {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal] :
    Group (TransitiveStateGroup (_G := G) X x₀) where
  mul := stateMul (G := G) (X := X) x₀
  one := (x₀ : X)
  inv := stateInv (G := G) (X := X) x₀
  mul_assoc := stateMul_assoc (G := G) (X := X) x₀
  one_mul := stateMul_one_left (G := G) (X := X) x₀
  mul_one := stateMul_one_right (G := G) (X := X) x₀
  inv_mul_cancel := stateMul_left_inv (G := G) (X := X) x₀

@[simp]
lemma transitiveStateGroup_one {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal] :
    ofTransitiveStateGroup (1 : TransitiveStateGroup (_G := G) X x₀) = x₀ :=
  rfl

@[simp]
lemma transitiveStateGroup_mul {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x₁ x₂ : TransitiveStateGroup (_G := G) X x₀) :
    ofTransitiveStateGroup (x₁ * x₂) =
      stateMul (G := G) x₀ (ofTransitiveStateGroup x₁) (ofTransitiveStateGroup x₂) :=
  rfl

/-- If the stabilizer $G_{x_0}$ is a normal subgroup of $G$, then the transitive state space $X$
equipped with `stateMul` is isomorphic as a group to the quotient group $G / G_{x_0}$. -/
noncomputable def stateGroupMulEquiv {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal] :
    TransitiveStateGroup (_G := G) X x₀ ≃* G ⧸ MulAction.stabilizer G x₀ where
  toEquiv := stateEquivQuotientStabilizer (G := G) (X := X) x₀
  map_mul' x₁ x₂ := by
    exact Equiv.apply_symm_apply (stateEquivQuotientStabilizer (G := G) (X := X) x₀) _

@[simp]
lemma stateGroupMulEquiv_apply {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (x : TransitiveStateGroup (_G := G) X x₀) :
    stateGroupMulEquiv (G := G) x₀ x =
      stateEquivQuotientStabilizer (G := G) x₀ (ofTransitiveStateGroup x) :=
  rfl

@[simp]
lemma stateGroupMulEquiv_symm_mk {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (g : G) :
    ofTransitiveStateGroup ((stateGroupMulEquiv (G := G) x₀).symm (QuotientGroup.mk g)) =
      g • x₀ :=
  rfl

/-- Compatibility of the group action with state multiplication: if $g \in \iota_0^{-1}(\{x\})$,
then for any state $x' \in X$, the group action $g \cdot x'$ coincides with the state product
$x \cdot x'$. -/
lemma smul_eq_stateMul_of_mem_preimage {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    {g : G} {x : X} (hg : g ∈ (refMap G x₀) ⁻¹' {x}) (x' : X) :
    g • x' = stateMul (G := G) x₀ x x' := by
  have hgx : g • x₀ = x := hg
  obtain ⟨h, rfl⟩ := MulAction.exists_smul_eq G x₀ x'
  rw [← hgx, stateMul_smul, mul_smul]

/-- For every group element $g \in G$ and state $x' \in X$, the action $g \cdot x'$ equals the
state product $\iota_0(g) \cdot x'$. -/
lemma smul_eq_stateMul_refMap {G X : Type*} [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x₀ : X) [(MulAction.stabilizer G x₀).Normal]
    (g : G) (x' : X) :
    g • x' = stateMul (G := G) x₀ (refMap G x₀ g) x' :=
  smul_eq_stateMul_of_mem_preimage x₀ rfl x'

/-! ### 6. Lifting Matrix $P_0$ and Orthogonal In-Graph / Out-of-Graph Decomposition -/

/-- The lifting matrix $P_0 \in \mathbb{R}^{G \times X}$ with entries $(P_0)_{g, x} = 1$ if
$g \in \iota_0^{-1}(\{x\})$ (that is, $g \cdot x_0 = x$) and $0$ otherwise. -/
def liftMatrix (G : Type*) {X : Type*} [SMul G X] [DecidableEq X] (x₀ : X) :
    Matrix G X ℝ :=
  fun g x => if refMap G x₀ g = x then 1 else 0

lemma liftMatrix_def (G : Type*) {X : Type*} [SMul G X] [DecidableEq X] (x₀ : X) :
    liftMatrix G x₀ = fun g x => if refMap G x₀ g = x then 1 else 0 :=
  rfl

@[simp, grind =]
lemma liftMatrix_apply {G X : Type*} [SMul G X] [DecidableEq X] (x₀ : X) (g : G) (x : X) :
    liftMatrix G x₀ g x = if refMap G x₀ g = x then 1 else 0 :=
  rfl

/-- Every row of the lifting matrix $P_0$ sums to $1$, since each $g \in G$ maps $x_0$ to a unique
state $\iota_0(g) \in X$. -/
lemma sum_liftMatrix_row {G X : Type*} [SMul G X] [Fintype X] [DecidableEq X]
    (x₀ : X) (g : G) :
    ∑ x : X, liftMatrix G x₀ g x = 1 := by
  simp [liftMatrix_apply]

/-- Applying the lifting matrix $P_0$ to a state-space vector $v \in \mathbb{R}^X$ pulls $v$ back
along $\iota_0$: $(P_0 v)_g = v_{\iota_0(g)}$. -/
@[simp]
lemma liftMatrix_mulVec {G X : Type*} [SMul G X] [Fintype X] [DecidableEq X]
    (x₀ : X) (v : X → ℝ) (g : G) :
    (liftMatrix G x₀).mulVec v g = v (refMap G x₀ g) := by
  simp [Matrix.mulVec, dotProduct, liftMatrix_apply]

/-- Column orthogonality of the lifting matrix $P_0$: for a transitive action of a finite group $G$
on a state space $X$, $P_0^\top P_0 = |G_{x_0}| I_X$. -/
@[simp]
lemma liftMatrix_transpose_mul_self {G X : Type*} [Group G] [Fintype G]
    [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X] (x₀ : X) :
    (liftMatrix G x₀)ᵀ * liftMatrix G x₀ =
      (Fintype.card (MulAction.stabilizer G x₀) : ℝ) • (1 : Matrix X X ℝ) := by
  ext x₁ x₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, liftMatrix_apply, refMap_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : x₁ = x₂
  · subst h
    simp only [↓reduceIte]
    have hEq : (∑ g : G, if g • x₀ = x₁ then if g • x₀ = x₁ then (1 : ℝ) else 0 else 0) =
        ∑ g : G, if g • x₀ = x₁ then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hg : g • x₀ = x₁ <;> simp [hg]
    rw [hEq, Finset.sum_boole]
    have hx₁ : x₁ ∈ MulAction.orbit G x₀ := by
      rw [MulAction.orbit_eq_univ G x₀]
      exact Set.mem_univ x₁
    rw [card_filter_smul_eq_card_stabilizer hx₁]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun g _ => ?_
    by_cases hg₁ : g • x₀ = x₁
    · simp [hg₁, h]
    · simp [hg₁]

/-- The in-graph projected weight vector $w^{\parallel}_G \in \mathbb{R}^X$ associated with a
group weight vector $w_G \in \mathbb{R}^G$, defined by averaging $w_G$ over each fiber
$\iota_0^{-1}(\{x\})$. -/
noncomputable def inGraphWeight {G X : Type*} [Group G] [Fintype G]
    [DecidableEq X] [MulAction G X] (x₀ : X) (wG : G → ℝ) : X → ℝ :=
  ((Fintype.card (MulAction.stabilizer G x₀) : ℝ)⁻¹) • ((liftMatrix G x₀)ᵀ.mulVec wG)

/-- The out-of-graph residual weight vector $w^{\perp}_G = w_G - P_0 w^{\parallel}_G \in
\mathbb{R}^G$. -/
noncomputable def outOfGraphWeight {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [DecidableEq X] [MulAction G X] (x₀ : X) (wG : G → ℝ) : G → ℝ :=
  wG - (liftMatrix G x₀).mulVec (inGraphWeight x₀ wG)

/-- Any group weight vector $w_G \in \mathbb{R}^G$ decomposes as
$w_G = P_0 w^{\parallel}_G + w^{\perp}_G$. -/
lemma weight_eq_lift_inGraph_add_outOfGraph {G X : Type*} [Group G] [Fintype G] [Fintype X]
    [DecidableEq X] [MulAction G X] (x₀ : X) (wG : G → ℝ) :
    wG = (liftMatrix G x₀).mulVec (inGraphWeight x₀ wG) + outOfGraphWeight x₀ wG := by
  simp [outOfGraphWeight]

/-- The out-of-graph residual vector $w^{\perp}_G$ lies in the kernel of $P_0^\top$:
$P_0^\top w^{\perp}_G = 0$. -/
@[simp]
lemma liftMatrix_transpose_mulVec_outOfGraphWeight_eq_zero {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (x₀ : X) (wG : G → ℝ) :
    (liftMatrix G x₀)ᵀ.mulVec (outOfGraphWeight x₀ wG) = 0 := by
  have hcard : (Fintype.card (MulAction.stabilizer G x₀) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [outOfGraphWeight, Matrix.mulVec_sub, Matrix.mulVec_mulVec, liftMatrix_transpose_mul_self,
    inGraphWeight, Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul,
    mul_inv_cancel₀ hcard, one_smul, sub_self]

/-- The out-of-graph component $w^{\perp}_G$ is orthogonal to the lifted in-graph subspace
$\{P_0 v \mid v \in \mathbb{R}^X\}$: for every $v \in \mathbb{R}^X$,
$\langle P_0 v, w^{\perp}_G \rangle = 0$. -/
lemma liftMatrix_mulVec_dotProduct_outOfGraphWeight_eq_zero {G X : Type*} [Group G] [Fintype G]
    [Fintype X] [DecidableEq X] [MulAction G X] [MulAction.IsPretransitive G X]
    (x₀ : X) (wG : G → ℝ) (v : X → ℝ) :
    dotProduct ((liftMatrix G x₀).mulVec v) (outOfGraphWeight x₀ wG) = 0 := by
  rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec,
    liftMatrix_transpose_mulVec_outOfGraphWeight_eq_zero, dotProduct_zero]

/-! ### 7. Concrete Benchmark: Cyclic Group $C_4$ Acting on Two Transitive Components -/

/-- The $2$-state transitive component $\mathcal{X}' = \{x_4, x_5\}$ in the cyclic group $C_4$
benchmark of Figure 6 (`fig:graph-decomposition`). -/
inductive C4Component : Type
  | x4
  | x5
  deriving DecidableEq, Repr

/-- Finite type instance enumerating the two states `{x4, x5}` of `C4Component`. -/
instance instFintypeC4Component : Fintype C4Component where
  elems := {.x4, .x5}
  complete := by
    intro x
    cases x <;> simp

/-- Equivalence between `C4Component` and `ZMod 2` mapping `x4 ↦ 0` and `x5 ↦ 1`. -/
def c4ComponentEquivZMod2 : C4Component ≃ ZMod 2 where
  toFun
    | .x4 => 0
    | .x5 => 1
  invFun z := if z = 0 then .x4 else .x5
  left_inv x := by cases x <;> rfl
  right_inv z := by
    by_cases hz : z = 0
    · subst hz; rfl
    · have hlt : z.val < 2 := ZMod.val_lt z
      have hne : z.val ≠ 0 := fun h => hz ((ZMod.val_eq_zero z).mp h)
      have hv : z.val = 1 := by omega
      have hz1 : z = 1 := by rw [← ZMod.natCast_zmod_val z, hv]; rfl
      subst hz1; rfl

/-- The cyclic group $C_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ of order $4$ acts on
`C4Component` via reduction modulo $2$, realizing the $2$-state transitive component
$\mathcal{X}' = \{x_4, x_5\}$ with non-trivial normal stabilizer $\{e, g^2\}$. -/
instance instMulActionC4Component : MulAction (Multiplicative (ZMod 4)) C4Component where
  smul g x := c4ComponentEquivZMod2.symm
    ((Multiplicative.toAdd g).cast + c4ComponentEquivZMod2 x)
  one_smul x := by
    change c4ComponentEquivZMod2.symm
      (((0 : ZMod 4).cast : ZMod 2) + c4ComponentEquivZMod2 x) = x
    simp
  mul_smul g h x := by
    change c4ComponentEquivZMod2.symm
      (((Multiplicative.toAdd g + Multiplicative.toAdd h : ZMod 4).cast : ZMod 2) +
        c4ComponentEquivZMod2 x) =
      c4ComponentEquivZMod2.symm
        ((Multiplicative.toAdd g).cast +
          c4ComponentEquivZMod2
            (c4ComponentEquivZMod2.symm
              ((Multiplicative.toAdd h).cast + c4ComponentEquivZMod2 x)))
    rw [Equiv.apply_symm_apply, ZMod.cast_add (m := 2) (by decide), add_assoc]

/-- The action of $C_4$ on the $2$-state component `C4Component` is transitive. -/
lemma isTransitiveAction_c4Component :
    IsTransitiveAction (Multiplicative (ZMod 4)) C4Component := by
  intro x₁ x₂
  refine ⟨Multiplicative.ofAdd
    ((c4ComponentEquivZMod2 x₂ - c4ComponentEquivZMod2 x₁).val : ZMod 4), ?_⟩
  change c4ComponentEquivZMod2.symm
    ((((c4ComponentEquivZMod2 x₂ - c4ComponentEquivZMod2 x₁).val : ZMod 4).cast : ZMod 2) +
      c4ComponentEquivZMod2 x₁) = x₂
  rw [ZMod.cast_natCast (by decide : 2 ∣ 4), ZMod.natCast_zmod_val, sub_add_cancel,
    Equiv.symm_apply_apply]

/-- Pretransitivity instance for the $C_4$-action on `C4Component`. -/
instance instIsPretransitiveC4Component :
    MulAction.IsPretransitive (Multiplicative (ZMod 4)) C4Component :=
  isTransitiveAction_c4Component.isPretransitive

/-- Group isomorphism between the $2$-state transitive component `C4Component` and the quotient
group $C_4 / G_{x_4}$. -/
noncomputable def c4StateGroupMulEquiv :
    TransitiveStateGroup (_G := Multiplicative (ZMod 4)) C4Component C4Component.x4 ≃*
      Multiplicative (ZMod 4) ⧸
        MulAction.stabilizer (Multiplicative (ZMod 4)) C4Component.x4 :=
  stateGroupMulEquiv (G := Multiplicative (ZMod 4)) C4Component.x4

/-- For the $C_4$-action on `C4Component`, the sum of the four permutation matrices $R_g$
($g \in C_4$) equals $\frac{4}{2} \mathbf{1}\mathbf{1}^\top = 2 \mathbf{1}\mathbf{1}^\top$. -/
lemma sum_actionMatrix_c4Component :
    ∑ g : Multiplicative (ZMod 4),
      (actionMatrix (Multiplicative (ZMod 4)) (X := C4Component) g) =
      (2 : ℝ) • (Matrix.allOnesMatrix C4Component C4Component :
        Matrix C4Component C4Component ℝ) := by
  rw [sum_actionMatrix_of_isTransitive isTransitiveAction_c4Component]
  have hG : Fintype.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Fintype.card_congr Multiplicative.toAdd]
    exact ZMod.card 4
  have hX : Fintype.card C4Component = 2 := rfl
  rw [hG, hX]
  push_cast
  congr 1
  norm_num

/-- The $4$-state regular transitive component $\mathcal{X} = \{x_0, x_1, x_2, x_3\}$ in the
cyclic group $C_4$ benchmark of Figure 6 (`fig:graph-decomposition`). -/
inductive C4MainComponent : Type
  | x0
  | x1
  | x2
  | x3
  deriving DecidableEq, Repr

/-- Finite type instance enumerating the four states `{x0, x1, x2, x3}` of `C4MainComponent`. -/
instance instFintypeC4MainComponent : Fintype C4MainComponent where
  elems := {.x0, .x1, .x2, .x3}
  complete := by
    intro x
    cases x <;> simp

/-- Equivalence between `C4MainComponent` and `ZMod 4` mapping `x0..x3` to `0..3`. -/
def c4MainComponentEquivZMod4 : C4MainComponent ≃ ZMod 4 where
  toFun
    | .x0 => 0
    | .x1 => 1
    | .x2 => 2
    | .x3 => 3
  invFun z := match z.val with
    | 0 => .x0
    | 1 => .x1
    | 2 => .x2
    | _ => .x3
  left_inv x := by cases x <;> rfl
  right_inv z := by fin_cases z <;> rfl

/-- Regular action of $C_4 = \mathrm{Multiplicative}(\mathbb{Z}/4\mathbb{Z})$ on `C4MainComponent`
realizing the $4$-cycle $\mathcal{X} = \{x_0, x_1, x_2, x_3\}$ of Figure 6. -/
instance instMulActionC4MainComponent :
    MulAction (Multiplicative (ZMod 4)) C4MainComponent where
  smul g x := c4MainComponentEquivZMod4.symm
    (Multiplicative.toAdd g + c4MainComponentEquivZMod4 x)
  one_smul x := by
    change c4MainComponentEquivZMod4.symm (0 + c4MainComponentEquivZMod4 x) = x
    simp
  mul_smul g h x := by
    change c4MainComponentEquivZMod4.symm
      ((Multiplicative.toAdd g + Multiplicative.toAdd h) + c4MainComponentEquivZMod4 x) =
      c4MainComponentEquivZMod4.symm
        (Multiplicative.toAdd g +
          c4MainComponentEquivZMod4
            (c4MainComponentEquivZMod4.symm
              (Multiplicative.toAdd h + c4MainComponentEquivZMod4 x)))
    rw [Equiv.apply_symm_apply, add_assoc]

/-- The action of $C_4$ on the $4$-state component `C4MainComponent` is transitive. -/
lemma isTransitiveAction_c4MainComponent :
    IsTransitiveAction (Multiplicative (ZMod 4)) C4MainComponent := by
  intro x₁ x₂
  refine ⟨Multiplicative.ofAdd
    (c4MainComponentEquivZMod4 x₂ - c4MainComponentEquivZMod4 x₁), ?_⟩
  change c4MainComponentEquivZMod4.symm
    ((c4MainComponentEquivZMod4 x₂ - c4MainComponentEquivZMod4 x₁) +
      c4MainComponentEquivZMod4 x₁) = x₂
  rw [sub_add_cancel, Equiv.symm_apply_apply]

/-- Pretransitivity instance for the $C_4$-action on `C4MainComponent`. -/
instance instIsPretransitiveC4MainComponent :
    MulAction.IsPretransitive (Multiplicative (ZMod 4)) C4MainComponent :=
  isTransitiveAction_c4MainComponent.isPretransitive

/-- Group isomorphism between the $4$-state component `C4MainComponent` and
$C_4 / G_{x_0} \cong C_4$. -/
noncomputable def c4MainStateGroupMulEquiv :
    TransitiveStateGroup (_G := Multiplicative (ZMod 4)) C4MainComponent C4MainComponent.x0 ≃*
      Multiplicative (ZMod 4) ⧸
        MulAction.stabilizer (Multiplicative (ZMod 4)) C4MainComponent.x0 :=
  stateGroupMulEquiv (G := Multiplicative (ZMod 4)) C4MainComponent.x0

/-- For the $C_4$-action on `C4MainComponent`, the sum of the four permutation matrices $R_g$
($g \in C_4$) equals $\frac{4}{4} \mathbf{1}\mathbf{1}^\top = \mathbf{1}\mathbf{1}^\top$. -/
lemma sum_actionMatrix_c4MainComponent :
    ∑ g : Multiplicative (ZMod 4),
      (actionMatrix (Multiplicative (ZMod 4)) (X := C4MainComponent) g) =
      (1 : ℝ) • (Matrix.allOnesMatrix C4MainComponent C4MainComponent :
        Matrix C4MainComponent C4MainComponent ℝ) := by
  rw [sum_actionMatrix_of_isTransitive isTransitiveAction_c4MainComponent]
  have hG : Fintype.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Fintype.card_congr Multiplicative.toAdd]
    exact ZMod.card 4
  have hX : Fintype.card C4MainComponent = 4 := rfl
  rw [hG, hX]
  push_cast
  congr 1
  norm_num

/-- Full $6$-state disjoint union $\mathcal{X} \sqcup \mathcal{X}' = \{x_0, \dots, x_3\} \sqcup
\{x_4, x_5\}$ from Figure 6 (`fig:graph-decomposition`). -/
abbrev C4FullSpace : Type := C4MainComponent ⊕ C4Component

/-- Componentwise $C_4$-action on the $6$-state disjoint union `C4FullSpace`. -/
instance instMulActionC4FullSpace : MulAction (Multiplicative (ZMod 4)) C4FullSpace where
  smul g
    | .inl x => .inl (g • x)
    | .inr y => .inr (g • y)
  one_smul x := by
    cases x with
    | inl x => exact congrArg Sum.inl (one_smul _ x)
    | inr y => exact congrArg Sum.inr (one_smul _ y)
  mul_smul g h x := by
    cases x with
    | inl x => exact congrArg Sum.inl (mul_smul g h x)
    | inr y => exact congrArg Sum.inr (mul_smul g h y)

@[simp] lemma c4FullSpace_smul_inl (g : Multiplicative (ZMod 4)) (x : C4MainComponent) :
    g • (Sum.inl x : C4FullSpace) = Sum.inl (g • x) := rfl

@[simp] lemma c4FullSpace_smul_inr (g : Multiplicative (ZMod 4)) (y : C4Component) :
    g • (Sum.inr y : C4FullSpace) = Sum.inr (g • y) := rfl

/-- The $4$-state orbit $\mathcal{X} = \{x_0, x_1, x_2, x_3\}$ inside `C4FullSpace`. -/
lemma c4FullSpace_orbit_inl :
    MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0 : C4FullSpace) =
      Set.range Sum.inl := by
  ext s; constructor
  · rintro ⟨g, rfl⟩; exact ⟨g • C4MainComponent.x0, rfl⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨g, hg⟩ := isTransitiveAction_c4MainComponent C4MainComponent.x0 x
    exact ⟨g, by simp [hg]⟩

/-- The $2$-state orbit $\mathcal{X}' = \{x_4, x_5\}$ inside `C4FullSpace`. -/
lemma c4FullSpace_orbit_inr :
    MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4 : C4FullSpace) =
      Set.range Sum.inr := by
  ext s; constructor
  · rintro ⟨g, rfl⟩; exact ⟨g • C4Component.x4, rfl⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨g, hg⟩ := isTransitiveAction_c4Component C4Component.x4 y
    exact ⟨g, by simp [hg]⟩

/-- The two transitive components $\mathcal{X}$ and $\mathcal{X}'$ in Figure 6 are disjoint
orbits whose union is all of `C4FullSpace`. -/
lemma c4FullSpace_disjoint_orbits :
    Disjoint
      (MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0 : C4FullSpace))
      (MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4 : C4FullSpace)) ∧
    MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0 : C4FullSpace) ∪
      MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4 : C4FullSpace) =
      Set.univ := by
  rw [c4FullSpace_orbit_inl, c4FullSpace_orbit_inr]
  refine ⟨Set.disjoint_iff.mpr ?_, ?_⟩
  · rintro s ⟨⟨x, rfl⟩, ⟨y, h⟩⟩; cases h
  · ext s; cases s <;> simp

/-- Block-diagonality of `actionMatrix` across the two orbits of `C4FullSpace`. -/
lemma c4FullSpace_actionMatrix_block_diagonal (g : Multiplicative (ZMod 4)) :
    (∀ (x : C4MainComponent) (y : C4Component),
      actionMatrix (Multiplicative (ZMod 4)) g (Sum.inl x) (Sum.inr y) = 0) ∧
    (∀ (y : C4Component) (x : C4MainComponent),
      actionMatrix (Multiplicative (ZMod 4)) g (Sum.inr y) (Sum.inl x) = 0) := by
  refine ⟨fun x y => ?_, fun y x => ?_⟩ <;>
  · refine actionMatrix_eq_zero_of_orbit_ne g ?_
    intro h
    have hx : (Sum.inl x : C4FullSpace) ∈
        MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0) := by
      rw [c4FullSpace_orbit_inl]; exact ⟨x, rfl⟩
    have hy : (Sum.inr y : C4FullSpace) ∈
        MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4) := by
      rw [c4FullSpace_orbit_inr]; exact ⟨y, rfl⟩
    have heq₁ : MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl x : C4FullSpace) =
        MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0) :=
      MulAction.orbit_eq_iff.mpr hx
    have heq₂ : MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr y : C4FullSpace) =
        MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4) :=
      MulAction.orbit_eq_iff.mpr hy
    rw [heq₁, heq₂] at h
    exact (Set.disjoint_iff.mp c4FullSpace_disjoint_orbits.1 ⟨MulAction.mem_orbit_self _,
      h ▸ MulAction.mem_orbit_self _⟩)

/-- Orbit-block sums for the $6$-state Figure 6 action: $\sum_g R^{\mathcal{X}}_g =
\mathbf{1}\mathbf{1}^\top$ on the $4$-state orbit and $\sum_g R^{\mathcal{X}'}_g =
2 \mathbf{1}\mathbf{1}^\top$ on the $2$-state orbit. -/
lemma c4FullSpace_sum_orbitActionMatrix :
    (∑ g : Multiplicative (ZMod 4),
      orbitActionMatrix (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0 : C4FullSpace) g =
      (1 : ℝ) • (Matrix.allOnesMatrix
        (MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0 : C4FullSpace))
        (MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0 : C4FullSpace)) :
        Matrix _ _ ℝ)) ∧
    (∑ g : Multiplicative (ZMod 4),
      orbitActionMatrix (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4 : C4FullSpace) g =
      (2 : ℝ) • (Matrix.allOnesMatrix
        (MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4 : C4FullSpace))
        (MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4 : C4FullSpace)) :
        Matrix _ _ ℝ)) := by
  have hG : Fintype.card (Multiplicative (ZMod 4)) = 4 := by
    rw [Fintype.card_congr Multiplicative.toAdd]; exact ZMod.card 4
  have h4 : Fintype.card
      (MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0 : C4FullSpace)) =
      4 := by
    let e : C4MainComponent ≃
        MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inl C4MainComponent.x0 : C4FullSpace) :=
      { toFun := fun x => ⟨Sum.inl x, by rw [c4FullSpace_orbit_inl]; exact ⟨x, rfl⟩⟩
        invFun := fun ⟨s, hs⟩ => by
          cases s with
          | inl x => exact x
          | inr y =>
            exfalso; rw [c4FullSpace_orbit_inl] at hs; rcases hs with ⟨_, h⟩; cases h
        left_inv := fun x => rfl
        right_inv := fun ⟨s, hs⟩ => by
          cases s with
          | inl x => rfl
          | inr y =>
            exfalso; rw [c4FullSpace_orbit_inl] at hs; rcases hs with ⟨_, h⟩; cases h }
    rw [← Fintype.card_congr e]; rfl
  have h2 : Fintype.card
      (MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4 : C4FullSpace)) =
      2 := by
    let e : C4Component ≃
        MulAction.orbit (Multiplicative (ZMod 4)) (Sum.inr C4Component.x4 : C4FullSpace) :=
      { toFun := fun y => ⟨Sum.inr y, by rw [c4FullSpace_orbit_inr]; exact ⟨y, rfl⟩⟩
        invFun := fun ⟨s, hs⟩ => by
          cases s with
          | inl x =>
            exfalso; rw [c4FullSpace_orbit_inr] at hs; rcases hs with ⟨_, h⟩; cases h
          | inr y => exact y
        left_inv := fun y => rfl
        right_inv := fun ⟨s, hs⟩ => by
          cases s with
          | inl x =>
            exfalso; rw [c4FullSpace_orbit_inr] at hs; rcases hs with ⟨_, h⟩; cases h
          | inr y => rfl }
    rw [← Fintype.card_congr e]; rfl
  refine ⟨?_, ?_⟩
  · rw [sum_orbitActionMatrix, hG, h4]; push_cast; congr 1; norm_num
  · rw [sum_orbitActionMatrix, hG, h2]; push_cast; congr 1; norm_num

end Papers.arxiv_2410_01779
