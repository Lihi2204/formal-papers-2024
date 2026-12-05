module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heiko Dietrich, Willem A. de Graaf, "A
   computational approach to almost-inner derivations", arXiv:2403.05905 (v1),
   https://arxiv.org/abs/2403.05905v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.OuterAction
public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2403_05905.Defs
public import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Rank and Nullstellensatz Minor Criteria for Almost-Inner Derivations

This module formalizes the matrix rank criterion and the Hilbert Nullstellensatz minor-ideal
criteria for almost-inner derivations of finite-dimensional Lie algebras over a field `F`.

## Main declarations

* `Papers.arxiv_2403_05905.basisVec`, `Papers.arxiv_2403_05905.bracketMatrix`,
  `Papers.arxiv_2403_05905.derivVec`, `Papers.arxiv_2403_05905.augBracketMatrix`:
  coordinate vector $b_z$, structure-constant bracket matrix $M(z)$, derivation image vector
  $v_\delta(z)$, and augmented matrix $M_\delta(z) = [M(z) \mid v_\delta(z)]$.
* `Papers.arxiv_2403_05905.deriv_basisVec_eq_bracket_iff_mulVec_eq`: linear system equivalence
  $\delta(b_z) = [b_z, x] \iff M(z) x = v_\delta(z)$.
* `Papers.arxiv_2403_05905.mem_almostInnerDerivations_iff_rank_eq`: rank characterization
  $\delta \in \mathrm{AID}(\mathfrak{g}) \iff \forall z \in F^n,\ \mathrm{rank}(M(z)) =
  \mathrm{rank}(M_\delta(z))$.
* `Papers.arxiv_2403_05905.polyBracketMatrix`, `Papers.arxiv_2403_05905.polyDerivVec`,
  `Papers.arxiv_2403_05905.polyAugBracketMatrix`, `Papers.arxiv_2403_05905.bracketMinors`,
  `Papers.arxiv_2403_05905.augBracketMinors`, `Papers.arxiv_2403_05905.bracketMinorIdeal`,
  `Papers.arxiv_2403_05905.augBracketMinorIdeal`: polynomial matrices over
  $F[z_1, \dots, z_n]$, their $r \times r$ minor sets $K_r(z), K_{\delta,r}(z)$, and generated
  ideals $\mathcal{I}_r(z), \mathcal{I}_{\delta,r}(z)$.
* Nullstellensatz radical criterion characterizing $\delta \notin \mathrm{AID}(\mathfrak{g})$:
  `Papers.arxiv_2403_05905.exists_mem_augBracketMinorIdeal_not_mem_radical_of_not_mem_almostInner`
  and `Papers.arxiv_2403_05905.not_mem_almostInner_of_exists_not_mem_radical`.
* `Papers.arxiv_2403_05905.mem_almostInner_iff_augBracketMinorIdeal_le_radical`,
  `Papers.arxiv_2403_05905.mem_almostInner_of_augBracketMinorIdeal_le_radical`,
  `Papers.arxiv_2403_05905.counterexample_cor_gt_one`: repaired radical inclusion criterion for
  all $r \ge 1$ together with a counterexample showing the source's literal $r > 1$ bound fails
  on a 2-dimensional abelian Lie algebra.
* `Papers.arxiv_2403_05905.rabinowitsch_refinement_strict_lt`: Rabinowitsch witness refinement
  shrinking $V$ to $D_{b_{\tilde{z}}} < V$.

## Source correspondence

In `main.tex` (`arXiv:2403.05905v1`, Section 2 `\label{sec_comp}`,
lines 271–310):
* Lines 271–274: `basisVec`, `bracketMatrix`, `derivVec`, `augBracketMatrix`.
* Equation `\eqref{eq_Mz}` (line 283) & Proposition `\ref{prop_rk}` (lines 276–286):
  `deriv_basisVec_eq_bracket_iff_mulVec_eq`, `mem_almostInnerDerivations_iff_rank_eq`,
  `coe_mem_almostInnerDerivations_iff_rank_eq`.
* Lines 288–290: `polyBracketMatrix`, `polyDerivVec`, `polyAugBracketMatrix`, `bracketMinors`,
  `augBracketMinors`, `bracketMinorIdeal`, `augBracketMinorIdeal`.
* Proposition (lines 291–298):
  `exists_mem_augBracketMinorIdeal_not_mem_radical_of_not_mem_almostInner`,
  `not_mem_almostInner_of_exists_not_mem_radical`.
* Corollary `\ref{cor}` (lines 302–307): `mem_almostInner_iff_augBracketMinorIdeal_le_radical`,
  `mem_almostInner_of_augBracketMinorIdeal_le_radical`, `counterexample_cor_gt_one`.
* Remark (lines 309–310): `rabinowitsch_refinement_strict_lt`,
  `rabinowitsch_refinement_map_strict_lt`.

## Formalization Notes

In `main.tex` (`arXiv:2403.05905v1`), Corollary `\ref{cor}`
(lines 302–307) states the minor-ideal radical inclusion for "every $r > 1$". For $r = 1$, a
nonzero derivation on an abelian Lie algebra has $\mathcal{I}_1(z) = (0)$ while
$\mathcal{I}_{\delta,1}(z) \neq (0)$, whereas all minors of size $r \ge 2$ vanish. The corollary
holds when stated for all $r \ge 1$ (`mem_almostInner_iff_augBracketMinorIdeal_le_radical`), and
`counterexample_cor_gt_one` exhibits the failure for $r > 1$.
-/

public section

namespace Papers.arxiv_2403_05905

section MatricesAndRank

variable {F g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

/-! ### 1. Coordinate vectors, bracket matrices `M(z)`, and augmented matrices `M_δ(z)` -/

/-- The element `b_z = ∑ i, z i • b i` of `g` associated to a coordinate vector `z : Fin n → F`
with respect to a basis `b`. -/
noncomputable def basisVec {n : ℕ} (b : Module.Basis (Fin n) F g) (z : Fin n → F) : g :=
  ∑ i : Fin n, z i • b i

/-- Unfolded definition of `basisVec`. -/
theorem basisVec_def {n : ℕ} (b : Module.Basis (Fin n) F g) (z : Fin n → F) :
    basisVec b z = ∑ i : Fin n, z i • b i :=
  (rfl)

/-- `basisVec b 0 = 0`. -/
@[simp, grind =]
theorem basisVec_zero {n : ℕ} (b : Module.Basis (Fin n) F g) :
    basisVec b 0 = 0 := by
  simp [basisVec]

/-- Additivity of `basisVec` in the coordinate vector. -/
@[simp]
theorem basisVec_add {n : ℕ} (b : Module.Basis (Fin n) F g) (z₁ z₂ : Fin n → F) :
    basisVec b (z₁ + z₂) = basisVec b z₁ + basisVec b z₂ := by
  simp [basisVec, add_smul, Finset.sum_add_distrib]

/-- Scalar homogeneity of `basisVec`. -/
@[simp]
theorem basisVec_smul {n : ℕ} (b : Module.Basis (Fin n) F g) (c : F) (z : Fin n → F) :
    basisVec b (c • z) = c • basisVec b z := by
  simp [basisVec, mul_smul, Finset.smul_sum]

/-- Reconstructing an element `x : g` from its coordinate vector `b.repr x`. -/
@[simp, grind =]
theorem basisVec_repr {n : ℕ} (b : Module.Basis (Fin n) F g) (x : g) :
    basisVec b (b.repr x) = x :=
  b.sum_repr x

/-- Extracting the `k`-th coordinate of `basisVec b z` with respect to `b`. -/
@[simp, grind =]
theorem repr_basisVec {n : ℕ} (b : Module.Basis (Fin n) F g) (z : Fin n → F) (k : Fin n) :
    b.repr (basisVec b z) k = z k := by
  simp [basisVec, Finsupp.single_apply]

/-- The `n × n` matrix `M(z)` with `(k, j)`-entry `∑ i, z i * structureConstants b i j k`,
representing the adjoint action `x ↦ ⁅b_z, x⁆` in the basis `b`. -/
noncomputable def bracketMatrix {n : ℕ} (b : Module.Basis (Fin n) F g)
    (z : Fin n → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun k j ↦ ∑ i : Fin n, z i * structureConstants b i j k

/-- Entry evaluation of `bracketMatrix`. -/
@[simp, grind =]
theorem bracketMatrix_apply {n : ℕ} (b : Module.Basis (Fin n) F g)
    (z : Fin n → F) (k j : Fin n) :
    bracketMatrix b z k j = ∑ i : Fin n, z i * structureConstants b i j k :=
  (rfl)

/-- The coordinate column vector `v_δ(z)` of `δ (basisVec b z)` with respect to `b`. -/
noncomputable def derivVec {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) : Fin n → F :=
  fun k ↦ b.repr (δ (basisVec b z)) k

/-- Entry evaluation of `derivVec`. -/
@[simp, grind =]
theorem derivVec_apply {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) (k : Fin n) :
    derivVec b δ z k = b.repr (δ (basisVec b z)) k :=
  (rfl)

private lemma finsupp_finset_sum_apply {α β M : Type*} [AddCommMonoid M]
    (s : Finset β) (f : β → α →₀ M) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx => simp [Finset.sum_insert hx]

private lemma repr_apply_basis_eq_endMatrix {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (i k : Fin n) :
    b.repr (δ (b i)) k = endMatrix b δ.toLinearMap i k := by
  have h := congrArg (fun x ↦ b.repr x k) (apply_basis_eq_sum b δ.toLinearMap i)
  simpa [Finsupp.single_apply] using h

private lemma repr_bracket_basis_eq_structureConstants {n : ℕ} (b : Module.Basis (Fin n) F g)
    (i j k : Fin n) :
    b.repr ⁅b i, b j⁆ k = structureConstants b i j k := by
  have h := congrArg (fun x ↦ b.repr x k) (basis_lie_eq_sum b i j)
  simpa [Finsupp.single_apply] using h

/-- Expansion of `derivVec b δ z k` in terms of `endMatrix b δ.toLinearMap`. -/
theorem derivVec_eq_sum_endMatrix {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) (k : Fin n) :
    derivVec b δ z k = ∑ i : Fin n, endMatrix b δ.toLinearMap i k * z i := by
  rw [derivVec_apply, basisVec_def, map_sum, map_sum, finsupp_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
    repr_apply_basis_eq_endMatrix b δ i k, mul_comm]

/-- The `n × (n + 1)` augmented matrix `M_δ(z) = [M(z) | v_δ(z)]`. -/
noncomputable def augBracketMatrix {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) : Matrix (Fin n) (Fin n ⊕ Unit) F :=
  Matrix.fromCols (bracketMatrix b z) (Matrix.replicateCol Unit (derivVec b δ z))

/-- Left-block entry evaluation of `augBracketMatrix`. -/
@[simp, grind =]
theorem augBracketMatrix_apply_inl {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) (k j : Fin n) :
    augBracketMatrix b δ z k (Sum.inl j) = bracketMatrix b z k j :=
  (rfl)

/-- Right-column entry evaluation of `augBracketMatrix`. -/
@[simp, grind =]
theorem augBracketMatrix_apply_inr {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) (k : Fin n) (u : Unit) :
    augBracketMatrix b δ z k (Sum.inr u) = derivVec b δ z k :=
  (rfl)

/-- Restricting `augBracketMatrix b δ z` to its first `n` columns recovers `bracketMatrix b z`. -/
theorem augBracketMatrix_submatrix_inl {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) :
    (augBracketMatrix b δ z).submatrix id Sum.inl = bracketMatrix b z :=
  (rfl)

/-- Coordinate expansion of `⁅basisVec b z, basisVec b x⁆` as `M(z) *ᵥ x`. -/
theorem repr_bracket_basisVec {n : ℕ} (b : Module.Basis (Fin n) F g)
    (z x : Fin n → F) (k : Fin n) :
    b.repr ⁅basisVec b z, basisVec b x⁆ k = ((bracketMatrix b z).mulVec x) k := by
  simp only [basisVec_def, sum_lie, lie_sum, smul_lie, lie_smul, map_sum,
    finsupp_finset_sum_apply, map_smul, Finsupp.smul_apply, smul_eq_mul,
    repr_bracket_basis_eq_structureConstants, Matrix.mulVec, dotProduct, bracketMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- In the basis `b`, the equation `δ(b_z) = ⁅b_z, b_x⁆` is equivalent to the linear system
`M(z) *ᵥ x = v_δ(z)`. -/
theorem deriv_basisVec_eq_bracket_iff_mulVec_eq {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z x : Fin n → F) :
    δ (basisVec b z) = ⁅basisVec b z, basisVec b x⁆ ↔
      (bracketMatrix b z).mulVec x = derivVec b δ z := by
  rw [← b.repr.injective.eq_iff, Finsupp.ext_iff, funext_iff]
  refine forall_congr' fun k ↦ ?_
  rw [repr_bracket_basisVec, ← derivVec_apply, eq_comm]

/-- Membership of `δ ∈ V` in `pointwiseInnerSubspace V (basisVec b z)` holds if and only if
`M(z) *ᵥ x = v_δ(z)` has a solution `x : Fin n → F`. -/
theorem mem_pointwiseInnerSubspace_basisVec_iff_exists_mulVec {n : ℕ}
    (b : Module.Basis (Fin n) F g) (V : Submodule F (LieDerivation F g g))
    (δ : V) (z : Fin n → F) :
    δ ∈ pointwiseInnerSubspace V (basisVec b z) ↔
      ∃ x : Fin n → F, (bracketMatrix b z).mulVec x = derivVec b (δ : LieDerivation F g g) z := by
  rw [mem_pointwiseInnerSubspace_iff]
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨b.repr u, (deriv_basisVec_eq_bracket_iff_mulVec_eq b _ z (b.repr u)).mp ?_⟩
    simpa only [basisVec_repr] using hu
  · rintro ⟨x, hx⟩
    exact ⟨basisVec b x, (deriv_basisVec_eq_bracket_iff_mulVec_eq b _ z x).mpr hx⟩

/-! ### 2. Matrix rank characterization of almost-inner derivations -/

/-- The rank of `M(z)` is always at most the rank of the augmented matrix `M_δ(z)`. -/
theorem rank_bracketMatrix_le_augBracketMatrix {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) :
    (bracketMatrix b z).rank ≤ (augBracketMatrix b δ z).rank := by
  rw [← augBracketMatrix_submatrix_inl b δ z]
  exact Matrix.rank_submatrix_le (augBracketMatrix b δ z) id Sum.inl

/-- The column space of `M_δ(z)` is the span of `v_δ(z)` and the column space of `M(z)`. -/
theorem range_augBracketMatrix_mulVecLin {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) :
    LinearMap.range (augBracketMatrix b δ z).mulVecLin =
      Submodule.span F {derivVec b δ z} ⊔ LinearMap.range (bracketMatrix b z).mulVecLin := by
  rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin, ← Submodule.span_insert]
  congr 1
  ext w
  simp only [Set.mem_range, Sum.exists, Set.mem_insert_iff]
  constructor
  · rintro (⟨j, rfl⟩ | ⟨⟨⟩, rfl⟩)
    · exact Or.inr ⟨j, rfl⟩
    · exact Or.inl rfl
  · rintro (rfl | ⟨j, rfl⟩)
    · exact Or.inr ⟨(), rfl⟩
    · exact Or.inl ⟨j, rfl⟩

/-- For a fixed `z : Fin n → F`, `rank M(z) = rank M_δ(z)` if and only if `M(z) *ᵥ x = v_δ(z)`
has a solution `x : Fin n → F`. -/
theorem rank_bracketMatrix_eq_augBracketMatrix_iff {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) :
    (bracketMatrix b z).rank = (augBracketMatrix b δ z).rank ↔
      ∃ x : Fin n → F, (bracketMatrix b z).mulVec x = derivVec b δ z := by
  have hle : LinearMap.range (bracketMatrix b z).mulVecLin ≤
      LinearMap.range (augBracketMatrix b δ z).mulVecLin := by
    rw [range_augBracketMatrix_mulVecLin]
    exact le_sup_right
  have hrange_iff : LinearMap.range (bracketMatrix b z).mulVecLin =
      LinearMap.range (augBracketMatrix b δ z).mulVecLin ↔
        derivVec b δ z ∈ LinearMap.range (bracketMatrix b z).mulVecLin := by
    rw [range_augBracketMatrix_mulVecLin, eq_comm, sup_eq_right,
      Submodule.span_singleton_le_iff_mem]
  simp only [← Matrix.mulVecLin_apply, ← LinearMap.mem_range, ← hrange_iff]
  refine ⟨fun hrank ↦ Submodule.eq_of_le_of_finrank_eq hle hrank, fun heq ↦ ?_⟩
  rw [Matrix.rank, Matrix.rank, heq]

/-- A derivation `δ` of `g` is almost-inner if and only if `rank M(z) = rank M_δ(z)` for every
coordinate vector `z : Fin n → F`. -/
theorem mem_almostInnerDerivations_iff_rank_eq {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) :
    δ ∈ almostInnerDerivations F g ↔
      ∀ z : Fin n → F, (bracketMatrix b z).rank = (augBracketMatrix b δ z).rank := by
  simp only [mem_almostInnerDerivations_iff, isAlmostInner_iff,
    rank_bracketMatrix_eq_augBracketMatrix_iff]
  constructor
  · intro haid z
    obtain ⟨u, hu⟩ := haid (basisVec b z)
    refine ⟨b.repr (-u), (deriv_basisVec_eq_bracket_iff_mulVec_eq b δ z (b.repr (-u))).mp ?_⟩
    rw [basisVec_repr, lie_neg, ← lie_skew, neg_neg, hu]
  · intro hrk a
    obtain ⟨x, hx⟩ := hrk (b.repr a)
    refine ⟨-(basisVec b x), ?_⟩
    have h0 := (deriv_basisVec_eq_bracket_iff_mulVec_eq b δ (b.repr a) x).mpr hx
    rw [basisVec_repr] at h0
    rw [h0, neg_lie, ← lie_skew]

/-- Specialization of the rank criterion to a derivation `δ` in a subspace `V ≤ Der(g)`. -/
theorem coe_mem_almostInnerDerivations_iff_rank_eq {n : ℕ} (b : Module.Basis (Fin n) F g)
    (V : Submodule F (LieDerivation F g g)) (δ : V) :
    (δ : LieDerivation F g g) ∈ almostInnerDerivations F g ↔
      ∀ z : Fin n → F, (bracketMatrix b z).rank =
        (augBracketMatrix b (δ : LieDerivation F g g) z).rank :=
  mem_almostInnerDerivations_iff_rank_eq b (δ : LieDerivation F g g)

/-! ### 3. Polynomial bracket matrices, minor sets, and minor ideals -/

/-- The polynomial bracket matrix `M(z)` over `MvPolynomial (Fin n) F`, whose `(k, j)`-entry is
`∑ i, C (structureConstants b i j k) * X i`. -/
noncomputable def polyBracketMatrix {n : ℕ} (b : Module.Basis (Fin n) F g) :
    Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) F) :=
  Matrix.of fun k j ↦
    ∑ i : Fin n, MvPolynomial.C (structureConstants b i j k) * MvPolynomial.X i

/-- Entry evaluation of `polyBracketMatrix`. -/
@[simp, grind =]
theorem polyBracketMatrix_apply {n : ℕ} (b : Module.Basis (Fin n) F g) (k j : Fin n) :
    polyBracketMatrix b k j =
      ∑ i : Fin n, MvPolynomial.C (structureConstants b i j k) * MvPolynomial.X i :=
  (rfl)

/-- The polynomial derivation image vector `v_δ(z)` over `MvPolynomial (Fin n) F`, whose `k`-th
entry is `∑ i, C (endMatrix b δ.toLinearMap i k) * X i`. -/
noncomputable def polyDerivVec {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) : Fin n → MvPolynomial (Fin n) F :=
  fun k ↦ ∑ i : Fin n, MvPolynomial.C (endMatrix b δ.toLinearMap i k) * MvPolynomial.X i

/-- Entry evaluation of `polyDerivVec`. -/
@[simp, grind =]
theorem polyDerivVec_apply {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (k : Fin n) :
    polyDerivVec b δ k =
      ∑ i : Fin n, MvPolynomial.C (endMatrix b δ.toLinearMap i k) * MvPolynomial.X i :=
  (rfl)

/-- The polynomial augmented matrix `M_δ(z) = [M(z) | v_δ(z)]` over `MvPolynomial (Fin n) F`. -/
noncomputable def polyAugBracketMatrix {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) : Matrix (Fin n) (Fin n ⊕ Unit) (MvPolynomial (Fin n) F) :=
  Matrix.fromCols (polyBracketMatrix b) (Matrix.replicateCol Unit (polyDerivVec b δ))

/-- Left-block entry evaluation of `polyAugBracketMatrix`. -/
@[simp, grind =]
theorem polyAugBracketMatrix_apply_inl {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (k j : Fin n) :
    polyAugBracketMatrix b δ k (Sum.inl j) = polyBracketMatrix b k j :=
  (rfl)

/-- Right-column entry evaluation of `polyAugBracketMatrix`. -/
@[simp, grind =]
theorem polyAugBracketMatrix_apply_inr {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (k : Fin n) (u : Unit) :
    polyAugBracketMatrix b δ k (Sum.inr u) = polyDerivVec b δ k :=
  (rfl)

/-- Evaluating `polyDerivVec b δ k` at `z : Fin n → F` recovers `derivVec b δ z k`. -/
theorem eval_polyDerivVec {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) (k : Fin n) :
    MvPolynomial.eval z (polyDerivVec b δ k) = derivVec b δ z k := by
  rw [polyDerivVec_apply, derivVec_eq_sum_endMatrix, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]

/-- Evaluating `polyBracketMatrix b` entrywise at `z : Fin n → F` gives `bracketMatrix b z`. -/
@[simp, grind =]
theorem eval_polyBracketMatrix {n : ℕ} (b : Module.Basis (Fin n) F g) (z : Fin n → F) :
    (polyBracketMatrix b).map (MvPolynomial.eval z) = bracketMatrix b z := by
  ext k j
  simp only [Matrix.map_apply, polyBracketMatrix_apply, bracketMatrix_apply, map_sum, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Evaluating `polyAugBracketMatrix b δ` entrywise at `z : Fin n → F` gives
`augBracketMatrix b δ z`. -/
@[simp, grind =]
theorem eval_polyAugBracketMatrix {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (z : Fin n → F) :
    (polyAugBracketMatrix b δ).map (MvPolynomial.eval z) = augBracketMatrix b δ z := by
  ext k (j | u)
  · simp only [Matrix.map_apply, polyAugBracketMatrix_apply_inl, augBracketMatrix_apply_inl]
    exact congr_fun (congr_fun (eval_polyBracketMatrix b z) k) j
  · simp only [Matrix.map_apply, polyAugBracketMatrix_apply_inr, augBracketMatrix_apply_inr,
      eval_polyDerivVec]

/-- The set `K_r(z)` of all `r × r` minors of `polyBracketMatrix b`. -/
noncomputable def bracketMinors {n : ℕ} (b : Module.Basis (Fin n) F g) (r : ℕ) :
    Set (MvPolynomial (Fin n) F) :=
  Set.range fun p : (Fin r ↪ Fin n) × (Fin r ↪ Fin n) ↦
    ((polyBracketMatrix b).submatrix p.1 p.2).det

/-- The set `K_{δ,r}(z)` of all `r × r` minors of `polyAugBracketMatrix b δ`. -/
noncomputable def augBracketMinors {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (r : ℕ) : Set (MvPolynomial (Fin n) F) :=
  Set.range fun p : (Fin r ↪ Fin n) × (Fin r ↪ Fin n ⊕ Unit) ↦
    ((polyAugBracketMatrix b δ).submatrix p.1 p.2).det

/-- The ideal `I_r(z)` in `MvPolynomial (Fin n) F` generated by all `r × r` minors of `M(z)`. -/
noncomputable def bracketMinorIdeal {n : ℕ} (b : Module.Basis (Fin n) F g) (r : ℕ) :
    Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (bracketMinors b r)

/-- The ideal `I_{δ,r}(z)` in `MvPolynomial (Fin n) F` generated by all `r × r` minors of
`M_δ(z)`. -/
noncomputable def augBracketMinorIdeal {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (r : ℕ) : Ideal (MvPolynomial (Fin n) F) :=
  Ideal.span (augBracketMinors b δ r)

/-- Evaluating an `r × r` minor of `polyBracketMatrix b` at `z` gives the corresponding minor of
`bracketMatrix b z`. -/
@[simp, grind =]
theorem eval_bracketMinor_det {n : ℕ} (b : Module.Basis (Fin n) F g) {r : ℕ}
    (row : Fin r ↪ Fin n) (col : Fin r ↪ Fin n) (z : Fin n → F) :
    MvPolynomial.eval z ((polyBracketMatrix b).submatrix row col).det =
      ((bracketMatrix b z).submatrix row col).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, eval_polyBracketMatrix]

/-- Evaluating an `r × r` minor of `polyAugBracketMatrix b δ` at `z` gives the corresponding
minor of `augBracketMatrix b δ z`. -/
@[simp, grind =]
theorem eval_augBracketMinor_det {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) {r : ℕ}
    (row : Fin r ↪ Fin n) (col : Fin r ↪ Fin n ⊕ Unit) (z : Fin n → F) :
    MvPolynomial.eval z ((polyAugBracketMatrix b δ).submatrix row col).det =
      ((augBracketMatrix b δ z).submatrix row col).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map, eval_polyAugBracketMatrix]

/-- A point `z : Fin n → F` lies in the zero locus of `bracketMinorIdeal b r` if and only if
`rank M(z) < r`. -/
theorem mem_zeroLocus_bracketMinorIdeal_iff_rank_lt {n : ℕ} (b : Module.Basis (Fin n) F g)
    (r : ℕ) (z : Fin n → F) :
    z ∈ MvPolynomial.zeroLocus F (bracketMinorIdeal b r) ↔ (bracketMatrix b z).rank < r := by
  have hiff : z ∈ MvPolynomial.zeroLocus F (bracketMinorIdeal b r) ↔
      ∀ (row : Fin r ↪ Fin n) (col : Fin r ↪ Fin n),
        ((bracketMatrix b z).submatrix row col).det = 0 := by
    rw [bracketMinorIdeal, MvPolynomial.zeroLocus_span]
    refine ⟨fun h row col ↦ ?_, fun h p hp ↦ ?_⟩
    · have h0 := h _ ⟨(row, col), rfl⟩
      rwa [MvPolynomial.aeval_eq_eval, eval_bracketMinor_det] at h0
    · obtain ⟨⟨row, col⟩, rfl⟩ := hp
      rw [MvPolynomial.aeval_eq_eval, eval_bracketMinor_det]
      exact h row col
  rw [hiff]
  cases r with
  | zero =>
    simp only [Nat.not_lt_zero, iff_false, not_forall]
    refine ⟨Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, ?_⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  | succ m =>
    rw [Nat.lt_succ_iff, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]

/-- A point `z : Fin n → F` lies in the zero locus of `augBracketMinorIdeal b δ r` if and only if
`rank M_δ(z) < r`. -/
theorem mem_zeroLocus_augBracketMinorIdeal_iff_rank_lt {n : ℕ} (b : Module.Basis (Fin n) F g)
    (δ : LieDerivation F g g) (r : ℕ) (z : Fin n → F) :
    z ∈ MvPolynomial.zeroLocus F (augBracketMinorIdeal b δ r) ↔
      (augBracketMatrix b δ z).rank < r := by
  have hiff : z ∈ MvPolynomial.zeroLocus F (augBracketMinorIdeal b δ r) ↔
      ∀ (row : Fin r ↪ Fin n) (col : Fin r ↪ Fin n ⊕ Unit),
        ((augBracketMatrix b δ z).submatrix row col).det = 0 := by
    rw [augBracketMinorIdeal, MvPolynomial.zeroLocus_span]
    refine ⟨fun h row col ↦ ?_, fun h p hp ↦ ?_⟩
    · have h0 := h _ ⟨(row, col), rfl⟩
      rwa [MvPolynomial.aeval_eq_eval, eval_augBracketMinor_det] at h0
    · obtain ⟨⟨row, col⟩, rfl⟩ := hp
      rw [MvPolynomial.aeval_eq_eval, eval_augBracketMinor_det]
      exact h row col
  rw [hiff]
  cases r with
  | zero =>
    simp only [Nat.not_lt_zero, iff_false, not_forall]
    refine ⟨Function.Embedding.ofIsEmpty, Function.Embedding.ofIsEmpty, ?_⟩
    rw [Matrix.det_isEmpty]
    exact one_ne_zero
  | succ m =>
    rw [Nat.lt_succ_iff, Matrix.rank_le_iff_forall_det_submatrix_eq_zero]

/-! ### 4. Nullstellensatz radical criterion and `r > 1` counterexample -/

/-- If `δ` is not almost-inner, there exist `r ≥ 1` and `w ∈ augBracketMinorIdeal b δ r` such
that `w ∉ (bracketMinorIdeal b r).radical` (over any field `F`). -/
theorem exists_mem_augBracketMinorIdeal_not_mem_radical_of_not_mem_almostInner {n : ℕ}
    (b : Module.Basis (Fin n) F g) {δ : LieDerivation F g g}
    (hδ : δ ∉ almostInnerDerivations F g) :
    ∃ r ≥ 1, ∃ w ∈ augBracketMinorIdeal b δ r, w ∉ (bracketMinorIdeal b r).radical := by
  rw [mem_almostInnerDerivations_iff_rank_eq b] at hδ
  push Not at hδ
  obtain ⟨z, hz_ne⟩ := hδ
  have hlt : (bracketMatrix b z).rank < (augBracketMatrix b δ z).rank :=
    lt_of_le_of_ne (rank_bracketMatrix_le_augBracketMatrix b δ z) hz_ne
  set r := (augBracketMatrix b δ z).rank
  have hr_pos : 1 ≤ r := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) hlt)
  obtain ⟨row, col, hdet⟩ :=
    (Matrix.le_rank_iff_exists_det_submatrix_ne_zero (A := augBracketMatrix b δ z) (p := r)).mp
      le_rfl
  let w : MvPolynomial (Fin n) F := ((polyAugBracketMatrix b δ).submatrix row col).det
  refine ⟨r, hr_pos, w, Ideal.subset_span ⟨(row, col), rfl⟩, fun hrad ↦ ?_⟩
  have hz_locus : z ∈ MvPolynomial.zeroLocus F (bracketMinorIdeal b r) :=
    (mem_zeroLocus_bracketMinorIdeal_iff_rank_lt b r z).mpr hlt
  have hvan :=
    MvPolynomial.radical_le_vanishingIdeal_zeroLocus (K := F) (bracketMinorIdeal b r) hrad
  have heval0 : MvPolynomial.eval z w = 0 := by
    have h0 := hvan z hz_locus
    rwa [MvPolynomial.aeval_eq_eval] at h0
  rw [eval_augBracketMinor_det] at heval0
  exact hdet heval0

/-- Over an algebraically closed field `F`, if there exist `r` and
`w ∈ augBracketMinorIdeal b δ r` with `w ∉ (bracketMinorIdeal b r).radical`, then `δ` is not
almost-inner (by Hilbert's Nullstellensatz). -/
theorem not_mem_almostInner_of_exists_not_mem_radical [IsAlgClosed F] {n : ℕ}
    (b : Module.Basis (Fin n) F g) {δ : LieDerivation F g g}
    (hex : ∃ r : ℕ, ∃ w ∈ augBracketMinorIdeal b δ r, w ∉ (bracketMinorIdeal b r).radical) :
    δ ∉ almostInnerDerivations F g := by
  obtain ⟨r, w, hw_mem, hw_not_rad⟩ := hex
  rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := F),
    MvPolynomial.mem_vanishingIdeal_iff] at hw_not_rad
  push Not at hw_not_rad
  obtain ⟨z, hz_locus, hwz_ne⟩ := hw_not_rad
  have hlt1 : (bracketMatrix b z).rank < r :=
    (mem_zeroLocus_bracketMinorIdeal_iff_rank_lt b r z).mp hz_locus
  have hz_not_aug : z ∉ MvPolynomial.zeroLocus F (augBracketMinorIdeal b δ r) := by
    intro hz_aug
    exact hwz_ne (hz_aug w hw_mem)
  have hge2 : r ≤ (augBracketMatrix b δ z).rank :=
    Nat.not_lt.mp ((mem_zeroLocus_augBracketMinorIdeal_iff_rank_lt b δ r z).not.mp hz_not_aug)
  intro haid
  have heq := (mem_almostInnerDerivations_iff_rank_eq b δ).mp haid z
  omega

/-- Over any field `F`, if `augBracketMinorIdeal b δ r ≤ (bracketMinorIdeal b r).radical` for all
`r ≥ 1`, then `δ` is almost-inner. -/
theorem mem_almostInner_of_augBracketMinorIdeal_le_radical {n : ℕ}
    (b : Module.Basis (Fin n) F g) {δ : LieDerivation F g g}
    (h : ∀ r ≥ 1, augBracketMinorIdeal b δ r ≤ (bracketMinorIdeal b r).radical) :
    δ ∈ almostInnerDerivations F g := by
  by_contra hδ
  obtain ⟨r, hr, w, hw, hnotrad⟩ :=
    exists_mem_augBracketMinorIdeal_not_mem_radical_of_not_mem_almostInner b hδ
  exact hnotrad (h r hr hw)

/-- Over an algebraically closed field `F`, `δ` is almost-inner if and only if
`augBracketMinorIdeal b δ r ≤ (bracketMinorIdeal b r).radical` for all `r ≥ 1`. -/
theorem mem_almostInner_iff_augBracketMinorIdeal_le_radical [IsAlgClosed F] {n : ℕ}
    (b : Module.Basis (Fin n) F g) (δ : LieDerivation F g g) :
    δ ∈ almostInnerDerivations F g ↔
      ∀ r ≥ 1, augBracketMinorIdeal b δ r ≤ (bracketMinorIdeal b r).radical := by
  refine ⟨fun haid r _ w hw ↦ ?_, mem_almostInner_of_augBracketMinorIdeal_le_radical b⟩
  by_contra hnotrad
  exact not_mem_almostInner_of_exists_not_mem_radical b ⟨r, w, hw, hnotrad⟩ haid

end MatricesAndRank

section AbelianCounterexample

/-- Standard basis of the abelian Lie algebra `LieAlgebra.AbelianLie (Fin n → F)`. -/
noncomputable def abelianStdBasis (F : Type*) [Field F] (n : ℕ) :
    Module.Basis (Fin n) F (LieAlgebra.AbelianLie (Fin n → F)) :=
  (Pi.basisFun F (Fin n)).map (LieAlgebra.AbelianLie.linearEquiv F (Fin n → F))

/-- The identity linear map as a Lie derivation on any abelian Lie algebra
`LieAlgebra.AbelianLie M`. -/
def abelianIdDerivation (F M : Type*) [Field F] [AddCommGroup M] [Module F M] :
    LieDerivation F (LieAlgebra.AbelianLie M) (LieAlgebra.AbelianLie M) where
  toLinearMap := LinearMap.id
  leibniz' _ _ := by simp

/-- Evaluation of `abelianIdDerivation`. -/
@[simp, grind =]
theorem abelianIdDerivation_apply (F M : Type*) [Field F] [AddCommGroup M] [Module F M]
    (x : LieAlgebra.AbelianLie M) :
    abelianIdDerivation F M x = x :=
  (rfl)

/-- All structure constants of `abelianStdBasis F n` vanish. -/
@[simp, grind =]
theorem structureConstants_abelianStdBasis (F : Type*) [Field F] (n : ℕ) (i j k : Fin n) :
    structureConstants (abelianStdBasis F n) i j k = 0 := by
  have hsum := basis_lie_eq_sum (abelianStdBasis F n) i j
  rw [LieAlgebra.AbelianLie.lie_eq_zero] at hsum
  have hcoeff := congrArg (fun x ↦ (abelianStdBasis F n).repr x k) hsum
  simpa [Finsupp.single_apply] using hcoeff.symm

/-- The polynomial bracket matrix of `abelianStdBasis F n` is identically zero. -/
@[simp, grind =]
theorem polyBracketMatrix_abelianStdBasis (F : Type*) [Field F] (n : ℕ) :
    polyBracketMatrix (abelianStdBasis F n) = 0 := by
  ext k j
  simp

/-- Counterexample to the literal `r > 1` statement of Corollary `\ref{cor}`: on the
2-dimensional abelian Lie algebra `LieAlgebra.AbelianLie (Fin 2 → F)` with standard basis, the
identity derivation `δ` satisfies `augBracketMinorIdeal b δ r ≤ (bracketMinorIdeal b r).radical`
for every `r > 1`, yet `δ` is not almost-inner. -/
theorem counterexample_cor_gt_one (F : Type*) [Field F] :
    let b := abelianStdBasis F 2
    let δ := abelianIdDerivation F (Fin 2 → F)
    (∀ r > 1, augBracketMinorIdeal b δ r ≤ (bracketMinorIdeal b r).radical) ∧
      δ ∉ almostInnerDerivations F (LieAlgebra.AbelianLie (Fin 2 → F)) := by
  intro b δ
  refine ⟨fun r hr ↦ ?_, fun haid ↦ ?_⟩
  · rw [augBracketMinorIdeal, Ideal.span_le]
    rintro _ ⟨⟨row, col⟩, rfl⟩
    have hr_le : r ≤ 2 := by
      simpa using Fintype.card_le_of_injective row row.injective
    have hr_eq : r = 2 := by omega
    subst hr_eq
    have hex_inl : ∃ a : Fin 2, ∃ j : Fin 2, col a = Sum.inl j := by
      cases h0 : col 0 with
      | inl j => exact ⟨0, j, h0⟩
      | inr u0 =>
        cases h1 : col 1 with
        | inl j => exact ⟨1, j, h1⟩
        | inr u1 =>
          have h01 : (0 : Fin 2) = 1 :=
            col.injective (h0.trans (Subsingleton.elim u0 u1 ▸ h1.symm))
          exact absurd h01 (by decide)
    obtain ⟨a, j, ha⟩ := hex_inl
    have hdet0 : ((polyAugBracketMatrix b δ).submatrix row col).det = 0 := by
      refine Matrix.det_eq_zero_of_column_eq_zero a fun i ↦ ?_
      simp [Matrix.submatrix_apply, ha, b]
    dsimp only
    rw [hdet0]
    exact Submodule.zero_mem _
  · rw [mem_almostInnerDerivations_iff, isAlmostInner_iff] at haid
    obtain ⟨x, hx⟩ := haid (b 0)
    have hne : b 0 ≠ 0 := b.ne_zero 0
    simp only [δ, abelianIdDerivation_apply, LieAlgebra.AbelianLie.lie_eq_zero] at hx
    exact hne hx

end AbelianCounterexample

/-! ### 5. Rabinowitsch witness refinement -/

section RabinowitschRefinement

variable {F g : Type*} [Field F] [LieRing g] [LieAlgebra F g]

/-- If `w ∈ augBracketMinorIdeal b δ r` and `(z, y) : (Fin n → F) × F` satisfies
`z ∈ MvPolynomial.zeroLocus F (bracketMinorIdeal b r)` and `MvPolynomial.eval z w * y = 1`, then
`δ ∉ pointwiseInnerSubspace V (basisVec b z)` and `pointwiseInnerSubspace V (basisVec b z) < ⊤`. -/
theorem rabinowitsch_refinement_strict_lt {n : ℕ} (b : Module.Basis (Fin n) F g)
    (V : Submodule F (LieDerivation F g g)) (δ : V) (r : ℕ)
    {w : MvPolynomial (Fin n) F}
    (hw : w ∈ augBracketMinorIdeal b (δ : LieDerivation F g g) r)
    {z : Fin n → F} {y : F}
    (hz : z ∈ MvPolynomial.zeroLocus F (bracketMinorIdeal b r))
    (hwy : MvPolynomial.eval z w * y = 1) :
    δ ∉ pointwiseInnerSubspace V (basisVec b z) ∧
      pointwiseInnerSubspace V (basisVec b z) < ⊤ := by
  have hwz_ne : MvPolynomial.eval z w ≠ 0 := left_ne_zero_of_mul_eq_one hwy
  have hz_not_aug : z ∉ MvPolynomial.zeroLocus F
      (augBracketMinorIdeal b (δ : LieDerivation F g g) r) := by
    intro hz_aug
    have h0 := hz_aug w hw
    rw [MvPolynomial.aeval_eq_eval] at h0
    exact hwz_ne h0
  have hlt1 : (bracketMatrix b z).rank < r :=
    (mem_zeroLocus_bracketMinorIdeal_iff_rank_lt b r z).mp hz
  have hge2 : r ≤ (augBracketMatrix b (δ : LieDerivation F g g) z).rank :=
    Nat.not_lt.mp ((mem_zeroLocus_augBracketMinorIdeal_iff_rank_lt b _ r z).not.mp hz_not_aug)
  have hnotmem : δ ∉ pointwiseInnerSubspace V (basisVec b z) := by
    intro hmem
    obtain ⟨x, hx⟩ := (mem_pointwiseInnerSubspace_basisVec_iff_exists_mulVec b V δ z).mp hmem
    have hrk := (rank_bracketMatrix_eq_augBracketMatrix_iff b _ z).mpr ⟨x, hx⟩
    omega
  refine ⟨hnotmem, lt_of_le_of_ne le_top fun htop ↦ hnotmem ?_⟩
  rw [htop]
  exact Submodule.mem_top

/-- Mapped submodule version of `rabinowitsch_refinement_strict_lt` inside
`Submodule F (LieDerivation F g g)`:
`(pointwiseInnerSubspace V (basisVec b z)).map V.subtype < V`. -/
theorem rabinowitsch_refinement_map_strict_lt {n : ℕ} (b : Module.Basis (Fin n) F g)
    (V : Submodule F (LieDerivation F g g)) (δ : V) (r : ℕ)
    {w : MvPolynomial (Fin n) F}
    (hw : w ∈ augBracketMinorIdeal b (δ : LieDerivation F g g) r)
    {z : Fin n → F} {y : F}
    (hz : z ∈ MvPolynomial.zeroLocus F (bracketMinorIdeal b r))
    (hwy : MvPolynomial.eval z w * y = 1) :
    (pointwiseInnerSubspace V (basisVec b z)).map V.subtype < V := by
  have hlt := (rabinowitsch_refinement_strict_lt b V δ r hw hz hwy).2
  have hmap := Submodule.map_strictMono_of_injective V.injective_subtype hlt
  rwa [Submodule.map_top, Submodule.range_subtype] at hmap

end RabinowitschRefinement

end Papers.arxiv_2403_05905
