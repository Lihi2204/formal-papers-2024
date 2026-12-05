module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramon Códamo, Plamen Koshlukov, "WEAK
   $G$-IDENTITIES FOR THE PAIR $(M_2( \mathbb{C}),sl_2( \mathbb{C}))$", arXiv:2402.13986,
   https://arxiv.org/abs/2402.13986, DOI: https://doi.org/10.1007/s10468-024-10309-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.GroupAction.Basic
public import Papers.arxiv_2402_13986.PolyhedralActions

import Mathlib.Data.List.Sort
import Mathlib.Tactic.NoncommRing

/-!
# Polyhedral Group Weak $G$-Identities: Basis, Normal Forms, and Spanning

This module formalizes the defining basis, soundness (`\label{Lema13}`), normal-form monomials
$(\mathcal{B}_1)$–$(\mathcal{B}_4)$, and normal-form spanning (`\label{Lema14}`) for Section 4
("The groups $A_4$, $A_5$ and $S_4$") of `arXiv:2402.13986`:

1. **Matrix-unit $G$-operators and defining basis (`polyhedralEpsOp`, `polyhedralBasis`)**:
   given Wedderburn matrix units $\varepsilon_{ij} \in \mathbb{C}G$ ($i, j \in \mathrm{Fin}\,3$),
   formalizes the $G$-polynomial operators $\varepsilon_{ij}(x)$ and the eight families of weak
   $G$-identities from `\label{Lema13}`, proving soundness (`polyhedralBasis_subset_weakGTIdeal`)
   and the `sl2StdBasis` evaluation formula.
2. **Normal-form monomials (`PolyhedralTail`, `PolyhedralNormalWord`, `polyhedralNormalSet`)**:
   formalizes the pair order `polyhedralPairLe`, tail validity
   $(\mathcal{B}_3)$–$(\mathcal{B}_4)$, multidegree extraction, and uniqueness of sorted pair lists
   by multidegree (`sorted_pairList_eq_of_multideg_eq`).
3. **Spanning modulo the basis ideal (`exists_sub_finsupp_polyhedralNormalWord_mem`)**:
   proves `\label{Lema14}`, reducing every $G$-polynomial in `FreeAlgebra ℂ (ℕ × G)` modulo
   `FreeAlgebra.weakGTIdealSpan ℂ (polyhedralBasis G ε)` to a finite $\mathbb{C}$-linear
   combination of normal-form monomials in `polyhedralNormalSet ε`.

## Main declarations

- `polyhedralVar`, `polyhedralEpsOp`, `polyhedralEpsVar`, `polyhedralBasis`,
  `polyhedralBasisIdeal`, `polyhedralBasis_subset_weakGTIdeal`.
- `PolyhedralTail`, `polyhedralPairLe`, `PolyhedralNormalWord`, `polyhedralLeftProd`,
  `polyhedralNormalSet`, `pairListMultideg`, `sorted_pairList_eq_of_multideg_eq`.
- `exists_sub_finsupp_polyhedralNormalWord_mem`.

## Source correspondence

- `\label{Lema13}` (`main.tex`):
  `polyhedralBasis`, `polyhedralBasis_subset_weakGTIdeal`.
- `\label{Lema14}` (`main.tex`):
  `PolyhedralNormalWord`, `exists_sub_finsupp_polyhedralNormalWord_mem`.

## Formalization notes

None.
-/

@[expose] public section

open scoped MatrixGroups MonoidAlgebra

namespace Papers.arxiv_2402_13986

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Matrix-Unit Operators, Basis Identities, and Soundness -/

section Definitions

/-- The neutral indeterminate `x_k = FreeAlgebra.ι ℂ (k, 1)` in `FreeAlgebra ℂ (ℕ × G)`. -/
abbrev polyhedralVar (G : Type*) [Group G] (k : ℕ) : FreeAlgebra ℂ (ℕ × G) :=
  FreeAlgebra.ι ℂ (k, (1 : G))

/-- The $G$-operator $\varepsilon_{ij}$ acting on `FreeAlgebra ℂ (ℕ × G)` via
`Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G) (ε i j)`. -/
noncomputable def polyhedralEpsOp {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (i j : Fin 3) : FreeAlgebra ℂ (ℕ × G) →ₗ[ℂ] FreeAlgebra ℂ (ℕ × G) :=
  Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G) (ε i j)

/-- Definitional characterization of `polyhedralEpsOp`. -/
theorem polyhedralEpsOp_def {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G]) (i j : Fin 3) :
    polyhedralEpsOp ε i j = Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G) (ε i j) :=
  rfl

/-- Applying `polyhedralEpsOp ε i j` to the neutral generator `x_k`. -/
noncomputable abbrev polyhedralEpsVar {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (i j : Fin 3) (k : ℕ) : FreeAlgebra ℂ (ℕ × G) :=
  polyhedralEpsOp ε i j (polyhedralVar G k)

variable (G : Type*) [Group G]

/-- The eight families of weak $G$-identities forming the basis for $(M_2(\mathbb{C}),
\mathfrak{sl}_2(\mathbb{C}))$ with respect to matrix units `ε : Fin 3 → Fin 3 → ℂ[G]`. -/
noncomputable def polyhedralBasis (ε : Fin 3 → Fin 3 → ℂ[G]) :
    Set (FreeAlgebra ℂ (ℕ × G)) :=
  {polyhedralEpsVar ε 0 0 0 + polyhedralEpsVar ε 1 1 0 + polyhedralEpsVar ε 2 2 0 -
      polyhedralVar G 0} ∪
  {f | ∃ α β : Fin 3, f = polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1 -
      polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε 0 α 0} ∪
  {f | ∃ i j α : Fin 3, (i = 1 ∨ i = 2) ∧ f = polyhedralEpsVar ε 0 α 0 *
      polyhedralEpsVar ε i j 1 + polyhedralEpsVar ε i j 1 * polyhedralEpsVar ε 0 α 0} ∪
  {f | ∃ i j α β γ : Fin 3, (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) ∧ i ≠ j ∧
    f = polyhedralEpsVar ε i α 0 * polyhedralEpsVar ε j β 1 * polyhedralEpsVar ε i γ 2 -
        polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε i γ 2} ∪
  {f | ∃ i α β : Fin 3, (i = 1 ∨ i = 2) ∧
    f = polyhedralEpsVar ε i α 0 * polyhedralEpsVar ε i β 1} ∪
  {f | ∃ α β : Fin 3, f = polyhedralEpsVar ε 2 α 0 * polyhedralEpsVar ε 1 β 1 +
      polyhedralEpsVar ε 1 β 1 * polyhedralEpsVar ε 2 α 0 -
      polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1} ∪
  {f | ∃ j α β : Fin 3, (j = 1 ∨ j = 2) ∧ f = polyhedralEpsVar ε 0 α 0 *
      polyhedralEpsVar ε j β 1 - polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε j α 0} ∪
  {f | ∃ α β : Fin 3, f = polyhedralEpsVar ε 1 α 0 * polyhedralEpsVar ε 2 β 1 -
      polyhedralEpsVar ε 1 β 1 * polyhedralEpsVar ε 2 α 0}

/-- Definitional characterization of `polyhedralBasis`. -/
theorem polyhedralBasis_def (ε : Fin 3 → Fin 3 → ℂ[G]) :
    polyhedralBasis G ε =
      {polyhedralEpsVar ε 0 0 0 + polyhedralEpsVar ε 1 1 0 + polyhedralEpsVar ε 2 2 0 -
          polyhedralVar G 0} ∪
      {f | ∃ α β : Fin 3, f = polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1 -
          polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε 0 α 0} ∪
      {f | ∃ i j α : Fin 3, (i = 1 ∨ i = 2) ∧ f = polyhedralEpsVar ε 0 α 0 *
          polyhedralEpsVar ε i j 1 + polyhedralEpsVar ε i j 1 * polyhedralEpsVar ε 0 α 0} ∪
      {f | ∃ i j α β γ : Fin 3, (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) ∧ i ≠ j ∧
        f = polyhedralEpsVar ε i α 0 * polyhedralEpsVar ε j β 1 * polyhedralEpsVar ε i γ 2 -
            polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε i γ 2} ∪
      {f | ∃ i α β : Fin 3, (i = 1 ∨ i = 2) ∧
        f = polyhedralEpsVar ε i α 0 * polyhedralEpsVar ε i β 1} ∪
      {f | ∃ α β : Fin 3, f = polyhedralEpsVar ε 2 α 0 * polyhedralEpsVar ε 1 β 1 +
          polyhedralEpsVar ε 1 β 1 * polyhedralEpsVar ε 2 α 0 -
          polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1} ∪
      {f | ∃ j α β : Fin 3, (j = 1 ∨ j = 2) ∧ f = polyhedralEpsVar ε 0 α 0 *
          polyhedralEpsVar ε j β 1 - polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε j α 0} ∪
      {f | ∃ α β : Fin 3, f = polyhedralEpsVar ε 1 α 0 * polyhedralEpsVar ε 2 β 1 -
          polyhedralEpsVar ε 1 β 1 * polyhedralEpsVar ε 2 α 0} := rfl

/-- The weak $G$-ideal generated by `polyhedralBasis G ε`. -/
noncomputable abbrev polyhedralBasisIdeal (ε : Fin 3 → Fin 3 → ℂ[G]) :
    TwoSidedIdeal (FreeAlgebra ℂ (ℕ × G)) :=
  FreeAlgebra.weakGTIdealSpan ℂ (polyhedralBasis G ε)

end Definitions

section Soundness

variable {G : Type*} [Group G]

/-- Conjugation by `pglConjHom.comp φ` preserves $\mathfrak{sl}_2(\mathbb{C})$. -/
theorem pglConjHom_mem_sl2_isGInvariant (φ : G →* PGL(2, ℂ)) :
    Algebra.IsGInvariantLieSubalgebra (pglConjHom.comp φ)
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
  fun g _ hx ↦ mem_sl2_pglConjHom (φ g) hx

private theorem sl2_std_coord (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    X = X.1 0 0 • sl2StdBasis 0 +
        X.1 0 1 • sl2StdBasis 1 +
        X.1 1 0 • sl2StdBasis 2 := by
  apply Subtype.ext
  have htr : X.1 0 0 + X.1 1 1 = 0 := by
    simpa [Matrix.trace, Fin.sum_univ_two] using LieAlgebra.SpecialLinear.mem_sl_iff.mp X.2
  have h11 : X.1 1 1 = -X.1 0 0 := eq_neg_of_add_eq_zero_left (add_comm (X.1 0 0) (X.1 1 1) ▸ htr)
  ext i j; fin_cases i <;> fin_cases j <;> simp [h11]

private theorem groupAlgebraRep_pglConjHom_eq_sl2Rep (φ : G →* PGL(2, ℂ)) (a : ℂ[G])
    (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :
    Algebra.groupAlgebraRep (pglConjHom.comp φ) a X.1 =
      ((pglSl2Rep φ).asAlgebraHom a X : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]; rfl
  | single g r =>
    simp only [Algebra.groupAlgebraRep_single, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, SetLike.val_smul, coe_pglSl2Rep_apply, MonoidHom.comp_apply]

/-- Evaluation of the $G$-operator $\varepsilon_{ij}(x_k)$ on traceless $2 \times 2$ complex
matrices when $\varepsilon_{ij}$ acts as the canonical matrix unit on `sl2StdBasis`. -/
theorem liftG_polyhedralEpsOp_sl2 (φ : G →* PGL(2, ℂ)) {ε : Fin 3 → Fin 3 → ℂ[G]}
    (hact : ∀ i j k : Fin 3,
      (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
        if j = k then sl2StdBasis i else 0)
    (v : ℕ → Matrix (Fin 2) (Fin 2) ℂ) (hv : ∀ k, v k ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℂ)
    (i j : Fin 3) (k : ℕ) :
    FreeAlgebra.liftG ℂ (pglConjHom.comp φ) v (polyhedralEpsVar ε i j k) =
      (![v k 0 0, v k 0 1, v k 1 0] j) •
        (sl2StdBasis i : Matrix (Fin 2) (Fin 2) ℂ) := by
  let vk : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ := ⟨v k, hv k⟩
  rw [polyhedralEpsVar, polyhedralEpsOp_def, FreeAlgebra.liftG_groupAlgebraRep,
    FreeAlgebra.liftG_ι, map_one, AlgEquiv.one_apply]
  change Algebra.groupAlgebraRep (pglConjHom.comp φ) (ε i j) vk.1 = _
  rw [groupAlgebraRep_pglConjHom_eq_sl2Rep]
  conv_lhs => rw [sl2_std_coord vk]
  simp only [map_add, map_smul, hact]; fin_cases j <;> simp [vk]

private lemma sl2_std_mul_table :
    ((sl2StdBasis 0 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 0 = 1) ∧
    ((sl2StdBasis 0 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 1 = sl2StdBasis 1) ∧
    ((sl2StdBasis 1 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 0 = -sl2StdBasis 1) ∧
    ((sl2StdBasis 0 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 2 = -sl2StdBasis 2) ∧
    ((sl2StdBasis 2 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 0 = sl2StdBasis 2) ∧
    ((sl2StdBasis 1 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 1 = 0) ∧
    ((sl2StdBasis 2 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 2 = 0) ∧
    ((sl2StdBasis 1 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 2 +
      (sl2StdBasis 2 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 1 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])

/-- **Soundness (`\label{Lema13}`)**: whenever the group-algebra elements `ε : Fin 3 → Fin 3 → ℂ[G]`
act on $\mathfrak{sl}_2(\mathbb{C})$ as the canonical matrix units in `sl2StdBasis`, all eight
families of identities in `polyhedralBasis G ε` are weak $G$-identities of $(M_2(\mathbb{C}),
\mathfrak{sl}_2(\mathbb{C}))$. -/
theorem polyhedralBasis_subset_weakGTIdeal (φ : G →* PGL(2, ℂ)) {ε : Fin 3 → Fin 3 → ℂ[G]}
    (hact : ∀ i j k : Fin 3,
      (pglSl2Rep φ).asAlgebraHom (ε i j) (sl2StdBasis k) =
        if j = k then sl2StdBasis i else 0) :
    polyhedralBasis G ε ⊆
      (Algebra.weakGTIdeal ℂ ℕ (pglConjHom.comp φ)
        (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) : Set (FreeAlgebra ℂ (ℕ × G))) := by
  intro f hf
  rw [SetLike.mem_coe, Algebra.mem_weakGTIdeal_iff, Algebra.satisfiesWeakGPoly_iff]
  intro v hv
  have heval := liftG_polyhedralEpsOp_sl2 φ hact v hv
  obtain ⟨h00, h01, h10, h02, h20, h11, h22, h12⟩ := sl2_std_mul_table
  rcases hf with (((((((hf | hf) | hf) | hf) | hf) | hf) | hf) | hf)
  · rcases hf with rfl
    simp only [map_sub, map_add, heval, FreeAlgebra.liftG_ι, map_one, AlgEquiv.one_apply]
    have hsum' := congrArg Subtype.val (sl2_std_coord ⟨v 0, hv 0⟩)
    change v 0 = v 0 0 0 • (sl2StdBasis 0 : Matrix (Fin 2) (Fin 2) ℂ) +
      v 0 0 1 • (sl2StdBasis 1 : Matrix (Fin 2) (Fin 2) ℂ) +
      v 0 1 0 • (sl2StdBasis 2 : Matrix (Fin 2) (Fin 2) ℂ) at hsum'
    have h2 : ![v 0 0 0, v 0 0 1, v 0 1 0] (2 : Fin 3) = v 0 1 0 := rfl
    have h1 : ![v 0 0 0, v 0 0 1, v 0 1 0] (1 : Fin 3) = v 0 0 1 := rfl
    have h0 : ![v 0 0 0, v 0 0 1, v 0 1 0] (0 : Fin 3) = v 0 0 0 := rfl
    rw [h0, h1, h2, ← hsum', sub_self]
  · rcases hf with ⟨α, β, rfl⟩
    simp only [map_sub, map_mul, heval, smul_mul_smul_comm]
    rw [mul_comm (![v 0 0 0, v 0 0 1, v 0 1 0] α), sub_self]
  · rcases hf with ⟨i, j, α, hi, rfl⟩
    simp only [map_add, map_mul, heval, smul_mul_smul_comm]
    rw [mul_comm (![v 0 0 0, v 0 0 1, v 0 1 0] α)]
    rcases hi with rfl | rfl
    · rw [h01, h10, smul_neg, add_neg_cancel]
    · rw [h02, h20, smul_neg, neg_add_cancel]
  · rcases hf with ⟨i, j, α, β, γ, hi, hj, hij, rfl⟩
    simp only [map_sub, map_mul, heval, smul_mul_smul_comm]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · exact absurd rfl hij
    · have h121 :
          (sl2StdBasis 1 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 2 * sl2StdBasis 1 =
            sl2StdBasis 1 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h121, h00, one_mul, sub_self]
    · have h212 :
          (sl2StdBasis 2 : Matrix (Fin 2) (Fin 2) ℂ) * sl2StdBasis 1 * sl2StdBasis 2 =
            sl2StdBasis 2 := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [h212, h00, one_mul, sub_self]
    · exact absurd rfl hij
  · rcases hf with ⟨i, α, β, hi, rfl⟩
    simp only [map_mul, heval, smul_mul_smul_comm]
    rcases hi with rfl | rfl
    · rw [h11, smul_zero]
    · rw [h22, smul_zero]
  · rcases hf with ⟨α, β, rfl⟩
    simp only [map_sub, map_add, map_mul, heval, smul_mul_smul_comm]
    rw [mul_comm (![v 1 0 0, v 1 0 1, v 1 1 0] β), ← smul_add, add_comm, h12, h00, sub_self]
  · rcases hf with ⟨j, α, β, hj, rfl⟩
    simp only [map_sub, map_mul, heval, smul_mul_smul_comm]
    rw [mul_comm (![v 1 0 0, v 1 0 1, v 1 1 0] β), sub_self]
  · rcases hf with ⟨α, β, rfl⟩
    simp only [map_sub, map_mul, heval, smul_mul_smul_comm]
    rw [mul_comm (![v 1 0 0, v 1 0 1, v 1 1 0] β), sub_self]

end Soundness

/-! ### 2. Normal-Form Monomials and Pair Ordering -/

section NormalForms

/-- The four possible right-hand tail shapes $u_2$ in a polyhedral normal-form monomial
$u = u_1 u_2 \in B$. -/
inductive PolyhedralTail where
  /-- Empty tail $u_2 = 1$. -/
  | one : PolyhedralTail
  /-- Single `1`-indexed tail $u_2 = \varepsilon_{1j}(x_\alpha)$. -/
  | eps1 (j : Fin 3) (α : ℕ) : PolyhedralTail
  /-- Single `2`-indexed tail $u_2 = \varepsilon_{2j}(x_\alpha)$. -/
  | eps2 (j : Fin 3) (α : ℕ) : PolyhedralTail
  /-- Double tail $u_2 = \varepsilon_{1i}(x_\alpha)\varepsilon_{2j}(x_\beta)$. -/
  | eps12 (i : Fin 3) (α : ℕ) (j : Fin 3) (β : ℕ) : PolyhedralTail
  deriving DecidableEq

/-- The lexicographic order on pairs `(j, α) : Fin 3 × ℕ` corresponding to
$a_0 < a_1 < \cdots < b_0 < b_1 < \cdots < c_0 < c_1 < \cdots$. -/
def polyhedralPairLe (p q : Fin 3 × ℕ) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)

instance instDecidableRelPolyhedralPairLe : DecidableRel polyhedralPairLe :=
  fun p q ↦ inferInstanceAs (Decidable (p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 ≤ q.2)))

theorem polyhedralPairLe_refl (p : Fin 3 × ℕ) : polyhedralPairLe p p :=
  Or.inr ⟨rfl, le_rfl⟩

theorem polyhedralPairLe_trans {p q r : Fin 3 × ℕ} (hpq : polyhedralPairLe p q)
    (hqr : polyhedralPairLe q r) : polyhedralPairLe p r := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqr with h3 | ⟨h3, h4⟩
  · exact Or.inl (lt_trans h1 h3)
  · exact Or.inl (h3 ▸ h1)
  · exact Or.inl (h1 ▸ h3)
  · exact Or.inr ⟨h1.trans h3, le_trans h2 h4⟩

theorem polyhedralPairLe_antisymm {p q : Fin 3 × ℕ} (hpq : polyhedralPairLe p q)
    (hqp : polyhedralPairLe q p) : p = q := by
  rcases hpq with h1 | ⟨h1, h2⟩ <;> rcases hqp with h3 | ⟨h3, h4⟩
  · exact absurd (lt_trans h1 h3) (lt_irrefl _)
  · exact absurd (h3 ▸ h1) (lt_irrefl _)
  · exact absurd (h1 ▸ h3) (lt_irrefl _)
  · exact Prod.ext h1 (le_antisymm h2 h4)

theorem polyhedralPairLe_total (p q : Fin 3 × ℕ) :
    polyhedralPairLe p q ∨ polyhedralPairLe q p := by
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases le_total p.2 q.2 with h2 | h2
    · exact Or.inl (Or.inr ⟨h, h2⟩)
    · exact Or.inr (Or.inr ⟨h.symm, h2⟩)
  · exact Or.inr (Or.inl h)

instance instIsTotalPolyhedralPairLe : Std.Total polyhedralPairLe where
  total := polyhedralPairLe_total

instance instIsTransPolyhedralPairLe : IsTrans (Fin 3 × ℕ) polyhedralPairLe where
  trans _ _ _ := polyhedralPairLe_trans

/-- Tail compatibility condition $(\mathcal{B}_3)$ and $(\mathcal{B}_4)$ on `(u1, tail)`. -/
def PolyhedralTail.Valid (u1 : List (Fin 3 × ℕ)) : PolyhedralTail → Prop
  | .one => True
  | .eps1 j α => ∀ p ∈ u1, polyhedralPairLe p (j, α)
  | .eps2 j α => ∀ p ∈ u1, polyhedralPairLe p (j, α)
  | .eps12 i α j β =>
      (∀ p ∈ u1, polyhedralPairLe p (i, α) ∧ polyhedralPairLe p (j, β)) ∧
      polyhedralPairLe (i, α) (j, β)

instance instDecidablePolyhedralTailValid (u1 : List (Fin 3 × ℕ)) (t : PolyhedralTail) :
    Decidable (t.Valid u1) :=
  match t with
  | .one => isTrue trivial
  | .eps1 _ _ => inferInstanceAs (Decidable (∀ p ∈ u1, _))
  | .eps2 _ _ => inferInstanceAs (Decidable (∀ p ∈ u1, _))
  | .eps12 _ _ _ _ => inferInstanceAs (Decidable ((∀ p ∈ u1, _ ∧ _) ∧ _))

/-- A normal-form monomial $u = u_1 u_2 \in B$ satisfying $(\mathcal{B}_1)$–$(\mathcal{B}_4)$. -/
@[ext]
structure PolyhedralNormalWord where
  /-- The sorted list of pairs `(s, p)` corresponding to factors $\varepsilon_{0s}(x_p)$ in $u_1$.
  -/
  u1 : List (Fin 3 × ℕ)
  /-- The right-hand tail factor $u_2$. -/
  u2 : PolyhedralTail
  /-- $(\mathcal{B}_1)$: `u1` is sorted nondecreasingly under `polyhedralPairLe`. -/
  u1_sorted : u1.Pairwise polyhedralPairLe
  /-- $(\mathcal{B}_3)$–$(\mathcal{B}_4)$: tail dominance and ordering condition. -/
  u2_valid : u2.Valid u1
  deriving DecidableEq

/-- Evaluate a `PolyhedralTail` as a polynomial in `FreeAlgebra ℂ (ℕ × G)`. -/
noncomputable def PolyhedralTail.toPoly {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G]) :
    PolyhedralTail → FreeAlgebra ℂ (ℕ × G)
  | .one => 1
  | .eps1 j α => polyhedralEpsVar ε 1 j α
  | .eps2 j α => polyhedralEpsVar ε 2 j α
  | .eps12 i α j β => polyhedralEpsVar ε 1 i α * polyhedralEpsVar ε 2 j β

@[simp, grind =]
theorem PolyhedralTail.toPoly_one {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G]) :
    PolyhedralTail.one.toPoly ε = 1 := rfl
@[simp, grind =]
theorem PolyhedralTail.toPoly_eps1 {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (j : Fin 3) (α : ℕ) : (PolyhedralTail.eps1 j α).toPoly ε = polyhedralEpsVar ε 1 j α := rfl
@[simp, grind =]
theorem PolyhedralTail.toPoly_eps2 {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (j : Fin 3) (α : ℕ) : (PolyhedralTail.eps2 j α).toPoly ε = polyhedralEpsVar ε 2 j α := rfl
@[simp, grind =]
theorem PolyhedralTail.toPoly_eps12 {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (i : Fin 3) (α : ℕ) (j : Fin 3) (β : ℕ) :
    (PolyhedralTail.eps12 i α j β).toPoly ε =
      polyhedralEpsVar ε 1 i α * polyhedralEpsVar ε 2 j β := rfl

/-- Evaluate a list of pairs `(s, p)` as the product of $\varepsilon_{0s}(x_p)$. -/
noncomputable def polyhedralLeftProd {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (l : List (Fin 3 × ℕ)) : FreeAlgebra ℂ (ℕ × G) :=
  (l.map fun p ↦ polyhedralEpsVar ε 0 p.1 p.2).prod

@[simp]
theorem polyhedralLeftProd_nil {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G]) :
    polyhedralLeftProd ε [] = 1 := rfl

@[simp]
theorem polyhedralLeftProd_cons {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (p : Fin 3 × ℕ) (ps : List (Fin 3 × ℕ)) :
    polyhedralLeftProd ε (p :: ps) = polyhedralEpsVar ε 0 p.1 p.2 * polyhedralLeftProd ε ps := rfl

theorem polyhedralLeftProd_append {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (l₁ l₂ : List (Fin 3 × ℕ)) :
    polyhedralLeftProd ε (l₁ ++ l₂) = polyhedralLeftProd ε l₁ * polyhedralLeftProd ε l₂ := by
  simp [polyhedralLeftProd]

/-- Evaluate a normal-form word $u = u_1 u_2$ as a $G$-polynomial in `FreeAlgebra ℂ (ℕ × G)`. -/
noncomputable def PolyhedralNormalWord.toPoly {G : Type*} [Group G]
    (ε : Fin 3 → Fin 3 → ℂ[G]) (w : PolyhedralNormalWord) : FreeAlgebra ℂ (ℕ × G) :=
  polyhedralLeftProd ε w.u1 * w.u2.toPoly ε

/-- Definitional formula for `PolyhedralNormalWord.toPoly`. -/
theorem PolyhedralNormalWord.toPoly_def {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G])
    (w : PolyhedralNormalWord) :
    w.toPoly ε = polyhedralLeftProd ε w.u1 * w.u2.toPoly ε := rfl

/-- The set $B$ of normal-form $G$-polynomials in `FreeAlgebra ℂ (ℕ × G)`. -/
noncomputable def polyhedralNormalSet {G : Type*} [Group G] (ε : Fin 3 → Fin 3 → ℂ[G]) :
    Set (FreeAlgebra ℂ (ℕ × G)) :=
  Set.range (PolyhedralNormalWord.toPoly ε)

/-- Multidegree helper on a list of pairs `Fin 3 × ℕ`. -/
noncomputable def pairListMultideg : List (Fin 3 × ℕ) → (Fin 3 × ℕ) →₀ ℕ
  | [] => 0
  | p :: ps => Finsupp.single p 1 + pairListMultideg ps

@[simp] theorem pairListMultideg_nil : pairListMultideg [] = 0 := rfl
@[simp] theorem pairListMultideg_cons (p : Fin 3 × ℕ) (ps : List (Fin 3 × ℕ)) :
    pairListMultideg (p :: ps) = Finsupp.single p 1 + pairListMultideg ps := rfl

theorem pairListMultideg_append (l₁ l₂ : List (Fin 3 × ℕ)) :
    pairListMultideg (l₁ ++ l₂) = pairListMultideg l₁ + pairListMultideg l₂ := by
  induction l₁ with
  | nil => simp
  | cons p ps ih => simp [ih, add_assoc]

/-- The multiset of pairs `(s, p) : Fin 3 × ℕ` appearing in a `PolyhedralTail`. -/
def PolyhedralTail.toList : PolyhedralTail → List (Fin 3 × ℕ)
  | .one => []
  | .eps1 j α => [(j, α)]
  | .eps2 j α => [(j, α)]
  | .eps12 i α j β => [(i, α), (j, β)]

@[simp, grind =] theorem PolyhedralTail.toList_one : PolyhedralTail.one.toList = [] := rfl
@[simp, grind =] theorem PolyhedralTail.toList_eps1 (j : Fin 3) (α : ℕ) :
    (PolyhedralTail.eps1 j α).toList = [(j, α)] := rfl
@[simp, grind =] theorem PolyhedralTail.toList_eps2 (j : Fin 3) (α : ℕ) :
    (PolyhedralTail.eps2 j α).toList = [(j, α)] := rfl
@[simp, grind =] theorem PolyhedralTail.toList_eps12 (i : Fin 3) (α : ℕ) (j : Fin 3) (β : ℕ) :
    (PolyhedralTail.eps12 i α j β).toList = [(i, α), (j, β)] := rfl

/-- The total multidegree in `(Fin 3 × ℕ) →₀ ℕ` of a normal-form word `w : PolyhedralNormalWord`. -/
noncomputable def PolyhedralNormalWord.multideg (w : PolyhedralNormalWord) : (Fin 3 × ℕ) →₀ ℕ :=
  pairListMultideg w.u1 + pairListMultideg w.u2.toList

@[simp, grind =]
theorem PolyhedralNormalWord.multideg_def (w : PolyhedralNormalWord) :
    w.multideg = pairListMultideg w.u1 + pairListMultideg w.u2.toList := rfl

private theorem mem_pairList_of_multideg_pos :
    ∀ {l : List (Fin 3 × ℕ)} {p : Fin 3 × ℕ}, 0 < (pairListMultideg l) p → p ∈ l
  | [], p, h => by simp at h
  | q :: qs, p, h => by
    simp only [pairListMultideg_cons, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply] at h
    by_cases hqp : q = p
    · exact hqp ▸ List.mem_cons_self
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hqp), zero_add] at h
      exact List.mem_cons_of_mem q (mem_pairList_of_multideg_pos h)

private theorem multideg_pos_of_mem_pairList :
    ∀ {l : List (Fin 3 × ℕ)} {p : Fin 3 × ℕ}, p ∈ l → 0 < (pairListMultideg l) p
  | [], _, h => absurd h List.not_mem_nil
  | q :: qs, p, h => by
    simp only [pairListMultideg_cons, Finsupp.coe_add, Pi.add_apply]
    rcases List.mem_cons.mp h with rfl | hmem
    · simp
    · have hp := multideg_pos_of_mem_pairList hmem; omega

/-- Sorted lists of `Fin 3 × ℕ` pairs are uniquely determined by their multidegrees. -/
theorem sorted_pairList_eq_of_multideg_eq :
    ∀ {l₁ l₂ : List (Fin 3 × ℕ)},
      l₁.Pairwise polyhedralPairLe → l₂.Pairwise polyhedralPairLe →
      pairListMultideg l₁ = pairListMultideg l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], p :: ps, _, _, heq => by
    exfalso
    have h0 := congrArg (fun d : (Fin 3 × ℕ) →₀ ℕ ↦ d p) heq
    have hpos : 0 < pairListMultideg (p :: ps) p :=
      multideg_pos_of_mem_pairList List.mem_cons_self
    rw [← h0] at hpos; simp at hpos
  | p :: ps, [], _, _, heq => by
    exfalso
    have h0 := congrArg (fun d : (Fin 3 × ℕ) →₀ ℕ ↦ d p) heq
    have hpos : 0 < pairListMultideg (p :: ps) p :=
      multideg_pos_of_mem_pairList List.mem_cons_self
    rw [h0] at hpos; simp at hpos
  | p :: ps, q :: qs, hp, hq, heq => by
    have hq_in : p ∈ q :: qs :=
      mem_pairList_of_multideg_pos (heq ▸ multideg_pos_of_mem_pairList List.mem_cons_self)
    have hp_in : q ∈ p :: ps :=
      mem_pairList_of_multideg_pos (heq.symm ▸ multideg_pos_of_mem_pairList List.mem_cons_self)
    have hle1 : polyhedralPairLe p q := by
      rcases List.mem_cons.mp hp_in with h | hmem
      · rw [h]; exact polyhedralPairLe_refl _
      · exact (List.pairwise_cons.mp hp).1 q hmem
    have hle2 : polyhedralPairLe q p := by
      rcases List.mem_cons.mp hq_in with h | hmem
      · rw [h]; exact polyhedralPairLe_refl _
      · exact (List.pairwise_cons.mp hq).1 p hmem
    have hpq : p = q := polyhedralPairLe_antisymm hle1 hle2
    rcases hpq with rfl
    have htail : pairListMultideg ps = pairListMultideg qs := by simpa using heq
    exact congrArg (p :: ·) (sorted_pairList_eq_of_multideg_eq
      (List.pairwise_cons.mp hp).2 (List.pairwise_cons.mp hq).2 htail)

private theorem PolyhedralNormalWord.toSortedList_pairwise_and_multideg :
    ∀ w : PolyhedralNormalWord,
      (w.u1 ++ w.u2.toList).Pairwise polyhedralPairLe ∧
      pairListMultideg (w.u1 ++ w.u2.toList) = w.multideg
  | ⟨u1, .one, hs, _⟩ =>
    ⟨by simpa using hs, by simp⟩
  | ⟨u1, .eps1 j α, hs, hv⟩ =>
    ⟨List.pairwise_append.mpr ⟨hs, List.pairwise_singleton _ _, fun p hp _ hq ↦
      (List.mem_singleton.mp hq) ▸ hv p hp⟩,
     by simp [pairListMultideg_append]⟩
  | ⟨u1, .eps2 j α, hs, hv⟩ =>
    ⟨List.pairwise_append.mpr ⟨hs, List.pairwise_singleton _ _, fun p hp _ hq ↦
      (List.mem_singleton.mp hq) ▸ hv p hp⟩,
     by simp [pairListMultideg_append]⟩
  | ⟨u1, .eps12 i α j β, hs, hv⟩ =>
    ⟨List.pairwise_append.mpr ⟨hs, List.pairwise_pair.mpr hv.2, fun p hp q hq ↦ by
      rcases List.mem_cons.mp hq with rfl | hq
      · exact (hv.1 p hp).1
      · rw [List.mem_singleton.mp hq]; exact (hv.1 p hp).2⟩,
     by simp [pairListMultideg_append]⟩

/-- Two normal-form words with matching tail kind and equal multidegree are equal. -/
theorem PolyhedralNormalWord.eq_of_u2_tag_of_multideg_eq {w₁ w₂ : PolyhedralNormalWord}
    (hm : w₁.multideg = w₂.multideg)
    (htag : (w₁.u2 = .one ∧ w₂.u2 = .one) ∨
      (∃ j₁ α₁ j₂ α₂, w₁.u2 = .eps1 j₁ α₁ ∧ w₂.u2 = .eps1 j₂ α₂) ∨
      (∃ j₁ α₁ j₂ α₂, w₁.u2 = .eps2 j₁ α₁ ∧ w₂.u2 = .eps2 j₂ α₂) ∨
      (∃ i₁ α₁ j₁ β₁ i₂ α₂ j₂ β₂,
        w₁.u2 = .eps12 i₁ α₁ j₁ β₁ ∧ w₂.u2 = .eps12 i₂ α₂ j₂ β₂)) :
    w₁ = w₂ := by
  have h1 := w₁.toSortedList_pairwise_and_multideg
  have h2 := w₂.toSortedList_pairwise_and_multideg
  have hlist : w₁.u1 ++ w₁.u2.toList = w₂.u1 ++ w₂.u2.toList :=
    sorted_pairList_eq_of_multideg_eq h1.1 h2.1 (h1.2.trans (hm.trans h2.2.symm))
  rcases htag with ⟨h₁, h₂⟩ | ⟨j₁, α₁, j₂, α₂, h₁, h₂⟩ | ⟨j₁, α₁, j₂, α₂, h₁, h₂⟩ |
      ⟨i₁, α₁, j₁, β₁, i₂, α₂, j₂, β₂, h₁, h₂⟩
  · exact PolyhedralNormalWord.ext (by simpa [h₁, h₂] using hlist) (h₁.trans h₂.symm)
  · simp only [h₁, h₂, PolyhedralTail.toList_eps1] at hlist
    have hrev := congrArg List.reverse hlist
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq, Prod.mk.injEq] at hrev
    rcases hrev with ⟨⟨rfl, rfl⟩, hrev'⟩
    exact PolyhedralNormalWord.ext (List.reverse_injective hrev') (h₁.trans h₂.symm)
  · simp only [h₁, h₂, PolyhedralTail.toList_eps2] at hlist
    have hrev := congrArg List.reverse hlist
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.cons.injEq, Prod.mk.injEq] at hrev
    rcases hrev with ⟨⟨rfl, rfl⟩, hrev'⟩
    exact PolyhedralNormalWord.ext (List.reverse_injective hrev') (h₁.trans h₂.symm)
  · simp only [h₁, h₂, PolyhedralTail.toList_eps12] at hlist
    have hrev := congrArg List.reverse hlist
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
      List.cons_append, List.cons.injEq, Prod.mk.injEq] at hrev
    rcases hrev with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, hrev'⟩
    exact PolyhedralNormalWord.ext (List.reverse_injective hrev') (h₁.trans h₂.symm)

end NormalForms

/-! ### 3. Spanning Modulo the Basis Ideal (`\label{Lema14}`) -/

section Spanning

variable {G : Type*} [Group G]

omit [Group G] in
private theorem sub_mem_trans {I : TwoSidedIdeal (FreeAlgebra ℂ (ℕ × G))}
    {a b c : FreeAlgebra ℂ (ℕ × G)} (hab : a - b ∈ I) (hbc : b - c ∈ I) : a - c ∈ I := by
  have h : a - c = (a - b) + (b - c) := by abel
  rw [h]; exact I.add_mem hab hbc
omit [Group G] in
private theorem mul_sub_mul_left_mem {I : TwoSidedIdeal (FreeAlgebra ℂ (ℕ × G))}
    (x : FreeAlgebra ℂ (ℕ × G)) {a b : FreeAlgebra ℂ (ℕ × G)} (hab : a - b ∈ I) :
    x * a - x * b ∈ I := by rw [← mul_sub]; exact I.mul_mem_left x _ hab
omit [Group G] in
private theorem mul_sub_mul_right_mem {I : TwoSidedIdeal (FreeAlgebra ℂ (ℕ × G))}
    {a b : FreeAlgebra ℂ (ℕ × G)} (hab : a - b ∈ I) (y : FreeAlgebra ℂ (ℕ × G)) :
    a * y - b * y ∈ I := by rw [← sub_mul]; exact I.mul_mem_right _ y hab
private theorem substVars_mem_freeLieGSubalgebra (σ : ℕ → ℕ) (k : ℕ) :
    polyhedralVar G (σ k) ∈ FreeAlgebra.freeLieGSubalgebra ℂ ℕ G :=
  FreeAlgebra.ι_mem_freeLieGSubalgebra (σ k, 1)
private theorem liftG_substVars_epsVar (ε : Fin 3 → Fin 3 → ℂ[G]) (σ : ℕ → ℕ)
    (i j : Fin 3) (k : ℕ) :
    FreeAlgebra.liftG ℂ (FreeAlgebra.groupActionHom ℂ ℕ G) (fun n ↦ polyhedralVar G (σ n))
      (polyhedralEpsVar ε i j k) = polyhedralEpsVar ε i j (σ k) := by
  change FreeAlgebra.liftG ℂ (FreeAlgebra.groupActionHom ℂ ℕ G) (fun n ↦ polyhedralVar G (σ n))
      (Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G) (ε i j) (polyhedralVar G k)) =
    Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G) (ε i j) (polyhedralVar G (σ k))
  rw [FreeAlgebra.liftG_groupAlgebraRep, FreeAlgebra.liftG_ι, FreeAlgebra.groupActionHom_one_apply]
private theorem rel_two_vars_mem (ε : Fin 3 → Fin 3 → ℂ[G]) {f : FreeAlgebra ℂ (ℕ × G)}
    (hf : f ∈ polyhedralBasis G ε) (k₁ k₂ : ℕ) :
    FreeAlgebra.liftG ℂ (FreeAlgebra.groupActionHom ℂ ℕ G)
      (fun n ↦ polyhedralVar G (if n = 0 then k₁ else k₂)) f ∈ polyhedralBasisIdeal G ε :=
  FreeAlgebra.liftG_mem_weakGTIdealSpan hf
    (substVars_mem_freeLieGSubalgebra fun n ↦ if n = 0 then k₁ else k₂)
private theorem rel2_comm_mem (ε : Fin 3 → Fin 3 → ℂ[G]) (α β : Fin 3) (k₁ k₂ : ℕ) :
    polyhedralEpsVar ε 0 α k₁ * polyhedralEpsVar ε 0 β k₂ -
      polyhedralEpsVar ε 0 β k₂ * polyhedralEpsVar ε 0 α k₁ ∈ polyhedralBasisIdeal G ε := by
  have h := rel_two_vars_mem ε (show polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1 -
      polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε 0 α 0 ∈ polyhedralBasis G ε by
      left; left; left; left; left; left; right; exact ⟨α, β, rfl⟩) k₁ k₂
  simpa only [map_sub, map_mul, liftG_substVars_epsVar, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide] using h
private theorem rel3_anticomm_mem (ε : Fin 3 → Fin 3 → ℂ[G]) {i : Fin 3} (hi : i = 1 ∨ i = 2)
    (j α : Fin 3) (k₁ k₂ : ℕ) :
    polyhedralEpsVar ε 0 α k₁ * polyhedralEpsVar ε i j k₂ +
      polyhedralEpsVar ε i j k₂ * polyhedralEpsVar ε 0 α k₁ ∈ polyhedralBasisIdeal G ε := by
  have h := rel_two_vars_mem ε (show polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε i j 1 +
      polyhedralEpsVar ε i j 1 * polyhedralEpsVar ε 0 α 0 ∈ polyhedralBasis G ε by
      left; left; left; left; left; right; exact ⟨i, j, α, hi, rfl⟩) k₁ k₂
  simpa only [map_add, map_mul, liftG_substVars_epsVar, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide] using h
private theorem rel4_triple_mem (ε : Fin 3 → Fin 3 → ℂ[G]) {i j : Fin 3}
    (hi : i = 1 ∨ i = 2) (hj : j = 1 ∨ j = 2) (hij : i ≠ j)
    (α β γ : Fin 3) (k₁ k₂ k₃ : ℕ) :
    polyhedralEpsVar ε i α k₁ * polyhedralEpsVar ε j β k₂ * polyhedralEpsVar ε i γ k₃ -
      polyhedralEpsVar ε 0 α k₁ * polyhedralEpsVar ε 0 β k₂ * polyhedralEpsVar ε i γ k₃ ∈
      polyhedralBasisIdeal G ε := by
  have hmem : polyhedralEpsVar ε i α 0 * polyhedralEpsVar ε j β 1 * polyhedralEpsVar ε i γ 2 -
      polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε i γ 2 ∈
      polyhedralBasis G ε := by
    left; left; left; left; right; exact ⟨i, j, α, β, γ, hi, hj, hij, rfl⟩
  have hsub := FreeAlgebra.liftG_mem_weakGTIdealSpan hmem
    (substVars_mem_freeLieGSubalgebra fun n ↦ if n = 0 then k₁ else if n = 1 then k₂ else k₃)
  simpa only [map_sub, map_mul, liftG_substVars_epsVar, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide] using hsub
private theorem rel5_sq_zero_mem (ε : Fin 3 → Fin 3 → ℂ[G]) {i : Fin 3} (hi : i = 1 ∨ i = 2)
    (α β : Fin 3) (k₁ k₂ : ℕ) :
    polyhedralEpsVar ε i α k₁ * polyhedralEpsVar ε i β k₂ ∈ polyhedralBasisIdeal G ε := by
  have h := rel_two_vars_mem ε (show polyhedralEpsVar ε i α 0 * polyhedralEpsVar ε i β 1 ∈
      polyhedralBasis G ε by left; left; left; right; exact ⟨i, α, β, hi, rfl⟩) k₁ k₂
  simpa only [map_mul, liftG_substVars_epsVar, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide] using h
private theorem rel6_swap21_mem (ε : Fin 3 → Fin 3 → ℂ[G]) (α β : Fin 3) (k₁ k₂ : ℕ) :
    polyhedralEpsVar ε 2 α k₁ * polyhedralEpsVar ε 1 β k₂ +
      polyhedralEpsVar ε 1 β k₂ * polyhedralEpsVar ε 2 α k₁ -
      polyhedralEpsVar ε 0 α k₁ * polyhedralEpsVar ε 0 β k₂ ∈ polyhedralBasisIdeal G ε := by
  have h := rel_two_vars_mem ε (show polyhedralEpsVar ε 2 α 0 * polyhedralEpsVar ε 1 β 1 +
      polyhedralEpsVar ε 1 β 1 * polyhedralEpsVar ε 2 α 0 -
      polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε 0 β 1 ∈ polyhedralBasis G ε by
      left; left; right; exact ⟨α, β, rfl⟩) k₁ k₂
  simpa only [map_sub, map_add, map_mul, liftG_substVars_epsVar, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide] using h
private theorem rel7_swap0j_mem (ε : Fin 3 → Fin 3 → ℂ[G]) {j : Fin 3} (hj : j = 1 ∨ j = 2)
    (α β : Fin 3) (k₁ k₂ : ℕ) :
    polyhedralEpsVar ε 0 α k₁ * polyhedralEpsVar ε j β k₂ -
      polyhedralEpsVar ε 0 β k₂ * polyhedralEpsVar ε j α k₁ ∈ polyhedralBasisIdeal G ε := by
  have h := rel_two_vars_mem ε (show polyhedralEpsVar ε 0 α 0 * polyhedralEpsVar ε j β 1 -
      polyhedralEpsVar ε 0 β 1 * polyhedralEpsVar ε j α 0 ∈ polyhedralBasis G ε by
      left; right; exact ⟨j, α, β, hj, rfl⟩) k₁ k₂
  simpa only [map_sub, map_mul, liftG_substVars_epsVar, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide] using h
private theorem rel8_swap12_mem (ε : Fin 3 → Fin 3 → ℂ[G]) (α β : Fin 3) (k₁ k₂ : ℕ) :
    polyhedralEpsVar ε 1 α k₁ * polyhedralEpsVar ε 2 β k₂ -
      polyhedralEpsVar ε 1 β k₂ * polyhedralEpsVar ε 2 α k₁ ∈ polyhedralBasisIdeal G ε := by
  have h := rel_two_vars_mem ε (show polyhedralEpsVar ε 1 α 0 * polyhedralEpsVar ε 2 β 1 -
      polyhedralEpsVar ε 1 β 1 * polyhedralEpsVar ε 2 α 0 ∈ polyhedralBasis G ε by
      right; exact ⟨α, β, rfl⟩) k₁ k₂
  simpa only [map_sub, map_mul, liftG_substVars_epsVar, ↓reduceIte,
    show (1 : ℕ) ≠ 0 by decide] using h
private theorem ι_sub_sum_epsVar_mem (e : ℂ[G]) (ε : Fin 3 → Fin 3 → ℂ[G])
    (hsum : (∑ i : Fin 3, ε i i) = e) (hideal : ∀ (a : ℂ[G]) (i j : Fin 3),
      a * ε i j ∈ Submodule.span ℂ (Set.range (Function.uncurry ε)) ∧
      ε i j * a ∈ Submodule.span ℂ (Set.range (Function.uncurry ε))) (p : ℕ × G) :
    ∃ coeff : Fin 3 → Fin 3 → ℂ,
      FreeAlgebra.ι ℂ p - ∑ i : Fin 3, ∑ j : Fin 3, coeff i j • polyhedralEpsVar ε i j p.1 ∈
        polyhedralBasisIdeal G ε := by
  have hmem1 : polyhedralEpsVar ε 0 0 0 + polyhedralEpsVar ε 1 1 0 + polyhedralEpsVar ε 2 2 0 -
      polyhedralVar G 0 ∈ polyhedralBasis G ε := by
    left; left; left; left; left; left; left; exact Set.mem_singleton _
  have hsub := FreeAlgebra.liftG_mem_weakGTIdealSpan hmem1
    (fun (_ : ℕ) ↦ FreeAlgebra.ι_mem_freeLieGSubalgebra p)
  have heval_x0 : FreeAlgebra.liftG ℂ (FreeAlgebra.groupActionHom ℂ ℕ G) (fun _ ↦ FreeAlgebra.ι ℂ p)
      (polyhedralVar G 0) = FreeAlgebra.ι ℂ p := by
    rw [FreeAlgebra.liftG_ι, FreeAlgebra.groupActionHom_one_apply]
  have heval_eps : ∀ i : Fin 3, FreeAlgebra.liftG ℂ (FreeAlgebra.groupActionHom ℂ ℕ G)
      (fun _ ↦ FreeAlgebra.ι ℂ p) (polyhedralEpsVar ε i i 0) =
      Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
        (ε i i * MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) := fun i ↦ by
    change FreeAlgebra.liftG ℂ (FreeAlgebra.groupActionHom ℂ ℕ G) (fun _ ↦ FreeAlgebra.ι ℂ p)
      (Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G) (ε i i) (polyhedralVar G 0)) = _
    rw [FreeAlgebra.liftG_groupAlgebraRep, heval_x0]
    have hp : FreeAlgebra.ι ℂ p = Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
        (MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) := by
      rw [Algebra.groupAlgebraRep_single_one, FreeAlgebra.groupActionHom_ι, mul_one]
    rw [hp, ← Algebra.groupAlgebraRep_mul_apply]
  have he_span : e * MonoidAlgebra.single p.2 1 ∈
      Submodule.span ℂ (Set.range (Function.uncurry ε)) := by
    rw [← hsum, Finset.sum_mul]
    exact Submodule.sum_mem _ fun i _ ↦ (hideal (MonoidAlgebra.single p.2 1) i i).2
  rw [Submodule.mem_span_range_iff_exists_fun] at he_span; obtain ⟨c, hc⟩ := he_span
  refine ⟨fun i j ↦ c (i, j), ?_⟩
  have hsum_rep : Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
        (ε 0 0 * MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) +
      Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
        (ε 1 1 * MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) +
      Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
        (ε 2 2 * MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) =
      ∑ i : Fin 3, ∑ j : Fin 3, c (i, j) • polyhedralEpsVar ε i j p.1 := by
    have h1 : Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
          (ε 0 0 * MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) +
        Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
          (ε 1 1 * MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) +
        Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
          (ε 2 2 * MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) =
        Algebra.groupAlgebraRep (FreeAlgebra.groupActionHom ℂ ℕ G)
          (e * MonoidAlgebra.single p.2 1) (polyhedralVar G p.1) := by
      rw [← hsum, Fin.sum_univ_three, add_mul, add_mul, map_add, map_add,
        LinearMap.add_apply, LinearMap.add_apply]
    rw [h1, ← hc, Fintype.sum_prod_type]
    simp only [Function.uncurry_apply_pair, map_sum, map_smul, LinearMap.coe_sum,
      LinearMap.smul_apply, Finset.sum_apply]; rfl
  simp only [map_sub, map_add, heval_x0, heval_eps, hsum_rep] at hsub
  simpa [neg_sub] using (polyhedralBasisIdeal G ε).neg_mem hsub
private theorem polyhedralLeftProd_sub_perm_mem (ε : Fin 3 → Fin 3 → ℂ[G])
    {l₁ l₂ : List (Fin 3 × ℕ)} (h : l₁.Perm l₂) :
    polyhedralLeftProd ε l₁ - polyhedralLeftProd ε l₂ ∈ polyhedralBasisIdeal G ε := by
  induction h with
  | nil => simp
  | cons x _ ih =>
    simpa [polyhedralLeftProd_cons] using mul_sub_mul_left_mem (polyhedralEpsVar ε 0 x.1 x.2) ih
  | swap x y l =>
    have heq : polyhedralLeftProd ε (y :: x :: l) - polyhedralLeftProd ε (x :: y :: l) =
        (polyhedralEpsVar ε 0 y.1 y.2 * polyhedralEpsVar ε 0 x.1 x.2 -
          polyhedralEpsVar ε 0 x.1 x.2 * polyhedralEpsVar ε 0 y.1 y.2) *
          polyhedralLeftProd ε l := by simp only [polyhedralLeftProd_cons]; noncomm_ring
    exact heq ▸ (polyhedralBasisIdeal G ε).mul_mem_right _ _ (rel2_comm_mem ε y.1 x.1 y.2 x.2)
  | trans _ _ ih₁ ih₂ => exact sub_mem_trans ih₁ ih₂
private theorem polyhedralLeftProd_insertionSort_mem (ε : Fin 3 → Fin 3 → ℂ[G])
    (l : List (Fin 3 × ℕ)) : polyhedralLeftProd ε l -
      polyhedralLeftProd ε (l.insertionSort polyhedralPairLe) ∈ polyhedralBasisIdeal G ε :=
  polyhedralLeftProd_sub_perm_mem ε (List.perm_insertionSort polyhedralPairLe l).symm
private theorem polyhedralLeftProd_epsSingle_normalize (ε : Fin 3 → Fin 3 → ℂ[G])
    {r : Fin 3} (hr : r = 1 ∨ r = 2) (l : List (Fin 3 × ℕ)) (j : Fin 3) (α : ℕ) :
    ∃ (l' : List (Fin 3 × ℕ)) (j' : Fin 3) (α' : ℕ),
      l'.Pairwise polyhedralPairLe ∧ (∀ q ∈ l', polyhedralPairLe q (j', α')) ∧
      (∀ bound : Fin 3 × ℕ, (∀ q ∈ l, polyhedralPairLe q bound) → polyhedralPairLe (j, α) bound →
        polyhedralPairLe (j', α') bound ∧ ∀ q ∈ l', polyhedralPairLe q bound) ∧
      polyhedralLeftProd ε l * polyhedralEpsVar ε r j α -
        polyhedralLeftProd ε l' * polyhedralEpsVar ε r j' α' ∈ polyhedralBasisIdeal G ε := by
  let ls := l.insertionSort polyhedralPairLe
  have hls_sorted : ls.Pairwise polyhedralPairLe := List.pairwise_insertionSort polyhedralPairLe l
  have hls_perm : l.Perm ls := (List.perm_insertionSort polyhedralPairLe l).symm
  have hls_cong := mul_sub_mul_right_mem (polyhedralLeftProd_insertionSort_mem ε l)
    (polyhedralEpsVar ε r j α)
  cases hrev : ls.reverse with
  | nil =>
    have hls_nil : ls = [] := List.reverse_eq_nil_iff.mp hrev
    have hls_cong' : polyhedralLeftProd ε l * polyhedralEpsVar ε r j α -
        polyhedralLeftProd ε [] * polyhedralEpsVar ε r j α ∈ polyhedralBasisIdeal G ε := by
      simpa [ls, hls_nil] using hls_cong
    exact ⟨[], j, α, List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil,
      fun bound _ hjb ↦ ⟨hjb, fun _ h ↦ absurd h List.not_mem_nil⟩, hls_cong'⟩
  | cons p xs_rev =>
    have hls_eq : ls = xs_rev.reverse ++ [p] := by simpa using congrArg List.reverse hrev
    let xs := xs_rev.reverse
    have hxs_le_p : ∀ q ∈ xs, polyhedralPairLe q p := fun q hq ↦
      (List.pairwise_append.mp (hls_eq ▸ hls_sorted)).2.2 q hq p List.mem_cons_self
    by_cases hpj : polyhedralPairLe p (j, α)
    · refine ⟨ls, j, α, hls_sorted, fun q hq ↦ ?_,
        fun bound hl hjb ↦ ⟨hjb, fun q hq ↦ hl q (hls_perm.mem_iff.mpr hq)⟩, hls_cong⟩
      rw [hls_eq, List.mem_append, List.mem_singleton] at hq
      rcases hq with hq | rfl
      · exact polyhedralPairLe_trans (hxs_le_p q hq) hpj
      · exact hpj
    · have hjp : polyhedralPairLe (j, α) p := (polyhedralPairLe_total p (j, α)).resolve_left hpj
      let l' := (xs ++ [(j, α)]).insertionSort polyhedralPairLe
      have hl'_sorted : l'.Pairwise polyhedralPairLe :=
        List.pairwise_insertionSort polyhedralPairLe (xs ++ [(j, α)])
      have hl'_perm : (xs ++ [(j, α)]).Perm l' :=
        (List.perm_insertionSort polyhedralPairLe (xs ++ [(j, α)])).symm
      have hswap : polyhedralLeftProd ε ls * polyhedralEpsVar ε r j α -
          polyhedralLeftProd ε (xs ++ [(j, α)]) * polyhedralEpsVar ε r p.1 p.2 ∈
          polyhedralBasisIdeal G ε := by
        rw [hls_eq]
        have heq : polyhedralLeftProd ε (xs ++ [p]) * polyhedralEpsVar ε r j α -
            polyhedralLeftProd ε (xs ++ [(j, α)]) * polyhedralEpsVar ε r p.1 p.2 =
            polyhedralLeftProd ε xs * (polyhedralEpsVar ε 0 p.1 p.2 * polyhedralEpsVar ε r j α -
                polyhedralEpsVar ε 0 j α * polyhedralEpsVar ε r p.1 p.2) := by
          simp only [polyhedralLeftProd_append, polyhedralLeftProd_cons, polyhedralLeftProd_nil,
            mul_one]; noncomm_ring
        exact heq ▸ (polyhedralBasisIdeal G ε).mul_mem_left _ _ (rel7_swap0j_mem ε hr p.1 j p.2 α)
      have hsort := mul_sub_mul_right_mem
        (polyhedralLeftProd_insertionSort_mem ε (xs ++ [(j, α)])) (polyhedralEpsVar ε r p.1 p.2)
      refine ⟨l', p.1, p.2, hl'_sorted, fun q hq ↦ ?_, fun bound hl hjb ↦ ?_,
        sub_mem_trans hls_cong (sub_mem_trans hswap hsort)⟩
      · have hmem := hl'_perm.mem_iff.mpr hq; rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hqxs | rfl
        · exact hxs_le_p q hqxs
        · exact hjp
      · refine ⟨hl p (hls_perm.mem_iff.mpr (hls_eq ▸ by simp)), fun q hq ↦ ?_⟩
        have hmem := hl'_perm.mem_iff.mpr hq; rw [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hqxs | rfl
        · exact hl q (hls_perm.mem_iff.mpr (hls_eq ▸ List.mem_append_left _ hqxs))
        · exact hjb
private theorem raw_tail_normalize_mem (ε : Fin 3 → Fin 3 → ℂ[G])
    (l : List (Fin 3 × ℕ)) (t : PolyhedralTail) :
    ∃ w : PolyhedralNormalWord,
      polyhedralLeftProd ε l * t.toPoly ε - w.toPoly ε ∈ polyhedralBasisIdeal G ε := by
  cases t with
  | one =>
    refine ⟨⟨l.insertionSort polyhedralPairLe, .one,
      List.pairwise_insertionSort polyhedralPairLe l, trivial⟩, ?_⟩
    simpa [PolyhedralNormalWord.toPoly, PolyhedralTail.toPoly] using
      polyhedralLeftProd_insertionSort_mem ε l
  | eps1 j α =>
    obtain ⟨l', j', α', hsort, hdom, _, hmem⟩ :=
      polyhedralLeftProd_epsSingle_normalize ε (Or.inl rfl) l j α
    exact ⟨⟨l', .eps1 j' α', hsort, hdom⟩, hmem⟩
  | eps2 j α =>
    obtain ⟨l', j', α', hsort, hdom, _, hmem⟩ :=
      polyhedralLeftProd_epsSingle_normalize ε (Or.inr rfl) l j α
    exact ⟨⟨l', .eps2 j' α', hsort, hdom⟩, hmem⟩
  | eps12 i α j β =>
    obtain ⟨l₁, i₁, α₁, hsort₁, hdom₁, _, hmem₁⟩ :=
      polyhedralLeftProd_epsSingle_normalize ε (Or.inl rfl) l i α
    have hstep1 : polyhedralLeftProd ε l * (polyhedralEpsVar ε 1 i α * polyhedralEpsVar ε 2 j β) -
        polyhedralLeftProd ε l₁ * polyhedralEpsVar ε 1 i₁ α₁ * polyhedralEpsVar ε 2 j β ∈
        polyhedralBasisIdeal G ε := by
      simpa [mul_assoc] using mul_sub_mul_right_mem hmem₁ (polyhedralEpsVar ε 2 j β)
    by_cases h12 : polyhedralPairLe (i₁, α₁) (j, β)
    · refine ⟨⟨l₁, .eps12 i₁ α₁ j β, hsort₁,
        ⟨fun p hp ↦ ⟨hdom₁ p hp, polyhedralPairLe_trans (hdom₁ p hp) h12⟩, h12⟩⟩, ?_⟩
      simpa [PolyhedralNormalWord.toPoly, PolyhedralTail.toPoly, mul_assoc] using hstep1
    · have h21 : polyhedralPairLe (j, β) (i₁, α₁) :=
        (polyhedralPairLe_total (i₁, α₁) (j, β)).resolve_left h12
      have hswap : polyhedralLeftProd ε l₁ * polyhedralEpsVar ε 1 i₁ α₁ * polyhedralEpsVar ε 2 j β -
          polyhedralLeftProd ε l₁ * polyhedralEpsVar ε 1 j β * polyhedralEpsVar ε 2 i₁ α₁ ∈
          polyhedralBasisIdeal G ε := by
        have heq : polyhedralLeftProd ε l₁ * polyhedralEpsVar ε 1 i₁ α₁ * polyhedralEpsVar ε 2 j β -
            polyhedralLeftProd ε l₁ * polyhedralEpsVar ε 1 j β * polyhedralEpsVar ε 2 i₁ α₁ =
            polyhedralLeftProd ε l₁ * (polyhedralEpsVar ε 1 i₁ α₁ * polyhedralEpsVar ε 2 j β -
              polyhedralEpsVar ε 1 j β * polyhedralEpsVar ε 2 i₁ α₁) := by noncomm_ring
        exact heq ▸ (polyhedralBasisIdeal G ε).mul_mem_left _ _ (rel8_swap12_mem ε i₁ j α₁ β)
      obtain ⟨l₂, i₂, α₂, hsort₂, hdom₂, hbound₂, hmem₂⟩ :=
        polyhedralLeftProd_epsSingle_normalize ε (Or.inl rfl) l₁ j β
      obtain ⟨hi₂_le, hl₂_le⟩ := hbound₂ (i₁, α₁) hdom₁ h21
      refine ⟨⟨l₂, .eps12 i₂ α₂ i₁ α₁, hsort₂,
        ⟨fun p hp ↦ ⟨hdom₂ p hp, hl₂_le p hp⟩, hi₂_le⟩⟩, ?_⟩
      simpa [PolyhedralNormalWord.toPoly, PolyhedralTail.toPoly, mul_assoc] using
        sub_mem_trans hstep1
          (sub_mem_trans hswap (mul_sub_mul_right_mem hmem₂ (polyhedralEpsVar ε 2 i₁ α₁)))
private theorem raw_tail_mul_epsVar_raw_mem (ε : Fin 3 → Fin 3 → ℂ[G])
    (l : List (Fin 3 × ℕ)) (t : PolyhedralTail) (i j : Fin 3) (k : ℕ) :
    ∃ (c : ℂ) (l₁ : List (Fin 3 × ℕ)) (t₁ : PolyhedralTail)
      (d : ℂ) (l₂ : List (Fin 3 × ℕ)) (t₂ : PolyhedralTail),
      polyhedralLeftProd ε l * t.toPoly ε * polyhedralEpsVar ε i j k -
        (c • (polyhedralLeftProd ε l₁ * t₁.toPoly ε) +
         d • (polyhedralLeftProd ε l₂ * t₂.toPoly ε)) ∈ polyhedralBasisIdeal G ε := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  rcases hi with rfl | rfl | rfl
  · cases t with
    | one => refine ⟨1, l ++ [(j, k)], .one, 0, [], .one, ?_⟩
             simp [PolyhedralTail.toPoly, polyhedralLeftProd_append]
    | eps1 a α =>
      refine ⟨-1, l ++ [(j, k)], .eps1 a α, 0, [], .one, ?_⟩
      simp only [PolyhedralTail.toPoly, zero_smul, add_zero, neg_smul, one_smul, sub_neg_eq_add,
        polyhedralLeftProd_append, polyhedralLeftProd_cons, polyhedralLeftProd_nil, mul_one]
      have heq : polyhedralLeftProd ε l * polyhedralEpsVar ε 1 a α * polyhedralEpsVar ε 0 j k +
          polyhedralLeftProd ε l * polyhedralEpsVar ε 0 j k * polyhedralEpsVar ε 1 a α =
          polyhedralLeftProd ε l * (polyhedralEpsVar ε 0 j k * polyhedralEpsVar ε 1 a α +
            polyhedralEpsVar ε 1 a α * polyhedralEpsVar ε 0 j k) := by noncomm_ring
      exact heq ▸ (polyhedralBasisIdeal G ε).mul_mem_left _ _
        (rel3_anticomm_mem ε (Or.inl rfl) a j k α)
    | eps2 a α =>
      refine ⟨-1, l ++ [(j, k)], .eps2 a α, 0, [], .one, ?_⟩
      simp only [PolyhedralTail.toPoly, zero_smul, add_zero, neg_smul, one_smul, sub_neg_eq_add,
        polyhedralLeftProd_append, polyhedralLeftProd_cons, polyhedralLeftProd_nil, mul_one]
      have heq : polyhedralLeftProd ε l * polyhedralEpsVar ε 2 a α * polyhedralEpsVar ε 0 j k +
          polyhedralLeftProd ε l * polyhedralEpsVar ε 0 j k * polyhedralEpsVar ε 2 a α =
          polyhedralLeftProd ε l * (polyhedralEpsVar ε 0 j k * polyhedralEpsVar ε 2 a α +
            polyhedralEpsVar ε 2 a α * polyhedralEpsVar ε 0 j k) := by noncomm_ring
      exact heq ▸ (polyhedralBasisIdeal G ε).mul_mem_left _ _
        (rel3_anticomm_mem ε (Or.inr rfl) a j k α)
    | eps12 a α b β =>
      refine ⟨1, l ++ [(j, k)], .eps12 a α b β, 0, [], .one, ?_⟩
      simp only [PolyhedralTail.toPoly, zero_smul, add_zero, one_smul,
        polyhedralLeftProd_append, polyhedralLeftProd_cons, polyhedralLeftProd_nil, mul_one]
      have heq : polyhedralLeftProd ε l * (polyhedralEpsVar ε 1 a α * polyhedralEpsVar ε 2 b β) *
            polyhedralEpsVar ε 0 j k - polyhedralLeftProd ε l * polyhedralEpsVar ε 0 j k *
            (polyhedralEpsVar ε 1 a α * polyhedralEpsVar ε 2 b β) =
          polyhedralLeftProd ε l * polyhedralEpsVar ε 1 a α * (polyhedralEpsVar ε 0 j k *
            polyhedralEpsVar ε 2 b β + polyhedralEpsVar ε 2 b β * polyhedralEpsVar ε 0 j k) -
          polyhedralLeftProd ε l * (polyhedralEpsVar ε 0 j k * polyhedralEpsVar ε 1 a α +
            polyhedralEpsVar ε 1 a α * polyhedralEpsVar ε 0 j k) * polyhedralEpsVar ε 2 b β := by
        noncomm_ring
      exact heq ▸ (polyhedralBasisIdeal G ε).sub_mem
        ((polyhedralBasisIdeal G ε).mul_mem_left _ _ (rel3_anticomm_mem ε (Or.inr rfl) b j k β))
        ((polyhedralBasisIdeal G ε).mul_mem_right _ _
          ((polyhedralBasisIdeal G ε).mul_mem_left _ _ (rel3_anticomm_mem ε (Or.inl rfl) a j k α)))
  · cases t with
    | one => refine ⟨1, l, .eps1 j k, 0, [], .one, ?_⟩; simp [PolyhedralTail.toPoly]
    | eps1 a α =>
      refine ⟨0, [], .one, 0, [], .one, ?_⟩
      simp only [PolyhedralTail.toPoly, zero_smul, add_zero, sub_zero, mul_assoc]
      exact (polyhedralBasisIdeal G ε).mul_mem_left _ _ (rel5_sq_zero_mem ε (Or.inl rfl) a j α k)
    | eps2 a α =>
      refine ⟨-1, l, .eps12 j k a α, 1, l ++ [(a, α), (j, k)], .one, ?_⟩
      simp only [PolyhedralTail.toPoly, neg_smul, one_smul, mul_one, polyhedralLeftProd_append,
        polyhedralLeftProd_cons, polyhedralLeftProd_nil]
      have heq : polyhedralLeftProd ε l * polyhedralEpsVar ε 2 a α * polyhedralEpsVar ε 1 j k -
          (-(polyhedralLeftProd ε l * (polyhedralEpsVar ε 1 j k * polyhedralEpsVar ε 2 a α)) +
            polyhedralLeftProd ε l * (polyhedralEpsVar ε 0 a α * polyhedralEpsVar ε 0 j k)) =
          polyhedralLeftProd ε l * (polyhedralEpsVar ε 2 a α * polyhedralEpsVar ε 1 j k +
            polyhedralEpsVar ε 1 j k * polyhedralEpsVar ε 2 a α -
            polyhedralEpsVar ε 0 a α * polyhedralEpsVar ε 0 j k) := by noncomm_ring
      exact heq ▸ (polyhedralBasisIdeal G ε).mul_mem_left _ _ (rel6_swap21_mem ε a j α k)
    | eps12 a α b β =>
      refine ⟨1, l ++ [(a, α), (b, β)], .eps1 j k, 0, [], .one, ?_⟩
      simp only [PolyhedralTail.toPoly, zero_smul, add_zero, one_smul,
        polyhedralLeftProd_append, polyhedralLeftProd_cons, polyhedralLeftProd_nil, mul_one]
      have heq : polyhedralLeftProd ε l * (polyhedralEpsVar ε 1 a α * polyhedralEpsVar ε 2 b β) *
            polyhedralEpsVar ε 1 j k - polyhedralLeftProd ε l * (polyhedralEpsVar ε 0 a α *
            polyhedralEpsVar ε 0 b β) * polyhedralEpsVar ε 1 j k =
          polyhedralLeftProd ε l * (polyhedralEpsVar ε 1 a α * polyhedralEpsVar ε 2 b β *
            polyhedralEpsVar ε 1 j k - polyhedralEpsVar ε 0 a α * polyhedralEpsVar ε 0 b β *
            polyhedralEpsVar ε 1 j k) := by noncomm_ring
      exact heq ▸ (polyhedralBasisIdeal G ε).mul_mem_left _ _
        (rel4_triple_mem ε (Or.inl rfl) (Or.inr rfl) (by decide) a b j α β k)
  · cases t with
    | one => refine ⟨1, l, .eps2 j k, 0, [], .one, ?_⟩; simp [PolyhedralTail.toPoly]
    | eps1 a α =>
      refine ⟨1, l, .eps12 a α j k, 0, [], .one, ?_⟩; simp [PolyhedralTail.toPoly, mul_assoc]
    | eps2 a α =>
      refine ⟨0, [], .one, 0, [], .one, ?_⟩
      simp only [PolyhedralTail.toPoly, zero_smul, add_zero, sub_zero, mul_assoc]
      exact (polyhedralBasisIdeal G ε).mul_mem_left _ _ (rel5_sq_zero_mem ε (Or.inr rfl) a j α k)
    | eps12 a α b β =>
      refine ⟨0, [], .one, 0, [], .one, ?_⟩
      simp only [PolyhedralTail.toPoly, zero_smul, add_zero, sub_zero, mul_assoc]
      exact (polyhedralBasisIdeal G ε).mul_mem_left _ _
        ((polyhedralBasisIdeal G ε).mul_mem_left _ _ (rel5_sq_zero_mem ε (Or.inr rfl) b j β k))
private theorem epsVar_list_prod_congr_normalWords (ε : Fin 3 → Fin 3 → ℂ[G])
    (ts : List (Fin 3 × Fin 3 × ℕ)) :
    ∃ c : PolyhedralNormalWord →₀ ℂ,
      (ts.map fun t ↦ polyhedralEpsVar ε t.1 t.2.1 t.2.2).prod -
        c.sum (fun w r ↦ r • w.toPoly ε) ∈ polyhedralBasisIdeal G ε := by
  classical
  induction ts using List.reverseRecOn with
  | nil =>
    let w0 : PolyhedralNormalWord := ⟨[], .one, List.Pairwise.nil, trivial⟩
    exact ⟨Finsupp.single w0 1, by simp [w0, PolyhedralNormalWord.toPoly, PolyhedralTail.toPoly]⟩
  | append_singleton xs t ih =>
    obtain ⟨c, hc⟩ := ih
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
    have hstep1 := mul_sub_mul_right_mem hc (polyhedralEpsVar ε t.1 t.2.1 t.2.2)
    have hterm : ∀ w : PolyhedralNormalWord, ∃ cw : PolyhedralNormalWord →₀ ℂ,
        w.toPoly ε * polyhedralEpsVar ε t.1 t.2.1 t.2.2 -
          cw.sum (fun w' r ↦ r • w'.toPoly ε) ∈ polyhedralBasisIdeal G ε := fun w ↦ by
      obtain ⟨a, l₁, t₁, b, l₂, t₂, hraw⟩ :=
        raw_tail_mul_epsVar_raw_mem ε w.u1 w.u2 t.1 t.2.1 t.2.2
      obtain ⟨w₁, hw₁⟩ := raw_tail_normalize_mem ε l₁ t₁
      obtain ⟨w₂, hw₂⟩ := raw_tail_normalize_mem ε l₂ t₂
      let evalLin : (PolyhedralNormalWord →₀ ℂ) →ₗ[ℂ] FreeAlgebra ℂ (ℕ × G) :=
        Finsupp.linearCombination ℂ (PolyhedralNormalWord.toPoly ε)
      refine ⟨a • Finsupp.single w₁ 1 + b • Finsupp.single w₂ 1, ?_⟩
      have hsum_cw : (a • Finsupp.single w₁ (1 : ℂ) + b • Finsupp.single w₂ 1).sum
          (fun w' r ↦ r • w'.toPoly ε) = a • w₁.toPoly ε + b • w₂.toPoly ε := by
        change evalLin (a • Finsupp.single w₁ 1 + b • Finsupp.single w₂ 1) = _; simp [evalLin]
      rw [hsum_cw]
      have hsmul1 : a • (polyhedralLeftProd ε l₁ * t₁.toPoly ε) - a • w₁.toPoly ε ∈
          polyhedralBasisIdeal G ε := by
        rw [← smul_sub, Algebra.smul_def]; exact (polyhedralBasisIdeal G ε).mul_mem_left _ _ hw₁
      have hsmul2 : b • (polyhedralLeftProd ε l₂ * t₂.toPoly ε) - b • w₂.toPoly ε ∈
          polyhedralBasisIdeal G ε := by
        rw [← smul_sub, Algebra.smul_def]; exact (polyhedralBasisIdeal G ε).mul_mem_left _ _ hw₂
      exact sub_mem_trans hraw (by
        have hadd : (a • (polyhedralLeftProd ε l₁ * t₁.toPoly ε) +
              b • (polyhedralLeftProd ε l₂ * t₂.toPoly ε)) - (a • w₁.toPoly ε + b • w₂.toPoly ε) =
            (a • (polyhedralLeftProd ε l₁ * t₁.toPoly ε) - a • w₁.toPoly ε) +
              (b • (polyhedralLeftProd ε l₂ * t₂.toPoly ε) - b • w₂.toPoly ε) := by abel
        rw [hadd]; exact (polyhedralBasisIdeal G ε).add_mem hsmul1 hsmul2)
    choose cw hcw using hterm
    refine ⟨∑ w ∈ c.support, c w • cw w, ?_⟩
    let evalLin : (PolyhedralNormalWord →₀ ℂ) →ₗ[ℂ] FreeAlgebra ℂ (ℕ × G) :=
      Finsupp.linearCombination ℂ (PolyhedralNormalWord.toPoly ε)
    have hsum_cw : (∑ w ∈ c.support, c w • cw w).sum (fun w' r ↦ r • w'.toPoly ε) =
        ∑ w ∈ c.support, c w • (cw w).sum (fun w' r ↦ r • w'.toPoly ε) := by
      change evalLin (∑ w ∈ c.support, c w • cw w) = ∑ w ∈ c.support, c w • evalLin (cw w)
      rw [map_sum]; exact Finset.sum_congr rfl fun w _ ↦ map_smul evalLin _ _
    have hstep2 : (c.sum fun w r ↦ r • w.toPoly ε) * polyhedralEpsVar ε t.1 t.2.1 t.2.2 -
        (∑ w ∈ c.support, c w • cw w).sum (fun w' r ↦ r • w'.toPoly ε) ∈
        polyhedralBasisIdeal G ε := by
      rw [hsum_cw, Finsupp.sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine (polyhedralBasisIdeal G ε).asIdeal.sum_mem fun w _ ↦ ?_
      rw [smul_mul_assoc, ← smul_sub, Algebra.smul_def]
      exact TwoSidedIdeal.mem_asIdeal.mpr ((polyhedralBasisIdeal G ε).mul_mem_left _ _ (hcw w))
    exact sub_mem_trans hstep1 hstep2
private theorem list_prod_map_ι_congr_normalWords (e : ℂ[G]) (ε : Fin 3 → Fin 3 → ℂ[G])
    (hsum : (∑ i : Fin 3, ε i i) = e) (hideal : ∀ (a : ℂ[G]) (i j : Fin 3),
      a * ε i j ∈ Submodule.span ℂ (Set.range (Function.uncurry ε)) ∧
      ε i j * a ∈ Submodule.span ℂ (Set.range (Function.uncurry ε))) (l : List (ℕ × G)) :
    ∃ c : PolyhedralNormalWord →₀ ℂ,
      (l.map (FreeAlgebra.ι ℂ)).prod - c.sum (fun w r ↦ r • w.toPoly ε) ∈
        polyhedralBasisIdeal G ε := by
  classical
  have hsingle := ι_sub_sum_epsVar_mem e ε hsum hideal
  induction l with
  | nil =>
    let w0 : PolyhedralNormalWord := ⟨[], .one, List.Pairwise.nil, trivial⟩
    exact ⟨Finsupp.single w0 1, by simp [w0, PolyhedralNormalWord.toPoly, PolyhedralTail.toPoly]⟩
  | cons p ps ih =>
    obtain ⟨c, hc⟩ := ih; obtain ⟨coeff, hcoeff⟩ := hsingle p
    let S : FreeAlgebra ℂ (ℕ × G) :=
      ∑ i : Fin 3, ∑ j : Fin 3, coeff i j • polyhedralEpsVar ε i j p.1
    have hstep1 := sub_mem_trans (mul_sub_mul_right_mem hcoeff _) (mul_sub_mul_left_mem S hc)
    have hmul_eps : ∀ (i j : Fin 3) (w : PolyhedralNormalWord), ∃ c' : PolyhedralNormalWord →₀ ℂ,
        polyhedralEpsVar ε i j p.1 * w.toPoly ε - c'.sum (fun w' r ↦ r • w'.toPoly ε) ∈
          polyhedralBasisIdeal G ε := by
      intro i j w
      let tsTail : List (Fin 3 × Fin 3 × ℕ) := match w.u2 with
        | .one => [] | .eps1 a α => [((1 : Fin 3), a, α)] | .eps2 a α => [((2 : Fin 3), a, α)]
        | .eps12 a α b β => [((1 : Fin 3), a, α), ((2 : Fin 3), b, β)]
      let ts := [(i, j, p.1)] ++ (w.u1.map fun q ↦ ((0 : Fin 3), q.1, q.2)) ++ tsTail
      obtain ⟨c', hc'⟩ := epsVar_list_prod_congr_normalWords ε ts
      have hts_eq : (ts.map fun t ↦ polyhedralEpsVar ε t.1 t.2.1 t.2.2).prod =
          polyhedralEpsVar ε i j p.1 * w.toPoly ε := by
        dsimp only [ts]
        rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
        rw [List.map_singleton, List.prod_singleton, List.map_map]
        rw [PolyhedralNormalWord.toPoly, mul_assoc]
        have hleft : (List.map ((fun t : Fin 3 × Fin 3 × ℕ ↦
            polyhedralEpsVar ε t.1 t.2.1 t.2.2) ∘
            fun q : Fin 3 × ℕ ↦ ((0 : Fin 3), q.1, q.2)) w.u1).prod =
            polyhedralLeftProd ε w.u1 := rfl
        have htail : (List.map (fun t : Fin 3 × Fin 3 × ℕ ↦ polyhedralEpsVar ε t.1 t.2.1 t.2.2)
            tsTail).prod = w.u2.toPoly ε := by
          dsimp only [tsTail]; cases w.u2 <;> simp [PolyhedralTail.toPoly]
        rw [hleft, htail]
      exact ⟨c', hts_eq ▸ hc'⟩
    choose cw hcw using hmul_eps
    let C : PolyhedralNormalWord →₀ ℂ :=
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ w ∈ c.support, (coeff i j * c w) • cw i j w
    let evalLin : (PolyhedralNormalWord →₀ ℂ) →ₗ[ℂ] FreeAlgebra ℂ (ℕ × G) :=
      Finsupp.linearCombination ℂ (PolyhedralNormalWord.toPoly ε)
    have hC_sum : C.sum (fun w' r ↦ r • w'.toPoly ε) =
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ w ∈ c.support,
          (coeff i j * c w) • (cw i j w).sum (fun w' r ↦ r • w'.toPoly ε) := by
      change evalLin C = _; simp only [C, map_sum, map_smul]; rfl
    have hstep2 : S * (c.sum fun w r ↦ r • w.toPoly ε) - C.sum (fun w' r ↦ r • w'.toPoly ε) ∈
        polyhedralBasisIdeal G ε := by
      rw [hC_sum]
      have hS_mul : S * (c.sum fun w r ↦ r • w.toPoly ε) = ∑ i : Fin 3, ∑ j : Fin 3,
          ∑ w ∈ c.support, (coeff i j • polyhedralEpsVar ε i j p.1) * (c w • w.toPoly ε) := by
        dsimp only [S]; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finsupp.sum, Finset.mul_sum]
      change _ - ∑ i : Fin 3, ∑ j : Fin 3, ∑ w ∈ c.support,
          (coeff i j * c w) • (cw i j w).sum (fun w' r ↦ r • w'.toPoly ε) ∈ _
      rw [hS_mul, ← Finset.sum_sub_distrib]
      refine (polyhedralBasisIdeal G ε).asIdeal.sum_mem fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine (polyhedralBasisIdeal G ε).asIdeal.sum_mem fun j _ ↦ ?_
      rw [← Finset.sum_sub_distrib]; refine (polyhedralBasisIdeal G ε).asIdeal.sum_mem fun w _ ↦ ?_
      rw [smul_mul_smul_comm, ← smul_sub, Algebra.smul_def]
      exact TwoSidedIdeal.mem_asIdeal.mpr ((polyhedralBasisIdeal G ε).mul_mem_left _ _ (hcw i j w))
    exact ⟨C, by simpa only [List.map_cons, List.prod_cons] using sub_mem_trans hstep1 hstep2⟩
omit [Group G] in
private theorem freeAlgebra_eq_sum_wordCoeff (f : FreeAlgebra ℂ (ℕ × G)) :
    f = ∑ w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support,
      FreeAlgebra.wordCoeff f w • (w.toList.map (FreeAlgebra.ι ℂ)).prod := by
  apply FreeAlgebra.equivMonoidAlgebraFreeMonoid.injective
  rw [map_sum, ← MonoidAlgebra.coeff_inj]
  conv_lhs => rw [← Finsupp.sum_single (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff]
  rw [Finsupp.sum, MonoidAlgebra.coeff_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [map_smul, FreeAlgebra.equivMonoidAlgebraFreeMonoid_list_prod_map_ι, FreeMonoid.ofList_toList,
    MonoidAlgebra.smul_single', mul_one, MonoidAlgebra.coeff_single, FreeAlgebra.wordCoeff_def]
/-- **Spanning modulo the basis ideal (`\label{Lema14}`)**: whenever `e : ℂ[G]` and
`ε : Fin 3 → Fin 3 → ℂ[G]` satisfy `∑ i, ε i i = e` and the span of `{ε i j}` is a two-sided
ideal in `ℂ[G]`, every $G$-polynomial `f : FreeAlgebra ℂ (ℕ × G)` reduces modulo
`FreeAlgebra.weakGTIdealSpan ℂ (polyhedralBasis G ε)` to a finite $\mathbb{C}$-linear combination
of normal-form monomials in `polyhedralNormalSet ε`. -/
theorem exists_sub_finsupp_polyhedralNormalWord_mem (e : ℂ[G]) (ε : Fin 3 → Fin 3 → ℂ[G])
    (hsum : (∑ i : Fin 3, ε i i) = e) (hideal : ∀ (a : ℂ[G]) (i j : Fin 3),
      a * ε i j ∈ Submodule.span ℂ (Set.range (Function.uncurry ε)) ∧
      ε i j * a ∈ Submodule.span ℂ (Set.range (Function.uncurry ε))) (f : FreeAlgebra ℂ (ℕ × G)) :
    ∃ c : PolyhedralNormalWord →₀ ℂ,
      f - c.sum (fun w r ↦ r • w.toPoly ε) ∈ polyhedralBasisIdeal G ε := by
  classical
  choose cw hcw using fun u : FreeMonoid (ℕ × G) ↦
    list_prod_map_ι_congr_normalWords e ε hsum hideal u.toList
  let S := (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support
  refine ⟨∑ u ∈ S, FreeAlgebra.wordCoeff f u • cw u, ?_⟩
  let evalLin : (PolyhedralNormalWord →₀ ℂ) →ₗ[ℂ] FreeAlgebra ℂ (ℕ × G) :=
    Finsupp.linearCombination ℂ (PolyhedralNormalWord.toPoly ε)
  have hsum_eq : (∑ u ∈ S, FreeAlgebra.wordCoeff f u • cw u).sum (fun w r ↦ r • w.toPoly ε) =
      ∑ u ∈ S, FreeAlgebra.wordCoeff f u • (cw u).sum (fun w r ↦ r • w.toPoly ε) := by
    change evalLin (∑ u ∈ S, FreeAlgebra.wordCoeff f u • cw u) =
      ∑ u ∈ S, FreeAlgebra.wordCoeff f u • evalLin (cw u)
    rw [map_sum]; exact Finset.sum_congr rfl fun u _ ↦ map_smul evalLin _ _
  rw [hsum_eq]
  have hf_eq : f - ∑ u ∈ S, FreeAlgebra.wordCoeff f u • (cw u).sum (fun w r ↦ r • w.toPoly ε) =
      ∑ u ∈ S, FreeAlgebra.wordCoeff f u •
        ((u.toList.map (FreeAlgebra.ι ℂ)).prod - (cw u).sum (fun w r ↦ r • w.toPoly ε)) := by
    conv_lhs => arg 1; rw [freeAlgebra_eq_sum_wordCoeff f]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ (smul_sub _ _ _).symm
  rw [hf_eq]
  refine (polyhedralBasisIdeal G ε).asIdeal.sum_mem fun u _ ↦ ?_
  rw [Algebra.smul_def]
  exact TwoSidedIdeal.mem_asIdeal.mpr ((polyhedralBasisIdeal G ε).mul_mem_left _ _ (hcw u))

end Spanning

end Papers.arxiv_2402_13986
