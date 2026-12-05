module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Catherine Falvey, Heewon Hah, William
   Sheppard, Brian Sittinger, Rico Vicente, "Enumerating Diagonalizable Matrices over
   $\mathbb{Z}_{p^k}$", arXiv:2412.11358v1, https://arxiv.org/abs/2412.11358. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.LocalSimilarity
public import PaperLib.LinearAlgebra.Matrix.Diagonalizable
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Nat.PadicValNat
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Data.ZMod.LocalStructure
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import TauCeti.Data.ZMod.LocalRing

/-!
# Diagonalizable Matrices over $\mathbb{Z}_{p^k}$ and Diagonal Centralizer Orders

Formalization of Sections 1–3 of Falvey, Hah, Sheppard, Sittinger, and Vicente,
*Enumerating Diagonalizable Matrices over $\mathbb{Z}_{p^k}$* (`arXiv:2412.11358v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Diagonalizable sets, finsets, and uniqueness (`Section 1–2`)**:
  `diagMatSet`, `diagMatSet_def`, `mem_diagMatSet_iff`, `diagMatFinset`, `diagMatFinset_def`,
  `mem_diagMatFinset_iff`, `card_diagMatFinset_eq_ncard`, `card_matrix_fin_zmod_prime_pow`,
  `isUnit_det_iff_zmodCast_ne_zero`, `diag_unique_up_to_perm_zmod_prime_pow`,
  `diagMultiset_unique_of_isConj_zmod_prime_pow`, `zmod_six_nonunique_diagonalization_remark`.
* **Similarity classes, $|\mathrm{GL}_n(\mathbb{Z}_{p^k})|$, and first sum (`Section 3`)**:
  `card_similarityClass_eq_div_centralizerGL`, `card_GL_fin_zmod_prime_pow`,
  `natCard_GL_fin_zmod_prime_pow_pos`, `diagSym`, `diagSym_def`, `diagSym_coe`,
  `exists_fun_of_sym`, `diagSymClass`, `diagSymClass_def`, `mem_diagSymClass_iff`,
  `diagSymClass_eq_similarityClass`, `diagSymClass_pairwise_disjoint`,
  `biUnion_diagSymClass_eq_diagMatSet`, `diagSymCentralizerCard`, `diagSymCentralizerCard_def`,
  `diagSymCentralizerCard_eq`, `diagSymCentralizerCard_dvd_GL`, `diagSymCentralizerCard_pos`,
  `card_diagMatFinset_eq_sum_sym`, `card_diagMatFinset_eq_sum_sym_div`.
* **Truncated $p$-adic valuation and centralizer formula (`Section 3`)**:
  `pVal`, `pVal_def`, `pVal_zero`, `pVal_lt_of_ne_zero`, `pVal_le`, `pVal_neg`, `pVal_spec`,
  `pVal_eq_iff_unit_mul_pow`, `pVal_pow_dvd_val`, `not_pVal_succ_pow_dvd_val`,
  `pVal_le_iff_pow_dvd_val`, `pVal_add_ge_min`, `pVal_sub_ge_min`, `pVal_sub_eq_min_of_ne`,
  `natCard_mul_eq_zero_zmod_prime_pow`, `card_centralizerGL_diagonal_block`,
  `card_centralizerGL_diagonal_distinct`, `card_centralizerGL_diagonal_sym`.
* **Matrix types, second sum, and concrete witnesses (`Section 3`)**:
  `HasSameType`, `hasSameType_def`, `hasSameType_iff`, `hasSameType_refl`, `hasSameType_symm`,
  `hasSameType_trans`, `sameTypeSetoid`, `sameTypeSetoid_def`, `sameTypeSetoid_r`, `MatrixType`,
  `typeOfSym`, `typeOfSym_def`, `typeOfSym_eq_iff`, `typeOfSym_surjective`,
  `exists_sym_of_matrixType`, `card_centralizerGL_eq_of_hasSameType`, `typeCentralizerCard`,
  `typeCentralizerCard_def`, `typeCentralizerCard_typeOfSym`, `typeCentralizerCard_dvd_GL`,
  `typeCentralizerCard_pos`, `typeSimilarityCard`, `typeSimilarityCard_def`,
  `typeSimilarityCard_typeOfSym`, `typeClassCount`, `typeClassCount_def`,
  `sum_typeClassCount_eq_card_sym`, `card_diagMatFinset_eq_sum_matrixType`,
  `card_diagMatFinset_eq_sum_matrixType_div`, `sectionThree_type_example`,
  `SameTypeLiteral`, `sameTypeLiteral_def`, `sameTypeLiteral_not_centralizer_invariant`.

## Source correspondence

* Section 1–2 (`arXiv:2412.11358v1`):
  * $\mathrm{Diag}_n(R)$ and $|M_n(\mathbb{Z}_{p^k})|$: `diagMatSet`, `diagMatFinset`,
    `card_matrix_fin_zmod_prime_pow`.
  * Unit determinant criterion mod $p$: `isUnit_det_iff_zmodCast_ne_zero`.
  * `\label{thm:DDT}`: `diag_unique_up_to_perm_zmod_prime_pow`,
    `diagMultiset_unique_of_isConj_zmod_prime_pow`.
  * Section 2 Remark ($M_2(\mathbb{Z}_6)$ non-uniqueness):
    `zmod_six_nonunique_diagonalization_remark`.
* Section 3 (`arXiv:2412.11358v1`):
  * `\label{lemma:counting}`: `card_similarityClass_eq_div_centralizerGL`.
  * Order of $\mathrm{GL}_n(\mathbb{Z}_{p^k})$: `card_GL_fin_zmod_prime_pow`,
    `natCard_GL_fin_zmod_prime_pow_pos`.
  * `\label{eq:1}`: `card_diagMatFinset_eq_sum_sym`, `card_diagMatFinset_eq_sum_sym_div`.
  * `\label{thm:centralizer}`: `pVal`, `natCard_mul_eq_zero_zmod_prime_pow`,
    `card_centralizerGL_diagonal_block`, `card_centralizerGL_diagonal_distinct`,
    `card_centralizerGL_diagonal_sym`.
  * Matrix types and `\label{eq:2}`: `HasSameType`, `MatrixType`, `typeOfSym`,
    `card_centralizerGL_eq_of_hasSameType`, `typeCentralizerCard`, `typeSimilarityCard`,
    `typeClassCount`, `card_diagMatFinset_eq_sum_matrixType`,
    `card_diagMatFinset_eq_sum_matrixType_div`.
  * Section 3 Example ($M_3(\mathbb{Z}_8)$): `sectionThree_type_example`.
  * Definition of same type (`arXiv:2412.11358v1`, lines 262–271 and 280): `SameTypeLiteral`,
    `sameTypeLiteral_not_centralizer_invariant`.

## Formalization Notes

* In Section 3 (`arXiv:2412.11358v1`, lines 262–271 and 280), the literal definition of two
  diagonal matrices having the same type requires only equality of the unordered partition of $n$
  and a permutation $\sigma$ (written $\sigma \in S_n$ in the source rather than $\sigma \in S_g$)
  preserving pairwise $p$-adic valuations $l_{ij} = l'_{\sigma(i)\sigma(j)}$, omitting the condition
  that $\sigma$ preserve vertex multiplicities $m_i = m'_{\sigma(i)}$. Without multiplicity
  preservation, centralizer size is not type-invariant (`SameTypeLiteral` and
  `sameTypeLiteral_not_centralizer_invariant`); `HasSameType` incorporates multiplicity
  preservation.
-/

@[expose] public section

namespace Papers.arxiv_2412_11358

/-! ### 1. Diagonalizable Matrix Sets, Units, and Uniqueness over `ZMod (p ^ k)` -/

section Background

/-- The set of diagonalizable `n × n` matrices over a commutative ring `R`. -/
def diagMatSet (n : ℕ) (R : Type*) [CommRing R] : Set (Matrix (Fin n) (Fin n) R) :=
  {A | A.IsDiagonalizable}

/-- Definitional unfolding of `diagMatSet`. -/
theorem diagMatSet_def (n : ℕ) (R : Type*) [CommRing R] :
    diagMatSet n R = {A : Matrix (Fin n) (Fin n) R | A.IsDiagonalizable} := rfl

/-- Membership characterization for `diagMatSet`. -/
@[simp, grind =]
theorem mem_diagMatSet_iff {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin n) (Fin n) R} : A ∈ diagMatSet n R ↔ A.IsDiagonalizable := Iff.rfl

/-- The finset of diagonalizable `n × n` matrices over a finite commutative ring `R`. -/
noncomputable def diagMatFinset (n : ℕ) (R : Type*) [CommRing R] [Finite R] :
    Finset (Matrix (Fin n) (Fin n) R) :=
  (Set.toFinite (diagMatSet n R)).toFinset

/-- Definitional unfolding of `diagMatFinset`. -/
theorem diagMatFinset_def (n : ℕ) (R : Type*) [CommRing R] [Finite R] :
    diagMatFinset n R = (Set.toFinite (diagMatSet n R)).toFinset := rfl

/-- Membership characterization for `diagMatFinset`. -/
@[simp, grind =]
theorem mem_diagMatFinset_iff {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    {A : Matrix (Fin n) (Fin n) R} :
    A ∈ diagMatFinset n R ↔ A.IsDiagonalizable := Set.Finite.mem_toFinset _

/-- Cardinality of `diagMatFinset n R` equals `Set.ncard (diagMatSet n R)`. -/
theorem card_diagMatFinset_eq_ncard (n : ℕ) (R : Type*) [CommRing R] [Finite R] :
    (diagMatFinset n R).card = (diagMatSet n R).ncard := by
  rw [← Set.ncard_coe_finset (diagMatFinset n R)]
  congr 1; ext A; simp [mem_diagMatFinset_iff, mem_diagMatSet_iff]

/-- The cardinality of `Matrix (Fin n) (Fin n) (ZMod (p ^ k))` equals `p ^ (k * n ^ 2)`. -/
theorem card_matrix_fin_zmod_prime_pow (n p k : ℕ) :
    Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) = p ^ (k * n ^ 2) := by
  have hmat : Nat.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) =
      Nat.card (ZMod (p ^ k)) ^ (n * n) := by
    change Nat.card (Fin n → Fin n → ZMod (p ^ k)) = _
    simp [Nat.card_fun, pow_mul]
  rw [hmat, Nat.card_zmod, ← pow_mul]; congr 1; ring

/-- A square matrix over `ZMod (p ^ k)` (`p` prime, `1 ≤ k`) has unit determinant if and only if
the reduction of its determinant modulo `p` is nonzero. -/
theorem isUnit_det_iff_zmodCast_ne_zero {n p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) :
    IsUnit A.det ↔ ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p) A.det ≠ 0 :=
  ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k hk A.det

/-- If `A` over `ZMod (p ^ k)` (`p` prime, `1 ≤ k`) is conjugate to both `Matrix.diagonal d`
and `Matrix.diagonal d'`, then `d' = d ∘ σ` for some permutation `σ : Equiv.Perm (Fin n)`. -/
theorem diag_unique_up_to_perm_zmod_prime_pow {n p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ k))} {d d' : Fin n → ZMod (p ^ k)}
    (h : IsConj A (Matrix.diagonal d)) (h' : IsConj A (Matrix.diagonal d')) :
    ∃ σ : Equiv.Perm (Fin n), d' = d ∘ σ := by
  have : IsLocalRing (ZMod (p ^ k)) := ZMod.isLocalRing_prime_pow Fact.out hk
  exact Matrix.exists_perm_of_isConj_diagonal_of_isConj h h'

/-- If `A` over `ZMod (p ^ k)` (`p` prime, `1 ≤ k`) is conjugate to both `Matrix.diagonal d`
and `Matrix.diagonal d'`, then `d` and `d'` induce the same multiset of diagonal entries. -/
theorem diagMultiset_unique_of_isConj_zmod_prime_pow {n p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ k))} {d d' : Fin n → ZMod (p ^ k)}
    (h : IsConj A (Matrix.diagonal d)) (h' : IsConj A (Matrix.diagonal d')) :
    (Finset.univ.val.map d : Multiset (ZMod (p ^ k))) = Finset.univ.val.map d' := by
  have : IsLocalRing (ZMod (p ^ k)) := ZMod.isLocalRing_prime_pow Fact.out hk
  exact Matrix.diagMultiset_eq_of_isConj (h.symm.trans h')

/-- Over `ZMod 6`, the matrix `Matrix.of ![![(2 : ZMod 6), 3], ![4, 3]]` is conjugate to both
`Matrix.diagonal ![2, 3]` and `Matrix.diagonal ![5, 0]`, even though no permutation relates the
two diagonal entry tuples. -/
theorem zmod_six_nonunique_diagonalization_remark :
    let A : Matrix (Fin 2) (Fin 2) (ZMod 6) := Matrix.of ![![2, 3], ![4, 3]]
    IsConj A (Matrix.diagonal ![(2 : ZMod 6), 3]) ∧
      IsConj A (Matrix.diagonal ![(5 : ZMod 6), 0]) ∧
      ¬ ∃ σ : Equiv.Perm (Fin 2), ![(5 : ZMod 6), 0] = ![(2 : ZMod 6), 3] ∘ σ := by
  intro A
  let P : (Matrix (Fin 2) (Fin 2) (ZMod 6))ˣ :=
    ⟨Matrix.of ![![1, 3], ![2, 1]], Matrix.of ![![1, 3], ![4, 1]], by decide, by decide⟩
  let Q : (Matrix (Fin 2) (Fin 2) (ZMod 6))ˣ :=
    ⟨Matrix.of ![![1, 3], ![5, 2]], Matrix.of ![![4, 3], ![5, 5]], by decide, by decide⟩
  refine ⟨⟨P⁻¹, by rw [SemiconjBy]; decide⟩, ⟨Q⁻¹, by rw [SemiconjBy]; decide⟩, ?_⟩
  rintro ⟨σ, hσ⟩
  have h0 := congrFun hσ 0
  have hcases : σ 0 = 0 ∨ σ 0 = 1 := by
    rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1) with hval | hval
    · exact Or.inl (Fin.ext hval)
    · exact Or.inr (Fin.ext hval)
  rcases hcases with hσ0 | hσ0 <;>
    · rw [Function.comp_apply, hσ0] at h0; exact absurd h0 (by decide)

end Background

/-! ### 2. Similarity Classes, `|GL_n(ZMod (p ^ k))|`, and First Enumeration Sum -/

section SimilarityCounting

/-- Over any finite commutative ring `R`, the cardinality of the similarity class of `A` equals
`|GL n R| / |C(A)|`. -/
theorem card_similarityClass_eq_div_centralizerGL {n : ℕ} {R : Type*} [CommRing R] [Finite R]
    (A : Matrix (Fin n) (Fin n) R) :
    Nat.card (Matrix.similarityClass A) =
      Nat.card (GL (Fin n) R) / Nat.card (Matrix.centralizerGL A) :=
  Matrix.natCard_similarityClass_eq_div A

/-- Order of `GL (Fin n) (ZMod (p ^ k))` for prime `p` and `1 ≤ k`. -/
theorem card_GL_fin_zmod_prime_pow (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.card (GL (Fin n) (ZMod (p ^ k))) =
      p ^ (n ^ 2 * (k - 1)) * ∏ l ∈ Finset.Icc 1 n, (p ^ n - p ^ (l - 1)) :=
  Matrix.GeneralLinearGroup.natCard_fin_zmod_prime_pow_Icc n p k hk

/-- Positivity of `Nat.card (GL (Fin n) (ZMod (p ^ k)))` for prime `p` and `1 ≤ k`. -/
theorem natCard_GL_fin_zmod_prime_pow_pos (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    0 < Nat.card (GL (Fin n) (ZMod (p ^ k))) := by
  rw [card_GL_fin_zmod_prime_pow n p k hk]
  refine mul_pos (pow_pos (Fact.out : p.Prime).pos _) (Finset.prod_pos fun l hl ↦ ?_)
  rw [Finset.mem_Icc] at hl
  exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (by omega))

/-- The unordered `n`-tuple (`Sym R n`) of diagonal entries of `d : Fin n → R`. -/
def diagSym {n : ℕ} {R : Type*} (d : Fin n → R) : Sym R n := ⟨Finset.univ.val.map d, by simp⟩

/-- Definitional unfolding of `diagSym`. -/
theorem diagSym_def {n : ℕ} {R : Type*} (d : Fin n → R) :
    diagSym d = ⟨Finset.univ.val.map d, by simp⟩ := rfl

/-- Coercion of `diagSym d` to `Multiset R`. -/
@[simp, grind =]
theorem diagSym_coe {n : ℕ} {R : Type*} (d : Fin n → R) :
    ((diagSym d : Sym R n) : Multiset R) = Finset.univ.val.map d := rfl

/-- Every `s : Sym R n` arises as `diagSym d` for some `d : Fin n → R`. -/
theorem exists_fun_of_sym {n : ℕ} {R : Type*} (s : Sym R n) :
    ∃ d : Fin n → R, diagSym d = s := by
  rcases s with ⟨⟨l⟩, hl⟩
  have hl_len : l.length = n := by simpa using hl
  subst hl_len
  refine ⟨fun i : Fin l.length ↦ l[i.1], Sym.ext ?_⟩
  have hfin : (Finset.univ : Finset (Fin l.length)).val = ↑(List.finRange l.length) :=
    congrArg Finset.val (Fin.univ_def l.length)
  rw [diagSym_coe, hfin, Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_getElem]
  rfl

/-- The similarity class of matrices in `M_n(ZMod (p ^ k))` whose diagonalization has unordered
diagonal multiset `s : Sym (ZMod (p ^ k)) n`. -/
def diagSymClass (n p k : ℕ) (s : Sym (ZMod (p ^ k)) n) :
    Set (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) :=
  {A | ∃ d : Fin n → ZMod (p ^ k), diagSym d = s ∧ IsConj A (Matrix.diagonal d)}

/-- Definitional unfolding of `diagSymClass`. -/
theorem diagSymClass_def (n p k : ℕ) (s : Sym (ZMod (p ^ k)) n) :
    diagSymClass n p k s =
      {A : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) |
        ∃ d : Fin n → ZMod (p ^ k), diagSym d = s ∧ IsConj A (Matrix.diagonal d)} := rfl

/-- Membership characterization for `diagSymClass`. -/
@[simp, grind =]
theorem mem_diagSymClass_iff {n p k : ℕ} {s : Sym (ZMod (p ^ k)) n}
    {A : Matrix (Fin n) (Fin n) (ZMod (p ^ k))} :
    A ∈ diagSymClass n p k s ↔
      ∃ d : Fin n → ZMod (p ^ k), diagSym d = s ∧ IsConj A (Matrix.diagonal d) := Iff.rfl

/-- Whenever `diagSym d = s`, `diagSymClass n p k s` coincides with
`Matrix.similarityClass (Matrix.diagonal d)`. -/
theorem diagSymClass_eq_similarityClass {n p k : ℕ} {s : Sym (ZMod (p ^ k)) n}
    {d : Fin n → ZMod (p ^ k)} (hd : diagSym d = s) :
    diagSymClass n p k s = Matrix.similarityClass (Matrix.diagonal d) := by
  ext A
  rw [mem_diagSymClass_iff, Matrix.mem_similarityClass_iff]
  refine ⟨fun ⟨d', hd', hAd'⟩ ↦ ?_, fun hA ↦ ⟨d, hd, hA.symm⟩⟩
  have hm : (Finset.univ.val.map d : Multiset (ZMod (p ^ k))) = Finset.univ.val.map d' := by
    rw [← diagSym_coe d, ← diagSym_coe d', hd, hd']
  exact (hAd'.trans (Matrix.isConj_diagonal_of_diagMultiset_eq hm.symm)).symm

/-- For prime `p` and `1 ≤ k`, the sets `diagSymClass n p k s` are pairwise disjoint as `s`
ranges over `Sym (ZMod (p ^ k)) n`. -/
theorem diagSymClass_pairwise_disjoint (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (Set.univ : Set (Sym (ZMod (p ^ k)) n)).PairwiseDisjoint (diagSymClass n p k) := by
  intro s₁ _ s₂ _ hne
  change Disjoint (diagSymClass n p k s₁) (diagSymClass n p k s₂)
  rw [Set.disjoint_left]
  rintro A hA₁ hA₂
  obtain ⟨d₁, rfl, hAd₁⟩ := mem_diagSymClass_iff.mp hA₁
  obtain ⟨d₂, rfl, hAd₂⟩ := mem_diagSymClass_iff.mp hA₂
  apply hne; apply Sym.ext; rw [diagSym_coe, diagSym_coe]
  exact diagMultiset_unique_of_isConj_zmod_prime_pow hk hAd₁ hAd₂

/-- The union of `diagSymClass n p k s` over all `s : Sym (ZMod (p ^ k)) n` equals
`diagMatSet n (ZMod (p ^ k))`. -/
theorem biUnion_diagSymClass_eq_diagMatSet (n p k : ℕ) :
    (⋃ s : Sym (ZMod (p ^ k)) n, diagSymClass n p k s) = diagMatSet n (ZMod (p ^ k)) := by
  ext A
  rw [Set.mem_iUnion, mem_diagMatSet_iff, Matrix.isDiagonalizable_iff_exists_isConj]
  exact ⟨fun ⟨_, d, _, h⟩ ↦ ⟨d, h⟩, fun ⟨d, h⟩ ↦ ⟨diagSym d, d, rfl, h⟩⟩

/-- Canonical centralizer cardinality attached to `s : Sym (ZMod (p ^ k)) n`. -/
noncomputable def diagSymCentralizerCard (n p k : ℕ) (s : Sym (ZMod (p ^ k)) n) : ℕ :=
  Nat.card (Matrix.centralizerGL (Matrix.diagonal (exists_fun_of_sym s).choose))

/-- Definitional unfolding of `diagSymCentralizerCard`. -/
theorem diagSymCentralizerCard_def (n p k : ℕ) (s : Sym (ZMod (p ^ k)) n) :
    diagSymCentralizerCard n p k s =
      Nat.card (Matrix.centralizerGL (Matrix.diagonal (exists_fun_of_sym s).choose)) := rfl

private theorem natCard_centralizerGL_eq_of_isConj {n : ℕ} {R : Type*} [CommRing R]
    {A B : Matrix (Fin n) (Fin n) R} (h : IsConj A B) :
    Nat.card (Matrix.centralizerGL A) = Nat.card (Matrix.centralizerGL B) := by
  obtain ⟨u, hu⟩ := h
  let uM : Matrix (Fin n) (Fin n) R := u
  let uiM : Matrix (Fin n) (Fin n) R := ↑u⁻¹
  have hB : B = uM * A * uiM := by rw [hu.eq, Matrix.mul_assoc]; simp [uiM]
  have hBu : B * uM = uM * A := hu.eq.symm
  have hAu : uiM * B = A * uiM := by rw [hB]; simp [uM, uiM, Matrix.mul_assoc]
  let e : Matrix.centralizerGL A ≃ Matrix.centralizerGL B :=
    { toFun := fun P ↦ ⟨u * P.1 * u⁻¹, by
        rw [Matrix.mem_centralizerGL_iff, hB]
        have hP := Matrix.mem_centralizerGL_iff.mp P.2
        simp only [Units.val_mul]
        calc uM * (P.1 : Matrix (Fin n) (Fin n) R) * uiM * (uM * A * uiM)
            = uM * ((P.1 : Matrix (Fin n) (Fin n) R) * A) * uiM := by
                simp [uM, uiM, Matrix.mul_assoc]
          _ = uM * (A * (P.1 : Matrix (Fin n) (Fin n) R)) * uiM := by rw [hP]
          _ = uM * A * uiM * (uM * (P.1 : Matrix (Fin n) (Fin n) R) * uiM) := by
                simp [uM, uiM, Matrix.mul_assoc]⟩
      invFun := fun Q ↦ ⟨u⁻¹ * Q.1 * u, by
        rw [Matrix.mem_centralizerGL_iff]
        have hQ := Matrix.mem_centralizerGL_iff.mp Q.2
        simp only [Units.val_mul]
        calc uiM * (Q.1 : Matrix (Fin n) (Fin n) R) * uM * A
            = uiM * (Q.1 : Matrix (Fin n) (Fin n) R) * (B * uM) := by
                rw [hBu, Matrix.mul_assoc]
          _ = uiM * ((Q.1 : Matrix (Fin n) (Fin n) R) * B) * uM := by simp [Matrix.mul_assoc]
          _ = uiM * (B * (Q.1 : Matrix (Fin n) (Fin n) R)) * uM := by rw [hQ]
          _ = A * (uiM * (Q.1 : Matrix (Fin n) (Fin n) R) * uM) := by
                rw [← Matrix.mul_assoc uiM B, hAu]; simp [Matrix.mul_assoc]⟩
      left_inv := fun P ↦ Subtype.ext (by simp [mul_assoc])
      right_inv := fun Q ↦ Subtype.ext (by simp [mul_assoc]) }
  exact Nat.card_congr e

/-- For any `d` with `diagSym d = s`, `diagSymCentralizerCard n p k s` equals
`Nat.card (Matrix.centralizerGL (Matrix.diagonal d))`. -/
theorem diagSymCentralizerCard_eq {n p k : ℕ} {s : Sym (ZMod (p ^ k)) n}
    {d : Fin n → ZMod (p ^ k)} (hd : diagSym d = s) :
    diagSymCentralizerCard n p k s = Nat.card (Matrix.centralizerGL (Matrix.diagonal d)) := by
  rw [diagSymCentralizerCard_def]
  have hm : (Finset.univ.val.map (exists_fun_of_sym s).choose : Multiset (ZMod (p ^ k))) =
      Finset.univ.val.map d := by
    rw [← diagSym_coe, ← diagSym_coe, (exists_fun_of_sym s).choose_spec, hd]
  exact natCard_centralizerGL_eq_of_isConj (Matrix.isConj_diagonal_of_diagMultiset_eq hm)

/-- `diagSymCentralizerCard n p k s` divides `Nat.card (GL (Fin n) (ZMod (p ^ k)))`. -/
theorem diagSymCentralizerCard_dvd_GL (n p k : ℕ) (s : Sym (ZMod (p ^ k)) n) :
    diagSymCentralizerCard n p k s ∣ Nat.card (GL (Fin n) (ZMod (p ^ k))) :=
  Matrix.natCard_centralizerGL_dvd_natCard_GL _

/-- Positivity of `diagSymCentralizerCard n p k s` whenever `p ^ k ≠ 0`. -/
theorem diagSymCentralizerCard_pos (n p k : ℕ) [NeZero (p ^ k)]
    (s : Sym (ZMod (p ^ k)) n) : 0 < diagSymCentralizerCard n p k s := by
  rw [diagSymCentralizerCard_def]
  have : Nonempty (Matrix.centralizerGL (Matrix.diagonal (exists_fun_of_sym s).choose)) :=
    ⟨⟨1, (Matrix.centralizerGL _).one_mem⟩⟩
  exact Nat.card_pos

/-- First enumeration identity: `|(diagMatFinset n (ZMod (p ^ k)))|` is the sum of the
similarity-class sizes over `s : Sym (ZMod (p ^ k)) n`. -/
theorem card_diagMatFinset_eq_sum_sym (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (diagMatFinset n (ZMod (p ^ k))).card =
      ∑ s : Sym (ZMod (p ^ k)) n, Nat.card (diagSymClass n p k s) := by
  classical
  let C : Sym (ZMod (p ^ k)) n → Finset (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) :=
    fun s ↦ (Set.toFinite (diagSymClass n p k s)).toFinset
  have hunion : diagMatFinset n (ZMod (p ^ k)) = Finset.univ.biUnion C := by
    ext A
    simp only [mem_diagMatFinset_iff, Finset.mem_biUnion, Finset.mem_univ,
      Set.Finite.mem_toFinset, true_and, C]
    rw [← mem_diagMatSet_iff, ← biUnion_diagSymClass_eq_diagMatSet n p k, Set.mem_iUnion]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Sym (ZMod (p ^ k)) n)) :
      Set (Sym (ZMod (p ^ k)) n)) C := by
    intro s₁ _ s₂ _ hne
    change Disjoint (C s₁) (C s₂)
    rw [Finset.disjoint_left]
    intro A hA₁ hA₂
    rw [Set.Finite.mem_toFinset] at hA₁ hA₂
    exact (Set.disjoint_left.mp
      (diagSymClass_pairwise_disjoint n p k hk trivial trivial hne)) hA₁ hA₂
  rw [hunion, Finset.card_biUnion (fun s₁ hs₁ s₂ hs₂ hne ↦ hdisj hs₁ hs₂ hne)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← Fintype.card_coe (C s), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Set.Finite.mem_toFinset _)

/-- First enumeration identity in quotient form: `|(diagMatFinset n (ZMod (p ^ k)))|` equals
`∑ s : Sym (ZMod (p ^ k)) n, |GL_n(ZMod (p ^ k))| / diagSymCentralizerCard n p k s`. -/
theorem card_diagMatFinset_eq_sum_sym_div (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (diagMatFinset n (ZMod (p ^ k))).card =
      ∑ s : Sym (ZMod (p ^ k)) n,
        Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s := by
  rw [card_diagMatFinset_eq_sum_sym n p k hk]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  obtain ⟨d, hd⟩ := exists_fun_of_sym s
  rw [diagSymClass_eq_similarityClass hd, card_similarityClass_eq_div_centralizerGL,
    diagSymCentralizerCard_eq hd]

end SimilarityCounting

/-! ### 3. Truncated `p`-adic Valuation in `ZMod (p ^ k)` and Centralizer Formula -/

section PValAndCentralizer

/-- The truncated `p`-adic valuation on `ZMod (p ^ k)`, returning `k` at `0` and
`padicValNat p x.val` for `x ≠ 0`. -/
def pVal (p k : ℕ) (x : ZMod (p ^ k)) : ℕ := if x = 0 then k else padicValNat p x.val

/-- Definitional unfolding of `pVal`. -/
theorem pVal_def (p k : ℕ) (x : ZMod (p ^ k)) :
    pVal p k x = if x = 0 then k else padicValNat p x.val := rfl

/-- `pVal p k 0 = k`. -/
@[simp, grind =]
theorem pVal_zero (p k : ℕ) : pVal p k 0 = k := ite_eq_left rfl

private theorem zmod_val_ne_zero {m : ℕ} [NeZero m] {x : ZMod m} (hx : x ≠ 0) :
    x.val ≠ 0 := fun h ↦ hx (by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])

/-- For prime `p` and nonzero `x : ZMod (p ^ k)`, `pVal p k x < k`. -/
theorem pVal_lt_of_ne_zero {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)} (hx : x ≠ 0) :
    pVal p k x < k := by
  rw [pVal_def, ite_eq_right hx, Nat.padicValNat_def]
  have hx0 : x.val ≠ 0 := zmod_val_ne_zero hx
  by_contra! hge
  exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hx0)
    ((Nat.pow_dvd_pow p hge).trans (pow_multiplicity_dvd p x.val))) (not_le_of_gt x.val_lt)

/-- For prime `p` and any `x : ZMod (p ^ k)`, `pVal p k x ≤ k`. -/
theorem pVal_le {p k : ℕ} [Fact p.Prime] (x : ZMod (p ^ k)) : pVal p k x ≤ k := by
  by_cases hx : x = 0 <;> [simp [hx]; exact (pVal_lt_of_ne_zero hx).le]

private theorem zmod_val_neg_of_ne_zero {m : ℕ} [NeZero m] {x : ZMod m} (hx : x ≠ 0) :
    (-x).val = m - x.val := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hlt : m - x.val < m := Nat.sub_lt hm (Nat.pos_of_ne_zero (zmod_val_ne_zero hx))
  have hcast : ((m - x.val : ℕ) : ZMod m) = -x := by
    rw [Nat.cast_sub x.val_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
  rw [← hcast]
  exact ZMod.val_natCast_of_lt hlt

/-- Negation preserves `pVal`. -/
@[simp, grind =]
theorem pVal_neg {p k : ℕ} [Fact p.Prime] (x : ZMod (p ^ k)) : pVal p k (-x) = pVal p k x := by
  by_cases hx : x = 0
  · simp [hx]
  have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
  have hxlt : multiplicity p x.val < k := by
    have h := pVal_lt_of_ne_zero hx
    rwa [pVal_def, ite_eq_right hx, Nat.padicValNat_def] at h
  have hnxlt : multiplicity p (p ^ k - x.val) < k := by
    have h := pVal_lt_of_ne_zero hnx
    rwa [pVal_def, ite_eq_right hnx, zmod_val_neg_of_ne_zero hx, Nat.padicValNat_def] at h
  rw [pVal_def, ite_eq_right hnx, pVal_def, ite_eq_right hx, zmod_val_neg_of_ne_zero hx,
    Nat.padicValNat_def, Nat.padicValNat_def]
  have hx0 : x.val ≠ 0 := zmod_val_ne_zero hx
  have hnx0 : p ^ k - x.val ≠ 0 := Nat.sub_ne_zero_of_lt x.val_lt
  refine le_antisymm ?_ ?_
  · rw [← multiplicity_dvd_iff_le hx0]
    have hpk : p ^ multiplicity p (p ^ k - x.val) ∣ p ^ k := Nat.pow_dvd_pow p hnxlt.le
    have hadd : p ^ k - x.val + x.val = p ^ k := Nat.sub_add_cancel x.val_lt.le
    exact (Nat.dvd_add_right (pow_multiplicity_dvd p (p ^ k - x.val))).mp (hadd.symm ▸ hpk)
  · rw [← multiplicity_dvd_iff_le hnx0]
    exact Nat.dvd_sub (Nat.pow_dvd_pow p hxlt.le) (pow_multiplicity_dvd p x.val)

private theorem zmod_prime_pow_divMaxPow {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : x ≠ 0) :
    let l := pVal p k x
    let q := x.val.divMaxPow p
    l < k ∧ q * p ^ l = x.val ∧ ¬ p ∣ q ∧ Nat.Coprime (p ^ k) q ∧
      p ^ k = p ^ l * p ^ (k - l) := by
  have hp : p.Prime := Fact.out
  have hl_lt : pVal p k x < k := pVal_lt_of_ne_zero hx
  have hl_eq : pVal p k x = padicValNat p x.val := by rw [pVal_def, ite_eq_right hx]
  have hmul : x.val.divMaxPow p * p ^ pVal p k x = x.val := by
    rw [hl_eq]; exact Nat.divMaxPow_mul_pow_padicValNat p x.val
  have hndvd : ¬ p ∣ x.val.divMaxPow p := Nat.not_dvd_divMaxPow hp.one_lt (zmod_val_ne_zero hx)
  exact ⟨hl_lt, hmul, hndvd, (hp.coprime_iff_not_dvd.mpr hndvd).pow_left _,
    by rw [← pow_add, Nat.add_sub_cancel' hl_lt.le]⟩

/-- Exact unit-power factorization of any nonzero `x : ZMod (p ^ k)`. -/
theorem pVal_spec {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)} (hx : x ≠ 0) :
    ∃ r : (ZMod (p ^ (k - pVal p k x)))ˣ,
      x = (r.1.val : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ pVal p k x := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, hmul, hndvd, _, hsplit⟩ := zmod_prime_pow_divMaxPow hx
  set l := pVal p k x; set q := x.val.divMaxPow p
  have hqlt : q < p ^ (k - l) := Nat.lt_of_mul_lt_mul_right (a := p ^ l)
    (by rw [hmul, mul_comm (p ^ (k - l)), ← hsplit]; exact x.val_lt)
  have hcop' : Nat.Coprime q (p ^ (k - l)) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right _
  have hpos : NeZero (p ^ (k - l)) := ⟨(pow_pos hp.pos _).ne'⟩
  refine ⟨ZMod.unitOfCoprime q hcop', ?_⟩
  have hrval : (ZMod.unitOfCoprime q hcop').1.val = q := by
    change (q : ZMod (p ^ (k - l))).val = q; exact ZMod.val_natCast_of_lt hqlt
  rw [hrval]
  calc x = (x.val : ZMod (p ^ k)) := (ZMod.natCast_zmod_val x).symm
    _ = ((q * p ^ l : ℕ) : ZMod (p ^ k)) := by rw [hmul]
    _ = (q : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ l := by push_cast; rfl

/-- Characterization of `pVal p k x = l` (for `l ≤ k`) via `x = r * p ^ l` with
`r ∈ (ZMod (p ^ (k - l)))ˣ`. -/
theorem pVal_eq_iff_unit_mul_pow {p k l : ℕ} [Fact p.Prime] (hl : l ≤ k)
    (x : ZMod (p ^ k)) :
    pVal p k x = l ↔
      ∃ r : (ZMod (p ^ (k - l)))ˣ, x = (r.1.val : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ l := by
  have hp : p.Prime := Fact.out
  constructor
  · intro h; subst h
    by_cases hx : x = 0
    · subst hx
      refine ⟨1, ?_⟩
      have hsub : Subsingleton (ZMod (p ^ (k - pVal p k 0))) := by
        rw [pVal_zero, Nat.sub_self, pow_zero]; infer_instance
      have h1 : (1 : ZMod (p ^ (k - pVal p k 0))).val = 0 := by
        rw [Subsingleton.elim (1 : ZMod (p ^ (k - pVal p k 0))) 0, ZMod.val_zero]
      simp [h1]
    · exact pVal_spec hx
  · rintro ⟨r, rfl⟩
    by_cases hlk : l = k
    · subst hlk
      have hsub : Subsingleton (ZMod (p ^ (l - l))) := by
        rw [Nat.sub_self, pow_zero]; infer_instance
      have h1 : r.1.val = 0 := by rw [Subsingleton.elim r.1 0, ZMod.val_zero]
      simp [h1]
    · have hlt : l < k := lt_of_le_of_ne hl hlk
      have hpos : NeZero (p ^ (k - l)) := ⟨(pow_pos hp.pos _).ne'⟩
      have hcop : Nat.Coprime r.1.val (p ^ (k - l)) := by
        rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact r.isUnit
      have hndvd : ¬ p ∣ r.1.val := fun hdvd ↦
        hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdvd (dvd_pow_self p (by omega)))
      have hq0 : r.1.val ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero p)
      have hmul_lt : r.1.val * p ^ l < p ^ k :=
        (Nat.mul_lt_mul_of_pos_right r.1.val_lt (pow_pos hp.pos l)).trans_eq
          (by rw [← pow_add, Nat.sub_add_cancel hl])
      have hx_ne : (r.1.val : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ l ≠ 0 := fun h0 ↦ by
        have heq : ((r.1.val * p ^ l : ℕ) : ZMod (p ^ k)) = 0 := by
          simpa [Nat.cast_mul, Nat.cast_pow] using h0
        exact absurd (Nat.le_of_dvd (mul_pos (Nat.pos_of_ne_zero hq0) (pow_pos hp.pos l))
          ((ZMod.natCast_eq_zero_iff _ _).mp heq)) (not_le_of_gt hmul_lt)
      have hval : ((r.1.val : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ l).val = r.1.val * p ^ l := by
        have heq : (r.1.val : ZMod (p ^ k)) * (p : ZMod (p ^ k)) ^ l =
            ((r.1.val * p ^ l : ℕ) : ZMod (p ^ k)) := by push_cast; rfl
        rw [heq]; exact ZMod.val_natCast_of_lt hmul_lt
      rw [pVal_def, ite_eq_right hx_ne, hval, Nat.padicValNat_def,
        Nat.multiplicity_mul hq0 (pow_ne_zero l hp.ne_zero),
        multiplicity_eq_zero_of_not_dvd hndvd, Nat.multiplicity_prime_pow, zero_add]

/-- `p ^ pVal p k x` divides `x.val`. -/
theorem pVal_pow_dvd_val {p k : ℕ} (x : ZMod (p ^ k)) :
    p ^ pVal p k x ∣ x.val := by
  by_cases hx : x = 0
  · simp [hx]
  rw [pVal_def, ite_eq_right hx, Nat.padicValNat_def]; exact pow_multiplicity_dvd p x.val

/-- For nonzero `x : ZMod (p ^ k)`, `p ^ (pVal p k x + 1)` does not divide `x.val`. -/
theorem not_pVal_succ_pow_dvd_val {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : x ≠ 0) : ¬ p ^ (pVal p k x + 1) ∣ x.val := by
  rw [pVal_def, ite_eq_right hx, Nat.padicValNat_def]
  exact pow_succ_multiplicity_not_dvd (zmod_val_ne_zero hx)

/-- For `l ≤ k`, `l ≤ pVal p k x` if and only if `p ^ l ∣ x.val`. -/
theorem pVal_le_iff_pow_dvd_val {p k l : ℕ} [Fact p.Prime] (hl : l ≤ k)
    (x : ZMod (p ^ k)) : l ≤ pVal p k x ↔ p ^ l ∣ x.val := by
  by_cases hx : x = 0
  · simp [hx, hl]
  rw [pVal_def, ite_eq_right hx, Nat.padicValNat_def]
  exact (multiplicity_dvd_iff_le (zmod_val_ne_zero hx)).symm

/-- Ultrametric inequality for `pVal` under addition:
`min (pVal p k x) (pVal p k y) ≤ pVal p k (x + y)`. -/
theorem pVal_add_ge_min {p k : ℕ} [Fact p.Prime] (x y : ZMod (p ^ k)) :
    min (pVal p k x) (pVal p k y) ≤ pVal p k (x + y) := by
  set m := min (pVal p k x) (pVal p k y)
  have hm_le : m ≤ k := le_trans (min_le_left _ _) (pVal_le x)
  rw [pVal_le_iff_pow_dvd_val hm_le, ZMod.val_add]
  exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hm_le)).mpr
    (dvd_add ((Nat.pow_dvd_pow p (min_le_left _ _)).trans (pVal_pow_dvd_val x))
      ((Nat.pow_dvd_pow p (min_le_right _ _)).trans (pVal_pow_dvd_val y)))

/-- Ultrametric inequality for `pVal` on differences:
`min (pVal p k (a - b)) (pVal p k (a - c)) ≤ pVal p k (b - c)`. -/
theorem pVal_sub_ge_min {p k : ℕ} [Fact p.Prime] (a b c : ZMod (p ^ k)) :
    min (pVal p k (a - b)) (pVal p k (a - c)) ≤ pVal p k (b - c) := by
  rw [show b - c = (a - c) + -(a - b) by ring, min_comm, ← pVal_neg (a - b)]
  exact pVal_add_ge_min _ _

/-- When `pVal p k (a - b) ≠ pVal p k (a - c)`, equality holds in the ultrametric inequality:
`pVal p k (b - c) = min (pVal p k (a - b)) (pVal p k (a - c))`. -/
theorem pVal_sub_eq_min_of_ne {p k : ℕ} [Fact p.Prime] {a b c : ZMod (p ^ k)}
    (hne : pVal p k (a - b) ≠ pVal p k (a - c)) :
    pVal p k (b - c) = min (pVal p k (a - b)) (pVal p k (a - c)) := by
  have h1 : min (pVal p k (a - b)) (pVal p k (a - c)) ≤ pVal p k (b - c) := by
    rw [show b - c = (a - c) + -(a - b) by ring, min_comm, ← pVal_neg (a - b)]
    exact pVal_add_ge_min _ _
  have h2 : min (pVal p k (a - b)) (pVal p k (b - c)) ≤ pVal p k (a - c) := by
    rw [show a - c = (a - b) + (b - c) by ring]; exact pVal_add_ge_min _ _
  have h3 : min (pVal p k (a - c)) (pVal p k (b - c)) ≤ pVal p k (a - b) := by
    rw [show a - b = (a - c) + -(b - c) by ring, ← pVal_neg (b - c)]
    exact pVal_add_ge_min _ _
  omega

/-- For nonzero `x : ZMod (p ^ k)`, the number of solutions `a : ZMod (p ^ k)` to `x * a = 0`
equals `p ^ pVal p k x`. -/
theorem natCard_mul_eq_zero_zmod_prime_pow {p k : ℕ} [Fact p.Prime] {x : ZMod (p ^ k)}
    (hx : x ≠ 0) :
    Nat.card {a : ZMod (p ^ k) | x * a = 0} = p ^ pVal p k x := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, hmul, _, hcop, hsplit⟩ := zmod_prime_pow_divMaxPow hx
  set l := pVal p k x
  have hmem : ∀ a : ZMod (p ^ k), x * a = 0 ↔ p ^ (k - l) ∣ a.val := by
    intro a
    nth_rw 1 [← ZMod.natCast_zmod_val a]
    rw [← ZMod.natCast_zmod_val x, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff, ← hmul, mul_assoc,
      hcop.dvd_mul_left]
    nth_rw 1 [hsplit]
    exact Nat.mul_dvd_mul_iff_left (pow_pos hp.pos l)
  have hpos_l : NeZero (p ^ l) := ⟨(pow_pos hp.pos l).ne'⟩
  let e : {a : ZMod (p ^ k) | x * a = 0} ≃ ZMod (p ^ l) :=
    { toFun := fun a ↦ ((a.1.val / p ^ (k - l) : ℕ) : ZMod (p ^ l))
      invFun := fun c ↦ ⟨((c.val * p ^ (k - l) : ℕ) : ZMod (p ^ k)), by
        rw [Set.mem_ofPred_eq, hmem]
        have hlt_prod : c.val * p ^ (k - l) < p ^ k :=
          (Nat.mul_lt_mul_of_pos_right c.val_lt (pow_pos hp.pos (k - l))).trans_eq hsplit.symm
        rw [ZMod.val_natCast_of_lt hlt_prod]; exact dvd_mul_left _ _⟩
      left_inv := fun a ↦ by
        apply Subtype.ext; dsimp only
        have hdvd : p ^ (k - l) ∣ a.1.val := (hmem a.1).mp a.2
        have hdiv_lt : a.1.val / p ^ (k - l) < p ^ l :=
          Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hsplit]; exact a.1.val_lt)
        rw [ZMod.val_natCast_of_lt hdiv_lt, Nat.div_mul_cancel hdvd, ZMod.natCast_zmod_val]
      right_inv := fun c ↦ by
        dsimp only
        have hlt_prod : c.val * p ^ (k - l) < p ^ k :=
          (Nat.mul_lt_mul_of_pos_right c.val_lt (pow_pos hp.pos (k - l))).trans_eq hsplit.symm
        rw [ZMod.val_natCast_of_lt hlt_prod, Nat.mul_div_cancel _ (pow_pos hp.pos (k - l)),
          ZMod.natCast_zmod_val] }
  rw [Nat.card_congr e, Nat.card_zmod]

private theorem zmodCast_eq_zero_of_mul_eq_zero {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {x y : ZMod (p ^ k)} (hx : x ≠ 0) (hxy : x * y = 0) :
    ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p) y = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, hmul, _, hcop, hsplit⟩ := zmod_prime_pow_divMaxPow hx
  have hdvd_prod : p ^ k ∣ x.val * y.val := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      hxy]
  rw [← hmul, mul_assoc, hcop.dvd_mul_left] at hdvd_prod
  nth_rw 1 [hsplit] at hdvd_prod
  rw [Nat.mul_dvd_mul_iff_left (pow_pos hp.pos (pVal p k x))] at hdvd_prod
  rw [← ZMod.natCast_zmod_val y, map_natCast, ZMod.natCast_eq_zero_iff]
  exact (dvd_pow_self p (by omega)).trans hdvd_prod

private theorem multiset_count_sum_replicate {α : Type*} [DecidableEq α] {ι : Type*}
    (s : Finset ι) (m : ι → ℕ) (lam : ι → α) (a : α) :
    (∑ i ∈ s, Multiset.replicate (m i) (lam i)).count a =
      ∑ i ∈ s, if a = lam i then m i else 0 := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.sum_cons, Multiset.count_add, Multiset.count_replicate, ih, Finset.sum_cons]
    simp only [eq_comm]

private theorem det_map_eq_prod_blocks_of_blockTriangular {n g : ℕ} {R S : Type*}
    [CommRing R] [CommRing S] (φ : R →+* S) (b : Fin n → Fin g) (M : Matrix (Fin n) (Fin n) R)
    (hBT : Matrix.BlockTriangular (M.map φ) b) :
    φ M.det = ∏ t : Fin g, φ (M.toSquareBlock b t).det := by
  rw [φ.map_det M, RingHom.mapMatrix_apply, Matrix.BlockTriangular.det_fintype hBT]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hb : (M.map φ).toSquareBlock b t = (M.toSquareBlock b t).map φ := by ext i j; rfl
  rw [hb, ← RingHom.mapMatrix_apply, ← φ.map_det]

private theorem isUnit_det_iff_blocks_of_comm_diagonal {n p k g : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (b : Fin n → Fin g) {d : Fin n → ZMod (p ^ k)}
    (hbd_ne : ∀ a b', b a ≠ b b' → d a ≠ d b')
    {M : Matrix (Fin n) (Fin n) (ZMod (p ^ k))}
    (hcomm : ∀ i j, (d i - d j) * M i j = 0) :
    IsUnit M.det ↔ ∀ t : Fin g, IsUnit (M.toSquareBlock b t).det := by
  let φ : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (Nat.ne_of_gt hk)) (ZMod p)
  have hBT : Matrix.BlockTriangular (M.map φ) b := fun i j hij ↦ by
    simp only [Matrix.map_apply]
    exact zmodCast_eq_zero_of_mul_eq_zero hk (sub_ne_zero.mpr (hbd_ne i j hij.ne')) (hcomm i j)
  have hdet_eq : φ M.det = ∏ t : Fin g, φ (M.toSquareBlock b t).det :=
    det_map_eq_prod_blocks_of_blockTriangular φ b M hBT
  rw [ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k hk M.det]
  change φ M.det ≠ 0 ↔ _
  rw [hdet_eq, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ, true_implies]
  refine forall_congr' fun t ↦ ?_
  exact (ZMod.isUnit_prime_pow_iff_castHom_ne_zero p k hk (M.toSquareBlock b t).det).symm

private theorem prod_offDiag_univ_eq_prod_Iio {g : ℕ} (F : Fin g → Fin g → ℕ) :
    (∏ ij ∈ (Finset.univ : Finset (Fin g)).offDiag, F ij.1 ij.2) =
      ∏ j : Fin g, ∏ i ∈ Finset.Iio j, F i j * F j i := by
  let OffFin := {ij : Fin g × Fin g // ij.1 ≠ ij.2}
  let LtFin := {ij : Fin g × Fin g // ij.1 < ij.2}
  let GtFin := {ij : Fin g × Fin g // ij.2 < ij.1}
  let e_off : OffFin ≃ (Finset.univ : Finset (Fin g)).offDiag :=
    { toFun := fun ⟨ij, hij⟩ ↦
        ⟨ij, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩
      invFun := fun ⟨ij, hij⟩ ↦ ⟨ij, (Finset.mem_offDiag.mp hij).2.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e_split : OffFin ≃ LtFin ⊕ GtFin :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦
        if hlt : i < j then Sum.inl ⟨(i, j), hlt⟩
        else Sum.inr ⟨(i, j), lt_of_le_of_ne (not_lt.mp hlt) hij.symm⟩
      invFun := fun x ↦ match x with
        | Sum.inl ⟨⟨i, j⟩, hlt⟩ => ⟨(i, j), hlt.ne⟩
        | Sum.inr ⟨⟨i, j⟩, hlt⟩ => ⟨(i, j), hlt.ne'⟩
      left_inv := fun ⟨⟨i, j⟩, hij⟩ ↦ by by_cases hlt : i < j <;> simp [hlt]
      right_inv := fun x ↦ by
        rcases x with ⟨⟨i, j⟩, hlt⟩ | ⟨⟨i, j⟩, hlt⟩ <;> simp [hlt, not_lt.mpr hlt.le] }
  let e_swap : GtFin ≃ LtFin :=
    { toFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨(j, i), h⟩, invFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨(j, i), h⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  let e_iio : (Σ j : Fin g, {i : Fin g // i ∈ Finset.Iio j}) ≃ LtFin :=
    { toFun := fun ⟨j, ⟨i, hi⟩⟩ ↦ ⟨(i, j), Finset.mem_Iio.mp hi⟩
      invFun := fun ⟨⟨i, j⟩, h⟩ ↦ ⟨j, ⟨i, Finset.mem_Iio.mpr h⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← Finset.prod_coe_sort ((Finset.univ : Finset (Fin g)).offDiag)]
  rw [← Fintype.prod_equiv e_off (fun ij : OffFin ↦ F ij.1.1 ij.1.2)
    (fun ij : (Finset.univ : Finset (Fin g)).offDiag ↦ F ij.1.1 ij.1.2) (fun ⟨_, _⟩ ↦ rfl)]
  rw [Fintype.prod_equiv e_split _ (fun x ↦ match x with
    | Sum.inl t => F t.1.1 t.1.2 | Sum.inr t => F t.1.1 t.1.2)
    (by rintro ⟨⟨i, j⟩, hij⟩; by_cases hlt : i < j <;> simp [e_split, hlt])]
  rw [Fintype.prod_sum_type, Fintype.prod_equiv e_swap (fun t : GtFin ↦ F t.1.1 t.1.2)
    (fun t : LtFin ↦ F t.1.2 t.1.1) (fun ⟨_, _⟩ ↦ rfl), ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_equiv e_iio (fun x : Σ j : Fin g, {i : Fin g // i ∈ Finset.Iio j} ↦
    F x.2.1 x.1 * F x.1 x.2.1) (fun t : LtFin ↦ F t.1.1 t.1.2 * F t.1.2 t.1.1)
    (fun ⟨_, ⟨_, _⟩⟩ ↦ rfl), Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Finset.prod_subtype (Finset.Iio j) (fun _ ↦ Iff.rfl) (fun i ↦ F i j * F j i)]

private theorem prod_offDiag_pVal_eq_prod_Iio {p k g : ℕ} [Fact p.Prime]
    (m : Fin g → ℕ) (lam : Fin g → ZMod (p ^ k)) :
    (∏ ij ∈ (Finset.univ : Finset (Fin g)).offDiag,
      p ^ (m ij.1 * m ij.2 * pVal p k (lam ij.1 - lam ij.2))) =
      ∏ j : Fin g, ∏ i ∈ Finset.Iio j, p ^ (2 * m i * m j * pVal p k (lam i - lam j)) := by
  rw [prod_offDiag_univ_eq_prod_Iio (fun i j ↦ p ^ (m i * m j * pVal p k (lam i - lam j)))]
  refine Finset.prod_congr rfl fun j _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_add]; congr 1
  rw [show pVal p k (lam j - lam i) = pVal p k (lam i - lam j) by
    rw [← pVal_neg (lam i - lam j), neg_sub]]
  ring

/-- Centralizer order formula for a diagonal matrix `Matrix.diagonal d` over `ZMod (p ^ k)`
with distinct entries `lam : Fin g → ZMod (p ^ k)` and multiplicities `m : Fin g → ℕ`. -/
theorem card_centralizerGL_diagonal_block {n p k g : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {lam : Fin g → ZMod (p ^ k)} (hlam : Function.Injective lam) (m : Fin g → ℕ)
    {d : Fin n → ZMod (p ^ k)}
    (hd : (Finset.univ.val.map d : Multiset (ZMod (p ^ k))) =
      ∑ i : Fin g, Multiset.replicate (m i) (lam i)) :
    Nat.card (Matrix.centralizerGL (Matrix.diagonal d)) =
      (∏ i : Fin g, Nat.card (GL (Fin (m i)) (ZMod (p ^ k)))) *
        ∏ j : Fin g, ∏ i ∈ Finset.Iio j,
          p ^ (2 * m i * m j * pVal p k (lam i - lam j)) := by
  classical
  have hex : ∀ a : Fin n, ∃ t : Fin g, d a = lam t := by
    intro a
    have hmem : d a ∈ (Finset.univ.val.map d : Multiset (ZMod (p ^ k))) :=
      Multiset.mem_map_of_mem d (Finset.mem_univ a)
    rw [hd] at hmem
    have hcnt : 0 < (∑ i : Fin g, Multiset.replicate (m i) (lam i)).count (d a) :=
      Multiset.count_pos.mpr hmem
    rw [multiset_count_sum_replicate] at hcnt
    by_contra! hno
    exact hcnt.ne' (Finset.sum_eq_zero fun i _ ↦ by simp [hno i])
  let b : Fin n → Fin g := fun a ↦ Classical.choose (hex a)
  have hbd : ∀ a : Fin n, d a = lam (b a) := fun a ↦ Classical.choose_spec (hex a)
  have hbd_eq : ∀ a₁ a₂ : Fin n, b a₁ = b a₂ → d a₁ = d a₂ := fun a₁ a₂ h ↦ by
    rw [hbd a₁, hbd a₂, h]
  have hbd_ne : ∀ a₁ a₂ : Fin n, b a₁ ≠ b a₂ → d a₁ ≠ d a₂ := fun a₁ a₂ h h' ↦
    h (hlam (by rw [← hbd a₁, ← hbd a₂, h']))
  have hcard_t : ∀ t : Fin g, Fintype.card {a : Fin n // b a = t} = m t := by
    intro t
    have hsub : {a : Fin n // b a = t} ≃ {a : Fin n // d a = lam t} :=
      Equiv.subtypeEquivRight fun a ↦ by rw [hbd a, hlam.eq_iff]
    rw [Fintype.card_congr hsub, Fintype.card_subtype]
    have hc := congrArg (Multiset.count (lam t)) hd
    rw [Multiset.count_map, multiset_count_sum_replicate] at hc
    have hfilt : (Finset.univ.val.filter fun a : Fin n ↦ lam t = d a).card =
        (Finset.univ.filter fun a : Fin n ↦ d a = lam t).card := by
      rw [← Finset.card_val]; congr 1; simp only [Finset.filter_val]; congr 1; ext a; exact eq_comm
    have hsum : (∑ i : Fin g, if lam t = lam i then m i else 0) = m t := by
      refine (Finset.sum_eq_single t (fun i _ hit ↦
        ite_eq_right (fun h ↦ hit (hlam h.symm)))
        (fun ht ↦ absurd (Finset.mem_univ t) ht)).trans (by simp)
    rw [hfilt, hsum] at hc; exact hc
  let e_t : ∀ t : Fin g, {a : Fin n // b a = t} ≃ Fin (m t) :=
    fun t ↦ Fintype.equivFinOfCardEq (hcard_t t)
  let OffIdx := {ij : Fin n × Fin n // b ij.1 ≠ b ij.2}
  let Ann := fun ij : OffIdx ↦ {x : ZMod (p ^ k) // (d ij.1.1 - d ij.1.2) * x = 0}
  have hcomm_iff : ∀ M : Matrix (Fin n) (Fin n) (ZMod (p ^ k)),
      M * Matrix.diagonal d = Matrix.diagonal d * M ↔ ∀ i j, (d i - d j) * M i j = 0 := by
    intro M
    refine ⟨fun h i j ↦ ?_, fun h ↦ ?_⟩
    · have hij := congr_fun₂ h i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
      rw [sub_mul, sub_eq_zero, mul_comm (d j)]; exact hij.symm
    · ext i j
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
      have hij := h i j
      rw [sub_mul, sub_eq_zero, mul_comm (d j)] at hij; exact hij.symm
  have hcast_B : ∀ (B : ∀ t : Fin g, GL (Fin (m t)) (ZMod (p ^ k)))
      {t₁ t₂ : Fin g} (ht : t₁ = t₂) {i j : Fin n} (hi₁ : b i = t₁) (hi₂ : b i = t₂)
      (hj₁ : b j = t₁) (hj₂ : b j = t₂),
      (B t₁ : Matrix (Fin (m t₁)) (Fin (m t₁)) (ZMod (p ^ k)))
          (e_t t₁ ⟨i, hi₁⟩) (e_t t₁ ⟨j, hj₁⟩) =
        (B t₂ : Matrix (Fin (m t₂)) (Fin (m t₂)) (ZMod (p ^ k)))
          (e_t t₂ ⟨i, hi₂⟩) (e_t t₂ ⟨j, hj₂⟩) := by
    intro B t₁ t₂ ht i j hi₁ hi₂ hj₁ hj₂; subst ht; rfl
  let e_cent : Matrix.centralizerGL (Matrix.diagonal d) ≃
      (∀ t : Fin g, GL (Fin (m t)) (ZMod (p ^ k))) × (∀ ij : OffIdx, Ann ij) :=
    { toFun := fun P ↦
        (fun t ↦
          let PM : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) := P.1
          have hPcomm := (hcomm_iff PM).mp (Matrix.mem_centralizerGL_iff.mp P.2)
          have hdet_P : IsUnit PM.det := (Matrix.isUnit_iff_isUnit_det _).mp P.1.isUnit
          have hdet_blk : IsUnit (PM.toSquareBlock b t).det :=
            ((isUnit_det_iff_blocks_of_comm_diagonal hk b hbd_ne hPcomm).mp hdet_P) t
          let M_t := Matrix.reindex (e_t t) (e_t t) (PM.toSquareBlock b t)
          have hdet_M_t : IsUnit M_t.det := by
            simpa [M_t, Matrix.det_reindex_self] using hdet_blk
          Matrix.GeneralLinearGroup.mk'' M_t hdet_M_t,
         fun ij ↦ ⟨(P.1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) ij.1.1 ij.1.2,
           ((hcomm_iff (P.1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k)))).mp
             (Matrix.mem_centralizerGL_iff.mp P.2)) ij.1.1 ij.1.2⟩)
      invFun := fun p_pair ↦
        let B := p_pair.1; let c := p_pair.2
        let M : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) := Matrix.of fun i j ↦
          if h : b i = b j then
            (B (b i) : Matrix (Fin (m (b i))) (Fin (m (b i))) (ZMod (p ^ k)))
              (e_t (b i) ⟨i, rfl⟩) (e_t (b i) ⟨j, h.symm⟩)
          else (c ⟨(i, j), h⟩).1
        have hMcomm : ∀ i j, (d i - d j) * M i j = 0 := fun i j ↦ by
          by_cases h : b i = b j
          · rw [hbd_eq i j h, sub_self, zero_mul]
          · simp only [M, Matrix.of_apply, dite_eq_right h]; exact (c ⟨(i, j), h⟩).2
        have hMblk : ∀ t : Fin g, M.toSquareBlock b t = Matrix.reindex (e_t t).symm (e_t t).symm
            (B t : Matrix (Fin (m t)) (Fin (m t)) (ZMod (p ^ k))) := fun t ↦ by
          ext ⟨i, hi⟩ ⟨j, hj⟩
          have hij : b i = b j := hi.trans hj.symm
          simp only [Matrix.toSquareBlock_def, Matrix.of_apply, Matrix.reindex_apply,
            Matrix.submatrix_apply, Equiv.symm_symm, M, dite_eq_left hij]
          exact hcast_B B hi rfl hi hij.symm hj
        have hMdet : IsUnit M.det := by
          rw [isUnit_det_iff_blocks_of_comm_diagonal hk b hbd_ne hMcomm]
          intro t; rw [hMblk t, Matrix.det_reindex_self]
          exact (Matrix.isUnit_iff_isUnit_det _).mp (B t).isUnit
        ⟨Matrix.GeneralLinearGroup.mk'' M hMdet,
          by rw [Matrix.mem_centralizerGL_iff]; exact (hcomm_iff M).mpr hMcomm⟩
      left_inv := fun P ↦ by
        apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext; intro i j
        change (if h : b i = b j then _ else _) =
          (P.1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) i j
        by_cases h : b i = b j
        · rw [dite_eq_left h]
          change (Matrix.reindex (e_t (b i)) (e_t (b i))
            ((P.1 : Matrix (Fin n) (Fin n) (ZMod (p ^ k))).toSquareBlock b (b i)))
            (e_t (b i) ⟨i, rfl⟩) (e_t (b i) ⟨j, h.symm⟩) = _
          simp [Matrix.reindex_apply, Matrix.toSquareBlock_def]
        · rw [dite_eq_right h]
      right_inv := fun ⟨B, c⟩ ↦ by
        apply Prod.ext
        · funext t; apply Matrix.GeneralLinearGroup.ext; intro a a'
          have hi : b ((e_t t).symm a).1 = t := ((e_t t).symm a).2
          have hj : b ((e_t t).symm a').1 = t := ((e_t t).symm a').2
          have hij : b ((e_t t).symm a).1 = b ((e_t t).symm a').1 := hi.trans hj.symm
          change (if h : b ((e_t t).symm a).1 = b ((e_t t).symm a').1 then _ else _) =
            (B t : Matrix (Fin (m t)) (Fin (m t)) (ZMod (p ^ k))) a a'
          rw [dite_eq_left hij, hcast_B B hi rfl hi hij.symm hj]; simp
        · funext ⟨⟨i, j⟩, hij⟩; apply Subtype.ext
          change (if h : b i = b j then _ else _) = (c ⟨(i, j), hij⟩).1
          rw [dite_eq_right hij] }
  rw [Nat.card_congr e_cent, Nat.card_prod, Nat.card_pi, Nat.card_pi]
  congr 1
  have hAnn : ∀ ij : OffIdx,
      Nat.card (Ann ij) = p ^ pVal p k (lam (b ij.1.1) - lam (b ij.1.2)) := fun ij ↦ by
    rw [← hbd ij.1.1, ← hbd ij.1.2]
    exact natCard_mul_eq_zero_zmod_prime_pow (sub_ne_zero.mpr (hbd_ne ij.1.1 ij.1.2 ij.2))
  simp_rw [hAnn]
  let OffBlk := {t : Fin g × Fin g // t.1 ≠ t.2}
  let e_sigma : OffIdx ≃
      Σ t : OffBlk, {a : Fin n // b a = t.1.1} × {a : Fin n // b a = t.1.2} :=
    { toFun := fun ⟨⟨i, j⟩, hij⟩ ↦ ⟨⟨(b i, b j), hij⟩, (⟨i, rfl⟩, ⟨j, rfl⟩)⟩
      invFun := fun ⟨⟨_, ht⟩, (⟨i, hi⟩, ⟨j, hj⟩)⟩ ↦ ⟨(i, j), fun h ↦ ht (by rw [← hi, ← hj, h])⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨⟨t₁, t₂⟩, ht⟩, (⟨i, hi⟩, ⟨j, hj⟩)⟩ ↦ by
        dsimp only at hi hj; subst t₁ t₂; rfl }
  have hprod_off : (∏ ij : OffIdx, p ^ pVal p k (lam (b ij.1.1) - lam (b ij.1.2))) =
      ∏ t : OffBlk, p ^ (m t.1.1 * m t.1.2 * pVal p k (lam t.1.1 - lam t.1.2)) := by
    rw [Fintype.prod_equiv e_sigma _ (fun x ↦
      p ^ pVal p k (lam x.1.1.1 - lam x.1.1.2)) (fun ⟨⟨_, _⟩, _⟩ ↦ rfl), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    dsimp only
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, hcard_t t.1.1, hcard_t t.1.2,
      ← pow_mul, mul_comm (pVal _ _ _)]
  rw [hprod_off]
  let e_off_blk : OffBlk ≃ (Finset.univ : Finset (Fin g)).offDiag :=
    { toFun := fun ⟨ij, hij⟩ ↦
        ⟨ij, Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hij⟩⟩
      invFun := fun ⟨ij, hij⟩ ↦ ⟨ij, (Finset.mem_offDiag.mp hij).2.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.prod_equiv e_off_blk (fun ij : OffBlk ↦
    p ^ (m ij.1.1 * m ij.1.2 * pVal p k (lam ij.1.1 - lam ij.1.2)))
    (fun ij : (Finset.univ : Finset (Fin g)).offDiag ↦
      p ^ (m ij.1.1 * m ij.1.2 * pVal p k (lam ij.1.1 - lam ij.1.2))) (fun ⟨_, _⟩ ↦ rfl)]
  rw [Finset.prod_coe_sort ((Finset.univ : Finset (Fin g)).offDiag)
    (fun ij ↦ p ^ (m ij.1 * m ij.2 * pVal p k (lam ij.1 - lam ij.2)))]
  exact prod_offDiag_pVal_eq_prod_Iio m lam

/-- Centralizer order formula for a diagonal matrix with pairwise distinct diagonal entries
`d : Fin n → ZMod (p ^ k)`. -/
theorem card_centralizerGL_diagonal_distinct {n p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {d : Fin n → ZMod (p ^ k)} (hd : Function.Injective d) :
    Nat.card (Matrix.centralizerGL (Matrix.diagonal d)) =
      (Nat.totient (p ^ k)) ^ n *
        ∏ j : Fin n, ∏ i ∈ Finset.Iio j, p ^ (2 * pVal p k (d i - d j)) := by
  have hd_eq : (Finset.univ.val.map d : Multiset (ZMod (p ^ k))) =
      ∑ i : Fin n, Multiset.replicate 1 (d i) := by
    ext a
    rw [Multiset.count_map, multiset_count_sum_replicate, ← Finset.filter_val, Finset.card_val,
      Finset.card_filter]
  rw [card_centralizerGL_diagonal_block hk hd (fun _ ↦ 1) hd_eq]
  have hGL1 : Nat.card (GL (Fin 1) (ZMod (p ^ k))) = Nat.totient (p ^ k) := by
    rw [card_GL_fin_zmod_prime_pow 1 p k hk]
    simp only [one_pow, one_mul, Finset.Icc_self, Finset.prod_singleton, Nat.sub_self, pow_zero,
      pow_one]
    rw [Nat.totient_prime_pow Fact.out hk, mul_comm]
  simp only [hGL1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_one]

/-- Centralizer order of a symmetric tuple `s : Sym (ZMod (p ^ k)) n` expressed directly in terms
of the distinct entries `(s : Multiset (ZMod (p ^ k))).toFinset`, their multiplicities, and
pairwise `pVal` differences. -/
theorem card_centralizerGL_diagonal_sym (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (s : Sym (ZMod (p ^ k)) n) :
    diagSymCentralizerCard n p k s =
      (∏ x ∈ (s : Multiset (ZMod (p ^ k))).toFinset,
        Nat.card (GL (Fin ((s : Multiset (ZMod (p ^ k))).count x)) (ZMod (p ^ k)))) *
        ∏ xy ∈ (s : Multiset (ZMod (p ^ k))).toFinset.offDiag,
          p ^ ((s : Multiset (ZMod (p ^ k))).count xy.1 *
            (s : Multiset (ZMod (p ^ k))).count xy.2 * pVal p k (xy.1 - xy.2)) := by
  obtain ⟨d, hd⟩ := exists_fun_of_sym s
  rw [diagSymCentralizerCard_eq hd]
  let S : Finset (ZMod (p ^ k)) := (s : Multiset (ZMod (p ^ k))).toFinset
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let lam : Fin S.card → ZMod (p ^ k) := fun i ↦ (e i).1
  let m : Fin S.card → ℕ := fun i ↦ (s : Multiset (ZMod (p ^ k))).count (lam i)
  have hlam : Function.Injective lam := fun i j hij ↦ e.injective (Subtype.ext hij)
  have hms : (Finset.univ.val.map d : Multiset (ZMod (p ^ k))) =
      ∑ i : Fin S.card, Multiset.replicate (m i) (lam i) := by
    rw [← diagSym_coe d, hd]; ext a; rw [multiset_count_sum_replicate]
    by_cases ha : a ∈ S
    · let i₀ := e.symm ⟨a, ha⟩
      have hi₀ : lam i₀ = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
      refine Eq.trans ?_ (Finset.sum_eq_single i₀ (fun i _ hii ↦
        ite_eq_right (fun h ↦ hii (hlam (hi₀.trans h)).symm))
        (fun h ↦ absurd (Finset.mem_univ i₀) h)).symm
      rw [ite_eq_left hi₀.symm]; simp [m, hi₀]
    · rw [Finset.sum_eq_zero]
      · exact Multiset.count_eq_zero.mpr (by simpa [S, Multiset.mem_toFinset] using ha)
      · exact fun i _ ↦ ite_eq_right (fun h ↦ ha (by rw [h]; exact (e i).2))
  rw [card_centralizerGL_diagonal_block hk hlam m hms]
  congr 1
  · exact Finset.prod_bij (fun i _ ↦ lam i) (fun i _ ↦ (e i).2)
      (fun _ _ _ _ h ↦ hlam h) (fun x hx ↦ ⟨e.symm ⟨x, hx⟩, Finset.mem_univ _,
        congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)⟩) (fun _ _ ↦ rfl)
  · rw [← prod_offDiag_pVal_eq_prod_Iio m lam]
    refine Finset.prod_bij (fun ij _ ↦ (lam ij.1, lam ij.2)) (fun ij hij ↦ ?_)
      (fun _ _ _ _ h ↦ Prod.ext (hlam (congrArg Prod.fst h)) (hlam (congrArg Prod.snd h)))
      (fun xy hxy ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_offDiag] at hij ⊢
      exact ⟨(e ij.1).2, (e ij.2).2, fun h ↦ hij.2.2 (hlam h)⟩
    · rw [Finset.mem_offDiag] at hxy
      refine ⟨(e.symm ⟨xy.1, hxy.1⟩, e.symm ⟨xy.2, hxy.2.1⟩),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, fun h ↦ hxy.2.2 ?_⟩, ?_⟩
      · simpa [e.apply_symm_apply] using congrArg (fun i ↦ (e i).1) h
      · ext <;> exact congrArg Subtype.val (e.apply_symm_apply _)

end PValAndCentralizer

/-! ### 4. Matrix Types, Second Sum, Section 3 Example, and Literal-Definition Witness -/

section MatrixTypes

/-- Equivalence relation of having the same type on diagonal multisets
`s₁, s₂ : Sym (ZMod (p ^ k)) n`: there is a bijection between their underlying distinct entry
finsets preserving both vertex multiplicities and pairwise `pVal` differences. -/
def HasSameType (n p k : ℕ) (s₁ s₂ : Sym (ZMod (p ^ k)) n) : Prop :=
  Nonempty
    { e : (s₁ : Multiset (ZMod (p ^ k))).toFinset ≃
        (s₂ : Multiset (ZMod (p ^ k))).toFinset //
      (∀ x, (s₂ : Multiset (ZMod (p ^ k))).count (e x).1 =
        (s₁ : Multiset (ZMod (p ^ k))).count x.1) ∧
      (∀ x y, x ≠ y → pVal p k ((e x).1 - (e y).1) = pVal p k (x.1 - y.1)) }

/-- Definitional unfolding of `HasSameType`. -/
theorem hasSameType_def (n p k : ℕ) (s₁ s₂ : Sym (ZMod (p ^ k)) n) :
    HasSameType n p k s₁ s₂ ↔
      Nonempty
        { e : (s₁ : Multiset (ZMod (p ^ k))).toFinset ≃
            (s₂ : Multiset (ZMod (p ^ k))).toFinset //
          (∀ x, (s₂ : Multiset (ZMod (p ^ k))).count (e x).1 =
            (s₁ : Multiset (ZMod (p ^ k))).count x.1) ∧
          (∀ x y, x ≠ y → pVal p k ((e x).1 - (e y).1) = pVal p k (x.1 - y.1)) } := Iff.rfl

/-- Existential characterization of `HasSameType`. -/
theorem hasSameType_iff {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n} :
    HasSameType n p k s₁ s₂ ↔
      ∃ e : (s₁ : Multiset (ZMod (p ^ k))).toFinset ≃
          (s₂ : Multiset (ZMod (p ^ k))).toFinset,
        (∀ x, (s₂ : Multiset (ZMod (p ^ k))).count (e x).1 =
          (s₁ : Multiset (ZMod (p ^ k))).count x.1) ∧
        (∀ x y, x ≠ y → pVal p k ((e x).1 - (e y).1) = pVal p k (x.1 - y.1)) :=
  ⟨fun ⟨e, h⟩ ↦ ⟨e, h⟩, fun ⟨e, h⟩ ↦ ⟨e, h⟩⟩

/-- Reflexivity of `HasSameType`. -/
theorem hasSameType_refl (n p k : ℕ) (s : Sym (ZMod (p ^ k)) n) :
    HasSameType n p k s s := ⟨⟨Equiv.refl _, fun _ ↦ rfl, fun _ _ _ ↦ rfl⟩⟩

/-- Symmetry of `HasSameType`. -/
theorem hasSameType_symm {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n}
    (h : HasSameType n p k s₁ s₂) : HasSameType n p k s₂ s₁ := by
  obtain ⟨e, hcnt, hval⟩ := hasSameType_iff.mp h
  refine hasSameType_iff.mpr ⟨e.symm, fun x ↦ by simpa using (hcnt (e.symm x)).symm,
    fun x y hxy ↦ ?_⟩
  simpa using (hval (e.symm x) (e.symm y) (fun heq ↦ hxy (e.symm.injective heq))).symm

/-- Transitivity of `HasSameType`. -/
theorem hasSameType_trans {n p k : ℕ} {s₁ s₂ s₃ : Sym (ZMod (p ^ k)) n}
    (h₁₂ : HasSameType n p k s₁ s₂) (h₂₃ : HasSameType n p k s₂ s₃) :
    HasSameType n p k s₁ s₃ := by
  obtain ⟨e₁, hcnt₁, hval₁⟩ := hasSameType_iff.mp h₁₂
  obtain ⟨e₂, hcnt₂, hval₂⟩ := hasSameType_iff.mp h₂₃
  refine hasSameType_iff.mpr ⟨e₁.trans e₂, fun x ↦ by rw [Equiv.trans_apply, hcnt₂, hcnt₁],
    fun x y hxy ↦ ?_⟩
  rw [Equiv.trans_apply, Equiv.trans_apply, hval₂ (e₁ x) (e₁ y) (fun h ↦ hxy (e₁.injective h)),
    hval₁ x y hxy]

/-- Setoid on `Sym (ZMod (p ^ k)) n` induced by `HasSameType n p k`. -/
def sameTypeSetoid (n p k : ℕ) : Setoid (Sym (ZMod (p ^ k)) n) where
  r := HasSameType n p k
  iseqv := ⟨hasSameType_refl n p k, hasSameType_symm, hasSameType_trans⟩

/-- Definitional unfolding of `sameTypeSetoid`. -/
theorem sameTypeSetoid_def (n p k : ℕ) :
    sameTypeSetoid n p k =
      ⟨HasSameType n p k, ⟨hasSameType_refl n p k, hasSameType_symm, hasSameType_trans⟩⟩ := rfl

/-- Characterization of equivalence in `sameTypeSetoid n p k`. -/
@[simp, grind =]
theorem sameTypeSetoid_r {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n} :
    (sameTypeSetoid n p k).r s₁ s₂ ↔ HasSameType n p k s₁ s₂ := Iff.rfl

/-- The type of diagonal matrix types in `M_n(ZMod (p ^ k))`. -/
def MatrixType (n p k : ℕ) : Type := Quotient (sameTypeSetoid n p k)

noncomputable instance instDecidableEqMatrixType (n p k : ℕ) :
    DecidableEq (MatrixType n p k) := Classical.decEq _

noncomputable instance instFintypeMatrixType (n p k : ℕ) [NeZero (p ^ k)] :
    Fintype (MatrixType n p k) := by
  have : DecidableRel (sameTypeSetoid n p k).r := Classical.decRel _
  exact Quotient.fintype (sameTypeSetoid n p k)

/-- Quotient projection sending a diagonal multiset `s : Sym (ZMod (p ^ k)) n` to its
`MatrixType n p k`. -/
def typeOfSym {n p k : ℕ} (s : Sym (ZMod (p ^ k)) n) : MatrixType n p k :=
  Quotient.mk (sameTypeSetoid n p k) s

/-- Definitional unfolding of `typeOfSym`. -/
theorem typeOfSym_def {n p k : ℕ} (s : Sym (ZMod (p ^ k)) n) :
    typeOfSym s = Quotient.mk (sameTypeSetoid n p k) s := rfl

/-- Two diagonal multisets have the same `typeOfSym` if and only if `HasSameType`. -/
@[simp, grind =]
theorem typeOfSym_eq_iff {n p k : ℕ} {s₁ s₂ : Sym (ZMod (p ^ k)) n} :
    typeOfSym s₁ = typeOfSym s₂ ↔ HasSameType n p k s₁ s₂ := Quotient.eq

/-- `typeOfSym` is surjective onto `MatrixType n p k`. -/
theorem typeOfSym_surjective (n p k : ℕ) :
    Function.Surjective (typeOfSym (n := n) (p := p) (k := k)) := Quotient.mk_surjective

/-- Every `T : MatrixType n p k` is represented by some `s : Sym (ZMod (p ^ k)) n`. -/
theorem exists_sym_of_matrixType {n p k : ℕ} (T : MatrixType n p k) :
    ∃ s : Sym (ZMod (p ^ k)) n, typeOfSym s = T := typeOfSym_surjective n p k T

/-- If `HasSameType n p k s₁ s₂`, then
`diagSymCentralizerCard n p k s₁ = diagSymCentralizerCard n p k s₂`. -/
theorem card_centralizerGL_eq_of_hasSameType {n p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {s₁ s₂ : Sym (ZMod (p ^ k)) n} (h : HasSameType n p k s₁ s₂) :
    diagSymCentralizerCard n p k s₁ = diagSymCentralizerCard n p k s₂ := by
  rw [card_centralizerGL_diagonal_sym n p k hk s₁, card_centralizerGL_diagonal_sym n p k hk s₂]
  obtain ⟨e, hcnt, hval⟩ := hasSameType_iff.mp h
  congr 1
  · exact Finset.prod_bij (fun x hx ↦ (e ⟨x, hx⟩).1) (fun x hx ↦ (e ⟨x, hx⟩).2)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val (e.injective (Subtype.ext heq)))
      (fun y hy ↦ ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2,
        congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩)
      (fun x hx ↦ by rw [hcnt ⟨x, hx⟩])
  · refine Finset.prod_bij
      (fun xy hxy ↦ ((e ⟨xy.1, (Finset.mem_offDiag.mp hxy).1⟩).1,
        (e ⟨xy.2, (Finset.mem_offDiag.mp hxy).2.1⟩).1))
      (fun xy hxy ↦ Finset.mem_offDiag.mpr ⟨(e _).2, (e _).2, fun heq ↦
        (Finset.mem_offDiag.mp hxy).2.2 (congrArg Subtype.val (e.injective (Subtype.ext heq)))⟩)
      (fun _ _ _ _ heq ↦ Prod.ext
        (congrArg Subtype.val (e.injective (Subtype.ext (congrArg Prod.fst heq))))
        (congrArg Subtype.val (e.injective (Subtype.ext (congrArg Prod.snd heq)))))
      (fun uv huv ↦ by
        rw [Finset.mem_offDiag] at huv
        refine ⟨((e.symm ⟨uv.1, huv.1⟩).1, (e.symm ⟨uv.2, huv.2.1⟩).1),
          Finset.mem_offDiag.mpr ⟨(e.symm _).2, (e.symm _).2, fun heq ↦ huv.2.2
            (congrArg Subtype.val (e.symm.injective (Subtype.ext heq)))⟩,
          Prod.ext (congrArg Subtype.val (e.apply_symm_apply ⟨uv.1, huv.1⟩))
            (congrArg Subtype.val (e.apply_symm_apply ⟨uv.2, huv.2.1⟩))⟩)
      (fun xy hxy ↦ by
        have h1 := (Finset.mem_offDiag.mp hxy).1; have h2 := (Finset.mem_offDiag.mp hxy).2.1
        have hne : (⟨xy.1, h1⟩ : (s₁ : Multiset (ZMod (p ^ k))).toFinset) ≠ ⟨xy.2, h2⟩ :=
          fun h ↦ (Finset.mem_offDiag.mp hxy).2.2 (congrArg Subtype.val h)
        rw [hcnt ⟨xy.1, h1⟩, hcnt ⟨xy.2, h2⟩, hval ⟨xy.1, h1⟩ ⟨xy.2, h2⟩ hne])

/-- The common centralizer cardinality `c(T)` of all diagonal matrices of type `T`. -/
noncomputable def typeCentralizerCard (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (T : MatrixType n p k) : ℕ :=
  Quotient.lift (diagSymCentralizerCard n p k)
    (fun _ _ h ↦ card_centralizerGL_eq_of_hasSameType hk h) T

/-- Definitional unfolding of `typeCentralizerCard`. -/
theorem typeCentralizerCard_def (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (T : MatrixType n p k) :
    typeCentralizerCard n p k hk T =
      Quotient.lift (diagSymCentralizerCard n p k)
        (fun _ _ h ↦ card_centralizerGL_eq_of_hasSameType hk h) T := rfl

/-- Evaluation of `typeCentralizerCard` on `typeOfSym s`. -/
@[simp, grind =]
theorem typeCentralizerCard_typeOfSym (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (s : Sym (ZMod (p ^ k)) n) :
    typeCentralizerCard n p k hk (typeOfSym s) = diagSymCentralizerCard n p k s := rfl

/-- `typeCentralizerCard n p k hk T` divides `Nat.card (GL (Fin n) (ZMod (p ^ k)))`. -/
theorem typeCentralizerCard_dvd_GL (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (T : MatrixType n p k) :
    typeCentralizerCard n p k hk T ∣ Nat.card (GL (Fin n) (ZMod (p ^ k))) :=
  Quotient.inductionOn T fun s ↦ diagSymCentralizerCard_dvd_GL n p k s

/-- Positivity of `typeCentralizerCard n p k hk T`. -/
theorem typeCentralizerCard_pos (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (T : MatrixType n p k) : 0 < typeCentralizerCard n p k hk T :=
  Quotient.inductionOn T fun s ↦ diagSymCentralizerCard_pos n p k s

/-- The similarity-class cardinality `s(T) = |GL_n(ZMod (p ^ k))| / c(T)` of type `T`. -/
noncomputable def typeSimilarityCard (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (T : MatrixType n p k) : ℕ :=
  Nat.card (GL (Fin n) (ZMod (p ^ k))) / typeCentralizerCard n p k hk T

/-- Definitional unfolding of `typeSimilarityCard`. -/
theorem typeSimilarityCard_def (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (T : MatrixType n p k) :
    typeSimilarityCard n p k hk T =
      Nat.card (GL (Fin n) (ZMod (p ^ k))) / typeCentralizerCard n p k hk T := rfl

/-- Evaluation of `typeSimilarityCard` on `typeOfSym s`. -/
@[simp, grind =]
theorem typeSimilarityCard_typeOfSym (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    (s : Sym (ZMod (p ^ k)) n) :
    typeSimilarityCard n p k hk (typeOfSym s) =
      Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s := rfl

/-- The number `t(T)` of diagonal similarity classes (`Sym (ZMod (p ^ k)) n`) of type `T`. -/
noncomputable def typeClassCount (n p k : ℕ) [NeZero (p ^ k)] (T : MatrixType n p k) : ℕ :=
  (Finset.univ.filter fun s : Sym (ZMod (p ^ k)) n ↦ typeOfSym s = T).card

/-- Definitional unfolding of `typeClassCount`. -/
theorem typeClassCount_def (n p k : ℕ) [NeZero (p ^ k)] (T : MatrixType n p k) :
    typeClassCount n p k T =
      (Finset.univ.filter fun s : Sym (ZMod (p ^ k)) n ↦ typeOfSym s = T).card := rfl

/-- The sum of `typeClassCount n p k T` over all types `T` equals
`Fintype.card (Sym (ZMod (p ^ k)) n)`. -/
theorem sum_typeClassCount_eq_card_sym (n p k : ℕ) [NeZero (p ^ k)] :
    ∑ T : MatrixType n p k, typeClassCount n p k T = Fintype.card (Sym (ZMod (p ^ k)) n) := by
  have h := Finset.sum_fiberwise (Finset.univ : Finset (Sym (ZMod (p ^ k)) n))
    (typeOfSym (n := n) (p := p) (k := k)) (fun _ ↦ (1 : ℕ))
  simpa [typeClassCount_def] using h

/-- Second enumeration identity: `|(diagMatFinset n (ZMod (p ^ k)))|` equals
`∑ T : MatrixType n p k, typeClassCount n p k T * typeSimilarityCard n p k hk T`. -/
theorem card_diagMatFinset_eq_sum_matrixType (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (diagMatFinset n (ZMod (p ^ k))).card =
      ∑ T : MatrixType n p k, typeClassCount n p k T * typeSimilarityCard n p k hk T := by
  rw [card_diagMatFinset_eq_sum_sym_div n p k hk]
  have hfib := Finset.sum_fiberwise (Finset.univ : Finset (Sym (ZMod (p ^ k)) n))
    (typeOfSym (n := n) (p := p) (k := k)) (fun s ↦ typeSimilarityCard n p k hk (typeOfSym s))
  simp only [typeSimilarityCard_typeOfSym] at hfib
  rw [← hfib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hcon : ∑ s ∈ Finset.univ.filter (fun s : Sym (ZMod (p ^ k)) n ↦ typeOfSym s = T),
      Nat.card (GL (Fin n) (ZMod (p ^ k))) / diagSymCentralizerCard n p k s =
      ∑ _ ∈ Finset.univ.filter (fun s : Sym (ZMod (p ^ k)) n ↦ typeOfSym s = T),
        typeSimilarityCard n p k hk T :=
    Finset.sum_congr rfl fun s hs ↦ by
      rw [← typeSimilarityCard_typeOfSym n p k hk s, (Finset.mem_filter.mp hs).2]
  rw [hcon, Finset.sum_const, smul_eq_mul, typeClassCount_def]

/-- Second enumeration identity in explicit quotient form: `|(diagMatFinset n (ZMod (p ^ k)))|`
equals
`∑ T, typeClassCount n p k T * (|GL_n(ZMod (p ^ k))| / typeCentralizerCard n p k hk T)`. -/
theorem card_diagMatFinset_eq_sum_matrixType_div (n p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    (diagMatFinset n (ZMod (p ^ k))).card =
      ∑ T : MatrixType n p k,
        typeClassCount n p k T *
          (Nat.card (GL (Fin n) (ZMod (p ^ k))) / typeCentralizerCard n p k hk T) :=
  card_diagMatFinset_eq_sum_matrixType n p k hk

private theorem pVal_two_three_cases :
    pVal 2 3 (2 : ZMod 8) = 1 ∧ pVal 2 3 (6 : ZMod 8) = 1 ∧ pVal 2 3 (4 : ZMod 8) = 2 := by
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : pVal 2 3 (2 : ZMod 8) = 1 := by
    rw [pVal_def, ite_eq_right (by decide)]
    change padicValNat 2 2 = 1; rw [Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  have h6 : pVal 2 3 (6 : ZMod 8) = 1 := by
    rw [show (6 : ZMod 8) = -(2 : ZMod 8) by decide, pVal_neg, h2]
  have h4 : pVal 2 3 (4 : ZMod 8) = 2 := by
    rw [pVal_def, ite_eq_right (by decide)]
    change padicValNat 2 4 = 2
    rw [Nat.padicValNat_def, show (4 : ℕ) = 2 ^ 2 from rfl, Nat.multiplicity_prime_pow]
  exact ⟨h2, h6, h4⟩

/-- Concrete type-comparison witness in `M₃(ZMod 8)`: among `d₁ = ![1, 2, 3]`, `d₂ = ![1, 1, 5]`,
`d₃ = ![1, 1, 3]`, and `d₄ = ![7, 5, 7]`, `d₁` and `d₂` have distinct types, `d₂` and `d₃` have
distinct types, and `d₃` and `d₄` have the same type. -/
theorem sectionThree_type_example :
    let d₁ : Fin 3 → ZMod 8 := ![1, 2, 3]
    let d₂ : Fin 3 → ZMod 8 := ![1, 1, 5]
    let d₃ : Fin 3 → ZMod 8 := ![1, 1, 3]
    let d₄ : Fin 3 → ZMod 8 := ![7, 5, 7]
    ¬ HasSameType 3 2 3 (diagSym d₁) (diagSym d₂) ∧
      ¬ HasSameType 3 2 3 (diagSym d₂) (diagSym d₃) ∧
      HasSameType 3 2 3 (diagSym d₃) (diagSym d₄) := by
  intro d₁ d₂ d₃ d₄
  obtain ⟨hp2, hp6, hp4⟩ := pVal_two_three_cases
  have hS3 : (diagSym d₃ : Multiset (ZMod 8)).toFinset = ({1, 3} : Finset (ZMod 8)) := by
    rw [diagSym_coe]; decide
  have hS4 : (diagSym d₄ : Multiset (ZMod 8)).toFinset = ({7, 5} : Finset (ZMod 8)) := by
    rw [diagSym_coe]; decide
  have hmem3 : ∀ x : (diagSym d₃ : Multiset (ZMod 8)).toFinset, x.1 = 1 ∨ x.1 = 3 := by
    intro x; set u := x.1
    have hu : u ∈ (diagSym d₃ : Multiset (ZMod 8)).toFinset := x.2
    rw [hS3] at hu; simpa [Finset.mem_insert, Finset.mem_singleton] using hu
  have hmem4 : ∀ y : (diagSym d₄ : Multiset (ZMod 8)).toFinset, y.1 = 7 ∨ y.1 = 5 := by
    intro y; set v := y.1
    have hv : v ∈ (diagSym d₄ : Multiset (ZMod 8)).toFinset := y.2
    rw [hS4] at hv; simpa [Finset.mem_insert, Finset.mem_singleton] using hv
  have h12 : ¬ HasSameType 3 2 3 (diagSym d₁) (diagSym d₂) := by
    intro h; obtain ⟨e, _, _⟩ := hasSameType_iff.mp h
    have hcard := Fintype.card_congr e
    rw [Fintype.card_coe, Fintype.card_coe] at hcard; simp only [diagSym_coe] at hcard
    have hc1 : (Finset.univ.val.map d₁).toFinset.card = 3 := by decide
    have hc2 : (Finset.univ.val.map d₂).toFinset.card = 2 := by decide
    omega
  have h23 : ¬ HasSameType 3 2 3 (diagSym d₂) (diagSym d₃) := by
    intro h; obtain ⟨e, _, hval⟩ := hasSameType_iff.mp h
    have h1_mem : (1 : ZMod 8) ∈ (diagSym d₂ : Multiset (ZMod 8)).toFinset := by
      rw [diagSym_coe]; decide
    have h5_mem : (5 : ZMod 8) ∈ (diagSym d₂ : Multiset (ZMod 8)).toFinset := by
      rw [diagSym_coe]; decide
    have h15_ne : (⟨1, h1_mem⟩ : (diagSym d₂ : Multiset (ZMod 8)).toFinset) ≠ ⟨5, h5_mem⟩ :=
      fun h' ↦ by have hv : (1 : ZMod 8) = 5 := congrArg Subtype.val h'; exact absurd hv (by decide)
    have hv := hval ⟨1, h1_mem⟩ ⟨5, h5_mem⟩ h15_ne
    have hne' : (e ⟨1, h1_mem⟩).1 ≠ (e ⟨5, h5_mem⟩).1 :=
      fun h' ↦ h15_ne (e.injective (Subtype.ext h'))
    have hlhs : pVal 2 3 ((e ⟨1, h1_mem⟩).1 - (e ⟨5, h5_mem⟩).1) = 1 := by
      rcases hmem3 (e ⟨1, h1_mem⟩) with h1 | h1 <;> rcases hmem3 (e ⟨5, h5_mem⟩) with h5 | h5
      · exact absurd (h1.trans h5.symm) hne'
      · rw [h1, h5, show (1 : ZMod 8) - 3 = 6 by decide, hp6]
      · rw [h1, h5, show (3 : ZMod 8) - 1 = 2 by decide, hp2]
      · exact absurd (h1.trans h5.symm) hne'
    have hrhs : pVal 2 3 ((1 : ZMod 8) - 5) = 2 := by
      rw [show (1 : ZMod 8) - 5 = 4 by decide, hp4]
    change pVal 2 3 ((e ⟨1, h1_mem⟩).1 - (e ⟨5, h5_mem⟩).1) = pVal 2 3 ((1 : ZMod 8) - 5) at hv
    omega
  have h34 : HasSameType 3 2 3 (diagSym d₃) (diagSym d₄) := by
    have h31 : (3 : ZMod 8) ≠ 1 := by decide
    have h57 : (5 : ZMod 8) ≠ 7 := by decide
    let swap13 : ZMod 8 → ZMod 8 := fun x ↦ if x = 1 then 7 else 5
    let swap75 : ZMod 8 → ZMod 8 := fun y ↦ if y = 7 then 1 else 3
    let e : (diagSym d₃ : Multiset (ZMod 8)).toFinset ≃
        (diagSym d₄ : Multiset (ZMod 8)).toFinset :=
      { toFun := fun x ↦ ⟨swap13 x.1, by
          rw [hS4]; rcases hmem3 x with h | h <;> simp [swap13, h, h31]⟩
        invFun := fun y ↦ ⟨swap75 y.1, by
          rw [hS3]; rcases hmem4 y with h | h <;> simp [swap75, h, h57]⟩
        left_inv := fun x ↦ Subtype.ext (by
          rcases hmem3 x with h | h <;> simp [swap13, swap75, h, h31, h57])
        right_inv := fun y ↦ Subtype.ext (by
          rcases hmem4 y with h | h <;> simp [swap13, swap75, h, h31, h57]) }
    refine hasSameType_iff.mpr ⟨e, fun x ↦ ?_, fun x y hxy ↦ ?_⟩
    · rcases hmem3 x with hx1 | hx3
      · have he : (e x).1 = 7 := by change swap13 x.1 = 7; simp [swap13, hx1]
        rw [hx1, he, diagSym_coe, diagSym_coe]; decide
      · have he : (e x).1 = 5 := by change swap13 x.1 = 5; simp [swap13, hx3, h31]
        rw [hx3, he, diagSym_coe, diagSym_coe]; decide
    · rcases hmem3 x with hx1 | hx3 <;> rcases hmem3 y with hy1 | hy3
      · exact absurd (Subtype.ext (hx1.trans hy1.symm)) hxy
      · have he1 : (e x).1 = 7 := by change swap13 x.1 = 7; simp [swap13, hx1]
        have he2 : (e y).1 = 5 := by change swap13 y.1 = 5; simp [swap13, hy3, h31]
        rw [hx1, hy3, he1, he2, show (7 : ZMod 8) - 5 = 2 by decide,
          show (1 : ZMod 8) - 3 = 6 by decide, hp2, hp6]
      · have he1 : (e x).1 = 5 := by change swap13 x.1 = 5; simp [swap13, hx3, h31]
        have he2 : (e y).1 = 7 := by change swap13 y.1 = 7; simp [swap13, hy1]
        rw [hx3, hy1, he1, he2, show (5 : ZMod 8) - 7 = 6 by decide,
          show (3 : ZMod 8) - 1 = 2 by decide, hp6, hp2]
      · exact absurd (Subtype.ext (hx3.trans hy3.symm)) hxy
  exact ⟨h12, h23, h34⟩

/-- Literal version of the source's same-type condition, requiring only equality of the
unordered multiplicity multisets and a valuation-preserving permutation `σ : Equiv.Perm (Fin g)`,
without requiring `m₂ (σ i) = m₁ i`. -/
def SameTypeLiteral (p k g : ℕ) (lam₁ lam₂ : Fin g → ZMod (p ^ k))
    (m₁ m₂ : Fin g → ℕ) : Prop :=
  (Finset.univ.val.map m₁ : Multiset ℕ) = Finset.univ.val.map m₂ ∧
    ∃ σ : Equiv.Perm (Fin g),
      ∀ i j, i ≠ j → pVal p k (lam₁ i - lam₁ j) = pVal p k (lam₂ (σ i) - lam₂ (σ j))

/-- Definitional unfolding of `SameTypeLiteral`. -/
theorem sameTypeLiteral_def (p k g : ℕ) (lam₁ lam₂ : Fin g → ZMod (p ^ k))
    (m₁ m₂ : Fin g → ℕ) :
    SameTypeLiteral p k g lam₁ lam₂ m₁ m₂ ↔
      (Finset.univ.val.map m₁ : Multiset ℕ) = Finset.univ.val.map m₂ ∧
        ∃ σ : Equiv.Perm (Fin g),
          ∀ i j, i ≠ j → pVal p k (lam₁ i - lam₁ j) = pVal p k (lam₂ (σ i) - lam₂ (σ j)) :=
  Iff.rfl

private theorem pVal_three_two_cases :
    pVal 3 2 (3 : ZMod 9) = 1 ∧ pVal 3 2 (6 : ZMod 9) = 1 ∧
      pVal 3 2 (1 : ZMod 9) = 0 ∧ pVal 3 2 (8 : ZMod 9) = 0 ∧
      pVal 3 2 (2 : ZMod 9) = 0 ∧ pVal 3 2 (7 : ZMod 9) = 0 ∧
      pVal 3 2 (4 : ZMod 9) = 0 ∧ pVal 3 2 (5 : ZMod 9) = 0 := by
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpv3 : pVal 3 2 (3 : ZMod 9) = 1 := by
    rw [pVal_def, ite_eq_right (by decide)]
    change padicValNat 3 3 = 1; rw [Nat.padicValNat_def, Nat.Prime.multiplicity_self]
  have hpv6 : pVal 3 2 (6 : ZMod 9) = 1 := by
    rw [show (6 : ZMod 9) = -(3 : ZMod 9) by decide, pVal_neg, hpv3]
  have mk0 : ∀ n : ℕ, (n : ZMod 9) ≠ 0 → ¬ 3 ∣ n → n < 9 → pVal 3 2 (n : ZMod 9) = 0 := by
    intro n hn hnd hlt
    rw [pVal_def, ite_eq_right hn, ZMod.val_natCast_of_lt hlt, Nat.padicValNat_def,
      Nat.multiplicity_eq_zero_iff]
    exact Or.inr (Or.inr hnd)
  exact ⟨hpv3, hpv6, mk0 1 (by decide) (by decide) (by omega),
    mk0 8 (by decide) (by decide) (by omega), mk0 2 (by decide) (by decide) (by omega),
    mk0 7 (by decide) (by decide) (by omega), mk0 4 (by decide) (by decide) (by omega),
    mk0 5 (by decide) (by decide) (by omega)⟩

/-- Counterexample showing that `SameTypeLiteral` does not preserve centralizer cardinality: in
`M₄(ZMod 9)`, `diag(0, 0, 3, 1)` and `diag(0, 0, 1, 4)` satisfy `SameTypeLiteral 3 2 3`, yet
have centralizer orders `11337408` and `1259712`. -/
theorem sameTypeLiteral_not_centralizer_invariant :
    let lam₁ : Fin 3 → ZMod 9 := ![0, 3, 1]
    let lam₂ : Fin 3 → ZMod 9 := ![0, 1, 4]
    let m₁ : Fin 3 → ℕ := ![2, 1, 1]
    let m₂ : Fin 3 → ℕ := ![2, 1, 1]
    let D : Matrix (Fin 4) (Fin 4) (ZMod 9) := Matrix.diagonal ![0, 0, 3, 1]
    let D' : Matrix (Fin 4) (Fin 4) (ZMod 9) := Matrix.diagonal ![0, 0, 1, 4]
    Function.Injective lam₁ ∧ Function.Injective lam₂ ∧
      SameTypeLiteral 3 2 3 lam₁ lam₂ m₁ m₂ ∧
      Nat.card (Matrix.centralizerGL D) = 11337408 ∧
      Nat.card (Matrix.centralizerGL D') = 1259712 ∧
      Nat.card (Matrix.centralizerGL D) ≠ Nat.card (Matrix.centralizerGL D') := by
  intro lam₁ lam₂ m₁ m₂ D D'
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hpv3, hpv6, hpv1, hpv8, hpv2, hpv7, hpv4, hpv5⟩ := pVal_three_two_cases
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by
    rcases (by omega : x.1 = 0 ∨ x.1 = 1 ∨ x.1 = 2) with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Or.inl (Fin.ext h))
    · exact Or.inr (Or.inr (Fin.ext h))
  have hinj₁ : Function.Injective lam₁ := fun i j h ↦ by
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  have hinj₂ : Function.Injective lam₂ := fun i j h ↦ by
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl <;>
      first | rfl | exact absurd h (by decide)
  have hlit : SameTypeLiteral 3 2 3 lam₁ lam₂ m₁ m₂ := by
    let σ : Equiv.Perm (Fin 3) :=
      ⟨![1, 2, 0], ![2, 0, 1], fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    refine ⟨rfl, σ, fun i j hij ↦ ?_⟩
    rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
    · exact absurd rfl hij
    · rw [show lam₁ 0 - lam₁ 1 = 6 by decide, show lam₂ (σ 0) - lam₂ (σ 1) = 6 by decide]
    · rw [show lam₁ 0 - lam₁ 2 = 8 by decide, show lam₂ (σ 0) - lam₂ (σ 2) = 1 by decide,
        hpv8, hpv1]
    · rw [show lam₁ 1 - lam₁ 0 = 3 by decide, show lam₂ (σ 1) - lam₂ (σ 0) = 3 by decide]
    · exact absurd rfl hij
    · rw [show lam₁ 1 - lam₁ 2 = 2 by decide, show lam₂ (σ 1) - lam₂ (σ 2) = 4 by decide,
        hpv2, hpv4]
    · rw [show lam₁ 2 - lam₁ 0 = 1 by decide, show lam₂ (σ 2) - lam₂ (σ 0) = 8 by decide,
        hpv1, hpv8]
    · rw [show lam₁ 2 - lam₁ 1 = 7 by decide, show lam₂ (σ 2) - lam₂ (σ 1) = 5 by decide,
        hpv7, hpv5]
    · exact absurd rfl hij
  have hGL1 : Nat.card (GL (Fin 1) (ZMod (3 ^ 2))) = 6 := by
    simpa [Finset.Icc_self] using card_GL_fin_zmod_prime_pow 1 3 2 (by decide)
  have hGL2 : Nat.card (GL (Fin 2) (ZMod (3 ^ 2))) = 3888 := by
    have h := card_GL_fin_zmod_prime_pow 2 3 2 (by decide)
    have hprod : ∏ l ∈ Finset.Icc 1 2, (3 ^ 2 - 3 ^ (l - 1)) = 48 := by decide
    rw [hprod] at h; simpa using h
  have hdD : (Finset.univ.val.map ![(0 : ZMod (3 ^ 2)), 0, 3, 1] : Multiset (ZMod (3 ^ 2))) =
      ∑ i : Fin 3, Multiset.replicate (m₁ i) (lam₁ i) := by decide
  have hdD' : (Finset.univ.val.map ![(0 : ZMod (3 ^ 2)), 0, 1, 4] : Multiset (ZMod (3 ^ 2))) =
      ∑ i : Fin 3, Multiset.replicate (m₂ i) (lam₂ i) := by decide
  have hiio0 : (Finset.Iio (0 : Fin 3)) = ∅ := by decide
  have hiio1 : (Finset.Iio (1 : Fin 3)) = {0} := by decide
  have hiio2 : (Finset.Iio (2 : Fin 3)) = {0, 1} := by decide
  have hm0 : m₁ 0 = 2 := rfl; have hm1 : m₁ 1 = 1 := rfl; have hm2 : m₁ 2 = 1 := rfl
  have hm₂0 : m₂ 0 = 2 := rfl; have hm₂1 : m₂ 1 = 1 := rfl; have hm₂2 : m₂ 2 = 1 := rfl
  have hcD : Nat.card (Matrix.centralizerGL D) = 11337408 := by
    change Nat.card (Matrix.centralizerGL (Matrix.diagonal ![(0 : ZMod (3 ^ 2)), 0, 3, 1])) = _
    rw [card_centralizerGL_diagonal_block (n := 4) (p := 3) (k := 2) (g := 3) (by decide)
      (lam := (lam₁ : Fin 3 → ZMod (3 ^ 2))) hinj₁ m₁ hdD]
    have hprodGL : (∏ i : Fin 3, Nat.card (GL (Fin (m₁ i)) (ZMod (3 ^ 2)))) = 139968 := by
      rw [Fin.prod_univ_three, hm0, hm1, hm2, hGL2, hGL1]; norm_num
    rw [hprodGL, Fin.prod_univ_three, hiio0, hiio1, hiio2]
    simp only [Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), one_mul]
    rw [show pVal 3 2 ((lam₁ : Fin 3 → ZMod (3 ^ 2)) 0 - lam₁ 1) = 1 by
        rw [show lam₁ 0 - lam₁ 1 = 6 by decide, hpv6],
      show pVal 3 2 ((lam₁ : Fin 3 → ZMod (3 ^ 2)) 0 - lam₁ 2) = 0 by
        rw [show lam₁ 0 - lam₁ 2 = 8 by decide, hpv8],
      show pVal 3 2 ((lam₁ : Fin 3 → ZMod (3 ^ 2)) 1 - lam₁ 2) = 0 by
        rw [show lam₁ 1 - lam₁ 2 = 2 by decide, hpv2],
      hm0, hm1]
    norm_num
  have hcD' : Nat.card (Matrix.centralizerGL D') = 1259712 := by
    change Nat.card (Matrix.centralizerGL (Matrix.diagonal ![(0 : ZMod (3 ^ 2)), 0, 1, 4])) = _
    rw [card_centralizerGL_diagonal_block (n := 4) (p := 3) (k := 2) (g := 3) (by decide)
      (lam := (lam₂ : Fin 3 → ZMod (3 ^ 2))) hinj₂ m₂ hdD']
    have hprodGL : (∏ i : Fin 3, Nat.card (GL (Fin (m₂ i)) (ZMod (3 ^ 2)))) = 139968 := by
      rw [Fin.prod_univ_three, hm₂0, hm₂1, hm₂2, hGL2, hGL1]; norm_num
    rw [hprodGL, Fin.prod_univ_three, hiio0, hiio1, hiio2]
    simp only [Finset.prod_empty, Finset.prod_singleton,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1), one_mul]
    rw [show pVal 3 2 ((lam₂ : Fin 3 → ZMod (3 ^ 2)) 0 - lam₂ 1) = 0 by
        rw [show lam₂ 0 - lam₂ 1 = 8 by decide, hpv8],
      show pVal 3 2 ((lam₂ : Fin 3 → ZMod (3 ^ 2)) 0 - lam₂ 2) = 0 by
        rw [show lam₂ 0 - lam₂ 2 = 5 by decide, hpv5],
      show pVal 3 2 ((lam₂ : Fin 3 → ZMod (3 ^ 2)) 1 - lam₂ 2) = 1 by
        rw [show lam₂ 1 - lam₂ 2 = 6 by decide, hpv6],
      hm₂1, hm₂2]
    norm_num
  exact ⟨hinj₁, hinj₂, hlit, hcD, hcD', by omega⟩

end MatrixTypes

end Papers.arxiv_2412_11358
