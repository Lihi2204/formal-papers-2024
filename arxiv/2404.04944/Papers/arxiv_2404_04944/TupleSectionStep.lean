module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. N. Panov, "Fields of $U$-invariants of
   matrix tuples", arXiv:2404.04944, https://arxiv.org/abs/2404.04944. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Transcendence.TriangularGenerators
public import Papers.arxiv_2404_04944.Defs

import Mathlib.Order.Prod.Lex.Basic

/-!
# Induction Step for $U$-Invariants of Matrix Tuples (`arXiv:2404.04944`)

This module formalizes the core single-matrix induction step in the proof of Theorem 3.1
(Section 3) of A. N. Panov, *"Fields of $U$-invariants of matrix tuples"*. Over a base field
`K₀` equipped with an `n × n` matrix `S` whose lower-left corner minors `D_k(S)` are all nonzero,
we prove that the `n²` polynomials
`{P_{ik}(S, Y) : i' < k} ⊔ {P_{ik}(Y) : i' < k} ⊔ {D_k(Y) : 1 ≤ k ≤ n}`
freely generate the rational function field `K₀(Y)` over `K₀`
(`stepGenerators_isFreeGeneratingFamily`), using Panov's linear order and triangular
transformations across the tower `K₀ ⊆ Q₀ ⊆ Q₁ ⊆ K₀(Y)`.
-/

public section

namespace Papers.arxiv_2404_04944

/-! ### Coordinate Algebra and Step Generators -/

/-- The polynomial algebra `K₀[Y]` in `n × n` matrix entries over a base field `K₀`. -/
abbrev YPoly (K₀ : Type*) [Field K₀] (n : ℕ) : Type _ :=
  MvPolynomial (Fin n × Fin n) K₀

/-- The rational function field `K₀(Y)` in `n × n` matrix entries over `K₀`. -/
abbrev YRat (K₀ : Type*) [Field K₀] (n : ℕ) : Type _ :=
  FractionRing (YPoly K₀ n)

/-- Canonical `K₀`-algebra embedding `K₀[Y] → K₀(Y)`. -/
noncomputable def toYRat (K₀ : Type*) [Field K₀] (n : ℕ) :
    YPoly K₀ n →ₐ[K₀] YRat K₀ n :=
  IsScalarTower.toAlgHom K₀ (YPoly K₀ n) (YRat K₀ n)

/-- Definitional equality for `toYRat`. -/
lemma toYRat_def (K₀ : Type*) [Field K₀] (n : ℕ) :
    toYRat K₀ n = IsScalarTower.toAlgHom K₀ (YPoly K₀ n) (YRat K₀ n) := by unfold toYRat; rfl

/-- The canonical embedding `toYRat K₀ n : K₀[Y] → K₀(Y)` is injective. -/
lemma toYRat_injective (K₀ : Type*) [Field K₀] (n : ℕ) :
    Function.Injective (toYRat K₀ n) := by
  unfold toYRat; exact IsFractionRing.injective (YPoly K₀ n) (YRat K₀ n)

/-- The generic `n × n` coordinate matrix `Y` over `K₀[Y]`. -/
noncomputable def Ymat (K₀ : Type*) [Field K₀] (n : ℕ) :
    Matrix (Fin n) (Fin n) (YPoly K₀ n) :=
  Matrix.of fun i j ↦ MvPolynomial.X (i, j)

/-- Entry evaluation of `Ymat`. -/
@[simp] lemma Ymat_apply (K₀ : Type*) [Field K₀] (n : ℕ) (i j : Fin n) :
    Ymat K₀ n i j = MvPolynomial.X (i, j) := by unfold Ymat; rfl

/-- Lift of a scalar matrix `S ∈ Mat(n, K₀)` into `Mat(n, K₀[Y])`. -/
noncomputable def Smat {K₀ : Type*} [Field K₀] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K₀) : Matrix (Fin n) (Fin n) (YPoly K₀ n) :=
  S.map (algebraMap K₀ (YPoly K₀ n))

/-- Entry evaluation of `Smat`. -/
@[simp] lemma Smat_apply {K₀ : Type*} [Field K₀] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K₀) (i j : Fin n) :
    Smat S i j = algebraMap K₀ (YPoly K₀ n) (S i j) := by unfold Smat; rfl

/-- Index type for the `n²` generators `{P_{ik}(S, Y)} ⊔ {P_{ik}(Y)} ⊔ {D_k(Y)}` of `K₀(Y)`. -/
abbrev StepGenIdx (n : ℕ) : Type :=
  AntiStrictLowerIdx n ⊕ AntiStrictLowerIdx n ⊕ Fin n

/-- The `n²`-element generating family of `K₀(Y)` in the Section 3 induction step. -/
noncomputable def stepGenerators {K₀ : Type*} [Field K₀] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K₀) : StepGenIdx n → YRat K₀ n
  | Sum.inl p => toYRat K₀ n (invPolyP (Smat S) (Ymat K₀ n) p.1.1 p.1.2)
  | Sum.inr (Sum.inl p) => toYRat K₀ n (invPolyP₁ (Ymat K₀ n) p.1.1 p.1.2)
  | Sum.inr (Sum.inr k) => toYRat K₀ n (cornerMinor (Ymat K₀ n) k)

/-- Evaluation of `stepGenerators` on the `P_{ik}(S, Y)` summand. -/
@[simp] lemma stepGenerators_inl {K₀ : Type*} [Field K₀] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K₀) (p : AntiStrictLowerIdx n) :
    stepGenerators S (Sum.inl p) =
      toYRat K₀ n (invPolyP (Smat S) (Ymat K₀ n) p.1.1 p.1.2) := by unfold stepGenerators; rfl

/-- Evaluation of `stepGenerators` on the `P_{ik}(Y)` summand. -/
@[simp] lemma stepGenerators_inr_inl {K₀ : Type*} [Field K₀] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K₀) (p : AntiStrictLowerIdx n) :
    stepGenerators S (Sum.inr (Sum.inl p)) =
      toYRat K₀ n (invPolyP₁ (Ymat K₀ n) p.1.1 p.1.2) := by unfold stepGenerators; rfl

/-- Evaluation of `stepGenerators` on the `D_k(Y)` summand. -/
@[simp] lemma stepGenerators_inr_inr {K₀ : Type*} [Field K₀] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K₀) (k : Fin n) :
    stepGenerators S (Sum.inr (Sum.inr k)) =
      toYRat K₀ n (cornerMinor (Ymat K₀ n) k) := by unfold stepGenerators; rfl

/-! ### Panov Linear Order -/

/-- Wrapper for matrix entry indices `(row, col)` endowed with Panov's linear order
`(a, b) ≺ (a₁, b₁) ↔ b < b₁ ∨ (b = b₁ ∧ a₁ < a)`. -/
@[ext]
structure PanovIdx (n : ℕ) where
  /-- Row index. -/
  row : Fin n
  /-- Column index. -/
  col : Fin n

/-- Panov's linear order on `PanovIdx n`: ordered first by increasing column, then by decreasing
row. -/
instance {n : ℕ} : LinearOrder (PanovIdx n) :=
  LinearOrder.lift'
    (fun p : PanovIdx n ↦ toLex (p.col, OrderDual.toDual p.row))
    fun _ _ h ↦
      have h' := toLex.injective h
      PanovIdx.ext (OrderDual.toDual.injective (congrArg Prod.snd h')) (congrArg Prod.fst h')

/-- Finiteness of `PanovIdx n`. -/
instance {n : ℕ} : Finite (PanovIdx n) :=
  Finite.of_injective (fun p : PanovIdx n ↦ (p.row, p.col)) fun _ _ h ↦
    PanovIdx.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- Characterization of strict inequality in Panov's linear order on `PanovIdx n`. -/
lemma panovIdx_lt_iff {n : ℕ} (p q : PanovIdx n) :
    p < q ↔ p.col < q.col ∨ (p.col = q.col ∧ q.row < p.row) := by
  change toLex (p.col, OrderDual.toDual p.row) < toLex (q.col, OrderDual.toDual q.row) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex]; rfl

private abbrev PanovAntiUpper (n : ℕ) : Type := {p : PanovIdx n // p.col ≤ Fin.rev p.row}
private abbrev PanovAntiStrictLower (n : ℕ) : Type := {p : PanovIdx n // Fin.rev p.row < p.col}
private abbrev PanovStrictUpper (n : ℕ) : Type := {p : PanovIdx n // p.row < p.col}

/-! ### General Algebraic Helpers -/

private lemma isFreeGeneratingFamily_split {K F α β : Type*}
    [Field K] [Field F] [Algebra K F] {f : α → F} {g : β → F}
    (h : Algebra.IsFreeGeneratingFamily K (Sum.elim f g)) :
    let E := IntermediateField.adjoin K (Set.range f)
    Algebra.IsFreeGeneratingFamily K
        (fun a : α ↦ (⟨f a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩ : ↥E)) ∧
      Algebra.IsFreeGeneratingFamily ↥E g := by
  intro E
  obtain ⟨hind, htop⟩ := (Algebra.isFreeGeneratingFamily_iff K).mp h
  refine ⟨(Algebra.isFreeGeneratingFamily_iff K).mpr ⟨?_, ?_⟩,
    (Algebra.isFreeGeneratingFamily_iff ↥E).mpr ⟨?_, ?_⟩⟩
  · have hf_ind : AlgebraicIndependent K f := hind.comp Sum.inl Sum.inl_injective
    rw [algebraicIndependent_iff]
    intro p hp
    apply algebraicIndependent_iff.mp hf_ind p
    have hcomm : MvPolynomial.aeval f =
        E.val.comp (MvPolynomial.aeval
          (fun a : α ↦ (⟨f a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩ : ↥E))) := by
      ext a; simp
    rw [hcomm, AlgHom.comp_apply, hp, map_zero]
  · apply IntermediateField.map_injective E.val
    rw [IntermediateField.adjoin_map]
    have hrange : E.val '' Set.range
        (fun a : α ↦ (⟨f a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩ : ↥E)) =
        Set.range f := by ext y; simp
    rw [hrange]; ext x; simp [E]
  · set s : Set (α ⊕ β) := Set.range Sum.inl
    have himg : Sum.elim f g '' s = Set.range f := by ext x; simp [s]
    have hcomp := IntermediateField.algebraicIndependent_adjoin_iff.mpr
      ((AlgebraicIndependent.iff_adjoin_image s).mp hind).2
    have htrans : ∀ {t : Set F}, t = Set.range f →
        AlgebraicIndependent ↥(IntermediateField.adjoin K t) (fun x : ↥sᶜ ↦ Sum.elim f g x.1) →
        AlgebraicIndependent ↥E (fun x : ↥sᶜ ↦ Sum.elim f g x.1) := by
      rintro _ rfl h; exact h
    exact (htrans himg hcomp).comp
      (fun b : β ↦ ⟨Sum.inr b, by rintro ⟨a, ha⟩; cases ha⟩)
      (fun _ _ hb ↦ Sum.inr.inj (congrArg Subtype.val hb))
  · rw [eq_top_iff]; intro x _
    have hle : IntermediateField.adjoin K (Set.range (Sum.elim f g)) ≤
        (IntermediateField.adjoin ↥E (Set.range g)).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨a | b, rfl⟩
      · exact IntermediateField.algebraMap_mem _
          (⟨f a, IntermediateField.subset_adjoin K _ ⟨a, rfl⟩⟩ : ↥E)
      · exact IntermediateField.subset_adjoin ↥E (Set.range g) ⟨b, rfl⟩
    exact hle (htop ▸ trivial)

private def nextCornerMinor {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (k : Fin n) : R :=
  if h : k.val + 1 < n then cornerMinor A ⟨k.val + 1, h⟩ else 1

private lemma det_eq_nextCornerMinor {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) (k : Fin n)
    (M : Matrix (Fin (Fin.rev k).val) (Fin (Fin.rev k).val) R)
    (hM : ∀ a b : Fin (Fin.rev k).val,
      M a b = B ⟨k.val + a.val + 1, by have := a.isLt; have := Fin.val_rev k; omega⟩
        ⟨b.val, by have := b.isLt; have := Fin.val_rev k; omega⟩) :
    M.det = nextCornerMinor B k := by
  unfold nextCornerMinor
  split_ifs with h
  · rw [cornerMinor_def]
    let e' : Fin (Fin.rev k).val ≃ Fin (n - (k.val + 1)) := finCongr (Fin.val_rev k)
    rw [← Matrix.det_submatrix_equiv_self e'
      (B.submatrix (mRow ⟨k.val + 1, h⟩) (nCol ⟨k.val + 1, h⟩))]
    apply congrArg Matrix.det; ext a b; rw [hM a b]
    simp only [Matrix.submatrix_apply, mRow_apply, nCol_apply, e', finCongr_apply, Fin.val_cast]
    congr 1; apply Fin.ext; dsimp; omega
  · let e0 : Fin 0 ≃ Fin (Fin.rev k).val := finCongr (by have := Fin.val_rev k; omega)
    rw [← Matrix.det_submatrix_equiv_self e0 M, Matrix.det_fin_zero]

private noncomputable def fieldQ0 (K₀ : Type*) [Field K₀] (n : ℕ) :
    IntermediateField K₀ (YRat K₀ n) :=
  IntermediateField.adjoin K₀
    (Set.range fun k : Fin n ↦ toYRat K₀ n (cornerMinor (Ymat K₀ n) k))

private noncomputable def fieldQ1 (K₀ : Type*) [Field K₀] (n : ℕ) :
    IntermediateField ↥(fieldQ0 K₀ n) (YRat K₀ n) :=
  IntermediateField.adjoin ↥(fieldQ0 K₀ n)
    (Set.range fun p : PanovStrictUpper n ↦ toYRat K₀ n (minorN (Ymat K₀ n) p.1.row p.1.col))

section StepProof

variable {K₀ : Type*} [Field K₀] {n : ℕ}

private lemma det_mem_intermediateField {L : Type*} [Field L] {m : ℕ} [Algebra L (YRat K₀ n)]
    (E : IntermediateField L (YRat K₀ n)) (A : Matrix (Fin m) (Fin m) (YPoly K₀ n))
    (hA : ∀ i j, toYRat K₀ n (A i j) ∈ E) : toYRat K₀ n A.det ∈ E := by
  have hdet : toYRat K₀ n A.det = (A.map (toYRat K₀ n).toRingHom).det := by
    change (toYRat K₀ n).toRingHom A.det = _; rw [RingHom.map_det]; rfl
  rw [hdet, Matrix.det_apply]
  exact sum_mem fun σ _ ↦ zsmul_mem (prod_mem fun i _ ↦ hA (σ i) i) _

private lemma toYRat_minorM_Smat (S : Matrix (Fin n) (Fin n) K₀) (i j : Fin n) :
    toYRat K₀ n (minorM (Smat S) i j) = algebraMap K₀ (YRat K₀ n) (minorM S i j) := by
  have hS_eq : minorM (Smat S) i j = algebraMap K₀ (YPoly K₀ n) (minorM S i j) := by
    unfold Smat; exact (ringHom_map_minorM (algebraMap K₀ (YPoly K₀ n)) S i j).symm
  rw [hS_eq, (toYRat K₀ n).commutes]

/-! ### Nonvanishing of Corner Minors and Laplace Expansions -/

private lemma cornerMinor_Ymat_ne_zero (k : Fin n) : cornerMinor (Ymat K₀ n) k ≠ 0 := by
  let ev : YPoly K₀ n →ₐ[K₀] K₀ :=
    MvPolynomial.aeval fun p : Fin n × Fin n ↦ if p.2 = Fin.rev p.1 then (1 : K₀) else 0
  intro h0
  set A : Matrix (Fin (n - k.val)) (Fin (n - k.val)) K₀ :=
    ((Ymat K₀ n).map ev.toRingHom).submatrix (mRow k) (nCol k)
  have hA : ∀ a b : Fin (n - k.val), A a b = if b = Fin.rev a then (1 : K₀) else 0 := by
    intro a b
    simp only [A, Matrix.submatrix_apply, Matrix.map_apply, Ymat_apply, mRow_apply, nCol_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ev, MvPolynomial.aeval_X]
    congr 1; rw [propext_iff]
    constructor <;> intro h <;> apply Fin.ext <;> have hv := congrArg Fin.val h <;>
      simp only [Fin.val_rev] at hv ⊢ <;> omega
  have hsq : A * A = 1 := by
    ext a c; rw [Matrix.mul_apply, Matrix.one_apply]; simp_rw [hA]
    rw [Finset.sum_eq_single (Fin.rev a)]
    · simp only [↓reduceIte, Fin.rev_rev, one_mul, eq_comm]
    · intro b _ hb; simp [hb]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hdet : A.det * A.det = 1 := by rw [← Matrix.det_mul, hsq, Matrix.det_one]
  have hdet0 : A.det = 0 := by
    rw [← cornerMinor_def, ← ringHom_map_cornerMinor ev.toRingHom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, h0, map_zero]
  rw [hdet0, mul_zero] at hdet; exact zero_ne_one hdet

private lemma toYRat_cornerMinor_ne_zero (k : Fin n) :
    toYRat K₀ n (cornerMinor (Ymat K₀ n) k) ≠ 0 :=
  (map_ne_zero_iff (toYRat K₀ n) (toYRat_injective K₀ n)).mpr (cornerMinor_Ymat_ne_zero k)

private lemma toYRat_nextCornerMinor_ne_zero (k : Fin n) :
    toYRat K₀ n (nextCornerMinor (Ymat K₀ n) k) ≠ 0 := by
  unfold nextCornerMinor
  split_ifs with h
  · exact toYRat_cornerMinor_ne_zero ⟨k.val + 1, h⟩
  · rw [map_one]; exact one_ne_zero

private lemma negOnePow_nextCornerMinor_ne_zero (k : Fin n) :
    toYRat K₀ n ((-1) ^ (Fin.rev k).val * nextCornerMinor (Ymat K₀ n) k) ≠ 0 := by
  rw [map_mul, map_pow, map_neg, map_one]
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (toYRat_nextCornerMinor_ne_zero k)

private lemma det_row_zero_last_mem {L : Type*} [Field L] {m : ℕ} [Algebra L (YRat K₀ n)]
    (E : IntermediateField L (YRat K₀ n)) (A : Matrix (Fin (m + 1)) (Fin (m + 1)) (YPoly K₀ n))
    (hrow : ∀ b : Fin m, toYRat K₀ n (A 0 b.castSucc) ∈ E)
    (hcof : ∀ b a b' : Fin m, toYRat K₀ n (A a.succ (b.castSucc.succAbove b')) ∈ E) :
    ∃ rem : YPoly K₀ n,
      A.det = (-1) ^ m * (A.submatrix Fin.succ (Fin.last m).succAbove).det * A 0 (Fin.last m) +
        rem ∧ toYRat K₀ n rem ∈ E := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_castSucc]
  refine ⟨∑ b : Fin m, (-1) ^ (b.castSucc : ℕ) * A 0 b.castSucc *
      (A.submatrix Fin.succ b.castSucc.succAbove).det, by rw [add_comm, Fin.val_last]; ring, ?_⟩
  rw [map_sum]
  refine sum_mem fun b _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one]
  exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem E)) _) (hrow b))
    (det_mem_intermediateField E _ (hcof b))

private lemma minorN_laplace_mem {L : Type*} [Field L] [Algebra L (YRat K₀ n)]
    (E : IntermediateField L (YRat K₀ n)) (j k : Fin n)
    (hB : ∀ r c : Fin n, (c < Fin.rev k ∨ (k < r ∧ c = Fin.rev k)) →
      toYRat K₀ n (MvPolynomial.X (r, c)) ∈ E) :
    ∃ rem : YPoly K₀ n,
      minorN (Ymat K₀ n) j k =
        (-1) ^ (Fin.rev k).val * nextCornerMinor (Ymat K₀ n) k * MvPolynomial.X (j, Fin.rev k) +
          rem ∧ toYRat K₀ n rem ∈ E := by
  set m := (Fin.rev k).val
  have hm : m + 1 = n - k.val := by have := Fin.val_rev k; omega
  let e : Fin (m + 1) ≃ Fin (n - k.val) := finCongr hm
  let A := (Ymat K₀ n).submatrix (nRow j k ∘ e) (nCol k ∘ e)
  have hdet : minorN (Ymat K₀ n) j k = A.det := by
    rw [minorN_def]
    exact (Matrix.det_submatrix_equiv_self e ((Ymat K₀ n).submatrix (nRow j k) (nCol k))).symm
  obtain ⟨rem, hA_eq, hrem⟩ := det_row_zero_last_mem E A
    (fun b ↦ by
      simp only [A, Matrix.submatrix_apply, Function.comp_apply, Ymat_apply, nRow_apply, nCol_apply,
        e, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, Fin.val_castSucc]
      exact hB j ⟨b.val, by omega⟩ (Or.inl (by change b.val < m; exact b.isLt)))
    (fun b a b' ↦ by
      simp only [A, Matrix.submatrix_apply, Function.comp_apply, Ymat_apply, nRow_apply, nCol_apply,
        e, finCongr_apply, Fin.val_cast, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte]
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ (b.castSucc.succAbove b').isLt) with hlt | heq
      · exact hB _ _ (Or.inl hlt)
      · exact hB _ _ (Or.inr ⟨by change k.val < k.val + (a.val + 1); omega, Fin.ext heq⟩))
  have h0 : A 0 (Fin.last m) = MvPolynomial.X (j, Fin.rev k) := by
    simp only [A, Matrix.submatrix_apply, Function.comp_apply, Ymat_apply, nRow_apply, nCol_apply,
      e, finCongr_apply, Fin.val_cast, Fin.val_zero, ↓reduceIte, Fin.val_last]; rfl
  have hcof : (A.submatrix Fin.succ (Fin.last m).succAbove).det =
      nextCornerMinor (Ymat K₀ n) k :=
    det_eq_nextCornerMinor (Ymat K₀ n) k _ fun a b ↦ by
      simp only [A, Matrix.submatrix_apply, Function.comp_apply, nRow_apply, nCol_apply,
        Fin.succAbove_last, e, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_castSucc,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rfl
  exact ⟨rem, by rw [hdet, hA_eq, h0, hcof], hrem⟩

private lemma minorM_laplace_mem {L : Type*} [Field L] [Algebra L (YRat K₀ n)]
    (E : IntermediateField L (YRat K₀ n)) (i k : Fin n) (hik : Fin.rev i < k)
    (hB : ∀ r c : Fin n, i ≤ r → (c < k ∨ (i < r ∧ c = k)) →
      toYRat K₀ n (MvPolynomial.X (r, c)) ∈ E) :
    ∃ rem : YPoly K₀ n,
      minorM (Ymat K₀ n) i k =
        (-1) ^ (Fin.rev i).val * nextCornerMinor (Ymat K₀ n) i * MvPolynomial.X (i, k) + rem ∧
      toYRat K₀ n rem ∈ E := by
  set m := (Fin.rev i).val
  have hm_rev : m = n - (i.val + 1) := Fin.val_rev i
  have hm : m + 1 = n - i.val := by omega
  have hik_val : m < k.val := Fin.lt_def.mp hik
  let e : Fin (m + 1) ≃ Fin (n - i.val) := finCongr hm
  let A := (Ymat K₀ n).submatrix (mRow i ∘ e) (mCol i k ∘ e)
  have hdet : minorM (Ymat K₀ n) i k = A.det := by
    rw [minorM_def]
    exact (Matrix.det_submatrix_equiv_self e ((Ymat K₀ n).submatrix (mRow i) (mCol i k))).symm
  obtain ⟨rem, hA_eq, hrem⟩ := det_row_zero_last_mem E A
    (fun b ↦ by
      simp only [A, Matrix.submatrix_apply, Function.comp_apply, Ymat_apply, mRow_apply, mCol_apply,
        e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_castSucc]
      split_ifs with hlt
      · exact hB ⟨i.val + 0, by omega⟩ ⟨b.val, by omega⟩ (by change i.val ≤ i.val + 0; omega)
          (Or.inl (by change b.val < k.val; have := b.isLt; omega))
      · have := b.isLt; omega)
    (fun b a b' ↦ by
      simp only [A, Matrix.submatrix_apply, Function.comp_apply, Ymat_apply, mRow_apply, mCol_apply,
        e, finCongr_apply, Fin.val_cast, Fin.val_succ]
      have hr_gt : i < ⟨i.val + (a.val + 1), by omega⟩ := by
        change i.val < i.val + (a.val + 1); omega
      split_ifs with hlt
      · exact hB _ _ (le_of_lt hr_gt)
          (Or.inl (by change (b.castSucc.succAbove b').val < k.val; omega))
      · exact hB _ _ (le_of_lt hr_gt) (Or.inr ⟨hr_gt, rfl⟩))
  have h0 : A 0 (Fin.last m) = MvPolynomial.X (i, k) := by
    simp only [A, Matrix.submatrix_apply, Function.comp_apply, Ymat_apply, mRow_apply, mCol_apply,
      e, finCongr_apply, Fin.val_cast, Fin.val_zero, Fin.val_last]
    split_ifs with hlt
    · omega
    · congr 1
  have hcof : (A.submatrix Fin.succ (Fin.last m).succAbove).det =
      nextCornerMinor (Ymat K₀ n) i :=
    det_eq_nextCornerMinor (Ymat K₀ n) i _ fun a b ↦ by
      simp only [A, Matrix.submatrix_apply, Function.comp_apply, mRow_apply, mCol_apply,
        Fin.succAbove_last, e, finCongr_apply, Fin.val_cast, Fin.val_succ, Fin.val_castSucc]
      split_ifs with hlt
      · rfl
      · have := b.isLt; omega
  exact ⟨rem, by rw [hdet, hA_eq, h0, hcof], hrem⟩

/-! ### Step 1: Tower `K₀ ⊆ Q₀ ⊆ Q₁ ⊆ K₀(Y)` via `{N_{jk}(Y)}` -/

private lemma cornerMinor_mem_fieldQ0 (k : Fin n) :
    toYRat K₀ n (cornerMinor (Ymat K₀ n) k) ∈ fieldQ0 K₀ n :=
  IntermediateField.subset_adjoin K₀ _ ⟨k, rfl⟩

private lemma nextCornerMinor_mem_fieldQ0 (k : Fin n) :
    toYRat K₀ n (nextCornerMinor (Ymat K₀ n) k) ∈ fieldQ0 K₀ n := by
  unfold nextCornerMinor
  split_ifs with h
  · exact cornerMinor_mem_fieldQ0 ⟨k.val + 1, h⟩
  · rw [map_one]; exact one_mem _

private lemma minorN_mem_fieldQ1 {j k : Fin n} (hjk : j ≤ k) :
    toYRat K₀ n (minorN (Ymat K₀ n) j k) ∈ fieldQ1 K₀ n := by
  rcases lt_or_eq_of_le hjk with hlt | rfl
  · exact IntermediateField.subset_adjoin ↥(fieldQ0 K₀ n) _ ⟨⟨⟨j, k⟩, hlt⟩, rfl⟩
  · rw [minorN_self]
    exact IntermediateField.algebraMap_mem (fieldQ1 K₀ n) ⟨_, cornerMinor_mem_fieldQ0 j⟩

private lemma step1_tower_freeGenerators :
    Algebra.IsFreeGeneratingFamily K₀
      (fun k : Fin n ↦
        (⟨toYRat K₀ n (cornerMinor (Ymat K₀ n) k), cornerMinor_mem_fieldQ0 k⟩ :
          ↥(fieldQ0 K₀ n))) ∧
    Algebra.IsFreeGeneratingFamily ↥(fieldQ0 K₀ n)
      (fun p : PanovStrictUpper n ↦
        (⟨toYRat K₀ n (minorN (Ymat K₀ n) p.1.row p.1.col),
          minorN_mem_fieldQ1 (le_of_lt p.2)⟩ : ↥(fieldQ1 K₀ n))) ∧
    Algebra.IsFreeGeneratingFamily ↥(fieldQ1 K₀ n)
      (fun p : PanovAntiStrictLower n ↦ toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col))) := by
  have hX_free : Algebra.IsFreeGeneratingFamily K₀
      (PaperLib.MvPolynomial.fractionRingX K₀ (Fin n × Fin n)) :=
    (Algebra.isFreeGeneratingFamily_iff K₀).mpr
      ⟨PaperLib.MvPolynomial.algebraicIndependent_fractionRingX K₀ (Fin n × Fin n),
        PaperLib.MvPolynomial.adjoin_range_fractionRingX_eq_top K₀ (Fin n × Fin n)⟩
  let eSplit : PanovAntiStrictLower n ⊕ PanovAntiUpper n ≃ Fin n × Fin n :=
    { toFun := Sum.elim (fun p ↦ (p.1.row, p.1.col)) (fun p ↦ (p.1.row, p.1.col))
      invFun := fun q ↦
        if h : Fin.rev q.1 < q.2 then Sum.inl ⟨⟨q.1, q.2⟩, h⟩
        else Sum.inr ⟨⟨q.1, q.2⟩, le_of_not_gt h⟩
      left_inv := fun x ↦ by
        rcases x with ⟨⟨_, _⟩, h⟩ | ⟨⟨_, _⟩, h⟩
        · simp [h]
        · simp [not_lt.mpr h]
      right_inv := fun ⟨r, c⟩ ↦ by by_cases h : Fin.rev r < c <;> simp [h] }
  have hXY_free : Algebra.IsFreeGeneratingFamily K₀
      (Sum.elim
        (fun p : PanovAntiStrictLower n ↦ toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col)))
        (fun p : PanovAntiUpper n ↦ toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col)))) := by
    have h1 := (Algebra.isFreeGeneratingFamily_equiv eSplit).mpr hX_free
    convert h1 using 1; ext (p | p) <;> rfl
  let EY := IntermediateField.adjoin K₀
    (Set.range fun p : PanovAntiStrictLower n ↦ toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col)))
  obtain ⟨hEY_free, hUpper_free⟩ := isFreeGeneratingFamily_split hXY_free
  let ξUpper : PanovAntiUpper n → YRat K₀ n :=
    fun p ↦ toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col))
  let ηUpper : PanovAntiUpper n → YRat K₀ n :=
    fun p ↦ toYRat K₀ n (minorN (Ymat K₀ n) p.1.row (Fin.rev p.1.col))
  have htri : Algebra.IsTriangularTransform ↥EY ξUpper ηUpper := by
    rw [Algebra.isTriangularTransform_iff]; intro p
    set c₀ := p.1.col; set k := Fin.rev c₀
    set L := IntermediateField.adjoin ↥EY (ξUpper '' {q : PanovAntiUpper n | q < p})
    have hrevk : Fin.rev k = c₀ := Fin.rev_rev c₀
    have hmem_entry : ∀ r c : Fin n, (c < c₀ ∨ (k < r ∧ c = c₀)) →
        toYRat K₀ n (MvPolynomial.X (r, c)) ∈ L := by
      intro r c hrc
      by_cases hlow : Fin.rev r < c
      · exact IntermediateField.algebraMap_mem L
          ⟨_, IntermediateField.subset_adjoin K₀ _ ⟨⟨⟨r, c⟩, hlow⟩, rfl⟩⟩
      · have hup : c ≤ Fin.rev r := le_of_not_gt hlow
        rcases hrc with hlt | ⟨hrk, rfl⟩
        · refine IntermediateField.subset_adjoin ↥EY _ ⟨⟨⟨r, c⟩, hup⟩, ?_, rfl⟩
          change (⟨r, c⟩ : PanovIdx n) < p.1; rw [panovIdx_lt_iff]; exact Or.inl hlt
        · exact absurd (by simpa [k] using Fin.rev_lt_rev.mpr hrk) (not_lt.mpr hup)
    obtain ⟨rem, hrem_eq, hrem_mem⟩ :=
      minorN_laplace_mem L p.1.row k (fun r c hrc ↦ hmem_entry r c (hrevk ▸ hrc))
    have hnext_mem : toYRat K₀ n (nextCornerMinor (Ymat K₀ n) k) ∈ L := by
      unfold nextCornerMinor
      split_ifs with h
      · rw [cornerMinor_def]
        refine det_mem_intermediateField L _ fun a b ↦ ?_
        simp only [Matrix.submatrix_apply, Ymat_apply, mRow_apply, nCol_apply]
        refine hmem_entry _ _ (Or.inl ?_)
        change b.val < c₀.val
        have hb : b.val < n - (k.val + 1) := b.isLt
        have hk : k.val = n - (c₀.val + 1) := Fin.val_rev c₀
        omega
      · rw [map_one]; exact one_mem _
    refine ⟨toYRat K₀ n ((-1) ^ (Fin.rev k).val * nextCornerMinor (Ymat K₀ n) k), ?_,
      toYRat K₀ n rem, hrem_mem, negOnePow_nextCornerMinor_ne_zero k, ?_⟩
    · rw [map_mul, map_pow, map_neg, map_one]
      exact mul_mem (pow_mem (neg_mem (one_mem L)) _) hnext_mem
    · simp only [ηUpper, ξUpper, c₀, k]; rw [hrem_eq, map_add, map_mul, hrevk]
  have hComb := hEY_free.sumElim_comp (htri.isFreeGeneratingFamily hUpper_free)
  let eReorder :
      (Fin n ⊕ (PanovStrictUpper n ⊕ PanovAntiStrictLower n)) ≃
        (PanovAntiStrictLower n ⊕ PanovAntiUpper n) :=
    { toFun
        | Sum.inl k => Sum.inr ⟨⟨k, Fin.rev k⟩, le_rfl⟩
        | Sum.inr (Sum.inl p) =>
          Sum.inr ⟨⟨p.1.row, Fin.rev p.1.col⟩, Fin.rev_le_rev.mpr (le_of_lt p.2)⟩
        | Sum.inr (Sum.inr p) => Sum.inl p
      invFun
        | Sum.inl p => Sum.inr (Sum.inr p)
        | Sum.inr p =>
          if h : p.1.col = Fin.rev p.1.row then Sum.inl p.1.row
          else Sum.inr (Sum.inl ⟨⟨p.1.row, Fin.rev p.1.col⟩, by
            simpa using Fin.rev_lt_rev.mpr (lt_of_le_of_ne p.2 h)⟩)
      left_inv := fun x ↦ by
        rcases x with k | (⟨⟨_, _⟩, h⟩ | p)
        · simp
        · simp [ne_of_gt h]
        · rfl
      right_inv := fun x ↦ by
        rcases x with p | ⟨⟨r, c⟩, _⟩
        · rfl
        · by_cases heq : c = Fin.rev r
          · subst heq; simp
          · simp [heq] }
  have hReord : Algebra.IsFreeGeneratingFamily K₀
      (Sum.elim
        (fun k : Fin n ↦ toYRat K₀ n (cornerMinor (Ymat K₀ n) k))
        (Sum.elim
          (fun p : PanovStrictUpper n ↦ toYRat K₀ n (minorN (Ymat K₀ n) p.1.row p.1.col))
          (fun p : PanovAntiStrictLower n ↦ toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col))))) := by
    have h1 := (Algebra.isFreeGeneratingFamily_equiv eReorder).mpr hComb
    convert h1 using 1
    ext (k | (p | p))
    · simp only [Function.comp_apply, Sum.elim_inl, eReorder, Equiv.coe_fn_mk, Sum.elim_inr,
        ηUpper, Fin.rev_rev, minorN_self]
    · simp only [Function.comp_apply, Sum.elim_inr, Sum.elim_inl, eReorder, Equiv.coe_fn_mk,
        ηUpper, Fin.rev_rev]
    · rfl
  obtain ⟨hQ0_free, hRest_free⟩ := isFreeGeneratingFamily_split hReord
  obtain ⟨hQ1_free, hY_free⟩ := isFreeGeneratingFamily_split hRest_free
  exact ⟨hQ0_free, hQ1_free, hY_free⟩

/-! ### Step 2: Column-Induction Lemma for Non-Strict-Lower Entries -/

private lemma antiUpper_entry_mem_adjoin_col :
    ∀ (c : ℕ) (hc : c < n) (a : Fin n), (⟨c, hc⟩ : Fin n) ≤ Fin.rev a →
      toYRat K₀ n (MvPolynomial.X (a, ⟨c, hc⟩)) ∈
        IntermediateField.adjoin ↥(fieldQ1 K₀ n)
          ((fun p : PanovAntiStrictLower n ↦
              toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col))) ''
            {p : PanovAntiStrictLower n | p.1.col.val ≤ c}) := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro hc a hac
    set c₀ : Fin n := ⟨c, hc⟩; set k : Fin n := Fin.rev c₀
    set L := IntermediateField.adjoin ↥(fieldQ1 K₀ n)
      ((fun p : PanovAntiStrictLower n ↦
          toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col))) ''
        {p : PanovAntiStrictLower n | p.1.col.val ≤ c})
    have hrevk : Fin.rev k = c₀ := Fin.rev_rev c₀
    have hak : a ≤ k := by simpa [k] using Fin.rev_le_rev.mpr hac
    obtain ⟨rem, hrem_eq, hrem_mem⟩ := minorN_laplace_mem L a k fun r b hrb ↦ by
      rw [hrevk] at hrb
      by_cases hlow : Fin.rev r < b
      · exact IntermediateField.subset_adjoin ↥(fieldQ1 K₀ n) _
          ⟨⟨⟨r, b⟩, hlow⟩, hrb.elim le_of_lt fun h ↦ h.2 ▸ (le_rfl : c ≤ c), rfl⟩
      · have hup : b ≤ Fin.rev r := le_of_not_gt hlow
        rcases hrb with hlt | ⟨hrk, rfl⟩
        · exact IntermediateField.adjoin.mono ↥(fieldQ1 K₀ n) _ _
            (Set.image_mono fun _ hp ↦ le_trans hp (le_of_lt hlt)) (ih b.val hlt b.isLt r hup)
        · exact absurd (by simpa [k] using Fin.rev_lt_rev.mpr hrk) (not_lt.mpr hup)
    set φ := toYRat K₀ n ((-1) ^ (Fin.rev k).val * nextCornerMinor (Ymat K₀ n) k)
    have hφ_mem : φ ∈ L := by
      simp only [φ, map_mul, map_pow, map_neg, map_one]
      exact mul_mem (pow_mem (neg_mem (one_mem L)) _)
        (IntermediateField.algebraMap_mem L
          ⟨_, IntermediateField.algebraMap_mem (fieldQ1 K₀ n)
            ⟨_, nextCornerMinor_mem_fieldQ0 k⟩⟩)
    have hsolve : toYRat K₀ n (MvPolynomial.X (a, c₀)) =
        φ⁻¹ * (toYRat K₀ n (minorN (Ymat K₀ n) a k) - toYRat K₀ n rem) := by
      have heq : toYRat K₀ n (minorN (Ymat K₀ n) a k) =
          φ * toYRat K₀ n (MvPolynomial.X (a, c₀)) + toYRat K₀ n rem := by
        rw [hrem_eq, map_add, map_mul]; simp only [φ, hrevk]
      have hφ_ne : φ ≠ 0 := negOnePow_nextCornerMinor_ne_zero k
      rw [heq]; field_simp [hφ_ne]; ring
    rw [hsolve]
    exact mul_mem (inv_mem hφ_mem)
      (sub_mem (IntermediateField.algebraMap_mem L ⟨_, minorN_mem_fieldQ1 hak⟩) hrem_mem)

private lemma entry_mem_adjoin_Iio_of_row_ge (p : PanovAntiStrictLower n) {r c : Fin n}
    (hir : p.1.row ≤ r) (hlt : c < p.1.col ∨ (p.1.row < r ∧ c = p.1.col)) :
    toYRat K₀ n (MvPolynomial.X (r, c)) ∈
      IntermediateField.adjoin ↥(fieldQ1 K₀ n)
        ((fun q : PanovAntiStrictLower n ↦
            toYRat K₀ n (MvPolynomial.X (q.1.row, q.1.col))) ''
          {q : PanovAntiStrictLower n | q < p}) := by
  by_cases hlow : Fin.rev r < c
  · refine IntermediateField.subset_adjoin ↥(fieldQ1 K₀ n) _ ⟨⟨⟨r, c⟩, hlow⟩, ?_, rfl⟩
    change (⟨r, c⟩ : PanovIdx n) < p.1; rw [panovIdx_lt_iff]
    exact hlt.elim Or.inl fun ⟨hr, hc⟩ ↦ Or.inr ⟨hc, hr⟩
  · have hup : c ≤ Fin.rev r := le_of_not_gt hlow
    have hck : c < p.1.col :=
      lt_of_le_of_lt hup (lt_of_le_of_lt (Fin.rev_le_rev.mpr hir) p.2)
    refine IntermediateField.adjoin.mono ↥(fieldQ1 K₀ n) _ _ (Set.image_mono fun q hq ↦ ?_)
      (antiUpper_entry_mem_adjoin_col c.val c.isLt r hup)
    change q.1 < p.1; rw [panovIdx_lt_iff]; exact Or.inl (lt_of_le_of_lt hq hck)

/-! ### Step 3: Free Generation of `Q₁ / Q₀` by `{P_{ik}(S, Y)}` -/

private lemma invPolyP_Smat_mem_fieldQ1 (S : Matrix (Fin n) (Fin n) K₀) (i k : Fin n) :
    toYRat K₀ n (invPolyP (Smat S) (Ymat K₀ n) i k) ∈ fieldQ1 K₀ n := by
  rw [invPolyP_def, map_sum]
  refine sum_mem fun j hj ↦ ?_
  rw [map_mul, toYRat_minorM_Smat]
  exact mul_mem
    (IntermediateField.algebraMap_mem (fieldQ1 K₀ n)
      ⟨_, IntermediateField.algebraMap_mem (fieldQ0 K₀ n) _⟩)
    (minorN_mem_fieldQ1 (Finset.mem_filter.mp hj).2.2)

private lemma step3_pS_freeGenerators
    (S : Matrix (Fin n) (Fin n) K₀) (hS : ∀ k : Fin n, cornerMinor S k ≠ 0)
    (hQ1_free : Algebra.IsFreeGeneratingFamily ↥(fieldQ0 K₀ n)
      (fun p : PanovStrictUpper n ↦
        (⟨toYRat K₀ n (minorN (Ymat K₀ n) p.1.row p.1.col),
          minorN_mem_fieldQ1 (le_of_lt p.2)⟩ : ↥(fieldQ1 K₀ n)))) :
    Algebra.IsFreeGeneratingFamily ↥(fieldQ0 K₀ n)
      (fun p : PanovAntiStrictLower n ↦
        (⟨toYRat K₀ n (invPolyP (Smat S) (Ymat K₀ n) p.1.row p.1.col),
          invPolyP_Smat_mem_fieldQ1 S p.1.row p.1.col⟩ : ↥(fieldQ1 K₀ n))) := by
  let ξ : PanovStrictUpper n → ↥(fieldQ1 K₀ n) := fun p ↦
    ⟨toYRat K₀ n (minorN (Ymat K₀ n) p.1.row p.1.col), minorN_mem_fieldQ1 (le_of_lt p.2)⟩
  let η : PanovStrictUpper n → ↥(fieldQ1 K₀ n) := fun p ↦
    ⟨toYRat K₀ n (invPolyP (Smat S) (Ymat K₀ n) (Fin.rev p.1.row) p.1.col),
      invPolyP_Smat_mem_fieldQ1 S (Fin.rev p.1.row) p.1.col⟩
  have htri : Algebra.IsTriangularTransform ↥(fieldQ0 K₀ n) ξ η := by
    rw [Algebra.isTriangularTransform_iff]; intro p
    set j := p.1.row; set k := p.1.col
    set L := IntermediateField.adjoin ↥(fieldQ0 K₀ n) (ξ '' {q : PanovStrictUpper n | q < p})
    let s : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ j ≤ r ∧ r ≤ k
    have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, le_of_lt p.2⟩
    let φ : ↥(fieldQ1 K₀ n) := algebraMap ↥(fieldQ0 K₀ n) ↥(fieldQ1 K₀ n)
      (algebraMap K₀ ↥(fieldQ0 K₀ n) (cornerMinor S (Fin.rev j)))
    let ψ : ↥(fieldQ1 K₀ n) := ∑ r ∈ (s.erase j).attach,
      algebraMap ↥(fieldQ0 K₀ n) ↥(fieldQ1 K₀ n)
        (algebraMap K₀ ↥(fieldQ0 K₀ n) (minorM S (Fin.rev j) r.1)) *
      ⟨toYRat K₀ n (minorN (Ymat K₀ n) r.1 k),
        minorN_mem_fieldQ1 (Finset.mem_filter.mp (Finset.mem_of_mem_erase r.2)).2.2⟩
    have hφ_ne : φ ≠ 0 := fun h0 ↦
      hS (Fin.rev j) ((map_eq_zero_iff (algebraMap K₀ (YRat K₀ n))
        (algebraMap K₀ (YRat K₀ n)).injective).mp (congrArg Subtype.val h0))
    have hψ_mem : ψ ∈ L := by
      refine sum_mem fun r _ ↦ mul_mem (IntermediateField.algebraMap_mem L _) ?_
      have hrs := (Finset.mem_filter.mp (Finset.mem_of_mem_erase r.2)).2
      rcases lt_or_eq_of_le hrs.2 with hrk | hrk
      · refine IntermediateField.subset_adjoin ↥(fieldQ0 K₀ n) _ ⟨⟨⟨r.1, k⟩, hrk⟩, ?_, rfl⟩
        change (⟨r.1, k⟩ : PanovIdx n) < p.1; rw [panovIdx_lt_iff]
        exact Or.inr ⟨rfl, lt_of_le_of_ne hrs.1 (Finset.ne_of_mem_erase r.2).symm⟩
      · convert IntermediateField.algebraMap_mem L
          ⟨toYRat K₀ n (cornerMinor (Ymat K₀ n) k), cornerMinor_mem_fieldQ0 k⟩
        rw [hrk, minorN_self]; rfl
    refine ⟨φ, IntermediateField.algebraMap_mem L _, ψ, hψ_mem, hφ_ne, ?_⟩
    apply Subtype.ext
    change (fieldQ1 K₀ n).val (η p) = (fieldQ1 K₀ n).val (φ * ξ p + ψ)
    rw [map_add, map_mul, map_sum]
    have hη_v : (fieldQ1 K₀ n).val (η p) =
        toYRat K₀ n (invPolyP (Smat S) (Ymat K₀ n) (Fin.rev j) k) := rfl
    have hφ_v : (fieldQ1 K₀ n).val φ =
        algebraMap K₀ (YRat K₀ n) (cornerMinor S (Fin.rev j)) := rfl
    have hξ_v : (fieldQ1 K₀ n).val (ξ p) = toYRat K₀ n (minorN (Ymat K₀ n) j k) := rfl
    rw [hη_v, hφ_v, hξ_v, invPolyP_def]
    have hs_eq : Finset.univ.filter (fun r : Fin n ↦ Fin.rev (Fin.rev j) ≤ r ∧ r ≤ k) = s := by
      ext r; simp [s]
    rw [hs_eq, ← Finset.add_sum_erase s _ hj_mem, map_add, map_mul, map_sum,
      toYRat_minorM_Smat, ← Finset.sum_attach (s.erase j)]
    have hrev_self : minorM S (Fin.rev j) j = cornerMinor S (Fin.rev j) := by
      simpa using minorM_rev_self S (Fin.rev j)
    rw [hrev_self]; congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_mul, map_mul, toYRat_minorM_Smat]; rfl
  let eRev : PanovAntiStrictLower n ≃ PanovStrictUpper n :=
    { toFun := fun p ↦ ⟨⟨Fin.rev p.1.row, p.1.col⟩, p.2⟩
      invFun := fun p ↦ ⟨⟨Fin.rev p.1.row, p.1.col⟩, by simpa using p.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }
  have h1 := (Algebra.isFreeGeneratingFamily_equiv eRev).mpr (htri.isFreeGeneratingFamily hQ1_free)
  convert h1 using 1; ext p; simp [η, eRev]

/-! ### Step 4: Free Generation of `K₀(Y) / Q₁` by `{P_{ik}(Y)}` -/

private lemma step4_pY_freeGenerators
    (hY_free : Algebra.IsFreeGeneratingFamily ↥(fieldQ1 K₀ n)
      (fun p : PanovAntiStrictLower n ↦ toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col)))) :
    Algebra.IsFreeGeneratingFamily ↥(fieldQ1 K₀ n)
      (fun p : PanovAntiStrictLower n ↦
        toYRat K₀ n (invPolyP₁ (Ymat K₀ n) p.1.row p.1.col)) := by
  let ξ : PanovAntiStrictLower n → YRat K₀ n :=
    fun p ↦ toYRat K₀ n (MvPolynomial.X (p.1.row, p.1.col))
  let η : PanovAntiStrictLower n → YRat K₀ n :=
    fun p ↦ toYRat K₀ n (invPolyP₁ (Ymat K₀ n) p.1.row p.1.col)
  have htri : Algebra.IsTriangularTransform ↥(fieldQ1 K₀ n) ξ η := by
    rw [Algebra.isTriangularTransform_iff]; intro p
    set i := p.1.row; set k := p.1.col
    set L := IntermediateField.adjoin ↥(fieldQ1 K₀ n)
      (ξ '' {q : PanovAntiStrictLower n | q < p})
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ Fin.rev i ≤ j ∧ j ≤ k
    have hk_mem : k ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_lt p.2, le_rfl⟩
    obtain ⟨remM, hremM_eq, hremM_mem⟩ :=
      minorM_laplace_mem L i k p.2 fun _ _ hir hlt ↦ entry_mem_adjoin_Iio_of_row_ge p hir hlt
    let φ : YRat K₀ n := toYRat K₀ n
      ((-1) ^ (Fin.rev i).val * nextCornerMinor (Ymat K₀ n) i * cornerMinor (Ymat K₀ n) k)
    let ψ : YRat K₀ n := toYRat K₀ n (remM * cornerMinor (Ymat K₀ n) k) +
      ∑ j ∈ s.erase k,
        toYRat K₀ n (minorM (Ymat K₀ n) i j) * toYRat K₀ n (minorN (Ymat K₀ n) j k)
    have hDk_mem : toYRat K₀ n (cornerMinor (Ymat K₀ n) k) ∈ L :=
      IntermediateField.algebraMap_mem L
        ⟨_, IntermediateField.algebraMap_mem (fieldQ1 K₀ n) ⟨_, cornerMinor_mem_fieldQ0 k⟩⟩
    have hφ_mem : φ ∈ L := by
      simp only [φ, map_mul, map_pow, map_neg, map_one]
      exact mul_mem (mul_mem (pow_mem (neg_mem (one_mem L)) _)
        (IntermediateField.algebraMap_mem L
          ⟨_, IntermediateField.algebraMap_mem (fieldQ1 K₀ n)
            ⟨_, nextCornerMinor_mem_fieldQ0 i⟩⟩)) hDk_mem
    have hφ_ne : φ ≠ 0 := by
      simp only [φ]; rw [map_mul]
      exact mul_ne_zero (negOnePow_nextCornerMinor_ne_zero i) (toYRat_cornerMinor_ne_zero k)
    have hψ_mem : ψ ∈ L := by
      refine add_mem (by rw [map_mul]; exact mul_mem hremM_mem hDk_mem) (sum_mem fun j hj ↦ ?_)
      have hjk : j < k := lt_of_le_of_ne
        (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2.2 (Finset.ne_of_mem_erase hj)
      have hM_mem : toYRat K₀ n (minorM (Ymat K₀ n) i j) ∈ L := by
        rw [minorM_def]
        refine det_mem_intermediateField L _ fun a b ↦ ?_
        simp only [Matrix.submatrix_apply, Ymat_apply, mRow_apply, mCol_apply]
        refine entry_mem_adjoin_Iio_of_row_ge p
          (by change i.val ≤ i.val + a.val; omega) (Or.inl ?_)
        split_ifs with hlt
        · change b.val < k.val
          have h1 : (Fin.rev i).val < k.val := Fin.lt_def.mp p.2
          have h2 : (Fin.rev i).val = n - (i.val + 1) := Fin.val_rev i
          omega
        · exact hjk
      exact mul_mem hM_mem (IntermediateField.algebraMap_mem L
        ⟨_, minorN_mem_fieldQ1 (le_of_lt hjk)⟩)
    refine ⟨φ, hφ_mem, ψ, hψ_mem, hφ_ne, ?_⟩
    simp only [η, ξ, φ, ψ, invPolyP₁_def, invPolyP_def]
    rw [← Finset.add_sum_erase s _ hk_mem, map_add, map_mul, map_sum, minorN_self, hremM_eq]
    simp only [map_add, map_mul]; ring
  exact htri.isFreeGeneratingFamily hY_free

end StepProof

/-! ### Step 5: Main Induction Step Theorem -/

/-- Core induction step of Theorem 3.1 (`arXiv:2404.04944`, Section 3): if every lower-left corner
minor `D_k(S)` of `S ∈ Mat(n, K₀)` is nonzero, then the `n²` polynomials
`{P_{ik}(S, Y) : i' < k} ⊔ {P_{ik}(Y) : i' < k} ⊔ {D_k(Y) : 1 ≤ k ≤ n}` freely generate `K₀(Y)`
over `K₀`. -/
theorem stepGenerators_isFreeGeneratingFamily {K₀ : Type*} [Field K₀] {n : ℕ}
    (S : Matrix (Fin n) (Fin n) K₀) (hS : ∀ k : Fin n, cornerMinor S k ≠ 0) :
    Algebra.IsFreeGeneratingFamily K₀ (stepGenerators S) := by
  obtain ⟨hQ0_free, hQ1_free, hY_free⟩ := step1_tower_freeGenerators (K₀ := K₀) (n := n)
  have hOverK0 := hQ0_free.sumElim_comp
    ((step3_pS_freeGenerators S hS hQ1_free).sumElim_comp (step4_pY_freeGenerators hY_free))
  let eLower : AntiStrictLowerIdx n ≃ PanovAntiStrictLower n :=
    { toFun := fun p ↦ ⟨⟨p.1.1, p.1.2⟩, p.2⟩, invFun := fun p ↦ ⟨(p.1.row, p.1.col), p.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eIdx : StepGenIdx n ≃ (Fin n ⊕ (PanovAntiStrictLower n ⊕ PanovAntiStrictLower n)) :=
    { toFun
        | Sum.inl p => Sum.inr (Sum.inl (eLower p))
        | Sum.inr (Sum.inl p) => Sum.inr (Sum.inr (eLower p))
        | Sum.inr (Sum.inr k) => Sum.inl k
      invFun
        | Sum.inl k => Sum.inr (Sum.inr k)
        | Sum.inr (Sum.inl p) => Sum.inl (eLower.symm p)
        | Sum.inr (Sum.inr p) => Sum.inr (Sum.inl (eLower.symm p))
      left_inv := fun x ↦ by rcases x with p | (p | k) <;> rfl
      right_inv := fun x ↦ by rcases x with k | (p | p) <;> rfl }
  have hFinal := (Algebra.isFreeGeneratingFamily_equiv eIdx).mpr hOverK0
  convert hFinal using 1
  ext (p | (p | k)) <;> rfl

end Papers.arxiv_2404_04944
