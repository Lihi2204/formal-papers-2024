module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16242.GramianCriterion
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import PaperLib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Section 4.2 (Part 1): Dihedral Groups (`n` Odd and `n ≡ 2 (mod 4)`)

This module formalizes the shared conjugacy-class and rotation-sum helpers for `DihedralGroup n`,
together with the first two cases of Section 4.2 (Proposition 4.2, `\label{prop4-222}`) of
Toshiyuki Abe, *Harada's conjecture II and Gramian determinants* (`arXiv:2408.16242v1`):

1. **Odd case (`Odd n`, lines 1374–1423)**: classification of conjugacy classes of
   `DihedralGroup n`, class-sum multiplication identities `(4.2)` (`\label{eqn4-11}`), traces on
   $Z(\mathbb{C}[D_{2n}])$, the Gramian matrix `(4.3)` (`\label{eqn4-12}`),
   $\gamma(D_{2n}) = 4 n^{(n+5)/2}$, $c(D_{2n}) = 4 n^{(n+1)/2}$, and
   $h(D_{2n}) = n = |D_{2n}'|$ (`\label{eqn4-22}`).
2. **Case `n ≡ 2 (mod 4)` (`n = 2 * q`, `Odd q`, lines 1425–1437)**: explicit isomorphism
   `DihedralGroup (2 * q) ≃* Multiplicative (ZMod 2) × DihedralGroup q`, yielding
   $h(D_{4q}) = q^2 = |D_{4q}'|^2$ (`\label{eqn4-15}`).

The `n = 4 * q` (`q ≥ 2`) central-quotient and faithful-character invariants are formalized in
`Papers.«arxiv-2408.16242».DihedralCore`, which re-exports this module.

## Main declarations

* `Papers.«arxiv-2408.16242».gammaVal_dihedralGroup_of_odd`,
  `Papers.«arxiv-2408.16242».cVal_dihedralGroup_of_odd`,
  `Papers.«arxiv-2408.16242».haradaNumber_dihedralGroup_of_odd`,
  `Papers.«arxiv-2408.16242».haradaNumber_dihedralGroup_of_odd_eq_card_commutator`:
  Proposition 4.2 (odd case, `\label{eqn4-22}`).
* `Papers.«arxiv-2408.16242».dihedralMulEquivProdOfOdd`,
  `Papers.«arxiv-2408.16242».haradaNumber_dihedralGroup_two_mul_of_odd`,
  `Papers.«arxiv-2408.16242».haradaNumber_dihedralGroup_two_mul_of_odd_eq_card_commutator`:
  Proposition 4.2 (`n ≡ 2 (mod 4)` case, `\label{eqn4-15}`).

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`), Section 4.2 (lines 1350–1437):
  * Equations `(4.2)` (`\label{eqn4-11}`), `(4.3)` (`\label{eqn4-12}`), `(4.4)` (`\label{eqn4-22}`):
    odd dihedral case.
  * Equation `(4.5)` (`\label{eqn4-15}`): `n ≡ 2 (mod 4)` case.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix

/-! ### Shared `ZMod` and conjugacy helpers for `DihedralGroup n` -/

section DihedralHelpers

/-- A positive natural number strictly below `n` is nonzero in `ZMod n`. -/
theorem zmod_natCast_ne_zero {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have := Nat.eq_zero_of_dvd_of_lt ((ZMod.natCast_eq_zero_iff k n).mp h) hkn
  omega

private theorem zmod_natCast_add_ne_zero {n a b : ℕ} (hpos : 0 < a + b) (hlt : a + b < n) :
    (a : ZMod n) + (b : ZMod n) ≠ 0 := by
  rw [← Nat.cast_add]; exact zmod_natCast_ne_zero hpos hlt

/-- If `0 < k` and `2 * k < n`, then `k ≠ -k` in `ZMod n`. -/
theorem zmod_natCast_ne_neg {n k : ℕ} (hk0 : 0 < k) (hk2 : 2 * k < n) :
    (k : ZMod n) ≠ -(k : ZMod n) := by
  intro h
  have h2 : (k : ZMod n) + (k : ZMod n) = 0 := add_eq_zero_iff_eq_neg.mpr h
  exact zmod_natCast_add_ne_zero (by omega) (by omega) h2

/-- Natural numbers strictly below `n` embed injectively into `ZMod n`. -/
theorem zmod_natCast_injOn {n a b : ℕ} (ha : a < n) (hb : b < n)
    (h : (a : ZMod n) = (b : ZMod n)) : a = b := by
  have : NeZero n := ⟨by omega⟩
  have hv := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

/-- Two rotations `r i` and `r j` in `DihedralGroup n` are conjugate iff `j = ± i`. -/
theorem dihedral_isConj_r_iff {n : ℕ} (i j : ZMod n) :
    IsConj (DihedralGroup.r i) (DihedralGroup.r j) ↔ j = i ∨ j = -i := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    cases g with
    | r a =>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.inv_r, add_neg_cancel_comm] at hg
      exact Or.inl (DihedralGroup.r.inj hg).symm
    | sr a =>
      simp only [DihedralGroup.sr_mul_r, DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr,
        sub_add_cancel_left] at hg
      exact Or.inr (DihedralGroup.r.inj hg).symm
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨DihedralGroup.sr 0, by simp⟩

/-- No rotation is conjugate to a reflection in `DihedralGroup n`. -/
theorem dihedral_not_isConj_r_sr {n : ℕ} (i j : ZMod n) :
    ¬ IsConj (DihedralGroup.r i) (DihedralGroup.sr j) := by
  rw [isConj_iff]
  rintro ⟨g, hg⟩
  cases g <;> simp at hg

/-- Two reflections `sr i` and `sr j` in `DihedralGroup n` are conjugate iff `j - i ∈ 2 ZMod n`. -/
theorem dihedral_isConj_sr_iff {n : ℕ} (i j : ZMod n) :
    IsConj (DihedralGroup.sr i) (DihedralGroup.sr j) ↔ ∃ k : ZMod n, j = i + 2 * k := by
  rw [isConj_iff]
  constructor
  · rintro ⟨g, hg⟩
    cases g with
    | r a =>
      simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, DihedralGroup.sr_mul_r] at hg
      exact ⟨-a, by rw [← DihedralGroup.sr.inj hg]; ring⟩
    | sr a =>
      simp only [DihedralGroup.sr_mul_sr, DihedralGroup.inv_sr, DihedralGroup.r_mul_sr] at hg
      exact ⟨a - i, by rw [← DihedralGroup.sr.inj hg]; ring⟩
  · rintro ⟨k, rfl⟩
    refine ⟨DihedralGroup.r (-k), ?_⟩
    simp only [DihedralGroup.r_mul_sr, DihedralGroup.inv_r, neg_neg, DihedralGroup.sr_mul_r]
    congr 1; ring

/-- Every conjugacy class of `DihedralGroup n` is self-inverse (`C⁻¹ = C`). -/
theorem dihedral_conjClass_inv (n : ℕ) (C : ConjClasses (DihedralGroup n)) : C⁻¹ = C := by
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  rw [ConjClasses.inv_mk, ConjClasses.mk_eq_mk_iff_isConj]
  cases g with
  | r i => rw [DihedralGroup.inv_r, dihedral_isConj_r_iff]; exact Or.inr (neg_neg i).symm
  | sr i => rw [DihedralGroup.inv_sr]

/-- The two-element rotation sum `[r i] + [r (-i)]` in `ℂ[DihedralGroup n]`. -/
noncomputable def twoRot (n : ℕ) (i : ZMod n) : MonoidAlgebra ℂ (DihedralGroup n) :=
  MonoidAlgebra.of ℂ (DihedralGroup n) (DihedralGroup.r i) +
    MonoidAlgebra.of ℂ (DihedralGroup n) (DihedralGroup.r (-i))

/-- Definitional unfolding for `twoRot`. -/
theorem twoRot_def (n : ℕ) (i : ZMod n) :
    twoRot n i =
      MonoidAlgebra.of ℂ (DihedralGroup n) (DihedralGroup.r i) +
        MonoidAlgebra.of ℂ (DihedralGroup n) (DihedralGroup.r (-i)) :=
  (rfl)

/-- `twoRot n 0 = 2 • [r 0]`. -/
theorem twoRot_zero (n : ℕ) :
    twoRot n 0 = (2 : ℂ) • MonoidAlgebra.of ℂ (DihedralGroup n) (DihedralGroup.r 0) := by
  simp [twoRot_def, two_smul]

/-- `twoRot n` is even in `i`: `twoRot n (-i) = twoRot n i`. -/
theorem twoRot_neg (n : ℕ) (i : ZMod n) : twoRot n (-i) = twoRot n i := by
  simp [twoRot_def, add_comm]

/-- Product-to-sum identity for `twoRot` in `ℂ[DihedralGroup n]`. -/
theorem twoRot_mul_twoRot (n : ℕ) (i j : ZMod n) :
    twoRot n i * twoRot n j = twoRot n (i + j) + twoRot n (i - j) := by
  simp only [twoRot_def, mul_add, add_mul, ← map_mul, DihedralGroup.r_mul_r]
  have h1 : -i + -j = -(i + j) := by ring
  have h2 : -i + j = -(i - j) := by ring
  have h3 : i + -j = i - j := by ring
  rw [h1, h2, h3]; abel

/-- Class sum of a central rotation `r i` (`i = -i`). -/
theorem classSum_r_eq_of_eq_neg {n : ℕ} [NeZero n] {i : ZMod n} (hi : i = -i) :
    TauCeti.classSum ℂ (ConjClasses.mk (DihedralGroup.r i)) =
      MonoidAlgebra.of ℂ (DihedralGroup n) (DihedralGroup.r i) := by
  ext g
  rw [TauCeti.classSum_coeff, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  cases g with
  | r j =>
    have hiff : ConjClasses.mk (DihedralGroup.r j) = ConjClasses.mk (DihedralGroup.r i) ↔
        DihedralGroup.r i = DihedralGroup.r j := by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, dihedral_isConj_r_iff, ← hi, or_self,
        DihedralGroup.r.injEq, eq_comm]
    simp only [hiff]
  | sr j =>
    have hne : ConjClasses.mk (DihedralGroup.sr j) ≠ ConjClasses.mk (DihedralGroup.r i) := by
      rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
      exact dihedral_not_isConj_r_sr i j
    simp [hne]

/-- Class sum of a non-central rotation `r i` (`i ≠ -i`) equals `twoRot n i`. -/
theorem classSum_r_eq_twoRot {n : ℕ} [NeZero n] {i : ZMod n} (hi : i ≠ -i) :
    TauCeti.classSum ℂ (ConjClasses.mk (DihedralGroup.r i)) = twoRot n i := by
  ext g
  rw [TauCeti.classSum_coeff, twoRot_def, MonoidAlgebra.coeff_add, Finsupp.add_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single,
    MonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
  cases g with
  | r j =>
    have hiff : ConjClasses.mk (DihedralGroup.r j) = ConjClasses.mk (DihedralGroup.r i) ↔
        j = i ∨ j = -i := by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, dihedral_isConj_r_iff]
    by_cases h1 : j = i
    · subst h1
      have h2 : -j ≠ j := fun h ↦ hi h.symm
      simp [h2]
    · by_cases h2 : j = -i
      · subst h2
        have hm : ConjClasses.mk (DihedralGroup.r (-i)) = ConjClasses.mk (DihedralGroup.r i) :=
          hiff.mpr (Or.inr rfl)
        simp [hm, hi]
      · have hm : ConjClasses.mk (DihedralGroup.r j) ≠ ConjClasses.mk (DihedralGroup.r i) := by
          rw [ne_eq, hiff]; exact not_or.mpr ⟨h1, h2⟩
        simp [hm, Ne.symm h1, Ne.symm h2]
  | sr j =>
    have hne : ConjClasses.mk (DihedralGroup.sr j) ≠ ConjClasses.mk (DihedralGroup.r i) := by
      rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
      exact dihedral_not_isConj_r_sr i j
    simp [hne]

/-- Conjugacy class size of a central rotation `r i` (`i = -i`) is `1`. -/
theorem card_conjClass_r_of_eq_neg {n : ℕ} {i : ZMod n} (hi : i = -i) :
    Nat.card (ConjClasses.mk (DihedralGroup.r i)).carrier = 1 := by
  have heq : (ConjClasses.mk (DihedralGroup.r i)).carrier = {DihedralGroup.r i} := by
    ext g
    simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_singleton_iff]
    cases g with
    | r j =>
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, dihedral_isConj_r_iff, ← hi, or_self,
        DihedralGroup.r.injEq]
    | sr j =>
      have hne : ConjClasses.mk (DihedralGroup.sr j) ≠ ConjClasses.mk (DihedralGroup.r i) := by
        rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
        exact dihedral_not_isConj_r_sr i j
      simp [hne]
  rw [heq, Nat.card_unique]

/-- Conjugacy class size of a non-central rotation `r i` (`i ≠ -i`) is `2`. -/
theorem card_conjClass_r_of_ne_neg {n : ℕ} {i : ZMod n} (hi : i ≠ -i) :
    Nat.card (ConjClasses.mk (DihedralGroup.r i)).carrier = 2 := by
  have heq : (ConjClasses.mk (DihedralGroup.r i)).carrier =
      {DihedralGroup.r i, DihedralGroup.r (-i)} := by
    ext g
    simp only [ConjClasses.mem_carrier_iff_mk_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    cases g with
    | r j =>
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, dihedral_isConj_r_iff,
        DihedralGroup.r.injEq, DihedralGroup.r.injEq]
    | sr j =>
      have hne : ConjClasses.mk (DihedralGroup.sr j) ≠ ConjClasses.mk (DihedralGroup.r i) := by
        rw [ne_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm]
        exact dihedral_not_isConj_r_sr i j
      simp [hne]
  rw [heq]
  have hne : DihedralGroup.r i ≠ DihedralGroup.r (-i) := fun h ↦ hi (DihedralGroup.r.inj h)
  let e : ({DihedralGroup.r i, DihedralGroup.r (-i)} : Set (DihedralGroup n)) ≃ Bool :=
    { toFun := fun x ↦ decide (x.1 = DihedralGroup.r i)
      invFun := fun b ↦ if b then ⟨DihedralGroup.r i, Or.inl rfl⟩
        else ⟨DihedralGroup.r (-i), Or.inr rfl⟩
      left_inv := fun ⟨x, hx⟩ ↦ by rcases hx with rfl | rfl <;> simp [hne.symm]
      right_inv := fun b ↦ by cases b <;> simp [hne.symm] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

end DihedralHelpers

/-! ### Determinant helper for the odd-dihedral Gramian matrix `(4.3)` -/

section OddDetHelper

private theorem det_oddGramBlock (m : ℕ) :
    let n : ℂ := ((2 * m + 1 : ℕ) : ℂ)
    (Matrix.of fun i j : Unit ⊕ Fin m ↦
      match i, j with
      | Sum.inl (), Sum.inl () => ((m + 2 : ℕ) : ℂ)
      | Sum.inl (), Sum.inr _ => (3 : ℂ)
      | Sum.inr _, Sum.inl () => (3 : ℂ)
      | Sum.inr a, Sum.inr b => if a = b then n + 6 else 6).det =
      2 * n ^ (m + 1) := by
  intro n
  let M : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ :=
    Matrix.of fun i j ↦
      match i, j with
      | Sum.inl (), Sum.inl () => ((m + 2 : ℕ) : ℂ)
      | Sum.inl (), Sum.inr _ => (3 : ℂ)
      | Sum.inr _, Sum.inl () => (3 : ℂ)
      | Sum.inr a, Sum.inr b => if a = b then n + 6 else 6
  let L : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 (Matrix.of fun _ _ ↦ (-2 : ℂ)) 1
  have hdetL : L.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hn_ne : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hLM : L * M = Matrix.fromBlocks
      (Matrix.of fun _ _ : Unit ↦ ((m + 2 : ℕ) : ℂ))
      (Matrix.of fun (_ : Unit) (_ : Fin m) ↦ (3 : ℂ))
      (Matrix.of fun (_ : Fin m) (_ : Unit) ↦ (-n : ℂ))
      (Matrix.diagonal fun _ : Fin m ↦ n) := by
    ext (⟨⟩ | a) (⟨⟩ | b)
    · simp [L, M, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp [L, M, Matrix.mul_apply, Fintype.sum_sum_type]
    · simp only [L, M, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      dsimp only [n]; push_cast; ring
    · simp only [L, M, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, Matrix.one_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        Matrix.diagonal_apply]
      by_cases hab : a = b <;> simp [hab] <;> ring
  let U : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ :=
    Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) (Matrix.of fun _ _ ↦ (-3 / n : ℂ)) 0 1
  have hdetU : U.det = 1 := by
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, Matrix.det_one, mul_one]
  have hULM : U * (L * M) = Matrix.fromBlocks
      (Matrix.of fun _ _ : Unit ↦ 2 * n)
      (0 : Matrix Unit (Fin m) ℂ)
      (Matrix.of fun (_ : Fin m) (_ : Unit) ↦ (-n : ℂ))
      (Matrix.diagonal fun _ : Fin m ↦ n) := by
    rw [hLM]
    ext (⟨⟩ | a) (⟨⟩ | b)
    · simp only [U, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, Matrix.one_apply, ↓reduceIte, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_unit, Fintype.card_fin, nsmul_eq_mul, Nat.cast_one]
      have hcancel : (m : ℂ) * (-3 / n * -n) = 3 * (m : ℂ) := by field_simp [hn_ne]
      rw [hcancel]
      dsimp only [n]; push_cast; ring
    · simp only [U, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_unique,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.one_apply, ↓reduceIte, one_mul, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, Matrix.zero_apply]
      field_simp [hn_ne]; ring
    · simp [U, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · simp [U, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.diagonal_apply, Matrix.one_apply]
  have hdet : (U * (L * M)).det = M.det := by
    rw [Matrix.det_mul, Matrix.det_mul, hdetU, hdetL, one_mul, one_mul]
  rw [← hdet, hULM, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, Matrix.of_apply]
  ring

end OddDetHelper

/-! ### Case 1: Odd dihedral groups (`Odd n`) -/

section OddDihedral

private theorem zmod_isUnit_two_of_odd {n : ℕ} (hn : Odd n) : IsUnit (2 : ZMod n) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  exact (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr hn)

private theorem zmod_eq_neg_iff_zero_of_odd {n : ℕ} (hn : Odd n) (i : ZMod n) :
    i = -i ↔ i = 0 := by
  constructor
  · intro h
    have h2 : i * (2 : ZMod n) = 0 := by
      rw [mul_two]; exact add_eq_zero_iff_eq_neg.mpr h
    exact (zmod_isUnit_two_of_odd hn).mul_left_eq_zero.mp h2
  · rintro rfl; simp

private theorem zmod_exists_two_mul_of_odd {n : ℕ} (hn : Odd n) (d : ZMod n) :
    ∃ k : ZMod n, 2 * k = d := by
  obtain ⟨u, hu⟩ := zmod_isUnit_two_of_odd hn
  refine ⟨(u⁻¹ : (ZMod n)ˣ) * d, ?_⟩
  rw [← hu, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

private abbrev OddIdx (m : ℕ) : Type := (Unit ⊕ Fin m) ⊕ Unit

private def oddClass (m : ℕ) : OddIdx m → ConjClasses (DihedralGroup (2 * m + 1))
  | Sum.inl (Sum.inl ()) => ConjClasses.mk (DihedralGroup.r 0)
  | Sum.inl (Sum.inr a) => ConjClasses.mk (DihedralGroup.r ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)))
  | Sum.inr () => ConjClasses.mk (DihedralGroup.sr 0)

private def oddRotIdx (m : ℕ) (a : ZMod (2 * m + 1)) : Unit ⊕ Fin m :=
  if h0 : a.val = 0 then Sum.inl ()
  else if hle : a.val ≤ m then Sum.inr ⟨a.val - 1, by omega⟩
  else Sum.inr ⟨2 * m - a.val, by have := a.val_lt; omega⟩

private theorem oddClass_oddRotIdx (m : ℕ) (a : ZMod (2 * m + 1)) :
    oddClass m (Sum.inl (oddRotIdx m a)) = ConjClasses.mk (DihedralGroup.r a) := by
  dsimp only [oddRotIdx]
  split_ifs with h0 hle
  · have ha0 : a = 0 := by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]
    rw [ha0]; rfl
  · simp only [oddClass]
    rw [show a.val - 1 + 1 = a.val by omega, ZMod.natCast_zmod_val]
  · simp only [oddClass, ConjClasses.mk_eq_mk_iff_isConj, dihedral_isConj_r_iff]
    right
    have ha : a.val < 2 * m + 1 := a.val_lt
    rw [show 2 * m - a.val + 1 = 2 * m + 1 - a.val by omega, Nat.cast_sub (by omega),
      ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, neg_neg]

private theorem oddClass_bijective (m : ℕ) : Function.Bijective (oddClass m) := by
  have hn : Odd (2 * m + 1) := ⟨m, rfl⟩
  constructor
  · intro x y hxy
    rcases x with (⟨⟩ | a) | ⟨⟩ <;> rcases y with (⟨⟩ | b) | ⟨⟩
    · rfl
    · exfalso
      simp only [oddClass, ConjClasses.mk_eq_mk_iff_isConj, dihedral_isConj_r_iff, neg_zero,
        or_self] at hxy
      exact zmod_natCast_ne_zero (by omega) (by omega) hxy
    · exact absurd (ConjClasses.mk_eq_mk_iff_isConj.mp hxy) (dihedral_not_isConj_r_sr _ _)
    · exfalso
      simp only [oddClass, ConjClasses.mk_eq_mk_iff_isConj, dihedral_isConj_r_iff] at hxy
      rcases hxy with h | h
      · exact zmod_natCast_ne_zero (by omega) (by omega) h.symm
      · exact zmod_natCast_ne_zero (by omega) (by omega) (neg_eq_zero.mp h.symm)
    · simp only [oddClass, ConjClasses.mk_eq_mk_iff_isConj, dihedral_isConj_r_iff] at hxy
      rcases hxy with h | h
      · have heq := zmod_natCast_injOn (by omega) (by omega) h
        exact congrArg (Sum.inl ∘ Sum.inr) (Fin.ext (by omega))
      · exact absurd (add_eq_zero_iff_eq_neg.mpr h)
          (zmod_natCast_add_ne_zero (by omega) (by omega))
    · exact absurd (ConjClasses.mk_eq_mk_iff_isConj.mp hxy) (dihedral_not_isConj_r_sr _ _)
    · exact absurd (isConj_comm.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy))
        (dihedral_not_isConj_r_sr _ _)
    · exact absurd (isConj_comm.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hxy))
        (dihedral_not_isConj_r_sr _ _)
    · rfl
  · intro C
    obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
    cases g with
    | r a => exact ⟨Sum.inl (oddRotIdx m a), oddClass_oddRotIdx m a⟩
    | sr a =>
      refine ⟨Sum.inr (), ?_⟩
      simp only [oddClass, ConjClasses.mk_eq_mk_iff_isConj, dihedral_isConj_sr_iff]
      obtain ⟨k, hk⟩ := zmod_exists_two_mul_of_odd hn a
      exact ⟨k, by rw [zero_add, hk]⟩

private noncomputable def oddClassEquiv (m : ℕ) :
    OddIdx m ≃ ConjClasses (DihedralGroup (2 * m + 1)) :=
  Equiv.ofBijective (oddClass m) (oddClass_bijective m)

private theorem oddRotIdx_eq_inr_iff (m : ℕ) (z : ZMod (2 * m + 1)) (b : Fin m) :
    oddRotIdx m z = Sum.inr b ↔
      z = ((b.1 + 1 : ℕ) : ZMod (2 * m + 1)) ∨ z = -((b.1 + 1 : ℕ) : ZMod (2 * m + 1)) := by
  constructor
  · intro h
    have hc := congrArg (fun x ↦ oddClass m (Sum.inl x)) h
    rwa [oddClass_oddRotIdx m z, oddClass, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      dihedral_isConj_r_iff] at hc
  · intro h
    apply Sum.inl.inj
    apply (oddClass_bijective m).1
    rw [oddClass_oddRotIdx m z, oddClass, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      dihedral_isConj_r_iff]
    exact h

private theorem oddRotIdx_eq_inl_iff (m : ℕ) (z : ZMod (2 * m + 1)) :
    oddRotIdx m z = Sum.inl () ↔ z = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun x ↦ oddClass m (Sum.inl x)) h
    rw [oddClass_oddRotIdx m z, oddClass, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
      dihedral_isConj_r_iff, neg_zero, or_self] at hc
    exact hc
  · rintro rfl; simp [oddRotIdx]

private theorem oddClass_zero_eq_one (m : ℕ) :
    TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inl ()))) = 1 := by
  apply Subtype.ext
  have h0 : (0 : ZMod (2 * m + 1)) = -(0 : ZMod (2 * m + 1)) := by simp
  rw [TauCeti.classSumCenter_coe, OneMemClass.coe_one, oddClass, classSum_r_eq_of_eq_neg h0,
    DihedralGroup.r_zero, map_one]

private theorem odd_val_ne_neg (m : ℕ) (a : Fin m) :
    ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) ≠ -((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) :=
  zmod_natCast_ne_neg (by omega) (by omega)

private theorem classSum_odd_sr (m : ℕ) :
    TauCeti.classSum ℂ (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))) =
      ∑ a : ZMod (2 * m + 1),
        MonoidAlgebra.of ℂ (DihedralGroup (2 * m + 1)) (DihedralGroup.sr a) := by
  ext g
  rw [TauCeti.classSum_coeff, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp_rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  cases g with
  | r j =>
    have h1 : ConjClasses.mk (DihedralGroup.r j) ≠
        ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1))) := fun h ↦
      dihedral_not_isConj_r_sr j 0 (ConjClasses.mk_eq_mk_iff_isConj.mp h)
    simp [h1]
  | sr j =>
    have hconj : ConjClasses.mk (DihedralGroup.sr j) =
        ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1))) := by
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, dihedral_isConj_sr_iff]
      obtain ⟨k, hk⟩ := zmod_exists_two_mul_of_odd ⟨m, rfl⟩ j
      exact ⟨k, by rw [zero_add, hk]⟩
    simp [hconj]

private theorem card_odd_sr (m : ℕ) :
    Nat.card (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))).carrier = 2 * m + 1 := by
  let e : (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))).carrier ≃ ZMod (2 * m + 1) :=
    { toFun := fun ⟨g, hg⟩ ↦
        match g, hg with
        | DihedralGroup.sr a, _ => a
        | DihedralGroup.r a, hg => False.elim (dihedral_not_isConj_r_sr a 0
            (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hg)))
      invFun := fun a ↦ ⟨DihedralGroup.sr a, by
        rw [ConjClasses.mem_carrier_iff_mk_eq, ConjClasses.mk_eq_mk_iff_isConj, isConj_comm,
          dihedral_isConj_sr_iff]
        obtain ⟨k, hk⟩ := zmod_exists_two_mul_of_odd ⟨m, rfl⟩ a
        exact ⟨k, by rw [zero_add, hk]⟩⟩
      left_inv := fun ⟨g, hg⟩ ↦ by
        cases g with
        | r a => exact False.elim (dihedral_not_isConj_r_sr a 0
            (ConjClasses.mk_eq_mk_iff_isConj.mp (ConjClasses.mem_carrier_iff_mk_eq.mp hg)))
        | sr a => rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_zmod]

private theorem odd_classSum_sr_mul_r (m : ℕ) (j : ZMod (2 * m + 1)) :
    TauCeti.classSum ℂ (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))) *
        MonoidAlgebra.of ℂ (DihedralGroup (2 * m + 1)) (DihedralGroup.r j) =
      TauCeti.classSum ℂ (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))) := by
  rw [classSum_odd_sr m, Finset.sum_mul]
  simp_rw [← map_mul, DihedralGroup.sr_mul_r]
  exact Fintype.sum_equiv (Equiv.addRight j) _ _ fun _ ↦ rfl

private theorem odd_classSum_sr_mul_sr_center (m : ℕ) :
    TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) *
        TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) =
      ((2 * m + 1 : ℕ) : ℂ) •
        ∑ x : Unit ⊕ Fin m, TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl x)) := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum,
    TauCeti.classSumCenter_coe, oddClass]
  simp only [TauCeti.classSumCenter_coe]
  have h1 : TauCeti.classSum ℂ (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))) *
      TauCeti.classSum ℂ (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))) =
      ((2 * m + 1 : ℕ) : ℂ) •
        ∑ a : ZMod (2 * m + 1),
          MonoidAlgebra.of ℂ (DihedralGroup (2 * m + 1)) (DihedralGroup.r a) := by
    rw [classSum_odd_sr m, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← map_mul, DihedralGroup.sr_mul_sr]
    have hinner : ∀ x : ZMod (2 * m + 1),
        ∑ y : ZMod (2 * m + 1),
            MonoidAlgebra.of ℂ (DihedralGroup (2 * m + 1)) (DihedralGroup.r (y - x)) =
          ∑ a : ZMod (2 * m + 1),
            MonoidAlgebra.of ℂ (DihedralGroup (2 * m + 1)) (DihedralGroup.r a) := fun x ↦
      Fintype.sum_equiv (Equiv.subRight x) _ _ fun _ ↦ rfl
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, ZMod.card, Nat.cast_smul_eq_nsmul]
  rw [h1]; congr 1; ext g
  rw [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_apply']
  simp_rw [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
    TauCeti.classSum_coeff]
  cases g with
  | sr j =>
    have h0 : ∀ x : Unit ⊕ Fin m,
        ConjClasses.mk (DihedralGroup.sr j) ≠ oddClass m (Sum.inl x) := fun x h ↦ by
      rcases x with ⟨⟩ | a <;>
        exact dihedral_not_isConj_r_sr _ _ (isConj_comm.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h))
    simp [h0]
  | r j =>
    obtain ⟨idx, hidx⟩ := (oddClass_bijective m).2 (ConjClasses.mk (DihedralGroup.r j))
    rcases idx with x₀ | ⟨⟩
    · rw [Finset.sum_eq_single j (fun b _ hb ↦ by simp [hb]) (by simp), Finset.sum_eq_single x₀]
      · simp [hidx]
      · intro x _ hx
        have hne : ConjClasses.mk (DihedralGroup.r j) ≠ oddClass m (Sum.inl x) := fun h ↦
          hx (Sum.inl.inj ((oddClass_bijective m).1 (hidx.trans h))).symm
        simp [hne]
      · simp
    · exact absurd (ConjClasses.mk_eq_mk_iff_isConj.mp hidx).symm (dihedral_not_isConj_r_sr j 0)

private theorem odd_classSum_mul_rot (m : ℕ) (a b : Fin m) :
    TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) *
        TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr b))) =
      TauCeti.classSumCenter (k := ℂ)
        (oddClass m (Sum.inl (oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) +
          ((b.1 + 1 : ℕ) : ZMod (2 * m + 1)))))) +
      (if a = b then (2 : ℂ) • TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inl ())))
        else TauCeti.classSumCenter (k := ℂ)
          (oddClass m (Sum.inl (oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) -
            ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))))))) := by
  have hplus_ne :
      ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) + ((b.1 + 1 : ℕ) : ZMod (2 * m + 1)) ≠
        -(((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) + ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) := by
    rw [ne_eq, zmod_eq_neg_iff_zero_of_odd ⟨m, rfl⟩]
    exact zmod_natCast_add_ne_zero (by omega) (by omega)
  apply Subtype.ext
  have hcoeA : (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) :
      MonoidAlgebra ℂ (DihedralGroup (2 * m + 1))) =
      twoRot (2 * m + 1) ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) := by
    rw [TauCeti.classSumCenter_coe, oddClass, classSum_r_eq_twoRot (odd_val_ne_neg m a)]
  have hcoeB : (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr b))) :
      MonoidAlgebra ℂ (DihedralGroup (2 * m + 1))) =
      twoRot (2 * m + 1) ((b.1 + 1 : ℕ) : ZMod (2 * m + 1)) := by
    rw [TauCeti.classSumCenter_coe, oddClass, classSum_r_eq_twoRot (odd_val_ne_neg m b)]
  rw [MulMemClass.coe_mul, AddMemClass.coe_add, hcoeA, hcoeB, twoRot_mul_twoRot,
    TauCeti.classSumCenter_coe, oddClass_oddRotIdx, classSum_r_eq_twoRot hplus_ne]
  congr 1
  by_cases hab : a = b
  · subst hab
    have h0 : (0 : ZMod (2 * m + 1)) = -(0 : ZMod (2 * m + 1)) := by simp
    simp only [↓reduceIte, SetLike.val_smul, TauCeti.classSumCenter_coe, sub_self, twoRot_zero,
      oddClass, classSum_r_eq_of_eq_neg h0]
  · simp only [hab, ↓reduceIte]
    have hminus_ne :
        ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) - ((b.1 + 1 : ℕ) : ZMod (2 * m + 1)) ≠
          -(((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) - ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) := by
      rw [ne_eq, zmod_eq_neg_iff_zero_of_odd ⟨m, rfl⟩, sub_eq_zero]
      intro h0
      exact hab (Fin.ext (by have := zmod_natCast_injOn (by omega) (by omega) h0; omega))
    rw [TauCeti.classSumCenter_coe, oddClass_oddRotIdx, classSum_r_eq_twoRot hminus_ne]

private theorem odd_classSum_mul_sr_rot (m : ℕ) (a : Fin m) :
    TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) *
        TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) =
      (2 : ℂ) • TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) := by
  have hcomm : TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) *
      TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) =
      TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) *
      TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) := mul_comm _ _
  rw [hcomm]
  apply Subtype.ext
  have hcoeA : (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) :
      MonoidAlgebra ℂ (DihedralGroup (2 * m + 1))) =
      twoRot (2 * m + 1) ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) := by
    rw [TauCeti.classSumCenter_coe, oddClass, classSum_r_eq_twoRot (odd_val_ne_neg m a)]
  have hcoeSR : (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) :
      MonoidAlgebra ℂ (DihedralGroup (2 * m + 1))) =
      TauCeti.classSum ℂ (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))) := by
    rw [TauCeti.classSumCenter_coe]; rfl
  rw [MulMemClass.coe_mul, SetLike.val_smul, hcoeSR, hcoeA, twoRot_def, mul_add,
    odd_classSum_sr_mul_r m _, odd_classSum_sr_mul_r m _, two_smul]

private theorem odd_existsUnique_half (m : ℕ) (a : Fin m) :
    ∃! b : Fin m,
      oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) + ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) =
          Sum.inr b ∨
        (a ≠ b ∧ oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) -
          ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) = Sum.inr b) := by
  let α : ZMod (2 * m + 1) := ((a.1 + 1 : ℕ) : ZMod (2 * m + 1))
  have hα0 : α ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
  obtain ⟨k, hk⟩ := zmod_exists_two_mul_of_odd ⟨m, rfl⟩ α
  have hk0 : k ≠ 0 := fun h ↦ hα0 (by rw [← hk, h, mul_zero])
  have h2u : IsUnit (2 : ZMod (2 * m + 1)) := zmod_isUnit_two_of_odd ⟨m, rfl⟩
  have hiff : ∀ b : Fin m,
      (oddRotIdx m (α + ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) = Sum.inr b ∨
        (a ≠ b ∧ oddRotIdx m (α - ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) = Sum.inr b)) ↔
      oddRotIdx m k = Sum.inr b := fun b ↦ by
    let β : ZMod (2 * m + 1) := ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))
    have hβ0 : β ≠ 0 := zmod_natCast_ne_zero (by omega) (by omega)
    rw [oddRotIdx_eq_inr_iff, oddRotIdx_eq_inr_iff, oddRotIdx_eq_inr_iff]
    constructor
    · rintro ((h | h) | ⟨_, h | h⟩)
      · exact absurd (by linear_combination h) hα0
      · right; exact h2u.mul_left_cancel (by rw [hk]; linear_combination h)
      · left; exact h2u.mul_left_cancel (by rw [hk]; linear_combination h)
      · exact absurd (by linear_combination h) hα0
    · rintro (rfl | rfl)
      · right
        have hne : a ≠ b := by
          rintro rfl
          have hβ : α = β := rfl
          exact hβ0 (by linear_combination hk + hβ)
        exact ⟨hne, Or.inl (by linear_combination -hk)⟩
      · left; right; linear_combination -hk
  cases h : oddRotIdx m k with
  | inl u => exact absurd ((oddRotIdx_eq_inl_iff m k).mp h) hk0
  | inr b₀ => exact ⟨b₀, (hiff b₀).mpr h, fun b hb ↦ Sum.inr.inj (((hiff b).mp hb).symm.trans h)⟩

private theorem odd_trace_classSum (m : ℕ) (x : OddIdx m) :
    LinearMap.trace ℂ (Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup (2 * m + 1))))
      (Algebra.lmul ℂ _ (TauCeti.classSumCenter (k := ℂ) (oddClass m x))) =
      match x with
      | Sum.inl (Sum.inl ()) => ((m + 2 : ℕ) : ℂ)
      | Sum.inl (Sum.inr _) => 3
      | Sum.inr () => 0 := by
  let b : Module.Basis (OddIdx m) ℂ
      (Subalgebra.center ℂ (MonoidAlgebra ℂ (DihedralGroup (2 * m + 1)))) :=
    (TauCeti.classSumBasis (k := ℂ) (G := DihedralGroup (2 * m + 1))).reindex (oddClassEquiv m).symm
  have hb : ∀ y : OddIdx m, b y = TauCeti.classSumCenter (k := ℂ) (oddClass m y) := fun y ↦ by
    simp [b, oddClassEquiv, TauCeti.classSumBasis_apply]
  have hrepr : ∀ y z : OddIdx m,
      b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m y)) z = if y = z then 1 else 0 :=
    fun y z ↦ by rw [← hb y, Module.Basis.repr_self, Finsupp.single_apply]
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  have hdiag : ∀ y : OddIdx m,
      Matrix.diag (LinearMap.toMatrix b b (Algebra.lmul ℂ _
        (TauCeti.classSumCenter (k := ℂ) (oddClass m x)))) y =
      b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m x) *
        TauCeti.classSumCenter (k := ℂ) (oddClass m y)) y := fun y ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hb y]; rfl
  simp_rw [hdiag]
  rcases x with (⟨⟩ | a) | ⟨⟩
  · have h1 : ∀ y : OddIdx m,
        b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inl ()))) *
          TauCeti.classSumCenter (k := ℂ) (oddClass m y)) y = 1 := fun y ↦ by
      rw [oddClass_zero_eq_one m, one_mul, hrepr]; simp
    simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    push_cast; ring
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
    have h0 : b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) *
        TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inl ()))))
        (Sum.inl (Sum.inl ())) = 0 := by
      rw [oddClass_zero_eq_one m, mul_one, hrepr]; simp
    have hsr : b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) *
        TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ()))) (Sum.inr ()) = 2 := by
      rw [odd_classSum_mul_sr_rot m a, map_smul, Finsupp.smul_apply, hrepr]
      simp
    obtain ⟨j₀, hj₀, huniq⟩ := odd_existsUnique_half m a
    have hrot : ∀ j : Fin m,
        b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))) *
          TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr j))))
          (Sum.inl (Sum.inr j)) = if j = j₀ then 1 else 0 := fun j ↦ by
      rw [odd_classSum_mul_rot m a j, map_add, Finsupp.add_apply, hrepr]
      let P : Prop := oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) +
        ((j.1 + 1 : ℕ) : ZMod (2 * m + 1))) = Sum.inr j
      let Q : Prop := a ≠ j ∧ oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) -
        ((j.1 + 1 : ℕ) : ZMod (2 * m + 1))) = Sum.inr j
      have ht1 : (if Sum.inl (oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) +
            ((j.1 + 1 : ℕ) : ZMod (2 * m + 1)))) = (Sum.inl (Sum.inr j) : OddIdx m)
          then (1 : ℂ) else 0) = if P then 1 else 0 := by simp [P]
      have ht2 : b.repr (if a = j then
            (2 : ℂ) • TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inl ())))
          else TauCeti.classSumCenter (k := ℂ)
            (oddClass m (Sum.inl (oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) -
              ((j.1 + 1 : ℕ) : ZMod (2 * m + 1))))))) (Sum.inl (Sum.inr j)) =
          if Q then 1 else 0 := by
        by_cases haj : a = j
        · have hnotQ : ¬ Q := fun h ↦ h.1 haj
          simp only [haj, ↓reduceIte, hnotQ, map_smul, Finsupp.smul_apply, hrepr]
          simp
        · simp only [haj, ↓reduceIte, hrepr]
          have hiffQ : (Sum.inl (oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) -
              ((j.1 + 1 : ℕ) : ZMod (2 * m + 1)))) = (Sum.inl (Sum.inr j) : OddIdx m)) ↔ Q := by
            simp [Q, haj]
          simp only [hiffQ]
      have hdisj : ¬ (P ∧ Q) := by
        rintro ⟨h1, _, h2⟩
        dsimp only [P] at h1
        rw [oddRotIdx_eq_inr_iff] at h1 h2
        have hα0 : ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) ≠ 0 :=
          zmod_natCast_ne_zero (by omega) (by omega)
        have hβ0 : ((j.1 + 1 : ℕ) : ZMod (2 * m + 1)) ≠ 0 :=
          zmod_natCast_ne_zero (by omega) (by omega)
        rcases h1 with h1 | h1
        · exact hα0 (by linear_combination h1)
        · rcases h2 with h2 | h2
          · have h2u := zmod_isUnit_two_of_odd (n := 2 * m + 1) ⟨m, rfl⟩
            have h4 : (2 : ZMod (2 * m + 1)) * ((2 : ZMod (2 * m + 1)) *
                ((j.1 + 1 : ℕ) : ZMod (2 * m + 1))) = 0 := by linear_combination h1 - h2
            exact hβ0 (h2u.mul_right_eq_zero.mp (h2u.mul_right_eq_zero.mp h4))
          · exact hα0 (by linear_combination h2)
      have hPQ_iff : (P ∨ Q) ↔ j = j₀ :=
        ⟨fun h ↦ huniq j h, fun h ↦ by subst h; exact hj₀⟩
      rw [ht1, ht2]
      by_cases hP : P
      · simp [hP, show ¬ Q from fun hQ ↦ hdisj ⟨hP, hQ⟩, hPQ_iff.mp (Or.inl hP)]
      · by_cases hQ : Q
        · simp [hP, hQ, hPQ_iff.mp (Or.inr hQ)]
        · simp [hP, hQ, show j ≠ j₀ from fun h ↦ (hPQ_iff.mpr h).elim hP hQ]
    simp_rw [hrot]
    rw [h0, hsr, Finset.sum_ite_eq']
    simp; norm_num
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_unique (ι := Unit), Fintype.sum_unique (ι := Unit)]
    have h0 : b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) *
        TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inl ()))))
        (Sum.inl (Sum.inl ())) = 0 := by
      rw [oddClass_zero_eq_one m, mul_one, hrepr]; simp
    have hrot : ∀ a : Fin m,
        b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) *
          TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl (Sum.inr a))))
          (Sum.inl (Sum.inr a)) = 0 := fun a ↦ by
      rw [mul_comm (TauCeti.classSumCenter _), odd_classSum_mul_sr_rot m a, map_smul,
        Finsupp.smul_apply, hrepr]
      simp
    have hsr : b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ())) *
        TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inr ()))) (Sum.inr ()) = 0 := by
      rw [odd_classSum_sr_mul_sr_center m, map_smul, map_sum, Finsupp.smul_apply,
        Finsupp.finsetSum_apply, smul_eq_mul]
      have hz : ∀ x : Unit ⊕ Fin m,
          b.repr (TauCeti.classSumCenter (k := ℂ) (oddClass m (Sum.inl x))) (Sum.inr ()) = 0 :=
        fun x ↦ by rw [hrepr]; simp
      simp [hz]
    simp [h0, hrot, hsr]

private theorem odd_traceForm_classSum (m : ℕ) (x y : OddIdx m) :
    traceForm (centerConj (DihedralGroup (2 * m + 1)))
        (TauCeti.classSumCenter (k := ℂ) (oddClass m x))
        (TauCeti.classSumCenter (k := ℂ) (oddClass m y)) =
      match x, y with
      | Sum.inl (Sum.inl ()), Sum.inl (Sum.inl ()) => ((m + 2 : ℕ) : ℂ)
      | Sum.inl (Sum.inl ()), Sum.inl (Sum.inr _) => 3
      | Sum.inl (Sum.inr _), Sum.inl (Sum.inl ()) => 3
      | Sum.inl (Sum.inr a), Sum.inl (Sum.inr b) =>
          if a = b then ((2 * m + 1 : ℕ) : ℂ) + 6 else 6
      | Sum.inr (), Sum.inr () => 2 * ((2 * m + 1 : ℕ) : ℂ) ^ 2
      | _, _ => 0 := by
  rw [traceForm_def, centerConj_classSumCenter, dihedral_conjClass_inv]
  rcases x with (⟨⟩ | a) | ⟨⟩ <;> rcases y with (⟨⟩ | b) | ⟨⟩
  · conv_lhs => rw [oddClass_zero_eq_one m, one_mul, ← oddClass_zero_eq_one m]
    exact odd_trace_classSum m (Sum.inl (Sum.inl ()))
  · rw [oddClass_zero_eq_one m, one_mul, odd_trace_classSum m (Sum.inl (Sum.inr b))]
  · rw [oddClass_zero_eq_one m, one_mul, odd_trace_classSum m (Sum.inr ())]
  · rw [oddClass_zero_eq_one m, mul_one, odd_trace_classSum m (Sum.inl (Sum.inr a))]
  · rw [odd_classSum_mul_rot m a b, map_add, map_add]
    have hplus_inr : ∃ c : Fin m,
        oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) + ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) =
          Sum.inr c := by
      cases h : oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) +
          ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) with
      | inr c => exact ⟨c, rfl⟩
      | inl u =>
        exact absurd ((oddRotIdx_eq_inl_iff m _).mp h)
          (zmod_natCast_add_ne_zero (by omega) (by omega))
    obtain ⟨c, hc⟩ := hplus_inr
    rw [hc, odd_trace_classSum m (Sum.inl (Sum.inr c))]
    by_cases hab : a = b
    · simp only [hab, ↓reduceIte, map_smul, odd_trace_classSum m (Sum.inl (Sum.inl ())),
        smul_eq_mul]
      push_cast; ring
    · simp only [hab, ↓reduceIte]
      have hminus_inr : ∃ d : Fin m,
          oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) - ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) =
            Sum.inr d := by
        cases h : oddRotIdx m (((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) -
            ((b.1 + 1 : ℕ) : ZMod (2 * m + 1))) with
        | inr d => exact ⟨d, rfl⟩
        | inl u =>
          have h0 : ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)) = ((b.1 + 1 : ℕ) : ZMod (2 * m + 1)) :=
            sub_eq_zero.mp ((oddRotIdx_eq_inl_iff m _).mp h)
          exact absurd (Fin.ext (by have := zmod_natCast_injOn (by omega) (by omega) h0; omega)) hab
      obtain ⟨d, hd⟩ := hminus_inr
      rw [hd, odd_trace_classSum m (Sum.inl (Sum.inr d))]
      norm_num
  · rw [odd_classSum_mul_sr_rot m a, map_smul, map_smul, odd_trace_classSum m (Sum.inr ()),
      smul_zero]
  · rw [oddClass_zero_eq_one m, mul_one, odd_trace_classSum m (Sum.inr ())]
  · rw [mul_comm (TauCeti.classSumCenter _), odd_classSum_mul_sr_rot m b, map_smul, map_smul,
      odd_trace_classSum m (Sum.inr ()), smul_zero]
  · rw [odd_classSum_sr_mul_sr_center m, map_smul, map_smul, map_sum, map_sum, smul_eq_mul,
      Fintype.sum_sum_type, Fintype.sum_unique]
    simp_rw [odd_trace_classSum m (Sum.inl (Sum.inl ())),
      odd_trace_classSum m (Sum.inl (Sum.inr _)), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

/-- **Odd dihedral Gramian determinant**: for odd `n`,
`γ(DihedralGroup n) = 4 * n ^ ((n + 5) / 2)`. -/
theorem gammaVal_dihedralGroup_of_odd {n : ℕ} [Finite (DihedralGroup n)] (hn : Odd n) :
    gammaVal (DihedralGroup n) = 4 * (n : ℝ) ^ ((n + 5) / 2) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show (2 * m + 1 + 5) / 2 = m + 3 by omega]
  classical
  let _ : Fintype (ConjClasses (DihedralGroup (2 * m + 1))) := Fintype.ofFinite _
  rw [gammaVal_eq_gramDet, ← gramDet_reindex (centerConj (DihedralGroup (2 * m + 1))) _
    (oddClassEquiv m), gramDet_def]
  set B : Matrix (Unit ⊕ Fin m) (Unit ⊕ Fin m) ℂ :=
    Matrix.of fun i j ↦
      match i, j with
      | Sum.inl (), Sum.inl () => ((m + 2 : ℕ) : ℂ)
      | Sum.inl (), Sum.inr _ => (3 : ℂ)
      | Sum.inr _, Sum.inl () => (3 : ℂ)
      | Sum.inr a, Sum.inr b => if a = b then ((2 * m + 1 : ℕ) : ℂ) + 6 else 6
  have hmat : gramMatrix (centerConj (DihedralGroup (2 * m + 1)))
      ((fun C ↦ TauCeti.classSumCenter (k := ℂ) C) ∘ oddClassEquiv m) =
      Matrix.fromBlocks B 0 0
        (Matrix.of fun _ _ : Unit ↦ 2 * ((2 * m + 1 : ℕ) : ℂ) ^ 2) := by
    ext x y
    rw [gramMatrix_apply, Function.comp_apply, Function.comp_apply]
    change traceForm (centerConj (DihedralGroup (2 * m + 1)))
      (TauCeti.classSumCenter (k := ℂ) (oddClass m x))
      (TauCeti.classSumCenter (k := ℂ) (oddClass m y)) = _
    rw [odd_traceForm_classSum m x y]
    rcases x with (⟨⟩ | a) | ⟨⟩ <;> rcases y with (⟨⟩ | b) | ⟨⟩ <;> simp [B]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, det_oddGramBlock m, Matrix.det_unique, Matrix.of_apply]
  have hsimp : (2 * ((2 * m + 1 : ℕ) : ℂ) ^ (m + 1)) * (2 * ((2 * m + 1 : ℕ) : ℂ) ^ 2) =
      ((4 * ((2 * m + 1 : ℕ) : ℝ) ^ (m + 3) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hsimp, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- **Odd dihedral centralizer-order product**: for odd `n`,
`c(DihedralGroup n) = 4 * n ^ ((n + 1) / 2)`. -/
theorem cVal_dihedralGroup_of_odd {n : ℕ} (hn : Odd n) :
    cVal (DihedralGroup n) = 4 * n ^ ((n + 1) / 2) := by
  obtain ⟨m, rfl⟩ := hn
  rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  let _ : Fintype (ConjClasses (DihedralGroup (2 * m + 1))) := Fintype.ofFinite _
  rw [cVal_eq_prod, ← Equiv.prod_comp (oddClassEquiv m), Fintype.prod_sum_type,
    Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), Fintype.prod_unique (ι := Unit)]
  have h0 : Nat.card (DihedralGroup (2 * m + 1)) /
      Nat.card (oddClassEquiv m (Sum.inl (Sum.inl ()))).carrier = 2 * (2 * m + 1) := by
    change Nat.card (DihedralGroup (2 * m + 1)) /
      Nat.card (ConjClasses.mk (DihedralGroup.r (0 : ZMod (2 * m + 1)))).carrier = _
    have hz : (0 : ZMod (2 * m + 1)) = -(0 : ZMod (2 * m + 1)) := by simp
    rw [DihedralGroup.nat_card, card_conjClass_r_of_eq_neg hz, Nat.div_one]
  have hrot : ∀ a : Fin m,
      Nat.card (DihedralGroup (2 * m + 1)) /
        Nat.card (oddClassEquiv m (Sum.inl (Sum.inr a))).carrier = 2 * m + 1 := fun a ↦ by
    change Nat.card (DihedralGroup (2 * m + 1)) /
      Nat.card (ConjClasses.mk (DihedralGroup.r ((a.1 + 1 : ℕ) : ZMod (2 * m + 1)))).carrier = _
    rw [DihedralGroup.nat_card, card_conjClass_r_of_ne_neg (odd_val_ne_neg m a),
      Nat.mul_div_right _ (by decide)]
  have hsr : Nat.card (DihedralGroup (2 * m + 1)) /
      Nat.card (oddClassEquiv m (Sum.inr ())).carrier = 2 := by
    change Nat.card (DihedralGroup (2 * m + 1)) /
      Nat.card (ConjClasses.mk (DihedralGroup.sr (0 : ZMod (2 * m + 1)))).carrier = _
    rw [DihedralGroup.nat_card, card_odd_sr m, Nat.mul_div_left _ (by omega)]
  rw [h0, hsr]
  simp_rw [hrot]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

/-- For every odd positive integer `n`, the Harada number of `DihedralGroup n` is `n`. -/
theorem haradaNumber_dihedralGroup_of_odd {n : ℕ} [Finite (DihedralGroup n)] (hn : Odd n) :
    Group.haradaNumber (DihedralGroup n) = (n : ℚ) := by
  have hmu : muVal (DihedralGroup n) = (n : ℝ) ^ 2 := by
    rw [muVal_def, gammaVal_dihedralGroup_of_odd hn, cVal_dihedralGroup_of_odd hn]
    have hpow : (n + 5) / 2 = (n + 1) / 2 + 2 := by obtain ⟨m, rfl⟩ := hn; omega
    have hne : (4 * (n : ℝ) ^ ((n + 1) / 2)) ≠ 0 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.pos.ne'
      positivity
    rw [hpow, pow_add]; push_cast; field_simp [hne]
  have hsq : (Group.haradaNumber (DihedralGroup n) : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
    rw [← muVal_eq_haradaNumber_sq, hmu]
  have hpos : (0 : ℝ) ≤ (Group.haradaNumber (DihedralGroup n) : ℝ) := by
    exact_mod_cast (Group.haradaNumber_pos (DihedralGroup n)).le
  have hreal : (Group.haradaNumber (DihedralGroup n) : ℝ) = (n : ℝ) := by
    nlinarith [sq_eq_sq_iff_eq_or_eq_neg.mp hsq, Nat.cast_nonneg (α := ℝ) n]
  exact_mod_cast hreal

/-- For every odd positive integer `n`, `h(DihedralGroup n) = |DihedralGroup n'|`. -/
theorem haradaNumber_dihedralGroup_of_odd_eq_card_commutator {n : ℕ} [Finite (DihedralGroup n)]
    (hn : Odd n) :
    Group.haradaNumber (DihedralGroup n) = (Nat.card (commutator (DihedralGroup n)) : ℚ) := by
  rw [haradaNumber_dihedralGroup_of_odd hn, DihedralGroup.natCard_commutator_of_odd hn]

end OddDihedral

/-! ### Case 2: `n ≡ 2 (mod 4)` (`n = 2 * q`, `Odd q`) -/

section TwoModFourDihedral

/-- Explicit isomorphism `DihedralGroup (2 * q) ≃* Multiplicative (ZMod 2) × DihedralGroup q`
for odd `q`. -/
noncomputable def dihedralMulEquivProdOfOdd {q : ℕ} (hq : Odd q) :
    DihedralGroup (2 * q) ≃* Multiplicative (ZMod 2) × DihedralGroup q := by
  have hq0 : q ≠ 0 := hq.pos.ne'
  have : NeZero q := ⟨hq0⟩
  have : NeZero (2 * q) := ⟨Nat.mul_ne_zero two_ne_zero hq0⟩
  let e : ZMod (2 * q) ≃+* ZMod 2 × ZMod q := ZMod.chineseRemainder (Nat.coprime_two_left.mpr hq)
  let toZ2 : ZMod (2 * q) →+ ZMod 2 :=
    ((RingHom.fst (ZMod 2) (ZMod q)).comp e.toRingHom).toAddMonoidHom
  let toZq : ZMod (2 * q) →+ ZMod q :=
    ((RingHom.snd (ZMod 2) (ZMod q)).comp e.toRingHom).toAddMonoidHom
  have hneg2 : ∀ x : ZMod 2, -x = x := by decide
  let f : DihedralGroup (2 * q) →* Multiplicative (ZMod 2) × DihedralGroup q :=
    { toFun := fun g ↦ match g with
        | DihedralGroup.r i => (Multiplicative.ofAdd (toZ2 i), DihedralGroup.r (toZq i))
        | DihedralGroup.sr i => (Multiplicative.ofAdd (toZ2 i), DihedralGroup.sr (toZq i))
      map_one' := by
        change (Multiplicative.ofAdd (toZ2 0), DihedralGroup.r (toZq 0)) = (1, 1)
        exact Prod.ext (by simp [toZ2]) (by simp [toZq])
      map_mul' := fun x y ↦ by
        cases x with
        | r i =>
          cases y with
          | r j => simp only [DihedralGroup.r_mul_r, Prod.mk_mul_mk, map_add, ← ofAdd_add]
          | sr j =>
            simp only [DihedralGroup.r_mul_sr, Prod.mk_mul_mk, map_sub, ← ofAdd_add]
            refine Prod.ext (congrArg Multiplicative.ofAdd ?_) rfl
            rw [sub_eq_add_neg, hneg2, add_comm]
        | sr i =>
          cases y with
          | r j => simp only [DihedralGroup.sr_mul_r, Prod.mk_mul_mk, map_add, ← ofAdd_add]
          | sr j =>
            simp only [DihedralGroup.sr_mul_sr, Prod.mk_mul_mk, map_sub, ← ofAdd_add]
            refine Prod.ext (congrArg Multiplicative.ofAdd ?_) rfl
            rw [sub_eq_add_neg, hneg2, add_comm] }
  have hinj : Function.Injective f := by
    have hcrt : Function.Injective (fun a : ZMod (2 * q) ↦ (toZ2 a, toZq a)) := by
      intro a b hab
      exact e.injective (Prod.ext (congrArg Prod.fst hab) (congrArg Prod.snd hab))
    intro x y hxy
    cases x with
    | r i =>
      cases y with
      | r j =>
        exact congrArg DihedralGroup.r (hcrt (Prod.ext
          (Multiplicative.ofAdd.injective (Prod.mk.inj hxy).1)
          (DihedralGroup.r.inj (Prod.mk.inj hxy).2)))
      | sr j => exact absurd (Prod.mk.inj hxy).2 (by simp)
    | sr i =>
      cases y with
      | r j => exact absurd (Prod.mk.inj hxy).2 (by simp)
      | sr j =>
        exact congrArg DihedralGroup.sr (hcrt (Prod.ext
          (Multiplicative.ofAdd.injective (Prod.mk.inj hxy).1)
          (DihedralGroup.sr.inj (Prod.mk.inj hxy).2)))
  exact MulEquiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by
    simp [DihedralGroup.card, ZMod.card]⟩)

/-- For every odd positive integer `q`, `h(DihedralGroup (2 * q)) = q ^ 2`. -/
theorem haradaNumber_dihedralGroup_two_mul_of_odd {q : ℕ} [Finite (DihedralGroup (2 * q))]
    (hq : Odd q) :
    Group.haradaNumber (DihedralGroup (2 * q)) = ((q : ℚ) ^ 2) := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  rw [Group.haradaNumber_congr (dihedralMulEquivProdOfOdd hq), haradaNumber_prod,
    Group.haradaNumber_eq_one_of_isMulCommutative, one_pow, one_mul,
    haradaNumber_dihedralGroup_of_odd hq]
  have hcard : Nat.card (ConjClasses (Multiplicative (ZMod 2))) = 2 := by
    have hinj : Function.Injective
        (ConjClasses.mk : Multiplicative (ZMod 2) → ConjClasses (Multiplicative (ZMod 2))) := by
      intro a b hab
      obtain ⟨u, hu⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hab)
      rwa [mul_comm u a, mul_assoc, mul_inv_cancel, mul_one] at hu
    have heq := Nat.card_congr (Equiv.ofBijective ConjClasses.mk ⟨hinj, ConjClasses.exists_rep⟩)
    rw [← heq, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hcard]

/-- For every odd positive integer `q`,
`h(DihedralGroup (2 * q)) = |DihedralGroup (2 * q)'| ^ 2`. -/
theorem haradaNumber_dihedralGroup_two_mul_of_odd_eq_card_commutator {q : ℕ}
    [Finite (DihedralGroup (2 * q))] (hq : Odd q) :
    Group.haradaNumber (DihedralGroup (2 * q)) =
      (Nat.card (commutator (DihedralGroup (2 * q))) : ℚ) ^ 2 := by
  rw [haradaNumber_dihedralGroup_two_mul_of_odd hq, DihedralGroup.natCard_commutator_mul_two q]

end TwoModFourDihedral

end Papers.arxiv_2408_16242
