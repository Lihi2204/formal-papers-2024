module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriy G. Bardakov, Nafaa Chbili, Tatyana
   A. Kozlovskaya, "Extensions of braid group representations to the monoid of singular braids",
   arXiv:2403.00516, https://arxiv.org/abs/2403.00516v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Braid.LawrenceKrammer.Representation

/-!
# Lawrence–Krammer–Bigelow Representation in Bigelow's Row-Action Basis

This module formalizes Bigelow's six-case row-action formulation of the
Lawrence–Krammer–Bigelow (LKB) representation of `TauCeti.BraidGroup n` over an arbitrary
commutative ring `R`, following the matrix convention of Bardakov, Chbili, and Kozlovskaya
(`arXiv:2403.00516v1`).

In Bigelow's basis indexed by `TauCeti.BraidGroup.StrandPair n`, the coordinates of the image of a
basis vector `v_{k, l}` under the elementary braid generator `sigma i` are placed in row `(k, l)`
of `lkbMatrix q t i`, and every pair `{k, l}` disjoint from `{i, i + 1}` (including straddling
pairs `k < i < i + 1 < l`) is fixed. We prove the distant-commutation and Artin braid relations and
the universal cubic identity `(L_i - 1)(L_i + q)(L_i - t q^2) = 0` over any commutative ring,
construct the polynomial inverse `lkbInvMatrix` and group representation `lkbRep` for unit
parameters `q, t : Rˣ`, and establish the explicit `3 × 3` and `6 × 6` generator matrices on three
and four strands in lexicographic strand-pair coordinates.

## Main declarations

- `Papers.arxiv_2403_00516.lkbRowVec`, `Papers.arxiv_2403_00516.lkbMatrix`,
  `Papers.arxiv_2403_00516.vecMul_single_lkbMatrix`,
  `Papers.arxiv_2403_00516.RingHom.mapMatrix_lkbMatrix`:
  Bigelow's six-case elementary LKB row operator, its matrix over arbitrary commutative rings, and
  scalar base-change compatibility.
- `Papers.arxiv_2403_00516.lkbMatrix_mul_comm`, `Papers.arxiv_2403_00516.lkbMatrix_braid`,
  `Papers.arxiv_2403_00516.lkbMatrix_cubic`:
  distant-commutation, Artin braid relation, and universal cubic factorization.
- `Papers.arxiv_2403_00516.lkbInvMatrix`, `Papers.arxiv_2403_00516.lkbGL`,
  `Papers.arxiv_2403_00516.lkbRep`:
  explicit polynomial inverse matrix, `GL` operators, and braid group representation for unit
  parameters `q, t : Rˣ`.
- `Papers.arxiv_2403_00516.strandPairThreeEquiv`,
  `Papers.arxiv_2403_00516.strandPairFourEquiv`,
  `Papers.arxiv_2403_00516.lkbMatrixThree`, `Papers.arxiv_2403_00516.lkbMatrixFour`,
  `Papers.arxiv_2403_00516.lkbRepThree`, `Papers.arxiv_2403_00516.lkbRepFour`:
  lexicographic strand-pair equivalences and reindexed `3 × 3` and `6 × 6` LKB matrices and
  representations.
- `Papers.arxiv_2403_00516.lkbMatrixThree_zero`,
  `Papers.arxiv_2403_00516.lkbMatrixThree_one`,
  `Papers.arxiv_2403_00516.coe_lkbRepThree_sigma_zero_inv`,
  `Papers.arxiv_2403_00516.coe_lkbRepThree_sigma_one_inv`,
  `Papers.arxiv_2403_00516.lkbMatrixFour_zero`,
  `Papers.arxiv_2403_00516.lkbMatrixFour_one`,
  `Papers.arxiv_2403_00516.lkbMatrixFour_two`,
  `Papers.arxiv_2403_00516.lkbRepThree_not_commute_sigma`,
  `Papers.arxiv_2403_00516.lkbRepThree_rat_sigma_zero_sq_ne_one`:
  explicit `3 × 3` and `6 × 6` generator and inverse matrices for `B_3` and `B_4`, universal
  non-commutativity over nontrivial rings, and concrete pure-braid separation over `ℚ`.

## Source correspondence

- `LBKR17.tex` (`arXiv:2403.00516v1`):
  - Section 3, Eq. (7): `lkbRowVec`, `lkbMatrix`,
    `lkbMatrix_mul_comm`, `lkbMatrix_braid`, `lkbMatrix_cubic`, `lkbInvMatrix`, `lkbGL`, `lkbRep`.
  - Section 3, Example 3.1: `strandPairThreeEquiv`, `strandPairFourEquiv`,
    `lkbMatrixThree`, `lkbMatrixFour`, `lkbRepThree`, `lkbRepFour`, `lkbMatrixThree_zero`,
    `lkbMatrixThree_one`, `lkbMatrixFour_zero`, `lkbMatrixFour_one`, `lkbMatrixFour_two`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix TauCeti.BraidGroup

namespace Papers.arxiv_2403_00516

/-! ### 1. Bigelow's Six-Case Elementary LKB Row Operator and Matrix -/

section ElementaryRowMatrix

variable {R : Type*} [CommRing R]

/-- If `p : StrandPair n` satisfies `p.1.1 ≠ strand i` and `p.1.2 = strandSucc i`, then
`p.1.1 < strand i`. -/
theorem fst_lt_strand_of_snd_eq_strandSucc {n : ℕ} {i : Fin (n - 1)} {p : StrandPair n}
    (hk0 : p.1.1 ≠ strand i) (hl1 : p.1.2 = strandSucc i) : p.1.1 < strand i := by
  have hlt : (p.1.1 : ℕ) < (p.1.2 : ℕ) := p.2
  have hlv : (p.1.2 : ℕ) = (i : ℕ) + 1 := (congrArg Fin.val hl1).trans (val_strandSucc i)
  have hkv : (p.1.1 : ℕ) ≠ (i : ℕ) := fun h ↦ hk0 (Fin.ext (h.trans (val_strand i).symm))
  rw [Fin.lt_def, val_strand]; omega

/-- Coordinate row vector of the image of the basis element `v_p` (`p = (k, l) : StrandPair n`)
under the `i`-th elementary braid generator in Bigelow's six-case Lawrence–Krammer–Bigelow
formulation. -/
def lkbRowVec (q t : R) {n : ℕ} (i : Fin (n - 1)) (p : StrandPair n) : StrandPair n → R :=
  if hk1 : p.1.1 = strandSucc i then
    Pi.single (StrandPair.mk' (strand i) p.1.2 ((strand_lt_strandSucc i).trans (hk1 ▸ p.2))) 1
  else if hk0 : p.1.1 = strand i then
    if hl1 : p.1.2 = strandSucc i then
      (t * q ^ 2) • Pi.single (adjPair i) 1
    else
      (t * q * (q - 1)) • Pi.single (adjPair i) 1 + (1 - q) • Pi.single p 1 +
        q • Pi.single (StrandPair.mk' (strandSucc i) p.1.2
          (strandSucc_lt_snd_of_fst_eq hk0 hl1)) 1
  else if hl0 : p.1.2 = strand i then
    (1 - q) • Pi.single p 1 +
      q • Pi.single (StrandPair.mk' p.1.1 (strandSucc i)
        ((hl0 ▸ p.2).trans (strand_lt_strandSucc i))) 1 +
      (q * (q - 1)) • Pi.single (adjPair i) 1
  else if hl1 : p.1.2 = strandSucc i then
    Pi.single (StrandPair.mk' p.1.1 (strand i)
      (fst_lt_strand_of_snd_eq_strandSucc hk0 hl1)) 1
  else
    Pi.single p 1

/-- Definitional unfolding of `lkbRowVec`. -/
theorem lkbRowVec_def (q t : R) {n : ℕ} (i : Fin (n - 1)) (p : StrandPair n) :
    lkbRowVec q t i p =
      if hk1 : p.1.1 = strandSucc i then
        Pi.single (StrandPair.mk' (strand i) p.1.2 ((strand_lt_strandSucc i).trans (hk1 ▸ p.2))) 1
      else if hk0 : p.1.1 = strand i then
        if hl1 : p.1.2 = strandSucc i then
          (t * q ^ 2) • Pi.single (adjPair i) 1
        else
          (t * q * (q - 1)) • Pi.single (adjPair i) 1 + (1 - q) • Pi.single p 1 +
            q • Pi.single (StrandPair.mk' (strandSucc i) p.1.2
              (strandSucc_lt_snd_of_fst_eq hk0 hl1)) 1
      else if hl0 : p.1.2 = strand i then
        (1 - q) • Pi.single p 1 +
          q • Pi.single (StrandPair.mk' p.1.1 (strandSucc i)
            ((hl0 ▸ p.2).trans (strand_lt_strandSucc i))) 1 +
          (q * (q - 1)) • Pi.single (adjPair i) 1
      else if hl1 : p.1.2 = strandSucc i then
        Pi.single (StrandPair.mk' p.1.1 (strand i)
          (fst_lt_strand_of_snd_eq_strandSucc hk0 hl1)) 1
      else
        Pi.single p 1 := (rfl)

/-- Case 1 of Bigelow's operator (`{k, l} ∩ {i, i + 1} = ∅`, including straddling pairs
`k < i < i + 1 < l`): `lkbRowVec q t i p = Pi.single p 1`. -/
@[simp, grind =]
theorem lkbRowVec_of_disjoint (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.1 ≠ strand i ∧ p.1.1 ≠ strandSucc i ∧ p.1.2 ≠ strand i ∧ p.1.2 ≠ strandSucc i) :
    lkbRowVec q t i p = Pi.single p 1 := by
  rcases h with ⟨hk0, hk1, hl0, hl1⟩
  rw [lkbRowVec_def, dite_eq_right hk1, dite_eq_right hk0, dite_eq_right hl0, dite_eq_right hl1]

/-- Finset-disjointness form of Case 1 (`{k, l} ∩ {i, i + 1} = ∅`). -/
theorem lkbRowVec_of_inter_eq_empty (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h : ({p.1.1, p.1.2} : Finset (Fin n)) ∩ {strand i, strandSucc i} = ∅) :
    lkbRowVec q t i p = Pi.single p 1 := by
  rw [Finset.eq_empty_iff_forall_notMem] at h
  exact lkbRowVec_of_disjoint q t i
    ⟨fun heq ↦ h p.1.1 (by simp [heq]), fun heq ↦ h p.1.1 (by simp [heq]),
      fun heq ↦ h p.1.2 (by simp [heq]), fun heq ↦ h p.1.2 (by simp [heq])⟩

/-- Straddling pairs (`k < i` and `i + 1 < l`) are fixed by `lkbRowVec q t i`. -/
theorem lkbRowVec_of_straddle (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.1.1 < strand i) (h₂ : strandSucc i < p.1.2) :
    lkbRowVec q t i p = Pi.single p 1 :=
  lkbRowVec_of_disjoint q t i
    ⟨h₁.ne, (h₁.trans (strand_lt_strandSucc i)).ne,
      ((strand_lt_strandSucc i).trans h₂).ne', h₂.ne'⟩

/-- Pairs strictly below `i` or strictly above `i + 1` are fixed by `lkbRowVec q t i`. -/
theorem lkbRowVec_of_lt_or_gt (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.2 < strand i ∨ strandSucc i < p.1.1) :
    lkbRowVec q t i p = Pi.single p 1 := by
  rcases h with hl | hk
  · exact lkbRowVec_of_disjoint q t i
      ⟨(p.2.trans hl).ne, ((p.2.trans hl).trans (strand_lt_strandSucc i)).ne,
        hl.ne, (hl.trans (strand_lt_strandSucc i)).ne⟩
  · exact lkbRowVec_of_disjoint q t i
      ⟨((strand_lt_strandSucc i).trans hk).ne', hk.ne',
        (((strand_lt_strandSucc i).trans hk).trans p.2).ne', (hk.trans p.2).ne'⟩

/-- Case 2 of Bigelow's operator (`k = i + 1`): `v_{i + 1, l} ↦ v_{i, l}`. -/
@[simp, grind =]
theorem lkbRowVec_of_fst_eq_strandSucc (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.1 = strandSucc i) :
    lkbRowVec q t i p =
      Pi.single (StrandPair.mk' (strand i) p.1.2
        ((strand_lt_strandSucc i).trans (h ▸ p.2))) 1 := by
  rw [lkbRowVec_def, dite_eq_left h]

/-- Case 3 of Bigelow's operator (`k = i` and `i + 1 < l`):
`v_{i, l} ↦ t q (q - 1) v_{i, i + 1} + (1 - q) v_{i, l} + q v_{i + 1, l}`. -/
@[simp, grind =]
theorem lkbRowVec_of_fst_eq_strand_lt (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) :
    lkbRowVec q t i p =
      (t * q * (q - 1)) • Pi.single (adjPair i) 1 + (1 - q) • Pi.single p 1 +
        q • Pi.single (StrandPair.mk' (strandSucc i) p.1.2 h₂) 1 := by
  have hk1 : p.1.1 ≠ strandSucc i := h₁ ▸ strand_ne_strandSucc i
  rw [lkbRowVec_def, dite_eq_right hk1, dite_eq_left h₁, dite_eq_right h₂.ne']

/-- Case 4 of Bigelow's operator (`k = i` and `l = i + 1`, i.e., `p = adjPair i`):
`v_{i, i + 1} ↦ t q^2 v_{i, i + 1}`. -/
@[simp, grind =]
theorem lkbRowVec_adjPair (q t : R) {n : ℕ} (i : Fin (n - 1)) :
    lkbRowVec q t i (adjPair i) = (t * q ^ 2) • Pi.single (adjPair i) 1 := by
  rw [lkbRowVec_def, dite_eq_right (by rw [adjPair_fst]; exact strand_ne_strandSucc i),
    dite_eq_left (adjPair_fst i), dite_eq_left (adjPair_snd i)]

/-- Case 5 of Bigelow's operator (`k < i` and `l = i + 1`): `v_{k, i + 1} ↦ v_{k, i}`. -/
@[simp, grind =]
theorem lkbRowVec_of_lt_snd_eq_strandSucc (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) :
    lkbRowVec q t i p = Pi.single (StrandPair.mk' p.1.1 (strand i) h₁) 1 := by
  have hk1 : p.1.1 ≠ strandSucc i := (h₁.trans (strand_lt_strandSucc i)).ne
  have hl0 : p.1.2 ≠ strand i := h₂ ▸ (strand_ne_strandSucc i).symm
  rw [lkbRowVec_def, dite_eq_right hk1, dite_eq_right h₁.ne, dite_eq_right hl0, dite_eq_left h₂]

/-- Case 6 of Bigelow's operator (`l = i`):
`v_{k, i} ↦ (1 - q) v_{k, i} + q v_{k, i + 1} + q (q - 1) v_{i, i + 1}`. -/
@[simp, grind =]
theorem lkbRowVec_of_snd_eq_strand (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.2 = strand i) :
    lkbRowVec q t i p =
      (1 - q) • Pi.single p 1 +
        q • Pi.single (StrandPair.mk' p.1.1 (strandSucc i)
          ((h ▸ p.2).trans (strand_lt_strandSucc i))) 1 +
        (q * (q - 1)) • Pi.single (adjPair i) 1 := by
  have hp0 : p.1.1 < strand i := h ▸ p.2
  have hk1 : p.1.1 ≠ strandSucc i := (hp0.trans (strand_lt_strandSucc i)).ne
  rw [lkbRowVec_def, dite_eq_right hk1, dite_eq_right hp0.ne, dite_eq_left h]

/-- Matrix of the `i`-th elementary Lawrence–Krammer–Bigelow operator in Bigelow's row-action
convention, whose `p`-th row is `lkbRowVec q t i p`. -/
def lkbMatrix (q t : R) {n : ℕ} (i : Fin (n - 1)) : Matrix (StrandPair n) (StrandPair n) R :=
  Matrix.of fun p r ↦ lkbRowVec q t i p r

/-- Definitional unfolding of `lkbMatrix`. -/
theorem lkbMatrix_def (q t : R) {n : ℕ} (i : Fin (n - 1)) :
    lkbMatrix q t i = Matrix.of fun p r ↦ lkbRowVec q t i p r := (rfl)

/-- Entrywise evaluation of `lkbMatrix q t i`. -/
@[simp, grind =]
theorem lkbMatrix_apply (q t : R) {n : ℕ} (i : Fin (n - 1)) (p r : StrandPair n) :
    lkbMatrix q t i p r = lkbRowVec q t i p r := (rfl)

/-- Row `p` of `lkbMatrix q t i` is `lkbRowVec q t i p`. -/
@[simp, grind =]
theorem row_lkbMatrix (q t : R) {n : ℕ} (i : Fin (n - 1)) (p : StrandPair n) :
    (lkbMatrix q t i).row p = lkbRowVec q t i p := (rfl)

/-- Row-vector action of `lkbMatrix q t i` on the standard basis vector `Pi.single p 1`. -/
@[grind =]
theorem vecMul_single_lkbMatrix (q t : R) {n : ℕ} (i : Fin (n - 1)) (p : StrandPair n) :
    Pi.single p 1 ᵥ* lkbMatrix q t i = lkbRowVec q t i p := by
  rw [Matrix.single_one_vecMul, row_lkbMatrix]

/-- Row-vector evaluation of `lkbMatrix q t i` in the disjoint case. -/
theorem vecMul_lkbMatrix_of_disjoint (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.1 ≠ strand i ∧ p.1.1 ≠ strandSucc i ∧ p.1.2 ≠ strand i ∧ p.1.2 ≠ strandSucc i) :
    Pi.single p 1 ᵥ* lkbMatrix q t i = Pi.single p 1 := by
  rw [vecMul_single_lkbMatrix, lkbRowVec_of_disjoint q t i h]

/-- Row-vector evaluation of `lkbMatrix q t i` when `p.1.1 = strandSucc i`. -/
theorem vecMul_lkbMatrix_of_fst_eq_strandSucc (q t : R) {n : ℕ} (i : Fin (n - 1))
    {p : StrandPair n} (h : p.1.1 = strandSucc i) :
    Pi.single p 1 ᵥ* lkbMatrix q t i =
      Pi.single (StrandPair.mk' (strand i) p.1.2
        ((strand_lt_strandSucc i).trans (h ▸ p.2))) 1 := by
  rw [vecMul_single_lkbMatrix, lkbRowVec_of_fst_eq_strandSucc q t i h]

/-- Row-vector evaluation of `lkbMatrix q t i` when `p.1.1 = strand i` and `strandSucc i < p.1.2`.
-/
theorem vecMul_lkbMatrix_of_fst_eq_strand_lt (q t : R) {n : ℕ} (i : Fin (n - 1))
    {p : StrandPair n} (h₁ : p.1.1 = strand i) (h₂ : strandSucc i < p.1.2) :
    Pi.single p 1 ᵥ* lkbMatrix q t i =
      (t * q * (q - 1)) • Pi.single (adjPair i) 1 + (1 - q) • Pi.single p 1 +
        q • Pi.single (StrandPair.mk' (strandSucc i) p.1.2 h₂) 1 := by
  rw [vecMul_single_lkbMatrix, lkbRowVec_of_fst_eq_strand_lt q t i h₁ h₂]

/-- Row-vector evaluation of `lkbMatrix q t i` on `adjPair i`. -/
theorem vecMul_lkbMatrix_adjPair (q t : R) {n : ℕ} (i : Fin (n - 1)) :
    Pi.single (adjPair i) 1 ᵥ* lkbMatrix q t i = (t * q ^ 2) • Pi.single (adjPair i) 1 := by
  rw [vecMul_single_lkbMatrix, lkbRowVec_adjPair]

/-- Row-vector evaluation of `lkbMatrix q t i` when `p.1.1 < strand i` and `p.1.2 = strandSucc i`.
-/
theorem vecMul_lkbMatrix_of_lt_snd_eq_strandSucc (q t : R) {n : ℕ} (i : Fin (n - 1))
    {p : StrandPair n} (h₁ : p.1.1 < strand i) (h₂ : p.1.2 = strandSucc i) :
    Pi.single p 1 ᵥ* lkbMatrix q t i = Pi.single (StrandPair.mk' p.1.1 (strand i) h₁) 1 := by
  rw [vecMul_single_lkbMatrix, lkbRowVec_of_lt_snd_eq_strandSucc q t i h₁ h₂]

/-- Row-vector evaluation of `lkbMatrix q t i` when `p.1.2 = strand i`. -/
theorem vecMul_lkbMatrix_of_snd_eq_strand (q t : R) {n : ℕ} (i : Fin (n - 1)) {p : StrandPair n}
    (h : p.1.2 = strand i) :
    Pi.single p 1 ᵥ* lkbMatrix q t i =
      (1 - q) • Pi.single p 1 +
        q • Pi.single (StrandPair.mk' p.1.1 (strandSucc i)
          ((h ▸ p.2).trans (strand_lt_strandSucc i))) 1 +
        (q * (q - 1)) • Pi.single (adjPair i) 1 := by
  rw [vecMul_single_lkbMatrix, lkbRowVec_of_snd_eq_strand q t i h]

/-- Scalar base-change of `lkbRowVec` along a ring homomorphism `f : R →+* S`. -/
@[simp, grind =]
theorem map_lkbRowVec {S : Type*} [CommRing S] (f : R →+* S) (q t : R) {n : ℕ} (i : Fin (n - 1))
    (p r : StrandPair n) :
    f (lkbRowVec q t i p r) = lkbRowVec (f q) (f t) i p r := by
  rw [lkbRowVec_def, lkbRowVec_def]
  split_ifs <;> simp [Pi.single_apply, apply_ite f]

/-- Scalar base-change of `lkbMatrix` along a ring homomorphism `f : R →+* S`. -/
@[grind =]
theorem RingHom.mapMatrix_lkbMatrix {S : Type*} [CommRing S] (f : R →+* S) (q t : R) {n : ℕ}
    (i : Fin (n - 1)) :
    f.mapMatrix (lkbMatrix q t i) = lkbMatrix (f q) (f t) i := by
  ext p r
  exact map_lkbRowVec f q t i p r

end ElementaryRowMatrix

/-! ### 2. Braid Relations, Cubic Identity, Polynomial Inverse, and Representation -/

section BraidAndRepresentation

variable {R : Type*} [CommRing R] {n : ℕ}

private theorem ext_of_single_vecMul_pair {M N : Matrix (StrandPair n) (StrandPair n) R}
    (h : ∀ (x y : Fin n) (hxy : x < y),
      Pi.single (StrandPair.mk' x y hxy) 1 ᵥ* M =
        Pi.single (StrandPair.mk' x y hxy) 1 ᵥ* N) : M = N := by
  ext ⟨⟨x, y⟩, hxy⟩ r
  rw [← StrandPair.mk'_def]
  simpa only [Matrix.single_one_vecMul, Matrix.row_apply] using congrFun (h x y hxy) r

private theorem lkbRowVec_mk'_disjoint (q t : R) (i : Fin (n - 1)) {x y : Fin n} (hxy : x < y)
    (h : x ≠ strand i ∧ x ≠ strandSucc i ∧ y ≠ strand i ∧ y ≠ strandSucc i) :
    lkbRowVec q t i (StrandPair.mk' x y hxy) = Pi.single (StrandPair.mk' x y hxy) 1 :=
  lkbRowVec_of_disjoint q t i (p := StrandPair.mk' x y hxy) h

private theorem lkbRowVec_mk'_fst_eq_strandSucc (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hx : x = strandSucc i) :
    lkbRowVec q t i (StrandPair.mk' x y hxy) =
      Pi.single (StrandPair.mk' (strand i) y ((strand_lt_strandSucc i).trans (hx ▸ hxy))) 1 :=
  lkbRowVec_of_fst_eq_strandSucc q t i (p := StrandPair.mk' x y hxy) hx

private theorem lkbRowVec_mk'_fst_eq_strand_lt (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hx : x = strand i) (hy : strandSucc i < y) :
    lkbRowVec q t i (StrandPair.mk' x y hxy) =
      (t * q * (q - 1)) • Pi.single (adjPair i) 1 +
        (1 - q) • Pi.single (StrandPair.mk' x y hxy) 1 +
        q • Pi.single (StrandPair.mk' (strandSucc i) y hy) 1 :=
  lkbRowVec_of_fst_eq_strand_lt q t i (p := StrandPair.mk' x y hxy) hx hy

private theorem lkbRowVec_mk'_lt_snd_eq_strandSucc (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hx : x < strand i) (hy : y = strandSucc i) :
    lkbRowVec q t i (StrandPair.mk' x y hxy) =
      Pi.single (StrandPair.mk' x (strand i) hx) 1 :=
  lkbRowVec_of_lt_snd_eq_strandSucc q t i (p := StrandPair.mk' x y hxy) hx hy

private theorem lkbRowVec_mk'_snd_eq_strand (q t : R) (i : Fin (n - 1)) {x y : Fin n}
    (hxy : x < y) (hy : y = strand i) :
    lkbRowVec q t i (StrandPair.mk' x y hxy) =
      (1 - q) • Pi.single (StrandPair.mk' x y hxy) 1 +
        q • Pi.single (StrandPair.mk' x (strandSucc i)
          ((hy ▸ hxy).trans (strand_lt_strandSucc i))) 1 +
        (q * (q - 1)) • Pi.single (adjPair i) 1 :=
  lkbRowVec_of_snd_eq_strand q t i (p := StrandPair.mk' x y hxy) hy

private theorem vecMul_lkbMatrix_eq_self_of_supp (q t : R) (k : Fin (n - 1))
    {v : StrandPair n → R}
    (hv : ∀ p : StrandPair n, v p ≠ 0 →
      p.1.1 ≠ strand k ∧ p.1.1 ≠ strandSucc k ∧ p.1.2 ≠ strand k ∧ p.1.2 ≠ strandSucc k) :
    v ᵥ* lkbMatrix q t k = v := by
  have hvsum : v = ∑ p : StrandPair n, v p • Pi.single p 1 := by ext r; simp [Pi.single_apply]
  rw [Matrix.vecMul_eq_sum]
  refine (Finset.sum_congr rfl fun p _ ↦ ?_).trans hvsum.symm
  by_cases hp : v p = 0
  · simp [hp]
  · change v p • lkbRowVec q t k p = v p • Pi.single p 1
    rw [lkbRowVec_of_disjoint q t k (hv p hp)]

private theorem lkbRowVec_supp_disjoint (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) {p r : StrandPair n}
    (hp : p.1.1 ≠ strand j ∧ p.1.1 ≠ strandSucc j ∧ p.1.2 ≠ strand j ∧ p.1.2 ≠ strandSucc j)
    (hr : lkbRowVec q t i p r ≠ 0) :
    r.1.1 ≠ strand j ∧ r.1.1 ≠ strandSucc j ∧ r.1.2 ≠ strand j ∧ r.1.2 ≠ strandSucc j := by
  have hi0_j0 : strand i ≠ strand j := by
    simp only [ne_eq, Fin.ext_iff, val_strand]; omega
  have hi0_j1 : strand i ≠ strandSucc j := by
    simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]; omega
  have hi1_j0 : strandSucc i ≠ strand j := by
    simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]; omega
  have hi1_j1 : strandSucc i ≠ strandSucc j := by
    simp only [ne_eq, Fin.ext_iff, val_strandSucc]; omega
  have hadj : (adjPair i).1.1 ≠ strand j ∧ (adjPair i).1.1 ≠ strandSucc j ∧
      (adjPair i).1.2 ≠ strand j ∧ (adjPair i).1.2 ≠ strandSucc j :=
    ⟨hi0_j0, hi0_j1, hi1_j0, hi1_j1⟩
  by_contra hnot
  apply hr
  have hne_p : r ≠ p := fun heq ↦ hnot (heq ▸ hp)
  have hne_adj : r ≠ adjPair i := fun heq ↦ hnot (heq ▸ hadj)
  have hmk_ne : ∀ (a b : Fin n) (hab : a < b),
      (a ≠ strand j ∧ a ≠ strandSucc j ∧ b ≠ strand j ∧ b ≠ strandSucc j) →
      r ≠ StrandPair.mk' a b hab :=
    fun a b hab hd heq ↦ hnot (by simpa [heq] using hd)
  rw [lkbRowVec_def]
  split_ifs
  · exact Pi.single_eq_of_ne (hmk_ne _ _ _ ⟨hi0_j0, hi0_j1, hp.2.2.1, hp.2.2.2⟩) 1
  · simp [Pi.single_eq_of_ne hne_adj]
  · simp [Pi.single_eq_of_ne hne_adj, Pi.single_eq_of_ne hne_p,
      Pi.single_eq_of_ne (hmk_ne _ _ _ ⟨hi1_j0, hi1_j1, hp.2.2.1, hp.2.2.2⟩)]
  · simp [Pi.single_eq_of_ne hne_p,
      Pi.single_eq_of_ne (hmk_ne _ _ _ ⟨hp.1, hp.2.1, hi1_j0, hi1_j1⟩),
      Pi.single_eq_of_ne hne_adj]
  · exact Pi.single_eq_of_ne (hmk_ne _ _ _ ⟨hp.1, hp.2.1, hi0_j0, hi0_j1⟩) 1
  · exact Pi.single_eq_of_ne hne_p 1

/-- Distant elementary Lawrence–Krammer–Bigelow matrices commute over any commutative ring. -/
theorem lkbMatrix_mul_comm (q t : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    lkbMatrix q t i * lkbMatrix q t j = lkbMatrix q t j * lkbMatrix q t i := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j →
      lkbMatrix q t i * lkbMatrix q t j = lkbMatrix q t j * lkbMatrix q t i by
    rcases h with hij | hji
    · exact hfwd hij
    · exact (hfwd hji).symm
  intro i j hij
  have hij_lt : strandSucc i < strand j := by rw [Fin.lt_def, val_strandSucc, val_strand]; omega
  apply ext_of_single_vecMul_pair
  intro x y hxy
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  by_cases hdisj_j : x ≠ strand j ∧ x ≠ strandSucc j ∧ y ≠ strand j ∧ y ≠ strandSucc j
  · rw [vecMul_single_lkbMatrix, vecMul_single_lkbMatrix q t j,
      lkbRowVec_mk'_disjoint q t j hxy hdisj_j, vecMul_single_lkbMatrix]
    exact vecMul_lkbMatrix_eq_self_of_supp q t j fun r hr ↦
      lkbRowVec_supp_disjoint q t (Or.inl hij) hdisj_j hr
  by_cases hdisj_i : x ≠ strand i ∧ x ≠ strandSucc i ∧ y ≠ strand i ∧ y ≠ strandSucc i
  · rw [vecMul_single_lkbMatrix, lkbRowVec_mk'_disjoint q t i hxy hdisj_i,
      vecMul_single_lkbMatrix]
    exact (vecMul_lkbMatrix_eq_self_of_supp q t i fun r hr ↦
      lkbRowVec_supp_disjoint q t (Or.inr hij) hdisj_i hr).symm
  have hxy_four : (x = strand i ∨ x = strandSucc i) ∧ (y = strand j ∨ y = strandSucc j) := by
    simp only [Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc, not_and_or, not_ne_iff]
      at hxy hdisj_i hdisj_j ⊢
    omega
  have hi_lt_j : strand i < strand j := (strand_lt_strandSucc i).trans hij_lt
  have hi_lt_j1 : strand i < strandSucc j := hi_lt_j.trans (strand_lt_strandSucc j)
  have hi1_lt_j1 : strandSucc i < strandSucc j := hij_lt.trans (strand_lt_strandSucc j)
  have hadj_ij : lkbRowVec q t j (adjPair i) = Pi.single (adjPair i) 1 :=
    lkbRowVec_of_lt_or_gt q t j (Or.inl hij_lt)
  have hadj_ji : lkbRowVec q t i (adjPair j) = Pi.single (adjPair j) 1 :=
    lkbRowVec_of_lt_or_gt q t i (Or.inr hij_lt)
  rcases hxy_four with ⟨rfl | rfl, rfl | rfl⟩
  · simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      lkbRowVec_mk'_fst_eq_strand_lt q t i _ rfl hij_lt,
      lkbRowVec_mk'_fst_eq_strand_lt q t i _ rfl hi1_lt_j1,
      lkbRowVec_mk'_snd_eq_strand q t j _ rfl, hadj_ij, hadj_ji]; module
  · simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      lkbRowVec_mk'_fst_eq_strand_lt q t i _ rfl hij_lt,
      lkbRowVec_mk'_fst_eq_strand_lt q t i _ rfl hi1_lt_j1,
      lkbRowVec_mk'_lt_snd_eq_strandSucc q t j _ hi_lt_j rfl,
      lkbRowVec_mk'_lt_snd_eq_strandSucc q t j _ hij_lt rfl, hadj_ij]
  · simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      lkbRowVec_mk'_fst_eq_strandSucc q t i _ rfl,
      lkbRowVec_mk'_snd_eq_strand q t j _ rfl, hadj_ji]
  · simp only [vecMul_single_lkbMatrix,
      lkbRowVec_mk'_fst_eq_strandSucc q t i _ rfl,
      lkbRowVec_mk'_lt_snd_eq_strandSucc q t j _ hij_lt rfl,
      lkbRowVec_mk'_lt_snd_eq_strandSucc q t j _ hi_lt_j rfl]

private theorem lkbRowVec_adj_succ_adjPair_right (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) (h : strandSucc i < strandSucc j) :
    lkbRowVec q t j (StrandPair.mk' (strandSucc i) (strandSucc j) h) =
      (t * q ^ 2) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j)
        (strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j)) 1 := by
  have hadj : adjPair j = StrandPair.mk' (strandSucc i) (strandSucc j)
      (strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j) :=
    StrandPair.ext (strand_eq_strandSucc_of_succ hij) rfl
  rw [show StrandPair.mk' (strandSucc i) (strandSucc j) h = adjPair j from hadj.symm,
    lkbRowVec_adjPair, hadj]

private theorem lkbRowVec_adj_succ_adjPair_left (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    lkbRowVec q t j (adjPair i) =
      (1 - q) • Pi.single (adjPair i) 1 +
        q • Pi.single (StrandPair.mk' (strand i) (strandSucc j)
          ((strand_lt_strandSucc i).trans
            (strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j))) 1 +
        (q * (q - 1)) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j)
          (strand_eq_strandSucc_of_succ hij ▸ strand_lt_strandSucc j)) 1 := by
  have hji_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hadj : adjPair j = StrandPair.mk' (strandSucc i) (strandSucc j)
      (hji_eq ▸ strand_lt_strandSucc j) := StrandPair.ext hji_eq rfl
  rw [adjPair_def, lkbRowVec_mk'_snd_eq_strand q t j (strand_lt_strandSucc i) hji_eq.symm,
    ← adjPair_def, hadj]

private theorem lkbRowVec_adj_succ_span (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) (h : strand i < strandSucc j) :
    lkbRowVec q t j (StrandPair.mk' (strand i) (strandSucc j) h) =
      Pi.single (adjPair i) 1 := by
  have hji_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hs0j : strand i < strand j := hji_eq ▸ strand_lt_strandSucc i
  have h₁ := lkbRowVec_mk'_lt_snd_eq_strandSucc q t j h hs0j rfl
  have heq : StrandPair.mk' (strand i) (strand j) hs0j = adjPair i := StrandPair.ext rfl hji_eq
  rwa [heq] at h₁

private theorem lkbMatrix_braid_of_fst_lt (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {x y : Fin n} (hxy : x < y) (hx0 : x < strand i)
    (hyS : y = strand i ∨ y = strandSucc i ∨ y = strandSucc j) :
    Pi.single (StrandPair.mk' x y hxy) 1 ᵥ*
        (lkbMatrix q t i * lkbMatrix q t j * lkbMatrix q t i) =
      Pi.single (StrandPair.mk' x y hxy) 1 ᵥ*
        (lkbMatrix q t j * lkbMatrix q t i * lkbMatrix q t j) := by
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  have hji_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hs01 : strand i < strandSucc i := strand_lt_strandSucc i
  have hs12 : strandSucc i < strandSucc j := hji_eq ▸ strand_lt_strandSucc j
  have hs02 : strand i < strandSucc j := hs01.trans hs12
  have hs0j : strand i < strand j := hji_eq ▸ hs01
  have hxj : x < strand j := hx0.trans hs0j
  have h_adj_j_eq : adjPair j = StrandPair.mk' (strandSucc i) (strandSucc j) hs12 :=
    StrandPair.ext hji_eq rfl
  have hLi1 : ∀ h, lkbRowVec q t i (StrandPair.mk' x (strand i) h) =
      (1 - q) • Pi.single (StrandPair.mk' x (strand i) hx0) 1 +
        q • Pi.single (StrandPair.mk' x (strandSucc i) (hx0.trans hs01)) 1 +
        (q * (q - 1)) • Pi.single (adjPair i) 1 :=
    fun h ↦ lkbRowVec_mk'_snd_eq_strand q t i h rfl
  have hLi2 : ∀ h, lkbRowVec q t i (StrandPair.mk' x (strandSucc i) h) =
      Pi.single (StrandPair.mk' x (strand i) hx0) 1 :=
    fun h ↦ lkbRowVec_mk'_lt_snd_eq_strandSucc q t i h hx0 rfl
  have hLi3 : ∀ h, lkbRowVec q t i (StrandPair.mk' x (strandSucc j) h) =
      Pi.single (StrandPair.mk' x (strandSucc j) (hx0.trans hs02)) 1 :=
    fun h ↦ lkbRowVec_of_straddle q t i hx0 hs12
  have hLj1 : ∀ h, lkbRowVec q t j (StrandPair.mk' x (strand i) h) =
      Pi.single (StrandPair.mk' x (strand i) hx0) 1 :=
    fun h ↦ lkbRowVec_of_lt_or_gt q t j (Or.inl hs0j)
  have hLj2 : ∀ h, lkbRowVec q t j (StrandPair.mk' x (strandSucc i) h) =
      (1 - q) • Pi.single (StrandPair.mk' x (strandSucc i) (hx0.trans hs01)) 1 +
        q • Pi.single (StrandPair.mk' x (strandSucc j) (hx0.trans hs02)) 1 +
        (q * (q - 1)) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j) hs12) 1 :=
    fun h ↦ h_adj_j_eq ▸ lkbRowVec_mk'_snd_eq_strand q t j h hji_eq.symm
  have hLj3 : ∀ h, lkbRowVec q t j (StrandPair.mk' x (strandSucc j) h) =
      Pi.single (StrandPair.mk' x (strandSucc i) (hx0.trans hs01)) 1 := by
    intro h
    have h₁ := lkbRowVec_mk'_lt_snd_eq_strandSucc q t j h hxj rfl
    have heq : StrandPair.mk' x (strand j) hxj =
      StrandPair.mk' x (strandSucc i) (hx0.trans hs01) := StrandPair.ext rfl hji_eq
    rwa [heq] at h₁
  rcases hyS with rfl | rfl | rfl
  · simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      hLi1, hLi2, hLi3, hLj1, hLj2, lkbRowVec_adjPair q t i,
      lkbRowVec_adj_succ_adjPair_left q t hij,
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i (y := strandSucc j) h rfl,
      fun h ↦ lkbRowVec_mk'_fst_eq_strand_lt q t i h rfl hs12]; module
  · simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      hLi1, hLi2, hLi3, hLj1, hLj2, hLj3,
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i (y := strandSucc j) h rfl,
      lkbRowVec_adj_succ_span q t hij]
  · simp only [vecMul_single_lkbMatrix, hLi2, hLi3, hLj1, hLj3]

private theorem lkbMatrix_braid_of_snd_gt (q t : R) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) {x y : Fin n} (hxy : x < y)
    (hxS : x = strand i ∨ x = strandSucc i ∨ x = strandSucc j) (hy2 : strandSucc j < y) :
    Pi.single (StrandPair.mk' x y hxy) 1 ᵥ*
        (lkbMatrix q t i * lkbMatrix q t j * lkbMatrix q t i) =
      Pi.single (StrandPair.mk' x y hxy) 1 ᵥ*
        (lkbMatrix q t j * lkbMatrix q t i * lkbMatrix q t j) := by
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  have hji_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hs01 : strand i < strandSucc i := strand_lt_strandSucc i
  have hs12 : strandSucc i < strandSucc j := hji_eq ▸ strand_lt_strandSucc j
  have hs0j : strand i < strand j := hji_eq ▸ hs01
  have hy1 : strandSucc i < y := hs12.trans hy2
  have hy0 : strand i < y := hs01.trans hy1
  have h_adj_j_eq : adjPair j = StrandPair.mk' (strandSucc i) (strandSucc j) hs12 :=
    StrandPair.ext hji_eq rfl
  have hLi1 : ∀ h, lkbRowVec q t i (StrandPair.mk' (strand i) y h) =
      (t * q * (q - 1)) • Pi.single (adjPair i) 1 +
        (1 - q) • Pi.single (StrandPair.mk' (strand i) y hy0) 1 +
        q • Pi.single (StrandPair.mk' (strandSucc i) y hy1) 1 :=
    fun h ↦ lkbRowVec_mk'_fst_eq_strand_lt q t i h rfl hy1
  have hLi2 : ∀ h, lkbRowVec q t i (StrandPair.mk' (strandSucc i) y h) =
      Pi.single (StrandPair.mk' (strand i) y hy0) 1 :=
    fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i h rfl
  have hLi3 : ∀ h, lkbRowVec q t i (StrandPair.mk' (strandSucc j) y h) =
      Pi.single (StrandPair.mk' (strandSucc j) y hy2) 1 :=
    fun h ↦ lkbRowVec_of_lt_or_gt q t i (Or.inr hs12)
  have hLj1 : ∀ h, lkbRowVec q t j (StrandPair.mk' (strand i) y h) =
      Pi.single (StrandPair.mk' (strand i) y hy0) 1 :=
    fun h ↦ lkbRowVec_of_straddle q t j hs0j hy2
  have hLj2 : ∀ h, lkbRowVec q t j (StrandPair.mk' (strandSucc i) y h) =
      (t * q * (q - 1)) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j) hs12) 1 +
        (1 - q) • Pi.single (StrandPair.mk' (strandSucc i) y hy1) 1 +
        q • Pi.single (StrandPair.mk' (strandSucc j) y hy2) 1 :=
    fun h ↦ h_adj_j_eq ▸ lkbRowVec_mk'_fst_eq_strand_lt q t j h hji_eq.symm hy2
  have hLj3 : ∀ h, lkbRowVec q t j (StrandPair.mk' (strandSucc j) y h) =
      Pi.single (StrandPair.mk' (strandSucc i) y hy1) 1 := by
    intro h
    have h₁ := lkbRowVec_mk'_fst_eq_strandSucc q t j h rfl
    have heq : StrandPair.mk' (strand j) y ((strand_lt_strandSucc j).trans h) =
      StrandPair.mk' (strandSucc i) y hy1 := StrandPair.ext hji_eq rfl
    rwa [heq] at h₁
  rcases hxS with rfl | rfl | rfl
  · simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      hLi1, hLi2, hLi3, hLj1, hLj2, lkbRowVec_adjPair q t i,
      lkbRowVec_adj_succ_adjPair_left q t hij,
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i (y := strandSucc j) h rfl,
      fun h ↦ lkbRowVec_mk'_fst_eq_strand_lt q t i h rfl hs12]; module
  · simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      hLi1, hLi2, hLi3, hLj1, hLj2, hLj3,
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i (y := strandSucc j) h rfl,
      lkbRowVec_adj_succ_span q t hij]
  · simp only [vecMul_single_lkbMatrix, hLi2, hLi3, hLj1, hLj3]

/-- Adjacent elementary Lawrence–Krammer–Bigelow matrices satisfy the Artin braid relation over any
commutative ring. -/
theorem lkbMatrix_braid (q t : R) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    lkbMatrix q t i * lkbMatrix q t j * lkbMatrix q t i =
      lkbMatrix q t j * lkbMatrix q t i * lkbMatrix q t j := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      lkbMatrix q t i * lkbMatrix q t j * lkbMatrix q t i =
        lkbMatrix q t j * lkbMatrix q t i * lkbMatrix q t j by
    rcases h with hij | hji
    · exact hfwd hij
    · exact (hfwd hji).symm
  intro i j hij
  have hji_eq : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have hs12 : strandSucc i < strandSucc j := hji_eq ▸ strand_lt_strandSucc j
  apply ext_of_single_vecMul_pair
  intro x y hxy
  by_cases hdisj : x ≠ strand i ∧ x ≠ strandSucc i ∧ x ≠ strandSucc j ∧
      y ≠ strand i ∧ y ≠ strandSucc i ∧ y ≠ strandSucc j
  · rcases hdisj with ⟨hx0, hx1, hx2, hy0, hy1, hy2⟩
    have hdi : x ≠ strand i ∧ x ≠ strandSucc i ∧ y ≠ strand i ∧ y ≠ strandSucc i :=
      ⟨hx0, hx1, hy0, hy1⟩
    have hdj : x ≠ strand j ∧ x ≠ strandSucc j ∧ y ≠ strand j ∧ y ≠ strandSucc j :=
      ⟨hji_eq ▸ hx1, hx2, hji_eq ▸ hy1, hy2⟩
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    simp only [vecMul_single_lkbMatrix, lkbRowVec_mk'_disjoint q t i hxy hdi,
      lkbRowVec_mk'_disjoint q t j hxy hdj]
  have hcases :
      (x < strand i ∧ (y = strand i ∨ y = strandSucc i ∨ y = strandSucc j)) ∨
      ((x = strand i ∨ x = strandSucc i ∨ x = strandSucc j) ∧ strandSucc j < y) ∨
      (x = strand i ∧ y = strandSucc i) ∨
      (x = strand i ∧ y = strandSucc j) ∨
      (x = strandSucc i ∧ y = strandSucc j) := by
    simp only [Fin.lt_def, Fin.ext_iff, val_strand, val_strandSucc, not_and_or, not_ne_iff]
      at hij hxy hdisj ⊢
    omega
  rcases hcases with ⟨hx0, hyS⟩ | ⟨hxS, hy2⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact lkbMatrix_braid_of_fst_lt q t hij hxy hx0 hyS
  · exact lkbMatrix_braid_of_snd_gt q t hij hxy hxS hy2
  · have hLi_adj : ∀ h, lkbRowVec q t i (StrandPair.mk' (strand i) (strandSucc i) h) =
        (t * q ^ 2) • Pi.single (adjPair i) 1 := fun _ ↦ lkbRowVec_adjPair q t i
    have hLj_adj : ∀ h, lkbRowVec q t j (StrandPair.mk' (strand i) (strandSucc i) h) =
        (1 - q) • Pi.single (adjPair i) 1 +
          q • Pi.single (StrandPair.mk' (strand i) (strandSucc j)
            ((strand_lt_strandSucc i).trans hs12)) 1 +
          (q * (q - 1)) • Pi.single (StrandPair.mk' (strandSucc i) (strandSucc j) hs12) 1 :=
      fun _ ↦ lkbRowVec_adj_succ_adjPair_left q t hij
    rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      hLi_adj, hLj_adj, lkbRowVec_adjPair q t i,
      lkbRowVec_adj_succ_adjPair_left q t hij,
      lkbRowVec_adj_succ_adjPair_right q t hij,
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i (y := strandSucc j) h rfl,
      fun h ↦ lkbRowVec_mk'_fst_eq_strand_lt q t i h rfl hs12,
      lkbRowVec_adj_succ_span q t hij]; module
  · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    simp only [vecMul_single_lkbMatrix, Matrix.add_vecMul, Matrix.smul_vecMul,
      lkbRowVec_adjPair q t i, lkbRowVec_adj_succ_adjPair_left q t hij,
      lkbRowVec_adj_succ_adjPair_right q t hij,
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i (y := strandSucc j) h rfl,
      fun h ↦ lkbRowVec_mk'_fst_eq_strand_lt q t i h rfl hs12,
      lkbRowVec_adj_succ_span q t hij]; module
  · rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
    simp only [vecMul_single_lkbMatrix, Matrix.smul_vecMul,
      lkbRowVec_adjPair q t i, lkbRowVec_adj_succ_adjPair_right q t hij,
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i (y := strandSucc j) h rfl,
      lkbRowVec_adj_succ_span q t hij]

/-- Universal cubic factorization `(L_i - 1)(L_i + q)(L_i - t q^2) = 0` for Bigelow's elementary
Lawrence–Krammer–Bigelow matrix over an arbitrary commutative ring. -/
theorem lkbMatrix_cubic (q t : R) (i : Fin (n - 1)) :
    (lkbMatrix q t i - 1) * (lkbMatrix q t i + q • 1) *
      (lkbMatrix q t i - (t * q ^ 2) • 1) = 0 := by
  apply ext_of_single_vecMul_pair
  intro j k hjk
  rw [Matrix.vecMul_zero, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul]
  rcases strandPair_rel_cases i hjk with ⟨hj, hk | rfl | rfl | hk⟩ | ⟨rfl, rfl | hk⟩ | rfl | hj
  · have h0 : Pi.single (StrandPair.mk' j k hjk) 1 ᵥ* (lkbMatrix q t i - 1) = 0 := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_single_lkbMatrix,
        lkbRowVec_of_lt_or_gt q t i (p := StrandPair.mk' j k hjk) (Or.inl hk), sub_self]
    rw [h0, Matrix.zero_vecMul, Matrix.zero_vecMul]
  · have hLi1 : ∀ h, lkbRowVec q t i (StrandPair.mk' j (strand i) h) =
        (1 - q) • Pi.single (StrandPair.mk' j (strand i) hj) 1 +
          q • Pi.single (StrandPair.mk' j (strandSucc i) (hj.trans (strand_lt_strandSucc i))) 1 +
          (q * (q - 1)) • Pi.single (adjPair i) 1 :=
      fun h ↦ lkbRowVec_mk'_snd_eq_strand q t i h rfl
    have hLi2 : ∀ h, lkbRowVec q t i (StrandPair.mk' j (strandSucc i) h) =
        Pi.single (StrandPair.mk' j (strand i) hj) 1 :=
      fun h ↦ lkbRowVec_mk'_lt_snd_eq_strandSucc q t i h hj rfl
    simp only [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.add_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, vecMul_single_lkbMatrix,
      hLi1, hLi2, lkbRowVec_adjPair]; module
  · have hLi1 : ∀ h, lkbRowVec q t i (StrandPair.mk' j (strand i) h) =
        (1 - q) • Pi.single (StrandPair.mk' j (strand i) hj) 1 +
          q • Pi.single (StrandPair.mk' j (strandSucc i) (hj.trans (strand_lt_strandSucc i))) 1 +
          (q * (q - 1)) • Pi.single (adjPair i) 1 :=
      fun h ↦ lkbRowVec_mk'_snd_eq_strand q t i h rfl
    have hLi2 : ∀ h, lkbRowVec q t i (StrandPair.mk' j (strandSucc i) h) =
        Pi.single (StrandPair.mk' j (strand i) hj) 1 :=
      fun h ↦ lkbRowVec_mk'_lt_snd_eq_strandSucc q t i h hj rfl
    simp only [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.add_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, vecMul_single_lkbMatrix,
      hLi1, hLi2, lkbRowVec_adjPair]; module
  · have h0 : Pi.single (StrandPair.mk' j k hjk) 1 ᵥ* (lkbMatrix q t i - 1) = 0 := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_single_lkbMatrix,
        lkbRowVec_of_straddle q t i (p := StrandPair.mk' j k hjk) hj hk, sub_self]
    rw [h0, Matrix.zero_vecMul, Matrix.zero_vecMul]
  · rw [show StrandPair.mk' (strand i) (strandSucc i) hjk = adjPair i from (adjPair_def i).symm]
    simp only [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.add_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, vecMul_single_lkbMatrix,
      lkbRowVec_adjPair]; module
  · have hLi1 : ∀ h, lkbRowVec q t i (StrandPair.mk' (strand i) k h) =
        (t * q * (q - 1)) • Pi.single (adjPair i) 1 +
          (1 - q) • Pi.single (StrandPair.mk' (strand i) k ((strand_lt_strandSucc i).trans hk)) 1 +
          q • Pi.single (StrandPair.mk' (strandSucc i) k hk) 1 :=
      fun h ↦ lkbRowVec_mk'_fst_eq_strand_lt q t i h rfl hk
    have hLi2 : ∀ h, lkbRowVec q t i (StrandPair.mk' (strandSucc i) k h) =
        Pi.single (StrandPair.mk' (strand i) k ((strand_lt_strandSucc i).trans hk)) 1 :=
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i h rfl
    simp only [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.add_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, vecMul_single_lkbMatrix,
      hLi1, hLi2, lkbRowVec_adjPair]; module
  · have hLi1 : ∀ h, lkbRowVec q t i (StrandPair.mk' (strand i) k h) =
        (t * q * (q - 1)) • Pi.single (adjPair i) 1 +
          (1 - q) • Pi.single (StrandPair.mk' (strand i) k
            ((strand_lt_strandSucc i).trans hjk)) 1 +
          q • Pi.single (StrandPair.mk' (strandSucc i) k hjk) 1 :=
      fun h ↦ lkbRowVec_mk'_fst_eq_strand_lt q t i h rfl hjk
    have hLi2 : ∀ h, lkbRowVec q t i (StrandPair.mk' (strandSucc i) k h) =
        Pi.single (StrandPair.mk' (strand i) k ((strand_lt_strandSucc i).trans hjk)) 1 :=
      fun h ↦ lkbRowVec_mk'_fst_eq_strandSucc q t i h rfl
    simp only [Matrix.vecMul_sub, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.add_vecMul, Matrix.sub_vecMul, Matrix.smul_vecMul, vecMul_single_lkbMatrix,
      hLi1, hLi2, lkbRowVec_adjPair]; module
  · have h0 : Pi.single (StrandPair.mk' j k hjk) 1 ᵥ* (lkbMatrix q t i - 1) = 0 := by
      rw [Matrix.vecMul_sub, Matrix.vecMul_one, vecMul_single_lkbMatrix,
        lkbRowVec_of_lt_or_gt q t i (p := StrandPair.mk' j k hjk) (Or.inr hj), sub_self]
    rw [h0, Matrix.zero_vecMul, Matrix.zero_vecMul]

/-- Expanded universal cubic polynomial identity
`L_i^3 - (1 - q + t q^2) L_i^2 + (-q + t q^2 (1 - q)) L_i + t q^3 I = 0`. -/
theorem lkbMatrix_pow_three (q t : R) (i : Fin (n - 1)) :
    lkbMatrix q t i ^ 3 - (1 - q + t * q ^ 2) • lkbMatrix q t i ^ 2 +
      (-q + t * q ^ 2 * (1 - q)) • lkbMatrix q t i + (t * q ^ 3) • 1 = 0 := by
  set L := lkbMatrix q t i
  have hexp : L ^ 3 - (1 - q + t * q ^ 2) • L ^ 2 + (-q + t * q ^ 2 * (1 - q)) • L +
      (t * q ^ 3) • 1 = (L - 1) * (L + q • 1) * (L - (t * q ^ 2) • 1) := by
    simp only [pow_three, sq, sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm,
      one_mul, mul_one, mul_assoc, smul_add, smul_sub, smul_smul]; module
  rw [hexp, lkbMatrix_cubic]

/-- Explicit polynomial inverse of `lkbMatrix (q : R) (t : R) i` when `q, t : Rˣ` are units. -/
def lkbInvMatrix (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) : Matrix (StrandPair n) (StrandPair n) R :=
  -(((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3) •
    (lkbMatrix (q : R) (t : R) i ^ 2 -
      (1 - (q : R) + (t : R) * (q : R) ^ 2) • lkbMatrix (q : R) (t : R) i +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • 1)

/-- Definitional unfolding of `lkbInvMatrix`. -/
theorem lkbInvMatrix_def (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    lkbInvMatrix q t i =
      -(((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3) •
        (lkbMatrix (q : R) (t : R) i ^ 2 -
          (1 - (q : R) + (t : R) * (q : R) ^ 2) • lkbMatrix (q : R) (t : R) i +
          (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • 1) := (rfl)

private theorem unit_inv_cancel_tq3 (q t : Rˣ) :
    (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3) * ((t : R) * (q : R) ^ 3) = 1 := by
  calc
    (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 3) * ((t : R) * (q : R) ^ 3) =
        ((t⁻¹ : Rˣ) * (t : R)) * (((q⁻¹ : Rˣ) : R) * (q : R)) ^ 3 := by ring
    _ = 1 := by simp

/-- Right inverse identity `lkbMatrix (q : R) (t : R) i * lkbInvMatrix q t i = 1`. -/
@[simp, grind =]
theorem lkbMatrix_mul_lkbInvMatrix (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    lkbMatrix (q : R) (t : R) i * lkbInvMatrix q t i = 1 := by
  set L := lkbMatrix (q : R) (t : R) i
  have hpow := eq_neg_of_add_eq_zero_left (lkbMatrix_pow_three (q : R) (t : R) i)
  have hmul : L * (L ^ 2 - (1 - (q : R) + (t : R) * (q : R) ^ 2) • L +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • 1) =
      L ^ 3 - (1 - (q : R) + (t : R) * (q : R) ^ 2) • L ^ 2 +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • L := by
    simp only [pow_three, sq, mul_add, mul_sub, mul_smul_comm, mul_one, mul_assoc]
  rw [lkbInvMatrix_def, neg_smul, mul_neg, mul_smul_comm, hmul, hpow, smul_neg, neg_neg,
    smul_smul, unit_inv_cancel_tq3, one_smul]

/-- Left inverse identity `lkbInvMatrix q t i * lkbMatrix (q : R) (t : R) i = 1`. -/
@[simp, grind =]
theorem lkbInvMatrix_mul_lkbMatrix (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    lkbInvMatrix q t i * lkbMatrix (q : R) (t : R) i = 1 := by
  set L := lkbMatrix (q : R) (t : R) i
  have hpow := eq_neg_of_add_eq_zero_left (lkbMatrix_pow_three (q : R) (t : R) i)
  have hmul : (L ^ 2 - (1 - (q : R) + (t : R) * (q : R) ^ 2) • L +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • 1) * L =
      L ^ 3 - (1 - (q : R) + (t : R) * (q : R) ^ 2) • L ^ 2 +
      (-(q : R) + (t : R) * (q : R) ^ 2 * (1 - (q : R))) • L := by
    simp only [pow_three, sq, add_mul, sub_mul, smul_mul_assoc, one_mul, mul_assoc]
  rw [lkbInvMatrix_def, neg_smul, neg_mul, smul_mul_assoc, hmul, hpow, smul_neg, neg_neg,
    smul_smul, unit_inv_cancel_tq3, one_smul]

/-- Matrix inverse of `lkbMatrix (q : R) (t : R) i` equals `lkbInvMatrix q t i`. -/
@[simp, grind =]
theorem inv_lkbMatrix (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (lkbMatrix (q : R) (t : R) i)⁻¹ = lkbInvMatrix q t i :=
  Matrix.inv_eq_right_inv (lkbMatrix_mul_lkbInvMatrix q t i)

/-- Scalar base-change of `lkbInvMatrix` along a ring homomorphism `f : R →+* S`. -/
@[grind =]
theorem RingHom.mapMatrix_lkbInvMatrix {S : Type*} [CommRing S] (f : R →+* S) (q t : Rˣ) {n : ℕ}
    (i : Fin (n - 1)) :
    f.mapMatrix (lkbInvMatrix q t i) = lkbInvMatrix (Units.map f q) (Units.map f t) i := by
  set q' := Units.map (f : R →* S) q
  set t' := Units.map (f : R →* S) t
  have hmul : lkbMatrix (q' : S) (t' : S) i * f.mapMatrix (lkbInvMatrix q t i) = 1 := by
    change lkbMatrix (f q) (f t) i * f.mapMatrix (lkbInvMatrix q t i) = 1
    rw [← RingHom.mapMatrix_lkbMatrix, ← map_mul, lkbMatrix_mul_lkbInvMatrix, map_one]
  calc
    f.mapMatrix (lkbInvMatrix q t i) =
        (lkbInvMatrix q' t' i * lkbMatrix (q' : S) (t' : S) i) *
          f.mapMatrix (lkbInvMatrix q t i) := by rw [lkbInvMatrix_mul_lkbMatrix, one_mul]
    _ = lkbInvMatrix q' t' i *
          (lkbMatrix (q' : S) (t' : S) i * f.mapMatrix (lkbInvMatrix q t i)) := by rw [mul_assoc]
    _ = lkbInvMatrix q' t' i := by rw [hmul, mul_one]

/-- The `i`-th elementary Lawrence–Krammer–Bigelow operator in Bigelow's row convention as an
element of `Matrix.GeneralLinearGroup (StrandPair n) R` for unit parameters `q, t : Rˣ`. -/
def lkbGL (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup (StrandPair n) R where
  val := lkbMatrix (q : R) (t : R) i
  inv := lkbInvMatrix q t i
  val_inv := lkbMatrix_mul_lkbInvMatrix q t i
  inv_val := lkbInvMatrix_mul_lkbMatrix q t i

/-- Definitional unfolding of `lkbGL`. -/
theorem lkbGL_def (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    lkbGL q t i =
      ⟨lkbMatrix (q : R) (t : R) i, lkbInvMatrix q t i,
        lkbMatrix_mul_lkbInvMatrix q t i, lkbInvMatrix_mul_lkbMatrix q t i⟩ := (rfl)

/-- Underlying matrix of `lkbGL q t i` is `lkbMatrix (q : R) (t : R) i`. -/
@[simp, grind =]
theorem coe_lkbGL (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (lkbGL q t i : Matrix (StrandPair n) (StrandPair n) R) = lkbMatrix (q : R) (t : R) i := (rfl)

/-- Underlying matrix of `(lkbGL q t i)⁻¹` is `lkbInvMatrix q t i`. -/
@[grind =]
theorem coe_lkbGL_inv (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    ((lkbGL q t i)⁻¹ : Matrix.GeneralLinearGroup (StrandPair n) R).val =
      lkbInvMatrix q t i := (rfl)

/-- Distant `lkbGL` operators commute. -/
theorem lkbGL_mul_comm (q t : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    lkbGL q t i * lkbGL q t j = lkbGL q t j * lkbGL q t i := by
  apply Units.ext
  simpa only [Units.val_mul, coe_lkbGL] using lkbMatrix_mul_comm (q : R) (t : R) h

/-- Adjacent `lkbGL` operators satisfy the Artin braid relation. -/
theorem lkbGL_braid (q t : Rˣ) {i j : Fin (n - 1)}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    lkbGL q t i * lkbGL q t j * lkbGL q t i = lkbGL q t j * lkbGL q t i * lkbGL q t j := by
  apply Units.ext
  simpa only [Units.val_mul, coe_lkbGL] using lkbMatrix_braid (q : R) (t : R) h

/-- Scalar base-change of `lkbGL` along a ring homomorphism `f : R →+* S`. -/
@[simp, grind =]
theorem map_lkbGL {S : Type*} [CommRing S] (f : R →+* S) (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    Matrix.GeneralLinearGroup.map f (lkbGL q t i) =
      lkbGL (Units.map f q) (Units.map f t) i := by
  apply Units.ext
  exact RingHom.mapMatrix_lkbMatrix f (q : R) (t : R) i

/-- Bigelow's row-action Lawrence–Krammer–Bigelow representation
`TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (StrandPair n) R` sending `sigma i ↦ lkbGL q t i`
for unit parameters `q, t : Rˣ`. -/
def lkbRep (q t : Rˣ) {n : ℕ} :
    TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (StrandPair n) R :=
  TauCeti.BraidGroup.lift (lkbGL q t) (fun h ↦ lkbGL_mul_comm q t h) (fun h ↦ lkbGL_braid q t h)

/-- Definitional unfolding of `lkbRep`. -/
theorem lkbRep_def (q t : Rˣ) {n : ℕ} :
    lkbRep q t (n := n) =
      TauCeti.BraidGroup.lift (lkbGL q t) (fun h ↦ lkbGL_mul_comm q t h)
        (fun h ↦ lkbGL_braid q t h) := (rfl)

/-- Action of `lkbRep q t` on an elementary braid generator `sigma i`. -/
@[simp, grind =]
theorem lkbRep_sigma (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    lkbRep q t (sigma i) = lkbGL q t i :=
  TauCeti.BraidGroup.lift_sigma _ _ _ i

/-- Underlying matrix of `lkbRep q t (sigma i)` is `lkbMatrix (q : R) (t : R) i`. -/
theorem coe_lkbRep_sigma (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (lkbRep q t (sigma i) : Matrix (StrandPair n) (StrandPair n) R) =
      lkbMatrix (q : R) (t : R) i := by
  rw [lkbRep_sigma, coe_lkbGL]

/-- Underlying matrix of `lkbRep q t (sigma i)⁻¹` is `lkbInvMatrix q t i`. -/
theorem coe_lkbRep_sigma_inv (q t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (lkbRep q t (sigma i)⁻¹ : Matrix (StrandPair n) (StrandPair n) R) = lkbInvMatrix q t i := by
  rw [map_inv, lkbRep_sigma, coe_lkbGL_inv]

/-- Uniqueness of `lkbRep`: any group homomorphism agreeing with `lkbGL q t` on every generator
`sigma i` equals `lkbRep q t`. -/
theorem eq_lkbRep_of_sigma {q t : Rˣ} {f : TauCeti.BraidGroup n →* GL (StrandPair n) R}
    (hf : ∀ i : Fin (n - 1), f (sigma i) = lkbGL q t i) : f = lkbRep q t :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by rw [hf i, lkbRep_sigma]

/-- Scalar base-change of `lkbRep` along a ring homomorphism `f : R →+* S`. -/
@[simp, grind =]
theorem map_comp_lkbRep {S : Type*} [CommRing S] (f : R →+* S) (q t : Rˣ) {n : ℕ} :
    (Matrix.GeneralLinearGroup.map f).comp (lkbRep q t (n := n)) =
      lkbRep (Units.map f q) (Units.map f t) :=
  TauCeti.BraidGroup.hom_ext fun i ↦ by simp

/-- Elementwise scalar base-change of `lkbRep` along a ring homomorphism `f : R →+* S`. -/
@[simp, grind =]
theorem map_lkbRep_apply {S : Type*} [CommRing S] (f : R →+* S) (q t : Rˣ) {n : ℕ}
    (b : TauCeti.BraidGroup n) :
    Matrix.GeneralLinearGroup.map f (lkbRep q t b) =
      lkbRep (Units.map f q) (Units.map f t) b :=
  DFunLike.congr_fun (map_comp_lkbRep f q t) b

end BraidAndRepresentation

/-! ### 3. Lexicographic Coordinates and Explicit Matrices for `n = 3` and `n = 4` -/

section ExplicitLowStrands

variable {R : Type*} [CommRing R]

/-- Order-lexicographic equivalence `Fin 3 ≃ StrandPair 3` mapping `0 ↦ (0, 1)`, `1 ↦ (0, 2)`,
`2 ↦ (1, 2)`. -/
def strandPairThreeEquiv : Fin 3 ≃ StrandPair 3 where
  toFun
    | ⟨0, _⟩ => StrandPair.mk' 0 1 (by decide)
    | ⟨1, _⟩ => StrandPair.mk' 0 2 (by decide)
    | ⟨2, _⟩ => StrandPair.mk' 1 2 (by decide)
  invFun p :=
    if p.1.1 = 0 then
      if p.1.2 = 1 then 0 else 1
    else 2
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, hxy⟩
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by decide)

/-- Evaluation of `strandPairThreeEquiv` at `0 : Fin 3`. -/
@[simp, grind =]
theorem strandPairThreeEquiv_zero :
    strandPairThreeEquiv 0 = StrandPair.mk' 0 1 (by decide) := (rfl)

/-- Evaluation of `strandPairThreeEquiv` at `1 : Fin 3`. -/
@[simp, grind =]
theorem strandPairThreeEquiv_one :
    strandPairThreeEquiv 1 = StrandPair.mk' 0 2 (by decide) := (rfl)

/-- Evaluation of `strandPairThreeEquiv` at `2 : Fin 3`. -/
@[simp, grind =]
theorem strandPairThreeEquiv_two :
    strandPairThreeEquiv 2 = StrandPair.mk' 1 2 (by decide) := (rfl)

/-- Evaluation of `strandPairThreeEquiv.symm` on `(0, 1)`. -/
@[simp, grind =]
theorem strandPairThreeEquiv_symm_zero_one (h : (0 : Fin 3) < 1) :
    strandPairThreeEquiv.symm (StrandPair.mk' 0 1 h) = 0 := (rfl)

/-- Evaluation of `strandPairThreeEquiv.symm` on `(0, 2)`. -/
@[simp, grind =]
theorem strandPairThreeEquiv_symm_zero_two (h : (0 : Fin 3) < 2) :
    strandPairThreeEquiv.symm (StrandPair.mk' 0 2 h) = 1 := (rfl)

/-- Evaluation of `strandPairThreeEquiv.symm` on `(1, 2)`. -/
@[simp, grind =]
theorem strandPairThreeEquiv_symm_one_two (h : (1 : Fin 3) < 2) :
    strandPairThreeEquiv.symm (StrandPair.mk' 1 2 h) = 2 := (rfl)

/-- Order-lexicographic equivalence `Fin 6 ≃ StrandPair 4` mapping `0 ↦ (0, 1)`, `1 ↦ (0, 2)`,
`2 ↦ (0, 3)`, `3 ↦ (1, 2)`, `4 ↦ (1, 3)`, `5 ↦ (2, 3)`. -/
def strandPairFourEquiv : Fin 6 ≃ StrandPair 4 where
  toFun
    | ⟨0, _⟩ => StrandPair.mk' 0 1 (by decide)
    | ⟨1, _⟩ => StrandPair.mk' 0 2 (by decide)
    | ⟨2, _⟩ => StrandPair.mk' 0 3 (by decide)
    | ⟨3, _⟩ => StrandPair.mk' 1 2 (by decide)
    | ⟨4, _⟩ => StrandPair.mk' 1 3 (by decide)
    | ⟨5, _⟩ => StrandPair.mk' 2 3 (by decide)
  invFun p :=
    if p.1.1 = 0 then
      if p.1.2 = 1 then 0 else if p.1.2 = 2 then 1 else 2
    else if p.1.1 = 1 then
      if p.1.2 = 2 then 3 else 4
    else 5
  left_inv k := by fin_cases k <;> rfl
  right_inv p := by
    rcases p with ⟨⟨x, y⟩, hxy⟩
    fin_cases x <;> fin_cases y <;> first | rfl | exact absurd hxy (by decide)

/-- Evaluation of `strandPairFourEquiv` at `0 : Fin 6`. -/
@[simp, grind =]
theorem strandPairFourEquiv_zero :
    strandPairFourEquiv 0 = StrandPair.mk' 0 1 (by decide) := (rfl)

/-- Evaluation of `strandPairFourEquiv` at `1 : Fin 6`. -/
@[simp, grind =]
theorem strandPairFourEquiv_one :
    strandPairFourEquiv 1 = StrandPair.mk' 0 2 (by decide) := (rfl)

/-- Evaluation of `strandPairFourEquiv` at `2 : Fin 6`. -/
@[simp, grind =]
theorem strandPairFourEquiv_two :
    strandPairFourEquiv 2 = StrandPair.mk' 0 3 (by decide) := (rfl)

/-- Evaluation of `strandPairFourEquiv` at `3 : Fin 6`. -/
@[simp, grind =]
theorem strandPairFourEquiv_three :
    strandPairFourEquiv 3 = StrandPair.mk' 1 2 (by decide) := (rfl)

/-- Evaluation of `strandPairFourEquiv` at `4 : Fin 6`. -/
@[simp, grind =]
theorem strandPairFourEquiv_four :
    strandPairFourEquiv 4 = StrandPair.mk' 1 3 (by decide) := (rfl)

/-- Evaluation of `strandPairFourEquiv` at `5 : Fin 6`. -/
@[simp, grind =]
theorem strandPairFourEquiv_five :
    strandPairFourEquiv 5 = StrandPair.mk' 2 3 (by decide) := (rfl)

/-- Evaluation of `strandPairFourEquiv.symm` on `(0, 1)`. -/
@[simp, grind =]
theorem strandPairFourEquiv_symm_zero_one (h : (0 : Fin 4) < 1) :
    strandPairFourEquiv.symm (StrandPair.mk' 0 1 h) = 0 := (rfl)

/-- Evaluation of `strandPairFourEquiv.symm` on `(0, 2)`. -/
@[simp, grind =]
theorem strandPairFourEquiv_symm_zero_two (h : (0 : Fin 4) < 2) :
    strandPairFourEquiv.symm (StrandPair.mk' 0 2 h) = 1 := (rfl)

/-- Evaluation of `strandPairFourEquiv.symm` on `(0, 3)`. -/
@[simp, grind =]
theorem strandPairFourEquiv_symm_zero_three (h : (0 : Fin 4) < 3) :
    strandPairFourEquiv.symm (StrandPair.mk' 0 3 h) = 2 := (rfl)

/-- Evaluation of `strandPairFourEquiv.symm` on `(1, 2)`. -/
@[simp, grind =]
theorem strandPairFourEquiv_symm_one_two (h : (1 : Fin 4) < 2) :
    strandPairFourEquiv.symm (StrandPair.mk' 1 2 h) = 3 := (rfl)

/-- Evaluation of `strandPairFourEquiv.symm` on `(1, 3)`. -/
@[simp, grind =]
theorem strandPairFourEquiv_symm_one_three (h : (1 : Fin 4) < 3) :
    strandPairFourEquiv.symm (StrandPair.mk' 1 3 h) = 4 := (rfl)

/-- Evaluation of `strandPairFourEquiv.symm` on `(2, 3)`. -/
@[simp, grind =]
theorem strandPairFourEquiv_symm_two_three (h : (2 : Fin 4) < 3) :
    strandPairFourEquiv.symm (StrandPair.mk' 2 3 h) = 5 := (rfl)

/-- The `3 × 3` elementary Lawrence–Krammer–Bigelow matrix on `3` strands in lexicographic
coordinates `Fin 3`. -/
def lkbMatrixThree (q t : R) (i : Fin 2) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.reindex strandPairThreeEquiv.symm strandPairThreeEquiv.symm (lkbMatrix q t i)

/-- Definitional unfolding of `lkbMatrixThree`. -/
theorem lkbMatrixThree_def (q t : R) (i : Fin 2) :
    lkbMatrixThree q t i =
      Matrix.reindex strandPairThreeEquiv.symm strandPairThreeEquiv.symm (lkbMatrix q t i) := (rfl)

/-- Entrywise evaluation of `lkbMatrixThree`. -/
@[simp, grind =]
theorem lkbMatrixThree_apply (q t : R) (i : Fin 2) (a b : Fin 3) :
    lkbMatrixThree q t i a b =
      lkbMatrix q t i (strandPairThreeEquiv a) (strandPairThreeEquiv b) := (rfl)

/-- Scalar base-change of `lkbMatrixThree` along a ring homomorphism `f : R →+* S`. -/
@[grind =]
theorem RingHom.mapMatrix_lkbMatrixThree {S : Type*} [CommRing S] (f : R →+* S) (q t : R)
    (i : Fin 2) :
    f.mapMatrix (lkbMatrixThree q t i) = lkbMatrixThree (f q) (f t) i := by
  ext a b
  exact map_lkbRowVec f q t i (strandPairThreeEquiv a) (strandPairThreeEquiv b)

/-- The `6 × 6` elementary Lawrence–Krammer–Bigelow matrix on `4` strands in lexicographic
coordinates `Fin 6`. -/
def lkbMatrixFour (q t : R) (i : Fin 3) : Matrix (Fin 6) (Fin 6) R :=
  Matrix.reindex strandPairFourEquiv.symm strandPairFourEquiv.symm (lkbMatrix q t i)

/-- Definitional unfolding of `lkbMatrixFour`. -/
theorem lkbMatrixFour_def (q t : R) (i : Fin 3) :
    lkbMatrixFour q t i =
      Matrix.reindex strandPairFourEquiv.symm strandPairFourEquiv.symm (lkbMatrix q t i) := (rfl)

/-- Entrywise evaluation of `lkbMatrixFour`. -/
@[simp, grind =]
theorem lkbMatrixFour_apply (q t : R) (i : Fin 3) (a b : Fin 6) :
    lkbMatrixFour q t i a b =
      lkbMatrix q t i (strandPairFourEquiv a) (strandPairFourEquiv b) := (rfl)

/-- Scalar base-change of `lkbMatrixFour` along a ring homomorphism `f : R →+* S`. -/
@[grind =]
theorem RingHom.mapMatrix_lkbMatrixFour {S : Type*} [CommRing S] (f : R →+* S) (q t : R)
    (i : Fin 3) :
    f.mapMatrix (lkbMatrixFour q t i) = lkbMatrixFour (f q) (f t) i := by
  ext a b
  exact map_lkbRowVec f q t i (strandPairFourEquiv a) (strandPairFourEquiv b)

/-- The `3 × 3` Lawrence–Krammer–Bigelow representation of `TauCeti.BraidGroup 3` in lexicographic
coordinates `Fin 3`. -/
def lkbRepThree (q t : Rˣ) : TauCeti.BraidGroup 3 →* Matrix.GeneralLinearGroup (Fin 3) R :=
  (Matrix.GeneralLinearGroup.reindex R strandPairThreeEquiv.symm).toMonoidHom.comp (lkbRep q t)

/-- Definitional unfolding of `lkbRepThree`. -/
theorem lkbRepThree_def (q t : Rˣ) :
    lkbRepThree q t =
      (Matrix.GeneralLinearGroup.reindex R strandPairThreeEquiv.symm).toMonoidHom.comp
        (lkbRep q t) := (rfl)

/-- Underlying matrix of `lkbRepThree q t b` equals `lkbRep q t b` reindexed along
`strandPairThreeEquiv.symm`. -/
@[simp, grind =]
theorem coe_lkbRepThree (q t : Rˣ) (b : TauCeti.BraidGroup 3) :
    (lkbRepThree q t b : Matrix (Fin 3) (Fin 3) R) =
      Matrix.reindex strandPairThreeEquiv.symm strandPairThreeEquiv.symm
        (lkbRep q t b : Matrix (StrandPair 3) (StrandPair 3) R) := (rfl)

/-- Underlying matrix of `lkbRepThree q t (sigma i)` is `lkbMatrixThree (q : R) (t : R) i`. -/
@[grind =]
theorem coe_lkbRepThree_sigma (q t : Rˣ) (i : Fin 2) :
    (lkbRepThree q t (sigma i) : Matrix (Fin 3) (Fin 3) R) =
      lkbMatrixThree (q : R) (t : R) i := by
  rw [coe_lkbRepThree, coe_lkbRep_sigma, lkbMatrixThree_def]

/-- The `6 × 6` Lawrence–Krammer–Bigelow representation of `TauCeti.BraidGroup 4` in lexicographic
coordinates `Fin 6`. -/
def lkbRepFour (q t : Rˣ) : TauCeti.BraidGroup 4 →* Matrix.GeneralLinearGroup (Fin 6) R :=
  (Matrix.GeneralLinearGroup.reindex R strandPairFourEquiv.symm).toMonoidHom.comp (lkbRep q t)

/-- Definitional unfolding of `lkbRepFour`. -/
theorem lkbRepFour_def (q t : Rˣ) :
    lkbRepFour q t =
      (Matrix.GeneralLinearGroup.reindex R strandPairFourEquiv.symm).toMonoidHom.comp
        (lkbRep q t) := (rfl)

/-- Underlying matrix of `lkbRepFour q t b` equals `lkbRep q t b` reindexed along
`strandPairFourEquiv.symm`. -/
@[simp, grind =]
theorem coe_lkbRepFour (q t : Rˣ) (b : TauCeti.BraidGroup 4) :
    (lkbRepFour q t b : Matrix (Fin 6) (Fin 6) R) =
      Matrix.reindex strandPairFourEquiv.symm strandPairFourEquiv.symm
        (lkbRep q t b : Matrix (StrandPair 4) (StrandPair 4) R) := (rfl)

/-- Underlying matrix of `lkbRepFour q t (sigma i)` is `lkbMatrixFour (q : R) (t : R) i`. -/
@[grind =]
theorem coe_lkbRepFour_sigma (q t : Rˣ) (i : Fin 3) :
    (lkbRepFour q t (sigma i) : Matrix (Fin 6) (Fin 6) R) =
      lkbMatrixFour (q : R) (t : R) i := by
  rw [coe_lkbRepFour, coe_lkbRep_sigma, lkbMatrixFour_def]

private theorem lkbRowVec_val_apply (q t : R) {n : ℕ} (i : Fin (n - 1)) (p r : StrandPair n) :
    lkbRowVec q t i p r =
      if p.1.1.1 = i.1 + 1 then
        if r.1.1.1 = i.1 ∧ r.1.2.1 = p.1.2.1 then 1 else 0
      else if p.1.1.1 = i.1 then
        if p.1.2.1 = i.1 + 1 then
          if r.1.1.1 = i.1 ∧ r.1.2.1 = i.1 + 1 then t * q ^ 2 else 0
        else
          (if r.1.1.1 = i.1 ∧ r.1.2.1 = i.1 + 1 then t * q * (q - 1) else 0) +
            (if r.1.1.1 = p.1.1.1 ∧ r.1.2.1 = p.1.2.1 then 1 - q else 0) +
            (if r.1.1.1 = i.1 + 1 ∧ r.1.2.1 = p.1.2.1 then q else 0)
      else if p.1.2.1 = i.1 then
        (if r.1.1.1 = p.1.1.1 ∧ r.1.2.1 = p.1.2.1 then 1 - q else 0) +
          (if r.1.1.1 = p.1.1.1 ∧ r.1.2.1 = i.1 + 1 then q else 0) +
          (if r.1.1.1 = i.1 ∧ r.1.2.1 = i.1 + 1 then q * (q - 1) else 0)
      else if p.1.2.1 = i.1 + 1 then
        if r.1.1.1 = p.1.1.1 ∧ r.1.2.1 = i.1 then 1 else 0
      else
        if r.1.1.1 = p.1.1.1 ∧ r.1.2.1 = p.1.2.1 then 1 else 0 := by
  have hmk : ∀ (a b : Fin n) (hab : a < b),
      r = StrandPair.mk' a b hab ↔ r.1.1.1 = a.1 ∧ r.1.2.1 = b.1 :=
    fun a b hab ↦ ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ ↦ StrandPair.ext (Fin.ext h1) (Fin.ext h2)⟩
  have hadj : r = adjPair i ↔ r.1.1.1 = i.1 ∧ r.1.2.1 = i.1 + 1 :=
    (hmk (strand i) (strandSucc i) (strand_lt_strandSucc i)).trans
      (by simp [val_strand, val_strandSucc])
  have hrp : r = p ↔ r.1.1.1 = p.1.1.1 ∧ r.1.2.1 = p.1.2.1 :=
    ⟨fun h ↦ by subst h; exact ⟨rfl, rfl⟩,
      fun ⟨h1, h2⟩ ↦ StrandPair.ext (Fin.ext h1) (Fin.ext h2)⟩
  have hst : ∀ x : Fin n, x = strand i ↔ x.1 = i.1 :=
    fun x ↦ Fin.ext_iff.trans (by simp [val_strand])
  have hstS : ∀ x : Fin n, x = strandSucc i ↔ x.1 = i.1 + 1 :=
    fun x ↦ Fin.ext_iff.trans (by simp [val_strandSucc])
  by_cases hk1 : p.1.1 = strandSucc i
  · rw [lkbRowVec_of_fst_eq_strandSucc q t i hk1, ite_eq_left ((hstS p.1.1).mp hk1)]
    simp [Pi.single_apply, hmk, val_strand]
  have hv1 : ¬ p.1.1.1 = i.1 + 1 := mt (hstS p.1.1).mpr hk1
  by_cases hk0 : p.1.1 = strand i
  · have hv0 : p.1.1.1 = i.1 := (hst p.1.1).mp hk0
    by_cases hl1 : p.1.2 = strandSucc i
    · have hp_adj : p = adjPair i := StrandPair.ext hk0 hl1
      rw [ite_eq_right hv1, ite_eq_left hv0, ite_eq_left ((hstS p.1.2).mp hl1),
        hp_adj, lkbRowVec_adjPair]
      simp [Pi.single_apply, hadj]
    · rw [lkbRowVec_of_fst_eq_strand_lt q t i hk0 (strandSucc_lt_snd_of_fst_eq hk0 hl1),
        ite_eq_right hv1, ite_eq_left hv0, ite_eq_right (mt (hstS p.1.2).mpr hl1)]
      simp [Pi.single_apply, hadj, hrp, hmk, val_strandSucc]
  have hv0 : ¬ p.1.1.1 = i.1 := mt (hst p.1.1).mpr hk0
  by_cases hl0 : p.1.2 = strand i
  · rw [lkbRowVec_of_snd_eq_strand q t i hl0, ite_eq_right hv1, ite_eq_right hv0,
      ite_eq_left ((hst p.1.2).mp hl0)]
    simp [Pi.single_apply, hadj, hrp, hmk, val_strandSucc]
  have hvl0 : ¬ p.1.2.1 = i.1 := mt (hst p.1.2).mpr hl0
  by_cases hl1' : p.1.2 = strandSucc i
  · rw [lkbRowVec_of_lt_snd_eq_strandSucc q t i (fst_lt_strand_of_snd_eq_strandSucc hk0 hl1') hl1',
      ite_eq_right hv1, ite_eq_right hv0, ite_eq_right hvl0,
      ite_eq_left ((hstS p.1.2).mp hl1')]
    simp [Pi.single_apply, hmk, val_strand]
  · rw [lkbRowVec_of_disjoint q t i ⟨hk0, hk1, hl0, hl1'⟩, ite_eq_right hv1, ite_eq_right hv0,
      ite_eq_right hvl0, ite_eq_right (mt (hstS p.1.2).mpr hl1')]
    simp [Pi.single_apply, hrp]

private theorem val_inv_eq_of_mul_eq_one {m : Type*} [Fintype m] [DecidableEq m]
    (u : GL m R) (B : Matrix m m R) (h : u.val * B = 1) : (u⁻¹).val = B := by
  calc
    (u⁻¹).val = (u⁻¹).val * (u.val * B) := by rw [h, mul_one]
    _ = (u⁻¹ * u).val * B := by rw [Units.val_mul, mul_assoc]
    _ = B := by simp

/-- Explicit `3 × 3` Lawrence–Krammer–Bigelow matrix of the first braid generator `sigma 0` on
`3` strands over any commutative ring. -/
theorem lkbMatrixThree_zero (q t : R) :
    lkbMatrixThree q t 0 =
      Matrix.of ![![t * q ^ 2, 0, 0],
                  ![t * q * (q - 1), 1 - q, q],
                  ![0, 1, 0]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lkbRowVec_val_apply]

/-- Explicit `3 × 3` Lawrence–Krammer–Bigelow matrix of the second braid generator `sigma 1` on
`3` strands over any commutative ring. -/
theorem lkbMatrixThree_one (q t : R) :
    lkbMatrixThree q t 1 =
      Matrix.of ![![1 - q, q, q * (q - 1)],
                  ![1, 0, 0],
                  ![0, 0, t * q ^ 2]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lkbRowVec_val_apply]

/-- Explicit `3 × 3` inverse matrix of `(lkbRepThree q t (sigma 0))⁻¹` on `3` strands. -/
theorem coe_lkbRepThree_sigma_zero_inv (q t : Rˣ) :
    (lkbRepThree q t (sigma 0)⁻¹ : Matrix (Fin 3) (Fin 3) R) =
      Matrix.of ![![((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2, 0, 0],
                  ![0, 0, 1],
                  ![((q⁻¹ : Rˣ) : R) ^ 2 * (1 - (q : R)), ((q⁻¹ : Rˣ) : R),
                    1 - ((q⁻¹ : Rˣ) : R)]] := by
  have h1 : (t : R) * (q : R) ^ 2 * (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2) = 1 := by
    calc
      (t : R) * (q : R) ^ 2 * (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2) =
          ((t : R) * ((t⁻¹ : Rˣ) : R)) * ((q : R) * ((q⁻¹ : Rˣ) : R)) ^ 2 := by ring
      _ = 1 := by simp
  have h2 : (t : R) * (q : R) * ((q : R) - 1) * (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2) +
      (q : R) * (((q⁻¹ : Rˣ) : R) ^ 2 * (1 - (q : R))) = 0 := by
    calc
      (t : R) * (q : R) * ((q : R) - 1) * (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2) +
          (q : R) * (((q⁻¹ : Rˣ) : R) ^ 2 * (1 - (q : R))) =
          (((t : R) * ((t⁻¹ : Rˣ) : R)) - 1) *
            ((q : R) * ((q : R) - 1) * ((q⁻¹ : Rˣ) : R) ^ 2) := by ring
      _ = 0 := by simp
  have h3 : 1 - (q : R) + (q : R) * (1 - ((q⁻¹ : Rˣ) : R)) = 0 := by
    calc
      1 - (q : R) + (q : R) * (1 - ((q⁻¹ : Rˣ) : R)) =
          1 - (q : R) * ((q⁻¹ : Rˣ) : R) := by ring
      _ = 0 := by simp
  rw [map_inv]
  apply val_inv_eq_of_mul_eq_one
  change (lkbRepThree q t (sigma 0) : Matrix (Fin 3) (Fin 3) R) * _ = 1
  rw [coe_lkbRepThree_sigma, lkbMatrixThree_zero]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3]

/-- Explicit `3 × 3` inverse matrix of `(lkbRepThree q t (sigma 1))⁻¹` on `3` strands. -/
theorem coe_lkbRepThree_sigma_one_inv (q t : Rˣ) :
    (lkbRepThree q t (sigma 1)⁻¹ : Matrix (Fin 3) (Fin 3) R) =
      Matrix.of ![![0, 1, 0],
                  ![((q⁻¹ : Rˣ) : R), 1 - ((q⁻¹ : Rˣ) : R),
                    ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2 * (1 - (q : R))],
                  ![0, 0, ((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2]] := by
  have h1 : 1 - (q : R) + (q : R) * (1 - ((q⁻¹ : Rˣ) : R)) = 0 := by
    calc
      1 - (q : R) + (q : R) * (1 - ((q⁻¹ : Rˣ) : R)) =
          1 - (q : R) * ((q⁻¹ : Rˣ) : R) := by ring
      _ = 0 := by simp
  have h2 : (q : R) * (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2 * (1 - (q : R))) +
      (q : R) * ((q : R) - 1) * (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2) = 0 := by ring
  have h3 : (t : R) * (q : R) ^ 2 * (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2) = 1 := by
    calc
      (t : R) * (q : R) ^ 2 * (((t⁻¹ : Rˣ) : R) * ((q⁻¹ : Rˣ) : R) ^ 2) =
          ((t : R) * ((t⁻¹ : Rˣ) : R)) * ((q : R) * ((q⁻¹ : Rˣ) : R)) ^ 2 := by ring
      _ = 1 := by simp
  rw [map_inv]
  apply val_inv_eq_of_mul_eq_one
  change (lkbRepThree q t (sigma 1) : Matrix (Fin 3) (Fin 3) R) * _ = 1
  rw [coe_lkbRepThree_sigma, lkbMatrixThree_one]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_three, h1, h2, h3]

/-- Explicit `6 × 6` Lawrence–Krammer–Bigelow matrix of the first braid generator `sigma 0` on
`4` strands over any commutative ring. -/
theorem lkbMatrixFour_zero (q t : R) :
    lkbMatrixFour q t 0 =
      Matrix.of ![![t * q ^ 2, 0, 0, 0, 0, 0],
                  ![t * q * (q - 1), 1 - q, 0, q, 0, 0],
                  ![t * q * (q - 1), 0, 1 - q, 0, q, 0],
                  ![0, 1, 0, 0, 0, 0],
                  ![0, 0, 1, 0, 0, 0],
                  ![0, 0, 0, 0, 0, 1]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lkbRowVec_val_apply]

/-- Explicit `6 × 6` Lawrence–Krammer–Bigelow matrix of the second braid generator `sigma 1` on
`4` strands over any commutative ring. -/
theorem lkbMatrixFour_one (q t : R) :
    lkbMatrixFour q t 1 =
      Matrix.of ![![1 - q, q, 0, q * (q - 1), 0, 0],
                  ![1, 0, 0, 0, 0, 0],
                  ![0, 0, 1, 0, 0, 0],
                  ![0, 0, 0, t * q ^ 2, 0, 0],
                  ![0, 0, 0, t * q * (q - 1), 1 - q, q],
                  ![0, 0, 0, 0, 1, 0]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lkbRowVec_val_apply]

/-- Explicit `6 × 6` Lawrence–Krammer–Bigelow matrix of the third braid generator `sigma 2` on
`4` strands over any commutative ring. -/
theorem lkbMatrixFour_two (q t : R) :
    lkbMatrixFour q t 2 =
      Matrix.of ![![1, 0, 0, 0, 0, 0],
                  ![0, 1 - q, q, 0, 0, q * (q - 1)],
                  ![0, 1, 0, 0, 0, 0],
                  ![0, 0, 0, 1 - q, q, q * (q - 1)],
                  ![0, 0, 0, 1, 0, 0],
                  ![0, 0, 0, 0, 0, t * q ^ 2]] := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [lkbRowVec_val_apply]

/-- Over any nontrivial commutative ring `R`, the images of `sigma 0` and `sigma 1` under
`lkbRepThree q t` do not commute for any units `q, t : Rˣ`. -/
theorem lkbRepThree_not_commute_sigma [Nontrivial R] (q t : Rˣ) :
    ¬ Commute (lkbRepThree q t (sigma 0)) (lkbRepThree q t (sigma 1)) := by
  intro hcomm
  have hm : (lkbRepThree q t (sigma 0) * lkbRepThree q t (sigma 1) : GL (Fin 3) R).val 2 0 =
      (lkbRepThree q t (sigma 1) * lkbRepThree q t (sigma 0) : GL (Fin 3) R).val 2 0 :=
    congrArg (fun g : GL (Fin 3) R ↦ g.val 2 0) hcomm.eq
  simp [Matrix.mul_apply, Fin.sum_univ_three, lkbRowVec_val_apply] at hm

/-- Concrete pure-braid separation witness over `ℚ`: at `(q, t) = (2, 3)`, `lkbRepThree` maps the
pure braid `sigma 0 ^ 2` to a non-identity operator. -/
theorem lkbRepThree_rat_sigma_zero_sq_ne_one :
    lkbRepThree (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
      (sigma 0 ^ 2) ≠ 1 := by
  intro h
  have hm : (lkbRepThree (Units.mk0 (2 : ℚ) (by norm_num)) (Units.mk0 (3 : ℚ) (by norm_num))
      (sigma 0 ^ 2) : GL (Fin 3) ℚ).val 0 0 = (1 : GL (Fin 3) ℚ).val 0 0 :=
    congrArg (fun g : GL (Fin 3) ℚ ↦ g.val 0 0) h
  rw [map_pow, sq, Units.val_mul, coe_lkbRepThree_sigma, lkbMatrixThree_zero] at hm
  norm_num [Matrix.mul_apply, Fin.sum_univ_three] at hm

end ExplicitLowStrands

end Papers.arxiv_2403_00516
