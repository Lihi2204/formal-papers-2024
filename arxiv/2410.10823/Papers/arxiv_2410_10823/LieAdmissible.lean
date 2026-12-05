module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Farukh Mashurov,
   "Mutations of $\mathfrak{perm}$ algebras", arXiv:2410.10823v1,
   https://arxiv.org/abs/2410.10823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_10823/README.md.
-/

public import PaperLib.Algebra.NonAssoc.Tortkara
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2410_10823.Identities

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Metabelian Commutator Structure, Boers's Theorem 11, and Bicommutative Algebras

Formalization of the commutator Lie algebra and Lie-admissibility results in Section 3 of
Ivan Kaygorodov and Farukh Mashurov, *Mutations of $\mathfrak{perm}$ algebras*
(`arXiv:2410.10823v1`).

## Main declarations

* `mutBracket`, `mutBracket_mul_mutBracket_eq_zero`, `mutBracket_metabelian`, `mutBracket_jacobi`,
  `isLieAlg_commutatorRing_mutation`, `isMetabelianAlg_commutatorRing_mutation`: in any
  $(p,q)$-mutation of a $\mathfrak{perm}$ algebra, the commutator bracket `x ∘ y = x * y - y * x`
  satisfies `(a ∘ b) * (c ∘ d) = 0`, making `CommutatorRing (MutationAlg p q)` a metabelian Lie
  algebra;
* `boersLieAdmPoly`, `boersLieAdm_iff`, `lieAdmissibleRing_mutation_of_boers`,
  `lieAdmissibleAlgebra_mutation_of_boers`: **Theorem 11**, characterizing
  arbitrary nonassociative algebras `A` over a characteristic-zero field whose $(p,q)$-mutations
  are Lie-admissible for all nonzero `p, q ∈ A`;
* `IsBicommutativeRing`, `IsBicommutativeRing.lieAdmissible_mutation`, `BicomTwoDim`:
  **Corollary 12**, proving that every $(p,q)$-mutation of a bicommutative algebra is
  Lie-admissible, together with a $2$-dimensional non-commutative, non-associative witness.

## Source correspondence

- `main.tex` (`arXiv:2410.10823v1`):
  - Section 3 (unnumbered commutator paragraph, lines 707–709) — `mutBracket`,
    `mutBracket_mutation_eq`, `mutBracket_mul_mutBracket_eq_zero`, `mutBracket_metabelian`,
    `isLieAlg_commutatorRing_mutation`, `isMetabelianAlg_commutatorRing_mutation`
  - Section 3, Theorem 11 — `boersLieAdmPoly`, `boersLieAdmPolarized`,
    `lieAdmissibleRing_mutation_of_boers`, `lieAdmissibleAlgebra_mutation_of_boers`,
    `boersLieAdm_iff`
  - Section 3, Corollary 12 — `IsBicommutativeRing`, `IsBicommutativeRing.lieAdmissible_mutation`,
    `IsBicommutativeRing.lieAdmissibleAlgebra_mutation`, `BicomTwoDim`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10823

open MutationAlg

private theorem perm_fin3_univ :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 1 2 * Equiv.swap 0 1,
       Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2} := by
  decide

private lemma sum_perm_fin3_sign {M : Type*} [AddCommGroup M] (f : Equiv.Perm (Fin 3) → M) :
    (∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • f σ) =
      (f 1 + f (Equiv.swap 0 1 * Equiv.swap 1 2) + f (Equiv.swap 1 2 * Equiv.swap 0 1)) -
      (f (Equiv.swap 0 1) + f (Equiv.swap 0 2) + f (Equiv.swap 1 2)) := by
  rw [perm_fin3_univ, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  have hs1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin 3)) = 1 := rfl
  have hs2 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) = 1 := by decide
  have hs3 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1) = 1 := by decide
  have hs4 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
  have hs5 : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
  have hs6 : Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = -1 := by decide
  simp only [Units.smul_def, hs1, hs2, hs3, hs4, hs5, hs6, Units.val_one, Units.val_neg,
    one_zsmul, neg_one_zsmul]
  abel

private lemma sum_perm_fin3_sign3 {M : Type*} [AddCommGroup M] (g : Fin 3 → Fin 3 → Fin 3 → M) :
    (∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ • g (σ 0) (σ 1) (σ 2)) =
      (g 0 1 2 + g 1 2 0 + g 2 0 1) - (g 1 0 2 + g 2 1 0 + g 0 2 1) := by
  rw [sum_perm_fin3_sign]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]

private lemma vec3_zero {α : Type*} (a b c : α) : ![a, b, c] 0 = a := rfl
private lemma vec3_one {α : Type*} (a b c : α) : ![a, b, c] 1 = b := rfl
private lemma vec3_two {α : Type*} (a b c : α) : ![a, b, c] 2 = c := rfl

/-! ### 1. Metabelian Commutator Algebra -/

/-- Commutator product `x ∘ y = x * y - y * x` on an arbitrary nonassociative ring. -/
def mutBracket {A : Type*} [Sub A] [Mul A] (x y : A) : A :=
  x * y - y * x

/-- In a $(p,q)$-mutation `MutationAlg p q`, `x ∘ y = (p + q)[x, y]` inside `P`. -/
theorem mutBracket_mutation_eq {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (x y : MutationAlg p q) :
    ofMutation p q (mutBracket x y) =
      (p + q) * (ofMutation p q x * ofMutation p q y - ofMutation p q y * ofMutation p q x) := by
  unfold mutBracket
  simp only [ofMutation_sub, ofMutation_mul, add_mul, mul_sub, mul_assoc]
  rw [IsPermRing.mul_left_comm_right (ofMutation p q x) p (ofMutation p q y),
    IsPermRing.mul_left_comm_right (ofMutation p q y) q (ofMutation p q x),
    IsPermRing.mul_left_comm_right (ofMutation p q y) p (ofMutation p q x),
    IsPermRing.mul_left_comm_right (ofMutation p q x) q (ofMutation p q y)]
  abel

/-- Every product of two commutators vanishes in `MutationAlg p q`: `(a ∘ b) * (c ∘ d) = 0`. -/
theorem mutBracket_mul_mutBracket_eq_zero {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (a b c d : MutationAlg p q) :
    mutBracket a b * mutBracket c d = 0 := by
  apply MutationAlg.ext
  rw [ofMutation_zero, ofMutation_mul, mutBracket_mutation_eq, mutBracket_mutation_eq]
  simp only [mul_assoc]
  rw [IsPermRing.commutator_mul_eq_zero, mul_zero, zero_sub,
    ← mul_assoc (p + q)
      (ofMutation p q c * ofMutation p q d - ofMutation p q d * ofMutation p q c) _,
    IsPermRing.mul_left_comm_assoc (p + q)
      (ofMutation p q c * ofMutation p q d - ofMutation p q d * ofMutation p q c) _,
    IsPermRing.commutator_mul_eq_zero, zero_mul, neg_zero]

/-- Metabelian identity `mutBracket (mutBracket a b) (mutBracket c d) = 0` on `MutationAlg p q`. -/
theorem mutBracket_metabelian {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) (a b c d : MutationAlg p q) :
    mutBracket (mutBracket a b) (mutBracket c d) = 0 := by
  change mutBracket a b * mutBracket c d - mutBracket c d * mutBracket a b = 0
  rw [mutBracket_mul_mutBracket_eq_zero, mutBracket_mul_mutBracket_eq_zero, sub_self]

/-- Jacobi identity for `mutBracket` on `MutationAlg p q`. -/
theorem mutBracket_jacobi {P : Type*} [NonUnitalRing P]
    (p q : P) (a b c : MutationAlg p q) :
    mutBracket (mutBracket a b) c + mutBracket (mutBracket b c) a +
      mutBracket (mutBracket c a) b = 0 := by
  unfold mutBracket
  have h := MutationAlg.mutation_associator_alt_sum_eq_zero p q ![a, b, c]
  change stdId3Left ![a, b, c] = stdId3Right ![a, b, c] at h
  rw [stdId3Left_eq, stdId3Right_eq] at h
  simp only [vec3_zero, vec3_one, vec3_two] at h
  have h1 : (a * b - b * a) * c - c * (a * b - b * a) +
      ((b * c - c * b) * a - a * (b * c - c * b)) +
      ((c * a - a * c) * b - b * (c * a - a * c)) =
      (((a * b) * c - (a * c) * b) + ((b * c) * a - (b * a) * c) +
        ((c * a) * b - (c * b) * a)) -
      ((a * (b * c) - a * (c * b)) + (b * (c * a) - b * (a * c)) +
        (c * (a * b) - c * (b * a))) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [h1, h, sub_self]

/-- `CommutatorRing (MutationAlg p q)` is a Lie algebra in the sense of
`NonAssocAlg.IsLieAlg`. -/
theorem isLieAlg_commutatorRing_mutation {P : Type*} [NonUnitalRing P] (p q : P) :
    NonAssocAlg.IsLieAlg (CommutatorRing (MutationAlg p q)) :=
  NonAssocAlg.isLieAlg_commutatorRing (MutationAlg p q)

/-- `CommutatorRing (MutationAlg p q)` is a metabelian algebra in the sense of
`NonAssocAlg.IsMetabelianAlg` (`(x ∘ y) ∘ (z ∘ w) = 0`). -/
theorem isMetabelianAlg_commutatorRing_mutation {P : Type*} [NonUnitalRing P] [IsPermRing P]
    (p q : P) : NonAssocAlg.IsMetabelianAlg (CommutatorRing (MutationAlg p q)) :=
  fun a b c d ↦ mutBracket_metabelian p q a b c d

/-! ### 2. Boers's Characterization of Lie-Admissible Mutations (Theorem 11) -/

/-- Boers's alternating polynomial characterizing Lie-admissible $(p,q)$-mutations:
`∑ σ ∈ S₃, sgn(σ) ((x_{σ(1)} y)((x_{σ(2)} y) x_{σ(3)}) - (((x_{σ(1)} y) x_{σ(2)}) y) x_{σ(3)})`. -/
def boersLieAdmPoly {A : Type*} [NonUnitalNonAssocRing A] (x : Fin 3 → A) (y : A) : A :=
  ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ •
    ((x (σ 0) * y) * ((x (σ 1) * y) * x (σ 2)) - (((x (σ 0) * y) * x (σ 1)) * y) * x (σ 2))

/-- Bilinear polarization of `boersLieAdmPoly` in `(p, q)`. -/
def boersLieAdmPolarized {A : Type*} [NonUnitalNonAssocRing A] (x : Fin 3 → A) (p q : A) : A :=
  ∑ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ •
    ((x (σ 0) * p) * ((x (σ 1) * q) * x (σ 2)) - (((x (σ 0) * p) * x (σ 1)) * q) * x (σ 2))

private lemma boersLieAdmPolarized_self {A : Type*} [NonUnitalNonAssocRing A]
    (x : Fin 3 → A) (p : A) :
    boersLieAdmPolarized x p p = boersLieAdmPoly x p :=
  rfl

private lemma boersLieAdmPolarized_symm_sum {A : Type*} [NonUnitalNonAssocRing A]
    (x : Fin 3 → A) (p q : A) :
    boersLieAdmPolarized x p q + boersLieAdmPolarized x q p =
      boersLieAdmPoly x (p + q) - boersLieAdmPoly x p - boersLieAdmPoly x q := by
  unfold boersLieAdmPolarized boersLieAdmPoly
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  simp only [mul_add, add_mul, smul_add, smul_sub]
  abel

private lemma mutation_jacobi_eq_neg_boers {A : Type*} [NonUnitalNonAssocRing A]
    (p q : A) (a b c : MutationAlg p q) :
    ofMutation p q (mutBracket (mutBracket a b) c + mutBracket (mutBracket b c) a +
        mutBracket (mutBracket c a) b) =
      -(boersLieAdmPolarized ![ofMutation p q a, ofMutation p q b, ofMutation p q c] p p +
        boersLieAdmPolarized ![ofMutation p q a, ofMutation p q b, ofMutation p q c] q q +
        boersLieAdmPolarized ![ofMutation p q a, ofMutation p q b, ofMutation p q c] p q +
        boersLieAdmPolarized ![ofMutation p q a, ofMutation p q b, ofMutation p q c] q p) := by
  unfold mutBracket boersLieAdmPolarized
  rw [sum_perm_fin3_sign, sum_perm_fin3_sign, sum_perm_fin3_sign, sum_perm_fin3_sign]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul,
    Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
    Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
    vec3_zero, vec3_one, vec3_two,
    ofMutation_add, ofMutation_sub, ofMutation_mul, sub_mul, mul_sub]
  abel

private lemma lieAdmissibleRing_mutation_iff_jacobi {A : Type*} [NonUnitalNonAssocRing A]
    (p q : A) :
    (∃ h : LieAdmissibleRing (MutationAlg p q),
      h.toNonUnitalNonAssocRing = (inferInstance : NonUnitalNonAssocRing (MutationAlg p q))) ↔
      ∀ a b c : MutationAlg p q,
        mutBracket (mutBracket a b) c + mutBracket (mutBracket b c) a +
          mutBracket (mutBracket c a) b = 0 := by
  constructor
  · rintro ⟨h, hring⟩ a b c
    have h0 := h.assoc_def a b c
    rw [hring] at h0
    unfold mutBracket
    simp only [associator_apply] at h0
    have h1 : (a * b - b * a) * c - c * (a * b - b * a) +
        ((b * c - c * b) * a - a * (b * c - c * b)) +
        ((c * a - a * c) * b - b * (c * a - a * c)) =
        (a * b * c - a * (b * c) + (c * a * b - c * (a * b)) + (b * c * a - b * (c * a))) -
        (b * a * c - b * (a * c) + (c * b * a - c * (b * a)) + (a * c * b - a * (c * b))) := by
      simp only [sub_mul, mul_sub]
      abel
    rw [h1, h0, sub_self]
  · intro h
    refine ⟨⟨fun a b c ↦ ?_⟩, rfl⟩
    have h0 := h a b c
    unfold mutBracket at h0
    simp only [associator_apply]
    have h1 : (a * b * c - a * (b * c) + (c * a * b - c * (a * b)) + (b * c * a - b * (c * a))) -
        (b * a * c - b * (a * c) + (c * b * a - c * (b * a)) + (a * c * b - a * (c * b))) =
        (a * b - b * a) * c - c * (a * b - b * a) +
        ((b * c - c * b) * a - a * (b * c - c * b)) +
        ((c * a - a * c) * b - b * (c * a - a * c)) := by
      simp only [sub_mul, mul_sub]
      abel
    rw [← sub_eq_zero, h1, h0]

/-- Sufficiency over any nonassociative ring: if `A` satisfies Boers's identity
`boersLieAdmPoly x y = 0`, then `MutationAlg p q` is Lie-admissible for all `p, q`. -/
theorem lieAdmissibleRing_mutation_of_boers {A : Type*} [NonUnitalNonAssocRing A]
    (h : ∀ (x : Fin 3 → A) (y : A), boersLieAdmPoly x y = 0) (p q : A) :
    ∃ hLie : LieAdmissibleRing (MutationAlg p q),
      hLie.toNonUnitalNonAssocRing =
        (inferInstance : NonUnitalNonAssocRing (MutationAlg p q)) := by
  rw [lieAdmissibleRing_mutation_iff_jacobi]
  intro a b c
  apply MutationAlg.ext
  rw [ofMutation_zero, mutation_jacobi_eq_neg_boers]
  let v : Fin 3 → A := ![ofMutation p q a, ofMutation p q b, ofMutation p q c]
  have hpp : boersLieAdmPolarized v p p = 0 := h v p
  have hqq : boersLieAdmPolarized v q q = 0 := h v q
  have hpq : boersLieAdmPolarized v p q + boersLieAdmPolarized v q p = 0 := by
    rw [boersLieAdmPolarized_symm_sum, h v (p + q), h v p, h v q, sub_zero, sub_zero]
  have hsum : boersLieAdmPolarized v p p + boersLieAdmPolarized v q q +
      boersLieAdmPolarized v p q + boersLieAdmPolarized v q p =
      boersLieAdmPolarized v p p + boersLieAdmPolarized v q q +
        (boersLieAdmPolarized v p q + boersLieAdmPolarized v q p) := by
    abel
  rw [hsum, hpp, hqq, hpq, add_zero, add_zero, neg_zero]

/-- Algebra-level sufficiency: if an `R`-algebra `A` satisfies `boersLieAdmPoly x y = 0`, then
`MutationAlg p q` carries compatible `LieAdmissibleRing` and `LieAdmissibleAlgebra R`
structures. -/
theorem lieAdmissibleAlgebra_mutation_of_boers {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (h : ∀ (x : Fin 3 → A) (y : A), boersLieAdmPoly x y = 0) (p q : A) :
    ∃ (hRing : LieAdmissibleRing (MutationAlg p q))
      (hAlg : @LieAdmissibleAlgebra R (MutationAlg p q) _ hRing),
      hRing.toNonUnitalNonAssocRing =
        (inferInstance : NonUnitalNonAssocRing (MutationAlg p q)) ∧
      hAlg.toModule ≍ (inferInstance : Module R (MutationAlg p q)) := by
  have hjac : ∀ a b c : MutationAlg p q,
      mutBracket (mutBracket a b) c + mutBracket (mutBracket b c) a +
        mutBracket (mutBracket c a) b = 0 :=
    (lieAdmissibleRing_mutation_iff_jacobi p q).mp (lieAdmissibleRing_mutation_of_boers h p q)
  let hRing : LieAdmissibleRing (MutationAlg p q) :=
    { assoc_def := fun a b c ↦ by
        have h0 := hjac a b c
        unfold mutBracket at h0
        simp only [associator_apply]
        have h1 : (a * b * c - a * (b * c) + (c * a * b - c * (a * b)) +
            (b * c * a - b * (c * a))) -
            (b * a * c - b * (a * c) + (c * b * a - c * (b * a)) +
              (a * c * b - a * (c * b))) =
            (a * b - b * a) * c - c * (a * b - b * a) +
            ((b * c - c * b) * a - a * (b * c - c * b)) +
            ((c * a - a * c) * b - b * (c * a - a * c)) := by
          simp only [sub_mul, mul_sub]
          abel
        rw [← sub_eq_zero, h1, h0] }
  let _ : LieAdmissibleRing (MutationAlg p q) := hRing
  let hAlg : @LieAdmissibleAlgebra R (MutationAlg p q) _ hRing :=
    { smul_assoc := smul_assoc
      smul_comm := smul_comm }
  exact ⟨hRing, hAlg, rfl, HEq.rfl⟩

/-- Over a field `K` of characteristic zero, the mutation algebra `A_{p,q}` is Lie-admissible
for every nonzero `p, q ∈ A` if and only if `A` satisfies Boers's identity
`boersLieAdmPoly x y = 0`. -/
theorem boersLieAdm_iff {K : Type*} {A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] :
    (∀ p q : A, p ≠ 0 → q ≠ 0 →
      ∃ h : LieAdmissibleRing (MutationAlg p q),
        h.toNonUnitalNonAssocRing =
          (inferInstance : NonUnitalNonAssocRing (MutationAlg p q))) ↔
      (∀ (x : Fin 3 → A) (y : A), boersLieAdmPoly x y = 0) := by
  constructor
  · intro h x y
    by_cases hy : y = 0
    · subst hy
      simp [boersLieAdmPoly]
    · have hlie := (lieAdmissibleRing_mutation_iff_jacobi y y).mp (h y y hy hy)
      have hj := congrArg (ofMutation y y)
        (hlie (toMutation y y (x 0)) (toMutation y y (x 1)) (toMutation y y (x 2)))
      rw [ofMutation_zero, mutation_jacobi_eq_neg_boers] at hj
      simp only [ofMutation_toMutation] at hj
      have hv : ![x 0, x 1, x 2] = x := by
        ext i; fin_cases i <;> rfl
      rw [hv, boersLieAdmPolarized_self] at hj
      have h4 : (4 : K) • boersLieAdmPoly x y = 0 := by
        have hsum : boersLieAdmPoly x y + (boersLieAdmPoly x y +
            (boersLieAdmPoly x y + boersLieAdmPoly x y)) = 0 := by
          have := congrArg Neg.neg hj
          simpa [add_assoc] using this
        have h4eq : (4 : K) • boersLieAdmPoly x y =
            ((2 : K) + (2 : K)) • boersLieAdmPoly x y := by norm_num
        rw [h4eq, add_smul, two_smul, add_assoc, hsum]
      exact (smul_eq_zero.mp h4).resolve_left (by norm_num)
  · intro h p q _ _
    exact lieAdmissibleRing_mutation_of_boers h p q

/-- Equivalent commutator-Lie characterization via `NonAssocAlg.IsLieAlg` on the commutator
ring of `MutationAlg p q`. -/
theorem isLieAlg_commutatorRing_mutation_iff_boers {K : Type*} {A : Type*} [Field K] [CharZero K]
    [NonUnitalNonAssocRing A] [Module K A] :
    (∀ p q : A, p ≠ 0 → q ≠ 0 →
      ∃ h : LieAdmissibleRing (MutationAlg p q),
        h.toNonUnitalNonAssocRing =
          (inferInstance : NonUnitalNonAssocRing (MutationAlg p q)) ∧
        let _ : LieAdmissibleRing (MutationAlg p q) := h
        NonAssocAlg.IsLieAlg (CommutatorRing (MutationAlg p q))) ↔
      (∀ (x : Fin 3 → A) (y : A), boersLieAdmPoly x y = 0) := by
  constructor
  · intro h
    refine (boersLieAdm_iff (K := K) (A := A)).mp fun p q hp hq ↦ ?_
    rcases h p q hp hq with ⟨hLie, hring, _⟩
    exact ⟨hLie, hring⟩
  · intro h p q _ _
    rcases lieAdmissibleRing_mutation_of_boers h p q with ⟨hLie, hring⟩
    let _ : LieAdmissibleRing (MutationAlg p q) := hLie
    exact ⟨hLie, hring, NonAssocAlg.isLieAlg_commutatorRing (MutationAlg p q)⟩

/-! ### 3. Bicommutative Algebras (Corollary 12) -/

/-- Bicommutative nonassociative ring (`(ab)c = (ac)b` and `a(bc) = b(ac)`). -/
class IsBicommutativeRing (B : Type*) [NonUnitalNonAssocRing B] : Prop where
  /-- Right-commutativity `(a * b) * c = (a * c) * b`. -/
  mul_right_comm : ∀ a b c : B, (a * b) * c = (a * c) * b
  /-- Left-commutativity `a * (b * c) = b * (a * c)`. -/
  mul_left_comm : ∀ a b c : B, a * (b * c) = b * (a * c)

/-- Every bicommutative ring satisfies Boers's alternating identity `boersLieAdmPoly x y = 0`. -/
theorem IsBicommutativeRing.boersLieAdmPoly_eq_zero (B : Type*)
    [NonUnitalNonAssocRing B] [IsBicommutativeRing B] (x : Fin 3 → B) (y : B) :
    boersLieAdmPoly x y = 0 := by
  unfold boersLieAdmPoly
  rw [sum_perm_fin3_sign3 (fun i j k ↦
    (x i * y) * ((x j * y) * x k) - (((x i * y) * x j) * y) * x k)]
  have h1_swap12 : ∀ a b c : B, (a * y) * ((b * y) * c) = (b * y) * ((a * y) * c) :=
    fun a b c ↦ IsBicommutativeRing.mul_left_comm (a * y) (b * y) c
  have h2_swap23 : ∀ a b c : B, (((a * y) * b) * y) * c = (((a * y) * c) * y) * b := by
    intro a b c
    rw [IsBicommutativeRing.mul_right_comm ((a * y) * b) y c,
      IsBicommutativeRing.mul_right_comm (a * y) b c,
      IsBicommutativeRing.mul_right_comm ((a * y) * c) b y]
  rw [h1_swap12 (x 1) (x 0) (x 2), h1_swap12 (x 2) (x 0) (x 1), h1_swap12 (x 2) (x 1) (x 0),
    h2_swap23 (x 0) (x 2) (x 1), h2_swap23 (x 1) (x 2) (x 0), h2_swap23 (x 2) (x 1) (x 0)]
  abel

/-- Every $(p,q)$-mutation of a bicommutative ring is Lie-admissible. -/
theorem IsBicommutativeRing.lieAdmissible_mutation (B : Type*)
    [NonUnitalNonAssocRing B] [IsBicommutativeRing B] (p q : B) :
    ∃ h : LieAdmissibleRing (MutationAlg p q),
      h.toNonUnitalNonAssocRing =
        (inferInstance : NonUnitalNonAssocRing (MutationAlg p q)) :=
  lieAdmissibleRing_mutation_of_boers (IsBicommutativeRing.boersLieAdmPoly_eq_zero B) p q

/-- Every $(p,q)$-mutation of a bicommutative `R`-algebra carries a compatible
`LieAdmissibleAlgebra R` structure. -/
theorem IsBicommutativeRing.lieAdmissibleAlgebra_mutation (R B : Type*) [CommRing R]
    [NonUnitalNonAssocRing B] [Module R B] [IsScalarTower R B B] [SMulCommClass R B B]
    [IsBicommutativeRing B] (p q : B) :
    ∃ (hRing : LieAdmissibleRing (MutationAlg p q))
      (hAlg : @LieAdmissibleAlgebra R (MutationAlg p q) _ hRing),
      hRing.toNonUnitalNonAssocRing =
        (inferInstance : NonUnitalNonAssocRing (MutationAlg p q)) ∧
      hAlg.toModule ≍ (inferInstance : Module R (MutationAlg p q)) :=
  lieAdmissibleAlgebra_mutation_of_boers (IsBicommutativeRing.boersLieAdmPoly_eq_zero B) p q

/-- Two-dimensional nonassociative algebra over `R` with multiplication
`(x₀, x₁) * (y₀, y₁) = (0, x₁ * (y₀ + y₁))`, witnessing that bicommutative rings need not be
commutative or associative. -/
@[ext]
structure BicomTwoDim (R : Type*) where
  /-- Coordinate vector in `Fin 2 → R`. -/
  val : Fin 2 → R

namespace BicomTwoDim

instance instZero {R : Type*} [Zero R] : Zero (BicomTwoDim R) where
  zero := ⟨0⟩

instance instAdd {R : Type*} [Add R] : Add (BicomTwoDim R) where
  add x y := ⟨x.val + y.val⟩

instance instNeg {R : Type*} [Neg R] : Neg (BicomTwoDim R) where
  neg x := ⟨-x.val⟩

instance instSub {R : Type*} [Sub R] : Sub (BicomTwoDim R) where
  sub x y := ⟨x.val - y.val⟩

instance instSMul {M R : Type*} [SMul M R] : SMul M (BicomTwoDim R) where
  smul c x := ⟨c • x.val⟩

instance instMul {R : Type*} [Add R] [Mul R] [Zero R] : Mul (BicomTwoDim R) where
  mul x y := ⟨![0, x.val 1 * (y.val 0 + y.val 1)]⟩

@[simp] theorem val_zero {R : Type*} [Zero R] : (0 : BicomTwoDim R).val = 0 := rfl
@[simp] theorem val_add {R : Type*} [Add R] (x y : BicomTwoDim R) :
    (x + y).val = x.val + y.val := rfl
@[simp] theorem val_neg {R : Type*} [Neg R] (x : BicomTwoDim R) : (-x).val = -x.val := rfl
@[simp] theorem val_sub {R : Type*} [Sub R] (x y : BicomTwoDim R) :
    (x - y).val = x.val - y.val := rfl
@[simp] theorem val_smul {M R : Type*} [SMul M R] (c : M) (x : BicomTwoDim R) :
    (c • x).val = c • x.val := rfl
@[simp] theorem val_mul {R : Type*} [Add R] [Mul R] [Zero R] (x y : BicomTwoDim R) :
    (x * y).val = ![0, x.val 1 * (y.val 0 + y.val 1)] := rfl

instance instNonUnitalNonAssocRing {R : Type*} [CommRing R] :
    NonUnitalNonAssocRing (BicomTwoDim R) where
  add_assoc a b c := by ext i; exact add_assoc (a.val i) (b.val i) (c.val i)
  zero_add a := by ext i; exact zero_add (a.val i)
  add_zero a := by ext i; exact add_zero (a.val i)
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := by ext i; exact zero_nsmul (a.val i)
  nsmul_succ n a := by ext i; exact succ_nsmul (a.val i) n
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := by ext i; exact zero_zsmul (a.val i)
  zsmul_succ' n a := by ext i; exact SubNegMonoid.zsmul_succ' n (a.val i)
  zsmul_neg' n a := by ext i; exact SubNegMonoid.zsmul_neg' n (a.val i)
  neg_add_cancel a := by ext i; exact neg_add_cancel (a.val i)
  sub_eq_add_neg a b := by ext i; exact sub_eq_add_neg (a.val i) (b.val i)
  add_comm a b := by ext i; exact add_comm (a.val i) (b.val i)
  left_distrib a b c := by
    ext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [Fin.eq_zero j]
    simp only [val_mul, val_add, Pi.add_apply, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  right_distrib a b c := by ext i; fin_cases i <;> simp [add_mul]
  zero_mul a := by ext i; fin_cases i <;> simp
  mul_zero a := by ext i; fin_cases i <;> simp

instance instModule {R : Type*} [CommRing R] : Module R (BicomTwoDim R) where
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.val i) (y.val i)
  add_smul r s x := by ext i; exact add_smul r s (x.val i)
  zero_smul x := by ext i; exact zero_smul R (x.val i)
  one_smul x := by ext i; exact one_smul R (x.val i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.val i)

instance instIsScalarTower {R : Type*} [CommRing R] :
    IsScalarTower R (BicomTwoDim R) (BicomTwoDim R) where
  smul_assoc r x y := by
    ext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [Fin.eq_zero j]
    simp only [val_mul, val_smul, Pi.smul_apply, smul_eq_mul, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

instance instSMulCommClass {R : Type*} [CommRing R] :
    SMulCommClass R (BicomTwoDim R) (BicomTwoDim R) where
  smul_comm r x y := by
    ext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [Fin.eq_zero j]
    simp only [val_mul, val_smul, Pi.smul_apply, smul_eq_mul, Fin.succ_zero_eq_one,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

instance instIsBicommutativeRing {R : Type*} [CommRing R] :
    IsBicommutativeRing (BicomTwoDim R) where
  mul_right_comm a b c := by
    ext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [Fin.eq_zero j]
    simp only [val_mul, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  mul_left_comm a b c := by
    ext i
    refine Fin.cases (by simp) (fun j ↦ ?_) i
    rw [Fin.eq_zero j]
    simp only [val_mul, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring

/-- Linear isomorphism between `BicomTwoDim R` and `Fin 2 → R`. -/
def linearEquiv (R : Type*) [CommRing R] : BicomTwoDim R ≃ₗ[R] (Fin 2 → R) where
  toFun x := x.val
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Over any field `K`, `BicomTwoDim K` is $2$-dimensional. -/
theorem finrank_bicomTwoDim (K : Type*) [Field K] :
    Module.finrank K (BicomTwoDim K) = 2 := by
  rw [(linearEquiv K).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-- `BicomTwoDim R` is not commutative whenever `R` is nontrivial: `e₁ * e₀ ≠ e₀ * e₁`. -/
theorem not_comm {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∀ x y : BicomTwoDim R, x * y = y * x := by
  intro hcomm
  have h := congrArg (fun z : BicomTwoDim R ↦ z.val 1) (hcomm ⟨![0, 1]⟩ ⟨![1, 0]⟩)
  simp at h

/-- `BicomTwoDim R` is not associative whenever `R` is nontrivial:
`(e₁ * e₀) * e₀ ≠ e₁ * (e₀ * e₀)`. -/
theorem not_assoc {R : Type*} [CommRing R] [Nontrivial R] :
    ¬ ∀ x y z : BicomTwoDim R, (x * y) * z = x * (y * z) := by
  intro hassoc
  have h := congrArg (fun w : BicomTwoDim R ↦ w.val 1)
    (hassoc ⟨![0, 1]⟩ ⟨![1, 0]⟩ ⟨![1, 0]⟩)
  simp at h

end BicomTwoDim

end Papers.arxiv_2410_10823
