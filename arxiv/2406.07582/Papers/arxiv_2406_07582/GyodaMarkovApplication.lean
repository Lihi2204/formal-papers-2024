module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tomoki Nakanishi,
"Addendum to 'Structure of seeds in generalized cluster algebras'",
arXiv:2406.07582 (v1), https://arxiv.org/abs/2406.07582v1.
Original paper copyright (c) 2024 Tomoki Nakanishi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Algebra.ClusterAlgebra.Pentagon
public import Papers.arxiv_2406_07582.ExtendedSeedMutation

import Mathlib.Tactic.Positivity

/-!
# Trivial Semifield `PUnit` and Gyoda--Matsushita Generalized Markov Algebras

Formalizes lines 82–83 of Tomoki Nakanishi, *Addendum to "Structure of seeds in generalized
cluster algebras"* (`arXiv:2406.07582v1`):

> *"If we set $\mathbb{P}$ to be the trivial semifield, it embraces the examples in `[Gyoda22]`."*

1. **Semifield cone augmentation and the trivial semifield `PUnit`**:
   `coneAugmentation` characterizes the image of `ℙ` in `MonoidAlgebra ℕ ℙ` by
   `coneAugmentation z = 1`, while `trivialSemifieldConeEquiv` identifies
   `MonoidAlgebra ℕ PUnit` with `ℕ` in contrast to the singleton image `{1}` of `PUnit`.
2. **Gyoda--Matsushita generalized Markov seeds and direct bridge from `AddendumSeed`**:
   `gyodaBaseMatrix`, `gyodaMultiplicity` (whose right companion is `TauCeti.markovExchangeMatrix`),
   `gyodaCoeffs`, and `gyodaSeed` define the rank-3 generalized cluster seed of `[GM23]`, and
   `addendumXTupleMutation_punit_gyoda` proves that mutating `AddendumSeed` over the trivial
   semifield `ℙ = PUnit` with `AddendumExchangeData.gyodaWeightedDegreeTwo PUnit a` coincides
   identically with `gyodaSeed` mutation for every weight triple `a : Fin 3 → ℕ`.
3. **Generalized Markov invariant, Diophantine preservation, and infinite orbits**:
   Proves mutation invariance of `gyodaMarkovInvariant` and `IsGyodaMarkovTriple` (specializing
   to `TauCeti.markovInvariant` and `TauCeti.IsMarkovTriple` at `a = 0`), Vieta sum relations,
   positive-integer preservation across the mutation tree (`mutateWord_gyodaSeed_ones_pos_nat`),
   strict monotonicity of `gyodaBranchOrbit`, and infinitude of positive integer solutions
   (`infinite_pos_nat_gyodaMarkovTriples`).

## Main declarations

- `Papers.arxiv_2406_07582.coneAugmentation`,
  `Papers.arxiv_2406_07582.mem_image_semifield_iff_coneAugmentation_eq_one`,
  `Papers.arxiv_2406_07582.not_mem_image_semifield_iff`,
  `Papers.arxiv_2406_07582.trivialSemifieldConeEquiv`,
  `Papers.arxiv_2406_07582.mem_range_single_punit_iff`
- `Papers.arxiv_2406_07582.gyodaBaseMatrix`,
  `Papers.arxiv_2406_07582.gyodaMultiplicity`,
  `Papers.arxiv_2406_07582.rightCompanion_gyodaBaseMatrix`,
  `Papers.arxiv_2406_07582.gyodaCoeffs`,
  `Papers.arxiv_2406_07582.gyodaSeed`,
  `Papers.arxiv_2406_07582.addendumXTupleMutation_punit_gyoda`,
  `Papers.arxiv_2406_07582.mutate_mutate_gyodaSeed_of_pos`
- `Papers.arxiv_2406_07582.gyodaMarkovInvariant`,
  `Papers.arxiv_2406_07582.IsGyodaMarkovTriple`,
  `Papers.arxiv_2406_07582.gyodaMarkovInvariant_generalizedTupleMutation`,
  `Papers.arxiv_2406_07582.isGyodaMarkovTriple_generalizedTupleMutation_iff`,
  `Papers.arxiv_2406_07582.gyodaTupleMutation_add_self`,
  `Papers.arxiv_2406_07582.mutateWord_gyodaSeed_ones_pos_nat`,
  `Papers.arxiv_2406_07582.strictMono_gyodaBranchOrbit`,
  `Papers.arxiv_2406_07582.infinite_pos_nat_gyodaMarkovTriples`

## Source correspondence

- `24n2.tex`, lines 82–83: `trivialSemifieldConeEquiv`, `mem_range_single_punit_iff`,
  `gyodaSeed`, `addendumXTupleMutation_punit_gyoda`, `gyodaMarkovInvariant`, `IsGyodaMarkovTriple`,
  `gyodaMarkovInvariant_generalizedTupleMutation`,
  `isGyodaMarkovTriple_generalizedTupleMutation_iff`, `mutateWord_gyodaSeed_ones_pos_nat`,
  `infinite_pos_nat_gyodaMarkovTriples`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_07582

open Matrix TauCeti

/-! ### 1. Semifield Cone Augmentation and the Trivial Semifield `PUnit` -/

section ConeAugmentation
variable {ℙ : Type*} [Monoid ℙ]

/-- Augmentation semiring homomorphism summing all coefficients in `MonoidAlgebra ℕ ℙ`. -/
noncomputable def coneAugmentation : MonoidAlgebra ℕ ℙ →+* ℕ :=
  MonoidAlgebra.liftNCRingHom (RingHom.id ℕ) (1 : ℙ →* ℕ) fun x _ ↦ Commute.all x 1
/-- Definitional unfolding of `coneAugmentation`. -/
theorem coneAugmentation_def : coneAugmentation (ℙ := ℙ) =
    MonoidAlgebra.liftNCRingHom (RingHom.id ℕ) (1 : ℙ →* ℕ) fun x _ ↦ Commute.all x 1 := rfl
/-- `coneAugmentation` sends `MonoidAlgebra.single p n` to `n`. -/
@[simp, grind =] theorem coneAugmentation_single (p : ℙ) (n : ℕ) :
    coneAugmentation (MonoidAlgebra.single p n) = n := by simp [coneAugmentation_def]

/-- `coneAugmentation z` equals the sum of all coefficients of `z` over its support. -/
theorem coneAugmentation_eq_sum (z : MonoidAlgebra ℕ ℙ) :
    coneAugmentation z = ∑ p ∈ z.coeff.support, z.coeff p := by
  conv_lhs => rw [← MonoidAlgebra.sum_coeff_single z]
  rw [map_finsuppSum]; simp [Finsupp.sum]

/-- `coneAugmentation z = 0` holds if and only if `z = 0`. -/
@[simp, grind =] theorem coneAugmentation_eq_zero_iff (z : MonoidAlgebra ℕ ℙ) :
    coneAugmentation z = 0 ↔ z = 0 := by
  rw [coneAugmentation_eq_sum, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ MonoidAlgebra.coeff_injective (Finsupp.ext fun p ↦ ?_), fun h p hp ↦
    absurd (h ▸ rfl) (Finsupp.mem_support_iff.mp hp)⟩
  by_cases hp : p ∈ z.coeff.support
  · exact h p hp
  · exact Finsupp.notMem_support_iff.mp hp

/-- `z : MonoidAlgebra ℕ ℙ` lies in `{ MonoidAlgebra.single p 1 | p : ℙ }` iff
`coneAugmentation z = 1`. -/
theorem mem_image_semifield_iff_coneAugmentation_eq_one (z : MonoidAlgebra ℕ ℙ) :
    (∃ p : ℙ, z = MonoidAlgebra.single p 1) ↔ coneAugmentation z = 1 := by
  refine ⟨by rintro ⟨p, rfl⟩; exact coneAugmentation_single p 1, fun h ↦ ?_⟩
  rw [coneAugmentation_eq_sum] at h
  have hle : z.coeff.support.card ≤ ∑ p ∈ z.coeff.support, z.coeff p := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun p hp ↦ Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hne : z.coeff.support.card ≠ 0 := fun h0 ↦ by
    rw [Finset.card_eq_zero.mp h0, Finset.sum_empty] at h; exact zero_ne_one h
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : z.coeff.support.card = 1)
  rw [hp, Finset.sum_singleton] at h
  refine ⟨p, MonoidAlgebra.coeff_injective (Finsupp.ext fun q ↦ ?_)⟩
  by_cases hqp : q = p
  · subst hqp; simp [h]
  · rw [Finsupp.notMem_support_iff.mp (by simp [hp, hqp])]; simp [hqp]

/-- `z : MonoidAlgebra ℕ ℙ` lies outside the image of `ℙ` iff `z = 0` or
`2 ≤ coneAugmentation z`. -/
theorem not_mem_image_semifield_iff (z : MonoidAlgebra ℕ ℙ) :
    ¬ (∃ p : ℙ, z = MonoidAlgebra.single p 1) ↔ z = 0 ∨ 2 ≤ coneAugmentation z := by
  rw [mem_image_semifield_iff_coneAugmentation_eq_one, ← coneAugmentation_eq_zero_iff]; omega
end ConeAugmentation

section TrivialSemifield
private lemma natCast_monoidAlgebra_punit (n : ℕ) :
    (n : MonoidAlgebra ℕ PUnit) = MonoidAlgebra.single 1 n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ih, MonoidAlgebra.one_def, ← MonoidAlgebra.single_add]

private lemma eq_single_coeff_one_punit (z : MonoidAlgebra ℕ PUnit) :
    z = MonoidAlgebra.single 1 (z.coeff 1) :=
  MonoidAlgebra.coeff_injective <| Finsupp.ext fun p ↦ by
    rcases Subsingleton.elim p 1 with rfl; simp

/-- Semiring isomorphism identifying `MonoidAlgebra ℕ PUnit` with `ℕ`. -/
noncomputable def trivialSemifieldConeEquiv : MonoidAlgebra ℕ PUnit ≃+* ℕ :=
  RingEquiv.ofRingHom coneAugmentation (Nat.castRingHom (MonoidAlgebra ℕ PUnit))
    (RingHom.ext fun _ ↦ by simp)
    (RingHom.ext fun z ↦ by
      simp only [RingHom.coe_comp, Function.comp_apply, Nat.coe_castRingHom, RingHom.id_apply,
        natCast_monoidAlgebra_punit]
      conv_rhs => rw [eq_single_coeff_one_punit z]
      conv_lhs => rw [eq_single_coeff_one_punit z]
      rw [coneAugmentation_single])
/-- Definitional unfolding of `trivialSemifieldConeEquiv` via `coneAugmentation`. -/
theorem trivialSemifieldConeEquiv_def (z : MonoidAlgebra ℕ PUnit) :
    trivialSemifieldConeEquiv z = coneAugmentation z := rfl
/-- `trivialSemifieldConeEquiv` extracts the coefficient `z.coeff 1`. -/
@[simp, grind =] theorem trivialSemifieldConeEquiv_apply (z : MonoidAlgebra ℕ PUnit) :
    trivialSemifieldConeEquiv z = z.coeff 1 := by
  rw [trivialSemifieldConeEquiv_def]; conv_lhs => rw [eq_single_coeff_one_punit z]
  exact coneAugmentation_single 1 (z.coeff 1)
/-- Inverse of `trivialSemifieldConeEquiv` embeds `n : ℕ` as `MonoidAlgebra.single 1 n`. -/
@[grind =] theorem trivialSemifieldConeEquiv_symm_apply (n : ℕ) :
    trivialSemifieldConeEquiv.symm n = MonoidAlgebra.single 1 n := natCast_monoidAlgebra_punit n
/-- `trivialSemifieldConeEquiv` sends `MonoidAlgebra.single p n` to `n`. -/
theorem trivialSemifieldConeEquiv_single (p : PUnit) (n : ℕ) :
    trivialSemifieldConeEquiv (MonoidAlgebra.single p n) = n := coneAugmentation_single p n

/-- For `PUnit`, `{ MonoidAlgebra.single p 1 | p : PUnit }` equals `{1}`. -/
@[grind =] theorem mem_range_single_punit_iff (z : MonoidAlgebra ℕ PUnit) :
    z ∈ Set.range (fun p : PUnit ↦ MonoidAlgebra.single p (1 : ℕ)) ↔ z = 1 :=
  ⟨by rintro ⟨p, rfl⟩; rcases Subsingleton.elim p 1 with rfl; rfl, fun h ↦ h ▸ ⟨1, rfl⟩⟩

/-- `z : MonoidAlgebra ℕ PUnit` lies in the image of `PUnit` iff
`trivialSemifieldConeEquiv z = 1`. -/
theorem exists_eq_single_punit_iff (z : MonoidAlgebra ℕ PUnit) :
    (∃ p : PUnit, z = MonoidAlgebra.single p 1) ↔ trivialSemifieldConeEquiv z = 1 :=
  mem_image_semifield_iff_coneAugmentation_eq_one z
end TrivialSemifield

/-! ### 2. Gyoda--Matsushita Cyclic Base Matrix, Companion Bridge, and Generalized Seed -/

section GyodaMatrixAndSeed
/-- Rank-three cyclic skew-symmetric base exchange matrix on `Fin 3` (`±1` on 3-cycles). -/
def gyodaBaseMatrix : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
  else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -1 else 0
/-- Definitional unfolding of `gyodaBaseMatrix`. -/
theorem gyodaBaseMatrix_def : gyodaBaseMatrix = Matrix.of fun i j ↦
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -1 else 0 := rfl
/-- Entrywise formula for `gyodaBaseMatrix`. -/
@[simp, grind =] theorem gyodaBaseMatrix_apply (i j : Fin 3) : gyodaBaseMatrix i j =
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
    else if (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 1) ∨ (i = 0 ∧ j = 2) then -1 else 0 := rfl
/-- `gyodaBaseMatrix` is skew-symmetric (`gyodaBaseMatrixᵀ = -gyodaBaseMatrix`). -/
@[simp, grind =] theorem transpose_gyodaBaseMatrix : gyodaBaseMatrixᵀ = -gyodaBaseMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- `gyodaBaseMatrix` is skew-symmetrized by `fun _ ↦ 1`. -/
theorem isSkewSymmetrizer_gyodaBaseMatrix : gyodaBaseMatrix.IsSkewSymmetrizer (fun _ ↦ 1) :=
  ⟨by decide, by decide⟩

/-- Uniform quadratic multiplicity degree `fun _ ↦ 2` on `Fin 3`. -/
abbrev gyodaMultiplicity : Fin 3 → ℕ := fun _ ↦ 2
/-- Definitional unfolding of `gyodaMultiplicity`. -/
theorem gyodaMultiplicity_def : gyodaMultiplicity = fun _ ↦ 2 := rfl
/-- Evaluation of `gyodaMultiplicity` at `k : Fin 3` equals `2`. -/
theorem gyodaMultiplicity_apply (k : Fin 3) : gyodaMultiplicity k = 2 := rfl

/-- Right companion of `gyodaBaseMatrix` with multiplicity `2` equals `markovExchangeMatrix`. -/
@[simp, grind =] theorem rightCompanion_gyodaBaseMatrix :
    rightCompanion gyodaMultiplicity gyodaBaseMatrix = markovExchangeMatrix := by
  ext i j; rw [rightCompanion_apply]; fin_cases i <;> fin_cases j <;> decide

/-- Generalized matrix mutation of `gyodaBaseMatrix` in any direction `k : Fin 3` negates it. -/
@[simp, grind =] theorem generalizedMatrixMutation_gyodaBaseMatrix (k : Fin 3) :
    generalizedMatrixMutation gyodaMultiplicity gyodaBaseMatrix k = -gyodaBaseMatrix := by
  ext i j; rw [generalizedMatrixMutation_apply]
  fin_cases k <;> fin_cases i <;> fin_cases j <;> decide

/-- Generalized matrix mutation of `-gyodaBaseMatrix` recovers `gyodaBaseMatrix`. -/
theorem generalizedMatrixMutation_neg_gyodaBaseMatrix (k : Fin 3) :
    generalizedMatrixMutation gyodaMultiplicity (-gyodaBaseMatrix) k = gyodaBaseMatrix := by
  rw [generalizedMatrixMutation_neg, generalizedMatrixMutation_gyodaBaseMatrix, neg_neg]

/-- Reciprocal degree-`2` exchange polynomial coefficients `![1, (a k : R), 1]` at vertex `k`. -/
def gyodaCoeffs (R : Type*) [CommSemiring R] (a : Fin 3 → ℕ) (k : Fin 3) : Fin 3 → R :=
  ![1, (a k : R), 1]
/-- Definitional unfolding of `gyodaCoeffs`. -/
theorem gyodaCoeffs_def (R : Type*) [CommSemiring R] (a : Fin 3 → ℕ) (k : Fin 3) :
    gyodaCoeffs R a k = ![1, (a k : R), 1] := rfl
/-- Leading degree-`0` coefficient of `gyodaCoeffs R a k` is `1`. -/
@[simp, grind =] theorem gyodaCoeffs_zero (R : Type*) [CommSemiring R] (a : Fin 3 → ℕ)
    (k : Fin 3) : gyodaCoeffs R a k 0 = 1 := rfl
/-- Middle degree-`1` coefficient of `gyodaCoeffs R a k` is `(a k : R)`. -/
@[simp, grind =] theorem gyodaCoeffs_one (R : Type*) [CommSemiring R] (a : Fin 3 → ℕ)
    (k : Fin 3) : gyodaCoeffs R a k 1 = (a k : R) := rfl
/-- Trailing degree-`2` coefficient of `gyodaCoeffs R a k` is `1`. -/
@[simp, grind =] theorem gyodaCoeffs_two (R : Type*) [CommSemiring R] (a : Fin 3 → ℕ)
    (k : Fin 3) : gyodaCoeffs R a k 2 = 1 := rfl

/-- `gyodaCoeffs R a k` satisfies `IsReciprocalCoeffs` for all `a` and `k`. -/
theorem isReciprocalCoeffs_gyodaCoeffs (R : Type*) [CommSemiring R] (a : Fin 3 → ℕ) (k : Fin 3) :
    IsReciprocalCoeffs (gyodaCoeffs R a k) := by
  rw [isReciprocalCoeffs_iff]; refine ⟨rfl, rfl, fun s ↦ ?_⟩; fin_cases s <;> rfl

/-- The Gyoda--Matsushita generalized cluster seed on `Fin 3` over `F`. -/
def gyodaSeed {F : Type*} [Field F] (a : Fin 3 → ℕ) (x : Fin 3 → F) :
    GeneralizedClusterSeed (Fin 3) F := ⟨x, gyodaBaseMatrix, gyodaMultiplicity, gyodaCoeffs F a⟩
/-- Definitional unfolding of `gyodaSeed`. -/
theorem gyodaSeed_def {F : Type*} [Field F] (a : Fin 3 → ℕ) (x : Fin 3 → F) :
    gyodaSeed a x = ⟨x, gyodaBaseMatrix, gyodaMultiplicity, gyodaCoeffs F a⟩ := rfl
/-- Cluster variable tuple of `gyodaSeed a x`. -/
@[simp, grind =] theorem gyodaSeed_x {F : Type*} [Field F] (a : Fin 3 → ℕ) (x : Fin 3 → F) :
    (gyodaSeed a x).x = x := rfl
/-- Base exchange matrix of `gyodaSeed a x`. -/
@[simp, grind =] theorem gyodaSeed_B {F : Type*} [Field F] (a : Fin 3 → ℕ) (x : Fin 3 → F) :
    (gyodaSeed a x).B = gyodaBaseMatrix := rfl
/-- Multiplicity degree tuple of `gyodaSeed a x`. -/
@[simp, grind =] theorem gyodaSeed_r {F : Type*} [Field F] (a : Fin 3 → ℕ) (x : Fin 3 → F) :
    (gyodaSeed a x).r = gyodaMultiplicity := rfl
/-- Exchange polynomial coefficients of `gyodaSeed a x`. -/
@[simp, grind =] theorem gyodaSeed_z {F : Type*} [Field F] (a : Fin 3 → ℕ) (x : Fin 3 → F) :
    (gyodaSeed a x).z = gyodaCoeffs F a := rfl

/-- Over the trivial semifield `ℙ = PUnit`, `addendumXTupleMutation` with
`AddendumExchangeData.gyodaWeightedDegreeTwo PUnit a` coincides identically with
`generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a)` (`24n2.tex`, lines 82–83). -/
theorem addendumXTupleMutation_punit_gyoda {F : Type*} [Field F] (a : Fin 3 → ℕ)
    (ι : MonoidAlgebra ℕ PUnit →+* F) (ιP : PUnit →* Fˣ) {x : Fin 3 → F} (hx : ∀ j, x j ≠ 0)
    (y : Fin 3 → PUnit) (B : Matrix (Fin 3) (Fin 3) ℤ) (k : Fin 3) :
    addendumXTupleMutation (AddendumExchangeData.gyodaWeightedDegreeTwo PUnit a) ι ιP x y B k =
      generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x B k := by
  have hyP : ∀ u : PUnit, ((ιP u : Fˣ) : F) = 1 := fun u ↦ by
    rw [Subsingleton.elim u 1, map_one, Units.val_one]
  funext i; obtain rfl | hik := eq_or_ne i k
  · rw [addendumXTupleMutation_apply_same_eq_div _ ι ιP hx y B i,
      generalizedTupleMutation_apply_same, hyP, div_one]
    congr 1; rw [addendumExchangePoly_def, generalizedExchangePoly_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [hyP, one_pow, mul_one, AddendumExchangeData.gyodaWeightedDegreeTwo_z, gyodaCoeffs]
    fin_cases s <;> simp
  · rw [addendumXTupleMutation_apply_of_ne _ ι ιP x y B hik,
      generalizedTupleMutation_apply_of_ne _ _ _ _ hik]

/-- Negating `gyodaBaseMatrix` preserves all three Gyoda--Matsushita exchange polynomials. -/
@[simp, grind =] theorem generalizedExchangePoly_gyoda_neg {R : Type*} [CommSemiring R]
    (a : Fin 3 → ℕ) (x : Fin 3 → R) (k : Fin 3) :
    generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs R a) x (-gyodaBaseMatrix) k =
      generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs R a) x gyodaBaseMatrix k :=
  generalizedExchangePoly_neg_of_reciprocal gyodaMultiplicity x gyodaBaseMatrix
    (isReciprocalCoeffs_gyodaCoeffs R a k)

private lemma gyodaExchangePoly_quad {R : Type*} [CommSemiring R] (a : Fin 3 → ℕ) (x : Fin 3 → R)
    (k : Fin 3) :
    generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs R a) x gyodaBaseMatrix k =
      x (k + 1) ^ 2 + (a k : R) * x (k + 1) * x (k + 2) + x (k + 2) ^ 2 := by
  have hm : clusterPosMonomial x gyodaBaseMatrix k = x (k + 2) ∧
      clusterNegMonomial x gyodaBaseMatrix k = x (k + 1) := by
    simp only [clusterPosMonomial_def, clusterNegMonomial_def, Fin.prod_univ_three,
      gyodaBaseMatrix_apply]
    fin_cases k <;> refine ⟨?_, ?_⟩ <;> simp
  rw [generalizedExchangePoly_def, Fin.sum_univ_three, hm.1, hm.2]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, gyodaCoeffs_zero, gyodaCoeffs_one,
    gyodaCoeffs_two]; ring

/-- Explicit quadratic exchange polynomial of `gyodaBaseMatrix` in direction `0`. -/
theorem generalizedExchangePoly_gyoda_zero {R : Type*} [CommSemiring R] (a : Fin 3 → ℕ)
    (x : Fin 3 → R) :
    generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs R a) x gyodaBaseMatrix 0 =
      x 1 ^ 2 + (a 0 : R) * x 1 * x 2 + x 2 ^ 2 := gyodaExchangePoly_quad a x 0

/-- Explicit quadratic exchange polynomial of `gyodaBaseMatrix` in direction `1`. -/
theorem generalizedExchangePoly_gyoda_one {R : Type*} [CommSemiring R] (a : Fin 3 → ℕ)
    (x : Fin 3 → R) :
    generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs R a) x gyodaBaseMatrix 1 =
      x 2 ^ 2 + (a 1 : R) * x 2 * x 0 + x 0 ^ 2 := gyodaExchangePoly_quad a x 1

/-- Explicit quadratic exchange polynomial of `gyodaBaseMatrix` in direction `2`. -/
theorem generalizedExchangePoly_gyoda_two {R : Type*} [CommSemiring R] (a : Fin 3 → ℕ)
    (x : Fin 3 → R) :
    generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs R a) x gyodaBaseMatrix 2 =
      x 0 ^ 2 + (a 2 : R) * x 0 * x 1 + x 1 ^ 2 := gyodaExchangePoly_quad a x 2

/-- Generalized tuple mutation at `-gyodaBaseMatrix` coincides with that at `gyodaBaseMatrix`. -/
@[simp, grind =] theorem generalizedTupleMutation_gyoda_neg {F : Type*} [Field F] (a : Fin 3 → ℕ)
    (x : Fin 3 → F) (k : Fin 3) :
    generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x (-gyodaBaseMatrix) k =
      generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k := by
  ext i; simp [generalizedTupleMutation_apply]

/-- Involutivity of `gyodaSeed` mutation when `x k ≠ 0` and the exchange polynomial is nonzero. -/
theorem mutate_mutate_gyodaSeed {F : Type*} [Field F] (a : Fin 3 → ℕ) {x : Fin 3 → F} {k : Fin 3}
    (hx : x k ≠ 0)
    (hE : generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k ≠ 0) :
    ((gyodaSeed a x).mutate k).mutate k = gyodaSeed a x := by
  have hdiag : (gyodaSeed a x).B k k = 0 := by rw [gyodaSeed_B]; fin_cases k <;> decide
  exact GeneralizedClusterSeed.mutate_mutate hdiag hx hE (isReciprocalCoeffs_gyodaCoeffs F a k)

/-- Strict positivity of Gyoda--Matsushita exchange polynomials on positive tuples. -/
theorem generalizedExchangePoly_gyoda_pos {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (a : Fin 3 → ℕ) {x : Fin 3 → F} (hx : ∀ i, 0 < x i) (k : Fin 3) :
    0 < generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k := by
  rw [gyodaExchangePoly_quad]; have h1 := hx (k + 1); have h2 := hx (k + 2); positivity

/-- Generalized tuple mutation preserves strict positivity on positive tuples. -/
theorem generalizedTupleMutation_gyoda_pos {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (a : Fin 3 → ℕ) {x : Fin 3 → F} (hx : ∀ i, 0 < x i) (k i : Fin 3) :
    0 < generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k i := by
  rw [generalizedTupleMutation_apply]; split_ifs
  · exact mul_pos (inv_pos.mpr (hx k)) (generalizedExchangePoly_gyoda_pos a hx k)
  · exact hx i

/-- Unconditional involutivity of `GeneralizedClusterSeed.mutate` on positive `gyodaSeed`s. -/
theorem mutate_mutate_gyodaSeed_of_pos {F : Type*} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] (a : Fin 3 → ℕ) {x : Fin 3 → F} (hx : ∀ i, 0 < x i) (k : Fin 3) :
    ((gyodaSeed a x).mutate k).mutate k = gyodaSeed a x :=
  mutate_mutate_gyodaSeed a (hx k).ne' (generalizedExchangePoly_gyoda_pos a hx k).ne'
end GyodaMatrixAndSeed

/-! ### 3. Gyoda--Matsushita Generalized Markov Invariant, Diophantine Preservation, and Orbits -/

section GyodaMarkovDefs
/-- The Gyoda--Matsushita generalized Markov rational invariant. -/
def gyodaMarkovInvariant {F : Type*} [Field F] (a : Fin 3 → ℕ) (x : Fin 3 → F) : F :=
  (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
    (a 0 : F) * x 1 * x 2 + (a 1 : F) * x 2 * x 0 + (a 2 : F) * x 0 * x 1) / (x 0 * x 1 * x 2)
/-- Definitional unfolding of `gyodaMarkovInvariant`. -/
theorem gyodaMarkovInvariant_def {F : Type*} [Field F] (a : Fin 3 → ℕ) (x : Fin 3 → F) :
    gyodaMarkovInvariant a x = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
      (a 0 : F) * x 1 * x 2 + (a 1 : F) * x 2 * x 0 + (a 2 : F) * x 0 * x 1) /
      (x 0 * x 1 * x 2) := rfl

/-- The Gyoda--Matsushita generalized Markov Diophantine predicate. -/
def IsGyodaMarkovTriple {R : Type*} [CommSemiring R] (a : Fin 3 → ℕ) (x : Fin 3 → R) : Prop :=
  x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
    (a 0 : R) * x 1 * x 2 + (a 1 : R) * x 2 * x 0 + (a 2 : R) * x 0 * x 1 =
    (3 + (a 0 : R) + (a 1 : R) + (a 2 : R)) * x 0 * x 1 * x 2
/-- Definitional unfolding of `IsGyodaMarkovTriple`. -/
theorem isGyodaMarkovTriple_def {R : Type*} [CommSemiring R] (a : Fin 3 → ℕ) (x : Fin 3 → R) :
    IsGyodaMarkovTriple a x ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
      (a 0 : R) * x 1 * x 2 + (a 1 : R) * x 2 * x 0 + (a 2 : R) * x 0 * x 1 =
      (3 + (a 0 : R) + (a 1 : R) + (a 2 : R)) * x 0 * x 1 * x 2 := Iff.rfl
/-- `simp` / `grind` characterization of `IsGyodaMarkovTriple`. -/
@[simp, grind =] theorem isGyodaMarkovTriple_iff {R : Type*} [CommSemiring R] (a : Fin 3 → ℕ)
    (x : Fin 3 → R) : IsGyodaMarkovTriple a x ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 +
      (a 0 : R) * x 1 * x 2 + (a 1 : R) * x 2 * x 0 + (a 2 : R) * x 0 * x 1 =
      (3 + (a 0 : R) + (a 1 : R) + (a 2 : R)) * x 0 * x 1 * x 2 := Iff.rfl

/-- At `a = 0`, `gyodaMarkovInvariant` specializes to `TauCeti.markovInvariant`. -/
@[simp, grind =] theorem gyodaMarkovInvariant_zero {F : Type*} [Field F] (x : Fin 3 → F) :
    gyodaMarkovInvariant 0 x = markovInvariant (x 0) (x 1) (x 2) := by
  simp [gyodaMarkovInvariant_def, markovInvariant_def]

/-- At `a = 0`, `IsGyodaMarkovTriple` specializes to `TauCeti.IsMarkovTriple`. -/
@[grind =] theorem isGyodaMarkovTriple_zero_iff {R : Type*} [CommRing R] (x : Fin 3 → R) :
    IsGyodaMarkovTriple 0 x ↔ IsMarkovTriple (x 0) (x 1) (x 2) := by
  simp [isGyodaMarkovTriple_iff, isMarkovTriple_iff]

/-- `(1, 1, 1)` satisfies `IsGyodaMarkovTriple a` for every `a : Fin 3 → ℕ`. -/
theorem isGyodaMarkovTriple_ones {R : Type*} [CommSemiring R] (a : Fin 3 → ℕ) :
    IsGyodaMarkovTriple a (fun _ ↦ (1 : R)) := by rw [isGyodaMarkovTriple_iff]; ring

/-- Injective ring homomorphisms preserve and reflect `IsGyodaMarkovTriple`. -/
theorem isGyodaMarkovTriple_map_iff {R S : Type*} [CommSemiring R] [CommSemiring S]
    {φ : R →+* S} (hφ : Function.Injective φ) (a : Fin 3 → ℕ) (x : Fin 3 → R) :
    IsGyodaMarkovTriple a (φ ∘ x) ↔ IsGyodaMarkovTriple a x := by
  rw [isGyodaMarkovTriple_iff, isGyodaMarkovTriple_iff, ← hφ.eq_iff]
  simp [map_add, map_mul, map_pow, map_ofNat]

/-- Alternating mutation word `[0, 1, 0, 1, ...]` of length `n` along the `x 2 = 1` branch. -/
def gyodaBranchWord : ℕ → List (Fin 3)
  | 0 => []
  | n + 1 => gyodaBranchWord n ++ [if n % 2 = 0 then 0 else 1]
/-- Base case `gyodaBranchWord 0 = []`. -/
@[simp, grind =] theorem gyodaBranchWord_zero : gyodaBranchWord 0 = [] := rfl
/-- Step formula for `gyodaBranchWord (n + 1)`. -/
@[simp, grind =] theorem gyodaBranchWord_succ (n : ℕ) :
    gyodaBranchWord (n + 1) = gyodaBranchWord n ++ [if n % 2 = 0 then 0 else 1] := rfl

/-- Sequence of newly generated generalized cluster variables along `gyodaBranchWord`. -/
def gyodaBranchOrbit (F : Type*) [Field F] (a : Fin 3 → ℕ) (n : ℕ) : F :=
  ((gyodaSeed a (fun _ ↦ (1 : F))).mutateWord (gyodaBranchWord n)).x (if n % 2 = 0 then 1 else 0)
/-- Definitional unfolding of `gyodaBranchOrbit`. -/
theorem gyodaBranchOrbit_def (F : Type*) [Field F] (a : Fin 3 → ℕ) (n : ℕ) :
    gyodaBranchOrbit F a n = ((gyodaSeed a (fun _ ↦ (1 : F))).mutateWord (gyodaBranchWord n)).x
      (if n % 2 = 0 then 1 else 0) := rfl
/-- Initial value `gyodaBranchOrbit F a 0 = 1`. -/
@[simp, grind =] theorem gyodaBranchOrbit_zero (F : Type*) [Field F] (a : Fin 3 → ℕ) :
    gyodaBranchOrbit F a 0 = 1 := rfl
/-- Every entry `gyodaBranchOrbit F a n` belongs to `(gyodaSeed a (fun _ ↦ 1)).clusterVariables`. -/
theorem gyodaBranchOrbit_mem_clusterVariables (F : Type*) [Field F] (a : Fin 3 → ℕ) (n : ℕ) :
    gyodaBranchOrbit F a n ∈ (gyodaSeed a (fun _ ↦ (1 : F))).clusterVariables :=
  ⟨gyodaBranchWord n, if n % 2 = 0 then 1 else 0, rfl⟩
end GyodaMarkovDefs

section GyodaMarkovField
variable {F : Type*} [Field F]

/-- On nonzero field triples, `IsGyodaMarkovTriple a x` holds iff
`gyodaMarkovInvariant a x = 3 + a 0 + a 1 + a 2`. -/
theorem isGyodaMarkovTriple_iff_gyodaMarkovInvariant_eq (a : Fin 3 → ℕ) {x : Fin 3 → F}
    (hx : ∀ i, x i ≠ 0) : IsGyodaMarkovTriple a x ↔
      gyodaMarkovInvariant a x = 3 + (a 0 : F) + (a 1 : F) + (a 2 : F) := by
  rw [isGyodaMarkovTriple_iff, gyodaMarkovInvariant_def,
    div_eq_iff (mul_ne_zero (mul_ne_zero (hx 0) (hx 1)) (hx 2))]
  constructor <;> intro h <;> linear_combination h

private lemma gyoda_cyclic_rewrite (a : Fin 3 → ℕ) (y : Fin 3 → F) (k : Fin 3) :
    (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 +
        (a 0 : F) * y 1 * y 2 + (a 1 : F) * y 2 * y 0 + (a 2 : F) * y 0 * y 1 =
      y k ^ 2 + y (k + 1) ^ 2 + y (k + 2) ^ 2 + (a k : F) * y (k + 1) * y (k + 2) +
        (a (k + 1) : F) * y (k + 2) * y k + (a (k + 2) : F) * y k * y (k + 1)) ∧
    y 0 * y 1 * y 2 = y k * y (k + 1) * y (k + 2) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk with rfl | rfl | rfl
  · exact ⟨by simp only [zero_add], by simp only [zero_add]⟩
  · refine ⟨?_, ?_⟩ <;> (simp only [show (1 : Fin 3) + 1 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl]; ring)
  · refine ⟨?_, ?_⟩ <;> (simp only [show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl]; ring)

private lemma gyoda_mut_coords (a : Fin 3 → ℕ) (x : Fin 3 → F) (k : Fin 3) :
    generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k k =
      (x k)⁻¹ * (x (k + 1) ^ 2 + (a k : F) * x (k + 1) * x (k + 2) + x (k + 2) ^ 2) ∧
    generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k (k + 1) =
      x (k + 1) ∧
    generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k (k + 2) =
      x (k + 2) :=
  ⟨by rw [generalizedTupleMutation_apply_same, gyodaExchangePoly_quad],
    generalizedTupleMutation_apply_of_ne _ _ _ _ (by omega),
    generalizedTupleMutation_apply_of_ne _ _ _ _ (by omega)⟩

/-- Mutation invariance of `gyodaMarkovInvariant` in every direction `k : Fin 3` at
`gyodaBaseMatrix`. -/
theorem gyodaMarkovInvariant_generalizedTupleMutation (a : Fin 3 → ℕ) {x : Fin 3 → F} {k : Fin 3}
    (hx : ∀ i, x i ≠ 0)
    (hE : generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k ≠ 0) :
    gyodaMarkovInvariant a
      (generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k) =
      gyodaMarkovInvariant a x := by
  rw [gyodaExchangePoly_quad] at hE; obtain ⟨hc0, hc1, hc2⟩ := gyoda_mut_coords a x k
  obtain ⟨hnum', hden'⟩ := gyoda_cyclic_rewrite a
    (generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k) k
  obtain ⟨hnum, hden⟩ := gyoda_cyclic_rewrite a x k
  rw [gyodaMarkovInvariant_def, gyodaMarkovInvariant_def, hnum', hden', hnum, hden, hc0, hc1, hc2]
  set P := x (k + 1) ^ 2 + (a k : F) * x (k + 1) * x (k + 2) + x (k + 2) ^ 2
  have hu' : P / x k ≠ 0 := div_ne_zero hE (hx k)
  rw [inv_mul_eq_div, div_eq_div_iff
    (mul_ne_zero (mul_ne_zero hu' (hx (k + 1))) (hx (k + 2)))
    (mul_ne_zero (mul_ne_zero (hx k) (hx (k + 1))) (hx (k + 2)))]; field_simp [hx k]; ring

/-- Mutation invariance of `IsGyodaMarkovTriple` in every direction `k : Fin 3` at
`gyodaBaseMatrix`. -/
theorem isGyodaMarkovTriple_generalizedTupleMutation_iff (a : Fin 3 → ℕ) {x : Fin 3 → F}
    {k : Fin 3} (hxk : x k ≠ 0)
    (hE : generalizedExchangePoly gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k ≠ 0) :
    IsGyodaMarkovTriple a
      (generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k) ↔
      IsGyodaMarkovTriple a x := by
  rw [gyodaExchangePoly_quad] at hE; set K : F := 3 + (a 0 : F) + (a 1 : F) + (a 2 : F)
  set P := x (k + 1) ^ 2 + (a k : F) * x (k + 1) * x (k + 2) + x (k + 2) ^ 2
  obtain ⟨hc0, hc1, hc2⟩ := gyoda_mut_coords a x k
  obtain ⟨hnum', hden'⟩ := gyoda_cyclic_rewrite a
    (generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k) k
  obtain ⟨hnum, hden⟩ := gyoda_cyclic_rewrite a x k
  rw [isGyodaMarkovTriple_iff, isGyodaMarkovTriple_iff, hnum', hnum, mul_assoc K, mul_assoc K,
    mul_assoc K, mul_assoc K, hden', hden, hc0, hc1, hc2]
  refine ⟨fun h ↦ ?_, fun h ↦ by field_simp [hxk]; linear_combination P * h⟩
  field_simp [hxk] at h
  have hfac : P * (x k ^ 2 + x (k + 1) ^ 2 + x (k + 2) ^ 2 + (a k : F) * x (k + 1) * x (k + 2) +
      (a (k + 1) : F) * x (k + 2) * x k + (a (k + 2) : F) * x k * x (k + 1) -
      K * (x k * x (k + 1) * x (k + 2))) = 0 := by linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hE)

/-- Cyclic Vieta linear sum relation in direction `k : Fin 3` for `IsGyodaMarkovTriple`. -/
theorem gyodaTupleMutation_add_self (a : Fin 3 → ℕ) {x : Fin 3 → F} {k : Fin 3} (hxk : x k ≠ 0)
    (h : IsGyodaMarkovTriple a x) :
    generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k k + x k =
      (3 + (a 0 : F) + (a 1 : F) + (a 2 : F)) * x (k + 1) * x (k + 2) -
        (a (k + 1) : F) * x (k + 2) - (a (k + 2) : F) * x (k + 1) := by
  obtain ⟨hnum, hden⟩ := gyoda_cyclic_rewrite a x k
  rw [isGyodaMarkovTriple_iff, hnum, mul_assoc _ (x 0), mul_assoc _ (x 0 * x 1), hden] at h
  rw [(gyoda_mut_coords a x k).1]; field_simp [hxk]; linear_combination h

private lemma gyodaSeed_mutateWord_append_x (a : Fin 3 → ℕ) (x : Fin 3 → F)
    (w : List (Fin 3)) (k : Fin 3) : ((gyodaSeed a x).mutateWord (w ++ [k])).x =
      generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a)
        ((gyodaSeed a x).mutateWord w).x gyodaBaseMatrix k := by
  have hBz : (((gyodaSeed a x).mutateWord w).B = gyodaBaseMatrix ∨
      ((gyodaSeed a x).mutateWord w).B = -gyodaBaseMatrix) ∧
      HEq ((gyodaSeed a x).mutateWord w).z (gyodaCoeffs F a) := by
    induction w using List.reverseRecOn with
    | nil => exact ⟨Or.inl rfl, HEq.rfl⟩
    | append_singleton u j ih =>
      rw [GeneralizedClusterSeed.mutateWord_append, GeneralizedClusterSeed.mutateWord_singleton,
        GeneralizedClusterSeed.mutate_B, GeneralizedClusterSeed.mutate_z,
        GeneralizedClusterSeed.mutateWord_r, gyodaSeed_r]
      rcases ih with ⟨hB | hB, hz⟩
      · exact ⟨Or.inr (hB ▸ generalizedMatrixMutation_gyodaBaseMatrix j), hz⟩
      · exact ⟨Or.inl (hB ▸ generalizedMatrixMutation_neg_gyodaBaseMatrix j), hz⟩
  rw [GeneralizedClusterSeed.mutateWord_append, GeneralizedClusterSeed.mutateWord_singleton,
    GeneralizedClusterSeed.mutate_x]
  set s := (gyodaSeed a x).mutateWord w; have hr : s.r = gyodaMultiplicity := by simp [s]
  rcases hBz with ⟨hB, hz⟩; rcases s with ⟨sx, sB, sr, sz⟩
  dsimp only at hr hz hB ⊢; cases hr; cases eq_of_heq hz
  rcases hB with rfl | rfl
  · rfl
  · exact generalizedTupleMutation_gyoda_neg a sx k
end GyodaMarkovField

section OrderedGyodaOrbit
variable {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

/-- Positive-integer Diophantine preservation across the generalized cluster mutation tree: every
word `w` from `(1, 1, 1)` yields positive integers solving `IsGyodaMarkovTriple a`. -/
theorem mutateWord_gyodaSeed_ones_pos_nat (a : Fin 3 → ℕ) (w : List (Fin 3)) :
    ∃ n : Fin 3 → ℕ,
      (∀ i, 0 < n i ∧ ((gyodaSeed a (fun _ ↦ (1 : F))).mutateWord w).x i = (n i : F)) ∧
      IsGyodaMarkovTriple a n := by
  induction w using List.reverseRecOn with
  | nil => refine ⟨fun _ ↦ 1, fun _ ↦ ⟨Nat.zero_lt_one, by simp⟩, isGyodaMarkovTriple_ones a⟩
  | append_singleton u k ih =>
    obtain ⟨n, hn, hmark_n⟩ := ih; set x := ((gyodaSeed a (fun _ ↦ (1 : F))).mutateWord u).x
    have hx_pos : ∀ i, 0 < x i := fun i ↦ (hn i).2 ▸ Nat.cast_pos.mpr (hn i).1
    have hmark_x : IsGyodaMarkovTriple a x := (funext fun i ↦ (hn i).2) ▸
      (isGyodaMarkovTriple_map_iff (φ := Nat.castRingHom F) Nat.cast_injective a n).mpr hmark_n
    set x' := generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix k
    have hx'_pos : ∀ i, 0 < x' i := generalizedTupleMutation_gyoda_pos a hx_pos k
    have hmark_x' : IsGyodaMarkovTriple a x' :=
      (isGyodaMarkovTriple_generalizedTupleMutation_iff a (hx_pos k).ne'
        (generalizedExchangePoly_gyoda_pos a hx_pos k).ne').mpr hmark_x
    let m : ℤ := (3 + (a 0 : ℤ) + (a 1 : ℤ) + (a 2 : ℤ)) * n (k + 1) * n (k + 2) -
      a (k + 1) * n (k + 2) - a (k + 2) * n (k + 1) - n k
    have hm : x' k = (m : F) := by
      have hv := gyodaTupleMutation_add_self a (hx_pos k).ne' hmark_x
      change x' k + x k = _ at hv; rw [(hn k).2, (hn (k + 1)).2, (hn (k + 2)).2] at hv
      dsimp only [m]; push_cast; linarith
    have hm_pos : 0 < m := Int.cast_pos.mp (hm ▸ hx'_pos k)
    let n' : Fin 3 → ℕ := Function.update n k m.toNat
    have hn'_cast : ∀ i, x' i = (n' i : F) := fun i ↦ by
      by_cases hik : i = k
      · subst hik; simp only [n', Function.update_self]
        rw [hm, ← Int.cast_natCast, Int.toNat_of_nonneg hm_pos.le]
      · simp only [n', Function.update_of_ne hik, x',
          generalizedTupleMutation_apply_of_ne _ _ _ _ hik, (hn i).2]
    refine ⟨n', fun i ↦ ⟨?_, by rw [gyodaSeed_mutateWord_append_x]; exact hn'_cast i⟩, ?_⟩
    · by_cases hik : i = k
      · subst hik; simp [n']; omega
      · simp [n', hik, (hn i).1]
    · refine (isGyodaMarkovTriple_map_iff (φ := Nat.castRingHom F) Nat.cast_injective a n').mp ?_
      rw [show (Nat.castRingHom F ∘ n') = x' from funext fun i ↦ (hn'_cast i).symm]; exact hmark_x'

private lemma lt_gyoda_quad_mul_inv {u v : F} (c : ℕ) (hu : 0 < u) (huv : u ≤ v) :
    v < u⁻¹ * (v ^ 2 + (c : F) * v * 1 + 1 ^ 2) ∧ v < u⁻¹ * (1 ^ 2 + (c : F) * 1 * v + v ^ 2) := by
  have hv : 0 < v := lt_of_lt_of_le hu huv
  have hsq : v * u ≤ v ^ 2 := by nlinarith
  have hc : (0 : F) ≤ (c : F) * v := by positivity
  refine ⟨?_, ?_⟩ <;> rw [inv_mul_eq_div, lt_div_iff₀ hu] <;> linarith

private lemma gyodaBranch_step_lt_and_inv (a : Fin 3 → ℕ) (n : ℕ) :
    let x := ((gyodaSeed a (fun _ ↦ (1 : F))).mutateWord (gyodaBranchWord n)).x
    (0 < x (if n % 2 = 0 then 0 else 1) ∧
      x (if n % 2 = 0 then 0 else 1) ≤ x (if n % 2 = 0 then 1 else 0) ∧ x 2 = 1) ∧
    gyodaBranchOrbit F a n < gyodaBranchOrbit F a (n + 1) := by
  have hlt_step : ∀ k (x : Fin 3 → F), 0 < x (if k % 2 = 0 then 0 else 1) →
      x (if k % 2 = 0 then 0 else 1) ≤ x (if k % 2 = 0 then 1 else 0) → x 2 = 1 →
      let x' := generalizedTupleMutation gyodaMultiplicity (gyodaCoeffs F a) x gyodaBaseMatrix
        (if k % 2 = 0 then 0 else 1)
      x' (if (k + 1) % 2 = 0 then 0 else 1) = x (if k % 2 = 0 then 1 else 0) ∧
      x (if k % 2 = 0 then 1 else 0) < x' (if (k + 1) % 2 = 0 then 1 else 0) ∧ x' 2 = 1 :=
    fun k x hpos hle hx2 ↦ by
      by_cases hpar : k % 2 = 0
      · have hpar1 : (k + 1) % 2 ≠ 0 := by omega
        simp only [hpar, ↓reduceIte, hpar1, generalizedTupleMutation_apply, Fin.isValue,
          Fin.reduceEq, generalizedExchangePoly_gyoda_zero, hx2] at hpos hle ⊢
        exact ⟨trivial, (lt_gyoda_quad_mul_inv (a 0) hpos hle).1, trivial⟩
      · have hpar1 : (k + 1) % 2 = 0 := by omega
        simp only [hpar, ↓reduceIte, hpar1, generalizedTupleMutation_apply, Fin.isValue,
          Fin.reduceEq, generalizedExchangePoly_gyoda_one, hx2] at hpos hle ⊢
        exact ⟨trivial, (lt_gyoda_quad_mul_inv (a 1) hpos hle).2, trivial⟩
  have hinv : ∀ k, let x := ((gyodaSeed a (fun _ ↦ (1 : F))).mutateWord (gyodaBranchWord k)).x
      0 < x (if k % 2 = 0 then 0 else 1) ∧
        x (if k % 2 = 0 then 0 else 1) ≤ x (if k % 2 = 0 then 1 else 0) ∧ x 2 = 1 := fun k ↦ by
    induction k with
    | zero => exact ⟨zero_lt_one, le_rfl, rfl⟩
    | succ k ih =>
      rcases ih with ⟨hpos, hle, hx2⟩; obtain ⟨hpas, hlt, hx2'⟩ := hlt_step k _ hpos hle hx2
      dsimp only at hpas hlt hx2' ⊢
      rw [gyodaBranchWord_succ, gyodaSeed_mutateWord_append_x, hpas]
      exact ⟨lt_of_lt_of_le hpos hle, hlt.le, hx2'⟩
  obtain ⟨hpos, hle, hx2⟩ := hinv n
  refine ⟨⟨hpos, hle, hx2⟩, ?_⟩
  rw [gyodaBranchOrbit_def, gyodaBranchOrbit_def, gyodaBranchWord_succ,
    gyodaSeed_mutateWord_append_x]
  exact (hlt_step n _ hpos hle hx2).2.1

/-- For every `a : Fin 3 → ℕ`, `gyodaBranchOrbit F a` is strictly increasing (`StrictMono`). -/
theorem strictMono_gyodaBranchOrbit (a : Fin 3 → ℕ) : StrictMono (gyodaBranchOrbit F a) :=
  strictMono_nat_of_lt_succ fun n ↦ (gyodaBranch_step_lt_and_inv (F := F) a n).2

/-- The set of generalized cluster variables of `gyodaSeed a (fun _ ↦ 1)` is infinite. -/
theorem infinite_clusterVariables_gyodaSeed (a : Fin 3 → ℕ) :
    (gyodaSeed a (fun _ ↦ (1 : F))).clusterVariables.Infinite := by
  refine Set.Infinite.mono ?_
    (Set.infinite_range_of_injective (strictMono_gyodaBranchOrbit (F := F) a).injective)
  rintro _ ⟨n, rfl⟩; exact gyodaBranchOrbit_mem_clusterVariables F a n
end OrderedGyodaOrbit

/-- `IsGyodaMarkovTriple a` admits infinitely many positive integer solutions for every `a`. -/
theorem infinite_pos_nat_gyodaMarkovTriples (a : Fin 3 → ℕ) :
    { n : Fin 3 → ℕ | (∀ i, 0 < n i) ∧ IsGyodaMarkovTriple a n }.Infinite := by
  classical
  choose f hf_pos hf_mark using fun k ↦
    mutateWord_gyodaSeed_ones_pos_nat (F := ℚ) a (gyodaBranchWord k)
  refine Set.Infinite.mono (s := Set.range f) ?_
    (Set.infinite_range_of_injective fun k₁ k₂ heq ↦ ?_)
  · rintro _ ⟨k, rfl⟩; exact ⟨fun i ↦ (hf_pos k i).1, hf_mark k⟩
  apply (strictMono_gyodaBranchOrbit (F := ℚ) a).injective
  have hmax : ∀ k, gyodaBranchOrbit ℚ a k = max (f k 0 : ℚ) (f k 1 : ℚ) := fun k ↦ by
    obtain ⟨⟨_, hle, _⟩, _⟩ := gyodaBranch_step_lt_and_inv (F := ℚ) a k; rw [gyodaBranchOrbit_def]
    by_cases hpar : k % 2 = 0 <;>
      simp only [hpar, ↓reduceIte, (hf_pos k 0).2, (hf_pos k 1).2] at hle ⊢
    · exact (max_eq_right hle).symm
    · exact (max_eq_left hle).symm
  rw [hmax k₁, hmax k₂, heq]

end Papers.arxiv_2406_07582
