module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Sentinelli, "Reflections and
   quotients in Coxeter groups", arXiv:2405.10985, https://arxiv.org/abs/2405.10985. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10985.ParabolicBruhat

/-!
# Type `B₄` Parabolic Quotients, Simple Descents, and Reflection Inversions

This module formalizes the type `B₄` Coxeter matrix and all identities of the explicit type `B₄`
calculation in `main.tex`, working universally over any Coxeter
system `cs : CoxeterSystem CoxeterMatrix.typeBFour W` and instantiating a joint non-vacuity witness
on the canonical Coxeter group `CoxeterMatrix.typeBFour.Group`:

1. **Type `B₄` Coxeter matrix (`CoxeterMatrix.typeBFour`)**: indexed by `Fin 4` with simple bond
   orders `m(0, 1) = 4`, `m(1, 2) = m(2, 3) = 3`, and `m(0, 2) = m(0, 3) = m(1, 3) = 2`, obtained
   by pulling back `CoxeterMatrix.B 4` along `Fin.rev_injective`.
2. **Weak-order pair and simple right descents**: for `u = s₂ s₃ s₂` and
   `v = s₂ s₃ s₂ s₁ s₀ s₂ s₃`, verification of `u⁻¹ * v = s₁ s₀ s₂ s₃`, exact Coxeter lengths
   `ℓ(u) = 3`, `ℓ(u⁻¹ * v) = 4`, `ℓ(v) = 7`, right weak order comparison `u ≤_R v`, and simple
   right descent sets `D_R(v) = {0, 2, 3}` and `D_R(u⁻¹ * v) = {0, 3}`.
3. **Maximal parabolic projections and left reflection inversions**: closed-form evaluations of
   `cs.maxParabolicProj 3 v = s₁ s₂ s₃`, `cs.maxParabolicProj 0 v = s₃ s₂ s₁ s₀`, and the left
   reflection inversion sets `T_L(u)`, `T_L(v^{S \ {3}})`, `T_L(v^{S \ {0}})`, and `T_L(v)`,
   together with the union decomposition `T_L(v) = T_L(u) ∪ T_L(v^{S \ {3}}) ∪ T_L(v^{S \ {0}})`
   and a concrete non-disjointness witness on `CoxeterMatrix.typeBFour.toCoxeterSystem`.

## Main declarations

* `CoxeterMatrix.typeBFour`, `CoxeterMatrix.typeBFour_zero_one`, `CoxeterMatrix.typeBFour_one_two`,
  `CoxeterMatrix.typeBFour_two_three`, `CoxeterMatrix.typeBFour_zero_two`,
  `CoxeterMatrix.typeBFour_zero_three`, `CoxeterMatrix.typeBFour_one_three`: the type `B₄` Coxeter
  matrix with bond `4` at `(0, 1)` and its off-diagonal entry evaluations.
* `CoxeterSystem.typeBFourElemU`, `CoxeterSystem.typeBFourElemV`,
  `CoxeterSystem.typeBFourElemU_inv_mul_typeBFourElemV`, `CoxeterSystem.length_typeBFourElemU`,
  `CoxeterSystem.length_inv_typeBFourElemU_mul_typeBFourElemV`,
  `CoxeterSystem.length_typeBFourElemV`,
  `CoxeterSystem.rightWeakLE_typeBFourElemU_typeBFourElemV`: the elements `u` and `v`, their
  quotient `u⁻¹ * v`, exact lengths, and right weak order relation.
* `CoxeterSystem.rightDescents_typeBFourElemV`,
  `CoxeterSystem.rightDescents_inv_typeBFourElemU_mul_typeBFourElemV`: exact simple right descent
  sets of `v` and `u⁻¹ * v`.
* `CoxeterSystem.leftInversions_typeBFourElemU`,
  `CoxeterSystem.maxParabolicProj_three_typeBFourElemV`,
  `CoxeterSystem.leftInversions_maxParabolicProj_three_typeBFourElemV`,
  `CoxeterSystem.maxParabolicProj_zero_typeBFourElemV`,
  `CoxeterSystem.leftInversions_maxParabolicProj_zero_typeBFourElemV`,
  `CoxeterSystem.leftInversions_typeBFourElemV`,
  `CoxeterSystem.leftInversions_typeBFourElemV_eq_union`: maximal parabolic projections and left
  reflection inversion sets.
* `CoxeterSystem.exists_typeBFour_nonvacuity_witness`: concrete joint non-vacuity witness on
  `CoxeterMatrix.typeBFour.toCoxeterSystem`.

## Source correspondence

`main.tex`:

* Section 2, type `B₄` Coxeter matrix and calculation (lines 248–258):
  `CoxeterMatrix.typeBFour`, `CoxeterSystem.typeBFourElemU`, `CoxeterSystem.typeBFourElemV`,
  `CoxeterSystem.typeBFourElemU_inv_mul_typeBFourElemV`,
  `CoxeterSystem.rightWeakLE_typeBFourElemU_typeBFourElemV`,
  `CoxeterSystem.rightDescents_typeBFourElemV`,
  `CoxeterSystem.rightDescents_inv_typeBFourElemU_mul_typeBFourElemV`,
  `CoxeterSystem.leftInversions_typeBFourElemU`,
  `CoxeterSystem.maxParabolicProj_three_typeBFourElemV`,
  `CoxeterSystem.leftInversions_maxParabolicProj_three_typeBFourElemV`,
  `CoxeterSystem.maxParabolicProj_zero_typeBFourElemV`,
  `CoxeterSystem.leftInversions_maxParabolicProj_zero_typeBFourElemV`,
  `CoxeterSystem.leftInversions_typeBFourElemV`,
  `CoxeterSystem.leftInversions_typeBFourElemV_eq_union`,
  `CoxeterSystem.exists_typeBFour_nonvacuity_witness`.

## Formalization Notes

None.
-/

public section

namespace CoxeterMatrix

/-- The Coxeter matrix of type `B₄` indexed by `Fin 4` with off-diagonal bond orders `m(0, 1) = 4`,
`m(1, 2) = m(2, 3) = 3`, and `m(0, 2) = m(0, 3) = m(1, 3) = 2`, obtained by pulling back
`CoxeterMatrix.B 4` along order reversal `Fin.rev`. -/
def typeBFour : CoxeterMatrix (Fin 4) :=
  (CoxeterMatrix.B 4).comap Fin.rev_injective

/-- Definitional unfolding of `CoxeterMatrix.typeBFour`. -/
theorem typeBFour_def : typeBFour = (CoxeterMatrix.B 4).comap Fin.rev_injective := (rfl)

@[simp, grind =]
theorem typeBFour_apply (i j : Fin 4) : typeBFour i j = CoxeterMatrix.B 4 i.rev j.rev :=
  (CoxeterMatrix.B 4).comap_apply Fin.rev_injective i j

/-- In `CoxeterMatrix.typeBFour`, the bond order between generators `0` and `1` is `4`. -/
theorem typeBFour_zero_one : typeBFour 0 1 = 4 := by
  rw [typeBFour_apply]
  decide

/-- In `CoxeterMatrix.typeBFour`, the bond order between generators `1` and `2` is `3`. -/
theorem typeBFour_one_two : typeBFour 1 2 = 3 := by
  rw [typeBFour_apply]
  decide

/-- In `CoxeterMatrix.typeBFour`, the bond order between generators `2` and `3` is `3`. -/
theorem typeBFour_two_three : typeBFour 2 3 = 3 := by
  rw [typeBFour_apply]
  decide

/-- In `CoxeterMatrix.typeBFour`, generators `0` and `2` commute (`m(0, 2) = 2`). -/
theorem typeBFour_zero_two : typeBFour 0 2 = 2 := by
  rw [typeBFour_apply]
  decide

/-- In `CoxeterMatrix.typeBFour`, generators `0` and `3` commute (`m(0, 3) = 2`). -/
theorem typeBFour_zero_three : typeBFour 0 3 = 2 := by
  rw [typeBFour_apply]
  decide

/-- In `CoxeterMatrix.typeBFour`, generators `1` and `3` commute (`m(1, 3) = 2`). -/
theorem typeBFour_one_three : typeBFour 1 3 = 2 := by
  rw [typeBFour_apply]
  decide

end CoxeterMatrix

namespace CoxeterSystem

/-! ### Signed-permutation representation and positive-root inversion lower bound -/

section SignedPermBound

private def typeBFourGen : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => Matrix.of fun r c ↦ if r = c then (if r = 0 then -1 else 1) else 0
  | 1 => Matrix.of fun r c ↦ if r = Equiv.swap 0 1 c then 1 else 0
  | 2 => Matrix.of fun r c ↦ if r = Equiv.swap 1 2 c then 1 else 0
  | 3 => Matrix.of fun r c ↦ if r = Equiv.swap 2 3 c then 1 else 0

private def fin4All (p : Fin 4 → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3

private lemma of_fin4All_eq_true {p : Fin 4 → Bool} (h : fin4All p = true) (k : Fin 4) :
    p k = true := by
  simp only [fin4All, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩
  fin_cases k <;> assumption

private lemma isLiftable_typeBFourGen :
    CoxeterMatrix.IsLiftable CoxeterMatrix.typeBFour typeBFourGen := by
  have h : ∀ i : Fin 4,
      (fin4All fun j ↦ fin4All fun r ↦ fin4All fun c ↦
        decide (((typeBFourGen i * typeBFourGen j) ^
          CoxeterMatrix.B 4 i.rev j.rev) r c = (1 : Matrix (Fin 4) (Fin 4) ℤ) r c)) = true := by
    intro i
    fin_cases i <;> decide
  intro i j
  rw [CoxeterMatrix.typeBFour_apply]
  exact Matrix.ext fun r c ↦
    of_decide_eq_true (of_fin4All_eq_true (of_fin4All_eq_true (of_fin4All_eq_true (h i) j) r) c)

private def vecOf (A : Matrix (Fin 4) (Fin 4) ℤ) : Fin 4 → ℤ :=
  Matrix.vecMul ![1, 2, 3, 4] A

private def negRootCount (f : Fin 4 → ℤ) : ℕ :=
  (if f 0 < 0 then 1 else 0) + (if f 1 < 0 then 1 else 0) +
  (if f 2 < 0 then 1 else 0) + (if f 3 < 0 then 1 else 0) +
  (if f 1 < f 0 then 1 else 0) + (if f 2 < f 0 then 1 else 0) +
  (if f 3 < f 0 then 1 else 0) + (if f 2 < f 1 then 1 else 0) +
  (if f 3 < f 1 then 1 else 0) + (if f 3 < f 2 then 1 else 0) +
  (if f 1 + f 0 < 0 then 1 else 0) + (if f 2 + f 0 < 0 then 1 else 0) +
  (if f 3 + f 0 < 0 then 1 else 0) + (if f 2 + f 1 < 0 then 1 else 0) +
  (if f 3 + f 1 < 0 then 1 else 0) + (if f 3 + f 2 < 0 then 1 else 0)

private lemma ite_neg_lt_zero_le (x : ℤ) :
    (if -x < 0 then 1 else 0) ≤ (if x < 0 then 1 else 0) + 1 := by
  split_ifs <;> omega

private lemma ite_swap_lt_le (x y : ℤ) :
    (if x < y then 1 else 0) ≤ (if y < x then 1 else 0) + 1 := by
  split_ifs <;> omega

private lemma ite_lt_neg_add_ite_add_neg (x y : ℤ) :
    (if y < -x then 1 else 0) + (if y + -x < 0 then 1 else 0) =
      (if y < x then 1 else 0) + (if y + x < 0 then 1 else 0) := by
  split_ifs <;> omega

private lemma vecMul_typeBFourGen_zero (f : Fin 4 → ℤ) :
    Matrix.vecMul f (typeBFourGen 0) 0 = -f 0 ∧
      Matrix.vecMul f (typeBFourGen 0) 1 = f 1 ∧
      Matrix.vecMul f (typeBFourGen 0) 2 = f 2 ∧
      Matrix.vecMul f (typeBFourGen 0) 3 = f 3 := by
  simp [Matrix.vecMul, dotProduct, typeBFourGen]

private lemma vecMul_typeBFourGen_one (f : Fin 4 → ℤ) :
    Matrix.vecMul f (typeBFourGen 1) 0 = f 1 ∧
      Matrix.vecMul f (typeBFourGen 1) 1 = f 0 ∧
      Matrix.vecMul f (typeBFourGen 1) 2 = f 2 ∧
      Matrix.vecMul f (typeBFourGen 1) 3 = f 3 := by
  simp [Matrix.vecMul, dotProduct, typeBFourGen, Equiv.swap_apply_def]

private lemma vecMul_typeBFourGen_two (f : Fin 4 → ℤ) :
    Matrix.vecMul f (typeBFourGen 2) 0 = f 0 ∧
      Matrix.vecMul f (typeBFourGen 2) 1 = f 2 ∧
      Matrix.vecMul f (typeBFourGen 2) 2 = f 1 ∧
      Matrix.vecMul f (typeBFourGen 2) 3 = f 3 := by
  simp [Matrix.vecMul, dotProduct, typeBFourGen, Equiv.swap_apply_def]

private lemma vecMul_typeBFourGen_three (f : Fin 4 → ℤ) :
    Matrix.vecMul f (typeBFourGen 3) 0 = f 0 ∧
      Matrix.vecMul f (typeBFourGen 3) 1 = f 1 ∧
      Matrix.vecMul f (typeBFourGen 3) 2 = f 3 ∧
      Matrix.vecMul f (typeBFourGen 3) 3 = f 2 := by
  simp [Matrix.vecMul, dotProduct, typeBFourGen, Equiv.swap_apply_def]

private lemma negRootCount_vecOf_mul_typeBFourGen_le (A : Matrix (Fin 4) (Fin 4) ℤ) (i : Fin 4) :
    negRootCount (vecOf (A * typeBFourGen i)) ≤ negRootCount (vecOf A) + 1 := by
  rw [vecOf, ← Matrix.vecMul_vecMul, ← vecOf]
  set f := vecOf A
  fin_cases i
  · obtain ⟨e0, e1, e2, e3⟩ := vecMul_typeBFourGen_zero f
    simp only [Fin.zero_eta, negRootCount, e0, e1, e2, e3]
    have h0 := ite_neg_lt_zero_le (f 0)
    have h1 := ite_lt_neg_add_ite_add_neg (f 0) (f 1)
    have h2 := ite_lt_neg_add_ite_add_neg (f 0) (f 2)
    have h3 := ite_lt_neg_add_ite_add_neg (f 0) (f 3)
    linarith
  · obtain ⟨e0, e1, e2, e3⟩ := vecMul_typeBFourGen_one f
    simp only [Fin.mk_one, negRootCount, e0, e1, e2, e3]
    have h01 := ite_swap_lt_le (f 0) (f 1)
    have hs01 : (if f 0 + f 1 < 0 then 1 else 0) = (if f 1 + f 0 < 0 then 1 else 0) := by
      rw [add_comm (f 0) (f 1)]
    linarith
  · obtain ⟨e0, e1, e2, e3⟩ := vecMul_typeBFourGen_two f
    simp only [Fin.reduceFinMk, negRootCount, e0, e1, e2, e3]
    have h12 := ite_swap_lt_le (f 1) (f 2)
    have hs12 : (if f 1 + f 2 < 0 then 1 else 0) = (if f 2 + f 1 < 0 then 1 else 0) := by
      rw [add_comm (f 1) (f 2)]
    linarith
  · obtain ⟨e0, e1, e2, e3⟩ := vecMul_typeBFourGen_three f
    simp only [Fin.reduceFinMk, negRootCount, e0, e1, e2, e3]
    have h23 := ite_swap_lt_le (f 2) (f 3)
    have hs23 : (if f 2 + f 3 < 0 then 1 else 0) = (if f 3 + f 2 < 0 then 1 else 0) := by
      rw [add_comm (f 2) (f 3)]
    linarith

private def evalWord (ω : List (Fin 4)) : Matrix (Fin 4) (Fin 4) ℤ :=
  (ω.map typeBFourGen).prod

private lemma negRootCount_mul_evalWord_le (ω : List (Fin 4)) (A : Matrix (Fin 4) (Fin 4) ℤ) :
    negRootCount (vecOf (A * evalWord ω)) ≤ negRootCount (vecOf A) + ω.length := by
  induction ω generalizing A with
  | nil =>
    simp [evalWord]
  | cons i ω ih =>
    rw [evalWord, List.map_cons, List.prod_cons, ← mul_assoc]
    have hstep := negRootCount_vecOf_mul_typeBFourGen_le A i
    have hrest := ih (A * typeBFourGen i)
    simp only [List.length_cons, evalWord] at hrest ⊢
    omega

private lemma negRootCount_one_eq_zero : negRootCount (vecOf 1) = 0 := by
  decide

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.typeBFour W)

private lemma lift_wordProd_eq_evalWord (ω : List (Fin 4)) :
    cs.lift ⟨typeBFourGen, isLiftable_typeBFourGen⟩ (cs.wordProd ω) = evalWord ω := by
  induction ω with
  | nil =>
    simp [evalWord]
  | cons i ω ih =>
    rw [cs.wordProd_cons, map_mul, cs.lift_apply_simple, ih]
    rfl

private lemma negRootCount_lift_le_length (w : W) :
    negRootCount (vecOf (cs.lift ⟨typeBFourGen, isLiftable_typeBFourGen⟩ w)) ≤ cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [lift_wordProd_eq_evalWord cs ω, hω.eq]
  have h := negRootCount_mul_evalWord_le ω 1
  rwa [one_mul, negRootCount_one_eq_zero, zero_add] at h

private lemma length_wordProd_eq_of_evalWord (ω : List (Fin 4))
    (h : negRootCount (vecOf (evalWord ω)) = ω.length) :
    cs.length (cs.wordProd ω) = ω.length := by
  apply Nat.le_antisymm (cs.length_wordProd_le ω)
  rw [← h, ← lift_wordProd_eq_evalWord cs ω]
  exact negRootCount_lift_le_length cs (cs.wordProd ω)

private lemma notMem_rightDescents_wordProd_of_evalWord (ω : List (Fin 4)) (i : Fin 4)
    (h : ω.length < negRootCount (vecOf (evalWord (ω ++ [i])))) :
    i ∉ cs.rightDescents (cs.wordProd ω) := by
  rw [cs.mem_rightDescents, cs.not_isRightDescent_iff]
  have hle := cs.length_wordProd_le ω
  have hmul : cs.wordProd ω * cs.simple i = cs.wordProd (ω ++ [i]) := by
    rw [cs.wordProd_append, cs.wordProd_singleton]
  have hge : negRootCount (vecOf (evalWord (ω ++ [i]))) ≤
      cs.length (cs.wordProd (ω ++ [i])) := by
    rw [← lift_wordProd_eq_evalWord cs (ω ++ [i])]
    exact negRootCount_lift_le_length cs (cs.wordProd (ω ++ [i]))
  have hstep := cs.length_mul_le (cs.wordProd ω) (cs.simple i)
  rw [cs.length_simple] at hstep
  rw [hmul] at hstep ⊢
  omega

private lemma mem_rightDescents_of_mul_eq_wordProd {w : W} {i : Fin 4} (ω' : List (Fin 4))
    (hmul : w * cs.simple i = cs.wordProd ω') (hlen : ω'.length < cs.length w) :
    i ∈ cs.rightDescents w := by
  rw [cs.mem_rightDescents, cs.isRightDescent_iff]
  have hle := cs.length_wordProd_le ω'
  have hpar := cs.length_mul_simple w i
  rw [hmul] at hpar ⊢
  omega

end SignedPermBound

/-! ### Type `B₄` elements, descents, maximal parabolic projections, and left inversions -/

section TypeBFourIdentities

variable {W : Type*} [Group W] (cs : CoxeterSystem CoxeterMatrix.typeBFour W)

/-- The element `u = s₂ s₃ s₂` in a Coxeter system of type `CoxeterMatrix.typeBFour`. -/
def typeBFourElemU : W :=
  cs.simple 2 * cs.simple 3 * cs.simple 2

/-- The element `v = s₂ s₃ s₂ s₁ s₀ s₂ s₃` in a Coxeter system of type
`CoxeterMatrix.typeBFour`. -/
def typeBFourElemV : W :=
  cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0 * cs.simple 2 * cs.simple 3

/-- Definitional unfolding of `CoxeterSystem.typeBFourElemU`. -/
theorem typeBFourElemU_def : cs.typeBFourElemU = cs.simple 2 * cs.simple 3 * cs.simple 2 := (rfl)

/-- Definitional unfolding of `CoxeterSystem.typeBFourElemV`. -/
theorem typeBFourElemV_def :
    cs.typeBFourElemV =
      cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0 * cs.simple 2 *
        cs.simple 3 := (rfl)

private lemma wordProd_two_three_two :
    cs.wordProd [2, 3, 2] = cs.typeBFourElemU := by
  simp only [typeBFourElemU_def, cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]

private lemma wordProd_one_zero_two_three :
    cs.wordProd [1, 0, 2, 3] =
      cs.simple 1 * cs.simple 0 * cs.simple 2 * cs.simple 3 := by
  simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]

private lemma wordProd_typeBFourElemV :
    cs.wordProd [2, 3, 2, 1, 0, 2, 3] = cs.typeBFourElemV := by
  simp only [typeBFourElemV_def, cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]

private lemma simple_zero_comm_two :
    cs.simple 0 * cs.simple 2 = cs.simple 2 * cs.simple 0 :=
  (cs.commute_simple_of_eq_two CoxeterMatrix.typeBFour_zero_two).eq

private lemma simple_zero_comm_three :
    cs.simple 0 * cs.simple 3 = cs.simple 3 * cs.simple 0 :=
  (cs.commute_simple_of_eq_two CoxeterMatrix.typeBFour_zero_three).eq

private lemma simple_one_comm_three :
    cs.simple 1 * cs.simple 3 = cs.simple 3 * cs.simple 1 :=
  (cs.commute_simple_of_eq_two CoxeterMatrix.typeBFour_one_three).eq

private lemma braid_one_two :
    cs.simple 1 * cs.simple 2 * cs.simple 1 = cs.simple 2 * cs.simple 1 * cs.simple 2 := by
  have h := cs.wordProd_braidWord_eq 2 1
  have h21 : CoxeterMatrix.typeBFour 2 1 = 3 := by
    rw [CoxeterMatrix.typeBFour.symmetric 2 1, CoxeterMatrix.typeBFour_one_two]
  rw [braidWord, braidWord, h21, CoxeterMatrix.typeBFour_one_two] at h
  simpa only [alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc] using h

private lemma braid_two_three :
    cs.simple 2 * cs.simple 3 * cs.simple 2 = cs.simple 3 * cs.simple 2 * cs.simple 3 := by
  have h := cs.wordProd_braidWord_eq 3 2
  have h32 : CoxeterMatrix.typeBFour 3 2 = 3 := by
    rw [CoxeterMatrix.typeBFour.symmetric 3 2, CoxeterMatrix.typeBFour_two_three]
  rw [braidWord, braidWord, h32, CoxeterMatrix.typeBFour_two_three] at h
  simpa only [alternatingWord, List.concat_eq_append, List.nil_append, List.cons_append,
    cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc] using h

private lemma conj_three_two_one :
    cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 =
      cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 := by
  calc
    cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3
      = cs.simple 3 * (cs.simple 2 * cs.simple 1 * cs.simple 2) * cs.simple 3 := by group
    _ = cs.simple 3 * (cs.simple 1 * cs.simple 2 * cs.simple 1) * cs.simple 3 := by
        rw [← braid_one_two cs]
    _ = (cs.simple 3 * cs.simple 1) * cs.simple 2 * (cs.simple 1 * cs.simple 3) := by group
    _ = (cs.simple 1 * cs.simple 3) * cs.simple 2 * (cs.simple 3 * cs.simple 1) := by
        rw [← simple_one_comm_three cs, simple_one_comm_three cs]
    _ = cs.simple 1 * (cs.simple 3 * cs.simple 2 * cs.simple 3) * cs.simple 1 := by group
    _ = cs.simple 1 * (cs.simple 2 * cs.simple 3 * cs.simple 2) * cs.simple 1 := by
        rw [← braid_two_three cs]
    _ = cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 := by group

private lemma typeBFourElemV_eq_mul_simple_zero :
    cs.typeBFourElemV =
      cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 *
        cs.simple 0 := by
  calc
    cs.typeBFourElemV
      = cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 *
          (cs.simple 0 * cs.simple 2) * cs.simple 3 := by
        rw [typeBFourElemV_def]
        group
    _ = cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 *
          (cs.simple 2 * cs.simple 0) * cs.simple 3 := by
        rw [simple_zero_comm_two cs]
    _ = cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 *
          (cs.simple 0 * cs.simple 3) := by
        group
    _ = cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 *
          (cs.simple 3 * cs.simple 0) := by
        rw [simple_zero_comm_three cs]
    _ = cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 *
          cs.simple 0 := by
        group

private lemma typeBFourElemV_eq_three_two_one_two_three_two_zero :
    cs.typeBFourElemV =
      cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 *
        cs.simple 0 := by
  calc
    cs.typeBFourElemV
      = (cs.simple 2 * cs.simple 3 * cs.simple 2) * cs.simple 1 * cs.simple 2 * cs.simple 3 *
          cs.simple 0 := by
        rw [typeBFourElemV_eq_mul_simple_zero cs]
    _ = (cs.simple 3 * cs.simple 2 * cs.simple 3) * cs.simple 1 * cs.simple 2 * cs.simple 3 *
          cs.simple 0 := by
        rw [braid_two_three cs]
    _ = cs.simple 3 * cs.simple 2 * (cs.simple 3 * cs.simple 1) * cs.simple 2 * cs.simple 3 *
          cs.simple 0 := by
        group
    _ = cs.simple 3 * cs.simple 2 * (cs.simple 1 * cs.simple 3) * cs.simple 2 * cs.simple 3 *
          cs.simple 0 := by
        rw [← simple_one_comm_three cs]
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * (cs.simple 3 * cs.simple 2 * cs.simple 3) *
          cs.simple 0 := by
        group
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * (cs.simple 2 * cs.simple 3 * cs.simple 2) *
          cs.simple 0 := by
        rw [← braid_two_three cs]
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 *
          cs.simple 0 := by
        group

private lemma typeBFourElemV_factor_zero :
    cs.typeBFourElemV =
      (cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0) * cs.typeBFourElemU := by
  calc
    cs.typeBFourElemV
      = cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 *
          (cs.simple 2 * cs.simple 0) := by
        rw [typeBFourElemV_eq_three_two_one_two_three_two_zero cs]
        group
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 *
          (cs.simple 0 * cs.simple 2) := by
        rw [← simple_zero_comm_two cs]
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 *
          (cs.simple 3 * cs.simple 0) * cs.simple 2 := by
        group
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 *
          (cs.simple 0 * cs.simple 3) * cs.simple 2 := by
        rw [← simple_zero_comm_three cs]
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * (cs.simple 2 * cs.simple 0) *
          cs.simple 3 * cs.simple 2 := by
        group
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * (cs.simple 0 * cs.simple 2) *
          cs.simple 3 * cs.simple 2 := by
        rw [← simple_zero_comm_two cs]
    _ = (cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0) * cs.typeBFourElemU := by
        rw [typeBFourElemU_def]
        group

private lemma typeBFourElemV_factor_three :
    cs.typeBFourElemV =
      (cs.simple 1 * cs.simple 2 * cs.simple 3) *
        (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) := by
  calc
    cs.typeBFourElemV
      = (cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3) *
          cs.simple 2 * cs.simple 0 := by
        rw [typeBFourElemV_eq_three_two_one_two_three_two_zero cs]
    _ = (cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1) *
          cs.simple 2 * cs.simple 0 := by
        rw [conj_three_two_one cs]
    _ = (cs.simple 1 * cs.simple 2 * cs.simple 3) *
          (cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0) := by
        group

/-- In any Coxeter system of type `CoxeterMatrix.typeBFour`, `(u)⁻¹ * v = s₁ s₀ s₂ s₃` for
`u = cs.typeBFourElemU` and `v = cs.typeBFourElemV`. -/
theorem typeBFourElemU_inv_mul_typeBFourElemV :
    (cs.typeBFourElemU)⁻¹ * cs.typeBFourElemV =
      cs.simple 1 * cs.simple 0 * cs.simple 2 * cs.simple 3 := by
  have hv : cs.typeBFourElemV =
      cs.typeBFourElemU * (cs.simple 1 * cs.simple 0 * cs.simple 2 * cs.simple 3) := by
    rw [typeBFourElemU_def, typeBFourElemV_def]
    group
  rw [hv, inv_mul_cancel_left]

/-- The element `cs.typeBFourElemU = s₂ s₃ s₂` has Coxeter length `3`. -/
theorem length_typeBFourElemU : cs.length cs.typeBFourElemU = 3 := by
  rw [← wordProd_two_three_two cs]
  exact length_wordProd_eq_of_evalWord cs [2, 3, 2] (by decide)

/-- The quotient `(cs.typeBFourElemU)⁻¹ * cs.typeBFourElemV = s₁ s₀ s₂ s₃` has Coxeter
length `4`. -/
theorem length_inv_typeBFourElemU_mul_typeBFourElemV :
    cs.length ((cs.typeBFourElemU)⁻¹ * cs.typeBFourElemV) = 4 := by
  rw [cs.typeBFourElemU_inv_mul_typeBFourElemV, ← wordProd_one_zero_two_three cs]
  exact length_wordProd_eq_of_evalWord cs [1, 0, 2, 3] (by decide)

/-- The element `cs.typeBFourElemV = s₂ s₃ s₂ s₁ s₀ s₂ s₃` has Coxeter length `7`. -/
theorem length_typeBFourElemV : cs.length cs.typeBFourElemV = 7 := by
  rw [← wordProd_typeBFourElemV cs]
  exact length_wordProd_eq_of_evalWord cs [2, 3, 2, 1, 0, 2, 3] (by decide)

/-- In any Coxeter system of type `CoxeterMatrix.typeBFour`, `cs.typeBFourElemU` precedes
`cs.typeBFourElemV` in the right weak order. -/
theorem rightWeakLE_typeBFourElemU_typeBFourElemV :
    cs.RightWeakLE cs.typeBFourElemU cs.typeBFourElemV := by
  rw [cs.rightWeakLE_iff, cs.length_typeBFourElemU,
    cs.length_inv_typeBFourElemU_mul_typeBFourElemV, cs.length_typeBFourElemV]

/-- The simple right descent set of `cs.typeBFourElemV` is `{0, 2, 3}`. -/
theorem rightDescents_typeBFourElemV :
    cs.rightDescents cs.typeBFourElemV = {0, 2, 3} := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    refine mem_rightDescents_of_mul_eq_wordProd cs [2, 3, 2, 1, 2, 3] ?_ ?_
    · rw [typeBFourElemV_eq_mul_simple_zero cs, cs.simple_mul_simple_cancel_right]
      simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
    · rw [cs.length_typeBFourElemV]
      decide
  · have h1 : (1 : Fin 4) ∉ ({0, 2, 3} : Set (Fin 4)) := by decide
    simp only [Fin.mk_one, h1, iff_false]
    rw [← wordProd_typeBFourElemV cs]
    exact notMem_rightDescents_wordProd_of_evalWord cs [2, 3, 2, 1, 0, 2, 3] 1 (by decide)
  · have h2 : (2 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4)) := by decide
    simp only [Fin.reduceFinMk, h2, iff_true]
    refine mem_rightDescents_of_mul_eq_wordProd cs [3, 2, 1, 2, 3, 0] ?_ ?_
    · calc
        cs.typeBFourElemV * cs.simple 2
          = cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 *
              (cs.simple 2 * cs.simple 0) * cs.simple 2 := by
            rw [typeBFourElemV_eq_three_two_one_two_three_two_zero cs]
            group
        _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 *
              (cs.simple 0 * cs.simple 2) * cs.simple 2 := by
            rw [← simple_zero_comm_two cs]
        _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 0 := by
            simp [mul_assoc]
        _ = cs.wordProd [3, 2, 1, 2, 3, 0] := by
            simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
    · rw [cs.length_typeBFourElemV]
      decide
  · have h3 : (3 : Fin 4) ∈ ({0, 2, 3} : Set (Fin 4)) := by decide
    simp only [Fin.reduceFinMk, h3, iff_true]
    refine mem_rightDescents_of_mul_eq_wordProd cs [2, 3, 2, 1, 0, 2] ?_ ?_
    · rw [typeBFourElemV_def, cs.simple_mul_simple_cancel_right]
      simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
    · rw [cs.length_typeBFourElemV]
      decide

/-- The simple right descent set of `(cs.typeBFourElemU)⁻¹ * cs.typeBFourElemV` is `{0, 3}`. -/
theorem rightDescents_inv_typeBFourElemU_mul_typeBFourElemV :
    cs.rightDescents ((cs.typeBFourElemU)⁻¹ * cs.typeBFourElemV) = {0, 3} := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Set.mem_insert_iff, Set.mem_singleton_iff, true_or, iff_true]
    refine mem_rightDescents_of_mul_eq_wordProd cs [1, 2, 3] ?_ ?_
    · calc
        (cs.typeBFourElemU)⁻¹ * cs.typeBFourElemV * cs.simple 0
          = cs.simple 1 * (cs.simple 0 * cs.simple 2) * cs.simple 3 * cs.simple 0 := by
            rw [cs.typeBFourElemU_inv_mul_typeBFourElemV]
            group
        _ = cs.simple 1 * (cs.simple 2 * cs.simple 0) * cs.simple 3 * cs.simple 0 := by
            rw [simple_zero_comm_two cs]
        _ = cs.simple 1 * cs.simple 2 * (cs.simple 0 * cs.simple 3) * cs.simple 0 := by group
        _ = cs.simple 1 * cs.simple 2 * (cs.simple 3 * cs.simple 0) * cs.simple 0 := by
            rw [simple_zero_comm_three cs]
        _ = cs.simple 1 * cs.simple 2 * cs.simple 3 := by simp [mul_assoc]
        _ = cs.wordProd [1, 2, 3] := by
            simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
    · rw [cs.length_inv_typeBFourElemU_mul_typeBFourElemV]
      decide
  · have h1 : (1 : Fin 4) ∉ ({0, 3} : Set (Fin 4)) := by decide
    simp only [Fin.mk_one, h1, iff_false]
    rw [cs.typeBFourElemU_inv_mul_typeBFourElemV, ← wordProd_one_zero_two_three cs]
    exact notMem_rightDescents_wordProd_of_evalWord cs [1, 0, 2, 3] 1 (by decide)
  · have h2 : (2 : Fin 4) ∉ ({0, 3} : Set (Fin 4)) := by decide
    simp only [Fin.reduceFinMk, h2, iff_false]
    rw [cs.typeBFourElemU_inv_mul_typeBFourElemV, ← wordProd_one_zero_two_three cs]
    exact notMem_rightDescents_wordProd_of_evalWord cs [1, 0, 2, 3] 2 (by decide)
  · have h3 : (3 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := by decide
    simp only [Fin.reduceFinMk, h3, iff_true]
    refine mem_rightDescents_of_mul_eq_wordProd cs [1, 0, 2] ?_ ?_
    · rw [cs.typeBFourElemU_inv_mul_typeBFourElemV, cs.simple_mul_simple_cancel_right]
      simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
    · rw [cs.length_inv_typeBFourElemU_mul_typeBFourElemV]
      decide

/-- The left reflection inversion set of `cs.typeBFourElemU = s₂ s₃ s₂` is
`{s₂, s₃, s₂ s₃ s₂}`. -/
theorem leftInversions_typeBFourElemU :
    cs.leftInversions cs.typeBFourElemU =
      {cs.simple 2, cs.simple 3, cs.simple 2 * cs.simple 3 * cs.simple 2} := by
  have hred : cs.IsReduced [2, 3, 2] :=
    length_wordProd_eq_of_evalWord cs [2, 3, 2] (by decide)
  rw [← wordProd_two_three_two cs, cs.leftInversions_eq_setOf_mem_leftInvSeq hred]
  have hthird :
      cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 3 * cs.simple 2 = cs.simple 3 := by
    calc
      cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 3 * cs.simple 2
        = cs.simple 2 * (cs.simple 3 * cs.simple 2 * cs.simple 3) * cs.simple 2 := by group
      _ = cs.simple 2 * (cs.simple 2 * cs.simple 3 * cs.simple 2) * cs.simple 2 := by
          rw [← braid_two_three cs]
      _ = cs.simple 3 := by simp [mul_assoc]
  ext t
  simp only [leftInvSeq, MulAut.conj_apply, List.map_cons, List.map_nil, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false, cs.inv_simple, ← mul_assoc, hthird,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- The maximal parabolic projection `P^{(3)}(v) = v^{S \ {3}}` of `cs.typeBFourElemV` equals
`s₁ s₂ s₃`. -/
theorem maxParabolicProj_three_typeBFourElemV :
    cs.maxParabolicProj 3 cs.typeBFourElemV = cs.simple 1 * cs.simple 2 * cs.simple 3 := by
  have hw : cs.wordProd [1, 2, 3] = cs.simple 1 * cs.simple 2 * cs.simple 3 := by
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
  have hmin : cs.IsMinimalCosetRep ({(3 : Fin 4)}ᶜ : Set (Fin 4))
      (cs.simple 1 * cs.simple 2 * cs.simple 3) := by
    rw [← hw, cs.isMinimalCosetRep_iff_subset_compl_rightDescents]
    intro i hi
    rw [Set.mem_compl_iff]
    fin_cases i
    · exact notMem_rightDescents_wordProd_of_evalWord cs [1, 2, 3] 0 (by decide)
    · exact notMem_rightDescents_wordProd_of_evalWord cs [1, 2, 3] 1 (by decide)
    · exact notMem_rightDescents_wordProd_of_evalWord cs [1, 2, 3] 2 (by decide)
    · exact absurd rfl hi
  have hmem : cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0 ∈
      cs.parabolic ({(3 : Fin 4)}ᶜ : Set (Fin 4)) := by
    have hp : cs.wordProd [2, 1, 2, 0] =
        cs.simple 2 * cs.simple 1 * cs.simple 2 * cs.simple 0 := by
      simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
    rw [← hp]
    refine cs.wordProd_mem_parabolic fun i hi ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> decide
  rw [cs.maxParabolicProj_def, typeBFourElemV_factor_three cs]
  exact cs.minimalCosetRep_mul_of_isMinimalCosetRep hmin hmem

/-- The left reflection inversion set of `cs.maxParabolicProj 3 cs.typeBFourElemV` is
`{s₁, s₁ s₂ s₁, s₁ s₂ s₃ s₂ s₁}`. -/
theorem leftInversions_maxParabolicProj_three_typeBFourElemV :
    cs.leftInversions (cs.maxParabolicProj 3 cs.typeBFourElemV) =
      {cs.simple 1, cs.simple 1 * cs.simple 2 * cs.simple 1,
        cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1} := by
  have hw : cs.wordProd [1, 2, 3] = cs.simple 1 * cs.simple 2 * cs.simple 3 := by
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
  have hred : cs.IsReduced [1, 2, 3] :=
    length_wordProd_eq_of_evalWord cs [1, 2, 3] (by decide)
  rw [cs.maxParabolicProj_three_typeBFourElemV, ← hw,
    cs.leftInversions_eq_setOf_mem_leftInvSeq hred, hw]
  ext t
  simp only [leftInvSeq, MulAut.conj_apply, List.map_cons, List.map_nil, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false, cs.inv_simple, Set.mem_insert_iff,
    Set.mem_singleton_iff, ← mul_assoc]

/-- The maximal parabolic projection `P^{(0)}(v) = v^{S \ {0}}` of `cs.typeBFourElemV` equals
`s₃ s₂ s₁ s₀`. -/
theorem maxParabolicProj_zero_typeBFourElemV :
    cs.maxParabolicProj 0 cs.typeBFourElemV =
      cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0 := by
  have hw : cs.wordProd [3, 2, 1, 0] =
      cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0 := by
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
  have hmin : cs.IsMinimalCosetRep ({(0 : Fin 4)}ᶜ : Set (Fin 4))
      (cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0) := by
    rw [← hw, cs.isMinimalCosetRep_iff_subset_compl_rightDescents]
    intro i hi
    rw [Set.mem_compl_iff]
    fin_cases i
    · exact absurd rfl hi
    · exact notMem_rightDescents_wordProd_of_evalWord cs [3, 2, 1, 0] 1 (by decide)
    · exact notMem_rightDescents_wordProd_of_evalWord cs [3, 2, 1, 0] 2 (by decide)
    · exact notMem_rightDescents_wordProd_of_evalWord cs [3, 2, 1, 0] 3 (by decide)
  have hmem : cs.typeBFourElemU ∈ cs.parabolic ({(0 : Fin 4)}ᶜ : Set (Fin 4)) := by
    rw [← wordProd_two_three_two cs]
    refine cs.wordProd_mem_parabolic fun i hi ↦ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> decide
  rw [cs.maxParabolicProj_def, typeBFourElemV_factor_zero cs]
  exact cs.minimalCosetRep_mul_of_isMinimalCosetRep hmin hmem

/-- The left reflection inversion set of `cs.maxParabolicProj 0 cs.typeBFourElemV` is
`{s₃, s₂ s₃ s₂, s₁ s₂ s₃ s₂ s₁, s₃ s₂ s₁ s₀ s₁ s₂ s₃}`. -/
theorem leftInversions_maxParabolicProj_zero_typeBFourElemV :
    cs.leftInversions (cs.maxParabolicProj 0 cs.typeBFourElemV) =
      {cs.simple 3, cs.simple 2 * cs.simple 3 * cs.simple 2,
        cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1,
        cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 2 *
          cs.simple 3} := by
  have hw : cs.wordProd [3, 2, 1, 0] =
      cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0 := by
    simp only [cs.wordProd_cons, cs.wordProd_nil, mul_one, ← mul_assoc]
  have hred : cs.IsReduced [3, 2, 1, 0] :=
    length_wordProd_eq_of_evalWord cs [3, 2, 1, 0] (by decide)
  rw [cs.maxParabolicProj_zero_typeBFourElemV, ← hw,
    cs.leftInversions_eq_setOf_mem_leftInvSeq hred, hw]
  ext t
  simp only [leftInvSeq, MulAut.conj_apply, List.map_cons, List.map_nil, Set.mem_ofPred_eq,
    List.mem_cons, List.not_mem_nil, or_false, cs.inv_simple, ← mul_assoc, ← braid_two_three cs,
    conj_three_two_one cs, Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma conj_proj_zero_simple_two :
    let w₀ := cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0
    w₀ * cs.simple 2 * w₀⁻¹ = cs.simple 1 := by
  intro w₀
  calc
    w₀ * cs.simple 2 * w₀⁻¹
      = cs.simple 3 * cs.simple 2 * cs.simple 1 * (cs.simple 0 * cs.simple 2) * cs.simple 0 *
          cs.simple 1 * cs.simple 2 * cs.simple 3 := by
        simp [w₀, mul_assoc]
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * (cs.simple 2 * cs.simple 0) * cs.simple 0 *
          cs.simple 1 * cs.simple 2 * cs.simple 3 := by
        rw [simple_zero_comm_two cs]
    _ = cs.simple 3 * cs.simple 2 * (cs.simple 1 * cs.simple 2 * cs.simple 1) * cs.simple 2 *
          cs.simple 3 := by
        simp [mul_assoc]
    _ = cs.simple 3 * cs.simple 2 * (cs.simple 2 * cs.simple 1 * cs.simple 2) * cs.simple 2 *
          cs.simple 3 := by
        rw [braid_one_two cs]
    _ = (cs.simple 3 * cs.simple 1) * cs.simple 3 := by simp [mul_assoc]
    _ = (cs.simple 1 * cs.simple 3) * cs.simple 3 := by rw [← simple_one_comm_three cs]
    _ = cs.simple 1 := by simp [mul_assoc]

private lemma conj_proj_zero_simple_three :
    let w₀ := cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0
    w₀ * cs.simple 3 * w₀⁻¹ = cs.simple 2 := by
  intro w₀
  calc
    w₀ * cs.simple 3 * w₀⁻¹
      = cs.simple 3 * cs.simple 2 * cs.simple 1 * (cs.simple 0 * cs.simple 3) * cs.simple 0 *
          cs.simple 1 * cs.simple 2 * cs.simple 3 := by
        simp [w₀, mul_assoc]
    _ = cs.simple 3 * cs.simple 2 * cs.simple 1 * (cs.simple 3 * cs.simple 0) * cs.simple 0 *
          cs.simple 1 * cs.simple 2 * cs.simple 3 := by
        rw [simple_zero_comm_three cs]
    _ = cs.simple 3 * cs.simple 2 * (cs.simple 1 * cs.simple 3) * cs.simple 1 * cs.simple 2 *
          cs.simple 3 := by
        simp [mul_assoc]
    _ = cs.simple 3 * cs.simple 2 * (cs.simple 3 * cs.simple 1) * cs.simple 1 * cs.simple 2 *
          cs.simple 3 := by
        rw [simple_one_comm_three cs]
    _ = (cs.simple 3 * cs.simple 2 * cs.simple 3) * cs.simple 2 * cs.simple 3 := by
        simp [mul_assoc]
    _ = (cs.simple 2 * cs.simple 3 * cs.simple 2) * cs.simple 2 * cs.simple 3 := by
        rw [← braid_two_three cs]
    _ = cs.simple 2 := by simp [mul_assoc]

private lemma conj_proj_zero_typeBFourElemU :
    let w₀ := cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0
    w₀ * (cs.simple 2 * cs.simple 3 * cs.simple 2) * w₀⁻¹ =
      cs.simple 1 * cs.simple 2 * cs.simple 1 := by
  intro w₀
  have hmul : w₀ * (cs.simple 2 * cs.simple 3 * cs.simple 2) * w₀⁻¹ =
      (w₀ * cs.simple 2 * w₀⁻¹) * (w₀ * cs.simple 3 * w₀⁻¹) * (w₀ * cs.simple 2 * w₀⁻¹) := by
    group
  rw [hmul, conj_proj_zero_simple_two cs, conj_proj_zero_simple_three cs]

/-- The left reflection inversion set of `cs.typeBFourElemV = s₂ s₃ s₂ s₁ s₀ s₂ s₃` is
`{s₁, s₂, s₃, s₁ s₂ s₁, s₂ s₃ s₂, s₁ s₂ s₃ s₂ s₁, s₃ s₂ s₁ s₀ s₁ s₂ s₃}`. -/
theorem leftInversions_typeBFourElemV :
    cs.leftInversions cs.typeBFourElemV =
      {cs.simple 1, cs.simple 2, cs.simple 3,
        cs.simple 1 * cs.simple 2 * cs.simple 1,
        cs.simple 2 * cs.simple 3 * cs.simple 2,
        cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1,
        cs.simple 3 * cs.simple 2 * cs.simple 1 * cs.simple 0 * cs.simple 1 * cs.simple 2 *
          cs.simple 3} := by
  have hle : cs.RightWeakLE (cs.maxParabolicProj 0 cs.typeBFourElemV) cs.typeBFourElemV :=
    cs.maxParabolicProj_rightWeakLE 0 cs.typeBFourElemV
  have hquot :
      (cs.maxParabolicProj 0 cs.typeBFourElemV)⁻¹ * cs.typeBFourElemV = cs.typeBFourElemU := by
    rw [cs.maxParabolicProj_zero_typeBFourElemV, typeBFourElemV_factor_zero cs,
      inv_mul_cancel_left]
  rw [cs.leftInversions_eq_union_of_rightWeakLE hle, hquot,
    cs.leftInversions_maxParabolicProj_zero_typeBFourElemV, cs.leftInversions_typeBFourElemU,
    cs.maxParabolicProj_zero_typeBFourElemV]
  simp only [Set.image_insert_eq, Set.image_singleton, conj_proj_zero_simple_two cs,
    conj_proj_zero_simple_three cs, conj_proj_zero_typeBFourElemU cs]
  ext t
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Explicit verification of the parabolic left-inversion union identity on `cs.typeBFourElemU` and
`cs.typeBFourElemV`: `T_L(v) = T_L(u) ∪ T_L(P^{(3)}(v)) ∪ T_L(P^{(0)}(v))`. -/
theorem leftInversions_typeBFourElemV_eq_union :
    cs.leftInversions cs.typeBFourElemV =
      cs.leftInversions cs.typeBFourElemU ∪
        cs.leftInversions (cs.maxParabolicProj 3 cs.typeBFourElemV) ∪
        cs.leftInversions (cs.maxParabolicProj 0 cs.typeBFourElemV) := by
  rw [cs.leftInversions_typeBFourElemV, cs.leftInversions_typeBFourElemU,
    cs.leftInversions_maxParabolicProj_three_typeBFourElemV,
    cs.leftInversions_maxParabolicProj_zero_typeBFourElemV]
  ext t
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

end TypeBFourIdentities

/-! ### Intended-domain non-vacuity witness on `CoxeterMatrix.typeBFour.Group` -/

section NonVacuity

/-- Concrete non-vacuity witness on the canonical type `B₄` Coxeter system
`CoxeterMatrix.typeBFour.toCoxeterSystem`, certifying jointly that `u = s₂ s₃ s₂` and
`v = s₂ s₃ s₂ s₁ s₀ s₂ s₃` satisfy `1 ≠ u`, `u ≠ v`, `u ≤_R v`, `|D_R(u⁻¹ * v)| = 2`,
`|D_R(v)| = 3`, `|T_L(v)| = 7`, and that the maximal-quotient left-inversion sets
`T_L(P^{(3)}(v))` and `T_L(P^{(0)}(v))` have nonempty overlap. -/
theorem exists_typeBFour_nonvacuity_witness :
    let cs := CoxeterMatrix.typeBFour.toCoxeterSystem
    ∃ u v : CoxeterMatrix.typeBFour.Group,
      1 ≠ u ∧
      u ≠ v ∧
      cs.RightWeakLE u v ∧
      (cs.rightDescents (u⁻¹ * v)).ncard = 2 ∧
      (cs.rightDescents v).ncard = 3 ∧
      (cs.leftInversions v).ncard = 7 ∧
      (cs.leftInversions (cs.maxParabolicProj 3 v) ∩
        cs.leftInversions (cs.maxParabolicProj 0 v)).Nonempty := by
  let cs := CoxeterMatrix.typeBFour.toCoxeterSystem
  refine ⟨cs.typeBFourElemU, cs.typeBFourElemV, ?_, ?_,
    cs.rightWeakLE_typeBFourElemU_typeBFourElemV, ?_, ?_, ?_, ?_⟩
  · intro h1
    have hlen := congrArg cs.length h1
    rw [cs.length_one, cs.length_typeBFourElemU] at hlen
    omega
  · intro huv
    have hlen := congrArg cs.length huv
    rw [cs.length_typeBFourElemU, cs.length_typeBFourElemV] at hlen
    omega
  · rw [cs.rightDescents_inv_typeBFourElemU_mul_typeBFourElemV]
    exact Set.ncard_pair (by decide)
  · rw [cs.rightDescents_typeBFourElemV,
      Set.ncard_insert_of_notMem (by decide : (0 : Fin 4) ∉ ({2, 3} : Set (Fin 4))),
      Set.ncard_pair (by decide)]
  · rw [cs.ncard_leftInversions, cs.length_typeBFourElemV]
  · refine ⟨cs.simple 1 * cs.simple 2 * cs.simple 3 * cs.simple 2 * cs.simple 1, ?_⟩
    rw [Set.mem_inter_iff, cs.leftInversions_maxParabolicProj_three_typeBFourElemV,
      cs.leftInversions_maxParabolicProj_zero_typeBFourElemV]
    simp

end NonVacuity

end CoxeterSystem
