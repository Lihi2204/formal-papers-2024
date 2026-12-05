module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.BooleanBent4

import PaperLib.FieldTheory.Finite.SubfieldLattice

/-!
# Vectorial `c`-Bent₄ Functions, Modified Planar Functions, and Vectorial Bent-Bent₄

This module formalizes the core definitions, unitary transform, twisted group structure, four-way
characterization (Proposition 2.2), specializations, and Maiorana–McFarland
vectorial bent-bent₄ construction from Section 2 (lines 258–338) of Anbar, Kudin, Meidl, Pasalic,
and Polujan (`arXiv:2402.05677v1`). The twisted-group additive isomorphisms, Section 1
modified-derivative characterizations, Erratum 1 counterexample,
`GaloisField 2 6 → GaloisField 2 3` non-vacuity witness, modified-planar vs. vectorial-bent
contrast, and Section 2 comparison properties live in
`Papers.arxiv_2402_05677.VectorialBent4Comparison`.

## Main declarations

* `IsModifiedPlanar`, `isModifiedPlanar_def`, `isModifiedPlanar_iff`: modified planar functions
  `F : E → E` whose modified directional derivatives `x ↦ F(x + a) + F(x) + a x` are bijective
  for every nonzero `a : E`.
* `IsUnivariateVectorialBent4`, `isUnivariateVectorialBent4_def`,
  `isUnivariateVectorialBent4_iff`, `vectorialBent4Transform`, `vectorialBent4Transform_def`,
  `vectorialBent4Transform_eq_sum`: univariate vectorial `c`-bent₄ functions `F : E → K` and the
  unitary transform `𝒱_F(c, u)`.
* `TwistedGraphGroup`, `twistedGraphSubgroup`, `twistedGraphFinset`: the twisted group
  `(E × K, ★)` with `(x₁, y₁) ★ (x₂, y₂) = (x₁ + x₂, y₁ + y₂ + Tr_{E/K}(x₁ x₂))`, the forbidden
  subgroup `{0} × K`, and the graph `𝒢_F`.
* `isUnivariateVectorialBent4_tfae`: four-way equivalence between balancedness
  of `F(x + a) + F(x) + Tr_{E/K}(a x)`, flatness `|𝒱_F(c, u)| = 2^{[E : 𝔽₂]/2}`, `𝒢_F` being a
  relative difference set in `(E × K, ★)`, and every nonzero component `Tr_{K/𝔽₂}(c^2 F(x))`
  being univariate `c`-bent₄.
* `isModifiedPlanar_iff_isUnivariateVectorialBent4`,
  `isUnivariateVectorialBent4_iff_isUnivariateBent4_one`: specializations `K = E` and `K = 𝔽₂`
  (Remark 2.4).
* `IsUnivariateVectorialBent`, `isUnivariateVectorialBent_def`, `isUnivariateVectorialBent_iff`,
  `IsVectorialBentBent4`, `isVectorialBentBent4_def`, `isVectorialBentBent4_iff`,
  `maioranaMcFarlandBentBent4_isBentBent4`: univariate vectorial bent and vectorial bent-bent₄
  predicates and the Maiorana–McFarland vectorial bent-bent₄ theorem.

## Source correspondence

* Section 2, `\label{nuwires}` (lines 258–338): `IsModifiedPlanar`,
  `IsUnivariateVectorialBent4`, `vectorialBent4Transform`, `TwistedGraphGroup`,
  `twistedGraphSubgroup`, `twistedGraphFinset`, `isUnivariateVectorialBent4_tfae`,
  `isModifiedPlanar_iff_isUnivariateVectorialBent4`,
  `isUnivariateVectorialBent4_iff_isUnivariateBent4_one`, `IsUnivariateVectorialBent`,
  `IsVectorialBentBent4`, `maioranaMcFarlandBentBent4_isBentBent4`.
* See `Papers.arxiv_2402_05677.VectorialBent4Comparison` for `twistedGraphGroupAddEquiv`
  (Section 1 line 195 and Proposition 2.2(iii) line 301),
  `isMultivariateBent4_iff_isBalanced_deriv` and `isUnivariateBent4_iff_isBalanced_deriv`
  (Section 1 lines 177–186), `exists_isUnivariateBent4_not_isBalanced_linear_c_deriv`
  (Erratum 1), `exists_isVectorialBentBent4_galoisField_six_three`, and
  `IsUnivariateVectorialNegabent` (Section 2 lines 340–360).

## Formalization Notes

None in this module; the Section 1 line 182 (and line 193) unsquared-`c` erratum and its
counterexample are documented and proved in
`Papers.arxiv_2402_05677.VectorialBent4Comparison`.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset

private lemma zmod2_eq_zero_or_one_vb4 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma neg_one_pow_zmod2_add_vb4 (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one_vb4 a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one_vb4 b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

/-- A function `F : E → E` on a field is *modified planar* if `x ↦ F (x + a) + F x + a * x` is a
bijection of `E` for every nonzero `a : E`. -/
def IsModifiedPlanar {E : Type*} [Field E] (F : E → E) : Prop :=
  ∀ a : E, a ≠ 0 → Function.Bijective (fun x : E ↦ F (x + a) + F x + a * x)

theorem isModifiedPlanar_def {E : Type*} [Field E] (F : E → E) :
    IsModifiedPlanar F =
      ∀ a : E, a ≠ 0 → Function.Bijective (fun x : E ↦ F (x + a) + F x + a * x) := by
  rfl

@[simp, grind =]
theorem isModifiedPlanar_iff {E : Type*} [Field E] {F : E → E} :
    IsModifiedPlanar F ↔
      ∀ a : E, a ≠ 0 → Function.Bijective (fun x : E ↦ F (x + a) + F x + a * x) := Iff.rfl

/-- A function `F : E → K` between fields is *univariate vectorial bent₄* if
`x ↦ F (x + a) + F x + Algebra.trace K E (a * x)` is balanced for every nonzero `a : E`. -/
def IsUnivariateVectorialBent4 {K E : Type*} [Field K] [Field E] [Algebra K E]
    (F : E → K) : Prop :=
  ∀ a : E, a ≠ 0 → IsBalanced (fun x : E ↦ F (x + a) + F x + Algebra.trace K E (a * x))

theorem isUnivariateVectorialBent4_def {K E : Type*} [Field K] [Field E] [Algebra K E]
    (F : E → K) :
    IsUnivariateVectorialBent4 F =
      ∀ a : E, a ≠ 0 → IsBalanced (fun x : E ↦ F (x + a) + F x + Algebra.trace K E (a * x)) := by
  rfl

@[simp, grind =]
theorem isUnivariateVectorialBent4_iff {K E : Type*} [Field K] [Field E] [Algebra K E]
    {F : E → K} :
    IsUnivariateVectorialBent4 F ↔
      ∀ a : E, a ≠ 0 → IsBalanced (fun x : E ↦ F (x + a) + F x + Algebra.trace K E (a * x)) :=
  Iff.rfl

/-- Unitary transform for a function `F : E → K` over finite characteristic-`2` fields:
`𝒱_F(c, u) = ∑_{x ∈ E} (-1)^{Tr_{K/𝔽₂}(c^2 F(x)) + Tr_{E/𝔽₂}(u x) + σ_E(c, x)} I^{Tr_{E/𝔽₂}(c x)}`.
-/
noncomputable def vectorialBent4Transform {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E]
    (F : E → K) (c : K) (u : E) : ℂ :=
  let _ := Fintype.ofFinite E
  ∑ x : E,
    (-1 : ℂ) ^
        (Algebra.trace (ZMod 2) K (c ^ 2 * F x) +
          Algebra.trace (ZMod 2) E (u * x) +
          sigmaBool (algebraMap K E c) x).val *
      Complex.I ^ (Algebra.trace (ZMod 2) E (algebraMap K E c * x)).val

theorem vectorialBent4Transform_def {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E]
    (F : E → K) (c : K) (u : E) :
    vectorialBent4Transform F c u =
      let _ := Fintype.ofFinite E
      ∑ x : E,
        (-1 : ℂ) ^
            (Algebra.trace (ZMod 2) K (c ^ 2 * F x) +
              Algebra.trace (ZMod 2) E (u * x) +
              sigmaBool (algebraMap K E c) x).val *
          Complex.I ^ (Algebra.trace (ZMod 2) E (algebraMap K E c * x)).val := by
  rfl

theorem vectorialBent4Transform_eq_sum {K E : Type*} [Field K] [Field E] [Fintype E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E]
    (F : E → K) (c : K) (u : E) :
    vectorialBent4Transform F c u =
      ∑ x : E,
        (-1 : ℂ) ^
            (Algebra.trace (ZMod 2) K (c ^ 2 * F x) +
              Algebra.trace (ZMod 2) E (u * x) +
              sigmaBool (algebraMap K E c) x).val *
          Complex.I ^ (Algebra.trace (ZMod 2) E (algebraMap K E c * x)).val := by
  rw [vectorialBent4Transform_def]
  dsimp only
  congr!

/-- Underlying type of the twisted group `(E × K, ★)` with
`(x₁, y₁) ★ (x₂, y₂) = (x₁ + x₂, y₁ + y₂ + Tr_{E/K}(x₁ * x₂))`. -/
@[ext]
structure TwistedGraphGroup (E K : Type*) where
  /-- First coordinate in `E`. -/
  fst : E
  /-- Second coordinate in `K`. -/
  snd : K
  deriving DecidableEq

namespace TwistedGraphGroup

section Basic

variable {K E : Type*} [Field K] [Field E]

instance : Zero (TwistedGraphGroup E K) where
  zero := ⟨0, 0⟩

@[simp]
lemma zero_fst : (0 : TwistedGraphGroup E K).fst = 0 := rfl

@[simp]
lemma zero_snd : (0 : TwistedGraphGroup E K).snd = 0 := rfl

instance [Finite E] [Finite K] : Finite (TwistedGraphGroup E K) :=
  Finite.of_equiv (E × K)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ (p.fst, p.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

instance [Fintype E] [Fintype K] : Fintype (TwistedGraphGroup E K) :=
  Fintype.ofEquiv (E × K)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun p ↦ (p.fst, p.snd)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

end Basic

section Algebra

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

noncomputable instance : Add (TwistedGraphGroup E K) where
  add p q := ⟨p.fst + q.fst, p.snd + q.snd + Algebra.trace K E (p.fst * q.fst)⟩

@[simp]
lemma add_fst (p q : TwistedGraphGroup E K) : (p + q).fst = p.fst + q.fst := rfl

@[simp]
lemma add_snd (p q : TwistedGraphGroup E K) :
    (p + q).snd = p.snd + q.snd + Algebra.trace K E (p.fst * q.fst) := rfl

noncomputable instance : Neg (TwistedGraphGroup E K) where
  neg p := ⟨p.fst, p.snd + Algebra.trace K E (p.fst * p.fst)⟩

@[simp]
lemma neg_fst (p : TwistedGraphGroup E K) : (-p).fst = p.fst := rfl

@[simp]
lemma neg_snd (p : TwistedGraphGroup E K) :
    (-p).snd = p.snd + Algebra.trace K E (p.fst * p.fst) := rfl

noncomputable instance : Sub (TwistedGraphGroup E K) where
  sub p q := p + -q

noncomputable instance [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] :
    AddCommGroup (TwistedGraphGroup E K) where
  add_assoc p q r := by
    ext
    · exact add_assoc _ _ _
    · simp only [add_snd, add_fst]
      have htr : Algebra.trace K E ((p.fst + q.fst) * r.fst) +
          Algebra.trace K E (p.fst * q.fst) =
          Algebra.trace K E (p.fst * (q.fst + r.fst)) +
          Algebra.trace K E (q.fst * r.fst) := by
        rw [← map_add, ← map_add]
        congr 1; ring
      linear_combination htr
  zero_add p := by
    ext <;> simp
  add_zero p := by
    ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel p := by
    have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
    have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
    ext
    · exact CharTwo.add_self_eq_zero p.fst
    · simp only [add_snd, neg_snd, neg_fst, zero_snd]
      have h1 : p.snd + p.snd = 0 := CharTwo.add_self_eq_zero p.snd
      have h2 : Algebra.trace K E (p.fst * p.fst) + Algebra.trace K E (p.fst * p.fst) = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination h1 + h2
  add_comm p q := by
    ext
    · exact add_comm _ _
    · simp only [add_snd]
      rw [add_comm p.snd q.snd, mul_comm p.fst q.fst]

lemma sub_eq_coords (p q : TwistedGraphGroup E K) :
    p - q = ⟨p.fst + q.fst,
      p.snd + q.snd + Algebra.trace K E (q.fst * q.fst) +
        Algebra.trace K E (p.fst * q.fst)⟩ := by
  change p + -q = _
  ext
  · rfl
  · simp only [add_snd, neg_snd, neg_fst]
    ring

end Algebra

end TwistedGraphGroup

/-- The forbidden subgroup `{0} × K` inside `TwistedGraphGroup E K`. -/
def twistedGraphSubgroup (E K : Type*) [Field K] [Field E] [Algebra (ZMod 2) K]
    [Algebra (ZMod 2) E] [Algebra K E] : AddSubgroup (TwistedGraphGroup E K) where
  carrier := {p | p.fst = 0}
  zero_mem' := rfl
  add_mem' ha hb := by
    change _ + _ = (0 : E)
    rw [ha, hb, add_zero]
  neg_mem' ha := ha

private def twistedGraphEmb {K E : Type*} (F : E → K) : E ↪ TwistedGraphGroup E K where
  toFun x := ⟨x, F x⟩
  inj' _ _ h := (TwistedGraphGroup.mk.inj h).1

@[simp]
private lemma twistedGraphEmb_apply {K E : Type*} (F : E → K) (x : E) :
    twistedGraphEmb F x = ⟨x, F x⟩ := rfl

/-- The graph `𝒢_F = {(x, F(x)) : x ∈ E}` as a `Finset` in `TwistedGraphGroup E K`. -/
noncomputable def twistedGraphFinset {K E : Type*} [Finite E]
    (F : E → K) : Finset (TwistedGraphGroup E K) :=
  let _ := Fintype.ofFinite E
  Finset.univ.map (twistedGraphEmb F)

private lemma card_twistedGraphFinset {K E : Type*} [Finite E]
    (F : E → K) :
    #(twistedGraphFinset F) = Nat.card E := by
  let _ := Fintype.ofFinite E
  rw [twistedGraphFinset, Finset.card_map, Finset.card_univ, Nat.card_eq_fintype_card]

private lemma card_twistedGraphGroup {K E : Type*} :
    Nat.card (TwistedGraphGroup E K) = Nat.card E * Nat.card K := by
  rw [← Nat.card_prod]
  exact Nat.card_congr
    { toFun := fun p ↦ (p.fst, p.snd)
      invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }

private lemma card_twistedGraphSubgroup {K E : Type*} [Field K] [Field E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] :
    Nat.card (twistedGraphSubgroup E K) = Nat.card K := by
  exact Nat.card_congr
    { toFun := fun p ↦ p.1.snd
      invFun := fun y ↦ ⟨⟨0, y⟩, rfl⟩
      left_inv := fun ⟨⟨x, y⟩, hx⟩ ↦ by
        ext
        · exact hx.symm
        · rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def twistedGraphChar_hom {K E : Type*} [Field K] [Field E] [Finite E]
    [Finite K] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E]
    [IsScalarTower (ZMod 2) K E] (c : K) (u : E) :
    AddChar (TwistedGraphGroup E K) ℂ where
  toFun p :=
    (-1 : ℂ) ^
        (Algebra.trace (ZMod 2) K (c ^ 2 * p.snd) +
          Algebra.trace (ZMod 2) E (u * p.fst) +
          sigmaBool (algebraMap K E c) p.fst).val *
      Complex.I ^ (Algebra.trace (ZMod 2) E (algebraMap K E c * p.fst)).val
  map_zero_eq_one' := by
    simp
  map_add_eq_mul' p q := by
    have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
    have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
    rw [TwistedGraphGroup.add_fst, TwistedGraphGroup.add_snd]
    set γ : E := algebraMap K E c
    have hsig := sigmaBool_add γ p.fst q.fst
    have htr_tower :
        Algebra.trace (ZMod 2) K (c ^ 2 * Algebra.trace K E (p.fst * q.fst)) =
          Algebra.trace (ZMod 2) E (γ ^ 2 * p.fst * q.fst) := by
      have hsmul : c ^ 2 * Algebra.trace K E (p.fst * q.fst) =
          Algebra.trace K E (algebraMap K E (c ^ 2) * (p.fst * q.fst)) := by
        rw [← smul_eq_mul, ← LinearMap.map_smul, Algebra.smul_def]
      rw [hsmul, Algebra.trace_trace, map_pow, mul_assoc]
    have hI :
        Complex.I ^ (Algebra.trace (ZMod 2) E (γ * (p.fst + q.fst))).val =
          Complex.I ^ (Algebra.trace (ZMod 2) E (γ * p.fst)).val *
            Complex.I ^ (Algebra.trace (ZMod 2) E (γ * q.fst)).val *
            (-1 : ℂ) ^
              (Algebra.trace (ZMod 2) E (γ * p.fst) *
                Algebra.trace (ZMod 2) E (γ * q.fst)).val := by
      rw [mul_add, map_add]
      generalize Algebra.trace (ZMod 2) E (γ * p.fst) = t₁
      generalize Algebra.trace (ZMod 2) E (γ * q.fst) = t₂
      rcases zmod2_eq_zero_or_one_vb4 t₁ with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one_vb4 t₂ with rfl | rfl <;>
        simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]
    rw [hI]
    set P₁ : ZMod 2 := Algebra.trace (ZMod 2) K (c ^ 2 * p.snd) +
      Algebra.trace (ZMod 2) E (u * p.fst) + sigmaBool γ p.fst
    set P₂ : ZMod 2 := Algebra.trace (ZMod 2) K (c ^ 2 * q.snd) +
      Algebra.trace (ZMod 2) E (u * q.fst) + sigmaBool γ q.fst
    set T : ZMod 2 := Algebra.trace (ZMod 2) E (γ * p.fst) * Algebra.trace (ZMod 2) E (γ * q.fst)
    have hphase :
        Algebra.trace (ZMod 2) K (c ^ 2 * (p.snd + q.snd + Algebra.trace K E (p.fst * q.fst))) +
          Algebra.trace (ZMod 2) E (u * (p.fst + q.fst)) +
          sigmaBool γ (p.fst + q.fst) = P₁ + (P₂ + T) := by
      rw [mul_add, mul_add, map_add, map_add, mul_add, map_add, htr_tower, hsig]
      dsimp only [P₁, P₂, T]
      have hcancel : Algebra.trace (ZMod 2) E (γ ^ 2 * p.fst * q.fst) +
          Algebra.trace (ZMod 2) E (γ ^ 2 * p.fst * q.fst) = 0 :=
        CharTwo.add_self_eq_zero _
      linear_combination hcancel
    have hT2 : (-1 : ℂ) ^ T.val * (-1 : ℂ) ^ T.val = 1 := by
      rw [← neg_one_pow_zmod2_add_vb4, CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero]
    have hP : (-1 : ℂ) ^ (P₁ + (P₂ + T)).val =
        (-1 : ℂ) ^ P₁.val * ((-1 : ℂ) ^ P₂.val * (-1 : ℂ) ^ T.val) := by
      rw [neg_one_pow_zmod2_add_vb4 P₁ (P₂ + T), neg_one_pow_zmod2_add_vb4 P₂ T]
    rw [hphase, hP]
    change (-1 : ℂ) ^ P₁.val * ((-1 : ℂ) ^ P₂.val * (-1 : ℂ) ^ T.val) *
          (Complex.I ^ (Algebra.trace (ZMod 2) E (γ * p.fst)).val *
            Complex.I ^ (Algebra.trace (ZMod 2) E (γ * q.fst)).val * (-1 : ℂ) ^ T.val) =
        ((-1 : ℂ) ^ P₁.val * Complex.I ^ (Algebra.trace (ZMod 2) E (γ * p.fst)).val) *
          ((-1 : ℂ) ^ P₂.val * Complex.I ^ (Algebra.trace (ZMod 2) E (γ * q.fst)).val)
    calc (-1 : ℂ) ^ P₁.val * ((-1 : ℂ) ^ P₂.val * (-1 : ℂ) ^ T.val) *
          (Complex.I ^ (Algebra.trace (ZMod 2) E (γ * p.fst)).val *
            Complex.I ^ (Algebra.trace (ZMod 2) E (γ * q.fst)).val * (-1 : ℂ) ^ T.val)
        = ((-1 : ℂ) ^ P₁.val * Complex.I ^ (Algebra.trace (ZMod 2) E (γ * p.fst)).val) *
            ((-1 : ℂ) ^ P₂.val * Complex.I ^ (Algebra.trace (ZMod 2) E (γ * q.fst)).val) *
            ((-1 : ℂ) ^ T.val * (-1 : ℂ) ^ T.val) := by ring
      _ = ((-1 : ℂ) ^ P₁.val * Complex.I ^ (Algebra.trace (ZMod 2) E (γ * p.fst)).val) *
            ((-1 : ℂ) ^ P₂.val * Complex.I ^ (Algebra.trace (ZMod 2) E (γ * q.fst)).val) := by
          rw [hT2, mul_one]

private lemma twistedGraphChar_trivial_iff {K E : Type*} [Field K] [Field E] [Finite E]
    [Finite K] [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E]
    [IsScalarTower (ZMod 2) K E] (c : K) (u : E) :
    (∀ g ∈ twistedGraphSubgroup E K, twistedGraphChar_hom c u g = 1) ↔ c = 0 := by
  refine ⟨fun hall ↦ ?_, fun hc g hg ↦ ?_⟩
  · by_contra hc
    obtain ⟨y₀, hy₀⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := K) 1
    let y : K := y₀ * (c ^ 2)⁻¹
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    have htr : Algebra.trace (ZMod 2) K (c ^ 2 * y) = 1 := by
      dsimp only [y]
      rw [mul_comm y₀, ← mul_assoc, mul_inv_cancel₀ hc2, one_mul, hy₀]
    have hg := hall ⟨0, y⟩ rfl
    change (-1 : ℂ) ^
        (Algebra.trace (ZMod 2) K (c ^ 2 * y) +
          Algebra.trace (ZMod 2) E (u * 0) + sigmaBool (algebraMap K E c) 0).val *
      Complex.I ^ (Algebra.trace (ZMod 2) E (algebraMap K E c * 0)).val = 1 at hg
    simp only [htr, mul_zero, map_zero, add_zero, sigmaBool_zero_right, ZMod.val_one,
      ZMod.val_zero, pow_one, pow_zero, mul_one] at hg
    norm_num at hg
  · subst hc
    have hgfst : g.fst = 0 := hg
    simp [twistedGraphChar_hom, hgfst]

private lemma twistedGraphChar_surjective {K E : Type*} [Field K] [Field E] [Finite E] [Finite K]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] [IsScalarTower (ZMod 2) K E]
    (χ : AddChar (TwistedGraphGroup E K) ℂ) :
    ∃ (c : K) (u : E), twistedGraphChar_hom c u = χ := by
  classical
  let _ := Fintype.ofFinite E
  let _ := Fintype.ofFinite K
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  let ψ : AddChar K ℂ :=
    { toFun := fun y ↦ χ ⟨0, y⟩
      map_zero_eq_one' := χ.map_zero_eq_one
      map_add_eq_mul' := fun y₁ y₂ ↦ by
        have hadd : (⟨0, y₁ + y₂⟩ : TwistedGraphGroup E K) = ⟨0, y₁⟩ + ⟨0, y₂⟩ := by
          ext <;> simp
        rw [hadd, χ.map_add_eq_mul] }
  have hψ_sq : ∀ y : K, ψ y ^ 2 = 1 := fun y ↦ by
    rw [sq, ← ψ.map_add_eq_mul, CharTwo.add_self_eq_zero, ψ.map_zero_eq_one]
  let α : K → ZMod 2 := fun y ↦ if ψ y = 1 then 0 else 1
  have hψ_val : ∀ y : K, ψ y = (-1 : ℂ) ^ (α y).val := fun y ↦ by
    rcases sq_eq_one_iff.mp (hψ_sq y) with h1 | hm1
    · simp [α, h1, ZMod.val_zero]
    · dsimp only [α]; rw [hm1]; norm_num [ZMod.val_one]
  have hα_add : ∀ y₁ y₂ : K, α (y₁ + y₂) = α y₁ + α y₂ := fun y₁ y₂ ↦ by
    have hmul : (-1 : ℂ) ^ (α (y₁ + y₂)).val = (-1 : ℂ) ^ (α y₁ + α y₂).val := by
      rw [neg_one_pow_zmod2_add_vb4, ← hψ_val, ← hψ_val, ← hψ_val, ψ.map_add_eq_mul]
    rcases zmod2_eq_zero_or_one_vb4 (α (y₁ + y₂)) with h0 | h1 <;>
      rcases zmod2_eq_zero_or_one_vb4 (α y₁ + α y₂) with g0 | g1
    · exact h0.trans g0.symm
    · rw [h0, g1, ZMod.val_zero, ZMod.val_one] at hmul; norm_num at hmul
    · rw [h1, g0, ZMod.val_one, ZMod.val_zero] at hmul; norm_num at hmul
    · exact h1.trans g1.symm
  let αLin : K →ₗ[ZMod 2] ZMod 2 :=
    { toFun := α
      map_add' := hα_add
      map_smul' := fun r y ↦ by
        rcases zmod2_eq_zero_or_one_vb4 r with rfl | rfl
        · simp [α, ψ.map_zero_eq_one]
        · simp }
  let bK : Module.Basis _ (ZMod 2) K := Module.finBasis (ZMod 2) K
  let bK' : Module.Basis _ (ZMod 2) K :=
    (Algebra.traceForm (ZMod 2) K).dualBasis (_root_.traceForm_nondegenerate (ZMod 2) K) bK
  let c₂ : K := ∑ i, αLin (bK i) • bK' i
  have hc₂ : ∀ y : K, Algebra.trace (ZMod 2) K (c₂ * y) = α y := by
    have hlin : Algebra.traceForm (ZMod 2) K c₂ = αLin := by
      refine bK.ext fun j ↦ ?_
      dsimp only [c₂]
      rw [map_sum, LinearMap.sum_apply]
      have hpair : ∀ i, (Algebra.traceForm (ZMod 2) K (αLin (bK i) • bK' i)) (bK j) =
          if i = j then αLin (bK j) else 0 := fun i ↦ by
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.BilinForm.apply_dualBasis_left (_root_.traceForm_nondegenerate (ZMod 2) K)
            bK i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hpair]
      simp
    intro y
    exact LinearMap.congr_fun hlin y
  have hfrob : Function.Bijective (frobenius K 2) :=
    (frobenius_inj K 2).bijective_of_finite
  obtain ⟨c, hc⟩ := hfrob.2 c₂
  have hc_sq : c ^ 2 = c₂ := hc
  let φ : AddChar (TwistedGraphGroup E K) ℂ := χ * (twistedGraphChar_hom c 0)⁻¹
  have hφ_snd : ∀ y : K, φ ⟨0, y⟩ = 1 := fun y ↦ by
    have hneg0 : -(⟨0, y⟩ : TwistedGraphGroup E K) = ⟨0, y⟩ := by ext <;> simp
    change χ ⟨0, y⟩ * twistedGraphChar_hom c 0 (-(⟨0, y⟩ : TwistedGraphGroup E K)) = 1
    rw [hneg0]
    change ψ y * ((-1 : ℂ) ^
        (Algebra.trace (ZMod 2) K (c ^ 2 * y) +
          Algebra.trace (ZMod 2) E (0 * 0) +
          sigmaBool (algebraMap K E c) 0).val *
      Complex.I ^ (Algebra.trace (ZMod 2) E (algebraMap K E c * 0)).val) = 1
    simp only [mul_zero, map_zero, add_zero, sigmaBool_zero_right, ZMod.val_zero, pow_zero, mul_one]
    rw [hc_sq, hc₂ y, hψ_val, ← neg_one_pow_zmod2_add_vb4, CharTwo.add_self_eq_zero,
      ZMod.val_zero, pow_zero]
  have hφ_fst : ∀ x : E, φ ⟨x, 0⟩ ^ 2 = 1 := fun x ↦ by
    have hadd : (⟨x, 0⟩ : TwistedGraphGroup E K) + ⟨x, 0⟩ = ⟨0, Algebra.trace K E (x * x)⟩ := by
      ext <;> simp [CharTwo.add_self_eq_zero]
    rw [sq, ← φ.map_add_eq_mul, hadd, hφ_snd]
  let β : E → ZMod 2 := fun x ↦ if φ ⟨x, 0⟩ = 1 then 0 else 1
  have hφ_val : ∀ x : E, φ ⟨x, 0⟩ = (-1 : ℂ) ^ (β x).val := fun x ↦ by
    rcases sq_eq_one_iff.mp (hφ_fst x) with h1 | hm1
    · simp [β, h1, ZMod.val_zero]
    · dsimp only [β]; rw [hm1]; norm_num [ZMod.val_one]
  have hβ_add : ∀ x₁ x₂ : E, β (x₁ + x₂) = β x₁ + β x₂ := fun x₁ x₂ ↦ by
    have hsplit : (⟨x₁ + x₂, 0⟩ : TwistedGraphGroup E K) =
        ⟨x₁, 0⟩ + ⟨x₂, 0⟩ + ⟨0, Algebra.trace K E (x₁ * x₂)⟩ := by
      ext <;> simp [CharTwo.add_self_eq_zero]
    have hmul : (-1 : ℂ) ^ (β (x₁ + x₂)).val = (-1 : ℂ) ^ (β x₁ + β x₂).val := by
      rw [neg_one_pow_zmod2_add_vb4, ← hφ_val, ← hφ_val, ← hφ_val, hsplit,
        φ.map_add_eq_mul, φ.map_add_eq_mul, hφ_snd, mul_one]
    rcases zmod2_eq_zero_or_one_vb4 (β (x₁ + x₂)) with h0 | h1 <;>
      rcases zmod2_eq_zero_or_one_vb4 (β x₁ + β x₂) with g0 | g1
    · exact h0.trans g0.symm
    · rw [h0, g1, ZMod.val_zero, ZMod.val_one] at hmul; norm_num at hmul
    · rw [h1, g0, ZMod.val_one, ZMod.val_zero] at hmul; norm_num at hmul
    · exact h1.trans g1.symm
  let βLin : E →ₗ[ZMod 2] ZMod 2 :=
    { toFun := β
      map_add' := hβ_add
      map_smul' := fun r x ↦ by
        rcases zmod2_eq_zero_or_one_vb4 r with rfl | rfl
        · simp [β, hφ_snd 0]
        · simp }
  let bE : Module.Basis _ (ZMod 2) E := Module.finBasis (ZMod 2) E
  let bE' : Module.Basis _ (ZMod 2) E :=
    (Algebra.traceForm (ZMod 2) E).dualBasis (_root_.traceForm_nondegenerate (ZMod 2) E) bE
  let u : E := ∑ i, βLin (bE i) • bE' i
  have hu : ∀ x : E, Algebra.trace (ZMod 2) E (u * x) = β x := by
    have hlin : Algebra.traceForm (ZMod 2) E u = βLin := by
      refine bE.ext fun j ↦ ?_
      dsimp only [u]
      rw [map_sum, LinearMap.sum_apply]
      have hpair : ∀ i, (Algebra.traceForm (ZMod 2) E (βLin (bE i) • bE' i)) (bE j) =
          if i = j then βLin (bE j) else 0 := fun i ↦ by
        rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.BilinForm.apply_dualBasis_left (_root_.traceForm_nondegenerate (ZMod 2) E)
            bE i j]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Ne.symm hij]
      simp_rw [hpair]
      simp
    intro x
    exact LinearMap.congr_fun hlin x
  refine ⟨c, u, ?_⟩
  ext p
  have hp_split : p = ⟨p.fst, 0⟩ + ⟨0, p.snd⟩ := by
    ext <;> simp
  have hχ_eq : χ = φ * twistedGraphChar_hom c 0 := by
    simp [φ, mul_assoc]
  have hχp : χ p = φ ⟨p.fst, 0⟩ * twistedGraphChar_hom c 0 p := by
    have h1 : χ p = φ p * twistedGraphChar_hom c 0 p := by
      rw [hχ_eq, mul_apply]
    have hφp : φ p = φ ⟨p.fst, 0⟩ := by
      conv_lhs => rw [hp_split]
      rw [φ.map_add_eq_mul, hφ_snd, mul_one]
    rw [h1, hφp]
  rw [hχp, hφ_val, ← hu p.fst]
  simp only [twistedGraphChar_hom, AddChar.coe_mk, zero_mul, map_zero, add_zero]
  rw [← mul_assoc, ← neg_one_pow_zmod2_add_vb4]
  congr 2
  abel_nf

private lemma norm_eq_two_rpow_half_iff_sq_vec (n : ℕ) (z : ℂ) :
    ‖z‖ = (2 : ℝ) ^ ((n : ℝ) / 2) ↔ ‖z‖ ^ 2 = (2 : ℝ) ^ n := by
  have hsq2 : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (2 : ℝ) n]
    congr 1; ring
  constructor
  · intro h
    rw [h, hsq2]
  · intro h
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    have hsq : ‖z‖ ^ 2 = ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := by rw [h, hsq2]
    nlinarith [norm_nonneg z]

private lemma addDiffCount_twistedGraphFinset_eq {K E : Type*} [Field K] [Field E] [Fintype E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E]
    [DecidableEq (TwistedGraphGroup E K)] [DecidableEq K]
    (F : E → K) (d : TwistedGraphGroup E K) :
    (twistedGraphFinset F).addDiffCount (twistedGraphFinset F) d =
      #(Finset.univ.filter fun x : E ↦
        F (x + d.fst) + F x + Algebra.trace K E (d.fst * x) = d.snd) := by
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have hmap : twistedGraphFinset F = Finset.univ.map (twistedGraphEmb F) := by
    rw [twistedGraphFinset]
    congr!
  rw [Finset.addDiffCount_def, hmap]
  refine Finset.card_bij (fun p _ ↦ p.2.fst) ?_ ?_ ?_
  · rintro ⟨p₁, p₂⟩ hp
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_map] at hp
    rcases hp.1.1 with ⟨x₁, -, rfl⟩
    rcases hp.1.2 with ⟨x₂, -, rfl⟩
    have hsub : (⟨x₁, F x₁⟩ : TwistedGraphGroup E K) - ⟨x₂, F x₂⟩ = d := by
      simpa [sub_eq_add_neg] using hp.2
    rw [TwistedGraphGroup.sub_eq_coords] at hsub
    have hfst : x₁ + x₂ = d.fst := (TwistedGraphGroup.mk.inj hsub).1
    have hsnd : F x₁ + F x₂ + Algebra.trace K E (x₂ * x₂) +
        Algebra.trace K E (x₁ * x₂) = d.snd := (TwistedGraphGroup.mk.inj hsub).2
    have hx₁ : x₁ = x₂ + d.fst := by
      rw [← hfst, add_comm x₁ x₂, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [hx₁] at hsnd
    have htr : Algebra.trace K E (x₂ * x₂) + Algebra.trace K E ((x₂ + d.fst) * x₂) =
        Algebra.trace K E (d.fst * x₂) := by
      rw [← map_add, add_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [add_assoc (F (x₂ + d.fst) + F x₂), htr] at hsnd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsnd⟩
  · rintro ⟨p₁, p₂⟩ hp₁ ⟨q₁, q₂⟩ hp₂ hxeq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_map] at hp₁ hp₂
    rcases hp₁.1.1 with ⟨x₁, -, rfl⟩
    rcases hp₁.1.2 with ⟨x₂, -, rfl⟩
    rcases hp₂.1.1 with ⟨u₁, -, rfl⟩
    rcases hp₂.1.2 with ⟨u₂, -, rfl⟩
    change x₂ = u₂ at hxeq
    subst hxeq
    have h1 : x₁ + x₂ = d.fst := congrArg TwistedGraphGroup.fst hp₁.2
    have h2 : u₁ + x₂ = d.fst := congrArg TwistedGraphGroup.fst hp₂.2
    have hx₁ : x₁ = u₁ := by
      calc x₁ = (x₁ + x₂) + x₂ := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
        _ = (u₁ + x₂) + x₂ := by rw [h1, h2]
        _ = u₁ := by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    subst hx₁
    rfl
  · intro x hx
    rw [Finset.mem_filter] at hx
    refine ⟨(⟨x + d.fst, F (x + d.fst)⟩, ⟨x, F x⟩), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_map.mpr ⟨x + d.fst, Finset.mem_univ _, rfl⟩,
        Finset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩, ?_⟩, rfl⟩
    rw [← sub_eq_add_neg, TwistedGraphGroup.sub_eq_coords]
    ext
    · change x + d.fst + x = d.fst
      rw [add_comm x d.fst, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · change F (x + d.fst) + F x + Algebra.trace K E (x * x) +
          Algebra.trace K E ((x + d.fst) * x) = d.snd
      have htr : Algebra.trace K E (x * x) + Algebra.trace K E ((x + d.fst) * x) =
          Algebra.trace K E (d.fst * x) := by
        rw [← map_add, add_mul, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [add_assoc (F (x + d.fst) + F x), htr, hx.2]

/-- For `F : E → K` between finite fields of characteristic `2`, the following four conditions are
equivalent:
1. `F` is a univariate vectorial bent₄ function (`F(x + a) + F(x) + Tr_{E/K}(a x)` is balanced for
   all nonzero `a : E`).
2. `|𝒱_F(c, u)| = 2^{[E : 𝔽₂]/2}` for all `u : E` and nonzero `c : K`.
3. The graph `𝒢_F` is a relative difference set in `(E × K, ★)` relative to `{0} × K`.
4. For every nonzero `c : K`, the component `x ↦ Tr_{K/𝔽₂}(c^2 F(x))` is univariate `c`-bent₄. -/
theorem isUnivariateVectorialBent4_tfae {K E : Type*} [Field K] [Field E] [Fintype E] [Fintype K]
    [DecidableEq E] [DecidableEq K]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] [IsScalarTower (ZMod 2) K E]
    (F : E → K) :
    List.TFAE
      [IsUnivariateVectorialBent4 F,
       ∀ (u : E) (c : K), c ≠ 0 →
         ‖vectorialBent4Transform F c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2),
       (twistedGraphFinset F).IsRelativeDifferenceSet
         (Nat.card E) (Nat.card K) (Nat.card E) (Nat.card E / Nat.card K)
         (twistedGraphSubgroup E K),
       ∀ c : K, c ≠ 0 →
         IsUnivariateBent4 (algebraMap K E c)
           (fun x ↦ Algebra.trace (ZMod 2) K (c ^ 2 * F x))] := by
  classical
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have h24 :
      (∀ (u : E) (c : K), c ≠ 0 →
        ‖vectorialBent4Transform F c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2)) ↔
      (∀ c : K, c ≠ 0 →
        IsUnivariateBent4 (algebraMap K E c)
          (fun x ↦ Algebra.trace (ZMod 2) K (c ^ 2 * F x))) := by
    refine ⟨fun h c hc u ↦ ?_, fun h u c hc ↦ ?_⟩
    · have heq : univariateNegaTransform (algebraMap K E c)
          (fun x ↦ Algebra.trace (ZMod 2) K (c ^ 2 * F x)) u =
          vectorialBent4Transform F c u := by
        rw [univariateNegaTransform_eq_sum, vectorialBent4Transform_eq_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 2
        rw [add_assoc (Algebra.trace (ZMod 2) K (c ^ 2 * F x)),
          add_comm (sigmaBool (algebraMap K E c) x), ← add_assoc]
      rw [heq]
      exact h u c hc
    · have heq : vectorialBent4Transform F c u =
          univariateNegaTransform (algebraMap K E c)
            (fun x ↦ Algebra.trace (ZMod 2) K (c ^ 2 * F x)) u := by
        rw [univariateNegaTransform_eq_sum, vectorialBent4Transform_eq_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 2
        rw [add_assoc (Algebra.trace (ZMod 2) K (c ^ 2 * F x)),
          add_comm (Algebra.trace (ZMod 2) E (u * x)), ← add_assoc]
      rw [heq]
      exact h c hc u
  have h23 :
      (∀ (u : E) (c : K), c ≠ 0 →
        ‖vectorialBent4Transform F c u‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2)) ↔
      (twistedGraphFinset F).IsRelativeDifferenceSet
        (Nat.card E) (Nat.card K) (Nat.card E) (Nat.card E / Nat.card K)
        (twistedGraphSubgroup E K) := by
    have hdvd : Nat.card K ∣ Nat.card E := by
      have hcardE : Nat.card E = (Nat.card K) ^ (Module.finrank K E) := by
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := K)]
      rw [hcardE]
      exact dvd_pow_self _ (Nat.ne_of_gt Module.finrank_pos)
    have hmul_div : (Nat.card E / Nat.card K) * Nat.card K = Nat.card E :=
      Nat.div_mul_cancel hdvd
    have hG_card : Fintype.card (TwistedGraphGroup E K) = Nat.card E * Nat.card K := by
      rw [← Nat.card_eq_fintype_card]
      exact card_twistedGraphGroup
    rw [isRelativeDifferenceSet_iff_norm_sq_addChar hG_card card_twistedGraphSubgroup
      (card_twistedGraphFinset F)]
    have hsum_char : ∀ (c : K) (u : E),
        (∑ p ∈ twistedGraphFinset F, twistedGraphChar_hom c u p) =
          vectorialBent4Transform F c u := fun c u ↦ by
      rw [twistedGraphFinset, vectorialBent4Transform_def]
      dsimp only
      rw [Finset.sum_map]
      congr!
    have hcardE2 : (Nat.card E : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) E := by
      rw [Nat.card_eq_fintype_card, card_eq_two_pow_finrank]
      push_cast; rfl
    have hsub0 : (Nat.card E : ℝ) - ((Nat.card E / Nat.card K : ℕ) : ℝ) * (Nat.card K : ℝ) = 0 := by
      have hcast : ((Nat.card E / Nat.card K : ℕ) : ℝ) * (Nat.card K : ℝ) = (Nat.card E : ℝ) := by
        exact_mod_cast hmul_div
      linarith
    refine ⟨fun h χ ↦ ?_, fun h u c hc ↦ ?_⟩
    · obtain ⟨c, u, rfl⟩ := twistedGraphChar_surjective χ
      rw [hsum_char]
      simp only [twistedGraphChar_trivial_iff]
      by_cases hc : c = 0
      · subst hc
        have hv0 : vectorialBent4Transform F (0 : K) u =
            ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val := by
          rw [vectorialBent4Transform_eq_sum]
          simp
        rw [hv0]
        by_cases hu : u = 0
        · subst hu
          have h1 : twistedGraphChar_hom (0 : K) (0 : E) = 1 := by
            ext p; simp [twistedGraphChar_hom]
          simp [h1, sq]
        · have hne1 : twistedGraphChar_hom (0 : K) u ≠ 1 := by
            intro h1
            obtain ⟨a, ha⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := E) 1
            have hp := DFunLike.congr_fun h1 ⟨a * u⁻¹, 0⟩
            simp [twistedGraphChar_hom, mul_left_comm u a u⁻¹, mul_inv_cancel₀ hu, ha,
              ZMod.val_one] at hp
            norm_num at hp
          simp only [hne1, ↓reduceIte, hsub0]
          obtain ⟨a, ha⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := E) 1
          let x₁ : E := a * u⁻¹
          have hx₁ : Algebra.trace (ZMod 2) E (u * x₁) = 1 := by
            dsimp only [x₁]; rw [mul_left_comm, mul_inv_cancel₀ hu, mul_one, ha]
          set S : ℂ := ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val
          have hneg : S = -S := by
            calc S = ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * (x + x₁))).val :=
                  (Equiv.sum_comp (Equiv.addRight x₁) _).symm
              _ = ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * x)).val * (-1 : ℂ) := by
                  refine Finset.sum_congr rfl fun x _ ↦ ?_
                  rw [mul_add, map_add, neg_one_pow_zmod2_add_vb4, hx₁, ZMod.val_one, pow_one]
              _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
          have hS0 : S = 0 :=
            (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * S = 0)).resolve_left
              two_ne_zero
          simp [S, hS0]
      · have hne1 : twistedGraphChar_hom c u ≠ 1 := by
          intro h1
          have htriv : ∀ g ∈ twistedGraphSubgroup E K, twistedGraphChar_hom c u g = 1 :=
            fun g _ ↦ by rw [h1, one_apply]
          exact hc ((twistedGraphChar_trivial_iff c u).mp htriv)
        simp only [hne1, hc, ↓reduceIte]
        rw [hcardE2, ← norm_eq_two_rpow_half_iff_sq_vec]
        exact h u c hc
    · have hχ := h (twistedGraphChar_hom c u)
      have hne1 : twistedGraphChar_hom c u ≠ 1 := by
        intro h1
        have htriv : ∀ g ∈ twistedGraphSubgroup E K, twistedGraphChar_hom c u g = 1 :=
          fun g _ ↦ by rw [h1, one_apply]
        exact hc ((twistedGraphChar_trivial_iff c u).mp htriv)
      rw [hsum_char] at hχ
      simp only [twistedGraphChar_trivial_iff, hne1, hc, ↓reduceIte] at hχ
      rw [norm_eq_two_rpow_half_iff_sq_vec, ← hcardE2]
      exact hχ
  have h13 :
      IsUnivariateVectorialBent4 F ↔
      (twistedGraphFinset F).IsRelativeDifferenceSet
        (Nat.card E) (Nat.card K) (Nat.card E) (Nat.card E / Nat.card K)
        (twistedGraphSubgroup E K) := by
    rw [Finset.isRelativeDifferenceSet_iff, isUnivariateVectorialBent4_iff]
    refine ⟨fun h ↦ ⟨by rw [← Nat.card_eq_fintype_card]; exact card_twistedGraphGroup,
        card_twistedGraphSubgroup, card_twistedGraphFinset F,
        fun d hd0 ↦ ⟨fun hdN ↦ ?_, fun hdN ↦ ?_⟩⟩,
      fun ⟨_, _, _, hdiff⟩ a ha ↦ ?_⟩
    · have hdfst : d.fst = 0 := hdN
      have hdsnd : d.snd ≠ 0 := fun hsnd ↦ hd0 (by ext <;> assumption)
      rw [addDiffCount_twistedGraphFinset_eq]
      simp [hdfst, CharTwo.add_self_eq_zero, hdsnd.symm]
    · rw [addDiffCount_twistedGraphFinset_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact (h d.fst hdN).card_filter_eq_div d.snd
    · rw [isBalanced_iff_card_filter_mul]
      intro y
      let d : TwistedGraphGroup E K := ⟨a, y⟩
      have hd0 : d ≠ 0 := fun h0 ↦ ha (congrArg TwistedGraphGroup.fst h0)
      have hdN : d ∉ twistedGraphSubgroup E K := ha
      have hcnt := (hdiff d hd0).2 hdN
      rw [addDiffCount_twistedGraphFinset_eq] at hcnt
      change #(Finset.univ.filter fun x : E ↦
        F (x + a) + F x + Algebra.trace K E (a * x) = y) = Nat.card E / Nat.card K at hcnt
      have hdvd : Nat.card K ∣ Nat.card E := by
        have hcardE : Nat.card E = (Nat.card K) ^ (Module.finrank K E) := by
          rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
            Module.card_eq_pow_finrank (K := K)]
        rw [hcardE]
        exact dvd_pow_self _ (Nat.ne_of_gt Module.finrank_pos)
      rw [hcnt, ← Nat.card_eq_fintype_card (α := K), ← Nat.card_eq_fintype_card (α := E)]
      exact Nat.div_mul_cancel hdvd
  tfae_have 1 ↔ 3 := h13
  tfae_have 2 ↔ 3 := h23
  tfae_have 2 ↔ 4 := h24
  tfae_finish

/-- Modified planar functions `E → E` on a finite field are precisely the univariate vectorial
bent₄ functions from `E` to `E`. -/
theorem isModifiedPlanar_iff_isUnivariateVectorialBent4 {E : Type*} [Field E] [Finite E]
    (F : E → E) :
    IsModifiedPlanar F ↔ IsUnivariateVectorialBent4 (K := E) (E := E) F := by
  refine ⟨fun h a ha ↦ ?_, fun h a ha ↦ ?_⟩
  · simpa [Algebra.trace_self_apply] using isBalanced_of_bijective (h a ha)
  · simpa [Algebra.trace_self_apply] using
      (isBalanced_iff_bijective (f := fun x : E ↦ F (x + a) + F x + Algebra.trace E E (a * x))
        rfl).mp (h a ha)

/-- A Boolean function `f : E → ZMod 2` on a finite field of characteristic `2` is univariate
vectorial bent₄ (with target `𝔽₂`) if and only if it is univariate `1`-bent₄ (negabent). -/
theorem isUnivariateVectorialBent4_iff_isUnivariateBent4_one
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] (f : E → ZMod 2) :
    IsUnivariateVectorialBent4 (K := ZMod 2) f ↔ IsUnivariateBent4 (1 : E) f := by
  classical
  let _ := Fintype.ofFinite E
  have h14 : IsUnivariateVectorialBent4 (K := ZMod 2) f ↔
      ∀ c : ZMod 2, c ≠ 0 →
        IsUnivariateBent4 (algebraMap (ZMod 2) E c)
          (fun x ↦ Algebra.trace (ZMod 2) (ZMod 2) (c ^ 2 * f x)) :=
    (isUnivariateVectorialBent4_tfae (K := ZMod 2) (E := E) f).out 1 4
  rw [h14]
  refine ⟨fun h ↦ ?_, fun h c hc ↦ ?_⟩
  · simpa using h 1 one_ne_zero
  · have hc1 : c = 1 := by
      rcases zmod2_eq_zero_or_one_vb4 c with rfl | rfl
      · exact absurd rfl hc
      · rfl
    subst hc1
    simpa using h

/-- A function `F : E → K` is *univariate vectorial bent* if every nonzero component
`x ↦ Tr_{K/𝔽₂}(c * F(x))` is univariate bent. -/
def IsUnivariateVectorialBent {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] (F : E → K) : Prop :=
  ∀ c : K, c ≠ 0 → IsUnivariateBent (fun x ↦ Algebra.trace (ZMod 2) K (c * F x))

theorem isUnivariateVectorialBent_def {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] (F : E → K) :
    IsUnivariateVectorialBent F =
      ∀ c : K, c ≠ 0 → IsUnivariateBent (fun x ↦ Algebra.trace (ZMod 2) K (c * F x)) := by
  rfl

@[simp, grind =]
theorem isUnivariateVectorialBent_iff {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] {F : E → K} :
    IsUnivariateVectorialBent F ↔
      ∀ c : K, c ≠ 0 → IsUnivariateBent (fun x ↦ Algebra.trace (ZMod 2) K (c * F x)) := Iff.rfl

/-- A function `F : E → K` is *vectorial bent-bent₄* if it is simultaneously univariate vectorial
bent and univariate vectorial bent₄. -/
def IsVectorialBentBent4 {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] (F : E → K) : Prop :=
  IsUnivariateVectorialBent F ∧ IsUnivariateVectorialBent4 F

theorem isVectorialBentBent4_def {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] (F : E → K) :
    IsVectorialBentBent4 F = (IsUnivariateVectorialBent F ∧ IsUnivariateVectorialBent4 F) := by
  rfl

@[simp, grind =]
theorem isVectorialBentBent4_iff {K E : Type*} [Field K] [Field E] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] {F : E → K} :
    IsVectorialBentBent4 F ↔ IsUnivariateVectorialBent F ∧ IsUnivariateVectorialBent4 F := Iff.rfl

private lemma maioranaMcFarland_isUnivariateVectorialBent
    {K E : Type*} [Field K] [Field E] [Finite K] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] [IsScalarTower (ZMod 2) K E]
    (γ : E) (htraceγ : Algebra.trace K E γ = 1)
    (hbasis : ∀ z : E, ∃! p : K × K, algebraMap K E p.1 + algebraMap K E p.2 * γ = z)
    (π : K → K) (hπ₁ : Function.Bijective π) (g : K → K) :
    let F : E → K := fun z ↦
      let p := Classical.choose (hbasis z).exists
      p.1 * π p.2 + g p.2
    IsUnivariateVectorialBent F := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite E
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  intro F
  have hF_spec : ∀ x y : K, F (algebraMap K E x + algebraMap K E y * γ) = x * π y + g y := by
    intro x y
    dsimp only [F]
    have huniq :
        Classical.choose (hbasis (algebraMap K E x + algebraMap K E y * γ)).exists = (x, y) :=
      (hbasis (algebraMap K E x + algebraMap K E y * γ)).unique
        (Classical.choose_spec (hbasis (algebraMap K E x + algebraMap K E y * γ)).exists) rfl
    rw [huniq]
  let eKE : (K × K) ≃ E :=
    { toFun := fun p ↦ algebraMap K E p.1 + algebraMap K E p.2 * γ
      invFun := fun z ↦ Classical.choose (hbasis z).exists
      left_inv := fun p ↦ ((hbasis (algebraMap K E p.1 + algebraMap K E p.2 * γ)).unique
        (Classical.choose_spec (hbasis (algebraMap K E p.1 + algebraMap K E p.2 * γ)).exists) rfl)
      right_inv := fun z ↦ (Classical.choose_spec (hbasis z).exists) }
  have hfinrank : Module.finrank K E = 2 := by
    have hcardE : Fintype.card E = Fintype.card K * Fintype.card K := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr eKE.symm
    rw [Module.card_eq_pow_finrank (K := K)] at hcardE
    have hpow : (Fintype.card K) ^ (Module.finrank K E) = (Fintype.card K) ^ 2 := by
      simpa [sq] using hcardE
    exact Nat.pow_right_injective Fintype.one_lt_card hpow
  have htrace1 : Algebra.trace K E 1 = 0 := by
    have h1 := Algebra.trace_algebraMap (S := E) (1 : K)
    rw [map_one, hfinrank, two_smul, CharTwo.add_self_eq_zero] at h1
    exact h1
  let t₂ : K := Algebra.trace K E (γ * γ)
  have htrace_prod : ∀ x₁ y₁ x₂ y₂ : K,
      Algebra.trace K E (eKE (x₁, y₁) * eKE (x₂, y₂)) = x₁ * y₂ + y₁ * x₂ + y₁ * y₂ * t₂ := by
    intro x₁ y₁ x₂ y₂
    change Algebra.trace K E
      ((algebraMap K E x₁ + algebraMap K E y₁ * γ) *
        (algebraMap K E x₂ + algebraMap K E y₂ * γ)) = x₁ * y₂ + y₁ * x₂ + y₁ * y₂ * t₂
    have hexp :
        (algebraMap K E x₁ + algebraMap K E y₁ * γ) *
          (algebraMap K E x₂ + algebraMap K E y₂ * γ) =
        (x₁ * x₂) • (1 : E) + (x₁ * y₂ + y₁ * x₂) • γ + (y₁ * y₂) • (γ * γ) := by
      simp only [Algebra.smul_def, map_mul, map_add]
      ring
    rw [hexp, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, htrace1, htraceγ]
    ring
  intro c hc w
  rcases hw_sym : eKE.symm w with ⟨w₁, w₂⟩
  have hw : eKE (w₁, w₂) = w := by rw [← hw_sym]; exact eKE.apply_symm_apply w
  rw [← hw, univariateWalsh_eq_sum, ← eKE.sum_comp, Fintype.sum_prod_type]
  have hinner : ∀ y : K,
      (∑ x : K,
        (-1 : ℂ) ^
          (Algebra.trace (ZMod 2) K (c * F (eKE (x, y))) +
            Algebra.trace (ZMod 2) E (eKE (w₁, w₂) * eKE (x, y))).val) =
        if c * π y = w₂ then
          (Fintype.card K : ℂ) *
            (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K (c * g y + (w₁ + w₂ * t₂) * y)).val
        else 0 := fun y ↦ by
    have hpt : ∀ x : K,
        (-1 : ℂ) ^
          (Algebra.trace (ZMod 2) K (c * F (eKE (x, y))) +
            Algebra.trace (ZMod 2) E (eKE (w₁, w₂) * eKE (x, y))).val =
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K (c * g y + (w₁ + w₂ * t₂) * y)).val *
            (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K (x * (c * π y + w₂))).val := fun x ↦ by
      rw [← neg_one_pow_zmod2_add_vb4]
      congr 2
      rw [← Algebra.trace_trace (R := ZMod 2) (S := K) (T := E), htrace_prod, hF_spec,
        ← map_add, ← map_add]
      congr 1; ring
    simp_rw [hpt, ← Finset.mul_sum]
    by_cases hy : c * π y = w₂
    · simp only [hy, ↓reduceIte, CharTwo.add_self_eq_zero, mul_zero, map_zero, ZMod.val_zero,
        pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    · simp only [hy, ↓reduceIte]
      have hne : c * π y + w₂ ≠ 0 := fun h0 ↦ hy (CharTwo.add_eq_zero.mp h0)
      obtain ⟨u₀, hu₀⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := K) 1
      let x₁ : K := u₀ * (c * π y + w₂)⁻¹
      have hx₁ : Algebra.trace (ZMod 2) K (x₁ * (c * π y + w₂)) = 1 := by
        dsimp only [x₁]; rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, hu₀]
      set S : ℂ := ∑ x : K, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K (x * (c * π y + w₂))).val
      have hneg : S = -S := by
        calc S = ∑ x : K, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K ((x + x₁) * (c * π y + w₂))).val :=
              (Equiv.sum_comp (Equiv.addRight x₁) _).symm
          _ = ∑ x : K,
                (-1 : ℂ) ^ (Algebra.trace (ZMod 2) K (x * (c * π y + w₂))).val * (-1 : ℂ) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [add_mul, map_add, neg_one_pow_zmod2_add_vb4, hx₁, ZMod.val_one, pow_one]
          _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
      have hS0 : S = 0 :=
        (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * S = 0)).resolve_left two_ne_zero
      rw [hS0, mul_zero]
  rw [Finset.sum_comm]
  simp_rw [hinner]
  let eπ : K ≃ K := (Equiv.ofBijective π hπ₁).trans (Equiv.mulLeft₀ c hc)
  rw [Finset.sum_eq_single (eπ.symm w₂)]
  · have happ : c * π (eπ.symm w₂) = w₂ := eπ.apply_symm_apply w₂
    simp only [happ, ↓reduceIte]
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one, Complex.norm_natCast]
    have hfin : Module.finrank (ZMod 2) E = 2 * Module.finrank (ZMod 2) K := by
      rw [← Module.finrank_mul_finrank (ZMod 2) K E, hfinrank, mul_comm]
    rw [hfin, card_eq_two_pow_finrank]
    push_cast
    have hexp : (2 * (Module.finrank (ZMod 2) K : ℝ)) / 2 =
        (Module.finrank (ZMod 2) K : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  · intro y _ hy
    have hne : c * π y ≠ w₂ := fun h ↦ hy (eπ.injective (h.trans (eπ.apply_symm_apply w₂).symm))
    simp only [hne, ↓reduceIte]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

/-- When `E` is a quadratic extension of `K` generated by `γ` with `γ^2 + γ + 1 = 0`,
`π : K →ₗ[ZMod 2] K` is a linearized complete permutation (`π` and `y ↦ π y + y` are bijective),
and `g : K → K` is arbitrary, the Maiorana–McFarland function `F(x + γ y) = x * π(y) + g(y)` is
vectorial bent-bent₄. -/
theorem maioranaMcFarlandBentBent4_isBentBent4
    {K E : Type*} [Field K] [Field E] [Finite K] [Finite E]
    [Algebra (ZMod 2) K] [Algebra (ZMod 2) E] [Algebra K E] [IsScalarTower (ZMod 2) K E]
    (γ : E) (hγ : γ ^ 2 + γ + 1 = 0)
    (hbasis : ∀ z : E, ∃! p : K × K, algebraMap K E p.1 + algebraMap K E p.2 * γ = z)
    (π : K →ₗ[ZMod 2] K) (hπ₁ : Function.Bijective π)
    (hπ₂ : Function.Bijective (fun y : K ↦ π y + y))
    (g : K → K) :
    let F : E → K := fun z ↦
      let p := Classical.choose (hbasis z).exists
      p.1 * π p.2 + g p.2
    IsVectorialBentBent4 F := by
  classical
  let _ := Fintype.ofFinite K
  let _ := Fintype.ofFinite E
  have : CharP K 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  have : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
  intro F
  have hF_spec : ∀ x y : K, F (algebraMap K E x + algebraMap K E y * γ) = x * π y + g y := by
    intro x y
    dsimp only [F]
    have huniq :
        Classical.choose (hbasis (algebraMap K E x + algebraMap K E y * γ)).exists = (x, y) :=
      (hbasis (algebraMap K E x + algebraMap K E y * γ)).unique
        (Classical.choose_spec (hbasis (algebraMap K E x + algebraMap K E y * γ)).exists) rfl
    rw [huniq]
  let eKE : (K × K) ≃ E :=
    { toFun := fun p ↦ algebraMap K E p.1 + algebraMap K E p.2 * γ
      invFun := fun z ↦ Classical.choose (hbasis z).exists
      left_inv := fun p ↦ ((hbasis (algebraMap K E p.1 + algebraMap K E p.2 * γ)).unique
        (Classical.choose_spec (hbasis (algebraMap K E p.1 + algebraMap K E p.2 * γ)).exists) rfl)
      right_inv := fun z ↦ (Classical.choose_spec (hbasis z).exists) }
  have hfinrank : Module.finrank K E = 2 := by
    have hcardE : Fintype.card E = Fintype.card K * Fintype.card K := by
      rw [← Fintype.card_prod]
      exact Fintype.card_congr eKE.symm
    rw [Module.card_eq_pow_finrank (K := K)] at hcardE
    have hpow : (Fintype.card K) ^ (Module.finrank K E) = (Fintype.card K) ^ 2 := by
      simpa [sq] using hcardE
    exact Nat.pow_right_injective Fintype.one_lt_card hpow
  let v : Fin 2 → E := ![1, γ]
  have hv_lin : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    have hc' : algebraMap K E (c 0) + algebraMap K E (c 1) * γ =
        algebraMap K E 0 + algebraMap K E 0 * γ := by
      simpa [v, Algebra.smul_def] using hc
    have hp : (c 0, c 1) = (0, 0) := (hbasis _).unique hc' rfl
    fin_cases i
    · exact (Prod.mk.inj hp).1
    · exact (Prod.mk.inj hp).2
  let bas : Module.Basis (Fin 2) K E :=
    basisOfLinearIndependentOfCardEqFinrank hv_lin (by simp [hfinrank])
  have hbas0 : bas 0 = 1 := by simp [bas, v]
  have hbas1 : bas 1 = γ := by simp [bas, v]
  have htrace1 : Algebra.trace K E 1 = 0 := by
    have h1 := Algebra.trace_algebraMap (S := E) (1 : K)
    rw [map_one, hfinrank, two_smul, CharTwo.add_self_eq_zero] at h1
    exact h1
  have htraceγ : Algebra.trace K E γ = 1 := by
    rw [Algebra.trace_eq_matrix_trace bas, Matrix.trace, Fin.sum_univ_two]
    have h0 : (Algebra.leftMulMatrix bas γ).diag 0 = 0 := by
      rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hbas0, mul_one, ← hbas1,
        Module.Basis.repr_self]
      simp
    have h1 : (Algebra.leftMulMatrix bas γ).diag 1 = 1 := by
      rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, hbas1]
      have hγsq : γ * γ = bas 0 + bas 1 := by
        rw [hbas0, hbas1]
        exact CharTwo.add_eq_zero.mp (by linear_combination hγ)
      rw [hγsq, map_add, Module.Basis.repr_self, Module.Basis.repr_self]
      simp
    rw [h0, h1, zero_add]
  have htrace_prod : ∀ x₁ y₁ x₂ y₂ : K,
      Algebra.trace K E (eKE (x₁, y₁) * eKE (x₂, y₂)) = x₁ * y₂ + y₁ * x₂ + y₁ * y₂ := by
    intro x₁ y₁ x₂ y₂
    change Algebra.trace K E
      ((algebraMap K E x₁ + algebraMap K E y₁ * γ) *
        (algebraMap K E x₂ + algebraMap K E y₂ * γ)) = x₁ * y₂ + y₁ * x₂ + y₁ * y₂
    have hexp :
        (algebraMap K E x₁ + algebraMap K E y₁ * γ) *
          (algebraMap K E x₂ + algebraMap K E y₂ * γ) =
        (x₁ * x₂) • (1 : E) + (x₁ * y₂ + y₁ * x₂) • γ + (y₁ * y₂) • (γ + 1) := by
      simp only [Algebra.smul_def, map_mul, map_add]
      have hγ2 : γ * γ = γ + 1 := CharTwo.add_eq_zero.mp (by linear_combination hγ)
      calc (algebraMap K E x₁ + algebraMap K E y₁ * γ) *
            (algebraMap K E x₂ + algebraMap K E y₂ * γ)
          = algebraMap K E x₁ * algebraMap K E x₂ +
              (algebraMap K E x₁ * algebraMap K E y₂ +
                algebraMap K E y₁ * algebraMap K E x₂) * γ +
              (algebraMap K E y₁ * algebraMap K E y₂) * (γ * γ) := by ring
        _ = algebraMap K E x₁ * algebraMap K E x₂ * 1 +
              (algebraMap K E x₁ * algebraMap K E y₂ +
                algebraMap K E y₁ * algebraMap K E x₂) * γ +
              (algebraMap K E y₁ * algebraMap K E y₂) * (γ + 1) := by rw [hγ2]; ring
    rw [hexp, map_add, map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, map_add, htrace1, htraceγ]
    ring
  refine ⟨maioranaMcFarland_isUnivariateVectorialBent γ htraceγ hbasis π hπ₁ g, fun a ha ↦ ?_⟩
  rcases ha_sym : eKE.symm a with ⟨a₁, a₂⟩
  have ha_eq : eKE (a₁, a₂) = a := by rw [← ha_sym]; exact eKE.apply_symm_apply a
  rw [isBalanced_iff_card_filter_mul]
  intro y₀
  have hcard_eq : Fintype.card E = Fintype.card K * Fintype.card K := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr eKE.symm
  rw [hcard_eq]
  have hfilter_prod :
      #(Finset.univ.filter fun z : E ↦
          F (z + a) + F z + Algebra.trace K E (a * z) = y₀) =
      #(Finset.univ.filter fun p : K × K ↦
          p.1 * (π a₂ + a₂) +
            (a₁ * π (p.2 + a₂) + g (p.2 + a₂) + g p.2 + (a₁ + a₂) * p.2) = y₀) := by
    refine Finset.card_bij (fun z _ ↦ eKE.symm z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rcases hz_sym : eKE.symm z with ⟨x, y⟩
      have hz_eq : eKE (x, y) = z := by rw [← hz_sym]; exact eKE.apply_symm_apply z
      have hza : z + a = eKE (x + a₁, y + a₂) := by
        rw [← hz_eq, ← ha_eq, show eKE (x, y) + eKE (a₁, a₂) = eKE (x + a₁, y + a₂) from by
          change (algebraMap K E x + algebraMap K E y * γ) +
            (algebraMap K E a₁ + algebraMap K E a₂ * γ) =
            algebraMap K E (x + a₁) + algebraMap K E (y + a₂) * γ
          rw [map_add, map_add]
          ring]
      rw [hza, ← hz_eq, ← ha_eq, hF_spec, hF_spec, htrace_prod] at hz
      have hlin : π (y + a₂) = π y + π a₂ := map_add π y a₂
      rw [hlin] at hz ⊢
      dsimp only at hz ⊢
      linear_combination hz - (x * π y) * (CharP.cast_eq_zero K 2)
    · intro z₁ _ z₂ _ h; exact eKE.symm.injective h
    · intro p hp
      refine ⟨eKE p, ?_, eKE.symm_apply_apply p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      have hza : eKE p + a = eKE (p.1 + a₁, p.2 + a₂) := by
        rw [← ha_eq, show eKE p + eKE (a₁, a₂) = eKE (p.1 + a₁, p.2 + a₂) from by
          change (algebraMap K E p.1 + algebraMap K E p.2 * γ) +
            (algebraMap K E a₁ + algebraMap K E a₂ * γ) =
            algebraMap K E (p.1 + a₁) + algebraMap K E (p.2 + a₂) * γ
          rw [map_add, map_add]
          ring]
      rw [hza, ← ha_eq, hF_spec, hF_spec, htrace_prod]
      have hlin : π (p.2 + a₂) = π p.2 + π a₂ := map_add π p.2 a₂
      rw [hlin] at hp ⊢
      dsimp only
      linear_combination hp + (p.1 * π p.2) * (CharP.cast_eq_zero K 2)
  rw [hfilter_prod]
  by_cases ha₂ : a₂ = 0
  · subst ha₂
    have ha₁ : a₁ ≠ 0 := by
      intro h0; subst h0; apply ha; rw [← ha_eq]; simp [eKE]
    have hπ0 : π 0 = 0 := map_zero π
    simp only [add_zero, hπ0]
    let φ : K → K := fun y ↦ a₁ * (π y + y)
    have hφ_bij : Function.Bijective φ :=
      (mul_right_injective₀ ha₁).bijective_of_finite.comp hπ₂
    have hbalφ : #(Finset.univ.filter fun y : K ↦ φ y = y₀) * Fintype.card K = Fintype.card K :=
      (isBalanced_iff_card_filter_mul (f := φ)).mp (isBalanced_of_bijective hφ_bij) y₀
    have hset :
        (Finset.univ.filter fun p : K × K ↦
          p.1 * 0 + (a₁ * π p.2 + g p.2 + g p.2 + a₁ * p.2) = y₀) =
        (Finset.univ ×ˢ (Finset.univ.filter fun y : K ↦ φ y = y₀)) := by
      refine Finset.ext fun p ↦ ?_
      rcases p with ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, φ,
        mul_zero, zero_add]
      rw [add_assoc (a₁ * π y) (g y) (g y), CharTwo.add_self_eq_zero, add_zero, ← mul_add]
    rw [hset, Finset.card_product, Finset.card_univ, mul_comm (Fintype.card K), hbalφ]
  · have hcoeff_ne : π a₂ + a₂ ≠ 0 := by
      intro h0
      have hπ0 : π 0 + 0 = 0 := by simp [map_zero π]
      exact ha₂ (hπ₂.1 (h0.trans hπ0.symm))
    have hsum_y :
        #(Finset.univ.filter fun p : K × K ↦
          p.1 * (π a₂ + a₂) +
            (a₁ * π (p.2 + a₂) + g (p.2 + a₂) + g p.2 + (a₁ + a₂) * p.2) = y₀) =
        ∑ y : K, #(Finset.univ.filter fun x : K ↦
          x * (π a₂ + a₂) +
            (a₁ * π (y + a₂) + g (y + a₂) + g y + (a₁ + a₂) * y) = y₀) := by
      have hfib :
          (Finset.univ.filter fun p : K × K ↦
            p.1 * (π a₂ + a₂) +
              (a₁ * π (p.2 + a₂) + g (p.2 + a₂) + g p.2 + (a₁ + a₂) * p.2) = y₀) =
          Finset.univ.biUnion fun y : K ↦
            (Finset.univ.filter fun x : K ↦
              x * (π a₂ + a₂) +
                (a₁ * π (y + a₂) + g (y + a₂) + g y + (a₁ + a₂) * y) = y₀).map
              ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩ := by
        refine Finset.ext fun p ↦ ?_
        rcases p with ⟨x, y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_map]
        exact ⟨fun h ↦ ⟨y, x, h, rfl⟩,
          fun ⟨y', x', hx', hxy⟩ ↦ by cases hxy; exact hx'⟩
      rw [hfib, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.card_map]
      · intro y₁ _ y₂ _ hy
        refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ hy ?_
        simp only [Finset.mem_map] at hp₁ hp₂
        rcases hp₁ with ⟨x₁, _, rfl⟩
        rcases hp₂ with ⟨x₂, _, h2⟩
        exact (Prod.mk.inj h2).2.symm
    have hterm : ∀ y : K,
        #(Finset.univ.filter fun x : K ↦
          x * (π a₂ + a₂) +
            (a₁ * π (y + a₂) + g (y + a₂) + g y + (a₁ + a₂) * y) = y₀) = 1 := fun y ↦ by
      let ψ : K → K := fun x ↦
        x * (π a₂ + a₂) + (a₁ * π (y + a₂) + g (y + a₂) + g y + (a₁ + a₂) * y)
      have hψ_bij : Function.Bijective ψ :=
        (Equiv.addRight _).bijective.comp
          ((mul_left_injective₀ hcoeff_ne).bijective_of_finite)
      have h1 : #(Finset.univ.filter fun x : K ↦ ψ x = y₀) * Fintype.card K =
          1 * Fintype.card K := by
        rw [one_mul]
        exact (isBalanced_iff_card_filter_mul (f := ψ)).mp (isBalanced_of_bijective hψ_bij) y₀
      exact Nat.mul_right_cancel Fintype.card_pos h1
    rw [hsum_y, Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp

end Papers.arxiv_2402_05677
