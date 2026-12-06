module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fethi Kadhi, "Optimisation Abstraite",
   arXiv:2410.07734, https://arxiv.org/abs/2410.07734. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Functor.KanExtension.Pointwise
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.CategoryTheory.Functor.KanExtension.AdjunctionPreserves

/-!
# Pointwise Kan Extensions, Real Exponentiation, and Adjoint Preservation

Formalization of Section 3, part 1 (Theorem 1, Example 5, Corollary 1, Definition 3, and
Proposition 1) of Fethi Kadhi, *Optimisation Abstraite* (`arXiv:2410.07734v1`).

## Main declarations

* `Papers.arxiv_2410_07734.hasLeftKanExtension_of_hasPointwise`,
  `Papers.arxiv_2410_07734.leftKanExtensionObjIsoColimit`,
  `Papers.arxiv_2410_07734.hasRightKanExtension_of_hasPointwise`,
  `Papers.arxiv_2410_07734.rightKanExtensionObjIsoLimit`: Theorem 1 (sufficient condition for
  optimality via colimits over $K \downarrow b$ and limits over $b \downarrow K$).
* `Papers.arxiv_2410_07734.ratToRealFunctor`, `Papers.arxiv_2410_07734.twoPowRatFunctor`,
  `Papers.arxiv_2410_07734.twoPowRealFunctor`,
  `Papers.arxiv_2410_07734.isLeftKanExtension_twoPowReal`,
  `Papers.arxiv_2410_07734.isRightKanExtension_twoPowReal`,
  `Papers.arxiv_2410_07734.twoPow_eq_sSup_rat_le`,
  `Papers.arxiv_2410_07734.twoPow_eq_sInf_rat_ge`,
  `Papers.arxiv_2410_07734.isLUB_twoPowRat_le`,
  `Papers.arxiv_2410_07734.isGLB_twoPowRat_ge`: Example 5, extending
  $2^- : \mathbb{Q} \to \mathbb{R}_+^*$ along $I : \mathbb{Q} \hookrightarrow \mathbb{R}$ as both
  left and right Kan extension
  $x \mapsto \sup\{2^q : q \le x\} = \inf\{2^q : q \ge x\} = 2^x$.
* `Papers.arxiv_2410_07734.hasLeftKanExtension_of_small_of_hasColimits`,
  `Papers.arxiv_2410_07734.hasRightKanExtension_of_small_of_hasLimits`: Corollary 1.
* `Papers.arxiv_2410_07734.preservesLeftKanExtension_of_adjunction`,
  `Papers.arxiv_2410_07734.leftKanExtensionCompIsoOfAdjunction`,
  `Papers.arxiv_2410_07734.preservesRightKanExtension_of_adjunction`: Definition 3 and
  Proposition 1 (left adjoints preserve left Kan extensions; right adjoints preserve right Kan
  extensions).

## Source correspondence

* `main.tex` (`arXiv:2410.07734v1`, Section 3, lines 728--849).
-/

public section

namespace Papers.arxiv_2410_07734

open CategoryTheory CategoryTheory.Limits

section PointwiseExistence

variable {A : Type*} [Category* A] {B : Type*} [Category* B] {C : Type*} [Category* C]

/-- Theorem 1(1) (existence): if for every `b : B` the colimit of
`CostructuredArrow.proj K b ⋙ X` exists, then `X` admits a left Kan extension along `K`. -/
theorem hasLeftKanExtension_of_hasPointwise (K : A ⥤ B) (X : A ⥤ C)
    [K.HasPointwiseLeftKanExtension X] :
    K.HasLeftKanExtension X :=
  (K.pointwiseLeftKanExtensionIsPointwiseLeftKanExtension X).hasLeftKanExtension

/-- Theorem 1(1) (colimit formula): when `K.HasPointwiseLeftKanExtension X` holds, any left Kan
extension `(L, η)` of `X` along `K` satisfies `L.obj b ≅ colimit (CostructuredArrow.proj K b ⋙ X)`
for every `b : B`. -/
noncomputable def leftKanExtensionObjIsoColimit (K : A ⥤ B) (X : A ⥤ C)
    [K.HasPointwiseLeftKanExtension X] (L : B ⥤ C) (η : X ⟶ K ⋙ L)
    [L.IsLeftKanExtension η] (b : B) :
    L.obj b ≅ colimit (CostructuredArrow.proj K b ⋙ X) :=
  (Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension L η b).isoColimit

/-- Theorem 1(2) (existence): if for every `b : B` the limit of
`StructuredArrow.proj b K ⋙ X` exists, then `X` admits a right Kan extension along `K`. -/
theorem hasRightKanExtension_of_hasPointwise (K : A ⥤ B) (X : A ⥤ C)
    [K.HasPointwiseRightKanExtension X] :
    K.HasRightKanExtension X :=
  (K.pointwiseRightKanExtensionIsPointwiseRightKanExtension X).hasRightKanExtension

/-- Theorem 1(2) (limit formula): when `K.HasPointwiseRightKanExtension X` holds, any right Kan
extension `(R, ε)` of `X` along `K` satisfies `R.obj b ≅ limit (StructuredArrow.proj b K ⋙ X)`
for every `b : B`. -/
noncomputable def rightKanExtensionObjIsoLimit (K : A ⥤ B) (X : A ⥤ C)
    [K.HasPointwiseRightKanExtension X] (R : B ⥤ C) (ε : K ⋙ R ⟶ X)
    [R.IsRightKanExtension ε] (b : B) :
    R.obj b ≅ limit (StructuredArrow.proj b K ⋙ X) :=
  (Functor.isPointwiseRightKanExtensionOfIsRightKanExtension R ε b).isoLimit

end PointwiseExistence

section RationalExponentiationExample

/-- The order-preserving inclusion `I : ℚ ⥤ ℝ` viewing `ℚ` and `ℝ` as preorder categories. -/
@[expose] noncomputable def ratToRealFunctor : ℚ ⥤ ℝ where
  obj q := (q : ℝ)
  map f := homOfLE (Rat.cast_le.mpr (leOfHom f))

/-- The exponential functor `2^- : ℚ ⥤ Set.Ioi (0 : ℝ)` sending `q : ℚ` to
`(2 : ℝ) ^ (q : ℝ) ∈ (0, ∞)`. -/
@[expose] noncomputable def twoPowRatFunctor : ℚ ⥤ Set.Ioi (0 : ℝ) where
  obj q := ⟨(2 : ℝ) ^ (q : ℝ), Real.rpow_pos_of_pos (by norm_num) _⟩
  map f := homOfLE <| Subtype.mk_le_mk.mpr
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (Rat.cast_le.mpr (leOfHom f)))

/-- The exponential functor `2^- : ℝ ⥤ Set.Ioi (0 : ℝ)` sending `x : ℝ` to
`(2 : ℝ) ^ x ∈ (0, ∞)`. -/
@[expose] noncomputable def twoPowRealFunctor : ℝ ⥤ Set.Ioi (0 : ℝ) where
  obj x := ⟨(2 : ℝ) ^ x, Real.rpow_pos_of_pos (by norm_num) _⟩
  map f := homOfLE <| Subtype.mk_le_mk.mpr
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (leOfHom f))

@[simp]
lemma ratToRealFunctor_obj (q : ℚ) : ratToRealFunctor.obj q = (q : ℝ) :=
  rfl

@[simp]
lemma twoPowRatFunctor_obj (q : ℚ) :
    ((twoPowRatFunctor.obj q : Set.Ioi (0 : ℝ)) : ℝ) = (2 : ℝ) ^ (q : ℝ) :=
  rfl

@[simp]
lemma twoPowRealFunctor_obj (x : ℝ) :
    ((twoPowRealFunctor.obj x : Set.Ioi (0 : ℝ)) : ℝ) = (2 : ℝ) ^ x :=
  rfl

/-- Example 5 (supremum formula): `(2 : ℝ) ^ x = sup { (2 : ℝ) ^ (q : ℝ) | q : ℚ, q ≤ x }`. -/
theorem twoPow_eq_sSup_rat_le (x : ℝ) :
    (2 : ℝ) ^ x = sSup { y : ℝ | ∃ q : ℚ, (q : ℝ) ≤ x ∧ y = (2 : ℝ) ^ (q : ℝ) } := by
  let S : Set ℝ := { y : ℝ | ∃ q : ℚ, (q : ℝ) ≤ x ∧ y = (2 : ℝ) ^ (q : ℝ) }
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := exists_rat_lt x
    exact ⟨(2 : ℝ) ^ (q : ℝ), q, le_of_lt hq, rfl⟩
  have hle : sSup S ≤ (2 : ℝ) ^ x := by
    refine csSup_le hne ?_
    rintro _ ⟨q, hqx, rfl⟩
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hqx
  have hge : (2 : ℝ) ^ x ≤ sSup S := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) ^ t) x :=
      (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hdist⟩ := hcont ε hε
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (sub_lt_self x hδ)
    have hmem : (2 : ℝ) ^ (q : ℝ) ∈ S := ⟨q, le_of_lt hq₂, rfl⟩
    have hqbdd : BddAbove S := ⟨(2 : ℝ) ^ x, by
      rintro _ ⟨r, hrx, rfl⟩
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hrx⟩
    have hq_le_sup : (2 : ℝ) ^ (q : ℝ) ≤ sSup S := le_csSup hqbdd hmem
    have hclose : dist ((2 : ℝ) ^ (q : ℝ)) ((2 : ℝ) ^ x) < ε := by
      apply hdist
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  exact le_antisymm hge hle

/-- Example 5 (infimum formula): `(2 : ℝ) ^ x = inf { (2 : ℝ) ^ (q : ℝ) | q : ℚ, x ≤ q }`. -/
theorem twoPow_eq_sInf_rat_ge (x : ℝ) :
    (2 : ℝ) ^ x = sInf { y : ℝ | ∃ q : ℚ, x ≤ (q : ℝ) ∧ y = (2 : ℝ) ^ (q : ℝ) } := by
  let S : Set ℝ := { y : ℝ | ∃ q : ℚ, x ≤ (q : ℝ) ∧ y = (2 : ℝ) ^ (q : ℝ) }
  have hne : S.Nonempty := by
    obtain ⟨q, hq⟩ := exists_rat_gt x
    exact ⟨(2 : ℝ) ^ (q : ℝ), q, le_of_lt hq, rfl⟩
  have hge : (2 : ℝ) ^ x ≤ sInf S := by
    refine le_csInf hne ?_
    rintro _ ⟨q, hxq, rfl⟩
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hxq
  have hle : sInf S ≤ (2 : ℝ) ^ x := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hcont : ContinuousAt (fun t : ℝ ↦ (2 : ℝ) ^ t) x :=
      (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ, hdist⟩ := hcont ε hε
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (lt_add_of_pos_right x hδ)
    have hmem : (2 : ℝ) ^ (q : ℝ) ∈ S := ⟨q, le_of_lt hq₁, rfl⟩
    have hqbdd : BddBelow S := ⟨(2 : ℝ) ^ x, by
      rintro _ ⟨r, hxr, rfl⟩
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hxr⟩
    have hinf_le_q : sInf S ≤ (2 : ℝ) ^ (q : ℝ) := csInf_le hqbdd hmem
    have hclose : dist ((2 : ℝ) ^ (q : ℝ)) ((2 : ℝ) ^ x) < ε := by
      apply hdist
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  exact le_antisymm hge hle

/-- Example 5 (supremum in `ℝ₊*`): `twoPowRealFunctor.obj x` is the least upper bound in
`Set.Ioi (0 : ℝ)` of `{ twoPowRatFunctor.obj q | q : ℚ, q ≤ x }`. -/
theorem isLUB_twoPowRat_le (x : ℝ) :
    IsLUB { y : Set.Ioi (0 : ℝ) | ∃ q : ℚ, (q : ℝ) ≤ x ∧ y = twoPowRatFunctor.obj q }
      (twoPowRealFunctor.obj x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, hqx, rfl⟩
    exact Subtype.mk_le_mk.mpr
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hqx)
  · intro u hu
    change (2 : ℝ) ^ x ≤ (u : ℝ)
    rw [twoPow_eq_sSup_rat_le x]
    refine csSup_le ?_ ?_
    · obtain ⟨q, hq⟩ := exists_rat_lt x
      exact ⟨(2 : ℝ) ^ (q : ℝ), q, le_of_lt hq, rfl⟩
    · rintro _ ⟨q, hqx, rfl⟩
      exact Subtype.coe_le_coe.mpr (hu ⟨q, hqx, rfl⟩)

/-- Example 5 (infimum in `ℝ₊*`): `twoPowRealFunctor.obj x` is the greatest lower bound in
`Set.Ioi (0 : ℝ)` of `{ twoPowRatFunctor.obj q | q : ℚ, x ≤ q }`. -/
theorem isGLB_twoPowRat_ge (x : ℝ) :
    IsGLB { y : Set.Ioi (0 : ℝ) | ∃ q : ℚ, x ≤ (q : ℝ) ∧ y = twoPowRatFunctor.obj q }
      (twoPowRealFunctor.obj x) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨q, hxq, rfl⟩
    exact Subtype.mk_le_mk.mpr
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hxq)
  · intro l hl
    change (l : ℝ) ≤ (2 : ℝ) ^ x
    rw [twoPow_eq_sInf_rat_ge x]
    refine le_csInf ?_ ?_
    · obtain ⟨q, hq⟩ := exists_rat_gt x
      exact ⟨(2 : ℝ) ^ (q : ℝ), q, le_of_lt hq, rfl⟩
    · rintro _ ⟨q, hxq, rfl⟩
      exact Subtype.coe_le_coe.mpr (hl ⟨q, hxq, rfl⟩)

/-- The canonical unit `2^- ⟶ I ⋙ 2^-` for extending `2^- : ℚ ⥤ Set.Ioi (0 : ℝ)` along
`I : ℚ ⥤ ℝ`. -/
@[expose] noncomputable def twoPowExtensionUnit :
    twoPowRatFunctor ⟶ ratToRealFunctor ⋙ twoPowRealFunctor :=
  𝟙 twoPowRatFunctor

/-- The canonical counit `I ⋙ 2^- ⟶ 2^-` for extending `2^- : ℚ ⥤ Set.Ioi (0 : ℝ)` along
`I : ℚ ⥤ ℝ`. -/
@[expose] noncomputable def twoPowExtensionCounit :
    ratToRealFunctor ⋙ twoPowRealFunctor ⟶ twoPowRatFunctor :=
  𝟙 twoPowRatFunctor

/-- Example 5 (left Kan extension): `x ↦ (2 : ℝ) ^ x` is the left Kan extension of
`2^- : ℚ ⥤ Set.Ioi (0 : ℝ)` along the inclusion `I : ℚ ⥤ ℝ`. -/
instance isLeftKanExtension_twoPowReal :
    twoPowRealFunctor.IsLeftKanExtension twoPowExtensionUnit where
  nonempty_isUniversal :=
    ⟨IsInitial.ofUniqueHom
      (fun E ↦ StructuredArrow.homMk
        { app := fun x ↦ homOfLE ((isLUB_twoPowRat_le x).2 (by
            rintro _ ⟨q, hqx, rfl⟩
            exact (leOfHom (E.hom.app q)).trans (leOfHom (E.right.map (homOfLE hqx)))))
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
        (by
          ext q
          exact Subsingleton.elim _ _))
      (fun E m ↦ by
        ext : 1
        ext x
        exact Subsingleton.elim _ _)⟩

/-- Example 5 (right Kan extension): `x ↦ (2 : ℝ) ^ x` is simultaneously the right Kan
extension of `2^- : ℚ ⥤ Set.Ioi (0 : ℝ)` along the inclusion `I : ℚ ⥤ ℝ`. -/
instance isRightKanExtension_twoPowReal :
    twoPowRealFunctor.IsRightKanExtension twoPowExtensionCounit where
  nonempty_isUniversal :=
    ⟨IsTerminal.ofUniqueHom
      (fun E ↦ CostructuredArrow.homMk
        { app := fun x ↦ homOfLE ((isGLB_twoPowRat_ge x).2 (by
            rintro _ ⟨q, hxq, rfl⟩
            exact (leOfHom (E.left.map (homOfLE hxq))).trans (leOfHom (E.hom.app q))))
          naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
        (by
          ext q
          exact Subsingleton.elim _ _))
      (fun E m ↦ by
        ext : 1
        ext x
        exact Subsingleton.elim _ _)⟩

end RationalExponentiationExample

section SmallDomainCorollary

universe v' v u' u

variable {A : Type v} [SmallCategory A] {B : Type u} [Category.{v} B]
  {C : Type u'} [Category.{v'} C]

/-- Corollary 1(1): when `A` is small, `B` is locally small, and `C` is cocomplete, every
functor `X : A ⥤ C` admits a pointwise left Kan extension along any `K : A ⥤ B`, computed at
`b : B` as `colimit (CostructuredArrow.proj K b ⋙ X)`. -/
theorem hasLeftKanExtension_of_small_of_hasColimits (K : A ⥤ B) (X : A ⥤ C)
    [HasColimitsOfSize.{v, v} C] :
    K.HasLeftKanExtension X ∧ K.HasPointwiseLeftKanExtension X ∧
      ∀ (L : B ⥤ C) (η : X ⟶ K ⋙ L) [L.IsLeftKanExtension η],
        Nonempty (Functor.LeftExtension.mk L η).IsPointwiseLeftKanExtension ∧
          ∀ b : B, Nonempty (L.obj b ≅ colimit (CostructuredArrow.proj K b ⋙ X)) := by
  have hpw : K.HasPointwiseLeftKanExtension X := fun b ↦
    (inferInstance : HasColimit (CostructuredArrow.proj K b ⋙ X))
  refine ⟨hasLeftKanExtension_of_hasPointwise K X, hpw, fun L η _ ↦ ⟨?_, fun b ↦ ?_⟩⟩
  · exact ⟨Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension L η⟩
  · exact ⟨leftKanExtensionObjIsoColimit K X L η b⟩

/-- Corollary 1(2): when `A` is small, `B` is locally small, and `C` is complete, every
functor `X : A ⥤ C` admits a pointwise right Kan extension along any `K : A ⥤ B`, computed at
`b : B` as `limit (StructuredArrow.proj b K ⋙ X)`. -/
theorem hasRightKanExtension_of_small_of_hasLimits (K : A ⥤ B) (X : A ⥤ C)
    [HasLimitsOfSize.{v, v} C] :
    K.HasRightKanExtension X ∧ K.HasPointwiseRightKanExtension X ∧
      ∀ (R : B ⥤ C) (ε : K ⋙ R ⟶ X) [R.IsRightKanExtension ε],
        Nonempty (Functor.RightExtension.mk R ε).IsPointwiseRightKanExtension ∧
          ∀ b : B, Nonempty (R.obj b ≅ limit (StructuredArrow.proj b K ⋙ X)) := by
  have hpw : K.HasPointwiseRightKanExtension X := fun b ↦
    (inferInstance : HasLimit (StructuredArrow.proj b K ⋙ X))
  refine ⟨hasRightKanExtension_of_hasPointwise K X, hpw, fun R ε _ ↦ ⟨?_, fun b ↦ ?_⟩⟩
  · exact ⟨Functor.isPointwiseRightKanExtensionOfIsRightKanExtension R ε⟩
  · exact ⟨rightKanExtensionObjIsoLimit K X R ε b⟩

end SmallDomainCorollary

section AdjointPreservation

variable {A : Type*} [Category* A] {B : Type*} [Category* B]
  {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- Proposition 1: a left adjoint functor `G : C ⥤ D` preserves left Kan extensions along any
`K : A ⥤ B`. -/
lemma preservesLeftKanExtension_of_adjunction {G : C ⥤ D} {F : D ⥤ C} (adj : G ⊣ F)
    (X : A ⥤ C) (K : A ⥤ B) :
    G.PreservesLeftKanExtension X K :=
  adj.preservesLeftKanExtension X K

/-- Proposition 1 (isomorphism form): if `G ⊣ F`, then `Lan_K(X) ⋙ G ≅ Lan_K(X ⋙ G)`. -/
noncomputable def leftKanExtensionCompIsoOfAdjunction {G : C ⥤ D} {F : D ⥤ C} (adj : G ⊣ F)
    (X : A ⥤ C) (K : A ⥤ B) [K.HasLeftKanExtension X]
    [K.HasLeftKanExtension (X ⋙ G)] :
    K.leftKanExtension X ⋙ G ≅ K.leftKanExtension (X ⋙ G) :=
  have : G.PreservesLeftKanExtension X K := preservesLeftKanExtension_of_adjunction adj X K
  G.leftKanExtensionCompIsoOfPreserves X K

/-- Dual of Proposition 1: a right adjoint functor `F : D ⥤ C` preserves right Kan extensions
along any `K : A ⥤ B`. -/
lemma preservesRightKanExtension_of_adjunction {G : C ⥤ D} {F : D ⥤ C} (adj : G ⊣ F)
    (Y : A ⥤ D) (K : A ⥤ B) :
    F.PreservesRightKanExtension Y K :=
  adj.preservesRightKanExtension Y K

end AdjointPreservation

end Papers.arxiv_2410_07734
