module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Gimenez, G. Pelaitay, W. Zuluaga, "A
   Stone-type duality for semilattices with adjunctions", arXiv:2412.02063v1,
   https://arxiv.org/abs/2412.02063v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_02063.EwaldAlgebra
public import Papers.arxiv_2412_02063.SLataDuality

/-!
# Topological and Categorical Duality for E-SLatas

Formalizes Section 5's topological and categorical duality for Ewald-semilattices with
adjunctions (E-SLatas) from `arXiv:2412.02063v1` (`main.tex`
lines 791–865), and instantiates the duality on Example 5.1's 9-element Figure 1 E-SLata,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence (`main.tex`, Section 5)

- Def. 5.2 (L792–799) & `ESLataSp` (L801): `IsESLataSpace`, `ESLataSpace`,
  `IsESLataRelation`, `ESLataSpCat`.
- Prop. 5.2 (`\label{3}`, L804–815): `isESLataSpace_iff_isESLataTuple_of_isMSpace`, `prop_5_2`.
- Prop. 5.3 (L817–824): `prop_5_3_counterexample_bool`, `prop_5_3_iff`, `ESLata.dualESLataSpace`.
- Prop. 5.4 (`\label{unit dualityESLata}`, L846–848): `ESLata.betaEquiv`, `prop_5_4`.
- Prop. 5.5 (`\label{counit dualityESLata}`, L851–859): `isESLataRelation_counitMeetRel`,
  `isESLataRelation_counitMeetRelInv`, `prop_5_5`.
- Thm. 5.1 (`\label{dualidad ESLata}`, L861–864): `ESLataCat.toESLataSpCat`,
  `ESLataSpCat.toESLataCat`, `eslataDualityUnit`, `eslataDualityCounit`, `eslataDuality`,
  `theorem_5_1`.
- Ex. 5.1: `fig1DualESLataSpace`, `fig1DualESLataEquiv`, `exists_nonempty_eslataSpace`.

## Formalization notes

- Prop. 5.3 (`main.tex` L817–824): omits monotonicity of `P`, `G`, `F`, `H`
  (`prop_5_3_counterexample_bool` on `Bool`); `prop_5_3_iff` adds `Monotone` hypotheses.
- Thm. 5.1 (`main.tex` L862–864): writes `ELata` and `EPLata` for `ESLata` and `ESLataSp`.
-/

public section

namespace Papers.arxiv_2412_02063

open CategoryTheory
open Order (SSpace subbasicCompls hitSubbasicIntersections modalOp mem_modalOp_iff
  mem_hitSubbasicIntersections_iff subset_subbasicIntersections IsMSpace isMSpace_iff dualMultirel
  mem_dualMultirel_iff modalOp_dualMultirel_beta isMSpace_dualMultirel SemilatticeSpectrum
  IsMeetRelation IsMonotoneMeetRelation isMonotoneMeetRelation_iff boxOp meetRelComp
  boxOp_meetRelComp dualSpecRel boxOp_dualSpecRel dualHomRel boxOp_dualHomRel_beta counitMeetRel
  counitMeetRelInv boxOp_counitMeetRel boxOp_counitMeetRelInv isMeetRelation_counitMeetRel
  isMeetRelation_counitMeetRelInv counitMeetRelInv_comp counitMeetRel_comp_inv
  meetRelComp_dualSpecRel dualSpecRel_meetRelComp meetRelComp_assoc isMeetRelation_dualHomRel
  exists_infIrred_pfilter_separating)
open Order.SemilatticeSpectrum

universe u v w

/-! ### E-SLata-spaces and dual E-SLata on `S(X)` -/

/-- Predicate expressing that `(S, I₁, D₁, I₂, D₂)` is an E-SLata-space. -/
def IsESLataSpace {X : Type*} [TopologicalSpace X] (S : SSpace X)
    (I₁ D₁ I₂ D₂ : Set (X × Set X)) : Prop :=
  IsSLataSpace S I₁ D₁ ∧ IsSLataSpace S I₂ D₂ ∧
    (∀ x : X, ∀ U ∈ subbasicCompls S.subbase, ∀ V ∈ subbasicCompls S.subbase,
      (∀ Z, (x, Z) ∈ D₁ → Z ∈ hitSubbasicIntersections S.subbase U) →
      (∀ Z, (x, Z) ∈ I₂ → Z ∈ hitSubbasicIntersections S.subbase V) →
      ∀ Z, (x, Z) ∈ I₂ → Z ∈ hitSubbasicIntersections S.subbase (U ∩ V)) ∧
    (∀ x : X, ∀ U ∈ subbasicCompls S.subbase, ∀ V ∈ subbasicCompls S.subbase,
      (∀ Z, (x, Z) ∈ D₂ → Z ∈ hitSubbasicIntersections S.subbase U) →
      (∀ Z, (x, Z) ∈ I₁ → Z ∈ hitSubbasicIntersections S.subbase V) →
      ∀ Z, (x, Z) ∈ I₁ → Z ∈ hitSubbasicIntersections S.subbase (U ∩ V))

/-- Definitional unfolding of `IsESLataSpace`. -/
theorem isESLataSpace_def {X : Type*} [TopologicalSpace X] (S : SSpace X)
    (I₁ D₁ I₂ D₂ : Set (X × Set X)) :
    IsESLataSpace S I₁ D₁ I₂ D₂ = (IsSLataSpace S I₁ D₁ ∧ IsSLataSpace S I₂ D₂ ∧
      (∀ x : X, ∀ U ∈ subbasicCompls S.subbase, ∀ V ∈ subbasicCompls S.subbase,
        (∀ Z, (x, Z) ∈ D₁ → Z ∈ hitSubbasicIntersections S.subbase U) →
        (∀ Z, (x, Z) ∈ I₂ → Z ∈ hitSubbasicIntersections S.subbase V) →
        ∀ Z, (x, Z) ∈ I₂ → Z ∈ hitSubbasicIntersections S.subbase (U ∩ V)) ∧
      (∀ x : X, ∀ U ∈ subbasicCompls S.subbase, ∀ V ∈ subbasicCompls S.subbase,
        (∀ Z, (x, Z) ∈ D₂ → Z ∈ hitSubbasicIntersections S.subbase U) →
        (∀ Z, (x, Z) ∈ I₁ → Z ∈ hitSubbasicIntersections S.subbase V) →
        ∀ Z, (x, Z) ∈ I₁ → Z ∈ hitSubbasicIntersections S.subbase (U ∩ V))) := (rfl)

/-- Equivalence characterizing `IsESLataSpace`. -/
@[simp] theorem isESLataSpace_iff {X : Type*} [TopologicalSpace X] {S : SSpace X}
    {I₁ D₁ I₂ D₂ : Set (X × Set X)} :
    IsESLataSpace S I₁ D₁ I₂ D₂ ↔ IsSLataSpace S I₁ D₁ ∧ IsSLataSpace S I₂ D₂ ∧
      (∀ x : X, ∀ U ∈ subbasicCompls S.subbase, ∀ V ∈ subbasicCompls S.subbase,
        (∀ Z, (x, Z) ∈ D₁ → Z ∈ hitSubbasicIntersections S.subbase U) →
        (∀ Z, (x, Z) ∈ I₂ → Z ∈ hitSubbasicIntersections S.subbase V) →
        ∀ Z, (x, Z) ∈ I₂ → Z ∈ hitSubbasicIntersections S.subbase (U ∩ V)) ∧
      (∀ x : X, ∀ U ∈ subbasicCompls S.subbase, ∀ V ∈ subbasicCompls S.subbase,
        (∀ Z, (x, Z) ∈ D₂ → Z ∈ hitSubbasicIntersections S.subbase U) →
        (∀ Z, (x, Z) ∈ I₁ → Z ∈ hitSubbasicIntersections S.subbase V) →
        ∀ Z, (x, Z) ∈ I₁ → Z ∈ hitSubbasicIntersections S.subbase (U ∩ V)) := Iff.rfl

/-- An E-SLata-space: an $S$-space equipped with four multirelations `relI₁`, `relD₁`, `relI₂`,
`relD₂` satisfying `IsESLataSpace`. -/
structure ESLataSpace (X : Type u) [TopologicalSpace X] : Type u where
  /-- Underlying $S$-space structure. -/
  toSSpace : SSpace X
  /-- First left-adjoint multirelation `I₁ ⊆ X × Set X`. -/
  relI₁ : Set (X × Set X)
  /-- First right-adjoint multirelation `D₁ ⊆ X × Set X`. -/
  relD₁ : Set (X × Set X)
  /-- Second left-adjoint multirelation `I₂ ⊆ X × Set X`. -/
  relI₂ : Set (X × Set X)
  /-- Second right-adjoint multirelation `D₂ ⊆ X × Set X`. -/
  relD₂ : Set (X × Set X)
  /-- Proof that `(toSSpace, relI₁, relD₁, relI₂, relD₂)` is an E-SLata-space. -/
  isESLataSpace : IsESLataSpace toSSpace relI₁ relD₁ relI₂ relD₂

namespace ESLataSpace
variable {X : Type u} [TopologicalSpace X] (M : ESLataSpace X)

theorem isSLataSpace₁ : IsSLataSpace M.toSSpace M.relI₁ M.relD₁ :=
  (isESLataSpace_iff.mp M.isESLataSpace).1
theorem isSLataSpace₂ : IsSLataSpace M.toSSpace M.relI₂ M.relD₂ :=
  (isESLataSpace_iff.mp M.isESLataSpace).2.1
theorem isMSpaceI₁ : IsMSpace M.toSSpace M.relI₁ := (isSLataSpace_iff.mp M.isSLataSpace₁).1
theorem isMSpaceD₁ : IsMSpace M.toSSpace M.relD₁ := (isSLataSpace_iff.mp M.isSLataSpace₁).2.1
theorem isMSpaceI₂ : IsMSpace M.toSSpace M.relI₂ := (isSLataSpace_iff.mp M.isSLataSpace₂).1
theorem isMSpaceD₂ : IsMSpace M.toSSpace M.relD₂ := (isSLataSpace_iff.mp M.isSLataSpace₂).2.1

/-- First SLata-space projection `(M.toSSpace, M.relI₁, M.relD₁)`. -/
@[expose] def toSLataSpace₁ : SLataSpace X := ⟨M.toSSpace, M.relI₁, M.relD₁, M.isSLataSpace₁⟩
/-- Second SLata-space projection `(M.toSSpace, M.relI₂, M.relD₂)`. -/
@[expose] def toSLataSpace₂ : SLataSpace X := ⟨M.toSSpace, M.relI₂, M.relD₂, M.isSLataSpace₂⟩

@[simp] theorem toSLataSpace₁_toSSpace : M.toSLataSpace₁.toSSpace = M.toSSpace := (rfl)
@[simp] theorem toSLataSpace₁_relI : M.toSLataSpace₁.relI = M.relI₁ := (rfl)
@[simp] theorem toSLataSpace₁_relD : M.toSLataSpace₁.relD = M.relD₁ := (rfl)
@[simp] theorem toSLataSpace₂_toSSpace : M.toSLataSpace₂.toSSpace = M.toSSpace := (rfl)
@[simp] theorem toSLataSpace₂_relI : M.toSLataSpace₂.relI = M.relI₂ := (rfl)
@[simp] theorem toSLataSpace₂_relD : M.toSLataSpace₂.relD = M.relD₂ := (rfl)

/-- Dual E-SLata on `M.toSSpace.DualSemilattice` given by `(m_I₁, m_D₁, m_I₂, m_D₂)`. -/
def dualESLata : ESLata M.toSSpace.DualSemilattice where
  P U := ⟨modalOp M.toSSpace.subbase M.relI₁ U, (isMSpace_iff.mp M.isMSpaceI₁).2.1 U.2⟩
  G U := ⟨modalOp M.toSSpace.subbase M.relD₁ U, (isMSpace_iff.mp M.isMSpaceD₁).2.1 U.2⟩
  F U := ⟨modalOp M.toSSpace.subbase M.relI₂ U, (isMSpace_iff.mp M.isMSpaceI₂).2.1 U.2⟩
  H U := ⟨modalOp M.toSSpace.subbase M.relD₂ U, (isMSpace_iff.mp M.isMSpaceD₂).2.1 U.2⟩
  gc_PG := (isSLataSpace_iff_galoisConnection_of_isMSpace M.toSSpace M.relI₁ M.relD₁
    M.isMSpaceI₁ M.isMSpaceD₁).mp M.isSLataSpace₁
  gc_FH := (isSLataSpace_iff_galoisConnection_of_isMSpace M.toSSpace M.relI₂ M.relD₂
    M.isMSpaceI₂ M.isMSpaceD₂).mp M.isSLataSpace₂
  inf_G_F_le U V := SSpace.DualSemilattice.coe_le_coe.mpr fun x hx ↦ by
    change x ∈ modalOp M.toSSpace.subbase M.relI₂ (U ⊓ V : M.toSSpace.DualSemilattice)
    rw [SSpace.DualSemilattice.coe_inf]
    exact mem_modalOp_iff.mpr ((isESLataSpace_iff.mp M.isESLataSpace).2.2.1
      x U.1 U.2 V.1 V.2 (mem_modalOp_iff.mp hx.1) (mem_modalOp_iff.mp hx.2))
  inf_H_P_le U V := SSpace.DualSemilattice.coe_le_coe.mpr fun x hx ↦ by
    change x ∈ modalOp M.toSSpace.subbase M.relI₁ (U ⊓ V : M.toSSpace.DualSemilattice)
    rw [SSpace.DualSemilattice.coe_inf]
    exact mem_modalOp_iff.mpr ((isESLataSpace_iff.mp M.isESLataSpace).2.2.2
      x U.1 U.2 V.1 V.2 (mem_modalOp_iff.mp hx.1) (mem_modalOp_iff.mp hx.2))

@[simp] theorem coe_dualESLata_P (U : M.toSSpace.DualSemilattice) :
    ((M.dualESLata.P U : M.toSSpace.DualSemilattice) : Set X) =
      modalOp M.toSSpace.subbase M.relI₁ U := (rfl)
@[simp] theorem coe_dualESLata_G (U : M.toSSpace.DualSemilattice) :
    ((M.dualESLata.G U : M.toSSpace.DualSemilattice) : Set X) =
      modalOp M.toSSpace.subbase M.relD₁ U := (rfl)
@[simp] theorem coe_dualESLata_F (U : M.toSSpace.DualSemilattice) :
    ((M.dualESLata.F U : M.toSSpace.DualSemilattice) : Set X) =
      modalOp M.toSSpace.subbase M.relI₂ U := (rfl)
@[simp] theorem coe_dualESLata_H (U : M.toSSpace.DualSemilattice) :
    ((M.dualESLata.H U : M.toSSpace.DualSemilattice) : Set X) =
      modalOp M.toSSpace.subbase M.relD₂ U := (rfl)

end ESLataSpace

/-! ### Correspondence between E-SLata-spaces and E-SLatas on `S(X)` -/

private lemma modalOp_inf_cond_iff {X : Type*} [TopologicalSpace X] (S : SSpace X)
    {R₁ R₂ : Set (X × Set X)} (hR₁ : IsMSpace S R₁) (hR₂ : IsMSpace S R₂) :
    (∀ x : X, ∀ U ∈ subbasicCompls S.subbase, ∀ V ∈ subbasicCompls S.subbase,
      (∀ Z, (x, Z) ∈ R₁ → Z ∈ hitSubbasicIntersections S.subbase U) →
      (∀ Z, (x, Z) ∈ R₂ → Z ∈ hitSubbasicIntersections S.subbase V) →
      ∀ Z, (x, Z) ∈ R₂ → Z ∈ hitSubbasicIntersections S.subbase (U ∩ V)) ↔
    ∀ U V : S.DualSemilattice,
      (⟨modalOp S.subbase R₁ U, (isMSpace_iff.mp hR₁).2.1 U.2⟩ : S.DualSemilattice) ⊓
        ⟨modalOp S.subbase R₂ V, (isMSpace_iff.mp hR₂).2.1 V.2⟩ ≤
        ⟨modalOp S.subbase R₂ (U ⊓ V : S.DualSemilattice),
          (isMSpace_iff.mp hR₂).2.1 (U ⊓ V).2⟩ := by
  refine ⟨fun hE U V x hx ↦ ?_, fun hT x U hU V hV h1 h2 Z hZ ↦ ?_⟩
  · change x ∈ modalOp S.subbase R₂ (U ⊓ V : S.DualSemilattice)
    rw [SSpace.DualSemilattice.coe_inf]
    exact mem_modalOp_iff.mpr
      (hE x U.1 U.2 V.1 V.2 (mem_modalOp_iff.mp hx.1) (mem_modalOp_iff.mp hx.2))
  · exact mem_modalOp_iff.mp
      (hT ⟨U, hU⟩ ⟨V, hV⟩ ⟨mem_modalOp_iff.mpr h1, mem_modalOp_iff.mpr h2⟩) Z hZ

/-- Given `mS`-space structures for `I₁`, `D₁`, `I₂`, `D₂`, `IsESLataSpace S I₁ D₁ I₂ D₂` holds
iff the four induced modal operators on `S.DualSemilattice` satisfy `IsESLataTuple`. -/
theorem isESLataSpace_iff_isESLataTuple_of_isMSpace {X : Type*} [TopologicalSpace X]
    (S : SSpace X) (I₁ D₁ I₂ D₂ : Set (X × Set X))
    (hI₁ : IsMSpace S I₁) (hD₁ : IsMSpace S D₁) (hI₂ : IsMSpace S I₂) (hD₂ : IsMSpace S D₂) :
    IsESLataSpace S I₁ D₁ I₂ D₂ ↔ IsESLataTuple
      (fun U : S.DualSemilattice ↦ ⟨modalOp S.subbase I₁ U, (isMSpace_iff.mp hI₁).2.1 U.2⟩)
      (fun U : S.DualSemilattice ↦ ⟨modalOp S.subbase D₁ U, (isMSpace_iff.mp hD₁).2.1 U.2⟩)
      (fun U : S.DualSemilattice ↦ ⟨modalOp S.subbase I₂ U, (isMSpace_iff.mp hI₂).2.1 U.2⟩)
      (fun U : S.DualSemilattice ↦ ⟨modalOp S.subbase D₂ U, (isMSpace_iff.mp hD₂).2.1 U.2⟩) := by
  rw [isESLataSpace_iff, isESLataTuple_def,
    isSLataSpace_iff_galoisConnection_of_isMSpace S I₁ D₁ hI₁ hD₁,
    isSLataSpace_iff_galoisConnection_of_isMSpace S I₂ D₂ hI₂ hD₂]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (modalOp_inf_cond_iff S hD₁ hI₂) (modalOp_inf_cond_iff S hD₂ hI₁)

/-- Characterization of `IsESLataSpace` via the E-SLata tuple `(m_I₁, m_D₁, m_I₂, m_D₂)` on
`S.DualSemilattice`. -/
theorem prop_5_2 {X : Type*} [TopologicalSpace X] (S : SSpace X) (I₁ D₁ I₂ D₂ : Set (X × Set X)) :
    IsESLataSpace S I₁ D₁ I₂ D₂ ↔
      ∃ (hI₁ : IsMSpace S I₁) (hD₁ : IsMSpace S D₁) (hI₂ : IsMSpace S I₂) (hD₂ : IsMSpace S D₂),
        IsESLataTuple
          (fun U : S.DualSemilattice ↦ ⟨modalOp S.subbase I₁ U, (isMSpace_iff.mp hI₁).2.1 U.2⟩)
          (fun U : S.DualSemilattice ↦ ⟨modalOp S.subbase D₁ U, (isMSpace_iff.mp hD₁).2.1 U.2⟩)
          (fun U : S.DualSemilattice ↦ ⟨modalOp S.subbase I₂ U, (isMSpace_iff.mp hI₂).2.1 U.2⟩)
          (fun U : S.DualSemilattice ↦
            ⟨modalOp S.subbase D₂ U, (isMSpace_iff.mp hD₂).2.1 U.2⟩) := by
  refine ⟨fun h ↦ ?_, fun ⟨hI₁, hD₁, hI₂, hD₂, ht⟩ ↦
    (isESLataSpace_iff_isESLataTuple_of_isMSpace S I₁ D₁ I₂ D₂ hI₁ hD₁ hI₂ hD₂).mpr ht⟩
  have h1 := isSLataSpace_iff.mp (isESLataSpace_iff.mp h).1
  have h2 := isSLataSpace_iff.mp (isESLataSpace_iff.mp h).2.1
  exact ⟨h1.1, h1.2.1, h2.1, h2.2.1,
    (isESLataSpace_iff_isESLataTuple_of_isMSpace S I₁ D₁ I₂ D₂ h1.1 h1.2.1 h2.1 h2.2.1).mp h⟩

/-! ### Spectral E-SLata-space, `Bool` counterexample, and sharp characterization -/

private lemma empty_mem_dualMultirel_const_false (P : SemilatticeSpectrum Bool) :
    (P, (∅ : Set (SemilatticeSpectrum Bool))) ∈ dualMultirel (fun _ : Bool ↦ false) := by
  have hbot : (beta (⊤ : Bool))ᶜ = ∅ := by rw [beta_top, Set.compl_univ]
  refine mem_dualMultirel_iff.mpr
    ⟨subset_subbasicIntersections _ ⟨⊤, hbot⟩, Set.disjoint_left.mpr fun b hb _ ↦ ?_⟩
  obtain ⟨c, hc⟩ := P.exists_notMem; exact hc (P.mem_of_le (Bool.false_le c) hb)

/-- Counterexample on `Bool` showing monotonicity of `P`, `G`, `F`, `H` cannot be omitted in the
spectral characterization of E-SLatas. -/
theorem prop_5_3_counterexample_bool :
    IsESLataSpace (dualSSpace Bool) (dualMultirel fun _ : Bool ↦ false) (dualMultirel Bool.not)
      (dualMultirel fun _ : Bool ↦ false) (dualMultirel Bool.not) ∧
    ¬ IsESLataTuple (fun _ : Bool ↦ false) Bool.not (fun _ : Bool ↦ false) Bool.not := by
  have hSL := prop_3_2_counterexample_bool
  refine ⟨isESLataSpace_iff.mpr ⟨hSL.1, hSL.1, ?_, ?_⟩,
    fun ht ↦ hSL.2 ((isESLataTuple_def _ _ _ _).mp ht).1⟩ <;>
  · intro x _ _ _ _ _ hI _ _
    obtain ⟨_, hmem, _⟩ :=
      (mem_hitSubbasicIntersections_iff.mp (hI ∅ (empty_mem_dualMultirel_const_false x))).2
    exact False.elim hmem

private lemma modalOp_dualMultirel_beta_eq_eslata {A : Type*} [SemilatticeInf A] [OrderTop A]
    {f : A → A} (hf : Monotone f) {U : Set (SemilatticeSpectrum A)} {a : A}
    (hU : U = beta a) :
    modalOp (dualSSpace A).subbase (dualMultirel f) U = beta (f a) := by
  rw [hU, dualSSpace_subbase, modalOp_dualMultirel_beta hf a]

private lemma dualMultirel_inf_iff {A : Type*} [SemilatticeInf A] [OrderTop A]
    {f g : A → A} (hf : Monotone f) (hg : Monotone g)
    (hMf : IsMSpace (dualSSpace A) (dualMultirel f))
    (hMg : IsMSpace (dualSSpace A) (dualMultirel g)) :
    (∀ x y : A, f x ⊓ g y ≤ g (x ⊓ y)) ↔
      ∀ U V : (dualSSpace A).DualSemilattice,
        (⟨modalOp (dualSSpace A).subbase (dualMultirel f) U,
            (isMSpace_iff.mp hMf).2.1 U.2⟩ : (dualSSpace A).DualSemilattice) ⊓
          ⟨modalOp (dualSSpace A).subbase (dualMultirel g) V, (isMSpace_iff.mp hMg).2.1 V.2⟩ ≤
        ⟨modalOp (dualSSpace A).subbase (dualMultirel g) (U ⊓ V : (dualSSpace A).DualSemilattice),
          (isMSpace_iff.mp hMg).2.1 (U ⊓ V).2⟩ := by
  let S := dualSSpace A
  refine ⟨fun hfg U V ↦ ?_, fun hfg a b ↦ ?_⟩
  · have hU := (beta_betaOrderIso_symm A U).symm; have hV := (beta_betaOrderIso_symm A V).symm
    have hUV : ((U : Set (SemilatticeSpectrum A)) ∩ V) =
        beta ((betaOrderIso A).symm U ⊓ (betaOrderIso A).symm V) := by rw [hU, hV, beta_inf]
    rw [SSpace.DualSemilattice.coe_le_coe, SSpace.DualSemilattice.coe_inf]
    change modalOp S.subbase (dualMultirel f) U ∩ modalOp S.subbase (dualMultirel g) V ⊆
      modalOp S.subbase (dualMultirel g) ((U : Set _) ∩ V)
    rw [modalOp_dualMultirel_beta_eq_eslata hf hU, modalOp_dualMultirel_beta_eq_eslata hg hV,
      modalOp_dualMultirel_beta_eq_eslata hg hUV, ← beta_inf, beta_subset_beta_iff]
    exact hfg _ _
  · let U := betaOrderIso A a; let V := betaOrderIso A b
    have hle := SSpace.DualSemilattice.coe_le_coe.mp (hfg U V)
    change modalOp S.subbase (dualMultirel f) U ∩ modalOp S.subbase (dualMultirel g) V ⊆
      modalOp S.subbase (dualMultirel g) ((U ⊓ V : S.DualSemilattice) : Set _) at hle
    rw [SSpace.DualSemilattice.coe_inf, coe_betaOrderIso_apply, coe_betaOrderIso_apply,
      ← beta_inf, dualSSpace_subbase, modalOp_dualMultirel_beta hf a,
      modalOp_dualMultirel_beta hg b, modalOp_dualMultirel_beta hg (a ⊓ b),
      ← beta_inf, beta_subset_beta_iff] at hle
    exact hle

/-- Sharp spectral characterization of E-SLatas: for monotone `P, G, F, H : A → A`,
`IsESLataTuple P G F H` holds iff `(dualSSpace A, dualMultirel P, ...)` is an E-SLata-space. -/
theorem prop_5_3_iff {A : Type*} [SemilatticeInf A] [OrderTop A] {P G F H : A → A}
    (hP : Monotone P) (hG : Monotone G) (hF : Monotone F) (hH : Monotone H) :
    IsESLataTuple P G F H ↔ IsESLataSpace (dualSSpace A)
      (dualMultirel P) (dualMultirel G) (dualMultirel F) (dualMultirel H) := by
  let S := dualSSpace A
  have hI₁ := isMSpace_dualMultirel hP; have hD₁ := isMSpace_dualMultirel hG
  have hI₂ := isMSpace_dualMultirel hF; have hD₂ := isMSpace_dualMultirel hH
  rw [isESLataSpace_iff_isESLataTuple_of_isMSpace S _ _ _ _ hI₁ hD₁ hI₂ hD₂,
    isESLataTuple_def, isESLataTuple_def,
    ← isSLataSpace_iff_galoisConnection_of_isMSpace S _ _ hI₁ hD₁, ← prop_3_2_iff hP hG,
    ← isSLataSpace_iff_galoisConnection_of_isMSpace S _ _ hI₂ hD₂, ← prop_3_2_iff hF hH]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (dualMultirel_inf_iff hG hF hD₁ hI₂) (dualMultirel_inf_iff hH hP hD₂ hI₁)

/-- Dual E-SLata-space of an E-SLata `E : ESLata A`. -/
@[expose] def ESLata.dualESLataSpace {A : Type u} [SemilatticeInf A] [OrderTop A] (E : ESLata A) :
    ESLataSpace (SemilatticeSpectrum A) where
  toSSpace := dualSSpace A
  relI₁ := dualMultirel E.P; relD₁ := dualMultirel E.G
  relI₂ := dualMultirel E.F; relD₂ := dualMultirel E.H
  isESLataSpace := (prop_5_3_iff E.monotone_P E.monotone_G E.monotone_F E.monotone_H).mp
    E.isESLataTuple

@[simp] theorem ESLata.dualESLataSpace_toSSpace {A : Type u} [SemilatticeInf A] [OrderTop A]
    (E : ESLata A) : E.dualESLataSpace.toSSpace = dualSSpace A := (rfl)
@[simp] theorem ESLata.dualESLataSpace_relI₁ {A : Type u} [SemilatticeInf A] [OrderTop A]
    (E : ESLata A) : E.dualESLataSpace.relI₁ = dualMultirel E.P := (rfl)
@[simp] theorem ESLata.dualESLataSpace_relD₁ {A : Type u} [SemilatticeInf A] [OrderTop A]
    (E : ESLata A) : E.dualESLataSpace.relD₁ = dualMultirel E.G := (rfl)
@[simp] theorem ESLata.dualESLataSpace_relI₂ {A : Type u} [SemilatticeInf A] [OrderTop A]
    (E : ESLata A) : E.dualESLataSpace.relI₂ = dualMultirel E.F := (rfl)
@[simp] theorem ESLata.dualESLataSpace_relD₂ {A : Type u} [SemilatticeInf A] [OrderTop A]
    (E : ESLata A) : E.dualESLataSpace.relD₂ = dualMultirel E.H := (rfl)

/-! ### E-SLata-relations and the category `ESLataSpCat` -/

/-- A binary relation `T ⊆ X₁ × X₂` is an E-SLata-relation between `M₁` and `M₂` if it is an
SLata-relation for both pairs `(I₁, D₁)` and `(I₂, D₂)`. -/
def IsESLataRelation {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (M₁ : ESLataSpace X₁) (M₂ : ESLataSpace X₂) (T : Set (X₁ × X₂)) : Prop :=
  IsSLataRelation M₁.toSLataSpace₁ M₂.toSLataSpace₁ T ∧
    IsSLataRelation M₁.toSLataSpace₂ M₂.toSLataSpace₂ T

/-- Definitional unfolding of `IsESLataRelation`. -/
theorem isESLataRelation_def {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    (M₁ : ESLataSpace X₁) (M₂ : ESLataSpace X₂) (T : Set (X₁ × X₂)) :
    IsESLataRelation M₁ M₂ T = (IsSLataRelation M₁.toSLataSpace₁ M₂.toSLataSpace₁ T ∧
      IsSLataRelation M₁.toSLataSpace₂ M₂.toSLataSpace₂ T) := (rfl)

/-- Equivalence characterizing `IsESLataRelation`. -/
@[simp] theorem isESLataRelation_iff {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : ESLataSpace X₁} {M₂ : ESLataSpace X₂} {T : Set (X₁ × X₂)} :
    IsESLataRelation M₁ M₂ T ↔ IsSLataRelation M₁.toSLataSpace₁ M₂.toSLataSpace₁ T ∧
      IsSLataRelation M₁.toSLataSpace₂ M₂.toSLataSpace₂ T := Iff.rfl

namespace IsESLataRelation

/-- Forgetful projection from `IsESLataRelation` to `Order.IsMeetRelation`. -/
theorem isMeetRelation {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : ESLataSpace X₁} {M₂ : ESLataSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsESLataRelation M₁ M₂ T) : IsMeetRelation M₁.toSSpace M₂.toSSpace T :=
  (isESLataRelation_iff.mp hT).1.isMeetRelation

private lemma boxHom_op_aux {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : ESLataSpace X₁} {M₂ : ESLataSpace X₂} {T : Set (X₁ × X₂)}
    (hTm : IsMeetRelation M₁.toSSpace M₂.toSSpace T) {R₁ R₂}
    {hR₁ : IsMSpace M₁.toSSpace R₁} {hR₂ : IsMSpace M₂.toSSpace R₂}
    (hMon : IsMonotoneMeetRelation ⟨M₁.toSSpace, R₁, hR₁⟩ ⟨M₂.toSSpace, R₂, hR₂⟩ T)
    {op₁ : M₁.toSSpace.DualSemilattice → M₁.toSSpace.DualSemilattice}
    {op₂ : M₂.toSSpace.DualSemilattice → M₂.toSSpace.DualSemilattice}
    (hop₁ : ∀ V, (op₁ V : Set X₁) = modalOp M₁.toSSpace.subbase R₁ V)
    (hop₂ : ∀ V, (op₂ V : Set X₂) = modalOp M₂.toSSpace.subbase R₂ V)
    (U : M₂.toSSpace.DualSemilattice) :
    hTm.boxHom (op₂ U) = op₁ (hTm.boxHom U) := Subtype.ext <| by
  have h := (isMonotoneMeetRelation_iff.mp hMon).2 U U.2
  rwa [IsMeetRelation.coe_boxHom_apply, hop₂, hop₁, IsMeetRelation.coe_boxHom_apply]

/-- Dual E-SLata morphism `boxOp T : M₂.dualESLata → M₁.dualESLata` induced by an
E-SLata-relation. -/
def boxHom {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : ESLataSpace X₁} {M₂ : ESLataSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsESLataRelation M₁ M₂ T) : ESLataHom M₂.dualESLata M₁.dualESLata :=
  let h₁ := isSLataRelation_iff.mp (isESLataRelation_iff.mp hT).1
  let h₂ := isSLataRelation_iff.mp (isESLataRelation_iff.mp hT).2
  { toInfTopHom := hT.isMeetRelation.boxHom
    map_P' := boxHom_op_aux hT.isMeetRelation h₁.1 M₁.coe_dualESLata_P M₂.coe_dualESLata_P
    map_G' := boxHom_op_aux hT.isMeetRelation h₁.2 M₁.coe_dualESLata_G M₂.coe_dualESLata_G
    map_F' := boxHom_op_aux hT.isMeetRelation h₂.1 M₁.coe_dualESLata_F M₂.coe_dualESLata_F
    map_H' := boxHom_op_aux hT.isMeetRelation h₂.2 M₁.coe_dualESLata_H M₂.coe_dualESLata_H }

@[simp] theorem coe_boxHom_apply {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : ESLataSpace X₁} {M₂ : ESLataSpace X₂} {T : Set (X₁ × X₂)}
    (hT : IsESLataRelation M₁ M₂ T) (U : M₂.toSSpace.DualSemilattice) :
    ((hT.boxHom U : M₁.toSSpace.DualSemilattice) : Set X₁) = boxOp T U :=
  IsMeetRelation.coe_boxHom_apply hT.isMeetRelation U

/-- Two E-SLata-relations with the same dual E-SLata homomorphism `boxHom` are equal. -/
theorem ext {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    {M₁ : ESLataSpace X₁} {M₂ : ESLataSpace X₂} {T₁ T₂ : Set (X₁ × X₂)}
    (h₁ : IsESLataRelation M₁ M₂ T₁) (h₂ : IsESLataRelation M₁ M₂ T₂)
    (h : h₁.boxHom = h₂.boxHom) : T₁ = T₂ :=
  h₁.isMeetRelation.ext h₂.isMeetRelation (congrArg ESLataHom.toInfTopHom h)

/-- The dual specialization relation `Order.dualSpecRel X` is an E-SLata-relation on `M`. -/
theorem dualSpecRel {X : Type*} [TopologicalSpace X] (M : ESLataSpace X) :
    IsESLataRelation M M (Order.dualSpecRel X) :=
  isESLataRelation_iff.mpr
    ⟨IsSLataRelation.dualSpecRel M.toSLataSpace₁, IsSLataRelation.dualSpecRel M.toSLataSpace₂⟩

/-- Composition of E-SLata-relations via `Order.meetRelComp` is again an E-SLata-relation. -/
theorem comp {X₁ X₂ X₃ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    {M₁ : ESLataSpace X₁} {M₂ : ESLataSpace X₂} {M₃ : ESLataSpace X₃}
    {T : Set (X₂ × X₃)} {R : Set (X₁ × X₂)}
    (hT : IsESLataRelation M₂ M₃ T) (hR : IsESLataRelation M₁ M₂ R) :
    IsESLataRelation M₁ M₃ (meetRelComp M₃.toSSpace T R) :=
  isESLataRelation_iff.mpr ⟨(isESLataRelation_iff.mp hT).1.comp (isESLataRelation_iff.mp hR).1,
    (isESLataRelation_iff.mp hT).2.comp (isESLataRelation_iff.mp hR).2⟩

end IsESLataRelation

/-- Category `ESLataSpCat.{u}` of E-SLata-spaces and E-SLata-relations. -/
structure ESLataSpCat : Type (u + 1) where
  /-- Underlying topological space of the E-SLata-space. -/
  carrier : Type u
  /-- Topological space instance on `carrier`. -/
  [topologicalSpace : TopologicalSpace carrier]
  /-- Distinguished E-SLata-space structure on `carrier`. -/
  str : ESLataSpace carrier

namespace ESLataSpCat

instance instCoeSort : CoeSort ESLataSpCat.{u} (Type u) := ⟨carrier⟩
attribute [coe] ESLataSpCat.carrier
instance instTopologicalSpace (X : ESLataSpCat.{u}) : TopologicalSpace X := X.topologicalSpace

/-- Wrap an `ESLataSpace X` into `ESLataSpCat`. -/
@[expose] def of (X : Type u) [TopologicalSpace X] (M : ESLataSpace X) : ESLataSpCat.{u} := ⟨X, M⟩

@[simp] theorem coe_of (X : Type u) [TopologicalSpace X] (M : ESLataSpace X) :
    (of X M : Type u) = X := (rfl)
@[simp] theorem str_of (X : Type u) [TopologicalSpace X] (M : ESLataSpace X) :
    (of X M).str = M := (rfl)

instance instCategory : Category ESLataSpCat.{u} where
  Hom X Y := {T : Set (X × Y) // IsESLataRelation X.str Y.str T}
  id X := ⟨Order.dualSpecRel X, IsESLataRelation.dualSpecRel X.str⟩
  comp R T := ⟨meetRelComp _ T.1 R.1, T.2.comp R.2⟩
  id_comp f := Subtype.ext (meetRelComp_dualSpecRel f.2.isMeetRelation)
  comp_id f := Subtype.ext (dualSpecRel_meetRelComp f.2.isMeetRelation)
  assoc R T W := Subtype.ext
    (meetRelComp_assoc W.2.isMeetRelation T.2.isMeetRelation R.2.isMeetRelation)

/-- Underlying binary relation of a morphism in `ESLataSpCat`. -/
@[expose] def homRel {X Y : ESLataSpCat.{u}} (R : X ⟶ Y) : Set (X × Y) :=
  (R : {T : Set (X × Y) // IsESLataRelation X.str Y.str T}).1

/-- Proof that a morphism in `ESLataSpCat` is an E-SLata-relation. -/
theorem hom_isESLataRelation {X Y : ESLataSpCat.{u}} (R : X ⟶ Y) :
    IsESLataRelation X.str Y.str (homRel R) :=
  (R : {T : Set (X × Y) // IsESLataRelation X.str Y.str T}).2

/-- Construct a morphism in `ESLataSpCat` from an E-SLata-relation. -/
@[expose] def homMk {X Y : ESLataSpCat.{u}} (T : Set (X × Y))
    (hT : IsESLataRelation X.str Y.str T) : X ⟶ Y :=
  show {R : Set (X × Y) // IsESLataRelation X.str Y.str R} from ⟨T, hT⟩

/-- Extensionality for morphisms in `ESLataSpCat` via `homRel`. -/
@[ext] theorem hom_ext {X Y : ESLataSpCat.{u}} {R T : X ⟶ Y} (h : homRel R = homRel T) : R = T :=
  Subtype.ext h

@[simp] theorem id_rel (X : ESLataSpCat.{u}) : homRel (𝟙 X) = Order.dualSpecRel X := (rfl)
@[simp] theorem comp_rel {X Y Z : ESLataSpCat.{u}} (R : X ⟶ Y) (T : Y ⟶ Z) :
    homRel (R ≫ T) = meetRelComp Z.str.toSSpace (homRel T) (homRel R) := (rfl)
@[simp] theorem homRel_homMk {X Y : ESLataSpCat.{u}} (T : Set (X × Y))
    (hT : IsESLataRelation X.str Y.str T) : homRel (homMk T hT) = T := (rfl)
theorem homMk_homRel {X Y : ESLataSpCat.{u}} (R : X ⟶ Y) :
    homMk (homRel R) (hom_isESLataRelation R) = R := (rfl)

end ESLataSpCat

/-! ### Unit, counit, and categorical dual equivalence `ESLataCatᵒᵖ ≌ ESLataSpCat` -/

private lemma betaEquiv_map_aux {A : Type*} [SemilatticeInf A] [OrderTop A]
    {R : Set (SemilatticeSpectrum A × Set (SemilatticeSpectrum A))}
    {f : A → A} (hf : Monotone f) (hR : R = dualMultirel f)
    {op : (dualSSpace A).DualSemilattice → (dualSSpace A).DualSemilattice}
    (hop : ∀ U : (dualSSpace A).DualSemilattice,
      (op U : Set _) = modalOp (dualSSpace A).subbase R U)
    (a : A) : betaOrderIso A (f a) = op (betaOrderIso A a) := Subtype.ext <| by
  subst hR
  rw [coe_betaOrderIso_apply, hop, coe_betaOrderIso_apply, dualSSpace_subbase,
    modalOp_dualMultirel_beta hf a]

/-- Canonical E-SLata isomorphism `E ≃ E.dualESLataSpace.dualESLata` induced by `beta`. -/
noncomputable def ESLata.betaEquiv {A : Type u} [SemilatticeInf A] [OrderTop A] (E : ESLata A) :
    ESLataEquiv E E.dualESLataSpace.dualESLata :=
  let d := E.dualESLataSpace
  { toRelIso := betaOrderIso A
    map_P' := betaEquiv_map_aux E.monotone_P E.dualESLataSpace_relI₁ d.coe_dualESLata_P
    map_G' := betaEquiv_map_aux E.monotone_G E.dualESLataSpace_relD₁ d.coe_dualESLata_G
    map_F' := betaEquiv_map_aux E.monotone_F E.dualESLataSpace_relI₂ d.coe_dualESLata_F
    map_H' := betaEquiv_map_aux E.monotone_H E.dualESLataSpace_relD₂ d.coe_dualESLata_H }

@[simp] theorem ESLata.coe_betaEquiv_apply {A : Type u} [SemilatticeInf A] [OrderTop A]
    (E : ESLata A) (a : A) :
    ((E.betaEquiv a : (dualSSpace A).DualSemilattice) : Set (SemilatticeSpectrum A)) = beta a :=
  coe_betaOrderIso_apply A a

/-- Unit isomorphism `E ≃ E.dualESLataSpace.dualESLata` via `beta`. -/
noncomputable def prop_5_4 {A : Type u} [SemilatticeInf A] [OrderTop A] (E : ESLata A) :
    ESLataEquiv E E.dualESLataSpace.dualESLata := E.betaEquiv

private lemma dualSLataSpace_eq_toSLataSpace₁ {A : Type*} [SemilatticeInf A] [OrderTop A]
    (E : ESLata A) :
    (⟨E.P, E.G, E.gc_PG⟩ : SLata A).dualSLataSpace = E.dualESLataSpace.toSLataSpace₁ := by
  cases E; rfl
private lemma dualSLataSpace_eq_toSLataSpace₂ {A : Type*} [SemilatticeInf A] [OrderTop A]
    (E : ESLata A) :
    (⟨E.F, E.H, E.gc_FH⟩ : SLata A).dualSLataSpace = E.dualESLataSpace.toSLataSpace₂ := by
  cases E; rfl

/-- An `InfTopHom` commutes with `P`, `G`, `F`, `H` iff its dual relation `Order.dualHomRel h`
is an E-SLata-relation between the dual E-SLata-spaces. -/
theorem eslataHom_iff_isESLataRelation_dualHomRel {A₁ A₂ : Type*}
    [SemilatticeInf A₁] [OrderTop A₁] [SemilatticeInf A₂] [OrderTop A₂]
    (E₁ : ESLata A₁) (E₂ : ESLata A₂) (h : InfTopHom A₁ A₂) :
    ((∀ a : A₁, h (E₁.P a) = E₂.P (h a)) ∧ (∀ a : A₁, h (E₁.G a) = E₂.G (h a)) ∧
     (∀ a : A₁, h (E₁.F a) = E₂.F (h a)) ∧ (∀ a : A₁, h (E₁.H a) = E₂.H (h a))) ↔
      IsESLataRelation E₂.dualESLataSpace E₁.dualESLataSpace (dualHomRel h) := by
  rw [isESLataRelation_iff, ← dualSLataSpace_eq_toSLataSpace₁ E₁,
    ← dualSLataSpace_eq_toSLataSpace₁ E₂, ← dualSLataSpace_eq_toSLataSpace₂ E₁,
    ← dualSLataSpace_eq_toSLataSpace₂ E₂,
    ← slataHom_iff_isSLataRelation_dualHomRel ⟨E₁.P, E₁.G, E₁.gc_PG⟩ ⟨E₂.P, E₂.G, E₂.gc_PG⟩ h,
    ← slataHom_iff_isSLataRelation_dualHomRel ⟨E₁.F, E₁.H, E₁.gc_FH⟩ ⟨E₂.F, E₂.H, E₂.gc_FH⟩ h]
  tauto

theorem dualHomRel_id_eslata {A : Type u} [SemilatticeInf A] [OrderTop A] (E : ESLata A) :
    dualHomRel (ESLataHom.id E).toInfTopHom = Order.dualSpecRel (SemilatticeSpectrum A) := by
  rw [show (ESLataHom.id E).toInfTopHom = InfTopHom.id A from InfTopHom.ext fun _ ↦ by simp]
  exact Order.dualHomRel_id A

theorem dualHomRel_comp_eslata {A₁ A₂ A₃ : Type*} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] [SemilatticeInf A₃] [OrderTop A₃]
    {E₁ : ESLata A₁} {E₂ : ESLata A₂} {E₃ : ESLata A₃}
    (g : ESLataHom E₂ E₃) (f : ESLataHom E₁ E₂) :
    dualHomRel (g.comp f).toInfTopHom =
      meetRelComp (dualSSpace A₁) (dualHomRel f.toInfTopHom) (dualHomRel g.toInfTopHom) := by
  rw [show (g.comp f).toInfTopHom = g.toInfTopHom.comp f.toInfTopHom from
    InfTopHom.ext fun _ ↦ by simp]
  exact Order.dualHomRel_comp g.toInfTopHom f.toInfTopHom

private lemma isMonotoneMeetRelation_counit_aux {X : Type u} [TopologicalSpace X]
    {S : SSpace X} {R : Set (X × Set X)} (hR : IsMSpace S R)
    (op : S.DualSemilattice → S.DualSemilattice) (hop_mono : Monotone op)
    (hop_coe : ∀ u : S.DualSemilattice, (op u : Set X) = modalOp S.subbase R u) :
    IsMonotoneMeetRelation
      ⟨dualSSpace S.DualSemilattice, dualMultirel op, isMSpace_dualMultirel hop_mono⟩
      ⟨S, R, hR⟩ (counitMeetRel S) := by
  refine isMonotoneMeetRelation_iff.mpr ⟨isMeetRelation_counitMeetRel S, fun U hU ↦ ?_⟩
  let u : S.DualSemilattice := ⟨U, hU⟩
  rw [boxOp_counitMeetRel S u, dualSSpace_subbase, modalOp_dualMultirel_beta hop_mono u,
    ← hop_coe u]
  exact boxOp_counitMeetRel S (op u)

private lemma isMonotoneMeetRelation_counitInv_aux {X : Type u} [TopologicalSpace X]
    {S : SSpace X} {R : Set (X × Set X)} (hR : IsMSpace S R)
    (op : S.DualSemilattice → S.DualSemilattice) (hop_mono : Monotone op)
    (hop_coe : ∀ u : S.DualSemilattice, (op u : Set X) = modalOp S.subbase R u) :
    IsMonotoneMeetRelation ⟨S, R, hR⟩
      ⟨dualSSpace S.DualSemilattice, dualMultirel op, isMSpace_dualMultirel hop_mono⟩
      (counitMeetRelInv S) := by
  refine isMonotoneMeetRelation_iff.mpr ⟨isMeetRelation_counitMeetRelInv S, fun V hV ↦ ?_⟩
  rw [dualSSpace_subbase] at hV
  obtain ⟨u, rfl⟩ := mem_subbasicCompls_subbasicOpens_iff.mp hV
  rw [dualSSpace_subbase, modalOp_dualMultirel_beta hop_mono u,
    boxOp_counitMeetRelInv S (op u), boxOp_counitMeetRelInv S u, hop_coe u]

/-- The counit meet-relation `Order.counitMeetRel M.toSSpace` is an E-SLata-relation. -/
theorem isESLataRelation_counitMeetRel {X : Type u} [TopologicalSpace X] (M : ESLataSpace X) :
    IsESLataRelation M.dualESLata.dualESLataSpace M (counitMeetRel M.toSSpace) :=
  let c := @isMonotoneMeetRelation_counit_aux X _ M.toSSpace
  isESLataRelation_iff.mpr
    ⟨isSLataRelation_iff.mpr ⟨c M.isMSpaceI₁ _ M.dualESLata.monotone_P M.coe_dualESLata_P,
       c M.isMSpaceD₁ _ M.dualESLata.monotone_G M.coe_dualESLata_G⟩,
     isSLataRelation_iff.mpr ⟨c M.isMSpaceI₂ _ M.dualESLata.monotone_F M.coe_dualESLata_F,
       c M.isMSpaceD₂ _ M.dualESLata.monotone_H M.coe_dualESLata_H⟩⟩

/-- The inverse counit `Order.counitMeetRelInv M.toSSpace` is an E-SLata-relation. -/
theorem isESLataRelation_counitMeetRelInv {X : Type u} [TopologicalSpace X] (M : ESLataSpace X) :
    IsESLataRelation M M.dualESLata.dualESLataSpace (counitMeetRelInv M.toSSpace) :=
  let c := @isMonotoneMeetRelation_counitInv_aux X _ M.toSSpace
  isESLataRelation_iff.mpr
    ⟨isSLataRelation_iff.mpr ⟨c M.isMSpaceI₁ _ M.dualESLata.monotone_P M.coe_dualESLata_P,
       c M.isMSpaceD₁ _ M.dualESLata.monotone_G M.coe_dualESLata_G⟩,
     isSLataRelation_iff.mpr ⟨c M.isMSpaceI₂ _ M.dualESLata.monotone_F M.coe_dualESLata_F,
       c M.isMSpaceD₂ _ M.dualESLata.monotone_H M.coe_dualESLata_H⟩⟩

/-- Counit isomorphism in `ESLataSpCat` between `M.dualESLata.dualESLataSpace` and `M`. -/
def prop_5_5 {X : Type u} [TopologicalSpace X] (M : ESLataSpace X) :
    ESLataSpCat.of (SemilatticeSpectrum M.toSSpace.DualSemilattice)
      M.dualESLata.dualESLataSpace ≅ ESLataSpCat.of X M where
  hom := ESLataSpCat.homMk (counitMeetRel M.toSSpace) (isESLataRelation_counitMeetRel M)
  inv := ESLataSpCat.homMk (counitMeetRelInv M.toSSpace) (isESLataRelation_counitMeetRelInv M)
  hom_inv_id := ESLataSpCat.hom_ext <| by
    rw [ESLataSpCat.comp_rel, ESLataSpCat.id_rel]
    dsimp only [ESLataSpCat.homRel, ESLataSpCat.homMk]; exact counitMeetRelInv_comp M.toSSpace
  inv_hom_id := ESLataSpCat.hom_ext <| by
    rw [ESLataSpCat.comp_rel, ESLataSpCat.id_rel]
    dsimp only [ESLataSpCat.homRel, ESLataSpCat.homMk]; exact counitMeetRel_comp_inv M.toSSpace

/-- Contravariant spectral functor `ESLataCat.{u}ᵒᵖ ⥤ ESLataSpCat.{u}` sending `E` to
`E.dualESLataSpace` and `h` to `Order.dualHomRel h.toInfTopHom`. -/
def ESLataCat.toESLataSpCat : ESLataCat.{u}ᵒᵖ ⥤ ESLataSpCat.{u} where
  obj A := ESLataSpCat.of (SemilatticeSpectrum A.unop) A.unop.str.dualESLataSpace
  map h := let f := ConcreteCategory.hom (C := ESLataCat) h.unop
    ESLataSpCat.homMk (dualHomRel f.toInfTopHom)
      ((eslataHom_iff_isESLataRelation_dualHomRel _ _ f.toInfTopHom).mp
        ⟨f.map_P, f.map_G, f.map_F, f.map_H⟩)
  map_id A := ESLataSpCat.hom_ext (by
    rw [ESLataSpCat.id_rel]; dsimp only [ESLataSpCat.homRel, ESLataSpCat.homMk]
    rw [CategoryTheory.unop_id, show ConcreteCategory.hom (C := ESLataCat) (𝟙 A.unop) =
      ESLataHom.id A.unop.str from ESLataHom.ext fun _ ↦ by simp]
    exact dualHomRel_id_eslata A.unop.str)
  map_comp f g := ESLataSpCat.hom_ext (by
    rw [ESLataSpCat.comp_rel]; dsimp only [ESLataSpCat.homRel, ESLataSpCat.homMk]
    rw [CategoryTheory.unop_comp, show ConcreteCategory.hom (C := ESLataCat) (g.unop ≫ f.unop) =
      (ConcreteCategory.hom (C := ESLataCat) f.unop).comp
        (ConcreteCategory.hom (C := ESLataCat) g.unop) from ESLataHom.ext fun _ ↦ by simp]
    exact dualHomRel_comp_eslata (ConcreteCategory.hom (C := ESLataCat) f.unop)
      (ConcreteCategory.hom (C := ESLataCat) g.unop))

/-- Contravariant functor `ESLataSpCat.{u} ⥤ ESLataCat.{u}ᵒᵖ` sending `X` to `X.str.dualESLata`
and `T` to `boxHom T`. -/
def ESLataSpCat.toESLataCat : ESLataSpCat.{u} ⥤ ESLataCat.{u}ᵒᵖ where
  obj X := Opposite.op (ESLataCat.of X.str.dualESLata)
  map T := Quiver.Hom.op (ESLataCat.ofHom (ESLataSpCat.hom_isESLataRelation T).boxHom)
  map_id X := by
    apply Quiver.Hom.unop_inj; rw [CategoryTheory.unop_id, Quiver.Hom.unop_op]
    apply ConcreteCategory.hom_ext; intro U; let U' : X.str.toSSpace.DualSemilattice := U
    have h1 : (((ESLataSpCat.hom_isESLataRelation (𝟙 X)).boxHom U' :
        X.str.toSSpace.DualSemilattice) : Set X) = boxOp (Order.dualSpecRel X) U' := by
      rw [IsESLataRelation.coe_boxHom_apply, ESLataSpCat.id_rel]
    rw [ConcreteCategory.hom_ofHom, ConcreteCategory.id_apply]
    exact Subtype.ext (h1.trans (boxOp_dualSpecRel X.str.toSSpace U'.2))
  map_comp {X Y Z} R T := by
    apply Quiver.Hom.unop_inj
    rw [CategoryTheory.unop_comp, Quiver.Hom.unop_op, Quiver.Hom.unop_op, Quiver.Hom.unop_op]
    apply ConcreteCategory.hom_ext; intro U; let U' : Z.str.toSSpace.DualSemilattice := U
    have h1 : (((ESLataSpCat.hom_isESLataRelation (R ≫ T)).boxHom U' :
        X.str.toSSpace.DualSemilattice) : Set X) =
        boxOp (meetRelComp Z.str.toSSpace (ESLataSpCat.homRel T) (ESLataSpCat.homRel R)) U' := by
      rw [IsESLataRelation.coe_boxHom_apply, ESLataSpCat.comp_rel]
    have h2 : (((ESLataSpCat.hom_isESLataRelation R).boxHom
        ((ESLataSpCat.hom_isESLataRelation T).boxHom U') : X.str.toSSpace.DualSemilattice) :
        Set X) = boxOp (ESLataSpCat.homRel R) (boxOp (ESLataSpCat.homRel T) U') := by
      rw [IsESLataRelation.coe_boxHom_apply, IsESLataRelation.coe_boxHom_apply]
    rw [ConcreteCategory.hom_ofHom, ConcreteCategory.comp_apply,
      ConcreteCategory.hom_ofHom, ConcreteCategory.hom_ofHom]
    exact Subtype.ext (h1.trans ((boxOp_meetRelComp Z.str.toSSpace
      (ESLataSpCat.homRel T) (ESLataSpCat.homRel R) U'.2).trans h2.symm))

private noncomputable def eslataCatIsoOfEquiv {A₁ A₂ : Type u} [SemilatticeInf A₁] [OrderTop A₁]
    [SemilatticeInf A₂] [OrderTop A₂] {E₁ : ESLata A₁} {E₂ : ESLata A₂}
    (e : ESLataEquiv E₁ E₂) : ESLataCat.of E₁ ≅ ESLataCat.of E₂ where
  hom := ESLataCat.ofHom e.toESLataHom
  inv := ESLataCat.ofHom e.symm.toESLataHom
  hom_inv_id := by apply ConcreteCategory.hom_ext; intro x; simp [ConcreteCategory.hom_ofHom]
  inv_hom_id := by apply ConcreteCategory.hom_ext; intro y; simp [ConcreteCategory.hom_ofHom]

/-- Unit natural isomorphism `𝟭 ESLataCatᵒᵖ ≅ toESLataSpCat ⋙ toESLataCat` induced by
`ESLata.betaEquiv`. -/
noncomputable def eslataDualityUnit :
    𝟭 ESLataCat.{u}ᵒᵖ ≅ ESLataCat.toESLataSpCat.{u} ⋙ ESLataSpCat.toESLataCat.{u} :=
  NatIso.ofComponents (fun A ↦ (eslataCatIsoOfEquiv A.unop.str.betaEquiv).op.symm)
    fun {A B} h ↦ by
      apply Quiver.Hom.unop_inj
      simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
        ESLataCat.toESLataSpCat, ESLataSpCat.toESLataCat, ESLataSpCat.of, Opposite.unop_op,
        CategoryTheory.unop_comp, Iso.symm_hom, Iso.op_inv, Quiver.Hom.unop_op,
        eslataCatIsoOfEquiv]
      apply ConcreteCategory.hom_ext; intro U
      let U' : B.unop.str.dualESLataSpace.toSSpace.DualSemilattice := U
      let f : ESLataHom B.unop.str A.unop.str := ConcreteCategory.hom (C := ESLataCat) h.unop
      have hRel : IsESLataRelation A.unop.str.dualESLataSpace B.unop.str.dualESLataSpace
          (dualHomRel f.toInfTopHom) :=
        (eslataHom_iff_isESLataRelation_dualHomRel B.unop.str A.unop.str f.toInfTopHom).mp
          ⟨f.map_P, f.map_G, f.map_F, f.map_H⟩
      rw [ConcreteCategory.comp_apply, ConcreteCategory.hom_ofHom, ConcreteCategory.comp_apply,
        ConcreteCategory.hom_ofHom, ConcreteCategory.hom_ofHom,
        ESLataEquiv.toESLataHom_apply, ESLataEquiv.toESLataHom_apply]
      apply beta_injective
      have h1 : ((hRel.boxHom U' : A.unop.str.dualESLataSpace.toSSpace.DualSemilattice) :
          Set (SemilatticeSpectrum A.unop)) = boxOp (dualHomRel f.toInfTopHom) U' :=
        IsESLataRelation.coe_boxHom_apply hRel U'
      rw [← ESLataHom.coe_toInfTopHom f, ← boxOp_dualHomRel_beta,
        ← ESLata.coe_betaEquiv_apply B.unop.str, ESLataEquiv.apply_symm_apply,
        ← ESLata.coe_betaEquiv_apply A.unop.str, ESLataEquiv.apply_symm_apply]
      exact h1.symm

/-- Counit natural isomorphism `toESLataCat ⋙ toESLataSpCat ≅ 𝟭 ESLataSpCat` induced by
`Order.counitMeetRel`. -/
def eslataDualityCounit :
    ESLataSpCat.toESLataCat.{u} ⋙ ESLataCat.toESLataSpCat.{u} ≅ 𝟭 ESLataSpCat.{u} :=
  NatIso.ofComponents (fun X ↦ prop_5_5 X.str) fun {X Y} T ↦ ESLataSpCat.hom_ext (by
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map,
      ESLataCat.toESLataSpCat, ESLataSpCat.toESLataCat, ESLataSpCat.of, prop_5_5,
      Quiver.Hom.unop_op]
    rw [ESLataSpCat.comp_rel, ESLataSpCat.comp_rel, ESLataSpCat.homRel_homMk,
      ESLataSpCat.homRel_homMk, ESLataSpCat.homRel_homMk, ConcreteCategory.hom_ofHom]
    exact ((isMeetRelation_counitMeetRel Y.str.toSSpace).comp
      (isMeetRelation_dualHomRel (ESLataSpCat.hom_isESLataRelation T).boxHom.toInfTopHom)).ext
      ((ESLataSpCat.hom_isESLataRelation T).isMeetRelation.comp
        (isMeetRelation_counitMeetRel X.str.toSSpace))
      (InfTopHom.ext fun U ↦ Subtype.ext <| by
        let U' : Y.str.toSSpace.DualSemilattice := U
        rw [IsMeetRelation.coe_boxHom_apply, IsMeetRelation.coe_boxHom_apply,
          boxOp_meetRelComp _ _ _ U'.2, boxOp_meetRelComp _ _ _ U'.2, boxOp_counitMeetRel,
          boxOp_dualHomRel_beta, ESLataHom.coe_toInfTopHom,
          ← IsESLataRelation.coe_boxHom_apply (ESLataSpCat.hom_isESLataRelation T) U',
          boxOp_counitMeetRel]))

/-- Categorical dual equivalence `ESLataCat.{u}ᵒᵖ ≌ ESLataSpCat.{u}` between E-SLatas and
E-SLata-spaces. -/
noncomputable def eslataDuality : ESLataCat.{u}ᵒᵖ ≌ ESLataSpCat.{u} :=
  CategoryTheory.Equivalence.mk ESLataCat.toESLataSpCat ESLataSpCat.toESLataCat
    eslataDualityUnit eslataDualityCounit

/-- Categorical dual equivalence between `ESLataCat` and `ESLataSpCat`. -/
noncomputable def theorem_5_1 : ESLataCat.{u}ᵒᵖ ≌ ESLataSpCat.{u} := eslataDuality

/-! ### Instantiation and non-vacuity on the nine-element E-SLata -/

/-- Dual E-SLata-space of the 9-element E-SLata `fig1ESLata`. -/
def fig1DualESLataSpace : ESLataSpace (SemilatticeSpectrum Fig1Carrier) :=
  fig1ESLata.dualESLataSpace

/-- Canonical E-SLata isomorphism between `fig1ESLata` and the double dual
`fig1DualESLataSpace.dualESLata`. -/
noncomputable def fig1DualESLataEquiv : ESLataEquiv fig1ESLata fig1DualESLataSpace.dualESLata :=
  fig1ESLata.betaEquiv

/-- Non-vacuity witness: `ESLataSpCat.{0}` contains an E-SLata-space with nonempty carrier,
witnessed by `fig1DualESLataSpace`. -/
theorem exists_nonempty_eslataSpace : ∃ X : ESLataSpCat.{0}, Nonempty X := by
  refine ⟨ESLataSpCat.of (SemilatticeSpectrum Fig1Carrier) fig1DualESLataSpace, ?_⟩
  have hne : ¬ fig1One ≤ fig1Zero := by rw [fig1One_def, fig1Zero_def]; decide
  obtain ⟨P, hP, _, _⟩ := exists_infIrred_pfilter_separating hne
  exact ⟨SemilatticeSpectrum.mk P hP⟩

end Papers.arxiv_2412_02063
