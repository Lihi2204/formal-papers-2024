module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan M. Keith, "The pseudometric
   topology induced by upper asymptotic density", arXiv:2410.06559 (v1),
   https://arxiv.org/abs/2410.06559v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.BooleanAlgebra.Quotient
public import Papers.arxiv_2410_06559.SetFunctions
public import Papers.arxiv_2410_06559.UpperDensityCompleteness

import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Asymptotic Density Quotient Space, Conjugate Pair Bridge, and Mekler's AP0 Property

This module formalizes the conjugate set-function structure of upper and lower asymptotic natural
density on $\mathcal{P}(\mathbb{N})$, the separation-quotient completeness transfer for pseudometric
subspaces, the metric and Boolean quotient space $\mathcal{P}(\mathbb{N}) / d$ together with the
closed complete subspace $\mathcal{D} / d$ and well-defined quotient densities $\nu^+$ and $\nu^-$,
and Mekler's AP0 property on $\mathcal{D}$ and $\mathcal{D} / d$ from Jonathan M. Keith, *The
pseudometric topology induced by upper asymptotic density* (`arXiv:2410.06559`).

## Main declarations

* `ProbabilityTheory.upperDensitySetFun`, `ProbabilityTheory.lowerDensitySetFun`,
  `ProbabilityTheory.instIsConjugateSetFunPairUpperLowerDensity`,
  `ProbabilityTheory.upperDensitySetFun_eq_lowerDensitySetFun_iff`,
  `ProbabilityTheory.UpperDensitySpace.orderIsoSymmDiffSpace`,
  `ProbabilityTheory.UpperDensitySpace.isometryEquivSymmDiffSpace`: upper and lower asymptotic
  densities as a conjugate set-function pair on `(⊤ : BooleanSubalgebra (Set ℕ))`, coincidence on
  $\mathcal{D}$, and order/isometric equivalence between `UpperDensitySpace` and
  `MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun`.
* `SeparationQuotient.isComplete_image_mk_iff`,
  `SeparationQuotient.completeSpace_image_mk_iff`: a subset of a pseudometric space is complete if
  and only if its image under `SeparationQuotient.mk` is complete.
* `SeparationQuotient.mk_eq_mk_upperDensitySpace`,
  `ProbabilityTheory.UpperDensitySpace.nullIdeal`,
  `ProbabilityTheory.UpperDensitySpace.instBooleanAlgebraSeparationQuotient`,
  `ProbabilityTheory.UpperDensitySpace.quotientOrderIsoBooleanQuotient`,
  `ProbabilityTheory.UpperDensitySpace.mk_le_mk_iff`,
  `ProbabilityTheory.UpperDensitySpace.mkBoundedLatticeHom`,
  `ProbabilityTheory.UpperDensitySpace.quotComplIsometryEquiv`: the metric and Boolean algebra
  structure on $\mathcal{P}(\mathbb{N}) / d$ (`SeparationQuotient UpperDensitySpace`) and its order
  isomorphism with the Boolean quotient modulo the null-density ideal.
* `ProbabilityTheory.quotUpperDensity`, `ProbabilityTheory.quotLowerDensity`,
  `ProbabilityTheory.asymptoticDensityQuotient`,
  `ProbabilityTheory.mk_mem_asymptoticDensityQuotient_iff`,
  `ProbabilityTheory.preimage_mk_asymptoticDensityQuotient`,
  `ProbabilityTheory.mem_asymptoticDensityQuotient_iff_lower_eq_upper`,
  `ProbabilityTheory.isClosed_asymptoticDensityQuotient`,
  `ProbabilityTheory.instCompleteSpaceAsymptoticDensityQuotient`: well-defined $1$-Lipschitz upper
  and lower densities on $\mathcal{P}(\mathbb{N}) / d$, saturation and coincidence characterization
  of $\mathcal{D} / d$, and closedness and completeness of $\mathcal{D} / d$.
* `ProbabilityTheory.exists_mem_asymptoticDensitySet_ap0`,
  `ProbabilityTheory.exists_mem_asymptoticDensityQuotient_ap0`: Mekler's AP0 property for monotone
  sequences in $\mathcal{D}$ and in $\mathcal{D} / d$.

## Source correspondence

Corresponds to `Keith_2024.tex`:
* Section 1, AP0 property (lines 129–130, 159–160):
  `ProbabilityTheory.exists_mem_asymptoticDensitySet_ap0`,
  `ProbabilityTheory.exists_mem_asymptoticDensityQuotient_ap0`.
* Section 1, quotient spaces $\mathcal{P}(\mathbb{N}) / d$ and $\mathcal{D} / d$, Boolean quotient,
  partial order, and well-defined $\nu^+, \nu^-$ (lines 131–161):
  `SeparationQuotient.mk_eq_mk_upperDensitySpace`,
  `ProbabilityTheory.UpperDensitySpace.nullIdeal`,
  `ProbabilityTheory.UpperDensitySpace.instBooleanAlgebraSeparationQuotient`,
  `ProbabilityTheory.UpperDensitySpace.quotientOrderIsoBooleanQuotient`,
  `ProbabilityTheory.UpperDensitySpace.mk_le_mk_iff`,
  `ProbabilityTheory.UpperDensitySpace.mkBoundedLatticeHom`,
  `ProbabilityTheory.UpperDensitySpace.quotComplIsometryEquiv`,
  `ProbabilityTheory.quotUpperDensity`, `ProbabilityTheory.quotLowerDensity`,
  `ProbabilityTheory.asymptoticDensityQuotient`,
  `ProbabilityTheory.mk_mem_asymptoticDensityQuotient_iff`,
  `ProbabilityTheory.preimage_mk_asymptoticDensityQuotient`,
  `ProbabilityTheory.mem_asymptoticDensityQuotient_iff_lower_eq_upper`,
  `ProbabilityTheory.isClosed_asymptoticDensityQuotient`,
  `ProbabilityTheory.instCompleteSpaceAsymptoticDensityQuotient`.
* Section 3, $(\nu^+, \nu^-)$ conjugate pair and coincidence on $\mathcal{D}$ (line 278):
  `ProbabilityTheory.upperDensitySetFun`, `ProbabilityTheory.lowerDensitySetFun`,
  `ProbabilityTheory.instIsConjugateSetFunPairUpperLowerDensity`,
  `ProbabilityTheory.upperDensitySetFun_eq_lowerDensitySetFun_iff`,
  `ProbabilityTheory.upperDensitySetFun_eq_setAsymptoticDensity_of_mem`,
  `ProbabilityTheory.lowerDensitySetFun_eq_setAsymptoticDensity_of_mem`,
  `ProbabilityTheory.UpperDensitySpace.orderIsoSymmDiffSpace`,
  `ProbabilityTheory.UpperDensitySpace.isometryEquivSymmDiffSpace`.
* Section 3, subspace completeness under the separation quotient map (line 305):
  `SeparationQuotient.isComplete_image_mk_iff`,
  `SeparationQuotient.completeSpace_image_mk_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology symmDiff

/-! ### Part 1: Pseudometric subspace completeness under the separation quotient map -/

namespace SeparationQuotient

section SubspaceCompleteness

variable {α : Type*} [PseudoMetricSpace α] {S : Set α}

/-- The image of a subset `S` of a pseudometric space under `SeparationQuotient.mk` is complete if
and only if `S` is complete. -/
@[simp, grind =]
theorem isComplete_image_mk_iff : IsComplete (SeparationQuotient.mk '' S) ↔ IsComplete S :=
  SeparationQuotient.isUniformInducing_mk.isComplete_iff

/-- The image subtype `SeparationQuotient.mk '' S` of a subset `S` of a pseudometric space is a
complete space if and only if `S` is a complete space. -/
theorem completeSpace_image_mk_iff :
    CompleteSpace (SeparationQuotient.mk '' S) ↔ CompleteSpace S := by
  rw [completeSpace_coe_iff_isComplete, completeSpace_coe_iff_isComplete, isComplete_image_mk_iff]

end SubspaceCompleteness

end SeparationQuotient

namespace ProbabilityTheory

/-! ### Part 2: Conjugate pair $(\nu^+, \nu^-)$ on $\mathcal{P}(\mathbb{N})$ and isometric bridge -/

section ConjugatePairAndBridge

/-- Upper asymptotic natural density $\nu^+$ viewed as a set function on the full power-set Boolean
subalgebra `(⊤ : BooleanSubalgebra (Set ℕ))`. -/
noncomputable def upperDensitySetFun (A : (⊤ : BooleanSubalgebra (Set ℕ))) : ℝ :=
  Dynamics.upperNaturalDensity (A : Set ℕ)

/-- Unfolding formula for `ProbabilityTheory.upperDensitySetFun`. -/
lemma upperDensitySetFun_def :
    upperDensitySetFun =
      fun A : (⊤ : BooleanSubalgebra (Set ℕ)) ↦ Dynamics.upperNaturalDensity (A : Set ℕ) := rfl

@[simp, grind =]
lemma upperDensitySetFun_apply (A : (⊤ : BooleanSubalgebra (Set ℕ))) :
    upperDensitySetFun A = Dynamics.upperNaturalDensity (A : Set ℕ) := rfl

/-- Lower asymptotic natural density $\nu^-$ viewed as a set function on the full power-set Boolean
subalgebra `(⊤ : BooleanSubalgebra (Set ℕ))`. -/
noncomputable def lowerDensitySetFun (A : (⊤ : BooleanSubalgebra (Set ℕ))) : ℝ :=
  lowerAsymptoticDensity (A : Set ℕ)

/-- Unfolding formula for `ProbabilityTheory.lowerDensitySetFun`. -/
lemma lowerDensitySetFun_def :
    lowerDensitySetFun =
      fun A : (⊤ : BooleanSubalgebra (Set ℕ)) ↦ lowerAsymptoticDensity (A : Set ℕ) := rfl

@[simp, grind =]
lemma lowerDensitySetFun_apply (A : (⊤ : BooleanSubalgebra (Set ℕ))) :
    lowerDensitySetFun A = lowerAsymptoticDensity (A : Set ℕ) := rfl

/-- Co-subadditivity of lower asymptotic density with respect to upper asymptotic density: if
$A \subseteq B \cup C$, then $\nu^-(A) \le \nu^-(B) + \nu^+(C)$. -/
theorem lowerAsymptoticDensity_le_add_upperNaturalDensity {A B C : Set ℕ} (h : A ⊆ B ∪ C) :
    lowerAsymptoticDensity A ≤ lowerAsymptoticDensity B + Dynamics.upperNaturalDensity C := by
  have hcompl : Bᶜ ⊆ Aᶜ ∪ C := fun n hnB ↦ by
    by_cases hnA : n ∈ A
    · exact Or.inr ((h hnA).resolve_left hnB)
    · exact Or.inl hnA
  have hle : Dynamics.upperNaturalDensity Bᶜ ≤
      Dynamics.upperNaturalDensity Aᶜ + Dynamics.upperNaturalDensity C :=
    (Dynamics.upperNaturalDensity_mono hcompl).trans (upperNaturalDensity_union_le Aᶜ C)
  linarith [upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity A,
    upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity B]

/-- Co-superadditivity of upper asymptotic density with respect to lower asymptotic density: if
$B$ and $C$ are disjoint and $B \cup C \subseteq A$, then $\nu^+(B) + \nu^-(C) \le \nu^+(A)$. -/
theorem upperNaturalDensity_add_lowerAsymptoticDensity_le {A B C : Set ℕ}
    (hdisj : Disjoint B C) (hle : B ∪ C ⊆ A) :
    Dynamics.upperNaturalDensity B + lowerAsymptoticDensity C ≤ Dynamics.upperNaturalDensity A := by
  let w : ℕ → ℝ := fun n ↦ natInitialDensity B n + 1
  let m : ℕ → ℝ := fun _ ↦ -1
  have hwm : natInitialDensity B = w + m := by
    funext n
    dsimp [w, m]
    ring
  have hw_ge : Filter.IsBoundedUnder (· ≥ ·) atTop w :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦ by dsimp [w]; linarith [natInitialDensity_nonneg B n]⟩
  have hw_le : Filter.IsBoundedUnder (· ≤ ·) atTop w :=
    Filter.isBoundedUnder_of ⟨2, fun n ↦ by dsimp [w]; linarith [natInitialDensity_le_one B n]⟩
  have hw_cob : Filter.IsCoboundedUnder (· ≤ ·) atTop w :=
    Filter.isCoboundedUnder_le_of_le atTop (x := 0) fun n ↦ by
      dsimp [w]
      linarith [natInitialDensity_nonneg B n]
  have hm_tendsto : Tendsto m atTop (𝓝 (-1 : ℝ)) := tendsto_const_nhds
  have hstep1 : Filter.limsup (natInitialDensity B) atTop ≤ Filter.limsup w atTop + (-1) := by
    calc Filter.limsup (natInitialDensity B) atTop
        = Filter.limsup (w + m) atTop := by rw [hwm]
      _ ≤ Filter.limsup w atTop + Filter.limsup m atTop :=
          limsup_add_le hw_ge hw_le hm_tendsto.isCoboundedUnder_le hm_tendsto.isBoundedUnder_le
      _ = Filter.limsup w atTop + (-1) := by rw [hm_tendsto.limsup_eq]
  have hev : w ≤ᶠ[atTop] natInitialDensity A + natInitialDensity Cᶜ := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hcompl := natInitialDensity_compl (B := C) hn
    have hunion := natInitialDensity_union_disjoint hdisj n
    have hmono := natInitialDensity_mono_set hle n
    dsimp [w]
    linarith
  have hstep2 : Filter.limsup w atTop ≤
      Filter.limsup (natInitialDensity A) atTop + Filter.limsup (natInitialDensity Cᶜ) atTop := by
    calc Filter.limsup w atTop
        ≤ Filter.limsup (natInitialDensity A + natInitialDensity Cᶜ) atTop :=
          Filter.limsup_le_limsup hev hw_cob
            (Filter.isBoundedUnder_le_add (isBoundedUnder_le_natInitialDensity A)
              (isBoundedUnder_le_natInitialDensity Cᶜ))
      _ ≤ Filter.limsup (natInitialDensity A) atTop +
            Filter.limsup (natInitialDensity Cᶜ) atTop :=
          limsup_add_le (isBoundedUnder_ge_natInitialDensity A)
            (isBoundedUnder_le_natInitialDensity A) (isCoboundedUnder_le_natInitialDensity Cᶜ)
            (isBoundedUnder_le_natInitialDensity Cᶜ)
  rw [← upperNaturalDensity_eq_limsup_natInitialDensity] at hstep1 hstep2
  rw [← upperNaturalDensity_eq_limsup_natInitialDensity,
    upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity] at hstep2
  linarith

/-- `upperDensitySetFun` is a subadditive set function on `(⊤ : BooleanSubalgebra (Set ℕ))`. -/
instance instIsSubadditiveSetFunUpperDensity :
    MeasureTheory.IsSubadditiveSetFun (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun := by
  rw [MeasureTheory.isSubadditiveSetFun_iff]
  refine ⟨by simp, fun A ↦ ⟨Dynamics.upperNaturalDensity_nonneg _,
    Dynamics.upperNaturalDensity_le_one _⟩, fun {A B C} hle ↦ ?_⟩
  exact (Dynamics.upperNaturalDensity_mono hle).trans (upperNaturalDensity_union_le _ _)

/-- `lowerDensitySetFun` is a superadditive set function on `(⊤ : BooleanSubalgebra (Set ℕ))`. -/
instance instIsSuperadditiveSetFunLowerDensity :
    MeasureTheory.IsSuperadditiveSetFun (⊤ : BooleanSubalgebra (Set ℕ)) lowerDensitySetFun := by
  rw [MeasureTheory.isSuperadditiveSetFun_iff]
  refine ⟨by simp, fun A ↦ ⟨lowerAsymptoticDensity_nonneg _, lowerAsymptoticDensity_le_one _⟩,
    fun {A B C} hdisj hle ↦ ?_⟩
  have hdisj_set : Disjoint (B : Set ℕ) (C : Set ℕ) := by
    rw [disjoint_iff] at hdisj ⊢
    exact congrArg Subtype.val hdisj
  exact (lowerAsymptoticDensity_union_ge_of_disjoint hdisj_set).trans
    (lowerAsymptoticDensity_mono hle)

/-- `lowerDensitySetFun` is co-subadditive with respect to `upperDensitySetFun` on
`(⊤ : BooleanSubalgebra (Set ℕ))`. -/
instance instIsCoSubadditiveSetFunLowerUpperDensity :
    MeasureTheory.IsCoSubadditiveSetFun (⊤ : BooleanSubalgebra (Set ℕ))
      lowerDensitySetFun upperDensitySetFun := by
  rw [MeasureTheory.isCoSubadditiveSetFun_iff]
  exact ⟨fun A ↦ ⟨lowerAsymptoticDensity_nonneg _, lowerAsymptoticDensity_le_one _⟩,
    fun hle ↦ lowerAsymptoticDensity_le_add_upperNaturalDensity hle⟩

/-- `upperDensitySetFun` is co-superadditive with respect to `lowerDensitySetFun` on
`(⊤ : BooleanSubalgebra (Set ℕ))`. -/
instance instIsCoSuperadditiveSetFunUpperLowerDensity :
    MeasureTheory.IsCoSuperadditiveSetFun (⊤ : BooleanSubalgebra (Set ℕ))
      upperDensitySetFun lowerDensitySetFun := by
  rw [MeasureTheory.isCoSuperadditiveSetFun_iff]
  refine ⟨fun A ↦ ⟨Dynamics.upperNaturalDensity_nonneg _, Dynamics.upperNaturalDensity_le_one _⟩,
    fun {A B C} hdisj hle ↦ ?_⟩
  have hdisj_set : Disjoint (B : Set ℕ) (C : Set ℕ) := by
    rw [disjoint_iff] at hdisj ⊢
    exact congrArg Subtype.val hdisj
  exact upperNaturalDensity_add_lowerAsymptoticDensity_le hdisj_set hle

/-- Upper and lower asymptotic natural densities form a conjugate set-function pair on
`(⊤ : BooleanSubalgebra (Set ℕ))`. -/
instance instIsConjugateSetFunPairUpperLowerDensity :
    MeasureTheory.IsConjugateSetFunPair (⊤ : BooleanSubalgebra (Set ℕ))
      upperDensitySetFun lowerDensitySetFun where
  toIsSubadditiveSetFun := inferInstance
  toIsSuperadditiveSetFun := inferInstance
  toIsCoSubadditiveSetFun := inferInstance
  toIsCoSuperadditiveSetFun := inferInstance
  map_top_upper := by simp
  map_top_lower := by simp

/-- Upper and lower asymptotic density set functions agree on an element `A` of
`(⊤ : BooleanSubalgebra (Set ℕ))` if and only if `(A : Set ℕ) ∈ asymptoticDensitySet`. -/
theorem upperDensitySetFun_eq_lowerDensitySetFun_iff (A : (⊤ : BooleanSubalgebra (Set ℕ))) :
    upperDensitySetFun A = lowerDensitySetFun A ↔ (A : Set ℕ) ∈ asymptoticDensitySet := by
  rw [upperDensitySetFun_apply, lowerDensitySetFun_apply,
    mem_asymptoticDensitySet_iff_lower_eq_upper, eq_comm]

/-- On `asymptoticDensitySet`, `upperDensitySetFun` agrees with `setAsymptoticDensity`. -/
theorem upperDensitySetFun_eq_setAsymptoticDensity_of_mem {A : (⊤ : BooleanSubalgebra (Set ℕ))}
    (hA : (A : Set ℕ) ∈ asymptoticDensitySet) :
    upperDensitySetFun A = setAsymptoticDensity (A : Set ℕ) :=
  upperNaturalDensity_eq_setAsymptoticDensity_of_mem hA

/-- On `asymptoticDensitySet`, `lowerDensitySetFun` agrees with `setAsymptoticDensity`. -/
theorem lowerDensitySetFun_eq_setAsymptoticDensity_of_mem {A : (⊤ : BooleanSubalgebra (Set ℕ))}
    (hA : (A : Set ℕ) ∈ asymptoticDensitySet) :
    lowerDensitySetFun A = setAsymptoticDensity (A : Set ℕ) :=
  lowerAsymptoticDensity_eq_setAsymptoticDensity_of_mem hA

namespace UpperDensitySpace

/-- Canonical order isomorphism between `UpperDensitySpace` and
`MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun`. -/
def orderIsoSymmDiffSpace :
    UpperDensitySpace ≃o
      MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun where
  toFun A := MeasureTheory.SymmDiffSpace.ofField ⟨A.toSet, trivial⟩
  invFun B := ofSet (B.toField : Set ℕ)
  left_inv _ := rfl
  right_inv B := by
    cases B with
    | ofField b =>
      cases b
      rfl
  map_rel_iff' := Iff.rfl

/-- Unfolding formula for `UpperDensitySpace.orderIsoSymmDiffSpace`. -/
lemma orderIsoSymmDiffSpace_def :
    (orderIsoSymmDiffSpace :
        UpperDensitySpace →
          MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun) =
      fun A ↦ MeasureTheory.SymmDiffSpace.ofField ⟨A.toSet, trivial⟩ := rfl

@[simp, grind =]
lemma orderIsoSymmDiffSpace_apply (A : UpperDensitySpace) :
    orderIsoSymmDiffSpace A = MeasureTheory.SymmDiffSpace.ofField ⟨A.toSet, trivial⟩ := rfl

@[simp, grind =]
lemma orderIsoSymmDiffSpace_symm_apply
    (B : MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun) :
    orderIsoSymmDiffSpace.symm B = ofSet (B.toField : Set ℕ) := rfl

/-- Canonical isometric equivalence between `UpperDensitySpace` and
`MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun`. -/
noncomputable def isometryEquivSymmDiffSpace :
    UpperDensitySpace ≃ᵢ
      MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun where
  toEquiv := orderIsoSymmDiffSpace.toEquiv
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- Unfolding formula for `UpperDensitySpace.isometryEquivSymmDiffSpace`. -/
lemma isometryEquivSymmDiffSpace_def :
    (isometryEquivSymmDiffSpace :
        UpperDensitySpace →
          MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun) =
      fun A ↦ MeasureTheory.SymmDiffSpace.ofField ⟨A.toSet, trivial⟩ := rfl

@[simp, grind =]
lemma isometryEquivSymmDiffSpace_apply (A : UpperDensitySpace) :
    isometryEquivSymmDiffSpace A = MeasureTheory.SymmDiffSpace.ofField ⟨A.toSet, trivial⟩ := rfl

@[simp, grind =]
lemma isometryEquivSymmDiffSpace_symm_apply
    (B : MeasureTheory.SymmDiffSpace (⊤ : BooleanSubalgebra (Set ℕ)) upperDensitySetFun) :
    isometryEquivSymmDiffSpace.symm B = ofSet (B.toField : Set ℕ) := rfl

end UpperDensitySpace

end ConjugatePairAndBridge

/-! ### Part 3: Quotient space $\mathcal{P}(\mathbb{N}) / d$ and $\mathcal{D} / d$ -/

section DensityQuotient

/-- Two elements of `UpperDensitySpace` have equal classes in
`SeparationQuotient UpperDensitySpace` if and only if their symmetric difference has upper natural
density zero. -/
@[simp high, grind =]
theorem _root_.SeparationQuotient.mk_eq_mk_upperDensitySpace {A B : UpperDensitySpace} :
    SeparationQuotient.mk A = SeparationQuotient.mk B ↔
      Dynamics.upperNaturalDensity (A.toSet ∆ B.toSet) = 0 :=
  SeparationQuotient.mk_eq_mk.trans Metric.inseparable_iff

namespace UpperDensitySpace

@[simp, grind =]
theorem inseparable_iff {A B : UpperDensitySpace} :
    Inseparable A B ↔ Dynamics.upperNaturalDensity (A.toSet ∆ B.toSet) = 0 :=
  Metric.inseparable_iff

/-- The order ideal in `UpperDensitySpace` consisting of subsets of $\mathbb{N}$ of upper natural
density zero. -/
def nullIdeal : Order.Ideal UpperDensitySpace where
  carrier := {A : UpperDensitySpace | Dynamics.upperNaturalDensity A.toSet = 0}
  lower' {_ B} hAB hA := le_antisymm
    ((Dynamics.upperNaturalDensity_mono hAB).trans_eq hA)
    (Dynamics.upperNaturalDensity_nonneg B.toSet)
  nonempty' := ⟨⊥, Dynamics.upperNaturalDensity_empty⟩
  directed' A hA B hB :=
    ⟨A ⊔ B, le_antisymm
      ((upperNaturalDensity_union_le A.toSet B.toSet).trans_eq (by rw [hA, hB, add_zero]))
      (Dynamics.upperNaturalDensity_nonneg _), le_sup_left, le_sup_right⟩

/-- Unfolding formula for `UpperDensitySpace.nullIdeal`. -/
lemma nullIdeal_def :
    (nullIdeal : Set UpperDensitySpace) =
      {A : UpperDensitySpace | Dynamics.upperNaturalDensity A.toSet = 0} := rfl

@[simp, grind =]
lemma mem_nullIdeal_iff {A : UpperDensitySpace} :
    A ∈ nullIdeal ↔ Dynamics.upperNaturalDensity A.toSet = 0 := Iff.rfl

/-- The null-density ideal `UpperDensitySpace.nullIdeal` is a proper ideal (`⊤ ∉ nullIdeal`). -/
theorem isProper_nullIdeal : nullIdeal.IsProper := by
  rw [Order.Ideal.isProper_iff]
  intro h
  have htop : (⊤ : UpperDensitySpace) ∈ (nullIdeal : Set UpperDensitySpace) := by
    rw [h]
    trivial
  simp at htop

/-- Boolean algebra structure on `SeparationQuotient UpperDensitySpace`
($\mathcal{P}(\mathbb{N}) / d$). -/
noncomputable instance instBooleanAlgebraSeparationQuotient :
    BooleanAlgebra (SeparationQuotient UpperDensitySpace) where
  sup := SeparationQuotient.lift₂ (fun A B ↦ SeparationQuotient.mk (A ⊔ B)) fun _ _ _ _ hA hB ↦
    SeparationQuotient.mk_eq_mk_upperDensitySpace.mpr
      (Order.Ideal.symmDiffSetoid_sup (I := nullIdeal)
        (inseparable_iff.mp hA) (inseparable_iff.mp hB))
  inf := SeparationQuotient.lift₂ (fun A B ↦ SeparationQuotient.mk (A ⊓ B)) fun _ _ _ _ hA hB ↦
    SeparationQuotient.mk_eq_mk_upperDensitySpace.mpr
      (Order.Ideal.symmDiffSetoid_inf (I := nullIdeal)
        (inseparable_iff.mp hA) (inseparable_iff.mp hB))
  compl := SeparationQuotient.lift (fun A ↦ SeparationQuotient.mk Aᶜ) fun _ _ hA ↦
    SeparationQuotient.mk_eq_mk_upperDensitySpace.mpr
      (Order.Ideal.symmDiffSetoid_compl (I := nullIdeal) (inseparable_iff.mp hA))
  sdiff := SeparationQuotient.lift₂ (fun A B ↦ SeparationQuotient.mk (A \ B)) fun _ _ _ _ hA hB ↦
    SeparationQuotient.mk_eq_mk_upperDensitySpace.mpr
      (Order.Ideal.symmDiffSetoid_sdiff (I := nullIdeal)
        (inseparable_iff.mp hA) (inseparable_iff.mp hB))
  himp := SeparationQuotient.lift₂ (fun A B ↦ SeparationQuotient.mk (A ⇨ B)) fun _ _ _ _ hA hB ↦
    SeparationQuotient.mk_eq_mk_upperDensitySpace.mpr
      (Order.Ideal.symmDiffSetoid_himp (I := nullIdeal)
        (inseparable_iff.mp hA) (inseparable_iff.mp hB))
  top := SeparationQuotient.mk ⊤
  bot := SeparationQuotient.mk ⊥
  le := SeparationQuotient.lift₂
    (fun A B ↦ Dynamics.upperNaturalDensity (A.toSet \ B.toSet) = 0) fun _ _ _ _ hA hB ↦
      propext (Order.Ideal.mem_iff_of_symmDiff_mem (I := nullIdeal) le_rfl
        (Order.Ideal.symmDiffSetoid_sdiff (I := nullIdeal)
          (inseparable_iff.mp hA) (inseparable_iff.mp hB)))
  le_refl := SeparationQuotient.surjective_mk.forall.mpr fun A ↦
    show A \ A ∈ nullIdeal from (by simp : A \ A = ⊥).symm ▸ nullIdeal.bot_mem
  le_trans := SeparationQuotient.surjective_mk.forall₃.mpr fun A B C hAB hBC ↦
    nullIdeal.lower (sdiff_triangle A B C) (nullIdeal.sup_mem hAB hBC)
  le_antisymm := SeparationQuotient.surjective_mk.forall₂.mpr fun _ _ hAB hBA ↦
    SeparationQuotient.mk_eq_mk_upperDensitySpace.mpr (nullIdeal.sup_mem hAB hBA)
  le_sup_left := SeparationQuotient.surjective_mk.forall₂.mpr fun A B ↦
    show A \ (A ⊔ B) ∈ nullIdeal from (by simp : A \ (A ⊔ B) = ⊥).symm ▸ nullIdeal.bot_mem
  le_sup_right := SeparationQuotient.surjective_mk.forall₂.mpr fun A B ↦
    show B \ (A ⊔ B) ∈ nullIdeal from (by simp : B \ (A ⊔ B) = ⊥).symm ▸ nullIdeal.bot_mem
  sup_le := SeparationQuotient.surjective_mk.forall₃.mpr fun A B C hAC hBC ↦
    show (A ⊔ B) \ C ∈ nullIdeal from
      (sup_sdiff : (A ⊔ B) \ C = A \ C ⊔ B \ C).symm ▸ nullIdeal.sup_mem hAC hBC
  inf_le_left := SeparationQuotient.surjective_mk.forall₂.mpr fun A B ↦
    show (A ⊓ B) \ A ∈ nullIdeal from (by simp : (A ⊓ B) \ A = ⊥).symm ▸ nullIdeal.bot_mem
  inf_le_right := SeparationQuotient.surjective_mk.forall₂.mpr fun A B ↦
    show (A ⊓ B) \ B ∈ nullIdeal from (by simp : (A ⊓ B) \ B = ⊥).symm ▸ nullIdeal.bot_mem
  le_inf := SeparationQuotient.surjective_mk.forall₃.mpr fun A B C hAB hAC ↦
    show A \ (B ⊓ C) ∈ nullIdeal from
      (sdiff_inf : A \ (B ⊓ C) = A \ B ⊔ A \ C).symm ▸ nullIdeal.sup_mem hAB hAC
  le_sup_inf := SeparationQuotient.surjective_mk.forall₃.mpr fun A B C ↦
    show ((A ⊔ B) ⊓ (A ⊔ C)) \ (A ⊔ B ⊓ C) ∈ nullIdeal from
      (sdiff_eq_bot_iff.mpr (le_sup_inf (x := A) (y := B) (z := C))).symm ▸ nullIdeal.bot_mem
  inf_compl_le_bot := SeparationQuotient.surjective_mk.forall.mpr fun A ↦
    show (A ⊓ Aᶜ) \ ⊥ ∈ nullIdeal from (by simp : (A ⊓ Aᶜ) \ ⊥ = ⊥).symm ▸ nullIdeal.bot_mem
  top_le_sup_compl := SeparationQuotient.surjective_mk.forall.mpr fun A ↦
    show ⊤ \ (A ⊔ Aᶜ) ∈ nullIdeal from (by simp : ⊤ \ (A ⊔ Aᶜ) = ⊥).symm ▸ nullIdeal.bot_mem
  le_top := SeparationQuotient.surjective_mk.forall.mpr fun A ↦
    show A \ ⊤ ∈ nullIdeal from (by simp : A \ ⊤ = ⊥).symm ▸ nullIdeal.bot_mem
  bot_le := SeparationQuotient.surjective_mk.forall.mpr fun A ↦
    show ⊥ \ A ∈ nullIdeal from (by simp : ⊥ \ A = ⊥).symm ▸ nullIdeal.bot_mem
  sdiff_eq := SeparationQuotient.surjective_mk.forall₂.mpr fun A B ↦
    congrArg SeparationQuotient.mk (BooleanAlgebra.sdiff_eq A B)
  himp_eq := SeparationQuotient.surjective_mk.forall₂.mpr fun A B ↦
    congrArg SeparationQuotient.mk (BooleanAlgebra.himp_eq A B)

/-- Canonical order isomorphism between the metric quotient `SeparationQuotient UpperDensitySpace`
and the Boolean ideal quotient `UpperDensitySpace.nullIdeal.BooleanQuotient`. -/
noncomputable def quotientOrderIsoBooleanQuotient :
    SeparationQuotient UpperDensitySpace ≃o nullIdeal.BooleanQuotient where
  toFun := SeparationQuotient.lift nullIdeal.mkBooleanQuotient fun _ _ hAB ↦
    Order.Ideal.mkBooleanQuotient_eq_iff.mpr (mem_nullIdeal_iff.mpr (inseparable_iff.mp hAB))
  invFun := Quotient.lift SeparationQuotient.mk fun _ _ hAB ↦
    SeparationQuotient.mk_eq_mk_upperDensitySpace.mpr hAB
  left_inv := SeparationQuotient.surjective_mk.forall.mpr fun _ ↦ rfl
  right_inv := Order.Ideal.BooleanQuotient.ind fun _ ↦ rfl
  map_rel_iff' {q₁ q₂} := by
    obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q₁
    obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q₂
    exact Iff.rfl

/-- Unfolding formula for `UpperDensitySpace.quotientOrderIsoBooleanQuotient`. -/
lemma quotientOrderIsoBooleanQuotient_def :
    (quotientOrderIsoBooleanQuotient :
        SeparationQuotient UpperDensitySpace → nullIdeal.BooleanQuotient) =
      SeparationQuotient.lift nullIdeal.mkBooleanQuotient fun _ _ hAB ↦
        Order.Ideal.mkBooleanQuotient_eq_iff.mpr
          (mem_nullIdeal_iff.mpr (inseparable_iff.mp hAB)) := rfl

@[simp, grind =]
lemma quotientOrderIsoBooleanQuotient_mk (A : UpperDensitySpace) :
    quotientOrderIsoBooleanQuotient (SeparationQuotient.mk A) = nullIdeal.mkBooleanQuotient A := rfl

@[simp, grind =]
lemma quotientOrderIsoBooleanQuotient_symm_mk (A : UpperDensitySpace) :
    quotientOrderIsoBooleanQuotient.symm (nullIdeal.mkBooleanQuotient A) =
      SeparationQuotient.mk A := rfl

/-- `SeparationQuotient UpperDensitySpace` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialSeparationQuotient : Nontrivial (SeparationQuotient UpperDensitySpace) :=
  quotientOrderIsoBooleanQuotient.toEquiv.nontrivial_congr.mpr
    (Order.Ideal.nontrivial_booleanQuotient_iff_isProper.mpr isProper_nullIdeal)

/-- Partial-order criterion on $\mathcal{P}(\mathbb{N}) / d$:
$[A] \le [B] \iff \nu^+(A \setminus B) = 0$. -/
@[simp, grind =]
theorem mk_le_mk_iff {A B : UpperDensitySpace} :
    SeparationQuotient.mk A ≤ SeparationQuotient.mk B ↔
      Dynamics.upperNaturalDensity (A.toSet \ B.toSet) = 0 := Iff.rfl

@[simp, grind =] theorem mk_bot :
    SeparationQuotient.mk (⊥ : UpperDensitySpace) = (⊥ : SeparationQuotient UpperDensitySpace) :=
  rfl

@[simp, grind =] theorem mk_top :
    SeparationQuotient.mk (⊤ : UpperDensitySpace) = (⊤ : SeparationQuotient UpperDensitySpace) :=
  rfl

@[simp, grind =] theorem mk_sup (A B : UpperDensitySpace) :
    SeparationQuotient.mk (A ⊔ B) = SeparationQuotient.mk A ⊔ SeparationQuotient.mk B := rfl

@[simp, grind =] theorem mk_inf (A B : UpperDensitySpace) :
    SeparationQuotient.mk (A ⊓ B) = SeparationQuotient.mk A ⊓ SeparationQuotient.mk B := rfl

@[simp, grind =] theorem mk_compl (A : UpperDensitySpace) :
    SeparationQuotient.mk Aᶜ = (SeparationQuotient.mk A)ᶜ := rfl

@[simp, grind =] theorem mk_sdiff (A B : UpperDensitySpace) :
    SeparationQuotient.mk (A \ B) = SeparationQuotient.mk A \ SeparationQuotient.mk B := rfl

/-- The quotient map
`SeparationQuotient.mk : UpperDensitySpace → SeparationQuotient UpperDensitySpace` bundled as a
bounded lattice homomorphism. -/
noncomputable def mkBoundedLatticeHom :
    BoundedLatticeHom UpperDensitySpace (SeparationQuotient UpperDensitySpace) where
  toFun := SeparationQuotient.mk
  map_sup' := mk_sup
  map_inf' := mk_inf
  map_top' := mk_top
  map_bot' := mk_bot

/-- Unfolding formula for `UpperDensitySpace.mkBoundedLatticeHom`. -/
lemma mkBoundedLatticeHom_def :
    (mkBoundedLatticeHom : UpperDensitySpace → SeparationQuotient UpperDensitySpace) =
      SeparationQuotient.mk := rfl

@[simp, grind =]
lemma mkBoundedLatticeHom_apply (A : UpperDensitySpace) :
    mkBoundedLatticeHom A = SeparationQuotient.mk A := rfl

@[simp, grind =]
theorem mk_symmDiff (A B : UpperDensitySpace) :
    SeparationQuotient.mk (A ∆ B) = SeparationQuotient.mk A ∆ SeparationQuotient.mk B :=
  map_symmDiff' mkBoundedLatticeHom A B

@[simp, grind =]
theorem mk_finsetSup {ι : Type*} (s : Finset ι) (f : ι → UpperDensitySpace) :
    SeparationQuotient.mk (s.sup f) = s.sup (fun i ↦ SeparationQuotient.mk (f i)) :=
  map_finset_sup mkBoundedLatticeHom s f

@[simp, grind =]
theorem mk_finsetInf {ι : Type*} (s : Finset ι) (f : ι → UpperDensitySpace) :
    SeparationQuotient.mk (s.inf f) = s.inf (fun i ↦ SeparationQuotient.mk (f i)) :=
  map_finset_inf mkBoundedLatticeHom s f

@[simp, grind =]
theorem mk_eq_bot_iff {A : UpperDensitySpace} :
    SeparationQuotient.mk A = ⊥ ↔ Dynamics.upperNaturalDensity A.toSet = 0 := by
  rw [← mk_bot, SeparationQuotient.mk_eq_mk_upperDensitySpace, toSet_bot, ← Set.bot_eq_empty,
    symmDiff_bot]

@[simp, grind =]
theorem mk_eq_top_iff {A : UpperDensitySpace} :
    SeparationQuotient.mk A = ⊤ ↔ Dynamics.upperNaturalDensity A.toSetᶜ = 0 := by
  rw [← mk_top, SeparationQuotient.mk_eq_mk_upperDensitySpace, toSet_top, ← Set.top_eq_univ,
    symmDiff_top, hnot_eq_compl]

@[simp, grind =]
theorem kerIdeal_mkBoundedLatticeHom : mkBoundedLatticeHom.kerIdeal = nullIdeal :=
  SetLike.ext fun _ ↦ by
    rw [BoundedLatticeHom.mem_kerIdeal, mkBoundedLatticeHom_apply, mk_eq_bot_iff, mem_nullIdeal_iff]

@[simp, grind =]
theorem dist_compl_compl_quot (p q : SeparationQuotient UpperDensitySpace) :
    dist pᶜ qᶜ = dist p q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [← mk_compl, ← mk_compl, SeparationQuotient.dist_mk, SeparationQuotient.dist_mk, dist_def,
    dist_def, toSet_compl, toSet_compl, compl_symmDiff_compl]

/-- Complementation `q ↦ qᶜ` as an involutive isometric equivalence on
`SeparationQuotient UpperDensitySpace`. -/
noncomputable def quotComplIsometryEquiv :
    SeparationQuotient UpperDensitySpace ≃ᵢ SeparationQuotient UpperDensitySpace where
  toEquiv :=
    { toFun := Compl.compl
      invFun := Compl.compl
      left_inv := fun q ↦ compl_compl q
      right_inv := fun q ↦ compl_compl q }
  isometry_toFun := Isometry.of_dist_eq dist_compl_compl_quot

/-- Unfolding formula for `UpperDensitySpace.quotComplIsometryEquiv`. -/
lemma quotComplIsometryEquiv_def :
    (quotComplIsometryEquiv :
        SeparationQuotient UpperDensitySpace → SeparationQuotient UpperDensitySpace) =
      Compl.compl := rfl

@[simp, grind =] lemma quotComplIsometryEquiv_apply (q : SeparationQuotient UpperDensitySpace) :
    quotComplIsometryEquiv q = qᶜ := rfl

@[simp, grind =] lemma quotComplIsometryEquiv_symm :
    quotComplIsometryEquiv.symm = quotComplIsometryEquiv := rfl

end UpperDensitySpace

/-- Well-defined upper asymptotic density $\nu^+([A]) = \nu^+(A)$ on the quotient space
$\mathcal{P}(\mathbb{N}) / d$. -/
noncomputable def quotUpperDensity : SeparationQuotient UpperDensitySpace → ℝ :=
  SeparationQuotient.lift (fun A : UpperDensitySpace ↦ Dynamics.upperNaturalDensity A.toSet)
    fun _ _ h ↦ (h.map UpperDensitySpace.continuous_upperNaturalDensity).eq

/-- Unfolding formula for `ProbabilityTheory.quotUpperDensity`. -/
lemma quotUpperDensity_def :
    quotUpperDensity =
      SeparationQuotient.lift (fun A : UpperDensitySpace ↦ Dynamics.upperNaturalDensity A.toSet)
        fun _ _ h ↦ (h.map UpperDensitySpace.continuous_upperNaturalDensity).eq := rfl

@[simp, grind =] lemma quotUpperDensity_mk (A : UpperDensitySpace) :
    quotUpperDensity (SeparationQuotient.mk A) = Dynamics.upperNaturalDensity A.toSet := rfl

/-- Well-defined lower asymptotic density $\nu^-([A]) = \nu^-(A)$ on the quotient space
$\mathcal{P}(\mathbb{N}) / d$. -/
noncomputable def quotLowerDensity : SeparationQuotient UpperDensitySpace → ℝ :=
  SeparationQuotient.lift (fun A : UpperDensitySpace ↦ lowerAsymptoticDensity A.toSet)
    fun _ _ h ↦ (h.map UpperDensitySpace.continuous_lowerAsymptoticDensity).eq

/-- Unfolding formula for `ProbabilityTheory.quotLowerDensity`. -/
lemma quotLowerDensity_def :
    quotLowerDensity =
      SeparationQuotient.lift (fun A : UpperDensitySpace ↦ lowerAsymptoticDensity A.toSet)
        fun _ _ h ↦ (h.map UpperDensitySpace.continuous_lowerAsymptoticDensity).eq := rfl

@[simp, grind =] lemma quotLowerDensity_mk (A : UpperDensitySpace) :
    quotLowerDensity (SeparationQuotient.mk A) = lowerAsymptoticDensity A.toSet := rfl

@[simp, grind =] theorem quotUpperDensity_bot : quotUpperDensity ⊥ = 0 := by
  rw [← UpperDensitySpace.mk_bot, quotUpperDensity_mk, UpperDensitySpace.toSet_bot,
    Dynamics.upperNaturalDensity_empty]

@[simp, grind =] theorem quotUpperDensity_top : quotUpperDensity ⊤ = 1 := by
  rw [← UpperDensitySpace.mk_top, quotUpperDensity_mk, UpperDensitySpace.toSet_top,
    Dynamics.upperNaturalDensity_univ]

@[simp, grind =] theorem quotLowerDensity_bot : quotLowerDensity ⊥ = 0 := by
  rw [← UpperDensitySpace.mk_bot, quotLowerDensity_mk, UpperDensitySpace.toSet_bot,
    lowerAsymptoticDensity_empty]

@[simp, grind =] theorem quotLowerDensity_top : quotLowerDensity ⊤ = 1 := by
  rw [← UpperDensitySpace.mk_top, quotLowerDensity_mk, UpperDensitySpace.toSet_top,
    lowerAsymptoticDensity_univ]

/-- `quotUpperDensity` is nonnegative on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem quotUpperDensity_nonneg (q : SeparationQuotient UpperDensitySpace) :
    0 ≤ quotUpperDensity q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  exact Dynamics.upperNaturalDensity_nonneg A.toSet

/-- `quotUpperDensity` is bounded above by $1$ on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem quotUpperDensity_le_one (q : SeparationQuotient UpperDensitySpace) :
    quotUpperDensity q ≤ 1 := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  exact Dynamics.upperNaturalDensity_le_one A.toSet

/-- `quotLowerDensity` is nonnegative on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem quotLowerDensity_nonneg (q : SeparationQuotient UpperDensitySpace) :
    0 ≤ quotLowerDensity q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  exact lowerAsymptoticDensity_nonneg A.toSet

/-- `quotLowerDensity` is bounded above by $1$ on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem quotLowerDensity_le_one (q : SeparationQuotient UpperDensitySpace) :
    quotLowerDensity q ≤ 1 := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  exact lowerAsymptoticDensity_le_one A.toSet

/-- Complement duality for `quotUpperDensity`: $\nu^+(q^c) = 1 - \nu^-(q)$. -/
theorem quotUpperDensity_compl (q : SeparationQuotient UpperDensitySpace) :
    quotUpperDensity qᶜ = 1 - quotLowerDensity q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [← UpperDensitySpace.mk_compl, quotUpperDensity_mk, quotLowerDensity_mk,
    UpperDensitySpace.toSet_compl, upperNaturalDensity_compl_eq_one_sub_lowerAsymptoticDensity]

/-- Complement duality for `quotLowerDensity`: $\nu^-(q^c) = 1 - \nu^+(q)$. -/
theorem quotLowerDensity_compl (q : SeparationQuotient UpperDensitySpace) :
    quotLowerDensity qᶜ = 1 - quotUpperDensity q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [← UpperDensitySpace.mk_compl, quotLowerDensity_mk, quotUpperDensity_mk,
    UpperDensitySpace.toSet_compl, lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity]

/-- Lower density never exceeds upper density on $\mathcal{P}(\mathbb{N}) / d$:
$\nu^-(q) \le \nu^+(q)$. -/
theorem quotLowerDensity_le_quotUpperDensity (q : SeparationQuotient UpperDensitySpace) :
    quotLowerDensity q ≤ quotUpperDensity q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  exact lowerAsymptoticDensity_le_upperNaturalDensity A.toSet

/-- Distance on `SeparationQuotient UpperDensitySpace` equals `quotUpperDensity` of the symmetric
difference. -/
theorem dist_eq_quotUpperDensity_symmDiff (p q : SeparationQuotient UpperDensitySpace) :
    dist p q = quotUpperDensity (p ∆ q) := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [← UpperDensitySpace.mk_symmDiff, quotUpperDensity_mk, SeparationQuotient.dist_mk,
    UpperDensitySpace.dist_def, UpperDensitySpace.toSet_symmDiff]

@[simp, grind =]
theorem quotUpperDensity_eq_zero_iff {q : SeparationQuotient UpperDensitySpace} :
    quotUpperDensity q = 0 ↔ q = ⊥ := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [quotUpperDensity_mk, UpperDensitySpace.mk_eq_bot_iff]

/-- Partial order on $\mathcal{P}(\mathbb{N}) / d$ in terms of `quotUpperDensity`:
$p \le q \iff \nu^+(p \setminus q) = 0$. -/
theorem le_iff_quotUpperDensity_sdiff_eq_zero {p q : SeparationQuotient UpperDensitySpace} :
    p ≤ q ↔ quotUpperDensity (p \ q) = 0 := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [← UpperDensitySpace.mk_sdiff, quotUpperDensity_mk, UpperDensitySpace.toSet_sdiff,
    UpperDensitySpace.mk_le_mk_iff]

/-- Binary join subadditivity of `quotUpperDensity`:
$\nu^+(p \vee q) \le \nu^+(p) + \nu^+(q)$. -/
theorem quotUpperDensity_sup_le (p q : SeparationQuotient UpperDensitySpace) :
    quotUpperDensity (p ⊔ q) ≤ quotUpperDensity p + quotUpperDensity q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [← UpperDensitySpace.mk_sup, quotUpperDensity_mk, quotUpperDensity_mk, quotUpperDensity_mk,
    UpperDensitySpace.toSet_sup]
  exact upperNaturalDensity_union_le A.toSet B.toSet

/-- `quotUpperDensity` is monotone with respect to the quotient partial order. -/
theorem quotUpperDensity_mono : Monotone quotUpperDensity := by
  intro p q hpq
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q
  have hzero : Dynamics.upperNaturalDensity (A.toSet \ B.toSet) = 0 :=
    UpperDensitySpace.mk_le_mk_iff.mp hpq
  have hsub : A.toSet ⊆ B.toSet ∪ (A.toSet \ B.toSet) := fun x hx ↦
    by_cases (fun hxB : x ∈ B.toSet ↦ Or.inl hxB) (fun hxB ↦ Or.inr ⟨hx, hxB⟩)
  calc quotUpperDensity (SeparationQuotient.mk A)
      = Dynamics.upperNaturalDensity A.toSet := rfl
    _ ≤ Dynamics.upperNaturalDensity B.toSet + Dynamics.upperNaturalDensity (A.toSet \ B.toSet) :=
        (Dynamics.upperNaturalDensity_mono hsub).trans (upperNaturalDensity_union_le _ _)
    _ = quotUpperDensity (SeparationQuotient.mk B) := by rw [hzero, add_zero, quotUpperDensity_mk]

/-- `quotLowerDensity` is monotone with respect to the quotient partial order. -/
theorem quotLowerDensity_mono : Monotone quotLowerDensity := by
  intro p q hpq
  have h := quotUpperDensity_mono (compl_le_compl hpq)
  linarith [quotUpperDensity_compl p, quotUpperDensity_compl q]

/-- Relative-complement bound on $\mathcal{P}(\mathbb{N}) / d$: if $p \le q$, then
$\nu^+(q \setminus p) \le \nu^+(q) - \nu^-(p)$. -/
theorem quotUpperDensity_sdiff_le {p q : SeparationQuotient UpperDensitySpace} (hpq : p ≤ q) :
    quotUpperDensity (q \ p) ≤ quotUpperDensity q - quotLowerDensity p := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q
  have hsup : SeparationQuotient.mk (A ⊔ B) = SeparationQuotient.mk B := by
    rw [UpperDensitySpace.mk_sup, sup_eq_right.mpr hpq]
  rw [← hsup, ← UpperDensitySpace.mk_sdiff, quotUpperDensity_mk, quotUpperDensity_mk,
    quotLowerDensity_mk]
  have hbound := MeasureTheory.IsCoSuperadditiveSetFun.map_sdiff_le
    (ℱ := (⊤ : BooleanSubalgebra (Set ℕ)))
    (μUpper := upperDensitySetFun) (μLower := lowerDensitySetFun)
    (B := ⟨A.toSet, trivial⟩) (M := ⟨(A ⊔ B).toSet, trivial⟩)
    (show (⟨A.toSet, trivial⟩ : (⊤ : BooleanSubalgebra (Set ℕ))) ≤ ⟨(A ⊔ B).toSet, trivial⟩ from
      Set.subset_union_left)
  simpa using hbound

/-- Absolute difference bound for `quotUpperDensity`:
$|\nu^+(p) - \nu^+(q)| \le d(p, q)$. -/
theorem abs_quotUpperDensity_sub_le (p q : SeparationQuotient UpperDensitySpace) :
    |quotUpperDensity p - quotUpperDensity q| ≤ dist p q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q
  simpa [SeparationQuotient.dist_mk, UpperDensitySpace.dist_def] using
    abs_upperNaturalDensity_sub_le A.toSet B.toSet

/-- Absolute difference bound for `quotLowerDensity`:
$|\nu^-(p) - \nu^-(q)| \le d(p, q)$. -/
theorem abs_quotLowerDensity_sub_le (p q : SeparationQuotient UpperDensitySpace) :
    |quotLowerDensity p - quotLowerDensity q| ≤ dist p q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk p
  obtain ⟨B, rfl⟩ := SeparationQuotient.surjective_mk q
  simpa [SeparationQuotient.dist_mk, UpperDensitySpace.dist_def] using
    abs_lowerAsymptoticDensity_sub_le A.toSet B.toSet

/-- `quotUpperDensity` is $1$-Lipschitz on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem lipschitzWith_quotUpperDensity : LipschitzWith 1 quotUpperDensity :=
  LipschitzWith.mk_one fun p q ↦ by
    rw [Real.dist_eq]
    exact abs_quotUpperDensity_sub_le p q

/-- `quotUpperDensity` is uniformly continuous on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem uniformContinuous_quotUpperDensity : UniformContinuous quotUpperDensity :=
  lipschitzWith_quotUpperDensity.uniformContinuous

/-- `quotUpperDensity` is continuous on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem continuous_quotUpperDensity : Continuous quotUpperDensity :=
  lipschitzWith_quotUpperDensity.continuous

/-- `quotLowerDensity` is $1$-Lipschitz on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem lipschitzWith_quotLowerDensity : LipschitzWith 1 quotLowerDensity :=
  LipschitzWith.mk_one fun p q ↦ by
    rw [Real.dist_eq]
    exact abs_quotLowerDensity_sub_le p q

/-- `quotLowerDensity` is uniformly continuous on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem uniformContinuous_quotLowerDensity : UniformContinuous quotLowerDensity :=
  lipschitzWith_quotLowerDensity.uniformContinuous

/-- `quotLowerDensity` is continuous on $\mathcal{P}(\mathbb{N}) / d$. -/
theorem continuous_quotLowerDensity : Continuous quotLowerDensity :=
  lipschitzWith_quotLowerDensity.continuous

/-- The quotient collection $\mathcal{D} / d = \{[A] : A \in \mathcal{D}\}$ inside
`SeparationQuotient UpperDensitySpace`. -/
noncomputable def asymptoticDensityQuotient : Set (SeparationQuotient UpperDensitySpace) :=
  SeparationQuotient.mk '' UpperDensitySpace.asymptoticDensitySet

/-- Unfolding formula for `ProbabilityTheory.asymptoticDensityQuotient`. -/
lemma asymptoticDensityQuotient_def :
    asymptoticDensityQuotient =
      SeparationQuotient.mk '' UpperDensitySpace.asymptoticDensitySet := rfl

/-- Saturation of $\mathcal{D}$ under `SeparationQuotient.mk`: the preimage of $\mathcal{D} / d$ is
`UpperDensitySpace.asymptoticDensitySet`. -/
theorem preimage_mk_asymptoticDensityQuotient :
    SeparationQuotient.mk ⁻¹' asymptoticDensityQuotient =
      UpperDensitySpace.asymptoticDensitySet :=
  SeparationQuotient.preimage_image_mk_closed UpperDensitySpace.isClosed_asymptoticDensitySet

/-- An equivalence class `[A]` belongs to $\mathcal{D} / d$ if and only if $A \in \mathcal{D}$. -/
@[simp, grind =]
theorem mk_mem_asymptoticDensityQuotient_iff {A : UpperDensitySpace} :
    SeparationQuotient.mk A ∈ asymptoticDensityQuotient ↔
      A ∈ UpperDensitySpace.asymptoticDensitySet :=
  Set.ext_iff.mp preimage_mk_asymptoticDensityQuotient A

/-- A quotient element $q \in \mathcal{P}(\mathbb{N}) / d$ belongs to $\mathcal{D} / d$ if and only
if its lower and upper densities coincide. -/
theorem mem_asymptoticDensityQuotient_iff_lower_eq_upper
    {q : SeparationQuotient UpperDensitySpace} :
    q ∈ asymptoticDensityQuotient ↔ quotLowerDensity q = quotUpperDensity q := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [mk_mem_asymptoticDensityQuotient_iff,
    UpperDensitySpace.mem_asymptoticDensitySet_iff_lower_eq_upper, quotLowerDensity_mk,
    quotUpperDensity_mk]

/-- The bottom element `⊥` belongs to $\mathcal{D} / d$. -/
theorem bot_mem_asymptoticDensityQuotient :
    (⊥ : SeparationQuotient UpperDensitySpace) ∈ asymptoticDensityQuotient := by
  rw [← UpperDensitySpace.mk_bot, mk_mem_asymptoticDensityQuotient_iff]
  exact UpperDensitySpace.bot_mem_asymptoticDensitySet

/-- The top element `⊤` belongs to $\mathcal{D} / d$. -/
theorem top_mem_asymptoticDensityQuotient :
    (⊤ : SeparationQuotient UpperDensitySpace) ∈ asymptoticDensityQuotient := by
  rw [← UpperDensitySpace.mk_top, mk_mem_asymptoticDensityQuotient_iff]
  exact UpperDensitySpace.top_mem_asymptoticDensitySet

/-- Complementation preserves membership in $\mathcal{D} / d$. -/
theorem compl_mem_asymptoticDensityQuotient_iff {q : SeparationQuotient UpperDensitySpace} :
    qᶜ ∈ asymptoticDensityQuotient ↔ q ∈ asymptoticDensityQuotient := by
  obtain ⟨A, rfl⟩ := SeparationQuotient.surjective_mk q
  rw [← UpperDensitySpace.mk_compl, mk_mem_asymptoticDensityQuotient_iff,
    mk_mem_asymptoticDensityQuotient_iff, UpperDensitySpace.compl_mem_asymptoticDensitySet_iff]

/-- The subset $\mathcal{D} / d$ is closed in `SeparationQuotient UpperDensitySpace`. -/
theorem isClosed_asymptoticDensityQuotient : IsClosed asymptoticDensityQuotient :=
  SeparationQuotient.isClosedMap_mk _ UpperDensitySpace.isClosed_asymptoticDensitySet

/-- The metric subspace $\mathcal{D} / d$ is complete. -/
instance instCompleteSpaceAsymptoticDensityQuotient :
    CompleteSpace asymptoticDensityQuotient :=
  SeparationQuotient.completeSpace_image_mk_iff.mpr inferInstance

end DensityQuotient

/-! ### Part 4: Mekler's AP0 property on $\mathcal{D}$ and $\mathcal{D} / d$ -/

section MeklerAP0

/-- Mekler's AP0 property on $\mathcal{D}$: for every monotone sequence $(A_i)_{i \in \mathbb{N}}$
of subsets of $\mathbb{N}$ in `asymptoticDensitySet`, there exists
$B \in \mathrm{asymptoticDensitySet}$ such that every $A_i \setminus B$ has asymptotic density $0$
and $\nu(A_i) \to \nu(B)$ as $i \to \infty$. -/
theorem exists_mem_asymptoticDensitySet_ap0 {A : ℕ → Set ℕ}
    (hA : ∀ i, A i ∈ asymptoticDensitySet) (hmono : Monotone A) :
    ∃ B ∈ asymptoticDensitySet,
      (∀ i, HasAsymptoticDensity (A i \ B) 0) ∧
      Tendsto (fun i ↦ setAsymptoticDensity (A i)) atTop (𝓝 (setAsymptoticDensity B)) := by
  let d : ℕ → ℝ := fun i ↦ setAsymptoticDensity (A i)
  have hd : ∀ i, HasAsymptoticDensity (A i) (d i) := fun i ↦
    hasAsymptoticDensity_setAsymptoticDensity_of_mem (hA i)
  have hd_mono : Monotone d := fun i j hij ↦ (hd i).le_of_subset (hmono hij) (hd j)
  have hd_bdd : BddAbove (Set.range d) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact setAsymptoticDensity_le_one (A i)⟩
  have hd_cauchy : CauchySeq d := (tendsto_atTop_ciSup hd_mono hd_bdd).cauchySeq
  have hdist_le : ∀ {i j : ℕ}, i ≤ j →
      dist (UpperDensitySpace.ofSet (A i)) (UpperDensitySpace.ofSet (A j)) = d j - d i := by
    intro i j hij
    have hsdiff : HasAsymptoticDensity (A j \ A i) (d j - d i) := by
      rw [hasAsymptoticDensity_iff]
      refine ((hd j).sub (hd i)).congr fun n ↦ ?_
      have hunion := natInitialDensity_union_disjoint (B₁ := A i) (B₂ := A j \ A i)
        disjoint_sdiff_self_right n
      rw [Set.union_sdiff_cancel (hmono hij)] at hunion
      linarith
    rw [UpperDensitySpace.dist_ofSet, symmDiff_of_le (hmono hij), hsdiff.upperNaturalDensity_eq]
  have hdist_eq : ∀ i j : ℕ,
      dist (UpperDensitySpace.ofSet (A i)) (UpperDensitySpace.ofSet (A j)) = dist (d i) (d j) := by
    intro i j
    rcases le_total i j with hij | hji
    · rw [hdist_le hij, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hd_mono hij))]
    · rw [dist_comm, hdist_le hji, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hd_mono hji))]
  let u : ℕ → UpperDensitySpace.asymptoticDensitySet :=
    fun i ↦ ⟨UpperDensitySpace.ofSet (A i), hA i⟩
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff] at hd_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hd_cauchy ε hε
    exact ⟨N, fun i hi j hj ↦ by
      change dist (UpperDensitySpace.ofSet (A i)) (UpperDensitySpace.ofSet (A j)) < ε
      rw [hdist_eq]
      exact hN i hi j hj⟩
  obtain ⟨⟨B_uds, hB_mem⟩, h_tendsto⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  let B : Set ℕ := B_uds.toSet
  have h_tendsto_uds :
      Tendsto (fun i ↦ UpperDensitySpace.ofSet (A i)) atTop (𝓝 (UpperDensitySpace.ofSet B)) := by
    rw [show UpperDensitySpace.ofSet B = B_uds from UpperDensitySpace.ofSet_toSet B_uds]
    exact (continuous_subtype_val.tendsto ⟨B_uds, hB_mem⟩).comp h_tendsto
  refine ⟨B, hB_mem, fun i ↦ ?_, ?_⟩
  · rw [hasAsymptoticDensity_zero_iff_upper_eq_zero]
    refine le_antisymm ?_ (Dynamics.upperNaturalDensity_nonneg (A i \ B))
    have h_dist_zero :
        Tendsto (fun j ↦ dist (UpperDensitySpace.ofSet (A j)) (UpperDensitySpace.ofSet B))
          atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp h_tendsto_uds
    refine le_of_tendsto_of_tendsto tendsto_const_nhds h_dist_zero
      (eventually_atTop.mpr ⟨i, fun j hij ↦ ?_⟩)
    have hsub : A i \ B ⊆ A j ∆ B := fun x ⟨hxAi, hxB⟩ ↦ Or.inl ⟨hmono hij hxAi, hxB⟩
    exact Dynamics.upperNaturalDensity_mono hsub
  · have h_upper := (UpperDensitySpace.continuous_upperNaturalDensity.tendsto
      (UpperDensitySpace.ofSet B)).comp h_tendsto_uds
    change Tendsto (fun i ↦ Dynamics.upperNaturalDensity (A i)) atTop
      (𝓝 (Dynamics.upperNaturalDensity B)) at h_upper
    rw [upperNaturalDensity_eq_setAsymptoticDensity_of_mem hB_mem] at h_upper
    exact h_upper.congr fun i ↦ upperNaturalDensity_eq_setAsymptoticDensity_of_mem (hA i)

/-- Quotient form of Mekler's AP0 property on $\mathcal{D} / d$: for every monotone sequence
$(q_i)_{i \in \mathbb{N}}$ in `asymptoticDensityQuotient`, there exists
$b \in \mathrm{asymptoticDensityQuotient}$ such that $q_i \le b$ for all $i$ and
$\nu^+(q_i) \to \nu^+(b)$ as $i \to \infty$. -/
theorem exists_mem_asymptoticDensityQuotient_ap0
    {q : ℕ → SeparationQuotient UpperDensitySpace}
    (hq : ∀ i, q i ∈ asymptoticDensityQuotient) (hmono : Monotone q) :
    ∃ b ∈ asymptoticDensityQuotient,
      (∀ i, q i ≤ b) ∧
      Tendsto (fun i ↦ quotUpperDensity (q i)) atTop (𝓝 (quotUpperDensity b)) := by
  let d : ℕ → ℝ := fun i ↦ quotUpperDensity (q i)
  have hd_mono : Monotone d := quotUpperDensity_mono.comp hmono
  have hd_bdd : BddAbove (Set.range d) :=
    ⟨1, by rintro _ ⟨i, rfl⟩; exact quotUpperDensity_le_one (q i)⟩
  have hd_cauchy : CauchySeq d := (tendsto_atTop_ciSup hd_mono hd_bdd).cauchySeq
  have hdist_le_of_le : ∀ {i j : ℕ}, i ≤ j → dist (q i) (q j) ≤ dist (d i) (d j) := by
    intro i j hij
    have hlow_eq : quotLowerDensity (q i) = quotUpperDensity (q i) :=
      mem_asymptoticDensityQuotient_iff_lower_eq_upper.mp (hq i)
    calc dist (q i) (q j)
        = quotUpperDensity (q i ∆ q j) := dist_eq_quotUpperDensity_symmDiff (q i) (q j)
      _ = quotUpperDensity (q j \ q i) := by rw [symmDiff_of_le (hmono hij)]
      _ ≤ quotUpperDensity (q j) - quotLowerDensity (q i) := quotUpperDensity_sdiff_le (hmono hij)
      _ = d j - d i := by rw [hlow_eq]
      _ = dist (d i) (d j) := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hd_mono hij))]
  have hdist_le : ∀ i j : ℕ, dist (q i) (q j) ≤ dist (d i) (d j) := by
    intro i j
    rcases le_total i j with hij | hji
    · exact hdist_le_of_le hij
    · rw [dist_comm (q i), dist_comm (d i)]
      exact hdist_le_of_le hji
  let u : ℕ → asymptoticDensityQuotient := fun i ↦ ⟨q i, hq i⟩
  have hu_cauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff] at hd_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hd_cauchy ε hε
    exact ⟨N, fun i hi j hj ↦ (hdist_le i j).trans_lt (hN i hi j hj)⟩
  obtain ⟨⟨b, hb_mem⟩, hb_tendsto⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hq_tendsto : Tendsto q atTop (𝓝 b) :=
    (continuous_subtype_val.tendsto ⟨b, hb_mem⟩).comp hb_tendsto
  refine ⟨b, hb_mem, fun i ↦ ?_, (continuous_quotUpperDensity.tendsto b).comp hq_tendsto⟩
  rw [le_iff_quotUpperDensity_sdiff_eq_zero]
  refine le_antisymm ?_ (quotUpperDensity_nonneg (q i \ b))
  have h_dist_zero : Tendsto (fun j ↦ dist (q j) b) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hq_tendsto
  refine le_of_tendsto_of_tendsto tendsto_const_nhds h_dist_zero
    (eventually_atTop.mpr ⟨i, fun j hij ↦ ?_⟩)
  dsimp only
  rw [dist_eq_quotUpperDensity_symmDiff]
  exact quotUpperDensity_mono
    ((sdiff_le_sdiff_right (hmono hij)).trans (le_sup_left.trans_eq (symmDiff_def _ _).symm))

end MeklerAP0

end ProbabilityTheory
