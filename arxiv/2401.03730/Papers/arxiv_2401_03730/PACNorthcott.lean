module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sara Checcoli, Arno Fehm, "On Widmer’s
   criteria for the Northcott property", arXiv:2401.03730, https://arxiv.org/abs/2401.03730,
   DOI: https://doi.org/10.1090/proc/16926. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.RationalPoint.PACCurveCriterion
public import PaperLib.FieldTheory.Galois.HilbertIrreducibility
public import Mathlib.Data.EReal.Operations
public import Mathlib.NumberTheory.Height.NumberField
public import Papers.arxiv_2401_03730.Defs

import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.FiniteOrder

/-!
# Pseudo-Algebraically Closed Fields with the Northcott Property

This module formalizes Section 4 ("PAC fields with the Northcott property revisited") of Sara
Checcoli and Arno Fehm, *On Widmer's criteria for the Northcott property*, `arXiv:2401.03730`
(Proceedings of the American Mathematical Society).

## Main declarations

- `Papers.arxiv_2401_03730.northcott_absLogHeight₁_iff_forall_pos_lt_finite`,
  `Papers.arxiv_2401_03730.northcott_absLogHeight₁_of_numberField`: equivalence between
  `Northcott (NumberField.absLogHeight₁ (K := L))` and finiteness of
  `{α : L | NumberField.absLogHeight₁ α < B}` for all `B > 0`, and its validity for number fields
  under standard Lean axioms.
- `Papers.arxiv_2401_03730.eventually_lt_absLogHeight₁_of_pairwise_linearDisjoint`,
  `Papers.arxiv_2401_03730.tendsto_sInf_absLogHeight₁_atTop`,
  `Papers.arxiv_2401_03730.liminf_iInf_absLogHeight₁_eq_top`,
  `Papers.arxiv_2401_03730.liminf_sInf_absLogHeight₁_eq_top`: divergence of minimum absolute
  logarithmic Weil height along pairwise linearly disjoint proper finite extensions of a number
  field of equal degree, proved under standard Lean axioms from Northcott's finiteness theorem on
  bounded-degree algebraic numbers (`TauCeti.finite_setOf_absMulHeight₁_le`).
- `Papers.arxiv_2401_03730.exists_intermediateField_isPACField_and_northcott`,
  `Papers.arxiv_2401_03730.exists_intermediateField_isPACField_and_hasNorthcottProperty`,
  `Papers.arxiv_2401_03730.exists_algebraic_isPACField_and_northcott`,
  `Papers.arxiv_2401_03730.exists_algebraic_isPACField_and_hasNorthcottProperty`: existence for
  every number field `K` of an algebraic extension `L / K` (realized inside `AlgebraicClosure K`)
  that is pseudo-algebraically closed (`AlgebraicGeometry.IsPACField L`) and has the Northcott
  property.

## Source correspondence

- `main.tex`, Section 4:
  - Section 1 definition (`main.tex:73–76`): `northcott_absLogHeight₁_iff_forall_pos_lt_finite`,
    `northcott_absLogHeight₁_of_numberField`.
  - Lemma 7 (`\label{lem:lindisj}`, `main.tex:340–355`):
    `eventually_lt_absLogHeight₁_of_pairwise_linearDisjoint`,
    `tendsto_sInf_absLogHeight₁_atTop`, `liminf_iInf_absLogHeight₁_eq_top`,
    `liminf_sInf_absLogHeight₁_eq_top`.
  - Proposition 8 (`main.tex:357–389`):
    `exists_intermediateField_isPACField_and_northcott`,
    `exists_intermediateField_isPACField_and_hasNorthcottProperty`,
    `exists_algebraic_isPACField_and_northcott`,
    `exists_algebraic_isPACField_and_hasNorthcottProperty`.

## Formalization Notes

None.
-/

public section

universe u

namespace Papers.arxiv_2401_03730

open CategoryTheory AlgebraicGeometry Filter
open scoped IntermediateField

/-! ### 1. Absolute logarithmic Weil height and the Northcott property -/

/-- A characteristic-zero field `L` satisfies `Northcott (NumberField.absLogHeight₁ (K := L))` if
and only if `{α : L | NumberField.absLogHeight₁ α < B}` is finite for every `B > 0`. -/
theorem northcott_absLogHeight₁_iff_forall_pos_lt_finite
    (L : Type u) [Field L] [CharZero L] :
    Northcott (NumberField.absLogHeight₁ (K := L)) ↔
      ∀ B : ℝ, 0 < B → {α : L | NumberField.absLogHeight₁ α < B}.Finite := by
  rw [northcott_iff]
  constructor
  · intro hN B _
    refine (hN B).subset fun α hα ↦ ?_
    simp only [Set.mem_ofPred_eq] at hα ⊢
    exact le_of_lt hα
  · intro hlt B
    let B' : ℝ := max B 0 + 1
    have hB'pos : 0 < B' := by positivity
    have hBB' : B < B' := lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)
    refine (hlt B' hB'pos).subset fun α hα ↦ ?_
    simp only [Set.mem_ofPred_eq] at hα ⊢
    exact lt_of_le_of_lt hα hBB'

/-- Every number field `E` has the Northcott property with respect to the absolute logarithmic
Weil height `NumberField.absLogHeight₁`. -/
theorem northcott_absLogHeight₁_of_numberField
    (E : Type u) [Field E] [NumberField E] :
    Northcott (NumberField.absLogHeight₁ (K := E)) := by
  refine ⟨fun B ↦ ?_⟩
  have hpos : (0 : ℝ) < Module.finrank ℚ E := Nat.cast_pos.mpr Module.finrank_pos
  refine (NumberField.finite_setOfPred_logHeight₁_le E (B * Module.finrank ℚ E)).subset ?_
  intro x hx
  simp only [Set.mem_ofPred_eq] at hx ⊢
  rw [NumberField.absLogHeight₁_eq_div, div_le_iff₀ hpos] at hx
  exact hx

/-- Over any field `Ω` of characteristic zero, the set of elements algebraic over `ℚ` of degree at
most `D` and absolute logarithmic Weil height at most `B` is finite. -/
private lemma finite_setOf_absLogHeight₁_le
    (Ω : Type u) [Field Ω] [CharZero Ω] (D : ℕ) (B : ℝ) :
    {α : Ω | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ D ∧
      NumberField.absLogHeight₁ α ≤ B}.Finite := by
  refine (TauCeti.finite_setOf_absMulHeight₁_le (F := Ω) D (Real.exp B)).subset ?_
  rintro α ⟨halg, hdeg, hlog⟩
  refine ⟨halg, hdeg, ?_⟩
  have hpos : 0 < NumberField.absMulHeight₁ α :=
    lt_of_lt_of_le zero_lt_one (NumberField.one_le_absMulHeight₁ α)
  rwa [NumberField.absLogHeight₁, Real.log_le_iff_le_exp hpos] at hlog

/-! ### 2. Height growth along pairwise linearly disjoint extensions -/

/-- Pairwise linearly disjoint intermediate fields have pairwise disjoint complements
`L_i \ ⊥`. -/
private lemma pairwise_disjoint_sdiff_bot {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    {L_seq : ℕ → IntermediateField K Ω}
    (hdisj : Pairwise fun i j ↦ (L_seq i).LinearDisjoint (L_seq j)) :
    Pairwise fun i j ↦
      Disjoint ((L_seq i : Set Ω) \ (⊥ : IntermediateField K Ω))
        ((L_seq j : Set Ω) \ (⊥ : IntermediateField K Ω)) := by
  intro i j hij
  rw [Set.disjoint_left]
  rintro α ⟨hαi, hαbot⟩ ⟨hαj, -⟩
  have hinf : α ∈ (L_seq i ⊓ L_seq j : IntermediateField K Ω) := ⟨hαi, hαj⟩
  rw [(hdisj hij).inf_eq_bot] at hinf
  exact hαbot hinf

/-- Every element of a finite extension `E : IntermediateField K Ω` of a number field `K` is
algebraic over `ℚ` of degree at most `[K : ℚ] * [E : K]`. -/
private lemma isAlgebraic_and_natDegree_minpoly_le
    {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    (E : IntermediateField K Ω) [FiniteDimensional K E]
    {α : Ω} (hα : α ∈ E) :
    IsAlgebraic ℚ α ∧
      (minpoly ℚ α).natDegree ≤ Module.finrank ℚ K * Module.finrank K E := by
  have _ : FiniteDimensional ℚ E := Module.Finite.trans K E
  let x : E := ⟨α, hα⟩
  let φ : E →ₐ[ℚ] Ω :=
    { E.val.toRingHom with
      commutes' := fun q ↦
        RingHom.congr_fun (RingHom.ext_rat (E.val.toRingHom.comp (algebraMap ℚ E))
          (algebraMap ℚ Ω)) q }
  have hintE : _root_.IsIntegral ℚ x := Algebra.IsIntegral.isIntegral (R := ℚ) x
  have hintΩ : _root_.IsIntegral ℚ α := hintE.map φ
  have hmin_eq : minpoly ℚ α = minpoly ℚ x := minpoly.algHom_eq φ φ.injective x
  refine ⟨hintΩ.isAlgebraic, ?_⟩
  rw [hmin_eq, ← IntermediateField.adjoin.finrank hintE]
  calc Module.finrank ℚ ℚ⟮x⟯
      ≤ Module.finrank ℚ E :=
        Submodule.finrank_le (ℚ⟮x⟯ : IntermediateField ℚ E).toSubalgebra.toSubmodule
    _ = Module.finrank ℚ K * Module.finrank K E := (Module.finrank_mul_finrank ℚ K E).symm

/-- For any pairwise linearly disjoint sequence `L_seq` of finite extensions of a number field `K`
of equal degree, for every real bound `B` and all sufficiently large `i : ℕ`, every element of
`L_seq i \ K` has absolute logarithmic Weil height strictly greater than `B`. -/
theorem eventually_lt_absLogHeight₁_of_pairwise_linearDisjoint
    {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {L_seq : ℕ → IntermediateField K Ω}
    (hdisj : Pairwise fun i j ↦ (L_seq i).LinearDisjoint (L_seq j))
    (hfin : ∀ i : ℕ, FiniteDimensional K (L_seq i))
    (hdeg : ∀ i j : ℕ, Module.finrank K (L_seq i) = Module.finrank K (L_seq j))
    (B : ℝ) :
    ∀ᶠ i in atTop,
      ∀ α ∈ (L_seq i : Set Ω) \ (⊥ : IntermediateField K Ω),
        B < NumberField.absLogHeight₁ α := by
  classical
  let D : ℕ := Module.finrank ℚ K * Module.finrank K (L_seq 0)
  let S_bad : Set Ω :=
    {α : Ω | IsAlgebraic ℚ α ∧ (minpoly ℚ α).natDegree ≤ D ∧ NumberField.absLogHeight₁ α ≤ B}
  have hS_fin : S_bad.Finite := finite_setOf_absLogHeight₁_le Ω D B
  let I_bad : Set ℕ :=
    {i : ℕ | ∃ α ∈ (L_seq i : Set Ω) \ (⊥ : IntermediateField K Ω), α ∈ S_bad}
  have hI_fin : I_bad.Finite := by
    choose f hf_mem hf_bad using fun i : I_bad ↦ i.2
    have hpair := pairwise_disjoint_sdiff_bot hdisj
    have h_inj : Function.Injective (fun i : I_bad ↦ (⟨f i, hf_bad i⟩ : S_bad)) := by
      intro i₁ i₂ heq
      by_contra hne
      have hne_val : i₁.1 ≠ i₂.1 := fun h ↦ hne (Subtype.ext h)
      have hfeq : f i₁ = f i₂ := congrArg Subtype.val heq
      exact Set.disjoint_left.mp (hpair hne_val) (hf_mem i₁) (hfeq ▸ hf_mem i₂)
    have _ : Finite S_bad := hS_fin
    have _ : Finite I_bad := Finite.of_injective _ h_inj
    exact Set.toFinite I_bad
  rw [← Nat.cofinite_eq_atTop]
  refine Filter.Eventually.mono hI_fin.compl_mem_cofinite fun i hi α hα ↦ ?_
  by_contra! hle
  apply hi
  have _ : FiniteDimensional K (L_seq i) := hfin i
  obtain ⟨halg, hdeg_le⟩ := isAlgebraic_and_natDegree_minpoly_le (L_seq i) hα.1
  refine ⟨α, hα, halg, ?_, hle⟩
  simpa only [D, hdeg i 0] using hdeg_le

/-- For a pairwise linearly disjoint sequence `L_seq` of proper finite extensions of a number
field `K` of equal degree, the real infimum `sInf (NumberField.absLogHeight₁ '' (L_seq i \ ⊥))`
tends to `+∞` as `i → ∞`. -/
theorem tendsto_sInf_absLogHeight₁_atTop
    {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {L_seq : ℕ → IntermediateField K Ω}
    (hdisj : Pairwise fun i j ↦ (L_seq i).LinearDisjoint (L_seq j))
    (hproper : ∀ i : ℕ, ⊥ < L_seq i)
    (hfin : ∀ i : ℕ, FiniteDimensional K (L_seq i))
    (hdeg : ∀ i j : ℕ, Module.finrank K (L_seq i) = Module.finrank K (L_seq j)) :
    Tendsto
      (fun i : ℕ ↦
        sInf (NumberField.absLogHeight₁ '' ((L_seq i : Set Ω) \ (⊥ : IntermediateField K Ω))))
      atTop atTop := by
  rw [tendsto_atTop]
  intro B
  refine (eventually_lt_absLogHeight₁_of_pairwise_linearDisjoint hdisj hfin hdeg B).mono
    fun i hi ↦ ?_
  have hne : ((L_seq i : Set Ω) \ (⊥ : IntermediateField K Ω)).Nonempty :=
    IntermediateField.nonempty_sdiff_bot_of_bot_lt (hproper i)
  exact le_csInf (hne.image _) <| by
    rintro _ ⟨α, hα, rfl⟩
    exact (hi α hα).le

/-- Let `K` be a number field and `L_seq` a pairwise linearly disjoint sequence of proper finite
extensions of `K` of equal degree in a characteristic-zero extension `Ω`. Then the lower limit in
`EReal` of the infimum absolute logarithmic Weil height over `L_seq i \ K` equals `⊤`. -/
theorem liminf_iInf_absLogHeight₁_eq_top
    {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {L_seq : ℕ → IntermediateField K Ω}
    (hdisj : Pairwise fun i j ↦ (L_seq i).LinearDisjoint (L_seq j))
    (hproper : ∀ i : ℕ, ⊥ < L_seq i)
    (hfin : ∀ i : ℕ, FiniteDimensional K (L_seq i))
    (hdeg : ∀ i j : ℕ, Module.finrank K (L_seq i) = Module.finrank K (L_seq j)) :
    liminf
      (fun i : ℕ ↦
        ⨅ α ∈ (L_seq i : Set Ω) \ (⊥ : IntermediateField K Ω),
          (NumberField.absLogHeight₁ α : EReal))
      atTop = ⊤ := by
  let s : ℕ → Set Ω := fun i ↦ (L_seq i : Set Ω) \ (⊥ : IntermediateField K Ω)
  let m : ℕ → ℝ := fun i ↦ sInf (NumberField.absLogHeight₁ '' s i)
  let u : ℕ → EReal := fun i ↦ ⨅ α ∈ s i, (NumberField.absLogHeight₁ α : EReal)
  have htend : Tendsto m atTop atTop :=
    tendsto_sInf_absLogHeight₁_atTop hdisj hproper hfin hdeg
  have hmu : ∀ i : ℕ, (m i : EReal) ≤ u i := fun i ↦ by
    have hbdd : BddBelow (NumberField.absLogHeight₁ '' s i) :=
      ⟨0, by rintro _ ⟨α, -, rfl⟩; exact NumberField.zero_le_absLogHeight₁ α⟩
    exact le_iInf₂ fun α hα ↦
      EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨α, hα, rfl⟩)
  have hB : ∀ B : ℝ, (B : EReal) ≤ liminf u atTop := fun B ↦ by
    have hev : ∀ᶠ i in atTop, (B : EReal) ≤ u i :=
      (tendsto_atTop.mp htend B).mono fun i hi ↦
        (EReal.coe_le_coe_iff.mpr hi).trans (hmu i)
    exact le_liminf_of_le (by isBoundedDefault) hev
  generalize hlim : liminf u atTop = z
  induction z using EReal.rec with
  | bot =>
    exfalso
    have h0 := hB 0
    rw [hlim] at h0
    exact not_le_of_gt EReal.bot_lt_zero h0
  | coe r =>
    exfalso
    have hr := hB (r + 1)
    rw [hlim, EReal.coe_le_coe_iff] at hr
    linarith
  | top => rfl

/-- Image-`sInf` formulation in `EReal` of the height lower-limit divergence for pairwise linearly
disjoint proper finite extensions of `K` of equal degree. -/
theorem liminf_sInf_absLogHeight₁_eq_top
    {K Ω : Type u} [Field K] [NumberField K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {L_seq : ℕ → IntermediateField K Ω}
    (hdisj : Pairwise fun i j ↦ (L_seq i).LinearDisjoint (L_seq j))
    (hproper : ∀ i : ℕ, ⊥ < L_seq i)
    (hfin : ∀ i : ℕ, FiniteDimensional K (L_seq i))
    (hdeg : ∀ i j : ℕ, Module.finrank K (L_seq i) = Module.finrank K (L_seq j)) :
    liminf
      (fun i : ℕ ↦
        sInf ((fun α : Ω ↦ (NumberField.absLogHeight₁ α : EReal)) ''
          ((L_seq i : Set Ω) \ (⊥ : IntermediateField K Ω))))
      atTop = ⊤ := by
  simp_rw [sInf_image]
  exact liminf_iInf_absLogHeight₁_eq_top hdisj hproper hfin hdeg

/-! ### 3. Existence of PAC algebraic extensions with the Northcott property -/

/-- Every number field `K` is countable (since it is finite-dimensional over `ℚ`). -/
private lemma countable_of_numberField (K : Type u) [Field K] [NumberField K] :
    Countable K := by
  let b := Module.Basis.ofVectorSpace ℚ K
  have _ : Finite (Module.Basis.ofVectorSpaceIndex ℚ K) := Module.Finite.finite_basis b
  exact b.equivFun.injective.countable

/-- Directed-union membership for a monotone tower of intermediate fields indexed by `ℕ`. -/
private lemma mem_iSup_nat_of_monotone
    {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
    {K_tower : ℕ → IntermediateField K Ω} (hmono : Monotone K_tower)
    {α : Ω} (hmem : α ∈ (⨆ m : ℕ, K_tower m : IntermediateField K Ω)) :
    ∃ m : ℕ, α ∈ K_tower m := by
  let U : IntermediateField K Ω :=
    { carrier := ⋃ m : ℕ, (K_tower m : Set Ω)
      algebraMap_mem' := fun r ↦ Set.mem_iUnion.mpr ⟨0, (K_tower 0).algebraMap_mem r⟩
      add_mem' := fun {x y} hx hy ↦ by
        obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hx
        obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨max m₁ m₂, (K_tower (max m₁ m₂)).add_mem
          (hmono (le_max_left m₁ m₂) hm₁) (hmono (le_max_right m₁ m₂) hm₂)⟩
      mul_mem' := fun {x y} hx hy ↦ by
        obtain ⟨m₁, hm₁⟩ := Set.mem_iUnion.mp hx
        obtain ⟨m₂, hm₂⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨max m₁ m₂, (K_tower (max m₁ m₂)).mul_mem
          (hmono (le_max_left m₁ m₂) hm₁) (hmono (le_max_right m₁ m₂) hm₂)⟩
      inv_mem' := fun {x} hx ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨m, (K_tower m).inv_mem hm⟩ }
  have hle : (⨆ m : ℕ, K_tower m : IntermediateField K Ω) ≤ U :=
    iSup_le fun m x hx ↦ Set.mem_iUnion.mpr ⟨m, hx⟩
  exact Set.mem_iUnion.mp (hle hmem)

/-- Tower-step construction: given an intermediate number field
`E : IntermediateField K (AlgebraicClosure K)`, a geometrically integral curve `C` over `K` with a
Galois cover `π : C ⟶ projectiveLineCurve K`, and a height threshold `n : ℕ`, there exists a
finite extension `E' : IntermediateField K (AlgebraicClosure K)` with `E ≤ E'`, `C(E') ≠ ∅`, and
`∀ α ∈ E' \ E, (n : ℝ) < NumberField.absLogHeight₁ α`. -/
private lemma exists_next_tower_step
    {K : Type u} [Field K] [NumberField K]
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E]
    (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
    [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))]
    (π : C ⟶ PaperLib.AlgebraicGeometry.Curves.projectiveLineCurve K)
    (hπ : π.IsGaloisCover)
    (n : ℕ) :
    ∃ E' : IntermediateField K (AlgebraicClosure K),
      E ≤ E' ∧
      FiniteDimensional K E' ∧
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint E') ∧
      ∀ α : AlgebraicClosure K, α ∈ E' → α ∉ E → (n : ℝ) < NumberField.absLogHeight₁ α := by
  let Ω := AlgebraicClosure K
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have _ : FiniteDimensional ℚ E := Module.Finite.trans K E
  have _ : NumberField E := {}
  by_cases hd1 : PaperLib.AlgebraicGeometry.Curves.Hom.degree π = 1
  · exact ⟨E, le_rfl, inferInstance,
      AlgebraicGeometry.nonempty_rationalPoint_of_degree_eq_one (↥E) π hd1,
      fun _ h1 h2 ↦ absurd h1 h2⟩
  · obtain ⟨L_seq, hL_deg, hL_disj, hL_pts⟩ :=
      AlgebraicGeometry.exists_pairwise_linearDisjoint_specializations_of_galoisCover
        (K := K) (E := E) (Ω := Ω) C π hπ
    have hfin : ∀ i : ℕ, FiniteDimensional E (L_seq i) := fun i ↦ (hL_deg i).1
    have hdeg_eq : ∀ i j : ℕ, Module.finrank E (L_seq i) = Module.finrank E (L_seq j) :=
      fun i j ↦ ((hL_deg i).2).trans ((hL_deg j).2).symm
    have hev := eventually_lt_absLogHeight₁_of_pairwise_linearDisjoint
      (K := E) (Ω := Ω) hL_disj hfin hdeg_eq (n : ℝ)
    obtain ⟨i, hi⟩ := hev.exists
    let _ : FiniteDimensional E (L_seq i) := hfin i
    let E' : IntermediateField K Ω := (L_seq i).restrictScalars K
    have hEE' : E ≤ E' := fun x hx ↦ by
      change x ∈ L_seq i
      exact (L_seq i).algebraMap_mem ⟨x, hx⟩
    let hEquiv : ↥(L_seq i) ≃ₐ[K] ↥E' := AlgEquiv.refl
    have _ : FiniteDimensional K ↥(L_seq i) := Module.Finite.trans E ↥(L_seq i)
    have _ : FiniteDimensional K E' :=
      Module.Finite.of_injective hEquiv.symm.toLinearMap hEquiv.symm.injective
    obtain ⟨pt⟩ := hL_pts i
    have hpt' : Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint E') :=
      ⟨pt.extendScalars hEquiv.toAlgHom⟩
    refine ⟨E', hEE', inferInstance, hpt', fun α hαE' hαE ↦ hi α ⟨hαE', ?_⟩⟩
    rw [SetLike.mem_coe, IntermediateField.mem_bot]
    rintro ⟨⟨x, hx⟩, rfl⟩
    exact hαE hx

/-- Descent along the tower `K_tower`: if every step `K_tower (m + 1) \ K_tower m` has height
strictly exceeding `m`, then any element `α` of `⨆ m, K_tower m` with `absLogHeight₁ α ≤ n`
already belongs to `K_tower n`. -/
private lemma mem_tower_of_absLogHeight₁_le
    {K Ω : Type u} [Field K] [Field Ω] [CharZero Ω] [Algebra K Ω]
    {K_tower : ℕ → IntermediateField K Ω}
    (hmono : Monotone K_tower)
    (hstep : ∀ m : ℕ, ∀ α : Ω,
      α ∈ K_tower (m + 1) → α ∉ K_tower m → (m : ℝ) < NumberField.absLogHeight₁ α)
    {n : ℕ} {α : Ω}
    (hmem : α ∈ (⨆ m : ℕ, K_tower m : IntermediateField K Ω))
    (hle : NumberField.absLogHeight₁ α ≤ (n : ℝ)) :
    α ∈ K_tower n := by
  obtain ⟨m, hm⟩ := mem_iSup_nat_of_monotone hmono hmem
  have hdesc : ∀ k : ℕ, α ∈ K_tower (n + k) → α ∈ K_tower n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk1
      by_cases hk : α ∈ K_tower (n + k)
      · exact ih hk
      · exfalso
        have hgt := hstep (n + k) α hk1 hk
        have hn_le : (n : ℝ) ≤ ((n + k : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right n k
        linarith
  exact hdesc m (hmono (Nat.le_add_left m n) hm)

/-- For every number field `K`, there exists an intermediate field
`L : IntermediateField K (AlgebraicClosure K)` that is algebraic over `K`, pseudo-algebraically
closed (`AlgebraicGeometry.IsPACField L`), and satisfies the Northcott property
`Northcott (NumberField.absLogHeight₁ (K := L))`. -/
theorem exists_intermediateField_isPACField_and_northcott
    (K : Type u) [Field K] [NumberField K] :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      Algebra.IsAlgebraic K L ∧
      AlgebraicGeometry.IsPACField L ∧
      Northcott (NumberField.absLogHeight₁ (K := L)) ∧
      (∀ B : ℝ, 0 < B → {α : L | NumberField.absLogHeight₁ α < B}.Finite) := by
  classical
  let Ω := AlgebraicClosure K
  have _ : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have _ : Countable K := countable_of_numberField K
  obtain ⟨C_seq, hGI, π_seq, hGal, hdom⟩ :=
    AlgebraicGeometry.exists_nat_dominating_of_countable K
  let stepFn : ∀ (n : ℕ) (s : {E : IntermediateField K Ω // FiniteDimensional K E}),
      {E' : IntermediateField K Ω //
        s.1 ≤ E' ∧
        FiniteDimensional K E' ∧
        Nonempty (((C_seq n).toScheme ↘ Spec (.of K)).RationalPoint E') ∧
        ∀ α : Ω, α ∈ E' → α ∉ s.1 → (n : ℝ) < NumberField.absLogHeight₁ α} :=
    fun n s ↦ by
      have _ := hGI n
      have _ := s.2
      have hex := exists_next_tower_step s.1 (C_seq n) (π_seq n) (hGal n) n
      exact ⟨hex.choose, hex.choose_spec⟩
  let towerAux : ℕ → {E : IntermediateField K Ω // FiniteDimensional K E} :=
    Nat.rec ⟨⊥, inferInstance⟩ fun n s ↦ ⟨(stepFn n s).1, (stepFn n s).2.2.1⟩
  let K_tower : ℕ → IntermediateField K Ω := fun n ↦ (towerAux n).1
  have hfin_tower : ∀ n : ℕ, FiniteDimensional K (K_tower n) := fun n ↦ (towerAux n).2
  have hle_succ : ∀ n : ℕ, K_tower n ≤ K_tower (n + 1) := fun n ↦ (stepFn n (towerAux n)).2.1
  have hmono : Monotone K_tower := monotone_nat_of_le_succ hle_succ
  have hpts_step : ∀ n : ℕ,
      Nonempty (((C_seq n).toScheme ↘ Spec (.of K)).RationalPoint (K_tower (n + 1))) :=
    fun n ↦ (stepFn n (towerAux n)).2.2.2.1
  have hht_step : ∀ n : ℕ, ∀ α : Ω,
      α ∈ K_tower (n + 1) → α ∉ K_tower n → (n : ℝ) < NumberField.absLogHeight₁ α :=
    fun n ↦ (stepFn n (towerAux n)).2.2.2.2
  let L : IntermediateField K Ω := ⨆ n : ℕ, K_tower n
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have halgL : Algebra.IsAlgebraic K L := by
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨p, hp0, hpeval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := K) (x : Ω)
    refine ⟨p, hp0, ?_⟩
    apply Subtype.ext
    simpa [Polynomial.aeval_algHom_apply] using hpeval
  have hpts_L : ∀ n : ℕ,
      Nonempty (((C_seq n).toScheme ↘ Spec (.of K)).RationalPoint L) := fun n ↦ by
    obtain ⟨pt⟩ := hpts_step n
    exact ⟨pt.extendScalars (IntermediateField.inclusion (le_iSup K_tower (n + 1)))⟩
  have hcurves : ∀ (C : TauCeti.AlgebraicGeometry.RegularProperCurveCat K)
      [GeometricallyIntegral (C.toScheme ↘ Spec (.of K))],
      Nonempty ((C.toScheme ↘ Spec (.of K)).RationalPoint L) := fun C _ ↦ by
    obtain ⟨n, ⟨p⟩⟩ := hdom C
    obtain ⟨pt⟩ := hpts_L n
    exact ⟨Scheme.Hom.RationalPoint.map (comp_over p.hom (Spec (.of K))) pt⟩
  have hPAC : AlgebraicGeometry.IsPACField L :=
    AlgebraicGeometry.isPACField_of_isAlgebraic_of_forall_curve hcurves
  have hNorthcott : Northcott (NumberField.absLogHeight₁ (K := L)) := by
    refine ⟨fun B ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_ge B
    let _ : FiniteDimensional K (K_tower n) := hfin_tower n
    have _ : FiniteDimensional ℚ (K_tower n) := Module.Finite.trans K (K_tower n)
    have _ : NumberField (K_tower n) := {}
    have hKn_fin : {y : K_tower n | NumberField.absLogHeight₁ y ≤ B}.Finite :=
      (northcott_absLogHeight₁_of_numberField (K_tower n)).finite_le B
    let incl : K_tower n → L := fun y ↦ ⟨y.1, le_iSup K_tower n y.2⟩
    refine (hKn_fin.image incl).subset fun x hx ↦ ?_
    simp only [Set.mem_ofPred_eq] at hx
    have hxΩ : NumberField.absLogHeight₁ (x : Ω) = NumberField.absLogHeight₁ x :=
      NumberField.absLogHeight₁_map L.val.toRingHom x
    have hx_mem : (x : Ω) ∈ K_tower n :=
      mem_tower_of_absLogHeight₁_le hmono hht_step x.2 (by linarith)
    let y : K_tower n := ⟨(x : Ω), hx_mem⟩
    have hyΩ : NumberField.absLogHeight₁ (y : Ω) = NumberField.absLogHeight₁ y :=
      NumberField.absLogHeight₁_map (K_tower n).val.toRingHom y
    refine ⟨y, ?_, rfl⟩
    simp only [Set.mem_ofPred_eq]
    linarith
  exact ⟨L, halgL, hPAC, hNorthcott,
    (northcott_absLogHeight₁_iff_forall_pos_lt_finite L).mp hNorthcott⟩

/-- Formulation of `exists_intermediateField_isPACField_and_northcott` using
`HasNorthcottProperty`. -/
theorem exists_intermediateField_isPACField_and_hasNorthcottProperty
    (K : Type u) [Field K] [NumberField K] :
    ∃ L : IntermediateField K (AlgebraicClosure K),
      Algebra.IsAlgebraic K L ∧
      AlgebraicGeometry.IsPACField L ∧
      HasNorthcottProperty L := by
  obtain ⟨L, halg, hPAC, hN, -⟩ := exists_intermediateField_isPACField_and_northcott K
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact ⟨L, halg, hPAC, (hasNorthcottProperty_iff_northcott L).mpr hN⟩

/-- For every number field `K`, there exists an algebraic field extension `L / K` such that `L` is
pseudo-algebraically closed and has the Northcott property. -/
theorem exists_algebraic_isPACField_and_northcott
    (K : Type u) [Field K] [NumberField K] :
    ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (_ : Algebra K L),
      Algebra.IsAlgebraic K L ∧
      AlgebraicGeometry.IsPACField L ∧
      Northcott (NumberField.absLogHeight₁ (K := L)) ∧
      (∀ B : ℝ, 0 < B → {α : L | NumberField.absLogHeight₁ α < B}.Finite) := by
  obtain ⟨L, halg, hPAC, hN, hfin⟩ := exists_intermediateField_isPACField_and_northcott K
  have hchar : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  exact ⟨L, inferInstance, hchar, inferInstance, halg, hPAC, hN, hfin⟩

/-- Formulation of Proposition 8 (`exists_algebraic_isPACField_and_northcott`) using
`HasNorthcottProperty`. -/
theorem exists_algebraic_isPACField_and_hasNorthcottProperty
    (K : Type u) [Field K] [NumberField K] :
    ∃ (L : Type u) (_ : Field L) (_ : CharZero L) (_ : Algebra K L),
      Algebra.IsAlgebraic K L ∧
      AlgebraicGeometry.IsPACField L ∧
      HasNorthcottProperty L := by
  obtain ⟨L, hF, hchar, hAlg, halg, hPAC, hN, -⟩ := exists_algebraic_isPACField_and_northcott K
  exact ⟨L, hF, hchar, hAlg, halg, hPAC, (hasNorthcottProperty_iff_northcott L).mpr hN⟩

end Papers.arxiv_2401_03730
