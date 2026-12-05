module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clinton Conley, Colin Jahel, Aristotelis
   Panagiotopoulos, "QUASI-INVARIANT MEASURES CONCENTRATING ON COUNTABLE STRUCTURES",
   arXiv:2408.07454, https://arxiv.org/abs/2408.07454, DOI:
   https://doi.org/10.1017/jsl.2025.10133. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Group.QuasiInvariant
public import PaperLib.ModelTheory.Encoding.LogicAction.OrbitPolish
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions and Orbit-Completion Preliminaries for Quasi-Random Countable Structures

This module formalizes the foundational definitions and background orbit-completion reduction of
Clinton Conley, Colin Jahel, and Aristotelis Panagiotopoulos, *Quasi-invariant measures
concentrating on countable structures*, `arXiv:2408.07454` (published in *Journal of Symbolic
Logic*, DOI `10.1017/jsl.2025.10133`), under standard Lean axioms:

1. **Quasi-random structures (`IsQuasiRandom`, `IsCountablyQuasiRandom`)**: existence of a
   `Equiv.Perm V`-quasi-invariant Borel probability measure on `L.StructureSpace V` giving full
   measure `1` to the isomorphism orbit `N.isoClass`, together with bijection-independent transfer
   for arbitrary countably infinite `L`-structures.
2. **Highly algebraic structures (`IsHighlyAlgebraic`, `algebraicCore`)**: outside every finite
   subset `F`, some finite tuple `a` has automorphism algebraic closure `tupleAutAcl L a` not
   contained in `F ∪ Set.range a`; equivalently, the `Aut(M)`-invariant algebraic core
   `algebraicCore L M = ⋃ n, ⋃ a : Fin n → M, tupleAutAcl L a \ Set.range a` is infinite.
3. **Relation-captured ultrahomogeneous expansion (`exists_rUltrahomogeneous_expansion`)**:
   orbit completion embeds any countable `L`-structure into a countable language `L'` and an
   `R`-ultrahomogeneous expansion preserving its `L`-reduct, pointwise tuple stabilizers, and
   automorphism algebraic closures.
4. **Radon–Nikodym cocycles (`IsRNCocycle`, `IsLogRNCocycle`)**: jointly Borel multiplicative and
   additive Radon–Nikodym cocycles associated with `MeasureTheory.smulNNRNCocycle`.

## Main declarations

- `Papers.arxiv_2408_07454.IsQuasiRandom`,
  `Papers.arxiv_2408_07454.IsCountablyQuasiRandom`
- `Papers.arxiv_2408_07454.IsHighlyAlgebraic`,
  `Papers.arxiv_2408_07454.algebraicCore`,
  `Papers.arxiv_2408_07454.not_isHighlyAlgebraic_iff_finite_algebraicCore`
- `Papers.arxiv_2408_07454.exists_rUltrahomogeneous_expansion`,
  `Papers.arxiv_2408_07454.exists_rUltrahomogeneous_structureSpace_expansion`
- `Papers.arxiv_2408_07454.IsRNCocycle`,
  `Papers.arxiv_2408_07454.IsLogRNCocycle`

## Source correspondence

- `main.tex` (`arXiv:2408.07454`):
  - Section 1, p. 2 (`main.tex:92`): `IsQuasiRandom`, `IsCountablyQuasiRandom`
  - Definition 1 (`main.tex:93-95`): `IsHighlyAlgebraic`, `isHighlyAlgebraic_iff_finset`,
    `not_isHighlyAlgebraic_iff`, `algebraicCore`
  - Section 1, p. 2 (`main.tex:110-115`): `IsRNCocycle`, `IsLogRNCocycle`
  - Lemma 4, `\label{L:Ultrahomogeneous}` (`main.tex:151-156`):
    `exists_rUltrahomogeneous_expansion`, `exists_rUltrahomogeneous_structureSpace_expansion`

## Formalization Notes

None.
-/

public section

universe u v u' v' w w'

namespace Papers.arxiv_2408_07454

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language MeasureTheory Set Topology
open scoped Pointwise PaperLib.FirstOrder.Language.AutGroup

/-! ### Section 1: Quasi-random structures in the logic action -/

section QuasiRandom

variable {L : Language.{u, v}} {V : Type w} {W : Type w'} {M : Type w}

/-- A structure `N : StructureSpace L V` on carrier `V` is **quasi-random** if `StructureSpace L V`
admits an `Equiv.Perm V`-quasi-invariant Borel probability measure giving measure `1` to the
isomorphism class `N.isoClass`. -/
def IsQuasiRandom [MeasurableSpace V] (N : StructureSpace L V) : Prop :=
  ∃ μ : Measure (StructureSpace L V),
    IsProbabilityMeasure μ ∧
      IsSMulQuasiInvariant (Equiv.Perm V) (StructureSpace L V) μ ∧
      μ N.isoClass = 1

/-- Unfolding identity for `IsQuasiRandom`. -/
theorem isQuasiRandom_def [MeasurableSpace V] (N : StructureSpace L V) :
    IsQuasiRandom N =
      ∃ μ : Measure (StructureSpace L V),
        IsProbabilityMeasure μ ∧
          IsSMulQuasiInvariant (Equiv.Perm V) (StructureSpace L V) μ ∧
          μ N.isoClass = 1 := by
  rfl

/-- Characterization of `IsQuasiRandom`. -/
@[simp, grind =] theorem isQuasiRandom_iff [MeasurableSpace V] {N : StructureSpace L V} :
    IsQuasiRandom N ↔
      ∃ μ : Measure (StructureSpace L V),
        IsProbabilityMeasure μ ∧
          IsSMulQuasiInvariant (Equiv.Perm V) (StructureSpace L V) μ ∧
          μ N.isoClass = 1 := by
  rfl

/-- Isomorphic points of `StructureSpace L V` share the same `IsQuasiRandom` status. -/
theorem isQuasiRandom_iff_of_isoSetoid [MeasurableSpace V] {S T : StructureSpace L V}
    (h : StructureSpace.isoSetoid L V S T) :
    IsQuasiRandom S ↔ IsQuasiRandom T := by
  have hiso : S.isoClass = T.isoClass := StructureSpace.isoClass_eq_isoClass_iff.mpr h
  simp [isQuasiRandom_iff, hiso]

/-- Relabelling `N` by `g : Equiv.Perm V` preserves `IsQuasiRandom`. -/
@[grind =] theorem isQuasiRandom_smul_iff [MeasurableSpace V] (g : Equiv.Perm V)
    (N : StructureSpace L V) :
    IsQuasiRandom (g • N) ↔ IsQuasiRandom N := by
  simp [isQuasiRandom_iff]

/-- Any structure admitting an `Equiv.Perm V`-invariant probability measure on its isomorphism
class is quasi-random. -/
theorem isQuasiRandom_of_exists_invariant_measure [MeasurableSpace V] {N : StructureSpace L V}
    (h : ∃ μ : Measure (StructureSpace L V),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (Equiv.Perm V) (StructureSpace L V) μ ∧
        μ N.isoClass = 1) :
    IsQuasiRandom N := by
  rcases h with ⟨μ, hprob, hinv, hsupp⟩
  exact isQuasiRandom_iff.mpr ⟨μ, hprob, inferInstance, hsupp⟩

private theorem preimage_mapEquiv_isoClass (e : V ≃ W) (N : StructureSpace L V) :
    StructureSpace.mapEquiv e ⁻¹' (N.mapEquiv e).isoClass = N.isoClass := by
  ext T
  rw [Set.mem_preimage, StructureSpace.mem_isoClass_iff, StructureSpace.mem_isoClass_iff,
    ← StructureSpace.isoSetoid_apply, ← StructureSpace.isoSetoid_apply]
  exact StructureSpace.isoSetoid_mapEquiv_iff e

private theorem borelSpace_of_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] : BorelSpace X := by
  refine ⟨?_⟩
  ext s
  constructor <;> intro _
  · exact MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s)
  · exact MeasurableSet.of_discrete

/-- Transporting `StructureSpace L V` along a bijection `e : V ≃ W` between countable discrete
measurable carriers preserves `IsQuasiRandom`. -/
theorem isQuasiRandom_mapEquiv_iff [MeasurableSpace V] [MeasurableSpace W]
    [DiscreteMeasurableSpace V] [DiscreteMeasurableSpace W]
    [∀ n, Countable (L.Relations n)] [∀ n, Countable (L.Functions n)]
    [Countable V] [Countable W]
    (e : V ≃ W) (N : StructureSpace L V) :
    IsQuasiRandom (N.mapEquiv e) ↔ IsQuasiRandom N := by
  let _ : TopologicalSpace V := ⊥
  let _ : DiscreteTopology V := ⟨rfl⟩
  let _ : PolishSpace V := inferInstance
  let _ : BorelSpace V := borelSpace_of_discrete V
  let _ : TopologicalSpace W := ⊥
  let _ : DiscreteTopology W := ⟨rfl⟩
  let _ : PolishSpace W := inferInstance
  let _ : BorelSpace W := borelSpace_of_discrete W
  constructor
  · rintro ⟨μW, hprobW, hqiW, hfullW⟩
    let Φ := StructureSpace.mapMeasurableEquiv (L := L) e.symm
    refine ⟨μW.map Φ,
      ⟨by rw [Measure.map_apply Φ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
      ?_, ?_⟩
    · rw [isSMulQuasiInvariant_iff]
      intro g s hs hμs
      rw [Measure.map_apply Φ.measurable hs] at hμs
      have hmeas_smul : Measurable (g • · : StructureSpace L V → StructureSpace L V) :=
        measurable_const_smul g
      rw [Measure.map_apply Φ.measurable (hmeas_smul hs)]
      have hpre : Φ ⁻¹' ((g • ·) ⁻¹' s) = (e.permCongr g • ·) ⁻¹' (Φ ⁻¹' s) := by
        ext T
        simp only [Set.mem_preimage, Φ, StructureSpace.coe_mapMeasurableEquiv]
        have hsmul : (e.symm.permCongr (e.permCongr g)) • T.mapEquiv e.symm =
            (e.permCongr g • T).mapEquiv e.symm := (StructureSpace.mapEquiv_smul e.symm _ T).symm
        have hg : e.symm.permCongr (e.permCongr g) = g := by
          ext x; simp [Equiv.permCongr_def]
        rw [hg] at hsmul
        rw [← hsmul]
      rw [hpre]
      exact IsSMulQuasiInvariant.measure_preimage_smul_null (e.permCongr g) hμs
    · rw [Measure.map_apply Φ.measurable (StructureSpace.measurableSet_isoClass N)]
      have hpre : Φ ⁻¹' N.isoClass = (N.mapEquiv e).isoClass := by
        ext T
        simp only [Set.mem_preimage, Φ, StructureSpace.coe_mapMeasurableEquiv]
        have hN : (N.mapEquiv e).mapEquiv e.symm = N := by
          rw [← StructureSpace.mapEquiv_symm]
          exact (StructureSpace.mapEquiv (L := L) e).symm_apply_apply N
        conv_lhs => rw [← hN]
        rw [StructureSpace.mem_isoClass_iff, StructureSpace.mem_isoClass_iff,
          ← StructureSpace.isoSetoid_apply, ← StructureSpace.isoSetoid_apply]
        exact StructureSpace.isoSetoid_mapEquiv_iff e.symm
      rw [hpre, hfullW]
  · rintro ⟨μV, hprobV, hqiV, hfullV⟩
    let Φ := StructureSpace.mapMeasurableEquiv (L := L) e
    refine ⟨μV.map Φ,
      ⟨by rw [Measure.map_apply Φ.measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
      ?_, ?_⟩
    · rw [isSMulQuasiInvariant_iff]
      intro g s hs hμs
      rw [Measure.map_apply Φ.measurable hs] at hμs
      have hmeas_smul : Measurable (g • · : StructureSpace L W → StructureSpace L W) :=
        measurable_const_smul g
      rw [Measure.map_apply Φ.measurable (hmeas_smul hs)]
      have hpre : Φ ⁻¹' ((g • ·) ⁻¹' s) = (e.symm.permCongr g • ·) ⁻¹' (Φ ⁻¹' s) := by
        ext T
        simp only [Set.mem_preimage, Φ, StructureSpace.coe_mapMeasurableEquiv]
        have hsmul : (e.permCongr (e.symm.permCongr g)) • T.mapEquiv e =
            (e.symm.permCongr g • T).mapEquiv e := (StructureSpace.mapEquiv_smul e _ T).symm
        have hg : e.permCongr (e.symm.permCongr g) = g := by
          ext y; simp [Equiv.permCongr_def]
        rw [hg] at hsmul
        rw [← hsmul]
      rw [hpre]
      exact IsSMulQuasiInvariant.measure_preimage_smul_null (e.symm.permCongr g) hμs
    · rw [Measure.map_apply Φ.measurable (StructureSpace.measurableSet_isoClass (N.mapEquiv e))]
      simp only [Φ, StructureSpace.coe_mapMeasurableEquiv]
      rw [preimage_mapEquiv_isoClass, hfullV]

/-- A countably infinite `L`-structure `M` is **quasi-random** if transporting `M` onto `ℕ` along a
bijection `e : M ≃ ℕ` yields a quasi-random point of `StructureSpace L ℕ`. -/
def IsCountablyQuasiRandom (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∃ e : M ≃ ℕ, IsQuasiRandom ((StructureSpace.ofStructure L M).mapEquiv e)

/-- Unfolding identity for `IsCountablyQuasiRandom`. -/
theorem isCountablyQuasiRandom_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsCountablyQuasiRandom L M =
      ∃ e : M ≃ ℕ, IsQuasiRandom ((StructureSpace.ofStructure L M).mapEquiv e) := by
  rfl

/-- On any countably infinite `L`-structure `M`, `IsCountablyQuasiRandom L M` is independent of the
chosen enumeration `e : M ≃ ℕ`. -/
theorem isCountablyQuasiRandom_iff_of_equiv [L.Structure M] (e : M ≃ ℕ) :
    IsCountablyQuasiRandom L M ↔ IsQuasiRandom ((StructureSpace.ofStructure L M).mapEquiv e) := by
  constructor
  · rintro ⟨e', he'⟩
    have hiso : StructureSpace.isoSetoid L ℕ
        ((StructureSpace.ofStructure L M).mapEquiv e')
        ((StructureSpace.ofStructure L M).mapEquiv e) := by
      let g : Equiv.Perm ℕ := e'.symm.trans e
      refine StructureSpace.isoSetoid_iff_exists_perm_smul_eq.mpr ⟨g, ?_⟩
      have htr := StructureSpace.mapEquiv_trans (L := L) e' g
      have heg : e'.trans g = e := by ext x; simp [g]
      rw [heg] at htr
      have h1 : ((StructureSpace.ofStructure L M).mapEquiv e').mapEquiv g =
          (StructureSpace.ofStructure L M).mapEquiv e := by
        simpa using (Equiv.congr_fun htr (StructureSpace.ofStructure L M)).symm
      have h2 : ((StructureSpace.ofStructure L M).mapEquiv e').mapEquiv g =
          g • (StructureSpace.ofStructure L M).mapEquiv e' := by
        ext n s x <;> simp [StructureSpace.relEval_smul, StructureSpace.funEval_smul]
      exact h2.symm.trans h1
    exact (isQuasiRandom_iff_of_isoSetoid hiso).mp he'
  · exact fun h ↦ ⟨e, h⟩

/-- For `N : StructureSpace L ℕ`, `IsCountablyQuasiRandom L ℕ` on `N.toStructure` coincides with
`IsQuasiRandom N`. -/
@[simp] theorem isCountablyQuasiRandom_toStructure_iff (N : StructureSpace L ℕ) :
    @IsCountablyQuasiRandom L ℕ N.toStructure ↔ IsQuasiRandom N := by
  let _ : L.Structure ℕ := N.toStructure
  rw [isCountablyQuasiRandom_iff_of_equiv (_root_.Equiv.refl ℕ)]
  have hid : (@StructureSpace.ofStructure L ℕ N.toStructure).mapEquiv (_root_.Equiv.refl ℕ) = N :=
    by simp
  rw [hid]

end QuasiRandom

/-! ### Section 2: Highly algebraic structures and the minimal algebraic core -/

section HighlyAlgebraic

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}

/-- An `L`-structure `M` is **highly algebraic** if for every finite subset `F ⊆ M` there exists a
finite tuple `a : Fin n → M` whose automorphism algebraic closure `tupleAutAcl L a` is not
contained in `F ∪ Set.range a`. -/
def IsHighlyAlgebraic (L : Language.{u, v}) (M : Type w) [L.Structure M] : Prop :=
  ∀ F : Set M, F.Finite → ∃ (n : ℕ) (a : Fin n → M), ¬ tupleAutAcl L a ⊆ F ∪ Set.range a

/-- Unfolding identity for `IsHighlyAlgebraic`. -/
theorem isHighlyAlgebraic_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    IsHighlyAlgebraic L M =
      ∀ F : Set M, F.Finite → ∃ (n : ℕ) (a : Fin n → M), ¬ tupleAutAcl L a ⊆ F ∪ Set.range a := by
  rfl

/-- Characterization of `IsHighlyAlgebraic`. -/
@[simp, grind =] theorem isHighlyAlgebraic_iff [L.Structure M] :
    IsHighlyAlgebraic L M ↔
      ∀ F : Set M, F.Finite → ∃ (n : ℕ) (a : Fin n → M), ¬ tupleAutAcl L a ⊆ F ∪ Set.range a := by
  rfl

/-- Finset formulation of `IsHighlyAlgebraic`. -/
theorem isHighlyAlgebraic_iff_finset [L.Structure M] :
    IsHighlyAlgebraic L M ↔
      ∀ F : Finset M, ∃ (n : ℕ) (a : Fin n → M), ¬ tupleAutAcl L a ⊆ (F : Set M) ∪ Set.range a :=
  ⟨fun h F ↦ h F F.finite_toSet, fun h F hF ↦ by
    obtain ⟨F₀, rfl⟩ := hF.exists_finset_coe
    exact h F₀⟩

/-- An `L`-structure `M` is **not** highly algebraic iff there exists a finite set `B ⊆ M` such
that `tupleAutAcl L a ⊆ Set.range a ∪ B` for every finite tuple `a` in `M`. -/
theorem not_isHighlyAlgebraic_iff [L.Structure M] :
    ¬ IsHighlyAlgebraic L M ↔
      ∃ B : Set M, B.Finite ∧ ∀ {n : ℕ} (a : Fin n → M), tupleAutAcl L a ⊆ Set.range a ∪ B := by
  simp only [IsHighlyAlgebraic, not_forall, not_exists, Classical.not_not]
  refine ⟨fun ⟨B, hB, hall⟩ ↦ ⟨B, hB, fun a ↦ (hall _ a).trans (Set.union_comm _ _).subset⟩,
    fun ⟨B, hB, hall⟩ ↦ ⟨B, hB, fun n a ↦ (hall a).trans (Set.union_comm _ _).subset⟩⟩

private theorem isHighlyAlgebraic_of_equiv_imp [L.Structure M] [L.Structure N] (e : M ≃[L] N)
    (hM : IsHighlyAlgebraic L M) : IsHighlyAlgebraic L N := by
  intro F hF
  obtain ⟨n, a, ha⟩ := hM (e ⁻¹' F) (hF.preimage e.injective.injOn)
  refine ⟨n, e ∘ a, fun hsub ↦ ha fun x hx ↦ ?_⟩
  have hex : e x ∈ tupleAutAcl L (e ∘ a) := by
    rw [← PaperLib.FirstOrder.Language.Equiv.image_tupleAutAcl]
    exact ⟨x, hx, rfl⟩
  cases hsub hex with
  | inl hF' => exact Or.inl hF'
  | inr hrange =>
    rcases hrange with ⟨i, hi⟩
    exact Or.inr ⟨i, e.injective hi⟩

/-- Isomorphic `L`-structures share the same `IsHighlyAlgebraic` status. -/
theorem isHighlyAlgebraic_iff_of_equiv [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    IsHighlyAlgebraic L M ↔ IsHighlyAlgebraic L N :=
  ⟨isHighlyAlgebraic_of_equiv_imp e, isHighlyAlgebraic_of_equiv_imp e.symm⟩

/-- Two structures on the same carrier with identical permutation automorphism groups have the same
`IsHighlyAlgebraic` status. -/
theorem isHighlyAlgebraic_iff_of_aut_eq {L₁ : Language.{u, v}} {L₂ : Language.{u', v'}}
    (S₁ : L₁.Structure M) (S₂ : L₂.Structure M)
    (haut : ∀ σ : Equiv.Perm M,
      (∃ g₁ : @Language.Equiv L₁ M M S₁ S₁, @Language.Equiv.toEquiv L₁ M M S₁ S₁ g₁ = σ) ↔
      (∃ g₂ : @Language.Equiv L₂ M M S₂ S₂, @Language.Equiv.toEquiv L₂ M M S₂ S₂ g₂ = σ)) :
    @IsHighlyAlgebraic L₁ M S₁ ↔ @IsHighlyAlgebraic L₂ M S₂ := by
  let _ : L₁.Structure M := S₁
  let _ : L₂.Structure M := S₂
  simp only [IsHighlyAlgebraic, tupleAutAcl_eq_of_aut_eq haut]

/-- Orbit completion preserves `IsHighlyAlgebraic` on `StructureSpace L V`. -/
theorem isHighlyAlgebraic_orbitCompletion_iff {V : Type w} (S : StructureSpace L V) :
    @IsHighlyAlgebraic (@orbitLanguage L V S.toStructure) V S.orbitCompletion.toStructure ↔
      @IsHighlyAlgebraic L V S.toStructure := by
  simp only [IsHighlyAlgebraic, StructureSpace.tupleAutAcl_orbitCompletion]

/-- Every structure without algebraicity is not highly algebraic. -/
theorem not_isHighlyAlgebraic_of_hasNoAlgebraicity [L.Structure M]
    (h : HasNoAlgebraicity L M) : ¬ IsHighlyAlgebraic L M := by
  rw [not_isHighlyAlgebraic_iff]
  refine ⟨∅, Set.finite_empty, fun a ↦ ?_⟩
  rw [(hasNoAlgebraicity_iff_forall_tuple.mp h) a, Set.union_empty]

/-- Every structure on a finite carrier is not highly algebraic. -/
theorem not_isHighlyAlgebraic_of_finite [L.Structure M] [Finite M] : ¬ IsHighlyAlgebraic L M := by
  rw [not_isHighlyAlgebraic_iff]
  exact ⟨Set.univ, Set.toFinite Set.univ, fun _ ↦ by simp⟩

/-- The canonical minimal **algebraic core** of `M`, collecting all elements algebraic over some
finite tuple `a` outside `Set.range a`. -/
def algebraicCore (L : Language.{u, v}) (M : Type w) [L.Structure M] : Set M :=
  ⋃ (n : ℕ) (a : Fin n → M), tupleAutAcl L a \ Set.range a

/-- Unfolding identity for `algebraicCore`. -/
theorem algebraicCore_def (L : Language.{u, v}) (M : Type w) [L.Structure M] :
    algebraicCore L M = ⋃ (n : ℕ) (a : Fin n → M), tupleAutAcl L a \ Set.range a := by
  rfl

/-- Membership characterization for `algebraicCore L M`. -/
@[simp, grind =] theorem mem_algebraicCore_iff [L.Structure M] {x : M} :
    x ∈ algebraicCore L M ↔ ∃ (n : ℕ) (a : Fin n → M), x ∈ tupleAutAcl L a ∧ x ∉ Set.range a := by
  simp [algebraicCore]

/-- Every tuple's algebraic closure is contained in `Set.range a ∪ algebraicCore L M`. -/
theorem tupleAutAcl_subset_union_algebraicCore [L.Structure M] {n : ℕ} (a : Fin n → M) :
    tupleAutAcl L a ⊆ Set.range a ∪ algebraicCore L M := by
  intro x hx
  by_cases hxa : x ∈ Set.range a
  · exact Or.inl hxa
  · exact Or.inr (mem_algebraicCore_iff.mpr ⟨n, a, hx, hxa⟩)

/-- Any set `B` absorbing all nontrivial tuple algebraic closures contains `algebraicCore L M`. -/
theorem algebraicCore_subset_of_forall_tupleAutAcl_subset [L.Structure M] {B : Set M}
    (hB : ∀ {n : ℕ} (a : Fin n → M), tupleAutAcl L a ⊆ Set.range a ∪ B) :
    algebraicCore L M ⊆ B := by
  rintro x ⟨_, ⟨n, rfl⟩, _, ⟨a, rfl⟩, hx, hxa⟩
  exact (hB a hx).resolve_left hxa

/-- `M` is not highly algebraic iff its canonical minimal algebraic core `algebraicCore L M` is
finite. -/
theorem not_isHighlyAlgebraic_iff_finite_algebraicCore [L.Structure M] :
    ¬ IsHighlyAlgebraic L M ↔ (algebraicCore L M).Finite := by
  rw [not_isHighlyAlgebraic_iff]
  exact ⟨fun ⟨B, hB, hall⟩ ↦ hB.subset (algebraicCore_subset_of_forall_tupleAutAcl_subset hall),
    fun hfin ↦ ⟨algebraicCore L M, hfin, fun a ↦ tupleAutAcl_subset_union_algebraicCore a⟩⟩

/-- Every isomorphism `e : M ≃[L] N` maps `algebraicCore L M` onto `algebraicCore L N`. -/
theorem image_algebraicCore_of_equiv [L.Structure M] [L.Structure N] (e : M ≃[L] N) :
    e '' algebraicCore L M = algebraicCore L N := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, a, hxa, hxnot⟩ := mem_algebraicCore_iff.mp hx
    refine mem_algebraicCore_iff.mpr ⟨n, e ∘ a, ?_, ?_⟩
    · rw [← PaperLib.FirstOrder.Language.Equiv.image_tupleAutAcl]
      exact ⟨x, hxa, rfl⟩
    · rintro ⟨i, hi⟩
      exact hxnot ⟨i, e.injective hi⟩
  · intro hy
    obtain ⟨n, b, hyb, hynot⟩ := mem_algebraicCore_iff.mp hy
    refine ⟨e.symm y, mem_algebraicCore_iff.mpr ⟨n, e.symm ∘ b, ?_, ?_⟩, e.apply_symm_apply y⟩
    · rw [← PaperLib.FirstOrder.Language.Equiv.image_tupleAutAcl]
      exact ⟨y, hyb, rfl⟩
    · rintro ⟨i, hi⟩
      apply hynot
      refine ⟨i, ?_⟩
      simpa using congrArg e hi

/-- Under the logic action on `StructureSpace L V`, `algebraicCore` transforms covariantly:
`algebraicCore L (g • S) = g • algebraicCore L S`. -/
theorem algebraicCore_smul {V : Type w} (g : Equiv.Perm V) (S : StructureSpace L V) :
    @algebraicCore L V (g • S).toStructure = g • @algebraicCore L V S.toStructure := by
  have heq : g '' @algebraicCore L V S.toStructure =
      @algebraicCore L V (g • S).toStructure := by
    rw [StructureSpace.toStructure_smul]
    exact @image_algebraicCore_of_equiv L V V S.toStructure
      (@Equiv.inducedStructure L V V S.toStructure g)
      (@Equiv.inducedStructureEquiv L V V S.toStructure g)
  rw [← heq]
  ext x
  simp only [Set.mem_image, Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def,
    Equiv.Perm.inv_def]
  exact ⟨fun ⟨y, hy, hgy⟩ ↦ hgy ▸ (g.symm_apply_apply y).symm ▸ hy,
    fun hx ↦ ⟨g.symm x, hx, g.apply_symm_apply x⟩⟩

end HighlyAlgebraic

/-! ### Section 3: Relation-captured ultrahomogeneous expansion (Lemma 4) -/

section OrbitCompletionExpansion

/-- **Relation-captured ultrahomogeneous expansion (Lemma 4).** Every countable `L`-structure `M`
in a countable language `L` admits an injective language morphism `φ : L →ᴸ L'` into a countable
language `L'` and an `R`-ultrahomogeneous `L'`-structure on `M` whose `φ`-reduct is `M`, with the
same tuple stabilizers and the same automorphism algebraic closures for all tuples. -/
theorem exists_rUltrahomogeneous_expansion (L : Language.{u, v}) (M : Type w) [L.Structure M]
    [Countable M] [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)] :
    ∃ (L' : Language.{u, max v w}) (φ : L →ᴸ L') (S' : L'.Structure M),
      (∀ n, Countable (L'.Functions n)) ∧
      (∀ n, Countable (L'.Relations n)) ∧
      φ.Injective ∧
      @IsRUltrahomogeneous L' M S' ∧
      @LHom.reduct L L' φ M S' = ‹L.Structure M› ∧
      (∀ {n : ℕ} (a : Fin n → M), @tupleAutAcl L' M S' n a = tupleAutAcl L a) ∧
      (∀ {n : ℕ} (a : Fin n → M) (σ : Equiv.Perm M),
        (∃ g' : @Language.Equiv L' M M S' S',
          g' ∈ @autFixingSubgroup L' M S' (Set.range a) ∧
            @Language.Equiv.toEquiv L' M M S' S' g' = σ) ↔
          (∃ g : M ≃[L] M, g ∈ autFixingSubgroup L (Set.range a) ∧ g.toEquiv = σ)) := by
  refine ⟨orbitLanguage L M, orbitInclusion L M,
    (inferInstance : (orbitLanguage L M).Structure (OrbitExpanded L M)),
    fun n ↦ inferInstanceAs (Countable (L.Functions n)),
    countable_orbitLanguage_relations L M,
    orbitInclusion_injective L M,
    isRUltrahomogeneous_orbitExpanded (L := L) (M := M),
    reduct_orbitExpanded (L := L) (M := M),
    fun a ↦ tupleAutAcl_orbitExpanded (L := L) (M := M) a,
    fun a σ ↦ ?_⟩
  constructor
  · rintro ⟨g', hg', rfl⟩
    let g'₀ : OrbitExpanded L M ≃[orbitLanguage L M] OrbitExpanded L M := g'
    refine ⟨(autEquivOrbitExpanded L M).symm g'₀, fun x hx ↦ ?_,
      autEquivOrbitExpanded_symm_toEquiv (L := L) (M := M) g'₀⟩
    rw [autEquivOrbitExpanded_symm_apply]
    exact hg' x hx
  · rintro ⟨g, hg, rfl⟩
    refine ⟨autEquivOrbitExpanded L M g, fun x hx ↦ ?_,
      autEquivOrbitExpanded_toEquiv (L := L) (M := M) g⟩
    change autEquivOrbitExpanded L M g x = x
    rw [autEquivOrbitExpanded_apply]
    exact hg x hx

/-- `StructureSpace` formulation of Lemma 4 via `StructureSpace.orbitCompletion`. -/
theorem exists_rUltrahomogeneous_structureSpace_expansion {L : Language.{u, v}} {V : Type w}
    [Countable V] [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (N : StructureSpace L V) :
    (∀ n, Countable ((@orbitLanguage L V N.toStructure).Functions n)) ∧
    (∀ n, Countable ((@orbitLanguage L V N.toStructure).Relations n)) ∧
    (@orbitInclusion L V N.toStructure).Injective ∧
    @IsRUltrahomogeneous (@orbitLanguage L V N.toStructure) V N.orbitCompletion.toStructure ∧
    LHom.reductStructureSpace (@orbitInclusion L V N.toStructure) N.orbitCompletion = N ∧
    (∀ {n : ℕ} (a : Fin n → V),
      @tupleAutAcl (@orbitLanguage L V N.toStructure) V N.orbitCompletion.toStructure n a =
        @tupleAutAcl L V N.toStructure n a) := by
  refine ⟨fun n ↦ inferInstanceAs (Countable (L.Functions n)),
    @countable_orbitLanguage_relations L V N.toStructure _ _,
    @orbitInclusion_injective L V N.toStructure,
    StructureSpace.isRUltrahomogeneous_orbitCompletion N,
    StructureSpace.reductStructureSpace_orbitCompletion N,
    fun a ↦ StructureSpace.tupleAutAcl_orbitCompletion N a⟩

end OrbitCompletionExpansion

/-! ### Section 4: Measurable Radon–Nikodym cocycles -/

section RNCocycle

variable {G : Type*} {X : Type*} [Group G] [MeasurableSpace G] [MulAction G X] [MeasurableSpace X]

/-- A function `c : G → X → ℝ` is a **multiplicative Radon–Nikodym cocycle** for a measure
`μ : Measure X` under a Borel `G`-action if `(g, x) ↦ c g x` is jointly measurable, strictly
positive, satisfies the strict 1-cocycle identities `c 1 x = 1` and
`c (g * h) x = c g (h • x) * c h x` everywhere, and represents `(smulNNRNCocycle μ g · : X → ℝ)`
`μ`-almost everywhere for every `g : G`. -/
def IsRNCocycle (μ : Measure X) (c : G → X → ℝ) : Prop :=
  Measurable (Function.uncurry c) ∧
    (∀ x : X, c 1 x = 1) ∧
    (∀ (g : G) (x : X), 0 < c g x) ∧
    (∀ (g h : G) (x : X), c (g * h) x = c g (h • x) * c h x) ∧
    (∀ g : G, (fun x ↦ c g x) =ᵐ[μ] fun x ↦ (MeasureTheory.smulNNRNCocycle μ g x : ℝ))

/-- Unfolding identity for `IsRNCocycle`. -/
theorem isRNCocycle_def (μ : Measure X) (c : G → X → ℝ) :
    IsRNCocycle μ c =
      (Measurable (Function.uncurry c) ∧
        (∀ x : X, c 1 x = 1) ∧
        (∀ (g : G) (x : X), 0 < c g x) ∧
        (∀ (g h : G) (x : X), c (g * h) x = c g (h • x) * c h x) ∧
        (∀ g : G, (fun x ↦ c g x) =ᵐ[μ] fun x ↦ (MeasureTheory.smulNNRNCocycle μ g x : ℝ))) := by
  rfl

/-- Characterization of `IsRNCocycle`. -/
@[simp] theorem isRNCocycle_iff {μ : Measure X} {c : G → X → ℝ} :
    IsRNCocycle μ c ↔
      Measurable (Function.uncurry c) ∧
        (∀ x : X, c 1 x = 1) ∧
        (∀ (g : G) (x : X), 0 < c g x) ∧
        (∀ (g h : G) (x : X), c (g * h) x = c g (h • x) * c h x) ∧
        (∀ g : G, (fun x ↦ c g x) =ᵐ[μ] fun x ↦ (MeasureTheory.smulNNRNCocycle μ g x : ℝ)) := by
  rfl

/-- A function `cL : G → X → ℝ` is an **additive (logarithmic) Radon–Nikodym cocycle** for `μ` if
`(g, x) ↦ cL g x` is jointly measurable, satisfies `cL 1 x = 0` and
`cL (g * h) x = cL g (h • x) + cL h x` everywhere, and `Real.exp (cL g x)` agrees `μ`-almost
everywhere with `(smulNNRNCocycle μ g x : ℝ)` for every `g : G`. -/
def IsLogRNCocycle (μ : Measure X) (cL : G → X → ℝ) : Prop :=
  Measurable (Function.uncurry cL) ∧
    (∀ x : X, cL 1 x = 0) ∧
    (∀ (g h : G) (x : X), cL (g * h) x = cL g (h • x) + cL h x) ∧
    (∀ g : G, (fun x ↦ Real.exp (cL g x)) =ᵐ[μ] fun x ↦ (MeasureTheory.smulNNRNCocycle μ g x : ℝ))

/-- Unfolding identity for `IsLogRNCocycle`. -/
theorem isLogRNCocycle_def (μ : Measure X) (cL : G → X → ℝ) :
    IsLogRNCocycle μ cL =
      (Measurable (Function.uncurry cL) ∧
        (∀ x : X, cL 1 x = 0) ∧
        (∀ (g h : G) (x : X), cL (g * h) x = cL g (h • x) + cL h x) ∧
        (∀ g : G,
          (fun x ↦ Real.exp (cL g x)) =ᵐ[μ] fun x ↦ (MeasureTheory.smulNNRNCocycle μ g x : ℝ))) :=
  by rfl

/-- Characterization of `IsLogRNCocycle`. -/
@[simp] theorem isLogRNCocycle_iff {μ : Measure X} {cL : G → X → ℝ} :
    IsLogRNCocycle μ cL ↔
      Measurable (Function.uncurry cL) ∧
        (∀ x : X, cL 1 x = 0) ∧
        (∀ (g h : G) (x : X), cL (g * h) x = cL g (h • x) + cL h x) ∧
        (∀ g : G,
          (fun x ↦ Real.exp (cL g x)) =ᵐ[μ] fun x ↦ (MeasureTheory.smulNNRNCocycle μ g x : ℝ)) :=
  by rfl

/-- Taking `Real.log` converts any multiplicative Radon–Nikodym cocycle `c` into an additive
Radon–Nikodym cocycle. -/
theorem isLogRNCocycle_log_of_isRNCocycle {μ : Measure X} {c : G → X → ℝ} (hc : IsRNCocycle μ c) :
    IsLogRNCocycle μ (fun g x ↦ Real.log (c g x)) := by
  rcases isRNCocycle_iff.mp hc with ⟨hmeas, hone, hpos, hmul, hae⟩
  refine isLogRNCocycle_iff.mpr
    ⟨Real.measurable_log.comp hmeas, fun x ↦ by simp [hone x], fun g h x ↦ ?_, fun g ↦ ?_⟩
  · rw [hmul g h x, Real.log_mul (hpos g (h • x)).ne' (hpos h x).ne']
  · filter_upwards [hae g] with x hx
    rw [Real.exp_log (hpos g x), hx]

/-- Continuity of `g ↦ c g x` for a multiplicative Radon–Nikodym cocycle `c` transfers to its
logarithmic cocycle `g ↦ Real.log (c g x)`. -/
theorem IsRNCocycle.continuous_log [TopologicalSpace G] {μ : Measure X} {c : G → X → ℝ}
    (hc : IsRNCocycle μ c) (hcont : ∀ x : X, Continuous (fun g : G ↦ c g x)) (x : X) :
    Continuous (fun g : G ↦ Real.log (c g x)) :=
  Continuous.log (hcont x) fun g ↦ ((isRNCocycle_iff.mp hc).2.2.1 g x).ne'

end RNCocycle

end Papers.arxiv_2408_07454
