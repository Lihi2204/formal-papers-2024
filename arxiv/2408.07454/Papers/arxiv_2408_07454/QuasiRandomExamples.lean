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

public import Papers.arxiv_2408_07454.QuasiRandom

import PaperLib.ModelTheory.Encoding.LogicAction.AckermanFreerPatel
import Mathlib.Data.Rat.Floor
import Mathlib.ModelTheory.Order
import TauCeti.ModelTheory.BackAndForth.Countable
import TauCeti.ModelTheory.BackAndForth.Presentation

/-!
# Quasi-Random Non-Random Examples: Finite Inclusions and Generic Finite Quotients

Formalization of the final two examples from Section 5 of Conley–Jahel–Panagiotopoulos
(`arXiv:2408.07454`, *J. Symb. Logic*, DOI `10.1017/jsl.2025.10133`) under standard Lean axioms,
exhibiting countably infinite structures that possess nontrivial algebraicity (and hence admit no
invariant probability measure on their isomorphism orbit by the Ackerman–Freer–Patel theorem) yet
are not highly algebraic (and hence are countably quasi-random by Theorem 1):

1. **Finite inclusions (`AddUnaryLanguage`, `addUnaryStructure`)**: adjoining a unary predicate
   interpreted on a finite subset (in particular a finite substructure `F`) of a structure without
   algebraicity produces `algebraicCore ⊆ F`, refutes `IsHighlyAlgebraic`, and yields
   `IsCountablyQuasiRandom`; witnessed concretely by `(ℚ, <, {0})`.
2. **Generic finite quotients (`QuotientExtLanguage`, `quotientExtStructure`,
   `IsGenericColoring`)**: adjoining a finite quotient `B` together with a generic coloring
   `π : M → B` on top of an ultrahomogeneous structure without algebraicity yields
   `algebraicCore ⊆ Sum.inr '' Set.univ` via a relational back-and-forth construction, refutes
   `IsHighlyAlgebraic`, and yields `IsCountablyQuasiRandom`; proved to exist generally
   (`exists_isGenericColoring`) and witnessed concretely by `(ℚ ⊔ Bool, <, ratEvenDenomColoring)`.

## Main declarations

- `Papers.arxiv_2408_07454.AddUnaryLanguage`, `Papers.arxiv_2408_07454.addUnaryStructure`,
  `Papers.arxiv_2408_07454.addUnary_substructure_isCountablyQuasiRandom`,
  `Papers.arxiv_2408_07454.ratOrderZeroPred_witness`: finite-inclusion extension and concrete
  `(ℚ, <, {0})` witness.
- `Papers.arxiv_2408_07454.QuotientExtLanguage`,
  `Papers.arxiv_2408_07454.quotientExtStructure`,
  `Papers.arxiv_2408_07454.IsGenericColoring`,
  `Papers.arxiv_2408_07454.exists_isGenericColoring`,
  `Papers.arxiv_2408_07454.quotientExt_isCountablyQuasiRandom`,
  `Papers.arxiv_2408_07454.exists_quotientExt_isCountablyQuasiRandom`,
  `Papers.arxiv_2408_07454.ratOrderQuotient_witness`: generic finite quotient construction,
  existence, quasi-randomness, and explicit `(ℚ ⊔ Bool, <, ratEvenDenomColoring)` witness.

## Source correspondence (`main.tex`, `arXiv:2408.07454`)

- Example `Finite Inclusions` (`main.tex:715-717`):
  `AddUnaryRel`, `AddUnaryLanguage`, `addUnaryStructure`, `algebraicCore_addUnary_subset`,
  `addUnary_not_isHighlyAlgebraic_of_hasNoAlgebraicity`,
  `addUnary_isCountablyQuasiRandom_of_hasNoAlgebraicity`,
  `addUnary_substructure_isCountablyQuasiRandom`, `ratOrderZeroPredStructure`, and
  `ratOrderZeroPred_witness` (`(ℚ, <, {0})`).
- Example `Generic Finite Quotients` (`main.tex:719-721`):
  `QuotientFunc`, `QuotientExtLanguage`, `quotientExtStructure`, `IsGenericColoring`,
  `exists_isGenericColoring`, `quotientExt_not_isHighlyAlgebraic`,
  `quotientExt_isCountablyQuasiRandom`, `exists_quotientExt_isCountablyQuasiRandom`,
  `ratEvenDenomColoring`, `ratOrderQuotientStructure`, and `ratOrderQuotient_witness`
  (`(ℚ ⊔ Bool, <, ratEvenDenomColoring)`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_07454

open FirstOrder FirstOrder.Language PaperLib.FirstOrder.Language MeasureTheory Set TauCeti

universe u v w w'

/-! ### Common Quantifier-Free Type Helpers -/

section Helpers

private lemma sameQFType_comp {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n m : ℕ} {u v : Fin n → M} (h : SameQFType L u v) (g : Fin m → Fin n) :
    SameQFType L (u ∘ g) (v ∘ g) := by
  intro φ hφ
  have hrel : (φ.relabel g).IsQF := by
    induction hφ with
    | falsum => exact BoundedFormula.IsQF.falsum
    | of_isAtomic hat =>
      cases hat with
      | equal t₁ t₂ => exact (BoundedFormula.IsAtomic.equal _ _).isQF
      | rel R ts => exact (BoundedFormula.IsAtomic.rel R _).isQF
    | imp _ _ ih₁ ih₂ => exact ih₁.imp ih₂
  rw [← Formula.realize_relabel, ← Formula.realize_relabel]
  exact h (φ.relabel g) hrel

private lemma infinite_sameQFType_snoc {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hUH : L.IsUltrahomogeneous M) (hno : HasNoAlgebraicity L M)
    {n : ℕ} {u v : Fin n → M} (hqf : SameQFType L u v) {y : M} (hy : y ∉ Set.range v) :
    {x : M | SameQFType L (Fin.snoc u x) (Fin.snoc v y)}.Infinite := by
  obtain ⟨h, hh⟩ := (isUltrahomogeneous_iff_sameQFType.mp hUH v u).mp hqf.symm
  let x₀ : M := h y
  have hx₀_qf : SameQFType L (Fin.snoc u x₀) (Fin.snoc v y) := by
    have hcomp : (h : M → M) ∘ Fin.snoc v y = Fin.snoc u x₀ := funext <| Fin.lastCases
      (by simp [x₀]) (fun i ↦ by simpa using congrFun hh i)
    exact hcomp ▸ PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self h (Fin.snoc v y)
  have hx₀_not : x₀ ∉ Set.range u := fun ⟨i, hi⟩ ↦
    hy ⟨i, h.injective ((congrFun hh i).trans hi)⟩
  have horb : (autOrbit L (Set.range u) x₀).Infinite := by
    intro hfin
    have hmem : x₀ ∈ tupleAutAcl L u := hfin
    rw [hasNoAlgebraicity_iff_forall_tuple.mp hno u] at hmem
    exact hx₀_not hmem
  refine horb.mono ?_
  rintro x ⟨g, hg, rfl⟩
  have hcomp : (g : M → M) ∘ Fin.snoc u x₀ = Fin.snoc u (g x₀) := funext <| Fin.lastCases
    (by simp) (fun i ↦ by
      have hfix : g (u i) = u i := mem_autFixingSubgroup_iff.mp hg (u i) ⟨i, rfl⟩
      simp [hfix])
  have hgx_qf : SameQFType L (Fin.snoc u (g x₀)) (Fin.snoc u x₀) :=
    hcomp ▸ PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self g (Fin.snoc u x₀)
  exact hgx_qf.trans hx₀_qf

end Helpers

/-! ### Part 1: Finite Inclusions -/

section FiniteInclusions

/-- Relation symbols extending `L` with a single unary predicate `pred`. -/
inductive AddUnaryRel (L : Language.{u, v}) : ℕ → Type v where
  | base {n : ℕ} : L.Relations n → AddUnaryRel L n
  | pred : AddUnaryRel L 1

/-- Language extending `L` with a single unary predicate symbol. -/
@[expose]
def AddUnaryLanguage (L : Language.{u, v}) : Language.{u, v} where
  Functions := L.Functions
  Relations := AddUnaryRel L

/-- Countability of `n`-ary function symbols of `AddUnaryLanguage L`. -/
instance instCountableAddUnaryFunctions (L : Language.{u, v}) (n : ℕ)
    [Countable (L.Functions n)] : Countable ((AddUnaryLanguage L).Functions n) :=
  inferInstanceAs (Countable (L.Functions n))

/-- Countability of `AddUnaryRel L n` from countability of `L.Relations n`. -/
instance instCountableAddUnaryRel (L : Language.{u, v}) (n : ℕ)
    [Countable (L.Relations n)] : Countable (AddUnaryRel L n) := by
  let enc : AddUnaryRel L n → Option (L.Relations n)
    | .base R => some R
    | .pred => none
  refine Function.Injective.countable (f := enc) fun a b h ↦ ?_
  cases a <;> cases b <;> simp_all [enc]

/-- Countability of `n`-ary relation symbols of `AddUnaryLanguage L`. -/
instance instCountableAddUnaryRelations (L : Language.{u, v}) (n : ℕ)
    [Countable (L.Relations n)] : Countable ((AddUnaryLanguage L).Relations n) :=
  instCountableAddUnaryRel L n

/-- Expansion of an `L`-structure `M` to `AddUnaryLanguage L` interpreting `AddUnaryRel.pred` on
`S : Set M`. -/
@[instance_reducible]
def addUnaryStructure (L : Language.{u, v}) (M : Type w) [L.Structure M] (S : Set M) :
    (AddUnaryLanguage L).Structure M where
  funMap {n} f x := @Structure.funMap L M _ n f x
  RelMap
    | .base R, x => @Structure.RelMap L M _ _ R x
    | .pred, x => x 0 ∈ S

/-- Function evaluation in `addUnaryStructure` coincides with `M`. -/
@[simp] theorem addUnaryStructure_funMap {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : Set M) {n : ℕ} (f : L.Functions n) (x : Fin n → M) :
    @Structure.funMap (AddUnaryLanguage L) M (addUnaryStructure L M S) n f x =
      @Structure.funMap L M _ n f x := by
  rfl

/-- Base relation evaluation in `addUnaryStructure` coincides with `M`. -/
@[simp] theorem addUnaryStructure_relMap_base {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : Set M) {n : ℕ} (R : L.Relations n) (x : Fin n → M) :
    @Structure.RelMap (AddUnaryLanguage L) M (addUnaryStructure L M S) n (.base R) x ↔
      @Structure.RelMap L M _ n R x := by
  rfl

/-- Unary predicate evaluation in `addUnaryStructure` tests membership in `S`. -/
@[simp] theorem addUnaryStructure_relMap_pred {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : Set M) (x : Fin 1 → M) :
    @Structure.RelMap (AddUnaryLanguage L) M (addUnaryStructure L M S) 1 .pred x ↔ x 0 ∈ S := by
  rfl

/-- Lifting an `L`-automorphism fixing `S` pointwise to an automorphism of
`addUnaryStructure L M S`. -/
def liftAddUnaryAut {L : Language.{u, v}} {M : Type w} [L.Structure M] {S : Set M}
    {g : M ≃[L] M} (hg : g ∈ autFixingSubgroup L S) :
    @Language.Equiv (AddUnaryLanguage L) M M
      (addUnaryStructure L M S) (addUnaryStructure L M S) :=
  @Language.Equiv.mk (AddUnaryLanguage L) M M
    (addUnaryStructure L M S) (addUnaryStructure L M S)
    g.toEquiv
    (fun {n} f x ↦ by
      change g (@Structure.funMap L M _ n f x) = @Structure.funMap L M _ n f (g ∘ x)
      exact g.map_fun f x)
    (fun {n} R x ↦ by
      cases R with
      | base R₀ =>
        change @Structure.RelMap L M _ n R₀ (g ∘ x) ↔ @Structure.RelMap L M _ n R₀ x
        exact g.map_rel R₀ x
      | pred =>
        change g (x 0) ∈ S ↔ x 0 ∈ S
        have hfix : ∀ y ∈ S, g y = y := mem_autFixingSubgroup_iff.mp hg
        exact ⟨fun hgx ↦ (g.injective (hfix (g (x 0)) hgx)) ▸ hgx,
          fun hx ↦ (hfix (x 0) hx).symm ▸ hx⟩)

/-- Evaluation of `liftAddUnaryAut` agrees with `g`. -/
@[simp] theorem liftAddUnaryAut_apply {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {S : Set M} {g : M ≃[L] M} (hg : g ∈ autFixingSubgroup L S) (x : M) :
    liftAddUnaryAut hg x = g x := by
  rfl

/-- Every tuple's automorphism algebraic closure in `addUnaryStructure L M S` is contained in
`autAcl L (Set.range a ∪ S)`. -/
theorem tupleAutAcl_addUnary_subset {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (S : Set M) {n : ℕ} (a : Fin n → M) :
    @tupleAutAcl (AddUnaryLanguage L) M (addUnaryStructure L M S) n a ⊆
      autAcl L (Set.range a ∪ S) := by
  let _ : (AddUnaryLanguage L).Structure M := addUnaryStructure L M S
  intro b hb
  rw [mem_tupleAutAcl_iff, mem_autAcl_iff] at hb
  rw [mem_autAcl_iff]
  refine hb.subset ?_
  rintro _ ⟨g, hg, rfl⟩
  have hga : g ∈ autFixingSubgroup L (Set.range a) :=
    mem_autFixingSubgroup_iff.mpr fun x hx ↦ mem_autFixingSubgroup_iff.mp hg x (Or.inl hx)
  have hgS : g ∈ autFixingSubgroup L S :=
    mem_autFixingSubgroup_iff.mpr fun x hx ↦ mem_autFixingSubgroup_iff.mp hg x (Or.inr hx)
  let g' := liftAddUnaryAut hgS
  have hg'a : g' ∈ autFixingSubgroup (AddUnaryLanguage L) (Set.range a) :=
    mem_autFixingSubgroup_iff.mpr fun x hx ↦ by
      change liftAddUnaryAut hgS x = x
      exact mem_autFixingSubgroup_iff.mp hga x hx
  exact ⟨g', hg'a, rfl⟩

/-- When `M` has no algebraicity and `S` is finite, the minimal algebraic core of
`addUnaryStructure L M S` is contained in `S`. -/
theorem algebraicCore_addUnary_subset {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hno : HasNoAlgebraicity L M) {S : Set M} (hS : S.Finite) :
    @algebraicCore (AddUnaryLanguage L) M (addUnaryStructure L M S) ⊆ S := by
  let _ : (AddUnaryLanguage L).Structure M := addUnaryStructure L M S
  refine algebraicCore_subset_of_forall_tupleAutAcl_subset fun {n} a ↦ ?_
  calc
    tupleAutAcl (AddUnaryLanguage L) a ⊆ autAcl L (Set.range a ∪ S) :=
      tupleAutAcl_addUnary_subset S a
    _ = Set.range a ∪ S := hno.autAcl_eq_of_finite ((Set.finite_range a).union hS)

/-- Any finite `S` is contained in the minimal algebraic core of `addUnaryStructure L M S`. -/
theorem subset_algebraicCore_addUnary_of_finite {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {S : Set M} (hS : S.Finite) :
    S ⊆ @algebraicCore (AddUnaryLanguage L) M (addUnaryStructure L M S) := by
  let _ : (AddUnaryLanguage L).Structure M := addUnaryStructure L M S
  intro x hx
  rw [mem_algebraicCore_iff]
  refine ⟨0, Fin.elim0, ?_, by simp⟩
  rw [mem_tupleAutAcl_iff, mem_autAcl_iff]
  refine hS.subset ?_
  rintro _ ⟨g, _, rfl⟩
  have hrel := (@Language.Equiv.map_rel (AddUnaryLanguage L) M M
    (addUnaryStructure L M S) (addUnaryStructure L M S) g 1 .pred ![x]).mpr
  simp only [addUnaryStructure_relMap_pred, Matrix.cons_val_zero, Function.comp_apply] at hrel
  exact hrel hx

/-- When `M` has no algebraicity and `S` is finite, `algebraicCore` of `addUnaryStructure L M S`
equals `S`. -/
theorem algebraicCore_addUnary_eq {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hno : HasNoAlgebraicity L M) {S : Set M} (hS : S.Finite) :
    @algebraicCore (AddUnaryLanguage L) M (addUnaryStructure L M S) = S :=
  Set.Subset.antisymm (algebraicCore_addUnary_subset hno hS)
    (subset_algebraicCore_addUnary_of_finite hS)

/-- Adjoining a unary predicate on a finite set `S` to a structure without algebraicity yields a
non-highly-algebraic structure. -/
theorem addUnary_not_isHighlyAlgebraic_of_hasNoAlgebraicity {L : Language.{u, v}}
    {M : Type w} [L.Structure M] (hno : HasNoAlgebraicity L M) {S : Set M} (hS : S.Finite) :
    ¬ @IsHighlyAlgebraic (AddUnaryLanguage L) M (addUnaryStructure L M S) := by
  let _ : (AddUnaryLanguage L).Structure M := addUnaryStructure L M S
  rw [not_isHighlyAlgebraic_iff_finite_algebraicCore]
  exact hS.subset (algebraicCore_addUnary_subset hno hS)

/-- Adjoining a unary predicate on a finite set `S` to a countable infinite structure without
algebraicity yields a countably quasi-random structure. -/
theorem addUnary_isCountablyQuasiRandom_of_hasNoAlgebraicity {L : Language.{u, v}}
    {M : Type w} [L.Structure M] [Countable M] [Infinite M]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (hno : HasNoAlgebraicity L M) {S : Set M} (hS : S.Finite) :
    @IsCountablyQuasiRandom (AddUnaryLanguage L) M (addUnaryStructure L M S) := by
  let _ : (AddUnaryLanguage L).Structure M := addUnaryStructure L M S
  exact (isCountablyQuasiRandom_iff_not_isHighlyAlgebraic M).mpr
    (addUnary_not_isHighlyAlgebraic_of_hasNoAlgebraicity hno hS)

/-- Finite-inclusion expansion of a countable infinite structure without algebraicity by a
finite substructure `F` is not highly algebraic and is countably quasi-random. -/
theorem addUnary_substructure_isCountablyQuasiRandom {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] [Infinite M]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (hno : HasNoAlgebraicity L M) (F : L.Substructure M) (hF : (F : Set M).Finite) :
    ¬ @IsHighlyAlgebraic (AddUnaryLanguage L) M (addUnaryStructure L M (F : Set M)) ∧
      @IsCountablyQuasiRandom (AddUnaryLanguage L) M (addUnaryStructure L M (F : Set M)) :=
  ⟨addUnary_not_isHighlyAlgebraic_of_hasNoAlgebraicity hno hF,
    addUnary_isCountablyQuasiRandom_of_hasNoAlgebraicity hno hF⟩

section RatOrderZeroWitness

private lemma countable_order_relations (n : ℕ) : Countable (Language.order.Relations n) := by
  have : Finite (Language.order.Relations n) := Finite.of_subsingleton
  infer_instance

/-- The singleton `{0}` as a finite substructure of `(ℚ, <)`. -/
def zeroSubstructureRatOrder :
    @Language.Substructure Language.order ℚ (Language.orderStructure ℚ) :=
  let _ := Language.orderStructure ℚ
  { carrier := ({0} : Set ℚ), fun_mem := fun f ↦ Empty.elim f }

/-- Carrier of `zeroSubstructureRatOrder` is `{0}`. -/
@[simp] theorem coe_zeroSubstructureRatOrder : (zeroSubstructureRatOrder : Set ℚ) = {0} := by
  rfl

/-- Expansion `(ℚ, <, {0})` of the rational linear order by the unary predicate `{0}`. -/
@[instance_reducible]
def ratOrderZeroPredStructure : (AddUnaryLanguage Language.order).Structure ℚ :=
  @addUnaryStructure Language.order ℚ (Language.orderStructure ℚ) ({0} : Set ℚ)

/-- The algebraic core of `(ℚ, <, {0})` is `{0}`. -/
theorem ratOrderZeroPred_algebraicCore :
    @algebraicCore (AddUnaryLanguage Language.order) ℚ ratOrderZeroPredStructure =
      ({0} : Set ℚ) := by
  let _ := Language.orderStructure ℚ
  exact algebraicCore_addUnary_eq hasNoAlgebraicity_rat_order (Set.finite_singleton (0 : ℚ))

/-- `(ℚ, <, {0})` fails `HasNoAlgebraicity`. -/
theorem ratOrderZeroPred_not_hasNoAlgebraicity :
    ¬ @HasNoAlgebraicity (AddUnaryLanguage Language.order) ℚ ratOrderZeroPredStructure := by
  let _ : (AddUnaryLanguage Language.order).Structure ℚ := ratOrderZeroPredStructure
  intro hno
  have h0 : (0 : ℚ) ∈ algebraicCore (AddUnaryLanguage Language.order) ℚ := by
    rw [ratOrderZeroPred_algebraicCore]; rfl
  obtain ⟨n, a, ha, ha_not⟩ := mem_algebraicCore_iff.mp h0
  rw [hasNoAlgebraicity_iff_forall_tuple.mp hno a] at ha
  exact ha_not ha

/-- `(ℚ, <, {0})` admits no `Equiv.Perm ℚ`-invariant Borel probability measure on its isomorphism
class, yet is countably quasi-random. -/
theorem ratOrderZeroPred_witness :
    @algebraicCore (AddUnaryLanguage Language.order) ℚ ratOrderZeroPredStructure =
        ({0} : Set ℚ) ∧
      ({0} : Set ℚ).Nonempty ∧
      ¬ @HasNoAlgebraicity (AddUnaryLanguage Language.order) ℚ ratOrderZeroPredStructure ∧
      (¬ ∃ μ : Measure (StructureSpace (AddUnaryLanguage Language.order) ℚ),
        IsProbabilityMeasure μ ∧
          SMulInvariantMeasure (Equiv.Perm ℚ)
            (StructureSpace (AddUnaryLanguage Language.order) ℚ) μ ∧
          μ (@StructureSpace.ofStructure (AddUnaryLanguage Language.order) ℚ
            ratOrderZeroPredStructure).isoClass = 1) ∧
      @IsCountablyQuasiRandom (AddUnaryLanguage Language.order) ℚ ratOrderZeroPredStructure := by
  let _ := Language.orderStructure ℚ
  have _ : ∀ n, Countable (Language.order.Relations n) := countable_order_relations
  let _ : (AddUnaryLanguage Language.order).Structure ℚ := ratOrderZeroPredStructure
  have hno := ratOrderZeroPred_not_hasNoAlgebraicity
  have hAFP : ¬ ∃ μ : Measure (StructureSpace (AddUnaryLanguage Language.order) ℚ),
      IsProbabilityMeasure μ ∧
        SMulInvariantMeasure (Equiv.Perm ℚ)
          (StructureSpace (AddUnaryLanguage Language.order) ℚ) μ ∧
        μ (@StructureSpace.ofStructure (AddUnaryLanguage Language.order) ℚ
          ratOrderZeroPredStructure).isoClass = 1 := fun hex ↦
    hno ((ackerman_freer_patel_theorem (AddUnaryLanguage Language.order) ℚ).mp hex)
  have hqr := (addUnary_substructure_isCountablyQuasiRandom hasNoAlgebraicity_rat_order
    zeroSubstructureRatOrder (Set.finite_singleton (0 : ℚ))).2
  exact ⟨ratOrderZeroPred_algebraicCore, ⟨0, rfl⟩, hno, hAFP, hqr⟩

end RatOrderZeroWitness

end FiniteInclusions

/-! ### Part 2: Generic Finite Quotients -/

section GenericFiniteQuotients

/-- Function symbols extending `L` with a unary projection symbol `proj`. -/
inductive QuotientFunc (L : Language.{u, v}) : ℕ → Type u where
  | base {n : ℕ} : L.Functions n → QuotientFunc L n
  | proj : QuotientFunc L 1

/-- Language extending `L` with a unary function symbol `proj`. -/
@[expose]
def QuotientExtLanguage (L : Language.{u, v}) : Language.{u, v} where
  Functions := QuotientFunc L
  Relations := L.Relations

/-- Countability of `QuotientFunc L n` from countability of `L.Functions n`. -/
instance instCountableQuotientFunc (L : Language.{u, v}) (n : ℕ)
    [Countable (L.Functions n)] : Countable (QuotientFunc L n) := by
  let enc : QuotientFunc L n → Option (L.Functions n)
    | .base f => some f
    | .proj => none
  refine Function.Injective.countable (f := enc) fun a b h ↦ ?_
  cases a <;> cases b <;> simp_all [enc]

/-- Countability of `n`-ary function symbols of `QuotientExtLanguage L`. -/
instance instCountableQuotientExtFunctions (L : Language.{u, v}) (n : ℕ)
    [Countable (L.Functions n)] : Countable ((QuotientExtLanguage L).Functions n) :=
  instCountableQuotientFunc L n

/-- Countability of `n`-ary relation symbols of `QuotientExtLanguage L`. -/
instance instCountableQuotientExtRelations (L : Language.{u, v}) (n : ℕ)
    [Countable (L.Relations n)] : Countable ((QuotientExtLanguage L).Relations n) :=
  inferInstanceAs (Countable (L.Relations n))

/-- Quotient-extension `(QuotientExtLanguage L)`-structure on `M ⊕ B` induced by `π : M → B`. -/
@[instance_reducible]
def quotientExtStructure (L : Language.{u, v}) (M : Type w) (B : Type w')
    [L.Structure M] (π : M → B) : (QuotientExtLanguage L).Structure (M ⊕ B) where
  RelMap {n} R x := ∃ y : Fin n → M, (∀ i, x i = Sum.inl (y i)) ∧ @Structure.RelMap L M _ n R y
  funMap
    | .base f, x =>
      if h : ∀ i, (x i).isLeft then
        Sum.inl (@Structure.funMap L M _ _ f (fun i ↦ (x i).getLeft (h i)))
      else
        x ⟨0, Nat.pos_of_ne_zero fun hn ↦ h fun i ↦ Fin.elim0 (hn ▸ i)⟩
    | .proj, x =>
      match x 0 with
      | Sum.inl m => Sum.inr (π m)
      | Sum.inr b => Sum.inr b

/-- Relation evaluation in `quotientExtStructure`. -/
@[simp] theorem quotientExtStructure_relMap {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] (π : M → B) {n : ℕ} (R : L.Relations n) (x : Fin n → M ⊕ B) :
    @Structure.RelMap (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) n R x ↔
      ∃ y : Fin n → M, (∀ i, x i = Sum.inl (y i)) ∧ @Structure.RelMap L M _ n R y := by
  rfl

/-- Projection evaluation on `Sum.inl` in `quotientExtStructure`. -/
@[simp] theorem quotientExtStructure_funMap_proj_inl {L : Language.{u, v}} {M : Type w}
    {B : Type w'} [L.Structure M] (π : M → B) (m : M) :
    @Structure.funMap (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) 1
      .proj ![Sum.inl m] = Sum.inr (π m) := by
  rfl

/-- Projection evaluation on `Sum.inr` in `quotientExtStructure`. -/
@[simp] theorem quotientExtStructure_funMap_proj_inr {L : Language.{u, v}} {M : Type w}
    {B : Type w'} [L.Structure M] (π : M → B) (b : B) :
    @Structure.funMap (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) 1
      .proj ![Sum.inr b] = Sum.inr b := by
  rfl

/-- Lifting an `L`-automorphism `g : M ≃[L] M` satisfying `π ∘ g = π` to an automorphism of
`quotientExtStructure L M B π` fixing `Sum.inr b` for all `b : B`. -/
def liftQuotientExtAut {L : Language.{u, v}} {M : Type w} {B : Type w'} [L.Structure M]
    {π : M → B} (g : M ≃[L] M) (hg : π ∘ g = π) :
    @Language.Equiv (QuotientExtLanguage L) (M ⊕ B) (M ⊕ B)
      (quotientExtStructure L M B π) (quotientExtStructure L M B π) :=
  let G : M ⊕ B ≃ M ⊕ B := Equiv.sumCongr g.toEquiv (Equiv.refl B)
  @Language.Equiv.mk (QuotientExtLanguage L) (M ⊕ B) (M ⊕ B)
    (quotientExtStructure L M B π) (quotientExtStructure L M B π)
    G
    (fun {n} f x ↦ by
      cases f with
      | base f₀ =>
        change G (if h : ∀ i, (x i).isLeft then
            Sum.inl (@Structure.funMap L M _ n f₀ (fun i ↦ (x i).getLeft (h i)))
          else x ⟨0, Nat.pos_of_ne_zero fun hn ↦ h fun i ↦ Fin.elim0 (hn ▸ i)⟩) =
          if h : ∀ i, (G (x i)).isLeft then
            Sum.inl (@Structure.funMap L M _ n f₀ (fun i ↦ (G (x i)).getLeft (h i)))
          else G (x ⟨0, Nat.pos_of_ne_zero fun hn ↦ h fun i ↦ Fin.elim0 (hn ▸ i)⟩)
        have hisL : ∀ z : M ⊕ B, (G z).isLeft = z.isLeft := by rintro (m | b) <;> rfl
        by_cases hx : ∀ i, (x i).isLeft
        · have hGx : ∀ i, (G (x i)).isLeft := fun i ↦ (hisL (x i)).trans (hx i)
          split_ifs
          change Sum.inl (g (@Structure.funMap L M _ n f₀ (fun i ↦ (x i).getLeft (hx i)))) =
            Sum.inl (@Structure.funMap L M _ n f₀ (fun i ↦ (G (x i)).getLeft (hGx i)))
          rw [g.map_fun]
          refine congrArg Sum.inl (congrArg (@Structure.funMap L M _ n f₀) (funext fun i ↦ ?_))
          have hget (z : M ⊕ B) (hz : z.isLeft) (hGz : (G z).isLeft) :
              g (z.getLeft hz) = (G z).getLeft hGz := by
            cases z with
            | inl m => rfl
            | inr b => exact False.elim (Bool.noConfusion hz)
          exact hget (x i) (hx i) (hGx i)
        · have hGx : ¬ ∀ i, (G (x i)).isLeft := fun h ↦ hx fun i ↦ (hisL (x i)).symm.trans (h i)
          split_ifs; rfl
      | proj =>
        change G (match x 0 with | Sum.inl m => Sum.inr (π m) | Sum.inr b => Sum.inr b) =
          match G (x 0) with | Sum.inl m => Sum.inr (π m) | Sum.inr b => Sum.inr b
        cases h0 : x 0 with
        | inl m =>
          change Sum.inr (π m) = Sum.inr (π (g m))
          exact congrArg Sum.inr (congrFun hg m).symm
        | inr b => simp [G])
    (fun {n} R x ↦ by
      change (∃ y : Fin n → M, (∀ i, G (x i) = Sum.inl (y i)) ∧ @Structure.RelMap L M _ n R y) ↔
        ∃ y : Fin n → M, (∀ i, x i = Sum.inl (y i)) ∧ @Structure.RelMap L M _ n R y
      constructor
      · rintro ⟨y, hy, hR⟩
        refine ⟨g.symm ∘ y, fun i ↦ ?_, (g.symm.map_rel R y).mpr hR⟩
        have hGi : G (x i) = Sum.inl (y i) := hy i
        cases hxi : x i with
        | inl m =>
          rw [hxi] at hGi
          have hm : g m = y i := Sum.inl.inj hGi
          simp [← hm]
        | inr b => simp [G, hxi] at hGi
      · rintro ⟨y, hy, hR⟩
        refine ⟨g ∘ y, fun i ↦ ?_, (g.map_rel R y).mpr hR⟩
        rw [hy i]; rfl)

/-- Evaluation of `liftQuotientExtAut` on `Sum.inl`. -/
@[simp] theorem liftQuotientExtAut_inl {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] {π : M → B} (g : M ≃[L] M) (hg : π ∘ g = π) (m : M) :
    liftQuotientExtAut g hg (Sum.inl m) = Sum.inl (g m) := by
  rfl

/-- Evaluation of `liftQuotientExtAut` on `Sum.inr`. -/
@[simp] theorem liftQuotientExtAut_inr {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] {π : M → B} (g : M ≃[L] M) (hg : π ∘ g = π) (b : B) :
    liftQuotientExtAut g hg (Sum.inr b) = Sum.inr b := by
  rfl

/-- A coloring `π : M → B` is **generic** if every partial quantifier-free type over a finite
tuple `u` matching a color-compatible tuple `v` and an unused extension `y ∉ Set.range v` is
realized with every prescribed color `c : B`. -/
def IsGenericColoring (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {B : Type w'} (π : M → B) : Prop :=
  ∀ {n : ℕ} (u v : Fin n → M) (y : M) (c : B),
    SameQFType L u v → π ∘ u = π ∘ v → y ∉ Set.range v →
    ∃ x : M, SameQFType L (Fin.snoc u x) (Fin.snoc v y) ∧ π x = c

/-- Unfolding identity for `IsGenericColoring`. -/
theorem isGenericColoring_def (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {B : Type w'} (π : M → B) :
    IsGenericColoring L M π =
      (∀ {n : ℕ} (u v : Fin n → M) (y : M) (c : B),
        SameQFType L u v → π ∘ u = π ∘ v → y ∉ Set.range v →
        ∃ x : M, SameQFType L (Fin.snoc u x) (Fin.snoc v y) ∧ π x = c) := by
  rfl

/-- Characterization of `IsGenericColoring`. -/
@[simp] theorem isGenericColoring_iff (L : Language.{u, v}) (M : Type w) [L.Structure M]
    {B : Type w'} (π : M → B) :
    IsGenericColoring L M π ↔
      ∀ {n : ℕ} (u v : Fin n → M) (y : M) (c : B),
        SameQFType L u v → π ∘ u = π ∘ v → y ∉ Set.range v →
        ∃ x : M, SameQFType L (Fin.snoc u x) (Fin.snoc v y) ∧ π x = c := by
  rfl

/-- Existence of generic colorings `π : M → B` on any countable infinite ultrahomogeneous
structure without algebraicity, for any nonempty countable target `B`. -/
theorem exists_isGenericColoring {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Countable M] [Infinite M] (hUH : L.IsUltrahomogeneous M) (hno : HasNoAlgebraicity L M)
    (B : Type w') [Countable B] [Nonempty B] :
    ∃ π : M → B, IsGenericColoring L M π := by
  classical
  let ι := Σ n : ℕ, (Fin n → M) × (Fin n → M) × M × B
  have _ : Nonempty ι :=
    ⟨⟨0, Fin.elim0, Fin.elim0, Classical.arbitrary M, Classical.arbitrary B⟩⟩
  obtain ⟨enum, henum⟩ := exists_surjective_nat ι
  let next (k : ℕ) (prev : (i : ℕ) → i < k → M) :
      {x : M // (∀ i (hi : i < k), x ≠ prev i hi) ∧
        ∀ (n : ℕ) (u v : Fin n → M) (y : M) (c : B),
          enum k = ⟨n, u, v, y, c⟩ → SameQFType L u v → y ∉ Set.range v →
          SameQFType L (Fin.snoc u x) (Fin.snoc v y)} := by
    let S : Finset M := (Finset.univ : Finset (Fin k)).image (fun i ↦ prev i.1 i.2)
    rcases h : enum k with ⟨n, u, v, y, c⟩
    by_cases hcond : SameQFType L u v ∧ y ∉ Set.range v
    · let hex := (infinite_sameQFType_snoc hUH hno hcond.1 hcond.2).exists_notMem_finset S
      let x := Classical.choose hex
      have hx := Classical.choose_spec hex
      refine ⟨x, fun i hi hxi ↦
          hx.2 (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hxi.symm⟩),
        fun n' u' v' y' c' heq _ _ ↦ ?_⟩
      obtain ⟨rfl, hrest⟩ := Sigma.mk.inj_iff.mp heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_of_heq hrest
      exact hx.1
    · let hex := Infinite.exists_notMem_finset S
      let x := Classical.choose hex
      have hx := Classical.choose_spec hex
      refine ⟨x, fun i hi hxi ↦
          hx (Finset.mem_image.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, hxi.symm⟩),
        fun n' u' v' y' c' heq hqf hy ↦ ?_⟩
      obtain ⟨rfl, hrest⟩ := Sigma.mk.inj_iff.mp heq
      obtain ⟨rfl, rfl, rfl, rfl⟩ := eq_of_heq hrest
      exact absurd ⟨hqf, hy⟩ hcond
  let chosen : ℕ → M := Nat.lt_wfRel.wf.fix fun k prev ↦ (next k prev).1
  have hchosen_spec (k : ℕ) :
      (∀ i < k, chosen k ≠ chosen i) ∧
        ∀ (n : ℕ) (u v : Fin n → M) (y : M) (c : B),
          enum k = ⟨n, u, v, y, c⟩ → SameQFType L u v → y ∉ Set.range v →
          SameQFType L (Fin.snoc u (chosen k)) (Fin.snoc v y) := by
    have hfix : chosen k = (next k fun i _ ↦ chosen i).1 :=
      WellFounded.fix_eq Nat.lt_wfRel.wf (fun k prev ↦ (next k prev).1) k
    rw [hfix]
    exact (next k fun i _ ↦ chosen i).2
  have hchosen_inj : Function.Injective chosen := fun i j hij ↦ by
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij.symm ((hchosen_spec j).1 i hlt)
    · rfl
    · exact absurd hij ((hchosen_spec i).1 j hgt)
  let π : M → B := fun m ↦
    if h : ∃ k : ℕ, chosen k = m then (enum h.choose).2.2.2.2 else Classical.arbitrary B
  refine ⟨π, fun {n} u v y c hqf _ hy ↦ ?_⟩
  obtain ⟨k, hk⟩ := henum ⟨n, u, v, y, c⟩
  refine ⟨chosen k, (hchosen_spec k).2 n u v y c hk hqf hy, ?_⟩
  dsimp only [π]
  split_ifs with hex
  · rw [hchosen_inj hex.choose_spec, hk]
  · exact absurd ⟨k, rfl⟩ hex

private inductive ColoredRel (L : Language.{u, v}) (B : Type w') : ℕ → Type (max u v w') where
  | graph {n : ℕ} : L.graphLanguage.Relations n → ColoredRel L B n
  | color (b : B) : ColoredRel L B 1

private def ColoredRelLanguage (L : Language.{u, v}) (B : Type w') :
    Language.{0, max u v w'} where
  Functions _ := Empty
  Relations := ColoredRel L B

private instance (L : Language.{u, v}) (B : Type w') :
    (ColoredRelLanguage L B).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

@[instance_reducible]
private def coloredRelStructure (L : Language.{u, v}) {M : Type w} (B : Type w')
    [L.Structure M] (π : M → B) : (ColoredRelLanguage L B).Structure M where
  funMap f := Empty.elim f
  RelMap
    | .graph (.base R), xs => @Structure.RelMap L M _ _ R xs
    | .graph (.graph f), xs => @Structure.funMap L M _ _ f (Fin.init xs) = xs (Fin.last _)
    | .color b, xs => π (xs 0) = b

private def coloredRelAutToBase {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] {π : M → B}
    (e : @Language.Equiv (ColoredRelLanguage L B) M M
      (coloredRelStructure L B π) (coloredRelStructure L B π)) :
    (M ≃[L] M) ×' (π ∘ e = π) :=
  let _ : (ColoredRelLanguage L B).Structure M := coloredRelStructure L B π
  ⟨{ toEquiv := e.toEquiv
     map_fun' := fun {k} f xs ↦ by
       let xs' : Fin (k + 1) → M :=
         Fin.snoc (α := fun _ ↦ M) xs (@Structure.funMap L M _ k f xs)
       have hbase : @Structure.RelMap (ColoredRelLanguage L B) M (coloredRelStructure L B π)
           (k + 1) (.graph (.graph f)) xs' := by
         change @Structure.funMap L M _ k f (Fin.init xs') = xs' (Fin.last k)
         simp [xs', Fin.init_def]
       have himg := (e.map_rel (ColoredRel.graph (GraphRelation.graph f)) xs').mpr hbase
       change @Structure.funMap L M _ k f (Fin.init (e ∘ xs')) = (e ∘ xs') (Fin.last k) at himg
       have hinit : Fin.init (e ∘ xs') = e ∘ xs := funext fun i ↦ by simp [xs', Fin.init_def]
       rw [hinit] at himg
       change e (@Structure.funMap L M _ k f xs) = @Structure.funMap L M _ k f (e ∘ xs)
       simpa [xs', Function.comp_apply, Fin.snoc_last] using himg.symm
     map_rel' := fun {k} R xs ↦ e.map_rel (ColoredRel.graph (.base R)) xs },
   funext fun x ↦ (e.map_rel (ColoredRel.color (π x)) ![x]).mpr rfl⟩

private lemma coloredRelAutToBase_apply {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] {π : M → B}
    (e : @Language.Equiv (ColoredRelLanguage L B) M M
      (coloredRelStructure L B π) (coloredRelStructure L B π)) (m : M) :
    (coloredRelAutToBase e).1 m = e m :=
  rfl

private lemma sameAtomicType_coloredRel {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] {π : M → B} {n : ℕ} {u v : Fin n → M}
    (hqf : SameQFType L u v) (hpi : π ∘ u = π ∘ v) :
    let _ : (ColoredRelLanguage L B).Structure M := coloredRelStructure L B π
    SameAtomicType (L := ColoredRelLanguage L B) u v := by
  let _ : (ColoredRelLanguage L B).Structure M := coloredRelStructure L B π
  rw [sameAtomicType_iff]
  refine ⟨fun i j ↦ ?_, fun {k} R f ↦ ?_⟩
  · let φ : L.Formula (Fin n) := (Term.var (Sum.inl i)).bdEqual (Term.var (Sum.inl j))
    simpa [φ, Formula.Realize, BoundedFormula.realize_bdEqual] using
      hqf φ (BoundedFormula.IsAtomic.equal _ _).isQF
  · cases R with
    | graph R₀ =>
      cases R₀ with
      | base R₁ =>
        let φ : L.Formula (Fin n) := R₁.boundedFormula (fun j ↦ Term.var (Sum.inl (f j)))
        change @Structure.RelMap L M _ k R₁ (u ∘ f) ↔ @Structure.RelMap L M _ k R₁ (v ∘ f)
        simpa [φ, Formula.Realize, BoundedFormula.realize_rel, Function.comp_def] using
          hqf φ (BoundedFormula.IsAtomic.rel _ _).isQF
      | @graph m F₁ =>
        let t₁ : L.Term (Fin n ⊕ Fin 0) :=
          Term.func F₁ (fun j ↦ Term.var (Sum.inl (f j.castSucc)))
        let t₂ : L.Term (Fin n ⊕ Fin 0) := Term.var (Sum.inl (f (Fin.last m)))
        let φ : L.Formula (Fin n) := t₁.bdEqual t₂
        have h := hqf φ (BoundedFormula.IsAtomic.equal _ _).isQF
        change @Structure.funMap L M _ m F₁ (Fin.init (u ∘ f)) = (u ∘ f) (Fin.last m) ↔
          @Structure.funMap L M _ m F₁ (Fin.init (v ∘ f)) = (v ∘ f) (Fin.last m)
        simpa [φ, t₁, t₂, Formula.Realize, BoundedFormula.realize_bdEqual, Fin.init_def] using h
    | color b =>
      change π ((u ∘ f) 0) = b ↔ π ((v ∘ f) 0) = b
      rw [Function.comp_apply, Function.comp_apply,
        show π (u (f 0)) = π (v (f 0)) from congrFun hpi (f 0)]

/-- Given a generic coloring `π : M → B`, any automorphism-orbit outside `a` can be realized
outside any finite set `F` by a `π`-preserving `L`-automorphism fixing `a`. -/
theorem exists_aut_fiber_notMem_finset {L : Language.{u, v}} {M : Type w} [L.Structure M]
    [Countable M] (hno : HasNoAlgebraicity L M)
    {B : Type w'} (π : M → B) (hgen : IsGenericColoring L M π)
    {n : ℕ} (a : Fin n → M) {y : M} (hy : y ∉ Set.range a) (F : Finset M) :
    ∃ g : M ≃[L] M, π ∘ g = π ∧ g ∘ a = a ∧ g y ∉ F := by
  classical
  have horb : (autOrbit L (Set.range a) y).Infinite := by
    intro hfin
    have hmem : y ∈ tupleAutAcl L a := hfin
    rw [hasNoAlgebraicity_iff_forall_tuple.mp hno a] at hmem
    exact hy hmem
  obtain ⟨y', hy'_orb, hy'F⟩ := horb.exists_notMem_finset F
  obtain ⟨h, hhfix, hy'eq⟩ := mem_autOrbit_iff.mp hy'_orb
  have hy'_qf : SameQFType L (Fin.snoc (α := fun _ ↦ M) a y')
      (Fin.snoc (α := fun _ ↦ M) a y) := by
    have hcomp : (h : M → M) ∘ Fin.snoc (α := fun _ ↦ M) a y =
        Fin.snoc (α := fun _ ↦ M) a y' := funext <| Fin.lastCases
      (by simpa using hy'eq) (fun i ↦ by
        have hfix : h (a i) = a i := mem_autFixingSubgroup_iff.mp hhfix (a i) ⟨i, rfl⟩
        simp [hfix])
    exact hcomp ▸ PaperLib.FirstOrder.Language.Equiv.sameQFType_comp_self h
      (Fin.snoc (α := fun _ ↦ M) a y)
  have hy'_not : y' ∉ Set.range a := fun ⟨i, hi⟩ ↦ by
    have hfix : h (a i) = a i := mem_autFixingSubgroup_iff.mp hhfix (a i) ⟨i, rfl⟩
    exact hy ⟨i, h.injective (hfix.trans (hi.trans (by simpa using hy'eq.symm)))⟩
  let eF : Fin F.card ≃ F := F.equivFin.symm
  let u : Fin (n + F.card) → M := Fin.append a (fun i ↦ (eF i).1)
  have hy'_u : y' ∉ Set.range u := by
    rintro ⟨j, hj⟩
    refine Fin.addCases (fun i hi ↦ ?_) (fun i hi ↦ hy'F ?_) j hj
    · dsimp only [u] at hi; rw [Fin.append_left] at hi; exact hy'_not ⟨i, hi⟩
    · dsimp only [u] at hi; rw [Fin.append_right] at hi; exact hi ▸ (eF i).2
  obtain ⟨x, hxq, hxpi⟩ := hgen u u y' (π y) (SameQFType.refl u) rfl hy'_u
  have hxF : x ∉ F := fun hx ↦ by
    let j : Fin (n + F.card) := Fin.natAdd n (eF.symm ⟨x, hx⟩)
    have hxj : u j = x := by simp [u, j]
    let φ : L.Formula (Fin (n + F.card + 1)) :=
      (Term.var (Sum.inl j.castSucc)).bdEqual (Term.var (Sum.inl (Fin.last (n + F.card))))
    have hreal : φ.Realize (Fin.snoc (α := fun _ ↦ M) u x) := by
      simp [φ, Formula.Realize, BoundedFormula.realize_bdEqual, hxj]
    have hreal' := (hxq φ (BoundedFormula.IsAtomic.equal _ _).isQF).mp hreal
    simp only [φ, Formula.Realize, BoundedFormula.realize_bdEqual, Term.realize_var,
      Sum.elim_inl, Fin.snoc_castSucc, Fin.snoc_last] at hreal'
    exact hy'_u ⟨j, hreal'⟩
  have hax_qf : SameQFType L (Fin.snoc (α := fun _ ↦ M) a y)
      (Fin.snoc (α := fun _ ↦ M) a x) := by
    let idx : Fin (n + 1) → Fin (n + F.card + 1) :=
      Fin.snoc (Fin.castSucc ∘ Fin.castAdd F.card) (Fin.last (n + F.card))
    have hsub := sameQFType_comp hxq idx
    have h1 : Fin.snoc (α := fun _ ↦ M) u x ∘ idx = Fin.snoc (α := fun _ ↦ M) a x :=
      funext <| Fin.lastCases (by simp [idx]) (fun i ↦ by simp [idx, u])
    have h2 : Fin.snoc (α := fun _ ↦ M) u y' ∘ idx = Fin.snoc (α := fun _ ↦ M) a y' :=
      funext <| Fin.lastCases (by simp [idx]) (fun i ↦ by simp [idx, u])
    rw [h1, h2] at hsub
    exact (hsub.trans hy'_qf).symm
  let _ : (ColoredRelLanguage L B).Structure M := coloredRelStructure L B π
  let S : Set (Σ k, (Fin k → M) × (Fin k → M)) :=
    {p | SameQFType L p.2.1 p.2.2 ∧ π ∘ p.2.1 = π ∘ p.2.2}
  have hstep {k : ℕ} {a₀ b₀ : Fin k → M} (hq : SameQFType L a₀ b₀) (hpi : π ∘ a₀ = π ∘ b₀)
      (z : M) :
      ∃ w : M, SameQFType L (Fin.snoc (α := fun _ ↦ M) a₀ z) (Fin.snoc (α := fun _ ↦ M) b₀ w) ∧
        π ∘ Fin.snoc (α := fun _ ↦ M) a₀ z = π ∘ Fin.snoc (α := fun _ ↦ M) b₀ w := by
    by_cases hz : z ∈ Set.range a₀
    · obtain ⟨i, rfl⟩ := hz
      refine ⟨b₀ i, ?_, ?_⟩
      · let idx : Fin (k + 1) → Fin k := Fin.snoc id i
        have h1 : Fin.snoc (α := fun _ ↦ M) a₀ (a₀ i) = a₀ ∘ idx := funext <| Fin.lastCases
          (by simp [idx]) (fun j ↦ by simp [idx])
        have h2 : Fin.snoc (α := fun _ ↦ M) b₀ (b₀ i) = b₀ ∘ idx := funext <| Fin.lastCases
          (by simp [idx]) (fun j ↦ by simp [idx])
        rw [h1, h2]; exact sameQFType_comp hq idx
      · exact funext <| Fin.lastCases (by simpa using congrFun hpi i)
          (fun i' ↦ by simpa using congrFun hpi i')
    · obtain ⟨w, hwq, hwpi⟩ := hgen b₀ a₀ z (π z) hq.symm hpi.symm hz
      exact ⟨w, hwq.symm, funext <| Fin.lastCases (by simpa using hwpi.symm)
        (fun i' ↦ by simpa using congrFun hpi i')⟩
  have hS : IsTupleBFSystem (L := ColoredRelLanguage L B) S :=
    { empty_mem := ⟨SameQFType.refl Fin.elim0, rfl⟩
      sameAtomicType := fun {_ _ _} hmem ↦ sameAtomicType_coloredRel hmem.1 hmem.2
      forth := fun {_ _ _} hmem z ↦ hstep hmem.1 hmem.2 z
      back := fun {_ _ _} hmem z ↦ by
        obtain ⟨w, hwq, hwpi⟩ := hstep hmem.1.symm hmem.2.symm z
        exact ⟨w, hwq.symm, hwpi.symm⟩ }
  have hab_mem : ⟨n + 1, Fin.snoc (α := fun _ ↦ M) a y, Fin.snoc (α := fun _ ↦ M) a x⟩ ∈ S :=
    ⟨hax_qf, show π ∘ Fin.snoc (α := fun _ ↦ M) a y = π ∘ Fin.snoc (α := fun _ ↦ M) a x from
      funext <| Fin.lastCases (by simpa using hxpi.symm) (fun _ ↦ by simp)⟩
  obtain ⟨T, hTforth, hTback, f, hf, a', ha', hb'⟩ :=
    IsTupleBFSystem.exists_fgEquiv_system hS hab_mem
  obtain ⟨e, hfe⟩ := exists_le_equiv_of_cg hTforth hTback hf
    Structure.cg_of_countable Structure.cg_of_countable
  have he_map (i : Fin (n + 1)) :
      e (Fin.snoc (α := fun _ ↦ M) a y i) = Fin.snoc (α := fun _ ↦ M) a x i := by
    have hsub := DFunLike.congr_fun (PartialEquiv.subtype_toEquiv_inclusion hfe) (a' i)
    have h1 : ((Substructure.subtype e.toEmbedding.toPartialEquiv.cod).comp
        (e.toEmbedding.toPartialEquiv.toEquiv.toEmbedding.comp
          (Substructure.inclusion (PartialEquiv.dom_le_dom hfe)))) (a' i) = e (a' i : M) := rfl
    have h2 : ((Substructure.subtype f.1.cod).comp f.1.toEquiv.toEmbedding) (a' i) =
        f.1.toEmbedding (a' i) := rfl
    rw [h1, h2, ha' i, hb' i] at hsub
    exact hsub
  refine ⟨(coloredRelAutToBase e).1, (coloredRelAutToBase e).2,
    funext fun i ↦ by simpa [coloredRelAutToBase_apply] using he_map i.castSucc, ?_⟩
  have hgy : (coloredRelAutToBase e).1 y = x := by
    simpa [coloredRelAutToBase_apply] using he_map (Fin.last n)
  exact hgy ▸ hxF

/-- In `quotientExtStructure L M B π` for a generic coloring `π`, the minimal algebraic core is
contained in `Sum.inr '' Set.univ`. -/
theorem algebraicCore_quotientExt_subset {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] [Countable M] (hno : HasNoAlgebraicity L M)
    (π : M → B) (hgen : IsGenericColoring L M π) :
    @algebraicCore (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) ⊆
      Sum.inr '' (Set.univ : Set B) := by
  classical
  let _ : (QuotientExtLanguage L).Structure (M ⊕ B) := quotientExtStructure L M B π
  refine algebraicCore_subset_of_forall_tupleAutAcl_subset fun {n} a z hz ↦ ?_
  by_cases hza : z ∈ Set.range a
  · exact Or.inl hza
  · cases z with
    | inr b => exact Or.inr ⟨b, Set.mem_univ b, rfl⟩
    | inl y =>
      exfalso
      let aFin : Finset M := (Finset.univ : Finset (Fin n)).image
        (fun i ↦ match a i with | Sum.inl m => m | Sum.inr _ => y)
      let S_M : Finset M := aFin.filter (fun m ↦ Sum.inl m ∈ Set.range a)
      let eM : Fin S_M.card ≃ S_M := S_M.equivFin.symm
      let aM : Fin S_M.card → M := fun i ↦ (eM i).1
      have hy_aM : y ∉ Set.range aM := fun ⟨i, hi⟩ ↦ by
        have hmem : y ∈ S_M := hi ▸ (eM i).2
        exact hza (Finset.mem_filter.mp hmem).2
      rw [mem_tupleAutAcl_iff, mem_autAcl_iff] at hz
      let F : Finset M :=
        (hz.toFinset.image (fun p ↦ match p with | Sum.inl m => m | Sum.inr _ => y)).filter
          (fun m ↦ (Sum.inl m : M ⊕ B) ∈ autOrbit (QuotientExtLanguage L) (Set.range a)
            (Sum.inl y))
      obtain ⟨g, hpi, hgaM, hgy⟩ :=
        exists_aut_fiber_notMem_finset hno π hgen aM hy_aM F
      let G := liftQuotientExtAut g hpi
      have hGa : G ∈ autFixingSubgroup (QuotientExtLanguage L) (Set.range a) := by
        rw [mem_autFixingSubgroup_iff]
        rintro x ⟨i, rfl⟩
        cases hxi : a i with
        | inl m =>
          have hm : m ∈ S_M := Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by simp [hxi]⟩, ⟨i, hxi⟩⟩
          have hgm : g m = m := by simpa [aM] using congrFun hgaM (eM.symm ⟨m, hm⟩)
          change G (Sum.inl m) = Sum.inl m
          simp [G, hgm]
        | inr b => simp [G]
      have horb_mem : (Sum.inl (g y) : M ⊕ B) ∈ autOrbit (QuotientExtLanguage L) (Set.range a)
          (Sum.inl y : M ⊕ B) :=
        ⟨G, hGa, by
          change (G : (M ⊕ B) ≃[QuotientExtLanguage L] (M ⊕ B)) (Sum.inl y) = Sum.inl (g y)
          simp [G]⟩
      have hmemF : g y ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨Sum.inl (g y), hz.mem_toFinset.mpr horb_mem, rfl⟩, horb_mem⟩
      exact hgy hmemF

/-- When `M` is nonempty, every element of `Sum.inr '' Set.univ` lies in the algebraic core of
`quotientExtStructure L M B π`, so `algebraicCore` equals `Sum.inr '' Set.univ`. -/
theorem algebraicCore_quotientExt_eq {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] [Countable M] [Nonempty M]
    (hno : HasNoAlgebraicity L M) (π : M → B) (hgen : IsGenericColoring L M π) :
    @algebraicCore (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) =
      Sum.inr '' (Set.univ : Set B) := by
  let _ : (QuotientExtLanguage L).Structure (M ⊕ B) := quotientExtStructure L M B π
  refine Set.Subset.antisymm (algebraicCore_quotientExt_subset hno π hgen) ?_
  rintro _ ⟨b, -, rfl⟩
  obtain ⟨x, -, hxpi⟩ := hgen Fin.elim0 Fin.elim0 (Classical.arbitrary M) b
    (SameQFType.refl Fin.elim0) rfl (by simp)
  rw [mem_algebraicCore_iff]
  refine ⟨1, ![Sum.inl x], ?_, by simp⟩
  rw [mem_tupleAutAcl_iff, mem_autAcl_iff]
  refine (Set.finite_singleton (Sum.inr b : M ⊕ B)).subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have hGx : G (Sum.inl x) = Sum.inl x := mem_autFixingSubgroup_iff.mp hG (Sum.inl x) ⟨0, rfl⟩
  have hfun := G.map_fun QuotientFunc.proj ![Sum.inl x]
  have hcomp : G ∘ (![Sum.inl x] : Fin 1 → M ⊕ B) = ![Sum.inl x] := by
    ext i; fin_cases i; exact hGx
  rw [hcomp] at hfun
  simp only [quotientExtStructure_funMap_proj_inl, hxpi] at hfun
  exact Set.mem_singleton_iff.mpr hfun

/-- For finite `B` and a generic coloring `π : M → B`, `quotientExtStructure L M B π` is not
highly algebraic. -/
theorem quotientExt_not_isHighlyAlgebraic {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] [Countable M] (hno : HasNoAlgebraicity L M)
    (π : M → B) (hgen : IsGenericColoring L M π) [Finite B] :
    ¬ @IsHighlyAlgebraic (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) := by
  let _ : (QuotientExtLanguage L).Structure (M ⊕ B) := quotientExtStructure L M B π
  rw [not_isHighlyAlgebraic_iff_finite_algebraicCore]
  exact ((Set.finite_univ (α := B)).image Sum.inr).subset
    (algebraicCore_quotientExt_subset hno π hgen)

/-- For countable infinite `M`, finite `B`, countable `L`, and a generic coloring `π : M → B`,
`quotientExtStructure L M B π` is countably quasi-random. -/
theorem quotientExt_isCountablyQuasiRandom {L : Language.{u, v}} {M : Type w} {B : Type w'}
    [L.Structure M] [Countable M] [Infinite M]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (hno : HasNoAlgebraicity L M)
    (π : M → B) (hgen : IsGenericColoring L M π) [Finite B] :
    @IsCountablyQuasiRandom (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) := by
  let _ : (QuotientExtLanguage L).Structure (M ⊕ B) := quotientExtStructure L M B π
  exact (isCountablyQuasiRandom_iff_not_isHighlyAlgebraic (M ⊕ B)).mpr
    (quotientExt_not_isHighlyAlgebraic hno π hgen)

/-- Every countable infinite ultrahomogeneous structure without algebraicity admits a generic
finite quotient `quotientExtStructure L M B π` over any nonempty finite `B` that is not highly
algebraic and is countably quasi-random. -/
theorem exists_quotientExt_isCountablyQuasiRandom {L : Language.{u, v}} {M : Type w}
    [L.Structure M] [Countable M] [Infinite M]
    [∀ n, Countable (L.Functions n)] [∀ n, Countable (L.Relations n)]
    (hUH : L.IsUltrahomogeneous M) (hno : HasNoAlgebraicity L M)
    (B : Type w') [Finite B] [Nonempty B] :
    ∃ π : M → B, IsGenericColoring L M π ∧
      ¬ @IsHighlyAlgebraic (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) ∧
      @IsCountablyQuasiRandom (QuotientExtLanguage L) (M ⊕ B) (quotientExtStructure L M B π) := by
  have _ : Countable B := Finite.to_countable
  obtain ⟨π, hgen⟩ := exists_isGenericColoring hUH hno B
  exact ⟨π, hgen, quotientExt_not_isHighlyAlgebraic hno π hgen,
    quotientExt_isCountablyQuasiRandom hno π hgen⟩

section RatEvenDenomWitness

/-- Concrete binary coloring of `ℚ` testing parity of the reduced denominator. -/
def ratEvenDenomColoring (q : ℚ) : Bool := decide (2 ∣ q.den)

/-- Evaluation of `ratEvenDenomColoring`. -/
@[simp] theorem ratEvenDenomColoring_apply (q : ℚ) :
    ratEvenDenomColoring q = decide (2 ∣ q.den) := by
  rfl

private lemma realize_order_boundedFormula_of_le_iff {α : Type*} {k : ℕ}
    {φ : Language.order.BoundedFormula α k} (hφ : φ.IsQF)
    {u v : α → ℚ} {xs ys : Fin k → ℚ}
    (hle : ∀ p q : α ⊕ Fin k,
      Sum.elim u xs p ≤ Sum.elim u xs q ↔ Sum.elim v ys p ≤ Sum.elim v ys q) :
    @BoundedFormula.Realize Language.order ℚ (Language.orderStructure ℚ) α k φ u xs ↔
      @BoundedFormula.Realize Language.order ℚ (Language.orderStructure ℚ) α k φ v ys := by
  let _ := Language.orderStructure ℚ
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  induction hφ with
  | falsum => rfl
  | of_isAtomic hat =>
    have tvar (t : Language.order.Term (α ⊕ Fin k)) : ∃ p, t = Term.var p := by
      cases t with
      | var p => exact ⟨p, rfl⟩
      | func f _ => exact Empty.elim f
    cases hat with
    | equal t₁ t₂ =>
      obtain ⟨p, hp⟩ := tvar t₁
      obtain ⟨q, hq⟩ := tvar t₂
      simp only [BoundedFormula.realize_bdEqual, hp, hq, Term.realize_var]
      rw [le_antisymm_iff, le_antisymm_iff, hle p q, hle q p]
    | rel R ts =>
      cases R
      obtain ⟨p, hp⟩ := tvar (ts 0)
      obtain ⟨q, hq⟩ := tvar (ts 1)
      change @Structure.RelMap Language.order ℚ _ 2 leSymb
          (fun i ↦ Term.realize (Sum.elim u xs) (ts i)) ↔
        @Structure.RelMap Language.order ℚ _ 2 leSymb
          (fun i ↦ Term.realize (Sum.elim v ys) (ts i))
      simp only [relMap_leSymb, hp, hq, Term.realize_var]
      exact hle p q
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.realize_imp, ih₁, ih₂]

private lemma sameQFType_order_rat_iff {n : ℕ} (u v : Fin n → ℚ) :
    @SameQFType Language.order ℚ (Language.orderStructure ℚ) n u v ↔
      ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j := by
  let _ := Language.orderStructure ℚ
  have _ : Language.order.OrderedStructure ℚ := ⟨fun _ ↦ Iff.rfl⟩
  refine ⟨fun h i j ↦ ?_, fun h φ hφ ↦ ?_⟩
  · let φ : Language.order.Formula (Fin n) :=
      (Term.var (Sum.inl i)).le (Term.var (Sum.inl j))
    simpa [φ, Formula.Realize] using h φ (BoundedFormula.IsAtomic.rel _ _).isQF
  · refine realize_order_boundedFormula_of_le_iff hφ fun p q ↦ ?_
    rcases p with i | i <;> [rcases q with j | j; exact i.elim0]
    · exact h i j
    · exact j.elim0

private lemma rat_num_mul_eq_mul_den {m : ℤ} {D : ℕ} (hD : D ≠ 0) :
    let x : ℚ := (m : ℚ) / (D : ℚ)
    x.num * (D : ℤ) = m * (x.den : ℤ) := by
  intro x
  have hden0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hD0 : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD
  have hq : (x.num : ℚ) / (x.den : ℚ) = (m : ℚ) / (D : ℚ) := by
    simpa [x] using Rat.num_div_den x
  have hmul : (x.num : ℚ) * (D : ℚ) = (m : ℚ) * (x.den : ℚ) := by
    field_simp [hden0, hD0] at hq
    linarith
  exact_mod_cast hmul

private lemma exists_rat_between_odd_den {l r : ℚ} (hlr : l < r) :
    ∃ x : ℚ, l < x ∧ x < r ∧ ¬ (2 ∣ x.den) := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (r - l)) (by norm_num : (1 : ℚ) < 3)
  let D : ℕ := 3 ^ k
  have hD_pos : (0 : ℚ) < (D : ℚ) := by positivity
  have hD_lt : 1 < (D : ℚ) * (r - l) := by
    have hsub : 0 < r - l := sub_pos.mpr hlr
    have hmul := mul_lt_mul_of_pos_right hk hsub
    simpa [D, inv_mul_cancel₀ hsub.ne'] using hmul
  let m : ℤ := ⌊(D : ℚ) * l⌋ + 1
  let x : ℚ := (m : ℚ) / (D : ℚ)
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hD_pos, mul_comm]
    exact_mod_cast Int.lt_floor_add_one ((D : ℚ) * l)
  · rw [div_lt_iff₀ hD_pos]
    have hfl : (⌊(D : ℚ) * l⌋ : ℚ) ≤ (D : ℚ) * l := Int.floor_le ((D : ℚ) * l)
    have hm_le : (m : ℚ) ≤ (D : ℚ) * l + 1 := by push_cast [m]; linarith
    linarith
  · intro h2den
    have hint : x.num * (D : ℤ) = m * (x.den : ℤ) :=
      rat_num_mul_eq_mul_den (pow_ne_zero k (by decide))
    have hdvd_int : (x.den : ℤ) ∣ x.num * (D : ℤ) := ⟨m, by linarith⟩
    have hdvd_nat : x.den ∣ x.num.natAbs * D := by
      have h1 : ((x.den : ℕ) : ℤ) ∣ ((x.num.natAbs * D : ℕ) : ℤ) := by
        have h2 := Int.dvd_natAbs.mpr hdvd_int
        simpa [Int.natAbs_mul, Int.natAbs_natCast] using h2
      exact Int.natCast_dvd_natCast.mp h1
    have hden_dvd_D : x.den ∣ D := x.reduced.symm.dvd_of_dvd_mul_left hdvd_nat
    have h2D : 2 ∣ (3 ^ k : ℕ) := h2den.trans hden_dvd_D
    have hodd : ¬ (2 ∣ (3 ^ k : ℕ)) := fun h ↦ by
      have hp := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h
      omega
    exact hodd h2D

private lemma exists_rat_between_even_den {l r : ℚ} (hlr : l < r) :
    ∃ x : ℚ, l < x ∧ x < r ∧ 2 ∣ x.den := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 / (r - l)) (by norm_num : (1 : ℚ) < 2)
  let D : ℕ := 2 ^ (k + 1)
  have hD_pos : (0 : ℚ) < (D : ℚ) := by positivity
  have hD_lt : 2 < (D : ℚ) * (r - l) := by
    have hsub : 0 < r - l := sub_pos.mpr hlr
    have h2 : (2 : ℚ) ^ k < (2 : ℚ) ^ (k + 1) := by
      rw [pow_succ]; linarith [show (0 : ℚ) < (2 : ℚ) ^ k by positivity]
    have hmul := mul_lt_mul_of_pos_right (hk.trans h2) hsub
    simpa [D, div_mul_cancel₀ _ hsub.ne'] using hmul
  let n : ℤ := ⌊(D : ℚ) * l⌋ + 1
  let m : ℤ := if 2 ∣ n then n + 1 else n
  have hm_odd : ¬ (2 ∣ m) := by dsimp only [m]; split_ifs with h <;> omega
  let x : ℚ := (m : ℚ) / (D : ℚ)
  refine ⟨x, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hD_pos, mul_comm]
    have hlt : (D : ℚ) * l < (n : ℚ) := by exact_mod_cast Int.lt_floor_add_one ((D : ℚ) * l)
    have hnm : (n : ℚ) ≤ (m : ℚ) := by dsimp only [m]; split_ifs <;> push_cast <;> linarith
    exact hlt.trans_le hnm
  · rw [div_lt_iff₀ hD_pos]
    have hfl : (⌊(D : ℚ) * l⌋ : ℚ) ≤ (D : ℚ) * l := Int.floor_le ((D : ℚ) * l)
    have hn_le : (n : ℚ) ≤ (D : ℚ) * l + 1 := by push_cast [n]; linarith
    have hmn : (m : ℚ) ≤ (n : ℚ) + 1 := by dsimp only [m]; split_ifs <;> push_cast <;> linarith
    linarith
  · have hint : x.num * (D : ℤ) = m * (x.den : ℤ) :=
      rat_num_mul_eq_mul_den (pow_ne_zero (k + 1) (by decide))
    have h2D : (2 : ℤ) ∣ (D : ℤ) := by
      exact_mod_cast dvd_pow_self 2 (Nat.succ_ne_zero k)
    have h2prod : (2 : ℤ) ∣ m * (x.den : ℤ) := by
      rw [← hint]; exact dvd_mul_of_dvd_right h2D x.num
    have hmod_m : m % 2 = 1 := by omega
    have hmod_p : (m * (x.den : ℤ)) % 2 = 0 := Int.emod_eq_zero_of_dvd h2prod
    rw [Int.mul_emod, hmod_m, one_mul, Int.emod_emod] at hmod_p
    exact_mod_cast Int.dvd_of_emod_eq_zero hmod_p

/-- `ratEvenDenomColoring` is a generic coloring of `(ℚ, <)`. -/
theorem ratEvenDenomColoring_isGenericColoring :
    @IsGenericColoring Language.order ℚ (Language.orderStructure ℚ) Bool
      ratEvenDenomColoring := by
  let _ := Language.orderStructure ℚ
  intro n u v y c hqf _ hy
  have hle : ∀ i j : Fin n, u i ≤ u j ↔ v i ≤ v j :=
    (sameQFType_order_rat_iff u v).mp hqf
  have hlt : ∀ i j : Fin n, u i < u j ↔ v i < v j := fun i j ↦ by
    simp only [lt_iff_le_not_ge, hle i j, hle j i]
  let Lset : Finset ℚ := (Finset.univ.filter (fun i : Fin n ↦ v i < y)).image u
  let Rset : Finset ℚ := (Finset.univ.filter (fun i : Fin n ↦ y < v i)).image u
  have hLR : ∀ a ∈ Lset, ∀ b ∈ Rset, a < b := fun a ha b hb ↦ by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    exact (hlt i j).mpr ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2)
  have hex_int : ∃ l r : ℚ, l < r ∧ (∀ a ∈ Lset, a < l) ∧ (∀ b ∈ Rset, r < b) := by
    by_cases hL : Lset.Nonempty <;> by_cases hR : Rset.Nonempty
    · have hlr₀ : Lset.max' hL < Rset.min' hR :=
        hLR _ (Lset.max'_mem hL) _ (Rset.min'_mem hR)
      have hδ : 0 < (Rset.min' hR - Lset.max' hL) / 4 := by linarith
      refine ⟨Lset.max' hL + (Rset.min' hR - Lset.max' hL) / 4,
        Rset.min' hR - (Rset.min' hR - Lset.max' hL) / 4, by linarith,
        fun a ha ↦ (Lset.le_max' a ha).trans_lt (lt_add_of_pos_right _ hδ),
        fun b hb ↦ (sub_lt_self _ hδ).trans_le (Rset.min'_le b hb)⟩
    · refine ⟨Lset.max' hL + 1, Lset.max' hL + 2, by linarith,
        fun a ha ↦ (Lset.le_max' a ha).trans_lt (lt_add_one _),
        fun b hb ↦ False.elim (hR ⟨b, hb⟩)⟩
    · refine ⟨Rset.min' hR - 2, Rset.min' hR - 1, by linarith,
        fun a ha ↦ False.elim (hL ⟨a, ha⟩),
        fun b hb ↦ (sub_one_lt _).trans_le (Rset.min'_le b hb)⟩
    · exact ⟨0, 1, by norm_num, fun a ha ↦ False.elim (hL ⟨a, ha⟩),
        fun b hb ↦ False.elim (hR ⟨b, hb⟩)⟩
  obtain ⟨l, r, hlr, hl, hr⟩ := hex_int
  have hq_of_between : ∀ x : ℚ, l < x → x < r →
      SameQFType Language.order (Fin.snoc u x) (Fin.snoc v y) := fun x hlx hxr ↦ by
    rw [sameQFType_order_rat_iff]
    have hside (i₀ : Fin n) : (u i₀ ≤ x ↔ v i₀ ≤ y) ∧ (x ≤ u i₀ ↔ y ≤ v i₀) := by
      rcases lt_or_gt_of_ne (fun h : v i₀ = y ↦ hy ⟨i₀, h⟩) with hvi | hvi
      · have hua : u i₀ < x := (hl (u i₀) (Finset.mem_image.mpr
            ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, rfl⟩)).trans hlx
        exact ⟨iff_of_true hua.le hvi.le, iff_of_false (not_le_of_gt hua) (not_le_of_gt hvi)⟩
      · have hua : x < u i₀ := hxr.trans (hr (u i₀) (Finset.mem_image.mpr
            ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvi⟩, rfl⟩))
        exact ⟨iff_of_false (not_le_of_gt hua) (not_le_of_gt hvi), iff_of_true hua.le hvi.le⟩
    intro i j
    refine Fin.lastCases (Fin.lastCases (by simp) (fun j₀ ↦ by simpa using (hside j₀).2) j)
      (fun i₀ ↦ Fin.lastCases (by simpa using (hside i₀).1)
        (fun j₀ ↦ by simpa using hle i₀ j₀) j) i
  cases c with
  | false =>
    obtain ⟨x, hlx, hxr, hodd⟩ := exists_rat_between_odd_den hlr
    exact ⟨x, hq_of_between x hlx hxr, by simp [ratEvenDenomColoring, hodd]⟩
  | true =>
    obtain ⟨x, hlx, hxr, heven⟩ := exists_rat_between_even_den hlr
    exact ⟨x, hq_of_between x hlx hxr, by simp [ratEvenDenomColoring, heven]⟩

/-- Quotient-extension structure `(ℚ ⊔ Bool, <, ratEvenDenomColoring)`. -/
@[instance_reducible]
def ratOrderQuotientStructure : (QuotientExtLanguage Language.order).Structure (ℚ ⊕ Bool) :=
  @quotientExtStructure Language.order ℚ Bool (Language.orderStructure ℚ) ratEvenDenomColoring

/-- `(ℚ ⊔ Bool, <, ratEvenDenomColoring)` has algebraic core `Sum.inr '' Set.univ` of cardinality
`2`, fails `HasNoAlgebraicity`, admits no `Equiv.Perm (ℚ ⊕ Bool)`-invariant Borel probability
measure on its isomorphism orbit, yet is countably quasi-random. -/
theorem ratOrderQuotient_witness :
    @algebraicCore (QuotientExtLanguage Language.order) (ℚ ⊕ Bool) ratOrderQuotientStructure =
        Sum.inr '' (Set.univ : Set Bool) ∧
      (Sum.inr '' (Set.univ : Set Bool) : Set (ℚ ⊕ Bool)).ncard = 2 ∧
      (Sum.inr '' (Set.univ : Set Bool) : Set (ℚ ⊕ Bool)).Nonempty ∧
      ¬ @HasNoAlgebraicity (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)
        ratOrderQuotientStructure ∧
      (let _ : MeasurableSpace (ℚ ⊕ Bool) := ⊤
       ¬ ∃ μ : Measure (StructureSpace (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)),
        IsProbabilityMeasure μ ∧
          SMulInvariantMeasure (Equiv.Perm (ℚ ⊕ Bool))
            (StructureSpace (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)) μ ∧
          μ (@StructureSpace.ofStructure (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)
            ratOrderQuotientStructure).isoClass = 1) ∧
      @IsCountablyQuasiRandom (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)
        ratOrderQuotientStructure := by
  let _ := Language.orderStructure ℚ
  have _ : ∀ n, Countable (Language.order.Relations n) := countable_order_relations
  have hgen : @IsGenericColoring Language.order ℚ (Language.orderStructure ℚ) Bool
      ratEvenDenomColoring := ratEvenDenomColoring_isGenericColoring
  have hcore :
      @algebraicCore (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)
        ratOrderQuotientStructure = Sum.inr '' (Set.univ : Set Bool) :=
    algebraicCore_quotientExt_eq hasNoAlgebraicity_rat_order ratEvenDenomColoring hgen
  have hncard : (Sum.inr '' (Set.univ : Set Bool) : Set (ℚ ⊕ Bool)).ncard = 2 := by
    rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  have hne : (Sum.inr '' (Set.univ : Set Bool) : Set (ℚ ⊕ Bool)).Nonempty :=
    ⟨Sum.inr false, false, Set.mem_univ _, rfl⟩
  have hnot_no :
      ¬ @HasNoAlgebraicity (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)
        ratOrderQuotientStructure := by
    let _ : (QuotientExtLanguage Language.order).Structure (ℚ ⊕ Bool) :=
      ratOrderQuotientStructure
    intro hno
    have hmem : (Sum.inr false : ℚ ⊕ Bool) ∈
        algebraicCore (QuotientExtLanguage Language.order) (ℚ ⊕ Bool) := by
      rw [hcore]; exact ⟨false, Set.mem_univ _, rfl⟩
    obtain ⟨n, a, ha, ha_not⟩ := mem_algebraicCore_iff.mp hmem
    rw [hasNoAlgebraicity_iff_forall_tuple.mp hno a] at ha
    exact ha_not ha
  have hAFP :
      let _ : MeasurableSpace (ℚ ⊕ Bool) := ⊤
      ¬ ∃ μ : Measure (StructureSpace (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)),
        IsProbabilityMeasure μ ∧
          SMulInvariantMeasure (Equiv.Perm (ℚ ⊕ Bool))
            (StructureSpace (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)) μ ∧
          μ (@StructureSpace.ofStructure (QuotientExtLanguage Language.order) (ℚ ⊕ Bool)
            ratOrderQuotientStructure).isoClass = 1 := by
    intro _ hex
    have _ : DiscreteMeasurableSpace (ℚ ⊕ Bool) := ⟨fun _ ↦ trivial⟩
    let _ : (QuotientExtLanguage Language.order).Structure (ℚ ⊕ Bool) :=
      ratOrderQuotientStructure
    exact hnot_no ((ackerman_freer_patel_theorem (QuotientExtLanguage Language.order)
      (ℚ ⊕ Bool)).mp hex)
  have hqr := quotientExt_isCountablyQuasiRandom hasNoAlgebraicity_rat_order
    ratEvenDenomColoring hgen
  exact ⟨hcore, hncard, hne, hnot_no, hAFP, hqr⟩

end RatEvenDenomWitness

end GenericFiniteQuotients

end Papers.arxiv_2408_07454
