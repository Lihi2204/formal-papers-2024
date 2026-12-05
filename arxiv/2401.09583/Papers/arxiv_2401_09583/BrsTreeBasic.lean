module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Konstantos, Pavlos Motakis,
   "Orthogonal factors of operators on the Rosenthal X, spaces and the
   Bourgain-Rosenthal-Schechtman Rωp space", arXiv:2401.09583, https://arxiv.org/abs/2401.09583,
   DOI: https://doi.org/10.1016/j.jfa.2024.110802. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Papers.arxiv_2401_09583.BrsSpaces

import Mathlib.Data.List.Lex
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Universal Tree Index, Rademacher Measure, and Tree Subspaces

This module constructs the universal countable tree index `BrsNode`, its ancestor relation `brsAnc`,
the universal fair-coin product probability measure `brsTreeMeasure` on `BrsNode → Bool`, the
Rademacher signs `brsRad σ`, their generated σ-algebras and independence properties, the
Rademacher multiplication isometries `brsRadMulLI`, and the closed tree subspaces
`brsTreeSubspace p T`.

## Source correspondence

Supports Section 4.2 and Theorem `\label{Orth Compl spaces the BRS}` (`R_omega_p.tex:667-673`) of
`arXiv:2401.09583`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace

namespace Papers.arxiv_2401_09583.BRS

/-! ### Part 1: Universal tree index `BrsNode`, lex order, and strict nonempty prefixes -/

/-- A node of the universal countable tree: a nonempty finite sequence of natural numbers. -/
@[expose]
def BrsNode : Type := { σ : List ℕ // σ ≠ [] }

instance instDecidableEq_BrsNode : DecidableEq BrsNode :=
  Subtype.instDecidableEq

instance instCountable_BrsNode : Countable BrsNode :=
  Subtype.countable

instance instNonempty_BrsNode : Nonempty BrsNode :=
  ⟨⟨[0], List.cons_ne_nil 0 []⟩⟩

/-- Standard lexicographical linear order on `BrsNode` induced from `List ℕ`. -/
instance instLinearOrder_BrsNode : LinearOrder BrsNode :=
  Subtype.instLinearOrder _

private def mkBrsNode (l : List ℕ) (hl : l ≠ []) : BrsNode := ⟨l, hl⟩

private def strictNonemptyPrefixes : List ℕ → List BrsNode
  | [] => []
  | [_] => []
  | a :: b :: r =>
    mkBrsNode [a] (List.cons_ne_nil a []) ::
      (strictNonemptyPrefixes (b :: r)).map fun τ ↦
        mkBrsNode (a :: τ.1) (List.cons_ne_nil a τ.1)

private lemma mem_strictNonemptyPrefixes_iff (l : List ℕ) (τ : BrsNode) :
    τ ∈ strictNonemptyPrefixes l ↔ τ.1 <+: l ∧ τ.1 ≠ l := by
  induction l generalizing τ with
  | nil =>
    simp only [strictNonemptyPrefixes, List.not_mem_nil, false_iff, not_and]
    intro hpre
    exact absurd (List.prefix_nil.mp hpre) τ.2
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [strictNonemptyPrefixes, List.not_mem_nil, false_iff, not_and]
      intro hpre hne
      obtain ⟨r, hr⟩ := hpre
      cases hτ : τ.1 with
      | nil => exact τ.2 hτ
      | cons x xs =>
        rw [hτ] at hr hne
        simp only [List.cons_append, List.cons.injEq] at hr
        obtain ⟨rfl, hxs⟩ := hr
        cases xs with
        | nil => exact hne rfl
        | cons _ _ => simp at hxs
    | cons b r =>
      simp only [strictNonemptyPrefixes, List.mem_cons, List.mem_map]
      constructor
      · rintro (rfl | ⟨ρ, hρ, rfl⟩)
        · exact ⟨⟨b :: r, rfl⟩, by simp [mkBrsNode]⟩
        · obtain ⟨⟨s, hs⟩, hne⟩ := (ih ρ).mp hρ
          refine ⟨⟨s, by simp [mkBrsNode, ← hs]⟩, ?_⟩
          intro heq
          exact hne (List.cons.inj heq).2
      · rintro ⟨⟨s, hs⟩, hne⟩
        cases hτ : τ.1 with
        | nil => exact absurd hτ τ.2
        | cons x xs =>
          rw [hτ] at hs hne
          simp only [List.cons_append, List.cons.injEq] at hs
          obtain ⟨rfl, hxs⟩ := hs
          cases xs with
          | nil =>
            left; exact Subtype.ext hτ
          | cons y ys =>
            right
            refine ⟨mkBrsNode (y :: ys) (List.cons_ne_nil y ys),
              (ih _).mpr ⟨⟨s, hxs⟩, ?_⟩, ?_⟩
            · intro heq; exact hne (congrArg (x :: ·) (heq : y :: ys = b :: r))
            · exact Subtype.ext hτ.symm

/-- The finset of strict nonempty prefixes (ancestors) of a node `σ : BrsNode`. -/
def brsAnc (σ : BrsNode) : Finset BrsNode :=
  (strictNonemptyPrefixes σ.1).toFinset

/-- Membership characterization for `brsAnc`. -/
@[simp, grind =]
theorem mem_brsAnc_iff {τ σ : BrsNode} :
    τ ∈ brsAnc σ ↔ τ.1 <+: σ.1 ∧ τ.1 ≠ σ.1 := by
  simp only [brsAnc, List.mem_toFinset, mem_strictNonemptyPrefixes_iff]

private lemma list_lex_of_strictPrefix {u v : List ℕ} (hpre : u <+: v) (hne : u ≠ v) :
    List.Lex (· < ·) u v := by
  obtain ⟨r, rfl⟩ := hpre
  cases r with
  | nil => exact absurd (List.append_nil u).symm hne
  | cons x xs =>
    induction u with
    | nil => exact List.Lex.nil
    | cons a as ih =>
      exact List.Lex.cons (ih (fun heq ↦ hne (congrArg (a :: ·) heq)))

/-- Every strict ancestor of `σ` is strictly smaller than `σ` in lex order. -/
theorem brsAnc_lt {τ σ : BrsNode} (h : τ ∈ brsAnc σ) : τ < σ := by
  obtain ⟨hpre, hne⟩ := mem_brsAnc_iff.mp h
  exact list_lex_of_strictPrefix hpre hne

/-- `σ` is never an ancestor of itself. -/
theorem not_mem_brsAnc_self (σ : BrsNode) : σ ∉ brsAnc σ :=
  fun h ↦ (brsAnc_lt h).ne rfl

/-- Ancestor relation is transitive. -/
theorem brsAnc_trans {ρ τ σ : BrsNode} (h1 : ρ ∈ brsAnc τ) (h2 : τ ∈ brsAnc σ) :
    ρ ∈ brsAnc σ := by
  obtain ⟨hpre1, _⟩ := mem_brsAnc_iff.mp h1
  obtain ⟨hpre2, _⟩ := mem_brsAnc_iff.mp h2
  refine mem_brsAnc_iff.mpr ⟨hpre1.trans hpre2, ?_⟩
  intro heq
  exact (brsAnc_lt h1).trans (brsAnc_lt h2) |>.ne (Subtype.ext heq)

private lemma list_strictPrefix_of_lex_between {u v w : List ℕ}
    (hpre : u <+: w) (huv : List.Lex (· < ·) u v) (hvw : List.Lex (· < ·) v w) :
    u <+: v ∧ u ≠ v := by
  induction u generalizing v w with
  | nil =>
    cases v with
    | nil => exact (List.not_lex_nil (r := (· < ·)) huv).elim
    | cons _ _ => exact ⟨List.nil_prefix, (List.cons_ne_nil _ _).symm⟩
  | cons a as ih =>
    cases w with
    | nil => exact absurd (List.prefix_nil.mp hpre) (List.cons_ne_nil a as)
    | cons c cs =>
      obtain ⟨r, hr⟩ := hpre
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, hcs⟩ := hr
      cases v with
      | nil => exact (List.not_lex_nil (r := (· < ·)) huv).elim
      | cons b bs =>
        cases huv with
        | rel hab =>
          cases hvw with
          | rel hba => exact (lt_asymm hab hba).elim
          | cons _ => exact (lt_irrefl a hab).elim
        | cons huv' =>
          cases hvw with
          | rel hba => exact (lt_irrefl a hba).elim
          | cons hvw' =>
            obtain ⟨hpre', hne'⟩ := ih ⟨r, hcs⟩ huv' hvw'
            exact ⟨List.cons_prefix_cons.mpr ⟨rfl, hpre'⟩, fun heq ↦ hne' (List.cons.inj heq).2⟩

/-- Key lex-interval lemma: if `τ` is a strict ancestor of `σ₂` and `τ < σ₁ < σ₂` in lex order,
then `τ` is a strict ancestor of `σ₁`. -/
theorem brsAnc_of_lt_of_lt {τ σ₁ σ₂ : BrsNode} (hτ : τ ∈ brsAnc σ₂)
    (h1 : τ < σ₁) (h2 : σ₁ < σ₂) : τ ∈ brsAnc σ₁ :=
  mem_brsAnc_iff.mpr (list_strictPrefix_of_lex_between (mem_brsAnc_iff.mp hτ).1 h1 h2)

/-- A set of tree nodes is prefix-closed if it contains all strict ancestors of its members. -/
@[expose]
def IsPrefixClosed (T : Set BrsNode) : Prop :=
  ∀ σ ∈ T, ∀ τ ∈ brsAnc σ, τ ∈ T

/-- Definitional unfolding of `IsPrefixClosed`. -/
theorem isPrefixClosed_def (T : Set BrsNode) :
    IsPrefixClosed T ↔ ∀ σ ∈ T, ∀ τ ∈ brsAnc σ, τ ∈ T := Iff.rfl

/-- A finset of tree nodes is prefix-closed if it contains all strict ancestors of its members. -/
@[expose]
def IsPrefixClosedFinset (F : Finset BrsNode) : Prop :=
  ∀ σ ∈ F, ∀ τ ∈ brsAnc σ, τ ∈ F

/-- Definitional unfolding of `IsPrefixClosedFinset`. -/
theorem isPrefixClosedFinset_def (F : Finset BrsNode) :
    IsPrefixClosedFinset F ↔ ∀ σ ∈ F, ∀ τ ∈ brsAnc σ, τ ∈ F := Iff.rfl

/-! ### Part 2: Universal tree probability space, Rademacher signs, and conditional expectations -/

/-- The universal product probability measure on `BrsNode → Bool` with fair independent bits. -/
@[expose]
def brsTreeMeasure : Measure (BrsNode → Bool) :=
  Measure.infinitePi fun _ : BrsNode ↦ fairBoolMeasure

instance instIsProbabilityMeasure_brsTreeMeasure : IsProbabilityMeasure brsTreeMeasure := by
  delta brsTreeMeasure
  infer_instance

/-- The `±1` Rademacher random variable attached to a tree node `σ : BrsNode`. -/
def brsRad (σ : BrsNode) (ω : BrsNode → Bool) : ℝ :=
  if ω σ then 1 else -1

/-- Definitional unfolding of `brsRad`. -/
theorem brsRad_def (σ : BrsNode) : brsRad σ = fun ω ↦ if ω σ then (1 : ℝ) else -1 := by
  unfold brsRad; rfl

theorem brsRad_apply (σ : BrsNode) (ω : BrsNode → Bool) :
    brsRad σ ω = if ω σ then 1 else -1 := by
  unfold brsRad; rfl

@[simp]
theorem brsRad_mul_self (σ : BrsNode) (ω : BrsNode → Bool) :
    brsRad σ ω * brsRad σ ω = 1 := by
  simp only [brsRad_apply]; cases ω σ <;> norm_num

@[simp]
theorem brsRad_sq (σ : BrsNode) (ω : BrsNode → Bool) :
    brsRad σ ω ^ 2 = 1 := by
  rw [sq, brsRad_mul_self]

@[simp]
theorem abs_brsRad (σ : BrsNode) (ω : BrsNode → Bool) :
    |brsRad σ ω| = 1 := by
  simp only [brsRad_apply]; cases ω σ <;> norm_num

theorem norm_brsRad (σ : BrsNode) (ω : BrsNode → Bool) :
    ‖brsRad σ ω‖ = 1 := by
  rw [Real.norm_eq_abs, abs_brsRad]

/-- The σ-algebra generated by the single coordinate `ω ↦ ω σ`. -/
@[instance_reducible]
def brsCoordMeas (σ : BrsNode) : MeasurableSpace (BrsNode → Bool) :=
  MeasurableSpace.comap (fun ω : BrsNode → Bool ↦ ω σ) inferInstance

/-- Definitional unfolding of `brsCoordMeas`. -/
theorem brsCoordMeas_def (σ : BrsNode) :
    brsCoordMeas σ = MeasurableSpace.comap (fun ω : BrsNode → Bool ↦ ω σ) inferInstance := by
  unfold brsCoordMeas; rfl

theorem brsCoordMeas_le (σ : BrsNode) :
    brsCoordMeas σ ≤ (inferInstance : MeasurableSpace (BrsNode → Bool)) :=
  (measurable_pi_apply σ).comap_le

/-- The σ-algebra generated by a finset `S : Finset BrsNode` of coordinates. -/
@[instance_reducible]
def brsFinsetMeas (S : Finset BrsNode) : MeasurableSpace (BrsNode → Bool) :=
  ⨆ τ ∈ S, brsCoordMeas τ

/-- Definitional unfolding of `brsFinsetMeas`. -/
theorem brsFinsetMeas_def (S : Finset BrsNode) :
    brsFinsetMeas S = ⨆ τ ∈ S, brsCoordMeas τ := by
  unfold brsFinsetMeas; rfl

@[simp]
theorem brsFinsetMeas_singleton (σ : BrsNode) :
    brsFinsetMeas {σ} = brsCoordMeas σ := by
  unfold brsFinsetMeas; simp

theorem brsCoordMeas_le_brsFinsetMeas {S : Finset BrsNode} {σ : BrsNode} (hσ : σ ∈ S) :
    brsCoordMeas σ ≤ brsFinsetMeas S := by
  unfold brsFinsetMeas; exact le_iSup₂_of_le σ hσ le_rfl

theorem brsFinsetMeas_le_iff {S : Finset BrsNode} {m : MeasurableSpace (BrsNode → Bool)} :
    brsFinsetMeas S ≤ m ↔ ∀ σ ∈ S, brsCoordMeas σ ≤ m := by
  unfold brsFinsetMeas; exact iSup₂_le_iff

theorem brsFinsetMeas_le (S : Finset BrsNode) :
    brsFinsetMeas S ≤ (inferInstance : MeasurableSpace (BrsNode → Bool)) :=
  iSup₂_le fun τ _ ↦ brsCoordMeas_le τ

theorem brsFinsetMeas_mono {S₁ S₂ : Finset BrsNode} (h : S₁ ⊆ S₂) :
    brsFinsetMeas S₁ ≤ brsFinsetMeas S₂ :=
  iSup₂_le fun τ hτ ↦ le_iSup₂_of_le τ (h hτ) le_rfl

/-- The ancestor σ-algebra `𝒜_σ` generated by the strict nonempty prefixes of `σ`. -/
@[instance_reducible]
def brsAncMeas (σ : BrsNode) : MeasurableSpace (BrsNode → Bool) :=
  brsFinsetMeas (brsAnc σ)

/-- Definitional unfolding of `brsAncMeas`. -/
theorem brsAncMeas_def (σ : BrsNode) :
    brsAncMeas σ = brsFinsetMeas (brsAnc σ) := by
  unfold brsAncMeas; rfl

theorem brsAncMeas_le_iff {σ : BrsNode} {m : MeasurableSpace (BrsNode → Bool)} :
    brsAncMeas σ ≤ m ↔ ∀ τ ∈ brsAnc σ, brsCoordMeas τ ≤ m := by
  unfold brsAncMeas brsFinsetMeas; exact iSup₂_le_iff

theorem brsAncMeas_le (σ : BrsNode) :
    brsAncMeas σ ≤ (inferInstance : MeasurableSpace (BrsNode → Bool)) :=
  brsFinsetMeas_le (brsAnc σ)

theorem stronglyMeasurable_brsRad_coord (σ : BrsNode) :
    StronglyMeasurable[brsCoordMeas σ] (brsRad σ) := by
  have hm : Measurable[brsCoordMeas σ] (fun ω : BrsNode → Bool ↦ ω σ) :=
    Measurable.of_comap_le le_rfl
  exact ((measurable_of_countable (fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
    hm).stronglyMeasurable

theorem measurable_brsRad (σ : BrsNode) : Measurable (brsRad σ) :=
  (stronglyMeasurable_brsRad_coord σ).measurable.mono (brsCoordMeas_le σ) le_rfl

theorem memLp_brsRad (p : ℝ≥0∞) (σ : BrsNode) : MemLp (brsRad σ) p brsTreeMeasure :=
  MemLp.of_bound (measurable_brsRad σ).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [norm_brsRad])

theorem integral_brsRad (σ : BrsNode) : ∫ ω, brsRad σ ω ∂brsTreeMeasure = 0 := by
  have hmp : MeasurePreserving (Function.eval σ) brsTreeMeasure fairBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : BrsNode ↦ fairBoolMeasure) σ
  have hm : AEMeasurable (Function.eval σ) brsTreeMeasure := hmp.measurable.aemeasurable
  have hg : AEStronglyMeasurable (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (Measure.map (Function.eval σ) brsTreeMeasure) :=
    (measurable_of_countable _).aestronglyMeasurable
  have h1 := integral_map hm hg
  rw [hmp.map_eq] at h1
  have heq : (fun ω ↦ brsRad σ ω) =
      fun ω ↦ if Function.eval σ ω then (1 : ℝ) else -1 := by
    ext ω; simp [brsRad_apply]
  have hfinF : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  have hfinT : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  rw [heq, ← h1, fairBoolMeasure_eq_add, integral_add_measure
    Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  simp

/-- The coordinate σ-algebras `brsCoordMeas σ` are mutually independent under `brsTreeMeasure`. -/
theorem iIndep_brsCoordMeas : iIndep brsCoordMeas brsTreeMeasure := by
  have h := iIndepFun_infinitePi (P := fun _ : BrsNode ↦ fairBoolMeasure)
    (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  rw [iIndepFun_iff_iIndep] at h
  exact h

/-- Disjoint sets of tree nodes generate independent σ-algebras under `brsTreeMeasure`. -/
theorem indep_iSup_brsCoordMeas_of_disjoint {S T : Set BrsNode} (hST : Disjoint S T) :
    Indep (⨆ σ ∈ S, brsCoordMeas σ) (⨆ σ ∈ T, brsCoordMeas σ) brsTreeMeasure :=
  indep_iSup_of_disjoint brsCoordMeas_le iIndep_brsCoordMeas hST

/-- Disjoint finsets of tree nodes generate independent σ-algebras under `brsTreeMeasure`. -/
theorem indep_brsFinsetMeas_of_disjoint {S T : Finset BrsNode} (hST : Disjoint S T) :
    Indep (brsFinsetMeas S) (brsFinsetMeas T) brsTreeMeasure := by
  simpa only [brsFinsetMeas, Finset.mem_coe] using
    indep_iSup_brsCoordMeas_of_disjoint (Finset.disjoint_coe.mpr hST)

private lemma brsTreeMeasure_coord_singleton (σ : BrsNode) (b : Bool) :
    brsTreeMeasure {ω : BrsNode → Bool | ω σ = b} = 1 / 2 := by
  have hmp : MeasurePreserving (Function.eval σ) brsTreeMeasure fairBoolMeasure :=
    measurePreserving_eval_infinitePi (fun _ : BrsNode ↦ fairBoolMeasure) σ
  have hpre : {ω : BrsNode → Bool | ω σ = b} = Function.eval σ ⁻¹' ({b} : Set Bool) := rfl
  rw [hpre, hmp.measure_preimage (measurableSet_singleton b).nullMeasurableSet,
    fairBoolMeasure_singleton]

private lemma brsTreeMeasure_real_coord_singleton (σ : BrsNode) (b : Bool) :
    brsTreeMeasure.real {ω : BrsNode → Bool | ω σ = b} = 1 / 2 := by
  rw [measureReal_def, brsTreeMeasure_coord_singleton]
  norm_num

/-! #### Reusable conditional-expectation lemmas -/

theorem condExp_sup_indep {Ω : Type*} {m₁ m₂ m₃ : MeasurableSpace Ω}
    [m0 : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hm₁ : m₁ ≤ m0) (hm₂ : m₂ ≤ m₁) (hm₃ : m₃ ≤ m0) (hind : Indep m₁ m₃ μ) {X : Ω → ℝ}
    (hXm : StronglyMeasurable[m₁] X) (hX : Integrable X μ) : μ[X | m₂ ⊔ m₃] =ᵐ[μ] μ[X | m₂] := by
  have hm₂₀ : m₂ ≤ m0 := hm₂.trans hm₁
  have hsup : m₂ ⊔ m₃ ≤ m0 := sup_le hm₂₀ hm₃
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsup hX
    (fun s _ _ ↦ (integrable_condExp (m := m₂)).integrableOn) ?_
    ((stronglyMeasurable_condExp (m := m₂)).mono
      (le_sup_left : m₂ ≤ m₂ ⊔ m₃)).aestronglyMeasurable).symm
  intro s hs _
  let C : Set (Set Ω) := {t | ∃ a b, MeasurableSet[m₂] a ∧ MeasurableSet[m₃] b ∧ t = a ∩ b}
  have hpi : IsPiSystem C := by
    rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩ _
    exact ⟨a₁ ∩ a₂, b₁ ∩ b₂, ha₁.inter ha₂, hb₁.inter hb₂, by
      ext ω; simp [and_assoc, and_left_comm]⟩
  have hgen : m₂ ⊔ m₃ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact fun a ha ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨a, Set.univ, ha, MeasurableSet.univ, (Set.inter_univ a).symm⟩
    · exact fun b hb ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, b, MeasurableSet.univ, hb, (Set.univ_inter b).symm⟩
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      exact ((le_sup_left : m₂ ≤ m₂ ⊔ m₃) a ha).inter ((le_sup_right : m₃ ≤ m₂ ⊔ m₃) b hb)
  refine MeasurableSpace.induction_on_inter (m := m₂ ⊔ m₃) hgen hpi (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨a, b, ha, hb, rfl⟩
    have hind_ind : ∀ {f : Ω → ℝ}, StronglyMeasurable[m₁] f → Integrable f μ →
        ∫ ω in a ∩ b, f ω ∂μ = (∫ ω in a, f ω ∂μ) * μ.real b := fun {f} hfm hf ↦ by
      have ha₀ : MeasurableSet a := hm₂₀ _ ha; have hb₀ : MeasurableSet b := hm₃ _ hb
      have hrewrite : ∫ ω in a ∩ b, f ω ∂μ =
          ∫ ω, (a.indicator f * b.indicator (fun _ ↦ (1 : ℝ))) ω ∂μ := by
        rw [← integral_indicator (ha₀.inter hb₀)]; congr 1; ext ω
        by_cases h1 : ω ∈ a <;> by_cases h2 : ω ∈ b <;> simp [h1, h2]
      rw [hrewrite]
      have hif : IndepFun (a.indicator f) (b.indicator (fun _ ↦ (1 : ℝ))) μ := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_left
          (indep_of_indep_of_le_right hind (measurable_const.indicator hb).comap_le)
          ((hfm.measurable.indicator (hm₂ _ ha)).comap_le)
      rw [hif.integral_mul_eq_mul_integral (hf.indicator ha₀).aestronglyMeasurable
          ((integrable_const (1 : ℝ)).indicator hb₀).aestronglyMeasurable,
        integral_indicator ha₀, integral_indicator hb₀, setIntegral_const, smul_eq_mul, mul_one]
    rw [hind_ind ((stronglyMeasurable_condExp (m := m₂)).mono hm₂) (integrable_condExp (m := m₂)),
      hind_ind hXm hX, setIntegral_condExp hm₂₀ hX ha]
  · intro t ht iht
    have ht₀ : MeasurableSet t := hsup _ ht
    have h1 := integral_add_compl ht₀ (integrable_condExp (m := m₂) (μ := μ) (f := X))
    have h2 := integral_add_compl ht₀ hX
    have htot : ∫ ω, μ[X | m₂] ω ∂μ = ∫ ω, X ω ∂μ := integral_condExp hm₂₀; linarith
  · intro f hdisj hf ihf
    have hf₀ : ∀ i, MeasurableSet (f i) := fun i ↦ hsup _ (hf i)
    rw [integral_iUnion hf₀ hdisj (integrable_condExp (m := m₂)).integrableOn,
      integral_iUnion hf₀ hdisj hX.integrableOn]; exact tsum_congr ihf

theorem condExp_sup_brsCoord {m : MeasurableSpace (BrsNode → Bool)}
    (hm : m ≤ MeasurableSpace.pi)
    (σ : BrsNode) (hind : Indep m (brsCoordMeas σ) brsTreeMeasure)
    {f : (BrsNode → Bool) → ℝ} (hf : Integrable f brsTreeMeasure) :
    brsTreeMeasure[f | m ⊔ brsCoordMeas σ] =ᵐ[brsTreeMeasure]
      fun ω ↦ brsTreeMeasure[f | m] ω +
        brsTreeMeasure[fun ω' ↦ f ω' * brsRad σ ω' | m] ω * brsRad σ ω := by
  let _ : MeasurableSpace (BrsNode → Bool) := MeasurableSpace.pi
  have hsup : m ⊔ brsCoordMeas σ ≤ MeasurableSpace.pi := sup_le hm (brsCoordMeas_le σ)
  have hfr : Integrable (fun ω ↦ f ω * brsRad σ ω) brsTreeMeasure := by
    simpa only [mul_comm] using
      hf.bdd_mul (measurable_brsRad σ).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [norm_brsRad])
  let g : (BrsNode → Bool) → ℝ := fun ω ↦
    brsTreeMeasure[f | m] ω + brsTreeMeasure[fun ω' ↦ f ω' * brsRad σ ω' | m] ω * brsRad σ ω
  have hg_sm : StronglyMeasurable[m ⊔ brsCoordMeas σ] g :=
    ((stronglyMeasurable_condExp (m := m) (f := f)).mono
      (le_sup_left : m ≤ m ⊔ brsCoordMeas σ)).add
      (((stronglyMeasurable_condExp (m := m) (f := fun ω' ↦ f ω' * brsRad σ ω')).mono
        (le_sup_left : m ≤ m ⊔ brsCoordMeas σ)).mul
        ((stronglyMeasurable_brsRad_coord σ).mono
          (le_sup_right : brsCoordMeas σ ≤ m ⊔ brsCoordMeas σ)))
  have hg_int : Integrable g brsTreeMeasure := by
    refine (integrable_condExp (m := m)).add ?_
    simpa only [mul_comm] using
      (integrable_condExp (m := m) (f := fun ω' ↦ f ω' * brsRad σ ω')).bdd_mul
        (measurable_brsRad σ).aestronglyMeasurable (ae_of_all _ fun ω ↦ by rw [norm_brsRad])
  refine (ae_eq_condExp_of_forall_setIntegral_eq hsup hf
    (fun s _ _ ↦ hg_int.integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
  intro s hs _
  let C : Set (Set (BrsNode → Bool)) :=
    {t | ∃ a b, MeasurableSet[m] a ∧ MeasurableSet[brsCoordMeas σ] b ∧ t = a ∩ b}
  have hpi : IsPiSystem C := by
    rintro _ ⟨a₁, b₁, ha₁, hb₁, rfl⟩ _ ⟨a₂, b₂, ha₂, hb₂, rfl⟩ _
    exact ⟨a₁ ∩ a₂, b₁ ∩ b₂, ha₁.inter ha₂, hb₁.inter hb₂, by
      ext ω; simp [and_assoc, and_left_comm]⟩
  have hgen : m ⊔ brsCoordMeas σ = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · exact fun a ha ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨a, Set.univ, ha, MeasurableSet.univ, (Set.inter_univ a).symm⟩
    · exact fun b hb ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, b, MeasurableSet.univ, hb, (Set.univ_inter b).symm⟩
    · rintro _ ⟨a, b, ha, hb, rfl⟩
      exact ((le_sup_left : m ≤ m ⊔ brsCoordMeas σ) a ha).inter
        ((le_sup_right : brsCoordMeas σ ≤ m ⊔ brsCoordMeas σ) b hb)
  have hbit : ∀ (a : Set (BrsNode → Bool)) (ha : MeasurableSet[m] a) (e : Bool),
      ∫ ω in a ∩ {ω | ω σ = e}, g ω ∂brsTreeMeasure =
        ∫ ω in a ∩ {ω | ω σ = e}, f ω ∂brsTreeMeasure := by
    intro a ha e
    let ε : ℝ := if e then 1 else -1; let b : Set (BrsNode → Bool) := {ω | ω σ = e}
    have hb_coord : MeasurableSet[brsCoordMeas σ] b := ⟨{e}, measurableSet_singleton e, rfl⟩
    have ha₀ : MeasurableSet a := by exact hm _ ha
    have hb₀ : MeasurableSet b := brsCoordMeas_le σ _ hb_coord
    have hL : ∫ ω in a ∩ b, g ω ∂brsTreeMeasure =
        (∫ ω in a, (brsTreeMeasure[f | m] ω +
          ε * brsTreeMeasure[fun ω' ↦ f ω' * brsRad σ ω' | m] ω) ∂brsTreeMeasure) * (1 / 2) := by
      let h : (BrsNode → Bool) → ℝ := fun ω ↦
        brsTreeMeasure[f | m] ω + ε * brsTreeMeasure[fun ω' ↦ f ω' * brsRad σ ω' | m] ω
      have hh_sm : StronglyMeasurable[m] h :=
        (stronglyMeasurable_condExp (m := m)).add
          ((stronglyMeasurable_condExp (m := m)).const_mul ε)
      have hh_int : Integrable h brsTreeMeasure :=
        (integrable_condExp (m := m)).add ((integrable_condExp (m := m)).const_mul ε)
      have hrew : ∫ ω in a ∩ b, g ω ∂brsTreeMeasure =
          ∫ ω, (a.indicator h * b.indicator (fun _ ↦ (1 : ℝ))) ω ∂brsTreeMeasure := by
        rw [← integral_indicator (ha₀.inter hb₀)]; congr 1; ext ω
        by_cases h1 : ω ∈ a <;> by_cases h2 : ω ∈ b
        · have hωσ : ω σ = e := h2
          simp only [Pi.mul_apply, Set.mem_inter_iff, h1, h2, and_self, Set.indicator_of_mem,
            mul_one, g, h, brsRad_apply, hωσ, ε]; ring
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hrew]
      have hif : IndepFun (a.indicator h) (b.indicator (fun _ ↦ (1 : ℝ))) brsTreeMeasure := by
        rw [IndepFun_iff_Indep]
        exact indep_of_indep_of_le_left
          (indep_of_indep_of_le_right hind (measurable_const.indicator hb_coord).comap_le)
          (hh_sm.measurable.indicator ha).comap_le
      rw [hif.integral_mul_eq_mul_integral (hh_int.indicator ha₀).aestronglyMeasurable
          ((integrable_const (1 : ℝ)).indicator hb₀).aestronglyMeasurable,
        integral_indicator ha₀, integral_indicator hb₀,
        setIntegral_const, smul_eq_mul, mul_one, brsTreeMeasure_real_coord_singleton]
    have hR : ∫ ω in a ∩ b, f ω ∂brsTreeMeasure =
        ((∫ ω in a, f ω ∂brsTreeMeasure) +
          ε * ∫ ω in a, f ω * brsRad σ ω ∂brsTreeMeasure) * (1 / 2) := by
      have hpt : ∀ ω, (a ∩ b).indicator f ω =
          (1 / 2 : ℝ) * (a.indicator f ω + ε * a.indicator (fun ω' ↦ f ω' * brsRad σ ω') ω) := by
        intro ω; by_cases h1 : ω ∈ a
        · simp only [Set.indicator_of_mem h1]; by_cases h2 : ω σ = e
          · have hmem : ω ∈ a ∩ b := ⟨h1, h2⟩
            simp only [Set.indicator_of_mem hmem, brsRad_apply, h2, ε]
            cases e <;> simp <;> ring
          · have hnmem : ω ∉ a ∩ b := fun h ↦ h2 h.2
            simp only [Set.indicator_of_notMem hnmem, brsRad_apply, ε]
            cases he : e <;> cases hω : ω σ <;> simp_all
        · have hnmem : ω ∉ a ∩ b := fun h ↦ h1 h.1; simp [h1, hnmem]
      rw [← integral_indicator (ha₀.inter hb₀)]; simp_rw [hpt]
      rw [integral_const_mul, integral_add (hf.indicator ha₀) ((hfr.indicator ha₀).const_mul ε),
        integral_const_mul, integral_indicator ha₀, integral_indicator ha₀]; ring
    rw [hL, hR, integral_add (integrable_condExp (m := m)).integrableOn
      ((integrable_condExp (m := m)).const_mul ε).integrableOn,
      integral_const_mul, setIntegral_condExp (m₀ := MeasurableSpace.pi) hm hf ha,
      setIntegral_condExp (m₀ := MeasurableSpace.pi) hm hfr ha]
  have htot : ∫ ω, g ω ∂brsTreeMeasure = ∫ ω, f ω ∂brsTreeMeasure := by
    have hdisj : Disjoint {ω : BrsNode → Bool | ω σ = false}
        {ω : BrsNode → Bool | ω σ = true} := by
      rw [Set.disjoint_left]; intro ω h1 h2; dsimp at h1 h2; simp_all
    have hunion : {ω : BrsNode → Bool | ω σ = false} ∪ {ω : BrsNode → Bool | ω σ = true} =
        Set.univ := by ext ω; cases ω σ <;> simp
    have hm1 : MeasurableSet {ω : BrsNode → Bool | ω σ = true} :=
      brsCoordMeas_le σ _ ⟨{true}, measurableSet_singleton true, rfl⟩
    have h0 := hbit Set.univ MeasurableSet.univ false; have h1 :=
      hbit Set.univ MeasurableSet.univ true
    simp only [Set.univ_inter] at h0 h1
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj hm1 hg_int.integrableOn hg_int.integrableOn, h0, h1,
      ← setIntegral_union hdisj hm1 hf.integrableOn hf.integrableOn, hunion, setIntegral_univ]
  refine MeasurableSpace.induction_on_inter (m := m ⊔ brsCoordMeas σ)
    hgen hpi (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨a, b, ha, ⟨B, _, rfl⟩, rfl⟩
    by_cases hF : false ∈ B <;> by_cases hT : true ∈ B
    · have hB : B = Set.univ := by ext e; cases e <;> simp [hF, hT]
      subst hB
      have hdisj : Disjoint (a ∩ {ω : BrsNode → Bool | ω σ = false})
          (a ∩ {ω : BrsNode → Bool | ω σ = true}) := by
        rw [Set.disjoint_left]; intro ω h1 h2; simp_all
      have hunion : (a ∩ {ω : BrsNode → Bool | ω σ = false}) ∪
          (a ∩ {ω : BrsNode → Bool | ω σ = true}) = a ∩ (fun ω ↦ ω σ) ⁻¹' Set.univ := by
        ext ω; cases hω : ω σ <;> simp [hω]
      have hm1 : MeasurableSet (a ∩ {ω : BrsNode → Bool | ω σ = true}) :=
        (hm _ ha).inter (brsCoordMeas_le σ _ ⟨{true}, measurableSet_singleton true, rfl⟩)
      rw [← hunion, setIntegral_union hdisj hm1 hg_int.integrableOn hg_int.integrableOn,
        setIntegral_union hdisj hm1 hf.integrableOn hf.integrableOn, hbit a ha false,
        hbit a ha true]
    · have hB : B = {false} := by ext e; cases e <;> simp [hF, hT]
      subst hB; exact hbit a ha false
    · have hB : B = {true} := by ext e; cases e <;> simp [hF, hT]
      subst hB; exact hbit a ha true
    · have hB : B = ∅ := by ext e; cases e <;> simp [hF, hT]
      subst hB; simp
  · intro t ht iht
    have ht₀ : MeasurableSet t := hsup _ ht
    have h1 := integral_add_compl ht₀ hg_int; have h2 := integral_add_compl ht₀ hf; linarith
  · intro f_seq hdisj hf_seq ihf
    have hf₀ : ∀ i, MeasurableSet (f_seq i) := fun i ↦ hsup _ (hf_seq i)
    rw [integral_iUnion hf₀ hdisj hg_int.integrableOn, integral_iUnion hf₀ hdisj hf.integrableOn]
    exact tsum_congr ihf

theorem sq_condExp_le_condExp_sq {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m0) {X : Ω → ℝ} (hX : MemLp X 2 μ) :
    (fun ω ↦ μ[X | m] ω ^ 2) ≤ᵐ[μ] μ[fun ω ↦ X ω ^ 2 | m] := by
  let Y : Ω → ℝ := μ[X | m]
  have hY_lp : MemLp Y 2 μ := hX.condExp (by norm_num)
  have hX2_int : Integrable (fun ω ↦ X ω ^ 2) μ := hX.integrable_sq
  have hY2_int : Integrable (fun ω ↦ Y ω ^ 2) μ := hY_lp.integrable_sq
  have hYX_int : Integrable (fun ω ↦ Y ω * X ω) μ := hY_lp.integrable_mul hX
  have hnn : (0 : Ω → ℝ) ≤ᵐ[μ] μ[fun ω ↦ (X ω - Y ω) ^ 2 | m] :=
    condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg _)
  have hexp : (fun ω ↦ (X ω - Y ω) ^ 2) =
      (fun ω ↦ X ω ^ 2) - (fun ω ↦ 2 * (Y ω * X ω)) + (fun ω ↦ Y ω ^ 2) := by
    ext ω; simp only [Pi.sub_apply, Pi.add_apply]; ring
  have hce1 : μ[fun ω ↦ (X ω - Y ω) ^ 2 | m] =ᵐ[μ]
      μ[fun ω ↦ X ω ^ 2 | m] - μ[fun ω ↦ 2 * (Y ω * X ω) | m] + μ[fun ω ↦ Y ω ^ 2 | m] := by
    rw [hexp]
    refine (condExp_add (hX2_int.sub (hYX_int.const_mul 2)) hY2_int m).trans ?_
    filter_upwards [condExp_sub hX2_int (hYX_int.const_mul 2) m] with ω hω
    simp only [Pi.add_apply, Pi.sub_apply] at hω ⊢; rw [hω]
  have hce2 : μ[fun ω ↦ 2 * (Y ω * X ω) | m] =ᵐ[μ] fun ω ↦ 2 * Y ω ^ 2 := by
    refine (condExp_smul (2 : ℝ) (Y * X) m).trans ?_
    filter_upwards [condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_condExp : StronglyMeasurable[m] Y) hYX_int (hX.integrable one_le_two)]
      with ω hω
    simp only [Pi.smul_apply, smul_eq_mul, Pi.mul_apply] at hω ⊢; rw [hω, sq]
  have hce3 : μ[fun ω ↦ Y ω ^ 2 | m] =ᵐ[μ] fun ω ↦ Y ω ^ 2 :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable hm (stronglyMeasurable_condExp.pow 2) hY2_int)
  filter_upwards [hnn, hce1, hce2, hce3] with ω h0 h1 h2 h3
  simp only [Pi.zero_apply, Pi.add_apply, Pi.sub_apply] at h0 h1 h2 h3; linarith

/-! ### Part 3: Rademacher multiplication and tree subspaces -/

private lemma brsRadMul_memLp (p : ℝ≥0∞) (σ : BrsNode) (f : Lp ℝ p brsTreeMeasure) :
    MemLp (fun ω ↦ (f : (BrsNode → Bool) → ℝ) ω * brsRad σ ω) p brsTreeMeasure :=
  (Lp.memLp f).mul (memLp_brsRad ⊤ σ)

/-- Multiplication by the `±1` Rademacher sign `brsRad σ` as a linear isometric involution on
`Lp ℝ p brsTreeMeasure`. -/
def brsRadMulLI (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode) :
    Lp ℝ p brsTreeMeasure ≃ₗᵢ[ℝ] Lp ℝ p brsTreeMeasure :=
  let toFun : Lp ℝ p brsTreeMeasure → Lp ℝ p brsTreeMeasure :=
    fun f ↦ (brsRadMul_memLp p σ f).toLp _
  have hcoe : ∀ f, (toFun f : (BrsNode → Bool) → ℝ) =ᵐ[brsTreeMeasure]
      fun ω ↦ (f : (BrsNode → Bool) → ℝ) ω * brsRad σ ω :=
        fun f ↦ (brsRadMul_memLp p σ f).coeFn_toLp
  have hinv : ∀ f, toFun (toFun f) = f := fun f ↦ Lp.ext (by
    filter_upwards [hcoe (toFun f), hcoe f] with ω h1 h2; rw [h1, h2, mul_assoc, brsRad_mul_self,
      mul_one])
  { toFun := toFun, invFun := toFun
    map_add' := fun f g ↦ Lp.ext (by
      filter_upwards [hcoe (f + g), hcoe f, hcoe g, Lp.coeFn_add f g,
        Lp.coeFn_add (toFun f) (toFun g)] with ω h1 h2 h3 h4 h5
      rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, add_mul])
    map_smul' := fun c f ↦ Lp.ext (by
      filter_upwards [hcoe (c • f), hcoe f, Lp.coeFn_smul c f,
        Lp.coeFn_smul c (toFun f)] with ω h1 h2 h3 h4
      simp only [RingHom.id_apply]; rw [h1, h4, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply,
        smul_eq_mul, mul_assoc])
    left_inv := hinv, right_inv := hinv
    norm_map' := fun f ↦ by
      rw [Lp.norm_def, Lp.norm_def]; congr 1
      exact (eLpNorm_congr_ae (hcoe f)).trans
        (eLpNorm_congr_norm_ae ((Lp.aestronglyMeasurable f).mul
          (measurable_brsRad σ).aestronglyMeasurable) (Lp.aestronglyMeasurable f)
          (ae_of_all _ fun ω ↦ by rw [norm_mul, norm_brsRad, mul_one])) }

/-- Almost-everywhere evaluation formula for `brsRadMulLI`. -/
theorem coeFn_brsRadMulLI (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode) (f : Lp ℝ p brsTreeMeasure) :
    (brsRadMulLI p σ f : (BrsNode → Bool) → ℝ) =ᵐ[brsTreeMeasure]
      fun ω ↦ (f : (BrsNode → Bool) → ℝ) ω * brsRad σ ω :=
  (brsRadMul_memLp p σ f).coeFn_toLp

@[simp]
theorem brsRadMulLI_symm (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode) :
    (brsRadMulLI p σ).symm = brsRadMulLI p σ := by
  unfold brsRadMulLI; rfl

@[simp]
theorem brsRadMulLI_apply_self (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode)
    (f : Lp ℝ p brsTreeMeasure) : brsRadMulLI p σ (brsRadMulLI p σ f) = f :=
  (brsRadMulLI p σ).left_inv f

theorem inner_brsRadMulLI_left (σ : BrsNode) (f g : Lp ℝ 2 brsTreeMeasure) :
    ⟪brsRadMulLI 2 σ f, g⟫_ℝ = ⟪f, brsRadMulLI 2 σ g⟫_ℝ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_brsRadMulLI 2 σ f, coeFn_brsRadMulLI 2 σ g] with ω h1 h2
  simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]; ring

/-- The constant-1 element of `Lp ℝ p brsTreeMeasure`. -/
def brsConstOneLp (p : ℝ≥0∞) : Lp ℝ p brsTreeMeasure :=
  (memLp_const (1 : ℝ)).toLp (fun _ : BrsNode → Bool ↦ (1 : ℝ))

/-- Definitional unfolding of `brsConstOneLp`. -/
theorem brsConstOneLp_def (p : ℝ≥0∞) :
    brsConstOneLp p = (memLp_const (1 : ℝ)).toLp (fun _ : BrsNode → Bool ↦ (1 : ℝ)) := by
  unfold brsConstOneLp; rfl

/-- Almost-everywhere evaluation formula for `brsConstOneLp`. -/
theorem coeFn_brsConstOneLp (p : ℝ≥0∞) :
    (brsConstOneLp p : (BrsNode → Bool) → ℝ) =ᵐ[brsTreeMeasure] fun _ ↦ (1 : ℝ) :=
  (memLp_const (1 : ℝ)).coeFn_toLp

/-- The 1-dimensional constant subspace `span {1}` inside `Lp ℝ p brsTreeMeasure`. -/
def brsConstSubspace (p : ℝ≥0∞) : Submodule ℝ (Lp ℝ p brsTreeMeasure) :=
  Submodule.span ℝ {brsConstOneLp p}

/-- Definitional unfolding of `brsConstSubspace`. -/
theorem brsConstSubspace_def (p : ℝ≥0∞) :
    brsConstSubspace p = Submodule.span ℝ {brsConstOneLp p} := by
  unfold brsConstSubspace; rfl

@[simp, grind =]
theorem mem_brsConstSubspace_iff (p : ℝ≥0∞) {f : Lp ℝ p brsTreeMeasure} :
    f ∈ brsConstSubspace p ↔ ∃ c : ℝ, c • brsConstOneLp p = f := by
  unfold brsConstSubspace; exact Submodule.mem_span_singleton

/-- The node subspace `V_σ(p) = { h · r_σ | h ∈ L^p(𝒜_σ) }` inside `Lp ℝ p brsTreeMeasure`. -/
def brsNodeSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode) :
    Submodule ℝ (Lp ℝ p brsTreeMeasure) :=
  (lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure).map (brsRadMulLI p σ).toLinearMap

/-- Definitional unfolding of `brsNodeSubspace`. -/
theorem brsNodeSubspace_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (σ : BrsNode) :
    brsNodeSubspace p σ =
      (lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure).map (brsRadMulLI p σ).toLinearMap := by
  unfold brsNodeSubspace; rfl

@[simp, grind =]
theorem mem_brsNodeSubspace_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {σ : BrsNode}
    {f : Lp ℝ p brsTreeMeasure} :
    f ∈ brsNodeSubspace p σ ↔
      ∃ h ∈ lpMeas ℝ ℝ (brsAncMeas σ) p brsTreeMeasure, brsRadMulLI p σ h = f := by
  unfold brsNodeSubspace; rfl

/-- The closed tree subspace `brsTreeSubspace p T` associated to a forest `T : Set BrsNode`. -/
def brsTreeSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) :
    Submodule ℝ (Lp ℝ p brsTreeMeasure) :=
  Submodule.topologicalClosure (brsConstSubspace p ⊔ ⨆ σ ∈ T, brsNodeSubspace p σ)

/-- Definitional unfolding of `brsTreeSubspace`. -/
theorem brsTreeSubspace_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) :
    brsTreeSubspace p T =
      Submodule.topologicalClosure (brsConstSubspace p ⊔ ⨆ σ ∈ T, brsNodeSubspace p σ) := by
  unfold brsTreeSubspace; rfl

/-- `brsTreeSubspace p T` is closed. -/
theorem isClosed_brsTreeSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) :
    IsClosed (brsTreeSubspace p T : Set (Lp ℝ p brsTreeMeasure)) :=
  Submodule.isClosed_topologicalClosure _

/-- `1 ∈ brsTreeSubspace p T` for every `T`. -/
theorem brsConstOneLp_mem_brsTreeSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] (T : Set BrsNode) :
    brsConstOneLp p ∈ brsTreeSubspace p T :=
  Submodule.le_topologicalClosure _ (Submodule.mem_sup_left (Submodule.subset_span rfl))

/-- `brsNodeSubspace p σ ≤ brsTreeSubspace p T` whenever `σ ∈ T`. -/
theorem brsNodeSubspace_le_brsTreeSubspace (p : ℝ≥0∞) [Fact (1 ≤ p)] {T : Set BrsNode}
    {σ : BrsNode} (hσ : σ ∈ T) : brsNodeSubspace p σ ≤ brsTreeSubspace p T := by
  rw [brsTreeSubspace_def]
  exact (le_iSup₂_of_le σ hσ le_rfl).trans
    (le_trans le_sup_right (Submodule.le_topologicalClosure
      (brsConstSubspace p ⊔ ⨆ σ ∈ T, brsNodeSubspace p σ)))

/-- Monotonicity of `brsTreeSubspace` in the node set `T`. -/
theorem brsTreeSubspace_mono {p : ℝ≥0∞} [Fact (1 ≤ p)] {T₁ T₂ : Set BrsNode} (h : T₁ ⊆ T₂) :
    brsTreeSubspace p T₁ ≤ brsTreeSubspace p T₂ := by
  rw [brsTreeSubspace_def, brsTreeSubspace_def]
  exact Submodule.topologicalClosure_mono
    (sup_le (le_sup_of_le_left le_rfl)
      (iSup₂_le fun σ hσ ↦ le_sup_of_le_right (le_iSup₂_of_le σ (h hσ) le_rfl)))

end Papers.arxiv_2401_09583.BRS
