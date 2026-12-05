module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.LatticeAndShifts
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Minimal Determining Regions, Narrow Functions, and Local Generation Classes `L^0` and `L^1`

This module formalizes minimal determining regions `W_f(q)`, `r`-narrow and narrow functions, the
local generation classes `L^0_d` and `L^1`, the inclusion `L^0 ⊆ L^1`, weak-factor invariance of
`L^1`, and the strict separation `L^0 ⊊ L^1` via the 1D marked-palindrome subshift in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2411_08939.DeterminesAt`, `minRegion`, `IsRNarrow`, `IsNarrow`: determining
  regions, minimal determining region `W_f(q)`, `r`-narrow and narrow functions, pointwise
  perturbation characterization (`mem_minRegion_iff`), and composition closure (`IsRNarrow.comp`,
  `IsNarrow.comp`).
* `Papers.arxiv_2411_08939.InL0`, `InL1`: inductive local-generation class `L^0_d` and
  narrow-function generation class `L^1`.
* `Papers.arxiv_2411_08939.InL0.of_isSubshiftWeaklyConjugate`, `InL1.of_isSubshiftWeakFactor`,
  `InL0.inL1`: weak-conjugacy closure of `L^0`, weak-factor closure of `L^1`, and `L^0 ⊆ L^1`.
* `Papers.arxiv_2411_08939.palMarkerSubshift`, `palMarkerSubshift_inL1`,
  `not_inL0_palMarkerSubshift`, `exists_subshift_inL1_not_inL0`, `inL0_ssubset_inL1`: the
  1D marked-palindrome subshift separating `L^0` and `L^1`.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Section 2.4, Definitions 2.2–2.4 and Proposition 2.1):
  class `L^0`, minimal determining regions `W_f(q)`, narrow functions, class `L^1`, and strict
  inclusion `L^0 ⊊ L^1`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2411_08939

open Set SymbolicDynamics.FullShift

/-! ### Minimal determining regions, narrow functions, and classes `L^0` and `L^1` -/

/-- A subset `S ⊆ E` determines `f : A^E → B^F` at output coordinate `q ∈ F` when agreeing on `S`
implies agreeing at `(f ·) q`. -/
def DeterminesAt {E F A B : Type*} (S : Set E) (f : (E → A) → (F → B)) (q : F) : Prop :=
  ∀ x y : E → A, (∀ e ∈ S, x e = y e) → f x q = f y q

/-- Characterization of `DeterminesAt S f q`. -/
@[simp, grind =] theorem determinesAt_iff {E F A B : Type*} {S : Set E}
    {f : (E → A) → (F → B)} {q : F} :
    DeterminesAt S f q ↔ ∀ x y : E → A, (∀ e ∈ S, x e = y e) → f x q = f y q := Iff.rfl

/-- Enlarging `S` preserves `DeterminesAt S f q`. -/
theorem DeterminesAt.mono {E F A B : Type*} {S T : Set E} {f : (E → A) → (F → B)} {q : F}
    (hS : DeterminesAt S f q) (hST : S ⊆ T) : DeterminesAt T f q :=
  fun x y hxy ↦ hS x y fun e he ↦ hxy e (hST he)

/-- Minimal determining region `W_f(q) ⊆ E` of `f : A^E → B^F` at `q ∈ F`, defined as the
intersection of all regions determining `f` at `q`. -/
def minRegion {E F A B : Type*} (f : (E → A) → (F → B)) (q : F) : Set E :=
  ⋂₀ {S : Set E | DeterminesAt S f q}

/-- `minRegion f q` is contained in every set `S` satisfying `DeterminesAt S f q`. -/
theorem minRegion_subset_of_determinesAt {E F A B : Type*} {S : Set E}
    {f : (E → A) → (F → B)} {q : F} (hS : DeterminesAt S f q) : minRegion f q ⊆ S :=
  sInter_subset_of_mem hS

private theorem exists_finset_const_on_compact {E A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [DiscreteTopology B]
    {K : Set (E → A)} (hK : IsCompact K) {ψ : K → B} (hψ : Continuous ψ) :
    ∃ U : Finset E, ∀ x₁ x₂ : K, (∀ e ∈ U, x₁.1 e = x₂.1 e) → ψ x₁ = ψ x₂ := by
  classical
  have _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hloc : ∀ x : K, ∃ (Ux : Finset E) (ux : E → Set A),
      (∀ i ∈ Ux, IsOpen (ux i) ∧ x.1 i ∈ ux i) ∧
      ∀ y : K, y.1 ∈ (Ux : Set E).pi ux → ψ y = ψ x := fun x ↦ by
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp ((isOpen_discrete {ψ x}).preimage hψ)
    have hxV : x.1 ∈ V := by
      have : x ∈ Subtype.val ⁻¹' V := by rw [hV_eq]; exact mem_singleton (ψ x)
      exact this
    obtain ⟨Ux, ux, hux, hpi⟩ := isOpen_pi_iff.mp hV_open x.1 hxV
    refine ⟨Ux, ux, fun i hi ↦ hux i (Finset.mem_coe.mp hi), fun y hy ↦ mem_singleton_iff.mp ?_⟩
    have hyV : y ∈ Subtype.val ⁻¹' V := hpi hy
    rw [hV_eq] at hyV; exact hyV
  choose Ux ux hux_open hux_eq using hloc
  let O : K → Set K := fun x ↦ Subtype.val ⁻¹' ((Ux x : Set E).pi (ux x))
  have hO_open : ∀ x : K, IsOpen (O x) := fun x ↦
    (isOpen_set_pi (Ux x).finite_toSet fun i hi ↦ (hux_open x i hi).1).preimage
      continuous_subtype_val
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO_open fun x _ ↦
    mem_iUnion.mpr ⟨x, fun i hi ↦ (hux_open x i (Finset.mem_coe.mp hi)).2⟩
  refine ⟨t.biUnion Ux, fun x₁ x₂ heq ↦ ?_⟩
  obtain ⟨z, hzt, hx₁O⟩ := mem_iUnion₂.mp (ht (mem_univ x₁))
  refine (hux_eq z x₁ hx₁O).trans (hux_eq z x₂ fun i hi ↦ ?_).symm
  rw [← heq i (Finset.subset_biUnion_of_mem Ux hzt (Finset.mem_coe.mp hi))]; exact hx₁O i hi

private theorem exists_finset_determinesAt {E F A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [DiscreteTopology B]
    {f : (E → A) → (F → B)} (hf : Continuous f) (q : F) :
    ∃ U : Finset E, DeterminesAt (U : Set E) f q := by
  obtain ⟨U, hU⟩ := exists_finset_const_on_compact (K := (univ : Set (E → A))) isCompact_univ
    (ψ := fun x ↦ f x.1 q) (((continuous_apply q).comp hf).comp continuous_subtype_val)
  exact ⟨U, fun x y hxy ↦ hU ⟨x, trivial⟩ ⟨y, trivial⟩ fun e he ↦ hxy e (Finset.mem_coe.mpr he)⟩

private def essentialCoords {E F A B : Type*} (f : (E → A) → (F → B)) (q : F) : Set E :=
  {e : E | ∃ (x : E → A) (a : A), (by classical exact f (Function.update x e a) q ≠ f x q)}

private theorem essentialCoords_subset_minRegion {E F A B : Type*}
    (f : (E → A) → (F → B)) (q : F) : essentialCoords f q ⊆ minRegion f q := by
  classical
  rintro e ⟨x, a, hne⟩ S hS; by_contra heS
  exact hne (hS (Function.update x e a) x fun e' he' ↦
    Function.update_of_ne (fun h ↦ heS (by rw [← h]; exact he')) a x)

private theorem determinesAt_essentialCoords {E F A B : Type*}
    [TopologicalSpace A] [CompactSpace A] [TopologicalSpace B] [DiscreteTopology B]
    {f : (E → A) → (F → B)} (hf : Continuous f) (q : F) :
    DeterminesAt (essentialCoords f q) f q := by
  classical
  have hind : ∀ (V : Finset E) (S : Set E), DeterminesAt (S ∪ (V : Set E)) f q →
      (∀ e ∈ V, e ∉ essentialCoords f q) → DeterminesAt S f q := by
    intro V
    induction V using Finset.induction_on with
    | empty => intro S hS _; simpa using hS
    | insert e₀ V heV ih =>
      intro S hSV hno
      refine ih S ?_ fun e' he' ↦ hno e' (Finset.mem_insert_of_mem he')
      rw [Finset.coe_insert] at hSV
      by_cases heS : e₀ ∈ S
      · have heq : S ∪ insert e₀ (V : Set E) = S ∪ (V : Set E) := by
          ext z; simp only [mem_union, mem_insert_iff]
          exact ⟨fun h ↦ h.elim Or.inl fun h' ↦ h'.elim (fun hz ↦ Or.inl (hz ▸ heS)) Or.inr,
            fun h ↦ h.elim Or.inl (Or.inr ∘ Or.inr)⟩
        exact heq ▸ hSV
      · have hconst : ∀ (x : E → A) (a : A), f (Function.update x e₀ a) q = f x q := fun x a ↦ by
          by_contra hne; exact hno e₀ (Finset.mem_insert_self e₀ V) ⟨x, a, hne⟩
        intro x y hxy; rw [← hconst x (y e₀)]
        refine hSV (Function.update x e₀ (y e₀)) y fun e' he' ↦ ?_
        by_cases h_eq : e' = e₀
        · subst h_eq; exact Function.update_self e' (y e') x
        · rw [Function.update_of_ne h_eq]
          exact hxy e' (he'.imp id fun hV ↦ (mem_insert_iff.mp hV).resolve_left h_eq)
  obtain ⟨U, hU⟩ := exists_finset_determinesAt hf q
  let V : Finset E := U.filter fun z ↦ z ∉ essentialCoords f q
  have hsub : (U : Set E) ⊆ essentialCoords f q ∪ (V : Set E) := fun z hz ↦
    if hze : z ∈ essentialCoords f q then Or.inl hze
    else Or.inr (Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hz, hze⟩))
  exact hind V (essentialCoords f q) (hU.mono hsub) fun z hz ↦ (Finset.mem_filter.mp hz).2

/-- Over a finite discrete input alphabet `A` and discrete output alphabet `B`, `minRegion f q` is
finite for every continuous `f : A^E → B^F`. -/
theorem finite_minRegion {E F A B : Type*}
    [TopologicalSpace A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B]
    {f : (E → A) → (F → B)} (hf : Continuous f) (q : F) : (minRegion f q).Finite := by
  obtain ⟨U, hU⟩ := exists_finset_determinesAt hf q
  exact U.finite_toSet.subset (minRegion_subset_of_determinesAt hU)

/-- Pointwise single-coordinate perturbation characterization of `e ∈ minRegion f q`. -/
theorem mem_minRegion_iff {E F A B : Type*}
    [TopologicalSpace A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B]
    {f : (E → A) → (F → B)} (hf : Continuous f) {q : F} {e : E} :
    e ∈ minRegion f q ↔
      ∃ (x : E → A) (a : A), (by classical exact f (Function.update x e a) q ≠ f x q) :=
  ⟨fun he ↦ minRegion_subset_of_determinesAt (determinesAt_essentialCoords hf q) he,
    fun he ↦ essentialCoords_subset_minRegion f q he⟩

/-- Over finite discrete `A` and discrete `B`, `minRegion f q` itself determines `f` at `q`. -/
theorem determinesAt_minRegion {E F A B : Type*}
    [TopologicalSpace A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B]
    {f : (E → A) → (F → B)} (hf : Continuous f) (q : F) : DeterminesAt (minRegion f q) f q :=
  (determinesAt_essentialCoords hf q).mono (essentialCoords_subset_minRegion f q)

/-- A continuous function `f : A^E → B^F` is `r`-narrow if `|W_f(q)| ≤ r` for every `q ∈ F`. -/
def IsRNarrow {E F A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (r : ℕ) (f : (E → A) → (F → B)) : Prop :=
  Continuous f ∧ ∀ q : F, (minRegion f q).Finite ∧ (minRegion f q).ncard ≤ r

/-- A function `f : A^E → B^F` is narrow if it is `r`-narrow for some `r ∈ ℕ`. -/
def IsNarrow {E F A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (f : (E → A) → (F → B)) : Prop := ∃ r : ℕ, IsRNarrow r f

/-- Monotonicity of `IsRNarrow` in the bound `r`. -/
theorem IsRNarrow.mono {E F A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {r s : ℕ} {f : (E → A) → (F → B)} (hf : IsRNarrow r f) (hrs : r ≤ s) : IsRNarrow s f :=
  ⟨hf.1, fun q ↦ ⟨(hf.2 q).1, ((hf.2 q).2).trans hrs⟩⟩

/-- Criterion for `IsRNarrow r f` over discrete alphabets via finite determining sets of size
`≤ r`. -/
theorem isRNarrow_of_forall_exists_determinesAt {E F A B : Type*}
    [TopologicalSpace A] [DiscreteTopology A] [TopologicalSpace B]
    {r : ℕ} {f : (E → A) → (F → B)}
    (h : ∀ q : F, ∃ S : Set E, S.Finite ∧ S.ncard ≤ r ∧ DeterminesAt S f q) : IsRNarrow r f := by
  refine ⟨continuous_pi fun q ↦ ?_, fun q ↦ ?_⟩
  · classical
    obtain ⟨S, hSfin, _, hSdet⟩ := h q
    refine continuous_iff_continuousAt.mpr fun x ↦
      Filter.tendsto_iff_forall_eventually_mem.mpr fun V hV ↦ Filter.mem_of_superset
        ((isOpen_cylinder hSfin.toFinset x).mem_nhds fun _ _ ↦ rfl) fun y hy ↦ ?_
    have heq : f y q = f x q := hSdet y x fun e he ↦ hy e (hSfin.mem_toFinset.mpr he)
    change f y q ∈ V; exact heq ▸ mem_of_mem_nhds hV
  · obtain ⟨S, hSfin, hScard, hSdet⟩ := h q
    have hsub := minRegion_subset_of_determinesAt hSdet
    exact ⟨hSfin.subset hsub, (ncard_le_ncard hsub hSfin).trans hScard⟩

/-- Over a nonempty finite alphabet `A` and discrete alphabet `B`, `f : A^E → B^F` is `0`-narrow
if and only if `f` is constant. -/
theorem isRNarrow_zero_iff_const {E F A B : Type*}
    [TopologicalSpace A] [Finite A] [Nonempty A]
    [TopologicalSpace B] [DiscreteTopology B] {f : (E → A) → (F → B)} :
    IsRNarrow 0 f ↔ ∃ y : F → B, ∀ x : E → A, f x = y := by
  refine ⟨fun ⟨hf, h0⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
  · let x₀ : E → A := fun _ ↦ Classical.arbitrary A
    refine ⟨f x₀, fun x ↦ funext fun q ↦ ?_⟩
    have hemp : minRegion f q = ∅ := (ncard_eq_zero (h0 q).1).mp (Nat.le_zero.mp (h0 q).2)
    have hdet := determinesAt_minRegion hf q
    rw [hemp] at hdet; exact hdet x x₀ fun _ h ↦ h.elim
  · refine ⟨(continuous_const : Continuous fun _ : E → A ↦ y).congr fun x ↦ (hy x).symm, fun q ↦ ?_⟩
    have hsub := minRegion_subset_of_determinesAt (S := ∅) (f := f) (q := q)
      fun x₁ x₂ _ ↦ by rw [hy x₁, hy x₂]
    exact ⟨finite_empty.subset hsub, by rw [subset_empty_iff.mp hsub, ncard_empty]⟩

/-- The identity map `id : A^E → A^E` is `1`-narrow. -/
theorem isRNarrow_one_id {E A : Type*} [TopologicalSpace A] :
    IsRNarrow 1 (id : (E → A) → (E → A)) := by
  refine ⟨continuous_id, fun q ↦ ?_⟩
  have hsub := minRegion_subset_of_determinesAt (S := {q}) (f := (id : (E → A) → (E → A))) (q := q)
    fun x y hxy ↦ hxy q (mem_singleton q)
  exact ⟨(finite_singleton q).subset hsub,
    (ncard_le_ncard hsub (finite_singleton q)).trans (by simp)⟩

/-- Composition of an `r`-narrow function and an `s`-narrow function is `(s * r)`-narrow. -/
theorem IsRNarrow.comp {E F G A B C : Type*}
    [TopologicalSpace A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    [TopologicalSpace C] [DiscreteTopology C]
    {r s : ℕ} {f : (E → A) → (F → B)} {g : (F → B) → (G → C)}
    (hf : IsRNarrow r f) (hg : IsRNarrow s g) : IsRNarrow (s * r) (g ∘ f) := by
  classical
  refine ⟨hg.1.comp hf.1, fun k ↦ ?_⟩
  let V : Finset F := ((hg.2 k).1).toFinset
  let U : F → Finset E := fun q ↦ ((hf.2 q).1).toFinset
  let W : Finset E := V.biUnion U
  have hdet : DeterminesAt (W : Set E) (g ∘ f) k := fun x y hxy ↦
    determinesAt_minRegion hg.1 k (f x) (f y) fun q hq ↦
      determinesAt_minRegion hf.1 q x y fun e he ↦ hxy e <|
        Finset.mem_coe.mpr <| Finset.mem_biUnion.mpr
          ⟨q, ((hg.2 k).1).mem_toFinset.mpr hq, ((hf.2 q).1).mem_toFinset.mpr he⟩
  have hsub := minRegion_subset_of_determinesAt hdet
  refine ⟨W.finite_toSet.subset hsub, (ncard_le_ncard hsub W.finite_toSet).trans ?_⟩
  rw [ncard_coe_finset]
  have hU_le : ∀ q ∈ V, (U q).card ≤ r := fun q _ ↦ by
    have hnc : (U q : Set E).ncard = (minRegion f q).ncard :=
      congrArg Set.ncard (Set.Finite.coe_toFinset ((hf.2 q).1))
    rw [ncard_coe_finset] at hnc; exact hnc ▸ (hf.2 q).2
  have hV_le : V.card ≤ s := by
    have hnc : (V : Set F).ncard = (minRegion g k).ncard :=
      congrArg Set.ncard (Set.Finite.coe_toFinset ((hg.2 k).1))
    rw [ncard_coe_finset] at hnc; exact hnc ▸ (hg.2 k).2
  exact Finset.card_biUnion_le.trans
    ((Finset.sum_le_sum hU_le).trans (by simpa using Nat.mul_le_mul_right r hV_le))

/-- The composition of two narrow functions is narrow. -/
theorem IsNarrow.comp {E F G A B C : Type*}
    [TopologicalSpace A] [Finite A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    [TopologicalSpace C] [DiscreteTopology C]
    {f : (E → A) → (F → B)} {g : (F → B) → (G → C)}
    (hf : IsNarrow f) (hg : IsNarrow g) : IsNarrow (g ∘ f) := by
  rcases hf with ⟨r, hfr⟩; rcases hg with ⟨s, hgs⟩; exact ⟨s * r, hfr.comp hgs⟩

/-- Inductive definition of the local-generation class `L^0_d` of `ℤ^d`-subshifts over finite
discrete alphabets. -/
inductive InL0 (d : ℕ) :
    ∀ {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Fintype α],
      Subshift α (Zd d) → Prop where
  /-- Every `ℤ^d`-fullshift over a nonempty finite discrete alphabet belongs to `L^0_d`. -/
  | fullShift (A : Type) [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [Nonempty A] :
      InL0 d (SymbolicDynamics.FullShift.fullShift A (Zd d))
  /-- Every `H`-periodic `ℤ^d`-shift over a nonempty finite discrete alphabet belongs to `L^0_d`. -/
  | periodic (α : Type) [TopologicalSpace α] [DiscreteTopology α] [Fintype α] [Nonempty α]
      (H : AddSubgroup (Zd d)) : InL0 d (periodicSubshift α H)
  /-- Every nonempty countable `ℤ^d`-subshift belongs to `L^0_d`. -/
  | countable {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
      {X : Subshift α (Zd d)} :
      (X : Set (Zd d → α)).Nonempty → (X : Set (Zd d → α)).Countable → InL0 d X
  /-- Closure of `L^0_d` under binary products of subshifts. -/
  | prod {α₁ α₂ : Type} [TopologicalSpace α₁] [DiscreteTopology α₁] [Fintype α₁]
      [TopologicalSpace α₂] [DiscreteTopology α₂] [Fintype α₂]
      {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)} :
      InL0 d X → InL0 d Y → InL0 d (prodSubshift X Y)
  /-- Closure of `L^0_d` under surjective shift-commuting continuous factor maps. -/
  | factor {α₁ α₂ : Type} [TopologicalSpace α₁] [DiscreteTopology α₁] [Fintype α₁]
      [TopologicalSpace α₂] [DiscreteTopology α₂] [Fintype α₂]
      {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)} {f : X → Y} :
      InL0 d X → X.IsFactorMap Y f → InL0 d Y

/-- Every subshift in `L^0_d` is nonempty. -/
theorem InL0.nonempty {d : ℕ} {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    {X : Subshift α (Zd d)} (hX : InL0 d X) : (X : Set (Zd d → α)).Nonempty := by
  induction hX with
  | fullShift A => exact ⟨fun _ ↦ Classical.arbitrary A, trivial⟩
  | periodic α₀ _ => exact ⟨fun _ ↦ Classical.arbitrary α₀, fun _ _ _ ↦ rfl⟩
  | countable hne _ => exact hne
  | prod _ _ ihX ihY =>
    rcases ihX with ⟨x, hx⟩; rcases ihY with ⟨y, hy⟩; exact ⟨fun p ↦ (x p, y p), hx, hy⟩
  | @factor _ _ _ _ _ _ _ _ _ _ f _ _ ihX =>
    rcases ihX with ⟨x, hx⟩; exact ⟨(f ⟨x, hx⟩).1, (f ⟨x, hx⟩).2⟩

private theorem InL0.reindex {d : ℕ} {α : Type}
    [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    {X : Subshift α (Zd d)} (hX : InL0 d X) (φ : Zd d ≃+ Zd d) :
    InL0 d (reindexSubshift φ X) := by
  induction hX with
  | fullShift A =>
    have heq : reindexSubshift φ (SymbolicDynamics.FullShift.fullShift A (Zd d)) =
        SymbolicDynamics.FullShift.fullShift A (Zd d) := by
      ext z
      rw [mem_reindexSubshift_iff, ← SetLike.mem_coe, ← SetLike.mem_coe, Subshift.coe_fullShift]
      exact ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
    exact heq ▸ InL0.fullShift A
  | periodic α₀ H =>
    have heq : reindexSubshift φ (periodicSubshift α₀ H) =
        periodicSubshift α₀ (H.comap φ.toAddMonoidHom) := by
      ext z; simp only [mem_reindexSubshift_iff, mem_periodicSubshift_iff, Function.comp_apply,
        AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom]
      refine ⟨fun hz p h hh ↦ ?_, fun hz q k hk ↦ ?_⟩
      · have h1 := hz (φ p) (φ h) hh
        rw [← map_add φ p h, φ.symm_apply_apply, φ.symm_apply_apply] at h1
        exact h1
      · have h1 := hz (φ.symm q) (φ.symm k) (by simpa using hk)
        rw [← map_add φ.symm q k] at h1
        exact h1
    exact heq ▸ InL0.periodic α₀ (H.comap φ.toAddMonoidHom)
  | @countable α₀ _ _ _ X₀ hne hcnt =>
    have himg : (reindexSubshift φ X₀ : Set (Zd d → α₀)) =
        (fun x : Zd d → α₀ ↦ x ∘ φ) '' (X₀ : Set (Zd d → α₀)) := by
      ext z; simp only [SetLike.mem_coe, mem_reindexSubshift_iff, mem_image]
      refine ⟨fun hz ↦ ⟨z ∘ φ.symm, hz, funext fun q ↦ congrArg z (φ.symm_apply_apply q)⟩,
        fun ⟨x, hx, hzx⟩ ↦ ?_⟩
      subst hzx
      have heq : (x ∘ φ) ∘ φ.symm = x := funext fun q ↦ congrArg x (φ.apply_symm_apply q)
      rw [heq]; exact hx
    exact InL0.countable (himg ▸ hne.image _) (himg ▸ hcnt.image _)
  | @prod _ _ _ _ _ _ _ _ X₁ X₂ _ _ ihX ihY =>
    have heq : reindexSubshift φ (prodSubshift X₁ X₂) =
        prodSubshift (reindexSubshift φ X₁) (reindexSubshift φ X₂) := by ext; rfl
    exact heq ▸ InL0.prod ihX ihY
  | @factor α₁ α₂ _ _ _ _ _ _ X₁ X₂ g _ hg ih =>
    let g' : reindexSubshift φ X₁ → reindexSubshift φ X₂ :=
      (reindexHomeomorph φ X₂) ∘ g ∘ (reindexHomeomorph φ X₁).symm
    have hg' : (reindexSubshift φ X₁).IsFactorMap (reindexSubshift φ X₂) g' := by
      refine ⟨⟨(reindexHomeomorph φ X₂).continuous.comp
        (hg.1.1.comp (reindexHomeomorph φ X₁).symm.continuous), fun p z ↦ ?_⟩,
        (reindexHomeomorph φ X₂).surjective.comp
          (hg.2.comp (reindexHomeomorph φ X₁).symm.surjective)⟩
      have hsub : X₁.restrictShift (φ p) ((reindexHomeomorph φ X₁).symm z) =
          (reindexHomeomorph φ X₁).symm ((reindexSubshift φ X₁).restrictShift p z) := by
        refine Subtype.ext (funext fun q ↦ ?_)
        change z.1 (φ.symm (φ p + q)) = z.1 (p + φ.symm q)
        rw [map_add, φ.symm_apply_apply]
      refine Subtype.ext (funext fun r ↦ ?_)
      have hstep := congrArg (fun w : X₂ ↦ w.1 (φ r))
        (hg.1.2 (φ p) ((reindexHomeomorph φ X₁).symm z))
      rw [hsub] at hstep
      change (g ((reindexHomeomorph φ X₁).symm ((reindexSubshift φ X₁).restrictShift p z))).1
          (φ r) =
        (g ((reindexHomeomorph φ X₁).symm z)).1 (φ (p + r))
      rw [map_add]; exact hstep
    exact InL0.factor ih hg'

/-- Closure of `L^0_d` under weak conjugacy between `ℤ^d`-subshifts. -/
theorem InL0.of_isSubshiftWeaklyConjugate {d : ℕ} {α₁ α₂ : Type}
    [TopologicalSpace α₁] [DiscreteTopology α₁] [Fintype α₁]
    [TopologicalSpace α₂] [DiscreteTopology α₂] [Fintype α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd d)}
    (hX : InL0 d X) (hXY : IsSubshiftWeaklyConjugate X Y) : InL0 d Y := by
  rcases hXY with ⟨f, φ, hf⟩
  exact InL0.factor (hX.reindex φ) (subshiftEquivOfWeakConjugacy f φ hf).isFactorMap

/-- The local-generation class `L^1`: a compact subset `X ⊆ α^F` over a countable set `F` and finite
discrete alphabet `α` belongs to `L^1` if it is a countable union of ranges of narrow functions
`f_n : A_n^ℕ → α^F` over nonempty finite discrete alphabets `A_n`. -/
def InL1 {F α : Type} [TopologicalSpace α]
    (X : Set (F → α)) : Prop :=
  IsCompact X ∧ ∃ (A : ℕ → Type) (_ : ∀ n, TopologicalSpace (A n))
    (_ : ∀ n, DiscreteTopology (A n)) (_ : ∀ n, Fintype (A n)) (_ : ∀ n, Nonempty (A n))
    (r : ℕ → ℕ) (f : ∀ n, (ℕ → A n) → (F → α)),
    (∀ n, IsRNarrow (r n) (f n)) ∧ X = ⋃ n : ℕ, Set.range (f n)

/-- Every set in `L^1` is nonempty. -/
theorem InL1.nonempty {F α : Type} [TopologicalSpace α]
    {X : Set (F → α)} (hX : InL1 X) : X.Nonempty := by
  rcases hX with ⟨_, A, _, _, _, hAne, _, f, _, hX_eq⟩
  have := hAne 0
  exact ⟨f 0 fun _ ↦ Classical.arbitrary (A 0), hX_eq ▸ mem_iUnion.mpr ⟨0, mem_range_self _⟩⟩

private theorem inL1_range_of_isRNarrow {E F A α : Type} [Countable E]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nonempty A]
    [TopologicalSpace α] [DiscreteTopology α]
    {r : ℕ} {g : (E → A) → (F → α)} (hg : IsRNarrow r g) : InL1 (Set.range g) := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  obtain ⟨ι, hι⟩ := Countable.exists_injective_nat E
  let pull : (ℕ → A) → (E → A) := fun w e ↦ w (ι e)
  have hpull_nar : IsRNarrow 1 pull := isRNarrow_of_forall_exists_determinesAt fun e ↦
    ⟨{ι e}, finite_singleton _, by simp, fun w₁ w₂ hw ↦ hw (ι e) (mem_singleton _)⟩
  have hpull_surj : Function.Surjective pull := fun x ↦ by
    refine ⟨fun n ↦ if h : ∃ e : E, ι e = n then x (Classical.choose h)
      else Classical.arbitrary A, funext fun e ↦ ?_⟩
    have hex : ∃ e' : E, ι e' = ι e := ⟨e, rfl⟩
    simp only [pull, hex, ↓reduceDIte, hι (Classical.choose_spec hex)]
  have hcomp : IsRNarrow r (g ∘ pull) := by simpa using hpull_nar.comp hg
  refine ⟨isCompact_range hg.1, fun _ ↦ A, fun _ ↦ inferInstance, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ r, fun _ ↦ g ∘ pull,
    fun _ ↦ hcomp, ?_⟩
  ext y; simp [hpull_surj.range_comp g]

/-- Closure of `L^1` under weak factor maps between subshifts. -/
theorem InL1.of_isSubshiftWeakFactor {d e : ℕ} {α₁ α₂ : Type}
    [TopologicalSpace α₁] [DiscreteTopology α₁]
    [TopologicalSpace α₂] [DiscreteTopology α₂] [Finite α₂]
    {X : Subshift α₁ (Zd d)} {Y : Subshift α₂ (Zd e)}
    (hX : InL1 (X : Set (Zd d → α₁))) (hXY : IsSubshiftWeakFactor X Y) :
    InL1 (Y : Set (Zd e → α₂)) := by
  classical
  rcases hXY with ⟨g, φ, hg_cont, hg_surj, hg_eq⟩
  rcases hX with ⟨hX_comp, A, hAt, hAd, hAf, hAne, r, f, hf_nar, hX_eq⟩
  obtain ⟨U, hU⟩ := exists_finset_const_on_compact hX_comp
    (ψ := fun x : X ↦ (g x).1 0) ((continuous_apply 0).comp (continuous_subtype_val.comp hg_cont))
  have hg_p : ∀ (p : Zd e) (x₁ x₂ : X),
      (∀ u ∈ U, x₁.1 (φ p + u) = x₂.1 (φ p + u)) → (g x₁).1 p = (g x₂).1 p := by
    intro p x₁ x₂ heq
    have hp₁ : (g x₁).1 p = (g (X.restrictShift (φ p) x₁)).1 0 := by
      simpa [Subshift.coe_restrictShift, shift_apply] using
        congrArg (fun y : Y ↦ y.1 0) (hg_eq p x₁)
    have hp₂ : (g x₂).1 p = (g (X.restrictShift (φ p) x₂)).1 0 := by
      simpa [Subshift.coe_restrictShift, shift_apply] using
        congrArg (fun y : Y ↦ y.1 0) (hg_eq p x₂)
    exact hp₁.trans ((hU _ _ heq).trans hp₂.symm)
  have hmemX : ∀ (n : ℕ) (w : ℕ → A n), f n w ∈ X := fun n w ↦ by
    change f n w ∈ (X : Set (Zd d → α₁)); rw [hX_eq]; exact mem_iUnion.mpr ⟨n, mem_range_self w⟩
  let f' : ∀ n : ℕ, (ℕ → A n) → (Zd e → α₂) := fun n w ↦ (g ⟨f n w, hmemX n w⟩).1
  refine ⟨Y.isClosed.isCompact, A, hAt, hAd, hAf, hAne, fun n ↦ U.card * r n, f',
    fun n ↦ ?_, ?_⟩
  · let _ := hAt n; let _ := hAd n; let _ := hAf n
    refine isRNarrow_of_forall_exists_determinesAt fun p ↦ ?_
    let S : Set ℕ := ⋃ u ∈ U, minRegion (f n) (φ p + u)
    have hScard : S.ncard ≤ U.card * r n := by
      have hbi : S.ncard ≤ ∑ u ∈ U, (minRegion (f n) (φ p + u)).ncard := by
        clear hU hg_p
        induction U using Finset.induction_on with
        | empty => simp [S]
        | insert u U hu ih =>
          have hfin_u := ((hf_nar n).2 (φ p + u)).1
          have hfin_U : (⋃ v ∈ U, minRegion (f n) (φ p + v)).Finite :=
            U.finite_toSet.biUnion fun v _ ↦ ((hf_nar n).2 (φ p + v)).1
          have hsplit : (⋃ v ∈ insert u U, minRegion (f n) (φ p + v)) =
              minRegion (f n) (φ p + u) ∪ (⋃ v ∈ U, minRegion (f n) (φ p + v)) := by
            ext k; simp
          change (⋃ v ∈ insert u U, minRegion (f n) (φ p + v)).ncard ≤ _
          rw [hsplit, Finset.sum_insert hu]
          exact (ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
      exact hbi.trans ((Finset.sum_le_sum fun u _ ↦ ((hf_nar n).2 (φ p + u)).2).trans (by simp))
    refine ⟨S, U.finite_toSet.biUnion fun u _ ↦ ((hf_nar n).2 (φ p + u)).1, hScard,
      fun w₁ w₂ hw ↦ hg_p p ⟨f n w₁, hmemX n w₁⟩ ⟨f n w₂, hmemX n w₂⟩ fun u hu ↦
        determinesAt_minRegion (hf_nar n).1 (φ p + u) w₁ w₂ fun i hi ↦ hw i (mem_biUnion hu hi)⟩
  · ext y; simp only [mem_iUnion, mem_range]
    refine ⟨fun hy ↦ ?_, fun ⟨n, w, hw⟩ ↦ hw ▸ (g ⟨f n w, hmemX n w⟩).2⟩
    obtain ⟨x, hx⟩ := hg_surj ⟨y, hy⟩
    obtain ⟨n, w, hw⟩ := mem_iUnion.mp (hX_eq ▸ x.2 : x.1 ∈ ⋃ n, Set.range (f n))
    have hx_sub : (⟨f n w, hmemX n w⟩ : X) = x := Subtype.ext hw
    exact ⟨n, w, by simp [f', hx_sub, hx]⟩

/-- Every subshift in `L^0_d` belongs to `L^1`. -/
theorem InL0.inL1 {d : ℕ} {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    {X : Subshift α (Zd d)} (hX : InL0 d X) : InL1 (X : Set (Zd d → α)) := by
  induction hX with
  | fullShift A =>
    simpa [Set.range_id] using inL1_range_of_isRNarrow (isRNarrow_one_id (E := Zd d) (A := A))
  | periodic α₀ H =>
    let Q := Zd d ⧸ H
    let g : (Q → α₀) → (Zd d → α₀) := fun y p ↦ y (QuotientAddGroup.mk p)
    have hg_nar : IsRNarrow 1 g := isRNarrow_of_forall_exists_determinesAt fun p ↦
      ⟨{QuotientAddGroup.mk p}, finite_singleton _, by simp, fun _ _ hy ↦ hy _ (mem_singleton _)⟩
    have hrange : Set.range g = (periodicSubshift α₀ H : Set (Zd d → α₀)) := by
      ext x; simp only [mem_range, SetLike.mem_coe, mem_periodicSubshift_iff]
      refine ⟨fun ⟨y, hy⟩ p h hh ↦ ?_, fun hx ↦ ?_⟩
      · subst hy; change y (QuotientAddGroup.mk (p + h)) = y (QuotientAddGroup.mk p)
        rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff h).mpr hh, add_zero]
      · refine ⟨Quotient.lift x fun p q hpq ↦ ?_, funext fun _ ↦ rfl⟩
        have hsub : p - q ∈ H := by
          have hneg : -(-p + q) ∈ H := H.neg_mem (QuotientAddGroup.leftRel_apply.mp hpq)
          have heq : -(-p + q) = p - q := by abel
          exact heq ▸ hneg
        have hadd : q + (p - q) = p := by abel
        exact hadd ▸ hx q (p - q) hsub
    have : Countable Q := Quotient.countable
    exact hrange ▸ inL1_range_of_isRNarrow hg_nar
  | @countable _ _ _ _ X₀ hne hcnt =>
    obtain ⟨seq, hsurj⟩ := (Set.countable_iff_exists_surjective hne).mp hcnt
    refine ⟨X₀.isClosed.isCompact, fun _ ↦ PUnit, fun _ ↦ ⊥, fun _ ↦ ⟨rfl⟩,
      fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ 0, fun n _ ↦ (seq n).1, fun n ↦ ?_, ?_⟩
    · let _ : TopologicalSpace PUnit := ⊥; have : DiscreteTopology PUnit := ⟨rfl⟩
      exact isRNarrow_zero_iff_const.mpr ⟨(seq n).1, fun _ ↦ rfl⟩
    · ext x; simp only [mem_iUnion, mem_range]
      refine ⟨fun hx ↦ ?_, fun ⟨n, _, hw⟩ ↦ hw ▸ (seq n).2⟩
      obtain ⟨n, hn⟩ := hsurj ⟨x, hx⟩
      exact ⟨n, fun _ ↦ PUnit.unit, congrArg Subtype.val hn⟩
  | @prod α₁ α₂ _ _ _ _ _ _ X₁ X₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨_, A₁, hAt₁, hAd₁, hAf₁, hAne₁, r₁, f₁, hf₁, hX₁_eq⟩
    rcases ih₂ with ⟨_, A₂, hAt₂, hAd₂, hAf₂, hAne₂, r₂, f₂, hf₂, hX₂_eq⟩
    let up : ℕ → ℕ × ℕ := Nat.pairEquiv.symm
    let A : ℕ → Type := fun k ↦ A₁ (up k).1 × A₂ (up k).2
    let hAt : ∀ k, TopologicalSpace (A k) := fun k ↦
      @instTopologicalSpaceProd _ _ (hAt₁ (up k).1) (hAt₂ (up k).2)
    have hAd : ∀ k, @DiscreteTopology (A k) (hAt k) := fun k ↦ by
      let _ := hAt₁ (up k).1; let _ := hAd₁ (up k).1
      let _ := hAt₂ (up k).2; let _ := hAd₂ (up k).2
      exact instDiscreteTopologyProd
    let hAf : ∀ k, Fintype (A k) := fun k ↦ @instFintypeProd _ _ (hAf₁ (up k).1) (hAf₂ (up k).2)
    have hAne : ∀ k, Nonempty (A k) := fun k ↦ by
      have := hAne₁ (up k).1; have := hAne₂ (up k).2; exact instNonemptyProd
    let f : ∀ k, (ℕ → A k) → (Zd d → α₁ × α₂) := fun k w p ↦
      (f₁ (up k).1 (fun i ↦ (w i).1) p, f₂ (up k).2 (fun i ↦ (w i).2) p)
    refine ⟨(prodSubshift X₁ X₂).isClosed.isCompact, A, hAt, hAd, hAf, hAne,
      fun k ↦ r₁ (up k).1 + r₂ (up k).2, f, fun k ↦ ?_, ?_⟩
    · let m := (up k).1; let n := (up k).2
      let _ := hAt₁ m; let _ := hAd₁ m; let _ := hAf₁ m
      let _ := hAt₂ n; let _ := hAd₂ n; let _ := hAf₂ n
      let _ := hAt k; let _ := hAd k
      refine isRNarrow_of_forall_exists_determinesAt fun p ↦ ?_
      refine ⟨minRegion (f₁ m) p ∪ minRegion (f₂ n) p,
        ((hf₁ m).2 p).1.union ((hf₂ n).2 p).1,
        (ncard_union_le _ _).trans (Nat.add_le_add ((hf₁ m).2 p).2 ((hf₂ n).2 p).2),
        fun w₁ w₂ hw ↦ Prod.ext
          (determinesAt_minRegion (hf₁ m).1 p _ _ fun i hi ↦ congrArg Prod.fst (hw i (Or.inl hi)))
          (determinesAt_minRegion (hf₂ n).1 p _ _ fun i hi ↦ congrArg Prod.snd (hw i (Or.inr hi)))⟩
    · ext z; simp only [SetLike.mem_coe, mem_prodSubshift_iff, mem_iUnion, mem_range]
      refine ⟨fun ⟨hz₁, hz₂⟩ ↦ ?_, fun ⟨k, w, hw⟩ ↦ ?_⟩
      · have hz₁' : (fun p ↦ (z p).1) ∈ ⋃ m, Set.range (f₁ m) := hX₁_eq ▸ hz₁
        have hz₂' : (fun p ↦ (z p).2) ∈ ⋃ n, Set.range (f₂ n) := hX₂_eq ▸ hz₂
        obtain ⟨m, w₁, hw₁⟩ := mem_iUnion.mp hz₁'
        obtain ⟨n, w₂, hw₂⟩ := mem_iUnion.mp hz₂'
        let k := Nat.pairEquiv (m, n)
        have hmn : up k = (m, n) := Nat.pairEquiv.symm_apply_apply (m, n)
        have hm' : (up k).1 = m := congrArg Prod.fst hmn
        have hn' : (up k).2 = n := congrArg Prod.snd hmn
        refine ⟨k, ?_⟩
        have hpair : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (w₁ : ℕ → A₁ m₁) (p : Zd d),
            f₁ m₂ (fun i ↦ cast (congrArg A₁ hm) (w₁ i)) p = f₁ m₁ w₁ p := by
          intro m₁ m₂ hm w₁ p; cases hm; rfl
        have hpair₂ : ∀ {n₁ n₂ : ℕ} (hn : n₁ = n₂) (w₂ : ℕ → A₂ n₁) (p : Zd d),
            f₂ n₂ (fun i ↦ cast (congrArg A₂ hn) (w₂ i)) p = f₂ n₁ w₂ p := by
          intro n₁ n₂ hn w₂ p; cases hn; rfl
        let w : ℕ → A k := fun i ↦
          (cast (congrArg A₁ hm'.symm) (w₁ i), cast (congrArg A₂ hn'.symm) (w₂ i))
        refine ⟨w, funext fun p ↦ Prod.ext ?_ ?_⟩
        · exact (hpair hm'.symm w₁ p).trans (congrFun hw₁ p)
        · exact (hpair₂ hn'.symm w₂ p).trans (congrFun hw₂ p)
      · subst hw
        refine ⟨?_, ?_⟩
        · change f₁ (up k).1 (fun i ↦ (w i).1) ∈ (X₁ : Set (Zd d → α₁))
          rw [hX₁_eq]; exact mem_iUnion.mpr ⟨(up k).1, mem_range_self _⟩
        · change f₂ (up k).2 (fun i ↦ (w i).2) ∈ (X₂ : Set (Zd d → α₂))
          rw [hX₂_eq]; exact mem_iUnion.mpr ⟨(up k).2, mem_range_self _⟩
  | factor _ hf ih => exact ih.of_isSubshiftWeakFactor (.of_isFactorMap hf)

/-! ### Strict inclusion `L^0 ⊊ L^1` -/

/-- One-dimensional marked-palindrome subshift over `Fin 3 = {0, 1, 2}`: configurations contain at
most one symbol `2`, and whenever `x(c) = 2`, `x` is symmetric around `c` (`x(c - k) = x(c + k)`).
-/
def palMarkerSubshift : Subshift (Fin 3) (Zd 1) where
  carrier := {x : Zd 1 → Fin 3 |
    (∀ i j : ℤ, x (vec1 i) = 2 → x (vec1 j) = 2 → i = j) ∧
      (∀ c k : ℤ, x (vec1 c) = 2 → x (vec1 (c - k)) = x (vec1 (c + k)))}
  isClosed := by
    have heq : {x : Zd 1 → Fin 3 |
        (∀ i j : ℤ, x (vec1 i) = 2 → x (vec1 j) = 2 → i = j) ∧
          (∀ c k : ℤ, x (vec1 c) = 2 → x (vec1 (c - k)) = x (vec1 (c + k)))} =
        (⋂ (i : ℤ) (j : ℤ) (_ : i ≠ j),
          ({x : Zd 1 → Fin 3 | x (vec1 i) = 2} ∩ {x : Zd 1 → Fin 3 | x (vec1 j) = 2})ᶜ) ∩
        (⋂ (c : ℤ) (k : ℤ),
          {x : Zd 1 → Fin 3 | x (vec1 c) = 2}ᶜ ∪
            {x : Zd 1 → Fin 3 | x (vec1 (c - k)) = x (vec1 (c + k))}) := by
      ext x; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, mem_union]
      exact ⟨fun ⟨hu, hs⟩ ↦ ⟨fun i j hij ⟨hi, hj⟩ ↦ hij (hu i j hi hj),
          fun c k ↦ if hxc : x (vec1 c) = 2 then Or.inr (hs c k hxc) else Or.inl hxc⟩,
        fun ⟨hu, hs⟩ ↦ ⟨fun i j hi hj ↦ by_contra fun hij ↦ hu i j hij ⟨hi, hj⟩,
          fun c k hc ↦ (hs c k).resolve_left (not_not.mpr hc)⟩⟩
    rw [heq]
    have ev : ∀ z : ℤ, Continuous fun x : Zd 1 → Fin 3 ↦ x (vec1 z) :=
      fun z ↦ continuous_apply (vec1 z)
    refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_).inter
      (isClosed_iInter fun c ↦ isClosed_iInter fun k ↦ ?_)
    · exact IsOpen.isClosed_compl
        (((isOpen_discrete ({(2 : Fin 3)} : Set (Fin 3))).preimage (ev i)).inter
          ((isOpen_discrete ({(2 : Fin 3)} : Set (Fin 3))).preimage (ev j)))
    · exact (IsOpen.isClosed_compl
        ((isOpen_discrete ({(2 : Fin 3)} : Set (Fin 3))).preimage (ev c))).union
        (isClosed_eq (ev (c - k)) (ev (c + k)))
  mapsTo := by
    intro g x ⟨hu, hs⟩
    have hshift_vec1 : ∀ z : ℤ, shift g x (vec1 z) = x (vec1 (g 0 + z)) := fun z ↦ by
      have hgz : g + vec1 z = vec1 (g 0 + z) := by ext idx; rw [Subsingleton.elim idx 0]; rfl
      rw [shift_apply, hgz]
    refine ⟨fun i j hi hj ↦ ?_, fun c k hc ↦ ?_⟩
    · rw [hshift_vec1] at hi hj; have := hu (g 0 + i) (g 0 + j) hi hj; omega
    · rw [hshift_vec1] at hc ⊢; rw [hshift_vec1]
      have hsym := hs (g 0 + c) k hc
      have h₁ : g 0 + (c - k) = g 0 + c - k := by omega
      have h₂ : g 0 + (c + k) = g 0 + c + k := by omega
      rwa [h₁, h₂]

/-- Membership characterization for `palMarkerSubshift`. -/
@[simp, grind =] theorem mem_palMarkerSubshift_iff {x : Zd 1 → Fin 3} :
    x ∈ palMarkerSubshift ↔
      (∀ i j : ℤ, x (vec1 i) = 2 → x (vec1 j) = 2 → i = j) ∧
        (∀ c k : ℤ, x (vec1 c) = 2 → x (vec1 (c - k)) = x (vec1 (c + k))) := Iff.rfl

private def intToNatInj (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z - 1).toNat + 1

private theorem intToNatInj_injective : Function.Injective intToNatInj := by
  intro z₁ z₂ h; dsimp only [intToNatInj] at h; split_ifs at h <;> omega

private def palGenNone (y : ℕ → Bool) : Zd 1 → Fin 3 :=
  fun p ↦ if y (intToNatInj (p 0)) then 1 else 0

private theorem palGenNone_mem (y : ℕ → Bool) : palGenNone y ∈ palMarkerSubshift := by
  refine ⟨fun i j hi _ ↦ ?_, fun c k hc ↦ ?_⟩
  · dsimp only [palGenNone] at hi
    by_cases hy : y (intToNatInj i) = true
    · rw [vec1_apply, ite_eq_left hy] at hi; exact absurd hi (by decide)
    · rw [vec1_apply, ite_eq_right hy] at hi; exact absurd hi (by decide)
  · dsimp only [palGenNone] at hc
    by_cases hy : y (intToNatInj c) = true
    · rw [vec1_apply, ite_eq_left hy] at hc; exact absurd hc (by decide)
    · rw [vec1_apply, ite_eq_right hy] at hc; exact absurd hc (by decide)

private def palGenSome (c : ℤ) (y : ℕ → Bool) : Zd 1 → Fin 3 :=
  fun p ↦ if p 0 = c then 2 else if y (p 0 - c).natAbs then 1 else 0

private theorem palGenSome_mem (c : ℤ) (y : ℕ → Bool) : palGenSome c y ∈ palMarkerSubshift := by
  refine ⟨fun i j hi hj ↦ ?_, fun c' k hc' ↦ ?_⟩
  · have hic : i = c := by
      by_contra hne
      dsimp only [palGenSome] at hi; rw [vec1_apply, ite_eq_right hne] at hi
      by_cases hy : y (i - c).natAbs = true <;> simp [hy] at hi
    have hjc : j = c := by
      by_contra hne
      dsimp only [palGenSome] at hj; rw [vec1_apply, ite_eq_right hne] at hj
      by_cases hy : y (j - c).natAbs = true <;> simp [hy] at hj
    exact hic.trans hjc.symm
  · have hcc : c' = c := by
      by_contra hne
      dsimp only [palGenSome] at hc'; rw [vec1_apply, ite_eq_right hne] at hc'
      by_cases hy : y (c' - c).natAbs = true <;> simp [hy] at hc'
    subst hcc
    by_cases hk : k = 0
    · simp [hk]
    · have h₁ : c' - k ≠ c' := by omega
      have h₂ : c' + k ≠ c' := by omega
      simp [palGenSome, h₁, h₂]

private def natToOptionInt (n : ℕ) : Option ℤ :=
  if n = 0 then none
  else some (if n % 2 = 1 then ((n / 2 : ℕ) : ℤ) else -(((n / 2 : ℕ) : ℤ)))

private theorem natToOptionInt_surjective : Function.Surjective natToOptionInt := by
  rintro (_ | c)
  · exact ⟨0, rfl⟩
  · by_cases hc : 0 ≤ c
    · refine ⟨2 * c.toNat + 1, ?_⟩
      have hmod : (2 * c.toNat + 1) % 2 = 1 := by omega
      have hdiv : (2 * c.toNat + 1) / 2 = c.toNat := by omega
      simp [natToOptionInt, hmod, hdiv, Int.toNat_of_nonneg hc]
    · let k : ℕ := (-c).toNat
      refine ⟨2 * k, ?_⟩
      have hne : 2 * k ≠ 0 := by omega
      have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      have hck : -((k : ℤ)) = c := by omega
      simp [natToOptionInt, hne, hmod, hdiv, hck]

/-- `palMarkerSubshift` belongs to `L^1`. -/
theorem palMarkerSubshift_inL1 : InL1 (palMarkerSubshift : Set (Zd 1 → Fin 3)) := by
  let f : ℕ → (ℕ → Bool) → (Zd 1 → Fin 3) := fun n ↦
    match natToOptionInt n with | none => palGenNone | some c => palGenSome c
  refine ⟨palMarkerSubshift.isClosed.isCompact, fun _ ↦ Bool, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun _ ↦ 1, f,
    fun n ↦ ?_, ?_⟩
  · dsimp only [f]; cases natToOptionInt n with
    | none => exact isRNarrow_of_forall_exists_determinesAt fun p ↦
        ⟨{intToNatInj (p 0)}, finite_singleton _, by simp,
          fun _ _ hy ↦ by simp [palGenNone, hy _ (mem_singleton _)]⟩
    | some c => exact isRNarrow_of_forall_exists_determinesAt fun p ↦
        ⟨{(p 0 - c).natAbs}, finite_singleton _, by simp,
          fun _ _ hy ↦ by simp [palGenSome, hy _ (mem_singleton _)]⟩
  · ext x; simp only [SetLike.mem_coe, mem_iUnion, mem_range]
    refine ⟨fun ⟨hu, hs⟩ ↦ ?_, fun ⟨n, y, hy⟩ ↦ ?_⟩
    · by_cases h2 : ∃ c : ℤ, x (vec1 c) = 2
      · obtain ⟨c, hc⟩ := h2; obtain ⟨n, hn⟩ := natToOptionInt_surjective (some c)
        refine ⟨n, fun m ↦ decide (x (vec1 (c + (m : ℤ))) = 1), ?_⟩
        simp only [f, hn]; ext p
        by_cases hpc : p 0 = c
        · have hp_eq : p = vec1 c := by rw [← eta_vec1 p, hpc]
          simp [palGenSome, hp_eq, hc]
        · have hx_ne2 : x p ≠ 2 := fun hp2 ↦ hpc <| hu (p 0) c (by rwa [eta_vec1]) hc
          let m : ℕ := (p 0 - c).natAbs
          have hxp_eq : x p = x (vec1 (c + (m : ℤ))) := by
            rw [← eta_vec1 p]
            rcases (by omega : p 0 = c + (m : ℤ) ∨ p 0 = c - (m : ℤ)) with hpos | hneg
            · rw [hpos]
            · rw [hneg, hs c (m : ℤ) hc]
          have hgoal : palGenSome c (fun m ↦ decide (x (vec1 (c + (m : ℤ))) = 1)) p = x p := by
            dsimp only [palGenSome]
            rw [ite_eq_right hpc]
            change (if decide (x (vec1 (c + (m : ℤ))) = 1) = true then 1 else 0) = x p
            rw [← hxp_eq]
            generalize hxv : x p = v at hx_ne2 ⊢
            fin_cases v <;> simp_all
          exact congrArg Fin.val hgoal
      · push Not at h2; obtain ⟨n, hn⟩ := natToOptionInt_surjective none
        classical
        refine ⟨n, fun m ↦ decide (∃ z : ℤ, intToNatInj z = m ∧ x (vec1 z) = 1), ?_⟩
        simp only [f, hn]; ext p
        have hex : (∃ z : ℤ, intToNatInj z = intToNatInj (p 0) ∧ x (vec1 z) = 1) ↔ x p = 1 :=
          ⟨fun ⟨z, hz, hx1⟩ ↦ by rwa [intToNatInj_injective hz, eta_vec1] at hx1,
            fun hxp ↦ ⟨p 0, rfl, by rwa [eta_vec1]⟩⟩
        have hx_ne2 : x p ≠ 2 := by simpa [eta_vec1] using h2 (p 0)
        simp only [palGenNone, decide_eq_true_eq, hex]
        generalize hxv : x p = v at hx_ne2 ⊢
        fin_cases v <;> simp_all
    · subst hy; dsimp only [f]
      rcases hopt : natToOptionInt n with _ | c
      · exact palGenNone_mem y
      · exact palGenSome_mem c y

private theorem periodicSubshift_zd1_countable_of_ne_bot {α : Type}
    [TopologicalSpace α] [DiscreteTopology α] [Finite α]
    {H : AddSubgroup (Zd 1)} {k : ℤ} (hk : k ≠ 0) (hkH : vec1 k ∈ H) :
    (periodicSubshift α H : Set (Zd 1 → α)).Countable := by
  let m : ℕ := k.natAbs
  have hm_pos : 0 < (m : ℤ) := by omega
  have hmH : vec1 (m : ℤ) ∈ H := by
    rcases Int.natAbs_eq k with hpos | hneg
    · exact hpos.symm ▸ hkH
    · have hmk : (m : ℤ) = -k := by omega
      rw [hmk, vec1_neg]; exact H.neg_mem hkH
  let res : periodicSubshift α H → (Fin m → α) := fun x i ↦ x.1 (vec1 (i.1 : ℤ))
  have hres_inj : Function.Injective res := fun x₁ x₂ heq ↦ Subtype.ext <| funext fun p ↦ by
    let r : ℤ := p 0 % (m : ℤ); let q : ℤ := p 0 / (m : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg (p 0) (by omega)
    have hrm : r < (m : ℤ) := Int.emod_lt_of_pos (p 0) hm_pos
    have hp_eq : p = vec1 r + vec1 (q * (m : ℤ)) := by
      rw [← eta_vec1 p, ← vec1_add]; congr 1
      linarith [Int.mul_ediv_add_emod (p 0) (m : ℤ)]
    have hqmH : vec1 (q * (m : ℤ)) ∈ H := H.zsmul_mem hmH q
    rw [hp_eq, x₁.2 (vec1 r) _ hqmH, x₂.2 (vec1 r) _ hqmH]
    simpa [res, Int.toNat_of_nonneg hr0] using congrFun heq ⟨r.toNat, by omega⟩
  have : Finite (periodicSubshift α H) := Finite.of_injective res hres_inj
  exact Set.to_countable _

private theorem inL0_zd1_normal_form {α : Type}
    [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
    {Y : Subshift α (Zd 1)} (hY : InL0 1 Y) :
    ∃ (B C : Type) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Fintype B)
      (_ : Nonempty B) (_ : TopologicalSpace C) (_ : DiscreteTopology C) (_ : Fintype C)
      (_ : Nonempty C) (Z : Subshift B (Zd 1))
      (π : prodSubshift Z (fullShift C (Zd 1)) → Y),
      (Z : Set (Zd 1 → B)).Countable ∧ (prodSubshift Z (fullShift C (Zd 1))).IsFactorMap Y π := by
  have hFull : ∀ (A : Type) [TopologicalSpace A] [DiscreteTopology A] [Fintype A] [Nonempty A],
      ∃ (B C : Type) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Fintype B)
        (_ : Nonempty B) (_ : TopologicalSpace C) (_ : DiscreteTopology C) (_ : Fintype C)
        (_ : Nonempty C) (Z : Subshift B (Zd 1))
        (π : prodSubshift Z (fullShift C (Zd 1)) → fullShift A (Zd 1)),
        (Z : Set (Zd 1 → B)).Countable ∧
          (prodSubshift Z (fullShift C (Zd 1))).IsFactorMap (fullShift A (Zd 1)) π := by
    intro A _ _ _ _
    let _ : TopologicalSpace PUnit := ⊥; have : DiscreteTopology PUnit := ⟨rfl⟩
    let Z : Subshift PUnit (Zd 1) := fullShift PUnit (Zd 1)
    let proj : prodSubshift Z (fullShift A (Zd 1)) → fullShift A (Zd 1) :=
      fun z ↦ ⟨fun p ↦ (z.1 p).2, trivial⟩
    have hcont : Continuous proj :=
      Continuous.subtype_mk
        (continuous_pi fun p ↦
          continuous_snd.comp ((continuous_apply p).comp continuous_subtype_val)) _
    exact ⟨PUnit, A, ⊥, ⟨rfl⟩, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, Z, proj, Set.to_countable _,
      ⟨⟨hcont, fun _ _ ↦ rfl⟩,
        fun y ↦ ⟨⟨fun p ↦ (PUnit.unit, y.1 p), trivial, trivial⟩, Subtype.ext rfl⟩⟩⟩
  have hCnt : ∀ {α₀ : Type} [TopologicalSpace α₀] [DiscreteTopology α₀] [Fintype α₀]
      [Nonempty α₀] (X₀ : Subshift α₀ (Zd 1)), (X₀ : Set (Zd 1 → α₀)).Countable →
      ∃ (B C : Type) (_ : TopologicalSpace B) (_ : DiscreteTopology B) (_ : Fintype B)
        (_ : Nonempty B) (_ : TopologicalSpace C) (_ : DiscreteTopology C) (_ : Fintype C)
        (_ : Nonempty C) (Z : Subshift B (Zd 1))
        (π : prodSubshift Z (fullShift C (Zd 1)) → X₀),
        (Z : Set (Zd 1 → B)).Countable ∧
          (prodSubshift Z (fullShift C (Zd 1))).IsFactorMap X₀ π := by
    intro α₀ _ _ _ _ X₀ hcnt
    let _ : TopologicalSpace PUnit := ⊥; have : DiscreteTopology PUnit := ⟨rfl⟩
    let proj : prodSubshift X₀ (fullShift PUnit (Zd 1)) → X₀ :=
      fun z ↦ ⟨fun p ↦ (z.1 p).1, z.2.1⟩
    have hcont : Continuous proj :=
      Continuous.subtype_mk
        (continuous_pi fun p ↦
          continuous_fst.comp ((continuous_apply p).comp continuous_subtype_val)) _
    exact ⟨α₀, PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
      ⊥, ⟨rfl⟩, inferInstance, inferInstance, X₀, proj, hcnt,
      ⟨⟨hcont, fun _ _ ↦ rfl⟩,
        fun y ↦ ⟨⟨fun p ↦ (y.1 p, PUnit.unit), y.2, trivial⟩, Subtype.ext rfl⟩⟩⟩
  induction hY with
  | fullShift A => exact hFull A
  | periodic α₀ H =>
    by_cases hbot : ∀ k : ℤ, k ≠ 0 → vec1 k ∉ H
    · have hH_eq : H = ⊥ := by
        ext h; simp only [AddSubgroup.mem_bot]
        refine ⟨fun hh ↦ ?_, fun hh ↦ hh ▸ H.zero_mem⟩
        by_contra hne
        exact hbot (h 0) (fun h0 ↦ hne (by rw [← eta_vec1 h, h0, vec1_zero])) (by rwa [eta_vec1])
      rw [hH_eq, periodicSubshift_bot]; exact hFull α₀
    · push Not at hbot; obtain ⟨k, hk, hkH⟩ := hbot
      exact hCnt (periodicSubshift α₀ H) (periodicSubshift_zd1_countable_of_ne_bot hk hkH)
  | @countable α₀ _ _ _ X₀ hne hcnt =>
    obtain ⟨x₀, _⟩ := hne; have : Nonempty α₀ := ⟨x₀ 0⟩; exact hCnt X₀ hcnt
  | @prod α₁ α₂ _ _ _ _ _ _ X₁ X₂ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨B₁, C₁, tB₁, dB₁, fB₁, nB₁, tC₁, dC₁, fC₁, nC₁, Z₁, π₁, hZ₁, hπ₁⟩
    rcases ih₂ with ⟨B₂, C₂, tB₂, dB₂, fB₂, nB₂, tC₂, dC₂, fC₂, nC₂, Z₂, π₂, hZ₂, hπ₂⟩
    let _ := tB₁; let _ := dB₁; let _ := fB₁; let _ := nB₁
    let _ := tC₁; let _ := dC₁; let _ := fC₁; let _ := nC₁
    let _ := tB₂; let _ := dB₂; let _ := fB₂; let _ := nB₂
    let _ := tC₂; let _ := dC₂; let _ := fC₂; let _ := nC₂
    let Z := prodSubshift Z₁ Z₂
    have hZ_cnt : (Z : Set (Zd 1 → B₁ × B₂)).Countable := by
      have : Countable Z₁ := hZ₁.to_subtype; have : Countable Z₂ := hZ₂.to_subtype
      exact Set.countable_coe_iff.mp
        (Function.Injective.countable (prodSubshiftHomeomorph Z₁ Z₂).injective)
    let fstMap : prodSubshift Z (fullShift (C₁ × C₂) (Zd 1)) →
        prodSubshift Z₁ (fullShift C₁ (Zd 1)) :=
      fun w ↦ ⟨fun p ↦ ((w.1 p).1.1, (w.1 p).2.1), w.2.1.1, trivial⟩
    let sndMap : prodSubshift Z (fullShift (C₁ × C₂) (Zd 1)) →
        prodSubshift Z₂ (fullShift C₂ (Zd 1)) :=
      fun w ↦ ⟨fun p ↦ ((w.1 p).1.2, (w.1 p).2.2), w.2.1.2, trivial⟩
    have hfst_cont : Continuous fstMap :=
      Continuous.subtype_mk (continuous_pi fun p ↦ Continuous.prodMk
        (continuous_fst.comp (continuous_fst.comp
          ((continuous_apply p).comp continuous_subtype_val)))
        (continuous_fst.comp (continuous_snd.comp
          ((continuous_apply p).comp continuous_subtype_val)))) _
    have hsnd_cont : Continuous sndMap :=
      Continuous.subtype_mk (continuous_pi fun p ↦ Continuous.prodMk
        (continuous_snd.comp (continuous_fst.comp
          ((continuous_apply p).comp continuous_subtype_val)))
        (continuous_snd.comp (continuous_snd.comp
          ((continuous_apply p).comp continuous_subtype_val)))) _
    let π : prodSubshift Z (fullShift (C₁ × C₂) (Zd 1)) → prodSubshift X₁ X₂ :=
      fun w ↦ (prodSubshiftHomeomorph X₁ X₂).symm (π₁ (fstMap w), π₂ (sndMap w))
    have hπ_cont : Continuous π :=
      (prodSubshiftHomeomorph X₁ X₂).symm.continuous.comp
        ((hπ₁.1.1.comp hfst_cont).prodMk (hπ₂.1.1.comp hsnd_cont))
    refine ⟨B₁ × B₂, C₁ × C₂, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, Z, π, hZ_cnt,
      ⟨⟨hπ_cont, fun g w ↦ ?_⟩, fun y ↦ ?_⟩⟩
    · apply (prodSubshiftHomeomorph X₁ X₂).injective
      have hL : (prodSubshiftHomeomorph X₁ X₂)
          (π ((prodSubshift Z (fullShift (C₁ × C₂) (Zd 1))).restrictShift g w)) =
          (π₁ ((prodSubshift Z₁ (fullShift C₁ (Zd 1))).restrictShift g (fstMap w)),
           π₂ ((prodSubshift Z₂ (fullShift C₂ (Zd 1))).restrictShift g (sndMap w))) := by
        dsimp only [π]
        rw [(prodSubshiftHomeomorph X₁ X₂).apply_symm_apply]
        rfl
      have hR : (prodSubshiftHomeomorph X₁ X₂) ((prodSubshift X₁ X₂).restrictShift g (π w)) =
          (X₁.restrictShift g (π₁ (fstMap w)), X₂.restrictShift g (π₂ (sndMap w))) := by
        rw [prodSubshiftHomeomorph_restrictShift]
        dsimp only [π]
        rw [(prodSubshiftHomeomorph X₁ X₂).apply_symm_apply]
      rw [hL, hR, hπ₁.1.2, hπ₂.1.2]
    · obtain ⟨u₁, hu₁⟩ := hπ₁.2 (prodSubshiftHomeomorph X₁ X₂ y).1
      obtain ⟨u₂, hu₂⟩ := hπ₂.2 (prodSubshiftHomeomorph X₁ X₂ y).2
      let w : prodSubshift Z (fullShift (C₁ × C₂) (Zd 1)) :=
        ⟨fun p ↦ (((u₁.1 p).1, (u₂.1 p).1), ((u₁.1 p).2, (u₂.1 p).2)),
          ⟨u₁.2.1, u₂.2.1⟩, trivial⟩
      have hw₁ : fstMap w = u₁ := Subtype.ext rfl
      have hw₂ : sndMap w = u₂ := Subtype.ext rfl
      exact ⟨w, by simp [π, hw₁, hw₂, hu₁, hu₂]⟩
  | @factor _ _ _ _ _ _ _ _ _ _ g _ hg ih =>
    rcases ih with ⟨B, C, tB, dB, fB, nB, tC, dC, fC, nC, Z, π₁, hZ, hπ₁⟩
    let _ := tB; let _ := dB; let _ := fB; let _ := nB
    let _ := tC; let _ := dC; let _ := fC; let _ := nC
    exact ⟨B, C, tB, dB, fB, nB, tC, dC, fC, nC, Z, g ∘ π₁, hZ, hg.comp hπ₁⟩

private theorem not_countable_univ_nat_bool : ¬ (univ : Set (ℕ → Bool)).Countable := by
  intro hcnt
  obtain ⟨g, hg⟩ := (Set.countable_iff_exists_surjective univ_nonempty).mp hcnt
  obtain ⟨k, hk⟩ := hg ⟨fun n ↦ !(g n).1 n, trivial⟩
  have hkk := congrFun (congrArg Subtype.val hk) k
  cases hgk : (g k).1 k <;> simp [hgk] at hkk

/-- `palMarkerSubshift` does not belong to `L^0_1`. -/
theorem not_inL0_palMarkerSubshift : ¬ InL0 1 palMarkerSubshift := by
  intro h0
  obtain ⟨B, C, tB, dB, fB, nB, tC, dC, fC, nC, Z, π, hZ_cnt, hfac⟩ := inL0_zd1_normal_form h0
  let _ := tB; let _ := dB; let _ := fB; let _ := nB
  let _ := tC; let _ := dC; let _ := fC; let _ := nC
  let X₀ : Set (Zd 1 → Fin 3) := {x ∈ (palMarkerSubshift : Set (Zd 1 → Fin 3)) | x 0 = 2}
  have hX₀_uncount : ¬ X₀.Countable := by
    let emb : (ℕ → Bool) → (Zd 1 → Fin 3) := fun s ↦ palGenSome 0 fun m ↦ s (m - 1)
    have hemb_inj : Function.Injective emb := fun s₁ s₂ hs ↦ funext fun n ↦ by
      have hn := congrFun hs (vec1 ((n : ℤ) + 1))
      have hne : ((n : ℤ) + 1) ≠ 0 := by omega
      have habs : (((n : ℤ) + 1) - 0).natAbs - 1 = n := by omega
      simp only [emb, palGenSome, vec1_apply, hne, ↓reduceIte, habs] at hn
      cases hs₁ : s₁ n <;> cases hs₂ : s₂ n <;> simp [hs₁, hs₂] at hn ⊢
    exact fun hcnt ↦ not_countable_univ_nat_bool <| (hcnt.preimage hemb_inj).mono
      (fun s _ ↦ (⟨palGenSome_mem 0 _, by simp [emb, palGenSome]⟩ : emb s ∈ X₀))
  let mkProd : Z → (Zd 1 → C) → prodSubshift Z (fullShift C (Zd 1)) :=
    fun z y ↦ ⟨fun p ↦ (z.1 p, y p), z.2, trivial⟩
  let fiberImg : Z → Set (Zd 1 → Fin 3) :=
    fun z ↦ {x ∈ X₀ | ∃ y : Zd 1 → C, (π (mkProd z y)).1 = x}
  have hX₀_sub : X₀ ⊆ ⋃ z : Z, fiberImg z := fun x hx ↦ by
    obtain ⟨w, hw⟩ := hfac.2 ⟨x, hx.1⟩
    refine mem_iUnion.mpr ⟨⟨fun p ↦ (w.1 p).1, w.2.1⟩, hx, fun p ↦ (w.1 p).2, ?_⟩
    have hw_eq : mkProd ⟨fun p ↦ (w.1 p).1, w.2.1⟩ (fun p ↦ (w.1 p).2) = w :=
      Subtype.ext <| funext fun _ ↦ Prod.eta _
    rw [hw_eq, hw]
  have : Countable Z := hZ_cnt.to_subtype
  have hex_inf : ∃ z₀ : Z, (fiberImg z₀).Infinite := by
    by_contra hall; push Not at hall
    exact hX₀_uncount ((Set.countable_iUnion fun z ↦ (hall z).countable).mono hX₀_sub)
  obtain ⟨z₀, hz₀_inf⟩ := hex_inf
  obtain ⟨U, loc, hloc⟩ :=
    (Subshift.isMorphism_iff_exists_slidingBlockCode
      (prodSubshift Z (fullShift C (Zd 1))) palMarkerSubshift π).mp hfac.1
  let R : ℕ := U.sup fun u ↦ (u 0).natAbs
  have hU_le : ∀ u ∈ U, -(R : ℤ) ≤ u 0 ∧ u 0 ≤ (R : ℤ) := fun u hu ↦ by
    have := Finset.le_sup (f := fun v : Zd 1 ↦ (v 0).natAbs) hu; omega
  have : Infinite (fiberImg z₀) := hz₀_inf.to_subtype
  obtain ⟨a₁, a₂, ha_ne, htag_eq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun (a : fiberImg z₀) (q : (cubeQ 1 (2 * R) : Set (Zd 1))) ↦ a.1 q.1)
  obtain ⟨x₁_X₀, y₁, hy₁⟩ := a₁.2; obtain ⟨x₂_X₀, y₂, hy₂⟩ := a₂.2
  have hex_diff : ∃ m : ℤ, a₁.1 (vec1 m) ≠ a₂.1 (vec1 m) := by
    by_contra hall; push Not at hall
    exact ha_ne (Subtype.ext (funext fun p ↦ by rw [← eta_vec1 p]; exact hall (p 0)))
  obtain ⟨m, hm⟩ := hex_diff
  let k : ℤ := (m.natAbs : ℤ)
  have hpal_abs : ∀ x : Zd 1 → Fin 3, x ∈ X₀ → x (vec1 k) = x (vec1 m) := fun x hx ↦ by
    rcases Int.natAbs_eq m with hm_eq | hm_eq
    · exact congrArg (x ∘ vec1) hm_eq.symm
    · have hmk : m = 0 - k := by omega
      have h0k : 0 + k = k := by omega
      rw [hmk, hx.1.2 0 k hx.2, h0k]
  have hk_diff : a₁.1 (vec1 k) ≠ a₂.1 (vec1 k) := by
    rw [hpal_abs _ x₁_X₀, hpal_abs _ x₂_X₀]; exact hm
  have hk_gt : (2 * R : ℤ) < k := by
    by_contra hle
    have hkQ : vec1 k ∈ (cubeQ 1 (2 * R) : Set (Zd 1)) := by
      rw [Finset.mem_coe, mem_cubeQ_iff]; intro _; rw [vec1_apply]
      have : 0 ≤ k := Int.natCast_nonneg _
      change -(2 * R : ℕ) ≤ k ∧ k ≤ (2 * R : ℕ); omega
    exact hk_diff (congrFun htag_eq ⟨vec1 k, hkQ⟩)
  let yStar : Zd 1 → C := fun p ↦ if p 0 ≤ (R : ℤ) then y₁ p else y₂ p
  let xStar : Zd 1 → Fin 3 := (π (mkProd z₀ yStar)).1
  have hagree : ∀ (z : ℤ) (y : Zd 1 → C),
      (∀ u ∈ U, yStar (vec1 z + u) = y (vec1 z + u)) →
      xStar (vec1 z) = (π (mkProd z₀ y)).1 (vec1 z) := fun z y hy ↦ by
    change (π (mkProd z₀ yStar)).1 (vec1 z) = (π (mkProd z₀ y)).1 (vec1 z)
    rw [hloc (mkProd z₀ yStar), hloc (mkProd z₀ y)]
    exact slidingBlockCode_apply_congr loc fun u hu ↦ Prod.ext rfl (hy u hu)
  have hxStar_0 : xStar (vec1 0) = 2 := by
    rw [hagree 0 y₁ fun u hu ↦
      ite_eq_left (by change 0 + u 0 ≤ (R : ℤ); have := (hU_le u hu).2; omega), hy₁]
    exact x₁_X₀.2
  have hxStar_negk : xStar (vec1 (-k)) = a₁.1 (vec1 k) := by
    have hsym₁ : a₁.1 (vec1 (-k)) = a₁.1 (vec1 k) := by simpa using x₁_X₀.1.2 0 k x₁_X₀.2
    rw [hagree (-k) y₁ fun u hu ↦ ite_eq_left
      (by change -k + u 0 ≤ (R : ℤ); have := (hU_le u hu).2; omega), hy₁, hsym₁]
  have hxStar_posk : xStar (vec1 k) = a₂.1 (vec1 k) := by
    rw [hagree k y₂ fun u hu ↦ ite_eq_right
      (by change ¬ k + u 0 ≤ (R : ℤ); have := (hU_le u hu).1; omega), hy₂]
  have hsymStar : xStar (vec1 (-k)) = xStar (vec1 k) := by
    simpa using (π (mkProd z₀ yStar)).2.2 0 k hxStar_0
  exact hk_diff (hxStar_negk ▸ hxStar_posk ▸ hsymStar)

/-- Strict separation of `L^0` and `L^1`: there exists a one-dimensional subshift over `Fin 3`
belonging to `L^1` that does not belong to `L^0`. -/
theorem exists_subshift_inL1_not_inL0 :
    ∃ X : Subshift (Fin 3) (Zd 1), InL1 (X : Set (Zd 1 → Fin 3)) ∧ ¬ InL0 1 X :=
  ⟨palMarkerSubshift, palMarkerSubshift_inL1, not_inL0_palMarkerSubshift⟩

/-- Strict inclusion `L^0 ⊊ L^1`: every `ℤ^d`-subshift in `L^0` belongs to `L^1`, and there exists
a `ℤ^1`-subshift in `L^1` outside `L^0`. -/
theorem inL0_ssubset_inL1 :
    (∀ {d : ℕ} {α : Type} [TopologicalSpace α] [DiscreteTopology α] [Fintype α]
      (X : Subshift α (Zd d)), InL0 d X → InL1 (X : Set (Zd d → α))) ∧
      (∃ X : Subshift (Fin 3) (Zd 1), InL1 (X : Set (Zd 1 → Fin 3)) ∧ ¬ InL0 1 X) :=
  ⟨fun _ hX ↦ hX.inL1, exists_subshift_inL1_not_inL0⟩

end Papers.arxiv_2411_08939
