module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, Antonio Ledda,
   Jan Paseka, Gandolfo Vergottini, "Tense logics based on posets", arXiv:2406.20034,
   https://arxiv.org/abs/2406.20034. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Antichain
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Minimal

import Mathlib.Data.Fintype.Order
import Mathlib.Order.Bounds.OrderIso

/-!
# Order-Theoretic Preliminaries for Poset Tense Logics

This module formalizes Section 2 of *Tense logics based on posets*
(`arXiv:2406.20034`):

- MUB-complete, MLB-complete, and MLUB-complete partially ordered sets (Definition 2.2), their
  chain-condition, finiteness, complete-lattice, and order-dual properties, and their stability
  under arbitrary Cartesian products.
- Polarity identities
  `upperBounds {x | Maximal (· ∈ lowerBounds M) x} = upperBounds (lowerBounds M)` and
  `lowerBounds {x | Minimal (· ∈ upperBounds M) x} = lowerBounds (upperBounds M)` for nonempty
  subsets of MLUB-complete posets.
- Nonempty subsets `NonemptySet α`, pointwise lifting `piLift` ($\mathcal{P}_+ f^T$), the six
  subset comparison relations `relAll` ($\le$), `relHoare` ($\le_1$), `relSmyth` ($\le_2$),
  `relEx` ($\sqsubseteq$), `equivHoare` ($\approx_1$), and `equivSmyth` ($\approx_2$), their
  polarity/antichain properties, and their
  consequences on minimal upper bounds and maximal lower bounds.
- Antitone involutions and complementations on bounded posets.

## Main declarations

- `IsMUBComplete`, `IsMLBComplete`, `IsMLUBComplete`: minimal-upper-bound and maximal-lower-bound
  completeness predicates on partially ordered sets.
- `IsMLBComplete.of_wellFoundedGT`, `IsMUBComplete.of_wellFoundedLT`, `IsMLUBComplete.of_finite`,
  `IsMLUBComplete.of_completeLattice`, `IsMLUBComplete.dual`, `IsMLUBComplete.pi`:
  structural instances and closure properties.
- `IsMLUBComplete.upperBounds_maximals_lowerBounds`,
  `IsMLUBComplete.lowerBounds_minimals_upperBounds`: polarity-extremum identities.
- `IsMLUBComplete.minimals_upperBounds_pi`, `IsMLUBComplete.maximals_lowerBounds_pi`:
  product formulas for minimal upper bounds and maximal lower bounds.
- `NonemptySet`, `NonemptySet.singleton`, `NonemptySet.map`, `NonemptySet.piLift`.
- `relAll`, `relHoare`, `relSmyth`, `relEx`, `equivHoare`, `equivSmyth`: the six subset
  preorders/equivalences and their pointwise function-space extensions `funRelAll`, `funRelHoare`,
  `funRelSmyth`, `funRelEx`, `funEquivHoare`, `funEquivSmyth`.
- `subset_relHoare_relSmyth`, `relHoare_upperBounds`, `relSmyth_lowerBounds`,
  `IsAntichain.eq_of_equivHoare`, `IsAntichain.eq_of_equivSmyth`.
- `IsMLUBComplete.relHoare_minimals_upperBounds`,
  `IsMLUBComplete.relHoare_of_lowerBounds_upperBounds_subset`,
  `IsMLUBComplete.relSmyth_maximals_lowerBounds`,
  `IsMLUBComplete.relSmyth_of_upperBounds_lowerBounds_subset`.
- `AntitoneInvolution`, `PosetComplementation`.

## Source correspondence

- `main.tex`:
  - Definition 2.1 (ACC/DCC): `WellFoundedGT`, `WellFoundedLT`.
  - Definition 2.2: `IsMUBComplete`, `IsMLBComplete`, `IsMLUBComplete`.
  - Lemma `\label{minmaxtMLUB}`: `IsMLUBComplete.upperBounds_maximals_lowerBounds`,
    `IsMLUBComplete.lowerBounds_minimals_upperBounds`.
  - Lemma `\label{productMLUB}`: `IsMLUBComplete.pi`, `IsMLUBComplete.minimals_upperBounds_pi`,
    `IsMLUBComplete.maximals_lowerBounds_pi`.
  - Definition `\label{dfn:rlzord}`: `relAll`, `relHoare`, `relSmyth`, `relEx`, `equivHoare`,
    `equivSmyth`.
  - Lemma `\label{usefulprop}`: `subset_relHoare_relSmyth`, `relHoare_upperBounds`,
    `relSmyth_lowerBounds`, `IsAntichain.eq_of_equivHoare`, `IsAntichain.eq_of_equivSmyth`.
  - Corollary `\label{minmaxcor}`: `IsMLUBComplete.relHoare_minimals_upperBounds`,
    `IsMLUBComplete.relHoare_of_lowerBounds_upperBounds_subset`,
    `IsMLUBComplete.relSmyth_maximals_lowerBounds`,
    `IsMLUBComplete.relSmyth_of_upperBounds_lowerBounds_subset`.

## Formalization Notes

None.
-/

@[expose] public section

open Set OrderDual

namespace Papers.arxiv_2406_20034

/-! ### Minimal Upper Bound and Maximal Lower Bound Completeness -/

section MLUB

variable (α : Type*) [PartialOrder α]

/-- A partially ordered set `α` is *MUB-complete* if below every upper bound of any nonempty
subset `M : Set α` there lies a minimal upper bound of `M`. -/
def IsMUBComplete : Prop :=
  ∀ (M : Set α), M.Nonempty → ∀ x ∈ upperBounds M,
    ∃ y ∈ {z | Minimal (· ∈ upperBounds M) z}, y ≤ x

/-- A partially ordered set `α` is *MLB-complete* if above every lower bound of any nonempty
subset `M : Set α` there lies a maximal lower bound of `M`. -/
def IsMLBComplete : Prop :=
  ∀ (M : Set α), M.Nonempty → ∀ x ∈ lowerBounds M,
    ∃ y ∈ {z | Maximal (· ∈ lowerBounds M) z}, x ≤ y

/-- A partially ordered set `α` is *MLUB-complete* if it is both MUB-complete and
MLB-complete. -/
def IsMLUBComplete : Prop :=
  IsMUBComplete α ∧ IsMLBComplete α

variable {α}

/-- Definitional unfolding of `IsMUBComplete`. -/
lemma isMUBComplete_def :
    IsMUBComplete α = ∀ (M : Set α), M.Nonempty → ∀ x ∈ upperBounds M,
      ∃ y ∈ {z | Minimal (· ∈ upperBounds M) z}, y ≤ x := rfl

/-- Characterization of `IsMUBComplete α`. -/
@[simp, grind =]
lemma isMUBComplete_iff :
    IsMUBComplete α ↔ ∀ (M : Set α), M.Nonempty → ∀ x ∈ upperBounds M,
      ∃ y ∈ {z | Minimal (· ∈ upperBounds M) z}, y ≤ x := Iff.rfl

/-- Definitional unfolding of `IsMLBComplete`. -/
lemma isMLBComplete_def :
    IsMLBComplete α = ∀ (M : Set α), M.Nonempty → ∀ x ∈ lowerBounds M,
      ∃ y ∈ {z | Maximal (· ∈ lowerBounds M) z}, x ≤ y := rfl

/-- Characterization of `IsMLBComplete α`. -/
@[simp, grind =]
lemma isMLBComplete_iff :
    IsMLBComplete α ↔ ∀ (M : Set α), M.Nonempty → ∀ x ∈ lowerBounds M,
      ∃ y ∈ {z | Maximal (· ∈ lowerBounds M) z}, x ≤ y := Iff.rfl

/-- Definitional unfolding of `IsMLUBComplete`. -/
lemma isMLUBComplete_def :
    IsMLUBComplete α = (IsMUBComplete α ∧ IsMLBComplete α) := rfl

/-- Characterization of `IsMLUBComplete α`. -/
@[simp, grind =]
lemma isMLUBComplete_iff :
    IsMLUBComplete α ↔ IsMUBComplete α ∧ IsMLBComplete α := Iff.rfl

/-- Every poset satisfying the ascending chain condition (`WellFoundedGT α`) is MLB-complete. -/
theorem IsMLBComplete.of_wellFoundedGT [WellFoundedGT α] : IsMLBComplete α := by
  intro M _ x hx
  obtain ⟨y, hxy, hy⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ lowerBounds M) x hx
  exact ⟨y, hy, hxy⟩

/-- Every poset satisfying the descending chain condition (`WellFoundedLT α`) is MUB-complete. -/
theorem IsMUBComplete.of_wellFoundedLT [WellFoundedLT α] : IsMUBComplete α := by
  intro M _ x hx
  obtain ⟨y, hyx, hy⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ upperBounds M) x hx
  exact ⟨y, hy, hyx⟩

/-- Every poset satisfying both ACC and DCC is MLUB-complete. -/
theorem IsMLUBComplete.of_wellFoundedGT_wellFoundedLT [WellFoundedGT α] [WellFoundedLT α] :
    IsMLUBComplete α :=
  ⟨IsMUBComplete.of_wellFoundedLT, IsMLBComplete.of_wellFoundedGT⟩

/-- Every finite partially ordered set is MLUB-complete. -/
theorem IsMLUBComplete.of_finite [Finite α] : IsMLUBComplete α :=
  IsMLUBComplete.of_wellFoundedGT_wellFoundedLT

/-- Every complete lattice is MLUB-complete. -/
theorem IsMLUBComplete.of_completeLattice {L : Type*} [CompleteLattice L] : IsMLUBComplete L := by
  refine ⟨fun M _ x hx ↦ ?_, fun M _ x hx ↦ ?_⟩
  · refine ⟨sSup M, ⟨isLUB_sSup M |>.1, fun y hy _ ↦ sSup_le hy⟩, sSup_le hx⟩
  · refine ⟨sInf M, ⟨isGLB_sInf M |>.1, fun y hy _ ↦ le_sInf hy⟩, le_sInf hx⟩

/-- Order duality swaps MUB-completeness and MLB-completeness. -/
theorem IsMUBComplete.dual (h : IsMUBComplete α) : IsMLBComplete αᵒᵈ := by
  intro M hM x hx
  obtain ⟨y, hy, hyx⟩ := h (ofDual ⁻¹' M) hM (ofDual x) hx
  exact ⟨toDual y, hy, hyx⟩

/-- Order duality swaps MLB-completeness and MUB-completeness. -/
theorem IsMLBComplete.dual (h : IsMLBComplete α) : IsMUBComplete αᵒᵈ := by
  intro M hM x hx
  obtain ⟨y, hy, hxy⟩ := h (ofDual ⁻¹' M) hM (ofDual x) hx
  exact ⟨toDual y, hy, hxy⟩

/-- The order dual of an MLUB-complete poset is MLUB-complete. -/
theorem IsMLUBComplete.dual (h : IsMLUBComplete α) : IsMLUBComplete αᵒᵈ :=
  ⟨h.2.dual, h.1.dual⟩

private lemma isMLUBComplete_of_orderIso {γ δ : Type*} [PartialOrder γ] [PartialOrder δ]
    (f : γ ≃o δ) (h : IsMLUBComplete γ) : IsMLUBComplete δ := by
  refine ⟨fun M hM x hx ↦ ?_, fun M hM x hx ↦ ?_⟩
  · have hx' : f.symm x ∈ upperBounds (f.symm '' M) := by
      rintro _ ⟨m, hm, rfl⟩; exact f.symm.monotone (hx hm)
    obtain ⟨y, hy, hyx⟩ := h.1 (f.symm '' M) (hM.image _) (f.symm x) hx'
    refine ⟨f y, ⟨?_, fun z hz hzy ↦ ?_⟩, ?_⟩
    · intro m hm
      have h1 : f.symm m ≤ y := hy.1 (mem_image_of_mem _ hm)
      simpa using f.monotone h1
    · have hz' : f.symm z ∈ upperBounds (f.symm '' M) := by
        rintro _ ⟨m, hm, rfl⟩; exact f.symm.monotone (hz hm)
      have hle : y ≤ f.symm z := hy.2 hz' (by simpa using f.symm.monotone hzy)
      simpa using f.monotone hle
    · simpa using f.monotone hyx
  · have hx' : f.symm x ∈ lowerBounds (f.symm '' M) := by
      rintro _ ⟨m, hm, rfl⟩; exact f.symm.monotone (hx hm)
    obtain ⟨y, hy, hxy⟩ := h.2 (f.symm '' M) (hM.image _) (f.symm x) hx'
    refine ⟨f y, ⟨?_, fun z hz hyz ↦ ?_⟩, ?_⟩
    · intro m hm
      have h1 : y ≤ f.symm m := hy.1 (mem_image_of_mem _ hm)
      simpa using f.monotone h1
    · have hz' : f.symm z ∈ lowerBounds (f.symm '' M) := by
        rintro _ ⟨m, hm, rfl⟩; exact f.symm.monotone (hz hm)
      have hle : f.symm z ≤ y := hy.2 hz' (by simpa using f.symm.monotone hyz)
      simpa using f.monotone hle
    · simpa using f.monotone hxy

/-- Order-isomorphic posets have equivalent MLUB-completeness. -/
theorem OrderIso.isMLUBComplete_iff {β : Type*} [PartialOrder β] (e : α ≃o β) :
    IsMLUBComplete α ↔ IsMLUBComplete β :=
  ⟨isMLUBComplete_of_orderIso e, isMLUBComplete_of_orderIso e.symm⟩

/-- Lemma `\label{minmaxtMLUB}` (i): in an MLUB-complete poset, the upper bounds of the maximal
lower bounds of a nonempty set `M` coincide with `upperBounds (lowerBounds M)`. -/
theorem IsMLUBComplete.upperBounds_maximals_lowerBounds (hA : IsMLUBComplete α)
    {M : Set α} (hM : M.Nonempty) :
    upperBounds {y | Maximal (· ∈ lowerBounds M) y} = upperBounds (lowerBounds M) := by
  refine Set.Subset.antisymm (fun x hx z hz ↦ ?_)
    (upperBounds_mono_set (setOfPred_maximal_subset _))
  obtain ⟨y₀, hy₀, hzy₀⟩ := hA.2 M hM z hz
  exact hzy₀.trans (hx hy₀)

/-- Lemma `\label{minmaxtMLUB}` (ii): in an MLUB-complete poset, the lower bounds of the minimal
upper bounds of a nonempty set `M` coincide with `lowerBounds (upperBounds M)`. -/
theorem IsMLUBComplete.lowerBounds_minimals_upperBounds (hA : IsMLUBComplete α)
    {M : Set α} (hM : M.Nonempty) :
    lowerBounds {y | Minimal (· ∈ upperBounds M) y} = lowerBounds (upperBounds M) := by
  refine Set.Subset.antisymm (fun x hx z hz ↦ ?_)
    (lowerBounds_mono_set (setOfPred_minimal_subset _))
  obtain ⟨y₀, hy₀, hy₀z⟩ := hA.1 M hM z hz
  exact (hx hy₀).trans hy₀z

/-- Helper: in a product of posets, `q` is a minimal upper bound of `M` if and only if each
coordinate `q i` is a minimal upper bound of `{m i | m ∈ M}`. -/
lemma minimal_upperBounds_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (M : Set (∀ i, A i)) (q : ∀ i, A i) :
    Minimal (· ∈ upperBounds M) q ↔
      ∀ i, Minimal (· ∈ upperBounds ((fun m : ∀ i, A i ↦ m i) '' M)) (q i) := by
  classical
  refine ⟨fun hq i ↦ ⟨?_, fun y hy hyq ↦ ?_⟩, fun hq ↦ ⟨fun m hm i ↦ (hq i).1 ⟨m, hm, rfl⟩, ?_⟩⟩
  · rintro _ ⟨m, hm, rfl⟩; exact hq.1 hm i
  · let q' : ∀ j, A j := Function.update q i y
    have hq'_ub : q' ∈ upperBounds M := by
      intro m hm j
      by_cases hji : j = i
      · subst hji; simpa [q'] using hy ⟨m, hm, rfl⟩
      · simp only [q', Function.update_of_ne hji]; exact hq.1 hm j
    have hq'_le : q' ≤ q := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [q'] using hyq
      · simp [q', hji]
    have hle := hq.2 hq'_ub hq'_le i
    simpa [q'] using hle
  · intro r hr hrq i
    exact (hq i).2 (by rintro _ ⟨m, hm, rfl⟩; exact hr hm i) (hrq i)

/-- Dual helper: in a product of posets, `q` is a maximal lower bound of `M` if and only if each
coordinate `q i` is a maximal lower bound of `{m i | m ∈ M}`. -/
lemma maximal_lowerBounds_pi_iff {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (M : Set (∀ i, A i)) (q : ∀ i, A i) :
    Maximal (· ∈ lowerBounds M) q ↔
      ∀ i, Maximal (· ∈ lowerBounds ((fun m : ∀ i, A i ↦ m i) '' M)) (q i) := by
  classical
  refine ⟨fun hq i ↦ ⟨?_, fun y hy hqy ↦ ?_⟩, fun hq ↦ ⟨fun m hm i ↦ (hq i).1 ⟨m, hm, rfl⟩, ?_⟩⟩
  · rintro _ ⟨m, hm, rfl⟩; exact hq.1 hm i
  · let q' : ∀ j, A j := Function.update q i y
    have hq'_lb : q' ∈ lowerBounds M := by
      intro m hm j
      by_cases hji : j = i
      · subst hji; simpa [q'] using hy ⟨m, hm, rfl⟩
      · simp only [q', Function.update_of_ne hji]; exact hq.1 hm j
    have hq_le : q ≤ q' := by
      intro j
      by_cases hji : j = i
      · subst hji; simpa [q'] using hqy
      · simp [q', hji]
    have hle := hq.2 hq'_lb hq_le i
    simpa [q'] using hle
  · intro r hr hqr i
    exact (hq i).2 (by rintro _ ⟨m, hm, rfl⟩; exact hr hm i) (hqr i)

/-- Lemma `\label{productMLUB}` (first part): the Cartesian product of a family of MLUB-complete
posets is MLUB-complete. -/
theorem IsMLUBComplete.pi {ι : Type*} {A : ι → Type*} [∀ i, PartialOrder (A i)]
    (hA : ∀ i, IsMLUBComplete (A i)) : IsMLUBComplete (∀ i, A i) := by
  refine ⟨fun M hM x hx ↦ ?_, fun M hM x hx ↦ ?_⟩
  · have hcoord : ∀ i, ∃ qᵢ ∈ {z | Minimal (· ∈ upperBounds ((fun m : ∀ i, A i ↦ m i) '' M)) z},
        qᵢ ≤ x i := fun i ↦
      (hA i).1 _ (hM.image _) (x i) (by rintro _ ⟨m, hm, rfl⟩; exact hx hm i)
    choose q hq hqx using hcoord
    exact ⟨q, (minimal_upperBounds_pi_iff M q).mpr hq, hqx⟩
  · have hcoord : ∀ i, ∃ qᵢ ∈ {z | Maximal (· ∈ lowerBounds ((fun m : ∀ i, A i ↦ m i) '' M)) z},
        x i ≤ qᵢ := fun i ↦
      (hA i).2 _ (hM.image _) (x i) (by rintro _ ⟨m, hm, rfl⟩; exact hx hm i)
    choose q hq hxq using hcoord
    exact ⟨q, (maximal_lowerBounds_pi_iff M q).mpr hq, hxq⟩

/-- Lemma `\label{productMLUB}` (i): minimal upper bounds of a subset `M` in a product of posets
decompose as the Cartesian product of coordinatewise minimal upper bounds. -/
theorem IsMLUBComplete.minimals_upperBounds_pi {ι : Type*} {A : ι → Type*}
    [∀ i, PartialOrder (A i)] (M : Set (∀ i, A i)) :
    {q | Minimal (· ∈ upperBounds M) q} =
      Set.univ.pi fun i ↦ {z | Minimal (· ∈ upperBounds ((fun m : ∀ i, A i ↦ m i) '' M)) z} := by
  ext q
  simp [minimal_upperBounds_pi_iff]

/-- Lemma `\label{productMLUB}` (ii): maximal lower bounds of a subset `M` in a product of posets
decompose as the Cartesian product of coordinatewise maximal lower bounds. -/
theorem IsMLUBComplete.maximals_lowerBounds_pi {ι : Type*} {A : ι → Type*}
    [∀ i, PartialOrder (A i)] (M : Set (∀ i, A i)) :
    {q | Maximal (· ∈ lowerBounds M) q} =
      Set.univ.pi fun i ↦ {z | Maximal (· ∈ lowerBounds ((fun m : ∀ i, A i ↦ m i) '' M)) z} := by
  ext q
  simp [maximal_lowerBounds_pi_iff]

end MLUB

/-! ### Nonempty Subsets (`\mathcal{P}_+`) and Lifting -/

/-- The type of nonempty subsets $\mathcal{P}_+(\alpha)$ of a type `α`. -/
@[ext]
structure NonemptySet (α : Type*) where
  /-- Underlying subset of `α`. -/
  carrier : Set α
  /-- Witness that the subset is nonempty. -/
  nonempty' : carrier.Nonempty

namespace NonemptySet

variable {α : Type*}

instance : SetLike (NonemptySet α) α where
  coe := NonemptySet.carrier
  coe_injective _ _ h := NonemptySet.ext h

/-- The underlying set of a `NonemptySet` is nonempty. -/
lemma nonempty (B : NonemptySet α) : (B : Set α).Nonempty := B.nonempty'

/-- Singleton nonempty subset `{a}`. -/
def singleton (a : α) : NonemptySet α :=
  ⟨{a}, Set.singleton_nonempty a⟩

/-- Definitional unfolding of `NonemptySet.singleton`. -/
lemma singleton_def (a : α) : (singleton a : Set α) = {a} := rfl

/-- Membership in `NonemptySet.singleton`. -/
@[simp, grind =]
lemma mem_singleton_iff {a x : α} : x ∈ singleton a ↔ x = a := Iff.rfl

/-- Coercion of `NonemptySet.singleton` to `Set α`. -/
@[simp, grind =]
lemma coe_singleton (a : α) : (singleton a : Set α) = {a} := rfl

/-- Image of a `NonemptySet` under a function `f : α → β`. -/
def map {β : Type*} (f : α → β) (B : NonemptySet α) : NonemptySet β :=
  ⟨f '' (B : Set α), B.nonempty.image f⟩

/-- Coercion of `NonemptySet.map` to `Set β`. -/
@[simp, grind =]
lemma coe_map {β : Type*} (f : α → β) (B : NonemptySet α) :
    (B.map f : Set β) = f '' (B : Set α) := rfl

/-- The lifted map $\mathcal{P}_+ f^T : \mathcal{P}_+(A^T) \to \mathcal{P}_+((A')^T)$ sending
$B$ to $\{(f(b(t)))_{t \in T} \mid b \in B\}$. -/
def piLift {β T : Type*} (f : α → β) (B : NonemptySet (T → α)) : NonemptySet (T → β) :=
  B.map fun b t ↦ f (b t)

/-- Coercion of `NonemptySet.piLift` to `Set (T → β)`. -/
@[simp, grind =]
lemma coe_piLift {β T : Type*} (f : α → β) (B : NonemptySet (T → α)) :
    (piLift f B : Set (T → β)) = (fun b t ↦ f (b t)) '' (B : Set (T → α)) := rfl

/-- In a bounded poset, `lowerBounds S` is nonempty for every subset `S`. -/
def lowerBoundsNonempty [Preorder α] [OrderBot α] (S : Set α) : NonemptySet α :=
  ⟨lowerBounds S, ⟨⊥, fun _ _ ↦ bot_le⟩⟩

/-- In a bounded poset, `upperBounds S` is nonempty for every subset `S`. -/
def upperBoundsNonempty [Preorder α] [OrderTop α] (S : Set α) : NonemptySet α :=
  ⟨upperBounds S, ⟨⊤, fun _ _ ↦ le_top⟩⟩

/-- In a bounded MLUB-complete poset, the minimal upper bounds of any subset `S` form a
`NonemptySet`. -/
noncomputable def minimalsUpperBounds [PartialOrder α] [BoundedOrder α]
    (hA : IsMLUBComplete α) (S : Set α) : NonemptySet α :=
  ⟨{y | Minimal (· ∈ upperBounds S) y}, by
    by_cases hS : S.Nonempty
    · obtain ⟨y, hy, _⟩ := hA.1 S hS ⊤ (fun _ _ ↦ le_top)
      exact ⟨y, hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨⊥, ?_⟩
      rw [upperBounds_empty]
      exact ⟨Set.mem_univ ⊥, fun _ _ _ ↦ bot_le⟩⟩

/-- Coercion of `minimalsUpperBounds` to `Set α`. -/
@[simp, grind =]
lemma coe_minimalsUpperBounds [PartialOrder α] [BoundedOrder α]
    (hA : IsMLUBComplete α) (S : Set α) :
    (minimalsUpperBounds hA S : Set α) = {y | Minimal (· ∈ upperBounds S) y} := rfl

/-- In a bounded MLUB-complete poset, the maximal lower bounds of any subset `S` form a
`NonemptySet`. -/
noncomputable def maximalsLowerBounds [PartialOrder α] [BoundedOrder α]
    (hA : IsMLUBComplete α) (S : Set α) : NonemptySet α :=
  ⟨{y | Maximal (· ∈ lowerBounds S) y}, by
    by_cases hS : S.Nonempty
    · obtain ⟨y, hy, _⟩ := hA.2 S hS ⊥ (fun _ _ ↦ bot_le)
      exact ⟨y, hy⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      subst hS
      refine ⟨⊤, ?_⟩
      rw [lowerBounds_empty]
      exact ⟨Set.mem_univ ⊤, fun _ _ _ ↦ le_top⟩⟩

/-- Coercion of `maximalsLowerBounds` to `Set α`. -/
@[simp, grind =]
lemma coe_maximalsLowerBounds [PartialOrder α] [BoundedOrder α]
    (hA : IsMLUBComplete α) (S : Set α) :
    (maximalsLowerBounds hA S : Set α) = {y | Maximal (· ∈ lowerBounds S) y} := rfl

end NonemptySet

/-! ### Subset Preorders and Equivalences -/

section SubsetOrders

variable {α : Type*} [Preorder α]

/-- Universal subset order $X \le Y$: every element of `X` is below every element of `Y`. -/
def relAll (X Y : Set α) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, x ≤ y

/-- Hoare (lower) subset preorder $X \le_1 Y$: every element of `X` is below some element
of `Y`. -/
def relHoare (X Y : Set α) : Prop :=
  ∀ x ∈ X, ∃ y ∈ Y, x ≤ y

/-- Smyth (upper) subset preorder $X \le_2 Y$: every element of `Y` is above some element
of `X`. -/
def relSmyth (X Y : Set α) : Prop :=
  ∀ y ∈ Y, ∃ x ∈ X, x ≤ y

/-- Existential subset relation $X \sqsubseteq Y$: some element of `X` is below some element
of `Y`. -/
def relEx (X Y : Set α) : Prop :=
  ∃ x ∈ X, ∃ y ∈ Y, x ≤ y

/-- Hoare subset equivalence $X \approx_1 Y$: $X \le_1 Y$ and $Y \le_1 X$. -/
def equivHoare (X Y : Set α) : Prop :=
  relHoare X Y ∧ relHoare Y X

/-- Smyth subset equivalence $X \approx_2 Y$: $X \le_2 Y$ and $Y \le_2 X$. -/
def equivSmyth (X Y : Set α) : Prop :=
  relSmyth X Y ∧ relSmyth Y X

/-- Characterization of `relAll`. -/
@[simp, grind =]
lemma relAll_iff {X Y : Set α} : relAll X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, x ≤ y := Iff.rfl

/-- Characterization of `relHoare`. -/
@[simp, grind =]
lemma relHoare_iff {X Y : Set α} : relHoare X Y ↔ ∀ x ∈ X, ∃ y ∈ Y, x ≤ y := Iff.rfl

/-- Characterization of `relSmyth`. -/
@[simp, grind =]
lemma relSmyth_iff {X Y : Set α} : relSmyth X Y ↔ ∀ y ∈ Y, ∃ x ∈ X, x ≤ y := Iff.rfl

/-- Characterization of `relEx`. -/
@[simp, grind =]
lemma relEx_iff {X Y : Set α} : relEx X Y ↔ ∃ x ∈ X, ∃ y ∈ Y, x ≤ y := Iff.rfl

/-- Characterization of `equivHoare`. -/
@[simp, grind =]
lemma equivHoare_iff {X Y : Set α} : equivHoare X Y ↔ relHoare X Y ∧ relHoare Y X := Iff.rfl

/-- Characterization of `equivSmyth`. -/
@[simp, grind =]
lemma equivSmyth_iff {X Y : Set α} : equivSmyth X Y ↔ relSmyth X Y ∧ relSmyth Y X := Iff.rfl

/-- Reflexivity of `relHoare`. -/
lemma relHoare_refl (X : Set α) : relHoare X X := fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of `relHoare`. -/
lemma relHoare_trans {X Y Z : Set α} (hXY : relHoare X Y) (hYZ : relHoare Y Z) :
    relHoare X Z := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hXY x hx
  obtain ⟨z, hz, hyz⟩ := hYZ y hy
  exact ⟨z, hz, hxy.trans hyz⟩

/-- Reflexivity of `relSmyth`. -/
lemma relSmyth_refl (X : Set α) : relSmyth X X := fun x hx ↦ ⟨x, hx, le_rfl⟩

/-- Transitivity of `relSmyth`. -/
lemma relSmyth_trans {X Y Z : Set α} (hXY : relSmyth X Y) (hYZ : relSmyth Y Z) :
    relSmyth X Z := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := hYZ z hz
  obtain ⟨x, hx, hxy⟩ := hXY y hy
  exact ⟨x, hx, hxy.trans hyz⟩

/-- `relAll X Y` implies `relHoare X Y` whenever `Y` is nonempty. -/
lemma relAll.to_relHoare {X Y : Set α} (h : relAll X Y) (hY : Y.Nonempty) : relHoare X Y := by
  intro x hx
  obtain ⟨y, hy⟩ := hY
  exact ⟨y, hy, h x hx y hy⟩

/-- `relAll X Y` implies `relSmyth X Y` whenever `X` is nonempty. -/
lemma relAll.to_relSmyth {X Y : Set α} (h : relAll X Y) (hX : X.Nonempty) : relSmyth X Y := by
  intro y hy
  obtain ⟨x, hx⟩ := hX
  exact ⟨x, hx, h x hx y hy⟩

/-- Lemma `\label{usefulprop}` (i): inclusion `X ⊆ Y` implies `X ≤₁ Y` and `Y ≤₂ X`. -/
theorem subset_relHoare_relSmyth {X Y : Set α} (h : X ⊆ Y) :
    relHoare X Y ∧ relSmyth Y X :=
  ⟨fun x hx ↦ ⟨x, h hx, le_rfl⟩, fun x hx ↦ ⟨x, h hx, le_rfl⟩⟩

/-- Lemma `\label{usefulprop}` (ii): `X ≤₁ Y` implies `upperBounds Y ⊆ upperBounds X` and
`lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y)`. -/
theorem relHoare_upperBounds {X Y : Set α} (h : relHoare X Y) :
    upperBounds Y ⊆ upperBounds X ∧
      lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y) := by
  have hU : upperBounds Y ⊆ upperBounds X := by
    intro u hu x hx
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact hxy.trans (hu hy)
  exact ⟨hU, lowerBounds_mono_set hU⟩

/-- Lemma `\label{usefulprop}` (iii): `X ≤₂ Y` implies `lowerBounds X ⊆ lowerBounds Y` and
`upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X)`. -/
theorem relSmyth_lowerBounds {X Y : Set α} (h : relSmyth X Y) :
    lowerBounds X ⊆ lowerBounds Y ∧
      upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X) := by
  have hL : lowerBounds X ⊆ lowerBounds Y := by
    intro l hl y hy
    obtain ⟨x, hx, hxy⟩ := h y hy
    exact (hl hx).trans hxy
  exact ⟨hL, upperBounds_mono_set hL⟩

/-- Lemma `\label{usefulprop}` (iv), first half: two antichains related by `≈₁` are equal. -/
theorem IsAntichain.eq_of_equivHoare {β : Type*} [PartialOrder β] {X Y : Set β}
    (hX : IsAntichain (· ≤ ·) X) (hY : IsAntichain (· ≤ ·) Y) (h : equivHoare X Y) :
    X = Y := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := h.1 x hx
    obtain ⟨x', hx', hyx'⟩ := h.2 y hy
    have hxx' : x = x' := hX.eq hx hx' (hxy.trans hyx')
    subst hxx'
    exact le_antisymm hxy hyx' ▸ hy
  · obtain ⟨y, hy, hxy⟩ := h.2 x hx
    obtain ⟨x', hx', hyx'⟩ := h.1 y hy
    have hxx' : x = x' := hY.eq hx hx' (hxy.trans hyx')
    subst hxx'
    exact le_antisymm hxy hyx' ▸ hy

/-- Lemma `\label{usefulprop}` (iv), second half: two antichains related by `≈₂` are equal. -/
theorem IsAntichain.eq_of_equivSmyth {β : Type*} [PartialOrder β] {X Y : Set β}
    (hX : IsAntichain (· ≤ ·) X) (hY : IsAntichain (· ≤ ·) Y) (h : equivSmyth X Y) :
    X = Y := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨y, hy, hyx⟩ := h.2 x hx
    obtain ⟨x', hx', hx'y⟩ := h.1 y hy
    have hx'x : x' = x := hX.eq hx' hx (hx'y.trans hyx)
    subst hx'x
    exact le_antisymm hyx hx'y ▸ hy
  · obtain ⟨y, hy, hyx⟩ := h.1 x hx
    obtain ⟨x', hx', hx'y⟩ := h.2 y hy
    have hx'x : x' = x := hY.eq hx' hx (hx'y.trans hyx)
    subst hx'x
    exact le_antisymm hyx hx'y ▸ hy

/-- Minimal elements of any subset form an antichain. -/
lemma isAntichain_minimals {β : Type*} [PartialOrder β] (S : Set β) :
    IsAntichain (· ≤ ·) {y | Minimal (· ∈ S) y} := by
  intro x hx y hy hne hxy
  exact hne (hy.eq_of_ge hx.1 hxy).symm

/-- Maximal elements of any subset form an antichain. -/
lemma isAntichain_maximals {β : Type*} [PartialOrder β] (S : Set β) :
    IsAntichain (· ≤ ·) {y | Maximal (· ∈ S) y} := by
  intro x hx y hy hne hxy
  exact hne (hx.eq_of_le hy.1 hxy)

end SubsetOrders

/-! ### Corollary `\label{minmaxcor}` -/

section MinMaxCor

variable {α : Type*} [PartialOrder α]

/-- Corollary `\label{minmaxcor}` (i): in an MLUB-complete poset, `X ≤₁ Y` with `X` nonempty
implies `Min U(X) ≤₂ Min U(Y)`. -/
theorem IsMLUBComplete.relHoare_minimals_upperBounds (hA : IsMLUBComplete α)
    {X Y : Set α} (hX : X.Nonempty) (hXY : relHoare X Y) :
    relSmyth {y | Minimal (· ∈ upperBounds X) y} {y | Minimal (· ∈ upperBounds Y) y} := by
  intro y hy
  have hyX : y ∈ upperBounds X := (relHoare_upperBounds hXY).1 hy.1
  obtain ⟨x, hx, hxy⟩ := hA.1 X hX y hyX
  exact ⟨x, hx, hxy⟩

/-- Corollary `\label{minmaxcor}` (ii): in a bounded MLUB-complete poset, if
`LU(X) ⊆ LU(Y)`, `X = Max LU(X)`, and `Y = Max LU(Y)`, then `X ≤₁ Y`. -/
theorem IsMLUBComplete.relHoare_of_lowerBounds_upperBounds_subset [BoundedOrder α]
    (hA : IsMLUBComplete α) {X Y : Set α}
    (hLU : lowerBounds (upperBounds X) ⊆ lowerBounds (upperBounds Y))
    (hX : X = {z | Maximal (· ∈ lowerBounds (upperBounds X)) z})
    (hY : Y = {z | Maximal (· ∈ lowerBounds (upperBounds Y)) z}) :
    relHoare X Y := by
  intro x hx
  have hx' : x ∈ lowerBounds (upperBounds Y) := hLU (hX ▸ hx).1
  obtain ⟨y, hy, hxy⟩ := hA.2 (upperBounds Y) ⟨⊤, fun _ _ ↦ le_top⟩ x hx'
  exact ⟨y, hY ▸ hy, hxy⟩

/-- Corollary `\label{minmaxcor}` (iii): in an MLUB-complete poset, `X ≤₂ Y` with `Y` nonempty
implies `Max L(X) ≤₁ Max L(Y)`. -/
theorem IsMLUBComplete.relSmyth_maximals_lowerBounds (hA : IsMLUBComplete α)
    {X Y : Set α} (hY : Y.Nonempty) (hXY : relSmyth X Y) :
    relHoare {y | Maximal (· ∈ lowerBounds X) y} {y | Maximal (· ∈ lowerBounds Y) y} := by
  intro x hx
  have hxY : x ∈ lowerBounds Y := (relSmyth_lowerBounds hXY).1 hx.1
  obtain ⟨y, hy, hxy⟩ := hA.2 Y hY x hxY
  exact ⟨y, hy, hxy⟩

/-- Corollary `\label{minmaxcor}` (iv): in a bounded MLUB-complete poset, if
`UL(Y) ⊆ UL(X)`, `Y = Min UL(Y)`, and `X = Min UL(X)`, then `X ≤₂ Y`. -/
theorem IsMLUBComplete.relSmyth_of_upperBounds_lowerBounds_subset [BoundedOrder α]
    (hA : IsMLUBComplete α) {X Y : Set α}
    (hUL : upperBounds (lowerBounds Y) ⊆ upperBounds (lowerBounds X))
    (hY : Y = {z | Minimal (· ∈ upperBounds (lowerBounds Y)) z})
    (hX : X = {z | Minimal (· ∈ upperBounds (lowerBounds X)) z}) :
    relSmyth X Y := by
  intro y hy
  have hy' : y ∈ upperBounds (lowerBounds X) := hUL (hY ▸ hy).1
  obtain ⟨x, hx, hxy⟩ := hA.1 (lowerBounds X) ⟨⊥, fun _ _ ↦ bot_le⟩ y hy'
  exact ⟨x, hX ▸ hx, hxy⟩

end MinMaxCor

/-! ### Pointwise Function-Space Subset Relations -/

section FunSubsetOrders

variable {α T : Type*}

/-- Pointwise subset inclusion $B \subseteq C$ on $B, C : T \to \mathcal{P}_+(A)$. -/
def funSubset (B C : T → NonemptySet α) : Prop :=
  ∀ t : T, (B t : Set α) ⊆ (C t : Set α)

/-- Characterization of `funSubset`. -/
@[simp, grind =]
lemma funSubset_iff {B C : T → NonemptySet α} :
    funSubset B C ↔ ∀ t : T, (B t : Set α) ⊆ (C t : Set α) := Iff.rfl

section Ordered

variable [Preorder α]

/-- Pointwise universal order $B \le C$ on $B, C : T \to \mathcal{P}_+(A)$. -/
def funRelAll (B C : T → NonemptySet α) : Prop :=
  ∀ t : T, relAll (B t : Set α) (C t : Set α)

/-- Pointwise Hoare preorder $B \le_1 C$ on $B, C : T \to \mathcal{P}_+(A)$. -/
def funRelHoare (B C : T → NonemptySet α) : Prop :=
  ∀ t : T, relHoare (B t : Set α) (C t : Set α)

/-- Pointwise Smyth preorder $B \le_2 C$ on $B, C : T \to \mathcal{P}_+(A)$. -/
def funRelSmyth (B C : T → NonemptySet α) : Prop :=
  ∀ t : T, relSmyth (B t : Set α) (C t : Set α)

/-- Pointwise existential relation $B \sqsubseteq C$ on $B, C : T \to \mathcal{P}_+(A)$. -/
def funRelEx (B C : T → NonemptySet α) : Prop :=
  ∀ t : T, relEx (B t : Set α) (C t : Set α)

/-- Pointwise Hoare equivalence $B \approx_1 C$ on $B, C : T \to \mathcal{P}_+(A)$. -/
def funEquivHoare (B C : T → NonemptySet α) : Prop :=
  funRelHoare B C ∧ funRelHoare C B

/-- Pointwise Smyth equivalence $B \approx_2 C$ on $B, C : T \to \mathcal{P}_+(A)$. -/
def funEquivSmyth (B C : T → NonemptySet α) : Prop :=
  funRelSmyth B C ∧ funRelSmyth C B

/-- Characterization of `funRelAll`. -/
@[simp, grind =]
lemma funRelAll_iff {B C : T → NonemptySet α} :
    funRelAll B C ↔ ∀ t : T, relAll (B t : Set α) (C t : Set α) := Iff.rfl

/-- Characterization of `funRelHoare`. -/
@[simp, grind =]
lemma funRelHoare_iff {B C : T → NonemptySet α} :
    funRelHoare B C ↔ ∀ t : T, relHoare (B t : Set α) (C t : Set α) := Iff.rfl

/-- Characterization of `funRelSmyth`. -/
@[simp, grind =]
lemma funRelSmyth_iff {B C : T → NonemptySet α} :
    funRelSmyth B C ↔ ∀ t : T, relSmyth (B t : Set α) (C t : Set α) := Iff.rfl

/-- Characterization of `funRelEx`. -/
@[simp, grind =]
lemma funRelEx_iff {B C : T → NonemptySet α} :
    funRelEx B C ↔ ∀ t : T, relEx (B t : Set α) (C t : Set α) := Iff.rfl

/-- Characterization of `funEquivHoare`. -/
@[simp, grind =]
lemma funEquivHoare_iff {B C : T → NonemptySet α} :
    funEquivHoare B C ↔ funRelHoare B C ∧ funRelHoare C B := Iff.rfl

/-- Characterization of `funEquivSmyth`. -/
@[simp, grind =]
lemma funEquivSmyth_iff {B C : T → NonemptySet α} :
    funEquivSmyth B C ↔ funRelSmyth B C ∧ funRelSmyth C B := Iff.rfl

end Ordered

end FunSubsetOrders

/-! ### Antitone Involutions and Complementations -/

/-- An antitone involution on a partially ordered set `α`: an order-reversing map `neg : α → α`
satisfying `neg (neg x) = x`. -/
@[ext]
structure AntitoneInvolution (α : Type*) [PartialOrder α] where
  /-- Involution map $x \mapsto x'$. -/
  neg : α → α
  /-- Antitonicity: $x \le y \implies y' \le x'$. -/
  antitone' : ∀ ⦃x y : α⦄, x ≤ y → neg y ≤ neg x
  /-- Involutivity: $x'' = x$. -/
  involutive' : ∀ x : α, neg (neg x) = x

/-- A complementation on a bounded partially ordered set `α`: a map `compl : α → α` such that
`1` is the least upper bound of `{x, compl x}` and `0` is the greatest lower bound of
`{x, compl x}` for every `x : α`. -/
@[ext]
structure PosetComplementation (α : Type*) [PartialOrder α] [BoundedOrder α] where
  /-- Complementation map $x \mapsto x'$. -/
  compl : α → α
  /-- Top property: $x \vee x' = 1$ in the sense that `IsLUB {x, compl x} ⊤`. -/
  isLUB_top' : ∀ x : α, IsLUB {x, compl x} ⊤
  /-- Bottom property: $x \wedge x' = 0$ in the sense that `IsGLB {x, compl x} ⊥`. -/
  isGLB_bot' : ∀ x : α, IsGLB {x, compl x} ⊥

end Papers.arxiv_2406_20034
