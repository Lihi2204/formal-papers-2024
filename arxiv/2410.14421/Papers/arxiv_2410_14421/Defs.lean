module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harish Chandramouleeswaran, Prajakta
   Nimbhorkar, Nidhi Rathi, "Fair Division in a Variable Setting", arXiv:2410.14421,
   https://arxiv.org/abs/2410.14421. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.GameTheory.FairDivision.Indivisible.Basic
public import Mathlib.Logic.Relation

/-!
# Core Definitions for EF1-Restoration in a Variable Setting

This module defines the fair division models, fairness concepts, valid transfer and exchange
operations, and reachability predicates studied in *Fair Division in a Variable Setting*
(`arXiv:2410.14421`), built directly on the canonical upstream carriers
`Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation`, `MonotoneValuation`, and
`AdditiveValuation`.

## Main definitions

* Goods setting (Sections 2–3): `Envies`, `EF1Envies`, `IsEF1Happy`, `valMinusBest`,
  `ef1EnvyAmount`, `IsNearEF1`, `exchangeGood`, `IsSingleTransfer`, `IsSingleExchange`,
  `IsValidTransfer`, `IsValidOperation`, `StepPath`, `EF1Restorable`, `EF1RestorableWithExchanges`,
  `IsIdentical`, `IsBinary`, `IsAdditiveBinary`, `IsGraphical`, `IsOrientation`.
* Chores setting (Appendix A): `AntitoneValuation`, `ChoreAdditiveValuation`, `ChoresEF1Envies`,
  `choresValMinusWorst`, `choresEF1EnvyAmount`, `ChoresIsEF1`, `ChoresIsNearEF1`,
  `ChoresIsValidTransfer`, `ChoresEF1Restorable`, and negation duality (`AntitoneValuation.negate`).
* Mixed manna and EFX settings (Appendix B): `MixedAdditiveValuation`, `MixedEF1HappyPair`,
  `MixedIsEF1`, `MixedIsNearEF1`, `mixedEF1EnvyAmount`, `EFXEnvies`, `efxEnvyAmount`, `IsNearEFX`,
  `IsValidEFXTransfer`, `IsValidEFXExchange`.
-/

public section

namespace Papers.arxiv_2410_14421

open Cslib.GameTheory.FairDivision.Indivisible

/-! ### Exact-length step paths -/

/-- A path of exactly `k` steps of relation `r` from `a` to `b`. -/
inductive StepPath {α : Type*} (r : α → α → Prop) : ℕ → α → α → Prop
  | zero (a : α) : StepPath r 0 a a
  | tail {k : ℕ} {a b c : α} : StepPath r k a b → r b c → StepPath r (k + 1) a c

/-- Any `StepPath` induces reachability in the reflexive-transitive closure. -/
theorem StepPath.reflTransGen {α : Type*} {r : α → α → Prop} {k : ℕ} {a b : α}
    (h : StepPath r k a b) : Relation.ReflTransGen r a b := by
  induction h with
  | zero a => exact .refl
  | tail _ hbc ih => exact ih.tail hbc

/-- Concatenation of two exact-length `StepPath`s. -/
theorem StepPath.trans {α : Type*} {r : α → α → Prop} {k₁ k₂ : ℕ} {a b c : α}
    (h₁ : StepPath r k₁ a b) (h₂ : StepPath r k₂ b c) : StepPath r (k₁ + k₂) a c := by
  induction h₂ with
  | zero _ => simpa using h₁
  | tail _ hstep ih => exact (ih h₁).tail hstep

/-- Mapping a `StepPath` along an implication of step relations. -/
theorem StepPath.mono {α : Type*} {r₁ r₂ : α → α → Prop} {k : ℕ} {a b : α}
    (h : ∀ x y, r₁ x y → r₂ x y) (hp : StepPath r₁ k a b) : StepPath r₂ k a b := by
  induction hp with
  | zero a => exact .zero a
  | tail _ hstep ih => exact ih.tail (h _ _ hstep)

/-- Reflexive-transitive reachability is witnessed by some finite `StepPath`. -/
theorem reflTransGen_iff_exists_stepPath {α : Type*} {r : α → α → Prop} {a b : α} :
    Relation.ReflTransGen r a b ↔ ∃ k, StepPath r k a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .zero a⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, hk.tail hstep⟩
  · rintro ⟨_, hk⟩
    exact hk.reflTransGen

/-! ### Pairwise item exchange on `BundleAllocation` -/

/-- Exchanges a single item `g ∈ A.bundle i` with a single item `h ∈ A.bundle j` between
distinct agents `i ≠ j`. -/
@[expose] def exchangeGood {n m : ℕ} (A : BundleAllocation n m) (i j : Fin n) (hij : i ≠ j)
    (g : Fin m) (hg : g ∈ A.bundle i) (h : Fin m) (hh : h ∈ A.bundle j) :
    BundleAllocation n m where
  bundle k :=
    if k = i then insert h (A.bundle i \ {g})
    else if k = j then insert g (A.bundle j \ {h})
    else A.bundle k
  pairwiseDisjoint x y hxy := by
    dsimp only
    have hnot_i : h ∉ A.bundle i := fun hi => hij (A.eq_of_mem_bundle hi hh)
    have hnot_j : g ∉ A.bundle j := fun hj => hij (A.eq_of_mem_bundle hg hj)
    have hgh : g ≠ h := fun hEq => hnot_j (hEq ▸ hh)
    have hother_g (k : Fin n) (hki : k ≠ i) : g ∉ A.bundle k :=
      fun hk => hki (A.eq_of_mem_bundle hk hg)
    have hother_h (k : Fin n) (hkj : k ≠ j) : h ∉ A.bundle k :=
      fun hk => hkj (A.eq_of_mem_bundle hk hh)
    by_cases hxi : x = i
    · subst hxi
      rw [ite_eq_left rfl, ite_eq_right (Ne.symm hxy)]
      by_cases hyj : y = j
      · subst hyj
        rw [ite_eq_left rfl]
        refine Finset.disjoint_insert_left.2 ⟨by simp [hgh.symm], ?_⟩
        refine Finset.disjoint_insert_right.2 ⟨by simp, ?_⟩
        exact (A.pairwiseDisjoint hxy).mono Finset.sdiff_subset Finset.sdiff_subset
      · rw [ite_eq_right hyj]
        refine Finset.disjoint_insert_left.2 ⟨hother_h y hyj, ?_⟩
        exact (A.pairwiseDisjoint hxy).mono_left Finset.sdiff_subset
    · rw [ite_eq_right hxi]
      by_cases hyi : y = i
      · subst hyi
        rw [ite_eq_left rfl]
        by_cases hxj : x = j
        · subst hxj
          rw [ite_eq_left rfl]
          refine Finset.disjoint_insert_left.2 ⟨by simp [hgh], ?_⟩
          refine Finset.disjoint_insert_right.2 ⟨by simp, ?_⟩
          exact (A.pairwiseDisjoint hxy).mono Finset.sdiff_subset Finset.sdiff_subset
        · rw [ite_eq_right hxj]
          refine Finset.disjoint_insert_right.2 ⟨hother_h x hxj, ?_⟩
          exact (A.pairwiseDisjoint hxy).mono_right Finset.sdiff_subset
      · rw [ite_eq_right hyi]
        by_cases hxj : x = j
        · subst hxj
          rw [ite_eq_left rfl, ite_eq_right (Ne.symm hxy)]
          refine Finset.disjoint_insert_left.2 ⟨hother_g y hyi, ?_⟩
          exact (A.pairwiseDisjoint hxy).mono_left Finset.sdiff_subset
        · rw [ite_eq_right hxj]
          by_cases hyj : y = j
          · subst hyj
            rw [ite_eq_left rfl]
            refine Finset.disjoint_insert_right.2 ⟨hother_g x hxi, ?_⟩
            exact (A.pairwiseDisjoint hxy).mono_right Finset.sdiff_subset
          · rw [ite_eq_right hyj]
            exact A.pairwiseDisjoint hxy

/-- Bundle of the first agent after `exchangeGood`. -/
@[simp] theorem exchangeGood_bundle_left {n m : ℕ} (A : BundleAllocation n m) {i j : Fin n}
    (hij : i ≠ j) {g h : Fin m} (hg : g ∈ A.bundle i) (hh : h ∈ A.bundle j) :
    (exchangeGood A i j hij g hg h hh).bundle i = insert h (A.bundle i \ {g}) :=
  ite_eq_left rfl

/-- Bundle of the second agent after `exchangeGood`. -/
@[simp] theorem exchangeGood_bundle_right {n m : ℕ} (A : BundleAllocation n m) {i j : Fin n}
    (hij : i ≠ j) {g h : Fin m} (hg : g ∈ A.bundle i) (hh : h ∈ A.bundle j) :
    (exchangeGood A i j hij g hg h hh).bundle j = insert g (A.bundle j \ {h}) := by
  simp only [exchangeGood, ite_eq_right hij.symm, ↓reduceIte]

/-- Bundles of other agents are unchanged by `exchangeGood`. -/
theorem exchangeGood_bundle_other {n m : ℕ} (A : BundleAllocation n m) {i j k : Fin n}
    (hij : i ≠ j) {g h : Fin m} (hg : g ∈ A.bundle i) (hh : h ∈ A.bundle j)
    (hki : k ≠ i) (hkj : k ≠ j) :
    (exchangeGood A i j hij g hg h hh).bundle k = A.bundle k := by
  simp only [exchangeGood, ite_eq_right hki, ite_eq_right hkj]

/-- Exchanging two allocated goods preserves completeness of the allocation. -/
theorem isComplete_exchangeGood {n m : ℕ} {A : BundleAllocation n m} {i j : Fin n}
    (hij : i ≠ j) {g h : Fin m} (hg : g ∈ A.bundle i) (hh : h ∈ A.bundle j)
    (hA : A.IsComplete) : (exchangeGood A i j hij g hg h hh).IsComplete := fun x => by
  by_cases hxg : x = g
  · exact ⟨j, by simp [hxg]⟩
  · by_cases hxh : x = h
    · exact ⟨i, by simp [hxh]⟩
    · obtain ⟨k, hk⟩ := hA x
      refine ⟨k, ?_⟩
      by_cases hki : k = i
      · subst hki
        simp only [exchangeGood_bundle_left]
        exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hk, by simp [hxg]⟩)
      · by_cases hkj : k = j
        · subst hkj
          simp only [exchangeGood_bundle_right]
          exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hk, by simp [hxh]⟩)
        · rw [exchangeGood_bundle_other A hij hg hh hki hkj]
          exact hk

/-! ### Goods setting: envy, EF1-envy, near-EF1, valid transfers and exchanges (Sections 2–3) -/

section GoodsOrder

variable {n m : ℕ} {R : Type*} [LinearOrder R]

/-- Agent `i` envies agent `j` in allocation `A` (Definition 2.2 / Definition 2.5, envy graph
`G_envy(A)`). -/
@[expose] def Envies (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  V.val i (A.bundle i) < V.val i (A.bundle j)

/-- Semantic characterization of `Envies`. -/
theorem envies_iff (V : MonotoneValuation n m R) (A : BundleAllocation n m) (i j : Fin n) :
    Envies V A i j ↔ V.val i (A.bundle i) < V.val i (A.bundle j) := Iff.rfl

instance instDecidableEnvies (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : Decidable (Envies V A i j) :=
  inferInstanceAs (Decidable (V.val i (A.bundle i) < V.val i (A.bundle j)))

/-- Agent `i` EF1-envies agent `j` in allocation `A` (Definition 2.2): `A.bundle j` is nonempty
and `i` strictly prefers `A.bundle j \ {g}` to `A.bundle i` for every `g ∈ A.bundle j`. -/
@[expose] def EF1Envies (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  (A.bundle j).Nonempty ∧ ∀ g ∈ A.bundle j, V.val i (A.bundle i) < V.val i (A.bundle j \ {g})

instance instDecidableEF1Envies (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : Decidable (EF1Envies V A i j) :=
  inferInstanceAs (Decidable ((A.bundle j).Nonempty ∧
    ∀ g ∈ A.bundle j, V.val i (A.bundle i) < V.val i (A.bundle j \ {g})))

/-- Agent `i` is EF1-happy in allocation `A` (Definition 2.2) if `i` does not EF1-envy any agent. -/
@[expose] def IsEF1Happy (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i : Fin n) : Prop :=
  ∀ j : Fin n, ¬ EF1Envies V A i j

/-- Semantic characterization of `IsEF1Happy`. -/
theorem isEF1Happy_iff (V : MonotoneValuation n m R) (A : BundleAllocation n m) (i : Fin n) :
    IsEF1Happy V A i ↔ ∀ j : Fin n, ¬ EF1Envies V A i j := Iff.rfl

instance instDecidableIsEF1Happy (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i : Fin n) : Decidable (IsEF1Happy V A i) :=
  inferInstanceAs (Decidable (∀ j : Fin n, ¬ EF1Envies V A i j))

/-- EF1-envy implies envy under monotonicity. -/
theorem EF1Envies.envies {V : MonotoneValuation n m R} {A : BundleAllocation n m}
    {i j : Fin n} (h : EF1Envies V A i j) : Envies V A i j := by
  obtain ⟨⟨g, hg⟩, hlt⟩ := h
  exact lt_of_lt_of_le (hlt g hg) (V.mono i Finset.sdiff_subset)

/-- An agent never EF1-envies herself under monotonicity. -/
theorem not_ef1Envies_self (V : MonotoneValuation n m R) (A : BundleAllocation n m) (i : Fin n) :
    ¬ EF1Envies V A i i := fun h => lt_irrefl _ h.envies

/-- Negation of `EF1Envies` matches the `Cslib` EF1 clause for pair `(i, j)`. -/
theorem not_ef1Envies_iff (V : MonotoneValuation n m R) (A : BundleAllocation n m) (i j : Fin n) :
    ¬ EF1Envies V A i j ↔
      V.val i (A.bundle j) ≤ V.val i (A.bundle i) ∨
        ∃ g ∈ A.bundle j, V.val i (A.bundle j \ {g}) ≤ V.val i (A.bundle i) := by
  constructor
  · intro h
    by_cases hne : (A.bundle j).Nonempty
    · right
      by_contra hno
      push Not at hno
      exact h ⟨hne, hno⟩
    · left
      rw [Finset.not_nonempty_iff_eq_empty.1 hne]
      exact V.mono i (Finset.empty_subset _)
  · rintro (hle | ⟨g, hg, hle⟩) ⟨⟨g₀, hg₀⟩, hlt⟩
    · exact not_lt_of_ge ((V.mono i Finset.sdiff_subset).trans hle) (hlt g₀ hg₀)
    · exact not_lt_of_ge hle (hlt g hg)

/-- Upstream `MonotoneValuation.IsEF1` holds iff every agent is `IsEF1Happy` (Definition 2.3). -/
theorem isEF1_iff_forall_isEF1Happy (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    V.IsEF1 A ↔ ∀ i : Fin n, IsEF1Happy V A i :=
  forall_congr' fun i => forall_congr' fun j => (not_ef1Envies_iff V A i j).symm

/-- Value of a bundle after removing its best item for valuation `v` (or `v ∅` when empty). -/
@[expose] def valMinusBest (v : Finset (Fin m) → R) (S : Finset (Fin m)) : R :=
  if h : S.Nonempty then
    (S.image fun g => v (S \ {g})).min' (h.image _)
  else
    v ∅

/-- On a nonempty bundle `S`, `valMinusBest v S ≤ v (S \ {g})` for every `g ∈ S`. -/
theorem valMinusBest_le {v : Finset (Fin m) → R} {S : Finset (Fin m)} {g : Fin m} (hg : g ∈ S) :
    valMinusBest v S ≤ v (S \ {g}) := by
  have hne : S.Nonempty := ⟨g, hg⟩
  rw [valMinusBest, dite_eq_left hne]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hg)

/-- On a nonempty bundle `S`, there exists an item `g ∈ S` attaining `valMinusBest v S`. -/
theorem exists_mem_valMinusBest_eq {v : Finset (Fin m) → R} {S : Finset (Fin m)}
    (hS : S.Nonempty) : ∃ g ∈ S, v (S \ {g}) = valMinusBest v S := by
  rw [valMinusBest, dite_eq_left hS]
  obtain ⟨g, hg, hEq⟩ := Finset.mem_image.1 (Finset.min'_mem _ (hS.image (fun x => v (S \ {x}))))
  exact ⟨g, hg, hEq⟩

/-- On an empty bundle, `valMinusBest v ∅ = v ∅`. -/
@[simp] theorem valMinusBest_empty (v : Finset (Fin m) → R) : valMinusBest v ∅ = v ∅ := by
  simp [valMinusBest]

/-- On a singleton bundle `{g}`, `valMinusBest v {g} = v ∅`. -/
@[simp] theorem valMinusBest_singleton (v : Finset (Fin m) → R) (g : Fin m) :
    valMinusBest v {g} = v ∅ := by
  simp [valMinusBest]

/-- Monotonicity of `valMinusBest` for a monotone valuation `v`. -/
theorem valMinusBest_mono {v : Finset (Fin m) → R}
    (hmono : ∀ {A B : Finset (Fin m)}, A ⊆ B → v A ≤ v B)
    {S T : Finset (Fin m)} (hST : S ⊆ T) :
    valMinusBest v S ≤ valMinusBest v T := by
  by_cases hS : S.Nonempty
  · have hT : T.Nonempty := hS.mono hST
    obtain ⟨g, _, hEqT⟩ := exists_mem_valMinusBest_eq (v := v) hT
    rw [← hEqT]
    by_cases hgS : g ∈ S
    · exact (valMinusBest_le hgS).trans
        (hmono (Finset.sdiff_subset_sdiff hST (Finset.Subset.refl {g})))
    · obtain ⟨x, hxS⟩ := hS
      have hsub : S \ {x} ⊆ T \ {g} := fun y hy => by
        obtain ⟨hyS, _⟩ := Finset.mem_sdiff.1 hy
        exact Finset.mem_sdiff.2 ⟨hST hyS, fun hyEq => hgS (Finset.mem_singleton.1 hyEq ▸ hyS)⟩
      exact (valMinusBest_le hxS).trans (hmono hsub)
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS, valMinusBest_empty]
    by_cases hT : T.Nonempty
    · obtain ⟨g, _, hEqT⟩ := exists_mem_valMinusBest_eq (v := v) hT
      rw [← hEqT]
      exact hmono (Finset.empty_subset _)
    · rw [Finset.not_nonempty_iff_eq_empty.1 hT, valMinusBest_empty]

/-- For a monotone valuation, `valMinusBest v S ≤ v S`. -/
theorem valMinusBest_le_val {v : Finset (Fin m) → R}
    (hmono : ∀ {A B : Finset (Fin m)}, A ⊆ B → v A ≤ v B) (S : Finset (Fin m)) :
    valMinusBest v S ≤ v S := by
  by_cases hS : S.Nonempty
  · obtain ⟨_, _, hEq⟩ := exists_mem_valMinusBest_eq (v := v) hS
    rw [← hEq]
    exact hmono Finset.sdiff_subset
  · rw [Finset.not_nonempty_iff_eq_empty.1 hS, valMinusBest_empty]

/-- Near-EF1 allocation with designated possibly-unhappy agent `u` (Definition 3.1): every agent
other than `u` is EF1-happy. -/
@[expose] def IsNearEF1 (V : MonotoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, i ≠ u → IsEF1Happy V A i

/-- Semantic characterization of `IsNearEF1`. -/
theorem isNearEF1_iff (V : MonotoneValuation n m R) (u : Fin n) (A : BundleAllocation n m) :
    IsNearEF1 V u A ↔ ∀ i : Fin n, i ≠ u → IsEF1Happy V A i := Iff.rfl

instance instDecidableIsNearEF1 (V : MonotoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : Decidable (IsNearEF1 V u A) :=
  inferInstanceAs (Decidable (∀ i : Fin n, i ≠ u → IsEF1Happy V A i))

/-- Every EF1 allocation is near-EF1 for any designated agent `u`. -/
theorem isNearEF1_of_isEF1 {V : MonotoneValuation n m R} {A : BundleAllocation n m}
    (h : V.IsEF1 A) (u : Fin n) : IsNearEF1 V u A :=
  fun i _ => (isEF1_iff_forall_isEF1Happy V A).1 h i

/-- A single-item transfer moves one item `g` from some agent `i` to a distinct agent `j`. -/
@[expose] def IsSingleTransfer (A B : BundleAllocation n m) : Prop :=
  ∃ (i j : Fin n) (g : Fin m) (hg : g ∈ A.bundle i), i ≠ j ∧ B = A.transferGood i j g hg

/-- A single-item exchange swaps one item `g` of agent `i` with one item `h` of a distinct
agent `j`. -/
@[expose] def IsSingleExchange (A B : BundleAllocation n m) : Prop :=
  ∃ (i j : Fin n) (hij : i ≠ j) (g : Fin m) (hg : g ∈ A.bundle i)
    (h : Fin m) (hh : h ∈ A.bundle j), B = exchangeGood A i j hij g hg h hh

/-- Valid transfer or exchange preserving near-EF1 (Section 5 operations). -/
@[expose] def IsValidOperation (V : MonotoneValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  IsNearEF1 V u A ∧ (IsSingleTransfer A B ∨ IsSingleExchange A B) ∧ IsNearEF1 V u B

/-- `EF1-Restoration` with both valid transfers and valid exchanges (Section 5). -/
@[expose] def EF1RestorableWithExchanges (V : MonotoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : Prop :=
  ∃ B : BundleAllocation n m, Relation.ReflTransGen (IsValidOperation V u) A B ∧ V.IsEF1 B

/-- Single-item transfers preserve completeness. -/
theorem IsSingleTransfer.isComplete {A B : BundleAllocation n m} (h : IsSingleTransfer A B)
    (hA : A.IsComplete) : B.IsComplete := by
  obtain ⟨i, j, g, hg, _, rfl⟩ := h
  exact BundleAllocation.isComplete_transferGood i j g hg hA

/-- Single-item exchanges preserve completeness. -/
theorem IsSingleExchange.isComplete {A B : BundleAllocation n m} (h : IsSingleExchange A B)
    (hA : A.IsComplete) : B.IsComplete := by
  obtain ⟨i, j, hij, g, hg, h', hh', rfl⟩ := h
  exact isComplete_exchangeGood hij hg hh' hA

/-- Identical valuation profile: every agent shares a common valuation function `v`. -/
@[expose] def IsIdentical (V : MonotoneValuation n m R) : Prop :=
  ∃ v : Finset (Fin m) → R, ∀ i : Fin n, V.val i = v

end GoodsOrder

section GoodsGroup

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Amount of EF1-envy `ε_{i → j}(A)` that agent `i` has towards agent `j` in allocation `A`
(Definition 3.2): `min_{g ∈ A_j} (v_i(A_j \ {g}) - v_i(A_i))`, or `v_i(∅) - v_i(A_i)` if `A_j = ∅`.
-/
@[expose] def ef1EnvyAmount (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : R :=
  valMinusBest (V.val i) (A.bundle j) - V.val i (A.bundle i)

omit [IsOrderedAddMonoid R] in
/-- Formula for `ef1EnvyAmount` in terms of `valMinusBest` and own-bundle value. -/
theorem ef1EnvyAmount_eq (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) :
    ef1EnvyAmount V A i j = valMinusBest (V.val i) (A.bundle j) - V.val i (A.bundle i) := rfl

/-- Agent `i` EF1-envies agent `j` iff `0 < ef1EnvyAmount V A i j`. -/
theorem ef1EnvyAmount_pos_iff (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : 0 < ef1EnvyAmount V A i j ↔ EF1Envies V A i j := by
  unfold ef1EnvyAmount EF1Envies
  rw [sub_pos]
  by_cases hne : (A.bundle j).Nonempty
  · rw [valMinusBest, dite_eq_left hne, Finset.lt_min'_iff]
    constructor
    · intro h
      exact ⟨hne, fun g hg => h _ (Finset.mem_image_of_mem _ hg)⟩
    · rintro ⟨_, h⟩ y hy
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hy
      exact h g hg
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, valMinusBest_empty]
    simp only [Finset.not_nonempty_empty, false_and, iff_false, not_lt]
    exact V.mono i (Finset.empty_subset _)

/-- Allocation `A` is EF1 iff `ef1EnvyAmount V A i j ≤ 0` for all agents `i, j` (remark after
Definition 3.2). -/
theorem isEF1_iff_ef1EnvyAmount_le_zero (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    V.IsEF1 A ↔ ∀ i j : Fin n, ef1EnvyAmount V A i j ≤ 0 := by
  rw [isEF1_iff_forall_isEF1Happy]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [← ef1EnvyAmount_pos_iff, not_lt]

/-- Valid transfer from `A` to `B` with unhappy agent `u` (Definition 3.3): `A` and `B` are
near-EF1, `B` arises from `A` by a single-item transfer, and agent `u`'s EF1-envy toward every
other agent does not increase. -/
@[expose] def IsValidTransfer (V : MonotoneValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  IsNearEF1 V u A ∧ IsSingleTransfer A B ∧ IsNearEF1 V u B ∧
    ∀ j : Fin n, j ≠ u → ef1EnvyAmount V B u j ≤ ef1EnvyAmount V A u j

omit [IsOrderedAddMonoid R] in
/-- A valid transfer is in particular a valid operation. -/
theorem IsValidTransfer.isValidOperation {V : MonotoneValuation n m R} {u : Fin n}
    {A B : BundleAllocation n m} (h : IsValidTransfer V u A B) : IsValidOperation V u A B :=
  ⟨h.1, Or.inl h.2.1, h.2.2.1⟩

/-- The `EF1-Restoration` problem (Problem 3.4): an EF1 allocation is reachable from `A` via a
finite sequence of valid transfers. -/
@[expose] def EF1Restorable (V : MonotoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : Prop :=
  ∃ B : BundleAllocation n m, Relation.ReflTransGen (IsValidTransfer V u) A B ∧ V.IsEF1 B

/-- Monotone binary valuation (Section 2): every item adds marginal value `0` or `1` to any bundle.
-/
@[expose] def IsBinary [One R] (V : MonotoneValuation n m R) : Prop :=
  ∀ (i : Fin n) (S : Finset (Fin m)) (g : Fin m),
    V.val i (insert g S) - V.val i S = 0 ∨ V.val i (insert g S) - V.val i S = 1

/-- Additive binary valuation (Section 2): every item weight is `0` or `1`. -/
@[expose] def IsAdditiveBinary [One R] (W : AdditiveValuation n m R) : Prop :=
  ∀ (i : Fin n) (g : Fin m), W.weight i g = 0 ∨ W.weight i g = 1

/-- Graphical valuation (Definition 2.1): every item is positively valued by at most two agents. -/
@[expose] def IsGraphical (W : AdditiveValuation n m R) : Prop :=
  ∀ g : Fin m, (Finset.univ.filter fun i : Fin n => 0 < W.weight i g).card ≤ 2

/-- Orientation allocation (Definition 2.4): every allocated item is held by an agent who values it
strictly positively. -/
@[expose] def IsOrientation (W : AdditiveValuation n m R) (A : BundleAllocation n m) : Prop :=
  ∀ (i : Fin n), ∀ g ∈ A.bundle i, 0 < W.weight i g

omit [IsOrderedAddMonoid R] in
/-- In a graphical additive valuation, if two distinct agents `p ≠ s` value item `g` positively,
then every third agent `k ∉ {p, s}` values `g` at `0`. -/
theorem IsGraphical.weight_eq_zero_of_ne {W : AdditiveValuation n m R} (hG : IsGraphical W)
    {p s k : Fin n} {g : Fin m} (hps : p ≠ s) (hp : 0 < W.weight p g) (hs : 0 < W.weight s g)
    (hkp : k ≠ p) (hks : k ≠ s) : W.weight k g = 0 := by
  by_contra hne
  have hk : 0 < W.weight k g := lt_of_le_of_ne (W.weight_nonneg k g) (Ne.symm hne)
  have hsub : ({p, s, k} : Finset (Fin n)) ⊆
      Finset.univ.filter fun i : Fin n => 0 < W.weight i g := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hi with rfl | rfl | rfl <;> assumption
  have hcard : ({p, s, k} : Finset (Fin n)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hks.symm]
    · simp [hps, hkp.symm]
  have hle := (Finset.card_le_card hsub).trans (hG g)
  omega

/-- Valid orientation-preserving transfer (Section 4): a valid transfer whose source and target are
both orientations. -/
@[expose] def IsValidOrientationTransfer (W : AdditiveValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  IsOrientation W A ∧ IsOrientation W B ∧ IsValidTransfer W.toMonotoneValuation u A B

end GoodsGroup

/-! ### Chores setting and exact negation duality (Appendix A) -/

/-- A profile of antitone (monotone-for-chores) bundle valuations `val i : Finset (Fin m) → R`:
adding chores never increases value (Remark A.7). -/
structure AntitoneValuation (n m : ℕ) (R : Type*) [Preorder R] where
  /-- Agent `i`'s valuation of chore bundle `S`. -/
  val : Fin n → Finset (Fin m) → R
  /-- More chores are weakly worse: `S ⊆ T` implies `val i T ≤ val i S`. -/
  anti : ∀ (i : Fin n) {S T : Finset (Fin m)}, S ⊆ T → val i T ≤ val i S

/-- A profile of nonpositive additive chore weights `weight i c ≤ 0` (Appendix A). -/
structure ChoreAdditiveValuation (n m : ℕ) (R : Type*) [AddCommMonoid R] [PartialOrder R] where
  /-- Marginal value `weight i c ≤ 0` of chore `c` to agent `i`. -/
  weight : Fin n → Fin m → R
  /-- Chores have nonpositive value. -/
  weight_nonpos : ∀ (i : Fin n) (c : Fin m), weight i c ≤ 0

section Chores

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Additive chore bundle valuation `∑ c ∈ S, W.weight i c`. -/
@[expose] def ChoreAdditiveValuation.bundleVal (W : ChoreAdditiveValuation n m R)
    (i : Fin n) (S : Finset (Fin m)) : R :=
  ∑ c ∈ S, W.weight i c

omit [IsOrderedAddMonoid R] in
/-- Additive expansion of `ChoreAdditiveValuation.bundleVal`. -/
theorem ChoreAdditiveValuation.bundleVal_eq_sum (W : ChoreAdditiveValuation n m R)
    (i : Fin n) (S : Finset (Fin m)) : W.bundleVal i S = ∑ c ∈ S, W.weight i c := rfl

/-- Canonical `AntitoneValuation` induced by nonpositive additive chore weights. -/
@[expose] def ChoreAdditiveValuation.toAntitoneValuation (W : ChoreAdditiveValuation n m R) :
    AntitoneValuation n m R where
  val := W.bundleVal
  anti i {S T} hST := by
    have hdiff : ∑ c ∈ T \ S, W.weight i c ≤ 0 :=
      Finset.sum_nonpos fun c _ => W.weight_nonpos i c
    have hsum : ∑ c ∈ T \ S, W.weight i c + ∑ c ∈ S, W.weight i c = ∑ c ∈ T, W.weight i c :=
      Finset.sum_sdiff hST
    change ∑ c ∈ T, W.weight i c ≤ ∑ c ∈ S, W.weight i c
    calc ∑ c ∈ T, W.weight i c
        = ∑ c ∈ T \ S, W.weight i c + ∑ c ∈ S, W.weight i c := hsum.symm
      _ ≤ 0 + ∑ c ∈ S, W.weight i c := add_le_add_left hdiff _
      _ = ∑ c ∈ S, W.weight i c := zero_add _

/-- Evaluation projection of `ChoreAdditiveValuation.toAntitoneValuation`. -/
@[simp] theorem ChoreAdditiveValuation.toAntitoneValuation_val (W : ChoreAdditiveValuation n m R)
    (i : Fin n) (S : Finset (Fin m)) : W.toAntitoneValuation.val i S = W.bundleVal i S := rfl

/-- Negating a chore valuation produces a `MonotoneValuation` of goods. -/
@[expose] def AntitoneValuation.negate (V : AntitoneValuation n m R) : MonotoneValuation n m R where
  val i S := -V.val i S
  mono i {_ _} hST := neg_le_neg (V.anti i hST)

/-- Evaluation projection of `AntitoneValuation.negate`. -/
@[simp] theorem AntitoneValuation.negate_val (V : AntitoneValuation n m R)
    (i : Fin n) (S : Finset (Fin m)) : V.negate.val i S = -V.val i S := rfl

/-- Negating an additive chore valuation produces a nonnegative `AdditiveValuation` of goods. -/
@[expose] def ChoreAdditiveValuation.negate (W : ChoreAdditiveValuation n m R) :
    AdditiveValuation n m R where
  weight i c := -W.weight i c
  weight_nonneg i c := neg_nonneg.2 (W.weight_nonpos i c)

/-- Weight projection of `ChoreAdditiveValuation.negate`. -/
@[simp] theorem ChoreAdditiveValuation.negate_weight (W : ChoreAdditiveValuation n m R)
    (i : Fin n) (c : Fin m) : W.negate.weight i c = -W.weight i c := rfl

/-- Negating `W.toAntitoneValuation` equals `W.negate.toMonotoneValuation`. -/
theorem ChoreAdditiveValuation.negate_toMonotoneValuation (W : ChoreAdditiveValuation n m R) :
    W.toAntitoneValuation.negate = W.negate.toMonotoneValuation := by
  have hval : W.toAntitoneValuation.negate.val = W.negate.toMonotoneValuation.val := by
    funext i S
    simp only [AntitoneValuation.negate, ChoreAdditiveValuation.toAntitoneValuation,
      ChoreAdditiveValuation.bundleVal, ChoreAdditiveValuation.negate,
      AdditiveValuation.toMonotoneValuation, AdditiveValuation.bundleVal, Finset.sum_neg_distrib]
  cases h1 : W.toAntitoneValuation.negate
  cases h2 : W.negate.toMonotoneValuation
  rw [h1, h2] at hval
  simp only at hval
  subst hval
  rfl

/-- Agent `i` EF1-envies agent `j` in a chore allocation `A` (Definition A.1): `A.bundle i` is
nonempty and `v_i(A_i \ {c}) < v_i(A_j)` for every `c ∈ A_i`. -/
@[expose] def ChoresEF1Envies (V : AntitoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  (A.bundle i).Nonempty ∧ ∀ c ∈ A.bundle i, V.val i (A.bundle i \ {c}) < V.val i (A.bundle j)

/-- Agent `i` is EF1-happy in a chore allocation `A` (Definition A.1). -/
@[expose] def ChoresIsEF1Happy (V : AntitoneValuation n m R) (A : BundleAllocation n m)
    (i : Fin n) : Prop :=
  ∀ j : Fin n, ¬ ChoresEF1Envies V A i j

/-- Value of chore bundle `S` after removing its worst chore `c_{worst}` (Remark A.6), or `v ∅`
when `S = ∅`. -/
@[expose] def choresValMinusWorst (v : Finset (Fin m) → R) (S : Finset (Fin m)) : R :=
  if h : S.Nonempty then
    (S.image fun c => v (S \ {c})).max' (h.image _)
  else
    v ∅

/-- Negation duality between `choresValMinusWorst` and `valMinusBest`. -/
theorem choresValMinusWorst_eq_neg_valMinusBest (v : Finset (Fin m) → R) (S : Finset (Fin m)) :
    choresValMinusWorst v S = -valMinusBest (fun T => -v T) S := by
  by_cases hS : S.Nonempty
  · rw [choresValMinusWorst, valMinusBest, dite_eq_left hS, dite_eq_left hS]
    apply le_antisymm
    · refine Finset.max'_le _ _ _ fun y hy => ?_
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      have hmem : -v (S \ {c}) ∈ S.image (fun x => -v (S \ {x})) :=
        Finset.mem_image.2 ⟨c, hc, rfl⟩
      exact le_neg_of_le_neg (Finset.min'_le _ _ hmem)
    · obtain ⟨c, hc, hEq⟩ :=
        Finset.mem_image.1 (Finset.min'_mem _ (hS.image (fun x => -v (S \ {x}))))
      rw [← hEq, neg_neg]
      have hmem : v (S \ {c}) ∈ S.image (fun x => v (S \ {x})) :=
        Finset.mem_image.2 ⟨c, hc, rfl⟩
      exact Finset.le_max' _ _ hmem
  · simp [choresValMinusWorst, valMinusBest, hS]

/-- Amount of EF1-envy in a chore allocation `A` (Definition A.2):
`min_{c ∈ A_i} (v_i(A_j) - v_i(A_i \ {c})) = v_i(A_j) - max_{c ∈ A_i} v_i(A_i \ {c})`. -/
@[expose] def choresEF1EnvyAmount (V : AntitoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : R :=
  V.val i (A.bundle j) - choresValMinusWorst (V.val i) (A.bundle i)

/-- An allocation of chores is EF1 if every agent is EF1-happy (Definition A.3). -/
@[expose] def ChoresIsEF1 (V : AntitoneValuation n m R) (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, ChoresIsEF1Happy V A i

/-- Near-EF1 allocation of chores (Definition A.4): no agent other than `u` is EF1-envied. -/
@[expose] def ChoresIsNearEF1 (V : AntitoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, j ≠ u → ¬ ChoresEF1Envies V A i j

/-- Valid transfer of a chore (Definition A.5): preserves near-EF1 and does not increase any
other agent's EF1-envy toward the EF1-envied agent `u`. -/
@[expose] def ChoresIsValidTransfer (V : AntitoneValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  ChoresIsNearEF1 V u A ∧ IsSingleTransfer A B ∧ ChoresIsNearEF1 V u B ∧
    ∀ i : Fin n, i ≠ u → choresEF1EnvyAmount V B i u ≤ choresEF1EnvyAmount V A i u

/-- The `EF1-Restoration` problem for chores (Problem A.6). -/
@[expose] def ChoresEF1Restorable (V : AntitoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : Prop :=
  ∃ B : BundleAllocation n m, Relation.ReflTransGen (ChoresIsValidTransfer V u) A B ∧
    ChoresIsEF1 V B

/-- Identical chore valuation profile. -/
@[expose] def ChoresIsIdentical (V : AntitoneValuation n m R) : Prop :=
  ∃ v : Finset (Fin m) → R, ∀ i : Fin n, V.val i = v

/-- For identical valuations, chore EF1-envy `i → j` is dual to goods EF1-envy `j → i` under
negation. -/
theorem choresEF1Envies_iff_negate {V : AntitoneValuation n m R} {v : Finset (Fin m) → R}
    (hv : ∀ k, V.val k = v) (A : BundleAllocation n m) (i j : Fin n) :
    ChoresEF1Envies V A i j ↔ EF1Envies V.negate A j i := by
  simp only [ChoresEF1Envies, EF1Envies, AntitoneValuation.negate, hv, neg_lt_neg_iff]

/-- For identical valuations, `choresEF1EnvyAmount V A i j = ef1EnvyAmount V.negate A j i`. -/
theorem choresEF1EnvyAmount_eq_negate {V : AntitoneValuation n m R} {v : Finset (Fin m) → R}
    (hv : ∀ k, V.val k = v) (A : BundleAllocation n m) (i j : Fin n) :
    choresEF1EnvyAmount V A i j = ef1EnvyAmount V.negate A j i := by
  simp only [choresEF1EnvyAmount, ef1EnvyAmount, AntitoneValuation.negate, hv,
    choresValMinusWorst_eq_neg_valMinusBest, sub_neg_eq_add, add_comm]

/-- For identical valuations, `ChoresIsEF1 V A ↔ V.negate.IsEF1 A`. -/
theorem choresIsEF1_iff_negate {V : AntitoneValuation n m R} {v : Finset (Fin m) → R}
    (hv : ∀ k, V.val k = v) (A : BundleAllocation n m) :
    ChoresIsEF1 V A ↔ V.negate.IsEF1 A := by
  rw [isEF1_iff_forall_isEF1Happy]
  simp only [ChoresIsEF1, ChoresIsEF1Happy, IsEF1Happy, choresEF1Envies_iff_negate hv]
  exact ⟨fun h i j => h j i, fun h i j => h j i⟩

/-- For identical valuations, `ChoresIsNearEF1 V u A ↔ IsNearEF1 V.negate u A`. -/
theorem choresIsNearEF1_iff_negate {V : AntitoneValuation n m R} {v : Finset (Fin m) → R}
    (hv : ∀ k, V.val k = v) (u : Fin n) (A : BundleAllocation n m) :
    ChoresIsNearEF1 V u A ↔ IsNearEF1 V.negate u A := by
  simp only [ChoresIsNearEF1, IsNearEF1, IsEF1Happy, choresEF1Envies_iff_negate hv]
  exact ⟨fun h j hj i => h i j hj, fun h i j hj => h j hj i⟩

/-- For identical valuations, `ChoresIsValidTransfer V u A B ↔ IsValidTransfer V.negate u A B`. -/
theorem choresIsValidTransfer_iff_negate {V : AntitoneValuation n m R} {v : Finset (Fin m) → R}
    (hv : ∀ k, V.val k = v) (u : Fin n) (A B : BundleAllocation n m) :
    ChoresIsValidTransfer V u A B ↔ IsValidTransfer V.negate u A B := by
  simp only [ChoresIsValidTransfer, IsValidTransfer, choresIsNearEF1_iff_negate hv,
    choresEF1EnvyAmount_eq_negate hv]

end Chores

/-! ### Mixed manna and EFX definitions (Appendix B) -/

/-- An identical additive valuation with signed item values (both goods and chores, Appendix B.1).
-/
structure MixedAdditiveValuation (m : ℕ) (R : Type*) where
  /-- Signed value of each item `g : Fin m` (positive for goods, negative for chores). -/
  weight : Fin m → R

section MixedAndEFX

variable {n m : ℕ} {R : Type*} [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]

/-- Bundle value under a `MixedAdditiveValuation`. -/
@[expose] def MixedAdditiveValuation.bundleVal (W : MixedAdditiveValuation m R)
    (S : Finset (Fin m)) : R :=
  ∑ g ∈ S, W.weight g

/-- Agent `i` does not EF1-envy agent `j` in the mixed-manna setting (Appendix B.1): either `i`
does not envy `j`, or removing a negatively valued item from `A_i` eliminates envy, or removing
a positively valued item from `A_j` eliminates envy. -/
@[expose] def MixedEF1HappyPair (W : MixedAdditiveValuation m R) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  W.bundleVal (A.bundle j) ≤ W.bundleVal (A.bundle i) ∨
    (∃ c ∈ A.bundle i, W.weight c < 0 ∧ W.bundleVal (A.bundle j) ≤ W.bundleVal (A.bundle i \ {c})) ∨
    (∃ g ∈ A.bundle j, 0 < W.weight g ∧ W.bundleVal (A.bundle j \ {g}) ≤ W.bundleVal (A.bundle i))

instance instDecidableMixedEF1HappyPair (W : MixedAdditiveValuation m R) (A : BundleAllocation n m)
    (i j : Fin n) : Decidable (MixedEF1HappyPair W A i j) := by
  unfold MixedEF1HappyPair
  infer_instance

/-- Mixed-manna EF1 allocation (Appendix B.1). -/
@[expose] def MixedIsEF1 (W : MixedAdditiveValuation m R) (A : BundleAllocation n m) : Prop :=
  ∀ i j : Fin n, MixedEF1HappyPair W A i j

instance instDecidableMixedIsEF1 (W : MixedAdditiveValuation m R) (A : BundleAllocation n m) :
    Decidable (MixedIsEF1 W A) :=
  inferInstanceAs (Decidable (∀ i j : Fin n, MixedEF1HappyPair W A i j))

/-- Mixed-manna near-EF1 allocation with designated unhappy agent `u` (Appendix B.1). -/
@[expose] def MixedIsNearEF1 (W : MixedAdditiveValuation m R) (u : Fin n)
    (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, i ≠ u → ∀ j : Fin n, MixedEF1HappyPair W A i j

instance instDecidableMixedIsNearEF1 (W : MixedAdditiveValuation m R) (u : Fin n)
    (A : BundleAllocation n m) : Decidable (MixedIsNearEF1 W u A) :=
  inferInstanceAs (Decidable (∀ i : Fin n, i ≠ u → ∀ j : Fin n, MixedEF1HappyPair W A i j))

/-- Amount of mixed-manna EF1-envy from `i` to `j`: minimum envy remaining after either removing
no item, removing a chore from `A_i`, or removing a good from `A_j`. -/
@[expose] def mixedEF1EnvyAmount (W : MixedAdditiveValuation m R) (A : BundleAllocation n m)
    (i j : Fin n) : R :=
  let base := W.bundleVal (A.bundle j) - W.bundleVal (A.bundle i)
  let ownRem := ((A.bundle i).filter fun c => W.weight c < 0).image fun c =>
    W.bundleVal (A.bundle j) - W.bundleVal (A.bundle i \ {c})
  let otherRem := ((A.bundle j).filter fun g => 0 < W.weight g).image fun g =>
    W.bundleVal (A.bundle j \ {g}) - W.bundleVal (A.bundle i)
  (insert base (ownRem ∪ otherRem)).min' (Finset.insert_nonempty _ _)

/-- Mixed-manna EF1 happiness holds iff `mixedEF1EnvyAmount ≤ 0`. -/
theorem mixedEF1HappyPair_iff_amount_le_zero (W : MixedAdditiveValuation m R)
    (A : BundleAllocation n m) (i j : Fin n) :
    MixedEF1HappyPair W A i j ↔ mixedEF1EnvyAmount W A i j ≤ 0 := by
  unfold MixedEF1HappyPair mixedEF1EnvyAmount
  set s := insert (W.bundleVal (A.bundle j) - W.bundleVal (A.bundle i))
    (((A.bundle i).filter fun c => W.weight c < 0).image
        (fun c => W.bundleVal (A.bundle j) - W.bundleVal (A.bundle i \ {c})) ∪
      ((A.bundle j).filter fun g => 0 < W.weight g).image
        (fun g => W.bundleVal (A.bundle j \ {g}) - W.bundleVal (A.bundle i)))
  constructor
  · rintro (h | ⟨c, hc, hneg, hle⟩ | ⟨g, hg, hpos, hle⟩)
    · exact (Finset.min'_le s _ (Finset.mem_insert_self _ _)).trans (sub_nonpos.2 h)
    · refine (Finset.min'_le s _ ?_).trans (sub_nonpos.2 hle)
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨hc, hneg⟩, rfl⟩))
    · refine (Finset.min'_le s _ ?_).trans (sub_nonpos.2 hle)
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨g, Finset.mem_filter.2 ⟨hg, hpos⟩, rfl⟩))
  · intro hmin
    have hmem := Finset.min'_mem s (Finset.insert_nonempty _ _)
    simp only [s, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter] at hmem
    rcases hmem with hEq | ⟨c, ⟨hc, hneg⟩, hEq⟩ | ⟨g, ⟨hg, hpos⟩, hEq⟩
    · exact Or.inl (sub_nonpos.1 (hEq ▸ hmin))
    · exact Or.inr (Or.inl ⟨c, hc, hneg, sub_nonpos.1 (hEq ▸ hmin)⟩)
    · exact Or.inr (Or.inr ⟨g, hg, hpos, sub_nonpos.1 (hEq ▸ hmin)⟩)

/-- Agent `i` EFX-envies agent `j` in allocation `A` (Appendix B.2): there exists `g ∈ A_j` such
that `v_i(A_i) < v_i(A_j \ {g})`. -/
@[expose] def EFXEnvies (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : Prop :=
  ∃ g ∈ A.bundle j, V.val i (A.bundle i) < V.val i (A.bundle j \ {g})

instance instDecidableEFXEnvies (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : Decidable (EFXEnvies V A i j) :=
  inferInstanceAs (Decidable (∃ g ∈ A.bundle j, V.val i (A.bundle i) < V.val i (A.bundle j \ {g})))

omit [AddCommGroup R] [IsOrderedAddMonoid R] in
/-- Upstream `MonotoneValuation.IsEFX` holds iff no agent EFX-envies another. -/
theorem isEFX_iff_not_efxEnvies (V : MonotoneValuation n m R) (A : BundleAllocation n m) :
    V.IsEFX A ↔ ∀ i j : Fin n, ¬ EFXEnvies V A i j := by
  simp only [MonotoneValuation.IsEFX, EFXEnvies, not_exists, not_and, not_lt]

/-- Near-EFX allocation with designated unhappy agent `u` (Appendix B.2). -/
@[expose] def IsNearEFX (V : MonotoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : Prop :=
  ∀ i : Fin n, i ≠ u → ∀ j : Fin n, ¬ EFXEnvies V A i j

instance instDecidableIsNearEFX (V : MonotoneValuation n m R) (u : Fin n)
    (A : BundleAllocation n m) : Decidable (IsNearEFX V u A) :=
  inferInstanceAs (Decidable (∀ i : Fin n, i ≠ u → ∀ j : Fin n, ¬ EFXEnvies V A i j))

/-- Amount of EFX-envy from `i` to `j`: `max_{g ∈ A_j} (v_i(A_j \ {g}) - v_i(A_i))`, or
`v_i(∅) - v_i(A_i)` when `A_j = ∅`. -/
@[expose] def efxEnvyAmount (V : MonotoneValuation n m R) (A : BundleAllocation n m)
    (i j : Fin n) : R :=
  if h : (A.bundle j).Nonempty then
    ((A.bundle j).image fun g => V.val i (A.bundle j \ {g}) - V.val i (A.bundle i)).max' (h.image _)
  else
    V.val i ∅ - V.val i (A.bundle i)

omit [IsOrderedAddMonoid R] in
/-- Formula for `efxEnvyAmount` on a nonempty target bundle. -/
theorem efxEnvyAmount_of_nonempty {V : MonotoneValuation n m R} {A : BundleAllocation n m}
    {i j : Fin n} (h : (A.bundle j).Nonempty) :
    efxEnvyAmount V A i j =
      ((A.bundle j).image fun g =>
        V.val i (A.bundle j \ {g}) - V.val i (A.bundle i)).max' (h.image _) :=
  dite_eq_left h

/-- Valid EFX transfer (Appendix B.2): preserves near-EFX and does not increase `u`'s EFX-envy
toward any other agent. -/
@[expose] def IsValidEFXTransfer (V : MonotoneValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  IsNearEFX V u A ∧ IsSingleTransfer A B ∧ IsNearEFX V u B ∧
    ∀ j : Fin n, j ≠ u → efxEnvyAmount V B u j ≤ efxEnvyAmount V A u j

/-- Valid EFX exchange (Appendix B.2): preserves near-EFX and does not increase `u`'s EFX-envy
toward any other agent. -/
@[expose] def IsValidEFXExchange (V : MonotoneValuation n m R) (u : Fin n)
    (A B : BundleAllocation n m) : Prop :=
  IsNearEFX V u A ∧ IsSingleExchange A B ∧ IsNearEFX V u B ∧
    ∀ j : Fin n, j ≠ u → efxEnvyAmount V B u j ≤ efxEnvyAmount V A u j

end MixedAndEFX

end Papers.arxiv_2410_14421
