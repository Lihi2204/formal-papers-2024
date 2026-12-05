module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Dütting, Federico Fusco, Silvio
   Lattanzi, Ashkan Norouzi-Fard, Morteza Zadimoghaddam, "Consistent Submodular Maximization",
   arXiv:2405.19977, https://arxiv.org/abs/2405.19977. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19977.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tightness of the Swapping Algorithm (Appendix B)

This module formalizes Appendix B (`swap:tight`, Algorithm 4 `Swapping`, and Example `ex:swapping`)
of *Consistent Submodular Maximization* (`arXiv:2405.19977`):

1. Algorithm 4 (`Swapping`, Chakrabarti–Kale 2015) packaged as a `Cslib.Streaming.Algorithm`,
   together with its feasibility and `1`-consistency.
2. The weighted covering instance `ex:swapping` parameterized by `i ≥ 1`, `k = 2^i`, and
   `δ ∈ (0, 1)`, proving that `Swapping` outputs the layer-`(i - 1)` singletons of value
   `k * 2^(i - 1)`, while the optimal solution `S^\star` achieves value at least
   `k * (2^(i + 1) - 1) - k * δ - i * 2^i`, yielding approximation ratio
   `f(S^\star) / f(S) ≥ 4 - (2 / 2^i) * (δ + 1 + i) ≥ 4 - ε`.

## Main definitions

* `Papers.arxiv_2405_19977.SwappingState`, `Papers.arxiv_2405_19977.swappingStep`,
  `Papers.arxiv_2405_19977.swappingAlg`: Algorithm 4 (`Swapping`).
* `Papers.arxiv_2405_19977.swappingExWeight`, `Papers.arxiv_2405_19977.swappingExObj`,
  `Papers.arxiv_2405_19977.swappingExStream`, `Papers.arxiv_2405_19977.swappingExOptSet`:
  the hard weighted covering instance from Example `ex:swapping`.

## Main results

* `Papers.arxiv_2405_19977.swapping_feasible`,
  `Papers.arxiv_2405_19977.swapping_consistent`: feasibility and `1`-consistency of `Swapping`.
* `Papers.arxiv_2405_19977.swapping_on_swappingEx_eq`,
  `Papers.arxiv_2405_19977.swappingEx_alg_value`: exact output and objective value `k * 2^(i-1)`.
* `Papers.arxiv_2405_19977.swappingEx_opt_value_ge`,
  `Papers.arxiv_2405_19977.swappingEx_ratio_ge`,
  `Papers.arxiv_2405_19977.swapping_tight`: exact `4 - (2 / 2^i) * (δ + 1 + i)` and `4 - ε`
  tightness bounds.
-/

public section

namespace Papers.arxiv_2405_19977

open Cslib.Algorithms.Lean.Submodular

/-! ## Algorithm 4: `Swapping` (`swap:tight`) -/

/-- State of the `Swapping` algorithm: current feasible set `S` and stored arrival marginal
weights `w(y)` for elements `y ∈ S`. -/
@[ext] structure SwappingState (α : Type*) where
  /-- Current maintained solution `S`. -/
  solution : Finset α
  /-- Stored arrival marginal weight `w(y)` for each element `y`. -/
  storedWeight : α → ℝ

/-- Single arrival step of Algorithm 4 (`Swapping`). -/
noncomputable def swappingStep {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ)
    (st : SwappingState α) (e : α) : SwappingState α := by
  classical
  let w_e := marginalGain f st.solution e
  exact
    if st.solution.card < k then
      ⟨insert e st.solution, Function.update st.storedWeight e w_e⟩
    else if hne : st.solution.Nonempty then
      let s_e := (st.solution.exists_min_image st.storedWeight hne).choose
      if 2 * st.storedWeight s_e ≤ w_e then
        ⟨insert e (st.solution.erase s_e), Function.update st.storedWeight e w_e⟩
      else
        st
    else
      st

/-- Algorithm 4 (`Swapping`) packaged as a deterministic `Cslib.Streaming.Algorithm`. -/
noncomputable def swappingAlg {α : Type*} [DecidableEq α] (f : Finset α → ℝ) (k : ℕ) :
    Cslib.Streaming.Algorithm (SwappingState α) α (Finset α) where
  init := ⟨∅, fun _ ↦ 0⟩
  update := swappingStep f k
  output st := st.solution

section SwappingBasic

variable {α : Type*} [DecidableEq α]

private theorem swappingStep_subset (f : Finset α → ℝ) (k : ℕ) (st : SwappingState α) (e : α) :
    (swappingStep f k st e).solution ⊆ insert e st.solution := by
  classical
  unfold swappingStep
  dsimp only
  split_ifs
  · exact Finset.Subset.refl _
  · exact Finset.insert_subset_insert e (Finset.erase_subset _ _)
  · exact Finset.subset_insert e _
  · exact Finset.subset_insert e _

/-- `Swapping` adds at most one new element to its solution per insertion (`1`-consistency). -/
theorem swapping_stepConsistent (f : Finset α → ℝ) (k : ℕ) :
    IsStepConsistent 1 (swappingAlg f k).run := by
  refine isStepConsistent_of_forall fun s e ↦ ?_
  have hrun : (swappingAlg f k).run (s ++ [e]) =
      (swappingStep f k ((swappingAlg f k).state s) e).solution := by
    simp only [Cslib.Streaming.Algorithm.run, Cslib.Streaming.Algorithm.state_append,
      Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil,
      swappingAlg]
  rw [hrun]
  have hsub : (swappingStep f k ((swappingAlg f k).state s) e).solution \
      (swappingAlg f k).run s ⊆ {e} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.mp hx
    rcases Finset.mem_insert.mp (swappingStep_subset f k _ e hx1) with rfl | hxold
    · exact Finset.mem_singleton_self x
    · exact (hx2 hxold).elim
  calc
    ((swappingStep f k ((swappingAlg f k).state s) e).solution \ (swappingAlg f k).run s).card
        ≤ ({e} : Finset α).card := Finset.card_le_card hsub
    _ = 1 := Finset.card_singleton e

/-- `Swapping` is `1`-consistent on every stream. -/
theorem swapping_consistent (f : Finset α → ℝ) (k : ℕ) (stream : List α) :
    IsConsistentOn 1 (swappingAlg f k).run stream :=
  (swapping_stepConsistent f k).isConsistentOn stream

private theorem swappingStep_feasible (f : Finset α → ℝ) {k : ℕ} {V : Finset α}
    {st : SwappingState α} (h : IsFeasibleOn k V st.solution) (e : α) :
    IsFeasibleOn k (insert e V) (swappingStep f k st e).solution := by
  classical
  refine ⟨(swappingStep_subset f k st e).trans (Finset.insert_subset_insert e h.subset), ?_⟩
  unfold swappingStep
  dsimp only
  split_ifs with hlt hne hswap
  · exact (Finset.card_insert_le e st.solution).trans hlt
  · have hmem := (st.solution.exists_min_image st.storedWeight hne).choose_spec.1
    have hcard_pos : 0 < st.solution.card := Finset.card_pos.mpr hne
    calc
      (insert e (st.solution.erase _)).card
          ≤ (st.solution.erase _).card + 1 := Finset.card_insert_le _ _
      _ = st.solution.card - 1 + 1 := by rw [Finset.card_erase_of_mem hmem]
      _ ≤ k := by have := h.card_le; omega
  · exact h.card_le
  · exact h.card_le

/-- `Swapping` maintains a feasible solution at every prefix of every stream. -/
theorem swapping_feasible (f : Finset α → ℝ) (k : ℕ) (stream : List α) :
    IsOnlineFeasible k (swappingAlg f k).run stream := by
  have hstate : ∀ s : List α, IsFeasibleOn k s.toFinset ((swappingAlg f k).state s).solution := by
    intro s
    induction s using List.reverseRecOn with
    | nil =>
      refine ⟨Finset.Subset.refl ∅, Nat.zero_le k⟩
    | append_singleton s e ih =>
      have htoFin : (s ++ [e]).toFinset = insert e s.toFinset := by ext x; simp
      rw [htoFin, Cslib.Streaming.Algorithm.state_append,
        Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
      exact swappingStep_feasible f ih e
  exact isOnlineFeasible_of_forall fun t _ ↦ hstate (stream.take t)

end SwappingBasic

/-! ## Weighted covering hard instance (`ex:swapping`) -/

/-- Item weights in Example `ex:swapping`: `w(j, ℓ) = 2^j` for `j < i` and `2^i - δ` for `j = i`. -/
def swappingExWeight (i : ℕ) (δ : ℝ) (p : Fin (i + 1) × Fin (2 ^ i)) : ℝ :=
  if p.1.val < i then (2 : ℝ) ^ p.1.val else (2 : ℝ) ^ i - δ

/-- Weighted covering objective `f` for Example `ex:swapping`. -/
def swappingExObj (i : ℕ) (δ : ℝ) :
    Finset (Finset (Fin (i + 1) × Fin (2 ^ i))) → ℝ :=
  weightedCoverage id (swappingExWeight i δ)

/-- Bundle `E^j = {(j, ℓ) | ℓ ∈ Fin (2^i)}` in Example `ex:swapping`. -/
def swappingExBundle (i : ℕ) (j : Fin (i + 1)) : Finset (Fin (i + 1) × Fin (2 ^ i)) :=
  Finset.univ.image (fun ℓ : Fin (2 ^ i) ↦ (j, ℓ))

/-- Stream of all `2^i` singletons from layer `j`. -/
def swappingExLayer (i : ℕ) (j : Fin (i + 1)) :
    List (Finset (Fin (i + 1) × Fin (2 ^ i))) :=
  (List.finRange (2 ^ i)).map (fun ℓ ↦ {(j, ℓ)})

/-- Set of all `2^i` singletons from layer `j`. -/
def swappingExLayerSet (i : ℕ) (j : Fin (i + 1)) :
    Finset (Finset (Fin (i + 1) × Fin (2 ^ i))) :=
  Finset.univ.image (fun ℓ : Fin (2 ^ i) ↦ {(j, ℓ)})

/-- Subsequence `π^j = [{(j, 0)}, ..., {(j, k-1)}, E^j]` for `j < i`. -/
def swappingExStage (i : ℕ) (j : Fin i) :
    List (Finset (Fin (i + 1) × Fin (2 ^ i))) :=
  swappingExLayer i j.castSucc ++ [swappingExBundle i j.castSucc]

/-- Full stream `π = π^0 ++ ... ++ π^{i-1} ++ π^i` of Example `ex:swapping`. -/
def swappingExStream (i : ℕ) : List (Finset (Fin (i + 1) × Fin (2 ^ i))) :=
  (List.finRange i).flatMap (swappingExStage i) ++ swappingExLayer i (Fin.last i)

/-- The optimal comparison solution `S^\star` consisting of the `i` bundles `E^0, ..., E^{i-1}`
and the first `2^i - i` singletons from layer `i`. -/
def swappingExOptSet (i : ℕ) : Finset (Finset (Fin (i + 1) × Fin (2 ^ i))) :=
  (Finset.univ.image (fun j : Fin i ↦ swappingExBundle i j.castSucc)) ∪
    ((Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < 2 ^ i - i)).image
      (fun ℓ ↦ {(Fin.last i, ℓ)}))

section SwappingExProofs

private theorem swappingExWeight_nonneg {i : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1)
    (p : Fin (i + 1) × Fin (2 ^ i)) : 0 ≤ swappingExWeight i δ p := by
  unfold swappingExWeight
  split_ifs
  · positivity
  · have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
    linarith

/-- `swappingExObj` is normalized (`f ∅ = 0`). -/
@[simp] theorem swappingExObj_empty (i : ℕ) (δ : ℝ) : swappingExObj i δ ∅ = 0 :=
  weightedCoverage_empty id (swappingExWeight i δ)

/-- `swappingExObj` is monotone for `δ ≤ 1`. -/
theorem monotone_swappingExObj {i : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1) :
    Monotone (swappingExObj i δ) :=
  monotone_weightedCoverage id (swappingExWeight_nonneg hδ1)

/-- `swappingExObj` is submodular for `δ ≤ 1`. -/
theorem isSubmodular_swappingExObj {i : ℕ} {δ : ℝ} (hδ1 : δ ≤ 1) :
    IsSubmodular (swappingExObj i δ) :=
  isSubmodular_weightedCoverage id (swappingExWeight_nonneg hδ1)

private theorem marginalGain_swappingEx_disjoint {i : ℕ} {δ : ℝ}
    {S : Finset (Finset (Fin (i + 1) × Fin (2 ^ i)))} {p : Fin (i + 1) × Fin (2 ^ i)}
    (hp : p ∉ S.biUnion id) :
    marginalGain (swappingExObj i δ) S {p} = swappingExWeight i δ p := by
  simp only [marginalGain, swappingExObj, weightedCoverage]
  have hbi : (insert ({p} : Finset (Fin (i + 1) × Fin (2 ^ i))) S).biUnion id =
      insert p (S.biUnion id) := by
    ext q
    simp
  rw [hbi, Finset.sum_insert hp, add_sub_cancel_right]

private theorem marginalGain_swappingEx_subset {i : ℕ} {δ : ℝ}
    {S : Finset (Finset (Fin (i + 1) × Fin (2 ^ i)))}
    {B : Finset (Fin (i + 1) × Fin (2 ^ i))} (hB : B ⊆ S.biUnion id) :
    marginalGain (swappingExObj i δ) S B = 0 := by
  simp only [marginalGain, swappingExObj, weightedCoverage]
  have hbi : (insert B S).biUnion id = S.biUnion id := by
    ext q
    simp only [Finset.mem_biUnion, Finset.mem_insert, id_eq]
    constructor
    · rintro ⟨X, rfl | hXS, hqX⟩
      · exact Finset.mem_biUnion.mp (hB hqX)
      · exact ⟨X, hXS, hqX⟩
    · rintro ⟨X, hXS, hqX⟩
      exact ⟨X, Or.inr hXS, hqX⟩
  rw [hbi, sub_self]

private theorem layerSet_biUnion (i : ℕ) (j : Fin (i + 1)) :
    (swappingExLayerSet i j).biUnion id = swappingExBundle i j := by
  ext ⟨j', ℓ⟩
  simp only [swappingExLayerSet, swappingExBundle, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and, id_eq]
  constructor
  · rintro ⟨_, ⟨ℓ', rfl⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp h)
    exact ⟨ℓ, rfl⟩
  · rintro ⟨ℓ', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨{(j, ℓ')}, ⟨ℓ', rfl⟩, Finset.mem_singleton_self _⟩

private theorem layerSet_card (i : ℕ) (j : Fin (i + 1)) :
    (swappingExLayerSet i j).card = 2 ^ i := by
  rw [swappingExLayerSet, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact (Prod.mk.inj (Finset.singleton_injective hab)).2

private theorem swapping_layer0_prefix (i : ℕ) (δ : ℝ) (hi : 1 ≤ i) :
    ∀ m ≤ 2 ^ i,
      let st := (swappingAlg (swappingExObj i δ) (2 ^ i)).state
        ((swappingExLayer i ⟨0, by omega⟩).take m)
      st.solution =
        (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < m)).image
          (fun ℓ ↦ {((⟨0, by omega⟩ : Fin (i + 1)), ℓ)}) ∧
      ∀ x ∈ st.solution, st.storedWeight x = 1 := by
  intro m hm
  induction m with
  | zero =>
    simp [swappingAlg, Cslib.Streaming.Algorithm.state]
  | succ m ih =>
    have hmlt : m < 2 ^ i := by omega
    have ⟨hsol, hw⟩ := ih (by omega)
    let j0 : Fin (i + 1) := ⟨0, by omega⟩
    let ℓm : Fin (2 ^ i) := ⟨m, hmlt⟩
    have hlen : (swappingExLayer i j0).length = 2 ^ i := by
      simp [swappingExLayer]
    have hget : (swappingExLayer i j0)[m]'(by omega) = {(j0, ℓm)} := by
      simp [swappingExLayer, ℓm]
    have htake : (swappingExLayer i j0).take (m + 1) =
        (swappingExLayer i j0).take m ++ [{(j0, ℓm)}] := by
      have hm_len : m < (swappingExLayer i j0).length := by omega
      rw [List.take_add_one, List.getElem?_eq_getElem hm_len, Option.toList_some, hget]
    set stPrev := (swappingAlg (swappingExObj i δ) (2 ^ i)).state
      ((swappingExLayer i j0).take m)
    have hcard_prev : stPrev.solution.card = m := by
      rw [hsol, Finset.card_image_of_injective]
      · have hfilt : (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < m)).card = m := by
          have hbij : (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < m)) =
              (Finset.range m).attach.image
                (fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hmlt⟩) := by
            ext ℓ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach]
            constructor
            · intro hlt
              exact ⟨⟨ℓ.val, Finset.mem_range.mpr hlt⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩
              exact Finset.mem_range.mp hv
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab
            exact Subtype.ext (congrArg Fin.val hab)
        exact hfilt
      · intro a b hab
        exact (Prod.mk.inj (Finset.singleton_injective hab)).2
    have hnotmem : (j0, ℓm) ∉ stPrev.solution.biUnion id := by
      intro hmem
      obtain ⟨s, hs, hps⟩ := Finset.mem_biUnion.mp hmem
      rw [hsol] at hs
      obtain ⟨ℓ', hℓ', rfl⟩ := Finset.mem_image.mp hs
      have hlt' : ℓ'.val < m := (Finset.mem_filter.mp hℓ').2
      have heq := (Prod.mk.inj (Finset.mem_singleton.mp hps)).2
      have : ℓm.val = ℓ'.val := congrArg Fin.val heq
      simp only [ℓm] at this
      omega
    have hmg : marginalGain (swappingExObj i δ) stPrev.solution {(j0, ℓm)} = 1 := by
      rw [marginalGain_swappingEx_disjoint hnotmem]
      have h0i : 0 < i := by omega
      simp [swappingExWeight, j0, h0i]
    have hstep_eq : (swappingAlg (swappingExObj i δ) (2 ^ i)).state
        ((swappingExLayer i j0).take (m + 1)) =
        swappingStep (swappingExObj i δ) (2 ^ i) stPrev {(j0, ℓm)} := by
      rw [htake, Cslib.Streaming.Algorithm.state_append,
        Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
      rfl
    have hlt_card : stPrev.solution.card < 2 ^ i := by omega
    have hstep_simp : swappingStep (swappingExObj i δ) (2 ^ i) stPrev {(j0, ℓm)} =
        ⟨insert {(j0, ℓm)} stPrev.solution,
          Function.update stPrev.storedWeight {(j0, ℓm)} 1⟩ := by
      unfold swappingStep
      dsimp only
      simp only [hlt_card, ↓reduceIte, hmg]
    dsimp only
    rw [hstep_eq, hstep_simp]
    refine ⟨?_, ?_⟩
    · rw [hsol]
      ext s
      simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (rfl | ⟨ℓ', hℓ', rfl⟩)
        · exact ⟨ℓm, by simp [ℓm], rfl⟩
        · exact ⟨ℓ', by omega, rfl⟩
      · rintro ⟨ℓ', hℓ', rfl⟩
        by_cases hEq : ℓ'.val = m
        · exact Or.inl (by congr 1; exact Prod.ext rfl (Fin.ext (by simp [ℓm, hEq])))
        · exact Or.inr ⟨ℓ', by omega, rfl⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxold
      · simp
      · have hne : x ≠ {(j0, ℓm)} := by
          intro h
          subst h
          exact hnotmem (Finset.mem_biUnion.mpr ⟨_, hxold, Finset.mem_singleton_self _⟩)
        dsimp only
        rw [Function.update_of_ne hne]
        exact hw x hxold

private theorem swapping_bundle_unchanged {i : ℕ} {δ : ℝ} {j : Fin i}
    {st : SwappingState (Finset (Fin (i + 1) × Fin (2 ^ i)))}
    (hsol : st.solution = swappingExLayerSet i j.castSucc)
    (hw : ∀ x ∈ st.solution, st.storedWeight x = (2 : ℝ) ^ j.val) :
    swappingStep (swappingExObj i δ) (2 ^ i) st (swappingExBundle i j.castSucc) = st := by
  classical
  have hcard : ¬ st.solution.card < 2 ^ i := by
    rw [hsol, layerSet_card]
    exact lt_irrefl _
  have hne : st.solution.Nonempty := by
    rw [hsol]
    exact ⟨{(j.castSucc, ⟨0, pow_pos (by norm_num) i⟩)},
      Finset.mem_image.mpr ⟨⟨0, pow_pos (by norm_num) i⟩, Finset.mem_univ _, rfl⟩⟩
  have hmg0 : marginalGain (swappingExObj i δ) st.solution (swappingExBundle i j.castSucc) = 0 := by
    apply marginalGain_swappingEx_subset
    rw [hsol, layerSet_biUnion]
  have hmin_mem := (st.solution.exists_min_image st.storedWeight hne).choose_spec.1
  have hmin_val : st.storedWeight (st.solution.exists_min_image st.storedWeight hne).choose =
      (2 : ℝ) ^ j.val := hw _ hmin_mem
  have hnot_swap : ¬ (2 * st.storedWeight
      (st.solution.exists_min_image st.storedWeight hne).choose ≤
      marginalGain (swappingExObj i δ) st.solution (swappingExBundle i j.castSucc)) := by
    rw [hmin_val, hmg0]
    have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ j.val := by positivity
    linarith
  unfold swappingStep
  dsimp only
  simp only [hcard, hne, hnot_swap, ↓reduceIte, ↓reduceDIte]

private theorem swapping_transition_layer {i : ℕ} {δ : ℝ} {j : ℕ} (hj : j + 1 < i)
    {st₀ : SwappingState (Finset (Fin (i + 1) × Fin (2 ^ i)))}
    (hsol₀ : st₀.solution = swappingExLayerSet i ⟨j, by omega⟩)
    (hw₀ : ∀ x ∈ st₀.solution, st₀.storedWeight x = (2 : ℝ) ^ j) :
    let st₁ := (swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom st₀
      (swappingExLayer i ⟨j + 1, by omega⟩)
    st₁.solution = swappingExLayerSet i ⟨j + 1, by omega⟩ ∧
      ∀ x ∈ st₁.solution, st₁.storedWeight x = (2 : ℝ) ^ (j + 1) := by
  let jOld : Fin (i + 1) := ⟨j, by omega⟩
  let jNew : Fin (i + 1) := ⟨j + 1, by omega⟩
  have hjne : jOld ≠ jNew := by
    intro h
    have := congrArg Fin.val h
    simp only [jOld, jNew] at this
    omega
  have hinv : ∀ m ≤ 2 ^ i,
      let st := (swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom st₀
        ((swappingExLayer i jNew).take m)
      ∃ remOld ⊆ swappingExLayerSet i jOld,
        remOld.card = 2 ^ i - m ∧
        st.solution =
          ((Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < m)).image
            (fun ℓ ↦ {(jNew, ℓ)})) ∪ remOld ∧
        (∀ x ∈ (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < m)).image
            (fun ℓ ↦ {(jNew, ℓ)}), st.storedWeight x = (2 : ℝ) ^ (j + 1)) ∧
        (∀ x ∈ remOld, st.storedWeight x = (2 : ℝ) ^ j) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨swappingExLayerSet i jOld, Finset.Subset.refl _, ?_, ?_, ?_, ?_⟩
      · rw [layerSet_card]; omega
      · simp [Cslib.Streaming.Algorithm.stateFrom_nil, hsol₀, jOld]
      · simp
      · intro x hx
        simp only [List.take_zero, Cslib.Streaming.Algorithm.stateFrom_nil]
        exact hw₀ x (hsol₀ ▸ hx)
    | succ m ih =>
      classical
      have hmlt : m < 2 ^ i := by omega
      obtain ⟨remOld, hrem_sub, hrem_card, hsol_prev, hw_new, hw_old⟩ := ih (by omega)
      set newPref : Finset (Finset (Fin (i + 1) × Fin (2 ^ i))) :=
        (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < m)).image (fun ℓ ↦ {(jNew, ℓ)})
      set stPrev := (swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom st₀
        ((swappingExLayer i jNew).take m)
      let ℓm : Fin (2 ^ i) := ⟨m, hmlt⟩
      have hdisj : Disjoint newPref remOld := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        obtain ⟨ℓ1, _, rfl⟩ := Finset.mem_image.mp hs1
        obtain ⟨ℓ2, _, hEq⟩ := Finset.mem_image.mp (hrem_sub hs2)
        have := (Prod.mk.inj (Finset.singleton_injective hEq)).1
        exact hjne this
      have hnew_card : newPref.card = m := by
        rw [Finset.card_image_of_injective]
        · have hbij : (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < m)) =
              (Finset.range m).attach.image
                (fun x ↦ ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hmlt⟩) := by
            ext ℓ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach]
            constructor
            · intro hlt; exact ⟨⟨ℓ.val, Finset.mem_range.mpr hlt⟩, rfl⟩
            · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
          rw [hbij, Finset.card_image_of_injective]
          · simp
          · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
        · intro a b hab; exact (Prod.mk.inj (Finset.singleton_injective hab)).2
      have hcard_prev : stPrev.solution.card = 2 ^ i := by
        rw [hsol_prev, Finset.card_union_of_disjoint hdisj, hnew_card, hrem_card]
        exact Nat.add_sub_of_le (Nat.le_of_lt hmlt)
      have hrem_ne : remOld.Nonempty := Finset.card_pos.mp (by omega)
      have hst_ne : stPrev.solution.Nonempty := by
        obtain ⟨y, hy⟩ := hrem_ne
        exact ⟨y, hsol_prev ▸ Finset.mem_union_right _ hy⟩
      let s_e := (stPrev.solution.exists_min_image stPrev.storedWeight hst_ne).choose
      have hs_e_mem : s_e ∈ stPrev.solution :=
        (stPrev.solution.exists_min_image stPrev.storedWeight hst_ne).choose_spec.1
      have hs_e_min : ∀ y ∈ stPrev.solution, stPrev.storedWeight s_e ≤ stPrev.storedWeight y :=
        (stPrev.solution.exists_min_image stPrev.storedWeight hst_ne).choose_spec.2
      have hs_e_in_rem : s_e ∈ remOld := by
        rw [hsol_prev] at hs_e_mem
        rcases Finset.mem_union.mp hs_e_mem with hs_new | hs_rem
        · exfalso
          obtain ⟨y, hy⟩ := hrem_ne
          have hle := hs_e_min y (hsol_prev ▸ Finset.mem_union_right _ hy)
          rw [hw_new s_e hs_new, hw_old y hy, pow_succ] at hle
          have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          linarith
        · exact hs_rem
      have hs_e_wt : stPrev.storedWeight s_e = (2 : ℝ) ^ j := hw_old s_e hs_e_in_rem
      have hnotmem : (jNew, ℓm) ∉ stPrev.solution.biUnion id := by
        intro hmem
        obtain ⟨s, hs, hps⟩ := Finset.mem_biUnion.mp hmem
        rw [hsol_prev] at hs
        rcases Finset.mem_union.mp hs with hs_new | hs_rem
        · obtain ⟨ℓ', hℓ', rfl⟩ := Finset.mem_image.mp hs_new
          have hlt' : ℓ'.val < m := (Finset.mem_filter.mp hℓ').2
          have heq := (Prod.mk.inj (Finset.mem_singleton.mp hps)).2
          have : ℓm.val = ℓ'.val := congrArg Fin.val heq
          simp only [ℓm] at this
          omega
        · obtain ⟨ℓ', _, rfl⟩ := Finset.mem_image.mp (hrem_sub hs_rem)
          have heq := (Prod.mk.inj (Finset.mem_singleton.mp hps)).1
          exact hjne heq.symm
      have hmg : marginalGain (swappingExObj i δ) stPrev.solution {(jNew, ℓm)} =
          (2 : ℝ) ^ (j + 1) := by
        rw [marginalGain_swappingEx_disjoint hnotmem]
        simp [swappingExWeight, jNew, hj]
      have hswap_cond : 2 * stPrev.storedWeight s_e ≤
          marginalGain (swappingExObj i δ) stPrev.solution {(jNew, ℓm)} := by
        rw [hs_e_wt, hmg, pow_succ]
        linarith
      have hget :
          (swappingExLayer i jNew)[m]'(by simp [swappingExLayer]; omega) = {(jNew, ℓm)} := by
        simp [swappingExLayer, ℓm]
      have htake : (swappingExLayer i jNew).take (m + 1) =
          (swappingExLayer i jNew).take m ++ [{(jNew, ℓm)}] := by
        rw [List.take_add_one,
          List.getElem?_eq_getElem (by simp [swappingExLayer]; omega),
          Option.toList_some, hget]
      have hnext_eq : (swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom st₀
          ((swappingExLayer i jNew).take (m + 1)) =
          swappingStep (swappingExObj i δ) (2 ^ i) stPrev {(jNew, ℓm)} := by
        rw [htake, Cslib.Streaming.Algorithm.stateFrom_append,
          Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
        rfl
      have hnot_lt : ¬ stPrev.solution.card < 2 ^ i := by omega
      have hstep_eq : swappingStep (swappingExObj i δ) (2 ^ i) stPrev {(jNew, ℓm)} =
          ⟨insert {(jNew, ℓm)} (stPrev.solution.erase s_e),
            Function.update stPrev.storedWeight {(jNew, ℓm)} ((2 : ℝ) ^ (j + 1))⟩ := by
        unfold swappingStep
        dsimp only
        simp only [hnot_lt, hst_ne, ↓reduceIte, ↓reduceDIte, hmg]
        have hcond' : 2 * stPrev.storedWeight
            (stPrev.solution.exists_min_image stPrev.storedWeight hst_ne).choose ≤
            (2 : ℝ) ^ (j + 1) := hmg ▸ hswap_cond
        simp only [hcond', ↓reduceIte]
        rfl
      refine ⟨remOld.erase s_e, (Finset.erase_subset s_e remOld).trans hrem_sub, ?_, ?_, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hs_e_in_rem, hrem_card]; omega
      · rw [hnext_eq, hstep_eq, hsol_prev]
        have hs_not_new : s_e ∉ newPref := Finset.disjoint_right.mp hdisj hs_e_in_rem
        ext x
        simp only [newPref, Finset.mem_insert, Finset.mem_erase, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | ⟨hne, ⟨ℓ', hℓ', rfl⟩ | hrem⟩)
          · exact Or.inl ⟨ℓm, by simp [ℓm], rfl⟩
          · exact Or.inl ⟨ℓ', by omega, rfl⟩
          · exact Or.inr ⟨hne, hrem⟩
        · rintro (⟨ℓ', hℓ', rfl⟩ | ⟨hne, hrem⟩)
          · by_cases hEq : ℓ'.val = m
            · exact Or.inl (by congr 1; exact Prod.ext rfl (Fin.ext (by simp [ℓm, hEq])))
            · refine Or.inr ⟨?_, Or.inl ⟨ℓ', by omega, rfl⟩⟩
              intro h
              exact hs_not_new (h ▸ Finset.mem_image.mpr
                ⟨ℓ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
          · exact Or.inr ⟨hne, Or.inr hrem⟩
      · intro x hx
        rw [hnext_eq, hstep_eq]
        dsimp only
        by_cases hxeq : x = {(jNew, ℓm)}
        · simp [hxeq]
        · rw [Function.update_of_ne hxeq]
          obtain ⟨ℓ', hℓ', rfl⟩ := Finset.mem_image.mp hx
          have hlt' : ℓ'.val < m + 1 := (Finset.mem_filter.mp hℓ').2
          have hne_m : ℓ'.val ≠ m := by
            intro h
            exact hxeq (by congr 1; exact Prod.ext rfl (Fin.ext (by simp [ℓm, h])))
          exact hw_new _ (Finset.mem_image.mpr
            ⟨ℓ', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, rfl⟩)
      · intro x hx
        rw [hnext_eq, hstep_eq]
        dsimp only
        have hxrem : x ∈ remOld := (Finset.mem_erase.mp hx).2
        have hne : x ≠ {(jNew, ℓm)} := by
          intro h
          subst h
          exact hnotmem (Finset.mem_biUnion.mpr
            ⟨_, hsol_prev ▸ Finset.mem_union_right _ hxrem, Finset.mem_singleton_self _⟩)
        rw [Function.update_of_ne hne]
        exact hw_old x hxrem
  obtain ⟨remOld, _, hrem_card, hsol, hw_new, _⟩ := hinv (2 ^ i) le_rfl
  have htake_all : (swappingExLayer i jNew).take (2 ^ i) = swappingExLayer i jNew :=
    List.take_of_length_le (by simp [swappingExLayer])
  have hrem_empty : remOld = ∅ := Finset.card_eq_zero.mp (by omega)
  have hfilt_all : Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < 2 ^ i) = Finset.univ := by
    ext ℓ; simp
  rw [htake_all, hrem_empty, Finset.union_empty, hfilt_all] at hsol
  rw [htake_all, hfilt_all] at hw_new
  exact ⟨hsol, fun x hx ↦ hw_new x (hsol ▸ hx)⟩

private theorem swapping_last_layer_unchanged {i : ℕ} {δ : ℝ} (hi : 1 ≤ i) (hδ0 : 0 < δ)
    {st₀ : SwappingState (Finset (Fin (i + 1) × Fin (2 ^ i)))}
    (hsol₀ : st₀.solution = swappingExLayerSet i ⟨i - 1, by omega⟩)
    (hw₀ : ∀ x ∈ st₀.solution, st₀.storedWeight x = (2 : ℝ) ^ (i - 1)) :
    (swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom st₀
      (swappingExLayer i (Fin.last i)) = st₀ := by
  let jOld : Fin (i + 1) := ⟨i - 1, by omega⟩
  have hstep_each : ∀ ℓ : Fin (2 ^ i),
      swappingStep (swappingExObj i δ) (2 ^ i) st₀ {(Fin.last i, ℓ)} = st₀ := by
    classical
    intro ℓ
    have hcard : ¬ st₀.solution.card < 2 ^ i := by
      rw [hsol₀, layerSet_card]; exact lt_irrefl _
    have hne : st₀.solution.Nonempty := by
      rw [hsol₀]
      exact ⟨{(jOld, ⟨0, pow_pos (by norm_num) i⟩)},
        Finset.mem_image.mpr ⟨⟨0, pow_pos (by norm_num) i⟩, Finset.mem_univ _, rfl⟩⟩
    have hnotmem : (Fin.last i, ℓ) ∉ st₀.solution.biUnion id := by
      rw [hsol₀, layerSet_biUnion]
      intro hmem
      obtain ⟨ℓ', _, hEq⟩ := Finset.mem_image.mp hmem
      have := congrArg Fin.val (Prod.mk.inj hEq).1
      simp only [Fin.val_last] at this
      omega
    have hmg : marginalGain (swappingExObj i δ) st₀.solution {(Fin.last i, ℓ)} =
        (2 : ℝ) ^ i - δ := by
      rw [marginalGain_swappingEx_disjoint hnotmem]
      simp [swappingExWeight]
    have hmin_mem := (st₀.solution.exists_min_image st₀.storedWeight hne).choose_spec.1
    have hmin_val : st₀.storedWeight
        (st₀.solution.exists_min_image st₀.storedWeight hne).choose = (2 : ℝ) ^ (i - 1) :=
      hw₀ _ hmin_mem
    have hpow : 2 * (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ i := by
      rw [← pow_succ', Nat.sub_add_cancel hi]
    have hnot_swap : ¬ (2 * st₀.storedWeight
        (st₀.solution.exists_min_image st₀.storedWeight hne).choose ≤
        marginalGain (swappingExObj i δ) st₀.solution {(Fin.last i, ℓ)}) := by
      rw [hmin_val, hpow, hmg]
      linarith
    unfold swappingStep
    dsimp only
    simp only [hcard, hne, hnot_swap, ↓reduceIte, ↓reduceDIte]
  have hfold : ∀ L : List (Fin (2 ^ i)),
      (swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom st₀
        (L.map (fun ℓ ↦ {(Fin.last i, ℓ)})) = st₀ := by
    intro L
    induction L with
    | nil => rfl
    | cons ℓ rest ih =>
      simp only [List.map_cons, Cslib.Streaming.Algorithm.stateFrom_cons]
      change (swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom
        (swappingStep (swappingExObj i δ) (2 ^ i) st₀ {(Fin.last i, ℓ)})
        (rest.map (fun ℓ ↦ {(Fin.last i, ℓ)})) = st₀
      rw [hstep_each ℓ]
      exact ih
  exact hfold (List.finRange (2 ^ i))

/-- Exact output of Algorithm 4 (`Swapping`) on the hard instance `ex:swapping`:
`S = {{(i - 1, ℓ)} | ℓ ∈ Fin (2^i)}`. -/
theorem swapping_on_swappingEx_eq {i : ℕ} (hi : 1 ≤ i) {δ : ℝ} (hδ0 : 0 < δ) :
    (swappingAlg (swappingExObj i δ) (2 ^ i)).run (swappingExStream i) =
      swappingExLayerSet i ⟨i - 1, by omega⟩ := by
  have hstages : ∀ (m : ℕ) (_hm1 : 1 ≤ m) (hmi : m ≤ i),
      let st := (swappingAlg (swappingExObj i δ) (2 ^ i)).state
        (((List.finRange i).take m).flatMap (swappingExStage i))
      st.solution = swappingExLayerSet i ⟨m - 1, by omega⟩ ∧
        ∀ x ∈ st.solution, st.storedWeight x = (2 : ℝ) ^ (m - 1) := by
    intro m hm1 hmi
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have htake1 : (List.finRange i).take 1 = [⟨0, by omega⟩] := by
          cases i with
          | zero => omega
          | succ n => simp [List.finRange_succ]
        dsimp only
        rw [htake1, List.flatMap_singleton, swappingExStage,
          Cslib.Streaming.Algorithm.state_append, Cslib.Streaming.Algorithm.stateFrom_cons,
          Cslib.Streaming.Algorithm.stateFrom_nil]
        have h0 := swapping_layer0_prefix i δ hi (2 ^ i) le_rfl
        have htake_all : (swappingExLayer i ⟨0, by omega⟩).take (2 ^ i) =
            swappingExLayer i ⟨0, by omega⟩ :=
          List.take_of_length_le (by simp [swappingExLayer])
        have hfilt_all :
            Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < 2 ^ i) = Finset.univ := by
          ext ℓ; simp
        rw [htake_all, hfilt_all] at h0
        have hbun : (swappingAlg (swappingExObj i δ) (2 ^ i)).update
            ((swappingAlg (swappingExObj i δ) (2 ^ i)).state
              (swappingExLayer i (⟨0, by omega⟩ : Fin i).castSucc))
            (swappingExBundle i (⟨0, by omega⟩ : Fin i).castSucc) =
            (swappingAlg (swappingExObj i δ) (2 ^ i)).state
              (swappingExLayer i (⟨0, by omega⟩ : Fin i).castSucc) :=
          swapping_bundle_unchanged (j := ⟨0, by omega⟩) (δ := δ) h0.1 (by simpa using h0.2)
        rw [hbun]
        simpa [swappingExLayerSet] using h0
      · have hm1' : 1 ≤ m := by omega
        obtain ⟨hsol_prev, hw_prev⟩ := ih hm1' (by omega)
        have htake_succ : (List.finRange i).take (m + 1) =
            (List.finRange i).take m ++ [⟨m, by omega⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some]
          simp
        dsimp only
        rw [htake_succ, List.flatMap_append, List.flatMap_singleton, swappingExStage,
          ← List.append_assoc, Cslib.Streaming.Algorithm.state_append,
          Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil,
          Cslib.Streaming.Algorithm.state_append]
        have hj_eq : (m - 1) + 1 = m := by omega
        have htrans := swapping_transition_layer (δ := δ) (j := m - 1) (by omega) hsol_prev hw_prev
        have hfin_eq :
            (⟨m - 1 + 1, by omega⟩ : Fin (i + 1)) = (⟨m, by omega⟩ : Fin i).castSucc := by
          apply Fin.ext; simp [hj_eq]
        rw [hfin_eq, hj_eq] at htrans
        have hbun : (swappingAlg (swappingExObj i δ) (2 ^ i)).update
            ((swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom
              ((swappingAlg (swappingExObj i δ) (2 ^ i)).state
                (((List.finRange i).take m).flatMap (swappingExStage i)))
              (swappingExLayer i (⟨m, by omega⟩ : Fin i).castSucc))
            (swappingExBundle i (⟨m, by omega⟩ : Fin i).castSucc) =
            (swappingAlg (swappingExObj i δ) (2 ^ i)).stateFrom
              ((swappingAlg (swappingExObj i δ) (2 ^ i)).state
                (((List.finRange i).take m).flatMap (swappingExStage i)))
              (swappingExLayer i (⟨m, by omega⟩ : Fin i).castSucc) :=
          swapping_bundle_unchanged (j := ⟨m, by omega⟩) (δ := δ) htrans.1 htrans.2
        rw [hbun]
        exact htrans
  have hmain := hstages i hi le_rfl
  dsimp only at hmain
  have htake_all : (List.finRange i).take i = List.finRange i :=
    List.take_of_length_le (by simp)
  rw [htake_all] at hmain
  unfold Cslib.Streaming.Algorithm.run swappingExStream
  rw [Cslib.Streaming.Algorithm.state_append,
    swapping_last_layer_unchanged hi hδ0 hmain.1 hmain.2]
  exact hmain.1

/-- Objective value of `Swapping` on Example `ex:swapping`: `f(S) = 2^i * 2^(i - 1)`. -/
theorem swappingEx_alg_value {i : ℕ} (hi : 1 ≤ i) {δ : ℝ} (hδ0 : 0 < δ) :
    swappingExObj i δ ((swappingAlg (swappingExObj i δ) (2 ^ i)).run (swappingExStream i)) =
      (2 ^ i : ℝ) * (2 : ℝ) ^ (i - 1) := by
  rw [swapping_on_swappingEx_eq hi hδ0, swappingExObj, weightedCoverage, layerSet_biUnion,
    swappingExBundle, Finset.sum_image]
  · simp only [swappingExWeight, show i - 1 < i by omega, ↓reduceIte, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  · intro a _ b _ hab
    exact (Prod.mk.inj hab).2

private theorem swappingExOptSet_feasible (i : ℕ) :
    IsFeasibleOn (2 ^ i) (swappingExStream i).toFinset (swappingExOptSet i) := by
  have hi_le : i ≤ 2 ^ i := Nat.le_of_lt Nat.lt_two_pow_self
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [swappingExOptSet, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hs
    rw [List.mem_toFinset]
    unfold swappingExStream
    rw [List.mem_append]
    rcases hs with ⟨j, rfl⟩ | ⟨ℓ, _, rfl⟩
    · refine Or.inl (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩)
      simp [swappingExStage]
    · refine Or.inr ?_
      simp [swappingExLayer]
  · calc
      (swappingExOptSet i).card
          ≤ (Finset.univ.image (fun j : Fin i ↦ swappingExBundle i j.castSucc)).card +
              ((Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < 2 ^ i - i)).image
                (fun ℓ ↦ {(Fin.last i, ℓ)})).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin i)).card +
            (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < 2 ^ i - i)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ = i + (2 ^ i - i) := by
          congr 1
          · simp
          · have hbij : (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < 2 ^ i - i)) =
                (Finset.range (2 ^ i - i)).attach.image
                  (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.sub_le _ _)⟩) := by
              ext ℓ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach]
              constructor
              · intro hlt; exact ⟨⟨ℓ.val, Finset.mem_range.mpr hlt⟩, rfl⟩
              · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
            rw [hbij, Finset.card_image_of_injective]
            · simp
            · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
      _ = 2 ^ i := by omega

/-- Lower bound on `f(S^\star)` in Example `ex:swapping`:
`f(S^\star) ≥ k * (2^(i+1) - 1) - k * δ - i * 2^i` (with `k = 2^i`). -/
theorem swappingEx_opt_value_ge (i : ℕ) {δ : ℝ} (hδ0 : 0 < δ) :
    (2 ^ i : ℝ) * ((2 : ℝ) ^ (i + 1) - 1) - (2 ^ i : ℝ) * δ - (i : ℝ) * (2 : ℝ) ^ i ≤
      optValue (swappingExObj i δ) (2 ^ i) (swappingExStream i).toFinset := by
  have hi_le : i ≤ 2 ^ i := Nat.le_of_lt Nat.lt_two_pow_self
  have hfeas := swappingExOptSet_feasible i
  refine le_trans ?_ (le_optValue hfeas.subset hfeas.card_le)
  let lowSet : Finset (Fin (i + 1) × Fin (2 ^ i)) :=
    Finset.univ.filter (fun p ↦ p.1.val < i)
  let topSet : Finset (Fin (i + 1) × Fin (2 ^ i)) :=
    Finset.univ.filter (fun p ↦ p.1 = Fin.last i ∧ p.2.val < 2 ^ i - i)
  have hbi : (swappingExOptSet i).biUnion id = lowSet ∪ topSet := by
    ext ⟨j, ℓ⟩
    simp only [swappingExOptSet, lowSet, topSet, Finset.mem_biUnion, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, id_eq]
    constructor
    · rintro ⟨s, ⟨j', rfl⟩ | ⟨ℓ', hℓ', rfl⟩, hmem⟩
      · obtain ⟨ℓ', _, hEq⟩ := Finset.mem_image.mp hmem
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact Or.inl j'.isLt
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem)
        exact Or.inr ⟨rfl, hℓ'⟩
    · rintro (hj | ⟨rfl, hℓ⟩)
      · refine ⟨swappingExBundle i (⟨j.val, hj⟩ : Fin i).castSucc,
          Or.inl ⟨⟨j.val, hj⟩, rfl⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨ℓ, Finset.mem_univ _, by ext <;> rfl⟩
      · exact ⟨{(Fin.last i, ℓ)}, Or.inr ⟨ℓ, hℓ, rfl⟩, Finset.mem_singleton_self _⟩
  have hdisj : Disjoint lowSet topSet := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1.val < i := (Finset.mem_filter.mp hp1).2
    have h2 : p.1 = Fin.last i := (Finset.mem_filter.mp hp2).2.1
    rw [h2, Fin.val_last] at h1
    omega
  have hlow_sum : ∑ p ∈ lowSet, swappingExWeight i δ p = (2 ^ i : ℝ) * ((2 : ℝ) ^ i - 1) := by
    have hlow_eq : lowSet =
        ((Finset.univ : Finset (Fin i)) ×ˢ (Finset.univ : Finset (Fin (2 ^ i)))).image
          (fun p ↦ (p.1.castSucc, p.2)) := by
      ext ⟨j, ℓ⟩
      simp only [lowSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_product, Prod.exists]
      constructor
      · intro hj
        exact ⟨⟨j.val, hj⟩, ℓ, by ext <;> rfl⟩
      · rintro ⟨j', ℓ', hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact j'.isLt
    rw [hlow_eq, Finset.sum_image]
    · rw [Finset.sum_product]
      have hinner : ∀ j : Fin i,
          ∑ ℓ : Fin (2 ^ i), swappingExWeight i δ (j.castSucc, ℓ) =
            (2 ^ i : ℝ) * (2 : ℝ) ^ j.val := by
        intro j
        simp only [swappingExWeight, Fin.val_castSucc, j.isLt, ↓reduceIte, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [hinner, ← Finset.mul_sum]
      have hgeom : ∑ j : Fin i, (2 : ℝ) ^ j.val = (2 : ℝ) ^ i - 1 := by
        rw [Fin.sum_univ_eq_sum_range (fun n ↦ (2 : ℝ) ^ n)]
        have haux : ∀ n : ℕ, ∑ m ∈ Finset.range n, (2 : ℝ) ^ m = (2 : ℝ) ^ n - 1 := by
          intro n
          induction n with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            ring
        exact haux i
      rw [hgeom]
    · intro a _ b _ hab
      obtain ⟨h1, h2⟩ := Prod.mk.inj hab
      exact Prod.ext (Fin.castSucc_injective i h1) h2
  have htop_sum : ∑ p ∈ topSet, swappingExWeight i δ p =
      ((2 ^ i - i : ℕ) : ℝ) * ((2 : ℝ) ^ i - δ) := by
    have htop_eq : topSet =
        (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < 2 ^ i - i)).image
          (fun ℓ ↦ (Fin.last i, ℓ)) := by
      ext ⟨j, ℓ⟩
      simp only [topSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨rfl, hℓ⟩; exact ⟨ℓ, hℓ, rfl⟩
      · rintro ⟨ℓ', hℓ', hEq⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
        exact ⟨rfl, hℓ'⟩
    rw [htop_eq, Finset.sum_image]
    · simp only [swappingExWeight, Fin.val_last, lt_irrefl, ↓reduceIte, Finset.sum_const,
        nsmul_eq_mul]
      congr 1
      have hbij : (Finset.univ.filter (fun ℓ : Fin (2 ^ i) ↦ ℓ.val < 2 ^ i - i)) =
          (Finset.range (2 ^ i - i)).attach.image
            (fun x ↦ ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) (Nat.sub_le _ _)⟩) := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach]
        constructor
        · intro hlt; exact ⟨⟨ℓ.val, Finset.mem_range.mpr hlt⟩, rfl⟩
        · rintro ⟨⟨v, hv⟩, rfl⟩; exact Finset.mem_range.mp hv
      rw [hbij, Finset.card_image_of_injective]
      · simp
      · intro a b hab; exact Subtype.ext (congrArg Fin.val hab)
    · intro a _ b _ hab
      exact (Prod.mk.inj hab).2
  have heval : swappingExObj i δ (swappingExOptSet i) =
      (2 ^ i : ℝ) * ((2 : ℝ) ^ i - 1) + ((2 ^ i - i : ℕ) : ℝ) * ((2 : ℝ) ^ i - δ) := by
    simp only [swappingExObj, weightedCoverage, hbi, Finset.sum_union hdisj, hlow_sum, htop_sum]
  rw [heval, Nat.cast_sub hi_le, Nat.cast_pow, Nat.cast_ofNat]
  have hpow_succ : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ]; ring
  have hiδ_nonneg : 0 ≤ (i : ℝ) * δ := mul_nonneg (Nat.cast_nonneg i) hδ0.le
  rw [hpow_succ]
  nlinarith

/-- Approximation ratio lower bound from Appendix B (`ex:swapping`):
`f(S^\star) / f(S) ≥ 4 - (2 / 2^i) * (δ + 1 + i)`. -/
theorem swappingEx_ratio_ge {i : ℕ} (hi : 1 ≤ i) {δ : ℝ} (hδ0 : 0 < δ) :
    4 - (2 / (2 : ℝ) ^ i) * (δ + 1 + (i : ℝ)) ≤
      optValue (swappingExObj i δ) (2 ^ i) (swappingExStream i).toFinset /
        swappingExObj i δ ((swappingAlg (swappingExObj i δ) (2 ^ i)).run (swappingExStream i)) := by
  rw [swappingEx_alg_value hi hδ0]
  have hden_pos : (0 : ℝ) < (2 ^ i : ℝ) * (2 : ℝ) ^ (i - 1) := by positivity
  rw [le_div_iff₀ hden_pos]
  have hopt := swappingEx_opt_value_ge i hδ0
  have hpow1 : (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i := by rw [pow_succ]; ring
  have hpow2 : 2 * (2 : ℝ) ^ (i - 1) = (2 : ℝ) ^ i := by
    rw [← pow_succ', Nat.sub_add_cancel hi]
  have hlhs : (4 - (2 / (2 : ℝ) ^ i) * (δ + 1 + (i : ℝ))) *
      ((2 ^ i : ℝ) * (2 : ℝ) ^ (i - 1)) =
      (2 ^ i : ℝ) * ((2 : ℝ) ^ (i + 1) - 1) - (2 ^ i : ℝ) * δ - (i : ℝ) * (2 : ℝ) ^ i := by
    have h2i_ne : (2 : ℝ) ^ i ≠ 0 := by positivity
    have hcast : (2 ^ i : ℝ) = (2 : ℝ) ^ i := rfl
    calc
      (4 - (2 / (2 : ℝ) ^ i) * (δ + 1 + (i : ℝ))) * ((2 : ℝ) ^ i * (2 : ℝ) ^ (i - 1))
          = 2 * (2 : ℝ) ^ i * (2 * (2 : ℝ) ^ (i - 1)) -
              (δ + 1 + (i : ℝ)) * (2 * (2 : ℝ) ^ (i - 1)) := by
            field_simp
            ring
      _ = 2 * (2 : ℝ) ^ i * (2 : ℝ) ^ i - (δ + 1 + (i : ℝ)) * (2 : ℝ) ^ i := by rw [hpow2]
      _ = (2 : ℝ) ^ i * (2 * (2 : ℝ) ^ i - 1) - (2 : ℝ) ^ i * δ - (i : ℝ) * (2 : ℝ) ^ i := by
            ring
      _ = (2 ^ i : ℝ) * ((2 : ℝ) ^ (i + 1) - 1) - (2 ^ i : ℝ) * δ - (i : ℝ) * (2 : ℝ) ^ i := by
            rw [hpow1]
  linarith

/-- **Appendix B tightness (`swap:tight`, `ex:swapping`)**: For every `ε ∈ (0, 1)`, there exists a
normalized monotone submodular covering instance `(i, k = 2^i, δ)` where `Swapping` achieves an
approximation ratio of at least `4 - ε`. -/
theorem swapping_tight {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (i : ℕ) (_ : 1 ≤ i) (δ : ℝ), 0 < δ ∧ δ < 1 ∧
      (4 - ε) *
          swappingExObj i δ ((swappingAlg (swappingExObj i δ) (2 ^ i)).run (swappingExStream i)) ≤
        optValue (swappingExObj i δ) (2 ^ i) (swappingExStream i).toFinset := by
  let M : ℕ := max 6 (Nat.ceil (6 / ε))
  have hM6 : 6 ≤ M := le_max_left _ _
  have hpow_ge : ∀ n : ℕ, 6 ≤ n → n ^ 2 ≤ 2 ^ n := by
    intro n hn
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hn6 : n < 6
      · have : n = 5 := by omega
        subst this
        norm_num
      · have hih := ih (by omega)
        have hstep : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        calc
          (n + 1) ^ 2 ≤ 2 * n ^ 2 := hstep
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (n + 1) := by ring
  refine ⟨M, by omega, 1 / 2, by norm_num, by norm_num, ?_⟩
  have hratio := swappingEx_ratio_ge (i := M) (by omega) (δ := 1 / 2) (by norm_num)
  have hval_pos : 0 < swappingExObj M (1 / 2)
      ((swappingAlg (swappingExObj M (1 / 2)) (2 ^ M)).run (swappingExStream M)) := by
    rw [swappingEx_alg_value (by omega) (by norm_num)]
    positivity
  have hbound : (2 / (2 : ℝ) ^ M) * ((1 / 2 : ℝ) + 1 + (M : ℝ)) ≤ ε := by
    have hM_ge_6 : (6 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM6
    have hM_ge_ceil : 6 / ε ≤ (M : ℝ) :=
      (Nat.le_ceil (6 / ε)).trans (Nat.cast_le.mpr (le_max_right _ _))
    have h2M_ge : ((M : ℝ) ^ 2) ≤ (2 : ℝ) ^ M := by exact_mod_cast hpow_ge M hM6
    have hnum_le : 2 * ((1 / 2 : ℝ) + 1 + (M : ℝ)) ≤ 6 * (M : ℝ) := by linarith
    have hεM : 6 ≤ ε * (M : ℝ) := by
      have h := (div_le_iff₀ hε0).mp hM_ge_ceil
      linarith
    have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
    have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ h2M_pos]
    nlinarith
  have h4me : 4 - ε ≤ optValue (swappingExObj M (1 / 2)) (2 ^ M) (swappingExStream M).toFinset /
      swappingExObj M (1 / 2)
        ((swappingAlg (swappingExObj M (1 / 2)) (2 ^ M)).run (swappingExStream M)) := by
    linarith
  exact (le_div_iff₀ hval_pos).mp h4me

end SwappingExProofs

end Papers.arxiv_2405_19977
