module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.SetBernoulli.Basic
public import Papers.arxiv_2405_13914.PseudorandomRegularity

import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Random Equipartitions and Near-Perfect Matchings in the Remainder Graph

This module formalizes Section 4 of `arXiv:2405.13914v2` under standard Lean axioms, applying the
probabilistic method on uniform random subsets of `V(G - S(G))` together with Hall's marriage
criterion on equipartitions to prove that every deterministic good graph `G` admits a near-perfect
matching in `remainderGraph G`.

## Main declarations

- `Papers.«arxiv-2405.13914».IsGoodRemainderBase`,
  `Papers.«arxiv-2405.13914».uniformSetMeasure`,
  `Papers.«arxiv-2405.13914».equipartitionEvent`,
  `Papers.«arxiv-2405.13914».one_div_two_mul_sqrt_le_equipartitionEvent`
- `Papers.«arxiv-2405.13914».badHallEvent`, `Papers.«arxiv-2405.13914».badHallDualEvent`,
  `Papers.«arxiv-2405.13914».smallHallSubsets`, `Papers.«arxiv-2405.13914».mediumHallSubsets`,
  `Papers.«arxiv-2405.13914».largeHallSubsets`
- `Papers.«arxiv-2405.13914».isSuperpolyDecay_smallHallSubsets`,
  `Papers.«arxiv-2405.13914».eventually_equipartitionEvent_inter_mediumHallSubsets_eq_empty`,
  `Papers.«arxiv-2405.13914».eventually_exists_dual_of_mem_largeHallSubsets`,
  `Papers.«arxiv-2405.13914».isSuperpolyDecay_equipartitionEvent_inter_largeHallSubsets`
- Deterministic remainder-matching theorem:
`Papers.«arxiv-2405.13914».eventually_hasNearPerfectMatching_remainderGraph_of_isGoodRemainderBase`

## Source correspondence

- Section 4 (`\label{section4}`, `\label{cggg}`, `\label{def:F}`, `\label{def:pi}`,
  `\label{def:W1}`, Lemmas 4.2–4.4 `\label{p1}`–`\label{p3}`, Claim 4.5, Theorem 4.1
  `\label{structure'}`) of `arXiv:2405.13914v2`.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Good remainder-base graphs, uniform random subsets, and Hall events -/

/-- Deterministic good-graph predicate `\cG`: `G` satisfies `IsRegularGraph n q ω₀ G` and every
subset `T` with `2 * #T ≤ n` has `#(N_G(T) ∩ S(G)) ≤ δ * #(N_G(T))`. -/
def IsGoodRemainderBase (n : ℕ) (q : unitInterval) (ω₀ δ : ℝ) (G : SimpleGraph (Fin n)) : Prop :=
  IsRegularGraph n q ω₀ G ∧ ∀ T : Finset (Fin n), 2 * #T ≤ n →
    (#(extNeighbors G T ∩ maxTriangleMatchingVerts G) : ℝ) ≤ δ * (#(extNeighbors G T) : ℝ)

theorem isGoodRemainderBase_def (n : ℕ) (q : unitInterval) (ω₀ δ : ℝ) (G : SimpleGraph (Fin n)) :
    IsGoodRemainderBase n q ω₀ δ G ↔ IsRegularGraph n q ω₀ G ∧ ∀ T : Finset (Fin n), 2 * #T ≤ n →
      (#(extNeighbors G T ∩ maxTriangleMatchingVerts G) : ℝ) ≤ δ * (#(extNeighbors G T) : ℝ) := by
  unfold IsGoodRemainderBase; rfl

/-- Vertex subtype `{v : Fin n // v ∉ maxTriangleMatchingVerts G}` of `remainderGraph G`. -/
abbrev RemainderVerts {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  {v : Fin n // v ∉ maxTriangleMatchingVerts G}

/-- Fair coin parameter `1 / 2` in `unitInterval`. -/
noncomputable def halfProb : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
@[grind =] theorem coe_halfProb : (halfProb : ℝ) = 1 / 2 := by unfold halfProb; rfl
@[simp] theorem symm_halfProb : σ halfProb = halfProb := by ext; simp [coe_halfProb]; norm_num

/-- Uniform random subset distribution `setBer(Set.univ, 1 / 2)` on `Set V`. -/
noncomputable def uniformSetMeasure (V : Type*) : Measure (Set V) := setBer(Set.univ, halfProb)
theorem uniformSetMeasure_def (V : Type*) : uniformSetMeasure V = setBer(Set.univ, halfProb) := by
  unfold uniformSetMeasure; rfl
/-- `uniformSetMeasure V` is a probability measure. -/
instance instIsProbabilityMeasureUniformSetMeasure (V : Type*) :
    IsProbabilityMeasure (uniformSetMeasure V) := by rw [uniformSetMeasure_def]; infer_instance
@[simp] theorem map_compl_uniformSetMeasure (V : Type*) :
    (uniformSetMeasure V).map compl = uniformSetMeasure V := by
  rw [uniformSetMeasure_def, map_compl_setBernoulli_univ, symm_halfProb]

/-- Equipartition event `\cF` on `RemainderVerts G`: `{A | IsEquipartition A Aᶜ}`. -/
def equipartitionEvent {n : ℕ} (G : SimpleGraph (Fin n)) : Set (Set (RemainderVerts G)) :=
  {A | IsEquipartition A Aᶜ}
theorem equipartitionEvent_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    equipartitionEvent G = {A | IsEquipartition A Aᶜ} := by unfold equipartitionEvent; rfl
@[simp, grind =] theorem mem_equipartitionEvent {n : ℕ} {G : SimpleGraph (Fin n)}
    {A : Set (RemainderVerts G)} : A ∈ equipartitionEvent G ↔ IsEquipartition A Aᶜ := by
  unfold equipartitionEvent; rfl

private lemma choose_two_mul_succ (k : ℕ) :
    (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1).choose k := by
  rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
    ← Nat.choose_symm (by omega : k ≤ 2 * k + 1), show 2 * k + 1 - k = k + 1 by omega]; ring

private lemma centralBinom_mul_half_pow_ge {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / (2 * √(k : ℝ)) ≤ ((2 * k).choose k : ℝ) * (1 / 2 : ℝ) ^ (2 * k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; induction d with
  | zero => norm_num
  | succ d ih =>
    set m : ℕ := d + 1; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
    have hrec_nat : (2 * (m + 1)).choose (m + 1) * (m + 1) =
        2 * (2 * m + 1) * (2 * m).choose m := by
      have h2 := Nat.add_one_mul_choose_eq (2 * m) m
      rw [show (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m by
        rw [← Nat.choose_symm (by omega : m ≤ 2 * m + 1)]; congr 1; omega] at h2
      rw [choose_two_mul_succ m]; linarith
    have hrec : ((2 * (m + 1)).choose (m + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * (m + 1)) =
        (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) *
          (((2 * m).choose m : ℝ) * (1 / 2 : ℝ) ^ (2 * m)) := by
      have hcast : ((2 * (m + 1)).choose (m + 1) : ℝ) * ((m : ℝ) + 1) =
          2 * (2 * (m : ℝ) + 1) * ((2 * m).choose m : ℝ) := by exact_mod_cast hrec_nat
      have hp : (1 / 2 : ℝ) ^ (2 * (m + 1)) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; norm_num
      rw [hp]; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; linarith
    have hstep : (1 : ℝ) / (2 * √((m + 1 : ℕ) : ℝ)) ≤
        (2 * (m : ℝ) + 1) / (2 * ((m : ℝ) + 1)) * (1 / (2 * √(m : ℝ))) := by
      refine le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) ?_
      field_simp [(sqrt_pos.mpr hm_pos).ne', (sqrt_pos.mpr hm1_pos).ne',
        show (m : ℝ) + 1 ≠ 0 by positivity]
      rw [sq_sqrt hm_pos.le, sq_sqrt hm1_pos.le]; push_cast; nlinarith
    rw [hrec]; exact hstep.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))

/-- Lower bound `1 / (2 * √n) ≤ ℙ(\cF)` for `1 ≤ n` on the uniform subset measure. -/
theorem one_div_two_mul_sqrt_le_equipartitionEvent {n : ℕ} (hn : 1 ≤ n) (G : SimpleGraph (Fin n)) :
    (1 : ℝ) / (2 * √(n : ℝ)) ≤
      (uniformSetMeasure (RemainderVerts G)).real (equipartitionEvent G) := by
  set m := Fintype.card (RemainderVerts G)
  have hm_le_n : m ≤ n := by simp [m, Fintype.card_subtype_compl]
  have heq : equipartitionEvent G = (Set.ncard : Set (RemainderVerts G) → ℕ) ⁻¹' {m / 2} := by
    ext A; simp only [mem_equipartitionEvent, Set.mem_preimage, Set.mem_singleton_iff]
    refine ⟨fun h ↦ h.ncard_eq.1, fun hcard ↦ (isEquipartition_iff _ _).mpr ?_⟩
    have hsum : A.ncard + Aᶜ.ncard = m := by
      rw [← Set.ncard_union_eq disjoint_compl_right, Set.union_compl_self, Set.ncard_univ,
        Nat.card_eq_fintype_card]
    exact ⟨disjoint_compl_right, Set.union_compl_self A, by omega, by omega⟩
  have hmap := map_ncard_setBernoulli_real_singleton
    (Set.toFinite (Set.univ : Set (RemainderVerts G))) halfProb (m / 2)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, show Fintype.card _ = m from rfl] at hmap
  rw [heq, uniformSetMeasure_def, ← map_measureReal_apply measurable_ncard
    (measurableSet_singleton _), hmap, coe_halfProb, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.div_le_self m 2)]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · rw [hm0]; simp only [Nat.zero_div, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
    have hsqrt : (1 : ℝ) ≤ √(n : ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
    rw [div_le_one (by positivity)]; linarith
  · rcases Nat.even_or_odd' m with ⟨k, hmk | hmk⟩
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [hmk, show 2 * k / 2 = k by omega]
      refine (one_div_le_one_div_of_le (by positivity) ?_).trans
        (centralBinom_mul_half_pow_ge (by omega : 1 ≤ k)); gcongr; exact_mod_cast (by omega : k ≤ n)
    · rw [hmk, show (2 * k + 1) / 2 = k by omega]
      have heq_even : ((2 * k + 1).choose k : ℝ) * (1 / 2 : ℝ) ^ (2 * k + 1) =
          ((2 * (k + 1)).choose (k + 1) : ℝ) * (1 / 2 : ℝ) ^ (2 * (k + 1)) := by
        rw [choose_two_mul_succ k, Nat.cast_mul, Nat.cast_ofNat,
          show 2 * (k + 1) = 1 + (2 * k + 1) by omega, pow_add, pow_one]; ring
      rw [heq_even]; refine (one_div_le_one_div_of_le (by positivity) ?_).trans
        (centralBinom_mul_half_pow_ge (by omega : 1 ≤ k + 1))
      gcongr; exact_mod_cast (by omega : k + 1 ≤ n)

/-- Bad Hall event `\pi(T)`: `{A | T ⊆ A ∧ |N_{G'}(T) ∩ Aᶜ| < #T}`. -/
def badHallEvent {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (RemainderVerts G)) :
    Set (Set (RemainderVerts G)) :=
  {A | (T : Set _) ⊆ A ∧ (extNeighborSet (remainderGraph G) (T : Set _) ∩ Aᶜ).ncard < #T}
theorem badHallEvent_def {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (RemainderVerts G)) :
    badHallEvent G T =
      {A | (T : Set _) ⊆ A ∧ (extNeighborSet (remainderGraph G) (T : Set _) ∩ Aᶜ).ncard < #T} := by
  unfold badHallEvent; rfl
@[simp, grind =] theorem mem_badHallEvent {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (RemainderVerts G)} {A : Set (RemainderVerts G)} : A ∈ badHallEvent G T ↔
      (T : Set _) ⊆ A ∧ (extNeighborSet (remainderGraph G) (T : Set _) ∩ Aᶜ).ncard < #T := by
  unfold badHallEvent; rfl
@[simp] theorem badHallEvent_empty {n : ℕ} (G : SimpleGraph (Fin n)) : badHallEvent G ∅ = ∅ := by
  ext A; simp

/-- Dual bad Hall event `\pi'(U)`: `{A | U ⊆ Aᶜ ∧ |N_{G'}(U) ∩ A| < #U}`. -/
def badHallDualEvent {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (RemainderVerts G)) :
    Set (Set (RemainderVerts G)) :=
  {A | (U : Set _) ⊆ Aᶜ ∧ (extNeighborSet (remainderGraph G) (U : Set _) ∩ A).ncard < #U}
theorem badHallDualEvent_def {n : ℕ} (G : SimpleGraph (Fin n)) (U : Finset (RemainderVerts G)) :
    badHallDualEvent G U =
      {A | (U : Set _) ⊆ Aᶜ ∧ (extNeighborSet (remainderGraph G) (U : Set _) ∩ A).ncard < #U} := by
  unfold badHallDualEvent; rfl
@[simp, grind =] theorem mem_badHallDualEvent {n : ℕ} {G : SimpleGraph (Fin n)}
    {U : Finset (RemainderVerts G)} {A : Set (RemainderVerts G)} : A ∈ badHallDualEvent G U ↔
      (U : Set _) ⊆ Aᶜ ∧ (extNeighborSet (remainderGraph G) (U : Set _) ∩ A).ncard < #U := by
  unfold badHallDualEvent; rfl
@[simp] theorem preimage_compl_badHallEvent {n : ℕ} (G : SimpleGraph (Fin n))
    (U : Finset (RemainderVerts G)) : compl ⁻¹' badHallEvent G U = badHallDualEvent G U := by
  ext A; simp

/-- Complement symmetry `ℙ(\bigcup_{U ∈ W} \pi'(U)) = ℙ(\bigcup_{U ∈ W} \pi(U))`. -/
theorem measureReal_biUnion_badHallDualEvent {n : ℕ} (G : SimpleGraph (Fin n))
    (W : Finset (Finset (RemainderVerts G))) :
    (uniformSetMeasure (RemainderVerts G)).real (⋃ U ∈ W, badHallDualEvent G U) =
      (uniformSetMeasure (RemainderVerts G)).real (⋃ U ∈ W, badHallEvent G U) := by
  have hpre : (⋃ U ∈ W, badHallDualEvent G U) =
      (compl : Set (RemainderVerts G) → Set (RemainderVerts G)) ⁻¹'
        (⋃ U ∈ W, badHallEvent G U) := by ext A; simp [← preimage_compl_badHallEvent]
  rw [hpre, ← map_measureReal_apply _root_.measurable_compl (Set.toFinite _).measurableSet,
    map_compl_uniformSetMeasure]

/-- Small-subset regime `\cW_1`: `{T ⊆ V(G') | (#T : ℝ) ≤ C / q}`. -/
noncomputable def smallHallSubsets {n : ℕ} (q : unitInterval) (C : ℝ) (G : SimpleGraph (Fin n)) :
    Finset (Finset (RemainderVerts G)) := by
  classical exact Finset.univ.filter fun T ↦ (#T : ℝ) ≤ C / (q : ℝ)
@[simp, grind =] theorem mem_smallHallSubsets {n : ℕ} {q : unitInterval} {C : ℝ}
    {G : SimpleGraph (Fin n)} {T : Finset (RemainderVerts G)} :
    T ∈ smallHallSubsets q C G ↔ (#T : ℝ) ≤ C / (q : ℝ) := by classical simp [smallHallSubsets]

/-- Medium-subset regime `\cW_2`: `{T ⊆ V(G') | C / q ≤ (#T : ℝ) ≤ |V(G')| / 2 - C / q}`. -/
noncomputable def mediumHallSubsets {n : ℕ} (q : unitInterval) (C : ℝ) (G : SimpleGraph (Fin n)) :
    Finset (Finset (RemainderVerts G)) := by classical exact Finset.univ.filter fun T ↦
  C / (q : ℝ) ≤ (#T : ℝ) ∧ (#T : ℝ) ≤ (Fintype.card (RemainderVerts G) : ℝ) / 2 - C / (q : ℝ)
@[simp, grind =] theorem mem_mediumHallSubsets {n : ℕ} {q : unitInterval} {C : ℝ}
    {G : SimpleGraph (Fin n)} {T : Finset (RemainderVerts G)} : T ∈ mediumHallSubsets q C G ↔
      C / (q : ℝ) ≤ (#T : ℝ) ∧
        (#T : ℝ) ≤ (Fintype.card (RemainderVerts G) : ℝ) / 2 - C / (q : ℝ) := by
  classical simp [mediumHallSubsets]

/-- Large-subset regime `\cW_3`: `{T ⊆ V(G') | |V(G')| / 2 - C / q ≤ (#T : ℝ) ≤ |V(G')| / 2}`. -/
noncomputable def largeHallSubsets {n : ℕ} (q : unitInterval) (C : ℝ) (G : SimpleGraph (Fin n)) :
    Finset (Finset (RemainderVerts G)) := by classical exact Finset.univ.filter fun T ↦
  (Fintype.card (RemainderVerts G) : ℝ) / 2 - C / (q : ℝ) ≤ (#T : ℝ) ∧
    (#T : ℝ) ≤ (Fintype.card (RemainderVerts G) : ℝ) / 2
@[simp, grind =] theorem mem_largeHallSubsets {n : ℕ} {q : unitInterval} {C : ℝ}
    {G : SimpleGraph (Fin n)} {T : Finset (RemainderVerts G)} : T ∈ largeHallSubsets q C G ↔
      (Fintype.card (RemainderVerts G) : ℝ) / 2 - C / (q : ℝ) ≤ (#T : ℝ) ∧
        (#T : ℝ) ≤ (Fintype.card (RemainderVerts G) : ℝ) / 2 := by classical simp [largeHallSubsets]

/-! ### 2. Small-set bad Hall union bound -/

private lemma sum_range_pow_le_pow {n : ℕ} (hn : 2 ≤ n) {t : ℕ} (ht : 1 ≤ t) :
    ∑ j ∈ Finset.range t, n ^ j ≤ n ^ t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht; induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ]; exact (Nat.add_le_add_right (ih (by omega)) _).trans
      ((two_mul (n ^ (k + 1)) ▸ Nat.mul_le_mul_right _ hn).trans_eq (pow_succ' n (k + 1)).symm)

/-- Deterministic cylinder bound `ℙ(\pi(T)) ≤ n^{#T} * (1 / 2)^{#(N_{G'}(T))}` for nonempty `T`. -/
theorem measureReal_badHallEvent_le {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    {T : Finset (RemainderVerts G)} (hT : T.Nonempty) :
    (uniformSetMeasure (RemainderVerts G)).real (badHallEvent G T) ≤
      (n : ℝ) ^ #T * (1 / 2 : ℝ) ^ #(extNeighbors (remainderGraph G) T) := by
  classical
  set N : Finset (RemainderVerts G) := extNeighbors (remainderGraph G) T
  have hTN : Disjoint T N := disjoint_extNeighbors (remainderGraph G) T
  let Xfam := (Finset.range #T).biUnion fun j ↦ N.powersetCard j
  let cyl (X : Finset (RemainderVerts G)) : Set (Set (RemainderVerts G)) :=
    {A | ((T ∪ (N \ X) : Finset _) : Set _) ⊆ A ∧ Disjoint (X : Set _) A}
  have hcov : badHallEvent G T ⊆ ⋃ X ∈ Xfam, cyl X := fun A hA ↦ by
    rw [mem_badHallEvent] at hA; let X := N.filter (· ∉ A)
    have hX_coe : (X : Set _) = extNeighborSet (remainderGraph G) (T : Set _) ∩ Aᶜ := by
      ext v; rw [Finset.mem_coe, Finset.mem_filter, Set.mem_inter_iff, Set.mem_compl_iff,
        ← coe_extNeighbors, Finset.mem_coe]
    have hX_card : #X < #T := by rw [← Set.ncard_coe_finset, hX_coe]; exact hA.2
    refine Set.mem_iUnion₂.mpr ⟨X, Finset.mem_biUnion.mpr ⟨#X, Finset.mem_range.mpr hX_card,
      Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _, rfl⟩⟩, ?_,
      Set.disjoint_left.mpr fun v hvX hvA ↦ (Finset.mem_filter.mp hvX).2 hvA⟩
    rw [Finset.coe_union, Set.union_subset_iff]; refine ⟨hA.1, fun v hv ↦ ?_⟩
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_filter] at hv
    by_contra hvA; exact hv.2 ⟨hv.1, hvA⟩
  have hterm : ∀ X ∈ Xfam, (uniformSetMeasure (RemainderVerts G)).real (cyl X) ≤
      (1 / 2 : ℝ) ^ #N := fun X hX ↦ by
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hX; have hXN := (Finset.mem_powersetCard.mp hj).1
    have hdisj : Disjoint (T ∪ (N \ X)) X :=
      Finset.disjoint_union_left.mpr ⟨hTN.mono_right hXN, disjoint_sdiff_self_left⟩
    rw [uniformSetMeasure_def, setBernoulli_real_subset_inter_disjoint_finset halfProb
      (Set.subset_univ _) (Set.subset_univ _) hdisj, coe_halfProb,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← pow_add,
      Finset.card_union_of_disjoint (hTN.mono_right Finset.sdiff_subset), add_assoc,
      Finset.card_sdiff_add_card_eq_card hXN]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left #N #T)
  have hN_le_n : #N ≤ n := (Finset.card_le_univ N).trans (by simp [Fintype.card_subtype_compl])
  have hcard_Xfam : #Xfam ≤ n ^ #T := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun j _ ↦ ?_).trans
      (sum_range_pow_le_pow hn hT.card_pos))
    rw [Finset.card_powersetCard]; exact (Nat.choose_le_choose j hN_le_n).trans
      ((Nat.choose_le_descFactorial n j).trans (Nat.descFactorial_le_pow n j))
  refine ((measureReal_mono hcov (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le Xfam _)).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact_mod_cast hcard_Xfam

private lemma card_extNeighbors_remainderGraph_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (T : Finset (RemainderVerts G)) : #(extNeighbors (remainderGraph G) T) =
      #(extNeighbors G (T.map (Function.Embedding.subtype _)) \ maxTriangleMatchingVerts G) := by
  rw [card_extNeighbors, remainderGraph_def, ncard_extNeighborSet_induce_compl,
    ← Set.ncard_coe_finset, Finset.coe_sdiff, coe_extNeighbors]; congr 2; ext v; simp

/-- Remainder-neighborhood lower bound `(1 - δ) * #(N_G(T)) ≤ #(N_{G'}(T))` for `2 * #T ≤ n`. -/
theorem one_sub_mul_card_extNeighbors_le {n : ℕ} {q : unitInterval} {ω₀ δ : ℝ}
    {G : SimpleGraph (Fin n)} (hG : IsGoodRemainderBase n q ω₀ δ G)
    {T : Finset (RemainderVerts G)} (hT : 2 * #T ≤ n) :
    (1 - δ) * (#(extNeighbors G (T.map (Function.Embedding.subtype _))) : ℝ) ≤
      (#(extNeighbors (remainderGraph G) T) : ℝ) := by
  set T_G : Finset (Fin n) := T.map (Function.Embedding.subtype _)
  have hbad := hG.2 T_G (by rw [Finset.card_map]; exact hT)
  have hcast : (#(extNeighbors G T_G \ maxTriangleMatchingVerts G) : ℝ) +
      (#(extNeighbors G T_G ∩ maxTriangleMatchingVerts G) : ℝ) = (#(extNeighbors G T_G) : ℝ) := by
    exact_mod_cast
      Finset.card_sdiff_add_card_inter (extNeighbors G T_G) (maxTriangleMatchingVerts G)
  rw [card_extNeighbors_remainderGraph_eq]; linarith

private lemma eventually_mul_log_le_nq {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ))) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, M * log (n : ℝ) ≤ (n : ℝ) * (q n : ℝ) := by
  let B : ℝ := max M 1; have hB : 0 < B := lt_max_of_lt_right zero_lt_one
  filter_upwards [hlo.bound (one_div_pos.mpr hB), eventually_ge_atTop 3] with n hb hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (q n).2.1] at hb
  have h1 := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B * (n : ℝ))
  have h2 : B * (n : ℝ) * ((n : ℝ)⁻¹ * log (n : ℝ)) = B * log (n : ℝ) := by field_simp [hn_pos.ne']
  have h3 : B * (n : ℝ) * (1 / B * (q n : ℝ)) = (n : ℝ) * (q n : ℝ) := by field_simp [hB.ne']
  linarith [mul_le_mul_of_nonneg_right (le_max_left M 1) hlog_pos.le]

private lemma exp_neg_le_inv_two_pow {k : ℕ} {x : ℝ} (hx : (k : ℝ) ≤ x) :
    exp (-x) ≤ (1 / 2 : ℝ) ^ k := by
  have hp := pow_le_pow_left₀ (by norm_num)
    (by linarith [add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ exp 1) k
  rw [← exp_nat_mul, mul_one] at hp; rw [one_div, inv_pow, le_inv_comm₀ (exp_pos _) (by positivity),
    exp_neg, inv_inv]; exact hp.trans (exp_le_exp.mpr hx)

private lemma one_le_log_of_ge_four {n : ℕ} (hn : 4 ≤ n) : (1 : ℝ) ≤ log (n : ℝ) := by
  have hp := pow_le_pow_left₀ (by norm_num)
    (by linarith [add_one_le_exp (-(1 / 4 : ℝ))] : (3 / 4 : ℝ) ≤ exp (-(1 / 4 : ℝ))) 4
  rw [← exp_nat_mul] at hp; norm_num at hp
  have hm := mul_le_mul_of_nonneg_right hp (exp_pos 1).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hm
  have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  simpa using log_le_log (exp_pos 1) (by linarith : exp 1 ≤ (n : ℝ))

private lemma one_sub_exp_neg_half_ge : (1 / 3 : ℝ) ≤ 1 - exp (-(1 / 2 : ℝ)) := by
  have hm := mul_le_mul_of_nonneg_left
    (by linarith [add_one_le_exp (1 / 2 : ℝ)] : (3 / 2 : ℝ) ≤ exp (1 / 2 : ℝ))
    (exp_pos (-(1 / 2 : ℝ))).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hm; linarith

private lemma eventually_biUnion_smallHallSubsets_le {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {C δ : ℝ} (hC : 0 < C) (hδ : δ < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      IsGoodRemainderBase n (q n) (regularScale q n) δ G →
        (uniformSetMeasure (RemainderVerts G)).real
          (⋃ T ∈ smallHallSubsets (q n) C G, badHallEvent G T) ≤ (n : ℝ) ^ (-c) := by
  classical
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ; have hlog2 : 0 < log 2 := log_pos (by norm_num)
  let K : ℝ := (c + 3) / log 2; obtain ⟨hscale_top, _, _, _⟩ := regularScale_spec hlo hhi
  filter_upwards [eventually_mul_log_le_nq hlo (2 * K / (1 - δ)),
    eventually_mul_log_le_nq hlo (3 * C * K / (1 - δ)), eventually_mul_log_le_nq hlo (4 * C),
    tendsto_atTop.mp hscale_top C, eventually_ge_atTop 4] with n hnq1 hnq2 hnq3 hCω hn G hG
  set m := Fintype.card (RemainderVerts G)
  have hm_le_n : m ≤ n := by simp [m, Fintype.card_subtype_compl]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_ge1 : (1 : ℝ) ≤ log (n : ℝ) := one_le_log_of_ge_four hn
  have hlog_pos : 0 < log (n : ℝ) := lt_of_lt_of_le zero_lt_one hlog_ge1
  have hq_pos : 0 < (q n : ℝ) := pos_of_mul_pos_right
    ((mul_pos (by positivity) hlog_pos).trans_le hnq3) hn_pos.le
  have hCq_le : C / (q n : ℝ) ≤ (n : ℝ) / 4 := (div_le_iff₀ hq_pos).mpr (by nlinarith)
  have hreg := (isRegularGraph_def n (q n) (regularScale q n) G).mp hG.1
  have hsingle : ∀ T ∈ smallHallSubsets (q n) C G, T.Nonempty →
      (uniformSetMeasure (RemainderVerts G)).real (badHallEvent G T) ≤
        ((n : ℝ) ^ (-(c + 2))) ^ #T := fun T hT_mem hT_ne ↦ by
    have hT_ub : (#T : ℝ) ≤ C / (q n : ℝ) := mem_smallHallSubsets.mp hT_mem
    have hrem := one_sub_mul_card_extNeighbors_le hG
      (by exact_mod_cast (by linarith : 2 * (#T : ℝ) ≤ (n : ℝ)))
    set T_G : Finset (Fin n) := T.map (Function.Embedding.subtype _)
    have hcard_TG : #T_G = #T := Finset.card_map _
    have hNG_ge : K / (1 - δ) * (#T : ℝ) * log (n : ℝ) ≤ (#(extNeighbors G T_G) : ℝ) := by
      by_cases hsmall : (#T_G : ℝ) ≤ 1 / (q n : ℝ)
      · have h3 := (hreg.2.2.2.1 T_G hsmall).1; rw [hcard_TG] at h3
        have hmul := mul_le_mul_of_nonneg_right hnq1 (show (0 : ℝ) ≤ (#T : ℝ) / 2 by positivity)
        linarith [show 2 * K / (1 - δ) * log (n : ℝ) * ((#T : ℝ) / 2) =
          K / (1 - δ) * (#T : ℝ) * log (n : ℝ) by ring,
          show (n : ℝ) * (q n : ℝ) * ((#T : ℝ) / 2) = (n : ℝ) * (q n : ℝ) * (#T : ℝ) / 2 by ring]
      · push Not at hsmall
        have hqT_ge1 : 1 ≤ (q n : ℝ) * (#T_G : ℝ) := by
          rw [mul_comm]; exact ((div_lt_iff₀ hq_pos).mp hsmall).le
        have hqT_leC : (q n : ℝ) * (#T_G : ℝ) ≤ C := by
          rw [hcard_TG, mul_comm]; exact (le_div_iff₀ hq_pos).mp hT_ub
        have h4 := hreg.2.2.2.2 T_G hqT_ge1 (hqT_leC.trans hCω)
        have hsub : (1 / 3 : ℝ) ≤ 1 - exp (-(q n : ℝ) * (#T_G : ℝ) / 2) := by
          linarith [one_sub_exp_neg_half_ge,
            exp_le_exp.mpr (by linarith : -(q n : ℝ) * (#T_G : ℝ) / 2 ≤ -(1 / 2 : ℝ))]
        have h13 := (mul_le_mul_of_nonneg_right hsub hn_pos.le).trans h4
        have hmul := mul_le_mul_of_nonneg_left hnq2 (Nat.cast_nonneg #T)
        have hqTC : (#T : ℝ) * ((n : ℝ) * (q n : ℝ)) ≤ C * (n : ℝ) := by
          have := (le_div_iff₀ hq_pos).mp hT_ub; nlinarith
        have h3C : 3 * C * (K / (1 - δ) * (#T : ℝ) * log (n : ℝ)) ≤
            3 * C * ((1 / 3 : ℝ) * (n : ℝ)) := by
          linarith [hmul.trans hqTC, show 3 * C * (K / (1 - δ) * (#T : ℝ) * log (n : ℝ)) =
            (#T : ℝ) * (3 * C * K / (1 - δ) * log (n : ℝ)) by ring,
            show 3 * C * ((1 / 3 : ℝ) * (n : ℝ)) = C * (n : ℝ) by ring]
        exact (le_of_mul_le_mul_left h3C (by positivity)).trans h13
    have hN_ge : K * (#T : ℝ) * log (n : ℝ) ≤ (#(extNeighbors (remainderGraph G) T) : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hNG_ge h1δ.le
      linarith [show (1 - δ) * (K / (1 - δ) * (#T : ℝ) * log (n : ℝ)) =
        K * (#T : ℝ) * log (n : ℝ) by field_simp [h1δ.ne']]
    have hhalf_pow : (1 / 2 : ℝ) ^ #(extNeighbors (remainderGraph G) T) ≤
        ((n : ℝ) ^ (-(c + 3))) ^ #T := by
      have h1 : (1 / 2 : ℝ) ^ #(extNeighbors (remainderGraph G) T) =
          exp (-(#(extNeighbors (remainderGraph G) T) : ℝ) * log 2) := by
        rw [one_div, inv_pow, ← rpow_natCast, rpow_def_of_pos (by norm_num), ← exp_neg]; ring_nf
      have h2 : ((n : ℝ) ^ (-(c + 3))) ^ #T = exp (-(c + 3) * (#T : ℝ) * log (n : ℝ)) := by
        rw [← rpow_natCast, ← rpow_mul hn_pos.le, rpow_def_of_pos hn_pos]; ring_nf
      rw [h1, h2]; refine exp_le_exp.mpr ?_; have hm := mul_le_mul_of_nonneg_right hN_ge hlog2.le
      linarith [show K * (#T : ℝ) * log (n : ℝ) * log 2 =
        (c + 3) * (#T : ℝ) * log (n : ℝ) by dsimp [K]; field_simp [hlog2.ne']]
    refine (measureReal_badHallEvent_le (by omega) G hT_ne).trans
      ((mul_le_mul_of_nonneg_left hhalf_pow (by positivity)).trans_eq ?_)
    rw [← mul_pow]; congr 1; rw [← rpow_one_add' hn_pos.le (by linarith)]; congr 1; ring
  let Q (ℓ : ℕ) := (Finset.univ : Finset (RemainderVerts G)).powersetCard ℓ ∩
    smallHallSubsets (q n) C G
  have hcov : (⋃ T ∈ smallHallSubsets (q n) C G, badHallEvent G T) ⊆
      ⋃ ℓ ∈ Finset.Icc 1 m, ⋃ T ∈ Q ℓ, badHallEvent G T := fun A hA ↦ by
    obtain ⟨T, hT, hBad⟩ := Set.mem_iUnion₂.mp hA; rcases T.eq_empty_or_nonempty with rfl | hne
    · simp at hBad
    · exact Set.mem_iUnion₂.mpr ⟨#T, Finset.mem_Icc.mpr ⟨hne.card_pos, Finset.card_le_univ T⟩,
        Set.mem_iUnion₂.mpr ⟨T, Finset.mem_inter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, rfl⟩, hT⟩, hBad⟩⟩
  have hlayer : ∀ ℓ ∈ Finset.Icc 1 m,
      (uniformSetMeasure (RemainderVerts G)).real (⋃ T ∈ Q ℓ, badHallEvent G T) ≤
        (n : ℝ) ^ (-c - 1) := fun ℓ hℓ ↦ by
    have h1 : (uniformSetMeasure (RemainderVerts G)).real (⋃ T ∈ Q ℓ, badHallEvent G T) ≤
        ∑ _ ∈ Q ℓ, ((n : ℝ) ^ (-(c + 2))) ^ ℓ :=
      (measureReal_biUnion_finset_le (Q ℓ) _).trans (Finset.sum_le_sum fun T hT ↦ by
        obtain ⟨hP, hSm⟩ := Finset.mem_inter.mp hT; have hcard := (Finset.mem_powersetCard.mp hP).2
        rw [← hcard]; exact hsingle T hSm (Finset.card_pos.mp (hcard ▸ (Finset.mem_Icc.mp hℓ).1)))
    rw [Finset.sum_const, nsmul_eq_mul] at h1
    have hQ : (#(Q ℓ) : ℝ) ≤ (n : ℝ) ^ ℓ := by
      have hsub : #(Q ℓ) ≤ m.choose ℓ := (Finset.card_le_card Finset.inter_subset_left).trans_eq
        (by rw [Finset.card_powersetCard, Finset.card_univ])
      exact_mod_cast hsub.trans ((Nat.choose_le_choose ℓ hm_le_n).trans
        ((Nat.choose_le_descFactorial n ℓ).trans (Nat.descFactorial_le_pow n ℓ)))
    refine h1.trans (calc (#(Q ℓ) : ℝ) * ((n : ℝ) ^ (-(c + 2))) ^ ℓ
      _ ≤ (n : ℝ) ^ ℓ * ((n : ℝ) ^ (-(c + 2))) ^ ℓ := by gcongr
      _ = ((n : ℝ) ^ (-c - 1)) ^ ℓ := by
          rw [← mul_pow]; congr 1; rw [← rpow_one_add' hn_pos.le (by linarith)]; congr 1; ring
      _ ≤ (n : ℝ) ^ (-c - 1) := by
          simpa using pow_le_pow_of_le_one (by positivity)
            (rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith))
            (Finset.mem_Icc.mp hℓ).1)
  refine ((measureReal_mono (μ := uniformSetMeasure (RemainderVerts G)) hcov
    (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum hlayer))).trans ?_
  rw [Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right (by exact_mod_cast hm_le_n : (m : ℝ) ≤ n)
    (by positivity)).trans_eq ?_
  rw [← rpow_one_add' hn_pos.le (by linarith)]; congr 1; ring

private lemma isSuperpolyDecay_sSup {P : ∀ n, SimpleGraph (Fin n) → Prop}
    {f : ∀ n, SimpleGraph (Fin n) → ℝ} (hf0 : ∀ n G, P n G → 0 ≤ f n G)
    (hb : ∀ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ G, P n G → f n G ≤ (n : ℝ) ^ (-c)) :
    IsSuperpolyDecay (fun n : ℕ ↦ sSup (f n '' {G : SimpleGraph (Fin n) | P n G})) := by
  rw [isSuperpolyDecay_def]; intro c hc
  filter_upwards [hb c hc, eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  let S : Set ℝ := f n '' {G : SimpleGraph (Fin n) | P n G}
  rcases S.eq_empty_or_nonempty with hemp | ⟨y, G₀, hG₀, hy⟩
  · change |sSup S| ≤ _; rw [hemp, Real.sSup_empty, abs_zero]; positivity
  · have h0 : 0 ≤ sSup S :=
      (hy ▸ hf0 n G₀ hG₀).trans (le_csSup (Set.toFinite S).bddAbove ⟨G₀, hG₀, hy⟩)
    change |sSup S| ≤ _; rw [abs_of_nonneg h0]
    refine csSup_le ⟨y, G₀, hG₀, hy⟩ ?_; rintro _ ⟨G, hG, rfl⟩; exact hn G hG

/-- Superpolynomial decay of `sup_{G ∈ \cG} ℙ(\bigcup_{T ∈ \cW_1} \pi(T))`. -/
theorem isSuperpolyDecay_smallHallSubsets {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {C δ : ℝ} (hC : 0 < C) (hδ : δ < 1) : IsSuperpolyDecay (fun n : ℕ ↦
      sSup ((fun G : SimpleGraph (Fin n) ↦ (uniformSetMeasure (RemainderVerts G)).real
        (⋃ T ∈ smallHallSubsets (q n) C G, badHallEvent G T)) ''
      {G | IsGoodRemainderBase n (q n) (regularScale q n) δ G})) :=
  isSuperpolyDecay_sSup (fun _ _ _ ↦ measureReal_nonneg)
    fun _ hc ↦ eventually_biUnion_smallHallSubsets_le hlo hhi hC hδ hc

/-! ### 3. Medium-set deterministic vanishing -/

private lemma remainder_union_card_ge_of_ge_ten_div {n : ℕ} {q : unitInterval} {ω₀ : ℝ}
    (hq_pos : 0 < (q : ℝ)) (hω : 10 ≤ ω₀) {G : SimpleGraph (Fin n)}
    (hG : IsRegularGraph n q ω₀ G) {T : Finset (RemainderVerts G)} (hT : 10 / (q : ℝ) ≤ (#T : ℝ)) :
    (15 / 16 : ℝ) * (n : ℝ) - (#(maxTriangleMatchingVerts G) : ℝ) ≤
      (#T : ℝ) + (#(extNeighbors (remainderGraph G) T) : ℝ) := by
  let T_G : Finset (Fin n) := T.map (Function.Embedding.subtype _)
  have hcard_TG : #T_G = #T := Finset.card_map _; let u : ℕ := ⌊10 / (q : ℝ)⌋₊
  have hu_le : (u : ℝ) ≤ 10 / (q : ℝ) := Nat.floor_le (by positivity)
  obtain ⟨U₀, hU₀T, hU₀_card⟩ :=
    Finset.exists_subset_card_eq (by exact_mod_cast hu_le.trans (hcard_TG ▸ hT) : u ≤ #T_G)
  have hqu_le : (q : ℝ) * (#U₀ : ℝ) ≤ 10 := by
    rw [hU₀_card, mul_comm]; exact (le_div_iff₀ hq_pos).mp hu_le
  have hqu_gt : 9 < (q : ℝ) * (#U₀ : ℝ) := by
    rw [hU₀_card]; have hm := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one (10 / (q : ℝ))) hq_pos
    rw [mul_div_cancel₀ _ hq_pos.ne'] at hm; linarith [q.2.2]
  have h4 := ((isRegularGraph_def n q ω₀ G).mp hG).2.2.2.2 U₀ (by linarith) (hqu_le.trans hω)
  have hexp : exp (-(q : ℝ) * (#U₀ : ℝ) / 2) ≤ 1 / 16 := by
    rw [show -(q : ℝ) * (#U₀ : ℝ) / 2 = -((q : ℝ) * (#U₀ : ℝ) / 2) by ring]
    exact (exp_neg_le_inv_two_pow (k := 4)
      (by norm_num; linarith : ((4 : ℕ) : ℝ) ≤ (q : ℝ) * (#U₀ : ℝ) / 2)).trans_eq (by norm_num)
  have hU₀_ext : (15 / 16 : ℝ) * (n : ℝ) ≤ (#(extNeighbors G U₀) : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)).trans h4
  have hcard_u : #(extNeighbors G U₀) ≤ #T_G + #(extNeighbors G T_G) := by
    have hle := Finset.card_le_card (extNeighbors_mono_union G hU₀T)
    rw [Finset.card_union_of_disjoint (disjoint_extNeighbors G U₀),
      Finset.card_union_of_disjoint (disjoint_extNeighbors G T_G)] at hle; omega
  have hsdiff_ge : #(extNeighbors G T_G) ≤
      #(extNeighbors G T_G \ maxTriangleMatchingVerts G) + #(maxTriangleMatchingVerts G) := by
    have hp := Finset.card_sdiff_add_card_inter (extNeighbors G T_G) (maxTriangleMatchingVerts G)
    have hi := Finset.card_le_card (Finset.inter_subset_right (s₁ := extNeighbors G T_G)
      (s₂ := maxTriangleMatchingVerts G)); omega
  rw [card_extNeighbors_remainderGraph_eq]
  have hc1 : (#(extNeighbors G U₀) : ℝ) ≤ (#T : ℝ) + (#(extNeighbors G T_G) : ℝ) := by
    rw [← hcard_TG]; exact_mod_cast hcard_u
  have hc2 : (#(extNeighbors G T_G) : ℝ) ≤
      (#(extNeighbors G T_G \ maxTriangleMatchingVerts G) : ℝ) +
        (#(maxTriangleMatchingVerts G) : ℝ) := by exact_mod_cast hsdiff_ge
  linarith

private lemma eventually_regular_params {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) (M : ℝ) :
    ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧ 0 < (q n : ℝ) ∧ M ≤ (n : ℝ) * (q n : ℝ) ∧
      10 ≤ regularScale q n ∧ ∀ G : SimpleGraph (Fin n),
        IsRegularGraph n (q n) (regularScale q n) G →
          (#(maxTriangleMatchingVerts G) : ℝ) ≤ (1 / 32 : ℝ) * (n : ℝ) := by
  obtain ⟨hscale_top, _, hexp_S, _⟩ := regularScale_spec hlo hhi
  filter_upwards [eventually_mul_log_le_nq hlo (max M 1), tendsto_atTop.mp hscale_top 10, hexp_S,
    eventually_ge_atTop 16] with n hnq hω10 hSexp hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog1 : (1 : ℝ) ≤ log (n : ℝ) := one_le_log_of_ge_four (by omega)
  have h1pos : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have hM1 : max M 1 ≤ (n : ℝ) * (q n : ℝ) := by nlinarith
  refine ⟨hn, pos_of_mul_pos_right (h1pos.trans_le hM1) hn_pos.le,
    (le_max_left M 1).trans hM1, hω10, fun G hG ↦ ?_⟩
  have hexp : exp (-regularScale q n) ≤ 1 / 128 :=
    (exp_neg_le_inv_two_pow (k := 7) (by norm_num; linarith)).trans_eq (by norm_num)
  have hm := mul_le_mul_of_nonneg_right (hSexp.trans hexp) hn_pos.le
  linarith [card_maxTriangleMatchingVerts_le_of_isRegularGraph hG,
    show (n : ℝ) ^ 2 * (q n : ℝ) ^ 3 * (n : ℝ) = (n : ℝ) ^ 3 * (q n : ℝ) ^ 3 by ring]

private lemma card_le_inter_compl_of_ncard_le {n : ℕ} {G : SimpleGraph (Fin n)}
    {T : Finset (RemainderVerts G)} {B : Set (RemainderVerts G)}
    (hB : B.ncard ≤ #(extNeighbors (remainderGraph G) T)) (hTB : (T : Set _) ⊆ B) :
    #T ≤ (extNeighborSet (remainderGraph G) (T : Set _) ∩ Bᶜ).ncard := by
  have hsub : (T : Set (RemainderVerts G)) ∪ extNeighborSet (remainderGraph G) (T : Set _) ⊆
      B ∪ (extNeighborSet (remainderGraph G) (T : Set _) ∩ Bᶜ) := fun v hv ↦ by
    rcases hv with hvT | hvN
    · exact Or.inl (hTB hvT)
    · by_cases hvB : v ∈ B <;> [exact Or.inl hvB; exact Or.inr ⟨hvN, hvB⟩]
  have hc1 := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq (disjoint_extNeighborSet _ _), Set.ncard_coe_finset,
    ← card_extNeighbors] at hc1; have hc2 := hc1.trans (Set.ncard_union_le B _); omega

/-- Deterministic medium-set vanishing for both `badHallEvent` and `badHallDualEvent`. -/
theorem eventually_equipartitionEvent_inter_mediumHallSubsets_eq_empty {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {C : ℝ} (hC : 10 ≤ C) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      IsRegularGraph n (q n) (regularScale q n) G →
        equipartitionEvent G ∩ (⋃ T ∈ mediumHallSubsets (q n) C G, badHallEvent G T) = ∅ ∧
        equipartitionEvent G ∩ (⋃ U ∈ mediumHallSubsets (q n) C G, badHallDualEvent G U) = ∅ := by
  filter_upwards [eventually_regular_params hlo hhi 1] with n ⟨hn, hq_pos, _, hω10, hS⟩ G hG
  have hhalf : ∀ T ∈ mediumHallSubsets (q n) C G,
      (Fintype.card (RemainderVerts G) + 1) / 2 ≤ #(extNeighbors (remainderGraph G) T) := by
    intro T hT; set m := Fintype.card (RemainderVerts G)
    have hm_le_n : m ≤ n := by simp [m, Fintype.card_subtype_compl]
    have hn16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hS_ub := hS G hG; obtain ⟨hT_lo, hT_hi⟩ := mem_mediumHallSubsets.mp hT
    by_cases hT_third : (#T : ℝ) ≤ (n : ℝ) / 3
    · have hrem := remainder_union_card_ge_of_ge_ten_div hq_pos hω10 hG
        ((div_le_div_of_nonneg_right hC hq_pos.le).trans hT_lo)
      have hr : (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * ((m + 1) / 2) ≤ n + 1)
      exact (Nat.cast_lt.mp (by linarith : (((m + 1) / 2 : ℕ) : ℝ) <
        (#(extNeighbors (remainderGraph G) T) : ℝ))).le
    · push Not at hT_third
      let W' : Finset (RemainderVerts G) := Finset.univ \ (T ∪ extNeighbors (remainderGraph G) T)
      have hW'_lt : (#W' : ℝ) < C / (q n : ℝ) := by
        by_contra hge; push Not at hge
        have hremW := remainder_union_card_ge_of_ge_ten_div hq_pos hω10 hG
          ((div_le_div_of_nonneg_right hC hq_pos.le).trans hge)
        have hdWT : Disjoint (W' ∪ extNeighbors (remainderGraph G) W') T :=
          Finset.disjoint_union_left.mpr ⟨Finset.disjoint_left.mpr fun v hvW hvT ↦
            (Finset.mem_sdiff.mp hvW).2 (Finset.mem_union_left _ hvT),
            Finset.disjoint_left.mpr fun x hxN hxT ↦ by
              obtain ⟨_, w, hwW, hadj⟩ := mem_extNeighbors.mp hxN
              have hw := (Finset.mem_sdiff.mp hwW).2; rw [Finset.mem_union, not_or] at hw
              exact hw.2 (mem_extNeighbors.mpr ⟨hw.1, x, hxT, hadj.symm⟩)⟩
        have hsum_le : #W' + #(extNeighbors (remainderGraph G) W') + #T ≤ n := by
          rw [← Finset.card_union_of_disjoint (disjoint_extNeighbors (remainderGraph G) W'),
            ← Finset.card_union_of_disjoint hdWT]; exact (Finset.card_le_univ _).trans hm_le_n
        have hsum_r : (#W' : ℝ) + (#(extNeighbors (remainderGraph G) W') : ℝ) + (#T : ℝ) ≤
            (n : ℝ) := by exact_mod_cast hsum_le
        linarith
      have hpart_m : #W' + (#T + #(extNeighbors (remainderGraph G) T)) = m := by
        rw [← Finset.card_union_of_disjoint (disjoint_extNeighbors (remainderGraph G) T)]
        have h := Finset.card_sdiff_add_card_eq_card
          (Finset.subset_univ (T ∪ extNeighbors (remainderGraph G) T)); rwa [Finset.card_univ] at h
      have hlt_nat : 2 * #W' + 2 * #T < m := by
        exact_mod_cast (by linarith : 2 * (#W' : ℝ) + 2 * (#T : ℝ) < (m : ℝ))
      omega
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun A ⟨hEq, hU⟩ ↦ ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun A ⟨hEq, hU⟩ ↦ ?_⟩
  · obtain ⟨T, hT, hBad⟩ := Set.mem_iUnion₂.mp hU; obtain ⟨hTA, hlt⟩ := mem_badHallEvent.mp hBad
    have hA : A.ncard ≤ #(extNeighbors (remainderGraph G) T) :=
      (hEq.ncard_eq.1 ▸ by omega : A.ncard ≤ (Fintype.card (RemainderVerts G) + 1) / 2).trans
        (hhalf T hT)
    exact (card_le_inter_compl_of_ncard_le hA hTA).not_gt hlt
  · obtain ⟨U, hU, hBad⟩ := Set.mem_iUnion₂.mp hU; obtain ⟨hUA, hlt⟩ := mem_badHallDualEvent.mp hBad
    have hge := card_le_inter_compl_of_ncard_le (hEq.ncard_eq.2.1 ▸ hhalf U hU) hUA
    rw [compl_compl] at hge; exact hge.not_gt hlt

/-- Probability-zero form of medium-set vanishing. -/
theorem eventually_measureReal_equipartitionEvent_inter_mediumHallSubsets_eq_zero
    {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {C : ℝ} (hC : 10 ≤ C) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      IsRegularGraph n (q n) (regularScale q n) G → (uniformSetMeasure (RemainderVerts G)).real
        (equipartitionEvent G ∩ (⋃ T ∈ mediumHallSubsets (q n) C G, badHallEvent G T)) = 0 := by
  filter_upwards [eventually_equipartitionEvent_inter_mediumHallSubsets_eq_empty hlo hhi hC]
    with n hn G hG; rw [(hn G hG).1, measureReal_empty]

/-! ### 4. Large-set swapping reduction, dual symmetry, and near-perfect matching theorem -/

/-- Swapping claim for `largeHallSubsets`: eventually for `T ∈ \cW_3` and `A ∈ \cF ∩ \pi(T)`,
`U = (Aᶜ \ N_{G'}(T)).toFinset` satisfies `4 * #U ≤ n`, `U ∈ \cW_1 ∪ \cW_2`, and `A ∈ \pi'(U)`. -/
theorem eventually_exists_dual_of_mem_largeHallSubsets {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ)))) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), IsRegularGraph n (q n) (regularScale q n) G →
      ∀ T ∈ largeHallSubsets (q n) C G, ∀ A ∈ equipartitionEvent G ∩ badHallEvent G T,
        ∃ U : Finset (RemainderVerts G), 4 * #U ≤ n ∧
          (U ∈ smallHallSubsets (q n) C G ∨ U ∈ mediumHallSubsets (q n) C G) ∧
          A ∈ badHallDualEvent G U := by
  filter_upwards [eventually_regular_params hlo hhi (max (16 * C) 160)] with n
    ⟨_, hq_pos, hM, hω10, hS⟩ G hG T hT A ⟨hEq, hBad⟩
  set m := Fintype.card (RemainderVerts G)
  set U := (Set.toFinite (Aᶜ \ extNeighborSet (remainderGraph G) (T : Set _))).toFinset
  have hU_coe : (U : Set _) = Aᶜ \ extNeighborSet (remainderGraph G) (T : Set _) :=
    Set.Finite.coe_toFinset _
  obtain ⟨hTA, hNB_lt⟩ := mem_badHallEvent.mp hBad; obtain ⟨hA_card, hB_card, _⟩ := hEq.ncard_eq
  have hCq_le : C / (q n : ℝ) ≤ (n : ℝ) / 16 :=
    (div_le_iff₀ hq_pos).mpr (by linarith [le_max_left (16 * C) 160])
  have h10q_le : 10 / (q n : ℝ) ≤ (n : ℝ) / 16 :=
    (div_le_iff₀ hq_pos).mpr (by linarith [le_max_right (16 * C) 160])
  have hS_ub := hS G hG; obtain ⟨hT_lo, _⟩ := mem_largeHallSubsets.mp hT
  have hm_ge : (31 / 32 : ℝ) * (n : ℝ) ≤ (m : ℝ) := by
    have hm_eq : m + #(maxTriangleMatchingVerts G) = n := by
      rw [show m = n - #(maxTriangleMatchingVerts G) by simp [m, Fintype.card_subtype_compl]]
      exact Nat.sub_add_cancel ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n))
    have hm_r : (m : ℝ) + (#(maxTriangleMatchingVerts G) : ℝ) = (n : ℝ) := by exact_mod_cast hm_eq
    linarith
  have hTN_ge := remainder_union_card_ge_of_ge_ten_div hq_pos hω10 hG (by linarith)
  have hU_disj : Disjoint U (T ∪ extNeighbors (remainderGraph G) T) :=
    Finset.disjoint_left.mpr fun v hvU hvTN ↦ by
      have hv_mem := (Set.Finite.mem_toFinset _).mp hvU
      rcases Finset.mem_union.mp hvTN with hvT | hvN
      · exact hv_mem.1 (hTA hvT)
      · rw [← Finset.mem_coe, coe_extNeighbors] at hvN; exact hv_mem.2 hvN
  have hU_sum_le : #U + (#T + #(extNeighbors (remainderGraph G) T)) ≤ n := by
    rw [← Finset.card_union_of_disjoint (disjoint_extNeighbors (remainderGraph G) T),
      ← Finset.card_union_of_disjoint hU_disj]
    exact (Finset.card_le_univ _).trans (by simp [Fintype.card_subtype_compl])
  have hU_sum_real : (#U : ℝ) + ((#T : ℝ) + (#(extNeighbors (remainderGraph G) T) : ℝ)) ≤
      (n : ℝ) := by exact_mod_cast hU_sum_le
  have h4U : 4 * #U ≤ n := by exact_mod_cast (by linarith : 4 * (#U : ℝ) ≤ (n : ℝ))
  have hU_reg : U ∈ smallHallSubsets (q n) C G ∨ U ∈ mediumHallSubsets (q n) C G := by
    by_cases hsm : (#U : ℝ) ≤ C / (q n : ℝ)
    · exact Or.inl (mem_smallHallSubsets.mpr hsm)
    · push Not at hsm; exact Or.inr (mem_mediumHallSubsets.mpr ⟨hsm.le, by linarith⟩)
  have hAT_card : (A \ (T : Set (RemainderVerts G))).ncard + #T = A.ncard := by
    have hd : Disjoint (A \ (T : Set (RemainderVerts G))) (T : Set _) := disjoint_sdiff_self_left
    have h := Set.ncard_union_eq hd; rw [Set.sdiff_union_of_subset hTA, Set.ncard_coe_finset] at h
    exact h.symm
  have hU_add : #U + (extNeighborSet (remainderGraph G) (T : Set _) ∩ Aᶜ).ncard = Aᶜ.ncard := by
    have hd : Disjoint (Aᶜ \ extNeighborSet (remainderGraph G) (T : Set _))
        (extNeighborSet (remainderGraph G) (T : Set _) ∩ Aᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.1
    have hu : (Aᶜ \ extNeighborSet (remainderGraph G) (T : Set _)) ∪
        (extNeighborSet (remainderGraph G) (T : Set _) ∩ Aᶜ) = Aᶜ := by
      ext v; by_cases hv : v ∈ extNeighborSet (remainderGraph G) (T : Set _) <;> simp [hv]
    rw [← Set.ncard_coe_finset, hU_coe, ← Set.ncard_union_eq hd, hu]
  have hNU_sub : extNeighborSet (remainderGraph G) (U : Set _) ∩ A ⊆ A \ (T : Set _) := by
    rintro x ⟨hxNU, hxA⟩; refine ⟨hxA, fun hxT ↦ ?_⟩
    obtain ⟨_, u, huU, hadj⟩ := mem_extNeighborSet.mp hxNU; have hu_mem := hU_coe ▸ huU
    exact hu_mem.2 (mem_extNeighborSet.mpr ⟨fun huT ↦ hu_mem.1 (hTA huT), x, hxT, hadj.symm⟩)
  exact ⟨U, h4U, hU_reg, mem_badHallDualEvent.mpr ⟨hU_coe ▸ Set.sdiff_subset,
    (Set.ncard_le_ncard hNU_sub).trans_lt (by omega : (A \ (T : Set _)).ncard < #U)⟩⟩

private lemma eventually_measureReal_largeHallSubsets_le_small {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {C : ℝ} (hC : 10 ≤ C) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      IsRegularGraph n (q n) (regularScale q n) G → (uniformSetMeasure (RemainderVerts G)).real
        (equipartitionEvent G ∩ (⋃ T ∈ largeHallSubsets (q n) C G, badHallEvent G T)) ≤
        (uniformSetMeasure (RemainderVerts G)).real
          (⋃ U ∈ smallHallSubsets (q n) C G, badHallEvent G U) := by
  filter_upwards [eventually_exists_dual_of_mem_largeHallSubsets hlo hhi C,
    eventually_equipartitionEvent_inter_mediumHallSubsets_eq_empty hlo hhi hC] with n hswp hmed G hG
  have hsub_sm : equipartitionEvent G ∩ (⋃ T ∈ largeHallSubsets (q n) C G, badHallEvent G T) ⊆
      ⋃ U ∈ smallHallSubsets (q n) C G, badHallDualEvent G U := fun A ⟨hEq, hUnion⟩ ↦ by
    obtain ⟨T, hT, hBad⟩ := Set.mem_iUnion₂.mp hUnion
    obtain ⟨U, _, hU1 | hU2, hDual⟩ := hswp G hG T hT A ⟨hEq, hBad⟩
    · exact Set.mem_iUnion₂.mpr ⟨U, hU1, hDual⟩
    · exact False.elim (Set.eq_empty_iff_forall_notMem.mp (hmed G hG).2 A
        ⟨hEq, Set.mem_iUnion₂.mpr ⟨U, hU2, hDual⟩⟩)
  exact (measureReal_mono hsub_sm (measure_ne_top _ _)).trans_eq
    (measureReal_biUnion_badHallDualEvent G _)

/-- Superpolynomial decay of `sup_{G ∈ \cG} ℙ(\cF ∩ \bigcup_{T ∈ \cW_3} \pi(T))`. -/
theorem isSuperpolyDecay_equipartitionEvent_inter_largeHallSubsets {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {C δ : ℝ} (hC : 10 ≤ C) (hδ : δ < 1) : IsSuperpolyDecay (fun n : ℕ ↦
      sSup ((fun G : SimpleGraph (Fin n) ↦ (uniformSetMeasure (RemainderVerts G)).real
        (equipartitionEvent G ∩ (⋃ T ∈ largeHallSubsets (q n) C G, badHallEvent G T))) ''
      {G | IsGoodRemainderBase n (q n) (regularScale q n) δ G})) := by
  refine isSuperpolyDecay_sSup (fun _ _ _ ↦ measureReal_nonneg) fun c hc ↦ ?_
  filter_upwards [eventually_measureReal_largeHallSubsets_le_small hlo hhi hC,
    eventually_biUnion_smallHallSubsets_le hlo hhi (by linarith : 0 < C) hδ hc] with n hlg hsm G hG
  exact (hlg G hG.1).trans (hsm G hG)

private lemma eventually_badHall_all_le {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ c : ℝ} (hδ : δ < 1) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      IsGoodRemainderBase n (q n) (regularScale q n) δ G →
        (uniformSetMeasure (RemainderVerts G)).real
          (equipartitionEvent G ∩ ⋃ T, badHallEvent G T) ≤ (n : ℝ) ^ (-c) := by
  filter_upwards [eventually_equipartitionEvent_inter_mediumHallSubsets_eq_empty hlo hhi
      (le_rfl : (10 : ℝ) ≤ 10),
    eventually_measureReal_largeHallSubsets_le_small hlo hhi (le_rfl : (10 : ℝ) ≤ 10),
    eventually_biUnion_smallHallSubsets_le hlo hhi (by norm_num : (0 : ℝ) < 10) hδ
      (by linarith : 0 < c + 1), eventually_ge_atTop 2] with n hmed hlg hsm hn2 G hG
  set m := Fintype.card (RemainderVerts G)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcov : equipartitionEvent G ∩ (⋃ T : Finset (RemainderVerts G), badHallEvent G T) ⊆
      (⋃ T ∈ smallHallSubsets (q n) 10 G, badHallEvent G T) ∪
        (equipartitionEvent G ∩ ⋃ T ∈ largeHallSubsets (q n) 10 G, badHallEvent G T) := by
    rintro A ⟨hEq, hU⟩; obtain ⟨T, hBad⟩ := Set.mem_iUnion.mp hU
    have hT_le_A : #T ≤ A.ncard := by
      rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard (mem_badHallEvent.mp hBad).1
    have hT_le_half : (#T : ℝ) ≤ (m : ℝ) / 2 := by
      have hr : 2 * (#T : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by have := hEq.ncard_eq.1; omega : 2 * #T ≤ m)
      linarith
    by_cases h1 : (#T : ℝ) ≤ 10 / (q n : ℝ)
    · exact Or.inl (Set.mem_iUnion₂.mpr ⟨T, mem_smallHallSubsets.mpr h1, hBad⟩)
    · push Not at h1; by_cases h2 : (#T : ℝ) ≤ (m : ℝ) / 2 - 10 / (q n : ℝ)
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp (hmed G hG.1).1 A
          ⟨hEq, Set.mem_iUnion₂.mpr ⟨T, mem_mediumHallSubsets.mpr ⟨h1.le, h2⟩, hBad⟩⟩)
      · push Not at h2; exact Or.inr ⟨hEq,
          Set.mem_iUnion₂.mpr ⟨T, mem_largeHallSubsets.mpr ⟨h2.le, hT_le_half⟩, hBad⟩⟩
  have hub2 : (uniformSetMeasure (RemainderVerts G)).real
      (equipartitionEvent G ∩ ⋃ T, badHallEvent G T) ≤ 2 * (n : ℝ) ^ (-(c + 1)) := by
    have h1 := (measureReal_mono (μ := uniformSetMeasure (RemainderVerts G)) hcov
      (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    linarith [hsm G hG, (hlg G hG.1).trans (hsm G hG)]
  refine hub2.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hn2 : (2 : ℝ) ≤ n)
    (by positivity)).trans_eq ?_)
  rw [← rpow_one_add' hn_pos.le (by linarith)]; congr 1; ring

/-- Superpolynomial decay of `sup_{G ∈ \cG} ℙ(\cF ∩ \bigcup_T \pi(T))`. -/
theorem isSuperpolyDecay_equipartitionEvent_inter_badHallEvent {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : δ < 1) : IsSuperpolyDecay (fun n : ℕ ↦ sSup ((fun G : SimpleGraph (Fin n) ↦
      (uniformSetMeasure (RemainderVerts G)).real (equipartitionEvent G ∩ ⋃ T, badHallEvent G T)) ''
      {G | IsGoodRemainderBase n (q n) (regularScale q n) δ G})) :=
  isSuperpolyDecay_sSup (fun _ _ _ ↦ measureReal_nonneg)
    fun _ hc ↦ eventually_badHall_all_le hlo hhi hδ hc

/-- **Deterministic Remainder Near-Perfect Matching Theorem**: for `n⁻¹ log n ≪ q ≪ n^{-2/3}` and
`δ < 1`, eventually for all `n` and every `G : SimpleGraph (Fin n)`,
`IsGoodRemainderBase n (q n) (regularScale q n) δ G` implies
`HasNearPerfectMatching (remainderGraph G)`. -/
theorem eventually_hasNearPerfectMatching_remainderGraph_of_isGoodRemainderBase
    {q : ℕ → unitInterval}
    (hlo : (fun n : ℕ ↦ (n : ℝ)⁻¹ * log (n : ℝ)) =o[atTop] (fun n ↦ (q n : ℝ)))
    (hhi : (fun n : ℕ ↦ (q n : ℝ)) =o[atTop] (fun n ↦ (n : ℝ) ^ (-(2 / 3 : ℝ))))
    {δ : ℝ} (hδ : δ < 1) : ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      IsGoodRemainderBase n (q n) (regularScale q n) δ G →
        HasNearPerfectMatching (remainderGraph G) := by
  filter_upwards [eventually_badHall_all_le hlo hhi hδ zero_lt_one, eventually_ge_atTop 5]
    with n hhi_bad hn G hG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlo_F := one_div_two_mul_sqrt_le_equipartitionEvent (by omega) G
  have hlt_prob : (n : ℝ) ^ (-(1 : ℝ)) < (1 : ℝ) / (2 * √(n : ℝ)) := by
    rw [rpow_neg hn_pos.le, rpow_one, ← one_div]
    refine one_div_lt_one_div_of_lt (by positivity) (lt_of_pow_lt_pow_left₀ 2 hn_pos.le ?_)
    rw [mul_pow, sq_sqrt hn_pos.le]; have hn5 : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hex : ∃ A ∈ equipartitionEvent G, A ∉ ⋃ T : Finset (RemainderVerts G), badHallEvent G T := by
    by_contra hall; push Not at hall
    exact not_le_of_gt (hlt_prob.trans_le hlo_F) ((measureReal_mono
      (fun A (hA : A ∈ equipartitionEvent G) ↦ And.intro hA (hall A hA))
      (measure_ne_top _ _)).trans (hhi_bad G hG))
  obtain ⟨A, hEq, hGood⟩ := hex; refine hasNearPerfectMatching_of_isEquipartition hEq fun S hSA ↦ ?_
  let T : Finset (RemainderVerts G) := (Set.toFinite S).toFinset
  have hT_coe : (T : Set (RemainderVerts G)) = S := Set.Finite.coe_toFinset _
  have hnot_bad : A ∉ badHallEvent G T := fun hb ↦ hGood (Set.mem_iUnion.mpr ⟨T, hb⟩)
  rw [mem_badHallEvent, hT_coe, not_and, not_lt] at hnot_bad
  have hge := hnot_bad hSA; rwa [← Set.ncard_coe_finset, hT_coe] at hge

end Papers.arxiv_2405_13914
