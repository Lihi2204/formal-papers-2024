module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Skachkov, Denis Ponomaryov, Yuri
   Dorn, Alexander Demin, "Learning-Augmented Online Caching: New Upper Bounds",
   arXiv:2410.01760, https://arxiv.org/abs/2410.01760. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Online.Randomized
public import CslibFrontier.DataStructure.Paging.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Deterministic 2-Competitive Strategy Combining (`Theorem 2.1`)

Formalizes Theorem 2.1 (`\label{theorem_combining_deterministic}`, Fiat et al. 1991, special
case) from Section 2 (`Sect:Background`) of Skachkov, Ponomaryov, Dorn, and Demin,
*Learning-Augmented Online Caching: New Upper Bounds* (`arXiv:2410.01760`):

Given two deterministic (or randomized) demand-paging strategies `S₁` and `S₂` on
`Cslib.DataStructure.Paging.problem α k`, there exists a combined strategy `S` (deterministic when
`S₁` and `S₂` are deterministic) satisfying
`OBJ_S(σ) ≤ 2 · min(OBJ_{S₁}(σ), OBJ_{S₂}(σ))` on every request sequence `σ` from every admissible
initial cache `s₀`.

We also export `lazyOfDet` and its lazy single-page step primitives for reuse by the `(1 + γ)`
stochastic combiner in `CombiningStoch.lean`.

## Main definitions

* `Papers.arxiv_2410_01760.LazyMem`, `lazyEvictStep`, `lazyOfDet`: lazy single-page tightening
  of an arbitrary deterministic paging strategy.
* `Papers.arxiv_2410_01760.combineDet`, `combineRand`: factor-`2` deterministic and randomized
  strategy combiners.

## Main results

* `lazyOfDet_cost_le`: lazy tightening never increases fault count.
* `theorem_combining_deterministic` and `theorem_combining_deterministic_rand`: factor-`2`
  combination theorems with zero additive constant.
-/

open scoped ENNReal

public section

namespace Papers.arxiv_2410_01760

open Cslib.DataStructure.Online Cslib.DataStructure.Paging

section LazyTightening

variable {α : Type} [DecidableEq α]

/-- Lazy single-page tightening memory for a deterministic paging strategy `S`: tracks `S`'s
internal memory together with a lazy cache `cache` containing `S.project mem`. -/
structure LazyMem {k : ℕ} (S : DetStrategy (problem α k)) where
  /-- Underlying strategy memory. -/
  mem : S.Mem
  /-- Lazy cache satisfying `S.project mem ⊆ cache` and `cache.card ≤ k`. -/
  cache : Finset α

/-- Single lazy paging step on request `p` guided by target cache `target` (`target.card ≤ k`,
`p ∈ target`): hits keep `C`, non-full misses insert `p`, and full misses evict a page in
`C \ target`. -/
noncomputable def lazyEvictStep (k : ℕ) (C target : Finset α) (p : α) : Finset α := by
  classical
  exact if p ∈ C then C
  else if C.card < k then insert p C
  else if h : (C \ target).Nonempty then insert p (C.erase h.choose) else C

theorem sdiff_nonempty_of_card_le {C target : Finset α} {p : α}
    (hpC : p ∉ C) (hpT : p ∈ target) (hcard : target.card ≤ C.card) :
    (C \ target).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
  have hsub : insert p C ⊆ target := Finset.insert_subset hpT h
  have hle := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hpC] at hle
  omega

theorem validStep_lazyEvictStep {k : ℕ} {C target : Finset α} {p : α}
    (hC : C.card ≤ k) (hT : target.card ≤ k) (hpT : p ∈ target) :
    ValidStep k C p (lazyEvictStep k C target p) := by
  unfold lazyEvictStep
  split_ifs with hpC hlt hne
  · exact validStep_hit hC hpC
  · exact validStep_insert hlt hpC
  · exact validStep_replace hC hpC (Finset.mem_sdiff.mp hne.choose_spec).1
  · exfalso
    exact hne (sdiff_nonempty_of_card_le hpC hpT (by omega))

theorem mem_lazyEvictStep_of_mem_of_mem_target {k : ℕ} {C target : Finset α} {p x : α}
    (hxC : x ∈ C) (hxT : x ∈ target) : x ∈ lazyEvictStep k C target p := by
  unfold lazyEvictStep
  split_ifs with hpC hlt hne
  · exact hxC
  · exact Finset.mem_insert_of_mem hxC
  · have hne_ch : x ≠ hne.choose := by
      rintro rfl
      exact (Finset.mem_sdiff.mp hne.choose_spec).2 hxT
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_ch, hxC⟩)
  · exact hxC

theorem subset_lazyEvictStep {k : ℕ} {C prev target : Finset α} {p : α}
    (hC : C.card ≤ k) (hT : target.card ≤ k) (hpT : p ∈ target)
    (hsub_prev : prev ⊆ C) (hsub_step : target ⊆ insert p prev) :
    target ⊆ lazyEvictStep k C target p := by
  intro x hx
  rcases Finset.mem_insert.mp (hsub_step hx) with rfl | hx'
  · exact (validStep_lazyEvictStep hC hT hpT).2.2.1
  · exact mem_lazyEvictStep_of_mem_of_mem_target (hsub_prev hx') hx

theorem card_lazyEvictStep_eq {k : ℕ} {C target : Finset α} {p : α}
    (hC : C.card ≤ k) (hT : target.card ≤ k) (hpT : p ∈ target) :
    (lazyEvictStep k C target p).card =
      if p ∈ C then C.card else if C.card < k then C.card + 1 else C.card := by
  unfold lazyEvictStep
  split_ifs with hpC hlt hne
  · rfl
  · exact Finset.card_insert_of_notMem hpC
  · exact card_insert_erase_of_notMem hpC (Finset.mem_sdiff.mp hne.choose_spec).1
  · exfalso
    exact hne (sdiff_nonempty_of_card_le hpC hpT (by omega))

theorem lazyEvictStep_of_mem {k : ℕ} {C target : Finset α} {p : α} (hp : p ∈ C) :
    lazyEvictStep k C target p = C := by
  simp only [lazyEvictStep, hp, ↓reduceIte]

theorem lazyEvictStep_of_notMem_of_lt {k : ℕ} {C target : Finset α} {p : α}
    (hp : p ∉ C) (hlt : C.card < k) :
    lazyEvictStep k C target p = insert p C := by
  simp only [lazyEvictStep, hp, hlt, ↓reduceIte]

theorem lazyEvictStep_single_evict {k : ℕ} {C target : Finset α} {p : α}
    (hC : C.card ≤ k) (hT : target.card ≤ k) (hpT : p ∈ target) :
    (p ∈ C ∧ lazyEvictStep k C target p = C) ∨
    (p ∉ C ∧ C.card < k ∧ lazyEvictStep k C target p = insert p C) ∨
    (p ∉ C ∧ C.card = k ∧ ∃ q ∈ C, lazyEvictStep k C target p = insert p (C.erase q)) := by
  unfold lazyEvictStep
  split_ifs with hpC hlt hne
  · exact Or.inl ⟨hpC, rfl⟩
  · exact Or.inr (Or.inl ⟨hpC, hlt, rfl⟩)
  · exact Or.inr (Or.inr ⟨hpC, by omega, hne.choose,
      (Finset.mem_sdiff.mp hne.choose_spec).1, rfl⟩)
  · exfalso
    exact hne (sdiff_nonempty_of_card_le hpC hpT (by omega))

/-- Single-step difference bound for `lazyEvictStep`:
`(C \ lazyEvictStep k Cᵢ target p).card ≤ (C \ Cᵢ).card + stepCost Cᵢ p (lazyEvictStep ...)`. -/
theorem card_sdiff_lazy_step_le {k : ℕ} {C Cᵢ target : Finset α} {p : α}
    (hCᵢ : Cᵢ.card ≤ k) (hT : target.card ≤ k) (hpT : p ∈ target) :
    (C \ lazyEvictStep k Cᵢ target p).card ≤
      (C \ Cᵢ).card + stepCost Cᵢ p (lazyEvictStep k Cᵢ target p) := by
  rcases lazyEvictStep_single_evict hCᵢ hT hpT with
    ⟨hp, heq⟩ | ⟨hp, _, heq⟩ | ⟨hp, _, q, _, heq⟩
  · rw [heq, stepCost_of_mem hp, Nat.add_zero]
  · rw [heq, stepCost_of_notMem hp]
    exact (Finset.card_le_card (Finset.sdiff_subset_sdiff Finset.Subset.rfl
      (Finset.subset_insert p Cᵢ))).trans (Nat.le_add_right _ 1)
  · rw [heq, stepCost_of_notMem hp]
    have hsub : C \ insert p (Cᵢ.erase q) ⊆ insert q (C \ Cᵢ) := by
      intro x hx
      obtain ⟨hxC, hxnot⟩ := Finset.mem_sdiff.mp hx
      by_cases hxq : x = q
      · subst hxq
        exact Finset.mem_insert_self x _
      · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxC, fun hxCᵢ ↦ ?_⟩)
        exact hxnot (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxq, hxCᵢ⟩))
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le q _)

/-- When `p ∉ C`, `C.card = k`, `B.card ≤ k`, and `p ∈ B`, `lazyEvictStep k C B p` strictly
decreases `|C \ B|` by `1`. -/
theorem card_sdiff_lazyEvictStep_dec {k : ℕ} {C B : Finset α} {p : α}
    (hC : C.card ≤ k) (hpC : p ∉ C) (hnlt : ¬C.card < k) (hB : B.card ≤ k) (hpB : p ∈ B) :
    (lazyEvictStep k C B p \ B).card + 1 = (C \ B).card := by
  have hne : (C \ B).Nonempty := sdiff_nonempty_of_card_le hpC hpB (by omega)
  have heq : lazyEvictStep k C B p = insert p (C.erase hne.choose) := by
    simp only [lazyEvictStep, hpC, hnlt, hne, ↓reduceIte, ↓reduceDIte]
  rw [heq]
  have hset : insert p (C.erase hne.choose) \ B = (C \ B).erase hne.choose := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨rfl | ⟨hxne, hxC⟩, hxB⟩
      · exact absurd hpB hxB
      · exact ⟨hxne, hxC, hxB⟩
    · rintro ⟨hxne, hxC, hxB⟩
      exact ⟨Or.inr ⟨hxne, hxC⟩, hxB⟩
  rw [hset, Finset.card_erase_add_one hne.choose_spec]

/-- Lazy single-page tightening of an arbitrary deterministic paging strategy `S`: incurs no more
faults than `S` on every request sequence, never evicts when `cache.card < k`, and evicts at most
one page per miss. -/
@[expose]
noncomputable def lazyOfDet {k : ℕ} (S : DetStrategy (problem α k)) :
    DetStrategy (problem α k) where
  Mem := LazyMem S
  ValidMem m := S.ValidMem m.mem ∧ S.project m.mem ⊆ m.cache ∧ m.cache.card ≤ k
  project m := m.cache
  init s₀ := ⟨S.init s₀, s₀⟩
  step m p :=
    let m' := S.step m.mem p
    ⟨m', lazyEvictStep k m.cache (S.project m') p⟩
  valid_init {s₀} hs₀ := by
    have ⟨hv, hp⟩ := S.valid_init hs₀
    exact ⟨⟨hv, by rw [hp], hs₀⟩, rfl⟩
  valid_step {m} p hm := by
    obtain ⟨hv, hsub, hC⟩ := hm
    have ⟨hv', hst⟩ := S.valid_step p hv
    have hsub_step : S.project (S.step m.mem p) ⊆ insert p (S.project m.mem) := by
      by_cases hp : p ∈ S.project m.mem
      · rw [validStep_hit_eq hst hp]
        exact Finset.subset_insert _ _
      · exact validStep_miss_subset hst hp
    exact ⟨⟨hv', subset_lazyEvictStep hC hst.2.1 hst.2.2.1 hsub hsub_step,
        (validStep_lazyEvictStep hC hst.2.1 hst.2.2.1).2.1⟩,
      validStep_lazyEvictStep hC hst.2.1 hst.2.2.1⟩

/-- `lazyOfDet S` incurs at most as many faults as `S` from every admissible initial cache. -/
theorem lazyOfDet_cost_le {k : ℕ} (S : DetStrategy (problem α k)) {s₀ : Finset α}
    (hs₀ : ValidCache k s₀) (reqs : List α) :
    (lazyOfDet S).cost s₀ reqs ≤ S.cost s₀ reqs := by
  have hgen : ∀ (m : LazyMem S) (rs : List α), (lazyOfDet S).ValidMem m →
      (lazyOfDet S).costFrom m rs ≤ S.costFrom m.mem rs := by
    intro m rs
    induction rs generalizing m with
    | nil => intro _; exact Nat.le_refl 0
    | cons p rs ih =>
      intro hm
      have hm' := ((lazyOfDet S).valid_step p hm).1
      have hstep : stepCost m.cache p (lazyEvictStep k m.cache (S.project (S.step m.mem p)) p) ≤
          stepCost (S.project m.mem) p (S.project (S.step m.mem p)) := by
        by_cases h₁ : p ∈ m.cache
        · rw [stepCost_of_mem h₁]; exact Nat.zero_le _
        · have h₂ : p ∉ S.project m.mem := fun h ↦ h₁ (hm.2.1 h)
          rw [stepCost_of_notMem h₁, stepCost_of_notMem h₂]
      change stepCost m.cache p ((lazyOfDet S).step m p).cache +
          (lazyOfDet S).costFrom ((lazyOfDet S).step m p) rs ≤
        stepCost (S.project m.mem) p (S.project (S.step m.mem p)) +
          S.costFrom (S.step m.mem p) rs
      exact Nat.add_le_add hstep (ih ((lazyOfDet S).step m p) hm')
  have h1 : (lazyOfDet S).cost s₀ reqs = (lazyOfDet S).costFrom ((lazyOfDet S).init s₀) reqs := by
    rw [DetStrategy.cost, DetStrategy.costFrom, DetStrategy.states,
      ((lazyOfDet S).valid_init hs₀).2]
  have h2 : S.cost s₀ reqs = S.costFrom (S.init s₀) reqs := by
    rw [DetStrategy.cost, DetStrategy.costFrom, DetStrategy.states, (S.valid_init hs₀).2]
  rw [h1, h2]
  exact hgen ((lazyOfDet S).init s₀) reqs ((lazyOfDet S).valid_init hs₀).1

end LazyTightening

section DeterministicCombining

variable {α : Type} [DecidableEq α]

/-- Internal memory of the deterministic 2-competitive strategy combiner `combineDet`. -/
structure CombineDetMem {k : ℕ} (S₁ S₂ : DetStrategy (problem α k)) where
  /-- Lazy state of the first simulated strategy. -/
  mem₁ : LazyMem S₁
  /-- Lazy state of the second simulated strategy. -/
  mem₂ : LazyMem S₂
  /-- Current combined cache. -/
  cache : Finset α

/-- Eviction transition for `combineDet`: on a hit keep `C`; on a non-full miss insert `p`; on a
full miss evict a page absent from whichever simulated strategy hit (or from `C₁'` if both
missed). -/
noncomputable def combineDetStepCache (k : ℕ) (C C₁ C₂ C₁' : Finset α) (p : α) : Finset α :=
  if p ∈ C then C
  else if C.card < k then insert p C
  else if p ∈ C₁ then lazyEvictStep k C C₁ p
  else if p ∈ C₂ then lazyEvictStep k C C₂ p
  else lazyEvictStep k C C₁' p

/-- Deterministic 2-competitive combination of two deterministic paging strategies `S₁` and `S₂`. -/
noncomputable def combineDet {k : ℕ} (S₁ S₂ : DetStrategy (problem α k)) :
    DetStrategy (problem α k) where
  Mem := CombineDetMem S₁ S₂
  ValidMem m :=
    (lazyOfDet S₁).ValidMem m.mem₁ ∧
    (lazyOfDet S₂).ValidMem m.mem₂ ∧
    m.cache.card ≤ k ∧
    (m.mem₁.cache ∩ m.mem₂.cache ⊆ m.cache) ∧
    (m.cache.card < k → m.mem₁.cache = m.cache ∧ m.mem₂.cache = m.cache) ∧
    (m.mem₁.cache.card = m.cache.card ∧ m.mem₂.cache.card = m.cache.card)
  project m := m.cache
  init s₀ := ⟨(lazyOfDet S₁).init s₀, (lazyOfDet S₂).init s₀, s₀⟩
  step m p :=
    let m₁' := (lazyOfDet S₁).step m.mem₁ p
    let m₂' := (lazyOfDet S₂).step m.mem₂ p
    ⟨m₁', m₂', combineDetStepCache k m.cache m.mem₁.cache m.mem₂.cache m₁'.cache p⟩
  valid_init {s₀} hs₀ := by
    refine ⟨⟨((lazyOfDet S₁).valid_init hs₀).1, ((lazyOfDet S₂).valid_init hs₀).1,
      hs₀, Finset.inter_subset_left, fun _ ↦ ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, rfl⟩
  valid_step {m} p hm := by
    obtain ⟨hv₁, hv₂, hC, hinter, hlt_eq, hcard₁, hcard₂⟩ := hm
    have ⟨hv₁', hst₁⟩ := (lazyOfDet S₁).valid_step p hv₁
    have ⟨hv₂', hst₂⟩ := (lazyOfDet S₂).valid_step p hv₂
    set C := m.cache
    set C₁ := m.mem₁.cache
    set C₂ := m.mem₂.cache
    set T₁ := S₁.project (S₁.step m.mem₁.mem p)
    set T₂ := S₂.project (S₂.step m.mem₂.mem p)
    set C₁' := lazyEvictStep k C₁ T₁ p
    set C₂' := lazyEvictStep k C₂ T₂ p
    set C' := combineDetStepCache k C C₁ C₂ C₁' p
    have hst₁' : ValidStep k C₁ p C₁' := hst₁
    have hst₂' : ValidStep k C₂ p C₂' := hst₂
    have hC₁_sub : C₁' ⊆ insert p C₁ := by
      by_cases hp : p ∈ C₁
      · rw [validStep_hit_eq hst₁' hp]; exact Finset.subset_insert _ _
      · exact validStep_miss_subset hst₁' hp
    have hC₂_sub : C₂' ⊆ insert p C₂ := by
      by_cases hp : p ∈ C₂
      · rw [validStep_hit_eq hst₂' hp]; exact Finset.subset_insert _ _
      · exact validStep_miss_subset hst₂' hp
    have hstep_valid : ValidStep k C p C' := by
      unfold C' combineDetStepCache
      split_ifs with hpC hlt hp₁ hp₂
      · exact validStep_hit hC hpC
      · exact validStep_insert hlt hpC
      · exact validStep_lazyEvictStep hC hst₁'.1 hp₁
      · exact validStep_lazyEvictStep hC hst₂'.1 hp₂
      · exact validStep_lazyEvictStep hC hst₁'.2.1 hst₁'.2.2.1
    have hinter' : C₁' ∩ C₂' ⊆ C' := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := Finset.mem_inter.mp hx
      by_cases hxp : x = p
      · exact hxp ▸ hstep_valid.2.2.1
      · have hx₁₀ : x ∈ C₁ := (Finset.mem_insert.mp (hC₁_sub hx₁)).resolve_left hxp
        have hx₂₀ : x ∈ C₂ := (Finset.mem_insert.mp (hC₂_sub hx₂)).resolve_left hxp
        have hxC : x ∈ C := hinter (Finset.mem_inter.mpr ⟨hx₁₀, hx₂₀⟩)
        unfold C' combineDetStepCache
        split_ifs with hpC hlt hp₁ hp₂
        · exact hxC
        · exact Finset.mem_insert_of_mem hxC
        · exact mem_lazyEvictStep_of_mem_of_mem_target hxC hx₁₀
        · exact mem_lazyEvictStep_of_mem_of_mem_target hxC hx₂₀
        · exact mem_lazyEvictStep_of_mem_of_mem_target hxC hx₁
    have hcard_C' :
        C'.card = if p ∈ C then C.card else if C.card < k then C.card + 1 else C.card := by
      unfold C' combineDetStepCache
      split_ifs with hpC hlt hp₁ hp₂
      · rfl
      · exact Finset.card_insert_of_notMem hpC
      · rw [card_lazyEvictStep_eq hC hst₁'.1 hp₁]; simp [hpC, hlt]
      · rw [card_lazyEvictStep_eq hC hst₂'.1 hp₂]; simp [hpC, hlt]
      · rw [card_lazyEvictStep_eq hC hst₁'.2.1 hst₁'.2.2.1]; simp [hpC, hlt]
    have hcard_C₁' :
        C₁'.card = if p ∈ C₁ then C₁.card else if C₁.card < k then C₁.card + 1 else C₁.card :=
      card_lazyEvictStep_eq hv₁.2.2 (S₁.valid_step p hv₁.1).2.2.1 (S₁.valid_step p hv₁.1).2.2.2.1
    have hcard_C₂' :
        C₂'.card = if p ∈ C₂ then C₂.card else if C₂.card < k then C₂.card + 1 else C₂.card :=
      card_lazyEvictStep_eq hv₂.2.2 (S₂.valid_step p hv₂.1).2.2.1 (S₂.valid_step p hv₂.1).2.2.2.1
    have hcards' : C₁'.card = C'.card ∧ C₂'.card = C'.card := by
      by_cases hlt : C.card < k
      · obtain ⟨heq₁, heq₂⟩ := hlt_eq hlt
        rw [hcard_C₁', hcard_C₂', hcard_C', heq₁, heq₂]
        exact ⟨rfl, rfl⟩
      · have hCk : C.card = k := le_antisymm hC (Nat.le_of_not_lt hlt)
        rw [hcard_C₁', hcard_C₂', hcard_C', hcard₁.trans hCk, hcard₂.trans hCk, hCk]
        simp
    have hlt_eq' : C'.card < k → C₁' = C' ∧ C₂' = C' := by
      intro hlt'
      have hlt : C.card < k := by
        rw [hcard_C'] at hlt'
        split_ifs at hlt' <;> omega
      obtain ⟨heq₁, heq₂⟩ := hlt_eq hlt
      by_cases hpC : p ∈ C
      · have hC'eq : C' = C := by simp [C', combineDetStepCache, hpC]
        rw [validStep_hit_eq hst₁' (heq₁ ▸ hpC), validStep_hit_eq hst₂' (heq₂ ▸ hpC), hC'eq]
        exact ⟨heq₁, heq₂⟩
      · have hC'eq : C' = insert p C := by simp [C', combineDetStepCache, hpC, hlt]
        have hC₁'eq : C₁' = insert p C₁ := lazyEvictStep_of_notMem_of_lt (heq₁ ▸ hpC) (heq₁ ▸ hlt)
        have hC₂'eq : C₂' = insert p C₂ := lazyEvictStep_of_notMem_of_lt (heq₂ ▸ hpC) (heq₂ ▸ hlt)
        rw [hC'eq, hC₁'eq, hC₂'eq, heq₁, heq₂]
        exact ⟨rfl, rfl⟩
    exact ⟨⟨hv₁', hv₂', hstep_valid.2.1, hinter', hlt_eq', hcards'⟩, hstep_valid⟩

/-- Step-level potential inequality for `combineDet` against both simulated strategies. -/
private theorem combineDet_step_potential {k : ℕ} (S₁ S₂ : DetStrategy (problem α k))
    {m : CombineDetMem S₁ S₂} (hm : (combineDet S₁ S₂).ValidMem m) (p : α) :
    let m' := (combineDet S₁ S₂).step m p
    stepCost m.cache p m'.cache + (m'.cache \ m'.mem₁.cache).card ≤
      (m.cache \ m.mem₁.cache).card + 2 * stepCost m.mem₁.cache p m'.mem₁.cache ∧
    stepCost m.cache p m'.cache + (m'.cache \ m'.mem₂.cache).card ≤
      (m.cache \ m.mem₂.cache).card + 2 * stepCost m.mem₂.cache p m'.mem₂.cache := by
  obtain ⟨hv₁, hv₂, hC, hinter, hlt_eq, hcard₁, hcard₂⟩ := hm
  have hst₁ : ValidStep k m.mem₁.cache p ((lazyOfDet S₁).step m.mem₁ p).cache :=
    ((lazyOfDet S₁).valid_step p hv₁).2
  have hst₂ : ValidStep k m.mem₂.cache p ((lazyOfDet S₂).step m.mem₂ p).cache :=
    ((lazyOfDet S₂).valid_step p hv₂).2
  set C := m.cache
  set C₁ := m.mem₁.cache
  set C₂ := m.mem₂.cache
  set T₁ := S₁.project (S₁.step m.mem₁.mem p)
  set T₂ := S₂.project (S₂.step m.mem₂.mem p)
  set C₁' := lazyEvictStep k C₁ T₁ p
  set C₂' := lazyEvictStep k C₂ T₂ p
  set C' := combineDetStepCache k C C₁ C₂ C₁' p
  have hdiff₁ : (C \ C₁').card ≤ (C \ C₁).card + stepCost C₁ p C₁' :=
    card_sdiff_lazy_step_le (C := C) hv₁.2.2
      (S₁.valid_step p hv₁.1).2.2.1 (S₁.valid_step p hv₁.1).2.2.2.1
  have hdiff₂ : (C \ C₂').card ≤ (C \ C₂).card + stepCost C₂ p C₂' :=
    card_sdiff_lazy_step_le (C := C) hv₂.2.2
      (S₂.valid_step p hv₂.1).2.2.1 (S₂.valid_step p hv₂.1).2.2.2.1
  have hsdiff_sub : ∀ (A B : Finset α), A ⊆ insert p C → p ∈ B → (A \ B).card ≤ (C \ B).card := by
    intro A B hA hpB
    refine Finset.card_le_card fun x hx ↦ ?_
    obtain ⟨hxA, hxB⟩ := Finset.mem_sdiff.mp hx
    have hxp : x ≠ p := fun heq ↦ hxB (heq ▸ hpB)
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_insert.mp (hA hxA)).resolve_left hxp, hxB⟩
  by_cases hpC : p ∈ C
  · have hC' : C' = C := by simp [C', combineDetStepCache, hpC]
    change stepCost C p C' + (C' \ C₁').card ≤ (C \ C₁).card + 2 * stepCost C₁ p C₁' ∧
      stepCost C p C' + (C' \ C₂').card ≤ (C \ C₂).card + 2 * stepCost C₂ p C₂'
    rw [hC', stepCost_of_mem hpC, Nat.zero_add]
    exact ⟨by omega, by omega⟩
  · by_cases hlt : C.card < k
    · obtain ⟨heq₁, heq₂⟩ := hlt_eq hlt
      have hp₁ : p ∉ C₁ := heq₁ ▸ hpC
      have hp₂ : p ∉ C₂ := heq₂ ▸ hpC
      have hC' : C' = insert p C := by simp [C', combineDetStepCache, hpC, hlt]
      have hC₁' : C₁' = insert p C := by
        rw [← heq₁]; exact lazyEvictStep_of_notMem_of_lt hp₁ (heq₁ ▸ hlt)
      have hC₂' : C₂' = insert p C := by
        rw [← heq₂]; exact lazyEvictStep_of_notMem_of_lt hp₂ (heq₂ ▸ hlt)
      change stepCost C p C' + (C' \ C₁').card ≤ (C \ C₁).card + 2 * stepCost C₁ p C₁' ∧
        stepCost C p C' + (C' \ C₂').card ≤ (C \ C₂).card + 2 * stepCost C₂ p C₂'
      rw [stepCost_of_notMem hpC, stepCost_of_notMem hp₁, stepCost_of_notMem hp₂,
        hC', hC₁', hC₂', Finset.sdiff_self, Finset.card_empty]
      omega
    · change stepCost C p C' + (C' \ C₁').card ≤ (C \ C₁).card + 2 * stepCost C₁ p C₁' ∧
        stepCost C p C' + (C' \ C₂').card ≤ (C \ C₂).card + 2 * stepCost C₂ p C₂'
      rw [stepCost_of_notMem hpC]
      have hC'sub : C' ⊆ insert p C :=
        validStep_miss_subset ((combineDet S₁ S₂).valid_step p ⟨hv₁, hv₂, hC, hinter, hlt_eq,
          hcard₁, hcard₂⟩).2 hpC
      by_cases hp₁ : p ∈ C₁
      · have hp₂ : p ∉ C₂ := fun h ↦ hpC (hinter (Finset.mem_inter.mpr ⟨hp₁, h⟩))
        have hC₁'eq : C₁' = C₁ := validStep_hit_eq hst₁ hp₁
        have hC'eq : C' = lazyEvictStep k C C₁ p := by
          simp [C', combineDetStepCache, hpC, hlt, hp₁]
        have hdec₁ : (lazyEvictStep k C C₁ p \ C₁).card + 1 = (C \ C₁).card :=
          card_sdiff_lazyEvictStep_dec hC hpC hlt hv₁.2.2 hp₁
        rw [stepCost_of_mem hp₁, stepCost_of_notMem hp₂]
        have hle₂ : (C' \ C₂').card ≤ (C \ C₂').card := hsdiff_sub C' C₂' hC'sub hst₂.2.2.1
        rw [stepCost_of_notMem hp₂] at hdiff₂
        constructor
        · rw [hC'eq, hC₁'eq]; omega
        · omega
      · by_cases hp₂ : p ∈ C₂
        · have hC₂'eq : C₂' = C₂ := validStep_hit_eq hst₂ hp₂
          have hC'eq : C' = lazyEvictStep k C C₂ p := by
            simp [C', combineDetStepCache, hpC, hlt, hp₁, hp₂]
          have hdec₂ : (lazyEvictStep k C C₂ p \ C₂).card + 1 = (C \ C₂).card :=
            card_sdiff_lazyEvictStep_dec hC hpC hlt hv₂.2.2 hp₂
          rw [stepCost_of_notMem hp₁, stepCost_of_mem hp₂]
          have hle₁ : (C' \ C₁').card ≤ (C \ C₁').card := hsdiff_sub C' C₁' hC'sub hst₁.2.2.1
          rw [stepCost_of_notMem hp₁] at hdiff₁
          constructor
          · omega
          · rw [hC'eq, hC₂'eq]; omega
        · have hC'eq : C' = lazyEvictStep k C C₁' p := by
            simp [C', combineDetStepCache, hpC, hlt, hp₁, hp₂]
          rw [stepCost_of_notMem hp₁, stepCost_of_notMem hp₂]
          have hle₁ : (C' \ C₁').card ≤ (C \ C₁').card := hsdiff_sub C' C₁' hC'sub hst₁.2.2.1
          have hle₂ : (C' \ C₂').card ≤ (C \ C₂').card := hsdiff_sub C' C₂' hC'sub hst₂.2.2.1
          rw [stepCost_of_notMem hp₁] at hdiff₁
          rw [stepCost_of_notMem hp₂] at hdiff₂
          omega

/-- Deterministic 2-competitive cost bound for `combineDet S₁ S₂` (with zero additive constant). -/
theorem combineDet_cost_le {k : ℕ} (S₁ S₂ : DetStrategy (problem α k))
    {s₀ : Finset α} (hs₀ : ValidCache k s₀) (reqs : List α) :
    (combineDet S₁ S₂).cost s₀ reqs ≤ 2 * min (S₁.cost s₀ reqs) (S₂.cost s₀ reqs) := by
  have hgen : ∀ (m : CombineDetMem S₁ S₂) (rs : List α), (combineDet S₁ S₂).ValidMem m →
      (combineDet S₁ S₂).costFrom m rs ≤
        (m.cache \ m.mem₁.cache).card + 2 * (lazyOfDet S₁).costFrom m.mem₁ rs ∧
      (combineDet S₁ S₂).costFrom m rs ≤
        (m.cache \ m.mem₂.cache).card + 2 * (lazyOfDet S₂).costFrom m.mem₂ rs := by
    intro m rs
    induction rs generalizing m with
    | nil =>
      intro _
      simp [DetStrategy.costFrom, Problem.scheduleCost, DetStrategy.statesFrom]
    | cons p rs ih =>
      intro hm
      have hm' := ((combineDet S₁ S₂).valid_step p hm).1
      obtain ⟨hpot₁, hpot₂⟩ := combineDet_step_potential S₁ S₂ hm p
      obtain ⟨h₁, h₂⟩ := ih ((combineDet S₁ S₂).step m p) hm'
      change stepCost m.cache p ((combineDet S₁ S₂).step m p).cache +
          (combineDet S₁ S₂).costFrom ((combineDet S₁ S₂).step m p) rs ≤ _ ∧
        stepCost m.cache p ((combineDet S₁ S₂).step m p).cache +
          (combineDet S₁ S₂).costFrom ((combineDet S₁ S₂).step m p) rs ≤ _
      have hm₁ : ((combineDet S₁ S₂).step m p).mem₁ = (lazyOfDet S₁).step m.mem₁ p := rfl
      have hm₂ : ((combineDet S₁ S₂).step m p).mem₂ = (lazyOfDet S₂).step m.mem₂ p := rfl
      rw [hm₁] at hpot₁ h₁
      rw [hm₂] at hpot₂ h₂
      have hcost₁ : (lazyOfDet S₁).costFrom m.mem₁ (p :: rs) =
          stepCost m.mem₁.cache p ((lazyOfDet S₁).step m.mem₁ p).cache +
            (lazyOfDet S₁).costFrom ((lazyOfDet S₁).step m.mem₁ p) rs := rfl
      have hcost₂ : (lazyOfDet S₂).costFrom m.mem₂ (p :: rs) =
          stepCost m.mem₂.cache p ((lazyOfDet S₂).step m.mem₂ p).cache +
            (lazyOfDet S₂).costFrom ((lazyOfDet S₂).step m.mem₂ p) rs := rfl
      rw [hcost₁, hcost₂]
      exact ⟨by omega, by omega⟩
  obtain ⟨h₁, h₂⟩ := hgen ((combineDet S₁ S₂).init s₀) reqs ((combineDet S₁ S₂).valid_init hs₀).1
  have hsd₁ : (((combineDet S₁ S₂).init s₀).cache \ ((combineDet S₁ S₂).init s₀).mem₁.cache).card =
      0 := by
    change (s₀ \ s₀).card = 0
    simp
  have hsd₂ : (((combineDet S₁ S₂).init s₀).cache \ ((combineDet S₁ S₂).init s₀).mem₂.cache).card =
      0 := by
    change (s₀ \ s₀).card = 0
    simp
  rw [hsd₁, Nat.zero_add] at h₁
  rw [hsd₂, Nat.zero_add] at h₂
  have hle₁ : (combineDet S₁ S₂).cost s₀ reqs ≤ 2 * S₁.cost s₀ reqs :=
    h₁.trans (Nat.mul_le_mul_left 2 (lazyOfDet_cost_le S₁ hs₀ reqs))
  have hle₂ : (combineDet S₁ S₂).cost s₀ reqs ≤ 2 * S₂.cost s₀ reqs :=
    h₂.trans (Nat.mul_le_mul_left 2 (lazyOfDet_cost_le S₂ hs₀ reqs))
  rcases le_total (S₁.cost s₀ reqs) (S₂.cost s₀ reqs) with h | h
  · rw [min_eq_left h]; exact hle₁
  · rw [min_eq_right h]; exact hle₂

/-- **Theorem 2.1 (`theorem_combining_deterministic`, deterministic case)**:
Given any two deterministic eviction strategies `S₁, S₂`, there exists a deterministic eviction
strategy `S` such that `OBJ_S(σ) ≤ 2 · min(OBJ_{S₁}(σ), OBJ_{S₂}(σ))` for every request sequence
`σ` (from every admissible initial cache, in particular `∅`). -/
theorem theorem_combining_deterministic {k : ℕ} (S₁ S₂ : DetStrategy (problem α k)) :
    ∃ S : DetStrategy (problem α k), ∀ (s₀ : Finset α), ValidCache k s₀ →
      ∀ (reqs : List α), S.cost s₀ reqs ≤ 2 * min (S₁.cost s₀ reqs) (S₂.cost s₀ reqs) :=
  ⟨combineDet S₁ S₂, fun _ hs₀ reqs ↦ combineDet_cost_le S₁ S₂ hs₀ reqs⟩

/-- Randomized 2-competitive combination of two randomized paging strategies `μ₁, μ₂`. -/
noncomputable def combineRand {k : ℕ} (μ₁ μ₂ : RandStrategy (problem α k)) :
    RandStrategy (problem α k) :=
  μ₁.bind fun S₁ ↦ μ₂.map fun S₂ ↦ combineDet S₁ S₂

/-- **Theorem 2.1 (`theorem_combining_deterministic`, randomized case)**:
Given any two randomized eviction strategies `μ₁, μ₂ : RandStrategy (problem α k)`, there exists
a randomized eviction strategy `μ` whose expected cost is at most
`2 · min(E[OBJ_{μ₁}], E[OBJ_{μ₂}])` on every request sequence. -/
theorem theorem_combining_deterministic_rand {k : ℕ} (μ₁ μ₂ : RandStrategy (problem α k)) :
    ∃ μ : RandStrategy (problem α k), ∀ (s₀ : Finset α), ValidCache k s₀ →
      ∀ (reqs : List α),
        μ.expectedCost s₀ reqs ≤ 2 * min (μ₁.expectedCost s₀ reqs) (μ₂.expectedCost s₀ reqs) := by
  classical
  refine ⟨combineRand μ₁ μ₂, fun s₀ hs₀ reqs ↦ ?_⟩
  have hexp : (combineRand μ₁ μ₂).expectedCost s₀ reqs =
      ∑' S₁, μ₁ S₁ * ∑' S₂, μ₂ S₂ * ((combineDet S₁ S₂).cost s₀ reqs : ℝ≥0∞) := by
    unfold combineRand RandStrategy.expectedCost
    simp only [PMF.bind_apply, PMF.map_apply]
    have h1 : ∀ A,
        (∑' S₁, μ₁ S₁ * ∑' S₂, if A = combineDet S₁ S₂ then μ₂ S₂ else 0) *
          (A.cost s₀ reqs : ℝ≥0∞) =
        ∑' S₁, ∑' S₂, μ₁ S₁ *
          (if A = combineDet S₁ S₂ then μ₂ S₂ * (A.cost s₀ reqs : ℝ≥0∞) else 0) := by
      intro A
      rw [← ENNReal.tsum_mul_right]
      refine tsum_congr fun S₁ ↦ ?_
      rw [mul_assoc, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
      refine tsum_congr fun S₂ ↦ ?_
      split_ifs <;> simp
    simp_rw [h1]
    rw [tsum_comm]
    refine tsum_congr fun S₁ ↦ ?_
    rw [tsum_comm, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun S₂ ↦ ?_
    rw [ENNReal.tsum_mul_left]
    rw [tsum_eq_single (combineDet S₁ S₂) fun A hA ↦ by simp [hA]]
    simp
  have hle₁ : (combineRand μ₁ μ₂).expectedCost s₀ reqs ≤ 2 * μ₁.expectedCost s₀ reqs := by
    rw [hexp, RandStrategy.expectedCost, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun S₁ ↦ ?_
    calc μ₁ S₁ * ∑' S₂, μ₂ S₂ * ((combineDet S₁ S₂).cost s₀ reqs : ℝ≥0∞)
        ≤ μ₁ S₁ * ∑' S₂, μ₂ S₂ * (2 * (S₁.cost s₀ reqs : ℝ≥0∞)) := by
          gcongr with S₂
          have h := (combineDet_cost_le S₁ S₂ hs₀ reqs).trans
            (Nat.mul_le_mul_left 2 (min_le_left _ _))
          exact_mod_cast h
      _ = μ₁ S₁ * ((∑' S₂, μ₂ S₂) * (2 * (S₁.cost s₀ reqs : ℝ≥0∞))) := by
          rw [ENNReal.tsum_mul_right]
      _ = 2 * (μ₁ S₁ * (S₁.cost s₀ reqs : ℝ≥0∞)) := by
          rw [μ₂.tsum_coe, one_mul]
          ring
  have hle₂ : (combineRand μ₁ μ₂).expectedCost s₀ reqs ≤ 2 * μ₂.expectedCost s₀ reqs := by
    rw [hexp, RandStrategy.expectedCost, ← ENNReal.tsum_mul_left]
    calc ∑' S₁, μ₁ S₁ * ∑' S₂, μ₂ S₂ * ((combineDet S₁ S₂).cost s₀ reqs : ℝ≥0∞)
        ≤ ∑' S₁, μ₁ S₁ * ∑' S₂, μ₂ S₂ * (2 * (S₂.cost s₀ reqs : ℝ≥0∞)) := by
          refine tsum_le_tsum fun S₁ ↦ ?_
          gcongr with S₂
          have h := (combineDet_cost_le S₁ S₂ hs₀ reqs).trans
            (Nat.mul_le_mul_left 2 (min_le_right _ _))
          exact_mod_cast h
      _ = (∑' S₁, μ₁ S₁) * ∑' S₂, μ₂ S₂ * (2 * (S₂.cost s₀ reqs : ℝ≥0∞)) := by
          rw [ENNReal.tsum_mul_right]
      _ = ∑' S₂, 2 * (μ₂ S₂ * (S₂.cost s₀ reqs : ℝ≥0∞)) := by
          rw [μ₁.tsum_coe, one_mul]
          refine tsum_congr fun S₂ ↦ by ring
  rcases le_total (μ₁.expectedCost s₀ reqs) (μ₂.expectedCost s₀ reqs) with h | h
  · rw [min_eq_left h]; exact hle₁
  · rw [min_eq_right h]; exact hle₂

end DeterministicCombining

end Papers.arxiv_2410_01760
