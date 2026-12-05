module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Calinescu, Gruia Calinescu, Sami
   Davies, Samir Khuller, Shirley Zhang, "Online Flexible Busy Time Scheduling on Heterogeneous
   Machines", arXiv:2402.11109, https://arxiv.org/abs/2402.11109. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11109.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adversarial Lower Bound of 2 (Section 4, Theorem `thm: lb`)

This module formalizes Section 4 (`sec: adversary-2`) of *Online Flexible Busy Time Scheduling on
Heterogeneous Machines* (`arXiv:2402.11109`):

## Main definitions

- `advSpec`: the two-machine specification with small `(cap = 1, cost = 1)` and large
  `(cap = (2m)^3, cost = 2m)` machines from Section 4.
- `buildAdversary`: the adaptive adversary construction releasing groups of `M^3 / 2 = 4m^3` jobs
  at odd times after each large batch, yielding an agreeable instance.

## Main results

- `adversary_ratio_bound`: for every `m ≥ 2` and every deterministic online algorithm `A` valid
  on agreeable instances for `advSpec m`, the adaptive adversary produces an agreeable instance
  with `0 < optCost` and `((2 * m : ℝ) / (m + 1)) * optCost ≤ scheduleCost (A.run job J)`.
- `theorem_lb`: Theorem `thm: lb`, for every `c < 2`, there exists a `MachineSpec` on which no
  deterministic online algorithm is `c`-competitive on agreeable instances.
-/

public section

namespace Papers.arxiv_2402_11109

open scoped BigOperators

/-! ### Section 4 (`sec: adversary-2`): Two-Machine Adversary Construction -/

/-- Capacity function of the two-machine adversary specification (`Fin 2`). -/
@[expose]
def advCap (m : ℕ) (k : Fin 2) : ℕ :=
  if k.val = 0 then 1 else (2 * m) ^ 3

/-- Cost function of the two-machine adversary specification (`Fin 2`). -/
@[expose]
def advCost (m : ℕ) (k : Fin 2) : ℝ :=
  if k.val = 0 then 1 else (2 * m : ℝ)

/-- Positivity of `advCap`. -/
theorem advCap_pos (m : ℕ) (hm : 2 ≤ m) (k : Fin 2) : 1 ≤ advCap m k := by
  fin_cases k
  · simp [advCap]
  · simp only [advCap, one_ne_zero, ↓reduceIte]
    exact one_le_pow₀ (by omega)

/-- Every machine type in `advCost` has cost at least `1`. -/
theorem advCost_ge_one (m : ℕ) (hm : 2 ≤ m) (k : Fin 2) : 1 ≤ advCost m k := by
  fin_cases k
  · simp [advCost]
  · simp only [advCost, one_ne_zero, ↓reduceIte]
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith

private theorem advCost_nonneg (m : ℕ) (hm : 2 ≤ m) (k : Fin 2) : 0 ≤ advCost m k :=
  le_trans zero_le_one (advCost_ge_one m hm k)

/-- Two-machine specification with `M = 2 * m` (`m ≥ 2`):
type `0` ("small") has capacity `1` and cost `1`;
type `1` ("large") has capacity `(2 * m)^3` and cost `2 * m`. -/
@[expose]
def advSpec (m : ℕ) (hm : 2 ≤ m) : MachineSpec where
  numTypes := 2
  numTypes_pos := by omega
  capacity := advCap m
  cost := advCost m
  capacity_pos := advCap_pos m hm
  capacity_strictMono a b hab := by
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · simp only [advCap, ↓reduceIte, one_ne_zero]
      have : 4 ^ 3 ≤ (2 * m) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)
  cost_ge_one := advCost_ge_one m hm
  cost_strictMono a b hab := by
    fin_cases a <;> fin_cases b
    · exact absurd hab (lt_irrefl _)
    · simp only [advCost, ↓reduceIte, one_ne_zero]
      have : (2 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    · exact absurd hab (by decide)
    · exact absurd hab (lt_irrefl _)

/-- First odd integer strictly greater than `t`. -/
private def nextOddGt (t : ℕ) : ℕ :=
  if t % 2 = 0 then t + 1 else t + 2

private theorem nextOddGt_gt (t : ℕ) : t < nextOddGt t := by
  unfold nextOddGt; split_ifs <;> omega

private theorem nextOddGt_odd (t : ℕ) : nextOddGt t % 2 = 1 := by
  unfold nextOddGt; split_ifs <;> omega

private theorem nextOddGt_le_of_even {t K : ℕ} (ht : t ≤ K) (hK : K % 2 = 0) :
    nextOddGt t ≤ K + 1 := by
  unfold nextOddGt; split_ifs <;> omega

private theorem eq_of_even_in_nextOddGt {t x y : ℕ} (hx : x % 2 = 0) (hy : y % 2 = 0)
    (hx1 : t ≤ x) (hx2 : x < nextOddGt t) (hy1 : t ≤ y) (hy2 : y < nextOddGt t) : x = y := by
  unfold nextOddGt at hx2 hy2; split_ifs at hx2 hy2 <;> omega

/-- Job function defined from a list of group release times `τs`:
group `r = j / (4m^3)` releases at `τs.getD r 0`, and job `j` has unique even deadline `2j + 2`. -/
private def advJob (m : ℕ) (τs : List ℕ) (j : ℕ) : Job :=
  let G := 4 * m ^ 3
  let r := j / G
  let d := 2 * j + 2
  let rel := τs.getD r 0
  if h : rel ≤ d then ⟨rel, d, h⟩ else ⟨d, d, le_rfl⟩

/-- Job set for the first `L` groups: `L * (4m^3)` jobs indexed `0, 1, ..., L * 4m^3 - 1`. -/
private def advJobSet (m L : ℕ) : Finset ℕ :=
  Finset.range (L * (4 * m ^ 3))

/-- Group `r`'s job set `[r * 4m^3, (r + 1) * 4m^3)`. -/
private def advGroup (m r : ℕ) : Finset ℕ :=
  Finset.Ico (r * (4 * m ^ 3)) ((r + 1) * (4 * m ^ 3))

private theorem groupSize_pos {m : ℕ} (hm : 2 ≤ m) : 0 < 4 * m ^ 3 := by
  have : 1 ≤ m := by omega
  positivity

private theorem two_mul_groupSize (m : ℕ) : 2 * (4 * m ^ 3) = (2 * m) ^ 3 := by ring

private theorem advJob_spec {m : ℕ} (hm : 2 ≤ m) {τs : List ℕ}
    (hbound : ∀ (r : ℕ) (hr : r < τs.length), τs[r] ≤ r * (2 * m) ^ 3 + 1)
    {j : ℕ} (hj : j ∈ advJobSet m τs.length) :
    let r := j / (4 * m ^ 3)
    ∃ hr : r < τs.length,
      (advJob m τs j).release = τs[r] ∧ (advJob m τs j).deadline = 2 * j + 2 := by
  have hG : 0 < 4 * m ^ 3 := groupSize_pos hm
  have hjlt : j < τs.length * (4 * m ^ 3) := Finset.mem_range.mp hj
  have hr : j / (4 * m ^ 3) < τs.length := (Nat.div_lt_iff_lt_mul hG).mpr hjlt
  refine ⟨hr, ?_⟩
  have hget : τs.getD (j / (4 * m ^ 3)) 0 = τs[j / (4 * m ^ 3)] := by
    simp [List.getD, hr]
  have hmul_le : (j / (4 * m ^ 3)) * (4 * m ^ 3) ≤ j := Nat.div_mul_le_self j (4 * m ^ 3)
  have hle_d : τs[j / (4 * m ^ 3)] ≤ 2 * j + 2 := by
    have hb := hbound (j / (4 * m ^ 3)) hr
    have h2 : (j / (4 * m ^ 3)) * (2 * m) ^ 3 = 2 * ((j / (4 * m ^ 3)) * (4 * m ^ 3)) := by ring
    omega
  unfold advJob
  dsimp only
  rw [hget]
  simp [hle_d]

private theorem advJob_agreeable {m : ℕ} (hm : 2 ≤ m) {τs : List ℕ}
    (hstrict : τs.Pairwise (· < ·))
    (hbound : ∀ (r : ℕ) (hr : r < τs.length), τs[r] ≤ r * (2 * m) ^ 3 + 1) :
    Agreeable (advJob m τs) (advJobSet m τs.length) := by
  rw [agreeable_iff]
  intro j₁ hj₁ j₂ hj₂ hrel_lt
  obtain ⟨hr₁, hrel₁, hdl₁⟩ := advJob_spec hm hbound hj₁
  obtain ⟨hr₂, hrel₂, hdl₂⟩ := advJob_spec hm hbound hj₂
  rw [hrel₁, hrel₂] at hrel_lt
  rw [hdl₁, hdl₂]
  have hr_lt : j₁ / (4 * m ^ 3) < j₂ / (4 * m ^ 3) := by
    by_contra hge
    have hle : j₂ / (4 * m ^ 3) ≤ j₁ / (4 * m ^ 3) := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hlt
    · simp only [heq] at hrel_lt; exact lt_irrefl _ hrel_lt
    · have := (List.pairwise_iff_getElem.mp hstrict) _ _ hr₂ hr₁ hlt
      omega
  have hj_lt : j₁ < j₂ := by
    by_contra hge
    have hle : j₂ ≤ j₁ := Nat.le_of_not_lt hge
    have := Nat.div_le_div_right (c := 4 * m ^ 3) hle
    omega
  omega

private theorem advJob_maxDeadline {m : ℕ} (hm : 2 ≤ m) {τs : List ℕ}
    (hne : 0 < τs.length)
    (hbound : ∀ (r : ℕ) (hr : r < τs.length), τs[r] ≤ r * (2 * m) ^ 3 + 1) :
    maxDeadline (advJob m τs) (advJobSet m τs.length) = τs.length * (2 * m) ^ 3 := by
  have hG : 0 < 4 * m ^ 3 := groupSize_pos hm
  have hprod_pos : 0 < τs.length * (4 * m ^ 3) := Nat.mul_pos hne hG
  apply le_antisymm
  · rw [maxDeadline_le_iff]
    intro j hj
    obtain ⟨_, _, hdl⟩ := advJob_spec hm hbound hj
    have hjlt : j < τs.length * (4 * m ^ 3) := Finset.mem_range.mp hj
    have h2 : τs.length * (2 * m) ^ 3 = 2 * (τs.length * (4 * m ^ 3)) := by ring
    omega
  · have hlast_mem : τs.length * (4 * m ^ 3) - 1 ∈ advJobSet m τs.length :=
      Finset.mem_range.mpr (by omega)
    have hle := deadline_le_maxDeadline (job := advJob m τs) hlast_mem
    obtain ⟨_, _, hdl⟩ := advJob_spec hm hbound hlast_mem
    have h2 : τs.length * (2 * m) ^ 3 = 2 * (τs.length * (4 * m ^ 3) - 1) + 2 := by
      have : 2 * (τs.length * (4 * m ^ 3) - 1) + 2 = 2 * (τs.length * (4 * m ^ 3)) := by omega
      rw [this]; ring
    omega

/-- Prefix causality lemma for extending the adversary's group list by a new group arriving
strictly after `t_cut`. -/
private theorem arrivalsAt_advJob_prefix {m : ℕ} (hm : 2 ≤ m) {τs : List ℕ} {τ_new t_cut : ℕ}
    (hbound : ∀ (r : ℕ) (hr : r < τs.length), τs[r] ≤ r * (2 * m) ^ 3 + 1)
    (hnew_bound : τ_new ≤ τs.length * (2 * m) ^ 3 + 1)
    (hgt : t_cut < τ_new) :
    ∀ t ≤ t_cut,
      arrivalsAt (advJob m (τs ++ [τ_new])) (advJobSet m (τs.length + 1)) t =
        arrivalsAt (advJob m τs) (advJobSet m τs.length) t := by
  have hG : 0 < 4 * m ^ 3 := groupSize_pos hm
  have hbound' : ∀ (r : ℕ) (hr : r < (τs ++ [τ_new]).length),
      (τs ++ [τ_new])[r] ≤ r * (2 * m) ^ 3 + 1 := by
    intro r hr
    simp only [List.length_append, List.length_singleton] at hr
    by_cases hlt : r < τs.length
    · rw [List.getElem_append_left hlt]; exact hbound r hlt
    · have heq : r = τs.length := by omega
      subst heq
      simpa using hnew_bound
  intro t ht
  ext ⟨j, dj⟩
  simp only [mem_arrivalsAt_iff]
  constructor
  · rintro ⟨hj, hjr, hjd⟩
    have hj' : j ∈ advJobSet m (τs ++ [τ_new]).length := by
      simpa [List.length_append] using hj
    obtain ⟨hr', hrel', hdl'⟩ := advJob_spec hm hbound' hj'
    by_cases hlt : j / (4 * m ^ 3) < τs.length
    · have hj_old : j ∈ advJobSet m τs.length :=
        Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hG).mp hlt)
      obtain ⟨_, hrel, hdl⟩ := advJob_spec hm hbound hj_old
      have hget : (τs ++ [τ_new])[j / (4 * m ^ 3)]'hr' = τs[j / (4 * m ^ 3)]'hlt :=
        List.getElem_append_left hlt
      exact ⟨hj_old, by rw [hrel, ← hget, ← hrel', hjr], by rw [hjd, hdl', ← hdl]⟩
    · have heq : j / (4 * m ^ 3) = τs.length := by
        simp only [List.length_append, List.length_singleton] at hr'; omega
      have hget : (τs ++ [τ_new])[j / (4 * m ^ 3)]'hr' = τ_new := by
        simp [heq]
      rw [hrel', hget] at hjr
      omega
  · rintro ⟨hj, hjr, hjd⟩
    obtain ⟨hr, hrel, hdl⟩ := advJob_spec hm hbound hj
    have hj_new : j ∈ advJobSet m (τs.length + 1) := by
      simp only [advJobSet, Finset.mem_range] at hj ⊢
      have : τs.length * (4 * m ^ 3) ≤ (τs.length + 1) * (4 * m ^ 3) :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    have hj_new' : j ∈ advJobSet m (τs ++ [τ_new]).length := by
      simpa [List.length_append] using hj_new
    obtain ⟨hr', hrel', hdl'⟩ := advJob_spec hm hbound' hj_new'
    have hget : (τs ++ [τ_new])[j / (4 * m ^ 3)]'hr' = τs[j / (4 * m ^ 3)]'hr :=
      List.getElem_append_left hr
    exact ⟨hj_new, by rw [hrel', hget, ← hrel, hjr], by rw [hjd, hdl, ← hdl']⟩

/-- Minimum execution time `≥ lo` of a large batch (`machineType.val = 1`) in schedule `S`,
or `none` if no such large batch exists. -/
private def firstLargeTime (S : List (Batch ℕ (Fin 2))) (lo : ℕ) : Option ℕ :=
  let ts := (S.filter fun X ↦ decide (X.machineType.val = 1 ∧ lo ≤ X.time)).map Batch.time
  ts.foldl (fun acc t ↦ match acc with | none => some t | some m => some (min m t)) none

private theorem firstLargeTime_none {S : List (Batch ℕ (Fin 2))} {lo : ℕ}
    (h : firstLargeTime S lo = none) :
    ∀ X ∈ S, X.machineType.val = 1 → X.time < lo := by
  have hfold : ∀ (l : List ℕ) (acc : Option ℕ),
      l.foldl (fun a t ↦ match a with | none => some t | some m => some (min m t)) acc = none →
        l = [] ∧ acc = none := by
    intro l
    induction l with
    | nil => intro acc hacc; exact ⟨rfl, hacc⟩
    | cons x tl ih =>
      intro acc hacc
      have := (ih _ hacc).2
      cases acc <;> simp at this
  have hnil := (hfold _ none h).1
  intro X hX htype
  by_contra hge
  have hmem : X.time ∈ (S.filter fun Y ↦
      decide (Y.machineType.val = 1 ∧ lo ≤ Y.time)).map Batch.time :=
    List.mem_map.mpr ⟨X, List.mem_filter.mpr ⟨hX, by simp [htype, Nat.le_of_not_lt hge]⟩, rfl⟩
  rw [hnil] at hmem
  simp at hmem

private theorem firstLargeTime_some {S : List (Batch ℕ (Fin 2))} {lo t : ℕ}
    (h : firstLargeTime S lo = some t) :
    lo ≤ t ∧
    (∃ X ∈ S, X.machineType.val = 1 ∧ X.time = t) ∧
    (∀ X ∈ S, X.machineType.val = 1 → lo ≤ X.time → t ≤ X.time) := by
  have hfold : ∀ (l : List ℕ) (acc : Option ℕ) (t : ℕ),
      l.foldl (fun a x ↦ match a with | none => some x | some m => some (min m x)) acc = some t →
      (t ∈ l ∨ acc = some t) ∧
      (∀ x ∈ l, t ≤ x) ∧
      (∀ m, acc = some m → t ≤ m) := by
    intro l
    induction l with
    | nil =>
      intro acc t heq
      exact ⟨Or.inr heq, fun _ hx ↦ absurd hx (by simp),
        fun m hm ↦ le_of_eq (Option.some.inj (hm.symm.trans heq)).symm⟩
    | cons a tl ih =>
      intro acc t heq
      cases acc with
      | none =>
        obtain ⟨hmem, hle_tl, hle_acc⟩ := ih (some a) t heq
        have hta : t ≤ a := hle_acc a rfl
        refine ⟨?_, ?_, fun _ h ↦ absurd h (by simp)⟩
        · rcases hmem with htl | hsome
          · exact Or.inl (List.mem_cons_of_mem a htl)
          · exact Or.inl (Option.some.inj hsome ▸ List.mem_cons_self)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact hta
          · exact hle_tl x htl
      | some m =>
        obtain ⟨hmem, hle_tl, hle_acc⟩ := ih (some (min m a)) t heq
        have ht_min : t ≤ min m a := hle_acc (min m a) rfl
        refine ⟨?_, ?_, fun m' hm' ↦ by
          cases Option.some.inj hm'; exact le_trans ht_min (min_le_left m a)⟩
        · rcases hmem with htl | hsome
          · exact Or.inl (List.mem_cons_of_mem a htl)
          · have hteq : min m a = t := Option.some.inj hsome
            rcases min_cases m a with ⟨h1, _⟩ | ⟨h1, _⟩
            · exact Or.inr (congrArg some (h1.symm.trans hteq))
            · exact Or.inl ((h1.symm.trans hteq) ▸ List.mem_cons_self)
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact le_trans ht_min (min_le_right m x)
          · exact hle_tl x htl
  obtain ⟨hmem, hle_all, _⟩ := hfold _ none t h
  have ht_in : t ∈ (S.filter fun X ↦
      decide (X.machineType.val = 1 ∧ lo ≤ X.time)).map Batch.time :=
    hmem.resolve_right (by simp)
  rcases List.mem_map.mp ht_in with ⟨X₀, hX₀, hX₀t⟩
  rw [List.mem_filter] at hX₀
  have hcond : X₀.machineType.val = 1 ∧ lo ≤ X₀.time := by simpa using hX₀.2
  refine ⟨hX₀t ▸ hcond.2, ⟨X₀, hX₀.1, hcond.1, hX₀t⟩, ?_⟩
  intro X hX htype hge
  exact hle_all X.time
    (List.mem_map.mpr ⟨X, List.mem_filter.mpr ⟨hX, by simp [htype, hge]⟩, rfl⟩)

/-- Adaptive adversary loop building `(τs, ts, stoppedEarly)` against `A` on `advSpec m`. -/
private def buildAdversary (A : OnlineAlgorithm (Fin 2)) (m : ℕ) :
    ℕ → List ℕ → List ℕ → List ℕ × List ℕ × Bool
  | steps, τs, ts =>
    let S := A.run (advJob m τs) (advJobSet m τs.length)
    let τ_last := τs.getLastD 1
    match firstLargeTime S τ_last with
    | none => (τs, ts, true)
    | some t_cur =>
      match steps with
      | 0 => (τs, ts ++ [t_cur], false)
      | s + 1 => buildAdversary A m s (τs ++ [nextOddGt t_cur]) (ts ++ [t_cur])

/-- Invariant maintained by `buildAdversary` across adaptive rounds. -/
private structure AdvTraceInv (A : OnlineAlgorithm (Fin 2)) (m : ℕ)
    (τs ts : List ℕ) : Prop where
  len_pos : 0 < τs.length
  ts_len : ts.length + 1 = τs.length
  strict_τ : τs.Pairwise (· < ·)
  bound_τ : ∀ (r : ℕ) (hr : r < τs.length), τs[r] ≤ r * (2 * m) ^ 3 + 1
  step_t : ∀ (r : ℕ) (hr : r < ts.length),
    τs[r]'(by omega) ≤ ts[r] ∧
    ts[r] ≤ (r + 1) * (2 * m) ^ 3 ∧
    τs[r + 1]'(by omega) = nextOddGt ts[r]
  large_at_t : ∀ (r : ℕ) (hr : r < ts.length),
    let S := A.run (advJob m τs) (advJobSet m τs.length)
    (∃ X ∈ S, X.machineType.val = 1 ∧ X.time = ts[r]) ∧
    (∀ X ∈ S, X.machineType.val = 1 → τs[r]'(by omega) ≤ X.time → ts[r] ≤ X.time)

private lemma list_getLastD_eq_getElem (l : List ℕ) (d : ℕ) (h : 0 < l.length) :
    l.getLastD d = l[l.length - 1]'(by omega) := by
  cases l with
  | nil => simp at h
  | cons a tl =>
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)]
    simp [List.getLast_eq_getElem]

/-- Core inductive theorem for `buildAdversary`: terminates with a trace satisfying all prefix,
agreeableness, and large-batch invariants (either Case 1 `stoppedEarly = true` or Case 2
`stoppedEarly = false` with `2 * m` full groups). -/
private theorem buildAdversary_spec (A : OnlineAlgorithm (Fin 2)) {m : ℕ} (hm : 2 ≤ m)
    (_hvalid : A.IsValidOnAgreeable (advCap m)) :
    ∀ (steps : ℕ) (τs ts : List ℕ),
      AdvTraceInv A m τs ts →
      let res := buildAdversary A m steps τs ts
      let τf := res.1
      let tf := res.2.1
      let stopped := res.2.2
      0 < τf.length ∧
      τf.length ≤ τs.length + steps ∧
      τf.Pairwise (· < ·) ∧
      (∀ (r : ℕ) (hr : r < τf.length), τf[r] ≤ r * (2 * m) ^ 3 + 1) ∧
      (∀ (r : ℕ) (hr : r < tf.length),
        ∃ hrτ : r < τf.length,
          τf[r] ≤ tf[r] ∧ tf[r] ≤ (r + 1) * (2 * m) ^ 3 ∧
          (∀ hr1 : r + 1 < τf.length, τf[r + 1] = nextOddGt tf[r]) ∧
          let S := A.run (advJob m τf) (advJobSet m τf.length)
          (∃ X ∈ S, X.machineType.val = 1 ∧ X.time = tf[r]) ∧
          (∀ X ∈ S, X.machineType.val = 1 → τf[r] ≤ X.time → tf[r] ≤ X.time)) ∧
      (stopped = true →
        ∀ (hpos : 0 < τf.length),
          ∀ X ∈ A.run (advJob m τf) (advJobSet m τf.length),
            X.machineType.val = 1 → X.time < τf[τf.length - 1]'(by omega)) ∧
      (stopped = false → τf.length = τs.length + steps ∧ tf.length = τf.length) := by
  intro steps
  induction steps with
  | zero =>
    intro τs ts hinv
    set S := A.run (advJob m τs) (advJobSet m τs.length)
    have hlast : τs.getLastD 1 = τs[τs.length - 1]'(by have := hinv.len_pos; omega) :=
      list_getLastD_eq_getElem τs 1 hinv.len_pos
    cases hfl : firstLargeTime S (τs.getLastD 1) with
    | none =>
      have hres : buildAdversary A m 0 τs ts = (τs, ts, true) := by
        unfold buildAdversary; dsimp only; rw [hfl]
      simp only [hres, add_zero]
      refine ⟨hinv.len_pos, le_rfl, hinv.strict_τ, hinv.bound_τ, ?_, ?_, fun h ↦ absurd h (by simp)⟩
      · intro r hr
        have hrτ : r < τs.length := by have := hinv.ts_len; omega
        obtain ⟨h1, h2, h3⟩ := hinv.step_t r hr
        obtain ⟨hl1, hl2⟩ := hinv.large_at_t r hr
        exact ⟨hrτ, h1, h2, fun _ ↦ h3, hl1, hl2⟩
      · intro _ _ X hX htype
        rw [← hlast]
        exact firstLargeTime_none hfl X hX htype
    | some t_cur =>
      have hres : buildAdversary A m 0 τs ts = (τs, ts ++ [t_cur], false) := by
        unfold buildAdversary; dsimp only; rw [hfl]
      simp only [hres, add_zero]
      obtain ⟨hlo_le, ⟨X₀, hX₀, hX₀t, hX₀time⟩, hmin⟩ := firstLargeTime_some hfl
      have hmaxD : maxDeadline (advJob m τs) (advJobSet m τs.length) = τs.length * (2 * m) ^ 3 :=
        advJob_maxDeadline hm hinv.len_pos hinv.bound_τ
      have ht_le_max : t_cur ≤ τs.length * (2 * m) ^ 3 := by
        rw [← hX₀time, ← hmaxD]
        exact A.runUntil_time_le _ _ X₀ (by simpa [S, OnlineAlgorithm.run_eq_runUntil] using hX₀)
      refine ⟨hinv.len_pos, le_rfl, hinv.strict_τ, hinv.bound_τ, ?_,
        fun h ↦ absurd h (by simp), fun _ ↦ ⟨trivial, by simp [hinv.ts_len]⟩⟩
      intro r hr
      simp only [List.length_append, List.length_singleton] at hr
      by_cases hrold : r < ts.length
      · have hrτ : r < τs.length := by have := hinv.ts_len; omega
        obtain ⟨h1, h2, h3⟩ := hinv.step_t r hrold
        obtain ⟨hl1, hl2⟩ := hinv.large_at_t r hrold
        rw [List.getElem_append_left hrold]
        exact ⟨hrτ, h1, h2, fun _ ↦ h3, hl1, hl2⟩
      · have hreq : r = ts.length := by omega
        have hrτ : r < τs.length := by have := hinv.ts_len; omega
        have hr_last : r = τs.length - 1 := by have := hinv.ts_len; omega
        have hget_t : (ts ++ [t_cur])[r]'(by simp; omega) = t_cur := by simp [hreq]
        rw [hget_t]
        have hget_τ : τs[r]'hrτ = τs[τs.length - 1]'(by have := hinv.len_pos; omega) := by congr 1
        refine ⟨hrτ, ?_, ?_, fun hr1 ↦ by omega, ⟨X₀, hX₀, hX₀t, hX₀time⟩, ?_⟩
        · rw [hlast] at hlo_le; rw [hget_τ]; exact hlo_le
        · have : r + 1 = τs.length := by have := hinv.ts_len; omega
          simpa [this] using ht_le_max
        · intro X hX htype hge
          rw [hlast] at hmin
          exact hmin X hX htype (hget_τ ▸ hge)
  | succ s ih =>
    intro τs ts hinv
    set S := A.run (advJob m τs) (advJobSet m τs.length)
    have hlast : τs.getLastD 1 = τs[τs.length - 1]'(by have := hinv.len_pos; omega) :=
      list_getLastD_eq_getElem τs 1 hinv.len_pos
    cases hfl : firstLargeTime S (τs.getLastD 1) with
    | none =>
      have hres : buildAdversary A m (s + 1) τs ts = (τs, ts, true) := by
        conv_lhs => unfold buildAdversary
        dsimp only; rw [hfl]
      simp only [hres]
      refine ⟨hinv.len_pos, by omega, hinv.strict_τ, hinv.bound_τ, ?_, ?_,
        fun h ↦ absurd h (by simp)⟩
      · intro r hr
        have hrτ : r < τs.length := by have := hinv.ts_len; omega
        obtain ⟨h1, h2, h3⟩ := hinv.step_t r hr
        obtain ⟨hl1, hl2⟩ := hinv.large_at_t r hr
        exact ⟨hrτ, h1, h2, fun _ ↦ h3, hl1, hl2⟩
      · intro _ _ X hX htype
        rw [← hlast]
        exact firstLargeTime_none hfl X hX htype
    | some t_cur =>
      have hres : buildAdversary A m (s + 1) τs ts =
          buildAdversary A m s (τs ++ [nextOddGt t_cur]) (ts ++ [t_cur]) := by
        conv_lhs => unfold buildAdversary
        dsimp only; rw [hfl]
      obtain ⟨hlo_le, ⟨X₀, hX₀, hX₀t, hX₀time⟩, hmin⟩ := firstLargeTime_some hfl
      have hmaxD : maxDeadline (advJob m τs) (advJobSet m τs.length) = τs.length * (2 * m) ^ 3 :=
        advJob_maxDeadline hm hinv.len_pos hinv.bound_τ
      have ht_le_max : t_cur ≤ τs.length * (2 * m) ^ 3 := by
        rw [← hX₀time, ← hmaxD]
        exact A.runUntil_time_le _ _ X₀ (by simpa [S, OnlineAlgorithm.run_eq_runUntil] using hX₀)
      have heven_max : (τs.length * (2 * m) ^ 3) % 2 = 0 := by
        have : τs.length * (2 * m) ^ 3 = 2 * (τs.length * (4 * m ^ 3)) := by ring
        omega
      have hnew_bound : nextOddGt t_cur ≤ τs.length * (2 * m) ^ 3 + 1 :=
        nextOddGt_le_of_even ht_le_max heven_max
      have hnew_gt_t : t_cur < nextOddGt t_cur := nextOddGt_gt t_cur
      -- Build `AdvTraceInv` for `(τs ++ [nextOddGt t_cur], ts ++ [t_cur])`.
      have hτ_le_last : ∀ r ∈ τs, r ≤ τs[τs.length - 1]'(by have := hinv.len_pos; omega) := by
        intro x hx
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
        rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with heq | hlt
        · simp [heq]
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hinv.strict_τ) idx (τs.length - 1)
            hidx (by omega) hlt)
      have hstrict' : (τs ++ [nextOddGt t_cur]).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨hinv.strict_τ, List.pairwise_singleton _ _, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb; subst hb
        have h1 := hτ_le_last a ha
        rw [hlast] at hlo_le
        omega
      have hbound' : ∀ (r : ℕ) (hr : r < (τs ++ [nextOddGt t_cur]).length),
          (τs ++ [nextOddGt t_cur])[r] ≤ r * (2 * m) ^ 3 + 1 := by
        intro r hr
        simp only [List.length_append, List.length_singleton] at hr
        by_cases hlt : r < τs.length
        · rw [List.getElem_append_left hlt]; exact hinv.bound_τ r hlt
        · have heq : r = τs.length := by omega
          subst heq
          simpa using hnew_bound
      -- Prefix correspondence between `S` and `S'` up to `t_cur`.
      set τs' := τs ++ [nextOddGt t_cur]
      set S' := A.run (advJob m τs') (advJobSet m τs'.length)
      have hmaxD' :
          maxDeadline (advJob m τs') (advJobSet m τs'.length) = τs'.length * (2 * m) ^ 3 :=
        advJob_maxDeadline hm (by simp [τs']) hbound'
      have ht_le_max' : t_cur ≤ maxDeadline (advJob m τs') (advJobSet m τs'.length) := by
        rw [hmaxD']
        have : τs.length * (2 * m) ^ 3 ≤ τs'.length * (2 * m) ^ 3 :=
          Nat.mul_le_mul_right _ (by simp [τs'])
        omega
      have hprefix_eq : A.runUntil (arrivalsAt (advJob m τs') (advJobSet m τs'.length)) t_cur =
          A.runUntil (arrivalsAt (advJob m τs) (advJobSet m τs.length)) t_cur := by
        apply A.runUntil_eq_of_arrivals_eq
        intro t ht
        simpa [τs'] using arrivalsAt_advJob_prefix hm hinv.bound_τ hnew_bound hnew_gt_t t ht
      obtain ⟨tail, hS_split, htail_gt⟩ :=
        A.runUntil_split_after (arrivalsAt (advJob m τs) (advJobSet m τs.length))
          (show t_cur ≤ maxDeadline (advJob m τs) (advJobSet m τs.length) by
            rw [hmaxD]; exact ht_le_max)
      obtain ⟨tail', hS'_split, htail'_gt⟩ :=
        A.runUntil_split_after (arrivalsAt (advJob m τs') (advJobSet m τs'.length)) ht_le_max'
      have hmem_le_iff : ∀ X, X.time ≤ t_cur → (X ∈ S' ↔ X ∈ S) := by
        intro X hXt
        simp only [S', S, OnlineAlgorithm.run_eq_runUntil, hS_split, hS'_split, hprefix_eq,
          List.mem_append]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact absurd (htail'_gt X h).1 (by omega)
        · rintro (h | h)
          · exact Or.inl h
          · exact absurd (htail_gt X h).1 (by omega)
      have hinv' : AdvTraceInv A m τs' (ts ++ [t_cur]) := by
        refine ⟨by simp [τs'], by simp [τs', hinv.ts_len], hstrict', hbound', ?_, ?_⟩
        · intro r hr
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hrold : r < ts.length
          · obtain ⟨h1, h2, h3⟩ := hinv.step_t r hrold
            have hr1 : r + 1 < τs.length := by have := hinv.ts_len; omega
            rw [List.getElem_append_left (by omega : r < τs.length),
              List.getElem_append_left hrold, List.getElem_append_left hr1]
            exact ⟨h1, h2, h3⟩
          · have hreq : r = ts.length := by omega
            have hr_last : r = τs.length - 1 := by have := hinv.ts_len; omega
            have hr1 : r + 1 = τs.length := by have := hinv.ts_len; omega
            rw [List.getElem_append_left (by omega : r < τs.length)]
            have hget_t : (ts ++ [t_cur])[r]'(by simp; omega) = t_cur := by simp [hreq]
            have hget_next : τs'[r + 1]'(by simp [τs']; omega) = nextOddGt t_cur := by
              simp [τs', hr1]
            have hget_τ : τs[r]'(by omega) =
                τs[τs.length - 1]'(by have := hinv.len_pos; omega) := by congr 1
            rw [hget_t, hget_next]
            refine ⟨?_, by simpa [hr1] using ht_le_max, rfl⟩
            rw [hlast] at hlo_le
            rw [hget_τ]
            exact hlo_le
        · intro r hr
          simp only [List.length_append, List.length_singleton] at hr
          by_cases hrold : r < ts.length
          · obtain ⟨h1, h2, h3⟩ := hinv.step_t r hrold
            obtain ⟨⟨X, hX, hXt, hXtime⟩, hmin_r⟩ := hinv.large_at_t r hrold
            have htr_le_tcur : ts[r] ≤ t_cur := by
              have hτ_next_le : τs[r + 1]'(by have := hinv.ts_len; omega) ≤
                  τs[τs.length - 1]'(by have := hinv.len_pos; omega) :=
                hτ_le_last _ (List.getElem_mem _)
              have hgt_r : ts[r] < nextOddGt ts[r] := nextOddGt_gt _
              rw [hlast] at hlo_le
              omega
            rw [List.getElem_append_left hrold]
            refine ⟨⟨X, (hmem_le_iff X (by omega)).mpr hX, hXt, hXtime⟩, ?_⟩
            intro Y hY hYt hYge
            by_cases hYle : Y.time ≤ t_cur
            · rw [List.getElem_append_left (by have := hinv.ts_len; omega)] at hYge
              exact hmin_r Y ((hmem_le_iff Y hYle).mp hY) hYt hYge
            · omega
          · have hreq : r = ts.length := by omega
            have hr_last : r = τs.length - 1 := by have := hinv.ts_len; omega
            have hget_t : (ts ++ [t_cur])[r]'(by simp; omega) = t_cur := by simp [hreq]
            rw [hget_t]
            refine ⟨⟨X₀, (hmem_le_iff X₀ (le_of_eq hX₀time)).mpr hX₀, hX₀t, hX₀time⟩, ?_⟩
            intro Y hY hYt hYge
            by_cases hYle : Y.time ≤ t_cur
            · rw [List.getElem_append_left (by have := hinv.ts_len; omega)] at hYge
              have hget_τ : τs[r]'(by have := hinv.ts_len; omega) =
                  τs[τs.length - 1]'(by have := hinv.len_pos; omega) := by congr 1
              rw [hlast] at hmin
              exact hmin Y ((hmem_le_iff Y hYle).mp hY) hYt (hget_τ ▸ hYge)
            · omega
      have hrec := ih τs' (ts ++ [t_cur]) hinv'
      simp only [hres]
      refine ⟨hrec.1, ?_, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1, ?_⟩
      · have hlen' : τs'.length = τs.length + 1 := by simp [τs']
        have := hrec.2.1; omega
      · intro hfalse
        obtain ⟨h1, h2⟩ := hrec.2.2.2.2.2.2 hfalse
        have hlen' : τs'.length = τs.length + 1 := by simp [τs']
        exact ⟨by omega, h2⟩

/-- Helper: counting jobs covered by a list of batches with capacity `≤ 1` and disjoint job sets. -/
private theorem card_covered_by_cap_one {S : List (Batch ℕ (Fin 2))} {U : Finset ℕ}
    (hcov : ∀ j ∈ U, ∃ X ∈ S, j ∈ X.jobs)
    (hcap : ∀ X ∈ S, X.jobs.card ≤ 1) :
    U.card ≤ S.length := by
  induction S generalizing U with
  | nil =>
    have hemp : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro j hj; obtain ⟨X, hX, _⟩ := hcov j hj; simp at hX
    subst hemp; simp
  | cons X tl ih =>
    have htl := ih (U := U \ X.jobs)
      (fun j hj ↦ by
        rw [Finset.mem_sdiff] at hj
        obtain ⟨Y, hY, hjY⟩ := hcov j hj.1
        rcases List.mem_cons.mp hY with rfl | hYtl
        · exact absurd hjY hj.2
        · exact ⟨Y, hYtl, hjY⟩)
      (fun Y hY ↦ hcap Y (List.mem_cons_of_mem X hY))
    have hX := hcap X List.mem_cons_self
    have hsub : U ⊆ (U \ X.jobs) ∪ X.jobs := by
      intro j hj; by_cases h : j ∈ X.jobs <;> simp [hj, h]
    have hcard := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    simp only [List.length_cons]
    omega

/-- Cost decomposition of any schedule on `advCost m`:
`scheduleCost = smallCount + (2 * m) * largeCount`. -/
private theorem advCost_scheduleCost_eq (m : ℕ) (S : List (Batch ℕ (Fin 2))) :
    scheduleCost (advCost m) S =
      ((S.filter fun X ↦ decide (X.machineType.val = 0)).length : ℝ) +
      (2 * m : ℝ) * ((S.filter fun X ↦ decide (X.machineType.val = 1)).length : ℝ) := by
  induction S with
  | nil => simp
  | cons X tl ih =>
    simp only [scheduleCost_cons, ih]
    rcases X with ⟨jobs, k, time⟩
    fin_cases k
    · simp [advCost]; ring
    · simp [advCost]; ring

/-- Internal `Fin 2` version of `adversary_ratio_bound` on `(advCap m, advCost m)`. -/
private theorem adversary_ratio_bound_aux {m : ℕ} (hm : 2 ≤ m) (A : OnlineAlgorithm (Fin 2))
    (hvalid : A.IsValidOnAgreeable (advCap m)) :
    ∃ (job : ℕ → Job) (J : Finset ℕ),
      Agreeable job J ∧
      0 < optCost (advCap m) (advCost m) job J ∧
      ((2 * m : ℝ) / (m + 1)) * optCost (advCap m) (advCost m) job J ≤
        scheduleCost (advCost m) (A.run job J) := by
  -- Start adversary with `τs = [1]`, `ts = []`, `steps = 2 * m - 1`.
  have hinit : AdvTraceInv A m [1] [] := by
    refine ⟨by simp, by simp, List.pairwise_singleton _ _, ?_,
      fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
    intro r hr
    have hr0 : r = 0 := by simp at hr; omega
    subst hr0; simp
  set res := buildAdversary A m (2 * m - 1) [1] []
  set τf := res.1
  set tf := res.2.1
  set stopped := res.2.2
  have hspec := buildAdversary_spec A hm hvalid (2 * m - 1) [1] [] hinit
  change 0 < τf.length ∧
      τf.length ≤ [1].length + (2 * m - 1) ∧
      τf.Pairwise (· < ·) ∧
      (∀ (r : ℕ) (hr : r < τf.length), τf[r] ≤ r * (2 * m) ^ 3 + 1) ∧
      (∀ (r : ℕ) (hr : r < tf.length),
        ∃ hrτ : r < τf.length,
          τf[r] ≤ tf[r] ∧ tf[r] ≤ (r + 1) * (2 * m) ^ 3 ∧
          (∀ hr1 : r + 1 < τf.length, τf[r + 1] = nextOddGt tf[r]) ∧
          let S := A.run (advJob m τf) (advJobSet m τf.length)
          (∃ X ∈ S, X.machineType.val = 1 ∧ X.time = tf[r]) ∧
          (∀ X ∈ S, X.machineType.val = 1 → τf[r] ≤ X.time → tf[r] ≤ X.time)) ∧
      (stopped = true →
        ∀ (hpos : 0 < τf.length),
          ∀ X ∈ A.run (advJob m τf) (advJobSet m τf.length),
            X.machineType.val = 1 → X.time < τf[τf.length - 1]'(by omega)) ∧
      (stopped = false → τf.length = [1].length + (2 * m - 1) ∧ tf.length = τf.length) at hspec
  obtain ⟨hlen_pos, hlen_le, hstrict, hbound, htf_spec, hcase1, hcase2⟩ := hspec
  have hlen_le_2m : τf.length ≤ 2 * m := by simp only [List.length_singleton] at hlen_le; omega
  set job := advJob m τf
  set J := advJobSet m τf.length
  set S := A.run job J
  have hagree : Agreeable job J := advJob_agreeable hm hstrict hbound
  have hS_valid : IsValidSchedule (advCap m) job J S :=
    (OnlineAlgorithm.isValidOnAgreeable_iff A (advCap m)).mp hvalid job J hagree
  have hG_pos : 0 < 4 * m ^ 3 := groupSize_pos hm
  -- `0 < optCost` since `J` is nonempty and every machine type has cost `≥ 1`.
  have hopt_pos : 0 < optCost (advCap m) (advCost m) job J := by
    have h1 : (1 : ℝ) ≤ optCost (advCap m) (advCost m) job J := by
      apply le_optCost (⟨0, by omega⟩ : Fin 2) (advCap_pos m hm _)
      intro S₀ hS₀
      have h0mem : 0 ∈ J := Finset.mem_range.mpr (Nat.mul_pos hlen_pos hG_pos)
      obtain ⟨X, hX, _⟩ := hS₀.covers 0 h0mem
      cases S₀ with
      | nil => simp at hX
      | cons Y tl =>
        rw [scheduleCost_cons]
        have hY := advCost_ge_one m hm Y.machineType
        have htl := scheduleCost_nonneg (advCost_nonneg m hm) tl
        linarith
    linarith
  refine ⟨job, J, hagree, hopt_pos, ?_⟩
  cases hstop : stopped with
  | true =>
    -- Case 1: No large batch after `τf[L - 1]`. Every job in the last group uses a small batch.
    have hno_large := hcase1 hstop hlen_pos
    let lastG := advGroup m (τf.length - 1)
    let smallLast := S.filter fun X ↦
      decide (X.machineType.val = 0 ∧ τf[τf.length - 1]'(by omega) ≤ X.time)
    have hcov_last : ∀ j ∈ lastG, ∃ X ∈ smallLast, j ∈ X.jobs := by
      intro j hj
      simp only [lastG, advGroup, Finset.mem_Ico] at hj
      have hjJ : j ∈ J := by
        simp only [J, advJobSet, Finset.mem_range]
        have : τf.length - 1 + 1 = τf.length := by omega
        simpa [this] using hj.2
      obtain ⟨X, hX, hjX⟩ := hS_valid.covers j hjJ
      have hdiv : j / (4 * m ^ 3) = τf.length - 1 := by
        have h1 : τf.length - 1 ≤ j / (4 * m ^ 3) := (Nat.le_div_iff_mul_le hG_pos).mpr hj.1
        have h2 : j / (4 * m ^ 3) < τf.length - 1 + 1 := (Nat.div_lt_iff_lt_mul hG_pos).mpr hj.2
        omega
      obtain ⟨hr, hrel, _⟩ := advJob_spec hm hbound hjJ
      have hrel_eq : (job j).release = τf[τf.length - 1]'(by omega) := by
        rw [hrel]; congr 1
      have hwin := (hS_valid.in_window X hX j hjX).1
      have hge : τf[τf.length - 1]'(by omega) ≤ X.time := by omega
      have htype0 : X.machineType.val = 0 := by
        have hlt2 := X.machineType.isLt
        by_contra hne
        have h1 : X.machineType.val = 1 := by omega
        exact absurd (hno_large X hX h1) (not_lt.mpr hge)
      exact ⟨X, List.mem_filter.mpr ⟨hX, by simp [htype0, hge]⟩, hjX⟩
    have hcap1 : ∀ X ∈ smallLast, X.jobs.card ≤ 1 := by
      intro X hX
      have hmem := (List.mem_filter.mp hX).1
      have htype0 : X.machineType.val = 0 := (of_decide_eq_true (List.mem_filter.mp hX).2).1
      have hc := hS_valid.card_le X hmem
      simpa [advCap, htype0] using hc
    have hcard_small : 4 * m ^ 3 ≤ smallLast.length := by
      have hc := card_covered_by_cap_one hcov_last hcap1
      have hlg : lastG.card = 4 * m ^ 3 := by
        simp only [lastG, advGroup, Nat.card_Ico, Nat.add_mul, one_mul, Nat.add_sub_cancel_left]
      omega
    have hsub_small :
        smallLast.length ≤ (S.filter fun X ↦ decide (X.machineType.val = 0)).length := by
      have hsub_f : ∀ (l : List (Batch ℕ (Fin 2))) (p q : Batch ℕ (Fin 2) → Bool),
          (∀ x, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
        intro l p q hpq
        induction l with
        | nil => simp
        | cons x tl ih =>
          by_cases hp : p x = true
          · simp only [List.filter_cons, hp, hpq x hp, ↓reduceIte, List.length_cons]
            exact Nat.add_le_add_right ih 1
          · by_cases hq : q x = true <;>
              simp only [List.filter_cons, hp, hq, ↓reduceIte, Bool.false_eq_true, List.length_cons]
            · omega
            · exact ih
      exact hsub_f S _ _ fun X hX ↦ by simp only [decide_eq_true_eq] at hX ⊢; exact hX.1
    have hcostA : (4 * m ^ 3 : ℝ) ≤ scheduleCost (advCost m) S := by
      rw [advCost_scheduleCost_eq m S]
      have h1 :
          (4 * m ^ 3 : ℝ) ≤ ((S.filter fun X ↦ decide (X.machineType.val = 0)).length : ℝ) := by
        exact_mod_cast le_trans hcard_small hsub_small
      have h2 : (0 : ℝ) ≤ (2 * m : ℝ) *
          ((S.filter fun X ↦ decide (X.machineType.val = 1)).length : ℝ) := by positivity
      linarith
    -- Build OPT upper bound: one large batch per group `r < τf.length` at time `τf[r]`.
    let optS : List (Batch ℕ (Fin 2)) :=
      (List.finRange τf.length).map fun r ↦ ⟨advGroup m r.val, ⟨1, by omega⟩, τf[r]⟩
    have hoptS_valid : IsValidSchedule (advCap m) job J optS := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro X hX j hj
        rcases List.mem_map.mp hX with ⟨r, _, rfl⟩
        rw [advGroup, Finset.mem_Ico] at hj
        simp only [J, advJobSet, Finset.mem_range]
        have : (r.val + 1) * (4 * m ^ 3) ≤ τf.length * (4 * m ^ 3) :=
          Nat.mul_le_mul_right _ r.isLt
        omega
      · intro X hX
        rcases List.mem_map.mp hX with ⟨r, _, rfl⟩
        simp only [advGroup, advCap, Nat.card_Ico, one_ne_zero, ↓reduceIte, Nat.add_mul, one_mul,
          Nat.add_sub_cancel_left]
        have h2 := two_mul_groupSize m
        omega
      · intro X hX j hj
        rcases List.mem_map.mp hX with ⟨r, _, rfl⟩
        rw [advGroup, Finset.mem_Ico] at hj
        have hjJ : j ∈ J := by
          simp only [J, advJobSet, Finset.mem_range]
          have : (r.val + 1) * (4 * m ^ 3) ≤ τf.length * (4 * m ^ 3) :=
            Nat.mul_le_mul_right _ r.isLt
          omega
        obtain ⟨hr, hrel, hdl⟩ := advJob_spec hm hbound hjJ
        have hdiv : j / (4 * m ^ 3) = r.val := by
          have h1 := (Nat.le_div_iff_mul_le hG_pos).mpr hj.1
          have h2 := (Nat.div_lt_iff_lt_mul hG_pos).mpr hj.2
          omega
        have hrel_eq : (job j).release = τf[r] := by rw [hrel]; congr 1
        have hbd := hbound r.val r.isLt
        have h2 : r.val * (2 * m) ^ 3 = 2 * (r.val * (4 * m ^ 3)) := by ring
        exact ⟨le_of_eq hrel_eq, by rw [hdl]; simp only [Fin.getElem_fin]; omega⟩
      · rw [List.pairwise_map]
        have hpw :
            (List.finRange τf.length).Pairwise (fun a b : Fin τf.length ↦ a.val < b.val) := by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hlt
          simp only [List.getElem_finRange]
          exact hlt
        exact hpw.imp fun {a b} hlt ↦ by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          rw [advGroup, Finset.mem_Ico] at hj1 hj2
          have : (a.val + 1) * (4 * m ^ 3) ≤ b.val * (4 * m ^ 3) := Nat.mul_le_mul_right _ hlt
          omega
      · intro j hj
        have hjlt : j < τf.length * (4 * m ^ 3) := Finset.mem_range.mp hj
        have hr : j / (4 * m ^ 3) < τf.length := (Nat.div_lt_iff_lt_mul hG_pos).mpr hjlt
        refine ⟨_, List.mem_map.mpr ⟨⟨j / (4 * m ^ 3), hr⟩, List.mem_finRange _, rfl⟩, ?_⟩
        rw [advGroup, Finset.mem_Ico]
        have h1 := Nat.div_mul_le_self j (4 * m ^ 3)
        have hmod := Nat.mod_lt j hG_pos
        have hdiv := Nat.div_add_mod j (4 * m ^ 3)
        have hmul : (j / (4 * m ^ 3) + 1) * (4 * m ^ 3) =
            (4 * m ^ 3) * (j / (4 * m ^ 3)) + 4 * m ^ 3 := by ring
        exact ⟨h1, by rw [hmul]; omega⟩
    have hopt_le : optCost (advCap m) (advCost m) job J ≤ 4 * (m : ℝ) ^ 2 := by
      have h1 := optCost_le (advCost_nonneg m hm) hoptS_valid
      have hsc : scheduleCost (advCost m) optS = (τf.length : ℝ) * (2 * m : ℝ) := by
        rw [scheduleCost_eq_sum]
        have hmap : optS.map (fun X ↦ advCost m X.machineType) =
            List.replicate τf.length (2 * m : ℝ) := by
          apply List.ext_getElem (by simp [optS])
          intro i hi₁ hi₂
          simp [optS, advCost]
        rw [hmap, List.sum_replicate, nsmul_eq_mul]
      have hle2 : (τf.length : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast hlen_le_2m
      have hm_nn : (0 : ℝ) ≤ 2 * m := by positivity
      nlinarith
    have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hdiv_le2 : ((2 * m : ℝ) / (m + 1)) ≤ 2 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < m + 1)]
      linarith
    have hopt_nn : 0 ≤ optCost (advCap m) (advCost m) job J := le_of_lt hopt_pos
    have hstep1 : ((2 * m : ℝ) / (m + 1)) * optCost (advCap m) (advCost m) job J ≤
        2 * optCost (advCap m) (advCost m) job J :=
      mul_le_mul_of_nonneg_right hdiv_le2 hopt_nn
    nlinarith
  | false =>
    -- Case 2: All `2 * m` groups have large batches at times `tf[0], ..., tf[2m - 1]`.
    obtain ⟨hτ_len, htf_len⟩ := hcase2 hstop
    have hτ_2m : τf.length = 2 * m := by simp only [List.length_singleton] at hτ_len; omega
    have htf_2m : tf.length = 2 * m := by omega
    let τAt (r : ℕ) : ℕ := τf.getD r 0
    let tAt (r : ℕ) : ℕ := tf.getD r 0
    have hτAt : ∀ (r : ℕ) (hr : r < 2 * m), τAt r = τf[r]'(by omega) := fun r hr ↦ by
      simp [τAt, List.getD, show r < τf.length by omega]
    have htAt : ∀ (r : ℕ) (hr : r < 2 * m), tAt r = tf[r]'(by omega) := fun r hr ↦ by
      simp [tAt, List.getD, show r < tf.length by omega]
    have hphase_props : ∀ (r : ℕ) (hr : r < 2 * m),
        τAt r ≤ tAt r ∧ tAt r ≤ (r + 1) * (2 * m) ^ 3 ∧
        (r + 1 < 2 * m → τAt (r + 1) = nextOddGt (tAt r)) ∧
        (∃ X ∈ S, X.machineType.val = 1 ∧ X.time = tAt r) ∧
        (∀ X ∈ S, X.machineType.val = 1 → τAt r ≤ X.time → tAt r ≤ X.time) := by
      intro r hr
      obtain ⟨hrτ, h1, h2, h3, h4, h5⟩ := htf_spec r (by omega)
      rw [hτAt r hr, htAt r hr]
      refine ⟨h1, h2, fun hr1 ↦ ?_, h4, h5⟩
      rw [hτAt (r + 1) hr1]
      exact h3 (by omega)
    have hτ_lt_next : ∀ (r : ℕ) (hr : r + 1 < 2 * m), τAt r < τAt (r + 1) := by
      intro r hr
      obtain ⟨h1, _, h3, _, _⟩ := hphase_props r (by omega)
      have := nextOddGt_gt (tAt r)
      omega
    -- Small batches in phase `r`: `τAt r ≤ X.time` (and `< τAt (r + 1)` if `r + 1 < 2m`).
    let inPhase (r : Fin (2 * m)) (t : ℕ) : Bool :=
      if h : r.val + 1 < 2 * m then
        decide (τAt r.val ≤ t ∧ t < τAt (r.val + 1))
      else
        decide (τAt r.val ≤ t)
    let q (r : Fin (2 * m)) : ℕ :=
      (S.filter fun X ↦ decide (X.machineType.val = 0) && inPhase r X.time).length
    -- `inPhase` predicates are mutually exclusive across distinct `r : Fin (2 * m)`.
    have hphase_disj : ∀ r₁ r₂ : Fin (2 * m), r₁ ≠ r₂ → ∀ t : ℕ,
        ¬ (inPhase r₁ t = true ∧ inPhase r₂ t = true) := by
      have hτ_mono : ∀ {a b : ℕ}, a ≤ b → b < 2 * m → τAt a ≤ τAt b := by
        intro a b hab hb
        rw [hτAt a (by omega), hτAt b hb]
        rcases Nat.eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_iff_getElem.mp hstrict) a b (by omega) (by omega) hlt)
      intro r₁ r₂ hne t ⟨h1, h2⟩
      have hv : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h)
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · have hr1 : r₁.val + 1 < 2 * m := by omega
        simp only [inPhase, hr1, ↓reduceDIte, decide_eq_true_eq] at h1
        have h2ge : τAt r₂.val ≤ t := by
          simp only [inPhase] at h2
          split_ifs at h2 <;> simp only [decide_eq_true_eq] at h2
          · exact h2.1
          · exact h2
        have hle : τAt (r₁.val + 1) ≤ τAt r₂.val := hτ_mono (by omega) r₂.isLt
        omega
      · have hr2 : r₂.val + 1 < 2 * m := by omega
        simp only [inPhase, hr2, ↓reduceDIte, decide_eq_true_eq] at h2
        have h1ge : τAt r₁.val ≤ t := by
          simp only [inPhase] at h1
          split_ifs at h1 <;> simp only [decide_eq_true_eq] at h1
          · exact h1.1
          · exact h1
        have hle : τAt (r₂.val + 1) ≤ τAt r₁.val := hτ_mono (by omega) r₁.isLt
        omega
    -- Sum of `q r` is at most total number of small batches in `S`.
    have hsum_q_le : (∑ r : Fin (2 * m), q r) ≤
        (S.filter fun X ↦ decide (X.machineType.val = 0)).length := by
      have haux : ∀ (L : List (Batch ℕ (Fin 2))),
          (∑ r : Fin (2 * m),
            (L.filter fun X ↦ decide (X.machineType.val = 0) && inPhase r X.time).length) ≤
          (L.filter fun X ↦ decide (X.machineType.val = 0)).length := by
        intro L
        induction L with
        | nil => simp
        | cons X tl ih =>
          by_cases h0 : X.machineType.val = 0
          · simp only [List.filter_cons, h0, decide_true, Bool.true_and]
            have hstep : ∀ r : Fin (2 * m),
                ((if inPhase r X.time = true then X :: tl.filter
                    (fun Y ↦ decide (Y.machineType.val = 0) && inPhase r Y.time)
                  else tl.filter
                    (fun Y ↦ decide (Y.machineType.val = 0) && inPhase r Y.time)).length) =
                (if inPhase r X.time = true then 1 else 0) +
                  (tl.filter fun Y ↦
                    decide (Y.machineType.val = 0) && inPhase r Y.time).length := by
              intro r; split_ifs <;> simp [Nat.add_comm]
            have hsum_eq : (∑ r : Fin (2 * m),
                ((if inPhase r X.time = true then X :: tl.filter
                    (fun Y ↦ decide (Y.machineType.val = 0) && inPhase r Y.time)
                  else tl.filter
                    (fun Y ↦ decide (Y.machineType.val = 0) && inPhase r Y.time)).length)) =
                (∑ r : Fin (2 * m), if inPhase r X.time = true then 1 else 0) +
                (∑ r : Fin (2 * m), (tl.filter fun Y ↦
                  decide (Y.machineType.val = 0) && inPhase r Y.time).length) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun r _ ↦ hstep r
            rw [hsum_eq]
            simp only [↓reduceIte, List.length_cons]
            have hsum_ind : (∑ r : Fin (2 * m), if inPhase r X.time = true then 1 else 0) ≤ 1 := by
              rw [Finset.sum_boole, Nat.cast_id]
              rw [Finset.card_le_one]
              intro r₁ hr₁ r₂ hr₂
              by_contra hne
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
              exact hphase_disj r₁ r₂ hne X.time ⟨hr₁, hr₂⟩
            omega
          · simp only [List.filter_cons, h0, decide_false, Bool.false_and]
            exact ih
      exact haux S
    -- At least `2 * m` large batches in `S` (distinct times `tAt 0 < tAt 1 < ... < tAt (2m - 1)`).
    have hlarge_ge : 2 * m ≤ (S.filter fun X ↦ decide (X.machineType.val = 1)).length := by
      have ht_strict : ∀ r₁ r₂ : Fin (2 * m), r₁.val < r₂.val → tAt r₁.val < tAt r₂.val := by
        intro r₁ r₂ hlt
        have hstep1 : tAt r₁.val < τAt (r₁.val + 1) := by
          rw [(hphase_props r₁.val r₁.isLt).2.2.1 (by omega)]
          exact nextOddGt_gt _
        have hstep2 : τAt (r₁.val + 1) ≤ τAt r₂.val := by
          rw [hτAt (r₁.val + 1) (by omega), hτAt r₂.val r₂.isLt]
          rcases Nat.eq_or_lt_of_le (show r₁.val + 1 ≤ r₂.val by omega) with heq | hlt2
          · simp only [heq, le_refl]
          · exact le_of_lt ((List.pairwise_iff_getElem.mp hstrict)
              (r₁.val + 1) r₂.val (by omega) (by omega) hlt2)
        have hstep3 := (hphase_props r₂.val r₂.isLt).1
        omega
      let largeTimes := ((S.filter fun X ↦ decide (X.machineType.val = 1)).map Batch.time).toFinset
      have hsub : (Finset.univ.image fun r : Fin (2 * m) ↦ tAt r.val) ⊆ largeTimes := by
        intro t ht
        rcases Finset.mem_image.mp ht with ⟨r, _, rfl⟩
        obtain ⟨X, hX, hXt, hXtime⟩ := (hphase_props r.val r.isLt).2.2.2.1
        exact List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨X, List.mem_filter.mpr ⟨hX, by simp [hXt]⟩, hXtime⟩)
      have hinj : Function.Injective (fun r : Fin (2 * m) ↦ tAt r.val) := by
        intro r₁ r₂ heq
        by_contra hne
        have hv : r₁.val ≠ r₂.val := fun h ↦ hne (Fin.ext h)
        rcases lt_or_gt_of_ne hv with h1 | h2
        · exact absurd heq (ne_of_lt (ht_strict r₁ r₂ h1))
        · exact absurd heq.symm (ne_of_lt (ht_strict r₂ r₁ h2))
      have hcard1 : (Finset.univ.image fun r : Fin (2 * m) ↦ tAt r.val).card = 2 * m := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      have hcard2 := Finset.card_le_card hsub
      have hcard3 : largeTimes.card ≤ (S.filter fun X ↦ decide (X.machineType.val = 1)).length := by
        simpa [largeTimes] using List.toFinset_card_le
          ((S.filter fun X ↦ decide (X.machineType.val = 1)).map Batch.time)
      omega
    -- Lower bound on `scheduleCost S`: `4m^2 + ∑ q r ≤ scheduleCost S`.
    have hcostA : 4 * (m : ℝ) ^ 2 + ∑ r : Fin (2 * m), (q r : ℝ) ≤
        scheduleCost (advCost m) S := by
      rw [advCost_scheduleCost_eq m S]
      have hq_r : ∑ r : Fin (2 * m), (q r : ℝ) ≤
          ((S.filter fun X ↦ decide (X.machineType.val = 0)).length : ℝ) := by
        exact_mod_cast hsum_q_le
      have hl_r : (2 * m : ℝ) ≤ ((S.filter fun X ↦ decide (X.machineType.val = 1)).length : ℝ) := by
        exact_mod_cast hlarge_ge
      nlinarith
    -- Key Counting Lemma: for `r + 1 < 2m`, `earlyJobs r` has cardinality `≤ q r + 1`.
    let earlyJobs (r : ℕ) : Finset ℕ := (advGroup m r).filter fun j ↦ 2 * j + 2 < τAt (r + 1)
    have hEarly : ∀ (r : Fin (2 * m)) (hr1 : r.val + 1 < 2 * m),
        (earlyJobs r.val).card ≤ q r + 1 := by
      intro r hr1
      let Aset := (earlyJobs r.val).filter fun j ↦ 2 * j + 2 < tAt r.val
      let Bset := (earlyJobs r.val).filter fun j ↦ ¬ (2 * j + 2 < tAt r.val)
      have hsplit_card : (earlyJobs r.val).card = Aset.card + Bset.card := by
        have hdisj_ab : Disjoint Aset Bset := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [Aset, Bset, Finset.mem_filter] at hx1 hx2
          exact hx2.2 hx1.2
        have hunion_ab : Aset ∪ Bset = earlyJobs r.val := by
          ext x; simp only [Aset, Bset, Finset.mem_union, Finset.mem_filter]
          tauto
        rw [← hunion_ab, Finset.card_union_of_disjoint hdisj_ab]
      -- `Bset.card ≤ 1` since even deadlines `2j + 2 ∈ [tAt r, nextOddGt (tAt r))` are unique.
      have hB_le : Bset.card ≤ 1 := by
        rw [Finset.card_le_one]
        intro j₁ hj₁ j₂ hj₂
        simp only [Bset, earlyJobs, Finset.mem_filter] at hj₁ hj₂
        have hτnext := (hphase_props r.val r.isLt).2.2.1 hr1
        have heq := eq_of_even_in_nextOddGt (t := tAt r.val)
          (x := 2 * j₁ + 2) (y := 2 * j₂ + 2) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        omega
      -- `Aset.card ≤ q r` because every `j ∈ Aset` is covered by a small batch in phase `r`.
      have hA_le : Aset.card ≤ q r := by
        apply card_covered_by_cap_one
        · intro j hj
          simp only [Aset, earlyJobs, Finset.mem_filter, advGroup, Finset.mem_Ico] at hj
          have hjJ : j ∈ J := by
            simp only [J, advJobSet, Finset.mem_range]
            have : (r.val + 1) * (4 * m ^ 3) ≤ τf.length * (4 * m ^ 3) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          obtain ⟨X, hX, hjX⟩ := hS_valid.covers j hjJ
          have hdiv : j / (4 * m ^ 3) = r.val := by
            have h1 := (Nat.le_div_iff_mul_le hG_pos).mpr hj.1.1.1
            have h2 := (Nat.div_lt_iff_lt_mul hG_pos).mpr hj.1.1.2
            omega
          obtain ⟨hr', hrel, hdl⟩ := advJob_spec hm hbound hjJ
          have hrel_eq : (job j).release = τAt r.val := by
            rw [hrel, hτAt r.val r.isLt]; congr 1
          have hwin := hS_valid.in_window X hX j hjX
          rw [hrel_eq, hdl] at hwin
          have hXt_ge : τAt r.val ≤ X.time := hwin.1
          have hXt_lt_t : X.time < tAt r.val := by omega
          have hXt_lt_next : X.time < τAt (r.val + 1) := by omega
          have htype0 : X.machineType.val = 0 := by
            have hlt2 := X.machineType.isLt
            by_contra hne
            have h1 : X.machineType.val = 1 := by omega
            have hge := (hphase_props r.val r.isLt).2.2.2.2 X hX h1 hXt_ge
            omega
          refine ⟨X, List.mem_filter.mpr ⟨hX, ?_⟩, hjX⟩
          simp [inPhase, hr1, htype0, hXt_ge, hXt_lt_next]
        · intro X hX
          have hmem := (List.mem_filter.mp hX).1
          have htype0 : X.machineType.val = 0 := by
            have hf := (List.mem_filter.mp hX).2
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
            exact hf.1
          simpa [advCap, htype0] using hS_valid.card_le X hmem
      omega
    -- Helper: build a valid schedule for a paired block `(r, r + 1)` (`r + 1 < 2m`):
    -- singleton small batches for `earlyJobs r`, plus ONE large batch at `τAt (r + 1)` for
    -- `(advGroup m r \ earlyJobs r) ∪ advGroup m (r + 1)`.
    let pairSchedule (r : ℕ) : List (Batch ℕ (Fin 2)) :=
      ((earlyJobs r).toList.map fun j ↦ ⟨{j}, ⟨0, by omega⟩, 2 * j + 2⟩) ++
      [⟨(advGroup m r \ earlyJobs r) ∪ advGroup m (r + 1), ⟨1, by omega⟩, τAt (r + 1)⟩]
    have hpair_valid : ∀ (r : ℕ) (hr1 : r + 1 < 2 * m),
        IsValidSchedule (advCap m) job (advGroup m r ∪ advGroup m (r + 1))
          (pairSchedule r) ∧
        scheduleCost (advCost m) (pairSchedule r) =
          ((earlyJobs r).card : ℝ) + (2 * m : ℝ) := by
      intro r hr1
      have hdisj_groups : Disjoint (advGroup m r) (advGroup m (r + 1)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        rw [advGroup, Finset.mem_Ico] at hj1 hj2
        omega
      have hsub_early : earlyJobs r ⊆ advGroup m r := Finset.filter_subset _ _
      have hdisj_eb :
          Disjoint (earlyJobs r) ((advGroup m r \ earlyJobs r) ∪ advGroup m (r + 1)) := by
        rw [Finset.disjoint_union_right]
        exact ⟨disjoint_sdiff_self_right, hdisj_groups.mono_left hsub_early⟩
      have hunion_eq : earlyJobs r ∪ ((advGroup m r \ earlyJobs r) ∪ advGroup m (r + 1)) =
          advGroup m r ∪ advGroup m (r + 1) := by
        rw [← Finset.union_assoc, Finset.union_sdiff_of_subset hsub_early]
      have hsmall_val : IsValidSchedule (advCap m) job (earlyJobs r)
          ((earlyJobs r).toList.map fun j ↦ ⟨{j}, ⟨0, by omega⟩, 2 * j + 2⟩) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro X hX; rcases List.mem_map.mp hX with ⟨j, hj, rfl⟩
          exact Finset.singleton_subset_iff.mpr (Finset.mem_toList.mp hj)
        · intro X hX; rcases List.mem_map.mp hX with ⟨j, _, rfl⟩; simp [advCap]
        · intro X hX j' hj'
          rcases List.mem_map.mp hX with ⟨j, hj, rfl⟩
          have hjj : j' = j := Finset.mem_singleton.mp hj'
          subst hjj
          have hj_grp : j' ∈ advGroup m r := hsub_early (Finset.mem_toList.mp hj)
          have hjJ : j' ∈ J := by
            rw [advGroup, Finset.mem_Ico] at hj_grp
            simp only [J, advJobSet, Finset.mem_range]
            have : (r + 1) * (4 * m ^ 3) ≤ τf.length * (4 * m ^ 3) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          obtain ⟨_, _, hdl⟩ := advJob_spec hm hbound hjJ
          exact ⟨by rw [← hdl]; exact (job j').release_le_deadline, le_of_eq hdl.symm⟩
        · rw [List.pairwise_map]
          exact (Finset.nodup_toList _).imp fun hne ↦ Finset.disjoint_singleton.mpr hne
        · intro j hj
          exact ⟨_, List.mem_map.mpr ⟨j, Finset.mem_toList.mpr hj, rfl⟩,
            Finset.mem_singleton_self j⟩
      have hlarge_val : IsValidSchedule (advCap m) job
          ((advGroup m r \ earlyJobs r) ∪ advGroup m (r + 1))
          [⟨(advGroup m r \ earlyJobs r) ∪ advGroup m (r + 1), ⟨1, by omega⟩, τAt (r + 1)⟩] := by
        refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
        · intro X hX; rcases List.mem_singleton.mp hX with rfl; exact Finset.Subset.refl _
        · intro X hX
          rcases List.mem_singleton.mp hX with rfl
          simp only [advCap, one_ne_zero, ↓reduceIte]
          have hc1 : (advGroup m r \ earlyJobs r).card ≤ 4 * m ^ 3 := by
            have h1 := Finset.card_le_card
              (Finset.sdiff_subset (s := advGroup m r) (t := earlyJobs r))
            have h2 : (advGroup m r).card = 4 * m ^ 3 := by
              simp [advGroup, Nat.card_Ico, Nat.add_mul]
            omega
          have hc2 : (advGroup m (r + 1)).card = 4 * m ^ 3 := by
            simp [advGroup, Nat.card_Ico, Nat.add_mul]
          have hc := Finset.card_union_le (advGroup m r \ earlyJobs r) (advGroup m (r + 1))
          have h2 := two_mul_groupSize m
          omega
        · intro X hX j hj
          rcases List.mem_singleton.mp hX with rfl
          rcases Finset.mem_union.mp hj with hj1 | hj2
          · rw [Finset.mem_sdiff] at hj1
            have hj_grp := hj1.1
            have hnot_e : ¬ (2 * j + 2 < τAt (r + 1)) := fun hlt ↦
              hj1.2 (Finset.mem_filter.mpr ⟨hj_grp, hlt⟩)
            rw [advGroup, Finset.mem_Ico] at hj_grp
            have hjJ : j ∈ J := by
              simp only [J, advJobSet, Finset.mem_range]
              have : (r + 1) * (4 * m ^ 3) ≤ τf.length * (4 * m ^ 3) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            obtain ⟨_, hrel, hdl⟩ := advJob_spec hm hbound hjJ
            have hdiv : j / (4 * m ^ 3) = r := by
              have h1 := (Nat.le_div_iff_mul_le hG_pos).mpr hj_grp.1
              have h2 := (Nat.div_lt_iff_lt_mul hG_pos).mpr hj_grp.2
              omega
            have hrel_eq : (job j).release = τAt r := by
              rw [hrel, hτAt r (by omega)]; congr 1
            have hlt_τ := hτ_lt_next r hr1
            exact ⟨by dsimp only; omega, by rw [hdl]; dsimp only; omega⟩
          · rw [advGroup, Finset.mem_Ico] at hj2
            have hjJ : j ∈ J := by
              simp only [J, advJobSet, Finset.mem_range]
              have : (r + 1 + 1) * (4 * m ^ 3) ≤ τf.length * (4 * m ^ 3) :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            obtain ⟨_, hrel, hdl⟩ := advJob_spec hm hbound hjJ
            have hdiv : j / (4 * m ^ 3) = r + 1 := by
              have h1 := (Nat.le_div_iff_mul_le hG_pos).mpr hj2.1
              have h2 := (Nat.div_lt_iff_lt_mul hG_pos).mpr hj2.2
              omega
            have hrel_eq : (job j).release = τAt (r + 1) := by
              rw [hrel, hτAt (r + 1) hr1]; congr 1
            have hbd := hbound (r + 1) (by omega)
            rw [← hτAt (r + 1) hr1] at hbd
            have h2 : (r + 1) * (2 * m) ^ 3 = 2 * ((r + 1) * (4 * m ^ 3)) := by ring
            exact ⟨le_of_eq hrel_eq, by rw [hdl]; dsimp only; omega⟩
        · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
      refine ⟨by rw [← hunion_eq]; exact hsmall_val.append hlarge_val hdisj_eb, ?_⟩
      unfold pairSchedule
      rw [scheduleCost_append, scheduleCost_cons, scheduleCost_nil, add_zero, scheduleCost_eq_sum]
      have hmap : (((earlyJobs r).toList.map fun j ↦
          (⟨{j}, ⟨0, by omega⟩, 2 * j + 2⟩ : Batch ℕ (Fin 2))).map
            fun X ↦ advCost m X.machineType) =
          List.replicate (earlyJobs r).card (1 : ℝ) := by
        apply List.ext_getElem (by simp)
        intro i hi₁ hi₂
        simp [advCost]
      rw [hmap, List.sum_replicate, nsmul_eq_mul, mul_one]
      simp [advCost]
    -- Helper: single group `r` scheduled in ONE large batch at `τAt r`.
    have hsingle_valid : ∀ (r : ℕ) (hr : r < 2 * m),
        IsValidSchedule (advCap m) job (advGroup m r)
          [⟨advGroup m r, ⟨1, by omega⟩, τAt r⟩] := by
      intro r hr
      refine ⟨?_, ?_, ?_, List.pairwise_singleton _ _, ?_⟩
      · intro X hX; rcases List.mem_singleton.mp hX with rfl; exact Finset.Subset.refl _
      · intro X hX; rcases List.mem_singleton.mp hX with rfl
        simp only [advCap, one_ne_zero, ↓reduceIte, advGroup, Nat.card_Ico, Nat.add_mul, one_mul,
          Nat.add_sub_cancel_left]
        have h2 := two_mul_groupSize m; omega
      · intro X hX j hj
        rcases List.mem_singleton.mp hX with rfl
        rw [advGroup, Finset.mem_Ico] at hj
        have hjJ : j ∈ J := by
          simp only [J, advJobSet, Finset.mem_range]
          have : (r + 1) * (4 * m ^ 3) ≤ τf.length * (4 * m ^ 3) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        obtain ⟨_, hrel, hdl⟩ := advJob_spec hm hbound hjJ
        have hdiv : j / (4 * m ^ 3) = r := by
          have h1 := (Nat.le_div_iff_mul_le hG_pos).mpr hj.1
          have h2 := (Nat.div_lt_iff_lt_mul hG_pos).mpr hj.2
          omega
        have hrel_eq : (job j).release = τAt r := by rw [hrel, hτAt r hr]; congr 1
        have hbd := hbound r (by omega)
        rw [← hτAt r hr] at hbd
        have h2 : r * (2 * m) ^ 3 = 2 * (r * (4 * m ^ 3)) := by ring
        exact ⟨le_of_eq hrel_eq, by rw [hdl]; dsimp only; omega⟩
      · intro j hj; exact ⟨_, List.mem_singleton_self _, hj⟩
    -- Helper: concatenating schedules over consecutive pairs `pairSchedule (off + 2 * k)`.
    have hblock_chain : ∀ (off count : ℕ), off + 2 * count ≤ 2 * m →
        ∃ B : List (Batch ℕ (Fin 2)),
          IsValidSchedule (advCap m) job
            (Finset.Ico (off * (4 * m ^ 3)) ((off + 2 * count) * (4 * m ^ 3))) B ∧
          scheduleCost (advCost m) B =
            ∑ p ∈ Finset.range count,
              (((earlyJobs (off + 2 * p)).card : ℝ) + (2 * m : ℝ)) := by
      intro off count
      induction count with
      | zero =>
        intro _
        refine ⟨[], ?_, by simp⟩
        simpa using isValidSchedule_empty (advCap m) job
      | succ c ih =>
        intro hle
        obtain ⟨B, hB_val, hB_cost⟩ := ih (by omega)
        obtain ⟨hp_val, hp_cost⟩ := hpair_valid (off + 2 * c) (by omega)
        have hdisj : Disjoint
            (Finset.Ico (off * (4 * m ^ 3)) ((off + 2 * c) * (4 * m ^ 3)))
            (advGroup m (off + 2 * c) ∪ advGroup m (off + 2 * c + 1)) := by
          rw [Finset.disjoint_left]
          intro j hj1 hj2
          simp only [Finset.mem_Ico, Finset.mem_union, advGroup] at hj1 hj2
          rcases hj2 with ⟨h2, _⟩ | ⟨h2, _⟩
          · omega
          · have : (off + 2 * c) * (4 * m ^ 3) ≤ (off + 2 * c + 1) * (4 * m ^ 3) :=
              Nat.mul_le_mul_right _ (by omega)
            omega
        have hunion : Finset.Ico (off * (4 * m ^ 3)) ((off + 2 * c) * (4 * m ^ 3)) ∪
            (advGroup m (off + 2 * c) ∪ advGroup m (off + 2 * c + 1)) =
            Finset.Ico (off * (4 * m ^ 3)) ((off + 2 * (c + 1)) * (4 * m ^ 3)) := by
          ext j
          simp only [Finset.mem_union, Finset.mem_Ico, advGroup]
          have h1 : off * (4 * m ^ 3) ≤ (off + 2 * c) * (4 * m ^ 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : (off + 2 * c) * (4 * m ^ 3) ≤ (off + 2 * c + 1) * (4 * m ^ 3) :=
            Nat.mul_le_mul_right _ (by omega)
          have h3 : (off + 2 * c + 1 + 1) * (4 * m ^ 3) = (off + 2 * (c + 1)) * (4 * m ^ 3) := by
            ring
          have h4 : (off + 2 * c + 1) * (4 * m ^ 3) ≤ (off + 2 * (c + 1)) * (4 * m ^ 3) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        refine ⟨B ++ pairSchedule (off + 2 * c), ?_, ?_⟩
        · rw [← hunion]; exact hB_val.append hp_val hdisj
        · rw [scheduleCost_append, hB_cost, hp_cost, Finset.sum_range_succ]
    -- Solution 2: `off = 0, count = m` covers `[0, 2m * 4m^3) = J`.
    obtain ⟨sol2, hsol2_val, hsol2_cost⟩ := hblock_chain 0 m (by omega)
    have hsol2_J : Finset.Ico (0 * (4 * m ^ 3)) ((0 + 2 * m) * (4 * m ^ 3)) = J := by
      ext j; simp [J, advJobSet, hτ_2m]
    rw [hsol2_J] at hsol2_val
    have hopt_le_2 : optCost (advCap m) (advCost m) job J ≤
        2 * (m : ℝ) ^ 2 + (m : ℝ) + ∑ p : Fin m, (q ⟨2 * p.val, by omega⟩ : ℝ) := by
      have h1 := optCost_le (advCost_nonneg m hm) hsol2_val
      rw [hsol2_cost, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul] at h1
      have hsum_e : ∑ p ∈ Finset.range m, ((earlyJobs (0 + 2 * p)).card : ℝ) ≤
          ∑ p : Fin m, ((q ⟨2 * p.val, by omega⟩ : ℝ) + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun p ↦ ((earlyJobs (0 + 2 * p)).card : ℝ)) m]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        rw [zero_add]
        exact_mod_cast hEarly ⟨2 * p.val, by have := p.isLt; omega⟩
          (show 2 * p.val + 1 < 2 * m by have := p.isLt; omega)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsum_e
      linarith
    -- Solution 1: single group `0` + `off = 1, count = m - 1` + single group `2m - 1`.
    obtain ⟨mid, hmid_val, hmid_cost⟩ := hblock_chain 1 (m - 1) (by omega)
    have h0_val := hsingle_valid 0 (by omega)
    have hlast_val := hsingle_valid (2 * m - 1) (by omega)
    have hdisj_0mid : Disjoint (advGroup m 0)
        (Finset.Ico (1 * (4 * m ^ 3)) ((1 + 2 * (m - 1)) * (4 * m ^ 3))) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [advGroup, Finset.mem_Ico] at hj1 hj2; omega
    have hu1 : advGroup m 0 ∪
        Finset.Ico (1 * (4 * m ^ 3)) ((1 + 2 * (m - 1)) * (4 * m ^ 3)) =
        Finset.Ico 0 ((2 * m - 1) * (4 * m ^ 3)) := by
      ext j
      simp only [Finset.mem_union, advGroup, Finset.mem_Ico]
      have h2 : 1 + 2 * (m - 1) = 2 * m - 1 := by omega
      rw [h2]
      have h1 : 1 * (4 * m ^ 3) ≤ (2 * m - 1) * (4 * m ^ 3) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have h0mid_val : IsValidSchedule (advCap m) job
        (Finset.Ico 0 ((2 * m - 1) * (4 * m ^ 3)))
        ([⟨advGroup m 0, ⟨1, by omega⟩, τAt 0⟩] ++ mid) := by
      rw [← hu1]; exact h0_val.append hmid_val hdisj_0mid
    have hdisj_midlast : Disjoint (Finset.Ico 0 ((2 * m - 1) * (4 * m ^ 3)))
        (advGroup m (2 * m - 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [advGroup, Finset.mem_Ico] at hj1 hj2; omega
    have hu2 : Finset.Ico 0 ((2 * m - 1) * (4 * m ^ 3)) ∪ advGroup m (2 * m - 1) = J := by
      ext j
      simp only [Finset.mem_union, advGroup, Finset.mem_Ico, J, advJobSet, Finset.mem_range, hτ_2m]
      have h1 : 2 * m - 1 + 1 = 2 * m := by omega
      rw [h1]
      have h2 : (2 * m - 1) * (4 * m ^ 3) ≤ (2 * m) * (4 * m ^ 3) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    let sol1 := ([⟨advGroup m 0, ⟨1, by omega⟩, τAt 0⟩] ++ mid) ++
      [⟨advGroup m (2 * m - 1), ⟨1, by omega⟩, τAt (2 * m - 1)⟩]
    have hsol1_val : IsValidSchedule (advCap m) job J sol1 := by
      rw [← hu2]; exact h0mid_val.append hlast_val hdisj_midlast
    have hopt_le_1 : optCost (advCap m) (advCost m) job J ≤
        2 * (m : ℝ) ^ 2 + 3 * (m : ℝ) + ∑ p : Fin m, (q ⟨2 * p.val + 1, by omega⟩ : ℝ) := by
      have h1 := optCost_le (advCost_nonneg m hm) hsol1_val
      have hsc : scheduleCost (advCost m) sol1 =
          4 * (m : ℝ) +
            ∑ p ∈ Finset.range (m - 1), (((earlyJobs (1 + 2 * p)).card : ℝ) + (2 * m : ℝ)) := by
        simp only [sol1, scheduleCost_append, scheduleCost_cons, scheduleCost_nil, add_zero]
        rw [hmid_cost]
        simp only [advCost, one_ne_zero, ↓reduceIte]
        ring
      rw [hsc, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h1
      have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
      rw [hm1_cast] at h1
      have hsum_o : ∑ p ∈ Finset.range (m - 1), ((earlyJobs (1 + 2 * p)).card : ℝ) ≤
          ∑ p : Fin m, ((q ⟨2 * p.val + 1, by omega⟩ : ℝ) + 1) := by
        rw [← Fin.sum_univ_eq_sum_range (fun p ↦ ((earlyJobs (1 + 2 * p)).card : ℝ)) (m - 1)]
        let emb : Fin (m - 1) ↪ Fin m :=
          ⟨fun p ↦ ⟨p.val, by omega⟩, fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
        calc
          ∑ p : Fin (m - 1), ((earlyJobs (1 + 2 * p.val)).card : ℝ)
            ≤ ∑ p : Fin (m - 1), ((q ⟨2 * p.val + 1, by omega⟩ : ℝ) + 1) := by
              refine Finset.sum_le_sum fun p _ ↦ ?_
              have := hEarly ⟨2 * p.val + 1, by have := p.isLt; omega⟩
                (show 2 * p.val + 1 + 1 < 2 * m by have := p.isLt; omega)
              rw [show 1 + 2 * p.val = 2 * p.val + 1 by omega]
              exact_mod_cast this
          _ = ∑ p ∈ Finset.univ.map emb, ((q ⟨2 * p.val + 1, by omega⟩ : ℝ) + 1) := by
              rw [Finset.sum_map]; rfl
          _ ≤ ∑ p : Fin m, ((q ⟨2 * p.val + 1, by omega⟩ : ℝ) + 1) :=
              Finset.sum_le_univ_sum_of_nonneg fun p ↦ by positivity
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsum_o
      linarith
    -- Split `∑ r : Fin (2 * m), q r` into even and odd indices!
    have hsplit_q : ∑ p : Fin m, (q ⟨2 * p.val, by omega⟩ : ℝ) +
        ∑ p : Fin m, (q ⟨2 * p.val + 1, by omega⟩ : ℝ) =
        ∑ r : Fin (2 * m), (q r : ℝ) := by
      let evEmb : Fin m ↪ Fin (2 * m) :=
        ⟨fun p ↦ ⟨2 * p.val, by omega⟩, fun a b h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
      let odEmb : Fin m ↪ Fin (2 * m) :=
        ⟨fun p ↦ ⟨2 * p.val + 1, by omega⟩, fun a b h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hdisj : Disjoint (Finset.univ.map evEmb) (Finset.univ.map odEmb) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        rcases Finset.mem_map.mp hr1 with ⟨a, _, ha⟩
        rcases Finset.mem_map.mp hr2 with ⟨b, _, hb⟩
        have h1 : 2 * a.val = r.val := congrArg Fin.val ha
        have h2 : 2 * b.val + 1 = r.val := congrArg Fin.val hb
        omega
      have hunion : Finset.univ.map evEmb ∪ Finset.univ.map odEmb = Finset.univ := by
        ext r
        simp only [Finset.mem_union, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
        by_cases hev : r.val % 2 = 0
        · left
          refine ⟨⟨r.val / 2, by omega⟩, Fin.ext (show 2 * (r.val / 2) = r.val by omega)⟩
        · right
          refine ⟨⟨r.val / 2, by omega⟩, Fin.ext (show 2 * (r.val / 2) + 1 = r.val by omega)⟩
      have hsum_ev : ∑ p : Fin m, (q ⟨2 * p.val, by omega⟩ : ℝ) =
          ∑ r ∈ Finset.univ.map evEmb, (q r : ℝ) := by
        rw [Finset.sum_map]; rfl
      have hsum_od : ∑ p : Fin m, (q ⟨2 * p.val + 1, by omega⟩ : ℝ) =
          ∑ r ∈ Finset.univ.map odEmb, (q r : ℝ) := by
        rw [Finset.sum_map]; rfl
      rw [hsum_ev, hsum_od, ← Finset.sum_union hdisj, hunion]
    -- Combine: `2 * optCost ≤ 4m^2 + 4m + ∑ q r ≤ ((m + 1) / m) * scheduleCost S`!
    have hsum_opt : 2 * optCost (advCap m) (advCost m) job J ≤
        4 * (m : ℝ) ^ 2 + 4 * (m : ℝ) + ∑ r : Fin (2 * m), (q r : ℝ) := by linarith
    have hq_nn : (0 : ℝ) ≤ ∑ r : Fin (2 * m), (q r : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hm1_pos : (0 : ℝ) < m + 1 := by linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hm1_pos]
    nlinarith

/-- Lower-bound ratio for any fixed even `M = 2 * m` (`m ≥ 2`): every deterministic online
algorithm valid on agreeable instances for `advSpec m hm` faces an agreeable instance with
`0 < optCost` and `((2 * m : ℝ) / (m + 1)) * optCost ≤ scheduleCost (A.run job J)`. -/
theorem adversary_ratio_bound {m : ℕ} (hm : 2 ≤ m)
    (A : OnlineAlgorithm (Fin (advSpec m hm).numTypes))
    (hvalid : A.IsValidOnAgreeable (advSpec m hm).capacity) :
    ∃ (job : ℕ → Job) (J : Finset ℕ),
      Agreeable job J ∧
      0 < optCost (advSpec m hm).capacity (advSpec m hm).cost job J ∧
      ((2 * m : ℝ) / (m + 1)) * optCost (advSpec m hm).capacity (advSpec m hm).cost job J ≤
        scheduleCost (advSpec m hm).cost (A.run job J) :=
  adversary_ratio_bound_aux hm A hvalid

/-- Theorem `thm: lb`: for every constant `c < 2`, there exists a heterogeneous machine
specification `M` such that NO deterministic online algorithm is `c`-competitive even when
restricted to agreeable job instances. -/
theorem theorem_lb :
    ∀ c : ℝ, c < 2 →
      ∃ M : MachineSpec,
        ∀ A : OnlineAlgorithm (Fin M.numTypes),
          ¬ A.IsCompetitiveOn M.capacity M.cost Agreeable c := by
  intro c hc
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (c / (2 - c))
  let m := max m₀ 2
  have hm2 : 2 ≤ m := le_max_right _ _
  have hm_gt : c / (2 - c) < (m : ℝ) :=
    lt_of_lt_of_le hm₀ (by exact_mod_cast le_max_left m₀ 2)
  have h2mc : 0 < 2 - c := by linarith
  have hc_lt_ratio : c < (2 * m : ℝ) / (m + 1) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < m + 1)]
    have h1 := (div_lt_iff₀ h2mc).mp hm_gt
    linarith
  refine ⟨advSpec m hm2, ?_⟩
  intro A hcomp
  have hvalid : A.IsValidOnAgreeable (advSpec m hm2).capacity := by
    rw [OnlineAlgorithm.isValidOnAgreeable_iff]
    intro job J hagree
    exact ((OnlineAlgorithm.isCompetitiveOn_iff _ _ _ _ _).mp hcomp job J hagree).1
  obtain ⟨job, J, hagree, hopt_pos, hlb⟩ := adversary_ratio_bound hm2 A hvalid
  have hub := ((OnlineAlgorithm.isCompetitiveOn_iff _ _ _ _ _).mp hcomp job J hagree).2
  have hstrict : c * optCost (advSpec m hm2).capacity (advSpec m hm2).cost job J <
      ((2 * m : ℝ) / (m + 1)) * optCost (advSpec m hm2).capacity (advSpec m hm2).cost job J :=
    mul_lt_mul_of_pos_right hc_lt_ratio hopt_pos
  linarith

end Papers.arxiv_2402_11109
