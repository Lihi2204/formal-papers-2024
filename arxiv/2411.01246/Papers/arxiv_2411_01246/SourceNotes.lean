module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shahram Ghandeharizadeh, Sandy Irani, Jenny
   Lam, Jason Yap, "CAMP: A Cost Adaptive Multi-Queue Eviction Policy for Key-Value Stores",
   arXiv:2411.01246, https://arxiv.org/abs/2411.01246, DOI:
   https://doi.org/10.1145/2663165.2663317. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01246.EvolvingPatterns

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Literal Algorithm 1 Analysis, Counterexamples, and Intended-Domain Witnesses

This module documents two transcription discrepancies in Algorithm 1 of
`main.tex` (lines 189–205, `arXiv:2411.01246`) relative to
standard GreedyDual-Size (Cao–Irani 1997, cited in the paper for `k`-competitiveness):

1. **Lines (5)–(6) order (`main.tex:198-199`)**: Algorithm 1 evicts the minimum-`H` item `q`
   before executing `L ← min_{q ∈ M} H(q)`, setting `L` to the minimum priority of the *remaining*
   items rather than the evicted item's priority `H(q)`.
2. **Line (2) hit update (`main.tex:195`)**: Algorithm 1 executes `L ← min_{q ∈ M \ {p}} H(q)`
   on every cache hit, whereas standard GDS leaves `L` unchanged on hits.

We show that while **Proposition 1** (`main.tex:210-216`) still holds for literal Algorithm 1
(with the natural empty-set fallback leaving `L` unchanged when the minimum is taken over `∅`),
**each** of the two discrepancies independently destroys `c`-competitiveness for every constant
`c` and additive constant `b` — even with unit-size items, `k = 2`, exact power-of-two costs
(fixed points of `campRound p` for all `p ≥ 1`), zero ties, and nonempty minimum domains.

We also provide concrete, non-degenerate intended-domain joint-hypothesis witnesses for
Propositions 1, 2, 3 and the Section 3.1 evolving-workload eviction guarantee.

## Main definitions

* `Papers.arxiv_2411_01246.literalAlg1Step`, `literalAlg1Run`, `literalAlg1Cost`: literal
  Algorithm 1 (`main.tex:189-205`).
* `Papers.arxiv_2411_01246.hitUpdateGdsStep`, `hitUpdateGdsRun`, `hitUpdateGdsCost`: hybrid
  variant with repaired Cao–Irani lines (5)–(6) but literal Algorithm 1 line (2).
* `Papers.arxiv_2411_01246.counterexampleCost`: three-item cost profile `(C, 1, 1)` on `Fin 3`.

## Main results

* `Papers.arxiv_2411_01246.literalAlg1Run_prop1`: Proposition 1 holds for literal Algorithm 1.
* `Papers.arxiv_2411_01246.literalAlg1_not_competitive`: literal Algorithm 1 is not
  `(c, b)`-competitive for any `c, b : ℝ` under any tie-breaking selector.
* `Papers.arxiv_2411_01246.hitUpdateGds_not_competitive`: line (2) alone makes GDS not
  `(c, b)`-competitive for any `c, b : ℝ` under any tie-breaking selector.
* `Papers.arxiv_2411_01246.intended_domain_witness_prop1_prop2_prop3` and
  `intended_domain_witness_evolving_trace`: non-degenerate joint-hypothesis witnesses.
-/

public section

namespace Papers.arxiv_2411_01246

universe u

section LiteralAlgorithm1

variable {α : Type u} [DecidableEq α]

/-- Literal Algorithm 1 eviction loop (`main.tex:197-199`): evicts `q` with smallest `H(q)`
*first*, and then sets `L ← min_{x ∈ M.erase q} H(x)` (leaving `L` unchanged if `M.erase q = ∅`). -/
noncomputable def literalAlg1EvictLoop (size : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (M : Finset α) (L : ℝ) (H : α → ℝ) (t : α → ℕ) (p : α) : Finset α × ℝ :=
  let _ : Decidable (usedSize size M + size p ≤ C) := Classical.propDecidable _
  if usedSize size M + size p ≤ C then
    (M, L)
  else if hne : M.Nonempty then
    let q := sel.choose M hne H t
    let M₁ := M.erase q
    let L' := if hne₁ : M₁.Nonempty then H (sel.choose M₁ hne₁ H t) else L
    literalAlg1EvictLoop size C sel M₁ L' H t p
  else
    (M, L)
termination_by M.card
decreasing_by
  exact Finset.card_erase_lt_of_mem (sel.choose_mem M hne H t)

theorem literalAlg1EvictLoop_of_le {size : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {M : Finset α} {L : ℝ} {H : α → ℝ} {t : α → ℕ} {p : α}
    (hroom : usedSize size M + size p ≤ C) :
    literalAlg1EvictLoop size C sel M L H t p = (M, L) := by
  rw [literalAlg1EvictLoop]
  simp only [hroom, ↓reduceIte]

theorem literalAlg1EvictLoop_of_gt {size : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {M : Finset α} {L : ℝ} {H : α → ℝ} {t : α → ℕ} {p : α}
    (hgt : C < usedSize size M + size p) (hne : M.Nonempty) :
    literalAlg1EvictLoop size C sel M L H t p =
      let q := sel.choose M hne H t
      let M₁ := M.erase q
      let L' := if hne₁ : M₁.Nonempty then H (sel.choose M₁ hne₁ H t) else L
      literalAlg1EvictLoop size C sel M₁ L' H t p := by
  rw [literalAlg1EvictLoop]
  have hnot : ¬ usedSize size M + size p ≤ C := not_le_of_gt hgt
  simp only [hnot, ↓reduceIte, hne, ↓reduceDIte]

/-- Single-request transition of literal Algorithm 1 (`main.tex:189-205`). -/
noncomputable def literalAlg1Step (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) (p : α) : GdsState α :=
  if p ∈ s.cache then
    let L' :=
      if hne : (s.cache.erase p).Nonempty then
        s.prio (sel.choose (s.cache.erase p) hne s.prio s.lastUsed)
      else
        s.level
    { cache := s.cache
      level := L'
      prio := Function.update s.prio p (L' + cost p / size p)
      lastUsed := Function.update s.lastUsed p s.clock
      clock := s.clock + 1 }
  else
    let res := literalAlg1EvictLoop size C sel s.cache s.level s.prio s.lastUsed p
    { cache := insert p res.1
      level := res.2
      prio := Function.update s.prio p (res.2 + cost p / size p)
      lastUsed := Function.update s.lastUsed p s.clock
      clock := s.clock + 1 }

/-- Run literal Algorithm 1 across a request sequence. -/
noncomputable def literalAlg1Run (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) : List α → GdsState α
  | [] => s
  | p :: ps => literalAlg1Run size cost C sel (literalAlg1Step size cost C sel s p) ps

/-- Observable cache trajectory of literal Algorithm 1. -/
noncomputable def literalAlg1States (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) : List α → List (Finset α)
  | [] => []
  | p :: ps =>
    let s' := literalAlg1Step size cost C sel s p
    s'.cache :: literalAlg1States size cost C sel s' ps

/-- Total miss cost incurred by literal Algorithm 1. -/
noncomputable def literalAlg1Cost (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) (reqs : List α) : ℝ :=
  scheduleCost cost s.cache reqs (literalAlg1States size cost C sel s reqs)

@[simp]
theorem literalAlg1Cost_nil (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α) :
    literalAlg1Cost size cost C sel s [] = 0 := by
  rw [literalAlg1Cost, literalAlg1States, scheduleCost_nil]

@[simp]
theorem literalAlg1Cost_cons (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (p : α) (ps : List α) :
    literalAlg1Cost size cost C sel s (p :: ps) =
      stepCost cost s.cache p +
        literalAlg1Cost size cost C sel (literalAlg1Step size cost C sel s p) ps := by
  rw [literalAlg1Cost, literalAlg1States, scheduleCost_cons, literalAlg1Cost]

/-- Proposition 1 invariant preservation for `literalAlg1EvictLoop`. -/
private theorem literalAlg1EvictLoop_spec {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {M : Finset α} {L : ℝ} {H : α → ℝ} {t : α → ℕ} {p : α}
    (hp_fit : size p ≤ C)
    (hbounds : ∀ q ∈ M, L ≤ H q ∧ H q ≤ L + cost q / size q) :
    let res := literalAlg1EvictLoop size C sel M L H t p
    res.1 ⊆ M ∧ L ≤ res.2 ∧ usedSize size res.1 + size p ≤ C ∧
      ∀ q ∈ res.1, res.2 ≤ H q ∧ H q ≤ res.2 + cost q / size q := by
  induction hn : M.card using Nat.strong_induction_on generalizing M L with
  | ind n ih =>
    by_cases hroom : usedSize size M + size p ≤ C
    · rw [literalAlg1EvictLoop_of_le hroom]
      exact ⟨Finset.Subset.refl M, le_refl L, hroom, hbounds⟩
    · have hgt : C < usedSize size M + size p := lt_of_not_ge hroom
      have hne : M.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty] at he
        subst he
        simp only [usedSize_empty, zero_add] at hgt
        linarith
      rw [literalAlg1EvictLoop_of_gt hgt hne]
      dsimp only
      set q := sel.choose M hne H t
      have hqM : q ∈ M := sel.choose_mem M hne H t
      set M₁ := M.erase q
      set L' := if hne₁ : M₁.Nonempty then H (sel.choose M₁ hne₁ H t) else L
      have hL_le : L ≤ L' := by
        by_cases hne₁ : M₁.Nonempty
        · simp only [L', hne₁, ↓reduceDIte]
          have hmem := sel.choose_mem M₁ hne₁ H t
          exact (hbounds _ (Finset.mem_of_mem_erase hmem)).1
        · simp only [L', hne₁, ↓reduceDIte, le_refl]
      have hbounds' : ∀ x ∈ M₁, L' ≤ H x ∧ H x ≤ L' + cost x / size x := by
        intro x hx
        have hne₁ : M₁.Nonempty := ⟨x, hx⟩
        have hxM : x ∈ M := Finset.mem_of_mem_erase hx
        refine ⟨?_, by linarith [(hbounds x hxM).2]⟩
        simp only [L', hne₁, ↓reduceDIte]
        exact sel.choose_min M₁ hne₁ H t x hx
      have hcard : M₁.card < n := hn ▸ Finset.card_erase_lt_of_mem hqM
      obtain ⟨hsub, hL2, hroom2, hb2⟩ := ih M₁.card hcard hbounds' rfl
      exact ⟨hsub.trans (Finset.erase_subset q M), le_trans hL_le hL2, hroom2, hb2⟩

/-- **Proposition 1 holds for literal Algorithm 1** (`main.tex:210-234`, single step):
`L` is non-decreasing and `GdsInv` (including `L ≤ H(q) ≤ L + cost(q)/size(q)`) is preserved. -/
theorem literalAlg1Step_prop1 {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    {s : GdsState α} {p : α}
    (hsize_pos : 0 < size p) (hcost_nonneg : 0 ≤ cost p) (hp_fit : size p ≤ C)
    (hs : GdsInv size cost C s) :
    s.level ≤ (literalAlg1Step size cost C sel s p).level ∧
      GdsInv size cost C (literalAlg1Step size cost C sel s p) := by
  have hratio_nonneg : 0 ≤ cost p / size p := div_nonneg hcost_nonneg (le_of_lt hsize_pos)
  by_cases hp : p ∈ s.cache
  · simp only [literalAlg1Step, hp, ↓reduceIte]
    set L' :=
      if hne : (s.cache.erase p).Nonempty then
        s.prio (sel.choose (s.cache.erase p) hne s.prio s.lastUsed)
      else
        s.level
    have hL_le : s.level ≤ L' := by
      by_cases hne : (s.cache.erase p).Nonempty
      · simp only [L', hne, ↓reduceDIte]
        have hmem := sel.choose_mem (s.cache.erase p) hne s.prio s.lastUsed
        exact (hs.prio_bounds _ (Finset.mem_of_mem_erase hmem)).1
      · simp only [L', hne, ↓reduceDIte, le_refl]
    refine ⟨hL_le, le_trans hs.level_nonneg hL_le, hs.cache_valid, ?_, ?_, ?_⟩
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self]
        exact ⟨by linarith, le_refl _⟩
      · simp only [Function.update_of_ne hqp]
        have hq_er : q ∈ s.cache.erase p := Finset.mem_erase.2 ⟨hqp, hq⟩
        have hne : (s.cache.erase p).Nonempty := ⟨q, hq_er⟩
        refine ⟨?_, by linarith [(hs.prio_bounds q hq).2]⟩
        simp only [L', hne, ↓reduceDIte]
        exact sel.choose_min (s.cache.erase p) hne s.prio s.lastUsed q hq_er
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Nat.lt_succ_self]
      · simp only [Function.update_of_ne hqp]
        exact Nat.lt_succ_of_lt (hs.lastUsed_lt_clock q hq)
    · intro x hx y hy hxy
      by_cases hxp : x = p <;> by_cases hyp : y = p
      · exact hxp.trans hyp.symm
      · subst hxp
        simp only [Function.update_self, Function.update_of_ne hyp] at hxy
        exact absurd hxy (ne_of_gt (hs.lastUsed_lt_clock y hy))
      · subst hyp
        simp only [Function.update_of_ne hxp, Function.update_self] at hxy
        exact absurd hxy (ne_of_lt (hs.lastUsed_lt_clock x hx))
      · simp only [Function.update_of_ne hxp, Function.update_of_ne hyp] at hxy
        exact hs.lastUsed_injOn hx hy hxy
  · simp only [literalAlg1Step, hp, ↓reduceIte]
    have hloop := literalAlg1EvictLoop_spec (sel := sel) (t := s.lastUsed) hp_fit hs.prio_bounds
    set res := literalAlg1EvictLoop size C sel s.cache s.level s.prio s.lastUsed p
    obtain ⟨hsub, hL_le, hroom, hprio⟩ := hloop
    have hp_not_res : p ∉ res.1 := fun h ↦ hp (hsub h)
    have hcap' : usedSize size (insert p res.1) ≤ C := by
      rw [usedSize_insert_of_notMem hp_not_res]
      linarith
    refine ⟨hL_le, le_trans hs.level_nonneg hL_le, hcap', ?_, ?_, ?_⟩
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self]
        exact ⟨by linarith, le_refl _⟩
      · have hq_res : q ∈ res.1 := Finset.mem_of_mem_insert_of_ne hq hqp
        simp only [Function.update_of_ne hqp]
        exact hprio q hq_res
    · intro q hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Nat.lt_succ_self]
      · have hq_res : q ∈ res.1 := Finset.mem_of_mem_insert_of_ne hq hqp
        simp only [Function.update_of_ne hqp]
        exact Nat.lt_succ_of_lt (hs.lastUsed_lt_clock q (hsub hq_res))
    · intro x hx y hy hxy
      by_cases hxp : x = p <;> by_cases hyp : y = p
      · exact hxp.trans hyp.symm
      · subst hxp
        have hy_res : y ∈ res.1 := Finset.mem_of_mem_insert_of_ne hy hyp
        simp only [Function.update_self, Function.update_of_ne hyp] at hxy
        exact absurd hxy (ne_of_gt (hs.lastUsed_lt_clock y (hsub hy_res)))
      · subst hyp
        have hx_res : x ∈ res.1 := Finset.mem_of_mem_insert_of_ne hx hxp
        simp only [Function.update_of_ne hxp, Function.update_self] at hxy
        exact absurd hxy (ne_of_lt (hs.lastUsed_lt_clock x (hsub hx_res)))
      · have hx_res : x ∈ res.1 := Finset.mem_of_mem_insert_of_ne hx hxp
        have hy_res : y ∈ res.1 := Finset.mem_of_mem_insert_of_ne hy hyp
        simp only [Function.update_of_ne hxp, Function.update_of_ne hyp] at hxy
        exact hs.lastUsed_injOn (hsub hx_res) (hsub hy_res) hxy

/-- **Proposition 1 for literal Algorithm 1** (`main.tex:210-216`, multi-step). -/
theorem literalAlg1Run_prop1 {size cost : α → ℝ} {C : ℝ} {sel : MinSelector α}
    (hsize_pos : ∀ q, 0 < size q) (hcost_nonneg : ∀ q, 0 ≤ cost q)
    (hfit : ∀ q, size q ≤ C) {s : GdsState α} (hs : GdsInv size cost C s) (reqs : List α) :
    s.level ≤ (literalAlg1Run size cost C sel s reqs).level ∧
      GdsInv size cost C (literalAlg1Run size cost C sel s reqs) := by
  induction reqs generalizing s with
  | nil => exact ⟨le_refl s.level, hs⟩
  | cons p ps ih =>
    obtain ⟨hmono, hs'⟩ := literalAlg1Step_prop1 (sel := sel)
      (hsize_pos p) (hcost_nonneg p) (hfit p) hs
    obtain ⟨hmono_rest, hs_rest⟩ := ih hs'
    exact ⟨le_trans hmono hmono_rest, hs_rest⟩

/-- Hybrid GDS variant: uses standard Cao–Irani eviction lines (5)–(6) (`gdsEvictLoop`), but
retains literal Algorithm 1 line (2) (`L ← min_{q ∈ M \ {p}} H(q)` on cache hits). -/
noncomputable def hitUpdateGdsStep (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) (p : α) : GdsState α :=
  if p ∈ s.cache then
    let L' :=
      if hne : (s.cache.erase p).Nonempty then
        s.prio (sel.choose (s.cache.erase p) hne s.prio s.lastUsed)
      else
        s.level
    { cache := s.cache
      level := L'
      prio := Function.update s.prio p (L' + cost p / size p)
      lastUsed := Function.update s.lastUsed p s.clock
      clock := s.clock + 1 }
  else
    let res := gdsEvictLoop size C sel s.cache s.level s.prio s.lastUsed p
    { cache := insert p res.1
      level := res.2
      prio := Function.update s.prio p (res.2 + cost p / size p)
      lastUsed := Function.update s.lastUsed p s.clock
      clock := s.clock + 1 }

/-- Run `hitUpdateGdsStep` across a request sequence. -/
noncomputable def hitUpdateGdsRun (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) : List α → GdsState α
  | [] => s
  | p :: ps => hitUpdateGdsRun size cost C sel (hitUpdateGdsStep size cost C sel s p) ps

/-- Observable cache trajectory of `hitUpdateGdsStep`. -/
noncomputable def hitUpdateGdsStates (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) : List α → List (Finset α)
  | [] => []
  | p :: ps =>
    let s' := hitUpdateGdsStep size cost C sel s p
    s'.cache :: hitUpdateGdsStates size cost C sel s' ps

/-- Total miss cost of `hitUpdateGdsStep`. -/
noncomputable def hitUpdateGdsCost (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α)
    (s : GdsState α) (reqs : List α) : ℝ :=
  scheduleCost cost s.cache reqs (hitUpdateGdsStates size cost C sel s reqs)

@[simp]
theorem hitUpdateGdsRun_nil (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α) :
    hitUpdateGdsRun size cost C sel s [] = s := by
  rw [hitUpdateGdsRun]

@[simp]
theorem hitUpdateGdsRun_cons (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (p : α) (ps : List α) :
    hitUpdateGdsRun size cost C sel s (p :: ps) =
      hitUpdateGdsRun size cost C sel (hitUpdateGdsStep size cost C sel s p) ps := by
  rw [hitUpdateGdsRun]

theorem hitUpdateGdsRun_append (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (reqs₁ reqs₂ : List α) :
    hitUpdateGdsRun size cost C sel s (reqs₁ ++ reqs₂) =
      hitUpdateGdsRun size cost C sel (hitUpdateGdsRun size cost C sel s reqs₁) reqs₂ := by
  induction reqs₁ generalizing s with
  | nil => rw [List.nil_append, hitUpdateGdsRun_nil]
  | cons p ps ih =>
    rw [List.cons_append, hitUpdateGdsRun_cons, hitUpdateGdsRun_cons]
    exact ih (hitUpdateGdsStep size cost C sel s p)

@[simp]
theorem hitUpdateGdsCost_nil (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α) :
    hitUpdateGdsCost size cost C sel s [] = 0 := by
  rw [hitUpdateGdsCost, hitUpdateGdsStates, scheduleCost_nil]

@[simp]
theorem hitUpdateGdsCost_cons (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (p : α) (ps : List α) :
    hitUpdateGdsCost size cost C sel s (p :: ps) =
      stepCost cost s.cache p +
        hitUpdateGdsCost size cost C sel (hitUpdateGdsStep size cost C sel s p) ps := by
  rw [hitUpdateGdsCost, hitUpdateGdsStates, scheduleCost_cons, hitUpdateGdsCost]

theorem hitUpdateGdsCost_append (size cost : α → ℝ) (C : ℝ) (sel : MinSelector α) (s : GdsState α)
    (reqs₁ reqs₂ : List α) :
    hitUpdateGdsCost size cost C sel s (reqs₁ ++ reqs₂) =
      hitUpdateGdsCost size cost C sel s reqs₁ +
        hitUpdateGdsCost size cost C sel (hitUpdateGdsRun size cost C sel s reqs₁) reqs₂ := by
  induction reqs₁ generalizing s with
  | nil => rw [List.nil_append, hitUpdateGdsCost_nil, hitUpdateGdsRun_nil, zero_add]
  | cons p ps ih =>
    rw [List.cons_append, hitUpdateGdsCost_cons, hitUpdateGdsCost_cons, hitUpdateGdsRun_cons,
      ih (hitUpdateGdsStep size cost C sel s p), add_assoc]

end LiteralAlgorithm1

/-! ### Disproofs of competitiveness for literal Algorithm 1 -/

section Counterexamples

/-- Three-item cost profile on `Fin 3`: item `0` has cost `C_cost`, items `1` and `2` have cost `1`.
When `C_cost = 2 ^ m`, all costs are exact powers of two and hence fixed points of `campRound p`
for every precision `p ≥ 1`. -/
@[expose]
def counterexampleCost (C_cost : ℕ) (i : Fin 3) : ℝ :=
  if i = 0 then (C_cost : ℝ) else 1

/-- Exact powers of two are fixed points of `campRound p` for every `p ≥ 1`. -/
theorem campRound_two_pow {p : ℕ} (hp : 1 ≤ p) (m : ℕ) : campRound p (2 ^ m) = 2 ^ m := by
  apply le_antisymm (campRound_le p (2 ^ m))
  have hpos : 0 < 2 ^ m := pow_pos (by decide) m
  have hlo := pow_pred_bitLength_le_campRound hp hpos
  have hbl : bitLength (2 ^ m) = m + 1 := by
    rw [bitLength_of_pos hpos, Nat.log_pow (by decide)]
  rw [hbl, Nat.add_sub_cancel] at hlo
  exact hlo

/-- On a singleton `{a}`, EVERY `MinSelector` must select `a`. -/
private theorem choose_singleton {α : Type*} (sel : MinSelector α)
    {a : α} (hne : ({a} : Finset α).Nonempty) (H : α → ℝ) (t : α → ℕ) :
    sel.choose {a} hne H t = a :=
  Finset.mem_singleton.1 (sel.choose_mem {a} hne H t)

/-- Helper: one literal Algorithm 1 miss step on a full unit-size 2-slot cache `{a, b}` with
`H a < H b` and `p ∉ {a, b}` evicts `a`, raises `L` to `H b`, and yields `{b, p}` with
`H p = H b + cost p`. -/
private theorem literalAlg1Step_miss_pair {cost : Fin 3 → ℝ} (sel : MinSelector (Fin 3))
    {s : GdsState (Fin 3)} {a b p : Fin 3}
    (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (hcache : s.cache = {a, b}) (hlt : s.prio a < s.prio b) :
    let s' := literalAlg1Step (fun _ ↦ (1 : ℝ)) cost 2 sel s p
    s'.cache = {b, p} ∧ s'.level = s.prio b ∧
      s'.prio b = s.prio b ∧ s'.prio p = s.prio b + cost p := by
  have hp_not : p ∉ s.cache := by
    rw [hcache, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hpa, hpb⟩
  have hused : usedSize (fun _ ↦ (1 : ℝ)) {a, b} = 2 := by
    rw [usedSize_insert_of_notMem (by simp only [Finset.mem_singleton, hab, not_false_eq_true]),
      usedSize_singleton]
    norm_num
  have hgt : (2 : ℝ) < usedSize (fun _ ↦ (1 : ℝ)) s.cache + 1 := by
    rw [hcache, hused]
    norm_num
  have hne : s.cache.Nonempty := by rw [hcache]; exact ⟨a, Finset.mem_insert_self a _⟩
  have hchoose : sel.choose s.cache hne s.prio s.lastUsed = a := by
    have hmem : sel.choose s.cache hne s.prio s.lastUsed ∈ ({a, b} : Finset (Fin 3)) :=
      hcache ▸ sel.choose_mem s.cache hne s.prio s.lastUsed
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact h
    · have hmin := sel.choose_min s.cache hne s.prio s.lastUsed a
        (by rw [hcache]; exact Finset.mem_insert_self a _)
      rw [h] at hmin
      linarith
  have herase : s.cache.erase a = {b} := by
    rw [hcache]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxa, rfl | rfl⟩
      · exact absurd rfl hxa
      · rfl
    · rintro rfl
      exact ⟨hab.symm, Or.inr rfl⟩
  have hroom1 : usedSize (fun _ ↦ (1 : ℝ)) {b} + 1 ≤ (2 : ℝ) := by
    rw [usedSize_singleton]; norm_num
  have hloop : literalAlg1EvictLoop (fun _ ↦ (1 : ℝ)) 2 sel s.cache s.level s.prio s.lastUsed p =
      ({b}, s.prio b) := by
    rw [literalAlg1EvictLoop_of_gt hgt hne]
    dsimp only
    rw [hchoose, herase]
    have hne1 : ({b} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty b
    simp only [hne1, ↓reduceDIte, choose_singleton sel hne1]
    exact literalAlg1EvictLoop_of_le hroom1
  set s' := literalAlg1Step (fun _ ↦ (1 : ℝ)) cost 2 sel s p
  have hs'_eq : s' =
      { cache := insert p {b}
        level := s.prio b
        prio := Function.update s.prio p (s.prio b + cost p)
        lastUsed := Function.update s.lastUsed p s.clock
        clock := s.clock + 1 } := by
    simp only [s', literalAlg1Step, hp_not, ↓reduceIte, hloop, div_one]
  refine ⟨?_, by rw [hs'_eq], ?_, ?_⟩
  · rw [hs'_eq]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [hs'_eq]
    exact Function.update_of_ne hpb.symm _ _
  · rw [hs'_eq]
    exact Function.update_self p _ _

/-- Exact cost of literal Algorithm 1 on `N` cycles `[1, 0, 2]` starting from `{0, 2}` with
`H 0 < H 2` (and `C_cost ≥ 1`). -/
private theorem literalAlg1Cost_cycles {C_cost : ℕ} (hC : 1 ≤ C_cost)
    (sel : MinSelector (Fin 3)) (N : ℕ) :
    ∀ (s : GdsState (Fin 3)),
      s.cache = {0, 2} → s.prio 0 < s.prio 2 →
      literalAlg1Cost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s
          (List.replicate N [1, 0, 2]).flatten =
        (N : ℝ) * ((C_cost : ℝ) + 2) := by
  induction N with
  | zero =>
    intro s _ _
    simp only [List.replicate_zero, List.flatten_nil, literalAlg1Cost_nil, Nat.cast_zero, zero_mul]
  | succ N ih =>
    intro s hcache hlt
    rw [List.replicate_succ, List.flatten_cons]
    change literalAlg1Cost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s
        (1 :: 0 :: 2 :: (List.replicate N [1, 0, 2]).flatten) = _
    -- Step 1: request `1` (miss, cost `1`)
    set s₁ := literalAlg1Step (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s 1
    have h1 := literalAlg1Step_miss_pair (cost := counterexampleCost C_cost) sel
      (a := 0) (b := 2) (p := 1) (by decide) (by decide) (by decide) hcache hlt
    have hnot1 : (1 : Fin 3) ∉ s.cache := by rw [hcache]; decide
    have h1_lt : s₁.prio 2 < s₁.prio 1 := by
      have hc1 : counterexampleCost C_cost 1 = 1 := by simp [counterexampleCost]
      linarith [h1.2.2.1, h1.2.2.2, hc1]
    -- Step 2: request `0` (miss, cost `C_cost`)
    set s₂ := literalAlg1Step (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s₁ 0
    have h2 := literalAlg1Step_miss_pair (cost := counterexampleCost C_cost) sel
      (a := 2) (b := 1) (p := 0) (by decide) (by decide) (by decide) h1.1 h1_lt
    have hnot0 : (0 : Fin 3) ∉ s₁.cache := by rw [h1.1]; decide
    have h2_lt : s₂.prio 1 < s₂.prio 0 := by
      have hc0 : counterexampleCost C_cost 0 = (C_cost : ℝ) := by simp [counterexampleCost]
      have hC_r : (1 : ℝ) ≤ (C_cost : ℝ) := by exact_mod_cast hC
      linarith [h2.2.2.1, h2.2.2.2, hc0]
    -- Step 3: request `2` (miss, cost `1`)
    set s₃ := literalAlg1Step (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s₂ 2
    have h3 := literalAlg1Step_miss_pair (cost := counterexampleCost C_cost) sel
      (a := 1) (b := 0) (p := 2) (by decide) (by decide) (by decide) h2.1 h2_lt
    have hnot2 : (2 : Fin 3) ∉ s₂.cache := by rw [h2.1]; decide
    have h3_lt : s₃.prio 0 < s₃.prio 2 := by
      have hc2 : counterexampleCost C_cost 2 = 1 := by simp [counterexampleCost]
      linarith [h3.2.2.1, h3.2.2.2, hc2]
    rw [literalAlg1Cost_cons, literalAlg1Cost_cons, literalAlg1Cost_cons,
      stepCost_of_notMem hnot1, stepCost_of_notMem hnot0, stepCost_of_notMem hnot2,
      ih s₃ h3.1 h3_lt]
    simp only [counterexampleCost, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Nat.cast_add, Nat.cast_one]
    ring

/-- Valid offline schedule keeping `0` resident across `N` cycles `[1, 0, 2]` with cost `2 * N`. -/
private theorem offline_cycles_cost (C_cost N : ℕ) :
    ValidSchedule (fun _ ↦ (1 : ℝ)) 2 ({0, 2} : Finset (Fin 3))
        (List.replicate N [1, 0, 2]).flatten
        (List.replicate N [{0, 1}, {0, 1}, {0, 2}]).flatten ∧
      scheduleCost (counterexampleCost C_cost) ({0, 2} : Finset (Fin 3))
        (List.replicate N [1, 0, 2]).flatten
        (List.replicate N [{0, 1}, {0, 1}, {0, 2}]).flatten = (2 : ℝ) * (N : ℝ) := by
  have hu01 : usedSize (fun _ ↦ (1 : ℝ)) ({0, 1} : Finset (Fin 3)) ≤ 2 := by
    rw [usedSize_insert_of_notMem (by decide), usedSize_singleton]; norm_num
  have hu02 : usedSize (fun _ ↦ (1 : ℝ)) ({0, 2} : Finset (Fin 3)) ≤ 2 := by
    rw [usedSize_insert_of_notMem (by decide), usedSize_singleton]; norm_num
  induction N with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, validSchedule_nil, scheduleCost_nil,
      Nat.cast_zero, mul_zero, and_self]
  | succ N ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons]
    refine ⟨?_, ?_⟩
    · refine ⟨⟨hu02, hu01, by decide, by decide⟩,
        ⟨hu01, hu01, by decide, by decide⟩,
        ⟨hu01, hu02, by decide, by decide⟩, ih.1⟩
    · change stepCost (counterexampleCost C_cost) {0, 2} 1 +
        (stepCost (counterexampleCost C_cost) {0, 1} 0 +
          (stepCost (counterexampleCost C_cost) {0, 1} 2 +
            scheduleCost (counterexampleCost C_cost) {0, 2}
              (List.replicate N [1, 0, 2]).flatten
              (List.replicate N [{0, 1}, {0, 1}, {0, 2}]).flatten)) = _
      rw [stepCost_of_notMem (by decide), stepCost_of_mem (by decide),
        stepCost_of_notMem (by decide), ih.2]
      simp only [counterexampleCost, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring

/-- **Disproof 1 (`Formalization Notes` — Algorithm 1 lines 5–6 order)**:
literal Algorithm 1 (`main.tex:189-205`) is NOT `(c, b)`-competitive for ANY constants `c, b : ℝ`,
even for unit-size items, `k = 2`, exact power-of-two costs (fixed points of `campRound p` for
all `p ≥ 1`), zero cache hits, zero ties, and EVERY tie-breaking rule `sel`. -/
theorem literalAlg1_not_competitive (c b : ℝ) :
    ∃ (C_cost : ℕ) (reqs : List (Fin 3)) (offStates : List (Finset (Fin 3))),
      (∃ m : ℕ, C_cost = 2 ^ m) ∧
      ValidSchedule (fun _ ↦ (1 : ℝ)) 2 ∅ reqs offStates ∧
      ∀ (sel : MinSelector (Fin 3)),
        c * scheduleCost (counterexampleCost C_cost) ∅ reqs offStates + b <
          literalAlg1Cost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel
            (GdsState.init (Fin 3)) reqs := by
  -- Choose `m` so `C_cost = 2 ^ m ≥ max 2 (2 * c + 1)`.
  obtain ⟨m_nat, hm_nat⟩ := exists_nat_gt (max (2 : ℝ) (2 * c + 1))
  set C_cost := 2 ^ m_nat
  have hC_ge_real : max (2 : ℝ) (2 * c + 1) < (C_cost : ℝ) := by
    have hpow : m_nat < 2 ^ m_nat := Nat.lt_two_pow_self
    have hpow_r : (m_nat : ℝ) < (C_cost : ℝ) := by exact_mod_cast hpow
    linarith
  have hC2 : 2 ≤ C_cost := by
    have : (2 : ℝ) < (C_cost : ℝ) := lt_of_le_of_lt (le_max_left _ _) hC_ge_real
    have hgt : 2 < C_cost := by exact_mod_cast this
    omega
  have hC_gt_2c : 2 * c + 1 < (C_cost : ℝ) := lt_of_le_of_lt (le_max_right _ _) hC_ge_real
  -- Choose `N` large enough that `N * (C + 2 - 2c) > (c - 1) * (C + 2) + b`.
  obtain ⟨N, hN⟩ := exists_nat_gt ((c - 1) * ((C_cost : ℝ) + 2) + b)
  refine ⟨C_cost, [0, 1, 2] ++ (List.replicate N [1, 0, 2]).flatten,
    [{0}, {0, 1}, {0, 2}] ++ (List.replicate N [{0, 1}, {0, 1}, {0, 2}]).flatten,
    ⟨m_nat, rfl⟩, ?_, ?_⟩
  · -- Offline validity
    have hu0 : usedSize (fun _ ↦ (1 : ℝ)) ({0} : Finset (Fin 3)) ≤ 2 := by
      rw [usedSize_singleton]; norm_num
    have hu01 : usedSize (fun _ ↦ (1 : ℝ)) ({0, 1} : Finset (Fin 3)) ≤ 2 := by
      rw [usedSize_insert_of_notMem (by decide), usedSize_singleton]; norm_num
    have hu02 : usedSize (fun _ ↦ (1 : ℝ)) ({0, 2} : Finset (Fin 3)) ≤ 2 := by
      rw [usedSize_insert_of_notMem (by decide), usedSize_singleton]; norm_num
    have hpref : ValidSchedule (fun _ ↦ (1 : ℝ)) 2 ∅ ([0, 1, 2] : List (Fin 3))
        [{0}, {0, 1}, {0, 2}] :=
      ⟨⟨by rw [usedSize_empty]; norm_num, hu0, by decide, by decide⟩,
       ⟨hu0, hu01, by decide, by decide⟩,
       ⟨hu01, hu02, by decide, by decide⟩, trivial⟩
    exact validSchedule_append hpref (offline_cycles_cost C_cost N).1
  · intro sel
    -- Compute offline cost = `C_cost + 2 + 2 * N`
    have hoff_cost :
        scheduleCost (counterexampleCost C_cost) ∅
            ([0, 1, 2] ++ (List.replicate N [1, 0, 2]).flatten)
            ([{0}, {0, 1}, {0, 2}] ++ (List.replicate N [{0, 1}, {0, 1}, {0, 2}]).flatten) =
          (C_cost : ℝ) + 2 + 2 * (N : ℝ) := by
      rw [scheduleCost_append (by simp)]
      have hpref_cost :
          scheduleCost (counterexampleCost C_cost) ∅ ([0, 1, 2] : List (Fin 3))
              [{0}, {0, 1}, {0, 2}] = (C_cost : ℝ) + 2 := by
        rw [scheduleCost_cons, scheduleCost_cons, scheduleCost_cons, scheduleCost_nil,
          stepCost_of_notMem (by decide), stepCost_of_notMem (by decide),
          stepCost_of_notMem (by decide)]
        simp only [counterexampleCost, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
          show (2 : Fin 3) ≠ 0 by decide]
        ring
      rw [hpref_cost, show finalState (∅ : Finset (Fin 3)) [{0}, {0, 1}, {0, 2}] = {0, 2} by rfl,
        (offline_cycles_cost C_cost N).2]
    -- Compute online cost = `(C_cost + 2) + N * (C_cost + 2)`
    set s0 := GdsState.init (Fin 3)
    set s1 := literalAlg1Step (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s0 0
    have hs1 : s1.cache = {0} ∧ s1.level = 0 ∧ s1.prio 0 = (C_cost : ℝ) := by
      have hroom : usedSize (fun _ ↦ (1 : ℝ)) (∅ : Finset (Fin 3)) + 1 ≤ 2 := by
        rw [usedSize_empty]; norm_num
      have hs1_eq : s1 =
          { cache := insert 0 ∅
            level := 0
            prio := Function.update s0.prio 0 (0 + counterexampleCost C_cost 0 / 1)
            lastUsed := Function.update s0.lastUsed 0 0
            clock := 1 } := by
        simp only [s1, literalAlg1Step, s0, GdsState.init_cache, GdsState.init_level,
          GdsState.init_clock, Finset.notMem_empty, ↓reduceIte,
          literalAlg1EvictLoop_of_le hroom, zero_add]
      refine ⟨by rw [hs1_eq]; rfl, by rw [hs1_eq], ?_⟩
      rw [hs1_eq]
      simp only [Function.update_self, div_one, zero_add, counterexampleCost, ↓reduceIte]
    set s2 := literalAlg1Step (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s1 1
    have h1_not_s1 : (1 : Fin 3) ∉ s1.cache := by rw [hs1.1]; decide
    have hs2 : s2.cache = {1, 0} ∧ s2.prio 1 < s2.prio 0 := by
      have hroom : usedSize (fun _ ↦ (1 : ℝ)) s1.cache + 1 ≤ 2 := by
        rw [hs1.1, usedSize_singleton]; norm_num
      have hs2_eq : s2 =
          { cache := insert 1 s1.cache
            level := s1.level
            prio := Function.update s1.prio 1 (s1.level + counterexampleCost C_cost 1 / 1)
            lastUsed := Function.update s1.lastUsed 1 s1.clock
            clock := s1.clock + 1 } := by
        simp only [s2, literalAlg1Step, h1_not_s1, ↓reduceIte, literalAlg1EvictLoop_of_le hroom]
      refine ⟨by rw [hs2_eq, hs1.1], ?_⟩
      rw [hs2_eq]
      simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        hs1.2.1, hs1.2.2, counterexampleCost, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte, div_one,
        zero_add]
      have hC2_r : (2 : ℝ) ≤ (C_cost : ℝ) := by exact_mod_cast hC2
      linarith
    set s3 := literalAlg1Step (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s2 2
    have h2_not_s2 : (2 : Fin 3) ∉ s2.cache := by rw [hs2.1]; decide
    have hs3 := literalAlg1Step_miss_pair (cost := counterexampleCost C_cost) sel
      (a := 1) (b := 0) (p := 2) (by decide) (by decide) (by decide) hs2.1 hs2.2
    have hs3_lt : s3.prio 0 < s3.prio 2 := by
      have hc2 : counterexampleCost C_cost 2 = 1 := by simp [counterexampleCost]
      linarith [hs3.2.2.1, hs3.2.2.2, hc2]
    have hon_cost :
        literalAlg1Cost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s0
            ([0, 1, 2] ++ (List.replicate N [1, 0, 2]).flatten) =
          ((C_cost : ℝ) + 2) + (N : ℝ) * ((C_cost : ℝ) + 2) := by
      change literalAlg1Cost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s0
          (0 :: 1 :: 2 :: (List.replicate N [1, 0, 2]).flatten) = _
      rw [literalAlg1Cost_cons, literalAlg1Cost_cons, literalAlg1Cost_cons,
        stepCost_of_notMem
          (by simp only [s0, GdsState.init_cache, Finset.notMem_empty, not_false_eq_true]),
        stepCost_of_notMem h1_not_s1, stepCost_of_notMem h2_not_s2,
        literalAlg1Cost_cycles (by omega) sel N s3 hs3.1 hs3_lt]
      simp only [counterexampleCost, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide]
      ring
    rw [hoff_cost, hon_cost]
    have hmargin : (1 : ℝ) ≤ (C_cost : ℝ) + 2 - 2 * c := by linarith
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith

/-- Helper: one `hitUpdateGdsStep` hit on a 2-element cache `{a, b}` hitting `b` sets
`L' = H a`, `H' b = H a + cost b`, leaving `cache = {a, b}` and `H' a = H a`. -/
private theorem hitUpdateGdsStep_hit_pair {cost : Fin 3 → ℝ} (sel : MinSelector (Fin 3))
    {s : GdsState (Fin 3)} {a b : Fin 3} (hab : a ≠ b) (hcache : s.cache = {a, b}) :
    let s' := hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) cost 2 sel s b
    s'.cache = {a, b} ∧ s'.prio a = s.prio a ∧ s'.prio b = s.prio a + cost b := by
  have hb_in : b ∈ s.cache := by rw [hcache]; simp only [Finset.mem_insert, Finset.mem_singleton,
    or_true]
  have herase : s.cache.erase b = {a} := by
    rw [hcache]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxb, rfl | rfl⟩
      · rfl
      · exact absurd rfl hxb
    · rintro rfl
      exact ⟨hab, Or.inl rfl⟩
  have hne : ({a} : Finset (Fin 3)).Nonempty := Finset.singleton_nonempty a
  simp only [hitUpdateGdsStep, hb_in, ↓reduceIte, herase, hne, ↓reduceDIte,
    choose_singleton sel hne, div_one]
  exact ⟨hcache, Function.update_of_ne hab _ _, Function.update_self b _ _⟩

/-- Helper: one `hitUpdateGdsStep` miss on a full unit-size 2-slot cache `{a, b}` with
`H a < H b` and `p ∉ {a, b}` evicts `a`, sets `L' = H a`, and inserts `p` with `H' p = H a + cost p`
while preserving `H' b = H b`. -/
private theorem hitUpdateGdsStep_miss_pair {cost : Fin 3 → ℝ} (sel : MinSelector (Fin 3))
    {s : GdsState (Fin 3)} {a b p : Fin 3}
    (hab : a ≠ b) (hpa : p ≠ a) (hpb : p ≠ b)
    (hcache : s.cache = {a, b}) (hlt : s.prio a < s.prio b) :
    let s' := hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) cost 2 sel s p
    s'.cache = {b, p} ∧ s'.prio b = s.prio b ∧ s'.prio p = s.prio a + cost p := by
  have hp_not : p ∉ s.cache := by
    rw [hcache, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hpa, hpb⟩
  have hused : usedSize (fun _ ↦ (1 : ℝ)) {a, b} = 2 := by
    rw [usedSize_insert_of_notMem (by simp only [Finset.mem_singleton, hab, not_false_eq_true]),
      usedSize_singleton]
    norm_num
  have hgt : (2 : ℝ) < usedSize (fun _ ↦ (1 : ℝ)) s.cache + 1 := by
    rw [hcache, hused]
    norm_num
  have hne : s.cache.Nonempty := by rw [hcache]; exact ⟨a, Finset.mem_insert_self a _⟩
  have hchoose : sel.choose s.cache hne s.prio s.lastUsed = a := by
    have hmem : sel.choose s.cache hne s.prio s.lastUsed ∈ ({a, b} : Finset (Fin 3)) :=
      hcache ▸ sel.choose_mem s.cache hne s.prio s.lastUsed
    rw [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · exact h
    · have hmin := sel.choose_min s.cache hne s.prio s.lastUsed a
        (by rw [hcache]; exact Finset.mem_insert_self a _)
      rw [h] at hmin
      linarith
  have herase : s.cache.erase a = {b} := by
    rw [hcache]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxa, rfl | rfl⟩
      · exact absurd rfl hxa
      · rfl
    · rintro rfl
      exact ⟨hab.symm, Or.inr rfl⟩
  have hroom1 : usedSize (fun _ ↦ (1 : ℝ)) {b} + 1 ≤ (2 : ℝ) := by
    rw [usedSize_singleton]; norm_num
  have hloop : gdsEvictLoop (fun _ ↦ (1 : ℝ)) 2 sel s.cache s.level s.prio s.lastUsed p =
      ({b}, s.prio a) := by
    rw [gdsEvictLoop_of_gt hgt hne, hchoose, herase]
    exact gdsEvictLoop_of_le hroom1
  set s' := hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) cost 2 sel s p
  have hs'_eq : s' =
      { cache := insert p {b}
        level := s.prio a
        prio := Function.update s.prio p (s.prio a + cost p)
        lastUsed := Function.update s.lastUsed p s.clock
        clock := s.clock + 1 } := by
    simp only [s', hitUpdateGdsStep, hp_not, ↓reduceIte, hloop, div_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hs'_eq]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · rw [hs'_eq]
    exact Function.update_of_ne hpb.symm _ _
  · rw [hs'_eq]
    exact Function.update_self p _ _

/-- Exact cost of one half-cycle `[b, c, c, 0]` for `hitUpdateGdsStep` starting from `{0, b}`
(with `b ≠ c`, `b ≠ 0`, `c ≠ 0`): incurs cost `C_cost + 1` and ends in `{0, c}`. -/
private theorem hitUpdateGds_halfCycle {C_cost : ℕ}
    (sel : MinSelector (Fin 3)) {s : GdsState (Fin 3)} {b c : Fin 3}
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc : b ≠ c)
    (hcache : s.cache = {0, b}) :
    (hitUpdateGdsRun (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s [b, c, c, 0]).cache =
        {0, c} ∧
      hitUpdateGdsCost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s [b, c, c, 0] =
        (C_cost : ℝ) + 1 := by
  have hcost0 : counterexampleCost C_cost 0 = (C_cost : ℝ) := by simp [counterexampleCost]
  have hcostb : counterexampleCost C_cost b = 1 := by simp [counterexampleCost, hb0]
  have hcostc : counterexampleCost C_cost c = 1 := by simp [counterexampleCost, hc0]
  -- 1. Hit `b`
  obtain ⟨s1, hs1⟩ :
      ∃ s1, s1 = hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s b :=
    ⟨_, rfl⟩
  have h1 := hitUpdateGdsStep_hit_pair (cost := counterexampleCost C_cost) sel hb0.symm hcache
  rw [← hs1] at h1
  have hb_in_s : b ∈ s.cache := by rw [hcache]; simp
  have h1_lt : s1.prio 0 < s1.prio b := by linarith [h1.2.1, h1.2.2, hcostb]
  -- 2. Miss `c` (evicts `0`, leaves `{b, c}` with `H b = H c = H 0 + 1`)
  obtain ⟨s2, hs2⟩ :
      ∃ s2, s2 = hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s1 c :=
    ⟨_, rfl⟩
  have h2 := hitUpdateGdsStep_miss_pair (cost := counterexampleCost C_cost) sel
    hb0.symm hc0 hbc.symm h1.1 h1_lt
  rw [← hs2] at h2
  have hc_not_s1 : c ∉ s1.cache := by
    rw [h1.1, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hc0, hbc.symm⟩
  -- 3. Hit `c` (raises `L` to `H b`, sets `H c = H b + 1 > H b`)
  obtain ⟨s3, hs3⟩ :
      ∃ s3, s3 = hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s2 c :=
    ⟨_, rfl⟩
  have h3 := hitUpdateGdsStep_hit_pair (cost := counterexampleCost C_cost) sel hbc h2.1
  rw [← hs3] at h3
  have hc_in_s2 : c ∈ s2.cache := by rw [h2.1]; simp
  have h3_lt : s3.prio b < s3.prio c := by linarith [h3.2.1, h3.2.2, hcostc]
  -- 4. Miss `0` (evicts `b`, leaves `{c, 0} = {0, c}`)
  obtain ⟨s4, hs4⟩ :
      ∃ s4, s4 = hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s3 0 :=
    ⟨_, rfl⟩
  have h4 := hitUpdateGdsStep_miss_pair (cost := counterexampleCost C_cost) sel
    hbc hb0.symm hc0.symm h3.1 h3_lt
  rw [← hs4] at h4
  have h0_not_s3 : (0 : Fin 3) ∉ s3.cache := by
    rw [h3.1, Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hb0.symm, hc0.symm⟩
  have hs4_cache : s4.cache = {0, c} := h4.1.trans (Finset.pair_comm c 0)
  refine ⟨?_, ?_⟩
  · rw [hitUpdateGdsRun_cons, ← hs1, hitUpdateGdsRun_cons, ← hs2,
      hitUpdateGdsRun_cons, ← hs3, hitUpdateGdsRun_cons, ← hs4, hitUpdateGdsRun_nil]
    exact hs4_cache
  · rw [hitUpdateGdsCost_cons, ← hs1, hitUpdateGdsCost_cons, ← hs2,
      hitUpdateGdsCost_cons, ← hs3, hitUpdateGdsCost_cons, ← hs4, hitUpdateGdsCost_nil,
      stepCost_of_mem hb_in_s, stepCost_of_notMem hc_not_s1, stepCost_of_mem hc_in_s2,
      stepCost_of_notMem h0_not_s3, hcostc, hcost0]
    ring

/-- Exact cost of `hitUpdateGdsStep` on `N` full cycles `[1, 2, 2, 0, 2, 1, 1, 0]` starting from
`{0, 1}` is `N * (2 * C_cost + 2)`. -/
private theorem hitUpdateGdsCost_cycles {C_cost : ℕ}
    (sel : MinSelector (Fin 3)) (N : ℕ) :
    ∀ (s : GdsState (Fin 3)), s.cache = {0, 1} →
      hitUpdateGdsCost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s
          (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten =
        (N : ℝ) * (2 * (C_cost : ℝ) + 2) := by
  induction N with
  | zero =>
    intro s _
    simp only [List.replicate_zero, List.flatten_nil, hitUpdateGdsCost_nil, Nat.cast_zero, zero_mul]
  | succ N ih =>
    intro s hcache
    rw [List.replicate_succ, List.flatten_cons]
    have hsplit : ([1, 2, 2, 0, 2, 1, 1, 0] : List (Fin 3)) ++
        (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten =
        [1, 2, 2, 0] ++ ([2, 1, 1, 0] ++
          (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten) := rfl
    rw [hsplit, hitUpdateGdsCost_append, hitUpdateGdsCost_append]
    have ha := hitUpdateGds_halfCycle (C_cost := C_cost) sel (b := 1) (c := 2)
      (by decide) (by decide) (by decide) hcache
    set s4 := hitUpdateGdsRun (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s [1, 2, 2, 0]
    have hb := hitUpdateGds_halfCycle (C_cost := C_cost) sel (b := 2) (c := 1)
      (by decide) (by decide) (by decide) ha.1
    rw [ha.2, hb.2, ih _ hb.1]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

/-- Valid offline schedule keeping `0` resident across `N` cycles `[1, 2, 2, 0, 2, 1, 1, 0]` with
cost `2 * N`. -/
private theorem offline_hit_cycles_cost (C_cost N : ℕ) :
    ValidSchedule (fun _ ↦ (1 : ℝ)) 2 ({0, 1} : Finset (Fin 3))
        (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten
        (List.replicate N
          [{0, 1}, {0, 2}, {0, 2}, {0, 2}, {0, 2}, {0, 1}, {0, 1}, {0, 1}]).flatten ∧
      scheduleCost (counterexampleCost C_cost) ({0, 1} : Finset (Fin 3))
        (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten
        (List.replicate N
          [{0, 1}, {0, 2}, {0, 2}, {0, 2}, {0, 2}, {0, 1}, {0, 1}, {0, 1}]).flatten =
        (2 : ℝ) * (N : ℝ) := by
  have hu01 : usedSize (fun _ ↦ (1 : ℝ)) ({0, 1} : Finset (Fin 3)) ≤ 2 := by
    rw [usedSize_insert_of_notMem (by decide), usedSize_singleton]; norm_num
  have hu02 : usedSize (fun _ ↦ (1 : ℝ)) ({0, 2} : Finset (Fin 3)) ≤ 2 := by
    rw [usedSize_insert_of_notMem (by decide), usedSize_singleton]; norm_num
  induction N with
  | zero =>
    simp only [List.replicate_zero, List.flatten_nil, validSchedule_nil, scheduleCost_nil,
      Nat.cast_zero, mul_zero, and_self]
  | succ N ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons]
    refine ⟨?_, ?_⟩
    · refine ⟨⟨hu01, hu01, by decide, by decide⟩,
        ⟨hu01, hu02, by decide, by decide⟩,
        ⟨hu02, hu02, by decide, by decide⟩,
        ⟨hu02, hu02, by decide, by decide⟩,
        ⟨hu02, hu02, by decide, by decide⟩,
        ⟨hu02, hu01, by decide, by decide⟩,
        ⟨hu01, hu01, by decide, by decide⟩,
        ⟨hu01, hu01, by decide, by decide⟩, ih.1⟩
    · change stepCost (counterexampleCost C_cost) {0, 1} 1 +
        (stepCost (counterexampleCost C_cost) {0, 1} 2 +
          (stepCost (counterexampleCost C_cost) {0, 2} 2 +
            (stepCost (counterexampleCost C_cost) {0, 2} 0 +
              (stepCost (counterexampleCost C_cost) {0, 2} 2 +
                (stepCost (counterexampleCost C_cost) {0, 2} 1 +
                  (stepCost (counterexampleCost C_cost) {0, 1} 1 +
                    (stepCost (counterexampleCost C_cost) {0, 1} 0 +
                      scheduleCost (counterexampleCost C_cost) {0, 1}
                        (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten
                        (List.replicate N
                          [{0, 1}, {0, 2}, {0, 2}, {0, 2}, {0, 2}, {0, 1}, {0, 1},
                            {0, 1}]).flatten))))))) = _
      rw [stepCost_of_mem (M := ({0, 1} : Finset (Fin 3))) (p := 1) (by decide),
        stepCost_of_notMem (M := ({0, 1} : Finset (Fin 3))) (p := 2) (by decide),
        stepCost_of_mem (M := ({0, 2} : Finset (Fin 3))) (p := 2) (by decide),
        stepCost_of_mem (M := ({0, 2} : Finset (Fin 3))) (p := 0) (by decide),
        stepCost_of_notMem (M := ({0, 2} : Finset (Fin 3))) (p := 1) (by decide),
        stepCost_of_mem (M := ({0, 1} : Finset (Fin 3))) (p := 0) (by decide), ih.2]
      simp only [counterexampleCost, show (1 : Fin 3) ≠ 0 by decide,
        show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte, Nat.cast_add, Nat.cast_one]
      ring

/-- **Disproof 2 (`Formalization Notes` — Algorithm 1 line 2 hit update)**:
even after repairing lines (5)–(6) to standard Cao–Irani eviction order, keeping line (2)
(`L ← min_{q ∈ M \ {p}} H(q)` on hits) makes GDS NOT `(c, b)`-competitive for ANY `c, b : ℝ` and
ANY tie-breaking selector `sel`, even for unit-size items, `k = 2`, exact power-of-two costs, and
nonempty `M \ {p}` on every hit. -/
theorem hitUpdateGds_not_competitive (c b : ℝ) :
    ∃ (C_cost : ℕ) (reqs : List (Fin 3)) (offStates : List (Finset (Fin 3))),
      (∃ m : ℕ, C_cost = 2 ^ m) ∧
      ValidSchedule (fun _ ↦ (1 : ℝ)) 2 ∅ reqs offStates ∧
      ∀ (sel : MinSelector (Fin 3)),
        c * scheduleCost (counterexampleCost C_cost) ∅ reqs offStates + b <
          hitUpdateGdsCost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel
            (GdsState.init (Fin 3)) reqs := by
  obtain ⟨m_nat, hm_nat⟩ := exists_nat_gt (c + 1)
  set C_cost := 2 ^ m_nat
  have hC_gt_c : c + 1 < (C_cost : ℝ) := by
    have hpow_r : (m_nat : ℝ) < (C_cost : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((c - 1) * ((C_cost : ℝ) + 1) + b)
  refine ⟨C_cost, [0, 1] ++ (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten,
    [{0}, {0, 1}] ++
      (List.replicate N
        [{0, 1}, {0, 2}, {0, 2}, {0, 2}, {0, 2}, {0, 1}, {0, 1}, {0, 1}]).flatten,
    ⟨m_nat, rfl⟩, ?_, ?_⟩
  · have hu0 : usedSize (fun _ ↦ (1 : ℝ)) ({0} : Finset (Fin 3)) ≤ 2 := by
      rw [usedSize_singleton]; norm_num
    have hu01 : usedSize (fun _ ↦ (1 : ℝ)) ({0, 1} : Finset (Fin 3)) ≤ 2 := by
      rw [usedSize_insert_of_notMem (by decide), usedSize_singleton]; norm_num
    have hpref : ValidSchedule (fun _ ↦ (1 : ℝ)) 2 ∅ ([0, 1] : List (Fin 3)) [{0}, {0, 1}] :=
      ⟨⟨by rw [usedSize_empty]; norm_num, hu0, by decide, by decide⟩,
       ⟨hu0, hu01, by decide, by decide⟩, trivial⟩
    exact validSchedule_append hpref (offline_hit_cycles_cost C_cost N).1
  · intro sel
    have hoff_cost :
        scheduleCost (counterexampleCost C_cost) ∅
            ([0, 1] ++ (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten)
            ([{0}, {0, 1}] ++
              (List.replicate N
                [{0, 1}, {0, 2}, {0, 2}, {0, 2}, {0, 2}, {0, 1}, {0, 1}, {0, 1}]).flatten) =
          (C_cost : ℝ) + 1 + 2 * (N : ℝ) := by
      rw [scheduleCost_append (by simp)]
      have hpref_cost :
          scheduleCost (counterexampleCost C_cost) ∅ ([0, 1] : List (Fin 3)) [{0}, {0, 1}] =
            (C_cost : ℝ) + 1 := by
        rw [scheduleCost_cons, scheduleCost_cons, scheduleCost_nil,
          stepCost_of_notMem (by decide), stepCost_of_notMem (by decide)]
        simp only [counterexampleCost, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
        ring
      rw [hpref_cost, show finalState (∅ : Finset (Fin 3)) [{0}, {0, 1}] = {0, 1} by rfl,
        (offline_hit_cycles_cost C_cost N).2]
    set s0 := GdsState.init (Fin 3)
    set s1 := hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s0 0
    have hs1_cache : s1.cache = {0} := by
      have hroom : usedSize (fun _ ↦ (1 : ℝ)) (∅ : Finset (Fin 3)) + 1 ≤ 2 := by
        rw [usedSize_empty]; norm_num
      have hs1_eq : s1 =
          { cache := insert 0 ∅
            level := 0
            prio := Function.update s0.prio 0 (0 + counterexampleCost C_cost 0 / 1)
            lastUsed := Function.update s0.lastUsed 0 0
            clock := 1 } := by
        simp only [s1, hitUpdateGdsStep, s0, GdsState.init_cache, GdsState.init_level,
          GdsState.init_clock, Finset.notMem_empty, ↓reduceIte,
          gdsEvictLoop_of_le hroom, zero_add]
      rw [hs1_eq]
      rfl
    have h1_not_s1 : (1 : Fin 3) ∉ s1.cache := by rw [hs1_cache]; decide
    set s2 := hitUpdateGdsStep (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s1 1
    have hs2_cache : s2.cache = {0, 1} := by
      have hroom : usedSize (fun _ ↦ (1 : ℝ)) s1.cache + 1 ≤ 2 := by
        rw [hs1_cache, usedSize_singleton]; norm_num
      have hs2_eq : s2 =
          { cache := insert 1 s1.cache
            level := s1.level
            prio := Function.update s1.prio 1 (s1.level + counterexampleCost C_cost 1 / 1)
            lastUsed := Function.update s1.lastUsed 1 s1.clock
            clock := s1.clock + 1 } := by
        simp only [s2, hitUpdateGdsStep, h1_not_s1, ↓reduceIte, gdsEvictLoop_of_le hroom]
      rw [hs2_eq, hs1_cache]
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hon_cost :
        hitUpdateGdsCost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s0
            ([0, 1] ++ (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten) =
          ((C_cost : ℝ) + 1) + (N : ℝ) * (2 * (C_cost : ℝ) + 2) := by
      change hitUpdateGdsCost (fun _ ↦ (1 : ℝ)) (counterexampleCost C_cost) 2 sel s0
          (0 :: 1 :: (List.replicate N [1, 2, 2, 0, 2, 1, 1, 0]).flatten) = _
      rw [hitUpdateGdsCost_cons, hitUpdateGdsCost_cons,
        stepCost_of_notMem
          (by simp only [s0, GdsState.init_cache, Finset.notMem_empty, not_false_eq_true]),
        stepCost_of_notMem h1_not_s1,
        hitUpdateGdsCost_cycles sel N s2 hs2_cache]
      simp only [counterexampleCost, ↓reduceIte, show (1 : Fin 3) ≠ 0 by decide]
      ring
    rw [hoff_cost, hon_cost]
    have hmargin : (1 : ℝ) ≤ 2 * (C_cost : ℝ) + 2 - 2 * c := by linarith
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    nlinarith

end Counterexamples

/-! ### Concrete non-degenerate intended-domain joint-hypothesis witnesses -/

section Witnesses

/-- Concrete variable-size item profile on `Fin 5` (`sizes = (2, 3, 4, 2, 5)`, cache capacity `10`,
Table 1 ratios `(363, 83, 10, 7, 400)` with precision `p = 4` and upper bound `U = 500`). -/
@[expose]
def witnessSize : Fin 5 → ℝ
  | 0 => 2
  | 1 => 3
  | 2 => 4
  | 3 => 2
  | 4 => 5

/-- Concrete integer cost-to-size ratios on `Fin 5` incorporating all four Table 1 examples. -/
@[expose]
def witnessRatio : Fin 5 → ℕ
  | 0 => 363
  | 1 => 83
  | 2 => 10
  | 3 => 7
  | 4 => 400

/-- Concrete item costs `cost q = ratio q * size q` on `Fin 5`. -/
@[expose]
def witnessCost (q : Fin 5) : ℝ :=
  (witnessRatio q : ℝ) * witnessSize q

/-- Joint intended-domain non-vacuity witness instantiating Propositions 1, 2, and 3
simultaneously on a variable-size, variable-cost 5-item KVS (`k = 10`, `p = 4`, `U = 500`) with a
multi-step request trace containing hits, misses, and evictions. -/
theorem intended_domain_witness_prop1_prop2_prop3 :
    let reqs : List (Fin 5) := [0, 1, 2, 3, 0, 4, 2, 1]
    let sEnd := campRun 4 witnessRatio 1 witnessSize 10 (CampState.init (Fin 5)) reqs
    CampInv 4 witnessRatio 1 witnessSize 10 sEnd ∧
      sEnd.activeBuckets.card ≤ (Nat.clog 2 (500 + 1) - 4 + 1) * 2 ^ 4 ∧
      campCost 4 witnessRatio 1 witnessSize witnessCost 10 (CampState.init (Fin 5)) reqs ≤
        (1 + (2 : ℝ) ^ (-(4 : ℤ) + 1)) * 10 * optCost witnessSize witnessCost 10 ∅ reqs := by
  have hsize_ge : ∀ q : Fin 5, (1 : ℝ) ≤ witnessSize q := by
    intro q; fin_cases q <;> norm_num [witnessSize]
  have hsize_pos : ∀ q : Fin 5, (0 : ℝ) < witnessSize q := fun q ↦
    lt_of_lt_of_le zero_lt_one (hsize_ge q)
  have hfit : ∀ q : Fin 5, witnessSize q ≤ 10 := by
    intro q; fin_cases q <;> norm_num [witnessSize]
  have hrange : ∀ q : Fin 5, witnessRatio q ∈ Finset.Icc 1 500 := by
    intro q; fin_cases q <;> decide
  have hp_le : 4 ≤ Nat.clog 2 (500 + 1) := by
    exact Nat.le_of_lt ((Nat.lt_clog_iff_pow_lt (by decide)).2 (by decide))
  have hinv := (campRun_inv_and_simulates_gds (p_prec := 4) (ratio := witnessRatio) (scale := 1)
    zero_lt_one hsize_pos hfit (campInv_init (by norm_num)) [0, 1, 2, 3, 0, 4, 2, 1]).1
  refine ⟨hinv,
    camp_activeBuckets_card_le_prop2 hinv (fun q _ ↦ hrange q) hp_le,
    camp_competitive (by decide) (by norm_num) hsize_ge hfit (fun _ ↦ rfl) _⟩

/-- Concrete non-degenerate witness for the Section 3.1 evolving access-pattern eviction guarantee
(`camp_evicts_old_trace_of_max_ratio_size_ge`) on `Fin 6` with capacity `6` and variable sizes. -/
theorem intended_domain_witness_evolving_trace :
    let sz : Fin 6 → ℝ := fun i ↦ if i.val < 2 then 2 else 3
    let rt : Fin 6 → ℕ := fun i ↦ if i.val < 2 then 10 else 100
    let s₁ := campRun 4 rt 1 sz 6 (CampState.init (Fin 6)) [0, 1]
    ∀ x ∈ s₁.cache, x ∉ (campRun 4 rt 1 sz 6 s₁ [2, 3, 4]).cache := by
  intro sz rt s₁
  have hpos : ∀ q : Fin 6, 0 < sz q := fun q ↦ by
    fin_cases q <;> norm_num [sz]
  have hfit : ∀ q : Fin 6, sz q ≤ 6 := fun q ↦ by
    fin_cases q <;> norm_num [sz]
  have hs₁ : CampInv 4 rt 1 sz 6 s₁ :=
    (campRun_inv_and_simulates_gds (p_prec := 4) (ratio := rt) (scale := 1)
      zero_lt_one hpos hfit (campInv_init (by norm_num)) [0, 1]).1
  have hs₁_sub : s₁.cache ⊆ {0, 1} := by
    have hsim := (campRun_inv_and_simulates_gds (p_prec := 4) (ratio := rt) (scale := 1)
      zero_lt_one hpos hfit (campInv_init (by norm_num)) [0, 1]).2.1
    intro x hx
    by_contra hx_not
    have hx_not_req : x ∉ ([0, 1] : List (Fin 6)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      intro h
      apply hx_not
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact h
    have hx_gds : x ∈ (gdsRun sz (roundedCost 4 rt 1 sz) 6 (lruMinSelector (Fin 6))
        (GdsState.init (Fin 6)) [0, 1]).cache := by
      have hcache_eq := congrArg GdsState.cache hsim
      rw [CampState.toGdsState_init] at hcache_eq
      exact hcache_eq ▸ hx
    have hnever : ∀ (rs : List (Fin 6)) (st : GdsState (Fin 6)),
        x ∉ rs → x ∉ st.cache →
        x ∉ (gdsRun sz (roundedCost 4 rt 1 sz) 6 (lruMinSelector (Fin 6)) st rs).cache := by
      intro rs
      induction rs with
      | nil => intro st _ hnot; rw [gdsRun_nil]; exact hnot
      | cons r rs' ihr =>
        intro st hxr hnot
        rw [gdsRun_cons]
        have hxr_ne : x ≠ r := fun h ↦ hxr (h ▸ List.mem_cons_self)
        apply ihr _ (fun h ↦ hxr (List.mem_cons_of_mem r h))
        by_cases hr : r ∈ st.cache
        · rw [gdsStep_of_mem hr]; exact hnot
        · rw [gdsStep_of_notMem hr]
          simp only [Finset.mem_insert, hxr_ne, false_or]
          intro hm
          exact hnot (gdsEvictLoop_subset _ _ _ _ _ hm)
    exact hnever [0, 1] (GdsState.init (Fin 6)) hx_not_req (Finset.notMem_empty x) hx_gds
  have h100 : campRound 4 100 = 96 := by
    have hlog : Nat.log 2 100 = 6 := (Nat.log_eq_iff (by decide)).2 (by norm_num)
    have hbl : bitLength 100 = 7 := by rw [bitLength_of_pos (by decide), hlog]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_campRound, hbl]
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | n + 8 =>
      have h1 : (100 : ℕ).testBit (n + 8) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 8 n)))
      have h2 : (96 : ℕ).testBit (n + 8) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide)
          (Nat.pow_le_pow_right (by decide) (Nat.le_add_left 8 n)))
      simp only [h1, h2, Bool.and_false]
  have h10 : campRound 4 10 = 10 := table1_example_3
  exact camp_evicts_old_trace_of_max_ratio_size_ge (R_max := 96) zero_lt_one hpos hfit hs₁
    (hmax := by
      intro x hx
      have h01 := hs₁_sub hx
      rw [Finset.mem_insert, Finset.mem_singleton] at h01
      rcases h01 with rfl | rfl <;>
        simp only [rt, Fin.val_zero, Fin.val_one, show (0 : ℕ) < 2 by decide,
          show (1 : ℕ) < 2 by decide, ↓reduceIte, h10] <;> decide)
    (hdisj := by
      intro r hr hrc
      have h01 := hs₁_sub hrc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact absurd h01 (by decide))
    (S := {2, 3})
    (hS_req := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> decide)
    (hS_max := by
      intro y hy
      rw [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl <;> exact h100)
    (hS_size := by
      rw [usedSize_insert_of_notMem (by decide), usedSize_singleton]
      norm_num [sz])

end Witnesses

end Papers.arxiv_2411_01246
