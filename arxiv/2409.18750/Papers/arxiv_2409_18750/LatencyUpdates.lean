module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Luciano Gualà, Stefano Leucci,
   Guido Proietti, Alessandro Straziota, "Temporal queries for dynamic temporal forests",
   arXiv:2409.18750, https://arxiv.org/abs/2409.18750. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_18750.LatencyForest
public import CslibFrontier.Foundations.NumberTheory.Harmonic
public import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Latency Auxiliary Forest Updates, Harmonic Potential, and Uniform Latencies (Section 4)

This module proves the head-rewiring characterizations for label addition, label deletion, link,
and cut on the latency auxiliary forest `ℱ(λ)` (`main.tex:543-586`), establishes exact `ℕ`-valued
floored harmonic potential bounds via `CslibFrontier.Foundations.NumberTheory.Harmonic`,
constructs the star-graph initial-potential witness (`main.tex:504` vs `main.tex:585`), and proves
the constant-rewiring specialization for uniform latencies (`main.tex:599-607`).

## Main definitions

* `latIsHead`, `latAllHeads`, `latHeads`, `latRedOrRoot`, `latAllRedOrRoot`: head (`ℋ_v`) and
  red-or-root node sets (`main.tex:543, 585`).
* `domThreshold`, `latAffectedBlock`: exact tie-broken domination threshold and contiguous
  affected block interval (`main.tex:554-557, 578`).
* `harmonicPotential`, `incPotential`, `decPotential`: `ℕ`-valued floored harmonic potentials
  `⌊c · H_M · count⌋₊` (`main.tex:564, 585`).
* `IsUniformLatency`: uniform-latency predicate `α = ℓ + δ` (`main.tex:600`).

## Main results

* `nextHopLabel_insert_iff`, `lat_addLabel_affected`, `lat_delLabel_affected`,
  `lat_link_affected`, `lat_cut_affected`: exact rewiring sets, binary-search head-discovery
  equivalence, and `R.card + h' ≤ h + 2` accounting bounds.
* `log_add_one_le_two_mul_harmonic`, `nat_floor_amortized_of_rat`, `harmonicPotential_inc_step`,
  `harmonicPotential_dec_step`: exact integer physicist inequalities.
* `star_decremental_potential_theta_M_log_M`: concrete star-graph witness with `L = 1`, `M = m`,
  and initial decremental potential `Θ(c · M log M)`.
* `lat_uniform_addLabel_R_empty`, `lat_uniform_delLabel_R_empty`: `O(1)` parent changes per update
  under uniform latencies (`cor:uniform_latencies`).
-/

public section

namespace Papers.arxiv_2409_18750

section LatencyAuxUpdates

variable {V : Type*} [LinearOrder V]

/-! ### Heads `ℋ_v`, Red/Root Nodes, and Exact Domination Threshold (`main.tex:543-586`) -/

/-- A node `a ∈ V(ℱ)` is a *head* (`main.tex:543`) iff it has no parent in `ℱ` or its parent
edge is blue (`latEdgeWeight F a b = 1`). -/
def latIsHead (F : LatencyTemporalForest V) (a : LatNode V) : Prop :=
  a ∈ latAuxNodes F ∧ ∀ b, latSigma F a = some b → latEdgeWeight F a b = 1

theorem latIsHead_iff (F : LatencyTemporalForest V) (a : LatNode V) :
    latIsHead F a ↔ a ∈ latAuxNodes F ∧ ∀ b, latSigma F a = some b → latEdgeWeight F a b = 1 :=
  Iff.rfl

instance instDecidableLatIsHead (F : LatencyTemporalForest V) :
    DecidablePred (latIsHead F) := fun a =>
  match h : latSigma F a with
  | none => decidable_of_iff (a ∈ latAuxNodes F) (by unfold latIsHead; simp [h])
  | some b =>
    decidable_of_iff (a ∈ latAuxNodes F ∧ latEdgeWeight F a b = 1) (by unfold latIsHead; simp [h])

/-- All heads in `ℱ(λ)`. -/
def latAllHeads (F : LatencyTemporalForest V) : Finset (LatNode V) :=
  (latAuxNodes F).filter (latIsHead F)

theorem mem_latAllHeads_iff (F : LatencyTemporalForest V) (a : LatNode V) :
    a ∈ latAllHeads F ↔ a ∈ latAuxNodes F ∧ latIsHead F a := by
  unfold latAllHeads; simp

/-- Block head set `ℋ_v` (`main.tex:543`): heads belonging to block `ℬ_v`. -/
def latHeads (F : LatencyTemporalForest V) (v : V) : Finset (LatNode V) :=
  (latAuxBlock F v).filter (latIsHead F)

theorem mem_latHeads_iff (F : LatencyTemporalForest V) (v : V) (a : LatNode V) :
    a ∈ latHeads F v ↔ a ∈ latAuxBlock F v ∧ latIsHead F a := by
  unfold latHeads; simp

theorem latHeads_subset_latAuxBlock (F : LatencyTemporalForest V) (v : V) :
    latHeads F v ⊆ latAuxBlock F v :=
  Finset.filter_subset _ _

/-- A node `a ∈ V(ℱ)` is a root or has a red parent edge (`main.tex:585`). -/
def latRedOrRoot (F : LatencyTemporalForest V) (a : LatNode V) : Prop :=
  a ∈ latAuxNodes F ∧ ∀ b, latSigma F a = some b → latEdgeWeight F a b = 0

instance instDecidableLatRedOrRoot (F : LatencyTemporalForest V) :
    DecidablePred (latRedOrRoot F) := fun a =>
  match h : latSigma F a with
  | none => decidable_of_iff (a ∈ latAuxNodes F) (by unfold latRedOrRoot; simp [h])
  | some b =>
    decidable_of_iff (a ∈ latAuxNodes F ∧ latEdgeWeight F a b = 0)
      (by unfold latRedOrRoot; simp [h])

/-- All root or red-edged nodes in `ℱ(λ)` (`main.tex:585`). -/
def latAllRedOrRoot (F : LatencyTemporalForest V) : Finset (LatNode V) :=
  (latAuxNodes F).filter (latRedOrRoot F)

theorem mem_latAllRedOrRoot_iff (F : LatencyTemporalForest V) (a : LatNode V) :
    a ∈ latAllRedOrRoot F ↔
      a ∈ latAuxNodes F ∧ ∀ b, latSigma F a = some b → latEdgeWeight F a b = 0 := by
  unfold latAllRedOrRoot
  rw [Finset.mem_filter]
  unfold latRedOrRoot
  exact ⟨fun ⟨ha, _, h⟩ => ⟨ha, h⟩, fun ⟨ha, h⟩ => ⟨ha, ha, h⟩⟩

theorem latAllHeads_card_le (F : LatencyTemporalForest V) :
    (latAllHeads F).card ≤ F.totalLabels := by
  rw [← latAuxNodes_card F]; exact Finset.card_filter_le _ _

theorem latAllRedOrRoot_card_le (F : LatencyTemporalForest V) :
    (latAllRedOrRoot F).card ≤ F.totalLabels := by
  rw [← latAuxNodes_card F]; exact Finset.card_filter_le _ _

/-- Exact tie-broken domination threshold `ℓ⁻` for inserting/deleting `(ℓ, α)` in `S`
(`main.tex:554, 578`): the maximum departure time `ℓ''` over all `(ℓ'', α'') ∈ S` that strictly
dominate `(ℓ, α)` under `NextHop`, i.e., `α'' < α ∨ (α'' = α ∧ ℓ < ℓ'')`. -/
def domThreshold (S : Finset (ℤ × ℤ)) (ℓ α : ℤ) : WithBot ℤ :=
  ((S.filter (fun q => q.2 < α ∨ (q.2 = α ∧ ℓ < q.1))).image Prod.fst).max

theorem domThreshold_empty (ℓ α : ℤ) : domThreshold (∅ : Finset (ℤ × ℤ)) ℓ α = ⊥ := by
  unfold domThreshold; simp

theorem domThreshold_insert_self (S : Finset (ℤ × ℤ)) (ℓ α : ℤ) :
    domThreshold (insert (ℓ, α) S) ℓ α = domThreshold S ℓ α := by
  unfold domThreshold; congr 2; ext q
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hq, hlt⟩
    · omega
    · exact ⟨hq, hlt⟩
  · rintro ⟨hq, hlt⟩; exact ⟨Or.inr hq, hlt⟩

theorem domThreshold_lt_iff {S : Finset (ℤ × ℤ)} {ℓ α t : ℤ} :
    domThreshold S ℓ α < (t : WithBot ℤ) ↔
      ∀ q ∈ S, (q.2 < α ∨ (q.2 = α ∧ ℓ < q.1)) → q.1 < t := by
  unfold domThreshold
  cases hmax : ((S.filter (fun q => q.2 < α ∨ (q.2 = α ∧ ℓ < q.1))).image Prod.fst).max with
  | bot =>
    rw [Finset.max_eq_bot, Finset.image_eq_empty, Finset.filter_eq_empty_iff] at hmax
    simp only [WithBot.bot_lt_coe, true_iff]
    intro q hq hdom; exact (hmax hq hdom).elim
  | coe m =>
    rw [WithBot.coe_lt_coe]
    have hm := Finset.mem_of_max hmax
    rw [Finset.mem_image] at hm
    rcases hm with ⟨q₀, hq₀, rfl⟩
    rw [Finset.mem_filter] at hq₀
    constructor
    · intro hlt q hq hdom
      have hle : q.1 ≤ q₀.1 := Finset.le_max_of_eq
        (Finset.mem_image.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hdom⟩, rfl⟩) hmax
      omega
    · intro h; exact h q₀ hq₀.1 hq₀.2

/-- Exact biconditional for when inserting `(ℓ, α)` changes `nextHopLabel`:
`nextHopLabel (insert (ℓ, α) S) t = some (ℓ, α) ↔ domThreshold S ℓ α < t ∧ t ≤ ℓ`, and otherwise
`nextHopLabel` is unchanged (`main.tex:554-558`). -/
theorem nextHopLabel_insert_iff {S : Finset (ℤ × ℤ)} {ℓ α t : ℤ} :
    (nextHopLabel (insert (ℓ, α) S) t = some (ℓ, α) ↔
      domThreshold S ℓ α < (t : WithBot ℤ) ∧ t ≤ ℓ) ∧
    (¬(domThreshold S ℓ α < (t : WithBot ℤ) ∧ t ≤ ℓ) →
      nextHopLabel (insert (ℓ, α) S) t = nextHopLabel S t) := by
  constructor
  · rw [nextHopLabel_eq_some_iff, domThreshold_lt_iff]
    constructor
    · rintro ⟨_, hle, hmin, hmax⟩
      refine ⟨fun q hq hdom => ?_, hle⟩
      by_contra hnot
      have hqt : t ≤ q.1 := not_lt.mp hnot
      have hq' : q ∈ insert (ℓ, α) S := Finset.mem_insert_of_mem hq
      rcases hdom with hlt | ⟨heq, hlt⟩
      · have := hmin q hq' hqt; omega
      · have := hmax q hq' hqt heq; omega
    · rintro ⟨hdom, hle⟩
      refine ⟨Finset.mem_insert_self _ _, hle, fun q hq hqt => ?_, fun q hq hqt hqa => ?_⟩
      · rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact le_rfl
        · by_contra hlt; exact not_lt_of_ge hqt (hdom q hqS (Or.inl (lt_of_not_ge hlt)))
      · rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact le_rfl
        · by_contra hlt; exact not_lt_of_ge hqt (hdom q hqS (Or.inr ⟨hqa, lt_of_not_ge hlt⟩))
  · intro hnot
    by_cases hle : t ≤ ℓ
    · have hndom : ¬domThreshold S ℓ α < (t : WithBot ℤ) := fun h => hnot ⟨h, hle⟩
      rw [domThreshold_lt_iff] at hndom
      push Not at hndom
      rcases hndom with ⟨q₀, hq₀S, hdom₀, htq₀⟩
      cases hS : nextHopLabel S t with
      | none =>
        exfalso
        have := (nextHopLabel_eq_none_iff.mp hS) q₀ hq₀S; omega
      | some p =>
        rcases p with ⟨ℓ₁, α₁⟩
        obtain ⟨hpS, htp, hmin, hmax⟩ := nextHopLabel_eq_some_iff.mp hS
        refine nextHopLabel_eq_some_iff.mpr
          ⟨Finset.mem_insert_of_mem hpS, htp, fun q hq hqt => ?_, fun q hq hqt hqa => ?_⟩
        · rcases Finset.mem_insert.mp hq with rfl | hqS
          · have hα₁q₀ : α₁ ≤ q₀.2 := hmin q₀ hq₀S htq₀
            rcases hdom₀ with hlt | ⟨heq, _⟩ <;> omega
          · exact hmin q hqS hqt
        · rcases Finset.mem_insert.mp hq with rfl | hqS
          · have hα₁q₀ : α₁ ≤ q₀.2 := hmin q₀ hq₀S htq₀
            rcases hdom₀ with hlt | ⟨heq, hlt⟩
            · omega
            · have hαeq : q₀.2 = α₁ := heq.trans hqa
              have hq₀le : q₀.1 ≤ ℓ₁ := hmax q₀ hq₀S htq₀ hαeq
              omega
          · exact hmax q hqS hqt hqa
    · cases hS : nextHopLabel S t with
      | none =>
        rw [nextHopLabel_eq_none_iff] at hS ⊢
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · omega
        · exact hS q hqS
      | some p =>
        rcases p with ⟨ℓ₁, α₁⟩
        obtain ⟨hpS, htp, hmin, hmax⟩ := nextHopLabel_eq_some_iff.mp hS
        refine nextHopLabel_eq_some_iff.mpr
          ⟨Finset.mem_insert_of_mem hpS, htp, fun q hq hqt => ?_, fun q hq hqt hqa => ?_⟩
        · rcases Finset.mem_insert.mp hq with rfl | hqS
          · omega
          · exact hmin q hqS hqt
        · rcases Finset.mem_insert.mp hq with rfl | hqS
          · omega
          · exact hmax q hqS hqt hqa

/-- The contiguous block interval
`A = { x ∈ ℬ_v(λ) | domThreshold(λ(e_v), ℓ, α) < x.arrival ≤ ℓ }` affected by adding/deleting
`(ℓ, α)` on edge `e_v` (`main.tex:556-557`). -/
def latAffectedBlock (F : LatencyTemporalForest V) (v : V) (ℓ α : ℤ) : Finset (LatNode V) :=
  (latAuxBlock F v).filter
    (fun x => domThreshold (F.labels v) ℓ α < (x.arrival : WithBot ℤ) ∧ x.arrival ≤ ℓ)

theorem mem_latAffectedBlock_iff (F : LatencyTemporalForest V) {v : V} {ℓ α : ℤ} {x : LatNode V} :
    x ∈ latAffectedBlock F v ℓ α ↔
      x ∈ latAuxBlock F v ∧ domThreshold (F.labels v) ℓ α < (x.arrival : WithBot ℤ) ∧
        x.arrival ≤ ℓ := by
  unfold latAffectedBlock; simp

/-- **Label-addition update & head-accounting theorem (`main.tex:552-568`)**:
When `F'` adds a single label `(ℓ, α)` to edge `e_v` (`p(v) = some pv`), letting
`A = latAffectedBlock F v ℓ α`, `sPred = finsetStrictPred (latAuxBlock F pv) ⟨α, ℓ, v⟩`, and
`R = A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F a ≠ latSigma F' a)`:
1. `V(ℱ') = insert ⟨α, ℓ, v⟩ V(ℱ)`.
2. Every node `a ∈ V(ℱ)` outside `A ∪ sPred` keeps the same parent (`latSigma F a = latSigma F' a`).
3. Every `a ∈ R` was a blue-edged head in `F` and becomes red-edged (non-head) in `F'`.
4. `R.card + (latAllHeads F').card ≤ (latAllHeads F).card + 2` (incremental accounting).
5. `R.card + (latAllRedOrRoot F).card ≤ (latAllRedOrRoot F').card + 2` (decremental accounting). -/
theorem lat_addLabel_affected (F F' : LatencyTemporalForest V) {v pv : V} {ℓ α : ℤ}
    (hforest : F.forest = F'.forest) (hpv : F.forest.parent v = some pv)
    (hnotmem : (ℓ, α) ∉ F.labels v) (hlab_v : F'.labels v = insert (ℓ, α) (F.labels v))
    (hsame : ∀ x, x ≠ v → F.labels x = F'.labels x) :
    let A := latAffectedBlock F v ℓ α
    let sPred := finsetStrictPred (latAuxBlock F pv) ⟨α, ℓ, v⟩
    let R := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F a ≠ latSigma F' a)
    latAuxNodes F' = insert ⟨α, ℓ, v⟩ (latAuxNodes F) ∧
    (∀ a ∈ latAuxNodes F, a ∉ A → sPred ≠ some a → latSigma F a = latSigma F' a) ∧
    (∀ a ∈ R, latIsHead F a ∧ ¬latIsHead F' a ∧ ¬latRedOrRoot F a ∧ latRedOrRoot F' a) ∧
    R.card + (latAllHeads F').card ≤ (latAllHeads F).card + 2 ∧
    R.card + (latAllRedOrRoot F).card ≤ (latAllRedOrRoot F').card + 2 := by
  intro A sPred R
  have hnew_notmem : (⟨α, ℓ, v⟩ : LatNode V) ∉ latAuxNodes F := by
    rw [mem_latAuxNodes_iff]; rintro ⟨_, h⟩; exact hnotmem h
  have hnodes : latAuxNodes F' = insert ⟨α, ℓ, v⟩ (latAuxNodes F) := by
    ext a
    rw [Finset.mem_insert, mem_latAuxNodes_iff, mem_latAuxNodes_iff, ← hforest]
    by_cases hav : a.vertex = v
    · rw [hav, hlab_v, Finset.mem_insert]
      constructor
      · rintro ⟨hv, heq | hmem⟩
        · left
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact LatNode.ext h2 h1 hav
        · right; exact ⟨hv, hmem⟩
      · rintro (rfl | ⟨hv, hmem⟩)
        · exact ⟨F.forest.mem_of_parent_some hpv, Or.inl rfl⟩
        · exact ⟨hv, Or.inr hmem⟩
    · rw [← hsame a.vertex hav]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact (hav rfl).elim
        · exact h
  have hblock_ne : ∀ y, y ≠ pv → latAuxBlock F y = latAuxBlock F' y := by
    intro y hy
    ext a
    rw [mem_latAuxBlock_iff, mem_latAuxBlock_iff, ← hforest]
    by_cases hav : a.vertex = v
    · rw [hav, hpv]
      have hne : some pv ≠ some y := fun h => hy (Option.some.inj h).symm
      simp [hne]
    · rw [hsame a.vertex hav]
  have hblock_pv : latAuxBlock F' pv = insert ⟨α, ℓ, v⟩ (latAuxBlock F pv) := by
    ext a
    rw [Finset.mem_insert, mem_latAuxBlock_iff, mem_latAuxBlock_iff, ← hforest]
    by_cases hav : a.vertex = v
    · rw [hav, hpv, hlab_v, Finset.mem_insert]
      constructor
      · rintro ⟨_, heq | hmem⟩
        · left
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact LatNode.ext h2 h1 hav
        · right; exact ⟨rfl, hmem⟩
      · rintro (rfl | ⟨_, hmem⟩)
        · exact ⟨rfl, Or.inl rfl⟩
        · exact ⟨rfl, Or.inr hmem⟩
    · rw [← hsame a.vertex hav]
      constructor
      · intro h; exact Or.inr h
      · rintro (rfl | h)
        · exact (hav rfl).elim
        · exact h
  have hBv : latAuxBlock F v = latAuxBlock F' v := hblock_ne v (F.forest.parent_ne_self hpv)
  have hss_pv_eq : ∀ a ∈ latAuxBlock F pv, sPred ≠ some a →
      finsetStrictSucc (latAuxBlock F pv) a = finsetStrictSucc (latAuxBlock F' pv) a := by
    intro a haB hne_sp
    have hne_self : a ≠ ⟨α, ℓ, v⟩ :=
      fun heq => hnew_notmem (heq ▸ mem_latAuxNodes_of_mem_latAuxBlock F haB)
    rcases lt_or_gt_of_ne hne_self with halt | hagt
    · cases hsp : finsetStrictPred (latAuxBlock F pv) ⟨α, ℓ, v⟩ with
      | none =>
        exfalso; exact not_le_of_gt halt ((finsetStrictPred_eq_none_iff.mp hsp) a haB)
      | some b =>
        have hb := finsetStrictPred_eq_some_iff.mp hsp
        have hab : a < b := lt_of_le_of_ne (hb.2.2 a haB halt) (fun heq => hne_sp (heq ▸ hsp))
        cases hs : finsetStrictSucc (latAuxBlock F pv) a with
        | none =>
          exfalso; exact not_le_of_gt hab ((finsetStrictSucc_eq_none_iff.mp hs) b hb.1)
        | some c =>
          have hc := finsetStrictSucc_eq_some_iff.mp hs
          have hc_lt : c < ⟨α, ℓ, v⟩ := lt_of_le_of_lt (hc.2.2 b hb.1 hab) hb.2.1
          symm
          refine finsetStrictSucc_eq_some_iff.mpr
            ⟨by rw [hblock_pv]; exact Finset.mem_insert_of_mem hc.1, hc.2.1, fun d hd had => ?_⟩
          rw [hblock_pv, Finset.mem_insert] at hd
          rcases hd with rfl | hdF
          · exact le_of_lt hc_lt
          · exact hc.2.2 d hdF had
    · have hmem_gt : ∀ x, a < x → (x ∈ latAuxBlock F pv ↔ x ∈ latAuxBlock F' pv) := by
        intro x hax
        rw [hblock_pv, Finset.mem_insert]
        exact ⟨fun h => Or.inr h,
          fun h => h.resolve_left (fun heq => by subst heq; exact lt_asymm hagt hax)⟩
      cases hs : finsetStrictSucc (latAuxBlock F pv) a with
      | none =>
        symm; rw [finsetStrictSucc_eq_none_iff]
        intro x hx; by_contra hlt
        have hax : a < x := lt_of_not_ge hlt
        exact not_le_of_gt hax ((finsetStrictSucc_eq_none_iff.mp hs) x ((hmem_gt x hax).mpr hx))
      | some c =>
        have hc := finsetStrictSucc_eq_some_iff.mp hs
        symm
        exact finsetStrictSucc_eq_some_iff.mpr
          ⟨(hmem_gt c hc.2.1).mp hc.1, hc.2.1,
            fun x hx hax => hc.2.2 x ((hmem_gt x hax).mpr hx) hax⟩
  have hunchanged : ∀ a ∈ latAuxNodes F, a ∉ A → sPred ≠ some a → latSigma F a = latSigma F' a := by
    intro a ha hnotA hne_sp
    have ha' : a ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_of_mem ha
    cases hpa : F.forest.parent a.vertex with
    | none =>
      rw [latSigma_of_parent_none F hpa, latSigma_of_parent_none F' (hforest ▸ hpa)]
    | some y =>
      have hpa' : F'.forest.parent a.vertex = some y := hforest ▸ hpa
      cases hpy : F.forest.parent y with
      | none =>
        have hpy' : F'.forest.parent y = none := hforest ▸ hpy
        rw [latSigma_of_parent_root F ha hpa hpy, latSigma_of_parent_root F' ha' hpa' hpy']
        by_cases hypv : y = pv
        · subst y
          have haB : a ∈ latAuxBlock F pv :=
            (mem_latAuxBlock_iff F).mpr ⟨hpa, ((mem_latAuxNodes_iff F).mp ha).2⟩
          exact hss_pv_eq a haB hne_sp
        · rw [hblock_ne y hypv]
      | some py =>
        have hpy' : F'.forest.parent y = some py := hforest ▸ hpy
        rw [latSigma_of_parent_nonroot F ha hpa hpy,
          latSigma_of_parent_nonroot F' ha' hpa' hpy']
        by_cases hyv : y = v
        · subst y
          have haB : a ∈ latAuxBlock F v :=
            (mem_latAuxBlock_iff F).mpr ⟨hpa, ((mem_latAuxNodes_iff F).mp ha).2⟩
          have hnot_cond : ¬(domThreshold (F.labels v) ℓ α < (a.arrival : WithBot ℤ) ∧
              a.arrival ≤ ℓ) := fun hc => hnotA (Finset.mem_filter.mpr ⟨haB, hc⟩)
          rw [hBv, hlab_v, (nextHopLabel_insert_iff).2 hnot_cond]
        · by_cases hypv : y = pv
          · subst y
            have haB : a ∈ latAuxBlock F pv :=
              (mem_latAuxBlock_iff F).mpr ⟨hpa, ((mem_latAuxNodes_iff F).mp ha).2⟩
            rw [hss_pv_eq a haB hne_sp, hsame pv hyv]
          · rw [hblock_ne y hypv, hsame y hyv]
  have hA_nonmax_red : ∀ a ∈ A, (∃ c ∈ A, a < c) →
      ∃ c, latSigma F' a = some c ∧ latEdgeWeight F' a c = 0 ∧
        finsetStrictSucc (latAuxBlock F v) a = some c := by
    intro a haA ⟨c₀, hc₀A, hac₀⟩
    have haB : a ∈ latAuxBlock F v := (Finset.mem_filter.mp haA).1
    have haF : a ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F haB
    have haF' : a ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_of_mem haF
    have hpa : F.forest.parent a.vertex = some v := ((mem_latAuxBlock_iff F).mp haB).1
    have hc₀B : c₀ ∈ latAuxBlock F v := (Finset.mem_filter.mp hc₀A).1
    have hc₀_le : c₀.arrival ≤ ℓ := (Finset.mem_filter.mp hc₀A).2.2
    cases hs : finsetStrictSucc (latAuxBlock F v) a with
    | none =>
      exfalso; exact not_le_of_gt hac₀ ((finsetStrictSucc_eq_none_iff.mp hs) c₀ hc₀B)
    | some c =>
      have hc := finsetStrictSucc_eq_some_iff.mp hs
      have hcc₀ : c ≤ c₀ := hc.2.2 c₀ hc₀B hac₀
      have hc_le : c.arrival ≤ ℓ := (LatNode.arrival_le_of_le hcc₀).trans hc₀_le
      have hnh' : nextHopLabel (F'.labels v) a.arrival = some (ℓ, α) := by
        rw [hlab_v]
        exact nextHopLabel_insert_iff.1.mpr (Finset.mem_filter.mp haA).2
      have hsig' : latSigma F' a = some c := by
        rw [latSigma_of_parent_nonroot F' haF' (hforest ▸ hpa) (hforest ▸ hpv), ← hBv, hs, hnh']
        simp [hc_le]
      have hpc : F.forest.parent c.vertex = some v := ((mem_latAuxBlock_iff F).mp hc.1).1
      refine ⟨c, hsig', ?_, rfl⟩
      rw [latEdgeWeight_eq]; simp [← hforest, hpa, hpc]
  have hR_props : ∀ a ∈ R, latIsHead F a ∧ ¬latIsHead F' a ∧
      ¬latRedOrRoot F a ∧ latRedOrRoot F' a := by
    intro a haR
    rcases Finset.mem_filter.mp haR with ⟨haA, hhas_succ, hdiff⟩
    have haB : a ∈ latAuxBlock F v := (Finset.mem_filter.mp haA).1
    have haF : a ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F haB
    have haF' : a ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_of_mem haF
    obtain ⟨c, hsig', hw0', hs⟩ := hA_nonmax_red a haA hhas_succ
    have hnot_head' : ¬latIsHead F' a := fun h => by have := h.2 c hsig'; omega
    have hred' : latRedOrRoot F' a :=
      ⟨haF', fun b hb => by rw [hsig', Option.some.injEq] at hb; subst hb; exact hw0'⟩
    have hpa : F.forest.parent a.vertex = some v := ((mem_latAuxBlock_iff F).mp haB).1
    have hblueF : ∃ b, latSigma F a = some b ∧ latEdgeWeight F a b = 1 := by
      cases hsigF : latSigma F a with
      | none =>
        exfalso
        rw [latSigma_of_parent_nonroot F haF hpa hpv, hs] at hsigF
        cases hnhF : nextHopLabel (F.labels v) a.arrival with
        | none => simp [hnhF] at hsigF
        | some p => rcases p with ⟨ℓ₁, α₁⟩; simp only [hnhF] at hsigF; split_ifs at hsigF
      | some b =>
        obtain ⟨v', hpa', _, hred | hblue⟩ := latSigma_eq_some_cases F hsigF
        · have hv' : v' = v := Option.some.inj (hpa'.symm.trans hpa)
          subst v'
          have hbc : b = c := Option.some.inj (hred.2.2.1.symm.trans hs)
          subst b
          exact (hdiff (hsigF.trans hsig'.symm)).elim
        · exact ⟨b, rfl, hblue.2.2.2.1⟩
    rcases hblueF with ⟨b, hsigF, hw1⟩
    refine ⟨⟨haF, fun b' hb' => by rw [hsigF, Option.some.injEq] at hb'; subst hb'; exact hw1⟩,
      hnot_head', fun h => by have := h.2 b hsigF; omega, hred'⟩
  have hsPred_no_new_head : ∀ b, sPred = some b → latIsHead F' b → latIsHead F b := by
    intro b hsp hhead'
    have hb := finsetStrictPred_eq_some_iff.mp hsp
    have hbF : b ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F hb.1
    have hbF' : b ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_of_mem hbF
    have hpb : F.forest.parent b.vertex = some pv := ((mem_latAuxBlock_iff F).mp hb.1).1
    refine ⟨hbF, fun c hc => ?_⟩
    obtain ⟨v', hpb', _, hred | hblue⟩ := latSigma_eq_some_cases F hc
    · exfalso
      have hv' : v' = pv := Option.some.inj (hpb'.symm.trans hpb)
      subst v'
      have hss' : finsetStrictSucc (latAuxBlock F' pv) b = some ⟨α, ℓ, v⟩ := by
        refine finsetStrictSucc_eq_some_iff.mpr
          ⟨by rw [hblock_pv]; exact Finset.mem_insert_self _ _, hb.2.1, fun d hd hbd => ?_⟩
        rw [hblock_pv, Finset.mem_insert] at hd
        rcases hd with rfl | hdF
        · exact le_rfl
        · by_contra hlt
          exact not_le_of_gt hbd (hb.2.2 d hdF (lt_of_not_ge hlt))
      have hlv_le_c : (⟨α, ℓ, v⟩ : LatNode V) ≤ c := by
        by_contra hlt
        exact not_le_of_gt hred.2.1 (hb.2.2 c hred.1 (lt_of_not_ge hlt))
      have hα_le_c : α ≤ c.arrival := LatNode.arrival_le_of_le hlv_le_c
      have hsig' : latSigma F' b = some ⟨α, ℓ, v⟩ := by
        cases hppv : F.forest.parent pv with
        | none =>
          rw [latSigma_of_parent_root F' hbF' (hforest ▸ hpb) (hforest ▸ hppv), hss']
        | some ppv =>
          rw [latSigma_of_parent_nonroot F' hbF' (hforest ▸ hpb) (hforest ▸ hppv), hss']
          have hlab_pv : F'.labels pv = F.labels pv :=
            (hsame pv (F.forest.parent_ne_self hpv).symm).symm
          rw [hlab_pv]
          cases hnh : nextHopLabel (F.labels pv) b.arrival with
          | none => rfl
          | some p =>
            rcases p with ⟨ℓ₁, α₁⟩
            have hc_le : c.arrival ≤ ℓ₁ := hred.2.2.2.2 (by simp [hppv]) ℓ₁ α₁ hnh
            have hα_le : α ≤ ℓ₁ := hα_le_c.trans hc_le
            simp [hα_le]
      have hw0 : latEdgeWeight F' b ⟨α, ℓ, v⟩ = 0 := by
        rw [latEdgeWeight_eq]; simp [← hforest, hpb, hpv]
      have hw1 := hhead'.2 ⟨α, ℓ, v⟩ hsig'
      omega
    · exact hblue.2.2.2.1
  have hcount : ∀ (X Y B : Finset (LatNode V)),
      (∀ x ∈ R, x ∈ X ∧ x ∉ Y) → (∀ y ∈ Y, y ∉ X → y ∈ B) → B.card ≤ 2 →
      R.card + Y.card ≤ X.card + 2 := by
    intro X Y B hRsub hYsub hB2
    have hdisj : Disjoint R Y := Finset.disjoint_left.mpr fun x hxR hxY => (hRsub x hxR).2 hxY
    have hsub : R ∪ Y ⊆ X ∪ B := by
      intro z hz
      rw [Finset.mem_union] at hz ⊢
      rcases hz with hzR | hzY
      · exact Or.inl (hRsub z hzR).1
      · by_cases hzX : z ∈ X
        · exact Or.inl hzX
        · exact Or.inr (hYsub z hzY hzX)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at h1
    have h2 := Finset.card_union_le X B
    omega
  let maxA : Finset (LatNode V) := WithBot.recBotCoe ∅ (fun m => {m}) A.max
  have hmaxA_card : maxA.card ≤ 1 := by
    dsimp only [maxA]; cases A.max <;> simp
  have hmem_maxA : ∀ a ∈ A, (¬∃ c ∈ A, a < c) → a ∈ maxA := by
    intro a haA hnomax
    obtain ⟨m, hm⟩ := Finset.max_of_nonempty ⟨a, haA⟩
    have ham : a = m := by
      have hle : a ≤ m := Finset.le_max_of_eq haA hm
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact (hnomax ⟨m, Finset.mem_of_max hm, hlt⟩).elim
      · exact heq
    subst ham; dsimp only [maxA]; rw [hm]; simp
  have hhead_bound : R.card + (latAllHeads F').card ≤ (latAllHeads F).card + 2 := by
    refine hcount (latAllHeads F) (latAllHeads F') (insert ⟨α, ℓ, v⟩ maxA) ?_ ?_ ?_
    · intro a haR
      have haF : a ∈ latAuxNodes F :=
        mem_latAuxNodes_of_mem_latAuxBlock F
          (Finset.mem_filter.mp (Finset.mem_filter.mp haR).1).1
      have hp := hR_props a haR
      exact ⟨Finset.mem_filter.mpr ⟨haF, hp.1⟩, fun h => hp.2.1 (Finset.mem_filter.mp h).2⟩
    · intro y hy' hy
      have hy_nodes' : y ∈ latAuxNodes F' := (Finset.mem_filter.mp hy').1
      have hy_head' : latIsHead F' y := (Finset.mem_filter.mp hy').2
      rw [hnodes, Finset.mem_insert] at hy_nodes'
      rcases hy_nodes' with rfl | hyF
      · exact Finset.mem_insert_self _ _
      · have hnot_headF : ¬latIsHead F y := fun h => hy (Finset.mem_filter.mpr ⟨hyF, h⟩)
        by_cases hyA : y ∈ A
        · refine Finset.mem_insert_of_mem (hmem_maxA y hyA ?_)
          rintro ⟨c, hcA, hyc⟩
          obtain ⟨c', hsig', hw0', _⟩ := hA_nonmax_red y hyA ⟨c, hcA, hyc⟩
          have := hy_head'.2 c' hsig'; omega
        · by_cases hsp : sPred = some y
          · exact (hnot_headF (hsPred_no_new_head y hsp hy_head')).elim
          · exfalso
            have hsame_sig := hunchanged y hyF hyA hsp
            apply hnot_headF
            refine ⟨hyF, fun b hb => ?_⟩
            have hw' := hy_head'.2 b (hsame_sig.symm.trans hb)
            rw [latEdgeWeight_eq] at hw' ⊢; rwa [hforest]
    · exact (Finset.card_insert_le _ _).trans (by omega)
  let sPredSet : Finset (LatNode V) := sPred.toFinset
  have hsPredSet_card : sPredSet.card ≤ 1 := by
    dsimp only [sPredSet]; cases sPred <;> simp
  have hred_bound : R.card + (latAllRedOrRoot F).card ≤ (latAllRedOrRoot F').card + 2 := by
    refine hcount (latAllRedOrRoot F') (latAllRedOrRoot F) (maxA ∪ sPredSet) ?_ ?_ ?_
    · intro a haR
      have haF : a ∈ latAuxNodes F :=
        mem_latAuxNodes_of_mem_latAuxBlock F
          (Finset.mem_filter.mp (Finset.mem_filter.mp haR).1).1
      have haF' : a ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_of_mem haF
      have hp := hR_props a haR
      exact ⟨Finset.mem_filter.mpr ⟨haF', hp.2.2.2⟩, fun h => hp.2.2.1 (Finset.mem_filter.mp h).2⟩
    · intro y hy hy'
      have hyF : y ∈ latAuxNodes F := (Finset.mem_filter.mp hy).1
      have hy_red : latRedOrRoot F y := (Finset.mem_filter.mp hy).2
      have hyF' : y ∈ latAuxNodes F' := hnodes ▸ Finset.mem_insert_of_mem hyF
      have hnot_red' : ¬latRedOrRoot F' y := fun h => hy' (Finset.mem_filter.mpr ⟨hyF', h⟩)
      by_cases hyA : y ∈ A
      · refine Finset.mem_union_left _ (hmem_maxA y hyA ?_)
        rintro ⟨c, hcA, hyc⟩
        obtain ⟨c', hsig', hw0', _⟩ := hA_nonmax_red y hyA ⟨c, hcA, hyc⟩
        exact hnot_red' ⟨hyF',
          fun b hb => by rw [hsig', Option.some.injEq] at hb; subst hb; exact hw0'⟩
      · by_cases hsp : sPred = some y
        · exact Finset.mem_union_right _ (by dsimp only [sPredSet]; simp [hsp])
        · exfalso
          have hsame_sig := hunchanged y hyF hyA hsp
          apply hnot_red'
          refine ⟨hyF', fun b hb => ?_⟩
          have hw := hy_red.2 b (hsame_sig.trans hb)
          rw [latEdgeWeight_eq] at hw ⊢; rwa [← hforest]
    · exact (Finset.card_union_le _ _).trans (by omega)
  exact ⟨hnodes, hunchanged, hR_props, hhead_bound, hred_bound⟩

/-- **Label-deletion update & head-discovery characterization (`main.tex:570-586`)**:
Deleting `(ℓ, α)` from `e_v` (`p(v) = some pv`) in `F` to obtain `F'` satisfies: every newly-blue
node `a ∈ R` in `A \ {max A}` has `nextHopLabel (F'.labels v) a.arrival ≠ nextHopLabel
(F'.labels v) c.arrival` (matching `main.tex:575-579`), and
`R.card + (latAllRedOrRoot F').card ≤ (latAllRedOrRoot F).card + 2`. -/
theorem lat_delLabel_affected (F F' : LatencyTemporalForest V) {v pv : V} {ℓ α : ℤ}
    (hforest : F.forest = F'.forest) (hpv : F.forest.parent v = some pv)
    (hmem : (ℓ, α) ∈ F.labels v) (hlab_v : F'.labels v = (F.labels v).erase (ℓ, α))
    (hsame : ∀ x, x ≠ v → F.labels x = F'.labels x) :
    let A := latAffectedBlock F' v ℓ α
    let sPred := finsetStrictPred (latAuxBlock F' pv) ⟨α, ℓ, v⟩
    let R := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F' a ≠ latSigma F a)
    latAuxNodes F' = (latAuxNodes F).erase ⟨α, ℓ, v⟩ ∧
    (∀ a ∈ latAuxNodes F', a ∉ A → sPred ≠ some a → latSigma F' a = latSigma F a) ∧
    (∀ a ∈ A, ∀ c, finsetStrictSucc (latAuxBlock F' v) a = some c → c ∈ A →
      (a ∈ R ↔ nextHopLabel (F'.labels v) a.arrival ≠ nextHopLabel (F'.labels v) c.arrival)) ∧
    R.card + (latAllRedOrRoot F').card ≤ (latAllRedOrRoot F).card + 2 := by
  intro A sPred R
  have hnotmem' : (ℓ, α) ∉ F'.labels v := by rw [hlab_v]; exact Finset.notMem_erase _ _
  have hlab_back : F.labels v = insert (ℓ, α) (F'.labels v) := by
    rw [hlab_v, Finset.insert_erase hmem]
  have hpv' : F'.forest.parent v = some pv := hforest ▸ hpv
  have hadd := lat_addLabel_affected F' F hforest.symm hpv' hnotmem' hlab_back
    (fun x hx => (hsame x hx).symm)
  have hnew_notmem : (⟨α, ℓ, v⟩ : LatNode V) ∉ latAuxNodes F' := by
    rw [mem_latAuxNodes_iff]; rintro ⟨_, h⟩; exact hnotmem' h
  refine ⟨by rw [hadd.1, Finset.erase_insert hnew_notmem], hadd.2.1, ?_, hadd.2.2.2.2⟩
  intro a haA c hs hcA
  have hc := finsetStrictSucc_eq_some_iff.mp hs
  have haB' : a ∈ latAuxBlock F' v := (Finset.mem_filter.mp haA).1
  have haF' : a ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' haB'
  have hpa' : F'.forest.parent a.vertex = some v := ((mem_latAuxBlock_iff F').mp haB').1
  have hc_le : c.arrival ≤ ℓ := (Finset.mem_filter.mp hcA).2.2
  have hsigF : latSigma F a = some c := by
    have hblock_eq : latAuxBlock F v = latAuxBlock F' v := by
      ext x; rw [mem_latAuxBlock_iff, mem_latAuxBlock_iff, hforest]
      by_cases hxv : x.vertex = v
      · rw [hxv, hpv']
        have hne : pv ≠ v := (F'.forest.parent_ne_self hpv').symm
        simp [hne]
      · rw [hsame x.vertex hxv]
    have hnhF : nextHopLabel (F.labels v) a.arrival = some (ℓ, α) := by
      rw [hlab_back]; exact nextHopLabel_insert_iff.1.mpr (Finset.mem_filter.mp haA).2
    have haF : a ∈ latAuxNodes F := hadd.1 ▸ Finset.mem_insert_of_mem haF'
    rw [latSigma_of_parent_nonroot F haF (hforest ▸ hpa') hpv, hblock_eq, hs, hnhF]
    simp [hc_le]
  have hsigF'_eq : latSigma F' a =
      match nextHopLabel (F'.labels v) a.arrival with
      | none => some c
      | some (ℓ', α') => if c.arrival ≤ ℓ' then some c else some ⟨α', ℓ', v⟩ := by
    rw [latSigma_of_parent_nonroot F' haF' hpa' hpv', hs]
    cases nextHopLabel (F'.labels v) a.arrival <;> rfl
  have hmemR_iff : a ∈ R ↔ latSigma F' a ≠ some c := by
    dsimp only [R]
    rw [Finset.mem_filter, hsigF]
    exact ⟨fun h => h.2.2, fun h => ⟨haA, ⟨c, hcA, hc.2.1⟩, h⟩⟩
  rw [hmemR_iff, hsigF'_eq]
  have harr : a.arrival ≤ c.arrival := LatNode.arrival_le_of_lt hc.2.1
  cases hnh : nextHopLabel (F'.labels v) a.arrival with
  | none =>
    have hnhc : nextHopLabel (F'.labels v) c.arrival = none := by
      rw [nextHopLabel_eq_none_iff] at hnh ⊢
      intro p hp; have := hnh p hp; omega
    simp [hnhc]
  | some p =>
    rcases p with ⟨ℓ', α'⟩
    have hiff := nextHopLabel_eq_iff_le_dep harr hnh
    by_cases hle : c.arrival ≤ ℓ'
    · simp only [hle, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_not]
      exact (hiff.mpr hle).symm
    · have hne_node : (⟨α', ℓ', v⟩ : LatNode V) ≠ c := by
        intro heq
        have hcv : c.vertex = v := (congrArg LatNode.vertex heq).symm
        have hpc : F'.forest.parent c.vertex = some v := ((mem_latAuxBlock_iff F').mp hc.1).1
        rw [hcv] at hpc
        exact F'.forest.parent_ne_self hpc rfl
      simp only [hle, ↓reduceIte, ne_eq, Option.some.injEq, hne_node, not_false_eq_true, true_iff]
      intro heq
      exact hle (hiff.mp heq.symm)

/-- Linking root `u` to vertex `v` (`rootOf u ≠ rootOf v`) with singleton latency label
`{(ℓ, α)}` preserves all auxiliary nodes/edges outside `A ∪ sPred` and satisfies the same
head-accounting inequality `R.card + (latAllHeads F').card ≤ (latAllHeads F).card + 2`. -/
theorem lat_link_affected (F F' : LatencyTemporalForest V) {u v : V} {ℓ α : ℤ}
    (hu : u ∈ F.forest.verts) (hv : v ∈ F.forest.verts)
    (hroot : F.forest.parent u = none) (hdiff : F.forest.rootOf u ≠ F.forest.rootOf v)
    (hforest : F'.forest = F.forest.link u v hu hv hroot hdiff)
    (hlab_u : F'.labels u = {(ℓ, α)}) (hlab_ne : ∀ x, x ≠ u → F'.labels x = F.labels x) :
    let A := latAffectedBlock F u ℓ α
    let sPred := finsetStrictPred (latAuxBlock F v) ⟨α, ℓ, u⟩
    let R := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F a ≠ latSigma F' a)
    latAuxNodes F' = insert ⟨α, ℓ, u⟩ (latAuxNodes F) ∧
    (∀ a ∈ latAuxNodes F, a ∉ A → sPred ≠ some a → latSigma F a = latSigma F' a) ∧
    R.card + (latAllHeads F').card ≤ (latAllHeads F).card + 2 ∧
    R.card + (latAllRedOrRoot F).card ≤ (latAllRedOrRoot F').card + 2 := by
  intro A sPred R
  let Fmid : LatencyTemporalForest V :=
    { forest := F'.forest
      labels := F.labels
      labels_empty_of_root := fun x hx => by
        have hx0 : F.forest.parent x = none := by
          rw [hforest, F.forest.parent_link] at hx
          split_ifs at hx with hxu
          exact hx
        exact F.labels_empty_of_root x hx0
      labels_valid := F.labels_valid }
  have hlab_u0 : F.labels u = ∅ := F.labels_empty_of_root u hroot
  have hpu' : F'.forest.parent u = some v := by rw [hforest, F.forest.parent_link]; simp
  have hmid_nodes : latAuxNodes Fmid = latAuxNodes F := by
    ext a; rw [mem_latAuxNodes_iff, mem_latAuxNodes_iff]; simp [Fmid, hforest]
  have hmid_block : ∀ y, latAuxBlock Fmid y = latAuxBlock F y := by
    intro y; ext a; rw [mem_latAuxBlock_iff, mem_latAuxBlock_iff]
    by_cases hau : a.vertex = u
    · rw [hau, hlab_u0]; simp [Fmid]
    · simp [Fmid, hforest, hau]
  have hmid_sigma : ∀ a ∈ latAuxNodes F, latSigma F a = latSigma Fmid a := by
    intro a ha
    have ha_mid : a ∈ latAuxNodes Fmid := hmid_nodes ▸ ha
    have hau : a.vertex ≠ u := by
      intro heq; have hmem := (mem_latAuxNodes_iff F).mp ha
      rw [heq, hlab_u0] at hmem; exact Finset.notMem_empty _ hmem.2
    have hpa : Fmid.forest.parent a.vertex = F.forest.parent a.vertex := by
      simp [Fmid, hforest, hau]
    cases hp : F.forest.parent a.vertex with
    | none =>
      rw [latSigma_of_parent_none F hp, latSigma_of_parent_none Fmid (hpa.trans hp)]
    | some y =>
      have hp_mid : Fmid.forest.parent a.vertex = some y := hpa.trans hp
      by_cases hyu : y = u
      · subst y
        rw [latSigma_of_parent_root F ha hp hroot,
          latSigma_of_parent_nonroot Fmid ha_mid hp_mid hpu', hmid_block u]
        have hnh0 : nextHopLabel (Fmid.labels u) a.arrival = none := by
          simp [Fmid, hlab_u0, nextHopLabel_eq_none_iff]
        rw [hnh0]
        cases finsetStrictSucc (latAuxBlock F u) a <;> rfl
      · have hpy : Fmid.forest.parent y = F.forest.parent y := by simp [Fmid, hforest, hyu]
        cases hpy_val : F.forest.parent y with
        | none =>
          rw [latSigma_of_parent_root F ha hp hpy_val,
            latSigma_of_parent_root Fmid ha_mid hp_mid (hpy.trans hpy_val), hmid_block y]
        | some py =>
          rw [latSigma_of_parent_nonroot F ha hp hpy_val,
            latSigma_of_parent_nonroot Fmid ha_mid hp_mid (hpy.trans hpy_val), hmid_block y]
  have hmid_wt : ∀ a b, a ∈ latAuxNodes F → b ∈ latAuxNodes F →
      latEdgeWeight Fmid a b = latEdgeWeight F a b := by
    intro a b ha hb
    have hau : a.vertex ≠ u := fun h => by
      have hm := (mem_latAuxNodes_iff F).mp ha
      rw [h, hlab_u0] at hm; exact Finset.notMem_empty _ hm.2
    have hbu : b.vertex ≠ u := fun h => by
      have hm := (mem_latAuxNodes_iff F).mp hb
      rw [h, hlab_u0] at hm; exact Finset.notMem_empty _ hm.2
    rw [latEdgeWeight_eq, latEdgeWeight_eq]; simp [Fmid, hforest, hau, hbu]
  have hmid_heads : latAllHeads Fmid = latAllHeads F := by
    ext a; simp only [latAllHeads, Finset.mem_filter, hmid_nodes]
    refine and_congr_right fun ha => ?_
    simp only [latIsHead, hmid_nodes, ha, true_and]
    constructor
    · intro h b hb
      rw [← hmid_wt a b ha (latSigma_mem F hb)]
      exact h b ((hmid_sigma a ha).symm.trans hb)
    · intro h b hb
      have hbF : latSigma F a = some b := (hmid_sigma a ha).trans hb
      rw [hmid_wt a b ha (latSigma_mem F hbF)]
      exact h b hbF
  have hmid_red : latAllRedOrRoot Fmid = latAllRedOrRoot F := by
    ext a; simp only [latAllRedOrRoot, Finset.mem_filter, hmid_nodes]
    refine and_congr_right fun ha => ?_
    simp only [latRedOrRoot, hmid_nodes, ha, true_and]
    constructor
    · intro h b hb
      rw [← hmid_wt a b ha (latSigma_mem F hb)]
      exact h b ((hmid_sigma a ha).symm.trans hb)
    · intro h b hb
      have hbF : latSigma F a = some b := (hmid_sigma a ha).trans hb
      rw [hmid_wt a b ha (latSigma_mem F hbF)]
      exact h b hbF
  have hadd := lat_addLabel_affected Fmid F' rfl hpu'
    (by change (ℓ, α) ∉ F.labels u; rw [hlab_u0]; simp)
    (by change F'.labels u = insert (ℓ, α) (F.labels u); rw [hlab_u, hlab_u0]; simp)
    (fun x hx => (hlab_ne x hx).symm)
  have hA_eq : latAffectedBlock Fmid u ℓ α = A := by
    unfold latAffectedBlock; rw [hmid_block u]; rfl
  have hsp_eq : finsetStrictPred (latAuxBlock Fmid v) ⟨α, ℓ, u⟩ = sPred := by
    rw [hmid_block v]
  have hR_eq : (latAffectedBlock Fmid u ℓ α).filter
      (fun a => (∃ c ∈ latAffectedBlock Fmid u ℓ α, a < c) ∧
        latSigma Fmid a ≠ latSigma F' a) = R := by
    rw [hA_eq]
    ext a; simp only [R, Finset.mem_filter]
    refine and_congr_right fun haA => ?_
    have haF : a ∈ latAuxNodes F :=
      mem_latAuxNodes_of_mem_latAuxBlock F (Finset.mem_filter.mp haA).1
    rw [hmid_sigma a haF]
  refine ⟨by rw [← hmid_nodes]; exact hadd.1, fun a ha hnotA hne => ?_, ?_, ?_⟩
  · rw [hmid_sigma a ha]
    exact hadd.2.1 a (hmid_nodes ▸ ha) (by rwa [hA_eq]) (by rwa [hsp_eq])
  · rw [← hR_eq, ← hmid_heads]; exact hadd.2.2.2.1
  · rw [← hR_eq, ← hmid_red]; exact hadd.2.2.2.2

/-- Cutting an edge `e_u = (u, v)` with singleton latency label `{(ℓ, α)}` is the exact dual of
`lat_link_affected`, satisfying
`R.card + (latAllRedOrRoot F').card ≤ (latAllRedOrRoot F).card + 2`. -/
theorem lat_cut_affected (F F' : LatencyTemporalForest V) {u v : V} {ℓ α : ℤ}
    (hp : F.forest.parent u = some v) (hlab_u : F.labels u = {(ℓ, α)})
    (hforest : F'.forest = F.forest.cut u)
    (hlab_u' : F'.labels u = ∅) (hlab_ne : ∀ x, x ≠ u → F'.labels x = F.labels x) :
    let A := latAffectedBlock F' u ℓ α
    let sPred := finsetStrictPred (latAuxBlock F' v) ⟨α, ℓ, u⟩
    let R := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F' a ≠ latSigma F a)
    latAuxNodes F' = (latAuxNodes F).erase ⟨α, ℓ, u⟩ ∧
    (∀ a ∈ latAuxNodes F', a ∉ A → sPred ≠ some a → latSigma F' a = latSigma F a) ∧
    R.card + (latAllRedOrRoot F').card ≤ (latAllRedOrRoot F).card + 2 := by
  intro A sPred R
  have hu : u ∈ F'.forest.verts := by
    rw [hforest, F.forest.verts_cut]; exact F.forest.mem_of_parent_some hp
  have hv : v ∈ F'.forest.verts := by
    rw [hforest, F.forest.verts_cut]; exact F.forest.parent_mem hp
  have hroot' : F'.forest.parent u = none := by rw [hforest, F.forest.parent_cut]; simp
  have hdiff' : F'.forest.rootOf u ≠ F'.forest.rootOf v := by
    rw [F'.forest.rootOf_of_parent_none hroot']
    intro heq
    have hanc : F'.forest.IsAncestor u v := heq ▸ F'.forest.isAncestor_rootOf v
    have hancF : ∀ x, F'.forest.IsAncestor u x → F.forest.IsAncestor u x := by
      intro x hx
      induction x using F'.forest.acyclic.induction with
      | h y ih =>
        by_cases hyu : y = u
        · subst y; exact F.forest.isAncestor_refl u
        · obtain ⟨p, hpy', hup'⟩ := F'.forest.parent_some_of_isProperAncestor
            (F'.forest.isProperAncestor_iff.mpr ⟨hx, Ne.symm hyu⟩)
          have hpy : F.forest.parent y = some p := by
            rw [hforest, F.forest.parent_cut] at hpy'; simpa [hyu] using hpy'
          exact F.forest.isAncestor_trans (ih p hpy' hup') (F.forest.isAncestor_of_parent_some hpy)
    have h1 := F.forest.depth_le_of_isAncestor (hancF v hanc)
    have h2 := F.forest.depth_lt_of_parent_some hp
    omega
  have hlink_back : F.forest = F'.forest.link u v hu hv hroot' hdiff' := by
    ext x
    · rw [F'.forest.verts_link, hforest, F.forest.verts_cut]
    · rw [F'.forest.parent_link, hforest, F.forest.parent_cut]
      by_cases hxu : x = u <;> simp [hxu, hp]
  have hres := lat_link_affected F' F hu hv hroot' hdiff' hlink_back hlab_u
    (fun x hx => (hlab_ne x hx).symm)
  have hnot_mem : (⟨α, ℓ, u⟩ : LatNode V) ∉ latAuxNodes F' := by
    rw [mem_latAuxNodes_iff, hlab_u']; simp
  exact ⟨by rw [hres.1, Finset.erase_insert hnot_mem], hres.2.1, hres.2.2.2⟩

/-! ### Harmonic Potential Inequalities (`main.tex:564-568, 585`) -/

/-- Dyadic lower bound matching `CslibFrontier`'s `harmonic_le_log_add_one`:
`(Nat.log 2 n + 1 : ℚ) ≤ 2 * harmonic n` for every `n ≥ 1`. -/
theorem log_add_one_le_two_mul_harmonic {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.log 2 n + 1 : ℕ) : ℚ) ≤ 2 * harmonic n := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · have hn1 : n = 1 := by omega
    subst hn1
    have h1 : (1 : ℚ) ≤ harmonic 1 := one_le_harmonic (by decide)
    simp only [Nat.log_one_right, zero_add, Nat.cast_one]
    linarith
  · set half := n / 2
    have hhalf_ge : 1 ≤ half := by omega
    have hhalf_lt : half < n := Nat.div_lt_self (by omega) (by decide)
    have hlog : Nat.log 2 n = Nat.log 2 half + 1 := Nat.log_of_one_lt_of_le (by decide) hn2
    have hsub : ((n : ℚ) - half) / n ≤ harmonic n - harmonic half :=
      sub_div_le_harmonic_sub hhalf_lt.le
    have hge_half : (1 : ℚ) / 2 ≤ ((n : ℚ) - half) / n := by
      have hn_pos : (0 : ℚ) < n := by positivity
      rw [div_le_div_iff₀ (by positivity) hn_pos]
      have h2half : (2 * half : ℕ) ≤ n := by omega
      have h2half_q : (2 : ℚ) * (half : ℚ) ≤ (n : ℚ) := by exact_mod_cast h2half
      linarith
    have ih := log_add_one_le_two_mul_harmonic hhalf_ge
    rw [hlog]
    push_cast at ih ⊢
    linarith
termination_by n

/-- Zero-loss `ℚ → ℕ` floor transfer for physicist potential inequalities:
if `(a : ℚ) + y ≤ (b : ℚ) + x` with `0 ≤ y`, then `a + ⌊y⌋₊ ≤ b + ⌊x⌋₊`. -/
theorem nat_floor_amortized_of_rat {a b : ℕ} {x y : ℚ} (hy : 0 ≤ y)
    (h : (a : ℚ) + y ≤ (b : ℚ) + x) : a + ⌊y⌋₊ ≤ b + ⌊x⌋₊ := by
  have h1 : (⌊y⌋₊ : ℚ) ≤ y := Nat.floor_le hy
  have h2 : x < (⌊x⌋₊ : ℚ) + 1 := Nat.lt_floor_add_one x
  have hlt : ((a + ⌊y⌋₊ : ℕ) : ℚ) < ((b + ⌊x⌋₊ + 1 : ℕ) : ℚ) := by
    push_cast; linarith
  have hnat : a + ⌊y⌋₊ < b + ⌊x⌋₊ + 1 := Nat.cast_lt.mp hlt
  omega

/-- Floored harmonic potential `⌊c · H_M · count⌋₊` (`main.tex:564, 585`). -/
def harmonicPotential (c M count : ℕ) : ℕ :=
  ⌊(c : ℚ) * harmonic M * (count : ℚ)⌋₊

/-- Incremental potential `Φ_inc(c, F) = ⌊c · H_M · |heads(F)|⌋₊` (`main.tex:564`). -/
def incPotential (c : ℕ) (F : LatencyTemporalForest V) : ℕ :=
  harmonicPotential c F.totalLabels (latAllHeads F).card

/-- Decremental potential `Φ_dec(c, F) = ⌊c · H_M · |redOrRoot(F)|⌋₊` (`main.tex:585`). -/
def decPotential (c : ℕ) (F : LatencyTemporalForest V) : ℕ :=
  harmonicPotential c F.totalLabels (latAllRedOrRoot F).card

theorem incPotential_eq (c : ℕ) (F : LatencyTemporalForest V) :
    incPotential c F = harmonicPotential c F.totalLabels (latAllHeads F).card := by
  rfl

theorem decPotential_eq (c : ℕ) (F : LatencyTemporalForest V) :
    decPotential c F = harmonicPotential c F.totalLabels (latAllRedOrRoot F).card := by
  rfl

theorem harmonicPotential_zero (c count : ℕ) : harmonicPotential c 0 count = 0 := by
  unfold harmonicPotential; simp

theorem harmonicPotential_le_mul_log (c M count : ℕ) (hc : count ≤ M) :
    harmonicPotential c M count ≤ c * M * (Nat.log 2 (M + 1) + 1) := by
  unfold harmonicPotential
  have hH : harmonic M ≤ (Nat.log 2 (M + 1) : ℚ) + 1 :=
    (harmonic_le_log_add_one M).trans
      (by have : Nat.log 2 M ≤ Nat.log 2 (M + 1) := Nat.log_mono_right (Nat.le_succ M)
          exact_mod_cast Nat.add_le_add_right this 1)
  have hq : (c : ℚ) * harmonic M * (count : ℚ) ≤
      ((c * M * (Nat.log 2 (M + 1) + 1) : ℕ) : ℚ) := by
    push_cast
    have h1 : (c : ℚ) * harmonic M * (count : ℚ) ≤ (c : ℚ) * harmonic M * (M : ℚ) := by
      have hch : 0 ≤ (c : ℚ) * harmonic M := mul_nonneg (by positivity) (harmonic_nonneg M)
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hc) hch
    have h2 : (c : ℚ) * harmonic M * (M : ℚ) ≤
        (c : ℚ) * ((Nat.log 2 (M + 1) : ℚ) + 1) * (M : ℚ) := by
      have hc0 : (0 : ℚ) ≤ (c : ℚ) := by positivity
      have hM0 : (0 : ℚ) ≤ (M : ℚ) := by positivity
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH hc0) hM0
    linarith
  exact Nat.floor_le_of_le hq

theorem incPotential_le_mul_log (c : ℕ) (F : LatencyTemporalForest V) :
    incPotential c F ≤ c * F.totalLabels * (Nat.log 2 (F.totalLabels + 1) + 1) :=
  harmonicPotential_le_mul_log c F.totalLabels (latAllHeads F).card (latAllHeads_card_le F)

theorem decPotential_le_mul_log (c : ℕ) (F : LatencyTemporalForest V) :
    decPotential c F ≤ c * F.totalLabels * (Nat.log 2 (F.totalLabels + 1) + 1) :=
  harmonicPotential_le_mul_log c F.totalLabels (latAllRedOrRoot F).card (latAllRedOrRoot_card_le F)

/-- **Incremental harmonic potential step inequality (`main.tex:563-568`)**:
with coin factor `c = 4 * K`, rewiring `r` heads at cost `K * (Nat.log 2 (M + 2) + 1)` each
when `M → M + 1`, `h ≤ M`, and `r + h' ≤ h + 2` satisfies the exact `ℕ` physicist inequality
with amortized charge `4 * K + 8 * K * (Nat.log 2 (M + 1) + 1)`. -/
theorem harmonicPotential_inc_step {K M h h' r : ℕ} (hh : h ≤ M) (hr : r + h' ≤ h + 2) :
    r * (K * (Nat.log 2 (M + 2) + 1)) + harmonicPotential (4 * K) (M + 1) h' ≤
      (4 * K + 8 * K * (Nat.log 2 (M + 1) + 1)) + harmonicPotential (4 * K) M h := by
  unfold harmonicPotential
  have hlog_step : Nat.log 2 (M + 2) ≤ Nat.log 2 (M + 1) + 1 := by
    have h2 : M + 2 ≤ 2 * (M + 1) := by omega
    calc Nat.log 2 (M + 2) ≤ Nat.log 2 (2 * (M + 1)) := Nat.log_mono_right h2
      _ = Nat.log 2 (M + 1) + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
  have hlog_H : ((Nat.log 2 (M + 2) + 1 : ℕ) : ℚ) ≤ 4 * harmonic (M + 1) := by
    have h1 := log_add_one_le_two_mul_harmonic (n := M + 1) (by omega)
    have h2 : (Nat.log 2 (M + 2) + 1 : ℕ) ≤ 2 * (Nat.log 2 (M + 1) + 1) := by omega
    have h2q : ((Nat.log 2 (M + 2) + 1 : ℕ) : ℚ) ≤ 2 * ((Nat.log 2 (M + 1) + 1 : ℕ) : ℚ) := by
      exact_mod_cast h2
    linarith
  have hH_succ : harmonic (M + 1) = harmonic M + ((M : ℚ) + 1)⁻¹ := by
    rw [harmonic_succ]; push_cast; rfl
  have hH_le : harmonic (M + 1) ≤ (Nat.log 2 (M + 1) : ℚ) + 1 := harmonic_le_log_add_one (M + 1)
  have hH_nn : 0 ≤ harmonic (M + 1) := harmonic_nonneg (M + 1)
  have hfrac : (h : ℚ) * ((M : ℚ) + 1)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact_mod_cast (by omega : h ≤ M + 1)
  have hy_nn : 0 ≤ ((4 * K : ℕ) : ℚ) * harmonic (M + 1) * (h' : ℚ) :=
    mul_nonneg (mul_nonneg (by positivity) hH_nn) (by positivity)
  refine nat_floor_amortized_of_rat hy_nn ?_
  have hrq : (r : ℚ) + (h' : ℚ) ≤ (h : ℚ) + 2 := by exact_mod_cast hr
  have hKnn : (0 : ℚ) ≤ (K : ℚ) := by positivity
  have hcost : ((r * (K * (Nat.log 2 (M + 2) + 1)) : ℕ) : ℚ) ≤
      (4 * K : ℚ) * harmonic (M + 1) * (r : ℚ) := by
    push_cast
    have hstep1 : (K : ℚ) * ((Nat.log 2 (M + 2) : ℚ) + 1) ≤
        (K : ℚ) * (4 * harmonic (M + 1)) := by
      have : ((Nat.log 2 (M + 2) : ℚ) + 1) ≤ 4 * harmonic (M + 1) := by simpa using hlog_H
      exact mul_le_mul_of_nonneg_left this hKnn
    have hstep2 : (r : ℚ) * ((K : ℚ) * ((Nat.log 2 (M + 2) : ℚ) + 1)) ≤
        (r : ℚ) * ((K : ℚ) * (4 * harmonic (M + 1))) :=
      mul_le_mul_of_nonneg_left hstep1 (by positivity)
    linarith
  have hmain : (4 * K : ℚ) * harmonic (M + 1) * (r : ℚ) +
      (4 * K : ℚ) * harmonic (M + 1) * (h' : ℚ) ≤
      (4 * K : ℚ) * harmonic (M + 1) * ((h : ℚ) + 2) := by
    have hcoeff : (0 : ℚ) ≤ (4 * K : ℚ) * harmonic (M + 1) := by positivity
    nlinarith
  have hexpand : (4 * K : ℚ) * harmonic (M + 1) * ((h : ℚ) + 2) =
      (4 * K : ℚ) * harmonic M * (h : ℚ) +
      (4 * K : ℚ) * ((h : ℚ) * ((M : ℚ) + 1)⁻¹) +
      (8 * K : ℚ) * harmonic (M + 1) := by
    rw [hH_succ]; ring
  have h4 : (4 * K : ℚ) * ((h : ℚ) * ((M : ℚ) + 1)⁻¹) ≤ 4 * (K : ℚ) := by nlinarith
  have h8 : (8 * K : ℚ) * harmonic (M + 1) ≤ 8 * (K : ℚ) * ((Nat.log 2 (M + 1) : ℚ) + 1) := by
    nlinarith
  push_cast at hcost hmain hexpand h4 h8 ⊢
  linarith

/-- **Decremental harmonic potential step inequality (`main.tex:584-586`)**:
with coin factor `c = 4 * K`, discovering `r` heads at cost `K * (Nat.log 2 (M' + 2) + 1)` each
when `M' + 1 = M` and `r + s' ≤ s + 2` satisfies the exact `ℕ` physicist inequality with amortized
charge `8 * K * (Nat.log 2 (M' + 1) + 1)`. -/
theorem harmonicPotential_dec_step {K M' s s' r : ℕ} (hr : r + s' ≤ s + 2) :
    r * (K * (Nat.log 2 (M' + 2) + 1)) + harmonicPotential (4 * K) M' s' ≤
      (8 * K * (Nat.log 2 (M' + 1) + 1)) + harmonicPotential (4 * K) (M' + 1) s := by
  unfold harmonicPotential
  have hlog_step : Nat.log 2 (M' + 2) ≤ Nat.log 2 (M' + 1) + 1 := by
    have h2 : M' + 2 ≤ 2 * (M' + 1) := by omega
    calc Nat.log 2 (M' + 2) ≤ Nat.log 2 (2 * (M' + 1)) := Nat.log_mono_right h2
      _ = Nat.log 2 (M' + 1) + 1 := by
        rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
  have hlog_H : ((Nat.log 2 (M' + 2) + 1 : ℕ) : ℚ) ≤ 4 * harmonic (M' + 1) := by
    have h1 := log_add_one_le_two_mul_harmonic (n := M' + 1) (by omega)
    have h2 : (Nat.log 2 (M' + 2) + 1 : ℕ) ≤ 2 * (Nat.log 2 (M' + 1) + 1) := by omega
    have h2q : ((Nat.log 2 (M' + 2) + 1 : ℕ) : ℚ) ≤ 2 * ((Nat.log 2 (M' + 1) + 1 : ℕ) : ℚ) := by
      exact_mod_cast h2
    linarith
  have hmono : harmonic M' ≤ harmonic (M' + 1) := harmonic_mono (Nat.le_succ M')
  have hH_le : harmonic (M' + 1) ≤ (Nat.log 2 (M' + 1) : ℚ) + 1 := harmonic_le_log_add_one (M' + 1)
  have hH_nn : 0 ≤ harmonic (M' + 1) := harmonic_nonneg (M' + 1)
  have hy_nn : 0 ≤ ((4 * K : ℕ) : ℚ) * harmonic M' * (s' : ℚ) :=
    mul_nonneg (mul_nonneg (by positivity) (harmonic_nonneg M')) (by positivity)
  refine nat_floor_amortized_of_rat hy_nn ?_
  have hrq : (r : ℚ) + (s' : ℚ) ≤ (s : ℚ) + 2 := by exact_mod_cast hr
  have hKnn : (0 : ℚ) ≤ (K : ℚ) := by positivity
  have hcost : ((r * (K * (Nat.log 2 (M' + 2) + 1)) : ℕ) : ℚ) ≤
      (4 * K : ℚ) * harmonic (M' + 1) * (r : ℚ) := by
    push_cast
    have hstep1 : (K : ℚ) * ((Nat.log 2 (M' + 2) : ℚ) + 1) ≤
        (K : ℚ) * (4 * harmonic (M' + 1)) := by
      have : ((Nat.log 2 (M' + 2) : ℚ) + 1) ≤ 4 * harmonic (M' + 1) := by simpa using hlog_H
      exact mul_le_mul_of_nonneg_left this hKnn
    have hstep2 : (r : ℚ) * ((K : ℚ) * ((Nat.log 2 (M' + 2) : ℚ) + 1)) ≤
        (r : ℚ) * ((K : ℚ) * (4 * harmonic (M' + 1))) :=
      mul_le_mul_of_nonneg_left hstep1 (by positivity)
    linarith
  have hpot_mono : (4 * K : ℚ) * harmonic M' * (s' : ℚ) ≤
      (4 * K : ℚ) * harmonic (M' + 1) * (s' : ℚ) := by
    have hKs : (0 : ℚ) ≤ (4 * K : ℚ) * (s' : ℚ) := by positivity
    nlinarith
  have hmain : (4 * K : ℚ) * harmonic (M' + 1) * (r : ℚ) +
      (4 * K : ℚ) * harmonic (M' + 1) * (s' : ℚ) ≤
      (4 * K : ℚ) * harmonic (M' + 1) * ((s : ℚ) + 2) := by
    have hcoeff : (0 : ℚ) ≤ (4 * K : ℚ) * harmonic (M' + 1) := by positivity
    nlinarith
  have h8 : (8 * K : ℚ) * harmonic (M' + 1) ≤
      8 * (K : ℚ) * ((Nat.log 2 (M' + 1) : ℚ) + 1) := by nlinarith
  push_cast at hcost hpot_mono hmain h8 ⊢
  linarith

/-- **Star-graph witness (`main.tex:504` vs `main.tex:585`)**:
On the `(m + 1)`-vertex star (`m ≥ 1`) with 1 label `(0, 0)` per leaf edge, we have `L = 1`,
`M = m`, `|ℬ_0| = m`, every auxiliary node is red-edged or a root (`|redOrRoot| = m`), and the
initial decremental harmonic potential `decPotential c F` is `Θ(c · M log M)`, matching
`main.tex:585`'s `O(M log M)` construction coin cost rather than `main.tex:504`'s `O(M log L)`. -/
theorem star_decremental_potential_theta_M_log_M (m c : ℕ) (hm : 1 ≤ m) :
    ∃ F : LatencyTemporalForest (Fin (m + 1)),
      F.forest.verts.card = m + 1 ∧
      F.totalLabels = m ∧
      F.maxEdgeLabels = 1 ∧
      (latAuxBlock F 0).card = m ∧
      (latAllRedOrRoot F).card = m ∧
      c * m * (Nat.log 2 m + 1) ≤ 2 * (decPotential c F + 1) := by
  let rf : RootedForest (Fin (m + 1)) :=
    { verts := Finset.univ
      parent := fun i => if i = 0 then none else some 0
      parent_of_notMem := fun i hi => (hi (Finset.mem_univ i)).elim
      parent_mem := fun _ => Finset.mem_univ _
      acyclic := by
        let rank : Fin (m + 1) → ℕ := fun i => if i = 0 then 0 else 1
        refine InvImage.wf rank Nat.lt_wfRel.wf |>.mono ?_
        intro p v h
        by_cases hv : v = 0
        · simp [hv] at h
        · simp only [hv, ↓reduceIte, Option.some.injEq] at h
          subst h; change rank 0 < rank v; simp [rank, hv] }
  let F : LatencyTemporalForest (Fin (m + 1)) :=
    { forest := rf
      labels := fun i => if i = 0 then ∅ else {(0, 0)}
      labels_empty_of_root := fun i hi => by
        by_cases h0 : i = 0
        · simp [h0]
        · simp [rf, h0] at hi
      labels_valid := fun i p hp => by
        by_cases h0 : i = 0
        · simp [h0] at hp
        · simp only [h0, ↓reduceIte, Finset.mem_singleton] at hp
          subst hp; exact le_rfl }
  have hM : F.totalLabels = m := by
    rw [F.totalLabels_eq]
    have hsum : (Finset.univ : Finset (Fin (m + 1))).sum (fun i => (F.labels i).card) =
        ((Finset.univ : Finset (Fin (m + 1))).erase 0).sum (fun _ => 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (m + 1)))]
      simp only [F, ↓reduceIte, Finset.card_empty, zero_add]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp hi).1
      simp [hi0]
    rw [hsum, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hL : F.maxEdgeLabels = 1 := by
    rw [F.maxEdgeLabels_eq]
    refine le_antisymm ?_ ?_
    · refine Finset.sup_le fun i _ => ?_
      by_cases h0 : i = 0 <;> simp [F, h0]
    · have h1 : (⟨1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
        intro h; have hv := congrArg Fin.val h; simp at hv
      calc 1 = (F.labels ⟨1, by omega⟩).card := by simp [F, h1]
        _ ≤ Finset.univ.sup (fun i => (F.labels i).card) :=
          Finset.le_sup (f := fun i => (F.labels i).card) (Finset.mem_univ _)
  have hB0 : latAuxBlock F 0 = latAuxNodes F := by
    ext a
    rw [mem_latAuxBlock_iff, mem_latAuxNodes_iff]
    constructor
    · rintro ⟨_, hℓ⟩; exact ⟨Finset.mem_univ _, hℓ⟩
    · rintro ⟨_, hℓ⟩
      have ha0 : a.vertex ≠ 0 := fun h => by simp [F, h] at hℓ
      exact ⟨by simp [F, rf, ha0], hℓ⟩
  have hred_all : latAllRedOrRoot F = latAuxNodes F := by
    ext a
    simp only [latAllRedOrRoot, Finset.mem_filter, and_iff_left_iff_imp]
    intro ha
    refine ⟨ha, fun b hb => ?_⟩
    obtain ⟨v, hpa, _, hred | hblue⟩ := latSigma_eq_some_cases F hb
    · exact hred.2.2.2.1
    · exfalso
      have ha0 : a.vertex ≠ 0 := fun h => by
        have hmem := (mem_latAuxNodes_iff F).mp ha; simp [F, h] at hmem
      have hv0 : v = 0 := by
        simp only [F, rf, ha0, ↓reduceIte, Option.some.injEq] at hpa; exact hpa.symm
      subst hv0
      exact hblue.2.1 (by simp [F, rf])
  refine ⟨F, by simp [F, rf], hM, hL, by rw [hB0, latAuxNodes_card, hM],
    by rw [hred_all, latAuxNodes_card, hM], ?_⟩
  unfold decPotential harmonicPotential
  rw [hM, hred_all, latAuxNodes_card, hM]
  have hH := log_add_one_le_two_mul_harmonic hm
  have hlt := Nat.lt_floor_add_one ((c : ℚ) * harmonic m * (m : ℚ))
  have hq : ((c * m * (Nat.log 2 m + 1) : ℕ) : ℚ) ≤
      ((2 * (⌊(c : ℚ) * harmonic m * (m : ℚ)⌋₊ + 1) : ℕ) : ℚ) := by
    push_cast at hH ⊢
    have hcm : (0 : ℚ) ≤ (c : ℚ) * (m : ℚ) := by positivity
    nlinarith
  exact Nat.cast_le.mp hq

/-! ### Uniform Latencies Specialization (`cor:uniform_latencies`, `main.tex:599-607`) -/

/-- A temporal forest has uniform latency `δ ≥ 0` if every label `(ℓ, α)` satisfies `α = ℓ + δ`
(`main.tex:600`). -/
def IsUniformLatency (F : LatencyTemporalForest V) (δ : ℤ) : Prop :=
  0 ≤ δ ∧ ∀ v p, p ∈ F.labels v → p.2 = p.1 + δ

theorem isUniformLatency_iff (F : LatencyTemporalForest V) (δ : ℤ) :
    IsUniformLatency F δ ↔ 0 ≤ δ ∧ ∀ v p, p ∈ F.labels v → p.2 = p.1 + δ :=
  Iff.rfl

/-- Under uniform latency `δ`, adding `(ℓ, ℓ + δ)` on edge `e_v` changes `latSigma` on NO non-max
element of `A` (`R = ∅`), so at most 3 nodes change parent (`⟨ℓ + δ, ℓ, v⟩`, `max A`, `sPred`)
(`main.tex:600-602`). -/
theorem lat_uniform_addLabel_R_empty (F F' : LatencyTemporalForest V) {v pv : V} {ℓ δ : ℤ}
    (huni : IsUniformLatency F δ) (hforest : F.forest = F'.forest)
    (hpv : F.forest.parent v = some pv) (hnotmem : (ℓ, ℓ + δ) ∉ F.labels v)
    (hlab_v : F'.labels v = insert (ℓ, ℓ + δ) (F.labels v))
    (hsame : ∀ x, x ≠ v → F.labels x = F'.labels x) :
    let A := latAffectedBlock F v ℓ (ℓ + δ)
    A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F a ≠ latSigma F' a) = ∅ := by
  intro A
  rw [Finset.filter_eq_empty_iff]
  intro a haA ⟨⟨c₀, hc₀A, hac₀⟩, hdiff⟩
  have hadd := lat_addLabel_affected F F' hforest hpv hnotmem hlab_v hsame
  have haR : a ∈ A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F a ≠ latSigma F' a) :=
    Finset.mem_filter.mpr ⟨haA, ⟨c₀, hc₀A, hac₀⟩, hdiff⟩
  have hheadF : latIsHead F a := (hadd.2.2.1 a haR).1
  have haB : a ∈ latAuxBlock F v := (Finset.mem_filter.mp haA).1
  have haF : a ∈ latAuxNodes F := mem_latAuxNodes_of_mem_latAuxBlock F haB
  have hpa : F.forest.parent a.vertex = some v := ((mem_latAuxBlock_iff F).mp haB).1
  have hc₀B : c₀ ∈ latAuxBlock F v := (Finset.mem_filter.mp hc₀A).1
  have hc₀_le : c₀.arrival ≤ ℓ := (Finset.mem_filter.mp hc₀A).2.2
  cases hs : finsetStrictSucc (latAuxBlock F v) a with
  | none =>
    exact not_le_of_gt hac₀ ((finsetStrictSucc_eq_none_iff.mp hs) c₀ hc₀B)
  | some c =>
    have hc := finsetStrictSucc_eq_some_iff.mp hs
    have hc_le : c.arrival ≤ ℓ := (LatNode.arrival_le_of_le (hc.2.2 c₀ hc₀B hac₀)).trans hc₀_le
    have hsigF : latSigma F a = some c := by
      rw [latSigma_of_parent_nonroot F haF hpa hpv, hs]
      cases hnh : nextHopLabel (F.labels v) a.arrival with
      | none => rfl
      | some p =>
        rcases p with ⟨ℓ₁, α₁⟩
        have hp_mem := (nextHopLabel_eq_some_iff.mp hnh).1
        have hp_ge := (nextHopLabel_eq_some_iff.mp hnh).2.1
        have hα₁ : α₁ = ℓ₁ + δ := huni.2 v (ℓ₁, α₁) hp_mem
        have hdom : domThreshold (F.labels v) ℓ (ℓ + δ) < (a.arrival : WithBot ℤ) :=
          (Finset.mem_filter.mp haA).2.1
        have hℓ_le : ℓ ≤ ℓ₁ := by
          by_contra hlt
          have hℓ₁_lt : ℓ₁ < ℓ := lt_of_not_ge hlt
          have := (domThreshold_lt_iff.mp hdom) (ℓ₁, α₁) hp_mem (Or.inl (by omega))
          omega
        have hc_le' : c.arrival ≤ ℓ₁ := hc_le.trans hℓ_le
        simp [hc_le']
    have hpc : F.forest.parent c.vertex = some v := ((mem_latAuxBlock_iff F).mp hc.1).1
    have hw0 : latEdgeWeight F a c = 0 := by rw [latEdgeWeight_eq]; simp [hpa, hpc]
    have hw1 := hheadF.2 c hsigF
    omega

/-- Dual uniform-latency corollary for label deletion: at most 2 surviving nodes (`max A` and
`sPred`) change parent when deleting `(ℓ, ℓ + δ)` under uniform latency `δ` (`main.tex:600-602`). -/
theorem lat_uniform_delLabel_R_empty (F F' : LatencyTemporalForest V) {v pv : V} {ℓ δ : ℤ}
    (huni : IsUniformLatency F δ) (hforest : F.forest = F'.forest)
    (hpv : F.forest.parent v = some pv) (hmem : (ℓ, ℓ + δ) ∈ F.labels v)
    (hlab_v : F'.labels v = (F.labels v).erase (ℓ, ℓ + δ))
    (hsame : ∀ x, x ≠ v → F.labels x = F'.labels x) :
    let A := latAffectedBlock F' v ℓ (ℓ + δ)
    A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F' a ≠ latSigma F a) = ∅ := by
  have huni' : IsUniformLatency F' δ := by
    refine ⟨huni.1, fun x p hp => ?_⟩
    by_cases hxv : x = v
    · subst x; rw [hlab_v, Finset.mem_erase] at hp; exact huni.2 v p hp.2
    · rw [← hsame x hxv] at hp; exact huni.2 x p hp
  have hnotmem' : (ℓ, ℓ + δ) ∉ F'.labels v := by rw [hlab_v]; exact Finset.notMem_erase _ _
  have hlab_back : F.labels v = insert (ℓ, ℓ + δ) (F'.labels v) := by
    rw [hlab_v, Finset.insert_erase hmem]
  exact lat_uniform_addLabel_R_empty F' F huni' hforest.symm (hforest ▸ hpv) hnotmem' hlab_back
    (fun x hx => (hsame x hx).symm)

end LatencyAuxUpdates

end Papers.arxiv_2409_18750
