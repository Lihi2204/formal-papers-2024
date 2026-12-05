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

public import Papers.arxiv_2409_18750.LatencyDynamicIncUpdates
import Mathlib.Tactic.Ring

/-!
# Single-Copy Decremental Latency Forest Updates (`delLabel`, `cut`) (Section 4)

This module implements and verifies the single-copy decremental latency auxiliary-forest update
procedures (`delLabel` and `cut`, `main.tex:570-586`), including the right-spine cursor maximum
(`latDictMaxDep`), right-to-left newly-blue head discovery (`latDiscoverHeads`), the `O(log M)`
singleton-edge cut (`latCopyCut`), and the uniform-latency `R = ∅` worst-case specialization
(`cor:uniform_latencies`).

## Main definitions

* `latCopyCutList`: cut a list of non-root red-edged nodes from `auxF`.
* `latDictMaxDep`, `latDiscoverHeads`: right-to-left discovery of newly blue-edged heads `R`
  in `O((|R| + 1) log M)` time (`main.tex:575-579`).
* `latCopyRemoveNode`: single-copy 3-phase label deletion for `delLabel`.
* `latCopyCut`: single-copy `O(log M)` edge cut (`R = ∅`).

## Main results

* `latCopyDelLabel_spec`: `O((|R| + 1) log M)` `CostHoare` spec for `delLabel`.
* `latCopyCut_spec`: worst-case `O(log M)` `CostHoare` spec for `cut`.
* `latCopyDelLabel_uniform_spec`: worst-case `O(log M)` `delLabel` under `IsUniformLatency`.
-/

public section

namespace Papers.arxiv_2409_18750

open Cslib.DataStructure Cslib.DataStructure.AVLTree

section LatencyDecUpdates

variable {V : Type} [LinearOrder V]

/-! ### Batch Cut, Right-Spine Max, and Right-to-Left Head Discovery (`main.tex:575-579`) -/

/-- Cut a list of non-root nodes from `auxF` (used for red-edged nodes `R` in `delLabel`). -/
noncomputable def latCopyCutList : List (LatNode V) → (latCopyLowerSpec V).Client Unit
  | [] => pure ()
  | a :: xs => do
    lcAux (.cut a)
    latCopyCutList xs

/-- Right-spine cursor descent loop on `depTrees u`, returning the lexicographically largest pair
`(ℓ, α) ∈ D_u` (`O(log L)`). -/
noncomputable def latDictMaxDepLoop :
    ℕ → Option (ℤ × ℤ) → (latCopyLowerSpec V).Client (Option (ℤ × ℤ))
  | 0, best => pure best
  | fuel + 1, best => do
    let kOpt ← lcDictD .cursorKey
    match kOpt with
    | none => pure best
    | some q => do
      lcDictD (.cursorStep true)
      latDictMaxDepLoop fuel (some q)

/-- Compute the maximum-departure label in `D_u` via right-spine cursor descent (`O(log L)`). -/
noncomputable def latDictMaxDep (u : V) : (latCopyLowerSpec V).Client (Option (ℤ × ℤ)) := do
  let h ← lcDictD (.height u)
  lcDictD (.cursorReset u)
  latDictMaxDepLoop h none

private theorem latDictMaxDepLoop_spec (e₀ : (latCopyLowerSpec V).State) :
    ∀ (fuel : ℕ) (best : Option (ℤ ×ₗ ℤ)) (cur : AVLTree (ℤ ×ₗ ℤ)),
      StateTransitionSpec.CostHoare (latCopyCharge V)
        (fun e => e.1 = e₀.1 ∧ e.2.2 = e₀.2.2 ∧
          e.2.1.depTrees = e₀.2.1.depTrees ∧ e.2.1.arrTrees = e₀.2.1.arrTrees ∧
          e.2.1.keys = e₀.2.1.keys ∧ e.2.1.cursor = cur)
        (latDictMaxDepLoop fuel (best.map ofLex))
        (fun r e' =>
          r = (avlCursorDescent (fun _ => true) fuel cur best).map ofLex ∧
          e'.1 = e₀.1 ∧ e'.2.2 = e₀.2.2 ∧
          e'.2.1.depTrees = e₀.2.1.depTrees ∧ e'.2.1.arrTrees = e₀.2.1.arrTrees ∧
          e'.2.1.keys = e₀.2.1.keys)
        (fun _ => 2 * fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    intro best cur
    exact StateTransitionSpec.CostHoare.pure _ fun e ⟨h1, h2, h3, h4, h5, _⟩ =>
      ⟨rfl, h1, h2, h3, h4, h5⟩
  | succ f ih =>
    intro best cur
    unfold latDictMaxDepLoop
    have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V)
        (fun e => e.1 = e₀.1 ∧ e.2.2 = e₀.2.2 ∧
          e.2.1.depTrees = e₀.2.1.depTrees ∧ e.2.1.arrTrees = e₀.2.1.arrTrees ∧
          e.2.1.keys = e₀.2.1.keys ∧ e.2.1.cursor = cur)
        (lcDictD .cursorKey)
        (fun r e => r = (avlCursorKey cur).map ofLex ∧
          e.1 = e₀.1 ∧ e.2.2 = e₀.2.2 ∧
          e.2.1.depTrees = e₀.2.1.depTrees ∧ e.2.1.arrTrees = e₀.2.1.arrTrees ∧
          e.2.1.keys = e₀.2.1.keys ∧ e.2.1.cursor = cur)
        (fun _ => 1) :=
      lcDictD_costHoare _ _ _ _ fun e ⟨h1, h2, h3, h4, h5, hc⟩ =>
        ⟨⟨by rw [latDictStep_cursorKey, hc], h1, h2, h3, h4, h5, hc⟩, le_rfl⟩
    refine costHoare_bind_val hs1 (next := fun _ => 2 * f + 1) ?_ (fun _ _ _ _ => by omega)
    cases cur with
    | nil =>
      simp only [avlCursorKey_nil, Option.map_none, avlCursorDescent_nil]
      exact (StateTransitionSpec.CostHoare.pure _ fun e ⟨h1, h2, h3, h4, h5, _⟩ =>
        ⟨rfl, h1, h2, h3, h4, h5⟩).consequence (fun _ h => h) (fun _ _ h => h)
        (fun _ _ => Nat.zero_le _)
    | node a h l r =>
      simp only [avlCursorKey_node, Option.map_some, avlCursorDescent_node, ↓reduceIte]
      have hs2 : StateTransitionSpec.CostHoare (latCopyCharge V)
          (fun e => e.1 = e₀.1 ∧ e.2.2 = e₀.2.2 ∧
            e.2.1.depTrees = e₀.2.1.depTrees ∧ e.2.1.arrTrees = e₀.2.1.arrTrees ∧
            e.2.1.keys = e₀.2.1.keys ∧ e.2.1.cursor = .node a h l r)
          (lcDictD (.cursorStep true))
          (fun _ e => e.1 = e₀.1 ∧ e.2.2 = e₀.2.2 ∧
            e.2.1.depTrees = e₀.2.1.depTrees ∧ e.2.1.arrTrees = e₀.2.1.arrTrees ∧
            e.2.1.keys = e₀.2.1.keys ∧ e.2.1.cursor = r)
          (fun _ => 1) :=
        lcDictD_costHoare _ _ _ _ fun e ⟨h1, h2, h3, h4, h5, hc⟩ =>
          ⟨⟨h1, h2, h3, h4, h5, by
            rw [latDictStep_cursorStep, LatencyDictFamilyState.stepCursor_cursor, hc]
            rfl⟩, le_rfl⟩
      exact costHoare_seq hs2 (ih (some a) r) (fun _ _ _ _ => by omega)

private theorem latDictMaxDep_spec (F : LatencyTemporalForest V) (u : V)
    (P : (latCopyLowerSpec V).State → Prop)
    (hP_cur : ∀ e₁ e₂ : (latCopyLowerSpec V).State, P e₁ →
      e₂.1 = e₁.1 → e₂.2.2 = e₁.2.2 → e₂.2.1.depTrees = e₁.2.1.depTrees →
      e₂.2.1.arrTrees = e₁.2.1.arrTrees → e₂.2.1.keys = e₁.2.1.keys → P e₂)
    (hD_P : ∀ e, P e → e.2.1.setAt u = F.labels u) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      P
      (latDictMaxDep u)
      (fun r e' =>
        (match r with | none => (⊥ : WithBot ℤ) | some q => (q.1 : WithBot ℤ)) =
          ((F.labels u).image Prod.fst).max ∧ P e')
      (fun _ => 6 * logBound F.totalLabels) := by
  unfold latDictMaxDep
  refine costHoare_of_pointwise fun e₀ hP₀ => ?_
  have h1M := one_le_logBound F.totalLabels
  let hVal := (e₀.2.1.depTrees u).cachedHeight
  have hh_le : hVal ≤ 2 * logBound F.totalLabels := by
    have h1 := (e₀.2.1.depValid u).cachedHeight_le_two_mul_log
    have h2 : (e₀.2.1.depTrees u).elements.card ≤ F.totalLabels := by
      rw [e₀.2.1.dep_card_eq_setAt_card u, hD_P e₀ hP₀]; exact card_latLabels_le F u
    have h3 : Nat.log 2 ((e₀.2.1.depTrees u).elements.card + 1) ≤ logBound F.totalLabels := by
      rw [logBound_eq]
      exact (Nat.log_mono_right (Nat.add_le_add_right h2 1)).trans (Nat.le_succ _)
    omega
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcDictD (.height u)) (fun r e => r = hVal ∧ e = e₀) (fun _ => 1) :=
    lcDictD_costHoare _ _ _ _ fun e he => by subst e; exact ⟨⟨rfl, rfl⟩, le_rfl⟩
  have hs2 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcDictD (.cursorReset u))
      (fun _ e => e.1 = e₀.1 ∧ e.2.2 = e₀.2.2 ∧
        e.2.1.depTrees = e₀.2.1.depTrees ∧ e.2.1.arrTrees = e₀.2.1.arrTrees ∧
        e.2.1.keys = e₀.2.1.keys ∧ e.2.1.cursor = e₀.2.1.depTrees u)
      (fun _ => 1) :=
    lcDictD_costHoare _ _ _ _ fun e he => by
      subst e; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, le_rfl⟩
  have hmax_eq :
      (match (avlCursorDescent (fun _ => true) hVal (e₀.2.1.depTrees u) none).map ofLex with
        | none => (⊥ : WithBot ℤ) | some q => (q.1 : WithBot ℤ)) =
      ((F.labels u).image Prod.fst).max := by
    rw [avlCursorDescent_eq_or _ hVal (e₀.2.1.depTrees u) none
        (e₀.2.1.depValid u).heightConsistent le_rfl,
      Option.or_none, avlMaxPrefix_eq_max _ (fun _ _ _ _ => rfl) (e₀.2.1.depValid u).ordered]
    have hdom : (e₀.2.1.depTrees u).elements.image ofLex = F.labels u := hD_P e₀ hP₀
    have hfilt : (e₀.2.1.depTrees u).elements.filter (fun _ => true = true) =
        (e₀.2.1.depTrees u).elements := by ext x; simp
    rw [hfilt]
    cases hm : (e₀.2.1.depTrees u).elements.max with
    | bot =>
      rw [Finset.max_eq_bot] at hm
      have h0 : F.labels u = ∅ := by rw [← hdom, hm]; simp
      rw [h0]; rfl
    | coe m =>
      have hm_in := Finset.mem_of_max hm
      change ((ofLex m).1 : WithBot ℤ) = _
      symm
      refine le_antisymm ?_ (Finset.le_max (Finset.mem_image.mpr
        ⟨ofLex m, hdom ▸ Finset.mem_image.mpr ⟨m, hm_in, rfl⟩, rfl⟩))
      rw [Finset.max_le_iff]
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨q, hq, rfl⟩
      rw [← hdom] at hq
      rcases Finset.mem_image.mp hq with ⟨x, hx, rfl⟩
      have hxm : x ≤ m := Finset.le_max_of_eq hx hm
      rcases Prod.Lex.le_iff.mp hxm with h | ⟨h, _⟩ <;>
        exact WithBot.coe_le_coe.mpr (by omega)
  refine costHoare_bind_val hs1 (next := fun _ => 2 * hVal + 1) ?_ (fun _ _ _ _ => by omega)
  refine costHoare_seq hs2 (next := fun _ => 2 * hVal) ?_ (fun _ _ _ _ => by omega)
  exact (latDictMaxDepLoop_spec e₀ hVal none (e₀.2.1.depTrees u)).consequence
    (fun _ h => h)
    (fun r e' ⟨hr, h1, h2, h3, h4, h5⟩ =>
      ⟨by rw [hr]; exact hmax_eq, hP_cur e₀ e' hP₀ h1 h2 h3 h4 h5⟩)
    (fun _ _ => le_rfl)

/-- Unified threshold lemma for decremental head discovery (`main.tex:575-579`):
for `S' = F'.labels u` and any `cur_t : ℤ`, letting `nh := nextHopLabel S' cur_t` and
`thresh` be the max departure (when `nh = none`) or `domThreshold S' ℓz αz` (when `nh = some`),
every `t ≤ cur_t` satisfies `nextHopLabel S' t = nh ↔ thresh < t`, and `thresh < cur_t`. -/
private theorem nextHopLabel_eq_iff_threshold_lt (S' : Finset (ℤ × ℤ)) (cur_t : ℤ) :
    let nh := nextHopLabel S' cur_t
    let thresh : WithBot ℤ :=
      match nh with
      | none => (S'.image Prod.fst).max
      | some (ℓz, αz) => domThreshold S' ℓz αz
    thresh < (cur_t : WithBot ℤ) ∧
    ∀ t : ℤ, t ≤ cur_t → (nextHopLabel S' t = nh ↔ thresh < (t : WithBot ℤ)) := by
  intro nh thresh
  dsimp only [thresh, nh]
  cases hnh : nextHopLabel S' cur_t with
  | none =>
    have hlt_all : ∀ q ∈ S', q.1 < cur_t := nextHopLabel_eq_none_iff.mp hnh
    have hmax_lt : ∀ z : ℤ, (S'.image Prod.fst).max < (z : WithBot ℤ) ↔ ∀ q ∈ S', q.1 < z := by
      intro z
      cases hm : (S'.image Prod.fst).max with
      | bot =>
        rw [Finset.max_eq_bot, Finset.image_eq_empty] at hm
        subst hm; simp
      | coe m =>
        rw [WithBot.coe_lt_coe]
        obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_max hm)
        constructor
        · intro hlt q hq
          have hle : q.1 ≤ q₀.1 := Finset.le_max_of_eq (Finset.mem_image.mpr ⟨q, hq, rfl⟩) hm
          omega
        · intro hall; exact hall q₀ hq₀
    refine ⟨(hmax_lt cur_t).mpr hlt_all, fun t _ => ?_⟩
    rw [nextHopLabel_eq_none_iff, hmax_lt t]
  | some p =>
    rcases p with ⟨ℓz, αz⟩
    obtain ⟨hpS, hcur_le, hmin, hmax⟩ := nextHopLabel_eq_some_iff.mp hnh
    have hdom_cur : domThreshold S' ℓz αz < (cur_t : WithBot ℤ) := by
      rw [domThreshold_lt_iff]
      intro q hq hdom
      by_contra hnot
      have hqt : cur_t ≤ q.1 := not_lt.mp hnot
      rcases hdom with hlt | ⟨heq, hlt⟩
      · have := hmin q hq hqt; omega
      · have := hmax q hq hqt heq; omega
    refine ⟨hdom_cur, fun t ht_le => ?_⟩
    rw [nextHopLabel_eq_some_iff, domThreshold_lt_iff]
    constructor
    · rintro ⟨_, _, hmin_t, hmax_t⟩ q hq hdom
      by_contra hnot
      have hqt : t ≤ q.1 := not_lt.mp hnot
      rcases hdom with hlt | ⟨heq, hlt⟩
      · have := hmin_t q hq hqt; omega
      · have := hmax_t q hq hqt heq; omega
    · intro hdom
      refine ⟨hpS, ht_le.trans hcur_le, fun q hq hqt => ?_, fun q hq hqt hqa => ?_⟩
      · by_contra hlt; exact not_lt_of_ge hqt (hdom q hq (Or.inl (lt_of_not_ge hlt)))
      · by_contra hlt; exact not_lt_of_ge hqt (hdom q hq (Or.inr ⟨hqa, lt_of_not_ge hlt⟩))

/-- Compute the next decremental discovery threshold from `nh = nextHopLabel (F'.labels u) cur`. -/
private noncomputable def latNextThresh (u : V) :
    Option (ℤ × ℤ) → (latCopyLowerSpec V).Client (WithBot ℤ)
  | none =>
    (latDictMaxDep u).bind fun qOpt =>
      pure (match qOpt with | none => (⊥ : WithBot ℤ) | some q => (q.1 : WithBot ℤ))
  | some (ℓz, αz) => lcDictD (.domThresholdQuery u ℓz αz)

/-- Fuel-bounded right-to-left head discovery loop for `delLabel` (`main.tex:575-579`). -/
noncomputable def latDiscoverHeadsLoop (u : V) (ℓm : WithBot ℤ) :
    ℕ → LatNode V → (latCopyLowerSpec V).Client (List (LatNode V))
  | 0, _ => pure []
  | fuel + 1, cur =>
    (lcDictD (.nextHopQuery u (ofInt cur.arrival))).bind fun nh =>
    (latNextThresh u nh).bind fun thresh =>
    match thresh with
    | ⊥ => pure []
    | (d : ℤ) =>
      (lcDictB (.maxPrefix u (fun x => decide (x.arrival ≤ d)))).bind fun aNextOpt =>
      match aNextOpt with
      | none => pure []
      | some aNext =>
        if ℓm < (aNext.arrival : WithBot ℤ) then
          (latDiscoverHeadsLoop u ℓm fuel aNext).bind fun rest => pure (aNext :: rest)
        else pure []

/-- Discover all newly blue-edged heads `R ⊆ A \ {aMax}` in `delLabel` (`main.tex:575-579`)
using executable fuel `2 ^ height(ℬ_u)`. -/
noncomputable def latDiscoverHeads (u : V) (ℓm : WithBot ℤ) (aMax : LatNode V) :
    (latCopyLowerSpec V).Client (List (LatNode V)) := do
  let h ← lcDictB (.height u)
  latDiscoverHeadsLoop u ℓm (2 ^ h) aMax

private theorem latDiscoverHeadsLoop_spec (F F' : LatencyTemporalForest V) {u v : V} {ℓ α : ℤ}
    (hfor : F.forest = F'.forest) (hpu : F.forest.parent u = some v)
    (hmem : (ℓ, α) ∈ F.labels u) (hlab_u' : F'.labels u = (F.labels u).erase (ℓ, α))
    (hsame : ∀ x, x ≠ u → F.labels x = F'.labels x)
    (P : (latCopyLowerSpec V).State → Prop)
    (hP_cur : ∀ e₁ e₂ : (latCopyLowerSpec V).State, P e₁ →
      e₂.1 = e₁.1 → e₂.2.2 = e₁.2.2 → e₂.2.1.depTrees = e₁.2.1.depTrees →
      e₂.2.1.arrTrees = e₁.2.1.arrTrees → e₂.2.1.keys = e₁.2.1.keys → P e₂)
    (hD_P : ∀ e, P e → e.2.1.setAt u = F'.labels u)
    (hB_P : ∀ e, P e → e.2.2.1.setAt u = latAuxBlock F' u) :
    let A := latAffectedBlock F' u ℓ α
    let R_set := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F' a ≠ latSigma F a)
    let ℓm := domThreshold (F'.labels u) ℓ α
    ∀ (fuel : ℕ) (cur : LatNode V),
      cur ∈ A →
      (R_set.filter (· < cur)).card < fuel →
      StateTransitionSpec.CostHoare (latCopyCharge V)
        P
        (latDiscoverHeadsLoop u ℓm fuel cur)
        (fun R e' => R.Nodup ∧ R.toFinset = R_set.filter (· < cur) ∧ P e')
        (fun _ => 10 * logBound F'.totalLabels +
          (R_set.filter (· < cur)).card * (10 * logBound F'.totalLabels)) := by
  intro A R_set ℓm fuel
  have hdel := lat_delLabel_affected F F' hfor hpu hmem hlab_u' hsame
  induction fuel with
  | zero => intro cur _ hlt; omega
  | succ f ih =>
    intro cur hcurA hlt
    unfold latDiscoverHeadsLoop
    let nhVal := nextHopLabel (F'.labels u) cur.arrival
    let threshVal : WithBot ℤ :=
      match nhVal with
      | none => ((F'.labels u).image Prod.fst).max
      | some (ℓz, αz) => domThreshold (F'.labels u) ℓz αz
    have hthresh_spec := nextHopLabel_eq_iff_threshold_lt (F'.labels u) cur.arrival
    have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) P
        (lcDictD (.nextHopQuery u (ofInt cur.arrival)))
        (fun r e => r = nhVal ∧ P e)
        (fun _ => 2 * logBound F'.totalLabels) :=
      lcDictD_costHoare _ _ _ _ fun e hP => by
        refine ⟨⟨?_, hP⟩, ?_⟩
        · rw [latDictStep_nextHopQuery]; dsimp only [nhVal]
          rw [avlSuffixBest_eq_extNextHopLabel _ (e.2.1.depValid u).ordered]
          have := hD_P e hP; rw [LatencyDictFamilyState.setAt_eq_image] at this
          rw [this, extNextHopLabel_ofInt]
        · rw [latDictCharge_nextHopQuery, hD_P e hP]
          exact Nat.mul_le_mul_left 2 (logBound_mono (card_latLabels_le F' u))
    have hs2 : StateTransitionSpec.CostHoare (latCopyCharge V) P
        (latNextThresh u nhVal)
        (fun r e => r = threshVal ∧ P e)
        (fun _ => 6 * logBound F'.totalLabels) := by
      dsimp only [threshVal]
      cases hnh : nhVal with
      | none =>
        dsimp only [latNextThresh]
        refine (latDictMaxDep_spec F' u P hP_cur hD_P).bind (next := fun _ _ => 0)
          (fun qOpt => StateTransitionSpec.CostHoare.pure _ fun _ h => h)
          (fun _ _ _ _ _ => by omega)
      | some p =>
        rcases p with ⟨ℓz, αz⟩
        dsimp only [latNextThresh]
        exact lcDictD_costHoare _ _ _ _ fun e hP => by
          refine ⟨⟨?_, hP⟩, ?_⟩
          · rw [latDictStep_domThresholdQuery]
            rw [avlDomThreshold_eq_domThreshold ℓz αz (e.2.1.arrValid u).ordered,
              ← e.2.1.synced u]
            exact congrArg (fun S => domThreshold S ℓz αz) (hD_P e hP)
          · rw [latDictCharge_domThresholdQuery, hD_P e hP]
            have := Nat.mul_le_mul_left 4 (logBound_mono (card_latLabels_le F' u)); omega
    refine costHoare_bind_val hs1 (next := fun _ =>
        8 * logBound F'.totalLabels +
          (R_set.filter (· < cur)).card * (10 * logBound F'.totalLabels)) ?_
      (fun _ _ _ _ => by omega)
    refine costHoare_bind_val hs2 (next := fun _ =>
        2 * logBound F'.totalLabels +
          (R_set.filter (· < cur)).card * (10 * logBound F'.totalLabels)) ?_
      (fun _ _ _ _ => by omega)
    have hno_R_above : ∀ y ∈ R_set, y < cur → (y.arrival : WithBot ℤ) ≤ threshVal := by
      intro y hyR hycur
      by_contra hgt
      have hgt' : threshVal < (y.arrival : WithBot ℤ) := lt_of_not_ge hgt
      have hyA : y ∈ A := (Finset.mem_filter.mp hyR).1
      have hcurB : cur ∈ latAuxBlock F' u := ((mem_latAffectedBlock_iff F').mp hcurA).1
      cases hs : finsetStrictSucc (latAuxBlock F' u) y with
      | none => exact not_le_of_gt hycur ((finsetStrictSucc_eq_none_iff.mp hs) cur hcurB)
      | some c =>
        have hc := finsetStrictSucc_eq_some_iff.mp hs
        have hccur : c ≤ cur := hc.2.2 cur hcurB hycur
        have hcA : c ∈ A := (mem_latAffectedBlock_iff F').mpr ⟨hc.1,
          lt_of_lt_of_le ((mem_latAffectedBlock_iff F').mp hyA).2.1
            (WithBot.coe_le_coe.mpr (LatNode.arrival_le_of_lt hc.2.1)),
          (LatNode.arrival_le_of_le hccur).trans ((mem_latAffectedBlock_iff F').mp hcurA).2.2⟩
        have hnh_y : nextHopLabel (F'.labels u) y.arrival = nhVal :=
          (hthresh_spec.2 y.arrival (LatNode.arrival_le_of_lt hycur)).mpr hgt'
        have hnh_c : nextHopLabel (F'.labels u) c.arrival = nhVal :=
          (hthresh_spec.2 c.arrival (LatNode.arrival_le_of_le hccur)).mpr
            (lt_of_lt_of_le hgt' (WithBot.coe_le_coe.mpr (LatNode.arrival_le_of_lt hc.2.1)))
        exact ((hdel.2.2.1 y hyA c hs hcA).mp hyR) (hnh_y.trans hnh_c.symm)
    cases hth : threshVal with
    | bot =>
      have hempty : R_set.filter (· < cur) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro y hy
        have hyf := Finset.mem_filter.mp hy
        have hle := hno_R_above y hyf.1 hyf.2
        rw [hth] at hle; cases hle
      refine (StateTransitionSpec.CostHoare.pure [] fun _ hP => ?_).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      rw [hempty]; exact ⟨List.nodup_nil, rfl, hP⟩
    | coe d =>
      have hd_lt : d < cur.arrival := WithBot.coe_lt_coe.mp (hth ▸ hthresh_spec.1)
      let aNextVal : Option (LatNode V) := WithBot.recBotCoe none some
        (((latAuxBlock F' u).filter (fun x => x.arrival ≤ d)).max)
      have hs3 : StateTransitionSpec.CostHoare (latCopyCharge V) P
          (lcDictB (.maxPrefix u (fun x => decide (x.arrival ≤ d))))
          (fun r e => r = aNextVal ∧ P e)
          (fun _ => 2 * logBound F'.totalLabels) :=
        lcDictB_costHoare _ _ _ _ fun e hP => by
          refine ⟨⟨?_, hP⟩, ?_⟩
          · rw [avlDictStep_maxPrefix]; dsimp only [aNextVal]
            have hanti : ∀ x y : LatNode V, x ≤ y → decide (y.arrival ≤ d) = true →
                decide (x.arrival ≤ d) = true := by
              intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢
              exact (LatNode.arrival_le_of_le hxy).trans hy
            rw [avlMaxPrefix_eq_max _ hanti (e.2.2.1.valid u).ordered]
            have hfilt :
                (e.2.2.1.trees u).elements.filter (fun x => decide (x.arrival ≤ d) = true) =
                (latAuxBlock F' u).filter (fun x => x.arrival ≤ d) := by
              have := hB_P e hP; rw [AVLDictFamilyState.setAt_eq_elements] at this
              ext x; simp [← this]
            rw [hfilt]
          · rw [avlDictCharge_maxPrefix, hB_P e hP]
            exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le F' u))
      refine costHoare_bind_val hs3 (next := fun _ =>
          (R_set.filter (· < cur)).card * (10 * logBound F'.totalLabels)) ?_
        (fun _ _ _ _ => by omega)
      dsimp only [aNextVal]
      cases hm : ((latAuxBlock F' u).filter (fun x => x.arrival ≤ d)).max with
      | bot =>
        rw [WithBot.recBotCoe_bot]
        rw [Finset.max_eq_bot, Finset.filter_eq_empty_iff] at hm
        have hempty : R_set.filter (· < cur) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro y hy
          have hyf := Finset.mem_filter.mp hy
          have hle := hno_R_above y hyf.1 hyf.2
          rw [hth, WithBot.coe_le_coe] at hle
          exact hm ((mem_latAffectedBlock_iff F').mp (Finset.mem_filter.mp hyf.1).1).1 hle
        refine (StateTransitionSpec.CostHoare.pure [] fun _ hP => ?_).consequence
          (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
        rw [hempty]; exact ⟨List.nodup_nil, rfl, hP⟩
      | coe aNext =>
        rw [WithBot.recBotCoe_coe]
        have hnf := Finset.mem_filter.mp (Finset.mem_of_max hm)
        by_cases hdom : ℓm < (aNext.arrival : WithBot ℤ)
        · simp only [hdom, ↓reduceIte]
          have hcur_le_ℓ : cur.arrival ≤ ℓ := ((mem_latAffectedBlock_iff F').mp hcurA).2.2
          have haNext_lt_cur : aNext < cur := by
            by_contra hge
            have hle := LatNode.arrival_le_of_le (not_lt.mp hge)
            omega
          have haNextA : aNext ∈ A := (mem_latAffectedBlock_iff F').mpr ⟨hnf.1, hdom, by omega⟩
          have haNext_in_R : aNext ∈ R_set := by
            have hcurB : cur ∈ latAuxBlock F' u := ((mem_latAffectedBlock_iff F').mp hcurA).1
            cases hs : finsetStrictSucc (latAuxBlock F' u) aNext with
            | none => exact (not_le_of_gt haNext_lt_cur
                ((finsetStrictSucc_eq_none_iff.mp hs) cur hcurB)).elim
            | some c =>
              have hc := finsetStrictSucc_eq_some_iff.mp hs
              have hccur : c ≤ cur := hc.2.2 cur hcurB haNext_lt_cur
              have hcA : c ∈ A := (mem_latAffectedBlock_iff F').mpr ⟨hc.1,
                lt_of_lt_of_le hdom (WithBot.coe_le_coe.mpr (LatNode.arrival_le_of_lt hc.2.1)),
                (LatNode.arrival_le_of_le hccur).trans hcur_le_ℓ⟩
              have hc_gt_d : d < c.arrival := by
                by_contra hle
                have hcf : c ∈ (latAuxBlock F' u).filter (fun x => x.arrival ≤ d) :=
                  Finset.mem_filter.mpr ⟨hc.1, not_lt.mp hle⟩
                exact not_le_of_gt hc.2.1 (Finset.le_max_of_eq hcf hm)
              have hnh_c : nextHopLabel (F'.labels u) c.arrival = nhVal :=
                (hthresh_spec.2 c.arrival (LatNode.arrival_le_of_le hccur)).mpr
                  (by
                    change threshVal < (c.arrival : WithBot ℤ)
                    rw [hth]; exact WithBot.coe_lt_coe.mpr hc_gt_d)
              have hnh_a : nextHopLabel (F'.labels u) aNext.arrival ≠ nhVal := by
                intro heq
                have hlt_th : threshVal < (aNext.arrival : WithBot ℤ) :=
                  (hthresh_spec.2 aNext.arrival (by omega)).mp heq
                rw [hth, WithBot.coe_lt_coe] at hlt_th; omega
              exact (hdel.2.2.1 aNext haNextA c hs hcA).mpr (by rw [hnh_c]; exact hnh_a)
          have hsub_eq : R_set.filter (· < aNext) = (R_set.filter (· < cur)).erase aNext := by
            ext y; simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hyR, hyan⟩
              exact ⟨ne_of_lt hyan, hyR, lt_trans hyan haNext_lt_cur⟩
            · rintro ⟨hne, hyR, hycur⟩
              have hle := hno_R_above y hyR hycur
              rw [hth, WithBot.coe_le_coe] at hle
              have hyB : y ∈ latAuxBlock F' u :=
                ((mem_latAffectedBlock_iff F').mp (Finset.mem_filter.mp hyR).1).1
              have hy_le : y ≤ aNext :=
                Finset.le_max_of_eq (Finset.mem_filter.mpr ⟨hyB, hle⟩) hm
              exact ⟨hyR, lt_of_le_of_ne hy_le hne⟩
          have haNext_mem_filt : aNext ∈ R_set.filter (· < cur) :=
            Finset.mem_filter.mpr ⟨haNext_in_R, haNext_lt_cur⟩
          have hcard_step :
              (R_set.filter (· < aNext)).card + 1 = (R_set.filter (· < cur)).card := by
            rw [hsub_eq]; exact Finset.card_erase_add_one haNext_mem_filt
          have hih := ih aNext haNextA (by omega)
          refine hih.bind (next := fun _ _ => 0) (fun rest =>
              StateTransitionSpec.CostHoare.pure (aNext :: rest) fun e' ⟨hnd, hto, hP'⟩ => ?_)
            (fun _ _ _ _ _ => by rw [← hcard_step, Nat.add_mul, Nat.one_mul]; omega)
          have hnot_in : aNext ∉ rest := fun hin => by
            have : aNext ∈ R_set.filter (· < aNext) := hto ▸ List.mem_toFinset.mpr hin
            exact lt_irrefl _ (Finset.mem_filter.mp this).2
          have hto' : (aNext :: rest).toFinset = R_set.filter (· < cur) := by
            rw [List.toFinset_cons, hto, hsub_eq, Finset.insert_erase haNext_mem_filt]
          exact ⟨List.nodup_cons.mpr ⟨hnot_in, hnd⟩, hto', hP'⟩
        · simp only [hdom, ↓reduceIte]
          have hempty : R_set.filter (· < cur) = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro y hy
            have hyf := Finset.mem_filter.mp hy
            have hle := hno_R_above y hyf.1 hyf.2
            rw [hth, WithBot.coe_le_coe] at hle
            have hyA := (Finset.mem_filter.mp hyf.1).1
            have hy_le : y ≤ aNext := Finset.le_max_of_eq
              (Finset.mem_filter.mpr ⟨((mem_latAffectedBlock_iff F').mp hyA).1, hle⟩) hm
            have harr : y.arrival ≤ aNext.arrival := LatNode.arrival_le_of_le hy_le
            exact hdom (lt_of_lt_of_le ((mem_latAffectedBlock_iff F').mp hyA).2.1
              (WithBot.coe_le_coe.mpr harr))
          refine (StateTransitionSpec.CostHoare.pure [] fun _ hP => ?_).consequence
            (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
          rw [hempty]; exact ⟨List.nodup_nil, rfl, hP⟩

private theorem latDiscoverHeads_spec (F F' : LatencyTemporalForest V) {u v : V} {ℓ α : ℤ}
    (hfor : F.forest = F'.forest) (hpu : F.forest.parent u = some v)
    (hmem : (ℓ, α) ∈ F.labels u) (hlab_u' : F'.labels u = (F.labels u).erase (ℓ, α))
    (hsame : ∀ x, x ≠ u → F.labels x = F'.labels x)
    (P : (latCopyLowerSpec V).State → Prop)
    (hP_cur : ∀ e₁ e₂ : (latCopyLowerSpec V).State, P e₁ →
      e₂.1 = e₁.1 → e₂.2.2 = e₁.2.2 → e₂.2.1.depTrees = e₁.2.1.depTrees →
      e₂.2.1.arrTrees = e₁.2.1.arrTrees → e₂.2.1.keys = e₁.2.1.keys → P e₂)
    (hD_P : ∀ e, P e → e.2.1.setAt u = F'.labels u)
    (hB_P : ∀ e, P e → e.2.2.1.setAt u = latAuxBlock F' u)
    {aMax : LatNode V} (hm : (latAffectedBlock F' u ℓ α).max = (aMax : WithBot (LatNode V))) :
    let A := latAffectedBlock F' u ℓ α
    let R_set := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F' a ≠ latSigma F a)
    let ℓm := domThreshold (F'.labels u) ℓ α
    StateTransitionSpec.CostHoare (latCopyCharge V)
      P
      (latDiscoverHeads u ℓm aMax)
      (fun R e' => R.Nodup ∧ R.toFinset = R_set ∧ P e')
      (fun _ => 11 * logBound F'.totalLabels + R_set.card * (10 * logBound F'.totalLabels)) := by
  intro A R_set ℓm
  unfold latDiscoverHeads
  refine costHoare_of_pointwise fun e₀ hP₀ => ?_
  have h1M' := one_le_logBound F'.totalLabels
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₀)
      (lcDictB (.height u)) (fun h e => h = (e₀.2.2.1.trees u).cachedHeight ∧ e = e₀)
      (fun _ => 1) :=
    lcDictB_costHoare _ _ _ _ fun e he => by subst e; exact ⟨⟨rfl, rfl⟩, le_rfl⟩
  have hR_filt : R_set.filter (· < aMax) = R_set := by
    ext x; simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hxR
    rcases (Finset.mem_filter.mp hxR).2.1 with ⟨c, hcA, hxc⟩
    exact lt_of_lt_of_le hxc (Finset.le_max_of_eq hcA hm)
  have hfuel_gt : (R_set.filter (· < aMax)).card < 2 ^ (e₀.2.2.1.trees u).cachedHeight := by
    rw [hR_filt]
    have hsub : R_set ⊆ latAuxBlock F' u := fun x hx =>
      ((mem_latAffectedBlock_iff F').mp (Finset.mem_filter.mp hx).1).1
    have hle1 : R_set.card ≤ (latAuxBlock F' u).card := Finset.card_le_card hsub
    have hle2 : (latAuxBlock F' u).card = (e₀.2.2.1.trees u).elements.card := by
      have := hB_P e₀ hP₀; rw [AVLDictFamilyState.setAt_eq_elements] at this; rw [this]
    have hpow := elements_card_add_one_le_two_pow_cachedHeight (e₀.2.2.1.valid u).heightConsistent
    omega
  refine costHoare_bind_val hs1 (next := fun _ =>
      10 * logBound F'.totalLabels + R_set.card * (10 * logBound F'.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  have hloop := latDiscoverHeadsLoop_spec F F' hfor hpu hmem hlab_u' hsame P hP_cur hD_P hB_P
    (2 ^ (e₀.2.2.1.trees u).cachedHeight) aMax (Finset.mem_of_max hm) hfuel_gt
  rw [hR_filt] at hloop
  exact hloop.consequence (fun _ he => he ▸ hP₀) (fun _ _ h => h) (fun _ _ => le_rfl)

/-! ### Single-Copy `delLabel` and `cut` (`main.tex:570-586`) -/

/-- Only `max A` (blue child) and `sPred` (red child) can be children of `⟨α, ℓ, u⟩` in `ℱ(λ)`. -/
theorem lat_delLabel_only_children (F F' : LatencyTemporalForest V) {u v : V} {ℓ α : ℤ}
    (hpu : F.forest.parent u = some v)
    (hBu_eq : latAuxBlock F u = latAuxBlock F' u)
    (hlab_back : F.labels u = insert (ℓ, α) (F'.labels u))
    (hBv_eq : latAuxBlock F v = insert ⟨α, ℓ, u⟩ (latAuxBlock F' v))
    {x : LatNode V} (hsig : latSigma F x = some ⟨α, ℓ, u⟩) :
    (latAffectedBlock F' u ℓ α).max = (x : WithBot (LatNode V)) ∨
    finsetStrictPred (latAuxBlock F' v) ⟨α, ℓ, u⟩ = some x := by
  obtain ⟨y, hpx, hxBy, hred | hblue⟩ := latSigma_eq_some_cases F hsig
  · right
    have hyv : y = v := by
      have hw0 := hred.2.2.2.1
      rw [latEdgeWeight_eq, hpx, hpu] at hw0
      split_ifs at hw0 with heq
      exact Option.some.inj heq
    subst y
    have hx_ne : x ≠ ⟨α, ℓ, u⟩ := ne_of_lt hred.2.1
    have hxB' : x ∈ latAuxBlock F' v := by
      rw [hBv_eq, Finset.mem_insert] at hxBy; exact hxBy.resolve_left hx_ne
    refine finsetStrictPred_eq_some_iff.mpr ⟨hxB', hred.2.1, fun d hd hda => ?_⟩
    by_contra hgt
    have hxd : x < d := lt_of_not_ge hgt
    have hdB : d ∈ latAuxBlock F v := hBv_eq ▸ Finset.mem_insert_of_mem hd
    exact not_le_of_gt hda ((finsetStrictSucc_eq_some_iff.mp hred.2.2.1).2.2 d hdB hxd)
  · left
    have hyu : u = y := hblue.1
    subst hyu
    have hxB' : x ∈ latAuxBlock F' u := hBu_eq ▸ hxBy
    have hnh : nextHopLabel (F.labels u) x.arrival = some (ℓ, α) := hblue.2.2.1
    rw [hlab_back] at hnh
    have hdom_le := nextHopLabel_insert_iff.1.mp hnh
    have hxA : x ∈ latAffectedBlock F' u ℓ α :=
      (mem_latAffectedBlock_iff F').mpr ⟨hxB', hdom_le.1, hdom_le.2⟩
    refine le_antisymm ?_ (Finset.le_max hxA)
    rw [Finset.max_le_iff]
    intro z hzA
    apply WithBot.coe_le_coe.mpr
    by_contra hlt
    have hxz : x < z := lt_of_not_ge hlt
    have hzB : z ∈ latAuxBlock F u := hBu_eq.symm ▸ ((mem_latAffectedBlock_iff F').mp hzA).1
    cases hs : finsetStrictSucc (latAuxBlock F u) x with
    | none => exact not_le_of_gt hxz ((finsetStrictSucc_eq_none_iff.mp hs) z hzB)
    | some c =>
      have hc := finsetStrictSucc_eq_some_iff.mp hs
      have hcz : c ≤ z := hc.2.2 z hzB hxz
      have hc_le : c.arrival ≤ ℓ :=
        (LatNode.arrival_le_of_le hcz).trans ((mem_latAffectedBlock_iff F').mp hzA).2.2
      have hlt_c := hblue.2.2.2.2 c hs
      dsimp only at hlt_c
      omega

/-- Single-copy 3-phase label deletion (`main.tex:570-586`) for `(ℓ, α)` on edge `e_u = (u, v)`
(where `gv = parent v` and `F'.labels u` remains nonempty). -/
noncomputable def latCopyRemoveNode (u v : V) (gv : Option V) (ℓ α : ℤ) :
    (latCopyLowerSpec V).Client Unit :=
  let aOld : LatNode V := ⟨α, ℓ, u⟩
  (lcDictD (.domThresholdQuery u ℓ α)).bind fun ℓm =>
  (lcDictB (.maxPrefix u (fun x => decide (x.arrival ≤ ℓ)))).bind fun mOpt =>
  let aMaxOpt := latFilterGt ℓm mOpt
  (lcDictB (.maxPrefix v (fun x => decide (x < aOld)))).bind fun sPredOpt => do
    doOpt aMaxOpt fun aMax => latCopyCutAndDelHead u aMax
    doOpt sPredOpt fun sp => latCopyCutAndDelHead v sp
    latCopyCutAndDelHead v aOld
    lcAux (.delSingleton aOld)
    lcDictD (.delete u ℓ α)
    lcDictB (.delete v aOld)
    (match aMaxOpt with
     | some aMax => latDiscoverHeads u ℓm aMax
     | none => pure []).bind fun R => do
      latCopyCutList R
      doOpt sPredOpt fun sp => latCopyLinkFromDict sp v gv
      doOpt aMaxOpt fun aMax => latCopyLinkFromDict aMax u (some v)
      latCopyLinkList u (some v) R

theorem latCopyDelLabel_spec (S : DynamicLatencyForestState V) {u v : V} {gv : Option V}
    {ℓ α : ℤ} (hpu : S.F.forest.parent u = some v) (hgv : S.F.forest.parent v = gv)
    (hmem : (ℓ, α) ∈ S.F.labels u) (hne : ((S.F.labels u).erase (ℓ, α)).Nonempty) :
    let F' := (S.delLabel u ℓ α).F
    let A := latAffectedBlock F' u ℓ α
    let R_set := A.filter (fun a => (∃ c ∈ A, a < c) ∧ latSigma F' a ≠ latSigma S.F a)
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv S.F)
      (latCopyRemoveNode u v gv ℓ α)
      (fun _ e' => latCopyInv F' e')
      (fun _ => 52 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) := by
  intro F' A R_set
  unfold latCopyRemoveNode
  have hcond : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, α)).Nonempty :=
    ⟨by simp [hpu], hne⟩
  have huv : u ≠ v := S.F.forest.parent_ne_self hpu
  have hu_v : u ∈ S.F.forest.verts := S.F.forest.mem_of_parent_some hpu
  have hfor : S.F.forest = F'.forest :=
    (S.delLabel_F_forest_of_valid hcond).symm
  have hD' : ∀ x, F'.labels x =
      if x = u then (S.F.labels u).erase (ℓ, α) else S.F.labels x :=
    S.delLabel_F_labels_of_valid hcond
  have hlab_u' : F'.labels u = (S.F.labels u).erase (ℓ, α) := by simp [hD' u]
  have hlab_back : S.F.labels u = insert (ℓ, α) (F'.labels u) := by
    rw [hlab_u', Finset.insert_erase hmem]
  have hsame : ∀ x, x ≠ u → S.F.labels x = F'.labels x := fun x hx => by simp [hD' x, hx]
  let aOld : LatNode V := ⟨α, ℓ, u⟩
  have haOld_F : aOld ∈ latAuxNodes S.F := (mem_latAuxNodes_iff S.F).mpr ⟨hu_v, hmem⟩
  have haOld_not_F' : aOld ∉ latAuxNodes F' := by
    rw [mem_latAuxNodes_iff, hlab_u']; simp [aOld]
  have hB' : ∀ x, latAuxBlock F' x =
      if x = v then (latAuxBlock S.F v).erase aOld else latAuxBlock S.F x := fun x => by
    ext a
    by_cases hxv : x = v
    · subst hxv
      simp only [↓reduceIte, Finset.mem_erase, mem_latAuxBlock_iff, ← hfor, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, aOld, LatNode.ext_iff]; tauto
      · simp [hau, show a ≠ aOld from fun h => hau (congrArg LatNode.vertex h)]
    · simp only [hxv, ↓reduceIte, mem_latAuxBlock_iff, ← hfor, hD']
      by_cases hau : a.vertex = u
      · subst hau; simp [hpu, Ne.symm hxv]
      · simp [hau]
  have hBu_eq : latAuxBlock S.F u = latAuxBlock F' u := by simp [hB' u, huv]
  have hBv_eq : latAuxBlock S.F v = insert aOld (latAuxBlock F' v) := by
    rw [hB' v]; simp only [↓reduceIte]
    exact (Finset.insert_erase ((mem_latAuxBlock_iff S.F).mpr ⟨hpu, hmem⟩)).symm
  have hM_le : F'.totalLabels ≤ S.totalLabels := by
    rw [DynamicLatencyForestState.totalLabels_eq]
    rw [LatencyTemporalForest.totalLabels_eq, LatencyTemporalForest.totalLabels_eq, ← hfor]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hD' x]
    by_cases hxu : x = u
    · subst hxu; simp only [↓reduceIte]; exact Finset.card_erase_le
    · simp only [hxu, ↓reduceIte]; exact le_rfl
  have hlog_le : logBound F'.totalLabels ≤ logBound S.totalLabels := logBound_mono hM_le
  have hdel := lat_delLabel_affected S.F F' hfor hpu hmem hlab_u' hsame
  have hdom_eq : domThreshold (S.F.labels u) ℓ α = domThreshold (F'.labels u) ℓ α := by
    rw [hlab_back, domThreshold_insert_self]
  let ℓm := domThreshold (F'.labels u) ℓ α
  let mVal : Option (LatNode V) := WithBot.recBotCoe none some
    (((latAuxBlock F' u).filter (fun x => x.arrival ≤ ℓ)).max)
  let aMaxVal : Option (LatNode V) := WithBot.recBotCoe none some A.max
  let sPredVal := finsetStrictPred (latAuxBlock F' v) aOld
  have hsp_eq : finsetStrictPred (latAuxBlock S.F v) aOld = sPredVal := by
    dsimp only [sPredVal]
    rw [← max_filter_lt_eq_finsetStrictPred_lat, ← max_filter_lt_eq_finsetStrictPred_lat]
    congr 2; rw [hBv_eq]; ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨hx, hlt⟩ => ⟨hx.resolve_left (ne_of_lt hlt), hlt⟩,
      fun ⟨hx, hlt⟩ => ⟨Or.inr hx, hlt⟩⟩
  -- Query `ℓm`, `aMax`, `sPred`.
  have hs1 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv S.F)
      (lcDictD (.domThresholdQuery u ℓ α))
      (fun r e => r = ℓm ∧ latCopyInv S.F e) (fun _ => 4 * logBound S.totalLabels) :=
    lcDictD_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [latDictStep_domThresholdQuery]; dsimp only [ℓm]
        rw [avlDomThreshold_eq_domThreshold ℓ α (e.2.1.arrValid u).ordered, ← e.2.1.synced u]
        have hsu := hi_e.2.1 u; rw [LatencyDictFamilyState.setAt_eq_image] at hsu
        rw [hsu, hdom_eq]
      · rw [latDictCharge_domThresholdQuery, hi_e.2.1 u]
        exact Nat.mul_le_mul_left 4 (logBound_mono (card_latLabels_le S.F u))
  have hs2 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv S.F)
      (lcDictB (.maxPrefix u (fun x => decide (x.arrival ≤ ℓ))))
      (fun r e => r = mVal ∧ latCopyInv S.F e) (fun _ => 2 * logBound S.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [avlDictStep_maxPrefix]; dsimp only [mVal]
        have hanti : ∀ x y : LatNode V, x ≤ y → decide (y.arrival ≤ ℓ) = true →
            decide (x.arrival ≤ ℓ) = true := by
          intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢
          exact (LatNode.arrival_le_of_le hxy).trans hy
        rw [avlMaxPrefix_eq_max _ hanti (e.2.2.1.valid u).ordered]
        have hfilt : (e.2.2.1.trees u).elements.filter (fun x => decide (x.arrival ≤ ℓ) = true) =
            (latAuxBlock F' u).filter (fun x => x.arrival ≤ ℓ) := by
          have := hi_e.2.2.1 u; rw [AVLDictFamilyState.setAt_eq_elements] at this
          rw [this, hBu_eq]; ext x; simp
        rw [hfilt]
      · rw [avlDictCharge_maxPrefix, hi_e.2.2.1 u]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le S.F u))
  have hs3 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv S.F)
      (lcDictB (.maxPrefix v (fun x => decide (x < aOld))))
      (fun r e => r = sPredVal ∧ latCopyInv S.F e) (fun _ => 2 * logBound S.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e hi_e => by
      refine ⟨⟨?_, hi_e⟩, ?_⟩
      · rw [avlDictStep_maxPrefix]
        have hanti : ∀ x y : LatNode V, x ≤ y → decide (y < aOld) = true →
            decide (x < aOld) = true := by
          intro x y hxy hy; simp only [decide_eq_true_eq] at hy ⊢; exact lt_of_le_of_lt hxy hy
        rw [avlMaxPrefix_eq_max _ hanti (e.2.2.1.valid v).ordered]
        have hfilt : (e.2.2.1.trees v).elements.filter (fun x => decide (x < aOld) = true) =
            (latAuxBlock S.F v).filter (fun x => x < aOld) := by
          have := hi_e.2.2.1 v; rw [AVLDictFamilyState.setAt_eq_elements] at this
          rw [this]; ext x; simp
        rw [hfilt]
        exact (max_filter_lt_eq_finsetStrictPred_lat (latAuxBlock S.F v) aOld).trans hsp_eq
      · rw [avlDictCharge_maxPrefix, hi_e.2.2.1 v]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le S.F v))
  refine costHoare_bind_val hs1 (next := fun _ =>
      48 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_bind_val hs2 (next := fun _ =>
      46 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  have haMax_eq : latFilterGt ℓm mVal = aMaxVal := latAffectedBlock_max_eq F' u ℓ α
  dsimp only
  rw [haMax_eq]
  refine costHoare_bind_val hs3 (next := fun _ =>
      44 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  -- Phase 1: cut `aMaxVal`, `sPredVal`, `aOld`.
  let U0 := aMaxVal.toFinset
  let U1 := U0 ∪ sPredVal.toFinset
  let U2 := insert aOld U1
  have hcut1 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopyInv S.F)
      (doOpt aMaxVal fun aMax => latCopyCutAndDelHead u aMax)
      (fun _ e' => latCopySubforestInv S.F U0 e') (fun _ => 4 * logBound S.totalLabels) := by
    dsimp only [aMaxVal, U0]
    cases hm : A.max with
    | bot =>
      rw [WithBot.recBotCoe_bot, doOpt_none]; dsimp only [Option.toFinset_none]
      exact (StateTransitionSpec.CostHoare.pure () fun e hi =>
        latCopySubforestInv_of_inv S.F hi).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | coe m =>
      rw [WithBot.recBotCoe_coe, doOpt_some]; dsimp only [Option.toFinset_some]
      have hmB : m ∈ latAuxBlock S.F u :=
        hBu_eq.symm ▸ ((mem_latAffectedBlock_iff F').mp (Finset.mem_of_max hm)).1
      exact (latCopyCutAndDelHead_spec S.F ∅ u m (mem_latAuxNodes_of_mem_latAuxBlock S.F hmB)
        ((mem_latAuxBlock_iff S.F).mp hmB).1).consequence
        (fun e hi => latCopySubforestInv_of_inv S.F hi)
        (fun _ _ h => by simpa using h) (fun _ _ => le_rfl)
  have hcut2 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopySubforestInv S.F U0)
      (doOpt sPredVal fun sp => latCopyCutAndDelHead v sp)
      (fun _ e' => latCopySubforestInv S.F U1 e') (fun _ => 4 * logBound S.totalLabels) := by
    dsimp only [U1]
    cases hsp : sPredVal with
    | none =>
      rw [doOpt_none]; dsimp only [Option.toFinset_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some sp =>
      rw [doOpt_some]; dsimp only [Option.toFinset_some]
      have hspB : sp ∈ latAuxBlock S.F v :=
        hBv_eq ▸ Finset.mem_insert_of_mem (finsetStrictPred_eq_some_iff.mp hsp).1
      have hset : insert sp U0 = U0 ∪ {sp} := by ext x; simp
      exact (latCopyCutAndDelHead_spec S.F U0 v sp (mem_latAuxNodes_of_mem_latAuxBlock S.F hspB)
        ((mem_latAuxBlock_iff S.F).mp hspB).1).consequence
        (fun _ h => h) (fun _ _ h => hset ▸ h) (fun _ _ => le_rfl)
  have hcut3 : StateTransitionSpec.CostHoare (latCopyCharge V) (latCopySubforestInv S.F U1)
      (latCopyCutAndDelHead v aOld)
      (fun _ e' => latCopySubforestInv S.F U2 e') (fun _ => 4 * logBound S.totalLabels) :=
    latCopyCutAndDelHead_spec S.F U1 v aOld haOld_F hpu
  refine costHoare_seq hcut1 (next := fun _ =>
      40 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hcut2 (next := fun _ =>
      36 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hcut3 (next := fun _ =>
      32 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  -- Phase 2: remove `aOld` from `auxF`, `D_u`, `ℬ_v`.
  have haOld_not_U1 : aOld ∉ U1 := by
    intro h
    rcases Finset.mem_union.mp h with hm | hsp
    · dsimp only [U0, aMaxVal] at hm; cases hmx : A.max with
      | bot => rw [hmx, WithBot.recBotCoe_bot] at hm; simp at hm
      | coe m =>
        rw [hmx, WithBot.recBotCoe_coe] at hm
        have heq : aOld = m := by simpa using hm
        exact haOld_not_F' (heq ▸ mem_latAuxNodes_of_mem_latAuxBlock F'
          ((mem_latAffectedBlock_iff F').mp (Finset.mem_of_max hmx)).1)
    · dsimp only [sPredVal] at hsp; cases hsp_eq : finsetStrictPred (latAuxBlock F' v) aOld with
      | none => rw [hsp_eq] at hsp; simp at hsp
      | some sp =>
        rw [hsp_eq] at hsp; have heq : aOld = sp := by simpa using hsp
        exact lt_irrefl aOld (heq ▸ (finsetStrictPred_eq_some_iff.mp hsp_eq).2.1)
  let Pmid : (latCopyLowerSpec V).State → Prop := fun e =>
    e.1.forest.verts = latAuxNodes F' ∧
    (∀ x, e.1.forest.parent x = if x ∈ U1 then none
      else if x ∈ latAuxNodes F' then latSigma S.F x else none) ∧
    (∀ x, e.1.weight x = if x ∈ U1 then 0
      else if x ∈ latAuxNodes F' then
        (WeightedRootedForest.ofLatAuxForest S.F).weight x else 0) ∧
    (∀ x, e.2.1.setAt x = F'.labels x) ∧
    (∀ x, e.2.2.1.setAt x = latAuxBlock F' x) ∧
    (∀ x, e.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2))
  have hdel_aux : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv S.F U2)
      (lcAux (.delSingleton aOld))
      (fun _ e' =>
        e'.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e'.1.forest.parent x = if x ∈ U1 then none
          else if x ∈ latAuxNodes F' then latSigma S.F x else none) ∧
        (∀ x, e'.1.weight x = if x ∈ U1 then 0
          else if x ∈ latAuxNodes F' then
            (WeightedRootedForest.ofLatAuxForest S.F).weight x else 0) ∧
        (∀ x, e'.2.1.setAt x = S.F.labels x) ∧
        (∀ x, e'.2.2.1.setAt x = latAuxBlock S.F x) ∧
        (∀ x, e'.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
      (fun _ => logBound S.totalLabels) :=
    lcAux_costHoare _ _ _ _ fun e hi_e => by
      obtain ⟨hverts, hpar, hwt, hD, hB, hH⟩ := hi_e
      have ha_v : aOld ∈ e.1.forest.verts := hverts ▸ haOld_F
      have ha_r : e.1.forest.parent aOld = none := by rw [hpar aOld]; simp [U2]
      have ha_leaf : ∀ x, e.1.forest.parent x ≠ some aOld := by
        intro x hx; rw [hpar x] at hx
        by_cases hxU2 : x ∈ U2
        · simp [hxU2] at hx
        · simp only [hxU2, ↓reduceIte] at hx
          rcases lat_delLabel_only_children S.F F' hpu hBu_eq hlab_back hBv_eq hx with hm | hsp
          · exact hxU2 (Finset.mem_insert_of_mem (Finset.mem_union_left _
              (by dsimp only [U0, aMaxVal]; rw [hm, WithBot.recBotCoe_coe]; simp)))
          · exact hxU2 (Finset.mem_insert_of_mem (Finset.mem_union_right _
              (by dsimp only [sPredVal]; rw [hsp]; simp)))
      obtain ⟨hdv, hdp, hdw⟩ := e.1.delSingleton_of_leaf ha_leaf
      refine ⟨⟨ha_v, ha_r, ha_leaf⟩, ⟨?_, fun x => ?_, fun x => ?_, hD, hB, hH⟩,
        by rw [dwfCharge_eq_logBound, hverts, latAuxNodes_card]⟩
      · rw [dwfStep_delSingleton]; dsimp only [aOld]; rw [hdv, hverts, hdel.1]
      · rw [dwfStep_delSingleton]; rw [hdp x, hpar x]
        by_cases hxa : x = aOld
        · subst hxa; simp [haOld_not_U1, haOld_not_F']
        · simp only [hxa, ↓reduceIte]
          by_cases hxU1 : x ∈ U1
          · simp [hxU1, U2]
          · have hxU2 : x ∉ U2 := by simp [U2, hxa, hxU1]
            simp only [hxU1, hxU2, ↓reduceIte]
            by_cases hxF' : x ∈ latAuxNodes F'
            · simp [hxF']
            · have hxF : x ∉ latAuxNodes S.F :=
                fun h => hxF' (hdel.1 ▸ Finset.mem_erase.mpr ⟨hxa, h⟩)
              simp [hxF', latSigma_of_notMem S.F hxF]
      · rw [dwfStep_delSingleton]; rw [hdw x, hwt x]
        by_cases hxa : x = aOld
        · subst hxa; simp [haOld_not_U1, haOld_not_F']
        · simp only [hxa, ↓reduceIte]
          by_cases hxU1 : x ∈ U1
          · simp [hxU1, U2]
          · have hxU2 : x ∉ U2 := by simp [U2, hxa, hxU1]
            simp only [hxU1, hxU2, ↓reduceIte]
            by_cases hxF' : x ∈ latAuxNodes F'
            · simp [hxF']
            · have hxF : x ∉ latAuxNodes S.F :=
                fun h => hxF' (hdel.1 ▸ Finset.mem_erase.mpr ⟨hxa, h⟩)
              simp [hxF', latSigma_of_notMem S.F hxF]
  have hdel_D : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e =>
        e.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e.1.forest.parent x = if x ∈ U1 then none
          else if x ∈ latAuxNodes F' then latSigma S.F x else none) ∧
        (∀ x, e.1.weight x = if x ∈ U1 then 0
          else if x ∈ latAuxNodes F' then
            (WeightedRootedForest.ofLatAuxForest S.F).weight x else 0) ∧
        (∀ x, e.2.1.setAt x = S.F.labels x) ∧
        (∀ x, e.2.2.1.setAt x = latAuxBlock S.F x) ∧
        (∀ x, e.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
      (lcDictD (.delete u ℓ α))
      (fun _ e' =>
        e'.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e'.1.forest.parent x = if x ∈ U1 then none
          else if x ∈ latAuxNodes F' then latSigma S.F x else none) ∧
        (∀ x, e'.1.weight x = if x ∈ U1 then 0
          else if x ∈ latAuxNodes F' then
            (WeightedRootedForest.ofLatAuxForest S.F).weight x else 0) ∧
        (∀ x, e'.2.1.setAt x = F'.labels x) ∧
        (∀ x, e'.2.2.1.setAt x = latAuxBlock S.F x) ∧
        (∀ x, e'.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
      (fun _ => 4 * logBound S.totalLabels) :=
    lcDictD_costHoare _ _ _ _ fun e ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨⟨h1, h2, h3, fun x => ?_, h5, h6⟩, ?_⟩
      · rw [latDictStep_delete]
        rw [LatencyDictFamilyState.deletePair_setAt, h4 u, h4 x, hD' x]
      · rw [latDictCharge_delete, h4 u]
        exact Nat.mul_le_mul_left 4 (logBound_mono (card_latLabels_le S.F u))
  have hdel_B : StateTransitionSpec.CostHoare (latCopyCharge V)
      (fun e =>
        e.1.forest.verts = latAuxNodes F' ∧
        (∀ x, e.1.forest.parent x = if x ∈ U1 then none
          else if x ∈ latAuxNodes F' then latSigma S.F x else none) ∧
        (∀ x, e.1.weight x = if x ∈ U1 then 0
          else if x ∈ latAuxNodes F' then
            (WeightedRootedForest.ofLatAuxForest S.F).weight x else 0) ∧
        (∀ x, e.2.1.setAt x = F'.labels x) ∧
        (∀ x, e.2.2.1.setAt x = latAuxBlock S.F x) ∧
        (∀ x, e.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
      (lcDictB (.delete v aOld))
      (fun _ e' => Pmid e') (fun _ => 2 * logBound S.totalLabels) :=
    lcDictB_costHoare _ _ _ _ fun e ⟨h1, h2, h3, h4, h5, h6⟩ => by
      refine ⟨⟨h1, h2, h3, h4, fun x => ?_, h6⟩, ?_⟩
      · rw [avlDictStep_delete]
        rw [AVLDictFamilyState.deleteKey_setAt, h5 v, h5 x, hB' x]
        convert rfl
      · rw [avlDictCharge_delete, h5 v]
        exact Nat.mul_le_mul_left 2 (logBound_mono (card_latAuxBlock_le S.F v))
  refine costHoare_seq hdel_aux (next := fun _ =>
      31 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hdel_D (next := fun _ =>
      27 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  refine costHoare_seq hdel_B (next := fun _ =>
      25 * logBound S.totalLabels + R_set.card * (18 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  -- Discover `R` right-to-left via `latDiscoverHeads`.
  have hPmid_cur : ∀ e₁ e₂ : (latCopyLowerSpec V).State, Pmid e₁ →
      e₂.1 = e₁.1 → e₂.2.2 = e₁.2.2 → e₂.2.1.depTrees = e₁.2.1.depTrees →
      e₂.2.1.arrTrees = e₁.2.1.arrTrees → e₂.2.1.keys = e₁.2.1.keys → Pmid e₂ := by
    intro e₁ e₂ ⟨h1, h2, h3, h4, h5, h6⟩ he1 he2 hdep _ _
    refine ⟨he1 ▸ h1, he1 ▸ h2, he1 ▸ h3, fun x => ?_, he2 ▸ h5, he2 ▸ h6⟩
    rw [LatencyDictFamilyState.setAt_eq_image, hdep]; exact h4 x
  have hdisc : StateTransitionSpec.CostHoare (latCopyCharge V) Pmid
      (match aMaxVal with
       | some aMax => latDiscoverHeads u ℓm aMax
       | none => pure [])
      (fun R e' => R.Nodup ∧ R.toFinset = R_set ∧ Pmid e')
      (fun _ => 11 * logBound F'.totalLabels + R_set.card * (10 * logBound F'.totalLabels)) := by
    dsimp only [aMaxVal]
    cases hm : A.max with
    | bot =>
      rw [WithBot.recBotCoe_bot]
      have hA0 : A = ∅ := Finset.max_eq_bot.mp hm
      have hR0 : R_set = ∅ := by dsimp only [R_set]; rw [hA0]; simp
      refine (StateTransitionSpec.CostHoare.pure [] fun _ hP => ?_).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
      rw [hR0]; exact ⟨List.nodup_nil, rfl, hP⟩
    | coe m =>
      rw [WithBot.recBotCoe_coe]
      exact latDiscoverHeads_spec S.F F' hfor hpu hmem hlab_u' hsame Pmid hPmid_cur
        (fun _ hP => hP.2.2.2.1 u) (fun _ hP => hP.2.2.2.2.1 u) hm
  refine hdisc.bind (next := fun R _ =>
      14 * logBound S.totalLabels + R.length * (8 * logBound S.totalLabels))
    (fun R => ?_) (fun _ _ R _ ⟨hnd, hto, _⟩ => by
      have hlen : R.length = R_set.card := by rw [← hto, List.toFinset_card_of_nodup hnd]
      rw [hlen]
      have hm1 := Nat.mul_le_mul_left R_set.card (Nat.mul_le_mul_left 10 hlog_le)
      have hmul : R_set.card * (18 * logBound S.totalLabels) =
          R_set.card * (10 * logBound S.totalLabels) +
          R_set.card * (8 * logBound S.totalLabels) := by ring
      omega)
  refine costHoare_of_pointwise fun e₁ ⟨hR_nd, hR_to, hPmid₁⟩ => ?_
  have hR_red_in_S : ∀ x ∈ R_set,
      x ∈ latAuxNodes F' ∧ x ∉ U1 ∧ latSigma S.F x ≠ none ∧ ¬latIsHead S.F x := by
    intro x hxR
    rcases Finset.mem_filter.mp hxR with ⟨hxA, ⟨c₀, hc₀A, hxc₀⟩, _⟩
    have hxB' : x ∈ latAuxBlock F' u := ((mem_latAffectedBlock_iff F').mp hxA).1
    have hxF' : x ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' hxB'
    have hpx : S.F.forest.parent x.vertex = some u := hfor ▸ ((mem_latAuxBlock_iff F').mp hxB').1
    obtain ⟨c, _, hsigS, hw0S⟩ := latAffectedBlock_nonmax_red F' S.F hpu hBu_eq hlab_back
      hxA hc₀A hxc₀
    have hx_not_U1 : x ∉ U1 := by
      intro hmem; rcases Finset.mem_union.mp hmem with hm | hsp
      · dsimp only [U0, aMaxVal] at hm; cases hmx : A.max with
        | bot => rw [hmx, WithBot.recBotCoe_bot] at hm; simp at hm
        | coe m =>
          rw [hmx, WithBot.recBotCoe_coe] at hm
          have heq : x = m := by simpa using hm
          exact not_le_of_gt hxc₀ (heq ▸ Finset.le_max_of_eq hc₀A hmx)
      · dsimp only [sPredVal] at hsp; cases hsp_eq : finsetStrictPred (latAuxBlock F' v) aOld with
        | none => rw [hsp_eq] at hsp; simp at hsp
        | some sp =>
          rw [hsp_eq] at hsp; have heq : x = sp := by simpa using hsp
          have hpv : S.F.forest.parent sp.vertex = some v :=
            hfor ▸ ((mem_latAuxBlock_iff F').mp (finsetStrictPred_eq_some_iff.mp hsp_eq).1).1
          rw [heq, hpv] at hpx; exact huv (Option.some.inj hpx).symm
    exact ⟨hxF', hx_not_U1, by simp [hsigS],
      fun hh => by have := ((latIsHead_iff S.F x).mp hh).2 c hsigS; omega⟩
  have hcut_rec : ∀ (ys : List (LatNode V)) (U_acc : Finset (LatNode V))
      (e_cur : (latCopyLowerSpec V).State),
      e_cur.1.forest.verts = latAuxNodes F' →
      (∀ x, e_cur.1.forest.parent x = if x ∈ U_acc then none
        else if x ∈ latAuxNodes F' then latSigma S.F x else none) →
      (∀ x, e_cur.1.weight x = if x ∈ U_acc then 0
        else if x ∈ latAuxNodes F' then
          (WeightedRootedForest.ofLatAuxForest S.F).weight x else 0) →
      (∀ x, e_cur.2.1.setAt x = F'.labels x) →
      (∀ x, e_cur.2.2.1.setAt x = latAuxBlock F' x) →
      (∀ x, e_cur.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)) →
      ys.Nodup → (∀ b ∈ ys, b ∈ R_set ∧ b ∉ U_acc) →
      StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e_cur)
        (latCopyCutList ys)
        (fun _ e' =>
          e'.1.forest.verts = latAuxNodes F' ∧
          (∀ x, e'.1.forest.parent x = if x ∈ U_acc ∪ ys.toFinset then none
            else if x ∈ latAuxNodes F' then latSigma S.F x else none) ∧
          (∀ x, e'.1.weight x = if x ∈ U_acc ∪ ys.toFinset then 0
            else if x ∈ latAuxNodes F' then
              (WeightedRootedForest.ofLatAuxForest S.F).weight x else 0) ∧
          (∀ x, e'.2.1.setAt x = F'.labels x) ∧
          (∀ x, e'.2.2.1.setAt x = latAuxBlock F' x) ∧
          (∀ x, e'.2.2.2.setAt x = (latHeads S.F x).filter (· ∉ U2)))
        (fun _ => ys.length * logBound S.totalLabels) := by
    intro ys
    induction ys with
    | nil =>
      intro U_acc e_cur h1 h2 h3 h4 h5 h6 _ _
      exact (StateTransitionSpec.CostHoare.pure () fun e he => by
        subst he; simpa using ⟨h1, h2, h3, h4, h5, h6⟩).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | cons b zs ihz =>
      intro U_acc e_cur h1 h2 h3 h4 h5 h6 hndz hallz
      rw [List.nodup_cons] at hndz
      have ⟨hbR_mem, hb_not⟩ := hallz b (List.mem_cons_self ..)
      have hbR := hR_red_in_S b hbR_mem
      have hcb : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e_cur)
          (lcAux (.cut b)) (fun _ e => e = (e_cur.1.cut b, e_cur.2))
          (fun _ => logBound S.totalLabels) :=
        lcAux_costHoare _ _ _ _ fun e he => by
          subst e
          exact ⟨show b ∈ e_cur.1.forest.verts from h1 ▸ hbR.1, rfl, by
            rw [dwfCharge_eq_logBound, h1, latAuxNodes_card]; exact hlog_le⟩
      have htail := ihz (insert b U_acc) (e_cur.1.cut b, e_cur.2)
        (by simp [h1])
        (fun x => by rw [e_cur.1.cut_parent, h2 x]; by_cases hxb : x = b <;> simp [hxb])
        (fun x => by rw [e_cur.1.cut_weight, h3 x]; by_cases hxb : x = b <;> simp [hxb])
        h4 h5 h6 hndz.2 fun c hc =>
          have hcz := hallz c (List.mem_cons_of_mem _ hc)
          ⟨hcz.1, by
            simp only [Finset.mem_insert, not_or]
            exact ⟨fun heq => hndz.1 (heq ▸ hc), hcz.2⟩⟩
      have hset : insert b U_acc ∪ zs.toFinset = U_acc ∪ (b :: zs).toFinset := by
        ext x; simp [Finset.mem_union, Finset.mem_insert]
      rw [hset] at htail
      refine costHoare_seq hcb htail (fun _ _ _ _ => ?_)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
  let U3 := U1 ∪ R_set
  have hcutR : StateTransitionSpec.CostHoare (latCopyCharge V) (fun e => e = e₁)
      (latCopyCutList R)
      (fun _ e' => latCopySubforestInv F' U3 e')
      (fun _ => R.length * logBound S.totalLabels) := by
    have h := hcut_rec R U1 e₁ hPmid₁.1 hPmid₁.2.1 hPmid₁.2.2.1 hPmid₁.2.2.2.1
      hPmid₁.2.2.2.2.1 hPmid₁.2.2.2.2.2 hR_nd fun a ha =>
        have haR : a ∈ R_set := hR_to ▸ List.mem_toFinset.mpr ha
        ⟨haR, (hR_red_in_S a haR).2.1⟩
    rw [hR_to] at h
    refine h.consequence (fun _ he => he) (fun _ e' ⟨h1, h2, h3, h4, h5, h6⟩ => ?_)
      (fun _ _ => le_rfl)
    have hsame_sig : ∀ x ∈ latAuxNodes F', x ∉ U3 → latSigma F' x = latSigma S.F x := by
      intro x hxF' hxU3
      have hxU1 : x ∉ U1 := fun h => hxU3 (Finset.mem_union_left _ h)
      have hxR : x ∉ R_set := fun h => hxU3 (Finset.mem_union_right _ h)
      have hnot_sp : sPredVal ≠ some x := fun h => hxU1 (Finset.mem_union_right _ (by simp [h]))
      by_cases hxA : x ∈ A
      · by_contra hdiff
        by_cases hhas : ∃ c ∈ A, x < c
        · exact hxR (Finset.mem_filter.mpr ⟨hxA, hhas, hdiff⟩)
        · obtain ⟨m, hm⟩ := Finset.max_of_nonempty ⟨x, hxA⟩
          have hxm : x = m := le_antisymm (Finset.le_max_of_eq hxA hm)
            (not_lt.mp fun hlt => hhas ⟨m, Finset.mem_of_max hm, hlt⟩)
          exact hxU1 (Finset.mem_union_left _
            (by dsimp only [U0, aMaxVal]; rw [hm, WithBot.recBotCoe_coe]; simp [hxm]))
      · exact hdel.2.1 x hxF' hxA hnot_sp
    refine ⟨h1, fun x => ?_, fun x => ?_, h4, h5, fun x => ?_⟩
    · rw [h2 x]
      by_cases hxU3 : x ∈ U3
      · have hx1 : x ∈ U1 ∪ R_set := hxU3
        simp [hxU3, hx1]
      · have hx1 : x ∉ U1 ∪ R_set := hxU3
        simp only [hxU3, hx1, ↓reduceIte]
        by_cases hxF' : x ∈ latAuxNodes F'
        · simp only [hxF', ↓reduceIte]; exact (hsame_sig x hxF' hxU3).symm
        · simp only [hxF', ↓reduceIte]; exact (latSigma_of_notMem F' hxF').symm
    · rw [h3 x]
      by_cases hxU3 : x ∈ U3
      · have hx1 : x ∈ U1 ∪ R_set := hxU3
        simp [hxU3, hx1]
      · have hx1 : x ∉ U1 ∪ R_set := hxU3
        simp only [hxU3, hx1, ↓reduceIte]
        by_cases hxF' : x ∈ latAuxNodes F'
        · simp only [hxF', ↓reduceIte]
          exact ofLatAuxForest_weight_eq_of_sigma_eq S.F F'
            ((Finset.mem_erase.mp (hdel.1 ▸ hxF')).2) (fun _ _ => by rw [← hfor])
            (hsame_sig x hxF' hxU3).symm
        · simp only [hxF', ↓reduceIte]
          change 0 = (match latSigma F' x with | none => 0 | some _ => _)
          rw [latSigma_of_notMem F' hxF']
    · rw [h6 x]; ext y; simp only [Finset.mem_filter, mem_latHeads_iff]
      constructor
      · rintro ⟨⟨hyB, hyhead⟩, hyU2⟩
        have hy_ne : y ≠ aOld := fun h => hyU2 (h ▸ Finset.mem_insert_self _ _)
        have hyU1 : y ∉ U1 := fun h => hyU2 (Finset.mem_insert_of_mem h)
        have hyB' : y ∈ latAuxBlock F' x := by
          rw [hB' x]; by_cases hxv : x = v
          · subst hxv; simp only [↓reduceIte]; exact Finset.mem_erase.mpr ⟨hy_ne, hyB⟩
          · simp only [hxv, ↓reduceIte]; exact hyB
        have hyF' : y ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' hyB'
        have hyF : y ∈ latAuxNodes S.F := mem_latAuxNodes_of_mem_latAuxBlock S.F hyB
        have hy_not_R : y ∉ R_set := fun h => (hR_red_in_S y h).2.2.2 hyhead
        have hyU3 : y ∉ U3 := by simp [U3, hyU1, hy_not_R]
        exact ⟨⟨hyB', (latIsHead_iff_of_sigma_eq S.F F' hyF hyF'
          (fun _ _ => by rw [← hfor]) (hsame_sig y hyF' hyU3).symm).mp hyhead⟩, hyU3⟩
      · rintro ⟨⟨hyB', hyhead'⟩, hyU3⟩
        have hyF' : y ∈ latAuxNodes F' := mem_latAuxNodes_of_mem_latAuxBlock F' hyB'
        have hy_ne : y ≠ aOld := fun h => haOld_not_F' (by rwa [← h])
        have hyU1 : y ∉ U1 := fun h => hyU3 (Finset.mem_union_left _ h)
        have hyU2 : y ∉ U2 := by simp [U2, hy_ne, hyU1]
        have hyB : y ∈ latAuxBlock S.F x := by
          rw [hB' x] at hyB'; by_cases hxv : x = v
          · subst hxv; simp only [↓reduceIte] at hyB'; exact (Finset.mem_erase.mp hyB').2
          · simp only [hxv, ↓reduceIte] at hyB'; exact hyB'
        have hyF : y ∈ latAuxNodes S.F := mem_latAuxNodes_of_mem_latAuxBlock S.F hyB
        exact ⟨⟨hyB, (latIsHead_iff_of_sigma_eq S.F F' hyF hyF'
          (fun _ _ => by rw [← hfor]) (hsame_sig y hyF' hyU3).symm).mpr hyhead'⟩, hyU2⟩
  -- Phase 3: link `sPredVal`, `aMaxVal`, and `R`.
  have hsp_not_U0R : ∀ sp, sPredVal = some sp → sp ∉ U0 ∪ R_set := by
    intro sp hsp hmem
    have hsp_par : F'.forest.parent sp.vertex = some v :=
      ((mem_latAuxBlock_iff F').mp (finsetStrictPred_eq_some_iff.mp hsp).1).1
    have hsp_u : F'.forest.parent sp.vertex = some u := by
      rcases Finset.mem_union.mp hmem with hm | hR
      · dsimp only [U0, aMaxVal] at hm; cases hmx : A.max with
        | bot => rw [hmx, WithBot.recBotCoe_bot] at hm; simp at hm
        | coe m =>
          rw [hmx, WithBot.recBotCoe_coe] at hm
          have heq : sp = m := by simpa using hm
          exact ((mem_latAuxBlock_iff F').mp
            ((mem_latAffectedBlock_iff F').mp (heq ▸ Finset.mem_of_max hmx)).1).1
      · exact ((mem_latAuxBlock_iff F').mp
          ((mem_latAffectedBlock_iff F').mp (Finset.mem_filter.mp hR).1).1).1
    rw [hsp_par] at hsp_u; exact huv (Option.some.inj hsp_u).symm
  have hl1 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' U3)
      (doOpt sPredVal fun sp => latCopyLinkFromDict sp v gv)
      (fun _ e' => latCopySubforestInv F' (U0 ∪ R_set) e')
      (fun _ => 7 * logBound S.totalLabels) := by
    dsimp only [U3, U1]
    cases hsp : sPredVal with
    | none =>
      rw [doOpt_none]; dsimp only [Option.toFinset_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | some sp =>
      rw [doOpt_some]; dsimp only [Option.toFinset_some]
      have hspB' : sp ∈ latAuxBlock F' v := (finsetStrictPred_eq_some_iff.mp hsp).1
      have h := latCopyLinkFromDict_spec F' (U0 ∪ {sp} ∪ R_set) sp v gv
        (mem_latAuxNodes_of_mem_latAuxBlock F' hspB') (by simp)
        ((mem_latAuxBlock_iff F').mp hspB').1 (hfor ▸ hgv)
      have hset : (U0 ∪ {sp} ∪ R_set).erase sp = U0 ∪ R_set := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, (h0 | rfl) | hR⟩
          · exact Or.inl h0
          · exact (hne rfl).elim
          · exact Or.inr hR
        · rintro (h0 | hR)
          · exact ⟨fun heq => hsp_not_U0R sp hsp (Finset.mem_union_left _ (heq ▸ h0)),
              Or.inl (Or.inl h0)⟩
          · exact ⟨fun heq => hsp_not_U0R sp hsp (Finset.mem_union_right _ (heq ▸ hR)),
              Or.inr hR⟩
      rw [hset] at h
      exact h.consequence (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  have hl2 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' (U0 ∪ R_set))
      (doOpt aMaxVal fun aMax => latCopyLinkFromDict aMax u (some v))
      (fun _ e' => latCopySubforestInv F' R_set e')
      (fun _ => 7 * logBound S.totalLabels) := by
    dsimp only [U0, aMaxVal]
    cases hm : A.max with
    | bot =>
      rw [WithBot.recBotCoe_bot, doOpt_none]; dsimp only [Option.toFinset_none]
      exact (StateTransitionSpec.CostHoare.pure () fun _ h => by simpa using h).consequence
        (fun _ h => h) (fun _ _ h => h) (fun _ _ => Nat.zero_le _)
    | coe m =>
      rw [WithBot.recBotCoe_coe, doOpt_some]; dsimp only [Option.toFinset_some]
      have hmB' : m ∈ latAuxBlock F' u :=
        ((mem_latAffectedBlock_iff F').mp (Finset.mem_of_max hm)).1
      have hm_not_R : m ∉ R_set := by
        intro hmem; rcases (Finset.mem_filter.mp hmem).2.1 with ⟨c, hcA, hmc⟩
        exact not_le_of_gt hmc (Finset.le_max_of_eq hcA hm)
      have h := latCopyLinkFromDict_spec F' ({m} ∪ R_set) m u (some v)
        (mem_latAuxNodes_of_mem_latAuxBlock F' hmB') (by simp)
        ((mem_latAuxBlock_iff F').mp hmB').1 (hfor ▸ hpu)
      have hset : ({m} ∪ R_set).erase m = R_set := by
        ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | hR⟩
          · exact (hne rfl).elim
          · exact hR
        · intro hx; exact ⟨fun heq => hm_not_R (heq ▸ hx), Or.inr hx⟩
      rw [hset] at h
      exact h.consequence (fun _ h => h) (fun _ _ h => h) (fun _ _ => by omega)
  have hl3 : StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopySubforestInv F' R_set)
      (latCopyLinkList u (some v) R)
      (fun _ e' => latCopyInv F' e')
      (fun _ => R.length * (7 * logBound S.totalLabels)) := by
    have hall : ∀ a ∈ R, a ∈ latAuxNodes F' ∧ a ∈ R_set ∧ F'.forest.parent a.vertex = some u := by
      intro a ha
      have haR : a ∈ R_set := hR_to ▸ List.mem_toFinset.mpr ha
      have haB' : a ∈ latAuxBlock F' u :=
        ((mem_latAffectedBlock_iff F').mp (Finset.mem_filter.mp haR).1).1
      exact ⟨mem_latAuxNodes_of_mem_latAuxBlock F' haB', haR,
        ((mem_latAuxBlock_iff F').mp haB').1⟩
    have h := latCopyLinkList_spec F' u (some v) (hfor ▸ hpu) R R_set hR_nd hall
    rw [hR_to, Finset.sdiff_self] at h
    exact h.consequence (fun _ h => h) (fun _ _ hi => latCopySubforestInv_empty hi)
      (fun _ _ => Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 7 hlog_le))
  refine costHoare_seq hcutR (next := fun _ =>
      14 * logBound S.totalLabels + R.length * (7 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by
      have hmul : R.length * logBound S.totalLabels + R.length * (7 * logBound S.totalLabels) =
          R.length * (8 * logBound S.totalLabels) := by ring
      omega)
  refine costHoare_seq hl1 (next := fun _ =>
      7 * logBound S.totalLabels + R.length * (7 * logBound S.totalLabels)) ?_
    (fun _ _ _ _ => by omega)
  exact costHoare_seq hl2 hl3 (fun _ _ _ _ => by omega)

/-- Under uniform latency `δ`, `latCopyRemoveNode` for `delLabel` has `R = ∅` and worst-case cost
`≤ 52 * logBound M` (`cor:uniform_latencies`). -/
theorem latCopyDelLabel_uniform_spec (S : DynamicLatencyForestState V) {u v : V} {gv : Option V}
    {ℓ δ : ℤ} (huni : IsUniformLatency S.F δ)
    (hpu : S.F.forest.parent u = some v) (hgv : S.F.forest.parent v = gv)
    (hmem : (ℓ, ℓ + δ) ∈ S.F.labels u) (hne : ((S.F.labels u).erase (ℓ, ℓ + δ)).Nonempty) :
    StateTransitionSpec.CostHoare (latCopyCharge V)
      (latCopyInv S.F)
      (latCopyRemoveNode u v gv ℓ (ℓ + δ))
      (fun _ e' => latCopyInv (S.delLabel u ℓ (ℓ + δ)).F e')
      (fun _ => 52 * logBound S.totalLabels) := by
  have hcond : S.F.forest.parent u ≠ none ∧ ((S.F.labels u).erase (ℓ, ℓ + δ)).Nonempty :=
    ⟨by simp [hpu], hne⟩
  have hfor : S.F.forest = (S.delLabel u ℓ (ℓ + δ)).F.forest :=
    (S.delLabel_F_forest_of_valid hcond).symm
  have hlab_u : (S.delLabel u ℓ (ℓ + δ)).F.labels u = (S.F.labels u).erase (ℓ, ℓ + δ) := by
    rw [S.delLabel_F_labels_of_valid hcond u]; simp
  have hsame : ∀ x, x ≠ u → S.F.labels x = (S.delLabel u ℓ (ℓ + δ)).F.labels x := fun x hx => by
    rw [S.delLabel_F_labels_of_valid hcond x]; simp [hx]
  have hR0 := lat_uniform_delLabel_R_empty S.F (S.delLabel u ℓ (ℓ + δ)).F huni hfor hpu hmem
    hlab_u hsame
  have h := latCopyDelLabel_spec S hpu hgv hmem hne
  dsimp only at h; rw [hR0] at h; simpa using h

end LatencyDecUpdates

end Papers.arxiv_2409_18750
