module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripidis Bampis, Bruno Escoffier, Michalis
   Xefteris, "Improved FPT Approximation for Non-metric TSP", arXiv:2407.08392,
   https://arxiv.org/abs/2407.08392. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_08392.BlossomState
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edmonds' `O(N²)` Dual Update and `O(N)` Grow Operations (`arXiv:2407.08392`)

Primal-dual step (`dualUpdateOp`) and tree-growth step (`growOp`) for Edmonds' minimum-weight
perfect matching algorithm, with `BlossomInv` preservation, progress, and time bounds.

## Main definitions

* `Papers.arxiv_2407_08392.HasActionable`: existence of a tight `Outer`–`Free` edge, tight
  cross-blossom `Outer`–`Outer` edge, or zero-dual nontrivial `Inner` top-level blossom.
* `Papers.arxiv_2407_08392.dualUpdateOp`: `O(N²)` primal-dual update step in `TimeM ℕ`.
* `Papers.arxiv_2407_08392.growOp`: `O(N)` alternating-tree grow step in `TimeM ℕ`.

## Main results

* `dualUpdateOp_spec`, `dualUpdateOp_time_le`: dual update preserves `BlossomInv`, preserves
  `potential` and `unmatchedCount`, establishes `HasActionable`, and runs in `O(N²)` ticks.
* `growOp_spec`, `growOp_time_le`: growing a tight `Outer`–`Free` edge preserves `BlossomInv` and
  `unmatchedCount`, strictly decreases `potential`, and runs in `O(N)` ticks.
-/

public section

namespace Papers.arxiv_2407_08392

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.VertexCover

/-! ### Actionable condition and `O(N²)` Dual Update -/

/-- Existence of an immediately actionable primal step (tight `Outer`–`Free` edge, tight
cross-blossom `Outer`–`Outer` edge, or zero-dual nontrivial `Inner` top-level blossom). -/
@[expose] def HasActionable {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ) (st : BlossomState N) :
    Prop :=
  (∃ u v : Fin N, st.label u = .outer ∧ st.label v = .free ∧
    dualLHS st.y st.allOddSets u v = w u v) ∨
  (∃ u v : Fin N, ∃ B₁ ∈ st.tops, ∃ B₂ ∈ st.tops, B₁ ≠ B₂ ∧
    u ∈ B₁.verts ∧ v ∈ B₂.verts ∧ st.label u = .outer ∧ st.label v = .outer ∧
    dualLHS st.y st.allOddSets u v = w u v) ∨
  (∃ z subs links, Blossom.node z subs links ∈ st.tops ∧
    st.label (Blossom.node z subs links).base = .inner ∧ z = 0)

/-- Sign of dual change for each alternating-forest label: `+1` for `Outer`, `-1` for `Inner`,
`0` for `Free`. -/
@[expose] def labelSign : Label → ℝ
  | .outer => 1
  | .inner => -1
  | .free => 0

private noncomputable def updMin (cur : Option ℝ) (x : ℝ) : Option ℝ :=
  match cur with
  | none => some x
  | some y => some (min y x)

private noncomputable def scanPairEps {N : ℕ} (w : Fin N → Fin N → ℝ) (lbl : Fin N → Label)
    (owner : Fin N → Fin N) (eff : Fin N → ℝ) :
    List (Fin N × Fin N) → Option ℝ → TimeM ℕ (Option ℝ)
  | [], cur => pure cur
  | (u, v) :: rest, cur => do
      let _ ← TimeM.tick 1
      let next :=
        if lbl u = .outer ∧ lbl v = .free then
          updMin cur (w u v - (eff u + eff v))
        else if lbl u = .outer ∧ lbl v = .outer ∧ owner u ≠ owner v then
          updMin cur ((w u v - (eff u + eff v)) / 2)
        else cur
      scanPairEps w lbl owner eff rest next

private noncomputable def scanInnerEps {N : ℕ} [NeZero N] (lbl : Fin N → Label) :
    List (Blossom N) → Option ℝ → TimeM ℕ (Option ℝ)
  | [], cur => pure cur
  | B :: rest, cur => do
      let _ ← TimeM.tick 1
      let next :=
        match B with
        | Blossom.node z subs links =>
            if lbl (Blossom.node z subs links).base = .inner then updMin cur z else cur
        | Blossom.leaf _ => cur
      scanInnerEps lbl rest next

private def applyDualShift {N : ℕ} [NeZero N] (ε : ℝ) (lbl : Fin N → Label) :
    List (Blossom N) → (Fin N → ℝ) → TimeM ℕ (List (Blossom N) × (Fin N → ℝ))
  | [], y => pure ([], y)
  | B :: rest, y => do
      let _ ← TimeM.tick 1
      let (B', y₁) :=
        match B with
        | Blossom.leaf v =>
            (Blossom.leaf v, fun x => if x = v then y x + labelSign (lbl v) * ε else y x)
        | Blossom.node z subs links =>
            let s := labelSign (lbl (Blossom.node z subs links).base)
            (Blossom.node (z + s * ε) subs links, y)
      let (rest', y₂) ← applyDualShift ε lbl rest y₁
      pure (B' :: rest', y₂)

/-- `O(N²)` primal-dual update step: computes the maximum feasible dual step `ε ≥ 0` and shifts
all `Outer` top-level blossoms by `+ε` and all `Inner` top-level blossoms by `-ε`. -/
noncomputable def dualUpdateOp {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ)
    (st : BlossomState N) : TimeM ℕ (BlossomState N) := do
  let owner ← computeOwner st.tops
  let eff ← computeEffY st.y st.tops
  let pairs := (List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v)
  let e1 ← scanPairEps w st.label owner eff pairs none
  let e2 ← scanInnerEps st.label st.tops e1
  let ε := e2.getD 0
  let (tops', y') ← applyDualShift ε st.label st.tops st.y
  pure { st with y := y', tops := tops' }

private theorem scanPairEps_time {N : ℕ} (w : Fin N → Fin N → ℝ) (lbl : Fin N → Label)
    (owner : Fin N → Fin N) (eff : Fin N → ℝ) (L : List (Fin N × Fin N)) (cur : Option ℝ) :
    (scanPairEps w lbl owner eff L cur).time = L.length := by
  induction L generalizing cur with
  | nil => simp [scanPairEps]
  | cons p rest ih =>
    rcases p with ⟨u, v⟩
    simp only [scanPairEps, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private theorem scanInnerEps_time {N : ℕ} [NeZero N] (lbl : Fin N → Label)
    (L : List (Blossom N)) (cur : Option ℝ) :
    (scanInnerEps lbl L cur).time = L.length := by
  induction L generalizing cur with
  | nil => simp [scanInnerEps]
  | cons B rest ih =>
    simp only [scanInnerEps, TimeM.time_bind, TimeM.time_tick, ih, List.length_cons]
    omega

private theorem applyDualShift_time {N : ℕ} [NeZero N] (ε : ℝ) (lbl : Fin N → Label)
    (L : List (Blossom N)) (y : Fin N → ℝ) :
    (applyDualShift ε lbl L y).time = L.length := by
  induction L generalizing y with
  | nil => simp [applyDualShift]
  | cons B rest ih =>
    simp only [applyDualShift, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, ih,
      List.length_cons]
    omega

private theorem updMin_spec (cur : Option ℝ) (x : ℝ) :
    ∃ m, updMin cur x = some m ∧
      (m = x ∨ cur = some m) ∧ m ≤ x ∧ ∀ y, cur = some y → m ≤ y := by
  cases cur with
  | none =>
    exact ⟨x, rfl, Or.inl rfl, le_refl _, fun _ h => by simp at h⟩
  | some y =>
    refine ⟨min y x, rfl, ?_, min_le_right _ _, fun y' h => by
      injection h with h; subst h; exact min_le_left _ _⟩
    rcases min_cases y x with ⟨hm, _⟩ | ⟨hm, _⟩
    · exact Or.inr (by rw [hm])
    · exact Or.inl hm

private theorem scanPairEps_spec {N : ℕ} (w : Fin N → Fin N → ℝ) (lbl : Fin N → Label)
    (owner : Fin N → Fin N) (eff : Fin N → ℝ) (L : List (Fin N × Fin N)) (cur : Option ℝ) :
    let res := (scanPairEps w lbl owner eff L cur).ret
    (∀ m, res = some m →
      (cur = some m ∨
        (∃ u v, (u, v) ∈ L ∧ lbl u = .outer ∧ lbl v = .free ∧ m = w u v - (eff u + eff v)) ∨
        (∃ u v, (u, v) ∈ L ∧ lbl u = .outer ∧ lbl v = .outer ∧ owner u ≠ owner v ∧
          m = (w u v - (eff u + eff v)) / 2)) ∧
      (∀ y, cur = some y → m ≤ y) ∧
      (∀ u v, (u, v) ∈ L → lbl u = .outer → lbl v = .free → m ≤ w u v - (eff u + eff v)) ∧
      (∀ u v, (u, v) ∈ L → lbl u = .outer → lbl v = .outer → owner u ≠ owner v →
        m ≤ (w u v - (eff u + eff v)) / 2)) ∧
    (res = none → cur = none ∧
      ∀ u v, (u, v) ∈ L →
        ¬ (lbl u = .outer ∧ lbl v = .free) ∧
        ¬ (lbl u = .outer ∧ lbl v = .outer ∧ owner u ≠ owner v)) := by
  induction L generalizing cur with
  | nil =>
    simp only [scanPairEps, TimeM.ret_pure, List.not_mem_nil, false_and, exists_false, or_false,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun m hm => ⟨hm, fun y hy => by rw [hm] at hy; injection hy with h; exact le_of_eq h⟩,
      fun h => h⟩
  | cons p rest ih =>
    rcases p with ⟨u₀, v₀⟩
    simp only [scanPairEps, TimeM.ret_bind]
    by_cases h1 : lbl u₀ = .outer ∧ lbl v₀ = .free
    · simp only [h1, and_self, ↓reduceIte]
      obtain ⟨m₁, hm₁, hsrc₁, hle₁, hcur₁⟩ := updMin_spec cur (w u₀ v₀ - (eff u₀ + eff v₀))
      rw [hm₁]
      obtain ⟨hSome, hNone⟩ := ih (some m₁)
      refine ⟨fun m hm => ?_, fun h => by
        have := (hNone h).1; simp at this⟩
      obtain ⟨hsrc, hle_m1, hof, hoo⟩ := hSome m hm
      have hm_le_m1 : m ≤ m₁ := hle_m1 m₁ rfl
      refine ⟨?_, fun y hy => le_trans hm_le_m1 (hcur₁ y hy), ?_, ?_⟩
      · rcases hsrc with hEq | ⟨u, v, hmem, hu, hv, hmeq⟩ | ⟨u, v, hmem, hu, hv, hne, hmeq⟩
        · injection hEq with hEq; subst hEq
          rcases hsrc₁ with rfl | hc
          · exact Or.inr (Or.inl ⟨u₀, v₀, by simp, h1.1, h1.2, rfl⟩)
          · exact Or.inl hc
        · exact Or.inr (Or.inl ⟨u, v, List.mem_cons_of_mem _ hmem, hu, hv, hmeq⟩)
        · exact Or.inr (Or.inr ⟨u, v, List.mem_cons_of_mem _ hmem, hu, hv, hne, hmeq⟩)
      · intro u v hmem hu hv
        rcases List.mem_cons.mp hmem with hEq | hmem'
        · cases hEq; exact le_trans hm_le_m1 hle₁
        · exact hof u v hmem' hu hv
      · intro u v hmem hu hv hne
        rcases List.mem_cons.mp hmem with hEq | hmem'
        · cases hEq; rw [h1.2] at hv; cases hv
        · exact hoo u v hmem' hu hv hne
    · by_cases h2 : lbl u₀ = .outer ∧ lbl v₀ = .outer ∧ owner u₀ ≠ owner v₀
      · have hstep :
            (if lbl u₀ = .outer ∧ lbl v₀ = .free then updMin cur (w u₀ v₀ - (eff u₀ + eff v₀))
            else if lbl u₀ = .outer ∧ lbl v₀ = .outer ∧ owner u₀ ≠ owner v₀ then
              updMin cur ((w u₀ v₀ - (eff u₀ + eff v₀)) / 2)
            else cur) = updMin cur ((w u₀ v₀ - (eff u₀ + eff v₀)) / 2) := by
          simp [h2]
        rw [hstep]
        obtain ⟨m₁, hm₁, hsrc₁, hle₁, hcur₁⟩ := updMin_spec cur ((w u₀ v₀ - (eff u₀ + eff v₀)) / 2)
        rw [hm₁]
        obtain ⟨hSome, hNone⟩ := ih (some m₁)
        refine ⟨fun m hm => ?_, fun h => by
          have := (hNone h).1; simp at this⟩
        obtain ⟨hsrc, hle_m1, hof, hoo⟩ := hSome m hm
        have hm_le_m1 : m ≤ m₁ := hle_m1 m₁ rfl
        refine ⟨?_, fun y hy => le_trans hm_le_m1 (hcur₁ y hy), ?_, ?_⟩
        · rcases hsrc with hEq | ⟨u, v, hmem, hu, hv, hmeq⟩ | ⟨u, v, hmem, hu, hv, hne, hmeq⟩
          · injection hEq with hEq; subst hEq
            rcases hsrc₁ with rfl | hc
            · exact Or.inr (Or.inr ⟨u₀, v₀, by simp, h2.1, h2.2.1, h2.2.2, rfl⟩)
            · exact Or.inl hc
          · exact Or.inr (Or.inl ⟨u, v, List.mem_cons_of_mem _ hmem, hu, hv, hmeq⟩)
          · exact Or.inr (Or.inr ⟨u, v, List.mem_cons_of_mem _ hmem, hu, hv, hne, hmeq⟩)
        · intro u v hmem hu hv
          rcases List.mem_cons.mp hmem with hEq | hmem'
          · cases hEq; exact absurd ⟨hu, hv⟩ h1
          · exact hof u v hmem' hu hv
        · intro u v hmem hu hv hne
          rcases List.mem_cons.mp hmem with hEq | hmem'
          · cases hEq; exact le_trans hm_le_m1 hle₁
          · exact hoo u v hmem' hu hv hne
      · simp only [h1, h2, ↓reduceIte]
        obtain ⟨hSome, hNone⟩ := ih cur
        refine ⟨fun m hm => ?_, fun h => ?_⟩
        · obtain ⟨hsrc, hle_c, hof, hoo⟩ := hSome m hm
          refine ⟨?_, hle_c, ?_, ?_⟩
          · rcases hsrc with hc | ⟨u, v, hmem, hu, hv, hmeq⟩ | ⟨u, v, hmem, hu, hv, hne, hmeq⟩
            · exact Or.inl hc
            · exact Or.inr (Or.inl ⟨u, v, List.mem_cons_of_mem _ hmem, hu, hv, hmeq⟩)
            · exact Or.inr (Or.inr ⟨u, v, List.mem_cons_of_mem _ hmem, hu, hv, hne, hmeq⟩)
          · intro u v hmem hu hv
            rcases List.mem_cons.mp hmem with hEq | hmem'
            · cases hEq; exact absurd ⟨hu, hv⟩ h1
            · exact hof u v hmem' hu hv
          · intro u v hmem hu hv hne
            rcases List.mem_cons.mp hmem with hEq | hmem'
            · cases hEq; exact absurd ⟨hu, hv, hne⟩ h2
            · exact hoo u v hmem' hu hv hne
        · obtain ⟨hc, hrest⟩ := hNone h
          refine ⟨hc, fun u v hmem => ?_⟩
          rcases List.mem_cons.mp hmem with hEq | hmem'
          · cases hEq; exact ⟨h1, h2⟩
          · exact hrest u v hmem'

private theorem scanInnerEps_spec {N : ℕ} [NeZero N] (lbl : Fin N → Label)
    (L : List (Blossom N)) (cur : Option ℝ) :
    let res := (scanInnerEps lbl L cur).ret
    (∀ m, res = some m →
      (cur = some m ∨
        ∃ z subs links, Blossom.node z subs links ∈ L ∧
          lbl (Blossom.node z subs links).base = .inner ∧ m = z) ∧
      (∀ y, cur = some y → m ≤ y) ∧
      (∀ z subs links, Blossom.node z subs links ∈ L →
        lbl (Blossom.node z subs links).base = .inner → m ≤ z)) ∧
    (res = none → cur = none) := by
  induction L generalizing cur with
  | nil =>
    simp only [scanInnerEps, TimeM.ret_pure, List.not_mem_nil, false_and, exists_false, or_false,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun m hm => ⟨hm, fun y hy => by rw [hm] at hy; injection hy with h; exact le_of_eq h⟩,
      fun h => h⟩
  | cons B rest ih =>
    simp only [scanInnerEps, TimeM.ret_bind]
    cases B with
    | leaf v =>
      obtain ⟨hSome, hNone⟩ := ih cur
      refine ⟨fun m hm => ?_, hNone⟩
      obtain ⟨hsrc, hle_c, hin⟩ := hSome m hm
      refine ⟨?_, hle_c, fun z subs links hmem => ?_⟩
      · rcases hsrc with hc | ⟨z, subs, links, hmem, hlbl, hmz⟩
        · exact Or.inl hc
        · exact Or.inr ⟨z, subs, links, List.mem_cons_of_mem _ hmem, hlbl, hmz⟩
      · rcases List.mem_cons.mp hmem with hEq | hmem'
        · cases hEq
        · exact hin z subs links hmem'
    | node z₀ subs₀ links₀ =>
      by_cases hlbl : lbl (Blossom.node z₀ subs₀ links₀).base = .inner
      · simp only [hlbl, ↓reduceIte]
        obtain ⟨m₁, hm₁, hsrc₁, hle₁, hcur₁⟩ := updMin_spec cur z₀
        rw [hm₁]
        obtain ⟨hSome, hNone⟩ := ih (some m₁)
        refine ⟨fun m hm => ?_, fun h => by have := hNone h; simp at this⟩
        obtain ⟨hsrc, hle_m1, hin⟩ := hSome m hm
        have hm_le_m1 : m ≤ m₁ := hle_m1 m₁ rfl
        refine ⟨?_, fun y hy => le_trans hm_le_m1 (hcur₁ y hy), fun z subs links hmem hli => ?_⟩
        · rcases hsrc with hEq | ⟨z, subs, links, hmem, hli, hmz⟩
          · injection hEq with hEq; subst hEq
            rcases hsrc₁ with hm1z | hc
            · exact Or.inr ⟨z₀, subs₀, links₀, by simp, hlbl, hm1z⟩
            · exact Or.inl hc
          · exact Or.inr ⟨z, subs, links, List.mem_cons_of_mem _ hmem, hli, hmz⟩
        · rcases List.mem_cons.mp hmem with hEq | hmem'
          · cases hEq; exact le_trans hm_le_m1 hle₁
          · exact hin z subs links hmem' hli
      · simp only [hlbl, ↓reduceIte]
        obtain ⟨hSome, hNone⟩ := ih cur
        refine ⟨fun m hm => ?_, hNone⟩
        obtain ⟨hsrc, hle_c, hin⟩ := hSome m hm
        refine ⟨?_, hle_c, fun z subs links hmem hli => ?_⟩
        · rcases hsrc with hc | ⟨z, subs, links, hmem, hli, hmz⟩
          · exact Or.inl hc
          · exact Or.inr ⟨z, subs, links, List.mem_cons_of_mem _ hmem, hli, hmz⟩
        · rcases List.mem_cons.mp hmem with hEq | hmem'
          · cases hEq; exact absurd hli hlbl
          · exact hin z subs links hmem' hli

/-- Single-blossom dual shift helper for reasoning about `applyDualShift`. -/
private def shiftBlossom {N : ℕ} [NeZero N] (ε : ℝ) (lbl : Fin N → Label) :
    Blossom N → Blossom N
  | Blossom.leaf v => Blossom.leaf v
  | Blossom.node z subs links =>
      Blossom.node (z + labelSign (lbl (Blossom.node z subs links).base) * ε) subs links

private theorem shiftBlossom_verts {N : ℕ} [NeZero N] (ε : ℝ) (lbl : Fin N → Label)
    (B : Blossom N) : (shiftBlossom ε lbl B).verts = B.verts := by
  cases B <;> simp [shiftBlossom]

private theorem shiftBlossom_base {N : ℕ} [NeZero N] (ε : ℝ) (lbl : Fin N → Label)
    (B : Blossom N) : (shiftBlossom ε lbl B).base = B.base := by
  cases B with
  | leaf v => rfl
  | node z subs links => cases subs <;> rfl

private theorem shiftBlossom_nodeCount {N : ℕ} [NeZero N] (ε : ℝ) (lbl : Fin N → Label)
    (B : Blossom N) : (shiftBlossom ε lbl B).nodeCount = B.nodeCount := by
  cases B <;> simp [shiftBlossom]

private theorem shiftBlossom_cycleEdgesAll {N : ℕ} [NeZero N] (ε : ℝ) (lbl : Fin N → Label)
    (B : Blossom N) : (shiftBlossom ε lbl B).cycleEdgesAll = B.cycleEdgesAll := by
  cases B <;> simp [shiftBlossom]

private theorem applyDualShift_spec {N : ℕ} [NeZero N] (ε : ℝ) (lbl : Fin N → Label)
    (L : List (Blossom N)) (y : Fin N → ℝ) (hnd : (L.flatMap Blossom.verts).Nodup) :
    (applyDualShift ε lbl L y).ret.1 = L.map (shiftBlossom ε lbl) ∧
    (∀ x, (Blossom.leaf x ∈ L → (applyDualShift ε lbl L y).ret.2 x = y x + labelSign (lbl x) * ε) ∧
      (Blossom.leaf x ∉ L → (applyDualShift ε lbl L y).ret.2 x = y x)) := by
  induction L generalizing y with
  | nil => simp [applyDualShift]
  | cons B rest ih =>
    simp only [List.flatMap_cons, List.nodup_append] at hnd
    simp only [applyDualShift, TimeM.ret_bind, TimeM.ret_pure]
    cases B with
    | leaf v =>
      have ih' := ih (fun x => if x = v then y x + labelSign (lbl v) * ε else y x) hnd.2.1
      refine ⟨by simpa [shiftBlossom] using ih'.1, fun x => ?_⟩
      obtain ⟨h_in, h_out⟩ := ih'.2 x
      constructor
      · intro hmem
        rcases List.mem_cons.mp hmem with hEq | hxr
        · injection hEq with hEq; subst hEq
          have hnotr : Blossom.leaf x ∉ rest := fun hm =>
            hnd.2.2 x (by simp) x (List.mem_flatMap.mpr ⟨Blossom.leaf x, hm, by simp⟩) rfl
          simpa using h_out hnotr
        · have hne : x ≠ v := fun hEq => by
            subst hEq
            exact hnd.2.2 x (by simp) x (List.mem_flatMap.mpr ⟨Blossom.leaf x, hxr, by simp⟩) rfl
          simpa [hne] using h_in hxr
      · intro hnot
        simp only [List.mem_cons, not_or] at hnot
        have hne : x ≠ v := fun hEq => hnot.1 (by rw [hEq])
        simpa [hne] using h_out hnot.2
    | node z subs links =>
      have ih' := ih y hnd.2.1
      refine ⟨by simpa [shiftBlossom] using ih'.1, fun x => ?_⟩
      obtain ⟨h_in, h_out⟩ := ih'.2 x
      exact ⟨fun hm => h_in (by simpa using hm), fun hnot => h_out (by simpa using hnot)⟩

theorem dualUpdateOp_time_le {N : ℕ} [NeZero N] (w : Fin N → Fin N → ℝ) (st : BlossomState N)
    (h : BlossomInv w st) :
    (dualUpdateOp w st).time ≤ 2 * (N * N) + 7 * N := by
  simp only [dualUpdateOp, TimeM.time_bind, TimeM.time_pure, scanPairEps_time, scanInnerEps_time,
    applyDualShift_time]
  have h1 := computeOwner_time_le st.tops
  have h2 := (computeEffY_spec_and_time h).2
  have hlen : (st.tops.flatMap Blossom.verts).length = N := by
    rw [h.tops_partition.length_eq, List.length_finRange]
  have htops := h.tops_length_le
  have hpairs : ((List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v)).length =
      N * N := by
    rw [List.length_flatMap]
    simp only [List.length_map, List.length_finRange]
    have : ∀ (k m : ℕ) (L : List (Fin k)), (L.map fun _ => m).sum = L.length * m := by
      intro k m L; induction L with
      | nil => simp
      | cons _ _ ihr => simp only [List.map_cons, List.sum_cons, List.length_cons, ihr,
          Nat.succ_mul, Nat.add_comm]
    rw [this, List.length_finRange]
  rw [hpairs]
  omega

/-- `dualUpdateOp` preserves `BlossomInv`, `potential`, and `unmatchedCount`, and ensures
`HasActionable w st'` whenever `N` is even and unmatched blossoms exist. -/
theorem dualUpdateOp_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ}
    (hsymm : ∀ u v, w u v = w v u) (hN : Even N) {st : BlossomState N}
    (h : BlossomInv w st) (hunm : 2 * st.topMatches.length < st.tops.length) :
    let st' := (dualUpdateOp w st).ret
    BlossomInv w st' ∧
    st'.potential = st.potential ∧
    st'.unmatchedCount = st.unmatchedCount ∧
    HasActionable w st' := by
  set owner := (computeOwner st.tops).ret with howner_def
  set eff := (computeEffY st.y st.tops).ret with heff_def
  set pairs := (List.finRange N).flatMap fun u => (List.finRange N).map fun v => (u, v)
  set e1 := (scanPairEps w st.label owner eff pairs none).ret with he1_def
  set e2 := (scanInnerEps st.label st.tops e1).ret with he2_def
  set ε := e2.getD 0 with hε_def
  have heff_eq : ∀ x, eff x = effY st.y st.allOddSets x := (computeEffY_spec_and_time h).1
  have howner_eq : ∀ B ∈ st.tops, ∀ v ∈ B.verts, owner v = B.base :=
    fun B hB v hv => computeOwner_apply h hB hv
  have hpairs_mem : ∀ u v : Fin N, (u, v) ∈ pairs := by
    intro u v
    exact List.mem_flatMap.mpr
      ⟨u, List.mem_finRange u, List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩
  -- Prove e1 is `some _`, hence e2 = some ε
  obtain ⟨B₁, hB1, B₂, hB2, hBne, hB1out, hB2out⟩ := h.exists_two_outer_of_unmatched hN hunm
  have hscan1 := scanPairEps_spec w st.label owner eff pairs none
  have hscan2 := scanInnerEps_spec st.label st.tops e1
  have he1_ne : e1 ≠ none := by
    intro hnone
    have hnot := (hscan1.2 hnone).2 B₁.base B₂.base (hpairs_mem B₁.base B₂.base)
    have hown_ne : owner B₁.base ≠ owner B₂.base := by
      rw [howner_eq B₁ hB1 B₁.base (h.tops_valid B₁ hB1).base_mem_verts,
        howner_eq B₂ hB2 B₂.base (h.tops_valid B₂ hB2).base_mem_verts]
      intro hEq; exact hBne (h.eq_of_base_eq hB1 hB2 hEq)
    exact hnot.2 ⟨hB1out, hB2out, hown_ne⟩
  have he2_ne : e2 ≠ none := fun hnone => he1_ne (hscan2.2 hnone)
  obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.mp he2_ne
  have hε_eq : ε = m := by simp [hε_def, hm]
  obtain ⟨hsrc2, hle_e1, hin_le⟩ := hscan2.1 m hm
  obtain ⟨m₁, hm₁⟩ := Option.ne_none_iff_exists'.mp he1_ne
  obtain ⟨hsrc1, _, hof_le1, hoo_le1⟩ := hscan1.1 m₁ hm₁
  have hm_le_m1 : m ≤ m₁ := hle_e1 m₁ hm₁
  have hε_of : ∀ u v, st.label u = .outer → st.label v = .free →
      ε ≤ w u v - (eff u + eff v) := fun u v hu hv =>
    hε_eq ▸ le_trans hm_le_m1 (hof_le1 u v (hpairs_mem u v) hu hv)
  have hε_oo : ∀ u v, st.label u = .outer → st.label v = .outer → owner u ≠ owner v →
      ε ≤ (w u v - (eff u + eff v)) / 2 := fun u v hu hv hne =>
    hε_eq ▸ le_trans hm_le_m1 (hoo_le1 u v (hpairs_mem u v) hu hv hne)
  have hε_in : ∀ z subs links, Blossom.node z subs links ∈ st.tops →
      st.label (Blossom.node z subs links).base = .inner → ε ≤ z := fun z subs links hmem hli =>
    hε_eq ▸ hin_le z subs links hmem hli
  -- Prove 0 ≤ ε
  have hε_nonneg : 0 ≤ ε := by
    rw [hε_eq]
    rcases hsrc2 with heq1 | ⟨z, subs, links, hmem, _, rfl⟩
    · rw [hm₁] at heq1; injection heq1 with heq1; subst heq1
      rcases hsrc1 with h0 | ⟨u, v, _, hu, hv, rfl⟩ | ⟨u, v, _, hu, hv, hne, rfl⟩
      · simp at h0
      · obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
        obtain ⟨Bv, hBv, hvB⟩ := h.exists_owner v
        have hBne' : Bu ≠ Bv := by
          intro hEq; subst hEq
          have := (h.label_uniform Bu hBu u huB).trans (h.label_uniform Bu hBu v hvB).symm
          rw [hu, hv] at this; cases this
        have hune : u ≠ v := fun hEq => hBne' (h.eq_of_mem_verts hBu hBv huB (hEq ▸ hvB))
        have hfeas := h.dual_feas u v hune
        rw [h.dualLHS_eq_effY_of_ne_top hBu hBv hBne' huB hvB, ← heff_eq u, ← heff_eq v] at hfeas
        linarith
      · obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
        obtain ⟨Bv, hBv, hvB⟩ := h.exists_owner v
        have hBne' : Bu ≠ Bv := by
          intro hEq; subst hEq
          rw [howner_eq Bu hBu u huB, howner_eq Bu hBu v hvB] at hne
          exact hne rfl
        have hune : u ≠ v := fun hEq => hBne' (h.eq_of_mem_verts hBu hBv huB (hEq ▸ hvB))
        have hfeas := h.dual_feas u v hune
        rw [h.dualLHS_eq_effY_of_ne_top hBu hBv hBne' huB hvB, ← heff_eq u, ← heff_eq v] at hfeas
        linarith
    · cases h.tops_valid _ hmem with
      | node hz _ _ _ _ _ _ _ => exact hz
  -- Characterize st' via applyDualShift_spec
  classical
  have hshift := applyDualShift_spec ε st.label st.tops st.y h.nodup_verts
  set st' : BlossomState N := (dualUpdateOp w st).ret with hst'_def
  have hst'_fields : st'.tops = st.tops.map (shiftBlossom ε st.label) ∧
      (∀ x, (Blossom.leaf x ∈ st.tops → st'.y x = st.y x + labelSign (st.label x) * ε) ∧
        (Blossom.leaf x ∉ st.tops → st'.y x = st.y x)) ∧
      st'.topMatches = st.topMatches ∧ st'.label = st.label ∧
      st'.parent = st.parent ∧ st'.depth = st.depth := by
    simp only [hst'_def, dualUpdateOp, TimeM.ret_bind, TimeM.ret_pure, ← howner_def, ← heff_def]
    exact ⟨hshift.1, hshift.2, trivial, trivial, trivial, trivial⟩
  obtain ⟨htops', hy', htm', hlbl', hpar', hdep'⟩ := hst'_fields
  -- Key formulas for dualLHS and effY on st'
  have hverts_eq : st'.tops.flatMap Blossom.verts = st.tops.flatMap Blossom.verts := by
    rw [htops', List.flatMap_map]
    congr 1; funext B; exact shiftBlossom_verts ε st.label B
  have hvalid' : ∀ B ∈ st'.tops, B.IsValid := by
    intro B hB
    rw [htops'] at hB
    obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hB
    cases hval0 : h.tops_valid B₀ hB₀ with
    | leaf v => exact Blossom.IsValid.leaf v
    | @node z subs links hz h3 hodd hlen hsub hnd hinc halign =>
      simp only [shiftBlossom]
      have hz' : 0 ≤ z + labelSign (st.label (Blossom.node z subs links).base) * ε := by
        cases hli : st.label (Blossom.node z subs links).base
        · simpa [labelSign] using hz
        · simp only [labelSign]; linarith
        · simp only [labelSign, neg_mul, one_mul]
          have := hε_in z subs links hB₀ hli
          linarith
      exact Blossom.IsValid.node hz' h3 hodd hlen hsub hnd hinc halign
  -- Effective potential shift: effY st'.y st'.allOddSets u = eff u + labelSign (st.label u) * ε
  have heff' : ∀ u : Fin N,
      effY st'.y st'.allOddSets u = effY st.y st.allOddSets u + labelSign (st.label u) * ε := by
    intro u
    obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
    have hsum_diff :
        ((st'.tops.flatMap Blossom.oddSets).map fun p => if u ∈ p.1 then p.2 else 0).sum -
        ((st.tops.flatMap Blossom.oddSets).map fun p => if u ∈ p.1 then p.2 else 0).sum =
        if Blossom.leaf u ∈ st.tops then 0 else labelSign (st.label u) * ε := by
      have hgen : ∀ L : List (Blossom N),
          (∀ B ∈ L, B.IsValid) → (L.flatMap Blossom.verts).Nodup →
          (∀ B ∈ L, ∀ v ∈ B.verts, st.label v = st.label B.base) →
          (((L.map (shiftBlossom ε st.label)).flatMap Blossom.oddSets).map
              fun p => if u ∈ p.1 then p.2 else 0).sum -
          ((L.flatMap Blossom.oddSets).map fun p => if u ∈ p.1 then p.2 else 0).sum =
          if u ∈ L.flatMap Blossom.verts ∧ Blossom.leaf u ∉ L then
            labelSign (st.label u) * ε
          else 0 := by
        intro L hval hnd hunif
        induction L with
        | nil => simp
        | cons B rest ihr =>
          simp only [List.flatMap_cons, List.nodup_append] at hnd
          have ih' := ihr (fun C hC => hval C (List.mem_cons_of_mem _ hC)) hnd.2.1
            (fun C hC => hunif C (List.mem_cons_of_mem _ hC))
          simp only [List.map_cons, List.flatMap_cons, List.map_append, List.sum_append]
          cases B with
          | leaf v =>
            simp only [shiftBlossom, Blossom.oddSets_leaf, List.map_nil, List.sum_nil,
              Blossom.verts_leaf, List.mem_append, List.mem_singleton]
            by_cases huv : u = v
            · subst huv
              have hnotr : u ∉ rest.flatMap Blossom.verts := fun hm =>
                hnd.2.2 u (by simp) u hm rfl
              simp only [hnotr, false_and, ↓reduceIte] at ih'
              simp only [true_or, List.mem_cons, true_and, not_true_eq_false, ↓reduceIte]
              linarith
            · have hne_leaf : Blossom.leaf u ≠ Blossom.leaf v := fun hEq => by
                injection hEq with hEq; exact huv hEq
              have hcond : ((u = v ∨ u ∈ rest.flatMap Blossom.verts) ∧
                  Blossom.leaf u ∉ Blossom.leaf v :: rest) ↔
                  (u ∈ rest.flatMap Blossom.verts ∧ Blossom.leaf u ∉ rest) := by
                simp [huv, hne_leaf]
              simp only [hcond]
              linarith
          | node z subs links =>
            have hvs : (shiftBlossom ε st.label (Blossom.node z subs links)).vertSet =
                (Blossom.node z subs links).vertSet := by
              ext x; simp [Blossom.mem_vertSet_iff, shiftBlossom_verts]
            simp only [shiftBlossom, Blossom.oddSets_node, List.map_cons, List.sum_cons]
            rw [show (Blossom.node (z + labelSign (st.label (Blossom.node z subs links).base) * ε)
              subs links).vertSet = (Blossom.node z subs links).vertSet from hvs]
            by_cases huB' : u ∈ (Blossom.node z subs links).verts
            · have hmemS : u ∈ (Blossom.node z subs links).vertSet :=
                Blossom.mem_vertSet_iff.mpr huB'
              have hnotr : u ∉ rest.flatMap Blossom.verts := fun hm =>
                hnd.2.2 u huB' u hm rfl
              have hnotleaf : Blossom.leaf u ∉ rest := fun hm =>
                hnotr (List.mem_flatMap.mpr ⟨Blossom.leaf u, hm, by simp⟩)
              have hlbl_eq : st.label (Blossom.node z subs links).base = st.label u :=
                (hunif (Blossom.node z subs links) (by simp) u huB').symm
              simp only [hnotr, false_and, ↓reduceIte] at ih'
              have hcond : (u ∈ (Blossom.node z subs links).verts ∨
                  u ∈ rest.flatMap Blossom.verts) ∧
                  Blossom.leaf u ∉ Blossom.node z subs links :: rest := by
                exact ⟨Or.inl huB', by simp [hnotleaf]⟩
              simp only [hmemS, List.mem_append, hcond, ↓reduceIte, hlbl_eq, not_false_eq_true,
                and_self]
              linarith
            · have hnotS : u ∉ (Blossom.node z subs links).vertSet := fun hm =>
                huB' (Blossom.mem_vertSet_iff.mp hm)
              have hcond : ((u ∈ (Blossom.node z subs links).verts ∨
                  u ∈ rest.flatMap Blossom.verts) ∧
                  Blossom.leaf u ∉ Blossom.node z subs links :: rest) ↔
                  (u ∈ rest.flatMap Blossom.verts ∧ Blossom.leaf u ∉ rest) := by
                constructor
                · rintro ⟨h1 | h1, h2⟩
                  · exact absurd h1 huB'
                  · exact ⟨h1, fun hm => h2 (List.mem_cons_of_mem _ hm)⟩
                · rintro ⟨h1, h2⟩
                  refine ⟨Or.inr h1, ?_⟩
                  intro hm
                  rcases List.mem_cons.mp hm with hEq | hr
                  · cases hEq
                  · exact h2 hr
              simp only [hnotS, List.mem_append, hcond, ↓reduceIte]
              linarith
      have hu_mem : u ∈ st.tops.flatMap Blossom.verts :=
        h.tops_partition.mem_iff.mpr (List.mem_finRange u)
      have hres := hgen st.tops h.tops_valid h.nodup_verts h.label_uniform
      rw [htops']
      by_cases hleaf : Blossom.leaf u ∈ st.tops
      · simp only [hu_mem, hleaf, not_true_eq_false, and_false, ↓reduceIte] at hres ⊢
        exact hres
      · simp only [hu_mem, hleaf, not_false_eq_true, and_self, ↓reduceIte] at hres ⊢
        exact hres
    by_cases hleaf : Blossom.leaf u ∈ st.tops
    · simp only [hleaf, ↓reduceIte] at hsum_diff
      have h1 := BlossomState.effY_allOddSets_congr_add (st₁ := st') (st₂ := st) (u := u)
        (a := labelSign (st.label u) * ε) (b := 0) ((hy' u).1 hleaf) (by linarith)
      linarith
    · simp only [hleaf, ↓reduceIte] at hsum_diff
      have h1 := BlossomState.effY_allOddSets_congr_add (st₁ := st') (st₂ := st) (u := u)
        (a := 0) (b := labelSign (st.label u) * ε) (by rw [(hy' u).2 hleaf]; ring) (by linarith)
      linarith
  -- Same-blossom dualLHS invariance!
  have hsame_dual : ∀ B ∈ st.tops, ∀ u ∈ B.verts, ∀ v ∈ B.verts, u ≠ v →
      dualLHS st'.y st'.allOddSets u v = dualLHS st.y st.allOddSets u v := by
    intro B hB u hu v hv hune
    have hnot_leaf : ∀ x ∈ B.verts, Blossom.leaf x ∉ st.tops := by
      intro x hx hleaf
      have hBeq := h.eq_of_mem_verts hB hleaf hx (by simp)
      subst hBeq
      simp only [Blossom.verts_leaf, List.mem_singleton] at hu hv
      exact hune (hu.trans hv.symm)
    have hyu : st'.y u = st.y u := (hy' u).2 (hnot_leaf u hu)
    have hyv : st'.y v = st.y v := (hy' v).2 (hnot_leaf v hv)
    apply BlossomState.dualLHS_allOddSets_congr hyu hyv
    rw [htops', List.flatMap_map]
    have hgen : ∀ L : List (Blossom N),
        (∀ C ∈ L, (u ∈ C.verts ∧ v ∈ C.verts) ∨ (u ∉ C.verts ∧ v ∉ C.verts)) →
        ((L.flatMap fun C => (shiftBlossom ε st.label C).oddSets).map
            fun p => if inCut p.1 u v then p.2 else 0).sum =
        ((L.flatMap Blossom.oddSets).map fun p => if inCut p.1 u v then p.2 else 0).sum := by
      intro L hsame
      induction L with
      | nil => simp
      | cons C rest ihr =>
        simp only [List.flatMap_cons, List.map_append, List.sum_append]
        rw [ihr (fun D hD => hsame D (List.mem_cons_of_mem _ hD))]
        congr 1
        cases C with
        | leaf a => rfl
        | node z subs links =>
          simp only [shiftBlossom, Blossom.oddSets_node, List.map_cons, List.sum_cons]
          have hvs : (Blossom.node (z + labelSign (st.label (Blossom.node z subs links).base) * ε)
              subs links).vertSet = (Blossom.node z subs links).vertSet := by
            ext x; simp [Blossom.mem_vertSet_iff]
          rw [hvs]
          have hcut0 : inCut (Blossom.node z subs links).vertSet u v = false := by
            rcases hsame (Blossom.node z subs links) (by simp) with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact inCut_eq_false_of_mem (Blossom.mem_vertSet_iff.mpr h1)
                (Blossom.mem_vertSet_iff.mpr h2)
            · exact inCut_eq_false_of_not_mem
                (fun hm => h1 (Blossom.mem_vertSet_iff.mp hm))
                (fun hm => h2 (Blossom.mem_vertSet_iff.mp hm))
          simp [hcut0]
    apply hgen st.tops
    intro C hC
    by_cases hCB : C = B
    · subst hCB; exact Or.inl ⟨hu, hv⟩
    · right
      exact ⟨fun hm => hCB (h.eq_of_mem_verts hC hB hm hu),
        fun hm => hCB (h.eq_of_mem_verts hC hB hm hv)⟩
  -- Distinct-blossom dualLHS shift!
  have hdiff_dual : ∀ B₁ ∈ st.tops, ∀ B₂ ∈ st.tops, B₁ ≠ B₂ →
      ∀ u ∈ B₁.verts, ∀ v ∈ B₂.verts,
      dualLHS st'.y st'.allOddSets u v =
        dualLHS st.y st.allOddSets u v +
          (labelSign (st.label u) + labelSign (st.label v)) * ε := by
    intro B₁ h1 B₂ h2 hne u hu v hv
    have hdisj' : ∀ p ∈ st'.allOddSets, ¬ (u ∈ p.1 ∧ v ∈ p.1) := by
      intro p hp ⟨hup, hvp⟩
      obtain ⟨C', hC', hpC'⟩ := List.mem_flatMap.mp hp
      rw [htops'] at hC'
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hC'
      have hsub := (hvalid' _ (htops' ▸ List.mem_map_of_mem hC)).oddSets_props p hpC' |>.2.2.2
      have huC : u ∈ C.verts := by
        have := Blossom.mem_vertSet_iff.mp (hsub hup)
        rwa [shiftBlossom_verts] at this
      have hvC : v ∈ C.verts := by
        have := Blossom.mem_vertSet_iff.mp (hsub hvp)
        rwa [shiftBlossom_verts] at this
      exact hne ((h.eq_of_mem_verts h1 hC hu huC).trans (h.eq_of_mem_verts hC h2 hvC hv))
    rw [dualLHS_eq_effY_add_effY st'.y st'.allOddSets hdisj', heff' u, heff' v,
      h.dualLHS_eq_effY_of_ne_top h1 h2 hne hu hv]
    ring
  -- Assemble BlossomInv w st'
  have hinv' : BlossomInv w st' := by
    refine ⟨hvalid', hverts_eq ▸ h.tops_partition, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- dual_feas
      intro u v hune
      obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
      obtain ⟨Bv, hBv, hvB⟩ := h.exists_owner v
      by_cases hBeq : Bu = Bv
      · subst hBeq
        rw [hsame_dual Bu hBu u huB v hvB hune]
        exact h.dual_feas u v hune
      · rw [hdiff_dual Bu hBu Bv hBv hBeq u huB v hvB]
        have hfeas0 := h.dual_feas u v hune
        have hown_ne : owner u ≠ owner v := by
          rw [howner_eq Bu hBu u huB, howner_eq Bv hBv v hvB]
          intro hEq; exact hBeq (h.eq_of_base_eq hBu hBv hEq)
        have hbase_lhs : dualLHS st.y st.allOddSets u v = eff u + eff v := by
          rw [h.dualLHS_eq_effY_of_ne_top hBu hBv hBeq huB hvB, heff_eq u, heff_eq v]
        cases hlu : st.label u <;> cases hlv : st.label v
        · simpa [labelSign] using hfeas0
        · have hle := hε_of v u hlv hlu
          rw [hsymm v u, add_comm (eff v) (eff u), ← hbase_lhs] at hle
          simp only [labelSign]; linarith
        · simp only [labelSign]; linarith
        · have hle := hε_of u v hlu hlv
          rw [← hbase_lhs] at hle
          simp only [labelSign]; linarith
        · have hle := hε_oo u v hlu hlv hown_ne
          rw [← hbase_lhs] at hle
          simp only [labelSign]; linarith
        · simp only [labelSign]; linarith
        · simp only [labelSign]; linarith
        · simp only [labelSign]; linarith
        · simp only [labelSign]; linarith
    · -- cycle_tight
      intro B' hB' e he
      rw [htops'] at hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      rw [shiftBlossom_cycleEdgesAll] at he
      have hvalB := h.tops_valid B hB
      have ⟨h1, h2⟩ := hvalB.mem_verts_of_mem_cycleEdgesAll he
      rw [hsame_dual B hB e.1 h1 e.2 h2 (hvalB.ne_of_mem_cycleEdgesAll he)]
      exact h.cycle_tight B hB e he
    · -- topMatches_nodup
      rw [htm']; exact h.topMatches_nodup
    · -- topMatches_bases
      intro e he
      rw [htm'] at he
      obtain ⟨⟨C₁, hC₁, he1⟩, ⟨C₂, hC₂, he2⟩⟩ := h.topMatches_bases e he
      exact ⟨⟨shiftBlossom ε st.label C₁, htops' ▸ List.mem_map_of_mem hC₁,
        by rw [shiftBlossom_base]; exact he1⟩,
        ⟨shiftBlossom ε st.label C₂, htops' ▸ List.mem_map_of_mem hC₂,
        by rw [shiftBlossom_base]; exact he2⟩⟩
    · -- topMatches_tight
      intro e he
      rw [htm'] at he
      obtain ⟨⟨C₁, hC₁, he1⟩, ⟨C₂, hC₂, he2⟩⟩ := h.topMatches_bases e he
      have hne12 : e.1 ≠ e.2 := by
        have hnd := h.topMatches_nodup
        generalize st.topMatches = M at hnd he
        induction M with
        | nil => simp at he
        | cons a rest ih =>
          simp only [endpoints, List.nodup_cons, List.mem_cons] at hnd
          rcases List.mem_cons.mp he with rfl | he'
          · intro hEq; exact hnd.1 (Or.inl hEq)
          · exact ih hnd.2.2 he'
      have hCne : C₁ ≠ C₂ := fun hEq =>
        hne12 ((he1.trans (congrArg Blossom.base hEq)).trans he2.symm)
      rw [hdiff_dual C₁ hC₁ C₂ hC₂ hCne e.1 (he1 ▸ (h.tops_valid C₁ hC₁).base_mem_verts)
        e.2 (he2 ▸ (h.tops_valid C₂ hC₂).base_mem_verts)]
      have hsign0 : labelSign (st.label e.1) + labelSign (st.label e.2) = 0 := by
        rcases h.match_label_compat e he with ⟨h1, h2⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;>
          simp [h1, h2, labelSign]
      rw [hsign0, zero_mul, add_zero]
      exact h.topMatches_tight e he
    · -- label_uniform
      intro B' hB' v hv
      rw [htops'] at hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      rw [shiftBlossom_verts] at hv
      rw [hlbl', shiftBlossom_base]
      exact h.label_uniform B hB v hv
    · -- free_spec
      intro B' hB' hfr
      rw [htops'] at hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      rw [hlbl', shiftBlossom_base] at hfr
      rw [hpar', htm', shiftBlossom_base]
      exact h.free_spec B hB hfr
    · -- outer_spec
      intro B' hB' hout
      rw [htops'] at hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      rw [hlbl', shiftBlossom_base] at hout
      rw [hpar', htm', hdep', shiftBlossom_base]
      rcases h.outer_spec B hB hout with hroot | ⟨p, Bp, hpar, hBp, hp, hli, hlt, hmem⟩
      · exact Or.inl hroot
      · exact Or.inr ⟨p, shiftBlossom ε st.label Bp, hpar, htops' ▸ List.mem_map_of_mem hBp,
          by rw [shiftBlossom_base]; exact hp,
          by rw [hlbl', shiftBlossom_base]; exact hli,
          by rw [shiftBlossom_base]; exact hlt, hmem⟩
    · -- inner_spec
      intro B' hB' hin
      rw [htops'] at hB'
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hB'
      rw [hlbl', shiftBlossom_base] at hin
      obtain ⟨hend, p, c, Bp, hpar, hc, hBp, hp, hlo, hlt, htight⟩ := h.inner_spec B hB hin
      refine ⟨by rw [htm', shiftBlossom_base]; exact hend,
        p, c, shiftBlossom ε st.label Bp,
        by rw [hpar', shiftBlossom_base]; exact hpar,
        by rw [shiftBlossom_verts]; exact hc,
        htops' ▸ List.mem_map_of_mem hBp,
        by rw [shiftBlossom_verts]; exact hp,
        by rw [hlbl', shiftBlossom_base]; exact hlo,
        by rw [hdep', shiftBlossom_base, shiftBlossom_base]; exact hlt, ?_⟩
      have hBne' : Bp ≠ B := by
        intro hEq; subst hEq; rw [hlo] at hin; cases hin
      rw [hdiff_dual Bp hBp B hB hBne' p hp c hc]
      rw [h.label_uniform Bp hBp p hp, h.label_uniform B hB c hc, hlo, hin]
      simp [labelSign, htight]
    · -- match_label_compat
      intro e he
      rw [htm'] at he
      rw [hlbl', hpar']
      exact h.match_label_compat e he
  -- Potential and unmatchedCount unchanged
  have hpot' : st'.potential = st.potential := by
    apply BlossomState.potential_eq_of_counts_eq (BlossomState.outerVertCount_eq_of_label_eq hlbl')
    apply BlossomState.nonOuterNodeCount_eq_of_sum_eq
    rw [hlbl', htops']
    have hfilt : ((st.tops.map (shiftBlossom ε st.label)).filter
        fun B => st.label B.base != .outer).map Blossom.nodeCount =
        (st.tops.filter fun B => st.label B.base != .outer).map Blossom.nodeCount := by
      induction st.tops with
      | nil => simp
      | cons B rest ihr =>
        simp only [List.map_cons, List.filter_cons, shiftBlossom_base]
        split <;> simp [shiftBlossom_nodeCount, ihr]
    rw [hfilt]
  have hunm' : st'.unmatchedCount = st.unmatchedCount :=
    BlossomState.unmatchedCount_eq_of_sub (by rw [htops', List.length_map, htm'])
  -- Actionable witness from hsrc2 / hsrc1
  have hact : HasActionable w st' := by
    rcases hsrc2 with heq1 | ⟨z, subs, links, hmem, hli, hmz⟩
    · rw [hm₁] at heq1; injection heq1 with heq1; subst heq1
      rcases hsrc1 with h0 | ⟨u, v, _, hu, hv, hmeq⟩ | ⟨u, v, _, hu, hv, hne, hmeq⟩
      · simp at h0
      · left
        obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
        obtain ⟨Bv, hBv, hvB⟩ := h.exists_owner v
        have hBne' : Bu ≠ Bv := by
          intro hEq; subst hEq
          have := (h.label_uniform Bu hBu u huB).trans (h.label_uniform Bu hBu v hvB).symm
          rw [hu, hv] at this; cases this
        refine ⟨u, v, hlbl' ▸ hu, hlbl' ▸ hv, ?_⟩
        rw [hdiff_dual Bu hBu Bv hBv hBne' u huB v hvB, hu, hv, hε_eq, hmeq]
        rw [h.dualLHS_eq_effY_of_ne_top hBu hBv hBne' huB hvB, ← heff_eq u, ← heff_eq v]
        simp [labelSign]
      · right; left
        obtain ⟨Bu, hBu, huB⟩ := h.exists_owner u
        obtain ⟨Bv, hBv, hvB⟩ := h.exists_owner v
        have hBne' : Bu ≠ Bv := by
          intro hEq; subst hEq
          rw [howner_eq Bu hBu u huB, howner_eq Bu hBu v hvB] at hne
          exact hne rfl
        have hshift_ne : shiftBlossom ε st.label Bu ≠ shiftBlossom ε st.label Bv := by
          intro hEq
          have := congrArg Blossom.base hEq
          rw [shiftBlossom_base, shiftBlossom_base] at this
          exact hBne' (h.eq_of_base_eq hBu hBv this)
        refine ⟨u, v, shiftBlossom ε st.label Bu, htops' ▸ List.mem_map_of_mem hBu,
          shiftBlossom ε st.label Bv, htops' ▸ List.mem_map_of_mem hBv, hshift_ne,
          by rw [shiftBlossom_verts]; exact huB, by rw [shiftBlossom_verts]; exact hvB,
          hlbl' ▸ hu, hlbl' ▸ hv, ?_⟩
        rw [hdiff_dual Bu hBu Bv hBv hBne' u huB v hvB, hu, hv, hε_eq, hmeq]
        rw [h.dualLHS_eq_effY_of_ne_top hBu hBv hBne' huB hvB, ← heff_eq u, ← heff_eq v]
        simp only [labelSign]
        ring
    · right; right
      have hmem' : shiftBlossom ε st.label (Blossom.node z subs links) ∈ st'.tops :=
        htops' ▸ List.mem_map_of_mem hmem
      simp only [shiftBlossom, hli, labelSign, neg_mul, one_mul, hε_eq, hmz,
        add_neg_cancel] at hmem'
      refine ⟨0, subs, links, hmem', ?_, rfl⟩
      rw [hlbl']
      have hbEq : (Blossom.node 0 subs links).base = (Blossom.node z subs links).base := by
        cases subs <;> rfl
      rw [hbEq]; exact hli
  exact ⟨hinv', hpot', hunm', hact⟩


/-! ### `O(N)` Grow operation -/

/-- `O(N)` Grow step: attach a `Free` blossom `B₂ ∋ v` as an `Inner` child of `Outer` `B₁ ∋ u`
via tight edge `(u, v)`, and attach `B₂`'s matched `Free` partner `B₃` as an `Outer` child of
`B₂`. -/
def growOp {N : ℕ} [NeZero N] (st : BlossomState N) (u v : Fin N) : TimeM ℕ (BlossomState N) := do
  let owner ← computeOwner st.tops
  let b₁ := owner u
  let b₂ := owner v
  let ob₂ ← findBlossomByBase b₂ st.tops
  let op₃ ← findPartner b₂ st.topMatches
  match ob₂, op₃ with
  | some B₂, some b₃ =>
      let ob₃ ← findBlossomByBase b₃ st.tops
      match ob₃ with
      | some B₃ =>
          let lbl₁ ← fillVerts B₂.verts .inner st.label
          let lbl₂ ← fillVerts B₃.verts .outer lbl₁
          let par' := fun x =>
            if x = b₂ then some (u, v)
            else if x = b₃ then some (b₂, b₃)
            else st.parent x
          let dep' := fun x =>
            if x = b₂ then st.depth b₁ + 1
            else if x = b₃ then st.depth b₁ + 2
            else st.depth x
          pure { st with label := lbl₂, parent := par', depth := dep' }
      | none => pure st
  | _, _ => pure st

theorem growOp_time_le {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
    (h : BlossomInv w st) (u v : Fin N) :
    (growOp st u v).time ≤ 7 * N := by
  have h1 := computeOwner_time_le st.tops
  have hlen : (st.tops.flatMap Blossom.verts).length = N := by
    rw [h.tops_partition.length_eq, List.length_finRange]
  have htops := h.tops_length_le
  have htm := h.two_mul_matches_le_tops
  have hfind_sub : ∀ (b : Fin N) (B : Blossom N),
      (findBlossomByBase b st.tops).ret = some B → B.verts.length ≤ N := by
    intro b B hres
    have hmem : B ∈ st.tops := findBlossomByBase_mem hres
    have hndB := (h.tops_valid B hmem).nodup_verts
    have hsp := hndB.subperm (fun x hx => List.mem_flatMap.mpr ⟨B, hmem, hx⟩)
    have := hsp.length_le
    omega
  simp only [growOp, TimeM.time_bind]
  have ht1 := findBlossomByBase_time_le ((computeOwner st.tops).ret v) st.tops
  have ht2 := findPartner_time_le ((computeOwner st.tops).ret v) st.topMatches
  cases h2 : (findBlossomByBase ((computeOwner st.tops).ret v) st.tops).ret with
  | none => simp only [TimeM.time_pure]; omega
  | some B₂ =>
    cases h3 : (findPartner ((computeOwner st.tops).ret v) st.topMatches).ret with
    | none => simp only [TimeM.time_pure]; omega
    | some b₃ =>
      simp only [TimeM.time_bind]
      have ht3 := findBlossomByBase_time_le b₃ st.tops
      cases h4 : (findBlossomByBase b₃ st.tops).ret with
      | none => simp only [TimeM.time_pure]; omega
      | some B₃ =>
        simp only [TimeM.time_bind, TimeM.time_pure, fillVerts_time]
        have hB2 := hfind_sub _ B₂ h2
        have hB3 := hfind_sub _ B₃ h4
        omega

/-- `growOp` preserves `BlossomInv` and `unmatchedCount`, and strictly decreases `st.potential`. -/
theorem growOp_spec {N : ℕ} [NeZero N] {w : Fin N → Fin N → ℝ} {st : BlossomState N}
    (h : BlossomInv w st) {u v : Fin N}
    (hu : st.label u = .outer) (hv : st.label v = .free)
    (htight : dualLHS st.y st.allOddSets u v = w u v) :
    let st' := (growOp st u v).ret
    BlossomInv w st' ∧
    st'.potential < st.potential ∧
    st'.unmatchedCount = st.unmatchedCount := by
  obtain ⟨B₁, hB1, hu1⟩ := h.exists_owner u
  obtain ⟨B₂, hB2, hv2⟩ := h.exists_owner v
  have hown_u : (computeOwner st.tops).ret u = B₁.base := computeOwner_apply h hB1 hu1
  have hown_v : (computeOwner st.tops).ret v = B₂.base := computeOwner_apply h hB2 hv2
  have hB1_out : st.label B₁.base = .outer := by rw [← h.label_uniform B₁ hB1 u hu1, hu]
  have hB2_free : st.label B₂.base = .free := by rw [← h.label_uniform B₂ hB2 v hv2, hv]
  have hB2_matched : B₂.base ∈ endpoints st.topMatches := (h.free_spec B₂ hB2 hB2_free).2
  have hfind2 : (findBlossomByBase B₂.base st.tops).ret = some B₂ :=
    findBlossomByBase_spec h.nodup_bases hB2 rfl
  obtain ⟨b₃, hpart3, hmem23⟩ := findPartner_spec hB2_matched
  have hB3_ex : ∃ B₃ ∈ st.tops, b₃ = B₃.base := by
    rcases hmem23 with hm | hm
    · exact (h.topMatches_bases _ hm).2
    · exact (h.topMatches_bases _ hm).1
  obtain ⟨B₃, hB3, hb3_eq⟩ := hB3_ex
  have hfind3 : (findBlossomByBase b₃ st.tops).ret = some B₃ :=
    findBlossomByBase_spec h.nodup_bases hB3 hb3_eq.symm
  have hB3_free : st.label B₃.base = .free := by
    rcases hmem23 with hm | hm
    · rcases h.match_label_compat _ hm with ⟨_, h2⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact hb3_eq ▸ h2
      · rw [hB2_free] at h1; cases h1
      · rw [hB2_free] at h1; cases h1
    · rcases h.match_label_compat _ hm with ⟨h1, _⟩ | ⟨_, h2, _⟩ | ⟨_, h2, _⟩
      · exact hb3_eq ▸ h1
      · rw [hB2_free] at h2; cases h2
      · rw [hB2_free] at h2; cases h2
  have hb23_ne : B₂.base ≠ b₃ := by
    obtain ⟨u', hu', hne'⟩ := h.partner_of_mem_endpoints hB2_matched
    have := h.unique_partner hmem23 hu'
    subst this; exact hne'.symm
  have hB23_ne : B₂ ≠ B₃ := fun hEq => hb23_ne (by rw [hb3_eq, hEq])
  have hB12_ne : B₁ ≠ B₂ := fun hEq => by rw [hEq, hB2_free] at hB1_out; cases hB1_out
  have hB13_ne : B₁ ≠ B₃ := fun hEq => by rw [hEq, hB3_free] at hB1_out; cases hB1_out
  set st' := (growOp st u v).ret with hst'_def
  have hst'_eq :
      st'.y = st.y ∧ st'.tops = st.tops ∧ st'.topMatches = st.topMatches ∧
      (∀ x, st'.label x = if x ∈ B₃.verts then .outer else if x ∈ B₂.verts then .inner
        else st.label x) ∧
      (∀ x, st'.parent x = if x = B₂.base then some (u, v) else if x = b₃ then some (B₂.base, b₃)
        else st.parent x) ∧
      (∀ x, st'.depth x = if x = B₂.base then st.depth B₁.base + 1
        else if x = b₃ then st.depth B₁.base + 2 else st.depth x) := by
    simp only [hst'_def, growOp, TimeM.ret_bind, hown_u, hown_v, hfind2, hpart3, hfind3,
      TimeM.ret_pure]
    refine ⟨trivial, trivial, trivial, fun x => ?_, fun _ => trivial, fun _ => trivial⟩
    rw [fillVerts_apply, fillVerts_apply]
  obtain ⟨hy', htops', htm', hlbl', hpar', hdep'⟩ := hst'_eq
  have hdisj23 : ∀ x, x ∈ B₂.verts → x ∉ B₃.verts := fun x hx2 hx3 =>
    hB23_ne (h.eq_of_mem_verts hB2 hB3 hx2 hx3)
  have hlbl_B2 : st'.label B₂.base = .inner := by
    simp only [hlbl', hdisj23 _ (h.tops_valid B₂ hB2).base_mem_verts,
      (h.tops_valid B₂ hB2).base_mem_verts, ↓reduceIte]
  have hlbl_B3 : st'.label B₃.base = .outer := by
    simp only [hlbl', (h.tops_valid B₃ hB3).base_mem_verts, ↓reduceIte]
  have hlbl_other : ∀ C ∈ st.tops, C ≠ B₂ → C ≠ B₃ → ∀ x ∈ C.verts, st'.label x = st.label x := by
    intro C hC hne2 hne3 x hx
    have hn3 : x ∉ B₃.verts := fun hm => hne3 (h.eq_of_mem_verts hC hB3 hx hm)
    have hn2 : x ∉ B₂.verts := fun hm => hne2 (h.eq_of_mem_verts hC hB2 hx hm)
    simp only [hlbl', hn3, hn2, ↓reduceIte]
  have hdep_B1 : st'.depth B₁.base = st.depth B₁.base := by
    have hne12 : B₁.base ≠ B₂.base := fun hEq => hB12_ne (h.eq_of_base_eq hB1 hB2 hEq)
    have hne13 : B₁.base ≠ b₃ := fun hEq => hB13_ne (h.eq_of_base_eq hB1 hB3 (hEq.trans hb3_eq))
    simp only [hdep', hne12, hne13, ↓reduceIte]
  have hallOdd' : st'.allOddSets = st.allOddSets := BlossomState.allOddSets_eq_of_tops_eq htops'
  have hinv' : BlossomInv w st' := by
    refine ⟨htops' ▸ h.tops_valid, htops' ▸ h.tops_partition,
      by rw [hallOdd', hy']; exact h.dual_feas,
      by rw [hallOdd', hy', htops']; exact h.cycle_tight,
      htm' ▸ h.topMatches_nodup, by rw [htm', htops']; exact h.topMatches_bases,
      by rw [hallOdd', hy', htm']; exact h.topMatches_tight,
      ?_, ?_, ?_, ?_, ?_⟩
    · -- label_uniform
      intro C hC x hx
      rw [htops'] at hC
      by_cases hC3 : C = B₃
      · subst hC3; rw [hlbl_B3, hlbl' x]; simp only [hx, ↓reduceIte]
      · by_cases hC2 : C = B₂
        · subst hC2; rw [hlbl_B2, hlbl' x]; simp only [hdisj23 x hx, hx, ↓reduceIte]
        · rw [hlbl_other C hC hC2 hC3 x hx, hlbl_other C hC hC2 hC3 C.base
            (h.tops_valid C hC).base_mem_verts]
          exact h.label_uniform C hC x hx
    · -- free_spec
      intro C hC hfr
      rw [htops'] at hC
      have hne3 : C ≠ B₃ := fun hEq => by subst hEq; rw [hlbl_B3] at hfr; cases hfr
      have hne2 : C ≠ B₂ := fun hEq => by subst hEq; rw [hlbl_B2] at hfr; cases hfr
      have hfr0 : st.label C.base = .free := by
        rwa [hlbl_other C hC hne2 hne3 C.base (h.tops_valid C hC).base_mem_verts] at hfr
      have hnb2 : C.base ≠ B₂.base := fun hEq => hne2 (h.eq_of_base_eq hC hB2 hEq)
      have hnb3 : C.base ≠ b₃ := fun hEq => hne3 (h.eq_of_base_eq hC hB3 (hEq.trans hb3_eq))
      simp only [hpar', hnb2, hnb3, ↓reduceIte, htm']
      exact h.free_spec C hC hfr0
    · -- outer_spec
      intro C hC hout
      rw [htops'] at hC
      by_cases hC3 : C = B₃
      · subst hC3
        right
        have hnb23 : C.base ≠ B₂.base := by rw [← hb3_eq]; exact hb23_ne.symm
        refine ⟨B₂.base, B₂, ?_, htops' ▸ hB2, rfl, hlbl_B2, ?_, ?_⟩
        · rw [hpar' C.base, ← hb3_eq]; simp only [hb23_ne.symm, ↓reduceIte]
        · rw [hdep' B₂.base, hdep' C.base, ← hb3_eq]; simp only [hb23_ne.symm, ↓reduceIte]; omega
        · rw [htm', ← hb3_eq]; exact hmem23
      · have hne2 : C ≠ B₂ := fun hEq => by subst hEq; rw [hlbl_B2] at hout; cases hout
        have hout0 : st.label C.base = .outer := by
          rwa [hlbl_other C hC hne2 hC3 C.base (h.tops_valid C hC).base_mem_verts] at hout
        have hnb2 : C.base ≠ B₂.base := fun hEq => hne2 (h.eq_of_base_eq hC hB2 hEq)
        have hnb3 : C.base ≠ b₃ := fun hEq => hC3 (h.eq_of_base_eq hC hB3 (hEq.trans hb3_eq))
        simp only [hpar', hnb2, hnb3, ↓reduceIte, htm', hdep']
        rcases h.outer_spec C hC hout0 with hroot | ⟨p, Bp, hpar, hBp, hp, hli, hlt, hmem⟩
        · exact Or.inl hroot
        · have hBp2 : Bp ≠ B₂ := fun hEq => by subst hEq; rw [hB2_free] at hli; cases hli
          have hBp3 : Bp ≠ B₃ := fun hEq => by subst hEq; rw [hB3_free] at hli; cases hli
          have hBpb2 : Bp.base ≠ B₂.base := fun hEq => hBp2 (h.eq_of_base_eq hBp hB2 hEq)
          have hBpb3 : Bp.base ≠ b₃ := fun hEq => hBp3 (h.eq_of_base_eq hBp hB3 (hEq.trans hb3_eq))
          refine Or.inr ⟨p, Bp, hpar, htops' ▸ hBp, hp, ?_, ?_, hmem⟩
          · rw [hlbl_other Bp hBp hBp2 hBp3 Bp.base (h.tops_valid Bp hBp).base_mem_verts]; exact hli
          · simp only [hBpb2, hBpb3, ↓reduceIte]; exact hlt
    · -- inner_spec
      intro C hC hin
      rw [htops'] at hC
      by_cases hC2 : C = B₂
      · subst hC2
        refine ⟨htm' ▸ hB2_matched, u, v, B₁, ?_, hv2, htops' ▸ hB1, hu1, ?_, ?_, ?_⟩
        · simp only [hpar', ↓reduceIte]
        · rw [hlbl_other B₁ hB1 hB12_ne hB13_ne B₁.base (h.tops_valid B₁ hB1).base_mem_verts]
          exact hB1_out
        · rw [hdep_B1]; simp only [hdep', ↓reduceIte]; omega
        · rwa [hallOdd', hy']
      · have hne3 : C ≠ B₃ := fun hEq => by subst hEq; rw [hlbl_B3] at hin; cases hin
        have hin0 : st.label C.base = .inner := by
          rwa [hlbl_other C hC hC2 hne3 C.base (h.tops_valid C hC).base_mem_verts] at hin
        have hnb2 : C.base ≠ B₂.base := fun hEq => hC2 (h.eq_of_base_eq hC hB2 hEq)
        have hnb3 : C.base ≠ b₃ := fun hEq => hne3 (h.eq_of_base_eq hC hB3 (hEq.trans hb3_eq))
        obtain ⟨hend, p, c, Bp, hpar, hc, hBp, hp, hlo, hlt, ht⟩ := h.inner_spec C hC hin0
        have hBp2 : Bp ≠ B₂ := fun hEq => by subst hEq; rw [hB2_free] at hlo; cases hlo
        have hBp3 : Bp ≠ B₃ := fun hEq => by subst hEq; rw [hB3_free] at hlo; cases hlo
        have hBpb2 : Bp.base ≠ B₂.base := fun hEq => hBp2 (h.eq_of_base_eq hBp hB2 hEq)
        have hBpb3 : Bp.base ≠ b₃ := fun hEq => hBp3 (h.eq_of_base_eq hBp hB3 (hEq.trans hb3_eq))
        refine ⟨htm' ▸ hend, p, c, Bp,
          by simp only [hpar', hnb2, hnb3, ↓reduceIte]; exact hpar,
          hc, htops' ▸ hBp, hp,
          by
            rw [hlbl_other Bp hBp hBp2 hBp3 Bp.base (h.tops_valid Bp hBp).base_mem_verts]
            exact hlo,
          by simp only [hdep', hBpb2, hBpb3, hnb2, hnb3, ↓reduceIte]; exact hlt,
          by rwa [hallOdd', hy']⟩
    · -- match_label_compat
      intro e he
      rw [htm'] at he
      obtain ⟨⟨C₁, hC₁, he1⟩, ⟨C₂, hC₂, he2⟩⟩ := h.topMatches_bases e he
      by_cases h12 : e.1 = B₂.base
      · have h23 : e.2 = b₃ := h.unique_partner (Or.inl (h12 ▸ he)) hmem23
        right; left
        refine ⟨by rw [h12, hlbl_B2], by rw [h23, hb3_eq, hlbl_B3], ?_⟩
        simp only [hpar', h23, hb23_ne.symm, h12, ↓reduceIte]
      · by_cases h22 : e.2 = B₂.base
        · have h13 : e.1 = b₃ := h.unique_partner (Or.inr (h22 ▸ he)) hmem23
          right; right
          refine ⟨by rw [h13, hb3_eq, hlbl_B3], by rw [h22, hlbl_B2], ?_⟩
          simp only [hpar', h13, hb23_ne.symm, h22, ↓reduceIte]
        · have h13 : e.1 ≠ b₃ := fun hEq =>
            h22 (h.unique_partner (Or.inl (hEq ▸ he)) (memUndir_comm.mp hmem23))
          have h23 : e.2 ≠ b₃ := fun hEq =>
            h12 (h.unique_partner (Or.inr (hEq ▸ he)) (memUndir_comm.mp hmem23))
          have hC1_2 : C₁ ≠ B₂ := fun hEq => h12 (he1.trans (congrArg Blossom.base hEq))
          have hC1_3 : C₁ ≠ B₃ := fun hEq =>
            h13 ((he1.trans (congrArg Blossom.base hEq)).trans hb3_eq.symm)
          have hC2_2 : C₂ ≠ B₂ := fun hEq => h22 (he2.trans (congrArg Blossom.base hEq))
          have hC2_3 : C₂ ≠ B₃ := fun hEq =>
            h23 ((he2.trans (congrArg Blossom.base hEq)).trans hb3_eq.symm)
          have hl1 := hlbl_other C₁ hC₁ hC1_2 hC1_3 C₁.base (h.tops_valid C₁ hC₁).base_mem_verts
          have hl2 := hlbl_other C₂ hC₂ hC2_2 hC2_3 C₂.base (h.tops_valid C₂ hC₂).base_mem_verts
          rw [he1, hl1, ← he1, he2, hl2, ← he2]
          simp only [hpar', h12, h13, h22, h23, ↓reduceIte]
          exact h.match_label_compat e he
  -- Potential strictly decreases!
  have hpot_lt : st'.potential < st.potential := by
    have houter_gt : st.outerVertCount < st'.outerVertCount := by
      refine BlossomState.outerVertCount_lt (fun x hx_out => ?_)
        (by rw [hB3_free]; decide) hlbl_B3
      obtain ⟨Cx, hCx, hxC⟩ := h.exists_owner x
      have hCx2 : Cx ≠ B₂ := fun hEq => by
        have := h.label_uniform Cx hCx x hxC
        rw [hEq, hB2_free] at this; rw [this] at hx_out; cases hx_out
      have hCx3 : Cx ≠ B₃ := fun hEq => by
        have := h.label_uniform Cx hCx x hxC
        rw [hEq, hB3_free] at this; rw [this] at hx_out; cases hx_out
      rw [hlbl_other Cx hCx hCx2 hCx3 x hxC, hx_out]
    have hnon_le : st'.nonOuterNodeCount ≤ st.nonOuterNodeCount := by
      apply BlossomState.nonOuterNodeCount_le_of_sum_le
      rw [htops']
      have hle_filt : ∀ (L : List (Blossom N)), (∀ C ∈ L, C ∈ st.tops) →
          ((L.filter fun B => st'.label B.base != .outer).map Blossom.nodeCount).sum ≤
          ((L.filter fun B => st.label B.base != .outer).map Blossom.nodeCount).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons C rest ihr =>
          have hC := hL C (by simp)
          have hrest := ihr (fun D hD => hL D (List.mem_cons_of_mem _ hD))
          simp only [List.filter_cons]
          by_cases hC3 : C = B₃
          · subst hC3; simp [hlbl_B3, hB3_free]; omega
          · by_cases hC2 : C = B₂
            · subst hC2; simp [hlbl_B2, hB2_free]; omega
            · rw [hlbl_other C hC hC2 hC3 C.base (h.tops_valid C hC).base_mem_verts]
              split <;> simp <;> omega
      exact hle_filt st.tops (fun _ hC => hC)
    exact BlossomState.potential_lt_of_outer_lt houter_gt hnon_le
  have hunm' : st'.unmatchedCount = st.unmatchedCount :=
    BlossomState.unmatchedCount_eq_of_sub (by rw [htops', htm'])
  exact ⟨hinv', hpot_lt, hunm'⟩

end Papers.arxiv_2407_08392
