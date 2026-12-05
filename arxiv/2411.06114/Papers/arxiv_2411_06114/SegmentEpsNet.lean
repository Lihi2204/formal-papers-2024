module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.RealRAM
public import Papers.arxiv_2411_06114.DiscrepancyHalving
public import Papers.arxiv_2411_06114.CellSampling
public import Papers.arxiv_2411_06114.SegmentEpsApprox

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Real-RAM Segment `(1 / c')`-Nets via Greedy Hitting Sets

Combines `rEpsApproxSegments` (`SegmentEpsApprox.lean`) and `rCellSamples` (`CellSampling.lean`)
with a deterministic constant-size greedy hitting set to produce a `(1 / c')`-net `rEpsNetSegments`
of size `O_d(c' log c')` in `O_d(|H|^{d+1} + 1)` real-RAM operations.

## Main definitions

- `epsNetSizeBound`: explicit `O_d(c' log c')` net cardinality bound.
- `epsNetStepConst`: explicit preprocessing step-count constant.
- `rEpsNetSegments`: deterministic `(1 / c')`-net algorithm for all segment-crossing ranges.

## Main results

- `ramEval_rEpsNetSegments_subset`: every returned hyperplane belongs to `H`.
- `ramEval_rEpsNetSegments_length_le`: net cardinality `≤ epsNetSizeBound d c'`.
- `ramEval_rEpsNetSegments_net`: every segment avoided by the net is crossed by `≤ |H| / c'`
  hyperplanes of `H`.
- `ramSteps_rEpsNetSegments_le`: step count `≤ epsNetStepConst d c' * (|H|^{d+1} + 1)`.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Constant-Size Greedy Hitting Set -/

/-- Count how many pairs in `heavy` are strictly crossed by `h`, in `RealRAM`. -/
private def rHitCount {d : ℕ} (h : AffineFunc d) (heavy : List (Point d × Point d)) :
    RealRAM ℕ :=
  rFoldl (fun acc xy => do
    let cr ← rStrictlyCrosses h xy.1 xy.2
    pure (if cr then acc + 1 else acc)) 0 heavy

private lemma ramSteps_rHitCount_le {d : ℕ} (h : AffineFunc d) (heavy : List (Point d × Point d)) :
    ramSteps (rHitCount h heavy) ≤ heavy.length * (4 * d + 4) := by
  unfold rHitCount
  apply ramSteps_rFoldl_le
  intro acc xy
  simp only [ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rStrictlyCrosses]
  exact le_rfl

private lemma ramEval_rHitCount {d : ℕ} (h : AffineFunc d) (heavy : List (Point d × Point d)) :
    ramEval (rHitCount h heavy) =
      (heavy.filter (fun xy =>
        by classical exact decide (strictlyCrosses h xy.1 xy.2))).length := by
  classical
  unfold rHitCount
  rw [ramEval_rFoldl]
  have hfn : (fun acc (xy : Point d × Point d) => ramEval (do
      let cr ← rStrictlyCrosses h xy.1 xy.2
      pure (if cr then acc + 1 else acc))) =
      (fun acc xy => if decide (strictlyCrosses h xy.1 xy.2) then acc + 1 else acc) := by
    funext acc xy
    simp only [ramEval_bind, ramEval_pure]
    have hcr : ramEval (rStrictlyCrosses h xy.1 xy.2) = decide (strictlyCrosses h xy.1 xy.2) := by
      rw [Bool.eq_iff_iff, ramEval_rStrictlyCrosses, decide_eq_true_eq]
    rw [hcr]
  rw [hfn]
  have hgen : ∀ (acc : ℕ) (ls : List (Point d × Point d)),
      ls.foldl (fun a xy => if decide (strictlyCrosses h xy.1 xy.2) then a + 1 else a) acc =
        acc + (ls.filter (fun xy => decide (strictlyCrosses h xy.1 xy.2))).length := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp
    | cons xy rest ih =>
      simp only [List.foldl_cons, List.filter_cons]
      by_cases hcr : decide (strictlyCrosses h xy.1 xy.2) = true
      · simp only [hcr, ↓reduceIte, List.length_cons]
        rw [ih (acc + 1)]
        omega
      · simp only [hcr, Bool.false_eq_true, ↓reduceIte]
        rw [ih acc]
  simpa using hgen 0 heavy

/-- Pick `h* ∈ A` maximizing `rHitCount h* heavy` (returns `none` iff `A = []`). -/
private def rBestHitter {d : ℕ} (A : List (AffineFunc d)) (heavy : List (Point d × Point d)) :
    RealRAM (Option (AffineFunc d × ℕ)) :=
  rFoldl (fun best h => do
    let cnt ← rHitCount h heavy
    match best with
    | none => pure (some (h, cnt))
    | some (hBest, cBest) =>
      if cBest < cnt then pure (some (h, cnt)) else pure (some (hBest, cBest))) none A

private lemma ramSteps_rBestHitter_le {d : ℕ} (A : List (AffineFunc d))
    (heavy : List (Point d × Point d)) :
    ramSteps (rBestHitter A heavy) ≤ A.length * (heavy.length * (4 * d + 4)) := by
  unfold rBestHitter
  apply ramSteps_rFoldl_le
  intro best h
  simp only [ramSteps_bind]
  have h1 := ramSteps_rHitCount_le h heavy
  rcases best with _ | ⟨hBest, cBest⟩
  · simp only [ramSteps_pure, add_zero]; exact h1
  · dsimp only
    split_ifs <;> simp only [ramSteps_pure, add_zero] <;> exact h1

private lemma ramEval_rBestHitter_spec {d : ℕ} {A : List (AffineFunc d)} (hA : A ≠ [])
    (heavy : List (Point d × Point d)) :
    ∃ hStar ∈ A,
      ramEval (rBestHitter A heavy) = some (hStar, ramEval (rHitCount hStar heavy)) ∧
      ∀ h ∈ A, ramEval (rHitCount h heavy) ≤ ramEval (rHitCount hStar heavy) := by
  unfold rBestHitter
  rw [ramEval_rFoldl]
  have hgen : ∀ (ls : List (AffineFunc d)) (init : Option (AffineFunc d × ℕ)),
      (∀ hb cb, init = some (hb, cb) → hb ∈ A ∧ cb = ramEval (rHitCount hb heavy)) →
      (∀ h ∈ ls, h ∈ A) →
      (init.isSome ∨ ls ≠ []) →
      ∃ hStar ∈ A,
        ls.foldl (fun best h => ramEval (do
          let cnt ← rHitCount h heavy
          match best with
          | none => pure (some (h, cnt))
          | some (hBest, cBest) =>
            if cBest < cnt then pure (some (h, cnt)) else pure (some (hBest, cBest)))) init =
          some (hStar, ramEval (rHitCount hStar heavy)) ∧
        (∀ hb cb, init = some (hb, cb) → cb ≤ ramEval (rHitCount hStar heavy)) ∧
        (∀ h ∈ ls, ramEval (rHitCount h heavy) ≤ ramEval (rHitCount hStar heavy)) := by
    intro ls
    induction ls with
    | nil =>
      intro init hinit _ hne
      rcases init with _ | ⟨hBest, cBest⟩
      · simp at hne
      · obtain ⟨hm, hcnt⟩ := hinit hBest cBest rfl
        refine ⟨hBest, hm, ?_, fun hb cb h => ?_, fun _ h => absurd h List.not_mem_nil⟩
        · simp [hcnt]
        · injection h with hpair
          injection hpair with h1 h2
          subst h1; subst h2; exact le_of_eq hcnt
    | cons h rest ih =>
      intro init hinit hsub _
      simp only [List.foldl_cons]
      have hh_mem : h ∈ A := hsub h (List.mem_cons_self ..)
      set next := ramEval (do
        let cnt ← rHitCount h heavy
        match init with
        | none => pure (some (h, cnt))
        | some (hBest, cBest) =>
          if cBest < cnt then pure (some (h, cnt)) else pure (some (hBest, cBest)))
      have hnext_inv : ∀ hb cb, next = some (hb, cb) →
          hb ∈ A ∧ cb = ramEval (rHitCount hb heavy) := by
        intro hb cb hEq
        dsimp [next] at hEq
        simp only [ramEval_bind] at hEq
        rcases init with _ | ⟨hBest, cBest⟩
        · simp only [ramEval_pure, Option.some.injEq, Prod.mk.injEq] at hEq
          exact ⟨hEq.1 ▸ hh_mem, hEq.2.symm ▸ (hEq.1 ▸ rfl)⟩
        · obtain ⟨hp_mem, hp_cnt⟩ := hinit hBest cBest rfl
          dsimp only at hEq
          split_ifs at hEq
          · simp only [ramEval_pure, Option.some.injEq, Prod.mk.injEq] at hEq
            exact ⟨hEq.1 ▸ hh_mem, hEq.2.symm ▸ (hEq.1 ▸ rfl)⟩
          · simp only [ramEval_pure, Option.some.injEq, Prod.mk.injEq] at hEq
            exact ⟨hEq.1 ▸ hp_mem, hEq.2.symm ▸ (hEq.1 ▸ hp_cnt)⟩
      have hnext_some : next.isSome := by
        dsimp [next]; simp only [ramEval_bind]
        rcases init with _ | ⟨hBest, cBest⟩
        · simp
        · dsimp only; split_ifs <;> simp
      obtain ⟨hStar, hhStar_mem, hfold, hge_next, hge_rest⟩ :=
        ih next hnext_inv (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) (Or.inl hnext_some)
      refine ⟨hStar, hhStar_mem, hfold, ?_, ?_⟩
      · intro hb cb hEq
        subst hEq
        have hnext_eq : next = if cb < ramEval (rHitCount h heavy) then
            some (h, ramEval (rHitCount h heavy)) else some (hb, cb) := by
          dsimp [next]; simp only [ramEval_bind]; split_ifs <;> simp
        split_ifs at hnext_eq with hlt
        · exact le_trans (le_of_lt hlt) (hge_next h _ hnext_eq)
        · exact hge_next hb cb hnext_eq
      · intro x hx
        rw [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · rcases init with _ | ⟨hBest, cBest⟩
          · have hnext_eq : next = some (x, ramEval (rHitCount x heavy)) := by
              dsimp [next]; simp
            exact hge_next x _ hnext_eq
          · have hnext_eq : next = if cBest < ramEval (rHitCount x heavy) then
                some (x, ramEval (rHitCount x heavy)) else some (hBest, cBest) := by
              dsimp [next]; simp only [ramEval_bind]; split_ifs <;> simp
            split_ifs at hnext_eq with hlt
            · exact hge_next x _ hnext_eq
            · exact le_trans (not_lt.mp hlt) (hge_next hBest cBest hnext_eq)
        · exact hge_rest x hmem
  obtain ⟨hStar, hhStar, hfold, _, hmax⟩ :=
    hgen A none (fun _ _ h => by cases h) (fun _ h => h) (Or.inr hA)
  exact ⟨hStar, hhStar, hfold, hmax⟩

/-- Filter `heavy` to pairs NOT strictly crossed by `h`, in `RealRAM`. -/
private def rFilterUncovered {d : ℕ} (h : AffineFunc d) (heavy : List (Point d × Point d)) :
    RealRAM (List (Point d × Point d)) :=
  rFoldl (fun acc xy => do
    let cr ← rStrictlyCrosses h xy.1 xy.2
    pure (if cr then acc else xy :: acc)) [] heavy

private lemma ramSteps_rFilterUncovered_le {d : ℕ} (h : AffineFunc d)
    (heavy : List (Point d × Point d)) :
    ramSteps (rFilterUncovered h heavy) ≤ heavy.length * (4 * d + 4) := by
  unfold rFilterUncovered
  apply ramSteps_rFoldl_le
  intro acc xy
  simp only [ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rStrictlyCrosses]
  exact le_rfl

private lemma ramEval_rFilterUncovered_spec {d : ℕ} (h : AffineFunc d)
    (heavy : List (Point d × Point d)) :
    let rem := ramEval (rFilterUncovered h heavy)
    rem.length + ramEval (rHitCount h heavy) = heavy.length ∧
    ∀ xy : Point d × Point d, xy ∈ rem ↔ xy ∈ heavy ∧ ¬ strictlyCrosses h xy.1 xy.2 := by
  classical
  dsimp only
  rw [ramEval_rHitCount]
  unfold rFilterUncovered
  rw [ramEval_rFoldl]
  have hfn : (fun acc (xy : Point d × Point d) => ramEval (do
      let cr ← rStrictlyCrosses h xy.1 xy.2
      pure (if cr then acc else xy :: acc))) =
      (fun acc xy => if decide (strictlyCrosses h xy.1 xy.2) then acc else xy :: acc) := by
    funext acc xy
    simp only [ramEval_bind, ramEval_pure]
    have hcr : ramEval (rStrictlyCrosses h xy.1 xy.2) = decide (strictlyCrosses h xy.1 xy.2) := by
      rw [Bool.eq_iff_iff, ramEval_rStrictlyCrosses, decide_eq_true_eq]
    rw [hcr]
  rw [hfn]
  have hgen : ∀ (acc ls : List (Point d × Point d)),
      let out := ls.foldl (fun a xy =>
        if decide (strictlyCrosses h xy.1 xy.2) then a else xy :: a) acc
      out.length + (ls.filter (fun xy => decide (strictlyCrosses h xy.1 xy.2))).length =
        acc.length + ls.length ∧
      ∀ xy, xy ∈ out ↔ xy ∈ acc ∨ (xy ∈ ls ∧ ¬ strictlyCrosses h xy.1 xy.2) := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp
    | cons x rest ih =>
      simp only [List.foldl_cons, List.filter_cons, List.length_cons]
      split_ifs with hx
      · obtain ⟨hlen, hmem⟩ := ih acc
        have hx' : strictlyCrosses h x.1 x.2 := of_decide_eq_true hx
        refine ⟨by simp at hlen ⊢; omega, fun xy => ?_⟩
        rw [hmem, List.mem_cons]
        constructor
        · rintro (ha | ⟨hr, hn⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hn⟩
        · rintro (ha | ⟨rfl | hr, hn⟩)
          · exact Or.inl ha
          · exact absurd hx' hn
          · exact Or.inr ⟨hr, hn⟩
      · obtain ⟨hlen, hmem⟩ := ih (x :: acc)
        have hx' : ¬ strictlyCrosses h x.1 x.2 := by
          intro hc; exact hx (decide_eq_true hc)
        refine ⟨by simp at hlen ⊢; omega, fun xy => ?_⟩
        rw [hmem, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | ha) | ⟨hr, hn⟩)
          · exact Or.inr ⟨Or.inl rfl, hx'⟩
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hn⟩
        · rintro (ha | ⟨rfl | hr, hn⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hr, hn⟩
  obtain ⟨hlen, hmem⟩ := hgen [] heavy
  simpa using And.intro hlen hmem

/-- Greedy hitting-set loop running at most `fuel` rounds on `heavy` using candidates from `A`. -/
private def rGreedyHitLoop {d : ℕ} (A : List (AffineFunc d)) :
    ℕ → List (Point d × Point d) → RealRAM (List (AffineFunc d))
  | 0, _ => pure []
  | fuel + 1, heavy =>
    if heavy.isEmpty then
      pure []
    else do
      let bestOpt ← rBestHitter A heavy
      match bestOpt with
      | none => pure []
      | some (hStar, _) =>
        let rem ← rFilterUncovered hStar heavy
        let rest ← rGreedyHitLoop A fuel rem
        pure (hStar :: rest)

private lemma ramSteps_rGreedyHitLoop_le {d : ℕ} (A : List (AffineFunc d)) :
    ∀ (fuel : ℕ) (heavy : List (Point d × Point d)),
      ramSteps (rGreedyHitLoop A fuel heavy) ≤
        fuel * ((A.length + 1) * (heavy.length * (4 * d + 4)))
  | 0, _ => by simp [rGreedyHitLoop]
  | fuel + 1, heavy => by
      simp only [rGreedyHitLoop]
      split_ifs
      · simp
      · simp only [ramSteps_bind]
        have h1 := ramSteps_rBestHitter_le A heavy
        cases ramEval (rBestHitter A heavy) with
        | none =>
          simp only [ramSteps_pure, add_zero]
          calc
            ramSteps (rBestHitter A heavy) ≤ A.length * (heavy.length * (4 * d + 4)) := h1
            _ ≤ 1 * ((A.length + 1) * (heavy.length * (4 * d + 4))) := by
                  rw [one_mul]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
            _ ≤ (fuel + 1) * ((A.length + 1) * (heavy.length * (4 * d + 4))) :=
                  Nat.mul_le_mul_right _ (Nat.succ_pos _)
        | some hc =>
          simp only [ramSteps_bind, ramSteps_pure, add_zero]
          have h2 := ramSteps_rFilterUncovered_le hc.1 heavy
          set rem := ramEval (rFilterUncovered hc.1 heavy)
          have hrem_le : rem.length ≤ heavy.length := by
            have hspec : rem.length + ramEval (rHitCount hc.1 heavy) = heavy.length :=
              (ramEval_rFilterUncovered_spec hc.1 heavy).1
            omega
          have h3 := ramSteps_rGreedyHitLoop_le A fuel rem
          have h3' : ramSteps (rGreedyHitLoop A fuel rem) ≤
              fuel * ((A.length + 1) * (heavy.length * (4 * d + 4))) :=
            le_trans h3 (Nat.mul_le_mul_left fuel
              (Nat.mul_le_mul_left (A.length + 1) (Nat.mul_le_mul_right _ hrem_le)))
          have heq : (fuel + 1) * ((A.length + 1) * (heavy.length * (4 * d + 4))) =
              A.length * (heavy.length * (4 * d + 4)) + heavy.length * (4 * d + 4) +
                fuel * ((A.length + 1) * (heavy.length * (4 * d + 4))) := by ring
          omega

private lemma ramEval_rGreedyHitLoop_length_subset {d : ℕ} (A : List (AffineFunc d)) :
    ∀ (fuel : ℕ) (heavy : List (Point d × Point d)),
      (ramEval (rGreedyHitLoop A fuel heavy)).length ≤ fuel ∧
      ∀ h ∈ ramEval (rGreedyHitLoop A fuel heavy), h ∈ A
  | 0, _ => by simp [rGreedyHitLoop]
  | fuel + 1, heavy => by
      simp only [rGreedyHitLoop]
      split_ifs
      · simp
      · simp only [ramEval_bind]
        by_cases hA : A = []
        · subst hA
          have hnone : ramEval (rBestHitter [] heavy) = none := by
            simp [rBestHitter, ramEval_rFoldl]
          rw [hnone]; simp
        · obtain ⟨hStar, hhStar, hbest, _⟩ := ramEval_rBestHitter_spec hA heavy
          rw [hbest]
          simp only [ramEval_bind, ramEval_pure, List.length_cons]
          obtain ⟨hlen, hsub⟩ :=
            ramEval_rGreedyHitLoop_length_subset A fuel (ramEval (rFilterUncovered hStar heavy))
          refine ⟨by omega, fun h hh => ?_⟩
          rw [List.mem_cons] at hh
          rcases hh with rfl | hrest
          · exact hhStar
          · exact hsub h hrest

private lemma double_count_hitCount {d : ℕ} (heavy : List (Point d × Point d)) :
    ∀ ls : List (AffineFunc d),
      (ls.map (fun h => ramEval (rHitCount h heavy))).sum =
        (heavy.map (fun xy => crossCount ls xy.1 xy.2)).sum
  | [] => by
      simp only [List.map_nil, List.sum_nil]
      induction heavy with
      | nil => simp
      | cons _ rest ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [crossCount_nil, zero_add]
        exact ih
  | h :: rest => by
      classical
      simp only [List.map_cons, List.sum_cons]
      have hsplit : (heavy.map (fun xy => crossCount (h :: rest) xy.1 xy.2)).sum =
          (heavy.filter (fun xy => decide (strictlyCrosses h xy.1 xy.2))).length +
            (heavy.map (fun xy => crossCount rest xy.1 xy.2)).sum := by
        induction heavy with
        | nil => simp
        | cons xy rs ihr =>
          simp only [List.map_cons, List.sum_cons, List.filter_cons]
          rw [ihr, crossCount_cons]
          by_cases hcr : strictlyCrosses h xy.1 xy.2
          · simp [hcr]; omega
          · simp [hcr]; omega
      rw [hsplit, ramEval_rHitCount, ← double_count_hitCount heavy rest]

/-- Double-counting lemma: if every pair in `heavy` is crossed by `> |A| / (2 c')` hyperplanes
in `A`, then the greedy maximum hitter crosses at least `heavy.length / (2 c')` pairs. -/
private lemma greedy_hits_ge_fraction {d : ℕ} {A : List (AffineFunc d)} (hA : A ≠ [])
    {c' : ℕ} {heavy : List (Point d × Point d)}
    (hheavy : ∀ xy ∈ heavy, A.length < 2 * c' * crossCount A xy.1 xy.2) :
    ∃ hStar ∈ A,
      ramEval (rBestHitter A heavy) = some (hStar, ramEval (rHitCount hStar heavy)) ∧
      heavy.length ≤ 2 * c' * ramEval (rHitCount hStar heavy) := by
  obtain ⟨hStar, hhStar, hbest, hmax⟩ := ramEval_rBestHitter_spec hA heavy
  refine ⟨hStar, hhStar, hbest, ?_⟩
  have hdouble := double_count_hitCount heavy A
  have hsum_ub : (A.map (fun h => ramEval (rHitCount h heavy))).sum ≤
      A.length * ramEval (rHitCount hStar heavy) := by
    have hgen : ∀ ls : List (AffineFunc d),
        (∀ h ∈ ls, ramEval (rHitCount h heavy) ≤ ramEval (rHitCount hStar heavy)) →
        (ls.map (fun h => ramEval (rHitCount h heavy))).sum ≤
          ls.length * ramEval (rHitCount hStar heavy) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons h rs ihr =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hls h (List.mem_cons_self ..)
        have h2 := ihr (fun x hx => hls x (List.mem_cons_of_mem _ hx))
        have : (rs.length + 1) * ramEval (rHitCount hStar heavy) =
            ramEval (rHitCount hStar heavy) +
              rs.length * ramEval (rHitCount hStar heavy) := by ring
        omega
    exact hgen A hmax
  have hsum_lb : heavy.length * A.length ≤
      2 * c' * (heavy.map (fun xy => crossCount A xy.1 xy.2)).sum := by
    have hgen : ∀ ls : List (Point d × Point d),
        (∀ xy ∈ ls, A.length ≤ 2 * c' * crossCount A xy.1 xy.2) →
        ls.length * A.length ≤ 2 * c' * (ls.map (fun xy => crossCount A xy.1 xy.2)).sum := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons xy rs ihr =>
        simp only [List.length_cons, List.map_cons, List.sum_cons, mul_add]
        have h1 := hls xy (List.mem_cons_self ..)
        have h2 := ihr (fun p hp => hls p (List.mem_cons_of_mem _ hp))
        have : (rs.length + 1) * A.length = A.length + rs.length * A.length := by ring
        omega
    exact hgen heavy (fun xy hxy => le_of_lt (hheavy xy hxy))
  have hA_pos : 0 < A.length := List.length_pos_of_ne_nil hA
  have hcomb : heavy.length * A.length ≤ (2 * c' * ramEval (rHitCount hStar heavy)) * A.length := by
    calc
      heavy.length * A.length ≤ 2 * c' * (heavy.map (fun xy => crossCount A xy.1 xy.2)).sum :=
        hsum_lb
      _ = 2 * c' * (A.map (fun h => ramEval (rHitCount h heavy))).sum := by rw [hdouble]
      _ ≤ 2 * c' * (A.length * ramEval (rHitCount hStar heavy)) := Nat.mul_le_mul_left _ hsum_ub
      _ = (2 * c' * ramEval (rHitCount hStar heavy)) * A.length := by ring
  exact Nat.le_of_mul_le_mul_right hcomb hA_pos

/-- After `fuel = 2 * c' * (Nat.clog 2 (heavy.length + 1) + 1)` rounds, `rGreedyHitLoop` hits
every pair in `heavy`. -/
private lemma ramEval_rGreedyHitLoop_hits_all {d : ℕ} {A : List (AffineFunc d)} (hA : A ≠ [])
    {c' : ℕ} (hc' : 1 ≤ c') :
    ∀ (fuel : ℕ) (heavy : List (Point d × Point d)),
      (∀ xy ∈ heavy, A.length < 2 * c' * crossCount A xy.1 xy.2) →
      (heavy.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) ^ fuel < 1 →
      ∀ xy ∈ heavy, ∃ h ∈ ramEval (rGreedyHitLoop A fuel heavy), strictlyCrosses h xy.1 xy.2
  | 0, heavy, _, hlt, xy, hxy => by
      simp only [pow_zero, mul_one] at hlt
      have hpos : 1 ≤ heavy.length := List.length_pos_of_mem hxy
      have : (1 : ℝ) ≤ (heavy.length : ℝ) := by exact_mod_cast hpos
      linarith
  | fuel + 1, heavy, hheavy, hlt, xy, hxy => by
      have hne : heavy.isEmpty = false := by
        cases heavy with
        | nil => simp at hxy
        | cons _ _ => rfl
      simp only [rGreedyHitLoop, hne, Bool.false_eq_true, ↓reduceIte, ramEval_bind]
      obtain ⟨hStar, _, hbest, hhits⟩ := greedy_hits_ge_fraction hA hheavy
      rw [hbest]
      simp only [ramEval_bind, ramEval_pure]
      set rem := ramEval (rFilterUncovered hStar heavy)
      obtain ⟨hrem_len, hrem_mem⟩ := ramEval_rFilterUncovered_spec hStar heavy
      by_cases hcr : strictlyCrosses hStar xy.1 xy.2
      · exact ⟨hStar, List.mem_cons_self .., hcr⟩
      · have hxy_rem : xy ∈ rem := (hrem_mem xy).mpr ⟨hxy, hcr⟩
        have hrem_heavy : ∀ p ∈ rem, A.length < 2 * c' * crossCount A p.1 p.2 :=
          fun p hp => hheavy p ((hrem_mem p).mp hp).1
        have hc'_pos : (0 : ℝ) < (c' : ℝ) := Nat.cast_pos.mpr (by omega)
        set hitK : ℕ := ramEval (rHitCount hStar heavy)
        have hrem_bound : (rem.length : ℝ) ≤ (heavy.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) := by
          have h1 : (rem.length : ℝ) + (hitK : ℝ) = (heavy.length : ℝ) := by
            exact_mod_cast hrem_len
          have h2 : (heavy.length : ℝ) ≤ 2 * (c' : ℝ) * (hitK : ℝ) := by
            exact_mod_cast hhits
          have h3 : (heavy.length : ℝ) / (2 * (c' : ℝ)) ≤ (hitK : ℝ) :=
            (div_le_iff₀ (by positivity)).mpr (by linarith)
          have heq : (heavy.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) =
              (heavy.length : ℝ) - (heavy.length : ℝ) / (2 * (c' : ℝ)) := by ring
          linarith
        have hbase_nn : 0 ≤ (1 - 1 / (2 * (c' : ℝ))) ^ fuel := by
          apply pow_nonneg
          have : 1 / (2 * (c' : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'
            linarith
          linarith
        have hlt_rem : (rem.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) ^ fuel < 1 := by
          calc
            (rem.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) ^ fuel
                ≤ (heavy.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) *
                    (1 - 1 / (2 * (c' : ℝ))) ^ fuel :=
                  mul_le_mul_of_nonneg_right hrem_bound hbase_nn
            _ = (heavy.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) ^ (fuel + 1) := by
                  rw [pow_succ']; ring
            _ < 1 := hlt
        obtain ⟨h, hh, hcr'⟩ :=
          ramEval_rGreedyHitLoop_hits_all hA hc' fuel rem hrem_heavy hlt_rem xy hxy_rem
        exact ⟨h, List.mem_cons_of_mem _ hh, hcr'⟩

/-- Filter `(x, y) ∈ pairPts` to heavy pairs with `A.length < 2 * c' * crossCount A x y`. -/
private def rFilterHeavyPairs {d : ℕ} (c' : ℕ) (A : List (AffineFunc d))
    (pairPts : List (Point d × Point d)) : RealRAM (List (Point d × Point d)) :=
  rFoldl (fun acc xy => do
    let cnt ← rFoldl (fun n h => do
      let cr ← rStrictlyCrosses h xy.1 xy.2
      pure (if cr then n + 1 else n)) 0 A
    pure (if A.length < 2 * c' * cnt then xy :: acc else acc)) [] pairPts

private lemma ramSteps_rFilterHeavyPairs_le {d : ℕ} (c' : ℕ) (A : List (AffineFunc d))
    (pairPts : List (Point d × Point d)) :
    ramSteps (rFilterHeavyPairs c' A pairPts) ≤
      pairPts.length * (A.length * (4 * d + 4)) := by
  unfold rFilterHeavyPairs
  apply ramSteps_rFoldl_le
  intro acc xy
  simp only [ramSteps_bind, ramSteps_pure, add_zero]
  apply ramSteps_rFoldl_le
  intro n h
  simp only [ramSteps_bind, ramSteps_pure, add_zero, ramSteps_rStrictlyCrosses]
  exact le_rfl

private lemma ramEval_rFilterHeavyPairs_spec {d : ℕ} (c' : ℕ) (A : List (AffineFunc d))
    (pairPts : List (Point d × Point d)) :
    let heavy := ramEval (rFilterHeavyPairs c' A pairPts)
    heavy.length ≤ pairPts.length ∧
    ∀ xy : Point d × Point d,
      xy ∈ heavy ↔ xy ∈ pairPts ∧ A.length < 2 * c' * crossCount A xy.1 xy.2 := by
  classical
  have hinner : ∀ (xy : Point d × Point d),
      ramEval (rFoldl (fun n h => do
        let cr ← rStrictlyCrosses h xy.1 xy.2
        pure (if cr then n + 1 else n)) 0 A) = crossCount A xy.1 xy.2 := by
    intro xy
    rw [ramEval_rFoldl]
    have hfn : (fun n (h : AffineFunc d) => ramEval (do
        let cr ← rStrictlyCrosses h xy.1 xy.2
        pure (if cr then n + 1 else n))) =
        (fun n h => if decide (strictlyCrosses h xy.1 xy.2) then n + 1 else n) := by
      funext n h
      simp only [ramEval_bind, ramEval_pure]
      have hcr : ramEval (rStrictlyCrosses h xy.1 xy.2) =
          decide (strictlyCrosses h xy.1 xy.2) := by
        rw [Bool.eq_iff_iff, ramEval_rStrictlyCrosses, decide_eq_true_eq]
      rw [hcr]
    rw [hfn]
    have hgen : ∀ (acc : ℕ) (ls : List (AffineFunc d)),
        ls.foldl (fun n h => if decide (strictlyCrosses h xy.1 xy.2) then n + 1 else n) acc =
          acc + crossCount ls xy.1 xy.2 := by
      intro acc ls
      induction ls generalizing acc with
      | nil => simp [crossCount_nil]
      | cons h rest ih =>
        simp only [List.foldl_cons, crossCount_cons]
        by_cases hcr : strictlyCrosses h xy.1 xy.2
        · rw [decide_eq_true hcr]
          simp only [hcr, ↓reduceIte]
          rw [ih (acc + 1)]
          omega
        · rw [decide_eq_false hcr]
          simp only [hcr, Bool.false_eq_true, ↓reduceIte, zero_add]
          rw [ih acc]
    simpa using hgen 0 A
  dsimp only
  unfold rFilterHeavyPairs
  rw [ramEval_rFoldl]
  have hfn : (fun acc (xy : Point d × Point d) => ramEval (do
      let cnt ← rFoldl (fun n h => do
        let cr ← rStrictlyCrosses h xy.1 xy.2
        pure (if cr then n + 1 else n)) 0 A
      pure (if A.length < 2 * c' * cnt then xy :: acc else acc))) =
      (fun acc xy => if A.length < 2 * c' * crossCount A xy.1 xy.2 then xy :: acc else acc) := by
    funext acc xy
    simp only [ramEval_bind, ramEval_pure, hinner xy]
  rw [hfn]
  have hgen : ∀ (acc ls : List (Point d × Point d)),
      let out := ls.foldl (fun a xy =>
        if A.length < 2 * c' * crossCount A xy.1 xy.2 then xy :: a else a) acc
      out.length ≤ acc.length + ls.length ∧
      ∀ xy, xy ∈ out ↔ xy ∈ acc ∨ (xy ∈ ls ∧ A.length < 2 * c' * crossCount A xy.1 xy.2) := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp
    | cons p rest ih =>
      simp only [List.foldl_cons, List.length_cons]
      split_ifs with hp
      · obtain ⟨hlen, hmem⟩ := ih (p :: acc)
        refine ⟨by simp at hlen ⊢; omega, fun xy => ?_⟩
        rw [hmem, List.mem_cons, List.mem_cons]
        constructor
        · rintro ((rfl | ha) | ⟨hr, hgt⟩)
          · exact Or.inr ⟨Or.inl rfl, hp⟩
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hgt⟩
        · rintro (ha | ⟨rfl | hr, hgt⟩)
          · exact Or.inl (Or.inr ha)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨hr, hgt⟩
      · obtain ⟨hlen, hmem⟩ := ih acc
        refine ⟨by omega, fun xy => ?_⟩
        rw [hmem, List.mem_cons]
        constructor
        · rintro (ha | ⟨hr, hgt⟩)
          · exact Or.inl ha
          · exact Or.inr ⟨Or.inr hr, hgt⟩
        · rintro (ha | ⟨rfl | hr, hgt⟩)
          · exact Or.inl ha
          · exact absurd hgt hp
          · exact Or.inr ⟨hr, hgt⟩
  obtain ⟨hlen, hmem⟩ := hgen [] pairPts
  simpa using And.intro hlen hmem

private lemma crossCount_congr {d : ℕ} {x y p q : Point d} :
    ∀ ls : List (AffineFunc d),
      (∀ h ∈ ls, strictlyCrosses h x y ↔ strictlyCrosses h p q) →
      crossCount ls x y = crossCount ls p q
  | [], _ => by simp [crossCount_nil]
  | h :: rest, heq => by
      simp only [crossCount_cons]
      have h1 := heq h (List.mem_cons_self ..)
      have h2 := crossCount_congr rest (fun g hg => heq g (List.mem_cons_of_mem _ hg))
      rw [h2]
      by_cases hx : strictlyCrosses h x y
      · simp [hx, h1.mp hx]
      · simp [hx, mt h1.mpr hx]

/-! ### Final Deterministic `(1 / c')`-Net `rEpsNetSegments` -/

/-- Explicit `O_d(c' log c')` cardinality upper bound for `rEpsNetSegments d c' H`. -/
public def epsNetSizeBound (d c' : ℕ) : ℕ :=
  2 * c' * (Nat.clog 2 ((2 * approxThreshold d c' + 1) ^ (2 * d) + 1) + 1) + 1

/-- Upper-bound transfer for `epsNetSizeBound` from any upper bound on the log factor. -/
public theorem epsNetSizeBound_le {d c' B : ℕ}
    (h : Nat.clog 2 ((2 * approxThreshold d c' + 1) ^ (2 * d) + 1) + 1 ≤ B) :
    epsNetSizeBound d c' ≤ 2 * c' * B + 1 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left (2 * c') h) 1

/-- Explicit preprocessing step constant for `rEpsNetSegments d c' H`. -/
public def epsNetStepConst (d c' : ℕ) : ℕ :=
  let M₀ := approxThreshold d c'
  let S₀ := (2 * M₀ + 1) ^ (2 * d)
  2 * roundStepConst d +
    cellSamplesConst d * (2 * M₀ + 1) ^ (d + 1) +
    S₀ * (M₀ * (4 * d + 4)) +
    epsNetSizeBound d c' * ((M₀ + 1) * (S₀ * (4 * d + 4)))

/-- Deterministic `(1 / c')`-net of size `O_d(c' log c')` for all segment-crossing ranges in `ℝ^d`,
computed in `O_d(|H|^{d+1} + 1)` real-RAM operations. -/
public def rEpsNetSegments (d c' : ℕ) (H : List (AffineFunc d)) :
    RealRAM (List (AffineFunc d)) :=
  if H.length ≤ 1 then
    pure H
  else do
    let A ← rEpsApproxSegments d c' H
    let pts ← rCellSamples d A
    let pairPts := pts.flatMap (fun x => pts.map (fun y => (x, y)))
    let heavy ← rFilterHeavyPairs c' A pairPts
    let fuel := 2 * c' * (Nat.clog 2 (heavy.length + 1) + 1)
    rGreedyHitLoop A fuel heavy

public theorem ramEval_rEpsNetSegments_subset (d c' : ℕ) (H : List (AffineFunc d)) :
    ∀ h ∈ ramEval (rEpsNetSegments d c' H), h ∈ H := by
  unfold rEpsNetSegments
  split_ifs
  · intro h hh; simpa using hh
  · simp only [ramEval_bind]
    intro h hh
    set A := ramEval (rEpsApproxSegments d c' H)
    have hA_sub := ramEval_rEpsApproxSegments_subset d c' H
    have hR_sub := (ramEval_rGreedyHitLoop_length_subset A _ _).2 h hh
    exact hA_sub h hR_sub

public theorem ramEval_rEpsNetSegments_length_le (d c' : ℕ) (H : List (AffineFunc d)) :
    (ramEval (rEpsNetSegments d c' H)).length ≤ epsNetSizeBound d c' := by
  unfold rEpsNetSegments
  split_ifs with hle
  · simp only [ramEval_pure, epsNetSizeBound]; omega
  · simp only [ramEval_bind]
    set A := ramEval (rEpsApproxSegments d c' H)
    have hA_len : A.length ≤ approxThreshold d c' := ramEval_rEpsApproxSegments_length_le d c' H
    set pts := ramEval (rCellSamples d A)
    have hpts_len : pts.length ≤ (2 * approxThreshold d c' + 1) ^ d :=
      le_trans (ramEval_rCellSamples_length_le d A) (Nat.pow_le_pow_left (by omega) d)
    set pairPts := pts.flatMap (fun x => pts.map (fun y => (x, y)))
    have hpair_len : pairPts.length ≤ (2 * approxThreshold d c' + 1) ^ (2 * d) := by
      rw [length_cartesian]
      calc
        pts.length * pts.length ≤ (2 * approxThreshold d c' + 1) ^ d *
            (2 * approxThreshold d c' + 1) ^ d := Nat.mul_le_mul hpts_len hpts_len
        _ = (2 * approxThreshold d c' + 1) ^ (2 * d) := by
              rw [← pow_add, show d + d = 2 * d by omega]
    set heavy := ramEval (rFilterHeavyPairs c' A pairPts)
    have hheavy_len : heavy.length ≤ (2 * approxThreshold d c' + 1) ^ (2 * d) :=
      le_trans (ramEval_rFilterHeavyPairs_spec c' A pairPts).1 hpair_len
    have hloop := (ramEval_rGreedyHitLoop_length_subset A
      (2 * c' * (Nat.clog 2 (heavy.length + 1) + 1)) heavy).1
    have hclog := Nat.clog_mono_right 2 (Nat.add_le_add_right hheavy_len 1)
    have hbound : 2 * c' * (Nat.clog 2 (heavy.length + 1) + 1) ≤ epsNetSizeBound d c' := by
      unfold epsNetSizeBound
      have := Nat.mul_le_mul_left (2 * c') (Nat.add_le_add_right hclog 1)
      omega
    exact le_trans hloop hbound

/-- **Segment `(1 / c')`-net guarantee**: for every segment `pq` in `ℝ^d` avoided by every
hyperplane in `R = ramEval (rEpsNetSegments d c' H)`, at most `|H| / c'` hyperplanes of `H`
strictly cross `pq`. -/
public theorem ramEval_rEpsNetSegments_net (d c' : ℕ) (hc' : 1 ≤ c')
    (H : List (AffineFunc d)) (p q : Point d)
    (havoid : ∀ h ∈ ramEval (rEpsNetSegments d c' H), ¬ strictlyCrosses h p q) :
    c' * crossCount H p q ≤ H.length := by
  unfold rEpsNetSegments at havoid
  split_ifs at havoid with hle
  · simp only [ramEval_pure] at havoid
    have h0 : crossCount H p q = 0 := (crossCount_eq_zero_iff H p q).mpr havoid
    rw [h0, mul_zero]
    exact Nat.zero_le _
  · simp only [ramEval_bind] at havoid
    have hH_pos : 1 ≤ H.length := by omega
    set A := ramEval (rEpsApproxSegments d c' H)
    have hA_pos : 1 ≤ A.length := ramEval_rEpsApproxSegments_pos d c' hH_pos
    have hA_ne : A ≠ [] := by intro h0; rw [h0] at hA_pos; simp at hA_pos
    set pts := ramEval (rCellSamples d A)
    set pairPts := pts.flatMap (fun x => pts.map (fun y => (x, y)))
    set heavy := ramEval (rFilterHeavyPairs c' A pairPts)
    by_contra hgt
    push Not at hgt
    have hH_rpos : (0 : ℝ) < (H.length : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA_rpos : (0 : ℝ) < (A.length : ℝ) := Nat.cast_pos.mpr (by omega)
    have hc'_rpos : (0 : ℝ) < (c' : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfrac_H : 1 / (c' : ℝ) < (crossCount H p q : ℝ) / (H.length : ℝ) := by
      rw [div_lt_div_iff₀ hc'_rpos hH_rpos]
      have : (H.length : ℝ) < (c' : ℝ) * (crossCount H p q : ℝ) := by exact_mod_cast hgt
      linarith
    have herr := ramEval_rEpsApproxSegments_half_err d c' hc' hH_pos p q
    have hfrac_A : 1 / (2 * (c' : ℝ)) < (crossCount A p q : ℝ) / (A.length : ℝ) := by
      have h1 := (abs_le.mp herr).1
      have : 1 / (c' : ℝ) - 1 / (2 * (c' : ℝ)) = 1 / (2 * (c' : ℝ)) := by field_simp; ring
      linarith
    have hA_heavy_pq : A.length < 2 * c' * crossCount A p q := by
      have h1 : (A.length : ℝ) < 2 * (c' : ℝ) * (crossCount A p q : ℝ) := by
        rw [div_lt_div_iff₀ (by positivity) hA_rpos] at hfrac_A
        linarith
      exact_mod_cast h1
    obtain ⟨x, hx, y, hy, hxy_eq⟩ := ramEval_rCellSamples_segments A p q
    have hcnt_eq : crossCount A x y = crossCount A p q := crossCount_congr A hxy_eq
    have hxy_heavy : (x, y) ∈ heavy := by
      rw [(ramEval_rFilterHeavyPairs_spec c' A pairPts).2]
      refine ⟨?_, by rwa [hcnt_eq]⟩
      dsimp [pairPts]
      rw [List.mem_flatMap]
      exact ⟨x, hx, List.mem_map.mpr ⟨y, hy, rfl⟩⟩
    set fuel := 2 * c' * (Nat.clog 2 (heavy.length + 1) + 1)
    have hpow_lt1 : (heavy.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) ^ fuel < 1 := by
      have h1 : 1 - 1 / (2 * (c' : ℝ)) ≤ Real.exp (-(1 / (2 * (c' : ℝ)))) := by
        have := Real.add_one_le_exp (-(1 / (2 * (c' : ℝ))))
        linarith
      have hnn : 0 ≤ 1 - 1 / (2 * (c' : ℝ)) := by
        have : 1 / (2 * (c' : ℝ)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have : (1 : ℝ) ≤ (c' : ℝ) := by exact_mod_cast hc'
          linarith
        linarith
      have h2 : (1 - 1 / (2 * (c' : ℝ))) ^ fuel ≤
          Real.exp (-((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ)) := by
        calc
          (1 - 1 / (2 * (c' : ℝ))) ^ fuel
              ≤ (Real.exp (-(1 / (2 * (c' : ℝ))))) ^ fuel := pow_le_pow_left₀ hnn h1 fuel
          _ = Real.exp ((fuel : ℝ) * (-(1 / (2 * (c' : ℝ))))) := by rw [← Real.exp_nat_mul]
          _ = Real.exp (-((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ)) := by
                congr 1; dsimp [fuel]; push_cast; field_simp [ne_of_gt hc'_rpos]
      have h3 : (heavy.length : ℝ) <
          Real.exp ((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ) := by
        have hnat : heavy.length < 2 ^ (Nat.clog 2 (heavy.length + 1) + 1) := by
          have hclog := Nat.le_pow_clog (b := 2) (by norm_num) (heavy.length + 1)
          have hpow := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
            (Nat.le_succ (Nat.clog 2 (heavy.length + 1)))
          omega
        have h2e : (2 : ℝ) ^ (Nat.clog 2 (heavy.length + 1) + 1) ≤
            Real.exp ((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ) := by
          have h2e1 : (2 : ℝ) ≤ Real.exp 1 := by
            have := Real.add_one_le_exp (1 : ℝ); linarith
          calc
            (2 : ℝ) ^ (Nat.clog 2 (heavy.length + 1) + 1)
                ≤ (Real.exp 1) ^ (Nat.clog 2 (heavy.length + 1) + 1) :=
                  pow_le_pow_left₀ (by norm_num) h2e1 _
            _ = Real.exp _ := by rw [← Real.exp_nat_mul, mul_one]
        have hcast : (heavy.length : ℝ) < (2 : ℝ) ^ (Nat.clog 2 (heavy.length + 1) + 1) := by
          exact_mod_cast hnat
        linarith
      have hinv : Real.exp ((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ) *
          Real.exp (-((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc
        (heavy.length : ℝ) * (1 - 1 / (2 * (c' : ℝ))) ^ fuel
            ≤ (heavy.length : ℝ) * Real.exp (-((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
        _ < Real.exp ((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ) *
              Real.exp (-((Nat.clog 2 (heavy.length + 1) + 1 : ℕ) : ℝ)) :=
            mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
        _ = 1 := hinv
    obtain ⟨hHit, hhHit_R, hcr_xy⟩ := ramEval_rGreedyHitLoop_hits_all hA_ne hc' fuel heavy
      (fun p hp => ((ramEval_rFilterHeavyPairs_spec c' A pairPts).2 p).mp hp |>.2)
      hpow_lt1 (x, y) hxy_heavy
    have hhHit_A : hHit ∈ A :=
      (ramEval_rGreedyHitLoop_length_subset A fuel heavy).2 hHit hhHit_R
    have hcr_pq : strictlyCrosses hHit p q := (hxy_eq hHit hhHit_A).mp hcr_xy
    exact havoid hHit hhHit_R hcr_pq

public theorem ramSteps_rEpsNetSegments_le (d c' : ℕ) (H : List (AffineFunc d)) :
    ramSteps (rEpsNetSegments d c' H) ≤ epsNetStepConst d c' * (H.length ^ (d + 1) + 1) := by
  unfold rEpsNetSegments
  split_ifs
  · simp
  · simp only [ramSteps_bind]
    have h1 := ramSteps_rEpsApproxSegments_le d c' H
    set A := ramEval (rEpsApproxSegments d c' H)
    have hA_len : A.length ≤ approxThreshold d c' := ramEval_rEpsApproxSegments_length_le d c' H
    have h2 : ramSteps (rCellSamples d A) ≤
        cellSamplesConst d * (2 * approxThreshold d c' + 1) ^ (d + 1) :=
      le_trans (ramSteps_rCellSamples_le d A)
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) (d + 1)))
    set pts := ramEval (rCellSamples d A)
    have hpts_len : pts.length ≤ (2 * approxThreshold d c' + 1) ^ d :=
      le_trans (ramEval_rCellSamples_length_le d A) (Nat.pow_le_pow_left (by omega) d)
    set pairPts := pts.flatMap (fun x => pts.map (fun y => (x, y)))
    set S₀ := (2 * approxThreshold d c' + 1) ^ (2 * d)
    have hpair_len : pairPts.length ≤ S₀ := by
      rw [length_cartesian]
      calc
        pts.length * pts.length ≤ (2 * approxThreshold d c' + 1) ^ d *
            (2 * approxThreshold d c' + 1) ^ d := Nat.mul_le_mul hpts_len hpts_len
        _ = S₀ := by dsimp [S₀]; rw [← pow_add, show d + d = 2 * d by omega]
    have h3 : ramSteps (rFilterHeavyPairs c' A pairPts) ≤
        S₀ * (approxThreshold d c' * (4 * d + 4)) :=
      le_trans (ramSteps_rFilterHeavyPairs_le c' A pairPts)
        (Nat.mul_le_mul hpair_len (Nat.mul_le_mul_right _ hA_len))
    set heavy := ramEval (rFilterHeavyPairs c' A pairPts)
    have hheavy_len : heavy.length ≤ S₀ :=
      le_trans (ramEval_rFilterHeavyPairs_spec c' A pairPts).1 hpair_len
    have hfuel_le : 2 * c' * (Nat.clog 2 (heavy.length + 1) + 1) ≤ epsNetSizeBound d c' := by
      unfold epsNetSizeBound
      have hheavy_len' : heavy.length ≤ (2 * approxThreshold d c' + 1) ^ (2 * d) := hheavy_len
      have hclog := Nat.clog_mono_right 2 (Nat.add_le_add_right hheavy_len' 1)
      have := Nat.mul_le_mul_left (2 * c') (Nat.add_le_add_right hclog 1)
      omega
    have h4 : ramSteps (rGreedyHitLoop A (2 * c' * (Nat.clog 2 (heavy.length + 1) + 1)) heavy) ≤
        epsNetSizeBound d c' * ((approxThreshold d c' + 1) * (S₀ * (4 * d + 4))) :=
      le_trans (ramSteps_rGreedyHitLoop_le A _ heavy)
        (Nat.mul_le_mul hfuel_le
          (Nat.mul_le_mul (Nat.add_le_add_right hA_len 1) (Nat.mul_le_mul_right _ hheavy_len)))
    have hconst_1 : 2 * roundStepConst d ≤ epsNetStepConst d c' := by
      dsimp [epsNetStepConst]; omega
    have hconst_2 : cellSamplesConst d * (2 * approxThreshold d c' + 1) ^ (d + 1) +
        S₀ * (approxThreshold d c' * (4 * d + 4)) +
        epsNetSizeBound d c' * ((approxThreshold d c' + 1) * (S₀ * (4 * d + 4))) ≤
        epsNetStepConst d c' := by
      dsimp [epsNetStepConst, S₀]; omega
    have hmul_1 := Nat.mul_le_mul_right (H.length ^ (d + 1)) hconst_1
    have hexp : epsNetStepConst d c' * (H.length ^ (d + 1) + 1) =
        epsNetStepConst d c' * H.length ^ (d + 1) + epsNetStepConst d c' := by ring
    omega

end Papers.arxiv_2411_06114
