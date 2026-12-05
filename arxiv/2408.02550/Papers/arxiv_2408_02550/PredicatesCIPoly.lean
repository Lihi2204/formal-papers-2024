module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Makowski, "On the Complexity of the
   Conditional Independence Implication Problem With Bounded Cardinalities", arXiv:2408.02550
   (v1), https://arxiv.org/abs/2408.02550v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02550.PredicatesCIPolyCompiler

import PaperLib.Computability.Complexity.BinaryNat
import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

import all Papers.arxiv_2408_02550.Defs
import all Papers.arxiv_2408_02550.PredicatesCISlots
import all Papers.arxiv_2408_02550.TilingReduction

/-!
# Complete Reductions and Polynomial-Time Computability (`Section 4.7` & `Section 5`)

Handles the degenerate one-dimensional periodic tiling cases (`m ≤ 1 ∨ n ≤ 1` via bounded
reachability `hasOneDimPeriodicTiling` and trivial instances `trivFalseCIInst`, `trivTrueCIInst`),
defines the complete reductions `reducePeriodicToCI` and `reducePowTwoToConstCI`, proves
`computableInPolyTime_hasReachCycle` and `computableInPolyTime_reducePeriodicToCI`, and provides
constant-boundedness for `reducePowTwoToConstCI` (`computableInPolyTime_reducePowTwoToConstCI`
follows in `PredicatesCIPolyPowTwo`).

## Main declarations

- `hasOneDimPeriodicTiling`, `hasOneDimPeriodicTiling_eq_true_iff`.
- `trivFalseCIInst`, `trivTrueCIInst`, `not_trivFalseCIInst_holds`, `trivTrueCIInst_holds`.
- `reducePeriodicToCI`, `reducePowTwoToConstCI`, `isConstantBounded_reducePowTwoToConstCI`.
- `computableInPolyTime_hasReachCycle`, `computableInPolyTime_reducePeriodicToCI`.

## Source correspondence

- `ci-conexptime.tex`, Section 4.7 (`Final construction`,
  Theorem `\label{thm:repr}`) and Section 5.

## Formalization Notes

None (edge cases `m ≤ 1` or `n ≤ 1` are handled explicitly via `hasOneDimPeriodicTiling` and
`trivFalseCIInst`/`trivTrueCIInst`).
-/

public section

namespace Papers.arxiv_2408_02550

open Computability InformationTheory
open scoped ENNReal

section OneDimAndReductions

/-- Trivial `BoundedCIInst` that never holds (and is constant-bounded): `I(X₀; X₀ | ∅) = 0` with
`bounds 0 = 2`. -/
def trivFalseCIInst : BoundedCIInst where
  numPremises := 0; numVars := 1; premises i := i.elim0
  conclusion := ⟨{0}, {0}, ∅⟩; bounds _ := 2

/-- Trivial `BoundedCIInst` that always holds (and is constant-bounded): `I(∅; ∅ | ∅) = 0`. -/
def trivTrueCIInst : BoundedCIInst where
  numPremises := 0; numVars := 0; premises i := i.elim0
  conclusion := ⟨∅, ∅, ∅⟩; bounds j := j.elim0

lemma isConstantBounded_trivFalseCIInst : trivFalseCIInst.IsConstantBounded := by
  rw [boundedCIInst_isConstantBounded_def]; intro _; rfl

lemma isConstantBounded_trivTrueCIInst : trivTrueCIInst.IsConstantBounded := by
  rw [boundedCIInst_isConstantBounded_def]; intro j; exact j.elim0

lemma trivTrueCIInst_holds : trivTrueCIInst.Holds := by
  intro T _ _; exact cmi_proj_empty T

private noncomputable def twoPointTuple : JointDiscreteTuple 1 where
  cardΩ := 2
  cardΩ_pos := by decide
  valBound := 2
  pmf := PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
    (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)
  var _ ω := ω

lemma not_trivFalseCIInst_holds : ¬ trivFalseCIInst.Holds := by
  classical
  intro h
  have hB : ∀ j : Fin trivFalseCIInst.numVars,
      twoPointTuple.supportCard j ≤ trivFalseCIInst.bounds j := fun j ↦
    Finset.card_le_univ ((Finset.univ.filter fun ω : Fin twoPointTuple.cardΩ ↦
      twoPointTuple.pmf ω ≠ 0).image (twoPointTuple.var j))
  have hc := h twoPointTuple hB (fun i ↦ i.elim0)
  change condMutualInfoBits twoPointTuple.pmf (twoPointTuple.proj {0})
    (twoPointTuple.proj {0}) (twoPointTuple.proj ∅) = 0 at hc
  have hce : condEntropyBits twoPointTuple.pmf
      (fun ω ↦ (twoPointTuple.proj {0} ω, twoPointTuple.proj {0} ω)) (twoPointTuple.proj ∅) =
      condEntropyBits twoPointTuple.pmf (twoPointTuple.proj {0}) (twoPointTuple.proj ∅) :=
    ce_congr_of_eq_iff (fun _ _ ↦ by simp) (fun _ _ ↦ Iff.rfl)
  rw [condMutualInfoBits_def, hce, add_sub_cancel_right] at hc
  obtain ⟨g, hg⟩ := (condEntropyBits_eq_zero_iff_exists_fun twoPointTuple.pmf
    (twoPointTuple.proj {0}) (twoPointTuple.proj ∅)).1 hc
  let ω₀ : Fin twoPointTuple.cardΩ := (0 : Fin 2)
  let ω₁ : Fin twoPointTuple.cardΩ := (1 : Fin 2)
  have hmem : ∀ ω : Fin 2, ω ∈ twoPointTuple.pmf.support := fun ω ↦ by
    change twoPointTuple.pmf ω ≠ 0
    change (PMF.ofFintype (fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0∞))
      (by rw [Fin.sum_univ_two]; exact ENNReal.add_halves 1)) ω ≠ 0
    rw [PMF.ofFintype_apply]; norm_num
  have h01 : twoPointTuple.proj {0} ω₀ = twoPointTuple.proj {0} ω₁ := by
    rw [hg ω₀ (hmem 0), hg ω₁ (hmem 1),
      Subsingleton.elim (twoPointTuple.proj ∅ ω₀) (twoPointTuple.proj ∅ ω₁)]
  have h01' := congrArg Fin.val (congrFun h01 ⟨0, Finset.mem_singleton_self 0⟩)
  change (0 : ℕ) = 1 at h01'; omega

/-- Bounds-checked Boolean adjacency lookup for a `Fin N × Fin N` compatibility table. -/
def adjOfTable (N : ℕ) (f : Fin N → Fin N → Bool) (a b : ℕ) : Bool :=
  if h : a < N ∧ b < N then f ⟨a, h.1⟩ ⟨b, h.2⟩ else false

/-- Definitional unfolding of `adjOfTable`. -/
lemma adjOfTable_def (N : ℕ) (f : Fin N → Fin N → Bool) (a b : ℕ) :
    adjOfTable N f a b = if h : a < N ∧ b < N then f ⟨a, h.1⟩ ⟨b, h.2⟩ else false := by
  unfold adjOfTable; rfl

/-- Bounds-checked diagonal compatibility lookup for a `Fin N × Fin N` table. -/
def selfOfTable (N : ℕ) (f : Fin N → Fin N → Bool) (a : ℕ) : Bool :=
  if h : a < N then f ⟨a, h⟩ ⟨a, h⟩ else false

/-- Definitional unfolding of `selfOfTable`. -/
lemma selfOfTable_def (N : ℕ) (f : Fin N → Fin N → Bool) (a : ℕ) :
    selfOfTable N f a = if h : a < N then f ⟨a, h⟩ ⟨a, h⟩ else false := by
  unfold selfOfTable; rfl

private def selfOfTable1 (N : ℕ) (f : Fin N → Bool) (a : ℕ) : Bool :=
  if h : a < N then f ⟨a, h⟩ else false

private lemma selfOfTable_eq_selfOfTable1 (N : ℕ) (f : Fin N → Fin N → Bool) :
    selfOfTable N f = selfOfTable1 N (fun a ↦ f a a) := by
  funext a; simp [selfOfTable, selfOfTable1]

/-- One Boolean dynamic-programming step for bounded-length cycle reachability from `start`. -/
def reachCycleStep (N : ℕ) (adj : ℕ → ℕ → Bool) (selfOk : ℕ → Bool) (start k : ℕ)
    (cur : List Bool) : List Bool :=
  (List.range N).map fun b ↦ cur.getD b false || (selfOk b &&
    if k = 0 then selfOk start && adj start b
    else (List.range N).any fun a ↦ cur.getD a false && adj a b)

/-- Returns `true` iff `start` lies on a directed cycle of length `1 ≤ len ≤ steps` in `adj`
whose vertices all satisfy `selfOk`. -/
def hasReachCycle (N : ℕ) (adj : ℕ → ℕ → Bool) (selfOk : ℕ → Bool)
    (start steps : ℕ) : Bool :=
  (iterUnary (fun q ↦ reachCycleStep N adj selfOk start q.1.2 q.2)
    (fun _ ↦ List.replicate N false) () steps).getD start false

private structure ReachWalk (N : ℕ) (adj : Fin N → Fin N → Bool) (selfOk : Fin N → Bool)
    (start target : Fin N) (len : ℕ) : Prop where
  pos : 0 < len
  path : ∃ w : Fin (len + 1) → Fin N, w 0 = start ∧ w (Fin.last len) = target ∧
    (∀ i, selfOk (w i) = true) ∧ (∀ i : Fin len, adj (w i.castSucc) (w i.succ) = true)

private lemma iterUnary_reachCycleStep_spec (N : ℕ) (adj : Fin N → Fin N → Bool)
    (selfOk : Fin N → Bool) (start : Fin N) (s : ℕ) :
    ∀ b : Fin N,
      (iterUnary (fun q ↦ reachCycleStep N (adjOfTable N adj) (selfOfTable1 N selfOk)
        start.1 q.1.2 q.2) (fun _ ↦ List.replicate N false) () s).getD b.1 false = true ↔
      ∃ l, l ≤ s ∧ ReachWalk N adj selfOk start b l := by
  induction s with
  | zero =>
    intro b; simp only [iterUnary_zero, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem (by simp [b.2]), List.getElem_replicate]
    simp only [Option.getD_some, Bool.false_eq_true, false_iff]
    rintro ⟨l, _, hw⟩; have := hw.pos; omega
  | succ k ih =>
    intro b; rw [iterUnary_succ]; dsimp only [reachCycleStep]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [b.2]),
      List.getElem_map, List.getElem_range]
    simp only [Option.getD_some, Bool.or_eq_true, Bool.and_eq_true]
    have hself : ∀ x : Fin N, selfOfTable1 N selfOk x.1 = selfOk x := fun x ↦ by
      simp [selfOfTable1, x.2]
    have hadj : ∀ x y : Fin N, adjOfTable N adj x.1 y.1 = adj x y := fun x y ↦ by
      simp [adjOfTable, x.2, y.2]
    rw [hself b]; cases k with
    | zero =>
      simp only [↓reduceIte, Bool.and_eq_true, hself start, hadj start b]
      have h0 : (iterUnary (fun q ↦ List.map (fun b ↦ q.2.getD b false || selfOfTable1 N selfOk b &&
          if q.1.2 = 0 then selfOk start && adjOfTable N adj start.1 b
          else (List.range N).any fun a ↦ q.2.getD a false && adjOfTable N adj a b) (List.range N))
          (fun _ ↦ List.replicate N false) () 0).getD b.1 false = false := by
        rw [iterUnary_zero, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [b.2]),
          List.getElem_replicate]; rfl
      rw [h0]; simp only [Bool.false_eq_true, false_or]; constructor
      · rintro ⟨hb, hs, had⟩
        refine ⟨1, le_rfl, Nat.one_pos, fun i ↦ if i.1 = 0 then start else b, by simp, by simp,
          fun i ↦ by fin_cases i <;> assumption, fun i ↦ by fin_cases i; exact had⟩
      · rintro ⟨l, hl, hpos, w, hw0, hwl, hws, hwa⟩; obtain rfl : l = 1 := by omega
        refine ⟨hwl ▸ hws _, hw0 ▸ hws _, ?_⟩; have he := hwa 0
        rwa [show (0 : Fin 1).castSucc = 0 from rfl, show (0 : Fin 1).succ = Fin.last 1 from rfl,
          hw0, hwl] at he
    | succ k' =>
      simp only [Nat.succ_ne_zero k', ↓reduceIte, List.any_eq_true, List.mem_range,
        Bool.and_eq_true]; constructor
      · rintro (hprev | ⟨hb, a, haN, hcur, had⟩)
        · obtain ⟨l, hl, hw⟩ := (ih b).1 hprev; exact ⟨l, by omega, hw⟩
        · let a' : Fin N := ⟨a, haN⟩; rw [hadj a' b] at had
          obtain ⟨l, hl, _, w, hw0, hwl, hws, hwa⟩ := (ih a').1 hcur
          refine ⟨l + 1, by omega, Nat.succ_pos l,
            fun i ↦ if h : i.1 ≤ l then w ⟨i.1, by omega⟩ else b, by simp [hw0], by simp,
            fun i ↦ by dsimp only; split_ifs with hi <;> [exact hws _; exact hb], fun i ↦ ?_⟩
          dsimp only; have hi2 := i.2; by_cases hi : i.1 < l
          · rw [dite_eq_left (by simp; omega : i.castSucc.1 ≤ l),
              dite_eq_left (by simp; omega : i.succ.1 ≤ l)]; exact hwa ⟨i.1, hi⟩
          · have hil : i.1 = l := by omega
            rw [dite_eq_left (by simp; omega : i.castSucc.1 ≤ l),
              dite_eq_right (by simp; omega : ¬ i.succ.1 ≤ l),
              show (⟨i.castSucc.1, by simp; omega⟩ : Fin (l + 1)) = Fin.last l from
                Fin.ext (by simp [hil]), hwl]; exact had
      · rintro ⟨l, hl, hpos, w, hw0, hwl, hws, hwa⟩; by_cases hlk : l ≤ k' + 1
        · exact Or.inl ((ih b).2 ⟨l, hlk, hpos, w, hw0, hwl, hws, hwa⟩)
        · obtain rfl : l = k' + 2 := by omega
          refine Or.inr ⟨hwl ▸ hws _, (w ⟨k' + 1, by omega⟩).1, Fin.isLt _, ?_, ?_⟩
          · refine (ih ⟨(w ⟨k' + 1, by omega⟩).1, Fin.isLt _⟩).2 ⟨k' + 1, le_rfl, Nat.succ_pos _,
              fun i ↦ w ⟨i.1, by omega⟩, hw0, rfl, fun i ↦ hws _, fun i ↦ hwa ⟨i.1, by omega⟩⟩
          · rw [hadj ⟨(w ⟨k' + 1, by omega⟩).1, Fin.isLt _⟩ b, Fin.eta, ← hwl]
            exact hwa ⟨k' + 1, by omega⟩

private lemma reachWalk_minimize {N : ℕ} {adj : Fin N → Fin N → Bool} {selfOk : Fin N → Bool}
    {start : Fin N} {l : ℕ} (hw : ReachWalk N adj selfOk start start l) :
    ∃ l', l' ≤ min l N ∧ ReachWalk N adj selfOk start start l' := by
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    by_cases hlN : l ≤ N; · exact ⟨l, le_min le_rfl hlN, hw⟩
    · have hNlt : N < l := Nat.lt_of_not_ge hlN; rcases hw with ⟨_, w, hw0, hwl, hws, hwa⟩
      obtain ⟨x, y, hne, hxy⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin l ↦ w i.castSucc) (by simp [hNlt])
      wlog hlt : x < y generalizing x y
      · exact this y x hne.symm hxy.symm (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
      let i := x.1; let j := y.1; have hij : i < j := hlt; have hj : j < l := y.2
      by_cases hi0 : i = 0
      · have hwj : w ⟨j, by omega⟩ = start := by
          have hxy' : w x.castSucc = w y.castSucc := hxy
          rw [show x.castSucc = 0 from Fin.ext hi0, hw0] at hxy'; exact hxy'.symm
        obtain ⟨l', hl', hw''⟩ := ih j (by omega) ⟨by omega, fun t ↦ w ⟨t.1, by omega⟩, hw0,
          hwj, fun t ↦ hws _, fun t ↦ hwa ⟨t.1, by omega⟩⟩
        exact ⟨l', hl'.trans (min_le_min (by omega) le_rfl), hw''⟩
      · let l'' := l - (j - i)
        let w'' : Fin (l'' + 1) → Fin N := fun t ↦
          if h : t.1 ≤ i then w ⟨t.1, by omega⟩ else w ⟨t.1 + (j - i), by omega⟩
        have hw''l : w'' (Fin.last l'') = start := by
          dsimp [w'']; rw [dite_eq_right (by omega : ¬ (l'' ≤ i)),
            show (⟨l'' + (j - i), by omega⟩ : Fin (l + 1)) = Fin.last l from
              Fin.ext (by dsimp [l'']; omega)]; exact hwl
        have hw''a : ∀ t : Fin l'', adj (w'' t.castSucc) (w'' t.succ) = true := fun t ↦ by
          dsimp [w'']; by_cases h1 : t.1 + 1 ≤ i
          · rw [dite_eq_left (by omega : t.1 ≤ i), dite_eq_left h1]; exact hwa ⟨t.1, by omega⟩
          · by_cases h2 : t.1 = i
            · rw [dite_eq_left (by omega : t.1 ≤ i), dite_eq_right h1]
              have hwi : w ⟨t.1, by omega⟩ = w ⟨j, by omega⟩ := by
                have hxy' : w x.castSucc = w y.castSucc := hxy
                rw [show (⟨t.1, by omega⟩ : Fin (l + 1)) = x.castSucc from
                  Fin.ext (by simp [i, h2])]; exact hxy'
              rw [hwi, show (⟨t.1 + 1 + (j - i), by omega⟩ : Fin (l + 1)) = ⟨j + 1, by omega⟩ from
                Fin.ext (by simp [i, h2]; omega)]; exact hwa ⟨j, hj⟩
            · rw [dite_eq_right (by omega : ¬ (t.1 ≤ i)), dite_eq_right h1,
                show (⟨t.1 + (j - i), by omega⟩ : Fin (l + 1)) =
                  (⟨t.1 + (j - i), by omega⟩ : Fin l).castSucc from Fin.ext rfl,
                show (⟨t.1 + 1 + (j - i), by omega⟩ : Fin (l + 1)) =
                  (⟨t.1 + (j - i), by omega⟩ : Fin l).succ from Fin.ext (by simp; omega)]
              exact hwa ⟨t.1 + (j - i), by omega⟩
        obtain ⟨l', hl', hw'''⟩ := ih l'' (by omega) ⟨by omega, w'', by dsimp [w'']; exact hw0,
          hw''l, fun t ↦ by dsimp [w'']; split_ifs <;> exact hws _, hw''a⟩
        exact ⟨l', hl'.trans (min_le_min (by omega) le_rfl), hw'''⟩

/-- Decides whether `(D, targetTile, m, n)` admits a periodic tiling when `m ≤ 1 ∨ n ≤ 1`
via bounded reachability in `min _ D.numTiles` steps. -/
def hasOneDimPeriodicTiling (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ) : Bool :=
  if m = 0 ∨ n = 0 then false
  else if m = 1 then hasReachCycle D.numTiles (adjOfTable D.numTiles D.vert)
    (selfOfTable D.numTiles D.horiz) targetTile.1 (min n D.numTiles)
  else hasReachCycle D.numTiles (adjOfTable D.numTiles D.horiz)
    (selfOfTable D.numTiles D.vert) targetTile.1 (min m D.numTiles)

lemma hasOneDimPeriodicTiling_def (D : TilingSystem) (targetTile : Fin D.numTiles) (m n : ℕ) :
    hasOneDimPeriodicTiling D targetTile m n =
      (if m = 0 ∨ n = 0 then false
      else if m = 1 then hasReachCycle D.numTiles (adjOfTable D.numTiles D.vert)
        (selfOfTable D.numTiles D.horiz) targetTile.1 (min n D.numTiles)
      else hasReachCycle D.numTiles (adjOfTable D.numTiles D.horiz)
        (selfOfTable D.numTiles D.vert) targetTile.1 (min m D.numTiles)) := by
  unfold hasOneDimPeriodicTiling; rfl

private lemma cycle_walk_of_periodic_row {N l : ℕ} (hl : 0 < l) (row : Fin l → Fin N)
    (j : Fin l) {adj : Fin N → Fin N → Bool} {selfOk : Fin N → Bool} {target : Fin N}
    (htarg : row j = target) (hself : ∀ y, selfOk (row y) = true)
    (hadj : ∀ (y : ℕ) (hy : y + 1 < l), adj (row ⟨y, by omega⟩) (row ⟨y + 1, hy⟩) = true)
    (hwrap : adj (row ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩) (row ⟨0, hl⟩) = true) :
    ∃ l', l' ≤ min l N ∧ ReachWalk N adj selfOk target target l' := by
  let w : Fin (l + 1) → Fin N := fun t ↦ row ⟨(j.1 + t.1) % l, Nat.mod_lt _ hl⟩
  have hw0 : w 0 = target := by dsimp [w]; simp only [Nat.mod_eq_of_lt j.2, Fin.eta]; exact htarg
  have hwl : w (Fin.last l) = target := by
    dsimp [w]; simp only [Nat.add_mod_right, Nat.mod_eq_of_lt j.2, Fin.eta]; exact htarg
  have hwa : ∀ t : Fin l, adj (w t.castSucc) (w t.succ) = true := fun t ↦ by
    dsimp [w]; set u := (j.1 + t.1) % l; have hu : u < l := Nat.mod_lt _ hl
    by_cases hu1 : u + 1 < l
    · have hm : (j.1 + (t.1 + 1)) % l = u + 1 := by
        rw [show j.1 + (t.1 + 1) = (j.1 + t.1) + 1 by omega, Nat.add_mod,
          show (j.1 + t.1) % l = u from rfl, Nat.mod_eq_of_lt (by omega : 1 < l),
          Nat.mod_eq_of_lt hu1]
      simpa [u, hm] using hadj u hu1
    · have hul : u = l - 1 := by omega
      have hm : (j.1 + (t.1 + 1)) % l = 0 := by
        rw [show j.1 + (t.1 + 1) = (j.1 + t.1) + 1 by omega, Nat.add_mod,
          show (j.1 + t.1) % l = l - 1 from hul]
        rcases eq_or_ne l 1 with rfl | hl1
        · simp
        · rw [Nat.mod_eq_of_lt (by omega : 1 < l), show l - 1 + 1 = l by omega, Nat.mod_self]
      simpa [u, hul, hm] using hwrap
  exact reachWalk_minimize ⟨hl, w, hw0, hwl, fun t ↦ hself _, hwa⟩

private lemma hasReachCycle_oneDim_iff (N : ℕ) (adj : Fin N → Fin N → Bool)
    (selfOk : Fin N → Bool) (target : Fin N) (bound : ℕ) :
    hasReachCycle N (adjOfTable N adj) (selfOfTable1 N selfOk) target.1 (min bound N) = true ↔
    ∃ (l : ℕ) (_ : 0 < l) (_ : l ≤ bound) (row : Fin l → Fin N),
      (∀ y, selfOk (row y) = true) ∧
      (∀ y (hy : y + 1 < l), adj (row ⟨y, by omega⟩) (row ⟨y + 1, hy⟩) = true) ∧
      (∀ hl : 0 < l, adj (row ⟨l - 1, Nat.sub_lt hl Nat.one_pos⟩) (row ⟨0, hl⟩) = true) ∧
      ∃ j : Fin l, row j = target := by
  rw [hasReachCycle, iterUnary_reachCycleStep_spec N adj selfOk target _ _]
  constructor
  · rintro ⟨l, hl, hpos, w, hw0, hwl, hws, hwa⟩
    refine ⟨l, hpos, hl.trans (min_le_left _ _), fun y ↦ w y.castSucc, fun y ↦ hws y.castSucc,
      fun y hy ↦ hwa ⟨y, by omega⟩, fun _ ↦ ?_, ⟨0, hpos⟩, hw0⟩
    have he := hwa ⟨l - 1, Nat.sub_lt hpos Nat.one_pos⟩
    rwa [show (⟨l - 1, Nat.sub_lt hpos Nat.one_pos⟩ : Fin l).succ = Fin.last l from
      Fin.ext (by simp; omega), hwl, ← hw0] at he
  · rintro ⟨l, hl, hlb, row, hself, hadj, hwrap, j, hj⟩
    obtain ⟨l', hl', hw'⟩ := cycle_walk_of_periodic_row hl row j hj hself hadj (hwrap hl)
    exact ⟨l', hl'.trans (min_le_min hlb le_rfl), hw'⟩

theorem hasOneDimPeriodicTiling_eq_true_iff (D : TilingSystem) (targetTile : Fin D.numTiles)
    {m n : ℕ} (hmn : m ≤ 1 ∨ n ≤ 1) :
    hasOneDimPeriodicTiling D targetTile m n = true ↔
      (⟨D, targetTile, m, n⟩ : PeriodicBoundedTilingInst) ∈ periodicBoundedTilingLang := by
  rw [hasOneDimPeriodicTiling_def, mem_periodicBoundedTilingLang_iff]; dsimp only
  by_cases h0 : m = 0 ∨ n = 0
  · simp only [h0, ↓reduceIte, Bool.false_eq_true, false_iff]; rintro ⟨_, _, _, _, _, _, _⟩; omega
  · simp only [h0, ↓reduceIte]; by_cases hm1 : m = 1
    · subst hm1; simp only [↓reduceIte, selfOfTable_eq_selfOfTable1,
        hasReachCycle_oneDim_iff D.numTiles D.vert (fun a ↦ D.horiz a a) targetTile n]
      refine ⟨fun ⟨l, hl, hln, row, hself, hadj, hwrap, j, hj⟩ ↦
          ⟨1, l, Nat.one_pos, le_rfl, hl, hln, fun _ y ↦ row y, ?_, 0, j, hj⟩, ?_⟩
      · rw [isPeriodicTiling_def, isValidTiling_def]
        exact ⟨⟨fun _ hx _ ↦ by omega, fun _ y hy ↦ hadj y hy⟩, fun _ y ↦ hself y,
          fun _ hl' ↦ hwrap hl'⟩
      · rintro ⟨k, l, hk, _, hl, hln, f, hper, i, j, hij⟩; obtain rfl : k = 1 := by omega
        rw [Subsingleton.elim i 0] at hij; rw [isPeriodicTiling_def, isValidTiling_def] at hper
        exact ⟨l, hl, hln, f 0, fun y ↦ by simpa using hper.2.1 hk y,
          fun y hy ↦ hper.1.2 0 y hy, fun hl' ↦ hper.2.2 0 hl', j, hij⟩
    · have hn1 : n = 1 := by omega
      simp only [hm1, ↓reduceIte, selfOfTable_eq_selfOfTable1,
        hasReachCycle_oneDim_iff D.numTiles D.horiz (fun a ↦ D.vert a a) targetTile m]
      refine ⟨fun ⟨k, hk, hkm, row, hself, hadj, hwrap, i, hi⟩ ↦
          ⟨k, 1, hk, hkm, Nat.one_pos, hn1 ▸ le_rfl, fun x _ ↦ row x, ?_, i, 0, hi⟩, ?_⟩
      · rw [isPeriodicTiling_def, isValidTiling_def]
        exact ⟨⟨fun x hx _ ↦ hadj x hx, fun _ _ hy ↦ by omega⟩, fun hk' _ ↦ hwrap hk',
          fun x _ ↦ hself x⟩
      · rintro ⟨k, l, hk, hkm, hl, _, f, hper, i, j, hij⟩; obtain rfl : l = 1 := by omega
        rw [Subsingleton.elim j 0] at hij; rw [isPeriodicTiling_def, isValidTiling_def] at hper
        exact ⟨k, hk, hkm, fun x ↦ f x 0, fun x ↦ by simpa using hper.2.2 x hl,
          fun x hx ↦ hper.1.1 x hx 0, fun hk' ↦ hper.2.1 hk' 0, i, hij⟩

/-- Complete polynomial-time reduction from `Periodic Bounded Tiling` to the complement of
`Bounded CI Implication`. -/
def reducePeriodicToCI (inst : PeriodicBoundedTilingInst) : BoundedCIInst :=
  if 2 ≤ inst.maxWidth ∧ 2 ≤ inst.maxHeight then
    compileAEIP inst.D inst.targetTile inst.maxWidth inst.maxHeight false 1 1
  else if hasOneDimPeriodicTiling inst.D inst.targetTile inst.maxWidth inst.maxHeight then
    trivFalseCIInst
  else trivTrueCIInst

lemma reducePeriodicToCI_def (inst : PeriodicBoundedTilingInst) :
    reducePeriodicToCI inst =
      (if 2 ≤ inst.maxWidth ∧ 2 ≤ inst.maxHeight then
        compileAEIP inst.D inst.targetTile inst.maxWidth inst.maxHeight false 1 1
      else if hasOneDimPeriodicTiling inst.D inst.targetTile inst.maxWidth inst.maxHeight then
        trivFalseCIInst
      else trivTrueCIInst) := by unfold reducePeriodicToCI; rfl

/-- Complete polynomial-time reduction from `Power-of-two Periodic Bounded Tiling` to the
complement of `Constant-bounded CI Implication`. -/
def reducePowTwoToConstCI (inst : PowTwoPeriodicTilingInst) : BoundedCIInst :=
  if 1 ≤ inst.expWidth ∧ 1 ≤ inst.expHeight then
    compileAEIP inst.D inst.targetTile (2 ^ inst.expWidth) (2 ^ inst.expHeight) true
      inst.expWidth inst.expHeight
  else if hasOneDimPeriodicTiling inst.D inst.targetTile
      (2 ^ inst.expWidth) (2 ^ inst.expHeight) then trivFalseCIInst else trivTrueCIInst

lemma reducePowTwoToConstCI_def (inst : PowTwoPeriodicTilingInst) :
    reducePowTwoToConstCI inst =
      (if 1 ≤ inst.expWidth ∧ 1 ≤ inst.expHeight then
        compileAEIP inst.D inst.targetTile (2 ^ inst.expWidth) (2 ^ inst.expHeight) true
          inst.expWidth inst.expHeight
      else if hasOneDimPeriodicTiling inst.D inst.targetTile
          (2 ^ inst.expWidth) (2 ^ inst.expHeight) then trivFalseCIInst else trivTrueCIInst) := by
  unfold reducePowTwoToConstCI; rfl

theorem isConstantBounded_reducePowTwoToConstCI (inst : PowTwoPeriodicTilingInst) :
    (reducePowTwoToConstCI inst).IsConstantBounded := by
  rw [reducePowTwoToConstCI_def]; split_ifs
  · exact isConstantBounded_compileAEIP _ _ _ _ _ _
  · exact isConstantBounded_trivFalseCIInst
  · exact isConstantBounded_trivTrueCIInst

end OneDimAndReductions

section ReachAndBinaryHelpers

private lemma p_fst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb
private lemma p_snd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb
private lemma p_const {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b
private lemma c_bin {α β γ δ αΓ βΓ γΓ δΓ : Type} [Finite βΓ] [Finite γΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} {ec : γ → List γΓ} {ed : δ → List δΓ} {f : α → β} {g : α → γ}
    {op : β × γ → δ} (h : ComputableInPolyTime (encodeProdList eb ec) ed op)
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime ea ec g) :
    ComputableInPolyTime ea ed (fun x ↦ op (f x, g x)) := (hf.prodMk hg).comp h
private lemma p_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  c_bin computableInPolyTime_add_unary hf hg
private lemma p_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  c_bin computableInPolyTime_sub_unary hf hg
private lemma p_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  c_bin computableInPolyTime_mul_unary hf hg
private lemma p_div {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  c_bin computableInPolyTime_div_unary hf hg
private lemma p_mod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  c_bin computableInPolyTime_mod_unary hf hg
private lemma p_lt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  c_bin computableInPolyTime_lt_unary hf hg
private lemma p_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  c_bin computableInPolyTime_eq_unary hf hg

lemma computableInPolyTime_hasReachCycle {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fN fStart fSteps : α → ℕ} {fAdj : α × (ℕ × ℕ) → Bool} {fSelf : α × ℕ → Bool}
    (hfN : ComputableInPolyTime ea unaryUnit fN)
    (hfStart : ComputableInPolyTime ea unaryUnit fStart)
    (hfSteps : ComputableInPolyTime ea unaryUnit fSteps)
    (hfAdj : ComputableInPolyTime (encodeProdList ea (encodeProdList unaryUnit unaryUnit))
      encodeBool fAdj)
    (hfSelf : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool fSelf) :
    ComputableInPolyTime ea encodeBool (fun x ↦ hasReachCycle (fN x)
      (fun a b ↦ fAdj (x, (a, b))) (fun a ↦ fSelf (x, a)) (fStart x) (fSteps x)) := by
  let encQ := encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool)
  let encQB := encodeProdList encQ unaryUnit
  have hx : ComputableInPolyTime encQB ea (fun r ↦ r.1.1.1) := (p_fst.comp p_fst).comp p_fst
  have hk : ComputableInPolyTime encQB unaryUnit (fun r ↦ r.1.1.2) :=
    (p_fst.comp p_fst).comp p_snd
  have hcur : ComputableInPolyTime encQB id (fun r ↦ r.1.2) := p_fst.comp p_snd
  have hb : ComputableInPolyTime encQB unaryUnit (fun r ↦ r.2) := p_snd
  have hany := (hx.comp hfN).exists_lt ((c_bin computableInPolyTime_list_getD (p_fst.comp hcur)
    p_snd).and (((p_fst.comp hx).prodMk (p_snd.prodMk (p_fst.comp hb))).comp hfAdj))
  have hbit := (c_bin computableInPolyTime_list_getD hcur hb).or (((hx.prodMk hb).comp hfSelf).and
    ((p_eq hk (p_const 0)).ite (((hx.prodMk (hx.comp hfStart)).comp hfSelf).and
      ((hx.prodMk ((hx.comp hfStart).prodMk hb)).comp hfAdj)) hany))
  have hstep : ComputableInPolyTime encQ id (fun q ↦ reachCycleStep (fN q.1.1)
      (fun a b ↦ fAdj (q.1.1, (a, b))) (fun a ↦ fSelf (q.1.1, a)) (fStart q.1.1) q.1.2 q.2) :=
    ((p_fst.comp (p_fst.comp hfN)).build_bool_list hbit).of_eq fun q ↦ by simp [reachCycleStep]
  let initFn : α → List Bool := fun x ↦ List.replicate (fN x) false
  let stepFn : (α × ℕ) × List Bool → List Bool := fun q ↦ reachCycleStep (fN q.1.1)
    (fun a b ↦ fAdj (q.1.1, (a, b))) (fun a ↦ fSelf (q.1.1, a)) (fStart q.1.1) q.1.2 q.2
  rcases hfN.exists_output_length_poly with ⟨BN, hBN⟩
  have hiter := hfSteps.iterate_unary
    (c_bin computableInPolyTime_list_replicate hfN (p_const false)) hstep BN fun x j _ ↦ by
    cases j with
    | zero => simpa [initFn, length_unaryUnit] using hBN x
    | succ k => rw [iterUnary_succ]; simpa [stepFn, reachCycleStep, length_unaryUnit] using hBN x
  refine (c_bin computableInPolyTime_list_getD hiter hfStart).of_eq fun x ↦ ?_
  have hst : ∀ j, iterUnary stepFn initFn x j = iterUnary (fun q ↦ reachCycleStep (fN x)
      (fun a b ↦ fAdj (x, (a, b))) (fun a ↦ fSelf (x, a)) (fStart x) q.1.2 q.2)
      (fun _ ↦ List.replicate (fN x) false) () j := fun j ↦ by
    induction j with
    | zero => simp [iterUnary_zero, initFn]
    | succ k ih => simp [iterUnary_succ, ih, stepFn]
  dsimp only; rw [hst (fSteps x)]; rfl

private lemma p_comp {α β γ αΓ βΓ γΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {ec : γ → List γΓ} {f : α → β} {g : β → γ}
    (hf : ComputableInPolyTime ea eb f) (hg : ComputableInPolyTime eb ec g) :
    ComputableInPolyTime ea ec (fun x ↦ g (f x)) :=
  (hf.comp hg).of_eq fun _ ↦ Function.comp_apply

private lemma powBoundAt_false_eq (l bY bG j : ℕ) :
    powBoundAt false l bY bG j =
      if j < l * constWidth false bY then varBound false bY
      else if j < l * constWidth false bY + 4 * constWidth false bG then varBound false bG
      else varBound false bY := rfl

private lemma prod2BoundAt_false_eq (b₀ b₁ bG j : ℕ) :
    prod2BoundAt false b₀ b₁ bG j =
      if j < constWidth false b₀ then varBound false b₀
      else if j < constWidth false b₀ + constWidth false b₁ then varBound false b₁
      else if j < constWidth false b₀ + constWidth false b₁ + 4 * constWidth false bG then
        varBound false bG
      else if j < 4 * constWidth false b₀ + constWidth false b₁ + 4 * constWidth false bG then
        varBound false b₀
      else varBound false b₁ := rfl

private lemma gesqrtBoundAt_false_eq (bY bG j : ℕ) :
    gesqrtBoundAt false bY bG j =
      if j < 2 * constWidth false bG then varBound false bG
      else if j < 2 * constWidth false bG + 5 * constWidth false bY then varBound false bY
      else if j < 7 * constWidth false bG + 5 * constWidth false bY then varBound false bG
      else varBound false bY := rfl

private lemma leBoundAt_false_eq (bY bZ j : ℕ) :
    leBoundAt false bY bZ j =
      (let bU := bY * bZ; let wU := constWidth false bU; let vP := prod2Vars false bY bZ bU
      if j < wU then varBound false bU
      else if j < wU + vP then prod2BoundAt false bY bZ bU (j - wU)
      else gesqrtBoundAt false bZ bU (j - wU - vP)) := rfl

private lemma unifKBoundAt_false_eq (k p₁ q₁ p₂ q₂ j : ℕ) :
    unifKBoundAt false k p₁ q₁ p₂ q₂ j =
      (let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
      let w2 := constWidth false 2; let wV1 := constWidth false bV1
      let wV2 := constWidth false bV2; let wW1 := constWidth false bW1
      let wW2 := constWidth false bW2; let c0 := w2 + wV1 + wV2 + wW1 + wW2
      let c1 := c0 + unifEqVars false 2; let c2 := c1 + unifVars false k
      let c3 := c2 + powVars false p₁ 2 bV1; let c4 := c3 + powVars false q₁ k bW1
      let c5 := c4 + leVars false bV1 bW1; let c6 := c5 + powVars false p₂ 2 bV2
      let c7 := c6 + powVars false q₂ k bW2
      if j < w2 then varBound false 2
      else if j < w2 + wV1 then varBound false bV1
      else if j < w2 + wV1 + wV2 then varBound false bV2
      else if j < w2 + wV1 + wV2 + wW1 then varBound false bW1
      else if j < c0 then varBound false bW2
      else if j < c1 then unifEqBoundAt false 2
      else if j < c2 then unifBoundAt false k
      else if j < c3 then powBoundAt false p₁ 2 bV1 (j - c2)
      else if j < c4 then powBoundAt false q₁ k bW1 (j - c3)
      else if j < c5 then leBoundAt false bV1 bW1 (j - c4)
      else if j < c6 then powBoundAt false p₂ 2 bV2 (j - c5)
      else if j < c7 then powBoundAt false q₂ k bW2 (j - c6)
      else leBoundAt false bW2 bV2 (j - c7)) := rfl

private lemma flipBoundAt_false_eq (j : ℕ) :
    flipBoundAt false j =
      (let w4 := constWidth false 4; let w3 := constWidth false 3; let c0 := w4 + w3 + w3
      let c1 := c0 + unifKVars false 4 5 3 9 4; let c2 := c1 + unifKVars false 2 1 2 3 2
      let c3 := c2 + unifKVars false 3 3 2 5 3
      if j < w4 then varBound false 4
      else if j < c0 then varBound false 3
      else if j < c1 then unifKBoundAt false 4 5 3 9 4 (j - c0)
      else if j < c2 then unifKBoundAt false 2 1 2 3 2 (j - c1)
      else if j < c3 then unifKBoundAt false 3 3 2 5 3 (j - c2)
      else unifKBoundAt false 3 3 2 5 3 (j - c3)) := rfl

private lemma satBaseBoundAt_false_eq (kU p₁ q₁ p₂ q₂ j : ℕ) :
    satBaseBoundAt false kU p₁ q₁ p₂ q₂ j =
      (let wU := constWidth false kU
      if j < wU then varBound false kU else unifKBoundAt false kU p₁ q₁ p₂ q₂ (j - wU)) := rfl

private lemma p_powBoundAt_false {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (l bY bG : ℕ)
    {fj : α → ℕ} (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ powBoundAt false l bY bG (fj x)) := by
  let wY := constWidth false bY; let wG := constWidth false bG
  exact ((p_lt hj (p_const (l * wY))).ite (p_const (varBound false bY))
    ((p_lt hj (p_const (l * wY + 4 * wG))).ite (p_const (varBound false bG))
      (p_const (varBound false bY)))).of_eq fun _ ↦ by
    rw [powBoundAt_false_eq]; simp only [decide_eq_true_eq]; rfl

private lemma p_prod2BoundAt_false {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (b₀ b₁ bG : ℕ)
    {fj : α → ℕ} (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ prod2BoundAt false b₀ b₁ bG (fj x)) := by
  let w₀ := constWidth false b₀; let w₁ := constWidth false b₁; let wG := constWidth false bG
  exact ((p_lt hj (p_const w₀)).ite (p_const (varBound false b₀))
    ((p_lt hj (p_const (w₀ + w₁))).ite (p_const (varBound false b₁))
    ((p_lt hj (p_const (w₀ + w₁ + 4 * wG))).ite (p_const (varBound false bG))
    ((p_lt hj (p_const (4 * w₀ + w₁ + 4 * wG))).ite (p_const (varBound false b₀))
      (p_const (varBound false b₁)))))).of_eq fun _ ↦ by
    rw [prod2BoundAt_false_eq]; simp only [decide_eq_true_eq]; rfl

private lemma p_gesqrtBoundAt_false {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (bY bG : ℕ)
    {fj : α → ℕ} (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ gesqrtBoundAt false bY bG (fj x)) := by
  let wY := constWidth false bY; let wG := constWidth false bG
  exact ((p_lt hj (p_const (2 * wG))).ite (p_const (varBound false bG))
    ((p_lt hj (p_const (2 * wG + 5 * wY))).ite (p_const (varBound false bY))
    ((p_lt hj (p_const (7 * wG + 5 * wY))).ite (p_const (varBound false bG))
      (p_const (varBound false bY))))).of_eq fun _ ↦ by
    rw [gesqrtBoundAt_false_eq]; simp only [decide_eq_true_eq]; rfl

private lemma p_leBoundAt_false {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} (bY bZ : ℕ)
    {fj : α → ℕ} (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ leBoundAt false bY bZ (fj x)) := by
  let bU := bY * bZ; let wU := constWidth false bU; let vP := prod2Vars false bY bZ bU
  exact ((p_lt hj (p_const wU)).ite (p_const (varBound false bU))
    ((p_lt hj (p_const (wU + vP))).ite (p_prod2BoundAt_false bY bZ bU (p_sub hj (p_const wU)))
      (p_gesqrtBoundAt_false bZ bU (p_sub (p_sub hj (p_const wU)) (p_const vP))))).of_eq fun _ ↦ by
    rw [leBoundAt_false_eq]; simp only [decide_eq_true_eq]; rfl

private lemma p_unifKBoundAt_false {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (k p₁ q₁ p₂ q₂ : ℕ) {fj : α → ℕ} (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ unifKBoundAt false k p₁ q₁ p₂ q₂ (fj x)) := by
  let bV1 := 2 ^ p₁; let bV2 := 2 ^ p₂; let bW1 := k ^ q₁; let bW2 := k ^ q₂
  let w2 := constWidth false 2; let wV1 := constWidth false bV1; let wV2 := constWidth false bV2
  let wW1 := constWidth false bW1; let wW2 := constWidth false bW2
  let c0 := w2 + wV1 + wV2 + wW1 + wW2; let c1 := c0 + unifEqVars false 2
  let c2 := c1 + unifVars false k; let c3 := c2 + powVars false p₁ 2 bV1
  let c4 := c3 + powVars false q₁ k bW1; let c5 := c4 + leVars false bV1 bW1
  let c6 := c5 + powVars false p₂ 2 bV2; let c7 := c6 + powVars false q₂ k bW2
  exact ((p_lt hj (p_const w2)).ite (p_const (varBound false 2))
    ((p_lt hj (p_const (w2 + wV1))).ite (p_const (varBound false bV1))
    ((p_lt hj (p_const (w2 + wV1 + wV2))).ite (p_const (varBound false bV2))
    ((p_lt hj (p_const (w2 + wV1 + wV2 + wW1))).ite (p_const (varBound false bW1))
    ((p_lt hj (p_const c0)).ite (p_const (varBound false bW2))
    ((p_lt hj (p_const c1)).ite (p_const (unifEqBoundAt false 2))
    ((p_lt hj (p_const c2)).ite (p_const (unifBoundAt false k))
    ((p_lt hj (p_const c3)).ite (p_powBoundAt_false p₁ 2 bV1 (p_sub hj (p_const c2)))
    ((p_lt hj (p_const c4)).ite (p_powBoundAt_false q₁ k bW1 (p_sub hj (p_const c3)))
    ((p_lt hj (p_const c5)).ite (p_leBoundAt_false bV1 bW1 (p_sub hj (p_const c4)))
    ((p_lt hj (p_const c6)).ite (p_powBoundAt_false p₂ 2 bV2 (p_sub hj (p_const c5)))
    ((p_lt hj (p_const c7)).ite (p_powBoundAt_false q₂ k bW2 (p_sub hj (p_const c6)))
      (p_leBoundAt_false bW2 bV2 (p_sub hj (p_const c7))))))))))))))).of_eq fun _ ↦ by
    rw [unifKBoundAt_false_eq]; simp only [decide_eq_true_eq]; rfl

private lemma p_flipBoundAt_false {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} {fj : α → ℕ}
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ flipBoundAt false (fj x)) := by
  let w4 := constWidth false 4; let w3 := constWidth false 3; let c0 := w4 + w3 + w3
  let c1 := c0 + unifKVars false 4 5 3 9 4; let c2 := c1 + unifKVars false 2 1 2 3 2
  let c3 := c2 + unifKVars false 3 3 2 5 3
  exact ((p_lt hj (p_const w4)).ite (p_const (varBound false 4))
    ((p_lt hj (p_const c0)).ite (p_const (varBound false 3))
    ((p_lt hj (p_const c1)).ite (p_unifKBoundAt_false 4 5 3 9 4 (p_sub hj (p_const c0)))
    ((p_lt hj (p_const c2)).ite (p_unifKBoundAt_false 2 1 2 3 2 (p_sub hj (p_const c1)))
    ((p_lt hj (p_const c3)).ite (p_unifKBoundAt_false 3 3 2 5 3 (p_sub hj (p_const c2)))
      (p_unifKBoundAt_false 3 3 2 5 3 (p_sub hj (p_const c3)))))))).of_eq fun _ ↦ by
    rw [flipBoundAt_false_eq]; simp only [decide_eq_true_eq]; rfl

private lemma p_satBaseBoundAt_false {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    (kU p₁ q₁ p₂ q₂ : ℕ) {fj : α → ℕ} (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ satBaseBoundAt false kU p₁ q₁ p₂ q₂ (fj x)) := by
  let wU := constWidth false kU
  exact ((p_lt hj (p_const wU)).ite (p_const (varBound false kU))
    (p_unifKBoundAt_false kU p₁ q₁ p₂ q₂ (p_sub hj (p_const wU)))).of_eq fun _ ↦ by
    rw [satBaseBoundAt_false_eq]; simp only [decide_eq_true_eq]; rfl

private lemma p_aeipBoundAt_nonconst {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fN fj : α → ℕ} {fm fn : α → ℕ}
    (hN : ComputableInPolyTime ea unaryUnit fN)
    (hm : ComputableInPolyTime ea encodeBinaryNat fm)
    (hn : ComputableInPolyTime ea encodeBinaryNat fn)
    (hj : ComputableInPolyTime ea unaryUnit fj) :
    ComputableInPolyTime ea encodeBinaryNat
      (fun x ↦ aeipBoundAt (fN x) (fm x) (fn x) false 1 1 (fj x)) := by
  let vU2 := unifKVars false 2 1 2 3 2; let vFl := flipVars false
  let vS2 := satBaseVars false 2 1 2 3 2; let vS3 := satBaseVars false 3 3 2 5 3
  let vS105 := satBaseVars false 105 114 17 47 7
  let hk := p_mul (p_const 4) hN
  let hr1 : ℕ := 6; let hr2 : ℕ := 12; let hr3 : ℕ := 21
  let hr4 := p_add (p_const hr3) (p_mul (p_const 3) (p_add hk (p_const 1)))
  let hr5 := p_add hr4 (p_mul (p_add hk (p_const 4)) (p_const vU2))
  let hr6 := p_add hr5 (p_mul (p_mul (p_const 2) (p_add hk (p_const 1))) (p_const vFl))
  let hr7 := p_add hr6 (p_const (4 * vS2))
  let hr8 := p_add hr7 (p_mul (p_add (p_mul (p_mul (p_const 8) hk) hk) (p_const 2)) (p_const vS3))
  exact ((p_lt hj (p_const hr1)).ite hm
    ((p_lt hj (p_const hr2)).ite hn
    ((p_lt hj hr4).ite (p_const 2)
    ((p_lt hj hr5).ite (p_unifKBoundAt_false 2 1 2 3 2 (p_mod (p_sub hj hr4) (p_const vU2)))
    ((p_lt hj hr6).ite (p_flipBoundAt_false (p_mod (p_sub hj hr5) (p_const vFl)))
    ((p_lt hj hr7).ite (p_satBaseBoundAt_false 2 1 2 3 2 (p_mod (p_sub hj hr6) (p_const vS2)))
    ((p_lt hj hr8).ite (p_satBaseBoundAt_false 3 3 2 5 3 (p_mod (p_sub hj hr7) (p_const vS3)))
      (p_satBaseBoundAt_false 105 114 17 47 7
        (p_mod (p_sub hj hr8) (p_const vS105)))))))))).of_eq fun _ ↦ by
    rw [aeipBoundAt_def]; simp only [decide_eq_true_eq]; rfl

end ReachAndBinaryHelpers

section ReducePeriodicToCI

private lemma parseSingleton_props (n : ℕ) (rest : List Bool) :
    let L := encodeBinaryNatList [n] ++ rest
    let p₀ := (encodeBinaryNat n).length
    (encodeBinaryNatList [n]).length = 2 * p₀ + 2 ∧ parseNumLen L = p₀ ∧
    parseNumBits L = encodeBinaryNat n ∧ parseDropHead L = rest ∧
    ∀ i, L.getD (2 * p₀ + 2 + i) false = rest.getD i false := by
  intro L p₀
  have hfm : ∀ bs : List Bool, (bs.flatMap fun b ↦ [true, b]).length = 2 * bs.length := fun bs ↦ by
    induction bs with | nil => rfl | cons _ _ ih => simp; omega
  have hlen : (encodeBinaryNatList [n]).length = 2 * p₀ + 2 := by
    rw [encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_nil, List.length_append, hfm]
    simp [p₀]
  have hget : ∀ (bs r : List Bool) (q : ℕ),
      (q < bs.length → (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q) false = true ∧
        (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * q + 1) false = bs.getD q false) ∧
      (bs.flatMap (fun b ↦ [true, b]) ++ r).getD (2 * bs.length + q) false = r.getD q false := by
    intro bs r; induction bs with
    | nil => intro q; exact ⟨fun h ↦ by simp at h, by simp⟩
    | cons b bs ih =>
      intro q; refine ⟨fun hq ↦ ?_, ?_⟩
      · cases q with
        | zero => simp
        | succ q' =>
          simpa [show 2 * (q' + 1) = 2 * q' + 2 by omega,
            show 2 * (q' + 1) + 1 = (2 * q' + 1) + 2 by omega] using (ih q').1 (by simpa using hq)
      · simpa [show 2 * (bs.length + 1) + q = (2 * bs.length + q) + 2 by omega] using (ih q).2
  have hL : L = (encodeBinaryNat n).flatMap (fun b ↦ [true, b]) ++ ([false, false] ++ rest) := by
    simp [L, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_assoc]
  have hbits0 : ∀ q < p₀, L.getD (2 * q) false = true ∧
      L.getD (2 * q + 1) false = (encodeBinaryNat n).getD q false := fun q hq ↦ by
    rw [hL]; exact (hget _ _ q).1 hq
  have hp0_0 : L.getD (2 * p₀) false = false := by
    rw [hL]; simpa using (hget (encodeBinaryNat n) ([false, false] ++ rest) 0).2
  have hrest : ∀ i, L.getD (2 * p₀ + 2 + i) false = rest.getD i false := fun i ↦ by
    rw [hL]
    simpa [show 2 * p₀ + 2 + i = 2 * p₀ + (i + 2) by omega] using
      (hget (encodeBinaryNat n) ([false, false] ++ rest) (i + 2)).2
  have hLlen : L.length = 2 * p₀ + 2 + rest.length := by rw [List.length_append, hlen]
  have hpLen : parseNumLen L = p₀ := by
    change ((List.range L.length).filter fun p ↦
      (List.range (p + 1)).all fun q ↦ L.getD (2 * q) false).length = p₀
    have hfilt : ∀ m ≤ L.length, ((List.range m).filter fun p ↦
        (List.range (p + 1)).all fun q ↦ L.getD (2 * q) false).length = min m p₀ := by
      intro m; induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm; rw [List.range_succ, List.filter_append, List.length_append, List.filter_cons,
          List.filter_nil]
        by_cases hmp : m < p₀
        · have hall : ((List.range (m + 1)).all fun q ↦ L.getD (2 * q) false) = true := by
            rw [List.all_eq_true]; intro q hq; rw [List.mem_range] at hq
            exact (hbits0 q (by omega)).1
          simp only [hall, ↓reduceIte, List.length_singleton, ihm (by omega)]; omega
        · have hall : ((List.range (m + 1)).all fun q ↦ L.getD (2 * q) false) = false := by
            rw [Bool.eq_false_iff, ne_eq, List.all_eq_true]; push Not
            exact ⟨p₀, List.mem_range.mpr (by omega), by rw [hp0_0]; decide⟩
          simp only [hall, Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero,
            ihm (by omega)]; omega
    rw [hfilt L.length le_rfl]; omega
  have hpBits : parseNumBits L = encodeBinaryNat n := by
    change (List.range (parseNumLen L)).map (fun q ↦ L.getD (2 * q + 1) false) = encodeBinaryNat n
    rw [hpLen]
    apply List.ext_getElem (by simp [p₀]) fun q h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 2 * q + 1 < L.length),
        List.getElem?_eq_getElem h1] using (hbits0 q h1).2
  have hpDrop : parseDropHead L = rest := by
    change (List.range (L.length - (2 * parseNumLen L + 2))).map
      (fun i ↦ L.getD (2 * parseNumLen L + 2 + i) false) = rest
    rw [hpLen]
    apply List.ext_getElem (by simp [hLlen]) fun i h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega : 2 * p₀ + 2 + i < L.length),
        List.getElem?_eq_getElem (by omega : i < rest.length)] using hrest i
  exact ⟨hlen, hpLen, hpBits, hpDrop, hrest⟩

private lemma list_getD_append (xs ys : List Bool) (i : ℕ) :
    (xs ++ ys).getD i false =
      if i < xs.length then xs.getD i false else ys.getD (i - xs.length) false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split_ifs <;> rfl

private lemma flatMap_finRange_getD_entry (N : ℕ) (f : Fin N → Fin N → Bool) (a b : Fin N) :
    ((List.finRange N).flatMap fun i ↦ (List.finRange N).map fun j ↦ f i j).getD
      (a.1 * N + b.1) false = f a b := by
  have haux : ∀ (l : List (Fin N)) (idx : ℕ),
      (l.flatMap fun i ↦ (List.finRange N).map fun j ↦ f i j).getD idx false =
        if h : idx / N < l.length then f l[idx / N] ⟨idx % N, Nat.mod_lt _ (Fin.pos a)⟩
        else false := by
    intro l; induction l with
    | nil => intro idx; simp
    | cons x xs ih =>
      intro idx; rw [List.flatMap_cons, list_getD_append]
      simp only [List.length_map, List.length_finRange, List.length_cons]
      by_cases hlt : idx < N
      · simp [hlt, Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]
      · have hdiv : idx / N = (idx - N) / N + 1 := by
          conv_lhs => rw [show idx = (idx - N) + N by omega]
          rw [Nat.add_div_right _ (Fin.pos a)]
        have hmod : idx % N = (idx - N) % N := by
          conv_lhs => rw [show idx = (idx - N) + N by omega]
          rw [Nat.add_mod_right]
        rw [ite_eq_right_iff.mpr (fun h ↦ (hlt h).elim), ih (idx - N)]
        simp only [hdiv]; split_ifs with h1 h2 <;> try omega
        · congr 1; exact Fin.ext hmod.symm
        · rfl
  rw [haux]
  have hdiv : (a.1 * N + b.1) / N = a.1 := by
    rw [Nat.mul_comm, Nat.mul_add_div (Fin.pos a), Nat.div_eq_of_lt b.2, Nat.add_zero]
  have hmod : (a.1 * N + b.1) % N = b.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  simp [hdiv, hmod]

private lemma parsePeriodicBoundedTilingInst_eq (inst : PeriodicBoundedTilingInst) :
    let L := encodePeriodicBoundedTilingInst inst
    let N := inst.D.numTiles
    let p₀ := (encodeBinaryNat N).length
    parseNumLen L = p₀ ∧ parseNumUnary L = N ∧
    natOfBits (parseNumBits (parseTail L)) = inst.targetTile.1 ∧
    min (natOfBits (parseNumBits (parseTail L))) L.length = inst.targetTile.1 ∧
    natOfBits (parseNumBits (parseDropHead (parseTail L))) = inst.maxWidth ∧
    natOfBits (parseNumBits (parseDropHead (parseDropHead (parseTail L)))) = inst.maxHeight ∧
    (∀ a b : Fin N, L.getD (2 * p₀ + 2 + a.1 * N + b.1) false = inst.D.horiz a b) ∧
    (∀ a b : Fin N, L.getD (2 * p₀ + 2 + N * N + a.1 * N + b.1) false = inst.D.vert a b) := by
  intro L N p₀
  let H := (List.finRange N).flatMap fun a ↦ (List.finRange N).map fun b ↦ inst.D.horiz a b
  let V := (List.finRange N).flatMap fun a ↦ (List.finRange N).map fun b ↦ inst.D.vert a b
  let T := encodeBinaryNatList [inst.targetTile.1, inst.maxWidth, inst.maxHeight]
  have hL : L = encodeBinaryNatList [N] ++ (H ++ V ++ T) := by
    rw [show L = encodePeriodicBoundedTilingInst inst from rfl,
      encodePeriodicBoundedTilingInst_def, encodeTilingSystem_def]
    simp only [H, V, T, N, encodeBinaryNatList_cons, encodeBinaryNatList_nil, List.append_assoc]
  obtain ⟨hlen0, hpLen, hpBits, _, hrest⟩ := parseSingleton_props N (H ++ V ++ T)
  rw [← hL] at hpLen hpBits hrest
  have hlenH : H.length = N * N := by simp [H, List.length_flatMap]
  have hlenV : V.length = N * N := by simp [V, List.length_flatMap]
  have hNleL : N ≤ L.length := by
    have : N ≤ N * N := Nat.le_mul_self N
    rw [hL, List.length_append, List.length_append, List.length_append, hlen0, hlenH, hlenV]
    omega
  have hpUnary : parseNumUnary L = N := by
    change min (natOfBits (parseNumBits L)) L.length = N
    rw [hpBits, natOfBits_encodeBinaryNat]; exact Nat.min_eq_left hNleL
  have hpTail : parseTail L = T := by
    change (List.range (L.length - (2 * parseNumLen L + 2 +
      2 * parseNumUnary L * parseNumUnary L))).map
      (fun i ↦ L.getD (2 * parseNumLen L + 2 + 2 * parseNumUnary L * parseNumUnary L + i) false) = T
    rw [hpLen, hpUnary]
    have hLlen : L.length = 2 * p₀ + 2 + 2 * N * N + T.length := by
      rw [hL, List.length_append, List.length_append, List.length_append, hlen0, hlenH, hlenV]
      ring
    apply List.ext_getElem (by simp [hLlen, p₀]) fun i h1 h2 ↦ by
      simp only [List.length_map, List.length_range] at h1
      simp only [List.getElem_map, List.getElem_range]
      have hg := hrest (H.length + V.length + i)
      rw [show 2 * p₀ + 2 + (H.length + V.length + i) = 2 * p₀ + 2 + 2 * N * N + i by
        rw [hlenH, hlenV]; ring] at hg
      have hHV : (H ++ V ++ T).getD (H.length + V.length + i) false = T.getD i false := by
        rw [list_getD_append (H ++ V) T (H.length + V.length + i)]
        simp only [List.length_append, show ¬ (H.length + V.length + i < H.length + V.length) by
          omega, ↓reduceIte, Nat.add_sub_cancel_left]
      rw [hHV] at hg; dsimp only [p₀] at hg
      simpa [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem
          (by omega : 2 * (encodeBinaryNat N).length + 2 + 2 * N * N + i < L.length),
        List.getElem?_eq_getElem (by omega : i < T.length)] using hg
  have hT_eq : T = encodeBinaryNatList [inst.targetTile.1] ++
      encodeBinaryNatList [inst.maxWidth, inst.maxHeight] := by
    simp [T, encodeBinaryNatList_cons, encodeBinaryNatList_nil]
  obtain ⟨_, _, htBits, hmDrop, _⟩ := parseSingleton_props inst.targetTile.1
    (encodeBinaryNatList [inst.maxWidth, inst.maxHeight])
  rw [← hT_eq] at htBits hmDrop
  have hT2_eq : encodeBinaryNatList [inst.maxWidth, inst.maxHeight] =
      encodeBinaryNatList [inst.maxWidth] ++ encodeBinaryNatList [inst.maxHeight] := by
    simp [encodeBinaryNatList_cons, encodeBinaryNatList_nil]
  obtain ⟨_, _, hmBits, hnDrop, _⟩ := parseSingleton_props inst.maxWidth
    (encodeBinaryNatList [inst.maxHeight])
  rw [← hT2_eq] at hmBits hnDrop
  obtain ⟨_, _, hnBits, _, _⟩ := parseSingleton_props inst.maxHeight []
  rw [List.append_nil] at hnBits
  have htVal : natOfBits (parseNumBits (parseTail L)) = inst.targetTile.1 := by
    rw [hpTail, htBits, natOfBits_encodeBinaryNat]
  refine ⟨hpLen, hpUnary, htVal,
    by rw [htVal]; exact Nat.min_eq_left (inst.targetTile.2.trans_le hNleL).le,
    by rw [hpTail, hmDrop, hmBits, natOfBits_encodeBinaryNat],
    by rw [hpTail, hmDrop, hnDrop, hnBits, natOfBits_encodeBinaryNat], fun a b ↦ ?_, fun a b ↦ ?_⟩
  · have hg := hrest (a.1 * N + b.1)
    have hltH : a.1 * N + b.1 < H.length := by rw [hlenH]; nlinarith [a.2, b.2]
    rw [show 2 * p₀ + 2 + a.1 * N + b.1 = 2 * p₀ + 2 + (a.1 * N + b.1) by omega, hg,
      List.append_assoc, list_getD_append]
    simp only [hltH, ↓reduceIte]; exact flatMap_finRange_getD_entry N inst.D.horiz a b
  · have hg := hrest (H.length + (a.1 * N + b.1))
    rw [hlenH] at hg
    have hltV : a.1 * N + b.1 < V.length := by rw [hlenV]; nlinarith [a.2, b.2]
    have hgeH : ¬ (N * N + (a.1 * N + b.1) < N * N) := by omega
    rw [show 2 * p₀ + 2 + N * N + a.1 * N + b.1 =
      2 * p₀ + 2 + (N * N + (a.1 * N + b.1)) by omega,
      hg, List.append_assoc, list_getD_append, hlenH]
    simp only [hgeH, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [list_getD_append]; simp only [hltV, ↓reduceIte]
    exact flatMap_finRange_getD_entry N inst.D.vert a b

private lemma p_min_binary {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea encodeBinaryNat f)
    (hg : ComputableInPolyTime ea encodeBinaryNat g) :
    ComputableInPolyTime ea encodeBinaryNat (fun x ↦ min (f x) (g x)) :=
  (((hf.prodMk hg).comp computableInPolyTime_le_binary).ite hf hg).of_eq fun x ↦ by
    by_cases h : f x ≤ g x
    · simp only [Function.comp_apply, h, decide_true, ↓reduceIte]; exact (Nat.min_eq_left h).symm
    · simp only [Function.comp_apply, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.min_eq_right (Nat.le_of_not_ge h)).symm

/-- Polynomial-time computability of `reducePeriodicToCI` under `encodePeriodicBoundedTilingInst`
and `encodeBoundedCIInst`. -/
theorem computableInPolyTime_reducePeriodicToCI :
    ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBoundedCIInst
      reducePeriodicToCI := by
  let encL : List Bool → List Bool := id
  have hnatOfBits : ComputableInPolyTime encL encodeBinaryNat natOfBits :=
    computableInPolyTime_stripTrailingFalse.reencode fun L ↦
      (stripTrailingFalse_eq_encodeBinaryNat L).symm
  have hN : ComputableInPolyTime encL unaryUnit parseNumUnary := computableInPolyTime_parseNumUnary
  have hp0 : ComputableInPolyTime encL unaryUnit parseNumLen := computableInPolyTime_parseNumLen
  have hTail : ComputableInPolyTime encL encL parseTail := computableInPolyTime_parseTail
  have htBin : ComputableInPolyTime encL encodeBinaryNat
      (fun L ↦ natOfBits (parseNumBits (parseTail L))) :=
    p_comp (p_comp hTail computableInPolyTime_parseNumBits) hnatOfBits
  have hlenBin : ComputableInPolyTime encL encodeBinaryNat (fun L : List Bool ↦ L.length) :=
    ((computableInPolyTime_length encL).comp computableInPolyTime_unaryToBinary).of_eq
      fun _ ↦ rfl
  have htIdx := computableInPolyTime_binaryToUnaryOfBound (p_min_binary htBin hlenBin)
    (computableInPolyTime_length encL) (fun _ ↦ Nat.min_le_right _ _)
  have hmBin : ComputableInPolyTime encL encodeBinaryNat
      (fun L ↦ natOfBits (parseNumBits (parseDropHead (parseTail L)))) :=
    p_comp (p_comp (p_comp hTail computableInPolyTime_parseDropHead)
      computableInPolyTime_parseNumBits) hnatOfBits
  have hnBin : ComputableInPolyTime encL encodeBinaryNat
      (fun L ↦ natOfBits (parseNumBits (parseDropHead (parseDropHead (parseTail L))))) :=
    p_comp (p_comp (p_comp (p_comp hTail computableInPolyTime_parseDropHead)
      computableInPolyTime_parseDropHead) computableInPolyTime_parseNumBits) hnatOfBits
  let encL2 := encodeProdList encL (encodeProdList unaryUnit unaryUnit)
  have hL2 : ComputableInPolyTime encL2 encL (fun q ↦ q.1) := p_fst
  have ha2 : ComputableInPolyTime encL2 unaryUnit (fun q ↦ q.2.1) := p_comp p_snd p_fst
  have hb2 : ComputableInPolyTime encL2 unaryUnit (fun q ↦ q.2.2) := p_comp p_snd p_snd
  have hN2 := p_comp hL2 hN
  have hp2 := p_comp hL2 hp0
  have hIn2 := (p_lt ha2 hN2).and (p_lt hb2 hN2)
  have hH_tbl : ComputableInPolyTime encL2 encodeBool (fun q : List Bool × (ℕ × ℕ) ↦
      if q.2.1 < parseNumUnary q.1 ∧ q.2.2 < parseNumUnary q.1 then
        q.1.getD (2 * parseNumLen q.1 + 2 + q.2.1 * parseNumUnary q.1 + q.2.2) false
      else false) :=
    (hIn2.ite (c_bin computableInPolyTime_list_getD hL2
      (p_add (p_add (p_add (p_mul (p_const 2) hp2) (p_const 2)) (p_mul ha2 hN2)) hb2))
      (p_const false)).of_eq fun _ ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hV_tbl : ComputableInPolyTime encL2 encodeBool (fun q : List Bool × (ℕ × ℕ) ↦
      if q.2.1 < parseNumUnary q.1 ∧ q.2.2 < parseNumUnary q.1 then
        q.1.getD (2 * parseNumLen q.1 + 2 + parseNumUnary q.1 * parseNumUnary q.1 +
          q.2.1 * parseNumUnary q.1 + q.2.2) false
      else false) :=
    (hIn2.ite (c_bin computableInPolyTime_list_getD hL2
      (p_add (p_add (p_add (p_add (p_mul (p_const 2) hp2) (p_const 2)) (p_mul hN2 hN2))
        (p_mul ha2 hN2)) hb2))
      (p_const false)).of_eq fun _ ↦ by simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hEncL : ComputableInPolyTime encodePeriodicBoundedTilingInst encL
      encodePeriodicBoundedTilingInst :=
    (computableInPolyTime_id encL).reencode fun _ ↦ rfl
  have hEncL_N : ComputableInPolyTime encodePeriodicBoundedTilingInst unaryUnit
      (fun inst ↦ inst.D.numTiles) :=
    (p_comp hEncL hN).of_eq fun inst ↦ (parsePeriodicBoundedTilingInst_eq inst).2.1
  have hEncL_t : ComputableInPolyTime encodePeriodicBoundedTilingInst unaryUnit
      (fun inst ↦ inst.targetTile.1) :=
    (p_comp hEncL htIdx).of_eq fun inst ↦ (parsePeriodicBoundedTilingInst_eq inst).2.2.2.1
  have hEncL_m : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBinaryNat
      (fun inst ↦ inst.maxWidth) :=
    (p_comp hEncL hmBin).of_eq fun inst ↦ (parsePeriodicBoundedTilingInst_eq inst).2.2.2.2.1
  have hEncL_n : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBinaryNat
      (fun inst ↦ inst.maxHeight) :=
    (p_comp hEncL hnBin).of_eq fun inst ↦ (parsePeriodicBoundedTilingInst_eq inst).2.2.2.2.2.1
  have hProdEnc : ComputableInPolyTime
      (encodeProdList encodePeriodicBoundedTilingInst (encodeProdList unaryUnit unaryUnit))
      encL2 (fun q : PeriodicBoundedTilingInst × (ℕ × ℕ) ↦
        (encodePeriodicBoundedTilingInst q.1, q.2)) :=
    (p_comp p_fst hEncL).prodMk p_snd
  have hH_inst : ComputableInPolyTime
      (encodeProdList encodePeriodicBoundedTilingInst (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : PeriodicBoundedTilingInst × (ℕ × ℕ) ↦
        adjOfTable q.1.D.numTiles q.1.D.horiz q.2.1 q.2.2) :=
    (p_comp hProdEnc hH_tbl).of_eq fun ⟨inst, a, b⟩ ↦ by
      obtain ⟨hpLen, hpUnary, _, _, _, _, hH_get, _⟩ := parsePeriodicBoundedTilingInst_eq inst
      rw [adjOfTable_def, hpLen, hpUnary]
      by_cases h : a < inst.D.numTiles ∧ b < inst.D.numTiles
      · rw [ite_eq_left h, dite_eq_left h]; exact hH_get ⟨a, h.1⟩ ⟨b, h.2⟩
      · rw [ite_eq_right h, dite_eq_right h]
  have hV_inst : ComputableInPolyTime
      (encodeProdList encodePeriodicBoundedTilingInst (encodeProdList unaryUnit unaryUnit))
      encodeBool (fun q : PeriodicBoundedTilingInst × (ℕ × ℕ) ↦
        adjOfTable q.1.D.numTiles q.1.D.vert q.2.1 q.2.2) :=
    (p_comp hProdEnc hV_tbl).of_eq fun ⟨inst, a, b⟩ ↦ by
      obtain ⟨hpLen, hpUnary, _, _, _, _, _, hV_get⟩ := parsePeriodicBoundedTilingInst_eq inst
      rw [adjOfTable_def, hpLen, hpUnary]
      by_cases h : a < inst.D.numTiles ∧ b < inst.D.numTiles
      · rw [ite_eq_left h, dite_eq_left h]; exact hV_get ⟨a, h.1⟩ ⟨b, h.2⟩
      · rw [ite_eq_right h, dite_eq_right h]
  have hH_self : ComputableInPolyTime (encodeProdList encodePeriodicBoundedTilingInst unaryUnit)
      encodeBool (fun q : PeriodicBoundedTilingInst × ℕ ↦
        selfOfTable q.1.D.numTiles q.1.D.horiz q.2) :=
    ((p_fst.prodMk (p_snd.prodMk p_snd)).comp hH_inst).of_eq fun ⟨inst, a⟩ ↦ by
      dsimp only [Function.comp_apply, adjOfTable, selfOfTable]
      by_cases h : a < inst.D.numTiles
      · simp only [h, and_self, ↓reduceDIte]
      · simp only [h, and_self, ↓reduceDIte]
  have hV_self : ComputableInPolyTime (encodeProdList encodePeriodicBoundedTilingInst unaryUnit)
      encodeBool (fun q : PeriodicBoundedTilingInst × ℕ ↦
        selfOfTable q.1.D.numTiles q.1.D.vert q.2) :=
    ((p_fst.prodMk (p_snd.prodMk p_snd)).comp hV_inst).of_eq fun ⟨inst, a⟩ ↦ by
      dsimp only [Function.comp_apply, adjOfTable, selfOfTable]
      by_cases h : a < inst.D.numTiles
      · simp only [h, and_self, ↓reduceDIte]
      · simp only [h, and_self, ↓reduceDIte]
  have hBound_inst : ComputableInPolyTime
      (encodeProdList encodePeriodicBoundedTilingInst unaryUnit) encodeBinaryNat
      (fun q : PeriodicBoundedTilingInst × ℕ ↦
        aeipBoundAt q.1.D.numTiles q.1.maxWidth q.1.maxHeight false 1 1 q.2) :=
    p_aeipBoundAt_nonconst
      (fN := fun q : PeriodicBoundedTilingInst × ℕ ↦ q.1.D.numTiles)
      (fm := fun q : PeriodicBoundedTilingInst × ℕ ↦ q.1.maxWidth)
      (fn := fun q : PeriodicBoundedTilingInst × ℕ ↦ q.1.maxHeight)
      (fj := fun q : PeriodicBoundedTilingInst × ℕ ↦ q.2)
      (p_fst.comp hEncL_N) (p_fst.comp hEncL_m) (p_fst.comp hEncL_n) p_snd
  have hMain := computableInPolyTime_compileAEIP_gen (ea := encodePeriodicBoundedTilingInst)
    false (fD := fun inst ↦ inst.D) (ftTile := fun inst ↦ inst.targetTile)
    (fm := fun inst ↦ inst.maxWidth) (fn := fun inst ↦ inst.maxHeight)
    (fN := fun inst ↦ inst.D.numTiles) (ftIdx := fun inst ↦ inst.targetTile.1)
    (fwX := fun _ ↦ 1) (fwY := fun _ ↦ 1)
    (fH := fun q ↦ adjOfTable q.1.D.numTiles q.1.D.horiz q.2.1 q.2.2)
    (fV := fun q ↦ adjOfTable q.1.D.numTiles q.1.D.vert q.2.1 q.2.2)
    (fBound := fun q ↦ aeipBoundAt q.1.D.numTiles q.1.maxWidth q.1.maxHeight false 1 1 q.2)
    hEncL_N hEncL_t (p_const 1) (p_const 1) hH_inst hV_inst hBound_inst
    (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun x a b ha hb ↦ by simp [adjOfTable, ha, hb])
    (fun x a b ha hb ↦ by simp [adjOfTable, ha, hb])
    (fun _ _ _ ↦ rfl)
  have hGe2m : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBool
      (fun inst ↦ decide (2 ≤ inst.maxWidth)) :=
    ((p_const 2).prodMk hEncL_m).comp computableInPolyTime_le_binary
  have hGe2n : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBool
      (fun inst ↦ decide (2 ≤ inst.maxHeight)) :=
    ((p_const 2).prodMk hEncL_n).comp computableInPolyTime_le_binary
  have hZeroM : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBool
      (fun inst ↦ decide (inst.maxWidth = 0)) :=
    (hEncL_m.prodMk (p_const 0)).comp computableInPolyTime_eq_binary
  have hZeroN : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBool
      (fun inst ↦ decide (inst.maxHeight = 0)) :=
    (hEncL_n.prodMk (p_const 0)).comp computableInPolyTime_eq_binary
  have hOneM : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBool
      (fun inst ↦ decide (inst.maxWidth = 1)) :=
    (hEncL_m.prodMk (p_const 1)).comp computableInPolyTime_eq_binary
  have hN_bin : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBinaryNat
      (fun inst ↦ inst.D.numTiles) :=
    (hEncL_N.comp computableInPolyTime_unaryToBinary).of_eq fun _ ↦ rfl
  have hMinN : ComputableInPolyTime encodePeriodicBoundedTilingInst unaryUnit
      (fun inst ↦ min inst.maxHeight inst.D.numTiles) :=
    computableInPolyTime_binaryToUnaryOfBound (p_min_binary hEncL_n hN_bin)
      hEncL_N (fun _ ↦ Nat.min_le_right _ _)
  have hMinM : ComputableInPolyTime encodePeriodicBoundedTilingInst unaryUnit
      (fun inst ↦ min inst.maxWidth inst.D.numTiles) :=
    computableInPolyTime_binaryToUnaryOfBound (p_min_binary hEncL_m hN_bin)
      hEncL_N (fun _ ↦ Nat.min_le_right _ _)
  have hOneDim : ComputableInPolyTime encodePeriodicBoundedTilingInst encodeBool
      (fun inst ↦ hasOneDimPeriodicTiling inst.D inst.targetTile inst.maxWidth inst.maxHeight) :=
    (((hZeroM.or hZeroN).ite (p_const false)
      (hOneM.ite (computableInPolyTime_hasReachCycle hEncL_N hEncL_t hMinN hV_inst hH_self)
        (computableInPolyTime_hasReachCycle hEncL_N hEncL_t hMinM hH_inst hV_self)))).of_eq
      fun inst ↦ by
        rw [hasOneDimPeriodicTiling_def]
        simp only [Bool.or_eq_true, decide_eq_true_eq]
  exact ((hGe2m.and hGe2n).ite hMain
    (hOneDim.ite (p_const trivFalseCIInst) (p_const trivTrueCIInst))).of_eq fun inst ↦ by
    rw [reducePeriodicToCI_def]; simp only [Bool.and_eq_true, decide_eq_true_eq]

end ReducePeriodicToCI

end Papers.arxiv_2408_02550
