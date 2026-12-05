module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sri Tata, "Rank-$N$ Dimer Models on
   Surfaces", arXiv:2408.12066 (v1), https://arxiv.org/abs/2408.12066. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_12066.PermCycles
public import Papers.arxiv_2408_12066.BlowupLoopQuadForm
public import Papers.arxiv_2408_12066.CycleWinding

import Mathlib.Tactic.Ring

/-!
# Crossing Resolution Relation and Genuine Racetrack Loop Decomposition

Formalizes the abstract crossing-resolution relation and genuine racetrack alternating-loop
decomposition of Section IV (`\label{sec:racetrack_construction}`, Lemma
`\ref{lem:resolving_intersection}`) in Sri Tata,
*Rank-$N$ Dimer Models on Surfaces* (`arXiv:2408.12066v1`):

1. **Crossing resolution relation (`CrossingResolutionStep`, `CrossingResolutionTrace`)**:
   single-step merge/split crossing resolution on finite loop collections `(s, w)` and its
   `k`-step transitive closure, preserving total relative winding and multiplying the product of
   `PoincareHopf.loopSpinSign` by `(-1) ^ k` (`prod_loopSpinSign_after_resolutions`).
2. **Genuine racetrack loop decomposition (`racetrackLoops`, `racetrackLoopCycle`,
   `racetrackLoopWinding`)**: defines `blowupLoopPerm M R`, lifts each cycle orbit
   `C ∈ racetrackLoops M R` to a `BlowupAlternatingCycle Γ R N C.card`, computes its relative
   winding (`racetrackLoopWinding_eq`) and `PoincareHopf.loopSpinSign`
   (`loopSpinSign_racetrackLoopWinding`), and proves `prod_racetrackLoops_loopSpinSign_eq`
   along with `prod_racetrackLoops_loopSpinSign_eq_canonical`.
-/

public section

namespace Papers.arxiv_2408_12066

open Equiv PaperLib TauCeti
open scoped BigOperators

universe u

section Helpers

private lemma units_int_cast_mul_rr (u v : ℤˣ) :
    ((u * v : ℤˣ) : ℤ) = (u : ℤ) * (v : ℤ) := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    rcases Int.units_eq_one_or v with rfl | rfl <;> decide

private lemma units_int_cast_prod_rr {ι : Type*} (s : Finset ι) (f : ι → ℤˣ) :
    ((∏ i ∈ s, f i : ℤˣ) : ℤ) = ∏ i ∈ s, (f i : ℤ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, units_int_cast_mul_rr, ih]

end Helpers

/-! ### 1. Crossing Resolution Relation -/

section CrossingResolution

/-- Single oriented crossing resolution on a finite loop collection `(s, w)` with loop indices in
`s : Finset ι` and relative windings `w : ι → ℤ`: `merge` merges two distinct intersecting loops
`i, j ∈ s` into `k` of winding `w i + w j`; `split` splits `i ∈ s` into `k₁ ≠ k₂` with
`w i = w' k₁ + w' k₂`. -/
inductive CrossingResolutionStep {ι : Type*} [DecidableEq ι] :
    Finset ι × (ι → ℤ) → Finset ι × (ι → ℤ) → Prop
  | merge {s : Finset ι} {w w' : ι → ℤ} {i j k : ι}
      (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (hk : k ∉ (s.erase i).erase j)
      (hwk : w' k = w i + w j) (hw_rest : ∀ l ∈ (s.erase i).erase j, w' l = w l) :
      CrossingResolutionStep (s, w) (insert k ((s.erase i).erase j), w')
  | split {s : Finset ι} {w w' : ι → ℤ} {i k₁ k₂ : ι}
      (hi : i ∈ s) (hk₁ : k₁ ∉ s.erase i) (hk₂ : k₂ ∉ s.erase i) (hk₁₂ : k₁ ≠ k₂)
      (hw_split : w i = w' k₁ + w' k₂) (hw_rest : ∀ l ∈ s.erase i, w' l = w l) :
      CrossingResolutionStep (s, w) (insert k₁ (insert k₂ (s.erase i)), w')

/-- Each crossing resolution step changes the number of loops by `-1` (merge) or `+1` (split). -/
theorem CrossingResolutionStep.card_diff {ι : Type*} [DecidableEq ι]
    {c₁ c₂ : Finset ι × (ι → ℤ)} (h : CrossingResolutionStep c₁ c₂) :
    c₂.1.card + 1 = c₁.1.card ∨ c₂.1.card = c₁.1.card + 1 := by
  cases h with
  | @merge s w w' i j k hi hj hij hk _ _ =>
    left
    have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    have hc2 : 1 ≤ (s.erase i).card := Finset.card_pos.mpr ⟨j, hj_er⟩
    rw [Finset.card_erase_of_mem hi] at hc2
    dsimp only; rw [Finset.card_insert_of_notMem hk, Finset.card_erase_of_mem hj_er,
      Finset.card_erase_of_mem hi]; omega
  | @split s w w' i k₁ k₂ hi hk₁ hk₂ hk₁₂ _ _ =>
    right
    have hk₁_ins : k₁ ∉ insert k₂ (s.erase i) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hk₁₂, hk₁⟩
    have hc1 : 1 ≤ s.card := Finset.card_pos.mpr ⟨i, hi⟩
    dsimp only; rw [Finset.card_insert_of_notMem hk₁_ins, Finset.card_insert_of_notMem hk₂,
      Finset.card_erase_of_mem hi]; omega

/-- Each crossing resolution step preserves the total relative winding `∑ l ∈ s, w l`. -/
theorem CrossingResolutionStep.sum_winding_eq {ι : Type*} [DecidableEq ι]
    {c₁ c₂ : Finset ι × (ι → ℤ)} (h : CrossingResolutionStep c₁ c₂) :
    (∑ l ∈ c₂.1, c₂.2 l) = ∑ l ∈ c₁.1, c₁.2 l := by
  cases h with
  | @merge s w w' i j k hi hj hij hk hwk hw_rest =>
    have hj_er : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
    dsimp only; rw [Finset.sum_insert hk, Finset.sum_congr rfl hw_rest, hwk, add_assoc,
      Finset.add_sum_erase (s.erase i) w hj_er, Finset.add_sum_erase s w hi]
  | @split s w w' i k₁ k₂ hi hk₁ hk₂ hk₁₂ hw_split hw_rest =>
    have hk₁_ins : k₁ ∉ insert k₂ (s.erase i) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hk₁₂, hk₁⟩
    dsimp only; rw [Finset.sum_insert hk₁_ins, Finset.sum_insert hk₂, Finset.sum_congr rfl hw_rest,
      ← add_assoc, ← hw_split, Finset.add_sum_erase s w hi]

/-- Each crossing resolution step flips the total spin sign product
`∏ l ∈ s, PoincareHopf.loopSpinSign (w l)` by `-1`. -/
theorem CrossingResolutionStep.prod_loopSpinSign_eq {ι : Type*} [DecidableEq ι]
    {c₁ c₂ : Finset ι × (ι → ℤ)} (h : CrossingResolutionStep c₁ c₂) :
    (∏ l ∈ c₁.1, PoincareHopf.loopSpinSign (c₁.2 l)) =
      -(∏ l ∈ c₂.1, PoincareHopf.loopSpinSign (c₂.2 l)) := by
  cases h with
  | @merge s w w' i j k hi hj hij hk hwk hw_rest =>
    have hprod : (∏ l ∈ (s.erase i).erase j, PoincareHopf.loopSpinSign (w' l)) =
        ∏ l ∈ (s.erase i).erase j, PoincareHopf.loopSpinSign (w l) :=
      Finset.prod_congr rfl fun l hl ↦ congrArg PoincareHopf.loopSpinSign (hw_rest l hl)
    dsimp only; rw [Finset.prod_insert hk, hwk, hprod,
      PoincareHopf.prod_loopSpinSign_resolveCrossing s hi hj hij w, neg_neg]
  | @split s w w' i k₁ k₂ hi hk₁ hk₂ hk₁₂ hw_split hw_rest =>
    have hk₁_ins : k₁ ∉ insert k₂ (s.erase i) := by
      simp only [Finset.mem_insert, not_or]; exact ⟨hk₁₂, hk₁⟩
    have hprod : (∏ l ∈ s.erase i, PoincareHopf.loopSpinSign (w' l)) =
        ∏ l ∈ s.erase i, PoincareHopf.loopSpinSign (w l) :=
      Finset.prod_congr rfl fun l hl ↦ congrArg PoincareHopf.loopSpinSign (hw_rest l hl)
    have hadd : PoincareHopf.loopSpinSign (w' k₁) * PoincareHopf.loopSpinSign (w' k₂) =
        -PoincareHopf.loopSpinSign (w i) := by rw [hw_split, PoincareHopf.loopSpinSign_add, neg_neg]
    dsimp only; rw [Finset.prod_insert hk₁_ins, Finset.prod_insert hk₂, hprod, ← mul_assoc, hadd,
      neg_mul, neg_neg, Finset.mul_prod_erase s (fun l ↦ PoincareHopf.loopSpinSign (w l)) hi]

/-- Inductive `k`-step crossing resolution trace `CrossingResolutionTrace k c₁ c₂`. -/
inductive CrossingResolutionTrace {ι : Type*} [DecidableEq ι] :
    ℕ → Finset ι × (ι → ℤ) → Finset ι × (ι → ℤ) → Prop
  | refl (c : Finset ι × (ι → ℤ)) : CrossingResolutionTrace 0 c c
  | step {k : ℕ} {c₁ c₂ c₃ : Finset ι × (ι → ℤ)} :
      CrossingResolutionStep c₁ c₂ → CrossingResolutionTrace k c₂ c₃ →
      CrossingResolutionTrace (k + 1) c₁ c₃

/-- A single `CrossingResolutionStep` forms a 1-step `CrossingResolutionTrace`. -/
theorem CrossingResolutionTrace.single {ι : Type*} [DecidableEq ι]
    {c₁ c₂ : Finset ι × (ι → ℤ)} (h : CrossingResolutionStep c₁ c₂) :
    CrossingResolutionTrace 1 c₁ c₂ := .step h (.refl _)

/-- Concatenating a `k₁`-step trace and a `k₂`-step trace yields a `(k₁ + k₂)`-step trace. -/
theorem CrossingResolutionTrace.trans {ι : Type*} [DecidableEq ι] {k₁ k₂ : ℕ}
    {c₁ c₂ c₃ : Finset ι × (ι → ℤ)} (h₁ : CrossingResolutionTrace k₁ c₁ c₂)
    (h₂ : CrossingResolutionTrace k₂ c₂ c₃) :
    CrossingResolutionTrace (k₁ + k₂) c₁ c₃ := by
  induction h₁ with
  | refl _ => simpa [Nat.zero_add] using h₂
  | @step _ _ _ _ hab _ ih => rw [Nat.add_right_comm]; exact .step hab (ih h₂)

/-- A `k`-step crossing resolution trace preserves total relative winding. -/
theorem CrossingResolutionTrace.sum_winding_eq {ι : Type*} [DecidableEq ι] {k : ℕ}
    {s sRes : Finset ι} {w wRes : ι → ℤ} (h : CrossingResolutionTrace k (s, w) (sRes, wRes)) :
    (∑ l ∈ sRes, wRes l) = ∑ l ∈ s, w l := by
  have aux : ∀ {m : ℕ} {c₁ c₂ : Finset ι × (ι → ℤ)}, CrossingResolutionTrace m c₁ c₂ →
      (∑ l ∈ c₂.1, c₂.2 l) = ∑ l ∈ c₁.1, c₁.2 l := by
    intro m c₁ c₂ hc; induction hc with
    | refl _ => rfl
    | step hs _ ih => exact ih.trans hs.sum_winding_eq
  exact aux h

/-- A `k`-step crossing resolution trace shifts `(-1) ^ s.card` by `(-1) ^ k`. -/
theorem CrossingResolutionTrace.neg_one_pow_card {ι : Type*} [DecidableEq ι] {k : ℕ}
    {s sRes : Finset ι} {w wRes : ι → ℤ} (h : CrossingResolutionTrace k (s, w) (sRes, wRes)) :
    (-1 : ℤ) ^ s.card = (-1 : ℤ) ^ k * (-1 : ℤ) ^ sRes.card := by
  have aux : ∀ {m : ℕ} {c₁ c₂ : Finset ι × (ι → ℤ)}, CrossingResolutionTrace m c₁ c₂ →
      (-1 : ℤ) ^ c₁.1.card = (-1 : ℤ) ^ m * (-1 : ℤ) ^ c₂.1.card := by
    intro m c₁ c₂ hc; induction hc with
    | refl _ => simp
    | @step _ a b _ hab _ ih =>
      have hcard : (-1 : ℤ) ^ a.1.card = -(-1 : ℤ) ^ b.1.card := by
        rcases hab.card_diff with h1 | h1 <;> [rw [← h1, pow_succ]; rw [h1, pow_succ]] <;> ring
      rw [hcard, ih, pow_succ]; ring
  exact aux h

/-- Resolving `k` crossings multiplies `∏ l ∈ s, PoincareHopf.loopSpinSign (w l)` by
`(-1 : ℤ) ^ k`. -/
theorem prod_loopSpinSign_after_resolutions {ι : Type*} [DecidableEq ι] {k : ℕ}
    {s sRes : Finset ι} {w wRes : ι → ℤ} (h : CrossingResolutionTrace k (s, w) (sRes, wRes)) :
    (∏ l ∈ s, PoincareHopf.loopSpinSign (w l)) =
      (-1 : ℤ) ^ k * ∏ l ∈ sRes, PoincareHopf.loopSpinSign (wRes l) := by
  have aux : ∀ {m : ℕ} {c₁ c₂ : Finset ι × (ι → ℤ)}, CrossingResolutionTrace m c₁ c₂ →
      (∏ l ∈ c₁.1, PoincareHopf.loopSpinSign (c₁.2 l)) =
        (-1 : ℤ) ^ m * ∏ l ∈ c₂.1, PoincareHopf.loopSpinSign (c₂.2 l) := by
    intro m c₁ c₂ hc; induction hc with
    | refl _ => simp
    | step hs _ ih => rw [hs.prod_loopSpinSign_eq, ih, pow_succ]; ring
  exact aux h

end CrossingResolution

/-! ### 2. Genuine Racetrack Loop Decomposition & Winding -/

section RacetrackLoops

/-- Permutation on `Γ.B × Fin N` whose cycles are the alternating racetrack loops of `M`
against `R.liftBlowup N`. -/
noncomputable def blowupLoopPerm {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) : Equiv.Perm (Γ.B × Fin N) :=
  M.toEquiv.trans (R.liftBlowup N).toEquiv.symm

/-- Definitional unfolding of `blowupLoopPerm`. -/
theorem blowupLoopPerm_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    blowupLoopPerm M R = M.toEquiv.trans (R.liftBlowup N).toEquiv.symm := by rfl

/-- Applying `(R.liftBlowup N).toEquiv` to `blowupLoopPerm M R p` recovers `M.toEquiv p`. -/
theorem liftBlowup_toEquiv_blowupLoopPerm {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (p : Γ.B × Fin N) :
    (R.liftBlowup N).toEquiv (blowupLoopPerm M R p) = M.toEquiv p := by
  rw [blowupLoopPerm_def, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Finite collection of racetrack alternating-loop orbits in `M ⊔ R.liftBlowup N`. -/
noncomputable def racetrackLoops {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) : Finset (Finset (Γ.B × Fin N)) :=
  permCycles (blowupLoopPerm M R)

/-- Definitional unfolding of `racetrackLoops`. -/
theorem racetrackLoops_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) :
    racetrackLoops M R = permCycles (blowupLoopPerm M R) := by rfl

/-- Genuine `BlowupAlternatingCycle Γ R N C.card` associated to each cycle orbit
`C ∈ racetrackLoops M R`. -/
noncomputable def racetrackLoopCycle {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (C : Finset (Γ.B × Fin N)) (hC : C ∈ racetrackLoops M R) :
    BlowupAlternatingCycle Γ R N C.card :=
  let π := blowupLoopPerm M R; let hp₀ := permCycles_nonempty hC; let p₀ := hp₀.choose
  have hCp₀ : cycleFinset π p₀ = C := cycleFinset_eq_of_mem hC hp₀.choose_spec
  let blackVert : Fin C.card → Γ.B × Fin N := fun k ↦ (π ^ k.1) p₀
  { pos := Finset.card_pos.mpr hp₀
    blackVert := blackVert
    whiteVert := fun k ↦ (R.liftBlowup N).toEquiv (blackVert k)
    black_inj := fun k₁ k₂ h ↦ Fin.ext ((isCycleOn_cycleFinset π p₀).injOn_pow_apply
      (self_mem_cycleFinset π p₀) (hCp₀.symm ▸ k₁.isLt) (hCp₀.symm ▸ k₂.isLt) h)
    white_inj := fun k₁ k₂ h ↦ Fin.ext ((isCycleOn_cycleFinset π p₀).injOn_pow_apply
      (self_mem_cycleFinset π p₀) (hCp₀.symm ▸ k₁.isLt) (hCp₀.symm ▸ k₂.isLt)
      ((R.liftBlowup N).toEquiv.injective h))
    oddEdge := fun k ↦ (R.liftBlowup N).blackEdge (blackVert k).1 (blackVert k).2
    evenEdge := fun k ↦ M.blackEdge (blackVert k).1 (blackVert k).2
    odd_mem := fun k ↦ (R.liftBlowup N).blackEdge_mem _ _
    blackEnd_odd := fun k ↦
      Prod.ext ((R.liftBlowup N).blackEnd_blackEdge _ _) ((R.liftBlowup N).fst_blackEdge _ _)
    whiteEnd_odd := fun _ ↦ (BlowupMatching.toEquiv_apply _ _).symm
    blackEnd_even := fun k ↦ Prod.ext (M.blackEnd_blackEdge _ _) (M.fst_blackEdge _ _)
    whiteEnd_even := fun k ↦ by
      have hmod := cycle_pow_succ_mod π p₀ ⟨k.1, hCp₀.symm ▸ k.isLt⟩
      have hstep : (π ^ ((k.1 + 1) % C.card)) p₀ = π (blackVert k) := by
        simpa [hCp₀, blackVert] using hmod
      change (Γ.whiteEnd (M.blackEdge (blackVert k).1 (blackVert k).2).1,
        (M.blackEdge (blackVert k).1 (blackVert k).2).2.2) =
        (R.liftBlowup N).toEquiv ((π ^ ((k.1 + 1) % C.card)) p₀)
      rw [← BlowupMatching.toEquiv_apply, hstep, liftBlowup_toEquiv_blowupLoopPerm] }

/-- Relative winding of a racetrack loop `C` under a Kasteleyn signing `ε` (0 outside
`racetrackLoops M R`). -/
noncomputable def racetrackLoopWinding {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (ε : KasteleynSigning Γ) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (C : Finset (Γ.B × Fin N)) : ℤ :=
  if hC : C ∈ racetrackLoops M R then (racetrackLoopCycle M R C hC).relativeWinding ε else 0

/-- Definitional unfolding of `racetrackLoopWinding`. -/
theorem racetrackLoopWinding_def {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (ε : KasteleynSigning Γ) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    (C : Finset (Γ.B × Fin N)) :
    racetrackLoopWinding ε M R C =
      if hC : C ∈ racetrackLoops M R then (racetrackLoopCycle M R C hC).relativeWinding ε
      else 0 := by
  rfl

/-- Unfolding `racetrackLoopWinding` for `C ∈ racetrackLoops M R`. -/
@[simp]
theorem racetrackLoopWinding_of_mem {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (ε : KasteleynSigning Γ) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    {C : Finset (Γ.B × Fin N)} (hC : C ∈ racetrackLoops M R) :
    racetrackLoopWinding ε M R C = (racetrackLoopCycle M R C hC).relativeWinding ε := by
  rw [racetrackLoopWinding_def]; split_ifs; rfl

private noncomputable def racetrackLoopEquiv {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) {C : Finset (Γ.B × Fin N)}
    (hC : C ∈ racetrackLoops M R) : Fin C.card ≃ C :=
  let π := blowupLoopPerm M R; let p₀ := (permCycles_nonempty hC).choose
  have hCp₀ : cycleFinset π p₀ = C := cycleFinset_eq_of_mem hC (permCycles_nonempty hC).choose_spec
  (Fin.castOrderIso (congrArg Finset.card hCp₀.symm)).toEquiv.trans
    ((cycleEquivFin π p₀).trans (Equiv.subtypeEquivRight fun _ ↦ by rw [hCp₀]))

private lemma racetrackLoopEquiv_val {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) {C : Finset (Γ.B × Fin N)}
    (hC : C ∈ racetrackLoops M R) (k : Fin C.card) :
    (racetrackLoopEquiv M R hC k).1 =
      ((blowupLoopPerm M R) ^ k.1) (permCycles_nonempty hC).choose := by
  simp [racetrackLoopEquiv, coe_cycleEquivFin_apply]

private lemma racetrackLoopCycle_oddEdge_fst {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) {C : Finset (Γ.B × Fin N)}
    (hC : C ∈ racetrackLoops M R) (k : Fin C.card) :
    ((racetrackLoopCycle M R C hC).oddEdge k).1 =
      (R.blackEdge (racetrackLoopEquiv M R hC k).1.1).1 := by
  change ((R.liftBlowup N).blackEdge ((racetrackLoopCycle M R C hC).blackVert k).1
    ((racetrackLoopCycle M R C hC).blackVert k).2).1 = _
  rw [DimerCover.blackEdge_liftBlowup, racetrackLoopEquiv_val]; rfl

private lemma racetrackLoopCycle_evenEdge_fst {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) {C : Finset (Γ.B × Fin N)}
    (hC : C ∈ racetrackLoops M R) (k : Fin C.card) :
    ((racetrackLoopCycle M R C hC).evenEdge k).1 =
      (M.blackEdge (racetrackLoopEquiv M R hC k).1.1
        (racetrackLoopEquiv M R hC k).1.2).1 := by
  rw [racetrackLoopEquiv_val]; rfl

/-- Exact relative winding formula for a racetrack loop `C ∈ racetrackLoops M R`. -/
theorem racetrackLoopWinding_eq {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (ε : KasteleynSigning Γ) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    {C : Finset (Γ.B × Fin N)} (hC : C ∈ racetrackLoops M R) :
    racetrackLoopWinding ε M R C =
      (C.card : ℤ) -
        ((C.filter fun p ↦ ε.sign (M.blackEdge p.1 p.2).1 = -1).card : ℤ) -
        ((C.filter fun p ↦ ε.sign (R.blackEdge p.1).1 = -1).card : ℤ) := by
  rw [racetrackLoopWinding_of_mem ε M R hC, BlowupAlternatingCycle.relativeWinding_eq]
  let e := racetrackLoopEquiv M R hC
  have hfilter : ∀ (g₁ : Fin C.card → Γ.E) (g₂ : Γ.B × Fin N → Γ.E)
      (hg : ∀ k, g₁ k = g₂ (e k).1),
      (Finset.univ.filter fun k : Fin C.card ↦ ε.sign (g₁ k) = -1).card =
        (C.filter fun p ↦ ε.sign (g₂ p) = -1).card := fun g₁ g₂ hg ↦ by
    refine Finset.card_bij (fun k _ ↦ (e k).1)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨(e k).2, (hg k ▸ (Finset.mem_filter.mp hk).2)⟩)
      (fun _ _ _ _ h ↦ e.injective (Subtype.ext h)) (fun p hp ↦ ?_)
    obtain ⟨hpC, hsign⟩ := Finset.mem_filter.mp hp
    refine ⟨e.symm ⟨p, hpC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨p, hpC⟩)⟩
    rw [hg, congrArg Subtype.val (e.apply_symm_apply ⟨p, hpC⟩)]; exact hsign
  rw [hfilter _ (fun p ↦ (R.blackEdge p.1).1) (racetrackLoopCycle_oddEdge_fst M R hC),
    hfilter _ (fun p ↦ (M.blackEdge p.1 p.2).1) (racetrackLoopCycle_evenEdge_fst M R hC),
    sub_right_comm]

/-- Spin sign `PoincareHopf.loopSpinSign` of a racetrack loop `C ∈ racetrackLoops M R`. -/
theorem loopSpinSign_racetrackLoopWinding {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (ε : KasteleynSigning Γ) (M : BlowupMatching Γ N) (R : DimerCover Γ)
    {C : Finset (Γ.B × Fin N)} (hC : C ∈ racetrackLoops M R) :
    PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) =
      (-1 : ℤ) ^ (C.card + 1) *
        (∏ p ∈ C, (ε.sign (M.blackEdge p.1 p.2).1 : ℤ)) *
        (∏ p ∈ C, (ε.sign (R.blackEdge p.1).1 : ℤ)) := by
  rw [racetrackLoopWinding_of_mem ε M R hC, BlowupAlternatingCycle.loopSpinSign_relativeWinding,
    Finset.prod_mul_distrib]
  let e := racetrackLoopEquiv M R hC
  have heven : (∏ k : Fin C.card,
      (ε.sign ((racetrackLoopCycle M R C hC).evenEdge k).1 : ℤ)) =
      ∏ p ∈ C, (ε.sign (M.blackEdge p.1 p.2).1 : ℤ) := by
    simp_rw [racetrackLoopCycle_evenEdge_fst M R hC]
    exact (e.prod_comp (fun q : C ↦ (ε.sign (M.blackEdge q.1.1 q.1.2).1 : ℤ))).trans
      (Finset.prod_coe_sort C (fun p ↦ (ε.sign (M.blackEdge p.1 p.2).1 : ℤ)))
  have hodd : (∏ k : Fin C.card,
      (ε.sign ((racetrackLoopCycle M R C hC).oddEdge k).1 : ℤ)) =
      ∏ p ∈ C, (ε.sign (R.blackEdge p.1).1 : ℤ) := by
    simp_rw [racetrackLoopCycle_oddEdge_fst M R hC]
    exact (e.prod_comp (fun q : C ↦ (ε.sign (R.blackEdge q.1.1).1 : ℤ))).trans
      (Finset.prod_coe_sort C (fun p ↦ (ε.sign (R.blackEdge p.1).1 : ℤ)))
  rw [heven, hodd, mul_assoc]

private lemma prod_racetrackLoops_eq_prod_edges {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M₀ M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    (∏ C ∈ racetrackLoops M R, ∏ p ∈ C, (ε.sign (M₀.blackEdge p.1 p.2).1 : ℤ)) =
      ((∏ x ∈ M₀.edges, ε.sign x.1 : ℤˣ) : ℤ) := by
  rw [racetrackLoops_def]
  have hbi := Finset.prod_biUnion (permCycles_pairwiseDisjoint (blowupLoopPerm M R))
    (f := fun p : Γ.B × Fin N ↦ (ε.sign (M₀.blackEdge p.1 p.2).1 : ℤ))
  rw [biUnion_permCycles] at hbi; dsimp only [id_eq] at hbi
  rw [← hbi, units_int_cast_prod_rr, ← Finset.prod_coe_sort M₀.edges]
  have hcomp : (fun p : Γ.B × Fin N ↦ (ε.sign (M₀.blackEdge p.1 p.2).1 : ℤ)) =
      fun p ↦ (ε.sign (M₀.blackEquivEdges p).1.1 : ℤ) :=
    funext fun p ↦ by rw [BlowupMatching.coe_blackEquivEdges_apply]
  rw [hcomp]; exact M₀.blackEquivEdges.prod_comp (fun x : M₀.edges ↦ (ε.sign x.1.1 : ℤ))

/-- Product of `PoincareHopf.loopSpinSign` over all racetrack loops of `M ⊔ R.liftBlowup N`
equals the product of the Kasteleyn matching sign contributions of `M` and `R.liftBlowup N`. -/
theorem prod_racetrackLoops_loopSpinSign_eq {Γ : BipartiteRibbonGraph.{u}} {n N : ℕ}
    (bIdx : Fin n ≃ Γ.B) (wIdx : Fin n ≃ Γ.W)
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    ∏ C ∈ racetrackLoops M R, PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) =
      (((M.matchingPerm bIdx wIdx).sign * ∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : ℤ) *
        ((((R.liftBlowup N).matchingPerm bIdx wIdx).sign *
          ∏ x ∈ (R.liftBlowup N).edges, ε.sign x.1 : ℤˣ) : ℤ) := by
  have hterm : ∀ C ∈ racetrackLoops M R,
      PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) =
        (-1 : ℤ) ^ (C.card + 1) * (∏ p ∈ C, (ε.sign (M.blackEdge p.1 p.2).1 : ℤ)) *
          (∏ p ∈ C, (ε.sign (R.blackEdge p.1).1 : ℤ)) :=
    fun _ hC ↦ loopSpinSign_racetrackLoopWinding ε M R hC
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hsign_loops : (∏ C ∈ racetrackLoops M R, (-1 : ℤ) ^ (C.card + 1)) =
      ((blowupLoopPerm M R).sign : ℤ) :=
    (perm_sign_eq_prod_permCycles (blowupLoopPerm M R)).symm
  have hM_prod := prod_racetrackLoops_eq_prod_edges M M R ε
  have hR_prod :
      (∏ C ∈ racetrackLoops M R, ∏ p ∈ C, (ε.sign (R.blackEdge p.1).1 : ℤ)) =
        ((∏ x ∈ (R.liftBlowup N).edges, ε.sign x.1 : ℤˣ) : ℤ) := by
    have hcomp : (fun p : Γ.B × Fin N ↦ (ε.sign (R.blackEdge p.1).1 : ℤ)) =
        fun p ↦ (ε.sign ((R.liftBlowup N).blackEdge p.1 p.2).1 : ℤ) :=
      funext fun p ↦ by rw [DimerCover.blackEdge_liftBlowup]
    simp_rw [hcomp]; exact prod_racetrackLoops_eq_prod_edges (R.liftBlowup N) M R ε
  let φB : (Fin n × Fin N) ≃ (Γ.B × Fin N) := Equiv.prodCongr bIdx (Equiv.refl (Fin N))
  have hconj : φB.symm.permCongr (blowupLoopPerm M R) =
      ((R.liftBlowup N).matchingPerm bIdx wIdx)⁻¹ * (M.matchingPerm bIdx wIdx) := by
    ext q : 1
    rw [Equiv.permCongr_apply, Equiv.symm_symm, blowupLoopPerm_def, Equiv.trans_apply,
      Equiv.Perm.mul_apply]
    change φB.symm ((R.liftBlowup N).toEquiv.symm (M.toEquiv (φB q))) =
      ((R.liftBlowup N).matchingPerm bIdx wIdx).symm ((M.matchingPerm bIdx wIdx) q)
    symm; rw [Equiv.symm_apply_eq]
    have hφ : ∀ z : Γ.B × Fin N, (bIdx (φB.symm z).1, (φB.symm z).2) = z := fun z ↦
      Prod.ext (bIdx.apply_symm_apply z.1) rfl
    rw [BlowupMatching.matchingPerm_apply, BlowupMatching.matchingPerm_apply, hφ,
      Equiv.apply_symm_apply]; rfl
  have hperm_sign : (blowupLoopPerm M R).sign =
      (M.matchingPerm bIdx wIdx).sign * ((R.liftBlowup N).matchingPerm bIdx wIdx).sign := by
    rw [← Equiv.Perm.sign_permCongr φB.symm (blowupLoopPerm M R), hconj,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, mul_comm]
  rw [hsign_loops, hM_prod, hR_prod, hperm_sign, units_int_cast_mul_rr, units_int_cast_mul_rr,
    units_int_cast_mul_rr]; ring

/-- Canonical-indexing specialization of `prod_racetrackLoops_loopSpinSign_eq`, deriving
`bIdx := (Fintype.equivFin Γ.B).symm` and `wIdx := bIdx.trans R.toEquiv` directly from
`R : DimerCover Γ` without external vertex enumerations. -/
theorem prod_racetrackLoops_loopSpinSign_eq_canonical {Γ : BipartiteRibbonGraph.{u}} {N : ℕ}
    (M : BlowupMatching Γ N) (R : DimerCover Γ) (ε : KasteleynSigning Γ) :
    let bIdx := (Fintype.equivFin Γ.B).symm
    let wIdx := bIdx.trans R.toEquiv
    ∏ C ∈ racetrackLoops M R, PoincareHopf.loopSpinSign (racetrackLoopWinding ε M R C) =
      (((M.matchingPerm bIdx wIdx).sign * ∏ x ∈ M.edges, ε.sign x.1 : ℤˣ) : ℤ) *
        ((((R.liftBlowup N).matchingPerm bIdx wIdx).sign *
          ∏ x ∈ (R.liftBlowup N).edges, ε.sign x.1 : ℤˣ) : ℤ) :=
  prod_racetrackLoops_loopSpinSign_eq (Fintype.equivFin Γ.B).symm
    ((Fintype.equivFin Γ.B).symm.trans R.toEquiv) M R ε

end RacetrackLoops

end Papers.arxiv_2408_12066
end
