module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel García Solla, "On the time
   complexity analysis of numerical percolation threshold estimation", arXiv:2410.11874,
   https://arxiv.org/abs/2410.11874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2410_11874.Defs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 2-Dimensional Moore–von Neumann Duality, Square Grids, and `(n, 2)` Strips (§5.2 of
`arXiv:2410.11874`)

This module proves the exact topological complementarity
`percolates n m S ↔ ¬ vonNeumannBlocksLR n m (univ \ S)` (`main.tex:2869`), the square-grid
terminal-state formulas including Mertens' Motzkin-number formula for `p(n,
  n)` (`main.tex:2854–2872`),
the 2D full and best-case coupon-collector stopping-time expectations (`main.tex:2878–2943`), and
the exact `(n, 2)` strip terminal-state formula via Gould's sequence, signed Stirling numbers of
the first kind, and the Gamma function (`main.tex:3024–3093`), all under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_11874

open Asymptotics Filter Finset PaperLib Topology

/-! ### §5.2 Exact Moore–von Neumann Grid Duality (`main.tex:2869`) -/

private lemma vn_adj_cases {n m : ℕ} {x y : Fin n × Fin m}
    (hxy : (vonNeumannGridGraph n m).Adj x y) :
    ((x.1 : ℕ) = (y.1 : ℕ) ∧ (y.2 : ℕ) = (x.2 : ℕ) + 1) ∨
    ((x.1 : ℕ) = (y.1 : ℕ) ∧ (x.2 : ℕ) = (y.2 : ℕ) + 1) ∨
    ((x.2 : ℕ) = (y.2 : ℕ) ∧ (y.1 : ℕ) = (x.1 : ℕ) + 1) ∨
    ((x.2 : ℕ) = (y.2 : ℕ) ∧ (x.1 : ℕ) = (y.1 : ℕ) + 1) := by
  change |(x.1 : ℤ) - (y.1 : ℤ)| + |(x.2 : ℤ) - (y.2 : ℤ)| = 1 at hxy
  by_cases hr : (x.1 : ℤ) ≤ (y.1 : ℤ) <;> by_cases hc : (x.2 : ℤ) ≤ (y.2 : ℤ)
  · rw [abs_of_nonpos (by omega), abs_of_nonpos (by omega)] at hxy; omega
  · rw [abs_of_nonpos (by omega), abs_of_pos (by omega)] at hxy; omega
  · rw [abs_of_pos (by omega), abs_of_nonpos (by omega)] at hxy; omega
  · rw [abs_of_pos (by omega), abs_of_pos (by omega)] at hxy; omega

/-- **Exact 2D Discrete Moore–von Neumann Grid Duality** (`main.tex:2869`): on every `n × m` grid
with `n ≥ 1` and `m ≥ 1`, an occupancy configuration `S ⊆ Fin n × Fin m` contains a top-to-bottom
Moore (8-neighbor) path if and only if its complement `univ \ S` contains NO left-to-right
von Neumann (4-neighbor) blocking path. -/
theorem percolates_iff_not_vonNeumannBlocksLR {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (S : Finset (Fin n × Fin m)) :
    percolates n m S ↔ ¬ vonNeumannBlocksLR n m (univ \ S) := by
  classical
  set E : Finset (Fin n × Fin m) := univ \ S
  have hmem_E : ∀ x : Fin n × Fin m, x ∈ E ↔ x ∉ S := fun x ↦ by simp [E]
  constructor
  · -- Direction 1 (`→`): `ZMod 2` horizontal-crossing parity separates row `0` from row `n - 1`
    rintro ⟨u0, v0, hu0, hv0, hmoore⟩ ⟨a, b, ha, hb, ⟨p⟩⟩
    let hStep (x y : Fin n × Fin m) (r c : ℕ) : ZMod 2 :=
      if (x.1 : ℕ) < r ∧ min (x.2 : ℕ) (y.2 : ℕ) + 1 = c ∧ (x.2 : ℕ) ≠ (y.2 : ℕ) then 1 else 0
    let vStep (x y : Fin n × Fin m) (r c : ℕ) : ZMod 2 :=
      if min (x.1 : ℕ) (y.1 : ℕ) + 1 = r ∧ (x.1 : ℕ) ≠ (y.1 : ℕ) ∧ (x.2 : ℕ) = c then 1 else 0
    let inBox (x : Fin n × Fin m) (r c : ℕ) : ZMod 2 :=
      if (x.1 : ℕ) < r ∧ (x.2 : ℕ) = c then 1 else 0
    have hz2_self : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
    have hdiv_step : ∀ (x y : Fin n × Fin m), (vonNeumannGridGraph n m).Adj x y →
        ∀ r c : ℕ, inBox x r c + inBox y r c =
          hStep x y r c + hStep x y r (c + 1) + vStep x y r c := by
      intro x y hxy r c
      have hcases := vn_adj_cases hxy
      simp only [inBox, hStep, vStep]
      rcases hcases with ⟨hr1, hc1⟩ | ⟨hr1, hc1⟩ | ⟨hc1, hr1⟩ | ⟨hc1, hr1⟩
      · have hm1 : min (x.2 : ℕ) (y.2 : ℕ) = (x.2 : ℕ) := by omega
        have hne : (x.2 : ℕ) ≠ (y.2 : ℕ) := by omega
        have hnr : ¬ (x.1 : ℕ) ≠ (y.1 : ℕ) := not_not.mpr hr1
        simp only [hnr, false_and, and_false, ↓reduceIte, add_zero]
        rw [← hr1, hm1, hc1]
        by_cases hlt : (x.1 : ℕ) < r
        · by_cases hxc : (x.2 : ℕ) = c
          · have h1 : (x.2 : ℕ) + 1 ≠ c := by omega
            simp [hlt, hxc]
          · by_cases hyc : (x.2 : ℕ) + 1 = c
            · simp [hlt, hxc, hyc]
            · simp [hlt, hxc, hyc]
        · simp [hlt]
      · have hm1 : min (x.2 : ℕ) (y.2 : ℕ) = (y.2 : ℕ) := by omega
        have hnr : ¬ (x.1 : ℕ) ≠ (y.1 : ℕ) := not_not.mpr hr1
        simp only [hnr, false_and, and_false, ↓reduceIte, add_zero]
        rw [hr1, hm1, hc1]
        split_ifs <;> first | exact hz2_self 1 | rfl | omega
      · have hm1 : min (x.1 : ℕ) (y.1 : ℕ) = (x.1 : ℕ) := by omega
        have hnc : ¬ (x.2 : ℕ) ≠ (y.2 : ℕ) := not_not.mpr hc1
        simp only [hnc, and_false, ↓reduceIte, zero_add]
        rw [hm1, hc1, hr1]
        split_ifs <;> first | exact hz2_self 1 | rfl | omega
      · have hm1 : min (x.1 : ℕ) (y.1 : ℕ) = (y.1 : ℕ) := by omega
        have hnc : ¬ (x.2 : ℕ) ≠ (y.2 : ℕ) := not_not.mpr hc1
        simp only [hnc, and_false, ↓reduceIte, zero_add]
        rw [hm1, hc1, hr1]
        split_ifs <;> first | exact hz2_self 1 | rfl | omega
    let GE := (vonNeumannGridGraph n m).induce (E : Set (Fin n × Fin m))
    let wH {x y : {z // z ∈ E}} (w : GE.Walk x y) (r c : ℕ) : ZMod 2 :=
      (w.darts.map fun d ↦ hStep d.fst.1 d.snd.1 r c).sum
    let wV {x y : {z // z ∈ E}} (w : GE.Walk x y) (r c : ℕ) : ZMod 2 :=
      (w.darts.map fun d ↦ vStep d.fst.1 d.snd.1 r c).sum
    have hwH_cons : ∀ {s t q : {z // z ∈ E}} (hst : GE.Adj s t) (rest : GE.Walk t q) (r c : ℕ),
        wH (SimpleGraph.Walk.cons hst rest) r c = hStep s.1 t.1 r c + wH rest r c :=
      fun _ _ _ _ ↦ by simp [wH]
    have hwV_cons : ∀ {s t q : {z // z ∈ E}} (hst : GE.Adj s t) (rest : GE.Walk t q) (r c : ℕ),
        wV (SimpleGraph.Walk.cons hst rest) r c = vStep s.1 t.1 r c + wV rest r c :=
      fun _ _ _ _ ↦ by simp [wV]
    have hdiv_walk : ∀ {x y : {z // z ∈ E}} (w : GE.Walk x y) (r c : ℕ),
        inBox x.1 r c + inBox y.1 r c = wH w r c + wH w r (c + 1) + wV w r c := by
      intro x y w
      induction w with
      | nil => intro r c; simp [wH, wV, hz2_self]
      | @cons s t q hst rest ih =>
        intro r c
        have h1 := hdiv_step s.1 t.1 hst r c
        have h2 := ih r c
        have hcancel : inBox s.1 r c + inBox q.1 r c =
            (inBox s.1 r c + inBox t.1 r c) + (inBox t.1 r c + inBox q.1 r c) := by
          have : inBox t.1 r c + inBox t.1 r c = 0 := hz2_self _
          calc inBox s.1 r c + inBox q.1 r c
              = inBox s.1 r c + 0 + inBox q.1 r c := by ring
            _ = inBox s.1 r c + (inBox t.1 r c + inBox t.1 r c) + inBox q.1 r c := by rw [this]
            _ = _ := by ring
        rw [hcancel, h1, h2, hwH_cons, hwH_cons, hwV_cons]; ring
    have hwV_zero : ∀ {x y : {z // z ∈ E}} (w : GE.Walk x y) (r c : ℕ),
        (r = n ∨ (∃ (hr : r < n) (hc : c < m), (⟨r, hr⟩, ⟨c, hc⟩) ∈ S) ∨
          (∃ (hr : r - 1 < n) (hc : c < m), 1 ≤ r ∧ (⟨r - 1, hr⟩, ⟨c, hc⟩) ∈ S)) →
        wV w r c = 0 := by
      intro x y w r c hcond
      induction w with
      | nil => simp [wV]
      | @cons s t _ hst rest ih =>
        rw [hwV_cons, ih, add_zero]
        simp only [vStep, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
        intro hmin hne hsc
        have htc_and_step : (t.1.2 : ℕ) = c ∧
            ((t.1.1 : ℕ) = (s.1.1 : ℕ) + 1 ∨ (s.1.1 : ℕ) = (t.1.1 : ℕ) + 1) := by
          rcases vn_adj_cases hst with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact absurd h1 hne
          · exact absurd h1 hne
          · exact ⟨h1.symm.trans hsc, Or.inl h2⟩
          · exact ⟨h1.symm.trans hsc, Or.inr h2⟩
        have htc : (t.1.2 : ℕ) = c := htc_and_step.1
        have hstep_r := htc_and_step.2
        rcases hcond with rfl | ⟨hr, hc, hS⟩ | ⟨hr, hc, hr1, hS⟩
        · have := s.1.1.2; have := t.1.1.2; omega
        · rcases hstep_r with h | h
          · have htr : (t.1.1 : ℕ) = r := by rw [min_eq_left (by omega)] at hmin; omega
            have heq : t.1 = (⟨r, hr⟩, ⟨c, hc⟩) := Prod.ext (Fin.ext htr) (Fin.ext htc)
            exact (hmem_E t.1).mp t.2 (heq ▸ hS)
          · have hsr : (s.1.1 : ℕ) = r := by rw [min_eq_right (by omega)] at hmin; omega
            have heq : s.1 = (⟨r, hr⟩, ⟨c, hc⟩) := Prod.ext (Fin.ext hsr) (Fin.ext hsc)
            exact (hmem_E s.1).mp s.2 (heq ▸ hS)
        · rcases hstep_r with h | h
          · have hsr : (s.1.1 : ℕ) = r - 1 := by rw [min_eq_left (by omega)] at hmin; omega
            have heq : s.1 = (⟨r - 1, hr⟩, ⟨c, hc⟩) := Prod.ext (Fin.ext hsr) (Fin.ext hsc)
            exact (hmem_E s.1).mp s.2 (heq ▸ hS)
          · have htr : (t.1.1 : ℕ) = r - 1 := by rw [min_eq_right (by omega)] at hmin; omega
            have heq : t.1 = (⟨r - 1, hr⟩, ⟨c, hc⟩) := Prod.ext (Fin.ext htr) (Fin.ext htc)
            exact (hmem_E t.1).mp t.2 (heq ▸ hS)
    have hwH_step_r : ∀ {x y : {z // z ∈ E}} (w : GE.Walk x y) {r c : ℕ}
        (hr : r < n) (hc : c < m), (⟨r, hr⟩, ⟨c, hc⟩) ∈ S → wH w (r + 1) c = wH w r c := by
      intro x y w r c hr hc hS
      induction w with
      | nil => simp [wH]
      | @cons s t _ hst rest ih =>
        rw [hwH_cons, hwH_cons, ih]
        congr 1
        simp only [hStep]
        by_cases heq : (s.1.1 : ℕ) = r
        · have hnot : ¬ (min (s.1.2 : ℕ) (t.1.2 : ℕ) + 1 = c ∧ (s.1.2 : ℕ) ≠ (t.1.2 : ℕ)) := by
            rintro ⟨hmc, hne⟩
            have htr_and_step : (t.1.1 : ℕ) = r ∧
                ((t.1.2 : ℕ) = (s.1.2 : ℕ) + 1 ∨ (s.1.2 : ℕ) = (t.1.2 : ℕ) + 1) := by
              rcases vn_adj_cases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
              · exact ⟨h1.symm.trans heq, Or.inl h2⟩
              · exact ⟨h1.symm.trans heq, Or.inr h2⟩
              · exact absurd h1 hne
              · exact absurd h1 hne
            have htr : (t.1.1 : ℕ) = r := htr_and_step.1
            have hstep_c := htr_and_step.2
            rcases hstep_c with h | h
            · have htc : (t.1.2 : ℕ) = c := by rw [min_eq_left (by omega)] at hmc; omega
              have hp : t.1 = (⟨r, hr⟩, ⟨c, hc⟩) := Prod.ext (Fin.ext htr) (Fin.ext htc)
              exact (hmem_E t.1).mp t.2 (hp ▸ hS)
            · have hsc : (s.1.2 : ℕ) = c := by rw [min_eq_right (by omega)] at hmc; omega
              have hp : s.1 = (⟨r, hr⟩, ⟨c, hc⟩) := Prod.ext (Fin.ext heq) (Fin.ext hsc)
              exact (hmem_E s.1).mp s.2 (hp ▸ hS)
          simp [hnot]
        · have hiff : (s.1.1 : ℕ) < r + 1 ↔ (s.1.1 : ℕ) < r := by omega
          simp [hiff]
    let wind (r c : ℕ) : ZMod 2 :=
      (if c = 0 ∧ (a.1.1 : ℕ) < r then 1 else 0) + wH p r c
    have hwind_V : ∀ {r c : ℕ} (hr : r < n) (hc : c < m), (⟨r, hr⟩, ⟨c, hc⟩) ∈ S →
        wind (r + 1) c = wind r c := by
      intro r c hr hc hS
      simp only [wind, hwH_step_r p hr hc hS]
      congr 1
      by_cases har : c = 0 ∧ (a.1.1 : ℕ) = r
      · exfalso
        have hap : a.1 = (⟨r, hr⟩, ⟨c, hc⟩) :=
          Prod.ext (Fin.ext har.2) (Fin.ext (ha.trans har.1.symm))
        exact (hmem_E a.1).mp a.2 (hap ▸ hS)
      · by_cases hc0 : c = 0
        · have hne : (a.1.1 : ℕ) ≠ r := fun h ↦ har ⟨hc0, h⟩
          have hiff : (a.1.1 : ℕ) < r + 1 ↔ (a.1.1 : ℕ) < r := by omega
          simp [hc0, hiff]
        · simp [hc0]
    have hwind_H : ∀ (r c : ℕ), c + 1 < m →
        (r = n ∨ (∃ (hr : r < n) (hc : c < m), (⟨r, hr⟩, ⟨c, hc⟩) ∈ S) ∨
          (∃ (hr : r - 1 < n) (hc : c < m), 1 ≤ r ∧ (⟨r - 1, hr⟩, ⟨c, hc⟩) ∈ S)) →
        wind r (c + 1) = wind r c := by
      intro r c hcm hcond
      have hd := hdiv_walk p r c
      rw [hwV_zero p r c hcond, add_zero] at hd
      have hba : inBox b.1 r c = 0 := by simp [inBox, hb, show m - 1 ≠ c by omega]
      have haa : inBox a.1 r c = (if c = 0 ∧ (a.1.1 : ℕ) < r then 1 else 0) := by
        simp only [inBox, ha, eq_comm (a := (0 : ℕ)), and_comm]
      rw [hba, add_zero, haa] at hd
      simp only [wind, _root_.Nat.succ_ne_zero, false_and, ↓reduceIte, zero_add]
      -- In `ZMod 2`, `x = y + z ⇒ z = x + y`
      calc wH p r (c + 1)
          = (wH p r c + wH p r c) + wH p r (c + 1) := by rw [hz2_self, zero_add]
        _ = (wH p r c + wH p r (c + 1)) + wH p r c := by ring
        _ = (if c = 0 ∧ (a.1.1 : ℕ) < r then 1 else 0) + wH p r c := by rw [← hd]
    have hwind_adj : ∀ x y : Fin n × Fin m, x ∈ S → y ∈ S → (mooreGridGraph n m).Adj x y →
        wind (x.1 : ℕ) (x.2 : ℕ) = wind (y.1 : ℕ) (y.2 : ℕ) := by
      suffices hle : ∀ x y : Fin n × Fin m, x ∈ S → y ∈ S → (mooreGridGraph n m).Adj x y →
          (x.2 : ℕ) ≤ (y.2 : ℕ) → wind (x.1 : ℕ) (x.2 : ℕ) = wind (y.1 : ℕ) (y.2 : ℕ) by
        intro x y hx hy hxy
        rcases le_total (x.2 : ℕ) (y.2 : ℕ) with h | h
        · exact hle x y hx hy hxy h
        · exact (hle y x hy hx hxy.symm h).symm
      intro x y hx hy hxy hcol
      rcases hxy with ⟨hne, hr, hc⟩
      rw [abs_le] at hr hc
      have h5 : ((y.2 : ℕ) = (x.2 : ℕ) ∧ (y.1 : ℕ) = (x.1 : ℕ) + 1) ∨
          ((y.2 : ℕ) = (x.2 : ℕ) ∧ (x.1 : ℕ) = (y.1 : ℕ) + 1) ∨
          ((y.2 : ℕ) = (x.2 : ℕ) + 1 ∧ (y.1 : ℕ) = (x.1 : ℕ)) ∨
          ((y.2 : ℕ) = (x.2 : ℕ) + 1 ∧ (y.1 : ℕ) = (x.1 : ℕ) + 1) ∨
          ((y.2 : ℕ) = (x.2 : ℕ) + 1 ∧ (x.1 : ℕ) = (y.1 : ℕ) + 1) := by
        have : (x.1 : ℕ) ≠ (y.1 : ℕ) ∨ (x.2 : ℕ) ≠ (y.2 : ℕ) := by
          by_contra h0; push Not at h0; exact hne (Prod.ext (Fin.ext h0.1) (Fin.ext h0.2))
        omega
      rcases h5 with ⟨hc0, hr0⟩ | ⟨hc0, hr0⟩ | ⟨hc0, hr0⟩ | ⟨hc0, hr0⟩ | ⟨hc0, hr0⟩
      · rw [hc0, hr0]; exact (hwind_V x.1.2 x.2.2 hx).symm
      · rw [← hc0, hr0]; exact hwind_V y.1.2 y.2.2 hy
      · rw [hc0, hr0]
        exact (hwind_H x.1 x.2 (by rw [← hc0]; exact y.2.2) (Or.inr (Or.inl ⟨x.1.2, x.2.2,
          hx⟩))).symm
      · rw [hc0, hr0]
        calc wind (x.1 : ℕ) (x.2 : ℕ) = wind ((x.1 : ℕ) + 1) (x.2 : ℕ) :=
              (hwind_V x.1.2 x.2.2 hx).symm
          _ = wind ((x.1 : ℕ) + 1) ((x.2 : ℕ) + 1) :=
              (hwind_H ((x.1 : ℕ) + 1) x.2 (by rw [← hc0]; exact y.2.2)
                (Or.inr (Or.inr ⟨x.1.2, x.2.2, by omega, hx⟩))).symm
      · have hx' : (⟨(y.1 : ℕ) + 1, by rw [← hr0]; exact x.1.2⟩, x.2) ∈ S := by
          have hxe : (⟨(y.1 : ℕ) + 1, by rw [← hr0]; exact x.1.2⟩, x.2) = x :=
            Prod.ext (Fin.ext hr0.symm) rfl
          rwa [hxe]
        have hy' : (y.1, ⟨(x.2 : ℕ) + 1, by rw [← hc0]; exact y.2.2⟩) ∈ S := by
          have hye : (y.1, ⟨(x.2 : ℕ) + 1, by rw [← hc0]; exact y.2.2⟩) = y :=
            Prod.ext rfl (Fin.ext hc0.symm)
          rwa [hye]
        rw [hc0, hr0]
        calc wind ((y.1 : ℕ) + 1) (x.2 : ℕ) = wind ((y.1 : ℕ) + 1) ((x.2 : ℕ) + 1) :=
              (hwind_H ((y.1 : ℕ) + 1) x.2 (by rw [← hc0]; exact y.2.2)
                (Or.inr (Or.inl ⟨by rw [← hr0]; exact x.1.2, x.2.2, hx'⟩))).symm
          _ = wind (y.1 : ℕ) ((x.2 : ℕ) + 1) :=
              hwind_V y.1.2 (by rw [← hc0]; exact y.2.2) hy'
    have hsame : wind (u0.1.1 : ℕ) (u0.1.2 : ℕ) = wind (v0.1.1 : ℕ) (v0.1.2 : ℕ) := by
      have hwalk : ∀ {p1 p2 : {z // z ∈ S}},
          ((mooreGridGraph n m).induce (S : Set _)).Walk p1 p2 →
          wind (p1.1.1 : ℕ) (p1.1.2 : ℕ) = wind (p2.1.1 : ℕ) (p2.1.2 : ℕ) := by
        intro p1 p2 q; induction q with
        | nil => rfl
        | @cons s t _ hst _ ih => exact (hwind_adj s.1 t.1 s.2 t.2 hst).trans ih
      obtain ⟨q⟩ := hmoore; exact hwalk q
    have htop : wind (u0.1.1 : ℕ) (u0.1.2 : ℕ) = 0 := by
      rw [hu0]
      have hw0 : ∀ {x y : {z // z ∈ E}} (w : GE.Walk x y) (c : ℕ), wH w 0 c = 0 := by
        intro x y w c; induction w with
        | nil => simp [wH]
        | @cons _ _ _ _ _ ih => rw [hwH_cons, ih]; simp [hStep]
      simp [wind, hw0]
    have hbot_n : ∀ c < m, wind n c = wind n (m - 1) := by
      intro c hcm
      obtain ⟨d, hd⟩ : ∃ d, m - 1 = c + d := ⟨m - 1 - c, by omega⟩
      induction d generalizing c with
      | zero => simp [hd]
      | succ d ih =>
        rw [← hwind_H n c (by omega) (Or.inl rfl)]
        exact ih (c + 1) (by omega) (by omega)
    have hright : wind n (m - 1) = 1 := by
      have hd := hdiv_walk p n (m - 1)
      rw [hwV_zero p n (m - 1) (Or.inl rfl), add_zero] at hd
      have hwHm : ∀ {x y : {z // z ∈ E}} (w : GE.Walk x y), wH w n m = 0 := by
        intro x y w; induction w with
        | nil => simp [wH]
        | @cons s t _ hst _ ih =>
          rw [hwH_cons, ih, add_zero]
          have hs2 := s.1.2.2; have ht2 := t.1.2.2
          have hvc := vn_adj_cases hst
          have hnm : ¬ (min (s.1.2 : ℕ) (t.1.2 : ℕ) + 1 = m ∧ (s.1.2 : ℕ) ≠ (t.1.2 : ℕ)) := by
            omega
          simp [hStep, hnm]
      rw [show m - 1 + 1 = m by omega, hwHm, add_zero] at hd
      have hbb : inBox b.1 n (m - 1) = 1 := by simp [inBox, b.1.1.2, hb]
      have haa : inBox a.1 n (m - 1) = (if m - 1 = 0 ∧ (a.1.1 : ℕ) < n then 1 else 0) := by
        simp [inBox, ha, eq_comm (a := (0 : ℕ)), and_comm]
      rw [hbb, haa] at hd
      simp only [wind]
      calc (if m - 1 = 0 ∧ (a.1.1 : ℕ) < n then 1 else 0) + wH p n (m - 1)
          = (if m - 1 = 0 ∧ (a.1.1 : ℕ) < n then 1 else 0) +
              ((if m - 1 = 0 ∧ (a.1.1 : ℕ) < n then 1 else 0) + 1) := by rw [← hd]
        _ = 1 := by rw [← add_assoc, hz2_self, zero_add]
    have hbot : wind (v0.1.1 : ℕ) (v0.1.2 : ℕ) = 1 := by
      have hv_in : (⟨n - 1, by omega⟩, v0.1.2) ∈ S := by
        have : (⟨n - 1, by omega⟩, v0.1.2) = v0.1 := Prod.ext (Fin.ext hv0.symm) rfl
        exact this ▸ v0.2
      have hv_eq : wind (n - 1) (v0.1.2 : ℕ) = wind n (v0.1.2 : ℕ) := by
        have := hwind_V (show n - 1 < n by omega) v0.1.2.2 hv_in
        simpa [show n - 1 + 1 = n by omega] using this.symm
      rw [hv0, hv_eq, hbot_n _ v0.1.2.2, hright]
    exact zero_ne_one (htop.symm.trans (hsame.trans hbot))
  · -- Direction 2 (`←`): `ZMod 2` 2×2-plaquette boundary summation produces a left-to-right 4-path!
    intro hnot_block
    by_contra hnot_perc
    let GS := (mooreGridGraph n m).induce (S : Set (Fin n × Fin m))
    let GE := (vonNeumannGridGraph n m).induce (E : Set (Fin n × Fin m))
    let R (i j : ℤ) : Bool :=
      if i < 0 then true
      else if h : 0 ≤ i ∧ i < (n : ℤ) ∧ 0 ≤ j ∧ j < (m : ℤ) then
        decide (∃ (hx : (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) ∈ S)
          (u : {z // z ∈ S}), (u.1.1 : ℕ) = 0 ∧ GS.Reachable u ⟨_, hx⟩)
      else false
    let C (i j : ℤ) : Bool :=
      if h : 0 ≤ i ∧ i < (n : ℤ) ∧ 0 ≤ j ∧ j < (m : ℤ) then
        decide (∃ (hy : (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) ∈ E)
          (u : {z // z ∈ E}), (u.1.2 : ℕ) = 0 ∧ GE.Reachable u ⟨_, hy⟩)
      else false
    let inE (i j : ℤ) : Prop :=
      ∃ h : 0 ≤ i ∧ i < (n : ℤ) ∧ 0 ≤ j ∧ j < (m : ℤ),
        (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) ∈ E
    have hR_top : ∀ j : ℤ, R (-1) j = true := fun j ↦ by simp [R]
    have hR_bot : ∀ j : ℤ, 0 ≤ j → j < (m : ℤ) → R ((n : ℤ) - 1) j = false := by
      intro j hj0 hjm
      have hnn : ¬ (n : ℤ) - 1 < 0 := by omega
      have hb : 0 ≤ (n : ℤ) - 1 ∧ (n : ℤ) - 1 < (n : ℤ) ∧ 0 ≤ j ∧ j < (m : ℤ) := by omega
      dsimp only [R]
      rw [ite_eq_right hnn, dite_eq_left hb, decide_eq_false_iff_not]
      rintro ⟨hx, u, hu, hr⟩
      exact hnot_perc ⟨u, ⟨_, hx⟩, hu, by dsimp; omega, hr⟩
    have hbdry_inE : ∀ (i j i' j' : ℤ),
        0 ≤ i → i < (n : ℤ) → 0 ≤ j → j < (m : ℤ) →
        -1 ≤ i' → i' < (n : ℤ) → 0 ≤ j' → j' < (m : ℤ) →
        |i - i'| ≤ 1 → |j - j'| ≤ 1 → R i j = false → R i' j' = true → inE i j := by
      intro i j i' j' hi0 hin hj0 hjm hi'0 hi'n hj'0 hj'm hdi hdj hRf hRt
      have hni : ¬ i < 0 := by omega
      have hb : 0 ≤ i ∧ i < (n : ℤ) ∧ 0 ≤ j ∧ j < (m : ℤ) := ⟨hi0, hin, hj0, hjm⟩
      refine ⟨hb, (hmem_E _).mpr fun hxS ↦ ?_⟩
      dsimp only [R] at hRf
      rw [ite_eq_right hni, dite_eq_left hb, decide_eq_false_iff_not] at hRf
      by_cases hi'_neg : i' < 0
      · have hi_zero : i = 0 := by rw [abs_le] at hdi; omega
        exact hRf ⟨hxS, ⟨_, hxS⟩, by dsimp; omega, SimpleGraph.Reachable.refl _⟩
      · have hb' : 0 ≤ i' ∧ i' < (n : ℤ) ∧ 0 ≤ j' ∧ j' < (m : ℤ) := by omega
        dsimp only [R] at hRt
        rw [ite_eq_right hi'_neg, dite_eq_left hb', decide_eq_true_eq] at hRt
        rcases hRt with ⟨hx'S, u, hu, hru⟩
        by_cases heq : i = i' ∧ j = j'
        · rcases heq with ⟨rfl, rfl⟩
          exact hRf ⟨hxS, u, hu, hru⟩
        · have hadj : (mooreGridGraph n m).Adj
              (⟨i'.toNat, by omega⟩, ⟨j'.toNat, by omega⟩)
              (⟨i.toNat, by omega⟩, ⟨j.toNat, by omega⟩) :=
            ⟨fun h ↦ heq (by
              have h1 := congrArg (fun p : Fin n × Fin m ↦ (p.1 : ℕ)) h
              have h2 := congrArg (fun p : Fin n × Fin m ↦ (p.2 : ℕ)) h
              dsimp at h1 h2; omega),
             by dsimp; rw [abs_le] at hdi ⊢; omega,
             by dsimp; rw [abs_le] at hdj ⊢; omega⟩
          have hadjS : GS.Adj ⟨_, hx'S⟩ ⟨_, hxS⟩ := hadj
          exact hRf ⟨hxS, u, hu, hru.trans hadjS.reachable⟩
    have hC_adj : ∀ (i₁ j₁ i₂ j₂ : ℤ), inE i₁ j₁ → inE i₂ j₂ →
        |i₁ - i₂| + |j₁ - j₂| = 1 → C i₁ j₁ = C i₂ j₂ := by
      intro i₁ j₁ i₂ j₂ ⟨hb1, he1⟩ ⟨hb2, he2⟩ hvn
      have hadj : GE.Adj ⟨(⟨i₁.toNat, by omega⟩, ⟨j₁.toNat, by omega⟩), he1⟩
          ⟨(⟨i₂.toNat, by omega⟩, ⟨j₂.toNat, by omega⟩), he2⟩ := by
        change |((i₁.toNat : ℕ) : ℤ) - ((i₂.toNat : ℕ) : ℤ)| +
          |((j₁.toNat : ℕ) : ℤ) - ((j₂.toNat : ℕ) : ℤ)| = 1
        rw [Int.toNat_of_nonneg hb1.1, Int.toNat_of_nonneg hb2.1,
          Int.toNat_of_nonneg hb1.2.2.1, Int.toNat_of_nonneg hb2.2.2.1]
        exact hvn
      dsimp only [C]
      rw [dite_eq_left hb1, dite_eq_left hb2]
      exact decide_eq_decide.mpr ⟨fun ⟨_, u, hu, hr⟩ ↦ ⟨he2, u, hu, hr.trans hadj.reachable⟩,
        fun ⟨_, u, hu, hr⟩ ↦ ⟨he1, u, hu, hr.trans hadj.symm.reachable⟩⟩
    let cVal (i j : ℤ) : ZMod 2 := if C i j = true then 1 else 0
    let bEdge (i₁ j₁ i₂ j₂ : ℤ) : ZMod 2 :=
      match R i₁ j₁, R i₂ j₂ with
      | true, false => cVal i₂ j₂
      | false, true => cVal i₁ j₁
      | _, _ => 0
    have hz2_self : ∀ z : ZMod 2, z + z = 0 := fun z ↦ by fin_cases z <;> decide
    have hplaq : ∀ (r c : ℤ), -1 ≤ r → r + 1 < (n : ℤ) → 0 ≤ c → c + 1 < (m : ℤ) →
        bEdge r c (r + 1) c + bEdge r (c + 1) (r + 1) (c + 1) =
          bEdge r c r (c + 1) + bEdge (r + 1) c (r + 1) (c + 1) := by
      intro r c hr0 hrn hc0 hcm
      have hr0_of_f : ∀ j : ℤ, R r j = false → 0 ≤ r := fun j hf ↦ by
        by_contra hneg; push Not at hneg
        have : r = -1 := by omega
        rw [this, hR_top] at hf; simp at hf
      have hc_eq : ∀ (i₁ j₁ i₂ j₂ : ℤ), inE i₁ j₁ → inE i₂ j₂ →
          |i₁ - i₂| + |j₁ - j₂| = 1 → cVal i₁ j₁ = cVal i₂ j₂ :=
        fun i₁ j₁ i₂ j₂ h1 h2 hv ↦ by simp only [cVal, hC_adj i₁ j₁ i₂ j₂ h1 h2 hv]
      have h11 : |r - r| ≤ 1 := by simp
      have h12 : |r - (r + 1)| ≤ 1 := by rw [abs_le]; omega
      have h21 : |(r + 1) - r| ≤ 1 := by rw [abs_le]; omega
      have h22 : |(r + 1) - (r + 1)| ≤ 1 := by simp
      have k11 : |c - c| ≤ 1 := by simp
      have k12 : |c - (c + 1)| ≤ 1 := by rw [abs_le]; omega
      have k21 : |(c + 1) - c| ≤ 1 := by rw [abs_le]; omega
      have k22 : |(c + 1) - (c + 1)| ≤ 1 := by simp
      have hv_r : ∀ j : ℤ, |r - (r + 1)| + |j - j| = 1 :=
        fun j ↦ by rw [sub_self, abs_zero, add_zero, show r - (r + 1) = -1 by ring]; norm_num
      have hv_c : ∀ i : ℤ, |i - i| + |c - (c + 1)| = 1 :=
        fun i ↦ by rw [sub_self, abs_zero, zero_add, show c - (c + 1) = -1 by ring]; norm_num
      dsimp only [bEdge]
      cases eTL : R r c <;> cases eTR : R r (c + 1) <;>
        cases eBL : R (r + 1) c <;> cases eBR : R (r + 1) (c + 1) <;> simp only [add_zero, zero_add]
      -- Remaining nontrivial cases out of 16:
      · -- `(F, F, F, T)`: `cVal (r+1) (c+1)` not used; `TR` and `BL` connect via `TL`!
        have hrp := hr0_of_f c eTL
        have e1 := hbdry_inE r c (r + 1) (c +
          1) hrp (by omega) hc0 (by omega) (by omega) hrn (by omega) hcm h12 k12 eTL eBR
        have e2 := hbdry_inE r (c + 1) (r + 1) (c +
          1) hrp (by omega) (by omega) hcm (by omega) hrn (by omega) hcm h12 k22 eTR eBR
        have e3 := hbdry_inE (r + 1) c (r + 1) (c +
          1) (by omega) hrn hc0 (by omega) (by omega) hrn (by omega) hcm h22 k12 eBL eBR
        rw [← hc_eq r c r (c + 1) e1 e2 (hv_c r), ← hc_eq r c (r + 1) c e1 e3 (hv_r c)]
      · -- `(F, F, T, F)`: `TL` and `BR` connect via `TR`!
        have hrp := hr0_of_f c eTL
        have e1 := hbdry_inE r c (r +
          1) c hrp (by omega) hc0 (by omega) (by omega) hrn hc0 (by omega) h12 k11 eTL eBL
        have e2 := hbdry_inE r (c + 1) (r +
          1) c hrp (by omega) (by omega) hcm (by omega) hrn hc0 (by omega) h12 k21 eTR eBL
        have e4 := hbdry_inE (r + 1) (c + 1) (r +
          1) c (by omega) hrn (by omega) hcm (by omega) hrn hc0 (by omega) h22 k21 eBR eBL
        rw [hc_eq r c r (c + 1) e1 e2 (hv_c r), hc_eq r (c + 1) (r + 1) (c + 1) e2 e4 (hv_r (c +
          1))]
      · -- `(F, F, T, T)`: `TL` and `TR` are 4-adjacent!
        have hrp := hr0_of_f c eTL
        have e1 := hbdry_inE r c (r +
          1) c hrp (by omega) hc0 (by omega) (by omega) hrn hc0 (by omega) h12 k11 eTL eBL
        have e2 := hbdry_inE r (c + 1) (r + 1) (c +
          1) hrp (by omega) (by omega) hcm (by omega) hrn (by omega) hcm h12 k22 eTR eBR
        rw [hc_eq r c r (c + 1) e1 e2 (hv_c r), hz2_self]
      · -- `(F, T, F, F)`: `TL` and `BR` connect via `BL`!
        have hrp := hr0_of_f c eTL
        have e1 := hbdry_inE r c r (c +
          1) hrp (by omega) hc0 (by omega) hr0 (by omega) (by omega) hcm h11 k12 eTL eTR
        have e3 := hbdry_inE (r + 1) c r (c +
          1) (by omega) hrn hc0 (by omega) hr0 (by omega) (by omega) hcm h21 k12 eBL eTR
        have e4 := hbdry_inE (r + 1) (c + 1) r (c +
          1) (by omega) hrn (by omega) hcm hr0 (by omega) (by omega) hcm h21 k22 eBR eTR
        rw [← hc_eq (r + 1) c (r + 1) (c + 1) e3 e4 (hv_c (r + 1)), ← hc_eq r c (r +
          1) c e1 e3 (hv_r c)]
      · -- `(F, T, F, T)`: `TL` and `BL` are 4-adjacent!
        have hrp := hr0_of_f c eTL
        have e1 := hbdry_inE r c r (c +
          1) hrp (by omega) hc0 (by omega) hr0 (by omega) (by omega) hcm h11 k12 eTL eTR
        have e3 := hbdry_inE (r + 1) c (r + 1) (c +
          1) (by omega) hrn hc0 (by omega) (by omega) hrn (by omega) hcm h22 k12 eBL eBR
        rw [hc_eq r c (r + 1) c e1 e3 (hv_r c), hz2_self]
      · -- `(T, F, F, F)`: `BL` and `TR` connect via `BR`!
        have hrp := hr0_of_f (c + 1) eTR
        have e2 := hbdry_inE r (c +
          1) r c hrp (by omega) (by omega) hcm hr0 (by omega) hc0 (by omega) h11 k21 eTR eTL
        have e3 := hbdry_inE (r +
          1) c r c (by omega) hrn hc0 (by omega) hr0 (by omega) hc0 (by omega) h21 k11 eBL eTL
        have e4 := hbdry_inE (r + 1) (c +
          1) r c (by omega) hrn (by omega) hcm hr0 (by omega) hc0 (by omega) h21 k21 eBR eTL
        rw [hc_eq (r + 1) c (r + 1) (c + 1) e3 e4 (hv_c (r + 1)),
          ← hc_eq r (c + 1) (r + 1) (c + 1) e2 e4 (hv_r (c + 1))]
      · -- `(T, F, F, T)`: symmetric commutativity
        rw [add_comm]
      · -- `(T, F, T, F)`: `TR` and `BR` are 4-adjacent!
        have hrp := hr0_of_f (c + 1) eTR
        have e2 := hbdry_inE r (c + 1) r c hrp (by omega) (by omega) hcm hr0 (by omega) hc0
          (by omega) h11 k21 eTR eTL
        have e4 := hbdry_inE (r + 1) (c + 1) (r + 1) c (by omega) hrn (by omega) hcm (by omega) hrn
          hc0 (by omega) h22 k21 eBR eBL
        rw [hc_eq r (c + 1) (r + 1) (c + 1) e2 e4 (hv_r (c + 1)), hz2_self]
      · -- `(T, T, F, F)`: `BL` and `BR` are 4-adjacent!
        have e3 := hbdry_inE (r + 1) c r c (by omega) hrn hc0 (by omega) hr0 (by omega) hc0
          (by omega) h21 k11 eBL eTL
        have e4 := hbdry_inE (r + 1) (c + 1) r (c + 1) (by omega) hrn (by omega) hcm hr0
          (by omega) (by omega) hcm h21 k22 eBR eTR
        rw [hc_eq (r + 1) c (r + 1) (c + 1) e3 e4 (hv_c (r + 1)), hz2_self]
    -- Telescope in `ZMod 2`: `∑_{k=0}^{n-1} (g k + g (k + 1)) = g 0 + g n`
    have htele : ∀ (g : ℕ → ZMod 2) (N : ℕ),
        ∑ k ∈ range N, (g k + g (k + 1)) = g 0 + g N := by
      intro g N; induction N with
      | zero => simp [hz2_self]
      | succ N ih =>
        rw [sum_range_succ, ih]
        calc g 0 + g N + (g N + g (N + 1)) = g 0 + (g N + g N) + g (N + 1) := by ring
          _ = g 0 + g (N + 1) := by rw [hz2_self, add_zero]
    let colSum (c : ℕ) : ZMod 2 := ∑ k ∈ range n, bEdge ((k : ℤ) - 1) c k c
    have hcol_step : ∀ c : ℕ, c + 1 < m → colSum c = colSum (c + 1) := by
      intro c hcm
      have hs : colSum c + colSum (c + 1) =
          ∑ k ∈ range n, (bEdge ((k : ℤ) - 1) c ((k : ℤ) - 1) (c + 1) +
            bEdge k c k (c + 1)) := by
        simp only [colSum, ← sum_add_distrib]
        refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k < n := mem_range.mp hk
        simpa [sub_add_cancel] using hplaq ((k : ℤ) - 1) c (by omega) (by simp [hkn])
          (by positivity) (by exact_mod_cast hcm)
      have htel := htele (fun k : ℕ ↦ bEdge ((k : ℤ) - 1) c ((k : ℤ) - 1) (c + 1)) n
      simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at htel
      rw [htel] at hs
      have htop0 : bEdge (-1) c (-1) (c + 1) = 0 := by simp [bEdge, hR_top]
      have hbot0 : bEdge ((n : ℤ) - 1) c ((n : ℤ) - 1) (c + 1) = 0 := by
        simp [bEdge, hR_bot c (by positivity) (by omega),
          hR_bot (c + 1) (by positivity) (by exact_mod_cast hcm)]
      rw [htop0, hbot0, add_zero] at hs
      calc colSum c = colSum c + (colSum (c + 1) + colSum (c + 1)) := by rw [hz2_self, add_zero]
        _ = (colSum c + colSum (c + 1)) + colSum (c + 1) := by ring
        _ = colSum (c + 1) := by rw [hs, zero_add]
    have hcol_const : ∀ c < m, colSum c = colSum 0 := by
      intro c hcm; induction c with
      | zero => rfl
      | succ c ih => rw [← hcol_step c hcm, ih (by omega)]
    have hcol0 : colSum 0 = 1 := by
      have hC0 : ∀ k : ℕ, k < n → inE k 0 → cVal k 0 = 1 := by
        intro k hkn ⟨hb, he⟩
        have hC : C k 0 = true := by
          dsimp only [C]
          rw [dite_eq_left hb]
          exact decide_eq_true ⟨he, ⟨_, he⟩, rfl, SimpleGraph.Reachable.refl _⟩
        simp [cVal, hC]
      have hterm : ∀ k ∈ range n, bEdge ((k : ℤ) - 1) 0 k 0 =
          (if R ((k : ℤ) - 1) 0 then 1 else 0) + (if R k 0 then 1 else 0) := by
        intro k hk
        have hkn : k < n := mem_range.mp hk
        dsimp only [bEdge]
        cases e1 : R ((k : ℤ) - 1) 0 <;> cases e2 : R k 0
        · simp
        · have hk1 : 0 ≤ (k : ℤ) - 1 := by
            by_contra hn'
            have hneg : (k : ℤ) - 1 = -1 := by omega
            rw [hneg, hR_top] at e1; simp at e1
          have hkm1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [← hkm1] at e1 ⊢
          have hc0 := hC0 (k - 1) (by omega) (hbdry_inE ((k - 1 : ℕ) : ℤ) 0 k 0 (by positivity)
            (by omega) le_rfl (by omega) (by omega) (by exact_mod_cast hkn) le_rfl (by omega)
            (by rw [abs_le]; omega) (by simp) e1 e2)
          simpa using hc0
        · have hc0 := hC0 k hkn (hbdry_inE k 0 ((k : ℤ) - 1) 0 (by positivity)
            (by exact_mod_cast hkn) le_rfl (by omega) (by omega) (by omega) le_rfl (by omega)
            (by rw [abs_le]; omega) (by simp) e2 e1)
          simpa using hc0
        · simpa using (hz2_self 1).symm
      rw [show colSum 0 = ∑ k ∈ range n, bEdge ((k : ℤ) - 1) 0 k 0 from rfl,
        sum_congr rfl hterm]
      have ht := htele (fun k : ℕ ↦ (if R ((k : ℤ) - 1) 0 then (1 : ZMod 2) else 0)) n
      simp only [Nat.cast_zero, zero_sub, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at ht
      rw [ht, hR_top, hR_bot 0 le_rfl (by omega)]
      rfl
    have hcolm : colSum (m - 1) = 1 := (hcol_const (m - 1) (by omega)).trans hcol0
    obtain ⟨k, hk_mem, hkne⟩ : ∃ k ∈ range n, bEdge ((k : ℤ) - 1) ((m - 1 : ℕ) : ℤ) k ((m -
      1 : ℕ) : ℤ) ≠ 0 := by
      by_contra hall; push Not at hall
      exact one_ne_zero (hcolm.symm.trans (sum_eq_zero hall))
    have hexC : ∃ i : ℤ, 0 ≤ i ∧ i < (n : ℤ) ∧ C i ((m - 1 : ℕ) : ℤ) = true := by
      dsimp only [bEdge, cVal] at hkne
      have hkn : k < n := mem_range.mp hk_mem
      cases e1 : R ((k : ℤ) - 1) ((m - 1 : ℕ) : ℤ) <;>
        cases e2 : R k ((m - 1 : ℕ) : ℤ) <;>
        simp only [e1, e2, ne_eq, not_true_eq_false, ite_eq_right_iff, one_ne_zero, imp_false,
          Bool.not_eq_true, Bool.not_eq_false] at hkne
      · have hk0 : 0 ≤ (k : ℤ) - 1 := by
          by_contra hn'
          have hneg : (k : ℤ) - 1 = -1 := by omega
          rw [hneg, hR_top] at e1; simp at e1
        exact ⟨(k : ℤ) - 1, hk0, by omega, hkne⟩
      · exact ⟨k, by positivity, by exact_mod_cast hkn, hkne⟩
    rcases hexC with ⟨i, hi0, hin, hCt⟩
    have hb : 0 ≤ i ∧ i < (n : ℤ) ∧ 0 ≤ ((m - 1 : ℕ) : ℤ) ∧ ((m - 1 : ℕ) : ℤ) < (m : ℤ) :=
      ⟨hi0, hin, by positivity, by omega⟩
    dsimp only [C] at hCt
    rw [dite_eq_left hb, decide_eq_true_eq] at hCt
    rcases hCt with ⟨hy, u, hu, hr⟩
    exact hnot_block ⟨u, ⟨_, hy⟩, hu, by dsimp, hr⟩

/-! ### §5.2 Exact Terminal-State Enumerations in `(n, n)`, `(n, 2)`, `(n, 3)`, `(n, 4)` -/

/-- Exact complementary blocking-set identity from Moore–von Neumann duality: for `n, m ≥ 1` and
`d ≤ n * m`, `terminalStateCount n m (n * m - d) + (blockingStates n m d).card =
  (n * m).choose (n * m - d)`. -/
theorem terminalStateCount_add_blocking {n m d : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (hd : d ≤ n * m) :
    terminalStateCount n m (n * m - d) + (blockingStates n m d).card =
      (n * m).choose (n * m - d) := by
  classical
  have hblk_eq : blockingStates n m d = (statesOfCard n m d).filter (vonNeumannBlocksLR n m) := by
    ext E; simp
  rw [hblk_eq]
  have hcomp : ((statesOfCard n m (n * m - d)).filter fun S ↦ ¬ percolates n m S).card =
      (blockingStates n m d).card := by
    refine card_bij (fun S _ ↦ univ \ S) (fun S hS ↦ ?_) (fun S₁ _ S₂ _ h ↦ ?_) fun E hE ↦ ?_
    · rcases mem_filter.mp hS with ⟨hSc, hnp⟩
      have hcardE : (univ \ S).card = d := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, (mem_filter.mp hSc).2]; omega
      have hblk : vonNeumannBlocksLR n m (univ \ S) := by
        by_contra hnb; exact hnp ((percolates_iff_not_vonNeumannBlocksLR hn hm S).mpr hnb)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcardE⟩, hblk⟩
    · ext x
      have hx := Finset.ext_iff.mp h x
      simp only [Finset.mem_sdiff, mem_univ, true_and, not_iff_not] at hx
      exact hx
    · rcases mem_filter.mp hE with ⟨hEc, hblk⟩
      have hrev : univ \ (univ \ E) = E := by
        ext x; simp only [Finset.mem_sdiff, mem_univ, true_and, not_not]
      refine ⟨univ \ E, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, fun hp ↦
        (percolates_iff_not_vonNeumannBlocksLR hn hm (univ \ E)).mp hp (by rwa [hrev])⟩, hrev⟩
      rw [card_sdiff_of_subset (subset_univ E), card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, (mem_filter.mp hEc).2]
  have hpart := card_filter_add_card_filter_not (s := statesOfCard n m (n * m - d))
    (percolates n m)
  rw [hcomp, card_statesOfCard] at hpart
  exact hpart

/-- Any left-to-right von Neumann blocking set `E ⊆ Fin n × Fin m` hits every column `0..m - 1`,
hence has `m ≤ E.card`, with equality `E.card = m` iff `E` is one of the `n` full rows. -/
theorem vonNeumannBlocksLR_card_and_min {n m : ℕ} (hm : 1 ≤ m) :
    (∀ E : Finset (Fin n × Fin m), vonNeumannBlocksLR n m E →
      ∀ c : Fin m, ∃ r : Fin n, (r, c) ∈ E) ∧
    (∀ d < m, (blockingStates n m d).card = 0) ∧
    (blockingStates n m m).card = n := by
  classical
  have hblk_eq : ∀ d,
      blockingStates n m d = (statesOfCard n m d).filter (vonNeumannBlocksLR n m) := fun d ↦ by
    ext E; simp
  simp_rw [hblk_eq]
  have hhit : ∀ E : Finset (Fin n × Fin m), vonNeumannBlocksLR n m E →
      ∀ c : Fin m, ∃ r : Fin n, (r, c) ∈ E := by
    rintro E ⟨u, v, hu, hv, ⟨w⟩⟩ c
    have hwalk : ∀ {a b : {x // x ∈ E}},
        ((vonNeumannGridGraph n m).induce (E : Set _)).Walk a b →
        (a.1.2 : ℕ) ≤ (c : ℕ) → (c : ℕ) ≤ (b.1.2 : ℕ) → ∃ r : Fin n, (r, c) ∈ E := by
      intro a b q; induction q with
      | @nil a =>
        intro h1 h2
        have hca : c = a.1.2 := Fin.ext (by omega)
        exact ⟨a.1.1, hca ▸ a.2⟩
      | @cons x y _ hxy _ ih =>
        intro h1 h2
        by_cases hcx : c = x.1.2
        · exact ⟨x.1.1, hcx ▸ x.2⟩
        · have hstep : |(x.1.2 : ℤ) - (y.1.2 : ℤ)| ≤ 1 := by
            change |(x.1.1 : ℤ) - (y.1.1 : ℤ)| + |(x.1.2 : ℤ) - (y.1.2 : ℤ)| = 1 at hxy
            linarith [abs_nonneg ((x.1.1 : ℤ) - (y.1.1 : ℤ))]
          rw [abs_le] at hstep
          have hne : (c : ℕ) ≠ (x.1.2 : ℕ) := fun h ↦ hcx (Fin.ext h)
          exact ih (by omega) h2
    exact hwalk w (by omega) (by have := c.2; omega)
  have hcol_lb : ∀ E : Finset (Fin n × Fin m), vonNeumannBlocksLR n m E → m ≤ E.card := by
    intro E hE
    calc m = (univ : Finset (Fin m)).card := (card_fin m).symm
      _ ≤ (E.image Prod.snd).card := card_le_card fun c _ ↦ by
          rcases hhit E hE c with ⟨r, hr⟩; exact mem_image.mpr ⟨(r, c), hr, rfl⟩
      _ ≤ E.card := card_image_le
  have hlt : ∀ d < m, ((statesOfCard n m d).filter (vonNeumannBlocksLR n m)).card = 0 := by
    intro d hd
    rw [card_eq_zero, filter_eq_empty_iff]
    intro E hE hblk
    have := hcol_lb E hblk; rw [(mem_filter.mp hE).2] at this; omega
  let fullRow (r : Fin n) : Finset (Fin n × Fin m) := univ.image fun c : Fin m ↦ (r, c)
  have hrow_card : ∀ r : Fin n, (fullRow r).card = m := fun r ↦ by
    rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2, card_fin]
  have hrow_blk : ∀ r : Fin n, vonNeumannBlocksLR n m (fullRow r) := by
    intro r
    have hreach : ∀ (k : ℕ) (hk : k < m),
        ((vonNeumannGridGraph n m).induce ((fullRow r : Finset _) : Set _)).Reachable
          ⟨(r, ⟨0, hm⟩), mem_image_of_mem _ (mem_univ _)⟩
          ⟨(r, ⟨k, hk⟩), mem_image_of_mem _ (mem_univ _)⟩ := by
      intro k; induction k with
      | zero => intro _; exact .refl _
      | succ k ih =>
        intro hk
        refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
        change |(r : ℤ) - (r : ℤ)| + |(k : ℤ) - ((k + 1 : ℕ) : ℤ)| = 1
        rw [sub_self, abs_zero, zero_add, show (k : ℤ) - ((k + 1 : ℕ) : ℤ) = -1 by push_cast; ring]
        norm_num
    exact ⟨_, _, rfl, rfl, hreach (m - 1) (by omega)⟩
  have hmin : (blockingStates n m m).card = n := by
    refine (card_bij (fun r _ ↦ fullRow r)
      (fun r _ ↦ mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hrow_card r⟩, hrow_blk r⟩)
      (fun r₁ _ r₂ _ h ↦ by
        have : (r₁, (⟨0, hm⟩ : Fin m)) ∈ fullRow r₂ := h ▸ mem_image_of_mem _ (mem_univ _)
        rcases mem_image.mp this with ⟨_, _, heq⟩
        exact (Prod.mk.inj heq).1.symm)
      fun E hE ↦ ?_).symm.trans (card_fin n)
    rcases mem_filter.mp hE with ⟨hEc, hblk⟩
    have hcard_m : E.card = m := (mem_filter.mp hEc).2
    -- Every column has a UNIQUE element in `E`
    have huniq_col : ∀ p q : Fin n × Fin m, p ∈ E → q ∈ E → p.2 = q.2 → p.1 = q.1 := by
      intro p q hp hq hcol
      by_contra hne
      have hlt_img : (E.image Prod.snd).card < E.card := by
        have hle_er : (E.image Prod.snd).card ≤ (E.erase q).card := by
          calc (E.image Prod.snd).card = ((E.erase q).image Prod.snd).card := by
                congr 1; ext c; simp only [mem_image, mem_erase]
                refine ⟨fun ⟨z, hz, hzc⟩ ↦ ?_, fun ⟨z, ⟨_, hz⟩, hzc⟩ ↦ ⟨z, hz, hzc⟩⟩
                by_cases hzq : z = q
                · exact ⟨p, ⟨fun hpq ↦ hne (congrArg Prod.fst hpq), hp⟩, hcol.trans (hzq ▸ hzc)⟩
                · exact ⟨z, ⟨hzq, hz⟩, hzc⟩
            _ ≤ (E.erase q).card := card_image_le
        have := card_erase_lt_of_mem hq; omega
      have hge_img : m ≤ (E.image Prod.snd).card := by
        calc m = (univ : Finset (Fin m)).card := (card_fin m).symm
          _ ≤ (E.image Prod.snd).card := card_le_card fun c _ ↦ by
              rcases hhit E hblk c with ⟨r, hr⟩; exact mem_image.mpr ⟨(r, c), hr, rfl⟩
      omega
    -- Along any walk in `E`, every step must change column (since each column has 1 element),
    -- so every step preserves row!
    rcases hblk with ⟨u, v, hu, hv, ⟨w⟩⟩
    have hwalk_row : ∀ {a b : {x // x ∈ E}} (q : ((vonNeumannGridGraph n m).induce _).Walk a b)
        (z : {x // x ∈ E}), z ∈ q.support → z.1.1 = a.1.1 := by
      intro a b q; induction q with
      | nil =>
        intro z hz
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        rw [hz]
      | @cons x y _ hxy rest ih =>
        intro z hz
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · rfl
        · have hyx : y.1.1 = x.1.1 := by
            change |(x.1.1 : ℤ) - (y.1.1 : ℤ)| + |(x.1.2 : ℤ) - (y.1.2 : ℤ)| = 1 at hxy
            by_cases hcol : x.1.2 = y.1.2
            · exact (huniq_col x.1 y.1 x.2 y.2 hcol).symm
            · have hne_c : (x.1.2 : ℕ) ≠ (y.1.2 : ℕ) := fun h ↦ hcol (Fin.ext h)
              have hc1 : 1 ≤ |(x.1.2 : ℤ) - (y.1.2 : ℤ)| :=
                Int.one_le_abs (by omega)
              have hr0 : |(x.1.1 : ℤ) - (y.1.1 : ℤ)| ≤ 0 := by linarith
              rw [abs_le] at hr0
              exact Fin.ext (by omega)
          exact (ih z hz').trans hyx
    -- Every column `c` appears in `w.support`, so `fullRow u.1.1 ⊆ E`, hence equal by cardinality!
    have hsub : fullRow u.1.1 ⊆ E := by
      intro p hp
      rcases mem_image.mp hp with ⟨c, _, rfl⟩
      have hsup : ∀ {a b : {x // x ∈ E}} (q : ((vonNeumannGridGraph n m).induce _).Walk a b),
          (a.1.2 : ℕ) ≤ (c : ℕ) → (c : ℕ) ≤ (b.1.2 : ℕ) →
          ∃ z ∈ q.support, z.1.2 = c := by
        intro a b q; induction q with
        | @nil a =>
          intro h1 h2
          exact ⟨a, by simp, Fin.ext (by omega)⟩
        | @cons x y _ hxy rest ih =>
          intro h1 h2
          by_cases hcx : x.1.2 = c
          · exact ⟨x, SimpleGraph.Walk.start_mem_support _, hcx⟩
          · change |(x.1.1 : ℤ) - (y.1.1 : ℤ)| + |(x.1.2 : ℤ) - (y.1.2 : ℤ)| = 1 at hxy
            have hstep : |(x.1.2 : ℤ) - (y.1.2 : ℤ)| ≤ 1 := by
              linarith [abs_nonneg ((x.1.1 : ℤ) - (y.1.1 : ℤ))]
            rw [abs_le] at hstep
            have : (x.1.2 : ℕ) ≠ (c : ℕ) := fun h ↦ hcx (Fin.ext h)
            rcases ih (by omega) h2 with ⟨z, hz, hzc⟩
            exact ⟨z, List.mem_cons_of_mem _ hz, hzc⟩
      obtain ⟨z, hz, hzc⟩ := hsup w (by omega) (by have := c.2; omega)
      have hzr := hwalk_row w z hz
      have hzp : z.1 = (u.1.1, c) := Prod.ext hzr hzc
      exact hzp ▸ z.2
    exact ⟨u.1.1, mem_univ _, eq_of_subset_of_card_le hsub (by rw [hcard_m, hrow_card])⟩
  exact ⟨hhit, hlt, hmin⟩

/-- **Exact Square-Matrix Terminal State Counts** (`main.tex:2854–2872`):
1. `p(n, j) = 0` for `j < n` (`main.tex:2854`);
2. `p(n, n) = (n + 2) * 3^(n - 2) + 2 * ∑_{k=0}^{n-3} M_k * (n - k - 2) * 3^(n - k - 3)` for
   `n ≥ 2` (Mertens' formula via Motzkin numbers, `main.tex:2860`);
3. `p(n, n^2 - n) = binom(n^2, n^2 - n) - n` for `n ≥ 1` (`main.tex:2866`);
4. `p(n, j) = binom(n^2, j)` for `j > n^2 - n` (`main.tex:2872`). -/
theorem exact_terminalStates2D_square (n : ℕ) :
    (∀ j < n, terminalStates2D n j = 0) ∧
    (2 ≤ n → terminalStates2D n n = (n + 2) * 3 ^ (n - 2) +
      2 * ∑ k ∈ range (n - 2), motzkinNum k * (n - k - 2) * 3 ^ (n - k - 3)) ∧
    (1 ≤ n → terminalStates2D n (n ^ 2 - n) = (n ^ 2).choose (n ^ 2 - n) - n) ∧
    (∀ j, n ^ 2 - n < j → terminalStates2D n j = (n ^ 2).choose j) := by
  classical
  have hrow_hit : ∀ S : Finset (Fin n × Fin n), percolates n n S →
      ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ S := by
    rintro S ⟨u, v, hu, hv, ⟨w⟩⟩ r
    have hwalk : ∀ {a b : {x // x ∈ S}}, ((mooreGridGraph n n).induce _).Walk a b →
        (a.1.1 : ℕ) ≤ (r : ℕ) → (r : ℕ) ≤ (b.1.1 : ℕ) → ∃ c : Fin n, (r, c) ∈ S := by
      intro a b q; induction q with
      | @nil a => intro h1 h2; exact ⟨a.1.2, (show r = a.1.1 from Fin.ext (by omega)) ▸ a.2⟩
      | @cons x y _ hxy _ ih =>
        intro h1 h2
        by_cases hrx : r = x.1.1
        · exact ⟨x.1.2, hrx ▸ x.2⟩
        · have hstep : |(x.1.1 : ℤ) - (y.1.1 : ℤ)| ≤ 1 := hxy.2.1
          rw [abs_le] at hstep
          have : (r : ℕ) ≠ (x.1.1 : ℕ) := fun h ↦ hrx (Fin.ext h)
          exact ih (by omega) h2
    exact hwalk w (by omega) (by have := r.2; omega)
  refine ⟨fun j hj ↦ ?_, fun hn2 ↦ ?_, fun hn1 ↦ ?_, fun j hj ↦ ?_⟩
  · simp only [terminalStates2D_eq_count, terminalStateCount_eq_card, card_eq_zero,
    filter_eq_empty_iff]
    intro S hS hp
    have hge : n ≤ S.card := by
      calc n = (univ : Finset (Fin n)).card := (card_fin n).symm
        _ ≤ (S.image Prod.fst).card := card_le_card fun r _ ↦ by
            rcases hrow_hit S hp r with ⟨c, hc⟩; exact mem_image.mpr ⟨(r, c), hc, rfl⟩
        _ ≤ S.card := card_image_le
    rw [(mem_filter.mp hS).2] at hge; omega
  · -- Biject percolating `n`-subsets with `PaperLib.BoundedKingPath.boundedKingPaths n`
    rw [← PaperLib.BoundedKingPath.card_boundedKingPaths_eq_motzkin_sum hn2]
    refine (card_bij (fun f _ ↦ univ.image fun i : Fin n ↦ (i, f i))
      (fun f hf ↦ ?_) (fun f₁ _ f₂ _ h ↦ ?_) fun S hS ↦ ?_).symm
    · have hstep := (PaperLib.BoundedKingPath.mem_boundedKingPaths.mp hf)
      have hcard : (univ.image fun i : Fin n ↦ (i, f i)).card = n := by
        rw [Finset.card_image_of_injective _ fun a b heq ↦ (Prod.mk.inj heq).1, card_fin]
      have hreach : ∀ (k : ℕ) (hk : k < n),
          ((mooreGridGraph n n).induce
            ((univ.image fun i : Fin n ↦ (i, f i) : Finset _) : Set _)).Reachable
            ⟨(⟨0, by omega⟩, f ⟨0, by omega⟩), mem_image_of_mem _ (mem_univ _)⟩
            ⟨(⟨k, hk⟩, f ⟨k, hk⟩), mem_image_of_mem _ (mem_univ _)⟩ := by
        intro k; induction k with
        | zero => intro _; exact .refl _
        | succ k ih =>
          intro hk
          refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
          have hne : ((⟨k, by omega⟩ : Fin n), f ⟨k, by omega⟩) ≠ (⟨k + 1, hk⟩, f ⟨k + 1, hk⟩) := by
            intro heq
            have hv := congrArg (fun p : Fin n × Fin n ↦ (p.1 : ℕ)) heq
            dsimp at hv; omega
          refine ⟨hne, by dsimp; rw [abs_le]; omega, ?_⟩
          have hs := hstep ⟨k, _root_.Nat.lt_of_succ_lt hk⟩ hk; dsimp at hs ⊢; rwa [abs_sub_comm]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hcard⟩,
        ⟨_, _, rfl, rfl, hreach (n - 1) (by omega)⟩⟩
    · funext i
      have : (i, f₁ i) ∈ (univ.image fun r : Fin n ↦ (r, f₂ r)) :=
        h ▸ mem_image_of_mem _ (mem_univ i)
      rcases mem_image.mp this with ⟨r, _, heq⟩
      have hri : r = i := (Prod.mk.inj heq).1
      subst hri; exact (Prod.mk.inj heq).2.symm
    · rcases mem_filter.mp hS with ⟨hSc, hp⟩
      have hSn : S.card = n := (mem_filter.mp hSc).2
      have hex := hrow_hit S hp
      let f : Fin n → Fin n := fun r ↦ Classical.choose (hex r)
      have hfS : ∀ r : Fin n, (r, f r) ∈ S := fun r ↦ Classical.choose_spec (hex r)
      let img : Finset (Fin n × Fin n) := univ.image fun r : Fin n ↦ (r, f r)
      have himg_eq : img = S := eq_of_subset_of_card_le
        (fun p hp' ↦ by rcases mem_image.mp hp' with ⟨r, _, rfl⟩; exact hfS r)
        (by rw [hSn, card_image_of_injective _ fun a b h ↦ (Prod.mk.inj h).1, card_fin])
      have huniq : ∀ p ∈ S, p.2 = f p.1 := fun p hp' ↦ by
        rcases mem_image.mp (himg_eq.symm ▸ hp') with ⟨r, _, heq⟩
        have hri : r = p.1 := (Prod.mk.inj heq).1
        subst hri; exact (Prod.mk.inj heq).2.symm
      -- Show `|(f(k+1) : ℤ) - (f k : ℤ)| ≤ 1` because any Moore path from row `0` to row `n - 1`
      -- must contain an edge from row `k` to row `k + 1`!
      have hstep : ∀ (r : Fin n) (hk : (r : ℕ) + 1 < n),
          |((f ⟨(r : ℕ) + 1, hk⟩ : ℕ) : ℤ) - ((f r : ℕ) : ℤ)| ≤ 1 := by
        intro r hk
        set k : ℕ := (r : ℕ)
        rcases hp with ⟨u, v, hu, hv, ⟨w⟩⟩
        have hcross : ∀ {a b : {x // x ∈ S}} (q : ((mooreGridGraph n n).induce _).Walk a b),
            (a.1.1 : ℕ) ≤ k → k + 1 ≤ (b.1.1 : ℕ) →
            ∃ x y : Fin n × Fin n, x ∈ S ∧ y ∈ S ∧ (x.1 : ℕ) = k ∧ (y.1 : ℕ) = k + 1 ∧
              (mooreGridGraph n n).Adj x y := by
          intro a b q; induction q with
          | nil => intro h1 h2; omega
          | @cons s t _ hst _ ih =>
            intro h1 h2
            by_cases ht_le : (t.1.1 : ℕ) ≤ k
            · exact ih ht_le h2
            · have hs_step : |(s.1.1 : ℤ) - (t.1.1 : ℤ)| ≤ 1 := hst.2.1
              rw [abs_le] at hs_step
              exact ⟨s.1, t.1, s.2, t.2, by omega, by omega, hst⟩
        obtain ⟨x, y, hxS, hyS, hxr, hyr, hxy⟩ := hcross w (by omega) (by omega)
        have hxc : x.2 = f r :=
          (huniq x hxS).trans (congrArg f (Fin.ext hxr))
        have hyc : y.2 = f ⟨k + 1, hk⟩ := (huniq y hyS).trans (congrArg f (Fin.ext hyr))
        have h2 := hxy.2.2; rw [hxc, hyc, abs_sub_comm] at h2; exact h2
      exact ⟨f, PaperLib.BoundedKingPath.mem_boundedKingPaths.mpr hstep, himg_eq⟩
  · have hle : n ≤ n * n := by nlinarith
    have hd := terminalStateCount_add_blocking hn1 hn1 hle
    rw [(vonNeumannBlocksLR_card_and_min hn1).2.2] at hd
    dsimp only [terminalStates2D_eq_count]; rw [sq]; omega
  · rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn1
    · have hjpos : 0 < j := by simpa using hj
      rw [_root_.Nat.choose_eq_zero_of_lt (by simpa using hjpos)]
      simp only [terminalStates2D_eq_count, terminalStateCount_eq_card, statesOfCard_eq_filter,
        card_eq_zero,
        filter_eq_empty_iff, mem_filter]
      intro S hS _; have h0 : S.card ≤ 0 := (card_le_univ S).trans (by simp); omega
    · by_cases hjn : j ≤ n ^ 2
      · set d := n * n - j
        have hd_lt : d < n := by simp only [d]; rw [sq] at hj hjn; omega
        have hsub : n * n - d = j := by simp only [d]; rw [sq] at hjn; omega
        have hd_eq := terminalStateCount_add_blocking hn1 hn1 (show d ≤ n * n by omega)
        rw [(vonNeumannBlocksLR_card_and_min hn1).2.1 d hd_lt, add_zero, hsub, ← sq] at hd_eq
        exact hd_eq
      · rw [_root_.Nat.choose_eq_zero_of_lt (by omega)]
        simp only [terminalStates2D_eq_count, terminalStateCount_eq_card, statesOfCard_eq_filter,
          card_eq_zero,
          filter_eq_empty_iff, mem_filter]
        intro S hS _
        have hle_u : S.card ≤ n ^ 2 :=
          (card_le_univ S).trans (by rw [Fintype.card_prod, Fintype.card_fin, ← sq])
        omega

/-- **2D Full Coupon-Collector, Partial Expectation, and Best-Case Iteration Tail Sum**
(`main.tex:2878–2899, 2930–2943`):
1. Filling an `n × n` grid (`n ≥ 1`) takes `∑_{i=0}^∞ (1 - (n^2)! / (n^2)^i * S(i, n^2)) =
   n^2 * H_{n^2}` expected iterations;
2. Occupying `k ≤ n^2` distinct cells takes `I(n, k) = n^2 * (H_{n^2} - H_{n^2 - k})` iterations;
3. Setting `p(n, j) = binom(n^2, j)` for `j ≥ n` yields exact expectation
   `∑_{i=0}^∞ (1 - ∑_{j=n}^i H_{n^2}(i, j)) = n^2 * (H_{n^2} - H_{n^2 - n})`, which is
   asymptotically equivalent to `n` (`ratio → 1`, hence `Θ(n)`). -/
theorem expected_iterations_2D_bounds :
    (∀ n ≥ 1,
      HasSum (fun i : ℕ ↦ 1 - ((n ^ 2).factorial : ℝ) / ((n ^ 2 : ℕ) : ℝ) ^ i *
        (Nat.stirlingSecond i (n ^ 2) : ℝ)) (fullExpectedIters (n ^ 2))) ∧
    (∀ n ≥ 1, ∀ k ≤ n ^ 2,
      HasSum (fun i : ℕ ↦ ∑ j ∈ range k, distinctOccupancyProb (n ^ 2) i j)
        (partialExpectedIters (n ^ 2) k)) ∧
    (∀ n ≥ 1,
      HasSum (fun i : ℕ ↦ 1 - ∑ j ∈ Icc n i, distinctOccupancyProb (n ^ 2) i j)
        (partialExpectedIters (n ^ 2) n)) ∧
    Tendsto (fun n : ℕ ↦ partialExpectedIters (n ^ 2) n / (n : ℝ)) atTop (𝓝 1) := by
  refine ⟨fun n hn ↦ ?_, fun n hn k hk ↦ ?_,
    fun n hn ↦ UniformOccupancy.hasSum_partialCouponCollector_tail (by positivity) (by nlinarith),
    ?_⟩
  · simpa [← UniformOccupancy.uniformDistinctProb_self] using
      UniformOccupancy.hasSum_couponCollector_tail (show 0 < n ^ 2 by positivity)
  · have hM : 0 < n ^ 2 := by positivity
    refine (UniformOccupancy.hasSum_partialCouponCollector_tail hM hk).congr_fun fun i ↦ ?_
    have h1 := UniformOccupancy.sum_uniformDistinctProb hM i
    by_cases hik : k ≤ i
    · have hunion : range (i + 1) = range k ∪ Icc k i := by
        ext j; simp only [mem_range, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (range k) (Icc k i) :=
        disjoint_left.mpr fun j ha hb ↦ by
          have := mem_range.mp ha; have := mem_Icc.mp hb; omega
      rw [hunion, sum_union hdisj] at h1
      dsimp only [distinctOccupancyProb_eq_uniform]
      linarith
    · have hemp : Icc k i = ∅ := Icc_eq_empty (by omega)
      rw [hemp, sum_empty, sub_zero, ← h1]
      dsimp only [distinctOccupancyProb_eq_uniform]
      exact (sum_subset (range_mono (by omega : i + 1 ≤ k)) fun j _ hji ↦
        UniformOccupancy.uniformDistinctProb_eq_zero_of_iter_lt
          (by rw [mem_range] at hji; omega)).symm
  · have hM : Tendsto (fun n : ℕ ↦ n ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by omega : 2 ≠ 0)).comp tendsto_id
    have hko : (fun n : ℕ ↦ (n : ℝ)) =o[atTop] (fun n : ℕ ↦ ((n ^ 2 : ℕ) : ℝ)) := by
      rw [Asymptotics.isLittleO_iff_tendsto']
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        refine h0.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have hne : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
        push_cast; field_simp
      · filter_upwards [eventually_gt_atTop 0] with n hn h0
        have hp : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by exact_mod_cast (pow_pos hn 2)
        linarith
    exact UniformOccupancy.tendsto_partialCouponCollectorTime_div_of_isLittleO hM hko
      (eventually_gt_atTop 0)

/-- **Exact `(n, 2)` Strip Terminal-State Formula via Gould Sequence and Stirling Numbers**
(`main.tex:3024–3093`): for every `n ≥ 1` and `k ≤ 2 * n`,
`terminalStateCount n 2 k = 2^(2 n - k) * binom(n, 2 n - k)`, matching the Gould sequence (`G`),
odd factorial denominator (`μ`), signed Stirling first-kind sum, falling-factorial formula, Gamma
function ratio (for `n ≤ k ≤ 2 n`), all nine evaluations `d = 0..8` (`main.tex:3028–3036`), and
yielding a summable survival probability `∑_{i=0}^∞ (1 - terminationCDF n 2 i)`. -/
theorem exact_terminalStateCount_strip2 {n : ℕ} (hn : 1 ≤ n) :
    (∀ k ≤ 2 * n, terminalStateCount n 2 k = 2 ^ (2 * n - k) * n.choose (2 * n - k)) ∧
    (∀ k ≤ 2 * n, (terminalStateCount n 2 k : ℝ) =
      ((gouldSeq (2 * n - k) : ℝ) / (gouldDenom (2 * n - k) : ℝ)) *
        ∑ i ∈ range (2 * n - k + 1), (n : ℝ) ^ i * (stirlingFirstSigned (2 * n - k) i : ℝ)) ∧
    (∀ k, n ≤ k → k ≤ 2 * n → (terminalStateCount n 2 k : ℝ) =
      (2 : ℝ) ^ (2 * n - k) * Real.Gamma ((n : ℝ) + 1) /
        (Real.Gamma ((k : ℝ) - (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) - (k : ℝ) + 1))) ∧
    (let x : ℝ := (n : ℝ);
      (terminalStateCount n 2 (2 * n) : ℝ) = 1 ∧
      (terminalStateCount n 2 (2 * n - 1) : ℝ) = 2 * x ∧
      (terminalStateCount n 2 (2 * n - 2) : ℝ) = 2 * (x ^ 2 - x) ∧
      (2 ≤ n → (terminalStateCount n 2 (2 * n - 3) : ℝ) = (4 / 3) * (x ^ 3 - 3 * x ^ 2 + 2 * x)) ∧
      (2 ≤ n → (terminalStateCount n 2 (2 * n - 4) : ℝ) =
        (2 / 3) * (x ^ 4 - 6 * x ^ 3 + 11 * x ^ 2 - 6 * x)) ∧
      (3 ≤ n → (terminalStateCount n 2 (2 * n - 5) : ℝ) =
        (4 / 15) * (x ^ 5 - 10 * x ^ 4 + 35 * x ^ 3 - 50 * x ^ 2 + 24 * x)) ∧
      (3 ≤ n → (terminalStateCount n 2 (2 * n - 6) : ℝ) =
        (4 / 45) * (x ^ 6 - 15 * x ^ 5 + 85 * x ^ 4 - 225 * x ^ 3 + 274 * x ^ 2 - 120 * x)) ∧
      (4 ≤ n → (terminalStateCount n 2 (2 * n - 7) : ℝ) =
        (8 / 315) * (x ^ 7 - 21 * x ^ 6 + 175 * x ^ 5 - 735 * x ^ 4 + 1624 * x ^ 3 -
          1764 * x ^ 2 + 720 * x)) ∧
      (4 ≤ n → (terminalStateCount n 2 (2 * n - 8) : ℝ) =
        (2 / 315) * (x ^ 8 - 28 * x ^ 7 + 322 * x ^ 6 - 1960 * x ^ 5 + 6769 * x ^ 4 -
          13132 * x ^ 3 + 13068 * x ^ 2 - 5040 * x))) ∧
    Summable (fun i : ℕ ↦ 1 - terminationCDF n 2 i) := by
  classical
  -- In `n × 2`, `vonNeumannBlocksLR n 2 E ↔ ∃ r : Fin n, (r, 0) ∈ E ∧ (r, 1) ∈ E`
  have hblk2 : ∀ E : Finset (Fin n × Fin 2),
      vonNeumannBlocksLR n 2 E ↔ ∃ r : Fin n, (r, 0) ∈ E ∧ (r, 1) ∈ E := by
    intro E; constructor
    · rintro ⟨u, v, hu, hv, ⟨w⟩⟩
      have : ∀ {a b : {z // z ∈ E}} (q : ((vonNeumannGridGraph n 2).induce _).Walk a b),
          (a.1.2 : ℕ) = 0 → (b.1.2 : ℕ) = 1 → ∃ r : Fin n, (r, 0) ∈ E ∧ (r, 1) ∈ E := by
        intro a b q; induction q with
        | nil => intro h1 h2; omega
        | @cons s t _ hst _ ih =>
          intro h1 h2
          by_cases ht0 : (t.1.2 : ℕ) = 0
          · exact ih ht0 h2
          · change |(s.1.1 : ℤ) - (t.1.1 : ℤ)| + |(s.1.2 : ℤ) - (t.1.2 : ℤ)| = 1 at hst
            have ht2 : (t.1.2 : ℕ) = 1 := by have := t.1.2.2; omega
            have hsr : (s.1.1 : ℕ) = (t.1.1 : ℕ) := by
              rw [h1, ht2] at hst; norm_num at hst; omega
            have hse : s.1 = (s.1.1, 0) := Prod.ext rfl (Fin.ext h1)
            have hte : t.1 = (s.1.1, 1) := Prod.ext (Fin.ext hsr.symm) (Fin.ext ht2)
            exact ⟨s.1.1, hse ▸ s.2, hte ▸ t.2⟩
      exact this w hu hv
    · rintro ⟨r, h0, h1⟩
      have hadj : ((vonNeumannGridGraph n 2).induce (E : Set _)).Adj ⟨(r, 0), h0⟩ ⟨(r, 1), h1⟩ := by
        change |(r : ℤ) - (r : ℤ)| + |(0 : ℤ) - 1| = 1; norm_num
      exact ⟨⟨(r, 0), h0⟩, ⟨(r, 1), h1⟩, rfl, rfl, hadj.reachable⟩
  have hformula : ∀ k ≤ 2 * n, terminalStateCount n 2 k =
    2 ^ (2 * n - k) * n.choose (2 * n - k) := by
    intro k hk
    set d := 2 * n - k
    -- Biject percolating `k`-subsets with NON-blocking `d`-subsets `E` (`∀ r, ¬((r,0) ∈ E ∧ (r,1) ∈
    -- E)`)
    have hbij1 : terminalStateCount n 2 k =
        ((statesOfCard n 2 d).filter fun E ↦ ∀ r : Fin n, ¬ ((r, 0) ∈ E ∧ (r, 1) ∈ E)).card := by
      refine card_bij (fun S _ ↦ univ \ S) (fun S hS ↦ ?_)
        (fun S₁ _ S₂ _ h ↦ by
          ext x
          have hx := Finset.ext_iff.mp h x
          simp only [Finset.mem_sdiff, mem_univ, true_and, not_iff_not] at hx
          exact hx)
        fun E hE ↦ ⟨univ \ E, ?_, by ext x; simp⟩
      · rcases mem_filter.mp hS with ⟨hSc, hp⟩
        have hnb := (percolates_iff_not_vonNeumannBlocksLR hn (by omega) S).mp hp
        rw [hblk2, not_exists] at hnb
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, hnb⟩
        rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, (mem_filter.mp hSc).2]; omega
      · rcases mem_filter.mp hE with ⟨hEc, hnb⟩
        have hrev : univ \ (univ \ E) = E := by ext x; simp
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
          (percolates_iff_not_vonNeumannBlocksLR hn (by omega) _).mpr (by
            rw [hrev, hblk2]; rintro ⟨r, hr⟩; exact hnb r hr)⟩
        rw [card_sdiff_of_subset (subset_univ E), card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, (mem_filter.mp hEc).2]; omega
    rw [hbij1]
    -- Fiber over `R = E.image Prod.fst ∈ univ.powersetCard d`: each fiber has `2^d` elements!
    let target := (statesOfCard n 2 d).filter fun E ↦ ∀ r : Fin n, ¬ ((r, 0) ∈ E ∧ (r, 1) ∈ E)
    have hmap : ∀ E ∈ target, E.image Prod.fst ∈ (univ : Finset (Fin n)).powersetCard d := by
      intro E hE
      rcases mem_filter.mp hE with ⟨hEc, hnb⟩
      refine mem_powersetCard.mpr ⟨subset_univ _, ?_⟩
      rw [card_image_of_injOn fun p hp q hq hfst ↦ by
        refine Prod.ext hfst ?_
        have hpc := p.2; have hqc := q.2
        rcases p with ⟨pr, pc⟩; rcases q with ⟨qr, qc⟩
        dsimp at hfst; subst hfst
        fin_cases pc <;> fin_cases qc
        · rfl
        · exact absurd ⟨hp, hq⟩ (hnb pr)
        · exact absurd ⟨hq, hp⟩ (hnb pr)
        · rfl, (mem_filter.mp hEc).2]
    have hfib_card : ∀ R ∈ (univ : Finset (Fin n)).powersetCard d,
        (target.filter fun E ↦ E.image Prod.fst = R).card = 2 ^ d := by
      intro R hR
      have hRd : R.card = d := (mem_powersetCard.mp hR).2
      refine (card_bij (fun (g : R → Fin 2) _ ↦ R.attach.image fun r ↦ (r.1, g r))
        (fun g _ ↦ ?_) (fun g₁ _ g₂ _ h ↦ ?_) fun E hE ↦ ?_).symm.trans
        (by rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hRd])
      · have hinj : Function.Injective (fun r : {x // x ∈ R} ↦ (r.1, g r)) :=
          fun a b heq ↦ Subtype.ext (Prod.mk.inj heq).1
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,
          by rw [card_image_of_injective _ hinj, card_attach, hRd]⟩, fun r ⟨h0, h1⟩ ↦ ?_⟩, ?_⟩
        · rcases mem_image.mp h0 with ⟨a, _, ha⟩
          rcases mem_image.mp h1 with ⟨b, _, hb⟩
          have hab : a = b := Subtype.ext ((Prod.mk.inj ha).1.trans (Prod.mk.inj hb).1.symm)
          subst hab
          have : (0 : Fin 2) = 1 := (Prod.mk.inj ha).2.symm.trans (Prod.mk.inj hb).2
          simp at this
        · ext r; simp only [mem_image, mem_attach, true_and, Subtype.exists]
          exact ⟨fun ⟨p, ⟨a, ha, hpa⟩, hpr⟩ ↦ by rw [← hpr, ← (Prod.mk.inj hpa).1]; exact ha,
            fun hr ↦ ⟨(r, g ⟨r, hr⟩), ⟨r, hr, rfl⟩, rfl⟩⟩
      · funext r
        have : (r.1, g₁ r) ∈ R.attach.image (fun a ↦ (a.1, g₂ a)) :=
          h ▸ mem_image_of_mem _ (mem_attach R r)
        rcases mem_image.mp this with ⟨a, _, ha⟩
        have har : a = r := Subtype.ext (Prod.mk.inj ha).1
        subst har; exact (Prod.mk.inj ha).2.symm
      · rcases mem_filter.mp hE with ⟨hEt, himg⟩
        have hnb := (mem_filter.mp hEt).2
        let g : R → Fin 2 := fun r ↦ if (r.1, 0) ∈ E then 0 else 1
        refine ⟨g, mem_univ _, ?_⟩
        ext p; simp only [mem_image, mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨r, hr, rfl⟩
          simp only [g]; split_ifs with h0
          · exact h0
          · have : r ∈ E.image Prod.fst := himg ▸ hr
            rcases mem_image.mp this with ⟨⟨r', c⟩, hrc, heq⟩
            dsimp at heq; subst heq
            fin_cases c
            · exact absurd hrc h0
            · exact hrc
        · intro hp
          have hr : p.1 ∈ R := himg ▸ mem_image_of_mem Prod.fst hp
          refine ⟨p.1, hr, Prod.ext rfl ?_⟩
          rcases p with ⟨r, c⟩; simp only [g]
          by_cases hc0 : c = 0
          · subst hc0; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
          · have hc1 : c = 1 := by
              fin_cases c
              · exact absurd rfl hc0
              · rfl
            subst hc1
            have h0 : (r, 0) ∉ E := fun h ↦ hnb r ⟨h, hp⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    have hsum := card_eq_sum_card_image (fun E ↦ E.image Prod.fst) target
    rw [sum_subset (fun R hR ↦ by rcases mem_image.mp hR with ⟨E, hE, rfl⟩; exact hmap E hE)
      fun R _ hnot ↦ card_eq_zero.mpr (filter_eq_empty_iff.mpr fun E hE heq ↦
        hnot (heq ▸ mem_image_of_mem _ hE)),
      sum_congr rfl hfib_card, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
      smul_eq_mul, mul_comm] at hsum
    exact hsum
  have hgould : ∀ k ≤ 2 * n, (terminalStateCount n 2 k : ℝ) =
      ((gouldSeq (2 * n - k) : ℝ) / (gouldDenom (2 * n - k) : ℝ)) *
        ∑ i ∈ range (2 * n - k + 1), (n : ℝ) ^ i * (stirlingFirstSigned (2 * n - k) i : ℝ) := by
    intro k hk
    rw [hformula k hk]
    simpa [gouldSeq_eq_gould, gouldDenom_eq_oddFactorialDenom, stirlingFirstSigned_eq_signed] using
      (PaperLib.Nat.gould_div_oddFactorialDenom_mul_stirling_sum n (2 * n - k)).symm
  have hgamma : ∀ k, n ≤ k → k ≤ 2 * n → (terminalStateCount n 2 k : ℝ) =
      (2 : ℝ) ^ (2 * n - k) * Real.Gamma ((n : ℝ) + 1) /
        (Real.Gamma ((k : ℝ) - (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) - (k : ℝ) + 1)) := by
    intro k hnk hk2
    rw [hformula k hk2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hdn : 2 * n - k ≤ n := by omega
    have hsub1 : (k : ℝ) - (n : ℝ) = ((n - (2 * n - k) : ℕ) : ℝ) := by
      rw [Nat.cast_sub hdn, Nat.cast_sub hk2]; push_cast; ring
    have hsub2 : 2 * (n : ℝ) - (k : ℝ) = ((2 * n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk2]; push_cast; rfl
    rw [hsub1, hsub2, Real.Gamma_nat_eq_factorial, Real.Gamma_nat_eq_factorial,
      Real.Gamma_nat_eq_factorial]
    have hch := _root_.Nat.choose_mul_factorial_mul_factorial hdn
    have hch_r := congrArg (Nat.cast (R := ℝ)) hch
    simp only [Nat.cast_mul] at hch_r
    have hf1 : ((2 * n - k).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((n - (2 * n - k)).factorial : ℝ) ≠ 0 := by positivity
    rw [mul_div_assoc]; congr 1
    exact (eq_div_iff (mul_ne_zero hf2 hf1)).mpr (by linarith)
  have hpoly : ∀ d : ℕ, d ≤ 2 * n → (terminalStateCount n 2 (2 * n - d) : ℝ) =
      (2 : ℝ) ^ d * (n.descFactorial d : ℝ) / (d.factorial : ℝ) := by
    intro d hd
    have hsub : 2 * n - (2 * n - d) = d := by omega
    rw [hformula (2 * n - d) (_root_.Nat.sub_le _ _), hsub, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, mul_div_assoc]
    congr 1
    have hdesc := _root_.Nat.descFactorial_eq_factorial_mul_choose n d
    have hr := congrArg (Nat.cast (R := ℝ)) hdesc
    have hf : (d.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_mul] at hr; exact (eq_div_iff hf).mpr (by linarith)
  have hdesc_cast : ∀ (m r : ℕ), (m.descFactorial (r + 1) : ℝ) =
      (m.descFactorial r : ℝ) * ((m : ℝ) - (r : ℝ)) := by
    intro m r
    by_cases hmr : r ≤ m
    · rw [_root_.Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hmr, mul_comm]
    · rw [_root_.Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),
        _root_.Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
      simp
  have hevals :
      let x : ℝ := (n : ℝ)
      (terminalStateCount n 2 (2 * n) : ℝ) = 1 ∧
      (terminalStateCount n 2 (2 * n - 1) : ℝ) = 2 * x ∧
      (terminalStateCount n 2 (2 * n - 2) : ℝ) = 2 * (x ^ 2 - x) ∧
      (2 ≤ n → (terminalStateCount n 2 (2 * n - 3) : ℝ) = (4 / 3) * (x ^ 3 - 3 * x ^ 2 + 2 * x)) ∧
      (2 ≤ n → (terminalStateCount n 2 (2 * n - 4) : ℝ) =
        (2 / 3) * (x ^ 4 - 6 * x ^ 3 + 11 * x ^ 2 - 6 * x)) ∧
      (3 ≤ n → (terminalStateCount n 2 (2 * n - 5) : ℝ) =
        (4 / 15) * (x ^ 5 - 10 * x ^ 4 + 35 * x ^ 3 - 50 * x ^ 2 + 24 * x)) ∧
      (3 ≤ n → (terminalStateCount n 2 (2 * n - 6) : ℝ) =
        (4 / 45) * (x ^ 6 - 15 * x ^ 5 + 85 * x ^ 4 - 225 * x ^ 3 + 274 * x ^ 2 - 120 * x)) ∧
      (4 ≤ n → (terminalStateCount n 2 (2 * n - 7) : ℝ) =
        (8 / 315) * (x ^ 7 - 21 * x ^ 6 + 175 * x ^ 5 - 735 * x ^ 4 + 1624 * x ^ 3 -
          1764 * x ^ 2 + 720 * x)) ∧
      (4 ≤ n → (terminalStateCount n 2 (2 * n - 8) : ℝ) =
        (2 / 315) * (x ^ 8 - 28 * x ^ 7 + 322 * x ^ 6 - 1960 * x ^ 5 + 6769 * x ^ 4 -
          13132 * x ^ 3 + 13068 * x ^ 2 - 5040 * x)) := by
    refine ⟨?_, ?_, ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using hpoly 0 (by omega)
    · rw [hpoly 1 (by omega), hdesc_cast]; norm_num
    · rw [hpoly 2 (by omega)]; simp only [hdesc_cast, Nat.descFactorial_zero]; norm_num; ring
    · rw [hpoly 3 (by omega)]; simp only [hdesc_cast, Nat.descFactorial_zero,
        show (3 : ℕ).factorial = 6 from rfl]; norm_num; ring
    · rw [hpoly 4 (by omega)]; simp only [hdesc_cast, Nat.descFactorial_zero,
        show (4 : ℕ).factorial = 24 from rfl]; norm_num; ring
    · rw [hpoly 5 (by omega)]; simp only [hdesc_cast, Nat.descFactorial_zero,
        show (5 : ℕ).factorial = 120 from rfl]; norm_num; ring
    · rw [hpoly 6 (by omega)]; simp only [hdesc_cast, Nat.descFactorial_zero,
        show (6 : ℕ).factorial = 720 from rfl]; norm_num; ring
    · rw [hpoly 7 (by omega)]; simp only [hdesc_cast, Nat.descFactorial_zero,
        show (7 : ℕ).factorial = 5040 from rfl]; norm_num; ring
    · rw [hpoly 8 (by omega)]; simp only [hdesc_cast, Nat.descFactorial_zero,
        show (8 : ℕ).factorial = 40320 from rfl]; norm_num; ring
  have hsumm : Summable (fun i : ℕ ↦ 1 - terminationCDF n 2 i) := by
    have hcdf_le : ∀ i : ℕ, terminationCDF n 2 i ≤ 1 := fun i ↦ by
      calc terminationCDF n 2 i
          ≤ ∑ j ∈ range (i + 1), distinctOccupancyProb (n * 2) i j :=
            sum_le_sum fun j _ ↦ by
              have htle : terminalStateCount n 2 j ≤ (n * 2).choose j :=
                (card_filter_le (statesOfCard n 2 j) _).trans_eq (card_statesOfCard n 2 j)
              exact mul_le_of_le_one_left
                (UniformOccupancy.uniformDistinctProb_nonneg _ i j)
                (div_le_one_of_le₀ (by exact_mod_cast htle) (by positivity))
        _ = 1 := UniformOccupancy.sum_uniformDistinctProb (by omega) i
    have hcdf_nn : ∀ i : ℕ, 0 ≤ terminationCDF n 2 i := fun i ↦
      sum_nonneg fun j _ ↦ mul_nonneg (by positivity)
        (UniformOccupancy.uniformDistinctProb_nonneg _ i j)
    refine (UniformOccupancy.hasSum_couponCollector_tail
      (show 0 < n * 2 by omega)).summable.of_nonneg_of_le
      (fun i ↦ sub_nonneg.mpr (hcdf_le i)) fun i ↦ ?_
    refine sub_le_sub_left ?_ 1
    rw [← UniformOccupancy.uniformDistinctProb_self]
    by_cases hi : n * 2 ≤ i
    · have hsingle := single_le_sum (s := range (i + 1))
        (f := fun j ↦ (terminalStateCount n 2 j : ℝ) / ((n * 2).choose j : ℝ) *
          distinctOccupancyProb (n * 2) i j)
        (fun j _ ↦ mul_nonneg (by positivity)
          (UniformOccupancy.uniformDistinctProb_nonneg _ i j))
        (mem_range.mpr (by omega : n * 2 < i + 1))
      have hp2n : terminalStateCount n 2 (n * 2) = 1 := by
        simpa [mul_comm] using hformula (2 * n) le_rfl
      simpa [terminationCDF_eq_sum, distinctOccupancyProb_eq_uniform, hp2n,
        _root_.Nat.choose_self] using hsingle
    · rw [UniformOccupancy.uniformDistinctProb_eq_zero_of_iter_lt (by omega)]
      exact hcdf_nn i
  exact ⟨hformula, hgould, hgamma, hevals, hsumm⟩


end Papers.arxiv_2410_11874
