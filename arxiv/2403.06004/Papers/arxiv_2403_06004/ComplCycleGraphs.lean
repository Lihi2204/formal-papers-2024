module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariestha Widyastuty Bustan, ANM Salman,
   Pritta Etriana Putri, "Determining the Locating Rainbow Connection Number of
   Vertex-Transitive Graphs", arXiv:2403.06004 (v1), https://arxiv.org/abs/2403.06004. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06004.ComplCycleBasic
public import Papers.arxiv_2403_06004.ComplCycleLower

import Mathlib.Data.Fin.VecNotation

/-!
# Locating Rainbow Connection Number of Complement Cycle Graphs

Formalizes Section 2.2.2 (`advance.tex:310-391`) of Bustan, Salman, and Putri
(`arXiv:2403.06004v1`), covering:

1. Exact value of `(complCycleGraph n).locatingRainbowConnectionNumber` for all `n ≥ 5`
   (`complCycleGraph_locatingRainbowConnectionNumber`).
2. Standing-hypothesis non-vacuity (`teo5_standing_hypotheses_nonempty`) and literal
   standard-Lean-axioms disproofs of Theorem `teo5` (both on `K_{3,3}` and on
   `complCycleGraph 14`, plus the negated universal statements `teo5_not_forall_general` and
   `teo5_not_forall_complCycleGraph`).
3. Agreement for `5 ≤ n ≤ 13` (`teo5_agrees_le_thirteen`) and verification of Figures `R56`,
   `R456`, and `R7-22`.
-/

public section

namespace Papers.arxiv_2403_06004

open SimpleGraph

/-! ### 1. Exact `rvcl(complCycleGraph n)` for All `n ≥ 5` -/

section ComplCycleExact

/-- Sharp locating rainbow `((n + 6) / 3)`-coloring of `complCycleGraph n` for `n ≥ 7`, pairing
singleton colors `2 + j` at `3 * j + 1` (`0 ≤ j < n / 3`) with alternating colors `0` and `1`. -/
def complCycleUpperColoring (n : ℕ) (i : Fin n) : Fin ((n + 6) / 3) :=
  if h : i.val < 3 * (n / 3) then
    if i.val % 3 = 0 then ⟨0, by omega⟩
    else if i.val % 3 = 1 then
      ⟨2 + i.val / 3, by have := Nat.add_mul_div_right n 2 (by decide : 0 < 3); omega⟩
    else ⟨1, by omega⟩
  else if i.val = 3 * (n / 3) then ⟨0, by omega⟩
  else ⟨1, by omega⟩

/-- Definitional expansion of `complCycleUpperColoring`. -/
theorem complCycleUpperColoring_def (n : ℕ) :
    complCycleUpperColoring n = fun i : Fin n ↦
      if h : i.val < 3 * (n / 3) then
        if i.val % 3 = 0 then ⟨0, by omega⟩
        else if i.val % 3 = 1 then
          ⟨2 + i.val / 3, by have := Nat.add_mul_div_right n 2 (by decide : 0 < 3); omega⟩
        else ⟨1, by omega⟩
      else if i.val = 3 * (n / 3) then ⟨0, by omega⟩
      else ⟨1, by omega⟩ := by
  unfold complCycleUpperColoring
  rfl

/-- Pointwise evaluation of `complCycleUpperColoring`. -/
@[simp]
theorem complCycleUpperColoring_apply (n : ℕ) (i : Fin n) :
    complCycleUpperColoring n i =
      if h : i.val < 3 * (n / 3) then
        if i.val % 3 = 0 then ⟨0, by omega⟩
        else if i.val % 3 = 1 then
          ⟨2 + i.val / 3, by have := Nat.add_mul_div_right n 2 (by decide : 0 < 3); omega⟩
        else ⟨1, by omega⟩
      else if i.val = 3 * (n / 3) then ⟨0, by omega⟩
      else ⟨1, by omega⟩ := by
  rw [complCycleUpperColoring_def]

private lemma complCycleUpperColoring_val (n : ℕ) (i : Fin n) :
    (complCycleUpperColoring n i).val =
      if i.val < 3 * (n / 3) then
        if i.val % 3 = 0 then 0
        else if i.val % 3 = 1 then 2 + i.val / 3
        else 1
      else if i.val = 3 * (n / 3) then 0
      else 1 := by
  rw [complCycleUpperColoring_apply]
  split_ifs <;> rfl

/-- For every `n ≥ 7`, `complCycleUpperColoring n` is a locating rainbow `((n + 6) / 3)`-coloring
of `complCycleGraph n`. -/
theorem complCycleUpperColoring_isLocatingRainbowColoring {n : ℕ} (hn : 7 ≤ n) :
    (complCycleGraph n).IsLocatingRainbowColoring (complCycleUpperColoring n) := by
  have : NeZero n := ⟨by omega⟩
  have hed : (complCycleGraph n).ediam ≤ 2 := (complCycleGraph_ediam_eq_two (by omega)).le
  refine isLocatingRainbowColoring_iff.mpr
    ⟨SimpleGraph.isRainbowVertexColoring_of_ediam_le_two hed _, fun u v hcode ↦ ?_⟩
  by_contra hne
  have hpair : ∀ {x y : Fin n}, x.val < y.val →
      (complCycleGraph n).colorCode (complCycleUpperColoring n) x =
        (complCycleGraph n).colorCode (complCycleUpperColoring n) y → False := by
    intro x y hxy hcd
    have hc_eq : complCycleUpperColoring n x = complCycleUpperColoring n y := by
      have h0 : (complCycleGraph n).colorCode (complCycleUpperColoring n) y
          (complCycleUpperColoring n x) = 0 := by
        rw [← congrFun hcd (complCycleUpperColoring n x), colorCode_apply, colorClassEDist_self]
      exact (colorClassEDist_eq_zero_iff.mp h0).symm
    have hcv := congrArg Fin.val hc_eq
    have hxlt := x.isLt
    have hylt := y.isLt
    have hdiv_eq : (n + 6) / 3 = n / 3 + 2 := Nat.add_mul_div_right n 2 (by decide : 0 < 3)
    have hsing : ∀ (j : ℕ) (hj : j < n / 3),
        let s : Fin ((n + 6) / 3) := ⟨2 + j, by omega⟩
        let w₀ : Fin n := ⟨3 * j + 1, by omega⟩
        s ∈ Set.range (complCycleUpperColoring n) ∧
          ∀ w : Fin n, complCycleUpperColoring n w = s ↔ w = w₀ := by
      intro j hj s w₀
      have hw₀ : complCycleUpperColoring n w₀ = s := by
        rw [Fin.ext_iff, complCycleUpperColoring_val]
        dsimp only [s, w₀]
        have h1 : 3 * j + 1 < 3 * (n / 3) := by omega
        have h2 : (3 * j + 1) % 3 = 1 := by omega
        have h3 : (3 * j + 1) / 3 = j := by omega
        simp [h1, h2, h3]
      refine ⟨⟨w₀, hw₀⟩, fun w ↦ ⟨fun hw ↦ ?_, fun hw ↦ hw ▸ hw₀⟩⟩
      have hwv := congrArg Fin.val hw
      rw [complCycleUpperColoring_val] at hwv
      dsimp only [s] at hwv
      apply Fin.ext
      dsimp only [w₀]
      split_ifs at hwv <;> omega
    have hnot_zero_one : (complCycleUpperColoring n x).val = 0 ∨
        (complCycleUpperColoring n x).val = 1 := by
      by_contra hx2
      have h2 : 2 ≤ (complCycleUpperColoring n x).val := by omega
      have hxv := complCycleUpperColoring_val n x
      have hyv := complCycleUpperColoring_val n y
      have hx_mod : x.val < 3 * (n / 3) ∧ x.val % 3 = 1 ∧
          (complCycleUpperColoring n x).val = 2 + x.val / 3 := by
        split_ifs at hxv <;> omega
      have hy_mod : y.val < 3 * (n / 3) ∧ y.val % 3 = 1 ∧
          (complCycleUpperColoring n y).val = 2 + y.val / 3 := by
        split_ifs at hyv <;> omega
      omega
    rcases hnot_zero_one with hx0 | hx1
    · have hxm : x.val % 3 = 0 := by
        rw [complCycleUpperColoring_val] at hx0
        split_ifs at hx0 <;> omega
      have hym : y.val % 3 = 0 := by
        have hy0 : (complCycleUpperColoring n y).val = 0 := hcv.symm.trans hx0
        rw [complCycleUpperColoring_val] at hy0
        split_ifs at hy0 <;> omega
      have hx3 : x.val + 3 ≤ y.val := by omega
      have hxj : x.val < 3 * (n / 3) := by omega
      let j := x.val / 3
      have hj : j < n / 3 := by omega
      obtain ⟨hs_range, huniq⟩ := hsing j hj
      let s : Fin ((n + 6) / 3) := ⟨2 + j, by omega⟩
      let w₀ : Fin n := ⟨3 * j + 1, by omega⟩
      have hw₀_eq : w₀ = x + 1 := Fin.ext (by
        have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by omega)]
        dsimp [w₀, j]
        omega)
      have hx_ne : complCycleUpperColoring n x ≠ s := by
        intro h
        have hv := congrArg Fin.val h
        rw [hx0] at hv
        dsimp [s] at hv
        omega
      have hx2 : (complCycleGraph n).colorCode (complCycleUpperColoring n) x s = 2 :=
        (complCycleGraph_colorCode_eq_two_iff (by omega) x hs_range).mpr
          ⟨hx_ne, fun w hw ↦ Or.inr (((huniq w).mp hw).trans hw₀_eq)⟩
      have hy2 : (complCycleGraph n).colorCode (complCycleUpperColoring n) y s = 2 := by
        rw [← congrFun hcd s, hx2]
      have hy_sub := (complCycleGraph_colorCode_eq_two_iff (by omega) y hs_range).mp hy2 |>.2 w₀
        ((huniq w₀).mpr rfl)
      have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      rcases hy_sub with hsub | hadd
      · have hv := congrArg Fin.val hsub
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by rw [h1val]; omega)), h1val] at hv
        dsimp [w₀, j] at hv
        omega
      · have hv := congrArg Fin.val hadd
        rw [Fin.val_add, h1val] at hv
        rcases lt_or_ge (y.val + 1) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv
          dsimp [w₀, j] at hv
          omega
        · have hy_last : y.val + 1 = n := by omega
          rw [hy_last, Nat.mod_self] at hv
          dsimp [w₀] at hv
          omega
    · have hxm : x.val < 3 * (n / 3) ∧ x.val % 3 = 2 := by
        rw [complCycleUpperColoring_val] at hx1
        split_ifs at hx1 <;> omega
      have hy1 : (complCycleUpperColoring n y).val = 1 := hcv.symm.trans hx1
      have hym : (y.val < 3 * (n / 3) ∧ y.val % 3 = 2) ∨ 3 * (n / 3) < y.val := by
        rw [complCycleUpperColoring_val] at hy1
        split_ifs at hy1 <;> omega
      have hy2 : x.val + 2 ≤ y.val := by omega
      let j := x.val / 3
      have hj : j < n / 3 := by omega
      obtain ⟨hs_range, huniq⟩ := hsing j hj
      let s : Fin ((n + 6) / 3) := ⟨2 + j, by omega⟩
      let w₀ : Fin n := ⟨3 * j + 1, by omega⟩
      have h1val : (1 : Fin n).val = 1 := by rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
      have hw₀_eq : w₀ = x - 1 := Fin.ext (by
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by rw [h1val]; omega)), h1val]
        dsimp [w₀, j]
        omega)
      have hx_ne : complCycleUpperColoring n x ≠ s := by
        intro h
        have hv := congrArg Fin.val h
        rw [hx1] at hv
        dsimp [s] at hv
        omega
      have hx2 : (complCycleGraph n).colorCode (complCycleUpperColoring n) x s = 2 :=
        (complCycleGraph_colorCode_eq_two_iff (by omega) x hs_range).mpr
          ⟨hx_ne, fun w hw ↦ Or.inl (((huniq w).mp hw).trans hw₀_eq)⟩
      have hy2' : (complCycleGraph n).colorCode (complCycleUpperColoring n) y s = 2 := by
        rw [← congrFun hcd s, hx2]
      have hy_sub := (complCycleGraph_colorCode_eq_two_iff (by omega) y hs_range).mp hy2' |>.2 w₀
        ((huniq w₀).mpr rfl)
      rcases hy_sub with hsub | hadd
      · have hv := congrArg Fin.val hsub
        rw [Fin.sub_val_of_le (Fin.le_def.mpr (by rw [h1val]; omega)), h1val] at hv
        dsimp [w₀, j] at hv
        omega
      · have hv := congrArg Fin.val hadd
        rw [Fin.val_add, h1val] at hv
        rcases lt_or_ge (y.val + 1) n with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at hv
          dsimp [w₀, j] at hv
          omega
        · have hy_last : y.val + 1 = n := by omega
          rw [hy_last, Nat.mod_self] at hv
          dsimp [w₀] at hv
          omega
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · exact hpair hlt hcode
  · exact hpair hgt hcode.symm

/-- **Exact locating rainbow connection number of `complCycleGraph n` (`R_{(n, 3)} = (C_n)ᶜ`)**
for every `n ≥ 5`: `3` when `n = 6`, and `(n + 6) / 3` for all `n = 5` or `n ≥ 7`. -/
theorem complCycleGraph_locatingRainbowConnectionNumber {n : ℕ} (hn : 5 ≤ n) :
    (complCycleGraph n).locatingRainbowConnectionNumber =
      if n = 6 then 3 else ↑((n + 6) / 3) := by
  by_cases hn6 : n = 6
  · subst hn6
    simp only [↓reduceIte]
    have hconn : (complCycleGraph 6).Connected := complCycleGraph_connected (by omega)
    have hnot_acyc : ¬ (complCycleGraph 6).IsAcyclic := by
      intro hacyc
      have h02 : (complCycleGraph 6).Adj 0 2 := by decide
      have h24 : (complCycleGraph 6).Adj 2 4 := by decide
      have h40 : (complCycleGraph 6).Adj 4 0 := by decide
      let p : (complCycleGraph 6).Walk 0 0 := Walk.cons h02 (Walk.cons h24 h40.toWalk)
      have hp : p.IsCycle :=
        ⟨⟨⟨by simp only [p, Walk.edges_cons, Walk.edges_nil]; decide⟩, by simp [p]⟩,
          by simp only [p, Walk.support_cons, Walk.support_nil, List.tail_cons]; decide⟩
      exact hacyc p hp
    have h3 : (3 : ℕ∞) ≤ (complCycleGraph 6).locatingRainbowConnectionNumber :=
      lemamemuatliangkaran hconn hnot_acyc
    exact le_antisymm
      (figR56_6Coloring_isLocatingRainbowColoring
        |>.isKLocatingRainbowColored.locatingRainbowConnectionNumber_le)
      h3
  · simp only [hn6, ↓reduceIte]
    by_cases hn5 : n = 5
    · subst hn5
      have hconn : (complCycleGraph 5).Connected := complCycleGraph_connected (by omega)
      have hnot_acyc : ¬ (complCycleGraph 5).IsAcyclic := by
        intro hacyc
        have h02 : (complCycleGraph 5).Adj 0 2 := by decide
        have h24 : (complCycleGraph 5).Adj 2 4 := by decide
        have h41 : (complCycleGraph 5).Adj 4 1 := by decide
        have h13 : (complCycleGraph 5).Adj 1 3 := by decide
        have h30 : (complCycleGraph 5).Adj 3 0 := by decide
        let p : (complCycleGraph 5).Walk 0 0 :=
          Walk.cons h02 (Walk.cons h24 (Walk.cons h41 (Walk.cons h13 h30.toWalk)))
        have hp : p.IsCycle :=
          ⟨⟨⟨by simp only [p, Walk.edges_cons, Walk.edges_nil]; decide⟩, by simp [p]⟩,
            by simp only [p, Walk.support_cons, Walk.support_nil, List.tail_cons]; decide⟩
        exact hacyc p hp
      have h3 : (3 : ℕ∞) ≤ (complCycleGraph 5).locatingRainbowConnectionNumber :=
        lemamemuatliangkaran hconn hnot_acyc
      exact le_antisymm
        (figR56_5Coloring_isLocatingRainbowColoring
          |>.isKLocatingRainbowColored.locatingRainbowConnectionNumber_le)
        h3
    · have hn7 : 7 ≤ n := by omega
      have hlo : (((n + 6) / 3 : ℕ) : ℕ∞) ≤
          (complCycleGraph n).locatingRainbowConnectionNumber := by
        rw [le_locatingRainbowConnectionNumber_iff]
        intro r hr
        exact le_of_isKLocatingRainbowColored_complCycleGraph hn7 hr
      have hup : (complCycleGraph n).locatingRainbowConnectionNumber ≤ ↑((n + 6) / 3) :=
        (isKLocatingRainbowColored_iff.mpr
          ⟨complCycleUpperColoring n,
            complCycleUpperColoring_isLocatingRainbowColoring hn7⟩
          ).locatingRainbowConnectionNumber_le
      exact le_antisymm hup hlo

end ComplCycleExact

/-! ### 2. `teo5Formula`, Non-Vacuity, Disproofs of Theorem `teo5`, and Figures -/

section TeoFiveDisproof

/-- The formula asserted by Theorem `teo5` (`advance.tex:324-336`, `\label{teo5}`) for
`rvcl(R_{(n, 3)})`, where `⌈n / 2⌉ = (n + 1) / 2` and `⌈n / 10⌉ = (n + 9) / 10` for `n : ℕ`. -/
def teo5Formula (n : ℕ) : ℕ :=
  (n + 1) / 2 - (n + 9) / 10 + if n % 10 = 2 ∨ n % 10 = 4 then 2 else 1

/-- Definitional expansion of `teo5Formula`. -/
theorem teo5Formula_def :
    teo5Formula = fun n : ℕ ↦
      (n + 1) / 2 - (n + 9) / 10 + if n % 10 = 2 ∨ n % 10 = 4 then 2 else 1 := by
  unfold teo5Formula
  rfl

/-- Pointwise evaluation of `teo5Formula`. -/
@[simp]
theorem teo5Formula_apply (n : ℕ) :
    teo5Formula n =
      (n + 1) / 2 - (n + 9) / 10 + if n % 10 = 2 ∨ n % 10 = 4 then 2 else 1 := by
  rw [teo5Formula_def]

/-- Standing-hypothesis non-vacuity witness for Theorem `teo5` (`advance.tex:324-336`):
`complCycleGraph 14` is a connected, vertex-transitive, diameter-`2`, `(14 - 3)`-regular graph of
order `14 ≥ 5`. -/
theorem teo5_standing_hypotheses_nonempty :
    Fintype.card (Fin 14) = 14 ∧ 5 ≤ 14 ∧ (complCycleGraph 14).IsRegularOfDegree (14 - 3) ∧
      (complCycleGraph 14).IsVertexTransitive ∧ (complCycleGraph 14).Connected ∧
      (complCycleGraph 14).diam = 2 :=
  ⟨Fintype.card_fin 14, by decide, complCycleGraph_isRegularOfDegree (by decide),
    complCycleGraph_isVertexTransitive 14, complCycleGraph_connected (by decide),
    complCycleGraph_diam_eq_two (by decide)⟩

/-- Scoped decidable adjacency instance for `completeBipartiteGraph`. -/
scoped instance instDecidableRelCompleteBipartiteAdj (α β : Type*) :
    DecidableRel (completeBipartiteGraph α β).Adj := fun v w ↦
  inferInstanceAs (Decidable (v.isLeft = true ∧ w.isRight = true ∨
    v.isRight = true ∧ w.isLeft = true))

/-- **Literal disproof of Theorem `teo5` on general `(n - 3)`-regular graphs**
(`advance.tex:324-336, 391`): the complete bipartite graph `K_{3,3}` has order `6 ≥ 5`, is
`(6 - 3)`-regular, vertex-transitive, connected, and of diameter `2`, and is not isomorphic to
`complCycleGraph 6`, yet `3 = teo5Formula 6 < rvcl(K_{3,3})`. -/
theorem teo5_disproof_general_regular :
    Fintype.card (Fin 3 ⊕ Fin 3) = 6 ∧ 5 ≤ 6 ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree (6 - 3) ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).IsVertexTransitive ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).diam = 2 ∧
      3 = teo5Formula 6 ∧
      ↑(teo5Formula 6) < (completeBipartiteGraph (Fin 3) (Fin 3)).locatingRainbowConnectionNumber ∧
      (completeBipartiteGraph (Fin 3) (Fin 3)).locatingRainbowConnectionNumber ≠
        ↑(teo5Formula 6) ∧
      IsEmpty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g complCycleGraph 6) := by
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  have hreg : K.IsRegularOfDegree (6 - 3) := by
    intro v
    rcases v with i | i <;> fin_cases i <;> decide
  let hmap_same : (Fin 3 ≃ Fin 3) → (Fin 3 ≃ Fin 3) → (K ≃g K) := fun f g ↦
    { toEquiv := Equiv.sumCongr f g
      map_rel_iff' := by
        rintro (a | a) (b | b) <;>
          simp only [K, completeBipartiteGraph_adj, Equiv.sumCongr_apply, Sum.map_inl,
            Sum.map_inr, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
            Bool.false_eq_true, and_false, false_and, or_self, and_self, or_false, false_or] }
  let hswap : K ≃g K :=
    { toEquiv := Equiv.sumComm (Fin 3) (Fin 3)
      map_rel_iff' := by
        rintro (a | a) (b | b) <;>
          simp only [K, completeBipartiteGraph_adj, Equiv.sumComm_apply, Sum.swap_inl,
            Sum.swap_inr, Sum.isLeft_inl, Sum.isLeft_inr, Sum.isRight_inl, Sum.isRight_inr,
            Bool.false_eq_true, and_false, false_and, or_self, and_self, false_or, or_comm] }
  have hvt : K.IsVertexTransitive := by
    intro u v
    rcases u with i | i <;> rcases v with j | j
    · refine ⟨hmap_same (Equiv.addRight (j - i)) (Equiv.refl (Fin 3)), ?_⟩
      simp [hmap_same]
    · refine ⟨hswap.trans (hmap_same (Equiv.refl (Fin 3)) (Equiv.addRight (j - i))), ?_⟩
      simp [hswap, hmap_same]
    · refine ⟨(hmap_same (Equiv.refl (Fin 3)) (Equiv.addRight (j - i))).trans hswap, ?_⟩
      simp [hswap, hmap_same]
    · refine ⟨hmap_same (Equiv.refl (Fin 3)) (Equiv.addRight (j - i)), ?_⟩
      simp [hmap_same]
  have hconn : K.Connected :=
    connected_of_isRegularOfDegree_sub hcard (by decide) (by decide) hreg
  have hdiam : K.diam = 2 :=
    diam_eq_two_of_isRegularOfDegree_sub hcard (by decide) (by decide) hreg
  have hform : 3 = teo5Formula 6 := by decide
  have hnot3 : ¬ K.IsKLocatingRainbowColored 3 := by
    intro hk
    obtain ⟨c, hc⟩ := isKLocatingRainbowColored_iff.mp hk
    have hadj_lr : ∀ i j : Fin 3, K.Adj (Sum.inl i) (Sum.inr j) := fun i j ↦ by
      simp [K, completeBipartiteGraph_adj]
    have hed_left : ∀ i₁ i₂ : Fin 3, i₁ ≠ i₂ →
        ∀ x : Fin 3 ⊕ Fin 3, x ≠ Sum.inl i₁ → x ≠ Sum.inl i₂ →
          K.edist (Sum.inl i₁) x = K.edist (Sum.inl i₂) x := by
      intro i₁ i₂ _ x hx1 hx2
      let e := hmap_same (Equiv.swap i₁ i₂) (Equiv.refl (Fin 3))
      have hx : e x = x := by
        rcases x with a | b
        · have ha1 : a ≠ i₁ := fun h ↦ hx1 (congrArg Sum.inl h)
          have ha2 : a ≠ i₂ := fun h ↦ hx2 (congrArg Sum.inl h)
          simp only [e, hmap_same, RelIso.coe_fn_mk, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.swap_apply_of_ne_of_ne ha1 ha2]
        · simp only [e, hmap_same, RelIso.coe_fn_mk, Equiv.sumCongr_apply,
            Sum.map_inr, Equiv.refl_apply]
      have he1 : e (Sum.inl i₁) = Sum.inl i₂ := by
        simp only [e, hmap_same, RelIso.coe_fn_mk, Equiv.sumCongr_apply,
          Sum.map_inl, Equiv.swap_apply_left]
      calc K.edist (Sum.inl i₁) x = K.edist (e (Sum.inl i₁)) (e x) := (e.edist_eq _ _).symm
        _ = K.edist (Sum.inl i₂) x := by rw [he1, hx]
    have hed_right : ∀ j₁ j₂ : Fin 3, j₁ ≠ j₂ →
        ∀ x : Fin 3 ⊕ Fin 3, x ≠ Sum.inr j₁ → x ≠ Sum.inr j₂ →
          K.edist (Sum.inr j₁) x = K.edist (Sum.inr j₂) x := by
      intro j₁ j₂ _ x hx1 hx2
      let e := hmap_same (Equiv.refl (Fin 3)) (Equiv.swap j₁ j₂)
      have hx : e x = x := by
        rcases x with a | b
        · simp only [e, hmap_same, RelIso.coe_fn_mk, Equiv.sumCongr_apply,
            Sum.map_inl, Equiv.refl_apply]
        · have hb1 : b ≠ j₁ := fun h ↦ hx1 (congrArg Sum.inr h)
          have hb2 : b ≠ j₂ := fun h ↦ hx2 (congrArg Sum.inr h)
          simp only [e, hmap_same, RelIso.coe_fn_mk, Equiv.sumCongr_apply,
            Sum.map_inr, Equiv.swap_apply_of_ne_of_ne hb1 hb2]
      have he1 : e (Sum.inr j₁) = Sum.inr j₂ := by
        simp only [e, hmap_same, RelIso.coe_fn_mk, Equiv.sumCongr_apply,
          Sum.map_inr, Equiv.swap_apply_left]
      calc K.edist (Sum.inr j₁) x = K.edist (e (Sum.inr j₁)) (e x) := (e.edist_eq _ _).symm
        _ = K.edist (Sum.inr j₂) x := by rw [he1, hx]
    have hinjL : Function.Injective (fun i : Fin 3 ↦ c (Sum.inl i)) := fun i₁ i₂ heq ↦ by
      by_contra hne
      exact lemma1_edist hc (fun h ↦ hne (Sum.inl.inj h)) (hed_left i₁ i₂ hne) heq
    have hinjR : Function.Injective (fun j : Fin 3 ↦ c (Sum.inr j)) := fun j₁ j₂ heq ↦ by
      by_contra hne
      exact lemma1_edist hc (fun h ↦ hne (Sum.inr.inj h)) (hed_right j₁ j₂ hne) heq
    have hsurjL : Function.Surjective (fun i : Fin 3 ↦ c (Sum.inl i)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinjL, rfl⟩ |>.2
    have hsurjR : Function.Surjective (fun j : Fin 3 ↦ c (Sum.inr j)) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinjR, rfl⟩ |>.2
    obtain ⟨j₀, hj₀⟩ := hsurjR (c (Sum.inl 0))
    have hcode : K.colorCode c (Sum.inl 0) = K.colorCode c (Sum.inr j₀) := by
      ext b
      by_cases hb : b = c (Sum.inl 0)
      · subst hb
        rw [colorCode_apply, colorCode_apply, colorClassEDist_self, ← hj₀, colorClassEDist_self]
      · obtain ⟨j', hj'⟩ := hsurjR b
        obtain ⟨i', hi'⟩ := hsurjL b
        have h1 : K.colorCode c (Sum.inl 0) b = 1 := by
          rw [colorCode_apply]
          exact colorClassEDist_eq_one_of_adj (hadj_lr 0 j') hj' (fun h ↦ hb h.symm)
        have h2 : K.colorCode c (Sum.inr j₀) b = 1 := by
          rw [colorCode_apply]
          exact colorClassEDist_eq_one_of_adj (hadj_lr i' j₀).symm hi'
            (fun h ↦ hb (hj₀.symm.trans h).symm)
        rw [h1, h2]
    exact absurd (hc.injective_colorCode hcode) (by simp)
  have hlt : ↑(teo5Formula 6) < K.locatingRainbowConnectionNumber := by
    rw [← hform]
    by_contra hle
    push Not at hle
    exact hnot3 (locatingRainbowConnectionNumber_le_iff_isKLocatingRainbowColored.mp hle)
  have hne : K.locatingRainbowConnectionNumber ≠ ↑(teo5Formula 6) := hlt.ne'
  have hiso : IsEmpty (K ≃g complCycleGraph 6) := ⟨fun e ↦ by
    have h02 : (complCycleGraph 6).Adj 0 2 := by decide
    have h24 : (complCycleGraph 6).Adj 2 4 := by decide
    have h40 : (complCycleGraph 6).Adj 4 0 := by decide
    have he02 : K.Adj (e.symm 0) (e.symm 2) := e.symm.map_adj_iff.mpr h02
    have he24 : K.Adj (e.symm 2) (e.symm 4) := e.symm.map_adj_iff.mpr h24
    have he40 : K.Adj (e.symm 4) (e.symm 0) := e.symm.map_adj_iff.mpr h40
    rcases h0 : e.symm 0 with a₀ | a₀ <;> rcases h2 : e.symm 2 with a₂ | a₂ <;>
      rcases h4 : e.symm 4 with a₄ | a₄ <;>
      simp_all [K, completeBipartiteGraph_adj]⟩
  exact ⟨hcard, by decide, hreg, hvt, hconn, hdiam, hform, hlt, hne, hiso⟩

/-- The complete bipartite graph `K_{3,3}` has locating rainbow connection number `4`. -/
theorem k33_locatingRainbowConnectionNumber :
    (completeBipartiteGraph (Fin 3) (Fin 3)).locatingRainbowConnectionNumber = 4 := by
  let K := completeBipartiteGraph (Fin 3) (Fin 3)
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by decide
  have hreg : K.IsRegularOfDegree (6 - 3) := by
    intro v
    rcases v with i | i <;> fin_cases i <;> decide
  have hed : K.ediam ≤ 2 := ediam_le_two_of_isRegularOfDegree_sub hcard (by decide) hreg
  have h3lt : (3 : ℕ∞) < K.locatingRainbowConnectionNumber := by
    have hdis := teo5_disproof_general_regular
    rw [show (3 : ℕ∞) = ↑(teo5Formula 6) from congrArg Nat.cast hdis.2.2.2.2.2.2.1]
    exact hdis.2.2.2.2.2.2.2.1
  have h4le : (4 : ℕ∞) ≤ K.locatingRainbowConnectionNumber := by
    rw [show (4 : ℕ∞) = (3 : ℕ) + 1 by rfl, ENat.add_one_le_iff (by decide)]
    exact h3lt
  have hed2 : ∀ x y : Fin 3 ⊕ Fin 3, x ≠ y → ¬ K.Adj x y → K.edist x y = 2 :=
    fun x y hne hnadj ↦ le_antisymm (edist_le_ediam.trans hed) (Order.add_one_le_of_lt
      (lt_of_le_of_ne
        (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr fun h ↦ hne (edist_eq_zero_iff.mp h)))
        fun h ↦ hnadj (edist_eq_one_iff_adj.mp h.symm)))
  let c : Fin 3 ⊕ Fin 3 → Fin 4 := Sum.elim ![0, 1, 2] ![3, 0, 1]
  have hc2 : ∀ v : Fin 3 ⊕ Fin 3,
      K.colorCode c v 2 = if v = Sum.inl 2 then 0 else if v.isRight then 1 else 2 := by
    intro v
    have hset : {u : Fin 3 ⊕ Fin 3 | c u = 2} = {Sum.inl 2} := by
      ext u
      rcases u with j | j <;> fin_cases j <;> simp [c]
    rw [colorCode_apply, colorClassEDist_def, hset, Set.image_singleton, csInf_singleton]
    rcases v with i | i <;> fin_cases i <;> dsimp only
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact hed2 _ _ (by decide) (by decide)
    · simp only [Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact hed2 _ _ (by decide) (by decide)
    · simp
    · simp only [Sum.isRight_inr, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact edist_eq_one_iff_adj.mpr (by decide)
    · simp only [Sum.isRight_inr, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact edist_eq_one_iff_adj.mpr (by decide)
    · simp only [Sum.isRight_inr, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact edist_eq_one_iff_adj.mpr (by decide)
  have hc3 : ∀ v : Fin 3 ⊕ Fin 3,
      K.colorCode c v 3 = if v = Sum.inr 0 then 0 else if v.isLeft then 1 else 2 := by
    intro v
    have hset : {u : Fin 3 ⊕ Fin 3 | c u = 3} = {Sum.inr 0} := by
      ext u
      rcases u with j | j <;> fin_cases j <;> simp [c]
    rw [colorCode_apply, colorClassEDist_def, hset, Set.image_singleton, csInf_singleton]
    rcases v with i | i <;> fin_cases i <;> dsimp only
    · simp only [Sum.isLeft_inl, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact edist_eq_one_iff_adj.mpr (by decide)
    · simp only [Sum.isLeft_inl, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact edist_eq_one_iff_adj.mpr (by decide)
    · simp only [Sum.isLeft_inl, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact edist_eq_one_iff_adj.mpr (by decide)
    · simp
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact hed2 _ _ (by decide) (by decide)
    · simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte]
      rw [ite_eq_right_iff.mpr (by decide)]
      exact hed2 _ _ (by decide) (by decide)
  have hc_inj : Function.Injective (K.colorCode c) := by
    intro u v huv
    have hc_eq : c u = c v := by
      have h0 : K.colorCode c v (c u) = 0 := by
        rw [← congrFun huv (c u), colorCode_apply, colorClassEDist_self]
      exact (colorClassEDist_eq_zero_iff.mp h0).symm
    have h2 := congrFun huv 2
    have h3 := congrFun huv 3
    rw [hc2 u, hc2 v] at h2
    rw [hc3 u, hc3 v] at h3
    rcases u with i | i <;> rcases v with j | j <;> fin_cases i <;> fin_cases j <;>
      dsimp only at hc_eq h2 h3
    all_goals try rfl
    all_goals exfalso
    all_goals simp_all [c]
  have hle4 : K.locatingRainbowConnectionNumber ≤ 4 :=
    (isKLocatingRainbowColored_iff.mpr ⟨c, isLocatingRainbowColoring_iff.mpr
      ⟨SimpleGraph.isRainbowVertexColoring_of_ediam_le_two hed c, hc_inj⟩⟩
      ).locatingRainbowConnectionNumber_le
  exact le_antisymm hle4 h4le

/-- **Literal disproof of Theorem `teo5` on `complCycleGraph 14` (`R_{(14,3)}`)**
(`advance.tex:324-336`): `complCycleGraph 14` satisfies every standing and local hypothesis of
Theorem `teo5`, yet `(complCycleGraph 14).locatingRainbowConnectionNumber = 6 ≠ 7 = teo5Formula 14`.
-/
theorem teo5_disproof_complCycleGraph_14 :
    Fintype.card (Fin 14) = 14 ∧ 5 ≤ 14 ∧
      (complCycleGraph 14).IsRegularOfDegree (14 - 3) ∧
      (complCycleGraph 14).IsVertexTransitive ∧
      (complCycleGraph 14).Connected ∧
      (complCycleGraph 14).diam = 2 ∧
      (complCycleGraph 14).locatingRainbowConnectionNumber = 6 ∧
      teo5Formula 14 = 7 ∧
      (complCycleGraph 14).locatingRainbowConnectionNumber < ↑(teo5Formula 14) ∧
      (complCycleGraph 14).locatingRainbowConnectionNumber ≠ ↑(teo5Formula 14) := by
  have hrvcl : (complCycleGraph 14).locatingRainbowConnectionNumber = 6 := by
    rw [complCycleGraph_locatingRainbowConnectionNumber (by decide)]
    decide
  have hform : teo5Formula 14 = 7 := by decide
  refine ⟨Fintype.card_fin 14, by decide, complCycleGraph_isRegularOfDegree (by decide),
    complCycleGraph_isVertexTransitive 14, complCycleGraph_connected (by decide),
    complCycleGraph_diam_eq_two (by decide), hrvcl, hform, ?_, ?_⟩
  · rw [hrvcl, hform]
    decide
  · rw [hrvcl, hform]
    decide

/-- Negated universal form of Theorem `teo5` (`advance.tex:324-336`) over arbitrary finite
connected vertex-transitive `(n - 3)`-regular diameter-`2` graphs. -/
theorem teo5_not_forall_general :
    ¬ (∀ {V : Type} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite] {n : ℕ},
        Fintype.card V = n → 5 ≤ n → G.IsRegularOfDegree (n - 3) →
        G.IsVertexTransitive → G.Connected → G.diam = 2 →
        G.locatingRainbowConnectionNumber = ↑(teo5Formula n)) := by
  intro h
  obtain ⟨hc, hn, hreg, hvt, hconn, hdiam, _, _, hne, _⟩ := teo5_disproof_general_regular
  exact hne (h (completeBipartiteGraph (Fin 3) (Fin 3)) hc hn hreg hvt hconn hdiam)

/-- Negated universal form of Theorem `teo5` (`advance.tex:324-336`) restricted specifically to the
complement cycle graphs `complCycleGraph n` (`n ≥ 5`). -/
theorem teo5_not_forall_complCycleGraph :
    ¬ (∀ n : ℕ, 5 ≤ n →
        (complCycleGraph n).locatingRainbowConnectionNumber = ↑(teo5Formula n)) := by
  intro h
  exact teo5_disproof_complCycleGraph_14.2.2.2.2.2.2.2.2.2 (h 14 (by decide))

/-- On `complCycleGraph n`, the formula `teo5Formula n` agrees with the exact value for
`5 ≤ n ≤ 13`. -/
theorem teo5_agrees_le_thirteen {n : ℕ} (hn5 : 5 ≤ n) (hn13 : n ≤ 13) :
    (complCycleGraph n).locatingRainbowConnectionNumber = ↑(teo5Formula n) := by
  rw [complCycleGraph_locatingRainbowConnectionNumber hn5]
  have hcases : n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 ∨ n = 13 := by
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Figure `R56`** (`advance.tex:344-349`, `Figure/56new.png`):
explicit locating rainbow `3`-colorings for `complCycleGraph 5` (`R_{(5,3)}`) and
`complCycleGraph 6` (`R_{(6,3)}`), both achieving `locatingRainbowConnectionNumber = 3`. -/
theorem figR56 :
    (complCycleGraph 5).IsLocatingRainbowColoring figR56_5Coloring ∧
      (complCycleGraph 5).locatingRainbowConnectionNumber = 3 ∧
      (complCycleGraph 6).IsLocatingRainbowColoring figR56_6Coloring ∧
      (complCycleGraph 6).locatingRainbowConnectionNumber = 3 := by
  refine ⟨figR56_5Coloring_isLocatingRainbowColoring, ?_,
    figR56_6Coloring_isLocatingRainbowColoring, ?_⟩
  · rw [complCycleGraph_locatingRainbowConnectionNumber (by decide)]
    decide
  · rw [complCycleGraph_locatingRainbowConnectionNumber (by decide)]
    decide

/-- **Figure `R456`** (`advance.tex:374-382`, `Figure/rn32.png`):
explicit locating rainbow `5`-colorings for `complCycleGraph 9`, `complCycleGraph 10`, and
`complCycleGraph 11`, witnessing `rvcl(R_{(9,3)}) = rvcl(R_{(10,3)}) = rvcl(R_{(11,3)}) = 5`. -/
theorem figR456 :
    (complCycleGraph 9).IsLocatingRainbowColoring figR456_9Coloring ∧
      (complCycleGraph 9).locatingRainbowConnectionNumber = 5 ∧
      (complCycleGraph 10).IsLocatingRainbowColoring figR456_10Coloring ∧
      (complCycleGraph 10).locatingRainbowConnectionNumber = 5 ∧
      (complCycleGraph 11).IsLocatingRainbowColoring figR456_11Coloring ∧
      (complCycleGraph 11).locatingRainbowConnectionNumber = 5 := by
  refine ⟨figR456_9Coloring_isLocatingRainbowColoring, ?_,
    figR456_10Coloring_isLocatingRainbowColoring, ?_,
    figR456_11Coloring_isLocatingRainbowColoring, ?_⟩ <;>
  · rw [complCycleGraph_locatingRainbowConnectionNumber (by decide)]
    decide

/-- **Figure `R7-22`** (`advance.tex:375-389`, `Figure/rn3.png`):
explicit locating rainbow `6`-colorings for `complCycleGraph 12` and `complCycleGraph 13`,
witnessing `rvcl(R_{(12,3)}) = rvcl(R_{(13,3)}) = 6`. -/
theorem figR722 :
    (complCycleGraph 12).IsLocatingRainbowColoring figR722_12Coloring ∧
      (complCycleGraph 12).locatingRainbowConnectionNumber = 6 ∧
      (complCycleGraph 13).IsLocatingRainbowColoring figR722_13Coloring ∧
      (complCycleGraph 13).locatingRainbowConnectionNumber = 6 := by
  refine ⟨figR722_12Coloring_isLocatingRainbowColoring, ?_,
    figR722_13Coloring_isLocatingRainbowColoring, ?_⟩ <;>
  · rw [complCycleGraph_locatingRainbowConnectionNumber (by decide)]
    decide

end TeoFiveDisproof

end Papers.arxiv_2403_06004
