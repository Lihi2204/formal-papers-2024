module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Faber, Adalat Jabrayilov, Petra
   Mutzel, "SAT Encoding of Partial Ordering Models for Graph Coloring Problems",
   arXiv:2403.15961, https://arxiv.org/abs/2403.15961. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15961.SATEncodings
public import Papers.arxiv_2403_15961.PopSATEncodings
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Model Size Analysis: Lemma 1 (`lemma:ASS-ILP-Size`) and Observation 1

This module formalizes the exact counting analysis and asymptotic size comparison from
Sections 2.1.1 and 3.2 of Faber, Jabrayilov, and Mutzel (`arXiv:2403.15961`,
`main.tex`, Lemma `lemma:ASS-ILP-Size` at lines 406–428 and
Observation at lines 776–790).

## Main definitions

* `Papers.arxiv_2403_15961.closeColorPairs`: the finset of color pairs `(i, j) ∈ Fin H × Fin H`
  satisfying `|i - j| < d`.
* `Papers.arxiv_2403_15961.assBCPILPVarCount`,
  `Papers.arxiv_2403_15961.assBCPILPConstraintCount`,
  `Papers.arxiv_2403_15961.popBCPILPConstraintCount`: exact variable and constraint counts of
  `ASS-I-B` and `POP-I-B`.

## Main results

* `card_closeColorPairs`: exact pair count `H * (2 * d - 1) - (d ^ 2 - d)` for `1 ≤ d ≤ H + 1`,
  together with `card_closeColorPairs_sharpness` witnessing failure when `d > H + 1`.
* `assBCPILP_varCount_eq`, `assBCPILP_constraintCount_eq`, and
  `assBCPILP_constraintCount_of_bandwidthColorable`: **Lemma (`lemma:ASS-ILP-Size`,
  `main.tex:406-428`)**.
* `assBCPSAT_length`: exact clause count of `ASS-S-B`.
* `observation_ilp_size_comparison`, `observation_sat_size_comparison`, and
  `observation_isBigO_ilp_and_sat`: **Observation (`main.tex:776-790`)** showing the exact
  `Θ(d̄)` constraint/clause reduction of `POP-I-B`, `POP-S-B`, and `POPH-S-B` over `ASS-I-B` and
  `ASS-S-B`.
-/

public section

namespace Papers.arxiv_2403_15961

/-! ### 1. Exact Close-Color Pair Count (`main.tex:419-428`) -/

/-- The finset of ordered color pairs `(i, j) ∈ Fin H × Fin H` satisfying `|i - j| < d`. -/
def closeColorPairs (H d : ℕ) : Finset (Fin H × Fin H) :=
  Finset.univ.filter fun p ↦ Nat.dist p.1.val p.2.val < d

/-- The length of `closeColorPairList k d` equals the cardinality of `closeColorPairs k d`. -/
theorem length_closeColorPairList (k d : ℕ) :
    (closeColorPairList k d).length = (closeColorPairs k d).card := by
  rw [← List.toFinset_card_of_nodup (nodup_closeColorPairList k d)]
  congr 1
  ext p
  simp only [List.mem_toFinset, mem_closeColorPairList, closeColorPairs, Finset.mem_filter,
    Finset.mem_univ, true_and]

private lemma card_dist_eq (H d : ℕ) (hd : 1 ≤ d) (hdH : d ≤ H) :
    (Finset.univ.filter fun p : Fin H × Fin H ↦ Nat.dist p.1.val p.2.val = d).card =
      2 * (H - d) := by
  let S₁ : Finset (Fin H × Fin H) :=
    Finset.univ.filter fun p ↦ p.1.val + d = p.2.val
  let S₂ : Finset (Fin H × Fin H) :=
    Finset.univ.filter fun p ↦ p.2.val + d = p.1.val
  have hunion : (Finset.univ.filter fun p : Fin H × Fin H ↦ Nat.dist p.1.val p.2.val = d) =
      S₁ ∪ S₂ := by
    ext ⟨i, j⟩
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases le_total i.val j.val with hle | hle
    · rw [Nat.dist_eq_sub_of_le hle]; constructor <;> intro h <;> omega
    · rw [Nat.dist_eq_sub_of_le_right hle]; constructor <;> intro h <;> omega
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hcard1 : S₁.card = H - d := by
    have hbij : S₁.card = (Finset.range (H - d)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1.val) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have := j.isLt
        exact Finset.mem_range.mpr (show i.val < H - d by omega)
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        dsimp only at heq
        exact Prod.ext (Fin.ext heq) (Fin.ext (show j₁.val = j₂.val by omega))
      · intro r hr
        have hlt : r < H - d := Finset.mem_range.mp hr
        refine ⟨(⟨r, by omega⟩, ⟨r + d, by omega⟩), ?_, rfl⟩
        simp [S₁]
    rw [hbij, Finset.card_range]
  have hcard2 : S₂.card = H - d := by
    have hbij : S₂.card = (Finset.range (H - d)).card := by
      refine Finset.card_bij (fun p _ ↦ p.2.val) ?_ ?_ ?_
      · intro ⟨i, j⟩ hp
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have := i.isLt
        exact Finset.mem_range.mpr (show j.val < H - d by omega)
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        dsimp only at heq
        exact Prod.ext (Fin.ext (show i₁.val = i₂.val by omega)) (Fin.ext heq)
      · intro r hr
        have hlt : r < H - d := Finset.mem_range.mp hr
        refine ⟨(⟨r + d, by omega⟩, ⟨r, by omega⟩), ?_, rfl⟩
        simp [S₂]
    rw [hbij, Finset.card_range]
  rw [hunion, Finset.card_union_of_disjoint hdisj, hcard1, hcard2]
  omega

/-- Exact cardinality of `closeColorPairs H d` (`main.tex:419, 425-427`): for `1 ≤ d ≤ H + 1`,
`#{(i, j) ∈ Fin H × Fin H | |i - j| < d} = H * (2 * d - 1) - (d ^ 2 - d)`. -/
theorem card_closeColorPairs {H d : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ H + 1) :
    (closeColorPairs H d).card = H * (2 * d - 1) - (d ^ 2 - d) := by
  revert hdH
  refine Nat.le_induction (m := 1) ?_ ?_ d hd1
  · intro _
    have hdiag : closeColorPairs H 1 = Finset.univ.filter fun p : Fin H × Fin H ↦ p.1 = p.2 := by
      ext ⟨i, j⟩
      simp only [closeColorPairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff,
        Nat.lt_one_iff]
      exact ⟨Nat.eq_of_dist_eq_zero, Nat.dist_eq_zero⟩
    rw [hdiag]
    have hbij : (Finset.univ.filter fun p : Fin H × Fin H ↦ p.1 = p.2).card =
        (Finset.univ : Finset (Fin H)).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro ⟨i₁, j₁⟩ h1 ⟨i₂, j₂⟩ h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Prod.ext heq (h1.symm.trans (heq.trans h2))
      · intro i _
        exact ⟨(i, i), by simp, rfl⟩
    rw [hbij, Finset.card_fin]
    simp
  · intro m hm ih hmH
    have hsplit : closeColorPairs H (m + 1) =
        closeColorPairs H m ∪
          (Finset.univ.filter fun p : Fin H × Fin H ↦ Nat.dist p.1.val p.2.val = m) := by
      ext ⟨i, j⟩
      simp only [closeColorPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint (closeColorPairs H m)
        (Finset.univ.filter fun p : Fin H × Fin H ↦ Nat.dist p.1.val p.2.val = m) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [closeColorPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih (by omega), card_dist_eq H m hm (by omega)]
    have hm_le_H : m ≤ H := by omega
    have hle1 : m ^ 2 - m ≤ H * (2 * m - 1) := by
      have hm2 : m * m ≤ H * m := Nat.mul_le_mul_right m hm_le_H
      have h2m : m ≤ 2 * m - 1 := by omega
      have : H * m ≤ H * (2 * m - 1) := Nat.mul_le_mul_left H h2m
      have : m ^ 2 = m * m := sq m
      omega
    have hle2 : (m + 1) ^ 2 - (m + 1) ≤ H * (2 * (m + 1) - 1) := by
      have h1 : (m + 1) ^ 2 - (m + 1) = m * m + m := by
        have hsq : (m + 1) ^ 2 = m * m + 2 * m + 1 := by ring
        omega
      have h2 : H * (2 * (m + 1) - 1) = 2 * H * m + H := by
        have : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
        rw [this]; ring
      rw [h1, h2]
      nlinarith
    zify [hle1, hle2, hm_le_H, show m ≤ m ^ 2 by nlinarith,
      show m + 1 ≤ (m + 1) ^ 2 by nlinarith,
      show 1 ≤ 2 * m by omega, show 1 ≤ 2 * (m + 1) by omega]
    ring

/-- Rational identity for `closeColorPairs H d` (with `1 ≤ d ≤ H + 1`). -/
theorem card_closeColorPairs_rat {H d : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ H + 1) :
    ((closeColorPairs H d).card : ℚ) = (H : ℚ) * (2 * (d : ℚ) - 1) - ((d : ℚ) ^ 2 - (d : ℚ)) := by
  rw [card_closeColorPairs hd1 hdH]
  have hle_d : d ≤ d ^ 2 := by nlinarith
  have hle_sub : d ^ 2 - d ≤ H * (2 * d - 1) := by
    have h1 : d - 1 ≤ H := by omega
    have h2 : (d - 1) * d ≤ H * d := Nat.mul_le_mul_right d h1
    have h3 : d ^ 2 - d = (d - 1) * d := by
      have : d ^ 2 = (d - 1) * d + d := by
        calc d ^ 2 = d * d := sq d
          _ = ((d - 1) + 1) * d := by rw [Nat.sub_add_cancel hd1]
          _ = (d - 1) * d + d := by ring
      omega
    have h4 : H * d ≤ H * (2 * d - 1) := Nat.mul_le_mul_left H (by omega)
    omega
  have h2d : 1 ≤ 2 * d := by omega
  have hcast : ((H * (2 * d - 1) - (d ^ 2 - d) : ℕ) : ℚ) =
      (H : ℚ) * (2 * (d : ℚ) - 1) - ((d : ℚ) ^ 2 - (d : ℚ)) := by
    rw [Nat.cast_sub hle_sub, Nat.cast_mul, Nat.cast_sub h2d, Nat.cast_mul, Nat.cast_sub hle_d]
    push_cast
    ring
  exact hcast

/-- Sharpness witness for `card_closeColorPairs`: when `d > H + 1` (here `H = 2, d = 4`), the
formula `H * (2d - 1) - (d^2 - d)` evaluates to `2`, whereas `#closeColorPairs 2 4 = 4`. -/
theorem card_closeColorPairs_sharpness :
    (closeColorPairs 2 4).card = 4 ∧
      ((2 : ℤ) * (2 * 4 - 1) - (4 ^ 2 - 4)) = 2 := by
  constructor
  · decide
  · norm_num

/-! ### 2. Lemma 1 (`lemma:ASS-ILP-Size`, `main.tex:406-428`) -/

/-- Number of variables in `ASS-I-B`: `H * |V| + 1` (`x_{v, i}` plus `z_max`, `main.tex:408`). -/
def assBCPILPVarCount {V : Type*} [Fintype V] (_G : SimpleGraph V) (H : ℕ) : ℕ :=
  H * Fintype.card V + 1

/-- Number of edge constraints (`ASS-BW-ILP:b`) in `ASS-I-B`. -/
def assBCPILPEdgeConstraintCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (H : ℕ) : ℕ :=
  ∑ e ∈ G.edgeFinset, (closeColorPairs H (d e)).card

/-- Total number of linear constraints (`ASS-BW-ILP:a`, `b`, `c`) in `ASS-I-B`:
`|V|` assignment constraints + `H * |V|` objective-bound constraints + edge constraints. -/
def assBCPILPConstraintCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : Sym2 V → ℕ) (H : ℕ) : ℕ :=
  Fintype.card V + H * Fintype.card V + assBCPILPEdgeConstraintCount G d H

/-- **Lemma 1 (`lemma:ASS-ILP-Size`, variable count, `main.tex:408`)**: `ASS-I-B` contains
`H * |V| + 1` variables. -/
theorem assBCPILP_varCount_eq {V : Type*} [Fintype V] (G : SimpleGraph V) (H : ℕ) :
    assBCPILPVarCount G H = H * Fintype.card V + 1 := by rfl

/-- **Lemma 1 (`lemma:ASS-ILP-Size`, constraint count, `main.tex:408-410`)**: assuming positive
edge distances `1 ≤ d(e) ≤ H + 1` for every `e ∈ E`, `ASS-I-B` contains exactly
`(H + 1) * |V| + H * |E| * (2 * d̄ - 1) - ∑_{e ∈ E} (d(e)^2 - d(e))` constraints. -/
theorem assBCPILP_constraintCount_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (H : ℕ)
    (hd : ∀ e ∈ G.edgeFinset, 1 ≤ d e ∧ d e ≤ H + 1) :
    (assBCPILPConstraintCount G d H : ℚ) =
      ((H + 1 : ℕ) : ℚ) * (Fintype.card V : ℚ) +
      (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d - 1) -
      ∑ e ∈ G.edgeFinset, ((d e : ℚ) ^ 2 - (d e : ℚ)) := by
  have hedge : (assBCPILPEdgeConstraintCount G d H : ℚ) =
      (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d - 1) -
        ∑ e ∈ G.edgeFinset, ((d e : ℚ) ^ 2 - (d e : ℚ)) := by
    unfold assBCPILPEdgeConstraintCount
    rw [Nat.cast_sum]
    have hterm : ∀ e ∈ G.edgeFinset,
        ((closeColorPairs H (d e)).card : ℚ) =
          (H : ℚ) * (2 * (d e : ℚ) - 1) - ((d e : ℚ) ^ 2 - (d e : ℚ)) :=
      fun e he ↦ card_closeColorPairs_rat (hd e he).1 (hd e he).2
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    congr 1
    calc ∑ e ∈ G.edgeFinset, (H : ℚ) * (2 * (d e : ℚ) - 1)
        = (H : ℚ) * ∑ e ∈ G.edgeFinset, (2 * (d e : ℚ) - 1) := by rw [← Finset.mul_sum]
      _ = (H : ℚ) * (2 * (∑ e ∈ G.edgeFinset, (d e : ℚ)) - (G.edgeFinset.card : ℚ)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (H : ℚ) *
            (2 * ((G.edgeFinset.card : ℚ) * avgEdgeDist G d) - (G.edgeFinset.card : ℚ)) := by
            rw [card_mul_avgEdgeDist]
      _ = (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d - 1) := by ring
  unfold assBCPILPConstraintCount
  push_cast
  rw [hedge]
  ring

/-- Corollary of **Lemma 1 (`lemma:ASS-ILP-Size`)**: when `H` is an upper bound on a valid BCP
coloring (`main.tex:340`) and edge distances are positive (`main.tex:316`), the condition
`d(e) ≤ H + 1` holds automatically. -/
theorem assBCPILP_constraintCount_of_bandwidthColorable {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : Sym2 V → ℕ) (H : ℕ)
    (hH : BandwidthColorable G d H) (hpos : ∀ e ∈ G.edgeFinset, 1 ≤ d e) :
    (assBCPILPConstraintCount G d H : ℚ) =
      ((H + 1 : ℕ) : ℚ) * (Fintype.card V : ℚ) +
      (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d - 1) -
      ∑ e ∈ G.edgeFinset, ((d e : ℚ) ^ 2 - (d e : ℚ)) := by
  refine assBCPILP_constraintCount_eq G d H fun e he ↦ ⟨hpos e he, ?_⟩
  induction e using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he
    have hlt := dist_lt_of_bandwidthColorable hH hadj
    omega

/-- Exact clause count of `ASS-S-B` (`main.tex:735, 789`): for `k ≥ 2` and `1 ≤ d(e) ≤ k + 1`,
`ASS-S-B` has `(3k - 3)|V| + k|E|(2d̄ - 1) - ∑_{e ∈ E} (d(e)^2 - d(e))` clauses. -/
theorem assBCPSAT_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hd : ∀ e ∈ G.edgeFinset, 1 ≤ d e ∧ d e ≤ k + 1) :
    ((assBCPSAT G d k).length : ℚ) =
      ((3 * k - 3 : ℕ) : ℚ) * (n : ℚ) +
      (k : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d - 1) -
      ∑ e ∈ G.edgeFinset, ((d e : ℚ) ^ 2 - (d e : ℚ)) := by
  have hlen : (assBCPSAT G d k).length =
      (3 * k - 3) * n + assBCPILPEdgeConstraintCount G d k := by
    rw [assBCPSAT_length_eq G d hk]
    congr 1
    simp only [length_closeColorPairList]
    exact sum_directedEdgeList G fun e ↦ (closeColorPairs k (d e)).card
  rw [hlen]
  have hedge := assBCPILP_constraintCount_eq G d k hd
  unfold assBCPILPConstraintCount at hedge
  push_cast at hedge ⊢
  linarith

/-! ### 3. Observation 1 (`main.tex:776-790`): Size Reduction of POP over ASS for BCP -/

/-- Number of edge constraints (`POPBCP-ILP`) in `POP-I-B`: `H * |E|`, independent of `d`. -/
def popBCPILPEdgeConstraintCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ℕ) : ℕ :=
  H * G.edgeFinset.card

/-- Total number of linear constraints (`POP-ILP:a`, `b`, `e`, `POPBCP-ILP`) in `POP-I-B`
(excluding binary variable bounds, matching `assBCPILPConstraintCount`). -/
def popBCPILPConstraintCount {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (H : ℕ) : ℕ :=
  Fintype.card V + (H - 1) * Fintype.card V + (H - 1) * Fintype.card V +
    popBCPILPEdgeConstraintCount G H

/-- Closed form of `popBCPILPConstraintCount`: `(2H - 1)|V| + H|E|` for `H ≥ 1`. -/
theorem popBCPILP_constraintCount_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {H : ℕ} (hH : 1 ≤ H) :
    popBCPILPConstraintCount G H = (2 * H - 1) * Fintype.card V + H * G.edgeFinset.card := by
  unfold popBCPILPConstraintCount popBCPILPEdgeConstraintCount
  have h2H : 2 * H - 1 = 1 + (H - 1) + (H - 1) := by omega
  rw [h2H]
  ring

/-- Handshaking bound: any graph without isolated vertices satisfies `|V| ≤ 2 * |E|`. -/
theorem card_le_two_mul_edgeFinset_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hnoIso : ∀ v : V, ∃ u : V, G.Adj v u) :
    Fintype.card V ≤ 2 * G.edgeFinset.card := by
  have hdeg : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
    obtain ⟨u, hadj⟩ := hnoIso v
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr hadj⟩
  have hsum : Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc Fintype.card V = ∑ _v : V, 1 := by simp
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  exact hsum

/-- Exact two-sided bounds on the edge constraints of `ASS-I-B` for `1 ≤ d(e) ≤ H`:
`H * |E| * d̄ ≤ edgeConstraints(ASS-I-B) ≤ H * |E| * (2d̄ - 1)`. -/
theorem assBCPILP_edgeConstraint_bounds {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (H : ℕ)
    (hd : ∀ e ∈ G.edgeFinset, 1 ≤ d e ∧ d e ≤ H) :
    (H : ℚ) * (G.edgeFinset.card : ℚ) * avgEdgeDist G d ≤
      (assBCPILPEdgeConstraintCount G d H : ℚ) ∧
    (assBCPILPEdgeConstraintCount G d H : ℚ) ≤
      (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d - 1) := by
  have hterm : ∀ e ∈ G.edgeFinset,
      (H : ℚ) * (d e : ℚ) ≤ ((closeColorPairs H (d e)).card : ℚ) ∧
      ((closeColorPairs H (d e)).card : ℚ) ≤ (H : ℚ) * (2 * (d e : ℚ) - 1) := by
    intro e he
    have h1 := (hd e he).1
    have h2 := (hd e he).2
    rw [card_closeColorPairs_rat h1 (by omega)]
    have h1q : (1 : ℚ) ≤ (d e : ℚ) := by exact_mod_cast h1
    have h2q : (d e : ℚ) ≤ (H : ℚ) := by exact_mod_cast h2
    constructor
    · nlinarith
    · nlinarith
  unfold assBCPILPEdgeConstraintCount
  rw [Nat.cast_sum]
  constructor
  · calc (H : ℚ) * (G.edgeFinset.card : ℚ) * avgEdgeDist G d
        = (H : ℚ) * ∑ e ∈ G.edgeFinset, (d e : ℚ) := by
            rw [mul_assoc, card_mul_avgEdgeDist]
      _ = ∑ e ∈ G.edgeFinset, (H : ℚ) * (d e : ℚ) := by rw [Finset.mul_sum]
      _ ≤ ∑ e ∈ G.edgeFinset, ((closeColorPairs H (d e)).card : ℚ) :=
            Finset.sum_le_sum fun e he ↦ (hterm e he).1
  · calc ∑ e ∈ G.edgeFinset, ((closeColorPairs H (d e)).card : ℚ)
        ≤ ∑ e ∈ G.edgeFinset, (H : ℚ) * (2 * (d e : ℚ) - 1) :=
            Finset.sum_le_sum fun e he ↦ (hterm e he).2
      _ = (H : ℚ) * ∑ e ∈ G.edgeFinset, (2 * (d e : ℚ) - 1) := by rw [← Finset.mul_sum]
      _ = (H : ℚ) * (2 * (∑ e ∈ G.edgeFinset, (d e : ℚ)) - (G.edgeFinset.card : ℚ)) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d - 1) := by
            rw [← card_mul_avgEdgeDist]; ring

private lemma one_le_avgEdgeDist {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) (hE : G.edgeFinset.Nonempty)
    (hd : ∀ e ∈ G.edgeFinset, 1 ≤ d e) : (1 : ℚ) ≤ avgEdgeDist G d := by
  have hsum : (G.edgeFinset.card : ℚ) ≤ ∑ e ∈ G.edgeFinset, (d e : ℚ) := by
    calc (G.edgeFinset.card : ℚ) = ∑ _e ∈ G.edgeFinset, (1 : ℚ) := by simp
      _ ≤ ∑ e ∈ G.edgeFinset, (d e : ℚ) :=
            Finset.sum_le_sum fun e he ↦ by exact_mod_cast hd e he
  have hmul := card_mul_avgEdgeDist G d
  have hpos : (0 : ℚ) < (G.edgeFinset.card : ℚ) := by exact_mod_cast Finset.card_pos.mpr hE
  nlinarith

/-- **Observation 1 (`main.tex:776-785`, ILP comparison)**: on any graph without isolated vertices,
with `1 ≤ H` and `1 ≤ d(e) ≤ H`, the number of constraints in `POP-I-B` is bounded by `5 * H * |E|`
(independent of `d`), whereas `ASS-I-B` has between `H * |E| * d̄` and `H * |E| * (2d̄ + 3)`
constraints, giving a `Θ(d̄)` size reduction (ratio in `[d̄ / 5, 2d̄ + 3]`). -/
theorem observation_ilp_size_comparison {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : Sym2 V → ℕ) {H : ℕ} (hH : 1 ≤ H)
    (hE : G.edgeFinset.Nonempty) (hnoIso : ∀ v : V, ∃ u : V, G.Adj v u)
    (hd : ∀ e ∈ G.edgeFinset, 1 ≤ d e ∧ d e ≤ H) :
    ((H : ℚ) * (G.edgeFinset.card : ℚ) ≤ (popBCPILPConstraintCount G H : ℚ) ∧
      (popBCPILPConstraintCount G H : ℚ) ≤ 5 * (H : ℚ) * (G.edgeFinset.card : ℚ)) ∧
    ((H : ℚ) * (G.edgeFinset.card : ℚ) * avgEdgeDist G d ≤
        (assBCPILPConstraintCount G d H : ℚ) ∧
      (assBCPILPConstraintCount G d H : ℚ) ≤
        (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d + 3)) ∧
    (avgEdgeDist G d / 5 ≤
        (assBCPILPConstraintCount G d H : ℚ) / (popBCPILPConstraintCount G H : ℚ) ∧
      (assBCPILPConstraintCount G d H : ℚ) / (popBCPILPConstraintCount G H : ℚ) ≤
        2 * avgEdgeDist G d + 3) := by
  have hVE : (Fintype.card V : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
    exact_mod_cast card_le_two_mul_edgeFinset_card G hnoIso
  have hHq : (1 : ℚ) ≤ (H : ℚ) := by exact_mod_cast hH
  have hEq : (1 : ℚ) ≤ (G.edgeFinset.card : ℚ) := by
    exact_mod_cast Finset.one_le_card.mpr hE
  have hHE_pos : (0 : ℚ) < (H : ℚ) * (G.edgeFinset.card : ℚ) := by positivity
  have hpop_eq : (popBCPILPConstraintCount G H : ℚ) =
      (2 * (H : ℚ) - 1) * (Fintype.card V : ℚ) + (H : ℚ) * (G.edgeFinset.card : ℚ) := by
    rw [popBCPILP_constraintCount_eq G hH]
    have h2H : 1 ≤ 2 * H := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h2H, Nat.cast_mul]
    push_cast
    ring
  have hpop_lo : (H : ℚ) * (G.edgeFinset.card : ℚ) ≤ (popBCPILPConstraintCount G H : ℚ) := by
    rw [hpop_eq]
    have : (0 : ℚ) ≤ (2 * (H : ℚ) - 1) * (Fintype.card V : ℚ) := by nlinarith
    linarith
  have hpop_hi : (popBCPILPConstraintCount G H : ℚ) ≤ 5 * (H : ℚ) * (G.edgeFinset.card : ℚ) := by
    rw [hpop_eq]
    nlinarith
  obtain ⟨hedge_lo, hedge_hi⟩ := assBCPILP_edgeConstraint_bounds G d H hd
  have hass_lo : (H : ℚ) * (G.edgeFinset.card : ℚ) * avgEdgeDist G d ≤
      (assBCPILPConstraintCount G d H : ℚ) := by
    unfold assBCPILPConstraintCount
    push_cast
    have : (0 : ℚ) ≤ (Fintype.card V : ℚ) + (H : ℚ) * (Fintype.card V : ℚ) := by positivity
    linarith
  have hass_hi : (assBCPILPConstraintCount G d H : ℚ) ≤
      (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d + 3) := by
    unfold assBCPILPConstraintCount
    push_cast
    nlinarith
  have hpop_pos : (0 : ℚ) < (popBCPILPConstraintCount G H : ℚ) := lt_of_lt_of_le hHE_pos hpop_lo
  have hd_ge1 : (1 : ℚ) ≤ avgEdgeDist G d :=
    one_le_avgEdgeDist G d hE fun e he ↦ (hd e he).1
  refine ⟨⟨hpop_lo, hpop_hi⟩, ⟨hass_lo, hass_hi⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hpop_pos]
    calc avgEdgeDist G d * (popBCPILPConstraintCount G H : ℚ)
        ≤ avgEdgeDist G d * (5 * (H : ℚ) * (G.edgeFinset.card : ℚ)) :=
          mul_le_mul_of_nonneg_left hpop_hi (by linarith)
      _ = (H : ℚ) * (G.edgeFinset.card : ℚ) * avgEdgeDist G d * 5 := by ring
      _ ≤ (assBCPILPConstraintCount G d H : ℚ) * 5 :=
          mul_le_mul_of_nonneg_right hass_lo (by norm_num)
  · rw [div_le_iff₀ hpop_pos]
    calc (assBCPILPConstraintCount G d H : ℚ)
        ≤ (H : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d + 3) := hass_hi
      _ = (2 * avgEdgeDist G d + 3) * ((H : ℚ) * (G.edgeFinset.card : ℚ)) := by ring
      _ ≤ (2 * avgEdgeDist G d + 3) * (popBCPILPConstraintCount G H : ℚ) :=
          mul_le_mul_of_nonneg_left hpop_lo (by linarith)

/-- **Observation 1 (`main.tex:789`, SAT comparison)**: analogously for the SAT encodings, on any
graph on `Fin n` without isolated vertices, with `2 ≤ k` and `1 ≤ d(e) ≤ k`, `POP-S-B` has at most
`3k|E|` clauses, `POPH-S-B` has at most `9k|E|` clauses (both independent of `d`), and `ASS-S-B`
has between `k|E|d̄` and `k|E|(2d̄ + 5)` clauses, yielding a `Θ(d̄)` clause-count reduction. -/
theorem observation_sat_size_comparison {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (d : Sym2 (Fin n) → ℕ) {k : ℕ} (hk : 2 ≤ k)
    (hE : G.edgeFinset.Nonempty) (hnoIso : ∀ v : Fin n, ∃ u : Fin n, G.Adj v u)
    (hd : ∀ e ∈ G.edgeFinset, 1 ≤ d e ∧ d e ≤ k) :
    ((k : ℚ) * (G.edgeFinset.card : ℚ) ≤ ((popBCPSAT G d k).length : ℚ) ∧
      ((popBCPSAT G d k).length : ℚ) ≤ 3 * (k : ℚ) * (G.edgeFinset.card : ℚ)) ∧
    ((k : ℚ) * (G.edgeFinset.card : ℚ) ≤ ((popHBCPSAT G d k).length : ℚ) ∧
      ((popHBCPSAT G d k).length : ℚ) ≤ 9 * (k : ℚ) * (G.edgeFinset.card : ℚ)) ∧
    ((k : ℚ) * (G.edgeFinset.card : ℚ) * avgEdgeDist G d ≤ ((assBCPSAT G d k).length : ℚ) ∧
      ((assBCPSAT G d k).length : ℚ) ≤
        (k : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d + 5)) ∧
    (avgEdgeDist G d / 3 ≤
        ((assBCPSAT G d k).length : ℚ) / ((popBCPSAT G d k).length : ℚ) ∧
      ((assBCPSAT G d k).length : ℚ) / ((popBCPSAT G d k).length : ℚ) ≤
        2 * avgEdgeDist G d + 5) := by
  have hk1 : 1 ≤ k := by omega
  have hVE : (n : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) := by
    have := card_le_two_mul_edgeFinset_card G hnoIso
    simpa using (show (Fintype.card (Fin n) : ℚ) ≤ 2 * (G.edgeFinset.card : ℚ) by
      exact_mod_cast this)
  have hkq : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk
  have hEq : (1 : ℚ) ≤ (G.edgeFinset.card : ℚ) := by
    exact_mod_cast Finset.one_le_card.mpr hE
  have hkE_pos : (0 : ℚ) < (k : ℚ) * (G.edgeFinset.card : ℚ) := by positivity
  have hpopS_eq : ((popBCPSAT G d k).length : ℚ) =
      (k : ℚ) * ((n : ℚ) + (G.edgeFinset.card : ℚ)) := by
    rw [popBCPSAT_length G d hk1]; push_cast; ring
  have hpopHS_eq : ((popHBCPSAT G d k).length : ℚ) =
      (4 * (k : ℚ) - 1) * (n : ℚ) + (k : ℚ) * (G.edgeFinset.card : ℚ) := by
    rw [popHBCPSAT_length G d hk1]
    have h4k : 1 ≤ 4 * k := by omega
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub h4k, Nat.cast_mul]
    push_cast; ring
  have hpopS_lo : (k : ℚ) * (G.edgeFinset.card : ℚ) ≤ ((popBCPSAT G d k).length : ℚ) := by
    rw [hpopS_eq]; nlinarith
  have hpopS_hi : ((popBCPSAT G d k).length : ℚ) ≤ 3 * (k : ℚ) * (G.edgeFinset.card : ℚ) := by
    rw [hpopS_eq]; nlinarith
  have hpopHS_lo : (k : ℚ) * (G.edgeFinset.card : ℚ) ≤ ((popHBCPSAT G d k).length : ℚ) := by
    rw [hpopHS_eq]; nlinarith
  have hpopHS_hi : ((popHBCPSAT G d k).length : ℚ) ≤ 9 * (k : ℚ) * (G.edgeFinset.card : ℚ) := by
    rw [hpopHS_eq]; nlinarith
  obtain ⟨hedge_lo, hedge_hi⟩ := assBCPILP_edgeConstraint_bounds G d k hd
  have hassS_eq : ((assBCPSAT G d k).length : ℚ) =
      (3 * (k : ℚ) - 3) * (n : ℚ) + (assBCPILPEdgeConstraintCount G d k : ℚ) := by
    have hd' : ∀ e ∈ G.edgeFinset, 1 ≤ d e ∧ d e ≤ k + 1 :=
      fun e he ↦ ⟨(hd e he).1, by have := (hd e he).2; omega⟩
    have h1 := assBCPSAT_length G d hk hd'
    have h2 := assBCPILP_constraintCount_eq G d k hd'
    unfold assBCPILPConstraintCount at h2
    have h3k : 3 ≤ 3 * k := by omega
    rw [Nat.cast_sub h3k] at h1
    push_cast at h1 h2
    linarith
  have hassS_lo : (k : ℚ) * (G.edgeFinset.card : ℚ) * avgEdgeDist G d ≤
      ((assBCPSAT G d k).length : ℚ) := by
    rw [hassS_eq]
    have hnonneg : (0 : ℚ) ≤ (3 * (k : ℚ) - 3) * (n : ℚ) := by nlinarith
    linarith
  have hassS_hi : ((assBCPSAT G d k).length : ℚ) ≤
      (k : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d + 5) := by
    rw [hassS_eq]
    have hkn : (3 * (k : ℚ) - 3) * (n : ℚ) ≤ 6 * (k : ℚ) * (G.edgeFinset.card : ℚ) := by
      have : (3 * (k : ℚ) - 3) ≤ 3 * (k : ℚ) := by linarith
      calc (3 * (k : ℚ) - 3) * (n : ℚ) ≤ 3 * (k : ℚ) * (n : ℚ) :=
            mul_le_mul_of_nonneg_right this (Nat.cast_nonneg n)
        _ ≤ 3 * (k : ℚ) * (2 * (G.edgeFinset.card : ℚ)) :=
            mul_le_mul_of_nonneg_left hVE (by positivity)
        _ = 6 * (k : ℚ) * (G.edgeFinset.card : ℚ) := by ring
    linarith
  have hpopS_pos : (0 : ℚ) < ((popBCPSAT G d k).length : ℚ) := lt_of_lt_of_le hkE_pos hpopS_lo
  have hd_ge1 : (1 : ℚ) ≤ avgEdgeDist G d :=
    one_le_avgEdgeDist G d hE fun e he ↦ (hd e he).1
  refine ⟨⟨hpopS_lo, hpopS_hi⟩, ⟨hpopHS_lo, hpopHS_hi⟩, ⟨hassS_lo, hassS_hi⟩, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num) hpopS_pos]
    calc avgEdgeDist G d * ((popBCPSAT G d k).length : ℚ)
        ≤ avgEdgeDist G d * (3 * (k : ℚ) * (G.edgeFinset.card : ℚ)) :=
          mul_le_mul_of_nonneg_left hpopS_hi (by linarith)
      _ = (k : ℚ) * (G.edgeFinset.card : ℚ) * avgEdgeDist G d * 3 := by ring
      _ ≤ ((assBCPSAT G d k).length : ℚ) * 3 :=
          mul_le_mul_of_nonneg_right hassS_lo (by norm_num)
  · rw [div_le_iff₀ hpopS_pos]
    calc ((assBCPSAT G d k).length : ℚ)
        ≤ (k : ℚ) * (G.edgeFinset.card : ℚ) * (2 * avgEdgeDist G d + 5) := hassS_hi
      _ = (2 * avgEdgeDist G d + 5) * ((k : ℚ) * (G.edgeFinset.card : ℚ)) := by ring
      _ ≤ (2 * avgEdgeDist G d + 5) * ((popBCPSAT G d k).length : ℚ) :=
          mul_le_mul_of_nonneg_left hpopS_lo (by linarith)

/-- **Asymptotic `IsBigO` formulation of Observation 1 (`main.tex:780-789`)**: along any sequence
of BCP instances `(n m, G m, d m, H m)` without isolated vertices, `H m ≥ 2`, `E(G m) ≠ ∅`, and
`1 ≤ d m e ≤ H m`:
* `assBCPILPConstraintCount = O(H * |E| * (2 * d̄ - 1))`,
* `popBCPILPConstraintCount = O(H * |E|)`,
* `(popBCPSAT).length = O(H * |E|)` and `(popHBCPSAT).length = O(H * |E|)`. -/
theorem observation_isBigO_ilp_and_sat {ι : Type*} {l : Filter ι}
    (n : ι → ℕ) (G : (i : ι) → SimpleGraph (Fin (n i))) [∀ i, DecidableRel (G i).Adj]
    (d : (i : ι) → Sym2 (Fin (n i)) → ℕ) (H : ι → ℕ)
    (hH : ∀ i, 2 ≤ H i) (hE : ∀ i, (G i).edgeFinset.Nonempty)
    (hnoIso : ∀ i (v : Fin (n i)), ∃ u, (G i).Adj v u)
    (hd : ∀ i, ∀ e ∈ (G i).edgeFinset, 1 ≤ d i e ∧ d i e ≤ H i) :
    Asymptotics.IsBigO l
      (fun i ↦ (assBCPILPConstraintCount (G i) (d i) (H i) : ℝ))
      (fun i ↦ (H i : ℝ) * ((G i).edgeFinset.card : ℝ) *
        (2 * (avgEdgeDist (G i) (d i) : ℝ) - 1)) ∧
    Asymptotics.IsBigO l
      (fun i ↦ (popBCPILPConstraintCount (G i) (H i) : ℝ))
      (fun i ↦ (H i : ℝ) * ((G i).edgeFinset.card : ℝ)) ∧
    Asymptotics.IsBigO l
      (fun i ↦ ((popBCPSAT (G i) (d i) (H i)).length : ℝ))
      (fun i ↦ (H i : ℝ) * ((G i).edgeFinset.card : ℝ)) ∧
    Asymptotics.IsBigO l
      (fun i ↦ ((popHBCPSAT (G i) (d i) (H i)).length : ℝ))
      (fun i ↦ (H i : ℝ) * ((G i).edgeFinset.card : ℝ)) := by
  refine ⟨Asymptotics.isBigO_iff.mpr ⟨5, Filter.Eventually.of_forall fun i ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨5, Filter.Eventually.of_forall fun i ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨3, Filter.Eventually.of_forall fun i ↦ ?_⟩,
    Asymptotics.isBigO_iff.mpr ⟨9, Filter.Eventually.of_forall fun i ↦ ?_⟩⟩
  · have hcmp := observation_ilp_size_comparison (G i) (d i) (by have := hH i; omega) (hE i)
      (hnoIso i) (hd i)
    have hhi_q := hcmp.2.1.2
    have hhi_r : (assBCPILPConstraintCount (G i) (d i) (H i) : ℝ) ≤
        (H i : ℝ) * ((G i).edgeFinset.card : ℝ) * (2 * (avgEdgeDist (G i) (d i) : ℝ) + 3) := by
      exact_mod_cast hhi_q
    have hd1 : (1 : ℝ) ≤ (avgEdgeDist (G i) (d i) : ℝ) := by
      exact_mod_cast one_le_avgEdgeDist (G i) (d i) (hE i) fun e he ↦ (hd i e he).1
    have hnonneg1 : (0 : ℝ) ≤ (assBCPILPConstraintCount (G i) (d i) (H i) : ℝ) := by positivity
    have hnonneg2 : (0 : ℝ) ≤ (H i : ℝ) * ((G i).edgeFinset.card : ℝ) *
        (2 * (avgEdgeDist (G i) (d i) : ℝ) - 1) := by
      have : (0 : ℝ) ≤ 2 * (avgEdgeDist (G i) (d i) : ℝ) - 1 := by linarith
      positivity
    rw [Real.norm_of_nonneg hnonneg1, Real.norm_of_nonneg hnonneg2]
    have hHE : (0 : ℝ) ≤ (H i : ℝ) * ((G i).edgeFinset.card : ℝ) := by positivity
    nlinarith
  · have hcmp := observation_ilp_size_comparison (G i) (d i) (by have := hH i; omega) (hE i)
      (hnoIso i) (hd i)
    have hhi_r : (popBCPILPConstraintCount (G i) (H i) : ℝ) ≤
        5 * (H i : ℝ) * ((G i).edgeFinset.card : ℝ) := by exact_mod_cast hcmp.1.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  · have hcmp := observation_sat_size_comparison (G i) (d i) (hH i) (hE i) (hnoIso i) (hd i)
    have hhi_r : ((popBCPSAT (G i) (d i) (H i)).length : ℝ) ≤
        3 * (H i : ℝ) * ((G i).edgeFinset.card : ℝ) := by exact_mod_cast hcmp.1.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith
  · have hcmp := observation_sat_size_comparison (G i) (d i) (hH i) (hE i) (hnoIso i) (hd i)
    have hhi_r : ((popHBCPSAT (G i) (d i) (H i)).length : ℝ) ≤
        9 * (H i : ℝ) * ((G i).edgeFinset.card : ℝ) := by exact_mod_cast hcmp.2.1.2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    linarith

end Papers.arxiv_2403_15961
