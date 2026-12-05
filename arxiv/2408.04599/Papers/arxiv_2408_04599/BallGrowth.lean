module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sahar Diskin and Michael Krivelevich, "Components, large and small, are as they should be II:
supercritical percolation on regular graphs of constant degree", arXiv:2408.04599,
https://arxiv.org/abs/2408.04599 (IMRN, 2025, https://doi.org/10.1093/imrn/rnaf167). Original paper
copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2408_04599/README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2408_04599.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Repaired Local Vertex Expansion from Local Edge Sparsity

Deterministic ball-growth estimate derived from local edge sparsity `(P2)` in
`arXiv:2408.04599` (Lemma `\label{l: assumption to vtx expanson}`): when `0 < c ≤ 1 / 9`
(ensuring `(d - 1 - c) / (1 + c) ≥ 17 / 10 > √e`), every `d`-regular graph (`d ≥ 3`) on
sufficiently many vertices `n` satisfying `(P2)` with `C > 1` has
`10 λ log n / (λ - 1)^2 ≤ |B(v, ⌊2 log log n⌋)|` for every vertex `v`.

## Main declarations

- `Papers.arxiv_2408_04599.local_vertex_expansion_of_local_sparsity`: repaired
  polylogarithmic ball-growth bound for `0 < c ≤ 1 / 9`.

## Source correspondence

- `arXiv:2408.04599`, Lemma `\label{l: assumption to vtx expanson}` (repaired parameter regime
  `0 < c ≤ 1 / 9`): `local_vertex_expansion_of_local_sparsity`.

## Formalization Notes

- `arXiv:2408.04599`, Lemma `\label{l: assumption to vtx expanson}` (lines 158–161): the hypothesis
  `0 < c < 1/4` does not suffice when `d = 3` (see
  `Papers/arxiv_2408_04599/BallGrowthCounterexample.lean`); restricting to `0 < c ≤ 1/9` restores
  the polylogarithmic lower bound.
-/

@[expose] public section

namespace Papers.arxiv_2408_04599

open SimpleGraph

section RepairedBallGrowth

private lemma ball_ncard_step {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {d : ℕ} (hd : 3 ≤ d) {c C : ℝ} (hc0 : 0 < c) (hc9 : c ≤ 1 / 9)
    (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C)
    (v : V) (r : ℕ)
    (hle : ((G.metricBall v (r + 1)).ncard : ℝ) ≤ (Real.log (Fintype.card V)) ^ C) :
    (17 : ℝ) / 10 * ((G.metricBall v r).ncard : ℝ) ≤ ((G.metricBall v (r + 1)).ncard : ℝ) := by
  classical
  let hfin_r := G.finite_metricBall v r
  let hfin_r1 := G.finite_metricBall v (r + 1)
  let Br : Finset V := hfin_r.toFinset
  let Br1 : Finset V := hfin_r1.toFinset
  have hBr_card : (Br.card : ℝ) = ((G.metricBall v r).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hBr1_card : (Br1.card : ℝ) = ((G.metricBall v (r + 1)).ncard : ℝ) := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hsub_r : Br ⊆ Br1 := fun u hu ↦ by
    rw [Set.Finite.mem_toFinset] at hu ⊢
    exact G.metricBall_mono (Nat.le_succ r) hu
  have hBr_le_log : (Br.card : ℝ) ≤ (Real.log (Fintype.card V)) ^ C :=
    (Nat.cast_le.mpr (Finset.card_le_card hsub_r)).trans (hBr1_card.symm ▸ hle)
  have hBr1_le_log : (Br1.card : ℝ) ≤ (Real.log (Fintype.card V)) ^ C :=
    hBr1_card.symm ▸ hle
  have hind_r : (inducedEdgeCount G Br : ℝ) ≤ (1 + c) * Br.card := hsp Br hBr_le_log
  have hind_r1 : (inducedEdgeCount G Br1 : ℝ) ≤ (1 + c) * Br1.card := hsp Br1 hBr1_le_log
  have hdeg_eq := two_mul_inducedEdgeCount_add_cutEdgeCount_eq_of_isRegularOfDegree hreg Br
  have hinc_edges : inducedEdgeCount G Br + cutEdgeCount G Br ≤ inducedEdgeCount G Br1 := by
    rw [inducedEdgeCount_def, cutEdgeCount_def, inducedEdgeCount_def]
    let E_in := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Br
    let E_cut := G.edgeFinset.filter fun e ↦ (∃ x ∈ e, x ∈ Br) ∧ (∃ y ∈ e, y ∉ Br)
    let E_all1 := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ Br1
    have hdisj : Disjoint E_in E_cut := Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      obtain ⟨_, h1⟩ := Finset.mem_filter.mp he1
      obtain ⟨_, _, y, hy, hyBr⟩ := Finset.mem_filter.mp he2
      exact hyBr (h1 y hy)
    have hunion_sub : E_in ∪ E_cut ⊆ E_all1 := fun e he ↦ by
      rcases Finset.mem_union.mp he with he1 | he2
      · obtain ⟨heG, h1⟩ := Finset.mem_filter.mp he1
        exact Finset.mem_filter.mpr ⟨heG, fun x hx ↦ hsub_r (h1 x hx)⟩
      · obtain ⟨heG, ⟨x, hxe, hxBr⟩, _⟩ := Finset.mem_filter.mp he2
        refine Finset.mem_filter.mpr ⟨heG, fun z hze ↦ ?_⟩
        induction e using Sym2.ind with
        | _ a b =>
          have hadj : G.Adj a b := G.mem_edgeFinset.mp heG
          simp only [Sym2.mem_iff] at hxe hze
          rcases hxe with rfl | rfl <;> rcases hze with rfl | rfl
          · exact hsub_r hxBr
          · exact hfin_r1.mem_toFinset.mpr
              (G.adj_mem_metricBall_succ (hfin_r.mem_toFinset.mp hxBr) hadj)
          · exact hfin_r1.mem_toFinset.mpr
              (G.adj_mem_metricBall_succ (hfin_r.mem_toFinset.mp hxBr) hadj.symm)
          · exact hsub_r hxBr
    calc E_in.card + E_cut.card
        = (E_in ∪ E_cut).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ E_all1.card := Finset.card_le_card hunion_sub
  have hdeg_real :
      2 * (inducedEdgeCount G Br : ℝ) + (cutEdgeCount G Br : ℝ) = (d : ℝ) * (Br.card : ℝ) := by
    exact_mod_cast hdeg_eq
  have hinc_real :
      (inducedEdgeCount G Br : ℝ) + (cutEdgeCount G Br : ℝ) ≤ (inducedEdgeCount G Br1 : ℝ) := by
    exact_mod_cast hinc_edges
  have hd_real : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hBr_nn : (0 : ℝ) ≤ Br.card := Nat.cast_nonneg _
  have hBr1_nn : (0 : ℝ) ≤ Br1.card := Nat.cast_nonneg _
  have hratio : ((17 : ℝ) / 10) * (1 + c) ≤ (d : ℝ) - 1 - c := by linarith
  have hmul_le : ((17 : ℝ) / 10) * (1 + c) * (Br.card : ℝ) ≤ (1 + c) * (Br1.card : ℝ) := by
    nlinarith
  have h1c_pos : (0 : ℝ) < 1 + c := by linarith
  have hBr_le_Br1 : ((17 : ℝ) / 10) * (Br.card : ℝ) ≤ (Br1.card : ℝ) := by
    nlinarith
  rwa [hBr_card, hBr1_card] at hBr_le_Br1

private lemma ball_ncard_ge_min_rpow {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {d : ℕ} (hd : 3 ≤ d) {c C : ℝ} (hc0 : 0 < c) (hc9 : c ≤ 1 / 9)
    (hcard3 : 3 ≤ Fintype.card V) (hreg : G.IsRegularOfDegree d) (hsp : HasLocalEdgeSparsity G c C)
    (v : V) (r : ℕ) :
    min ((Real.log (Fintype.card V)) ^ C) (((17 : ℝ) / 10) ^ r) ≤
      ((G.metricBall v r).ncard : ℝ) := by
  have hlog_ge_one : (1 : ℝ) ≤ Real.log (Fintype.card V) := by
    have h3 : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard3
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Fintype.card V) :=
        Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hpow_nn : 0 ≤ (Real.log (Fintype.card V)) ^ C :=
    Real.rpow_nonneg (by linarith) C
  induction r with
  | zero =>
    simp only [metricBall_zero, Set.ncard_singleton, Nat.cast_one, pow_zero]
    exact min_le_right _ _
  | succ r ih =>
    by_cases hgt : (Real.log (Fintype.card V)) ^ C < ((G.metricBall v (r + 1)).ncard : ℝ)
    · exact (min_le_left _ _).trans hgt.le
    · push Not at hgt
      have hstep := ball_ncard_step G hd hc0 hc9 hreg hsp v r hgt
      rcases le_total ((Real.log (Fintype.card V)) ^ C) (((17 : ℝ) / 10) ^ r) with hle1 | hle2
      · rw [min_eq_left hle1] at ih
        calc min ((Real.log (Fintype.card V)) ^ C) (((17 : ℝ) / 10) ^ (r + 1))
            ≤ (Real.log (Fintype.card V)) ^ C := min_le_left _ _
          _ ≤ (17 : ℝ) / 10 * (Real.log (Fintype.card V)) ^ C := by nlinarith
          _ ≤ (17 : ℝ) / 10 * ((G.metricBall v r).ncard : ℝ) := by nlinarith
          _ ≤ ((G.metricBall v (r + 1)).ncard : ℝ) := hstep
      · rw [min_eq_right hle2] at ih
        calc min ((Real.log (Fintype.card V)) ^ C) (((17 : ℝ) / 10) ^ (r + 1))
            ≤ ((17 : ℝ) / 10) ^ (r + 1) := min_le_right _ _
          _ = (17 : ℝ) / 10 * ((17 : ℝ) / 10) ^ r := by rw [pow_succ']
          _ ≤ (17 : ℝ) / 10 * ((G.metricBall v r).ncard : ℝ) := by nlinarith
          _ ≤ ((G.metricBall v (r + 1)).ncard : ℝ) := hstep

/-- **Repaired local vertex expansion**:
for `3 ≤ d`, `1 < λ`, `1 < C`, and `0 < c ≤ 1 / 9`, every `d`-regular graph `G` on sufficiently
many vertices `n` satisfying local edge sparsity `(P2)` has
`10 * λ * log n / (λ - 1)^2 ≤ |B(v, ⌊2 log log n⌋)|` for every vertex `v`. -/
theorem local_vertex_expansion_of_local_sparsity {d : ℕ} (hd : 3 ≤ d)
    {lam C c : ℝ} (hlam : 1 < lam) (hC : 1 < C) (hc0 : 0 < c) (hc9 : c ≤ 1 / 9) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
      N₀ ≤ Fintype.card V → G.IsRegularOfDegree d → HasLocalEdgeSparsity G c C →
      ∀ v : V,
        10 * lam * Real.log (Fintype.card V) / (lam - 1) ^ 2 ≤
          ((G.metricBall v ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊).ncard : ℝ) := by
  have hlam_pos : 0 < lam := by linarith
  have hlam1_pos : 0 < lam - 1 := sub_pos.mpr hlam
  have hcoeff_pos : 0 < 10 * lam / (lam - 1) ^ 2 := by positivity
  have hlog17 : (1 : ℝ) / 2 < Real.log ((17 : ℝ) / 10) := by
    have hexp : Real.exp 1 < ((17 : ℝ) / 10) ^ 2 := by
      linarith [Real.exp_one_lt_d9]
    have hlog2 : (1 : ℝ) < Real.log (((17 : ℝ) / 10) ^ 2) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (((17 : ℝ) / 10) ^ 2) := Real.log_lt_log (Real.exp_pos 1) hexp
    rw [Real.log_pow] at hlog2
    linarith
  let β : ℝ := 2 * Real.log ((17 : ℝ) / 10) - 1
  have hβ_pos : 0 < β := by dsimp only [β]; linarith
  have hlim1 : Filter.Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ)) ^ (C - 1))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hC)).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim2 : Filter.Tendsto (fun n : ℕ ↦ β * Real.log (Real.log (n : ℝ)))
      Filter.atTop Filter.atTop :=
    (Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hβ_pos
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop,
      10 * lam / (lam - 1) ^ 2 ≤ (Real.log (n : ℝ)) ^ (C - 1) :=
    Filter.tendsto_atTop.mp hlim1 (10 * lam / (lam - 1) ^ 2)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (10 * lam / (lam - 1) ^ 2) + Real.log ((17 : ℝ) / 10) ≤
        β * Real.log (Real.log (n : ℝ)) :=
    Filter.tendsto_atTop.mp hlim2 _
  have hev3 : ∀ᶠ n : ℕ in Filter.atTop, 16 ≤ n := Filter.eventually_ge_atTop 16
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))
  refine ⟨N₀, fun {V} _ G _ hn hreg hsp v ↦ ?_⟩
  obtain ⟨h1, h2, h16⟩ := hN₀ (Fintype.card V) hn
  set n : ℝ := (Fintype.card V : ℝ)
  have hn_ge16 : (16 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast h16
  have hlogn_gt1 : (1 : ℝ) < Real.log n := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log n := Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hlogn_pos : 0 < Real.log n := by linarith
  have hbound_C : 10 * lam * Real.log n / (lam - 1) ^ 2 ≤ (Real.log n) ^ C := by
    have hmul : (10 * lam / (lam - 1) ^ 2) * Real.log n ≤
        (Real.log n) ^ (C - 1) * Real.log n :=
      mul_le_mul_of_nonneg_right h1 hlogn_pos.le
    rw [Real.rpow_sub_one hlogn_pos.ne' C, div_mul_cancel₀ _ hlogn_pos.ne'] at hmul
    convert hmul using 1
    ring
  let r : ℕ := ⌊2 * Real.log (Real.log n)⌋₊
  have hr_gt : 2 * Real.log (Real.log n) - 1 < (r : ℝ) := Nat.sub_one_lt_floor _
  have h17_pos : (0 : ℝ) < 17 / 10 := by norm_num
  have htarget_pos : 0 < 10 * lam * Real.log n / (lam - 1) ^ 2 := by positivity
  have hbound_17 : 10 * lam * Real.log n / (lam - 1) ^ 2 ≤ ((17 : ℝ) / 10) ^ r := by
    have hlog_target : Real.log (10 * lam * Real.log n / (lam - 1) ^ 2) =
        Real.log (10 * lam / (lam - 1) ^ 2) + Real.log (Real.log n) := by
      rw [show 10 * lam * Real.log n / (lam - 1) ^ 2 =
        (10 * lam / (lam - 1) ^ 2) * Real.log n by ring]
      exact Real.log_mul hcoeff_pos.ne' hlogn_pos.ne'
    have h17_log_pos : 0 < Real.log ((17 : ℝ) / 10) := Real.log_pos (by norm_num)
    have hmul_r := mul_le_mul_of_nonneg_right hr_gt.le h17_log_pos.le
    have hmul_eq : β * Real.log (Real.log n) - Real.log ((17 : ℝ) / 10) + Real.log (Real.log n) =
        (2 * Real.log (Real.log n) - 1) * Real.log ((17 : ℝ) / 10) := by
      dsimp only [β]; ring
    have hlog_le : Real.log (10 * lam * Real.log n / (lam - 1) ^ 2) ≤
        (r : ℝ) * Real.log ((17 : ℝ) / 10) := by
      linarith [hlog_target, h2, hmul_eq, hmul_r]
    calc 10 * lam * Real.log n / (lam - 1) ^ 2
        = Real.exp (Real.log (10 * lam * Real.log n / (lam - 1) ^ 2)) :=
            (Real.exp_log htarget_pos).symm
      _ ≤ Real.exp ((r : ℝ) * Real.log ((17 : ℝ) / 10)) := Real.exp_le_exp.mpr hlog_le
      _ = ((17 : ℝ) / 10) ^ r := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos h17_pos, mul_comm]
  exact (le_min hbound_C hbound_17).trans
    (ball_ncard_ge_min_rpow G hd hc0 hc9 (by omega) hreg hsp v r)

end RepairedBallGrowth

end Papers.arxiv_2408_04599
