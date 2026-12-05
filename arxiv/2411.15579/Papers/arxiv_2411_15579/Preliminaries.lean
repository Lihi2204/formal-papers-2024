module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Gao, Xizhi Liu, Jie Ma, Oleg Pikhurko,
   "Phase Transition of Degenerate Turán Problems in \(p\)-Norms", arXiv:2411.15579,
   https://arxiv.org/abs/2411.15579, DOI: https://doi.org/10.1137/25m1738401. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2411_15579.Defs

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic

/-!
# Preliminaries for $p$-Norm Degenerate Turán Problems

This module formalizes the preliminary inequalities, induced-subtype hypergraph bridges, random
subset sampling, balanced $r$-partite subhypergraph extraction, and semibipartite Turán reduction
from Section 1 and Section 2 of
`arXiv:2411.15579`, proved under standard Lean axioms inside `namespace Papers.arxiv_2411_15579`.

## Main declarations

- `induceSubtype`, `card_edges_induceSubtype`, `degree_induceSubtype`, `degreePower_induceSubtype`,
  `maxDegree_induceSubtype`, `induceSubtype_embeds`: induced subhypergraph on `↥W` as a genuine
  `#W`-vertex `UniformHypergraph`.
- `fact_inequality_p_sum`, `fact_power_mean`, `fact_minkowski`, `fact_minkowski_two`,
  `fact_p_q_norm_upper`, `coro_p_q_norm_holder`, `turan_number_p_lower_bound`,
  `fact_r_gp_p_norm_lower_bound`: analytic and degree-moment bounds from Sections 1 and 2.
- `prop_random_sample_exact`, `prop_random_sample`: exact and asymptotic random vertex-subset
  sampling bounds.
- `prop_r_partite_subgp_p_norm_exact`, `prop_r_partite_subgp_p_norm_sharp`,
  `prop_r_partite_subgp_p_norm`, `bipartite_p_norm_turan_ge_two_mul`,
  `graph_bipartite_p_norm_turan_ge_two_mul`: balanced $r$-partite subhypergraph $p$-norm lower
  bounds.
- `prop_hypergraph_kst_zaran_b`, `prop_hypergraph_kst_zaran_b_all`: semibipartite Turán upper bound
  from ordinary Turán asymptotics.

## Source correspondence

- `arXiv-version.tex`:
  - `\label{FACT:r-gp-p-norm-lower-bound}` (`lines 241–248`): `fact_r_gp_p_norm_lower_bound`.
  - `\label{FACT:inequality-p-sum}` (`lines 433–441`): `fact_inequality_p_sum`.
  - `\label{FACT:Holder}` (`lines 444–451`): `fact_power_mean`.
  - `\label{FACT:Minkowski}` (`lines 453–466`): `fact_minkowski`, `fact_minkowski_two`.
  - `\label{FACT:p-q-norm-upper}` (`lines 478–490`): `fact_p_q_norm_upper`.
  - `\label{CORO:p-q-norm-Holder}`, `\label{equ:Turan-number-p-lower-bound}` (`lines 494–507`):
    `coro_p_q_norm_holder`, `turan_number_p_lower_bound`.
  - `\label{PROP:random-sample}` (`lines 512–541`): `prop_random_sample_exact`,
    `prop_random_sample`.
  - `\label{PROP:r-partite-subgp-p-norm}`, `\label{equ:Zaran-vs-Turan}` (`lines 555–584`):
    `prop_r_partite_subgp_p_norm_exact`, `prop_r_partite_subgp_p_norm_sharp`,
    `prop_r_partite_subgp_p_norm`, `bipartite_p_norm_turan_ge_two_mul`,
    `graph_bipartite_p_norm_turan_ge_two_mul`.
  - `\label{PROP:hypergraph-KST-Zaran-b}` (`lines 600–640`): `prop_hypergraph_kst_zaran_b`,
    `prop_hypergraph_kst_zaran_b_all`.

## Formalization Notes

In `PROP:r-partite-subgp-p-norm`, the exact product of balanced part sizes satisfies
`(∏ i, #(P i)) / n.choose r ≥ r! / r^r` for every `n ≥ r`, so `prop_r_partite_subgp_p_norm_sharp`
and `bipartite_p_norm_turan_ge_two_mul` hold without any `- o(1)` loss; in the additive `- ε`
formulation `prop_r_partite_subgp_p_norm`, `ε ≤ r! / r^r` guards nonnegativity of the base of real
exponentiation `· ^ p`.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset TauCeti
open scoped SimpleGraph

/-! ### Induced subhypergraphs on vertex subtypes -/

section InduceSubtype

private lemma map_subtype_subset {V : Type*} {W : Finset V} (e' : Finset ↥W) :
    e'.map (Function.Embedding.subtype (· ∈ W)) ⊆ W := by
  intro v hv
  rcases mem_map.mp hv with ⟨u, _, rfl⟩
  exact u.2

variable {r : ℕ} {V : Type*} [DecidableEq V]

private lemma map_subtype_subtype {W e : Finset V} (heW : e ⊆ W) :
    (e.subtype (· ∈ W)).map (Function.Embedding.subtype (· ∈ W)) = e := by
  ext v
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists, exists_and_left,
    exists_prop, exists_eq_right_right]
  exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, heW hv⟩⟩

private lemma subtype_map_subtype {W : Finset V} (e' : Finset ↥W) :
    (e'.map (Function.Embedding.subtype (· ∈ W))).subtype (· ∈ W) = e' := by
  ext u
  simp

/-- The induced subhypergraph $\mathcal{G}[W]$ realized on the `#W`-element subtype `↥W`, whose
hyperedges are `e.subtype (· ∈ W)` for `e ∈ G.edges` with `e ⊆ W`. -/
def induceSubtype (G : UniformHypergraph r V) (W : Finset V) : UniformHypergraph r ↥W where
  edges := (G.induce W).edges.image (Finset.subtype (· ∈ W))
  edge_card := by
    intro e' he'
    rcases mem_image.mp he' with ⟨e, he, rfl⟩
    rcases UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heG, heW⟩
    have hcard : #(e.subtype (· ∈ W)) = #((e.subtype (· ∈ W)).map (Function.Embedding.subtype _)) :=
      (card_map _).symm
    rw [hcard, map_subtype_subtype heW, G.edge_card e heG]

lemma induceSubtype_def (G : UniformHypergraph r V) (W : Finset V) :
    induceSubtype G W =
      ⟨(G.induce W).edges.image (Finset.subtype (· ∈ W)), fun e' he' ↦ by
        rcases mem_image.mp he' with ⟨e, he, rfl⟩
        rcases UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heG, heW⟩
        have hcard :
            #(e.subtype (· ∈ W)) = #((e.subtype (· ∈ W)).map (Function.Embedding.subtype _)) :=
          (card_map _).symm
        rw [hcard, map_subtype_subtype heW, G.edge_card e heG]⟩ := by rfl

lemma edges_induceSubtype (G : UniformHypergraph r V) (W : Finset V) :
    (induceSubtype G W).edges = (G.induce W).edges.image (Finset.subtype (· ∈ W)) := by rfl

@[simp]
lemma mem_edges_induceSubtype_iff {G : UniformHypergraph r V} {W : Finset V} {e' : Finset ↥W} :
    e' ∈ (induceSubtype G W).edges ↔
      e'.map (Function.Embedding.subtype (· ∈ W)) ∈ G.edges := by
  rw [edges_induceSubtype, mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases UniformHypergraph.mem_induce_edges_iff.mp he with ⟨heG, heW⟩
    rwa [map_subtype_subtype heW]
  · intro hmem
    refine ⟨e'.map (Function.Embedding.subtype (· ∈ W)),
      UniformHypergraph.mem_induce_edges_iff.mpr ⟨hmem, map_subtype_subset e'⟩,
      subtype_map_subtype e'⟩

/-- The hyperedge count of `induceSubtype G W` equals `#(G.induce W).edges`. -/
@[simp]
theorem card_edges_induceSubtype (G : UniformHypergraph r V) (W : Finset V) :
    #(induceSubtype G W).edges = #(G.induce W).edges := by
  rw [edges_induceSubtype]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  have he₁W := (UniformHypergraph.mem_induce_edges_iff.mp he₁).2
  have he₂W := (UniformHypergraph.mem_induce_edges_iff.mp he₂).2
  rw [← map_subtype_subtype he₁W, ← map_subtype_subtype he₂W, hEq]

/-- Vertex degrees in `induceSubtype G W` coincide with vertex degrees in `G.induce W`. -/
@[simp]
theorem degree_induceSubtype (G : UniformHypergraph r V) (W : Finset V) (u : ↥W) :
    (induceSubtype G W).degree u = (G.induce W).degree u.1 := by
  rw [UniformHypergraph.degree_def, UniformHypergraph.degree_def]
  refine card_bij' (fun e' _ ↦ e'.map (Function.Embedding.subtype (· ∈ W)))
    (fun e _ ↦ e.subtype (· ∈ W)) ?_ ?_ (fun e' _ ↦ subtype_map_subtype e') ?_
  · intro e' he'
    rcases UniformHypergraph.mem_incEdges_iff.mp he' with ⟨he'H, hue'⟩
    exact UniformHypergraph.mem_incEdges_iff.mpr
      ⟨UniformHypergraph.mem_induce_edges_iff.mpr
        ⟨mem_edges_induceSubtype_iff.mp he'H, map_subtype_subset e'⟩,
        mem_map.mpr ⟨u, hue', rfl⟩⟩
  · intro e he
    rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hue⟩
    rcases UniformHypergraph.mem_induce_edges_iff.mp heH with ⟨heG, heW⟩
    refine UniformHypergraph.mem_incEdges_iff.mpr ⟨?_, mem_subtype.mpr hue⟩
    rw [mem_edges_induceSubtype_iff, map_subtype_subtype heW]
    exact heG
  · intro e he
    exact map_subtype_subtype (UniformHypergraph.mem_induce_edges_iff.mp
      (UniformHypergraph.mem_incEdges_iff.mp he).1).2

private lemma degree_induce_eq_zero_of_notMem {G : UniformHypergraph r V} {W : Finset V} {v : V}
    (hv : v ∉ W) : (G.induce W).degree v = 0 := by
  rw [UniformHypergraph.degree_def, card_eq_zero, eq_empty_iff_forall_notMem]
  intro e he
  rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hve⟩
  exact hv ((UniformHypergraph.mem_induce_edges_iff.mp heH).2 hve)

/-- The degree `p`-power of `induceSubtype G W` equals `∑ v ∈ W, ((G.induce W).degree v : ℝ) ^ p`.
-/
theorem degreePower_induceSubtype_eq_sum (G : UniformHypergraph r V) (W : Finset V) (p : ℝ) :
    (induceSubtype G W).degreePower p = ∑ v ∈ W, ((G.induce W).degree v : ℝ) ^ p := by
  rw [UniformHypergraph.degreePower_def]
  simp only [degree_induceSubtype]
  exact sum_coe_sort W (fun v ↦ ((G.induce W).degree v : ℝ) ^ p)

/-- For `0 < p`, `(G.induce W).degreePower p` sums only over vertices in `W`. -/
theorem degreePower_induce [Fintype V] (G : UniformHypergraph r V) (W : Finset V) {p : ℝ}
    (hp : 0 < p) :
    (G.induce W).degreePower p = ∑ v ∈ W, ((G.induce W).degree v : ℝ) ^ p := by
  rw [UniformHypergraph.degreePower_def, ← sum_subset (subset_univ W)]
  intro v _ hvW
  rw [degree_induce_eq_zero_of_notMem hvW, Nat.cast_zero, Real.zero_rpow hp.ne']

/-- For `0 < p`, `(induceSubtype G W).degreePower p = (G.induce W).degreePower p`. -/
theorem degreePower_induceSubtype [Fintype V] (G : UniformHypergraph r V) (W : Finset V) {p : ℝ}
    (hp : 0 < p) :
    (induceSubtype G W).degreePower p = (G.induce W).degreePower p := by
  rw [degreePower_induceSubtype_eq_sum, degreePower_induce G W hp]

/-- On a nonempty vertex subset `W`, `induceSubtype G W` and `G.induce W` have the same maximum
degree. -/
theorem maxDegree_induceSubtype [Fintype V] [Nonempty V] (G : UniformHypergraph r V) (W : Finset V)
    [Nonempty ↥W] :
    (induceSubtype G W).maxDegree = (G.induce W).maxDegree := by
  refine le_antisymm ?_ ?_
  · refine UniformHypergraph.maxDegree_le_of_forall_degree_le fun u ↦ ?_
    rw [degree_induceSubtype]
    exact (G.induce W).degree_le_maxDegree u.1
  · refine UniformHypergraph.maxDegree_le_of_forall_degree_le fun v ↦ ?_
    by_cases hv : v ∈ W
    · rw [← degree_induceSubtype G W ⟨v, hv⟩]
      exact (induceSubtype G W).degree_le_maxDegree ⟨v, hv⟩
    · rw [degree_induce_eq_zero_of_notMem hv]
      exact Nat.zero_le _

/-- `induceSubtype G W` embeds into `G` via `Subtype.val`. -/
theorem induceSubtype_embeds (G : UniformHypergraph r V) (W : Finset V) :
    (induceSubtype G W).Embeds G := by
  refine UniformHypergraph.embeds_iff.mpr ⟨Subtype.val,
    UniformHypergraph.isEmbed_iff.mpr ⟨Subtype.val_injective,
      UniformHypergraph.isHom_iff.mpr fun e' he' ↦ ?_⟩⟩
  simpa [map_eq_image] using mem_edges_induceSubtype_iff.mp he'

/-- If `G` is `ℱ`-free, then `induceSubtype G W` is `ℱ`-free. -/
theorem isFree_induceSubtype {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {G : UniformHypergraph r V} (hG : G.IsFree ℱ) (W : Finset V) :
    (induceSubtype G W).IsFree ℱ := by
  rw [UniformHypergraph.isFree_iff] at hG ⊢
  intro F hF hemb
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  rcases UniformHypergraph.embeds_iff.mp (induceSubtype_embeds G W) with ⟨g, hg⟩
  exact hG F hF (hg.comp hf).embeds

end InduceSubtype

/-! ### Preliminary inequalities and Turán $p$-norm lower bounds (Sections 1 & 2) -/

section PrelimInequalities

/-- Elementary two-term `p`-sum comparison (`arXiv-version.tex`):
for `1 ≤ p` and `0 ≤ y ≤ x`, `(x + y) / 2 ≤ x` and `x ≤ (x ^ p + y ^ p) ^ (1 / p)`. -/
theorem fact_inequality_p_sum {p x y : ℝ} (hp : 1 ≤ p) (hy : 0 ≤ y) (hyx : y ≤ x) :
    (x + y) / 2 ≤ x ∧ x ≤ (x ^ p + y ^ p) ^ (1 / p) :=
  ⟨by linarith, Real.le_rpow_add_rpow_left (hy.trans hyx) hy (zero_lt_one.trans_le hp)⟩

/-- Power-mean inequality on a nonempty finite index set (`arXiv-version.tex`): for `0 < q ≤ p`
and `0 ≤ x i` on `s`,
`((∑ i ∈ s, x i ^ q) / #s) ^ (1 / q) ≤ ((∑ i ∈ s, x i ^ p) / #s) ^ (1 / p)`. -/
theorem fact_power_mean {ι : Type*} {s : Finset ι} (hs : s.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    ((∑ i ∈ s, x i ^ q) / (#s : ℝ)) ^ (1 / q) ≤
      ((∑ i ∈ s, x i ^ p) / (#s : ℝ)) ^ (1 / p) :=
  Finset.rpow_sum_div_card_le hs hx hq hqp

/-- Minkowski's inequality on a finite set (`arXiv-version.tex`). -/
theorem fact_minkowski {ι : Type*} (s : Finset ι) (x y : ι → ℝ) {p : ℝ} (hp : 1 ≤ p) :
    (∑ i ∈ s, |x i + y i| ^ p) ^ (1 / p) ≤
      (∑ i ∈ s, |x i| ^ p) ^ (1 / p) + (∑ i ∈ s, |y i| ^ p) ^ (1 / p) :=
  Finset.rpow_sum_abs_add_le s x y hp

/-- Two-scalar specialization `(x ^ p + y ^ p) ^ (1 / p) ≤ x + y` of Minkowski's inequality
(`arXiv-version.tex`). -/
theorem fact_minkowski_two {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 1 ≤ p) :
    (x ^ p + y ^ p) ^ (1 / p) ≤ x + y :=
  Real.rpow_add_rpow_le_self hx hy hp

/-- Upper bounds on `‖H‖_p` in terms of `‖H‖_q`, `Δ(H)`, and `|V|` (`arXiv-version.tex`). -/
theorem fact_p_q_norm_upper {r : ℕ} (hr : 1 ≤ r) {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (H : UniformHypergraph r V) {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    H.degreePower p ≤ H.degreePower q * (H.maxDegree : ℝ) ^ (p - q) ∧
      H.degreePower p ≤
        H.degreePower q * (Fintype.card V : ℝ) ^ (((r : ℝ) - 1) * (p - q)) :=
  ⟨H.degreePower_le_mul_maxDegree_rpow hq hqp, H.degreePower_le_mul_card_rpow hr hq hqp⟩

/-- Power-mean comparison between `‖H‖_q` and `‖H‖_p` (`arXiv-version.tex`). -/
theorem coro_p_q_norm_holder {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (H : UniformHypergraph r V) (hV : 0 < Fintype.card V) {q p : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    (H.degreePower q / (Fintype.card V : ℝ)) ^ (1 / q) ≤
        (H.degreePower p / (Fintype.card V : ℝ)) ^ (1 / p) ∧
      (Fintype.card V : ℝ) * (H.degreePower q / (Fintype.card V : ℝ)) ^ (p / q) ≤
        H.degreePower p := by
  have hp : 0 < p := hq.trans_le hqp
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr hV
  have h1 := H.degreePower_powerMean hV hq hqp
  refine ⟨h1, ?_⟩
  have hq_nn : 0 ≤ H.degreePower q / (Fintype.card V : ℝ) :=
    div_nonneg (H.degreePower_nonneg q) hn_pos.le
  have hp_nn : 0 ≤ H.degreePower p / (Fintype.card V : ℝ) :=
    div_nonneg (H.degreePower_nonneg p) hn_pos.le
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hq_nn _) h1 hp.le
  rw [← Real.rpow_mul hq_nn, one_div_mul_eq_div, ← Real.rpow_mul hp_nn,
    one_div_mul_cancel hp.ne', Real.rpow_one] at hpow
  exact (le_div_iff₀' hn_pos).mp hpow

private lemma empty_not_isFree_imp_freeHypergraphs_empty {r n : ℕ}
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hne : ¬ (UniformHypergraph.empty r (Fin n)).IsFree ℱ) :
    UniformHypergraph.freeHypergraphs r ℱ n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro H hH
  rw [UniformHypergraph.mem_freeHypergraphs_iff, UniformHypergraph.isFree_iff] at hH
  apply hne
  rw [UniformHypergraph.isFree_iff]
  intro G hG hemb
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
  refine hH G hG (UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr
    ⟨(UniformHypergraph.isEmbed_iff.mp hf).1, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  have himg := (UniformHypergraph.isEmbed_iff.mp hf).2.image_mem he
  simp at himg

/-- Convexity lower bound `n * (r * ex(n, ℱ) / n) ^ p ≤ ex_p(n, ℱ)` (`arXiv-version.tex`). -/
theorem turan_number_p_lower_bound {r : ℕ} {p : ℝ} (hp : 1 ≤ p) (n : ℕ)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))} :
    (n : ℝ) * ((r : ℝ) * (UniformHypergraph.turanNumber r ℱ n : ℝ) / (n : ℝ)) ^ p ≤
      UniformHypergraph.pNormTuranNumber r ℱ n p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa using UniformHypergraph.pNormTuranNumber_nonneg r ℱ 0 p
  · by_cases hempty : (UniformHypergraph.empty r (Fin n)).IsFree ℱ
    · rcases UniformHypergraph.exists_isFree_card_edges_eq_turanNumber hempty with
        ⟨H, hH, hcard⟩
      have hV : 0 < Fintype.card (Fin n) := by simpa using hn
      have h2 := (coro_p_q_norm_holder H hV zero_lt_one hp).2
      rw [Fintype.card_fin, H.degreePower_one, hcard, div_one] at h2
      exact h2.trans (UniformHypergraph.degreePower_le_pNormTuranNumber hH p)
    · have hemp := empty_not_isFree_imp_freeHypergraphs_empty hempty
      have hp_pos : 0 < p := zero_lt_one.trans_le hp
      rw [UniformHypergraph.turanNumber_def, hemp, Finset.sup_empty, Nat.bot_eq_zero,
        Nat.cast_zero, mul_zero, zero_div, Real.zero_rpow hp_pos.ne', mul_zero]
      exact UniformHypergraph.pNormTuranNumber_nonneg r ℱ n p

/-- Two general lower bounds on `ex_p(n, F)` for an `r`-partite `r`-uniform hypergraph `F`
(`arXiv-version.tex`): the convexity bound in terms of
`ex(n, F)` and the star-like construction `S^r(n, τ_ind(F) - 1)`. -/
theorem fact_r_gp_p_norm_lower_bound {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : 1 ≤ p) (n : ℕ)
    {V : Type*} [Fintype V] [DecidableEq V] {F : UniformHypergraph r V}
    (hpart : F.IsPartite) :
    max ((n : ℝ) * ((r : ℝ) * (F.singleTuranNumber n : ℝ) / (n : ℝ)) ^ p)
        (((F.indepCoverNum - 1 : ℕ) : ℝ) *
          ((n - (F.indepCoverNum - 1)).choose (r - 1) : ℝ) ^ p) ≤
      UniformHypergraph.pNormTuranNumber r (UniformHypergraph.singletonFamily F) n p := by
  have hr1 : 1 ≤ r := by omega
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  refine max_le ?_ ?_
  · rw [F.singleTuranNumber_def]
    exact turan_number_p_lower_bound hp n
  · by_cases hne : F.edges.Nonempty
    · have hind_pos : 1 ≤ F.indepCoverNum := by
        rcases UniformHypergraph.isPartite_iff.mp hpart with ⟨col, hcol⟩
        let S₀ : Finset V := univ.filter fun v ↦ col v = ⟨0, hr1⟩
        have hS₀ : ∀ e ∈ F.edges, #(e ∩ S₀) = 1 := by
          intro e he
          have himg : e.image col = univ := by
            apply eq_univ_of_card
            rw [card_image_of_injOn (hcol e he), F.edge_card e he, Fintype.card_fin]
          rcases mem_image.mp (himg ▸ mem_univ (⟨0, hr1⟩ : Fin r)) with ⟨u, hue, hcu⟩
          rw [card_eq_one]
          refine ⟨u, eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hue, mem_filter.mpr
            ⟨mem_univ u, hcu⟩⟩, fun v hv ↦ ?_⟩⟩
          rcases mem_inter.mp hv with ⟨hve, hvS⟩
          exact hcol e he hve hue ((mem_filter.mp hvS).2.trans hcu.symm)
        have hset_ne : ((fun S : Finset V ↦ #S) ''
            {S : Finset V | ∀ e ∈ F.edges, #(e ∩ S) = 1}).Nonempty := ⟨#S₀, S₀, hS₀, rfl⟩
        rw [UniformHypergraph.indepCoverNum_def]
        rcases Nat.sInf_mem hset_ne with ⟨S, hS, hEq⟩
        rw [← hEq]
        rcases hne with ⟨e₀, he₀⟩
        rcases card_eq_one.mp (hS e₀ he₀) with ⟨w, hw⟩
        exact card_pos.mpr ⟨w, (mem_inter.mp (hw ▸ mem_singleton_self w)).2⟩
      let t := F.indepCoverNum - 1
      have ht_lt : t < F.indepCoverNum := by omega
      by_cases htn : t ≤ n
      · have hfree : (UniformHypergraph.starLikeHypergraph r n t).IsFree
            (UniformHypergraph.singletonFamily F) :=
          UniformHypergraph.isFree_singletonFamily_iff.mpr
            (UniformHypergraph.isFree_starLikeHypergraph ht_lt)
        exact (UniformHypergraph.degreePower_starLikeHypergraph_ge hr1 htn p).trans
          (UniformHypergraph.degreePower_le_pNormTuranNumber hfree p)
      · have hsub : n - t = 0 := by omega
        have hchoose : (0 : ℕ).choose (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hsub, hchoose, Nat.cast_zero, Real.zero_rpow hp0.ne', mul_zero]
        exact UniformHypergraph.pNormTuranNumber_nonneg _ _ _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have h0 : F.indepCoverNum = 0 := Nat.eq_zero_of_le_zero <|
        (UniformHypergraph.indepCoverNum_le_of_forall_card_inter (S := ∅)
          fun e he ↦ absurd he (hne ▸ notMem_empty e)).trans_eq card_empty
      rw [h0, Nat.zero_sub, Nat.cast_zero, zero_mul]
      exact UniformHypergraph.pNormTuranNumber_nonneg _ _ _ _

end PrelimInequalities

/-! ### Random subset sampling (`PROP:random-sample`) -/

section RandomSample

private lemma link_induce_card_le_degree_induce {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : UniformHypergraph r V) {U W : Finset V} {v : V} (hv : v ∈ U) :
    #((hypergraphLink G v).induce W).edges ≤ (G.induce (U ∪ W)).degree v := by
  rw [UniformHypergraph.degree_def]
  have hinj : Set.InjOn (insert v) (((hypergraphLink G v).induce W).edges : Set (Finset V)) := by
    intro S₁ hS₁ S₂ hS₂ hEq
    have hv₁ : v ∉ S₁ :=
      (mem_edges_hypergraphLink_iff.mp (UniformHypergraph.mem_induce_edges_iff.mp hS₁).1).2.1
    have hv₂ : v ∉ S₂ :=
      (mem_edges_hypergraphLink_iff.mp (UniformHypergraph.mem_induce_edges_iff.mp hS₂).1).2.1
    rw [← erase_insert hv₁, ← erase_insert hv₂, hEq]
  have hsub : (((hypergraphLink G v).induce W).edges.image (insert v)) ⊆
      (G.induce (U ∪ W)).incEdges v := by
    intro e he
    rcases mem_image.mp he with ⟨S, hS, rfl⟩
    rcases UniformHypergraph.mem_induce_edges_iff.mp hS with ⟨hSlink, hSW⟩
    rcases mem_edges_hypergraphLink_iff.mp hSlink with ⟨_, _, hmemG⟩
    refine UniformHypergraph.mem_incEdges_iff.mpr
      ⟨UniformHypergraph.mem_induce_edges_iff.mpr ⟨hmemG, ?_⟩, mem_insert_self v S⟩
    exact insert_subset (mem_union_left W hv) (hSW.trans subset_union_right)
  calc #((hypergraphLink G v).induce W).edges
      = #(((hypergraphLink G v).induce W).edges.image (insert v)) :=
        (card_image_of_injOn hinj).symm
    _ ≤ #((G.induce (U ∪ W)).incEdges v) := card_le_card hsub

private lemma random_sample_from_subset_exact {r : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {V : Type*} [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (U S : Finset V)
    {m : ℕ} (hm : m ≤ #S) :
    ∃ W : Finset V, W ⊆ S ∧ #W = m ∧
      (((m.choose (r - 1) : ℝ) / ((#S).choose (r - 1) : ℝ)) ^ p) *
          (∑ v ∈ U, (#((hypergraphLink G v).induce S).edges : ℝ) ^ p) ≤
        ∑ v ∈ U, ((G.induce (U ∪ W)).degree v : ℝ) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hne : (S.powersetCard m).Nonempty := by
    rw [← card_pos, card_powersetCard]
    exact Nat.choose_pos hm
  by_cases hkm : r - 1 ≤ m
  · have hkS : r - 1 ≤ #S := hkm.trans hm
    have hcardS_pos : (0 : ℝ) < (#(S.powersetCard m) : ℝ) := Nat.cast_pos.mpr hne.card_pos
    have hchooseS_pos : (0 : ℝ) < ((#S).choose (r - 1) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hkS)
    have hper_v : ∀ v ∈ U,
        (((m.choose (r - 1) : ℝ) / ((#S).choose (r - 1) : ℝ)) ^ p) *
            (#((hypergraphLink G v).induce S).edges : ℝ) ^ p ≤
          (∑ W ∈ S.powersetCard m, ((G.induce (U ∪ W)).degree v : ℝ) ^ p) /
            (#(S.powersetCard m) : ℝ) := by
      intro v hv
      let f : Finset V → ℝ := fun W ↦ (#((hypergraphLink G v).induce W).edges : ℝ)
      have hsum_f : ∑ W ∈ S.powersetCard m, f W =
          (#((hypergraphLink G v).induce S).edges : ℝ) *
            ((#S - (r - 1)).choose (m - (r - 1)) : ℝ) := by
        dsimp only [f]
        exact_mod_cast (hypergraphLink G v).sum_card_edges_induce_powersetCard S hkm hm
      have hident_nat : (#S).choose (r - 1) * (#S - (r - 1)).choose (m - (r - 1)) =
          (#S).choose m * m.choose (r - 1) := (Nat.choose_mul (n := #S) hkm).symm
      have hident : ((#S - (r - 1)).choose (m - (r - 1)) : ℝ) / ((#S).choose m : ℝ) =
          (m.choose (r - 1) : ℝ) / ((#S).choose (r - 1) : ℝ) := by
        have hcm_pos : (0 : ℝ) < ((#S).choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hm)
        rw [div_eq_div_iff hcm_pos.ne' hchooseS_pos.ne']
        have hcast : ((#S).choose (r - 1) : ℝ) * ((#S - (r - 1)).choose (m - (r - 1)) : ℝ) =
            ((#S).choose m : ℝ) * (m.choose (r - 1) : ℝ) := by exact_mod_cast hident_nat
        linarith
      have havg : (∑ W ∈ S.powersetCard m, f W ^ (1 : ℝ)) / (#(S.powersetCard m) : ℝ) =
          ((m.choose (r - 1) : ℝ) / ((#S).choose (r - 1) : ℝ)) *
            (#((hypergraphLink G v).induce S).edges : ℝ) := by
        simp only [Real.rpow_one]
        rw [hsum_f, card_powersetCard, mul_div_assoc, hident, mul_comm]
      have hf_nn : ∀ W ∈ S.powersetCard m, 0 ≤ f W := fun _ _ ↦ Nat.cast_nonneg _
      have hpm := Finset.rpow_sum_div_card_le (x := f) hne hf_nn zero_lt_one hp
      have hnn1 : 0 ≤ (∑ W ∈ S.powersetCard m, f W ^ (1 : ℝ)) / (#(S.powersetCard m) : ℝ) :=
        div_nonneg (sum_nonneg fun W hW ↦ Real.rpow_nonneg (hf_nn W hW) _) hcardS_pos.le
      have hnn_p : 0 ≤ (∑ W ∈ S.powersetCard m, f W ^ p) / (#(S.powersetCard m) : ℝ) :=
        div_nonneg (sum_nonneg fun W hW ↦ Real.rpow_nonneg (hf_nn W hW) _) hcardS_pos.le
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn1 _) hpm hp0.le
      rw [div_one, Real.rpow_one, ← Real.rpow_mul hnn_p, one_div_mul_cancel hp0.ne',
        Real.rpow_one, havg,
        Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)]
        at hpow
      refine hpow.trans (div_le_div_of_nonneg_right (sum_le_sum fun W _ ↦ ?_) hcardS_pos.le)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (link_induce_card_le_degree_induce G hv)) hp0.le
    have hsum_all :
        (((m.choose (r - 1) : ℝ) / ((#S).choose (r - 1) : ℝ)) ^ p) *
            (∑ v ∈ U, (#((hypergraphLink G v).induce S).edges : ℝ) ^ p) ≤
          (∑ W ∈ S.powersetCard m, ∑ v ∈ U, ((G.induce (U ∪ W)).degree v : ℝ) ^ p) /
            (#(S.powersetCard m) : ℝ) := by
      rw [mul_sum]
      refine (sum_le_sum hper_v).trans_eq ?_
      rw [← sum_div, sum_comm]
    have hmul_le :
        (#(S.powersetCard m) : ℝ) *
            ((((m.choose (r - 1) : ℝ) / ((#S).choose (r - 1) : ℝ)) ^ p) *
              (∑ v ∈ U, (#((hypergraphLink G v).induce S).edges : ℝ) ^ p)) ≤
          ∑ W ∈ S.powersetCard m, ∑ v ∈ U, ((G.induce (U ∪ W)).degree v : ℝ) ^ p := by
      have := (le_div_iff₀' hcardS_pos).mp hsum_all
      linarith
    have hconst_sum :
        ∑ _W ∈ S.powersetCard m,
            ((((m.choose (r - 1) : ℝ) / ((#S).choose (r - 1) : ℝ)) ^ p) *
              (∑ v ∈ U, (#((hypergraphLink G v).induce S).edges : ℝ) ^ p)) ≤
          ∑ W ∈ S.powersetCard m, ∑ v ∈ U, ((G.induce (U ∪ W)).degree v : ℝ) ^ p := by
      simpa [sum_const, nsmul_eq_mul] using hmul_le
    rcases exists_le_of_sum_le hne hconst_sum with ⟨W, hW, hW_le⟩
    rcases mem_powersetCard.mp hW with ⟨hWS, hWcard⟩
    exact ⟨W, hWS, hWcard, hW_le⟩
  · rcases hne with ⟨W, hW⟩
    rcases mem_powersetCard.mp hW with ⟨hWS, hWcard⟩
    refine ⟨W, hWS, hWcard, ?_⟩
    have h0 : m.choose (r - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [h0, Nat.cast_zero, zero_div, Real.zero_rpow hp0.ne', zero_mul]
    exact sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p

/-- Exact binomial-ratio version of random vertex-subset sampling (`arXiv-version.tex`): for `1
≤ p`, `G : UniformHypergraph r V`, `U : Finset V`, and
`m ≤ Fintype.card V`, there exists an `m`-subset `W` of `V` with
`((m.choose (r - 1) / |V|.choose (r - 1)) ^ p) * ∑ v ∈ U, d_G(v) ^ p ≤
  ∑ v ∈ U, d_{G[U ∪ W]}(v) ^ p`. -/
theorem prop_random_sample_exact {r : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {V : Type*} [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (U : Finset V)
    {m : ℕ} (hm : m ≤ Fintype.card V) :
    ∃ W : Finset V, #W = m ∧
      (((m.choose (r - 1) : ℝ) / ((Fintype.card V).choose (r - 1) : ℝ)) ^ p) *
          (∑ v ∈ U, (G.degree v : ℝ) ^ p) ≤
        ∑ v ∈ U, ((G.induce (U ∪ W)).degree v : ℝ) ^ p := by
  have hm' : m ≤ #(univ : Finset V) := by simpa using hm
  rcases random_sample_from_subset_exact hp G U univ hm' with ⟨W, -, hWcard, hW⟩
  refine ⟨W, hWcard, ?_⟩
  simpa only [card_univ, UniformHypergraph.induce_univ, card_edges_hypergraphLink_eq_degree] using
    hW

private lemma choose_ratio_ge_sub_div_pow {k m n : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) :
    (1 - (k : ℝ) / (m : ℝ)) ^ k * ((m : ℝ) / (n : ℝ)) ^ k ≤
      (m.choose k : ℝ) / (n.choose k : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (hk.trans_le hkm)
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr ((hk.trans_le hkm).trans_le hmn)
    have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hprod_m : (k.factorial : ℝ) * (m.choose k : ℝ) = ∏ i ∈ range k, ((m - i : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hprod_n : (k.factorial : ℝ) * (n.choose k : ℝ) = ∏ i ∈ range k, ((n - i : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, ← Nat.descFactorial_eq_factorial_mul_choose,
        Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    have hbase : 1 - (k : ℝ) / (m : ℝ) = ((m - k : ℕ) : ℝ) / (m : ℝ) := by
      rw [Nat.cast_sub hkm, sub_div, div_self hm_pos.ne']
    have hlhs : (1 - (k : ℝ) / (m : ℝ)) ^ k * ((m : ℝ) / (n : ℝ)) ^ k =
        (((m - k : ℕ) : ℝ) / (n : ℝ)) ^ k := by
      rw [hbase, ← mul_pow, div_mul_div_cancel₀ hm_pos.ne']
    rw [hlhs]
    have hratio : (m.choose k : ℝ) / (n.choose k : ℝ) =
        (∏ i ∈ range k, ((m - i : ℕ) : ℝ)) / (∏ i ∈ range k, ((n - i : ℕ) : ℝ)) := by
      rw [← hprod_m, ← hprod_n, mul_div_mul_left _ _ hfac_pos.ne']
    rw [hratio, ← prod_div_distrib]
    calc (((m - k : ℕ) : ℝ) / (n : ℝ)) ^ k
        = ∏ _i ∈ range k, (((m - k : ℕ) : ℝ) / (n : ℝ)) := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range k, (((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ)) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ div_nonneg (Nat.cast_nonneg _) hn_pos.le)
            fun i hi ↦ ?_
          have hi_lt : i < k := mem_range.mp hi
          have hni_pos : (0 : ℝ) < ((n - i : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          calc ((m - k : ℕ) : ℝ) / (n : ℝ)
              ≤ ((m - i : ℕ) : ℝ) / (n : ℝ) :=
                div_le_div_of_nonneg_right (Nat.cast_le.mpr (by omega)) hn_pos.le
            _ ≤ ((m - i : ℕ) : ℝ) / ((n - i : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hni_pos (Nat.cast_le.mpr (by omega))

private lemma exists_choose_ratio_rpow_ge {k : ℕ} (hk : 1 ≤ k) {p ε : ℝ} (hp : 1 ≤ p)
    (hε : 0 < ε) :
    ∃ M₀ : ℕ, k + 1 ≤ M₀ ∧ ∀ {m n : ℕ}, M₀ ≤ m → m ≤ n →
      (1 - ε) * ((m : ℝ) / (n : ℝ)) ^ (p * (k : ℝ)) ≤
        ((m.choose k : ℝ) / (n.choose k : ℝ)) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  by_cases hε1 : 1 ≤ ε
  · refine ⟨k + 1, le_rfl, fun {m n} _ _ ↦ ?_⟩
    have hle0 : (1 - ε) * ((m : ℝ) / (n : ℝ)) ^ (p * (k : ℝ)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith)
        (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)
    exact hle0.trans (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) p)
  · push Not at hε1
    let q : ℝ := p * (k : ℝ)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hq_pos : 0 < q := mul_pos hp0 hk_pos
    let c : ℝ := (1 - ε) ^ (1 / q)
    have hc_pos : 0 < c := Real.rpow_pos_of_pos (by linarith) _
    have hc_lt : c < 1 := Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
    let M₀ : ℕ := max (k + 1) (⌈(k : ℝ) / (1 - c)⌉₊ + 1)
    refine ⟨M₀, le_max_left _ _, fun {m n} hm hmn ↦ ?_⟩
    have hkm : k ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_ge : (k : ℝ) / (1 - c) ≤ (m : ℝ) := by
      have hceil : ⌈(k : ℝ) / (1 - c)⌉₊ ≤ m :=
        (Nat.le_succ _).trans ((le_max_right (k + 1) _).trans hm)
      exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
    have hkdiv_le : (k : ℝ) / (m : ℝ) ≤ 1 - c := by
      rw [div_le_iff₀ hm_pos]
      have h1c_pos : 0 < 1 - c := by linarith
      have := (div_le_iff₀ h1c_pos).mp hm_ge
      linarith
    have hc_le : c ≤ 1 - (k : ℝ) / (m : ℝ) := by linarith
    have h1_sub_ge : 1 - ε ≤ (1 - (k : ℝ) / (m : ℝ)) ^ q := by
      have hpow := Real.rpow_le_rpow hc_pos.le hc_le hq_pos.le
      dsimp only [c] at hpow
      rwa [← Real.rpow_mul (by linarith : 0 ≤ 1 - ε), one_div_mul_cancel hq_pos.ne',
        Real.rpow_one] at hpow
    have hratio := choose_ratio_ge_sub_div_pow hkm hmn
    have hnn_sub : 0 ≤ 1 - (k : ℝ) / (m : ℝ) := hc_pos.le.trans hc_le
    have hnn_mn : 0 ≤ (m : ℝ) / (n : ℝ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hpow_ratio := Real.rpow_le_rpow
      (mul_nonneg (pow_nonneg hnn_sub k) (pow_nonneg hnn_mn k)) hratio hp0.le
    rw [Real.mul_rpow (pow_nonneg hnn_sub k) (pow_nonneg hnn_mn k),
      ← Real.rpow_natCast (1 - (k : ℝ) / (m : ℝ)) k, ← Real.rpow_mul hnn_sub,
      mul_comm (k : ℝ) p, ← Real.rpow_natCast ((m : ℝ) / (n : ℝ)) k, ← Real.rpow_mul hnn_mn,
      mul_comm (k : ℝ) p] at hpow_ratio
    exact (mul_le_mul_of_nonneg_right h1_sub_ge (Real.rpow_nonneg hnn_mn q)).trans hpow_ratio

/-- Asymptotic random vertex-subset sampling (`arXiv-version.tex`):
for `2 ≤ r`, `1 ≤ p`, and `0 < ε`, there exists `M₀ : ℕ` (depending only on `r, p, ε`) such that
for every finite `r`-uniform hypergraph `G`, subset `U`, and `M₀ ≤ m ≤ |V|`, there exists an
`m`-subset `W` of `V` with
`(1 - ε) * (m / |V|) ^ (p * (r - 1)) * ∑ v ∈ U, d_G(v) ^ p ≤ ∑ v ∈ U, d_{G[U ∪ W]}(v) ^ p`. -/
theorem prop_random_sample {r : ℕ} (hr : 2 ≤ r) {p ε : ℝ} (hp : 1 ≤ p) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : UniformHypergraph r V) (U : Finset V)
      {m : ℕ}, M₀ ≤ m → m ≤ Fintype.card V →
      ∃ W : Finset V, #W = m ∧
        (1 - ε) * ((m : ℝ) / (Fintype.card V : ℝ)) ^ (p * ((r - 1 : ℕ) : ℝ)) *
            (∑ v ∈ U, (G.degree v : ℝ) ^ p) ≤
          ∑ v ∈ U, ((G.induce (U ∪ W)).degree v : ℝ) ^ p := by
  rcases exists_choose_ratio_rpow_ge (k := r - 1) (by omega) hp hε with ⟨M₀, _, hM₀⟩
  refine ⟨M₀, fun {V} _ _ G U {m} hm hmn ↦ ?_⟩
  rcases prop_random_sample_exact hp G U hmn with ⟨W, hWcard, hW⟩
  refine ⟨W, hWcard, ?_⟩
  have hsum_nn : 0 ≤ ∑ v ∈ U, (G.degree v : ℝ) ^ p :=
    sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
  exact (mul_le_mul_of_nonneg_right (hM₀ hm hmn) hsum_nn).trans hW

end RandomSample

/-! ### Balanced $r$-partite subhypergraphs (`PROP:r-partite-subgp-p-norm`) -/

section BalancedPartite

private def modPart (r n : ℕ) (i : Fin r) : Finset (Fin n) :=
  univ.filter fun x : Fin n ↦ x.val % r = i.val

private lemma isBalancedPartition_modPart {r n : ℕ} (hr : 1 ≤ r) :
    IsBalancedPartition (modPart r n) ∧
      ∀ i : Fin r, #(modPart r n i) = n / r + if i.val < n % r then 1 else 0 := by
  have hcard : ∀ i : Fin r, #(modPart r n i) = n / r + if i.val < n % r then 1 else 0 := by
    intro i
    let L := n / r + if i.val < n % r then 1 else 0
    have hbij : #(modPart r n i) = #(univ : Finset (Fin L)) := by
      refine card_bij (fun x hx ↦ (⟨x.val / r, ?_⟩ : Fin L)) (fun _ _ ↦ mem_univ _)
        (fun x₁ hx₁ x₂ hx₂ hEq ↦ ?_) fun q _ ↦ ?_
      · have hmod : x.val % r = i.val := (mem_filter.mp hx).2
        have hdiv : (x.val / r) * r + x.val % r = x.val := by
          rw [mul_comm]; exact Nat.div_add_mod x.val r
        have hndiv : (n / r) * r + n % r = n := by
          rw [mul_comm]; exact Nat.div_add_mod n r
        have hmod_lt := Nat.mod_lt n hr
        have hxlt := x.isLt
        dsimp only [L]
        split_ifs with hlt
        · by_contra! hge
          have hmul : (n / r + 1) * r ≤ (x.val / r) * r := Nat.mul_le_mul_right r hge
          rw [add_mul, one_mul] at hmul
          linarith
        · by_contra! hge
          have hmul : (n / r) * r ≤ (x.val / r) * r := Nat.mul_le_mul_right r hge
          rw [add_zero] at hge
          linarith
      · have hm₁ : x₁.val % r = i.val := (mem_filter.mp hx₁).2
        have hm₂ : x₂.val % r = i.val := (mem_filter.mp hx₂).2
        have hd : x₁.val / r = x₂.val / r := Fin.mk.inj hEq
        have h1 := Nat.div_add_mod x₁.val r
        have h2 := Nat.div_add_mod x₂.val r
        rw [hd, hm₁, ← hm₂] at h1
        exact Fin.ext (h1.symm.trans h2)
      · have hndiv : (n / r) * r + n % r = n := by rw [mul_comm]; exact Nat.div_add_mod n r
        have hmod_lt := Nat.mod_lt n hr
        have hq_lt : q.val < L := q.isLt
        have hi_lt : i.val < r := i.isLt
        have hval_lt : q.val * r + i.val < n := by
          dsimp only [L] at hq_lt
          split_ifs at hq_lt with hlt
          · have hq_le : q.val ≤ n / r := by omega
            rcases hq_le.eq_or_lt with hEq | hlt'
            · rw [hEq]; omega
            · have hmul : (q.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hlt'
              rw [add_mul, one_mul] at hmul
              omega
          · have hq_lt' : q.val + 1 ≤ n / r := by omega
            have hmul : (q.val + 1) * r ≤ (n / r) * r := Nat.mul_le_mul_right r hq_lt'
            rw [add_mul, one_mul] at hmul
            omega
        refine ⟨⟨q.val * r + i.val, hval_lt⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, Fin.ext ?_⟩
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi_lt]
        · dsimp only
          rw [mul_comm q.val r, Nat.mul_add_div hr, Nat.div_eq_of_lt hi_lt, add_zero]
    rw [hbij, card_fin]
  refine ⟨?_, hcard⟩
  rw [isBalancedPartition_iff]
  refine ⟨?_, ?_, fun i j ↦ ?_⟩
  · intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun x hxi hxj ↦
      hij (Fin.ext (((mem_filter.mp hxi).2).symm.trans (mem_filter.mp hxj).2))
  · ext x
    simp only [mem_biUnion, mem_univ, true_and, iff_true, modPart, mem_filter]
    exact ⟨⟨x.val % r, Nat.mod_lt x.val hr⟩, rfl⟩
  · rw [hcard i, hcard j]
    split_ifs <;> omega

private lemma exists_perm_map_eq {n r : ℕ} {A B : Finset (Fin n)} (hA : #A = r) (hB : #B = r) :
    ∃ π : Equiv.Perm (Fin n), A.map π.toEmbedding = B := by
  let e₁ : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simp [hA, hB])
  let e₂ : ↥(univ \ A) ≃ ↥(univ \ B) := Fintype.equivOfCardEq (by simp [hA, hB])
  let π : Equiv.Perm (Fin n) :=
    { toFun := fun x ↦ if hx : x ∈ A then (e₁ ⟨x, hx⟩).1
        else (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).1
      invFun := fun y ↦ if hy : y ∈ B then (e₁.symm ⟨y, hy⟩).1
        else (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).1
      left_inv := fun x ↦ by
        dsimp only
        by_cases hx : x ∈ A
        · simp [hx, (e₁ ⟨x, hx⟩).2]
        · simp [hx, (mem_sdiff.mp (e₂ ⟨x, mem_sdiff.mpr ⟨mem_univ x, hx⟩⟩).2).2]
      right_inv := fun y ↦ by
        dsimp only
        by_cases hy : y ∈ B
        · simp [hy, (e₁.symm ⟨y, hy⟩).2]
        · simp [hy, (mem_sdiff.mp (e₂.symm ⟨y, mem_sdiff.mpr ⟨mem_univ y, hy⟩⟩).2).2] }
  refine ⟨π, eq_of_subset_of_card_le (fun y hy ↦ ?_) (by rw [card_map, hA, hB])⟩
  rcases mem_map.mp hy with ⟨x, hxA, rfl⟩
  change π x ∈ B
  simp [π, hxA]

private lemma card_transversals_eq_prod {r n : ℕ} {I : Fin r → Finset (Fin n)}
    (hdisj : (Set.univ : Set (Fin r)).PairwiseDisjoint I) :
    #((univ.powersetCard r).filter fun T ↦ ∀ i : Fin r, #(T ∩ I i) = 1) =
      ∏ i : Fin r, #(I i) := by
  let Trans := (univ.powersetCard r).filter fun T ↦ ∀ i : Fin r, #(T ∩ I i) = 1
  let Choice := (i : Fin r) → ↥(I i)
  have hinj_choice : ∀ f : Choice, Function.Injective (fun i : Fin r ↦ (f i).1) := by
    intro f i j hij
    by_contra hne
    have hfi : (f i).1 ∈ I i := (f i).2
    have hij' : (f i).1 = (f j).1 := hij
    rw [hij'] at hfi
    exact Finset.disjoint_left.mp (hdisj trivial trivial hne) hfi (f j).2
  have hinter_choice : ∀ (f : Choice) (i : Fin r),
      (univ.image fun j : Fin r ↦ (f j).1) ∩ I i = {(f i).1} := by
    intro f i
    ext x
    simp only [mem_inter, mem_image, mem_univ, true_and, mem_singleton]
    refine ⟨?_, fun hEq ↦ ⟨⟨i, hEq.symm⟩, hEq ▸ (f i).2⟩⟩
    rintro ⟨⟨j, rfl⟩, hxI⟩
    by_cases hji : j = i
    · subst hji; rfl
    · exact False.elim (Finset.disjoint_left.mp (hdisj trivial trivial hji) (f j).2 hxI)
  have hbij : #Trans = #(univ : Finset Choice) := by
    refine card_bij' (fun T hT i ↦ ?_) (fun f _ ↦ univ.image fun i : Fin r ↦ (f i).1) ?_ ?_ ?_ ?_
    · have hex : (T ∩ I i).Nonempty := card_pos.mp (by rw [(mem_filter.mp hT).2 i]; omega)
      exact ⟨hex.choose, (mem_inter.mp hex.choose_spec).2⟩
    · exact fun _ _ ↦ mem_univ _
    · intro f _
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, fun i ↦ ?_⟩
      · rw [card_image_of_injective _ (hinj_choice f), card_fin]
      · rw [hinter_choice f i, card_singleton]
    · intro T hT
      rcases mem_filter.mp hT with ⟨hTr, hcov⟩
      let fT : Choice := fun i ↦
        have hex : (T ∩ I i).Nonempty := card_pos.mp (by rw [hcov i]; omega)
        ⟨hex.choose, (mem_inter.mp hex.choose_spec).2⟩
      refine eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
      · rcases mem_image.mp hx with ⟨i, _, rfl⟩
        have hex : (T ∩ I i).Nonempty := card_pos.mp (by rw [hcov i]; omega)
        exact (mem_inter.mp hex.choose_spec).1
      · rw [(mem_powersetCard.mp hTr).2, card_image_of_injective _ (hinj_choice fT), card_fin]
    · intro f _
      funext i
      apply Subtype.ext
      dsimp only
      have hex : ((univ.image fun j : Fin r ↦ (f j).1) ∩ I i).Nonempty :=
        card_pos.mp (by rw [hinter_choice f i, card_singleton]; omega)
      exact mem_singleton.mp (hinter_choice f i ▸ hex.choose_spec)
  rw [hbij, card_univ, Fintype.card_pi]
  simp

private lemma exists_balanced_partite_modPart {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : 1 ≤ p)
    {V : Type*} [Fintype V] [DecidableEq V] (hn : r ≤ Fintype.card V)
    (G : UniformHypergraph r V) :
    ∃ P : Fin r → Finset V, IsBalancedPartition P ∧
      (∏ i : Fin r, #(P i) = ∏ i : Fin r, #(modPart r (Fintype.card V) i)) ∧
      (((∏ i : Fin r, #(P i) : ℕ) : ℝ) / ((Fintype.card V).choose r : ℝ)) ^ p *
          G.degreePower p ≤
        (partiteSubgraph G P).degreePower p := by
  classical
  let n := Fintype.card V
  have hr1 : 1 ≤ r := by omega
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  let φ₀ : Fin n ≃ V := (Fintype.equivFin V).symm
  let I : Fin r → Finset (Fin n) := modPart r n
  have hI_bal : IsBalancedPartition I := (isBalancedPartition_modPart hr1).1
  let Pσ : Equiv.Perm (Fin n) → Fin r → Finset V :=
    fun σ i ↦ (I i).map (σ.symm.trans φ₀).toEmbedding
  have hPσ_bal : ∀ σ : Equiv.Perm (Fin n), IsBalancedPartition (Pσ σ) := by
    intro σ
    rcases isBalancedPartition_iff.mp hI_bal with ⟨hdisj, hcov, hdiff⟩
    rw [isBalancedPartition_iff]
    refine ⟨?_, ?_, fun i j ↦ by simpa only [Pσ, card_map] using hdiff i j⟩
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun v hvi hvj ↦ by
        rcases mem_map.mp hvi with ⟨x, hxi, rfl⟩
        rcases mem_map.mp hvj with ⟨y, hyj, hxy⟩
        have hEq := (σ.symm.trans φ₀).injective hxy
        subst hEq
        exact Finset.disjoint_left.mp (hdisj trivial trivial hij) hxi hyj
    · ext v
      simp only [mem_biUnion, mem_univ, true_and, iff_true, Pσ, mem_map,
        Equiv.coe_toEmbedding]
      rcases mem_biUnion.mp (hcov ▸ mem_univ (σ (φ₀.symm v))) with ⟨i, -, hi⟩
      exact ⟨i, σ (φ₀.symm v), hi, by simp⟩
  have hPσ_prod : ∀ σ : Equiv.Perm (Fin n), ∏ i : Fin r, #(Pσ σ i) = ∏ i : Fin r, #(I i) :=
    fun σ ↦ prod_congr rfl fun i _ ↦ card_map _
  let Ω : Finset (Equiv.Perm (Fin n)) := univ
  have hΩ_ne : Ω.Nonempty := univ_nonempty
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := Nat.cast_pos.mpr hΩ_ne.card_pos
  have hedge_prob : ∀ e ∈ G.edges,
      (#(Ω.filter fun σ ↦ ∀ i : Fin r, #(e ∩ Pσ σ i) = 1) : ℝ) / (#Ω : ℝ) =
        ((∏ i : Fin r, #(I i) : ℕ) : ℝ) / (n.choose r : ℝ) := by
    intro e he
    let e₀ : Finset (Fin n) := e.map φ₀.symm.toEmbedding
    have he₀_card : #e₀ = r := by rw [card_map, G.edge_card e he]
    have hcond_eq : ∀ σ : Equiv.Perm (Fin n),
        (∀ i : Fin r, #(e ∩ Pσ σ i) = 1) ↔
          ∀ i : Fin r, #(e₀.map σ.toEmbedding ∩ I i) = 1 := by
      intro σ
      let ψ : Fin n ≃ V := σ.symm.trans φ₀
      refine forall_congr' fun i ↦ ?_
      have hmap : (e₀.map σ.toEmbedding ∩ I i).map ψ.toEmbedding = e ∩ Pσ σ i := by
        rw [map_inter]
        congr 1
        dsimp only [e₀, ψ]
        rw [map_map, map_map]
        convert Finset.map_refl
        ext u
        simp
      rw [← card_map ψ.toEmbedding, hmap]
    let stab : Finset (Equiv.Perm (Fin n)) := Ω.filter fun τ ↦ e₀.map τ.toEmbedding = e₀
    have hstab_pos : 0 < #stab := card_pos.mpr ⟨Equiv.refl (Fin n), mem_filter.mpr ⟨mem_univ _,
      by ext x; simp⟩⟩
    have hfiber : ∀ T ∈ (univ : Finset (Fin n)).powersetCard r,
        #(Ω.filter fun σ ↦ e₀.map σ.toEmbedding = T) = #stab := by
      intro T hT
      rcases exists_perm_map_eq he₀_card (mem_powersetCard.mp hT).2 with ⟨π, hπ⟩
      refine card_bij' (fun σ _ ↦ σ.trans π.symm) (fun τ _ ↦ τ.trans π) ?_ ?_
        (fun σ _ ↦ by ext x; simp) (fun τ _ ↦ by ext x; simp)
      · intro σ hσ
        have hmap_T : e₀.map σ.toEmbedding = T := (mem_filter.mp hσ).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hcomp : (σ.trans π.symm).toEmbedding = σ.toEmbedding.trans π.symm.toEmbedding := by
          ext x; rfl
        have hsymm_T : T.map π.symm.toEmbedding = e₀ := by
          rw [← hπ, map_map]
          ext x; simp
        rw [hcomp, ← map_map, hmap_T, hsymm_T]
      · intro τ hτ
        have hmap_0 : e₀.map τ.toEmbedding = e₀ := (mem_filter.mp hτ).2
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hcomp : (τ.trans π).toEmbedding = τ.toEmbedding.trans π.toEmbedding := by
          ext x; rfl
        rw [hcomp, ← map_map, hmap_0, hπ]
    have htotal : #Ω = n.choose r * #stab := by
      have hpart : #Ω = ∑ T ∈ (univ : Finset (Fin n)).powersetCard r,
          #(Ω.filter fun σ ↦ e₀.map σ.toEmbedding = T) := by
        rw [← card_biUnion]
        · congr 1
          ext σ
          simp only [Ω, mem_univ, mem_biUnion, mem_powersetCard, subset_univ, true_and, mem_filter,
            true_iff]
          exact ⟨e₀.map σ.toEmbedding, by rw [card_map, he₀_card], rfl⟩
        · intro T₁ _ T₂ _ hne_T
          exact Finset.disjoint_left.mpr fun σ h₁ h₂ ↦
            hne_T ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
      rw [hpart, sum_congr rfl hfiber, sum_const, card_powersetCard, card_fin, smul_eq_mul]
    let Trans := ((univ : Finset (Fin n)).powersetCard r).filter
      fun T ↦ ∀ i : Fin r, #(T ∩ I i) = 1
    have hgood : #(Ω.filter fun σ ↦ ∀ i : Fin r, #(e ∩ Pσ σ i) = 1) = #Trans * #stab := by
      have hEq_filt : (Ω.filter fun σ ↦ ∀ i : Fin r, #(e ∩ Pσ σ i) = 1) =
          Trans.biUnion (fun T ↦ Ω.filter fun σ ↦ e₀.map σ.toEmbedding = T) := by
        ext σ
        simp only [Ω, mem_filter, mem_univ, true_and, hcond_eq σ, mem_biUnion, Trans,
          mem_powersetCard, subset_univ]
        refine ⟨fun h ↦ ⟨e₀.map σ.toEmbedding, ⟨by rw [card_map, he₀_card], h⟩, rfl⟩, ?_⟩
        rintro ⟨T, ⟨_, hT⟩, rfl⟩
        exact hT
      rw [hEq_filt, card_biUnion, sum_congr rfl (fun T hT ↦ hfiber T (mem_filter.mp hT).1),
        sum_const, smul_eq_mul]
      intro T₁ _ T₂ _ hne_T
      exact Finset.disjoint_left.mpr fun σ h₁ h₂ ↦
        hne_T ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    have hstab_ne : (#stab : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hstab_pos.ne'
    rw [hgood, htotal, card_transversals_eq_prod (isBalancedPartition_iff.mp hI_bal).1,
      Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ hstab_ne]
  have hper_v : ∀ v : V,
      (((∏ i : Fin r, #(I i) : ℕ) : ℝ) / (n.choose r : ℝ)) ^ p * (G.degree v : ℝ) ^ p ≤
        (∑ σ ∈ Ω, ((partiteSubgraph G (Pσ σ)).degree v : ℝ) ^ p) / (#Ω : ℝ) := by
    intro v
    let f : Equiv.Perm (Fin n) → ℝ := fun σ ↦ ((partiteSubgraph G (Pσ σ)).degree v : ℝ)
    have hsum_f : (∑ σ ∈ Ω, f σ) / (#Ω : ℝ) =
        (((∏ i : Fin r, #(I i) : ℕ) : ℝ) / (n.choose r : ℝ)) * (G.degree v : ℝ) := by
      have hf_eq : ∀ σ ∈ Ω, f σ =
          ∑ e ∈ G.incEdges v, if ∀ i : Fin r, #(e ∩ Pσ σ i) = 1 then (1 : ℝ) else 0 := by
        intro σ _
        dsimp only [f]
        have hinc : (partiteSubgraph G (Pσ σ)).incEdges v =
            (G.incEdges v).filter (fun e ↦ ∀ i : Fin r, #(e ∩ Pσ σ i) = 1) := by
          ext e
          simp [UniformHypergraph.mem_incEdges_iff, and_right_comm]
        rw [UniformHypergraph.degree_def, hinc, card_eq_sum_ones, sum_filter, Nat.cast_sum]
        refine sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> simp
      rw [sum_congr rfl hf_eq, sum_comm, sum_div]
      have he_term : ∀ e ∈ G.incEdges v,
          (∑ σ ∈ Ω, if ∀ i : Fin r, #(e ∩ Pσ σ i) = 1 then (1 : ℝ) else 0) / (#Ω : ℝ) =
            ((∏ i : Fin r, #(I i) : ℕ) : ℝ) / (n.choose r : ℝ) := by
        intro e he
        rw [← sum_filter]
        simpa [sum_const] using hedge_prob e (UniformHypergraph.mem_incEdges_iff.mp he).1
      rw [sum_congr rfl he_term, sum_const, ← UniformHypergraph.degree_def, nsmul_eq_mul, mul_comm]
    have hf_nn : ∀ σ ∈ Ω, 0 ≤ f σ := fun _ _ ↦ Nat.cast_nonneg _
    have hpm := Finset.rpow_sum_div_card_le (x := f) hΩ_ne hf_nn zero_lt_one hp
    have hnn1 : 0 ≤ (∑ σ ∈ Ω, f σ ^ (1 : ℝ)) / (#Ω : ℝ) :=
      div_nonneg (sum_nonneg fun σ hσ ↦ Real.rpow_nonneg (hf_nn σ hσ) _) hΩ_pos.le
    have hnn_p : 0 ≤ (∑ σ ∈ Ω, f σ ^ p) / (#Ω : ℝ) :=
      div_nonneg (sum_nonneg fun σ hσ ↦ Real.rpow_nonneg (hf_nn σ hσ) _) hΩ_pos.le
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hnn1 _) hpm hp0.le
    simp only [Real.rpow_one, div_one] at hpow
    have hchoose_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
    rw [← Real.rpow_mul hnn_p, one_div_mul_cancel hp0.ne', Real.rpow_one, hsum_f,
      Real.mul_rpow (div_nonneg (Nat.cast_nonneg _) hchoose_pos.le) (Nat.cast_nonneg _)] at hpow
    exact hpow
  have hsum_all :
      (((∏ i : Fin r, #(I i) : ℕ) : ℝ) / (n.choose r : ℝ)) ^ p * G.degreePower p ≤
        (∑ σ ∈ Ω, (partiteSubgraph G (Pσ σ)).degreePower p) / (#Ω : ℝ) := by
    rw [UniformHypergraph.degreePower_def, mul_sum]
    refine (sum_le_sum fun v _ ↦ hper_v v).trans_eq ?_
    rw [← sum_div, sum_comm]
    congr 1
    exact sum_congr rfl fun σ _ ↦ (UniformHypergraph.degreePower_def _ p).symm
  have hconst_sum :
      ∑ _σ ∈ Ω, (((∏ i : Fin r, #(I i) : ℕ) : ℝ) / (n.choose r : ℝ)) ^ p * G.degreePower p ≤
        ∑ σ ∈ Ω, (partiteSubgraph G (Pσ σ)).degreePower p := by
    have := (le_div_iff₀' hΩ_pos).mp hsum_all
    simpa [sum_const, nsmul_eq_mul] using this
  rcases exists_le_of_sum_le hΩ_ne hconst_sum with ⟨σ, _, hσ_le⟩
  refine ⟨Pσ σ, hPσ_bal σ, hPσ_prod σ, ?_⟩
  rwa [hPσ_prod σ]

/-- Exact balanced $r$-partite subhypergraph $p$-norm lower bound (`arXiv-version.tex`): for `2
≤ r`, `1 ≤ p`, and `r ≤ Fintype.card V`, every
`G : UniformHypergraph r V` admits a balanced `r`-partition `P` with
`((∏ i, #(P i)) / |V|.choose r) ^ p * ‖G‖_p ≤ ‖G[P_0, ..., P_{r-1}]‖_p`. -/
theorem prop_r_partite_subgp_p_norm_exact {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : 1 ≤ p)
    {V : Type*} [Fintype V] [DecidableEq V] (hn : r ≤ Fintype.card V)
    (G : UniformHypergraph r V) :
    ∃ P : Fin r → Finset V, IsBalancedPartition P ∧
      (((∏ i : Fin r, #(P i) : ℕ) : ℝ) / ((Fintype.card V).choose r : ℝ)) ^ p *
          G.degreePower p ≤
        (partiteSubgraph G P).degreePower p := by
  rcases exists_balanced_partite_modPart hr hp hn G with ⟨P, hPbal, -, hP⟩
  exact ⟨P, hPbal, hP⟩

private lemma factorial_div_pow_le_balanced_prod_div_choose {r n : ℕ} (hr : 1 ≤ r) (hn : r ≤ n) :
    (r.factorial : ℝ) / (r : ℝ) ^ r ≤
      ((∏ i : Fin r, #(modPart r n i) : ℕ) : ℝ) / (n.choose r : ℝ) := by
  have hcard := (isBalancedPartition_modPart (n := n) hr).2
  have hprod_nat : r.factorial * n.choose r ≤ r ^ r * ∏ i : Fin r, #(modPart r n i) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    have hfin : ∏ j ∈ range r, (n - j) = ∏ i : Fin r, (n - i.val) :=
      (Fin.prod_univ_eq_prod_range (fun j ↦ n - j) r).symm
    have hrr : r ^ r * ∏ i : Fin r, #(modPart r n i) = ∏ i : Fin r, (r * #(modPart r n i)) := by
      rw [prod_mul_distrib, prod_const, card_fin]
    rw [hfin, hrr]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    rw [hcard i]
    have hdiv := Nat.div_add_mod n r
    have hmod := Nat.mod_lt n hr
    split_ifs with hlt
    · rw [Nat.mul_add, mul_one]; omega
    · rw [add_zero]; omega
  have hrr_pos : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hr) r
  have hcn_pos : (0 : ℝ) < (n.choose r : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
  rw [div_le_div_iff₀ hrr_pos hcn_pos]
  have hcast : (r.factorial : ℝ) * (n.choose r : ℝ) ≤
      (r : ℝ) ^ r * ((∏ i : Fin r, #(modPart r n i) : ℕ) : ℝ) := by exact_mod_cast hprod_nat
  linarith

/-- Sharp balanced $r$-partite subhypergraph $p$-norm lower bound (`arXiv-version.tex`): for `2
≤ r`, `1 ≤ p`, and `r ≤ Fintype.card V`, every
`G : UniformHypergraph r V` admits a balanced `r`-partition `P` with
`(r! / r ^ r) ^ p * ‖G‖_p ≤ ‖G[P_0, ..., P_{r-1}]‖_p`. -/
theorem prop_r_partite_subgp_p_norm_sharp {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : 1 ≤ p)
    {V : Type*} [Fintype V] [DecidableEq V] (hn : r ≤ Fintype.card V)
    (G : UniformHypergraph r V) :
    ∃ P : Fin r → Finset V, IsBalancedPartition P ∧
      ((r.factorial : ℝ) / (r : ℝ) ^ r) ^ p * G.degreePower p ≤
        (partiteSubgraph G P).degreePower p := by
  have hr1 : 1 ≤ r := by omega
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  rcases exists_balanced_partite_modPart hr hp hn G with ⟨P, hPbal, hprod_eq, hP⟩
  refine ⟨P, hPbal, ?_⟩
  have hle := factorial_div_pow_le_balanced_prod_div_choose hr1 hn
  rw [← hprod_eq] at hle
  have hpow := Real.rpow_le_rpow
    (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) hle hp0.le
  exact (mul_le_mul_of_nonneg_right hpow (G.degreePower_nonneg p)).trans hP

/-- Asymptotic balanced $r$-partite subhypergraph $p$-norm lower bound (`arXiv-version.tex`):
for `2 ≤ r`, `1 ≤ p`, and `0 < ε ≤ r! / r ^ r`, there
exists `N₀ : ℕ` such that every `G : UniformHypergraph r V` on `N₀ ≤ Fintype.card V` vertices
admits a balanced `r`-partition `P` with `(r! / r ^ r - ε) ^ p * ‖G‖_p ≤ ‖G[P]‖_p`. -/
theorem prop_r_partite_subgp_p_norm {r : ℕ} (hr : 2 ≤ r) {p ε : ℝ} (hp : 1 ≤ p)
    (hε : 0 < ε) (hε_le : ε ≤ (r.factorial : ℝ) / (r : ℝ) ^ r) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∀ G : UniformHypergraph r V,
        ∃ P : Fin r → Finset V, IsBalancedPartition P ∧
          ((r.factorial : ℝ) / (r : ℝ) ^ r - ε) ^ p * G.degreePower p ≤
            (partiteSubgraph G P).degreePower p := by
  refine ⟨r, fun hn G ↦ ?_⟩
  rcases prop_r_partite_subgp_p_norm_sharp hr hp hn G with ⟨P, hPbal, hP⟩
  refine ⟨P, hPbal, ?_⟩
  have hnn : 0 ≤ (r.factorial : ℝ) / (r : ℝ) ^ r - ε := sub_nonneg.mpr hε_le
  have hle : (r.factorial : ℝ) / (r : ℝ) ^ r - ε ≤ (r.factorial : ℝ) / (r : ℝ) ^ r :=
    (sub_lt_self _ hε).le
  have hpow : ((r.factorial : ℝ) / (r : ℝ) ^ r - ε) ^ p ≤
      ((r.factorial : ℝ) / (r : ℝ) ^ r) ^ p :=
    Real.rpow_le_rpow hnn hle (zero_lt_one.trans_le hp).le
  exact (mul_le_mul_of_nonneg_right hpow (G.degreePower_nonneg p)).trans hP

/-- Exact equality `bipartiteFamilyPNormTuran m n ℱ p =
  semibipartitePNormTuranNumber 2 m n (toHypergraphFamily ℱ) p` bridging `SimpleGraph` and
`UniformHypergraph 2` bipartite $p$-norm Turán numbers. -/
theorem bipartiteFamilyPNormTuran_eq_semibipartitePNormTuranNumber (m n : ℕ)
    (ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))) (p : ℝ) :
    bipartiteFamilyPNormTuran m n ℱ p =
      UniformHypergraph.semibipartitePNormTuranNumber 2 m n (toHypergraphFamily ℱ) p := by
  classical
  rw [bipartiteFamilyPNormTuran_def, UniformHypergraph.semibipartitePNormTuranNumber_def]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨G, ⟨hbip, hfree⟩, rfl⟩
    refine ⟨G.toUniformHypergraph, ⟨?_, (isFree_toHypergraphFamily_iff G ℱ).mpr hfree⟩, ?_⟩
    · rw [UniformHypergraph.isSemibipartite_inl_inr_iff]
      intro e he
      rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e he) with ⟨u, v, huv, rfl⟩
      have hadj : G.Adj u v := SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he
      rcases hbip.2 hadj with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
      · have hinter : ({Sum.inl a, Sum.inr b} : Finset (Fin m ⊕ Fin n)) ∩ univ.image Sum.inl =
            {Sum.inl a} := by ext z; cases z <;> simp
        rw [hinter, card_singleton]
      · have hinter : ({Sum.inr b, Sum.inl a} : Finset (Fin m ⊕ Fin n)) ∩ univ.image Sum.inl =
            {Sum.inl a} := by ext z; cases z <;> simp
        rw [hinter, card_singleton]
    · rw [G.toUniformHypergraph_degreePower_eq p, ← graphNorm_eq_degreePower]
  · rintro ⟨H, ⟨hsb, hfree⟩, rfl⟩
    let G : SimpleGraph (Fin m ⊕ Fin n) :=
      SimpleGraph.fromRel fun u v ↦ ({u, v} : Finset (Fin m ⊕ Fin n)) ∈ H.edges
    have hGH : G.toUniformHypergraph = H := by
      ext e
      constructor
      · intro he
        rcases card_eq_two.mp (G.toUniformHypergraph.edge_card e he) with ⟨u, v, _, rfl⟩
        rcases SimpleGraph.insert_mem_toUniformHypergraph_edges.mp he with ⟨_, hmem | hmem⟩
        · exact hmem
        · rwa [pair_comm]
      · intro he
        rcases card_eq_two.mp (H.edge_card e he) with ⟨u, v, huv, rfl⟩
        exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr ⟨huv, Or.inl he⟩
    have hbip : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
      refine ⟨Set.disjoint_left.mpr ?_, fun {u v} hadj ↦ ?_⟩
      · rintro _ ⟨a, rfl⟩ ⟨b, hb⟩; cases hb
      · have he : ({u, v} : Finset (Fin m ⊕ Fin n)) ∈ H.edges := by
          rw [← hGH]
          exact SimpleGraph.insert_mem_toUniformHypergraph_edges.mpr hadj
        have h1 := (UniformHypergraph.isSemibipartite_inl_inr_iff.mp hsb) _ he
        cases u with
        | inl a =>
          cases v with
          | inl b =>
            have hinter : ({Sum.inl a, Sum.inl b} : Finset (Fin m ⊕ Fin n)) ∩ univ.image Sum.inl =
                {Sum.inl a, Sum.inl b} := by ext z; cases z <;> simp
            rw [hinter, card_pair hadj.ne] at h1
            omega
          | inr b => exact Or.inl ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
        | inr b =>
          cases v with
          | inl a => exact Or.inr ⟨⟨b, rfl⟩, ⟨a, rfl⟩⟩
          | inr c =>
            have hinter : ({Sum.inr b, Sum.inr c} : Finset (Fin m ⊕ Fin n)) ∩ univ.image Sum.inl =
                ∅ := by ext z; cases z <;> simp
            rw [hinter, card_empty] at h1
            omega
    refine ⟨G, ⟨hbip, (isFree_toHypergraphFamily_iff G ℱ).mp (hGH.symm ▸ hfree)⟩, ?_⟩
    rw [graphNorm_eq_degreePower, ← G.toUniformHypergraph_degreePower_eq p, hGH]

/-- Bipartite-versus-ordinary $p$-norm Turán comparison for `2`-uniform hypergraphs
(`arXiv-version.tex`). -/
theorem bipartite_p_norm_turan_ge_two_mul {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {ℱ : Set (Σ k : ℕ, UniformHypergraph 2 (Fin k))} :
    (1 / 2 : ℝ) ^ p * UniformHypergraph.pNormTuranNumber 2 ℱ (2 * n) p ≤
      UniformHypergraph.semibipartitePNormTuranNumber 2 n n ℱ p := by
  by_cases hne : ({G : UniformHypergraph 2 (Fin (2 * n)) | G.IsFree ℱ}.image
      fun G ↦ G.degreePower p).Nonempty
  · rw [UniformHypergraph.pNormTuranNumber_def]
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ p := Real.rpow_pos_of_pos (by norm_num) p
    rw [← le_div_iff₀' hhalf_pos]
    refine csSup_le hne ?_
    rintro _ ⟨G, hG, rfl⟩
    rw [le_div_iff₀' hhalf_pos]
    have h2n : 2 ≤ Fintype.card (Fin (2 * n)) := by rw [Fintype.card_fin]; omega
    rcases prop_r_partite_subgp_p_norm_sharp (r := 2) (by omega) hp h2n G with ⟨P, hPbal, hP⟩
    have hfac : ((2 : ℕ).factorial : ℝ) / ((2 : ℕ) : ℝ) ^ (2 : ℕ) = 1 / 2 := by norm_num
    rw [hfac] at hP
    rcases isBalancedPartition_iff.mp hPbal with ⟨hdisj, hcov, hdiff⟩
    have hdisj01 : Disjoint (P 0) (P 1) := hdisj trivial trivial (by decide)
    have hunion01 : P 0 ∪ P 1 = univ := by
      rw [← hcov]
      ext x
      simp only [mem_union, mem_biUnion, mem_univ, true_and]
      exact ⟨fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) (fun h1 ↦ ⟨1, h1⟩),
        fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [Or.inl hi, Or.inr hi]⟩
    have hsum01 : #(P 0) + #(P 1) = 2 * n := by
      rw [← card_union_of_disjoint hdisj01, hunion01, card_univ, Fintype.card_fin]
    have hd01 := hdiff 0 1
    have hd10 := hdiff 1 0
    have hc0 : #(P 0) = n := by omega
    have hc1 : #(P 1) = n := by omega
    have hmemP1 : ∀ x : Fin (2 * n), x ∉ P 0 → x ∈ P 1 := fun x hx ↦
      (mem_union.mp (hunion01 ▸ mem_univ x)).resolve_left hx
    let e₀ : ↥(P 0) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hc0])
    let e₁ : ↥(P 1) ≃ Fin n := Fintype.equivFinOfCardEq (by simp [hc1])
    let φ : Fin (2 * n) ≃ Fin n ⊕ Fin n :=
      { toFun := fun x ↦ if hx : x ∈ P 0 then Sum.inl (e₀ ⟨x, hx⟩)
          else Sum.inr (e₁ ⟨x, hmemP1 x hx⟩)
        invFun := fun s ↦ match s with
          | Sum.inl a => (e₀.symm a).1
          | Sum.inr b => (e₁.symm b).1
        left_inv := fun x ↦ by
          dsimp only
          split_ifs with hx <;> simp
        right_inv := fun s ↦ by
          cases s with
          | inl a => simp [(e₀.symm a).2]
          | inr b =>
            have hnot0 : (e₁.symm b).1 ∉ P 0 := Finset.disjoint_right.mp hdisj01 (e₁.symm b).2
            simp [hnot0] }
    let H' : UniformHypergraph 2 (Fin n ⊕ Fin n) := (partiteSubgraph G P).mapEquiv φ
    have hdeg_eq : (partiteSubgraph G P).degreePower p = H'.degreePower p :=
      ((partiteSubgraph G P).isoMapEquiv φ).degreePower_eq p
    have hfree_part : (partiteSubgraph G P).IsFree ℱ :=
      hG.mono_edges (edges_partiteSubgraph_subset G P)
    have hfree_H' : H'.IsFree ℱ := by
      rw [UniformHypergraph.isFree_iff] at hfree_part ⊢
      intro F hF hemb
      rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
      rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
      refine hfree_part F hF (UniformHypergraph.embeds_iff.mpr ⟨φ.symm ∘ f,
        UniformHypergraph.isEmbed_iff.mpr ⟨φ.symm.injective.comp hfinj,
          UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩)
      have himg := UniformHypergraph.mem_mapEquiv_edges_iff.mp (hfhom.image_mem he)
      rw [map_eq_image, Equiv.coe_toEmbedding] at himg
      rwa [← image_image]
    have hsb_H' : H'.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) := by
      rw [UniformHypergraph.isSemibipartite_inl_inr_iff]
      intro e he
      have he_pre := (mem_edges_partiteSubgraph_iff.mp
        (UniformHypergraph.mem_mapEquiv_edges_iff.mp he)).2 0
      have hbij : #(e ∩ univ.image Sum.inl) = #(e.map φ.symm.toEmbedding ∩ P 0) := by
        refine card_bij (fun y _ ↦ φ.symm y) (fun y hy ↦ ?_)
          (fun _ _ _ _ h ↦ φ.symm.injective h) (fun x hx ↦ ?_)
        · rcases mem_inter.mp hy with ⟨hye, hyinl⟩
          rcases mem_image.mp hyinl with ⟨a, _, rfl⟩
          exact mem_inter.mpr ⟨mem_map_of_mem _ hye, (e₀.symm a).2⟩
        · rcases mem_inter.mp hx with ⟨hxe, hxP⟩
          rcases mem_map.mp hxe with ⟨y, hye, hxy⟩
          have hφx : φ x = y := by rw [← hxy]; exact φ.apply_symm_apply y
          have hφ_inl : φ x = Sum.inl (e₀ ⟨x, hxP⟩) := by simp [φ, hxP]
          refine ⟨y, mem_inter.mpr ⟨hye, ?_⟩, hxy⟩
          rw [← hφx, hφ_inl]
          exact mem_image_of_mem _ (mem_univ _)
      rw [hbij, he_pre]
    exact hP.trans (hdeg_eq.trans_le
      (UniformHypergraph.degreePower_le_semibipartitePNormTuranNumber hsb_H' hfree_H' p))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [UniformHypergraph.pNormTuranNumber_def, hne, Real.sSup_empty, mul_zero]
    exact UniformHypergraph.semibipartitePNormTuranNumber_nonneg 2 n n ℱ p

/-- Bipartite-versus-ordinary $p$-norm Turán comparison for `SimpleGraph` families
(`arXiv-version.tex`). -/
theorem graph_bipartite_p_norm_turan_ge_two_mul {p : ℝ} (hp : 1 ≤ p) {n : ℕ} (hn : 1 ≤ n)
    {ℱ : Set (Σ k : ℕ, SimpleGraph (Fin k))} :
    (1 / 2 : ℝ) ^ p * graphFamilyPNormTuran (2 * n) ℱ p ≤
      bipartiteFamilyPNormTuran n n ℱ p := by
  classical
  rw [graphFamilyPNormTuran_eq_pNormTuranNumber,
    bipartiteFamilyPNormTuran_eq_semibipartitePNormTuranNumber]
  exact bipartite_p_norm_turan_ge_two_mul hp hn

end BalancedPartite

/-! ### Semibipartite Turán upper bound (`PROP:hypergraph-KST-Zaran-b`) -/

section SemibipartiteReduction

private lemma card_edges_eq_sum_degree_of_inter_one {r : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {S : Finset V} (hcov : ∀ e ∈ H.edges, #(e ∩ S) = 1) :
    #H.edges = ∑ v ∈ S, H.degree v := by
  calc #H.edges
      = ∑ e ∈ H.edges, #(e ∩ S) := by
        rw [card_eq_sum_ones]; exact sum_congr rfl fun e he ↦ (hcov e he).symm
    _ = ∑ e ∈ H.edges, ∑ v ∈ S, if v ∈ e then 1 else 0 := by
        refine sum_congr rfl fun e _ ↦ ?_
        rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    _ = ∑ v ∈ S, H.degree v := by
        rw [sum_comm]
        refine sum_congr rfl fun v _ ↦ ?_
        rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, card_eq_sum_ones,
          sum_filter]

private lemma semibipartiteTuranNumber_le_mul_pow {r : ℕ} (m n : ℕ)
    (ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))) :
    UniformHypergraph.semibipartiteTuranNumber r m n ℱ ≤ m * n ^ (r - 1) := by
  by_cases hne : ({H : UniformHypergraph r (Fin m ⊕ Fin n) |
      H.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ H.IsFree ℱ}.image
        fun H ↦ #H.edges).Nonempty
  · rw [UniformHypergraph.semibipartiteTuranNumber_def]
    refine csSup_le hne ?_
    rintro _ ⟨H, ⟨hsb, -⟩, rfl⟩
    dsimp only
    let V₁ : Finset (Fin m ⊕ Fin n) := univ.image Sum.inl
    let V₂ : Finset (Fin m ⊕ Fin n) := univ.image Sum.inr
    have hcov : ∀ e ∈ H.edges, #(e ∩ V₁) = 1 :=
      UniformHypergraph.isSemibipartite_inl_inr_iff.mp hsb
    have hdeg_le : ∀ v ∈ V₁, H.degree v ≤ n ^ (r - 1) := by
      intro v hv
      rw [← card_edges_hypergraphLink_eq_degree]
      have hsub : (hypergraphLink H v).edges ⊆ V₂.powersetCard (r - 1) := by
        intro S hS
        rcases mem_edges_hypergraphLink_iff.mp hS with ⟨hScard, hvS, hmemH⟩
        refine mem_powersetCard.mpr ⟨fun u hu ↦ ?_, hScard⟩
        cases u with
        | inr b => exact mem_image_of_mem _ (mem_univ b)
        | inl a =>
          exfalso
          have huV₁ : (Sum.inl a : Fin m ⊕ Fin n) ∈ V₁ := mem_image_of_mem _ (mem_univ a)
          rcases card_eq_one.mp (hcov _ hmemH) with ⟨w, hw⟩
          have hvw : v = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨mem_insert_self v S, hv⟩)
          have huw : Sum.inl a = w :=
            mem_singleton.mp (hw ▸ mem_inter.mpr ⟨mem_insert_of_mem hu, huV₁⟩)
          exact hvS (hvw ▸ huw ▸ hu)
      have hcardV₂ : #V₂ = n := by
        rw [card_image_of_injective _ Sum.inr_injective, card_fin]
      exact (card_le_card hsub).trans
        (by rw [card_powersetCard, hcardV₂]; exact Nat.choose_le_pow _ _)
    have hcardV₁ : #V₁ = m := by
      rw [card_image_of_injective _ Sum.inl_injective, card_fin]
    rw [card_edges_eq_sum_degree_of_inter_one hcov]
    calc ∑ v ∈ V₁, H.degree v
        ≤ ∑ _v ∈ V₁, n ^ (r - 1) := sum_le_sum hdeg_le
      _ = m * n ^ (r - 1) := by rw [sum_const, hcardV₁, smul_eq_mul]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rw [UniformHypergraph.semibipartiteTuranNumber_def, hne]
    simp

/-- Semibipartite Turán upper bound valid for all `1 ≤ m ≤ n` (`arXiv-version.tex`). -/
theorem prop_hypergraph_kst_zaran_b_all {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    {ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))}
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + α))) :
    ∃ C_ℱ : ℝ, 0 < C_ℱ ∧ ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      (UniformHypergraph.semibipartiteTuranNumber r m n ℱ : ℝ) ≤
        C_ℱ * (m : ℝ) ^ (1 + α - ((r - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (r - 1) := by
  rcases hO.exists_pos with ⟨C₀, hC₀_pos, hC₀_bound⟩
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop] at hC₀_bound
  rcases hC₀_bound with ⟨N₁, hN₁⟩
  rcases exists_choose_ratio_rpow_ge (k := r - 1) (by omega) le_rfl (by norm_num : (0 : ℝ) < 1 / 2)
    with ⟨M₀, -, hM₀⟩
  let N₀ : ℕ := max (max N₁ 1) M₀
  let C_large : ℝ := 2 * (2 : ℝ) ^ (1 + α) * C₀
  let C_small : ℝ := max 1 ((N₀ : ℝ) ^ (((r - 1 : ℕ) : ℝ) - α))
  let C_ℱ : ℝ := max C_large C_small
  have hC_large_pos : 0 < C_large :=
    mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hC₀_pos
  have hC_ℱ_pos : 0 < C_ℱ := hC_large_pos.trans_le (le_max_left _ _)
  refine ⟨C_ℱ, hC_ℱ_pos, fun m n hm1 hmn ↦ ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm1.trans hmn)
  by_cases hmN : N₀ ≤ m
  · have hratio : (1 / 2 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ (r - 1) ≤
        (m.choose (r - 1) : ℝ) / (n.choose (r - 1) : ℝ) := by
      have h1 := hM₀ ((le_max_right _ M₀).trans hmN) hmn
      rw [one_mul, Real.rpow_natCast, Real.rpow_one] at h1
      linarith
    have hturan_2m : (UniformHypergraph.turanNumber r ℱ (2 * m) : ℝ) ≤
        C₀ * ((2 * m : ℕ) : ℝ) ^ (1 + α) := by
      have h2m_ge : N₁ ≤ 2 * m := ((le_max_left N₁ 1).trans (le_max_left _ M₀)).trans (by omega)
      have hb := hN₁ (2 * m) h2m_ge
      have h2m_nn : (0 : ℝ) ≤ (2 * m : ℕ) := Nat.cast_nonneg _
      rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
        Real.norm_of_nonneg (Real.rpow_nonneg h2m_nn _)] at hb
    let S := {G : UniformHypergraph r (Fin m ⊕ Fin n) |
      G.IsSemibipartite (univ.image Sum.inl) (univ.image Sum.inr) ∧ G.IsFree ℱ}
    by_cases hSne : S.Nonempty
    · have : Finite (UniformHypergraph r (Fin m ⊕ Fin n)) :=
        Finite.of_injective (fun H ↦ H.edges) fun H₁ H₂ h ↦ by cases H₁; cases H₂; cases h; rfl
      have hfin : S.Finite := Set.toFinite S
      have hSne_fin : hfin.toFinset.Nonempty :=
        ⟨hSne.choose, hfin.mem_toFinset.mpr hSne.choose_spec⟩
      rcases Finset.exists_mem_eq_sup hfin.toFinset hSne_fin (fun G ↦ #G.edges) with
        ⟨G, hG_mem, hsup⟩
      have hG : G ∈ S := hfin.mem_toFinset.mp hG_mem
      have hsb_eq : UniformHypergraph.semibipartiteTuranNumber r m n ℱ = #G.edges := by
        refine le_antisymm ?_ (UniformHypergraph.card_edges_le_semibipartiteTuranNumber hG.1 hG.2)
        rw [UniformHypergraph.semibipartiteTuranNumber_def]
        refine csSup_le (hSne.image _) ?_
        rintro _ ⟨H, hH, rfl⟩
        rw [← hsup]
        exact Finset.le_sup (f := fun H : UniformHypergraph r (Fin m ⊕ Fin n) ↦ #H.edges)
          (hfin.mem_toFinset.mpr hH)
      rw [hsb_eq]
      let V₁ : Finset (Fin m ⊕ Fin n) := univ.image Sum.inl
      let V₂ : Finset (Fin m ⊕ Fin n) := univ.image Sum.inr
      have hcardV₁ : #V₁ = m := by rw [card_image_of_injective _ Sum.inl_injective, card_fin]
      have hcardV₂ : #V₂ = n := by rw [card_image_of_injective _ Sum.inr_injective, card_fin]
      have hmV₂ : m ≤ #V₂ := by rwa [hcardV₂]
      rcases random_sample_from_subset_exact le_rfl G V₁ V₂ hmV₂ with ⟨W, hWV₂, hWcard, hW⟩
      simp only [Real.rpow_one] at hW
      have hcov := UniformHypergraph.isSemibipartite_inl_inr_iff.mp hG.1
      have hlink_eq : ∀ v ∈ V₁, #((hypergraphLink G v).induce V₂).edges = G.degree v := by
        intro v hv
        have hind_eq : (hypergraphLink G v).induce V₂ = hypergraphLink G v := by
          ext T
          simp only [UniformHypergraph.mem_induce_edges_iff, and_iff_left_iff_imp]
          intro hT u hu
          rcases mem_edges_hypergraphLink_iff.mp hT with ⟨_, hvT, hmemG⟩
          cases u with
          | inr b => exact mem_image_of_mem _ (mem_univ b)
          | inl a =>
            exfalso
            have huV₁ : (Sum.inl a : Fin m ⊕ Fin n) ∈ V₁ := mem_image_of_mem _ (mem_univ a)
            rcases card_eq_one.mp (hcov _ hmemG) with ⟨w, hw⟩
            have hvw : v = w := mem_singleton.mp (hw ▸ mem_inter.mpr ⟨mem_insert_self v T, hv⟩)
            have huw : Sum.inl a = w :=
              mem_singleton.mp (hw ▸ mem_inter.mpr ⟨mem_insert_of_mem hu, huV₁⟩)
            exact hvT (hvw ▸ huw ▸ hu)
        rw [hind_eq, card_edges_hypergraphLink_eq_degree]
      have hsum_G : ∑ v ∈ V₁, (G.degree v : ℝ) = (#G.edges : ℝ) := by
        exact_mod_cast (card_edges_eq_sum_degree_of_inter_one hcov).symm
      have hsum_ind : ∑ v ∈ V₁, ((G.induce (V₁ ∪ W)).degree v : ℝ) =
          (#(G.induce (V₁ ∪ W)).edges : ℝ) := by
        have hcov_ind : ∀ e ∈ (G.induce (V₁ ∪ W)).edges, #(e ∩ V₁) = 1 :=
          fun e he ↦ hcov e (UniformHypergraph.mem_induce_edges_iff.mp he).1
        exact_mod_cast (card_edges_eq_sum_degree_of_inter_one hcov_ind).symm
      rw [hcardV₂, sum_congr rfl fun v hv ↦ by rw [hlink_eq v hv], hsum_G, hsum_ind] at hW
      have hdisj_VW : Disjoint V₁ W :=
        (UniformHypergraph.isSemibipartite_iff.mp hG.1).1.mono_right hWV₂
      have hcard_UW : Fintype.card ↥(V₁ ∪ W) = 2 * m := by
        rw [Fintype.card_coe, card_union_of_disjoint hdisj_VW, hcardV₁, hWcard, two_mul]
      have hH_edges : (#(G.induce (V₁ ∪ W)).edges : ℝ) ≤
          C₀ * (2 : ℝ) ^ (1 + α) * (m : ℝ) ^ (1 + α) := by
        have hfree_sub : (induceSubtype G (V₁ ∪ W)).IsFree ℱ :=
          isFree_induceSubtype hG.2 (V₁ ∪ W)
        have hle_turan : #(G.induce (V₁ ∪ W)).edges ≤
            UniformHypergraph.turanNumber r ℱ (2 * m) := by
          rw [← card_edges_induceSubtype, ← hcard_UW]
          exact UniformHypergraph.card_edges_le_turanNumber_of_fintype hfree_sub
        calc (#(G.induce (V₁ ∪ W)).edges : ℝ)
            ≤ (UniformHypergraph.turanNumber r ℱ (2 * m) : ℝ) := Nat.cast_le.mpr hle_turan
          _ ≤ C₀ * ((2 * m : ℕ) : ℝ) ^ (1 + α) := hturan_2m
          _ = C₀ * (2 : ℝ) ^ (1 + α) * (m : ℝ) ^ (1 + α) := by
            rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) hm_pos.le]
            ring
      have hcomb : ((1 / 2 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ (r - 1)) * (#G.edges : ℝ) ≤
          C₀ * (2 : ℝ) ^ (1 + α) * (m : ℝ) ^ (1 + α) :=
        (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _)).trans (hW.trans hH_edges)
      have hmn_pos : 0 < (1 / 2 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ (r - 1) :=
        mul_pos (by norm_num) (pow_pos (div_pos hm_pos hn_pos) _)
      have hG_le : (#G.edges : ℝ) ≤
          C_large * (m : ℝ) ^ (1 + α - ((r - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (r - 1) := by
        have hdiv := (le_div_iff₀' hmn_pos).mpr hcomb
        rw [div_pow] at hdiv
        have hrew : C₀ * (2 : ℝ) ^ (1 + α) * (m : ℝ) ^ (1 + α) /
            (1 / 2 * ((m : ℝ) ^ (r - 1) / (n : ℝ) ^ (r - 1))) =
            C_large * ((m : ℝ) ^ (1 + α) / (m : ℝ) ^ ((r - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (r - 1) := by
          dsimp only [C_large]
          rw [Real.rpow_natCast]
          have hm_pow_ne : (m : ℝ) ^ (r - 1) ≠ 0 := (pow_pos hm_pos _).ne'
          have hn_pow_ne : (n : ℝ) ^ (r - 1) ≠ 0 := (pow_pos hn_pos _).ne'
          field_simp [hm_pow_ne, hn_pow_ne]
        rw [hrew, ← Real.rpow_sub hm_pos] at hdiv
        exact hdiv
      exact hG_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _))
        (pow_nonneg hn_pos.le _))
    · rw [Set.not_nonempty_iff_eq_empty] at hSne
      rw [UniformHypergraph.semibipartiteTuranNumber_def]
      change ((sSup (S.image _) : ℕ) : ℝ) ≤ _
      rw [hSne]
      simp only [Set.image_empty, csSup_empty, bot_eq_zero, CharP.cast_eq_zero]
      exact mul_nonneg (mul_nonneg hC_ℱ_pos.le (Real.rpow_nonneg hm_pos.le _))
        (pow_nonneg hn_pos.le _)
  · push Not at hmN
    have htriv : (UniformHypergraph.semibipartiteTuranNumber r m n ℱ : ℝ) ≤
        (m : ℝ) * (n : ℝ) ^ (r - 1) := by
      exact_mod_cast semibipartiteTuranNumber_le_mul_pow m n ℱ
    have hm_split : (m : ℝ) =
        (m : ℝ) ^ (((r - 1 : ℕ) : ℝ) - α) * (m : ℝ) ^ (1 + α - ((r - 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hm_pos]
      ring_nf
      rw [Real.rpow_one]
    have hm_rpow_le : (m : ℝ) ^ (((r - 1 : ℕ) : ℝ) - α) ≤ C_small := by
      by_cases hexp : 0 ≤ ((r - 1 : ℕ) : ℝ) - α
      · exact (Real.rpow_le_rpow hm_pos.le (Nat.cast_le.mpr hmN.le) hexp).trans
          (le_max_right _ _)
      · push Not at hexp
        have h1_le_m : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
        have hle1 : (m : ℝ) ^ (((r - 1 : ℕ) : ℝ) - α) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos h1_le_m hexp.le
        exact hle1.trans (le_max_left _ _)
    calc (UniformHypergraph.semibipartiteTuranNumber r m n ℱ : ℝ)
        ≤ (m : ℝ) * (n : ℝ) ^ (r - 1) := htriv
      _ = (m : ℝ) ^ (((r - 1 : ℕ) : ℝ) - α) * (m : ℝ) ^ (1 + α - ((r - 1 : ℕ) : ℝ)) *
            (n : ℝ) ^ (r - 1) := by rw [← hm_split]
      _ ≤ C_ℱ * (m : ℝ) ^ (1 + α - ((r - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (r - 1) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (hm_rpow_le.trans (le_max_right _ _)) (Real.rpow_nonneg hm_pos.le _))
            (pow_nonneg hn_pos.le _)

/-- Semibipartite Turán upper bound (`arXiv-version.tex`):
if `2 ≤ r` and `ex(n, ℱ) = O(n ^ (1 + α))`, then there exist `C_ℱ > 0` and `N₀ : ℕ` such that
`ex(m, n, ℱ) ≤ C_ℱ * m ^ (1 + α - (r - 1)) * n ^ (r - 1)` for all `N₀ ≤ m ≤ n`. -/
theorem prop_hypergraph_kst_zaran_b {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    {ℱ : Set (Σ k : ℕ, UniformHypergraph r (Fin k))}
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (1 + α))) :
    ∃ C_ℱ : ℝ, 0 < C_ℱ ∧ ∃ N₀ : ℕ, ∀ m n : ℕ, N₀ ≤ m → m ≤ n →
      (UniformHypergraph.semibipartiteTuranNumber r m n ℱ : ℝ) ≤
        C_ℱ * (m : ℝ) ^ (1 + α - ((r - 1 : ℕ) : ℝ)) * (n : ℝ) ^ (r - 1) := by
  rcases prop_hypergraph_kst_zaran_b_all hr hO with ⟨C_ℱ, hC, hall⟩
  exact ⟨C_ℱ, hC, 1, hall⟩

end SemibipartiteReduction

end Papers.arxiv_2411_15579
