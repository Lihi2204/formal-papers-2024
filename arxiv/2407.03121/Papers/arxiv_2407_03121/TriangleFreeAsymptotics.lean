module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dhruv Mubayi and Jacques Verstraëte, "Erdős-Rogers functions for arbitrary pairs of graphs",
arXiv:2407.03121 (v1), https://arxiv.org/abs/2407.03121. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2407_03121.BehrendHypergraph
public import Papers.arxiv_2407_03121.Defs
public import TauCeti.Combinatorics.Hypergraph.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Asymptotics of $f_{F, K_3}(n)$ for Triangle-Free Graphs

This module formalizes Section 2 and Theorem 1 of Dhruv Mubayi and
Jacques Verstraëte, *Erdős-Rogers functions for arbitrary pairs of graphs* (`arXiv:2407.03121v1`):

1. **Random clique-blowup upper bound**:
   `erdosRogers_lt_of_linear_triangleFree_uniformHypergraph`, showing that any linear
   triangle-free $R$-uniform hypergraph $H$ on `Fin N` with $|E(H)| \ge n$ and
   $R \ge |V(F)| (2 \log N + \log |V(F)|)$ yields an $n$-vertex triangle-free graph every
   $N$-vertex subset of which induces a copy of $F$.
2. **Asymptotic bounds for $f_{F, K_3}(n)$**:
   `erdosRogers_completeGraph_three_rpow_bounds`,
   `isBigO_abs_log_erdosRogers_completeGraph_three_div_log_sub_half`,
   `tendsto_log_erdosRogers_completeGraph_three_div_log`, and
   `tendsto_log_erdosRogers_completeGraph_three_div_log_completeGraph_two`, proving
   $$f_{F, K_3}(n) = n^{\frac{1}{2} + O\left(\sqrt{\frac{\log \log n}{\log n}}\right)}
     = f_{K_2, K_3}(n)^{1 + o(1)}$$
   for every finite triangle-free graph $F$ containing at least one edge, together with a concrete
   benchmark on $C_5$ (`cycleGraph_five_erdosRogers_completeGraph_three`).

## Main declarations

- `erdosRogers_lt_of_linear_triangleFree_uniformHypergraph`
- `erdosRogers_completeGraph_three_rpow_bounds`,
  `isBigO_abs_log_erdosRogers_completeGraph_three_div_log_sub_half`,
  `tendsto_log_erdosRogers_completeGraph_three_div_log`,
  `tendsto_log_erdosRogers_completeGraph_three_div_log_completeGraph_two`
- `cycleGraph_five_erdosRogers_completeGraph_three`

## Source correspondence

- `main.tex` (`arXiv:2407.03121v1`, Section 1 and Section 2):
  - `\label{triangles}` (Theorem 1, lines 92–95, proved in Section 2, lines 195–224):
    `erdosRogers_lt_of_linear_triangleFree_uniformHypergraph`,
    `erdosRogers_completeGraph_three_rpow_bounds`,
    `isBigO_abs_log_erdosRogers_completeGraph_three_div_log_sub_half`,
    `tendsto_log_erdosRogers_completeGraph_three_div_log`,
    `tendsto_log_erdosRogers_completeGraph_three_div_log_completeGraph_two`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2407_03121

open Finset Filter SimpleGraph TauCeti
open scoped Asymptotics Topology

universe u

/-! ### 1. Random Clique-Blowup Upper Bound for $f_{F, K_3}(n)$ -/

section CliqueBlowupReduction

private lemma nat_choose_le_pow (m k : ℕ) : m.choose k ≤ m ^ k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ]
      calc m.choose k + m.choose (k + 1)
          ≤ m ^ k + m ^ (k + 1) := Nat.add_le_add (ih k) (ih (k + 1))
        _ = m ^ k * (m + 1) := by rw [pow_succ, mul_add, mul_one, add_comm]
        _ ≤ (m + 1) ^ k * (m + 1) :=
            Nat.mul_le_mul_right (m + 1) (Nat.pow_le_pow_left (Nat.le_succ m) k)
        _ = (m + 1) ^ (k + 1) := (pow_succ (m + 1) k).symm

/-- Counting bound for non-surjective local colorings on a subset `S : Finset α`: the number of
maps `f : α → W` missing at least one element of `W` on `S` is at most
`card W * ((card W - 1) ^ #S * (card W) ^ (card α - #S))`. -/
private lemma card_filter_exists_forall_ne_le {α W : Type*} [Fintype α] [DecidableEq α]
    [Fintype W] [DecidableEq W] (S : Finset α) :
    #{f : α → W | ∃ w : W, ∀ x ∈ S, f x ≠ w} ≤
      Fintype.card W *
        ((Fintype.card W - 1) ^ #S * (Fintype.card W) ^ (Fintype.card α - #S)) := by
  let block : W → Finset (α → W) := fun w ↦
    Fintype.piFinset fun x : α ↦ if x ∈ S then univ.erase w else univ
  have hsub : univ.filter (fun f : α → W ↦ ∃ w : W, ∀ x ∈ S, f x ≠ w) ⊆
      univ.biUnion block := by
    intro f hf
    rcases (mem_filter.mp hf).2 with ⟨w, hw⟩
    refine mem_biUnion.mpr ⟨w, mem_univ w, Fintype.mem_piFinset.mpr fun x ↦ ?_⟩
    split_ifs with hx
    · exact mem_erase.mpr ⟨hw x hx, mem_univ _⟩
    · exact mem_univ _
  have hblock_card : ∀ w : W,
      #(block w) = (Fintype.card W - 1) ^ #S * (Fintype.card W) ^ (Fintype.card α - #S) := by
    intro w
    dsimp [block]
    rw [Fintype.card_piFinset]
    have hite : ∀ x : α, #(if x ∈ S then (univ : Finset W).erase w else univ) =
        if x ∈ S then Fintype.card W - 1 else Fintype.card W := fun x ↦ by
      split_ifs
      · rw [card_erase_of_mem (mem_univ w), card_univ]
      · rw [card_univ]
    simp_rw [hite]
    rw [prod_ite, filter_mem_eq_inter, univ_inter, prod_const, prod_const]
    have hnot : #(univ.filter (fun x : α ↦ x ∉ S)) = Fintype.card α - #S := by
      have heq : univ.filter (fun x : α ↦ x ∉ S) = univ \ S := by ext x; simp
      rw [heq, card_sdiff_of_subset (subset_univ S), card_univ]
    rw [hnot]
  calc #{f : α → W | ∃ w : W, ∀ x ∈ S, f x ≠ w}
      ≤ #(univ.biUnion block) := card_le_card hsub
    _ ≤ ∑ w : W, #(block w) := card_biUnion_le
    _ = ∑ _w : W, ((Fintype.card W - 1) ^ #S * (Fintype.card W) ^ (Fintype.card α - #S)) :=
        sum_congr rfl fun w _ ↦ hblock_card w
    _ = Fintype.card W *
          ((Fintype.card W - 1) ^ #S * (Fintype.card W) ^ (Fintype.card α - #S)) := by
        rw [sum_const, card_univ, smul_eq_mul]

/-- Exponential arithmetic bound for the clique-blowup union bound: when `2 ≤ t`, `1 ≤ N`,
`M < N ^ 2`, and `t * (2 * log N + log t) ≤ R`, we have
`M.choose N * (t ^ N * (t - 1) ^ (R * N)) < t ^ (R * N)`. -/
private lemma choose_mul_pow_lt_pow_of_log_le {M N R t : ℕ} (hN : 1 ≤ N) (ht : 2 ≤ t)
    (hM : M < N ^ 2)
    (hR_bound : (t : ℝ) * (2 * Real.log (N : ℝ) + Real.log (t : ℝ)) ≤ (R : ℝ)) :
    M.choose N * (t ^ N * (t - 1) ^ (R * N)) < t ^ (R * N) := by
  have hchoose_lt : M.choose N < N ^ (2 * N) := by
    calc M.choose N ≤ M ^ N := nat_choose_le_pow M N
      _ < (N ^ 2) ^ N := Nat.pow_lt_pow_left hM (by omega)
      _ = N ^ (2 * N) := (pow_mul N 2 N).symm
  have hN2_le_nat : N ^ (2 * N) * (t ^ N * (t - 1) ^ (R * N)) ≤ t ^ (R * N) := by
    have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have ht1_eq : ((t - 1 : ℕ) : ℝ) = (t : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
    have hratio_le : ((t - 1 : ℕ) : ℝ) / (t : ℝ) ≤ Real.exp (-(1 / (t : ℝ))) := by
      have hdiv : ((t - 1 : ℕ) : ℝ) / (t : ℝ) = -(1 / (t : ℝ)) + 1 := by
        rw [ht1_eq]; field_simp; ring
      rw [hdiv]; exact Real.add_one_le_exp _
    have hbase_le1 : (N : ℝ) ^ 2 * (t : ℝ) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ R ≤ 1 := by
      have hpow_exp : (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ R ≤ Real.exp (-((R : ℝ) / (t : ℝ))) := by
        calc (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ R
            ≤ (Real.exp (-(1 / (t : ℝ)))) ^ R := pow_le_pow_left₀ (by positivity) hratio_le R
          _ = Real.exp ((R : ℝ) * (-(1 / (t : ℝ)))) := (Real.exp_nat_mul _ R).symm
          _ = Real.exp (-((R : ℝ) / (t : ℝ))) := by ring_nf
      have hN2t_exp : (N : ℝ) ^ 2 * (t : ℝ) =
          Real.exp (2 * Real.log (N : ℝ) + Real.log (t : ℝ)) := by
        rw [Real.exp_add, Real.exp_log ht_pos, show (2 : ℝ) * Real.log (N : ℝ) =
          ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num, Real.exp_nat_mul, Real.exp_log hN_pos]
      have hexp_nonpos : 2 * Real.log (N : ℝ) + Real.log (t : ℝ) - (R : ℝ) / (t : ℝ) ≤ 0 := by
        rw [sub_nonpos, le_div_iff₀ ht_pos]; linarith
      calc (N : ℝ) ^ 2 * (t : ℝ) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ R
          ≤ Real.exp (2 * Real.log (N : ℝ) + Real.log (t : ℝ)) *
              Real.exp (-((R : ℝ) / (t : ℝ))) := by rw [← hN2t_exp]; gcongr
        _ = Real.exp (2 * Real.log (N : ℝ) + Real.log (t : ℝ) - (R : ℝ) / (t : ℝ)) := by
            rw [← Real.exp_add, sub_eq_add_neg]
        _ ≤ Real.exp 0 := Real.exp_le_exp.mpr hexp_nonpos
        _ = 1 := Real.exp_zero
    have hpowN_le1 : ((N : ℝ) ^ 2 * (t : ℝ) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ R) ^ N ≤ 1 :=
      pow_le_one₀ (by positivity) hbase_le1
    have hreal : ((N ^ (2 * N) * (t ^ N * (t - 1) ^ (R * N)) : ℕ) : ℝ) ≤
        ((t ^ (R * N) : ℕ) : ℝ) := by
      have htRN_pos : (0 : ℝ) < (t : ℝ) ^ (R * N) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hpowN_le1 htRN_pos.le
      rw [one_mul] at hmul
      have hcancel : ((((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ R) ^ N * (t : ℝ) ^ (R * N) =
          ((t - 1 : ℕ) : ℝ) ^ (R * N) := by
        rw [← pow_mul, div_pow, div_mul_cancel₀ _ htRN_pos.ne']
      have hlhs : ((N : ℝ) ^ 2 * (t : ℝ) * (((t - 1 : ℕ) : ℝ) / (t : ℝ)) ^ R) ^ N *
            (t : ℝ) ^ (R * N) =
          ((N ^ (2 * N) * (t ^ N * (t - 1) ^ (R * N)) : ℕ) : ℝ) := by
        rw [mul_pow, mul_pow, ← pow_mul, mul_assoc, mul_assoc, hcancel]
        push_cast; ring
      rw [← hlhs]
      simpa using hmul
    exact_mod_cast hreal
  have hpos_factor : 0 < t ^ N * (t - 1) ^ (R * N) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  exact (Nat.mul_lt_mul_of_pos_right hchoose_lt hpos_factor).trans_le hN2_le_nat

/-- Vertex-clique blowup graph on `↥H.edges` associated to local vertex colorings
`χ : ∀ v : Fin N, ↥(H.edges.filter (v ∈ ·)) → W`. -/
private def hypergraphColorGraph {W : Type u} {R N : ℕ} (H : UniformHypergraph R (Fin N))
    (F : SimpleGraph W) (χ : ∀ v : Fin N, ↥(H.edges.filter (v ∈ ·)) → W) :
    SimpleGraph ↥H.edges where
  Adj e₁ e₂ :=
    e₁ ≠ e₂ ∧ ∃ (v : Fin N) (h₁ : e₁.1 ∈ H.edges.filter (v ∈ ·))
      (h₂ : e₂.1 ∈ H.edges.filter (v ∈ ·)), F.Adj (χ v ⟨e₁.1, h₁⟩) (χ v ⟨e₂.1, h₂⟩)
  symm := ⟨fun _ _ ⟨hne, v, h₁, h₂, hadj⟩ ↦ ⟨hne.symm, v, h₂, h₁, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

private lemma hypergraphColorGraph_free_completeGraph_three {W : Type u} {R N : ℕ}
    {H : UniformHypergraph R (Fin N)} (hlin : IsLinear H) (htri : IsTriangleFree H)
    {F : SimpleGraph W} (hF_free : (⊤ : SimpleGraph (Fin 3)).Free F)
    (χ : ∀ v : Fin N, ↥(H.edges.filter (v ∈ ·)) → W) :
    (⊤ : SimpleGraph (Fin 3)).Free (hypergraphColorGraph H F χ) := by
  rintro ⟨c⟩
  let a₀ := c 0; let a₁ := c 1; let a₂ := c 2
  have h01_ne : a₀.1 ≠ a₁.1 := Subtype.coe_ne_coe.mpr (c.injective.ne (by decide))
  have h12_ne : a₁.1 ≠ a₂.1 := Subtype.coe_ne_coe.mpr (c.injective.ne (by decide))
  have h20_ne : a₂.1 ≠ a₀.1 := Subtype.coe_ne_coe.mpr (c.injective.ne (by decide))
  obtain ⟨-, v₀₁, hv01_0, hv01_1, hadj01⟩ :=
    c.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
  obtain ⟨-, v₁₂, hv12_1, hv12_2, hadj12⟩ :=
    c.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
  obtain ⟨-, v₂₀, hv20_2, hv20_0, hadj20⟩ :=
    c.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 2 0 by decide)
  have hmem01 : v₀₁ ∈ a₀.1 ∩ a₁.1 :=
    mem_inter.mpr ⟨(mem_filter.mp hv01_0).2, (mem_filter.mp hv01_1).2⟩
  have hmem12 : v₁₂ ∈ a₁.1 ∩ a₂.1 :=
    mem_inter.mpr ⟨(mem_filter.mp hv12_1).2, (mem_filter.mp hv12_2).2⟩
  have hmem20 : v₂₀ ∈ a₂.1 ∩ a₀.1 :=
    mem_inter.mpr ⟨(mem_filter.mp hv20_2).2, (mem_filter.mp hv20_0).2⟩
  have hc01 : #(a₀.1 ∩ a₁.1) = 1 :=
    le_antisymm (isLinear_iff.mp hlin a₀.2 a₁.2 h01_ne) (card_pos.mpr ⟨v₀₁, hmem01⟩)
  have hc12 : #(a₁.1 ∩ a₂.1) = 1 :=
    le_antisymm (isLinear_iff.mp hlin a₁.2 a₂.2 h12_ne) (card_pos.mpr ⟨v₁₂, hmem12⟩)
  have hc20 : #(a₂.1 ∩ a₀.1) = 1 :=
    le_antisymm (isLinear_iff.mp hlin a₂.2 a₀.2 h20_ne) (card_pos.mpr ⟨v₂₀, hmem20⟩)
  have hc012 : #(a₀.1 ∩ a₁.1 ∩ a₂.1) = 1 :=
    isTriangleFree_iff.mp htri a₀.2 a₁.2 a₂.2 h01_ne h12_ne h20_ne hc01 hc12 hc20
  obtain ⟨v, hv_all⟩ := card_pos.mp (by omega : 0 < #(a₀.1 ∩ a₁.1 ∩ a₂.1))
  rcases mem_inter.mp hv_all with ⟨hv01, hv2⟩
  rcases mem_inter.mp hv01 with ⟨hv0, hv1⟩
  have hv01_eq : v₀₁ = v := card_le_one.mp hc01.le v₀₁ hmem01 v hv01
  have hv12_eq : v₁₂ = v := card_le_one.mp hc12.le v₁₂ hmem12 v (mem_inter.mpr ⟨hv1, hv2⟩)
  have hv20_eq : v₂₀ = v := card_le_one.mp hc20.le v₂₀ hmem20 v (mem_inter.mpr ⟨hv2, hv0⟩)
  subst v₀₁; subst v₁₂; subst v₂₀
  let tri : Fin 3 → W := fun i ↦
    if i = 0 then χ v ⟨a₀.1, hv01_0⟩
    else if i = 1 then χ v ⟨a₁.1, hv01_1⟩
    else χ v ⟨a₂.1, hv12_2⟩
  have htri_inj : Function.Injective tri := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> dsimp [tri] at hij
    · rfl
    · exact absurd hij (F.ne_of_adj hadj01)
    · exact absurd hij (F.ne_of_adj hadj20).symm
    · exact absurd hij (F.ne_of_adj hadj01).symm
    · rfl
    · exact absurd hij (F.ne_of_adj hadj12)
    · exact absurd hij (F.ne_of_adj hadj20)
    · exact absurd hij (F.ne_of_adj hadj12).symm
    · rfl
  apply hF_free
  refine ⟨⟨⟨tri, fun {i j} hij ↦ ?_⟩, htri_inj⟩⟩
  fin_cases i <;> fin_cases j <;> simp only [top_adj, ne_eq, not_true_eq_false] at hij <;>
    dsimp [tri]
  · exact hadj01
  · exact hadj20.symm
  · exact hadj01.symm
  · exact hadj12
  · exact hadj20
  · exact hadj12.symm

/-- Hypergraph-to-graph clique-blowup reduction: if `F` is a finite triangle-free graph containing
at least one edge and `H` is a linear triangle-free `R`-uniform hypergraph on `Fin N` (`R, N ≥ 3`)
with `n ≤ #H.edges` and `card W * (2 * log N + log (card W)) ≤ R`, then `erdosRogers F K₃ n < N`. -/
theorem erdosRogers_lt_of_linear_triangleFree_uniformHypergraph {W : Type u} [Finite W]
    (F : SimpleGraph W) (hF_free : (⊤ : SimpleGraph (Fin 3)).Free F)
    (hF_edge : F.edgeSet.Nonempty) {R N n : ℕ} (hR : 3 ≤ R) (hN : 3 ≤ N)
    {H : UniformHypergraph R (Fin N)} (hlin : IsLinear H) (htri : IsTriangleFree H)
    (hn_le : n ≤ #H.edges)
    (hR_bound : (Nat.card W : ℝ) * (2 * Real.log (N : ℝ) + Real.log (Nat.card W : ℝ)) ≤ (R : ℝ)) :
    erdosRogers F (⊤ : SimpleGraph (Fin 3)) n < N := by
  classical
  cases nonempty_fintype W
  obtain ⟨e₀, he₀⟩ := hF_edge
  have hW_two : ∃ u₀ v₀ : W, F.Adj u₀ v₀ ∧ u₀ ≠ v₀ := by
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj : F.Adj u₀ v₀ := by simpa using he₀
      exact ⟨u₀, v₀, hadj, F.ne_of_adj hadj⟩
  obtain ⟨u₀, v₀, -, huv₀⟩ := hW_two
  have : Nonempty W := ⟨u₀⟩
  by_cases hnN : n < N
  · exact (erdosRogers_le F (⊤ : SimpleGraph (Fin 3)) n).trans_lt hnN
  push Not at hnN
  obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, t = Fintype.card W := ⟨_, rfl⟩
  have ht2 : 2 ≤ t := by
    have hgt1 : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀⟩; omega
  rw [Nat.card_eq_fintype_card, ← ht_eq] at hR_bound
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, M = #H.edges := ⟨_, rfl⟩
  have hnM : n ≤ M := hM_eq ▸ hn_le
  have hNM : N ≤ M := hnN.trans hnM
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hM_lt_N2 : M < N ^ 2 := by
    simpa [← hM_eq] using card_edges_lt_sq_of_isLinear hlin (by omega : 2 ≤ R)
  let inc : Fin N → Finset (Finset (Fin N)) := fun v ↦ H.edges.filter (v ∈ ·)
  have hsum_inc : ∑ v : Fin N, #(inc v) = R * M := by
    simp_rw [inc, card_eq_sum_ones, sum_filter]; rw [Finset.sum_comm]
    have he_sum : ∀ e ∈ H.edges, (∑ v : Fin N, if v ∈ e then 1 else 0) = R := fun e he ↦ by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, H.edge_card e he]
    rw [sum_congr rfl he_sum, sum_const, smul_eq_mul, ← hM_eq, mul_comm]
  let Ω := ∀ v : Fin N, ↥(inc v) → W
  have hcard_Ω : Fintype.card Ω = t ^ (R * M) := by
    simp only [Ω, Fintype.card_pi, prod_const, card_univ, Fintype.card_coe, ← ht_eq]
    rw [Finset.prod_pow_eq_pow_sum, hsum_inc]
  let colorGraph : Ω → SimpleGraph ↥H.edges := hypergraphColorGraph H F
  have hK3_free : ∀ χ : Ω, (⊤ : SimpleGraph (Fin 3)).Free (colorGraph χ) :=
    hypergraphColorGraph_free_completeGraph_three hlin htri hF_free
  let badFor : Finset ↥H.edges → Finset Ω := fun Z ↦
    univ.filter fun χ : Ω ↦ F.Free ((colorGraph χ).induce (Z : Set ↥H.edges))
  have hbad_card : ∀ Z ∈ (univ : Finset ↥H.edges).powersetCard N,
      #(badFor Z) ≤ t ^ N * (t - 1) ^ (R * N) * t ^ (R * M - R * N) := by
    intro Z hZ
    have hZ_card : #Z = N := (mem_powersetCard.mp hZ).2
    let Zv : ∀ v : Fin N, Finset ↥(inc v) := fun v ↦
      univ.filter fun e : ↥(inc v) ↦ (⟨e.1, (mem_filter.mp e.2).1⟩ : ↥H.edges) ∈ Z
    have hsum_Zv : ∑ v : Fin N, #(Zv v) = R * N := by
      have h1 : ∀ v : Fin N, #(Zv v) = ∑ e ∈ Z, if v ∈ e.1 then 1 else 0 := fun v ↦ by
        have hbij : #(Zv v) = #(Z.filter fun e : ↥H.edges ↦ v ∈ e.1) := by
          refine card_bij (fun e _ ↦ (⟨e.1, (mem_filter.mp e.2).1⟩ : ↥H.edges))
            (fun e he ↦ mem_filter.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp e.2).2⟩)
            (fun _ _ _ _ hEq ↦ Subtype.ext (Subtype.mk.inj hEq)) fun e he ↦ ?_
          rcases mem_filter.mp he with ⟨heZ, hve⟩
          exact ⟨⟨e.1, mem_filter.mpr ⟨e.2, hve⟩⟩, mem_filter.mpr ⟨mem_univ _, heZ⟩, rfl⟩
        rw [hbij, card_eq_sum_ones, sum_filter]
      simp_rw [h1]; rw [Finset.sum_comm]
      have he_card : ∀ e ∈ Z, (∑ v : Fin N, if v ∈ e.1 then 1 else 0) = R := fun e _ ↦ by
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← card_eq_sum_ones, H.edge_card e.1 e.2]
      rw [sum_congr rfl he_card, sum_const, smul_eq_mul, hZ_card, mul_comm]
    have hZv_le : ∀ v : Fin N, #(Zv v) ≤ #(inc v) := fun v ↦
      (card_le_card (subset_univ _)).trans_eq (by simp)
    have hsum_compl : ∑ v : Fin N, (#(inc v) - #(Zv v)) = R * M - R * N := by
      have hadd : (∑ v : Fin N, (#(inc v) - #(Zv v))) + ∑ v : Fin N, #(Zv v) =
          ∑ v : Fin N, #(inc v) := by
        rw [← sum_add_distrib]; exact sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hZv_le v)
      omega
    let localBad : ∀ v : Fin N, Finset (↥(inc v) → W) := fun v ↦
      univ.filter fun f : ↥(inc v) → W ↦ ∃ w : W, ∀ e ∈ Zv v, f e ≠ w
    have hsub_pi : badFor Z ⊆ Fintype.piFinset localBad := by
      intro χ hχ
      have hfree : F.Free ((colorGraph χ).induce (Z : Set ↥H.edges)) := (mem_filter.mp hχ).2
      refine Fintype.mem_piFinset.mpr fun v ↦ mem_filter.mpr ⟨mem_univ _, ?_⟩
      by_contra hsurj; push Not at hsurj
      choose g hg_mem hg_col using hsurj
      let gZ : W → (Z : Set ↥H.edges) := fun w ↦
        ⟨⟨(g w).1, (mem_filter.mp (g w).2).1⟩, (mem_filter.mp (hg_mem w)).2⟩
      have hgZ_inj : Function.Injective gZ := fun w₁ w₂ hEq ↦ by
        have hg_eq : g w₁ = g w₂ := Subtype.ext (Subtype.mk.inj (Subtype.mk.inj hEq))
        rw [← hg_col w₁, ← hg_col w₂, hg_eq]
      apply hfree
      refine ⟨⟨⟨gZ, fun {w₁ w₂} hadj ↦ ?_⟩, hgZ_inj⟩⟩
      have hg_ne : (gZ w₁).1 ≠ (gZ w₂).1 := fun hEq ↦ F.ne_of_adj hadj (hgZ_inj (Subtype.ext hEq))
      change (colorGraph χ).Adj (gZ w₁).1 (gZ w₂).1
      refine ⟨hg_ne, v, (g w₁).2, (g w₂).2, ?_⟩
      change F.Adj (χ v (g w₁)) (χ v (g w₂))
      rw [hg_col w₁, hg_col w₂]; exact hadj
    calc #(badFor Z)
        ≤ #(Fintype.piFinset localBad) := card_le_card hsub_pi
      _ = ∏ v : Fin N, #(localBad v) := Fintype.card_piFinset localBad
      _ ≤ ∏ v : Fin N, (t * ((t - 1) ^ #(Zv v) * t ^ (#(inc v) - #(Zv v)))) := by
          refine Finset.prod_le_prod fun v _ ↦ ?_
          simpa [localBad, ← ht_eq, Fintype.card_coe] using
            card_filter_exists_forall_ne_le (W := W) (Zv v)
      _ = (∏ _v : Fin N, t) *
            ((∏ v : Fin N, (t - 1) ^ #(Zv v)) * (∏ v : Fin N, t ^ (#(inc v) - #(Zv v)))) := by
          rw [prod_mul_distrib, prod_mul_distrib]
      _ = t ^ N * (t - 1) ^ (R * N) * t ^ (R * M - R * N) := by
          rw [prod_const, card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum,
            Finset.prod_pow_eq_pow_sum, hsum_Zv, hsum_compl, mul_assoc]
  let allBad : Finset Ω := ((univ : Finset ↥H.edges).powersetCard N).biUnion badFor
  have hallBad_le :
      #allBad ≤ M.choose N * (t ^ N * (t - 1) ^ (R * N) * t ^ (R * M - R * N)) := by
    calc #allBad
        ≤ ∑ Z ∈ (univ : Finset ↥H.edges).powersetCard N, #(badFor Z) := card_biUnion_le
      _ ≤ ∑ _Z ∈ (univ : Finset ↥H.edges).powersetCard N,
            (t ^ N * (t - 1) ^ (R * N) * t ^ (R * M - R * N)) :=
          sum_le_sum fun Z hZ ↦ hbad_card Z hZ
      _ = M.choose N * (t ^ N * (t - 1) ^ (R * N) * t ^ (R * M - R * N)) := by
          rw [sum_const, card_powersetCard, card_univ, Fintype.card_coe, ← hM_eq, smul_eq_mul]
  have hstrict_base := choose_mul_pow_lt_pow_of_log_le (by omega) ht2 hM_lt_N2 hR_bound
  have hallBad_lt : #allBad < #(univ : Finset Ω) := by
    have hRN_le_RM : R * N ≤ R * M := Nat.mul_le_mul_left R hNM
    have hmul_lt := Nat.mul_lt_mul_of_pos_right hstrict_base
      (Nat.pow_pos (n := R * M - R * N) (by omega : 0 < t))
    rw [← pow_add, Nat.add_sub_of_le hRN_le_RM] at hmul_lt
    rw [card_univ, hcard_Ω]
    exact hallBad_le.trans_lt (by simpa [mul_assoc] using hmul_lt)
  have hex_good : ∃ χ₀ : Ω, χ₀ ∉ allBad := by
    by_contra hall_in; push Not at hall_in
    have hle : #(univ : Finset Ω) ≤ #allBad := card_le_card fun χ _ ↦ hall_in χ
    omega
  obtain ⟨χ₀, hχ₀⟩ := hex_good
  have hM_card : Fintype.card ↥H.edges = M := by simp [hM_eq]
  let emb : Fin n ↪ ↥H.edges :=
    (Fin.castLEEmb (hM_card ▸ hnM)).trans (Fintype.equivFin ↥H.edges).symm.toEmbedding
  let Gn : SimpleGraph (Fin n) := (colorGraph χ₀).comap emb
  have hGn_free : (⊤ : SimpleGraph (Fin 3)).Free Gn := fun ⟨c⟩ ↦
    hK3_free χ₀ ⟨⟨⟨emb ∘ c, fun {i j} hij ↦ comap_adj.mp (c.toHom.map_adj hij)⟩,
      emb.injective.comp c.injective⟩⟩
  rw [erdosRogers_lt_iff_card_eq hnN]
  refine ⟨Gn, hGn_free, fun S hS ↦ ?_⟩
  let Z : Finset ↥H.edges := S.map emb
  have hZ_mem : Z ∈ (univ : Finset ↥H.edges).powersetCard N :=
    mem_powersetCard.mpr ⟨subset_univ Z, by rw [card_map, hS]⟩
  have hnot_bad : χ₀ ∉ badFor Z := fun hmem ↦ hχ₀ (mem_biUnion.mpr ⟨Z, hZ_mem, hmem⟩)
  have hcont : F ⊑ (colorGraph χ₀).induce (Z : Set ↥H.edges) := by
    by_contra hnc; exact hnot_bad (mem_filter.mpr ⟨mem_univ χ₀, hnc⟩)
  obtain ⟨cF⟩ := hcont
  let pull : ↥Z → ↥S := fun z ↦
    ⟨(Finset.mem_map.mp z.2).choose, (Finset.mem_map.mp z.2).choose_spec.1⟩
  have hpull_emb : ∀ z : ↥Z, emb (pull z).1 = z.1 :=
    fun z ↦ (Finset.mem_map.mp z.2).choose_spec.2
  have hpull_inj : Function.Injective pull := fun z₁ z₂ hEq ↦
    Subtype.ext (by rw [← hpull_emb z₁, ← hpull_emb z₂, congrArg Subtype.val hEq])
  refine ⟨⟨⟨pull ∘ cF, fun {w₁ w₂} hadj ↦ ?_⟩, hpull_inj.comp cF.injective⟩⟩
  have hadjZ := cF.toHom.map_adj hadj
  change (colorGraph χ₀).Adj (emb (pull (cF w₁)).1) (emb (pull (cF w₂)).1)
  rw [hpull_emb, hpull_emb]; exact comap_adj.mp hadjZ

end CliqueBlowupReduction

/-! ### 2. Asymptotics of $f_{F, K_3}(n)$ for Triangle-Free Graphs -/

section TriangleFreeAsymptotics

private lemma real_log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  conv_lhs => rw [← hsq, Real.log_pow, Nat.cast_ofNat]
  linarith

private lemma real_log_le_four_mul_sqrt_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have hsq : (Real.sqrt x) ^ 2 = x := Real.sq_sqrt hx.le
  have h1 := real_log_le_two_mul_sqrt (Real.sqrt_pos.mpr hx)
  conv_lhs => rw [← hsq, Real.log_pow, Nat.cast_ofNat]
  linarith

private lemma tendsto_sqrt_log_log_div_log :
    Tendsto (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
      atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ, B = Real.exp ((max 2 (4 / ε)) ^ 4) := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀_eq⟩ : ∃ N₀ : ℕ, N₀ = ⌈B⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hB_pos : 0 < B := hB_eq ▸ Real.exp_pos _
  have hB_le_n : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ n))
  obtain ⟨Ln, hLn_eq⟩ : ∃ Ln : ℝ, Ln = Real.log (n : ℝ) := ⟨_, rfl⟩
  have hmax4_le_Ln : (max 2 (4 / ε)) ^ 4 ≤ Ln := by
    have hlog := Real.log_le_log hB_pos hB_le_n
    rw [hB_eq, Real.log_exp] at hlog
    exact hLn_eq ▸ hlog
  have hLn_ge16 : 16 ≤ Ln := by
    have h16 : (16 : ℝ) ≤ (max 2 (4 / ε)) ^ 4 :=
      (show (16 : ℝ) = 2 ^ 4 by norm_num) ▸ pow_le_pow_left₀ zero_le_two (le_max_left _ _) 4
    exact h16.trans hmax4_le_Ln
  obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = Real.sqrt (Real.sqrt Ln) := ⟨_, rfl⟩
  have hq2_eq : q ^ 2 = Real.sqrt Ln := by rw [hq_eq, Real.sq_sqrt (Real.sqrt_nonneg Ln)]
  have hq4_eq : q ^ 4 = Ln := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = Ln := by rw [hq2_eq, Real.sq_sqrt (by linarith)]
  have hmax_le_q : max 2 (4 / ε) ≤ q := by
    have hsq1 : (max 2 (4 / ε)) ^ 2 ≤ Real.sqrt Ln :=
      Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact hmax4_le_Ln)
    exact hq_eq ▸ Real.le_sqrt_of_sq_le hsq1
  have hq_ge2 : 2 ≤ q := (le_max_left 2 (4 / ε)).trans hmax_le_q
  have h4_div_ε_le_q : 4 / ε ≤ q := (le_max_right 2 (4 / ε)).trans hmax_le_q
  have hlogLn_le : Real.log Ln ≤ 4 * q := hq_eq ▸ real_log_le_four_mul_sqrt_sqrt (by linarith)
  have hdiv_le_sq : Real.log Ln / Ln ≤ (2 / q) ^ 2 := by
    have hq4_pos : 0 < q ^ 4 := by positivity
    have hq_le_q2 : q ≤ q ^ 2 := by nlinarith only [hq_ge2]
    calc Real.log Ln / Ln = Real.log Ln / q ^ 4 := by rw [hq4_eq]
      _ ≤ (4 * q) / q ^ 4 := by gcongr
      _ ≤ (4 * q ^ 2) / q ^ 4 := by gcongr
      _ = (2 / q) ^ 2 := by
          have hq_ne : q ≠ 0 := by linarith
          field_simp
          ring
  have hsqrt_le : Real.sqrt (Real.log Ln / Ln) ≤ 2 / q :=
    (Real.sqrt_le_sqrt hdiv_le_sq).trans_eq (Real.sqrt_sq (by positivity))
  have h2q_lt_ε : 2 / q < ε := by
    have hq_pos : 0 < q := by linarith
    rw [div_lt_iff₀ hq_pos]
    have h4 : 4 ≤ q * ε := (div_le_iff₀ hε).mp h4_div_ε_le_q
    linarith
  rw [← hLn_eq, Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact hsqrt_le.trans_lt h2q_lt_ε

/-- Asymptotic parameter selection: given `t ≥ 2` and sufficiently large `n`, setting
`N = ⌈exp ((1 / 2) * log n + 9 * √(log n * log log n))⌉₊` and `R = ⌈3 * t * log N⌉₊` produces a
linear triangle-free `R`-uniform hypergraph `H` on `Fin N` with `n ≤ #H.edges` and
`t * (2 * log N + log t) ≤ R`. -/
private lemma exists_hypergraph_for_large_n {t n : ℕ} (ht2 : 2 ≤ t)
    (hB_exp : Real.exp (37 ^ 4) ≤ (n : ℝ)) (hB_12t : Real.exp (12 * (t : ℝ)) ≤ (n : ℝ))
    (hB_36t2 : (((36 * t ^ 2) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ)) :
    ∃ (R N : ℕ) (H : UniformHypergraph R (Fin N)),
      3 ≤ R ∧ 3 ≤ N ∧ IsLinear H ∧ IsTriangleFree H ∧ n ≤ #H.edges ∧
        (t : ℝ) * (2 * Real.log (N : ℝ) + Real.log (t : ℝ)) ≤ (R : ℝ) ∧
        Real.log (N : ℝ) ≤ (1 / 2) * Real.log (n : ℝ) +
          10 * Real.sqrt (Real.log (n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans_le hB_exp
  obtain ⟨Ln, hLn_eq⟩ : ∃ Ln : ℝ, Ln = Real.log (n : ℝ) := ⟨_, rfl⟩
  have h37_4_le_Ln : (37 : ℝ) ^ 4 ≤ Ln := by
    have h := Real.log_le_log (Real.exp_pos _) hB_exp; rwa [Real.log_exp, ← hLn_eq] at h
  have h12t_le_Ln : 12 * (t : ℝ) ≤ Ln := by
    have h := Real.log_le_log (Real.exp_pos _) hB_12t; rwa [Real.log_exp, ← hLn_eq] at h
  have hLn_ge : (1874161 : ℝ) ≤ Ln := (by norm_num : (1874161 : ℝ) ≤ (37 : ℝ) ^ 4).trans h37_4_le_Ln
  have hLn_pos : 0 < Ln := by linarith
  obtain ⟨q, hq_eq⟩ : ∃ q : ℝ, q = Real.sqrt (Real.sqrt Ln) := ⟨_, rfl⟩
  have hq2_eq : q ^ 2 = Real.sqrt Ln := by rw [hq_eq, Real.sq_sqrt (Real.sqrt_nonneg Ln)]
  have hq4_eq : q ^ 4 = Ln := by
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ = Ln := by rw [hq2_eq, Real.sq_sqrt hLn_pos.le]
  have hq_ge37 : 37 ≤ q := hq_eq ▸ Real.le_sqrt_of_sq_le
    (Real.le_sqrt_of_sq_le (by rw [← pow_mul]; exact h37_4_le_Ln))
  have hlogLn_gt1 : 1 < Real.log Ln :=
    (Real.lt_log_iff_exp_lt hLn_pos).mpr (Real.exp_one_lt_d9.trans (by linarith))
  have hlogLn_le_4q : Real.log Ln ≤ 4 * q := hq_eq ▸ real_log_le_four_mul_sqrt_sqrt hLn_pos
  obtain ⟨sn, hsn_eq⟩ : ∃ sn : ℝ, sn = Real.sqrt (Ln * Real.log Ln) := ⟨_, rfl⟩
  have hsn_ge1 : 1 ≤ sn :=
    hsn_eq ▸ Real.le_sqrt_of_sq_le (by nlinarith only [hLn_ge, hlogLn_gt1])
  have hsn_le_2q3 : sn ≤ 2 * q ^ 3 := by
    have hq_le_q2 : q ≤ q ^ 2 := by nlinarith only [hq_ge37]
    have hprod_le : Ln * Real.log Ln ≤ (2 * q ^ 3) ^ 2 := by
      calc Ln * Real.log Ln = q ^ 4 * Real.log Ln := by rw [hq4_eq]
        _ ≤ q ^ 4 * (4 * q) := by gcongr
        _ = 4 * (q ^ 4 * q) := by ring
        _ ≤ 4 * (q ^ 4 * q ^ 2) := by gcongr
        _ = (2 * q ^ 3) ^ 2 := by ring
    exact hsn_eq ▸ (Real.sqrt_le_sqrt hprod_le).trans_eq (Real.sqrt_sq (by positivity))
  obtain ⟨un, hun_eq⟩ : ∃ un : ℝ, un = (1 / 2) * Ln + 9 * sn := ⟨_, rfl⟩
  obtain ⟨N, hN_eq⟩ : ∃ N : ℕ, N = ⌈Real.exp un⌉₊ := ⟨_, rfl⟩
  have hexp_un_le_N : Real.exp un ≤ (N : ℝ) := hN_eq ▸ Nat.le_ceil (Real.exp un)
  have h36t2_le_N : 36 * t ^ 2 ≤ N := by
    have h2 : (n : ℝ) = (Real.exp ((1 / 2) * Ln)) ^ 2 := by
      rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((1 / 2) * Ln) = Ln by ring, hLn_eq,
        Real.exp_log hn_pos]
    have hsq_le : ((36 * t ^ 2 : ℕ) : ℝ) ^ 2 ≤ (Real.exp ((1 / 2) * Ln)) ^ 2 := by
      have h1 := hB_36t2; push_cast at h1 ⊢; linarith
    have hbase := (abs_le_of_sq_le_sq' hsq_le (by positivity)).2
    exact_mod_cast (hbase.trans (Real.exp_le_exp.mpr (by linarith))).trans hexp_un_le_N
  have hN144 : 144 ≤ N := by have : 4 ≤ t ^ 2 := Nat.pow_le_pow_left ht2 2; omega
  have hN3 : 3 ≤ N := by omega
  have ht_le_N : t ≤ N := by have := Nat.le_self_pow (by decide : 2 ≠ 0) t; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  obtain ⟨z, hz_eq⟩ : ∃ z : ℝ, z = Real.log (N : ℝ) := ⟨_, rfl⟩
  have hun_le_z : un ≤ z := by
    have h := Real.log_le_log (Real.exp_pos un) hexp_un_le_N; rwa [Real.log_exp, ← hz_eq] at h
  have hz_ge_6t : 6 * (t : ℝ) ≤ z := by linarith
  have hz_ge_100 : 100 ≤ z := by linarith
  have hz_le_un1 : z ≤ un + 1 := by
    have hceil : (N : ℝ) < Real.exp un + 1 := hN_eq ▸ Nat.ceil_lt_add_one (Real.exp_pos un).le
    have hexp_un_gt1 : 1 < Real.exp un := Real.one_lt_exp_iff.mpr (by linarith)
    have hexp1_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hN_lt_exp : (N : ℝ) < Real.exp (un + 1) := by
      rw [Real.exp_add]; nlinarith only [hceil, hexp_un_gt1, hexp1_gt2]
    exact hz_eq ▸ (Real.log_lt_log hN_pos hN_lt_exp).le.trans_eq (Real.log_exp (un + 1))
  have hz_le_Ln : z ≤ Ln := by
    have : 37 * q ^ 3 ≤ Ln := (mul_le_mul_of_nonneg_right hq_ge37 (by positivity)).trans_eq
      ((by ring : q * q ^ 3 = q ^ 4).trans hq4_eq)
    linarith
  obtain ⟨R, hR_eq⟩ : ∃ R : ℕ, R = ⌈3 * (t : ℝ) * z⌉₊ := ⟨_, rfl⟩
  have h3tz_le_R : 3 * (t : ℝ) * z ≤ (R : ℝ) := hR_eq ▸ Nat.le_ceil _
  have hR_lt_3tz1 : (R : ℝ) < 3 * (t : ℝ) * z + 1 := hR_eq ▸ Nat.ceil_lt_add_one (by positivity)
  have ht2_real : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
  have hR3 : 3 ≤ R := by
    have h600 : (600 : ℝ) ≤ (R : ℝ) := by nlinarith only [h3tz_le_R, ht2_real, hz_ge_100]
    have : 600 ≤ R := Nat.cast_le.mp h600; omega
  have hRN : R ≤ N := by
    rw [hR_eq, Nat.ceil_le]
    have h6t_le_sqrtN : 6 * (t : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by
      have hcast : ((36 * t ^ 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h36t2_le_N
      push_cast at hcast; linarith)
    have hz_le_2sqrtN : z ≤ 2 * Real.sqrt (N : ℝ) := hz_eq ▸ real_log_le_two_mul_sqrt hN_pos
    calc 3 * (t : ℝ) * z ≤ 3 * (t : ℝ) * (2 * Real.sqrt (N : ℝ)) := by gcongr
      _ = (6 * (t : ℝ)) * Real.sqrt (N : ℝ) := by ring
      _ ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) := by gcongr
      _ = (N : ℝ) := Real.mul_self_sqrt hN_pos.le
  have hlogN_le_R : Real.log (N : ℝ) ≤ (R : ℝ) := by
    rw [← hz_eq]; nlinarith only [h3tz_le_R, ht2_real, hz_ge_100]
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hlogR_pos : 0 < Real.log (R : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < R))
  have hlogR_le_2logz : Real.log (R : ℝ) ≤ 2 * Real.log z := by
    have hR_le_z2 : (R : ℝ) ≤ z ^ 2 := by nlinarith only [hR_lt_3tz1, hz_ge_6t, hz_ge_100]
    exact (Real.log_le_log hR_pos hR_le_z2).trans_eq (by rw [Real.log_pow, Nat.cast_ofNat])
  obtain ⟨H, hH_lin, hH_tri, hH_edges⟩ :=
    exists_linear_triangleFree_uniformHypergraph hR3 hN3 hRN hlogN_le_R
  have hn_le_edges : n ≤ #H.edges := by
    have hdenom_eq : (R : ℝ) ^ (8 * Real.sqrt (Real.logb (R : ℝ) (N : ℝ))) =
        Real.exp (8 * Real.sqrt (z * Real.log (R : ℝ))) := by
      rw [Real.rpow_def_of_pos hR_pos]; congr 1; rw [hz_eq, Real.logb, ← hz_eq]
      have h1 : Real.log (R : ℝ) = Real.sqrt (Real.log (R : ℝ) ^ 2) :=
        (Real.sqrt_sq hlogR_pos.le).symm
      have hsq_eq : Real.sqrt (z / Real.log (R : ℝ)) * Real.log (R : ℝ) =
          Real.sqrt (z * Real.log (R : ℝ)) := by
        conv_lhs => arg 2; rw [h1]
        rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
      linarith
    have hlogz_pos : 0 < Real.log z := Real.log_pos (by linarith)
    have hsqrt_zlogR : 8 * Real.sqrt (z * Real.log (R : ℝ)) ≤ 16 * sn := by
      have hzlogz_le : z * Real.log z ≤ Ln * Real.log Ln :=
        mul_le_mul hz_le_Ln (Real.log_le_log (by linarith) hz_le_Ln) hlogz_pos.le hLn_pos.le
      have hsqrt_zlogz : Real.sqrt (z * Real.log z) ≤ sn := hsn_eq ▸ Real.sqrt_le_sqrt hzlogz_le
      have h4zlogz : z * Real.log (R : ℝ) ≤ (2 * Real.sqrt (z * Real.log z)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith only [hlogR_le_2logz, hz_ge_100, hlogz_pos]
      have hle2 := (Real.sqrt_le_sqrt h4zlogz).trans_eq (Real.sqrt_sq (by positivity))
      linarith
    have hN2_ge : Real.exp (Ln + 18 * sn) ≤ (N : ℝ) ^ 2 := by
      have hN2_exp : (N : ℝ) ^ 2 = Real.exp (2 * z) := by
        rw [hz_eq, show (2 : ℝ) * Real.log (N : ℝ) = ((2 : ℕ) : ℝ) * Real.log (N : ℝ) by norm_num,
          Real.exp_nat_mul, Real.exp_log hN_pos]
      rw [hN2_exp]; exact Real.exp_le_exp.mpr (by linarith)
    have hn_real_le : (n : ℝ) ≤ (#H.edges : ℝ) := by
      calc (n : ℝ) = Real.exp Ln := by rw [hLn_eq, Real.exp_log hn_pos]
        _ ≤ Real.exp (Ln + 2 * sn) := Real.exp_le_exp.mpr (by linarith)
        _ = Real.exp (Ln + 18 * sn) / Real.exp (16 * sn) := by rw [← Real.exp_sub]; congr 1; ring
        _ ≤ (N : ℝ) ^ 2 / (R : ℝ) ^ (8 * Real.sqrt (Real.logb (R : ℝ) (N : ℝ))) := by
            rw [hdenom_eq]
            exact div_le_div₀ (by positivity) hN2_ge (Real.exp_pos _)
              (Real.exp_le_exp.mpr hsqrt_zlogR)
        _ ≤ (#H.edges : ℝ) := hH_edges
    exact_mod_cast hn_real_le
  have hR_bound : (t : ℝ) * (2 * Real.log (N : ℝ) + Real.log (t : ℝ)) ≤ (R : ℝ) := by
    rw [← hz_eq]
    have hlogt_le_z : Real.log (t : ℝ) ≤ z :=
      hz_eq ▸ Real.log_le_log (by positivity) (by exact_mod_cast ht_le_N)
    nlinarith only [h3tz_le_R, hlogt_le_z, ht2_real]
  refine ⟨R, N, H, hR3, hN3, hH_lin, hH_tri, hn_le_edges, hR_bound, ?_⟩
  rw [← hz_eq, ← hLn_eq, ← hsn_eq]; linarith

/-- Eventual universal-constant log-ratio bound for `erdosRogers F K₃ n` with constant `10`. -/
private lemma eventually_abs_log_erdosRogers_div_log_sub_half_le {W : Type u} [Finite W]
    (F : SimpleGraph W) (hF_free : (⊤ : SimpleGraph (Fin 3)).Free F)
    (hF_edge : F.edgeSet.Nonempty) :
    ∀ᶠ n : ℕ in atTop,
      16 ≤ Real.log (n : ℝ) ∧
        1 ≤ erdosRogers F (⊤ : SimpleGraph (Fin 3)) n ∧
        |Real.log (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) / Real.log (n : ℝ) - 1 / 2| ≤
          10 * Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
  classical
  cases nonempty_fintype W
  obtain ⟨e₀, he₀⟩ := id hF_edge
  have hW_two : ∃ u₀ v₀ : W, F.Adj u₀ v₀ ∧ u₀ ≠ v₀ := by
    induction e₀ using Sym2.ind with
    | _ u₀ v₀ =>
      have hadj : F.Adj u₀ v₀ := by simpa using he₀
      exact ⟨u₀, v₀, hadj, F.ne_of_adj hadj⟩
  obtain ⟨u₀, v₀, hadj₀, huv₀⟩ := hW_two
  have : Nonempty W := ⟨u₀⟩
  obtain ⟨t, ht_eq⟩ : ∃ t : ℕ, t = Fintype.card W := ⟨_, rfl⟩
  have ht2 : 2 ≤ t := by
    have hgt1 : 1 < Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, huv₀⟩
    omega
  obtain ⟨B, hB_eq⟩ : ∃ B : ℝ,
      B = max (Real.exp (37 ^ 4))
            (max (Real.exp (12 * (t : ℝ))) (((36 * t ^ 2) ^ 2 : ℕ) : ℝ)) := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀_eq⟩ : ∃ N₀ : ℕ, N₀ = ⌈B⌉₊ + 2 := ⟨_, rfl⟩
  rw [eventually_atTop]
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hB_le_n : B ≤ (n : ℝ) :=
    (Nat.le_ceil B).trans (by exact_mod_cast (by omega : ⌈B⌉₊ ≤ n))
  have hB_exp : Real.exp (37 ^ 4) ≤ (n : ℝ) := (hB_eq ▸ le_max_left _ _).trans hB_le_n
  have hB_12t : Real.exp (12 * (t : ℝ)) ≤ (n : ℝ) :=
    (hB_eq ▸ (le_max_left _ _).trans (le_max_right _ _)).trans hB_le_n
  have hB_36t2 : (((36 * t ^ 2) ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) :=
    (hB_eq ▸ (le_max_right _ _).trans (le_max_right _ _)).trans hB_le_n
  obtain ⟨R, N, H, hR3, hN3, hH_lin, hH_tri, hn_edges, hR_bound, hlogN_ub⟩ :=
    exists_hypergraph_for_large_n ht2 hB_exp hB_12t hB_36t2
  have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos _).trans_le hB_exp
  obtain ⟨Ln, hLn_eq⟩ : ∃ Ln : ℝ, Ln = Real.log (n : ℝ) := ⟨_, rfl⟩
  have hLn_ge16 : 16 ≤ Ln := by
    have hlog := Real.log_le_log (Real.exp_pos _) hB_exp
    rw [Real.log_exp] at hlog
    exact hLn_eq ▸ (by norm_num : (16 : ℝ) ≤ (37 : ℝ) ^ 4).trans hlog
  have hLn_pos : 0 < Ln := by linarith
  have hlogLn_gt1 : 1 < Real.log Ln :=
    (Real.lt_log_iff_exp_lt hLn_pos).mpr (Real.exp_one_lt_d9.trans (by linarith))
  obtain ⟨sn, hsn_eq⟩ : ∃ sn : ℝ, sn = Real.sqrt (Ln * Real.log Ln) := ⟨_, rfl⟩
  have hsn_ge1 : 1 ≤ sn :=
    hsn_eq ▸ Real.le_sqrt_of_sq_le (by nlinarith only [hLn_ge16, hlogLn_gt1])
  have hR_bound_W :
      (Nat.card W : ℝ) * (2 * Real.log (N : ℝ) + Real.log (Nat.card W : ℝ)) ≤ (R : ℝ) := by
    rw [Nat.card_eq_fintype_card, ← ht_eq]; exact hR_bound
  have hfn_lt_N : erdosRogers F (⊤ : SimpleGraph (Fin 3)) n < N :=
    erdosRogers_lt_of_linear_triangleFree_uniformHypergraph F hF_free hF_edge hR3 hN3 hH_lin
      hH_tri hn_edges hR_bound_W
  obtain ⟨fn, hfn_eq⟩ : ∃ fn : ℕ, fn = erdosRogers F (⊤ : SimpleGraph (Fin 3)) n := ⟨_, rfl⟩
  have hfn_ge1 : 1 ≤ fn :=
    hfn_eq ▸ one_le_erdosRogers_of_edge (⊤ : SimpleGraph (Fin 3)) hF_edge (by omega)
  have hfn_pos : (0 : ℝ) < (fn : ℝ) := by positivity
  have hlog_fn_ub : Real.log (fn : ℝ) ≤ (1 / 2) * Ln + 10 * sn := by
    have hfn_le_N : (fn : ℝ) ≤ (N : ℝ) := by rw [hfn_eq]; exact_mod_cast hfn_lt_N.le
    calc Real.log (fn : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hfn_pos hfn_le_N
      _ ≤ (1 / 2) * Ln + 10 * sn := by simpa [← hLn_eq, ← hsn_eq] using hlogN_ub
  have hK2_sub_F : (⊤ : SimpleGraph (Fin 2)) ⊑ F := by
    let g2 : Fin 2 → W := fun i ↦ if i = 0 then u₀ else v₀
    have hg2_inj : Function.Injective g2 := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [g2] at hij
      · rfl
      · exact absurd hij huv₀
      · exact absurd hij.symm huv₀
      · rfl
    refine ⟨⟨⟨g2, fun {i j} hij ↦ ?_⟩, hg2_inj⟩⟩
    fin_cases i <;> fin_cases j <;> simp only [top_adj, ne_eq, not_true_eq_false] at hij
    · exact hadj₀
    · exact hadj₀.symm
  have hlog_fn_lb : (1 / 2) * Ln - 10 * sn ≤ Real.log (fn : ℝ) := by
    have hmono : erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) n ≤ fn :=
      hfn_eq ▸ erdosRogers_mono_left (⊤ : SimpleGraph (Fin 3)) hK2_sub_F n
    have hn_le_2fn2 : n ≤ 2 * fn ^ 2 :=
      (le_two_mul_erdosRogers_completeGraph_two_three_sq n).trans
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hmono 2))
    have hn_le_real : (n : ℝ) ≤ 2 * (fn : ℝ) ^ 2 := by exact_mod_cast hn_le_2fn2
    have hLn_le : Ln ≤ Real.log 2 + 2 * Real.log (fn : ℝ) := by
      calc Ln = Real.log (n : ℝ) := hLn_eq
        _ ≤ Real.log (2 * (fn : ℝ) ^ 2) := Real.log_le_log hn_pos hn_le_real
        _ = Real.log 2 + Real.log ((fn : ℝ) ^ 2) := Real.log_mul two_ne_zero (by positivity)
        _ = Real.log 2 + 2 * Real.log (fn : ℝ) := by rw [Real.log_pow, Nat.cast_ofNat]
    have hlog2_lt1 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    linarith
  have hsn_div_Ln : sn / Ln = Real.sqrt (Real.log Ln / Ln) := by
    have hLn_sqrt : Ln = Real.sqrt (Ln ^ 2) := (Real.sqrt_sq hLn_pos.le).symm
    have hnn : 0 ≤ Ln * Real.log Ln := mul_nonneg hLn_pos.le (by linarith)
    rw [hsn_eq]
    conv_lhs => arg 2; rw [hLn_sqrt]
    rw [← Real.sqrt_div hnn]; congr 1; field_simp
  refine ⟨hLn_eq ▸ hLn_ge16, hfn_eq ▸ hfn_ge1, ?_⟩
  rw [← hfn_eq, ← hLn_eq, ← hsn_div_Ln, abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hLn_pos]
    have : (-10 * (sn / Ln) + 1 / 2) * Ln = (1 / 2) * Ln - 10 * sn := by field_simp; ring
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hLn_pos]
    have : (10 * (sn / Ln) + 1 / 2) * Ln = (1 / 2) * Ln + 10 * sn := by field_simp; ring
    linarith

/-- Explicit asymptotic power bounds for $f_{F, K_3}(n)$: for any finite triangle-free graph `F`
containing at least one edge, there exists `C > 0` such that eventually for large `n`,
$$n^{1/2 - C \sqrt{\log \log n / \log n}} \le f_{F, K_3}(n) \le
  n^{1/2 + C \sqrt{\log \log n / \log n}}.$$ -/
theorem erdosRogers_completeGraph_three_rpow_bounds {W : Type u} [Finite W]
    (F : SimpleGraph W) (hF_free : (⊤ : SimpleGraph (Fin 3)).Free F)
    (hF_edge : F.edgeSet.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((1 : ℝ) / 2 -
          C * Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ≤
        (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) ∧
      (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) ≤
        (n : ℝ) ^ ((1 : ℝ) / 2 +
          C * Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) := by
  refine ⟨10, by norm_num, ?_⟩
  filter_upwards [eventually_abs_log_erdosRogers_div_log_sub_half_le F hF_free hF_edge] with
    n ⟨hLn16, hfn1, habs⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    by_contra! hle
    have hn0 : n = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg n)
    simp [hn0] at hLn16; linarith
  have hLn_pos : 0 < Real.log (n : ℝ) := by linarith
  have hfn_pos : (0 : ℝ) < (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) := by positivity
  rcases abs_le.mp habs with ⟨hlb, hub⟩
  constructor
  · rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hfn_pos, Real.exp_le_exp]
    have h1 : -10 * Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) + 1 / 2 ≤
        Real.log (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) / Real.log (n : ℝ) := by linarith
    have h2 := (le_div_iff₀ hLn_pos).mp h1
    linarith
  · rw [Real.rpow_def_of_pos hn_pos, ← Real.exp_log hfn_pos, Real.exp_le_exp]
    have h1 : Real.log (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) / Real.log (n : ℝ) ≤
        10 * Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) + 1 / 2 := by linarith
    have h2 := (div_le_iff₀ hLn_pos).mp h1
    linarith

/-- Big-$O$ exponent asymptotic for $f_{F, K_3}(n)$: for any finite triangle-free graph `F`
containing at least one edge,
$$\left|\frac{\log f_{F, K_3}(n)}{\log n} - \frac{1}{2}\right| =
  O\left(\sqrt{\frac{\log \log n}{\log n}}\right)$$
as $n \to \infty$. -/
theorem isBigO_abs_log_erdosRogers_completeGraph_three_div_log_sub_half {W : Type u} [Finite W]
    (F : SimpleGraph W) (hF_free : (⊤ : SimpleGraph (Fin 3)).Free F)
    (hF_edge : F.edgeSet.Nonempty) :
    (fun n : ℕ ↦
        |Real.log (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) / Real.log (n : ℝ) - 1 / 2|)
      =O[atTop]
        (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) := by
  refine Asymptotics.IsBigO.of_bound 10 ?_
  filter_upwards [eventually_abs_log_erdosRogers_div_log_sub_half_le F hF_free hF_edge] with
    n ⟨_, _, habs⟩
  simp only [Real.norm_eq_abs, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact habs

/-- Limit of the normalized logarithmic Erdős–Rogers exponent: for any finite triangle-free graph
`F` containing at least one edge, $\log f_{F, K_3}(n) / \log n \to 1 / 2$ as $n \to \infty$. -/
theorem tendsto_log_erdosRogers_completeGraph_three_div_log {W : Type u} [Finite W]
    (F : SimpleGraph W) (hF_free : (⊤ : SimpleGraph (Fin 3)).Free F)
    (hF_edge : F.edgeSet.Nonempty) :
    Tendsto
      (fun n : ℕ ↦ Real.log (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) / Real.log (n : ℝ))
      atTop (nhds (1 / 2)) := by
  have hzero : Tendsto
      (fun n : ℕ ↦
        Real.log (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) / Real.log (n : ℝ) - 1 / 2)
      atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h10 : Tendsto
        (fun n : ℕ ↦ 10 * Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))
        atTop (nhds 0) := by
      simpa using tendsto_sqrt_log_log_div_log.const_mul 10
    filter_upwards [eventually_abs_log_erdosRogers_div_log_sub_half_le F hF_free hF_edge,
      (Metric.tendsto_nhds.mp h10) ε hε] with n ⟨_, _, habs⟩ hlt
    rw [Real.dist_eq, sub_zero] at hlt ⊢
    rw [abs_of_nonneg (by positivity)] at hlt
    exact habs.trans_lt hlt
  simpa using hzero.add_const ((1 : ℝ) / 2)

/-- Asymptotic equivalence $f_{F, K_3}(n) = f_{K_2, K_3}(n)^{1 + o(1)}$: for any finite
triangle-free graph `F` containing at least one edge,
$$\frac{\log f_{F, K_3}(n)}{\log f_{K_2, K_3}(n)} \to 1$$
as $n \to \infty$. -/
theorem tendsto_log_erdosRogers_completeGraph_three_div_log_completeGraph_two {W : Type u}
    [Finite W] (F : SimpleGraph W) (hF_free : (⊤ : SimpleGraph (Fin 3)).Free F)
    (hF_edge : F.edgeSet.Nonempty) :
    Tendsto
      (fun n : ℕ ↦
        Real.log (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) /
          Real.log (erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) n : ℝ))
      atTop (nhds 1) := by
  have hK2_free : (⊤ : SimpleGraph (Fin 3)).Free (⊤ : SimpleGraph (Fin 2)) := by
    rintro ⟨c⟩
    have hcard := Fintype.card_le_of_injective c c.injective
    simp at hcard
  have hK2_edge : (⊤ : SimpleGraph (Fin 2)).edgeSet.Nonempty := ⟨s(0, 1), by simp⟩
  have hF_lim := tendsto_log_erdosRogers_completeGraph_three_div_log F hF_free hF_edge
  have hK2_lim := tendsto_log_erdosRogers_completeGraph_three_div_log
    (⊤ : SimpleGraph (Fin 2)) hK2_free hK2_edge
  have hdiv : Tendsto
      (fun n : ℕ ↦
        (Real.log (erdosRogers F (⊤ : SimpleGraph (Fin 3)) n : ℝ) / Real.log (n : ℝ)) /
          (Real.log (erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) n : ℝ) /
            Real.log (n : ℝ)))
      atTop (nhds 1) := by
    have h := hF_lim.div hK2_lim (by norm_num : ((1 : ℝ) / 2) ≠ 0)
    norm_num at h
    exact h
  refine hdiv.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
  exact div_div_div_cancel_right₀ hlog_ne _ _

end TriangleFreeAsymptotics

/-! ### 3. Concrete Non-Vacuity Benchmark on $C_5$ -/

section Benchmarks

/-- Non-vacuity benchmark on the `5`-cycle `cycleGraph 5`: `C₅` is triangle-free with at least one
edge, so both asymptotic conclusions for $f_{C_5, K_3}(n)$ apply unconditionally. -/
theorem cycleGraph_five_erdosRogers_completeGraph_three :
    (⊤ : SimpleGraph (Fin 3)).Free (cycleGraph 5) ∧
      (cycleGraph 5).edgeSet.Nonempty ∧
      ((fun n : ℕ ↦
          |Real.log (erdosRogers (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) n : ℝ) /
              Real.log (n : ℝ) - 1 / 2|)
        =O[atTop]
          (fun n : ℕ ↦ Real.sqrt (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)))) ∧
      Tendsto
        (fun n : ℕ ↦
          Real.log (erdosRogers (cycleGraph 5) (⊤ : SimpleGraph (Fin 3)) n : ℝ) /
            Real.log (erdosRogers (⊤ : SimpleGraph (Fin 2)) (⊤ : SimpleGraph (Fin 3)) n : ℝ))
        atTop (nhds 1) := by
  have hC5_free : (⊤ : SimpleGraph (Fin 3)).Free (cycleGraph 5) := by
    rintro ⟨c⟩
    have h01 := c.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
    have h12 := c.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide)
    have h20 := c.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj 2 0 by decide)
    revert h01 h12 h20
    generalize c 0 = a, c 1 = b, c 2 = d
    fin_cases a <;> fin_cases b <;> fin_cases d <;> decide
  have hC5_edge : (cycleGraph 5).edgeSet.Nonempty := ⟨s(0, 1), by decide⟩
  exact ⟨hC5_free, hC5_edge,
    isBigO_abs_log_erdosRogers_completeGraph_three_div_log_sub_half (cycleGraph 5) hC5_free
      hC5_edge,
    tendsto_log_erdosRogers_completeGraph_three_div_log_completeGraph_two (cycleGraph 5) hC5_free
      hC5_edge⟩

end Benchmarks

end Papers.arxiv_2407_03121
