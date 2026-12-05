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

public import Papers.arxiv_2411_15579.HypergraphSubcritical

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Supercritical Regime for Degenerate Hypergraph $p$-Norm Turán Problems

This module formalizes the supercritical `p > 1 / (r - 1 - α)` bounds from Section 4 of
`arXiv:2411.15579` (*Phase transition of degenerate Turán problems in $p$-norms* by Jun Gao,
Xizhi Liu, Jie Ma, and Oleg Pikhurko), proved under standard Lean axioms inside
`namespace Papers.arxiv_2411_15579`.

## Main declarations

- `exists_min_part_coloring`: extraction of an `r`-partite member `F ∈ ℱ` achieving
  `familyPartitionCoverNum r ℱ` together with a `completeMultipartite s` host embedding.
- `claim_r_gp_p_large_U_upper`, `claim_r_gp_p_large_tilde_H`, `prop_r_graph_large_p`: supercritical
  `p > 1 / (r - 1 - α)` heavy-vertex and residual-hypergraph bounds and sharp leading constant
  `\tau_{\mathrm{part}}(\mathcal{F}) - 1 + o(1)`.

## Source correspondence

- `arXiv-version.tex`:
  - `\label{CLAIM:r-gp-p-large-U-upper}` (`lines 1057–1081`): `claim_r_gp_p_large_U_upper`.
  - `\label{CLAIM:r-gp-p-large-tilde-H}` (`lines 1083–1159`): `claim_r_gp_p_large_tilde_H`.
  - `\label{PROP:r-graph-large-p}` (`lines 1000–1177`): `prop_r_graph_large_p`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset Filter TauCeti

/-! ### Section 4: Supercritical regime -/

section LargeP

private lemma eventually_rpow_le_mul_rpow_of_lt {a b c : ℝ} (hab : a < b) (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ a ≤ c * (n : ℝ) ^ b := by
  have ht : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(b - a))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_le_nhds hc), eventually_ge_atTop 1] with n hn_le hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hmul := mul_le_mul_of_nonneg_right hn_le (Real.rpow_nonneg hn_pos.le b)
  rw [← Real.rpow_add hn_pos] at hmul
  simpa only [show -(b - a) + b = a by ring] using hmul

private lemma eventually_mul_rpow_lt_mul_rpow_of_lt {a b c₁ c₂ : ℝ} (hab : a < b)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) :
    ∀ᶠ n : ℕ in Filter.atTop, c₁ * (n : ℝ) ^ a < c₂ * (n : ℝ) ^ b := by
  filter_upwards [eventually_rpow_le_mul_rpow_of_lt hab (by positivity : 0 < (c₂ / 2) / (c₁ + 1)),
    eventually_ge_atTop 1] with n hn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hnb : 0 < (n : ℝ) ^ b := Real.rpow_pos_of_pos hn_pos b
  have h1 : (c₁ + 1) * (n : ℝ) ^ a ≤ (c₂ / 2) * (n : ℝ) ^ b := by
    have hmul := mul_le_mul_of_nonneg_left hn (by linarith : 0 ≤ c₁ + 1)
    have hne : c₁ + 1 ≠ 0 := by linarith
    exact hmul.trans_eq (by field_simp [hne])
  have h0 : c₁ * (n : ℝ) ^ a ≤ (c₁ + 1) * (n : ℝ) ^ a :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_pos.le a)
  have hhalf : (c₂ / 2) * (n : ℝ) ^ b < c₂ * (n : ℝ) ^ b :=
    mul_lt_mul_of_pos_right (by linarith) hnb
  linarith

private lemma choose_ge_mul_pow {k n : ℕ} (hn : 2 * k ≤ n) :
    (n : ℝ) ^ k / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤ (n.choose k : ℝ) := by
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_le_iff₀ (mul_pos h2_pos hfac_pos)]
  have hprod : (n : ℝ) ^ k / (2 : ℝ) ^ k ≤ ∏ i ∈ range k, ((n - i : ℕ) : ℝ) := by
    calc (n : ℝ) ^ k / (2 : ℝ) ^ k
        = ((n : ℝ) / 2) ^ k := (div_pow (n : ℝ) 2 k).symm
      _ = ∏ _i ∈ range k, ((n : ℝ) / 2) := by rw [prod_const, card_range]
      _ ≤ ∏ i ∈ range k, ((n - i : ℕ) : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
          have hi_lt : i < k := mem_range.mp hi
          rw [Nat.cast_sub (by omega : i ≤ n), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
          have h2i : (2 * i : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * i ≤ n)
          linarith
  have hdesc : ∏ i ∈ range k, ((n - i : ℕ) : ℝ) = (k.factorial : ℝ) * (n.choose k : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_prod_range n k).symm.trans
      (Nat.descFactorial_eq_factorial_mul_choose n k)
  calc (n : ℝ) ^ k
      = (n : ℝ) ^ k / (2 : ℝ) ^ k * (2 : ℝ) ^ k := by field_simp [h2_pos.ne']
    _ ≤ ((k.factorial : ℝ) * (n.choose k : ℝ)) * (2 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (hprod.trans_eq hdesc) h2_pos.le
    _ = (n.choose k : ℝ) * ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by ring

private lemma embeds_completeMultipartite_of_coloring {r : ℕ} {V : Type*} [Fintype V]
    {F : UniformHypergraph r V} {col : V → Fin r}
    (hcol : ∀ e ∈ F.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v) :
    F.Embeds (UniformHypergraph.completeMultipartite
      fun i : Fin r ↦ #(univ.filter fun v : V ↦ col v = i)) := by
  classical
  let s : Fin r → ℕ := fun i ↦ #(univ.filter fun v : V ↦ col v = i)
  let P : Fin r → Finset V := fun i ↦ univ.filter fun v : V ↦ col v = i
  let φ : (i : Fin r) → ↥(P i) ≃ Fin (s i) :=
    fun i ↦ Fintype.equivFinOfCardEq (by rw [Fintype.card_coe])
  let f : V → Σ i : Fin r, Fin (s i) := fun v ↦
    ⟨col v, φ (col v) ⟨v, mem_filter.mpr ⟨mem_univ v, rfl⟩⟩⟩
  have hcast : ∀ (i j : Fin r) (h : i = j) (x : ↥(P i)) (y : ↥(P j)),
      HEq (φ i x) (φ j y) → x.1 = y.1 := by
    rintro i _ rfl x y h; exact congrArg Subtype.val ((φ i).injective (eq_of_heq h))
  have hf_inj : Function.Injective f := fun u v hEq ↦ hcast (col u) (col v)
    (Sigma.ext_iff.mp hEq).1 _ _ (Sigma.ext_iff.mp hEq).2
  have hf_app : ∀ (x : V) (i : Fin r) (hx : col x = i),
      f x = ⟨i, φ i ⟨x, mem_filter.mpr ⟨mem_univ x, hx⟩⟩⟩ := by rintro x _ rfl; rfl
  refine UniformHypergraph.embeds_iff.mpr
    ⟨f, UniformHypergraph.isEmbed_iff.mpr ⟨hf_inj, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  have hex : ∀ i : Fin r, ∃ u ∈ e, col u = i := by
    have himg : e.image col = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn (hcol e he), F.edge_card e he, Fintype.card_fin]
    intro i; exact mem_image.mp (himg ▸ mem_univ i)
  choose u hu_mem hu_col using hex
  let g : (i : Fin r) → Fin (s i) :=
    fun i ↦ φ i ⟨u i, mem_filter.mpr ⟨mem_univ _, hu_col i⟩⟩
  rw [UniformHypergraph.mem_completeMultipartite_edges_iff]
  refine ⟨g, ?_⟩
  ext p
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨u i, hu_mem i, hf_app (u i) i (hu_col i)⟩
  · rintro ⟨v, hve, rfl⟩
    refine ⟨col v, ?_⟩
    have huv : u (col v) = v :=
      hcol e he (u (col v)) (hu_mem (col v)) v hve (hu_col (col v))
    have h1 : f (u (col v)) = ⟨col v, g (col v)⟩ := hf_app (u (col v)) (col v) (hu_col (col v))
    rw [huv] at h1
    exact h1.symm

/-- Extraction of a minimal-part `r`-partite member `F ∈ ℱ` realizing
`familyPartitionCoverNum r ℱ` together with an embedding into `completeMultipartite s`. -/
lemma exists_min_part_coloring {r : ℕ} (hr : 1 ≤ r)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hdeg : ∃ G ∈ ℱ, G.2.IsPartite) (hne : ∀ G ∈ ℱ, G.2.edges.Nonempty) :
    ∃ (m : ℕ) (F : UniformHypergraph r (Fin m)) (s : Fin r → ℕ),
      ⟨m, F⟩ ∈ ℱ ∧ (∀ i, 1 ≤ s i) ∧ s ⟨0, hr⟩ = UniformHypergraph.familyPartitionCoverNum r ℱ ∧
        F.Embeds (UniformHypergraph.completeMultipartite s) := by
  classical
  have hS_ne : ((fun G : Σ m : ℕ, UniformHypergraph r (Fin m) ↦ G.2.partitionCoverNum) ''
      {G ∈ ℱ | G.2.IsPartite}).Nonempty := by
    rcases hdeg with ⟨G, hG, hGp⟩; exact ⟨G.2.partitionCoverNum, G, ⟨hG, hGp⟩, rfl⟩
  rcases Nat.sInf_mem hS_ne with ⟨⟨m, F⟩, ⟨hFℱ, hFpart⟩, hFtau⟩
  rw [← UniformHypergraph.familyPartitionCoverNum_def] at hFtau
  have hS_col_ne : ((fun col : Fin m → Fin r ↦ #(univ.filter fun v ↦ col v = ⟨0, hr⟩)) ''
      {col : Fin m → Fin r | ∀ e ∈ F.edges, ∀ u ∈ e, ∀ v ∈ e, col u = col v → u = v}).Nonempty := by
    rcases UniformHypergraph.isPartite_iff.mp hFpart with ⟨c, hc⟩
    exact ⟨_, c, fun e he u hu v hv ↦ hc e he hu hv, rfl⟩
  have hmin := Nat.sInf_mem hS_col_ne
  rw [← F.partitionCoverNum_eq_sInf_coloring hr] at hmin
  rcases hmin with ⟨col, hcol, hcol_card⟩
  let s : Fin r → ℕ := fun i ↦ #(univ.filter fun v : Fin m ↦ col v = i)
  have hs_pos : ∀ i : Fin r, 1 ≤ s i := by
    rcases hne ⟨m, F⟩ hFℱ with ⟨e₀, he₀⟩
    have himg : e₀.image col = univ := by
      apply eq_univ_of_card
      rw [card_image_of_injOn (hcol e₀ he₀), F.edge_card e₀ he₀, Fintype.card_fin]
    intro i; rcases mem_image.mp (himg ▸ mem_univ i) with ⟨v, _, hcv⟩
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hcv⟩⟩
  exact ⟨m, F, s, hFℱ, hs_pos, hcol_card.trans hFtau, embeds_completeMultipartite_of_coloring hcol⟩

private lemma sum_degree_eq_sum_card_inter_large {r : ℕ} {V : Type*} [DecidableEq V]
    (H : UniformHypergraph r V) (U : Finset V) :
    ∑ u ∈ U, H.degree u = ∑ e ∈ H.edges, #(e ∩ U) := by
  have h1 : ∀ u ∈ U, H.degree u = ∑ e ∈ H.edges, if u ∈ e then 1 else 0 := fun u _ ↦ by
    rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, card_eq_sum_ones, sum_filter]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun e _ ↦ ?_
  rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]

/-- Upper bound on the number of high-degree vertices in an `ℱ`-free `r`-uniform hypergraph under
`ex(n, ℱ) = O(n ^ (1 + α))`. -/
theorem claim_r_gp_p_large_U_upper {r : ℕ} (hr : 2 ≤ r) {α : ℝ} (hα_hi : α < (r : ℝ) - 1)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + α))
    {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁)
    (hδ₂_lt : δ₁ + δ₁ / ((r : ℝ) - 1 - α) < 1) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ H : UniformHypergraph r (Fin n), H.IsFree ℱ →
      (#(univ.filter fun v : Fin n ↦ (n : ℝ) ^ ((r : ℝ) - 1 - δ₁) ≤ (H.degree v : ℝ)) : ℝ) ≤
        (n : ℝ) ^ (δ₁ + δ₁ / ((r : ℝ) - 1 - α)) := by
  let δ₂ : ℝ := δ₁ + δ₁ / ((r : ℝ) - 1 - α)
  have hgap_pos : 0 < (r : ℝ) - 1 - α := sub_pos.mpr hα_hi
  have hδ₂_pos : 0 < δ₂ := add_pos hδ₁_pos (div_pos hδ₁_pos hgap_pos)
  rcases hO.exists_pos with ⟨C, hC_pos, hC_bound⟩
  rw [Asymptotics.isBigOWith_iff, eventually_atTop] at hC_bound
  rcases hC_bound with ⟨N₀_raw, hN₀_raw⟩
  let N₀ : ℕ := max N₀_raw 1
  have hN₀ : ∀ m : ℕ, N₀ ≤ m →
      (UniformHypergraph.turanNumber r ℱ m : ℝ) ≤ C * (m : ℝ) ^ (1 + α) := fun m hm ↦ by
    have hb := hN₀_raw m ((le_max_left _ _).trans hm)
    rwa [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hb
  rcases prop_random_sample hr le_rfl (by norm_num : (0 : ℝ) < 1 / 2) with ⟨M₀, hM₀⟩
  let K_cst : ℝ := 2 * (r : ℝ) * C * max ((2 : ℝ) ^ (1 + α)) 1
  have hgrow_M : ∀ᶠ n : ℕ in Filter.atTop, ((max N₀ M₀ : ℕ) : ℝ) < (n : ℝ) ^ δ₂ := by
    simpa using eventually_mul_rpow_lt_mul_rpow_of_lt hδ₂_pos (Nat.cast_nonneg (max N₀ M₀))
      zero_lt_one
  have hsmall_n : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ δ₂ < (n : ℝ) / 2 := by
    filter_upwards [eventually_mul_rpow_lt_mul_rpow_of_lt hδ₂_lt zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    rwa [one_mul, Real.rpow_one, one_div_mul_eq_div] at hn
  have hbeat : ∀ᶠ n : ℕ in Filter.atTop,
      K_cst * (n : ℝ) ^ δ₁ < (n : ℝ) ^ (δ₁ + δ₁ * ((r : ℝ) - 1 - α)) := by
    have hexp : δ₁ < δ₁ + δ₁ * ((r : ℝ) - 1 - α) := by
      have := mul_pos hδ₁_pos hgap_pos; linarith
    simpa only [one_mul] using
      eventually_mul_rpow_lt_mul_rpow_of_lt hexp (by positivity : 0 ≤ K_cst) zero_lt_one
  filter_upwards [eventually_ge_atTop 2, hgrow_M, hsmall_n, hbeat] with
      n hn2 hgrow_n hsmall_n_lt hbeat_n H hHfree
  let U : Finset (Fin n) :=
    univ.filter fun v : Fin n ↦ (n : ℝ) ^ ((r : ℝ) - 1 - δ₁) ≤ (H.degree v : ℝ)
  by_contra! hU_gt
  let m : ℕ := ⌊(n : ℝ) ^ δ₂⌋₊ + 1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnd₂_nn : 0 ≤ (n : ℝ) ^ δ₂ := Real.rpow_nonneg hn_pos.le _
  have hm_gt_rpow : (n : ℝ) ^ δ₂ < (m : ℝ) := by exact_mod_cast Nat.lt_floor_add_one ((n : ℝ) ^ δ₂)
  have hm_le_U : m ≤ #U := by
    have hfl_lt : (⌊(n : ℝ) ^ δ₂⌋₊ : ℝ) < (#U : ℝ) := (Nat.floor_le hnd₂_nn).trans_lt hU_gt
    have hfl_nat : ⌊(n : ℝ) ^ δ₂⌋₊ < #U := Nat.cast_lt.mp hfl_lt
    omega
  have hm_ge_max : max N₀ M₀ ≤ m := Nat.le_of_lt (by exact_mod_cast hgrow_n.trans hm_gt_rpow)
  have hm_le_n : m ≤ n := by
    have hfl_le : (⌊(n : ℝ) ^ δ₂⌋₊ : ℝ) ≤ (n : ℝ) / 2 :=
      (Nat.floor_le hnd₂_nn).trans hsmall_n_lt.le
    have hnat : ⌊(n : ℝ) ^ δ₂⌋₊ ≤ n / 2 := by
      rw [Nat.le_div_iff_mul_le (by norm_num)]
      exact_mod_cast (by linarith : (⌊(n : ℝ) ^ δ₂⌋₊ : ℝ) * 2 ≤ (n : ℝ))
    omega
  rcases exists_subset_card_eq hm_le_U with ⟨U', hU'U, hU'card⟩
  rcases hM₀ H U' ((le_max_right N₀ M₀).trans hm_ge_max) (by simpa using hm_le_n) with
    ⟨V', hV'card, hV'⟩
  simp only [Real.rpow_one, one_mul, Fintype.card_fin] at hV'
  let W : Finset (Fin n) := U' ∪ V'
  let H_W := induceSubtype H W
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_U' : (m : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 - δ₁) ≤ ∑ v ∈ U', (H.degree v : ℝ) := by
    calc (m : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 - δ₁)
        = ∑ _v ∈ U', (n : ℝ) ^ ((r : ℝ) - 1 - δ₁) := by rw [sum_const, hU'card, nsmul_eq_mul]
      _ ≤ ∑ v ∈ U', (H.degree v : ℝ) := sum_le_sum fun v hv ↦ (mem_filter.mp (hU'U hv)).2
  have hsum_deg_W : ∑ v ∈ U', ((H.induce W).degree v : ℝ) ≤ (r : ℝ) * (#H_W.edges : ℝ) := by
    have hsum_eq : ∑ v ∈ W, (H.induce W).degree v = r * #H_W.edges := by
      have h1 := H_W.sum_degree_eq_mul_card_edges
      have h2 : ∑ u : ↥W, H_W.degree u = ∑ v ∈ W, (H.induce W).degree v := by
        simp only [H_W, degree_induceSubtype]; exact sum_coe_sort W (fun v ↦ (H.induce W).degree v)
      omega
    exact_mod_cast (sum_le_sum_of_subset (subset_union_left : U' ⊆ W)).trans_eq hsum_eq
  have hedges_lo : (m : ℝ) ^ r * (n : ℝ) ^ (-δ₁) / (2 * (r : ℝ)) ≤ (#H_W.edges : ℝ) := by
    have hmn_eq : ((m : ℝ) / (n : ℝ)) ^ ((r - 1 : ℕ) : ℝ) =
        (m : ℝ) ^ ((r : ℝ) - 1) / (n : ℝ) ^ ((r : ℝ) - 1) := by
      rw [Real.div_rpow hm_pos.le hn_pos.le, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    have h1 : (1 / 2 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((r - 1 : ℕ) : ℝ) *
          ((m : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 - δ₁)) ≤ (r : ℝ) * (#H_W.edges : ℝ) := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num] at hV'
      exact (mul_le_mul_of_nonneg_left hsum_U' (by positivity)).trans (hV'.trans hsum_deg_W)
    have h2 : (1 / 2 : ℝ) * ((m : ℝ) / (n : ℝ)) ^ ((r - 1 : ℕ) : ℝ) *
          ((m : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 - δ₁)) = (m : ℝ) ^ r * (n : ℝ) ^ (-δ₁) / 2 := by
      rw [hmn_eq]
      have hm_pow : (m : ℝ) ^ ((r : ℝ) - 1) * (m : ℝ) = (m : ℝ) ^ r := by
        conv_lhs => arg 2; rw [← Real.rpow_one (m : ℝ)]
        rw [← Real.rpow_add hm_pos, sub_add_cancel, Real.rpow_natCast]
      have hn_pow : (n : ℝ) ^ ((r : ℝ) - 1 - δ₁) / (n : ℝ) ^ ((r : ℝ) - 1) = (n : ℝ) ^ (-δ₁) := by
        rw [← Real.rpow_sub hn_pos]; congr 1; ring
      calc (1 / 2 : ℝ) * ((m : ℝ) ^ ((r : ℝ) - 1) / (n : ℝ) ^ ((r : ℝ) - 1)) *
              ((m : ℝ) * (n : ℝ) ^ ((r : ℝ) - 1 - δ₁))
          = ((m : ℝ) ^ ((r : ℝ) - 1) * (m : ℝ)) *
              ((n : ℝ) ^ ((r : ℝ) - 1 - δ₁) / (n : ℝ) ^ ((r : ℝ) - 1)) / 2 := by ring
        _ = (m : ℝ) ^ r * (n : ℝ) ^ (-δ₁) / 2 := by rw [hm_pow, hn_pow]
    rw [h2] at h1
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))]; linarith
  have hW_turan : (#H_W.edges : ℝ) ≤ C * max ((2 : ℝ) ^ (1 + α)) 1 * (m : ℝ) ^ (1 + α) := by
    have hW_lo : N₀ ≤ #W :=
      ((le_max_left N₀ M₀).trans hm_ge_max).trans (hU'card ▸ card_le_card subset_union_left)
    have h1 : #H_W.edges ≤ UniformHypergraph.turanNumber r ℱ #W := by
      have hc : Fintype.card ↥W = #W := Fintype.card_coe W
      rw [← hc]
      exact UniformHypergraph.card_edges_le_turanNumber_of_fintype (isFree_induceSubtype hHfree W)
    have h2 : (#H_W.edges : ℝ) ≤ C * (#W : ℝ) ^ (1 + α) :=
      (Nat.cast_le.mpr h1).trans (hN₀ #W hW_lo)
    have hpow_le : (#W : ℝ) ^ (1 + α) ≤ max ((2 : ℝ) ^ (1 + α)) 1 * (m : ℝ) ^ (1 + α) := by
      by_cases h1α : 0 ≤ 1 + α
      · have hW_le : (#W : ℝ) ≤ 2 * (m : ℝ) := by
          exact_mod_cast (card_union_le U' V').trans (by rw [hU'card, hV'card, two_mul])
        calc (#W : ℝ) ^ (1 + α) ≤ (2 * (m : ℝ)) ^ (1 + α) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hW_le h1α
          _ = (2 : ℝ) ^ (1 + α) * (m : ℝ) ^ (1 + α) := Real.mul_rpow (by norm_num) hm_pos.le
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hm_pos.le _)
      · have hW_ge : (m : ℝ) ≤ (#W : ℝ) := by
          exact_mod_cast (hU'card ▸ card_le_card (subset_union_left : U' ⊆ W))
        exact (Real.rpow_le_rpow_of_nonpos hm_pos hW_ge (le_of_not_ge h1α)).trans
          (le_mul_of_one_le_left (Real.rpow_nonneg hm_pos.le _) (le_max_right _ _))
    exact h2.trans ((mul_le_mul_of_nonneg_left hpow_le hC_pos.le).trans_eq (by ring))
  have hm_rpow_le : (m : ℝ) ^ ((r : ℝ) - 1 - α) ≤ K_cst * (n : ℝ) ^ δ₁ := by
    have hmul := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (r : ℝ))).mp (hedges_lo.trans hW_turan)
    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hn_pos δ₁).le
    have hlhs : (m : ℝ) ^ r * (n : ℝ) ^ (-δ₁) * (n : ℝ) ^ δ₁ =
        (m : ℝ) ^ ((r : ℝ) - 1 - α) * (m : ℝ) ^ (1 + α) := by
      rw [mul_assoc, ← Real.rpow_add hn_pos, neg_add_cancel, Real.rpow_zero, mul_one,
        ← Real.rpow_natCast (m : ℝ) r, ← Real.rpow_add hm_pos]
      congr 1; ring
    have hrhs : C * max ((2 : ℝ) ^ (1 + α)) 1 * (m : ℝ) ^ (1 + α) * (2 * (r : ℝ)) * (n : ℝ) ^ δ₁ =
        (K_cst * (n : ℝ) ^ δ₁) * (m : ℝ) ^ (1 + α) := by dsimp only [K_cst]; ring
    rw [hlhs, hrhs] at hmul2
    exact le_of_mul_le_mul_right hmul2 (Real.rpow_pos_of_pos hm_pos _)
  have hm_rpow_ge : (n : ℝ) ^ (δ₁ + δ₁ * ((r : ℝ) - 1 - α)) ≤ (m : ℝ) ^ ((r : ℝ) - 1 - α) := by
    have h1 := Real.rpow_le_rpow hnd₂_nn hm_gt_rpow.le hgap_pos.le
    rw [← Real.rpow_mul hn_pos.le] at h1
    rwa [show δ₂ * ((r : ℝ) - 1 - α) = δ₁ + δ₁ * ((r : ℝ) - 1 - α) by
      dsimp only [δ₂]; field_simp [hgap_pos.ne']; ring] at h1
  linarith [hm_rpow_ge.trans hm_rpow_le]

/-- Heavy-vertex degree sum and residual `p`-norm lower bound for `K^{(r)}_{s}`-free `r`-uniform
hypergraphs in the supercritical regime. -/
theorem claim_r_gp_p_large_tilde_H {r : ℕ} (hr : 2 ≤ r) {s : Fin r → ℕ} (hs : ∀ i, 1 ≤ s i)
    {p ε δ₂ : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (hδ₂_KST : δ₂ < 1 / (∏ i : Fin (r - 1), (s ⟨i.1, by omega⟩ : ℝ)))
    (hδ₂_half : δ₂ < 1 / 2) (hδ₂_p : δ₂ < (p - 1) / p) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (H : UniformHypergraph r (Fin n)),
      ¬ (UniformHypergraph.completeMultipartite s).Embeds H →
      ((s ⟨0, by omega⟩ : ℝ) - 1 + ε) * (n.choose (r - 1) : ℝ) ^ p ≤ H.degreePower p →
      ∀ (U : Finset (Fin n)), (#U : ℝ) ≤ (n : ℝ) ^ δ₂ →
        let V₁ := univ \ U
        let H₁ := induceSubtype H V₁
        (∑ v ∈ U, (H.degree v : ℝ) ≤
            ((s ⟨0, by omega⟩ : ℝ) - 1 + 2 * ε / 3) * (n.choose (r - 1) : ℝ)) ∧
          ((ε / 3) ^ (1 / p) - (ε / 4) ^ (1 / p)) ^ p * (n.choose (r - 1) : ℝ) ^ p ≤
            H₁.degreePower p := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let c_ch : ℝ := 1 / ((2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ))
  let C_kst : ℝ := (((∑ i : Fin (r - 1), s ⟨i.1 + 1, by omega⟩) - (r - 1) : ℕ) : ℝ) ^
    ((1 : ℝ) / (s ⟨0, by omega⟩ : ℝ)) / ((r - 1 : ℕ) : ℝ)
  let P_s : ℝ := ∏ i : Fin (r - 1), (s ⟨i.1, by omega⟩ : ℝ)
  have hP_s_pos : 0 < P_s := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hs ⟨i.1, by omega⟩)
  have hV1_half : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ δ₂ < (n : ℝ) / 2 := by
    filter_upwards [eventually_mul_rpow_lt_mul_rpow_of_lt (by linarith : δ₂ < 1) zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    rwa [one_mul, Real.rpow_one, one_div_mul_eq_div] at hn
  have hS_term : ∀ᶠ n : ℕ in Filter.atTop,
      C_kst * (n : ℝ) ^ ((r : ℝ) - 1 - 1 / P_s + δ₂) <
        (ε / 2) * c_ch * (n : ℝ) ^ ((r - 1 : ℕ) : ℝ) :=
    eventually_mul_rpow_lt_mul_rpow_of_lt
      (by rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]; linarith) (by positivity)
      (by positivity)
  have hS2_term : ∀ᶠ n : ℕ in Filter.atTop,
      (r : ℝ) * (n : ℝ) ^ (2 * δ₂ + ((r - 2 : ℕ) : ℝ)) <
        (ε / 6) * c_ch * (n : ℝ) ^ ((r - 1 : ℕ) : ℝ) :=
    eventually_mul_rpow_lt_mul_rpow_of_lt
      (by rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_two,
        Nat.cast_one]; linarith) (Nat.cast_nonneg _) (by positivity)
  have hdiff_term : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (1 + p * (((r - 2 : ℕ) : ℝ) + δ₂)) <
        (ε / 4) * c_ch ^ p * (n : ℝ) ^ (p * ((r - 1 : ℕ) : ℝ)) := by
    have hexp : 1 + p * (((r - 2 : ℕ) : ℝ) + δ₂) < p * ((r - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ r), Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_two,
        Nat.cast_one]
      have hmul_lt : δ₂ * p < p - 1 := (lt_div_iff₀ hp_pos).mp hδ₂_p
      nlinarith
    simpa only [one_mul] using
      eventually_mul_rpow_lt_mul_rpow_of_lt hexp zero_le_one (by positivity)
  filter_upwards [eventually_ge_atTop (max (2 * (r - 1)) 2), hV1_half, hS_term, hS2_term,
    hdiff_term] with n hn_ge hV1_n hS_n hS2_n hdiff_n H hnot_emb hH_ge U hU_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hchoose_ge : c_ch * (n : ℝ) ^ (r - 1) ≤ (n.choose (r - 1) : ℝ) := by
    simpa only [c_ch, one_div_mul_eq_div] using
      choose_ge_mul_pow (k := r - 1) (n := n) ((le_max_left _ _).trans hn_ge)
  let V₁ : Finset (Fin n) := univ \ U
  let H₁ := induceSubtype H V₁
  have hdisj_UV₁ : Disjoint U V₁ := disjoint_sdiff_self_right
  have hunion_UV₁ : U ∪ V₁ = univ := union_sdiff_of_subset (subset_univ U)
  have hV1_pos : 1 ≤ #V₁ := by
    have hU_nat : 2 * #U ≤ n := by exact_mod_cast (by linarith [hU_le.trans hV1_n.le] :
      (2 : ℝ) * (#U : ℝ) ≤ (n : ℝ))
    have hcard_V1 : #V₁ = n - #U := by
      rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn_ge; omega
  have hV1_le_n : #V₁ ≤ n := (card_le_univ V₁).trans_eq (Fintype.card_fin n)
  let S : UniformHypergraph r (Fin n) :=
    { edges := H.edges.filter fun e ↦ #(e ∩ U) = 1
      edge_card := fun e he ↦ H.edge_card e (mem_filter.mp he).1 }
  have hS_sb : S.IsSemibipartite U V₁ := UniformHypergraph.isSemibipartite_iff.mpr
    ⟨hdisj_UV₁, hunion_UV₁, fun e he ↦ (mem_filter.mp he).2⟩
  have hS_not_emb : ¬ (UniformHypergraph.completeMultipartite s).Embeds S := fun hemb ↦ hnot_emb (by
    rcases UniformHypergraph.embeds_iff.mp hemb with ⟨f, hf⟩
    rcases UniformHypergraph.isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
    exact UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr
      ⟨hfinj, UniformHypergraph.isHom_iff.mpr fun e he ↦ (mem_filter.mp (hfhom.image_mem he)).1⟩⟩)
  have hS_kst := card_edges_semibipartite_completeMultipartite_le_all hr hs hS_sb hV1_pos hS_not_emb
  have hS_ub : (#S.edges : ℝ) ≤ ((s ⟨0, by omega⟩ : ℝ) - 1 + ε / 2) * (n.choose (r - 1) : ℝ) := by
    have hP1 : 1 ≤ P_s := by
      dsimp only [P_s]; rw [← Nat.cast_prod]
      exact Nat.one_le_cast.mpr (Finset.one_le_prod fun i _ ↦ hs ⟨i.1, by omega⟩)
    have hexp_nn : 0 ≤ (r : ℝ) - 1 - 1 / P_s := by
      have hdiv_le := div_le_one_of_le₀ hP1 hP_s_pos.le
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      linarith
    have hmain_1 : C_kst * (#U : ℝ) * (#V₁ : ℝ) ^ ((r : ℝ) - 1 - 1 / P_s) ≤
        C_kst * (n : ℝ) ^ ((r : ℝ) - 1 - 1 / P_s + δ₂) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left hU_le (by positivity))
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hV1_le_n) hexp_nn)
        (by positivity) (by positivity)).trans_eq
        (by rw [mul_assoc C_kst, mul_comm ((n : ℝ) ^ δ₂), ← Real.rpow_add hn_pos])
    rw [Real.rpow_natCast, mul_assoc] at hS_n
    have hterm1 : C_kst * (#U : ℝ) * (#V₁ : ℝ) ^ ((r : ℝ) - 1 - 1 / P_s) ≤
        (ε / 2) * (n.choose (r - 1) : ℝ) :=
      hmain_1.trans (hS_n.le.trans (mul_le_mul_of_nonneg_left hchoose_ge (by positivity)))
    have hterm2 : ((s ⟨0, by omega⟩ - 1 : ℕ) : ℝ) * ((#V₁).choose (r - 1) : ℝ) ≤
        ((s ⟨0, by omega⟩ : ℝ) - 1) * (n.choose (r - 1) : ℝ) := by
      rw [Nat.cast_sub (hs ⟨0, by omega⟩), Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.choose_le_choose (r - 1) hV1_le_n))
        (sub_nonneg.mpr (Nat.one_le_cast.mpr (hs ⟨0, by omega⟩)))
    change (#S.edges : ℝ) ≤ C_kst * (#U : ℝ) * (#V₁ : ℝ) ^ ((r : ℝ) - 1 - 1 / P_s) +
      ((s ⟨0, by omega⟩ - 1 : ℕ) : ℝ) * ((#V₁).choose (r - 1) : ℝ) at hS_kst
    linarith
  let S₂ : Finset (Finset (Fin n)) := H.edges.filter fun e ↦ 2 ≤ #(e ∩ U)
  have hsum_deg_U : ∑ u ∈ U, H.degree u ≤ #S.edges + r * #S₂ := by
    have hsplit : ∑ e ∈ H.edges, #(e ∩ U) ≤
        ∑ e ∈ H.edges, ((if #(e ∩ U) = 1 then 1 else 0) + (if 2 ≤ #(e ∩ U) then r else 0)) :=
      sum_le_sum fun e he ↦ by
        have hle_r : #(e ∩ U) ≤ r := (card_le_card inter_subset_left).trans_eq (H.edge_card e he)
        rcases Nat.lt_trichotomy #(e ∩ U) 1 with h0 | h1 | h2
        · simp [show #(e ∩ U) = 0 by omega]
        · simp [h1]
        · simp [show #(e ∩ U) ≠ 1 by omega, show 2 ≤ #(e ∩ U) by omega, hle_r]
    rw [sum_degree_eq_sum_card_inter_large]
    refine hsplit.trans_eq ?_
    rw [sum_add_distrib, ← sum_filter, ← sum_filter]
    simp only [sum_const, smul_eq_mul, mul_one]; rw [mul_comm _ r]
  have hS2_ub : (r : ℝ) * (#S₂ : ℝ) ≤ (ε / 6) * (n.choose (r - 1) : ℝ) := by
    let T := U.powersetCard 2 ×ˢ (univ : Finset (Fin n)).powersetCard (r - 2)
    have hsub : S₂ ⊆ T.image fun p ↦ p.1 ∪ p.2 := fun e he ↦ by
      rcases exists_subset_card_eq (mem_filter.mp he).2 with ⟨P, hPsub, hPcard⟩
      refine mem_image.mpr ⟨(P, e \ P), mem_product.mpr ⟨mem_powersetCard.mpr
        ⟨hPsub.trans inter_subset_right, hPcard⟩, mem_powersetCard.mpr ⟨subset_univ _, ?_⟩⟩,
        union_sdiff_of_subset (hPsub.trans inter_subset_left)⟩
      rw [card_sdiff_of_subset (hPsub.trans inter_subset_left),
        H.edge_card e (mem_filter.mp he).1, hPcard]
    have hS2_nat : #S₂ ≤ (#U) ^ 2 * n.choose (r - 2) := (card_le_card hsub).trans
      (card_image_le.trans (by
        dsimp only [T]
        rw [card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
        exact Nat.mul_le_mul_right _ (Nat.choose_le_pow (#U) 2)))
    have hU2 : (#U : ℝ) ^ 2 ≤ (n : ℝ) ^ (2 * δ₂) :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le 2).trans_eq
        (by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Nat.cast_ofNat, mul_comm δ₂ 2])
    have hch2 : (n.choose (r - 2) : ℝ) ≤ (n : ℝ) ^ ((r - 2 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact_mod_cast Nat.choose_le_pow n (r - 2)
    have hS2_real : (#S₂ : ℝ) ≤ (n : ℝ) ^ (2 * δ₂ + ((r - 2 : ℕ) : ℝ)) :=
      (Nat.cast_le.mpr hS2_nat).trans (by push_cast; exact (mul_le_mul hU2 hch2 (Nat.cast_nonneg _)
        (Real.rpow_nonneg hn_pos.le _)).trans_eq (Real.rpow_add hn_pos _ _).symm)
    rw [Real.rpow_natCast, mul_assoc] at hS2_n
    exact ((mul_le_mul_of_nonneg_left hS2_real (Nat.cast_nonneg r)).trans hS2_n.le).trans
      (mul_le_mul_of_nonneg_left hchoose_ge (by positivity))
  have hU_sum_ub : ∑ v ∈ U, (H.degree v : ℝ) ≤
      ((s ⟨0, by omega⟩ : ℝ) - 1 + 2 * ε / 3) * (n.choose (r - 1) : ℝ) := by
    have : ∑ v ∈ U, (H.degree v : ℝ) ≤ (#S.edges : ℝ) + (r : ℝ) * (#S₂ : ℝ) := by
      exact_mod_cast hsum_deg_U
    linarith
  refine ⟨hU_sum_ub, ?_⟩
  have hinc_sub : ∀ v : Fin n, (H.induce V₁).incEdges v ⊆ H.incEdges v := fun v e he ↦
    UniformHypergraph.mem_incEdges_iff.mpr ⟨(UniformHypergraph.mem_induce_edges_iff.mp
      (UniformHypergraph.mem_incEdges_iff.mp he).1).1, (UniformHypergraph.mem_incEdges_iff.mp he).2⟩
  have hdeg_le_H : ∀ v : Fin n, (H.induce V₁).degree v ≤ H.degree v := fun v ↦ by
    rw [UniformHypergraph.degree_def, UniformHypergraph.degree_def]; exact card_le_card (hinc_sub v)
  have hdiff_sum_rpow :
      (∑ v ∈ V₁, ((H.degree v : ℝ) - ((H.induce V₁).degree v : ℝ)) ^ p) ^ (1 / p) ≤
        (ε / 4) ^ (1 / p) * (n.choose (r - 1) : ℝ) := by
    have hdiff_deg : ∀ v ∈ V₁, ((H.degree v : ℝ) - ((H.induce V₁).degree v : ℝ)) ≤
        (n : ℝ) ^ (δ₂ + ((r - 2 : ℕ) : ℝ)) := fun v hv ↦ by
      let T_v := U ×ˢ (univ : Finset (Fin n)).powersetCard (r - 2)
      have hsub_Tv : H.incEdges v \ (H.induce V₁).incEdges v ⊆
          T_v.image fun p ↦ insert v (insert p.1 p.2) := fun e he ↦ by
        rcases Finset.mem_sdiff.mp he with ⟨heH_inc, heV1_not⟩
        rcases UniformHypergraph.mem_incEdges_iff.mp heH_inc with ⟨heH, hve⟩
        rcases not_subset.mp (fun hsub ↦ heV1_not (UniformHypergraph.mem_incEdges_iff.mpr
          ⟨UniformHypergraph.mem_induce_edges_iff.mpr ⟨heH, hsub⟩, hve⟩)) with ⟨u, hue, hu_notV1⟩
        have huU : u ∈ U := (mem_union.mp (hunion_UV₁ ▸ mem_univ u)).resolve_right hu_notV1
        have huv : u ≠ v := fun hEq ↦ Finset.disjoint_left.mp hdisj_UV₁ huU (hEq ▸ hv)
        refine mem_image.mpr ⟨(u, e \ {u, v}), mem_product.mpr ⟨huU, mem_powersetCard.mpr
          ⟨subset_univ _, ?_⟩⟩, ?_⟩
        · rw [card_sdiff_of_subset (insert_subset hue (singleton_subset_iff.mpr hve)),
            H.edge_card e heH, card_pair huv]
        · ext x; by_cases hxv : x = v <;> by_cases hxu : x = u <;>
            simp [Finset.mem_sdiff, hxv, hxu, hve, hue]
      have hnat_le : H.degree v - (H.induce V₁).degree v ≤ #U * n.choose (r - 2) := by
        rw [UniformHypergraph.degree_def, UniformHypergraph.degree_def,
          ← card_sdiff_of_subset (hinc_sub v)]
        exact (card_le_card hsub_Tv).trans (card_image_le.trans (by
          rw [card_product, card_powersetCard, card_univ, Fintype.card_fin]))
      have hch2 : (n.choose (r - 2) : ℝ) ≤ (n : ℝ) ^ ((r - 2 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast Nat.choose_le_pow n (r - 2)
      rw [← Nat.cast_sub (hdeg_le_H v)]
      exact (Nat.cast_le.mpr hnat_le).trans (by
        push_cast
        exact (mul_le_mul hU_le hch2 (Nat.cast_nonneg _)
          (Real.rpow_nonneg hn_pos.le _)).trans_eq (Real.rpow_add hn_pos _ _).symm)
    have hsum_le : ∑ v ∈ V₁, ((H.degree v : ℝ) - ((H.induce V₁).degree v : ℝ)) ^ p ≤
        (ε / 4) * (n.choose (r - 1) : ℝ) ^ p := by
      have hterm : ∀ v ∈ V₁, ((H.degree v : ℝ) - ((H.induce V₁).degree v : ℝ)) ^ p ≤
          (n : ℝ) ^ (p * (((r - 2 : ℕ) : ℝ) + δ₂)) := fun v hv ↦ by
        have hpow := Real.rpow_le_rpow (sub_nonneg.mpr (Nat.cast_le.mpr (hdeg_le_H v)))
          (hdiff_deg v hv) hp_pos.le
        rwa [← Real.rpow_mul hn_pos.le, mul_comm (δ₂ + _), add_comm δ₂ _] at hpow
      calc ∑ v ∈ V₁, ((H.degree v : ℝ) - ((H.induce V₁).degree v : ℝ)) ^ p
          ≤ (#V₁ : ℝ) * (n : ℝ) ^ (p * (((r - 2 : ℕ) : ℝ) + δ₂)) :=
            (sum_le_sum hterm).trans_eq (by rw [sum_const, nsmul_eq_mul])
        _ ≤ (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (p * (((r - 2 : ℕ) : ℝ) + δ₂)) := by
            rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast hV1_le_n)
              (Real.rpow_nonneg hn_pos.le _)
        _ ≤ (ε / 4) * c_ch ^ p * (n : ℝ) ^ (p * ((r - 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hn_pos]; exact hdiff_n.le
        _ ≤ (ε / 4) * (n.choose (r - 1) : ℝ) ^ p := by
            rw [mul_assoc, show c_ch ^ p * (n : ℝ) ^ (p * ((r - 1 : ℕ) : ℝ)) =
              (c_ch * (n : ℝ) ^ (r - 1)) ^ p by
                rw [Real.mul_rpow (by positivity) (by positivity),
                  ← Real.rpow_natCast (n : ℝ) (r - 1), ← Real.rpow_mul hn_pos.le,
                  mul_comm ((r - 1 : ℕ) : ℝ) p]]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (by positivity) hchoose_ge hp_pos.le) (by positivity)
    have hpow := Real.rpow_le_rpow (sum_nonneg fun v _ ↦ Real.rpow_nonneg (sub_nonneg.mpr
      (Nat.cast_le.mpr (hdeg_le_H v))) p) hsum_le (by positivity : 0 ≤ 1 / p)
    rwa [Real.mul_rpow (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
  have hmink : (∑ v ∈ V₁, (H.degree v : ℝ) ^ p) ^ (1 / p) ≤
      H₁.degreePower p ^ (1 / p) + (ε / 4) ^ (1 / p) * (n.choose (r - 1) : ℝ) := by
    have hsplit : ∑ v ∈ V₁, (H.degree v : ℝ) ^ p = ∑ v ∈ V₁,
        (((H.induce V₁).degree v : ℝ) + ((H.degree v : ℝ) - ((H.induce V₁).degree v : ℝ))) ^ p :=
      sum_congr rfl fun v _ ↦ by ring_nf
    have hmk := Finset.rpow_sum_add_le_of_nonneg (s := V₁)
      (x := fun v ↦ ((H.induce V₁).degree v : ℝ))
      (y := fun v ↦ (H.degree v : ℝ) - ((H.induce V₁).degree v : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (fun v _ ↦ sub_nonneg.mpr (Nat.cast_le.mpr (hdeg_le_H v)))
      hp.le
    rw [← hsplit, ← degreePower_induceSubtype_eq_sum H V₁ p] at hmk
    exact hmk.trans (add_le_add le_rfl hdiff_sum_rpow)
  by_contra! hH1_lt
  have hbase_pos : 0 < (ε / 3) ^ (1 / p) - (ε / 4) ^ (1 / p) :=
    sub_pos.mpr (Real.rpow_lt_rpow (by positivity) (by linarith) (one_div_pos.mpr hp_pos))
  have hH1_rpow : H₁.degreePower p ^ (1 / p) <
      ((ε / 3) ^ (1 / p) - (ε / 4) ^ (1 / p)) * (n.choose (r - 1) : ℝ) := by
    have hpow := Real.rpow_lt_rpow (H₁.degreePower_nonneg p) hH1_lt (one_div_pos.mpr hp_pos)
    rwa [Real.mul_rpow (Real.rpow_nonneg hbase_pos.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.rpow_mul hbase_pos.le, ← Real.rpow_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at hpow
  have hV1_sum_lt : ∑ v ∈ V₁, (H.degree v : ℝ) ^ p < (ε / 3) * (n.choose (r - 1) : ℝ) ^ p := by
    have hsum_nn : 0 ≤ ∑ v ∈ V₁, (H.degree v : ℝ) ^ p :=
      sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
    have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hsum_nn _)
      (by linarith : (∑ v ∈ V₁, (H.degree v : ℝ) ^ p) ^ (1 / p) <
        (ε / 3) ^ (1 / p) * (n.choose (r - 1) : ℝ)) hp_pos
    rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (by positivity) _) (Nat.cast_nonneg _),
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  have hU_p_ub : ∑ u ∈ U, (H.degree u : ℝ) ^ p ≤
      ((s ⟨0, by omega⟩ : ℝ) - 1 + 2 * ε / 3) * (n.choose (r - 1) : ℝ) ^ p := by
    have hdeg_ch : ∀ u : Fin n, H.degree u ≤ n.choose (r - 1) := fun u ↦ by
      rw [← card_edges_hypergraphLink_eq_degree]
      exact (card_le_card fun S hS ↦ mem_powersetCard.mpr ⟨subset_univ S,
        (mem_edges_hypergraphLink_iff.mp hS).1⟩).trans
        (by rw [card_powersetCard, card_univ, Fintype.card_fin])
    have hterm : ∀ u ∈ U, (H.degree u : ℝ) ^ p ≤
        (H.degree u : ℝ) * (n.choose (r - 1) : ℝ) ^ (p - 1) := fun u _ ↦ by
      rcases Nat.eq_zero_or_pos (H.degree u) with h0 | hpos
      · simp [h0, hp_pos.ne']
      · have hdu_pos : (0 : ℝ) < (H.degree u : ℝ) := Nat.cast_pos.mpr hpos
        have hpow_le : (H.degree u : ℝ) ^ (p - 1) ≤ (n.choose (r - 1) : ℝ) ^ (p - 1) :=
          Real.rpow_le_rpow hdu_pos.le (Nat.cast_le.mpr (hdeg_ch u)) (sub_nonneg.mpr hp.le)
        calc (H.degree u : ℝ) ^ p = (H.degree u : ℝ) ^ (1 : ℝ) * (H.degree u : ℝ) ^ (p - 1) := by
              rw [← Real.rpow_add hdu_pos, add_sub_cancel]
          _ ≤ (H.degree u : ℝ) * (n.choose (r - 1) : ℝ) ^ (p - 1) := by
              rw [Real.rpow_one]; exact mul_le_mul_of_nonneg_left hpow_le hdu_pos.le
    calc ∑ u ∈ U, (H.degree u : ℝ) ^ p
        ≤ (∑ u ∈ U, (H.degree u : ℝ)) * (n.choose (r - 1) : ℝ) ^ (p - 1) :=
          (sum_le_sum hterm).trans_eq (sum_mul _ _ _).symm
      _ ≤ ((s ⟨0, by omega⟩ : ℝ) - 1 + 2 * ε / 3) * (n.choose (r - 1) : ℝ) *
            (n.choose (r - 1) : ℝ) ^ (p - 1) :=
          mul_le_mul_of_nonneg_right hU_sum_ub (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = ((s ⟨0, by omega⟩ : ℝ) - 1 + 2 * ε / 3) * (n.choose (r - 1) : ℝ) ^ p := by
          have hch_pos : (0 : ℝ) < (n.choose (r - 1) : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          conv_lhs => arg 1; arg 2; rw [← Real.rpow_one (n.choose (r - 1) : ℝ)]
          rw [mul_assoc, ← Real.rpow_add hch_pos, add_sub_cancel]
  have htotal : H.degreePower p =
      ∑ u ∈ U, (H.degree u : ℝ) ^ p + ∑ v ∈ V₁, (H.degree v : ℝ) ^ p := by
    rw [UniformHypergraph.degreePower_def, ← sum_union hdisj_UV₁, hunion_UV₁]
  linarith

private lemma degreePower_le_pNormTuranNumber_of_fintype {r : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    {H : UniformHypergraph r V} (hH : H.IsFree ℱ) (p : ℝ) :
    H.degreePower p ≤ UniformHypergraph.pNormTuranNumber r ℱ (Fintype.card V) p := by
  classical
  let φ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  have hH' : (H.mapEquiv φ).IsFree ℱ := by
    rw [UniformHypergraph.isFree_iff] at hH ⊢
    intro G hG hemb
    rcases UniformHypergraph.embeds_iff.mp hemb with ⟨g, hg⟩
    exact hH G hG ((H.isoMapEquiv φ).symm.isInducedEmbed.isEmbed.comp hg).embeds
  exact ((H.isoMapEquiv φ).degreePower_eq p).trans_le
    (UniformHypergraph.degreePower_le_pNormTuranNumber hH' p)

/-- Supercritical `p`-norm Turán upper bound: for `2 ≤ r`, `r - 2 < α < r - 1`,
`ex(n, ℱ) = O(n ^ (1 + α))`, and `p > 1 / (r - 1 - α)`,
`ex_p(n, ℱ) ≤ (τ_part(ℱ) - 1 + o(1)) * n.choose (r - 1) ^ p`. -/
theorem prop_r_graph_large_p {r : ℕ} (hr : 2 ≤ r) {α : ℝ}
    (hα_lo : (r : ℝ) - 2 < α) (hα_hi : α < (r : ℝ) - 1)
    {ℱ : Set (Σ m : ℕ, UniformHypergraph r (Fin m))}
    (hdeg : UniformHypergraph.IsTuranDegenerate r ℱ)
    (hO : (fun n : ℕ ↦ (UniformHypergraph.turanNumber r ℱ n : ℝ)) =O[Filter.atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (1 + α))
    {p : ℝ} (hp_gt : 1 / ((r : ℝ) - 1 - α) < p) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in Filter.atTop,
      UniformHypergraph.pNormTuranNumber r ℱ n p ≤
        (((UniformHypergraph.familyPartitionCoverNum r ℱ - 1 : ℕ) : ℝ) + ε) *
          (n.choose (r - 1) : ℝ) ^ p := by
  intro ε hε
  by_cases hne : ∀ G ∈ ℱ, G.2.edges.Nonempty
  swap
  · push Not at hne
    rcases hne with ⟨G₀, hG₀, hemp⟩
    filter_upwards [eventually_ge_atTop G₀.1] with n hn
    rw [pNormTuranNumber_eq_zero_of_exists_edges_empty hG₀ hemp hn p]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg _) p)
  rcases exists_min_part_coloring (by omega : 1 ≤ r)
    ((UniformHypergraph.isTuranDegenerate_iff_exists_isPartite hr).mp hdeg) hne with
    ⟨m_F, F₀, s, hF₀_mem, hs_pos, hs0_eq, hF₀_emb⟩
  have hgap_pos : 0 < (r : ℝ) - 1 - α := sub_pos.mpr hα_hi
  let p_star : ℝ := 1 / ((r : ℝ) - 1 - α)
  have hp1 : 1 < p := ((one_lt_div hgap_pos).mpr (by linarith)).trans hp_gt
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let P_s : ℝ := ∏ i : Fin (r - 1), (s ⟨i.1, by omega⟩ : ℝ)
  have hP_s_pos : 0 < P_s := Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (hs_pos ⟨i.1, by omega⟩)
  let c_gap : ℝ := 1 + 1 / ((r : ℝ) - 1 - α)
  have hc_gap_pos : 0 < c_gap := by positivity
  let B := min (p - p_star) (min ((2 + α - (r : ℝ)) / (p - p_star))
    (min ((1 / P_s) / c_gap) (min ((1 / 2) / c_gap) (((p - 1) / p) / c_gap))))
  have hB₁_pos : 0 < p - p_star := sub_pos.mpr hp_gt
  have hB_pos : 0 < B := lt_min hB₁_pos (lt_min (div_pos (by linarith) hB₁_pos)
    (lt_min (div_pos (one_div_pos.mpr hP_s_pos) hc_gap_pos)
      (lt_min (div_pos (by norm_num) hc_gap_pos)
        (div_pos (div_pos (sub_pos.mpr hp1) hp_pos) hc_gap_pos))))
  let δ₁ : ℝ := (1 / 2) * B
  have hδ₁_pos : 0 < δ₁ := mul_pos (by norm_num) hB_pos
  have hδ₁_lt : δ₁ < B := by dsimp only [δ₁]; linarith
  let δ₂ : ℝ := δ₁ + δ₁ / ((r : ℝ) - 1 - α)
  have hδ₂_eq : δ₂ = c_gap * δ₁ := by dsimp [δ₂, c_gap]; ring
  have hδ₂_KST : δ₂ < 1 / P_s := by
    have hm := mul_lt_mul_of_pos_left (hδ₁_lt.trans_le
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) hc_gap_pos
    rw [← hδ₂_eq, mul_div_cancel₀ _ hc_gap_pos.ne'] at hm; exact hm
  have hδ₂_half : δ₂ < 1 / 2 := by
    have hm := mul_lt_mul_of_pos_left (hδ₁_lt.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) hc_gap_pos
    rw [← hδ₂_eq, mul_div_cancel₀ _ hc_gap_pos.ne'] at hm; exact hm
  have hδ₂_p : δ₂ < (p - 1) / p := by
    have hm := mul_lt_mul_of_pos_left (hδ₁_lt.trans_le ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))) hc_gap_pos
    rw [← hδ₂_eq, mul_div_cancel₀ _ hc_gap_pos.ne'] at hm; exact hm
  have hδ₂_lt1 : δ₂ < 1 := hδ₂_half.trans (by norm_num)
  let p_hat : ℝ := (1 - (p - p_star) * δ₁) / ((r : ℝ) - 1 - α)
  have hp_hat_1 : 1 < p_hat := by
    have hmul := (lt_div_iff₀' hB₁_pos).mp
      (hδ₁_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    exact (one_lt_div hgap_pos).mpr (by linarith)
  have hp_hat_lt : p_hat < p_star :=
    div_lt_div_of_pos_right (by have := mul_pos hB₁_pos hδ₁_pos; linarith) hgap_pos
  have hp_hat_pos : 0 < p_hat := zero_lt_one.trans hp_hat_1
  have hp_hat_le_p : p_hat ≤ p := (hp_hat_lt.trans hp_gt).le
  rcases prop_r_graph_small_p hr hO hp_hat_1 hp_hat_lt with ⟨C_small, hC_small_pos, hsmall_ev⟩
  rw [eventually_atTop] at hsmall_ev; rcases hsmall_ev with ⟨N_small, hN_small⟩
  let c_ch : ℝ := 1 / ((2 : ℝ) ^ (r - 1) * ((r - 1).factorial : ℝ))
  have hbase_pos : 0 < (ε / 3) ^ (1 / p) - (ε / 4) ^ (1 / p) :=
    sub_pos.mpr (Real.rpow_lt_rpow (by positivity) (by linarith) (one_div_pos.mpr hp_pos))
  let eps₁ : ℝ := ((ε / 3) ^ (1 / p) - (ε / 4) ^ (1 / p)) ^ p * c_ch ^ p
  have hV1_half : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ^ δ₂ < (n : ℝ) / 2 := by
    filter_upwards [eventually_mul_rpow_lt_mul_rpow_of_lt hδ₂_lt1 zero_le_one
      (by norm_num : (0 : ℝ) < 1 / 2)] with n hn
    rwa [one_mul, Real.rpow_one, one_div_mul_eq_div] at hn
  have hbeat : ∀ᶠ n : ℕ in Filter.atTop, C_small < eps₁ * (n : ℝ) ^ ((p_star - p_hat) * δ₁) := by
    simpa only [Real.rpow_zero, mul_one] using eventually_mul_rpow_lt_mul_rpow_of_lt
      (mul_pos (sub_pos.mpr hp_hat_lt) hδ₁_pos) hC_small_pos.le (by positivity : 0 < eps₁)
  filter_upwards [eventually_ge_atTop (max (2 * (r - 1)) (max (2 * N_small) 2)),
    claim_r_gp_p_large_U_upper hr hα_hi hO hδ₁_pos hδ₂_lt1,
    claim_r_gp_p_large_tilde_H hr hs_pos hp1 hε hδ₂_KST hδ₂_half hδ₂_p,
    hV1_half, hbeat] with n hn_ge hU_all htilde_all hV1_n hbeat_n
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra! hgt
  have hfree_ne : {H : UniformHypergraph r (Fin n) | H.IsFree ℱ}.Nonempty :=
    ⟨UniformHypergraph.empty r (Fin n), isFree_empty_of_edges_nonempty hne⟩
  rw [UniformHypergraph.pNormTuranNumber_def] at hgt
  rcases exists_lt_of_lt_csSup (hfree_ne.image _) hgt with ⟨_, ⟨H, hHfree, rfl⟩, hH_gt⟩
  rw [← hs0_eq, Nat.cast_sub (hs_pos ⟨0, by omega⟩), Nat.cast_one] at hH_gt
  have hH_not_emb : ¬ (UniformHypergraph.completeMultipartite s).Embeds H := fun hemb ↦
    (UniformHypergraph.isFree_iff.mp hHfree) ⟨m_F, F₀⟩ hF₀_mem (by
      rcases UniformHypergraph.embeds_iff.mp hF₀_emb with ⟨_, hf⟩
      rcases UniformHypergraph.embeds_iff.mp hemb with ⟨_, hg⟩
      exact (hg.comp hf).embeds)
  let U : Finset (Fin n) :=
    univ.filter fun v : Fin n ↦ (n : ℝ) ^ ((r : ℝ) - 1 - δ₁) ≤ (H.degree v : ℝ)
  have hU_le : (#U : ℝ) ≤ (n : ℝ) ^ δ₂ := hU_all H hHfree
  have htilde := htilde_all H hH_not_emb hH_gt.le U hU_le
  let V₁ : Finset (Fin n) := univ \ U
  let H₁ := induceSubtype H V₁
  have hcard_V1 : #V₁ = n - #U := by
    rw [card_sdiff_of_subset (subset_univ U), card_univ, Fintype.card_fin]
  have hU_half : 2 * #U ≤ n := by exact_mod_cast (by linarith [hU_le.trans hV1_n.le] :
    (2 : ℝ) * (#U : ℝ) ≤ (n : ℝ))
  have hm₁_ge : N_small ≤ #V₁ := by
    have : 2 * N_small ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn_ge); omega
  have : Nonempty ↥V₁ := (card_pos.mp (by
    have : 2 ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn_ge); omega :
    1 ≤ #V₁)).to_subtype
  have hchoose_ge : c_ch * (n : ℝ) ^ (r - 1) ≤ (n.choose (r - 1) : ℝ) := by
    simpa only [c_ch, one_div_mul_eq_div] using
      choose_ge_mul_pow (k := r - 1) (n := n) ((le_max_left _ _).trans hn_ge)
  have hH1_lo : eps₁ * (n : ℝ) ^ (p * ((r : ℝ) - 1)) ≤ H₁.degreePower p := by
    have hpow := Real.rpow_le_rpow (by positivity) hchoose_ge hp_pos.le
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (n : ℝ) (r - 1),
      ← Real.rpow_mul hn_pos.le, mul_comm ((r - 1 : ℕ) : ℝ) p,
      Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at hpow
    calc eps₁ * (n : ℝ) ^ (p * ((r : ℝ) - 1))
        = ((ε / 3) ^ (1 / p) - (ε / 4) ^ (1 / p)) ^ p *
            (c_ch ^ p * (n : ℝ) ^ (p * ((r : ℝ) - 1))) := by dsimp [eps₁]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hbase_pos.le p)).trans htilde.2
  have hmax_le : (H₁.maxDegree : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - 1 - δ₁) := by
    have hmem_max := (univ.image H₁.degree).max'_mem (univ_nonempty.image H₁.degree)
    rw [← UniformHypergraph.maxDegree_def] at hmem_max
    rcases mem_image.mp hmem_max with ⟨u, _, hu_eq⟩
    rw [← hu_eq]
    have hdeg_lt : (H.degree u.1 : ℝ) < (n : ℝ) ^ ((r : ℝ) - 1 - δ₁) := by
      by_contra! hge; exact (Finset.mem_sdiff.mp u.2).2 (mem_filter.mpr ⟨mem_univ _, hge⟩)
    have hdeg_ind : H₁.degree u ≤ H.degree u.1 := by
      rw [degree_induceSubtype, UniformHypergraph.degree_def, UniformHypergraph.degree_def]
      exact card_le_card fun e he ↦ UniformHypergraph.mem_incEdges_iff.mpr
        ⟨(UniformHypergraph.mem_induce_edges_iff.mp
          (UniformHypergraph.mem_incEdges_iff.mp he).1).1,
          (UniformHypergraph.mem_incEdges_iff.mp he).2⟩
    exact ((Nat.cast_le.mpr hdeg_ind).trans_lt hdeg_lt).le
  have hH1_hat_le : H₁.degreePower p_hat ≤ C_small * (n : ℝ) ^ (1 + p_hat * α) := by
    have h1 := degreePower_le_pNormTuranNumber_of_fintype (isFree_induceSubtype hHfree V₁) p_hat
    rw [Fintype.card_coe] at h1
    have h1pα_pos : 0 ≤ 1 + p_hat * α := by
      have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have : 0 < α := by linarith
      positivity
    have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (by exact_mod_cast (card_le_univ V₁).trans_eq (Fintype.card_fin n) : (#V₁ : ℝ) ≤ (n : ℝ))
      h1pα_pos
    exact (h1.trans (hN_small (#V₁) hm₁_ge)).trans (mul_le_mul_of_nonneg_left hpow hC_small_pos.le)
  have hH1_hi : H₁.degreePower p ≤
      C_small * (n : ℝ) ^ (1 + p_hat * α + ((r : ℝ) - 1 - δ₁) * (p - p_hat)) := by
    have hmax_pow := Real.rpow_le_rpow (Nat.cast_nonneg _) hmax_le (sub_nonneg.mpr hp_hat_le_p)
    rw [← Real.rpow_mul hn_pos.le] at hmax_pow
    exact (fact_p_q_norm_upper (by omega : 1 ≤ r) H₁ hp_hat_pos hp_hat_le_p).1.trans
      ((mul_le_mul hH1_hat_le hmax_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (mul_nonneg hC_small_pos.le (Real.rpow_nonneg hn_pos.le _))).trans_eq
        (by rw [mul_assoc, ← Real.rpow_add hn_pos]))
  have hdiv := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos
    (1 + p_hat * α + ((r : ℝ) - 1 - δ₁) * (p - p_hat)))).mpr (hH1_lo.trans hH1_hi)
  have hexp_diff : p * ((r : ℝ) - 1) - (1 + p_hat * α + ((r : ℝ) - 1 - δ₁) * (p - p_hat)) =
      (p_star - p_hat) * δ₁ := by
    have hp_hat_mul : p_hat * ((r : ℝ) - 1 - α) = 1 - (p - p_star) * δ₁ := by
      dsimp only [p_hat]; exact div_mul_cancel₀ _ hgap_pos.ne'
    linarith
  rw [mul_div_assoc, ← Real.rpow_sub hn_pos, hexp_diff] at hdiv
  linarith

end LargeP

end Papers.arxiv_2411_15579
