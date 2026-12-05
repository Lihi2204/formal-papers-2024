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

public import Papers.arxiv_2411_15579.Preliminaries

/-!
# $\Delta$-Almost-Regularization under the $p$-Norm

This module formalizes Section 3 of `arXiv:2411.15579`: the
$p$-norm extension of the Erdős–Simonovits $\Delta$-almost-regularization lemma and its
stopped-iteration invariant claim, proved under standard Lean axioms inside
`namespace Papers.arxiv_2411_15579`.

Crucially for downstream applications (`\label{PROP:r-graph-small-p}` in Section 4), the
regularization constant `K ≥ 2` depends **only** on `(r, α, p, ε)` and is uniform across all
density constants `C > 0` (only the vertex-count threshold `N₀` depends on `C`).

## Main declarations

- `claim_regularization_k`: stopped-step invariants for the
  iterative vertex-subset regularization process $\mathcal{G} = \mathcal{G}_0 \supseteq \cdots
  \supseteq \mathcal{G}_k$ and pruned subhypergraph $W = V(\mathcal{G}_k) \setminus U_k$.
- `lemma_regularization_p_norm`: the $p$-norm $\Delta$-almost-regularization lemma
  (`\label{LEMMA:regularization-p-norm}`, assertions (i)–(iv)).

## Source correspondence

- `arXiv-version.tex`:
  - `\label{LEMMA:regularization-p-norm}` (`lines 646–962`): `lemma_regularization_p_norm`.
  - `\label{CLAIM:regularization-k}` (`lines 887–897`): `claim_regularization_k`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_15579

open Finset TauCeti

/-! ### Induced-subtype and degree-moment helpers -/

section SubtypeInduceHelpers

private lemma subtype_map_subtype_local {V : Type*} [DecidableEq V] {S : Finset V}
    (A : Finset ↥S) :
    (A.map (Function.Embedding.subtype (· ∈ S))).subtype (· ∈ S) = A := by
  ext x
  simp

private lemma map_subtype_of_subset_local {V : Type*} [DecidableEq V] {S S' : Finset V}
    (hsub : S' ⊆ S) :
    (S'.subtype (· ∈ S)).map (Function.Embedding.subtype (· ∈ S)) = S' := by
  ext v
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_left, exists_prop, exists_eq_right_right]
  exact ⟨fun ⟨hv, _⟩ ↦ hv, fun hv ↦ ⟨hv, hsub hv⟩⟩

private lemma subtype_union_local {V : Type*} [DecidableEq V] (S X Y : Finset V) :
    (X ∪ Y).subtype (· ∈ S) = X.subtype (· ∈ S) ∪ Y.subtype (· ∈ S) := by
  ext x
  simp [mem_subtype]

private lemma degree_induce_mono {r : ℕ} {V : Type*} [DecidableEq V] (G : UniformHypergraph r V)
    {S₁ S₂ : Finset V} (hsub : S₁ ⊆ S₂) (v : V) :
    (G.induce S₁).degree v ≤ (G.induce S₂).degree v := by
  rw [UniformHypergraph.degree_def, UniformHypergraph.degree_def]
  refine card_le_card fun e he ↦ ?_
  rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨he₁, hve⟩
  rcases UniformHypergraph.mem_induce_edges_iff.mp he₁ with ⟨heG, heS₁⟩
  exact UniformHypergraph.mem_incEdges_iff.mpr
    ⟨UniformHypergraph.mem_induce_edges_iff.mpr ⟨heG, heS₁.trans hsub⟩, hve⟩

private lemma degree_induce_induceSubtype {r : ℕ} {V : Type*} [DecidableEq V]
    (G : UniformHypergraph r V) {S' S : Finset V} (hsub : S' ⊆ S) (x : ↥S) :
    ((induceSubtype G S).induce (S'.subtype (· ∈ S))).degree x = (G.induce S').degree x.1 := by
  rw [UniformHypergraph.degree_def, UniformHypergraph.degree_def]
  refine card_bij' (fun e' _ ↦ e'.map (Function.Embedding.subtype (· ∈ S)))
    (fun e _ ↦ e.subtype (· ∈ S)) ?_ ?_
    (fun e' _ ↦ subtype_map_subtype_local e') ?_
  · intro e' he'
    rcases UniformHypergraph.mem_incEdges_iff.mp he' with ⟨he'H, hxe'⟩
    rcases UniformHypergraph.mem_induce_edges_iff.mp he'H with ⟨he'GS, he'S'⟩
    have heG : e'.map (Function.Embedding.subtype (· ∈ S)) ∈ G.edges :=
      mem_edges_induceSubtype_iff.mp he'GS
    refine UniformHypergraph.mem_incEdges_iff.mpr
      ⟨UniformHypergraph.mem_induce_edges_iff.mpr ⟨heG, ?_⟩, mem_map.mpr ⟨x, hxe', rfl⟩⟩
    intro v hv
    rcases mem_map.mp hv with ⟨y, hy, rfl⟩
    exact mem_subtype.mp (he'S' hy)
  · intro e he
    rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, hxe⟩
    rcases UniformHypergraph.mem_induce_edges_iff.mp heH with ⟨heG, heS'⟩
    refine UniformHypergraph.mem_incEdges_iff.mpr
      ⟨UniformHypergraph.mem_induce_edges_iff.mpr ⟨?_, ?_⟩, mem_subtype.mpr hxe⟩
    · rw [mem_edges_induceSubtype_iff, map_subtype_of_subset_local (heS'.trans hsub)]
      exact heG
    · intro y hy
      exact mem_subtype.mpr (heS' (mem_subtype.mp hy))
  · intro e he
    rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heH, -⟩
    exact map_subtype_of_subset_local
      ((UniformHypergraph.mem_induce_edges_iff.mp heH).2.trans hsub)

private lemma degreePower_le_card_rpow {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp : 0 < p)
    {U : Type*} [Fintype U] [DecidableEq U] (hU : 1 ≤ Fintype.card U)
    (H : UniformHypergraph r U) :
    H.degreePower p ≤ (Fintype.card U : ℝ) ^ (1 + p * ((r : ℝ) - 1)) := by
  have hU_pos : (0 : ℝ) < (Fintype.card U : ℝ) := Nat.cast_pos.mpr hU
  have hdeg_le : ∀ u : U, (H.degree u : ℝ) ^ p ≤
      (Fintype.card U : ℝ) ^ (p * ((r : ℝ) - 1)) := by
    intro u
    have hdu : H.degree u ≤ (Fintype.card U) ^ (r - 1) := by
      rw [← card_edges_hypergraphLink_eq_degree]
      have hsub : (hypergraphLink H u).edges ⊆ (univ : Finset U).powersetCard (r - 1) :=
        fun S hS ↦ mem_powersetCard.mpr ⟨subset_univ S, (mem_edges_hypergraphLink_iff.mp hS).1⟩
      exact (card_le_card hsub).trans
        (by rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _)
    calc (H.degree u : ℝ) ^ p
        ≤ (((Fintype.card U) ^ (r - 1) : ℕ) : ℝ) ^ p :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hdu) hp.le
      _ = ((Fintype.card U : ℝ) ^ (((r - 1 : ℕ) : ℝ))) ^ p := by
          rw [Nat.cast_pow, Real.rpow_natCast]
      _ = (Fintype.card U : ℝ) ^ (p * ((r : ℝ) - 1)) := by
          rw [← Real.rpow_mul hU_pos.le, mul_comm, Nat.cast_sub hr, Nat.cast_one]
  rw [UniformHypergraph.degreePower_def]
  calc ∑ u : U, (H.degree u : ℝ) ^ p
      ≤ ∑ _u : U, (Fintype.card U : ℝ) ^ (p * ((r : ℝ) - 1)) := sum_le_sum fun u _ ↦ hdeg_le u
    _ = (Fintype.card U : ℝ) ^ (1 : ℝ) * (Fintype.card U : ℝ) ^ (p * ((r : ℝ) - 1)) := by
        rw [sum_const, card_univ, nsmul_eq_mul, Real.rpow_one]
    _ = (Fintype.card U : ℝ) ^ (1 + p * ((r : ℝ) - 1)) :=
        (Real.rpow_add hU_pos 1 (p * ((r : ℝ) - 1))).symm

end SubtypeInduceHelpers

/-! ### Parameter selection (uniform in `C`) -/

section ParameterChoices

private lemma exists_eps_one {r : ℕ} (hr : 2 ≤ r) {p ε : ℝ} (hp : 1 ≤ p)
    (hε_lo : 0 < ε) (hε_hi : ε < 1) :
    ∃ ε₁ : ℝ, 0 < ε₁ ∧ ε₁ < 1 ∧
      (1 - ε) ^ (1 / p) + (((r - 1 : ℕ) : ℝ) * ε₁) ^ (1 / p) ≤ 1 - ε₁ ∧
      ε₁ + (1 - ε₁) ^ p ≤ 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_hi
  have h1ε_lt : 1 - ε < 1 := sub_lt_self 1 hε_lo
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let θ : ℝ := 1 - (1 - ε) ^ (1 / p)
  have hθ_pos : 0 < θ := sub_pos.mpr (Real.rpow_lt_one h1ε_pos.le h1ε_lt (by positivity))
  have hθ_lt : θ < 1 := sub_lt_self 1 (Real.rpow_pos_of_pos h1ε_pos _)
  let ε₁ : ℝ := min (θ / 2) ((θ / 2) ^ p / ((r - 1 : ℕ) : ℝ))
  have hθ2_pos : 0 < θ / 2 := half_pos hθ_pos
  have hε₁_pos : 0 < ε₁ := lt_min hθ2_pos (div_pos (Real.rpow_pos_of_pos hθ2_pos p) hr1_pos)
  have hε₁_le_half : ε₁ ≤ θ / 2 := min_le_left _ _
  have hε₁_lt : ε₁ < 1 := hε₁_le_half.trans_lt (by linarith)
  refine ⟨ε₁, hε₁_pos, hε₁_lt, ?_, ?_⟩
  · have hmul_le : ((r - 1 : ℕ) : ℝ) * ε₁ ≤ (θ / 2) ^ p := by
      have hle : ε₁ ≤ (θ / 2) ^ p / ((r - 1 : ℕ) : ℝ) := min_le_right _ _
      exact (le_div_iff₀' hr1_pos).mp hle
    have hrpow_le : (((r - 1 : ℕ) : ℝ) * ε₁) ^ (1 / p) ≤ θ / 2 := by
      have hpow := Real.rpow_le_rpow (mul_nonneg hr1_pos.le hε₁_pos.le) hmul_le
        (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul hθ2_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
    have hθ_def : (1 - ε) ^ (1 / p) = 1 - θ := by dsimp [θ]; ring
    linarith
  · have hpow_le : (1 - ε₁) ^ p ≤ 1 - ε₁ :=
      Real.rpow_le_self_of_le_one (by linarith) (by linarith) hp
    linarith

private lemma exists_reg_K_nat {r : ℕ} {α p δ ε₁ : ℝ} (hδ_pos : 0 < δ) (hε₁_pos : 0 < ε₁) :
    ∃ K_nat : ℕ, 4 ≤ K_nat ∧
      (2 : ℝ) ^ (1 + p * ((r : ℝ) - 1)) ≤ (K_nat : ℝ) ^ δ ∧
      2 * (2 : ℝ) ^ (2 + p * α) / ε₁ ≤ (K_nat : ℝ) ^ (2 * δ) := by
  have h2δ_pos : 0 < 2 * δ := by linarith
  let A₁ : ℝ := (2 : ℝ) ^ (1 + p * ((r : ℝ) - 1))
  let A₂ : ℝ := 2 * (2 : ℝ) ^ (2 + p * α) / ε₁
  have hA₁_pos : 0 < A₁ := Real.rpow_pos_of_pos (by norm_num) _
  have hA₂_pos : 0 < A₂ :=
    div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) hε₁_pos
  let B₁ : ℝ := A₁ ^ (1 / δ)
  let B₂ : ℝ := A₂ ^ (1 / (2 * δ))
  let K_nat : ℕ := max 4 (⌈max B₁ B₂⌉₊ + 1)
  refine ⟨K_nat, le_max_left _ _, ?_, ?_⟩
  · have hB₁_le : B₁ ≤ (K_nat : ℝ) := by
      have h1 : B₁ ≤ max B₁ B₂ := le_max_left _ _
      have h2 : (⌈max B₁ B₂⌉₊ : ℝ) ≤ (K_nat : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right 4 _)
      exact h1.trans ((Nat.le_ceil _).trans h2)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA₁_pos.le _) hB₁_le hδ_pos.le
    rwa [← Real.rpow_mul hA₁_pos.le, one_div_mul_cancel hδ_pos.ne', Real.rpow_one] at hpow
  · have hB₂_le : B₂ ≤ (K_nat : ℝ) := by
      have h1 : B₂ ≤ max B₁ B₂ := le_max_right _ _
      have h2 : (⌈max B₁ B₂⌉₊ : ℝ) ≤ (K_nat : ℝ) := by
        exact_mod_cast (Nat.le_succ _).trans (le_max_right 4 _)
      exact h1.trans ((Nat.le_ceil _).trans h2)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA₂_pos.le _) hB₂_le h2δ_pos.le
    rwa [← Real.rpow_mul hA₂_pos.le, one_div_mul_cancel h2δ_pos.ne', Real.rpow_one] at hpow

private lemma exists_reg_N1 {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp : 1 ≤ p)
    {K_nat : ℕ} (hK : 4 ≤ K_nat) :
    ∃ N₁ : ℕ, K_nat ≤ N₁ ∧
      ∀ {U : Type*} [Fintype U] [DecidableEq U], N₁ ≤ Fintype.card U →
        ∀ (H : UniformHypergraph r U) (A : Finset U),
          ∃ B : Finset U, #B = Fintype.card U / K_nat ∧
            (1 / (2 * (K_nat : ℝ) ^ (p * ((r - 1 : ℕ) : ℝ)))) *
                (∑ u ∈ A, (H.degree u : ℝ) ^ p) ≤
              ∑ u ∈ A, ((H.induce (A ∪ B)).degree u : ℝ) ^ p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : ℝ := p * ((r - 1 : ℕ) : ℝ)
  have hq_pos : 0 < q := mul_pos hp_pos hr1_pos
  rcases prop_random_sample hr hp (by norm_num : (0 : ℝ) < 1 / 4) with ⟨M_samp, hM_samp⟩
  let c : ℝ := (2 / 3 : ℝ) ^ (1 / q)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by norm_num) _
  have hc_lt : c < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  let N₁ : ℕ := max (K_nat * (M_samp + 1)) (⌈(K_nat : ℝ) / (1 - c)⌉₊ + 1)
  have hK_le_N₁ : K_nat ≤ N₁ := by
    have h1 : K_nat ≤ K_nat * (M_samp + 1) := Nat.le_mul_of_pos_right _ (by omega)
    exact h1.trans (le_max_left _ _)
  refine ⟨N₁, hK_le_N₁, fun {U} _ _ hs H A ↦ ?_⟩
  let s : ℕ := Fintype.card U
  let m_step : ℕ := s / K_nat
  have hm_ge : M_samp ≤ m_step := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : K_nat * (M_samp + 1) ≤ s := (le_max_left _ _).trans hs
    have h2 : M_samp * K_nat ≤ K_nat * (M_samp + 1) := by
      rw [mul_comm M_samp K_nat]
      exact Nat.mul_le_mul_left K_nat (Nat.le_succ M_samp)
    exact h2.trans h1
  have hm_le : m_step ≤ s := Nat.div_le_self s K_nat
  rcases hM_samp H A hm_ge hm_le with ⟨B, hBcard, hB⟩
  refine ⟨B, hBcard, ?_⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK_pos : (0 : ℝ) < (K_nat : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ceil : (K_nat : ℝ) / (1 - c) ≤ (s : ℝ) := by
    have h1 : ⌈(K_nat : ℝ) / (1 - c)⌉₊ ≤ s :=
      (Nat.le_succ _).trans ((le_max_right _ _).trans hs)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have hc_le : c ≤ 1 - (K_nat : ℝ) / (s : ℝ) := by
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc_lt
    have hmul := (div_le_iff₀ h1c_pos).mp hs_ceil
    have hdiv : (K_nat : ℝ) / (s : ℝ) ≤ 1 - c := (div_le_iff₀ hs_pos).mpr (by linarith)
    linarith
  have h1_sub_nn : 0 ≤ 1 - (K_nat : ℝ) / (s : ℝ) := hc_pos.le.trans hc_le
  have h23_le : (2 / 3 : ℝ) ≤ (1 - (K_nat : ℝ) / (s : ℝ)) ^ q := by
    have hpow := Real.rpow_le_rpow hc_pos.le hc_le hq_pos.le
    dsimp only [c] at hpow
    rwa [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2 / 3), one_div_mul_cancel hq_pos.ne',
      Real.rpow_one] at hpow
  have hdiv_ge : (1 / (K_nat : ℝ)) * (1 - (K_nat : ℝ) / (s : ℝ)) ≤ (m_step : ℝ) / (s : ℝ) := by
    have hnat : s < K_nat * (m_step + 1) := by
      have hdiv := Nat.div_add_mod s K_nat
      have hmod := Nat.mod_lt s (by omega : 0 < K_nat)
      dsimp only [m_step]
      rw [Nat.mul_add, mul_one]
      omega
    have hreal : (s : ℝ) - (K_nat : ℝ) ≤ (K_nat : ℝ) * (m_step : ℝ) := by
      have hcast : (s : ℝ) ≤ (K_nat : ℝ) * ((m_step : ℝ) + 1) := by exact_mod_cast hnat.le
      linarith
    have hprod_pos : 0 < (K_nat : ℝ) * (s : ℝ) := mul_pos hK_pos hs_pos
    have h1 : ((s : ℝ) - (K_nat : ℝ)) / ((K_nat : ℝ) * (s : ℝ)) ≤ (m_step : ℝ) / (s : ℝ) := by
      rw [div_le_div_iff₀ hprod_pos hs_pos]
      nlinarith
    have h2 : (1 / (K_nat : ℝ)) * (1 - (K_nat : ℝ) / (s : ℝ)) =
        ((s : ℝ) - (K_nat : ℝ)) / ((K_nat : ℝ) * (s : ℝ)) := by
      field_simp [hK_pos.ne', hs_pos.ne']
    exact h2.trans_le h1
  have hfactor : 1 / (2 * (K_nat : ℝ) ^ q) ≤
      (1 - 1 / 4 : ℝ) * ((m_step : ℝ) / (s : ℝ)) ^ q := by
    have hpow := Real.rpow_le_rpow (mul_nonneg (by positivity) h1_sub_nn) hdiv_ge hq_pos.le
    rw [Real.mul_rpow (by positivity) h1_sub_nn, Real.div_rpow zero_le_one hK_pos.le,
      Real.one_rpow] at hpow
    have hKq_pos : 0 < (K_nat : ℝ) ^ q := Real.rpow_pos_of_pos hK_pos q
    calc 1 / (2 * (K_nat : ℝ) ^ q)
        = (3 / 4 : ℝ) * ((1 / (K_nat : ℝ) ^ q) * (2 / 3 : ℝ)) := by ring
      _ ≤ (3 / 4 : ℝ) * ((1 / (K_nat : ℝ) ^ q) * (1 - (K_nat : ℝ) / (s : ℝ)) ^ q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h23_le (by positivity))
            (by norm_num)
      _ ≤ (1 - 1 / 4 : ℝ) * ((m_step : ℝ) / (s : ℝ)) ^ q := by
          have : (1 - 1 / 4 : ℝ) = 3 / 4 := by norm_num
          rw [this]
          exact mul_le_mul_of_nonneg_left hpow (by norm_num)
  have hsum_nn : 0 ≤ ∑ u ∈ A, (H.degree u : ℝ) ^ p :=
    sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
  exact (mul_le_mul_of_nonneg_right hfactor hsum_nn).trans hB

end ParameterChoices

/-! ### Heavy-vertex sets, single regularization step, and remainder bound -/

section SingleStepAndRemainder

private noncomputable def heavyVertices {r : ℕ} {V : Type*} [DecidableEq V] (K p : ℝ)
    (G : UniformHypergraph r V) (S : Finset V) : Finset V :=
  S.filter fun v ↦
    K * (induceSubtype G S).degreePower p / (#S : ℝ) ≤ ((G.induce S).degree v : ℝ) ^ p

private lemma heavyVertices_subset {r : ℕ} {V : Type*} [DecidableEq V] (K p : ℝ)
    (G : UniformHypergraph r V) (S : Finset V) :
    heavyVertices K p G S ⊆ S :=
  filter_subset _ S

private lemma card_heavyVertices_le {r : ℕ} {V : Type*} [DecidableEq V] {K p : ℝ} (hK : 0 < K)
    (G : UniformHypergraph r V) {S : Finset V} (hS : 1 ≤ #S)
    (hpos : 0 < (induceSubtype G S).degreePower p) :
    (#(heavyVertices K p G S) : ℝ) ≤ (#S : ℝ) / K := by
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS
  let U := heavyVertices K p G S
  have hsum_ge : (#U : ℝ) * (K * (induceSubtype G S).degreePower p / (#S : ℝ)) ≤
      (induceSubtype G S).degreePower p := by
    calc (#U : ℝ) * (K * (induceSubtype G S).degreePower p / (#S : ℝ))
        = ∑ _v ∈ U, (K * (induceSubtype G S).degreePower p / (#S : ℝ)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ U, ((G.induce S).degree v : ℝ) ^ p :=
          sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
      _ ≤ ∑ v ∈ S, ((G.induce S).degree v : ℝ) ^ p :=
          sum_le_sum_of_subset_of_nonneg (heavyVertices_subset K p G S)
            fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
      _ = (induceSubtype G S).degreePower p := (degreePower_induceSubtype_eq_sum G S p).symm
  have hB_pos : 0 < K * (induceSubtype G S).degreePower p / (#S : ℝ) :=
    div_pos (mul_pos hK hpos) hS_pos
  have hle := (le_div_iff₀ hB_pos).mpr hsum_ge
  have hrew : (induceSubtype G S).degreePower p /
      (K * (induceSubtype G S).degreePower p / (#S : ℝ)) = (#S : ℝ) / K := by
    field_simp [hK.ne', hpos.ne', hS_pos.ne']
  exact hle.trans_eq hrew

universe u in
private lemma regularization_step {r : ℕ} (hr : 2 ≤ r) {α p δ ε₁ : ℝ}
    (hp_lo : 1 ≤ p) (h1pα_pos : 0 < 1 + p * α)
    (h4δ : 4 * δ = 1 + p * α - p * ((r : ℝ) - 1))
    {K_nat N₁ : ℕ} (hK4 : 4 ≤ K_nat) (hK_N₁ : K_nat ≤ N₁)
    (hK_step : 2 * (2 : ℝ) ^ (2 + p * α) / ε₁ ≤ (K_nat : ℝ) ^ (2 * δ))
    {V : Type u} [DecidableEq V]
    (hN₁_samp : ∀ {U : Type u} [Fintype U] [DecidableEq U], N₁ ≤ Fintype.card U →
      ∀ (H : UniformHypergraph r U) (A : Finset U),
        ∃ B : Finset U, #B = Fintype.card U / K_nat ∧
          (1 / (2 * (K_nat : ℝ) ^ (p * ((r - 1 : ℕ) : ℝ)))) *
              (∑ u ∈ A, (H.degree u : ℝ) ^ p) ≤
            ∑ u ∈ A, ((H.induce (A ∪ B)).degree u : ℝ) ^ p)
    (G : UniformHypergraph r V)
    {S : Finset V} (hS_N₁ : N₁ ≤ #S) (hpos : 0 < (induceSubtype G S).degreePower p)
    (hheavy : ε₁ * (induceSubtype G S).degreePower p ≤
      ∑ v ∈ heavyVertices (K_nat : ℝ) p G S, ((G.induce S).degree v : ℝ) ^ p)
    (hε₁_pos : 0 < ε₁) :
    ∃ S' : Finset V, S' ⊆ S ∧ #S' < #S ∧ 1 ≤ #S' ∧
      (#S : ℝ) / (K_nat : ℝ) ≤ (#S' : ℝ) ∧
      (#S' : ℝ) ≤ 2 * (#S : ℝ) / (K_nat : ℝ) ∧
      (K_nat : ℝ) ^ (2 * δ) * ((induceSubtype G S).degreePower p / (#S : ℝ) ^ (1 + p * α)) ≤
        (induceSubtype G S').degreePower p / (#S' : ℝ) ^ (1 + p * α) := by
  let K : ℝ := (K_nat : ℝ)
  have hK_pos : 0 < K := Nat.cast_pos.mpr (by omega)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_lo
  have hS1 : 1 ≤ #S := by omega
  let G_S := induceSubtype G S
  let U_S := heavyVertices K p G S
  have hU_sub : U_S ⊆ S := heavyVertices_subset K p G S
  have hU_card : (#U_S : ℝ) ≤ (#S : ℝ) / K := card_heavyVertices_le hK_pos G hS1 hpos
  let A : Finset ↥S := U_S.subtype (· ∈ S)
  have hcard_coe : N₁ ≤ Fintype.card ↥S := by simpa using hS_N₁
  rcases hN₁_samp hcard_coe G_S A with ⟨B_sub, hB_sub_card, hB_sub⟩
  let B : Finset V := B_sub.map (Function.Embedding.subtype (· ∈ S))
  have hB_sub_S : B ⊆ S := by
    intro v hv
    rcases mem_map.mp hv with ⟨x, _, rfl⟩
    exact x.2
  have hB_card : #B = #S / K_nat := by
    rw [card_map, hB_sub_card, Fintype.card_coe]
  let S₀ : Finset V := U_S ∪ B
  have hS₀_sub : S₀ ⊆ S := union_subset hU_sub hB_sub_S
  have hB_eq : B.subtype (· ∈ S) = B_sub := subtype_map_subtype_local B_sub
  have hsum_A : ∑ u ∈ A, (G_S.degree u : ℝ) ^ p =
      ∑ v ∈ U_S, ((G.induce S).degree v : ℝ) ^ p := by
    simp only [G_S, degree_induceSubtype]
    refine sum_bij (fun u _ ↦ u.1) (fun _ hu ↦ mem_subtype.mp hu)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hU_sub hv⟩, mem_subtype.mpr hv, rfl⟩)
      fun _ _ ↦ rfl
  have hsum_AB : ∑ u ∈ A, ((G_S.induce (A ∪ B_sub)).degree u : ℝ) ^ p =
      ∑ v ∈ U_S, ((G.induce S₀).degree v : ℝ) ^ p := by
    have hAB_eq : A ∪ B_sub = S₀.subtype (· ∈ S) := by
      dsimp only [A, S₀]
      rw [subtype_union_local, hB_eq]
    rw [hAB_eq]
    refine sum_bij (fun u _ ↦ u.1) (fun _ hu ↦ mem_subtype.mp hu)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hU_sub hv⟩, mem_subtype.mpr hv, rfl⟩)
      fun u _ ↦ ?_
    rw [degree_induce_induceSubtype G hS₀_sub u]
  rw [hsum_A, hsum_AB] at hB_sub
  have hex_S' : ∃ S' : Finset V, S₀ ⊆ S' ∧ S' ⊆ S ∧
      (#S : ℝ) / K ≤ (#S' : ℝ) ∧ (#S' : ℝ) ≤ 2 * (#S : ℝ) / K := by
    by_cases hlow : #S ≤ #S₀ * K_nat
    · refine ⟨S₀, Subset.rfl, hS₀_sub, ?_, ?_⟩
      · rw [div_le_iff₀ hK_pos]
        dsimp only [K]
        exact_mod_cast hlow
      · have hcard_le : (#S₀ : ℝ) ≤ (#U_S : ℝ) + (#B : ℝ) := by
          exact_mod_cast card_union_le U_S B
        have hB_le : (#B : ℝ) ≤ (#S : ℝ) / K := by
          rw [hB_card]
          exact Nat.cast_div_le
        have htwo : (#S : ℝ) / K + (#S : ℝ) / K = 2 * (#S : ℝ) / K := by ring
        linarith
    · push Not at hlow
      have hlt_S : #S₀ < #S := by
        have h1 : #S₀ ≤ #S₀ * K_nat := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hsdiff_ne : (S \ S₀).Nonempty := by
        rw [← card_pos, card_sdiff_of_subset hS₀_sub]
        omega
      rcases hsdiff_ne with ⟨w₀, hw₀⟩
      rcases mem_sdiff.mp hw₀ with ⟨hw₀S, hw₀_not⟩
      refine ⟨insert w₀ S₀, subset_insert w₀ S₀, insert_subset hw₀S hS₀_sub, ?_, ?_⟩
      · have hcard_ins : #(insert w₀ S₀) = #S₀ + 1 := card_insert_of_notMem hw₀_not
        have hB_sub_S₀ : #B ≤ #S₀ := card_le_card subset_union_right
        have hgt : #S < (#(insert w₀ S₀)) * K_nat := by
          rw [hcard_ins]
          have hdiv := Nat.div_add_mod (#S) K_nat
          have hmod := Nat.mod_lt (#S) (by omega : 0 < K_nat)
          have hm1 : #S / K_nat + 1 ≤ #S₀ + 1 := by rw [← hB_card]; omega
          have hm2 : (#S / K_nat + 1) * K_nat ≤ (#S₀ + 1) * K_nat :=
            Nat.mul_le_mul_right K_nat hm1
          rw [add_mul, one_mul, mul_comm (#S / K_nat) K_nat] at hm2
          omega
        rw [div_le_iff₀ hK_pos]
        dsimp only [K]
        exact_mod_cast hgt.le
      · have hcard_ins : #(insert w₀ S₀) = #S₀ + 1 := card_insert_of_notMem hw₀_not
        have h2S : (#(insert w₀ S₀)) * K_nat ≤ 2 * #S := by
          rw [hcard_ins, add_mul, one_mul]
          omega
        rw [le_div_iff₀ hK_pos]
        dsimp only [K]
        exact_mod_cast h2S
  rcases hex_S' with ⟨S', hS₀_S', hS'_S, hS'_lo, hS'_hi⟩
  have hK4_real : (4 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hK4
  have hS_ge_K : K ≤ (#S : ℝ) := by dsimp only [K]; exact_mod_cast hK_N₁.trans hS_N₁
  have hS'1 : 1 ≤ #S' := by
    have h1 : (1 : ℝ) ≤ (#S' : ℝ) := by
      have : (1 : ℝ) ≤ (#S : ℝ) / K := (le_div_iff₀ hK_pos).mpr (by linarith)
      exact this.trans hS'_lo
    exact_mod_cast h1
  have hS'_lt : #S' < #S := by
    have hreal : (#S' : ℝ) < (#S : ℝ) := by
      have hS_pos : (0 : ℝ) < (#S : ℝ) := by positivity
      have hdiv4 : 2 * (#S : ℝ) / K ≤ (#S : ℝ) / 2 := by
        rw [div_le_div_iff₀ hK_pos (by norm_num : (0 : ℝ) < 2)]
        nlinarith
      linarith
    exact_mod_cast hreal
  refine ⟨S', hS'_S, hS'_lt, hS'1, hS'_lo, hS'_hi, ?_⟩
  have hr1_eq : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  let q : ℝ := p * ((r : ℝ) - 1)
  have hdeg_S' : ε₁ / (2 * K ^ q) * G_S.degreePower p ≤ (induceSubtype G S').degreePower p := by
    have hq_eq : p * ((r - 1 : ℕ) : ℝ) = q := by rw [hr1_eq]
    calc ε₁ / (2 * K ^ q) * G_S.degreePower p
        = (1 / (2 * K ^ (p * ((r - 1 : ℕ) : ℝ)))) * (ε₁ * G_S.degreePower p) := by
          rw [hq_eq]; ring
      _ ≤ (1 / (2 * K ^ (p * ((r - 1 : ℕ) : ℝ)))) * ∑ v ∈ U_S, ((G.induce S).degree v : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left hheavy (by positivity)
      _ ≤ ∑ v ∈ U_S, ((G.induce S₀).degree v : ℝ) ^ p := hB_sub
      _ ≤ ∑ v ∈ U_S, ((G.induce S').degree v : ℝ) ^ p := by
          refine sum_le_sum fun v _ ↦ Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hp_pos.le
          exact Nat.cast_le.mpr (degree_induce_mono G hS₀_S' v)
      _ ≤ ∑ v ∈ S', ((G.induce S').degree v : ℝ) ^ p :=
          sum_le_sum_of_subset_of_nonneg (subset_union_left.trans hS₀_S')
            fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
      _ = (induceSubtype G S').degreePower p := (degreePower_induceSubtype_eq_sum G S' p).symm
  have hS'_pos : (0 : ℝ) < (#S' : ℝ) := Nat.cast_pos.mpr hS'1
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS1
  have hpow_S' : (#S' : ℝ) ^ (1 + p * α) ≤
      (2 : ℝ) ^ (1 + p * α) * (#S : ℝ) ^ (1 + p * α) / K ^ (1 + p * α) := by
    have h1 := Real.rpow_le_rpow hS'_pos.le hS'_hi h1pα_pos.le
    rw [Real.div_rpow (mul_nonneg (by norm_num) hS_pos.le) hK_pos.le,
      Real.mul_rpow (by norm_num) hS_pos.le] at h1
    exact h1
  have hphi_ge :
      (ε₁ / (2 * K ^ q) * G_S.degreePower p) /
          ((2 : ℝ) ^ (1 + p * α) * (#S : ℝ) ^ (1 + p * α) / K ^ (1 + p * α)) ≤
        (induceSubtype G S').degreePower p / (#S' : ℝ) ^ (1 + p * α) := by
    calc (ε₁ / (2 * K ^ q) * G_S.degreePower p) /
            ((2 : ℝ) ^ (1 + p * α) * (#S : ℝ) ^ (1 + p * α) / K ^ (1 + p * α))
        ≤ (ε₁ / (2 * K ^ q) * G_S.degreePower p) / (#S' : ℝ) ^ (1 + p * α) :=
          div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hS'_pos _) hpow_S'
      _ ≤ (induceSubtype G S').degreePower p / (#S' : ℝ) ^ (1 + p * α) :=
          div_le_div_of_nonneg_right hdeg_S' (Real.rpow_nonneg hS'_pos.le _)
  have hcoeff_eq :
      (ε₁ / (2 * K ^ q) * G_S.degreePower p) /
          ((2 : ℝ) ^ (1 + p * α) * (#S : ℝ) ^ (1 + p * α) / K ^ (1 + p * α)) =
        (ε₁ / ((2 : ℝ) ^ (2 + p * α)) * K ^ (2 * δ)) *
          (K ^ (2 * δ) * (G_S.degreePower p / (#S : ℝ) ^ (1 + p * α))) := by
    have h2_split : (2 : ℝ) * (2 : ℝ) ^ (1 + p * α) = (2 : ℝ) ^ (2 + p * α) := by
      calc (2 : ℝ) * (2 : ℝ) ^ (1 + p * α)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (1 + p * α) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (1 + p * α)) := (Real.rpow_add (by norm_num) 1 (1 + p * α)).symm
        _ = (2 : ℝ) ^ (2 + p * α) := by congr 1; ring
    have hK_split : K ^ (1 + p * α) / K ^ q = K ^ (2 * δ) * K ^ (2 * δ) := by
      rw [← Real.rpow_sub hK_pos, ← h4δ, ← Real.rpow_add hK_pos]
      congr 1
      ring
    have hKq_ne : K ^ q ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
    have hK1_ne : K ^ (1 + p * α) ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
    have h2_ne : (2 : ℝ) ^ (1 + p * α) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have hS_ne : (#S : ℝ) ^ (1 + p * α) ≠ 0 := (Real.rpow_pos_of_pos hS_pos _).ne'
    calc (ε₁ / (2 * K ^ q) * G_S.degreePower p) /
            ((2 : ℝ) ^ (1 + p * α) * (#S : ℝ) ^ (1 + p * α) / K ^ (1 + p * α))
        = (ε₁ / ((2 : ℝ) * (2 : ℝ) ^ (1 + p * α))) * (K ^ (1 + p * α) / K ^ q) *
            (G_S.degreePower p / (#S : ℝ) ^ (1 + p * α)) := by
          field_simp [hKq_ne, hK1_ne, h2_ne, hS_ne]
      _ = (ε₁ / ((2 : ℝ) ^ (2 + p * α)) * K ^ (2 * δ)) *
            (K ^ (2 * δ) * (G_S.degreePower p / (#S : ℝ) ^ (1 + p * α))) := by
          rw [h2_split, hK_split]
          ring
  rw [hcoeff_eq] at hphi_ge
  have h1_le_coeff : 1 ≤ ε₁ / ((2 : ℝ) ^ (2 + p * α)) * K ^ (2 * δ) := by
    have h22_pos : (0 : ℝ) < (2 : ℝ) ^ (2 + p * α) := Real.rpow_pos_of_pos (by norm_num) _
    have hmul := (div_le_iff₀ hε₁_pos).mp hK_step
    rw [div_mul_eq_mul_div, one_le_div h22_pos]
    linarith
  have hrhs_nn : 0 ≤ K ^ (2 * δ) * (G_S.degreePower p / (#S : ℝ) ^ (1 + p * α)) := by positivity
  exact (le_mul_of_one_le_left hrhs_nn h1_le_coeff).trans hphi_ge

private lemma stopped_heavyVertices_remainder_lt {r : ℕ} (hr : 2 ≤ r) {p ε ε₁ K : ℝ}
    (hp_lo : 1 ≤ p) (hε_hi : ε < 1) (hε₁_pos : 0 < ε₁)
    (hε₁_eq : (1 - ε) ^ (1 / p) + (((r - 1 : ℕ) : ℝ) * ε₁) ^ (1 / p) ≤ 1 - ε₁)
    (hε₁_sum : ε₁ + (1 - ε₁) ^ p ≤ 1) (hK_pos : 0 < K)
    {V : Type*} [DecidableEq V] (G : UniformHypergraph r V)
    {S : Finset V} (hS1 : 1 ≤ #S) (hpos : 0 < (induceSubtype G S).degreePower p)
    (hstop : ∑ v ∈ heavyVertices K p G S, ((G.induce S).degree v : ℝ) ^ p <
      ε₁ * (induceSubtype G S).degreePower p) :
    (1 - ε) * (induceSubtype G S).degreePower p <
      (induceSubtype G (S \ heavyVertices K p G S)).degreePower p := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_lo
  have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS1
  let G_S := induceSubtype G S
  let U := heavyVertices K p G S
  let W := S \ U
  have hU_sub : U ⊆ S := heavyVertices_subset K p G S
  have hW_sub : W ⊆ S := sdiff_subset
  have hdisj_UW : Disjoint U W := disjoint_sdiff_self_right
  have hunion_UW : U ∪ W = S := union_sdiff_of_subset hU_sub
  let B : ℝ := K * G_S.degreePower p / (#S : ℝ)
  have hB_pos : 0 < B := div_pos (mul_pos hK_pos hpos) hS_pos
  let R : UniformHypergraph r V :=
    { edges := (G.induce S).edges \ (G.induce W).edges
      edge_card := fun e he ↦ (G.induce S).edge_card e (mem_sdiff.mp he).1 }
  have hdeg_split : ∀ v : V, (G.induce S).degree v = (G.induce W).degree v + R.degree v := by
    intro v
    rw [UniformHypergraph.degree_def, UniformHypergraph.degree_def, UniformHypergraph.degree_def]
    have hsub_inc : (G.induce W).incEdges v ⊆ (G.induce S).incEdges v := by
      intro e he
      rcases UniformHypergraph.mem_incEdges_iff.mp he with ⟨heW, hve⟩
      rcases UniformHypergraph.mem_induce_edges_iff.mp heW with ⟨heG, heW'⟩
      exact UniformHypergraph.mem_incEdges_iff.mpr
        ⟨UniformHypergraph.mem_induce_edges_iff.mpr ⟨heG, heW'.trans hW_sub⟩, hve⟩
    have hR_inc : R.incEdges v = (G.induce S).incEdges v \ (G.induce W).incEdges v := by
      ext e
      simp only [R, UniformHypergraph.mem_incEdges_iff, UniformHypergraph.mem_induce_edges_iff,
        mem_sdiff]
      tauto
    rw [hR_inc, ← card_union_of_disjoint disjoint_sdiff_self_right,
      union_sdiff_of_subset hsub_inc]
  have hsum_R_deg : ∑ v ∈ W, R.degree v ≤ (r - 1) * ∑ u ∈ U, R.degree u := by
    have hswap : ∀ X : Finset V, ∑ x ∈ X, R.degree x = ∑ e ∈ R.edges, #(e ∩ X) := by
      intro X
      have h1 : ∀ x ∈ X, R.degree x = ∑ e ∈ R.edges, if x ∈ e then 1 else 0 := by
        intro x _
        rw [UniformHypergraph.degree_def, UniformHypergraph.incEdges_def, card_eq_sum_ones,
          sum_filter]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [inter_comm, ← filter_mem_eq_inter, card_eq_sum_ones, sum_filter]
    rw [hswap W, hswap U, mul_sum]
    refine sum_le_sum fun e he ↦ ?_
    rcases mem_sdiff.mp he with ⟨heS, he_notW⟩
    rcases UniformHypergraph.mem_induce_edges_iff.mp heS with ⟨heG, heS_sub⟩
    have he_card : #e = r := G.edge_card e heG
    have he_union : (e ∩ U) ∪ (e ∩ W) = e := by
      rw [← inter_union_distrib_left, hunion_UW, inter_eq_left.mpr heS_sub]
    have he_disj : Disjoint (e ∩ U) (e ∩ W) :=
      hdisj_UW.mono inter_subset_right inter_subset_right
    have hsum_e : #(e ∩ U) + #(e ∩ W) = r := by
      rw [← card_union_of_disjoint he_disj, he_union, he_card]
    have hU_pos : 1 ≤ #(e ∩ U) := by
      by_contra h0
      have hemp : e ∩ U = ∅ := card_eq_zero.mp (by omega)
      refine he_notW (UniformHypergraph.mem_induce_edges_iff.mpr ⟨heG, fun x hx ↦ ?_⟩)
      have hxUW : x ∈ (e ∩ U) ∪ (e ∩ W) := he_union.symm ▸ hx
      rw [hemp, empty_union] at hxUW
      exact (mem_inter.mp hxUW).2
    have hW_le : #(e ∩ W) ≤ r - 1 := by omega
    calc #(e ∩ W)
        ≤ (r - 1) * 1 := by omega
      _ ≤ (r - 1) * #(e ∩ U) := Nat.mul_le_mul_left (r - 1) hU_pos
  have hsum_R_p : ∑ v ∈ W, (R.degree v : ℝ) ^ p ≤
      ((r - 1 : ℕ) : ℝ) * ε₁ * G_S.degreePower p := by
    have hW_term : ∀ v ∈ W, (R.degree v : ℝ) ^ p ≤ (R.degree v : ℝ) * B ^ ((p - 1) / p) := by
      intro v hv
      rcases Nat.eq_zero_or_pos (R.degree v) with h0 | hd_pos
      · rw [h0, Nat.cast_zero, Real.zero_rpow hp_pos.ne', zero_mul]
      · have hdR_le : R.degree v ≤ (G.induce S).degree v := by
          have := hdeg_split v
          omega
        have hdS_pos : (0 : ℝ) < ((G.induce S).degree v : ℝ) :=
          Nat.cast_pos.mpr (hd_pos.trans_le hdR_le)
        have hdR_pos : (0 : ℝ) < (R.degree v : ℝ) := Nat.cast_pos.mpr hd_pos
        have hv_lt : ((G.induce S).degree v : ℝ) ^ p < B := by
          rcases mem_sdiff.mp hv with ⟨hvS, hv_notU⟩
          have hnot : ¬ (B ≤ ((G.induce S).degree v : ℝ) ^ p) :=
            fun hle ↦ hv_notU (mem_filter.mpr ⟨hvS, hle⟩)
          exact lt_of_not_ge hnot
        have hdS_le_B : ((G.induce S).degree v : ℝ) ≤ B ^ (1 / p) := by
          have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hdS_pos.le p) hv_lt.le
            (by positivity : 0 ≤ 1 / p)
          rwa [← Real.rpow_mul hdS_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
        have hdR_pm1 : (R.degree v : ℝ) ^ (p - 1) ≤ B ^ ((p - 1) / p) := by
          have h1 : (R.degree v : ℝ) ≤ B ^ (1 / p) :=
            (Nat.cast_le.mpr hdR_le).trans hdS_le_B
          have h2 := Real.rpow_le_rpow hdR_pos.le h1 (sub_nonneg.mpr hp_lo)
          rwa [← Real.rpow_mul hB_pos.le, one_div_mul_eq_div] at h2
        calc (R.degree v : ℝ) ^ p
            = (R.degree v : ℝ) ^ (1 : ℝ) * (R.degree v : ℝ) ^ (p - 1) := by
              rw [← Real.rpow_add hdR_pos, add_sub_cancel]
          _ = (R.degree v : ℝ) * (R.degree v : ℝ) ^ (p - 1) := by rw [Real.rpow_one]
          _ ≤ (R.degree v : ℝ) * B ^ ((p - 1) / p) :=
              mul_le_mul_of_nonneg_left hdR_pm1 hdR_pos.le
    have hU_term : ∀ u ∈ U, (R.degree u : ℝ) * B ^ ((p - 1) / p) ≤
        ((G.induce S).degree u : ℝ) ^ p := by
      intro u hu
      have hu_ge : B ≤ ((G.induce S).degree u : ℝ) ^ p := (mem_filter.mp hu).2
      have hdS_pos : (0 : ℝ) < ((G.induce S).degree u : ℝ) := by
        by_contra hle0
        have h0 : (G.induce S).degree u = 0 := by
          have : ((G.induce S).degree u : ℝ) ≤ 0 := not_lt.mp hle0
          exact_mod_cast le_antisymm (by exact_mod_cast this) (Nat.zero_le _)
        rw [h0, Nat.cast_zero, Real.zero_rpow hp_pos.ne'] at hu_ge
        linarith
      have hB_le_dS : B ^ (1 / p) ≤ ((G.induce S).degree u : ℝ) := by
        have hpow := Real.rpow_le_rpow hB_pos.le hu_ge (by positivity : 0 ≤ 1 / p)
        rwa [← Real.rpow_mul hdS_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hpow
      have hB_pm1 : B ^ ((p - 1) / p) ≤ ((G.induce S).degree u : ℝ) ^ (p - 1) := by
        have h2 :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hB_le_dS (sub_nonneg.mpr hp_lo)
        rwa [← Real.rpow_mul hB_pos.le, one_div_mul_eq_div] at h2
      have hdR_le : (R.degree u : ℝ) ≤ ((G.induce S).degree u : ℝ) := by
        have := hdeg_split u
        exact_mod_cast (by omega : R.degree u ≤ (G.induce S).degree u)
      calc (R.degree u : ℝ) * B ^ ((p - 1) / p)
          ≤ ((G.induce S).degree u : ℝ) * ((G.induce S).degree u : ℝ) ^ (p - 1) :=
            mul_le_mul hdR_le hB_pm1 (Real.rpow_nonneg hB_pos.le _) hdS_pos.le
        _ = ((G.induce S).degree u : ℝ) ^ (1 : ℝ) * ((G.induce S).degree u : ℝ) ^ (p - 1) := by
            rw [Real.rpow_one]
        _ = ((G.induce S).degree u : ℝ) ^ p := by
            rw [← Real.rpow_add hdS_pos, add_sub_cancel]
    calc ∑ v ∈ W, (R.degree v : ℝ) ^ p
        ≤ ∑ v ∈ W, (R.degree v : ℝ) * B ^ ((p - 1) / p) := sum_le_sum hW_term
      _ = (∑ v ∈ W, (R.degree v : ℝ)) * B ^ ((p - 1) / p) := (sum_mul _ _ _).symm
      _ ≤ (((r - 1 : ℕ) : ℝ) * ∑ u ∈ U, (R.degree u : ℝ)) * B ^ ((p - 1) / p) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hB_pos.le _)
          exact_mod_cast hsum_R_deg
      _ = ((r - 1 : ℕ) : ℝ) * ∑ u ∈ U, (R.degree u : ℝ) * B ^ ((p - 1) / p) := by
          rw [mul_assoc, sum_mul]
      _ ≤ ((r - 1 : ℕ) : ℝ) * ∑ u ∈ U, ((G.induce S).degree u : ℝ) ^ p :=
          mul_le_mul_of_nonneg_left (sum_le_sum hU_term) (Nat.cast_nonneg _)
      _ ≤ ((r - 1 : ℕ) : ℝ) * (ε₁ * G_S.degreePower p) :=
          mul_le_mul_of_nonneg_left hstop.le (Nat.cast_nonneg _)
      _ = ((r - 1 : ℕ) : ℝ) * ε₁ * G_S.degreePower p := (mul_assoc _ _ _).symm
  by_contra hnot_lt
  have hH_le : (induceSubtype G W).degreePower p ≤ (1 - ε) * G_S.degreePower p :=
    le_of_not_gt hnot_lt
  have hmink : (∑ v ∈ W, ((G.induce S).degree v : ℝ) ^ p) ^ (1 / p) ≤
      ((induceSubtype G W).degreePower p) ^ (1 / p) +
        (∑ v ∈ W, (R.degree v : ℝ) ^ p) ^ (1 / p) := by
    have hsplit_sum : ∑ v ∈ W, ((G.induce S).degree v : ℝ) ^ p =
        ∑ v ∈ W, (((G.induce W).degree v : ℝ) + (R.degree v : ℝ)) ^ p := by
      refine sum_congr rfl fun v _ ↦ ?_
      rw [hdeg_split v, Nat.cast_add]
    rw [hsplit_sum, degreePower_induceSubtype_eq_sum G W p]
    exact Finset.rpow_sum_add_le_of_nonneg (s := W)
      (x := fun v ↦ ((G.induce W).degree v : ℝ)) (y := fun v ↦ (R.degree v : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (fun _ _ ↦ Nat.cast_nonneg _) hp_lo
  have h1ε_nn : 0 ≤ 1 - ε := (sub_pos.mpr hε_hi).le
  have hr1ε₁_nn : 0 ≤ ((r - 1 : ℕ) : ℝ) * ε₁ := mul_nonneg (Nat.cast_nonneg _) hε₁_pos.le
  have hW_rpow_le : (∑ v ∈ W, ((G.induce S).degree v : ℝ) ^ p) ^ (1 / p) ≤
      (1 - ε₁) * G_S.degreePower p ^ (1 / p) := by
    have h1 : ((induceSubtype G W).degreePower p) ^ (1 / p) ≤
        (1 - ε) ^ (1 / p) * G_S.degreePower p ^ (1 / p) := by
      have hp1 := Real.rpow_le_rpow ((induceSubtype G W).degreePower_nonneg p) hH_le
        (by positivity : 0 ≤ 1 / p)
      rwa [Real.mul_rpow h1ε_nn hpos.le] at hp1
    have h2 : (∑ v ∈ W, (R.degree v : ℝ) ^ p) ^ (1 / p) ≤
        (((r - 1 : ℕ) : ℝ) * ε₁) ^ (1 / p) * G_S.degreePower p ^ (1 / p) := by
      have hp2 := Real.rpow_le_rpow
        (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p)
        hsum_R_p (by positivity : 0 ≤ 1 / p)
      rwa [Real.mul_rpow hr1ε₁_nn hpos.le] at hp2
    calc (∑ v ∈ W, ((G.induce S).degree v : ℝ) ^ p) ^ (1 / p)
        ≤ (1 - ε) ^ (1 / p) * G_S.degreePower p ^ (1 / p) +
            (((r - 1 : ℕ) : ℝ) * ε₁) ^ (1 / p) * G_S.degreePower p ^ (1 / p) :=
          hmink.trans (add_le_add h1 h2)
      _ = ((1 - ε) ^ (1 / p) + (((r - 1 : ℕ) : ℝ) * ε₁) ^ (1 / p)) *
            G_S.degreePower p ^ (1 / p) := (add_mul _ _ _).symm
      _ ≤ (1 - ε₁) * G_S.degreePower p ^ (1 / p) :=
          mul_le_mul_of_nonneg_right hε₁_eq (Real.rpow_nonneg hpos.le _)
  have hW_sum_le : ∑ v ∈ W, ((G.induce S).degree v : ℝ) ^ p ≤
      (1 - ε₁) ^ p * G_S.degreePower p := by
    have h1ε₁_nn : 0 ≤ 1 - ε₁ := by
      have : 0 ≤ (1 - ε) ^ (1 / p) + (((r - 1 : ℕ) : ℝ) * ε₁) ^ (1 / p) := by positivity
      exact this.trans hε₁_eq
    have hsum_nn : 0 ≤ ∑ v ∈ W, ((G.induce S).degree v : ℝ) ^ p :=
      sum_nonneg fun _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) p
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nn _) hW_rpow_le hp_pos.le
    rwa [← Real.rpow_mul hsum_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
      Real.mul_rpow h1ε₁_nn (Real.rpow_nonneg hpos.le _),
      ← Real.rpow_mul hpos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one] at hpow
  have htotal_eq : G_S.degreePower p =
      ∑ u ∈ U, ((G.induce S).degree u : ℝ) ^ p + ∑ v ∈ W, ((G.induce S).degree v : ℝ) ^ p := by
    rw [← sum_union hdisj_UW, hunion_UW, ← degreePower_induceSubtype_eq_sum G S p]
  have hlt_self : G_S.degreePower p < G_S.degreePower p := by
    calc G_S.degreePower p
        = ∑ u ∈ U, ((G.induce S).degree u : ℝ) ^ p +
            ∑ v ∈ W, ((G.induce S).degree v : ℝ) ^ p := htotal_eq
      _ < ε₁ * G_S.degreePower p + (1 - ε₁) ^ p * G_S.degreePower p :=
          add_lt_add_of_lt_of_le hstop hW_sum_le
      _ = (ε₁ + (1 - ε₁) ^ p) * G_S.degreePower p := (add_mul _ _ _).symm
      _ ≤ 1 * G_S.degreePower p := mul_le_mul_of_nonneg_right hε₁_sum hpos.le
      _ = G_S.degreePower p := one_mul _
  exact hlt_self.false

end SingleStepAndRemainder

/-! ### Stopped regularization invariants (`CLAIM:regularization-k`) and main lemma -/

section MainRegularization

private lemma card_Sk_ge_rpow_of_claim {K C δ n_r s_r : ℝ} {k : ℕ}
    (hK_pos : 0 < K) (hC_pos : 0 < C) (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4)
    (hn_pos : 0 < n_r) (hs_pos : 0 < s_r)
    (h2_le : (2 : ℝ) ^ (1 - 4 * δ) ≤ K ^ δ)
    (hSk_lo : (1 / K) ^ k * n_r ≤ s_r) (hSk_hi : s_r ≤ (2 / K) ^ k * n_r)
    (hphi : K ^ (2 * (k : ℝ) * δ) * C ≤ s_r ^ (1 - 4 * δ)) :
    (C ^ (1 / δ) * n_r) ^ (δ / (1 - 3 * δ)) ≤ s_r := by
  have h1_4δ_pos : 0 < 1 - 4 * δ := by linarith
  have h1_3δ_pos : 0 < 1 - 3 * δ := by linarith
  have hstep1 : K ^ (2 * (k : ℝ) * δ) * C ≤ ((2 / K) ^ k * n_r) ^ (1 - 4 * δ) :=
    hphi.trans (Real.rpow_le_rpow hs_pos.le hSk_hi h1_4δ_pos.le)
  have h2K_rpow : ((2 / K) ^ k * n_r) ^ (1 - 4 * δ) ≤
      K ^ ((k : ℝ) * δ - (1 - 4 * δ) * (k : ℝ)) * n_r ^ (1 - 4 * δ) := by
    rw [Real.mul_rpow (pow_nonneg (by positivity) k) hn_pos.le,
      ← Real.rpow_natCast (2 / K) k, ← Real.rpow_mul (by positivity),
      mul_comm (k : ℝ) (1 - 4 * δ), Real.rpow_mul (by positivity),
      Real.div_rpow (by norm_num) hK_pos.le,
      Real.div_rpow (by positivity) (by positivity) (k : ℝ)]
    have hnum : ((2 : ℝ) ^ (1 - 4 * δ)) ^ (k : ℝ) ≤ (K ^ δ) ^ (k : ℝ) :=
      Real.rpow_le_rpow (by positivity) h2_le (Nat.cast_nonneg k)
    have hle_div : ((2 : ℝ) ^ (1 - 4 * δ)) ^ (k : ℝ) / (K ^ (1 - 4 * δ)) ^ (k : ℝ) ≤
        (K ^ δ) ^ (k : ℝ) / (K ^ (1 - 4 * δ)) ^ (k : ℝ) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hK_exp : (K ^ δ) ^ (k : ℝ) / (K ^ (1 - 4 * δ)) ^ (k : ℝ) =
        K ^ ((k : ℝ) * δ - (1 - 4 * δ) * (k : ℝ)) := by
      rw [← Real.rpow_mul hK_pos.le, ← Real.rpow_mul hK_pos.le, ← Real.rpow_sub hK_pos]
      congr 1; ring
    exact mul_le_mul_of_nonneg_right (hle_div.trans_eq hK_exp) (by positivity)
  have hKk_bound : C * (K ^ k) ^ (1 - 3 * δ) ≤ n_r ^ (1 - 4 * δ) := by
    have hcomb := hstep1.trans h2K_rpow
    have hmul_pos : 0 < K ^ ((1 - 4 * δ) * (k : ℝ) - (k : ℝ) * δ) :=
      Real.rpow_pos_of_pos hK_pos _
    have hmul := mul_le_mul_of_nonneg_left hcomb hmul_pos.le
    have hlhs : K ^ ((1 - 4 * δ) * (k : ℝ) - (k : ℝ) * δ) * (K ^ (2 * (k : ℝ) * δ) * C) =
        C * (K ^ k) ^ (1 - 3 * δ) := by
      rw [← mul_assoc, ← Real.rpow_add hK_pos, ← Real.rpow_natCast K k,
        ← Real.rpow_mul hK_pos.le, mul_comm _ C]
      congr 2; ring
    have hrhs : K ^ ((1 - 4 * δ) * (k : ℝ) - (k : ℝ) * δ) *
        (K ^ ((k : ℝ) * δ - (1 - 4 * δ) * (k : ℝ)) * n_r ^ (1 - 4 * δ)) =
        n_r ^ (1 - 4 * δ) := by
      rw [← mul_assoc, ← Real.rpow_add hK_pos]
      have : ((1 - 4 * δ) * (k : ℝ) - (k : ℝ) * δ) +
          ((k : ℝ) * δ - (1 - 4 * δ) * (k : ℝ)) = 0 := by ring
      rw [this, Real.rpow_zero, one_mul]
    rwa [hlhs, hrhs] at hmul
  have hKk_le : K ^ k ≤ n_r ^ ((1 - 4 * δ) / (1 - 3 * δ)) / C ^ (1 / (1 - 3 * δ)) := by
    have hdiv : (K ^ k) ^ (1 - 3 * δ) ≤ n_r ^ (1 - 4 * δ) / C :=
      (le_div_iff₀' hC_pos).mpr hKk_bound
    have hpow := Real.rpow_le_rpow (by positivity) hdiv (by positivity : 0 ≤ 1 / (1 - 3 * δ))
    rw [← Real.rpow_mul (pow_nonneg hK_pos.le k), mul_one_div_cancel h1_3δ_pos.ne',
      Real.rpow_one, Real.div_rpow (by positivity) hC_pos.le,
      ← Real.rpow_mul hn_pos.le, mul_one_div] at hpow
    exact hpow
  have hSk_ge_div : n_r / K ^ k ≤ s_r := by
    simpa [one_div_pow, div_eq_inv_mul, mul_comm] using hSk_lo
  have h1 : n_r / (n_r ^ ((1 - 4 * δ) / (1 - 3 * δ)) / C ^ (1 / (1 - 3 * δ))) ≤ n_r / K ^ k :=
    div_le_div_of_nonneg_left hn_pos.le (pow_pos hK_pos k) hKk_le
  have h2 : (C ^ (1 / δ) * n_r) ^ (δ / (1 - 3 * δ)) =
      n_r / (n_r ^ ((1 - 4 * δ) / (1 - 3 * δ)) / C ^ (1 / (1 - 3 * δ))) := by
    have hC_exp : (1 / δ) * (δ / (1 - 3 * δ)) = 1 / (1 - 3 * δ) := by field_simp [hδ_pos.ne']
    have hexp : δ / (1 - 3 * δ) = 1 - (1 - 4 * δ) / (1 - 3 * δ) := by
      rw [one_sub_div h1_3δ_pos.ne']; ring
    rw [Real.mul_rpow (Real.rpow_nonneg hC_pos.le _) hn_pos.le,
      ← Real.rpow_mul hC_pos.le, hC_exp, div_div_eq_mul_div, mul_comm n_r, mul_div_assoc,
      hexp, Real.rpow_sub hn_pos, Real.rpow_one]
  exact (h2.trans_le h1).trans hSk_ge_div

/-- Stopped-step invariants of the iterative $p$-norm regularization process (`arXiv-version.tex`,
`\label{CLAIM:regularization-k}` and `\label{equ:Regulization-Hp-Gk}`): there exists `K ≥ 4`
depending only on `(r, α, p, ε)` such that for every `C > 0` and sufficiently large `|V|`, the
process terminates at some step `k : ℕ` on a vertex subset `S_k` whose pruned subset
`W = S_k \ U_k` satisfies the three stopped-step bounds together with
`(1 - ε) * ‖G_k‖_p < ‖G[W]‖_p` and the pointwise degree bound on `W`. -/
theorem claim_regularization_k {r : ℕ} (hr : 2 ≤ r) {α p ε : ℝ}
    (hα_lo : (r : ℝ) - 2 < α) (hα_hi : α < (r : ℝ) - 1)
    (hp_lo : 1 ≤ p) (hp_hi : p < 1 / ((r : ℝ) - 1 - α))
    (hε_lo : 0 < ε) (hε_hi : ε < 1) :
    let δ : ℝ := (1 - p * ((r : ℝ) - 1 - α)) / 4
    ∃ K : ℝ, 4 ≤ K ∧ (2 : ℝ) ^ (1 - 4 * δ) ≤ K ^ δ ∧
      ∀ {C : ℝ}, 0 < C →
        ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
          N₀ ≤ Fintype.card V →
          ∀ G : UniformHypergraph r V,
            C * (Fintype.card V : ℝ) ^ (1 + p * α) ≤ G.degreePower p →
            ∃ (k : ℕ) (S_k W : Finset V),
              W.Nonempty ∧ W ⊆ S_k ∧
              ((#S_k : ℝ) - (#S_k : ℝ) / K ≤ (#W : ℝ) ∧ (#W : ℝ) ≤ (#S_k : ℝ)) ∧
              ((1 / K) ^ k * (Fintype.card V : ℝ) ≤ (#S_k : ℝ) ∧
                (#S_k : ℝ) ≤ (2 / K) ^ k * (Fintype.card V : ℝ)) ∧
              (K ^ (2 * (k : ℝ) * δ) * C ≤
                  (induceSubtype G S_k).degreePower p / (#S_k : ℝ) ^ (1 + p * α) ∧
                (induceSubtype G S_k).degreePower p / (#S_k : ℝ) ^ (1 + p * α) ≤
                  (#S_k : ℝ) ^ (1 - 4 * δ)) ∧
              (1 - ε) * (induceSubtype G S_k).degreePower p <
                (induceSubtype G W).degreePower p ∧
              ∀ v ∈ W, ((G.induce W).degree v : ℝ) ^ p <
                K * (induceSubtype G S_k).degreePower p / (#S_k : ℝ) := by
  intro δ
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_pos : 0 < α := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_lo
  have hgap_pos : 0 < (r : ℝ) - 1 - α := by linarith
  have hp_gap_lt : p * ((r : ℝ) - 1 - α) < 1 := (lt_div_iff₀ hgap_pos).mp hp_hi
  have hp_gap_pos : 0 < p * ((r : ℝ) - 1 - α) := mul_pos hp_pos hgap_pos
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 / 4 := by dsimp [δ]; linarith
  have h1_4δ : 1 - 4 * δ = p * ((r : ℝ) - 1 - α) := by dsimp [δ]; ring
  have h4δ_eq : 4 * δ = 1 + p * α - p * ((r : ℝ) - 1) := by dsimp [δ]; ring
  have h1pα_pos : 0 < 1 + p * α := by nlinarith
  have h1_3δ_pos : 0 < 1 - 3 * δ := by linarith
  rcases exists_eps_one hr hp_lo hε_lo hε_hi with ⟨ε₁, hε₁_pos, _, hε₁_eq, hε₁_sum⟩
  rcases exists_reg_K_nat (r := r) (α := α) (p := p) hδ_pos hε₁_pos with
    ⟨K_nat, hK4, hK_δ, hK_2δ⟩
  rcases exists_reg_N1 hr hp_lo hK4 with ⟨N₁, hK_N₁, hN₁_samp⟩
  let K : ℝ := (K_nat : ℝ)
  have hK4_real : (4 : ℝ) ≤ K := by dsimp only [K]; exact_mod_cast hK4
  have hK_pos : 0 < K := by linarith
  have h2_14δ_le_Kδ : (2 : ℝ) ^ (1 - 4 * δ) ≤ K ^ δ := by
    have hexp_le : 1 - 4 * δ ≤ 1 + p * ((r : ℝ) - 1) := by rw [h1_4δ]; nlinarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le).trans hK_δ
  refine ⟨K, hK4_real, h2_14δ_le_Kδ, fun {C} hC_pos ↦ ?_⟩
  let N₀_real : ℝ := (N₁ : ℝ) ^ ((1 - 3 * δ) / δ) / C ^ (1 / δ)
  let N₀ : ℕ := max N₁ (⌈N₀_real⌉₊ + 1)
  refine ⟨N₀, fun {V} _ _ hn_N₀ G hG_dense ↦ ?_⟩
  let n : ℕ := Fintype.card V
  have hn1 : 1 ≤ n := by
    have : 4 ≤ N₀ := (hK4.trans hK_N₁).trans (le_max_left _ _)
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  let Inv : ℕ → Finset V → Prop := fun i S ↦
    1 ≤ #S ∧
      (1 / K) ^ i * (n : ℝ) ≤ (#S : ℝ) ∧ (#S : ℝ) ≤ (2 / K) ^ i * (n : ℝ) ∧
      (K ^ (2 * δ)) ^ i * C ≤ (induceSubtype G S).degreePower p / (#S : ℝ) ^ (1 + p * α)
  have hInv0 : Inv 0 univ := by
    refine ⟨by simpa [n] using hn1, by simp [n], by simp [n], ?_⟩
    have huniv_eq : (induceSubtype G univ).degreePower p = G.degreePower p := by
      rw [degreePower_induceSubtype G univ hp_pos, UniformHypergraph.induce_univ]
    rw [pow_zero, one_mul, huniv_eq, card_univ]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hn_pos _)).mpr hG_dense
  have hex_stop : ∀ m : ℕ, ∀ i : ℕ, ∀ S : Finset V, #S = m → Inv i S →
      ∃ (k : ℕ) (S_k : Finset V), Inv k S_k ∧
        (#S_k < N₁ ∨
          ∑ v ∈ heavyVertices K p G S_k, ((G.induce S_k).degree v : ℝ) ^ p <
            ε₁ * (induceSubtype G S_k).degreePower p) := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i S hSm hInv
      by_cases hstop : #S < N₁ ∨
          ∑ v ∈ heavyVertices K p G S, ((G.induce S).degree v : ℝ) ^ p <
            ε₁ * (induceSubtype G S).degreePower p
      · exact ⟨i, S, hInv, hstop⟩
      · push Not at hstop
        rcases hstop with ⟨hS_ge_N₁, hheavy_ge⟩
        rcases hInv with ⟨hS1, hlo_i, hhi_i, hphi_i⟩
        have hS_pos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS1
        have hphi_pos : 0 < (K ^ (2 * δ)) ^ i * C :=
          mul_pos (pow_pos (Real.rpow_pos_of_pos hK_pos _) i) hC_pos
        have hdeg_pos : 0 < (induceSubtype G S).degreePower p := by
          have := (le_div_iff₀ (Real.rpow_pos_of_pos hS_pos _)).mp hphi_i
          exact (mul_pos hphi_pos (Real.rpow_pos_of_pos hS_pos _)).trans_le this
        rcases regularization_step hr hp_lo h1pα_pos h4δ_eq hK4 hK_N₁ hK_2δ hN₁_samp G
          hS_ge_N₁ hdeg_pos hheavy_ge hε₁_pos with
          ⟨S', _, hS'_lt, hS'1, hS'_lo, hS'_hi, hS'_phi⟩
        have hInv' : Inv (i + 1) S' := by
          refine ⟨hS'1, ?_, ?_, ?_⟩
          · calc (1 / K) ^ (i + 1) * (n : ℝ)
                = ((1 / K) ^ i * (n : ℝ)) / K := by rw [pow_succ]; ring
              _ ≤ (#S : ℝ) / K := div_le_div_of_nonneg_right hlo_i hK_pos.le
              _ ≤ (#S' : ℝ) := hS'_lo
          · calc (#S' : ℝ)
                ≤ 2 * (#S : ℝ) / K := hS'_hi
              _ ≤ 2 * ((2 / K) ^ i * (n : ℝ)) / K :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hhi_i (by norm_num))
                    hK_pos.le
              _ = (2 / K) ^ (i + 1) * (n : ℝ) := by rw [pow_succ]; ring
          · calc (K ^ (2 * δ)) ^ (i + 1) * C
                = K ^ (2 * δ) * ((K ^ (2 * δ)) ^ i * C) := by rw [pow_succ]; ring
              _ ≤ K ^ (2 * δ) *
                    ((induceSubtype G S).degreePower p / (#S : ℝ) ^ (1 + p * α)) :=
                  mul_le_mul_of_nonneg_left hphi_i (Real.rpow_nonneg hK_pos.le _)
              _ ≤ (induceSubtype G S').degreePower p / (#S' : ℝ) ^ (1 + p * α) := hS'_phi
        exact ih (#S') (hSm ▸ hS'_lt) (i + 1) S' rfl hInv'
  rcases hex_stop (#(univ : Finset V)) 0 univ rfl hInv0 with ⟨k, S_k, hInv_k, hstop_k⟩
  rcases hInv_k with ⟨hSk1, hSk_lo, hSk_hi, hSk_phi⟩
  have hSk_pos : (0 : ℝ) < (#S_k : ℝ) := Nat.cast_pos.mpr hSk1
  have hphi_lo : K ^ (2 * (k : ℝ) * δ) * C ≤
      (induceSubtype G S_k).degreePower p / (#S_k : ℝ) ^ (1 + p * α) := by
    have hpow_eq : (K ^ (2 * δ)) ^ k = K ^ (2 * (k : ℝ) * δ) := by
      rw [← Real.rpow_natCast (K ^ (2 * δ)) k, ← Real.rpow_mul hK_pos.le]
      congr 1; ring
    rwa [← hpow_eq]
  have hphi_hi : (induceSubtype G S_k).degreePower p / (#S_k : ℝ) ^ (1 + p * α) ≤
      (#S_k : ℝ) ^ (1 - 4 * δ) := by
    have hcard_Sk : 1 ≤ Fintype.card ↥S_k := by simpa using hSk1
    have hub := degreePower_le_card_rpow (by omega : 1 ≤ r) hp_pos hcard_Sk (induceSubtype G S_k)
    rw [Fintype.card_coe] at hub
    calc (induceSubtype G S_k).degreePower p / (#S_k : ℝ) ^ (1 + p * α)
        ≤ (#S_k : ℝ) ^ (1 + p * ((r : ℝ) - 1)) / (#S_k : ℝ) ^ (1 + p * α) :=
          div_le_div_of_nonneg_right hub (Real.rpow_nonneg hSk_pos.le _)
      _ = (#S_k : ℝ) ^ (1 - 4 * δ) := by
          rw [← Real.rpow_sub hSk_pos]
          congr 1
          rw [h1_4δ]; ring
  have hSk_ge_formula : (C ^ (1 / δ) * (n : ℝ)) ^ (δ / (1 - 3 * δ)) ≤ (#S_k : ℝ) :=
    card_Sk_ge_rpow_of_claim hK_pos hC_pos hδ_pos hδ_lt hn_pos hSk_pos h2_14δ_le_Kδ
      hSk_lo hSk_hi (hphi_lo.trans hphi_hi)
  have hSk_ge_N₁ : N₁ ≤ #S_k := by
    by_cases hN₁0 : N₁ = 0
    · omega
    · have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN₁0)
      have hn_ge_N₀_real : N₀_real ≤ (n : ℝ) := by
        have hceil : ⌈N₀_real⌉₊ ≤ n := (Nat.le_succ _).trans ((le_max_right _ _).trans hn_N₀)
        exact (Nat.le_ceil _).trans (by exact_mod_cast hceil)
      have hC_n_ge : (N₁ : ℝ) ^ ((1 - 3 * δ) / δ) ≤ C ^ (1 / δ) * (n : ℝ) := by
        have hCδ_pos : 0 < C ^ (1 / δ) := Real.rpow_pos_of_pos hC_pos _
        have := (div_le_iff₀ hCδ_pos).mp hn_ge_N₀_real
        linarith
      have hN₁_le_formula : (N₁ : ℝ) ≤ (C ^ (1 / δ) * (n : ℝ)) ^ (δ / (1 - 3 * δ)) := by
        have hpow := Real.rpow_le_rpow (by positivity) hC_n_ge
          (div_nonneg hδ_pos.le h1_3δ_pos.le)
        have hexp : ((1 - 3 * δ) / δ) * (δ / (1 - 3 * δ)) = 1 := by
          field_simp [hδ_pos.ne', h1_3δ_pos.ne']
        rwa [← Real.rpow_mul hN₁_pos.le, hexp, Real.rpow_one] at hpow
      exact_mod_cast hN₁_le_formula.trans hSk_ge_formula
  have hstop_heavy : ∑ v ∈ heavyVertices K p G S_k, ((G.induce S_k).degree v : ℝ) ^ p <
      ε₁ * (induceSubtype G S_k).degreePower p :=
    hstop_k.resolve_left (not_lt.mpr hSk_ge_N₁)
  have hdeg_Sk_pos : 0 < (induceSubtype G S_k).degreePower p := by
    have h1 : 0 < K ^ (2 * (k : ℝ) * δ) * C :=
      mul_pos (Real.rpow_pos_of_pos hK_pos _) hC_pos
    have h2 := (le_div_iff₀ (Real.rpow_pos_of_pos hSk_pos _)).mp hphi_lo
    exact (mul_pos h1 (Real.rpow_pos_of_pos hSk_pos _)).trans_le h2
  let U_k := heavyVertices K p G S_k
  let W := S_k \ U_k
  have hU_sub : U_k ⊆ S_k := heavyVertices_subset K p G S_k
  have hU_card : (#U_k : ℝ) ≤ (#S_k : ℝ) / K := card_heavyVertices_le hK_pos G hSk1 hdeg_Sk_pos
  have hW_lo : (#S_k : ℝ) - (#S_k : ℝ) / K ≤ (#W : ℝ) := by
    have hcard_sdiff : (#W : ℝ) = (#S_k : ℝ) - (#U_k : ℝ) := by
      dsimp only [W]
      rw [card_sdiff_of_subset hU_sub, Nat.cast_sub (card_le_card hU_sub)]
    linarith
  have hW_hi : (#W : ℝ) ≤ (#S_k : ℝ) := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have hW_ne : W.Nonempty := by
    rw [← card_pos]
    have hpos_W : (0 : ℝ) < (#W : ℝ) := by
      have hdiv : (#S_k : ℝ) / K ≤ (#S_k : ℝ) / 2 :=
        div_le_div_of_nonneg_left hSk_pos.le (by norm_num) (by linarith)
      linarith
    exact_mod_cast hpos_W
  have hH_gt : (1 - ε) * (induceSubtype G S_k).degreePower p <
      (induceSubtype G W).degreePower p :=
    stopped_heavyVertices_remainder_lt hr hp_lo hε_hi hε₁_pos hε₁_eq hε₁_sum hK_pos G
      hSk1 hdeg_Sk_pos hstop_heavy
  refine ⟨k, S_k, W, hW_ne, sdiff_subset, ⟨hW_lo, hW_hi⟩, ⟨hSk_lo, hSk_hi⟩, ⟨hphi_lo, hphi_hi⟩,
    hH_gt, fun v hv ↦ ?_⟩
  rcases mem_sdiff.mp hv with ⟨hvSk, hv_notU⟩
  have hlt_Sk : ((G.induce S_k).degree v : ℝ) ^ p <
      K * (induceSubtype G S_k).degreePower p / (#S_k : ℝ) :=
    lt_of_not_ge fun hge ↦ hv_notU (mem_filter.mpr ⟨hvSk, hge⟩)
  exact (Real.rpow_le_rpow (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (degree_induce_mono G sdiff_subset v)) hp_pos.le).trans_lt hlt_Sk

/-- The $p$-norm $\Delta$-almost-regularization lemma (`arXiv-version.tex`): for `2 ≤ r`, `r - 2
< α < r - 1`,
`1 ≤ p < 1 / (r - 1 - α)`, and `0 < ε < 1`, there exists `K ≥ 2` (depending **only** on
`r, α, p, ε`) such that for every `C > 0` and all sufficiently large `n = Fintype.card V ≥ N₀`,
every `G : UniformHypergraph r V` with `C * n ^ (1 + p * α) ≤ G.degreePower p` contains an
induced subhypergraph `H = induceSubtype G W` on `m = #W ≥ 1` vertices satisfying the density,
vertex-count, maximum-degree, and hyperedge-count bounds. -/
theorem lemma_regularization_p_norm {r : ℕ} (hr : 2 ≤ r) {α p ε : ℝ}
    (hα_lo : (r : ℝ) - 2 < α) (hα_hi : α < (r : ℝ) - 1)
    (hp_lo : 1 ≤ p) (hp_hi : p < 1 / ((r : ℝ) - 1 - α))
    (hε_lo : 0 < ε) (hε_hi : ε < 1) :
    let δ : ℝ := (1 - p * ((r : ℝ) - 1 - α)) / 4
    ∃ K : ℝ, 2 ≤ K ∧
      ∀ {C : ℝ}, 0 < C →
        ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V],
          N₀ ≤ Fintype.card V →
          ∀ G : UniformHypergraph r V,
            C * (Fintype.card V : ℝ) ^ (1 + p * α) ≤ G.degreePower p →
            ∃ (W : Finset V) (hW : W.Nonempty),
              have : Nonempty ↥W := hW.to_subtype
              let H := induceSubtype G W
              let m := #W
              (1 - ε) * C * (m : ℝ) ^ (1 + p * α) ≤ H.degreePower p ∧
                ((C ^ (1 / δ) * (Fintype.card V : ℝ)) ^ (δ / (1 - 3 * δ))) / 2 ≤ (m : ℝ) ∧
                (H.maxDegree : ℝ) ≤ (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ (1 / p) ∧
                ((1 - ε) * C ^ (1 / p) / ((r : ℝ) * K ^ ((p - 1) / p))) * (m : ℝ) ^ (1 + α) <
                  (#H.edges : ℝ) := by
  intro δ
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hα_pos : 0 < α := by linarith
  have hp_pos : 0 < p := zero_lt_one.trans_le hp_lo
  have hgap_pos : 0 < (r : ℝ) - 1 - α := by linarith
  have hp_gap_lt : p * ((r : ℝ) - 1 - α) < 1 := (lt_div_iff₀ hgap_pos).mp hp_hi
  have hp_gap_pos : 0 < p * ((r : ℝ) - 1 - α) := mul_pos hp_pos hgap_pos
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  have hδ_lt : δ < 1 / 4 := by dsimp [δ]; linarith
  have h1pα_pos : 0 < 1 + p * α := by nlinarith
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε_hi
  rcases claim_regularization_k hr hα_lo hα_hi hp_lo hp_hi hε_lo hε_hi with
    ⟨K, hK4, h2_14δ_le_Kδ, hclaim⟩
  have hK2 : 2 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  refine ⟨K, hK2, fun {C} hC_pos ↦ ?_⟩
  rcases hclaim hC_pos with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun {V} _ _ hn G hG ↦ ?_⟩
  rcases hN₀ hn G hG with
    ⟨k, S_k, W, hW_ne, _, ⟨hW_lo, hW_hi⟩, ⟨hSk_lo, hSk_hi⟩, ⟨hphi_lo, hphi_hi⟩, hH_gt, hdeg_W⟩
  refine ⟨W, hW_ne, ?_⟩
  have : Nonempty ↥W := hW_ne.to_subtype
  let H := induceSubtype G W
  let m := #W
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hW_ne.card_pos
  have hSk_pos : (0 : ℝ) < (#S_k : ℝ) := hm_pos.trans_le hW_hi
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
    have h1 : 0 < (2 / K) ^ k * (Fintype.card V : ℝ) := hSk_pos.trans_le hSk_hi
    exact pos_of_mul_pos_right h1 (by positivity)
  have hK2kδ_ge1 : 1 ≤ K ^ (2 * (k : ℝ) * δ) :=
    Real.one_le_rpow (by linarith) (by positivity)
  have hSk_deg_ge : C * (#S_k : ℝ) ^ (1 + p * α) ≤ (induceSubtype G S_k).degreePower p := by
    have h1 : C ≤ (induceSubtype G S_k).degreePower p / (#S_k : ℝ) ^ (1 + p * α) :=
      (le_mul_of_one_le_left hC_pos.le hK2kδ_ge1).trans hphi_lo
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hSk_pos _)).mp h1
  have hitem1_strict : (1 - ε) * C * (m : ℝ) ^ (1 + p * α) < H.degreePower p := by
    have hm_rpow_le : (m : ℝ) ^ (1 + p * α) ≤ (#S_k : ℝ) ^ (1 + p * α) :=
      Real.rpow_le_rpow hm_pos.le hW_hi h1pα_pos.le
    calc (1 - ε) * C * (m : ℝ) ^ (1 + p * α)
        ≤ (1 - ε) * C * (#S_k : ℝ) ^ (1 + p * α) :=
          mul_le_mul_of_nonneg_left hm_rpow_le (mul_nonneg h1ε_pos.le hC_pos.le)
      _ = (1 - ε) * (C * (#S_k : ℝ) ^ (1 + p * α)) := mul_assoc _ _ _
      _ ≤ (1 - ε) * (induceSubtype G S_k).degreePower p :=
          mul_le_mul_of_nonneg_left hSk_deg_ge h1ε_pos.le
      _ < H.degreePower p := hH_gt
  have hH_pos : 0 < H.degreePower p :=
    (mul_pos (mul_pos h1ε_pos hC_pos) (Real.rpow_pos_of_pos hm_pos _)).trans hitem1_strict
  have hitem2 : ((C ^ (1 / δ) * (Fintype.card V : ℝ)) ^ (δ / (1 - 3 * δ))) / 2 ≤ (m : ℝ) := by
    have hSk_ge := card_Sk_ge_rpow_of_claim hK_pos hC_pos hδ_pos hδ_lt hn_pos hSk_pos
      h2_14δ_le_Kδ hSk_lo hSk_hi (hphi_lo.trans hphi_hi)
    have hm_ge_half : (#S_k : ℝ) / 2 ≤ (m : ℝ) := by
      have hdiv : (#S_k : ℝ) / K ≤ (#S_k : ℝ) / 2 :=
        div_le_div_of_nonneg_left hSk_pos.le (by norm_num) hK2
      linarith
    exact (div_le_div_of_nonneg_right hSk_ge (by norm_num)).trans hm_ge_half
  have hitem3 : (H.maxDegree : ℝ) ≤ (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ (1 / p) := by
    have hmem_max := (univ.image H.degree).max'_mem (univ_nonempty.image H.degree)
    rw [← UniformHypergraph.maxDegree_def] at hmem_max
    rcases mem_image.mp hmem_max with ⟨u, -, hu_eq⟩
    rw [← hu_eq]
    have hu_p : (H.degree u : ℝ) ^ p ≤ K / (1 - ε) * (H.degreePower p / (m : ℝ)) := by
      have h1 : (H.degree u : ℝ) ^ p <
          K * (induceSubtype G S_k).degreePower p / (#S_k : ℝ) := by
        simpa only [H, degree_induceSubtype] using hdeg_W u.1 u.2
      have hGk_le : (induceSubtype G S_k).degreePower p ≤ H.degreePower p / (1 - ε) :=
        (le_div_iff₀' h1ε_pos).mpr hH_gt.le
      calc (H.degree u : ℝ) ^ p
          ≤ K * (induceSubtype G S_k).degreePower p / (#S_k : ℝ) := h1.le
        _ ≤ K * (H.degreePower p / (1 - ε)) / (#S_k : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hGk_le hK_pos.le) hSk_pos.le
        _ ≤ K * (H.degreePower p / (1 - ε)) / (m : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hm_pos hW_hi
        _ = K / (1 - ε) * (H.degreePower p / (m : ℝ)) := by ring
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) p) hu_p
      (by positivity : 0 ≤ 1 / p)
    rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hp_pos.ne',
      Real.rpow_one] at hpow
  have hitem4 : ((1 - ε) * C ^ (1 / p) / ((r : ℝ) * K ^ ((p - 1) / p))) * (m : ℝ) ^ (1 + α) <
      (#H.edges : ℝ) := by
    have hub_H : H.degreePower p ≤
        (r : ℝ) * (#H.edges : ℝ) *
          (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ ((p - 1) / p) := by
      have h1 := H.degreePower_le_mul_maxDegree_rpow zero_lt_one hp_lo
      rw [H.degreePower_one] at h1
      have hmax_pm1 : (H.maxDegree : ℝ) ^ (p - 1) ≤
          (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ ((p - 1) / p) := by
        have hpow := Real.rpow_le_rpow (Nat.cast_nonneg _) hitem3 (sub_nonneg.mpr hp_lo)
        rwa [← Real.rpow_mul (by positivity), one_div_mul_eq_div] at hpow
      exact h1.trans (mul_le_mul_of_nonneg_left hmax_pm1 (by positivity))
    let q' : ℝ := (p - 1) / p
    have hfac_pos : 0 < (r : ℝ) * (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ q' := by
      positivity
    have hedges_ge :
        H.degreePower p / ((r : ℝ) * (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ q') ≤
          (#H.edges : ℝ) := by
      have hrew : (r : ℝ) * (#H.edges : ℝ) *
          (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ q' =
          (#H.edges : ℝ) * ((r : ℝ) * (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ q') := by
        ring
      rw [hrew] at hub_H
      exact (div_le_iff₀ hfac_pos).mpr hub_H
    have hsimp_H :
        H.degreePower p / ((r : ℝ) * (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ q') =
          ((1 - ε) ^ q' * (m : ℝ) ^ q' / ((r : ℝ) * K ^ q')) * H.degreePower p ^ (1 / p) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.div_rpow hK_pos.le h1ε_pos.le, Real.div_rpow hH_pos.le hm_pos.le]
      have hHp_split : H.degreePower p = H.degreePower p ^ q' * H.degreePower p ^ (1 / p) := by
        rw [← Real.rpow_add hH_pos]
        have : q' + 1 / p = 1 := by dsimp [q']; field_simp [hp_pos.ne']; ring
        rw [this, Real.rpow_one]
      have hr_ne : (r : ℝ) ≠ 0 := by positivity
      have hKq_ne : K ^ q' ≠ 0 := (Real.rpow_pos_of_pos hK_pos _).ne'
      have h1ε_ne : (1 - ε) ^ q' ≠ 0 := (Real.rpow_pos_of_pos h1ε_pos _).ne'
      have hm_ne : (m : ℝ) ^ q' ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      have hH_ne : H.degreePower p ^ q' ≠ 0 := (Real.rpow_pos_of_pos hH_pos _).ne'
      calc H.degreePower p /
              ((r : ℝ) * (K ^ q' / (1 - ε) ^ q' * (H.degreePower p ^ q' / (m : ℝ) ^ q')))
          = (H.degreePower p ^ q' * H.degreePower p ^ (1 / p)) /
              ((r : ℝ) * (K ^ q' / (1 - ε) ^ q' * (H.degreePower p ^ q' / (m : ℝ) ^ q'))) := by
            congr 1
        _ = ((1 - ε) ^ q' * (m : ℝ) ^ q' / ((r : ℝ) * K ^ q')) * H.degreePower p ^ (1 / p) := by
            field_simp [hr_ne, hKq_ne, h1ε_ne, hm_ne, hH_ne]
    have hHp_rpow_gt : ((1 - ε) * C * (m : ℝ) ^ (1 + p * α)) ^ (1 / p) <
        H.degreePower p ^ (1 / p) :=
      Real.rpow_lt_rpow (by positivity) hitem1_strict (one_div_pos.mpr hp_pos)
    have hlhs_eq :
        ((1 - ε) ^ q' * (m : ℝ) ^ q' / ((r : ℝ) * K ^ q')) *
            ((1 - ε) * C * (m : ℝ) ^ (1 + p * α)) ^ (1 / p) =
          ((1 - ε) * C ^ (1 / p) / ((r : ℝ) * K ^ q')) * (m : ℝ) ^ (1 + α) := by
      rw [Real.mul_rpow (mul_nonneg h1ε_pos.le hC_pos.le) (by positivity),
        Real.mul_rpow h1ε_pos.le hC_pos.le, ← Real.rpow_mul hm_pos.le]
      have h1ε_comb : (1 - ε) ^ q' * (1 - ε) ^ (1 / p) = 1 - ε := by
        rw [← Real.rpow_add h1ε_pos]
        have : q' + 1 / p = 1 := by dsimp [q']; field_simp [hp_pos.ne']; ring
        rw [this, Real.rpow_one]
      have hm_comb : (m : ℝ) ^ q' * (m : ℝ) ^ ((1 + p * α) * (1 / p)) = (m : ℝ) ^ (1 + α) := by
        rw [← Real.rpow_add hm_pos]
        congr 1
        dsimp [q']
        field_simp [hp_pos.ne']
        ring
      have hrK_ne : (r : ℝ) * K ^ q' ≠ 0 := by positivity
      calc ((1 - ε) ^ q' * (m : ℝ) ^ q' / ((r : ℝ) * K ^ q')) *
              ((1 - ε) ^ (1 / p) * C ^ (1 / p) * (m : ℝ) ^ ((1 + p * α) * (1 / p)))
          = (((1 - ε) ^ q' * (1 - ε) ^ (1 / p)) * C ^ (1 / p) / ((r : ℝ) * K ^ q')) *
              ((m : ℝ) ^ q' * (m : ℝ) ^ ((1 + p * α) * (1 / p))) := by
            field_simp [hrK_ne]
        _ = ((1 - ε) * C ^ (1 / p) / ((r : ℝ) * K ^ q')) * (m : ℝ) ^ (1 + α) := by
            rw [h1ε_comb, hm_comb]
    have hcoeff_pos : 0 < (1 - ε) ^ q' * (m : ℝ) ^ q' / ((r : ℝ) * K ^ q') := by positivity
    calc ((1 - ε) * C ^ (1 / p) / ((r : ℝ) * K ^ q')) * (m : ℝ) ^ (1 + α)
        = ((1 - ε) ^ q' * (m : ℝ) ^ q' / ((r : ℝ) * K ^ q')) *
            ((1 - ε) * C * (m : ℝ) ^ (1 + p * α)) ^ (1 / p) := hlhs_eq.symm
      _ < ((1 - ε) ^ q' * (m : ℝ) ^ q' / ((r : ℝ) * K ^ q')) * H.degreePower p ^ (1 / p) :=
          mul_lt_mul_of_pos_left hHp_rpow_gt hcoeff_pos
      _ = H.degreePower p / ((r : ℝ) * (K / (1 - ε) * (H.degreePower p / (m : ℝ))) ^ q') :=
          hsimp_H.symm
      _ ≤ (#H.edges : ℝ) := hedges_ge
  exact ⟨hitem1_strict.le, hitem2, hitem3, hitem4⟩

end MainRegularization

end Papers.arxiv_2411_15579
