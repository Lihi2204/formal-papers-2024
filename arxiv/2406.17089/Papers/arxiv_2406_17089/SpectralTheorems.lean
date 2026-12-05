module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir I. Benediktovich, "Spectral
   conditions of pancyclicity for t-tough graphs", arXiv:2406.17089,
   https://arxiv.org/abs/2406.17089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2406_17089.Defs

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Papers.arxiv_2406_17089.EdgeTheorem

/-!
# Spectral Radius and Signless Laplacian Pancyclicity Conditions (arXiv:2406.17089)

This module proves the spectral lemmas and main spectral theorems from Section 2 of
Vladimir I. Benediktovich, *"Spectral conditions of pancyclicity for `t`-tough graphs"*
(`arXiv:2406.17089`), unconditionally under standard Lean axioms, together with concrete
non-complete joint non-vacuity witnesses.

## Main results

* `Papers.arxiv_2406_17089.lemma_2_2_le`, `Papers.arxiv_2406_17089.lemma_2_2_eq_iff`:
  **Lemma 2.2** (Hong 1988): `ρ(G) ≤ √(2m - n + 1)` for connected `G`, with equality iff
  `G = K_n` or `G ≅ K_{1, n - 1}`.
* `Papers.arxiv_2406_17089.proposition_2_6`: **Proposition 2.6** (Cai–Yu–Xu–Yu 2022): spectral
  radius condition for Hamiltonicity of `t`-tough graphs (`t ∈ {1, 2, 3}`).
* `Papers.arxiv_2406_17089.theorem_2_2`: **Theorem 2.2** (`arXiv:2406.17089`): adjacency spectral
  radius condition for pancyclicity of `t`-tough graphs (`t ∈ {1, 2, 3}`).
* `Papers.arxiv_2406_17089.lemma_2_4_le`, `Papers.arxiv_2406_17089.lemma_2_4_eq_iff`:
  **Lemma 2.4** (Das / Feng–Yu / Yuan–Fan): `q(G) ≤ 2m / (n - 1) + n - 2` for connected `G`
  (`n ≥ 2`), with equality iff `G = K_n` or `G ≅ K_{1, n - 1}`.
* `Papers.arxiv_2406_17089.theorem_2_3`: **Theorem 2.3** (`arXiv:2406.17089`, sharp repaired
  form replacing the typographical `2 n^2` in the numerator with `n^2`, matching
  `2 * (n - 2t).choose 2 + 6 t^2 = n^2 + 10 t^2 - 4 t n + 2 t - n`).
* `Papers.arxiv_2406_17089.theorem_2_3_literal_vacuous`: proof that the literal `2 n^2`
  inequality in Theorem 2.3 strictly exceeds `q(K_n) = 2(n - 1) ≥ q(G)` for every graph of order
  `n ≥ 2` and `t ∈ {1, 2, 3}`.
* `Papers.arxiv_2406_17089.exists_noncomplete_witness_all_main_theorems`: joint non-vacuity
  witness on the non-complete `t`-tough graphs `K_n - e` for all three regimes.
-/

public section

open Finset Function SimpleGraph
open scoped Matrix

namespace Papers.arxiv_2406_17089

/-! ### 0. Canonical Re-exports of Spectral Graph Invariants -/

/-- Adjacency spectral radius `μ(G) = ρ(G)` of a finite simple graph. Reuses
`SimpleGraph.adjSpectralRadius`. -/
noncomputable abbrev adjSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  SimpleGraph.adjSpectralRadius G

/-- Signless Laplacian matrix `Q(G) = D(G) + A(G)` of a finite simple graph. Reuses
`SimpleGraph.signlessLapMatrix`. -/
abbrev signlessLapMatrix {V : Type*} (G : SimpleGraph V) (R : Type*)
    [AddMonoidWithOne R] [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Matrix V V R :=
  SimpleGraph.signlessLapMatrix G R

/-- Signless Laplacian spectral radius `q(G)` of a finite simple graph. Reuses
`SimpleGraph.signlessLapSpectralRadius`. -/
noncomputable abbrev signlessLapSpectralRadius {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  SimpleGraph.signlessLapSpectralRadius G

/-! ### 1. Star Graph Identification and Spectra -/

section StarHelpers

variable {V : Type*} [Fintype V]

/-- If a finite simple graph `G` on `n ≥ 2` vertices has a universal vertex `c` (`degree c = n - 1`)
and every other vertex has degree `1`, then `G ≃g K_{1, n - 1}`. -/
private lemma iso_star_of_unique_universal_else_degree_one {G : SimpleGraph V}
    [DecidableRel G.Adj] (_hn : 2 ≤ Fintype.card V) {c : V}
    (hc : G.degree c = Fintype.card V - 1) (hrest : ∀ w : V, w ≠ c → G.degree w = 1) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  have hcard_compl : Fintype.card ↑({c}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_of_subtype (univ.erase c) (fun x ↦ by simp),
      Finset.card_erase_of_mem (mem_univ c), Finset.card_univ]
  let eRest : ↑({c}ᶜ : Set V) ≃ Fin (Fintype.card V - 1) := Fintype.equivFinOfCardEq hcard_compl
  let toFun : V → Fin 1 ⊕ Fin (Fintype.card V - 1) := fun v ↦
    if hv : v = c then Sum.inl 0 else Sum.inr (eRest ⟨v, hv⟩)
  let invFun : Fin 1 ⊕ Fin (Fintype.card V - 1) → V
    | Sum.inl _ => c
    | Sum.inr j => (eRest.symm j).1
  have hleft : Function.LeftInverse invFun toFun := fun v ↦ by
    dsimp only [toFun, invFun]
    split_ifs with hv
    · exact hv.symm
    · simp
  have hright : Function.RightInverse invFun toFun := fun x ↦ by
    cases x with
    | inl i =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp [toFun, invFun]
    | inr j =>
      have hne : (eRest.symm j).1 ≠ c := (eRest.symm j).2
      simp only [toFun, invFun, hne, ↓reduceDIte]
      exact congrArg Sum.inr (eRest.apply_symm_apply j)
  let eV : V ≃ Fin 1 ⊕ Fin (Fintype.card V - 1) := ⟨toFun, invFun, hleft, hright⟩
  have hc_adj : ∀ w : V, w ≠ c → G.Adj c w := fun w hw ↦
    (G.degree_eq_card_sub_one c).mp hc hw.symm
  refine ⟨⟨eV, ?_⟩⟩
  intro u v
  dsimp only [eV, Equiv.coe_fn_mk, toFun]
  split_ifs with hu hv hv
  · subst hu hv; simp
  · subst hu; simp [hc_adj v hv]
  · subst hv; simp [(hc_adj u hu).symm]
  · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
      false_and, and_false, or_self, false_iff]
    intro huv
    have hcu : G.Adj u c := (hc_adj u hu).symm
    have hsub : ({c, v} : Finset V) ⊆ G.neighborFinset u := by
      intro w hw; rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact hcu
      · exact huv
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hv), G.card_neighborFinset_eq_degree, hrest u hu] at hcard
    omega

/-- The star `K_{1, m}` is connected. -/
private lemma connected_star {m : ℕ} :
    (completeBipartiteGraph (Fin 1) (Fin m)).Connected := by
  refine Connected.mk fun u v ↦ ?_
  have hc : ∀ w : Fin 1 ⊕ Fin m,
      (completeBipartiteGraph (Fin 1) (Fin m)).Reachable (Sum.inl 0) w := fun w ↦ by
    cases w with
    | inl a => rw [Subsingleton.elim a 0]
    | inr b => exact Adj.reachable (by simp)
  exact (hc u).symm.trans (hc v)

/-- Adjacency spectral radius of the star `K_{1, m}` (`1 ≤ m`) equals `√m`. -/
private lemma adjSpectralRadius_star {m : ℕ} (hm : 1 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin m)).adjSpectralRadius = Real.sqrt (m : ℝ) := by
  classical
  let S := completeBipartiteGraph (Fin 1) (Fin m)
  let w : Fin 1 ⊕ Fin m → ℝ
    | Sum.inl _ => Real.sqrt (m : ℝ)
    | Sum.inr _ => 1
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by cases i <;> simp [w]
  have hw_ne : w ≠ 0 := fun h ↦ by
    have := congrFun h (Sum.inr ⟨0, hm⟩); simp [w] at this
  have heig : S.adjMatrix ℝ *ᵥ w = Real.sqrt (m : ℝ) • w := by
    ext i
    rw [adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    cases i with
    | inl a =>
      have hN : S.neighborFinset (Sum.inl a) = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [S]
      rw [hN, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, w, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact (Real.mul_self_sqrt (Nat.cast_nonneg m)).symm
    | inr b =>
      have hN : S.neighborFinset (Sum.inr b) = {Sum.inl 0} := by
        ext x; cases x with
        | inl a => simp [S, Subsingleton.elim a 0]
        | inr c => simp [S]
      rw [hN, Finset.sum_singleton]
      simp [w]
  exact (connected_star.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul hw_nn hw_ne heig).symm

/-- Signless Laplacian spectral radius of the star `K_{1, m}` (`1 ≤ m`) equals `m + 1`. -/
private lemma signlessLapSpectralRadius_star {m : ℕ} (hm : 1 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin m)).signlessLapSpectralRadius = (m : ℝ) + 1 := by
  classical
  let S := completeBipartiteGraph (Fin 1) (Fin m)
  let w : Fin 1 ⊕ Fin m → ℝ
    | Sum.inl _ => (m : ℝ)
    | Sum.inr _ => 1
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by cases i <;> simp [w]
  have hw_ne : w ≠ 0 := fun h ↦ by
    have := congrFun h (Sum.inr ⟨0, hm⟩); simp [w] at this
  have hdeg_inl : ∀ a : Fin 1, S.degree (Sum.inl a) = m := fun a ↦ by
    rw [← S.card_neighborFinset_eq_degree]
    have hN : S.neighborFinset (Sum.inl a) = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x <;> simp [S]
    rw [hN, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_inr : ∀ b : Fin m, S.degree (Sum.inr b) = 1 := fun b ↦ by
    rw [← S.card_neighborFinset_eq_degree]
    have hN : S.neighborFinset (Sum.inr b) = {Sum.inl 0} := by
      ext x; cases x with
      | inl a => simp [S, Subsingleton.elim a 0]
      | inr c => simp [S]
    rw [hN, Finset.card_singleton]
  have heig : S.signlessLapMatrix ℝ *ᵥ w = ((m : ℝ) + 1) • w := by
    ext i
    rw [SimpleGraph.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
    cases i with
    | inl a =>
      have hN : S.neighborFinset (Sum.inl a) = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [S]
      rw [hdeg_inl a, hN, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, w, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      ring
    | inr b =>
      have hN : S.neighborFinset (Sum.inr b) = {Sum.inl 0} := by
        ext x; cases x with
        | inl a => simp [S, Subsingleton.elim a 0]
        | inr c => simp [S]
      rw [hdeg_inr b, hN, Finset.sum_singleton]
      simp only [w, Nat.cast_one, mul_one]
      ring
  exact (connected_star.eq_signlessLapSpectralRadius_of_nonneg_mulVec_eq_smul
    hw_nn hw_ne heig).symm

/-- Number of edges of `K_{1, m}` is `m`. -/
private lemma card_edgeFinset_star (m : ℕ)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin m)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin m)).edgeFinset.card = m := by
  classical
  let S := completeBipartiteGraph (Fin 1) (Fin m)
  have h2m := S.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin 1 ⊕ Fin m, S.degree v = 2 * m := by
    rw [Fintype.sum_sum_type]
    have h1 : ∀ a : Fin 1, S.degree (Sum.inl a) = m := fun a ↦ by
      rw [← S.card_neighborFinset_eq_degree]
      have hN : S.neighborFinset (Sum.inl a) = univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; cases x <;> simp [S]
      rw [hN, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have h2 : ∀ b : Fin m, S.degree (Sum.inr b) = 1 := fun b ↦ by
      rw [← S.card_neighborFinset_eq_degree]
      have hN : S.neighborFinset (Sum.inr b) = {Sum.inl 0} := by
        ext x; cases x with
        | inl a => simp [S, Subsingleton.elim a 0]
        | inr c => simp [S]
      rw [hN, Finset.card_singleton]
    simp [h1, h2]; ring
  dsimp only [S] at h2m hsum
  omega

end StarHelpers

/-! ### 2. Lemma 2.2 (Hong 1988) -/

section Lemma22

variable {V : Type*} [Fintype V]

/-- **Lemma 2.2 (inequality)** (`arXiv:2406.17089`, Hong 1988): for any connected finite simple
graph `G` of order `n` and size `m`, `ρ(G) ≤ √(2m - n + 1)`. -/
theorem lemma_2_2_le {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.adjSpectralRadius ≤
      Real.sqrt (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) := by
  classical
  by_cases hn2 : 2 ≤ Fintype.card V
  · have hdeg1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hw⟩ := exists_ne v
      obtain ⟨p⟩ := hconn v w
      cases p with
      | nil => exact (hw rfl).elim
      | @cons _ b _ hadj _ => exact hadj.degree_pos_left
    have hhsf := SimpleGraph.adjSpectralRadius_le_hongShuFang (r := 1) hdeg1
    push_cast at hhsf
    have hrew : ((1 : ℝ) - 1 + Real.sqrt (((1 : ℝ) + 1) ^ 2 +
        4 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) * (1 : ℝ)))) / 2 =
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) := by
      have harg : ((1 : ℝ) + 1) ^ 2 +
          4 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) * (1 : ℝ)) =
          4 * (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) := by ring
      rw [harg, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    rwa [hrew] at hhsf
  · have hcard1 : Fintype.card V = 1 := by
      have : Nonempty V := hconn.nonempty
      have := Fintype.card_pos (α := V)
      omega
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hbot : G = ⊥ := Subsingleton.elim G ⊥
    subst hbot
    rw [SimpleGraph.adjSpectralRadius_bot]
    exact Real.sqrt_nonneg _

/-- **Lemma 2.2 (equality characterization)** (`arXiv:2406.17089`, Hong 1988): for a connected
finite simple graph `G` of order `n` and size `m`, `ρ(G) = √(2m - n + 1)` if and only if
`G = K_n` or `G ≅ K_{1, n - 1}`. -/
theorem lemma_2_2_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) :
    G.adjSpectralRadius =
        Real.sqrt (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) ↔
      G = ⊤ ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  have : Nonempty V := hconn.nonempty
  set n := Fintype.card V with hn_def
  constructor
  · intro heq
    by_cases hn2 : 2 ≤ n
    · have hdeg1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨w, hw⟩ := exists_ne v
        obtain ⟨p⟩ := hconn v w
        cases p with
        | nil => exact (hw rfl).elim
        | @cons _ b _ hadj _ => exact hadj.degree_pos_left
      have h2m_ge : n ≤ 2 * G.edgeFinset.card := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc n = ∑ _v : V, 1 := by simp [n]
          _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg1 v
      have hrad_nn : 0 ≤ 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 := by
        have : (n : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast h2m_ge
        linarith
      have hrho_sq : G.adjSpectralRadius ^ 2 = 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 := by
        rw [heq, Real.sq_sqrt hrad_nn]
      obtain ⟨x, hx_pos, hx1, heig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
      set ρ := G.adjSpectralRadius
      set S := ∑ i : V, x i
      have hrow : ∀ u : V, ∑ v ∈ G.neighborFinset u, x v = ρ * x u := fun u ↦ by
        simpa [adjMatrix_mulVec_apply] using congrFun heig u
      have hdx : ∑ j : V, (G.degree j : ℝ) * x j = ρ * S := by
        calc ∑ j : V, (G.degree j : ℝ) * x j
            = ∑ j : V, ∑ _k ∈ G.neighborFinset j, x j := Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
          _ = ∑ k : V, ∑ j ∈ G.neighborFinset k, x j := by
                simp_rw [neighborFinset_eq_filter, Finset.sum_filter]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                  simp only [adj_comm]
          _ = ∑ k : V, ρ * x k := Finset.sum_congr rfl fun k _ ↦ hrow k
          _ = ρ * S := (Finset.mul_sum _ _ _).symm
      have hlhs : ∑ i : V, x i * (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) = ρ ^ 2 * S := by
        calc ∑ i : V, x i * (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ))
            = ∑ i : V, ∑ j ∈ G.neighborFinset i, x i * (G.degree j : ℝ) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
          _ = ∑ j : V, ∑ i ∈ G.neighborFinset j, x i * (G.degree j : ℝ) := by
                simp_rw [neighborFinset_eq_filter, Finset.sum_filter]; rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                  simp only [adj_comm]
          _ = ∑ j : V, (G.degree j : ℝ) * (∑ i ∈ G.neighborFinset j, x i) :=
                Finset.sum_congr rfl fun _ _ ↦ by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
          _ = ∑ j : V, (G.degree j : ℝ) * (ρ * x j) :=
                Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
          _ = ρ * ∑ j : V, (G.degree j : ℝ) * x j := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = ρ ^ 2 * S := by rw [hdx]; ring
      have h2eR : (∑ j : V, (G.degree j : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      have hgap_id : ∀ i : V,
          (2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1) -
            (∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) =
            ∑ j ∈ univ \ insert i (G.neighborFinset i), ((G.degree j : ℝ) - 1) := fun i ↦ by
        let closed : Finset V := insert i (G.neighborFinset i)
        let rest : Finset V := univ \ closed
        have hi_not : i ∉ G.neighborFinset i := by simp
        have hcard_closed : closed.card = G.degree i + 1 := by
          rw [Finset.card_insert_of_notMem hi_not, card_neighborFinset_eq_degree]
        have hcard_rest : rest.card + closed.card = n := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
          exact Nat.sub_add_cancel (Finset.card_le_univ closed)
        have hcard_restR : (rest.card : ℝ) = (n : ℝ) - 1 - (G.degree i : ℝ) := by
          have : (rest.card : ℝ) + ((G.degree i : ℝ) + 1) = (n : ℝ) := by
            exact_mod_cast (hcard_closed ▸ hcard_rest)
          linarith
        have hsplit := (Finset.sum_sdiff (s₁ := closed) (s₂ := univ) (Finset.subset_univ _)
          (f := fun j ↦ (G.degree j : ℝ))).symm
        rw [Finset.sum_insert hi_not, h2eR] at hsplit
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard_restR]
        linarith
      have hsum_zero :
          ∑ i : V, x i * (∑ j ∈ univ \ insert i (G.neighborFinset i),
            ((G.degree j : ℝ) - 1)) = 0 := by
        calc ∑ i : V, x i * (∑ j ∈ univ \ insert i (G.neighborFinset i),
              ((G.degree j : ℝ) - 1))
            = ∑ i : V, x i * ((2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1) -
                ∑ j ∈ G.neighborFinset i, (G.degree j : ℝ)) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hgap_id i]
          _ = (2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1) * S - ρ ^ 2 * S := by
              simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlhs]
              ring
          _ = 0 := by rw [hrho_sq]; ring
      have hterm_nn : ∀ i : V,
          0 ≤ x i * (∑ j ∈ univ \ insert i (G.neighborFinset i), ((G.degree j : ℝ) - 1)) :=
        fun i ↦ mul_nonneg (hx_pos i).le (Finset.sum_nonneg fun j _ ↦ by
          have : (1 : ℝ) ≤ (G.degree j : ℝ) := by exact_mod_cast hdeg1 j
          linarith)
      have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp hsum_zero
      -- Every vertex `j` of degree `≥ 2` is adjacent to every `i ≠ j` (i.e. `G.degree j = n - 1`).
      have hdeg2_univ : ∀ j : V, 2 ≤ G.degree j → ∀ i : V, i ≠ j → G.Adj i j := by
        intro j hj2 i hij
        by_contra hnot
        have hj_rest : j ∈ univ \ insert i (G.neighborFinset i) := by
          rw [Finset.mem_sdiff, Finset.mem_insert, mem_neighborFinset, not_or]
          exact ⟨mem_univ _, hij.symm, hnot⟩
        have hrow0 := (mul_eq_zero.mp (hall_zero i (mem_univ i))).resolve_left (hx_pos i).ne'
        have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by
          have : (1 : ℝ) ≤ (G.degree w : ℝ) := by exact_mod_cast hdeg1 w
          linarith).mp hrow0 j hj_rest
        have hj2R : (2 : ℝ) ≤ (G.degree j : ℝ) := by exact_mod_cast hj2
        linarith
      let U : Finset V := univ.filter fun v ↦ 2 ≤ G.degree v
      by_cases hU0 : U.card = 0
      · left
        rw [eq_top_iff_forall_ne_adj]
        have hdeg_eq1 : ∀ v : V, G.degree v = 1 := fun v ↦ by
          have hnotU : v ∉ U := by rw [Finset.card_eq_zero.mp hU0]; simp
          rw [mem_filter] at hnotU
          have : ¬ 2 ≤ G.degree v := fun h ↦ hnotU ⟨mem_univ _, h⟩
          have := hdeg1 v; omega
        have hn_eq2 : n = 2 := by
          obtain ⟨v0⟩ := ‹Nonempty V›
          obtain ⟨w0, hw0⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v0).card by
            rw [card_neighborFinset_eq_degree, hdeg_eq1 v0]; omega)
          have hadj0 : G.Adj v0 w0 := (G.mem_neighborFinset _ _).mp hw0
          have hv0_uniq : ∀ x : V, G.Adj v0 x → x = w0 := fun x hx ↦ by
            have h1 : G.neighborFinset v0 = {w0} := by
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
                ((G.card_neighborFinset_eq_degree v0).trans (hdeg_eq1 v0))
              have hwy : w0 = y := Finset.mem_singleton.mp (hy ▸ hw0)
              exact hwy ▸ hy
            exact Finset.mem_singleton.mp (h1 ▸ (G.mem_neighborFinset _ _).mpr hx)
          have hw0_uniq : ∀ x : V, G.Adj w0 x → x = v0 := fun x hx ↦ by
            have h1 : G.neighborFinset w0 = {v0} := by
              obtain ⟨y, hy⟩ := Finset.card_eq_one.mp
                ((G.card_neighborFinset_eq_degree w0).trans (hdeg_eq1 w0))
              have hvy : v0 = y :=
                Finset.mem_singleton.mp (hy ▸ (G.mem_neighborFinset _ _).mpr hadj0.symm)
              exact hvy ▸ hy
            exact Finset.mem_singleton.mp (h1 ▸ (G.mem_neighborFinset _ _).mpr hx)
          have hwalk_sub : ∀ {a b : V} (p : G.Walk a b),
              (a = v0 ∨ a = w0) → (b = v0 ∨ b = w0) := by
            intro a b p
            induction p with
            | nil => exact id
            | cons hab _ ih =>
              rintro (rfl | rfl)
              · exact ih (.inr (hv0_uniq _ hab))
              · exact ih (.inl (hw0_uniq _ hab))
          have hall : (univ : Finset V) ⊆ {v0, w0} := fun z _ ↦ by
            obtain ⟨p⟩ := hconn v0 z
            rcases hwalk_sub p (.inl rfl) with rfl | rfl <;> simp
          have hle2 : n ≤ 2 := by
            have hcard := Finset.card_le_card hall
            rw [Finset.card_univ, Finset.card_pair hadj0.ne] at hcard
            exact hcard
          omega
        intro a b hab
        exact (G.degree_eq_card_sub_one a).mp (by rw [hdeg_eq1 a, ← hn_def, hn_eq2]) hab
      · by_cases hU1 : U.card = 1
        · right
          obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hU1
          have hcU : c ∈ U := hc_eq ▸ Finset.mem_singleton_self c
          have hc_deg : G.degree c = n - 1 := (G.degree_eq_card_sub_one c).mpr fun w hw ↦
            (hdeg2_univ c (mem_filter.mp hcU).2 w hw.symm).symm
          have hrest : ∀ w : V, w ≠ c → G.degree w = 1 := fun w hw ↦ by
            have hnotU : w ∉ U := by rw [hc_eq, Finset.mem_singleton]; exact hw
            rw [mem_filter] at hnotU
            have : ¬ 2 ≤ G.degree w := fun h ↦ hnotU ⟨mem_univ _, h⟩
            have := hdeg1 w; omega
          exact iso_star_of_unique_universal_else_degree_one hn2 hc_deg hrest
        · left
          have hU2 : 2 ≤ U.card := by omega
          rw [eq_top_iff_forall_ne_adj]
          intro a b hab
          by_cases haU : a ∈ U
          · exact (hdeg2_univ a (mem_filter.mp haU).2 b hab.symm).symm
          · have hU_sub : U ⊆ G.neighborFinset a := fun u hu ↦ by
              rw [mem_neighborFinset]
              have hau : a ≠ u := fun h ↦ haU (h ▸ hu)
              exact hdeg2_univ u (mem_filter.mp hu).2 a hau
            have ha_deg : 2 ≤ G.degree a := by
              rw [← G.card_neighborFinset_eq_degree]
              exact hU2.trans (Finset.card_le_card hU_sub)
            exact (hdeg2_univ a ha_deg b hab.symm).symm
    · left
      have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact Subsingleton.elim G ⊤
  · rintro (rfl | hstar)
    · rw [SimpleGraph.adjSpectralRadius_top]
      have hdeg : ∀ v : V, (⊤ : SimpleGraph V).degree v = n - 1 := fun v ↦
        ((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr fun _ h ↦ (top_adj _ _).mpr h
      have h2m : 2 * (⊤ : SimpleGraph V).edgeFinset.card = n * (n - 1) := by
        rw [← (⊤ : SimpleGraph V).sum_degrees_eq_twice_card_edges]
        simp [hdeg, n]
      have hn1 : 1 ≤ n := Fintype.card_pos
      have h2mR : 2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have h : (2 * (⊤ : SimpleGraph V).edgeFinset.card : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          exact_mod_cast h2m
        rw [Nat.cast_mul, Nat.cast_sub hn1, Nat.cast_one] at h
        simpa [Nat.cast_mul] using h
      rw [h2mR, show (n : ℝ) * ((n : ℝ) - 1) - (n : ℝ) + 1 = ((n : ℝ) - 1) ^ 2 by ring,
        Real.sqrt_sq (by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          linarith)]
    · obtain ⟨e⟩ := hstar
      by_cases hn2 : 2 ≤ n
      · rw [e.adjSpectralRadius_eq, adjSpectralRadius_star (by omega)]
        have hm_eq : G.edgeFinset.card = n - 1 := by
          have he_card : G.edgeFinset.card =
              (completeBipartiteGraph (Fin 1) (Fin (n - 1))).edgeFinset.card := by
            have := Fintype.card_congr e.mapEdgeSet
            simpa only [SimpleGraph.card_edgeSet] using this
          rw [he_card, card_edgeFinset_star]
        rw [hm_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        congr 1; ring
      · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
        have hbot : G = ⊥ := Subsingleton.elim G ⊥
        subst hbot
        have hn1 : n = 1 := le_antisymm (by omega) Fintype.card_pos
        rw [SimpleGraph.adjSpectralRadius_bot]
        simp [hn1]

/-- Strict form of Lemma 2.2: if `G` is connected, not complete, and not isomorphic to a star
`K_{1, n - 1}`, then `ρ(G) < √(2m - n + 1)`. -/
theorem lemma_2_2_lt_of_ne {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected)
    (hne_top : G ≠ ⊤)
    (hne_star : IsEmpty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1)))) :
    G.adjSpectralRadius <
      Real.sqrt (2 * (G.edgeFinset.card : ℝ) - (Fintype.card V : ℝ) + 1) :=
  lt_of_le_of_ne (lemma_2_2_le hconn) fun heq ↦ by
    rcases (lemma_2_2_eq_iff hconn).mp heq with rfl | hstar
    · exact hne_top rfl
    · obtain ⟨e⟩ := hstar; exact hne_star.false e

end Lemma22

/-! ### 3. Proposition 2.6 and Theorem 2.2 -/

section Prop26AndThm22

variable {V : Type*} [Fintype V]

/-- Algebraic identity for the threshold `2 * ((n - 2t).choose 2 + 3 t^2)` in `ℝ`. -/
private lemma two_mul_edgeThreshold_eq_real {n t : ℕ} (h2t : 2 * t + 1 ≤ n) :
    (2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) : ℝ) =
      (n : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) - (n : ℝ) + 10 * (t : ℝ) ^ 2 + 2 * (t : ℝ) := by
  have hch : 2 * (n - 2 * t).choose 2 = (n - 2 * t) * (n - 2 * t - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self (n - 2 * t)).two_dvd]
  have h2tR : ((n - 2 * t : ℕ) : ℝ) = (n : ℝ) - 2 * (t : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have h2t1R : ((n - 2 * t - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (t : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), h2tR, Nat.cast_one]
  have hcast : (2 * (n - 2 * t).choose 2 : ℝ) =
      ((n - 2 * t : ℕ) : ℝ) * ((n - 2 * t - 1 : ℕ) : ℝ) := by exact_mod_cast hch
  rw [h2tR, h2t1R] at hcast
  linarith

/-- **Proposition 2.6** (`arXiv:2406.17089`, Cai–Yu–Xu–Yu 2022): a `t`-tough finite simple graph
of order `n` (`t = 1, n ≥ 8`; `t = 2, n ≥ 16`; or `t = 3, n > 27`) with
`ρ(G) ≥ √(n^2 - 4tn - 2n + 10t^2 + 2t - 1)` is Hamiltonian. -/
theorem proposition_2_6 [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : G.IsTough (t : ℝ))
    (hreg : (t = 1 ∧ 8 ≤ Fintype.card V) ∨ (t = 2 ∧ 16 ≤ Fintype.card V) ∨
      (t = 3 ∧ 27 < Fintype.card V))
    (hrho : Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (t : ℝ) * (Fintype.card V : ℝ) -
        2 * (Fintype.card V : ℝ) + 10 * (t : ℝ) ^ 2 + 2 * (t : ℝ) - 1) ≤
      G.adjSpectralRadius) :
    G.IsHamiltonian := by
  set n := Fintype.card V
  have hn3 : 3 ≤ n := by rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
    rcases hreg with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  by_cases htop : G = ⊤
  · exact htop ▸ SimpleGraph.isHamiltonian_top hn3
  · have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    have hconn : G.Connected := ht.connected (by linarith)
    have hne_star : IsEmpty (G ≃g completeBipartiteGraph (Fin 1) (Fin (n - 1))) := ⟨fun e ↦
      not_isTough_one_star hn3 ((e.isTough_iff (t := 1)).mp (ht.anti ht1))⟩
    have hlt := lt_of_le_of_lt hrho (lemma_2_2_lt_of_ne hconn htop hne_star)
    have hsq_lt : (n : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) - 2 * (n : ℝ) +
        10 * (t : ℝ) ^ 2 + 2 * (t : ℝ) - 1 < 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 := by
      by_contra! hle
      exact not_le_of_gt hlt (Real.sqrt_le_sqrt hle)
    have hm_ge : (n - 2 * t).choose 2 + 3 * t ^ 2 ≤ G.edgeFinset.card := by
      have h2t_le : 2 * t + 1 ≤ n := by rcases hreg with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
      have hthreshR := two_mul_edgeThreshold_eq_real h2t_le
      have hlt_nat : 2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) - 2 < 2 * G.edgeFinset.card := by
        have h2 : (2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) : ℝ) - 2 <
            2 * (G.edgeFinset.card : ℝ) := by linarith
        have h3 : ((2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) - 2 : ℕ) : ℝ) <
            ((2 * G.edgeFinset.card : ℕ) : ℝ) := by
          have hge2 : 2 ≤ 2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) := by
            rcases hreg with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
          rw [Nat.cast_sub hge2]
          push_cast
          exact h2
        exact_mod_cast h3
      omega
    have hreg' : (t = 1 ∧ 7 ≤ n) ∨ (t = 2 ∧ 16 ≤ n) ∨ (t = 3 ∧ 28 ≤ n) := by
      rcases hreg with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact .inl ⟨rfl, by omega⟩
      · exact .inr (.inl ⟨rfl, h⟩)
      · exact .inr (.inr ⟨rfl, by omega⟩)
    exact (isPancyclic_of_isTough_of_card_edgeFinset ht hreg' hm_ge).isHamiltonian

/-- Strengthened pancyclicity conclusion of **Theorem 2.2** (`arXiv:2406.17089`). -/
theorem isPancyclic_of_isTough_of_adjSpectralRadius {G : SimpleGraph V} [DecidableRel G.Adj]
    {t : ℕ} (ht : G.IsTough (t : ℝ))
    (hreg : (t = 1 ∧ 7 ≤ Fintype.card V) ∨ (t = 2 ∧ 16 ≤ Fintype.card V) ∨
      (t = 3 ∧ 28 ≤ Fintype.card V))
    (hrho : Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (t : ℝ) * (Fintype.card V : ℝ) -
        2 * (Fintype.card V : ℝ) + 10 * (t : ℝ) ^ 2 + 2 * (t : ℝ) + 1) ≤
      G.adjSpectralRadius) :
    IsPancyclic G := by
  set n := Fintype.card V
  have hn7 : 7 ≤ n := by rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
    rcases hreg with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconn : G.Connected := ht.connected (by linarith)
  have hle := hrho.trans (lemma_2_2_le hconn)
  have hrad_nn : 0 ≤ (n : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) - 2 * (n : ℝ) +
      10 * (t : ℝ) ^ 2 + 2 * (t : ℝ) + 1 := by
    rcases hreg with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
    · have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    · have : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
    · have : (28 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      push_cast; nlinarith
  have hsq : (n : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) - 2 * (n : ℝ) +
      10 * (t : ℝ) ^ 2 + 2 * (t : ℝ) + 1 ≤ 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 := by
    have h2m_nn : 0 ≤ 2 * (G.edgeFinset.card : ℝ) - (n : ℝ) + 1 := by
      have hdeg1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ by
        have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨w, hw⟩ := exists_ne v
        obtain ⟨p⟩ := hconn v w
        cases p with
        | nil => exact (hw rfl).elim
        | @cons _ b _ hadj _ => exact hadj.degree_pos_left
      have h2m_ge : n ≤ 2 * G.edgeFinset.card := by
        rw [← G.sum_degrees_eq_twice_card_edges]
        calc n = ∑ _v : V, 1 := by simp [n]
          _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg1 v
      have : (n : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by exact_mod_cast h2m_ge
      linarith
    have hsq' := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rwa [Real.mul_self_sqrt hrad_nn, Real.mul_self_sqrt h2m_nn] at hsq'
  have hm_ge : (n - 2 * t).choose 2 + 3 * t ^ 2 ≤ G.edgeFinset.card := by
    have h2t_le : 2 * t + 1 ≤ n := by rcases hreg with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
    have hthreshR := two_mul_edgeThreshold_eq_real h2t_le
    have hle_nat : (2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      linarith
    have hle_nat' : 2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) ≤ 2 * G.edgeFinset.card := by
      exact_mod_cast hle_nat
    omega
  exact isPancyclic_of_isTough_of_card_edgeFinset ht hreg hm_ge

/-- **Theorem 2.2** (`arXiv:2406.17089`): a `t`-tough finite simple graph of order `n`
(`(t = 1, n ≥ 7)`, `(t = 2, n ≥ 16)`, or `(t = 3, n ≥ 28)`) with
`ρ(G) ≥ √(n^2 - 4tn - 2n + 10t^2 + 2t + 1)` is pancyclic or bipartite (connectedness follows
automatically from `t ≥ 1`). -/
theorem theorem_2_2 {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : G.IsTough (t : ℝ))
    (hreg : (t = 1 ∧ 7 ≤ Fintype.card V) ∨ (t = 2 ∧ 16 ≤ Fintype.card V) ∨
      (t = 3 ∧ 28 ≤ Fintype.card V))
    (hrho : Real.sqrt ((Fintype.card V : ℝ) ^ 2 - 4 * (t : ℝ) * (Fintype.card V : ℝ) -
        2 * (Fintype.card V : ℝ) + 10 * (t : ℝ) ^ 2 + 2 * (t : ℝ) + 1) ≤
      G.adjSpectralRadius) :
    IsPancyclic G ∨ G.IsBipartite :=
  .inl (isPancyclic_of_isTough_of_adjSpectralRadius ht hreg hrho)

end Prop26AndThm22

/-! ### 4. Lemma 2.4 (Das / Feng–Yu / Yuan–Fan) and Theorem 2.3 -/

section Lemma24AndThm23

variable {V : Type*} [Fintype V]

/-- **Lemma 2.4 (inequality)** (`arXiv:2406.17089`, Das / Feng–Yu / Yuan–Fan): for any finite
simple graph `G` of order `n ≥ 2` and size `m`, `q(G) ≤ 2m / (n - 1) + n - 2`. -/
theorem lemma_2_4_le {G : SimpleGraph V} [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    G.signlessLapSpectralRadius ≤
      2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 :=
  SimpleGraph.signlessLapSpectralRadius_le_two_mul_card_edgeFinset_div_card_sub_one_add G hn

/-- Step 1 of Lemma 2.4 equality: if `G` is connected (`n ≥ 2`) and `q(G) = G.dasBound`, then
every vertex `v` achieves `d(v) + (∑ u ∈ N(v), d(u)) / d(v) = G.dasBound`. -/
private lemma degree_add_avg_eq_dasBound_of_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V)
    (heq : G.signlessLapSpectralRadius =
      2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2) :
    ∀ v : V, (G.degree v : ℝ) +
      (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) / (G.degree v : ℝ) = G.dasBound := by
  classical
  have : Nonempty V := hconn.nonempty
  have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ by
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    cases p with
    | nil => exact (hw rfl).elim
    | @cons _ b _ hadj _ => exact hadj.degree_pos_left
  obtain ⟨x, hx_pos, _, heig⟩ := hconn.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  let y : V → ℝ := fun v ↦ x v / (G.degree v : ℝ)
  obtain ⟨v0, _, hv0_max⟩ := Finset.univ.exists_max_image y Finset.univ_nonempty
  have hmax_spread : ∀ v : V, y v = y v0 → ∀ u : V, G.Adj v u → y u = y v0 := by
    intro v hvy u hvu
    have hdv_pos : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hdeg_pos v
    have hrow : G.signlessLapSpectralRadius * x v =
        (G.degree v : ℝ) * x v + ∑ w ∈ G.neighborFinset v, x w := by
      have := congrFun heig v
      rw [SimpleGraph.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at this
      exact this.symm
    have hxv : x v = (G.degree v : ℝ) * y v0 := by
      dsimp only [y] at hvy ⊢; rw [← hvy, mul_div_cancel₀ _ hdv_pos.ne']
    have hxw : ∀ w : V, x w = (G.degree w : ℝ) * y w := fun w ↦ by
      have hdw_pos : (0 : ℝ) < (G.degree w : ℝ) := by exact_mod_cast hdeg_pos w
      dsimp only [y]; rw [mul_div_cancel₀ _ hdw_pos.ne']
    have hy0_pos : 0 < y v0 := div_pos (hx_pos v0) (by exact_mod_cast hdeg_pos v0)
    have hdas_eq : G.signlessLapSpectralRadius = G.dasBound := by
      rw [SimpleGraph.dasBound_def]; exact heq
    have havg_le : (G.degree v : ℝ) +
        (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) / (G.degree v : ℝ) ≤
          G.signlessLapSpectralRadius := by
      rw [hdas_eq]
      exact G.degree_add_avg_le_dasBound hn (hdeg_pos v)
    have hsum_diff : ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) * (y v0 - y w) = 0 := by
      have hnn : 0 ≤ ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) * (y v0 - y w) :=
        Finset.sum_nonneg fun w _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (sub_nonneg.mpr (hv0_max w (mem_univ w)))
      have hle0 : ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) * (y v0 - y w) ≤ 0 := by
        have h1 : ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) * (y v0 - y w) =
            (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) * y v0 -
              ∑ w ∈ G.neighborFinset v, x w := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun w _ ↦ (hxw w).symm
        have h2 : ((G.degree v : ℝ) +
            (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) / (G.degree v : ℝ)) *
              ((G.degree v : ℝ) * y v0) ≤
            G.signlessLapSpectralRadius * ((G.degree v : ℝ) * y v0) :=
          mul_le_mul_of_nonneg_right havg_le (mul_pos hdv_pos hy0_pos).le
        have h3 : ((G.degree v : ℝ) +
            (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) / (G.degree v : ℝ)) *
              ((G.degree v : ℝ) * y v0) =
            (G.degree v : ℝ) * ((G.degree v : ℝ) * y v0) +
              (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) * y v0 := by
          field_simp [hdv_pos.ne']
        rw [h1]; rw [hxv] at hrow; linarith
      exact le_antisymm hle0 hnn
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hv0_max w (mem_univ w)))).mp hsum_diff
        u ((G.mem_neighborFinset _ _).mpr hvu)
    have hdu_ne : (G.degree u : ℝ) ≠ 0 := by
      have : (0 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast hdeg_pos u
      exact this.ne'
    linarith [(mul_eq_zero.mp hterm0).resolve_left hdu_ne]
  have hy_const : ∀ v : V, y v = y v0 := fun v ↦ by
    obtain ⟨p⟩ := hconn v0 v
    have hwalk : ∀ {a b : V} (q : G.Walk a b), y a = y v0 → y b = y v0 := by
      intro a b q
      induction q with
      | nil => exact id
      | cons hadj _ ih => exact fun ha ↦ ih (hmax_spread _ ha _ hadj)
    exact hwalk p rfl
  intro v
  have hdv_pos : (0 : ℝ) < (G.degree v : ℝ) := by exact_mod_cast hdeg_pos v
  have hy0_pos : 0 < y v0 := div_pos (hx_pos v0) (by exact_mod_cast hdeg_pos v0)
  have hrow : G.signlessLapSpectralRadius * x v =
      (G.degree v : ℝ) * x v + ∑ w ∈ G.neighborFinset v, x w := by
    have := congrFun heig v
    rw [SimpleGraph.signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at this
    exact this.symm
  have hxv : x v = (G.degree v : ℝ) * y v0 := by
    have := hy_const v; dsimp only [y] at this ⊢; rw [← this, mul_div_cancel₀ _ hdv_pos.ne']
  have hxw : ∀ w : V, x w = (G.degree w : ℝ) * y v0 := fun w ↦ by
    have hdw_pos : (0 : ℝ) < (G.degree w : ℝ) := by exact_mod_cast hdeg_pos w
    have := hy_const w; dsimp only [y] at this ⊢; rw [← this, mul_div_cancel₀ _ hdw_pos.ne']
  rw [hxv] at hrow
  have hsumx : ∑ w ∈ G.neighborFinset v, x w =
      (∑ w ∈ G.neighborFinset v, (G.degree w : ℝ)) * y v0 := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun w _ ↦ hxw w
  rw [hsumx] at hrow
  have hq : G.signlessLapSpectralRadius * (G.degree v : ℝ) =
      (G.degree v : ℝ) * (G.degree v : ℝ) + ∑ w ∈ G.neighborFinset v, (G.degree w : ℝ) :=
    mul_right_cancel₀ hy0_pos.ne' (by linarith)
  rw [SimpleGraph.dasBound_def, ← heq]
  field_simp [hdv_pos.ne']
  linarith

/-- **Lemma 2.4 (equality characterization)** (`arXiv:2406.17089`): for a connected finite simple
graph `G` of order `n ≥ 2` and size `m`, `q(G) = 2m / (n - 1) + n - 2` if and only if
`G = K_n` or `G ≅ K_{1, n - 1}`. -/
theorem lemma_2_4_eq_iff {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.signlessLapSpectralRadius =
        2 * (G.edgeFinset.card : ℝ) / ((Fintype.card V : ℝ) - 1) + (Fintype.card V : ℝ) - 2 ↔
      G = ⊤ ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 1) (Fin (Fintype.card V - 1))) := by
  classical
  set n := Fintype.card V
  have : Nonempty V := hconn.nonempty
  constructor
  · intro heq
    have hdeg_pos : ∀ v : V, 0 < G.degree v := fun v ↦ by
      have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨w, hw⟩ := exists_ne v
      obtain ⟨p⟩ := hconn v w
      cases p with
      | nil => exact (hw rfl).elim
      | @cons _ b _ hadj _ => exact hadj.degree_pos_left
    have hall_avg_eq := degree_add_avg_eq_dasBound_of_eq hconn hn heq
    -- Step 2: Evaluate equality at a minimum-degree vertex `v`.
    obtain ⟨v, hv_min⟩ := G.exists_minimal_degree_vertex
    let d := G.degree v
    have hd_pos : 1 ≤ d := hdeg_pos v
    have hd_le : d ≤ n - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
    by_cases hd_top : d = n - 1
    · left
      rw [eq_top_iff_forall_ne_adj]
      intro a b hab
      have hda : G.degree a = n - 1 := le_antisymm
        (Nat.le_sub_one_of_lt (G.degree_lt_card_verts a))
        (by have := G.minDegree_le_degree a; omega)
      exact (G.degree_eq_card_sub_one a).mp hda hab
    · -- `1 ≤ d ≤ n - 2`: use Das's algebraic identity at `v` to force `d = 1` and `G ≅ K_{1, n-1}`.
      let N : Finset V := G.neighborFinset v
      let W : Finset V := (univ.erase v) \ N
      let A : ℕ := ∑ u ∈ N, G.degree u
      let B : ℕ := ∑ w ∈ W, G.degree w
      let e : ℕ := G.edgeFinset.card
      let e2 : ℕ := ∑ u ∈ N, (G.neighborFinset u ∩ W).card
      have hN_card : N.card = d := G.card_neighborFinset_eq_degree v
      have hv_not_N : v ∉ N := by simp [N]
      have hN_sub : N ⊆ univ.erase v := fun u hu ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hv_not_N (h ▸ hu), mem_univ u⟩
      have hNW_disj : Disjoint N W := Finset.disjoint_sdiff
      have hNW_union : N ∪ W = univ.erase v := Finset.union_sdiff_of_subset hN_sub
      have hW_card : W.card = n - 1 - d := by
        have hc : N.card + W.card = (univ.erase v).card := by
          rw [← Finset.card_union_of_disjoint hNW_disj, hNW_union]
        rw [hN_card, Finset.card_erase_of_mem (mem_univ v), Finset.card_univ] at hc; omega
      have h2e_nat : 2 * e = d + A + B := by
        have hhs : ∑ x : V, G.degree x = 2 * e := G.sum_degrees_eq_twice_card_edges
        have hsplit : ∑ x : V, G.degree x = d + ∑ x ∈ univ.erase v, G.degree x := by
          rw [← Finset.add_sum_erase univ (fun x ↦ G.degree x) (mem_univ v)]
        rw [← hNW_union, Finset.sum_union hNW_disj] at hsplit; omega
      have hA_nat : A ≤ d * d + e2 := by
        have hdeg_le : ∀ u ∈ N, G.degree u ≤ d + (G.neighborFinset u ∩ W).card := fun u hu ↦ by
          have hpart : G.neighborFinset u ⊆ (insert v N).erase u ∪ (G.neighborFinset u ∩ W) := by
            intro w hw
            have hwu : w ≠ u := fun h ↦ by simp [h] at hw
            by_cases hwN : w ∈ insert v N
            · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hwu, hwN⟩)
            · have hwv : w ≠ v := fun h ↦ hwN (h ▸ Finset.mem_insert_self v N)
              have hwnN : w ∉ N := fun h ↦ hwN (Finset.mem_insert_of_mem h)
              exact Finset.mem_union_right _ (Finset.mem_inter.mpr
                ⟨hw, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hwv, mem_univ w⟩, hwnN⟩⟩)
          have hcard_er : ((insert v N).erase u).card = d := by
            rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem hu),
              Finset.card_insert_of_notMem hv_not_N, hN_card]; omega
          calc G.degree u = (G.neighborFinset u).card := (G.card_neighborFinset_eq_degree u).symm
            _ ≤ ((insert v N).erase u ∪ (G.neighborFinset u ∩ W)).card := Finset.card_le_card hpart
            _ ≤ ((insert v N).erase u).card + (G.neighborFinset u ∩ W).card :=
                Finset.card_union_le _ _
            _ = d + (G.neighborFinset u ∩ W).card := by rw [hcard_er]
        calc A = ∑ u ∈ N, G.degree u := rfl
          _ ≤ ∑ u ∈ N, (d + (G.neighborFinset u ∩ W).card) := Finset.sum_le_sum hdeg_le
          _ = d * d + e2 := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hN_card]
      have he2_le_B : e2 ≤ B := by
        have hcount : ∀ u : V, (G.neighborFinset u ∩ W).card =
            ∑ w ∈ W, if G.Adj u w then 1 else 0 := fun u ↦ by
          rw [← Finset.card_filter]; congr 1; ext w
          simp [Finset.mem_inter, mem_neighborFinset, and_comm]
        have hswap : e2 = ∑ w ∈ W, (G.neighborFinset w ∩ N).card := by
          calc e2 = ∑ u ∈ N, ∑ w ∈ W, if G.Adj u w then 1 else 0 :=
                Finset.sum_congr rfl fun u _ ↦ hcount u
            _ = ∑ w ∈ W, ∑ u ∈ N, if G.Adj u w then 1 else 0 := Finset.sum_comm
            _ = ∑ w ∈ W, ∑ u ∈ N, if G.Adj w u then 1 else 0 :=
                Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun u _ ↦ by
                  rw [if_congr (G.adj_comm u w) rfl rfl]
            _ = ∑ w ∈ W, (G.neighborFinset w ∩ N).card :=
                Finset.sum_congr rfl fun w _ ↦ by
                  rw [← Finset.card_filter]; congr 1; ext u
                  simp [Finset.mem_inter, mem_neighborFinset, and_comm]
        rw [hswap]
        exact Finset.sum_le_sum fun w _ ↦
          (Finset.card_le_card Finset.inter_subset_left).trans_eq
            (G.card_neighborFinset_eq_degree w)
      have he2_le_dk : e2 ≤ d * (n - 1 - d) := by
        calc e2 = ∑ u ∈ N, (G.neighborFinset u ∩ W).card := rfl
          _ ≤ ∑ _u ∈ N, W.card :=
              Finset.sum_le_sum fun u _ ↦ Finset.card_le_card Finset.inter_subset_right
          _ = d * (n - 1 - d) := by rw [Finset.sum_const, smul_eq_mul, hN_card, hW_card]
      have havg_v := hall_avg_eq v
      rw [SimpleGraph.dasBound_def] at havg_v
      have hnum0 : (d : ℝ) * (B : ℝ) - ((n : ℝ) - 1 - (d : ℝ)) * (A : ℝ) +
          (d : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 1 - (d : ℝ)) = 0 := by
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hn1_posR : (0 : ℝ) < (n : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        have hA_sum : (∑ u ∈ G.neighborFinset v, (G.degree u : ℝ)) = (A : ℝ) := by simp [A, N]
        rw [hA_sum] at havg_v
        have h2eR : 2 * (e : ℝ) = (d : ℝ) + (A : ℝ) + (B : ℝ) := by exact_mod_cast h2e_nat
        have hcl : ((d : ℝ) + (A : ℝ) / (d : ℝ)) * ((d : ℝ) * ((n : ℝ) - 1)) =
            (2 * (e : ℝ) / ((n : ℝ) - 1) + (n : ℝ) - 2) * ((d : ℝ) * ((n : ℝ) - 1)) :=
          congrArg (· * ((d : ℝ) * ((n : ℝ) - 1))) havg_v
        have hl : ((d : ℝ) + (A : ℝ) / (d : ℝ)) * ((d : ℝ) * ((n : ℝ) - 1)) =
            ((n : ℝ) - 1) * ((d : ℝ) * (d : ℝ) + (A : ℝ)) := by field_simp [hd_posR.ne']
        have hr : (2 * (e : ℝ) / ((n : ℝ) - 1) + (n : ℝ) - 2) * ((d : ℝ) * ((n : ℝ) - 1)) =
            (d : ℝ) * (2 * (e : ℝ)) + (d : ℝ) * ((n : ℝ) - 2) * ((n : ℝ) - 1) := by
          field_simp [hn1_posR.ne']; ring
        rw [hl, hr, h2eR] at hcl
        linarith
      have hB_pos : 1 ≤ B := by
        have hW_ne : W.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨w0, hw0⟩ := hW_ne
        exact (hdeg_pos w0).trans_le
          (Finset.single_le_sum (f := fun w ↦ G.degree w) (fun _ _ ↦ Nat.zero_le _) hw0)
      have hd1_and_e2 : d = 1 ∧ e2 = n - 2 ∧ B = n - 2 := by
        have hA_R : (A : ℝ) ≤ (d : ℝ) * (d : ℝ) + (e2 : ℝ) := by exact_mod_cast hA_nat
        have he2B_R : (e2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast he2_le_B
        have he2dk_R : (e2 : ℝ) ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) := by
          have hcast : (e2 : ℝ) ≤ ((d * (n - 1 - d) : ℕ) : ℝ) := Nat.cast_le.mpr he2_le_dk
          rw [Nat.cast_mul, Nat.cast_sub (by omega : d ≤ n - 1),
            Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
          exact hcast
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
        have hk_posR : (0 : ℝ) < (n : ℝ) - 1 - (d : ℝ) := by
          have : (d : ℝ) ≤ (n : ℝ) - 2 := by
            have : d ≤ n - 2 := by omega
            have hcast : (d : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr this
            rwa [Nat.cast_sub hn, Nat.cast_ofNat] at hcast
          linarith
        have hstep :
            (2 * (d : ℝ) - ((n : ℝ) - 1)) * (e2 : ℝ) +
              (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((n : ℝ) - 2 - (d : ℝ)) ≤ 0 := by
          have h1 : (d : ℝ) * (e2 : ℝ) ≤ (d : ℝ) * (B : ℝ) :=
            mul_le_mul_of_nonneg_left he2B_R hd_posR.le
          have h2 : ((n : ℝ) - 1 - (d : ℝ)) * (A : ℝ) ≤
              ((n : ℝ) - 1 - (d : ℝ)) * ((d : ℝ) * (d : ℝ) + (e2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hA_R hk_posR.le
          linarith
        have hB_eq_e2 : e2 = B := by
          have h2 : ((n : ℝ) - 1 - (d : ℝ)) * (A : ℝ) ≤
              ((n : ℝ) - 1 - (d : ℝ)) * ((d : ℝ) * (d : ℝ) + (e2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hA_R hk_posR.le
          have hmid_nn : 0 ≤ (2 * (d : ℝ) - ((n : ℝ) - 1)) * (e2 : ℝ) +
              (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((n : ℝ) - 2 - (d : ℝ)) := by
            by_cases hmid : (n : ℝ) - 1 ≤ 2 * (d : ℝ)
            · have h1 : 0 ≤ (2 * (d : ℝ) - ((n : ℝ) - 1)) * (e2 : ℝ) := by nlinarith
              have h2' : 0 ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((n : ℝ) - 2 - (d : ℝ)) := by
                have hd_le2 : (d : ℝ) ≤ (n : ℝ) - 2 := by
                  have hcast : (d : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
                  rwa [Nat.cast_sub hn, Nat.cast_ofNat] at hcast
                exact mul_nonneg (mul_nonneg hd_posR.le hk_posR.le) (by linarith)
              linarith
            · have hlt : 2 * (d : ℝ) < (n : ℝ) - 1 := not_le.mp hmid
              have hmul := mul_le_mul_of_nonneg_left he2dk_R
                (by linarith : 0 ≤ ((n : ℝ) - 1) - 2 * (d : ℝ))
              have hprod : 0 ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((d : ℝ) - 1) :=
                mul_nonneg (mul_nonneg hd_posR.le hk_posR.le) (by
                  have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
                  linarith)
              linarith
          have heq_dB : (d : ℝ) * (e2 : ℝ) = (d : ℝ) * (B : ℝ) := by
            have h1 : (d : ℝ) * (e2 : ℝ) ≤ (d : ℝ) * (B : ℝ) :=
              mul_le_mul_of_nonneg_left he2B_R hd_posR.le
            linarith
          have : (e2 : ℝ) = (B : ℝ) := mul_left_cancel₀ hd_posR.ne' heq_dB
          exact_mod_cast this
        by_cases hmid : n - 1 ≤ 2 * d
        · have h1 : (0 : ℝ) ≤ (2 * (d : ℝ) - ((n : ℝ) - 1)) * (e2 : ℝ) := by
            have : (n : ℝ) - 1 ≤ 2 * (d : ℝ) := by
              have hcast : ((n - 1 : ℕ) : ℝ) ≤ ((2 * d : ℕ) : ℝ) := Nat.cast_le.mpr hmid
              rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Nat.cast_mul,
                Nat.cast_ofNat] at hcast
              exact hcast
            nlinarith
          have hd_le2 : (d : ℝ) ≤ (n : ℝ) - 2 := by
            have hcast : (d : ℝ) ≤ ((n - 2 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            rwa [Nat.cast_sub hn, Nat.cast_ofNat] at hcast
          have h2 : (0 : ℝ) ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((n : ℝ) - 2 - (d : ℝ)) :=
            mul_nonneg (mul_nonneg hd_posR.le hk_posR.le) (by linarith)
          have h1_0 : (2 * (d : ℝ) - ((n : ℝ) - 1)) * (e2 : ℝ) = 0 := by linarith
          have h2_0 : (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((n : ℝ) - 2 - (d : ℝ)) = 0 := by linarith
          have hd_eq : (d : ℝ) = (n : ℝ) - 2 := by
            have hne0 : (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) ≠ 0 := (mul_pos hd_posR hk_posR).ne'
            linarith [(mul_eq_zero.mp h2_0).resolve_left hne0]
          have hd_nat : d = n - 2 := by
            have : (d : ℝ) = ((n - 2 : ℕ) : ℝ) := by rwa [Nat.cast_sub hn, Nat.cast_ofNat]
            exact_mod_cast this
          have he2_pos : (0 : ℝ) < (e2 : ℝ) := by rw [hB_eq_e2]; exact_mod_cast hB_pos
          have h2d_eq : 2 * (d : ℝ) = (n : ℝ) - 1 := by
            linarith [(mul_eq_zero.mp h1_0).resolve_right he2_pos.ne']
          have hn3 : n = 3 := by
            have : ((2 * d : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) := by
              rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
              exact h2d_eq
            have : 2 * d = n - 1 := by exact_mod_cast this
            omega
          have hd1 : d = 1 := by omega
          have he2_eq : e2 = 1 := by rw [hn3, hd1] at he2_le_dk; omega
          exact ⟨hd1, by omega, by omega⟩
        · have hlt : 2 * (d : ℝ) < (n : ℝ) - 1 := by
            have : 2 * d + 1 ≤ n - 1 := by omega
            have hcast : ((2 * d + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := Nat.cast_le.mpr this
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
              Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
            linarith
          have hcoef_pos : 0 < ((n : ℝ) - 1) - 2 * (d : ℝ) := by linarith
          have hprod : 0 ≤ (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((d : ℝ) - 1) :=
            mul_nonneg (mul_nonneg hd_posR.le hk_posR.le) (by
              have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
              linarith)
          have hdiff_nn : 0 ≤ (((n : ℝ) - 1) - 2 * (d : ℝ)) *
              ((d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) - (e2 : ℝ)) :=
            mul_nonneg hcoef_pos.le (by linarith)
          have hprod0 : (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) * ((d : ℝ) - 1) = 0 := by linarith
          have hdiff0 : (((n : ℝ) - 1) - 2 * (d : ℝ)) *
              ((d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) - (e2 : ℝ)) = 0 := by linarith
          have hd1R : (d : ℝ) = 1 := by
            have hne0 : (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) ≠ 0 := (mul_pos hd_posR hk_posR).ne'
            linarith [(mul_eq_zero.mp hprod0).resolve_left hne0]
          have hd1 : d = 1 := by exact_mod_cast hd1R
          have he2R : (e2 : ℝ) = (d : ℝ) * ((n : ℝ) - 1 - (d : ℝ)) := by
            linarith [(mul_eq_zero.mp hdiff0).resolve_left hcoef_pos.ne']
          rw [hd1R, one_mul] at he2R
          have he2_nat : e2 = n - 2 := by
            have : (e2 : ℝ) = ((n - 2 : ℕ) : ℝ) := by
              rw [Nat.cast_sub hn, Nat.cast_ofNat]; linarith
            exact_mod_cast this
          exact ⟨hd1, he2_nat, by omega⟩
      right
      obtain ⟨hd1, he2_eq, hB_eq⟩ := hd1_and_e2
      obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp (hN_card.trans hd1)
      have hc_mem : c ∈ N := hc_eq ▸ Finset.mem_singleton_self c
      have hvc : G.Adj v c := (G.mem_neighborFinset _ _).mp hc_mem
      have hcW : (G.neighborFinset c ∩ W).card = W.card := by
        have he2_c : e2 = (G.neighborFinset c ∩ W).card := by
          dsimp only [e2]; rw [hc_eq, Finset.sum_singleton]
        omega
      have hW_sub_Nc : W ⊆ G.neighborFinset c :=
        (Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcW.ge).symm ▸
          Finset.inter_subset_left
      have hc_deg : G.degree c = n - 1 := (G.degree_eq_card_sub_one c).mpr fun w hw ↦ by
        by_cases hwv : w = v
        · exact hwv ▸ hvc.symm
        · have hwW : w ∈ W := by
            rw [Finset.mem_sdiff, Finset.mem_erase, hc_eq, Finset.mem_singleton]
            exact ⟨⟨hwv, mem_univ _⟩, hw.symm⟩
          exact (G.mem_neighborFinset _ _).mp (hW_sub_Nc hwW)
      have hrest : ∀ w : V, w ≠ c → G.degree w = 1 := fun w hw ↦ by
        by_cases hwv : w = v
        · rw [hwv]; exact hd1
        · have hwW : w ∈ W := by
            rw [Finset.mem_sdiff, Finset.mem_erase, hc_eq, Finset.mem_singleton]
            exact ⟨⟨hwv, mem_univ _⟩, hw⟩
          have hsum_ge : ∑ z ∈ W, (G.degree z - 1) = 0 := by
            have h1 : ∑ z ∈ W, (G.degree z - 1) + W.card = B := by
              calc ∑ z ∈ W, (G.degree z - 1) + W.card
                  = ∑ z ∈ W, (G.degree z - 1) + ∑ _z ∈ W, 1 := by simp
                _ = ∑ z ∈ W, ((G.degree z - 1) + 1) := (Finset.sum_add_distrib).symm
                _ = ∑ z ∈ W, G.degree z := Finset.sum_congr rfl fun z _ ↦
                      Nat.sub_add_cancel (hdeg_pos z)
            omega
          have h0 := (Finset.sum_eq_zero_iff.mp hsum_ge) w hwW
          have := hdeg_pos w; omega
      exact iso_star_of_unique_universal_else_degree_one hn hc_deg hrest
  · rintro (rfl | hstar)
    · rw [SimpleGraph.signlessLapSpectralRadius_top, ← SimpleGraph.dasBound_def,
        SimpleGraph.dasBound_top hn]
    · obtain ⟨e⟩ := hstar
      rw [e.signlessLapSpectralRadius_eq, signlessLapSpectralRadius_star (by omega)]
      have hm_eq : G.edgeFinset.card = n - 1 := by
        have he_card : G.edgeFinset.card =
            (completeBipartiteGraph (Fin 1) (Fin (n - 1))).edgeFinset.card := by
          have := Fintype.card_congr e.mapEdgeSet
          simpa only [SimpleGraph.card_edgeSet] using this
        rw [he_card, card_edgeFinset_star]
      rw [hm_eq, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn1_ne : (n : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      field_simp [hn1_ne]; ring

/-- Strengthened pancyclicity conclusion of **Theorem 2.3** (`arXiv:2406.17089`, repaired numerator
`n^2 + 10 t^2 - 4 t n + 2 t - n` matching `2 * (n - 2t).choose 2 + 6 t^2`). -/
theorem isPancyclic_of_isTough_of_signlessLapSpectralRadius
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : G.IsTough (t : ℝ))
    (hreg : (t = 1 ∧ 7 ≤ Fintype.card V) ∨ (t = 2 ∧ 16 ≤ Fintype.card V) ∨
      (t = 3 ∧ 28 ≤ Fintype.card V))
    (hq : ((Fintype.card V : ℝ) ^ 2 + 10 * (t : ℝ) ^ 2 - 4 * (t : ℝ) * (Fintype.card V : ℝ) +
        2 * (t : ℝ) - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 1) +
        (Fintype.card V : ℝ) - 2 ≤ G.signlessLapSpectralRadius) :
    IsPancyclic G := by
  set n := Fintype.card V
  have hn7 : 7 ≤ n := by rcases hreg with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hle := hq.trans (lemma_2_4_le (by omega : 2 ≤ n))
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn7
    linarith
  have h2m_real : (n : ℝ) ^ 2 + 10 * (t : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) +
      2 * (t : ℝ) - (n : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
    have hdiv : ((n : ℝ) ^ 2 + 10 * (t : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) +
        2 * (t : ℝ) - (n : ℝ)) / ((n : ℝ) - 1) ≤
        2 * (G.edgeFinset.card : ℝ) / ((n : ℝ) - 1) := by linarith
    exact (div_le_div_iff_of_pos_right hn1_pos).mp hdiv
  have hm_ge : (n - 2 * t).choose 2 + 3 * t ^ 2 ≤ G.edgeFinset.card := by
    have h2t_le : 2 * t + 1 ≤ n := by rcases hreg with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
    have hthreshR := two_mul_edgeThreshold_eq_real h2t_le
    have hle_nat : (2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) := by
      linarith
    have hle_nat' : 2 * ((n - 2 * t).choose 2 + 3 * t ^ 2) ≤ 2 * G.edgeFinset.card := by
      exact_mod_cast hle_nat
    omega
  exact isPancyclic_of_isTough_of_card_edgeFinset ht hreg hm_ge

/-- **Theorem 2.3** (`arXiv:2406.17089`, repaired sharp bound replacing `2 n^2` by `n^2`): a
`t`-tough finite simple graph of order `n` (`(t = 1, n ≥ 7)`, `(t = 2, n ≥ 16)`, or
`(t = 3, n ≥ 28)`) with `q(G) ≥ (n^2 + 10t^2 - 4tn + 2t - n)/(n - 1) + n - 2` is pancyclic or
bipartite. -/
theorem theorem_2_3 {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (ht : G.IsTough (t : ℝ))
    (hreg : (t = 1 ∧ 7 ≤ Fintype.card V) ∨ (t = 2 ∧ 16 ≤ Fintype.card V) ∨
      (t = 3 ∧ 28 ≤ Fintype.card V))
    (hq : ((Fintype.card V : ℝ) ^ 2 + 10 * (t : ℝ) ^ 2 - 4 * (t : ℝ) * (Fintype.card V : ℝ) +
        2 * (t : ℝ) - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 1) +
        (Fintype.card V : ℝ) - 2 ≤ G.signlessLapSpectralRadius) :
    IsPancyclic G ∨ G.IsBipartite :=
  .inl (isPancyclic_of_isTough_of_signlessLapSpectralRadius ht hreg hq)

/-- **Formalization Note witness for Theorem 2.3 (`arXiv:2406.17089`)**: the literal `2 n^2`
threshold written in Theorem 2.3 (`paper.md` line 255) strictly exceeds `q(K_n) = 2(n - 1) ≥ q(G)`
for every finite simple graph `G` of order `n ≥ 2` and every `t ≥ 1` (in particular `t ∈ {1,2,3}`),
so no graph satisfies the literal hypothesis. -/
theorem theorem_2_3_literal_vacuous {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ}
    (hn : 2 ≤ Fintype.card V) (ht : 1 ≤ t) :
    G.signlessLapSpectralRadius <
      (2 * (Fintype.card V : ℝ) ^ 2 + 10 * (t : ℝ) ^ 2 - 4 * (t : ℝ) * (Fintype.card V : ℝ) +
        2 * (t : ℝ) - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 1) +
        (Fintype.card V : ℝ) - 2 := by
  classical
  set n := Fintype.card V
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle_top : G.signlessLapSpectralRadius ≤ 2 * ((n : ℝ) - 1) := by
    have h1 := SimpleGraph.signlessLapSpectralRadius_mono (le_top (a := G))
    rwa [SimpleGraph.signlessLapSpectralRadius_top] at h1
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hstrict : 2 * ((n : ℝ) - 1) <
      (2 * (n : ℝ) ^ 2 + 10 * (t : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) + 2 * (t : ℝ) - (n : ℝ)) /
        ((n : ℝ) - 1) + (n : ℝ) - 2 := by
    have hdiff : ((2 * (n : ℝ) ^ 2 + 10 * (t : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) +
        2 * (t : ℝ) - (n : ℝ)) / ((n : ℝ) - 1) + (n : ℝ) - 2) - 2 * ((n : ℝ) - 1) =
        (((n : ℝ) - 2 * (t : ℝ)) ^ 2 + 6 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) / ((n : ℝ) - 1) := by
      field_simp [hn1_pos.ne']; ring
    have hpos : 0 < (((n : ℝ) - 2 * (t : ℝ)) ^ 2 + 6 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) /
        ((n : ℝ) - 1) := div_pos (by nlinarith [sq_nonneg ((n : ℝ) - 2 * (t : ℝ))]) hn1_pos
    linarith
  exact lt_of_le_of_lt hle_top hstrict

end Lemma24AndThm23

/-! ### 5. Joint Non-Vacuity Witnesses on Non-Complete `t`-Tough Graphs (`K_n - e`) -/

section NonVacuityWitnesses

/-- The complete graph on `Fin n` minus the single edge `{0, 1}` (a non-complete `((n - 2)/2)`-tough
graph for `n ≥ 3`). -/
def completeGraphMinusEdge (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))
  symm.symm _ _ h := ⟨h.1.symm, fun h' ↦ h.2 (h'.elim (fun ⟨a, b⟩ ↦ .inr ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ .inl ⟨b, a⟩))⟩
  loopless.irrefl _ h := h.1 rfl

/-- Decidable adjacency instance for `completeGraphMinusEdge`. -/
instance instDecidableRelCompleteGraphMinusEdge (n : ℕ) :
    DecidableRel (completeGraphMinusEdge n).Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ¬ ((u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0))))

private lemma completeGraphMinusEdge_ne_top {n : ℕ} (hn : 2 ≤ n) :
    completeGraphMinusEdge n ≠ ⊤ := by
  intro htop
  have hadj : (completeGraphMinusEdge n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [htop, top_adj]; intro h; have := congrArg Fin.val h; dsimp at this; omega
  exact hadj.2 (.inl ⟨rfl, rfl⟩)

private lemma completeGraphMinusEdge_isTough {n : ℕ} (hn : 3 ≤ n) :
    (completeGraphMinusEdge n).IsTough (((n - 2 : ℕ) : ℝ) / 2) := by
  rw [SimpleGraph.isTough_iff]
  intro S hc
  -- If `Sᶜ` contains any `w` with `w.val ≥ 2`, `w` is adjacent to all other vertices of `Sᶜ`,
  -- so `G - S` is connected. Thus `S` contains all `n - 2` vertices `≥ 2` and `Sᶜ ⊆ {0, 1}`.
  by_cases hw : ∃ w : Fin n, w ∉ S ∧ 2 ≤ w.val
  · obtain ⟨w, hwS, hw2⟩ := hw
    have hpre : ((completeGraphMinusEdge n).induce Sᶜ).Preconnected := by
      have hr : ∀ z : ↑Sᶜ, ((completeGraphMinusEdge n).induce Sᶜ).Reachable ⟨w, hwS⟩ z := fun z ↦ by
        by_cases hzw : z.1 = w
        · have heq : (⟨w, hwS⟩ : ↑Sᶜ) = z := Subtype.ext hzw.symm
          rw [heq]
        · exact Adj.reachable ⟨Ne.symm hzw, by rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> (dsimp at h1; omega)⟩
      exact fun a b ↦ (hr a).symm.trans (hr b)
    have hle1 := Finite.card_le_one_iff_subsingleton.mpr hpre.subsingleton_connectedComponent
    omega
  · push Not at hw
    have hsub : {v : Fin n | 2 ≤ v.val} ⊆ S := fun v hv ↦ by
      by_contra hvS; exact not_lt_of_ge hv (hw v hvS)
    have hS_ge : n - 2 ≤ S.ncard := by
      let T : Finset (Fin n) := univ.filter fun v : Fin n ↦ 2 ≤ v.val
      have hT_coe : (T : Set (Fin n)) = {v : Fin n | 2 ≤ v.val} := by ext v; simp [T]
      have hT_card : T.card = n - 2 := by
        let P : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
        have hP_card : P.card = 2 := Finset.card_pair (by
          intro h; have := congrArg Fin.val h; dsimp at this; omega)
        have hdisj : Disjoint T P := Finset.disjoint_left.mpr fun v hvT hvP ↦ by
          have hv2 : 2 ≤ v.val := (Finset.mem_filter.mp hvT).2
          simp only [P, Finset.mem_insert, Finset.mem_singleton] at hvP
          rcases hvP with rfl | rfl <;> (dsimp at hv2; omega)
        have hunion : T ∪ P = univ := by
          ext v; simp only [Finset.mem_union, T, P, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, iff_true]
          by_cases hv2 : 2 ≤ v.val
          · exact .inl hv2
          · right
            rcases (show v.val = 0 ∨ v.val = 1 by omega) with h0 | h1
            · exact .inl (Fin.ext h0)
            · exact .inr (Fin.ext h1)
        have hsum : T.card + P.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        omega
      have hnc : ({v : Fin n | 2 ≤ v.val} : Set (Fin n)).ncard = n - 2 := by
        rw [← hT_coe, Set.ncard_coe_finset, hT_card]
      exact hnc ▸ Set.ncard_le_ncard hsub (Set.toFinite S)
    have hc_le : Nat.card ((completeGraphMinusEdge n).induce Sᶜ).ConnectedComponent ≤ 2 := by
      have hSc_sub : Sᶜ ⊆ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Set (Fin n)) := fun v hv ↦ by
        have hlt := hw v hv
        rcases (show v.val = 0 ∨ v.val = 1 by omega) with h0 | h1
        · exact .inl (Fin.ext h0)
        · exact .inr (Fin.ext h1)
      have h1 : Nat.card ((completeGraphMinusEdge n).induce Sᶜ).ConnectedComponent ≤ Sᶜ.ncard := by
        rw [← Nat.card_coe_set_eq Sᶜ]
        exact Nat.card_le_card_of_surjective _ Quot.mk_surjective
      have h2 : Sᶜ.ncard ≤ 2 :=
        (Set.ncard_le_ncard hSc_sub (Set.toFinite _)).trans
          ((Set.ncard_insert_le _ _).trans (by simp))
      omega
    have hcR : (Nat.card ((completeGraphMinusEdge n).induce Sᶜ).ConnectedComponent : ℝ) ≤ 2 := by
      exact_mod_cast hc_le
    have hSR : ((n - 2 : ℕ) : ℝ) ≤ (S.ncard : ℝ) := by exact_mod_cast hS_ge
    nlinarith

private lemma completeGraphMinusEdge_card_edges {n : ℕ} (hn : 2 ≤ n) :
    (completeGraphMinusEdge n).edgeFinset.card = n.choose 2 - 1 := by
  classical
  let e01 : Sym2 (Fin n) := s(⟨0, by omega⟩, ⟨1, by omega⟩)
  have hEq : (completeGraphMinusEdge n).edgeFinset =
      (⊤ : SimpleGraph (Fin n)).edgeFinset.erase e01 := by
    ext e
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeFinset, mem_edgeSet, Finset.mem_erase, mem_edgeFinset, mem_edgeSet, top_adj]
      dsimp only [completeGraphMinusEdge, e01]
      simp only [ne_eq, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, hnot⟩
        refine ⟨?_, hab⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnot (.inl ⟨rfl, rfl⟩)
        · exact hnot (.inr ⟨rfl, rfl⟩)
      · rintro ⟨hne, hab⟩
        refine ⟨hab, ?_⟩
        rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
        · exact hne (.inl ⟨Fin.ext ha, Fin.ext hb⟩)
        · exact hne (.inr ⟨Fin.ext ha, Fin.ext hb⟩)
  have htop_edges : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    have hdeg : ∀ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n - 1 := fun v ↦ by
      simp
    have h2m := (⊤ : SimpleGraph (Fin n)).sum_degrees_eq_twice_card_edges
    have hch : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2m
    omega
  have he01_mem : e01 ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    rw [mem_edgeFinset, mem_edgeSet]; simp only [top_adj]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  rw [hEq, Finset.card_erase_of_mem he01_mem, htop_edges]

/-- Average-degree Rayleigh lower bound: `2 |E(G)| / n ≤ ρ(G)` for any nonempty finite graph. -/
private lemma two_mul_edges_div_card_le_adjSpectralRadius {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ≤ G.adjSpectralRadius := by
  let c : Fin n → ℝ := fun _ ↦ 1
  have hc_ne : c ≠ 0 := fun h ↦ by have := congrFun h ⟨0, hn⟩; norm_num [c] at this
  have hcc : c ⬝ᵥ c = (n : ℝ) := by simp [dotProduct, c]
  have hquad : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = 2 * (G.edgeFinset.card : ℝ) := by
    have h1 : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = ∑ v : Fin n, (G.degree v : ℝ) := by
      simp only [dotProduct, c, one_mul, adjMatrix_mulVec_apply, Finset.sum_const, nsmul_eq_mul,
        mul_one, card_neighborFinset_eq_degree]
    rw [h1]; exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [hcc, hquad, div_mul_cancel₀ _ hn_pos.ne']

/-- Average-degree Rayleigh lower bound for signless Laplacian: `4 |E(G)| / n ≤ q(G)`. -/
private lemma four_mul_edges_div_card_le_signlessLapSpectralRadius {n : ℕ} (hn : 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    4 * (G.edgeFinset.card : ℝ) / (n : ℝ) ≤ G.signlessLapSpectralRadius := by
  let c : Fin n → ℝ := fun _ ↦ 1
  have hc_ne : c ≠ 0 := fun h ↦ by have := congrFun h ⟨0, hn⟩; norm_num [c] at this
  have hcc : c ⬝ᵥ c = (n : ℝ) := by simp [dotProduct, c]
  have hquad : c ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ c) = 4 * (G.edgeFinset.card : ℝ) := by
    have h1 : c ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ c) = 2 * ∑ v : Fin n, (G.degree v : ℝ) := by
      simp only [dotProduct, c, one_mul, SimpleGraph.signlessLapMatrix_mulVec_apply,
        Finset.sum_const, nsmul_eq_mul, mul_one, card_neighborFinset_eq_degree,
        Finset.sum_add_distrib]
      ring
    rw [h1]
    have h2 : (∑ v : Fin n, (G.degree v : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
      exact_mod_cast G.sum_degrees_eq_twice_card_edges
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine SimpleGraph.le_signlessLapSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [hcc, hquad, div_mul_cancel₀ _ hn_pos.ne']

/-- **Joint non-vacuity witness** on non-complete graphs for Theorems 2.1, 2.2, 2.3 (repaired), and
Proposition 2.6 across all three toughness regimes `(t, n) ∈ {(1, 8), (2, 16), (3, 28)}`. -/
theorem exists_noncomplete_witness_all_main_theorems :
    ∀ p ∈ ([(1, 8), (2, 16), (3, 28)] : List (ℕ × ℕ)),
      let t := p.1
      let n := p.2
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        G ≠ ⊤ ∧ G.Connected ∧ G.IsTough (t : ℝ) ∧
        (n - 2 * t).choose 2 + 3 * t ^ 2 ≤ G.edgeFinset.card ∧
        Real.sqrt ((n : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) - 2 * (n : ℝ) +
          10 * (t : ℝ) ^ 2 + 2 * (t : ℝ) + 1) ≤ G.adjSpectralRadius ∧
        ((n : ℝ) ^ 2 + 10 * (t : ℝ) ^ 2 - 4 * (t : ℝ) * (n : ℝ) + 2 * (t : ℝ) - (n : ℝ)) /
          ((n : ℝ) - 1) + (n : ℝ) - 2 ≤ G.signlessLapSpectralRadius := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · -- `(t, n) = (1, 8)`
    refine ⟨completeGraphMinusEdge 8, inferInstance, completeGraphMinusEdge_ne_top (by omega),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (completeGraphMinusEdge_isTough (n := 8) (by omega)).connected (by norm_num)
    · exact (completeGraphMinusEdge_isTough (n := 8) (by omega)).anti (by norm_num)
    · rw [completeGraphMinusEdge_card_edges (by omega)]; decide
    · have hray := two_mul_edges_div_card_le_adjSpectralRadius (by omega) (completeGraphMinusEdge 8)
      rw [completeGraphMinusEdge_card_edges (by omega)] at hray
      have hsq : Real.sqrt ((8 : ℝ) ^ 2 - 4 * 1 * 8 - 2 * 8 + 10 * 1 ^ 2 + 2 * 1 + 1) ≤
          2 * ((Nat.choose 8 2 - 1 : ℕ) : ℝ) / 8 := by
        rw [Real.sqrt_le_left (by positivity)]; norm_num [Nat.choose]
      simpa using hsq.trans (by simpa using hray)
    · have hray := four_mul_edges_div_card_le_signlessLapSpectralRadius (by omega)
        (completeGraphMinusEdge 8)
      rw [completeGraphMinusEdge_card_edges (by omega)] at hray
      have h1 : ((8 : ℝ) ^ 2 + 10 * 1 ^ 2 - 4 * 1 * 8 + 2 * 1 - 8) / (8 - 1) + 8 - 2 ≤
          4 * ((Nat.choose 8 2 - 1 : ℕ) : ℝ) / 8 := by norm_num [Nat.choose]
      simpa using h1.trans (by simpa using hray)
  · -- `(t, n) = (2, 16)`
    refine ⟨completeGraphMinusEdge 16, inferInstance, completeGraphMinusEdge_ne_top (by omega),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (completeGraphMinusEdge_isTough (n := 16) (by omega)).connected (by norm_num)
    · exact (completeGraphMinusEdge_isTough (n := 16) (by omega)).anti (by norm_num)
    · rw [completeGraphMinusEdge_card_edges (by omega)]; decide
    · have hray := two_mul_edges_div_card_le_adjSpectralRadius (by omega)
        (completeGraphMinusEdge 16)
      rw [completeGraphMinusEdge_card_edges (by omega)] at hray
      have hsq : Real.sqrt ((16 : ℝ) ^ 2 - 4 * 2 * 16 - 2 * 16 + 10 * 2 ^ 2 + 2 * 2 + 1) ≤
          2 * ((Nat.choose 16 2 - 1 : ℕ) : ℝ) / 16 := by
        rw [Real.sqrt_le_left (by positivity)]; norm_num [Nat.choose]
      simpa using hsq.trans (by simpa using hray)
    · have hray := four_mul_edges_div_card_le_signlessLapSpectralRadius (by omega)
        (completeGraphMinusEdge 16)
      rw [completeGraphMinusEdge_card_edges (by omega)] at hray
      have h1 : ((16 : ℝ) ^ 2 + 10 * 2 ^ 2 - 4 * 2 * 16 + 2 * 2 - 16) / (16 - 1) + 16 - 2 ≤
          4 * ((Nat.choose 16 2 - 1 : ℕ) : ℝ) / 16 := by norm_num [Nat.choose]
      simpa using h1.trans (by simpa using hray)
  · -- `(t, n) = (3, 28)`
    refine ⟨completeGraphMinusEdge 28, inferInstance, completeGraphMinusEdge_ne_top (by omega),
      ?_, ?_, ?_, ?_, ?_⟩
    · exact (completeGraphMinusEdge_isTough (n := 28) (by omega)).connected (by norm_num)
    · exact (completeGraphMinusEdge_isTough (n := 28) (by omega)).anti (by norm_num)
    · rw [completeGraphMinusEdge_card_edges (by omega)]; decide
    · have hray := two_mul_edges_div_card_le_adjSpectralRadius (by omega)
        (completeGraphMinusEdge 28)
      rw [completeGraphMinusEdge_card_edges (by omega)] at hray
      have hsq : Real.sqrt ((28 : ℝ) ^ 2 - 4 * 3 * 28 - 2 * 28 + 10 * 3 ^ 2 + 2 * 3 + 1) ≤
          2 * ((Nat.choose 28 2 - 1 : ℕ) : ℝ) / 28 := by
        rw [Real.sqrt_le_left (by positivity)]; norm_num [Nat.choose]
      simpa using hsq.trans (by simpa using hray)
    · have hray := four_mul_edges_div_card_le_signlessLapSpectralRadius (by omega)
        (completeGraphMinusEdge 28)
      rw [completeGraphMinusEdge_card_edges (by omega)] at hray
      have h1 : ((28 : ℝ) ^ 2 + 10 * 3 ^ 2 - 4 * 3 * 28 + 2 * 3 - 28) / (28 - 1) + 28 - 2 ≤
          4 * ((Nat.choose 28 2 - 1 : ℕ) : ℝ) / 28 := by norm_num [Nat.choose]
      simpa using h1.trans (by simpa using hray)

end NonVacuityWitnesses

end Papers.arxiv_2406_17089
