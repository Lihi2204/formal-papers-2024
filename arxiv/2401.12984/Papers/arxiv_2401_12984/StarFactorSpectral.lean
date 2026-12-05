module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cai, Bo Zhou, "Spectral conditions for
   graphs in which every edge belongs to a factor", arXiv:2401.12984 (v1),
   https://arxiv.org/abs/2401.12984v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12984.StarFactorEdgeCover
public import Papers.arxiv_2401_12984.StarFactorQuotients

/-!
# Spectral Radius and Signless Laplacian Conditions for Edge-Covering Star Factors

This module formalizes the adjacency spectral radius and signless Laplacian spectral radius
sufficient conditions for a finite simple graph without isolated vertices to possess an
$S(k)$-factor ($k \ge 2$) in which a component isomorphic to $K_{1,1}$ or $K_{1,2}$ contains any
given edge, together with extremal-graph sharpness, $k = 1$ boundary counterexamples, and concrete
intended-domain witnesses, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12984.not_hasStarFactorWithEdgeInK11OrK12_cliqueJoinIso`: sharpness showing
  that for every `k` and `b`, the extremal join graph `cliqueJoinIso 2 2 b`
  ($K_2 \vee (2 K_1 \cup K_b)$) fails `HasStarFactorWithEdgeInK11OrK12 k` on its outer $K_2$ edge.
- `Papers.arxiv_2401_12984.hasStarFactorWithEdgeInK11OrK12_or_iso_of_adjSpectralRadius`: adjacency
  spectral radius sufficient condition for $S(k)$-factors ($k \ge 2$) covering any given edge in a
  $K_{1,1}$ or $K_{1,2}$ component when $n \ge \frac{3}{2} k + 7$ and $G$ has no isolated vertices.
- `Papers.arxiv_2401_12984.hasStarFactorWithEdgeInK11OrK12_or_iso_of_signlessLapSpectralRadius`:
  signless Laplacian spectral radius sufficient condition for $S(k)$-factors ($k \ge 2$) covering
  any given edge in a $K_{1,1}$ or $K_{1,2}$ component when $n \ge 2 k + 6$ and $G$ has no isolated
  vertices.
- `Papers.arxiv_2401_12984.cliqueJoinIso_two_one_seven_counterexample_at_k_eq_one` and
  `Papers.arxiv_2401_12984.top_fin_nine_counterexample_at_k_eq_one`: counterexamples at $k = 1$
  on even order ($n = 10$, $K_2 \vee (K_1 \cup K_7)$) and odd order ($n = 9$, $K_9$) showing that
  the Section 4 standing hypothesis $k \ge 2$ is necessary in both main star-factor theorems.
- `Papers.arxiv_2401_12984.top_fin_ten_starFactor_witness`: joint intended-domain non-vacuity
  witness on $K_{10}$ ($n = 10, k = 2$).

## Source correspondence

Corresponds to `main.tex` (Jin Cai and Bo Zhou,
`arXiv:2401.12984v1`), Section 1 (lines 73–79) and Section 4 (lines 569–601 and 728–760):
- Theorem 1.3: `hasStarFactorWithEdgeInK11OrK12_or_iso_of_adjSpectralRadius` (with
  extremal sharpness `not_hasStarFactorWithEdgeInK11OrK12_cliqueJoinIso`).
- Theorem 1.4:
  `hasStarFactorWithEdgeInK11OrK12_or_iso_of_signlessLapSpectralRadius`.

## Formalization Notes

In `main.tex` (`arXiv:2401.12984v1`), Section 1 (line 41) defines
$S(k) = \{K_{1,1}, \dots, K_{1,k}\}$ for any positive integer $k \ge 1$, and Theorems 1.3
(`\label{Cai3}`, lines 73–75) and 1.4 (`\label{Cai4}`, lines 77–79) omit the hypothesis $k \ge 2$
that is explicitly assumed throughout Section 4 (Lemmas 4.1–4.5, lines 447, 457, 513, 608, 667). At
$k = 1$, an $S(1)$-factor is a $1$-factor, where the true extremal graph on even order $n$ is
$K_2 \vee (K_1 \cup K_{n-3})$ (Corollaries 3.1 and 3.2) rather than $K_2 \vee (2 K_1 \cup K_{n-4})$:
both Theorem 1.3 and Theorem 1.4 fail at $k = 1$ on $K_2 \vee (K_1 \cup K_7)$ of even order $n = 10$
(`cliqueJoinIso_two_one_seven_counterexample_at_k_eq_one`) as well as on $K_9$ of odd order $n = 9$
(`top_fin_nine_counterexample_at_k_eq_one`). Adding `(hk : 2 ≤ k)` restores both statements.
-/

public section

namespace Papers.arxiv_2401_12984

/-! ### 1. Internal Isomorphism and Unified `α`-Spectral Helpers -/

section Helpers

private def cliqueJoinIsoCongr {s₁ s₂ a₁ a₂ b₁ b₂ : ℕ} (hs : s₁ = s₂) (ha : a₁ = a₂)
    (hb : b₁ = b₂) : cliqueJoinIso s₁ a₁ b₁ ≃g cliqueJoinIso s₂ a₂ b₂ := by
  subst hs ha hb
  exact SimpleGraph.Iso.refl

private lemma alphaSpectralRadius_cliqueJoinIso_congr (α : ℝ) {s₁ s₂ a₁ a₂ b₁ b₂ : ℕ}
    (hs : s₁ = s₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    alphaSpectralRadius α (cliqueJoinIso s₁ a₁ b₁) =
      alphaSpectralRadius α (cliqueJoinIso s₂ a₂ b₂) :=
  Iso.alphaSpectralRadius_eq α (cliqueJoinIsoCongr hs ha hb)

private lemma alphaSpectralRadius_indepJoinIso_congr (α : ℝ) {s₁ s₂ a₁ a₂ b₁ b₂ : ℕ}
    (hs : s₁ = s₂) (ha : a₁ = a₂) (hb : b₁ = b₂) :
    alphaSpectralRadius α (indepJoinIso s₁ a₁ b₁) =
      alphaSpectralRadius α (indepJoinIso s₂ a₂ b₂) := by
  subst hs ha hb
  rfl

/-- Unified `α`-spectral majorization proof for edge-covering $S(k)$-factors ($k \ge 2$,
$0 \le \alpha$). -/
private lemma hasStarFactorWithEdgeInK11OrK12_or_iso_of_alphaSpectralRadius {V : Type*} [Fintype V]
    {α : ℝ} (hα : 0 ≤ α) (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hn_ge : k + 3 ≤ Fintype.card V) (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hindep_lt : ∀ ⦃s : ℕ⦄, 1 < s → (k + 1) * s + 1 ≤ Fintype.card V →
      alphaSpectralRadius α
        (indepJoinIso s (k * s + 1) (Fintype.card V - (k + 1) * s - 1)) <
      alphaSpectralRadius α
        (indepJoinIso 1 (k + 1) (Fintype.card V - k - 2)))
    (hclique_lt : ∀ ⦃s : ℕ⦄, 2 < s → (k + 1) * s + 2 ≤ Fintype.card V + 2 * k →
      alphaSpectralRadius α
        (cliqueJoinIso s (k * s - 2 * k + 2) (Fintype.card V + 2 * k - (k + 1) * s - 2)) <
      alphaSpectralRadius α
        (cliqueJoinIso 2 2 (Fintype.card V - 4)))
    (hspec : alphaSpectralRadius α (cliqueJoinIso 2 2 (Fintype.card V - 4)) ≤
      alphaSpectralRadius α G) :
    HasStarFactorWithEdgeInK11OrK12 k G ∨
      Nonempty (G ≃g cliqueJoinIso 2 2 (Fintype.card V - 4)) := by
  by_cases hStar : HasStarFactorWithEdgeInK11OrK12 k G
  · exact Or.inl hStar
  · refine Or.inr ?_
    set n := Fintype.card V
    obtain ⟨S, V₁, V₂, hSV₁, hSV₂, hV₁V₂, hcov, hiso_V₁, hcases⟩ :=
      exists_violator_of_not_hasStarFactorWithEdgeInK11OrK12 hk G hno_iso hStar
    set s := S.card with hs_def
    rcases hcases with ⟨hindep, hs1, hV₁_c, hV₂_c, hns⟩ | ⟨_, hs2, hV₁_c, hV₂_c, hns⟩
    · -- Case 1: `G[S]` is empty (`1 ≤ s`, `(k + 1) * s + 1 ≤ n`).
      exfalso
      have hind_pair : ∀ ⦃u⦄, u ∈ S → ∀ ⦃v⦄, v ∈ S → ¬ G.Adj u v := fun u hu v hv hadj ↦
        hindep hu hv (G.ne_of_adj hadj) hadj
      obtain ⟨hle_Gs, -⟩ := alphaSpectralRadius_le_indepJoinIso_of_isolated hα G hs_def.symm
        hind_pair hV₁_c hV₂_c hSV₁ hSV₂ hV₁V₂ hcov hiso_V₁
      have hG1_lt_G2 : alphaSpectralRadius α (indepJoinIso 1 (k + 1) (n - k - 2)) <
          alphaSpectralRadius α (cliqueJoinIso 2 2 (n - 4)) :=
        alphaSpectralRadius_indepJoinIso_one_lt_cliqueJoinIso_two hα hk hn_ge
      rcases hs1.eq_or_lt with hs_eq1 | hs_gt1
      · have hs1' : s = 1 := hs_eq1.symm
        have ha1 : k * s + 1 = k + 1 := by rw [hs1']; omega
        have hb1 : n - (k + 1) * s - 1 = n - k - 2 := by rw [hs1']; omega
        have hcongr1 := alphaSpectralRadius_indepJoinIso_congr α hs1' ha1 hb1
        linarith
      · have hGs_lt_G1 := hindep_lt hs_gt1 hns
        linarith
    · -- Case 2: `G[S]` is nonempty (`2 ≤ s`, `(k + 1) * s + 2 ≤ n + 2 * k`).
      obtain ⟨hle_Gs, heq_Gs⟩ := alphaSpectralRadius_le_cliqueJoinIso_of_isolated hα G hs_def.symm
        hV₁_c hV₂_c hSV₁ hSV₂ hV₁V₂ hcov hiso_V₁
      rcases hs2.eq_or_lt with hs_eq2 | hs_gt2
      · have hs2' : s = 2 := hs_eq2.symm
        have ha2 : k * s - 2 * k + 2 = 2 := by rw [hs2']; omega
        have hb2 : n + 2 * k - (k + 1) * s - 2 = n - 4 := by rw [hs2']; omega
        have hcongr2 := alphaSpectralRadius_cliqueJoinIso_congr α hs2' ha2 hb2
        have heq_r : alphaSpectralRadius α G =
            alphaSpectralRadius α
              (cliqueJoinIso s (k * s - 2 * k + 2) (n + 2 * k - (k + 1) * s - 2)) := by
          linarith
        obtain ⟨e₁⟩ := (heq_Gs (by omega)).mp heq_r
        exact ⟨e₁.trans (cliqueJoinIsoCongr hs2' ha2 hb2)⟩
      · exfalso
        have hGs_lt_G2 := hclique_lt hs_gt2 hns
        linarith

end Helpers

/-! ### 2. Extremal Sharpness and Spectral Star-Factor Theorems -/

section MainTheorems

/-- Sharpness of the extremal graph $K_2 \vee (2 K_1 \cup K_b)$: for every $k$ and $b$, no
$S(k)$-factor of `cliqueJoinIso 2 2 b` contains its outer $K_2$ edge inside a component of order at
most $3$, since both isolated inner vertices in $2 K_1$ have neighbors solely among the two outer
$K_2$ vertices. -/
theorem not_hasStarFactorWithEdgeInK11OrK12_cliqueJoinIso (k b : ℕ) :
    ¬ HasStarFactorWithEdgeInK11OrK12 k (cliqueJoinIso 2 2 b) := by
  classical
  intro hstar
  obtain ⟨_, hcov⟩ := (hasStarFactorWithEdgeInK11OrK12_iff_def k _).mp hstar
  let u₀ : Fin 2 ⊕ (Fin 2 ⊕ Fin b) := .inl 0
  let u₁ : Fin 2 ⊕ (Fin 2 ⊕ Fin b) := .inl 1
  let z₀ : Fin 2 ⊕ (Fin 2 ⊕ Fin b) := .inr (.inl 0)
  let z₁ : Fin 2 ⊕ (Fin 2 ⊕ Fin b) := .inr (.inl 1)
  have hu₀₁ : (cliqueJoinIso 2 2 b).Adj u₀ u₁ := by simp [u₀, u₁]
  obtain ⟨F, hF, hFadj, hncard⟩ := hcov hu₀₁
  have hz_mem : ∀ j : Fin 2,
      (Sum.inr (Sum.inl j) : Fin 2 ⊕ (Fin 2 ⊕ Fin b)) ∈ (F.connectedComponentMk u₀).supp := by
    intro j
    have hdeg_pos : 0 < F.degree (.inr (.inl j)) := by
      have := (hF.degree_bounds (.inr (.inl j))).1; omega
    obtain ⟨w, hw⟩ := (F.degree_pos_iff_exists_adj _).mp hdeg_pos
    have hwH : (cliqueJoinIso 2 2 b).Adj (.inr (.inl j)) w := ((isStarFactor_iff _ _ _).mp hF).1 hw
    rcases w with p | (q | y)
    · fin_cases p
      · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hw))
      · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
          (SimpleGraph.ConnectedComponent.eq.mpr
            ((SimpleGraph.Adj.reachable hw).trans (SimpleGraph.Adj.reachable hFadj.symm)))
    · exact (cliqueJoinIso_adj_inr_inr_inl_inl j q hwH).elim
    · exact (cliqueJoinIso_adj_inr_inr_inl_inr j y hwH).elim
  let S4 : Finset (Fin 2 ⊕ (Fin 2 ⊕ Fin b)) := {u₀, u₁, z₀, z₁}
  have hS4_card : S4.card = 4 := by simp [S4, u₀, u₁, z₀, z₁]
  have hS4_sub : (S4 : Set (Fin 2 ⊕ (Fin 2 ⊕ Fin b))) ⊆ (F.connectedComponentMk u₀).supp := by
    intro x hx
    simp only [S4, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact rfl
    · exact (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr
        (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hFadj.symm))
    · exact hz_mem 0
    · exact hz_mem 1
  have h4_le : 4 ≤ (F.connectedComponentMk u₀).supp.ncard := by
    have := Set.ncard_le_ncard hS4_sub
    rwa [Set.ncard_coe_finset, hS4_card] at this
  omega

/-- Adjacency spectral radius sufficient condition for edge-covering $S(k)$-factors: if $k \ge 2$,
$|V| \ge \frac{3}{2} k + 7$, $G$ has no isolated vertices, and
$\rho(K_2 \vee (2 K_1 \cup K_{|V| - 4})) \le \rho(G)$, then $G$ has an $S(k)$-factor in which a
component isomorphic to $K_{1,1}$ or $K_{1,2}$ contains any given edge unless
$G \cong K_2 \vee (2 K_1 \cup K_{|V| - 4})$. -/
theorem hasStarFactorWithEdgeInK11OrK12_or_iso_of_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hn : (3 : ℝ) / 2 * (k : ℝ) + 7 ≤ (Fintype.card V : ℝ))
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hρ : (cliqueJoinIso 2 2 (Fintype.card V - 4)).adjSpectralRadius ≤ G.adjSpectralRadius) :
    HasStarFactorWithEdgeInK11OrK12 k G ∨
      Nonempty (G ≃g cliqueJoinIso 2 2 (Fintype.card V - 4)) := by
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hn_k7 : k + 7 ≤ Fintype.card V := by
    have hcast : ((k + 7 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := by push_cast; linarith
    exact Nat.cast_le.mp hcast
  refine hasStarFactorWithEdgeInK11OrK12_or_iso_of_alphaSpectralRadius (α := 0) le_rfl G hk
    (by omega) hno_iso (fun s hs hns ↦ ?_) (fun s hs hns ↦ ?_) (by simpa using hρ)
  · have hmax : max ((3 : ℝ) / 2 * (k : ℝ) + 5) (((k + 1) * s + 1 : ℕ) : ℝ) ≤
        (Fintype.card V : ℝ) :=
      max_le (by linarith) (Nat.cast_le.mpr hns)
    simpa using adjSpectralRadius_indepJoinIso_lt_of_one_lt hmax hs hk
  · have h2ks : 2 * k ≤ (k + 1) * s := by
      have : 2 * (k + 1) ≤ (k + 1) * s := by
        calc 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm _ _
          _ ≤ (k + 1) * s := Nat.mul_le_mul_left _ (by omega)
      omega
    simpa using adjSpectralRadius_starCliqueJoin_lt_of_two_lt (max_le hn_k7 (by omega)) hs hk

/-- Signless Laplacian spectral radius sufficient condition for edge-covering $S(k)$-factors: if
$k \ge 2$, $|V| \ge 2 k + 6$, $G$ has no isolated vertices, and
$q(K_2 \vee (2 K_1 \cup K_{|V| - 4})) \le q(G)$, then $G$ has an $S(k)$-factor in which a component
isomorphic to $K_{1,1}$ or $K_{1,2}$ contains any given edge unless
$G \cong K_2 \vee (2 K_1 \cup K_{|V| - 4})$. -/
theorem hasStarFactorWithEdgeInK11OrK12_or_iso_of_signlessLapSpectralRadius {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hn : 2 * k + 6 ≤ Fintype.card V)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hq : (cliqueJoinIso 2 2 (Fintype.card V - 4)).signlessLapSpectralRadius ≤
      G.signlessLapSpectralRadius) :
    HasStarFactorWithEdgeInK11OrK12 k G ∨
      Nonempty (G ≃g cliqueJoinIso 2 2 (Fintype.card V - 4)) := by
  refine hasStarFactorWithEdgeInK11OrK12_or_iso_of_alphaSpectralRadius (α := 1) zero_le_one G hk
    (by omega) hno_iso (fun s hs hns ↦ ?_) (fun s hs hns ↦ ?_) (by simpa using hq)
  · simpa using signlessLapSpectralRadius_indepJoinIso_lt_of_one_lt
      (max_le (by omega) hns) hs hk
  · have h2ks : 2 * k ≤ (k + 1) * s := by
      have : 2 * (k + 1) ≤ (k + 1) * s := by
        calc 2 * (k + 1) = (k + 1) * 2 := Nat.mul_comm _ _
          _ ≤ (k + 1) * s := Nat.mul_le_mul_left _ (by omega)
      omega
    simpa using signlessLapSpectralRadius_starCliqueJoin_lt_of_two_lt
      (max_le hn (by omega)) hs hk

end MainTheorems

/-! ### 3. Boundary Counterexamples at `k = 1` and Intended-Domain Witnesses -/

section CounterexamplesAndWitnesses

private lemma connected_top_fin {n : ℕ} (hn : 1 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable huv

private lemma alphaSpectralRadius_cliqueJoinIso_two_two_lt_top_fin {α : ℝ} (hα : 0 ≤ α) {n : ℕ}
    (hn : 5 ≤ n) :
    alphaSpectralRadius α (cliqueJoinIso 2 2 (n - 4)) <
      alphaSpectralRadius α (⊤ : SimpleGraph (Fin n)) ∧
    ¬ Nonempty ((⊤ : SimpleGraph (Fin n)) ≃g cliqueJoinIso 2 2 (n - 4)) := by
  have hcard : Fintype.card (Fin 2 ⊕ (Fin 2 ⊕ Fin (n - 4))) = Fintype.card (Fin n) := by
    rw [card_cliqueJoinIso_verts, Fintype.card_fin]; omega
  let e := Fintype.equivOfCardEq hcard
  let Hsup := (⊤ : SimpleGraph (Fin n)).comap e
  have hiso : Hsup ≃g (⊤ : SimpleGraph (Fin n)) := { e with map_rel_iff' := Iff.rfl }
  have hle : cliqueJoinIso 2 2 (n - 4) ≤ Hsup := fun x y hadj ↦
    e.injective.ne ((cliqueJoinIso 2 2 (n - 4)).ne_of_adj hadj)
  let x₀ : Fin 2 ⊕ (Fin 2 ⊕ Fin (n - 4)) := .inr (.inl 0)
  let y₀ : Fin 2 ⊕ (Fin 2 ⊕ Fin (n - 4)) := .inr (.inl 1)
  have hxy₀ : x₀ ≠ y₀ := by simp [x₀, y₀]
  have hlt : cliqueJoinIso 2 2 (n - 4) < Hsup := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj : Hsup.Adj x₀ y₀ := e.injective.ne hxy₀
    rw [← heq] at hadj
    exact cliqueJoinIso_adj_inr_inr_inl_inl 0 1 hadj
  have hconn : Hsup.Connected := hiso.symm.connected_iff.mp (connected_top_fin (by omega))
  refine ⟨(alphaSpectralRadius_lt_of_lt_right hα hconn hlt).trans_eq
    (Iso.alphaSpectralRadius_eq α hiso), ?_⟩
  rintro ⟨φ⟩
  have hadj_top : (⊤ : SimpleGraph (Fin n)).Adj (φ.symm x₀) (φ.symm y₀) :=
    φ.symm.injective.ne hxy₀
  have hadj_iso : (cliqueJoinIso 2 2 (n - 4)).Adj x₀ y₀ := by
    simpa only [φ.apply_symm_apply] using φ.map_rel_iff.mpr hadj_top
  exact cliqueJoinIso_adj_inr_inr_inl_inl 0 1 hadj_iso

private def twoTwoSixToTwoOneSevenEquiv :
    (Fin 2 ⊕ (Fin 2 ⊕ Fin 6)) ≃ (Fin 2 ⊕ (Fin 1 ⊕ Fin 7)) where
  toFun
    | .inl p => .inl p
    | .inr (.inl j) => if j.1 = 0 then .inr (.inl 0) else .inr (.inr 6)
    | .inr (.inr w) => .inr (.inr ⟨w.1, by omega⟩)
  invFun
    | .inl p => .inl p
    | .inr (.inl _) => .inr (.inl 0)
    | .inr (.inr z) => if hz : z.1 < 6 then .inr (.inr ⟨z.1, hz⟩) else .inr (.inl 1)
  left_inv := by
    rintro (p | (j | w))
    · rfl
    · fin_cases j <;> decide
    · simp [w.2]
  right_inv := by
    rintro (p | (q | z))
    · rfl
    · fin_cases q; rfl
    · fin_cases z <;> decide

private lemma alphaSpectralRadius_two_two_six_lt_two_one_seven {α : ℝ} (hα : 0 ≤ α) :
    alphaSpectralRadius α (cliqueJoinIso 2 2 6) <
      alphaSpectralRadius α (cliqueJoinIso 2 1 7) := by
  let e := twoTwoSixToTwoOneSevenEquiv
  let Hsup := (cliqueJoinIso 2 1 7).comap e
  have hiso : Hsup ≃g cliqueJoinIso 2 1 7 := { e with map_rel_iff' := Iff.rfl }
  have hle : cliqueJoinIso 2 2 6 ≤ Hsup := by
    rintro (p | (j | u)) (q | (l | v)) hadj
    · simpa [Hsup, e, twoTwoSixToTwoOneSevenEquiv] using hadj
    · fin_cases l <;> trivial
    · trivial
    · fin_cases j <;> trivial
    · exact (cliqueJoinIso_adj_inr_inr_inl_inl j l hadj).elim
    · exact (cliqueJoinIso_adj_inr_inr_inl_inr j v hadj).elim
    · trivial
    · exact (cliqueJoinIso_adj_inr_inr_inr_inl u l hadj).elim
    · simp only [cliqueJoinIso_adj_inr_inr_inr_inr] at hadj
      change (cliqueJoinIso 2 1 7).Adj (.inr (.inr ⟨u.1, _⟩)) (.inr (.inr ⟨v.1, _⟩))
      simp [Fin.val_ne_of_ne hadj]
  have hlt : cliqueJoinIso 2 2 6 < Hsup := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj : Hsup.Adj (.inr (.inl 1)) (.inr (.inr 0)) := by
      change (cliqueJoinIso 2 1 7).Adj (.inr (.inr 6)) (.inr (.inr 0))
      decide
    rw [← heq] at hadj
    exact cliqueJoinIso_adj_inr_inr_inl_inr 1 0 hadj
  have hconn : Hsup.Connected :=
    hiso.symm.connected_iff.mp (connected_cliqueJoinIso (by decide : 1 ≤ 2))
  exact (alphaSpectralRadius_lt_of_lt_right hα hconn hlt).trans_eq
    (Iso.alphaSpectralRadius_eq α hiso)

/-- Even-order counterexample at $k = 1$ ($n = 10$): the connected graph
$G = K_2 \vee (K_1 \cup K_7)$ (`cliqueJoinIso 2 1 7`) of even order $10$ has no isolated vertices
(and even possesses an $S(1)$-factor globally), satisfies $10 \ge \frac{3}{2}(1) + 7$,
$10 \ge 2(1) + 6$, $\rho(G) > \rho(K_2 \vee (2 K_1 \cup K_6))$,
$q(G) > q(K_2 \vee (2 K_1 \cup K_6))$, and $G \not\cong K_2 \vee (2 K_1 \cup K_6)$, yet admits no
$S(1)$-factor containing its outer $K_2$ edge. -/
theorem cliqueJoinIso_two_one_seven_counterexample_at_k_eq_one :
    let V10 := Fin 2 ⊕ (Fin 1 ⊕ Fin 7)
    let G : SimpleGraph V10 := cliqueJoinIso 2 1 7
    Fintype.card V10 = 10 ∧
    Fintype.card V10 ≡ 0 [MOD 2] ∧
    (3 : ℝ) / 2 * (1 : ℝ) + 7 ≤ (Fintype.card V10 : ℝ) ∧
    2 * 1 + 6 ≤ Fintype.card V10 ∧
    (∀ v : V10, ∃ w : V10, G.Adj v w) ∧
    (∃ F : SimpleGraph V10, IsStarFactor 1 G F) ∧
    (cliqueJoinIso 2 2 (Fintype.card V10 - 4)).adjSpectralRadius < G.adjSpectralRadius ∧
    (cliqueJoinIso 2 2 (Fintype.card V10 - 4)).signlessLapSpectralRadius <
      G.signlessLapSpectralRadius ∧
    ¬ Nonempty (G ≃g cliqueJoinIso 2 2 (Fintype.card V10 - 4)) ∧
    ¬ HasStarFactorWithEdgeInK11OrK12 1 G := by
  intro V10 G
  have hcard10 : Fintype.card V10 = 10 := by decide
  have hsub6 : Fintype.card V10 - 4 = 6 := by decide
  have hno_iso : ∀ v : V10, ∃ w : V10, G.Adj v w := by
    rintro (p | (j | u))
    · fin_cases p
      · exact ⟨.inl 1, by decide⟩
      · exact ⟨.inl 0, by decide⟩
    · exact ⟨.inl 0, trivial⟩
    · exact ⟨.inl 0, trivial⟩
  have hex_fac : ∃ F : SimpleGraph V10, IsStarFactor 1 G F := by
    let mate : V10 → V10
      | .inl 0 => .inr (.inl 0)
      | .inl 1 => .inr (.inr 0)
      | .inr (.inl _) => .inl 0
      | .inr (.inr 0) => .inl 1
      | .inr (.inr 1) => .inr (.inr 2)
      | .inr (.inr 2) => .inr (.inr 1)
      | .inr (.inr 3) => .inr (.inr 4)
      | .inr (.inr 4) => .inr (.inr 3)
      | .inr (.inr 5) => .inr (.inr 6)
      | .inr (.inr 6) => .inr (.inr 5)
    let F : SimpleGraph V10 :=
      { Adj := fun x y ↦ mate x = y
        symm := ⟨by decide⟩
        loopless := ⟨by decide⟩ }
    let _ : DecidableRel F.Adj := fun x y ↦ inferInstanceAs (Decidable (mate x = y))
    have hFG : F ≤ G := fun x y (h : mate x = y) ↦ by
      subst h
      revert x
      decide
    refine ⟨F, (isStarFactor_one_iff (G := G) (F := F)).mpr ⟨hFG, fun v ↦ ?_⟩⟩
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    exact ⟨mate v, rfl, fun w (hw : mate v = w) ↦ hw.symm⟩
  have hlt_adj : (cliqueJoinIso 2 2 6).adjSpectralRadius < G.adjSpectralRadius := by
    simpa [G] using alphaSpectralRadius_two_two_six_lt_two_one_seven (α := 0) le_rfl
  have hlt_q : (cliqueJoinIso 2 2 6).signlessLapSpectralRadius < G.signlessLapSpectralRadius := by
    simpa [G] using alphaSpectralRadius_two_two_six_lt_two_one_seven (α := 1) zero_le_one
  have hniso : ¬ Nonempty (G ≃g cliqueJoinIso 2 2 6) := fun ⟨φ⟩ ↦
    hlt_adj.ne (by
      rw [← alphaSpectralRadius_zero, ← alphaSpectralRadius_zero]
      exact (Iso.alphaSpectralRadius_eq 0 φ).symm)
  have hnot_cov : ¬ HasStarFactorWithEdgeInK11OrK12 1 G := by
    classical
    intro hstar
    obtain ⟨_, hcov⟩ := (hasStarFactorWithEdgeInK11OrK12_iff_def 1 G).mp hstar
    obtain ⟨F, hF, hFadj, -⟩ := hcov (show G.Adj (.inl 0) (.inl 1) by decide)
    have h1 := (isStarFactor_one_iff.mp hF).2
    obtain ⟨w, hw⟩ := (F.degree_pos_iff_exists_adj _).mp
      (by rw [h1 (.inr (.inl 0))]; exact one_pos)
    have hwG : G.Adj (.inr (.inl 0)) w := (isStarFactor_one_iff.mp hF).1 hw
    rcases w with p | (q | y)
    · fin_cases p
      · obtain ⟨_, -, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (h1 (.inl 0)))
        have : (.inr (.inl 0) : V10) = .inl 1 :=
          (huniq _ hw.symm).trans (huniq _ hFadj).symm
        cases this
      · obtain ⟨_, -, huniq⟩ := (SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (h1 (.inl 1)))
        have : (.inr (.inl 0) : V10) = .inl 0 :=
          (huniq _ hw.symm).trans (huniq _ hFadj.symm).symm
        cases this
    · exact (cliqueJoinIso_adj_inr_inr_inl_inl 0 q hwG).elim
    · exact (cliqueJoinIso_adj_inr_inr_inl_inr 0 y hwG).elim
  rw [hsub6]
  refine ⟨hcard10, by decide, ?_, by decide, hno_iso, hex_fac, hlt_adj, hlt_q, hniso, hnot_cov⟩
  rw [hcard10]; norm_num

/-- Odd-order counterexample at $k = 1$ ($n = 9$): the complete graph $K_9$ has no isolated
vertices, satisfies $9 \ge \frac{3}{2}(1) + 7$ and $9 \ge 2(1) + 6$, strictly exceeds
$K_2 \vee (2 K_1 \cup K_5)$ in both $\rho$ and $q$, and is non-isomorphic to it, yet admits no
$S(1)$-factor at all because $9$ is odd. -/
theorem top_fin_nine_counterexample_at_k_eq_one :
    let G : SimpleGraph (Fin 9) := ⊤
    (3 : ℝ) / 2 * (1 : ℝ) + 7 ≤ (Fintype.card (Fin 9) : ℝ) ∧
    2 * 1 + 6 ≤ Fintype.card (Fin 9) ∧
    (∀ v : Fin 9, ∃ w : Fin 9, G.Adj v w) ∧
    (cliqueJoinIso 2 2 (Fintype.card (Fin 9) - 4)).adjSpectralRadius < G.adjSpectralRadius ∧
    (cliqueJoinIso 2 2 (Fintype.card (Fin 9) - 4)).signlessLapSpectralRadius <
      G.signlessLapSpectralRadius ∧
    ¬ Nonempty (G ≃g cliqueJoinIso 2 2 (Fintype.card (Fin 9) - 4)) ∧
    ¬ HasStarFactorWithEdgeInK11OrK12 1 G := by
  intro G
  have hno_iso : ∀ v : Fin 9, ∃ w : Fin 9, G.Adj v w := fun v ↦
    ⟨v + 1, by
      simp only [G, SimpleGraph.top_adj, ne_eq]
      intro h
      have := congrArg Fin.val h
      omega⟩
  obtain ⟨hlt_adj, hniso⟩ :=
    alphaSpectralRadius_cliqueJoinIso_two_two_lt_top_fin (α := 0) le_rfl (n := 9) (by decide)
  obtain ⟨hlt_q, -⟩ :=
    alphaSpectralRadius_cliqueJoinIso_two_two_lt_top_fin (α := 1) zero_le_one (n := 9) (by decide)
  rw [alphaSpectralRadius_zero, alphaSpectralRadius_zero] at hlt_adj
  rw [alphaSpectralRadius_one, alphaSpectralRadius_one] at hlt_q
  have hnot_star : ¬ HasStarFactorWithEdgeInK11OrK12 1 G := by
    classical
    intro hstar
    obtain ⟨⟨F, hF⟩, -⟩ := (hasStarFactorWithEdgeInK11OrK12_iff_def 1 G).mp hstar
    have hdeg1 := (isStarFactor_one_iff.mp hF).2
    have hsum := F.sum_degrees_eq_twice_card_edges
    have h9 : ∑ v : Fin 9, F.degree v = 9 := by simp [hdeg1]
    omega
  dsimp only [G] at hno_iso hnot_star ⊢
  rw [Fintype.card_fin]
  exact ⟨by norm_num, by decide, hno_iso, hlt_adj, hlt_q, hniso, hnot_star⟩

/-- Joint intended-domain non-vacuity witness on $K_{10}$ ($n = 10, k = 2$): all hypotheses of both
star-factor spectral theorems hold simultaneously with strict spectral inequalities, $K_{10}$ is
non-isomorphic to the extremal graph $K_2 \vee (2 K_1 \cup K_6)$, and $K_{10}$ possesses an
$S(2)$-factor covering any given edge in a $K_{1,1}$ or $K_{1,2}$ component. -/
theorem top_fin_ten_starFactor_witness :
    let G : SimpleGraph (Fin 10) := ⊤
    2 ≤ 2 ∧
    (3 : ℝ) / 2 * (2 : ℝ) + 7 ≤ (Fintype.card (Fin 10) : ℝ) ∧
    2 * 2 + 6 ≤ Fintype.card (Fin 10) ∧
    (∀ v : Fin 10, ∃ w : Fin 10, G.Adj v w) ∧
    (cliqueJoinIso 2 2 (Fintype.card (Fin 10) - 4)).adjSpectralRadius < G.adjSpectralRadius ∧
    (cliqueJoinIso 2 2 (Fintype.card (Fin 10) - 4)).signlessLapSpectralRadius <
      G.signlessLapSpectralRadius ∧
    ¬ Nonempty (G ≃g cliqueJoinIso 2 2 (Fintype.card (Fin 10) - 4)) ∧
    HasStarFactorWithEdgeInK11OrK12 2 G := by
  intro G
  have hno_iso : ∀ v : Fin 10, ∃ w : Fin 10, G.Adj v w := fun v ↦
    ⟨v + 1, by
      simp only [G, SimpleGraph.top_adj, ne_eq]
      intro h
      have := congrArg Fin.val h
      omega⟩
  obtain ⟨hlt_adj, hniso⟩ :=
    alphaSpectralRadius_cliqueJoinIso_two_two_lt_top_fin (α := 0) le_rfl (n := 10) (by decide)
  obtain ⟨hlt_q, -⟩ :=
    alphaSpectralRadius_cliqueJoinIso_two_two_lt_top_fin (α := 1) zero_le_one (n := 10) (by decide)
  rw [alphaSpectralRadius_zero, alphaSpectralRadius_zero] at hlt_adj
  rw [alphaSpectralRadius_one, alphaSpectralRadius_one] at hlt_q
  have hstar : HasStarFactorWithEdgeInK11OrK12 2 G := by
    have hcard : Fintype.card (Fin 10) - 4 = 6 := by decide
    refine (hasStarFactorWithEdgeInK11OrK12_or_iso_of_signlessLapSpectralRadius G (by decide)
      (by decide) hno_iso ?_).resolve_right ?_
    · rw [hcard]; exact hlt_q.le
    · rw [hcard]; exact hniso
  dsimp only [G] at hno_iso hstar ⊢
  rw [Fintype.card_fin]
  exact ⟨by decide, by norm_num, by decide, hno_iso, hlt_adj, hlt_q, hniso, hstar⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2401_12984
