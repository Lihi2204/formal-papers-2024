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

public import Papers.arxiv_2401_12984.MatchingCover
public import Papers.arxiv_2401_12984.ThreeBlockQuotients

/-!
# Spectral Radius and Signless Laplacian Conditions for Edge-Covering Matchings and $1$-Factors

This module formalizes the adjacency spectral radius and signless Laplacian spectral radius
sufficient conditions for a finite simple graph to possess a matching of size $(n - k)/2$ (and, at
$k = 0$, a $1$-factor) containing any given edge, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2401_12984.adjSpectralRadius_cliqueJoinIso_lt_of_two_lt` and
  `Papers.arxiv_2401_12984.adjSpectralRadius_cliqueJoinIso_le_two_and_eq_iff`: unique
  maximization of $\rho(K_s \vee ((s + k - 1) K_1 \cup K_{n - 2s - k + 1}))$ at $s = 2$ for
  $n \ge \max\{5k + 6, 2s + k\}$.
- `Papers.arxiv_2401_12984.not_hasMatchingContainingEveryEdge_cliqueJoinIso` and
  `Papers.arxiv_2401_12984.not_hasOneFactorContainingEveryEdge_cliqueJoinIso`: sharpness showing
  that the extremal join graph $K_2 \vee ((k + 1) K_1 \cup K_{n - k - 3})$ fails to have a
  matching of size $(n - k)/2$ (respectively, a $1$-factor at $k = 0$) containing its outer $K_2$
  edge.
- `Papers.arxiv_2401_12984.hasMatchingContainingEveryEdge_or_iso_of_adjSpectralRadius`: adjacency
  spectral radius sufficient condition for matchings of size $(n - k)/2$ containing any given edge
  when $n \ge 5k + 6$ and $n \equiv k \pmod 2$.
- `Papers.arxiv_2401_12984.hasOneFactorContainingEveryEdge_or_iso_of_adjSpectralRadius`:
  adjacency spectral radius sufficient condition for $1$-factors containing any given edge when
  $n \ge 6$ is even.
- `Papers.arxiv_2401_12984.signlessLapSpectralRadius_cliqueJoinIso_lt_of_two_lt` and
  `Papers.arxiv_2401_12984.signlessLapSpectralRadius_cliqueJoinIso_le_two_and_eq_iff`: unique
  maximization of $q(K_s \vee ((s + k - 1) K_1 \cup K_{n - 2s - k + 1}))$ at $s = 2$ for
  $n \ge \max\{5k + 7, 2s + k\}$.
- `Papers.arxiv_2401_12984.hasMatchingContainingEveryEdge_or_iso_of_signlessLapSpectralRadius`:
  signless Laplacian spectral radius sufficient condition for matchings of size $(n - k)/2$
  containing any given edge when $n \ge 5k + 7$ and $n \equiv k \pmod 2$.
- `Papers.arxiv_2401_12984.hasOneFactorContainingEveryEdge_or_iso_of_signlessLapSpectralRadius`:
  signless Laplacian spectral radius sufficient condition for $1$-factors containing any given edge
  when $n \ge 7$ is even.
- `Papers.arxiv_2401_12984.top_fin_eight_oneFactor_witness` and
  `Papers.arxiv_2401_12984.top_fin_thirteen_matching_witness`: concrete non-vacuity witnesses on
  $K_8$ ($n = 8, k = 0$) and $K_{13}$ ($n = 13, k = 1$).

## Source correspondence

Corresponds to `main.tex` (Jin Cai and Bo Zhou,
`arXiv:2401.12984v1`), Section 1 (lines 58–65) and Section 3 (lines 173–435):
- Lemma 3.2 (`\label{h1}`, lines 175–177): `adjSpectralRadius_cliqueJoinIso_lt_of_two_lt` and
  `adjSpectralRadius_cliqueJoinIso_le_two_and_eq_iff`.
- Theorem 1.1 (`\label{Cai1}`, lines 58–60):
  `hasMatchingContainingEveryEdge_or_iso_of_adjSpectralRadius` (with extremal-graph sharpness
  `not_hasMatchingContainingEveryEdge_cliqueJoinIso`).
- Corollary 3.1 (`\label{c1}`, lines 299–300):
  `hasOneFactorContainingEveryEdge_or_iso_of_adjSpectralRadius`.
- Lemma 3.3 (`\label{h2}`, lines 309–311): `signlessLapSpectralRadius_cliqueJoinIso_lt_of_two_lt`
  and `signlessLapSpectralRadius_cliqueJoinIso_le_two_and_eq_iff`.
- Theorem 1.2 (`\label{Cai2}`, lines 62–64):
  `hasMatchingContainingEveryEdge_or_iso_of_signlessLapSpectralRadius`.
- Corollary 3.2 (`\label{c1}`, lines 433–434):
  `hasOneFactorContainingEveryEdge_or_iso_of_signlessLapSpectralRadius`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_12984

/-! ### Internal Structural and Spectral Helpers -/

section Helpers

/-- Canonical graph isomorphism between `cliqueJoinIso` carriers with equal parameters. -/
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

private def indepToCliqueInnerEquiv (a b : ℕ) :
    (Fin (a + 2) ⊕ Fin b) ≃ (Fin a ⊕ Fin (b + 2)) where
  toFun
    | .inl j =>
      if h : j.1 < a then .inl ⟨j.1, h⟩
      else .inr ⟨b + (j.1 - a), by omega⟩
    | .inr w => .inr ⟨w.1, by omega⟩
  invFun
    | .inl j => .inl ⟨j.1, by omega⟩
    | .inr w =>
      if h : w.1 < b then .inr ⟨w.1, h⟩
      else .inl ⟨a + (w.1 - b), by omega⟩
  left_inv := by
    rintro (j | w)
    · by_cases h : j.1 < a
      · simp [h]
      · have hnot : ¬ b + (j.1 - a) < b := by omega
        simp only [h, ↓reduceDIte, hnot]
        exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · simp [w.2]
  right_inv := by
    rintro (j | w)
    · simp [j.2]
    · by_cases h : w.1 < b
      · simp [h]
      · have hnot : ¬ a + (w.1 - b) < a := by omega
        simp only [h, ↓reduceDIte, hnot]
        exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

/-- For `2 ≤ s`, `indepJoinIso s (a + 2) b` embeds as a strict spanning subgraph into
`cliqueJoinIso s a (b + 2)`, strictly increasing `alphaSpectralRadius α` (`0 ≤ α`). -/
private lemma alphaSpectralRadius_indepJoinIso_lt_cliqueJoinIso_shift {α : ℝ} (hα : 0 ≤ α)
    {s a b : ℕ} (hs : 2 ≤ s) :
    alphaSpectralRadius α (indepJoinIso s (a + 2) b) <
      alphaSpectralRadius α (cliqueJoinIso s a (b + 2)) := by
  let e := (Equiv.refl (Fin s)).sumCongr (indepToCliqueInnerEquiv a b)
  let Hsup := (cliqueJoinIso s a (b + 2)).comap e
  have hiso : Hsup ≃g cliqueJoinIso s a (b + 2) := { e with map_rel_iff' := Iff.rfl }
  have hle : indepJoinIso s (a + 2) b ≤ Hsup := by
    rintro (p | (j | u)) (q | (k | v)) hadj
    · simp at hadj
    · trivial
    · trivial
    · trivial
    · simp at hadj
    · simp at hadj
    · trivial
    · simp at hadj
    · simp only [indepJoinIso_adj_inr_inr_inr_inr] at hadj
      change (cliqueJoinIso s a (b + 2)).Adj
        (.inr (.inr ⟨u.1, _⟩)) (.inr (.inr ⟨v.1, _⟩))
      simp [Fin.val_ne_of_ne hadj]
  have hlt : indepJoinIso s (a + 2) b < Hsup := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj : Hsup.Adj (.inl ⟨0, by omega⟩) (.inl ⟨1, hs⟩) := by
      change (cliqueJoinIso s a (b + 2)).Adj (.inl ⟨0, by omega⟩) (.inl ⟨1, hs⟩)
      simp
    rw [← heq] at hadj
    exact indepJoinIso_adj_inl_inl _ _ hadj
  have hconn : Hsup.Connected :=
    hiso.symm.connected_iff.mp (connected_cliqueJoinIso (by omega : 1 ≤ s))
  exact (alphaSpectralRadius_lt_of_lt_right hα hconn hlt).trans_eq
    (Iso.alphaSpectralRadius_eq α hiso)

/-- Unified `α`-spectral majorization argument for edge-covering matchings (`0 ≤ α`). -/
private lemma hasMatchingContainingEveryEdge_or_iso_of_alphaSpectralRadius {V : Type*} [Fintype V]
    {α : ℝ} (hα : 0 ≤ α) (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : 5 * k + 6 ≤ Fintype.card V) (hmod : Fintype.card V ≡ k [MOD 2])
    (hmax : ∀ ⦃s : ℕ⦄, 2 < s → 2 * s + k ≤ Fintype.card V →
      alphaSpectralRadius α
        (cliqueJoinIso s (s + k - 1) (Fintype.card V - 2 * s - k + 1)) <
      alphaSpectralRadius α
        (cliqueJoinIso 2 (k + 1) (Fintype.card V - k - 3)))
    (hρ : alphaSpectralRadius α (cliqueJoinIso 2 (k + 1) (Fintype.card V - k - 3)) ≤
      alphaSpectralRadius α G) :
    HasMatchingContainingEveryEdge G ((Fintype.card V - k) / 2) ∨
      Nonempty (G ≃g cliqueJoinIso 2 (k + 1) (Fintype.card V - k - 3)) := by
  by_cases hMatch : HasMatchingContainingEveryEdge G ((Fintype.card V - k) / 2)
  · exact Or.inl hMatch
  · refine Or.inr ?_
    set n := Fintype.card V
    have hk_lt : k < n := by omega
    obtain ⟨S, -, hsum_le, -, hcases, -, -⟩ :=
      exists_violator_of_not_hasMatchingContainingEveryEdge G hk_lt hmod hMatch
    set s := S.card with hs_def
    rcases hcases with ⟨⟨u, huS, v, hvS, huv⟩, hge⟩ | ⟨hindep, hge2⟩
    · -- Case 1: `G[S]` contains an edge, so `2 ≤ s` and `s + k ≤ oddCompCount G S`.
      have hs2 : 2 ≤ s := Finset.one_lt_card.mpr ⟨u, huS, v, hvS, G.ne_of_adj huv⟩
      have h2sk : 2 * s + k ≤ n := by omega
      obtain ⟨m, C, hC_disjS, hC_pair, hC_union, hC_noadj, hm_card, hm_pos, -, hm_sum⟩ :=
        exists_coalesced_partition_of_le_oddCompCount G S (r := s + k) (by omega) hge
      have hcov : ∀ w : V, w ∈ S ∨ ∃ i, w ∈ C i := fun w ↦ by
        by_cases hw : w ∈ S
        · exact Or.inl hw
        · have hwC : w ∈ ⋃ i, (C i : Set V) := hC_union.symm ▸ hw
          obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hwC
          exact Or.inr ⟨i, hwi⟩
      obtain ⟨hle_join, heq_join⟩ := alphaSpectralRadius_le_joinCliqueUnion_of_partition hα G
        hs_def.symm hm_card (fun i ↦ (hC_disjS i).symm) hC_pair hcov hC_noadj
      have hle_iso := alphaSpectralRadius_joinCliqueUnion_le_cliqueJoinIso hα
        (by omega : 1 ≤ s) (by omega : 2 ≤ s + k) hm_pos hm_sum
      have hb_eq : n - S.card - (s + k - 1) = n - 2 * s - k + 1 := by omega
      have hcongr_s : alphaSpectralRadius α
          (cliqueJoinIso s (s + k - 1) (n - S.card - (s + k - 1))) =
          alphaSpectralRadius α (cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)) :=
        alphaSpectralRadius_cliqueJoinIso_congr α rfl rfl hb_eq
      rcases hs2.eq_or_lt with hs_eq | hs_gt
      · have hs2' : s = 2 := hs_eq.symm
        have ha2 : s + k - 1 = k + 1 := by omega
        have hb2 : n - S.card - (s + k - 1) = n - k - 3 := by omega
        have hcongr2 := alphaSpectralRadius_cliqueJoinIso_congr α hs2' ha2 hb2
        have heq1 : alphaSpectralRadius α G =
            alphaSpectralRadius α (joinCliqueUnion s (s + k) m) := by
          linarith
        have heq2 : alphaSpectralRadius α (joinCliqueUnion s (s + k) m) =
            alphaSpectralRadius α (cliqueJoinIso s (s + k - 1) (n - S.card - (s + k - 1))) := by
          linarith
        obtain ⟨e₁⟩ := (heq_join (by omega)).mp heq1
        obtain ⟨e₂⟩ := (alphaSpectralRadius_joinCliqueUnion_eq_cliqueJoinIso_iff_iso hα
          (by omega : 1 ≤ s) (by omega : 2 ≤ s + k) hm_pos hm_sum).mp heq2
        exact ⟨e₁.trans (e₂.trans (cliqueJoinIsoCongr hs2' ha2 hb2))⟩
      · have hlt_max := hmax hs_gt h2sk
        exfalso
        linarith
    · -- Case 2: `S` is an independent set and `s + k + 2 ≤ oddCompCount G S`.
      exfalso
      obtain ⟨m, C, hC_disjS, hC_pair, hC_union, hC_noadj, hm_card, hm_pos, -, hm_sum⟩ :=
        exists_coalesced_partition_of_le_oddCompCount G S (r := s + k + 2) (by omega) hge2
      have hcov : ∀ w : V, w ∈ S ∨ ∃ i, w ∈ C i := fun w ↦ by
        by_cases hw : w ∈ S
        · exact Or.inl hw
        · have hwC : w ∈ ⋃ i, (C i : Set V) := hC_union.symm ▸ hw
          obtain ⟨i, hwi⟩ := Set.mem_iUnion.mp hwC
          exact Or.inr ⟨i, hwi⟩
      rcases s with _ | _ | s'
      · -- Subcase `s = 0`
        have hm_ub : ∀ i : Fin (0 + k + 2), m i ≤ n - k - 1 := fun i ↦ by
          have hsplit := (Finset.add_sum_erase Finset.univ m (Finset.mem_univ i)).symm
          have herase_ge : k + 1 ≤ ∑ j ∈ Finset.univ.erase i, m j := by
            calc k + 1
                = ∑ _j ∈ Finset.univ.erase i, 1 := by simp [Finset.card_erase_of_mem]
              _ ≤ ∑ j ∈ Finset.univ.erase i, m j := Finset.sum_le_sum fun j _ ↦ hm_pos j
          omega
        obtain ⟨hle_join, -⟩ := alphaSpectralRadius_le_joinIndepUnion_of_partition hα G
          hs_def.symm hindep hm_card (fun i ↦ (hC_disjS i).symm) hC_pair hcov hC_noadj
        have hle_deg := alphaSpectralRadius_joinIndepUnion_zero_le hα hm_ub
        have hlt_H2 := lt_alphaSpectralRadius_cliqueJoinIso hα (s := 2) (a := k + 1)
          (b := n - k - 3) (by decide) (by omega)
        have hcast1 : ((n - k - 1 - 1 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 2 := by
          have : n - k - 1 - 1 = n - (k + 2) := by omega
          rw [this, Nat.cast_sub (by omega : k + 2 ≤ n), Nat.cast_add, Nat.cast_ofNat]
          ring
        have hcast2 : (2 : ℝ) + ((n - k - 3 : ℕ) : ℝ) - 1 = (n : ℝ) - (k : ℝ) - 2 := by
          have : n - k - 3 = n - (k + 3) := by omega
          rw [this, Nat.cast_sub (by omega : k + 3 ≤ n), Nat.cast_add, Nat.cast_ofNat]
          ring
        rw [hcast1] at hle_deg
        rw [Nat.cast_ofNat, hcast2] at hlt_H2
        linarith
      · -- Subcase `s = 1`
        obtain ⟨hle_join, -⟩ := alphaSpectralRadius_le_joinCliqueUnion_of_partition hα G
          hs_def.symm hm_card (fun i ↦ (hC_disjS i).symm) hC_pair hcov hC_noadj
        have hle_iso := alphaSpectralRadius_joinCliqueUnion_le_cliqueJoinIso hα
          (by decide : 1 ≤ 1) (by omega : 2 ≤ 0 + 1 + k + 2) hm_pos hm_sum
        have hcongr1 : alphaSpectralRadius α
            (cliqueJoinIso 1 (0 + 1 + k + 2 - 1) (n - S.card - (0 + 1 + k + 2 - 1))) =
            alphaSpectralRadius α (cliqueJoinIso 1 ((k + 1) + 1) (n - k - 3)) :=
          alphaSpectralRadius_cliqueJoinIso_congr α rfl (by omega) (by omega)
        have hlt12 := alphaSpectralRadius_cliqueJoinIso_one_lt_two hα
          (a := k + 1) (b := n - k - 3) (by omega)
        linarith
      · -- Subcase `2 ≤ s` (`s = s' + 2`)
        let s₀ := s' + 2
        have hs₀2 : 2 ≤ s₀ := by omega
        have h2s₀k : 2 * s₀ + k + 2 ≤ n := by omega
        obtain ⟨hle_join, -⟩ := alphaSpectralRadius_le_joinIndepUnion_of_partition hα G
          (hs_def.symm : S.card = s₀) hindep hm_card (fun i ↦ (hC_disjS i).symm)
          hC_pair hcov hC_noadj
        have hle_iso := alphaSpectralRadius_joinIndepUnion_le_indepJoinIso hα
          (by omega : 1 ≤ s₀) (by omega : 2 ≤ s₀ + k + 2) hm_pos hm_sum
        have hcongr_ind : alphaSpectralRadius α
            (indepJoinIso s₀ (s₀ + k + 2 - 1) (n - S.card - (s₀ + k + 2 - 1))) =
            alphaSpectralRadius α
              (indepJoinIso s₀ ((s₀ + k - 1) + 2) (n - 2 * s₀ - k - 1)) :=
          alphaSpectralRadius_indepJoinIso_congr α rfl (by omega) (by omega)
        have hlt_shift := alphaSpectralRadius_indepJoinIso_lt_cliqueJoinIso_shift hα
          (s := s₀) (a := s₀ + k - 1) (b := n - 2 * s₀ - k - 1) hs₀2
        have hcongr_cl : alphaSpectralRadius α
            (cliqueJoinIso s₀ (s₀ + k - 1) ((n - 2 * s₀ - k - 1) + 2)) =
            alphaSpectralRadius α (cliqueJoinIso s₀ (s₀ + k - 1) (n - 2 * s₀ - k + 1)) :=
          alphaSpectralRadius_cliqueJoinIso_congr α rfl rfl (by omega)
        have hle_H2 : alphaSpectralRadius α
            (cliqueJoinIso s₀ (s₀ + k - 1) (n - 2 * s₀ - k + 1)) ≤
            alphaSpectralRadius α (cliqueJoinIso 2 (k + 1) (n - k - 3)) := by
          rcases hs₀2.eq_or_lt with hs_eq | hs_gt
          · exact (alphaSpectralRadius_cliqueJoinIso_congr α hs_eq.symm
              (by omega) (by omega)).le
          · exact (hmax hs_gt (by omega)).le
        linarith

end Helpers

/-! ### Extremal-Graph Sharpness -/

section Sharpness

/-- For `5 * k + 6 ≤ n` and `n ≡ k [MOD 2]`, the extremal graph
`cliqueJoinIso 2 (k + 1) (n - k - 3)` (`K_2 ∨ ((k + 1) K_1 ∪ K_{n - k - 3})`) does not have a
matching of size `(n - k) / 2` containing every edge (specifically failing on the outer `K_2`
edge). -/
theorem not_hasMatchingContainingEveryEdge_cliqueJoinIso {n k : ℕ} (hn : 5 * k + 6 ≤ n)
    (hmod : n ≡ k [MOD 2]) :
    ¬ HasMatchingContainingEveryEdge (cliqueJoinIso 2 (k + 1) (n - k - 3)) ((n - k) / 2) := by
  let H := cliqueJoinIso 2 (k + 1) (n - k - 3)
  let W := Fin 2 ⊕ (Fin (k + 1) ⊕ Fin (n - k - 3))
  have hWcard : Fintype.card W = n := by
    rw [card_cliqueJoinIso_verts]
    omega
  intro hMatch
  have hk_lt : k < Fintype.card W := by omega
  have hmodW : k ≡ Fintype.card W [MOD 2] := hWcard.symm ▸ hmod.symm
  rw [show (n - k) / 2 = (Fintype.card W - k) / 2 by rw [hWcard]] at hMatch
  have hcond := (hasMatchingContainingEveryEdge_iff H hk_lt hmodW).mp hMatch
  let S : Finset W := {.inl 0, .inl 1}
  have hne01 : (Sum.inl 0 : W) ≠ .inl 1 := Sum.inl_injective.ne (by decide)
  have hScard : S.card = 2 := Finset.card_pair hne01
  have hSsub : S ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ S, fun heq ↦ ?_⟩
    have hcard_eq := congrArg Finset.card heq
    rw [hScard, Finset.card_univ, hWcard] at hcard_eq
    omega
  obtain ⟨hle, hindep_imp⟩ := hcond S hSsub
  -- Each of the `k + 1` inner isolated vertices forms a singleton odd component of `H - S`.
  let Hdel := ((⊤ : H.Subgraph).deleteVerts (S : Set W)).coe
  let vIso : Fin (k + 1) → ((⊤ : H.Subgraph).deleteVerts (S : Set W)).verts :=
    fun j ↦ ⟨.inr (.inl j), ⟨Set.mem_univ _, by simp [S]⟩⟩
  have hsupp_eq : ∀ j : Fin (k + 1),
      (Hdel.connectedComponentMk (vIso j)).supp = {vIso j} := fun j ↦ by
    ext y
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, Set.mem_singleton_iff]
    constructor
    · intro hr
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hr.symm
      cases w with
      | nil => rfl
      | @cons _ z _ hadj _ =>
        exfalso
        rcases z with ⟨p | (l | u), hz⟩
        · fin_cases p <;> exact hz.2 (by simp [S])
        · exact cliqueJoinIso_adj_inr_inr_inl_inl (s := 2) (b := n - k - 3) j l hadj.2.2
        · exact cliqueJoinIso_adj_inr_inr_inl_inr (s := 2) j u hadj.2.2
    · rintro rfl
      rfl
  have hodd_iso : ∀ j : Fin (k + 1),
      (Hdel.connectedComponentMk (vIso j)) ∈ Hdel.oddComponents := fun j ↦ by
    change Odd (Hdel.connectedComponentMk (vIso j)).supp.ncard
    rw [hsupp_eq j, Set.ncard_singleton]
    exact odd_one
  let fIso : Fin (k + 1) → Hdel.oddComponents :=
    fun j ↦ ⟨Hdel.connectedComponentMk (vIso j), hodd_iso j⟩
  have hf_inj : Function.Injective fIso := fun i j hij ↦ by
    have hmem : vIso i ∈ (Hdel.connectedComponentMk (vIso j)).supp := by
      have h1 : Hdel.connectedComponentMk (vIso i) = Hdel.connectedComponentMk (vIso j) :=
        congrArg Subtype.val hij
      rw [← h1, hsupp_eq i]
      exact Set.mem_singleton _
    rw [hsupp_eq j, Set.mem_singleton_iff] at hmem
    exact Sum.inl.inj (Sum.inr.inj (congrArg Subtype.val hmem))
  have hge_k1 : k + 1 ≤ oddCompCount H S := by
    rw [oddCompCount_def, ← Nat.card_coe_set_eq]
    calc k + 1
        = Nat.card (Fin (k + 1)) := by simp
      _ ≤ Nat.card Hdel.oddComponents := Nat.card_le_card_of_injective fIso hf_inj
  have hpar := oddCompCount_modEq_add H S hmodW.symm
  rw [Nat.ModEq, hScard] at hpar
  rw [hScard] at hle
  have heq_occ : oddCompCount H S = S.card + k := by omega
  have hindep := hindep_imp heq_occ
  have hadj01 : H.Adj (.inl 0) (.inl 1) := by simp [H]
  exact hindep (by simp [S]) (by simp [S]) hne01 hadj01

/-- For even `n ≥ 6`, the extremal graph `cliqueJoinIso 2 1 (n - 3)` (`K_2 ∨ (K_1 ∪ K_{n - 3})`)
does not have a $1$-factor containing every edge. -/
theorem not_hasOneFactorContainingEveryEdge_cliqueJoinIso {n : ℕ} (hn : 6 ≤ n)
    (hmod : n ≡ 0 [MOD 2]) :
    ¬ HasOneFactorContainingEveryEdge (cliqueJoinIso 2 1 (n - 3)) := by
  have hcard : Fintype.card (Fin 2 ⊕ (Fin 1 ⊕ Fin (n - 3))) = n := by
    rw [card_cliqueJoinIso_verts]
    omega
  have hEven : Even (Fintype.card (Fin 2 ⊕ (Fin 1 ⊕ Fin (n - 3)))) := by
    rw [hcard, Nat.even_iff]
    exact hmod
  rw [hasOneFactorContainingEveryEdge_iff_hasMatchingContainingEveryEdge hEven, hcard]
  exact not_hasMatchingContainingEveryEdge_cliqueJoinIso (k := 0) hn hmod

end Sharpness

/-! ### Adjacency Spectral Radius Conditions -/

section AdjacencySpectralRadius

/-- For `max (5 * k + 6) (2 * s + k) ≤ n` and `2 < s`, the adjacency spectral radius of
`cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)` (`K_s ∨ ((s + k - 1) K_1 ∪ K_{n - 2s - k + 1})`)
is strictly smaller than that of `cliqueJoinIso 2 (k + 1) (n - k - 3)`. -/
theorem adjSpectralRadius_cliqueJoinIso_lt_of_two_lt {n s k : ℕ}
    (hn : max (5 * k + 6) (2 * s + k) ≤ n) (hs : 2 < s) :
    (cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)).adjSpectralRadius <
      (cliqueJoinIso 2 (k + 1) (n - k - 3)).adjSpectralRadius := by
  have hn5 : 5 * k + 6 ≤ n := le_of_max_le_left hn
  have hns : 2 * s + k ≤ n := le_of_max_le_right hn
  let P := (cliqueJoinAdjQuotient s (s + k - 1) (n - 2 * s - k + 1)).charpoly
  let Q := (cliqueJoinAdjQuotient 2 (k + 1) (n - k - 3)).charpoly
  have hrP := isGreatest_charpoly_cliqueJoinAdjQuotient
    (s := s) (a := s + k - 1) (b := n - 2 * s - k + 1) (by omega) (by omega) (by omega)
  have hrQ := isGreatest_charpoly_cliqueJoinAdjQuotient
    (s := 2) (a := k + 1) (b := n - k - 3) (by decide) (by omega) (by omega)
  let rQ := (cliqueJoinIso 2 (k + 1) (n - k - 3)).adjSpectralRadius
  have hrQ_gt : (n : ℝ) - (k : ℝ) - 2 < rQ := by
    have hlt := lt_adjSpectralRadius_cliqueJoinIso
      (s := 2) (a := k + 1) (b := n - k - 3) (by decide) (by omega)
    have hcast : ((n - k - 3 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 3 := by
      have : n - k - 3 = n - (k + 3) := by omega
      rw [this, Nat.cast_sub (by omega : k + 3 ≤ n), Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hcast, Nat.cast_ofNat] at hlt
    linarith
  refine lt_of_monic_isGreatest_isRoot_of_eval_lt (Matrix.charpoly_monic _) hrP hrQ le_rfl
    fun x hx ↦ ?_
  have hx_gt : (n : ℝ) - (k : ℝ) - 2 < x := hrQ_gt.trans_le hx
  have ha_s : ((s + k - 1 : ℕ) : ℝ) = (s : ℝ) + (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s + k), Nat.cast_add, Nat.cast_one]
  have hb_s : ((n - 2 * s - k + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (s : ℝ) - (k : ℝ) + 1 := by
    have : n - 2 * s - k = n - (2 * s + k) := by omega
    rw [Nat.cast_add, this, Nat.cast_sub hns, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    ring
  have hb_2 : ((n - k - 3 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 3 := by
    have : n - k - 3 = n - (k + 3) := by omega
    rw [this, Nat.cast_sub (by omega : k + 3 ≤ n), Nat.cast_add, Nat.cast_ofNat]
    ring
  have hdiff : 2 * (P.eval x - Q.eval x) =
      ((s : ℝ) - 2) *
        (2 * (x - ((n : ℝ) - (k : ℝ) - 2)) ^ 2 +
          2 * (2 * (n : ℝ) - 3 * (k : ℝ) - 4 - (s : ℝ)) * (x - ((n : ℝ) - (k : ℝ) - 2)) +
          ((n : ℝ) - 2 * (s : ℝ) - (k : ℝ)) * ((n : ℝ) + 2 * (s : ℝ) + (k : ℝ)) +
          ((n : ℝ) - 5 * (k : ℝ) - 6) * ((n : ℝ) + (k : ℝ)) +
          8 * (k : ℝ) ^ 2 + 8 * (k : ℝ)) := by
    dsimp only [P, Q]
    rw [eval_charpoly_cliqueJoinAdjQuotient, eval_charpoly_cliqueJoinAdjQuotient,
      ha_s, hb_s, hb_2, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hs_real : (2 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hn5_real : 5 * (k : ℝ) + 6 ≤ (n : ℝ) := by exact_mod_cast hn5
  have hns_real : 2 * (s : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hns
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpos_inner : 0 <
      2 * (x - ((n : ℝ) - (k : ℝ) - 2)) ^ 2 +
        2 * (2 * (n : ℝ) - 3 * (k : ℝ) - 4 - (s : ℝ)) * (x - ((n : ℝ) - (k : ℝ) - 2)) +
        ((n : ℝ) - 2 * (s : ℝ) - (k : ℝ)) * ((n : ℝ) + 2 * (s : ℝ) + (k : ℝ)) +
        ((n : ℝ) - 5 * (k : ℝ) - 6) * ((n : ℝ) + (k : ℝ)) +
        8 * (k : ℝ) ^ 2 + 8 * (k : ℝ) := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx_gt)]
  have hprod_pos : 0 < 2 * (P.eval x - Q.eval x) := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hs_real) hpos_inner
  linarith

/-- For `max (5 * k + 6) (2 * s + k) ≤ n` and `2 ≤ s`, the adjacency spectral radius of
`cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)` is at most that of
`cliqueJoinIso 2 (k + 1) (n - k - 3)`, with equality if and only if `s = 2`. -/
theorem adjSpectralRadius_cliqueJoinIso_le_two_and_eq_iff {n s k : ℕ}
    (hn : max (5 * k + 6) (2 * s + k) ≤ n) (hs : 2 ≤ s) :
    (cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)).adjSpectralRadius ≤
      (cliqueJoinIso 2 (k + 1) (n - k - 3)).adjSpectralRadius ∧
    ((cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)).adjSpectralRadius =
      (cliqueJoinIso 2 (k + 1) (n - k - 3)).adjSpectralRadius ↔ s = 2) := by
  rcases hs.eq_or_lt with hs_eq | hs_gt
  · subst hs_eq
    have heq : (cliqueJoinIso 2 (2 + k - 1) (n - 2 * 2 - k + 1)).adjSpectralRadius =
        (cliqueJoinIso 2 (k + 1) (n - k - 3)).adjSpectralRadius := by
      rw [← alphaSpectralRadius_zero, ← alphaSpectralRadius_zero]
      exact alphaSpectralRadius_cliqueJoinIso_congr 0 rfl (by omega) (by omega)
    exact ⟨heq.le, ⟨fun _ ↦ rfl, fun _ ↦ heq⟩⟩
  · have hlt := adjSpectralRadius_cliqueJoinIso_lt_of_two_lt hn hs_gt
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h2 ↦ absurd h2 (by omega)⟩⟩

/-- Adjacency spectral radius sufficient condition for matchings of size `(n - k) / 2` containing
any given edge: if `5 * k + 6 ≤ |V|`, `|V| ≡ k [MOD 2]`, and
`ρ(K_2 ∨ ((k + 1) K_1 ∪ K_{|V| - k - 3})) ≤ ρ(G)`, then `G` has a matching of size
`(|V| - k) / 2` containing any given edge unless `G ≃g K_2 ∨ ((k + 1) K_1 ∪ K_{|V| - k - 3})`. -/
theorem hasMatchingContainingEveryEdge_or_iso_of_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hn : 5 * k + 6 ≤ Fintype.card V)
    (hmod : Fintype.card V ≡ k [MOD 2])
    (hρ : (cliqueJoinIso 2 (k + 1) (Fintype.card V - k - 3)).adjSpectralRadius ≤
      G.adjSpectralRadius) :
    HasMatchingContainingEveryEdge G ((Fintype.card V - k) / 2) ∨
      Nonempty (G ≃g cliqueJoinIso 2 (k + 1) (Fintype.card V - k - 3)) := by
  refine hasMatchingContainingEveryEdge_or_iso_of_alphaSpectralRadius (α := 0) le_rfl G hn hmod
    (fun s hs h2sk ↦ ?_) (by simpa using hρ)
  simpa using adjSpectralRadius_cliqueJoinIso_lt_of_two_lt (max_le hn h2sk) hs

/-- Adjacency spectral radius sufficient condition for $1$-factors containing any given edge: if
`|V| ≥ 6` is even and `ρ(K_2 ∨ (K_1 ∪ K_{|V| - 3})) ≤ ρ(G)`, then `G` has a $1$-factor containing
any given edge unless `G ≃g K_2 ∨ (K_1 ∪ K_{|V| - 3})`. -/
theorem hasOneFactorContainingEveryEdge_or_iso_of_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 6 ≤ Fintype.card V)
    (hmod : Fintype.card V ≡ 0 [MOD 2])
    (hρ : (cliqueJoinIso 2 1 (Fintype.card V - 3)).adjSpectralRadius ≤ G.adjSpectralRadius) :
    HasOneFactorContainingEveryEdge G ∨
      Nonempty (G ≃g cliqueJoinIso 2 1 (Fintype.card V - 3)) := by
  have hEven : Even (Fintype.card V) := Nat.even_iff.mpr hmod
  rw [hasOneFactorContainingEveryEdge_iff_hasMatchingContainingEveryEdge hEven]
  exact hasMatchingContainingEveryEdge_or_iso_of_adjSpectralRadius G (k := 0) hn hmod hρ

end AdjacencySpectralRadius

/-! ### Signless Laplacian Spectral Radius Conditions -/

section SignlessLaplacianSpectralRadius

/-- For `max (5 * k + 7) (2 * s + k) ≤ n` and `2 < s`, the signless Laplacian spectral radius of
`cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)` (`K_s ∨ ((s + k - 1) K_1 ∪ K_{n - 2s - k + 1})`)
is strictly smaller than that of `cliqueJoinIso 2 (k + 1) (n - k - 3)`. -/
theorem signlessLapSpectralRadius_cliqueJoinIso_lt_of_two_lt {n s k : ℕ}
    (hn : max (5 * k + 7) (2 * s + k) ≤ n) (hs : 2 < s) :
    (cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)).signlessLapSpectralRadius <
      (cliqueJoinIso 2 (k + 1) (n - k - 3)).signlessLapSpectralRadius := by
  have hn5 : 5 * k + 7 ≤ n := le_of_max_le_left hn
  have hns : 2 * s + k ≤ n := le_of_max_le_right hn
  let P := (cliqueJoinSignlessQuotient s (s + k - 1) (n - 2 * s - k + 1)).charpoly
  let Q := (cliqueJoinSignlessQuotient 2 (k + 1) (n - k - 3)).charpoly
  have hrP := isGreatest_charpoly_cliqueJoinSignlessQuotient
    (s := s) (a := s + k - 1) (b := n - 2 * s - k + 1) (by omega) (by omega) (by omega)
  have hrQ := isGreatest_charpoly_cliqueJoinSignlessQuotient
    (s := 2) (a := k + 1) (b := n - k - 3) (by decide) (by omega) (by omega)
  let qQ := (cliqueJoinIso 2 (k + 1) (n - k - 3)).signlessLapSpectralRadius
  have hqQ_gt : 2 * (n : ℝ) - 2 * (k : ℝ) - 4 < qQ := by
    have hlt := lt_signlessLapSpectralRadius_cliqueJoinIso
      (s := 2) (a := k + 1) (b := n - k - 3) (by decide) (by omega)
    have hcast : ((n - k - 3 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 3 := by
      have : n - k - 3 = n - (k + 3) := by omega
      rw [this, Nat.cast_sub (by omega : k + 3 ≤ n), Nat.cast_add, Nat.cast_ofNat]
      ring
    rw [hcast, Nat.cast_ofNat] at hlt
    linarith
  refine lt_of_monic_isGreatest_isRoot_of_eval_lt (Matrix.charpoly_monic _) hrP hrQ le_rfl
    fun x hx ↦ ?_
  have hx_gt : 2 * (n : ℝ) - 2 * (k : ℝ) - 4 < x := hqQ_gt.trans_le hx
  have ha_s : ((s + k - 1 : ℕ) : ℝ) = (s : ℝ) + (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ s + k), Nat.cast_add, Nat.cast_one]
  have hb_s : ((n - 2 * s - k + 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (s : ℝ) - (k : ℝ) + 1 := by
    have : n - 2 * s - k = n - (2 * s + k) := by omega
    rw [Nat.cast_add, this, Nat.cast_sub hns, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    ring
  have hb_2 : ((n - k - 3 : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - 3 := by
    have : n - k - 3 = n - (k + 3) := by omega
    rw [this, Nat.cast_sub (by omega : k + 3 ≤ n), Nat.cast_add, Nat.cast_ofNat]
    ring
  have hdiff : 2 * (P.eval x - Q.eval x) =
      ((s : ℝ) - 2) *
        (2 * (x - (2 * (n : ℝ) - 2 * (k : ℝ) - 4)) ^ 2 +
          2 * (5 * (n : ℝ) - 8 * (k : ℝ) - 12 - 4 * (s : ℝ)) *
            (x - (2 * (n : ℝ) - 2 * (k : ℝ) - 4)) +
          ((n : ℝ) - 2 * (s : ℝ) - (k : ℝ)) *
            (5 * (n : ℝ) + 2 * (s : ℝ) - 5 * (k : ℝ) - 10) +
          ((n : ℝ) - 5 * (k : ℝ) - 7) * (3 * (n : ℝ) - 3 * (k : ℝ) - 5) +
          4 * (k : ℝ) + 5) := by
    dsimp only [P, Q]
    rw [eval_charpoly_cliqueJoinSignlessQuotient, eval_charpoly_cliqueJoinSignlessQuotient,
      ha_s, hb_s, hb_2, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have hs_real : (2 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hn5_real : 5 * (k : ℝ) + 7 ≤ (n : ℝ) := by exact_mod_cast hn5
  have hns_real : 2 * (s : ℝ) + (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hns
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpos_inner : 0 <
      2 * (x - (2 * (n : ℝ) - 2 * (k : ℝ) - 4)) ^ 2 +
        2 * (5 * (n : ℝ) - 8 * (k : ℝ) - 12 - 4 * (s : ℝ)) *
          (x - (2 * (n : ℝ) - 2 * (k : ℝ) - 4)) +
        ((n : ℝ) - 2 * (s : ℝ) - (k : ℝ)) *
          (5 * (n : ℝ) + 2 * (s : ℝ) - 5 * (k : ℝ) - 10) +
        ((n : ℝ) - 5 * (k : ℝ) - 7) * (3 * (n : ℝ) - 3 * (k : ℝ) - 5) +
        4 * (k : ℝ) + 5 := by
    nlinarith [sq_pos_of_pos (sub_pos.mpr hx_gt)]
  have hprod_pos : 0 < 2 * (P.eval x - Q.eval x) := by
    rw [hdiff]
    exact mul_pos (sub_pos.mpr hs_real) hpos_inner
  linarith

/-- For `max (5 * k + 7) (2 * s + k) ≤ n` and `2 ≤ s`, the signless Laplacian spectral radius of
`cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)` is at most that of
`cliqueJoinIso 2 (k + 1) (n - k - 3)`, with equality if and only if `s = 2`. -/
theorem signlessLapSpectralRadius_cliqueJoinIso_le_two_and_eq_iff {n s k : ℕ}
    (hn : max (5 * k + 7) (2 * s + k) ≤ n) (hs : 2 ≤ s) :
    (cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)).signlessLapSpectralRadius ≤
      (cliqueJoinIso 2 (k + 1) (n - k - 3)).signlessLapSpectralRadius ∧
    ((cliqueJoinIso s (s + k - 1) (n - 2 * s - k + 1)).signlessLapSpectralRadius =
      (cliqueJoinIso 2 (k + 1) (n - k - 3)).signlessLapSpectralRadius ↔ s = 2) := by
  rcases hs.eq_or_lt with hs_eq | hs_gt
  · subst hs_eq
    have heq : (cliqueJoinIso 2 (2 + k - 1) (n - 2 * 2 - k + 1)).signlessLapSpectralRadius =
        (cliqueJoinIso 2 (k + 1) (n - k - 3)).signlessLapSpectralRadius := by
      rw [← alphaSpectralRadius_one, ← alphaSpectralRadius_one]
      exact alphaSpectralRadius_cliqueJoinIso_congr 1 rfl (by omega) (by omega)
    exact ⟨heq.le, ⟨fun _ ↦ rfl, fun _ ↦ heq⟩⟩
  · have hlt := signlessLapSpectralRadius_cliqueJoinIso_lt_of_two_lt hn hs_gt
    exact ⟨hlt.le, ⟨fun heq ↦ absurd heq hlt.ne, fun h2 ↦ absurd h2 (by omega)⟩⟩

/-- Signless Laplacian spectral radius sufficient condition for matchings of size `(n - k) / 2`
containing any given edge: if `5 * k + 7 ≤ |V|`, `|V| ≡ k [MOD 2]`, and
`q(K_2 ∨ ((k + 1) K_1 ∪ K_{|V| - k - 3})) ≤ q(G)`, then `G` has a matching of size
`(|V| - k) / 2` containing any given edge unless `G ≃g K_2 ∨ ((k + 1) K_1 ∪ K_{|V| - k - 3})`. -/
theorem hasMatchingContainingEveryEdge_or_iso_of_signlessLapSpectralRadius {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : 5 * k + 7 ≤ Fintype.card V) (hmod : Fintype.card V ≡ k [MOD 2])
    (hq : (cliqueJoinIso 2 (k + 1) (Fintype.card V - k - 3)).signlessLapSpectralRadius ≤
      G.signlessLapSpectralRadius) :
    HasMatchingContainingEveryEdge G ((Fintype.card V - k) / 2) ∨
      Nonempty (G ≃g cliqueJoinIso 2 (k + 1) (Fintype.card V - k - 3)) := by
  refine hasMatchingContainingEveryEdge_or_iso_of_alphaSpectralRadius (α := 1) zero_le_one G
    (by omega) hmod (fun s hs h2sk ↦ ?_) (by simpa using hq)
  simpa using signlessLapSpectralRadius_cliqueJoinIso_lt_of_two_lt (max_le hn h2sk) hs

/-- Signless Laplacian spectral radius sufficient condition for $1$-factors containing any given
edge: if `|V| ≥ 7` is even and `q(K_2 ∨ (K_1 ∪ K_{|V| - 3})) ≤ q(G)`, then `G` has a $1$-factor
containing any given edge unless `G ≃g K_2 ∨ (K_1 ∪ K_{|V| - 3})`. -/
theorem hasOneFactorContainingEveryEdge_or_iso_of_signlessLapSpectralRadius {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 7 ≤ Fintype.card V)
    (hmod : Fintype.card V ≡ 0 [MOD 2])
    (hq : (cliqueJoinIso 2 1 (Fintype.card V - 3)).signlessLapSpectralRadius ≤
      G.signlessLapSpectralRadius) :
    HasOneFactorContainingEveryEdge G ∨
      Nonempty (G ≃g cliqueJoinIso 2 1 (Fintype.card V - 3)) := by
  have hEven : Even (Fintype.card V) := Nat.even_iff.mpr hmod
  rw [hasOneFactorContainingEveryEdge_iff_hasMatchingContainingEveryEdge hEven]
  exact hasMatchingContainingEveryEdge_or_iso_of_signlessLapSpectralRadius G (k := 0) hn hmod hq

end SignlessLaplacianSpectralRadius

/-! ### Intended-Domain Joint Non-Vacuity Witnesses -/

section Witnesses

private lemma connected_top_fin {n : ℕ} (hn : 1 ≤ n) : (⊤ : SimpleGraph (Fin n)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable huv

private lemma alphaSpectralRadius_cliqueJoinIso_lt_top_fin {α : ℝ} (hα : 0 ≤ α) {n k : ℕ}
    (hn : k + 4 ≤ n) :
    alphaSpectralRadius α (cliqueJoinIso 2 (k + 1) (n - k - 3)) <
      alphaSpectralRadius α (⊤ : SimpleGraph (Fin n)) ∧
    ¬ Nonempty ((⊤ : SimpleGraph (Fin n)) ≃g cliqueJoinIso 2 (k + 1) (n - k - 3)) := by
  have hcard : Fintype.card (Fin 2 ⊕ (Fin (k + 1) ⊕ Fin (n - k - 3))) = Fintype.card (Fin n) := by
    rw [card_cliqueJoinIso_verts, Fintype.card_fin]
    omega
  let e := Fintype.equivOfCardEq hcard
  let Hsup := (⊤ : SimpleGraph (Fin n)).comap e
  have hiso : Hsup ≃g (⊤ : SimpleGraph (Fin n)) := { e with map_rel_iff' := Iff.rfl }
  have hle : cliqueJoinIso 2 (k + 1) (n - k - 3) ≤ Hsup := fun x y hadj ↦
    e.injective.ne ((cliqueJoinIso 2 (k + 1) (n - k - 3)).ne_of_adj hadj)
  let x₀ : Fin 2 ⊕ (Fin (k + 1) ⊕ Fin (n - k - 3)) := .inr (.inl ⟨0, by omega⟩)
  let y₀ : Fin 2 ⊕ (Fin (k + 1) ⊕ Fin (n - k - 3)) := .inr (.inr ⟨0, by omega⟩)
  have hxy₀ : x₀ ≠ y₀ := by simp [x₀, y₀]
  have hlt : cliqueJoinIso 2 (k + 1) (n - k - 3) < Hsup := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hadj : Hsup.Adj x₀ y₀ := e.injective.ne hxy₀
    rw [← heq] at hadj
    exact cliqueJoinIso_adj_inr_inr_inl_inr _ _ hadj
  have hconn : Hsup.Connected := hiso.symm.connected_iff.mp (connected_top_fin (by omega))
  refine ⟨(alphaSpectralRadius_lt_of_lt_right hα hconn hlt).trans_eq
    (Iso.alphaSpectralRadius_eq α hiso), ?_⟩
  rintro ⟨φ⟩
  have hne : φ.symm x₀ ≠ φ.symm y₀ := φ.symm.injective.ne hxy₀
  have hadj_top : (⊤ : SimpleGraph (Fin n)).Adj (φ.symm x₀) (φ.symm y₀) := hne
  have hadj_iso : (cliqueJoinIso 2 (k + 1) (n - k - 3)).Adj x₀ y₀ := by
    simpa only [φ.apply_symm_apply] using φ.map_rel_iff.mpr hadj_top
  exact cliqueJoinIso_adj_inr_inr_inl_inr _ _ hadj_iso

/-- Joint non-vacuity witness on $K_8$ (`(⊤ : SimpleGraph (Fin 8))`, $n = 8, k = 0$): all
hypotheses of both $1$-factor spectral corollaries hold simultaneously with strict spectral
inequalities, $K_8$ is not isomorphic to the extremal graph $K_2 \vee (K_1 \cup K_5)$, and $K_8$
possesses a $1$-factor containing any given edge. -/
theorem top_fin_eight_oneFactor_witness :
    let G : SimpleGraph (Fin 8) := ⊤
    7 ≤ Fintype.card (Fin 8) ∧
    Fintype.card (Fin 8) ≡ 0 [MOD 2] ∧
    (cliqueJoinIso 2 1 (Fintype.card (Fin 8) - 3)).adjSpectralRadius < G.adjSpectralRadius ∧
    (cliqueJoinIso 2 1 (Fintype.card (Fin 8) - 3)).signlessLapSpectralRadius <
      G.signlessLapSpectralRadius ∧
    ¬ Nonempty (G ≃g cliqueJoinIso 2 1 (Fintype.card (Fin 8) - 3)) ∧
    HasOneFactorContainingEveryEdge G := by
  intro G
  have h1fac : HasOneFactorContainingEveryEdge G := by
    obtain ⟨hlt_q, hniso⟩ :=
      alphaSpectralRadius_cliqueJoinIso_lt_top_fin (α := 1) zero_le_one (n := 8) (k := 0)
        (by decide)
    rw [alphaSpectralRadius_one, alphaSpectralRadius_one] at hlt_q
    have hn7 : 7 ≤ Fintype.card (Fin 8) := by decide
    have hmod : Fintype.card (Fin 8) ≡ 0 [MOD 2] := by decide
    have hcard : Fintype.card (Fin 8) - 3 = 5 := by decide
    refine (hasOneFactorContainingEveryEdge_or_iso_of_signlessLapSpectralRadius G hn7 hmod
      ?_).resolve_right ?_
    · rw [hcard]; exact hlt_q.le
    · rw [hcard]; exact hniso
  dsimp only [G] at h1fac ⊢
  rw [Fintype.card_fin]
  obtain ⟨hlt_adj, hniso⟩ :=
    alphaSpectralRadius_cliqueJoinIso_lt_top_fin (α := 0) le_rfl (n := 8) (k := 0) (by decide)
  obtain ⟨hlt_q, -⟩ :=
    alphaSpectralRadius_cliqueJoinIso_lt_top_fin (α := 1) zero_le_one (n := 8) (k := 0)
      (by decide)
  rw [alphaSpectralRadius_zero, alphaSpectralRadius_zero] at hlt_adj
  rw [alphaSpectralRadius_one, alphaSpectralRadius_one] at hlt_q
  exact ⟨by decide, by decide, hlt_adj, hlt_q, hniso, h1fac⟩

/-- Joint non-vacuity witness on $K_{13}$ (`(⊤ : SimpleGraph (Fin 13))`, $n = 13, k = 1$): all
hypotheses of both spectral matching theorems hold simultaneously with strict spectral
inequalities, $K_{13}$ is not isomorphic to the extremal graph $K_2 \vee (2 K_1 \cup K_9)$, and
$K_{13}$ possesses a matching of size $(13 - 1)/2 = 6$ containing any given edge. -/
theorem top_fin_thirteen_matching_witness :
    let G : SimpleGraph (Fin 13) := ⊤
    5 * 1 + 7 ≤ Fintype.card (Fin 13) ∧
    Fintype.card (Fin 13) ≡ 1 [MOD 2] ∧
    (cliqueJoinIso 2 (1 + 1) (Fintype.card (Fin 13) - 1 - 3)).adjSpectralRadius <
      G.adjSpectralRadius ∧
    (cliqueJoinIso 2 (1 + 1) (Fintype.card (Fin 13) - 1 - 3)).signlessLapSpectralRadius <
      G.signlessLapSpectralRadius ∧
    ¬ Nonempty (G ≃g cliqueJoinIso 2 (1 + 1) (Fintype.card (Fin 13) - 1 - 3)) ∧
    HasMatchingContainingEveryEdge G 6 := by
  intro G
  have hmatch : HasMatchingContainingEveryEdge G ((Fintype.card (Fin 13) - 1) / 2) := by
    obtain ⟨hlt_q, hniso⟩ :=
      alphaSpectralRadius_cliqueJoinIso_lt_top_fin (α := 1) zero_le_one (n := 13) (k := 1)
        (by decide)
    rw [alphaSpectralRadius_one, alphaSpectralRadius_one] at hlt_q
    have hn12 : 5 * 1 + 7 ≤ Fintype.card (Fin 13) := by decide
    have hmod : Fintype.card (Fin 13) ≡ 1 [MOD 2] := by decide
    have hcard : Fintype.card (Fin 13) - 1 - 3 = 9 := by decide
    refine (hasMatchingContainingEveryEdge_or_iso_of_signlessLapSpectralRadius G hn12 hmod
      ?_).resolve_right ?_
    · rw [hcard]; exact hlt_q.le
    · rw [hcard]; exact hniso
  rw [Fintype.card_fin] at hmatch
  dsimp only [G] at hmatch ⊢
  rw [Fintype.card_fin]
  obtain ⟨hlt_adj, hniso⟩ :=
    alphaSpectralRadius_cliqueJoinIso_lt_top_fin (α := 0) le_rfl (n := 13) (k := 1) (by decide)
  obtain ⟨hlt_q, -⟩ :=
    alphaSpectralRadius_cliqueJoinIso_lt_top_fin (α := 1) zero_le_one (n := 13) (k := 1)
      (by decide)
  rw [alphaSpectralRadius_zero, alphaSpectralRadius_zero] at hlt_adj
  rw [alphaSpectralRadius_one, alphaSpectralRadius_one] at hlt_q
  exact ⟨by decide, by decide, hlt_adj, hlt_q, hniso, hmatch⟩

end Witnesses

end Papers.arxiv_2401_12984
