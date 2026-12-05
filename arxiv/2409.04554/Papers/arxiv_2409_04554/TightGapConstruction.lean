module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nagisa Sugishita, Margarida Carvalho, Ribal
   Atallah, "The Strength of Flow Refueling Location Problem Formulations and an Extension to
   Cyclic Routing", arXiv:2409.04554, https://arxiv.org/abs/2409.04554v2, DOI:
   https://doi.org/10.1007/s10288-026-00617-2. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04554.CliqueChain
public import Papers.arxiv_2409_04554.RelaxationComparison

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 10(ii) Clique-Walk Construction and Cut Analysis

Auxiliary network, clique-walk embedding, node-cut characterization, and lower/upper LP relaxation
bounds for Proposition 10(ii) of `arXiv:2409.04554v2` (*The Strength of Flow Refueling Location
Problem Formulations and an Extension to Cyclic Routing*) under standard Lean axioms. All
declarations reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `prop10Part2Graph`, `prop10Part2Delta`, `prop10Part2Network`, `prop10Part2Path`,
  `prop10Part2Demand`, `prop10Part2Instance`: Proposition 10(ii) `(2n + 4)`-vertex clique-walk
  network and single-path budget-`6` instance (`n ≥ 2`).
- `prop10Part2_aggCutFamily_clique`: every `n`-element clique subset belongs to
  `aggCutFamily`.
- `prop10Part2_aggLPOptVal_ge`, `prop10Part2_tightLPOptVal_le`: lower bound `flow ≤ aggLPOptVal`
  and upper bound `tightLPOptVal ≤ (6 / n) * flow`.

## Source correspondence

Supports Section 3 Proposition 10(ii) (`\label{prop_looseness_of_relaxations}`,
`main.tex:849-858, 944-1105`, Figure 4
`\label{fig_proof_of_prop_looseness_of_relaxations_2_general_n}`) of
`main.tex` (`arXiv:2409.04554v2`).
-/

public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Proposition 10(ii): unbounded gap between `aggLPOptVal` and `tightLPOptVal` -/

section Prop10Part2

/-- Origin vertex `0` of the `(2n + 4)`-vertex Proposition 10(ii) network. -/
def p2v0 (n : ℕ) : Fin (2 * n + 4) := ⟨0, by omega⟩

/-- Second endpoint vertex `1` of the `(2n + 4)`-vertex Proposition 10(ii) network. -/
def p2v1 (n : ℕ) : Fin (2 * n + 4) := ⟨1, by omega⟩

/-- Embed clique vertex `k : Fin (2 * n)` as `2 + k` in `Fin (2 * n + 4)`. -/
def p2vc (n : ℕ) (k : Fin (2 * n)) : Fin (2 * n + 4) := ⟨2 + k.1, by omega⟩

/-- Penultimate vertex `2n + 2` of the `(2n + 4)`-vertex Proposition 10(ii) network. -/
def p2v2n2 (n : ℕ) : Fin (2 * n + 4) := ⟨2 * n + 2, by omega⟩

/-- Destination vertex `2n + 3` of the `(2n + 4)`-vertex Proposition 10(ii) network. -/
def p2v2n3 (n : ℕ) : Fin (2 * n + 4) := ⟨2 * n + 3, by omega⟩

private lemma p2vc_injective (n : ℕ) : Function.Injective (p2vc n) := fun a b h ↦ by
  have hv := congrArg Fin.val h; dsimp [p2vc] at hv; exact Fin.ext (by omega)

private def prop10Part2Adj (n : ℕ) (u v : Fin (2 * n + 4)) : Prop :=
  (u.1 = 0 ∧ v.1 = 1) ∨ (v.1 = 0 ∧ u.1 = 1) ∨
  (u.1 = 1 ∧ v.1 = 2) ∨ (v.1 = 1 ∧ u.1 = 2) ∨
  (1 ≤ n ∧ u.1 = 2 ∧ v.1 = 2 * n + 2) ∨ (1 ≤ n ∧ v.1 = 2 ∧ u.1 = 2 * n + 2) ∨
  (u.1 = 2 * n + 2 ∧ v.1 = 2 * n + 3) ∨ (v.1 = 2 * n + 2 ∧ u.1 = 2 * n + 3) ∨
  (2 ≤ u.1 ∧ u.1 ≤ 2 * n + 1 ∧ 2 ≤ v.1 ∧ v.1 ≤ 2 * n + 1 ∧ u.1 ≠ v.1)

private lemma prop10Part2Adj_symm (n : ℕ) {u v : Fin (2 * n + 4)}
    (h : prop10Part2Adj n u v) : prop10Part2Adj n v u := by
  rcases h with h | h | h | h | h | h | h | h | ⟨h1, h2, h3, h4, h5⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨h3, h4, h1, h2, h5.symm⟩)))))))

private lemma prop10Part2Adj_loopless (n : ℕ) (u : Fin (2 * n + 4)) :
    ¬ prop10Part2Adj n u u := by
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hn, h1, h2⟩ | ⟨hn, h1, h2⟩ |
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, _, _, hne⟩)
  all_goals omega

/-- Undirected simple graph for Proposition 10(ii) on `2n + 4` vertices (`0..2n+3` corresponding
to paper nodes `1..2n+4`). -/
def prop10Part2Graph (n : ℕ) : SimpleGraph (Fin (2 * n + 4)) where
  Adj := prop10Part2Adj n
  symm := ⟨fun _ _ ↦ prop10Part2Adj_symm n⟩
  loopless := ⟨prop10Part2Adj_loopless n⟩

/-- Step parameter `δ = min (d / (2n + 2)) (1 / (2n²))`, satisfying `0 < δ < 1 / n²` and
`(2n + 1) * δ < d` whenever `n ≥ 2` and `0 < d`. -/
noncomputable def prop10Part2Delta (n : ℕ) (d : ℝ) : ℝ :=
  min (d / (2 * (n : ℝ) + 2)) (1 / (2 * (n : ℝ) ^ 2))

private lemma prop10Part2Delta_spec {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    let δ := prop10Part2Delta n d
    0 < δ ∧ δ < 1 / (n : ℝ) ^ 2 ∧ (2 * (n : ℝ) + 1) * δ < d ∧
      2 * δ + ((n : ℝ) - 1) * ((d - δ) / n) ≤ d ∧
      d < ((n : ℝ) + 1) * ((d - δ) / n) ∧
      2 * δ ≤ d - δ ∧
      d - δ ≤ d ∧
      d < 2 * (d - δ) ∧
      (d - δ) / n ≤ d := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_sq : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hden1 : (0 : ℝ) < 2 * (n : ℝ) + 2 := by linarith
  have hden2 : (0 : ℝ) < 2 * (n : ℝ) ^ 2 := by positivity
  have hpos : 0 < prop10Part2Delta n d := lt_min (div_pos hd hden1) (div_pos one_pos hden2)
  have hlt_sq : prop10Part2Delta n d < 1 / (n : ℝ) ^ 2 := by
    have h1 : prop10Part2Delta n d ≤ 1 / (2 * (n : ℝ) ^ 2) := min_le_right _ _
    have h2 : 1 / (2 * (n : ℝ) ^ 2) < 1 / (n : ℝ) ^ 2 := by
      rw [one_div, one_div, inv_lt_inv₀ hden2 hn_sq]; linarith
    exact lt_of_le_of_lt h1 h2
  have hmul : (2 * (n : ℝ) + 1) * prop10Part2Delta n d < d := by
    have h1 : prop10Part2Delta n d ≤ d / (2 * (n : ℝ) + 2) := min_le_left _ _
    have h2 : (2 * (n : ℝ) + 2) * prop10Part2Delta n d ≤ d :=
      (le_div_iff₀' hden1).mp h1
    linarith
  have h2d_sub : 2 * prop10Part2Delta n d ≤ d - prop10Part2Delta n d := by
    have h3 : 3 * prop10Part2Delta n d ≤ (2 * (n : ℝ) + 1) * prop10Part2Delta n d :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    linarith
  have hsub_le : d - prop10Part2Delta n d ≤ d := by linarith
  have h2_double : d < 2 * (d - prop10Part2Delta n d) := by linarith
  have hclq_le : (d - prop10Part2Delta n d) / n ≤ d :=
    (div_le_iff₀ hn_pos).mpr (by nlinarith)
  have hsum_le : 2 * prop10Part2Delta n d +
      ((n : ℝ) - 1) * ((d - prop10Part2Delta n d) / n) ≤ d := by
    rw [← le_sub_iff_add_le', mul_div_assoc', div_le_iff₀ hn_pos]
    have hexp : ((n : ℝ) - 1) * (d - prop10Part2Delta n d) =
        (d - 2 * prop10Part2Delta n d) * n - d + (n + 1) * prop10Part2Delta n d := by ring
    have hn_lt : (n + 1) * prop10Part2Delta n d ≤ (2 * (n : ℝ) + 1) * prop10Part2Delta n d :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    linarith
  have hsum_gt : d < ((n : ℝ) + 1) * ((d - prop10Part2Delta n d) / n) := by
    rw [mul_div_assoc', lt_div_iff₀ hn_pos]
    have hn_lt : (n + 1) * prop10Part2Delta n d ≤ (2 * (n : ℝ) + 1) * prop10Part2Delta n d :=
      mul_le_mul_of_nonneg_right (by linarith) hpos.le
    nlinarith
  exact ⟨hpos, hlt_sq, hmul, hsum_le, hsum_gt, h2d_sub, hsub_le, h2_double, hclq_le⟩

private noncomputable def prop10Part2EdgeLen (n : ℕ) (d : ℝ) (u v : Fin (2 * n + 4)) : ℝ :=
  let δ := prop10Part2Delta n d
  if (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
      (u.1 = 2 * n + 2 ∧ v.1 = 2 * n + 3) ∨ (u.1 = 2 * n + 3 ∧ v.1 = 2 * n + 2) then d - δ
  else if (u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
      (u.1 = 2 ∧ v.1 = 2 * n + 2) ∨ (u.1 = 2 * n + 2 ∧ v.1 = 2) then 2 * δ
  else (d - δ) / (n : ℝ)

private lemma prop10Part2EdgeLen_symm (n : ℕ) (d : ℝ) (u v : Fin (2 * n + 4)) :
    prop10Part2EdgeLen n d u v = prop10Part2EdgeLen n d v u := by
  dsimp only [prop10Part2EdgeLen]
  have h1 : ((u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0) ∨
      (u.1 = 2 * n + 2 ∧ v.1 = 2 * n + 3) ∨ (u.1 = 2 * n + 3 ∧ v.1 = 2 * n + 2)) ↔
      ((v.1 = 0 ∧ u.1 = 1) ∨ (v.1 = 1 ∧ u.1 = 0) ∨
      (v.1 = 2 * n + 2 ∧ u.1 = 2 * n + 3) ∨ (v.1 = 2 * n + 3 ∧ u.1 = 2 * n + 2)) :=
    ⟨by rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> [exact Or.inr (Or.inl ⟨h', h⟩);
      exact Or.inl ⟨h', h⟩; exact Or.inr (Or.inr (Or.inr ⟨h', h⟩));
      exact Or.inr (Or.inr (Or.inl ⟨h', h⟩))],
     by rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> [exact Or.inr (Or.inl ⟨h', h⟩);
      exact Or.inl ⟨h', h⟩; exact Or.inr (Or.inr (Or.inr ⟨h', h⟩));
      exact Or.inr (Or.inr (Or.inl ⟨h', h⟩))]⟩
  have h2 : ((u.1 = 1 ∧ v.1 = 2) ∨ (u.1 = 2 ∧ v.1 = 1) ∨
      (u.1 = 2 ∧ v.1 = 2 * n + 2) ∨ (u.1 = 2 * n + 2 ∧ v.1 = 2)) ↔
      ((v.1 = 1 ∧ u.1 = 2) ∨ (v.1 = 2 ∧ u.1 = 1) ∨
      (v.1 = 2 ∧ u.1 = 2 * n + 2) ∨ (v.1 = 2 * n + 2 ∧ u.1 = 2)) :=
    ⟨by rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> [exact Or.inr (Or.inl ⟨h', h⟩);
      exact Or.inl ⟨h', h⟩; exact Or.inr (Or.inr (Or.inr ⟨h', h⟩));
      exact Or.inr (Or.inr (Or.inl ⟨h', h⟩))],
     by rintro (⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩) <;> [exact Or.inr (Or.inl ⟨h', h⟩);
      exact Or.inl ⟨h', h⟩; exact Or.inr (Or.inr (Or.inr ⟨h', h⟩));
      exact Or.inr (Or.inr (Or.inl ⟨h', h⟩))]⟩
  simp only [h1, h2]

/-- Weighted network for Proposition 10(ii) (`n ≥ 2`, `0 < d`), with lengths `d - δ` on `{0, 1}`
and `{2n+2, 2n+3}`, `2δ` on `{1, 2}` and `{2, 2n+2}`, and `(d - δ) / n` on clique edges. -/
noncomputable def prop10Part2Network {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    Network (Fin (2 * n + 4)) where
  graph := prop10Part2Graph n
  edgeLen := prop10Part2EdgeLen n d
  edgeLen_symm := fun {u v} ↦ prop10Part2EdgeLen_symm n d u v
  edgeLen_nonneg := by
    intro u v
    obtain ⟨hpos, _, _, _, _, h2d, _, _, hclq⟩ := prop10Part2Delta_spec hn hd
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp only [prop10Part2EdgeLen]
    split_ifs
    · linarith
    · linarith
    · exact div_nonneg (by linarith) hn_pos.le

private lemma prop10Part2Network_edgeLen_le {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    (u v : Fin (2 * n + 4)) :
    (prop10Part2Network hn hd).edgeLen u v ≤ d := by
  obtain ⟨hpos, _, _, _, _, h2d, hsub, _, hclq⟩ := prop10Part2Delta_spec hn hd
  change prop10Part2EdgeLen n d u v ≤ d
  dsimp only [prop10Part2EdgeLen]
  split_ifs <;> linarith

private lemma prop10Part2_adj01 (n : ℕ) :
    (prop10Part2Graph n).Adj (p2v0 n) (p2v1 n) :=
  Or.inl ⟨rfl, rfl⟩

private lemma prop10Part2_adj12 (n : ℕ) (hn : 2 ≤ n) :
    (prop10Part2Graph n).Adj (p2v1 n)
      (p2vc n ((prop10Part2CliqueChain n)[0]'(by
        have := prop10Part2CliqueChain_length_ge hn; omega))) := by
  have h0 := prop10Part2CliqueChain_head hn
  change prop10Part2Adj n (p2v1 n) (p2vc n _)
  refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
  dsimp [p2vc]; rw [h0]; rfl

private lemma prop10Part2_adj2_2n2 (n : ℕ) (hn : 2 ≤ n) :
    (prop10Part2Graph n).Adj
      (p2vc n ((prop10Part2CliqueChain n)[(prop10Part2CliqueChain n).length - 1]'(by
        have := prop10Part2CliqueChain_length_ge hn; omega)))
      (p2v2n2 n) := by
  have hlast := prop10Part2CliqueChain_getLast hn
  change prop10Part2Adj n (p2vc n _) (p2v2n2 n)
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, ?_, rfl⟩))))
  dsimp [p2vc]; rw [hlast]; rfl

private lemma prop10Part2_adj2n2_2n3 (n : ℕ) :
    (prop10Part2Graph n).Adj (p2v2n2 n) (p2v2n3 n) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))

private lemma prop10Part2_adj_clique {n : ℕ} (hn : 2 ≤ n) (k : ℕ)
    (hk1 : k + 1 < (prop10Part2CliqueChain n).length) :
    (prop10Part2Graph n).Adj
      (p2vc n ((prop10Part2CliqueChain n)[k]'(by omega)))
      (p2vc n ((prop10Part2CliqueChain n)[k + 1]'hk1)) := by
  have hdist := prop10Part2CliqueChain_localDistinct hn
  have hne : (prop10Part2CliqueChain n)[k]'(by omega) ≠
      (prop10Part2CliqueChain n)[k + 1]'hk1 :=
    hdist k (k + 1) (by omega) hk1 (by omega) (by omega)
  change prop10Part2Adj n (p2vc n _) (p2vc n _)
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_)))))))
  refine ⟨by dsimp [p2vc]; omega, by dsimp [p2vc]; omega, by dsimp [p2vc]; omega,
    by dsimp [p2vc]; omega, ?_⟩
  intro heq
  apply hne
  exact Fin.ext (by dsimp [p2vc] at heq; omega)

private lemma walk2_getVert_succ {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) (k : ℕ) :
    (SimpleGraph.Walk.cons h p).getVert (k + 1) = p.getVert k :=
  rfl

private noncomputable def prop10Part2TailWalk (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hk : k ≤ (prop10Part2CliqueChain n).length - 1) :
    (prop10Part2Graph n).Walk
      (p2vc n ((prop10Part2CliqueChain n)[k]'(by
        have := prop10Part2CliqueChain_length_ge hn; omega)))
      (p2v2n3 n) :=
  if hkeq : k = (prop10Part2CliqueChain n).length - 1 then
    (SimpleGraph.Walk.cons (prop10Part2_adj2_2n2 n hn)
      (SimpleGraph.Walk.cons (prop10Part2_adj2n2_2n3 n) SimpleGraph.Walk.nil)).copy
      (by congr 2; exact hkeq.symm) rfl
  else
    have hk_next : k + 1 ≤ (prop10Part2CliqueChain n).length - 1 := by omega
    have hk1 : k + 1 < (prop10Part2CliqueChain n).length := by omega
    SimpleGraph.Walk.cons (prop10Part2_adj_clique hn k hk1)
      (prop10Part2TailWalk n hn (k + 1) hk_next)
termination_by (prop10Part2CliqueChain n).length - 1 - k
decreasing_by omega

private lemma walk_copy_getVert {V : Type*} {G : SimpleGraph V} {u u' v v' : V}
    (h1 : u = u') (h2 : v = v') (p : G.Walk u v) (i : ℕ) :
    (p.copy h1 h2).getVert i = p.getVert i := by
  subst h1; subst h2; rfl

private lemma prop10Part2TailWalk_length (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hk : k ≤ (prop10Part2CliqueChain n).length - 1) :
    (prop10Part2TailWalk n hn k hk).length = (prop10Part2CliqueChain n).length + 1 - k := by
  rw [prop10Part2TailWalk]
  have hlen_ge := prop10Part2CliqueChain_length_ge hn
  split_ifs with hkeq
  · rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil]
    omega
  · rw [SimpleGraph.Walk.length_cons, prop10Part2TailWalk_length n hn (k + 1) (by omega)]
    omega
termination_by (prop10Part2CliqueChain n).length - 1 - k
decreasing_by omega

private lemma prop10Part2TailWalk_getVert (n : ℕ) (hn : 2 ≤ n) (k : ℕ)
    (hk : k ≤ (prop10Part2CliqueChain n).length - 1) (i : ℕ)
    (hi : i ≤ (prop10Part2CliqueChain n).length + 1 - k) :
    (prop10Part2TailWalk n hn k hk).getVert i =
      if hiL : k + i ≤ (prop10Part2CliqueChain n).length - 1 then
        p2vc n ((prop10Part2CliqueChain n)[k + i]'(by
          have := prop10Part2CliqueChain_length_ge hn; omega))
      else if k + i = (prop10Part2CliqueChain n).length then p2v2n2 n
      else p2v2n3 n := by
  have hlen_ge := prop10Part2CliqueChain_length_ge hn
  rw [prop10Part2TailWalk]
  by_cases hkeq : k = (prop10Part2CliqueChain n).length - 1
  · rw [dite_eq_left hkeq, walk_copy_getVert]
    rcases i with _ | i
    · rw [SimpleGraph.Walk.getVert_zero]
      have hc : k + 0 ≤ (prop10Part2CliqueChain n).length - 1 := by omega
      rw [dite_eq_left hc]
      congr 2; omega
    · rcases i with _ | i
      · rw [walk2_getVert_succ, SimpleGraph.Walk.getVert_zero]
        have hc1 : ¬ k + (0 + 1) ≤ (prop10Part2CliqueChain n).length - 1 := by omega
        have hc2 : k + (0 + 1) = (prop10Part2CliqueChain n).length := by omega
        rw [dite_eq_right hc1, ite_eq_left hc2]
      · have hi0 : i = 0 := by omega
        subst hi0
        rw [walk2_getVert_succ, walk2_getVert_succ, SimpleGraph.Walk.getVert_zero]
        have hc1 : ¬ k + (0 + 1 + 1) ≤ (prop10Part2CliqueChain n).length - 1 := by omega
        have hc2 : k + (0 + 1 + 1) ≠ (prop10Part2CliqueChain n).length := by omega
        rw [dite_eq_right hc1, ite_eq_right hc2]
  · rw [dite_eq_right hkeq]
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [SimpleGraph.Walk.getVert_zero]
      have hc : k + 0 ≤ (prop10Part2CliqueChain n).length - 1 := by omega
      rw [dite_eq_left hc]
      rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      rw [walk2_getVert_succ, prop10Part2TailWalk_getVert n hn (k + 1) (by omega) j (by omega)]
      simp only [show k + 1 + j = k + j.succ by omega]
termination_by (prop10Part2CliqueChain n).length - 1 - k
decreasing_by omega

/-- Single walk `r = (0, 1, 2 + chain, 2n + 2, 2n + 3)` in `prop10Part2Graph n` for `n ≥ 2`. -/
noncomputable def prop10Part2Path (n : ℕ) (hn : 2 ≤ n) :
    (prop10Part2Graph n).Walk (p2v0 n) (p2v2n3 n) :=
  SimpleGraph.Walk.cons (prop10Part2_adj01 n)
    (SimpleGraph.Walk.cons (prop10Part2_adj12 n hn)
      (prop10Part2TailWalk n hn 0 (by omega)))

private lemma prop10Part2Path_length (n : ℕ) (hn : 2 ≤ n) :
    (prop10Part2Path n hn).length = (prop10Part2CliqueChain n).length + 3 := by
  dsimp only [prop10Part2Path]
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
    prop10Part2TailWalk_length n hn 0 (by omega)]
  omega

private lemma prop10Part2Path_getVert (n : ℕ) (hn : 2 ≤ n) (t : ℕ)
    (ht : t ≤ (prop10Part2CliqueChain n).length + 3) :
    (prop10Part2Path n hn).getVert t =
      if t = 0 then p2v0 n
      else if t = 1 then p2v1 n
      else if hclq : t ≤ (prop10Part2CliqueChain n).length + 1 then
        p2vc n ((prop10Part2CliqueChain n)[t - 2]'(by
          have := prop10Part2CliqueChain_length_ge hn; omega))
      else if t = (prop10Part2CliqueChain n).length + 2 then p2v2n2 n
      else p2v2n3 n := by
  have hlen_ge := prop10Part2CliqueChain_length_ge hn
  rcases t with _ | t
  · dsimp only [prop10Part2Path]; rw [SimpleGraph.Walk.getVert_zero]; rfl
  · rcases t with _ | t
    · dsimp only [prop10Part2Path]; rw [walk2_getVert_succ, SimpleGraph.Walk.getVert_zero]; rfl
    · dsimp only [prop10Part2Path]
      rw [walk2_getVert_succ, walk2_getVert_succ,
        prop10Part2TailWalk_getVert n hn 0 (by omega) t (by omega)]
      have hne0 : t + 1 + 1 ≠ 0 := by omega
      have hne1 : t + 1 + 1 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte, zero_add]
      by_cases h1 : t ≤ (prop10Part2CliqueChain n).length - 1
      · have h2 : t + 1 + 1 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
        rw [dite_eq_left h1, dite_eq_left h2]
        congr 2
      · by_cases h3 : t = (prop10Part2CliqueChain n).length
        · have h4 : ¬ t + 1 + 1 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
          have h5 : t + 1 + 1 = (prop10Part2CliqueChain n).length + 2 := by omega
          rw [dite_eq_right h1, dite_eq_right h4, ite_eq_left h3, ite_eq_left h5]
        · have h4 : ¬ t + 1 + 1 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
          have h5 : t + 1 + 1 ≠ (prop10Part2CliqueChain n).length + 2 := by omega
          rw [dite_eq_right h1, dite_eq_right h4, ite_eq_right h3, ite_eq_right h5]

/-- Single OD demand for Proposition 10(ii) from `0` to `2n + 3` with singleton allowable path
`{prop10Part2Path n hn}`. -/
noncomputable def prop10Part2Demand {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (flow : ℝ)
    (hflow : 0 ≤ flow) : FRLPDemand (prop10Part2Network hn hd) where
  origin := p2v0 n
  dest := p2v2n3 n
  flow := flow
  flow_nonneg := hflow
  paths := {prop10Part2Path n hn}
  paths_nonempty := Finset.singleton_nonempty _

/-- Complete original FRLP instance for Proposition 10(ii) with budget `∑ x ≤ 6`. -/
noncomputable def prop10Part2Instance {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (flow : ℝ)
    (hflow : 0 ≤ flow) : FRLPInstance (Fin (2 * n + 4)) Unit where
  net := prop10Part2Network hn hd
  travelRange := d
  travelRange_nonneg := hd.le
  adj_edgeLen_le := fun {u v} _ ↦ prop10Part2Network_edgeLen_le hn hd u v
  demand := fun _ ↦ prop10Part2Demand hn hd flow hflow
  lpFeasible := budgetBox (Fin (2 * n + 4)) 6
  lpFeasible_polytope := isPolytope_budgetBox (Fin (2 * n + 4)) 6
  lpFeasible_subset_unitBox := budgetBox_subset_unitBox (Fin (2 * n + 4)) 6

lemma prop10Part2Instance_travelRange {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (flow : ℝ)
    (hflow : 0 ≤ flow) :
    (prop10Part2Instance hn hd flow hflow).travelRange = d := by
  unfold prop10Part2Instance; rfl

lemma prop10Part2Instance_demand_flow {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) (flow : ℝ)
    (hflow : 0 ≤ flow) :
    ((prop10Part2Instance hn hd flow hflow).demand ()).flow = flow := by
  unfold prop10Part2Instance; rfl

private lemma prop10Part2_edgeLen_eq_clique {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    (a b : Fin (2 * n)) :
    (prop10Part2Network hn hd).edgeLen (p2vc n a) (p2vc n b) =
      (d - prop10Part2Delta n d) / (n : ℝ) := by
  change prop10Part2EdgeLen n d (p2vc n a) (p2vc n b) = _
  dsimp only [prop10Part2EdgeLen, p2vc]
  have hna : ¬ ((2 + a.1 = 0 ∧ 2 + b.1 = 1) ∨ (2 + a.1 = 1 ∧ 2 + b.1 = 0) ∨
      (2 + a.1 = 2 * n + 2 ∧ 2 + b.1 = 2 * n + 3) ∨
      (2 + a.1 = 2 * n + 3 ∧ 2 + b.1 = 2 * n + 2)) := by omega
  have hnb : ¬ ((2 + a.1 = 1 ∧ 2 + b.1 = 2) ∨ (2 + a.1 = 2 ∧ 2 + b.1 = 1) ∨
      (2 + a.1 = 2 ∧ 2 + b.1 = 2 * n + 2) ∨
      (2 + a.1 = 2 * n + 2 ∧ 2 + b.1 = 2)) := by omega
  simp only [hna, hnb, ↓reduceIte]

private lemma prop10Part2_edgeLen_eq_1_vc0 {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    (prop10Part2Network hn hd).edgeLen (p2v1 n)
        (p2vc n ((prop10Part2CliqueChain n)[0]'(by
          have := prop10Part2CliqueChain_length_ge hn; omega))) =
      2 * prop10Part2Delta n d := by
  have h0 := prop10Part2CliqueChain_head hn
  change prop10Part2EdgeLen n d (p2v1 n) (p2vc n _) = _
  dsimp only [prop10Part2EdgeLen, p2v1, p2vc]
  rw [h0]
  dsimp only
  rw [ite_eq_right (fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega),
    ite_eq_left (Or.inl ⟨rfl, rfl⟩)]

private lemma prop10Part2_edgeLen_eq_vclast_2n2 {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    (prop10Part2Network hn hd).edgeLen
        (p2vc n ((prop10Part2CliqueChain n)[(prop10Part2CliqueChain n).length - 1]'(by
          have := prop10Part2CliqueChain_length_ge hn; omega)))
        (p2v2n2 n) =
      2 * prop10Part2Delta n d := by
  have hlast := prop10Part2CliqueChain_getLast hn
  change prop10Part2EdgeLen n d (p2vc n _) (p2v2n2 n) = _
  dsimp only [prop10Part2EdgeLen, p2vc, p2v2n2]
  rw [hlast]
  dsimp only
  rw [ite_eq_right (fun h ↦ by rcases h with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega),
    ite_eq_left (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))]

private lemma prop10Part2_stepLen_le_clq {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    {t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ (prop10Part2CliqueChain n).length) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    cyclicStepLen net.toDigraphNetwork c t = (d - prop10Part2Delta n d) / (n : ℝ) := by
  dsimp only
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  have hlt : t < w.length := by
    change t < (prop10Part2Path n hn).length
    rw [prop10Part2Path_length n hn]; omega
  change cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) t = _
  rw [cyclicStepLen_roundTripArrowWalk_lt net w hlt]
  change net.edgeLen ((prop10Part2Path n hn).getVert t) ((prop10Part2Path n hn).getVert (t + 1)) = _
  rw [prop10Part2Path_getVert n hn t (by omega), prop10Part2Path_getVert n hn (t + 1) (by omega)]
  have h1 : t ≠ 0 := by omega
  have h2 : t ≠ 1 := by omega
  have h3 : t ≤ (prop10Part2CliqueChain n).length + 1 := by omega
  have h4 : t + 1 ≠ 0 := by omega
  have h5 : t + 1 ≠ 1 := by omega
  have h6 : t + 1 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, ↓reduceDIte]
  exact prop10Part2_edgeLen_eq_clique hn hd _ _

private lemma prop10Part2_stepLen_eq_fwd_ret {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    {t : ℕ} (ht : t < (prop10Part2CliqueChain n).length + 3) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    cyclicStepLen net.toDigraphNetwork c ((prop10Part2CliqueChain n).length + 3 + t) =
      cyclicStepLen net.toDigraphNetwork c ((prop10Part2CliqueChain n).length + 2 - t) := by
  dsimp only
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  have hwlen : w.length = (prop10Part2CliqueChain n).length + 3 := prop10Part2Path_length n hn
  have hlt_w : t < w.length := by rw [hwlen]; exact ht
  have hlt_f : (prop10Part2CliqueChain n).length + 2 - t < w.length := by rw [hwlen]; omega
  rw [show (prop10Part2CliqueChain n).length + 3 + t = w.length + t by rw [hwlen]]
  change cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) (w.length + t) =
    cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w)
      ((prop10Part2CliqueChain n).length + 2 - t)
  rw [cyclicStepLen_roundTripArrowWalk_add_lt net w hlt_w,
    cyclicStepLen_roundTripArrowWalk_lt net w hlt_f]
  rw [hwlen, show (prop10Part2CliqueChain n).length + 2 - t + 1 =
    (prop10Part2CliqueChain n).length + 3 - t by omega,
    show (prop10Part2CliqueChain n).length + 3 - t - 1 =
    (prop10Part2CliqueChain n).length + 2 - t by omega]

private lemma prop10Part2_cyclicVert_clq {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    {t : ℕ} (ht1 : 2 ≤ t) (ht2 : t ≤ (prop10Part2CliqueChain n).length + 1) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    cyclicVert c t =
      p2vc n ((prop10Part2CliqueChain n)[t - 2]'(by
        have := prop10Part2CliqueChain_length_ge hn; omega)) := by
  dsimp only
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  have hwlen : w.length = (prop10Part2CliqueChain n).length + 3 := prop10Part2Path_length n hn
  change cyclicVert (net.roundTripArrowWalk w) t = _
  rw [cyclicVert_roundTripArrowWalk_le net w (by rw [hwlen]; omega)]
  change (prop10Part2Path n hn).getVert t = _
  rw [prop10Part2Path_getVert n hn t (by omega)]
  have h0 : t ≠ 0 := by omega
  have h1 : t ≠ 1 := by omega
  simp only [h0, h1, ht2, ↓reduceIte, ↓reduceDIte]

private lemma prop10Part2_cyclicSegLen_clq {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    {a b : ℕ} (ha : 2 ≤ a) (_hab : a ≤ b) (hb : b ≤ (prop10Part2CliqueChain n).length + 1) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    cyclicSegLen net.toDigraphNetwork c a b =
      ((b - a : ℕ) : ℝ) * ((d - prop10Part2Delta n d) / (n : ℝ)) := by
  dsimp only
  rw [cyclicSegLen_def]
  have hstep : ∀ r ∈ Finset.Ico a b,
      cyclicStepLen (prop10Part2Network hn hd).toDigraphNetwork
        ((prop10Part2Network hn hd).roundTripArrowWalk (prop10Part2Path n hn)) r =
        (d - prop10Part2Delta n d) / (n : ℝ) := fun r hr ↦ by
    rw [Finset.mem_Ico] at hr
    exact prop10Part2_stepLen_le_clq hn hd (by omega) (by omega)
  rw [Finset.sum_congr rfl hstep, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

lemma prop10Part2_aggCutFamily_clique {n : ℕ} (hn : 2 ≤ n) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 ≤ flow) (S₀ : Finset (Fin (2 * n))) (hS₀ : S₀.card = n) :
    S₀.image (p2vc n) ∈ (prop10Part2Demand hn hd flow hflow).aggCutFamily d := by
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  let c := net.roundTripArrowWalk w
  let q : FRLPDemand net := prop10Part2Demand hn hd flow hflow
  have hq : q.paths = {w} := rfl
  rw [q.aggCutFamily_singleton d hq]
  change S₀.image (p2vc n) ∈ net.walkCutFamily d w
  rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff]
  have hwlen : w.length = (prop10Part2CliqueChain n).length + 3 := prop10Part2Path_length n hn
  have hclen : c.length = 2 * ((prop10Part2CliqueChain n).length + 3) := by
    change (net.roundTripArrowWalk w).length = _
    rw [net.roundTripArrowWalk_length, hwlen]
  have hcpos : 0 < c.length := by rw [hclen]; omega
  obtain ⟨start, hstart_ge, hstart_lt, htake⟩ := prop10Part2CliqueChain_covers hn S₀ hS₀
  have hL_ge := prop10Part2CliqueChain_length_ge hn
  let i₀ : ℕ := 2 + (start + n - 1)
  have hi₀_ge : 2 + start ≤ i₀ := by omega
  have hi₀_le : i₀ ≤ (prop10Part2CliqueChain n).length := by omega
  have hi₀_lt : i₀ < c.length := by rw [hclen]; omega
  refine Or.inr ⟨hcpos, ⟨i₀, hi₀_lt⟩, ?_⟩
  obtain ⟨_, _, _, _, hsum_gt, _, _, _, _⟩ := prop10Part2Delta_spec hn hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  ext v
  rw [mem_cycleCut_iff, Finset.mem_image]
  constructor
  · rintro ⟨m, hm_lt, hseg_le, rfl⟩
    have hm_n : m < n := by
      by_contra hm_ge
      have hm_le : n ≤ m := Nat.le_of_not_lt hm_ge
      have hsub_le : c.length + i₀ - m ≤ c.length + i₀ - n := by omega
      have hmono := cyclicSegLen_mono_left net.toDigraphNetwork c (b := c.length + i₀ + 1) hsub_le
      have hmod : (c.length + i₀ - n) % c.length = (i₀ - n) % c.length := by
        rw [show c.length + i₀ - n = (i₀ - n) + c.length by omega, Nat.add_mod_right]
      have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod (n + 1)
      rw [show c.length + i₀ - n + (n + 1) = c.length + i₀ + 1 by omega,
        show i₀ - n + (n + 1) = i₀ + 1 by omega] at hcong
      have hclq := prop10Part2_cyclicSegLen_clq hn hd (a := i₀ - n) (b := i₀ + 1)
        (by omega) (by omega) (by omega)
      change cyclicSegLen net.toDigraphNetwork c (i₀ - n) (i₀ + 1) =
        (((i₀ + 1 - (i₀ - n) : ℕ) : ℝ)) * ((d - prop10Part2Delta n d) / n) at hclq
      have hcast : ((i₀ + 1 - (i₀ - n) : ℕ) : ℝ) = (n : ℝ) + 1 := by
        have hnat : i₀ + 1 - (i₀ - n) = n + 1 := by omega
        exact_mod_cast hnat
      rw [hcong, hclq, hcast] at hmono
      linarith [hmono.trans hseg_le]
    have hidx_eq : c.length + i₀ - m = (i₀ - m) + c.length := by omega
    have hvert := prop10Part2_cyclicVert_clq hn hd (t := i₀ - m) (by omega) (by omega)
    change cyclicVert c (i₀ - m) = _ at hvert
    have hmemL :
        (prop10Part2CliqueChain n)[i₀ - m - 2]'(by omega) ∈ S₀ := by
      let k := n - 1 - m
      have hk_lt : k < n := by omega
      have hk_len : k < S₀.toList.length := by rw [Finset.length_toList, hS₀]; exact hk_lt
      have hk_take : k < (((prop10Part2CliqueChain n).drop start).take n).length := by
        rw [htake]; exact hk_len
      have hget := List.getElem_of_eq htake hk_take
      rw [List.getElem_take, List.getElem_drop] at hget
      have hidx2 : i₀ - m - 2 = start + k := by omega
      have hmem_toList : S₀.toList[k]'hk_len ∈ S₀.toList := List.getElem_mem hk_len
      rw [← hget] at hmem_toList
      rw [Finset.mem_toList] at hmem_toList
      simpa only [hidx2] using hmem_toList
    refine ⟨(prop10Part2CliqueChain n)[i₀ - m - 2]'(by omega), hmemL, ?_⟩
    rw [hidx_eq, cyclicVert_add_length, hvert]
  · rintro ⟨a, haS₀, rfl⟩
    have ha_toList : a ∈ S₀.toList := Finset.mem_toList.mpr haS₀
    obtain ⟨k, hk_len, hka⟩ := List.mem_iff_getElem.mp ha_toList
    have hk_lt : k < n := by rw [Finset.length_toList, hS₀] at hk_len; exact hk_len
    let m := n - 1 - k
    have hm_lt_n : m < n := by omega
    have hm_lt_c : m < c.length := by rw [hclen]; omega
    have hmod : (c.length + i₀ - m) % c.length = (i₀ - m) % c.length := by
      rw [show c.length + i₀ - m = (i₀ - m) + c.length by omega, Nat.add_mod_right]
    have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod (m + 1)
    rw [show c.length + i₀ - m + (m + 1) = c.length + i₀ + 1 by omega,
      show i₀ - m + (m + 1) = i₀ + 1 by omega] at hcong
    have hclq := prop10Part2_cyclicSegLen_clq hn hd (a := i₀ - m) (b := i₀ + 1)
      (by omega) (by omega) (by omega)
    change cyclicSegLen net.toDigraphNetwork c (i₀ - m) (i₀ + 1) =
      (((i₀ + 1 - (i₀ - m) : ℕ) : ℝ)) * ((d - prop10Part2Delta n d) / n) at hclq
    obtain ⟨hposδ, _, h2n1δ, _, _, _, _, _, _⟩ := prop10Part2Delta_spec hn hd
    have hd_sub_nn : 0 ≤ (d - prop10Part2Delta n d) / n :=
      div_nonneg (by linarith) hn_pos.le
    have hm_cast : ((i₀ + 1 - (i₀ - m) : ℕ) : ℝ) ≤ (n : ℝ) := by
      have hnat : i₀ + 1 - (i₀ - m) ≤ n := by omega
      exact_mod_cast hnat
    have hseg_le :
        cyclicSegLen net.toDigraphNetwork c (c.length + i₀ - m) (c.length + i₀ + 1) ≤ d := by
      rw [hcong, hclq]
      calc ((i₀ + 1 - (i₀ - m) : ℕ) : ℝ) * ((d - prop10Part2Delta n d) / n)
          ≤ (n : ℝ) * ((d - prop10Part2Delta n d) / n) :=
            mul_le_mul_of_nonneg_right hm_cast hd_sub_nn
        _ = d - prop10Part2Delta n d := mul_div_cancel₀ _ hn_ne
        _ ≤ d := by linarith
    have hk_take : k < (((prop10Part2CliqueChain n).drop start).take n).length := by
      rw [htake]; exact hk_len
    have hget := List.getElem_of_eq htake hk_take
    rw [List.getElem_take, List.getElem_drop] at hget
    have hidx2 : i₀ - m - 2 = start + k := by omega
    have hvert := prop10Part2_cyclicVert_clq hn hd (t := i₀ - m) (by omega) (by omega)
    change cyclicVert c (i₀ - m) = _ at hvert
    refine ⟨m, hm_lt_c, hseg_le, ?_⟩
    rw [show c.length + i₀ - m = (i₀ - m) + c.length by omega, cyclicVert_add_length, hvert]
    congr 1
    calc (prop10Part2CliqueChain n)[i₀ - m - 2]'(by omega)
        = (prop10Part2CliqueChain n)[start + k]'(by omega) := by congr 1
      _ = S₀.toList[k]'hk_len := hget
      _ = a := hka

private lemma prop10Part2_stepLen_zero {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    cyclicStepLen net.toDigraphNetwork c 0 = d - prop10Part2Delta n d := by
  dsimp only
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  have hwlen : w.length = (prop10Part2CliqueChain n).length + 3 := prop10Part2Path_length n hn
  change cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) 0 = _
  rw [cyclicStepLen_roundTripArrowWalk_lt net w (by rw [hwlen]; omega)]
  change net.edgeLen ((prop10Part2Path n hn).getVert 0) ((prop10Part2Path n hn).getVert 1) = _
  rw [prop10Part2Path_getVert n hn 0 (by omega), prop10Part2Path_getVert n hn 1 (by omega)]
  simp only [↓reduceIte, Nat.one_ne_zero]
  change prop10Part2EdgeLen n d (p2v0 n) (p2v1 n) = _
  simp [prop10Part2EdgeLen, p2v0, p2v1]

private lemma prop10Part2_stepLen_one {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    cyclicStepLen net.toDigraphNetwork c 1 = 2 * prop10Part2Delta n d := by
  dsimp only
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  have hwlen : w.length = (prop10Part2CliqueChain n).length + 3 := prop10Part2Path_length n hn
  change cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) 1 = _
  rw [cyclicStepLen_roundTripArrowWalk_lt net w (by rw [hwlen]; omega)]
  change net.edgeLen ((prop10Part2Path n hn).getVert 1) ((prop10Part2Path n hn).getVert 2) = _
  rw [prop10Part2Path_getVert n hn 1 (by omega), prop10Part2Path_getVert n hn 2 (by omega)]
  have h1 : (2 : ℕ) ≠ 0 := by omega
  have h2 : (2 : ℕ) ≠ 1 := by omega
  have h3 : 2 ≤ (prop10Part2CliqueChain n).length + 1 := by
    have := prop10Part2CliqueChain_length_ge hn; omega
  simp only [Nat.one_ne_zero, ↓reduceIte, h1, h2, h3, ↓reduceDIte]
  exact prop10Part2_edgeLen_eq_1_vc0 hn hd

private lemma prop10Part2_stepLen_lastClq {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    cyclicStepLen net.toDigraphNetwork c ((prop10Part2CliqueChain n).length + 1) =
      2 * prop10Part2Delta n d := by
  dsimp only
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  have hwlen : w.length = (prop10Part2CliqueChain n).length + 3 := prop10Part2Path_length n hn
  have hL_ge := prop10Part2CliqueChain_length_ge hn
  change cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) _ = _
  rw [cyclicStepLen_roundTripArrowWalk_lt net w (by rw [hwlen]; omega)]
  change net.edgeLen ((prop10Part2Path n hn).getVert ((prop10Part2CliqueChain n).length + 1))
    ((prop10Part2Path n hn).getVert ((prop10Part2CliqueChain n).length + 2)) = _
  rw [prop10Part2Path_getVert n hn _ (by omega), prop10Part2Path_getVert n hn _ (by omega)]
  have ha : (prop10Part2CliqueChain n).length + 1 ≠ 0 := by omega
  have hb : (prop10Part2CliqueChain n).length + 1 ≠ 1 := by omega
  have hc' : (prop10Part2CliqueChain n).length + 1 ≤ (prop10Part2CliqueChain n).length + 1 :=
    le_rfl
  have hd' : (prop10Part2CliqueChain n).length + 2 ≠ 0 := by omega
  have he : (prop10Part2CliqueChain n).length + 2 ≠ 1 := by omega
  have hf : ¬ (prop10Part2CliqueChain n).length + 2 ≤ (prop10Part2CliqueChain n).length + 1 := by
    omega
  simp only [ha, hb, hc', hd', he, hf, ↓reduceIte, ↓reduceDIte]
  simpa [Nat.add_sub_cancel] using prop10Part2_edgeLen_eq_vclast_2n2 hn hd

private lemma prop10Part2_stepLen_end {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    cyclicStepLen net.toDigraphNetwork c ((prop10Part2CliqueChain n).length + 2) =
      d - prop10Part2Delta n d := by
  dsimp only
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  have hwlen : w.length = (prop10Part2CliqueChain n).length + 3 := prop10Part2Path_length n hn
  have hL_ge := prop10Part2CliqueChain_length_ge hn
  change cyclicStepLen net.toDigraphNetwork (net.roundTripArrowWalk w) _ = _
  rw [cyclicStepLen_roundTripArrowWalk_lt net w (by rw [hwlen]; omega)]
  change net.edgeLen ((prop10Part2Path n hn).getVert ((prop10Part2CliqueChain n).length + 2))
    ((prop10Part2Path n hn).getVert ((prop10Part2CliqueChain n).length + 3)) = _
  rw [prop10Part2Path_getVert n hn _ (by omega), prop10Part2Path_getVert n hn _ (by omega)]
  have ha : (prop10Part2CliqueChain n).length + 2 ≠ 0 := by omega
  have hb : (prop10Part2CliqueChain n).length + 2 ≠ 1 := by omega
  have hc' : ¬ (prop10Part2CliqueChain n).length + 2 ≤ (prop10Part2CliqueChain n).length + 1 := by
    omega
  have hd' : (prop10Part2CliqueChain n).length + 3 ≠ 0 := by omega
  have he : (prop10Part2CliqueChain n).length + 3 ≠ 1 := by omega
  have hf : ¬ (prop10Part2CliqueChain n).length + 3 ≤ (prop10Part2CliqueChain n).length + 1 := by
    omega
  have hg : (prop10Part2CliqueChain n).length + 3 ≠ (prop10Part2CliqueChain n).length + 2 := by
    omega
  simp only [ha, hb, hc', hd', he, hf, hg, ↓reduceIte, ↓reduceDIte]
  change prop10Part2EdgeLen n d (p2v2n2 n) (p2v2n3 n) = _
  dsimp only [prop10Part2EdgeLen, p2v2n2, p2v2n3]
  exact ite_eq_left (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))

private noncomputable def prop10Part2WitnessX (n : ℕ) (v : Fin (2 * n + 4)) : ℝ :=
  if v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 * n + 2 ∨ v.1 = 2 * n + 3 then 1 else 1 / (n : ℝ)

private lemma prop10Part2WitnessX_mem {n : ℕ} (hn : 2 ≤ n) :
    prop10Part2WitnessX n ∈ budgetBox (Fin (2 * n + 4)) 6 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  refine mem_budgetBox_iff.mpr ⟨mem_unitBox_iff.mpr fun v ↦ ?_, ?_⟩
  · dsimp only [prop10Part2WitnessX]
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))⟩
  · let g : ℕ → ℝ := fun k ↦
      if k = 0 ∨ k = 1 ∨ k = 2 * n + 2 ∨ k = 2 * n + 3 then 1 else 1 / (n : ℝ)
    have hsum_eq : ∑ v : Fin (2 * n + 4), prop10Part2WitnessX n v =
        ∑ k ∈ Finset.range (2 * n + 4), g k := by
      rw [← Fin.sum_univ_eq_sum_range g (2 * n + 4)]
      exact Finset.sum_congr rfl fun v _ ↦ rfl
    rw [hsum_eq, show 2 * n + 4 = (2 * n + 2) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * n + 2),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < 2 * n + 2)]
    have hg0 : g 0 = 1 := by simp [g]
    have hg1 : g 1 = 1 := by simp [g]
    have hg2 : g (2 * n + 2) = 1 := by simp [g]
    have hg3 : g (2 * n + 2 + 1) = 1 := by simp [g, show 2 * n + 2 + 1 = 2 * n + 3 by omega]
    have hmid : ∑ k ∈ Finset.Ico (1 + 1) (2 * n + 2), g k = 2 := by
      have hcongr : ∀ k ∈ Finset.Ico (1 + 1) (2 * n + 2), g k = 1 / (n : ℝ) := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        have hnot : ¬ (k = 0 ∨ k = 1 ∨ k = 2 * n + 2 ∨ k = 2 * n + 3) := by omega
        simp [g, hnot]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico,
        show 2 * n + 2 - (1 + 1) = 2 * n by omega, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
        mul_one_div, mul_div_cancel_right₀ _ hn_ne]
    rw [hg0, hg1, hg2, hg3, hmid]; norm_num

private lemma prop10Part2WitnessX_cut_ge_one {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d) :
    let net := prop10Part2Network hn hd
    let c := net.roundTripArrowWalk (prop10Part2Path n hn)
    ∀ i : Fin c.length,
      1 ≤ ∑ j ∈ cycleCut net.toDigraphNetwork d c i, prop10Part2WitnessX n j := by
  dsimp only
  let net := prop10Part2Network hn hd
  let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
  let c := net.roundTripArrowWalk w
  let L := prop10Part2CliqueChain n
  let M := L.length
  have hM_eq : M = (prop10Part2CliqueChain n).length := rfl
  have hL_ge : 2 * n ≤ M := prop10Part2CliqueChain_length_ge hn
  have hdistL := prop10Part2CliqueChain_localDistinct hn
  have hwlen : w.length = M + 3 := prop10Part2Path_length n hn
  have hclen : c.length = 2 * (M + 3) := by
    change (net.roundTripArrowWalk w).length = _
    rw [net.roundTripArrowWalk_length, hwlen]
  have hcpos : 0 < c.length := by rw [hclen]; omega
  obtain ⟨hposδ, _, h2n1δ, hsum_le, _, h2d_sub, hsub_le, _, hclq_le⟩ :=
    prop10Part2Delta_spec hn hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hd_sub_nn : 0 ≤ (d - prop10Part2Delta n d) / n := div_nonneg (by linarith) hn_pos.le
  have hx_nn : ∀ v, 0 ≤ prop10Part2WitnessX n v := fun v ↦ by
    dsimp only [prop10Part2WitnessX]; split_ifs <;> positivity
  have hx_endpoint : ∀ {i : Fin c.length} {v : Fin (2 * n + 4)},
      v.1 = 0 ∨ v.1 = 1 ∨ v.1 = 2 * n + 2 ∨ v.1 = 2 * n + 3 →
      v ∈ cycleCut net.toDigraphNetwork d c i →
      1 ≤ ∑ j ∈ cycleCut net.toDigraphNetwork d c i, prop10Part2WitnessX n j := by
    intro i v hv hmem
    have hxv : prop10Part2WitnessX n v = 1 := by
      dsimp only [prop10Part2WitnessX]
      exact ite_eq_left hv
    calc (1 : ℝ) = prop10Part2WitnessX n v := hxv.symm
      _ ≤ ∑ j ∈ cycleCut net.toDigraphNetwork d c i, prop10Part2WitnessX n j :=
          Finset.single_le_sum (fun j _ ↦ hx_nn j) hmem
  have hx_clq_window : ∀ {i : Fin c.length} (f : Fin n → Fin (2 * n)),
      Function.Injective f →
      (∀ m : Fin n, p2vc n (f m) ∈ cycleCut net.toDigraphNetwork d c i) →
      1 ≤ ∑ j ∈ cycleCut net.toDigraphNetwork d c i, prop10Part2WitnessX n j := by
    intro i f hf_inj hf_mem
    let S : Finset (Fin (2 * n + 4)) := Finset.univ.image (fun m : Fin n ↦ p2vc n (f m))
    have hS_sub : S ⊆ cycleCut net.toDigraphNetwork d c i := by
      intro v hv
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      exact hf_mem m
    have hinj : Function.Injective (fun m : Fin n ↦ p2vc n (f m)) :=
      (p2vc_injective n).comp hf_inj
    have hS_sum : ∑ j ∈ S, prop10Part2WitnessX n j = 1 := by
      rw [Finset.sum_image (fun a _ b _ h ↦ hinj h)]
      have hconst : ∀ m ∈ (Finset.univ : Finset (Fin n)),
          prop10Part2WitnessX n (p2vc n (f m)) = 1 / (n : ℝ) := fun m _ ↦ by
        have hnot : ¬ ((p2vc n (f m)).1 = 0 ∨ (p2vc n (f m)).1 = 1 ∨
            (p2vc n (f m)).1 = 2 * n + 2 ∨ (p2vc n (f m)).1 = 2 * n + 3) := by
          dsimp [p2vc]; omega
        dsimp only [prop10Part2WitnessX]
        exact ite_eq_right hnot
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div, div_self hn_ne]
    calc (1 : ℝ) = ∑ j ∈ S, prop10Part2WitnessX n j := hS_sum.symm
      _ ≤ ∑ j ∈ cycleCut net.toDigraphNetwork d c i, prop10Part2WitnessX n j :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun j _ _ ↦ hx_nn j
  intro i
  have hi_lt : i.1 < 2 * (M + 3) := lt_of_lt_of_eq i.2 hclen
  by_cases hc0 : i.1 = 0
  · refine hx_endpoint (v := p2v0 n) (Or.inl rfl) (mem_cycleCut_iff.mpr ⟨0, hcpos, ?_, ?_⟩)
    · have hmod : (c.length + i.1 - 0) % c.length = 0 % c.length := by
        rw [hc0, Nat.sub_zero, add_zero, Nat.mod_self, Nat.zero_mod]
      have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod 1
      rw [hc0, Nat.sub_zero, add_zero, zero_add] at hcong
      rw [hc0, Nat.sub_zero, add_zero, hcong, cyclicSegLen_eq_add_succ _ _ (Nat.le_refl 0),
        cyclicSegLen_self, zero_add, prop10Part2_stepLen_zero hn hd]
      exact hsub_le
    · rw [hc0, Nat.sub_zero, add_zero, show c.length = 0 + c.length by omega,
        cyclicVert_add_length, cyclicVert_zero]
  · by_cases hcB : i.1 ≤ n
    · refine hx_endpoint (v := p2v1 n) (Or.inr (Or.inl rfl))
        (mem_cycleCut_iff.mpr ⟨i.1 - 1, by omega, ?_, ?_⟩)
      · have hmod : (c.length + i.1 - (i.1 - 1)) % c.length = 1 % c.length := by
          rw [show c.length + i.1 - (i.1 - 1) = 1 + c.length by omega, Nat.add_mod_right]
        have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod i.1
        rw [show c.length + i.1 - (i.1 - 1) + i.1 = c.length + i.1 + 1 by omega] at hcong
        rw [hcong, show 1 + i.1 = i.1 + 1 by omega, cyclicSegLen_def,
          Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < i.1 + 1)]
        have hs1 := prop10Part2_stepLen_one hn hd
        change cyclicStepLen net.toDigraphNetwork c 1 = 2 * prop10Part2Delta n d at hs1
        have hclq := prop10Part2_cyclicSegLen_clq hn hd (a := 2) (b := i.1 + 1)
          (by omega) (by omega) (by omega)
        change cyclicSegLen net.toDigraphNetwork c 2 (i.1 + 1) = _ at hclq
        rw [cyclicSegLen_def] at hclq
        rw [hs1, hclq]
        have hcast : ((i.1 + 1 - 2 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
          have h1 : i.1 + 1 - 2 + 1 ≤ n := by omega
          have h2 : ((i.1 + 1 - 2 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        nlinarith [mul_le_mul_of_nonneg_right hcast hd_sub_nn]
      · rw [show c.length + i.1 - (i.1 - 1) = 1 + c.length by omega, cyclicVert_add_length,
          cyclicVert_roundTripArrowWalk_le net w (by rw [hwlen]; omega)]
        change (prop10Part2Path n hn).getVert 1 = p2v1 n
        rw [prop10Part2Path_getVert n hn 1 (by omega)]
        simp [p2v1]
    · by_cases hcC : i.1 ≤ M
      · refine hx_clq_window (fun m ↦ L[i.1 - m.1 - 2]'(by omega))
          (fun m₁ m₂ heq ↦ Fin.ext (by
            by_contra hne
            rcases Nat.lt_or_gt_of_ne hne with hm | hm
            · exact hdistL (i.1 - m₂.1 - 2) (i.1 - m₁.1 - 2) (by omega) (by omega)
                (by omega) (by omega) heq.symm
            · exact hdistL (i.1 - m₁.1 - 2) (i.1 - m₂.1 - 2) (by omega) (by omega)
                (by omega) (by omega) heq))
          fun m ↦ mem_cycleCut_iff.mpr ⟨m.1, by omega, ?_, ?_⟩
        · have hmod : (c.length + i.1 - m.1) % c.length = (i.1 - m.1) % c.length := by
            rw [show c.length + i.1 - m.1 = (i.1 - m.1) + c.length by omega, Nat.add_mod_right]
          have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod (m.1 + 1)
          rw [show c.length + i.1 - m.1 + (m.1 + 1) = c.length + i.1 + 1 by omega,
            show i.1 - m.1 + (m.1 + 1) = i.1 + 1 by omega] at hcong
          have hclq := prop10Part2_cyclicSegLen_clq hn hd (a := i.1 - m.1) (b := i.1 + 1)
            (by omega) (by omega) (by omega)
          change cyclicSegLen net.toDigraphNetwork c (i.1 - m.1) (i.1 + 1) = _ at hclq
          have hm_cast : ((i.1 + 1 - (i.1 - m.1) : ℕ) : ℝ) ≤ (n : ℝ) := by
            have hnat : i.1 + 1 - (i.1 - m.1) ≤ n := by omega
            exact_mod_cast hnat
          rw [hcong, hclq]
          calc ((i.1 + 1 - (i.1 - m.1) : ℕ) : ℝ) * ((d - prop10Part2Delta n d) / n)
              ≤ (n : ℝ) * ((d - prop10Part2Delta n d) / n) :=
                mul_le_mul_of_nonneg_right hm_cast hd_sub_nn
            _ = d - prop10Part2Delta n d := mul_div_cancel₀ _ hn_ne
            _ ≤ d := hsub_le
        · rw [show c.length + i.1 - m.1 = (i.1 - m.1) + c.length by omega, cyclicVert_add_length]
          exact prop10Part2_cyclicVert_clq hn hd (t := i.1 - m.1) (by omega) (by omega)
      · by_cases hcD : i.1 = M + 1
        · refine hx_clq_window (fun m ↦ L[M - 1 - m.1]'(by omega))
            (fun m₁ m₂ heq ↦ Fin.ext (by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hm | hm
              · exact hdistL (M - 1 - m₂.1) (M - 1 - m₁.1) (by omega) (by omega)
                  (by omega) (by omega) heq.symm
              · exact hdistL (M - 1 - m₁.1) (M - 1 - m₂.1) (by omega) (by omega)
                  (by omega) (by omega) heq))
            fun m ↦ mem_cycleCut_iff.mpr ⟨m.1, by omega, ?_, ?_⟩
          · have hmod : (c.length + i.1 - m.1) % c.length = (M + 1 - m.1) % c.length := by
              rw [hcD, show c.length + (M + 1) - m.1 = (M + 1 - m.1) + c.length by omega,
                Nat.add_mod_right]
            have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod (m.1 + 1)
            rw [show c.length + i.1 - m.1 + (m.1 + 1) = c.length + i.1 + 1 by omega,
              show M + 1 - m.1 + (m.1 + 1) = (M + 1) + 1 by omega] at hcong
            rw [hcong, cyclicSegLen_eq_add_succ _ _ (by omega : M + 1 - m.1 ≤ M + 1)]
            have hsl := prop10Part2_stepLen_lastClq hn hd
            change cyclicStepLen net.toDigraphNetwork c (M + 1) = 2 * prop10Part2Delta n d at hsl
            have hclq := prop10Part2_cyclicSegLen_clq hn hd (a := M + 1 - m.1) (b := M + 1)
              (by omega) (by omega) (by omega)
            change cyclicSegLen net.toDigraphNetwork c (M + 1 - m.1) (M + 1) = _ at hclq
            rw [hsl, hclq]
            have hcast : ((M + 1 - (M + 1 - m.1) : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
              have h1 : M + 1 - (M + 1 - m.1) + 1 ≤ n := by omega
              have h2 : ((M + 1 - (M + 1 - m.1) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
              linarith
            nlinarith [mul_le_mul_of_nonneg_right hcast hd_sub_nn]
          · rw [hcD, show c.length + (M + 1) - m.1 = (M + 1 - m.1) + c.length by omega,
              cyclicVert_add_length]
            have hvert := prop10Part2_cyclicVert_clq hn hd (t := M + 1 - m.1) (by omega) (by omega)
            change cyclicVert c (M + 1 - m.1) = _ at hvert
            rw [hvert]; congr 2; omega
        · by_cases hcE : i.1 = M + 2
          · refine hx_endpoint (v := p2v2n2 n) (Or.inr (Or.inr (Or.inl rfl)))
              (mem_cycleCut_iff.mpr ⟨0, hcpos, ?_, ?_⟩)
            · have hmod : (c.length + i.1 - 0) % c.length = (M + 2) % c.length := by
                rw [hcE, Nat.sub_zero, add_comm c.length, Nat.add_mod_right]
              have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod 1
              rw [hcE, Nat.sub_zero] at hcong
              rw [hcE, Nat.sub_zero, hcong, cyclicSegLen_eq_add_succ _ _ (le_refl _),
                cyclicSegLen_self, zero_add, prop10Part2_stepLen_end hn hd]
              exact hsub_le
            · rw [hcE, Nat.sub_zero, add_comm c.length, cyclicVert_add_length,
                cyclicVert_roundTripArrowWalk_le net w (by rw [hwlen]; omega)]
              change (prop10Part2Path n hn).getVert (M + 2) = p2v2n2 n
              rw [prop10Part2Path_getVert n hn (M + 2) (by omega)]
              have ha : M + 2 ≠ 0 := by omega
              have hb : M + 2 ≠ 1 := by omega
              have hc' : ¬ M + 2 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
              have hd' : M + 2 = (prop10Part2CliqueChain n).length + 2 := by omega
              rw [ite_eq_right ha, ite_eq_right hb, dite_eq_right hc', ite_eq_left hd']
          · by_cases hcF : i.1 = M + 3
            · refine hx_endpoint (v := p2v2n3 n) (Or.inr (Or.inr (Or.inr rfl)))
                (mem_cycleCut_iff.mpr ⟨0, hcpos, ?_, ?_⟩)
              · have hmod : (c.length + i.1 - 0) % c.length = (M + 3) % c.length := by
                  rw [hcF, Nat.sub_zero, add_comm c.length, Nat.add_mod_right]
                have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod 1
                rw [hcF, Nat.sub_zero] at hcong
                rw [hcF, Nat.sub_zero, hcong, cyclicSegLen_eq_add_succ _ _ (le_refl _),
                  cyclicSegLen_self, zero_add]
                have hret := prop10Part2_stepLen_eq_fwd_ret hn hd (t := 0) (by omega)
                change cyclicStepLen net.toDigraphNetwork c (M + 3 + 0) =
                  cyclicStepLen net.toDigraphNetwork c (M + 2 - 0) at hret
                rw [add_zero, Nat.sub_zero] at hret
                rw [hret, prop10Part2_stepLen_end hn hd]
                exact hsub_le
              · rw [hcF, Nat.sub_zero, add_comm c.length, cyclicVert_add_length,
                  cyclicVert_roundTripArrowWalk_le net w hwlen.ge]
                change (prop10Part2Path n hn).getVert (M + 3) = p2v2n3 n
                rw [prop10Part2Path_getVert n hn (M + 3) (by omega)]
                have ha : M + 3 ≠ 0 := by omega
                have hb : M + 3 ≠ 1 := by omega
                have hc' : ¬ M + 3 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
                have hd' : M + 3 ≠ (prop10Part2CliqueChain n).length + 2 := by omega
                rw [ite_eq_right ha, ite_eq_right hb, dite_eq_right hc', ite_eq_right hd']
            · by_cases hcG : i.1 ≤ M + 3 + n
              · refine hx_endpoint (v := p2v2n2 n) (Or.inr (Or.inr (Or.inl rfl)))
                  (mem_cycleCut_iff.mpr ⟨i.1 - (M + 4), by omega, ?_, ?_⟩)
                · have hmod : (c.length + i.1 - (i.1 - (M + 4))) % c.length =
                      (M + 4) % c.length := by
                    rw [show c.length + i.1 - (i.1 - (M + 4)) = (M + 4) + c.length by omega,
                      Nat.add_mod_right]
                  have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod (i.1 - (M + 3))
                  rw [show c.length + i.1 - (i.1 - (M + 4)) + (i.1 - (M + 3)) =
                      c.length + i.1 + 1 by omega,
                    show M + 4 + (i.1 - (M + 3)) = i.1 + 1 by omega] at hcong
                  rw [hcong, cyclicSegLen_def,
                    Finset.sum_eq_sum_Ico_succ_bot (by omega : M + 4 < i.1 + 1)]
                  have hret1 := prop10Part2_stepLen_eq_fwd_ret hn hd (t := 1) (by omega)
                  change cyclicStepLen net.toDigraphNetwork c (M + 3 + 1) =
                    cyclicStepLen net.toDigraphNetwork c (M + 2 - 1) at hret1
                  rw [show M + 3 + 1 = M + 4 by omega, show M + 2 - 1 = M + 1 by omega] at hret1
                  have hsl := prop10Part2_stepLen_lastClq hn hd
                  change cyclicStepLen net.toDigraphNetwork c (M + 1) =
                    2 * prop10Part2Delta n d at hsl
                  have hrest : ∀ r ∈ Finset.Ico (M + 5) (i.1 + 1),
                      cyclicStepLen net.toDigraphNetwork c r =
                        (d - prop10Part2Delta n d) / n := fun r hr ↦ by
                    rw [Finset.mem_Ico] at hr
                    let t := r - (M + 3)
                    have ht_eq : t = r - (M + 3) := rfl
                    have hreq : r = M + 3 + t := by omega
                    have hret := prop10Part2_stepLen_eq_fwd_ret hn hd (t := t) (by omega)
                    change cyclicStepLen net.toDigraphNetwork c (M + 3 + t) =
                      cyclicStepLen net.toDigraphNetwork c (M + 2 - t) at hret
                    rw [← hreq] at hret
                    rw [hret]
                    exact prop10Part2_stepLen_le_clq hn hd (by omega) (by omega)
                  rw [hret1, hsl, show M + 4 + 1 = M + 5 by omega,
                    Finset.sum_congr rfl hrest, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                  have hcast : ((i.1 + 1 - (M + 5) : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
                    have h1 : i.1 + 1 - (M + 5) + 1 ≤ n := by omega
                    have h2 : ((i.1 + 1 - (M + 5) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
                    linarith
                  nlinarith [mul_le_mul_of_nonneg_right hcast hd_sub_nn]
                · rw [show c.length + i.1 - (i.1 - (M + 4)) = (M + 4) + c.length by omega,
                    cyclicVert_add_length,
                    show M + 4 = w.length + 1 by omega,
                    cyclicVert_roundTripArrowWalk_add net w (by rw [hwlen]; omega),
                    show w.length - 1 = M + 2 by omega]
                  change (prop10Part2Path n hn).getVert (M + 2) = p2v2n2 n
                  rw [prop10Part2Path_getVert n hn (M + 2) (by omega)]
                  have ha : M + 2 ≠ 0 := by omega
                  have hb : M + 2 ≠ 1 := by omega
                  have hc' : ¬ M + 2 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
                  have hd' : M + 2 = (prop10Part2CliqueChain n).length + 2 := by omega
                  rw [ite_eq_right ha, ite_eq_right hb, dite_eq_right hc', ite_eq_left hd']
              · by_cases hcH : i.1 ≤ 2 * M + 3
                · let t := i.1 - (M + 3)
                  have ht_eq : t = i.1 - (M + 3) := rfl
                  refine hx_clq_window (fun m ↦ L[M + 1 - t + m.1]'(by omega))
                    (fun m₁ m₂ heq ↦ Fin.ext (by
                      by_contra hne
                      rcases Nat.lt_or_gt_of_ne hne with hm | hm
                      · exact hdistL (M + 1 - t + m₁.1) (M + 1 - t + m₂.1) (by omega) (by omega)
                          (by omega) (by omega) heq
                      · exact hdistL (M + 1 - t + m₂.1) (M + 1 - t + m₁.1) (by omega) (by omega)
                          (by omega) (by omega) heq.symm))
                    fun m ↦ mem_cycleCut_iff.mpr ⟨m.1, by omega, ?_, ?_⟩
                  · have hmod : (c.length + i.1 - m.1) % c.length = (i.1 - m.1) % c.length := by
                      rw [show c.length + i.1 - m.1 = (i.1 - m.1) + c.length by omega,
                        Nat.add_mod_right]
                    have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod (m.1 + 1)
                    rw [show c.length + i.1 - m.1 + (m.1 + 1) = c.length + i.1 + 1 by omega,
                      show i.1 - m.1 + (m.1 + 1) = i.1 + 1 by omega] at hcong
                    have hstep : ∀ r ∈ Finset.Ico (i.1 - m.1) (i.1 + 1),
                        cyclicStepLen net.toDigraphNetwork c r =
                          (d - prop10Part2Delta n d) / n := fun r hr ↦ by
                      rw [Finset.mem_Ico] at hr
                      let u := r - (M + 3)
                      have hu_eq : u = r - (M + 3) := rfl
                      have hreq : r = M + 3 + u := by omega
                      have hret := prop10Part2_stepLen_eq_fwd_ret hn hd (t := u) (by omega)
                      change cyclicStepLen net.toDigraphNetwork c (M + 3 + u) =
                        cyclicStepLen net.toDigraphNetwork c (M + 2 - u) at hret
                      rw [← hreq] at hret
                      rw [hret]
                      exact prop10Part2_stepLen_le_clq hn hd (by omega) (by omega)
                    rw [hcong, cyclicSegLen_def, Finset.sum_congr rfl hstep, Finset.sum_const,
                      Nat.card_Ico, nsmul_eq_mul]
                    have hm_cast : ((i.1 + 1 - (i.1 - m.1) : ℕ) : ℝ) ≤ (n : ℝ) := by
                      have hnat : i.1 + 1 - (i.1 - m.1) ≤ n := by omega
                      exact_mod_cast hnat
                    calc ((i.1 + 1 - (i.1 - m.1) : ℕ) : ℝ) * ((d - prop10Part2Delta n d) / n)
                        ≤ (n : ℝ) * ((d - prop10Part2Delta n d) / n) :=
                          mul_le_mul_of_nonneg_right hm_cast hd_sub_nn
                      _ = d - prop10Part2Delta n d := mul_div_cancel₀ _ hn_ne
                      _ ≤ d := hsub_le
                  · rw [show c.length + i.1 - m.1 = (i.1 - m.1) + c.length by omega,
                      cyclicVert_add_length,
                      show i.1 - m.1 = w.length + (t - m.1) by omega,
                      cyclicVert_roundTripArrowWalk_add net w (by rw [hwlen]; omega),
                      show w.length - (t - m.1) = M + 3 - t + m.1 by omega]
                    change (prop10Part2Path n hn).getVert (M + 3 - t + m.1) =
                      p2vc n L[M + 1 - t + m.1]
                    rw [prop10Part2Path_getVert n hn (M + 3 - t + m.1) (by omega)]
                    have ha : M + 3 - t + m.1 ≠ 0 := by omega
                    have hb : M + 3 - t + m.1 ≠ 1 := by omega
                    have hc' : M + 3 - t + m.1 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
                    rw [ite_eq_right ha, ite_eq_right hb, dite_eq_left hc']
                    dsimp only [L]
                    have ht_le : t ≤ M := by rw [ht_eq]; omega
                    congr 2; omega
                · by_cases hcI : i.1 = 2 * M + 4
                  · refine hx_clq_window (fun m ↦ L[m.1]'(by omega))
                      (fun m₁ m₂ heq ↦ Fin.ext (by
                        by_contra hne
                        rcases Nat.lt_or_gt_of_ne hne with hm | hm
                        · exact hdistL m₁.1 m₂.1 (by omega) (by omega) hm (by omega) heq
                        · exact hdistL m₂.1 m₁.1 (by omega) (by omega) hm (by omega) heq.symm))
                      fun m ↦ mem_cycleCut_iff.mpr ⟨m.1, by omega, ?_, ?_⟩
                    · have hmod : (c.length + i.1 - m.1) % c.length =
                          (2 * M + 4 - m.1) % c.length := by
                        rw [hcI, show c.length + (2 * M + 4) - m.1 =
                            (2 * M + 4 - m.1) + c.length by omega,
                          Nat.add_mod_right]
                      have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod (m.1 + 1)
                      rw [show c.length + i.1 - m.1 + (m.1 + 1) = c.length + i.1 + 1 by omega,
                        show 2 * M + 4 - m.1 + (m.1 + 1) = (2 * M + 4) + 1 by omega] at hcong
                      rw [hcong, cyclicSegLen_eq_add_succ _ _
                        (by omega : 2 * M + 4 - m.1 ≤ 2 * M + 4)]
                      have hret1 := prop10Part2_stepLen_eq_fwd_ret hn hd (t := M + 1) (by omega)
                      change cyclicStepLen net.toDigraphNetwork c (M + 3 + (M + 1)) =
                        cyclicStepLen net.toDigraphNetwork c (M + 2 - (M + 1)) at hret1
                      rw [show M + 3 + (M + 1) = 2 * M + 4 by omega,
                        show M + 2 - (M + 1) = 1 by omega] at hret1
                      have hsl := prop10Part2_stepLen_one hn hd
                      change cyclicStepLen net.toDigraphNetwork c 1 =
                        2 * prop10Part2Delta n d at hsl
                      have hrest : ∀ r ∈ Finset.Ico (2 * M + 4 - m.1) (2 * M + 4),
                          cyclicStepLen net.toDigraphNetwork c r =
                            (d - prop10Part2Delta n d) / n := fun r hr ↦ by
                        rw [Finset.mem_Ico] at hr
                        let u := r - (M + 3)
                        have hu_eq : u = r - (M + 3) := rfl
                        have hreq : r = M + 3 + u := by omega
                        have hret := prop10Part2_stepLen_eq_fwd_ret hn hd (t := u) (by omega)
                        change cyclicStepLen net.toDigraphNetwork c (M + 3 + u) =
                          cyclicStepLen net.toDigraphNetwork c (M + 2 - u) at hret
                        rw [← hreq] at hret
                        rw [hret]
                        exact prop10Part2_stepLen_le_clq hn hd (by omega) (by omega)
                      rw [hret1, hsl, cyclicSegLen_def, Finset.sum_congr rfl hrest,
                        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
                      have hcast : ((2 * M + 4 - (2 * M + 4 - m.1) : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
                        have h1 : 2 * M + 4 - (2 * M + 4 - m.1) + 1 ≤ n := by omega
                        have h2 : ((2 * M + 4 - (2 * M + 4 - m.1) : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by
                          exact_mod_cast h1
                        linarith
                      nlinarith [mul_le_mul_of_nonneg_right hcast hd_sub_nn]
                    · rw [hcI, show c.length + (2 * M + 4) - m.1 =
                          (2 * M + 4 - m.1) + c.length by omega,
                        cyclicVert_add_length,
                        show 2 * M + 4 - m.1 = w.length + (M + 1 - m.1) by omega,
                        cyclicVert_roundTripArrowWalk_add net w (by rw [hwlen]; omega),
                        show w.length - (M + 1 - m.1) = 2 + m.1 by omega]
                      change (prop10Part2Path n hn).getVert (2 + m.1) = p2vc n L[m.1]
                      rw [prop10Part2Path_getVert n hn (2 + m.1) (by omega)]
                      have ha : 2 + m.1 ≠ 0 := by omega
                      have hb : 2 + m.1 ≠ 1 := by omega
                      have hc' : 2 + m.1 ≤ (prop10Part2CliqueChain n).length + 1 := by omega
                      rw [ite_eq_right ha, ite_eq_right hb, dite_eq_left hc']
                      dsimp only [L]
                      congr 2; omega
                  · have hcJ : i.1 = 2 * M + 5 := by omega
                    refine hx_endpoint (v := p2v1 n) (Or.inr (Or.inl rfl))
                      (mem_cycleCut_iff.mpr ⟨0, hcpos, ?_, ?_⟩)
                    · have hmod : (c.length + i.1 - 0) % c.length = (2 * M + 5) % c.length := by
                        rw [hcJ, Nat.sub_zero, add_comm c.length, Nat.add_mod_right]
                      have hcong := cyclicSegLen_congr_mod net.toDigraphNetwork c hmod 1
                      rw [hcJ, Nat.sub_zero] at hcong
                      rw [hcJ, Nat.sub_zero, hcong, cyclicSegLen_eq_add_succ _ _ (le_refl _),
                        cyclicSegLen_self, zero_add]
                      have hret := prop10Part2_stepLen_eq_fwd_ret hn hd (t := M + 2) (by omega)
                      change cyclicStepLen net.toDigraphNetwork c (M + 3 + (M + 2)) =
                        cyclicStepLen net.toDigraphNetwork c (M + 2 - (M + 2)) at hret
                      rw [show M + 3 + (M + 2) = 2 * M + 5 by omega, Nat.sub_self] at hret
                      rw [hret, prop10Part2_stepLen_zero hn hd]
                      exact hsub_le
                    · rw [hcJ, Nat.sub_zero, add_comm c.length, cyclicVert_add_length,
                        show 2 * M + 5 = w.length + (M + 2) by omega,
                        cyclicVert_roundTripArrowWalk_add net w (by rw [hwlen]; omega),
                        show w.length - (M + 2) = 1 by omega]
                      change (prop10Part2Path n hn).getVert 1 = p2v1 n
                      rw [prop10Part2Path_getVert n hn 1 (by omega)]
                      rfl

/-- Lower bound `flow ≤ (prop10Part2Instance ...).aggLPOptVal` witnessed at
`prop10Part2WitnessX n` (`1` on endpoints `{0, 1, 2n+2, 2n+3}` and `1 / n` on the clique). -/
theorem prop10Part2_aggLPOptVal_ge {n : ℕ} (hn : 2 ≤ n) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 ≤ flow) :
    flow ≤ (prop10Part2Instance hn hd flow hflow).aggLPOptVal := by
  let inst := prop10Part2Instance hn hd flow hflow
  let x' := prop10Part2WitnessX n
  have hx' : x' ∈ inst.lpFeasible := prop10Part2WitnessX_mem hn
  have hbdd : BddAbove ((fun x ↦ ∑ q : Unit, inst.aggV q x) '' inst.lpFeasible) :=
    ⟨flow, by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [Fintype.sum_unique]
      exact aggVal_le_flow hflow fun _ _ ↦ Finset.sum_nonneg fun v _ ↦
        (mem_unitBox_iff.mp (inst.lpFeasible_subset_unitBox hx) v).1⟩
  have hagg_ge : flow ≤ inst.aggV () x' := by
    have hx_nn : ∀ S ∈ (inst.demand ()).aggCutFamily d, 0 ≤ ∑ j ∈ S, x' j := fun S _ ↦
      Finset.sum_nonneg fun v _ ↦ (mem_unitBox_iff.mp (inst.lpFeasible_subset_unitBox hx') v).1
    rw [FRLPInstance.aggV_def, show inst.travelRange = d from rfl,
      show (inst.demand ()).flow = flow from rfl, aggVal_eq hflow hx_nn]
    have hcap : aggCap ((inst.demand ()).aggCutFamily d) x' = 1 := by
      refine le_antisymm (aggCap_le_one _ x') (le_aggCap_of_mem_aggLPSet (mem_aggLPSet_iff.mpr
        ⟨zero_le_one, le_rfl, fun S hS ↦ ?_⟩))
      let net := prop10Part2Network hn hd
      let w : net.graph.Walk (p2v0 n) (p2v2n3 n) := prop10Part2Path n hn
      let q : FRLPDemand net := prop10Part2Demand hn hd flow hflow
      have hq : q.paths = {w} := rfl
      change S ∈ q.aggCutFamily d at hS
      rw [q.aggCutFamily_singleton d hq] at hS
      change S ∈ net.walkCutFamily d w at hS
      rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff] at hS
      rcases hS with ⟨h0, _⟩ | ⟨_, i, rfl⟩
      · have hwlen := prop10Part2Path_length n hn
        change (net.roundTripArrowWalk w).length = 0 at h0
        rw [net.roundTripArrowWalk_length,
          show w.length = (prop10Part2CliqueChain n).length + 3 from hwlen] at h0
        omega
      · exact prop10Part2WitnessX_cut_ge_one hn hd i
    rw [hcap, mul_one]
  rw [FRLPInstance.aggLPOptVal_def]
  exact hagg_ge.trans (by simpa [Fintype.sum_unique] using le_csSup hbdd ⟨x', hx', rfl⟩)

/-- Upper bound `(prop10Part2Instance ...).tightLPOptVal ≤ (6 / (n : ℝ)) * flow`. -/
theorem prop10Part2_tightLPOptVal_le {n : ℕ} (hn : 2 ≤ n) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 ≤ flow) :
    (prop10Part2Instance hn hd flow hflow).tightLPOptVal ≤ (6 / (n : ℝ)) * flow := by
  let inst := prop10Part2Instance hn hd flow hflow
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hbin_le : ∀ b : binaryCube (Fin (2 * n + 4)),
      (n : ℝ) * inst.aggV () b.1 ≤ flow * ∑ j : Fin (2 * n + 4), b.1 j := fun b ↦ by
    have hb_box := binaryCube_subset_unitBox (Fin (2 * n + 4)) b.2
    have hb_nn : ∀ S ∈ (inst.demand ()).aggCutFamily d, 0 ≤ ∑ j ∈ S, b.1 j := fun S _ ↦
      Finset.sum_nonneg fun v _ ↦ (mem_unitBox_iff.mp hb_box v).1
    let Z : Finset (Fin (2 * n)) := Finset.univ.filter fun k ↦ b.1 (p2vc n k) = 0
    by_cases hZ : n ≤ Z.card
    · obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hZ
      have hcut_mem : S₀.image (p2vc n) ∈ (inst.demand ()).aggCutFamily d :=
        prop10Part2_aggCutFamily_clique hn hd hflow S₀ hS₀_card
      have hcut_zero : ∑ j ∈ S₀.image (p2vc n), b.1 j = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
        exact (Finset.mem_filter.mp (hS₀_sub hk)).2
      have hcap0 : aggCap ((inst.demand ()).aggCutFamily d) b.1 = 0 :=
        le_antisymm ((aggCap_le_sum hcut_mem).trans_eq hcut_zero) (aggCap_nonneg hb_nn)
      rw [FRLPInstance.aggV_def, show inst.travelRange = d from rfl,
        show (inst.demand ()).flow = flow from rfl, aggVal_eq hflow hb_nn, hcap0, mul_zero,
        mul_zero]
      exact mul_nonneg hflow (Finset.sum_nonneg fun j _ ↦ (mem_unitBox_iff.mp hb_box j).1)
    · let O₁ : Finset (Fin (2 * n)) := Finset.univ.filter fun k ↦ b.1 (p2vc n k) = 1
      have hpart : Disjoint O₁ Z ∧ O₁ ∪ Z = Finset.univ := by
        refine ⟨Finset.disjoint_filter.mpr fun k _ h1 h0 ↦ by linarith, ?_⟩
        ext k
        simp only [O₁, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (mem_binaryCube_iff.mp b.2 (p2vc n k)).symm
      have hcard_sum : O₁.card + Z.card = 2 * n := by
        rw [← Finset.card_union_of_disjoint hpart.1, hpart.2, Finset.card_univ, Fintype.card_fin]
      have hO₁_ge : n ≤ O₁.card := by omega
      have hO₁_sum : (O₁.card : ℝ) = ∑ j ∈ O₁.image (p2vc n), b.1 j := by
        rw [Finset.sum_image (fun a _ b' _ h ↦ p2vc_injective n h)]
        have h1 : ∀ k ∈ O₁, b.1 (p2vc n k) = 1 := fun k hk ↦ (Finset.mem_filter.mp hk).2
        rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_ge : (n : ℝ) ≤ ∑ j : Fin (2 * n + 4), b.1 j :=
        calc (n : ℝ) ≤ (O₁.card : ℝ) := by exact_mod_cast hO₁_ge
          _ = ∑ j ∈ O₁.image (p2vc n), b.1 j := hO₁_sum
          _ ≤ ∑ j : Fin (2 * n + 4), b.1 j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun j _ _ ↦ (mem_unitBox_iff.mp hb_box j).1
      have hagg_le : inst.aggV () b.1 ≤ flow := by
        rw [FRLPInstance.aggV_def, show inst.travelRange = d from rfl,
          show (inst.demand ()).flow = flow from rfl]
        exact aggVal_le_flow hflow hb_nn
      calc (n : ℝ) * inst.aggV () b.1
          ≤ (n : ℝ) * flow := mul_le_mul_of_nonneg_left hagg_le hn_pos.le
        _ = flow * (n : ℝ) := mul_comm _ _
        _ ≤ flow * ∑ j : Fin (2 * n + 4), b.1 j := mul_le_mul_of_nonneg_left hsum_ge hflow
  rw [FRLPInstance.tightLPOptVal_def]
  have hne : inst.lpFeasible.Nonempty := ⟨0, mem_budgetBox_iff.mpr
    ⟨mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
  refine csSup_le (Set.Nonempty.image _ hne) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [Fintype.sum_unique]
  have hx_box := inst.lpFeasible_subset_unitBox hx
  have hx_sum : ∑ j : Fin (2 * n + 4), x j ≤ 6 := (mem_budgetBox_iff.mp hx).2
  obtain ⟨α, hα_nn, _, hα_comb, hα_val⟩ := tightV_attained_convexComb (inst.aggV ()) hx_box
  have hcoord : ∀ j : Fin (2 * n + 4),
      ∑ b : binaryCube (Fin (2 * n + 4)), α b * b.1 j = x j := fun j ↦ by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hα_comb j
  have hmul_le : (n : ℝ) * inst.tightV () x ≤ 6 * flow := by
    calc (n : ℝ) * inst.tightV () x
        = ∑ b : binaryCube (Fin (2 * n + 4)), α b * ((n : ℝ) * inst.aggV () b.1) := by
          rw [FRLPInstance.tightV_def, ← hα_val, Finset.mul_sum]
          exact Finset.sum_congr rfl fun b _ ↦ by ring
      _ ≤ ∑ b : binaryCube (Fin (2 * n + 4)),
            α b * (flow * ∑ j : Fin (2 * n + 4), b.1 j) :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hbin_le b) (hα_nn b)
      _ = flow * ∑ j : Fin (2 * n + 4),
            ∑ b : binaryCube (Fin (2 * n + 4)), α b * b.1 j := by
          have hswap : ∀ b : binaryCube (Fin (2 * n + 4)),
              α b * (flow * ∑ j : Fin (2 * n + 4), b.1 j) =
                flow * ∑ j : Fin (2 * n + 4), α b * b.1 j := fun b ↦ by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [Finset.sum_congr rfl fun b _ ↦ hswap b, ← Finset.mul_sum, Finset.sum_comm]
      _ = flow * ∑ j : Fin (2 * n + 4), x j := by
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ hcoord j
      _ ≤ flow * 6 := mul_le_mul_of_nonneg_left hx_sum hflow
      _ = 6 * flow := mul_comm flow 6
  rw [div_mul_eq_mul_div]
  exact (le_div_iff₀' hn_pos).mpr hmul_le

end Prop10Part2

end Papers.arxiv_2409_04554

