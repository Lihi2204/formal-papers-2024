module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahar Diskin, Michael Krivelevich,
   "Components, large and small, Are as They Should Be II: Supercritical Percolation on Regular
   Graphs of Constant Degree", arXiv:2408.04599, https://arxiv.org/abs/2408.04599, DOI:
   https://doi.org/10.1093/imrn/rnaf167. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import Papers.arxiv_2408_04599.Defs
public import Papers.arxiv_2408_04599.SlowCycleBallGraph
public import Papers.arxiv_2408_04599.SlowBallSparsity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases

/-!
# Counterexample to Unquantified Local Vertex Expansion

In `arXiv:2408.04599`, Lemma `\label{l: assumption to vtx expanson}` states that for every `d ≥ 3`
and every `d`-regular graph `G` on `n` vertices satisfying local edge sparsity `(P2)` with
`C > 1` and `0 < c < 1 / 4`, every vertex `v` satisfies
`|B(v, ⌊2 log log n⌋)| ≥ 10 λ log n / (λ - 1)^2`.

Using `slowCycleBallGraph k g` (`Papers/arxiv_2408_04599/SlowCycleBallGraph.lean`), we establish
local edge sparsity `(P2)` at `c = 2499 / 10000 < 1 / 4`, `C = 2` and show that at `d = 3`,
`λ = 3 / 2`, and `R = ⌊2 log log n⌋`, the root ball satisfies `|B(v₀, R)| = o(log n)`
(`counterexample_local_vertex_expansion`, `not_ball_growth_for_all_d_and_c`).

## Main declarations

- `Papers.arxiv_2408_04599.counterexample_local_vertex_expansion`: explicit family of
  `3`-regular graphs witnessing the failure of unquantified Lemma
  `\label{l: assumption to vtx expanson}` at `c = 2499 / 10000 < 1 / 4`.
- `Papers.arxiv_2408_04599.not_ball_growth_for_all_d_and_c`: direct negation of the
  unquantified ball-growth statement across `0 < c < 1 / 4`.

## Source correspondence

- `arXiv:2408.04599`, Lemma `\label{l: assumption to vtx expanson}` (counterexample regime
  `d = 3`, `0 < c < 1 / 4`): `counterexample_local_vertex_expansion`,
  `not_ball_growth_for_all_d_and_c`.

## Formalization Notes

- `arXiv:2408.04599`, Lemma `\label{l: assumption to vtx expanson}` (lines 158–161): the hypothesis
  `0 < c < 1/4` does not suffice when `d = 3`; restricting to `0 < c ≤ 1/9` (see
  `Papers/arxiv_2408_04599/BallGrowth.lean`) restores the polylogarithmic lower bound.
-/

public section

namespace Papers.arxiv_2408_04599

section Counterexample

open SimpleGraph

/-! ### 3. Local Edge Sparsity `(P2)` (`c = 2499 / 10000`, `C = 2`) -/

private def c4Edges : Finset (Fin 4 × Fin 4) :=
  Finset.univ.filter fun p ↦ p.1 < p.2 ∧ c4Adj p.1 p.2

private lemma c4_subset_density_both (S : Finset (Fin 4)) :
    10000 * ((c4Edges.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S).card +
        if (0 : Fin 4) ∈ S then 1 else 0) ≤ 12499 * S.card + 4 ∧
      (0 < S.card →
        10000 * (c4Edges.filter fun p ↦ p.1 ∈ S ∧ p.2 ∈ S).card + 9996 ≤ 12499 * S.card) := by
  have hpow : ∀ T ∈ (Finset.univ : Finset (Fin 4)).powerset,
      10000 * ((c4Edges.filter fun p ↦ p.1 ∈ T ∧ p.2 ∈ T).card +
          if (0 : Fin 4) ∈ T then 1 else 0) ≤ 12499 * T.card + 4 ∧
        (0 < T.card →
          10000 * (c4Edges.filter fun p ↦ p.1 ∈ T ∧ p.2 ∈ T).card + 9996 ≤ 12499 * T.card) := by
    decide
  exact hpow S (Finset.mem_powerset.mpr (Finset.subset_univ S))

private lemma card_slowCycleTreeVert_le (k : ℕ) :
    Fintype.card (SlowCycleTreeVert k) ≤ 4 * 486 ^ (k + 1) := by
  have hsum : ∀ n : ℕ, (∑ l ∈ Finset.range (n + 1), 486 ^ l) * 485 = 486 ^ (n + 1) - 1 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have hpos : 1 ≤ 486 ^ (n + 1) := Nat.one_le_pow _ _ (by decide)
      rw [pow_succ']; omega
  rw [Fintype.card_prod, card_sbInner_eq, card_sbId_eq]
  have hsig :
      (∑ L : Fin (k + 1), 486 ^ L.1) = ∑ l ∈ Finset.range (k + 1), 486 ^ l :=
    Fin.sum_univ_eq_sum_range (fun l ↦ 486 ^ l) (k + 1)
  rw [hsig]; have hs := hsum k; omega

private lemma slowCycleBallGraph_card_le {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ^ (5 * k) ≤ g) :
    Fintype.card (SlowCycleBallVert k g) ≤ 3 ^ (6 * (g + 1)) := by
  have hk_pow : 6 * (k + 1) + 2 ≤ 2 ^ (5 * k) := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      have h1 : 2 ^ (5 * (m + 1)) = 32 * 2 ^ (5 * m) := by
        rw [show 5 * (m + 1) = 5 * m + 5 by omega, pow_add]; ring
      omega
  have h486_le : 486 ^ (k + 1) ≤ 3 ^ (g + 1) := by
    calc 486 ^ (k + 1) ≤ (3 ^ 6) ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
      _ = 3 ^ (6 * (k + 1)) := (Nat.pow_mul 3 6 (k + 1)).symm
      _ ≤ 3 ^ (g + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have htree_le : Fintype.card (SlowCycleTreeVert k) ≤ 3 ^ (g + 1) := by
    calc Fintype.card (SlowCycleTreeVert k) ≤ 4 * 486 ^ (k + 1) := card_slowCycleTreeVert_le k
      _ ≤ 9 * 3 ^ (6 * (k + 1)) := Nat.mul_le_mul (by decide) (by
          calc 486 ^ (k + 1) ≤ (3 ^ 6) ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
            _ = 3 ^ (6 * (k + 1)) := (Nat.pow_mul 3 6 (k + 1)).symm)
      _ = 3 ^ (6 * (k + 1) + 2) := by
          rw [show (9 : ℕ) = 3 ^ 2 by decide, ← pow_add]; congr 1; omega
      _ ≤ 3 ^ (g + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hexp_le := expander_copy_card_le_three_pow h486_le
  rw [Fintype.card_sum]
  have hpow_le : 3 ^ (g + 1) ≤ 3 ^ (5 * (g + 1) + 1) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  calc Fintype.card (SlowCycleTreeVert k) +
        Fintype.card (Fin (486 ^ (k + 1)) × (SL2Mod (3 ^ (g + 1)) × Bool))
      ≤ 3 ^ (g + 1) + 3 ^ (5 * (g + 1) + 1) := Nat.add_le_add htree_le hexp_le
    _ ≤ 3 ^ (5 * (g + 1) + 1) + 3 ^ (5 * (g + 1) + 1) := Nat.add_le_add_right hpow_le _
    _ = 2 * 3 ^ (5 * (g + 1) + 1) := by ring
    _ ≤ 3 * 3 ^ (5 * (g + 1) + 1) := Nat.mul_le_mul_right _ (by decide)
    _ = 3 ^ (5 * (g + 1) + 2) := (pow_succ' 3 _).symm
    _ ≤ 3 ^ (6 * (g + 1)) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma slowCycleBallTree_localSparsity (k g : ℕ) (U : Finset (SlowCycleBallVert k g))
    (U_tree : Finset (SlowCycleTreeVert k))
    (hU_tree_mem : ∀ t, t ∈ U_tree ↔ (Sum.inl t : SlowCycleBallVert k g) ∈ U)
    (E_tree : Finset (Sym2 (SlowCycleBallVert k g)))
    (hE_tree_mem : ∀ e ∈ E_tree,
      e ∈ (slowCycleBallGraph k g).edgeSet ∧ (∀ x ∈ e, x ∈ U) ∧ (∀ x ∈ e, x.isLeft = true)) :
    10000 * E_tree.card ≤ 12499 * U_tree.card := by
  classical
  let G := slowCycleBallGraph k g
  let sbVerts (sb : SBId k) : Finset SBInner :=
    (U_tree.filter fun t ↦ t.1 = sb).image Prod.snd
  have hsbVerts_mem : ∀ sb v, v ∈ sbVerts sb ↔ (Sum.inl (sb, v) : SlowCycleBallVert k g) ∈ U := by
    intro sb v
    simp only [sbVerts, Finset.mem_image, Finset.mem_filter, hU_tree_mem]
    constructor
    · rintro ⟨⟨sb', v'⟩, ⟨hmem, rfl⟩, rfl⟩; exact hmem
    · intro hmem; exact ⟨(sb, v), ⟨hmem, rfl⟩, rfl⟩
  have hU_tree_sum : U_tree.card = ∑ sb : SBId k, (sbVerts sb).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := U_tree) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun sb _ ↦ (Finset.card_image_of_injOn ?_).symm
    intro ⟨sb₁, v₁⟩ h₁ ⟨sb₂, v₂⟩ h₂ hv
    obtain ⟨_, h1⟩ := Finset.mem_filter.mp h₁
    obtain ⟨_, h2⟩ := Finset.mem_filter.mp h₂
    dsimp at h1 h2 hv
    rw [h1, h2, hv]
  let S_ck (sb : SBId k) (ck : C4Key) : Finset (Fin 4) :=
    Finset.univ.filter fun x ↦ (sb, Sum.inr (ck, x)) ∈ U_tree
  have hS_ck_mem : ∀ sb ck x,
      x ∈ S_ck sb ck ↔ (Sum.inl (sb, Sum.inr (ck, x)) : SlowCycleBallVert k g) ∈ U :=
    fun sb ck x ↦ by simp [S_ck, hU_tree_mem]
  have hsb_card : ∀ sb : SBId k,
      (sbVerts sb).card =
        (if (Sum.inl () : SBInner) ∈ sbVerts sb then 1 else 0) +
          ∑ ck : C4Key, (S_ck sb ck).card := by
    intro sb
    let V_left := (sbVerts sb).filter fun v ↦ v.isLeft = true
    let V_right := sbVerts sb \ V_left
    have hpart : (sbVerts sb).card = V_left.card + V_right.card := by
      rw [← Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun v ↦ v.isLeft = true) (sbVerts sb)), add_comm]
    have hleft : V_left.card =
        if (Sum.inl () : SBInner) ∈ sbVerts sb then 1 else 0 := by
      by_cases h0 : (Sum.inl () : SBInner) ∈ sbVerts sb
      · have heq : V_left = {Sum.inl ()} := by
          ext v; cases v with
          | inl u => cases u; simp [V_left, h0]
          | inr _ => simp [V_left]
        rw [heq, Finset.card_singleton]; simp only [h0, ↓reduceIte]
      · have heq : V_left = ∅ := by
          ext v; cases v with
          | inl u => cases u; simp [V_left, h0]
          | inr _ => simp [V_left]
        rw [heq, Finset.card_empty]; simp only [h0, ↓reduceIte]
    have hright : V_right.card = ∑ ck : C4Key, (S_ck sb ck).card := by
      let ckOf : SBInner → C4Key := fun v ↦
        match v with
        | Sum.inl _ => (false, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
        | Sum.inr q => q.1
      rw [Finset.card_eq_sum_card_fiberwise (f := ckOf) (s := V_right) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun ck _ ↦ ?_
      have heq_img :
          V_right.filter (fun v ↦ ckOf v = ck) =
            (S_ck sb ck).image (fun x ↦ (Sum.inr (ck, x) : SBInner)) := by
        ext v; cases v with
        | inl u =>
          cases u
          simp [V_right, V_left]
        | inr q =>
          rcases q with ⟨ck', x⟩
          simp only [V_right, V_left, ckOf, Finset.mem_filter, Finset.mem_sdiff,
            Sum.isLeft_inr, Bool.false_eq_true, and_false, not_false_eq_true, and_true,
            Finset.mem_image, Sum.inr.injEq, Prod.mk.injEq, S_ck, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hv, rfl⟩
            exact ⟨x, ((hU_tree_mem _).mpr ((hsbVerts_mem sb _).mp hv)), rfl, rfl⟩
          · rintro ⟨y, hy, rfl, rfl⟩
            exact ⟨(hsbVerts_mem sb _).mpr ((hU_tree_mem _).mp hy), rfl⟩
      rw [heq_img, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2)]
    omega
  let sbRootBridgeFinset (sb : SBId k) : Finset (Sym2 (SlowCycleBallVert k g)) :=
    if (Sum.inl () : SBInner) ∈ sbVerts sb then {s(Sum.inl (sb, Sum.inl ()), sbRootNbr k g sb)}
    else ∅
  let c4IntEdgesOf (sb : SBId k) (ck : C4Key) : Finset (Sym2 (SlowCycleBallVert k g)) :=
    (c4Edges.filter fun p ↦ p.1 ∈ S_ck sb ck ∧ p.2 ∈ S_ck sb ck).image
      (fun p ↦ s(Sum.inl (sb, Sum.inr (ck, p.1)), Sum.inl (sb, Sum.inr (ck, p.2))))
  let c4ParBridgeOf (sb : SBId k) (ck : C4Key) : Finset (Sym2 (SlowCycleBallVert k g)) :=
    if h0 : (0 : Fin 4) ∈ S_ck sb ck then
      let hasPar : Bool :=
        if hl0 : ck.2.1.1 = 0 then decide ((Sum.inl () : SBInner) ∈ sbVerts sb)
        else
          let l_par : Fin 5 := ⟨ck.2.1.1 - 1, by omega⟩
          let idx_par : Fin (3 ^ l_par.1) :=
            ⟨ck.2.2.1 / 3, Nat.div_lt_of_lt_mul (by
              have hl_eq : ck.2.1.1 = l_par.1 + 1 := by dsimp [l_par]; omega
              have hlt : ck.2.2.1 < 3 ^ (l_par.1 + 1) := hl_eq ▸ ck.2.2.2
              exact lt_of_lt_of_eq hlt (pow_succ' 3 l_par.1))⟩
          let b : Fin 3 := ⟨ck.2.2.1 % 3, Nat.mod_lt _ (by decide)⟩
          decide (⟨1 + b.1, by have := b.2; omega⟩ ∈ S_ck sb (ck.1, ⟨l_par, idx_par⟩))
      if hasPar then
        {s(Sum.inl (sb, Sum.inr (ck, 0)), c4ZeroNbr k g sb ck.1 ck.2.1 ck.2.2)}
      else ∅
    else ∅
  let sbEdges (sb : SBId k) : Finset (Sym2 (SlowCycleBallVert k g)) :=
    sbRootBridgeFinset sb ∪
      Finset.univ.biUnion fun ck : C4Key ↦ c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck
  have hE_tree_sub : E_tree ⊆ Finset.univ.biUnion sbEdges := by
    intro e he
    obtain ⟨u, v, rfl⟩ : ∃ u v, s(u, v) = e := by
      rcases Quot.exists_rep e with ⟨⟨u, v⟩, rfl⟩; exact ⟨u, v, rfl⟩
    obtain ⟨hadjG, heU, he_left⟩ := hE_tree_mem s(u, v) he
    have hu_mem : u ∈ U := heU u (Sym2.mem_mk_left u v)
    have hv_mem : v ∈ U := heU v (Sym2.mem_mk_right u v)
    rw [SimpleGraph.mem_edgeSet] at hadjG
    rcases hadjG with ⟨sb, ck, x, y, rfl, rfl, hxy⟩ | ⟨sb, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨sb, s, l, hl, idx, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      ⟨st, L, hL, I, s, idx, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨_, _, _, _, _, ⟨_, h2⟩ | ⟨h1, _⟩⟩ | ⟨_, _, _, h1, _, _, _⟩
    · have hx : x ∈ S_ck sb ck := (hS_ck_mem sb ck x).mpr hu_mem
      have hy : y ∈ S_ck sb ck := (hS_ck_mem sb ck y).mpr hv_mem
      have hne : x ≠ y := fun h ↦ by subst h; exact c4Adj_loopless x hxy
      rw [Finset.mem_biUnion]; refine ⟨sb, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      rw [Finset.mem_biUnion]; refine ⟨ck, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; left
      rw [Finset.mem_image]
      rcases lt_trichotomy x y with hlt | rfl | hgt
      · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hlt, hxy⟩, hx, hy⟩, rfl⟩
      · exact absurd rfl hne
      · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hgt, c4Adj_symm hxy⟩, hy, hx⟩, Sym2.eq_swap⟩
    · let ck0 : C4Key := (s, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
      have hroot : (Sum.inl () : SBInner) ∈ sbVerts sb := (hsbVerts_mem sb (Sum.inl ())).mpr hu_mem
      have h0 : (0 : Fin 4) ∈ S_ck sb ck0 := (hS_ck_mem sb ck0 0).mpr hv_mem
      rw [Finset.mem_biUnion]; refine ⟨sb, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      rw [Finset.mem_biUnion]; refine ⟨ck0, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      simp only [c4ParBridgeOf, h0, ↓reduceDIte, ck0, ↓reduceIte, decide_eq_true_eq, hroot,
        Finset.mem_singleton]
      rw [c4ZeroNbr_def, c4Root_def]
      simp only [↓reduceDIte]
      exact Sym2.eq_swap
    · let ck0 : C4Key := (s, ⟨⟨0, by decide⟩, ⟨0, by decide⟩⟩)
      have hroot : (Sum.inl () : SBInner) ∈ sbVerts sb := (hsbVerts_mem sb (Sum.inl ())).mpr hv_mem
      have h0 : (0 : Fin 4) ∈ S_ck sb ck0 := (hS_ck_mem sb ck0 0).mpr hu_mem
      rw [Finset.mem_biUnion]; refine ⟨sb, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      rw [Finset.mem_biUnion]; refine ⟨ck0, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      simp only [c4ParBridgeOf, h0, ↓reduceDIte, ck0, ↓reduceIte, decide_eq_true_eq, hroot,
        Finset.mem_singleton]
      rw [c4ZeroNbr_def, c4Root_def]
      simp only [↓reduceDIte]
    · let l' : Fin 5 := ⟨l.1 + 1, by omega⟩
      let idx' : Fin (3 ^ l'.1) :=
        ⟨3 * idx.1 + b.1, by rw [pow_succ']; have := idx.2; have := b.2; omega⟩
      let ck' : C4Key := (s, ⟨l', idx'⟩)
      have hpar : (⟨1 + b.1, by have := b.2; omega⟩ : Fin 4) ∈ S_ck sb (s, ⟨l, idx⟩) :=
        (hS_ck_mem sb (s, ⟨l, idx⟩) _).mpr hu_mem
      have h0 : (0 : Fin 4) ∈ S_ck sb ck' := (hS_ck_mem sb ck' 0).mpr hv_mem
      have hne0 : ck'.2.1.1 ≠ 0 := by dsimp [ck', l']; omega
      have hb := b.2
      have hdiv : idx'.1 / 3 = idx.1 := by dsimp [idx']; omega
      have hmod : idx'.1 % 3 = b.1 := by dsimp [idx']; omega
      have hl_eq : (⟨ck'.2.1.1 - 1, by omega⟩ : Fin 5) = l := Fin.ext rfl
      have hpar_mem : (⟨1 + idx'.1 % 3, by have := Nat.mod_lt idx'.1 (by decide : 0 < 3); omega⟩ :
          Fin 4) ∈ S_ck sb (s, ⟨⟨ck'.2.1.1 - 1, by omega⟩, ⟨idx'.1 / 3, by
            have hl_eq' : ck'.2.1.1 = (ck'.2.1.1 - 1) + 1 := by omega
            have hlt : idx'.1 < 3 ^ ((ck'.2.1.1 - 1) + 1) := hl_eq' ▸ idx'.2
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 3 _))⟩⟩) := by
        have hck_eq : ((s, ⟨⟨ck'.2.1.1 - 1, by omega⟩, ⟨idx'.1 / 3, by
            have hl_eq' : ck'.2.1.1 = (ck'.2.1.1 - 1) + 1 := by omega
            have hlt : idx'.1 < 3 ^ ((ck'.2.1.1 - 1) + 1) := hl_eq' ▸ idx'.2
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 3 _))⟩⟩) : C4Key) =
            (s, ⟨l, idx⟩) := by
          congr 1; refine Sigma.ext hl_eq (heq_of_eq (Fin.ext hdiv))
        rw [hck_eq]
        simpa [hmod] using hpar
      rw [Finset.mem_biUnion]; refine ⟨sb, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      rw [Finset.mem_biUnion]; refine ⟨ck', Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      dsimp only [c4ParBridgeOf]
      simp only [h0, ↓reduceDIte, hne0]
      dsimp only [ck'] at hne0 hpar_mem ⊢
      change _ ∈ (if decide _ then _ else ∅)
      simp only [decide_eq_true_eq, hpar_mem, ↓reduceIte, Finset.mem_singleton]
      rw [c4ZeroNbr_def]
      simp only [hne0, ↓reduceDIte]
      have hsig : (⟨⟨l'.1 - 1, by omega⟩, ⟨idx'.1 / 3, by
          have hl_eq' : l'.1 = (l'.1 - 1) + 1 := rfl
          have hlt : idx'.1 < 3 ^ ((l'.1 - 1) + 1) := hl_eq' ▸ idx'.2
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 3 _))⟩⟩ :
          Σ m : Fin 5, Fin (3 ^ m.1)) = ⟨l, idx⟩ :=
        Sigma.ext hl_eq (heq_of_eq (Fin.ext hdiv))
      have hx4 : (⟨1 + idx'.1 % 3, by have := Nat.mod_lt idx'.1 (by decide : 0 < 3); omega⟩ :
          Fin 4) = ⟨1 + b.1, by have := b.2; omega⟩ := Fin.ext (by dsimp [idx']; omega)
      have hpair : ((⟨l, idx⟩, (⟨1 + b.1, by have := b.2; omega⟩ : Fin 4)) :
          (Σ m : Fin 5, Fin (3 ^ m.1)) × Fin 4) =
          (⟨⟨l'.1 - 1, by omega⟩, ⟨idx'.1 / 3, by
            have hl_eq' : l'.1 = (l'.1 - 1) + 1 := rfl
            have hlt : idx'.1 < 3 ^ ((l'.1 - 1) + 1) := hl_eq' ▸ idx'.2
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 3 _))⟩⟩,
            ⟨1 + idx'.1 % 3, by have := Nat.mod_lt idx'.1 (by decide : 0 < 3); omega⟩) :=
        Prod.ext hsig.symm hx4.symm
      rw [Sym2.eq_swap]
      exact congrArg (fun p : (Σ m : Fin 5, Fin (3 ^ m.1)) × Fin 4 ↦
        s(Sum.inl (sb, Sum.inr ((s, ⟨l', idx'⟩), 0)), Sum.inl (sb, Sum.inr ((s, p.1), p.2))))
        hpair
    · let l' : Fin 5 := ⟨l.1 + 1, by omega⟩
      let idx' : Fin (3 ^ l'.1) :=
        ⟨3 * idx.1 + b.1, by rw [pow_succ']; have := idx.2; have := b.2; omega⟩
      let ck' : C4Key := (s, ⟨l', idx'⟩)
      have hpar : (⟨1 + b.1, by have := b.2; omega⟩ : Fin 4) ∈ S_ck sb (s, ⟨l, idx⟩) :=
        (hS_ck_mem sb (s, ⟨l, idx⟩) _).mpr hv_mem
      have h0 : (0 : Fin 4) ∈ S_ck sb ck' := (hS_ck_mem sb ck' 0).mpr hu_mem
      have hne0 : ck'.2.1.1 ≠ 0 := by dsimp [ck', l']; omega
      have hb := b.2
      have hdiv : idx'.1 / 3 = idx.1 := by dsimp [idx']; omega
      have hmod : idx'.1 % 3 = b.1 := by dsimp [idx']; omega
      have hl_eq : (⟨ck'.2.1.1 - 1, by omega⟩ : Fin 5) = l := Fin.ext rfl
      have hpar_mem : (⟨1 + idx'.1 % 3, by have := Nat.mod_lt idx'.1 (by decide : 0 < 3); omega⟩ :
          Fin 4) ∈ S_ck sb (s, ⟨⟨ck'.2.1.1 - 1, by omega⟩, ⟨idx'.1 / 3, by
            have hl_eq' : ck'.2.1.1 = (ck'.2.1.1 - 1) + 1 := by omega
            have hlt : idx'.1 < 3 ^ ((ck'.2.1.1 - 1) + 1) := hl_eq' ▸ idx'.2
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 3 _))⟩⟩) := by
        have hck_eq : ((s, ⟨⟨ck'.2.1.1 - 1, by omega⟩, ⟨idx'.1 / 3, by
            have hl_eq' : ck'.2.1.1 = (ck'.2.1.1 - 1) + 1 := by omega
            have hlt : idx'.1 < 3 ^ ((ck'.2.1.1 - 1) + 1) := hl_eq' ▸ idx'.2
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 3 _))⟩⟩) : C4Key) =
            (s, ⟨l, idx⟩) := by
          congr 1; refine Sigma.ext hl_eq (heq_of_eq (Fin.ext hdiv))
        rw [hck_eq]
        simpa [hmod] using hpar
      rw [Finset.mem_biUnion]; refine ⟨sb, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      rw [Finset.mem_biUnion]; refine ⟨ck', Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; right
      dsimp only [c4ParBridgeOf]
      simp only [h0, ↓reduceDIte, hne0]
      dsimp only [ck'] at hne0 hpar_mem ⊢
      change _ ∈ (if decide _ then _ else ∅)
      simp only [decide_eq_true_eq, hpar_mem, ↓reduceIte, Finset.mem_singleton]
      rw [c4ZeroNbr_def]
      simp only [hne0, ↓reduceDIte]
      have hsig : (⟨⟨l'.1 - 1, by omega⟩, ⟨idx'.1 / 3, by
          have hl_eq' : l'.1 = (l'.1 - 1) + 1 := rfl
          have hlt : idx'.1 < 3 ^ ((l'.1 - 1) + 1) := hl_eq' ▸ idx'.2
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 3 _))⟩⟩ :
          Σ m : Fin 5, Fin (3 ^ m.1)) = ⟨l, idx⟩ :=
        Sigma.ext hl_eq (heq_of_eq (Fin.ext hdiv))
      have hx4 : (⟨1 + idx'.1 % 3, by have := Nat.mod_lt idx'.1 (by decide : 0 < 3); omega⟩ :
          Fin 4) = ⟨1 + b.1, by have := b.2; omega⟩ := Fin.ext (by dsimp [idx']; omega)
      have hpair : ((⟨l, idx⟩, (⟨1 + b.1, by have := b.2; omega⟩ : Fin 4)) :
          (Σ m : Fin 5, Fin (3 ^ m.1)) × Fin 4) =
          (⟨⟨l'.1 - 1, by omega⟩, ⟨idx'.1 / 3, by
            have hl_eq' : l'.1 = (l'.1 - 1) + 1 := rfl
            have hlt : idx'.1 < 3 ^ ((l'.1 - 1) + 1) := hl_eq' ▸ idx'.2
            exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 3 _))⟩⟩,
            ⟨1 + idx'.1 % 3, by have := Nat.mod_lt idx'.1 (by decide : 0 < 3); omega⟩) :=
        Prod.ext hsig.symm hx4.symm
      exact congrArg (fun p : (Σ m : Fin 5, Fin (3 ^ m.1)) × Fin 4 ↦
        s(Sum.inl (sb, Sum.inr ((s, ⟨l', idx'⟩), 0)), Sum.inl (sb, Sum.inr ((s, p.1), p.2))))
        hpair
    · let sbT : SBId k := (true, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩)
      have hrt : (Sum.inl () : SBInner) ∈ sbVerts sbT := (hsbVerts_mem sbT (Sum.inl ())).mpr hv_mem
      rw [Finset.mem_biUnion]; refine ⟨sbT, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; left
      simp only [sbRootBridgeFinset, hrt, ↓reduceIte, Finset.mem_singleton]
      rw [sbRootNbr_def]
      simp only [sbT, ↓reduceDIte]
      exact Sym2.eq_swap
    · let sbT : SBId k := (true, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩)
      have hrt : (Sum.inl () : SBInner) ∈ sbVerts sbT := (hsbVerts_mem sbT (Sum.inl ())).mpr hu_mem
      rw [Finset.mem_biUnion]; refine ⟨sbT, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; left
      simp only [sbRootBridgeFinset, hrt, ↓reduceIte, Finset.mem_singleton]
      rw [sbRootNbr_def]
      simp only [sbT, ↓reduceDIte, Bool.not_true]
    · let p := portOfSB s idx b
      let L' : Fin (k + 1) := ⟨L.1 + 1, Nat.succ_lt_succ hL⟩
      let I' : Fin (486 ^ L'.1) :=
        ⟨486 * I.1 + p.1, by rw [pow_succ']; have := I.2; have := p.2; omega⟩
      let sb' : SBId k := (st, ⟨L', I'⟩)
      have hrt : (Sum.inl () : SBInner) ∈ sbVerts sb' := (hsbVerts_mem sb' (Sum.inl ())).mpr hv_mem
      have hne0 : L'.1 ≠ 0 := by dsimp [L']; omega
      have hp_lt := p.2
      have hdiv : I'.1 / 486 = I.1 := by dsimp [I']; omega
      have hmod : I'.1 % 486 = p.1 := by dsimp [I']; omega
      rw [Finset.mem_biUnion]; refine ⟨sb', Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; left
      simp only [sbRootBridgeFinset, hrt, ↓reduceIte, Finset.mem_singleton]
      rw [sbRootNbr_def]
      simp only [sb', hne0, ↓reduceDIte]
      have hp_eq : (⟨I'.1 % 486, Nat.mod_lt _ (by decide)⟩ : Fin 486) = p := Fin.ext hmod
      rw [Sym2.eq_swap, hp_eq, portS_portOfSB, portIdx_portOfSB, portDigit_portOfSB]
      have hL_eq : (⟨L'.1 - 1, by dsimp [L']; omega⟩ : Fin (k + 1)) = L := Fin.ext rfl
      have hsig : (⟨⟨L'.1 - 1, by dsimp [L']; omega⟩, ⟨I'.1 / 486, by
          have hL_eq' : L'.1 = (L'.1 - 1) + 1 := rfl
          have hlt : I'.1 < 486 ^ ((L'.1 - 1) + 1) := hL_eq' ▸ I'.2
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 486 _))⟩⟩ :
          Σ M : Fin (k + 1), Fin (486 ^ M.1)) = ⟨L, I⟩ :=
        Sigma.ext hL_eq (heq_of_eq (Fin.ext hdiv))
      exact congrArg (fun z ↦ s(Sum.inl ((st, ⟨L', I'⟩), Sum.inl ()),
        Sum.inl ((st, z), portVert s idx b))) hsig.symm
    · let p := portOfSB s idx b
      let L' : Fin (k + 1) := ⟨L.1 + 1, Nat.succ_lt_succ hL⟩
      let I' : Fin (486 ^ L'.1) :=
        ⟨486 * I.1 + p.1, by rw [pow_succ']; have := I.2; have := p.2; omega⟩
      let sb' : SBId k := (st, ⟨L', I'⟩)
      have hrt : (Sum.inl () : SBInner) ∈ sbVerts sb' := (hsbVerts_mem sb' (Sum.inl ())).mpr hu_mem
      have hne0 : L'.1 ≠ 0 := by dsimp [L']; omega
      have hp_lt := p.2
      have hdiv : I'.1 / 486 = I.1 := by dsimp [I']; omega
      have hmod : I'.1 % 486 = p.1 := by dsimp [I']; omega
      rw [Finset.mem_biUnion]; refine ⟨sb', Finset.mem_univ _, ?_⟩
      rw [Finset.mem_union]; left
      simp only [sbRootBridgeFinset, hrt, ↓reduceIte, Finset.mem_singleton]
      rw [sbRootNbr_def]
      simp only [sb', hne0, ↓reduceDIte]
      have hp_eq : (⟨I'.1 % 486, Nat.mod_lt _ (by decide)⟩ : Fin 486) = p := Fin.ext hmod
      rw [hp_eq, portS_portOfSB, portIdx_portOfSB, portDigit_portOfSB]
      have hL_eq : (⟨L'.1 - 1, by dsimp [L']; omega⟩ : Fin (k + 1)) = L := Fin.ext rfl
      have hsig : (⟨⟨L'.1 - 1, by dsimp [L']; omega⟩, ⟨I'.1 / 486, by
          have hL_eq' : L'.1 = (L'.1 - 1) + 1 := rfl
          have hlt : I'.1 < 486 ^ ((L'.1 - 1) + 1) := hL_eq' ▸ I'.2
          exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq hlt (pow_succ' 486 _))⟩⟩ :
          Σ M : Fin (k + 1), Fin (486 ^ M.1)) = ⟨L, I⟩ :=
        Sigma.ext hL_eq (heq_of_eq (Fin.ext hdiv))
      exact congrArg (fun z ↦ s(Sum.inl ((st, ⟨L', I'⟩), Sum.inl ()),
        Sum.inl ((st, z), portVert s idx b))) hsig.symm
    · have hl := he_left v (Sym2.mem_mk_right _ _)
      rw [h2] at hl; cases hl
    · have hl := he_left u (Sym2.mem_mk_left _ _)
      rw [h1] at hl; cases hl
    · have hl := he_left u (Sym2.mem_mk_left _ _)
      rw [h1] at hl; cases hl
  have hE_tree_le : E_tree.card ≤ ∑ sb : SBId k, (sbEdges sb).card :=
    (Finset.card_le_card hE_tree_sub).trans Finset.card_biUnion_le
  have hsb_bound : ∀ sb : SBId k, 10000 * (sbEdges sb).card ≤ 12499 * (sbVerts sb).card := by
    intro sb
    have hcard_sb := hsb_card sb
    have hck_card : Fintype.card C4Key = 242 := card_c4Key_eq
    have h_ck_bridge : ∀ ck : C4Key,
        10000 * (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card ≤
          12499 * (S_ck sb ck).card + 4 := by
      intro ck
      have h1 : (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card ≤
          (c4IntEdgesOf sb ck).card + (c4ParBridgeOf sb ck).card := Finset.card_union_le _ _
      have h2 : (c4IntEdgesOf sb ck).card ≤
          (c4Edges.filter fun p ↦ p.1 ∈ S_ck sb ck ∧ p.2 ∈ S_ck sb ck).card :=
        Finset.card_image_le
      have h3 : (c4ParBridgeOf sb ck).card ≤ if (0 : Fin 4) ∈ S_ck sb ck then 1 else 0 := by
        dsimp only [c4ParBridgeOf]
        by_cases h0 : (0 : Fin 4) ∈ S_ck sb ck
        · simp only [h0, ↓reduceDIte, ↓reduceIte]
          split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty, le_refl, zero_le]
        · simp only [h0, ↓reduceDIte, ↓reduceIte, Finset.card_empty, le_refl]
      have h4 := (c4_subset_density_both (S_ck sb ck)).1
      omega
    have h_edges_split : (sbEdges sb).card ≤
        (sbRootBridgeFinset sb).card +
          ∑ ck : C4Key, (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
    by_cases hroot : (Sum.inl () : SBInner) ∈ sbVerts sb
    · have hrb : (sbRootBridgeFinset sb).card ≤ 1 := by
        dsimp only [sbRootBridgeFinset]; simp only [hroot, ↓reduceIte, Finset.card_singleton,
          le_refl]
      have hsum :
          10000 * ∑ ck : C4Key, (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card ≤
            12499 * (∑ ck : C4Key, (S_ck sb ck).card) + 242 * 4 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        calc ∑ ck : C4Key, 10000 * (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card
            ≤ ∑ ck : C4Key, (12499 * (S_ck sb ck).card + 4) :=
              Finset.sum_le_sum fun ck _ ↦ h_ck_bridge ck
          _ = ∑ ck : C4Key, 12499 * (S_ck sb ck).card + ∑ _ck : C4Key, 4 :=
              Finset.sum_add_distrib
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, hck_card, smul_eq_mul]
      simp only [hroot, ↓reduceIte] at hcard_sb
      omega
    · have hrb : (sbRootBridgeFinset sb).card = 0 := by
        dsimp only [sbRootBridgeFinset]; simp only [hroot, ↓reduceIte, Finset.card_empty]
      simp only [hroot, ↓reduceIte, zero_add] at hcard_sb
      let activeCks := Finset.univ.filter fun ck : C4Key ↦ 0 < (S_ck sb ck).card
      by_cases hact : activeCks.Nonempty
      · obtain ⟨ck₀, hck₀_mem, hck₀_min⟩ :=
          Finset.exists_min_image activeCks (fun ck ↦ ck.2.1.1) hact
        have hck₀_pos : 0 < (S_ck sb ck₀).card := (Finset.mem_filter.mp hck₀_mem).2
        have hpar0 : (c4ParBridgeOf sb ck₀).card = 0 := by
          dsimp only [c4ParBridgeOf]
          by_cases h0 : (0 : Fin 4) ∈ S_ck sb ck₀
          · simp only [h0, ↓reduceDIte]
            by_cases hl0 : ck₀.2.1.1 = 0
            · simp only [hl0, ↓reduceDIte, decide_eq_false hroot, Bool.false_eq_true, ↓reduceIte,
                Finset.card_empty]
            · simp only [hl0, ↓reduceDIte]
              let l_par : Fin 5 := ⟨ck₀.2.1.1 - 1, by omega⟩
              let idx_par : Fin (3 ^ l_par.1) :=
                ⟨ck₀.2.2.1 / 3, Nat.div_lt_of_lt_mul (by
                  have hl_eq : ck₀.2.1.1 = l_par.1 + 1 := by dsimp [l_par]; omega
                  have hlt : ck₀.2.2.1 < 3 ^ (l_par.1 + 1) := hl_eq ▸ ck₀.2.2.2
                  exact lt_of_lt_of_eq hlt (pow_succ' 3 l_par.1))⟩
              let b : Fin 3 := ⟨ck₀.2.2.1 % 3, Nat.mod_lt _ (by decide)⟩
              have hnot : ¬ (⟨1 + b.1, by have := b.2; omega⟩ ∈
                  S_ck sb (ck₀.1, ⟨l_par, idx_par⟩)) := by
                intro hp
                let ck_par : C4Key := (ck₀.1, ⟨l_par, idx_par⟩)
                have hact_par : ck_par ∈ activeCks := Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, Finset.card_pos.mpr ⟨_, hp⟩⟩
                have hmin := hck₀_min ck_par hact_par
                dsimp [ck_par, l_par] at hmin; omega
              simp only [l_par, idx_par, b, decide_eq_false hnot, Bool.false_eq_true, ↓reduceIte,
                Finset.card_empty]
          · simp only [h0, ↓reduceDIte, Finset.card_empty]
        have hck₀_bound :
            10000 * (c4IntEdgesOf sb ck₀ ∪ c4ParBridgeOf sb ck₀).card + 9996 ≤
              12499 * (S_ck sb ck₀).card := by
          have h1 : (c4IntEdgesOf sb ck₀ ∪ c4ParBridgeOf sb ck₀).card ≤
              (c4Edges.filter fun p ↦ p.1 ∈ S_ck sb ck₀ ∧ p.2 ∈ S_ck sb ck₀).card := by
            calc _ ≤ (c4IntEdgesOf sb ck₀).card + (c4ParBridgeOf sb ck₀).card :=
                  Finset.card_union_le _ _
              _ = (c4IntEdgesOf sb ck₀).card := by rw [hpar0, add_zero]
              _ ≤ _ := Finset.card_image_le
          have h2 := (c4_subset_density_both (S_ck sb ck₀)).2 hck₀_pos
          omega
        have hrest_sum :
            10000 * ∑ ck ∈ Finset.univ.erase ck₀,
                (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card ≤
              12499 * (∑ ck ∈ Finset.univ.erase ck₀, (S_ck sb ck).card) + 241 * 4 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          calc ∑ ck ∈ Finset.univ.erase ck₀,
                  10000 * (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card
              ≤ ∑ ck ∈ Finset.univ.erase ck₀, (12499 * (S_ck sb ck).card + 4) :=
                Finset.sum_le_sum fun ck _ ↦ h_ck_bridge ck
            _ = ∑ ck ∈ Finset.univ.erase ck₀, 12499 * (S_ck sb ck).card +
                  ∑ _ck ∈ Finset.univ.erase ck₀, 4 := Finset.sum_add_distrib
            _ = _ := by
                rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ck₀),
                  Finset.card_univ, hck_card, smul_eq_mul]
        have hsplit_e :=
          (Finset.add_sum_erase Finset.univ
            (fun ck ↦ (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card)
            (Finset.mem_univ ck₀)).symm
        have hsplit_v :=
          (Finset.add_sum_erase Finset.univ (fun ck ↦ (S_ck sb ck).card)
            (Finset.mem_univ ck₀)).symm
        omega
      · have hall0 : ∀ ck : C4Key, S_ck sb ck = ∅ := fun ck ↦ by
          by_contra hne
          exact hact ⟨ck, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Finset.nonempty_iff_ne_empty.mpr hne |>.card_pos⟩⟩
        have he0 : ∀ ck : C4Key, (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card = 0 := by
          intro ck
          have h1 : c4IntEdgesOf sb ck = ∅ := by
            dsimp only [c4IntEdgesOf]
            simp only [hall0 ck, Finset.notMem_empty, and_self, Finset.filter_false,
              Finset.image_empty]
          have h2 : c4ParBridgeOf sb ck = ∅ := by
            dsimp only [c4ParBridgeOf]
            simp only [hall0 ck, Finset.notMem_empty, ↓reduceDIte]
          rw [h1, h2, Finset.empty_union, Finset.card_empty]
        have hsum0 : ∑ ck : C4Key, (c4IntEdgesOf sb ck ∪ c4ParBridgeOf sb ck).card = 0 :=
          Finset.sum_eq_zero fun ck _ ↦ he0 ck
        omega
  have hsum_sb :
      10000 * ∑ sb : SBId k, (sbEdges sb).card ≤ 12499 * ∑ sb : SBId k, (sbVerts sb).card := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun sb _ ↦ hsb_bound sb
  omega

private lemma slowCycleBallGraph_localSparsity {k g : ℕ} (hk : 2 ≤ k) (hg : 2 ^ (5 * k) ≤ g) :
    HasLocalEdgeSparsity (slowCycleBallGraph k g) (2499 / 10000) 2 := by
  classical
  let G := slowCycleBallGraph k g
  let N := Fintype.card (SlowCycleBallVert k g)
  let r : ℕ := g / 2
  have hg_ge : 288 ≤ g := by
    have hp : 2 ^ 10 ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hN_le : N ≤ 3 ^ (6 * (g + 1)) := slowCycleBallGraph_card_le hk hg
  have hN_pos : 0 < N := by
    dsimp only [N]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hge : (3 ^ (g + 1)) ^ 3 ≤ Fintype.card (SL2Mod (3 ^ (g + 1))) * 2 := by
      simpa [Fintype.card_prod, Fintype.card_bool] using card_highGirthCubicGraph_ge g
    have hp1 : 1 ≤ 486 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow_pos : 0 < (3 ^ (g + 1)) ^ 3 := by positivity
    nlinarith
  have hlog_sq_lt := log_sq_lt_two_pow_of_card_le hg_ge hN_pos hN_le
  intro U hU_log
  have hU_lt : U.card < 2 ^ ((r - 1) / 5) := by
    have hU_log' : (U.card : ℝ) ≤ (Real.log N) ^ 2 := by simpa [N] using hU_log
    have : (U.card : ℝ) < ((2 ^ ((r - 1) / 5) : ℕ) : ℝ) := lt_of_le_of_lt hU_log' hlog_sq_lt
    exact_mod_cast this
  let U_tree : Finset (SlowCycleTreeVert k) :=
    Finset.univ.filter fun t ↦ (Sum.inl t : SlowCycleBallVert k g) ∈ U
  let U_exp : Fin (486 ^ (k + 1)) → Finset (SL2Mod (3 ^ (g + 1)) × Bool) := fun m ↦
    Finset.univ.filter fun x ↦ (Sum.inr (m, x) : SlowCycleBallVert k g) ∈ U
  have hU_card : U.card = U_tree.card + ∑ m : Fin (486 ^ (k + 1)), (U_exp m).card := by
    have hpart : U.card = (U.filter (fun u ↦ u.isLeft = true)).card +
        (U \ U.filter (fun u ↦ u.isLeft = true)).card := by
      rw [← Finset.card_sdiff_add_card_eq_card
        (Finset.filter_subset (fun u ↦ u.isLeft = true) U), add_comm]
    have hleft_eq : (U.filter (fun u ↦ u.isLeft = true)).card = U_tree.card := by
      refine Finset.card_bij
        (fun u hu ↦ match u with | Sum.inl t => t | Sum.inr _ => by simp at hu)
        (fun u hu ↦ by
          cases u with
          | inl t => exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).1⟩
          | inr _ => simp at hu)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          cases u₁ with | inr _ => simp at hu₁ | inl _ =>
          cases u₂ with | inr _ => simp at hu₂ | inl _ => dsimp at h; subst h; rfl)
        (fun t ht ↦ ⟨Sum.inl t, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).2, rfl⟩, rfl⟩)
    have hright_eq : (U \ U.filter (fun u ↦ u.isLeft = true)).card =
        ∑ m : Fin (486 ^ (k + 1)), (U_exp m).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun u hu ↦ match u with | Sum.inr p => ⟨p.1, p.2⟩ | Sum.inl _ => by simp at hu)
        (fun u hu ↦ by
          cases u with | inl _ => simp at hu | inr p =>
          simp only [Finset.mem_sdiff, Finset.mem_filter, Sum.isLeft_inr, Bool.false_eq_true,
            and_false, not_false_eq_true, and_true] at hu
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩)
        (fun u₁ hu₁ u₂ hu₂ h ↦ by
          cases u₁ with | inl _ => simp at hu₁ | inr p₁ =>
          cases u₂ with | inl _ => simp at hu₂ | inr p₂ =>
          simp only [Sigma.mk.inj_iff] at h
          rcases p₁ with ⟨m₁, x₁⟩; rcases p₂ with ⟨m₂, x₂⟩
          dsimp at h; obtain ⟨rfl, h2⟩ := h; cases eq_of_heq h2; rfl)
        (fun ⟨m, x⟩ hmx ↦ ⟨Sum.inr (m, x),
          Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sigma.mp hmx).2).2,
            by simp⟩, rfl⟩)
    omega
  let E_all := G.edgeFinset.filter fun e ↦ ∀ x ∈ e, x ∈ U
  let E_tree := E_all.filter fun e ↦ ∀ x ∈ e, x.isLeft = true
  have hE_all_mem : ∀ e, e ∈ E_all ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ U := fun e ↦ by
    simp [E_all]
  have hE_tree_bound : 10000 * E_tree.card ≤ 12499 * U_tree.card :=
    slowCycleBallTree_localSparsity k g U U_tree (fun t ↦ by simp [U_tree]) E_tree
      (fun e he ↦ by
        obtain ⟨he_all, he_left⟩ := Finset.mem_filter.mp he
        obtain ⟨heG, heU⟩ := (hE_all_mem e).mp he_all
        exact ⟨heG, heU, he_left⟩)
  let E_rem := E_all \ E_tree
  have hE_tree_sub : E_tree ⊆ E_all := fun e he ↦ (Finset.mem_filter.mp he).1
  have hE_all_split : E_all.card = E_tree.card + E_rem.card := by
    rw [← Finset.card_sdiff_add_card_eq_card hE_tree_sub, add_comm]
  have hrem_bound := expander_rem_bound hg_ge G
    (fun m st ↦
      let p : Fin 486 := ⟨m.1 % 486, Nat.mod_lt _ (by decide)⟩
      let I : Fin (486 ^ k) :=
        ⟨m.1 / 486, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m.2)⟩
      ((st, ⟨⟨k, Nat.lt_succ_self k⟩, I⟩), portVert (portS p) (portIdx p) (portDigit p)))
    (fun m₁ x₁ m₂ x₂ hadj ↦ by
      rcases hadj with h | h | h | h | h | h | ⟨m', x', y', h1, h2, hadjH, hne_ab⟩
      · rcases h with ⟨_, _, _, _, h1, _⟩; cases h1
      · rcases h with ⟨_, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1
      · rcases h with ⟨_, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1
      · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · rcases h with ⟨_, _, _, _, _, _, _, ⟨h1, _⟩ | ⟨h1, _⟩⟩ <;> cases h1
      · rcases h with ⟨_, _, _, _, _, ⟨h1, _⟩ | ⟨_, h2⟩⟩
        · cases h1
        · cases h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h1)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h2)
      exact ⟨rfl, hadjH, hne_ab⟩)
    (fun t m w hadj ↦ by
      rcases hadj with ⟨_, _, _, _, _, h2, _⟩ | ⟨_, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
        ⟨_, _, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ | (⟨_, h2⟩ | ⟨_, h2⟩) |
        ⟨_, _, _, _, _, _, _, ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
        ⟨st', I', s', idx', b', ⟨h1, h2⟩ | ⟨h1, _⟩⟩ |
        ⟨_, _, _, h1, _, _, _⟩ <;>
        (try exact absurd h1 Sum.inl_ne_inr) <;> (try exact absurd h2 Sum.inr_ne_inl)
      have hp := Sum.inr.inj h2
      have hm' : m = ⟨486 * I'.1 + (portOfSB s' idx' b').1, by
          rw [pow_succ']; have := I'.2; have := (portOfSB s' idx' b').2; omega⟩ :=
        congrArg Prod.fst hp
      have hm_val : m.1 = 486 * I'.1 + (portOfSB s' idx' b').1 := congrArg Fin.val hm'
      have hp_lt := (portOfSB s' idx' b').2
      have hdiv : m.1 / 486 = I'.1 := by omega
      have hmod : m.1 % 486 = (portOfSB s' idx' b').1 := by omega
      refine ⟨st', congrArg Prod.snd hp, ?_⟩
      have hp_eq : (⟨m.1 % 486, Nat.mod_lt _ (by decide)⟩ : Fin 486) = portOfSB s' idx' b' :=
        Fin.ext hmod
      have hI_eq : (⟨m.1 / 486, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using m.2)⟩ :
          Fin (486 ^ k)) = I' := Fin.ext hdiv
      rw [Sum.inl.inj h1, hp_eq]; dsimp only
      rw [portS_portOfSB, portIdx_portOfSB, portDigit_portOfSB, hI_eq])
    E_rem U_exp
    (fun e he ↦ by
      obtain ⟨he_all, he_ntree⟩ := Finset.mem_sdiff.mp he
      obtain ⟨heG, heU⟩ := (hE_all_mem e).mp he_all
      exact ⟨heG, fun h ↦ he_ntree (Finset.mem_filter.mpr ⟨he_all, h⟩),
        fun m x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heU _ hx⟩⟩)
    (fun m ↦ by
      have hm_le : (U_exp m).card ≤ U.card := by
        have : (U_exp m).card ≤ ∑ j : Fin (486 ^ (k + 1)), (U_exp j).card :=
          Finset.single_le_sum (f := fun j ↦ (U_exp j).card)
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ m)
        omega
      dsimp only [r] at hU_lt; omega)
  have hind_nat : 10000 * inducedEdgeCount G U ≤ 12499 * U.card := by
    rw [inducedEdgeCount_def]; change 10000 * E_all.card ≤ 12499 * U.card; omega
  have hind_real : ((10000 * inducedEdgeCount G U : ℕ) : ℝ) ≤ ((12499 * U.card : ℕ) : ℝ) := by
    exact_mod_cast hind_nat
  push_cast at hind_real; linarith

/-! ### 4. Main Counterexample Theorems -/

private lemma lin_lt_pow_thousandth (m : ℕ) (hm : 33 ≤ m) :
    97000 * (m + 1) < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hstep : 97000 * (m + 1 + 1) ≤ 2 * (97000 * (m + 1)) := by omega
    have hpow2 : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
    omega

/-- **Counterexample to unquantified Lemma `\label{l: assumption to vtx expanson}`**:
for `d = 3`, `c = 2499 / 10000 < 1 / 4`, `C = 2 > 1`, and `λ = 3 / 2 ∈ (1, d - 1)`, there exist
arbitrarily large `3`-regular graphs `G` satisfying local edge sparsity `(P2)`
(`HasLocalEdgeSparsity G c C`) and a vertex `v` whose ball of radius `⌊2 log log n⌋` has
strictly fewer than `10 * λ * log n / (λ - 1)^2` vertices. -/
theorem counterexample_local_vertex_expansion (N₀ : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : G.LocallyFinite),
      N₀ ≤ Fintype.card V ∧ G.IsRegularOfDegree 3 ∧
      HasLocalEdgeSparsity G (2499 / 10000) 2 ∧
      ∃ v : V,
        ((G.metricBall v ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊).ncard : ℝ) <
          10 * (3 / 2) * Real.log (Fintype.card V) / (3 / 2 - 1) ^ 2 := by
  let k := max 5000 N₀
  let g := 2 ^ (5 * k)
  let G := slowCycleBallGraph k g
  let N := Fintype.card (SlowCycleBallVert k g)
  let v₀ : SlowCycleBallVert k g :=
    Sum.inl ((false, ⟨⟨0, Nat.succ_pos k⟩, ⟨0, pow_pos (by decide) 0⟩⟩), Sum.inl ())
  have hk5000 : 5000 ≤ k := le_max_left _ _
  have hk2 : 2 ≤ k := by omega
  have hg_pos : 1 ≤ g := Nat.one_le_pow _ _ (by decide)
  have hN_ge : 3 ^ (3 * (g + 1)) ≤ N := by
    dsimp only [N]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    have hge : (3 ^ (g + 1)) ^ 3 ≤ Fintype.card (SL2Mod (3 ^ (g + 1))) * 2 := by
      simpa [Fintype.card_prod, Fintype.card_bool] using card_highGirthCubicGraph_ge g
    have hp1 : 1 ≤ 486 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow3 : 3 ^ (3 * (g + 1)) = (3 ^ (g + 1)) ^ 3 := by rw [mul_comm, Nat.pow_mul]
    nlinarith
  have hkN₀ : N₀ ≤ N := by
    have h1 : N₀ ≤ k := le_max_right _ _
    have h2 : k ≤ 5 * k := by omega
    have h3 : 5 * k < 2 ^ (5 * k) := Nat.lt_pow_self (by decide)
    have h4 : g + 1 ≤ 3 ^ (g + 1) := Nat.le_of_lt (Nat.lt_pow_self (by decide))
    have hp3 : 3 ^ (g + 1) ≤ 3 ^ (3 * (g + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hlogN_ge_nat : ((2 ^ (5 * k + 1) : ℕ) : ℝ) ≤ Real.log N := by
    have hpow_le : 2 ^ (5 * k + 1) ≤ 3 * (g + 1) := by
      rw [pow_succ']; dsimp only [g]; omega
    have h1 : ((3 ^ (3 * (g + 1)) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
    have hpos : (0 : ℝ) < ((3 ^ (3 * (g + 1)) : ℕ) : ℝ) := by positivity
    calc ((2 ^ (5 * k + 1) : ℕ) : ℝ) ≤ ((3 * (g + 1) : ℕ) : ℝ) := by exact_mod_cast hpow_le
      _ = ((3 * (g + 1) : ℕ) : ℝ) * 1 := by ring
      _ ≤ ((3 * (g + 1) : ℕ) : ℝ) * Real.log 3 := by
          gcongr
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ ≤ Real.log 3 := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
      _ = Real.log ((3 ^ (3 * (g + 1)) : ℕ) : ℝ) := by
          push_cast; rw [Real.log_pow]; push_cast; rfl
      _ ≤ Real.log N := Real.log_le_log hpos h1
  have hN_le : N ≤ 3 ^ (6 * (g + 1)) := slowCycleBallGraph_card_le hk2 le_rfl
  have hlogN_le_pow : Real.log N ≤ ((2 ^ (5 * k + 4) : ℕ) : ℝ) := by
    have h1 : (N : ℝ) ≤ ((3 ^ (6 * (g + 1)) : ℕ) : ℝ) := by exact_mod_cast hN_le
    have hpos : (0 : ℝ) < (N : ℝ) := by
      have : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (by decide)) hN_ge; exact_mod_cast this
    have hnat : 12 * (g + 1) ≤ 2 ^ (5 * k + 4) := by
      have h16 : 2 ^ (5 * k + 4) = 16 * 2 ^ (5 * k) := by rw [pow_add]; ring
      have hpow4 : 16 ≤ 2 ^ (5 * k) := by
        have : 2 ^ 4 ≤ 2 ^ (5 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        exact this
      dsimp only [g]; omega
    calc Real.log N ≤ Real.log ((3 ^ (6 * (g + 1)) : ℕ) : ℝ) := Real.log_le_log hpos h1
      _ = (6 * (g + 1) : ℕ) * Real.log 3 := by push_cast; rw [Real.log_pow]; norm_num
      _ ≤ (6 * (g + 1) : ℕ) * 2 := by
          gcongr; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
      _ = ((12 * (g + 1) : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 ^ (5 * k + 4) : ℕ) : ℝ) := by exact_mod_cast hnat
  have hlog2_lt : Real.log 2 ≤ 7 / 10 := by
    have h1 : (2 : ℝ) ^ 10 ≤ (Real.exp 1) ^ 7 := by
      have he : (271 : ℝ) / 100 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      calc (2 : ℝ) ^ 10 ≤ ((271 : ℝ) / 100) ^ 7 := by norm_num
        _ ≤ (Real.exp 1) ^ 7 := pow_le_pow_left₀ (by norm_num) he 7
    have h2 : 10 * Real.log 2 ≤ 7 := by
      calc 10 * Real.log 2 = Real.log ((2 : ℝ) ^ 10) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log ((Real.exp 1) ^ 7) := Real.log_le_log (by positivity) h1
        _ = 7 * Real.log (Real.exp 1) := by rw [Real.log_pow]; norm_num
        _ = 7 := by rw [Real.log_exp]; ring
    linarith
  have hlog2_gt : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have h1 : (Real.exp 1) ^ 2 ≤ (2 : ℝ) ^ 3 := by
      have he : Real.exp 1 ≤ (272 : ℝ) / 100 := by linarith [Real.exp_one_lt_d9]
      calc (Real.exp 1) ^ 2 ≤ ((272 : ℝ) / 100) ^ 2 := pow_le_pow_left₀ (Real.exp_pos 1).le he 2
        _ ≤ (2 : ℝ) ^ 3 := by norm_num
    have h2 : 2 ≤ 3 * Real.log 2 := by
      calc (2 : ℝ) = 2 * Real.log (Real.exp 1) := by rw [Real.log_exp]; ring
        _ = Real.log ((Real.exp 1) ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log ((2 : ℝ) ^ 3) := Real.log_le_log (by positivity) h1
        _ = 3 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith
  let R := ⌊2 * Real.log (Real.log N)⌋₊
  have hlogN_pos : 0 < Real.log N := by
    have : (1 : ℝ) ≤ ((2 ^ (5 * k + 1) : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow _ _ (by decide)
    linarith
  have hR_le : R ≤ 11 * k := by
    apply Nat.floor_le_of_le
    have hloglog : Real.log (Real.log N) ≤ ((5 * k + 4 : ℕ) : ℝ) * (7 / 10) := by
      have h1 : Real.log (Real.log N) ≤ ((5 * k + 4 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log (Real.log N) ≤ Real.log ((2 ^ (5 * k + 4) : ℕ) : ℝ) :=
              Real.log_le_log hlogN_pos hlogN_le_pow
          _ = ((5 * k + 4 : ℕ) : ℝ) * Real.log 2 := by push_cast; rw [Real.log_pow]; push_cast; rfl
      have hnn : (0 : ℝ) ≤ ((5 * k + 4 : ℕ) : ℝ) := by positivity
      nlinarith
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    push_cast at hloglog ⊢; linarith
  have hR_ge : 33000 ≤ R := by
    have hloglog : ((5 * k + 1 : ℕ) : ℝ) * (2 / 3) ≤ Real.log (Real.log N) := by
      have h1 : ((5 * k + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.log N) := by
        calc ((5 * k + 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 ^ (5 * k + 1) : ℕ) : ℝ) := by
              push_cast; rw [Real.log_pow]; push_cast; rfl
          _ ≤ Real.log (Real.log N) := Real.log_le_log (by positivity) hlogN_ge_nat
      have hnn : (0 : ℝ) ≤ ((5 * k + 1 : ℕ) : ℝ) := by positivity
      nlinarith
    have hlt_R : ((33000 : ℕ) : ℝ) ≤ 2 * Real.log (Real.log N) := by
      have hk_r : (5000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk5000
      push_cast at hloglog ⊢; linarith
    exact Nat.le_floor hlt_R
  refine ⟨SlowCycleBallVert k g, inferInstance, G, inferInstance, hkN₀,
    slowCycleBallGraph_isRegularOfDegree k g,
    slowCycleBallGraph_localSparsity hk2 le_rfl, v₀, ?_⟩
  have hball_le := slowCycleBallGraph_ball_ncard_le k g R hR_le
  have hexp_half_le : Real.exp ((R : ℝ) / 2) ≤ Real.log N := by
    have hR_floor : (R : ℝ) ≤ 2 * Real.log (Real.log N) :=
      Nat.floor_le (by
        have h1 : 1 ≤ ((2 ^ (5 * k + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow _ _ (by decide)
        have h2 : 1 ≤ Real.log N := le_trans h1 hlogN_ge_nat
        have h3 : 0 ≤ Real.log (Real.log N) := Real.log_nonneg h2
        linarith)
    have hdiv : (R : ℝ) / 2 ≤ Real.log (Real.log N) := by linarith
    calc Real.exp ((R : ℝ) / 2) ≤ Real.exp (Real.log (Real.log N)) := Real.exp_le_exp.mpr hdiv
      _ = Real.log N := Real.exp_log hlogN_pos
  have hexp_half_lb : ((16487 : ℝ) / 10000) ^ R ≤ Real.exp ((R : ℝ) / 2) := by
    have hbase : (16487 : ℝ) / 10000 ≤ Real.exp (1 / 2) := by
      have hsq : ((16487 : ℝ) / 10000) ^ 2 ≤ (Real.exp (1 / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        have he : (271828 : ℝ) / 100000 ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        norm_num; linarith
      nlinarith [Real.exp_pos (1 / 2)]
    calc ((16487 : ℝ) / 10000) ^ R ≤ (Real.exp (1 / 2)) ^ R :=
          pow_le_pow_left₀ (by norm_num) hbase R
      _ = Real.exp ((R : ℝ) * (1 / 2)) := (Real.exp_nat_mul (1 / 2) R).symm.trans (by ring_nf)
      _ = Real.exp ((R : ℝ) / 2) := by ring_nf
  have hbern : (2 : ℝ) ^ (R / 1000) ≤ ((16487 : ℝ) / 16470) ^ R := by
    have hstep : (2 : ℝ) ≤ ((16487 : ℝ) / 16470) ^ 1000 := by
      have h1 : (1 : ℝ) + (1000 : ℕ) * ((17 : ℝ) / 16470) ≤
          (1 + (17 : ℝ) / 16470) ^ 1000 :=
        one_add_mul_le_pow (by norm_num) 1000
      have h2 : (1 : ℝ) + (17 : ℝ) / 16470 = (16487 : ℝ) / 16470 := by norm_num
      rw [h2] at h1
      norm_num at h1
      exact h1.trans' (by norm_num)
    have hdiv : 1000 * (R / 1000) ≤ R := Nat.mul_div_le R 1000
    calc (2 : ℝ) ^ (R / 1000) ≤ (((16487 : ℝ) / 16470) ^ 1000) ^ (R / 1000) :=
          pow_le_pow_left₀ (by norm_num) hstep (R / 1000)
      _ = ((16487 : ℝ) / 16470) ^ (1000 * (R / 1000)) := (pow_mul _ 1000 (R / 1000)).symm
      _ ≤ ((16487 : ℝ) / 16470) ^ R := pow_le_pow_right₀ (by norm_num) hdiv
  have hlin_lt : (97 : ℝ) * ((R : ℝ) + 1) < (2 : ℝ) ^ (R / 1000) := by
    have hm33 : 33 ≤ R / 1000 := by omega
    have hnat_R : R + 1 ≤ 1000 * (R / 1000 + 1) := by omega
    have hlin := lin_lt_pow_thousandth (R / 1000) hm33
    have hlin_r : ((97000 * (R / 1000 + 1) : ℕ) : ℝ) < ((2 ^ (R / 1000) : ℕ) : ℝ) := by
      exact_mod_cast hlin
    have hnat_r : ((R + 1 : ℕ) : ℝ) ≤ ((1000 * (R / 1000 + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat_R
    push_cast at hnat_r hlin_r ⊢; linarith
  have hratio_lt : 1938 * ((R : ℝ) + 1) * ((1647 : ℝ) / 1000) ^ R <
      20 * ((16487 : ℝ) / 10000) ^ R := by
    have h1 : (97 : ℝ) * ((R : ℝ) + 1) < ((16487 : ℝ) / 16470) ^ R := lt_of_lt_of_le hlin_lt hbern
    have hpos : (0 : ℝ) < ((1647 : ℝ) / 1000) ^ R := by positivity
    have h2 : (97 : ℝ) * ((R : ℝ) + 1) * ((1647 : ℝ) / 1000) ^ R <
        ((16487 : ℝ) / 16470) ^ R * ((1647 : ℝ) / 1000) ^ R :=
      mul_lt_mul_of_pos_right h1 hpos
    have hprod : ((16487 : ℝ) / 16470) ^ R * ((1647 : ℝ) / 1000) ^ R =
        ((16487 : ℝ) / 10000) ^ R := by
      rw [← mul_pow]; congr 1; norm_num
    rw [hprod] at h2
    have hnn : (0 : ℝ) ≤ ((R : ℝ) + 1) * ((1647 : ℝ) / 1000) ^ R := by positivity
    linarith
  have hrhs_eq :
      10 * ((3 : ℝ) / 2) * Real.log (Fintype.card (SlowCycleBallVert k g)) / (3 / 2 - 1) ^ 2 =
        60 * Real.log N := by
    norm_num [N]; ring
  rw [hrhs_eq]
  change ((G.metricBall v₀ R).ncard : ℝ) < 60 * Real.log N
  linarith [hball_le, hratio_lt, hexp_half_lb, hexp_half_le, hlogN_pos]

/-- Negation of the unquantified local vertex expansion statement across all `d ≥ 3`,
`0 < c < 1 / 4`, `C > 1`, and `1 < λ < d - 1` (witnessed at `d = 3`, `c = 2499 / 10000`,
`C = 2`, `λ = 3 / 2`). -/
theorem not_ball_growth_for_all_d_and_c :
    ¬ (∀ (d : ℕ), 3 ≤ d → ∀ (c C lam : ℝ), 0 < c → c < 1 / 4 → 1 < C → 1 < lam → lam < d - 1 →
      ∃ N₀ : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        N₀ ≤ Fintype.card V → G.IsRegularOfDegree d → HasLocalEdgeSparsity G c C →
        ∀ v : V,
          10 * lam * Real.log (Fintype.card V) / (lam - 1) ^ 2 ≤
            ((G.metricBall v ⌊2 * Real.log (Real.log (Fintype.card V))⌋₊).ncard : ℝ)) := by
  intro hall
  obtain ⟨N₀, hN₀⟩ := hall 3 le_rfl (2499 / 10000) 2 (3 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨V, instF, G, instLF, hcard, hreg, hsp, v, hlt⟩ :=
    counterexample_local_vertex_expansion N₀
  exact not_le_of_gt hlt (@hN₀ V instF G instLF hcard hreg hsp v)

end Counterexample

end Papers.arxiv_2408_04599
