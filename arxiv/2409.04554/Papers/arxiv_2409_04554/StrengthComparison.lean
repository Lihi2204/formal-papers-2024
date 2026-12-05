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

public import Papers.arxiv_2409_04554.RelaxationComparison
public import Papers.arxiv_2409_04554.TightGapConstruction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Arbitrarily Large LP Relaxation Gaps (Proposition 10)

Formalization of Proposition 10(i)–(ii) and its cyclic FRLP extension: for every gap factor
`γ > 1`, there exist FRLP instances (both original symmetric-routing and cyclic-routing) whose
continuous LP relaxation ratios `disaggLPOptVal / aggLPOptVal` and `aggLPOptVal / tightLPOptVal`
are at least `γ`, for `arXiv:2409.04554v2` (*The Strength of Flow Refueling Location Problem
Formulations and an Extension to Cyclic Routing*) under standard Lean axioms. All declarations
reside in `namespace Papers.arxiv_2409_04554`.

## Main declarations

- `prop10Part1Graph`, `prop10Part1Network`, `prop10Part1Path`, `prop10Part1Demand`,
  `prop10Part1Instance`, `prop10Part1_disaggLPOptVal_ge`, `prop10Part1_aggLPOptVal_le`,
  `prop10_disaggLPOptVal_gap`, `prop10_cyclic_disaggLPOptVal_gap`: unbounded relative gap
  `γ * aggLPOptVal ≤ disaggLPOptVal` (Proposition 10(i) and cyclic extension).
- `prop10_tightLPOptVal_gap`, `prop10_cyclic_tightLPOptVal_gap`: unbounded relative gap
  `γ * tightLPOptVal ≤ aggLPOptVal` (Proposition 10(ii) and cyclic extension, built on the
  clique-walk instance `prop10Part2Instance` from `TightGapConstruction`).

## Source correspondence

Formalizes Section 3 Proposition 10(i)–(ii) (`\label{prop_looseness_of_relaxations}`,
`main.tex:834-1105`, Figures 3–4 `\label{fig_proof_of_prop_looseness_of_relaxations_1}` and
`\label{fig_proof_of_prop_looseness_of_relaxations_2_general_n}`) and its cyclic FRLP extension
(`main.tex:1201`) of `main.tex` (`arXiv:2409.04554v2`).
-/

public section

open TauCeti

namespace Papers.arxiv_2409_04554

/-! ### Proposition 10(i): unbounded gap between `disaggLPOptVal` and `aggLPOptVal` -/

section Prop10Part1

private def prop10Part1Adj (n : ℕ) (u v : Fin (2 * n)) : Prop :=
  (u.1 = 0 ∧ 1 ≤ v.1 ∧ v.1 ≤ n) ∨
  (v.1 = 0 ∧ 1 ≤ u.1 ∧ u.1 ≤ n) ∨
  (1 ≤ u.1 ∧ u.1 ≤ n ∧ v.1 = n + 1) ∨
  (1 ≤ v.1 ∧ v.1 ≤ n ∧ u.1 = n + 1) ∨
  (n + 1 ≤ u.1 ∧ u.1 + 1 = v.1) ∨
  (n + 1 ≤ v.1 ∧ v.1 + 1 = u.1)

private lemma prop10Part1Adj_symm (n : ℕ) {u v : Fin (2 * n)}
    (h : prop10Part1Adj n u v) : prop10Part1Adj n v u := by
  rcases h with h | h | h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

private lemma prop10Part1Adj_loopless (n : ℕ) (u : Fin (2 * n)) : ¬ prop10Part1Adj n u u := by
  rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ | ⟨_, h2, h3⟩ | ⟨_, h2, h3⟩ | ⟨_, h⟩ | ⟨_, h⟩) <;> omega

/-- Undirected simple graph for Proposition 10(i) on `2n` vertices (`0..2n-1` for `1..2n`). -/
def prop10Part1Graph (n : ℕ) : SimpleGraph (Fin (2 * n)) where
  Adj := prop10Part1Adj n
  symm := ⟨fun _ _ ↦ prop10Part1Adj_symm n⟩
  loopless := ⟨prop10Part1Adj_loopless n⟩

/-- Weighted network for Proposition 10(i) with uniform edge length `d` (`0 ≤ d`). -/
noncomputable def prop10Part1Network (n : ℕ) (d : ℝ) (hd : 0 ≤ d) : Network (Fin (2 * n)) where
  graph := prop10Part1Graph n
  edgeLen _ _ := d
  edgeLen_symm := rfl
  edgeLen_nonneg := hd

private lemma walk_getVert_succ {V : Type*} {G : SimpleGraph V} {u v w : V}
    (h : G.Adj u v) (p : G.Walk v w) (k : ℕ) :
    (SimpleGraph.Walk.cons h p).getVert (k + 1) = p.getVert k :=
  rfl

private lemma prop10Part1_adj_tail (n k : ℕ) (hk1 : n + 1 + k < 2 * n)
    (hk2 : n + 1 + (k + 1) < 2 * n) :
    (prop10Part1Graph n).Adj ⟨n + 1 + k, hk1⟩ ⟨n + 1 + (k + 1), hk2⟩ :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega⟩))))

private lemma prop10Part1_adj0 (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    (prop10Part1Graph n).Adj ⟨0, by omega⟩ ⟨j.1 + 1, by omega⟩ :=
  Or.inl ⟨rfl, by dsimp; omega, by dsimp; omega⟩

private lemma prop10Part1_adj1 (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    (prop10Part1Graph n).Adj ⟨j.1 + 1, by omega⟩ ⟨n + 1, by omega⟩ :=
  Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, by dsimp; omega, rfl⟩))

private def prop10Part1Tail (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n - 2) :
    (prop10Part1Graph n).Walk ⟨n + 1 + k, by omega⟩ ⟨2 * n - 1, by omega⟩ :=
  if hkeq : k = n - 2 then
    SimpleGraph.Walk.nil.copy (Fin.ext (by dsimp; omega)) rfl
  else
    have hlt : k + 1 ≤ n - 2 := by omega
    SimpleGraph.Walk.cons (prop10Part1_adj_tail n k (by omega) (by omega))
      (prop10Part1Tail n hn (k + 1) hlt)
termination_by (n - 2) - k
decreasing_by omega

private lemma prop10Part1Tail_length (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n - 2) :
    (prop10Part1Tail n hn k hk).length = n - 2 - k := by
  rw [prop10Part1Tail]
  split_ifs with hkeq
  · simp; omega
  · rw [SimpleGraph.Walk.length_cons, prop10Part1Tail_length n hn (k + 1) (by omega)]
    omega
termination_by (n - 2) - k
decreasing_by omega

private lemma prop10Part1Tail_getVert (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n - 2) (i : ℕ)
    (hi : i ≤ n - 2 - k) :
    (prop10Part1Tail n hn k hk).getVert i = ⟨n + 1 + k + i, by omega⟩ := by
  rw [prop10Part1Tail]
  split_ifs with hkeq
  · have hi0 : i = 0 := by omega
    subst hi0
    rw [SimpleGraph.Walk.getVert_zero]
    rfl
  · rcases Nat.eq_zero_or_pos i with rfl | hipos
    · rw [SimpleGraph.Walk.getVert_zero]
      rfl
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hipos.ne'
      rw [walk_getVert_succ, prop10Part1Tail_getVert n hn (k + 1) (by omega) j (by omega)]
      ext; dsimp; omega
termination_by (n - 2) - k
decreasing_by omega

/-- Path `r_j = (0, j + 1, n + 1, n + 2, …, 2n - 1)` in `prop10Part1Graph n` for `n ≥ 2` and
`j : Fin n`. -/
def prop10Part1Path (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    (prop10Part1Graph n).Walk ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ :=
  SimpleGraph.Walk.cons (prop10Part1_adj0 n hn j)
    (SimpleGraph.Walk.cons (prop10Part1_adj1 n hn j) (prop10Part1Tail n hn 0 (by omega)))

private lemma prop10Part1Path_length (n : ℕ) (hn : 2 ≤ n) (j : Fin n) :
    (prop10Part1Path n hn j).length = n := by
  dsimp only [prop10Part1Path]
  rw [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_cons,
    prop10Part1Tail_length n hn 0 (by omega)]
  omega

private lemma prop10Part1Path_getVert (n : ℕ) (hn : 2 ≤ n) (j : Fin n) (k : ℕ) (hk : k ≤ n) :
    (prop10Part1Path n hn j).getVert k =
      if k = 0 then ⟨0, by omega⟩
      else if k = 1 then ⟨j.1 + 1, by omega⟩
      else ⟨n + k - 1, by omega⟩ := by
  rcases k with _ | k
  · dsimp only [prop10Part1Path]
    rw [SimpleGraph.Walk.getVert_zero]
    rfl
  · rcases k with _ | k
    · dsimp only [prop10Part1Path]
      rw [walk_getVert_succ, SimpleGraph.Walk.getVert_zero]
      rfl
    · dsimp only [prop10Part1Path]
      rw [walk_getVert_succ, walk_getVert_succ,
        prop10Part1Tail_getVert n hn 0 (by omega) k (by omega)]
      have hne0 : k + 1 + 1 ≠ 0 := by omega
      have hne1 : k + 1 + 1 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      ext; dsimp; omega

private lemma prop10Part1Path_injective (n : ℕ) (hn : 2 ≤ n) :
    Function.Injective (prop10Part1Path n hn) := by
  intro j₁ j₂ h
  have h1 := congrArg (fun w ↦ w.getVert 1) h
  rw [prop10Part1Path_getVert n hn j₁ 1 (by omega),
    prop10Part1Path_getVert n hn j₂ 1 (by omega)] at h1
  simp only [Nat.one_ne_zero, ↓reduceIte] at h1
  exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)

/-- Single OD demand for Proposition 10(i) from `0` to `2n - 1` with all `n` parallel-branch
paths `prop10Part1Path n hn j`. -/
noncomputable def prop10Part1Demand (n : ℕ) (hn : 2 ≤ n) (d flow : ℝ) (hd : 0 ≤ d)
    (hflow : 0 ≤ flow) : FRLPDemand (prop10Part1Network n d hd) where
  origin := ⟨0, by omega⟩
  dest := ⟨2 * n - 1, by omega⟩
  flow := flow
  flow_nonneg := hflow
  paths := Finset.univ.image (prop10Part1Path n hn)
  paths_nonempty := ⟨prop10Part1Path n hn ⟨0, by omega⟩,
    Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩

/-- Complete original FRLP instance for Proposition 10(i) with budget `∑ x ≤ 2`. -/
noncomputable def prop10Part1Instance (n : ℕ) (hn : 2 ≤ n) (d flow : ℝ) (hd : 0 ≤ d)
    (hflow : 0 ≤ flow) : FRLPInstance (Fin (2 * n)) Unit where
  net := prop10Part1Network n d hd
  travelRange := d
  travelRange_nonneg := hd
  adj_edgeLen_le := fun _ ↦ le_rfl
  demand := fun _ ↦ prop10Part1Demand n hn d flow hd hflow
  lpFeasible := budgetBox (Fin (2 * n)) 2
  lpFeasible_polytope := isPolytope_budgetBox (Fin (2 * n)) 2
  lpFeasible_subset_unitBox := budgetBox_subset_unitBox (Fin (2 * n)) 2

private lemma prop10Part1_walkCutFamily_sub {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    (j : Fin n) :
    (prop10Part1Network n d hd.le).walkCutFamily d (prop10Part1Path n hn j) ⊆
      (Finset.univ : Finset (Fin (2 * n))).image
        (fun v : Fin (2 * n) ↦ ({v} : Finset (Fin (2 * n)))) := by
  intro S hS
  let net := prop10Part1Network n d hd.le
  let w : net.graph.Walk ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ := prop10Part1Path n hn j
  have hS' : S ∈ net.walkCutFamily d w := hS
  rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff] at hS'
  let c := net.roundTripArrowWalk w
  have hlen : c.length = 2 * n := by
    change (net.roundTripArrowWalk w).length = 2 * n
    rw [net.roundTripArrowWalk_length]
    change 2 * (prop10Part1Path n hn j).length = 2 * n
    rw [prop10Part1Path_length]
  have hcpos : 0 < c.length := by rw [hlen]; omega
  rcases hS' with ⟨h0, _⟩ | ⟨_, i, rfl⟩
  · change c.length = 0 at h0; omega
  · have hstep : ∀ r, cyclicStepLen net.toDigraphNetwork c r = d := fun r ↦ by
      rw [cyclicStepLen_def]; split_ifs
      · rfl
    have hseg : ∀ a b, a ≤ b → cyclicSegLen net.toDigraphNetwork c a b = (b - a : ℕ) * d := by
      intro a b _
      rw [cyclicSegLen_def, Finset.sum_congr rfl fun r _ ↦ hstep r,
        Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hsub : cycleCut net.toDigraphNetwork d c i = {cyclicVert c (c.length + i.1)} := by
      ext v
      rw [Finset.mem_singleton, mem_cycleCut_iff]
      constructor
      · rintro ⟨m, _, hseg_le, rfl⟩
        rcases eq_or_ne m 0 with rfl | hm0
        · rw [Nat.sub_zero]
        · have hm2 : (c.length + i.1 + 1 - (c.length + i.1 - m) : ℕ) = m + 1 := by omega
          rw [hseg _ _ (by omega), hm2] at hseg_le
          have hge2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
          nlinarith
      · rintro rfl
        refine ⟨0, hcpos, ?_, by rw [Nat.sub_zero]⟩
        rw [Nat.sub_zero, hseg _ _ (Nat.le_succ _),
          show (c.length + i.1).succ - (c.length + i.1) = 1 by omega, Nat.cast_one, one_mul]
    rw [hsub]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private lemma prop10Part1_walkCutFamily_eq {n : ℕ} (hn : 2 ≤ n) {d : ℝ} (hd : 0 < d)
    (j : Fin n) :
    (prop10Part1Network n d hd.le).walkCutFamily d (prop10Part1Path n hn j) =
      ({({⟨0, by omega⟩} : Finset (Fin (2 * n))), {⟨j.1 + 1, by omega⟩}} ∪
        ((Finset.Ico (n + 1) (2 * n)).attach.image fun k ↦
          ({⟨k.1, (Finset.mem_Ico.mp k.2).2⟩} : Finset (Fin (2 * n))))) := by
  let net := prop10Part1Network n d hd.le
  let w : net.graph.Walk ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ := prop10Part1Path n hn j
  let c := net.roundTripArrowWalk w
  have hlen : c.length = 2 * n := by
    change (net.roundTripArrowWalk w).length = 2 * n
    rw [net.roundTripArrowWalk_length]
    change 2 * (prop10Part1Path n hn j).length = 2 * n
    rw [prop10Part1Path_length]
  have hcpos : 0 < c.length := by rw [hlen]; omega
  have hstep : ∀ r, cyclicStepLen net.toDigraphNetwork c r = d := fun r ↦ by
    rw [cyclicStepLen_def]; split_ifs
    · rfl
  have hseg : ∀ a b, a ≤ b → cyclicSegLen net.toDigraphNetwork c a b = (b - a : ℕ) * d := by
    intro a b _
    rw [cyclicSegLen_def, Finset.sum_congr rfl fun r _ ↦ hstep r,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hcut_eq : ∀ i : Fin c.length,
      cycleCut net.toDigraphNetwork d c i = {cyclicVert c i.1} := fun i ↦ by
    ext v
    rw [Finset.mem_singleton, mem_cycleCut_iff]
    constructor
    · rintro ⟨m, _, hseg_le, rfl⟩
      rcases eq_or_ne m 0 with rfl | hm0
      · rw [Nat.sub_zero, add_comm c.length i.1, cyclicVert_add_length]
      · have hm2 : (c.length + i.1 + 1 - (c.length + i.1 - m) : ℕ) = m + 1 := by omega
        rw [hseg _ _ (by omega), hm2] at hseg_le
        have hge2 : (2 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ m + 1)
        nlinarith
    · rintro rfl
      refine ⟨0, hcpos, ?_, ?_⟩
      · rw [Nat.sub_zero, hseg _ _ (Nat.le_succ _), show c.length + i.1 + 1 - (c.length + i.1) = 1
          by omega, Nat.cast_one, one_mul]
      · rw [Nat.sub_zero, add_comm c.length i.1, cyclicVert_add_length]
  have hvert : ∀ (k : ℕ) (hk : k ≤ n),
      cyclicVert c k =
        if k = 0 then ⟨0, by omega⟩
        else if k = 1 then ⟨j.1 + 1, by omega⟩
        else ⟨n + k - 1, by omega⟩ := fun k hk ↦ by
    have hk' : k ≤ w.length := by
      change k ≤ (prop10Part1Path n hn j).length
      rw [prop10Part1Path_length]; exact hk
    rw [cyclicVert_roundTripArrowWalk_le net w hk']
    exact prop10Part1Path_getVert n hn j k hk
  ext S
  change S ∈ net.walkCutFamily d w ↔ _
  rw [Network.mem_walkCutFamily_iff, mem_cycleCutFamily_iff]
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
    Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro (⟨h0, _⟩ | ⟨_, i, rfl⟩)
    · rw [hlen] at h0; omega
    · rw [hcut_eq i]
      have hi : i.1 < 2 * n := lt_of_lt_of_eq i.2 hlen
      by_cases hle : i.1 ≤ n
      · rw [hvert i.1 hle]
        split_ifs with h0 h1
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · right; refine ⟨n + i.1 - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          congr 1
      · have hgt : n < i.1 := Nat.lt_of_not_le hle
        have hback : cyclicVert c i.1 = (prop10Part1Path n hn j).getVert (2 * n - i.1) := by
          have hwlen : w.length = n := prop10Part1Path_length n hn j
          have hk' : i.1 - w.length ≤ w.length := by omega
          have heq := cyclicVert_roundTripArrowWalk_add net w hk'
          rw [show w.length + (i.1 - w.length) = i.1 by omega,
            show w.length - (i.1 - w.length) = 2 * n - i.1 by omega] at heq
          exact heq
        rw [hback, prop10Part1Path_getVert n hn j (2 * n - i.1) (by omega)]
        split_ifs with h0 h1
        · omega
        · exact Or.inl (Or.inr rfl)
        · right; refine ⟨n + (2 * n - i.1) - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          congr 1
  · rintro ((rfl | rfl) | ⟨k, hk, rfl⟩)
    · refine Or.inr ⟨hcpos, ⟨0, hcpos⟩, ?_⟩
      rw [hcut_eq ⟨0, hcpos⟩, hvert 0 (by omega)]; simp
    · have hc1 : 1 < c.length := by rw [hlen]; omega
      refine Or.inr ⟨hcpos, ⟨1, hc1⟩, ?_⟩
      rw [hcut_eq ⟨1, hc1⟩, hvert 1 (by omega)]; simp
    · obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      have hi_le : k - n + 1 ≤ n := by omega
      have hi_lt : k - n + 1 < c.length := by rw [hlen]; omega
      refine Or.inr ⟨hcpos, ⟨k - n + 1, hi_lt⟩, ?_⟩
      rw [hcut_eq ⟨k - n + 1, hi_lt⟩, hvert (k - n + 1) hi_le]
      have hne0 : k - n + 1 ≠ 0 := by omega
      have hne1 : k - n + 1 ≠ 1 := by omega
      simp only [hne0, hne1, ↓reduceIte]
      congr 1; ext; dsimp; omega

private lemma prop10Part1_aggCutFamily_mem {n : ℕ} (hn : 2 ≤ n) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 ≤ flow) :
    let q := prop10Part1Demand n hn d flow hd.le hflow
    ({⟨0, by omega⟩} : Finset (Fin (2 * n))) ∈ q.aggCutFamily d ∧
    (Finset.Ico 1 (n + 1)).attach.image (fun k ↦ (⟨k.1, by
      have := (Finset.mem_Ico.mp k.2).2; omega⟩ : Fin (2 * n))) ∈ q.aggCutFamily d ∧
    ∀ k, n + 1 ≤ k → ∀ (hk2 : k < 2 * n),
      ({⟨k, hk2⟩} : Finset (Fin (2 * n))) ∈ q.aggCutFamily d := by
  intro q
  have hmem_cut : ∀ j : Fin n,
      ({⟨0, by omega⟩} : Finset (Fin (2 * n))) ∈
        q.disaggCutFamily d (prop10Part1Path n hn j) ∧
      ({⟨j.1 + 1, by omega⟩} : Finset (Fin (2 * n))) ∈
        q.disaggCutFamily d (prop10Part1Path n hn j) ∧
      ∀ k, n + 1 ≤ k → ∀ (hk2 : k < 2 * n),
        ({⟨k, hk2⟩} : Finset (Fin (2 * n))) ∈ q.disaggCutFamily d (prop10Part1Path n hn j) := by
    intro j
    change _ ∈ (prop10Part1Network n d hd.le).walkCutFamily d (prop10Part1Path n hn j) ∧
      _ ∈ (prop10Part1Network n d hd.le).walkCutFamily d (prop10Part1Path n hn j) ∧
      ∀ k, n + 1 ≤ k → ∀ (hk2 : k < 2 * n),
        _ ∈ (prop10Part1Network n d hd.le).walkCutFamily d (prop10Part1Path n hn j)
    rw [prop10Part1_walkCutFamily_eq hn hd j]
    refine ⟨by simp, by simp, fun k hk1 hk2 ↦ ?_⟩
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨⟨k, Finset.mem_Ico.mpr ⟨hk1, hk2⟩⟩, Finset.mem_attach _ _, rfl⟩)
  refine ⟨?_, ?_, ?_⟩
  · rw [FRLPDemand.mem_aggCutFamily_iff, mem_aggCutFamilyOf_iff]
    refine ⟨fun _ _ ↦ {⟨0, by omega⟩}, fun r hr ↦ ?_, fun v ↦ ?_⟩
    · change r ∈ Finset.univ.image (prop10Part1Path n hn) at hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact (hmem_cut j).1
    · constructor
      · intro hv
        exact ⟨prop10Part1Path n hn ⟨0, by omega⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), hv⟩
      · rintro ⟨_, _, hv⟩; exact hv
  · rw [FRLPDemand.mem_aggCutFamily_iff, mem_aggCutFamilyOf_iff]
    let j_of : ∀ r ∈ q.paths, Fin n := fun r hr ↦
      (Finset.mem_image.mp (hr : r ∈ Finset.univ.image (prop10Part1Path n hn))).choose
    have hj_spec : ∀ r (hr : r ∈ q.paths), prop10Part1Path n hn (j_of r hr) = r := fun r hr ↦
      (Finset.mem_image.mp (hr : r ∈ Finset.univ.image (prop10Part1Path n hn))).choose_spec.2
    let f : ∀ r ∈ q.paths, Finset (Fin (2 * n)) := fun r hr ↦
      {⟨(j_of r hr).1 + 1, by omega⟩}
    refine ⟨f, fun r hr ↦ ?_, fun v ↦ ?_⟩
    · have hcut_eq : q.disaggCutFamily d r =
          q.disaggCutFamily d (prop10Part1Path n hn (j_of r hr)) :=
        congrArg (q.disaggCutFamily d) (hj_spec r hr).symm
      rw [hcut_eq]
      exact (hmem_cut (j_of r hr)).2.1
    · constructor
      · intro hv
        obtain ⟨⟨k, hk⟩, _, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
        let j : Fin n := ⟨k - 1, by omega⟩
        have hjmem : prop10Part1Path n hn j ∈ q.paths :=
          Finset.mem_image_of_mem _ (Finset.mem_univ j)
        refine ⟨prop10Part1Path n hn j, hjmem, ?_⟩
        have hch : j_of (prop10Part1Path n hn j) hjmem = j :=
          prop10Part1Path_injective n hn (hj_spec _ hjmem)
        dsimp only [f]
        rw [Finset.mem_singleton]
        ext; dsimp; rw [hch]; dsimp [j]; omega
      · rintro ⟨r, hr, hv⟩
        dsimp only [f] at hv
        rw [Finset.mem_singleton] at hv; subst hv
        refine Finset.mem_image.mpr ⟨⟨(j_of r hr).1 + 1,
          Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _, rfl⟩
  · intro k hk1 hk2
    rw [FRLPDemand.mem_aggCutFamily_iff, mem_aggCutFamilyOf_iff]
    refine ⟨fun _ _ ↦ {⟨k, hk2⟩}, fun r hr ↦ ?_, fun v ↦ ?_⟩
    · change r ∈ Finset.univ.image (prop10Part1Path n hn) at hr
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
      exact (hmem_cut j).2.2 k hk1 hk2
    · constructor
      · intro hv
        exact ⟨prop10Part1Path n hn ⟨0, by omega⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), hv⟩
      · rintro ⟨_, _, hv⟩; exact hv

/-- Lower bound `flow ≤ (prop10Part1Instance ...).disaggLPOptVal` witnessed at `x' = 1 / n`. -/
theorem prop10Part1_disaggLPOptVal_ge {n : ℕ} (hn : 2 ≤ n) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 ≤ flow) :
    flow ≤ (prop10Part1Instance n hn d flow hd.le hflow).disaggLPOptVal := by
  let inst := prop10Part1Instance n hn d flow hd.le hflow
  let x' : Fin (2 * n) → ℝ := fun _ ↦ 1 / (n : ℝ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hx' : x' ∈ inst.lpFeasible := by
    rw [show inst.lpFeasible = budgetBox (Fin (2 * n)) 2 from rfl, mem_budgetBox_iff,
      mem_unitBox_iff]
    refine ⟨fun _ ↦ ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))⟩,
      ?_⟩
    simp only [x', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_ofNat]
    rw [mul_one_div, mul_div_cancel_right₀ _ hn_pos.ne']
  have hbdd : BddAbove ((fun x ↦ ∑ q : Unit, inst.disaggV q x) '' inst.lpFeasible) :=
    ⟨flow, by
      rintro _ ⟨x, hx, rfl⟩
      dsimp only
      rw [Fintype.sum_unique]
      exact disaggVal_le_flow hflow fun _ _ S _ ↦ Finset.sum_nonneg fun v _ ↦
        (mem_unitBox_iff.mp (inst.lpFeasible_subset_unitBox hx) v).1⟩
  have hdisagg_ge : flow ≤ inst.disaggV () x' := by
    rw [FRLPInstance.disaggV_def, disaggVal_def]
    let z : inst.net.graph.Walk (inst.demand ()).origin (inst.demand ()).dest → ℝ :=
      fun _ ↦ 1 / (n : ℝ)
    have hz_mem : z ∈ disaggLPSet (inst.demand ()).paths
        ((inst.demand ()).disaggCutFamily d) x' := by
      refine mem_disaggLPSet_iff.mpr ⟨fun _ _ ↦ ⟨by positivity,
        (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))⟩, ?_, ?_⟩
      · have hcard : (inst.demand ()).paths.card = n := by
          change (Finset.univ.image (prop10Part1Path n hn)).card = n
          rw [Finset.card_image_of_injective _ (prop10Part1Path_injective n hn),
            Finset.card_univ, Fintype.card_fin]
        simp only [z, Finset.sum_const, nsmul_eq_mul, hcard]
        rw [mul_one_div, div_self hn_pos.ne']
      · intro r hr S hS
        change r ∈ Finset.univ.image (prop10Part1Path n hn) at hr
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr
        have hS' : S ∈ (prop10Part1Network n d hd.le).walkCutFamily d (prop10Part1Path n hn j) :=
          hS
        have hS_sub := prop10Part1_walkCutFamily_sub hn hd j hS'
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hS_sub
        simp [z, x']
    have hbdd_lp : BddAbove ((fun z : _ → ℝ ↦ ∑ r ∈ (inst.demand ()).paths, flow * z r) ''
        disaggLPSet (inst.demand ()).paths ((inst.demand ()).disaggCutFamily d) x') := by
      refine ⟨flow, ?_⟩
      rintro _ ⟨z', hz', rfl⟩
      have hz'_sum := (mem_disaggLPSet_iff.mp hz').2.1
      calc ∑ r ∈ (inst.demand ()).paths, flow * z' r
          = flow * ∑ r ∈ (inst.demand ()).paths, z' r := by rw [Finset.mul_sum]
        _ ≤ flow * 1 := mul_le_mul_of_nonneg_left hz'_sum hflow
        _ = flow := mul_one flow
    have hcard : (inst.demand ()).paths.card = n := by
      change (Finset.univ.image (prop10Part1Path n hn)).card = n
      rw [Finset.card_image_of_injective _ (prop10Part1Path_injective n hn),
        Finset.card_univ, Fintype.card_fin]
    have hsum_z : ∑ r ∈ (inst.demand ()).paths, flow * z r = flow := by
      simp only [z, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [mul_left_comm, mul_one_div, div_self hn_pos.ne', mul_one]
    exact hsum_z ▸ le_csSup hbdd_lp ⟨z, hz_mem, rfl⟩
  rw [FRLPInstance.disaggLPOptVal_def]
  exact hdisagg_ge.trans (by simpa [Fintype.sum_unique] using le_csSup hbdd ⟨x', hx', rfl⟩)

/-- Upper bound `(prop10Part1Instance ...).aggLPOptVal ≤ (2 / (n + 1)) * flow`. -/
theorem prop10Part1_aggLPOptVal_le {n : ℕ} (hn : 2 ≤ n) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 ≤ flow) :
    (prop10Part1Instance n hn d flow hd.le hflow).aggLPOptVal ≤ (2 / ((n : ℝ) + 1)) * flow := by
  let inst := prop10Part1Instance n hn d flow hd.le hflow
  rw [FRLPInstance.aggLPOptVal_def]
  have hne : inst.lpFeasible.Nonempty := ⟨0, mem_budgetBox_iff.mpr
    ⟨mem_unitBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
  refine csSup_le (Set.Nonempty.image _ hne) ?_
  rintro _ ⟨x, hx, rfl⟩
  dsimp only
  rw [Fintype.sum_unique]
  have hx_box := inst.lpFeasible_subset_unitBox hx
  have hx_sum : ∑ v : Fin (2 * n), x v ≤ 2 := (mem_budgetBox_iff.mp hx).2
  have hx_nn : ∀ S ∈ (inst.demand ()).aggCutFamily d, 0 ≤ ∑ j ∈ S, x j :=
    fun S _ ↦ Finset.sum_nonneg fun v _ ↦ (mem_unitBox_iff.mp hx_box v).1
  change inst.aggV () x ≤ (2 / ((n : ℝ) + 1)) * flow
  rw [FRLPInstance.aggV_def, show inst.travelRange = d from rfl,
    show (inst.demand ()).flow = flow from rfl, aggVal_eq hflow hx_nn]
  obtain ⟨h0_mem, hmid_mem, htail_mem⟩ := prop10Part1_aggCutFamily_mem hn hd hflow
  have hcap_le0 : aggCap ((inst.demand ()).aggCutFamily d) x ≤ x ⟨0, by omega⟩ := by
    have h1 := aggCap_le_sum h0_mem (x := x)
    rw [Finset.sum_singleton] at h1
    exact h1
  let mid : Finset (Fin (2 * n)) :=
    (Finset.Ico 1 (n + 1)).attach.image fun k ↦ ⟨k.1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩
  have hcap_le_mid : aggCap ((inst.demand ()).aggCutFamily d) x ≤ ∑ j ∈ mid, x j :=
    aggCap_le_sum hmid_mem (x := x)
  have hcap_le_tail : ∀ k (hk : k ∈ Finset.Ico (n + 1) (2 * n)),
      aggCap ((inst.demand ()).aggCutFamily d) x ≤ x ⟨k, (Finset.mem_Ico.mp hk).2⟩ := fun k hk ↦ by
    have hmem := htail_mem k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
    have h1 := aggCap_le_sum hmem (x := x)
    rw [Finset.sum_singleton] at h1
    exact h1
  have hsum_part : x ⟨0, by omega⟩ + ∑ j ∈ mid, x j +
      ∑ k ∈ (Finset.Ico (n + 1) (2 * n)).attach,
        x ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ = ∑ v : Fin (2 * n), x v := by
    let g : ℕ → ℝ := fun k ↦ if h : k < 2 * n then x ⟨k, h⟩ else 0
    have hinj1 : Function.Injective (fun k : {k // k ∈ Finset.Ico 1 (n + 1)} ↦
        (⟨k.1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩ : Fin (2 * n))) :=
      fun a b h ↦ Subtype.ext (congrArg Fin.val h)
    rw [Finset.sum_image (fun a _ b _ h ↦ hinj1 h)]
    have hmid_eq : ∑ k ∈ (Finset.Ico 1 (n + 1)).attach,
        x ⟨k.1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩ =
        ∑ k ∈ Finset.Ico 1 (n + 1), g k := by
      rw [← Finset.sum_attach (Finset.Ico 1 (n + 1)) g]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [g]; split_ifs with h
        · rfl
        · exact absurd (by have := (Finset.mem_Ico.mp k.2).2; omega) h
    have htail_eq : ∑ k ∈ (Finset.Ico (n + 1) (2 * n)).attach,
        x ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ =
        ∑ k ∈ Finset.Ico (n + 1) (2 * n), g k := by
      rw [← Finset.sum_attach (Finset.Ico (n + 1) (2 * n)) g]
      exact Finset.sum_congr rfl fun k _ ↦ by
        dsimp only [g]; split_ifs with h
        · rfl
        · exact absurd (Finset.mem_Ico.mp k.2).2 h
    rw [hmid_eq, htail_eq, add_assoc, Finset.sum_Ico_consecutive g (by omega : 1 ≤ n + 1)
      (by omega : n + 1 ≤ 2 * n)]
    have h0_eq : x ⟨0, by omega⟩ = g 0 := by
      dsimp only [g]; split_ifs with h
      · rfl
      · exact absurd (by omega) h
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * n) g
    simp only [Nat.zero_add] at hbot
    rw [h0_eq, ← hbot, ← Finset.range_eq_Ico, ← Fin.sum_univ_eq_sum_range g (2 * n)]
    exact Finset.sum_congr rfl fun v _ ↦ by
      dsimp only [g]; split_ifs with h
      · rfl
      · exact absurd v.2 h
  have htail_sum :
      ((2 * n - (n + 1) : ℕ) : ℝ) * aggCap ((inst.demand ()).aggCutFamily d) x ≤
        ∑ k ∈ (Finset.Ico (n + 1) (2 * n)).attach,
          x ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ := by
    calc ((2 * n - (n + 1) : ℕ) : ℝ) * aggCap ((inst.demand ()).aggCutFamily d) x
        = ∑ _ ∈ (Finset.Ico (n + 1) (2 * n)).attach,
            aggCap ((inst.demand ()).aggCutFamily d) x := by
          simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      _ ≤ ∑ k ∈ (Finset.Ico (n + 1) (2 * n)).attach,
            x ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩ :=
          Finset.sum_le_sum fun k _ ↦ hcap_le_tail k.1 k.2
  have hn_cast : (2 : ℝ) + ((2 * n - (n + 1) : ℕ) : ℝ) = (n : ℝ) + 1 := by
    have hnat : 2 + (2 * n - (n + 1)) = n + 1 := by omega
    exact_mod_cast hnat
  have hmul : ((n : ℝ) + 1) * aggCap ((inst.demand ()).aggCutFamily d) x ≤ 2 := by
    nlinarith [htail_sum, hcap_le0, hcap_le_mid, hsum_part, hx_sum, hn_cast]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hcap_le : aggCap ((inst.demand ()).aggCutFamily d) x ≤ 2 / ((n : ℝ) + 1) :=
    (le_div_iff₀ hn1_pos).mpr (by linarith)
  calc flow * aggCap ((inst.demand ()).aggCutFamily d) x
      ≤ flow * (2 / ((n : ℝ) + 1)) := mul_le_mul_of_nonneg_left hcap_le hflow
    _ = (2 / ((n : ℝ) + 1)) * flow := mul_comm _ _

/-- **Proposition 10(i)**: For any gap factor `γ > 1` (and any `d > 0`, `flow > 0`), there exists
an original deviation FRLP instance whose disaggregated LP relaxation is at least `γ` times larger
than its aggregated LP relaxation. -/
theorem prop10_disaggLPOptVal_gap {γ : ℝ} (hγ : 1 < γ) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 < flow) :
    ∃ (N : ℕ) (inst : FRLPInstance (Fin N) Unit),
      inst.travelRange = d ∧ (inst.demand ()).flow = flow ∧
      γ * inst.aggLPOptVal ≤ inst.disaggLPOptVal := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * γ)
  let n : ℕ := max 2 m
  have hn : 2 ≤ n := le_max_left 2 m
  let inst := prop10Part1Instance n hn d flow hd.le hflow.le
  refine ⟨2 * n, inst, rfl, rfl, ?_⟩
  have hagg_le := prop10Part1_aggLPOptVal_le hn hd hflow.le
  have hdisagg_ge := prop10Part1_disaggLPOptVal_ge hn hd hflow.le
  have hn_gt : 2 * γ < (n : ℝ) + 1 := by
    have hm' : 2 * γ < (n : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast le_max_right 2 m)
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hratio : γ * (2 / ((n : ℝ) + 1)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hn1_pos]
    linarith
  calc γ * inst.aggLPOptVal
      ≤ γ * ((2 / ((n : ℝ) + 1)) * flow) :=
        mul_le_mul_of_nonneg_left hagg_le (by linarith)
    _ = (γ * (2 / ((n : ℝ) + 1))) * flow := by ring
    _ ≤ 1 * flow := mul_le_mul_of_nonneg_right hratio hflow.le
    _ = flow := one_mul flow
    _ ≤ inst.disaggLPOptVal := hdisagg_ge

/-- Cyclic FRLP counterpart of Proposition 10(i): for any `γ > 1`, there exists a cyclic FRLP
instance with `γ * cinst.aggLPOptVal ≤ cinst.disaggLPOptVal`. -/
theorem prop10_cyclic_disaggLPOptVal_gap {γ : ℝ} (hγ : 1 < γ) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 < flow) :
    ∃ (N : ℕ) (cinst : CyclicFRLPInstance (Fin N) Unit),
      cinst.travelRange = d ∧ (cinst.demand ()).flow = flow ∧
      γ * cinst.aggLPOptVal ≤ cinst.disaggLPOptVal := by
  obtain ⟨N, inst, hd', hf', hgap⟩ := prop10_disaggLPOptVal_gap hγ hd hflow
  refine ⟨N, inst.toCyclicFRLPInstance, hd', hf', ?_⟩
  simpa [FRLPInstance.aggLPOptVal_def, FRLPInstance.disaggLPOptVal_def,
    CyclicFRLPInstance.aggLPOptVal_def, CyclicFRLPInstance.disaggLPOptVal_def] using hgap

end Prop10Part1

/-! ### Proposition 10(ii): unbounded gap between `aggLPOptVal` and `tightLPOptVal` -/

section Prop10Part2Gap

/-- **Proposition 10(ii)**: For any gap factor `γ > 1` (and any `d > 0`, `flow > 0`), there exists
an original deviation FRLP instance whose aggregated LP relaxation is at least `γ` times larger
than its tightest concave-envelope LP relaxation `tightLPOptVal`. -/
theorem prop10_tightLPOptVal_gap {γ : ℝ} (hγ : 1 < γ) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 < flow) :
    ∃ (N : ℕ) (inst : FRLPInstance (Fin N) Unit),
      inst.travelRange = d ∧ (inst.demand ()).flow = flow ∧
      γ * inst.tightLPOptVal ≤ inst.aggLPOptVal := by
  obtain ⟨m, hm⟩ := exists_nat_gt (6 * γ)
  let n : ℕ := max 2 m
  have hn : 2 ≤ n := le_max_left 2 m
  let inst := prop10Part2Instance hn hd flow hflow.le
  refine ⟨2 * n + 4, inst, prop10Part2Instance_travelRange hn hd flow hflow.le,
    prop10Part2Instance_demand_flow hn hd flow hflow.le, ?_⟩
  have htight_le := prop10Part2_tightLPOptVal_le hn hd hflow.le
  have hagg_ge := prop10Part2_aggLPOptVal_ge hn hd hflow.le
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm' : 6 * γ ≤ (n : ℝ) := (le_of_lt hm).trans (by exact_mod_cast le_max_right 2 m)
  have hratio : γ * (6 / (n : ℝ)) ≤ 1 := by
    rw [mul_div_assoc', div_le_one hn_pos]
    linarith
  calc γ * inst.tightLPOptVal
      ≤ γ * ((6 / (n : ℝ)) * flow) :=
        mul_le_mul_of_nonneg_left htight_le (by linarith)
    _ = (γ * (6 / (n : ℝ))) * flow := by ring
    _ ≤ 1 * flow := mul_le_mul_of_nonneg_right hratio hflow.le
    _ = flow := one_mul flow
    _ ≤ inst.aggLPOptVal := hagg_ge

/-- Cyclic FRLP counterpart of Proposition 10(ii): for any `γ > 1`, there exists a cyclic FRLP
instance with `γ * cinst.tightLPOptVal ≤ cinst.aggLPOptVal`. -/
theorem prop10_cyclic_tightLPOptVal_gap {γ : ℝ} (hγ : 1 < γ) {d flow : ℝ} (hd : 0 < d)
    (hflow : 0 < flow) :
    ∃ (N : ℕ) (cinst : CyclicFRLPInstance (Fin N) Unit),
      cinst.travelRange = d ∧ (cinst.demand ()).flow = flow ∧
      γ * cinst.tightLPOptVal ≤ cinst.aggLPOptVal := by
  obtain ⟨N, inst, hd', hf', hgap⟩ := prop10_tightLPOptVal_gap hγ hd hflow
  refine ⟨N, inst.toCyclicFRLPInstance, hd', hf', ?_⟩
  simpa [FRLPInstance.tightLPOptVal_def, FRLPInstance.aggLPOptVal_def,
    CyclicFRLPInstance.tightLPOptVal_def, CyclicFRLPInstance.aggLPOptVal_def] using hgap

end Prop10Part2Gap

end Papers.arxiv_2409_04554

