module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Fahrbach, Srikumar Ramalingam,
   Morteza Zadimoghaddam, Sara Ahmadian, Gui Citovsky, Giulia DeSalvo, "GIST: Greedy Independent
   Set Thresholding for Max-Min Diversification with Submodular Utility", arXiv:2405.18754,
   https://arxiv.org/abs/2405.18754. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_18754.BoundedGraph
public import Papers.arxiv_2405_18754.RegularCSP
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.PCP.Encoded.Count
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# APX-Completeness of Maximum Independent Set on Max-Degree-3 Graphs (Lemma 4.3)

This module gives an unconditional proof of **Lemma 4.3** (`lem:bounded_degree_mis_hardness`,
citing Alimonti & Kann, Theorem 3.2) in Fahrbach et al. (`arXiv:2405.18754`): the Maximum
Independent Set problem on graphs of maximum degree at most `3` is **APX-complete**.

Specifically:
1. **APX membership**: `BoundedGraph.greedyMIS` computes a maximal independent set in polynomial
   time, guaranteeing `4 · |greedyMIS G| ≥ indepNum G` whenever `G.MaxDegLe 3`
   (`degThreeMIS_in_APX`).
2. **APX-hardness**: Starting from `satToRegularTwoCSP`, we form the bounded-incidence
   vertex-label conflict graph `conflictGraph` (maximum incidence `≤ conflictDelta`), then apply
   `subdivideToDegThree` to reduce maximum degree to `≤ 3`. This yields `satToDegThreeMIS`,
   establishing `GapDegThreeMIS_npHard` and `P_eq_NP_of_degThreeMIS_approx`.

## Main definitions

* `Papers.arxiv_2405_18754.conflictDelta`, `Papers.arxiv_2405_18754.conflictGraph`.
* `Papers.arxiv_2405_18754.DegThreeMISInstance`, `Papers.arxiv_2405_18754.GapDegThreeMIS`.
* `Papers.arxiv_2405_18754.epsDegThreeMIS`, `Papers.arxiv_2405_18754.satToDegThreeMIS`.

## Main results

* `Papers.arxiv_2405_18754.degThreeMIS_in_APX`: polynomial-time `1/4`-approximation for
  max-degree-3 MIS.
* `Papers.arxiv_2405_18754.GapDegThreeMIS_npHard`: **Lemma 4.3** (gap form).
* `Papers.arxiv_2405_18754.P_eq_NP_of_degThreeMIS_approx`: **Lemma 4.3** (no PTAS unless
  `P = NP`).
* `Papers.arxiv_2405_18754.degThreeMIS_hardness_nonvacuous`: concrete YES/NO witnesses.
-/

public section

namespace Papers.arxiv_2405_18754

open Cslib.PCP Cslib.PCP.Encoded Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM

/-! ### Conflict graph from regular loopless 2-CSP -/

/-- Explicit decoding from `0..127` to `PCPAlpha = Bool × (Fin 6 → Bool)`. -/
def natToPCP (k : ℕ) : PCPAlpha :=
  (k.testBit 6, fun i : Fin 6 ↦ k.testBit i.1)

/-- Explicit encoding from `PCPAlpha` to `0..127`. -/
def pcpToNat (a : PCPAlpha) : ℕ :=
  (if a.1 then 64 else 0) +
  (if a.2 0 then 1 else 0) + (if a.2 1 then 2 else 0) + (if a.2 2 then 4 else 0) +
  (if a.2 3 then 8 else 0) + (if a.2 4 then 16 else 0) + (if a.2 5 then 32 else 0)

theorem pcpToNat_lt (a : PCPAlpha) : pcpToNat a < 128 := by
  unfold pcpToNat
  split_ifs <;> omega

theorem natToPCP_pcpToNat (a : PCPAlpha) : natToPCP (pcpToNat a) = a := by
  rcases a with ⟨b, f⟩
  have hf : ∀ (b b0 b1 b2 b3 b4 b5 : Bool),
      natToPCP (pcpToNat (b, ![b0, b1, b2, b3, b4, b5])) = (b, ![b0, b1, b2, b3, b4, b5]) := by
    decide
  have hfeq : f = ![f 0, f 1, f 2, f 3, f 4, f 5] := by
    funext i; fin_cases i <;> rfl
  rw [hfeq]
  exact hf b (f 0) (f 1) (f 2) (f 3) (f 4) (f 5)

theorem pcpToNat_natToPCP {k : ℕ} (hk : k < 128) : pcpToNat (natToPCP k) = k := by
  have hall : ∀ x : Fin 128, pcpToNat (natToPCP x.1) = x.1 := by decide
  exact hall ⟨k, hk⟩

/-- Fixed incidence upper bound of `conflictGraph` on `dReg`-regular 2-CSP graphs. -/
def conflictDelta : ℕ :=
  127 + 256 * dReg

theorem two_le_conflictDelta : 2 ≤ conflictDelta := by
  unfold conflictDelta; omega

/-- Pairs `(c₁, c₂) ∈ Fin 128 × Fin 128` with `c₁ < c₂`. -/
private def cloudPairs128 : List (Fin 128 × Fin 128) :=
  (List.finRange 128).flatMap fun c1 ↦
    ((List.finRange 128).filter fun c2 ↦ decide (c1.1 < c2.1)).map fun c2 ↦ (c1, c2)

/-- All pairs `(c₁, c₂) ∈ Fin 128 × Fin 128`. -/
private def allPairs128 : List (Fin 128 × Fin 128) :=
  (List.finRange 128).flatMap fun c1 ↦ (List.finRange 128).map fun c2 ↦ (c1, c2)

/-- Vertex-label conflict graph `H(g)` on `128 · g.vertices` vertices (`128 * u + c`). -/
def conflictGraph (g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)) : BoundedGraph where
  numVertices := 128 * g.vertices
  edges :=
    ((List.range g.vertices).flatMap fun u ↦
      cloudPairs128.map fun p ↦ (128 * u + p.1.1, 128 * u + p.2.1)) ++
    (g.edges.flatMap fun e ↦
      (allPairs128.filter fun p ↦ !e.constraint (natToPCP p.1.1) (natToPCP p.2.1)).map fun p ↦
        (128 * e.src + p.1.1, 128 * e.dst + p.2.1))

theorem isWellFormed_conflictGraph {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (hwf : g.WellFormed) (hloop : g.IsLoopless) : (conflictGraph g).IsWellFormed := by
  intro d hd
  simp only [conflictGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_filter] at hd
  dsimp only [conflictGraph]
  rcases hd with ⟨u, hu, ⟨c1, c2⟩, hp, rfl⟩ | ⟨e, he, ⟨c1, c2⟩, ⟨-, -⟩, rfl⟩
  · have hlt : c1.1 < c2.1 := by
      simp only [cloudPairs128, List.mem_flatMap, List.mem_map, List.mem_filter,
        decide_eq_true_eq] at hp
      obtain ⟨a, -, b, ⟨-, hab⟩, heq⟩ := hp
      cases heq
      exact hab
    dsimp only
    exact ⟨by omega, by omega, by omega⟩
  · have hbd := hwf e he
    have hne : e.src ≠ e.dst := hloop e he
    dsimp only
    exact ⟨by omega, by omega, by omega⟩

private theorem countP_finRange_eq_card {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter fun x : Fin n ↦ p x = true).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter p)]
  congr 1; ext x; simp

private theorem sum_map_finRange_eq_sum {n : ℕ} (f : Fin n → ℕ) :
    ((List.finRange n).map f).sum = ∑ x : Fin n, f x := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1; ext x; simp

private theorem countP_cloudPairs128_eq (c : Fin 128) :
    cloudPairs128.countP (fun p ↦ decide (p.1.1 = c.1 ∨ p.2.1 = c.1)) = 127 := by
  unfold cloudPairs128
  rw [countP_flatMap_eq_sum, sum_map_finRange_eq_sum]
  have hterm : ∀ c1 : Fin 128,
      (((List.finRange 128).filter fun c2 ↦ decide (c1.1 < c2.1)).map fun c2 ↦ (c1, c2)).countP
        (fun p ↦ decide (p.1.1 = c.1 ∨ p.2.1 = c.1)) =
      if c1.1 < c.1 then 1 else if c1.1 = c.1 then 127 - c.1 else 0 := by
    intro c1
    rw [List.countP_map, List.countP_filter, countP_finRange_eq_card]
    simp only [Function.comp_apply]
    by_cases hlt : c1.1 < c.1
    · simp only [hlt, ↓reduceIte]
      have hfilt : (Finset.univ.filter fun x : Fin 128 ↦
          (decide (c1.1 = c.1 ∨ x.1 = c.1) && decide (c1.1 < x.1)) = true) = {c} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
          decide_eq_true_eq, Finset.mem_singleton]
        constructor
        · rintro ⟨heq | heq, _⟩
          · omega
          · exact Fin.ext heq
        · rintro rfl; exact ⟨Or.inr rfl, hlt⟩
      rw [hfilt]; simp
    · simp only [hlt, ↓reduceIte]
      by_cases heq : c1.1 = c.1
      · simp only [heq, ↓reduceIte, true_or, decide_true, Bool.true_and, decide_eq_true_eq]
        have hbij : ((Finset.univ : Finset (Fin 128)).filter fun x ↦ c.1 < x.1).card =
            (Finset.univ : Finset (Fin (127 - c.1))).card := by
          refine Finset.card_bij (fun x hx ↦ ⟨x.1 - (c.1 + 1), by
            have := (Finset.mem_filter.1 hx).2; omega⟩) ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x hx y hy h
            have hx1 := (Finset.mem_filter.1 hx).2
            have hy1 := (Finset.mem_filter.1 hy).2
            have hv := congrArg Fin.val h; dsimp at hv
            exact Fin.ext (by omega)
          · intro j _
            refine ⟨⟨c.1 + 1 + j.1, by omega⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
            exact Fin.ext (by dsimp; omega)
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      · simp only [heq, ↓reduceIte, false_or]
        have hfilt : (Finset.univ.filter fun x : Fin 128 ↦
            (decide (x.1 = c.1) && decide (c1.1 < x.1)) = true) = ∅ := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
            decide_eq_true_eq, Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2⟩; omega
        rw [hfilt]; simp
  rw [Finset.sum_congr rfl fun c1 _ ↦ hterm c1]
  have hsplit : ∑ c1 : Fin 128, (if c1.1 < c.1 then 1 else if c1.1 = c.1 then 127 - c.1 else 0) =
      (∑ c1 : Fin 128, if c1.1 < c.1 then 1 else 0) +
      (∑ c1 : Fin 128, if c1.1 = c.1 then 127 - c.1 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c1 _ ↦ ?_
    by_cases h1 : c1.1 < c.1 <;> by_cases h2 : c1.1 = c.1 <;> simp [h1, h2]
  rw [hsplit]
  have hsum1 : (∑ c1 : Fin 128, if c1.1 < c.1 then 1 else 0) = c.1 := by
    rw [Finset.sum_boole, Nat.cast_id]
    have hbij : ((Finset.univ : Finset (Fin 128)).filter fun x ↦ x.1 < c.1).card =
        (Finset.univ : Finset (Fin c.1)).card := by
      refine Finset.card_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.1 hx).2⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin c.1 → ℕ) h)
      · intro j _
        exact ⟨⟨j.1, j.2.trans c.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, j.2⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hsum2 : (∑ c1 : Fin 128, if c1.1 = c.1 then 127 - c.1 else 0) = 127 - c.1 := by
    have : ∀ c1 : Fin 128, (if c1.1 = c.1 then 127 - c.1 else 0) =
        if c1 = c then 127 - c.1 else 0 := fun c1 ↦ by
      by_cases h : c1 = c
      · subst h; simp
      · have hne : c1.1 ≠ c.1 := fun heq ↦ h (Fin.ext heq)
        simp [h, hne]
    simp_rw [this]
    simp
  rw [hsum1, hsum2]
  omega

private theorem countP_allPairs128_fst (c : Fin 128) :
    allPairs128.countP (fun p ↦ decide (p.1.1 = c.1)) = 128 := by
  unfold allPairs128
  rw [countP_flatMap_eq_sum, sum_map_finRange_eq_sum]
  have hterm : ∀ c1 : Fin 128,
      ((List.finRange 128).map fun c2 ↦ (c1, c2)).countP (fun p ↦ decide (p.1.1 = c.1)) =
        if c1 = c then 128 else 0 := by
    intro c1
    rw [List.countP_map, countP_finRange_eq_card]
    by_cases h : c1 = c
    · subst h; simp
    · have hne : c1.1 ≠ c.1 := fun heq ↦ h (Fin.ext heq)
      simp [h, hne]
  rw [Finset.sum_congr rfl fun c1 _ ↦ hterm c1]
  simp

private theorem countP_allPairs128_snd (c : Fin 128) :
    allPairs128.countP (fun p ↦ decide (p.2.1 = c.1)) = 128 := by
  unfold allPairs128
  rw [countP_flatMap_eq_sum, sum_map_finRange_eq_sum]
  have hterm : ∀ c1 : Fin 128,
      ((List.finRange 128).map fun c2 ↦ (c1, c2)).countP (fun p ↦ decide (p.2.1 = c.1)) = 1 := by
    intro c1
    rw [List.countP_map, countP_finRange_eq_card]
    simp only [Function.comp_apply]
    have hfilt : (Finset.univ.filter fun x : Fin 128 ↦ decide (x.1 = c.1) = true) = {c} := by
      ext x; simp [Fin.ext_iff]
    rw [hfilt]; simp
  rw [Finset.sum_congr rfl fun c1 _ ↦ hterm c1]
  simp

/-- Every vertex of `conflictGraph g` is incident to at most `conflictDelta` edges in the list. -/
theorem incidence_conflictGraph_le {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (hloop : g.IsLoopless)
    (hsrc : ∀ u < g.vertices, g.edges.countP (fun e ↦ decide (e.src = u)) = dReg)
    (hdst : ∀ u < g.vertices, g.edges.countP (fun e ↦ decide (e.dst = u)) = dReg)
    {x : ℕ} (hx : x < (conflictGraph g).numVertices) :
    (conflictGraph g).edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤ conflictDelta := by
  let u := x / 128
  let c : Fin 128 := ⟨x % 128, Nat.mod_lt x (by omega)⟩
  have hu : u < g.vertices := by
    change x < 128 * g.vertices at hx
    omega
  have hxc : x = 128 * u + c.1 := by
    dsimp [u, c]; omega
  simp only [conflictGraph, List.countP_append, countP_flatMap_eq_sum]
  have hpart1 : ((List.range g.vertices).map fun v ↦
      (cloudPairs128.map fun p ↦ (128 * v + p.1.1, 128 * v + p.2.1)).countP
        (fun d ↦ decide (d.1 = x ∨ d.2 = x))).sum = 127 := by
    have hterm : ∀ v ∈ List.range g.vertices,
        (cloudPairs128.map fun p ↦ (128 * v + p.1.1, 128 * v + p.2.1)).countP
          (fun d ↦ decide (d.1 = x ∨ d.2 = x)) = if v = u then 127 else 0 := by
      intro v _
      rw [List.countP_map]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        calc cloudPairs128.countP
              ((fun d ↦ decide (d.1 = x ∨ d.2 = x)) ∘ fun p ↦ (128 * u + p.1.1, 128 * u + p.2.1))
            = cloudPairs128.countP (fun p ↦ decide (p.1.1 = c.1 ∨ p.2.1 = c.1)) := by
              refine List.countP_congr fun p _ ↦ ?_
              simp only [Function.comp_apply, decide_eq_true_eq]
              omega
          _ = 127 := countP_cloudPairs128_eq c
      · simp only [hvu, ↓reduceIte]
        rw [List.countP_eq_zero]
        intro p _
        simp only [Function.comp_apply, decide_eq_true_eq]
        omega
    rw [List.map_congr_left hterm]
    clear hterm
    have hsum : ∀ n, u < n → ((List.range n).map fun v ↦ if v = u then 127 else 0).sum = 127 := by
      intro n hn
      induction n with
      | zero => omega
      | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
        by_cases hm : m = u
        · subst hm
          have h0 : ((List.range u).map fun v ↦ if v = u then 127 else 0).sum = 0 := by
            rw [List.sum_eq_zero_iff]
            intro y hy
            simp only [List.mem_map, List.mem_range] at hy
            obtain ⟨i, hi, rfl⟩ := hy
            simp [Nat.ne_of_lt hi]
          simp [h0]
        · simp [ih (by omega), hm]
    exact hsum g.vertices hu
  have hpart2 : (g.edges.map fun e ↦
      ((allPairs128.filter fun p ↦ !e.constraint (natToPCP p.1.1) (natToPCP p.2.1)).map
        fun p ↦ (128 * e.src + p.1.1, 128 * e.dst + p.2.1)).countP
        (fun d ↦ decide (d.1 = x ∨ d.2 = x))).sum ≤ 256 * dReg := by
    have hle_each : ∀ e ∈ g.edges,
        ((allPairs128.filter fun p ↦ !e.constraint (natToPCP p.1.1) (natToPCP p.2.1)).map
          fun p ↦ (128 * e.src + p.1.1, 128 * e.dst + p.2.1)).countP
          (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤
        (if e.src = u then 128 else 0) + (if e.dst = u then 128 else 0) := by
      intro e he
      have hne := hloop e he
      rw [List.countP_map]
      have hfilt_le : ∀ (l : List (Fin 128 × Fin 128)) (f q : Fin 128 × Fin 128 → Bool),
          (l.filter f).countP q ≤ l.countP q := by
        intro l f q
        induction l with
        | nil => simp
        | cons a as ih =>
          cases hfa : f a
          · simp only [List.filter_cons, hfa, Bool.false_eq_true, ↓reduceIte, List.countP_cons]
            omega
          · simp only [List.filter_cons, hfa, ↓reduceIte, List.countP_cons]
            omega
      refine (hfilt_le allPairs128 _ _).trans ?_
      by_cases hs : e.src = u
      · have hd : e.dst ≠ u := fun h ↦ hne (hs.trans h.symm)
        simp only [hs, hd, ↓reduceIte, add_zero]
        refine le_of_eq ?_
        calc allPairs128.countP
              ((fun d ↦ decide (d.1 = x ∨ d.2 = x)) ∘
                fun p ↦ (128 * u + p.1.1, 128 * e.dst + p.2.1))
            = allPairs128.countP (fun p ↦ decide (p.1.1 = c.1)) := by
              refine List.countP_congr fun p _ ↦ ?_
              simp only [Function.comp_apply, decide_eq_true_eq]
              omega
          _ = 128 := countP_allPairs128_fst c
      · by_cases hd : e.dst = u
        · simp only [hs, hd, ↓reduceIte, zero_add]
          refine le_of_eq ?_
          calc allPairs128.countP
                ((fun d ↦ decide (d.1 = x ∨ d.2 = x)) ∘
                  fun p ↦ (128 * e.src + p.1.1, 128 * u + p.2.1))
              = allPairs128.countP (fun p ↦ decide (p.2.1 = c.1)) := by
                refine List.countP_congr fun p _ ↦ ?_
                simp only [Function.comp_apply, decide_eq_true_eq]
                omega
            _ = 128 := countP_allPairs128_snd c
        · simp only [hs, hd, ↓reduceIte, add_zero]
          refine le_of_eq (List.countP_eq_zero.2 fun p _ ↦ ?_)
          simp only [Function.comp_apply, decide_eq_true_eq]
          omega
    have hsum_le : ∀ (l : List (Edge (PCPAlpha → PCPAlpha → Bool)))
        (f g' : Edge (PCPAlpha → PCPAlpha → Bool) → ℕ),
        (∀ e ∈ l, f e ≤ g' e) → (l.map f).sum ≤ (l.map g').sum := by
      intro l f g' hfg
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (hfg a (List.mem_cons_self ..))
          (ih fun e he ↦ hfg e (List.mem_cons_of_mem a he))
    refine (hsum_le g.edges _ _ hle_each).trans ?_
    have hsplit : ∀ l : List (Edge (PCPAlpha → PCPAlpha → Bool)),
        (l.map fun e ↦ (if e.src = u then 128 else 0) + (if e.dst = u then 128 else 0)).sum =
        128 * l.countP (fun e ↦ decide (e.src = u)) +
          128 * l.countP (fun e ↦ decide (e.dst = u)) := by
      intro l
      induction l with
      | nil => simp
      | cons e es ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, ih]
        by_cases h1 : e.src = u <;> by_cases h2 : e.dst = u <;> simp [h1, h2] <;> ring
    rw [hsplit, hsrc u hu, hdst u hu]
    omega
  rw [hpart1]
  unfold conflictDelta
  omega

/-- Satisfiable 2-CSP graphs yield an independent set of size `g.vertices` in `conflictGraph g`. -/
theorem vertices_le_indepNum_conflictGraph
    {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)}
    (hsat : (g.toGraph id).Satisfiable) :
    g.vertices ≤ (conflictGraph g).indepNum := by
  obtain ⟨σ, hσ⟩ := hsat
  let f : Fin g.vertices → Fin (conflictGraph g).numVertices := fun u ↦
    ⟨128 * u.1 + pcpToNat (σ u.1), by
      have hlt := pcpToNat_lt (σ u.1)
      change 128 * u.1 + pcpToNat (σ u.1) < 128 * g.vertices
      omega⟩
  have hfinj : Function.Injective f := by
    intro u v heq
    have hval := congrArg Fin.val heq
    dsimp [f] at hval
    have h1 := pcpToNat_lt (σ u.1)
    have h2 := pcpToNat_lt (σ v.1)
    exact Fin.ext (by omega)
  let S : Finset (Fin (conflictGraph g).numVertices) := Finset.univ.image f
  have hScard : S.card = g.vertices := by
    rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hSindep : (conflictGraph g).IsIndepSet S := by
    intro x hx y hy hne hadj
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨u, -, rfl⟩ := hx
    obtain ⟨v, -, rfl⟩ := hy
    have huv : u ≠ v := fun h ↦ hne (congrArg f h)
    have hpair : ∀ (u' v' : Fin g.vertices), u' ≠ v' →
        ((f u').1, (f v').1) ∉ (conflictGraph g).edges := by
      intro u' v' hne' hmem
      simp only [conflictGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range,
        List.mem_filter, Prod.mk.injEq] at hmem
      rcases hmem with ⟨w, -, ⟨c1, c2⟩, -, h1, h2⟩ | ⟨e, he, ⟨c1, c2⟩, ⟨-, hbad⟩, h1, h2⟩
      · have hp1 := pcpToNat_lt (σ u'.1)
        have hp2 := pcpToNat_lt (σ v'.1)
        dsimp [f] at h1 h2
        exact hne' (Fin.ext (by omega))
      · have hp1 := pcpToNat_lt (σ u'.1)
        have hp2 := pcpToNat_lt (σ v'.1)
        dsimp [f] at h1 h2
        have hsrc_eq : e.src = u'.1 := by omega
        have hdst_eq : e.dst = v'.1 := by omega
        have hc1_eq : c1.1 = pcpToNat (σ u'.1) := by omega
        have hc2_eq : c2.1 = pcpToNat (σ v'.1) := by omega
        obtain ⟨i, rfl⟩ := List.get_of_mem he
        have hsat_i := hσ i
        simp only [ConstraintGraph.Satisfies, Graph.toGraph, id_eq] at hsat_i
        rw [hsrc_eq, hdst_eq] at hsat_i
        rw [hc1_eq, hc2_eq, natToPCP_pcpToNat, natToPCP_pcpToNat, hsat_i] at hbad
        simp at hbad
    rcases hadj.2 with h | h
    · exact hpair u v huv h
    · exact hpair v u huv.symm h
  rw [← hScard]
  exact BoundedGraph.card_le_indepNum hSindep

/-- Unsatisfiable loopless `dReg`-regular 2-CSP graphs satisfy
`α(conflictGraph g) ≤ (1 - eps / 2) · |V|`. -/
theorem indepNum_conflictGraph_le_of_unsat
    {g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool)} {eps : ℝ}
    (hwf : g.WellFormed) (hloop : g.IsLoopless) (hvpos : 0 < g.vertices)
    (hsrc : ∀ u < g.vertices, g.edges.countP (fun e ↦ decide (e.src = u)) = dReg)
    (hdst : ∀ u < g.vertices, g.edges.countP (fun e ↦ decide (e.dst = u)) = dReg)
    (hlen : g.edges.length = dReg * g.vertices)
    (hunsat : eps ≤ (g.toGraph id).unsatVal) :
    ((conflictGraph g).indepNum : ℝ) ≤ (1 - eps / 2) * (g.vertices : ℝ) := by
  classical
  obtain ⟨S, hSindep, hScard⟩ := (conflictGraph g).exists_isIndepSet_card_eq_indepNum
  rw [← hScard]
  let U : Finset (Fin g.vertices) := Finset.univ.filter fun u ↦
    ∃ c : Fin 128, (⟨128 * u.1 + c.1, by change 128 * u.1 + c.1 < 128 * g.vertices; omega⟩ :
      Fin (conflictGraph g).numVertices) ∈ S
  have huniq : ∀ (u : Fin g.vertices) (c1 c2 : Fin 128),
      (⟨128 * u.1 + c1.1, by change 128 * u.1 + c1.1 < 128 * g.vertices; omega⟩ :
        Fin (conflictGraph g).numVertices) ∈ S →
      (⟨128 * u.1 + c2.1, by change 128 * u.1 + c2.1 < 128 * g.vertices; omega⟩ :
        Fin (conflictGraph g).numVertices) ∈ S → c1 = c2 := by
    intro u c1 c2 h1 h2
    by_contra hne
    have hlt_or : c1.1 < c2.1 ∨ c2.1 < c1.1 := by omega
    have hcloud : ∀ a b : Fin 128, a.1 < b.1 → (a, b) ∈ cloudPairs128 := by
      intro a b hab
      simp only [cloudPairs128, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨a, b, hab, rfl⟩
    have hadj : (conflictGraph g).toSimpleGraph.Adj
        ⟨128 * u.1 + c1.1, by change 128 * u.1 + c1.1 < 128 * g.vertices; omega⟩
        ⟨128 * u.1 + c2.1, by change 128 * u.1 + c2.1 < 128 * g.vertices; omega⟩ := by
      refine ⟨fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)), ?_⟩
      rcases hlt_or with hlt | hlt
      · left
        simp only [conflictGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl ⟨u.1, u.2, (c1, c2), hcloud c1 c2 hlt, rfl⟩
      · right
        simp only [conflictGraph, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
        exact Or.inl ⟨u.1, u.2, (c2, c1), hcloud c2 c1 hlt, rfl⟩
    exact hSindep h1 h2
      (fun h ↦ hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))) hadj
  have hS_eq_U : S.card = U.card := by
    refine Finset.card_bij
      (fun x _ ↦ (⟨x.1 / 128, by have hx := x.2; change x.1 < 128 * g.vertices at hx; omega⟩ :
        Fin g.vertices)) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨x.1 % 128, Nat.mod_lt _ (by omega)⟩, ?_⟩
      convert hx using 1
      exact Fin.ext (by dsimp; omega)
    · intro x hx y hy heq
      have hdiv : x.1 / 128 = y.1 / 128 := congrArg Fin.val heq
      let u : Fin g.vertices := ⟨x.1 / 128, by
        have h := x.2; change x.1 < 128 * g.vertices at h; omega⟩
      have hx' : (⟨128 * u.1 + x.1 % 128, by
          change 128 * u.1 + x.1 % 128 < 128 * g.vertices; omega⟩ :
          Fin (conflictGraph g).numVertices) ∈ S := by
        convert hx using 1; exact Fin.ext (by dsimp [u]; omega)
      have hy' : (⟨128 * u.1 + y.1 % 128, by
          change 128 * u.1 + y.1 % 128 < 128 * g.vertices; omega⟩ :
          Fin (conflictGraph g).numVertices) ∈ S := by
        convert hy using 1; exact Fin.ext (by dsimp [u]; omega)
      have hmod := congrArg Fin.val (huniq u ⟨x.1 % 128, Nat.mod_lt _ (by omega)⟩
        ⟨y.1 % 128, Nat.mod_lt _ (by omega)⟩ hx' hy')
      exact Fin.ext (by dsimp at hmod; omega)
    · intro u hu
      obtain ⟨c, hc⟩ := (Finset.mem_filter.1 hu).2
      refine ⟨⟨128 * u.1 + c.1, by change 128 * u.1 + c.1 < 128 * g.vertices; omega⟩, hc, ?_⟩
      exact Fin.ext (by dsimp; omega)
  let τ : ℕ → PCPAlpha := fun v ↦
    if hv : v < g.vertices then
      if hu : (⟨v, hv⟩ : Fin g.vertices) ∈ U then
        natToPCP ((Finset.mem_filter.1 hu).2.choose).1
      else (false, fun _ ↦ false)
    else (false, fun _ ↦ false)
  have hunsat_le := hunsat.trans ((g.toGraph id).unsatVal_le τ)
  rw [Graph.unsatFrac_toGraph] at hunsat_le
  simp only [id_eq] at hunsat_le
  have hbad_ep : ∀ e ∈ g.edges, !e.constraint (τ e.src) (τ e.dst) = true →
      (∃ u ∈ Finset.univ \ U, e.src = u.1 ∨ e.dst = u.1) := by
    intro e he hbad
    have hbd := hwf e he
    let u1 : Fin g.vertices := ⟨e.src, hbd.1⟩
    let u2 : Fin g.vertices := ⟨e.dst, hbd.2⟩
    by_cases hu1 : u1 ∈ U
    · by_cases hu2 : u2 ∈ U
      · exfalso
        let c1 : Fin 128 := (Finset.mem_filter.1 hu1).2.choose
        let c2 : Fin 128 := (Finset.mem_filter.1 hu2).2.choose
        have hc1 : (⟨128 * u1.1 + c1.1, by change 128 * u1.1 + c1.1 < 128 * g.vertices; omega⟩ :
            Fin (conflictGraph g).numVertices) ∈ S := (Finset.mem_filter.1 hu1).2.choose_spec
        have hc2 : (⟨128 * u2.1 + c2.1, by change 128 * u2.1 + c2.1 < 128 * g.vertices; omega⟩ :
            Fin (conflictGraph g).numVertices) ∈ S := (Finset.mem_filter.1 hu2).2.choose_spec
        have hτ1 : τ e.src = natToPCP c1.1 := by
          simp only [τ, hbd.1, ↓reduceDIte, hu1, c1, u1]
        have hτ2 : τ e.dst = natToPCP c2.1 := by
          simp only [τ, hbd.2, ↓reduceDIte, hu2, c2, u2]
        rw [hτ1, hτ2] at hbad
        have hmem_all : (c1, c2) ∈ allPairs128 := by simp [allPairs128]
        have hne_ep : e.src ≠ e.dst := hloop e he
        have hne : (⟨128 * u1.1 + c1.1, by change 128 * u1.1 + c1.1 < 128 * g.vertices; omega⟩ :
            Fin (conflictGraph g).numVertices) ≠
            ⟨128 * u2.1 + c2.1, by change 128 * u2.1 + c2.1 < 128 * g.vertices; omega⟩ := by
          intro heq
          have hval := congrArg Fin.val heq
          dsimp [u1, u2] at hval
          exact hne_ep (by omega)
        have hadj : (conflictGraph g).toSimpleGraph.Adj
            ⟨128 * u1.1 + c1.1, by change 128 * u1.1 + c1.1 < 128 * g.vertices; omega⟩
            ⟨128 * u2.1 + c2.1, by change 128 * u2.1 + c2.1 < 128 * g.vertices; omega⟩ := by
          refine ⟨hne, Or.inl ?_⟩
          simp only [conflictGraph, List.mem_append, List.mem_flatMap, List.mem_map,
            List.mem_filter]
          exact Or.inr ⟨e, he, (c1, c2), ⟨hmem_all, hbad⟩, rfl⟩
        exact hSindep hc1 hc2 hne hadj
      · exact ⟨u2, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu2⟩, Or.inr rfl⟩
    · exact ⟨u1, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hu1⟩, Or.inl rfl⟩
  have hcnt_le : g.edges.countP (fun e ↦ !e.constraint (τ e.src) (τ e.dst)) ≤
      2 * dReg * (g.vertices - U.card) := by
    have hsum_bound : ∀ l : List (Edge (PCPAlpha → PCPAlpha → Bool)),
        (∀ e ∈ l, !e.constraint (τ e.src) (τ e.dst) = true →
          ∃ u ∈ Finset.univ \ U, e.src = u.1 ∨ e.dst = u.1) →
        l.countP (fun e ↦ !e.constraint (τ e.src) (τ e.dst)) ≤
          ∑ u ∈ Finset.univ \ U,
            (l.countP (fun e ↦ decide (e.src = u.1)) +
              l.countP (fun e ↦ decide (e.dst = u.1))) := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons e es ih =>
        intro hl
        simp only [List.countP_cons]
        have ih' := ih fun d hd hbd ↦ hl d (List.mem_cons_of_mem e hd) hbd
        have hstep :
            ∑ u ∈ Finset.univ \ U,
              ((es.countP (fun d ↦ decide (d.src = u.1)) +
                  if decide (e.src = u.1) = true then 1 else 0) +
               (es.countP (fun d ↦ decide (d.dst = u.1)) +
                  if decide (e.dst = u.1) = true then 1 else 0)) =
            (∑ u ∈ Finset.univ \ U,
              (es.countP (fun d ↦ decide (d.src = u.1)) +
                es.countP (fun d ↦ decide (d.dst = u.1)))) +
            ∑ u ∈ Finset.univ \ U,
              ((if e.src = u.1 then 1 else 0) + (if e.dst = u.1 then 1 else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases h1 : e.src = u.1 <;> by_cases h2 : e.dst = u.1 <;> simp [h1, h2] <;> omega
        rw [hstep]
        cases hce : !e.constraint (τ e.src) (τ e.dst)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [↓reduceIte]
          obtain ⟨u0, hu0, hor⟩ := hl e (List.mem_cons_self ..) hce
          have h1le : 1 ≤ ∑ u ∈ Finset.univ \ U,
              ((if e.src = u.1 then 1 else 0) + (if e.dst = u.1 then 1 else 0)) := by
            refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu0)
            rcases hor with h1 | h2
            · simp [h1]
            · simp [h2]
          omega
    refine (hsum_bound g.edges hbad_ep).trans ?_
    have heach : ∀ u ∈ Finset.univ \ U,
        g.edges.countP (fun e ↦ decide (e.src = u.1)) +
          g.edges.countP (fun e ↦ decide (e.dst = u.1)) = 2 * dReg := by
      intro u _
      rw [hsrc u.1 u.2, hdst u.1 u.2]
      omega
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul,
      Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    ring_nf; exact le_rfl
  have hUle : U.card ≤ g.vertices := by
    simpa [Fintype.card_fin] using Finset.card_le_univ U
  have hden_pos : (0 : ℝ) < (dReg * g.vertices : ℕ) := by
    exact_mod_cast Nat.mul_pos dReg_pos hvpos
  rw [hlen, le_div_iff₀ hden_pos] at hunsat_le
  have hcntR : ((g.edges.countP (fun e ↦ !e.constraint (τ e.src) (τ e.dst)) : ℕ) : ℝ) ≤
      ((2 * dReg * (g.vertices - U.card) : ℕ) : ℝ) := Nat.cast_le.2 hcnt_le
  have hcomb : eps * ((dReg : ℝ) * (g.vertices : ℝ)) ≤
      2 * (dReg : ℝ) * ((g.vertices : ℝ) - (U.card : ℝ)) := by
    have hsub : ((g.vertices - U.card : ℕ) : ℝ) = (g.vertices : ℝ) - (U.card : ℝ) :=
      Nat.cast_sub hUle
    push_cast at hunsat_le hcntR
    rw [hsub] at hcntR
    linarith
  have hdposR : (0 : ℝ) < (dReg : ℝ) := by exact_mod_cast dReg_pos
  have hfinal : eps * (g.vertices : ℝ) ≤ 2 * ((g.vertices : ℝ) - (U.card : ℝ)) := by
    nlinarith
  rw [hS_eq_U]
  linarith

theorem computableInPolyTime_conflictGraph :
    ComputableInPolyTime conflictGraph (Graph.encoding encConstraintTable) encBoundedGraph := by
  have hg : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦ g)
      (Graph.encoding encConstraintTable) (Graph.encoding encConstraintTable) := .id'
  have hV := Graph.isPolyTime_vertices hg
  have hE := Graph.isPolyTime_edges hg
  have hnumV : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦ 128 * g.vertices)
      (Graph.encoding encConstraintTable) encUnary :=
    ComputableInPolyTime.unary_mul' (.const 128) hV
  let encP128 := encFinite (Fin 128 × Fin 128)
  have hp1_val : ComputableInPolyTime (fun p : Fin 128 × Fin 128 ↦ p.1.1) encP128 encUnary :=
    ComputableInPolyTime.of_finite _
  have hp2_val : ComputableInPolyTime (fun p : Fin 128 × Fin 128 ↦ p.2.1) encP128 encUnary :=
    ComputableInPolyTime.of_finite _
  have hcloud_one : ComputableInPolyTime
      (fun u : ℕ ↦ cloudPairs128.map fun p ↦ (128 * u + p.1.1, 128 * u + p.2.1))
      encUnary (encList (encPair encUnary encUnary)) := by
    refine ComputableInPolyTime.mapWithInput
      (.const (encOut := encList encP128) cloudPairs128) ?_
    have hu := ComputableInPolyTime.fst encUnary encP128
    have hp := ComputableInPolyTime.snd encUnary encP128
    have h128u := ComputableInPolyTime.unary_mul' (.const 128) hu
    exact (ComputableInPolyTime.unary_add' h128u (hp.trans hp1_val)).prod
      (ComputableInPolyTime.unary_add' h128u (hp.trans hp2_val))
  have hcloud : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦
        (List.range g.vertices).flatMap fun u ↦
          cloudPairs128.map fun p ↦ (128 * u + p.1.1, 128 * u + p.2.1))
      (Graph.encoding encConstraintTable) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.flatMapWithInput (hV.trans ComputableInPolyTime.range)
      ((ComputableInPolyTime.snd (Graph.encoding encConstraintTable) encUnary).trans hcloud_one)
  let encEdge := Edge.encoding (encConstraintTable (α := PCPAlpha))
  have heval_pcp : ComputableInPolyTime
      (fun p : (PCPAlpha → PCPAlpha → Bool) × (Fin 128 × Fin 128) ↦
        !p.1 (natToPCP p.2.1.1) (natToPCP p.2.2.1))
      (encPair encConstraintTable encP128) encBool := by
    have hcon := ComputableInPolyTime.fst (encConstraintTable (α := PCPAlpha)) encP128
    have hp := ComputableInPolyTime.snd (encConstraintTable (α := PCPAlpha)) encP128
    have ha : ComputableInPolyTime (fun q : (PCPAlpha → PCPAlpha → Bool) × (Fin 128 × Fin 128) ↦
        natToPCP q.2.1.1) (encPair encConstraintTable encP128) encPCPAlpha :=
      hp.trans (ComputableInPolyTime.of_finite fun p : Fin 128 × Fin 128 ↦ natToPCP p.1.1)
    have hb : ComputableInPolyTime (fun q : (PCPAlpha → PCPAlpha → Bool) × (Fin 128 × Fin 128) ↦
        natToPCP q.2.2.1) (encPair encConstraintTable encP128) encPCPAlpha :=
      hp.trans (ComputableInPolyTime.of_finite fun p : Fin 128 × Fin 128 ↦ natToPCP p.2.1)
    have hcall := (hcon.prod (ha.prod hb)).trans (Graph.isPolyTime_constraintTableEval encPCPAlpha)
    exact hcall.trans (ComputableInPolyTime.of_finite Bool.not)
  have hcon_one : ComputableInPolyTime
      (fun e : Edge (PCPAlpha → PCPAlpha → Bool) ↦
        (allPairs128.filter fun p ↦ !e.constraint (natToPCP p.1.1) (natToPCP p.2.1)).map fun p ↦
          (128 * e.src + p.1.1, 128 * e.dst + p.2.1))
      encEdge (encList (encPair encUnary encUnary)) := by
    have hfilt : ComputableInPolyTime
        (fun e : Edge (PCPAlpha → PCPAlpha → Bool) ↦
          allPairs128.filter fun p ↦ !e.constraint (natToPCP p.1.1) (natToPCP p.2.1))
        encEdge (encList encP128) := by
      refine ComputableInPolyTime.filterWithInput
        (.const (encOut := encList encP128) allPairs128) ?_
      have he1 := ComputableInPolyTime.fst encEdge encP128
      have hp := ComputableInPolyTime.snd encEdge encP128
      exact ((Edge.isPolyTime_constraint he1).prod hp).trans heval_pcp
    refine ComputableInPolyTime.mapWithInput hfilt ?_
    have he1 := ComputableInPolyTime.fst encEdge encP128
    have hp := ComputableInPolyTime.snd encEdge encP128
    have hs := ComputableInPolyTime.unary_mul' (.const 128) (Edge.isPolyTime_src he1)
    have hd := ComputableInPolyTime.unary_mul' (.const 128) (Edge.isPolyTime_dst he1)
    exact (ComputableInPolyTime.unary_add' hs (hp.trans hp1_val)).prod
      (ComputableInPolyTime.unary_add' hd (hp.trans hp2_val))
  have hcon_edges : ComputableInPolyTime
      (fun g : Cslib.PCP.Encoded.Graph (PCPAlpha → PCPAlpha → Bool) ↦
        g.edges.flatMap fun e ↦
          (allPairs128.filter fun p ↦ !e.constraint (natToPCP p.1.1) (natToPCP p.2.1)).map fun p ↦
            (128 * e.src + p.1.1, 128 * e.dst + p.2.1))
      (Graph.encoding encConstraintTable) (encList (encPair encUnary encUnary)) :=
    ComputableInPolyTime.flatMapWithInput hE
      ((ComputableInPolyTime.snd (Graph.encoding encConstraintTable) encEdge).trans hcon_one)
  have hall_edges := ComputableInPolyTime.listAppend' hcloud hcon_edges
  exact encBoundedGraph_mk_polyTime hnumV hall_edges

/-! ### Lemma 4.3 (`lem:bounded_degree_mis_hardness`): APX-completeness of max-degree-3 MIS -/

/-- An instance `(graph, target)` of the gap Maximum Independent Set problem on max-degree-3
graphs. -/
@[ext]
structure DegThreeMISInstance where
  /-- The underlying explicit finite graph (with unary vertex count). -/
  graph : BoundedGraph
  /-- Target independent set size `k`. -/
  target : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Framed encoding of `DegThreeMISInstance`. -/
enc_structure encDegThreeMISInstance : DegThreeMISInstance where
  graph : encBoundedGraph,
  target : encUnary

/-- Validity predicate: well-formed graph of maximum degree at most `3`. -/
@[expose] def DegThreeMISInstance.IsValid (inst : DegThreeMISInstance) : Prop :=
  inst.graph.IsWellFormed ∧ inst.graph.MaxDegLe 3

/-- Gap promise problem for Maximum Independent Set on max-degree-3 graphs with soundness `s`. -/
def GapDegThreeMIS (s : ℝ) : PromiseProblem DegThreeMISInstance where
  yes := { inst | inst.IsValid ∧ (inst.target : ℝ) ≤ (inst.graph.indepNum : ℝ) }
  no := { inst | inst.IsValid ∧ (inst.graph.indepNum : ℝ) ≤ s * (inst.target : ℝ) ∧
    s * (inst.target : ℝ) < (inst.target : ℝ) }
  disjoint := Set.disjoint_left.2 fun _ hyes hno ↦
    lt_irrefl _ ((hyes.2.trans hno.2.1).trans_lt hno.2.2)

theorem mem_yes_GapDegThreeMIS {s : ℝ} {inst : DegThreeMISInstance} :
    inst ∈ (GapDegThreeMIS s).yes ↔ inst.IsValid ∧ inst.target ≤ inst.graph.indepNum := by
  simp only [GapDegThreeMIS, Set.mem_ofPred_eq, Nat.cast_le]

theorem mem_no_GapDegThreeMIS {s : ℝ} {inst : DegThreeMISInstance} :
    inst ∈ (GapDegThreeMIS s).no ↔
      inst.IsValid ∧ (inst.graph.indepNum : ℝ) ≤ s * (inst.target : ℝ) ∧
        s * (inst.target : ℝ) < (inst.target : ℝ) := by
  rfl

/-- Universal positive inapproximability gap `ε₀ > 0` for max-degree-3 MIS. -/
noncomputable def epsDegThreeMIS : ℝ :=
  epsReg / (2 * (128 * (conflictDelta : ℝ) - 127))

theorem epsDegThreeMIS_pos : 0 < epsDegThreeMIS := by
  unfold epsDegThreeMIS
  have h1 : (2 : ℝ) ≤ (conflictDelta : ℝ) := by exact_mod_cast two_le_conflictDelta
  have h2 : (0 : ℝ) < epsReg := epsReg_pos
  have h3 : (0 : ℝ) < 2 * (128 * (conflictDelta : ℝ) - 127) := by linarith
  exact div_pos h2 h3

theorem epsDegThreeMIS_lt_one : epsDegThreeMIS < 1 := by
  unfold epsDegThreeMIS
  have h1 : (2 : ℝ) ≤ (conflictDelta : ℝ) := by exact_mod_cast two_le_conflictDelta
  have h2 : epsReg ≤ 1 := epsReg_le_one
  have hden : (0 : ℝ) < 2 * (128 * (conflictDelta : ℝ) - 127) := by linarith
  rw [div_lt_one hden]
  linarith

theorem epsDegThreeMIS_le_quarter : epsDegThreeMIS ≤ 1 / 4 := by
  unfold epsDegThreeMIS
  have h1 : (2 : ℝ) ≤ (conflictDelta : ℝ) := by exact_mod_cast two_le_conflictDelta
  have h2 : epsReg ≤ 1 := epsReg_le_one
  have hden : (0 : ℝ) < 2 * (128 * (conflictDelta : ℝ) - 127) := by linarith
  rw [div_le_iff₀ hden]
  linarith

/-- Polynomial-time gap-preserving reduction from `SAT` to `GapDegThreeMIS (1 - epsDegThreeMIS)`. -/
noncomputable def satToDegThreeMIS (φ : CNF ℕ) : DegThreeMISInstance :=
  let g := satToRegularTwoCSP φ
  ⟨subdivideToDegThree conflictDelta (conflictGraph g),
    (128 * conflictDelta - 127) * g.vertices⟩

theorem computableInPolyTime_satToDegThreeMIS :
    ComputableInPolyTime satToDegThreeMIS encCNF encDegThreeMISInstance := by
  unfold satToDegThreeMIS
  have hg := computableInPolyTime_satToRegularTwoCSP
  have hsub := (hg.trans computableInPolyTime_conflictGraph).trans
    (computableInPolyTime_subdivideToDegThree conflictDelta)
  have htar := ComputableInPolyTime.unary_mul' (.const (128 * conflictDelta - 127))
    (Graph.isPolyTime_vertices hg)
  exact encDegThreeMISInstance_mk_polyTime hsub htar

theorem isValid_satToDegThreeMIS (φ : CNF ℕ) : (satToDegThreeMIS φ).IsValid := by
  have hwf := isWellFormed_conflictGraph (wellFormed_satToRegularTwoCSP φ)
    (isLoopless_satToRegularTwoCSP φ)
  have hinc : ∀ x < (conflictGraph (satToRegularTwoCSP φ)).numVertices,
      (conflictGraph (satToRegularTwoCSP φ)).edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤
        conflictDelta := fun _ hx ↦
    incidence_conflictGraph_le (isLoopless_satToRegularTwoCSP φ)
      (fun _ hu ↦ countP_src_satToRegularTwoCSP φ hu)
      (fun _ hu ↦ countP_dst_satToRegularTwoCSP φ hu) hx
  exact ⟨isWellFormed_subdivideToDegThree two_le_conflictDelta hwf hinc,
    maxDegLe_three_subdivideToDegThree two_le_conflictDelta hwf hinc⟩

theorem isSimpleEdgeList_satToDegThreeMIS (φ : CNF ℕ) :
    (satToDegThreeMIS φ).graph.IsSimpleEdgeList := by
  have hwf := isWellFormed_conflictGraph (wellFormed_satToRegularTwoCSP φ)
    (isLoopless_satToRegularTwoCSP φ)
  have hinc : ∀ x < (conflictGraph (satToRegularTwoCSP φ)).numVertices,
      (conflictGraph (satToRegularTwoCSP φ)).edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤
        conflictDelta := fun _ hx ↦
    incidence_conflictGraph_le (isLoopless_satToRegularTwoCSP φ)
      (fun _ hu ↦ countP_src_satToRegularTwoCSP φ hu)
      (fun _ hu ↦ countP_dst_satToRegularTwoCSP φ hu) hx
  exact isSimpleEdgeList_subdivideToDegThree two_le_conflictDelta hwf hinc

theorem target_pos_satToDegThreeMIS (φ : CNF ℕ) : 0 < (satToDegThreeMIS φ).target := by
  unfold satToDegThreeMIS
  dsimp only
  have h1 : 2 ≤ conflictDelta := two_le_conflictDelta
  have h2 : 0 < (satToRegularTwoCSP φ).vertices := vertices_pos_satToRegularTwoCSP φ
  exact Nat.mul_pos (by omega) h2

theorem two_le_target_satToDegThreeMIS (φ : CNF ℕ) : 2 ≤ (satToDegThreeMIS φ).target := by
  unfold satToDegThreeMIS
  dsimp only
  have h1 : 2 ≤ conflictDelta := two_le_conflictDelta
  have h2 : 1 ≤ (satToRegularTwoCSP φ).vertices := vertices_pos_satToRegularTwoCSP φ
  have h3 : 2 ≤ 128 * conflictDelta - 127 := by omega
  nlinarith

theorem mem_yes_satToDegThreeMIS {φ : CNF ℕ} (hφ : φ.Satisfiable) :
    satToDegThreeMIS φ ∈ (GapDegThreeMIS (1 - epsDegThreeMIS)).yes := by
  rw [mem_yes_GapDegThreeMIS]
  refine ⟨isValid_satToDegThreeMIS φ, ?_⟩
  let g := satToRegularTwoCSP φ
  have hwf := isWellFormed_conflictGraph (wellFormed_satToRegularTwoCSP φ)
    (isLoopless_satToRegularTwoCSP φ)
  have hinc : ∀ x < (conflictGraph g).numVertices,
      (conflictGraph g).edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤ conflictDelta :=
    fun _ hx ↦ incidence_conflictGraph_le (isLoopless_satToRegularTwoCSP φ)
      (fun _ hu ↦ countP_src_satToRegularTwoCSP φ hu)
      (fun _ hu ↦ countP_dst_satToRegularTwoCSP φ hu) hx
  have hind := indepNum_subdivideToDegThree_eq two_le_conflictDelta hwf hinc
  have hsat_g : (g.toGraph id).Satisfiable := (satisfiable_satToRegularTwoCSP_iff φ).2 hφ
  have hge := vertices_le_indepNum_conflictGraph hsat_g
  change (128 * conflictDelta - 127) * g.vertices ≤
    (subdivideToDegThree conflictDelta (conflictGraph g)).indepNum
  rw [hind]
  have hnum : (conflictGraph g).numVertices = 128 * g.vertices := rfl
  rw [hnum]
  have hcd : 2 ≤ conflictDelta := two_le_conflictDelta
  have hmul : (128 * conflictDelta - 127) * g.vertices =
      g.vertices + (conflictDelta - 1) * (128 * g.vertices) := by
    have : 128 * conflictDelta - 127 = 1 + (conflictDelta - 1) * 128 := by omega
    rw [this]; ring
  rw [hmul]
  exact Nat.add_le_add_right hge _

theorem mem_no_satToDegThreeMIS {φ : CNF ℕ} (hφ : ¬ φ.Satisfiable) :
    satToDegThreeMIS φ ∈ (GapDegThreeMIS (1 - epsDegThreeMIS)).no := by
  rw [mem_no_GapDegThreeMIS]
  refine ⟨isValid_satToDegThreeMIS φ, ?_, ?_⟩
  · let g := satToRegularTwoCSP φ
    have hwf := isWellFormed_conflictGraph (wellFormed_satToRegularTwoCSP φ)
      (isLoopless_satToRegularTwoCSP φ)
    have hinc : ∀ x < (conflictGraph g).numVertices,
        (conflictGraph g).edges.countP (fun d ↦ decide (d.1 = x ∨ d.2 = x)) ≤ conflictDelta :=
      fun _ hx ↦ incidence_conflictGraph_le (isLoopless_satToRegularTwoCSP φ)
        (fun _ hu ↦ countP_src_satToRegularTwoCSP φ hu)
        (fun _ hu ↦ countP_dst_satToRegularTwoCSP φ hu) hx
    have hind := indepNum_subdivideToDegThree_eq two_le_conflictDelta hwf hinc
    have hle := indepNum_conflictGraph_le_of_unsat (wellFormed_satToRegularTwoCSP φ)
      (isLoopless_satToRegularTwoCSP φ) (vertices_pos_satToRegularTwoCSP φ)
      (fun _ hu ↦ countP_src_satToRegularTwoCSP φ hu)
      (fun _ hu ↦ countP_dst_satToRegularTwoCSP φ hu)
      (length_edges_satToRegularTwoCSP φ)
      (epsReg_le_unsatVal_satToRegularTwoCSP φ hφ)
    change ((subdivideToDegThree conflictDelta (conflictGraph g)).indepNum : ℝ) ≤
      (1 - epsDegThreeMIS) * (((128 * conflictDelta - 127) * g.vertices : ℕ) : ℝ)
    rw [hind]
    have hnum : (conflictGraph g).numVertices = 128 * g.vertices := rfl
    rw [hnum]
    have hcd : 2 ≤ conflictDelta := two_le_conflictDelta
    have hsub1 : ((conflictDelta - 1 : ℕ) : ℝ) = (conflictDelta : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ conflictDelta)]; push_cast; rfl
    have hsub2 : ((128 * conflictDelta - 127 : ℕ) : ℝ) = 128 * (conflictDelta : ℝ) - 127 := by
      rw [Nat.cast_sub (by omega : 127 ≤ 128 * conflictDelta)]; push_cast; ring
    have hden_ne : (128 * (conflictDelta : ℝ) - 127) ≠ 0 := by
      have : (2 : ℝ) ≤ (conflictDelta : ℝ) := by exact_mod_cast hcd
      linarith
    push_cast
    rw [hsub1, hsub2]
    unfold epsDegThreeMIS
    have halg : (1 - epsReg / (2 * (128 * (conflictDelta : ℝ) - 127))) *
        ((128 * (conflictDelta : ℝ) - 127) * (g.vertices : ℝ)) =
        (1 - epsReg / 2) * (g.vertices : ℝ) +
          ((conflictDelta : ℝ) - 1) * (128 * (g.vertices : ℝ)) := by
      field_simp [hden_ne]
      ring
    linarith
  · have htpos : (0 : ℝ) < ((satToDegThreeMIS φ).target : ℝ) :=
      Nat.cast_pos.2 (target_pos_satToDegThreeMIS φ)
    have heps : 0 < epsDegThreeMIS := epsDegThreeMIS_pos
    nlinarith

/-- **Lemma 4.3 (`lem:bounded_degree_mis_hardness`, APX-membership)**: Maximum Independent Set on
max-degree-3 graphs belongs to APX, admitting a polynomial-time `1/4`-approximation (`greedyMIS`).
-/
theorem degThreeMIS_in_APX :
    ComputableInPolyTime BoundedGraph.greedyMIS encBoundedGraph (encList encUnary) ∧
    (∀ G : BoundedGraph, G.IsIndepSet (G.vertexFinset G.greedyMIS)) ∧
    (∀ G : BoundedGraph, G.MaxDegLe 3 →
      (1 / 4 : ℝ) * (G.indepNum : ℝ) ≤ ((G.vertexFinset G.greedyMIS).card : ℝ)) := by
  refine ⟨BoundedGraph.computableInPolyTime_greedyMIS, BoundedGraph.greedyMIS_isIndepSet,
    fun G hdeg ↦ ?_⟩
  have h := BoundedGraph.indepNum_le_four_mul_greedyMIS hdeg
  have hR : (G.indepNum : ℝ) ≤ 4 * ((G.vertexFinset G.greedyMIS).card : ℝ) := by
    exact_mod_cast h
  linarith

/-- **Lemma 4.3 (`lem:bounded_degree_mis_hardness`, gap NP-hardness)**: Distinguishing
`α(G) ≥ k` from `α(G) ≤ (1 - epsDegThreeMIS) · k` on max-degree-3 graphs is NP-hard. -/
theorem GapDegThreeMIS_npHard :
    PromiseProblem.NPHard encDegThreeMISInstance (GapDegThreeMIS (1 - epsDegThreeMIS)) := by
  refine PromiseProblem.npHard_of_polyTimeReducible_SAT ?_
  refine ⟨satToDegThreeMIS, computableInPolyTime_satToDegThreeMIS, ?_, ?_⟩
  · intro φ hφ
    exact mem_yes_satToDegThreeMIS ((mem_SAT).1 hφ)
  · intro φ hφ
    exact mem_no_satToDegThreeMIS hφ

/-- **Lemma 4.3 (`lem:bounded_degree_mis_hardness`, no PTAS)**: For any `ε < epsDegThreeMIS`, a
polynomial-time `(1 - ε)`-approximation algorithm for max-degree-3 MIS implies `P = NP`. -/
theorem P_eq_NP_of_degThreeMIS_approx {ε : ℝ} (hε : ε < epsDegThreeMIS)
    {alg : BoundedGraph → List ℕ}
    (halg_poly : ComputableInPolyTime alg encBoundedGraph (encList encUnary))
    (halg_indep : ∀ G : BoundedGraph, G.IsWellFormed → G.MaxDegLe 3 →
      G.IsIndepSet (G.vertexFinset (alg G)))
    (halg_approx : ∀ G : BoundedGraph, G.IsWellFormed → G.MaxDegLe 3 →
      (1 - ε) * (G.indepNum : ℝ) ≤ ((G.vertexFinset (alg G)).card : ℝ))
    {α : Type} (enc : α ↪ List Bool) :
    P enc = NP enc := by
  obtain ⟨q, hq_pos, hq_lt⟩ : ∃ q : ℕ, 0 < q ∧ (1 : ℝ) / q < epsDegThreeMIS - ε := by
    obtain ⟨q, hq⟩ := exists_nat_one_div_lt (sub_pos.2 hε)
    exact ⟨q + 1, Nat.succ_pos q, by simpa using hq⟩
  let p : ℕ := ⌈(1 - epsDegThreeMIS) * (q : ℝ)⌉₊
  have hp_ge : (1 - epsDegThreeMIS) * (q : ℝ) ≤ (p : ℝ) := Nat.le_ceil _
  have hp_lt : (p : ℝ) < (1 - ε) * (q : ℝ) := by
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
    have h0 : 0 ≤ (1 - epsDegThreeMIS) * (q : ℝ) :=
      mul_nonneg (by linarith [epsDegThreeMIS_lt_one]) hqR.le
    have hceil : (p : ℝ) < (1 - epsDegThreeMIS) * (q : ℝ) + 1 := Nat.ceil_lt_add_one h0
    have h1 : (1 : ℝ) < (epsDegThreeMIS - ε) * (q : ℝ) := by
      rwa [div_lt_iff₀ hqR] at hq_lt
    linarith
  let countCard (G : BoundedGraph) (xs : List ℕ) : ℕ :=
    (List.range G.numVertices).countP fun v ↦ xs.any fun u ↦ u == v
  have hcountCard_eq : ∀ G xs, countCard G xs = (G.vertexFinset xs).card := by
    intro G xs
    have hfr : countCard G xs =
        (Finset.univ.filter fun v : Fin G.numVertices ↦ v.1 ∈ xs).card := by
      unfold countCard
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((List.nodup_range (n := G.numVertices)).filter _)]
      refine Finset.card_bij (fun n hn ↦ ⟨n, by
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hn; exact hn.1⟩)
        ?_ ?_ ?_
      · intro n hn
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true,
          beq_iff_eq] at hn
        obtain ⟨_, u, hu, rfl⟩ := hn
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hu⟩
      · intro _ _ _ _ h; exact congrArg Fin.val h
      · intro v hv
        refine ⟨v.1, ?_, rfl⟩
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true,
          beq_iff_eq]
        exact ⟨v.2, v.1, (Finset.mem_filter.1 hv).2, rfl⟩
    rw [hfr]
    congr 1
    ext v
    simp [BoundedGraph.mem_vertexFinset_iff]
  refine GapDegThreeMIS_npHard.P_eq_NP_of_mem_PromiseP ?_ enc
  rw [mem_PromiseP_iff]
  refine ⟨fun inst ↦ decide (inst.target = 0) ||
      decide (p * inst.target < q * countCard inst.graph (alg inst.graph)), ?_, ?_, ?_⟩
  · have hG : ComputableInPolyTime (fun inst : DegThreeMISInstance ↦ inst.graph)
        encDegThreeMISInstance encBoundedGraph :=
      encDegThreeMISInstance_graph_polyTime
        (ComputableInPolyTime.id' (encIn := encDegThreeMISInstance))
    have hT : ComputableInPolyTime (fun inst : DegThreeMISInstance ↦ inst.target)
        encDegThreeMISInstance encUnary :=
      encDegThreeMISInstance_target_polyTime
        (ComputableInPolyTime.id' (encIn := encDegThreeMISInstance))
    have hA : ComputableInPolyTime (fun inst : DegThreeMISInstance ↦ alg inst.graph)
        encDegThreeMISInstance (encList encUnary) := hG.trans halg_poly
    have hN : ComputableInPolyTime (fun inst : DegThreeMISInstance ↦ inst.graph.numVertices)
        encDegThreeMISInstance encUnary :=
      hG.trans (encBoundedGraph_numVertices_polyTime
        (ComputableInPolyTime.id' (encIn := encBoundedGraph)))
    have hcnt : ComputableInPolyTime
        (fun inst : DegThreeMISInstance ↦ countCard inst.graph (alg inst.graph))
        encDegThreeMISInstance encUnary := by
      unfold countCard
      refine ComputableInPolyTime.countPWithInput (hN.trans ComputableInPolyTime.range) ?_
      have hi1 := ComputableInPolyTime.fst encDegThreeMISInstance encUnary
      have hv1 := ComputableInPolyTime.snd encDegThreeMISInstance encUnary
      refine ComputableInPolyTime.anyWithInput (hi1.trans hA) ?_
      have hl := ComputableInPolyTime.fst (encPair encDegThreeMISInstance encUnary) encUnary
      have hu := ComputableInPolyTime.snd (encPair encDegThreeMISInstance encUnary) encUnary
      exact ComputableInPolyTime.unary_beq hu (hl.trans hv1)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.unary_beq hT (.const 0))
      (ComputableInPolyTime.unary_lt'
        (ComputableInPolyTime.unary_mul' (.const p) hT)
        (ComputableInPolyTime.unary_mul' (.const q) hcnt))
  · intro inst hyes
    rw [mem_yes_GapDegThreeMIS] at hyes
    obtain ⟨⟨hwf, hdeg⟩, hge⟩ := hyes
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases Nat.eq_zero_or_pos inst.target with h0 | hposN
    · exact Or.inl h0
    · right
      have htR : (0 : ℝ) < (inst.target : ℝ) := Nat.cast_pos.2 hposN
      have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
      have h1 : (1 - ε) * (inst.target : ℝ) ≤ (countCard inst.graph (alg inst.graph) : ℝ) := by
        rw [hcountCard_eq]
        have hgeR : (inst.target : ℝ) ≤ (inst.graph.indepNum : ℝ) := Nat.cast_le.2 hge
        have h1me : 0 ≤ 1 - ε := by linarith [epsDegThreeMIS_lt_one]
        exact (mul_le_mul_of_nonneg_left hgeR h1me).trans (halg_approx inst.graph hwf hdeg)
      have hstrict : (p : ℝ) * (inst.target : ℝ) <
          (q : ℝ) * (countCard inst.graph (alg inst.graph) : ℝ) := by
        calc (p : ℝ) * (inst.target : ℝ)
            < ((1 - ε) * (q : ℝ)) * (inst.target : ℝ) := mul_lt_mul_of_pos_right hp_lt htR
          _ = (q : ℝ) * ((1 - ε) * (inst.target : ℝ)) := by ring
          _ ≤ (q : ℝ) * (countCard inst.graph (alg inst.graph) : ℝ) :=
              mul_le_mul_of_nonneg_left h1 hqR.le
      exact_mod_cast hstrict
  · intro inst hno
    rw [mem_no_GapDegThreeMIS] at hno
    obtain ⟨⟨hwf, hdeg⟩, hle, hlt⟩ := hno
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
    have htne : inst.target ≠ 0 := by intro h0; simp [h0] at hlt
    refine ⟨htne, ?_⟩
    have hqR : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
    have htR : (0 : ℝ) ≤ (inst.target : ℝ) := Nat.cast_nonneg _
    have hcard_le : (countCard inst.graph (alg inst.graph) : ℝ) ≤
        (1 - epsDegThreeMIS) * (inst.target : ℝ) := by
      rw [hcountCard_eq]
      have h1 := BoundedGraph.card_le_indepNum (halg_indep inst.graph hwf hdeg)
      exact (Nat.cast_le.2 h1).trans hle
    have hmul : (q : ℝ) * (countCard inst.graph (alg inst.graph) : ℝ) ≤
        (p : ℝ) * (inst.target : ℝ) := by
      calc (q : ℝ) * (countCard inst.graph (alg inst.graph) : ℝ)
          ≤ (q : ℝ) * ((1 - epsDegThreeMIS) * (inst.target : ℝ)) :=
            mul_le_mul_of_nonneg_left hcard_le hqR.le
        _ = ((1 - epsDegThreeMIS) * (q : ℝ)) * (inst.target : ℝ) := by ring
        _ ≤ (p : ℝ) * (inst.target : ℝ) := mul_le_mul_of_nonneg_right hp_ge htR
    exact_mod_cast hmul

/-- Joint non-vacuity witness for max-degree-3 MIS: there exist 4-vertex max-degree-3 instances
witnessing both YES (`α(G) ≥ target`) and NO (`α(G) ≤ (1 - epsDegThreeMIS) · target`) cases. -/
theorem degThreeMIS_hardness_nonvacuous :
    ∃ instYes instNo : DegThreeMISInstance,
      instYes.IsValid ∧ instYes.graph.numVertices = 4 ∧
        instYes ∈ (GapDegThreeMIS (1 - epsDegThreeMIS)).yes ∧
      instNo.IsValid ∧ instNo.graph.numVertices = 4 ∧
        instNo ∈ (GapDegThreeMIS (1 - epsDegThreeMIS)).no := by
  let gY : BoundedGraph := ⟨4, [(0, 1), (1, 2), (2, 3), (3, 0)]⟩
  let gN : BoundedGraph := ⟨4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]⟩
  have hdeg4 : ∀ g : BoundedGraph, g.numVertices = 4 → g.MaxDegLe 3 := by
    intro g hg v
    calc g.toSimpleGraph.degree v
        = (g.toSimpleGraph.neighborFinset v).card :=
          (SimpleGraph.card_neighborFinset_eq_degree (G := g.toSimpleGraph) (v := v)).symm
      _ ≤ (Finset.univ.erase v).card :=
          Finset.card_le_card fun w hw ↦
            Finset.mem_erase.2 ⟨((SimpleGraph.mem_neighborFinset ..).1 hw).ne', Finset.mem_univ w⟩
      _ = 3 := by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          Fintype.card_fin, hg]
  have hY_wf : gY.IsWellFormed := by
    intro e he; simp only [gY, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> decide
  have hY_deg : gY.MaxDegLe 3 := hdeg4 gY rfl
  have hN_wf : gN.IsWellFormed := by
    intro e he; simp only [gN, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hN_deg : gN.MaxDegLe 3 := hdeg4 gN rfl
  refine ⟨⟨gY, 2⟩, ⟨gN, 2⟩, ⟨hY_wf, hY_deg⟩, rfl, mem_yes_GapDegThreeMIS.2 ⟨⟨hY_wf, hY_deg⟩, ?_⟩,
    ⟨hN_wf, hN_deg⟩, rfl, mem_no_GapDegThreeMIS.2 ⟨⟨hN_wf, hN_deg⟩, ?_, ?_⟩⟩
  · let S : Finset (Fin gY.numVertices) := {⟨0, by decide⟩, ⟨2, by decide⟩}
    have hS : gY.IsIndepSet S := by
      intro u hu v hv hne hadj
      simp only [Finset.mem_coe, S, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact hne rfl
      · exact absurd hadj (by decide)
      · exact absurd hadj (by decide)
      · exact hne rfl
    have hcard : S.card = 2 := by decide
    rw [← hcard]
    exact BoundedGraph.card_le_indepNum hS
  · have hαN : gN.indepNum ≤ 1 := by
      obtain ⟨S, hSind, hScard⟩ := gN.exists_isIndepSet_card_eq_indepNum
      rw [← hScard]
      refine Finset.card_le_one.2 fun u hu v hv ↦ ?_
      by_contra hne
      have hadj : gN.toSimpleGraph.Adj u v := by
        fin_cases u <;> fin_cases v <;> first | exact absurd rfl hne | decide
      exact hSind hu hv hne hadj
    have h1 : (gN.indepNum : ℝ) ≤ 1 := by exact_mod_cast hαN
    have h2 : epsDegThreeMIS ≤ 1 / 2 := by
      unfold epsDegThreeMIS
      have hcd : (2 : ℝ) ≤ (conflictDelta : ℝ) := by exact_mod_cast two_le_conflictDelta
      have hle1 : epsReg ≤ 1 := epsReg_le_one
      have hden : (0 : ℝ) < 2 * (128 * (conflictDelta : ℝ) - 127) := by linarith
      rw [div_le_iff₀ hden]
      linarith
    change (gN.indepNum : ℝ) ≤ (1 - epsDegThreeMIS) * (2 : ℝ)
    linarith
  · have := epsDegThreeMIS_pos
    change (1 - epsDegThreeMIS) * (2 : ℝ) < (2 : ℝ)
    linarith

end Papers.arxiv_2405_18754
