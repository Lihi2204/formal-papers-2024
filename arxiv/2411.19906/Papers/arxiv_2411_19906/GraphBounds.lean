module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Lotfi, Ian McQuillan, Steven Rayan, "A
   Graph-Based Classical and Quantum Approach to Deterministic L-System Inference",
   arXiv:2411.19906, https://arxiv.org/abs/2411.19906. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19906.CharacteristicGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Characteristic Graph Vertex and Edge Complexity Bounds

This module formalizes the graph size analysis in Section 5 (`main.tex:602–620`) of Lotfi,
McQuillan, and Rayan, *"A Graph-Based Classical and Quantum Approach to Deterministic L-System
Inference"* (`arXiv:2411.19906`):

* Sharp vertex count bound `|V(G_θ)| ≤ k · (l + 1)(l + 2) / 2 ≤ k · (l + 1)²` and the exact
  threshold `l ≥ 4` under which `|V(G_θ)| ≤ k · l²` holds (`main.tex:605–611`).
* Explicit counterexample `|V(G_θ)| > k · l²` for `l = 1` (`main.tex:607–610`).
* Explicit edge count bound `|E(G_θ)| ≤ 2 · v · h² · (l + 1)⁴` confirming
  `|E(G_θ)| = O(v h² l⁴)` (`main.tex:619`).

## Main definitions

* `Papers.arxiv_2411_19906.maxSuccLen`: `l = max_{0 ≤ i < m} |w_{i+1}|`.
* `Papers.arxiv_2411_19906.charFreq`, `Papers.arxiv_2411_19906.maxCharFreq`: character
  frequencies and maximum frequency `h` in `w_0, …, w_{m-1}`.
* `Papers.arxiv_2411_19906.activeAlphabetSize`: active alphabet size `v`.

## Main results

* `Papers.arxiv_2411_19906.card_charVertex_le`,
  `Papers.arxiv_2411_19906.card_charVertex_le_sq`,
  `Papers.arxiv_2411_19906.card_charVertex_le_k_mul_l_sq_of_four_le`: vertex count bounds.
* `Papers.arxiv_2411_19906.card_edgeFinset_charGraph_le`: edge count bound.
* `Papers.arxiv_2411_19906.card_charVertex_gt_k_mul_l_sq_counterexample`: counterexample to the
  literal inequality `|V(G_θ)| ≤ k · l²` for `l < 4`.
-/

public section

namespace Papers.arxiv_2411_19906

universe u

/-- Maximum successor length `l = max_{0 ≤ i < m} |w_{i+1}|` (`main.tex:602`). -/
def maxSuccLen {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) : ℕ :=
  Finset.univ.sup fun i : Fin m ↦ (θ i.succ).length

theorem length_succ_le_maxSuccLen {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) (i : Fin m) :
    (θ i.succ).length ≤ maxSuccLen θ :=
  Finset.le_sup (f := fun j : Fin m ↦ (θ j.succ).length) (Finset.mem_univ i)

theorem maxSuccLen_le_iff {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) {L : ℕ} :
    maxSuccLen θ ≤ L ↔ ∀ i : Fin m, (θ i.succ).length ≤ L := by
  simp [maxSuccLen, Finset.sup_le_iff]

/-- Frequency of character `a` in `w_0, …, w_{m-1}` (`main.tex:602, 619`). -/
def charFreq {V : Type u} [DecidableEq V] {m : ℕ} (θ : Fin (m + 1) → List V) (a : V) : ℕ :=
  (Finset.univ.filter fun p : (i : Fin m) × Fin (θ i.castSucc).length ↦
    (θ p.1.castSucc)[p.2] = a).card

/-- Maximum character frequency `h` in `w_0, …, w_{m-1}` (`main.tex:602, 619`). -/
def maxCharFreq {V : Type u} [DecidableEq V] {m : ℕ} (θ : Fin (m + 1) → List V) : ℕ :=
  (activeAlphabet θ).sup (charFreq θ)

/-- Active alphabet size `v = |{ w_i[j] | 0 ≤ i < m, 1 ≤ j ≤ |w_i| }|` (`main.tex:602`). -/
def activeAlphabetSize {V : Type u} [DecidableEq V] {m : ℕ} (θ : Fin (m + 1) → List V) : ℕ :=
  (activeAlphabet θ).card

private theorem card_orderedPairs_fin (L : ℕ) :
    (Finset.univ.filter fun p : Fin (L + 1) × Fin (L + 1) ↦ p.1.val ≤ p.2.val).card =
      (L + 1) * (L + 2) / 2 := by
  induction L with
  | zero => decide
  | succ L ih =>
    let S (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1)) :=
      Finset.univ.filter fun p ↦ p.1.val ≤ p.2.val
    have hsplit : S (L + 1) =
        (S (L + 1)).filter (fun p ↦ p.2.val < L + 1) ∪
          (S (L + 1)).filter (fun p ↦ p.2.val = L + 1) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S]
      have hb := b.isLt
      constructor
      · intro hab
        by_cases hlt : b.val < L + 1
        · exact Or.inl ⟨hab, hlt⟩
        · exact Or.inr ⟨hab, by omega⟩
      · rintro (⟨hab, -⟩ | ⟨hab, -⟩) <;> exact hab
    have hdisj : Disjoint ((S (L + 1)).filter (fun p ↦ p.2.val < L + 1))
        ((S (L + 1)).filter (fun p ↦ p.2.val = L + 1)) := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
    have h1 : ((S (L + 1)).filter (fun p ↦ p.2.val < L + 1)).card = (S L).card := by
      refine Finset.card_bij
        (fun p hp ↦ (⟨p.1.val, by
            have hmem := Finset.mem_filter.1 hp
            have hle := (Finset.mem_filter.1 hmem.1).2
            omega⟩, ⟨p.2.val, (Finset.mem_filter.1 hp).2⟩)) ?_ ?_ ?_
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp.1
      · intro p₁ _ p₂ _ h
        rcases Prod.mk.inj h with ⟨h1, h2⟩
        exact Prod.ext (Fin.ext (Fin.mk.inj h1)) (Fin.ext (Fin.mk.inj h2))
      · intro ⟨a, b⟩ hab
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hab
        refine ⟨(⟨a.val, by omega⟩, ⟨b.val, by omega⟩), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hab, b.isLt⟩
    have h2 : ((S (L + 1)).filter (fun p ↦ p.2.val = L + 1)).card = L + 2 := by
      refine Eq.trans ?_ (Finset.card_fin (L + 2))
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        have hb₁ := (Finset.mem_filter.1 hp₁).2
        have hb₂ := (Finset.mem_filter.1 hp₂).2
        exact Prod.ext h (Fin.ext (hb₁.trans hb₂.symm))
      · intro a _
        refine ⟨(a, ⟨L + 1, by omega⟩), ?_, rfl⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by omega, trivial⟩
    have hcard : (S (L + 1)).card = (S L).card + (L + 2) := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj, h1, h2]
    change (S (L + 1)).card = _
    rw [hcard, ih]
    have heven : 2 ∣ (L + 1) * (L + 2) := by
      rcases Nat.even_or_odd L with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
      · exact ⟨(t + 1) * (2 * t + 3), by ring⟩
    obtain ⟨q, hq⟩ := heven
    have hq' : (L + 2) * (L + 3) = 2 * (q + (L + 2)) := by
      have : (L + 2) * (L + 3) = (L + 1) * (L + 2) + 2 * (L + 2) := by ring
      omega
    rw [hq, hq']
    omega

/-- Number of vertices in a single clique `G_{i,j}` is bounded by `(|w_{i+1}|+1)(|w_{i+1}|+2)/2`. -/
theorem card_clique_le {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V)
    (p : (i : Fin m) × Fin (θ i.castSucc).length) :
    (Finset.univ.filter fun v : CharVertex θ ↦ v.cliqueIdx = p).card ≤
      ((θ p.1.succ).length + 1) * ((θ p.1.succ).length + 2) / 2 := by
  rw [← card_orderedPairs_fin (θ p.1.succ).length]
  let toPair : CharVertex θ → Fin ((θ p.1.succ).length + 1) × Fin ((θ p.1.succ).length + 1) :=
    fun v ↦
      if h : v.step = p.1 then
        (⟨v.startIdx - 1, by
            have h1 := v.hstart_ge; have h2 := v.hstart_le_end; have h3 := v.hend_le
            rw [h] at h3; omega⟩,
         ⟨v.endIdx - 1, by
            have h1 := v.hstart_ge; have h2 := v.hstart_le_end; have h3 := v.hend_le
            rw [h] at h3; omega⟩)
      else (⟨0, Nat.succ_pos _⟩, ⟨0, Nat.succ_pos _⟩)
  refine Finset.card_le_card_of_injOn toPair ?_ ?_
  · intro v hv
    have hcl : v.cliqueIdx = p := (Finset.mem_filter.1 hv).2
    have hstep : v.step = p.1 := CharVertex.step_eq_of_cliqueIdx_eq hcl
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, toPair, hstep,
      ↓reduceDIte]
    have := v.hstart_ge; have := v.hstart_le_end; omega
  · intro v hv w hw hEq
    have hvcl : v.cliqueIdx = p := (Finset.mem_filter.1 hv).2
    have hwcl : w.cliqueIdx = p := (Finset.mem_filter.1 hw).2
    have hvstep : v.step = p.1 := CharVertex.step_eq_of_cliqueIdx_eq hvcl
    have hwstep : w.step = p.1 := CharVertex.step_eq_of_cliqueIdx_eq hwcl
    have hcl : v.cliqueIdx = w.cliqueIdx := hvcl.trans hwcl.symm
    have hstep : v.step = w.step := hvstep.trans hwstep.symm
    have hpos : v.pos.val = w.pos.val := CharVertex.pos_val_eq_of_cliqueIdx_eq_vertex hcl
    simp only [toPair, hvstep, hwstep, ↓reduceDIte] at hEq
    rcases Prod.mk.inj hEq with ⟨hs, he⟩
    have hs' : v.startIdx - 1 = w.startIdx - 1 := Fin.mk.inj hs
    have he' : v.endIdx - 1 = w.endIdx - 1 := Fin.mk.inj he
    have := v.hstart_ge; have := w.hstart_ge
    have := v.hstart_le_end; have := w.hstart_le_end
    exact CharVertex.ext hstep hpos (by omega) (by omega)

/-- Sharp vertex bound (`main.tex:605–611`): `|V(G_θ)| ≤ k · (l + 1)(l + 2) / 2`. -/
theorem card_charVertex_le {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) :
    Fintype.card (CharVertex θ) ≤
      targetSize θ * ((maxSuccLen θ + 1) * (maxSuccLen θ + 2) / 2) := by
  have hpart : Fintype.card (CharVertex θ) =
      ∑ p : (i : Fin m) × Fin (θ i.castSucc).length,
        (Finset.univ.filter fun v : CharVertex θ ↦ v.cliqueIdx = p).card := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
      (f := CharVertex.cliqueIdx) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  rw [hpart]
  calc
    ∑ p : (i : Fin m) × Fin (θ i.castSucc).length,
        (Finset.univ.filter fun v : CharVertex θ ↦ v.cliqueIdx = p).card
      ≤ ∑ p : (i : Fin m) × Fin (θ i.castSucc).length,
          ((maxSuccLen θ + 1) * (maxSuccLen θ + 2) / 2) := by
        refine Finset.sum_le_sum fun p _ ↦ (card_clique_le θ p).trans ?_
        have hl : (θ p.1.succ).length ≤ maxSuccLen θ :=
          Finset.le_sup (f := fun i : Fin m ↦ (θ i.succ).length) (Finset.mem_univ p.1)
        exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    _ = targetSize θ * ((maxSuccLen θ + 1) * (maxSuccLen θ + 2) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, card_cliqueIdx_eq_targetSize, smul_eq_mul]

/-- Unconditional quadratic vertex bound: `|V(G_θ)| ≤ k · (l + 1)²`. -/
theorem card_charVertex_le_sq {V : Type u} {m : ℕ} (θ : Fin (m + 1) → List V) :
    Fintype.card (CharVertex θ) ≤ targetSize θ * (maxSuccLen θ + 1) ^ 2 := by
  refine (card_charVertex_le θ).trans (Nat.mul_le_mul_left _ ?_)
  set l := maxSuccLen θ
  have h : (l + 1) * (l + 2) ≤ 2 * (l + 1) ^ 2 := by nlinarith
  omega

/-- For `l ≥ 4`, the literal inequality `|V(G_θ)| ≤ k · l²` of `main.tex:607–610` holds. -/
theorem card_charVertex_le_k_mul_l_sq_of_four_le {V : Type u} {m : ℕ}
    {θ : Fin (m + 1) → List V} (hl : 4 ≤ maxSuccLen θ) :
    Fintype.card (CharVertex θ) ≤ targetSize θ * (maxSuccLen θ) ^ 2 := by
  refine (card_charVertex_le θ).trans (Nat.mul_le_mul_left _ ?_)
  set l := maxSuccLen θ
  have h : (l + 1) * (l + 2) ≤ 2 * l ^ 2 := by nlinarith
  omega

/-- Edge count bound (`main.tex:619`): `|E(G_θ)| ≤ 2 · v · h² · (l + 1)⁴`, confirming
`|E(G_θ)| = O(v h² l⁴)` for `l ≥ 1`. -/
theorem card_edgeFinset_charGraph_le {V : Type u} [DecidableEq V] {m : ℕ}
    (θ : Fin (m + 1) → List V) :
    (charGraph θ).edgeFinset.card ≤
      2 * activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * (maxSuccLen θ + 1) ^ 4 := by
  set M := (maxSuccLen θ + 1) * (maxSuccLen θ + 2) / 2
  have hclique_le : ∀ p : (i : Fin m) × Fin (θ i.castSucc).length,
      (Finset.univ.filter fun v : CharVertex θ ↦ v.cliqueIdx = p).card ≤ M := by
    intro p
    refine (card_clique_le θ p).trans ?_
    have hl : (θ p.1.succ).length ≤ maxSuccLen θ :=
      Finset.le_sup (f := fun i : Fin m ↦ (θ i.succ).length) (Finset.mem_univ p.1)
    exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
  have hdeg_le : ∀ v : CharVertex θ,
      (charGraph θ).degree v ≤
        (Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = v.symbol).card + 2 * M := by
    intro v
    rw [SimpleGraph.degree]
    let S₁ := Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = v.symbol
    let S₂ := Finset.univ.filter fun w : CharVertex θ ↦
      w.step = v.step ∧ w.pos.val = v.pos.val + 1
    let S₃ := Finset.univ.filter fun w : CharVertex θ ↦
      w.step = v.step ∧ v.pos.val = w.pos.val + 1
    have hsub : (charGraph θ).neighborFinset v ⊆ S₁ ∪ (S₂ ∪ S₃) := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, S₃]
      rcases (charGraph_adj_iff.1 hw).2 with hcl | ⟨hsym, -⟩ | ⟨hs, hp, -⟩ | ⟨hs, hp, -⟩
      · exact Or.inl (CharVertex.symbol_eq_of_cliqueIdx_eq_vertex hcl).symm
      · exact Or.inl hsym.symm
      · exact Or.inr (Or.inl ⟨hs.symm, hp⟩)
      · exact Or.inr (Or.inr ⟨hs, hp⟩)
    have hS₂ : S₂.card ≤ M := by
      by_cases hlt : v.pos.val + 1 < (θ v.step.castSucc).length
      · refine (Finset.card_le_card ?_).trans (hclique_le ⟨v.step, ⟨v.pos.val + 1, hlt⟩⟩)
        intro w hw
        rcases (Finset.mem_filter.1 hw).2 with ⟨hs, hp⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          CharVertex.cliqueIdx_eq_mk_iff.2 ⟨hs, hp⟩⟩
      · have hemp : S₂ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases (Finset.mem_filter.1 hw).2 with ⟨hs, hp⟩
          cases w with
          | mk sw pw _ _ _ _ _ _ _ =>
            dsimp only at hs hp
            subst hs
            have hpw := pw.isLt
            omega
        simp [hemp]
    have hS₃ : S₃.card ≤ M := by
      by_cases hgt : 0 < v.pos.val
      · refine (Finset.card_le_card ?_).trans
          (hclique_le ⟨v.step, ⟨v.pos.val - 1, by omega⟩⟩)
        intro w hw
        rcases (Finset.mem_filter.1 hw).2 with ⟨hs, hp⟩
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
          CharVertex.cliqueIdx_eq_mk_iff.2 ⟨hs, by dsimp only; omega⟩⟩
      · have hemp : S₃ = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro w hw
          rcases (Finset.mem_filter.1 hw).2 with ⟨-, hp⟩
          omega
        simp [hemp]
    calc ((charGraph θ).neighborFinset v).card
        ≤ (S₁ ∪ (S₂ ∪ S₃)).card := Finset.card_le_card hsub
      _ ≤ S₁.card + (S₂ ∪ S₃).card := Finset.card_union_le _ _
      _ ≤ S₁.card + (S₂.card + S₃.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
      _ ≤ S₁.card + 2 * M := by omega
  have hsym_card : ∀ a : V,
      (Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = a).card ≤ charFreq θ a * M := by
    intro a
    let C := Finset.univ.filter fun p : (i : Fin m) × Fin (θ i.castSucc).length ↦
      (θ p.1.castSucc)[p.2] = a
    have hfib : (Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = a).card =
        ∑ p ∈ C, (Finset.univ.filter fun w : CharVertex θ ↦ w.cliqueIdx = p).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := CharVertex.cliqueIdx) (t := C)]
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        congr 1; ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨-, hcl⟩; exact hcl
        · intro hcl
          have hp' : (θ p.1.castSucc)[p.2] = a := (Finset.mem_filter.1 hp).2
          exact ⟨(CharVertex.symbol_eq_of_cliqueIdx_eq hcl).trans hp', hcl⟩
      · intro w hw
        have hws : w.symbol = a := (Finset.mem_filter.1 hw).2
        rw [CharVertex.symbol_eq_getElem_cliqueIdx] at hws
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hws⟩
    rw [hfib]
    calc ∑ p ∈ C, (Finset.univ.filter fun w : CharVertex θ ↦ w.cliqueIdx = p).card
        ≤ ∑ _p ∈ C, M := Finset.sum_le_sum fun p _ ↦ hclique_le p
      _ = charFreq θ a * M := by simp [C, charFreq]
  have hhandshake := SimpleGraph.sum_degrees_eq_twice_card_edges (charGraph θ)
  have hsum_deg : ∑ v : CharVertex θ, (charGraph θ).degree v ≤
      activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 +
        2 * targetSize θ * M ^ 2 := by
    calc ∑ v : CharVertex θ, (charGraph θ).degree v
        ≤ ∑ v : CharVertex θ,
            ((Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = v.symbol).card + 2 * M) :=
          Finset.sum_le_sum fun v _ ↦ hdeg_le v
      _ = (∑ v : CharVertex θ,
            (Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = v.symbol).card) +
          Fintype.card (CharVertex θ) * (2 * M) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ ≤ activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 + 2 * targetSize θ * M ^ 2 := by
          refine Nat.add_le_add ?_ ?_
          · have hgroup : ∑ v : CharVertex θ,
                (Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = v.symbol).card =
                ∑ a ∈ activeAlphabet θ,
                  ((Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = a).card) ^ 2 := by
              rw [← Finset.sum_fiberwise_of_maps_to (g := CharVertex.symbol)
                (t := activeAlphabet θ) (fun v _ ↦ symbol_mem_activeAlphabet v)]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              have hconst : ∀ v ∈ Finset.univ.filter (fun w : CharVertex θ ↦ w.symbol = a),
                  (Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = v.symbol).card =
                    (Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = a).card := by
                intro v hv
                rw [(Finset.mem_filter.1 hv).2]
              rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, sq]
            rw [hgroup]
            calc ∑ a ∈ activeAlphabet θ,
                  ((Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = a).card) ^ 2
                ≤ ∑ a ∈ activeAlphabet θ, (maxCharFreq θ * M) ^ 2 := by
                  refine Finset.sum_le_sum fun a ha ↦ ?_
                  have h1 : (Finset.univ.filter fun w : CharVertex θ ↦ w.symbol = a).card ≤
                      maxCharFreq θ * M :=
                    (hsym_card a).trans
                      (Nat.mul_le_mul_right M (Finset.le_sup (f := charFreq θ) ha))
                  exact Nat.pow_le_pow_left h1 2
              _ = activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 := by
                  rw [Finset.sum_const, smul_eq_mul, activeAlphabetSize, mul_pow, mul_assoc]
          · calc Fintype.card (CharVertex θ) * (2 * M)
                ≤ (targetSize θ * M) * (2 * M) :=
                  Nat.mul_le_mul_right _ (card_charVertex_le θ)
              _ = 2 * targetSize θ * M ^ 2 := by ring
  have hk_le : targetSize θ ≤ activeAlphabetSize θ * (maxCharFreq θ) ^ 2 := by
    have hk_sum : targetSize θ = ∑ a ∈ activeAlphabet θ, charFreq θ a := by
      rw [← card_cliqueIdx_eq_targetSize, ← Finset.card_univ,
        Finset.card_eq_sum_card_fiberwise
          (f := fun p : (i : Fin m) × Fin (θ i.castSucc).length ↦ (θ p.1.castSucc)[p.2])
          (t := activeAlphabet θ) (fun p _ ↦ getElem_mem_activeAlphabet θ p)]
      rfl
    rw [hk_sum]
    calc ∑ a ∈ activeAlphabet θ, charFreq θ a
        ≤ ∑ _a ∈ activeAlphabet θ, (maxCharFreq θ) ^ 2 := by
          refine Finset.sum_le_sum fun a ha ↦ ?_
          have hf : charFreq θ a ≤ maxCharFreq θ := Finset.le_sup (f := charFreq θ) ha
          calc charFreq θ a ≤ maxCharFreq θ := hf
            _ ≤ (maxCharFreq θ) ^ 2 := Nat.le_self_pow (by decide) _
      _ = activeAlphabetSize θ * (maxCharFreq θ) ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, activeAlphabetSize]
  have hM_le : M ≤ (maxSuccLen θ + 1) ^ 2 := by
    dsimp only [M]
    have h : (maxSuccLen θ + 1) * (maxSuccLen θ + 2) ≤ 2 * (maxSuccLen θ + 1) ^ 2 := by nlinarith
    exact Nat.div_le_of_le_mul h
  have hM2_le : M ^ 2 ≤ (maxSuccLen θ + 1) ^ 4 := by
    calc M ^ 2 ≤ ((maxSuccLen θ + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left hM_le 2
      _ = (maxSuccLen θ + 1) ^ 4 := by ring
  have h2E : 2 * (charGraph θ).edgeFinset.card ≤
      3 * activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 := by
    rw [← hhandshake]
    calc ∑ v : CharVertex θ, (charGraph θ).degree v
        ≤ activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 + 2 * targetSize θ * M ^ 2 :=
          hsum_deg
      _ ≤ activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 +
            2 * (activeAlphabetSize θ * (maxCharFreq θ) ^ 2) * M ^ 2 := by
          refine Nat.add_le_add_left ?_ _
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hk_le)
      _ = 3 * activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 := by ring
  have h4E : 2 * (charGraph θ).edgeFinset.card ≤
      2 * (2 * activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * (maxSuccLen θ + 1) ^ 4) := by
    calc 2 * (charGraph θ).edgeFinset.card
        ≤ 3 * activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 := h2E
      _ ≤ 4 * activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * M ^ 2 := by nlinarith
      _ ≤ 4 * activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * (maxSuccLen θ + 1) ^ 4 :=
          Nat.mul_le_mul_left _ hM2_le
      _ = 2 * (2 * activeAlphabetSize θ * (maxCharFreq θ) ^ 2 * (maxSuccLen θ + 1) ^ 4) := by
          ring
  omega

/-- Counterexample to the literal inequality `|V(G_{i,j})| ≤ l²` / `|V(G_θ)| ≤ k l²` in
`main.tex:607–610` for `l < 4`: for `θ = ([(), (), ()], [()])`, `k = 3`, `l = 1`, `k l² = 3`,
while `|V(G_θ)| ≥ 4 > 3` (in fact `|V(G_θ)| = 7`). -/
theorem card_charVertex_gt_k_mul_l_sq_counterexample :
    let θ : Fin 2 → List Unit := ![ [(), (), ()], [()] ]
    targetSize θ * (maxSuccLen θ) ^ 2 < Fintype.card (CharVertex θ) := by
  intro θ
  have hkl : targetSize θ * (maxSuccLen θ) ^ 2 = 3 := by
    have hk : targetSize θ = 3 := by
      rw [← card_cliqueIdx_eq_targetSize]
      simp [θ]
    have hl : maxSuccLen θ = 1 := by simp [maxSuccLen, θ]
    rw [hk, hl]
    rfl
  have hcard : 4 ≤ Fintype.card (CharVertex θ) := by
    let mkV (j : Fin 3) (s e : ℕ) (h1 : 1 ≤ s) (h2 : s ≤ e) (h3 : e ≤ 2)
        (hf : j.val = 0 → s = 1) (hl : j.val + 1 = 3 → e = 2) : CharVertex θ :=
      { step := 0
        pos := ⟨j.val, j.isLt⟩
        startIdx := s
        endIdx := e
        hstart_ge := h1
        hstart_le_end := h2
        hend_le := h3
        hfirst := hf
        hlast := fun h ↦ hl (by simp [θ] at h; omega) }
    let v1 := mkV 0 1 1 le_rfl le_rfl (by omega) (fun _ ↦ rfl) (by simp)
    let v2 := mkV 0 1 2 le_rfl (by omega) le_rfl (fun _ ↦ rfl) (by simp)
    let v3 := mkV 1 1 1 le_rfl le_rfl (by omega) (by simp) (by simp)
    let v4 := mkV 1 1 2 le_rfl (by omega) le_rfl (by simp) (by simp)
    let S : Finset (CharVertex θ) := {v1, v2, v3, v4}
    have hScard : S.card = 4 := by
      have h12 : v1 ≠ v2 := fun h ↦ by
        have := congrArg CharVertex.endIdx h; simp [v1, v2, mkV] at this
      have h13 : v1 ≠ v3 := fun h ↦ by
        have := congrArg (fun v ↦ v.pos.val) h; simp [v1, v3, mkV] at this
      have h14 : v1 ≠ v4 := fun h ↦ by
        have := congrArg (fun v ↦ v.pos.val) h; simp [v1, v4, mkV] at this
      have h23 : v2 ≠ v3 := fun h ↦ by
        have := congrArg (fun v ↦ v.pos.val) h; simp [v2, v3, mkV] at this
      have h24 : v2 ≠ v4 := fun h ↦ by
        have := congrArg (fun v ↦ v.pos.val) h; simp [v2, v4, mkV] at this
      have h34 : v3 ≠ v4 := fun h ↦ by
        have := congrArg CharVertex.endIdx h; simp [v3, v4, mkV] at this
      simp [S, h12, h13, h14, h23, h24, h34]
    exact hScard ▸ Finset.card_le_univ S
  omega

attribute [nolint defsWithUnderscore]
  maxSuccLen charFreq maxCharFreq activeAlphabetSize

end Papers.arxiv_2411_19906
