module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivien Vandaele, "Qubit-count optimization
   using ZX-calculus", arXiv:2407.10171, https://arxiv.org/abs/2407.10171. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2407_10171.GraphWidths
public import Papers.arxiv_2407_10171.ZXDiagrams
public import Papers.arxiv_2407_10171.ZXFusion
public import Papers.arxiv_2407_10171.ZXUnfuse

import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Card

/-!
# Algorithm 1 Cut Bounds and ZX-Diagram Pathwidth Upper Bounds (Theorem 5)

This module proves the cut bounds for Algorithm 1 and Theorem 5 of Vivien Vandaele,
*"Qubit-count optimization using ZX-calculus"* (`arXiv:2407.10171`, `main.tex:630-720`):

* `unfuseLayout_bounds_of_ordering`: for any fixed-endbags ordering `f`, sorting wires by
  `wireKey D f` yields at most `max (pw_f(G_D) + 1) |O|` horizontal wires, at most `1`
  non-horizontal wire, and `maxVerticalCut ≤ max (pw_f(G_D) + 2) |O|`.
* `unfuseLayout_bounds_of_pathDecomp`: for any fixed-endbags path-decomposition of width `pd`,
  sorting wires by witnessing bag yields `≤ pd + 1` horizontal wires and
  `maxVerticalCut ≤ pd + 2` unconditionally.
* **Theorem 5 (`main.tex:680-697`)**:
  - `pathwidth_upper_bound_counterexample`: the 1-to-4 Z-spider `oneToKSpider 4` satisfies
    `HasNoAdjacentSameColor` and `pathwidth = 1`, yet every layout of every fusion-equivalent
    diagram has `maxVerticalCut ≥ 4 > 3 = pw(D) + 2`.
  - `pathwidth_upper_bound_general`, `pathwidth_upper_bound_pathDecomp`,
    `pathwidth_upper_bound` (sharp repair under `|O| ≤ pw(D) + 2`), and
    `pathwidth_upper_bound_balanced` (`|O| ≤ |I|`).

## Main definitions

* `Papers.arxiv_2407_10171.alg1WireOrder`, `zxOptimizeByPathwidth`,
  `zxOptimizeByPathwidthLayout`.
* `Papers.arxiv_2407_10171.oneToKSpider`.

## Main results

* `Papers.arxiv_2407_10171.unfuseLayout_bounds_of_ordering`,
  `Papers.arxiv_2407_10171.unfuseLayout_bounds_of_pathDecomp`.
* `Papers.arxiv_2407_10171.zxOptimizeByPathwidth_equiv`,
  `Papers.arxiv_2407_10171.zxOptimizeByPathwidth_bounds`.
* `Papers.arxiv_2407_10171.pathwidth_upper_bound_general`,
  `Papers.arxiv_2407_10171.pathwidth_upper_bound_pathDecomp`,
  `Papers.arxiv_2407_10171.pathwidth_upper_bound`,
  `Papers.arxiv_2407_10171.pathwidth_upper_bound_balanced`,
  `Papers.arxiv_2407_10171.oneToKSpider_hasNoAdjacentSameColor`,
  `Papers.arxiv_2407_10171.oneToKSpider_pathwidth`,
  `Papers.arxiv_2407_10171.pathwidth_upper_bound_counterexample`.
-/

public section

namespace Papers.arxiv_2407_10171

/-! ### Cut bounds for Algorithm 1 (`main.tex:641-697`) -/

section AlgorithmOneBounds

private lemma lt_of_lt_src_match {D : ZXDiagram} {ord : Fin D.numWires ≃ Fin D.numWires}
    {c : ℕ} {e : Fin D.numWires}
    (h : c < match D.src e with | .spider _ => 2 * (ord e).1 + 2 | _ => 2 * (ord e).1 + 1) :
    c < 2 * (ord e).1 + 2 := by
  cases h' : D.src e <;> simp only [h'] at h
  · exact Nat.lt_succ_of_lt h
  · exact h
  · exact Nat.lt_succ_of_lt h

/-- Exact horizontal and vertical cut bounds for `unfuseLayout D ord` when `ord` sorts wires by
`wireKey D f` for a fixed-endbags ordering `f` of `D.signatureGraph` (`main.tex:685-697`):
every cut intersects at most `max (pw_f(G_D) + 1) |O|` horizontal wires and at most
`max (pw_f(G_D) + 2) |O|` total wires. -/
theorem unfuseLayout_bounds_of_ordering (D : ZXDiagram) (f : VertexOrdering D.Node)
    (hfix : IsFixedEndbagsOrdering D.inputNodes D.outputNodes f)
    (ord : Fin D.numWires ≃ Fin D.numWires)
    (hord : ∀ e₁ e₂ : Fin D.numWires, ord e₁ < ord e₂ → wireKey D f e₁ ≤ wireKey D f e₂) :
    (∀ c, horizontalCutCount D ord c ≤ max (pathwidthOfOrdering D.signatureGraph f + 1) D.numOut) ∧
    (unfuseLayout D ord).maxVerticalCut ≤
      max (pathwidthOfOrdering D.signatureGraph f + 2) D.numOut := by
  classical
  let k := pathwidthOfOrdering D.signatureGraph f
  obtain ⟨hfix1, hfix2, hfix3⟩ := isFixedEndbagsOrdering_iff.mp hfix
  have hI_lt_sp : ∀ (i : Fin D.numIn) (s : Fin D.numSpiders), f (.input i) < f (.spider s) :=
    fun i s ↦ hfix1 (.input i) ((D.mem_inputNodes_iff _).mpr ⟨i, rfl⟩) (.spider s)
      (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_inputNodes_iff _).mp h; cases h')
      (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_outputNodes_iff _).mp h; cases h')
  have hsp_lt_O : ∀ (s : Fin D.numSpiders) (o : Fin D.numOut), f (.spider s) < f (.output o) :=
    fun s o ↦ hfix2 (.spider s)
      (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_inputNodes_iff _).mp h; cases h')
      (fun h ↦ by obtain ⟨_, h'⟩ := (D.mem_outputNodes_iff _).mp h; cases h')
      (.output o) ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)
  have hI_lt_O : ∀ (i : Fin D.numIn) (o : Fin D.numOut), f (.input i) < f (.output o) :=
    fun i o ↦ hfix3 (.input i) ((D.mem_inputNodes_iff _).mpr ⟨i, rfl⟩)
      (.output o) ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)
  have hin_le_k : D.numIn ≤ k := by
    have h1 := numIn_le_pathwidth D
    rw [ZXDiagram.pathwidth_eq] at h1
    exact h1.trans ((fixedEndbagsPathwidth_le_iff D.disjoint_inputNodes_outputNodes).mpr
      ⟨f, hfix, le_rfl⟩)
  have hnh_zero_of_outside : ∀ c, (c = 0 ∨ 2 * D.numWires < c) →
      nonHorizontalCutCount D ord c = 0 := fun c hc ↦
    nonHorizontalCutCount_eq_zero_of_all_ne D ord c fun e _ _ ↦ by
      have := (ord e).isLt; omega
  have hcut_both : ∀ c,
      horizontalCutCount D ord c ≤ max (k + 1) D.numOut ∧
      (unfuseLayout D ord).verticalCutCount c ≤ max (k + 2) D.numOut := by
    intro c
    by_cases hc0 : c = 0
    · subst hc0
      have hhor : horizontalCutCount D ord 0 ≤ D.numIn := by
        refine (horizontalCutCount_le_card_active D ord 0).trans ?_
        refine (Nat.add_le_add_left (Nat.le_zero.mpr (Finset.card_eq_zero.mpr
          (Finset.filter_eq_empty_iff.mpr fun s _ hs ↦ ?_))) _).trans ?_
        · rcases hs with ⟨⟨e₁, _, hle⟩, _⟩; omega
        rw [Nat.add_zero]
        by_cases hIn0 : D.numIn = 0
        · refine le_trans ?_ (Nat.zero_le _)
          rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          rintro e _ (⟨⟨i, _⟩, _⟩ | ⟨⟨i, _⟩, _⟩ | ⟨_, _, h1, _⟩)
          · exact Fin.elim0 (hIn0 ▸ i)
          · exact Fin.elim0 (hIn0 ▸ i)
          · omega
        · let i₀ : Fin D.numIn := ⟨0, by omega⟩
          let proj : Fin D.numWires → Fin D.numIn := fun e ↦
            match D.src e, D.tgt e with
            | .input i, _ => i
            | _, .input i => i
            | _, _ => i₀
          refine (Finset.card_le_card_of_injOn proj
            (t := (Finset.univ : Finset (Fin D.numIn))) (fun _ _ ↦ Finset.mem_univ _) ?_).trans
            (by simp)
          · intro e₁ he₁ e₂ he₂ heq
            have h1 := (Finset.mem_filter.mp he₁).2
            have h2 := (Finset.mem_filter.mp he₂).2
            have hhas : ∀ e, ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
                (∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
                0 < 2 * D.numWires + D.numSpiders + 1) ∨
                ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
                (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
                0 < 2 * (ord e).1 + 1) ∨
                ((∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
                (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
                2 * (ord e).1 + 1 ≤ 0 ∧ 0 < 2 * D.numWires + D.numSpiders + 1) →
                D.src e = .input (proj e) ∨ D.tgt e = .input (proj e) := by
              intro e h
              have hof_in : ∀ {i : Fin D.numIn},
                  (D.src e = .input i ∨ D.tgt e = .input i) →
                  D.src e = .input (proj e) ∨ D.tgt e = .input (proj e) := by
                intro i hi
                rcases hi with h1 | h1
                · simp only [proj, h1]; exact Or.inl trivial
                · cases hs : D.src e with
                  | input _ => simp only [proj, hs]; exact Or.inl trivial
                  | spider _ => simp only [proj, hs, h1]; exact Or.inr trivial
                  | output _ => simp only [proj, hs, h1]; exact Or.inr trivial
              rcases h with ⟨⟨_, hi⟩, _⟩ | ⟨⟨_, hi⟩, _⟩ | ⟨_, _, hle, _⟩
              · exact hof_in hi
              · exact hof_in hi
              · omega
            have ha := hhas e₁ h1; have hb := hhas e₂ h2
            rw [heq] at ha
            obtain ⟨_, _, huniq⟩ := D.input_deg_one (proj e₂)
            exact (huniq e₁ ha).trans (huniq e₂ hb).symm
      rw [verticalCutCount_eq_horizontal_add_nonHorizontal, hnh_zero_of_outside 0 (Or.inl rfl)]
      omega
    · by_cases hctail : 2 * D.numWires < c
      · have hhor : horizontalCutCount D ord c ≤ D.numOut := by
          refine (horizontalCutCount_le_card_active D ord c).trans ?_
          refine (Nat.add_le_add_left (Nat.le_zero.mpr (Finset.card_eq_zero.mpr
            (Finset.filter_eq_empty_iff.mpr fun s _ hs ↦ ?_))) _).trans ?_
          · rcases hs with ⟨_, ⟨e₂, ⟨_, hgt⟩ | ⟨_, hgt⟩⟩⟩
            · have := (ord e₂).isLt; omega
            · have := (ord e₂).isLt; have := lt_of_lt_src_match hgt; omega
          rw [Nat.add_zero]
          by_cases hOut0 : D.numOut = 0
          · refine le_trans ?_ (Nat.zero_le _)
            rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            rintro e _ (⟨_, ⟨o, _⟩, _⟩ | ⟨_, _, hlt⟩ | ⟨⟨o, _⟩, _⟩)
            · exact Fin.elim0 (hOut0 ▸ o)
            · have := (ord e).isLt; omega
            · exact Fin.elim0 (hOut0 ▸ o)
          · let o₀ : Fin D.numOut := ⟨0, by omega⟩
            let proj : Fin D.numWires → Fin D.numOut := fun e ↦
              match D.src e, D.tgt e with
              | .output o, _ => o
              | _, .output o => o
              | _, _ => o₀
            refine (Finset.card_le_card_of_injOn proj
              (t := (Finset.univ : Finset (Fin D.numOut))) (fun _ _ ↦ Finset.mem_univ _) ?_).trans
              (by simp)
            · intro e₁ he₁ e₂ he₂ heq
              have h1 := (Finset.mem_filter.mp he₁).2
              have h2 := (Finset.mem_filter.mp he₂).2
              have hhas : ∀ e, ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
                  (∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
                  c < 2 * D.numWires + D.numSpiders + 1) ∨
                  ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
                  (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
                  c < 2 * (ord e).1 + 1) ∨
                  ((∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
                  (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
                  2 * (ord e).1 + 1 ≤ c ∧ c < 2 * D.numWires + D.numSpiders + 1) →
                  D.src e = .output (proj e) ∨ D.tgt e = .output (proj e) := by
                intro e h
                have hof_out : ∀ {o : Fin D.numOut},
                    (D.src e = .output o ∨ D.tgt e = .output o) →
                    D.src e = .output (proj e) ∨ D.tgt e = .output (proj e) := by
                  intro o ho
                  rcases ho with h1 | h1
                  · simp only [proj, h1]; exact Or.inl trivial
                  · cases hs : D.src e with
                    | input _ => simp only [proj, hs, h1]; exact Or.inr trivial
                    | spider _ => simp only [proj, hs, h1]; exact Or.inr trivial
                    | output _ => simp only [proj, hs]; exact Or.inl trivial
                rcases h with ⟨_, ⟨_, ho⟩, _⟩ | ⟨_, _, hlt⟩ | ⟨⟨_, ho⟩, _⟩
                · exact hof_out ho
                · have := (ord e).isLt; omega
                · exact hof_out ho
              have ha := hhas e₁ h1; have hb := hhas e₂ h2
              rw [heq] at ha
              obtain ⟨_, _, huniq⟩ := D.output_deg_one (proj e₂)
              exact (huniq e₁ ha).trans (huniq e₂ hb).symm
        rw [verticalCutCount_eq_horizontal_add_nonHorizontal, hnh_zero_of_outside c (Or.inr hctail)]
        omega
      · let q : ℕ := (c - 1) / 2
        have hq_lt : q < D.numWires := by omega
        let eStar : Fin D.numWires := ord.symm ⟨q, hq_lt⟩
        have hord_eStar : (ord eStar).1 = q := by simp [eStar]
        let tStar : ℕ := wireKey D f eStar
        by_cases hout : ∃ o : Fin D.numOut, D.src eStar = .output o ∨ D.tgt eStar = .output o
        · have htStar_ge : ∀ v : D.Node, (∀ o, v ≠ .output o) → (f v).1 < tStar := by
            intro v hv
            obtain ⟨o, ho⟩ := hout
            have hv_lt : f v < f (.output o) := by
              cases v with
              | input i => exact hI_lt_O i o
              | spider s => exact hsp_lt_O s o
              | output o' => exact absurd rfl (hv o')
            have hfo_le : (f (.output o)).1 ≤ tStar := by
              dsimp only [tStar]; rw [wireKey_eq]
              rcases ho with hs | ht
              · rw [hs]; exact le_max_left _ _
              · rw [ht]; exact le_max_right _ _
            exact lt_of_lt_of_le (Fin.lt_def.mp hv_lt) hfo_le
          have hnonout_rank_lt : ∀ e : Fin D.numWires,
              (∀ o, D.src e ≠ .output o ∧ D.tgt e ≠ .output o) → (ord e).1 < q := by
            intro e hno_o
            have hlt : wireKey D f e < tStar := by
              rw [wireKey_eq]
              exact max_lt (htStar_ge (D.src e) fun o ↦ (hno_o o).1)
                (htStar_ge (D.tgt e) fun o ↦ (hno_o o).2)
            by_contra hge
            rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
            · exact not_le_of_gt hlt (hord eStar e (Fin.lt_def.mpr (by omega)))
            · have heq' : e = eStar := ord.injective (Fin.ext (by omega))
              subst heq'; exact lt_irrefl _ hlt
          have hnh0 : nonHorizontalCutCount D ord c = 0 :=
            nonHorizontalCutCount_eq_zero_of_all_ne D ord c fun e ⟨_, hs₁⟩ ⟨_, hs₂⟩ ↦ by
              have hr_lt := hnonout_rank_lt e fun o ↦
                ⟨(by rw [hs₁]; intro h; cases h), (by rw [hs₂]; intro h; cases h)⟩
              omega
          have hhor_le : horizontalCutCount D ord c ≤ D.numOut := by
            refine (horizontalCutCount_le_card_active D ord c).trans ?_
            let A := Finset.univ.filter fun e : Fin D.numWires ↦
              ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
               (∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
               c < 2 * D.numWires + D.numSpiders + 1) ∨
              ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
               (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
               c < 2 * (ord e).1 + 1) ∨
              ((∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
               (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
               2 * (ord e).1 + 1 ≤ c ∧ c < 2 * D.numWires + D.numSpiders + 1)
            let B := Finset.univ.filter fun s : Fin D.numSpiders ↦
              (∃ e₁ : Fin D.numWires, (D.src e₁ = .spider s ∨ D.tgt e₁ = .spider s) ∧
                2 * (ord e₁).1 + 1 ≤ c) ∧
              (∃ e₂ : Fin D.numWires,
                (D.src e₂ = .spider s ∧ c < 2 * (ord e₂).1 + 1) ∨
                (D.tgt e₂ = .spider s ∧
                  c < match D.src e₂ with
                    | .spider _ => 2 * (ord e₂).1 + 2
                    | _ => 2 * (ord e₂).1 + 1))
            obtain ⟨o₀, _⟩ := hout
            have hA_out : ∀ e ∈ A,
                ∃ o : Fin D.numOut, (D.src e = .output o ∨ D.tgt e = .output o) ∧
                  ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∨
                   ((∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧ (ord e).1 ≤ q)) := by
              intro e he
              rcases (Finset.mem_filter.mp he).2 with
                ⟨hi, ⟨o, ho⟩, _⟩ | ⟨⟨i, hi⟩, ⟨s, hs⟩, hlt⟩ | ⟨⟨o, ho⟩, hs, hle, _⟩
              · exact ⟨o, ho, Or.inl hi⟩
              · exfalso
                have hr := hnonout_rank_lt e fun o ↦ by
                  rcases hi with h1 | h1 <;> rcases hs with h2 | h2
                  · rw [h1] at h2; cases h2
                  · exact ⟨(by rw [h1]; intro h; cases h), (by rw [h2]; intro h; cases h)⟩
                  · exact ⟨(by rw [h2]; intro h; cases h), (by rw [h1]; intro h; cases h)⟩
                  · rw [h1] at h2; cases h2
                omega
              · exact ⟨o, ho, Or.inr ⟨hs, by omega⟩⟩
            have hB_out : ∀ s ∈ B, ∃ (e : Fin D.numWires) (o : Fin D.numOut),
                q < (ord e).1 ∧
                ((D.src e = .spider s ∧ D.tgt e = .output o) ∨
                 (D.src e = .output o ∧ D.tgt e = .spider s)) := by
              intro s hs
              obtain ⟨_, ⟨e₂, he₂⟩⟩ := (Finset.mem_filter.mp hs).2
              have hex_o : ∃ o, D.src e₂ = .output o ∨ D.tgt e₂ = .output o := by
                by_contra hno
                push Not at hno
                have hr := hnonout_rank_lt e₂ hno
                rcases he₂ with ⟨_, hgt⟩ | ⟨_, hgt⟩
                · omega
                · have := lt_of_lt_src_match hgt; omega
              obtain ⟨o, ho⟩ := hex_o
              rcases he₂ with ⟨hs_sp, hgt⟩ | ⟨ht_sp, hgt⟩
              · have ho' : D.tgt e₂ = .output o := by
                  rcases ho with h | h
                  · rw [hs_sp] at h; cases h
                  · exact h
                exact ⟨e₂, o, by omega, Or.inl ⟨hs_sp, ho'⟩⟩
              · have ho' : D.src e₂ = .output o := by
                  rcases ho with h | h
                  · exact h
                  · rw [ht_sp] at h; cases h
                have hgt' : c < 2 * (ord e₂).1 + 1 := by simp only [ho'] at hgt; exact hgt
                exact ⟨e₂, o, by omega, Or.inr ⟨ho', ht_sp⟩⟩
            let fMap : (Fin D.numWires ⊕ Fin D.numSpiders) → Fin D.numOut := fun
              | .inl e => if he : e ∈ A then Classical.choose (hA_out e he) else o₀
              | .inr s =>
                if hs : s ∈ B then Classical.choose (Classical.choose_spec (hB_out s hs)) else o₀
            have hcard_sum : (A.disjSum B).card ≤ (Finset.univ : Finset (Fin D.numOut)).card := by
              refine Finset.card_le_card_of_injOn fMap (fun _ _ ↦ Finset.mem_univ _) ?_
              intro x hx y hy heq
              rcases x with e₁ | s₁ <;> rcases y with e₂ | s₂
              · rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hx hy
                simp only [fMap, hx, hy, ↓reduceDIte] at heq
                have h1 := (Classical.choose_spec (hA_out e₁ hx)).1
                have h2 := (Classical.choose_spec (hA_out e₂ hy)).1
                rw [heq] at h1
                obtain ⟨_, _, huniq⟩ := D.output_deg_one (Classical.choose (hA_out e₂ hy))
                exact congrArg Sum.inl ((huniq e₁ h1).trans (huniq e₂ h2).symm)
              · exfalso
                rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hx
                rw [Finset.mem_coe, Finset.inr_mem_disjSum] at hy
                simp only [fMap, hx, hy, ↓reduceDIte] at heq
                have h1 := Classical.choose_spec (hA_out e₁ hx)
                have h2 := Classical.choose_spec (Classical.choose_spec (hB_out s₂ hy))
                let e₂ := Classical.choose (hB_out s₂ hy)
                let o := Classical.choose (Classical.choose_spec (hB_out s₂ hy))
                have h1o : D.src e₁ = .output o ∨ D.tgt e₁ = .output o := by
                  have h := h1.1; rw [heq] at h; exact h
                have h2o : D.src e₂ = .output o ∨ D.tgt e₂ = .output o := by
                  rcases h2.2 with ⟨_, h⟩ | ⟨h, _⟩
                  · exact Or.inr h
                  · exact Or.inl h
                obtain ⟨_, _, huniq⟩ := D.output_deg_one o
                have he12 : e₁ = e₂ := (huniq e₁ h1o).trans (huniq e₂ h2o).symm
                subst he12
                rcases h1.2 with ⟨i, hi⟩ | ⟨_, hle⟩
                · rcases h2.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hi with h5 | h5
                  · rw [h3] at h5; cases h5
                  · rw [h4] at h5; cases h5
                  · rw [h3] at h5; cases h5
                  · rw [h4] at h5; cases h5
                · exact not_lt_of_ge hle h2.1
              · exfalso
                rw [Finset.mem_coe, Finset.inr_mem_disjSum] at hx
                rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hy
                simp only [fMap, hx, hy, ↓reduceDIte] at heq
                have h1 := Classical.choose_spec (Classical.choose_spec (hB_out s₁ hx))
                have h2 := Classical.choose_spec (hA_out e₂ hy)
                generalize Classical.choose (Classical.choose_spec (hB_out s₁ hx)) = o₁ at h1 heq
                generalize Classical.choose (hB_out s₁ hx) = e₁ at h1
                generalize Classical.choose (hA_out e₂ hy) = o₂ at h2 heq
                subst heq
                have h1o : D.src e₁ = .output o₁ ∨ D.tgt e₁ = .output o₁ := by
                  rcases h1.2 with ⟨_, h⟩ | ⟨h, _⟩
                  · exact Or.inr h
                  · exact Or.inl h
                obtain ⟨_, _, huniq⟩ := D.output_deg_one o₁
                have he12 : e₁ = e₂ := (huniq e₁ h1o).trans (huniq e₂ h2.1).symm
                subst he12
                rcases h2.2 with ⟨i, hi⟩ | ⟨_, hle⟩
                · rcases h1.2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases hi with h5 | h5
                  · rw [h3] at h5; cases h5
                  · rw [h4] at h5; cases h5
                  · rw [h3] at h5; cases h5
                  · rw [h4] at h5; cases h5
                · exact not_lt_of_ge hle h1.1
              · rw [Finset.mem_coe, Finset.inr_mem_disjSum] at hx hy
                simp only [fMap, hx, hy, ↓reduceDIte] at heq
                have h1 := Classical.choose_spec (Classical.choose_spec (hB_out s₁ hx))
                have h2 := Classical.choose_spec (Classical.choose_spec (hB_out s₂ hy))
                generalize Classical.choose (Classical.choose_spec (hB_out s₁ hx)) = o₁ at h1 heq
                generalize Classical.choose (hB_out s₁ hx) = e₁ at h1
                generalize Classical.choose (Classical.choose_spec (hB_out s₂ hy)) = o₂ at h2 heq
                generalize Classical.choose (hB_out s₂ hy) = e₂ at h2
                subst heq
                have h1o : D.src e₁ = .output o₁ ∨ D.tgt e₁ = .output o₁ := by
                  rcases h1.2 with ⟨_, h⟩ | ⟨h, _⟩
                  · exact Or.inr h
                  · exact Or.inl h
                have h2o : D.src e₂ = .output o₁ ∨ D.tgt e₂ = .output o₁ := by
                  rcases h2.2 with ⟨_, h⟩ | ⟨h, _⟩
                  · exact Or.inr h
                  · exact Or.inl h
                obtain ⟨_, _, huniq⟩ := D.output_deg_one o₁
                have he12 : e₁ = e₂ := (huniq e₁ h1o).trans (huniq e₂ h2o).symm
                subst he12
                rcases h1.2 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;>
                  rcases h2.2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
                · exact congrArg Sum.inr (ZXNode.spider.inj (h1a.symm.trans h2a))
                · rw [h1a] at h2a; cases h2a
                · rw [h1a] at h2a; cases h2a
                · exact congrArg Sum.inr (ZXNode.spider.inj (h1b.symm.trans h2b))
            rw [Finset.card_disjSum, Finset.card_univ, Fintype.card_fin] at hcard_sum
            exact hcard_sum
          rw [verticalCutCount_eq_horizontal_add_nonHorizontal, hnh0]
          omega
        · push Not at hout
          have htStar_lt_out : ∀ o : Fin D.numOut, tStar < (f (.output o)).1 := by
            intro o
            have hlt_node : ∀ v : D.Node, (∀ o', v ≠ .output o') → (f v).1 < (f (.output o)).1 :=
              fun v hv ↦ by
                cases v with
                | input i => exact Fin.lt_def.mp (hI_lt_O i o)
                | spider s => exact Fin.lt_def.mp (hsp_lt_O s o)
                | output o' => exact absurd rfl (hv o')
            dsimp only [tStar]; rw [wireKey_eq]
            exact max_lt (hlt_node (D.src eStar) fun o' ↦ (hout o').1)
              (hlt_node (D.tgt eStar) fun o' ↦ (hout o').2)
          have hsp_eStar : ∃ s', D.src eStar = .spider s' ∨ D.tgt eStar = .spider s' := by
            cases hs' : D.src eStar <;> cases ht' : D.tgt eStar
            · exact absurd ⟨hs', ht'⟩ (D.no_in_in eStar _ _)
            · exact ⟨_, Or.inr rfl⟩
            · exact absurd ht' (hout _).2
            · exact ⟨_, Or.inl rfl⟩
            · exact ⟨_, Or.inl rfl⟩
            · exact absurd ht' (hout _).2
            · exact absurd hs' (hout _).1
            · exact absurd hs' (hout _).1
            · exact absurd hs' (hout _).1
          have hhor_le : horizontalCutCount D ord c ≤ k + 1 := by
            refine (horizontalCutCount_le_card_active D ord c).trans ?_
            let A := Finset.univ.filter fun e : Fin D.numWires ↦
              ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
               (∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
               c < 2 * D.numWires + D.numSpiders + 1) ∨
              ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
               (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
               c < 2 * (ord e).1 + 1) ∨
              ((∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
               (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
               2 * (ord e).1 + 1 ≤ c ∧ c < 2 * D.numWires + D.numSpiders + 1)
            let B := Finset.univ.filter fun s : Fin D.numSpiders ↦
              (∃ e₁ : Fin D.numWires, (D.src e₁ = .spider s ∨ D.tgt e₁ = .spider s) ∧
                2 * (ord e₁).1 + 1 ≤ c) ∧
              (∃ e₂ : Fin D.numWires,
                (D.src e₂ = .spider s ∧ c < 2 * (ord e₂).1 + 1) ∨
                (D.tgt e₂ = .spider s ∧
                  c < match D.src e₂ with
                    | .spider _ => 2 * (ord e₂).1 + 2
                    | _ => 2 * (ord e₂).1 + 1))
            let Active := Finset.univ.filter fun u : D.Node ↦
              (f u).1 ≤ tStar ∧ tStar ≤ intervalRight D.signatureGraph f u
            have hin_le_tStar : ∀ i : Fin D.numIn, (f (.input i)).1 ≤ tStar := fun i ↦ by
              obtain ⟨s', hs'⟩ := hsp_eStar
              have hin_lt : (f (.input i)).1 < (f (.spider s')).1 := Fin.lt_def.mp (hI_lt_sp i s')
              have hle_t : (f (.spider s')).1 ≤ tStar := by
                dsimp only [tStar]; rw [wireKey_eq]
                rcases hs' with h1 | h1
                · rw [h1]; exact le_max_left _ _
                · rw [h1]; exact le_max_right _ _
              omega
            have hA_in : ∀ e ∈ A,
                ∃ i : Fin D.numIn, (D.src e = .input i ∨ D.tgt e = .input i) ∧
                  .input i ∈ Active := by
              intro e he
              rcases (Finset.mem_filter.mp he).2 with
                ⟨⟨i, hi⟩, ⟨o, ho⟩, _⟩ | ⟨⟨i, hi⟩, ⟨s, hs⟩, hlt⟩ | ⟨⟨o, ho⟩, _, hle, _⟩
              · refine ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_le_tStar i, ?_⟩⟩
                have hadj : D.signatureGraph.Adj (.input i) (.output o) :=
                  (D.signatureGraph_adj_iff _ _).mpr ⟨e, by
                    rcases hi with h1 | h1 <;> rcases ho with h2 | h2
                    · rw [h1] at h2; cases h2
                    · exact Or.inl ⟨h1, h2⟩
                    · exact Or.inr ⟨h2, h1⟩
                    · rw [h1] at h2; cases h2⟩
                exact (htStar_lt_out o).le.trans (val_le_intervalRight_of_adj hadj)
              · refine ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin_le_tStar i, ?_⟩⟩
                have hq_le : q < (ord e).1 := by omega
                have hkey_le : tStar ≤ wireKey D f e := hord eStar e (Fin.lt_def.mpr (by omega))
                have hadj : D.signatureGraph.Adj (.input i) (.spider s) :=
                  (D.signatureGraph_adj_iff _ _).mpr ⟨e, by
                    rcases hi with h1 | h1 <;> rcases hs with h2 | h2
                    · rw [h1] at h2; cases h2
                    · exact Or.inl ⟨h1, h2⟩
                    · exact Or.inr ⟨h2, h1⟩
                    · rw [h1] at h2; cases h2⟩
                have hkey_eq : wireKey D f e ≤ intervalRight D.signatureGraph f (.input i) := by
                  rw [wireKey_eq]
                  rcases hi with h1 | h1 <;> rcases hs with h2 | h2
                  · rw [h1] at h2; cases h2
                  · rw [h1, h2]
                    exact max_le (val_le_intervalRight _ _ _) (val_le_intervalRight_of_adj hadj)
                  · rw [h1, h2]
                    exact max_le (val_le_intervalRight_of_adj hadj) (val_le_intervalRight _ _ _)
                  · rw [h1] at h2; cases h2
                exact hkey_le.trans hkey_eq
              · exfalso
                have hgt : tStar < wireKey D f e := by
                  have hfo : (f (.output o)).1 ≤ wireKey D f e := by
                    rw [wireKey_eq]
                    rcases ho with h1 | h1
                    · rw [h1]; exact le_max_left _ _
                    · rw [h1]; exact le_max_right _ _
                  exact lt_of_lt_of_le (htStar_lt_out o) hfo
                have hord_gt : q < (ord e).1 := by
                  by_contra hle_ord
                  rcases lt_or_eq_of_le (not_lt.mp hle_ord) with hlt | heq
                  · exact not_le_of_gt hgt (hord e eStar (Fin.lt_def.mpr (by omega)))
                  · have : e = eStar := ord.injective (Fin.ext (by omega))
                    subst this; exact lt_irrefl _ hgt
                omega
            have hB_act : ∀ s ∈ B, .spider s ∈ Active := by
              intro s hs
              obtain ⟨⟨e₁, hsp₁, hle₁⟩, ⟨e₂, he₂⟩⟩ := (Finset.mem_filter.mp hs).2
              simp only [Active, Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · have hr_le : (ord e₁).1 ≤ q := by omega
                have hkey_le : wireKey D f e₁ ≤ tStar := by
                  rcases lt_or_eq_of_le hr_le with hlt | heq
                  · exact hord e₁ eStar (Fin.lt_def.mpr (by omega))
                  · have : e₁ = eStar := ord.injective (Fin.ext (by omega)); rw [this]
                have hfs : (f (.spider s)).1 ≤ wireKey D f e₁ := by
                  rw [wireKey_eq]
                  rcases hsp₁ with h1 | h1
                  · rw [h1]; exact le_max_left _ _
                  · rw [h1]; exact le_max_right _ _
                exact hfs.trans hkey_le
              · have hr_ge : q ≤ (ord e₂).1 := by
                  rcases he₂ with ⟨_, hgt⟩ | ⟨_, hgt⟩
                  · omega
                  · have := lt_of_lt_src_match hgt; omega
                have hkey_ge : tStar ≤ wireKey D f e₂ := by
                  rcases lt_or_eq_of_le hr_ge with hlt | heq
                  · exact hord eStar e₂ (Fin.lt_def.mpr (by omega))
                  · have : e₂ = eStar := ord.injective (Fin.ext (by omega)); rw [this]
                have hkey_le : wireKey D f e₂ ≤ intervalRight D.signatureGraph f (.spider s) := by
                  rw [wireKey_eq]
                  rcases he₂ with ⟨h1, _⟩ | ⟨h1, _⟩
                  · have hadj : D.signatureGraph.Adj (.spider s) (D.tgt e₂) :=
                      (D.signatureGraph_adj_iff _ _).mpr ⟨e₂, Or.inl ⟨h1, rfl⟩⟩
                    rw [h1]
                    exact max_le (val_le_intervalRight _ _ _) (val_le_intervalRight_of_adj hadj)
                  · have hadj : D.signatureGraph.Adj (.spider s) (D.src e₂) :=
                      (D.signatureGraph_adj_iff _ _).mpr ⟨e₂, Or.inr ⟨rfl, h1⟩⟩
                    rw [h1]
                    exact max_le (val_le_intervalRight_of_adj hadj) (val_le_intervalRight _ _ _)
                exact hkey_ge.trans hkey_le
            have hcard_sum : (A.disjSum B).card ≤ Active.card := by
              by_cases hne : (A.disjSum B).Nonempty
              · have hex_act : Active.Nonempty := by
                  obtain ⟨x, hx⟩ := hne
                  rcases x with e | s
                  · exact ⟨_, (Classical.choose_spec (hA_in e (Finset.inl_mem_disjSum.mp hx))).2⟩
                  · exact ⟨_, hB_act s (Finset.inr_mem_disjSum.mp hx)⟩
                obtain ⟨v₀, _⟩ := hex_act
                let fMap : (Fin D.numWires ⊕ Fin D.numSpiders) → D.Node := fun
                  | .inl e => if he : e ∈ A then .input (Classical.choose (hA_in e he)) else v₀
                  | .inr s => .spider s
                refine Finset.card_le_card_of_injOn fMap ?_ ?_
                · intro x hx
                  rcases x with e | s
                  · rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hx
                    simp only [fMap, hx, ↓reduceDIte, Finset.mem_coe]
                    exact (Classical.choose_spec (hA_in e hx)).2
                  · rw [Finset.mem_coe, Finset.inr_mem_disjSum] at hx
                    simp only [fMap, Finset.mem_coe]; exact hB_act s hx
                · intro x hx y hy heq
                  rcases x with e₁ | s₁ <;> rcases y with e₂ | s₂
                  · rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hx hy
                    simp only [fMap, hx, hy, ↓reduceDIte, ZXNode.input.injEq] at heq
                    have h1 := (Classical.choose_spec (hA_in e₁ hx)).1
                    have h2 := (Classical.choose_spec (hA_in e₂ hy)).1
                    rw [heq] at h1
                    obtain ⟨_, _, huniq⟩ := D.input_deg_one (Classical.choose (hA_in e₂ hy))
                    exact congrArg Sum.inl ((huniq e₁ h1).trans (huniq e₂ h2).symm)
                  · rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hx
                    simp only [fMap, hx, ↓reduceDIte] at heq; cases heq
                  · rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hy
                    simp only [fMap, hy, ↓reduceDIte] at heq; cases heq
                  · simp only [fMap, ZXNode.spider.injEq] at heq; exact congrArg Sum.inr heq
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
            rw [Finset.card_disjSum] at hcard_sum
            exact hcard_sum.trans (card_activeIntervals_le D.signatureGraph f tStar)
          have hnh_le := nonHorizontalCutCount_le_one D ord c
          rw [verticalCutCount_eq_horizontal_add_nonHorizontal]
          omega
  refine ⟨fun c ↦ (hcut_both c).1, ?_⟩
  rw [(unfuseLayout D ord).maxVerticalCut_le_iff]
  intro c _
  exact (hcut_both c).2

/-- Symmetric fixed-endbags path-decomposition cut bounds (`main.tex:588-597`): given a
path-decomposition `X : Fin m → Set D.Node` of width `≤ pd` with `I ⊆ X 0` and `O ⊆ X (m - 1)`,
sorting wires by a witnessing bag yields `horizontalCutCount ≤ pd + 1` and
`maxVerticalCut ≤ pd + 2` unconditionally. -/
theorem unfuseLayout_bounds_of_pathDecomp (D : ZXDiagram) {m pd : ℕ} {X : Fin m → Set D.Node}
    (hm : 0 < m) (hPD : D.signatureGraph.IsPathDecompositionOfWidthLe X pd)
    (hI : D.inputNodes ⊆ X ⟨0, hm⟩) (hO : D.outputNodes ⊆ X ⟨m - 1, by omega⟩) :
    ∃ ord : Fin D.numWires ≃ Fin D.numWires,
      (∀ c, horizontalCutCount D ord c ≤ pd + 1) ∧
      (unfuseLayout D ord).maxVerticalCut ≤ pd + 2 := by
  classical
  have hex_bag : ∀ e : Fin D.numWires, ∃ t : Fin m, D.src e ∈ X t ∧ D.tgt e ∈ X t := fun e ↦
    hPD.1.exists_bag_of_adj ((D.signatureGraph_adj_iff _ _).mpr ⟨e, Or.inl ⟨rfl, rfl⟩⟩)
  let bagOf : Fin D.numWires → Fin m := fun e ↦ Classical.choose (hex_bag e)
  have hbag_src : ∀ e, D.src e ∈ X (bagOf e) := fun e ↦ (Classical.choose_spec (hex_bag e)).1
  have hbag_tgt : ∀ e, D.tgt e ∈ X (bagOf e) := fun e ↦ (Classical.choose_spec (hex_bag e)).2
  obtain ⟨ord, hord⟩ := exists_monotone_wireOrder (fun e ↦ (bagOf e).1)
  have hhor : ∀ c, horizontalCutCount D ord c ≤ pd + 1 := by
    intro c
    let tStar : Fin m :=
      if hc0 : c = 0 then ⟨0, hm⟩
      else if hct : 2 * D.numWires < c then ⟨m - 1, by omega⟩
      else bagOf (ord.symm ⟨(c - 1) / 2, by omega⟩)
    refine (horizontalCutCount_le_card_active D ord c).trans ?_
    let A := Finset.univ.filter fun e : Fin D.numWires ↦
      ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
       (∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
       c < 2 * D.numWires + D.numSpiders + 1) ∨
      ((∃ i, D.src e = .input i ∨ D.tgt e = .input i) ∧
       (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
       c < 2 * (ord e).1 + 1) ∨
      ((∃ o, D.src e = .output o ∨ D.tgt e = .output o) ∧
       (∃ s, D.src e = .spider s ∨ D.tgt e = .spider s) ∧
       2 * (ord e).1 + 1 ≤ c ∧ c < 2 * D.numWires + D.numSpiders + 1)
    let B := Finset.univ.filter fun s : Fin D.numSpiders ↦
      (∃ e₁ : Fin D.numWires, (D.src e₁ = .spider s ∨ D.tgt e₁ = .spider s) ∧
        2 * (ord e₁).1 + 1 ≤ c) ∧
      (∃ e₂ : Fin D.numWires,
        (D.src e₂ = .spider s ∧ c < 2 * (ord e₂).1 + 1) ∨
        (D.tgt e₂ = .spider s ∧
          c < match D.src e₂ with
            | .spider _ => 2 * (ord e₂).1 + 2
            | _ => 2 * (ord e₂).1 + 1))
    let BagSet : Finset D.Node := Finset.univ.filter fun v ↦ v ∈ X tStar
    have hBag_card : BagSet.card ≤ pd + 1 := by
      have hsub : (BagSet : Set D.Node) ⊆ X tStar := fun v hv ↦ (Finset.mem_filter.mp hv).2
      have hnc := Set.ncard_le_ncard hsub (hPD.2 tStar).1
      rw [Set.ncard_coe_finset] at hnc
      exact hnc.trans (hPD.2 tStar).2
    have htStar_le_of_lt : ∀ e : Fin D.numWires, c < 2 * (ord e).1 + 1 → tStar ≤ bagOf e := by
      intro e hlt
      by_cases hc0 : c = 0
      · simp only [tStar, hc0, ↓reduceDIte]; exact Fin.le_def.mpr (Nat.zero_le _)
      · have hct : ¬ 2 * D.numWires < c := by have := (ord e).isLt; omega
        simp only [tStar, hc0, hct, ↓reduceDIte]
        have hq_lt : (c - 1) / 2 < (ord e).1 := by omega
        exact Fin.le_def.mpr (hord (ord.symm ⟨(c - 1) / 2, by omega⟩) e
          (Fin.lt_def.mpr (by simpa using hq_lt)))
    have hle_tStar_of_le : ∀ e : Fin D.numWires, 2 * (ord e).1 + 1 ≤ c → bagOf e ≤ tStar := by
      intro e hle
      have hc0 : c ≠ 0 := by omega
      by_cases hct : 2 * D.numWires < c
      · simp only [tStar, hc0, hct, ↓reduceDIte]
        exact Fin.le_def.mpr (Nat.le_sub_one_of_lt (bagOf e).isLt)
      · simp only [tStar, hc0, hct, ↓reduceDIte]
        have hq_ge : (ord e).1 ≤ (c - 1) / 2 := by omega
        rcases lt_or_eq_of_le hq_ge with hlt | heq
        · exact Fin.le_def.mpr (hord e (ord.symm ⟨(c - 1) / 2, by omega⟩)
            (Fin.lt_def.mpr (by simpa using hlt)))
        · have : e = ord.symm ⟨(c - 1) / 2, by omega⟩ :=
            ord.injective (Fin.ext (by simpa using heq))
          rw [this]
    have hA_node : ∀ e ∈ A, ∃ v : D.Node,
        ((∃ i, v = .input i) ∨ (∃ o, v = .output o)) ∧
        (D.src e = v ∨ D.tgt e = v) ∧ v ∈ BagSet := by
      intro e he
      rcases (Finset.mem_filter.mp he).2 with
        ⟨⟨i, hi⟩, ⟨o, ho⟩, _⟩ | ⟨⟨i, hi⟩, _, hlt⟩ | ⟨⟨o, ho⟩, _, hle, _⟩
      · rcases le_total tStar (bagOf e) with hle' | hge'
        · refine ⟨.input i, Or.inl ⟨i, rfl⟩, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hmem_e : .input i ∈ X (bagOf e) := by
            rcases hi with h | h
            · rw [← h]; exact hbag_src e
            · rw [← h]; exact hbag_tgt e
          exact hPD.1.inter_subset_of_le (Fin.le_def.mpr (Nat.zero_le _)) hle'
            ⟨hI ((D.mem_inputNodes_iff _).mpr ⟨i, rfl⟩), hmem_e⟩
        · refine ⟨.output o, Or.inr ⟨o, rfl⟩, ho, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
          have hmem_e : .output o ∈ X (bagOf e) := by
            rcases ho with h | h
            · rw [← h]; exact hbag_src e
            · rw [← h]; exact hbag_tgt e
          exact hPD.1.inter_subset_of_le hge' (Fin.le_def.mpr (Nat.le_sub_one_of_lt tStar.isLt))
            ⟨hmem_e, hO ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)⟩
      · refine ⟨.input i, Or.inl ⟨i, rfl⟩, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hmem_e : .input i ∈ X (bagOf e) := by
          rcases hi with h | h
          · rw [← h]; exact hbag_src e
          · rw [← h]; exact hbag_tgt e
        exact hPD.1.inter_subset_of_le (Fin.le_def.mpr (Nat.zero_le _)) (htStar_le_of_lt e hlt)
          ⟨hI ((D.mem_inputNodes_iff _).mpr ⟨i, rfl⟩), hmem_e⟩
      · refine ⟨.output o, Or.inr ⟨o, rfl⟩, ho, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hmem_e : .output o ∈ X (bagOf e) := by
          rcases ho with h | h
          · rw [← h]; exact hbag_src e
          · rw [← h]; exact hbag_tgt e
        exact hPD.1.inter_subset_of_le (hle_tStar_of_le e hle)
          (Fin.le_def.mpr (Nat.le_sub_one_of_lt tStar.isLt))
          ⟨hmem_e, hO ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩)⟩
    have hB_bag : ∀ s ∈ B, .spider s ∈ BagSet := by
      intro s hs
      obtain ⟨⟨e₁, hs₁, hle₁⟩, ⟨e₂, he₂⟩⟩ := (Finset.mem_filter.mp hs).2
      have hc0 : c ≠ 0 := by omega
      have hb₁ : bagOf e₁ ≤ tStar := hle_tStar_of_le e₁ hle₁
      have hct : ¬ 2 * D.numWires < c := by
        rcases he₂ with ⟨_, hgt⟩ | ⟨_, hgt⟩
        · have := (ord e₂).isLt; omega
        · have := (ord e₂).isLt; have := lt_of_lt_src_match hgt; omega
      have hq_le : (c - 1) / 2 ≤ (ord e₂).1 := by
        rcases he₂ with ⟨_, hgt⟩ | ⟨_, hgt⟩
        · omega
        · have := lt_of_lt_src_match hgt; omega
      have hb₂ : tStar ≤ bagOf e₂ := by
        simp only [tStar, hc0, hct, ↓reduceDIte]
        rcases lt_or_eq_of_le hq_le with hlt | heq
        · exact Fin.le_def.mpr (hord (ord.symm ⟨(c - 1) / 2, by omega⟩) e₂
            (Fin.lt_def.mpr (by simpa using hlt)))
        · have : e₂ = ord.symm ⟨(c - 1) / 2, by omega⟩ :=
            ord.injective (Fin.ext (by simpa using heq.symm))
          rw [this]
      have hm1 : .spider s ∈ X (bagOf e₁) := by
        rcases hs₁ with h | h
        · rw [← h]; exact hbag_src e₁
        · rw [← h]; exact hbag_tgt e₁
      have hm2 : .spider s ∈ X (bagOf e₂) := by
        rcases he₂ with ⟨h, _⟩ | ⟨h, _⟩
        · rw [← h]; exact hbag_src e₂
        · rw [← h]; exact hbag_tgt e₂
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPD.1.inter_subset_of_le hb₁ hb₂ ⟨hm1, hm2⟩⟩
    have hcard_sum : (A.disjSum B).card ≤ BagSet.card := by
      by_cases hne : (A.disjSum B).Nonempty
      · have hex : BagSet.Nonempty := by
          obtain ⟨x, hx⟩ := hne
          rcases x with e | s
          · exact ⟨_, (Classical.choose_spec (hA_node e (Finset.inl_mem_disjSum.mp hx))).2.2⟩
          · exact ⟨_, hB_bag s (Finset.inr_mem_disjSum.mp hx)⟩
        obtain ⟨v₀, _⟩ := hex
        let fMap : (Fin D.numWires ⊕ Fin D.numSpiders) → D.Node := fun
          | .inl e => if he : e ∈ A then Classical.choose (hA_node e he) else v₀
          | .inr s => .spider s
        refine Finset.card_le_card_of_injOn fMap ?_ ?_
        · intro x hx
          rcases x with e | s
          · rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hx
            simp only [fMap, hx, ↓reduceDIte, Finset.mem_coe]
            exact (Classical.choose_spec (hA_node e hx)).2.2
          · rw [Finset.mem_coe, Finset.inr_mem_disjSum] at hx
            simp only [fMap, Finset.mem_coe]; exact hB_bag s hx
        · intro x hx y hy heq
          rcases x with e₁ | s₁ <;> rcases y with e₂ | s₂
          · rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hx hy
            simp only [fMap, hx, hy, ↓reduceDIte] at heq
            have h1 := Classical.choose_spec (hA_node e₁ hx)
            have h2 := Classical.choose_spec (hA_node e₂ hy)
            rcases h2.1 with ⟨i, hi⟩ | ⟨o, ho⟩
            · have ha := h1.2.1; rw [heq, hi] at ha
              have hb := h2.2.1; rw [hi] at hb
              obtain ⟨_, _, huniq⟩ := D.input_deg_one i
              exact congrArg Sum.inl ((huniq e₁ ha).trans (huniq e₂ hb).symm)
            · have ha := h1.2.1; rw [heq, ho] at ha
              have hb := h2.2.1; rw [ho] at hb
              obtain ⟨_, _, huniq⟩ := D.output_deg_one o
              exact congrArg Sum.inl ((huniq e₁ ha).trans (huniq e₂ hb).symm)
          · exfalso
            rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hx
            simp only [fMap, hx, ↓reduceDIte] at heq
            rcases (Classical.choose_spec (hA_node e₁ hx)).1 with ⟨_, h⟩ | ⟨_, h⟩ <;>
              rw [heq] at h <;> cases h
          · exfalso
            rw [Finset.mem_coe, Finset.inl_mem_disjSum] at hy
            simp only [fMap, hy, ↓reduceDIte] at heq
            rcases (Classical.choose_spec (hA_node e₂ hy)).1 with ⟨_, h⟩ | ⟨_, h⟩ <;>
              rw [← heq] at h <;> cases h
          · simp only [fMap, ZXNode.spider.injEq] at heq; exact congrArg Sum.inr heq
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    rw [Finset.card_disjSum] at hcard_sum
    exact hcard_sum.trans hBag_card
  refine ⟨ord, hhor, ?_⟩
  rw [(unfuseLayout D ord).maxVerticalCut_le_iff]
  intro c _
  rw [verticalCutCount_eq_horizontal_add_nonHorizontal]
  have h1 := hhor c
  have h2 := nonHorizontalCutCount_le_one D ord c
  omega

/-- Optimal wire ordering chosen by Algorithm 1 from an optimal fixed-endbags ordering `f` of
`D.signatureGraph` (`main.tex:654-661`). -/
noncomputable def alg1WireOrder (D : ZXDiagram) : Fin D.numWires ≃ Fin D.numWires :=
  let f := Classical.choose (exists_fixedEndbagsPathwidth_eq (G := D.signatureGraph)
    D.disjoint_inputNodes_outputNodes)
  Classical.choose (exists_monotone_wireOrder (wireKey D f))

/-- Algorithm 1 (`\label{alg:zx_fixed_endbags_pathwidth}`, `main.tex:641-662`): returns the
unfused ZX-diagram `D'` constructed from an optimal fixed-endbags ordering of `G_D`. -/
noncomputable def zxOptimizeByPathwidth (D : ZXDiagram) : ZXDiagram :=
  unfuseDiagram D (alg1WireOrder D)

/-- The straight-wire 2D layout returned by Algorithm 1 (`main.tex:661`). -/
noncomputable def zxOptimizeByPathwidthLayout (D : ZXDiagram) :
    ZXLayout (zxOptimizeByPathwidth D) :=
  unfuseLayout D (alg1WireOrder D)

/-- Algorithm 1 always produces a diagram fusion-equivalent to `D`. -/
theorem zxOptimizeByPathwidth_equiv (D : ZXDiagram) :
    IsFusionEquiv (zxOptimizeByPathwidth D) D :=
  isFusionEquiv_unfuseDiagram D (alg1WireOrder D)

/-- Horizontal and vertical cut bounds for Algorithm 1 (`main.tex:680-697`):
every cut intersects at most `max (pw(D) + 1) |O|` horizontal wires and
`maxVerticalCut ≤ max (pw(D) + 2) |O|`. -/
theorem zxOptimizeByPathwidth_bounds (D : ZXDiagram) :
    (∀ c, horizontalCutCount D (alg1WireOrder D) c ≤ max (D.pathwidth + 1) D.numOut) ∧
    (zxOptimizeByPathwidthLayout D).maxVerticalCut ≤ max (D.pathwidth + 2) D.numOut := by
  have hf := Classical.choose_spec (exists_fixedEndbagsPathwidth_eq (G := D.signatureGraph)
    D.disjoint_inputNodes_outputNodes)
  have hord := Classical.choose_spec (exists_monotone_wireOrder (wireKey D
    (Classical.choose (exists_fixedEndbagsPathwidth_eq (G := D.signatureGraph)
      D.disjoint_inputNodes_outputNodes))))
  have hb := unfuseLayout_bounds_of_ordering D _ hf.1 (alg1WireOrder D) hord
  rw [ZXDiagram.pathwidth_eq, ← hf.2]
  exact hb

end AlgorithmOneBounds

/-! ### Theorem 5 (`main.tex:680-697`): General Bound, Repair, and Counterexample -/

section TheoremFive

/-- **Theorem 5 (General bound for arbitrary `|O|`, `main.tex:680-697`)**:
Algorithm 1 produces a fusion-equivalent ZX-diagram `D'` with a straight-wire 2D layout `L'`
whose maximum vertical cut is at most `max (pw(D) + 2) |O|`. -/
theorem pathwidth_upper_bound_general (D : ZXDiagram) :
    IsFusionEquiv (zxOptimizeByPathwidth D) D ∧
      (zxOptimizeByPathwidthLayout D).maxVerticalCut ≤ max (D.pathwidth + 2) D.numOut :=
  ⟨zxOptimizeByPathwidth_equiv D, (zxOptimizeByPathwidth_bounds D).2⟩

/-- **Theorem 5 (Symmetric path-decomposition bound, `main.tex:588-597, 680-697`)**:
For every ZX-diagram `D` (with arbitrary `|I|, |O|`), there exists a fusion-equivalent diagram
`D'` with a 2D layout `L'` satisfying `L'.maxVerticalCut ≤ D.pathDecompWidth + 2`. -/
theorem pathwidth_upper_bound_pathDecomp (D : ZXDiagram) :
    ∃ (D' : ZXDiagram) (L' : ZXLayout D'),
      IsFusionEquiv D' D ∧ L'.maxVerticalCut ≤ D.pathDecompWidth + 2 := by
  rw [ZXDiagram.pathDecompWidth_eq]
  obtain ⟨m, X, hm, hPD, hI, hO⟩ :=
    hasFixedEndbagsPathDecompLe_iff.mp
      ((fixedEndbagsPathDecompWidth_le_iff (G := D.signatureGraph) (U := D.inputNodes)
        (W := D.outputNodes)).mp le_rfl)
  obtain ⟨ord, _, hcut⟩ := unfuseLayout_bounds_of_pathDecomp D hm hPD hI hO
  exact ⟨unfuseDiagram D ord, unfuseLayout D ord, isFusionEquiv_unfuseDiagram D ord, hcut⟩

/-- **Theorem 5 (Sharp repair under `|O| ≤ pw(D) + 2`, `main.tex:680-697`)**:
Whenever `D.numOut ≤ D.pathwidth + 2`, Algorithm 1 produces a fusion-equivalent ZX-diagram `D'`
whose straight-wire layout intersects at most `D.pathwidth + 2` wires in every vertical cut. -/
theorem pathwidth_upper_bound (D : ZXDiagram) (hOut : D.numOut ≤ D.pathwidth + 2) :
    IsFusionEquiv (zxOptimizeByPathwidth D) D ∧
      (zxOptimizeByPathwidthLayout D).maxVerticalCut ≤ D.pathwidth + 2 := by
  refine ⟨zxOptimizeByPathwidth_equiv D, (zxOptimizeByPathwidth_bounds D).2.trans ?_⟩
  exact max_le le_rfl hOut

/-- **Theorem 5 (Balanced-boundary corollary)**:
Whenever `D.numOut ≤ D.numIn` (covering all unitary quantum circuits), we automatically have
`D.numOut ≤ D.pathwidth`, so Algorithm 1 unconditionally achieves `maxVerticalCut ≤ pw(D) + 2`. -/
theorem pathwidth_upper_bound_balanced (D : ZXDiagram) (hbal : D.numOut ≤ D.numIn) :
    IsFusionEquiv (zxOptimizeByPathwidth D) D ∧
      (zxOptimizeByPathwidthLayout D).maxVerticalCut ≤ D.pathwidth + 2 :=
  pathwidth_upper_bound D (hbal.trans ((numIn_le_pathwidth D).trans (by omega)))

/-- The 1-to-`k` Z-spider ZX-diagram (`1` input, `1` Z-spider of phase `0`, `k` outputs, `k + 1`
regular wires connecting the unique spider to the input and all `k` outputs). -/
def oneToKSpider (k : ℕ) : ZXDiagram where
  numIn := 1
  numSpiders := 1
  numOut := k
  numWires := k + 1
  color := fun _ ↦ .Z
  phase := fun _ ↦ 0
  wireKind := fun _ ↦ .regular
  src := fun e ↦ if e.1 = 0 then .input ⟨0, Nat.zero_lt_one⟩ else .spider ⟨0, Nat.zero_lt_one⟩
  tgt := fun e ↦
    if h : e.1 = 0 then .spider ⟨0, Nat.zero_lt_one⟩ else .output ⟨e.1 - 1, by omega⟩
  loopless := fun e ↦ by
    by_cases h : e.1 = 0 <;> simp [h]
  input_deg_one := fun i ↦ by
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim _ _
    subst hi
    refine ⟨⟨0, by omega⟩, Or.inl (by simp), fun e he ↦ ?_⟩
    by_cases h0 : e.1 = 0
    · exact Fin.ext h0
    · exfalso; simp only [h0, ↓reduceIte, ↓reduceDIte] at he
      rcases he with h | h <;> cases h
  output_deg_one := fun o ↦ by
    refine ⟨⟨o.1 + 1, by omega⟩, Or.inr (by simp), fun e he ↦ ?_⟩
    by_cases h0 : e.1 = 0
    · exfalso; simp only [h0, ↓reduceIte, ↓reduceDIte] at he
      rcases he with h | h <;> cases h
    · simp only [h0, ↓reduceIte, ↓reduceDIte] at he
      rcases he with h | h
      · cases h
      · have hval : e.1 - 1 = o.1 := congrArg Fin.val (ZXNode.output.inj h)
        exact Fin.ext (show e.1 = o.1 + 1 by omega)
  no_in_in := fun e _ _ ⟨h1, h2⟩ ↦ by
    by_cases h0 : e.1 = 0 <;> simp only [h0, ↓reduceIte, ↓reduceDIte] at h1 h2
    · cases h2
    · cases h1
  no_out_out := fun e _ _ ⟨h1, h2⟩ ↦ by
    by_cases h0 : e.1 = 0 <;> simp only [h0, ↓reduceIte, ↓reduceDIte] at h1 h2
    · cases h1
    · cases h1

/-- `oneToKSpider k` has `k` output wires. -/
theorem oneToKSpider_numOut (k : ℕ) : (oneToKSpider k).numOut = k := by rfl

/-- `oneToKSpider k` has only one spider, so it trivially has no adjacent same-color spiders. -/
theorem oneToKSpider_hasNoAdjacentSameColor (k : ℕ) :
    (oneToKSpider k).HasNoAdjacentSameColor := by
  rw [ZXDiagram.hasNoAdjacentSameColor_iff]
  intro e s₁ s₂ he _
  exfalso
  by_cases h0 : e.1 = 0 <;>
    simp only [oneToKSpider, h0, ↓reduceIte, ↓reduceDIte] at he
  · rcases he with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
  · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩ <;> cases h2

/-- For every `k`, the fixed-endbags pathwidth of `oneToKSpider k` equals `1`
(regardless of how large `k = |O|` is). -/
theorem oneToKSpider_pathwidth (k : ℕ) : (oneToKSpider k).pathwidth = 1 := by
  classical
  apply le_antisymm
  · rw [ZXDiagram.pathwidth_eq,
      fixedEndbagsPathwidth_le_iff (oneToKSpider k).disjoint_inputNodes_outputNodes]
    let D := oneToKSpider k
    let key : D.Node → ℕ := fun
      | .input _ => 0
      | .spider _ => 1
      | .output o => 2 + o.1
    have hkey_inj : Function.Injective key := by
      intro a b heq
      cases a <;> cases b <;> dsimp [key] at heq
      · rename_i i₁ i₂
        exact congrArg ZXNode.input (Fin.ext (by
          have h1 : i₁.1 < 1 := i₁.isLt; have h2 : i₂.1 < 1 := i₂.isLt; omega))
      · omega
      · omega
      · omega
      · rename_i s₁ s₂
        exact congrArg ZXNode.spider (Fin.ext (by
          have h1 : s₁.1 < 1 := s₁.isLt; have h2 : s₂.1 < 1 := s₂.isLt; omega))
      · omega
      · omega
      · omega
      · exact congrArg ZXNode.output (Fin.ext (by omega))
    obtain ⟨f, hf_mono⟩ := exists_vertexOrdering_monotone key
    have hf_lt : ∀ a b : D.Node, f a < f b ↔ key a < key b := by
      intro a b; constructor
      · intro hlt; by_contra hge
        rcases lt_or_eq_of_le (not_lt.mp hge) with hgt | heq
        · exact not_lt_of_gt hlt (hf_mono b a hgt)
        · exact lt_irrefl _ (hkey_inj heq ▸ hlt)
      · exact fun hlt ↦ hf_mono a b hlt
    have hf_le : ∀ a b : D.Node, f a ≤ f b ↔ key a ≤ key b := fun a b ↦ by
      rw [← not_lt, ← not_lt, hf_lt]
    refine ⟨f, isFixedEndbagsOrdering_iff.mpr ⟨?_, ?_, ?_⟩,
      pathwidthOfOrdering_le_iff.mpr fun v ↦ ?_⟩
    · intro u hu v hvI hvO
      obtain ⟨i, rfl⟩ := (D.mem_inputNodes_iff u).mp hu
      rw [hf_lt]; cases v with
      | input j => exact absurd ((D.mem_inputNodes_iff _).mpr ⟨j, rfl⟩) hvI
      | spider _ => dsimp [key]; omega
      | output o => exact absurd ((D.mem_outputNodes_iff _).mpr ⟨o, rfl⟩) hvO
    · intro v hvI hvO w hw
      obtain ⟨o, rfl⟩ := (D.mem_outputNodes_iff w).mp hw
      rw [hf_lt]; cases v with
      | input j => exact absurd ((D.mem_inputNodes_iff _).mpr ⟨j, rfl⟩) hvI
      | spider _ => dsimp [key]; omega
      | output o' => exact absurd ((D.mem_outputNodes_iff _).mpr ⟨o', rfl⟩) hvO
    · intro u hu w hw
      obtain ⟨i, rfl⟩ := (D.mem_inputNodes_iff u).mp hu
      obtain ⟨o, rfl⟩ := (D.mem_outputNodes_iff w).mp hw
      rw [hf_lt]; dsimp [key]; omega
    · rw [pathwidthAt_eq_card]
      have hsub : (Finset.univ.filter fun u : D.Node ↦
          f u ≤ f v ∧ ∃ w : D.Node, f v < f w ∧ D.signatureGraph.Adj u w) ⊆
          match v with
          | .input _ => {.input ⟨0, Nat.zero_lt_one⟩}
          | .spider _ => {.spider ⟨0, Nat.zero_lt_one⟩}
          | .output _ => {.spider ⟨0, Nat.zero_lt_one⟩} := by
        intro u hu
        obtain ⟨huv, w, hvw, hadj⟩ := (Finset.mem_filter.mp hu).2
        obtain ⟨e, he⟩ := (D.signatureGraph_adj_iff u w).mp hadj
        rw [hf_le] at huv; rw [hf_lt] at hvw
        cases v with
        | input _ =>
          cases u with
          | input i =>
            have h1 : i.1 < 1 := i.isLt
            simp only [Finset.mem_singleton, ZXNode.input.injEq]
            exact Fin.ext (show i.1 = 0 by omega)
          | spider _ => dsimp [key] at huv; omega
          | output _ => dsimp [key] at huv; omega
        | spider _ =>
          cases u with
          | input _ =>
            exfalso
            by_cases h0 : e.1 = 0 <;>
              simp only [D, oneToKSpider, h0, ↓reduceIte, ↓reduceDIte] at he
            · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
              · rw [← h2] at hvw; dsimp [key] at hvw; omega
              · cases h2
            · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
          | spider s =>
            have h1 : s.1 < 1 := s.isLt
            simp only [Finset.mem_singleton, ZXNode.spider.injEq]
            exact Fin.ext (show s.1 = 0 by omega)
          | output _ => dsimp [key] at huv; omega
        | output _ =>
          cases u with
          | input _ =>
            exfalso
            by_cases h0 : e.1 = 0 <;>
              simp only [D, oneToKSpider, h0, ↓reduceIte, ↓reduceDIte] at he
            · rcases he with ⟨_, h2⟩ | ⟨_, h2⟩
              · rw [← h2] at hvw; dsimp [key] at hvw; omega
              · cases h2
            · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
          | spider s =>
            have h1 : s.1 < 1 := s.isLt
            simp only [Finset.mem_singleton, ZXNode.spider.injEq]
            exact Fin.ext (show s.1 = 0 by omega)
          | output _ =>
            exfalso
            by_cases h0 : e.1 = 0 <;>
              simp only [D, oneToKSpider, h0, ↓reduceIte, ↓reduceDIte] at he
            · rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
              · cases h1
              · cases h2
            · rcases he with ⟨h1, _⟩ | ⟨h1, _⟩
              · cases h1
              · rw [← h1] at hvw; dsimp [key] at hvw; omega
      refine (Finset.card_le_card hsub).trans ?_
      cases v <;> simp
  · have h := numIn_le_pathwidth (oneToKSpider k)
    simpa [oneToKSpider] using h

/-- **Case-1 counterexample to unrestricted Theorem 5 (`main.tex:680-683`)**:
For the 1-to-4 Z-spider `D = oneToKSpider 4`, `D.HasNoAdjacentSameColor` holds and
`D.pathwidth = 1`, yet every 2D no-vertical-wire layout `L'` of every fusion-equivalent diagram
`D'` satisfies `L'.maxVerticalCut ≥ 4 > 3 = D.pathwidth + 2`. -/
theorem pathwidth_upper_bound_counterexample :
    ∃ D : ZXDiagram,
      D.HasNoAdjacentSameColor ∧
      D.pathwidth = 1 ∧
      ∀ (D' : ZXDiagram) (L' : ZXLayout D'), IsFusionEquiv D' D →
        D.pathwidth + 2 < L'.maxVerticalCut := by
  refine ⟨oneToKSpider 4, oneToKSpider_hasNoAdjacentSameColor 4,
    oneToKSpider_pathwidth 4, fun D' L' heq ↦ ?_⟩
  have hOut : D'.numOut = 4 := (isFusionEquiv_numIn_numOut heq).2
  have hge := numOut_le_maxVerticalCut L'
  rw [oneToKSpider_pathwidth 4]
  omega

end TheoremFive

end Papers.arxiv_2407_10171
