module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Frei, Matthias Gehnen, Dennis Komm,
   Rastislav Královič, Richard Královič, Peter Rossmanith, Moritz Stocker, "Tree Coloring:
   Random Order and Predictions", arXiv:2405.18151, https://arxiv.org/abs/2405.18151. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2405_18151.Defs

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2405_18151.AnalyticBounds
import Papers.arxiv_2405_18151.BipartitePredictions
import Papers.arxiv_2405_18151.RandomOrder
import Papers.arxiv_2405_18151.TreePredictionsLower
import Papers.arxiv_2405_18151.TreePredictionsUpper

/-!
# Online Tree Coloring with Predictions in the Random-Order Model (`ParityFirstFit`)

Formalization of Section 4 (`sec:predrandom`) of *Tree Coloring: Random Order and Predictions*
(`arXiv:2405.18151`), together with concrete algorithm embeddings (`adviceFirstFitAlg`,
`adviceCBipAlg`) witnessing consistency and non-vacuity of the main results.

## Main results

- `parityFirstFit_zero_errors_optimal`: with error-free predictions, `ParityFirstFit` colors every
  tree optimally.
- `lemma_parityFirstFit_errors_to_colors` (Lemma `lmErrorsToColors`, `main.tex:649-652`): if
  `ParityFirstFit` assigns color `≥ ℓ` to `v`, there is an arrival-increasing path ending at `v`
  containing at least `⌊(ℓ - 1) / 4⌋` vertices with incorrect predictions.
- `lemma_parityFirstFit_prob_ge` (Lemma `lem3`, `main.tex:669-672`): for any `ℓ ≥ 7` and `k`
  prediction errors, `Prob[∃ v, c(v) ≥ ℓ] ≤ k ^ 2 / ⌊(ℓ - 3) / 4⌋!`.
- `theorem_parityFirstFit_expected_colors` (Theorem, `main.tex:700-705`): for any tree with
  `k ≥ 3` prediction errors and `c ≥ 2e / (e - log₂ e)`, the expected number of colors used by
  `ParityFirstFit` is at most `4 * c * (log₂ k / log₂ log₂ k) + 71`.
- `parityFirstFit_numColors_le_four_mul_errors_add_four`: deterministic small-`k` bound
  `numColors ≤ 4 * k + 4` for all `k ≥ 0`.
- `adviceFirstFitAlg_isConsistentOnTrees` and `adviceCBipAlg_isConsistentOnBipartite`: concrete
  consistency witnesses showing the algorithm classes in Sections 3.1.2 and 3.2.2 are inhabited.
-/

public section

namespace Papers.arxiv_2405_18151

open Finset Real

/-! ### Consistency of `ParityFirstFit` with Zero Errors -/

/-- With error-free predictions `pStar`, `ParityFirstFit` assigns `adviceColor (pStar v)` to every
vertex `v`. -/
theorem parityFirstFitColor_eq_adviceColor_of_zero_errors {V : Type*} [Fintype V]
    {G : SimpleGraph V} (pStar : G.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V)
    {p : V → Fin 2} (hzero : errorCount p pStar = 0) (v : V) :
    parityFirstFitColor G σ p v = adviceColor (pStar v) := by
  have hp_eq : ∀ u : V, p u = pStar u := by
    intro u
    by_contra hne
    have hmem : u ∈ Finset.univ.filter (fun x : V => p x ≠ pStar x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
    have hpos : 0 < errorCount p pStar := by
      rw [errorCount_eq]
      exact Finset.card_pos.mpr ⟨u, hmem⟩
    omega
  suffices h : ∀ (k : ℕ) (i : Fin (Fintype.card V)), i.val = k →
      parityFirstFitColor G σ p (σ i) = adviceColor (pStar (σ i)) by
    simpa [σ.apply_symm_apply] using h (σ.symm v).val (σ.symm v) rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i hik
    rw [parityFirstFitColor_eq, hp_eq (σ i)]
    refine mexParity_eq_adviceColor_of_not_mem ?_
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu_nbr, hu_col⟩
    rw [mem_earlierNeighbors] at hu_nbr
    have hlt : (σ.symm u).val < k := by rw [← hik]; exact hu_nbr.1
    have hih := ih (σ.symm u).val hlt (σ.symm u) rfl
    rw [σ.apply_symm_apply] at hih
    rw [hih] at hu_col
    exact pStar.valid hu_nbr.2 (adviceColor_injective hu_col)

/-- With error-free predictions, `ParityFirstFit` colors every tree optimally (achieving
`T.chromaticNumber`). -/
theorem parityFirstFit_zero_errors_optimal {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (pStar : T.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V)
    {p : V → Fin 2} (hzero : errorCount p pStar = 0) :
    (numColors (parityFirstFitColor T σ p) : ℕ∞) = T.chromaticNumber := by
  classical
  have hfn : parityFirstFitColor T σ p = fun v => adviceColor (pStar v) :=
    funext (parityFirstFitColor_eq_adviceColor_of_zero_errors pStar σ hzero)
  have hcard : numColors (parityFirstFitColor T σ p) = (Finset.univ.image pStar).card := by
    rw [numColors_eq, hfn]
    change (Finset.univ.image (adviceColor ∘ pStar)).card = (Finset.univ.image pStar).card
    rw [← Finset.image_image]
    exact Finset.card_image_of_injective _ adviceColor_injective
  rw [hcard]
  exact tree_coloring_two_optimal hT pStar

/-! ### Lemma `lmErrorsToColors` (`main.tex:649-652`) -/

/-- Lemma `lmErrorsToColors` (`main.tex:649-652`): if `ParityFirstFit` assigns color at least `ℓ`
to vertex `v`, then there exists an arrival-increasing path ending at `v` containing at least
`(ℓ - 1) / 4` vertices whose predictions disagree with `pStar`. -/
theorem lemma_parityFirstFit_errors_to_colors {V : Type*} [Fintype V] (T : SimpleGraph V)
    (pStar : T.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V) (p : V → Fin 2) :
    ∀ (ℓ : ℕ) (v : V), ℓ ≤ parityFirstFitColor T σ p v →
      ∃ (w : V) (q : T.Walk w v),
        q.IsPath ∧
        q.support.Pairwise (fun x y => σ.symm x < σ.symm y) ∧
        (ℓ - 1) / 4 ≤ q.support.countP (fun u => decide (p u ≠ pStar u)) := by
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | _ ℓ ih =>
    intro v hℓ
    by_cases h5 : 5 ≤ ℓ
    · set c := parityFirstFitColor T σ p v with hc_def
      have hc5 : 5 ≤ c := h5.trans hℓ
      have hc_eq : c = mexParity (p v)
          ((earlierNeighbors T σ (σ.symm v)).image (parityFirstFitColor T σ p)) := by
        simpa [hc_def, σ.apply_symm_apply] using parityFirstFitColor_eq T σ p (σ.symm v)
      have hc_mod : c % 2 = (p v).val := parityFirstFitColor_mod_two T σ p v
      have hm1 : c - 2 ∈
          (earlierNeighbors T σ (σ.symm v)).image (parityFirstFitColor T σ p) :=
        mem_of_lt_mexParity (b := p v) (by omega) (by omega) (by rw [← hc_eq]; omega)
      rcases Finset.mem_image.mp hm1 with ⟨v', hv'_nbr, hv'_col⟩
      rw [mem_earlierNeighbors, σ.apply_symm_apply] at hv'_nbr
      have hpv'_eq : p v' = p v := by
        have h1 : (p v').val = (c - 2) % 2 := by
          rw [← parityFirstFitColor_mod_two T σ p v', hv'_col]
        exact Fin.ext (by omega)
      have herr_pair : p v ≠ pStar v ∨ p v' ≠ pStar v' := by
        by_contra hnot
        push Not at hnot
        have hbad : pStar v' = pStar v := by rw [← hnot.2, ← hnot.1, hpv'_eq]
        exact pStar.valid hv'_nbr.2 hbad
      have hv'_eq : parityFirstFitColor T σ p v' = mexParity (p v')
          ((earlierNeighbors T σ (σ.symm v')).image (parityFirstFitColor T σ p)) := by
        simpa [σ.apply_symm_apply] using parityFirstFitColor_eq T σ p (σ.symm v')
      have hm2 : c - 4 ∈
          (earlierNeighbors T σ (σ.symm v')).image (parityFirstFitColor T σ p) := by
        refine mem_of_lt_mexParity (b := p v') (by omega) ?_ ?_
        · rw [hpv'_eq]; omega
        · rw [← hv'_eq, hv'_col]; omega
      rcases Finset.mem_image.mp hm2 with ⟨v'', hv''_nbr, hv''_col⟩
      rw [mem_earlierNeighbors, σ.apply_symm_apply] at hv''_nbr
      obtain ⟨w, q₀, _, hq₀_pw, hq₀_cnt⟩ :=
        ih (ℓ - 4) (by omega) v'' (by rw [hv''_col]; omega)
      let q₁ : T.Walk w v' := q₀.concat hv''_nbr.2
      have hq₁_pw : q₁.support.Pairwise (fun x y => σ.symm x < σ.symm y) :=
        arrival_pairwise_concat hq₀_pw hv''_nbr.2 hv''_nbr.1
      let q : T.Walk w v := q₁.concat hv'_nbr.2
      have hq_pw : q.support.Pairwise (fun x y => σ.symm x < σ.symm y) :=
        arrival_pairwise_concat hq₁_pw hv'_nbr.2 hv'_nbr.1
      refine ⟨w, q, isPath_of_arrival_pairwise hq_pw, hq_pw, ?_⟩
      have hsupp : q.support = q₀.support ++ [v'] ++ [v] := by
        simp [q, q₁, SimpleGraph.Walk.support_concat]
      rw [hsupp, List.countP_append, List.countP_append, List.countP_singleton,
        List.countP_singleton]
      have hpair_ge : 1 ≤ (if decide (p v' ≠ pStar v') then 1 else 0) +
          (if decide (p v ≠ pStar v) then 1 else 0) := by
        rcases herr_pair with hv_err | hv'_err
        · simp [hv_err]
        · simp [hv'_err]
      omega
    · refine ⟨v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp, ?_⟩
      have hzero : (ℓ - 1) / 4 = 0 := by omega
      rw [hzero]
      exact Nat.zero_le _

/-- Deterministic small-`k` bound: for any number of errors `k`, `ParityFirstFit` uses at most
`4 * k + 4` colors under every arrival ordering. -/
theorem parityFirstFit_numColors_le_four_mul_errors_add_four {V : Type*} [Fintype V]
    (T : SimpleGraph V) (pStar : T.Coloring (Fin 2)) (σ : Fin (Fintype.card V) ≃ V)
    (p : V → Fin 2) :
    numColors (parityFirstFitColor T σ p) ≤ 4 * errorCount p pStar + 4 := by
  classical
  by_contra hgt
  have hge : 4 * errorCount p pStar + 5 ≤ numColors (parityFirstFitColor T σ p) := by omega
  obtain ⟨v, hv⟩ := exists_color_ge_of_numColors_ge (one_le_parityFirstFitColor T σ p)
    (by omega : 1 ≤ 4 * errorCount p pStar + 5) hge
  obtain ⟨w, q, hq_path, _, hq_cnt⟩ :=
    lemma_parityFirstFit_errors_to_colors T pStar σ p (4 * errorCount p pStar + 5) v hv
  have hcnt_le : q.support.countP (fun u => decide (p u ≠ pStar u)) ≤ errorCount p pStar := by
    rw [errorCount_eq]
    have hnd : (q.support.filter (fun u => decide (p u ≠ pStar u))).Nodup :=
      ((SimpleGraph.Walk.isPath_def _).mp hq_path).filter _
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnd]
    refine Finset.card_le_card fun u hu => ?_
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu.2⟩
  omega

/-! ### Lemma `lem3` (`main.tex:669-672`): Tail Probability Bound for `ParityFirstFit` -/

/-- Shortening an arrival-increasing walk from the front to its first erroneous vertex preserves
its error count and guarantees the starting vertex has an incorrect prediction. -/
private theorem shorten_path_to_first_error {V : Type*} [Fintype V] {T : SimpleGraph V}
    {pStar : T.Coloring (Fin 2)} {σ : Fin (Fintype.card V) ≃ V} {p : V → Fin 2}
    {w v : V} (q : T.Walk w v)
    (hpw : q.support.Pairwise (fun x y => σ.symm x < σ.symm y))
    (hcnt : 1 ≤ q.support.countP (fun u => decide (p u ≠ pStar u))) :
    ∃ (w₁ : V) (q₁ : T.Walk w₁ v),
      p w₁ ≠ pStar w₁ ∧
      q₁.IsPath ∧
      q₁.support.Pairwise (fun x y => σ.symm x < σ.symm y) ∧
      q.support.countP (fun u => decide (p u ≠ pStar u)) ≤ q₁.support.length := by
  induction q with
  | @nil a =>
    simp only [SimpleGraph.Walk.support_nil, List.countP_singleton] at hcnt
    have hv_err : p a ≠ pStar a := by
      by_contra h
      simp [h] at hcnt
    refine ⟨a, SimpleGraph.Walk.nil, hv_err, SimpleGraph.Walk.IsPath.nil, by simp, ?_⟩
    simp [hv_err]
  | @cons x y z hadj rest ih =>
    by_cases hx : p x ≠ pStar x
    · exact ⟨x, SimpleGraph.Walk.cons hadj rest, hx, isPath_of_arrival_pairwise hpw, hpw,
        List.countP_le_length⟩
    · have hpw_rest : rest.support.Pairwise (fun a b => σ.symm a < σ.symm b) := by
        rw [SimpleGraph.Walk.support_cons, List.pairwise_cons] at hpw
        exact hpw.2
      have hcnt_eq : (SimpleGraph.Walk.cons hadj rest).support.countP
            (fun u => decide (p u ≠ pStar u)) =
          rest.support.countP (fun u => decide (p u ≠ pStar u)) := by
        simp [SimpleGraph.Walk.support_cons, hx]
      rw [hcnt_eq] at hcnt ⊢
      exact ih hpw_rest hcnt

/-- Single-vertex tail bound from the proof of Lemma `lem3` (`main.tex:675-689`): for any tree
`T`, vertex `v`, and color `ℓ ≥ 5`, `Prob[c(v) ≥ ℓ] ≤ k / ⌊(ℓ - 1) / 4⌋!`. -/
theorem prob_parityFirstFit_vertex_ge {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (pStar : T.Coloring (Fin 2)) (p : V → Fin 2) (v : V)
    {ℓ : ℕ} (hℓ : 5 ≤ ℓ) :
    randomOrderProb (fun σ => ℓ ≤ parityFirstFitColor T σ p v) ≤
      (errorCount p pStar : ℝ) / ((((ℓ - 1) / 4).factorial) : ℝ) := by
  classical
  let errSet : Finset V := Finset.univ.filter (fun u => p u ≠ pStar u)
  let r : ℕ := (ℓ - 1) / 4
  have hr1 : 1 ≤ r := by omega
  let pathOf (w : V) : T.Walk w v := Classical.choose (hT.existsUnique_path w v)
  have hpath_isPath : ∀ w : V, (pathOf w).IsPath :=
    fun w => (Classical.choose_spec (hT.existsUnique_path w v)).1
  have hpath_uniq : ∀ (w : V) (q : T.Walk w v), q.IsPath → q = pathOf w :=
    fun w q hq => (Classical.choose_spec (hT.existsUnique_path w v)).2 q hq
  let E (w : V) (σ : Fin (Fintype.card V) ≃ V) : Prop :=
    r ≤ (pathOf w).support.length ∧
      (pathOf w).support.Pairwise (fun x y => σ.symm x < σ.symm y)
  have hsub : ∀ σ, ℓ ≤ parityFirstFitColor T σ p v → ∃ w ∈ errSet, E w σ := by
    intro σ hσ
    obtain ⟨w, q, _, hpw, hcnt⟩ := lemma_parityFirstFit_errors_to_colors T pStar σ p ℓ v hσ
    obtain ⟨w₁, q₁, hw₁_err, hq₁_path, hq₁_pw, hq₁_len⟩ :=
      shorten_path_to_first_error q hpw (hr1.trans hcnt)
    have hq₁_eq : q₁ = pathOf w₁ := hpath_uniq w₁ q₁ hq₁_path
    subst hq₁_eq
    exact ⟨w₁, Finset.mem_filter.mpr ⟨Finset.mem_univ w₁, hw₁_err⟩, hcnt.trans hq₁_len, hq₁_pw⟩
  have hbound : ∀ w : V, randomOrderProb (E w) ≤ 1 / (r.factorial : ℝ) := by
    intro w
    by_cases hlen : r ≤ (pathOf w).support.length
    · have hprob_le : randomOrderProb (E w) ≤
          randomOrderProb (fun σ => (pathOf w).support.Pairwise (fun x y => σ.symm x < σ.symm y)) :=
        randomOrderProb_mono fun _ h => h.2
      rw [randomOrderProb_list_increasing (pathOf w).support
        ((SimpleGraph.Walk.isPath_def _).mp (hpath_isPath w))] at hprob_le
      refine hprob_le.trans ?_
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos r))
        (by exact_mod_cast Nat.factorial_le hlen)
    · have hfalse : ∀ σ, ¬ E w σ := fun _ h => hlen h.1
      rw [randomOrderProb_eq_zero hfalse]
      positivity
  calc randomOrderProb (fun σ => ℓ ≤ parityFirstFitColor T σ p v)
      ≤ randomOrderProb (fun σ => ∃ w ∈ errSet, E w σ) := randomOrderProb_mono hsub
    _ ≤ ∑ w ∈ errSet, randomOrderProb (E w) := randomOrderProb_union_bound errSet E
    _ ≤ ∑ _w ∈ errSet, (1 / (r.factorial : ℝ)) := Finset.sum_le_sum fun w _ => hbound w
    _ = (errorCount p pStar : ℝ) / (r.factorial : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, errorCount_eq]

/-- Lemma `lem3` (`main.tex:669-672`): for any tree `T`, color `ℓ ≥ 7`, and `k = errorCount p pStar`
incorrect predictions, `Prob[∃ v, c(v) ≥ ℓ] ≤ k ^ 2 / ⌊(ℓ - 3) / 4⌋!`. -/
theorem lemma_parityFirstFit_prob_ge {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (pStar : T.Coloring (Fin 2)) (p : V → Fin 2)
    {ℓ : ℕ} (hℓ : 7 ≤ ℓ) :
    randomOrderProb (fun σ => ∃ v : V, ℓ ≤ parityFirstFitColor T σ p v) ≤
      ((errorCount p pStar : ℝ) ^ 2) / ((((ℓ - 3) / 4).factorial) : ℝ) := by
  classical
  let errSet : Finset V := Finset.univ.filter (fun u => p u ≠ pStar u)
  have hsub : ∀ σ, (∃ v : V, ℓ ≤ parityFirstFitColor T σ p v) →
      ∃ u ∈ errSet, ℓ - 2 ≤ parityFirstFitColor T σ p u := by
    rintro σ ⟨v, hv⟩
    set c := parityFirstFitColor T σ p v with hc_def
    have hc7 : 7 ≤ c := hℓ.trans hv
    have hc_eq : c = mexParity (p v)
        ((earlierNeighbors T σ (σ.symm v)).image (parityFirstFitColor T σ p)) := by
      simpa [hc_def, σ.apply_symm_apply] using parityFirstFitColor_eq T σ p (σ.symm v)
    have hc_mod : c % 2 = (p v).val := parityFirstFitColor_mod_two T σ p v
    have hm1 : c - 2 ∈
        (earlierNeighbors T σ (σ.symm v)).image (parityFirstFitColor T σ p) :=
      mem_of_lt_mexParity (b := p v) (by omega) (by omega) (by rw [← hc_eq]; omega)
    rcases Finset.mem_image.mp hm1 with ⟨v', hv'_nbr, hv'_col⟩
    rw [mem_earlierNeighbors, σ.apply_symm_apply] at hv'_nbr
    have hpv'_eq : p v' = p v := by
      have h1 : (p v').val = (c - 2) % 2 := by
        rw [← parityFirstFitColor_mod_two T σ p v', hv'_col]
      exact Fin.ext (by omega)
    by_cases hv_err : p v ≠ pStar v
    · exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_err⟩, by omega⟩
    · have hv'_err : p v' ≠ pStar v' := by
        intro heq
        push Not at hv_err
        have hbad : pStar v' = pStar v := by rw [← heq, ← hv_err, hpv'_eq]
        exact pStar.valid hv'_nbr.2 hbad
      exact ⟨v', Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'_err⟩, by rw [hv'_col]; omega⟩
  have hdiv : (ℓ - 2 - 1) / 4 = (ℓ - 3) / 4 := by omega
  calc randomOrderProb (fun σ => ∃ v : V, ℓ ≤ parityFirstFitColor T σ p v)
      ≤ randomOrderProb (fun σ => ∃ u ∈ errSet, ℓ - 2 ≤ parityFirstFitColor T σ p u) :=
        randomOrderProb_mono hsub
    _ ≤ ∑ u ∈ errSet, randomOrderProb (fun σ => ℓ - 2 ≤ parityFirstFitColor T σ p u) :=
        randomOrderProb_union_bound errSet (fun u σ => ℓ - 2 ≤ parityFirstFitColor T σ p u)
    _ ≤ ∑ _u ∈ errSet, ((errorCount p pStar : ℝ) / ((((ℓ - 2 - 1) / 4).factorial) : ℝ)) :=
        Finset.sum_le_sum fun u _ => prob_parityFirstFit_vertex_ge hT pStar p u (by omega)
    _ = ((errorCount p pStar : ℝ) ^ 2) / ((((ℓ - 3) / 4).factorial) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, errorCount_eq, hdiv, mul_div_assoc', sq]

/-! ### Main Theorem (`main.tex:700-705`): Expected Colors of `ParityFirstFit` -/

/-- Main Theorem of Section 4 (`main.tex:700-705`): for any tree `T`, 2-coloring `pStar`,
prediction `p` with `k = errorCount p pStar ≥ 3` errors, and constant
`c ≥ 2e / (e - log₂ e)`, the expected number of colors used by `ParityFirstFit` in the
random-order model is at most `4 * c * (log₂ k / log₂ log₂ k) + 71`. -/
theorem theorem_parityFirstFit_expected_colors {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (pStar : T.Coloring (Fin 2)) (p : V → Fin 2)
    (hk : 3 ≤ errorCount p pStar) {c : ℝ}
    (hc : 2 * Real.exp 1 / (Real.exp 1 - Real.logb 2 (Real.exp 1)) ≤ c) :
    randomOrderExpect (fun σ => numColors (parityFirstFitColor T σ p)) ≤
      4 * c * (Real.logb 2 (errorCount p pStar : ℝ) /
        Real.logb 2 (Real.logb 2 (errorCount p pStar : ℝ))) + 71 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  let n := Fintype.card V
  let k := errorCount p pStar
  let X : (Fin n ≃ V) → ℕ := fun σ => numColors (parityFirstFitColor T σ p)
  let B : ℝ := c * (Real.logb 2 (k : ℝ) / Real.logb 2 (Real.logb 2 (k : ℝ)))
  let A : ℝ := 4 * B
  let s : ℕ := Nat.ceil (A + 10)
  have hc_exp : Real.exp 1 ≤ c := exp_le_threshold_const.trans hc
  have hc_pos : (0 : ℝ) < c := lt_of_lt_of_le (Real.exp_pos 1) hc_exp
  have hlogk_pos : 0 < Real.logb 2 (k : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < k))
  have hloglogk_pos : 0 < Real.logb 2 (Real.logb 2 (k : ℝ)) := logb_two_logb_two_pos hk
  have hB_pos : 0 < B := by positivity
  have hA_pos : 0 < A := by positivity
  have hs_ge_real : A + 10 ≤ (s : ℝ) := Nat.le_ceil (A + 10)
  have hs_ge11 : 11 ≤ s := by
    have h10 : (10 : ℝ) < (s : ℝ) := by linarith
    have : 10 < s := by exact_mod_cast h10
    omega
  let m : ℕ := (s - 2) / 4
  have hm_ge2 : 2 ≤ m := by omega
  have hm1_ge1 : 1 ≤ m - 1 := by omega
  have hm1_ge_B : B ≤ ((m - 1 : ℕ) : ℝ) := by
    have hnat : s - 6 ≤ 4 * (m - 1) + 3 := by omega
    have hreal : (s : ℝ) - 6 ≤ 4 * ((m - 1 : ℕ) : ℝ) + 3 := by
      have hcast : ((s - 6 : ℕ) : ℝ) ≤ ((4 * (m - 1) + 3 : ℕ) : ℝ) := Nat.cast_le.mpr hnat
      rw [Nat.cast_sub (by omega : 6 ≤ s)] at hcast
      push_cast at hcast
      exact hcast
    linarith
  have hX_mem : ∀ σ, X σ ∈ Finset.Icc 1 n := fun σ =>
    Finset.mem_Icc.mpr ⟨one_le_numColors _, numColors_le_card _⟩
  rw [randomOrderExpect_eq_sum_prob X (Finset.Icc 1 n) hX_mem]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun ℓ => ℓ ≤ s)]
  -- Part 1: ∑_{1 ≤ ℓ ≤ s} ℓ * Prob[X = ℓ] ≤ s
  have hpart1 :
      ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ℓ ≤ s),
        (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ) ≤ (s : ℝ) := by
    calc ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ℓ ≤ s),
            (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ)
        ≤ ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ℓ ≤ s),
            (s : ℝ) * randomOrderProb (fun σ => X σ = ℓ) := by
          refine Finset.sum_le_sum fun ℓ hℓ => ?_
          have hle : (ℓ : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hℓ).2
          exact mul_le_mul_of_nonneg_right hle (randomOrderProb_nonneg _)
      _ = (s : ℝ) * ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ℓ ≤ s),
            randomOrderProb (fun σ => X σ = ℓ) := by rw [Finset.mul_sum]
      _ ≤ (s : ℝ) * ∑ ℓ ∈ Finset.Icc 1 n, randomOrderProb (fun σ => X σ = ℓ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg s)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => randomOrderProb_nonneg _
      _ = (s : ℝ) := by
          rw [sum_randomOrderProb_eq_one X (Finset.Icc 1 n) hX_mem, mul_one]
  -- Part 2: ∑_{s < ℓ ≤ n} ℓ * Prob[X = ℓ] ≤ 60 * k^2 / (m - 1)! ≤ 60
  have hpart2 :
      ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
        (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ) ≤ 60 := by
    let f : ℕ → ℝ := fun ℓ => (ℓ : ℝ) / ((((ℓ - 3) / 4).factorial) : ℝ)
    have hterm : ∀ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
        (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ) ≤ ((k : ℝ) ^ 2) * f ℓ := by
      intro ℓ hℓ
      have hℓ_gt : s < ℓ := Nat.lt_of_not_ge (Finset.mem_filter.mp hℓ).2
      have hprob_le : randomOrderProb (fun σ => X σ = ℓ) ≤
          ((k : ℝ) ^ 2) / ((((ℓ - 3) / 4).factorial) : ℝ) := by
        have hmono : randomOrderProb (fun σ => X σ = ℓ) ≤
            randomOrderProb (fun σ => ∃ v : V, ℓ ≤ parityFirstFitColor T σ p v) := by
          refine randomOrderProb_mono fun σ hσ => ?_
          exact exists_color_ge_of_numColors_ge (one_le_parityFirstFitColor T σ p)
            (by omega : 1 ≤ ℓ) (le_of_eq hσ.symm)
        exact hmono.trans (lemma_parityFirstFit_prob_ge hT pStar p (by omega : 7 ≤ ℓ))
      calc (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ)
          ≤ (ℓ : ℝ) * (((k : ℝ) ^ 2) / ((((ℓ - 3) / 4).factorial) : ℝ)) :=
            mul_le_mul_of_nonneg_left hprob_le (Nat.cast_nonneg ℓ)
        _ = ((k : ℝ) ^ 2) * f ℓ := by dsimp [f]; ring
    let blk : ℕ → Finset ℕ := fun i => {4 * i + 3, 4 * i + 4, 4 * i + 5, 4 * i + 6}
    have hsub_blk : (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s) ⊆
        (Finset.Ico m (n + 1)).biUnion blk := by
      intro ℓ hℓ
      have hℓ_le : ℓ ≤ n := (Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1).2
      have hℓ_gt : s < ℓ := Nat.lt_of_not_ge (Finset.mem_filter.mp hℓ).2
      refine Finset.mem_biUnion.mpr ⟨(ℓ - 3) / 4, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
      simp only [blk, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hblk_sum : ∀ i ∈ Finset.Ico m (n + 1),
        ∑ ℓ ∈ blk i, f ℓ =
          16 * (1 / ((i - 1).factorial : ℝ)) + 18 * (1 / (i.factorial : ℝ)) := by
      intro i hi
      have hi_ge : 2 ≤ i := hm_ge2.trans (Finset.mem_Ico.mp hi).1
      have h43 : (4 * i + 3 - 3) / 4 = i := by omega
      have h44 : (4 * i + 4 - 3) / 4 = i := by omega
      have h45 : (4 * i + 5 - 3) / 4 = i := by omega
      have h46 : (4 * i + 6 - 3) / 4 = i := by omega
      have hsum4 : ∑ ℓ ∈ blk i, f ℓ =
          f (4 * i + 3) + f (4 * i + 4) + f (4 * i + 5) + f (4 * i + 6) := by
        simp only [blk]
        rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
          Finset.sum_insert (by simp), Finset.sum_singleton]
        ring
      rw [hsum4]
      dsimp only [f]
      rw [h43, h44, h45, h46]
      have hfac : (i.factorial : ℝ) = (i : ℝ) * ((i - 1).factorial : ℝ) := by
        cases i with
        | zero => omega
        | succ j => simp [Nat.factorial_succ]
      have hi_ne : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfac_ne : ((i - 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      rw [hfac]
      field_simp
      ring
    have hsum_f : ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s), f ℓ ≤
        60 / (((m - 1).factorial) : ℝ) := by
      have hstep1 : ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s), f ℓ ≤
          ∑ i ∈ Finset.Ico m (n + 1), ∑ ℓ ∈ blk i, f ℓ := by
        have hpw_disj : Set.PairwiseDisjoint (Finset.Ico m (n + 1) : Set ℕ) blk := by
          intro i _ j _ hij
          rw [Function.onFun, Finset.disjoint_left]
          intro x hx1 hx2
          simp only [blk, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
          omega
        calc ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s), f ℓ
            ≤ ∑ ℓ ∈ (Finset.Ico m (n + 1)).biUnion blk, f ℓ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_blk fun _ _ _ => by dsimp [f]; positivity
          _ = ∑ i ∈ Finset.Ico m (n + 1), ∑ ℓ ∈ blk i, f ℓ :=
              Finset.sum_biUnion hpw_disj
      have hstep2 : ∑ i ∈ Finset.Ico m (n + 1), ∑ ℓ ∈ blk i, f ℓ =
          16 * (∑ i ∈ Finset.Ico m (n + 1), (1 : ℝ) / ((i - 1).factorial : ℝ)) +
            18 * (∑ i ∈ Finset.Ico m (n + 1), (1 : ℝ) / (i.factorial : ℝ)) := by
        rw [Finset.sum_congr rfl hblk_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
          ← Finset.mul_sum]
      have hshift : ∑ i ∈ Finset.Ico m (n + 1), (1 : ℝ) / ((i - 1).factorial : ℝ) =
          ∑ j ∈ Finset.Ico (m - 1) n, (1 : ℝ) / (j.factorial : ℝ) := by
        refine Finset.sum_bij (fun i _ => i - 1) ?_ ?_ ?_ ?_
        · intro i hi; have := Finset.mem_Ico.mp hi; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro a ha b hb hab
          have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega
        · intro j hj
          have := Finset.mem_Ico.mp hj
          exact ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      have htail1 : ∑ j ∈ Finset.Ico (m - 1) n, (1 : ℝ) / (j.factorial : ℝ) ≤
          2 / (((m - 1).factorial) : ℝ) := sum_inv_factorial_Ico_le hm1_ge1
      have htail2 : ∑ i ∈ Finset.Ico m (n + 1), (1 : ℝ) / (i.factorial : ℝ) ≤
          1 / (((m - 1).factorial) : ℝ) := by
        have h1 : ∑ i ∈ Finset.Ico m (n + 1), (1 : ℝ) / (i.factorial : ℝ) ≤
            2 / (m.factorial : ℝ) := sum_inv_factorial_Ico_le (by omega)
        have hm_fac : 2 * (m - 1).factorial ≤ m.factorial := by
          have hm_eq : m = (m - 1) + 1 := by omega
          conv_rhs => rw [hm_eq, Nat.factorial_succ]
          have : 2 ≤ (m - 1) + 1 := by omega
          exact Nat.mul_le_mul_right _ this
        have h2 : (2 : ℝ) / (m.factorial : ℝ) ≤ 1 / (((m - 1).factorial) : ℝ) := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))
            (Nat.cast_pos.mpr (Nat.factorial_pos (m - 1)))]
          have : (2 : ℝ) * (((m - 1).factorial) : ℝ) ≤ (m.factorial : ℝ) := by
            exact_mod_cast hm_fac
          linarith
        exact h1.trans h2
      have hfac_pos : (0 : ℝ) < (((m - 1).factorial) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))
      have h50_le_60 : 16 * (2 / (((m - 1).factorial) : ℝ)) +
          18 * (1 / (((m - 1).factorial) : ℝ)) ≤ 60 / (((m - 1).factorial) : ℝ) := by
        have heq50 : 16 * (2 / (((m - 1).factorial) : ℝ)) +
            18 * (1 / (((m - 1).factorial) : ℝ)) = 50 / (((m - 1).factorial) : ℝ) := by ring
        rw [heq50]
        exact div_le_div_of_nonneg_right (by norm_num) hfac_pos.le
      calc ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s), f ℓ
          ≤ ∑ i ∈ Finset.Ico m (n + 1), ∑ ℓ ∈ blk i, f ℓ := hstep1
        _ = 16 * (∑ j ∈ Finset.Ico (m - 1) n, (1 : ℝ) / (j.factorial : ℝ)) +
              18 * (∑ i ∈ Finset.Ico m (n + 1), (1 : ℝ) / (i.factorial : ℝ)) := by
            rw [hstep2, hshift]
        _ ≤ 16 * (2 / (((m - 1).factorial) : ℝ)) + 18 * (1 / (((m - 1).factorial) : ℝ)) := by
            linarith
        _ ≤ 60 / (((m - 1).factorial) : ℝ) := h50_le_60
    have hstirl : (k : ℝ) ^ (c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) ≤
        (((m - 1).factorial) : ℝ) :=
      (lemma_stirling_factorial_lower hk hc_exp hm1_ge_B).1
    have hpow2 : (k : ℝ) ^ (2 : ℝ) ≤
        (k : ℝ) ^ (c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k)) ?_
      exact two_le_mul_one_sub_logb_exp hc
    have hsq_le : (k : ℝ) ^ (2 : ℕ) ≤ (((m - 1).factorial) : ℝ) := by
      have hcast : ((k : ℝ) ^ (2 : ℕ)) = (k : ℝ) ^ (2 : ℝ) := by norm_cast
      rw [hcast]
      exact hpow2.trans hstirl
    have hm1_pos : (0 : ℝ) < (((m - 1).factorial) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (m - 1))
    have hdiv : ((k : ℝ) ^ (2 : ℕ)) * (60 / (((m - 1).factorial) : ℝ)) ≤ 60 := by
      rw [mul_div_assoc', div_le_iff₀ hm1_pos, mul_comm (60 : ℝ)]
      exact mul_le_mul_of_nonneg_right hsq_le (by norm_num)
    calc ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
            (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ)
        ≤ ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s), ((k : ℝ) ^ 2) * f ℓ :=
          Finset.sum_le_sum hterm
      _ = ((k : ℝ) ^ 2) * ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s), f ℓ := by
          rw [Finset.mul_sum]
      _ ≤ ((k : ℝ) ^ 2) * (60 / (((m - 1).factorial) : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_f (by positivity)
      _ ≤ 60 := hdiv
  have hs_lt : (s : ℝ) < (A + 10) + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith

/-! ### Concrete Algorithm Embeddings and Non-Vacuity Witnesses -/

/-- Prefix invariance for `adviceFirstFitColor` on `Fin n` presented in standard order. -/
private theorem adviceFirstFitColor_comap_castLE {m n : ℕ} (hmn : m ≤ n)
    (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2) (i : Fin m) :
    adviceFirstFitColor (G.comap (Fin.castLE hmn)) (finCongr (Fintype.card_fin m))
        (fun j => p (Fin.castLE hmn j)) i =
      adviceFirstFitColor G (finCongr (Fintype.card_fin n)) p (Fin.castLE hmn i) := by
  classical
  let σm := finCongr (Fintype.card_fin m)
  let σn := finCongr (Fintype.card_fin n)
  suffices h : ∀ (k : ℕ) (j : Fin m), j.val = k →
      adviceFirstFitColor (G.comap (Fin.castLE hmn)) σm (fun t => p (Fin.castLE hmn t)) j =
        adviceFirstFitColor G σn p (Fin.castLE hmn j) from h i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hjk
    have h1 := adviceFirstFitColor_eq (G.comap (Fin.castLE hmn)) σm
      (fun t => p (Fin.castLE hmn t)) (σm.symm j)
    rw [σm.apply_symm_apply] at h1
    have h2 := adviceFirstFitColor_eq G σn p (σn.symm (Fin.castLE hmn j))
    rw [σn.apply_symm_apply] at h2
    rw [h1, h2]
    have hnbr_iff : ∀ u : Fin m,
        u ∈ earlierNeighbors (G.comap (Fin.castLE hmn)) σm (σm.symm j) ↔
          Fin.castLE hmn u ∈ earlierNeighbors G σn (σn.symm (Fin.castLE hmn j)) := by
      intro u
      rw [mem_earlierNeighbors, mem_earlierNeighbors, σm.apply_symm_apply, σn.apply_symm_apply]
      change (σm.symm u).val < (σm.symm j).val ∧ G.Adj (Fin.castLE hmn u) (Fin.castLE hmn j) ↔
        (σn.symm (Fin.castLE hmn u)).val < (σn.symm (Fin.castLE hmn j)).val ∧
          G.Adj (Fin.castLE hmn u) (Fin.castLE hmn j)
      simp [σm, σn]
    have hempty : earlierNeighbors (G.comap (Fin.castLE hmn)) σm (σm.symm j) = ∅ ↔
        earlierNeighbors G σn (σn.symm (Fin.castLE hmn j)) = ∅ := by
      simp only [Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h u hu
        have hult : u.val < j.val := by
          have := Fin.lt_def.mp (mem_earlierNeighbors.mp hu).1
          simpa [σn] using this
        let u' : Fin m := ⟨u.val, by have := j.isLt; omega⟩
        have hu_eq : Fin.castLE hmn u' = u := Fin.ext rfl
        exact h u' ((hnbr_iff u').mpr (hu_eq.symm ▸ hu))
      · intro h u hu
        exact h (Fin.castLE hmn u) ((hnbr_iff u).mp hu)
    split_ifs with ha hb hb
    · rfl
    · exact (hb (hempty.mp ha)).elim
    · exact (ha (hempty.mpr hb)).elim
    · congr 1
      ext c
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hult : u.val < k := by
          have := Fin.lt_def.mp (mem_earlierNeighbors.mp hu).1
          rw [← hjk]
          simpa [σm] using this
        exact ⟨Fin.castLE hmn u, (hnbr_iff u).mp hu, (ih u.val hult u rfl).symm⟩
      · rintro ⟨u, hu, rfl⟩
        have hult : u.val < j.val := by
          have := Fin.lt_def.mp (mem_earlierNeighbors.mp hu).1
          simpa [σn] using this
        let u' : Fin m := ⟨u.val, by have := j.isLt; omega⟩
        have hu_eq : Fin.castLE hmn u' = u := Fin.ext rfl
        have hu' : u' ∈ earlierNeighbors (G.comap (Fin.castLE hmn)) σm (σm.symm j) :=
          (hnbr_iff u').mpr (hu_eq.symm ▸ hu)
        exact ⟨u', hu', by rw [← hu_eq]; exact ih u'.val (by rw [← hjk]; exact hult) u' rfl⟩

/-- `AdviceFirstFit` packaged as a deterministic `OnlinePredictionAlgorithm`. -/
noncomputable def adviceFirstFitAlg : OnlinePredictionAlgorithm where
  step m G p := adviceFirstFitColor G (finCongr (Fintype.card_fin (m + 1))) p (Fin.last m)

/-- Running `adviceFirstFitAlg` on `(G, p)` agrees with `adviceFirstFitColor` in standard order. -/
theorem adviceFirstFitAlg_run_eq {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2)
    (i : Fin n) :
    adviceFirstFitAlg.run G p i =
      adviceFirstFitColor G (finCongr (Fintype.card_fin n)) p i := by
  rw [OnlinePredictionAlgorithm.run_apply]
  dsimp only [adviceFirstFitAlg]
  have h := adviceFirstFitColor_comap_castLE (by omega : i.val + 1 ≤ n) G p (Fin.last i.val)
  have hlast : Fin.castLE (by omega : i.val + 1 ≤ n) (Fin.last i.val) = i := Fin.ext rfl
  rwa [hlast] at h

/-- `adviceFirstFitAlg` is consistent on trees (non-vacuity witness for Theorem
`thm:lowerbound`). -/
theorem adviceFirstFitAlg_isConsistentOnTrees : adviceFirstFitAlg.IsConsistentOnTrees := by
  refine ⟨OnlinePredictionAlgorithm.isValidOnTrees_of_forall fun {n} T _ p u v hadj => ?_,
    fun {n} T hT pStar => ?_⟩
  · rw [adviceFirstFitAlg_run_eq, adviceFirstFitAlg_run_eq]
    exact adviceFirstFitColor_isProper T _ p hadj
  · have hrun : adviceFirstFitAlg.run T pStar =
        adviceFirstFitColor T (finCongr (Fintype.card_fin n)) pStar :=
      funext (adviceFirstFitAlg_run_eq T pStar)
    rw [hrun]
    have hzero : errorCount pStar pStar = 0 := by rw [errorCount_eq]; simp
    have hopt := theorem_adviceFirstFit_trees_consistent hT (finCongr (Fintype.card_fin n))
      pStar pStar hzero
    have hle2 : T.chromaticNumber ≤ 2 :=
      SimpleGraph.Colorable.chromaticNumber_le ⟨pStar⟩
    rw [← hopt] at hle2
    exact_mod_cast hle2

/-- Prefix invariance for `adviceCBipColor` on `Fin n` presented in standard order. -/
private theorem adviceCBipColor_comap_castLE {m n : ℕ} (hmn : m ≤ n)
    (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2) (i : Fin m) :
    adviceCBipColor (G.comap (Fin.castLE hmn)) (finCongr (Fintype.card_fin m))
        (fun j => p (Fin.castLE hmn j)) i =
      adviceCBipColor G (finCongr (Fintype.card_fin n)) p (Fin.castLE hmn i) := by
  classical
  let σm := finCongr (Fintype.card_fin m)
  let σn := finCongr (Fintype.card_fin n)
  suffices h : ∀ (k : ℕ) (j : Fin m), j.val = k →
      adviceCBipColor (G.comap (Fin.castLE hmn)) σm (fun t => p (Fin.castLE hmn t)) j =
        adviceCBipColor G σn p (Fin.castLE hmn j) from h i.val i rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro j hjk
    have h1 := adviceCBipColor_eq (G.comap (Fin.castLE hmn)) σm
      (fun t => p (Fin.castLE hmn t)) (σm.symm j)
    rw [σm.apply_symm_apply] at h1
    have h2 := adviceCBipColor_eq G σn p (σn.symm (Fin.castLE hmn j))
    rw [σn.apply_symm_apply] at h2
    rw [h1, h2]
    have hnbr_iff : ∀ u : Fin m,
        u ∈ earlierNeighbors (G.comap (Fin.castLE hmn)) σm (σm.symm j) ↔
          Fin.castLE hmn u ∈ earlierNeighbors G σn (σn.symm (Fin.castLE hmn j)) := by
      intro u
      rw [mem_earlierNeighbors, mem_earlierNeighbors, σm.apply_symm_apply, σn.apply_symm_apply]
      change (σm.symm u).val < (σm.symm j).val ∧ G.Adj (Fin.castLE hmn u) (Fin.castLE hmn j) ↔
        (σn.symm (Fin.castLE hmn u)).val < (σn.symm (Fin.castLE hmn j)).val ∧
          G.Adj (Fin.castLE hmn u) (Fin.castLE hmn j)
      simp [σm, σn]
    have hempty : earlierNeighbors (G.comap (Fin.castLE hmn)) σm (σm.symm j) = ∅ ↔
        earlierNeighbors G σn (σn.symm (Fin.castLE hmn j)) = ∅ := by
      simp only [Finset.eq_empty_iff_forall_notMem]
      constructor
      · intro h u hu
        have hult : u.val < j.val := by
          have := Fin.lt_def.mp (mem_earlierNeighbors.mp hu).1
          simpa [σn] using this
        let u' : Fin m := ⟨u.val, by have := j.isLt; omega⟩
        have hu_eq : Fin.castLE hmn u' = u := Fin.ext rfl
        exact h u' ((hnbr_iff u').mpr (hu_eq.symm ▸ hu))
      · intro h u hu
        exact h (Fin.castLE hmn u) ((hnbr_iff u).mp hu)
    let Gm : SimpleGraph (Fin m) := G.comap (Fin.castLE hmn)
    let fwd : revealedGraph Gm σm (σm.symm j) →g
        revealedGraph G σn (σn.symm (Fin.castLE hmn j)) :=
      { toFun := fun x => ⟨Fin.castLE hmn x.val, by
          have hx := Fin.le_def.mp x.property
          change (σn.symm (Fin.castLE hmn x.val)).val ≤ (σn.symm (Fin.castLE hmn j)).val
          simpa [σm, σn] using hx⟩
        map_rel' := fun hadj =>
          (revealedGraph_adj (G := G)).mpr ((revealedGraph_adj (G := Gm)).mp hadj) }
    let bwd : revealedGraph G σn (σn.symm (Fin.castLE hmn j)) →g
        revealedGraph Gm σm (σm.symm j) :=
      { toFun := fun x => ⟨⟨x.val.val, by
          have hx : x.val.val ≤ j.val := by simpa [σn] using Fin.le_def.mp x.property
          have := j.isLt; omega⟩, by
          have hx : x.val.val ≤ j.val := by simpa [σn] using Fin.le_def.mp x.property
          change (σm.symm _).val ≤ (σm.symm j).val
          simpa [σm] using hx⟩
        map_rel' := fun hadj =>
          (revealedGraph_adj (G := Gm)).mpr ((revealedGraph_adj (G := G)).mp hadj) }
    have hopp_iff : ∀ u : Fin m,
        u ∈ oppositeShore (G.comap (Fin.castLE hmn)) σm (σm.symm j) ↔
          Fin.castLE hmn u ∈ oppositeShore G σn (σn.symm (Fin.castLE hmn j)) := by
      intro u
      rw [mem_oppositeShore, mem_oppositeShore]
      constructor
      · rintro ⟨hlt, hle, w, hodd⟩
        have hlt' : σn.symm (Fin.castLE hmn u) < σn.symm (Fin.castLE hmn j) := by
          change (σn.symm (Fin.castLE hmn u)).val < (σn.symm (Fin.castLE hmn j)).val
          simpa [σm, σn] using Fin.lt_def.mp hlt
        refine ⟨hlt', le_of_lt hlt', ?_⟩
        have hdst : fwd ⟨σm (σm.symm j), by simp⟩ =
            ⟨σn (σn.symm (Fin.castLE hmn j)), by simp⟩ := by
          apply Subtype.ext
          apply Fin.ext
          change (Fin.castLE hmn (σm (σm.symm j))).val = (σn (σn.symm (Fin.castLE hmn j))).val
          simp
        exact ⟨(w.map fwd).copy rfl hdst, by simpa using hodd⟩
      · rintro ⟨hlt, hle, w, hodd⟩
        have hlt' : σm.symm u < σm.symm j := by
          change (σm.symm u).val < (σm.symm j).val
          simpa [σm, σn] using Fin.lt_def.mp hlt
        refine ⟨hlt', le_of_lt hlt', ?_⟩
        have hsrc : bwd ⟨Fin.castLE hmn u, hle⟩ = ⟨u, le_of_lt hlt'⟩ := by ext; rfl
        have hdst : bwd ⟨σn (σn.symm (Fin.castLE hmn j)), by simp⟩ =
            ⟨σm (σm.symm j), by simp⟩ := by
          apply Subtype.ext
          apply Fin.ext
          change (σn (σn.symm (Fin.castLE hmn j))).val = (σm (σm.symm j)).val
          simp
        exact ⟨(w.map bwd).copy hsrc hdst, by simpa using hodd⟩
    split_ifs with ha hb hb
    · rfl
    · exact (hb (hempty.mp ha)).elim
    · exact (ha (hempty.mpr hb)).elim
    · congr 1
      ext c
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hult : u.val < k := by
          have := Fin.lt_def.mp (mem_oppositeShore.mp hu).1
          rw [← hjk]
          simpa [σm] using this
        exact ⟨Fin.castLE hmn u, (hopp_iff u).mp hu, (ih u.val hult u rfl).symm⟩
      · rintro ⟨u, hu, rfl⟩
        have hult : u.val < j.val := by
          have := Fin.lt_def.mp (mem_oppositeShore.mp hu).1
          simpa [σn] using this
        let u' : Fin m := ⟨u.val, by have := j.isLt; omega⟩
        have hu_eq : Fin.castLE hmn u' = u := Fin.ext rfl
        have hu' : u' ∈ oppositeShore (G.comap (Fin.castLE hmn)) σm (σm.symm j) :=
          (hopp_iff u').mpr (hu_eq.symm ▸ hu)
        exact ⟨u', hu', by rw [← hu_eq]; exact ih u'.val (by rw [← hjk]; exact hult) u' rfl⟩

/-- `AdviceCBip` packaged as a deterministic `OnlinePredictionAlgorithm`. -/
noncomputable def adviceCBipAlg : OnlinePredictionAlgorithm where
  step m G p := adviceCBipColor G (finCongr (Fintype.card_fin (m + 1))) p (Fin.last m)

/-- Running `adviceCBipAlg` on `(G, p)` agrees with `adviceCBipColor` in standard order. -/
theorem adviceCBipAlg_run_eq {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Fin 2)
    (i : Fin n) :
    adviceCBipAlg.run G p i =
      adviceCBipColor G (finCongr (Fintype.card_fin n)) p i := by
  rw [OnlinePredictionAlgorithm.run_apply]
  dsimp only [adviceCBipAlg]
  have h := adviceCBipColor_comap_castLE (by omega : i.val + 1 ≤ n) G p (Fin.last i.val)
  have hlast : Fin.castLE (by omega : i.val + 1 ≤ n) (Fin.last i.val) = i := Fin.ext rfl
  rwa [hlast] at h

/-- `adviceCBipAlg` is consistent on bipartite graphs (non-vacuity witness for the `CBip`
lower-bound proposition). -/
theorem adviceCBipAlg_isConsistentOnBipartite : adviceCBipAlg.IsConsistentOnBipartite := by
  refine ⟨OnlinePredictionAlgorithm.isValidOnBipartite_of_forall fun {n} G _ p u v hadj => ?_,
    fun {n} G _ pStar => ?_⟩
  · rw [adviceCBipAlg_run_eq, adviceCBipAlg_run_eq]
    exact adviceCBipColor_isProper G _ p hadj
  · have hrun : adviceCBipAlg.run G pStar =
        adviceCBipColor G (finCongr (Fintype.card_fin n)) pStar :=
      funext (adviceCBipAlg_run_eq G pStar)
    rw [hrun]
    have hzero : errorCount pStar pStar = 0 := by rw [errorCount_eq]; simp
    exact (adviceCBip_zero_errors_numColors pStar _ hzero).2

/-- Concrete non-vacuity witness for `theorem_firstFit_expected_colors` on the 5-vertex path
tree `SimpleGraph.pathGraph 5`. -/
theorem witness_firstFit_path5 :
    randomOrderExpect (fun σ => numColors (firstFitColor (SimpleGraph.pathGraph 5) σ)) ≤
      (2 * Real.exp 1 / (Real.exp 1 - Real.logb 2 (Real.exp 1))) *
        (Real.logb 2 (5 : ℝ) / Real.logb 2 (Real.logb 2 (5 : ℝ))) + 3 := by
  simpa using theorem_firstFit_expected_colors (SimpleGraph.isTree_pathGraph_add_one 4)
    (by simp) (le_rfl)

/-- Concrete non-vacuity witness for `theorem_parityFirstFit_expected_colors` on the 5-vertex
path tree with `3` prediction errors. -/
theorem witness_parityFirstFit_path5 :
    ∃ (pStar : (SimpleGraph.pathGraph 5).Coloring (Fin 2)) (p : Fin 5 → Fin 2),
      errorCount p pStar = 3 ∧
      randomOrderExpect (fun σ => numColors (parityFirstFitColor (SimpleGraph.pathGraph 5) σ p)) ≤
        4 * (2 * Real.exp 1 / (Real.exp 1 - Real.logb 2 (Real.exp 1))) *
          (Real.logb 2 (3 : ℝ) / Real.logb 2 (Real.logb 2 (3 : ℝ))) + 71 := by
  have hT : (SimpleGraph.pathGraph 5).IsTree := SimpleGraph.isTree_pathGraph_add_one 4
  let pStar : (SimpleGraph.pathGraph 5).Coloring (Fin 2) := hT.coloringTwo
  let p : Fin 5 → Fin 2 := fun i => if i.val < 3 then 1 - pStar i else pStar i
  have herr : errorCount p pStar = 3 := by
    rw [errorCount_eq]
    have hfilt : Finset.univ.filter (fun i : Fin 5 => p i ≠ pStar i) = {0, 1, 2} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, p]
      have hne_flip : ∀ b : Fin 2, 1 - b ≠ b := by intro b; fin_cases b <;> decide
      fin_cases i
      · exact iff_of_true (hne_flip (pStar 0)) (Or.inl rfl)
      · exact iff_of_true (hne_flip (pStar 1)) (Or.inr (Or.inl rfl))
      · exact iff_of_true (hne_flip (pStar 2)) (Or.inr (Or.inr rfl))
      · simp
      · simp
    rw [hfilt]
    decide
  refine ⟨pStar, p, herr, ?_⟩
  simpa [herr] using theorem_parityFirstFit_expected_colors hT pStar p (by omega) le_rfl

/-- Concrete non-vacuity witness for `theorem_consistent_tree_lower_bound_cofinal` and
`consistent_cannot_beat_cbip` instantiated on `adviceFirstFitAlg` and `adviceCBipAlg`. -/
theorem witness_consistent_lower_bounds :
    (∃ (n : ℕ), 10 ≤ n ∧ ∃ (T : SimpleGraph (Fin n)) (p : Fin n → Fin 2),
      T.IsTree ∧
      Real.logb 2 (n : ℝ) + 3 - Real.logb 2 3 ≤ (numColors (adviceFirstFitAlg.run T p) : ℝ)) ∧
    (∃ (G : SimpleGraph (Fin 3)) (p : Fin 3 → Fin 2),
      G.IsBipartite ∧
      ∀ (σ : Fin 3 ≃ Fin 3), numColors (cbipColor G σ) < numColors (adviceCBipAlg.run G p)) := by
  refine ⟨theorem_consistent_tree_lower_bound_cofinal adviceFirstFitAlg_isConsistentOnTrees 10, ?_⟩
  obtain ⟨G, p, hG, _, hlt⟩ := consistent_cannot_beat_cbip adviceCBipAlg_isConsistentOnBipartite
  exact ⟨G, p, hG, fun σ => (hlt σ).2⟩

end Papers.arxiv_2405_18151

end
