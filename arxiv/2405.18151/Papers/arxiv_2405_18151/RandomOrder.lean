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

public import Papers.arxiv_2405_18151.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Papers.arxiv_2405_18151.AnalyticBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Random-Order Model for `FirstFit` on Trees

Formalization of Section 2 (`sec:random`) of *Tree Coloring: Random Order and Predictions*
(`arXiv:2405.18151`).

## Main results

- `claim_firstFit_increasing_path` (Claim `thm:claim2`, `main.tex:214-216`): if `FirstFit` assigns
  color `≥ ℓ` to a vertex `v`, then there is an arrival-increasing path ending at `v` with at
  least `ℓ` vertices.
- `prob_firstFit_vertex_ge`: for any vertex `v` of an `n`-vertex tree and any `ℓ`,
  `Prob[c(v) ≥ ℓ] ≤ n / ℓ!`.
- `lemma_firstFit_prob_ge` (Lemma `lem1`, `main.tex:202-206`): for any `n`-vertex tree and any `ℓ`,
  `Prob[∃ v, c(v) ≥ ℓ] ≤ n^2 / ℓ!`.
- `theorem_firstFit_expected_colors` (Theorem `thm:det_up`, `main.tex:251-256`): for any tree on
  `n ≥ 3` vertices and `c ≥ 2e / (e - log₂ e)`, the expected number of colors used by `FirstFit`
  in the random-order model is at most `c * (log₂ n / log₂ log₂ n) + 3`.
-/

public section

namespace Papers.arxiv_2405_18151

open Finset Real

/-- An arrival-increasing walk ending at `v` is automatically a simple path. -/
theorem isPath_of_arrival_pairwise {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {u v : V} {p : G.Walk u v}
    (hp : p.support.Pairwise (fun x y => σ.symm x < σ.symm y)) : p.IsPath := by
  rw [SimpleGraph.Walk.isPath_def]
  exact hp.imp (fun {x y} hxy heq => by subst heq; exact lt_irrefl _ hxy)

/-- Extending an arrival-increasing walk `p : G.Walk w u` along an edge `G.Adj u v` with
`σ.symm u < σ.symm v` yields an arrival-increasing walk to `v`. -/
theorem arrival_pairwise_concat {V : Type*} [Fintype V] {G : SimpleGraph V}
    {σ : Fin (Fintype.card V) ≃ V} {w u v : V} {p : G.Walk w u}
    (hp : p.support.Pairwise (fun x y => σ.symm x < σ.symm y))
    (hadj : G.Adj u v) (hlt : σ.symm u < σ.symm v) :
    (p.concat hadj).support.Pairwise (fun x y => σ.symm x < σ.symm y) := by
  rw [SimpleGraph.Walk.support_concat, List.pairwise_append]
  refine ⟨hp, List.pairwise_singleton _ _, ?_⟩
  intro x hx y hy
  simp only [List.mem_singleton] at hy
  subst hy
  have hx_le : σ.symm x ≤ σ.symm u := by
    by_cases hxu : x = u
    · subst hxu; exact le_rfl
    · have hmem : u ∈ p.support := p.end_mem_support
      have hlast : p.support.getLast (SimpleGraph.Walk.support_ne_nil p) = u :=
        SimpleGraph.Walk.getLast_support p
      have hdrop : ∃ l₁ l₂, p.support = l₁ ++ x :: l₂ := List.append_of_mem hx
      rcases hdrop with ⟨l₁, l₂, heq⟩
      have hu_mem : u ∈ x :: l₂ := by
        have hne : (x :: l₂) ≠ [] := List.cons_ne_nil _ _
        rw [← hlast]
        have : p.support.getLast (SimpleGraph.Walk.support_ne_nil p) = (x :: l₂).getLast hne := by
          simp [heq]
        rw [this]
        exact List.getLast_mem hne
      rcases List.mem_cons.mp hu_mem with rfl | hu_l2
      · exact (hxu rfl).elim
      · rw [heq, List.pairwise_append, List.pairwise_cons] at hp
        exact le_of_lt (hp.2.1.1 u hu_l2)
  exact lt_of_le_of_lt hx_le hlt

/-- Claim `thm:claim2` (`main.tex:214-216`): if `FirstFit` assigns color at least `ℓ` to vertex
`v`, then there exists an arrival-increasing path in `T` ending at `v` containing at least `ℓ`
vertices. -/
theorem claim_firstFit_increasing_path {V : Type*} [Fintype V] (T : SimpleGraph V)
    (σ : Fin (Fintype.card V) ≃ V) (v : V) (ℓ : ℕ) (hℓ : ℓ ≤ firstFitColor T σ v) :
    ∃ (w : V) (p : T.Walk w v),
      p.IsPath ∧
      p.support.Pairwise (fun x y => σ.symm x < σ.symm y) ∧
      ℓ ≤ p.support.length := by
  induction ℓ generalizing v with
  | zero =>
    exact ⟨v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp, by simp⟩
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · exact ⟨v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, by simp, by simp⟩
    · have hklt : k < firstFitColor T σ v := by omega
      have hv_eq : firstFitColor T σ v =
          mexPos ((earlierNeighbors T σ (σ.symm v)).image (firstFitColor T σ)) := by
        simpa [σ.apply_symm_apply] using firstFitColor_eq T σ (σ.symm v)
      rw [hv_eq] at hklt
      have hmem : k ∈ (earlierNeighbors T σ (σ.symm v)).image (firstFitColor T σ) :=
        mem_of_lt_mexPos hkpos hklt
      rcases Finset.mem_image.mp hmem with ⟨v', hv'nbr, hv'col⟩
      rw [mem_earlierNeighbors, σ.apply_symm_apply] at hv'nbr
      obtain ⟨w, p', _, hp'pw, hp'len⟩ := ih v' (le_of_eq hv'col.symm)
      have hpw : (p'.concat hv'nbr.2).support.Pairwise (fun x y => σ.symm x < σ.symm y) :=
        arrival_pairwise_concat hp'pw hv'nbr.2 hv'nbr.1
      refine ⟨w, p'.concat hv'nbr.2, isPath_of_arrival_pairwise hpw, hpw, ?_⟩
      rw [SimpleGraph.Walk.support_concat, List.length_append, List.length_singleton]
      omega

/-- Single-vertex tail bound from the proof of Lemma `lem1` (`main.tex:209, 232`): for any tree
`T` on `n` vertices, any vertex `v`, and any `ℓ : ℕ`, `Prob[c(v) ≥ ℓ] ≤ n / ℓ!`. -/
theorem prob_firstFit_vertex_ge {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (v : V) (ℓ : ℕ) :
    randomOrderProb (fun σ => ℓ ≤ firstFitColor T σ v) ≤
      (Fintype.card V : ℝ) / (ℓ.factorial : ℝ) := by
  classical
  let pathOf (w : V) : T.Walk w v := Classical.choose (hT.existsUnique_path w v)
  have hpath_isPath : ∀ w : V, (pathOf w).IsPath :=
    fun w => (Classical.choose_spec (hT.existsUnique_path w v)).1
  have hpath_uniq : ∀ (w : V) (p : T.Walk w v), p.IsPath → p = pathOf w :=
    fun w p hp => (Classical.choose_spec (hT.existsUnique_path w v)).2 p hp
  let E (w : V) (σ : Fin (Fintype.card V) ≃ V) : Prop :=
    ℓ ≤ (pathOf w).support.length ∧
      (pathOf w).support.Pairwise (fun x y => σ.symm x < σ.symm y)
  have hsub : ∀ σ, ℓ ≤ firstFitColor T σ v → ∃ w ∈ Finset.univ, E w σ := by
    intro σ hσ
    obtain ⟨w, p, hp, hpw, hlen⟩ := claim_firstFit_increasing_path T σ v ℓ hσ
    have hp_eq : p = pathOf w := hpath_uniq w p hp
    subst hp_eq
    exact ⟨w, Finset.mem_univ w, hlen, hpw⟩
  have hbound : ∀ w : V, randomOrderProb (E w) ≤ 1 / (ℓ.factorial : ℝ) := by
    intro w
    by_cases hlen : ℓ ≤ (pathOf w).support.length
    · have hprob_le : randomOrderProb (E w) ≤
          randomOrderProb (fun σ => (pathOf w).support.Pairwise (fun x y => σ.symm x < σ.symm y)) :=
        randomOrderProb_mono fun _ h => h.2
      rw [randomOrderProb_list_increasing (pathOf w).support
        ((SimpleGraph.Walk.isPath_def _).mp (hpath_isPath w))] at hprob_le
      refine hprob_le.trans ?_
      exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.factorial_pos ℓ))
        (by exact_mod_cast Nat.factorial_le hlen)
    · have hfalse : ∀ σ, ¬ E w σ := fun _ h => hlen h.1
      rw [randomOrderProb_eq_zero hfalse]
      positivity
  calc randomOrderProb (fun σ => ℓ ≤ firstFitColor T σ v)
      ≤ randomOrderProb (fun σ => ∃ w ∈ Finset.univ, E w σ) := randomOrderProb_mono hsub
    _ ≤ ∑ w ∈ Finset.univ, randomOrderProb (E w) := randomOrderProb_union_bound Finset.univ E
    _ ≤ ∑ _w ∈ Finset.univ, (1 / (ℓ.factorial : ℝ)) :=
        Finset.sum_le_sum fun w _ => hbound w
    _ = (Fintype.card V : ℝ) / (ℓ.factorial : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- Lemma `lem1` (`main.tex:202-206`): for any finite tree `T` on `n` vertices and any `ℓ : ℕ`,
the probability over a uniform random arrival order that `FirstFit` assigns some vertex color at
least `ℓ` is at most `n ^ 2 / ℓ!`. -/
theorem lemma_firstFit_prob_ge {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (ℓ : ℕ) :
    randomOrderProb (fun σ => ∃ v : V, ℓ ≤ firstFitColor T σ v) ≤
      ((Fintype.card V : ℝ) ^ 2) / (ℓ.factorial : ℝ) := by
  have h1 : randomOrderProb (fun σ => ∃ v : V, ℓ ≤ firstFitColor T σ v) =
      randomOrderProb (fun σ => ∃ v ∈ Finset.univ, ℓ ≤ firstFitColor T σ v) := by
    congr 1; ext σ; simp
  rw [h1]
  calc randomOrderProb (fun σ => ∃ v ∈ Finset.univ, ℓ ≤ firstFitColor T σ v)
      ≤ ∑ v ∈ Finset.univ, randomOrderProb (fun σ => ℓ ≤ firstFitColor T σ v) :=
        randomOrderProb_union_bound Finset.univ (fun v σ => ℓ ≤ firstFitColor T σ v)
    _ ≤ ∑ _v ∈ Finset.univ, ((Fintype.card V : ℝ) / (ℓ.factorial : ℝ)) :=
        Finset.sum_le_sum fun v _ => prob_firstFit_vertex_ge hT v ℓ
    _ = ((Fintype.card V : ℝ) ^ 2) / (ℓ.factorial : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc', sq]

/-- Theorem `thm:det_up` (`main.tex:251-256`): for any tree `T` on `n ≥ 3` vertices and any
`c ≥ 2e / (e - log₂ e)`, the expected number of colors used by `FirstFit` in the random-order
model is at most `c * (log₂ n / log₂ log₂ n) + 3`. -/
theorem theorem_firstFit_expected_colors {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) {c : ℝ}
    (hc : 2 * Real.exp 1 / (Real.exp 1 - Real.logb 2 (Real.exp 1)) ≤ c) :
    randomOrderExpect (fun σ => numColors (firstFitColor T σ)) ≤
      c * (Real.logb 2 (Fintype.card V : ℝ) /
        Real.logb 2 (Real.logb 2 (Fintype.card V : ℝ))) + 3 := by
  classical
  have : Nonempty V := hT.connected.nonempty
  set n := Fintype.card V
  set X : (Fin n ≃ V) → ℕ := fun σ => numColors (firstFitColor T σ)
  set A : ℝ := c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))
  set s : ℕ := Nat.ceil A
  have hc_exp : Real.exp 1 ≤ c := exp_le_threshold_const.trans hc
  have hc_pos : (0 : ℝ) < c := lt_of_lt_of_le (Real.exp_pos 1) hc_exp
  have hlogn_pos : 0 < Real.logb 2 (n : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
  have hloglogn_pos : 0 < Real.logb 2 (Real.logb 2 (n : ℝ)) := logb_two_logb_two_pos hn
  have hA_pos : 0 < A := by positivity
  have hs_ge1 : 1 ≤ s := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hle : A ≤ (0 : ℕ) := h0 ▸ Nat.le_ceil A
    simp only [Nat.cast_zero] at hle
    linarith)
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
          have hle : (ℓ : ℝ) ≤ (s : ℝ) := by
            exact_mod_cast (Finset.mem_filter.mp hℓ).2
          exact mul_le_mul_of_nonneg_right hle (randomOrderProb_nonneg _)
      _ = (s : ℝ) * ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ℓ ≤ s),
            randomOrderProb (fun σ => X σ = ℓ) := by rw [Finset.mul_sum]
      _ ≤ (s : ℝ) * ∑ ℓ ∈ Finset.Icc 1 n, randomOrderProb (fun σ => X σ = ℓ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg s)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => randomOrderProb_nonneg _
      _ = (s : ℝ) := by
          rw [sum_randomOrderProb_eq_one X (Finset.Icc 1 n) hX_mem, mul_one]
  -- Part 2: ∑_{s < ℓ ≤ n} ℓ * Prob[X = ℓ] ≤ 2 * n^2 / s! ≤ 2
  have hpart2 :
      ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
        (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ) ≤ 2 := by
    have hterm : ∀ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
        (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ) ≤
          ((n : ℝ) ^ 2) * ((1 : ℝ) / ((ℓ - 1).factorial : ℝ)) := by
      intro ℓ hℓ
      have hℓ_mem := (Finset.mem_filter.mp hℓ).1
      have hℓ_gt : s < ℓ := Nat.lt_of_not_ge (Finset.mem_filter.mp hℓ).2
      have hℓ_ge1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ_mem).1
      have hprob_le : randomOrderProb (fun σ => X σ = ℓ) ≤ ((n : ℝ) ^ 2) / (ℓ.factorial : ℝ) := by
        have hmono : randomOrderProb (fun σ => X σ = ℓ) ≤
            randomOrderProb (fun σ => ∃ v : V, ℓ ≤ firstFitColor T σ v) := by
          refine randomOrderProb_mono fun σ hσ => ?_
          exact exists_color_ge_of_numColors_ge (one_le_firstFitColor T σ) hℓ_ge1 (le_of_eq hσ.symm)
        exact hmono.trans (lemma_firstFit_prob_ge hT ℓ)
      have hfac_eq : (ℓ.factorial : ℝ) = (ℓ : ℝ) * ((ℓ - 1).factorial : ℝ) := by
        cases ℓ with
        | zero => omega
        | succ m =>
          simp [Nat.factorial_succ]
      have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      calc (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ)
          ≤ (ℓ : ℝ) * (((n : ℝ) ^ 2) / (ℓ.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hprob_le (Nat.cast_nonneg ℓ)
        _ = ((n : ℝ) ^ 2) * ((1 : ℝ) / ((ℓ - 1).factorial : ℝ)) := by
            rw [hfac_eq]
            field_simp
    have hsum_le :
        ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
          (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ) ≤
        ((n : ℝ) ^ 2) * ∑ m ∈ Finset.Ico s n, (1 : ℝ) / (m.factorial : ℝ) := by
      calc ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
              (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ)
          ≤ ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
              ((n : ℝ) ^ 2) * ((1 : ℝ) / ((ℓ - 1).factorial : ℝ)) :=
            Finset.sum_le_sum hterm
        _ = ((n : ℝ) ^ 2) * ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
              ((1 : ℝ) / ((ℓ - 1).factorial : ℝ)) := by rw [Finset.mul_sum]
        _ ≤ ((n : ℝ) ^ 2) * ∑ m ∈ Finset.Ico s n, (1 : ℝ) / (m.factorial : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbij :
                ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
                  (1 : ℝ) / ((ℓ - 1).factorial : ℝ) =
                ∑ m ∈ Finset.Ico s n, (1 : ℝ) / (m.factorial : ℝ) := by
              refine Finset.sum_bij (fun ℓ _ => ℓ - 1) ?_ ?_ ?_ ?_
              · intro ℓ hℓ
                have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hℓ).1
                have h2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hℓ).2
                exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
              · intro a ha b hb hab
                have ha2 := Nat.lt_of_not_ge (Finset.mem_filter.mp ha).2
                have hb2 := Nat.lt_of_not_ge (Finset.mem_filter.mp hb).2
                omega
              · intro m hm
                have hm' := Finset.mem_Ico.mp hm
                exact ⟨m + 1, Finset.mem_filter.mpr
                  ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩, by omega⟩
              · intro _ _; rfl
            exact le_of_eq hbij
    have htail : ∑ m ∈ Finset.Ico s n, (1 : ℝ) / (m.factorial : ℝ) ≤ 2 / (s.factorial : ℝ) :=
      sum_inv_factorial_Ico_le hs_ge1
    have hstirl : (n : ℝ) ^ (c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) ≤
        (s.factorial : ℝ) := (lemma_stirling_factorial_lower hn hc_exp (Nat.le_ceil A)).1
    have hpow2 : (n : ℝ) ^ (2 : ℝ) ≤
        (n : ℝ) ^ (c * (1 - Real.logb 2 (Real.exp 1) / Real.exp 1)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) ?_
      exact two_le_mul_one_sub_logb_exp hc
    have hsq_le : (n : ℝ) ^ (2 : ℕ) ≤ (s.factorial : ℝ) := by
      have hcast : ((n : ℝ) ^ (2 : ℕ)) = (n : ℝ) ^ (2 : ℝ) := by norm_cast
      rw [hcast]
      exact hpow2.trans hstirl
    have hs_pos : (0 : ℝ) < (s.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos s)
    have hdiv : ((n : ℝ) ^ (2 : ℕ)) * (2 / (s.factorial : ℝ)) ≤ 2 := by
      rw [mul_div_assoc', div_le_iff₀ hs_pos, mul_comm (2 : ℝ)]
      exact mul_le_mul_of_nonneg_right hsq_le (by norm_num)
    calc ∑ ℓ ∈ (Finset.Icc 1 n).filter (fun ℓ => ¬ ℓ ≤ s),
            (ℓ : ℝ) * randomOrderProb (fun σ => X σ = ℓ)
        ≤ ((n : ℝ) ^ 2) * ∑ m ∈ Finset.Ico s n, (1 : ℝ) / (m.factorial : ℝ) := hsum_le
      _ ≤ ((n : ℝ) ^ 2) * (2 / (s.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left htail (by positivity)
      _ ≤ 2 := hdiv
  have hs_lt : (s : ℝ) < A + 1 := Nat.ceil_lt_add_one hA_pos.le
  linarith

end Papers.arxiv_2405_18151

end
