module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.Expect
public import CslibFrontier.Probability.Azuma
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2401_13839.KempePaths
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sinnamon's Expected Alternating-Path Bound and Multiplicative Azuma Inequality

Formalization of the two probabilistic ingredients of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- **Lemma 10 (Sinnamon)** (`lem:expected-length`, `main.tex:608-615`):
  `sinnamon_expected_altPath_length` and `sinnamon_expected_altPath_length_probComp`, proving
  `E[|E(P_r)|] ≤ 2 * D * |E(G)| / ℓ` for a uniformly random uncolored edge `e` (out of `ℓ`) and
  a uniformly random free color `c₀ ∈ freeColors (ep e)` paired with any `c₁ ≠ c₀`.
  Also includes `sinnamon_usedColor_typo_counterexample`, witnessing that the literal typo
  `c₀ ∈ π(x)` in `main.tex:611` (rather than `c₀ ∈ free(x)` as used in `main.tex:748`) can make
  `π(x)` empty or place `x` in the interior of a `(c₀, c₁)`-path.
- **Theorem (Multiplicative Azuma Inequality, Corollary 6 in Kuszmaul and Qi)**
  (`th:azuma`, `main.tex:831-835`): proved unconditionally under standard Lean axioms in both
  discrete sequential-process form (`multiplicative_azuma_seqProcess` on
  `Cslib.Probability.PMF.seqProcess`) and measure-theoretic filtration form
  (`multiplicative_azuma_measure`).
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib Cslib.Probability.PMF MeasureTheory
open scoped ENNReal BigOperators

section SinnamonLemma

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}

/-- Key double-counting lemma for Sinnamon's Lemma 10 (`lem:expected-length`, `main.tex:608-615`):
summing the edge length of `altPath π v c' c₀` over all vertices `v`, all free colors
`c₀ ∈ freeColors v`, and all colors `c' ≠ c₀` yields at most `2 * D * |E(G)|`. -/
theorem sum_altPath_length_le (π : PartialEdgeColoring G D) :
    ∑ v : V, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
      (pathEdges (altPath π v c' c₀)).length ≤ 2 * D * G.edgeFinset.card := by
  classical
  -- Rewrite each `length (pathEdges P)` as a sum of `1` over colored edges `e ∈ pathEdges P`.
  have hlen_sum : ∀ (v : V) (c₀ : Fin D) (hc₀ : c₀ ∈ π.freeColors v) (c' : Fin D) (hne : c' ≠ c₀),
      (pathEdges (altPath π v c' c₀)).length =
        ∑ e ∈ π.coloredEdges, if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0 := by
    intro v c₀ hc₀ c' hne
    have hnd : (pathEdges (altPath π v c' c₀)).Nodup :=
      nodup_pathEdges (nodup_altPath π hne hc₀)
    have hsub : (pathEdges (altPath π v c' c₀)).toFinset ⊆ π.coloredEdges := by
      intro e he
      rw [List.mem_toFinset] at he
      rcases color_mem_of_mem_pathEdges_altPath π he with hc | hc
      · exact π.mem_coloredEdges.mpr ⟨by
          induction e using Sym2.ind with | _ a b => exact π.adj_of_color_eq_some hc, by simp [hc]⟩
      · exact π.mem_coloredEdges.mpr ⟨by
          induction e using Sym2.ind with | _ a b => exact π.adj_of_color_eq_some hc, by simp [hc]⟩
    rw [← List.toFinset_card_of_nodup hnd]
    calc (pathEdges (altPath π v c' c₀)).toFinset.card
        = (π.coloredEdges.filter fun e ↦ e ∈ pathEdges (altPath π v c' c₀)).card := by
            congr 1; ext e; simp only [Finset.mem_filter, List.mem_toFinset]
            exact ⟨fun h ↦ ⟨hsub (List.mem_toFinset.mpr h), h⟩, fun h ↦ h.2⟩
      _ = ∑ e ∈ π.coloredEdges, if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0 := by
            rw [Finset.card_filter]
  -- Swap the order of summation to count, for each `e ∈ π.coloredEdges` and color `b : Fin D`,
  -- how many triples `(v, c₀, c')` have `{c₀, c'} = {π(e), b}` and `e ∈ pathEdges (altPath π v c'
  -- c₀)`.
  have h1 : ∑ v : V, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
      (pathEdges (altPath π v c' c₀)).length =
      ∑ e ∈ π.coloredEdges, ∑ v : V, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
        if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0 := by
    have hrewrite : ∀ v : V, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
        (pathEdges (altPath π v c' c₀)).length =
        ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
          ∑ e ∈ π.coloredEdges, if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0 := by
      intro v
      refine Finset.sum_congr rfl fun c₀ hc₀ ↦ Finset.sum_congr rfl fun c' hc' ↦ ?_
      exact hlen_sum v c₀ hc₀ c' (Finset.mem_erase.mp hc').1
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₀ _ ↦ ?_
    rw [Finset.sum_comm]
  rw [h1]
  -- Bound the inner count for each `e ∈ π.coloredEdges` by `2 * D`.
  have hper_edge : ∀ e ∈ π.coloredEdges,
      ∑ v : V, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
        (if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0) ≤ 2 * D := by
    intro e he
    have hisSome : (π.color e).isSome := (π.mem_coloredEdges.mp he).2
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hisSome
    -- Every contributing triple `(v, c₀, c')` has `a ∈ {c₀, c'}`; let `b` be the other color.
    have hsplit_pair : ∀ v : V,
        ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
          (if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0) ≤
        ∑ b : Fin D,
          (if ∃ (c₀ c' : Fin D), c₀ ∈ π.freeColors v ∧ c' ≠ c₀ ∧
              ({c', c₀} : Finset (Fin D)) = {a, b} ∧ e ∈ pathEdges (altPath π v c' c₀)
            then 1 else 0) := by
      intro v
      -- For fixed `v`, at most ONE `(c₀, c')` with `{c', c₀} = {a, b}` can contribute!
      -- Because `e ∈ pathEdges (altPath π v c' c₀)` implies `2 ≤ length`, so `c' ∈ usedColors v`
      -- and `c₀ ∈ freeColors v`, uniquely fixing `(c', c₀)` from `{a, b}`!
      have hterm : ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
          (if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0) =
          ∑ b : Fin D, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
            if ({c', c₀} : Finset (Fin D)) = {a, b} ∧ e ∈ pathEdges (altPath π v c' c₀)
              then 1 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₀ hc₀ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c' hc' ↦ ?_
        have hne : c' ≠ c₀ := (Finset.mem_erase.mp hc').1
        by_cases hmem : e ∈ pathEdges (altPath π v c' c₀)
        · rcases color_mem_of_mem_pathEdges_altPath π hmem with hca | hca
          · rw [ha, Option.some.injEq] at hca
            rw [hca]
            have huniq : ∀ b : Fin D, ({c', c₀} : Finset (Fin D)) = {c', b} ↔ b = c₀ := by
              intro b
              constructor
              · intro heq
                have hc0 : c₀ ∈ ({c', b} : Finset (Fin D)) := heq ▸ Finset.mem_insert_of_mem
                  (Finset.mem_singleton_self c₀)
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc0
                rcases hc0 with h | h
                · exact False.elim (hne h.symm)
                · exact h.symm
              · rintro rfl; rfl
            simp [hmem, huniq]
          · rw [ha, Option.some.injEq] at hca
            rw [hca]
            have huniq : ∀ b : Fin D, ({c', c₀} : Finset (Fin D)) = {c₀, b} ↔ b = c' := by
              intro b
              constructor
              · intro heq
                have hc' : c' ∈ ({c₀, b} : Finset (Fin D)) := heq ▸ Finset.mem_insert_self _ _
                simp only [Finset.mem_insert, Finset.mem_singleton] at hc'
                rcases hc' with h | h
                · exact False.elim (hne h)
                · exact h.symm
              · rintro rfl; rw [Finset.pair_comm]
            simp [hmem, huniq]
        · simp [hmem]
      rw [hterm]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      by_cases hex : ∃ (c₀ c' : Fin D), c₀ ∈ π.freeColors v ∧ c' ≠ c₀ ∧
          ({c', c₀} : Finset (Fin D)) = {a, b} ∧ e ∈ pathEdges (altPath π v c' c₀)
      · obtain ⟨c₀, c', hc₀, hne, hpair, hmem⟩ := hex
        have hex' : ∃ (c₀ c' : Fin D), c₀ ∈ π.freeColors v ∧ c' ≠ c₀ ∧
            ({c', c₀} : Finset (Fin D)) = {a, b} ∧ e ∈ pathEdges (altPath π v c' c₀) :=
          ⟨c₀, c', hc₀, hne, hpair, hmem⟩
        simp only [hex', ↓reduceIte]
        -- Show `(c₀, c')` is the unique pair in the double sum satisfying the condition!
        have hc'_used : c' ∈ π.usedColors v := by
          have hlen2 : 2 ≤ (altPath π v c' c₀).length := by
            rw [mem_pathEdges_iff] at hmem
            obtain ⟨i, hi, _⟩ := hmem
            omega
          have hstep0 := altPath_step_color π v c' c₀ 0 (by omega)
          have h0 : (altPath π v c' c₀)[0]'(by omega) = v := by
            obtain ⟨tail, htail⟩ := head_altPath π v c' c₀; simp [htail]
          simp only [Even.zero, ↓reduceIte, h0] at hstep0
          exact π.mem_usedColors.mpr ⟨_, hstep0.1, hstep0.2⟩
        have huniq_pair : ∀ c₀' ∈ π.freeColors v, ∀ c'' ∈ Finset.univ.erase c₀',
            ({c'', c₀'} : Finset (Fin D)) = {a, b} → e ∈ pathEdges (altPath π v c'' c₀') →
            c₀' = c₀ ∧ c'' = c' := by
          intro c₀' hc₀' c'' hc'' hpair' hmem'
          have hne' : c'' ≠ c₀' := (Finset.mem_erase.mp hc'').1
          have hsame : ({c'', c₀'} : Finset (Fin D)) = {c', c₀} := hpair'.trans hpair.symm
          have hc₀'_in : c₀' ∈ ({c', c₀} : Finset (Fin D)) :=
            hsame ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hc''_in : c'' ∈ ({c', c₀} : Finset (Fin D)) :=
            hsame ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc₀'_in hc''_in
          rcases hc₀'_in with rfl | rfl
          · exact False.elim ((π.mem_freeColors.mp hc₀') hc'_used)
          · rcases hc''_in with rfl | rfl
            · exact ⟨rfl, rfl⟩
            · exact False.elim (hne' rfl)
        rw [Finset.sum_eq_single c₀]
        · rw [Finset.sum_eq_single c']
          · simp [hpair, hmem]
          · intro c'' hc'' hne_c'
            split_ifs with hcond
            · exact False.elim (hne_c' (huniq_pair c₀ hc₀ c'' hc'' hcond.1 hcond.2).2)
            · rfl
          · intro hnot; exact False.elim (hnot (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩))
        · intro c₀' hc₀' hne_c₀
          apply Finset.sum_eq_zero
          intro c'' hc''
          split_ifs with hcond
          · exact False.elim (hne_c₀ (huniq_pair c₀' hc₀' c'' hc'' hcond.1 hcond.2).1)
          · rfl
        · intro hnot; exact False.elim (hnot hc₀)
      · simp only [hex, ↓reduceIte]
        apply le_of_eq
        apply Finset.sum_eq_zero
        intro c₀ hc₀
        apply Finset.sum_eq_zero
        intro c' hc'
        split_ifs with hcond
        · exact False.elim (hex ⟨c₀, c', hc₀, (Finset.mem_erase.mp hc').1, hcond.1, hcond.2⟩)
        · rfl
    calc ∑ v : V, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
            (if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0)
        ≤ ∑ v : V, ∑ b : Fin D,
            (if ∃ (c₀ c' : Fin D), c₀ ∈ π.freeColors v ∧ c' ≠ c₀ ∧
                ({c', c₀} : Finset (Fin D)) = {a, b} ∧ e ∈ pathEdges (altPath π v c' c₀)
              then 1 else 0) := Finset.sum_le_sum fun v _ ↦ hsplit_pair v
      _ = ∑ b : Fin D, ∑ v : V,
            (if ∃ (c₀ c' : Fin D), c₀ ∈ π.freeColors v ∧ c' ≠ c₀ ∧
                ({c', c₀} : Finset (Fin D)) = {a, b} ∧ e ∈ pathEdges (altPath π v c' c₀)
              then 1 else 0) := Finset.sum_comm
      _ ≤ ∑ _b : Fin D, 2 := by
          refine Finset.sum_le_sum fun b _ ↦ ?_
          let S : Finset V := Finset.univ.filter fun v ↦
            ∃ (c₀ c' : Fin D), c₀ ∈ π.freeColors v ∧ c' ≠ c₀ ∧
              ({c', c₀} : Finset (Fin D)) = {a, b} ∧ e ∈ pathEdges (altPath π v c' c₀)
          have hsum_card : ∑ v : V,
              (if ∃ (c₀ c' : Fin D), c₀ ∈ π.freeColors v ∧ c' ≠ c₀ ∧
                  ({c', c₀} : Finset (Fin D)) = {a, b} ∧ e ∈ pathEdges (altPath π v c' c₀)
                then 1 else 0) = S.card := by
            simp [S]
          rw [hsum_card]
          by_cases hS : S.Nonempty
          · obtain ⟨v₁, hv₁⟩ := hS
            obtain ⟨c₀₁, c'₁, hc₀₁, hne₁, hpair₁, hmem₁⟩ := (Finset.mem_filter.mp hv₁).2
            have hab : a ≠ b := by
              rintro rfl
              have hc'₁_a : c'₁ = a := by
                have := hpair₁ ▸ Finset.mem_insert_self c'₁ {c₀₁}
                simpa using this
              have hc₀₁_a : c₀₁ = a := by
                have := hpair₁ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c₀₁)
                simpa using this
              exact hne₁ (hc'₁_a.trans hc₀₁_a.symm)
            set w₁ := (altPath π v₁ c'₁ c₀₁).getLast (altPath_ne_nil π v₁ c'₁ c₀₁)
            have hsub : S ⊆ {v₁, w₁} := by
              intro v₂ hv₂
              obtain ⟨c₀₂, c'₂, hc₀₂, hne₂, hpair₂, hmem₂⟩ := (Finset.mem_filter.mp hv₂).2
              rw [Finset.mem_insert, Finset.mem_singleton]
              by_contra hnot
              push Not at hnot
              have hdisj := altPath_disjoint_of_ne_endpoints π hab hpair₁ hpair₂ hc₀₁ hc₀₂
                hne₁ hne₂ hnot.1 hnot.2
              induction e using Sym2.ind with
              | _ u₁ u₂ =>
                have hu₁_1 : u₁ ∈ altPath π v₁ c'₁ c₀₁ :=
                  mem_of_mem_pathEdges hmem₁ (Sym2.mem_mk_left u₁ u₂)
                have hu₁_2 : u₁ ∈ altPath π v₂ c'₂ c₀₂ :=
                  mem_of_mem_pathEdges hmem₂ (Sym2.mem_mk_left u₁ u₂)
                exact hdisj u₁ hu₁_1 hu₁_2
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · rw [Finset.not_nonempty_iff_eq_empty] at hS
            rw [hS, Finset.card_empty]
            omega
      _ = 2 * D := by simp [mul_comm]
  calc ∑ e ∈ π.coloredEdges, ∑ v : V, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
          (if e ∈ pathEdges (altPath π v c' c₀) then 1 else 0)
      ≤ ∑ _e ∈ π.coloredEdges, (2 * D) := Finset.sum_le_sum hper_edge
    _ = 2 * D * π.coloredEdges.card := by simp [mul_comm]
    _ ≤ 2 * D * G.edgeFinset.card :=
        Nat.mul_le_mul_left _ (Finset.card_le_card fun e he ↦
          mem_edgeFinset.mpr (π.mem_coloredEdges.mp he).1)

/-- **Lemma 10 (Sinnamon)** (`lem:expected-length`, `main.tex:608-615`, real expectation form):
given a partial `D`-edge-coloring `π` (`G.maxDegree ≤ D`) leaving `ℓ = |π.uncoloredEdges| > 0`
edges uncolored, an arbitrary endpoint choice `ep` for each uncolored edge, and an arbitrary
second color `c₁ e c₀ ≠ c₀`, the expectation of `|E(P_r)|` over a uniformly random uncolored edge
`e` and uniformly random free color `c₀ ∈ freeColors (ep e)` is at most `2 * D * |E(G)| / ℓ`. -/
theorem sinnamon_expected_altPath_length (hD : G.maxDegree ≤ D) (π : PartialEdgeColoring G D)
    (hl : 0 < π.uncoloredEdges.card)
    (ep : π.uncoloredEdges → V) (hep : ∀ e : π.uncoloredEdges, ep e ∈ (e : Sym2 V))
    (c₁ : (e : π.uncoloredEdges) → π.freeColors (ep e) → Fin D)
    (hc₁ : ∀ (e : π.uncoloredEdges) (c₀ : π.freeColors (ep e)), c₁ e c₀ ≠ c₀.1) :
    (1 / (π.uncoloredEdges.card : ℝ)) *
      ∑ e : π.uncoloredEdges,
        (1 / ((π.freeColors (ep e)).card : ℝ)) *
          ∑ c₀ : π.freeColors (ep e),
            ((pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length : ℝ) ≤
      (2 * (D : ℝ) * (G.edgeFinset.card : ℝ)) / (π.uncoloredEdges.card : ℝ) := by
  classical
  have hl_pos : (0 : ℝ) < (π.uncoloredEdges.card : ℝ) := Nat.cast_pos.mpr hl
  -- First bound each inner sum over `c₀` by summing over ALL `c' ≠ c₀`.
  have hstep1 : ∀ e : π.uncoloredEdges,
      (1 / ((π.freeColors (ep e)).card : ℝ)) *
        ∑ c₀ : π.freeColors (ep e),
          ((pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length : ℝ) ≤
      (1 / ((π.freeColors (ep e)).card : ℝ)) *
        ∑ c₀ ∈ π.freeColors (ep e), ∑ c' ∈ Finset.univ.erase c₀,
          ((pathEdges (altPath π (ep e) c' c₀)).length : ℝ) := by
    intro e
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_coe_sort (π.freeColors (ep e))]
    refine Finset.sum_le_sum fun c₀ _ ↦ ?_
    exact Finset.single_le_sum (f := fun c' ↦ ((pathEdges (altPath π (ep e) c' c₀.1)).length : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_erase.mpr ⟨hc₁ e c₀, Finset.mem_univ _⟩)
  -- For each `v : V`, the number of uncolored edges `e` with `ep e = v` is `≤ uncoloredDeg v ≤
  -- |freeColors v|`.
  have hfiber_le : ∀ v : V,
      (Finset.univ.filter fun e : π.uncoloredEdges ↦ ep e = v).card ≤ (π.freeColors v).card := by
    intro v
    have h1 : (Finset.univ.filter fun e : π.uncoloredEdges ↦ ep e = v).card ≤ π.uncoloredDeg v := by
      rw [PartialEdgeColoring.uncoloredDeg_eq_card]
      -- Each `e` with `ep e = v` is `s(v, u)` for a unique uncolored neighbor `u` of `v`.
      have hex_nbr : ∀ e : π.uncoloredEdges, ep e = v →
          ∃ u : V, G.Adj v u ∧ π.color s(v, u) = none ∧ (e : Sym2 V) = s(v, u) := by
        intro e hev
        have hmem := π.mem_uncoloredEdges.mp e.2
        have hve : v ∈ (e : Sym2 V) := hev ▸ hep e
        rcases e with ⟨edge, h_edge⟩
        induction edge using Sym2.ind with
        | _ a b =>
          simp only [Sym2.mem_iff] at hve
          rcases hve with rfl | rfl
          · exact ⟨b, hmem.1, hmem.2, rfl⟩
          · exact ⟨a, hmem.1.symm, by rw [Sym2.eq_swap]; exact hmem.2, Sym2.eq_swap⟩
      refine Finset.card_le_card_of_injOn
        (fun e ↦ if h : ep e = v then (hex_nbr e h).choose else v) ?_ ?_
      · intro e he
        have hev : ep e = v := (Finset.mem_filter.mp he).2
        simp only [hev, ↓reduceDIte]
        have hspec := (hex_nbr e hev).choose_spec
        exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset v _).mpr hspec.1, hspec.2.1⟩
      · intro e₁ he₁ e₂ he₂ heq
        have hev₁ : ep e₁ = v := (Finset.mem_filter.mp he₁).2
        have hev₂ : ep e₂ = v := (Finset.mem_filter.mp he₂).2
        simp only [hev₁, hev₂, ↓reduceDIte] at heq
        have hs₁ := (hex_nbr e₁ hev₁).choose_spec.2.2
        have hs₂ := (hex_nbr e₂ hev₂).choose_spec.2.2
        apply Subtype.ext
        rw [hs₁, hs₂, heq]
    exact h1.trans (π.card_freeColors_ge_uncoloredDeg ((G.degree_le_maxDegree v).trans hD))
  -- Group the sum over `e` by `v = ep e`, cancel `fiber.card / |freeColors v| ≤ 1`, and apply
  -- `sum_altPath_length_le`.
  have hsum_le : ∑ e : π.uncoloredEdges,
      (1 / ((π.freeColors (ep e)).card : ℝ)) *
        ∑ c₀ : π.freeColors (ep e),
          ((pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length : ℝ) ≤
      2 * (D : ℝ) * (G.edgeFinset.card : ℝ) := by
    calc ∑ e : π.uncoloredEdges,
            (1 / ((π.freeColors (ep e)).card : ℝ)) *
              ∑ c₀ : π.freeColors (ep e),
                ((pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length : ℝ)
        ≤ ∑ e : π.uncoloredEdges,
            (1 / ((π.freeColors (ep e)).card : ℝ)) *
              ∑ c₀ ∈ π.freeColors (ep e), ∑ c' ∈ Finset.univ.erase c₀,
                ((pathEdges (altPath π (ep e) c' c₀)).length : ℝ) :=
          Finset.sum_le_sum fun e _ ↦ hstep1 e
      _ = ∑ v : V, ∑ e ∈ Finset.univ.filter (fun e : π.uncoloredEdges ↦ ep e = v),
            (1 / ((π.freeColors v).card : ℝ)) *
              ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
                ((pathEdges (altPath π v c' c₀)).length : ℝ) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := ep) (t := Finset.univ)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
          rw [(Finset.mem_filter.mp he).2]
      _ ≤ ∑ v : V, ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
            ((pathEdges (altPath π v c' c₀)).length : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
          have hnn : 0 ≤ ∑ c₀ ∈ π.freeColors v, ∑ c' ∈ Finset.univ.erase c₀,
              ((pathEdges (altPath π v c' c₀)).length : ℝ) :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
          have hfrac : ((Finset.univ.filter fun e : π.uncoloredEdges ↦ ep e = v).card : ℝ) *
              (1 / ((π.freeColors v).card : ℝ)) ≤ 1 := by
            by_cases h0 : (π.freeColors v).card = 0
            · simp [h0]
            · have hpos : (0 : ℝ) < ((π.freeColors v).card : ℝ) := Nat.cast_pos.mpr (by omega)
              rw [mul_one_div, div_le_one hpos]
              exact Nat.cast_le.mpr (hfiber_le v)
          calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hfrac hnn
            _ = _ := one_mul _
      _ ≤ 2 * (D : ℝ) * (G.edgeFinset.card : ℝ) := by
          exact_mod_cast sum_altPath_length_le G π
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right hsum_le hl_pos.le

/-- `ProbComp` sampler for Sinnamon's Lemma 10: picks an uncolored edge `e` uniformly at random
and a free color `c₀ ∈ freeColors (ep e)` uniformly at random, returning `|E(P_r)|`. -/
noncomputable def sinnamonSample (hD : G.maxDegree ≤ D) (π : PartialEdgeColoring G D)
    (hl : 0 < π.uncoloredEdges.card)
    (ep : π.uncoloredEdges → V) (hep : ∀ e : π.uncoloredEdges, ep e ∈ (e : Sym2 V))
    (c₁ : (e : π.uncoloredEdges) → π.freeColors (ep e) → Fin D) : ProbComp ℕ :=
  have : Nonempty π.uncoloredEdges := (Finset.card_pos.mp hl).to_subtype
  PFunctor.FreeM.bind (ProbComp.uniform π.uncoloredEdges) fun e ↦
    have hfree_ne : (π.freeColors (ep e)).Nonempty := by
      have hmem := π.mem_uncoloredEdges.mp e.2
      have hve := hep e
      rcases e with ⟨edge, h_edge⟩
      induction edge using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hve
        rcases hve with h1 | h2
        · rw [h1]
          exact π.freeColors_nonempty_of_uncolored hmem.1 hmem.2
            ((G.degree_le_maxDegree a).trans hD)
        · rw [h2]
          exact π.freeColors_nonempty_of_uncolored hmem.1.symm (by rw [Sym2.eq_swap]; exact hmem.2)
            ((G.degree_le_maxDegree b).trans hD)
    have : Nonempty (π.freeColors (ep e)) := hfree_ne.to_subtype
    PFunctor.FreeM.bind (ProbComp.uniform (π.freeColors (ep e))) fun c₀ ↦
      pure (pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length

/-- **Lemma 10 (Sinnamon)** (`lem:expected-length`, `main.tex:608-615`, `ProbComp.expect` form):
the expected alternating-path length under `sinnamonSample` is at most `2 * D * |E(G)| / ℓ`. -/
theorem sinnamon_expected_altPath_length_probComp (hD : G.maxDegree ≤ D)
    (π : PartialEdgeColoring G D) (hl : 0 < π.uncoloredEdges.card)
    (ep : π.uncoloredEdges → V) (hep : ∀ e : π.uncoloredEdges, ep e ∈ (e : Sym2 V))
    (c₁ : (e : π.uncoloredEdges) → π.freeColors (ep e) → Fin D)
    (hc₁ : ∀ (e : π.uncoloredEdges) (c₀ : π.freeColors (ep e)), c₁ e c₀ ≠ c₀.1) :
    (ProbComp.expect (sinnamonSample G hD π hl ep hep c₁) (fun k ↦ (k : ℝ≥0∞))).toReal ≤
      (2 * (D : ℝ) * (G.edgeFinset.card : ℝ)) / (π.uncoloredEdges.card : ℝ) := by
  have : Nonempty π.uncoloredEdges := (Finset.card_pos.mp hl).to_subtype
  have hexp : (ProbComp.expect (sinnamonSample G hD π hl ep hep c₁)
      (fun k ↦ (k : ℝ≥0∞))).toReal =
      (1 / (π.uncoloredEdges.card : ℝ)) *
        ∑ e : π.uncoloredEdges,
          (1 / ((π.freeColors (ep e)).card : ℝ)) *
            ∑ c₀ : π.freeColors (ep e),
              ((pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length : ℝ) := by
    unfold sinnamonSample
    rw [ProbComp.expect, ProbComp.eval_freeMBind, tsum_bind_mul, ProbComp.eval_uniform]
    have hfree_ne_all : ∀ e : π.uncoloredEdges, (π.freeColors (ep e)).Nonempty := by
      intro e
      have hmem := π.mem_uncoloredEdges.mp e.2
      have hve := hep e
      rcases e with ⟨edge, h_edge⟩
      induction edge using Sym2.ind with
      | _ a b =>
        simp only [Sym2.mem_iff] at hve
        rcases hve with h1 | h2
        · rw [h1]; exact π.freeColors_nonempty_of_uncolored hmem.1 hmem.2
            ((G.degree_le_maxDegree a).trans hD)
        · rw [h2]; exact π.freeColors_nonempty_of_uncolored hmem.1.symm
            (by rw [Sym2.eq_swap]; exact hmem.2) ((G.degree_le_maxDegree b).trans hD)
    have hinner : ∀ e : π.uncoloredEdges,
        let _ : Nonempty (π.freeColors (ep e)) := (hfree_ne_all e).to_subtype
        (∑' a, (ProbComp.eval (PFunctor.FreeM.bind (ProbComp.uniform (π.freeColors (ep e)))
          fun c₀ ↦ pure (pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length)) a *
            (a : ℝ≥0∞)) =
        (∑ c₀ : π.freeColors (ep e),
          ((pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length : ℝ≥0∞)) /
            ((π.freeColors (ep e)).card : ℝ≥0∞) := by
      intro e
      dsimp only
      have : Nonempty (π.freeColors (ep e)) := (hfree_ne_all e).to_subtype
      rw [ProbComp.eval_freeMBind, tsum_bind_mul, ProbComp.eval_uniform, tsum_fintype]
      simp only [ProbComp.eval_pure, uniformOfFintype_apply, Fintype.card_coe]
      have hpure : ∀ c₀ : π.freeColors (ep e),
          (∑' a, (PMF.pure (pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length) a * (a : ℝ≥0∞)) =
            ((pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length : ℝ≥0∞) := by
        intro c₀; classical
        rw [tsum_eq_single (pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length
          fun b hb ↦ by
            rw [PMF.pure_apply]
            split_ifs
            · omega
            · exact zero_mul _]
        simp
      simp_rw [hpure]
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]
    have htsum_eq : (∑' e : π.uncoloredEdges,
        (uniformOfFintype π.uncoloredEdges) e *
          (∑' a, (ProbComp.eval
            (let _ : Nonempty (π.freeColors (ep e)) := (hfree_ne_all e).to_subtype
            PFunctor.FreeM.bind (ProbComp.uniform (π.freeColors (ep e)))
              fun c₀ ↦ pure (pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length)) a *
              (a : ℝ≥0∞))) =
        ∑' e : π.uncoloredEdges,
          (uniformOfFintype π.uncoloredEdges) e *
            ((∑ c₀ : π.freeColors (ep e),
              ((pathEdges (altPath π (ep e) (c₁ e c₀) c₀.1)).length : ℝ≥0∞)) /
                ((π.freeColors (ep e)).card : ℝ≥0∞)) := by
      congr 1; funext e; congr 1; exact hinner e
    rw [show (∑' a : π.uncoloredEdges, _) = _ from htsum_eq]
    rw [tsum_fintype]
    simp only [uniformOfFintype_apply, Fintype.card_coe]
    rw [← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      one_div, ENNReal.toReal_sum]
    · congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_sum, one_div, inv_mul_eq_div]
      · simp only [ENNReal.toReal_natCast]
      · intro c₀ _; exact ENNReal.natCast_ne_top _
    · intro e _
      exact ENNReal.div_ne_top (ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.natCast_ne_top _)
        (by
          have hmem := π.mem_uncoloredEdges.mp e.2
          have hve := hep e
          have hpos : 0 < (π.freeColors (ep e)).card := by
            rw [Finset.card_pos]
            rcases e with ⟨edge, h_edge⟩
            induction edge using Sym2.ind with
            | _ a b =>
              simp only [Sym2.mem_iff] at hve
              rcases hve with h1 | h2
              · rw [h1]; exact π.freeColors_nonempty_of_uncolored hmem.1 hmem.2
                  ((G.degree_le_maxDegree a).trans hD)
              · rw [h2]; exact π.freeColors_nonempty_of_uncolored hmem.1.symm
                  (by rw [Sym2.eq_swap]; exact hmem.2) ((G.degree_le_maxDegree b).trans hD)
          exact Nat.cast_ne_zero.mpr hpos.ne')
  rw [hexp]
  exact sinnamon_expected_altPath_length G hD π hl ep hep c₁ hc₁

/-- Compiling witness for `## Formalization Notes` regarding the notation typo in `main.tex:611`
("let `c₀` be a random color of `π(x)`" instead of `free(x)`, whereas `main.tex:748` explicitly
samples from the list of free colors): on `K₂` with its single edge uncolored, `π.usedColors x`
is empty (`∅`) while `π.freeColors x` is nonempty. -/
theorem sinnamon_usedColor_typo_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let π : PartialEdgeColoring G 1 := PartialEdgeColoring.empty G 1
    G.maxDegree = 1 ∧
    π.uncoloredEdges.card = 1 ∧
    π.usedColors 0 = ∅ ∧
    (π.freeColors 0).Nonempty := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · rw [PartialEdgeColoring.uncoloredEdges_empty]; decide
  · exact PartialEdgeColoring.usedColors_empty 1 0
  · exact ⟨0, by
      rw [PartialEdgeColoring.mem_freeColors, PartialEdgeColoring.usedColors_empty]; simp⟩

end SinnamonLemma

section MultiplicativeAzuma

/-- Elementary convexity inequality: for `c > 0`, `s ≥ 0`, and `x ∈ [0, c]`,
`exp (s * x) ≤ 1 + ((exp (s * c) - 1) / c) * x`. -/
theorem exp_mul_le_linear_on_Icc {c s x : ℝ} (hc : 0 < c) (hx0 : 0 ≤ x) (hxc : x ≤ c) :
    Real.exp (s * x) ≤ 1 + ((Real.exp (s * c) - 1) / c) * x := by
  have ht0 : 0 ≤ x / c := div_nonneg hx0 hc.le
  have ht1 : 0 ≤ 1 - x / c := sub_nonneg.mpr ((div_le_one hc).mpr hxc)
  have hsum : (1 - x / c) + x / c = 1 := by ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (s * c)) ht1 ht0 hsum
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have heq1 : x / c * (s * c) = s * x := by field_simp [hc.ne']
  have heq2 : (1 - x / c) + x / c * Real.exp (s * c) = 1 + ((Real.exp (s * c) - 1) / c) * x := by
    field_simp [hc.ne']
    ring
  rw [heq1, heq2] at hconv
  exact hconv

/-- Elementary Padé/Chernoff inequality: for every `δ ≥ 0`,
`δ^2 / (2 + δ) ≤ (1 + δ) * log (1 + δ) - δ`. -/
theorem sq_div_two_add_le_chernoff_rate {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let f : ℝ → ℝ := fun t ↦ (1 + t) * Real.log (1 + t) - t - t ^ 2 / (2 + t)
  let df : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t ^ 2 + 4 * t) / (2 + t) ^ 2
  have hderiv_df : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt df ((t ^ 3 + 6 * t ^ 2 + 4 * t) / ((1 + t) * (2 + t) ^ 3)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : (1 + t) ≠ 0 := by linarith
    have h2 : (2 + t) ≠ 0 := by linarith
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      have := (hasDerivAt_id t).const_add (1 : ℝ)
      simpa using this.log h1
    have hrat : HasDerivAt (fun x ↦ (x ^ 2 + 4 * x) / (2 + x) ^ 2)
        (((2 * t + 4) * (2 + t) ^ 2 - (t ^ 2 + 4 * t) * (2 * (2 + t))) / ((2 + t) ^ 2) ^ 2) t := by
      have hnum : HasDerivAt (fun x ↦ x ^ 2 + 4 * x) (2 * t + 4) t := by
        have hsq : HasDerivAt (fun x ↦ x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hlin : HasDerivAt (fun x ↦ 4 * x) 4 t := by
          simpa using (hasDerivAt_id t).const_mul (4 : ℝ)
        exact hsq.add hlin
      have hden : HasDerivAt (fun x ↦ (2 + x) ^ 2) (2 * (2 + t)) t := by
        have hinner : HasDerivAt (fun x ↦ 2 + x) 1 t := by
          simpa using (hasDerivAt_id t).const_add (2 : ℝ)
        have hpow : HasDerivAt (fun x ↦ (2 + x) ^ 2)
            (((2 : ℕ) : ℝ) * (2 + t) ^ (2 - 1) * 1) t :=
          (hasDerivAt_pow 2 (2 + t)).comp t hinner
        exact hpow.congr_deriv (by simp)
      exact hnum.div hden (pow_ne_zero 2 h2)
    have hsub : HasDerivAt df _ t := hlog.sub hrat
    exact hsub.congr_deriv (by field_simp [h1, h2]; ring)
  have hdf_mono : MonotoneOn df (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv_df t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv_df t (Set.Ioi_subset_Ici_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := Set.Ioi_subset_Ici_self ht
      rw [(hderiv_df t ht0).deriv]
      positivity
  have hdf_nonneg : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ df t := by
    intro t ht
    have h0 : df 0 = 0 := by simp [df]
    rw [← h0]
    exact hdf_mono Set.self_mem_Ici ht ht
  have hderiv_f : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt f (df t) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have h1 : (1 + t) ≠ 0 := by linarith
    have h2 : (2 + t) ≠ 0 := by linarith
    have h1t : HasDerivAt (fun x ↦ 1 + x) 1 t := by
      simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun x ↦ Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using h1t.log h1
    have hprod : HasDerivAt (fun x ↦ (1 + x) * Real.log (1 + x))
        (1 * Real.log (1 + t) + (1 + t) * (1 / (1 + t))) t := h1t.mul hlog
    have hrat : HasDerivAt (fun x ↦ x ^ 2 / (2 + x))
        (((2 * t) * (2 + t) - t ^ 2 * 1) / (2 + t) ^ 2) t := by
      have hsq : HasDerivAt (fun x ↦ x ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      have hden : HasDerivAt (fun x ↦ 2 + x) 1 t := by
        simpa using (hasDerivAt_id t).const_add (2 : ℝ)
      exact hsq.div hden h2
    have hfull : HasDerivAt f _ t := (hprod.sub (hasDerivAt_id t)).sub hrat
    exact hfull.congr_deriv (by dsimp only [df]; field_simp [h1, h2]; ring)
  have hf_mono : MonotoneOn f (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv_f t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      exact (hderiv_f t (Set.Ioi_subset_Ici_self ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht0 : 0 ≤ t := le_of_lt ht
      rw [(hderiv_f t ht0).deriv]
      exact hdf_nonneg t ht0
  have hf_nonneg : 0 ≤ f δ := by
    have h0 : f 0 = 0 := by simp [f]
    rw [← h0]
    exact hf_mono Set.self_mem_Ici hδ hδ
  simp only [f] at hf_nonneg
  linarith

/-- MGF induction for multiplicative Azuma along `Cslib.Probability.PMF.seqProcess`. -/
private theorem seqProcess_mult_mgf_le {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X : ∀ k : ℕ, (Fin (k + 1) → α) → ℝ) (a : ℕ → ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ (n : ℕ),
      (∀ k < n, ∀ h ∈ (seqProcess step k).support, ∀ x ∈ (step k h).support,
        X k (Fin.snoc h x) ∈ Set.Icc 0 c) →
      (∀ k < n, ∀ h ∈ (seqProcess step k).support,
        ∑' x : α, ((step k h) x).toReal * X k (Fin.snoc h x) ≤ a k) →
      ∀ {s : ℝ}, 0 ≤ s →
        ∑' h : Fin n → α, seqProcess step n h *
            ENNReal.ofReal (Real.exp (s * ∑ k : Fin n,
              X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE (by omega) j)))) ≤
          ENNReal.ofReal (Real.exp (((Real.exp (s * c) - 1) / c) * ∑ k ∈ Finset.range n, a k))
  | 0, _, _, _, _ => by
    rw [seqProcess, tsum_eq_single Fin.elim0 fun h hh ↦
      absurd (Subsingleton.elim h Fin.elim0) hh]
    simp
  | n + 1, hrange, hmean, s, hs => by
    have ih := seqProcess_mult_mgf_le step X a hc n
      (fun k hk ↦ hrange k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hmean k (Nat.lt_succ_of_lt hk)) hs
    rw [seqProcess, tsum_bind_mul]
    have hfac_nn : 0 ≤ (Real.exp (s * c) - 1) / c :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs hc.le))) hc.le
    have hstep : ∀ h : Fin n → α,
        seqProcess step n h *
          (∑' h' : Fin (n + 1) → α, ((step n h).map fun x ↦ Fin.snoc h x) h' *
            ENNReal.ofReal (Real.exp (s * ∑ k : Fin (n + 1),
              X k.1 (fun j : Fin (k.1 + 1) ↦ h' (Fin.castLE (by omega) j))))) ≤
        seqProcess step n h *
          (ENNReal.ofReal (Real.exp (s * ∑ k : Fin n,
              X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE (by omega) j)))) *
            ENNReal.ofReal (Real.exp (((Real.exp (s * c) - 1) / c) * a n))) := by
      intro h
      classical
      by_cases hh : h ∈ (seqProcess step n).support
      · rw [tsum_map_mul]
        refine mul_le_mul_right ?_ _
        have hsplit : ∀ x : α,
            step n h x *
              ENNReal.ofReal (Real.exp (s * ∑ k : Fin (n + 1),
                X k.1 (fun j : Fin (k.1 + 1) ↦
                  Fin.snoc (α := fun _ ↦ α) h x (Fin.castLE k.2 j)))) =
            ENNReal.ofReal (Real.exp (s * ∑ k : Fin n,
                X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE k.2 j)))) *
              (step n h x * ENNReal.ofReal (Real.exp (s * X n (Fin.snoc h x)))) := by
          intro x
          have hsum_snoc : ∑ k : Fin (n + 1),
              X k.1 (fun j : Fin (k.1 + 1) ↦
                Fin.snoc (α := fun _ ↦ α) h x (Fin.castLE k.2 j)) =
              (∑ k : Fin n, X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE k.2 j))) +
              X n (Fin.snoc h x) := by
            rw [Fin.sum_univ_castSucc]
            congr 1
            · refine Finset.sum_congr rfl fun k _ ↦ ?_
              congr 1; funext j
              have hlt : (j : ℕ) < n := Nat.lt_of_lt_of_le j.2 k.2
              have hcast : Fin.castLE (k.castSucc).2 j = Fin.castSucc ⟨j.1, hlt⟩ := by
                ext; rfl
              rw [hcast, Fin.snoc_castSucc]
              rfl
          rw [hsum_snoc, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le,
            mul_left_comm]
        simp_rw [hsplit]
        rw [ENNReal.tsum_mul_left]
        refine mul_le_mul_right ?_ _
        -- Bound `∑' x, step n h x * ofReal (exp (s * X n (snoc h x)))`!
        have hlin : ∑' x : α, step n h x * ENNReal.ofReal (Real.exp (s * X n (Fin.snoc h x))) ≤
            ∑' x : α, step n h x *
              ENNReal.ofReal (1 + ((Real.exp (s * c) - 1) / c) * X n (Fin.snoc h x)) := by
          refine tsum_le_tsum fun x ↦ ?_
          by_cases hx : x ∈ (step n h).support
          · have hxr := hrange n (Nat.lt_succ_self n) h hh x hx
            exact mul_le_mul_right (ENNReal.ofReal_le_ofReal
              (exp_mul_le_linear_on_Icc hc hxr.1 hxr.2)) _
          · rw [((step n h).apply_eq_zero_iff x).mpr hx, zero_mul, zero_mul]
        have hsum_lin :
            ∑' x : α, step n h x *
              ENNReal.ofReal (1 + ((Real.exp (s * c) - 1) / c) * X n (Fin.snoc h x)) =
            ENNReal.ofReal (1 + ((Real.exp (s * c) - 1) / c) *
              ∑' x : α, ((step n h) x).toReal * X n (Fin.snoc h x)) := by
          have hnn : ∀ x ∈ (step n h).support, 0 ≤ X n (Fin.snoc h x) :=
            fun x hx ↦ (hrange n (Nat.lt_succ_self n) h hh x hx).1
          have hbd : ∀ x ∈ (step n h).support, |X n (Fin.snoc h x)| ≤ c := fun x hx ↦ by
            have hxr := hrange n (Nat.lt_succ_self n) h hh x hx
            rw [abs_of_nonneg hxr.1]; exact hxr.2
          have hsumm : Summable fun x : α ↦ ((step n h) x).toReal * X n (Fin.snoc h x) :=
            summable_toReal_mul_of_abs_le (step n h) (fun x ↦ X n (Fin.snoc h x)) hbd
          have htsum_nn : 0 ≤ ∑' x : α, ((step n h) x).toReal * X n (Fin.snoc h x) := by
            refine tsum_nonneg fun x ↦ ?_
            by_cases hx : x ∈ (step n h).support
            · exact mul_nonneg ENNReal.toReal_nonneg (hnn x hx)
            · rw [((step n h).apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, zero_mul]
          have hsplit_term : ∀ x : α,
              step n h x *
                ENNReal.ofReal (1 + ((Real.exp (s * c) - 1) / c) * X n (Fin.snoc h x)) =
              step n h x +
                ENNReal.ofReal ((Real.exp (s * c) - 1) / c) *
                  (step n h x * ENNReal.ofReal (X n (Fin.snoc h x))) := by
            intro x
            by_cases hx : x ∈ (step n h).support
            · rw [ENNReal.ofReal_add zero_le_one (mul_nonneg hfac_nn (hnn x hx)),
                ENNReal.ofReal_one, ENNReal.ofReal_mul hfac_nn, mul_add, mul_one, mul_left_comm]
            · rw [((step n h).apply_eq_zero_iff x).mpr hx, zero_mul, zero_mul, mul_zero, add_zero]
          simp_rw [hsplit_term]
          rw [tsum_add, (step n h).tsum_coe, ENNReal.tsum_mul_left]
          have hterm_ofReal : ∑' x : α, step n h x * ENNReal.ofReal (X n (Fin.snoc h x)) =
              ENNReal.ofReal (∑' x : α, ((step n h) x).toReal * X n (Fin.snoc h x)) := by
            rw [ENNReal.ofReal_tsum_of_nonneg (fun x ↦ by
              by_cases hx : x ∈ (step n h).support
              · exact mul_nonneg ENNReal.toReal_nonneg (hnn x hx)
              · rw [((step n h).apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, zero_mul]) hsumm]
            refine tsum_congr fun x ↦ ?_
            by_cases hx : x ∈ (step n h).support
            · rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal ((step n h).apply_ne_top x)]
            · rw [((step n h).apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, zero_mul,
                zero_mul, ENNReal.ofReal_zero]
          rw [hterm_ofReal, ← ENNReal.ofReal_mul hfac_nn, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add zero_le_one (mul_nonneg hfac_nn htsum_nn)]
        refine hlin.trans (hsum_lin.le.trans (ENNReal.ofReal_le_ofReal ?_))
        have hmu := hmean n (Nat.lt_succ_self n) h hh
        calc 1 + ((Real.exp (s * c) - 1) / c) *
              ∑' x : α, ((step n h) x).toReal * X n (Fin.snoc h x)
            ≤ 1 + ((Real.exp (s * c) - 1) / c) * a n := by
              linarith [mul_le_mul_of_nonneg_left hmu hfac_nn]
          _ ≤ Real.exp (((Real.exp (s * c) - 1) / c) * a n) := by
              linarith [Real.add_one_le_exp (((Real.exp (s * c) - 1) / c) * a n)]
      · rw [((seqProcess step n).apply_eq_zero_iff h).mpr hh, zero_mul, zero_mul]
    calc ∑' h : Fin n → α, seqProcess step n h *
            ∑' h' : Fin (n + 1) → α, ((step n h).map fun x ↦ Fin.snoc h x) h' *
              ENNReal.ofReal (Real.exp (s * ∑ k : Fin (n + 1),
                X k.1 (fun j : Fin (k.1 + 1) ↦ h' (Fin.castLE (by omega) j))))
        ≤ ∑' h : Fin n → α, seqProcess step n h *
            (ENNReal.ofReal (Real.exp (s * ∑ k : Fin n,
              X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE (by omega) j)))) *
              ENNReal.ofReal (Real.exp (((Real.exp (s * c) - 1) / c) * a n))) :=
          tsum_le_tsum hstep
      _ = (∑' h : Fin n → α, seqProcess step n h *
            ENNReal.ofReal (Real.exp (s * ∑ k : Fin n,
              X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE (by omega) j))))) *
            ENNReal.ofReal (Real.exp (((Real.exp (s * c) - 1) / c) * a n)) := by
          simp_rw [← mul_assoc, ENNReal.tsum_mul_right]
      _ ≤ ENNReal.ofReal (Real.exp (((Real.exp (s * c) - 1) / c) * ∑ k ∈ Finset.range n, a k)) *
            ENNReal.ofReal (Real.exp (((Real.exp (s * c) - 1) / c) * a n)) :=
          mul_le_mul_left ih _
      _ = ENNReal.ofReal (Real.exp (((Real.exp (s * c) - 1) / c) *
            ∑ k ∈ Finset.range (n + 1), a k)) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, Finset.sum_range_succ,
            mul_add]

/-- **Theorem (Multiplicative Azuma Inequality, Corollary 6 in Kuszmaul and Qi)**
(`th:azuma`, `main.tex:831-835`, sequential `PMF` form):
if `X_0, ..., X_{n-1} ∈ [0, c]` (`c > 0`) along `seqProcess step` satisfy conditional expectation
`E[X_k | prefix_k] ≤ a_k` and `μ = ∑_{k < n} a_k`, then for every `δ > 0`,
`Pr[∑_{k < n} X_k ≥ (1 + δ) * μ] ≤ exp (- δ^2 * μ / ((2 + δ) * c))`. -/
theorem multiplicative_azuma_seqProcess {α : Type*}
    (step : ∀ t : ℕ, (Fin t → α) → PMF α)
    (X : ∀ k : ℕ, (Fin (k + 1) → α) → ℝ) (a : ℕ → ℝ) {c : ℝ} (hc : 0 < c) (n : ℕ)
    (hrange : ∀ k < n, ∀ h ∈ (seqProcess step k).support, ∀ x ∈ (step k h).support,
      X k (Fin.snoc h x) ∈ Set.Icc 0 c)
    (hmean : ∀ k < n, ∀ h ∈ (seqProcess step k).support,
      ∑' x : α, ((step k h) x).toReal * X k (Fin.snoc h x) ≤ a k)
    {δ : ℝ} (hδ : 0 < δ) :
    let μ := ∑ k ∈ Finset.range n, a k
    ((seqProcess step n).toOuterMeasure
      {h | (1 + δ) * μ ≤ ∑ k : Fin n,
        X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE (by omega) j))}).toReal ≤
      Real.exp (-(δ ^ 2 * μ / ((2 + δ) * c))) := by
  intro μ
  have hμ_nn : 0 ≤ μ := by
    refine Finset.sum_nonneg fun k hk ↦ ?_
    obtain ⟨h₀, hh₀⟩ := (seqProcess step k).support_nonempty
    have hle := hmean k (Finset.mem_range.mp hk) h₀ hh₀
    have hnn : 0 ≤ ∑' x : α, ((step k h₀) x).toReal * X k (Fin.snoc h₀ x) := by
      refine tsum_nonneg fun x ↦ ?_
      by_cases hx : x ∈ (step k h₀).support
      · exact mul_nonneg ENNReal.toReal_nonneg (hrange k (Finset.mem_range.mp hk) h₀ hh₀ x hx).1
      · rw [((step k h₀).apply_eq_zero_iff x).mpr hx, ENNReal.toReal_zero, zero_mul]
    exact hnn.trans hle
  set s : ℝ := Real.log (1 + δ) / c
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg (by linarith)) hc.le
  set E : Set (Fin n → α) := {h | (1 + δ) * μ ≤ ∑ k : Fin n,
    X k.1 (fun j : Fin (k.1 + 1) ↦ h (Fin.castLE (by omega) j))}
  have hmarkov : (seqProcess step n).toOuterMeasure E *
      ENNReal.ofReal (Real.exp (s * ((1 + δ) * μ))) ≤
      ENNReal.ofReal (Real.exp (((Real.exp (s * c) - 1) / c) * μ)) := by
    rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
    refine (tsum_le_tsum fun h ↦ ?_).trans (seqProcess_mult_mgf_le step X a hc n hrange hmean hs)
    classical
    by_cases hh : h ∈ E
    · rw [Set.indicator_of_mem hh]
      exact mul_le_mul_right
        (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hh hs))) _
    · rw [Set.indicator_of_notMem hh, zero_mul]
      exact zero_le
  have hdiv : ((seqProcess step n).toOuterMeasure E).toReal ≤
      Real.exp (((Real.exp (s * c) - 1) / c) * μ - s * ((1 + δ) * μ)) := by
    have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
      ENNReal.toReal_ofReal (Real.exp_pos _).le] at hm
    rwa [Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
  refine hdiv.trans (Real.exp_le_exp.mpr ?_)
  have hsc : Real.exp (s * c) = 1 + δ := by
    have hmul : s * c = Real.log (1 + δ) := div_mul_cancel₀ _ hc.ne'
    rw [hmul, Real.exp_log (by linarith)]
  rw [hsc]
  have hrate := sq_div_two_add_le_chernoff_rate hδ.le
  have hrew : ((1 + δ - 1) / c) * μ - s * ((1 + δ) * μ) =
      -(((1 + δ) * Real.log (1 + δ) - δ) * μ / c) := by
    dsimp only [s]
    field_simp [hc.ne']
    ring
  rw [hrew]
  have h2d : 0 < 2 + δ := by linarith
  have hineq : δ ^ 2 * μ / ((2 + δ) * c) ≤ ((1 + δ) * Real.log (1 + δ) - δ) * μ / c := by
    rw [show δ ^ 2 * μ / ((2 + δ) * c) = (δ ^ 2 / (2 + δ)) * μ / c by
      field_simp [hc.ne', h2d.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hμ_nn) hc.le
  linarith

/-- MGF induction for multiplicative Azuma on a probability space with a filtration. -/
private theorem measure_mult_mgf_le {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) :
    ∀ (n : ℕ),
      (∀ i < n, StronglyMeasurable[ℱ (i + 1)] (X i)) →
      (∀ i < n, ∀ ω, X i ω ∈ Set.Icc 0 c) →
      (∀ i < n, P[X i | ℱ i] ≤ᵐ[P] fun _ ↦ a i) →
      ∀ {s : ℝ}, 0 ≤ s →
        ∫ ω, Real.exp (s * ∑ i ∈ Finset.range n, X i ω) ∂P ≤
          Real.exp (((Real.exp (s * c) - 1) / c) * ∑ i ∈ Finset.range n, a i)
  | 0, _, _, _, _, _ => by simp
  | n + 1, hmeas, hrange, hcond, s, hs => by
    have ih := measure_mult_mgf_le ℱ X a hc n
      (fun i hi ↦ hmeas i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hrange i (Nat.lt_succ_of_lt hi))
      (fun i hi ↦ hcond i (Nat.lt_succ_of_lt hi)) hs
    have hfac_nn : 0 ≤ (Real.exp (s * c) - 1) / c :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs hc.le))) hc.le
    set Z : Ω → ℝ := fun ω ↦ Real.exp (s * ∑ i ∈ Finset.range n, X i ω)
    have hZ_meas : StronglyMeasurable[ℱ n] Z := by
      have hsum_m : StronglyMeasurable[ℱ n] (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) := by
        have h := Finset.stronglyMeasurable_sum (Finset.range n) fun i hi ↦
          (hmeas i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).mono
            (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi)))
        have heq : (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i := by
          funext ω; exact (Finset.sum_apply ω (Finset.range n) X).symm
        rw [heq]; exact h
      exact Real.continuous_exp.comp_stronglyMeasurable (hsum_m.const_mul s)
    have hZ_nn : ∀ ω, 0 ≤ Z ω := fun _ ↦ (Real.exp_pos _).le
    have hZ_bd : ∀ ω, Z ω ≤ Real.exp (s * (n * c)) := by
      intro ω
      apply Real.exp_le_exp.mpr
      refine mul_le_mul_of_nonneg_left ?_ hs
      calc ∑ i ∈ Finset.range n, X i ω
          ≤ ∑ _i ∈ Finset.range n, c :=
            Finset.sum_le_sum fun i hi ↦ (hrange i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)) ω).2
        _ = n * c := by simp
    have hXn_meas : StronglyMeasurable[m0] (X n) :=
      (hmeas n (Nat.lt_succ_self n)).mono (ℱ.le (n + 1))
    have hXn_int : Integrable (X n) P := by
      refine Integrable.of_bound hXn_meas.aestronglyMeasurable c
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hrange n (Nat.lt_succ_self n) ω).1]
      exact (hrange n (Nat.lt_succ_self n) ω).2
    have hZ_int : Integrable Z P := by
      refine Integrable.of_bound (hZ_meas.mono (ℱ.le n)).aestronglyMeasurable
        (Real.exp (s * (n * c))) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω)]
      exact hZ_bd ω
    have hZX_int : Integrable (fun ω ↦ Z ω * X n ω) P := by
      refine Integrable.of_bound
        ((hZ_meas.mono (ℱ.le n)).mul hXn_meas).aestronglyMeasurable
        (Real.exp (s * (n * c)) * c) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ_nn ω),
        abs_of_nonneg (hrange n (Nat.lt_succ_self n) ω).1]
      exact mul_le_mul (hZ_bd ω) (hrange n (Nat.lt_succ_self n) ω).2
        (hrange n (Nat.lt_succ_self n) ω).1 (Real.exp_pos _).le
    have hfull_int : Integrable (fun ω ↦ Z ω * Real.exp (s * X n ω)) P := by
      refine Integrable.of_bound
        ((hZ_meas.mono (ℱ.le n)).mul
          (Real.continuous_exp.comp_stronglyMeasurable (hXn_meas.const_mul s))).aestronglyMeasurable
        (Real.exp (s * (n * c)) * Real.exp (s * c)) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hZ_nn ω), abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul (hZ_bd ω) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (hrange n (Nat.lt_succ_self n) ω).2 hs))
        (Real.exp_pos _).le (Real.exp_pos _).le
    have hsplit : (fun ω ↦ Real.exp (s * ∑ i ∈ Finset.range (n + 1), X i ω)) =
        fun ω ↦ Z ω * Real.exp (s * X n ω) := by
      funext ω; rw [Finset.sum_range_succ, mul_add, Real.exp_add]
    rw [hsplit]
    have hpt : ∀ ω, Z ω * Real.exp (s * X n ω) ≤
        Z ω + ((Real.exp (s * c) - 1) / c) * (Z ω * X n ω) := by
      intro ω
      have hxr := hrange n (Nat.lt_succ_self n) ω
      have hle := mul_le_mul_of_nonneg_left
        (exp_mul_le_linear_on_Icc (s := s) hc hxr.1 hxr.2) (hZ_nn ω)
      linarith
    have hcond_mul : ∫ ω, Z ω * X n ω ∂P ≤ a n * ∫ ω, Z ω ∂P := by
      have hpull := condExp_mul_of_stronglyMeasurable_left hZ_meas hZX_int hXn_int
      have hce_int : Integrable (fun ω ↦ Z ω * (P[X n | ℱ n] ω)) P := by
        exact integrable_condExp.congr hpull
      have hint_eq : ∫ ω, Z ω * X n ω ∂P = ∫ ω, Z ω * (P[X n | ℱ n] ω) ∂P := by
        rw [← integral_condExp (ℱ.le n)]
        exact integral_congr_ae hpull
      rw [hint_eq]
      have hae : (fun ω ↦ Z ω * (P[X n | ℱ n] ω)) ≤ᵐ[P] fun ω ↦ a n * Z ω := by
        filter_upwards [hcond n (Nat.lt_succ_self n)] with ω hω
        rw [mul_comm (a n) (Z ω)]
        exact mul_le_mul_of_nonneg_left hω (hZ_nn ω)
      calc ∫ ω, Z ω * (P[X n | ℱ n] ω) ∂P
          ≤ ∫ ω, a n * Z ω ∂P := integral_mono_ae hce_int (hZ_int.const_mul (a n)) hae
        _ = a n * ∫ ω, Z ω ∂P := integral_const_mul _ _
    have hstep_int : ∫ ω, Z ω * Real.exp (s * X n ω) ∂P ≤
        Real.exp (((Real.exp (s * c) - 1) / c) * a n) * ∫ ω, Z ω ∂P := by
      have hlin_int : ∫ ω, Z ω * Real.exp (s * X n ω) ∂P ≤
          (∫ ω, Z ω ∂P) + ((Real.exp (s * c) - 1) / c) * (∫ ω, Z ω * X n ω ∂P) := by
        calc ∫ ω, Z ω * Real.exp (s * X n ω) ∂P
            ≤ ∫ ω, (Z ω + ((Real.exp (s * c) - 1) / c) * (Z ω * X n ω)) ∂P :=
              integral_mono hfull_int (hZ_int.add (hZX_int.const_mul _)) hpt
          _ = (∫ ω, Z ω ∂P) + ((Real.exp (s * c) - 1) / c) * (∫ ω, Z ω * X n ω ∂P) := by
              rw [integral_add hZ_int (hZX_int.const_mul _), integral_const_mul]
      have hZ_int_nn : 0 ≤ ∫ ω, Z ω ∂P := integral_nonneg hZ_nn
      calc ∫ ω, Z ω * Real.exp (s * X n ω) ∂P
          ≤ (∫ ω, Z ω ∂P) + ((Real.exp (s * c) - 1) / c) * (a n * ∫ ω, Z ω ∂P) :=
            hlin_int.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcond_mul hfac_nn))
        _ = (1 + ((Real.exp (s * c) - 1) / c) * a n) * ∫ ω, Z ω ∂P := by ring
        _ ≤ Real.exp (((Real.exp (s * c) - 1) / c) * a n) * ∫ ω, Z ω ∂P :=
            mul_le_mul_of_nonneg_right
              (by linarith [Real.add_one_le_exp (((Real.exp (s * c) - 1) / c) * a n)]) hZ_int_nn
    calc ∫ ω, Z ω * Real.exp (s * X n ω) ∂P
        ≤ Real.exp (((Real.exp (s * c) - 1) / c) * a n) * ∫ ω, Z ω ∂P := hstep_int
      _ ≤ Real.exp (((Real.exp (s * c) - 1) / c) * a n) *
            Real.exp (((Real.exp (s * c) - 1) / c) * ∑ i ∈ Finset.range n, a i) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
      _ = Real.exp (((Real.exp (s * c) - 1) / c) * ∑ i ∈ Finset.range (n + 1), a i) := by
          rw [← Real.exp_add, Finset.sum_range_succ]; congr 1; ring

/-- **Theorem (Corollary 6 in Kuszmaul and Qi)** (`th:azuma`, `main.tex:831-835`, measure-theoretic
filtration form): let `X_0, ..., X_{n-1} ∈ [0, c]` (`c > 0`) be random variables adapted to a
filtration `ℱ` with `E[X_i | ℱ_i] ≤ a_i` a.e. and `μ = ∑_{i < n} a_i`. Then for every `δ > 0`,
`P(∑_{i < n} X_i ≥ (1 + δ) * μ) ≤ exp (- δ^2 * μ / ((2 + δ) * c))`. -/
theorem multiplicative_azuma_measure {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (a : ℕ → ℝ)
    {c : ℝ} (hc : 0 < c) (n : ℕ)
    (hmeas : ∀ i < n, StronglyMeasurable[ℱ (i + 1)] (X i))
    (hrange : ∀ i < n, ∀ ω, X i ω ∈ Set.Icc 0 c)
    (hcond : ∀ i < n, P[X i | ℱ i] ≤ᵐ[P] fun _ ↦ a i)
    {δ : ℝ} (hδ : 0 < δ) :
    let μ := ∑ i ∈ Finset.range n, a i
    P.real {ω | (1 + δ) * μ ≤ ∑ i ∈ Finset.range n, X i ω} ≤
      Real.exp (-(δ ^ 2 * μ / ((2 + δ) * c))) := by
  intro μ
  have hμ_nn : 0 ≤ μ := by
    refine Finset.sum_nonneg fun i hi ↦ ?_
    have hi' := Finset.mem_range.mp hi
    have hXi_int : Integrable (X i) P :=
      Integrable.of_bound ((hmeas i hi').mono (ℱ.le (i + 1))).aestronglyMeasurable c
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hrange i hi' ω).1]; exact (hrange i hi' ω).2)
    have hnn : 0 ≤ ∫ ω, X i ω ∂P := integral_nonneg fun ω ↦ (hrange i hi' ω).1
    have hle : ∫ ω, X i ω ∂P ≤ a i := by
      rw [← integral_condExp (ℱ.le i)]
      calc ∫ ω, (P[X i | ℱ i] ω) ∂P
          ≤ ∫ _ω, a i ∂P := integral_mono_ae integrable_condExp (integrable_const _) (hcond i hi')
        _ = a i := by simp
    exact hnn.trans hle
  set s : ℝ := Real.log (1 + δ) / c
  have hs : 0 ≤ s := div_nonneg (Real.log_nonneg (by linarith)) hc.le
  set E : Set Ω := {ω | (1 + δ) * μ ≤ ∑ i ∈ Finset.range n, X i ω}
  have hsum_meas : StronglyMeasurable[m0] (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) := by
    have h := Finset.stronglyMeasurable_sum (Finset.range n) fun i hi ↦
      (hmeas i (Finset.mem_range.mp hi)).mono (ℱ.le (i + 1))
    have heq : (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) = ∑ i ∈ Finset.range n, X i := by
      funext ω; exact (Finset.sum_apply ω (Finset.range n) X).symm
    rw [heq]; exact h
  have hE_meas : MeasurableSet E :=
    measurableSet_le measurable_const hsum_meas.measurable
  have hexp_int : Integrable (fun ω ↦ Real.exp (s * ∑ i ∈ Finset.range n, X i ω)) P := by
    refine Integrable.of_bound
      (Real.continuous_exp.comp_stronglyMeasurable (hsum_meas.const_mul s)).aestronglyMeasurable
      (Real.exp (s * (n * c))) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.mpr
    refine mul_le_mul_of_nonneg_left ?_ hs
    calc ∑ i ∈ Finset.range n, X i ω
        ≤ ∑ _i ∈ Finset.range n, c :=
          Finset.sum_le_sum fun i hi ↦ (hrange i (Finset.mem_range.mp hi) ω).2
      _ = n * c := by simp
  have hmarkov : Real.exp (s * ((1 + δ) * μ)) * P.real E ≤
      ∫ ω, Real.exp (s * ∑ i ∈ Finset.range n, X i ω) ∂P := by
    have hmul_eq : Real.exp (s * ((1 + δ) * μ)) * P.real E =
        ∫ ω, E.indicator (fun _ ↦ Real.exp (s * ((1 + δ) * μ))) ω ∂P := by
      rw [integral_indicator_const _ hE_meas, smul_eq_mul, mul_comm]
    rw [hmul_eq]
    refine integral_mono (Integrable.indicator (integrable_const _) hE_meas) hexp_int fun ω ↦ ?_
    by_cases hω : ω ∈ E
    · rw [Set.indicator_of_mem hω]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω hs)
    · rw [Set.indicator_of_notMem hω]
      exact (Real.exp_pos _).le
  have hmgf := measure_mult_mgf_le ℱ X a hc n hmeas hrange hcond hs
  have hle_div : P.real E ≤
      Real.exp (((Real.exp (s * c) - 1) / c) * μ - s * ((1 + δ) * μ)) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hmarkov.trans hmgf
  refine hle_div.trans (Real.exp_le_exp.mpr ?_)
  have hsc : Real.exp (s * c) = 1 + δ := by
    have hmul : s * c = Real.log (1 + δ) := div_mul_cancel₀ _ hc.ne'
    rw [hmul, Real.exp_log (by linarith)]
  rw [hsc]
  have hrate := sq_div_two_add_le_chernoff_rate hδ.le
  have hrew : ((1 + δ - 1) / c) * μ - s * ((1 + δ) * μ) =
      -(((1 + δ) * Real.log (1 + δ) - δ) * μ / c) := by
    dsimp only [s]
    field_simp [hc.ne']
    ring
  rw [hrew]
  have h2d : 0 < 2 + δ := by linarith
  have hineq : δ ^ 2 * μ / ((2 + δ) * c) ≤ ((1 + δ) * Real.log (1 + δ) - δ) * μ / c := by
    rw [show δ ^ 2 * μ / ((2 + δ) * c) = (δ ^ 2 / (2 + δ)) * μ / c by
      field_simp [hc.ne', h2d.ne']]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hrate hμ_nn) hc.le
  linarith

end MultiplicativeAzuma

end Papers.arxiv_2401_13839
