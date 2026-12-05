module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Vojtěch Rödl, Marcelo Sales,
   "The $k$-representation number of the random graph", arXiv:2403.01563 (v1),
   https://arxiv.org/abs/2403.01563. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2403_01563.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Deterministic Lower Bound via Fractional Pseudocovers for `arXiv:2403.01563v1`

This module formalizes the deterministic lower-bound pipeline for *The $k$-representation number
of the random graph* (`arXiv:2403.01563v1`) under standard Lean axioms:

- The looser induced-edge bound converting $\binom{x}{2}$ to $x^2 / 2$ with error factor $3$.
- Double-counting bounds for $k$-covers of graphs satisfying Property $\mathscr{P}_1$, yielding
  the small-set lower bound (`claim4_1_small_sets`) and the two polynomial inequalities
  (`claim4_2_cover_relations`).
- $k$-Fractional Pseudocovers (`IsFractionalPseudocover`, `pseudoWeight`,
  `largePseudocoverElems`), embedding of $k$-covers (`claim4_4_cover_to_fpc`,
  `corollary4_5_kCoverNumber_ge_sInf_fpc`), weight-preserving elimination of large elements
  (`claim4_7_balancing_subset`, `claim4_8_eliminate_large`), the universal pseudocover weight
  lower bound (`proposition4_6_fpc_lower_bound`), and the deterministic lower bound on
  $\Phi_k(G)$ (`lemma3_2_lower_bound`).

## Main declarations

- `Papers.«arxiv-2403.01563».looser_inducedEdges_bound`
- `Papers.«arxiv-2403.01563».claim4_1_small_sets`
- `Papers.«arxiv-2403.01563».claim4_2_cover_relations`
- `Papers.«arxiv-2403.01563».pseudoWeight`
- `Papers.«arxiv-2403.01563».largePseudocoverElems`
- `Papers.«arxiv-2403.01563».IsFractionalPseudocover`
- `Papers.«arxiv-2403.01563».claim4_4_cover_to_fpc`
- `Papers.«arxiv-2403.01563».corollary4_5_kCoverNumber_ge_sInf_fpc`
- `Papers.«arxiv-2403.01563».claim4_7_balancing_subset`
- `Papers.«arxiv-2403.01563».claim4_8_eliminate_large`
- `Papers.«arxiv-2403.01563».proposition4_6_fpc_lower_bound`
- `Papers.«arxiv-2403.01563».lemma3_2_lower_bound`

## Source correspondence

- `Section3.tex`: `\label{thm: Lemma3.2}`.
- `Section4.tex`: `\label{eqn: 3.1Approx}`,
  `\label{thm: simpleLB}`, `\label{thm: FCPMotivation}`, `\label{def: FPC}`,
  `\label{thm: FPCKCover}`, Corollary 4.5, Proposition 4.6 (`\label{eqn: FPCLB}`),
  `\label{thm: claim3.6}`, `\label{thm: claim3.7}`.
-/

public section

namespace Papers.arxiv_2403_01563

open Filter Finset Real SimpleGraph

/-! ### 1. Elementary Real, Asymptotic, and Graph-Counting Helpers -/

private lemma half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by
    have := Real.add_one_le_exp (-(1 / 2) : ℝ)
    linarith
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    have hpos : 0 < Real.exp (1 / 2) := Real.exp_pos _
    rw [Real.exp_neg] at h1
    have hmul : (1 / 2 : ℝ) * Real.exp (1 / 2) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h1 hpos.le
      rwa [inv_mul_cancel₀ hpos.ne'] at this
    linarith
  have h3 := Real.log_le_log (Real.exp_pos _) h2
  rwa [Real.log_exp] at h3

private lemma cast_choose_two_eq (x : ℕ) :
    (x.choose 2 : ℝ) = (x : ℝ) * ((x : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  have heven : 2 ∣ x * (x - 1) := by
    rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨m * (m + m - 1), ?_⟩; ring
    · refine ⟨(2 * m + 1) * m, ?_⟩
      have : 2 * m + 1 - 1 = 2 * m := by omega
      rw [this]; ring
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hcast : ((x * (x - 1) / 2 : ℕ) : ℝ) = ((x * (x - 1) : ℕ) : ℝ) / 2 := by
      exact_mod_cast Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0)
    rw [hcast, Nat.cast_mul, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hx), Nat.cast_one]

/-- Looser two-sided edge bound replacing $\binom{x}{2}$ with $x^2 / 2$ and error coefficient
$2$ with $3$, valid for all $n \ge 2$ and $x \ge 1$. -/
theorem looser_inducedEdges_bound {n x : ℕ} {e : ℝ} (hn : 2 ≤ n) (hx : 1 ≤ x)
    (he : InPM e ((1 / 2 : ℝ) * (x.choose 2 : ℝ))
      (2 * Real.sqrt (Real.log n / (x : ℝ)) * (x.choose 2 : ℝ))) :
    InPM e ((1 / 2 : ℝ) * ((x : ℝ) ^ 2 / 2))
      (3 * Real.sqrt (Real.log n / (x : ℝ)) * ((x : ℝ) ^ 2 / 2)) := by
  rw [inPM_iff] at he ⊢
  set δ : ℝ := Real.sqrt (Real.log n / (x : ℝ))
  have hx_pos : (0 : ℝ) < (x : ℝ) := Nat.cast_pos.mpr (by omega)
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hlog : (1 / 2 : ℝ) ≤ Real.log n :=
    half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hδ_nonneg : 0 ≤ δ := Real.sqrt_nonneg _
  have hchoose : (x.choose 2 : ℝ) = (x : ℝ) ^ 2 / 2 - (x : ℝ) / 2 := by
    rw [cast_choose_two_eq]; ring
  have hchoose_le : (x.choose 2 : ℝ) ≤ (x : ℝ) ^ 2 / 2 := by linarith
  have hδx : (1 / 2 : ℝ) ≤ δ * (x : ℝ) := by
    have hsq : (1 / 2 : ℝ) ^ 2 ≤ (δ * (x : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg (by linarith) hx_pos.le)]
      have hdiv : Real.log n / (x : ℝ) * (x : ℝ) ^ 2 = Real.log n * (x : ℝ) := by
        field_simp
      rw [hdiv]
      nlinarith
    nlinarith [mul_nonneg hδ_nonneg hx_pos.le]
  constructor
  · have hlow : (1 / 2 : ℝ) * ((x : ℝ) ^ 2 / 2) - 3 * δ * ((x : ℝ) ^ 2 / 2) ≤
        (1 / 2 : ℝ) * (x.choose 2 : ℝ) - 2 * δ * (x.choose 2 : ℝ) := by
      rw [hchoose]
      nlinarith [mul_nonneg hδ_nonneg hx_pos.le]
    linarith [he.1]
  · have hhigh : (1 / 2 : ℝ) * (x.choose 2 : ℝ) + 2 * δ * (x.choose 2 : ℝ) ≤
        (1 / 2 : ℝ) * ((x : ℝ) ^ 2 / 2) + 3 * δ * ((x : ℝ) ^ 2 / 2) := by
      nlinarith [hchoose_le, sq_nonneg (x : ℝ)]
    linarith [he.2]

private lemma mem_filter_any {α : Type*} {p : α → Prop} (inst : DecidablePred p)
    {s : Finset α} {a : α} :
    a ∈ @Finset.filter α p inst s ↔ a ∈ s ∧ p a :=
  @Finset.mem_filter α p inst s a

private lemma inPM_compl_inducedEdges {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : SatisfiesP1 G) (X : Finset V) :
    InPM (inducedEdges Gᶜ X : ℝ) ((1 / 2 : ℝ) * (X.card.choose 2 : ℝ))
      (2 * Real.sqrt (Real.log (Fintype.card V) / (X.card : ℝ)) * (X.card.choose 2 : ℝ)) := by
  classical
  have hsum : inducedEdges G X + inducedEdges Gᶜ X = X.card.choose 2 := by
    rw [inducedEdges_eq_card_filter_powersetCard, inducedEdges_eq_card_filter_powersetCard]
    have hcompl : ∀ e ∈ X.powersetCard 2,
        (∀ u ∈ e, ∀ v ∈ e, u ≠ v → Gᶜ.Adj u v) ↔
          ¬ (∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v) := by
      intro e he
      rw [Finset.mem_powersetCard] at he
      simp only [SimpleGraph.compl_adj]
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp he.2
      constructor
      · intro h hall
        exact (h a (by simp) b (by simp) hab).2 (hall a (by simp) b (by simp) hab)
      · intro hnot u hu v hv huv
        refine ⟨huv, fun hadj ↦ hnot fun x hx y hy hxy ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv hx hy
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv rfl).elim
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hadj
          · exact hadj.symm
          · exact (hxy rfl).elim
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · exact hadj.symm
          · exact hadj
          · exact (hxy rfl).elim
        · exact (huv rfl).elim
    have hc := Finset.card_filter_add_card_filter_not (s := X.powersetCard 2)
      (fun e ↦ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → G.Adj u v)
    rw [Finset.card_powersetCard] at hc
    refine (congrArg₂ (· + ·) ?_ ?_).trans hc
    · refine Finset.card_bij (fun s _ ↦ s) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro s hs
        rw [mem_filter_any _] at hs ⊢
        exact hs
      · intro s hs
        rw [mem_filter_any _] at hs
        refine ⟨s, ?_, rfl⟩
        rw [mem_filter_any _]
        exact hs
    · refine Finset.card_bij (fun s _ ↦ s) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro s hs
        rw [mem_filter_any _] at hs ⊢
        exact ⟨hs.1, (hcompl s hs.1).mp hs.2⟩
      · intro s hs
        rw [mem_filter_any _] at hs
        refine ⟨s, ?_, rfl⟩
        rw [mem_filter_any _]
        exact ⟨hs.1, (hcompl s hs.1).mpr hs.2⟩
  have hsumR : (inducedEdges Gᶜ X : ℝ) = (X.card.choose 2 : ℝ) - (inducedEdges G X : ℝ) := by
    have : (inducedEdges G X : ℝ) + (inducedEdges Gᶜ X : ℝ) = (X.card.choose 2 : ℝ) := by
      exact_mod_cast hsum
    linarith
  have hP := satisfiesP1_iff.mp hG X
  rw [inPM_iff] at hP ⊢
  rw [hsumR]
  exact ⟨by linarith, by linarith⟩

private lemma inducedEdges_looser_of_p1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 2 ≤ Fintype.card V) (hG : SatisfiesP1 G) (X : Finset V) :
    InPM (inducedEdges G X : ℝ) ((1 / 2 : ℝ) * ((X.card : ℝ) ^ 2 / 2))
      (3 * Real.sqrt (Real.log (Fintype.card V) / (X.card : ℝ)) * ((X.card : ℝ) ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · have hX : X = ∅ := Finset.card_eq_zero.mp h0
    subst hX
    simp [inPM_iff]
  · exact looser_inducedEdges_bound hn hpos (satisfiesP1_iff.mp hG X)

private lemma compl_inducedEdges_looser_of_p1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 2 ≤ Fintype.card V) (hG : SatisfiesP1 G) (X : Finset V) :
    InPM (inducedEdges Gᶜ X : ℝ) ((1 / 2 : ℝ) * ((X.card : ℝ) ^ 2 / 2))
      (3 * Real.sqrt (Real.log (Fintype.card V) / (X.card : ℝ)) * ((X.card : ℝ) ^ 2 / 2)) := by
  rcases Nat.eq_zero_or_pos X.card with h0 | hpos
  · have hX : X = ∅ := Finset.card_eq_zero.mp h0
    subst hX
    simp [inPM_iff]
  · exact looser_inducedEdges_bound hn hpos (inPM_compl_inducedEdges hG X)

private lemma scale_sq_eq {n c : ℕ} (hn : 2 ≤ n) :
    let x := Real.sqrt ((c : ℝ) / (9 * Real.log n))
    (c : ℝ) = 9 * x ^ 2 * Real.log n := by
  intro x
  have hlog : 0 < Real.log n := lt_of_lt_of_le (by norm_num)
    (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn)))
  have hsq : x ^ 2 = (c : ℝ) / (9 * Real.log n) :=
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg c) (by positivity))
  rw [hsq]
  field_simp

private lemma inducedEdges_poly_upper {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 2 ≤ Fintype.card V) (hG : SatisfiesP1 G) (C : Finset V) :
    let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log (Fintype.card V)))
    (inducedEdges G C : ℝ) ≤
      (9 * Real.log (Fintype.card V)) ^ 2 / 2 * (x ^ 3 + x ^ 4 / 2) := by
  intro x
  have hlog : 0 < Real.log (Fintype.card V) := lt_of_lt_of_le (by norm_num)
    (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn)))
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · have hC : C = ∅ := Finset.card_eq_zero.mp h0
    subst hC
    simp [x]
  · have hbound := (inPM_iff.mp (inducedEdges_looser_of_p1 hn hG C)).2
    have hc : (C.card : ℝ) = 9 * x ^ 2 * Real.log (Fintype.card V) := scale_sq_eq hn
    have hc_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hpos
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos hc_pos (by positivity))
    have hsqrt_eq : 3 * Real.sqrt (Real.log (Fintype.card V) / (C.card : ℝ)) = 1 / x := by
      have hsq : (3 * Real.sqrt (Real.log (Fintype.card V) / (C.card : ℝ))) ^ 2 = (1 / x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog.le hc_pos.le), one_div, inv_pow,
          Real.sq_sqrt (div_nonneg hc_pos.le (by positivity))]
        field_simp
        norm_num
      have h1 : 0 ≤ 3 * Real.sqrt (Real.log (Fintype.card V) / (C.card : ℝ)) := by positivity
      have h2 : 0 ≤ 1 / x := by positivity
      nlinarith
    rw [hsqrt_eq, hc] at hbound
    have hring :
        (1 / 2 : ℝ) * ((9 * x ^ 2 * Real.log (Fintype.card V)) ^ 2 / 2) +
          1 / x * ((9 * x ^ 2 * Real.log (Fintype.card V)) ^ 2 / 2) =
        (9 * Real.log (Fintype.card V)) ^ 2 / 2 * (x ^ 3 + x ^ 4 / 2) := by
      field_simp [hx_pos.ne']
      ring
    linarith

private lemma compl_inducedEdges_poly_lower {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hn : 2 ≤ Fintype.card V) (hG : SatisfiesP1 G) (C : Finset V) :
    let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log (Fintype.card V)))
    (9 * Real.log (Fintype.card V)) ^ 2 / 2 * (x ^ 4 / 2 - x ^ 3) ≤
      (inducedEdges Gᶜ C : ℝ) := by
  intro x
  have hlog : 0 < Real.log (Fintype.card V) := lt_of_lt_of_le (by norm_num)
    (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn)))
  rcases Nat.eq_zero_or_pos C.card with h0 | hpos
  · have hC : C = ∅ := Finset.card_eq_zero.mp h0
    subst hC
    simp [x]
  · have hbound := (inPM_iff.mp (compl_inducedEdges_looser_of_p1 hn hG C)).1
    have hc : (C.card : ℝ) = 9 * x ^ 2 * Real.log (Fintype.card V) := scale_sq_eq hn
    have hc_pos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr hpos
    have hx_pos : 0 < x := Real.sqrt_pos.mpr (div_pos hc_pos (by positivity))
    have hsqrt_eq : 3 * Real.sqrt (Real.log (Fintype.card V) / (C.card : ℝ)) = 1 / x := by
      have hsq : (3 * Real.sqrt (Real.log (Fintype.card V) / (C.card : ℝ))) ^ 2 = (1 / x) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog.le hc_pos.le), one_div, inv_pow,
          Real.sq_sqrt (div_nonneg hc_pos.le (by positivity))]
        field_simp
        norm_num
      have h1 : 0 ≤ 3 * Real.sqrt (Real.log (Fintype.card V) / (C.card : ℝ)) := by positivity
      have h2 : 0 ≤ 1 / x := by positivity
      nlinarith
    rw [hsqrt_eq, hc] at hbound
    have hring :
        (1 / 2 : ℝ) * ((9 * x ^ 2 * Real.log (Fintype.card V)) ^ 2 / 2) -
          1 / x * ((9 * x ^ 2 * Real.log (Fintype.card V)) ^ 2 / 2) =
        (9 * Real.log (Fintype.card V)) ^ 2 / 2 * (x ^ 4 / 2 - x ^ 3) := by
      field_simp [hx_pos.ne']
    linarith

private lemma inducedEdges_eq_card_edgeFinset_filter {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (C : Finset V) :
    inducedEdges H C = (H.edgeFinset.filter fun e ↦ ∀ v ∈ e, v ∈ C).card := by
  rw [inducedEdges_eq_card_filter_powersetCard]
  refine (Finset.card_bij (fun e _ ↦ e.toFinset) ?_ ?_ ?_).symm
  · intro e he
    rw [mem_filter_any _, SimpleGraph.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := H.ne_of_adj he.1
      rw [mem_filter_any _, Finset.mem_powersetCard, Sym2.toFinset_mk_eq]
      refine ⟨⟨fun w hw ↦ ?_, Finset.card_pair huv⟩, fun a ha b hb hab ↦ ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw_eq | hw_eq
        · rw [hw_eq]; exact he.2 u (Sym2.mem_mk_left u v)
        · rw [hw_eq]; exact he.2 v (Sym2.mem_mk_right u v)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · exact he.1
        · exact he.1.symm
        · exact (hab rfl).elim
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_filter_any _, SimpleGraph.mem_edgeFinset] at he₁ he₂
    induction e₁ using Sym2.ind with
    | _ a b =>
      induction e₂ using Sym2.ind with
      | _ c d =>
        rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at heq
        have ha : a ∈ ({c, d} : Finset V) := heq ▸ by simp
        have hb : b ∈ ({c, d} : Finset V) := heq ▸ by simp
        have hab : a ≠ b := H.ne_of_adj he₁.1
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact (hab rfl).elim
        · rfl
        · exact Sym2.eq_swap
        · exact (hab rfl).elim
  · intro s hs
    rw [mem_filter_any _, Finset.mem_powersetCard] at hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.1.2
    refine ⟨s(u, v), ?_, Sym2.toFinset_mk_eq⟩
    rw [mem_filter_any _, SimpleGraph.mem_edgeFinset]
    refine ⟨hs.2 u (by simp) v (by simp) huv, fun w hw ↦ ?_⟩
    rw [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact hs.1.1 (by simp)
    · exact hs.1.1 (by simp)

private lemma sum_inducedEdges_eq_sum_edgeCover {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (𝒞 : Multiset (Finset V)) :
    (𝒞.map (inducedEdges H)).sum =
      ∑ e ∈ H.edgeFinset, (𝒞.filter fun C ↦ ∀ v ∈ e, v ∈ C).card := by
  induction 𝒞 using Multiset.induction_on with
  | empty => simp
  | cons C 𝒞 ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, inducedEdges_eq_card_edgeFinset_filter]
    have hsplit : ∀ e ∈ H.edgeFinset,
        ((C ::ₘ 𝒞).filter fun D ↦ ∀ v ∈ e, v ∈ D).card =
          (if ∀ v ∈ e, v ∈ C then 1 else 0) + (𝒞.filter fun D ↦ ∀ v ∈ e, v ∈ D).card := by
      intro e _
      rw [Multiset.filter_cons]
      split_ifs <;> simp [Nat.add_comm]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_boole, Nat.cast_id]

private lemma kCover_sum_inducedEdges_ge {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Multiset (Finset V)} (h𝒞 : IsKCover G k 𝒞) :
    k * inducedEdges G Finset.univ ≤ (𝒞.map (inducedEdges G)).sum := by
  classical
  rw [inducedEdges_univ, sum_inducedEdges_eq_sum_edgeCover]
  calc k * G.edgeFinset.card
      = ∑ _e ∈ G.edgeFinset, k := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ G.edgeFinset, (𝒞.filter fun C ↦ ∀ v ∈ e, v ∈ C).card := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := G.ne_of_adj he
          have hge := ((isKCover_iff.mp h𝒞) huv).1 he
          rw [pairCoverCount_eq_card_filter] at hge
          have heq : (𝒞.filter fun C ↦ ∀ w ∈ s(u, v), w ∈ C) =
              𝒞.filter fun C ↦ u ∈ C ∧ v ∈ C :=
            Multiset.filter_congr fun C _ ↦ by
              simp only [Sym2.mem_iff]
              exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
                fun ⟨hu, hv⟩ w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
          rwa [heq]

private lemma kCover_sum_compl_inducedEdges_le {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Multiset (Finset V)} (h𝒞 : IsKCover G k 𝒞) :
    (𝒞.map (inducedEdges Gᶜ)).sum ≤ (k - 1) * inducedEdges Gᶜ Finset.univ := by
  classical
  rw [inducedEdges_univ, sum_inducedEdges_eq_sum_edgeCover]
  calc ∑ e ∈ Gᶜ.edgeFinset, (𝒞.filter fun C ↦ ∀ v ∈ e, v ∈ C).card
      ≤ ∑ _e ∈ Gᶜ.edgeFinset, (k - 1) := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := Gᶜ.ne_of_adj he
          have hnadj : ¬ G.Adj u v := he.2
          have hlt := ((isKCover_iff.mp h𝒞) huv).2 hnadj
          rw [pairCoverCount_eq_card_filter] at hlt
          have heq : (𝒞.filter fun C ↦ ∀ w ∈ s(u, v), w ∈ C) =
              𝒞.filter fun C ↦ u ∈ C ∧ v ∈ C :=
            Multiset.filter_congr fun C _ ↦ by
              simp only [Sym2.mem_iff]
              exact ⟨fun h ↦ ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩,
                fun ⟨hu, hv⟩ w hw ↦ hw.elim (fun h ↦ h ▸ hu) (fun h ↦ h ▸ hv)⟩
          rw [heq]
          exact Nat.le_sub_one_of_lt hlt
    _ = (k - 1) * Gᶜ.edgeFinset.card := by simp [Nat.mul_comm]

private lemma exists_lowerBound_threshold (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, 2 ≤ n₁ ∧ ∀ n k : ℕ, n₁ ≤ n → 1 < k →
      (k : ℝ) < (n : ℝ) ^ ((1 / 2 : ℝ) - ε) →
        3 * Real.sqrt (Real.log n / (n : ℝ)) < 1 / (8 * (k : ℝ) - 6) := by
  have h2ε : 0 < 2 * ε := by positivity
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (2 * ε)) atTop (nhds 0) := by
    have ho := isLittleO_log_rpow_atTop h2ε
    exact ho.tendsto_div_nhds_zero
  have hev : ∀ᶠ x : ℝ in atTop, Real.log x / x ^ (2 * ε) < 1 / 576 := by
    have hmem : Set.Iio (1 / 576 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by norm_num)
    exact hlim.eventually hmem
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  refine ⟨max 2 (Nat.ceil M + 1), le_max_left _ _, fun n k hn hk hklt ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hMle : M ≤ (n : ℝ) := by
    have h1 : Nat.ceil M + 1 ≤ n := (le_max_right _ _).trans hn
    have h2 : (Nat.ceil M : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : Nat.ceil M ≤ n)
    exact (Nat.le_ceil M).trans h2
  have hlog_div : Real.log n / (n : ℝ) ^ (2 * ε) < 1 / 576 := hM (n : ℝ) hMle
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hksq : (k : ℝ) ^ 2 < (n : ℝ) ^ (1 - 2 * ε) := by
    have h1 : (k : ℝ) ^ 2 < ((n : ℝ) ^ ((1 / 2 : ℝ) - ε)) ^ 2 :=
      pow_lt_pow_left₀ hklt hk_pos.le (by norm_num)
    have h2 : ((n : ℝ) ^ ((1 / 2 : ℝ) - ε)) ^ 2 = (n : ℝ) ^ (1 - 2 * ε) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      congr 1; norm_num; ring
    rwa [h2] at h1
  have hlog_pos : 0 < Real.log n := lt_of_lt_of_le (by norm_num)
    (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2)))
  have hprod : (k : ℝ) ^ 2 * (Real.log n / (n : ℝ)) < 1 / 576 := by
    have hstep1 : (k : ℝ) ^ 2 * (Real.log n / (n : ℝ)) <
        (n : ℝ) ^ (1 - 2 * ε) * (Real.log n / (n : ℝ)) :=
      mul_lt_mul_of_pos_right hksq (div_pos hlog_pos hn_pos)
    have hstep2 : (n : ℝ) ^ (1 - 2 * ε) * (Real.log n / (n : ℝ)) =
        Real.log n / (n : ℝ) ^ (2 * ε) := by
      have hr : (n : ℝ) ^ (1 - 2 * ε) = (n : ℝ) / (n : ℝ) ^ (2 * ε) := by
        rw [Real.rpow_sub hn_pos, Real.rpow_one]
      rw [hr]
      field_simp [hn_pos.ne', (Real.rpow_pos_of_pos hn_pos (2 * ε)).ne']
    linarith
  have hsqrt_lt : 24 * (k : ℝ) * Real.sqrt (Real.log n / (n : ℝ)) < 1 := by
    have hsq : (24 * (k : ℝ) * Real.sqrt (Real.log n / (n : ℝ))) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hlog_pos.le hn_pos.le)]
      linarith
    have hnn : 0 ≤ 24 * (k : ℝ) * Real.sqrt (Real.log n / (n : ℝ)) := by positivity
    nlinarith
  have h8k : 3 * Real.sqrt (Real.log n / (n : ℝ)) < 1 / (8 * (k : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have h8k6 : 1 / (8 * (k : ℝ)) < 1 / (8 * (k : ℝ) - 6) :=
    one_div_lt_one_div_of_lt (by linarith) (by linarith)
  exact h8k.trans h8k6

/-! ### 2. Small-Set Bound and $k$-Cover Polynomial Relations -/

/-- If every set $C$ in a $k$-cover $\mathcal{C}$ of a $\mathscr{P}_1$-graph satisfies
$\sqrt{|C| / (9 \log n)} \le k$, then $|\mathcal{C}| \ge \frac{n^2}{6 k^3 (9 \log n)^2}$. -/
theorem claim4_1_small_sets (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
      (𝒞 : Multiset (Finset V)),
      n₁ ≤ Fintype.card V → 1 < k →
      (k : ℝ) < (Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      SatisfiesP1 G → IsKCover G k 𝒞 →
      (∀ C ∈ 𝒞, Real.sqrt ((C.card : ℝ) / (9 * Real.log (Fintype.card V))) ≤ (k : ℝ)) →
        (Fintype.card V : ℝ) ^ 2 /
          (6 * (k : ℝ) ^ 3 * (9 * Real.log (Fintype.card V)) ^ 2) ≤ (𝒞.card : ℝ) := by
  obtain ⟨n₁, hn₁2, hthr⟩ := exists_lowerBound_threshold ε hε
  refine ⟨n₁, fun {V} _ G k 𝒞 hn hk hklt hG h𝒞 hsmall ↦ ?_⟩
  set n := Fintype.card V
  have hn2 : 2 ≤ n := hn₁2.trans hn
  have hlog : 0 < Real.log n := lt_of_lt_of_le (by norm_num)
    (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hδ : 3 * Real.sqrt (Real.log n / (n : ℝ)) < 1 / (8 * (k : ℝ) - 6) :=
    hthr n k hn hk hklt
  have hthird : (1 / 3 : ℝ) ≤ 1 / 2 - 3 * Real.sqrt (Real.log n / (n : ℝ)) := by
    have h10 : (1 : ℝ) / (8 * (k : ℝ) - 6) ≤ 1 / 10 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hsum_low : (k : ℝ) * (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤
      (𝒞.map fun C ↦ (inducedEdges G C : ℝ)).sum := by
    have hdc : (k : ℝ) * (inducedEdges G Finset.univ : ℝ) ≤
        (𝒞.map fun C ↦ (inducedEdges G C : ℝ)).sum := by
      have hnat := kCover_sum_inducedEdges_ge h𝒞
      have hcast : ((k * inducedEdges G Finset.univ : ℕ) : ℝ) ≤
          (((𝒞.map (inducedEdges G)).sum : ℕ) : ℝ) := by exact_mod_cast hnat
      simpa [Nat.cast_mul, Multiset.map_map] using hcast
    have huniv := (inPM_iff.mp (inducedEdges_looser_of_p1 hn2 hG Finset.univ)).1
    simp only [Finset.card_univ] at huniv
    have hstep : (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤ (inducedEdges G Finset.univ : ℝ) := by
      nlinarith [sq_nonneg (n : ℝ)]
    nlinarith
  have hsum_high : (𝒞.map fun C ↦ (inducedEdges G C : ℝ)).sum ≤
      (𝒞.card : ℝ) * (9 * (k : ℝ) ^ 2 * Real.log n) ^ 2 := by
    have hterm : ∀ C ∈ 𝒞, (inducedEdges G C : ℝ) ≤ (9 * (k : ℝ) ^ 2 * Real.log n) ^ 2 := by
      intro C hC
      have hx : Real.sqrt ((C.card : ℝ) / (9 * Real.log n)) ≤ (k : ℝ) := hsmall C hC
      have hcard_le : (C.card : ℝ) ≤ 9 * (k : ℝ) ^ 2 * Real.log n := by
        have hsq : Real.sqrt ((C.card : ℝ) / (9 * Real.log n)) ^ 2 ≤ (k : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
        rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (by positivity)),
          div_le_iff₀ (by positivity)] at hsq
        linarith
      have hedge : (inducedEdges G C : ℝ) ≤ (C.card : ℝ) ^ 2 := by
        have h1 : (inducedEdges G C : ℝ) ≤ (C.card.choose 2 : ℝ) := by
          exact_mod_cast inducedEdges_le_choose_two G C
        rw [cast_choose_two_eq] at h1
        nlinarith [Nat.cast_nonneg (α := ℝ) C.card]
      exact hedge.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le 2)
    have hle := Multiset.sum_map_le_sum_map (fun C ↦ (inducedEdges G C : ℝ))
      (fun _ ↦ (9 * (k : ℝ) ^ 2 * Real.log n) ^ 2) hterm
    simpa [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul] using hle
  have hcomb : (k : ℝ) * (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤
      (𝒞.card : ℝ) * (9 * (k : ℝ) ^ 2 * Real.log n) ^ 2 := hsum_low.trans hsum_high
  rw [div_le_iff₀ (by positivity)]
  have heq : (𝒞.card : ℝ) * (6 * (k : ℝ) ^ 3 * (9 * Real.log n) ^ 2) =
      (6 / (k : ℝ)) * ((𝒞.card : ℝ) * (9 * (k : ℝ) ^ 2 * Real.log n) ^ 2) := by
    field_simp [hk_pos.ne']
  rw [heq]
  have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 6 / (k : ℝ) by positivity)
  have hlhs : 6 / (k : ℝ) * ((k : ℝ) * (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / 2)) = (n : ℝ) ^ 2 := by
    field_simp [hk_pos.ne']
    ring
  linarith

/-- Any $k$-cover of a $\mathscr{P}_1$-graph on $n \ge n_1(\varepsilon)$ vertices with
$1 < k < n^{1/2 - \varepsilon}$ satisfies the two fractional-pseudocover polynomial relations. -/
theorem claim4_2_cover_relations (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
      (𝒞 : Multiset (Finset V)),
      n₁ ≤ Fintype.card V → 1 < k →
      (k : ℝ) < (Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      SatisfiesP1 G → IsKCover G k 𝒞 →
        0 ≤ (𝒞.map fun C ↦
          let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log (Fintype.card V)))
          x ^ 3 - x ^ 4 / (8 * (k : ℝ) - 2)).sum ∧
        (k : ℝ) * (Fintype.card V : ℝ) ^ 2 /
          (3 * (9 * Real.log (Fintype.card V)) ^ 2) ≤
          (𝒞.map fun C ↦
            let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log (Fintype.card V)))
            x ^ 3 + x ^ 4 / 2).sum := by
  obtain ⟨n₁, hn₁2, hthr⟩ := exists_lowerBound_threshold ε hε
  refine ⟨n₁, fun {V} _ G k 𝒞 hn hk hklt hG h𝒞 ↦ ?_⟩
  set n := Fintype.card V
  have hn2 : 2 ≤ n := hn₁2.trans hn
  have hlog : 0 < Real.log n := lt_of_lt_of_le (by norm_num)
    (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2)))
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  set δ : ℝ := 3 * Real.sqrt (Real.log n / (n : ℝ))
  have hδ : δ < 1 / (8 * (k : ℝ) - 6) := hthr n k hn hk hklt
  set Esum : ℝ := (𝒞.map fun C ↦ (inducedEdges G C : ℝ)).sum
  set Fsum : ℝ := (𝒞.map fun C ↦ (inducedEdges Gᶜ C : ℝ)).sum
  set L : ℝ := (9 * Real.log n) ^ 2 / 2
  have hL_pos : 0 < L := by positivity
  have hE_ge : (k : ℝ) * (1 / 2 - δ) * ((n : ℝ) ^ 2 / 2) ≤ Esum := by
    have hdc : (k : ℝ) * (inducedEdges G Finset.univ : ℝ) ≤ Esum := by
      have hcast : ((k * inducedEdges G Finset.univ : ℕ) : ℝ) ≤
          (((𝒞.map (inducedEdges G)).sum : ℕ) : ℝ) := by
        exact_mod_cast kCover_sum_inducedEdges_ge h𝒞
      simpa [Esum, Nat.cast_mul, Multiset.map_map] using hcast
    have huniv := (inPM_iff.mp (inducedEdges_looser_of_p1 hn2 hG Finset.univ)).1
    simp only [Finset.card_univ] at huniv
    nlinarith
  have hF_le : Fsum ≤ ((k : ℝ) - 1) * (1 / 2 + δ) * ((n : ℝ) ^ 2 / 2) := by
    have hdc : Fsum ≤ ((k : ℝ) - 1) * (inducedEdges Gᶜ Finset.univ : ℝ) := by
      have hcast : (((𝒞.map (inducedEdges Gᶜ)).sum : ℕ) : ℝ) ≤
          (((k - 1) * inducedEdges Gᶜ Finset.univ : ℕ) : ℝ) := by
        exact_mod_cast kCover_sum_compl_inducedEdges_le h𝒞
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
      simpa [Fsum, Multiset.map_map] using hcast
    have huniv := (inPM_iff.mp (compl_inducedEdges_looser_of_p1 hn2 hG Finset.univ)).2
    simp only [Finset.card_univ] at huniv
    nlinarith
  have hE_le : Esum ≤
      L * (𝒞.map fun C ↦
        let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
        x ^ 3 + x ^ 4 / 2).sum := by
    have hle := Multiset.sum_map_le_sum_map (s := 𝒞) (fun C ↦ (inducedEdges G C : ℝ))
      (fun C ↦ L * ((Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3 +
        (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / 2))
      (fun C _ ↦ inducedEdges_poly_upper hn2 hG C)
    have hmul : (𝒞.map fun C ↦ L * ((Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3 +
        (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / 2)).sum =
        L * (𝒞.map fun C ↦ (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3 +
          (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / 2).sum := by
      rw [← Multiset.sum_map_mul_left]
    exact hle.trans_eq hmul
  have hF_ge : L * (𝒞.map fun C ↦
        let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
        x ^ 4 / 2 - x ^ 3).sum ≤ Fsum := by
    have hle := Multiset.sum_map_le_sum_map (s := 𝒞)
      (fun C ↦ L * ((Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / 2 -
        (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3))
      (fun C ↦ (inducedEdges Gᶜ C : ℝ))
      (fun C _ ↦ compl_inducedEdges_poly_lower hn2 hG C)
    have hmul : (𝒞.map fun C ↦ L * ((Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / 2 -
        (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3)).sum =
        L * (𝒞.map fun C ↦ (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / 2 -
          (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3).sum := by
      rw [← Multiset.sum_map_mul_left]
    exact hmul.symm.trans_le hle
  constructor
  · have hratio : 2 * (k : ℝ) * Fsum ≤ (2 * (k : ℝ) - 1) * Esum := by
      have h8k6 : 8 * (k : ℝ) - 6 ≠ 0 := by linarith
      have h4k3 : 4 * (k : ℝ) - 3 ≠ 0 := by linarith
      have hd1 : 2 * ((k : ℝ) - 1) / (4 * (k : ℝ) - 3) ≤ 1 / 2 - δ := by
        have : 1 / 2 - 1 / (8 * (k : ℝ) - 6) = 2 * ((k : ℝ) - 1) / (4 * (k : ℝ) - 3) := by
          rw [div_sub_div _ _ (by norm_num) h8k6, div_eq_div_iff (by positivity) h4k3]
          ring
        linarith
      have hd2 : 1 / 2 + δ ≤ (2 * (k : ℝ) - 1) / (4 * (k : ℝ) - 3) := by
        have : 1 / 2 + 1 / (8 * (k : ℝ) - 6) = (2 * (k : ℝ) - 1) / (4 * (k : ℝ) - 3) := by
          rw [div_add_div _ _ (by norm_num) h8k6, div_eq_div_iff (by positivity) h4k3]
          ring
        linarith
      have hE' : (k : ℝ) * (2 * ((k : ℝ) - 1) / (4 * (k : ℝ) - 3)) * ((n : ℝ) ^ 2 / 2) ≤ Esum :=
        le_trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg k)) (by positivity)) hE_ge
      have hF' : Fsum ≤ ((k : ℝ) - 1) * ((2 * (k : ℝ) - 1) / (4 * (k : ℝ) - 3)) *
          ((n : ℝ) ^ 2 / 2) :=
        hF_le.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd2 (by linarith)) (by positivity))
      have hmid : 2 * (k : ℝ) * (((k : ℝ) - 1) * ((2 * (k : ℝ) - 1) / (4 * (k : ℝ) - 3)) *
          ((n : ℝ) ^ 2 / 2)) = (2 * (k : ℝ) - 1) * ((k : ℝ) *
          (2 * ((k : ℝ) - 1) / (4 * (k : ℝ) - 3)) * ((n : ℝ) ^ 2 / 2)) := by
        ring
      nlinarith
    have hpoly : 2 * (k : ℝ) * (𝒞.map fun C ↦
        let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
        x ^ 4 / 2 - x ^ 3).sum ≤
        (2 * (k : ℝ) - 1) * (𝒞.map fun C ↦
          let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
          x ^ 3 + x ^ 4 / 2).sum := by
      have h1 : L * (2 * (k : ℝ) * (𝒞.map fun C ↦
          let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
          x ^ 4 / 2 - x ^ 3).sum) ≤
          L * ((2 * (k : ℝ) - 1) * (𝒞.map fun C ↦
            let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
            x ^ 3 + x ^ 4 / 2).sum) := by
        nlinarith
      exact le_of_mul_le_mul_left h1 hL_pos
    have hcomb : (4 * (k : ℝ) - 1) * (𝒞.map fun C ↦
        let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
        x ^ 3 - x ^ 4 / (8 * (k : ℝ) - 2)).sum =
        (2 * (k : ℝ) - 1) * (𝒞.map fun C ↦
          let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
          x ^ 3 + x ^ 4 / 2).sum -
        2 * (k : ℝ) * (𝒞.map fun C ↦
          let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
          x ^ 4 / 2 - x ^ 3).sum := by
      rw [← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_mul_left]
      have hsub : ∀ s : Multiset (Finset V),
          (s.map fun C ↦ (4 * (k : ℝ) - 1) *
            ((Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3 -
              (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / (8 * (k : ℝ) - 2))).sum =
          (s.map fun C ↦ (2 * (k : ℝ) - 1) *
            ((Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3 +
              (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / 2)).sum -
          (s.map fun C ↦ 2 * (k : ℝ) *
            ((Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 4 / 2 -
              (Real.sqrt ((C.card : ℝ) / (9 * Real.log n))) ^ 3)).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons C s ih =>
          simp only [Multiset.map_cons, Multiset.sum_cons]
          have h8k2 : 8 * (k : ℝ) - 2 ≠ 0 := by linarith
          set x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
          have hpt : (4 * (k : ℝ) - 1) * (x ^ 3 - x ^ 4 / (8 * (k : ℝ) - 2)) =
              (2 * (k : ℝ) - 1) * (x ^ 3 + x ^ 4 / 2) -
              2 * (k : ℝ) * (x ^ 4 / 2 - x ^ 3) := by
            apply mul_right_cancel₀ h8k2
            calc (4 * (k : ℝ) - 1) * (x ^ 3 - x ^ 4 / (8 * (k : ℝ) - 2)) * (8 * (k : ℝ) - 2)
                = (4 * (k : ℝ) - 1) * (x ^ 3 * (8 * (k : ℝ) - 2) - x ^ 4) := by
                    rw [mul_assoc, sub_mul (x ^ 3), div_mul_cancel₀ _ h8k2]
              _ = ((2 * (k : ℝ) - 1) * (x ^ 3 + x ^ 4 / 2) -
                    2 * (k : ℝ) * (x ^ 4 / 2 - x ^ 3)) * (8 * (k : ℝ) - 2) := by ring
          linarith
      exact hsub 𝒞
    nlinarith
  · have hthird : (1 / 3 : ℝ) ≤ 1 / 2 - δ := by
      have h10 : (1 : ℝ) / (8 * (k : ℝ) - 6) ≤ 1 / 10 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    have hstep : (k : ℝ) * (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤
        L * (𝒞.map fun C ↦
          let x := Real.sqrt ((C.card : ℝ) / (9 * Real.log n))
          x ^ 3 + x ^ 4 / 2).sum := by
      have hle1 : (k : ℝ) * (1 / 3 : ℝ) * ((n : ℝ) ^ 2 / 2) ≤
          (k : ℝ) * (1 / 2 - δ) * ((n : ℝ) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hthird (Nat.cast_nonneg k)) (by positivity)
      exact hle1.trans (hE_ge.trans hE_le)
    rw [div_le_iff₀ (by positivity)]
    have hL2 : 3 * (9 * Real.log n) ^ 2 = 6 * L := by simp [L]; ring
    rw [hL2]
    linarith

/-! ### 3. Fractional Pseudocovers and Embedding of $k$-Covers -/

/-- Total weight $w(\mathcal{A}) = \sum_{(x, w) \in \mathcal{A}} w$ of a multiset of pairs. -/
def pseudoWeight (𝒜 : Multiset (ℝ × ℝ)) : ℝ :=
  (𝒜.map Prod.snd).sum

lemma pseudoWeight_def (𝒜 : Multiset (ℝ × ℝ)) :
    pseudoWeight 𝒜 = (𝒜.map Prod.snd).sum := by rfl

@[simp]
theorem pseudoWeight_zero : pseudoWeight 0 = 0 := by
  simp [pseudoWeight_def]

@[simp]
theorem pseudoWeight_cons (p : ℝ × ℝ) (𝒜 : Multiset (ℝ × ℝ)) :
    pseudoWeight (p ::ₘ 𝒜) = p.2 + pseudoWeight 𝒜 := by
  simp [pseudoWeight_def]

@[simp]
theorem pseudoWeight_add (𝒜 ℬ : Multiset (ℝ × ℝ)) :
    pseudoWeight (𝒜 + ℬ) = pseudoWeight 𝒜 + pseudoWeight ℬ := by
  simp [pseudoWeight_def]

@[simp]
theorem pseudoWeight_singleton (p : ℝ × ℝ) : pseudoWeight {p} = p.2 := by
  simp [pseudoWeight_def]

@[simp]
theorem pseudoWeight_nsmul (m : ℕ) (𝒜 : Multiset (ℝ × ℝ)) :
    pseudoWeight (m • 𝒜) = (m : ℝ) * pseudoWeight 𝒜 := by
  simp [pseudoWeight_def, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

/-- Submultiset $\mathcal{L}(\mathcal{A}) = \{(x, w) \in \mathcal{A} : x > 8k - 2,\; w > 0\}$
of large positive-weight elements. -/
noncomputable def largePseudocoverElems (k : ℕ) (𝒜 : Multiset (ℝ × ℝ)) : Multiset (ℝ × ℝ) := by
  classical exact 𝒜.filter fun p ↦ (8 * (k : ℝ) - 2) < p.1 ∧ 0 < p.2

lemma largePseudocoverElems_def (k : ℕ) (𝒜 : Multiset (ℝ × ℝ)) :
    largePseudocoverElems k 𝒜 =
      (by classical exact 𝒜.filter fun p ↦ (8 * (k : ℝ) - 2) < p.1 ∧ 0 < p.2) := by rfl

@[simp, grind =]
theorem mem_largePseudocoverElems {k : ℕ} {𝒜 : Multiset (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ largePseudocoverElems k 𝒜 ↔ p ∈ 𝒜 ∧ (8 * (k : ℝ) - 2) < p.1 ∧ 0 < p.2 := by
  classical
  rw [largePseudocoverElems_def]
  convert Multiset.mem_filter (p := fun q : ℝ × ℝ ↦ (8 * (k : ℝ) - 2) < q.1 ∧ 0 < q.2)

@[simp]
theorem largePseudocoverElems_add (k : ℕ) (𝒜 ℬ : Multiset (ℝ × ℝ)) :
    largePseudocoverElems k (𝒜 + ℬ) =
      largePseudocoverElems k 𝒜 + largePseudocoverElems k ℬ := by
  classical
  rw [largePseudocoverElems_def, largePseudocoverElems_def, largePseudocoverElems_def]
  convert Multiset.filter_add _ 𝒜 ℬ

/-- A multiset $\mathcal{A}$ of pairs $(x_i, w_i)$ is a $k$-Fractional Pseudocover for vertex count
$n$ if $k > 0$, $x_i > 0$, $0 \le w_i \le 1$, and properties (P1) and (P2) hold. -/
def IsFractionalPseudocover (n k : ℕ) (𝒜 : Multiset (ℝ × ℝ)) : Prop :=
  0 < k ∧
  (∀ p ∈ 𝒜, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧
  0 ≤ (𝒜.map fun p ↦ p.2 * (p.1 ^ 3 - p.1 ^ 4 / (8 * (k : ℝ) - 2))).sum ∧
  (k : ℝ) * (n : ℝ) ^ 2 / (3 * (9 * Real.log n) ^ 2) ≤
    (𝒜.map fun p ↦ p.2 * (p.1 ^ 3 + p.1 ^ 4 / 2)).sum

lemma isFractionalPseudocover_def (n k : ℕ) (𝒜 : Multiset (ℝ × ℝ)) :
    IsFractionalPseudocover n k 𝒜 = (0 < k ∧
      (∀ p ∈ 𝒜, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧
      0 ≤ (𝒜.map fun p ↦ p.2 * (p.1 ^ 3 - p.1 ^ 4 / (8 * (k : ℝ) - 2))).sum ∧
      (k : ℝ) * (n : ℝ) ^ 2 / (3 * (9 * Real.log n) ^ 2) ≤
        (𝒜.map fun p ↦ p.2 * (p.1 ^ 3 + p.1 ^ 4 / 2)).sum) := by rfl

@[simp, grind =]
theorem isFractionalPseudocover_iff {n k : ℕ} {𝒜 : Multiset (ℝ × ℝ)} :
    IsFractionalPseudocover n k 𝒜 ↔ 0 < k ∧
      (∀ p ∈ 𝒜, 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∧
      0 ≤ (𝒜.map fun p ↦ p.2 * (p.1 ^ 3 - p.1 ^ 4 / (8 * (k : ℝ) - 2))).sum ∧
      (k : ℝ) * (n : ℝ) ^ 2 / (3 * (9 * Real.log n) ^ 2) ≤
        (𝒜.map fun p ↦ p.2 * (p.1 ^ 3 + p.1 ^ 4 / 2)).sum := by exact Iff.rfl

/-- Every $k$-cover of a $\mathscr{P}_1$-graph consisting of nonempty sets yields a
$k$-Fractional Pseudocover of weight $|\mathcal{C}|$. -/
theorem claim4_4_cover_to_fpc (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ)
      (𝒞 : Multiset (Finset V)),
      n₁ ≤ Fintype.card V → 1 < k →
      (k : ℝ) < (Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      SatisfiesP1 G → IsKCover G k 𝒞 → (∀ C ∈ 𝒞, C.Nonempty) →
        let 𝒜 : Multiset (ℝ × ℝ) :=
          𝒞.map fun C ↦ (Real.sqrt ((C.card : ℝ) / (9 * Real.log (Fintype.card V))), (1 : ℝ))
        IsFractionalPseudocover (Fintype.card V) k 𝒜 ∧ pseudoWeight 𝒜 = (𝒞.card : ℝ) := by
  obtain ⟨n₁, hrel⟩ := claim4_2_cover_relations ε hε
  refine ⟨max n₁ 2, fun {V} _ G k 𝒞 hn hk hklt hG h𝒞 hne ↦ ?_⟩
  have hn₁ : n₁ ≤ Fintype.card V := (le_max_left _ _).trans hn
  have hn2 : 2 ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hlog : 0 < Real.log (Fintype.card V) := lt_of_lt_of_le (by norm_num)
    (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn2)))
  obtain ⟨hP1, hP2⟩ := hrel G k 𝒞 hn₁ hk hklt hG h𝒞
  refine ⟨isFractionalPseudocover_iff.mpr ⟨by omega, ?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases Multiset.mem_map.mp hp with ⟨C, hC, rfl⟩
    have hcpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (hne C hC))
    exact ⟨Real.sqrt_pos.mpr (div_pos hcpos (by positivity)), by norm_num, le_rfl⟩
  · simpa [Multiset.map_map, Function.comp_def] using hP1
  · simpa [Multiset.map_map, Function.comp_def] using hP2
  · simp [pseudoWeight_def, Multiset.map_map, Multiset.map_const', Multiset.sum_replicate]

private lemma isKCover_filter_nonempty {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Multiset (Finset V)} (h𝒞 : IsKCover G k 𝒞) :
    IsKCover G k (𝒞.filter Finset.Nonempty) := by
  classical
  rw [isKCover_iff] at h𝒞 ⊢
  intro u v huv
  have hcnt : pairCoverCount (𝒞.filter Finset.Nonempty) u v = pairCoverCount 𝒞 u v := by
    rw [pairCoverCount_eq_card_filter, pairCoverCount_eq_card_filter, Multiset.filter_filter]
    congr 1
    exact Multiset.filter_congr fun C _ ↦
      ⟨fun h ↦ h.1, fun ⟨hu, hv⟩ ↦ ⟨⟨hu, hv⟩, ⟨u, hu⟩⟩⟩
  rw [hcnt]
  exact h𝒞 huv

/-- For any $\mathscr{P}_1$-graph on $n \ge n_1(\varepsilon)$ vertices with
$1 < k < n^{1/2 - \varepsilon}$, $\Phi_k(G)$ is at least the infimum of weights of
$k$-Fractional Pseudocovers. -/
theorem corollary4_5_kCoverNumber_ge_sInf_fpc (ε : ℝ) (hε : 0 < ε) :
    ∃ n₁ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ),
      n₁ ≤ Fintype.card V → 1 < k →
      (k : ℝ) < (Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) - ε) →
      SatisfiesP1 G →
        sInf {w : ℝ | ∃ 𝒜 : Multiset (ℝ × ℝ),
          IsFractionalPseudocover (Fintype.card V) k 𝒜 ∧ pseudoWeight 𝒜 = w} ≤
          (kCoverNumber G k : ℝ) := by
  obtain ⟨n₁, hfpc⟩ := claim4_4_cover_to_fpc ε hε
  refine ⟨n₁, fun {V} _ G k hn hk hklt hG ↦ ?_⟩
  obtain ⟨𝒞, hcard, h𝒞⟩ := exists_card_eq_kCoverNumber G (by omega : 1 ≤ k)
  let 𝒞' := 𝒞.filter Finset.Nonempty
  have h𝒞' : IsKCover G k 𝒞' := isKCover_filter_nonempty h𝒞
  have hcard' : 𝒞'.card ≤ (kCoverNumber G k) := by
    rw [← hcard]
    exact Multiset.card_le_card (Multiset.filter_le _ _)
  have hne' : ∀ C ∈ 𝒞', C.Nonempty := fun C hC ↦ (Multiset.mem_filter.mp hC).2
  obtain ⟨h𝒜, hw⟩ := hfpc G k 𝒞' hn hk hklt hG h𝒞' hne'
  have hbdd : BddBelow {w : ℝ | ∃ 𝒜 : Multiset (ℝ × ℝ),
      IsFractionalPseudocover (Fintype.card V) k 𝒜 ∧ pseudoWeight 𝒜 = w} := by
    refine ⟨0, ?_⟩
    rintro w ⟨𝒜, h𝒜w, rfl⟩
    rw [pseudoWeight_def]
    exact Multiset.sum_nonneg fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨p, hp, rfl⟩
      exact ((isFractionalPseudocover_iff.mp h𝒜w).2.1 p hp).2.1
  have hle_inf : sInf {w : ℝ | ∃ 𝒜 : Multiset (ℝ × ℝ),
      IsFractionalPseudocover (Fintype.card V) k 𝒜 ∧ pseudoWeight 𝒜 = w} ≤ (𝒞'.card : ℝ) :=
    csInf_le hbdd ⟨_, h𝒜, hw⟩
  exact hle_inf.trans (by exact_mod_cast hcard')

/-! ### 4. Eliminating Large Elements and the Pseudocover Lower Bound -/

/-- Power-mean inequality $(\sum q_i x_i^3)^4 \le (\sum q_i)(\sum q_i x_i^4)^3$ for
$q_i \ge 0$, proved via two applications of Cauchy–Schwarz. -/
private lemma sum_mul_cube_pow_four_le {ι : Type*} (s : Finset ι) {q x : ι → ℝ}
    (hq : ∀ i ∈ s, 0 ≤ q i) :
    (∑ i ∈ s, q i * x i ^ 3) ^ 4 ≤ (∑ i ∈ s, q i) * (∑ i ∈ s, q i * x i ^ 4) ^ 3 := by
  have h1 : (∑ i ∈ s, q i * x i ^ 3) ^ 2 ≤
      (∑ i ∈ s, q i * x i ^ 2) * (∑ i ∈ s, q i * x i ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (q i) * x i) (fun i ↦ Real.sqrt (q i) * x i ^ 2)
    have hlhs : ∑ i ∈ s, (Real.sqrt (q i) * x i) * (Real.sqrt (q i) * x i ^ 2) =
        ∑ i ∈ s, q i * x i ^ 3 := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hsq : Real.sqrt (q i) * Real.sqrt (q i) = q i := Real.mul_self_sqrt (hq i hi)
      calc (Real.sqrt (q i) * x i) * (Real.sqrt (q i) * x i ^ 2)
          = (Real.sqrt (q i) * Real.sqrt (q i)) * x i ^ 3 := by ring
        _ = q i * x i ^ 3 := by rw [hsq]
    have hrhs1 : ∑ i ∈ s, (Real.sqrt (q i) * x i) ^ 2 = ∑ i ∈ s, q i * x i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hq i hi)]
    have hrhs2 : ∑ i ∈ s, (Real.sqrt (q i) * x i ^ 2) ^ 2 = ∑ i ∈ s, q i * x i ^ 4 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hq i hi)]; ring
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
  have h2 : (∑ i ∈ s, q i * x i ^ 2) ^ 2 ≤
      (∑ i ∈ s, q i) * (∑ i ∈ s, q i * x i ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
      (fun i ↦ Real.sqrt (q i)) (fun i ↦ Real.sqrt (q i) * x i ^ 2)
    have hlhs : ∑ i ∈ s, Real.sqrt (q i) * (Real.sqrt (q i) * x i ^ 2) =
        ∑ i ∈ s, q i * x i ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hq i hi)]
    have hrhs1 : ∑ i ∈ s, Real.sqrt (q i) ^ 2 = ∑ i ∈ s, q i :=
      Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hq i hi)
    have hrhs2 : ∑ i ∈ s, (Real.sqrt (q i) * x i ^ 2) ^ 2 = ∑ i ∈ s, q i * x i ^ 4 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hq i hi)]; ring
    rw [hlhs, hrhs1, hrhs2] at hcs
    exact hcs
  have h1sq : ((∑ i ∈ s, q i * x i ^ 3) ^ 2) ^ 2 ≤
      ((∑ i ∈ s, q i * x i ^ 2) * (∑ i ∈ s, q i * x i ^ 4)) ^ 2 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 2
  calc (∑ i ∈ s, q i * x i ^ 3) ^ 4
      = ((∑ i ∈ s, q i * x i ^ 3) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, q i * x i ^ 2) * (∑ i ∈ s, q i * x i ^ 4)) ^ 2 := h1sq
    _ = (∑ i ∈ s, q i * x i ^ 2) ^ 2 * (∑ i ∈ s, q i * x i ^ 4) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, q i) * (∑ i ∈ s, q i * x i ^ 4)) * (∑ i ∈ s, q i * x i ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    _ = (∑ i ∈ s, q i) * (∑ i ∈ s, q i * x i ^ 4) ^ 3 := by ring

/-- Given a large element $A_m \in \mathcal{L}(\mathcal{A})$ in a $k$-Fractional Pseudocover,
there exist $S \subseteq [m - 1]$ and weights $0 < \beta_i \le w_i$ ($i \in S$) with
$x_i \le 8k - 2$ balancing the (P1)-contribution of $A_m$ to zero. -/
theorem claim4_7_balancing_subset {n k m : ℕ} {A : Fin (m + 1) → ℝ × ℝ}
    (h𝒜 : IsFractionalPseudocover n k ((Finset.univ : Finset (Fin (m + 1))).val.map A))
    (hlast : A (Fin.last m) ∈
      largePseudocoverElems k ((Finset.univ : Finset (Fin (m + 1))).val.map A)) :
    ∃ (S : Finset (Fin m)) (β : Fin m → ℝ),
      (∀ i ∈ S, 0 < β i ∧ β i ≤ (A i.castSucc).2 ∧ (A i.castSucc).1 ≤ 8 * (k : ℝ) - 2) ∧
      (∑ i ∈ S, β i * ((A i.castSucc).1 ^ 3 - (A i.castSucc).1 ^ 4 / (8 * (k : ℝ) - 2))) +
        (A (Fin.last m)).2 *
          ((A (Fin.last m)).1 ^ 3 - (A (Fin.last m)).1 ^ 4 / (8 * (k : ℝ) - 2)) = 0 := by
  classical
  obtain ⟨hk, hbounds, hP1, _⟩ := isFractionalPseudocover_iff.mp h𝒜
  set x₀ : ℝ := 8 * (k : ℝ) - 2
  have hx₀_pos : 0 < x₀ := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  set φ : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 4 / x₀
  have hlast_prop := (mem_largePseudocoverElems.mp hlast).2
  have hP1_sum : 0 ≤ (∑ i : Fin m, (A i.castSucc).2 * φ (A i.castSucc).1) +
      (A (Fin.last m)).2 * φ (A (Fin.last m)).1 := by
    have heq : (((Finset.univ : Finset (Fin (m + 1))).val.map A).map
        fun p ↦ p.2 * φ p.1).sum = ∑ j : Fin (m + 1), (A j).2 * φ (A j).1 := by
      simp [Function.comp_def, Finset.sum_eq_multiset_sum]
    rw [heq, Fin.sum_univ_castSucc] at hP1
    exact hP1
  let S : Finset (Fin m) := Finset.univ.filter fun i ↦
    (A i.castSucc).1 < x₀ ∧ 0 < (A i.castSucc).2
  have hS_ge : (∑ i : Fin m, (A i.castSucc).2 * φ (A i.castSucc).1) ≤
      ∑ i ∈ S, (A i.castSucc).2 * φ (A i.castSucc).1 := by
    have hsplit := (Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m)))
      (p := fun i ↦ (A i.castSucc).1 < x₀ ∧ 0 < (A i.castSucc).2)
      (f := fun i ↦ (A i.castSucc).2 * φ (A i.castSucc).1)).symm
    rw [hsplit]
    have hnonpos : ∑ i ∈ Finset.univ.filter
        (fun i : Fin m ↦ ¬ ((A i.castSucc).1 < x₀ ∧ 0 < (A i.castSucc).2)),
        (A i.castSucc).2 * φ (A i.castSucc).1 ≤ 0 := by
      refine Finset.sum_nonpos fun i hi ↦ ?_
      have hnot := (Finset.mem_filter.mp hi).2
      have hb := hbounds (A i.castSucc)
        (Multiset.mem_map.mpr ⟨i.castSucc, Finset.mem_def.mp (Finset.mem_univ _), rfl⟩)
      by_cases hw : 0 < (A i.castSucc).2
      · have hxge : x₀ ≤ (A i.castSucc).1 := not_lt.mp fun hlt ↦ hnot ⟨hlt, hw⟩
        have hφ_le : φ (A i.castSucc).1 ≤ 0 := by
          have hmul : (A i.castSucc).1 ^ 3 * x₀ ≤ (A i.castSucc).1 ^ 4 := by
            have : (A i.castSucc).1 ^ 4 = (A i.castSucc).1 ^ 3 * (A i.castSucc).1 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_left hxge (pow_nonneg hb.1.le 3)
          have hdiv : (A i.castSucc).1 ^ 3 ≤ (A i.castSucc).1 ^ 4 / x₀ :=
            (le_div_iff₀ hx₀_pos).mpr hmul
          linarith
        exact mul_nonpos_of_nonneg_of_nonpos hb.2.1 hφ_le
      · have hw0 : (A i.castSucc).2 = 0 := le_antisymm (not_lt.mp hw) hb.2.1
        simp [hw0]
    linarith
  set P : ℝ := ∑ i ∈ S, (A i.castSucc).2 * φ (A i.castSucc).1
  set Q : ℝ := -((A (Fin.last m)).2 * φ (A (Fin.last m)).1)
  have hQ_pos : 0 < Q := by
    have hφ_neg : φ (A (Fin.last m)).1 < 0 := by
      have hxpos : 0 < (A (Fin.last m)).1 := hx₀_pos.trans hlast_prop.1
      have hmul : (A (Fin.last m)).1 ^ 3 * x₀ < (A (Fin.last m)).1 ^ 4 := by
        have : (A (Fin.last m)).1 ^ 4 = (A (Fin.last m)).1 ^ 3 * (A (Fin.last m)).1 := by ring
        rw [this]
        exact mul_lt_mul_of_pos_left hlast_prop.1 (pow_pos hxpos 3)
      have hdiv : (A (Fin.last m)).1 ^ 3 < (A (Fin.last m)).1 ^ 4 / x₀ :=
        (lt_div_iff₀ hx₀_pos).mpr hmul
      linarith
    have : (A (Fin.last m)).2 * φ (A (Fin.last m)).1 < 0 :=
      mul_neg_of_pos_of_neg hlast_prop.2 hφ_neg
    linarith
  have hQ_le_P : Q ≤ P := by linarith
  have hP_pos : 0 < P := hQ_pos.trans_le hQ_le_P
  set lam : ℝ := Q / P
  have hlam_pos : 0 < lam := div_pos hQ_pos hP_pos
  have hlam_le : lam ≤ 1 := (div_le_one hP_pos).mpr hQ_le_P
  refine ⟨S, fun i ↦ lam * (A i.castSucc).2, ?_, ?_⟩
  · intro i hi
    have hmem := (Finset.mem_filter.mp hi).2
    refine ⟨mul_pos hlam_pos hmem.2, ?_, hmem.1.le⟩
    nlinarith
  · have hsum_eq : ∑ i ∈ S, (lam * (A i.castSucc).2) * φ (A i.castSucc).1 = lam * P := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]
    have hmul : lam * P = Q := div_mul_cancel₀ Q hP_pos.ne'
    linarith

/-- Weight-preserving elimination of all large elements from a $k$-Fractional Pseudocover. -/
theorem claim4_8_eliminate_large {n k : ℕ} {𝒜 : Multiset (ℝ × ℝ)}
    (h𝒜 : IsFractionalPseudocover n k 𝒜) :
    ∃ 𝒜' : Multiset (ℝ × ℝ),
      IsFractionalPseudocover n k 𝒜' ∧
      pseudoWeight 𝒜' = pseudoWeight 𝒜 ∧
      largePseudocoverElems k 𝒜' = 0 := by
  classical
  suffices hstep : ∀ N : ℕ, ∀ 𝒜 : Multiset (ℝ × ℝ),
      IsFractionalPseudocover n k 𝒜 →
      (largePseudocoverElems k 𝒜).card = N →
        ∃ 𝒜' : Multiset (ℝ × ℝ),
          IsFractionalPseudocover n k 𝒜' ∧
          pseudoWeight 𝒜' = pseudoWeight 𝒜 ∧
          largePseudocoverElems k 𝒜' = 0 by
    exact hstep _ 𝒜 h𝒜 rfl
  intro N
  induction N with
  | zero =>
    intro 𝒜 h𝒜 hcard
    exact ⟨𝒜, h𝒜, rfl, Multiset.card_eq_zero.mp hcard⟩
  | succ d ih =>
    intro 𝒜 h𝒜 hcard
    have hpos : 0 < (largePseudocoverElems k 𝒜).card := by omega
    obtain ⟨p, hpL⟩ := Multiset.card_pos_iff_exists_mem.mp hpos
    have hp_mem : p ∈ 𝒜 := (mem_largePseudocoverElems.mp hpL).1
    have hp_prop : (8 * (k : ℝ) - 2) < p.1 ∧ 0 < p.2 := (mem_largePseudocoverElems.mp hpL).2
    have h𝒜_eq : p ::ₘ 𝒜.erase p = 𝒜 := Multiset.cons_erase hp_mem
    obtain ⟨L, hL⟩ : ∃ L : List (ℝ × ℝ), (L : Multiset (ℝ × ℝ)) = 𝒜.erase p :=
      Quotient.exists_rep (𝒜.erase p)
    set m := L.length
    let A : Fin (m + 1) → ℝ × ℝ :=
      Fin.lastCases p (fun i ↦ L[i.1]'i.2)
    have hA_map : ((Finset.univ : Finset (Fin (m + 1))).val.map A) = 𝒜 := by
      have hrest : ((Finset.univ : Finset (Fin m)).val.map fun i ↦ A i.castSucc) = 𝒜.erase p := by
        rw [← hL]
        have hlist : List.ofFn (fun i : Fin m ↦ A i.castSucc) = L :=
          List.ext_getElem (by simp [m]) (fun i hi _ ↦ by simp [A])
        rw [Fin.univ_val_map, hlist]
      have huniv : (Finset.univ : Finset (Fin (m + 1))).val =
          Fin.last m ::ₘ (Finset.univ : Finset (Fin m)).val.map Fin.castSucc := by
        have hfin : (Finset.univ : Finset (Fin (m + 1))) =
            insert (Fin.last m) ((Finset.univ : Finset (Fin m)).map Fin.castSuccEmb) := by
          ext j
          simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply,
            true_and, true_iff]
          refine Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ⟨i, rfl⟩) j
        have hnot : Fin.last m ∉ (Finset.univ : Finset (Fin m)).map Fin.castSuccEmb := by
          simp [Fin.castSucc_ne_last]
        rw [hfin, Finset.insert_val_of_notMem hnot, Finset.map_val]
        rfl
      rw [huniv, Multiset.map_cons, Multiset.map_map]
      change A (Fin.last m) ::ₘ _ = 𝒜
      have hlastA : A (Fin.last m) = p := by simp [A]
      rw [hlastA]
      simpa [Function.comp_def, hrest] using h𝒜_eq
    have h𝒜_A : IsFractionalPseudocover n k ((Finset.univ : Finset (Fin (m + 1))).val.map A) := by
      rwa [hA_map]
    have hlast_L : A (Fin.last m) ∈
        largePseudocoverElems k ((Finset.univ : Finset (Fin (m + 1))).val.map A) := by
      have hlastA : A (Fin.last m) = p := by simp [A]
      rw [hA_map, hlastA]
      exact hpL
    obtain ⟨S, β, hS, hbal⟩ := claim4_7_balancing_subset h𝒜_A hlast_L
    obtain ⟨hk, hbounds, hP1, hP2⟩ := isFractionalPseudocover_iff.mp h𝒜
    set x₀ : ℝ := 8 * (k : ℝ) - 2
    have hx₀_pos : 0 < x₀ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    have hlastA : A (Fin.last m) = p := by simp [A]
    rw [hlastA] at hbal
    set w₀' : ℝ := p.2 + ∑ i ∈ S, β i
    have hw₀'_pos : 0 < w₀' := by
      have hsum_nn : 0 ≤ ∑ i ∈ S, β i := Finset.sum_nonneg fun i hi ↦ (hS i hi).1.le
      linarith [hp_prop.2]
    set qN : ℕ := Nat.floor w₀'
    set r : ℝ := w₀' - (qN : ℝ)
    have hr_nn : 0 ≤ r := sub_nonneg.mpr (Nat.floor_le hw₀'_pos.le)
    have hr_le : r ≤ 1 := by
      have hlt : w₀' < (qN : ℝ) + 1 := Nat.lt_floor_add_one w₀'
      linarith
    let 𝒜₀ : Multiset (ℝ × ℝ) := qN • {(x₀, (1 : ℝ))} + {(x₀, r)}
    let A' : Fin m → ℝ × ℝ := fun i ↦
      ((A i.castSucc).1, if i ∈ S then (A i.castSucc).2 - β i else (A i.castSucc).2)
    let 𝒜_tail : Multiset (ℝ × ℝ) := (Finset.univ : Finset (Fin m)).val.map A'
    let 𝒜₁ : Multiset (ℝ × ℝ) := 𝒜₀ + 𝒜_tail
    have h𝒜₀_sum : ∀ f : ℝ → ℝ, (𝒜₀.map fun a ↦ a.2 * f a.1).sum = w₀' * f x₀ := by
      intro f
      simp only [𝒜₀, Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul,
        Multiset.map_singleton, Multiset.sum_singleton, nsmul_eq_mul, one_mul]
      ring
    have h𝒜₁_bounds : ∀ a ∈ 𝒜₁, 0 < a.1 ∧ 0 ≤ a.2 ∧ a.2 ≤ 1 := by
      intro a ha
      rcases Multiset.mem_add.mp ha with ha0 | hat
      · rcases Multiset.mem_add.mp ha0 with hq | hr
        · have heq : a = (x₀, 1) := Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hq)
          rw [heq]; exact ⟨hx₀_pos, by norm_num, le_rfl⟩
        · have heq : a = (x₀, r) := Multiset.mem_singleton.mp hr
          rw [heq]; exact ⟨hx₀_pos, hr_nn, hr_le⟩
      · rcases Multiset.mem_map.mp hat with ⟨i, _, rfl⟩
        have hb := hbounds (A i.castSucc) (by
          rw [← hA_map]
          exact Multiset.mem_map.mpr ⟨i.castSucc, Finset.mem_def.mp (Finset.mem_univ _), rfl⟩)
        dsimp only [A']
        split_ifs with hi
        · obtain ⟨hβpos, hβle, _⟩ := hS i hi
          exact ⟨hb.1, by linarith, by linarith⟩
        · exact hb
    have h𝒜₁_wt : pseudoWeight 𝒜₁ = pseudoWeight 𝒜 := by
      have hw0 : pseudoWeight 𝒜₀ = w₀' := by
        simpa [pseudoWeight_def] using h𝒜₀_sum (fun _ ↦ 1)
      have hwtail : pseudoWeight 𝒜_tail =
          (∑ i : Fin m, (A i.castSucc).2) - ∑ i ∈ S, β i := by
        have h1 : pseudoWeight 𝒜_tail =
            ∑ i : Fin m, (if i ∈ S then (A i.castSucc).2 - β i else (A i.castSucc).2) := by
          simp [pseudoWeight_def, 𝒜_tail, A', Function.comp_def, Finset.sum_eq_multiset_sum]
        rw [h1]
        have hpt : ∀ i : Fin m,
            (if i ∈ S then (A i.castSucc).2 - β i else (A i.castSucc).2) =
              (A i.castSucc).2 - (if i ∈ S then β i else 0) := by
          intro i; split_ifs <;> ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      have hw𝒜 : pseudoWeight 𝒜 = p.2 + ∑ i : Fin m, (A i.castSucc).2 := by
        rw [← hA_map]
        have : pseudoWeight ((Finset.univ : Finset (Fin (m + 1))).val.map A) =
            ∑ j : Fin (m + 1), (A j).2 := by
          simp [pseudoWeight_def, Function.comp_def, Finset.sum_eq_multiset_sum]
        rw [this, Fin.sum_univ_castSucc, hlastA]
        ring
      rw [pseudoWeight_add, hw0, hwtail, hw𝒜]
      dsimp only [w₀']
      ring
    have h𝒜₁_P1 : 0 ≤ (𝒜₁.map fun a ↦ a.2 * (a.1 ^ 3 - a.1 ^ 4 / x₀)).sum := by
      set φ : ℝ → ℝ := fun x ↦ x ^ 3 - x ^ 4 / x₀
      have hφ0 : φ x₀ = 0 := by
        dsimp only [φ]; field_simp [hx₀_pos.ne']; ring
      have h0 : (𝒜₀.map fun a ↦ a.2 * φ a.1).sum = 0 := by
        rw [h𝒜₀_sum φ, hφ0, mul_zero]
      have htail : (𝒜_tail.map fun a ↦ a.2 * φ a.1).sum =
          (∑ i : Fin m, (A i.castSucc).2 * φ (A i.castSucc).1) -
            ∑ i ∈ S, β i * φ (A i.castSucc).1 := by
        have h1 : (𝒜_tail.map fun a ↦ a.2 * φ a.1).sum =
            ∑ i : Fin m, (if i ∈ S then (A i.castSucc).2 - β i else (A i.castSucc).2) *
              φ (A i.castSucc).1 := by
          simp [𝒜_tail, A', Function.comp_def, Finset.sum_eq_multiset_sum]
        rw [h1]
        have hpt : ∀ i : Fin m,
            (if i ∈ S then (A i.castSucc).2 - β i else (A i.castSucc).2) * φ (A i.castSucc).1 =
              (A i.castSucc).2 * φ (A i.castSucc).1 -
                (if i ∈ S then β i * φ (A i.castSucc).1 else 0) := by
          intro i; split_ifs <;> ring
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
      have horig : (𝒜.map fun a ↦ a.2 * φ a.1).sum =
          (∑ i : Fin m, (A i.castSucc).2 * φ (A i.castSucc).1) + p.2 * φ p.1 := by
        rw [← hA_map]
        have : (((Finset.univ : Finset (Fin (m + 1))).val.map A).map
            fun a ↦ a.2 * φ a.1).sum = ∑ j : Fin (m + 1), (A j).2 * φ (A j).1 := by
          simp [Function.comp_def, Finset.sum_eq_multiset_sum]
        rw [this, Fin.sum_univ_castSucc, hlastA]
      rw [Multiset.map_add, Multiset.sum_add]
      change 0 ≤ (𝒜₀.map fun a ↦ a.2 * φ a.1).sum + (𝒜_tail.map fun a ↦ a.2 * φ a.1).sum
      rw [h0, htail]
      linarith
    have h𝒜₁_P2 : (k : ℝ) * (n : ℝ) ^ 2 / (3 * (9 * Real.log n) ^ 2) ≤
        (𝒜₁.map fun a ↦ a.2 * (a.1 ^ 3 + a.1 ^ 4 / 2)).sum := by
      set ψ : ℝ → ℝ := fun x ↦ x ^ 3 + x ^ 4 / 2
      have hdiff : (𝒜₁.map fun a ↦ a.2 * ψ a.1).sum - (𝒜.map fun a ↦ a.2 * ψ a.1).sum =
          w₀' * ψ x₀ - (p.2 * ψ p.1 + ∑ i ∈ S, β i * ψ (A i.castSucc).1) := by
        have htail : (𝒜_tail.map fun a ↦ a.2 * ψ a.1).sum =
            (∑ i : Fin m, (A i.castSucc).2 * ψ (A i.castSucc).1) -
              ∑ i ∈ S, β i * ψ (A i.castSucc).1 := by
          have h1 : (𝒜_tail.map fun a ↦ a.2 * ψ a.1).sum =
              ∑ i : Fin m, (if i ∈ S then (A i.castSucc).2 - β i else (A i.castSucc).2) *
                ψ (A i.castSucc).1 := by
            simp [𝒜_tail, A', Function.comp_def, Finset.sum_eq_multiset_sum]
          rw [h1]
          have hpt : ∀ i : Fin m,
              (if i ∈ S then (A i.castSucc).2 - β i else (A i.castSucc).2) * ψ (A i.castSucc).1 =
                (A i.castSucc).2 * ψ (A i.castSucc).1 -
                  (if i ∈ S then β i * ψ (A i.castSucc).1 else 0) := by
            intro i; split_ifs <;> ring
          simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter]
        have horig : (𝒜.map fun a ↦ a.2 * ψ a.1).sum =
            (∑ i : Fin m, (A i.castSucc).2 * ψ (A i.castSucc).1) + p.2 * ψ p.1 := by
          rw [← hA_map]
          have : (((Finset.univ : Finset (Fin (m + 1))).val.map A).map
              fun a ↦ a.2 * ψ a.1).sum = ∑ j : Fin (m + 1), (A j).2 * ψ (A j).1 := by
            simp [Function.comp_def, Finset.sum_eq_multiset_sum]
          rw [this, Fin.sum_univ_castSucc, hlastA]
        rw [Multiset.map_add, Multiset.sum_add, h𝒜₀_sum ψ, htail, horig]
        ring
      let q : Fin (m + 1) → ℝ := Fin.lastCases p.2 (fun i ↦ if i ∈ S then β i else 0)
      have hq_nn : ∀ j ∈ (Finset.univ : Finset (Fin (m + 1))), 0 ≤ q j := by
        intro j _
        refine Fin.lastCases (by simpa [q] using hp_prop.2.le) (fun i ↦ ?_) j
        dsimp only [q]
        rw [Fin.lastCases_castSucc]
        split_ifs with hi
        · exact (hS i hi).1.le
        · exact le_rfl
      have hsum_q : ∑ j : Fin (m + 1), q j = w₀' := by
        rw [Fin.sum_univ_castSucc]
        simp only [q, Fin.lastCases_last, Fin.lastCases_castSucc, Finset.sum_ite_mem,
          Finset.univ_inter, w₀']
        ring
      set M : ℝ := p.2 * p.1 ^ 3 + ∑ i ∈ S, β i * (A i.castSucc).1 ^ 3
      have hsum_q3 : ∑ j : Fin (m + 1), q j * (A j).1 ^ 3 = M := by
        rw [Fin.sum_univ_castSucc]
        simp only [q, Fin.lastCases_last, Fin.lastCases_castSucc, hlastA, ite_mul, zero_mul,
          Finset.sum_ite_mem, Finset.univ_inter, M]
        ring
      have hsum_q4 : ∑ j : Fin (m + 1), q j * (A j).1 ^ 4 = M * x₀ := by
        have h4 : ∑ j : Fin (m + 1), q j * (A j).1 ^ 4 =
            p.2 * p.1 ^ 4 + ∑ i ∈ S, β i * (A i.castSucc).1 ^ 4 := by
          rw [Fin.sum_univ_castSucc]
          simp only [q, Fin.lastCases_last, Fin.lastCases_castSucc, hlastA, ite_mul, zero_mul,
            Finset.sum_ite_mem, Finset.univ_inter]
          ring
        rw [h4]
        have hbal_mul : (∑ i ∈ S, β i * (A i.castSucc).1 ^ 3) * x₀ -
            (∑ i ∈ S, β i * (A i.castSucc).1 ^ 4) +
            (p.2 * p.1 ^ 3 * x₀ - p.2 * p.1 ^ 4) = 0 := by
          have h1 : (∑ i ∈ S, β i * ((A i.castSucc).1 ^ 3 - (A i.castSucc).1 ^ 4 / x₀)) * x₀ =
              (∑ i ∈ S, β i * (A i.castSucc).1 ^ 3) * x₀ -
                (∑ i ∈ S, β i * (A i.castSucc).1 ^ 4) := by
            rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            field_simp [hx₀_pos.ne']
          have h2 : p.2 * (p.1 ^ 3 - p.1 ^ 4 / x₀) * x₀ =
              p.2 * p.1 ^ 3 * x₀ - p.2 * p.1 ^ 4 := by
            field_simp [hx₀_pos.ne']
          have h3 := congrArg (· * x₀) hbal
          simp only [add_mul, zero_mul] at h3
          linarith
        dsimp only [M]
        linarith
      have hM_pos : 0 < M := by
        have hp3 : 0 < p.2 * p.1 ^ 3 :=
          mul_pos hp_prop.2 (pow_pos (hx₀_pos.trans hp_prop.1) 3)
        have hS3 : 0 ≤ ∑ i ∈ S, β i * (A i.castSucc).1 ^ 3 := by
          refine Finset.sum_nonneg fun i hi ↦ ?_
          have hb := hbounds (A i.castSucc) (by
            rw [← hA_map]
            exact Multiset.mem_map.mpr ⟨i.castSucc, Finset.mem_def.mp (Finset.mem_univ _), rfl⟩)
          exact mul_nonneg (hS i hi).1.le (pow_nonneg hb.1.le 3)
        linarith
      have hpm := sum_mul_cube_pow_four_le (Finset.univ : Finset (Fin (m + 1)))
        (x := fun j ↦ (A j).1) hq_nn
      rw [hsum_q, hsum_q3, hsum_q4] at hpm
      have hM_le : M ≤ w₀' * x₀ ^ 3 := by
        have hM3_pos : 0 < M ^ 3 := pow_pos hM_pos 3
        have hfac : M ^ 3 * M ≤ M ^ 3 * (w₀' * x₀ ^ 3) := by linarith
        exact le_of_mul_le_mul_left hfac hM3_pos
      have hM4_le : M * x₀ ≤ w₀' * x₀ ^ 4 := by
        have := mul_le_mul_of_nonneg_right hM_le hx₀_pos.le
        linarith
      have hsum_ψ : p.2 * ψ p.1 + ∑ i ∈ S, β i * ψ (A i.castSucc).1 = M + M * x₀ / 2 := by
        have h4 : p.2 * p.1 ^ 4 + ∑ i ∈ S, β i * (A i.castSucc).1 ^ 4 = M * x₀ := by
          rw [← hsum_q4, Fin.sum_univ_castSucc]
          simp only [q, Fin.lastCases_last, Fin.lastCases_castSucc, hlastA, ite_mul, zero_mul,
            Finset.sum_ite_mem, Finset.univ_inter]
          ring
        have hsplit : ∑ i ∈ S, β i * ψ (A i.castSucc).1 =
            (∑ i ∈ S, β i * (A i.castSucc).1 ^ 3) +
              (∑ i ∈ S, β i * (A i.castSucc).1 ^ 4) / 2 := by
          simp only [ψ, mul_add, Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsplit]
        dsimp only [ψ, M] at h4 ⊢
        linarith
      have hdiff_nn : 0 ≤ w₀' * ψ x₀ - (p.2 * ψ p.1 + ∑ i ∈ S, β i * ψ (A i.castSucc).1) := by
        rw [hsum_ψ]
        dsimp only [ψ]
        linarith
      linarith
    have h𝒜₁_fpc : IsFractionalPseudocover n k 𝒜₁ :=
      isFractionalPseudocover_iff.mpr ⟨hk, h𝒜₁_bounds, h𝒜₁_P1, h𝒜₁_P2⟩
    have h𝒜₁_large_card : (largePseudocoverElems k 𝒜₁).card = d := by
      have hL0 : largePseudocoverElems k 𝒜₀ = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro a ha
        have ⟨ha0, hgt, _⟩ := mem_largePseudocoverElems.mp ha
        rcases Multiset.mem_add.mp ha0 with hq | hr
        · have heq : a = (x₀, 1) := Multiset.mem_singleton.mp (Multiset.mem_of_mem_nsmul hq)
          rw [heq] at hgt; exact lt_irrefl _ hgt
        · have heq : a = (x₀, r) := Multiset.mem_singleton.mp hr
          rw [heq] at hgt; exact lt_irrefl _ hgt
      have hL_tail_card : (largePseudocoverElems k 𝒜_tail).card =
          (largePseudocoverElems k (𝒜.erase p)).card := by
        have hrest : ((Finset.univ : Finset (Fin m)).val.map fun i ↦ A i.castSucc) = 𝒜.erase p := by
          rw [← hL]
          have hlist : List.ofFn (fun i : Fin m ↦ A i.castSucc) = L :=
            List.ext_getElem (by simp [m]) (fun i hi _ ↦ by simp [A])
          rw [Fin.univ_val_map, hlist]
        rw [← hrest, largePseudocoverElems_def, largePseudocoverElems_def]
        dsimp only [𝒜_tail]
        simp only [Multiset.filter_map, Multiset.card_map]
        congr 1
        refine Multiset.filter_congr fun i _ ↦ ?_
        dsimp only [A', Function.comp_def]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          have hle : (A i.castSucc).1 ≤ x₀ := (hS i hi).2.2
          exact ⟨fun h ↦ (not_lt_of_ge hle h.1).elim, fun h ↦ (not_lt_of_ge hle h.1).elim⟩
        · simp [hi]
      have h𝒜_split : (largePseudocoverElems k 𝒜).card =
          (largePseudocoverElems k (𝒜.erase p)).card + 1 := by
        rw [largePseudocoverElems_def, largePseudocoverElems_def]
        conv_lhs => rw [← h𝒜_eq]
        convert congrArg Multiset.card
          (Multiset.filter_cons_of_pos
            (p := fun q : ℝ × ℝ ↦ (8 * (k : ℝ) - 2) < q.1 ∧ 0 < q.2)
            (𝒜.erase p) hp_prop) using 1
        simp
      rw [largePseudocoverElems_add, hL0, zero_add, hL_tail_card]
      omega
    obtain ⟨𝒜', h𝒜', hw', hL'⟩ := ih 𝒜₁ h𝒜₁_fpc h𝒜₁_large_card
    exact ⟨𝒜', h𝒜', hw'.trans h𝒜₁_wt, hL'⟩

/-- Every $k$-Fractional Pseudocover for $n \ge 2$ has weight at least
$\frac{1}{10^6} \frac{n^2}{k^3 \log^2 n}$. -/
theorem proposition4_6_fpc_lower_bound {n k : ℕ} {𝒜 : Multiset (ℝ × ℝ)}
    (hn : 2 ≤ n) (h𝒜 : IsFractionalPseudocover n k 𝒜) :
    (1 / 1000000 : ℝ) * (n : ℝ) ^ 2 / ((k : ℝ) ^ 3 * (Real.log n) ^ 2) ≤ pseudoWeight 𝒜 := by
  obtain ⟨𝒜', h𝒜', hw', hL'⟩ := claim4_8_eliminate_large h𝒜
  obtain ⟨hk, hbounds, _, hP2⟩ := isFractionalPseudocover_iff.mp h𝒜'
  set x₀ : ℝ := 8 * (k : ℝ) - 2
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hx₀_ge : (2 : ℝ) ≤ x₀ := by linarith
  have hx₀_le : x₀ ≤ 8 * (k : ℝ) := by linarith
  have hx₀_pos : 0 < x₀ := by linarith
  have hlog : 0 < Real.log n := lt_of_lt_of_le (by norm_num)
    (half_le_log_two.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn)))
  have hsum_le : (𝒜'.map fun p ↦ p.2 * (p.1 ^ 3 + p.1 ^ 4 / 2)).sum ≤
      pseudoWeight 𝒜' * x₀ ^ 4 := by
    have hpt : ∀ p ∈ 𝒜', p.2 * (p.1 ^ 3 + p.1 ^ 4 / 2) ≤ p.2 * x₀ ^ 4 := by
      intro p hp
      obtain ⟨hxpos, hw_nn, _⟩ := hbounds p hp
      by_cases hw0 : p.2 = 0
      · simp [hw0]
      · have hwpos : 0 < p.2 := lt_of_le_of_ne hw_nn (Ne.symm hw0)
        have hnot : p ∉ largePseudocoverElems k 𝒜' := by rw [hL']; simp
        have hxle : p.1 ≤ x₀ := by
          by_contra hgt
          exact hnot (mem_largePseudocoverElems.mpr ⟨hp, not_le.mp hgt, hwpos⟩)
        have hpow3 : p.1 ^ 3 ≤ x₀ ^ 3 := pow_le_pow_left₀ hxpos.le hxle 3
        have hpow4 : p.1 ^ 4 ≤ x₀ ^ 4 := pow_le_pow_left₀ hxpos.le hxle 4
        have hcube : x₀ ^ 3 ≤ x₀ ^ 4 / 2 := by
          have : x₀ ^ 3 * 2 ≤ x₀ ^ 3 * x₀ :=
            mul_le_mul_of_nonneg_left hx₀_ge (pow_nonneg hx₀_pos.le 3)
          linarith [show x₀ ^ 4 = x₀ ^ 3 * x₀ by ring]
        exact mul_le_mul_of_nonneg_left (by linarith) hw_nn
    have hle := Multiset.sum_map_le_sum_map (s := 𝒜') (fun p ↦ p.2 * (p.1 ^ 3 + p.1 ^ 4 / 2))
      (fun p ↦ p.2 * x₀ ^ 4) hpt
    have hrhs : (𝒜'.map fun p ↦ p.2 * x₀ ^ 4).sum = pseudoWeight 𝒜' * x₀ ^ 4 := by
      rw [pseudoWeight_def, ← Multiset.sum_map_mul_right]
    exact hle.trans_eq hrhs
  have hchain : (k : ℝ) * (n : ℝ) ^ 2 / (3 * (9 * Real.log n) ^ 2) ≤ pseudoWeight 𝒜 * x₀ ^ 4 := by
    rw [← hw']
    exact hP2.trans hsum_le
  have hx₀4_le : x₀ ^ 4 ≤ 4096 * (k : ℝ) ^ 4 := by
    have h1 : x₀ ^ 4 ≤ (8 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ hx₀_pos.le hx₀_le 4
    linarith [show (8 * (k : ℝ)) ^ 4 = 4096 * (k : ℝ) ^ 4 by ring]
  have hw_nn : 0 ≤ pseudoWeight 𝒜 := by
    rw [← hw', pseudoWeight_def]
    exact Multiset.sum_nonneg fun r hr ↦ by
      rcases Multiset.mem_map.mp hr with ⟨p, hp, rfl⟩
      exact (hbounds p hp).2.1
  have hchain2 : (k : ℝ) * (n : ℝ) ^ 2 / (3 * (9 * Real.log n) ^ 2) ≤
      pseudoWeight 𝒜 * (4096 * (k : ℝ) ^ 4) :=
    hchain.trans (mul_le_mul_of_nonneg_left hx₀4_le hw_nn)
  rw [div_le_iff₀ (by positivity)] at hchain2 ⊢
  have hpos_fac : 0 < 995328 * (k : ℝ) := by positivity
  have hkn : 0 ≤ (k : ℝ) * (n : ℝ) ^ 2 := by positivity
  have hl : 995328 * (k : ℝ) * ((1 / 1000000 : ℝ) * (n : ℝ) ^ 2) ≤ (k : ℝ) * (n : ℝ) ^ 2 := by
    nlinarith
  have hr : pseudoWeight 𝒜 * (4096 * (k : ℝ) ^ 4) * (3 * (9 * Real.log n) ^ 2) =
      995328 * (k : ℝ) * (pseudoWeight 𝒜 * ((k : ℝ) ^ 3 * (Real.log n) ^ 2)) := by
    ring
  have hmul_le : 995328 * (k : ℝ) * ((1 / 1000000 : ℝ) * (n : ℝ) ^ 2) ≤
      995328 * (k : ℝ) * (pseudoWeight 𝒜 * ((k : ℝ) ^ 3 * (Real.log n) ^ 2)) := by
    linarith
  exact le_of_mul_le_mul_left hmul_le hpos_fac

/-- Deterministic lower bound on $\Phi_k(G)$ for graphs satisfying Property $\mathscr{P}_1$:
there exists an absolute constant $c_1 > 0$ such that for every $\varepsilon > 0$ there is
$n_1(\varepsilon)$ with $\Phi_k(G) \ge c_1 n^2 / (k^3 \log^2 n)$ whenever $n \ge n_1(\varepsilon)$
and $1 < k < n^{1/2 - \varepsilon}$. -/
theorem lemma3_2_lower_bound :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ε : ℝ, 0 < ε → ∃ n₁ : ℕ,
      ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ),
        n₁ ≤ Fintype.card V → 1 < k →
        (k : ℝ) < (Fintype.card V : ℝ) ^ ((1 / 2 : ℝ) - ε) →
        SatisfiesP1 G →
          c₁ * (Fintype.card V : ℝ) ^ 2 /
            ((k : ℝ) ^ 3 * (Real.log (Fintype.card V)) ^ 2) ≤ (kCoverNumber G k : ℝ) := by
  refine ⟨1 / 1000000, by norm_num, fun ε hε ↦ ?_⟩
  obtain ⟨n₁, hcor⟩ := corollary4_5_kCoverNumber_ge_sInf_fpc ε hε
  obtain ⟨n₂, hfpc⟩ := claim4_4_cover_to_fpc ε hε
  refine ⟨max (max n₁ n₂) 2, fun {V} _ G k hn hk hklt hG ↦ ?_⟩
  have hn₁ : n₁ ≤ Fintype.card V := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn₂ : n₂ ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn2 : 2 ≤ Fintype.card V := (le_max_right _ _).trans hn
  have hinf := hcor G k hn₁ hk hklt hG
  obtain ⟨𝒞, _, h𝒞⟩ := exists_card_eq_kCoverNumber G (by omega : 1 ≤ k)
  let 𝒞' := 𝒞.filter Finset.Nonempty
  obtain ⟨h𝒜₀, hw₀⟩ := hfpc G k 𝒞' hn₂ hk hklt hG (isKCover_filter_nonempty h𝒞)
    (fun C hC ↦ (Multiset.mem_filter.mp hC).2)
  have hne : {w : ℝ | ∃ 𝒜 : Multiset (ℝ × ℝ),
      IsFractionalPseudocover (Fintype.card V) k 𝒜 ∧ pseudoWeight 𝒜 = w}.Nonempty :=
    ⟨(𝒞'.card : ℝ), _, h𝒜₀, hw₀⟩
  have hlb : (1 / 1000000 : ℝ) * (Fintype.card V : ℝ) ^ 2 /
      ((k : ℝ) ^ 3 * (Real.log (Fintype.card V)) ^ 2) ≤
      sInf {w : ℝ | ∃ 𝒜 : Multiset (ℝ × ℝ),
        IsFractionalPseudocover (Fintype.card V) k 𝒜 ∧ pseudoWeight 𝒜 = w} := by
    refine le_csInf hne ?_
    rintro w ⟨𝒜, h𝒜, rfl⟩
    exact proposition4_6_fpc_lower_bound hn2 h𝒜
  exact hlb.trans hinf

end Papers.arxiv_2403_01563
