module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthijs Ebbens, Nicole Funk, Jan
   Höckendorff, Christian Sohler, Vera Weil, "A Subquadratic Time Approximation Algorithm for
   Individually Fair k-Center", arXiv:2412.04943, https://arxiv.org/abs/2412.04943. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04943.Subquadratic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Intended-Domain Witnesses and Counterexamples for `arXiv:2412.04943`

This module provides:

1. `intended_domain_joint_witness`: an unconditional, non-degenerate finite metric space (six
   points `{1, 2, 4, 8, 16, 32} ⊂ ℝ` with `k = 1`, `α = 1`, `ε = 1 / 2`, `δ = 1 / 2`) jointly
   satisfying all hypotheses of `theorem_result_discrete`, `costCandidatesProg_spec`,
   `fairSampling_prob_ge`, `lemma_approx_fair_radii`, and `theorem_subquadratic_time`, while
   entering the genuine subquadratic branch of Algorithm 6 (`6 * k ≤ n` and `k^2 / ε ≤ n^2 \ln n`)
   with strictly positive fairness radii and optimal cost.
2. Three concrete counterexample theorems backing `## Formalization Notes` in `README.md`:
   * `fairCenter_card_not_antitone`: demonstrates that `|FairCenter(k, α, Δ, r_k)|` is NOT
     monotone non-increasing in `Δ` below `Δ*` (jumping from `2 ≤ k` at `Δ = 1` to `3 > k` at
     `Δ = 3 / 2` on a 6-point metric space in `ℝ × ℝ`), explaining why binary search over `Δ`
     (`main.tex:266, 547`) is verified via suffix validity (`eval_medianSearchProg_spec`).
   * `swapped_bicriteria_tuple_counterexample`: demonstrates on `{0, 1, 9, 10, 100, 120} ⊂ ℝ` that
     `FairCenter(k, α, Δ, \tilde{r})` with `r_k ≤ \tilde{r} ≤ 5 r_k` satisfies
     `IsBicriteriaApprox k α (2 + ε) 10` (cost factor `2 + ε`, fairness factor `10`, as proved at
     `main.tex:576-578`) while violating the swapped literal Definition at `main.tex:168-176`
     (`IsBicriteriaApprox k α 10 (2 + ε)`).
   * `fairCenter_exact_radii_exceeds_k_counterexample`: demonstrates on `{0, 1, 9, 10, 100, 120}
     ⊂ ℝ` that `|FairCenter(k, α, Δ, \tilde{r})| ≤ k` does NOT imply
     `|FairCenter(k, α, Δ, r_k)| ≤ k`, justifying replacing the printed `r_k` at `main.tex:554`
     with `\tilde{r}` (matching the proof at `main.tex:573-579`).
-/

public section

namespace Papers.arxiv_2412_04943

section CardHelpers

private theorem card_pair_ne {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    ({a, b} : Finset α).card = 2 :=
  Finset.card_pair h

private theorem card_triple_ne {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private theorem card_quad_ne {α : Type*} [DecidableEq α] {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]), card_triple_ne hbc hbd hcd]

private theorem card_six_ne {α : Type*} [DecidableEq α] {a b c d e f : α}
    (ha : a ∉ ({b, c, d, e, f} : Finset α))
    (hb : b ∉ ({c, d, e, f} : Finset α))
    (hc : c ∉ ({d, e, f} : Finset α))
    (hd : d ∉ ({e, f} : Finset α))
    (hef : e ≠ f) :
    ({a, b, c, d, e, f} : Finset α).card = 6 := by
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb,
    Finset.card_insert_of_notMem hc, Finset.card_insert_of_notMem hd, Finset.card_pair hef]

end CardHelpers

section JointWitness

/-- Six-point witness set `{1, 2, 4, 8, 16, 32} ⊂ ℝ` with strictly distinct distances from every
point. -/
private noncomputable def witnessSet : Finset ℝ := {1, 2, 4, 8, 16, 32}

private theorem card_witnessSet : witnessSet.card = 6 := by
  classical
  refine card_six_ne ?_ ?_ ?_ ?_ (by norm_num) <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> norm_num

/-- **Unconditional Intended-Domain Joint Witness**: there exists a non-degenerate 6-point finite
metric space `P` (`{1, 2, 4, 8, 16, 32} ⊂ ℝ`) with `k = 1`, `α = 1`, `ε = 1 / 2`, `δ = 1 / 2`
jointly satisfying every hypothesis of Theorem 1 (`theorem_result_discrete`), Lemma 3
(`costCandidatesProg_spec`), Lemma 4 (`fairSampling_prob_ge`), Lemma 5 (`lemma_approx_fair_radii`),
and Theorem 2 (`theorem_subquadratic_time`), exercising the genuine subquadratic branch of
Algorithm 6 (`6 * k ≤ |P|` and `k^2 / ε ≤ |P|^2 \ln |P|`), with strictly positive fairness radii
and strictly positive optimal cost. -/
theorem intended_domain_joint_witness :
    ∃ (P : Type) (_ : MetricSpace P) (_ : Fintype P) (_ : Nonempty P),
      let k : ℕ := 1
      let α : ℝ := 1
      let ε : ℝ := 1 / 2
      let δ : ℝ := 1 / 2
      0 < k ∧ 2 ≤ Fintype.card P ∧ 6 * k ≤ Fintype.card P ∧
      0 < α ∧ 0 < ε ∧ 0 < δ ∧ δ < 1 ∧
      (k : ℝ) ^ 2 / ε ≤ (Fintype.card P : ℝ) ^ 2 * Real.log (Fintype.card P : ℝ) ∧
      (∀ p : P, Function.Injective (dist p)) ∧
      (∀ p : P, 0 < fairRadius k p) ∧
      (∃ C : Finset P, IsFeasible k α C) ∧
      (0 : WithTop ℝ) < fairOptCost P k α := by
  have : Nonempty ↥witnessSet := ⟨⟨1, by simp [witnessSet]⟩⟩
  refine ⟨↥witnessSet, inferInstance, inferInstance, this, ?_⟩
  have hcard : Fintype.card ↥witnessSet = 6 := by
    rw [Fintype.card_coe]
    exact card_witnessSet
  have hbranch : ((1 : ℕ) : ℝ) ^ 2 / (1 / 2 : ℝ) ≤
      (Fintype.card ↥witnessSet : ℝ) ^ 2 * Real.log (Fintype.card ↥witnessSet : ℝ) := by
    rw [hcard]
    have hlog6 : (1 : ℝ) / 2 ≤ Real.log (6 : ℝ) :=
      half_le_log_two.trans (Real.log_le_log (by norm_num) (by norm_num))
    push_cast
    linarith
  have hinj : ∀ p : ↥witnessSet, Function.Injective (dist p) := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ h
    simp only [Subtype.dist_eq, Real.dist_eq] at h
    rcases abs_eq_abs.1 h with h1 | h2
    · exact Subtype.ext (by linarith)
    · by_cases hbc : b = c
      · exact Subtype.ext hbc
      · exfalso
        have hsum : b + c = 2 * a := by linarith
        simp only [witnessSet, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hbc rfl |
          (rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at hsum)
  have hrank6 : fairRank (Fintype.card ↥witnessSet) 1 = 6 := by
    rw [hcard]
    have hle : fairRank 6 1 ≤ 6 := (fairRank_bounds (by omega) (by omega)).2
    have hge : 6 ≤ fairRank 6 1 := by
      have h1 := div_le_card_closedBallFinset_fairRadius (P := ↥witnessSet) (k := 1)
        (by omega) ⟨1, by simp [witnessSet]⟩
      have h2 := card_closedBallFinset_fairRadius_eq (P := ↥witnessSet) (m := 1)
        (by omega) (hinj ⟨1, by simp [witnessSet]⟩)
      rw [h2, hcard] at h1
      have h6 : (6 : ℝ) ≤ (fairRank 6 1 : ℝ) := by simpa using h1
      exact_mod_cast h6
    omega
  have hrad_pos : ∀ p : ↥witnessSet, 0 < fairRadius 1 p := by
    intro p
    by_contra hle
    push Not at hle
    have hcard_le : fairRank (Fintype.card ↥witnessSet) 1 ≤ (closedBallFinset p 0).card :=
      (fairRadius_le_iff (by omega) p 0).1 hle
    have hsub : closedBallFinset p 0 ⊆ {p} := by
      intro q hq
      rw [mem_closedBallFinset] at hq
      rw [Finset.mem_singleton]
      exact (dist_eq_zero.1 (le_antisymm hq dist_nonneg)).symm
    have h1 : (closedBallFinset p 0).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    omega
  have hfeas : ∃ C : Finset ↥witnessSet, IsFeasible 1 1 C := by
    let p16 : ↥witnessSet := ⟨16, by simp [witnessSet]⟩
    refine ⟨{p16}, isFeasible_iff.2 ⟨by simp, isIndividuallyFair_iff.2 fun p => ?_⟩⟩
    have hfull : closedBallFinset p (fairRadius 1 p) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have h1 := fairRank_le_card_closedBallFinset_fairRadius (k := 1) (by omega) p
      have h2 := Finset.card_le_univ (closedBallFinset p (fairRadius 1 p))
      omega
    have hmem : p16 ∈ closedBallFinset p (fairRadius 1 p) := by
      rw [hfull]; exact Finset.mem_univ _
    have hd : dist p p16 ≤ fairRadius 1 p := mem_closedBallFinset.1 hmem
    have hcd : centerDist ({p16} : Finset ↥witnessSet) p ≤ (dist p p16 : WithTop ℝ) :=
      Finset.inf_le (f := fun c : ↥witnessSet => (dist p c : WithTop ℝ))
        (Finset.mem_singleton_self _)
    exact hcd.trans (WithTop.coe_le_coe.2 (by linarith))
  have hopt_pos : (0 : WithTop ℝ) < fairOptCost ↥witnessSet 1 1 := by
    obtain ⟨C, hC_feas, hC_eq⟩ := exists_feasible_eq_fairOptCost hfeas
    rw [← hC_eq]
    obtain ⟨c, hc⟩ := hC_feas.nonempty
    have hC_le1 : C.card ≤ 1 := (isFeasible_iff.1 hC_feas).1
    have hC_sing : C = {c} := by
      have hcard1 : C.card = 1 := le_antisymm hC_le1 (Finset.card_pos.2 ⟨c, hc⟩)
      obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
      rw [hx] at hc
      rw [hx, Finset.mem_singleton.1 hc]
    let p1 : ↥witnessSet := ⟨1, by simp [witnessSet]⟩
    let p32 : ↥witnessSet := ⟨32, by simp [witnessSet]⟩
    have hpos : (0 : ℝ) < max (dist p1 c) (dist p32 c) := by
      by_cases h1 : c = p1
      · subst h1
        have : (0 : ℝ) < dist p32 p1 := by
          simp only [p32, p1, Subtype.dist_eq, Real.dist_eq]
          norm_num
        exact lt_max_of_lt_right this
      · exact lt_max_of_lt_left (dist_pos.2 (Ne.symm h1))
    have hcd_eq : ∀ q : ↥witnessSet, centerDist C q = (dist q c : WithTop ℝ) := by
      intro q
      simp [hC_sing]
    have hle1 : (dist p1 c : WithTop ℝ) ≤ clusteringCost C := by
      rw [← hcd_eq p1]
      exact Finset.le_sup' (centerDist C) (Finset.mem_univ p1)
    have hle2 : (dist p32 c : WithTop ℝ) ≤ clusteringCost C := by
      rw [← hcd_eq p32]
      exact Finset.le_sup' (centerDist C) (Finset.mem_univ p32)
    have hmax_le : ((max (dist p1 c) (dist p32 c) : ℝ) : WithTop ℝ) ≤ clusteringCost C := by
      exact max_le hle1 hle2
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.2 hpos) hmax_le
  refine ⟨by omega, by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num,
    hbranch, hinj, hrad_pos, hfeas, hopt_pos⟩

end JointWitness

/-! ### Counterexample 1: Non-Monotonicity of `|FairCenter(k, α, Δ, r_k)|` in `Δ` -/

section NonMonotonicityCounterexample

private noncomputable def nonMonoSet : Finset (ℝ × ℝ) :=
  {(0, 0), (0, 1 / 2), (0, -1 / 2), (3, 0), (7 / 2, 2), (7 / 2, -2)}

private theorem card_nonMonoSet : nonMonoSet.card = 6 := by
  classical
  refine card_six_ne ?_ ?_ ?_ ?_ (by intro h; simp only [Prod.mk.injEq] at h; norm_num at h) <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] <;> norm_num

/-- Helper to pin `fairRadius k p = r` by exhibiting `|B(p, r)| ≥ fairRank n k` and showing fewer
than `fairRank n k` points lie strictly inside radius `r`. -/
private theorem fairRadius_eq_of_card_bounds {P : Type*} [MetricSpace P] [Fintype P] [Nonempty P]
    {k : ℕ} (hk : 0 < k) (p : P) (r : ℝ)
    (hge : fairRank (Fintype.card P) k ≤ (closedBallFinset p r).card)
    (hlt : (Finset.univ.filter fun q : P => dist p q < r).card < fairRank (Fintype.card P) k) :
    fairRadius k p = r := by
  classical
  refine le_antisymm ((fairRadius_le_iff hk p r).2 hge) ?_
  by_contra hlt_r
  push Not at hlt_r
  have h1 := (fairRadius_le_iff hk p (fairRadius k p)).1 le_rfl
  have hsub : closedBallFinset p (fairRadius k p) ⊆
      Finset.univ.filter fun q : P => dist p q < r := by
    intro q hq
    rw [mem_closedBallFinset] at hq
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, lt_of_le_of_lt hq hlt_r⟩
  have h2 := Finset.card_le_card hsub
  omega

/-- Helper: `fairRank 6 2 = 3`. -/
private theorem fairRank_six_two : fairRank 6 2 = 3 := by
  classical
  let a : ↥nonMonoSet := ⟨(0, 0), by simp [nonMonoSet]⟩
  let e : ↥nonMonoSet := ⟨(0, 1 / 2), by simp [nonMonoSet]⟩
  let f : ↥nonMonoSet := ⟨(0, -1 / 2), by simp [nonMonoSet]⟩
  have hcard : Fintype.card ↥nonMonoSet = 6 := by rw [Fintype.card_coe]; exact card_nonMonoSet
  have hae : a ≠ e := by
    intro h; simp only [a, e, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have haf : a ≠ f := by
    intro h; simp only [a, f, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have hef : e ≠ f := by
    intro h; simp only [e, f, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have hball3 : (closedBallFinset a (1 / 2)).card = 3 := by
    have hset : closedBallFinset a (1 / 2) = {a, e, f} := by
      ext ⟨⟨x, y⟩, hxy⟩
      simp only [mem_closedBallFinset, a, e, f, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq,
        Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq]
      simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;> norm_num
    rw [hset]
    exact card_triple_ne hae haf hef
  have hle : fairRank 6 2 ≤ 3 := by
    have h := (card_closedBallFinset_ge_div_iff (P := ↥nonMonoSet) 2 a (1 / 2)).1
    rw [hcard, hball3] at h
    exact h (by norm_num)
  have hge : 3 ≤ fairRank 6 2 := by
    by_contra hlt3
    have hball2 : (closedBallFinset e (1 / 2)).card = 2 := by
      have hset : closedBallFinset e (1 / 2) = {a, e} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [mem_closedBallFinset, a, e, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq,
          Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset]
      exact card_pair_ne hae
    have hdiv := (card_closedBallFinset_ge_div_iff (P := ↥nonMonoSet) 2 e (1 / 2)).2
      (by rw [hcard, hball2]; omega)
    rw [hcard, hball2] at hdiv
    norm_num at hdiv
  omega

/-- **Counterexample 1 (`## Formalization Notes`)**: `|FairCenter(k, α, Δ, r_k)|` is NOT monotone
non-increasing in `Δ` below `Δ*`. On the 6-point subset
`{(0, 0), (0, 1/2), (0, -1/2), (3, 0), (7/2, 2), (7/2, -2)} ⊂ ℝ × ℝ` (with `ℓ∞` metric),
`k = 2`, and `α = 10`, there exists a feasible solution, `order` covers `P` sorted non-decreasingly
by `r_2`, yet `|FairCenter(2, 10, 1, r_2)| = 2 ≤ k` while
`|FairCenter(2, 10, 3/2, r_2)| = 3 > k`. -/
theorem fairCenter_card_not_antitone :
    ∃ (P : Type) (_ : MetricSpace P) (_ : Fintype P) (_ : Nonempty P)
      (order : List P) (Δ₁ Δ₂ : ℝ),
      0 ≤ Δ₁ ∧ Δ₁ < Δ₂ ∧
      (∀ p : P, p ∈ order) ∧
      (order.Pairwise fun p q => fairRadius 2 p ≤ fairRadius 2 q) ∧
      (∃ C : Finset P, IsFeasible 2 10 C) ∧
      (fairCenter 10 Δ₁ (fairRadius 2) order).card = 2 ∧
      (fairCenter 10 Δ₂ (fairRadius 2) order).card = 3 := by
  classical
  let a : ↥nonMonoSet := ⟨(0, 0), by simp [nonMonoSet]⟩
  let e : ↥nonMonoSet := ⟨(0, 1 / 2), by simp [nonMonoSet]⟩
  let f : ↥nonMonoSet := ⟨(0, -1 / 2), by simp [nonMonoSet]⟩
  let b : ↥nonMonoSet := ⟨(3, 0), by simp [nonMonoSet]⟩
  let c : ↥nonMonoSet := ⟨(7 / 2, 2), by simp [nonMonoSet]⟩
  let d : ↥nonMonoSet := ⟨(7 / 2, -2), by simp [nonMonoSet]⟩
  have : Nonempty ↥nonMonoSet := ⟨a⟩
  let ord : List ↥nonMonoSet := [a, e, f, b, c, d]
  have hcard : Fintype.card ↥nonMonoSet = 6 := by rw [Fintype.card_coe]; exact card_nonMonoSet
  have hrank : fairRank (Fintype.card ↥nonMonoSet) 2 = 3 := by rw [hcard]; exact fairRank_six_two
  have hae : a ≠ e := by
    intro h; simp only [a, e, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have haf : a ≠ f := by
    intro h; simp only [a, f, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have hab : a ≠ b := by
    intro h; simp only [a, b, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have hac : a ≠ c := by
    intro h; simp only [a, c, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have had : a ≠ d := by
    intro h; simp only [a, d, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have hef : e ≠ f := by
    intro h; simp only [e, f, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have hbc : b ≠ c := by
    intro h; simp only [b, c, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have hbd : b ≠ d := by
    intro h; simp only [b, d, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  have hcd : c ≠ d := by
    intro h; simp only [c, d, Subtype.ext_iff, Prod.mk.injEq] at h; norm_num at h
  -- Exact `2`-fairness radii: `r_2(a) = 1/2`, `r_2(e) = 1`, `r_2(f) = 1`, `r_2(b) = 2`,
  -- `r_2(c) = 7/2`, `r_2(d) = 7/2`.
  have hra : fairRadius 2 a = 1 / 2 := by
    refine fairRadius_eq_of_card_bounds (by omega) a (1 / 2) ?_ ?_
    · rw [hrank]
      have hset : closedBallFinset a (1 / 2) = {a, e, f} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [mem_closedBallFinset, a, e, f, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq,
          Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset, card_triple_ne hae haf hef]
    · rw [hrank]
      have hset : (Finset.univ.filter fun q : ↥nonMonoSet => dist a q < 1 / 2) = {a} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, Subtype.dist_eq, Prod.dist_eq,
          Real.dist_eq, Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset]; simp
  have hre : fairRadius 2 e = 1 := by
    refine fairRadius_eq_of_card_bounds (by omega) e 1 ?_ ?_
    · rw [hrank]
      have hset : closedBallFinset e 1 = {a, e, f} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [mem_closedBallFinset, a, e, f, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq,
          Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset, card_triple_ne hae haf hef]
    · rw [hrank]
      have hset : (Finset.univ.filter fun q : ↥nonMonoSet => dist e q < 1) = {a, e} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, e, Subtype.dist_eq,
          Prod.dist_eq, Real.dist_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset, card_pair_ne hae]; omega
  have hrf : fairRadius 2 f = 1 := by
    refine fairRadius_eq_of_card_bounds (by omega) f 1 ?_ ?_
    · rw [hrank]
      have hset : closedBallFinset f 1 = {a, e, f} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [mem_closedBallFinset, a, e, f, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq,
          Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset, card_triple_ne hae haf hef]
    · rw [hrank]
      have hset : (Finset.univ.filter fun q : ↥nonMonoSet => dist f q < 1) = {a, f} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, a, f, Subtype.dist_eq,
          Prod.dist_eq, Real.dist_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset, card_pair_ne haf]; omega
  have hrb : fairRadius 2 b = 2 := by
    refine fairRadius_eq_of_card_bounds (by omega) b 2 ?_ ?_
    · rw [hrank]
      have hset : closedBallFinset b 2 = {b, c, d} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [mem_closedBallFinset, b, c, d, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq,
          Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset, card_triple_ne hbc hbd hcd]
    · rw [hrank]
      have hset : (Finset.univ.filter fun q : ↥nonMonoSet => dist b q < 2) = {b} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, Subtype.dist_eq, Prod.dist_eq,
          Real.dist_eq, Finset.mem_singleton, Subtype.ext_iff, Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset]; simp
  have hrc : fairRadius 2 c = 7 / 2 := by
    refine fairRadius_eq_of_card_bounds (by omega) c (7 / 2) ?_ ?_
    · rw [hrank]
      have hsub : ({a, b, c} : Finset ↥nonMonoSet) ⊆ closedBallFinset c (7 / 2) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_closedBallFinset]
        rcases hq with rfl | rfl | rfl <;>
          (simp only [a, b, c, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num)
      exact (card_triple_ne hab hac hbc) ▸ Finset.card_le_card hsub
    · rw [hrank]
      have hset : (Finset.univ.filter fun q : ↥nonMonoSet => dist c q < 7 / 2) = {b, c} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, c, Subtype.dist_eq,
          Prod.dist_eq, Real.dist_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset, card_pair_ne hbc]; omega
  have hrd : fairRadius 2 d = 7 / 2 := by
    refine fairRadius_eq_of_card_bounds (by omega) d (7 / 2) ?_ ?_
    · rw [hrank]
      have hsub : ({a, b, d} : Finset ↥nonMonoSet) ⊆ closedBallFinset d (7 / 2) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rw [mem_closedBallFinset]
        rcases hq with rfl | rfl | rfl <;>
          (simp only [a, b, d, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num)
      exact (card_triple_ne hab had hbd) ▸ Finset.card_le_card hsub
    · rw [hrank]
      have hset : (Finset.univ.filter fun q : ↥nonMonoSet => dist d q < 7 / 2) = {b, d} := by
        ext ⟨⟨x, y⟩, hxy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, b, d, Subtype.dist_eq,
          Prod.dist_eq, Real.dist_eq, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff,
          Prod.mk.injEq]
        simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ <;> norm_num
      rw [hset, card_pair_ne hbd]; omega
  -- Trace `fairCenterList` at `Δ₁ = 1` → `[a, b]`
  have hfc1 : fairCenterList 10 1 (fairRadius 2) ord = [a, b] := by
    rw [fairCenterList_eq_aux]
    dsimp only [ord]
    rw [fairCenterAux_cons_of_gt 10 1 (fairRadius 2) a _ [] (by simp)]
    simp only [List.nil_append]
    rw [fairCenterAux_cons_of_le 10 1 (fairRadius 2) e _ [a] ⟨a, by simp, by
      rw [hre]; simp only [e, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_le 10 1 (fairRadius 2) f _ [a] ⟨a, by simp, by
      rw [hrf]; simp only [f, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_gt 10 1 (fairRadius 2) b _ [a] (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      rw [hrb]; simp only [b, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num)]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_cons_of_le 10 1 (fairRadius 2) c _ [a, b] ⟨b, by simp, by
      rw [hrc]; simp only [c, b, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_le 10 1 (fairRadius 2) d _ [a, b] ⟨b, by simp, by
      rw [hrd]; simp only [d, b, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_nil]
  -- Trace `fairCenterList` at `Δ₂ = 3 / 2` → `[a, c, d]`
  have hfc2 : fairCenterList 10 (3 / 2) (fairRadius 2) ord = [a, c, d] := by
    rw [fairCenterList_eq_aux]
    dsimp only [ord]
    rw [fairCenterAux_cons_of_gt 10 (3 / 2) (fairRadius 2) a _ [] (by simp)]
    simp only [List.nil_append]
    rw [fairCenterAux_cons_of_le 10 (3 / 2) (fairRadius 2) e _ [a] ⟨a, by simp, by
      rw [hre]; simp only [e, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_le 10 (3 / 2) (fairRadius 2) f _ [a] ⟨a, by simp, by
      rw [hrf]; simp only [f, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_le 10 (3 / 2) (fairRadius 2) b _ [a] ⟨a, by simp, by
      rw [hrb]; simp only [b, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_gt 10 (3 / 2) (fairRadius 2) c _ [a] (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      rw [hrc]; simp only [c, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num)]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_cons_of_gt 10 (3 / 2) (fairRadius 2) d _ [a, c] (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
        (rw [hrd]; simp only [d, a, c, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num))]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_nil]
  refine ⟨↥nonMonoSet, inferInstance, inferInstance, this, ord, 1, 3 / 2,
    by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟨x, y⟩, hxy⟩
    simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ <;> simp [ord, a, e, f, b, c, d]
  · simp only [ord, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq, hra, hre, hrf, hrb, hrc, hrd]
    norm_num
  · refine ⟨{a, b}, isFeasible_iff.2 ⟨(card_pair_ne hab).le, isIndividuallyFair_iff.2 fun p => ?_⟩⟩
    rcases p with ⟨⟨x, y⟩, hxy⟩
    simp only [nonMonoSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · refine (Finset.inf_le (f := fun q : ↥nonMonoSet => (dist a q : WithTop ℝ))
        (Finset.mem_insert_self a {b})).trans (WithTop.coe_le_coe.2 ?_)
      rw [hra, dist_self]; norm_num
    · refine (Finset.inf_le (f := fun q : ↥nonMonoSet => (dist e q : WithTop ℝ))
        (Finset.mem_insert_self a {b})).trans (WithTop.coe_le_coe.2 ?_)
      rw [hre]; simp only [e, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num
    · refine (Finset.inf_le (f := fun q : ↥nonMonoSet => (dist f q : WithTop ℝ))
        (Finset.mem_insert_self a {b})).trans (WithTop.coe_le_coe.2 ?_)
      rw [hrf]; simp only [f, a, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num
    · refine (Finset.inf_le (f := fun q : ↥nonMonoSet => (dist b q : WithTop ℝ))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).trans (WithTop.coe_le_coe.2 ?_)
      rw [hrb, dist_self]; norm_num
    · refine (Finset.inf_le (f := fun q : ↥nonMonoSet => (dist c q : WithTop ℝ))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).trans (WithTop.coe_le_coe.2 ?_)
      rw [hrc]; simp only [c, b, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num
    · refine (Finset.inf_le (f := fun q : ↥nonMonoSet => (dist d q : WithTop ℝ))
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))).trans (WithTop.coe_le_coe.2 ?_)
      rw [hrd]; simp only [d, b, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]; norm_num
  · rw [fairCenter_eq_toFinset, hfc1, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil]
    exact card_pair_ne hab
  · rw [fairCenter_eq_toFinset, hfc2, List.toFinset_cons, List.toFinset_cons, List.toFinset_cons,
      List.toFinset_nil]
    exact card_triple_ne hac had hcd

end NonMonotonicityCounterexample

/-! ### Counterexamples 2 & 3: Reversed Tuple Order and Algorithm 6 Line 554 (`r_k` vs `rtilde`) -/

section SubquadraticCounterexamples

private noncomputable def sixIntSet : Finset ℝ := {0, 1, 9, 10, 100, 120}

private noncomputable abbrev si0 : ↥sixIntSet := ⟨0, by simp [sixIntSet]⟩
private noncomputable abbrev si1 : ↥sixIntSet := ⟨1, by simp [sixIntSet]⟩
private noncomputable abbrev si9 : ↥sixIntSet := ⟨9, by simp [sixIntSet]⟩
private noncomputable abbrev si10 : ↥sixIntSet := ⟨10, by simp [sixIntSet]⟩
private noncomputable abbrev si100 : ↥sixIntSet := ⟨100, by simp [sixIntSet]⟩
private noncomputable abbrev si120 : ↥sixIntSet := ⟨120, by simp [sixIntSet]⟩

private noncomputable abbrev sixIntOrd : List ↥sixIntSet := [si0, si1, si9, si10, si100, si120]

private theorem card_sixIntSet : sixIntSet.card = 6 := by
  classical
  refine card_six_ne ?_ ?_ ?_ ?_ (by norm_num) <;>
    simp only [Finset.mem_insert, Finset.mem_singleton] <;> norm_num

private theorem fairRank_six_three : fairRank 6 3 = 2 := by
  classical
  have h01 : si0 ≠ si1 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have hcard : Fintype.card ↥sixIntSet = 6 := by rw [Fintype.card_coe]; exact card_sixIntSet
  have hball : closedBallFinset si0 1 = {si0, si1} := by
    ext ⟨x, hx⟩
    simp only [mem_closedBallFinset, Subtype.dist_eq, Real.dist_eq, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hball_card : (closedBallFinset si0 1).card = 2 := by
    rw [hball]
    exact card_pair_ne h01
  have hle : fairRank 6 3 ≤ 2 := by
    have h := (card_closedBallFinset_ge_div_iff (P := ↥sixIntSet) 3 si0 1).1
    rw [hcard, hball_card] at h
    exact h (by norm_num)
  have hge : 2 ≤ fairRank 6 3 := by
    by_contra hlt
    have hball0 : closedBallFinset si0 0 = {si0} := by
      ext ⟨x, hx⟩
      simp only [mem_closedBallFinset, Subtype.dist_eq, Real.dist_eq, Finset.mem_singleton,
        Subtype.ext_iff]
      simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hdiv := (card_closedBallFinset_ge_div_iff (P := ↥sixIntSet) 3 si0 0).2
      (by rw [hcard, hball0]; simp; omega)
    rw [hcard, hball0] at hdiv
    norm_num at hdiv
  omega

private theorem fairRadius_sixIntSet_values :
    fairRadius 3 si0 = 1 ∧ fairRadius 3 si1 = 1 ∧ fairRadius 3 si9 = 1 ∧
    fairRadius 3 si10 = 1 ∧ fairRadius 3 si100 = 20 ∧ fairRadius 3 si120 = 20 := by
  classical
  have : Nonempty ↥sixIntSet := ⟨si0⟩
  have h01 : si0 ≠ si1 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h910 : si9 ≠ si10 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h100120 : si100 ≠ si120 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have hcard : Fintype.card ↥sixIntSet = 6 := by rw [Fintype.card_coe]; exact card_sixIntSet
  have hrank : fairRank (Fintype.card ↥sixIntSet) 3 = 2 := by
    rw [hcard]; exact fairRank_six_three
  have hball_eq : ∀ p q : ↥sixIntSet, ∀ r : ℝ,
      (∀ x ∈ sixIntSet, |p.1 - x| ≤ r ↔ x = p.1 ∨ x = q.1) →
      closedBallFinset p r = {p, q} := by
    intro p q r hiff
    ext ⟨x, hx⟩
    simp only [mem_closedBallFinset, Subtype.dist_eq, Real.dist_eq, Finset.mem_insert,
      Finset.mem_singleton, Subtype.ext_iff]
    exact hiff x hx
  have hlt_eq : ∀ p : ↥sixIntSet, ∀ r : ℝ,
      (∀ x ∈ sixIntSet, |p.1 - x| < r ↔ x = p.1) →
      (Finset.univ.filter fun q : ↥sixIntSet => dist p q < r) = {p} := by
    intro p r hiff
    ext ⟨x, hx⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Subtype.dist_eq, Real.dist_eq,
      Finset.mem_singleton, Subtype.ext_iff]
    exact hiff x hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine fairRadius_eq_of_card_bounds (by omega) si0 1 ?_ ?_
    · rw [hrank, hball_eq si0 si1 1 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num), card_pair_ne h01]
    · rw [hrank, hlt_eq si0 1 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]; simp
  · refine fairRadius_eq_of_card_bounds (by omega) si1 1 ?_ ?_
    · rw [hrank, hball_eq si1 si0 1 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num), card_pair_ne h01.symm]
    · rw [hrank, hlt_eq si1 1 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]; simp
  · refine fairRadius_eq_of_card_bounds (by omega) si9 1 ?_ ?_
    · rw [hrank, hball_eq si9 si10 1 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num), card_pair_ne h910]
    · rw [hrank, hlt_eq si9 1 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]; simp
  · refine fairRadius_eq_of_card_bounds (by omega) si10 1 ?_ ?_
    · rw [hrank, hball_eq si10 si9 1 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num), card_pair_ne h910.symm]
    · rw [hrank, hlt_eq si10 1 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]; simp
  · refine fairRadius_eq_of_card_bounds (by omega) si100 20 ?_ ?_
    · rw [hrank, hball_eq si100 si120 20 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num), card_pair_ne h100120]
    · rw [hrank, hlt_eq si100 20 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]; simp
  · refine fairRadius_eq_of_card_bounds (by omega) si120 20 ?_ ?_
    · rw [hrank, hball_eq si120 si100 20 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num), card_pair_ne h100120.symm]
    · rw [hrank, hlt_eq si120 20 (fun x hx => by
        simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)]; simp

private theorem mem_sixIntOrd (p : ↥sixIntSet) : p ∈ sixIntOrd := by
  rcases p with ⟨x, hx⟩
  simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem pairwise_sixIntOrd_exact :
    sixIntOrd.Pairwise fun p q => fairRadius 3 p ≤ fairRadius 3 q := by
  obtain ⟨hr0, hr1, hr9, hr10, hr100, hr120⟩ := fairRadius_sixIntSet_values
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq, hr0, hr1, hr9, hr10, hr100, hr120]
  norm_num

private theorem pairwise_sixIntOrd_five :
    sixIntOrd.Pairwise fun p q => 5 * fairRadius 3 p ≤ 5 * fairRadius 3 q :=
  pairwise_sixIntOrd_exact.imp fun h => by linarith

/-- **Counterexample 2 (`## Formalization Notes`, reversed `(β, γ)` tuple order)**: on
`{0, 1, 9, 10, 100, 120} ⊂ ℝ` with `k = 3`, `α = 1`, `ε = 1 / 2`, `Δ = 20 = Δ*`, and
`5`-approximate radii `rtilde = 5 r_3`, `C = FairCenter(3, 1, 20, rtilde) = {0, 100}` satisfies
`IsBicriteriaApprox 3 1 (2 + 1 / 2) 10 C` (cost factor `2 + ε`, fairness factor `10`, as proved at
`main.tex:576-578`) while VIOLATING the swapped literal Definition at `main.tex:168-176`
(`IsBicriteriaApprox 3 1 10 (2 + 1 / 2) C`). -/
theorem swapped_bicriteria_tuple_counterexample :
    ∃ (P : Type) (_ : MetricSpace P) (_ : Fintype P) (_ : Nonempty P)
      (rtilde : P → ℝ) (order : List P) (Δ : ℝ),
      (∀ p : P, p ∈ order) ∧
      (order.Pairwise fun p q => rtilde p ≤ rtilde q) ∧
      (∀ p : P, fairRadius 3 p ≤ rtilde p ∧ rtilde p ≤ 5 * fairRadius 3 p) ∧
      fairOptCost P 3 1 = (Δ : WithTop ℝ) ∧
      IsBicriteriaApprox 3 1 (2 + 1 / 2) 10 (fairCenter 1 Δ rtilde order) ∧
      ¬ IsBicriteriaApprox 3 1 10 (2 + 1 / 2) (fairCenter 1 Δ rtilde order) := by
  classical
  have : Nonempty ↥sixIntSet := ⟨si0⟩
  obtain ⟨hr0, hr1, hr9, hr10, hr100, hr120⟩ := fairRadius_sixIntSet_values
  have h09 : si0 ≠ si9 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h0100 : si0 ≠ si100 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h9100 : si9 ≠ si100 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  let rtilde : ↥sixIntSet → ℝ := fun p => 5 * fairRadius 3 p
  -- Optimal cost is `20`, attained by `{si0, si9, si100}`
  have hfeas_star : IsFeasible 3 1 ({si0, si9, si100} : Finset ↥sixIntSet) := by
    rw [isFeasible_iff]
    refine ⟨(card_triple_ne h09 h0100 h9100).le, isIndividuallyFair_iff.2 fun p => ?_⟩
    rcases p with ⟨x, hx⟩
    simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si0 q : WithTop ℝ)) (b := si0)
        (by simp)).trans (WithTop.coe_le_coe.2 (by rw [hr0, dist_self]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si1 q : WithTop ℝ)) (b := si0)
        (by simp)).trans (WithTop.coe_le_coe.2 (by
          rw [hr1]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si9 q : WithTop ℝ)) (b := si9)
        (by simp)).trans (WithTop.coe_le_coe.2 (by rw [hr9, dist_self]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si10 q : WithTop ℝ)) (b := si9)
        (by simp)).trans (WithTop.coe_le_coe.2 (by
          rw [hr10]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si100 q : WithTop ℝ)) (b := si100)
        (by simp)).trans (WithTop.coe_le_coe.2 (by rw [hr100, dist_self]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si120 q : WithTop ℝ)) (b := si100)
        (by simp)).trans (WithTop.coe_le_coe.2 (by
          rw [hr120]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))
  have hcost_star :
      clusteringCost ({si0, si9, si100} : Finset ↥sixIntSet) ≤ ((20 : ℝ) : WithTop ℝ) := by
    rw [Cslib.Algorithms.Lean.KCenter.radius_le_iff]
    rintro ⟨x, hx⟩
    simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si0 q : WithTop ℝ)) (b := si0)
        (by simp)).trans (WithTop.coe_le_coe.2 (by rw [dist_self]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si1 q : WithTop ℝ)) (b := si0)
        (by simp)).trans (WithTop.coe_le_coe.2 (by
          simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si9 q : WithTop ℝ)) (b := si9)
        (by simp)).trans (WithTop.coe_le_coe.2 (by rw [dist_self]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si10 q : WithTop ℝ)) (b := si9)
        (by simp)).trans (WithTop.coe_le_coe.2 (by
          simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si100 q : WithTop ℝ)) (b := si100)
        (by simp)).trans (WithTop.coe_le_coe.2 (by rw [dist_self]; norm_num))
    · exact (Finset.inf_le (f := fun q : ↥sixIntSet => (dist si120 q : WithTop ℝ)) (b := si100)
        (by simp)).trans (WithTop.coe_le_coe.2 (by
          simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))
  have hopt_eq : fairOptCost ↥sixIntSet 3 1 = ((20 : ℝ) : WithTop ℝ) := by
    refine le_antisymm ((fairOptCost_le_clusteringCost hfeas_star).trans hcost_star) ?_
    obtain ⟨C, hC_feas, hC_eq⟩ := exists_feasible_eq_fairOptCost ⟨{si0, si9, si100}, hfeas_star⟩
    rw [← hC_eq]
    have hC_card_le : C.card ≤ 3 := (isFeasible_iff.1 hC_feas).1
    have hhit : ∀ q : ↥sixIntSet, ∃ c ∈ C, dist q c ≤ fairRadius 3 q := by
      intro q
      obtain ⟨c, hc, hcd⟩ := Finset.exists_mem_eq_inf' hC_feas.nonempty
        (fun c : ↥sixIntSet => (dist q c : WithTop ℝ))
      have hfair := isIndividuallyFair_iff.1 (isFeasible_iff.1 hC_feas).2 q
      rw [centerDist_eq_inf, ← Finset.inf'_eq_inf hC_feas.nonempty, hcd] at hfair
      exact ⟨c, hc, by simpa using WithTop.coe_le_coe.1 hfair⟩
    obtain ⟨c1, hc1, hd1⟩ := hhit si0
    obtain ⟨c2, hc2, hd2⟩ := hhit si9
    obtain ⟨c3, hc3, hd3⟩ := hhit si100
    have hc1_mem : c1 = si0 ∨ c1 = si1 := by
      rw [hr0] at hd1
      rcases c1 with ⟨x, hx⟩
      simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Subtype.dist_eq, Real.dist_eq] at hd1
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num at hd1
      · norm_num at hd1
      · norm_num at hd1
      · norm_num at hd1
    have hc2_mem : c2 = si9 ∨ c2 = si10 := by
      rw [hr9] at hd2
      rcases c2 with ⟨x, hx⟩
      simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Subtype.dist_eq, Real.dist_eq] at hd2
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num at hd2
      · norm_num at hd2
      · exact Or.inl rfl
      · exact Or.inr rfl
      · norm_num at hd2
      · norm_num at hd2
    have hc3_mem : c3 = si100 ∨ c3 = si120 := by
      rw [hr100] at hd3
      rcases c3 with ⟨x, hx⟩
      simp only [sixIntSet, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Subtype.dist_eq, Real.dist_eq] at hd3
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      · norm_num at hd3
      · norm_num at hd3
      · norm_num at hd3
      · norm_num at hd3
      · exact Or.inl rfl
      · exact Or.inr rfl
    have h12 : c1 ≠ c2 := by
      rcases hc1_mem with rfl | rfl <;> rcases hc2_mem with rfl | rfl <;>
        (intro h; simp only [Subtype.ext_iff] at h; norm_num at h)
    have h13 : c1 ≠ c3 := by
      rcases hc1_mem with rfl | rfl <;> rcases hc3_mem with rfl | rfl <;>
        (intro h; simp only [Subtype.ext_iff] at h; norm_num at h)
    have h23 : c2 ≠ c3 := by
      rcases hc2_mem with rfl | rfl <;> rcases hc3_mem with rfl | rfl <;>
        (intro h; simp only [Subtype.ext_iff] at h; norm_num at h)
    have hC_eq_triple : C = {c1, c2, c3} := by
      have hsub : ({c1, c2, c3} : Finset ↥sixIntSet) ⊆ C := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hcard3 : ({c1, c2, c3} : Finset ↥sixIntSet).card = 3 := card_triple_ne h12 h13 h23
      exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    rcases hc3_mem with rfl | rfl
    · have hle : ((20 : ℝ) : WithTop ℝ) ≤ centerDist C si120 := by
        rw [hC_eq_triple, le_centerDist_iff]
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rcases hc1_mem with rfl | rfl <;>
            (apply WithTop.coe_le_coe.2; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num)
        · rcases hc2_mem with rfl | rfl <;>
            (apply WithTop.coe_le_coe.2; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num)
        · apply WithTop.coe_le_coe.2
          simp only [Subtype.dist_eq, Real.dist_eq]; norm_num
      exact hle.trans (Finset.le_sup' (centerDist C) (Finset.mem_univ si120))
    · have hle : ((20 : ℝ) : WithTop ℝ) ≤ centerDist C si100 := by
        rw [hC_eq_triple, le_centerDist_iff]
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · rcases hc1_mem with rfl | rfl <;>
            (apply WithTop.coe_le_coe.2; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num)
        · rcases hc2_mem with rfl | rfl <;>
            (apply WithTop.coe_le_coe.2; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num)
        · apply WithTop.coe_le_coe.2
          simp only [Subtype.dist_eq, Real.dist_eq]; norm_num
      exact hle.trans (Finset.le_sup' (centerDist C) (Finset.mem_univ si100))
  -- Trace `fairCenterList 1 20 rtilde sixIntOrd = [si0, si100]`
  have hfc : fairCenterList 1 20 rtilde sixIntOrd = [si0, si100] := by
    rw [fairCenterList_eq_aux]
    rw [fairCenterAux_cons_of_gt 1 20 rtilde si0 _ [] (by simp)]
    simp only [List.nil_append]
    rw [fairCenterAux_cons_of_le 1 20 rtilde si1 _ [si0] ⟨si0, by simp, by
      dsimp only [rtilde]; rw [hr1]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_le 1 20 rtilde si9 _ [si0] ⟨si0, by simp, by
      dsimp only [rtilde]; rw [hr9]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_le 1 20 rtilde si10 _ [si0] ⟨si0, by simp, by
      dsimp only [rtilde]; rw [hr10]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_gt 1 20 rtilde si100 _ [si0] (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      dsimp only [rtilde]; rw [hr100]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num)]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_cons_of_le 1 20 rtilde si120 _ [si0, si100] ⟨si100, by simp, by
      dsimp only [rtilde]; rw [hr120]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_nil]
  have happrox := fairCenter_approx_of_radius_bounds (k := 3) (α := 1) (Δ := 20) (c := 5)
    (r := rtilde) (order := sixIntOrd) (by norm_num) (by norm_num) mem_sixIntOrd
    pairwise_sixIntOrd_five
    (fun p => by dsimp only [rtilde]; linarith [fairRadius_nonneg 3 p])
    (fun _ => le_rfl) ⟨{si0, si9, si100}, hfeas_star, hcost_star⟩
  refine ⟨↥sixIntSet, inferInstance, inferInstance, this, rtilde, sixIntOrd, 20, mem_sixIntOrd,
    pairwise_sixIntOrd_five,
    fun p => ⟨by dsimp only [rtilde]; linarith [fairRadius_nonneg 3 p], le_rfl⟩, hopt_eq, ?_, ?_⟩
  · rw [isBicriteriaApprox_iff]
    refine ⟨happrox.1, fun Δ' hΔ' => ?_, ?_⟩
    · rw [hopt_eq, WithTop.coe_le_coe] at hΔ'
      exact happrox.2.1.trans (WithTop.coe_le_coe.2 (by linarith))
    · simpa [show (2 : ℝ) * 5 * 1 = 10 * 1 by norm_num] using happrox.2.2
  · intro hswap
    have hfair9 := isIndividuallyFair_iff.1 (isBicriteriaApprox_iff.1 hswap).2.2 si9
    rw [fairCenter_eq_toFinset, hfc, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil]
      at hfair9
    have h9_ge : (9 : WithTop ℝ) ≤ centerDist ({si0, si100} : Finset ↥sixIntSet) si9 := by
      rw [le_centerDist_iff]
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;>
        (apply WithTop.coe_le_coe.2; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num)
    have hlt := WithTop.coe_le_coe.1 (h9_ge.trans hfair9)
    rw [hr9] at hlt
    norm_num at hlt

/-- **Counterexample 3 (`## Formalization Notes`, Algorithm 6 Line 554 typo `r_k` vs `\tilde{r}`)**:
on `{0, 1, 9, 10, 100, 120} ⊂ ℝ` with `k = 3`, `α = 1`, `Δ = 5`, and `rtilde = 5 r_3`, the binary
search condition `|FairCenter(3, 1, 5, rtilde)| ≤ 3` succeeds (cardinality `3`), whereas calling
`FairCenter(3, 1, 5, r_3)` with the exact fairness radii `r_3` returns `4 > 3` centers. -/
theorem fairCenter_exact_radii_exceeds_k_counterexample :
    ∃ (P : Type) (_ : MetricSpace P) (_ : Fintype P) (_ : Nonempty P)
      (rtilde : P → ℝ) (order : List P) (Δ : ℝ),
      0 ≤ Δ ∧
      (∀ p : P, p ∈ order) ∧
      (order.Pairwise fun p q => fairRadius 3 p ≤ fairRadius 3 q) ∧
      (order.Pairwise fun p q => rtilde p ≤ rtilde q) ∧
      (∀ p : P, fairRadius 3 p ≤ rtilde p ∧ rtilde p ≤ 5 * fairRadius 3 p) ∧
      (fairCenter 1 Δ rtilde order).card = 3 ∧
      (fairCenter 1 Δ (fairRadius 3) order).card = 4 := by
  classical
  have : Nonempty ↥sixIntSet := ⟨si0⟩
  obtain ⟨_, hr1, hr9, hr10, hr100, hr120⟩ := fairRadius_sixIntSet_values
  have h09 : si0 ≠ si9 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h0100 : si0 ≠ si100 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h0120 : si0 ≠ si120 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h9100 : si9 ≠ si100 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h9120 : si9 ≠ si120 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  have h100120 : si100 ≠ si120 := by intro h; simp only [Subtype.ext_iff] at h; norm_num at h
  let rtilde : ↥sixIntSet → ℝ := fun p => 5 * fairRadius 3 p
  have hfc_approx : fairCenterList 1 5 rtilde sixIntOrd = [si0, si100, si120] := by
    rw [fairCenterList_eq_aux]
    rw [fairCenterAux_cons_of_gt 1 5 rtilde si0 _ [] (by simp)]
    simp only [List.nil_append]
    rw [fairCenterAux_cons_of_le 1 5 rtilde si1 _ [si0] ⟨si0, by simp, by
      dsimp only [rtilde]; rw [hr1]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_le 1 5 rtilde si9 _ [si0] ⟨si0, by simp, by
      dsimp only [rtilde]; rw [hr9]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_le 1 5 rtilde si10 _ [si0] ⟨si0, by simp, by
      dsimp only [rtilde]; rw [hr10]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_gt 1 5 rtilde si100 _ [si0] (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      dsimp only [rtilde]; rw [hr100]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num)]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_cons_of_gt 1 5 rtilde si120 _ [si0, si100] (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
        (dsimp only [rtilde]; rw [hr120]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_nil]
  have hfc_exact : fairCenterList 1 5 (fairRadius 3) sixIntOrd = [si0, si9, si100, si120] := by
    rw [fairCenterList_eq_aux]
    rw [fairCenterAux_cons_of_gt 1 5 (fairRadius 3) si0 _ [] (by simp)]
    simp only [List.nil_append]
    rw [fairCenterAux_cons_of_le 1 5 (fairRadius 3) si1 _ [si0] ⟨si0, by simp, by
      rw [hr1]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_gt 1 5 (fairRadius 3) si9 _ [si0] (by
      intro x hx; simp only [List.mem_singleton] at hx; subst hx
      rw [hr9]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num)]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_cons_of_le 1 5 (fairRadius 3) si10 _ [si0, si9] ⟨si9, by simp, by
      rw [hr10]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num⟩]
    rw [fairCenterAux_cons_of_gt 1 5 (fairRadius 3) si100 _ [si0, si9] (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;>
        (rw [hr100]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_cons_of_gt 1 5 (fairRadius 3) si120 _ [si0, si9, si100] (by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;>
        (rw [hr120]; simp only [Subtype.dist_eq, Real.dist_eq]; norm_num))]
    simp only [List.cons_append, List.nil_append]
    rw [fairCenterAux_nil]
  refine ⟨↥sixIntSet, inferInstance, inferInstance, this, rtilde, sixIntOrd, 5, by norm_num,
    mem_sixIntOrd, pairwise_sixIntOrd_exact, pairwise_sixIntOrd_five,
    fun p => ⟨by dsimp only [rtilde]; linarith [fairRadius_nonneg 3 p], le_rfl⟩, ?_, ?_⟩
  · rw [fairCenter_eq_toFinset, hfc_approx, List.toFinset_cons, List.toFinset_cons,
      List.toFinset_cons, List.toFinset_nil]
    exact card_triple_ne h0100 h0120 h100120
  · rw [fairCenter_eq_toFinset, hfc_exact, List.toFinset_cons, List.toFinset_cons,
      List.toFinset_cons, List.toFinset_cons, List.toFinset_nil]
    exact card_quad_ne h09 h0100 h0120 h9100 h9120 h100120

end SubquadraticCounterexamples

end Papers.arxiv_2412_04943
