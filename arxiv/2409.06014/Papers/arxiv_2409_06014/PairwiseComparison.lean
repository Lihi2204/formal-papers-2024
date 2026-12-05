module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Zhiyi Huang, "Robust Max
   Selection", arXiv:2409.06014, https://arxiv.org/abs/2409.06014. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06014.Defs
public import Papers.arxiv_2409_06014.Stage2Sampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Product
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Max Selection: Repaired Pairwise Comparison and Rank-Sampling Substage

This module proves the repaired Hoeffding separation bound (**Lemma 13**,
`lem:pairwise-comparison-high-prob`, `main.tex:449-463`) using `CslibFrontier`'s
`Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add`, and builds the reusable rank-sampling
substage `rankSubstageAlg`.

## Main definitions

* `topMinScoreFinset`, `rankSubstageDetTree`, `rankSubstageAlg`: decision-tree rank-sampling
  substage using at most `|X| * q` queries.

## Main results

* `pairwiseComparison_high_prob_general`: `Pr[w_i ≤ w_j] ≤ exp (-q * ((r_i - r_j)/(|X| - 1))^2)`.
* `pairwiseComparison_high_prob_repaired_samples`: direct `q ≥ 3 k^{4c} log k` repair.
* `pairwiseComparison_coarse`, `pairwiseComparison_fine`: coarse (`|X| ≤ k^{1+c}`, gap `k`) and
  fine (`|X| ≤ 4k`, gap `k^{1-c}`) separation bounds.
* `rankSubstageAlg_mem_max`: union-bound retention guarantee for `rankSubstageAlg`.
-/

public section

namespace Papers.arxiv_2409_06014

open Cslib Cslib.Probability

/-! ### Repaired Lemma 13 (`lem:pairwise-comparison-high-prob`) via `CslibFrontier` Hoeffding -/

private def PairCoord {n : ℕ} (X : Finset (Fin n)) (x_i x_j : Fin n) {q : ℕ} :
    Fin q ⊕ Fin q → Type
  | Sum.inl _ => {y : Fin n // y ∈ X.erase x_i}
  | Sum.inr _ => {y : Fin n // y ∈ X.erase x_j}

private instance instFintypePairCoord {n : ℕ} (X : Finset (Fin n)) (x_i x_j : Fin n) {q : ℕ}
    (s : Fin q ⊕ Fin q) : Fintype (PairCoord X x_i x_j (q := q) s) := by
  cases s <;> unfold PairCoord <;> infer_instance

/-- **Repaired Lemma 13 (General Hoeffding Separation Bound)** (`lem:pairwise-comparison-high-prob`,
`main.tex:449-463`): proved via `Cslib.Probability.HasBoundedDifferences.pi_ge_mean_add` on the
`2 * q` independent Bernoulli draws `(A_i, A_j)`. For any `X` (`|X| ≥ 2`), `q ≥ 1`, and distinct
`x_i, x_j ∈ X` with `r_i > r_j`,
`Pr[w_i ≤ w_j] ≤ exp (-q * ((r_i - r_j) / (|X| - 1))^2)`. -/
theorem pairwiseComparison_high_prob_general {n : ℕ} (G : CompGraph n) (X : Finset (Fin n))
    (hX : 2 ≤ X.card) {x_i x_j : Fin n} (hi : x_i ∈ X) (hj : x_j ∈ X) (hij : x_i ≠ x_j)
    {q : ℕ} (hq : 1 ≤ q) (hgap : G.inDeg X x_j < G.inDeg X x_i) :
    ((stage2SampleDist X hX q).toOuterMeasure
      {ω : Stage2Sample X q |
        sampleRank G X x_i (ω ⟨x_i, hi⟩) ≤ sampleRank G X x_j (ω ⟨x_j, hj⟩)}).toReal ≤
      Real.exp (-(q : ℝ) * (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) /
        ((X.card - 1 : ℕ) : ℝ)) ^ 2) := by
  classical
  have : Nonempty {y : Fin n // y ∈ X.erase x_i} := nonempty_erase_of_two_le_card hX x_i
  have : Nonempty {y : Fin n // y ∈ X.erase x_j} := nonempty_erase_of_two_le_card hX x_j
  have : ∀ u : {v : Fin n // v ∈ X}, Nonempty {y : Fin n // y ∈ X.erase u.1} :=
    fun u ↦ nonempty_erase_of_two_le_card hX u.1
  -- Product space α : Fin q ⊕ Fin q → Type, with uniform marginal PMFs.
  let α : Fin q ⊕ Fin q → Type := PairCoord X x_i x_j (q := q)
  have : ∀ s : Fin q ⊕ Fin q, Nonempty (α s) := fun s ↦ by
    cases s <;> dsimp [α, PairCoord] <;> infer_instance
  let p : ∀ s : Fin q ⊕ Fin q, PMF (α s) := fun s ↦
    match s with
    | Sum.inl _ => PMF.uniformOfFintype _
    | Sum.inr _ => PMF.uniformOfFintype _
  let score : ∀ s : Fin q ⊕ Fin q, α s → ℝ := fun s ↦
    match s with
    | Sum.inl _ => fun y ↦ if G.gt y.1 x_i then (-1 : ℝ) else 0
    | Sum.inr _ => fun y ↦ if G.gt y.1 x_j then (1 : ℝ) else 0
  let f : (∀ s : Fin q ⊕ Fin q, α s) → ℝ := fun z ↦ ∑ s, score s (z s)
  have hbd : Cslib.Probability.HasBoundedDifferences f (fun _ ↦ (1 : ℝ)) := by
    refine Cslib.Probability.hasBoundedDifferences_sum fun s a b ↦ ?_
    cases s with
    | inl _ => dsimp [score]; split_ifs <;> norm_num
    | inr _ => dsimp [score]; split_ifs <;> norm_num
  -- Compute expectation ∑ y, (pi p y).toReal * f y = q * (r_j - r_i) / (|X| - 1).
  set d : ℝ := ((X.card - 1 : ℕ) : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  have hcard_i : Fintype.card {y : Fin n // y ∈ X.erase x_i} = X.card - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hi]
  have hcard_j : Fintype.card {y : Fin n // y ∈ X.erase x_j} = X.card - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hj]
  have hp_apply : ∀ (s : Fin q ⊕ Fin q) (y : α s),
      p s y = (Fintype.card (α s) : ENNReal)⁻¹ := by
    intro s y
    cases s with
    | inl _ => exact PMF.uniformOfFintype_apply y
    | inr _ => exact PMF.uniformOfFintype_apply y
  have hpi_unif : Cslib.Probability.PMF.pi p = PMF.uniformOfFintype (∀ s : Fin q ⊕ Fin q, α s) := by
    ext z
    rw [Cslib.Probability.PMF.pi_apply, PMF.uniformOfFintype_apply, Fintype.card_pi]
    simp only [hp_apply]
    rw [← ENNReal.prod_inv_distrib, Nat.cast_prod]
    intro _ _ _ _ _
    exact Or.inr (ENNReal.natCast_ne_top _)
  have hexp_s : ∀ s : Fin q ⊕ Fin q,
      ∑ y : α s, (p s y).toReal * score s y =
      match s with
      | Sum.inl _ => -(G.inDeg X x_i : ℝ) / d
      | Sum.inr _ => (G.inDeg X x_j : ℝ) / d := by
    intro s
    cases s with
    | inl l =>
      have hcard_al : Fintype.card (α (Sum.inl l)) = X.card - 1 :=
        (Fintype.card_congr (Equiv.refl _ : α (Sum.inl l) ≃ {y : Fin n // y ∈ X.erase x_i})).trans
          hcard_i
      have hcard_filt : (Finset.univ.filter fun y : α (Sum.inl l) ↦
          G.gt y.1 x_i).card = G.inDeg X x_i := by
        rw [← G.inDeg_erase_self X x_i, CompGraph.inDeg_eq_card_filter]
        refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro y hy
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
          exact ⟨⟨y, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
      simp only [hp_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        score, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_filt, hcard_al]
      dsimp [d]; ring
    | inr l =>
      have hcard_al : Fintype.card (α (Sum.inr l)) = X.card - 1 :=
        (Fintype.card_congr (Equiv.refl _ : α (Sum.inr l) ≃ {y : Fin n // y ∈ X.erase x_j})).trans
          hcard_j
      have hcard_filt : (Finset.univ.filter fun y : α (Sum.inr l) ↦
          G.gt y.1 x_j).card = G.inDeg X x_j := by
        rw [← G.inDeg_erase_self X x_j, CompGraph.inDeg_eq_card_filter]
        refine Finset.card_bij (fun y _ ↦ y.1) ?_ ?_ ?_
        · intro y hy; exact Finset.mem_filter.mpr ⟨y.2, (Finset.mem_filter.mp hy).2⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro y hy
          obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hy
          exact ⟨⟨y, h1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩
      simp only [hp_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        score, mul_ite, mul_one, mul_zero, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [hcard_filt, hcard_al]
      dsimp [d]; ring
  have hmean : ∑ z : ∀ s : Fin q ⊕ Fin q, α s,
      (Cslib.Probability.PMF.pi p z).toReal * f z =
      (q : ℝ) * (((G.inDeg X x_j : ℝ) - (G.inDeg X x_i : ℝ)) / d) := by
    -- Linearity of expectation over coordinates of the product PMF.
    have hlin : ∑ z : ∀ s : Fin q ⊕ Fin q, α s,
        (Cslib.Probability.PMF.pi p z).toReal * f z =
        ∑ s : Fin q ⊕ Fin q, ∑ y : α s, (p s y).toReal * score s y := by
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hmarg := Cslib.Probability.PMF.sum_map_mul (Cslib.Probability.PMF.pi p)
        (fun z : ∀ t, α t ↦ z s) (score s)
      rw [Cslib.Probability.PMF.pi_map_eval] at hmarg
      exact hmarg.symm
    rw [hlin, Fintype.sum_sum_type]
    simp only [hexp_s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  -- Apply CslibFrontier's McDiarmid/Hoeffding inequality!
  set ε : ℝ := (q : ℝ) * (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / d)
  have hε_nn : 0 ≤ ε := by
    have hdiff : (0 : ℝ) < (G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ) := by
      have : (G.inDeg X x_j : ℝ) < (G.inDeg X x_i : ℝ) := by exact_mod_cast hgap
      linarith
    positivity
  have hhoeff := hbd.pi_ge_mean_add p hε_nn
  have hmean_add : (∑ z, (Cslib.Probability.PMF.pi p z).toReal * f z) + ε = 0 := by
    rw [hmean]; dsimp [ε]; ring
  rw [hmean_add] at hhoeff
  have hsum_c : ∑ _s : Fin q ⊕ Fin q, (1 : ℝ) ^ 2 = 2 * (q : ℝ) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    ring
  rw [hsum_c] at hhoeff
  have hexp_eq : -2 * ε ^ 2 / (2 * (q : ℝ)) =
      -(q : ℝ) * (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / d) ^ 2 := by
    dsimp [ε]
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  rw [hexp_eq] at hhoeff
  -- Connect the event {w_i ≤ w_j} under stage2SampleDist to {0 ≤ f z} under pi p.
  have hprob_eq :
      ((stage2SampleDist X hX q).toOuterMeasure
        {ω : Stage2Sample X q |
          sampleRank G X x_i (ω ⟨x_i, hi⟩) ≤ sampleRank G X x_j (ω ⟨x_j, hj⟩)}).toReal =
      ((Cslib.Probability.PMF.pi p).toOuterMeasure {z | 0 ≤ f z}).toReal := by
    have hne : (⟨x_i, hi⟩ : {u : Fin n // u ∈ X}) ≠ ⟨x_j, hj⟩ :=
      fun h ↦ hij (congrArg Subtype.val h)
    let Rest := (u : {v : {u : Fin n // u ∈ X} // v ≠ ⟨x_i, hi⟩ ∧ v ≠ ⟨x_j, hj⟩}) →
      ElemSample X u.1.1 q
    let e_pair : ElemSample X x_i q × ElemSample X x_j q ≃ (∀ s : Fin q ⊕ Fin q, α s) :=
      { toFun := fun ab s ↦ Sum.casesOn s ab.1 ab.2
        invFun := fun z ↦ (fun l ↦ z (Sum.inl l), fun l ↦ z (Sum.inr l))
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun z ↦ by funext s; cases s <;> rfl }
    let e_all : Stage2Sample X q ≃ (∀ s : Fin q ⊕ Fin q, α s) × Rest :=
      { toFun := fun ω ↦ (e_pair (ω ⟨x_i, hi⟩, ω ⟨x_j, hj⟩), fun u ↦ ω u.1)
        invFun := fun pr u ↦
          if h1 : u = ⟨x_i, hi⟩ then h1 ▸ (e_pair.symm pr.1).1
          else if h2 : u = ⟨x_j, hj⟩ then h2 ▸ (e_pair.symm pr.1).2
          else pr.2 ⟨u, h1, h2⟩
        left_inv := fun ω ↦ by
          funext u
          by_cases h1 : u = ⟨x_i, hi⟩
          · subst h1; simp [e_pair]
          · by_cases h2 : u = ⟨x_j, hj⟩
            · subst h2; simp [h1, e_pair]
            · simp [h1, h2]
        right_inv := fun ⟨z, r⟩ ↦ by
          ext
          · rename_i s
            cases s <;> simp [e_pair, hne.symm]
          · rename_i u l
            simp [u.2.1, u.2.2] }
    have hmap : (stage2SampleDist X hX q).map (fun ω ↦ e_pair (ω ⟨x_i, hi⟩, ω ⟨x_j, hj⟩)) =
        Cslib.Probability.PMF.pi p := by
      have hcomp : (fun ω ↦ e_pair (ω ⟨x_i, hi⟩, ω ⟨x_j, hj⟩)) = Prod.fst ∘ e_all := rfl
      rw [hcomp, ← PMF.map_comp, stage2SampleDist_eq_uniformOfFintype,
        PMF.uniformOfFintype_map_equiv e_all,
        Cslib.Probability.PMF.uniformOfFintype_prod_map_fst, hpi_unif]
    have hpre : {ω : Stage2Sample X q |
        sampleRank G X x_i (ω ⟨x_i, hi⟩) ≤ sampleRank G X x_j (ω ⟨x_j, hj⟩)} =
        (fun ω ↦ e_pair (ω ⟨x_i, hi⟩, ω ⟨x_j, hj⟩)) ⁻¹' {z | 0 ≤ f z} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, f, Fintype.sum_sum_type, e_pair,
        Equiv.coe_fn_mk, score]
      have h1 : (∑ l : Fin q, if G.gt (ω ⟨x_i, hi⟩ l).1 x_i then (-1 : ℝ) else 0) =
          -(sampleRank G X x_i (ω ⟨x_i, hi⟩) : ℝ) := by
        rw [sampleRank_eq_card_filter]
        simp [Finset.sum_ite]
      have h2 : (∑ l : Fin q, if G.gt (ω ⟨x_j, hj⟩ l).1 x_j then (1 : ℝ) else 0) =
          (sampleRank G X x_j (ω ⟨x_j, hj⟩) : ℝ) := by
        rw [sampleRank_eq_card_filter]
        simp
      rw [h1, h2]
      constructor <;> intro h
      · have hcast : (sampleRank G X x_i (ω ⟨x_i, hi⟩) : ℝ) ≤
            (sampleRank G X x_j (ω ⟨x_j, hj⟩) : ℝ) := by exact_mod_cast h
        linarith
      · exact_mod_cast (show (sampleRank G X x_i (ω ⟨x_i, hi⟩) : ℝ) ≤
          (sampleRank G X x_j (ω ⟨x_j, hj⟩) : ℝ) by linarith)
    rw [hpre, ← PMF.toOuterMeasure_map_apply, hmap]
  rw [hprob_eq]
  exact hhoeff

private lemma one_le_of_mul_rpow_log_le {k q : ℕ} {a e : ℝ} (hk : 2 ≤ k) (ha : 2 ≤ a)
    (he : 0 ≤ e) (hq : a * (k : ℝ) ^ e * Real.log k ≤ (q : ℝ)) : 1 ≤ q := by
  have hgt : (1 : ℝ) ≤ (q : ℝ) := by
    have hpow : (1 : ℝ) ≤ (k : ℝ) ^ e :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) he
    have hlog2 := Real.log_two_gt_d9
    have hlogk : Real.log 2 ≤ Real.log k :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have h1 : (2 : ℝ) ≤ a * (k : ℝ) ^ e := by nlinarith
    have h2 : (2 : ℝ) * Real.log 2 ≤ a * (k : ℝ) ^ e * Real.log k := by nlinarith
    nlinarith
  exact_mod_cast hgt

/-- Direct sample-count repair of Lemma 13: with `q ≥ 3 * k^(4*c) * log k` on `|X| ≤ k^(1+c)`,
`r_i - r_j ≥ k^(1-c)` implies `Pr[w_i > w_j] ≥ 1 - 1 / k^(2 + c)`. -/
theorem pairwiseComparison_high_prob_repaired_samples {n k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1) (G : CompGraph n) (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    (hX_ub : (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c))
    {x_i x_j : Fin n} (hi : x_i ∈ X) (hj : x_j ∈ X) (hij : x_i ≠ x_j)
    (hgap : (k : ℝ) ^ (1 - c) ≤ (G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ))
    {q : ℕ} (hq : 3 * (k : ℝ) ^ (4 * c) * Real.log k ≤ (q : ℝ)) :
    1 - 1 / (k : ℝ) ^ (2 + c) ≤
      ((stage2SampleDist X hX q).toOuterMeasure
        {ω : Stage2Sample X q |
          sampleRank G X x_j (ω ⟨x_j, hj⟩) < sampleRank G X x_i (ω ⟨x_i, hi⟩)}).toReal := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlog_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hq_ge1 : 1 ≤ q := one_le_of_mul_rpow_log_le hk (by norm_num) (by linarith) hq
  have hgap_nat : G.inDeg X x_j < G.inDeg X x_i := by
    have hpos : (0 : ℝ) < (G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hk_pos _) hgap
    exact_mod_cast (show (G.inDeg X x_j : ℝ) < (G.inDeg X x_i : ℝ) by linarith)
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl (stage2SampleDist X hX q)
    {ω | sampleRank G X x_j (ω ⟨x_j, hj⟩) < sampleRank G X x_i (ω ⟨x_i, hi⟩)}
  have hfail := pairwiseComparison_high_prob_general G X hX hi hj hij hq_ge1 hgap_nat
  have hden_le : ((X.card - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ (1 + c) := by
    have h1 : ((X.card - 1 : ℕ) : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Nat.sub_le X.card 1
    linarith
  have hratio : (k : ℝ) ^ (-(2 * c)) ≤
      ((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ) := by
    have h1 : (k : ℝ) ^ (-(2 * c)) = (k : ℝ) ^ (1 - c) / (k : ℝ) ^ (1 + c) := by
      rw [← Real.rpow_sub hk_pos]; congr 1; ring
    rw [h1]
    exact div_le_div₀ (le_trans (by positivity) hgap) hgap (Nat.cast_pos.mpr (by omega)) hden_le
  have hsq : (k : ℝ) ^ (-(4 * c)) ≤
      (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 := by
    have hpow2 : (k : ℝ) ^ (-(4 * c)) = ((k : ℝ) ^ (-(2 * c))) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hk_pos)]; congr 1; ring
    rw [hpow2]
    exact pow_le_pow_left₀ (by positivity) hratio 2
  have hexp_le : -(q : ℝ) *
      (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 ≤
      -(3 * Real.log k) := by
    have hprod : 3 * Real.log k ≤ (q : ℝ) * (k : ℝ) ^ (-(4 * c)) := by
      have hmul : (3 * (k : ℝ) ^ (4 * c) * Real.log k) * (k : ℝ) ^ (-(4 * c)) = 3 * Real.log k := by
        rw [mul_assoc, mul_comm (Real.log k), ← mul_assoc, mul_assoc 3,
          ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have := mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(4 * c)))
      linarith
    have hprod2 : (q : ℝ) * (k : ℝ) ^ (-(4 * c)) ≤ (q : ℝ) *
        (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg q)
    linarith
  have hbound : Real.exp (-(q : ℝ) *
      (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2) ≤
      1 / (k : ℝ) ^ (2 + c) := by
    calc _ ≤ Real.exp (-(3 * Real.log k)) := Real.exp_le_exp.mpr hexp_le
      _ = 1 / (k : ℝ) ^ (3 : ℝ) := by
          rw [Real.exp_neg, mul_comm (3 : ℝ), Real.exp_mul, Real.exp_log hk_pos, one_div]
      _ ≤ 1 / (k : ℝ) ^ (2 + c) := by
          refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hk_pos _) ?_
          exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ k by omega))
            (by linarith)
  have hcompl_eq : {ω : Stage2Sample X q |
      sampleRank G X x_j (ω ⟨x_j, hj⟩) < sampleRank G X x_i (ω ⟨x_i, hi⟩)}ᶜ =
      {ω | sampleRank G X x_i (ω ⟨x_i, hi⟩) ≤ sampleRank G X x_j (ω ⟨x_j, hj⟩)} := by
    ext ω; simp [not_lt]
  rw [hcompl_eq] at hcompl
  linarith

/-- Coarse separation corollary for Stage 2a: on `|X| ≤ k^(1+c)` with `q ≥ 4 * k^(2*c) * log k`,
any `x_i, x_j` with `r_i - r_j ≥ k` satisfy `Pr[w_i ≤ w_j] ≤ 1 / k^4`. -/
theorem pairwiseComparison_coarse {n k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c)
    (G : CompGraph n) (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    (hX_ub : (X.card : ℝ) ≤ (k : ℝ) ^ (1 + c))
    {x_i x_j : Fin n} (hi : x_i ∈ X) (hj : x_j ∈ X) (hij : x_i ≠ x_j)
    (hgap : (k : ℝ) ≤ (G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ))
    {q : ℕ} (hq : 4 * (k : ℝ) ^ (2 * c) * Real.log k ≤ (q : ℝ)) :
    ((stage2SampleDist X hX q).toOuterMeasure
      {ω : Stage2Sample X q |
        sampleRank G X x_i (ω ⟨x_i, hi⟩) ≤ sampleRank G X x_j (ω ⟨x_j, hj⟩)}).toReal ≤
      1 / (k : ℝ) ^ (4 : ℕ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hq_ge1 : 1 ≤ q := one_le_of_mul_rpow_log_le hk (by norm_num) (by linarith) hq
  have hgap_nat : G.inDeg X x_j < G.inDeg X x_i := by
    exact_mod_cast (show (G.inDeg X x_j : ℝ) < (G.inDeg X x_i : ℝ) by linarith)
  have hfail := pairwiseComparison_high_prob_general G X hX hi hj hij hq_ge1 hgap_nat
  have hden_le : ((X.card - 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ (1 + c) := by
    have h1 : ((X.card - 1 : ℕ) : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast Nat.sub_le X.card 1
    linarith
  have hratio : (k : ℝ) ^ (-c) ≤
      ((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ) := by
    have h1 : (k : ℝ) ^ (-c) = (k : ℝ) / (k : ℝ) ^ (1 + c) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one, Real.rpow_neg (le_of_lt hk_pos)]
      field_simp
    rw [h1]
    exact div_le_div₀ (le_trans (by positivity) hgap) hgap (Nat.cast_pos.mpr (by omega)) hden_le
  have hsq : (k : ℝ) ^ (-(2 * c)) ≤
      (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 := by
    have hpow2 : (k : ℝ) ^ (-(2 * c)) = ((k : ℝ) ^ (-c)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hk_pos)]; congr 1; ring
    rw [hpow2]
    exact pow_le_pow_left₀ (by positivity) hratio 2
  have hexp_le : -(q : ℝ) *
      (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 ≤
      -(4 * Real.log k) := by
    have hprod : 4 * Real.log k ≤ (q : ℝ) * (k : ℝ) ^ (-(2 * c)) := by
      have hmul : (4 * (k : ℝ) ^ (2 * c) * Real.log k) * (k : ℝ) ^ (-(2 * c)) = 4 * Real.log k := by
        rw [mul_assoc, mul_comm (Real.log k), ← mul_assoc, mul_assoc 4,
          ← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have := mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(2 * c)))
      linarith
    have hprod2 : (q : ℝ) * (k : ℝ) ^ (-(2 * c)) ≤ (q : ℝ) *
        (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg q)
    linarith
  calc _ ≤ Real.exp (-(4 * Real.log k)) := le_trans hfail (Real.exp_le_exp.mpr hexp_le)
    _ = 1 / (k : ℝ) ^ (4 : ℕ) := by
        rw [Real.exp_neg, show (4 : ℝ) * Real.log k = ((4 : ℕ) : ℝ) * Real.log k by norm_num,
          Real.exp_nat_mul, Real.exp_log hk_pos, one_div]

/-- Fine separation corollary for Stage 2b: on `|X| ≤ 4 * k` with `q ≥ 64 * k^(2*c) * log k`,
any `x_i, x_j` with `r_i - r_j ≥ k^(1-c)` satisfy `Pr[w_i ≤ w_j] ≤ 1 / k^4`. -/
theorem pairwiseComparison_fine {n k : ℕ} (hk : 2 ≤ k) {c : ℝ} (hc0 : 0 < c)
    (G : CompGraph n) (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    (hX_ub : X.card ≤ 4 * k)
    {x_i x_j : Fin n} (hi : x_i ∈ X) (hj : x_j ∈ X) (hij : x_i ≠ x_j)
    (hgap : (k : ℝ) ^ (1 - c) ≤ (G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ))
    {q : ℕ} (hq : 64 * (k : ℝ) ^ (2 * c) * Real.log k ≤ (q : ℝ)) :
    ((stage2SampleDist X hX q).toOuterMeasure
      {ω : Stage2Sample X q |
        sampleRank G X x_i (ω ⟨x_i, hi⟩) ≤ sampleRank G X x_j (ω ⟨x_j, hj⟩)}).toReal ≤
      1 / (k : ℝ) ^ (4 : ℕ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hq_ge1 : 1 ≤ q := one_le_of_mul_rpow_log_le hk (by norm_num) (by linarith) hq
  have hgap_nat : G.inDeg X x_j < G.inDeg X x_i := by
    have hpos : (0 : ℝ) < (G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hk_pos _) hgap
    exact_mod_cast (show (G.inDeg X x_j : ℝ) < (G.inDeg X x_i : ℝ) by linarith)
  have hfail := pairwiseComparison_high_prob_general G X hX hi hj hij hq_ge1 hgap_nat
  have hden_le : ((X.card - 1 : ℕ) : ℝ) ≤ 4 * (k : ℝ) := by
    have h1 : X.card - 1 ≤ 4 * k := le_trans (Nat.sub_le _ _) hX_ub
    exact_mod_cast h1
  have hratio : (k : ℝ) ^ (-c) / 4 ≤
      ((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ) := by
    have h1 : (k : ℝ) ^ (-c) / 4 = (k : ℝ) ^ (1 - c) / (4 * (k : ℝ)) := by
      rw [Real.rpow_sub hk_pos, Real.rpow_one, Real.rpow_neg (le_of_lt hk_pos)]
      field_simp
    rw [h1]
    exact div_le_div₀ (le_trans (by positivity) hgap) hgap (Nat.cast_pos.mpr (by omega)) hden_le
  have hsq : (k : ℝ) ^ (-(2 * c)) / 16 ≤
      (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 := by
    have hpow2 : (k : ℝ) ^ (-(2 * c)) / 16 = ((k : ℝ) ^ (-c) / 4) ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hk_pos)]
      norm_num
      congr 2
      ring
    rw [hpow2]
    exact pow_le_pow_left₀ (by positivity) hratio 2
  have hexp_le : -(q : ℝ) *
      (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 ≤
      -(4 * Real.log k) := by
    have hprod : 4 * Real.log k ≤ (q : ℝ) * ((k : ℝ) ^ (-(2 * c)) / 16) := by
      have hmul : (64 * (k : ℝ) ^ (2 * c) * Real.log k) * ((k : ℝ) ^ (-(2 * c)) / 16) =
          4 * Real.log k := by
        have h1 : (k : ℝ) ^ (2 * c) * (k : ℝ) ^ (-(2 * c)) = 1 := by
          rw [← Real.rpow_add hk_pos, add_neg_cancel, Real.rpow_zero]
        linear_combination 4 * Real.log k * h1
      have := mul_le_mul_of_nonneg_right hq (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ (-(2 * c)) / 16)
      linarith
    have hprod2 : (q : ℝ) * ((k : ℝ) ^ (-(2 * c)) / 16) ≤ (q : ℝ) *
        (((G.inDeg X x_i : ℝ) - (G.inDeg X x_j : ℝ)) / ((X.card - 1 : ℕ) : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg q)
    linarith
  calc _ ≤ Real.exp (-(4 * Real.log k)) := le_trans hfail (Real.exp_le_exp.mpr hexp_le)
    _ = 1 / (k : ℝ) ^ (4 : ℕ) := by
        rw [Real.exp_neg, show (4 : ℝ) * Real.log k = ((4 : ℕ) : ℝ) * Real.log k by norm_num,
          Real.exp_nat_mul, Real.exp_log hk_pos, one_div]

/-! ### Reusable Rank-Sampling Substage Decision Tree & Repaired Stage 2 -/

/-- Select the `targetSize` elements of `X` with smallest score `score x` (breaking ties
deterministically). -/
noncomputable def topMinScoreFinset {n : ℕ} (X : Finset (Fin n)) (score : Fin n → ℕ)
    (targetSize : ℕ) : Finset (Fin n) :=
  (((X.toList).mergeSort (fun a b ↦ decide (score a ≤ score b))).take targetSize).toFinset

theorem topMinScoreFinset_subset {n : ℕ} (X : Finset (Fin n)) (score : Fin n → ℕ)
    (targetSize : ℕ) : topMinScoreFinset X score targetSize ⊆ X := by
  intro x hx
  have hmem := List.mem_of_mem_take (List.mem_toFinset.mp hx)
  exact Finset.mem_toList.mp ((List.mergeSort_perm _ _).mem_iff.mp hmem)

theorem card_topMinScoreFinset {n : ℕ} (X : Finset (Fin n)) (score : Fin n → ℕ)
    (targetSize : ℕ) : (topMinScoreFinset X score targetSize).card = min X.card targetSize := by
  set L := X.toList.mergeSort (fun a b ↦ decide (score a ≤ score b))
  have hperm : L.Perm X.toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList X)
  have hlen : L.length = X.card := by rw [hperm.length_eq, Finset.length_toList]
  rw [topMinScoreFinset, List.toFinset_card_of_nodup hnodup.take, List.length_take, hlen,
    min_comm]

theorem topMinScoreFinset_le_of_notMem {n : ℕ} (X : Finset (Fin n)) (score : Fin n → ℕ)
    (targetSize : ℕ) {a b : Fin n} (ha : a ∈ topMinScoreFinset X score targetSize)
    (hbX : b ∈ X) (hb : b ∉ topMinScoreFinset X score targetSize) :
    score a ≤ score b := by
  set cmp : Fin n → Fin n → Bool := fun x y ↦ decide (score x ≤ score y)
  set L := X.toList.mergeSort cmp
  have htrans : ∀ x y z : Fin n, cmp x y = true → cmp y z = true → cmp x z = true := by
    intro x y z hxy hyz
    simp only [cmp, decide_eq_true_eq] at hxy hyz ⊢
    exact le_trans hxy hyz
  have htotal : ∀ x y : Fin n, (cmp x y || cmp y x) = true := by
    intro x y
    simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  have hpw : L.Pairwise (fun x y ↦ cmp x y = true) :=
    List.pairwise_mergeSort htrans htotal X.toList
  have hperm : L.Perm X.toList := List.mergeSort_perm _ _
  have ha_take : a ∈ L.take targetSize := List.mem_toFinset.mp ha
  have hb_not_take : b ∉ L.take targetSize := fun h ↦ hb (List.mem_toFinset.mpr h)
  have hb_mem : b ∈ L := hperm.mem_iff.mpr (Finset.mem_toList.mpr hbX)
  obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem ha_take
  rw [List.length_take] at hia_lt
  have hia_L : ia < L.length := lt_of_lt_of_le hia_lt (min_le_right _ _)
  have hia_s : ia < targetSize := lt_of_lt_of_le hia_lt (min_le_left _ _)
  rw [List.getElem_take] at hia_eq
  obtain ⟨ib, hib_L, hib_eq⟩ := List.getElem_of_mem hb_mem
  have hib_ge : targetSize ≤ ib := by
    by_contra hlt
    push Not at hlt
    apply hb_not_take
    rw [← hib_eq]
    have hlt_take : ib < (L.take targetSize).length := by
      rw [List.length_take]
      exact lt_min hlt hib_L
    have heq : (L.take targetSize)[ib] = L[ib] := List.getElem_take
    rw [← heq]
    exact List.getElem_mem hlt_take
  have hlt_idx : ia < ib := lt_of_lt_of_le hia_s hib_ge
  have hrel := List.pairwise_iff_getElem.mp hpw ia ib hia_L hib_L hlt_idx
  rw [hia_eq, hib_eq] at hrel
  simpa [cmp] using hrel

/-- List of all `|X| * q` pairs queried by a Stage-2 sampling realization `ω : Stage2Sample X q`. -/
noncomputable def stage2QueryList {n : ℕ} (X : Finset (Fin n)) (q : ℕ) (ω : Stage2Sample X q) :
    List (Pair n) :=
  X.attach.toList.flatMap fun x ↦
    (List.finRange q).map fun l ↦
      Pair.ofNe (Finset.mem_erase.mp (ω x l).2).1

theorem length_stage2QueryList {n : ℕ} (X : Finset (Fin n)) (q : ℕ) (ω : Stage2Sample X q) :
    (stage2QueryList X q ω).length = X.card * q := by
  unfold stage2QueryList
  rw [List.length_flatMap]
  have hmap : ∀ x ∈ X.attach.toList,
      ((List.finRange q).map fun l ↦ Pair.ofNe (Finset.mem_erase.mp (ω x l).2).1).length = q := by
    intro _ _; simp [List.length_finRange]
  rw [List.map_congr_left hmap, List.map_const', List.sum_replicate, smul_eq_mul,
    Finset.length_toList, Finset.card_attach]

/-- Score function reading `sampleRank G X x (ω x)` on `x ∈ X` and `0` outside `X`. -/
def stage2Score {n : ℕ} (G : CompGraph n) (X : Finset (Fin n)) (q : ℕ) (ω : Stage2Sample X q)
    (u : Fin n) : ℕ :=
  if hu : u ∈ X then sampleRank G X u (ω ⟨u, hu⟩) else 0

/-- Deterministic decision tree for one rank-sampling substage given sample `ω : Stage2Sample X q`,
querying only the `|X| * q` pairs in `stage2QueryList X q ω` and returning the `targetSize`
elements of `X` with smallest empirical ranks. -/
noncomputable def rankSubstageDetTree {n : ℕ} (X : Finset (Fin n)) (q targetSize : ℕ)
    (ω : Stage2Sample X q) : DetAlg n :=
  DecisionTree.queryAll
    (fun G ↦ topMinScoreFinset X (stage2Score G X q ω) targetSize)
    (stage2QueryList X q ω)
    (fun _ ↦ false)

theorem rankSubstageDetTree_depth_le {n : ℕ} (X : Finset (Fin n)) (q targetSize : ℕ)
    (ω : Stage2Sample X q) : (rankSubstageDetTree X q targetSize ω).depth ≤ X.card * q := by
  rw [rankSubstageDetTree, ← length_stage2QueryList X q ω]
  exact DecisionTree.depth_queryAll_le _ _ _

theorem rankSubstageDetTree_eval {n : ℕ} (X : Finset (Fin n)) (q targetSize : ℕ)
    (ω : Stage2Sample X q) (G : CompGraph n) :
    (rankSubstageDetTree X q targetSize ω).eval G =
      topMinScoreFinset X (stage2Score G X q ω) targetSize := by
  rw [rankSubstageDetTree, DecisionTree.eval_queryAll]
  congr 1
  funext u
  unfold stage2Score
  split_ifs with hu
  · rw [sampleRank_eq_card_filter, sampleRank_eq_card_filter]
    congr 1
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : (ω ⟨u, hu⟩ l).1 ≠ u := (Finset.mem_erase.mp (ω ⟨u, hu⟩ l).2).1
    refine (CompGraph.gt_congr_of_pair_eq hne ?_).symm
    have hmem : Pair.ofNe hne ∈ stage2QueryList X q ω := by
      unfold stage2QueryList
      rw [List.mem_flatMap]
      exact ⟨⟨u, hu⟩, Finset.mem_toList.mpr (Finset.mem_attach X _),
        List.mem_map.mpr ⟨l, List.mem_finRange l, rfl⟩⟩
    simp [hmem]
  · rfl

/-- Single rank-sampling substage as a `RandAlg n`. -/
noncomputable def rankSubstageAlg {n : ℕ} (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    (q targetSize : ℕ) : RandAlg n :=
  (stage2SampleDist X hX q).map (rankSubstageDetTree X q targetSize)

theorem rankSubstageAlg_depth_le {n : ℕ} (X : Finset (Fin n)) (hX : 2 ≤ X.card)
    (q targetSize : ℕ) : (rankSubstageAlg X hX q targetSize).DepthLe (X.card * q) := by
  intro t ht
  rw [rankSubstageAlg, PMF.mem_support_map_iff] at ht
  rcases ht with ⟨ω, _, rfl⟩
  exact rankSubstageDetTree_depth_le X q targetSize ω

/-- General correctness guarantee for one rank-sampling substage: if every `o ∈ X` with
`r_o - r_m ≥ Δ` satisfies `Pr[w_o ≤ w_m] ≤ δ` and `targetSize ≥ 2 * k + ⌊Δ⌋ + 1`, then
the substage output retains `I.max` with probability at least `1 - |X| * δ`. -/
theorem rankSubstageAlg_mem_max {n k : ℕ} (hkn : k < n) (I : Instance n k)
    (X : Finset (Fin n)) (hX : 2 ≤ X.card) (hmX : I.max hkn ∈ X)
    (q targetSize : ℕ) {Δ δ : ℝ} (hδ0 : 0 ≤ δ)
    (hT : 2 * k + Nat.floor Δ + 1 ≤ targetSize)
    (hsep : ∀ o (ho : o ∈ X), Δ ≤ (I.graph.inDeg X o : ℝ) - (I.graph.inDeg X (I.max hkn) : ℝ) →
      ((stage2SampleDist X hX q).toOuterMeasure
        {ω : Stage2Sample X q |
          sampleRank I.graph X o (ω ⟨o, ho⟩) ≤
            sampleRank I.graph X (I.max hkn) (ω ⟨I.max hkn, hmX⟩)}).toReal ≤ δ) :
    1 - (X.card : ℝ) * δ ≤
      ((rankSubstageAlg X hX q targetSize).toOuterMeasure
        {t : DetAlg n | I.max hkn ∈ t.eval I.graph ∧ t.eval I.graph ⊆ X ∧
          (t.eval I.graph).card = min X.card targetSize}).toReal := by
  classical
  set μ := stage2SampleDist X hX q
  set m := I.max hkn
  set Far : Finset (Fin n) := X.filter fun o ↦ Δ ≤ (I.graph.inDeg X o : ℝ) - (I.graph.inDeg X m : ℝ)
  set Good : Set (Stage2Sample X q) :=
    {ω | m ∈ topMinScoreFinset X (stage2Score I.graph X q ω) targetSize ∧
         topMinScoreFinset X (stage2Score I.graph X q ω) targetSize ⊆ X ∧
         (topMinScoreFinset X (stage2Score I.graph X q ω) targetSize).card = min X.card targetSize}
  have hmap_prob :
      ((rankSubstageAlg X hX q targetSize).toOuterMeasure
        {t : DetAlg n | m ∈ t.eval I.graph ∧ t.eval I.graph ⊆ X ∧
          (t.eval I.graph).card = min X.card targetSize}).toReal =
      (μ.toOuterMeasure Good).toReal := by
    rw [rankSubstageAlg, PMF.toOuterMeasure_map_apply]
    congr 2
    ext ω
    simp [Good, rankSubstageDetTree_eval]
  rw [hmap_prob]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl μ Good
  suffices hbad : (μ.toOuterMeasure Goodᶜ).toReal ≤ (X.card : ℝ) * δ by linarith
  -- If ω ∉ Good, then some o ∈ Far has w_o ≤ w_m.
  have hsub : Goodᶜ ⊆ ⋃ o ∈ Far, {ω : Stage2Sample X q |
      ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤ sampleRank I.graph X m (ω ⟨m, hmX⟩)} := by
    intro ω hnot
    by_contra hnone
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnone
    apply hnot
    refine ⟨?_, topMinScoreFinset_subset X _ targetSize, card_topMinScoreFinset X _ targetSize⟩
    by_contra hm_not
    set S := topMinScoreFinset X (stage2Score I.graph X q ω) targetSize
    -- Every a ∈ insert m S has inDeg X a ≤ k + ⌊Δ⌋.
    have hnear : insert m S ⊆ X.filter fun u ↦ I.graph.inDeg X u ≤ k + Nat.floor Δ := by
      intro u hu
      have huX : u ∈ X := by
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact hmX
        · exact topMinScoreFinset_subset X _ targetSize huS
      refine Finset.mem_filter.mpr ⟨huX, ?_⟩
      have hsc_le : sampleRank I.graph X u (ω ⟨u, huX⟩) ≤ sampleRank I.graph X m (ω ⟨m, hmX⟩) := by
        rcases Finset.mem_insert.mp hu with rfl | huS
        · exact le_rfl
        · have hle := topMinScoreFinset_le_of_notMem X (stage2Score I.graph X q ω) targetSize
            huS hmX hm_not
          simpa [stage2Score, huX, hmX] using hle
      have hnotFar : u ∉ Far := by
        intro huF
        have hlt := hnone u huF huX
        omega
      simp only [Far, Finset.mem_filter, huX, true_and, not_le] at hnotFar
      have hrm_le : I.graph.inDeg X m ≤ k := I.inDeg_max_le hkn X
      have hfl : (I.graph.inDeg X u : ℝ) < (k : ℝ) + (Nat.floor Δ + 1 : ℕ) := by
        have hlt_fl : Δ < (Nat.floor Δ : ℝ) + 1 := Nat.lt_floor_add_one Δ
        have hrm_cast : (I.graph.inDeg X m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrm_le
        push_cast
        linarith
      have hnat_lt : I.graph.inDeg X u < k + (Nat.floor Δ + 1) := by exact_mod_cast hfl
      omega
    have hle1 := Finset.card_le_card hnear
    rw [Finset.card_insert_of_notMem hm_not, card_topMinScoreFinset] at hle1
    have hle2 := I.card_filter_inDeg_le_le X (k + Nat.floor Δ)
    omega
  -- Union bound over Far ⊆ X.
  have hmono := Cslib.Probability.PMF.toOuterMeasure_toReal_mono μ hsub
  have hunion_enn : μ.toOuterMeasure (⋃ o ∈ Far, {ω : Stage2Sample X q |
      ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤ sampleRank I.graph X m (ω ⟨m, hmX⟩)}) ≤
      ∑ o ∈ Far, μ.toOuterMeasure {ω : Stage2Sample X q |
        ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤ sampleRank I.graph X m (ω ⟨m, hmX⟩)} :=
    MeasureTheory.measure_biUnion_finset_le Far _
  have hfin : ∀ o ∈ Far,
      μ.toOuterMeasure {ω : Stage2Sample X q |
        ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤ sampleRank I.graph X m (ω ⟨m, hmX⟩)} ≠
      ⊤ :=
    fun _ _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top μ _
  have hunion_real :
      (μ.toOuterMeasure (⋃ o ∈ Far, {ω : Stage2Sample X q |
        ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤
          sampleRank I.graph X m (ω ⟨m, hmX⟩)})).toReal ≤
      ∑ o ∈ Far, (μ.toOuterMeasure {ω : Stage2Sample X q |
        ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤
          sampleRank I.graph X m (ω ⟨m, hmX⟩)}).toReal := by
    calc _ ≤ (∑ o ∈ Far, μ.toOuterMeasure {ω : Stage2Sample X q |
            ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤
              sampleRank I.graph X m (ω ⟨m, hmX⟩)}).toReal :=
          ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr hfin) hunion_enn
      _ = _ := ENNReal.toReal_sum hfin
  have hsum_le :
      ∑ o ∈ Far, (μ.toOuterMeasure {ω : Stage2Sample X q |
        ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤
          sampleRank I.graph X m (ω ⟨m, hmX⟩)}).toReal ≤ (X.card : ℝ) * δ := by
    calc _ ≤ ∑ _o ∈ Far, δ := by
          refine Finset.sum_le_sum fun o ho ↦ ?_
          obtain ⟨hoX, hgap⟩ := Finset.mem_filter.mp ho
          have hset : {ω : Stage2Sample X q |
              ∃ ho : o ∈ X, sampleRank I.graph X o (ω ⟨o, ho⟩) ≤
                sampleRank I.graph X m (ω ⟨m, hmX⟩)} =
              {ω : Stage2Sample X q |
                sampleRank I.graph X o (ω ⟨o, hoX⟩) ≤ sampleRank I.graph X m (ω ⟨m, hmX⟩)} := by
            ext ω; simp [hoX]
          rw [hset]
          exact hsep o hoX hgap
      _ = (Far.card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (X.card : ℝ) * δ := by
          gcongr
          exact Finset.filter_subset _ X
  linarith

end Papers.arxiv_2409_06014

end
