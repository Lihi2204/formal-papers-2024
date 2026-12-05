module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomer Berg, Or Ordentlich, Ofer Shayevitz,
   "Memory Complexity of Estimating Entropy and Mutual Information", arXiv:2406.06312,
   https://arxiv.org/abs/2406.06312, DOI: https://doi.org/10.1109/tit.2025.3547871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2406_06312/README.md.
-/

public import Papers.arxiv_2406_06312.EntropyFullMixing

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Entropy Estimation Upper Bound, Lazy Epoch Mixing, and Sample Complexity

Formalization of Theorem 1 (`\label{thm:upper_bound}` / `\label{eq:upb}`), the lazy epoch-level
Samaniego bias-chain mixing bound (`epochBiasCoupling`), Lemma 11,
Lemma 12, full-chain mixing containment
(`entEstMachine_mixingTime_le_entSampleComplexity`), and joint `(n, 1/δ)` polylogarithmic sample
complexity scaling (`entSampleComplexity_isBigO_joint`, `entSampleComplexity_isBigO_prod_inv`) in
Tomer Berg, Or Ordentlich, and Ofer Shayevitz, *Memory Complexity of Estimating Entropy and Mutual
Information* (`EntropyPaper.tex`, `arXiv:2406.06312`).

## Main declarations

- **State count (`eq:upb`)**: `entTotalStates_le`, `minimaxEntropyStates_pos_of_upper_bound`.
- **Lazy epoch-level bias coupling and mixing time**: `epochBiasCoupling`,
  `epochBiasCoupling_isMarkovCoupling`, `epochBiasCoupling_isCoalescentCoupling`,
  `summable_nonCoalesceProb_epochBiasCoupling`, `expectedCoalescence_epochBiasCoupling_le`,
  `epochBiasMatrix_mixingTime_quarter_le`, `epochBiasMatrix_mixingTime_quarter_le_of_half_lt`,
  `epochBiasMatrix_mixingTime_le`.
- **Finite-sample runtime, sample complexity, and full Theorem 1 (`lem:total_run`,
  `lem:sample_comp`, `thm:upper_bound`)**: `epochBiasErrorProb`, `epochBiasErrorProb_le_two_mul`,
  `entSampleEpochs`, `entEpochTimeout`, `entSampleComplexity`,
  `entEstMachine_mixingTime_le_entSampleComplexity`, `lem_total_run`, `lem_sample_comp`,
  `thm_upper_bound`, `entSampleComplexity_le`, `entSampleComplexity_isBigO`,
  `entSampleComplexity_isBigO_joint`, `entSampleComplexity_isBigO_prod_inv`.

## Source correspondence

Source file: `EntropyPaper.tex`:
- Section 1 (`\label{thm:upper_bound}`, L88–98), Section 3.2:
  `entTotalStates_le`, `thm_upper_bound`.
- Section 3.4 (`\label{eq:del_mix_upper}`,
  L594–664): `epochBiasCoupling`, `epochBiasMatrix_mixingTime_le`,
  `epochBiasErrorProb_le_two_mul`, `entEstMachine_mixingTime_le_entSampleComplexity`,
  `lem_total_run`, `lem_sample_comp`, `entSampleComplexity_le`, `entSampleComplexity_isBigO`,
  `entSampleComplexity_isBigO_joint`, `entSampleComplexity_isBigO_prod_inv`.

Note on finite-sample coupling (`lem:sample_comp`, `thm:upper_bound`): in addition to the epoch
and timeout union bound (`epochBiasErrorProb_le_two_mul` + `lem_total_run` ≤ `3 * δ`),
`entEstMachine_mixingTime_le_entSampleComplexity` shows that `entSampleComplexity n c β δ` upper
bounds the full-chain `δ`-mixing time (`EntropyFullMixing.entEstMachine_mixingTime_le`), yielding
`errProb p ε t ≤ 2 * δ ≤ 3 * δ` on the actual composite machine `entEstEstimator` for all
`t ≥ entSampleComplexity n c β δ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2406_06312

open scoped BigOperators ENNReal Matrix NNReal Topology
open Asymptotics Filter Finset Matrix ProbabilityTheory

/-! ### 1. State-Count Upper Bound and Theorem `thm:upper_bound` (`eq:upb`) -/

section MinimaxUpperBound

/-- Explicit polynomial-logarithmic upper bound on `entTotalStates n c β δ` (Section 3.2,
`eq:upb`): `S ≤ n · (8 (c log₂ n + 2)⁴ / (β² δ) + 4 (c log₂ n + 2)²)`. -/
theorem entTotalStates_le {n : ℕ} (hn : 2 ≤ n) {c β δ : ℝ} (hc : 0 < c) (hβ : 0 < β)
    (hδ : 0 < δ) :
    (entTotalStates n c β δ : ℝ) ≤
      (n : ℝ) * (8 * (c * Real.logb 2 n + 2) ^ 4 / (β ^ 2 * δ) +
        4 * (c * Real.logb 2 n + 2) ^ 2) := by
  set M := clockStates n c
  have hM_le : (M : ℝ) ≤ c * Real.logb 2 n + 2 := clockStates_le_logb_add_two hn hc
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  have hlog_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  have hc_log_nn : 0 ≤ c * Real.logb 2 n + 2 := by positivity
  have hSb_le : (entBiasStates M β δ : ℝ) ≤ 4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2 :=
    entBiasStates_le M hδ.le
  rw [entTotalStates_def]
  push_cast
  have hprod : (M : ℝ) * (2 * (M : ℝ) * (entBiasStates M β δ : ℝ)) ≤
      8 * (M : ℝ) ^ 4 / (β ^ 2 * δ) + 4 * (M : ℝ) ^ 2 := by
    have h1 : (M : ℝ) * (2 * (M : ℝ) * (entBiasStates M β δ : ℝ)) ≤
        (M : ℝ) * (2 * (M : ℝ) * (4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2)) := by
      gcongr
    have hid : (M : ℝ) * (2 * (M : ℝ) * (4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2)) =
        8 * (M : ℝ) ^ 4 / (β ^ 2 * δ) + 4 * (M : ℝ) ^ 2 := by
      ring
    linarith
  have hM4 : (M : ℝ) ^ 4 ≤ (c * Real.logb 2 n + 2) ^ 4 := by gcongr
  have hM2 : (M : ℝ) ^ 2 ≤ (c * Real.logb 2 n + 2) ^ 2 := by gcongr
  have hden_pos : 0 ≤ β ^ 2 * δ := by positivity
  have hinner : (M : ℝ) * (2 * (M : ℝ) * (entBiasStates M β δ : ℝ)) ≤
      8 * (c * Real.logb 2 n + 2) ^ 4 / (β ^ 2 * δ) +
        4 * (c * Real.logb 2 n + 2) ^ 2 := by
    calc (M : ℝ) * (2 * (M : ℝ) * (entBiasStates M β δ : ℝ))
        ≤ 8 * (M : ℝ) ^ 4 / (β ^ 2 * δ) + 4 * (M : ℝ) ^ 2 := hprod
      _ ≤ 8 * (c * Real.logb 2 n + 2) ^ 4 / (β ^ 2 * δ) +
            4 * (c * Real.logb 2 n + 2) ^ 2 := by gcongr
  exact mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n)

lemma minimaxEntropyStates_pos_of_upper_bound {n : ℕ} (hn : 2 ≤ n) {c β δ ε : ℝ} (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (hε : (10 : ℝ) ^ (-5 : ℤ) + β + psiC c n ≤ ε) :
    0 < minimaxEntropyStates n ε δ := by
  have hc0 : 0 < c := by linarith
  exact (minimaxEntropyStates_spec ⟨entTotalStates n c β δ, entTotalStates_pos hn hc0,
    entEstEstimator hn hc0 hβ hδ, entEstEstimator_worstCaseErrProb_le hn hc hβ hδ
      (by linarith)⟩).1

end MinimaxUpperBound

/-! ### 2. Lazy Epoch Coupling `epochBiasCoupling` and Mixing Time of `epochBiasMatrix` -/

section LazyEpochMixing

/-- Coalescent Markovian coupling for the lazy epoch transition matrix
`epochBiasMatrix S_b q θ = q • samaniegoMatrix S_b θ + (1 - q) • 1`. -/
def epochBiasCoupling (S_b : ℕ) (q θ : ℝ) : Matrix (Fin S_b × Fin S_b) (Fin S_b × Fin S_b) ℝ :=
  q • samaniegoCoupling S_b θ +
    (1 - q) • (1 : Matrix (Fin S_b × Fin S_b) (Fin S_b × Fin S_b) ℝ)

lemma epochBiasCoupling_def (S_b : ℕ) (q θ : ℝ) :
    epochBiasCoupling S_b q θ =
      q • samaniegoCoupling S_b θ +
        (1 - q) • (1 : Matrix (Fin S_b × Fin S_b) (Fin S_b × Fin S_b) ℝ) := by
  rfl

@[simp, grind =]
lemma epochBiasCoupling_apply (S_b : ℕ) (q θ : ℝ) (z w : Fin S_b × Fin S_b) :
    epochBiasCoupling S_b q θ z w =
      q * samaniegoCoupling S_b θ z w + (if z = w then 1 - q else 0) := by
  simp [epochBiasCoupling_def, Matrix.one_apply]

/-- For `2 ≤ S_b` and `q, θ ∈ [0, 1]`, `epochBiasCoupling S_b q θ` is a Markovian coupling of
`epochBiasMatrix S_b q θ`. -/
theorem epochBiasCoupling_isMarkovCoupling {S_b : ℕ} (hSb : 2 ≤ S_b) {q θ : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    IsMarkovCoupling (epochBiasMatrix S_b q θ) (epochBiasCoupling S_b q θ) := by
  obtain ⟨hQs, hQfst, hQsnd⟩ :=
    (isMarkovCoupling_iff _ _).mp (samaniegoCoupling_isMarkovCoupling hSb hθ0 hθ1)
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  rw [isMarkovCoupling_iff]
  refine ⟨⟨fun z w ↦ ?_, fun z ↦ ?_⟩, fun x y x' ↦ ?_, fun x y y' ↦ ?_⟩
  · rw [epochBiasCoupling_apply]
    have hnn := hQs.nonneg z w
    split_ifs <;> positivity
  · simp_rw [epochBiasCoupling_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hQs.row_sum z,
      mul_one]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  · simp_rw [epochBiasCoupling_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hQfst x y x',
      epochBiasMatrix_apply]
    congr 1
    by_cases hx : x = x'
    · subst hx
      rw [Fintype.sum_eq_single y (fun y' hy' ↦ by
        have hne : (x, y) ≠ (x, y') := fun h ↦ hy' (congrArg Prod.snd h).symm
        simp [hne])]
      simp
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun y' _ ↦ ?_
      have hne : (x, y) ≠ (x', y') := fun h ↦ hx (congrArg Prod.fst h)
      simp [hne]
  · simp_rw [epochBiasCoupling_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hQsnd x y y',
      epochBiasMatrix_apply]
    congr 1
    by_cases hy : y = y'
    · subst hy
      rw [Fintype.sum_eq_single x (fun x' hx' ↦ by
        have hne : (x, y) ≠ (x', y) := fun h ↦ hx' (congrArg Prod.fst h).symm
        simp [hne])]
      simp
    · simp only [hy, ↓reduceIte]
      refine Finset.sum_eq_zero fun x' _ ↦ ?_
      have hne : (x, y) ≠ (x', y') := fun h ↦ hy (congrArg Prod.snd h)
      simp [hne]

/-- `epochBiasCoupling S_b q θ` is a coalescent coupling. -/
theorem epochBiasCoupling_isCoalescentCoupling (S_b : ℕ) (q θ : ℝ) :
    IsCoalescentCoupling (epochBiasCoupling S_b q θ) := by
  rw [isCoalescentCoupling_iff]
  intro x x' y' hne
  rw [epochBiasCoupling_apply]
  have h1 : samaniegoCoupling S_b θ (x, x) (x', y') = 0 :=
    (isCoalescentCoupling_iff _).mp (samaniegoCoupling_isCoalescentCoupling S_b θ) x x' y' hne
  have h2 : (x, x) ≠ (x', y') := fun h ↦
    hne ((congrArg Prod.fst h).symm.trans (congrArg Prod.snd h))
  rw [h1, mul_zero, zero_add]
  simp [h2]

private lemma samaniegoCoupling_swap' {S : ℕ} (p : ℝ) (x y u v : Fin S) :
    samaniegoCoupling S p (x, y) (u, v) = samaniegoCoupling S p (y, x) (v, u) := by
  simp only [samaniegoCoupling_apply]
  rcases lt_trichotomy x.val y.val with h | h | h
  · have hnot : ¬ y.val < x.val := Nat.not_lt_of_gt h
    simp [h, hnot]
  · have hxy : x = y := Fin.ext h
    subst hxy
    have hnot : ¬ x.val < x.val := Nat.lt_irrefl _
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv, Ne.symm huv]
  · have hnot : ¬ x.val < y.val := Nat.not_lt_of_gt h
    simp [h, hnot]

private lemma samaniegoCoupling_step_down_pos {S : ℕ} (hS : 2 ≤ S) {θ : ℝ} (hθ : θ = 0)
    {a b : Fin S} (hab : a.val < b.val) :
    0 < samaniegoCoupling S θ (a, b) (a, ⟨b.val - 1, by omega⟩) := by
  rw [samaniegoCoupling_apply]
  dsimp only
  rw [ite_eq_left_of_eq_true (h := eq_true hab)]
  rw [ite_eq_right_of_eq_false (h := eq_false (by omega))]
  rw [ite_eq_right_of_eq_false (h := eq_false (by omega))]
  have h3 : ¬ (a = a ∧ (⟨b.val - 1, by omega⟩ : Fin S) = b) := fun h ↦ by
    have := congrArg Fin.val h.2; dsimp at this; omega
  rw [ite_eq_right_of_eq_false (h := eq_false h3)]
  rw [ite_eq_left_of_eq_true (h := eq_true ⟨rfl, by omega⟩)]
  subst hθ
  rw [sub_zero, mul_one]
  exact div_pos (by exact_mod_cast (by omega : 0 < b.val - a.val))
    (by exact_mod_cast (by omega : 0 < S - 1))

private lemma samaniegoCoupling_step_up_pos {S : ℕ} (hS : 2 ≤ S) {θ : ℝ} (hθ : 0 < θ)
    {a b : Fin S} (hab : a.val < b.val) :
    0 < samaniegoCoupling S θ (a, b) (⟨a.val + 1, by omega⟩, b) := by
  rw [samaniegoCoupling_apply]
  dsimp only
  rw [ite_eq_left_of_eq_true (h := eq_true hab)]
  rw [ite_eq_right_of_eq_false (h := eq_false (by omega))]
  rw [ite_eq_left_of_eq_true (h := eq_true ⟨rfl, rfl⟩)]
  exact mul_pos
    (div_pos (by exact_mod_cast (by omega : 0 < b.val - a.val))
      (by exact_mod_cast (by omega : 0 < S - 1))) hθ

private lemma summable_nonCoalesceProb_samaniegoCoupling {S_b : ℕ} (hSb : 2 ≤ S_b) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x y : Fin S_b) :
    Summable (nonCoalesceProb (samaniegoCoupling S_b θ) x y) := by
  let Q := samaniegoCoupling S_b θ
  have hQs : IsStochasticMatrix Q :=
    ((isMarkovCoupling_iff _ _).mp (samaniegoCoupling_isMarkovCoupling hSb hθ0 hθ1)).1
  have hQc : IsCoalescentCoupling Q := samaniegoCoupling_isCoalescentCoupling S_b θ
  by_cases hxy : x = y
  · subst hxy
    have hzero : ∀ t : ℕ, nonCoalesceProb Q x x t = 0 := fun t ↦ by
      rw [nonCoalesceProb_def]
      have hpow0 : ∀ w : Fin S_b × Fin S_b, w.1 ≠ w.2 → (Q ^ t) (x, x) w = 0 := by
        induction t with
        | zero =>
          intro w hw
          rw [pow_zero, Matrix.one_apply]
          have hne : (x, x) ≠ w := fun h ↦ hw (by rw [← h])
          simp [hne]
        | succ t ih =>
          intro w hw
          rw [pow_succ, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun z _ ↦ ?_
          by_cases hz : z.1 = z.2
          · obtain ⟨u, v⟩ := z; dsimp at hz; subst hz
            rw [(isCoalescentCoupling_iff Q).mp hQc u w.1 w.2 hw, mul_zero]
          · rw [ih z hz, zero_mul]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with hw
      · rfl
      · exact hpow0 w hw
    exact summable_zero.congr fun t ↦ (hzero t).symm
  · let J : Set (Fin S_b × Fin S_b) := {z | z.1 ≠ z.2}
    have hpow_sub : ∀ (t : ℕ) (z w : J),
        ((Matrix.submatrixClass Q J) ^ t) z w = (Q ^ t) z.1 w.1 := by
      intro t
      induction t with
      | zero =>
        intro z w
        simp only [pow_zero, Matrix.one_apply]
        by_cases h : z = w
        · subst h; simp
        · have h' : z.1 ≠ w.1 := fun heq ↦ h (Subtype.ext heq)
          simp [h, h']
      | succ t ih =>
        intro z w
        rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
        have hmap : ∑ v : J, ((Matrix.submatrixClass Q J) ^ t) z v *
              Matrix.submatrixClass Q J v w =
            ∑ v ∈ (Finset.univ : Finset J).map ⟨Subtype.val, Subtype.coe_injective⟩,
              (Q ^ t) z.1 v * Q v w.1 := by
          rw [Finset.sum_map]
          exact Finset.sum_congr rfl fun v _ ↦ by
            rw [ih z v, Matrix.submatrixClass_apply]; rfl
        rw [hmap]
        refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_
        have hvJ : v ∉ J := fun h ↦ hv (Finset.mem_map.mpr ⟨⟨v, h⟩, Finset.mem_univ _, rfl⟩)
        have hveq : v.1 = v.2 := by
          simpa [J] using hvJ
        have hwne : w.1.1 ≠ w.1.2 := w.2
        have hq0 : Q v w.1 = 0 := by
          obtain ⟨u₁, u₂⟩ := v
          dsimp at hveq; subst hveq
          exact (isCoalescentCoupling_iff Q).mp hQc u₁ w.1.1 w.1.2 hwne
        rw [hq0, mul_zero]
    have hreach_lt : ∀ d : ℕ, ∀ a b : Fin S_b, a.val < b.val → b.val - a.val ≤ d →
        ∃ w ∉ J, Relation.ReflTransGen Q.supportDigraph.Adj (a, b) w := by
      intro d
      induction d with
      | zero => intro a b hab hd; omega
      | succ d ih =>
        intro a b hab hd
        rcases hθ0.eq_or_lt with hθz | hθpos
        · let b' : Fin S_b := ⟨b.val - 1, by omega⟩
          have hadj : Q.supportDigraph.Adj (a, b) (a, b') := by
            rw [Matrix.supportDigraph_adj]
            exact samaniegoCoupling_step_down_pos hSb hθz.symm hab
          by_cases heq : a = b'
          · exact ⟨(a, b'), by simp [J, heq], Relation.ReflTransGen.single hadj⟩
          · have hlt : a.val < b'.val := by
              have hne : a.val ≠ b'.val := Fin.val_ne_of_ne heq
              dsimp [b'] at hne ⊢; omega
            obtain ⟨w, hw, hrt⟩ := ih a b' hlt (by dsimp [b']; omega)
            exact ⟨w, hw, Relation.ReflTransGen.head hadj hrt⟩
        · let a' : Fin S_b := ⟨a.val + 1, by omega⟩
          have hadj : Q.supportDigraph.Adj (a, b) (a', b) := by
            rw [Matrix.supportDigraph_adj]
            exact samaniegoCoupling_step_up_pos hSb hθpos hab
          by_cases heq : a' = b
          · exact ⟨(a', b), by simp [J, heq], Relation.ReflTransGen.single hadj⟩
          · have hlt : a'.val < b.val := by
              have hne : a'.val ≠ b.val := Fin.val_ne_of_ne heq
              dsimp [a'] at hne ⊢; omega
            obtain ⟨w, hw, hrt⟩ := ih a' b hlt (by dsimp [a']; omega)
            exact ⟨w, hw, Relation.ReflTransGen.head hadj hrt⟩
    have hreach : ∀ z ∈ J, ∃ w ∉ J, Relation.ReflTransGen Q.supportDigraph.Adj z w := by
      rintro ⟨a, b⟩ hab
      have hne : a ≠ b := hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hreach_lt (b.val - a.val) a b hlt le_rfl
      · obtain ⟨w, hw, hrt⟩ := hreach_lt (a.val - b.val) b a hgt le_rfl
        have hswap_rt : ∀ {u v : Fin S_b × Fin S_b},
            Relation.ReflTransGen Q.supportDigraph.Adj u v →
              Relation.ReflTransGen Q.supportDigraph.Adj (u.2, u.1) (v.2, v.1) := by
          intro u v huv
          induction huv with
          | refl => exact .refl
          | tail _ hbc ih =>
            refine ih.tail ?_
            rw [Matrix.supportDigraph_adj] at hbc ⊢
            dsimp only [Q] at hbc ⊢
            rwa [samaniegoCoupling_swap']
        exact ⟨(w.2, w.1), by simpa [J, ne_comm] using hw, hswap_rt hrt⟩
    have hsub_stoch : Q.IsRowSubstochastic := ⟨hQs.nonneg, fun i ↦ (hQs.row_sum i).le⟩
    have hρ : Matrix.perronRoot (Matrix.submatrixClass Q J) < 1 :=
      Matrix.perronRoot_submatrixClass_lt_one_of_forall_reaches_compl hsub_stoch J hreach
    have hhas := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
    have hsumm_w : ∀ w : J,
        Summable fun t : ℕ ↦ ((Matrix.submatrixClass Q J) ^ t) ⟨(x, y), hxy⟩ w := fun w ↦
      (Pi.hasSum.mp (Pi.hasSum.mp hhas ⟨(x, y), hxy⟩) w).summable
    have hsumm_sum :
        Summable fun t : ℕ ↦ ∑ w : J, ((Matrix.submatrixClass Q J) ^ t) ⟨(x, y), hxy⟩ w :=
      summable_sum fun w _ ↦ hsumm_w w
    refine hsumm_sum.congr fun t ↦ ?_
    rw [nonCoalesceProb_def]
    have hsum_eq :
        ∑ w : J, ((Matrix.submatrixClass Q J) ^ t) ⟨(x, y), hxy⟩ w =
          ∑ w ∈ (Finset.univ : Finset J).map ⟨Subtype.val, Subtype.coe_injective⟩,
            if w.1 = w.2 then 0 else (Q ^ t) (x, y) w := by
      rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      have hne : w.1.1 ≠ w.1.2 := w.2
      simp only [Function.Embedding.coeFn_mk, hne, ↓reduceIte]
      exact hpow_sub t ⟨(x, y), hxy⟩ w
    rw [hsum_eq]
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw ↦ ?_
    have hwJ : w ∉ J := fun h ↦ hw (Finset.mem_map.mpr ⟨⟨w, h⟩, Finset.mem_univ _, rfl⟩)
    have hweq : w.1 = w.2 := by simpa [J] using hwJ
    simp [hweq]

private lemma epochBiasCoupling_pow_eq (S_b : ℕ) (q θ : ℝ) (t : ℕ) :
    epochBiasCoupling S_b q θ ^ t =
      ∑ j ∈ Finset.range (t + 1),
        ((t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j)) • (samaniegoCoupling S_b θ ^ j) := by
  let Q := samaniegoCoupling S_b θ
  have hcomm : Commute (q • Q)
      ((1 - q) • (1 : Matrix (Fin S_b × Fin S_b) (Fin S_b × Fin S_b) ℝ)) :=
    ((Commute.one_right Q).smul_left q).smul_right (1 - q)
  rw [epochBiasCoupling_def, hcomm.add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_pow, smul_pow, one_pow, smul_mul_smul_comm, mul_one, ← nsmul_one, mul_smul_comm,
    mul_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  congr 1
  ring

private lemma nonCoalesceProb_epochBiasCoupling_eq (S_b : ℕ) (q θ : ℝ) (x y : Fin S_b) (t : ℕ) :
    nonCoalesceProb (epochBiasCoupling S_b q θ) x y t =
      ∑ j ∈ Finset.range (t + 1),
        ((t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j)) *
          nonCoalesceProb (samaniegoCoupling S_b θ) x y j := by
  rw [nonCoalesceProb_def, epochBiasCoupling_pow_eq]
  have hterm : ∀ z : Fin S_b × Fin S_b,
      (if z.1 = z.2 then 0 else
        (∑ j ∈ Finset.range (t + 1),
          ((t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j)) •
            (samaniegoCoupling S_b θ ^ j)) (x, y) z) =
        ∑ j ∈ Finset.range (t + 1),
          ((t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j)) *
            (if z.1 = z.2 then 0 else (samaniegoCoupling S_b θ ^ j) (x, y) z) := fun z ↦ by
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nonCoalesceProb_def, Finset.mul_sum]

private def lazyBinomWeightSum (q : ℝ) (N j : ℕ) : ℝ :=
  ∑ t ∈ Finset.range N, if j ≤ t then (t.choose j : ℝ) * q ^ (j + 1) * (1 - q) ^ (t - j) else 0

private lemma lazyBinomWeightSum_nonneg {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N j : ℕ) :
    0 ≤ lazyBinomWeightSum q N j := by
  refine Finset.sum_nonneg fun t _ ↦ ?_
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  split_ifs <;> positivity

private lemma lazyBinomWeightSum_zero (q : ℝ) (N : ℕ) :
    lazyBinomWeightSum q N 0 = 1 - (1 - q) ^ N := by
  induction N with
  | zero => simp [lazyBinomWeightSum]
  | succ N ih =>
    rw [lazyBinomWeightSum, Finset.sum_range_succ, ← lazyBinomWeightSum, ih]
    simp only [Nat.zero_le, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero, pow_succ]
    ring

private lemma lazyBinomWeightSum_succ_succ (q : ℝ) (N j : ℕ) :
    lazyBinomWeightSum q (N + 1) (j + 1) =
      q * lazyBinomWeightSum q N j + (1 - q) * lazyBinomWeightSum q N (j + 1) := by
  rw [lazyBinomWeightSum, Finset.sum_range_succ']
  have h0 : ¬ (j + 1 ≤ 0) := by omega
  simp only [h0, ↓reduceIte, add_zero]
  rw [lazyBinomWeightSum, lazyBinomWeightSum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases h1 : j ≤ t
  · by_cases h2 : j + 1 ≤ t
    · have h1' : j + 1 ≤ t + 1 := by omega
      simp only [h1', h1, h2, ↓reduceIte]
      rw [Nat.choose_succ_succ t j, Nat.cast_add]
      have hexp1 : t + 1 - (j + 1) = t - j := by omega
      have hexp2 : t - j = (t - (j + 1)) + 1 := by omega
      rw [hexp1, hexp2, pow_succ', pow_succ']
      ring
    · have htj : t = j := by omega
      subst htj
      simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte, Nat.choose_self, Nat.cast_one,
        Nat.sub_self, pow_zero, mul_zero, add_zero]
      rw [pow_succ']
      ring
  · have h1' : ¬ (j + 1 ≤ t + 1) := by omega
    have h2 : ¬ (j + 1 ≤ t) := by omega
    simp [h1', h1, h2]

private lemma lazyBinomWeightSum_le_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (N j : ℕ) :
    lazyBinomWeightSum q N j ≤ 1 := by
  induction N generalizing j with
  | zero => simp [lazyBinomWeightSum]
  | succ N ih =>
    cases j with
    | zero =>
      rw [lazyBinomWeightSum_zero]
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      linarith [pow_nonneg h1q (N + 1)]
    | succ j =>
      rw [lazyBinomWeightSum_succ_succ]
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      have h1 : q * lazyBinomWeightSum q N j ≤ q * 1 := mul_le_mul_of_nonneg_left (ih j) hq0
      have h2 : (1 - q) * lazyBinomWeightSum q N (j + 1) ≤ (1 - q) * 1 :=
        mul_le_mul_of_nonneg_left (ih (j + 1)) h1q
      linarith

private lemma partial_sum_nonCoalesceProb_epochBiasCoupling_le {S_b : ℕ} (hSb : 2 ≤ S_b)
    {q θ : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (x y : Fin S_b) (N : ℕ) :
    ∑ t ∈ Finset.range N, nonCoalesceProb (epochBiasCoupling S_b q θ) x y t ≤
      q⁻¹ * expectedCoalescence (samaniegoCoupling S_b θ) x y := by
  let Q := samaniegoCoupling S_b θ
  let Q_lazy := epochBiasCoupling S_b q θ
  have hQ : IsStochasticMatrix Q :=
    ((isMarkovCoupling_iff _ _).mp (samaniegoCoupling_isMarkovCoupling hSb hθ0 hθ1)).1
  have hSummQ := summable_nonCoalesceProb_samaniegoCoupling hSb hθ0 hθ1 x y
  have hexpand : ∀ t ∈ Finset.range N,
      nonCoalesceProb Q_lazy x y t =
        ∑ j ∈ Finset.range N,
          (if j ≤ t then (t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j) else 0) *
            nonCoalesceProb Q x y j := fun t ht ↦ by
    dsimp only [Q_lazy, Q]
    rw [nonCoalesceProb_epochBiasCoupling_eq]
    have ht1 : t + 1 ≤ N := Finset.mem_range.mp ht
    rw [← Finset.sum_subset (Finset.range_mono ht1) (fun j _ hj ↦ by
      rw [Finset.mem_range, not_lt] at hj
      have hnj : ¬ (j ≤ t) := by omega
      simp [hnj])]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp [hj_le]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hcoeff : ∀ j ∈ Finset.range N,
      (∑ t ∈ Finset.range N,
        (if j ≤ t then (t.choose j : ℝ) * q ^ j * (1 - q) ^ (t - j) else 0) *
          nonCoalesceProb Q x y j) =
        (q⁻¹ * lazyBinomWeightSum q N j) * nonCoalesceProb Q x y j := fun j _ ↦ by
    rw [← Finset.sum_mul, lazyBinomWeightSum, Finset.mul_sum]
    refine congrArg (· * nonCoalesceProb Q x y j) (Finset.sum_congr rfl fun t _ ↦ ?_)
    split_ifs with hjt
    · rw [pow_succ']; field_simp [hq0.ne']
    · simp
  rw [Finset.sum_congr rfl hcoeff]
  calc ∑ j ∈ Finset.range N, (q⁻¹ * lazyBinomWeightSum q N j) * nonCoalesceProb Q x y j
      ≤ ∑ j ∈ Finset.range N, q⁻¹ * nonCoalesceProb Q x y j := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hw := lazyBinomWeightSum_le_one hq0.le hq1 N j
        have hnc0 := nonCoalesceProb_nonneg hQ x y j
        have hle : q⁻¹ * lazyBinomWeightSum q N j ≤ q⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hq0.le)
        nlinarith
    _ = q⁻¹ * ∑ j ∈ Finset.range N, nonCoalesceProb Q x y j := by rw [← Finset.mul_sum]
    _ ≤ q⁻¹ * expectedCoalescence Q x y := by
        rw [expectedCoalescence_def]
        exact mul_le_mul_of_nonneg_left
          (hSummQ.sum_le_tsum _ fun j _ ↦ nonCoalesceProb_nonneg hQ x y j)
          (inv_nonneg.mpr hq0.le)

/-- For `2 ≤ S_b`, `0 < q ≤ 1`, and `0 ≤ θ ≤ 1`, the non-coalescence probabilities of
`epochBiasCoupling S_b q θ` are summable. -/
theorem summable_nonCoalesceProb_epochBiasCoupling {S_b : ℕ} (hSb : 2 ≤ S_b) {q θ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x y : Fin S_b) :
    Summable (nonCoalesceProb (epochBiasCoupling S_b q θ) x y) := by
  have hQl : IsStochasticMatrix (epochBiasCoupling S_b q θ) :=
    ((isMarkovCoupling_iff _ _).mp (epochBiasCoupling_isMarkovCoupling hSb hq0.le hq1 hθ0 hθ1)).1
  exact summable_of_sum_range_le (fun t ↦ nonCoalesceProb_nonneg hQl x y t)
    (partial_sum_nonCoalesceProb_epochBiasCoupling_le hSb hq0 hq1 hθ0 hθ1 x y)

private lemma mul_harmonic_pred_le_mul_logb_two' {S : ℕ} (hS : 2 ≤ S) :
    ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ) ≤ (S : ℝ) * Real.logb 2 S := by
  have hlogb_ge_of_pow {a b : ℕ} (hb : 1 ≤ b) (hab : 2 ^ a ≤ S ^ b) :
      (a : ℝ) / (b : ℝ) ≤ Real.logb 2 S := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [Real.logb, le_div_iff₀ hlog2, div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hb)]
    have hpow : (2 : ℝ) ^ a ≤ (S : ℝ) ^ b := by exact_mod_cast hab
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Real.log_pow, mul_comm (b : ℝ)] at h1
  by_cases hS10 : 10 ≤ S
  · have hhar : (harmonic (S - 1) : ℝ) ≤ 1 + Real.log (S - 1) := by
      have h := harmonic_le_one_add_log (S - 1)
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at h
    have hlogS : 2.302 < Real.log S := by
      have h10 : Real.log 10 ≤ Real.log S :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hS10)
      linarith [Real.log_two_gt_d9, Real.log_five_gt_d9, Real.log_ten_eq]
    have hm1_pos : (0 : ℝ) < (S : ℝ) - 1 := by
      have : (10 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS10
      linarith
    have hlog_mono : Real.log (S - 1) ≤ Real.log S := Real.log_le_log hm1_pos (by linarith)
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_lt := Real.log_two_lt_d9
    have hlog_div : 1 + Real.log (S - 1) ≤ Real.logb 2 S := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      nlinarith
    have hS1 : ((S - 1 : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast Nat.sub_le S 1
    have hpos : 0 ≤ 1 + Real.log (S - 1) := by
      have hm1_one : (1 : ℝ) ≤ (S : ℝ) - 1 := by
        have : (10 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hS10
        linarith
      linarith [Real.log_nonneg hm1_one]
    calc ((S - 1 : ℕ) : ℝ) * (harmonic (S - 1) : ℝ)
        ≤ ((S - 1 : ℕ) : ℝ) * (1 + Real.log (S - 1)) :=
          mul_le_mul_of_nonneg_left hhar (Nat.cast_nonneg _)
      _ ≤ (S : ℝ) * Real.logb 2 S := mul_le_mul hS1 hlog_div hpos (Nat.cast_nonneg _)
  · interval_cases S
    · have := hlogb_ge_of_pow (a := 1) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢
    · have := hlogb_ge_of_pow (a := 1) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 2) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 2) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 2) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 5) (b := 2) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 3) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith
    · have := hlogb_ge_of_pow (a := 3) (b := 1) (by omega) (by norm_num)
      norm_num [harmonic_succ] at this ⊢; linarith

/-- Expected coalescence time bound for `epochBiasCoupling S_b q θ`:
`expectedCoalescence (epochBiasCoupling S_b q θ) x y ≤ q⁻¹ * (S_b * log₂ S_b)`. -/
theorem expectedCoalescence_epochBiasCoupling_le {S_b : ℕ} (hSb : 2 ≤ S_b) {q θ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (x y : Fin S_b) :
    expectedCoalescence (epochBiasCoupling S_b q θ) x y ≤ q⁻¹ * ((S_b : ℝ) * Real.logb 2 S_b) := by
  have hSummL := summable_nonCoalesceProb_epochBiasCoupling hSb hq0 hq1 hθ0 hθ1 x y
  have hts : expectedCoalescence (epochBiasCoupling S_b q θ) x y ≤
      q⁻¹ * expectedCoalescence (samaniegoCoupling S_b θ) x y := by
    rw [expectedCoalescence_def]
    exact hSummL.tsum_le_of_sum_range_le
      (partial_sum_nonCoalesceProb_epochBiasCoupling_le hSb hq0 hq1 hθ0 hθ1 x y)
  have hQle := expectedCoalescence_samaniegoCoupling_le hSb hθ0 hθ1 x y
  have hhar := mul_harmonic_pred_le_mul_logb_two' hSb
  exact hts.trans (mul_le_mul_of_nonneg_left (hQle.trans hhar) (inv_nonneg.mpr hq0.le))

/-- Mixing time (`1/4`) upper bound for `epochBiasMatrix S_b q θ`: `t_mix ≤ (4 / q) S_b log₂ S_b`.
-/
theorem epochBiasMatrix_mixingTime_quarter_le {S_b : ℕ} (hSb : 2 ≤ S_b) {q θ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) (1 / 4 : ℝ) : ℝ) ≤
      4 / q * (S_b : ℝ) * Real.logb 2 S_b := by
  have hPQ := epochBiasCoupling_isMarkovCoupling hSb hq0.le hq1 hθ0 hθ1
  have hQc := epochBiasCoupling_isCoalescentCoupling S_b q θ
  have hπ := samaniegoStationary_isStationaryMeasure_epochBiasMatrix hSb q hθ0 hθ1
  have hπp := samaniegoStationary_isProbDist (by omega : 1 ≤ S_b) hθ0 hθ1
  have hSumm : ∀ x y : Fin S_b, Summable (nonCoalesceProb (epochBiasCoupling S_b q θ) x y) :=
    summable_nonCoalesceProb_epochBiasCoupling hSb hq0 hq1 hθ0 hθ1
  have hB : ∀ x y : Fin S_b,
      expectedCoalescence (epochBiasCoupling S_b q θ) x y ≤ q⁻¹ * ((S_b : ℝ) * Real.logb 2 S_b) :=
    expectedCoalescence_epochBiasCoupling_le hSb hq0 hq1 hθ0 hθ1
  have hmix := mixingTime_quarter_le_four_mul_of_coalescent hPQ hQc hπ hπp hSumm hB
  refine hmix.trans_eq ?_
  ring

/-- When `1 / 2 < q ≤ 1`, the `1/4`-mixing time of `epochBiasMatrix S_b q θ` is at most
`8 * S_b * log₂ S_b`. -/
theorem epochBiasMatrix_mixingTime_quarter_le_of_half_lt {S_b : ℕ} (hSb : 2 ≤ S_b) {q θ : ℝ}
    (hq0 : 1 / 2 < q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    ((epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) (1 / 4 : ℝ) : ℝ) ≤
      8 * (S_b : ℝ) * Real.logb 2 S_b := by
  have h1 := epochBiasMatrix_mixingTime_quarter_le hSb (by linarith : 0 < q) hq1 hθ0 hθ1
  have hqinv : 4 / q ≤ 8 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hlog : 0 ≤ (S_b : ℝ) * Real.logb 2 S_b := by
    have hlog2 : 0 ≤ Real.logb 2 S_b :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ S_b))
    positivity
  calc ((epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) (1 / 4 : ℝ) : ℝ)
      ≤ 4 / q * ((S_b : ℝ) * Real.logb 2 S_b) := by linarith
    _ ≤ 8 * ((S_b : ℝ) * Real.logb 2 S_b) := mul_le_mul_of_nonneg_right hqinv hlog
    _ = 8 * (S_b : ℝ) * Real.logb 2 S_b := by ring

/-- Quantitative `δ`-mixing time bound (`eq:del_mix_upper`) for `epochBiasMatrix S_b q θ` when
`2 ≤ S_b`, `1 / 2 < q ≤ 1`, `0 ≤ θ ≤ 1`, and `0 < δ`. -/
theorem epochBiasMatrix_mixingTime_le {S_b : ℕ} (hSb : 2 ≤ S_b) {q θ δ : ℝ}
    (hq0 : 1 / 2 < q) (hq1 : q ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hδ : 0 < δ) :
    (epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) δ ≤
      Nat.ceil (Real.logb 2 (1 / δ)) * Nat.floor (8 * (S_b : ℝ) * Real.logb 2 S_b) ∧
    ((epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) δ : ℝ) ≤
      (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) * (8 * (S_b : ℝ) * Real.logb 2 S_b) := by
  have hP := epochBiasMatrix_isStochasticMatrix hSb (by linarith : 0 ≤ q) hq1 hθ0 hθ1
  have hPQ := epochBiasCoupling_isMarkovCoupling hSb (by linarith : 0 ≤ q) hq1 hθ0 hθ1
  have hπ := samaniegoStationary_isStationaryMeasure_epochBiasMatrix hSb q hθ0 hθ1
  have hπp := samaniegoStationary_isProbDist (by omega : 1 ≤ S_b) hθ0 hθ1
  have hSumm : ∀ x y : Fin S_b, Summable (nonCoalesceProb (epochBiasCoupling S_b q θ) x y) :=
    summable_nonCoalesceProb_epochBiasCoupling hSb (by linarith : 0 < q) hq1 hθ0 hθ1
  obtain ⟨t₀, ht₀⟩ := exists_maxTvDist_le_of_coalescent hPQ hπ hπp hSumm
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hmax : (epochBiasMatrix S_b q θ).maxTvDist (samaniegoStationary S_b θ)
      ((epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) (1 / 4 : ℝ)) ≤ 1 / 4 :=
    Matrix.maxTvDist_mixingTime_le ⟨t₀, ht₀⟩
  have hamp := mixingTime_le_ceil_logb_mul_mixingTime hP hπ hπp hδ hmax
  have hqtr := epochBiasMatrix_mixingTime_quarter_le_of_half_lt hSb hq0 hq1 hθ0 hθ1
  have hfloor : (epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) (1 / 4 : ℝ) ≤
      Nat.floor (8 * (S_b : ℝ) * Real.logb 2 S_b) :=
    Nat.le_floor hqtr
  have hnat : (epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) δ ≤
      Nat.ceil (Real.logb 2 (1 / δ)) * Nat.floor (8 * (S_b : ℝ) * Real.logb 2 S_b) :=
    hamp.trans (Nat.mul_le_mul_left _ hfloor)
  have hlog : 0 ≤ 8 * (S_b : ℝ) * Real.logb 2 S_b := by
    have hlog2 : 0 ≤ Real.logb 2 S_b :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ S_b))
    positivity
  have hreal :
      ((epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) δ : ℝ) ≤
        (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) * (8 * (S_b : ℝ) * Real.logb 2 S_b) := by
    calc ((epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) δ : ℝ)
        ≤ (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) *
            ((epochBiasMatrix S_b q θ).mixingTime (samaniegoStationary S_b θ) (1 / 4 : ℝ) : ℝ) := by
          exact_mod_cast hamp
      _ ≤ (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) * (8 * (S_b : ℝ) * Real.logb 2 S_b) :=
          mul_le_mul_of_nonneg_left hqtr (Nat.cast_nonneg _)
  exact ⟨hnat, hreal⟩

end LazyEpochMixing

/-! ### 3. Finite-Sample Epoch Error and Sample Complexity (`lem:total_run`, `lem:sample_comp`) -/

section SampleComplexity

/-- Positivity of the bias-machine state count `entBiasStates M β δ`. -/
lemma entBiasStates_pos (M : ℕ) (β δ : ℝ) : 0 < entBiasStates M β δ := by
  rw [entBiasStates_def]; exact Nat.succ_pos _

/-- Error probability of the bias register after `k` completed epochs of `entEstMachine`
initialized at `sb = 0`. -/
def epochBiasErrorProb (n : ℕ) (c β δ : ℝ) (p : PMF (Fin n)) (k : ℕ) (ε : ℝ) : ℝ := by
  classical
  exact
    let M := clockStates n c
    let S_b := entBiasStates M β δ
    let q := truncCounterProbLt M p
    let θ := cleanBiasParam M p
    ∑ sb : Fin S_b,
      if |clampedEntEstimate n M S_b sb - shannonEntropyBits p| > ε then
        ((epochBiasMatrix S_b q θ ^ k) ⟨0, entBiasStates_pos M β δ⟩ sb)
      else 0

lemma epochBiasErrorProb_def (n : ℕ) (c β δ : ℝ) (p : PMF (Fin n)) (k : ℕ) (ε : ℝ) :
    epochBiasErrorProb n c β δ p k ε =
      (by
        classical
        exact
          let M := clockStates n c
          let S_b := entBiasStates M β δ
          let q := truncCounterProbLt M p
          let θ := cleanBiasParam M p
          ∑ sb : Fin S_b,
            if |clampedEntEstimate n M S_b sb - shannonEntropyBits p| > ε then
              ((epochBiasMatrix S_b q θ ^ k) ⟨0, entBiasStates_pos M β δ⟩ sb)
            else 0) := by
  rfl

/-- Mixing + Chebyshev error bound: after `k ≥ t_δ^*` epochs, `epochBiasErrorProb ≤ 2 * δ`. -/
theorem epochBiasErrorProb_le_two_mul {n : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n) (hc : 1 < c)
    (hβ : 0 < β) (hδ : 0 < δ) (hε : (10 : ℝ) ^ (-5 : ℤ) + psiC c n + β ≤ ε)
    (p : PMF (Fin n)) {k : ℕ}
    (hk : (epochBiasMatrix (entBiasStates (clockStates n c) β δ)
        (truncCounterProbLt (clockStates n c) p) (cleanBiasParam (clockStates n c) p)).mixingTime
        (samaniegoStationary (entBiasStates (clockStates n c) β δ)
          (cleanBiasParam (clockStates n c) p)) δ ≤ k) :
    epochBiasErrorProb n c β δ p k ε ≤ 2 * δ := by
  classical
  set M := clockStates n c
  set S_b := entBiasStates M β δ
  set q := truncCounterProbLt M p
  set θ := cleanBiasParam M p
  have hc0 : 0 < c := by linarith
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc0
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
  have hSb_pos : 0 < S_b := entBiasStates_pos M β δ
  have hq_gt : 1 / 2 < q := truncCounterProbLt_gt_half hn hc p
  have hq_le1 : q ≤ 1 := (truncCounterProbLt_ge_one_sub_rpow hn hc p).2
  have ⟨hθ0, hθ1, _⟩ := lem_bias_mach hn hc p
  set P := epochBiasMatrix S_b q θ
  set π := samaniegoStationary S_b θ
  have hP : IsStochasticMatrix P :=
    epochBiasMatrix_isStochasticMatrix hSb2 (by linarith : 0 ≤ q) hq_le1 hθ0.le hθ1.le
  have hPQ := epochBiasCoupling_isMarkovCoupling hSb2 (by linarith : 0 ≤ q) hq_le1 hθ0.le hθ1.le
  have hπ : IsStationaryMeasure P π :=
    samaniegoStationary_isStationaryMeasure_epochBiasMatrix hSb2 q hθ0.le hθ1.le
  have hπp : IsProbDist π := samaniegoStationary_isProbDist (by omega : 1 ≤ S_b) hθ0.le hθ1.le
  have hSumm : ∀ x y : Fin S_b, Summable (nonCoalesceProb (epochBiasCoupling S_b q θ) x y) :=
    summable_nonCoalesceProb_epochBiasCoupling hSb2 (by linarith : 0 < q) hq_le1 hθ0.le hθ1.le
  obtain ⟨tδ, htδ⟩ := exists_maxTvDist_le_of_coalescent hPQ hπ hπp hSumm hδ
  have hmix : P.maxTvDist π (P.mixingTime π δ) ≤ δ := Matrix.maxTvDist_mixingTime_le ⟨tδ, htδ⟩
  have hk_tv : P.maxTvDist π k ≤ δ :=
    ((Matrix.maxTvDist_antitone hP hπ) hk).trans hmix
  have hrow_tv : tvDistVec ((P ^ k) ⟨0, hSb_pos⟩) π ≤ δ := by
    have hrow : (P ^ k) ⟨0, hSb_pos⟩ =
        Pi.single (⟨0, hSb_pos⟩ : Fin S_b) (1 : ℝ) ᵥ* P ^ k := by
      ext j; simp [Matrix.vecMul, dotProduct, Pi.single_apply]
    rw [hrow]
    exact (tvDistVec_vecMul_pow_le_maxTvDist P π k (isProbDist_pi_single _)).trans hk_tv
  let bad : Finset (Fin S_b) :=
    Finset.univ.filter (fun sb ↦ |clampedEntEstimate n M S_b sb - shannonEntropyBits p| > ε)
  have hsum_eq : ∑ sb : Fin S_b, (P ^ k) ⟨0, hSb_pos⟩ sb = ∑ sb : Fin S_b, π sb := by
    rw [(hP.pow k).row_sum ⟨0, hSb_pos⟩, hπp.sum_eq_one]
  have hdiff_le :
      ∑ sb ∈ bad, ((P ^ k) ⟨0, hSb_pos⟩ sb - π sb) ≤ δ := by
    have habs := abs_sum_sub_le_tvDistVec hsum_eq bad
    exact (le_abs_self _).trans (habs.trans hrow_tv)
  have hstat_le : ∑ sb ∈ bad, π sb ≤ δ := by
    have hst := entStationary_bias_errProb_le hn hc hβ hδ hε p
    rwa [← Finset.sum_filter] at hst
  rw [epochBiasErrorProb_def]
  have hrew : (∑ sb : Fin S_b,
      if |clampedEntEstimate n M S_b sb - shannonEntropyBits p| > ε then
        ((P ^ k) ⟨0, hSb_pos⟩ sb) else 0) =
      ∑ sb ∈ bad, (P ^ k) ⟨0, hSb_pos⟩ sb := by
    rw [Finset.sum_filter]
  rw [hrew]
  have hadd : ∑ sb ∈ bad, (P ^ k) ⟨0, hSb_pos⟩ sb =
      ∑ sb ∈ bad, π sb + ∑ sb ∈ bad, ((P ^ k) ⟨0, hSb_pos⟩ sb - π sb) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun sb _ ↦ by ring
  linarith

/-- Explicit number of completed epochs `k` exceeding the `δ`-mixing time of `epochBiasMatrix`. -/
def entSampleEpochs (n : ℕ) (c β δ : ℝ) : ℕ :=
  let S_b := entBiasStates (clockStates n c) β δ
  max 1 (Nat.ceil (Real.logb 2 (1 / δ)) * Nat.floor (8 * (S_b : ℝ) * Real.logb 2 S_b))

lemma entSampleEpochs_def (n : ℕ) (c β δ : ℝ) :
    entSampleEpochs n c β δ =
      max 1 (Nat.ceil (Real.logb 2 (1 / δ)) *
        Nat.floor (8 * (entBiasStates (clockStates n c) β δ : ℝ) *
          Real.logb 2 (entBiasStates (clockStates n c) β δ))) := by
  rfl

lemma entSampleEpochs_pos (n : ℕ) (c β δ : ℝ) : 1 ≤ entSampleEpochs n c β δ :=
  le_max_left _ _

/-- Per-epoch sample budget `⌈4 n^c ln(5 k / δ)⌉` used in `lem:total_run` and `lem:sample_comp`. -/
def entEpochTimeout (n : ℕ) (c β δ : ℝ) : ℕ :=
  Nat.ceil (4 * (n : ℝ) ^ c * Real.log (5 * (entSampleEpochs n c β δ : ℝ) / δ))

lemma entEpochTimeout_def (n : ℕ) (c β δ : ℝ) :
    entEpochTimeout n c β δ =
      Nat.ceil (4 * (n : ℝ) ^ c * Real.log (5 * (entSampleEpochs n c β δ : ℝ) / δ)) := by
  rfl

/-- Total sample complexity `L = k · m` of `lem:sample_comp`. -/
def entSampleComplexity (n : ℕ) (c β δ : ℝ) : ℕ :=
  entSampleEpochs n c β δ * entEpochTimeout n c β δ

lemma entSampleComplexity_def (n : ℕ) (c β δ : ℝ) :
    entSampleComplexity n c β δ = entSampleEpochs n c β δ * entEpochTimeout n c β δ := by
  rfl

/-- Lemma `lem:total_run` instantiated at `k = entSampleEpochs n c β δ` and
`L = entSampleComplexity n c β δ`: `Pr(∑_{i=1}^k N_i > L) ≤ δ`. -/
theorem lem_total_run {n : ℕ} {c β δ : ℝ} (hn : 2 ≤ n) (hc : 1 < c) (hδ : 0 < δ) :
    ∑' s : ℕ, (if (entSampleComplexity n c β δ : ℝ) < (s : ℝ) then
        (clockSumDist (clockStates n c) (entSampleEpochs n c β δ) s).toReal else 0) ≤ δ := by
  have hk : 1 ≤ entSampleEpochs n c β δ := entSampleEpochs_pos n c β δ
  have hm : 4 * (n : ℝ) ^ c * Real.log (5 * (entSampleEpochs n c β δ : ℝ) / δ) ≤
      (entEpochTimeout n c β δ : ℝ) :=
    Nat.le_ceil _
  have h := prob_sum_clockTime_gt hn hc hk hδ hm
  rwa [entSampleComplexity_def, Nat.cast_mul]

/-- Explicit upper bound on `entSampleComplexity n c β δ` in terms of `n, c, β, δ`
(`lem:sample_comp`, `thm:upper_bound`). -/
theorem entSampleComplexity_le {n : ℕ} {c β δ : ℝ} (hn : 2 ≤ n) (hc : 0 < c) (hβ : 0 < β)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let B_bd := 4 * (c * Real.logb 2 n + 2) ^ 2 / (β ^ 2 * δ) + 2
    let K_bd := max 1 ((Real.logb 2 (1 / δ) + 1) * (8 * B_bd * Real.logb 2 B_bd))
    (entSampleEpochs n c β δ : ℝ) ≤ K_bd ∧
      (entSampleComplexity n c β δ : ℝ) ≤
        K_bd * (4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1) := by
  set M := clockStates n c
  set S_b := entBiasStates M β δ
  have hM2 : 2 ≤ M := clockStates_ge_two hn hc
  have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ0
  have hM_le : (M : ℝ) ≤ c * Real.logb 2 n + 2 := clockStates_le_logb_add_two hn hc
  have hlogn_nn : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ n))
  have hM_nn : 0 ≤ (M : ℝ) := Nat.cast_nonneg M
  set B_bd : ℝ := 4 * (c * Real.logb 2 n + 2) ^ 2 / (β ^ 2 * δ) + 2
  have hSb_le : (S_b : ℝ) ≤ B_bd := by
    have h1 := entBiasStates_le M (β := β) hδ0.le
    have h2 : 4 * (M : ℝ) ^ 2 / (β ^ 2 * δ) + 2 ≤ B_bd := by
      dsimp [B_bd]; gcongr
    exact h1.trans h2
  have hSb_pos : (0 : ℝ) < (S_b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlogSb_le : Real.logb 2 S_b ≤ Real.logb 2 B_bd :=
    Real.logb_le_logb_of_le one_lt_two hSb_pos hSb_le
  have hlogSb_nn : 0 ≤ Real.logb 2 S_b :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (by omega : 1 ≤ S_b))
  have hB_ge2 : 2 ≤ B_bd := by
    have h1 : 0 ≤ 4 * (c * Real.logb 2 n + 2) ^ 2 / (β ^ 2 * δ) := by positivity
    dsimp [B_bd]; linarith
  have hlogB_nn : 0 ≤ Real.logb 2 B_bd := Real.logb_nonneg one_lt_two (by linarith)
  have hlogδ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg one_lt_two ((one_le_div hδ0).mpr hδ1)
  have hceil_le : (Nat.ceil (Real.logb 2 (1 / δ)) : ℝ) ≤ Real.logb 2 (1 / δ) + 1 :=
    (Nat.ceil_lt_add_one hlogδ_nn).le
  have hfloor_le : (Nat.floor (8 * (S_b : ℝ) * Real.logb 2 S_b) : ℝ) ≤
      8 * B_bd * Real.logb 2 B_bd := by
    have h1 : (Nat.floor (8 * (S_b : ℝ) * Real.logb 2 S_b) : ℝ) ≤ 8 * (S_b : ℝ) * Real.logb 2 S_b :=
      Nat.floor_le (by positivity)
    have h2 : 8 * (S_b : ℝ) * Real.logb 2 S_b ≤ 8 * B_bd * Real.logb 2 B_bd := by gcongr
    exact h1.trans h2
  set K_bd : ℝ := max 1 ((Real.logb 2 (1 / δ) + 1) * (8 * B_bd * Real.logb 2 B_bd))
  have hK_le : (entSampleEpochs n c β δ : ℝ) ≤ K_bd := by
    rw [entSampleEpochs_def, Nat.cast_max, Nat.cast_one, Nat.cast_mul]
    exact max_le (le_max_left _ _) ((mul_le_mul hceil_le hfloor_le (Nat.cast_nonneg _)
      (by positivity)).trans (le_max_right _ _))
  have hK_ge1 : 1 ≤ K_bd := le_max_left _ _
  have hlog_arg : 1 ≤ 5 * (entSampleEpochs n c β δ : ℝ) / δ := by
    rw [one_le_div hδ0]
    have hk1 : (1 : ℝ) ≤ (entSampleEpochs n c β δ : ℝ) :=
      by exact_mod_cast entSampleEpochs_pos n c β δ
    linarith
  have hm_nn : 0 ≤ 4 * (n : ℝ) ^ c * Real.log (5 * (entSampleEpochs n c β δ : ℝ) / δ) :=
    mul_nonneg (by positivity) (Real.log_nonneg hlog_arg)
  have hm_le : (entEpochTimeout n c β δ : ℝ) ≤ 4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1 := by
    have h1 : (entEpochTimeout n c β δ : ℝ) ≤
        4 * (n : ℝ) ^ c * Real.log (5 * (entSampleEpochs n c β δ : ℝ) / δ) + 1 := by
      rw [entEpochTimeout_def]; exact (Nat.ceil_lt_add_one hm_nn).le
    have hk_pos : 0 < 5 * (entSampleEpochs n c β δ : ℝ) / δ := by
      have hk1 : (1 : ℝ) ≤ (entSampleEpochs n c β δ : ℝ) :=
        by exact_mod_cast entSampleEpochs_pos n c β δ
      positivity
    have hlog_mono : Real.log (5 * (entSampleEpochs n c β δ : ℝ) / δ) ≤
        Real.log (5 * K_bd / δ) :=
      Real.log_le_log hk_pos (by gcongr)
    have h2 : 4 * (n : ℝ) ^ c * Real.log (5 * (entSampleEpochs n c β δ : ℝ) / δ) + 1 ≤
        4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1 := by
      gcongr
    exact h1.trans h2
  refine ⟨hK_le, ?_⟩
  rw [entSampleComplexity_def, Nat.cast_mul]
  exact mul_le_mul hK_le hm_le (Nat.cast_nonneg _) (by linarith)

/-- Full-chain mixing time domination: `entSampleComplexity n c β δ` is at least the full-chain
`δ`-mixing time of `entEstMachine` (`EntropyFullMixing.entEstMachine_mixingTime_le`). -/
theorem entEstMachine_mixingTime_le_entSampleComplexity {n : ℕ} (hn : 2 ≤ n)
    {c β δ : ℝ} (hc : 1 < c) (hβ : 0 < β) (hδ : 0 < δ) (p : PMF (Fin n)) :
    ((entEstMachine hn (by linarith : 0 < c) hβ hδ).transMatrix p).mixingTime
        (entStationary hn (by linarith : 0 < c) hβ hδ p) δ ≤
      entSampleComplexity n c β δ := by
  have hc0 : 0 < c := by linarith
  have hmix := entEstMachine_mixingTime_le hn hc hβ hδ p
  by_cases hδ1 : 1 ≤ δ
  · have hdiv1 : 1 / δ ≤ 1 := (div_le_one hδ).mpr hδ1
    have hlog_nonpos : Real.logb 2 (1 / δ) ≤ 0 :=
      Real.logb_nonpos one_lt_two (by positivity) hdiv1
    have hceil0 : Nat.ceil (Real.logb 2 (1 / δ)) = 0 := Nat.ceil_eq_zero.mpr hlog_nonpos
    rw [hceil0, zero_mul] at hmix
    exact hmix.trans (Nat.zero_le _)
  · replace hδ1 : δ < 1 := lt_of_not_ge hδ1
    set M := clockStates n c
    set S_b := entBiasStates M β δ
    have hM2 : 2 ≤ M := clockStates_ge_two hn hc0
    have hSb2 : 2 ≤ S_b := entBiasStates_ge_two (by omega : 1 ≤ M) hβ hδ
    have hSb_ge2 : (2 : ℝ) ≤ (S_b : ℝ) := by exact_mod_cast hSb2
    have hlogSb_ge1 : 1 ≤ Real.logb 2 (S_b : ℝ) := by
      rw [← Real.logb_self_eq_one one_lt_two]
      exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hSb_ge2
    have hSlog_ge2 : (2 : ℝ) ≤ (S_b : ℝ) * Real.logb 2 S_b := by nlinarith
    set F : ℕ := Nat.floor (8 * (S_b : ℝ) * Real.logb 2 S_b)
    have hF16 : 16 ≤ F := Nat.le_floor (by push_cast; nlinarith)
    have hF_ge : (15 / 2 : ℝ) * (S_b : ℝ) * Real.logb 2 S_b ≤ (F : ℝ) := by
      have hlt : 8 * (S_b : ℝ) * Real.logb 2 S_b < (F : ℝ) + 1 :=
        Nat.lt_floor_add_one (8 * (S_b : ℝ) * Real.logb 2 S_b)
      nlinarith
    have hlogδ_pos : 0 < Real.logb 2 (1 / δ) :=
      Real.logb_pos one_lt_two ((one_lt_div hδ).mpr hδ1)
    have hceil_pos : 1 ≤ Nat.ceil (Real.logb 2 (1 / δ)) := Nat.ceil_pos.mpr hlogδ_pos
    set k : ℕ := entSampleEpochs n c β δ
    have hk_ge_prod : Nat.ceil (Real.logb 2 (1 / δ)) * F ≤ k := by
      rw [show k = entSampleEpochs n c β δ from rfl, entSampleEpochs_def]
      exact le_max_right _ _
    have hk16 : 16 ≤ k := by
      calc 16 = 1 * 16 := (one_mul 16).symm
        _ ≤ Nat.ceil (Real.logb 2 (1 / δ)) * F := Nat.mul_le_mul hceil_pos hF16
        _ ≤ k := hk_ge_prod
    have harg_gt64 : (64 : ℝ) < 5 * (k : ℝ) / δ := by
      have hk_real : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
      rw [lt_div_iff₀ hδ]
      nlinarith
    have hlog_gt4 : 4 < Real.log (5 * (k : ℝ) / δ) := by
      have hlog64 : Real.log ((2 : ℝ) ^ 6) < Real.log (5 * (k : ℝ) / δ) :=
        Real.log_lt_log (by norm_num) (by norm_num; exact harg_gt64)
      rw [Real.log_pow] at hlog64
      have hln2 := Real.log_two_gt_d9
      linarith
    have hnc_nn : 0 ≤ (n : ℝ) ^ c := by positivity
    have hm_ge : 16 * (n : ℝ) ^ c ≤ (entEpochTimeout n c β δ : ℝ) := by
      rw [entEpochTimeout_def]
      have h1 : 16 * (n : ℝ) ^ c ≤ 4 * (n : ℝ) ^ c * Real.log (5 * (k : ℝ) / δ) := by
        nlinarith
      exact h1.trans (Nat.le_ceil _)
    have hfloor_le_prod :
        Nat.floor (80 * (n : ℝ) ^ c * (S_b : ℝ) * Real.logb 2 S_b) ≤
          F * entEpochTimeout n c β δ := by
      have hreal :
          (Nat.floor (80 * (n : ℝ) ^ c * (S_b : ℝ) * Real.logb 2 S_b) : ℝ) ≤
            ((F * entEpochTimeout n c β δ : ℕ) : ℝ) := by
        have hfl : (Nat.floor (80 * (n : ℝ) ^ c * (S_b : ℝ) * Real.logb 2 S_b) : ℝ) ≤
            80 * (n : ℝ) ^ c * (S_b : ℝ) * Real.logb 2 S_b := Nat.floor_le (by positivity)
        have h80 : 80 * (n : ℝ) ^ c * (S_b : ℝ) * Real.logb 2 S_b ≤
            ((15 / 2 : ℝ) * (S_b : ℝ) * Real.logb 2 S_b) * (16 * (n : ℝ) ^ c) := by
          have hnonneg : 0 ≤ (n : ℝ) ^ c * (S_b : ℝ) * Real.logb 2 S_b := by positivity
          nlinarith
        have hmul : ((15 / 2 : ℝ) * (S_b : ℝ) * Real.logb 2 S_b) * (16 * (n : ℝ) ^ c) ≤
            (F : ℝ) * (entEpochTimeout n c β δ : ℝ) :=
          mul_le_mul hF_ge hm_ge (by positivity) (by positivity)
        rw [Nat.cast_mul]
        exact hfl.trans (h80.trans hmul)
      exact_mod_cast hreal
    calc ((entEstMachine hn hc0 hβ hδ).transMatrix p).mixingTime
            (entStationary hn hc0 hβ hδ p) δ
        ≤ Nat.ceil (Real.logb 2 (1 / δ)) *
            Nat.floor (80 * (n : ℝ) ^ c * (S_b : ℝ) * Real.logb 2 S_b) := hmix
      _ ≤ Nat.ceil (Real.logb 2 (1 / δ)) * (F * entEpochTimeout n c β δ) :=
          Nat.mul_le_mul_left _ hfloor_le_prod
      _ = (Nat.ceil (Real.logb 2 (1 / δ)) * F) * entEpochTimeout n c β δ :=
          (mul_assoc _ _ _).symm
      _ ≤ k * entEpochTimeout n c β δ := Nat.mul_le_mul_right _ hk_ge_prod
      _ = entSampleComplexity n c β δ := (entSampleComplexity_def n c β δ).symm

/-- **Lemma `lem:sample_comp`** (`EntropyPaper.tex`, lines 655–664): with
`k = entSampleEpochs n c β δ` epochs and timeout `L = entSampleComplexity n c β δ`, both the
epoch+timeout union bound and the full composite `entEstEstimator` Markov chain at every time
`t ≥ entSampleComplexity n c β δ` achieve failure probability at most `3 * δ` (in fact `≤ 2 * δ`
on the full chain) uniformly over `p : PMF (Fin n)`. -/
theorem lem_sample_comp {n : ℕ} {c β δ ε : ℝ} (hn : 2 ≤ n) (hc : 1 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (hε : (10 : ℝ) ^ (-5 : ℤ) + psiC c n + β ≤ ε) (p : PMF (Fin n)) :
    1 ≤ entSampleEpochs n c β δ ∧
      (∑' s : ℕ, (if (entSampleComplexity n c β δ : ℝ) < (s : ℝ) then
          (clockSumDist (clockStates n c) (entSampleEpochs n c β δ) s).toReal else 0)) +
        epochBiasErrorProb n c β δ p (entSampleEpochs n c β δ) ε ≤ 3 * δ ∧
      ∀ t : ℕ, entSampleComplexity n c β δ ≤ t →
        (entEstEstimator hn (by linarith : 0 < c) hβ hδ).errProb p ε t ≤ 2 * δ := by
  have hc0 : 0 < c := by linarith
  have hM2 : 2 ≤ clockStates n c := clockStates_ge_two hn hc0
  have hSb2 : 2 ≤ entBiasStates (clockStates n c) β δ :=
    entBiasStates_ge_two (by omega : 1 ≤ clockStates n c) hβ hδ
  have hq_gt : 1 / 2 < truncCounterProbLt (clockStates n c) p := truncCounterProbLt_gt_half hn hc p
  have hq_le1 : truncCounterProbLt (clockStates n c) p ≤ 1 :=
    (truncCounterProbLt_ge_one_sub_rpow hn hc p).2
  have ⟨hθ0, hθ1, _⟩ := lem_bias_mach hn hc p
  have hmix := (epochBiasMatrix_mixingTime_le hSb2 hq_gt hq_le1 hθ0.le hθ1.le hδ).1
  have hk_ge : (epochBiasMatrix (entBiasStates (clockStates n c) β δ)
      (truncCounterProbLt (clockStates n c) p) (cleanBiasParam (clockStates n c) p)).mixingTime
      (samaniegoStationary (entBiasStates (clockStates n c) β δ)
        (cleanBiasParam (clockStates n c) p)) δ ≤ entSampleEpochs n c β δ :=
    hmix.trans (by rw [entSampleEpochs_def]; exact le_max_right _ _)
  refine ⟨entSampleEpochs_pos n c β δ, ?_, fun t ht ↦ ?_⟩
  · linarith [lem_total_run (β := β) hn hc hδ,
      epochBiasErrorProb_le_two_mul hn hc hβ hδ hε p hk_ge]
  · exact entEstEstimator_errProb_le_two_mul_of_mixingTime hn hc hβ hδ (by linarith) p
      ((entEstMachine_mixingTime_le_entSampleComplexity hn hc hβ hδ p).trans ht)

/-- **Theorem 1 (`thm:upper_bound`, `eq:upb`, `EntropyPaper.tex`, lines 88–98)**: for `2 ≤ n`,
`1 < c`, `0 < β`, `0 < δ`, and `ε ≥ 10^{-5} + β + ψ_c(n)`:
1. The minimax memory complexity satisfies
   `S*(n, ε, δ) ≤ entTotalStates n c β δ ≤ n (8 (c log₂ n + 2)⁴ / (β² δ) + 4 (c log₂ n + 2)²)`.
2. Moreover, for every `p : PMF (Fin n)` and every sample count `t ≥ entSampleComplexity n c β δ`
   (see `entSampleComplexity_isBigO_joint` for its `O(n^c (log n)^4 (log(1/δ))^3 / δ)` scaling),
   the explicit `entTotalStates n c β δ`-state estimator `entEstEstimator` achieves additive error
   `> ε` with probability at most `3 * δ` (in fact `≤ 2 * δ`). -/
theorem thm_upper_bound {n : ℕ} (hn : 2 ≤ n) {c β δ ε : ℝ} (hc : 1 < c) (hβ : 0 < β)
    (hδ : 0 < δ) (hε : (10 : ℝ) ^ (-5 : ℤ) + β + psiC c n ≤ ε) :
    minimaxEntropyStates n ε δ ≤ entTotalStates n c β δ ∧
      (minimaxEntropyStates n ε δ : ℝ) ≤
        (n : ℝ) * (8 * (c * Real.logb 2 n + 2) ^ 4 / (β ^ 2 * δ) +
          4 * (c * Real.logb 2 n + 2) ^ 2) ∧
      ∀ (p : PMF (Fin n)) (t : ℕ), entSampleComplexity n c β δ ≤ t →
        (entEstEstimator hn (by linarith : 0 < c) hβ hδ).errProb p ε t ≤ 3 * δ := by
  have hc0 : 0 < c := by linarith
  have hpos : 0 < entTotalStates n c β δ := entTotalStates_pos hn hc0
  have hwc : (entEstEstimator hn hc0 hβ hδ).worstCaseErrProb ε ≤ δ :=
    entEstEstimator_worstCaseErrProb_le hn hc hβ hδ (by linarith)
  have hle : minimaxEntropyStates n ε δ ≤ entTotalStates n c β δ :=
    minimaxEntropyStates_le_of_exists hpos ⟨entEstEstimator hn hc0 hβ hδ, hwc⟩
  refine ⟨hle, (Nat.cast_le.mpr hle).trans (entTotalStates_le hn hc0 hβ hδ), fun p t ht ↦ ?_⟩
  have h2δ := (lem_sample_comp (ε := ε) hn hc hβ hδ (by linarith) p).2.2 t ht
  linarith

/-- Asymptotic polylogarithmic scaling (`thm:upper_bound`, `lem:sample_comp`): for fixed `c > 1`,
`β > 0`, and `0 < δ ≤ 1`, `entSampleComplexity n c β δ = O(n^c (log n)^4)`. -/
theorem entSampleComplexity_isBigO {c β δ : ℝ} (hc : 1 < c) (hβ : 0 < β) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1) :
    (fun n : ℕ ↦ (entSampleComplexity n c β δ : ℝ)) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ c * (Real.log (n : ℝ)) ^ 4 := by
  have hc0 : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogδ_nn : 0 ≤ Real.logb 2 (1 / δ) :=
    Real.logb_nonneg one_lt_two ((one_le_div hδ0).mpr hδ1)
  set C1 : ℝ := 4 * (c + 2) ^ 2 / (β ^ 2 * δ) + 2
  have hC1_pos : 0 < C1 := by positivity
  set C2 : ℝ := max 1 (C1 / (Real.log 2) ^ 2)
  have hC2_ge1 : 1 ≤ C2 := le_max_left _ _
  have hlogC2_nn : 0 ≤ Real.logb 2 C2 := Real.logb_nonneg one_lt_two hC2_ge1
  set C3' : ℝ := (Real.logb 2 (1 / δ) + 1) * (8 * C1 * (Real.logb 2 C2 + 2))
  set C3 : ℝ := max 1 C3'
  have hC3_pos : 0 < C3 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C4 : ℝ := C3 / (Real.log 2) ^ 3
  have hC4_pos : 0 < C4 := by positivity
  set C5 : ℝ := max 1 (5 * C4 / δ)
  have hC5_ge1 : 1 ≤ C5 := le_max_left _ _
  have hlogC5_nn : 0 ≤ Real.log C5 := Real.log_nonneg hC5_ge1
  set C6 : ℝ := 4 * (Real.log C5 / Real.log 2 + 3) + 1 / Real.log 2
  have hC6_pos : 0 < C6 := by positivity
  set C7 : ℝ := C3 / (Real.log 2) ^ 3 * C6
  refine Asymptotics.IsBigO.of_bound C7 (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log zero_lt_two hn_ge2
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2_pos.trans_le hlogn_ge
  have hlogbn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two hn_ge2
  have hlogbn_le : Real.logb 2 (n : ℝ) ≤ (n : ℝ) / Real.log 2 := by
    rw [Real.logb]
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hn_pos])
      hlog2_pos.le
  have hbd := entSampleComplexity_le hn hc0 hβ hδ0 hδ1
  dsimp only at hbd
  set B_bd : ℝ := 4 * (c * Real.logb 2 n + 2) ^ 2 / (β ^ 2 * δ) + 2
  set K_bd : ℝ := max 1 ((Real.logb 2 (1 / δ) + 1) * (8 * B_bd * Real.logb 2 B_bd))
  have hB_pos : 0 < B_bd := by dsimp [B_bd]; positivity
  have hB_le1 : B_bd ≤ C1 * (Real.logb 2 n) ^ 2 := by
    have h1 : c * Real.logb 2 n + 2 ≤ (c + 2) * Real.logb 2 n := by nlinarith
    have h2 : (2 : ℝ) ≤ 2 * (Real.logb 2 n) ^ 2 := by nlinarith
    have h3 : (c * Real.logb 2 n + 2) ^ 2 ≤ ((c + 2) * Real.logb 2 n) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity) h1 2
    dsimp [B_bd, C1]
    calc 4 * (c * Real.logb 2 n + 2) ^ 2 / (β ^ 2 * δ) + 2
        ≤ 4 * ((c + 2) * Real.logb 2 n) ^ 2 / (β ^ 2 * δ) + 2 * (Real.logb 2 n) ^ 2 := by
          gcongr
      _ = (4 * (c + 2) ^ 2 / (β ^ 2 * δ) + 2) * (Real.logb 2 n) ^ 2 := by ring
  have hB_le2 : B_bd ≤ C2 * (n : ℝ) ^ 2 := by
    calc B_bd ≤ C1 * (Real.logb 2 n) ^ 2 := hB_le1
      _ ≤ C1 * ((n : ℝ) / Real.log 2) ^ 2 := by gcongr
      _ = (C1 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2 := by ring
      _ ≤ C2 * (n : ℝ) ^ 2 := by gcongr; exact le_max_right _ _
  have hlogB_le : Real.logb 2 B_bd ≤ (Real.logb 2 C2 + 2) * Real.logb 2 n := by
    have h1 : Real.logb 2 B_bd ≤ Real.logb 2 (C2 * (n : ℝ) ^ 2) :=
      Real.logb_le_logb_of_le one_lt_two hB_pos hB_le2
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h1
    push_cast at h1
    nlinarith
  have hK_le1 : K_bd ≤ C3 * (Real.logb 2 n) ^ 3 := by
    have hprod : (Real.logb 2 (1 / δ) + 1) * (8 * B_bd * Real.logb 2 B_bd) ≤
        C3' * (Real.logb 2 n) ^ 3 := by
      have hB_nn : 0 ≤ B_bd := hB_pos.le
      have hlogB_nn : 0 ≤ Real.logb 2 B_bd := by
        have hB2 : 2 ≤ B_bd := by
          dsimp [B_bd]
          linarith [show 0 ≤ 4 * (c * Real.logb 2 n + 2) ^ 2 / (β ^ 2 * δ) by positivity]
        exact Real.logb_nonneg one_lt_two (by linarith)
      have h_mul : 8 * B_bd * Real.logb 2 B_bd ≤
          8 * (C1 * (Real.logb 2 n) ^ 2) * ((Real.logb 2 C2 + 2) * Real.logb 2 n) := by
        gcongr
      calc (Real.logb 2 (1 / δ) + 1) * (8 * B_bd * Real.logb 2 B_bd)
          ≤ (Real.logb 2 (1 / δ) + 1) *
              (8 * (C1 * (Real.logb 2 n) ^ 2) * ((Real.logb 2 C2 + 2) * Real.logb 2 n)) :=
            mul_le_mul_of_nonneg_left h_mul (by linarith)
        _ = C3' * (Real.logb 2 n) ^ 3 := by dsimp [C3']; ring
    have hlog3_ge1 : 1 ≤ (Real.logb 2 n) ^ 3 := one_le_pow₀ hlogbn_ge1
    exact max_le (by nlinarith [le_max_left (1 : ℝ) C3'])
      (hprod.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hK_le2 : K_bd ≤ C4 * (n : ℝ) ^ 3 := by
    calc K_bd ≤ C3 * (Real.logb 2 n) ^ 3 := hK_le1
      _ ≤ C3 * ((n : ℝ) / Real.log 2) ^ 3 := by gcongr
      _ = C4 * (n : ℝ) ^ 3 := by dsimp [C4]; ring
  have hK_ge1 : 1 ≤ K_bd := le_max_left _ _
  have hK_pos : 0 < K_bd := lt_of_lt_of_le zero_lt_one hK_ge1
  have hlogK_le : Real.log (5 * K_bd / δ) ≤ (Real.log C5 / Real.log 2 + 3) * Real.log (n : ℝ) := by
    have harg_le : 5 * K_bd / δ ≤ C5 * (n : ℝ) ^ 3 := by
      calc 5 * K_bd / δ ≤ 5 * (C4 * (n : ℝ) ^ 3) / δ := by gcongr
        _ = (5 * C4 / δ) * (n : ℝ) ^ 3 := by ring
        _ ≤ C5 * (n : ℝ) ^ 3 := by gcongr; exact le_max_right _ _
    have h1 : Real.log (5 * K_bd / δ) ≤ Real.log (C5 * (n : ℝ) ^ 3) :=
      Real.log_le_log (by positivity) harg_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have hone_le : 1 ≤ Real.log (n : ℝ) / Real.log 2 := (one_le_div hlog2_pos).mpr hlogn_ge
    have hC5_le : Real.log C5 ≤ (Real.log C5 / Real.log 2) * Real.log (n : ℝ) := by
      calc Real.log C5 = Real.log C5 * 1 := (mul_one _).symm
        _ ≤ Real.log C5 * (Real.log (n : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hone_le hlogC5_nn
        _ = (Real.log C5 / Real.log 2) * Real.log (n : ℝ) := by ring
    linarith
  have hm_le : 4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1 ≤
      C6 * ((n : ℝ) ^ c * Real.log (n : ℝ)) := by
    have hnc_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow (by linarith) hc0.le
    have hone_le : 1 ≤ (1 / Real.log 2) * ((n : ℝ) ^ c * Real.log (n : ℝ)) := by
      have h2 : Real.log 2 ≤ (n : ℝ) ^ c * Real.log (n : ℝ) := by nlinarith
      rw [one_div, inv_mul_eq_div, one_le_div hlog2_pos]
      exact h2
    calc 4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1
        ≤ 4 * (n : ℝ) ^ c * ((Real.log C5 / Real.log 2 + 3) * Real.log (n : ℝ)) +
            (1 / Real.log 2) * ((n : ℝ) ^ c * Real.log (n : ℝ)) := by gcongr
      _ = C6 * ((n : ℝ) ^ c * Real.log (n : ℝ)) := by dsimp [C6]; ring
  have hK_logn : K_bd ≤ (C3 / (Real.log 2) ^ 3) * (Real.log (n : ℝ)) ^ 3 := by
    calc K_bd ≤ C3 * (Real.logb 2 n) ^ 3 := hK_le1
      _ = (C3 / (Real.log 2) ^ 3) * (Real.log (n : ℝ)) ^ 3 := by
          rw [Real.logb]; ring
  have hL_le : (entSampleComplexity n c β δ : ℝ) ≤ C7 * ((n : ℝ) ^ c * (Real.log (n : ℝ)) ^ 4) := by
    calc (entSampleComplexity n c β δ : ℝ)
        ≤ K_bd * (4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1) := hbd.2
      _ ≤ ((C3 / (Real.log 2) ^ 3) * (Real.log (n : ℝ)) ^ 3) *
            (C6 * ((n : ℝ) ^ c * Real.log (n : ℝ))) := by
          refine mul_le_mul hK_logn hm_le ?_ (by positivity)
          have hlog_nn : 0 ≤ Real.log (5 * K_bd / δ) := by
            refine Real.log_nonneg ?_
            rw [one_le_div hδ0]
            linarith [hK_ge1, hδ1]
          positivity
      _ = C7 * ((n : ℝ) ^ c * (Real.log (n : ℝ)) ^ 4) := by dsimp [C7]; ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hL_le

/-- Joint `(n, 1 / δ)` polylogarithmic scaling (`thm:upper_bound`, line 97):
for fixed `c > 1` and `β > 0`,
`entSampleComplexity n c β δ = O(n^c (log n)^4 · (log(1/δ))^3 / δ)` along `atTop ×ˢ 𝓝[>] 0`. -/
theorem entSampleComplexity_isBigO_joint {c β : ℝ} (hc : 1 < c) (hβ : 0 < β) :
    (fun q : ℕ × ℝ ↦ (entSampleComplexity q.1 c β q.2 : ℝ)) =O[atTop ×ˢ 𝓝[>] 0]
      (fun q : ℕ × ℝ ↦
        (q.1 : ℝ) ^ c * (Real.log (q.1 : ℝ)) ^ 4 * ((Real.log (1 / q.2)) ^ 3 / q.2)) := by
  have hc0 : 0 < c := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1_lt_log3 : 1 < Real.log 3 := by
    have h3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) h3
  set C1 : ℝ := 4 * (c + 2) ^ 2 / β ^ 2 + 2
  have hC1_ge2 : 2 ≤ C1 := by
    have : 0 ≤ 4 * (c + 2) ^ 2 / β ^ 2 := by positivity
    dsimp [C1]; linarith
  set C2 : ℝ := max 1 (C1 / (Real.log 2) ^ 2)
  have hC2_ge1 : 1 ≤ C2 := le_max_left _ _
  have hlogC2_nn : 0 ≤ Real.logb 2 C2 := Real.logb_nonneg one_lt_two hC2_ge1
  set C3 : ℝ := max 1 (16 * C1 * (Real.logb 2 C2 + 3))
  have hC3_pos : 0 < C3 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set C4 : ℝ := max 1 (5 * C3 / (Real.log 2) ^ 5)
  have hC4_ge1 : 1 ≤ C4 := le_max_left _ _
  have hlogC4_nn : 0 ≤ Real.log C4 := Real.log_nonneg hC4_ge1
  set C5 : ℝ := 4 * (Real.log C4 + 7) + 1
  set C_joint : ℝ := (C3 / (Real.log 2) ^ 5) * C5
  refine Asymptotics.IsBigO.of_bound C_joint ?_
  have hIoo : Set.Ioo (0 : ℝ) (1 / 3) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [(tendsto_fst.eventually (eventually_ge_atTop 3)).and
    (tendsto_snd.eventually_mem hIoo)] with q ⟨hn3, hδ0, hδ_lt⟩
  rcases q with ⟨n, δ⟩
  dsimp only at hn3 hδ0 hδ_lt ⊢
  have hn2 : 2 ≤ n := by omega
  have hδ1 : δ ≤ 1 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  set u : ℝ := 1 / δ
  have hu3 : 3 ≤ u := by
    dsimp [u]
    rw [le_div_iff₀ hδ0]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have hu_pos : 0 < u := by linarith
  have hlogn_ge1 : 1 ≤ Real.log (n : ℝ) :=
    h1_lt_log3.le.trans (Real.log_le_log (by norm_num) hn_ge3)
  have hlogu_ge1 : 1 ≤ Real.log u :=
    h1_lt_log3.le.trans (Real.log_le_log (by norm_num) hu3)
  set Ln : ℝ := Real.logb 2 (n : ℝ)
  set Lu : ℝ := Real.logb 2 u
  have hLn_ge1 : 1 ≤ Ln := by
    rw [show Ln = Real.logb 2 (n : ℝ) from rfl, ← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by linarith)
  have hLu_ge1 : 1 ≤ Lu := by
    rw [show Lu = Real.logb 2 u from rfl, ← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two zero_lt_two (by linarith)
  have hLn_le : Ln ≤ (n : ℝ) / Real.log 2 := by
    rw [show Ln = Real.log (n : ℝ) / Real.log 2 from rfl]
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hn_pos])
      hlog2_pos.le
  have hLu_le : Lu ≤ u / Real.log 2 := by
    rw [show Lu = Real.log u / Real.log 2 from rfl]
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hu_pos])
      hlog2_pos.le
  have hbd := entSampleComplexity_le hn2 hc0 hβ hδ0 hδ1
  dsimp only at hbd
  set B_bd : ℝ := 4 * (c * Ln + 2) ^ 2 / (β ^ 2 * δ) + 2
  set K_bd : ℝ := max 1 ((Lu + 1) * (8 * B_bd * Real.logb 2 B_bd))
  have hB_pos : 0 < B_bd := by dsimp [B_bd]; positivity
  have hB_ge2 : 2 ≤ B_bd := by
    have : 0 ≤ 4 * (c * Ln + 2) ^ 2 / (β ^ 2 * δ) := by positivity
    dsimp [B_bd]; linarith
  have hB_le1 : B_bd ≤ C1 * Ln ^ 2 * u := by
    have h1 : c * Ln + 2 ≤ (c + 2) * Ln := by nlinarith
    have h2 : (c * Ln + 2) ^ 2 ≤ ((c + 2) * Ln) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    have h3 : (2 : ℝ) ≤ 2 * (Ln ^ 2 * u) := by
      have hsq : 1 ≤ Ln ^ 2 := one_le_pow₀ hLn_ge1
      nlinarith
    dsimp [B_bd, C1, u]
    calc 4 * (c * Ln + 2) ^ 2 / (β ^ 2 * δ) + 2
        = 4 * (c * Ln + 2) ^ 2 / β ^ 2 * (1 / δ) + 2 := by ring
      _ ≤ 4 * ((c + 2) * Ln) ^ 2 / β ^ 2 * (1 / δ) + 2 * (Ln ^ 2 * (1 / δ)) := by gcongr
      _ = (4 * (c + 2) ^ 2 / β ^ 2 + 2) * Ln ^ 2 * (1 / δ) := by ring
  have hB_le2 : B_bd ≤ C2 * (n : ℝ) ^ 2 * u := by
    calc B_bd ≤ C1 * Ln ^ 2 * u := hB_le1
      _ ≤ C1 * ((n : ℝ) / Real.log 2) ^ 2 * u := by gcongr
      _ = (C1 / (Real.log 2) ^ 2) * (n : ℝ) ^ 2 * u := by ring
      _ ≤ C2 * (n : ℝ) ^ 2 * u := by gcongr; exact le_max_right _ _
  have hlogB_le : Real.logb 2 B_bd ≤ (Real.logb 2 C2 + 3) * (Ln * Lu) := by
    have h1 : Real.logb 2 B_bd ≤ Real.logb 2 (C2 * (n : ℝ) ^ 2 * u) :=
      Real.logb_le_logb_of_le one_lt_two hB_pos hB_le2
    rw [Real.logb_mul (by positivity) (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow] at h1
    push_cast at h1
    have hLn_mul : Ln ≤ Ln * Lu := le_mul_of_one_le_right (by linarith) hLu_ge1
    have hLu_mul : Lu ≤ Ln * Lu := le_mul_of_one_le_left (by linarith) hLn_ge1
    have h1_mul : 1 ≤ Ln * Lu := one_le_mul_of_one_le_of_one_le hLn_ge1 hLu_ge1
    nlinarith
  have hK_le1 : K_bd ≤ C3 * (Ln ^ 3 * Lu ^ 2 * u) := by
    have hlogB_nn : 0 ≤ Real.logb 2 B_bd := Real.logb_nonneg one_lt_two (by linarith)
    have hLu1 : Lu + 1 ≤ 2 * Lu := by linarith
    have hprod : (Lu + 1) * (8 * B_bd * Real.logb 2 B_bd) ≤
        (16 * C1 * (Real.logb 2 C2 + 3)) * (Ln ^ 3 * Lu ^ 2 * u) := by
      have hmul : 8 * B_bd * Real.logb 2 B_bd ≤
          8 * (C1 * Ln ^ 2 * u) * ((Real.logb 2 C2 + 3) * (Ln * Lu)) := by gcongr
      calc (Lu + 1) * (8 * B_bd * Real.logb 2 B_bd)
          ≤ (2 * Lu) * (8 * (C1 * Ln ^ 2 * u) * ((Real.logb 2 C2 + 3) * (Ln * Lu))) := by
            exact mul_le_mul hLu1 hmul (by positivity) (by positivity)
        _ = (16 * C1 * (Real.logb 2 C2 + 3)) * (Ln ^ 3 * Lu ^ 2 * u) := by ring
    have hmon_ge1 : 1 ≤ Ln ^ 3 * Lu ^ 2 * u :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLn_ge1) (one_le_pow₀ hLu_ge1)) hu1
    have hC3_ge1 : 1 ≤ C3 := le_max_left _ _
    exact max_le (one_le_mul_of_one_le_of_one_le hC3_ge1 hmon_ge1)
      (hprod.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hK_ge1 : 1 ≤ K_bd := le_max_left _ _
  have hK_le2 : K_bd ≤ (C3 / (Real.log 2) ^ 5) * (Real.log (n : ℝ)) ^ 3 * (Real.log u) ^ 2 * u := by
    calc K_bd ≤ C3 * (Ln ^ 3 * Lu ^ 2 * u) := hK_le1
      _ = (C3 / (Real.log 2) ^ 5) * (Real.log (n : ℝ)) ^ 3 * (Real.log u) ^ 2 * u := by
          rw [show Ln = Real.log (n : ℝ) / Real.log 2 from rfl,
            show Lu = Real.log u / Real.log 2 from rfl]
          ring
  have hK_poly : K_bd ≤ (C3 / (Real.log 2) ^ 5) * (n : ℝ) ^ 3 * u ^ 3 := by
    calc K_bd ≤ C3 * (Ln ^ 3 * Lu ^ 2 * u) := hK_le1
      _ ≤ C3 * (((n : ℝ) / Real.log 2) ^ 3 * (u / Real.log 2) ^ 2 * u) := by gcongr
      _ = (C3 / (Real.log 2) ^ 5) * (n : ℝ) ^ 3 * u ^ 3 := by ring
  have hlog_arg_le : 5 * K_bd / δ ≤ C4 * ((n : ℝ) ^ 3 * u ^ 4) := by
    calc 5 * K_bd / δ = 5 * K_bd * u := by dsimp [u]; ring
      _ ≤ 5 * ((C3 / (Real.log 2) ^ 5) * (n : ℝ) ^ 3 * u ^ 3) * u := by gcongr
      _ = (5 * C3 / (Real.log 2) ^ 5) * ((n : ℝ) ^ 3 * u ^ 4) := by ring
      _ ≤ C4 * ((n : ℝ) ^ 3 * u ^ 4) := by gcongr; exact le_max_right _ _
  have hlogK_le :
      Real.log (5 * K_bd / δ) ≤ (Real.log C4 + 7) * (Real.log (n : ℝ) * Real.log u) := by
    have h1 : Real.log (5 * K_bd / δ) ≤ Real.log (C4 * ((n : ℝ) ^ 3 * u ^ 4)) :=
      Real.log_le_log (by positivity) hlog_arg_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    have h1_mul : 1 ≤ Real.log (n : ℝ) * Real.log u :=
      one_le_mul_of_one_le_of_one_le hlogn_ge1 hlogu_ge1
    have hln_mul : Real.log (n : ℝ) ≤ Real.log (n : ℝ) * Real.log u :=
      le_mul_of_one_le_right (by linarith) hlogu_ge1
    have hlu_mul : Real.log u ≤ Real.log (n : ℝ) * Real.log u :=
      le_mul_of_one_le_left (by linarith) hlogn_ge1
    have hC4_mul : Real.log C4 ≤ Real.log C4 * (Real.log (n : ℝ) * Real.log u) :=
      le_mul_of_one_le_right hlogC4_nn h1_mul
    linarith
  have hm_le : 4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1 ≤
      C5 * ((n : ℝ) ^ c * Real.log (n : ℝ) * Real.log u) := by
    have hnc_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ c := Real.one_le_rpow (by linarith) hc0.le
    have h1_mul : 1 ≤ (n : ℝ) ^ c * Real.log (n : ℝ) * Real.log u :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le hnc_ge1 hlogn_ge1) hlogu_ge1
    have h1 : 4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) ≤
        4 * (n : ℝ) ^ c * ((Real.log C4 + 7) * (Real.log (n : ℝ) * Real.log u)) :=
      mul_le_mul_of_nonneg_left hlogK_le (by positivity)
    calc 4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1
        ≤ 4 * (n : ℝ) ^ c * ((Real.log C4 + 7) * (Real.log (n : ℝ) * Real.log u)) +
            ((n : ℝ) ^ c * Real.log (n : ℝ) * Real.log u) := add_le_add h1 h1_mul
      _ = C5 * ((n : ℝ) ^ c * Real.log (n : ℝ) * Real.log u) := by dsimp [C5]; ring
  have hL_le : (entSampleComplexity n c β δ : ℝ) ≤
      C_joint * ((n : ℝ) ^ c * (Real.log (n : ℝ)) ^ 4 * ((Real.log u) ^ 3 / δ)) := by
    have hlog_nn : 0 ≤ Real.log (5 * K_bd / δ) :=
      Real.log_nonneg ((one_le_div hδ0).mpr (by linarith))
    calc (entSampleComplexity n c β δ : ℝ)
        ≤ K_bd * (4 * (n : ℝ) ^ c * Real.log (5 * K_bd / δ) + 1) := by
          simpa [Ln, Lu, B_bd, K_bd] using hbd.2
      _ ≤ ((C3 / (Real.log 2) ^ 5) * (Real.log (n : ℝ)) ^ 3 * (Real.log u) ^ 2 * u) *
            (C5 * ((n : ℝ) ^ c * Real.log (n : ℝ) * Real.log u)) := by
          refine mul_le_mul hK_le2 hm_le (by positivity) (by positivity)
      _ = C_joint * ((n : ℝ) ^ c * (Real.log (n : ℝ)) ^ 4 * ((Real.log u) ^ 3 / δ)) := by
          dsimp [C_joint, u]; ring
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact hL_le

/-- Corollary of `entSampleComplexity_isBigO_joint` parameterized by `(n, u) = (n, 1 / δ) → ∞`:
`entSampleComplexity n c β (1 / u) = O(n^c (log n)^4 · u (log u)^3)` along `atTop ×ˢ atTop`. -/
theorem entSampleComplexity_isBigO_prod_inv {c β : ℝ} (hc : 1 < c) (hβ : 0 < β) :
    (fun q : ℕ × ℝ ↦ (entSampleComplexity q.1 c β (1 / q.2) : ℝ)) =O[atTop ×ˢ atTop]
      (fun q : ℕ × ℝ ↦
        (q.1 : ℝ) ^ c * (Real.log (q.1 : ℝ)) ^ 4 * (q.2 * (Real.log q.2) ^ 3)) := by
  have hinv : Tendsto (fun u : ℝ ↦ 1 / u) atTop (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    exact div_pos one_pos hu
  have hprod : Tendsto (fun q : ℕ × ℝ ↦ (q.1, 1 / q.2)) (atTop ×ˢ atTop) (atTop ×ˢ 𝓝[>] 0) :=
    tendsto_id.prodMap hinv
  have hcomp := (entSampleComplexity_isBigO_joint hc hβ).comp_tendsto hprod
  refine hcomp.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [tendsto_snd.eventually (eventually_gt_atTop (0 : ℝ))] with q hq
  simp [div_eq_mul_inv, mul_comm]

end SampleComplexity

end Papers.arxiv_2406_06312

end
