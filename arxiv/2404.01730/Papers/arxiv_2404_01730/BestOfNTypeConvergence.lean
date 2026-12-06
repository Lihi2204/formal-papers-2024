module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joy Qiping Yang, Salman Salamatian, Ziteng
   Sun, Ananda Theertha Suresh, Ahmad Beirami, "Asymptotics of Language Model Alignment",
   arXiv:2404.01730 (v1), https://arxiv.org/abs/2404.01730. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_01730.BestOfN

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Compactness.Compact
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Best-of-$N$ Alignment: Asymptotic Type Convergence

Formalization of Lemma 7 (`main.tex:986-992`) and Appendix C (`main.tex:1442-1512`) of Yang,
Salamatian, Sun, Suresh, and Beirami (arXiv:2404.01730v1):
exponential concentration of the empirical type $t(Y^m)$ of a best-of-$N(m)$ sequence around the
optimal KL-tilted distribution $\phi_\delta = T(q, p, \alpha(\delta))$ for
$N(m) = \max(1, \lfloor e^{m\delta} \rfloor)$.

## Main declarations

- `Papers.arxiv_2404_01730.bestOfNSampleCount`,
  `Papers.arxiv_2404_01730.one_le_bestOfNSampleCount`,
  `Papers.arxiv_2404_01730.bestOfNSampleCount_le_exp`
- `Papers.arxiv_2404_01730.seqReward`,
  `Papers.arxiv_2404_01730.seqReward_eq_neg_mul_crossEntropy`
- `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_type_deviation`,
  `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_type_deviation_of_ge`,
  `Papers.arxiv_2404_01730.tendsto_bestOfNPMF_type_deviation_all_budgets`

## Source correspondence

- `main.tex` (arXiv:2404.01730v1):
  - Lemma 7 (type convergence) & Appendix C (L986–992, L1442–1512):
    `bestOfNSampleCount`, `seqReward`, `tendsto_bestOfNPMF_type_deviation`,
    `tendsto_bestOfNPMF_type_deviation_of_ge`, `tendsto_bestOfNPMF_type_deviation_all_budgets`.

## Formalization notes

- As in Lemma 4 (`main.tex:546`), Lemma 7 (`main.tex:988`) writes $\delta \in [0, \log(1/\zeta)]$,
  whereas the tilt parameter $\alpha(\delta)$ solving $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) =
  \delta$ exists on $[0, -\log p(k_{\max}))$; `tendsto_bestOfNPMF_type_deviation` covers
  $0 \le \delta < -\log p(k_{\max})$, `tendsto_bestOfNPMF_type_deviation_of_ge` covers the
  saturated regime $\delta \ge -\log p(k_{\max})$ (where the optimal aligned model is
  $\delta_{k_{\max}}$), and `tendsto_bestOfNPMF_type_deviation_all_budgets` unifies all
  $\delta \ge 0$ (including $[0, \log(1/\zeta)]$).
-/

public section

open Filter Topology MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2404_01730

/-! ### 5. Lemma 7 & Appendix C: Asymptotic type convergence (`main.tex:986-992`, `1442-1512`) -/

section TypeConvergence

/-- Best-of-$N$ sample count $N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$ for sequence length $m$
and KL budget rate $\delta \ge 0$. -/
noncomputable def bestOfNSampleCount (δ : ℝ) (m : ℕ) : ℕ :=
  max 1 (Nat.floor (Real.exp ((m : ℝ) * δ)))

/-- Definitional unfolding of `bestOfNSampleCount`. -/
lemma bestOfNSampleCount_def (δ : ℝ) (m : ℕ) :
    bestOfNSampleCount δ m = max 1 (Nat.floor (Real.exp ((m : ℝ) * δ))) := by
  unfold bestOfNSampleCount; rfl

/-- Positivity bound `1 ≤ bestOfNSampleCount δ m`. -/
lemma one_le_bestOfNSampleCount (δ : ℝ) (m : ℕ) : 1 ≤ bestOfNSampleCount δ m := by
  rw [bestOfNSampleCount_def]; exact le_max_left 1 _

/-- Upper bound `bestOfNSampleCount δ m ≤ Real.exp (m * δ)` whenever `0 ≤ δ`. -/
lemma bestOfNSampleCount_le_exp {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) :
    (bestOfNSampleCount δ m : ℝ) ≤ Real.exp ((m : ℝ) * δ) := by
  rw [bestOfNSampleCount_def, Nat.cast_max, Nat.cast_one]
  exact max_le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg m) hδ))
    (Nat.floor_le (Real.exp_nonneg _))

/-- Sequence log-likelihood reward $r(y^m) = \log q^{\otimes m}(y^m)$ (`main.tex:1007-1009`). -/
noncomputable def seqReward {K : ℕ} (q : PMF (Fin K)) (m : ℕ) (y : Fin m → Fin K) : ℝ :=
  Real.log (pmfPi m q y).toReal

/-- Definitional unfolding of `seqReward`. -/
lemma seqReward_def {K : ℕ} (q : PMF (Fin K)) (m : ℕ) (y : Fin m → Fin K) :
    seqReward q m y = Real.log (pmfPi m q y).toReal := by
  unfold seqReward; rfl

/-- Relation between sequence reward and empirical cross-entropy (`main.tex:1007-1009`):
$\log q^{\otimes m}(y^m) = -m \, H(t(y^m) \Vert q)$. -/
lemma seqReward_eq_neg_mul_crossEntropy {K m : ℕ} (hm : 1 ≤ m) {q : PMF (Fin K)}
    (hq : ∀ k : Fin K, q k ≠ 0) (y : Fin m → Fin K) :
    seqReward q m y = -(m : ℝ) * realCrossEntropy (seqType hm y) q := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h := neg_log_pmfPi_div_eq_crossEntropy_seqType hm hq y
  rw [seqReward_def]
  have h1 : -Real.log (pmfPi m q y).toReal = (m : ℝ) * realCrossEntropy (seqType hm y) q := by
    rw [← h, mul_div_cancel₀ _ hm_pos.ne']
  linarith

private lemma sum_pmfPi_filter_le_one {Y : Type*} [Fintype Y] (m : ℕ) (p : PMF Y)
    (P : (Fin m → Y) → Prop) [DecidablePred P] :
    ∑ y ∈ Finset.univ.filter P, (pmfPi m p y).toReal ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ ↦ ENNReal.toReal_nonneg).trans (pmfPi m p).sum_toReal_eq_one.le

private lemma log_pmfPi_of_seqType {K m : ℕ} (hm : 1 ≤ m) {μ : PMF (Fin K)}
    {y : Fin m → Fin K} (hμ : ∀ i : Fin m, μ (y i) ≠ 0) :
    Real.log (pmfPi m μ y).toReal =
      (m : ℝ) * ∑ k : Fin K, (seqType hm y k).toReal * Real.log (μ k).toReal := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [pmfPi_apply_toReal, Real.log_prod fun i _ ↦
    (ENNReal.toReal_pos (hμ i) (μ.apply_ne_top (y i))).ne']
  have hpart : (Finset.univ : Finset (Fin m)) = (Finset.univ : Finset (Fin K)).biUnion
      (fun k : Fin K ↦ Finset.univ.filter fun i : Fin m ↦ y i = k) := by ext i; simp
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion (fun a _ b _ hab ↦
    Finset.disjoint_filter.mpr fun i _ h1 h2 ↦ hab (h1.symm.trans h2)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
    Finset.sum_const, nsmul_eq_mul, seqType_apply, ← mul_assoc, mul_div_cancel₀ _ hm_pos.ne']

private lemma pmfPi_prob_seqType_eq_le_exp_neg_kl {K m : ℕ} (hm : 1 ≤ m)
    {p : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0)
    [DecidableEq (PMF (Fin K))] (lam : PMF (Fin K)) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
      (pmfPi m p y).toReal ≤ Real.exp (-(m : ℝ) * realKL lam p) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
      (pmfPi m p y).toReal = (pmfPi m lam y).toReal * Real.exp (-(m : ℝ) * realKL lam p) := by
    intro y hy
    have htype : seqType hm y = lam := (Finset.mem_filter.mp hy).2
    have hlam_supp : ∀ i : Fin m, lam (y i) ≠ 0 := fun i h0 ↦ by
      have hpos : 0 < (lam (y i)).toReal := by
        rw [← htype, seqType_apply]
        exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, by simp⟩)) hm_pos
      simp [h0] at hpos
    have hlog_p := log_pmfPi_of_seqType hm (fun i ↦ hp (y i))
    have hlog_lam := log_pmfPi_of_seqType hm hlam_supp
    rw [htype] at hlog_p hlog_lam
    have hkl_expand : realKL lam p =
        (∑ k : Fin K, (lam k).toReal * Real.log (lam k).toReal) -
          (∑ k : Fin K, (lam k).toReal * Real.log (p k).toReal) := by
      rw [realKL_def, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hlk : lam k = 0
      · simp [hlk]
      · rw [Real.log_div (ENNReal.toReal_pos hlk (lam.apply_ne_top k)).ne'
          (ENNReal.toReal_pos (hp k) (p.apply_ne_top k)).ne']; ring
    have hp_pos_seq := ENNReal.toReal_pos (pmfPi_apply_ne_zero m hp y) ((pmfPi m p).apply_ne_top y)
    have hlam_pos_seq : 0 < (pmfPi m lam y).toReal := by
      rw [pmfPi_apply_toReal]
      exact Finset.prod_pos fun i _ ↦ ENNReal.toReal_pos (hlam_supp i) (lam.apply_ne_top _)
    rw [← Real.exp_log hp_pos_seq, ← Real.exp_log hlam_pos_seq, ← Real.exp_add]
    congr 1; rw [hlog_p, hlog_lam, hkl_expand]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  exact mul_le_of_le_one_left (Real.exp_nonneg _) (sum_pmfPi_filter_le_one m lam _)

private lemma sum_pmfPi_mul_ind {K m : ℕ} (p : PMF (Fin K)) (S : Finset (Fin m → Fin K)) :
    (∑ z : Fin m → Fin K, (pmfPi m p z).toReal * if z ∈ S then (1 : ℝ) else 0) =
      ∑ y ∈ S, (pmfPi m p y).toReal := by
  simp_rw [mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private lemma bestOfNPMF_seqType_pointwise {K m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {p q : PMF (Fin K)} (hq : ∀ k : Fin K, q k ≠ 0) (lam : PMF (Fin K))
    (E_lam E_ge : Finset (Fin m → Fin K))
    (hE_lam : ∀ z, z ∈ E_lam ↔ seqType hm z = lam)
    (hE_ge : ∀ z, z ∈ E_ge ↔ realCrossEntropy lam q ≤ realCrossEntropy (seqType hm z) q)
    (ys : Fin N → (Fin m → Fin K)) :
    ∑ y ∈ E_lam, (∏ j : Fin N, (pmfPi m p (ys j)).toReal) *
      ((((bestOfNMaxIdx (seqReward q m) ys).filter fun k ↦ ys k = y).card : ℝ) /
        ((bestOfNMaxIdx (seqReward q m) ys).card : ℝ)) ≤
    ∑ k : Fin N, (∏ j : Fin N, (pmfPi m p (ys j)).toReal) *
      ((if ys k ∈ E_lam then (1 : ℝ) else 0) *
        ∏ j ∈ Finset.univ.erase k, if ys j ∈ E_ge then (1 : ℝ) else 0) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have hsum_card : ∑ y ∈ E_lam,
      ((((bestOfNMaxIdx (seqReward q m) ys).filter fun k ↦ ys k = y).card : ℝ) /
        ((bestOfNMaxIdx (seqReward q m) ys).card : ℝ)) =
      (((bestOfNMaxIdx (seqReward q m) ys).filter fun k ↦ ys k ∈ E_lam).card : ℝ) /
        ((bestOfNMaxIdx (seqReward q m) ys).card : ℝ) := by
    rw [← Finset.sum_div]; congr 1
    exact_mod_cast (by
      rw [← Finset.card_biUnion fun a _ b _ hab ↦
        Finset.disjoint_filter.mpr fun k _ h1 h2 ↦ hab (h1.symm.trans h2)]
      congr 1; ext k; simp [and_comm])
  rw [hsum_card]
  have hterm_nn : ∀ k : Fin N, 0 ≤ (if ys k ∈ E_lam then (1 : ℝ) else 0) *
      ∏ j ∈ Finset.univ.erase k, if ys j ∈ E_ge then (1 : ℝ) else 0 := fun _ ↦
    mul_nonneg (by split_ifs <;> norm_num) (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
  by_cases hex : ∃ k : Fin N, k ∈ bestOfNMaxIdx (seqReward q m) ys ∧ ys k ∈ E_lam
  · obtain ⟨k₀, hk₀_max, hk₀_lam⟩ := hex
    have hfrac : (((bestOfNMaxIdx (seqReward q m) ys).filter fun k ↦ ys k ∈ E_lam).card : ℝ) /
        ((bestOfNMaxIdx (seqReward q m) ys).card : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr (bestOfNMaxIdx_nonempty hN _ ys).card_pos)).mpr
        (by exact_mod_cast Finset.card_filter_le _ _)
    have hall_ge : ∀ j : Fin N, ys j ∈ E_ge := fun j ↦ by
      have hrew := (mem_bestOfNMaxIdx_iff _ ys k₀).mp hk₀_max j
      rw [seqReward_eq_neg_mul_crossEntropy hm hq, seqReward_eq_neg_mul_crossEntropy hm hq,
        (hE_lam _).mp hk₀_lam] at hrew
      exact (hE_ge _).mpr (by nlinarith)
    exact hfrac.trans (by simpa [hk₀_lam, hall_ge] using
      Finset.single_le_sum (fun k _ ↦ hterm_nn k) (Finset.mem_univ k₀))
  · push Not at hex
    have hfilt0 : ((bestOfNMaxIdx (seqReward q m) ys).filter fun k ↦ ys k ∈ E_lam) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k hk ↦ hex k hk
    simp only [hfilt0, Finset.card_empty, Nat.cast_zero, zero_div]
    exact Finset.sum_nonneg fun k _ ↦ hterm_nn k

private lemma bestOfNPMF_seqType_eq_le {K m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {p q : PMF (Fin K)} (hq : ∀ k : Fin K, q k ≠ 0) [DecidableEq (PMF (Fin K))]
    (lam : PMF (Fin K)) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
      (bestOfNPMF hN (pmfPi m p) (seqReward q m) y).toReal ≤
    (N : ℝ) * (∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
      (pmfPi m p y).toReal) *
      (1 - ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
          realCrossEntropy (seqType hm y) q < realCrossEntropy lam q),
        (pmfPi m p y).toReal) ^ (N - 1) := by
  classical
  let E_lam := Finset.univ.filter fun y : Fin m → Fin K ↦ seqType hm y = lam
  let E_ge := Finset.univ.filter fun y : Fin m → Fin K ↦
    realCrossEntropy lam q ≤ realCrossEntropy (seqType hm y) q
  have hcompl : (∑ y ∈ E_ge, (pmfPi m p y).toReal) =
      1 - ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
        realCrossEntropy (seqType hm y) q < realCrossEntropy lam q), (pmfPi m p y).toReal := by
    have huniv := (pmfPi m p).sum_toReal_eq_one
    have hpart : (Finset.univ : Finset (Fin m → Fin K)) = E_ge ∪ Finset.univ.filter
        (fun y : Fin m → Fin K ↦ realCrossEntropy (seqType hm y) q < realCrossEntropy lam q) := by
      ext y; simp [E_ge, le_or_gt]
    rw [hpart, Finset.sum_union
      (Finset.disjoint_filter.mpr fun _ _ hge hlt ↦ not_lt_of_ge hge hlt)] at huniv
    linarith
  rw [← hcompl]; simp_rw [bestOfNPMF_apply, mul_div_assoc]; rw [Finset.sum_comm]
  calc ∑ ys : Fin N → (Fin m → Fin K), ∑ y ∈ E_lam,
        (∏ j : Fin N, (pmfPi m p (ys j)).toReal) *
          ((((bestOfNMaxIdx (seqReward q m) ys).filter fun k ↦ ys k = y).card : ℝ) /
            ((bestOfNMaxIdx (seqReward q m) ys).card : ℝ))
      ≤ ∑ ys : Fin N → (Fin m → Fin K), ∑ k : Fin N,
          (∏ j : Fin N, (pmfPi m p (ys j)).toReal) *
            ((if ys k ∈ E_lam then (1 : ℝ) else 0) *
              ∏ j ∈ Finset.univ.erase k, if ys j ∈ E_ge then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun ys _ ↦ bestOfNPMF_seqType_pointwise hm hN hq lam E_lam E_ge
          (fun z ↦ by simp [E_lam]) (fun z ↦ by simp [E_ge]) ys
    _ = ∑ k : Fin N, (∑ y ∈ E_lam, (pmfPi m p y).toReal) *
          (∑ y ∈ E_ge, (pmfPi m p y).toReal) ^ (N - 1) := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfac : ∀ ys : Fin N → (Fin m → Fin K),
            (∏ j : Fin N, (pmfPi m p (ys j)).toReal) *
              ((if ys k ∈ E_lam then (1 : ℝ) else 0) *
                ∏ j ∈ Finset.univ.erase k, if ys j ∈ E_ge then (1 : ℝ) else 0) =
            ∏ j : Fin N, (pmfPi m p (ys j)).toReal *
              (if j = k then (if ys j ∈ E_lam then (1 : ℝ) else 0)
               else (if ys j ∈ E_ge then (1 : ℝ) else 0)) := fun ys ↦ by
          rw [Finset.prod_mul_distrib]; congr 1
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          exact congrArg (_ * ·) (Finset.prod_congr rfl fun j hj ↦
            (ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hj).1).symm)
        simp_rw [hfac, ← Fintype.prod_sum (fun (j : Fin N) (z : Fin m → Fin K) ↦
          (pmfPi m p z).toReal * (if j = k then (if z ∈ E_lam then (1 : ℝ) else 0)
            else (if z ∈ E_ge then (1 : ℝ) else 0)))]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceIte, sum_pmfPi_mul_ind]; congr 1
        have herase : ∏ j ∈ Finset.univ.erase k,
            (∑ z : Fin m → Fin K, (pmfPi m p z).toReal *
              (if j = k then (if z ∈ E_lam then (1 : ℝ) else 0)
               else (if z ∈ E_ge then (1 : ℝ) else 0))) =
            ∏ _j ∈ Finset.univ.erase k, ∑ y ∈ E_ge, (pmfPi m p y).toReal :=
          Finset.prod_congr rfl fun j hj ↦ by
            simp only [(Finset.mem_erase.mp hj).1, ↓reduceIte, sum_pmfPi_mul_ind]
        rw [herase, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin]
    _ = (N : ℝ) * (∑ y ∈ E_lam, (pmfPi m p y).toReal) *
          (∑ y ∈ E_ge, (pmfPi m p y).toReal) ^ (N - 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

private lemma continuous_finset_sum_pi {ι : Type*} (s : Finset ι) (f : ι → (ι → ℝ) → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun w : ι → ℝ ↦ ∑ i ∈ s, f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private def simplexSet (K : ℕ) : Set (Fin K → ℝ) :=
  {w | (∀ k : Fin K, 0 ≤ w k) ∧ ∑ k : Fin K, w k = 1}

private lemma isCompact_simplexSet (K : ℕ) : IsCompact (simplexSet K) := by
  have hsub : simplexSet K ⊆ Set.Icc (fun _ : Fin K ↦ (0 : ℝ)) (fun _ : Fin K ↦ (1 : ℝ)) :=
    fun w ⟨hnn, hsum⟩ ↦ ⟨hnn, fun k ↦ by
      linarith [Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ k)]⟩
  have hclosed : IsClosed (simplexSet K) :=
    (by rw [Set.ofPred_forall]
        exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k) :
      IsClosed {w : Fin K → ℝ | ∀ k : Fin K, 0 ≤ w k}).inter
      (isClosed_eq (continuous_finset_sum_pi Finset.univ _ fun k _ ↦ continuous_apply k)
        continuous_const)
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private noncomputable def vecKL {K : ℕ} (p : PMF (Fin K)) (w : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k * Real.log (w k / (p k).toReal)

private noncomputable def vecCE {K : ℕ} (q : PMF (Fin K)) (w : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, w k * (-Real.log (q k).toReal)

private lemma continuous_vecKL {K : ℕ} {p : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0) :
    Continuous (vecKL p) := by
  refine continuous_finset_sum_pi Finset.univ _ fun k _ ↦ ?_
  have hp_pos : 0 < (p k).toReal := ENNReal.toReal_pos (hp k) (p.apply_ne_top k)
  rw [show (fun w : Fin K → ℝ ↦ w k * Real.log (w k / (p k).toReal)) =
      fun w : Fin K → ℝ ↦ (p k).toReal * ((w k / (p k).toReal) * Real.log (w k / (p k).toReal)) by
    ext w; field_simp [hp_pos.ne']]
  exact continuous_const.mul (Real.continuous_mul_log.comp
    ((continuous_apply k : Continuous fun w : Fin K → ℝ ↦ w k).div_const (p k).toReal))

private lemma continuous_vecCE {K : ℕ} (q : PMF (Fin K)) : Continuous (vecCE q) :=
  continuous_finset_sum_pi Finset.univ _ fun k _ ↦ (continuous_apply k).mul continuous_const

private noncomputable def pmfOfSimplexVec {K : ℕ} {w : Fin K → ℝ} (hw : w ∈ simplexSet K) :
    PMF (Fin K) :=
  PMF.ofFintype (fun k : Fin K ↦ ENNReal.ofReal (w k)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw.1 k, hw.2, ENNReal.ofReal_one]

private lemma pmfOfSimplexVec_apply {K : ℕ} {w : Fin K → ℝ} (hw : w ∈ simplexSet K) (k : Fin K) :
    (pmfOfSimplexVec hw k).toReal = w k := by
  unfold pmfOfSimplexVec; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw.1 k)]

private lemma isClosed_devSet {K : ℕ} (ϕ : PMF (Fin K)) (ε : ℝ) :
    IsClosed (⋃ k : Fin K, {w : Fin K → ℝ | ε ≤ |w k - (ϕ k).toReal|}) :=
  isClosed_iUnion_of_finite fun k ↦
    isClosed_le continuous_const ((continuous_apply k).sub continuous_const).abs

private lemma pmfOfSimplexVec_ne_of_dev {K : ℕ} {w : Fin K → ℝ} (hw : w ∈ simplexSet K)
    {ϕ : PMF (Fin K)} {ε : ℝ} (hε : 0 < ε)
    (hdev : w ∈ ⋃ k : Fin K, {w : Fin K → ℝ | ε ≤ |w k - (ϕ k).toReal|}) :
    pmfOfSimplexVec hw ≠ ϕ := by
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hdev; change ε ≤ |w k₀ - (ϕ k₀).toReal| at hk₀; intro heq
  have h0 : w k₀ = (ϕ k₀).toReal := by
    simpa [pmfOfSimplexVec_apply] using congrArg (fun μ : PMF (Fin K) ↦ (μ k₀).toReal) heq
  rw [h0, sub_self, abs_zero] at hk₀; linarith

private lemma exists_pos_gap_on_compact {X : Type*} [TopologicalSpace X]
    {C : Set X} (hC : IsCompact C) {f : X → ℝ} (hf : Continuous f) {a : ℝ}
    (hgt : ∀ w ∈ C, a < f w) : ∃ c : ℝ, 0 < c ∧ ∀ w ∈ C, a + 2 * c ≤ f w := by
  by_cases hne : C.Nonempty
  · obtain ⟨w₀, hw₀, hmin⟩ := hC.exists_isMinOn hne hf.continuousOn
    refine ⟨(f w₀ - a) / 2, by linarith [hgt w₀ hw₀], fun w hw ↦ ?_⟩
    have := hmin hw; dsimp only [Set.mem_ofPred_eq] at this; linarith
  · exact ⟨1, zero_lt_one, fun w hw ↦ False.elim (hne ⟨w, hw⟩)⟩

private lemma exists_kl_gap_below_ce {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0)
    {α δ ε : ℝ} (hα : 0 ≤ α) (hε : 0 < ε)
    (hkl_eq : realKL (mismatchedTilt hp hq α) p = δ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ w ∈ simplexSet K, vecCE q w ≤ realCrossEntropy (mismatchedTilt hp hq α) q →
        (∃ k : Fin K, ε ≤ |w k - (mismatchedTilt hp hq α k).toReal|) → δ + 2 * c₀ ≤ vecKL p w := by
  set ϕ := mismatchedTilt hp hq α
  have hC1 : IsCompact (simplexSet K ∩ {w | vecCE q w ≤ realCrossEntropy ϕ q} ∩
      ⋃ k : Fin K, {w | ε ≤ |w k - (ϕ k).toReal|}) := (isCompact_simplexSet K).of_isClosed_subset
    (((isCompact_simplexSet K).isClosed.inter
      (isClosed_le (continuous_vecCE q) continuous_const)).inter (isClosed_devSet ϕ ε))
    fun _ h ↦ h.1.1
  obtain ⟨c₀, hc₀, hgap⟩ := exists_pos_gap_on_compact hC1 (continuous_vecKL hp) fun w₁ hw₁ ↦ by
    let ψ₁ := pmfOfSimplexVec hw₁.1.1
    have hψ₁_ce : realCrossEntropy ψ₁ q ≤ realCrossEntropy ϕ q := by
      have h : vecCE q w₁ ≤ realCrossEntropy ϕ q := hw₁.1.2
      rw [realCrossEntropy_def]; dsimp only [ψ₁, vecCE] at h ⊢
      simpa [pmfOfSimplexVec_apply] using h
    rw [show vecKL p w₁ = realKL ψ₁ p by
      rw [realKL_def]; dsimp only [ψ₁, vecKL]; simp [pmfOfSimplexVec_apply]]
    by_contra hle; push Not at hle
    have hψ₁_ne := pmfOfSimplexVec_ne_of_dev hw₁.1.1 hε hw₁.2
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hϕp : ϕ = p := mismatchedTilt_zero hp hq
      have hsub : ψ₁.support ⊆ p.support := fun k _ ↦ (p.mem_support_iff k).2 (hp k)
      rw [hϕp, realKL_self] at hkl_eq
      exact hψ₁_ne (((realKL_eq_zero_iff hsub).mp
        (le_antisymm (hkl_eq ▸ hle) (realKL_nonneg hsub))).trans hϕp.symm)
    · have hopt := mismatchedTilt_isOptimalKLAligned hp hq hα_pos; rw [hkl_eq] at hopt
      have hsub : ψ₁.support ⊆ p.support := fun k _ ↦ (p.mem_support_iff k).2 (hp k)
      exact hψ₁_ne (hopt.2 ψ₁ ((isOptimalKLAligned_iff_of_fullSupport_right hq δ).mpr
        ⟨hsub, hle, fun μ hμ_sub hμ ↦
          le_trans hψ₁_ce
            (((isOptimalKLAligned_iff_of_fullSupport_right hq δ).mp hopt.1).2.2 μ hμ_sub hμ)⟩))
  exact ⟨c₀, hc₀, fun w hw hce hdev ↦ hgap w ⟨⟨hw, hce⟩, Set.mem_iUnion.mpr hdev⟩⟩

private lemma exists_kl_gap_of_ne_p {K : ℕ} {p : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ lam : PMF (Fin K), (∃ k : Fin K, ε < |(lam k).toReal - (p k).toReal|) →
        2 * c₁ ≤ realKL lam p := by
  have hC0 : IsCompact (simplexSet K ∩ ⋃ k : Fin K, {w | ε ≤ |w k - (p k).toReal|}) :=
    (isCompact_simplexSet K).of_isClosed_subset
      ((isCompact_simplexSet K).isClosed.inter (isClosed_devSet p ε)) fun _ h ↦ h.1
  obtain ⟨c₁, hc₁, hgap⟩ := exists_pos_gap_on_compact hC0 (continuous_vecKL hp) fun w₀ hw₀ ↦ by
    let ψ₀ := pmfOfSimplexVec hw₀.1
    rw [show vecKL p w₀ = realKL ψ₀ p by
      rw [realKL_def]; dsimp only [ψ₀, vecKL]; simp [pmfOfSimplexVec_apply]]
    by_contra hle; push Not at hle
    have hsub : ψ₀.support ⊆ p.support := fun k _ ↦ (p.mem_support_iff k).2 (hp k)
    exact pmfOfSimplexVec_ne_of_dev hw₀.1 hε hw₀.2
      ((realKL_eq_zero_iff hsub).mp (le_antisymm hle (realKL_nonneg hsub)))
  refine ⟨c₁, hc₁, fun lam ⟨k, hk⟩ ↦ ?_⟩
  simpa [vecKL, realKL_def] using
    hgap _ ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, lam.sum_toReal_eq_one⟩, Set.mem_iUnion.mpr ⟨k, hk.le⟩⟩

private lemma exists_ce_gap_of_kl_le {K : ℕ} [NeZero K] {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) (hq : ∀ k : Fin K, q k ≠ 0) {α δ ε c₀ : ℝ}
    (hkl_gap : ∀ w ∈ simplexSet K, vecCE q w ≤ realCrossEntropy (mismatchedTilt hp hq α) q →
      (∃ k : Fin K, ε ≤ |w k - (mismatchedTilt hp hq α k).toReal|) → δ + 2 * c₀ ≤ vecKL p w)
    (hc₀ : 0 < c₀) :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ lam : PMF (Fin K), realKL lam p ≤ δ + c₀ →
      (∃ k : Fin K, ε < |(lam k).toReal - (mismatchedTilt hp hq α k).toReal|) →
      realCrossEntropy (mismatchedTilt hp hq α) q + η₀ ≤ realCrossEntropy lam q := by
  set ϕ := mismatchedTilt hp hq α
  have hC2 : IsCompact (simplexSet K ∩ {w | vecKL p w ≤ δ + c₀} ∩
      ⋃ k : Fin K, {w | ε ≤ |w k - (ϕ k).toReal|}) := (isCompact_simplexSet K).of_isClosed_subset
    (((isCompact_simplexSet K).isClosed.inter
      (isClosed_le (continuous_vecKL hp) continuous_const)).inter (isClosed_devSet ϕ ε))
    fun _ h ↦ h.1.1
  obtain ⟨c₂, hc₂, hgap⟩ := exists_pos_gap_on_compact hC2 (continuous_vecCE q) fun w₂ hw₂ ↦ by
    by_contra hle; push Not at hle
    have := hkl_gap w₂ hw₂.1.1 hle (Set.mem_iUnion.mp hw₂.2)
    have : vecKL p w₂ ≤ δ + c₀ := hw₂.1.2; linarith
  refine ⟨2 * c₂, by positivity, fun lam hkl ⟨k, hk⟩ ↦ ?_⟩
  simpa [vecCE, realCrossEntropy_def] using hgap _
    ⟨⟨⟨fun _ ↦ ENNReal.toReal_nonneg, lam.sum_toReal_eq_one⟩,
      by simpa [vecKL, realKL_def] using hkl⟩, Set.mem_iUnion.mpr ⟨k, hk.le⟩⟩

private lemma exists_interior_tilted_probe {K : ℕ} {p q : PMF (Fin K)}
    (hp : ∀ k : Fin K, p k ≠ 0) {ϕ : PMF (Fin K)} {δ η₀ : ℝ}
    (hδ : 0 < δ) (hη₀ : 0 < η₀) (hkl_bound : realKL ϕ p ≤ δ) :
    ∃ ψ : PMF (Fin K), (∀ k : Fin K, ψ k ≠ 0) ∧
      realCrossEntropy ψ q ≤ realCrossEntropy ϕ q + η₀ / 2 ∧ realKL ψ p < δ := by
  let D_ce := |realCrossEntropy p q - realCrossEntropy ϕ q| + 1
  have hD_pos : 0 < D_ce := by positivity
  let θ := min (1 / 2) (η₀ / (2 * D_ce))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hη₀ (by positivity))
  have hθ_lt_one : θ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hθ_ce : θ * |realCrossEntropy p q - realCrossEntropy ϕ q| ≤ η₀ / 2 := by
    calc θ * |realCrossEntropy p q - realCrossEntropy ϕ q|
        ≤ (η₀ / (2 * D_ce)) * D_ce :=
          mul_le_mul (min_le_right _ _) (by dsimp only [D_ce]; linarith)
            (abs_nonneg _) (by positivity)
      _ = η₀ / 2 := by field_simp [hD_pos.ne']
  have hw_nn : ∀ k : Fin K, 0 ≤ (1 - θ) * (ϕ k).toReal + θ * (p k).toReal := fun k ↦
    add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
      (mul_nonneg hθ_pos.le ENNReal.toReal_nonneg)
  let ψ : PMF (Fin K) := PMF.ofFintype
    (fun k : Fin K ↦ ENNReal.ofReal ((1 - θ) * (ϕ k).toReal + θ * (p k).toReal)) <| by
      rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hw_nn k]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, ϕ.sum_toReal_eq_one, p.sum_toReal_eq_one]
      rw [show (1 - θ) * 1 + θ * 1 = 1 by ring, ENNReal.ofReal_one]
  have hψ_apply : ∀ k : Fin K, (ψ k).toReal = (1 - θ) * (ϕ k).toReal + θ * (p k).toReal :=
    fun k ↦ by dsimp only [ψ]; rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nn k)]
  refine ⟨ψ, fun k h0 ↦ ?_, ?_, ?_⟩
  · have hpos : 0 < (ψ k).toReal := by
      rw [hψ_apply]
      linarith [mul_nonneg (by linarith : 0 ≤ 1 - θ) (ENNReal.toReal_nonneg (a := ϕ k)),
        mul_pos hθ_pos (ENNReal.toReal_pos (hp k) (p.apply_ne_top k))]
    simp [h0] at hpos
  · have hce_eq : realCrossEntropy ψ q =
        (1 - θ) * realCrossEntropy ϕ q + θ * realCrossEntropy p q := by
      rw [realCrossEntropy_def, realCrossEntropy_def, realCrossEntropy_def, Finset.mul_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hψ_apply]; ring
    have habs_le := le_abs_self (θ * (realCrossEntropy p q - realCrossEntropy ϕ q))
    rw [abs_mul, abs_of_pos hθ_pos] at habs_le; linarith
  · have hkl_le : realKL ψ p ≤ (1 - θ) * realKL ϕ p := by
      rw [realKL_def, realKL_def, Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have hp_pos := ENNReal.toReal_pos (hp k) (p.apply_ne_top k)
      let t := (ϕ k).toReal / (p k).toReal
      have hconv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (div_nonneg
        (ENNReal.toReal_nonneg (a := ϕ k)) hp_pos.le))
        (Set.mem_Ici.mpr (zero_le_one : (0 : ℝ) ≤ 1)) (by linarith : 0 ≤ 1 - θ)
        hθ_pos.le (by ring : (1 - θ) + θ = 1)
      simp only [smul_eq_mul, mul_one, Real.log_one, mul_zero, add_zero] at hconv
      rw [show (ψ k).toReal * Real.log ((ψ k).toReal / (p k).toReal) =
          (p k).toReal * (((1 - θ) * t + θ) * Real.log ((1 - θ) * t + θ)) by
          rw [hψ_apply]; dsimp only [t]; field_simp [hp_pos.ne'],
        show (1 - θ) * ((ϕ k).toReal * Real.log ((ϕ k).toReal / (p k).toReal)) =
          (p k).toReal * ((1 - θ) * (t * Real.log t)) by dsimp only [t]; field_simp [hp_pos.ne']]
      exact mul_le_mul_of_nonneg_left hconv hp_pos.le
    have hprod_le : (1 - θ) * realKL ϕ p ≤ (1 - θ) * δ :=
      mul_le_mul_of_nonneg_left hkl_bound (by linarith)
    nlinarith

private lemma mul_log_lipschitz_half {a b : ℝ} (hb_pos : 0 < b) (hb_le : b ≤ 1)
    (hab : |a - b| ≤ b / 2) :
    |a * Real.log a - b * Real.log b| ≤ |a - b| * (|Real.log (b / 2)| + 2) := by
  have ha_ge : b / 2 ≤ a := by linarith [(abs_le.mp hab).1]
  have ha_pos : 0 < a := by linarith
  have ha_le : a ≤ 2 := by linarith [(abs_le.mp hab).2, hb_pos, hb_le]
  have hbound : ∀ x ∈ Set.Icc (min a b) (max a b), ‖Real.log x + 1‖ ≤ |Real.log (b / 2)| + 2 :=
    fun x hx ↦ by
      have hx_ge : b / 2 ≤ x := le_trans (le_min ha_ge (by linarith)) hx.1
      have hx_le : x ≤ 2 := le_trans hx.2 (max_le ha_le (by linarith))
      have hx_pos : 0 < x := by linarith
      rw [Real.norm_eq_abs]
      have habs_log : |Real.log x| ≤ |Real.log (b / 2)| + 1 := by
        rcases le_or_gt x 1 with hx1 | hx1
        · have hlog_le := Real.log_nonpos hx_pos.le hx1
          have hlog_ge := Real.log_le_log (by positivity) hx_ge
          rw [abs_of_nonpos hlog_le, abs_of_nonpos (le_trans hlog_ge hlog_le)]; linarith
        · rw [abs_of_pos (Real.log_pos hx1)]
          have hlog2 : Real.log x ≤ 1 := (Real.log_le_log hx_pos hx_le).trans
            (by linarith [Real.log_le_sub_one_of_pos zero_lt_two])
          linarith [abs_nonneg (Real.log (b / 2))]
      exact (abs_add_le _ _).trans (by norm_num; linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx ↦ (by
      have hxp : 0 < x := lt_of_lt_of_le (lt_min ha_pos hb_pos) hx.1
      simpa [mul_inv_cancel₀ hxp.ne', add_comm] using
        (hasDerivAt_id' x).fun_mul (Real.hasDerivAt_log hxp.ne') :
      HasDerivAt (fun t : ℝ ↦ t * Real.log t) (Real.log x + 1) x).hasDerivWithinAt)
    hbound (convex_Icc _ _) (Set.left_mem_Icc.mpr min_le_max) (Set.right_mem_Icc.mpr min_le_max)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
  rcases le_total a b with h | h
  · simp only [min_eq_left h, max_eq_right h] at hmvt
    rw [abs_sub_comm, abs_sub_comm a b]; exact hmvt.trans_eq (mul_comm _ _)
  · simp only [min_eq_right h, max_eq_left h] at hmvt; exact hmvt.trans_eq (mul_comm _ _)

private lemma sanov_crossEntropy_lt_lower_bound {K m : ℕ} [NeZero K] (hm : 1 ≤ m)
    {p q ψ : PMF (Fin K)} (hp : ∀ k : Fin K, p k ≠ 0) (hψ : ∀ k : Fin K, ψ k ≠ 0)
    {H_thresh δ_mid : ℝ}
    (hm_half : ∀ k : Fin K, (Fintype.card (Fin K) : ℝ) / (m : ℝ) ≤ (ψ k).toReal / 2)
    (hce_gap : realCrossEntropy ψ q + ((Fintype.card (Fin K) : ℝ) / (m : ℝ)) *
      (∑ k : Fin K, |Real.log (q k).toReal|) < H_thresh)
    (hkl_gap : realKL ψ p + ((Fintype.card (Fin K) : ℝ) / (m : ℝ)) *
      (∑ k : Fin K, (|Real.log ((ψ k).toReal / 2)| + |Real.log (p k).toReal| + 2)) ≤ δ_mid) :
    ((m + 1 : ℝ) ^ K)⁻¹ * Real.exp (-(m : ℝ) * δ_mid) ≤
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
          realCrossEntropy (seqType hm y) q < H_thresh), (pmfPi m p y).toReal := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n + 1 := ⟨m - 1, by omega⟩
  let pProb : ProbabilityMeasure (Fin K) := ⟨p.toMeasure, PMF.toMeasure.isProbabilityMeasure p⟩
  let ψProb : ProbabilityMeasure (Fin K) := ⟨ψ.toMeasure, PMF.toMeasure.isProbabilityMeasure ψ⟩
  obtain ⟨ν_n, hν_emp, _, hν_l1⟩ :=
    TauCeti.Probability.exists_empiricalTypes_absolutelyContinuous_l1_le ψProb n
  have hψProb_apply : ∀ a : Fin K, (ψProb : Measure (Fin K)).real {a} = (ψ a).toReal :=
    fun a ↦ by
      rw [measureReal_def]
      exact congrArg ENNReal.toReal (ψ.toMeasure_apply_singleton a (measurableSet_singleton a))
  have hpProb_apply : ∀ a : Fin K, (pProb : Measure (Fin K)).real {a} = (p a).toReal :=
    fun a ↦ by
      rw [measureReal_def]
      exact congrArg ENNReal.toReal (p.toMeasure_apply_singleton a (measurableSet_singleton a))
  have hν_real_bound : ∀ k : Fin K,
      |(ν_n : Measure (Fin K)).real {k} - (ψ k).toReal| ≤
        (Fintype.card (Fin K) : ℝ) / ((n + 1 : ℕ) : ℝ) := fun k ↦ by
    have hsingle := Finset.single_le_sum
      (f := fun a : Fin K ↦ |(ν_n : Measure (Fin K)).real {a} - (ψProb : Measure (Fin K)).real {a}|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)
    simp only [hψProb_apply] at hsingle hν_l1
    exact (hsingle.trans hν_l1).trans_eq (by push_cast; rfl)
  have hν_ce_lt : ∀ x ∈ TauCeti.Probability.typeClass n ν_n,
      realCrossEntropy (seqType hm x) q < H_thresh := fun x hx ↦ by
    have htype_eq : ∀ k : Fin K, (seqType hm x k).toReal = (ν_n : Measure (Fin K)).real {k} :=
      fun k ↦ by
        rw [← (hx : TauCeti.Probability.empiricalMeasureOfFintype x = ν_n), seqType_apply,
          measureReal_def,
          TauCeti.Probability.empiricalMeasureOfFintype_apply (measurableSet_singleton k),
          Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
          ENNReal.toReal_sum (fun _ _ ↦ by simp [Set.indicator]; split_ifs <;> norm_num),
          Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by
          by_cases hik : x i = k <;> simp [hik, Set.indicator]
    have hdiff : |realCrossEntropy (seqType hm x) q - realCrossEntropy ψ q| ≤
        ((Fintype.card (Fin K) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (∑ k : Fin K, |Real.log (q k).toReal|) := by
      rw [realCrossEntropy_def, realCrossEntropy_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [← sub_mul, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_right (htype_eq k ▸ hν_real_bound k) (abs_nonneg _)
    linarith [(abs_le.mp hdiff).2]
  have hsanov_le : TauCeti.Probability.sanovRate pProb ν_n ≤ ENNReal.ofReal δ_mid := by
    rw [TauCeti.Probability.sanovRate_def,
      TauCeti.klDiv_eq_ofReal_sum_log_singleton (fun k hk ↦ by
        apply hp k; simpa [pProb, p.toMeasure_apply_singleton] using hk)]
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one, add_sub_cancel_right]
    simp only [← measureReal_def]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdiff : |(∑ k : Fin K, (ν_n : Measure (Fin K)).real {k} *
          Real.log ((ν_n : Measure (Fin K)).real {k} / (pProb : Measure (Fin K)).real {k})) -
        realKL ψ p| ≤
        ((Fintype.card (Fin K) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
          (∑ k : Fin K, (|Real.log ((ψ k).toReal / 2)| + |Real.log (p k).toReal| + 2)) := by
      rw [realKL_def, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      simp only [hpProb_apply]
      set a := (ν_n : Measure (Fin K)).real {k}; set b := (ψ k).toReal; set c := (p k).toReal
      have hb_pos := ENNReal.toReal_pos (hψ k) (ψ.apply_ne_top k)
      have hc_pos := ENNReal.toReal_pos (hp k) (p.apply_ne_top k)
      have hab : |a - b| ≤ b / 2 := (hν_real_bound k).trans (hm_half k)
      have ha_pos : 0 < a := by linarith [(abs_le.mp hab).1]
      rw [show a * Real.log (a / c) - b * Real.log (b / c) =
          (a * Real.log a - b * Real.log b) - (a - b) * Real.log c by
        rw [Real.log_div ha_pos.ne' hc_pos.ne', Real.log_div hb_pos.ne' hc_pos.ne']; ring]
      calc |(a * Real.log a - b * Real.log b) - (a - b) * Real.log c|
          ≤ |a * Real.log a - b * Real.log b| + |(a - b) * Real.log c| := abs_sub _ _
        _ ≤ |a - b| * (|Real.log (b / 2)| + 2) + |a - b| * |Real.log c| := by
            rw [abs_mul]; exact add_le_add_left (mul_log_lipschitz_half hb_pos
              (ENNReal.toReal_mono ENNReal.one_ne_top (ψ.coe_le_one k)) hab) _
        _ ≤ ((Fintype.card (Fin K) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
              (|Real.log (b / 2)| + |Real.log c| + 2) := by
            nlinarith [hν_real_bound k, abs_nonneg (Real.log (b / 2)), abs_nonneg (Real.log c)]
    linarith [(abs_le.mp hdiff).2]
  have hpi_low := TauCeti.Probability.inv_pow_mul_exp_neg_mul_sanovRate_le_pi_typeClass pProb hν_emp
  let F_set := Finset.univ.filter (fun y : Fin (n + 1) → Fin K ↦
    realCrossEntropy (seqType hm y) q < H_thresh)
  have hpi_mono : Measure.pi (fun _ : Fin (n + 1) ↦ (pProb : Measure (Fin K)))
      (TauCeti.Probability.typeClass n ν_n) ≤
      ENNReal.ofReal (∑ y ∈ F_set, (pmfPi (n + 1) p y).toReal) := by
    refine (measure_mono fun x hx ↦ Finset.mem_coe.mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hν_ce_lt x hx⟩)).trans_eq ?_
    rw [show (F_set : Set (Fin (n + 1) → Fin K)) = ⋃ y ∈ F_set, ({y} : Set _) by ext x; simp,
      measure_biUnion_finset (fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab)
        (fun _ _ ↦ measurableSet_singleton _),
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Measure.pi_singleton, pmfPi_apply_toReal,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
    exact Finset.prod_congr rfl fun i _ ↦ by
      simp [pProb, p.toMeasure_apply_singleton, ENNReal.ofReal_toReal (p.apply_ne_top _)]
  have hδ_nn : 0 ≤ δ_mid := by
    have := realKL_nonneg (p := ψ) (q := p) fun k _ ↦ (p.mem_support_iff k).2 (hp k)
    have : 0 ≤ ((Fintype.card (Fin K) : ℝ) / ((n + 1 : ℕ) : ℝ)) *
        (∑ k : Fin K, (|Real.log ((ψ k).toReal / 2)| + |Real.log (p k).toReal| + 2)) := by
      positivity
    linarith
  let r := (TauCeti.Probability.sanovRate pProb ν_n).toReal
  have hr_eq : TauCeti.Probability.sanovRate pProb ν_n = ENNReal.ofReal r :=
    (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsanov_le)).symm
  have hr_le : r ≤ δ_mid := (ENNReal.ofReal_le_ofReal_iff hδ_nn).mp (hr_eq ▸ hsanov_le)
  have h_exp_le : ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * δ_mid)) ≤
      EReal.exp (-((n + 1 : ℝ) : EReal) * (TauCeti.Probability.sanovRate pProb ν_n : EReal)) := by
    rw [hr_eq, EReal.coe_ennreal_ofReal, max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_neg,
      ← EReal.coe_mul, EReal.exp_coe]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := Nat.cast_nonneg _; push_cast; nlinarith
  have hbase_pos : (0 : ℝ) < ((n + 1 : ℕ) + 1 : ℝ) := by positivity
  have h_base : ((n + 2 : ℝ≥0∞) ^ Fintype.card (Fin K))⁻¹ =
      ENNReal.ofReal ((((n + 1 : ℕ) + 1 : ℝ) ^ K)⁻¹) := by
    rw [Fintype.card_fin, ENNReal.ofReal_inv_of_pos (pow_pos hbase_pos K),
      ENNReal.ofReal_pow hbase_pos.le, show ((n + 1 : ℕ) + 1 : ℝ) = ((n + 2 : ℕ) : ℝ) by
      push_cast; ring, ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_ofNat]
  refine (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)).mp ?_
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hbase_pos.le K)), ← h_base]
  exact (mul_le_mul_of_nonneg_left h_exp_le bot_le).trans (hpi_low.trans hpi_mono)

private lemma tendsto_poly_mul_exp_neg {K : ℕ} {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ K * Real.exp (-c * (m : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ K * Real.exp (-c * x)) atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (K : ℝ) c hc).congr'
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _; rw [Real.rpow_natCast])
  have h2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ K * Real.exp (-c * ((m : ℝ) + 1))) atTop (𝓝 0) :=
    h1.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  refine (by simpa using tendsto_const_nhds.mul h2 :
    Tendsto (fun m : ℕ ↦ Real.exp c * (((m : ℝ) + 1) ^ K * Real.exp (-c * ((m : ℝ) + 1))))
      atTop (𝓝 0)).congr fun m ↦ by
    rw [← mul_assoc, mul_comm (Real.exp c), mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_const_add_div_natCast (a b C : ℝ) :
    Tendsto (fun m : ℕ ↦ a + (b / (m : ℝ)) * C) atTop (𝓝 a) := by
  simpa using (tendsto_const_nhds (x := a)).add
    (((tendsto_const_nhds (x := b)).div_atTop tendsto_natCast_atTop_atTop).mul
      (tendsto_const_nhds (x := C)))

private lemma sum_bestOfNPMF_filter_type_eq_le {K m : ℕ} (hm : 1 ≤ m) {p q : PMF (Fin K)}
    (hq : ∀ k : Fin K, q k ≠ 0) (δ : ℝ) [DecidableEq (PMF (Fin K))] (lam : PMF (Fin K)) :
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
      (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal ≤
    (bestOfNSampleCount δ m : ℝ) *
      (∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
        (pmfPi m p y).toReal) := by
  classical
  have hpow_le : (1 - ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
        realCrossEntropy (seqType hm y) q < realCrossEntropy lam q),
      (pmfPi m p y).toReal) ^ (bestOfNSampleCount δ m - 1) ≤ 1 := by
    refine pow_le_one₀ ?_ ?_
    · linarith [sum_pmfPi_filter_le_one m p
        (fun y : Fin m → Fin K ↦ realCrossEntropy (seqType hm y) q < realCrossEntropy lam q)]
    · linarith [Finset.sum_nonneg (s := Finset.univ.filter (fun y : Fin m → Fin K ↦
        realCrossEntropy (seqType hm y) q < realCrossEntropy lam q))
        (fun y _ ↦ ENNReal.toReal_nonneg (a := pmfPi m p y))]
  exact (bestOfNPMF_seqType_eq_le hm (one_le_bestOfNSampleCount δ m) hq (p := p) lam).trans
    (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)) hpow_le)

private lemma union_bound_type_deviation {K m : ℕ} (hm : 1 ≤ m) (p q ϕ : PMF (Fin K))
    (δ ε c : ℝ) [DecidableEq (PMF (Fin K))] :
    (∀ lam : PMF (Fin K), IsMGrained m lam →
      (∃ k : Fin K, ε < |(lam k).toReal - (ϕ k).toReal|) →
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal ≤
      Real.exp (-c * (m : ℝ))) →
    ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
      ∃ k : Fin K, ε < |(seqType hm y k).toReal - (ϕ k).toReal|),
      (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal ≤
    ((m : ℝ) + 1) ^ K * Real.exp (-c * (m : ℝ)) := by
  classical
  intro h_each
  obtain ⟨S, hS_mem, hS_card⟩ := exists_finset_isMGrained_card_le K m hm
  let S_bad := S.filter fun lam : PMF (Fin K) ↦
    IsMGrained m lam ∧ ∃ k : Fin K, ε < |(lam k).toReal - (ϕ k).toReal|
  have hpart : (Finset.univ.filter (fun y : Fin m → Fin K ↦
        ∃ k : Fin K, ε < |(seqType hm y k).toReal - (ϕ k).toReal|)) =
      S_bad.biUnion (fun lam : PMF (Fin K) ↦
        Finset.univ.filter fun y : Fin m → Fin K ↦ seqType hm y = lam) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, S_bad]
    exact ⟨fun h ↦ ⟨seqType hm y, ⟨hS_mem _ (seqType_isMGrained hm y), seqType_isMGrained hm y, h⟩,
      rfl⟩, fun ⟨_, ⟨_, _, h⟩, heq⟩ ↦ heq ▸ h⟩
  rw [hpart, Finset.sum_biUnion (fun a _ b _ hab ↦
    Finset.disjoint_filter.mpr fun y _ h1 h2 ↦ hab (h1.symm.trans h2))]
  refine (Finset.sum_le_sum fun lam hlam ↦ (h_each lam (Finset.mem_filter.mp hlam).2.1
    (Finset.mem_filter.mp hlam).2.2 : _ ≤ Real.exp (-c * (m : ℝ)))).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.card_filter_le _ _).trans hS_card)
    (Real.exp_nonneg _)

private lemma tendsto_type_deviation_pos_delta {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q) (ϕ : PMF (Fin K))
    {δ ε c c₀ η₀ : ℝ}
    (hδ_pos : 0 < δ) (hc_le_c₀ : c ≤ c₀) (hc_le1 : c ≤ 1) (hη₀ : 0 < η₀)
    (hϕ_kl : realKL ϕ p ≤ δ)
    [DecidableEq (PMF (Fin K))]
    (h_case1 : ∀ m : ℕ, (hm : 1 ≤ m) → ∀ lam : PMF (Fin K), δ + c ≤ realKL lam p →
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal ≤
      Real.exp (-c * (m : ℝ)))
    (hce_gap : ∀ lam : PMF (Fin K), realKL lam p ≤ δ + c₀ →
      (∃ k : Fin K, ε < |(lam k).toReal - (ϕ k).toReal|) →
      realCrossEntropy ϕ q + η₀ ≤ realCrossEntropy lam q) :
    ∀ᶠ m : ℕ in atTop,
      (if hm : 1 ≤ m then
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
          ∃ k : Fin K, ε < |(seqType hm y k).toReal - (ϕ k).toReal|),
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
      else 0) ≤ ((m : ℝ) + 1) ^ K * Real.exp (-c * (m : ℝ)) := by
  classical
  obtain ⟨ψ, hψ_supp, hψ_ce, hψ_kl⟩ :=
    exists_interior_tilted_probe (q := q) hp.apply_ne_zero hδ_pos hη₀ hϕ_kl
  let δ_mid : ℝ := (realKL ψ p + δ) / 2
  let γ : ℝ := δ - δ_mid
  have hγ_pos : 0 < γ := by dsimp only [γ, δ_mid]; linarith
  have hδ_mid_gt : realKL ψ p < δ_mid := by dsimp only [δ_mid]; linarith
  have ht0 : Tendsto (fun m : ℕ ↦ (Fintype.card (Fin K) : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hexp_top : Tendsto (fun m : ℕ ↦ Real.exp ((m : ℝ) * δ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ_pos)
  have hlin_exp : Tendsto (fun m : ℕ ↦ (δ + 1) * ((m : ℝ) * Real.exp (-(γ / 2) * (m : ℝ))))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ 1) * Real.exp (-(γ / 2) * (m : ℝ))) atTop (𝓝 0) :=
      squeeze_zero (fun m ↦ by positivity)
        (fun m ↦ by gcongr; exact le_add_of_nonneg_right zero_le_one)
        (tendsto_poly_mul_exp_neg (K := 1) (half_pos hγ_pos))
    simpa [pow_one] using tendsto_const_nhds.mul h1
  let C_ce : ℝ := ∑ k : Fin K, |Real.log (q k).toReal|
  let C_kl : ℝ := ∑ k : Fin K, (|Real.log ((ψ k).toReal / 2)| + |Real.log (p k).toReal| + 2)
  filter_upwards [eventually_ge_atTop 1, eventually_all.mpr fun k : Fin K ↦ ht0.eventually
      (ge_mem_nhds (half_pos (ENNReal.toReal_pos (hψ_supp k) (ψ.apply_ne_top k)))),
    (tendsto_const_add_div_natCast (realCrossEntropy ψ q)
        (Fintype.card (Fin K) : ℝ) C_ce).eventually
      (gt_mem_nhds (by linarith : realCrossEntropy ψ q < realCrossEntropy ϕ q + η₀)),
    (tendsto_const_add_div_natCast (realKL ψ p) (Fintype.card (Fin K) : ℝ) C_kl).eventually
      (ge_mem_nhds hδ_mid_gt),
    hexp_top.eventually (eventually_ge_atTop 4),
    (tendsto_poly_mul_exp_neg (K := K) (half_pos hγ_pos)).eventually
      (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
    hlin_exp.eventually (ge_mem_nhds zero_lt_one)] with
    m hm hm_half hm_ce hm_kl hexp4 hpoly_le hlin_le
  simp only [hm, ↓reduceDIte]
  have hm_N : Real.exp ((m : ℝ) * δ) / 2 ≤ (bestOfNSampleCount δ m - 1 : ℝ) := by
    have := Nat.sub_one_lt_floor (Real.exp ((m : ℝ) * δ))
    have hN_ge : (Nat.floor (Real.exp ((m : ℝ) * δ)) : ℝ) ≤ (bestOfNSampleCount δ m : ℝ) := by
      rw [bestOfNSampleCount_def, Nat.cast_max]; exact le_max_right _ _
    linarith [hexp4]
  have hm_exp : (δ + 1) * (m : ℝ) ≤
      (1 / 2 : ℝ) * (((m : ℝ) + 1) ^ K)⁻¹ * Real.exp ((m : ℝ) * γ) := by
    have hpos_pow : 0 < ((m : ℝ) + 1) ^ K := by positivity
    have hexp_inv : Real.exp (-(γ / 2) * (m : ℝ)) = (Real.exp ((γ / 2) * (m : ℝ)))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hexp_inv, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at hpoly_le
    rw [hexp_inv, ← div_eq_mul_inv, ← mul_div_assoc, div_le_one (Real.exp_pos _)] at hlin_le
    have hinv_ge : 1 ≤ (1 / 2 : ℝ) * (((m : ℝ) + 1) ^ K)⁻¹ * Real.exp ((γ / 2) * (m : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right (by linarith : ((m : ℝ) + 1) ^ K ≤
        (1 / 2 : ℝ) * Real.exp ((γ / 2) * (m : ℝ))) hpos_pow.le
      rw [div_self hpos_pow.ne'] at hdiv
      linarith [show ((1 / 2 : ℝ) * Real.exp ((γ / 2) * (m : ℝ))) / ((m : ℝ) + 1) ^ K =
        (1 / 2 : ℝ) * (((m : ℝ) + 1) ^ K)⁻¹ * Real.exp ((γ / 2) * (m : ℝ)) by ring]
    have hmul := mul_le_mul_of_nonneg_right hinv_ge (Real.exp_nonneg ((γ / 2) * (m : ℝ)))
    have hsplit_exp : Real.exp ((m : ℝ) * γ) =
        Real.exp ((γ / 2) * (m : ℝ)) * Real.exp ((γ / 2) * (m : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [one_mul] at hmul; linarith [show
      ((1 / 2 : ℝ) * (((m : ℝ) + 1) ^ K)⁻¹ * Real.exp ((γ / 2) * (m : ℝ))) *
        Real.exp ((γ / 2) * (m : ℝ)) =
      (1 / 2 : ℝ) * (((m : ℝ) + 1) ^ K)⁻¹ * Real.exp ((m : ℝ) * γ) by rw [hsplit_exp]; ring]
  refine union_bound_type_deviation hm p q ϕ δ ε c fun lam _ hdev ↦ ?_
  by_cases hkl_ge : δ + c₀ ≤ realKL lam p
  · exact h_case1 m hm lam (by linarith)
  · push Not at hkl_ge
    have hsanov := sanov_crossEntropy_lt_lower_bound hm hp.apply_ne_zero hψ_supp hm_half
      (lt_of_lt_of_le hm_ce (hce_gap lam hkl_ge.le hdev)) hm_kl
    set u := ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
        realCrossEntropy (seqType hm y) q < realCrossEntropy lam q), (pmfPi m p y).toReal
    have hu_le1 : u ≤ 1 := sum_pmfPi_filter_le_one m p _
    have hpow_exp : (1 - u) ^ (bestOfNSampleCount δ m - 1) ≤
        Real.exp (-u * ((bestOfNSampleCount δ m - 1 : ℕ) : ℝ)) :=
      (pow_le_pow_left₀ (sub_nonneg.mpr hu_le1)
        (show 1 - u ≤ Real.exp (-u) by linarith [Real.add_one_le_exp (-u)])
        _).trans_eq (by rw [← Real.exp_nat_mul, mul_comm])
    have huN_ge : (1 / 2 : ℝ) * (((m : ℝ) + 1) ^ K)⁻¹ * Real.exp ((m : ℝ) * γ) ≤
        u * ((bestOfNSampleCount δ m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (one_le_bestOfNSampleCount δ m), Nat.cast_one]
      calc (1 / 2 : ℝ) * (((m : ℝ) + 1) ^ K)⁻¹ * Real.exp ((m : ℝ) * γ)
          = ((((m : ℝ) + 1) ^ K)⁻¹ * Real.exp (-(m : ℝ) * δ_mid)) *
              (Real.exp ((m : ℝ) * δ) / 2) := by
            rw [show Real.exp ((m : ℝ) * γ) =
                Real.exp (-(m : ℝ) * δ_mid) * Real.exp ((m : ℝ) * δ) by
              rw [← Real.exp_add]; congr 1; dsimp only [γ]; ring]; ring
        _ ≤ u * ((bestOfNSampleCount δ m : ℝ) - 1) := mul_le_mul hsanov hm_N (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
    calc ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
            (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
        ≤ (bestOfNSampleCount δ m : ℝ) * 1 *
            Real.exp (-u * ((bestOfNSampleCount δ m - 1 : ℕ) : ℝ)) :=
          (bestOfNPMF_seqType_eq_le hm (one_le_bestOfNSampleCount δ m)
            hq.apply_ne_zero (p := p) lam).trans (mul_le_mul
            (mul_le_mul_of_nonneg_left (sum_pmfPi_filter_le_one m p _) (Nat.cast_nonneg _))
            hpow_exp (pow_nonneg (sub_nonneg.mpr hu_le1) _) (by positivity))
      _ ≤ Real.exp ((m : ℝ) * δ) * Real.exp (-(δ + 1) * (m : ℝ)) := by
          rw [mul_one]
          exact mul_le_mul (bestOfNSampleCount_le_exp hδ_pos.le m)
            (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) (Real.exp_nonneg _)
      _ ≤ Real.exp (-c * (m : ℝ)) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith

/-- Tilt-parameterized form of Lemma 7 (`lemma:type_convergence`): for any tilt $\alpha \ge 0$
with KL divergence $\delta = D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p)$ and
$N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$, the empirical type $t(Y^m)$ of a best-of-$N(m)$
sequence $Y^m \sim \pi_{N(m)}^m$ converges in probability to $\phi = T(q, p, \alpha)$ as
$m \to \infty$. -/
theorem tendsto_bestOfNPMF_type_deviation_of_tilt {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    {α : ℝ} (hα0 : 0 ≤ α) {ε : ℝ} (hε : 0 < ε) :
    let ϕ := mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α
    let δ := realKL ϕ p
    Tendsto (fun m : ℕ ↦
      if hm : 1 ≤ m then
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
          ∃ k : Fin K, ε < |(seqType hm y k).toReal - (ϕ k).toReal|),
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
      else 0) atTop (𝓝 0) := by
  classical
  intro ϕ δ
  have hδ0 : 0 ≤ δ := realKL_nonneg fun k _ ↦ (p.mem_support_iff k).2 (hp.apply_ne_zero k)
  obtain ⟨c₀, hc₀, hkl_gap⟩ := exists_kl_gap_below_ce hp.apply_ne_zero hq.apply_ne_zero hα0 hε rfl
  obtain ⟨c₁, hc₁, hkl_gap0⟩ := exists_kl_gap_of_ne_p hp.apply_ne_zero hε
  obtain ⟨η₀, hη₀, hce_gap⟩ := exists_ce_gap_of_kl_le hp.apply_ne_zero hq.apply_ne_zero hkl_gap hc₀
  let c := min (min c₀ c₁) 1
  have hc_pos : 0 < c := lt_min (lt_min hc₀ hc₁) zero_lt_one
  have hc_le_c₀ : c ≤ c₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hc_le_c₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have h_case1 : ∀ m : ℕ, (hm : 1 ≤ m) → ∀ lam : PMF (Fin K), δ + c ≤ realKL lam p →
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal ≤
      Real.exp (-c * (m : ℝ)) := fun m hm lam hkl ↦ by
    refine ((sum_bestOfNPMF_filter_type_eq_le hm hq.apply_ne_zero (p := p) δ lam).trans
      (mul_le_mul (bestOfNSampleCount_le_exp hδ0 m)
        (pmfPi_prob_seqType_eq_le_exp_neg_kl hm hp.apply_ne_zero lam)
        (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Real.exp_nonneg _))).trans ?_
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; nlinarith
  have h_nn : ∀ m : ℕ, 0 ≤ if hm : 1 ≤ m then
      ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
        ∃ k : Fin K, ε < |(seqType hm y k).toReal - (ϕ k).toReal|),
        (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
    else 0 := fun m ↦ by
      split_ifs; exacts [Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, le_rfl]
  refine squeeze_zero' (Eventually.of_forall h_nn) ?_ (tendsto_poly_mul_exp_neg (K := K) hc_pos)
  rcases eq_or_lt_of_le hδ0 with hδ_zero | hδ_pos
  · filter_upwards [eventually_ge_atTop 1] with m hm; simp only [hm, ↓reduceDIte]
    have h_case1_zero : ∀ lam : PMF (Fin K), c ≤ realKL lam p →
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal ≤
        Real.exp (-c * (m : ℝ)) := fun lam hkl ↦
      h_case1 m hm lam (by linarith)
    refine union_bound_type_deviation hm p q ϕ δ ε c fun lam _ hdev ↦ ?_
    have hϕp : ϕ = p := (realKL_eq_zero_iff fun k _ ↦
      (p.mem_support_iff k).2 (hp.apply_ne_zero k)).mp hδ_zero.symm
    exact h_case1_zero lam (by linarith [hkl_gap0 lam (hϕp ▸ hdev)])
  · exact tendsto_type_deviation_pos_delta hp hq ϕ hδ_pos hc_le_c₀ (min_le_right _ _)
      hη₀ le_rfl h_case1 hce_gap

/-- Lemma 7 (`lemma:type_convergence`, `main.tex:986-992`, Appendix C `main.tex:1442-1512`):
under Assumptions 1–2, for $0 \le \delta < -\log p(k_{\max})$ and
$N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$, there is a unique tilt $\alpha(\delta) \ge 0$
with $D_{\mathrm{KL}}(T(q, p, \alpha(\delta)) \Vert p) = \delta$, and the empirical type $t(Y^m)$
of a best-of-$N(m)$ sequence $Y^m \sim \pi_{N(m)}^m$ converges in probability to
$\phi_\delta = T(q, p, \alpha(\delta))$ as $m \to \infty$. -/
theorem tendsto_bestOfNPMF_type_deviation {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδmax : δ < -Real.log (p kmax).toReal)
    {ε : ℝ} (hε : 0 < ε) :
    ∃! α : ℝ, 0 ≤ α ∧
      realKL (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α) p = δ ∧
      Tendsto (fun m : ℕ ↦
        if hm : 1 ≤ m then
          ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
            ∃ k : Fin K, ε < |(seqType hm y k).toReal -
              (mismatchedTilt hp.apply_ne_zero hq.apply_ne_zero α k).toReal|),
            (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
        else 0) atTop (𝓝 0) := by
  obtain ⟨α, ⟨hα0, hα_eq⟩, hα_uniq⟩ :=
    existsUnique_tiltParameter hp.apply_ne_zero hq.apply_ne_zero kmax hkmax hδ0 hδmax
  refine ⟨α, ⟨hα0, hα_eq, ?_⟩, fun β ⟨hβ0, hβ_eq, _⟩ ↦ hα_uniq β ⟨hβ0, hβ_eq⟩⟩
  have hdev := tendsto_bestOfNPMF_type_deviation_of_tilt hp hq hα0 hε
  dsimp only at hdev
  rwa [hα_eq] at hdev

/-- Saturated regime of Lemma 7 (`lemma:type_convergence`, `main.tex:986-992`): when
$\delta \ge -\log p(k_{\max})$ (where the unique optimal KL-aligned model is $\delta_{k_{\max}}$),
the empirical type $t(Y^m)$ of $Y^m \sim \pi_{N(m)}^m$
($N(m) = \max(1, \lfloor e^{m\delta} \rfloor)$) still converges in probability to
$\delta_{k_{\max}}$ as $m \to \infty$. -/
theorem tendsto_bestOfNPMF_type_deviation_of_ge {K : ℕ} [NeZero K] {ζ : ℝ} {p q : PMF (Fin K)}
    (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ : -Real.log (p kmax).toReal ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦
      if hm : 1 ≤ m then
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
          ∃ k : Fin K, ε < |(seqType hm y k).toReal - (PMF.pure kmax k).toReal|),
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
      else 0) atTop (𝓝 0) := by
  classical
  by_cases hK : 2 ≤ K
  · have hp_pos := hp.apply_toReal_pos kmax
    have hp_lt1 := hp.apply_toReal_lt_one hK kmax
    have hlog_neg : Real.log (p kmax).toReal < 0 := Real.log_neg hp_pos hp_lt1
    have hδ_pos : 0 < δ := lt_of_lt_of_le (neg_pos.mpr hlog_neg) hδ
    let S_ne : Finset (Fin K) := Finset.univ.erase kmax
    have hS_ne : S_ne.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ kmax),
        Finset.card_univ, Fintype.card_fin]
      omega
    let gap : Fin K → ℝ := fun k ↦ (-Real.log (q k).toReal) - (-Real.log (q kmax).toReal)
    let Δq : ℝ := S_ne.inf' hS_ne gap
    have hΔq_pos : 0 < Δq := by
      rw [Finset.lt_inf'_iff]
      intro k hk
      have hkne : k ≠ kmax := (Finset.mem_erase.mp hk).1
      have hq_pos := hq.apply_toReal_pos k
      dsimp only [gap]
      linarith [Real.log_lt_log hq_pos (hkmax k hkne)]
    have hη₀ : 0 < ε * Δq := mul_pos hε hΔq_pos
    have hpure_kl : realKL (PMF.pure kmax) p ≤ δ := by
      have heq : realKL (PMF.pure kmax) p = -Real.log (p kmax).toReal := by
        rw [realKL_def, Finset.sum_eq_single kmax]
        · simp [PMF.pure_apply, Real.log_inv]
        · intro z _ hzk; simp [PMF.pure_apply, hzk]
        · intro h; exact (h (Finset.mem_univ kmax)).elim
      exact heq.le.trans hδ
    have hpure_ce : realCrossEntropy (PMF.pure kmax) q = -Real.log (q kmax).toReal := by
      rw [realCrossEntropy_def, Finset.sum_eq_single kmax]
      · simp [PMF.pure_apply]
      · intro z _ hzk; simp [PMF.pure_apply, hzk]
      · intro h; exact (h (Finset.mem_univ kmax)).elim
    have hce_gap : ∀ lam : PMF (Fin K), realKL lam p ≤ δ + 1 →
        (∃ k : Fin K, ε < |(lam k).toReal - (PMF.pure kmax k).toReal|) →
        realCrossEntropy (PMF.pure kmax) q + ε * Δq ≤ realCrossEntropy lam q := by
      intro lam _ ⟨k, hk⟩
      have hsum_ne : ∑ j ∈ S_ne, (lam j).toReal = 1 - (lam kmax).toReal := by
        have h1 := lam.sum_toReal_eq_one
        rw [← Finset.add_sum_erase Finset.univ (fun j : Fin K ↦ (lam j).toReal)
          (Finset.mem_univ kmax)] at h1
        dsimp only [S_ne]
        linarith
      have heps_lt : ε ≤ ∑ j ∈ S_ne, (lam j).toReal := by
        by_cases hkk : k = kmax
        · subst hkk
          have hle1 : (lam k).toReal ≤ 1 :=
            ENNReal.toReal_mono ENNReal.one_ne_top (lam.coe_le_one k)
          simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one] at hk
          rw [abs_of_nonpos (by linarith)] at hk
          linarith
        · have hmem : k ∈ S_ne := Finset.mem_erase.mpr ⟨hkk, Finset.mem_univ k⟩
          simp only [PMF.pure_apply, hkk, ↓reduceIte, ENNReal.toReal_zero, sub_zero,
            abs_of_nonneg ENNReal.toReal_nonneg] at hk
          have hle_sum : (lam k).toReal ≤ ∑ j ∈ S_ne, (lam j).toReal :=
            Finset.single_le_sum (fun _ _ ↦ ENNReal.toReal_nonneg) hmem
          linarith
      have hce_diff : realCrossEntropy lam q - realCrossEntropy (PMF.pure kmax) q =
          ∑ j ∈ S_ne, (lam j).toReal * gap j := by
        rw [hpure_ce, realCrossEntropy_def]
        calc (∑ j : Fin K, (lam j).toReal * (-Real.log (q j).toReal)) -
              (-Real.log (q kmax).toReal)
            = (∑ j : Fin K, (lam j).toReal * (-Real.log (q j).toReal)) -
                (∑ j : Fin K, (lam j).toReal) * (-Real.log (q kmax).toReal) := by
              rw [lam.sum_toReal_eq_one, one_mul]
          _ = ∑ j : Fin K, (lam j).toReal * gap j := by
              rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [gap]; ring
          _ = ∑ j ∈ S_ne, (lam j).toReal * gap j := by
              have h_er := Finset.add_sum_erase Finset.univ
                (fun j : Fin K ↦ (lam j).toReal * gap j) (Finset.mem_univ kmax)
              have h0 : (lam kmax).toReal * gap kmax = 0 := by simp [gap]
              rw [h0, zero_add] at h_er
              exact h_er.symm
      have hsum_ge : (∑ j ∈ S_ne, (lam j).toReal) * Δq ≤ ∑ j ∈ S_ne, (lam j).toReal * gap j := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
          (Finset.inf'_le gap hj) ENNReal.toReal_nonneg
      nlinarith
    have h_case1 : ∀ m : ℕ, (hm : 1 ≤ m) → ∀ lam : PMF (Fin K), δ + 1 ≤ realKL lam p →
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦ seqType hm y = lam),
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal ≤
        Real.exp (-1 * (m : ℝ)) := fun m hm lam hkl ↦ by
      refine ((sum_bestOfNPMF_filter_type_eq_le hm hq.apply_ne_zero (p := p) δ lam).trans
        (mul_le_mul (bestOfNSampleCount_le_exp hδ_pos.le m)
          (pmfPi_prob_seqType_eq_le_exp_neg_kl hm hp.apply_ne_zero lam)
          (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (Real.exp_nonneg _))).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    have h_nn : ∀ m : ℕ, 0 ≤ if hm : 1 ≤ m then
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
          ∃ k : Fin K, ε < |(seqType hm y k).toReal - (PMF.pure kmax k).toReal|),
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
      else 0 := fun m ↦ by
        split_ifs; exacts [Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg, le_rfl]
    refine squeeze_zero' (Eventually.of_forall h_nn) ?_ (tendsto_poly_mul_exp_neg (K := K) one_pos)
    exact tendsto_type_deviation_pos_delta hp hq (PMF.pure kmax) hδ_pos le_rfl le_rfl hη₀
      hpure_kl h_case1 hce_gap
  · have hK1 : K = 1 := by
      have := NeZero.pos K
      omega
    subst hK1
    have hzero : ∀ m : ℕ, (if hm : 1 ≤ m then
        ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin 1 ↦
          ∃ k : Fin 1, ε < |(seqType hm y k).toReal - (PMF.pure kmax k).toReal|),
          (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
        else 0) = 0 := fun m ↦ by
      split_ifs with hm
      · refine Finset.sum_eq_zero fun y hy ↦ ?_
        obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hy).2
        have hkk : k = kmax := Subsingleton.elim k kmax
        subst hkk
        have h1 : (seqType hm y k).toReal = 1 := by
          have hs := (seqType hm y).sum_toReal_eq_one
          rw [Finset.sum_eq_single k (fun z _ hz ↦ absurd (Subsingleton.elim z k) hz)
            (fun h ↦ (h (Finset.mem_univ k)).elim)] at hs
          exact hs
        rw [h1] at hk
        simp only [PMF.pure_apply, ↓reduceIte, ENNReal.toReal_one, sub_self, abs_zero] at hk
        linarith
      · rfl
    simp_rw [hzero]
    exact tendsto_const_nhds

/-- Complete two-regime Lemma 7 (`lemma:type_convergence`, `main.tex:986-992`): under Assumptions
1–2, for **every** $\delta \ge 0$ (in particular every $\delta \in [0, \log(1/\zeta)]$), there is a
unique single-letter distribution $\phi_\delta$ whose product $\phi_\delta^{\otimes m}$ is the
unique optimal KL-aligned model at budget $m \delta$ for all $m \ge 1$, and the empirical type
$t(Y^m)$ of $Y^m \sim \pi_{N(m)}^m$ ($N(m) = \max(1, \lfloor e^{m \delta} \rfloor)$) converges in
probability to $\phi_\delta$ as $m \to \infty$. -/
theorem tendsto_bestOfNPMF_type_deviation_all_budgets {K : ℕ} [NeZero K] {ζ : ℝ}
    {p q : PMF (Fin K)} (hp : InSimplexInterior ζ p) (hq : InSimplexInterior ζ q)
    (kmax : Fin K) (hkmax : ∀ k : Fin K, k ≠ kmax → (q k).toReal < (q kmax).toReal)
    {δ : ℝ} (hδ0 : 0 ≤ δ) :
    ∃! ϕδ : PMF (Fin K),
      (∀ m : ℕ, 1 ≤ m →
        IsOptimalKLAligned (pmfPi m p) (pmfPi m q) (pmfPi m ϕδ) ((m : ℝ) * δ) ∧
        ∀ ψ : PMF (Fin m → Fin K),
          IsOptimalKLAligned (pmfPi m p) (pmfPi m q) ψ ((m : ℝ) * δ) → ψ = pmfPi m ϕδ) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun m : ℕ ↦
        if hm : 1 ≤ m then
          ∑ y ∈ Finset.univ.filter (fun y : Fin m → Fin K ↦
            ∃ k : Fin K, ε < |(seqType hm y k).toReal - (ϕδ k).toReal|),
            (bestOfNPMF (one_le_bestOfNSampleCount δ m) (pmfPi m p) (seqReward q m) y).toReal
        else 0) atTop (𝓝 0)) := by
  have hp0 := hp.apply_ne_zero
  have hq0 := hq.apply_ne_zero
  have hpi_inj : ∀ ϕ₁ ϕ₂ : PMF (Fin K), pmfPi 1 ϕ₁ = pmfPi 1 ϕ₂ → ϕ₁ = ϕ₂ := by
    intro ϕ₁ ϕ₂ h
    ext k
    have hk := congrArg (fun μ : PMF (Fin 1 → Fin K) ↦ μ (fun _ ↦ k)) h
    simpa [pmfPi_apply] using hk
  by_cases hlt : δ < -Real.log (p kmax).toReal
  · obtain ⟨α, ⟨hα0, hα_eq⟩, _⟩ := existsUnique_tiltParameter hp0 hq0 kmax hkmax hδ0 hlt
    set ϕδ := mismatchedTilt hp0 hq0 α
    refine ⟨ϕδ, ⟨fun m _ ↦ ?_, fun ε hε ↦ ?_⟩, fun ψ ⟨hψ_opt, _⟩ ↦ ?_⟩
    · obtain ⟨β, ⟨hβ0, hβ_eq, _, hopt, huniq⟩, _⟩ :=
        solution_to_KL_RL_iid hp hq kmax hkmax hδ0 hlt m
      have hba : β = α := by
        obtain ⟨γ, _, hγ_uniq⟩ := existsUnique_tiltParameter hp0 hq0 kmax hkmax hδ0 hlt
        exact (hγ_uniq β ⟨hβ0, hβ_eq⟩).trans (hγ_uniq α ⟨hα0, hα_eq⟩).symm
      rw [hba] at hopt huniq
      exact ⟨hopt, huniq⟩
    · have hdev := tendsto_bestOfNPMF_type_deviation_of_tilt hp hq hα0 hε
      dsimp only at hdev
      rwa [hα_eq] at hdev
    · obtain ⟨β, ⟨hβ0, hβ_eq, _, _, huniq⟩, _⟩ :=
        solution_to_KL_RL_iid hp hq kmax hkmax hδ0 hlt 1
      have hba : β = α := by
        obtain ⟨γ, _, hγ_uniq⟩ := existsUnique_tiltParameter hp0 hq0 kmax hkmax hδ0 hlt
        exact (hγ_uniq β ⟨hβ0, hβ_eq⟩).trans (hγ_uniq α ⟨hα0, hα_eq⟩).symm
      rw [hba] at huniq
      exact hpi_inj ψ ϕδ (huniq (pmfPi 1 ψ) (hψ_opt 1 le_rfl).1)
  · have hge : -Real.log (p kmax).toReal ≤ δ := le_of_not_gt hlt
    refine ⟨PMF.pure kmax, ⟨fun m _ ↦ pure_kmax_isOptimalKLAligned_iid_of_ge hp hq kmax hkmax hge m,
        fun ε hε ↦ tendsto_bestOfNPMF_type_deviation_of_ge hp hq kmax hkmax hge hε⟩,
      fun ψ ⟨hψ_opt, _⟩ ↦ hpi_inj ψ (PMF.pure kmax)
        ((pure_kmax_isOptimalKLAligned_iid_of_ge hp hq kmax hkmax hge 1).2
          (pmfPi 1 ψ) (hψ_opt 1 le_rfl).1)⟩

end TypeConvergence

end Papers.arxiv_2404_01730
