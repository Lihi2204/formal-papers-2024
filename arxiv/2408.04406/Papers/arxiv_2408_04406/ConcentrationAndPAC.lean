module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaus Vertovec, Kostas Margellos, Maria
   Prandini, "Finite sample learning of moving targets", arXiv:2408.04406,
   https://arxiv.org/abs/2408.04406. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.BinomialMedian
public import PaperLib.Probability.EmpiricalProcess.Generalization
public import Papers.arxiv_2408_04406.Defs

import Mathlib.Order.SymmDiff

/-!
# Hoeffding Concentration and Relative-Deviation VC Sample Complexity Bounds

Formalization of the preliminary concentration and PAC sample-complexity results in Section 2.2 of
`arXiv:2408.04406` (`2-LearningMovingTargets.tex`):

- **Hoeffding's inequality for independent Bernoulli sums** (`Proposition 1`, Eq. (6),
  `measureReal_sum_bernoulli_sub_gt_le_hoeffding`): for independent `{0, 1}`-valued random
  variables $Y_1, \dots, Y_m$ with means $p_1, \dots, p_m \in [0, 1]$ and any $\tau > 0$,
  $\mathbb{P}\{\sum_{i=1}^m Y_i - \sum_{i=1}^m p_i > \tau\} \le e^{-2\tau^2 / m}$.
- **Symmetric-difference VC invariance** (`hasVCDimLe_symmDiff`): shifting a concept class
  $\mathcal{H}$ by symmetric difference with a fixed concept $F$ preserves `HasVCDimLe _ d`.
- **Relative-deviation Vapnik–Chervonenkis PAC bound** (`Theorem 1`, Eq. (7),
  `measureReal_exists_empDisagreement_le_and_probDisagreement_gt_le`; Alamo, Tempo, and Camacho,
  *IEEE Trans. Autom. Control* 54(11), 2009, Theorem 7): for $\varepsilon, \delta \in (0, 1)$,
  $\rho \in [0, 1)$, and $m \ge \frac{5(\rho + \varepsilon)}{\varepsilon^2}
  (\ln\frac{4}{\delta} + d\ln\frac{40(\rho + \varepsilon)}{\varepsilon^2})$, the probability
  that there exists $h \in \mathcal{H}$ with $\widehat{\mathrm{er}}_m(f, h) \le \rho$ and
  $\mathrm{er}(f, h) > \rho + \varepsilon$ is at most $\delta$.

## Main declarations

- `Papers.arxiv_2408_04406.measureReal_sum_bernoulli_sub_gt_le_hoeffding`
- `Papers.arxiv_2408_04406.hasVCDimLe_symmDiff`
- `Papers.arxiv_2408_04406.relativeVCSampleBound`
- `Papers.arxiv_2408_04406.measureReal_exists_empDisagreement_le_and_probDisagreement_gt_le`

## Source correspondence

Corresponds to `2-LearningMovingTargets.tex` (`arXiv:2408.04406`):
- `\label{prop:hoeffding}`:
  `measureReal_sum_bernoulli_sub_gt_le_hoeffding`.
- `\label{thm:1}`: `relativeVCSampleBound`,
  `measureReal_exists_empDisagreement_le_and_probDisagreement_gt_le`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory symmDiff

namespace Papers.arxiv_2408_04406

/-! ### 1. Hoeffding's Inequality for Independent Bernoulli Sums (Proposition 1) -/

section BernoulliHoeffding

/-- **Hoeffding's inequality for independent Bernoulli random variables** (`arXiv:2408.04406`,
Proposition 1 / Eq. (6)): if $Y_1, \dots, Y_m$ are independent `{0, 1}`-valued random variables
with $\mathbb{E}[Y_i] = p_i$ and $\tau > 0$, then
$\mathbb{P}\{\sum_{i=1}^m Y_i - \sum_{i=1}^m p_i > \tau\} \le \exp(-2\tau^2 / m)$. -/
theorem measureReal_sum_bernoulli_sub_gt_le_hoeffding {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} (hm : 0 < m)
    {Y : Fin m → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun Y μ)
    (hmeas : ∀ i, Measurable (Y i)) {p : Fin m → ℝ}
    (hber : ∀ i, ∀ᵐ ω ∂μ, Y i ω = 0 ∨ Y i ω = 1)
    (hexp : ∀ i, ∫ ω, Y i ω ∂μ = p i) {τ : ℝ} (hτ : 0 < τ) :
    μ.real {ω | τ < ∑ i : Fin m, Y i ω - ∑ i : Fin m, p i} ≤
      Real.exp (-2 * τ ^ 2 / m) := by
  let v : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hv_coe : ((∑ _ : Fin m, v : ℝ≥0) : ℝ) = (m : ℝ) / 4 := by
    have hv1 : (v : ℝ) = 1 / 4 := by
      dsimp [v]; simp only [sub_zero]; norm_num
    rw [NNReal.coe_sum, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hv1]; ring
  have hsubG : ∀ i : Fin m, ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ Y i ω - p i) v μ := by
    intro i
    have hIcc : ∀ᵐ ω ∂μ, Y i ω ∈ Icc (0 : ℝ) 1 := (hber i).mono fun ω hω ↦ by
      rcases hω with h0 | h1 <;> constructor <;> linarith
    have h0 := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hmeas i).aemeasurable hIcc
    simpa only [hexp i] using h0
  have hindep_c : ProbabilityTheory.iIndepFun (fun i ω ↦ Y i ω - p i) μ :=
    hindep.comp (fun i (x : ℝ) ↦ x - p i) fun _ ↦ measurable_id.sub measurable_const
  have hsum_subG := ProbabilityTheory.HasSubgaussianMGF.sum_of_iIndepFun hindep_c
    (s := Finset.univ) fun i _ ↦ hsubG i
  have htail := hsum_subG.measure_ge_le hτ.le
  have hsub : {ω | τ < ∑ i : Fin m, Y i ω - ∑ i : Fin m, p i} ⊆
      {ω | τ ≤ ∑ i : Fin m, (Y i ω - p i)} := fun ω hω ↦ by
    rw [Set.mem_ofPred_eq, ← Finset.sum_sub_distrib] at hω
    exact hω.le
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  refine (measureReal_mono hsub).trans (htail.trans_eq ?_)
  congr 1
  rw [hv_coe]
  field_simp
  norm_num

end BernoulliHoeffding

/-! ### 2. Symmetric-Difference VC Invariance and Binomial Median Tail -/

section SymmDiffVCAndBinomial

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) < Real.exp (-1 / 6) := by
    linarith [Real.add_one_lt_exp (by norm_num : (-1 / 6 : ℝ) ≠ 0)]
  have hinv : (Real.exp (-1 / 6))⁻¹ ≤ 6 / 5 := by
    calc (Real.exp (-1 / 6))⁻¹ ≤ (5 / 6 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h1.le
      _ = 6 / 5 := by norm_num
  have h2 : Real.exp 1 = (Real.exp (-1 / 6))⁻¹ ^ 6 := by
    rw [← Real.exp_neg, neg_div, neg_neg, ← Real.exp_nat_mul]; norm_num
  rw [h2]
  calc (Real.exp (-1 / 6))⁻¹ ^ 6 ≤ (6 / 5 : ℝ) ^ 6 :=
        pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) hinv 6
    _ < 3 := by norm_num

/-- Symmetric-difference translation `H ↦ F ∆ H` preserves `ProbabilityTheory.HasVCDimLe`. -/
theorem hasVCDimLe_symmDiff {X : Type*} {ℋ : Set (Set X)} {d : ℕ}
    (hvc : ProbabilityTheory.HasVCDimLe ℋ d) (F : Set X) :
    ProbabilityTheory.HasVCDimLe ((fun H ↦ F ∆ H) '' ℋ) d := by
  intro S hS hshat
  refine hvc S hS fun T hT ↦ ?_
  let T' : Set X := ((S : Set X) ∩ F) ∆ T
  have hT' : T' ⊆ (S : Set X) := fun x hx ↦ by
    rcases mem_symmDiff.mp hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
    · exact hx1.1
    · exact hT hx2
  obtain ⟨_, ⟨H, hH, rfl⟩, hEq⟩ := hshat hT'
  refine ⟨H, hH, ?_⟩
  have hdist : (S : Set X) ∩ (F ∆ H) = ((S : Set X) ∩ F) ∆ ((S : Set X) ∩ H) := by
    ext x; simp only [mem_inter_iff, mem_symmDiff]; tauto
  rw [hdist] at hEq
  calc (S : Set X) ∩ H
      = ((S : Set X) ∩ F) ∆ (((S : Set X) ∩ F) ∆ ((S : Set X) ∩ H)) :=
        (symmDiff_symmDiff_cancel_left _ _).symm
    _ = ((S : Set X) ∩ F) ∆ T' := by rw [hEq]
    _ = T := symmDiff_symmDiff_cancel_left _ _

/-- When `5 * Real.log 4 ≤ (m : ℝ) * (p : ℝ)`, at least `1 / 4` of the mass of `Bin(m, p)` lies at
or above `⌈(m : ℝ) * (p : ℝ)⌉₊`. -/
private lemma one_quarter_le_binomial_real_Ici_ceil {m : ℕ} (p : unitInterval)
    (hmp : 5 * Real.log 4 ≤ (m : ℝ) * (p : ℝ)) :
    (1 / 4 : ℝ) ≤ Bin(m, p).real (Ici ⌈(m : ℝ) * (p : ℝ)⌉₊) := by
  have hlog4_gt : 1 < Real.log 4 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    linarith [exp_one_lt_three]
  have hmp5 : 5 < (m : ℝ) * (p : ℝ) := by linarith
  let k : ℕ := ⌊(m : ℝ) * (p : ℝ)⌋₊
  have hk_ge5 : 5 ≤ k := by
    have hlt : (4 : ℝ) < (k : ℝ) := by
      have h1 : (m : ℝ) * (p : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      linarith
    have h4 : 4 < k := by exact_mod_cast hlt
    omega
  have hk_pos : (0 : ℝ) < k := by
    have : 0 < k := by omega
    exact Nat.cast_pos.mpr this
  have hk_le_mp : (k : ℝ) ≤ (m : ℝ) * (p : ℝ) :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg m) (unitInterval.nonneg p))
  have hmp_le_m : (m : ℝ) * (p : ℝ) ≤ (m : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left (unitInterval.le_one p) (Nat.cast_nonneg m)
  have hk_le_m : k ≤ m := by exact_mod_cast hk_le_mp.trans hmp_le_m
  have hceil_le : ⌈(m : ℝ) * (p : ℝ)⌉₊ ≤ k + 1 := by
    refine Nat.ceil_le.mpr ?_
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hkb : (1 / 2 : ℝ) ≤ Bin(m, p).real (Ici k) :=
    ProbabilityTheory.one_half_le_binomial_real_Ici_floor m p
  rcases eq_or_lt_of_le hk_le_m with hk_eq_m | hk_lt_m
  · have hmp_le_k : (m : ℝ) * (p : ℝ) ≤ (k : ℝ) := by convert hmp_le_m using 2
    have hmp_eq : (m : ℝ) * (p : ℝ) = (k : ℝ) := le_antisymm hmp_le_k hk_le_mp
    have hceil_eq : ⌈(m : ℝ) * (p : ℝ)⌉₊ = k := by rw [hmp_eq, Nat.ceil_natCast]
    rw [hceil_eq]
    linarith
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk_lt_m) with hk1_eq | hk2_le
  · have hm_ge6 : 6 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := by
      have : 0 < m := by omega
      exact Nat.cast_pos.mpr this
    have hp_ge : 1 - 1 / (m : ℝ) ≤ (p : ℝ) := by
      have hk_cast : (k : ℝ) = (m : ℝ) - 1 := by
        have h1 : (k : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hk1_eq
        linarith
      rw [hk_cast] at hk_le_mp
      rw [sub_le_iff_le_add, ← mul_le_mul_iff_of_pos_left hm_pos]
      have hmul : (m : ℝ) * (1 - 1 / (m : ℝ)) = (m : ℝ) - 1 := by
        field_simp [hm_pos.ne']
      linarith
    have hsub_pos : 0 < 1 - 1 / (m : ℝ) := by
      rw [sub_pos, div_lt_one hm_pos]
      have : (1 : ℝ) < m := by
        have : 1 < m := by omega
        exact_mod_cast this
      exact this
    have hsub_eq : 1 - 1 / (m : ℝ) = (1 + 1 / ((m : ℝ) - 1))⁻¹ := by
      have hm1 : (m : ℝ) - 1 ≠ 0 := by
        have : (6 : ℝ) ≤ m := by exact_mod_cast hm_ge6
        linarith
      field_simp [hm_pos.ne', hm1]
      ring
    have hbern : (1 + 1 / ((m : ℝ) - 1)) ^ m ≤ 4 := by
      have hm1_pos : 0 < (m : ℝ) - 1 := by
        have : (6 : ℝ) ≤ m := by exact_mod_cast hm_ge6
        linarith
      have hstep1 : 1 + 1 / ((m : ℝ) - 1) ≤ 1 + (1 / 5 : ℝ) := by
        have : (5 : ℝ) ≤ (m : ℝ) - 1 := by
          have : (6 : ℝ) ≤ m := by exact_mod_cast hm_ge6
          linarith
        gcongr
      calc (1 + 1 / ((m : ℝ) - 1)) ^ m
          = (1 + 1 / ((m : ℝ) - 1)) ^ ((m - 1) + 1) := by
            congr 1; omega
        _ = (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * (1 + 1 / ((m : ℝ) - 1)) :=
            pow_succ _ _
        _ ≤ (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) * (1 + (1 / 5 : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ ≤ 3 * (1 + (1 / 5 : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            have hexp1 : 1 + 1 / ((m : ℝ) - 1) ≤ Real.exp (1 / ((m : ℝ) - 1)) := by
              linarith [Real.add_one_le_exp (1 / ((m : ℝ) - 1))]
            have hexp2 : (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1) ≤ Real.exp 1 := by
              calc (1 + 1 / ((m : ℝ) - 1)) ^ (m - 1)
                  ≤ (Real.exp (1 / ((m : ℝ) - 1))) ^ (m - 1) :=
                    pow_le_pow_left₀ (by positivity) hexp1 _
                _ = Real.exp (((m - 1 : ℕ) : ℝ) * (1 / ((m : ℝ) - 1))) :=
                    (Real.exp_nat_mul _ _).symm
                _ = Real.exp 1 := by
                    congr 1
                    rw [Nat.cast_sub (by omega)]
                    push_cast
                    field_simp [hm1_pos.ne']
            exact hexp2.trans exp_one_lt_three.le
        _ ≤ 4 := by norm_num
    have hpow_ge : (1 / 4 : ℝ) ≤ (p : ℝ) ^ m := by
      have hm_ge6_real : (6 : ℝ) ≤ m := by exact_mod_cast hm_ge6
      have hden_pos : 0 < (m : ℝ) - 1 := by linarith
      have hbase_pos : 0 < (1 + 1 / ((m : ℝ) - 1)) ^ m := pow_pos (by positivity) m
      calc (1 / 4 : ℝ)
          ≤ ((1 + 1 / ((m : ℝ) - 1)) ^ m)⁻¹ := by
            rw [one_div]; exact inv_anti₀ hbase_pos hbern
        _ = (1 - 1 / (m : ℝ)) ^ m := by rw [hsub_eq, inv_pow]
        _ ≤ (p : ℝ) ^ m := pow_le_pow_left₀ hsub_pos.le hp_ge m
    have hsing_le : Bin(m, p).real {m} ≤ Bin(m, p).real (Ici ⌈(m : ℝ) * (p : ℝ)⌉₊) := by
      refine measureReal_mono fun x hx ↦ ?_
      rw [mem_singleton_iff] at hx
      rw [mem_Ici, hx]
      exact hceil_le.trans_eq hk1_eq
    have hsing_eq : Bin(m, p).real {m} = (p : ℝ) ^ m := by
      rw [measureReal_def, ProbabilityTheory.binomial_singleton]
      simp [pow_nonneg (unitInterval.nonneg p) m]
    linarith
  · have hp_pos : 0 < (p : ℝ) := by
      by_contra! hp0
      have : (m : ℝ) * (p : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m) hp0
      linarith
    have hp_lt1 : (p : ℝ) < 1 := by
      by_contra! hp1
      have hm_le : (m : ℝ) ≤ (m : ℝ) * (p : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left hp1 (Nat.cast_nonneg m)
      have hk_lt_m1 : (k : ℝ) + 1 < (m : ℝ) := by
        have : k + 1 < m := by omega
        exact_mod_cast this
      linarith [Nat.lt_floor_add_one ((m : ℝ) * (p : ℝ))]
    have h1p_pos : 0 < 1 - (p : ℝ) := sub_pos.mpr hp_lt1
    let pmf : ℕ → ℝ := fun j ↦
      (m.choose j : ℝ) * (p : ℝ) ^ j * (1 - (p : ℝ)) ^ (m - j)
    have hpmf_eq : ∀ j : ℕ, Bin(m, p).real {j} = pmf j := fun j ↦ by
      rw [measureReal_def, ProbabilityTheory.binomial_singleton,
        ENNReal.toReal_ofReal (by
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
            (pow_nonneg (unitInterval.nonneg p) j))
            (pow_nonneg h1p_pos.le _))]
    have hpmf_nonneg : ∀ j : ℕ, 0 ≤ pmf j := fun j ↦ by
      dsimp [pmf]; positivity
    have hratio1 : (k : ℝ) * pmf k ≤ ((k : ℝ) + 1) * pmf (k + 1) := by
      have hchoose : ((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) =
          ((m - k : ℕ) : ℝ) * (m.choose k : ℝ) := by
        have h : (k + 1) * m.choose (k + 1) = (m - k) * m.choose k := by
          linarith [Nat.choose_succ_right_eq m k]
        exact_mod_cast h
      have hsub_cast : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk_le_m
      have hpow_p : (p : ℝ) ^ (k + 1) = (p : ℝ) ^ k * (p : ℝ) := pow_succ _ _
      have hpow_q : (1 - (p : ℝ)) ^ (m - k) = (1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ)) := by
        rw [show m - k = (m - (k + 1)) + 1 by omega, pow_succ]
      have hstep_eq : ((k : ℝ) + 1) * (1 - (p : ℝ)) * pmf (k + 1) =
          ((m : ℝ) - (k : ℝ)) * (p : ℝ) * pmf k := by
        dsimp [pmf]
        have hk1_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [← hk1_cast]
        calc ((k + 1 : ℕ) : ℝ) * (1 - (p : ℝ)) *
              ((m.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m - (k + 1)))
            = (((k + 1 : ℕ) : ℝ) * (m.choose (k + 1) : ℝ)) * ((p : ℝ) ^ k * (p : ℝ)) *
                ((1 - (p : ℝ)) ^ (m - (k + 1)) * (1 - (p : ℝ))) := by
              rw [hpow_p]; ring
          _ = (((m - k : ℕ) : ℝ) * (m.choose k : ℝ)) * ((p : ℝ) ^ k * (p : ℝ)) *
                (1 - (p : ℝ)) ^ (m - k) := by
              rw [hchoose, hpow_q]
          _ = ((m : ℝ) - (k : ℝ)) * (p : ℝ) *
                ((m.choose k : ℝ) * (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := by
              rw [hsub_cast]; ring
      have hcoeff : (k : ℝ) * (1 - (p : ℝ)) ≤ ((m : ℝ) - (k : ℝ)) * (p : ℝ) := by
        nlinarith
      have hmul :
          (k : ℝ) * (1 - (p : ℝ)) * pmf k ≤ ((k : ℝ) + 1) * (1 - (p : ℝ)) * pmf (k + 1) := by
        rw [hstep_eq]
        exact mul_le_mul_of_nonneg_right hcoeff (hpmf_nonneg k)
      have hmul' : (1 - (p : ℝ)) * ((k : ℝ) * pmf k) ≤
          (1 - (p : ℝ)) * (((k : ℝ) + 1) * pmf (k + 1)) := by linarith
      exact (mul_le_mul_iff_of_pos_left h1p_pos).mp hmul'
    have hratio2 : 2 * pmf (k + 1) ≤ ((k : ℝ) + 2) * pmf (k + 2) := by
      have hchoose : ((k + 2 : ℕ) : ℝ) * (m.choose (k + 2) : ℝ) =
          ((m - (k + 1) : ℕ) : ℝ) * (m.choose (k + 1) : ℝ) := by
        have h : (k + 2) * m.choose (k + 2) = (m - (k + 1)) * m.choose (k + 1) := by
          linarith [Nat.choose_succ_right_eq m (k + 1)]
        exact_mod_cast h
      have hsub_cast : ((m - (k + 1) : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hpow_p : (p : ℝ) ^ (k + 2) = (p : ℝ) ^ (k + 1) * (p : ℝ) := pow_succ _ _
      have hpow_q : (1 - (p : ℝ)) ^ (m - (k + 1)) =
          (1 - (p : ℝ)) ^ (m - (k + 2)) * (1 - (p : ℝ)) := by
        rw [show m - (k + 1) = (m - (k + 2)) + 1 by omega, pow_succ]
      have hstep_eq : ((k : ℝ) + 2) * (1 - (p : ℝ)) * pmf (k + 2) =
          ((m : ℝ) - (k : ℝ) - 1) * (p : ℝ) * pmf (k + 1) := by
        dsimp [pmf]
        have hk2_cast : ((k + 2 : ℕ) : ℝ) = (k : ℝ) + 2 := by push_cast; ring
        rw [← hk2_cast]
        calc ((k + 2 : ℕ) : ℝ) * (1 - (p : ℝ)) *
              ((m.choose (k + 2) : ℝ) * (p : ℝ) ^ (k + 2) * (1 - (p : ℝ)) ^ (m - (k + 2)))
            = (((k + 2 : ℕ) : ℝ) * (m.choose (k + 2) : ℝ)) * ((p : ℝ) ^ (k + 1) * (p : ℝ)) *
                ((1 - (p : ℝ)) ^ (m - (k + 2)) * (1 - (p : ℝ))) := by
              rw [hpow_p]; ring
          _ = (((m - (k + 1) : ℕ) : ℝ) * (m.choose (k + 1) : ℝ)) *
                ((p : ℝ) ^ (k + 1) * (p : ℝ)) * (1 - (p : ℝ)) ^ (m - (k + 1)) := by
              rw [hchoose, hpow_q]
          _ = ((m : ℝ) - (k : ℝ) - 1) * (p : ℝ) *
                ((m.choose (k + 1) : ℝ) * (p : ℝ) ^ (k + 1) * (1 - (p : ℝ)) ^ (m - (k + 1))) := by
              rw [hsub_cast]; ring
      have hcoeff : 2 * (1 - (p : ℝ)) ≤ ((m : ℝ) - (k : ℝ) - 1) * (p : ℝ) := by
        by_cases hp34 : (p : ℝ) ≤ 3 / 4
        · have hk5_cast : (5 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge5
          nlinarith
        · push Not at hp34
          have hm_k2 : (k : ℝ) + 2 ≤ (m : ℝ) := by exact_mod_cast hk2_le
          nlinarith
      have hmul : 2 * (1 - (p : ℝ)) * pmf (k + 1) ≤
          ((k : ℝ) + 2) * (1 - (p : ℝ)) * pmf (k + 2) := by
        rw [hstep_eq]
        exact mul_le_mul_of_nonneg_right hcoeff (hpmf_nonneg (k + 1))
      have hmul' : (1 - (p : ℝ)) * (2 * pmf (k + 1)) ≤
          (1 - (p : ℝ)) * (((k : ℝ) + 2) * pmf (k + 2)) := by linarith
      exact (mul_le_mul_iff_of_pos_left h1p_pos).mp hmul'
    have hpmf_k_le : pmf k ≤ pmf (k + 1) + pmf (k + 2) := by
      have hk3_cast : (3 : ℝ) ≤ (k : ℝ) := by
        have : 3 ≤ k := by omega
        exact_mod_cast this
      have hpoly : 0 ≤ (k : ℝ) - 3 := by linarith
      nlinarith [hpmf_nonneg k, hpmf_nonneg (k + 1), hpmf_nonneg (k + 2)]
    have hsplit_k : Bin(m, p).real (Ici k) = pmf k + Bin(m, p).real (Ici (k + 1)) := by
      have hunion : Ici k = {k} ∪ Ici (k + 1) := by
        ext j; simp only [mem_Ici, mem_union, mem_singleton_iff]; omega
      have hdisj : Disjoint ({k} : Set ℕ) (Ici (k + 1)) := by
        rw [Set.disjoint_left]
        intro j hj1 hj2; simp only [mem_singleton_iff, mem_Ici] at hj1 hj2; omega
      rw [hunion, measureReal_union hdisj measurableSet_Ici, hpmf_eq]
    have hpair_le : pmf (k + 1) + pmf (k + 2) ≤ Bin(m, p).real (Ici (k + 1)) := by
      have hunion_sub : ({k + 1} : Set ℕ) ∪ {k + 2} ⊆ Ici (k + 1) := by
        intro j hj; simp only [mem_union, mem_singleton_iff, mem_Ici] at hj ⊢; omega
      have hdisj : Disjoint ({k + 1} : Set ℕ) {k + 2} := by
        rw [Set.disjoint_left]; intro j hj1 hj2; simp only [mem_singleton_iff] at hj1 hj2; omega
      calc pmf (k + 1) + pmf (k + 2)
          = Bin(m, p).real {k + 1} + Bin(m, p).real {k + 2} := by rw [hpmf_eq, hpmf_eq]
        _ = Bin(m, p).real (({k + 1} : Set ℕ) ∪ {k + 2}) :=
            (measureReal_union hdisj (measurableSet_singleton _)).symm
        _ ≤ Bin(m, p).real (Ici (k + 1)) := measureReal_mono hunion_sub
    have hIci_mon : Bin(m, p).real (Ici (k + 1)) ≤ Bin(m, p).real (Ici ⌈(m : ℝ) * (p : ℝ)⌉₊) :=
      measureReal_mono (Ici_subset_Ici.mpr hceil_le)
    linarith

/-- On a product probability space `Measure.pi (fun _ : Fin m ↦ P)`, when
`5 * Real.log 4 ≤ (m : ℝ) * P.real G`, the empirical frequency of `G` is at least `P.real G` with
probability at least `1 / 4`. -/
private lemma measureReal_empDisagreement_empty_ge_quarter {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] {m : ℕ} (hm : 0 < m)
    {G : Set X} (hG : MeasurableSet G) (hmp : 5 * Real.log 4 ≤ (m : ℝ) * P.real G) :
    (1 / 4 : ℝ) ≤ (Measure.pi fun _ : Fin m ↦ P).real
      {y : Fin m → X | P.real G ≤ empDisagreement ∅ G y} := by
  classical
  let Pm : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  let p : unitInterval := ⟨P.real G, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
  let cnt : (Fin m → X) → ℕ := fun y ↦ (Finset.univ.filter fun i : Fin m ↦ y i ∈ G).card
  have hcnt_meas : Measurable cnt := by
    have hcnt_eq : cnt = fun y ↦ ∑ i : Fin m, if y i ∈ G then (1 : ℕ) else 0 := by
      ext y; simp only [cnt, Finset.card_filter]
    rw [hcnt_eq]
    refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
    exact Measurable.ite (measurableSet_preimage (measurable_pi_apply i) hG)
      measurable_const measurable_const
  have hmap_bin : Pm.map cnt = Bin(m, p) := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply hcnt_meas (measurableSet_singleton k),
      ProbabilityTheory.binomial_singleton]
    have hpre : cnt ⁻¹' {k} =
        ⋃ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          Set.pi Set.univ fun i : Fin m ↦ if i ∈ S then G else Gᶜ := by
      ext y
      simp only [cnt, mem_preimage, mem_singleton_iff, Finset.mem_powersetCard,
        Finset.subset_univ, true_and, mem_iUnion, mem_pi, mem_univ, forall_true_left]
      constructor
      · intro hcard
        refine ⟨Finset.univ.filter fun i : Fin m ↦ y i ∈ G, hcard, fun i ↦ ?_⟩
        by_cases hi : y i ∈ G <;> simp [hi]
      · rintro ⟨S, rfl, hS⟩
        congr 1
        ext i
        have hi := hS i
        by_cases hiS : i ∈ S <;> simp_all
    rw [hpre, measure_biUnion_finset]
    · have hterm : ∀ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin m)),
          Pm (Set.pi Set.univ fun i : Fin m ↦ if i ∈ S then G else Gᶜ) =
            ENNReal.ofReal ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (m - k)) := by
        intro S hS
        obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
        rw [Measure.pi_pi]
        have hScard_compl : (Finset.univ \ S).card = m - k := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hScard]
        have hprod : (∏ i : Fin m, P (if i ∈ S then G else Gᶜ)) =
            (∏ _ ∈ S, P G) * (∏ _ ∈ Finset.univ \ S, P Gᶜ) := by
          rw [← Finset.prod_sdiff (Finset.subset_univ S), mul_comm]
          congr 1
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hi h]
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hi).2]
        rw [hprod, Finset.prod_const, Finset.prod_const, hScard, hScard_compl,
          prob_compl_eq_one_sub hG]
        have h1 : P G = ENNReal.ofReal (p : ℝ) := (ENNReal.ofReal_toReal (measure_ne_top P G)).symm
        have h2 : 1 - P G = ENNReal.ofReal (1 - (p : ℝ)) := by
          rw [h1, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (unitInterval.nonneg p)]
        rw [h2, h1, ← ENNReal.ofReal_pow (unitInterval.nonneg p),
          ← ENNReal.ofReal_pow (sub_nonneg.mpr (unitInterval.le_one p)),
          ← ENNReal.ofReal_mul (pow_nonneg (unitInterval.nonneg p) k)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
    · intro S₁ _ S₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro y hy1 hy2
      apply hne
      ext i
      have h1 := hy1 i (mem_univ i)
      have h2 := hy2 i (mem_univ i)
      by_cases hi1 : i ∈ S₁ <;> by_cases hi2 : i ∈ S₂ <;> simp_all
    · intro S _
      refine MeasurableSet.univ_pi fun i ↦ ?_
      split_ifs
      · exact hG
      · exact hG.compl
  have hkb := one_quarter_le_binomial_real_Ici_ceil p hmp
  have hpre_sub : cnt ⁻¹' Ici ⌈(m : ℝ) * (p : ℝ)⌉₊ ⊆
      {y : Fin m → X | P.real G ≤ empDisagreement ∅ G y} := by
    intro y hy
    rw [mem_preimage, mem_Ici] at hy
    have hfl : (m : ℝ) * (p : ℝ) ≤ (cnt y : ℝ) := by
      have h1 : (m : ℝ) * (p : ℝ) ≤ (⌈(m : ℝ) * (p : ℝ)⌉₊ : ℝ) :=
        Nat.le_ceil ((m : ℝ) * (p : ℝ))
      have h2 : (⌈(m : ℝ) * (p : ℝ)⌉₊ : ℝ) ≤ (cnt y : ℝ) := by exact_mod_cast hy
      exact h1.trans h2
    have hemp_eq : empDisagreement ∅ G y = (m : ℝ)⁻¹ * (cnt y : ℝ) := by
      dsimp [cnt]
      rw [empDisagreement_def, Finset.card_filter, Nat.cast_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : y i ∈ G <;> simp [hi]
    rw [Set.mem_ofPred_eq, hemp_eq]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    calc P.real G
        = (m : ℝ)⁻¹ * ((m : ℝ) * (p : ℝ)) := by
          change (p : ℝ) = _; field_simp [hm_pos.ne']
      _ ≤ (m : ℝ)⁻¹ * (cnt y : ℝ) :=
          mul_le_mul_of_nonneg_left hfl (inv_nonneg.mpr hm_pos.le)
  have hmap_real : (Pm.map cnt).real (Ici ⌈(m : ℝ) * (p : ℝ)⌉₊) =
      Pm.real (cnt ⁻¹' Ici ⌈(m : ℝ) * (p : ℝ)⌉₊) := by
    rw [measureReal_def, Measure.map_apply hcnt_meas measurableSet_Ici, measureReal_def]
  rw [← hmap_bin, hmap_real] at hkb
  exact hkb.trans (measureReal_mono hpre_sub)

end SymmDiffVCAndBinomial

/-! ### 3. Hypercube Swap Concentration and Relative VC Bound (Theorem 1) -/

section RelativeVCBound

/-- Exponential moment bound on the Boolean cube `Fin r → Bool`:
$\sum_{\sigma \in \{0, 1\}^r} \exp\big(\lambda (r / 2 - \sum_{j=1}^r \sigma_j)\big)
\le 2^r \exp(r \lambda^2 / 8)$. -/
private lemma sum_bool_cube_exp_le (r : ℕ) (lam : ℝ) :
    (∑ σ : Fin r → Bool,
      Real.exp (lam * ((r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0))) ≤
      (2 : ℝ) ^ r * Real.exp ((r : ℝ) * lam ^ 2 / 8) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : ∀ b : Bool,
        (∑ σ : Fin r → Bool,
          Real.exp (lam * (((r + 1 : ℕ) : ℝ) / 2 -
            ((if b then (1 : ℝ) else 0) + ∑ j : Fin r, if σ j then (1 : ℝ) else 0)))) =
        Real.exp (lam * (1 / 2 - (if b then (1 : ℝ) else 0))) *
          ∑ σ : Fin r → Bool,
            Real.exp (lam * ((r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0)) := by
      intro b
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    have hsum_bool : (∑ b : Bool, Real.exp (lam * (1 / 2 - (if b then (1 : ℝ) else 0)))) ≤
        2 * Real.exp (lam ^ 2 / 8) := by
      let μB : Measure Bool :=
        (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
      have hμB_prob : IsProbabilityMeasure μB := ⟨by
        simp [μB, ENNReal.inv_two_add_inv_two]⟩
      let X : Bool → ℝ := fun b ↦ if b then 1 else 0
      have hX_Icc : ∀ᵐ b ∂μB, X b ∈ Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun b ↦ by
        cases b <;> simp [X]
      have hX_int : ∫ b, X b ∂μB = 1 / 2 := by
        rw [integral_fintype Integrable.of_finite]
        simp [μB, X, measureReal_def]
      have hsubG := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        (Measurable.of_discrete.aemeasurable) hX_Icc
      have hmgf := hsubG.mgf_le (-lam)
      rw [ProbabilityTheory.mgf, hX_int, integral_fintype Integrable.of_finite] at hmgf
      have hmgf' :
          (2 : ℝ)⁻¹ * Real.exp (-(lam * (1 - 2⁻¹))) + (2 : ℝ)⁻¹ * Real.exp (lam * 2⁻¹) ≤
            Real.exp ((2 ^ 2 : ℝ)⁻¹ * lam ^ 2 / 2) := by
        simpa [μB, X, measureReal_def] using hmgf
      have hpow : (2 ^ 2 : ℝ)⁻¹ * lam ^ 2 / 2 = lam ^ 2 / 8 := by norm_num; ring
      have h1 : -(lam * (1 - 2⁻¹)) = lam * (2⁻¹ - 1) := by ring
      rw [hpow, h1] at hmgf'
      have hgoal : (∑ b : Bool, Real.exp (lam * (1 / 2 - if b then (1 : ℝ) else 0))) =
          Real.exp (lam * (2⁻¹ - 1)) + Real.exp (lam * 2⁻¹) := by
        simp only [Fintype.univ_bool, one_div, Finset.mem_singleton, Bool.true_eq_false,
          not_false_eq_true, Finset.sum_insert, ↓reduceIte, Finset.sum_singleton,
          Bool.false_eq_true, sub_zero]
      rw [hgoal]
      linarith
    have hsplit : (∑ b : Bool, ∑ σ : Fin r → Bool,
        Real.exp (lam * (((r + 1 : ℕ) : ℝ) / 2 -
          ((if b then (1 : ℝ) else 0) + ∑ j : Fin r, if σ j then (1 : ℝ) else 0)))) =
        (∑ b : Bool, Real.exp (lam * (1 / 2 - (if b then (1 : ℝ) else 0)))) *
          (∑ σ : Fin r → Bool,
            Real.exp (lam * ((r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0))) := by
      simp_rw [h1, ← Finset.sum_mul]
    let eCons : Bool × (Fin r → Bool) ≃ (Fin (r + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun σ ↦ (σ 0, Fin.tail σ)
        left_inv := fun p ↦ by rcases p with ⟨b, σ⟩; simp [Fin.tail_cons]
        right_inv := fun σ ↦ Fin.cons_self_tail σ }
    have hrec : (∑ σ : Fin (r + 1) → Bool,
        Real.exp (lam * (((r + 1 : ℕ) : ℝ) / 2 - ∑ j : Fin (r + 1), if σ j then (1 : ℝ) else 0))) =
        (∑ b : Bool, ∑ σ : Fin r → Bool,
          Real.exp (lam * (((r + 1 : ℕ) : ℝ) / 2 -
            ((if b then (1 : ℝ) else 0) + ∑ j : Fin r, if σ j then (1 : ℝ) else 0)))) := by
      rw [← Equiv.sum_comp eCons, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 2
      dsimp [eCons]
      rw [Fin.sum_univ_succ]
      simp
    rw [hrec, hsplit]
    calc (∑ b : Bool, Real.exp (lam * (1 / 2 - (if b then (1 : ℝ) else 0)))) *
          (∑ σ : Fin r → Bool,
            Real.exp (lam * ((r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0)))
        ≤ (2 * Real.exp (lam ^ 2 / 8)) * ((2 : ℝ) ^ r * Real.exp ((r : ℝ) * lam ^ 2 / 8)) :=
          mul_le_mul hsum_bool ih
            (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)
            (by positivity)
      _ = (2 * (2 : ℝ) ^ r) *
            (Real.exp (lam ^ 2 / 8) * Real.exp ((r : ℝ) * lam ^ 2 / 8)) := by ring
      _ = (2 : ℝ) ^ (r + 1) * Real.exp (((r + 1 : ℕ) : ℝ) * lam ^ 2 / 8) := by
          rw [← pow_succ', ← Real.exp_add]
          congr 2
          push_cast
          ring

/-- Tail cardinality bound on `Fin r → Bool`: for `t > 0`, the number of `σ : Fin r → Bool`
with `t ≤ r / 2 - ∑ j, σ_j` is at most `2^r * exp(-2 t^2 / r)`. -/
private lemma card_bool_cube_sub_ge_le (r : ℕ) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter fun σ : Fin r → Bool ↦
      t ≤ (r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0).card : ℝ) ≤
      (2 : ℝ) ^ r * Real.exp (-2 * t ^ 2 / (r : ℝ)) := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hemp : (Finset.univ.filter fun σ : Fin 0 → Bool ↦
        t ≤ ((0 : ℕ) : ℝ) / 2 - ∑ j : Fin 0, if σ j then (1 : ℝ) else 0) = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun σ hσ ↦ ?_
      have hle := (Finset.mem_filter.mp hσ).2
      simp at hle
      linarith
    rw [hemp]; simp
  · have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    let lam : ℝ := 4 * t / (r : ℝ)
    have hlam : 0 ≤ lam := by positivity
    let S := Finset.univ.filter fun σ : Fin r → Bool ↦
      t ≤ (r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0
    have hmarkov : (S.card : ℝ) * Real.exp (lam * t) ≤
        ∑ σ : Fin r → Bool,
          Real.exp (lam * ((r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0)) := by
      calc (S.card : ℝ) * Real.exp (lam * t)
          = ∑ _ ∈ S, Real.exp (lam * t) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ σ ∈ S, Real.exp (lam * ((r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr ?_
            have hσt := (Finset.mem_filter.mp hσ).2
            exact mul_le_mul_of_nonneg_left hσt hlam
        _ ≤ ∑ σ : Fin r → Bool,
              Real.exp (lam * ((r : ℝ) / 2 - ∑ j : Fin r, if σ j then (1 : ℝ) else 0)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ ↦ (Real.exp_pos _).le
    have hcomb := hmarkov.trans (sum_bool_cube_exp_le r lam)
    have hexp_pos : 0 < Real.exp (lam * t) := Real.exp_pos _
    rw [← le_div_iff₀ hexp_pos] at hcomb
    refine hcomb.trans_eq ?_
    rw [mul_div_assoc, ← Real.exp_sub]
    congr 2
    dsimp [lam]
    field_simp [hr_pos.ne']
    ring

/-- Coordinate-swap tail bound for a single trace pattern `(a, b : Fin m → Bool)`:
the number of sign vectors `σ : Fin m → Bool` for which the swapped empirical frequencies
satisfy `Sx σ ≤ m * ρ` and `ε / √(ρ + ε) < (Sy σ - Sx σ) / (m * √(k / (2 * m)))`
is at most `2^m * exp(-(1 / 4) * m * ε^2 / (ρ + ε))`. -/
private lemma card_swap_bad_le {m : ℕ} {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (a b : Fin m → Bool) :
    let k : ℝ := ∑ i : Fin m, ((if a i then (1 : ℝ) else 0) + (if b i then (1 : ℝ) else 0))
    let Sx : (Fin m → Bool) → ℝ := fun σ ↦
      ∑ i : Fin m, if (if σ i then b i else a i) then (1 : ℝ) else 0
    let Sy : (Fin m → Bool) → ℝ := fun σ ↦
      ∑ i : Fin m, if (if σ i then a i else b i) then (1 : ℝ) else 0
    ((Finset.univ.filter fun σ : Fin m → Bool ↦
      Sx σ ≤ (m : ℝ) * ρ ∧
      ε / Real.sqrt (ρ + ε) <
        (Sy σ - Sx σ) / ((m : ℝ) * Real.sqrt (k / (2 * (m : ℝ))))).card : ℝ) ≤
      (2 : ℝ) ^ m * Real.exp (-(1 / 4 : ℝ) * (m : ℝ) * ε ^ 2 / (ρ + ε)) := by
  classical
  intro k Sx Sy
  let bad := Finset.univ.filter fun σ : Fin m → Bool ↦
    Sx σ ≤ (m : ℝ) * ρ ∧
    ε / Real.sqrt (ρ + ε) <
      (Sy σ - Sx σ) / ((m : ℝ) * Real.sqrt (k / (2 * (m : ℝ))))
  rcases bad.eq_empty_or_nonempty with hemp | ⟨σ₀, hσ₀⟩
  · change (bad.card : ℝ) ≤ _
    rw [hemp]
    simp only [Finset.card_empty, CharP.cast_eq_zero]
    positivity
  obtain ⟨_, hrel₀⟩ := (Finset.mem_filter.mp hσ₀).2
  have hsum_eq : ∀ σ : Fin m → Bool, Sx σ + Sy σ = k := fun σ ↦ by
    simp only [Sx, Sy, k, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    cases σ i <;> simp [add_comm]
  have hm_pos : (0 : ℝ) < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hm0)
    subst hm_zero
    simp [Sx, Sy, k] at hrel₀
    linarith [div_nonneg hε.le (Real.sqrt_nonneg (ρ + ε))]
  have hk_pos : 0 < k := by
    by_contra! hk0
    have hsqrt0 : Real.sqrt (k / (2 * (m : ℝ))) = 0 :=
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hk0 (by positivity))
    rw [hsqrt0, mul_zero, div_zero] at hrel₀
    have hpos_rhs : 0 < ε / Real.sqrt (ρ + ε) :=
      div_pos hε (Real.sqrt_pos.mpr (by linarith))
    linarith
  let D : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ a i ≠ b i
  let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ a i = true ∧ b i = true
  have hr_pos_nat : 0 < D.card := by
    by_contra! hr0
    have hD_empty : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hr0)
    have hab : ∀ i : Fin m, a i = b i := fun i ↦ by
      by_contra hne
      have hi : i ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      rw [hD_empty] at hi
      exact Finset.notMem_empty i hi
    have hSxy : Sx σ₀ = Sy σ₀ := by
      simp only [Sx, Sy]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hab i]
    rw [hSxy, sub_self, zero_div] at hrel₀
    have hpos_rhs : 0 < ε / Real.sqrt (ρ + ε) :=
      div_pos hε (Real.sqrt_pos.mpr (by linarith))
    linarith
  have hk_decomp : k = 2 * (U.card : ℝ) + (D.card : ℝ) := by
    have hpoint : ∀ i : Fin m,
        ((if a i then (1 : ℝ) else 0) + (if b i then (1 : ℝ) else 0)) =
          (if i ∈ U then 2 else 0) + (if i ∈ D then 1 else 0) := fun i ↦ by
      cases ha : a i <;> cases hb : b i <;> simp [U, D, ha, hb]; norm_num
    simp_rw [k, hpoint, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
    ring
  have hr_le_k : (D.card : ℝ) ≤ k := by
    have hU_nn : (0 : ℝ) ≤ (U.card : ℝ) := Nat.cast_nonneg _
    linarith
  let t : ℝ := ε * Real.sqrt ((m : ℝ) * k / 2) / (2 * Real.sqrt (ρ + ε))
  have ht_pos : 0 < t := by
    have h1 : 0 < (m : ℝ) * k / 2 := by positivity
    have h2 : 0 < ρ + ε := by linarith
    dsimp [t]; positivity
  have hSx_decomp : ∀ σ : Fin m → Bool,
      k / 2 - Sx σ = (D.card : ℝ) / 2 - ∑ i ∈ D, if !(σ i == a i) then (1 : ℝ) else 0 := by
    intro σ
    have hpoint : ∀ i : Fin m,
        (if (if σ i then b i else a i) then (1 : ℝ) else 0) =
          (if i ∈ U then 1 else 0) +
            (if i ∈ D then (if !(σ i == a i) then (1 : ℝ) else 0) else 0) := by
      intro i
      by_cases ha : a i <;> by_cases hb : b i <;> by_cases hσ : σ i <;>
        simp [U, D, ha, hb, hσ]
    have hSx_eq : Sx σ = (U.card : ℝ) + ∑ i ∈ D, if !(σ i == a i) then (1 : ℝ) else 0 := by
      simp_rw [Sx, hpoint, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hSx_eq, hk_decomp]
    ring
  have hbad_sub : ∀ σ ∈ bad, t ≤ k / 2 - Sx σ := by
    intro σ hσ
    obtain ⟨_, hrel⟩ := (Finset.mem_filter.mp hσ).2
    have hdiff : Sy σ - Sx σ = 2 * (k / 2 - Sx σ) := by linarith [hsum_eq σ]
    rw [hdiff] at hrel
    have hden_pos : 0 < (m : ℝ) * Real.sqrt (k / (2 * (m : ℝ))) :=
      mul_pos hm_pos (Real.sqrt_pos.mpr (by positivity))
    have hsqrt_rel : (m : ℝ) * Real.sqrt (k / (2 * (m : ℝ))) = Real.sqrt ((m : ℝ) * k / 2) := by
      have hm_sqrt : (m : ℝ) = Real.sqrt ((m : ℝ) ^ 2) := (Real.sqrt_sq hm_pos.le).symm
      calc (m : ℝ) * Real.sqrt (k / (2 * (m : ℝ)))
          = Real.sqrt ((m : ℝ) ^ 2) * Real.sqrt (k / (2 * (m : ℝ))) := by rw [← hm_sqrt]
        _ = Real.sqrt ((m : ℝ) ^ 2 * (k / (2 * (m : ℝ)))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt ((m : ℝ) * k / 2) := by congr 1; field_simp [hm_pos.ne']
    rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith)) hden_pos, hsqrt_rel] at hrel
    dsimp [t]
    rw [div_le_iff₀ (by positivity)]
    linarith
  let r : ℕ := D.card
  let rC : ℕ := (Finset.univ \ D).card
  let emb : Fin r ↪ Fin m :=
    ⟨fun j ↦ ((D.equivFin).symm j).1,
     fun _ _ h ↦ (D.equivFin).symm.injective (Subtype.ext h)⟩
  let φ : (Fin m → Bool) → (Fin r → Bool) × (Fin rC → Bool) := fun σ ↦
    (fun j ↦ !(σ (emb j) == a (emb j)),
     fun l ↦ σ (((Finset.univ \ D).equivFin.symm l).1))
  have hφ_inj : Function.Injective φ := by
    intro σ₁ σ₂ heq
    ext i
    by_cases hi : i ∈ D
    · let j : Fin r := D.equivFin ⟨i, hi⟩
      have hj_eq : emb j = i := by change ((D.equivFin).symm j).1 = i; simp [j]
      have h1 := congrFun (Prod.mk.inj heq).1 j
      rw [hj_eq] at h1
      cases hσ1 : σ₁ i <;> cases hσ2 : σ₂ i <;> cases ha : a i <;> simp_all
    · have hi' : i ∈ Finset.univ \ D := Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩
      let l : Fin rC := (Finset.univ \ D).equivFin ⟨i, hi'⟩
      have hl_eq : (((Finset.univ \ D).equivFin.symm l).1) = i := by simp [l]
      have h2 := congrFun (Prod.mk.inj heq).2 l
      rwa [hl_eq] at h2
  let Sr := Finset.univ.filter fun τ : Fin r → Bool ↦
    t ≤ (r : ℝ) / 2 - ∑ j : Fin r, if τ j then (1 : ℝ) else 0
  have hbad_img : bad.image φ ⊆ Sr ×ˢ (Finset.univ : Finset (Fin rC → Bool)) := by
    intro p hp
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.mp hp
    rw [Finset.mem_product]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Finset.mem_univ _⟩
    have ht_le := hbad_sub σ hσ
    rw [hSx_decomp σ] at ht_le
    have hsum_emb : (∑ i ∈ D, if !(σ i == a i) then (1 : ℝ) else 0) =
        ∑ j : Fin r, if !(σ (emb j) == a (emb j)) then (1 : ℝ) else 0 := by
      refine Finset.sum_bij (fun i (hi : i ∈ D) ↦ D.equivFin ⟨i, hi⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun i₁ hi₁ i₂ hi₂ h ↦ Subtype.mk.inj ((D.equivFin).injective h))
        (fun j _ ↦ ⟨((D.equivFin).symm j).1, ((D.equivFin).symm j).2, by simp⟩)
        (fun i hi ↦ ?_)
      have heq : emb (D.equivFin ⟨i, hi⟩) = i := by
        change ((D.equivFin).symm (D.equivFin ⟨i, hi⟩)).1 = i; simp
      rw [heq]
    rwa [← hsum_emb]
  have hcard_le : (bad.card : ℝ) ≤ (Sr.card : ℝ) * (2 : ℝ) ^ rC := by
    have hc1 : bad.card ≤ (Sr ×ˢ (Finset.univ : Finset (Fin rC → Bool))).card := by
      rw [← Finset.card_image_of_injective bad hφ_inj]
      exact Finset.card_le_card hbad_img
    rw [Finset.card_product, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
      Finset.card_fin, Fintype.card_bool] at hc1
    exact_mod_cast hc1
  have hr_sum : r + rC = m := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    rw [Finset.card_univ, Fintype.card_fin] at h
    dsimp [r, rC]; omega
  have hcube := card_bool_cube_sub_ge_le r ht_pos
  have hr_pos' : (0 : ℝ) < r := Nat.cast_pos.mpr hr_pos_nat
  have hexp_mon : -2 * t ^ 2 / (r : ℝ) ≤ -(1 / 4 : ℝ) * (m : ℝ) * ε ^ 2 / (ρ + ε) := by
    have ht_sq : t ^ 2 = ε ^ 2 * ((m : ℝ) * k / 2) / (4 * (ρ + ε)) := by
      dsimp [t]
      rw [div_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)]
      ring
    have hdiv_le : -2 * t ^ 2 / (r : ℝ) ≤ -2 * t ^ 2 / k := by
      have h1 : 2 * t ^ 2 / k ≤ 2 * t ^ 2 / (r : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hr_pos' hr_le_k
      linarith [show -2 * t ^ 2 / (r : ℝ) = -(2 * t ^ 2 / (r : ℝ)) by ring,
        show -2 * t ^ 2 / k = -(2 * t ^ 2 / k) by ring]
    refine hdiv_le.trans_eq ?_
    rw [ht_sq]
    field_simp [hk_pos.ne', (show ρ + ε ≠ 0 by linarith)]
  calc (bad.card : ℝ)
      ≤ (Sr.card : ℝ) * (2 : ℝ) ^ rC := hcard_le
    _ ≤ ((2 : ℝ) ^ r * Real.exp (-2 * t ^ 2 / (r : ℝ))) * (2 : ℝ) ^ rC :=
        mul_le_mul_of_nonneg_right hcube (by positivity)
    _ = ((2 : ℝ) ^ r * (2 : ℝ) ^ rC) * Real.exp (-2 * t ^ 2 / (r : ℝ)) := by ring
    _ = (2 : ℝ) ^ m * Real.exp (-2 * t ^ 2 / (r : ℝ)) := by
        rw [← pow_add, hr_sum]
    _ ≤ (2 : ℝ) ^ m * Real.exp (-(1 / 4 : ℝ) * (m : ℝ) * ε ^ 2 / (ρ + ε)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_mon) (by positivity)

/-- Sample-complexity threshold $\frac{5(\rho + \varepsilon)}{\varepsilon^2}
\big(\ln\frac{4}{\delta} + d\ln\frac{40(\rho + \varepsilon)}{\varepsilon^2}\big)$
in Theorem 1 (`arXiv:2408.04406`, Eq. (7)). -/
def relativeVCSampleBound (d : ℕ) (ε δ ρ : ℝ) : ℝ :=
  (5 * (ρ + ε) / ε ^ 2) * (Real.log (4 / δ) + d * Real.log (40 * (ρ + ε) / ε ^ 2))

/-- Definitional expansion of `relativeVCSampleBound`. -/
lemma relativeVCSampleBound_def (d : ℕ) (ε δ ρ : ℝ) :
    relativeVCSampleBound d ε δ ρ =
      (5 * (ρ + ε) / ε ^ 2) * (Real.log (4 / δ) + d * Real.log (40 * (ρ + ε) / ε ^ 2)) := rfl

/-- **Relative-deviation Vapnik–Chervonenkis PAC sample complexity bound** (`arXiv:2408.04406`,
Theorem 1 / Eq. (7); Alamo, Tempo, and Camacho 2009, Theorem 7):
for $\varepsilon, \delta \in (0, 1)$, $\rho \in [0, 1)$, a countable measurable concept class
$\mathcal{H}$ with `HasVCDimLe ℋ d`, measurable $f$, and
$m \ge \mathrm{relativeVCSampleBound}(d, \varepsilon, \delta, \rho)$,
$\mathbb{P}^m\{x \in X^m : \exists h \in \mathcal{H},\ \widehat{\mathrm{er}}_m(f, h) \le \rho \land
\mathrm{er}(f, h) > \rho + \varepsilon\} \le \delta$. -/
theorem measureReal_exists_empDisagreement_le_and_probDisagreement_gt_le
    {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
    {m d : ℕ} {ℋ : Set (Set X)} (hcount : ℋ.Countable)
    (hmeas : ∀ H ∈ ℋ, MeasurableSet H) (hvc : ProbabilityTheory.HasVCDimLe ℋ d)
    {f : Set X} (hf : MeasurableSet f)
    {ε δ ρ : ℝ} (hε0 : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ0 : 0 ≤ ρ)
    (hm : relativeVCSampleBound d ε δ ρ ≤ (m : ℝ)) :
    (Measure.pi fun _ : Fin m ↦ P).real
        {x : Fin m → X | ∃ H ∈ ℋ, empDisagreement f H x ≤ ρ ∧ ρ + ε < probDisagreement P f H} ≤
      δ := by
  classical
  by_cases hα_ge : 1 ≤ ρ + ε
  · have hemp : {x : Fin m → X |
        ∃ H ∈ ℋ, empDisagreement f H x ≤ ρ ∧ ρ + ε < probDisagreement P f H} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists, not_and]
      intro H _ _ hgt
      linarith [probDisagreement_le_one P f H]
    rw [hemp]; simp only [measureReal_empty]; exact hδ0.le
  push Not at hα_ge
  let α : ℝ := ρ + ε
  have hα_pos : 0 < α := by linarith
  have he_lt3 : Real.exp 1 < 3 := exp_one_lt_three
  have hlog4 : Real.log 4 ≤ Real.log (4 / δ) :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ hδ0]; linarith)
  have hlog4_gt : 1 < Real.log 4 := by
    rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
    linarith
  have hlog40_pos : 0 < Real.log (40 * α / ε ^ 2) := by
    refine Real.log_pos ?_
    rw [one_lt_div (sq_pos_of_pos hε0)]
    nlinarith
  have hm_ge_base : 5 * α / ε ^ 2 * Real.log (4 / δ) ≤ (m : ℝ) := by
    have hd_nn : 0 ≤ (d : ℝ) * Real.log (40 * α / ε ^ 2) :=
      mul_nonneg (Nat.cast_nonneg d) hlog40_pos.le
    have hcoeff_pos : 0 < 5 * α / ε ^ 2 := div_pos (by positivity) (sq_pos_of_pos hε0)
    calc 5 * α / ε ^ 2 * Real.log (4 / δ)
        ≤ 5 * α / ε ^ 2 * (Real.log (4 / δ) + d * Real.log (40 * α / ε ^ 2)) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hd_nn) hcoeff_pos.le
      _ ≤ (m : ℝ) := hm
  have hm_pos : 0 < m := by
    by_contra! hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_le_zero (by exact_mod_cast hm0)
    rw [hm_zero, Nat.cast_zero] at hm_ge_base
    have hpos : 0 < 5 * α / ε ^ 2 * Real.log (4 / δ) :=
      mul_pos (div_pos (by positivity) (sq_pos_of_pos hε0)) (by linarith)
    linarith
  have hmε_ge : 5 * Real.log 4 ≤ (m : ℝ) * ε := by
    have h1 : 5 * Real.log 4 ≤ (m : ℝ) * ε ^ 2 / α := by
      rw [le_div_iff₀ hα_pos]
      have hcoeff_pos : 0 < 5 * α / ε ^ 2 := div_pos (by positivity) (sq_pos_of_pos hε0)
      calc 5 * Real.log 4 * α
          = (5 * α / ε ^ 2 * Real.log 4) * ε ^ 2 := by field_simp [hε0.ne']
        _ ≤ (5 * α / ε ^ 2 * Real.log (4 / δ)) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlog4 hcoeff_pos.le) (sq_nonneg ε)
        _ ≤ (m : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hm_ge_base (sq_nonneg ε)
    have hε_lt_α : ε ≤ α := by dsimp [α]; linarith
    calc 5 * Real.log 4
        ≤ (m : ℝ) * ε ^ 2 / α := h1
      _ ≤ (m : ℝ) * ε ^ 2 / ε :=
          div_le_div_of_nonneg_left (by positivity) hε0 hε_lt_α
      _ = (m : ℝ) * ε := by field_simp [hε0.ne']
  let 𝒢 : Set (Set X) := (fun H ↦ f ∆ H) '' ℋ
  have h𝒢_count : 𝒢.Countable := hcount.image _
  have h𝒢_meas : ∀ G ∈ 𝒢, MeasurableSet G := by
    rintro _ ⟨H, hH, rfl⟩; exact hf.symmDiff (hmeas H hH)
  have h𝒢_vc : ProbabilityTheory.HasVCDimLe 𝒢 d := hasVCDimLe_symmDiff hvc f
  let Pm : Measure (Fin m → X) := Measure.pi fun _ : Fin m ↦ P
  let E1 : Set (Fin m → X) :=
    {x | ∃ G ∈ 𝒢, empDisagreement ∅ G x ≤ ρ ∧ α < P.real G}
  have hE1_eq : {x : Fin m → X |
      ∃ H ∈ ℋ, empDisagreement f H x ≤ ρ ∧ ρ + ε < probDisagreement P f H} = E1 := by
    ext x
    simp only [E1, 𝒢, Set.mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨H, hH, hemp, hprob⟩
      refine ⟨f ∆ H, ⟨H, hH, rfl⟩, ?_, hprob⟩
      have heq : empDisagreement ∅ (f ∆ H) x = empDisagreement f H x := by
        rw [empDisagreement_def, empDisagreement_def]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_indicatorOfSupport_sub_eq]
        by_cases hf : x i ∈ f <;> by_cases hh : x i ∈ H <;> simp [mem_symmDiff, hf, hh]
      rwa [heq]
    · rintro ⟨_, ⟨H, hH, rfl⟩, hemp, hprob⟩
      refine ⟨H, hH, ?_, hprob⟩
      have heq : empDisagreement ∅ (f ∆ H) x = empDisagreement f H x := by
        rw [empDisagreement_def, empDisagreement_def]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_indicatorOfSupport_sub_eq]
        by_cases hf : x i ∈ f <;> by_cases hh : x i ∈ H <;> simp [mem_symmDiff, hf, hh]
      rwa [← heq]
  rw [hE1_eq]
  let E2 : Set ((Fin m → X) × (Fin m → X)) :=
    {xy | ∃ G ∈ 𝒢, empDisagreement ∅ G xy.1 ≤ ρ ∧
      ε / Real.sqrt α <
        (empDisagreement ∅ G xy.2 - empDisagreement ∅ G xy.1) /
          Real.sqrt ((empDisagreement ∅ G xy.2 + empDisagreement ∅ G xy.1) / 2)}
  have hE2_meas : MeasurableSet E2 := by
    have heq : E2 = ⋃ G ∈ 𝒢,
        ({xy : (Fin m → X) × (Fin m → X) | empDisagreement ∅ G xy.1 ≤ ρ} ∩
         {xy : (Fin m → X) × (Fin m → X) | ε / Real.sqrt α <
            (empDisagreement ∅ G xy.2 - empDisagreement ∅ G xy.1) /
              Real.sqrt ((empDisagreement ∅ G xy.2 + empDisagreement ∅ G xy.1) / 2)}) := by
      ext xy; simp only [E2, Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
    rw [heq]
    refine MeasurableSet.biUnion h𝒢_count fun G hG ↦ ?_
    have hm1 : Measurable fun xy : (Fin m → X) × (Fin m → X) ↦ empDisagreement ∅ G xy.1 :=
      (measurable_empDisagreement MeasurableSet.empty (h𝒢_meas G hG)).comp measurable_fst
    have hm2 : Measurable fun xy : (Fin m → X) × (Fin m → X) ↦ empDisagreement ∅ G xy.2 :=
      (measurable_empDisagreement MeasurableSet.empty (h𝒢_meas G hG)).comp measurable_snd
    refine (measurableSet_le hm1 measurable_const).inter (measurableSet_lt measurable_const ?_)
    exact (hm2.sub hm1).div (Real.continuous_sqrt.measurable.comp ((hm2.add hm1).div_const 2))
  -- Step 1: Ghost-sample quartile symmetrization `Pm.real E1 ≤ 4 * (Pm.prod Pm).real E2`
  have hstep1 : Pm.real E1 ≤ 4 * (Pm.prod Pm).real E2 := by
    have hslice : ∀ x ∈ E1, (1 / 4 : ℝ) ≤ Pm.real {y : Fin m → X | (x, y) ∈ E2} := by
      intro x hx
      obtain ⟨G, hG, hGx, hGp⟩ := hx
      have hmp : 5 * Real.log 4 ≤ (m : ℝ) * P.real G := by
        have hε_lt_G : ε ≤ P.real G := by dsimp [α] at hGp; linarith
        exact hmε_ge.trans (mul_le_mul_of_nonneg_left hε_lt_G (Nat.cast_nonneg m))
      have hmed := measureReal_empDisagreement_empty_ge_quarter P hm_pos (h𝒢_meas G hG) hmp
      refine hmed.trans (measureReal_mono fun y (hy : P.real G ≤ empDisagreement ∅ G y) ↦ ?_)
      refine ⟨G, hG, hGx, ?_⟩
      let q : ℝ := empDisagreement ∅ G y
      have hq_gt : α < q := hGp.trans_le hy
      have hα_sub : α - ρ = ε := by dsimp [α]; ring
      have hα_add : (α + ρ) / 2 < α := by dsimp [α]; linarith
      have hα_add_pos : 0 < (α + ρ) / 2 := by dsimp [α]; linarith
      have hq_add_pos : 0 < (q + ρ) / 2 := by linarith
      have hq_ge_rho : ρ ≤ q := by dsimp [α] at hq_gt; linarith
      have hq_sub_pos : 0 < q - ρ := by dsimp [α] at hq_gt; linarith
      have hmono : (α - ρ) / Real.sqrt ((α + ρ) / 2) <
          (q - ρ) / Real.sqrt ((q + ρ) / 2) := by
        have hα_sub_nn : 0 ≤ α - ρ := by linarith
        rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hα_add_pos) (Real.sqrt_pos.mpr hq_add_pos),
          ← Real.sq_sqrt hα_sub_nn, ← Real.sq_sqrt hq_sub_pos.le]
        simp only [sq]
        rw [← Real.sqrt_mul hα_sub_nn, ← Real.sqrt_mul hq_sub_pos.le,
          ← Real.sqrt_mul (mul_nonneg hα_sub_nn hα_sub_nn),
          ← Real.sqrt_mul (mul_nonneg hq_sub_pos.le hq_sub_pos.le)]
        refine Real.sqrt_lt_sqrt (by positivity) ?_
        have hdiff_id : (q - ρ) * (q - ρ) * ((α + ρ) / 2) -
            (α - ρ) * (α - ρ) * ((q + ρ) / 2) =
            (q - α) * ((q + ρ) * (α + ρ) - 4 * ρ ^ 2) / 2 := by ring
        have hprod_gt : 4 * ρ ^ 2 < (q + ρ) * (α + ρ) := by nlinarith
        have hnum_pos : 0 < (q - α) * ((q + ρ) * (α + ρ) - 4 * ρ ^ 2) / 2 := by positivity
        linarith
      have hnum_ge : q - ρ ≤ empDisagreement ∅ G y - empDisagreement ∅ G x := by
        dsimp [q]; linarith
      have hden_le : Real.sqrt ((empDisagreement ∅ G y + empDisagreement ∅ G x) / 2) ≤
          Real.sqrt ((q + ρ) / 2) :=
        Real.sqrt_le_sqrt (by dsimp [q]; linarith)
      have hden_xy_pos : 0 < Real.sqrt ((empDisagreement ∅ G y + empDisagreement ∅ G x) / 2) := by
        refine Real.sqrt_pos.mpr ?_
        have := empDisagreement_nonneg ∅ G x
        dsimp [q] at hq_gt hα_add_pos
        linarith
      calc ε / Real.sqrt α
          ≤ (α - ρ) / Real.sqrt ((α + ρ) / 2) := by
            rw [hα_sub]
            exact div_le_div_of_nonneg_left hε0.le (Real.sqrt_pos.mpr hα_add_pos)
              (Real.sqrt_le_sqrt hα_add.le)
        _ < (q - ρ) / Real.sqrt ((q + ρ) / 2) := hmono
        _ ≤ (empDisagreement ∅ G y - empDisagreement ∅ G x) /
              Real.sqrt ((empDisagreement ∅ G y + empDisagreement ∅ G x) / 2) := by
            calc (q - ρ) / Real.sqrt ((q + ρ) / 2)
                ≤ (empDisagreement ∅ G y - empDisagreement ∅ G x) / Real.sqrt ((q + ρ) / 2) :=
                  div_le_div_of_nonneg_right hnum_ge (Real.sqrt_nonneg _)
              _ ≤ (empDisagreement ∅ G y - empDisagreement ∅ G x) /
                    Real.sqrt ((empDisagreement ∅ G y + empDisagreement ∅ G x) / 2) :=
                  div_le_div_of_nonneg_left (by linarith) hden_xy_pos hden_le
    have hE1_meas : MeasurableSet E1 := by
      have heq1 : E1 = ⋃ G ∈ 𝒢, {x : Fin m → X | empDisagreement ∅ G x ≤ ρ ∧ α < P.real G} := by
        ext x; simp only [E1, Set.mem_ofPred_eq, mem_iUnion, exists_prop]
      rw [heq1]
      refine MeasurableSet.biUnion h𝒢_count fun G hG ↦ ?_
      have hP_meas : MeasurableSet {x : Fin m → X | α < P.real G} := by
        by_cases hP : α < P.real G <;> simp [hP]
      exact (measurableSet_le (measurable_empDisagreement MeasurableSet.empty (h𝒢_meas G hG))
        measurable_const).inter hP_meas
    have hprod_enn : ENNReal.ofReal (1 / 4 : ℝ) * Pm E1 ≤ (Pm.prod Pm) E2 := by
      rw [Measure.prod_apply hE2_meas]
      calc ENNReal.ofReal (1 / 4 : ℝ) * Pm E1
          = ∫⁻ x, E1.indicator (fun _ ↦ ENNReal.ofReal (1 / 4 : ℝ)) x ∂Pm := by
            rw [lintegral_indicator_const hE1_meas]
        _ ≤ ∫⁻ x, Pm (Prod.mk x ⁻¹' E2) ∂Pm := by
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ E1
            · rw [indicator_of_mem hx]
              have hsl := hslice x hx
              rw [measureReal_def, ← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top Pm _)] at hsl
              exact hsl
            · rw [indicator_of_notMem hx]; exact bot_le
    have hprod_real := ENNReal.toReal_mono (measure_ne_top (Pm.prod Pm) E2) hprod_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)] at hprod_real
    rw [measureReal_def, measureReal_def]
    linarith
  -- Step 2: Coordinate-swap symmetrization and Sauer–Shelah–Perles trace bound
  let swap : (Fin m → Bool) → (Fin m → X) × (Fin m → X) → (Fin m → X) × (Fin m → X) :=
    fun σ xy ↦ (fun i ↦ if σ i then xy.2 i else xy.1 i, fun i ↦ if σ i then xy.1 i else xy.2 i)
  have hswap_meas : ∀ σ, Measurable (swap σ) := fun σ ↦
    Measurable.prodMk
      (measurable_pi_iff.mpr fun i ↦ by
        by_cases h : σ i
        · simp only [h, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_snd
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          exact (measurable_pi_apply i).comp measurable_fst)
      (measurable_pi_iff.mpr fun i ↦ by
        by_cases h : σ i
        · simp only [h, ↓reduceIte]; exact (measurable_pi_apply i).comp measurable_fst
        · simp only [h, Bool.false_eq_true, ↓reduceIte]
          exact (measurable_pi_apply i).comp measurable_snd)
  have hswap_mp : ∀ σ : Fin m → Bool, (Pm.prod Pm).map (swap σ) = Pm.prod Pm := by
    intro σ
    let eSum : Fin m ⊕ Fin m ≃ Fin m ⊕ Fin m :=
      { toFun := fun s ↦ match s with
          | Sum.inl i => if σ i then Sum.inr i else Sum.inl i
          | Sum.inr i => if σ i then Sum.inl i else Sum.inr i
        invFun := fun s ↦ match s with
          | Sum.inl i => if σ i then Sum.inr i else Sum.inl i
          | Sum.inr i => if σ i then Sum.inl i else Sum.inr i
        left_inv := fun s ↦ by
          cases s with
          | inl i => cases h : σ i <;> simp [h]
          | inr i => cases h : σ i <;> simp [h]
        right_inv := fun s ↦ by
          cases s with
          | inl i => cases h : σ i <;> simp [h]
          | inr i => cases h : σ i <;> simp [h] }
    let φSum := MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m ↦ X)
    have hpi_sum : (Measure.pi fun _ : Fin m ⊕ Fin m ↦ P).map φSum = Pm.prod Pm :=
      (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m ↦ P)).map_eq
    have hpi_perm : (Measure.pi fun _ : Fin m ⊕ Fin m ↦ P).map
        (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m ↦ X) eSum) =
        Measure.pi fun _ : Fin m ⊕ Fin m ↦ P :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin m ↦ P) eSum).map_eq
    have hcomm : φSum ∘ (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m ↦ X) eSum) =
        swap σ ∘ φSum := by
      ext z i <;> cases h : σ i <;>
        simp [φSum, swap, eSum, h, MeasurableEquiv.sumPiEquivProdPi,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    calc (Pm.prod Pm).map (swap σ)
        = ((Measure.pi fun _ : Fin m ⊕ Fin m ↦ P).map φSum).map (swap σ) := by rw [← hpi_sum]
      _ = (Measure.pi fun _ : Fin m ⊕ Fin m ↦ P).map (swap σ ∘ φSum) :=
          Measure.map_map (hswap_meas σ) φSum.measurable
      _ = (Measure.pi fun _ : Fin m ⊕ Fin m ↦ P).map
            (φSum ∘ MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m ↦ X) eSum) := by
          rw [hcomm]
      _ = ((Measure.pi fun _ : Fin m ⊕ Fin m ↦ P).map
            (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin m ↦ X) eSum)).map φSum :=
          (Measure.map_map φSum.measurable (MeasurableEquiv.measurable _)).symm
      _ = Pm.prod Pm := by rw [hpi_perm, hpi_sum]
  let B : ℝ := 4 * ((2 * Real.exp 1 * (m : ℝ) / d) ^ d *
      Real.exp (-(1 / 4 : ℝ) * (m : ℝ) * ε ^ 2 / α))
  have hpointwise : ∀ xy : (Fin m → X) × (Fin m → X),
      (∑ σ : Fin m → Bool, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy) ≤
        (2 : ℝ) ^ m * (B / 4) := by
    intro xy
    let z : Fin (m + m) → X := Fin.addCases xy.1 xy.2
    let tr := ProbabilityTheory.tupleTrace 𝒢 z
    have htr_card : (tr.card : ℝ) ≤ (2 * Real.exp 1 * (m : ℝ) / d) ^ d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · have h1 := h𝒢_vc.card_tupleTrace_fin_le_sum_choose (m + m) z
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right] at h1
        have h1' : (tr.card : ℝ) ≤ 1 := by exact_mod_cast h1
        simpa using h1'
      · have hd_le_m : d ≤ m := by
          have hlog40_gt1 : 1 < Real.log (40 * α / ε ^ 2) := by
            rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
            have hgt3 : (3 : ℝ) < 40 * α / ε ^ 2 := by
              rw [lt_div_iff₀ (sq_pos_of_pos hε0)]
              have : ε ≤ α := by dsimp [α]; linarith
              nlinarith
            linarith
          have hcoeff_gt1 : 1 ≤ 5 * α / ε ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hε0)]
            have : ε ≤ α := by dsimp [α]; linarith
            nlinarith
          have hd_real : (d : ℝ) ≤ (m : ℝ) := by
            have h1 : (d : ℝ) ≤ Real.log (4 / δ) + (d : ℝ) * Real.log (40 * α / ε ^ 2) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) d]
            have h2 : Real.log (4 / δ) + (d : ℝ) * Real.log (40 * α / ε ^ 2) ≤
                (5 * α / ε ^ 2) * (Real.log (4 / δ) + (d : ℝ) * Real.log (40 * α / ε ^ 2)) := by
              nlinarith [Nat.cast_nonneg (α := ℝ) d]
            exact h1.trans (h2.trans hm)
          exact_mod_cast hd_real
        have hd_le : d ≤ m + m := by omega
        have h1 : (tr.card : ℝ) ≤ ∑ k ∈ Finset.range (d + 1), ((m + m).choose k : ℝ) := by
          exact_mod_cast h𝒢_vc.card_tupleTrace_fin_le_sum_choose (m + m) z
        refine h1.trans ((ProbabilityTheory.sum_choose_le_exp_mul_div_pow hd_pos hd_le).trans_eq ?_)
        congr 1; push_cast; ring
    have hcover : Finset.univ.filter (fun σ : Fin m → Bool ↦ xy ∈ swap σ ⁻¹' E2) ⊆
        tr.biUnion fun s ↦ Finset.univ.filter fun σ : Fin m → Bool ↦
          let a : Fin m → Bool := fun i ↦ decide (Fin.castAdd m i ∈ s)
          let b : Fin m → Bool := fun i ↦ decide (Fin.natAdd m i ∈ s)
          let k : ℝ := ∑ i : Fin m, ((if a i then (1 : ℝ) else 0) + (if b i then (1 : ℝ) else 0))
          let Sx : ℝ := ∑ i : Fin m, if (if σ i then b i else a i) then (1 : ℝ) else 0
          let Sy : ℝ := ∑ i : Fin m, if (if σ i then a i else b i) then (1 : ℝ) else 0
          Sx ≤ (m : ℝ) * ρ ∧
            ε / Real.sqrt α <
              (Sy - Sx) / ((m : ℝ) * Real.sqrt (k / (2 * (m : ℝ)))) := by
      intro σ hσ
      obtain ⟨G, hG, hGx, hGrel⟩ := (Finset.mem_filter.mp hσ).2
      rw [Finset.mem_biUnion]
      refine ⟨Finset.univ.filter fun j : Fin (m + m) ↦ z j ∈ G,
        ProbabilityTheory.filter_mem_tupleTrace hG z, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_⟩⟩
      have hz_left : ∀ i : Fin m, z (Fin.castAdd m i) = xy.1 i := fun i ↦ by
        simp [z, Fin.addCases]
      have hz_right : ∀ i : Fin m, z (i.addNat m) = xy.2 i := fun i ↦ by
        simp [z, Fin.addCases]
      have hSx_eq : (∑ i : Fin m,
          if (if σ i then decide (Fin.natAdd m i ∈ Finset.univ.filter fun j ↦ z j ∈ G)
              else decide (Fin.castAdd m i ∈ Finset.univ.filter fun j ↦ z j ∈ G))
          then (1 : ℝ) else 0) = (m : ℝ) * empDisagreement ∅ G (swap σ xy).1 := by
        rw [empDisagreement_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'),
          one_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases h : σ i <;>
          by_cases h1 : xy.1 i ∈ G <;> by_cases h2 : xy.2 i ∈ G <;>
          simp [swap, h, h1, h2, hz_left, hz_right]
      have hSy_eq : (∑ i : Fin m,
          if (if σ i then decide (Fin.castAdd m i ∈ Finset.univ.filter fun j ↦ z j ∈ G)
              else decide (Fin.natAdd m i ∈ Finset.univ.filter fun j ↦ z j ∈ G))
          then (1 : ℝ) else 0) = (m : ℝ) * empDisagreement ∅ G (swap σ xy).2 := by
        rw [empDisagreement_def, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hm_pos.ne'),
          one_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases h : σ i <;>
          by_cases h1 : xy.1 i ∈ G <;> by_cases h2 : xy.2 i ∈ G <;>
          simp [swap, h, h1, h2, hz_left, hz_right]
      have hk_eq : (∑ i : Fin m,
          ((if decide (Fin.castAdd m i ∈ Finset.univ.filter fun j ↦ z j ∈ G) then (1 : ℝ) else 0) +
           (if decide (Fin.natAdd m i ∈ Finset.univ.filter fun j ↦ z j ∈ G) then (1 : ℝ) else 0))) =
          (m : ℝ) * (empDisagreement ∅ G (swap σ xy).2 + empDisagreement ∅ G (swap σ xy).1) := by
        rw [mul_add, ← hSx_eq, ← hSy_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        cases σ i <;> simp [add_comm]
      dsimp only
      rw [hSx_eq, hSy_eq, hk_eq]
      refine ⟨(mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hm_pos)).mpr hGx, ?_⟩
      have hk_div :
          (m : ℝ) * (empDisagreement ∅ G (swap σ xy).2 + empDisagreement ∅ G (swap σ xy).1) /
            (2 * (m : ℝ)) =
          (empDisagreement ∅ G (swap σ xy).2 + empDisagreement ∅ G (swap σ xy).1) / 2 := by
        field_simp [Nat.cast_ne_zero.mpr hm_pos.ne']
      rw [hk_div, ← mul_sub, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hm_pos.ne')]
      exact hGrel
    have hsum_ind : (∑ σ : Fin m → Bool, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy) =
        ((Finset.univ.filter fun σ : Fin m → Bool ↦ xy ∈ swap σ ⁻¹' E2).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      by_cases h : xy ∈ swap σ ⁻¹' E2 <;> simp [h]
    rw [hsum_ind]
    have hcard_bi : ((Finset.univ.filter fun σ : Fin m → Bool ↦ xy ∈ swap σ ⁻¹' E2).card : ℝ) ≤
        ∑ s ∈ tr,
          ((Finset.univ.filter fun σ : Fin m → Bool ↦
            let a : Fin m → Bool := fun i ↦ decide (Fin.castAdd m i ∈ s)
            let b : Fin m → Bool := fun i ↦ decide (Fin.natAdd m i ∈ s)
            let k : ℝ := ∑ i : Fin m, ((if a i then (1 : ℝ) else 0) + (if b i then (1 : ℝ) else 0))
            let Sx : ℝ := ∑ i : Fin m, if (if σ i then b i else a i) then (1 : ℝ) else 0
            let Sy : ℝ := ∑ i : Fin m, if (if σ i then a i else b i) then (1 : ℝ) else 0
            Sx ≤ (m : ℝ) * ρ ∧
              ε / Real.sqrt α <
                (Sy - Sx) / ((m : ℝ) * Real.sqrt (k / (2 * (m : ℝ))))).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    refine hcard_bi.trans ?_
    have hterm_le : ∀ s ∈ tr,
        ((Finset.univ.filter fun σ : Fin m → Bool ↦
          let a : Fin m → Bool := fun i ↦ decide (Fin.castAdd m i ∈ s)
          let b : Fin m → Bool := fun i ↦ decide (Fin.natAdd m i ∈ s)
          let k : ℝ := ∑ i : Fin m, ((if a i then (1 : ℝ) else 0) + (if b i then (1 : ℝ) else 0))
          let Sx : ℝ := ∑ i : Fin m, if (if σ i then b i else a i) then (1 : ℝ) else 0
          let Sy : ℝ := ∑ i : Fin m, if (if σ i then a i else b i) then (1 : ℝ) else 0
          Sx ≤ (m : ℝ) * ρ ∧
            ε / Real.sqrt α <
              (Sy - Sx) / ((m : ℝ) * Real.sqrt (k / (2 * (m : ℝ))))).card : ℝ) ≤
          (2 : ℝ) ^ m * Real.exp (-(1 / 4 : ℝ) * (m : ℝ) * ε ^ 2 / α) := fun s _ ↦
      card_swap_bad_le hε0 hρ0 _ _
    calc ∑ s ∈ tr, _
        ≤ ∑ _ ∈ tr, ((2 : ℝ) ^ m * Real.exp (-(1 / 4 : ℝ) * (m : ℝ) * ε ^ 2 / α)) :=
          Finset.sum_le_sum hterm_le
      _ = (tr.card : ℝ) * ((2 : ℝ) ^ m * Real.exp (-(1 / 4 : ℝ) * (m : ℝ) * ε ^ 2 / α)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * Real.exp 1 * (m : ℝ) / d) ^ d *
            ((2 : ℝ) ^ m * Real.exp (-(1 / 4 : ℝ) * (m : ℝ) * ε ^ 2 / α)) :=
          mul_le_mul_of_nonneg_right htr_card (by positivity)
      _ = (2 : ℝ) ^ m * (B / 4) := by dsimp [B]; ring
  have hE2_le : 4 * (Pm.prod Pm).real E2 ≤ B := by
    have hsum_int : ∀ s : Finset (Fin m → Bool),
        Integrable (fun xy ↦ ∑ σ ∈ s, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy)
          (Pm.prod Pm) ∧
        (∫ xy, ∑ σ ∈ s, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy ∂(Pm.prod Pm)) =
          ∑ σ ∈ s, ∫ xy, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy ∂(Pm.prod Pm) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert σ s hσ ih =>
        have hi : Integrable (fun xy ↦ (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy)
            (Pm.prod Pm) := (integrable_const (1 : ℝ)).indicator ((hswap_meas σ) hE2_meas)
        simp_rw [Finset.sum_insert hσ]
        exact ⟨hi.add ih.1, (integral_add hi ih.1).trans (by rw [ih.2])⟩
    have hsum_meas : (2 : ℝ) ^ m * (Pm.prod Pm).real E2 =
        ∫ xy, ∑ σ : Fin m → Bool, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy ∂(Pm.prod Pm) := by
      rw [(hsum_int Finset.univ).2]
      have hterm : ∀ σ : Fin m → Bool,
          ∫ xy, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy ∂(Pm.prod Pm) =
            (Pm.prod Pm).real E2 := fun σ ↦ by
        rw [integral_indicator_const _ ((hswap_meas σ) hE2_meas), smul_eq_mul, mul_one,
          measureReal_def, ← Measure.map_apply (hswap_meas σ) hE2_meas, hswap_mp σ, measureReal_def]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
        Finset.card_fin, Fintype.card_bool, nsmul_eq_mul]
      push_cast; rfl
    have hint_le : ∫ xy, ∑ σ : Fin m → Bool, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy
        ∂(Pm.prod Pm) ≤ (2 : ℝ) ^ m * (B / 4) := by
      calc ∫ xy, ∑ σ : Fin m → Bool, (swap σ ⁻¹' E2).indicator (fun _ ↦ (1 : ℝ)) xy ∂(Pm.prod Pm)
          ≤ ∫ _, ((2 : ℝ) ^ m * (B / 4)) ∂(Pm.prod Pm) :=
            integral_mono (hsum_int Finset.univ).1 (integrable_const _) hpointwise
        _ = (2 : ℝ) ^ m * (B / 4) := by simp
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    nlinarith
  -- Step 3: Algebraic sample-complexity bound `B ≤ δ`
  have hB_le : B ≤ δ := by
    have hB_pos : 0 < B := by
      dsimp [B]; rcases Nat.eq_zero_or_pos d with rfl | hd_pos
      · simp only [CharP.cast_eq_zero, div_zero, pow_zero, one_div, neg_mul, one_mul]
        positivity
      · positivity
    rw [← Real.log_le_log_iff hB_pos hδ0]
    have hlogB : Real.log B =
        Real.log 4 + d * Real.log (2 * Real.exp 1 * (m : ℝ) / d) -
          (1 / 4 : ℝ) * ((m : ℝ) * ε ^ 2 / α) := by
      dsimp [B]
      have hd_ne : (2 * Real.exp 1 * (m : ℝ) / d) ^ d ≠ 0 := by
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · simp
        · exact pow_ne_zero _ (by positivity)
      rw [Real.log_mul four_ne_zero (mul_ne_zero hd_ne (Real.exp_ne_zero _)),
        Real.log_mul hd_ne (Real.exp_ne_zero _),
        Real.log_pow, Real.log_exp]
      ring
    rw [hlogB]
    have hlog_delta : Real.log δ = -Real.log (4 / δ) + Real.log 4 := by
      rw [Real.log_div (by norm_num) hδ0.ne']; ring
    rw [hlog_delta]
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · simp only [Nat.cast_zero, zero_mul, add_zero]
      have h1 : 5 * Real.log (4 / δ) ≤ (m : ℝ) * ε ^ 2 / α := by
        rw [le_div_iff₀ hα_pos]
        calc 5 * Real.log (4 / δ) * α
            = (5 * α / ε ^ 2 * Real.log (4 / δ)) * ε ^ 2 := by field_simp [hε0.ne']
          _ ≤ (m : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hm_ge_base (sq_nonneg ε)
      linarith
    · have hd_pos' : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      let c : ℝ := 40 * α / ε ^ 2
      have hc_pos : 0 < c := div_pos (by positivity) (sq_pos_of_pos hε0)
      let u : ℝ := (2 * Real.exp 1 * (m : ℝ) / d) / (c * Real.exp 1)
      have hu_pos : 0 < u := by positivity
      have hlog_u : Real.log (2 * Real.exp 1 * (m : ℝ) / d) ≤ u + Real.log c := by
        have h1 : Real.log u ≤ u - 1 := Real.log_le_sub_one_of_pos hu_pos
        have h2 : Real.log u + (Real.log c + 1) = Real.log (2 * Real.exp 1 * (m : ℝ) / d) := by
          calc Real.log u + (Real.log c + 1)
              = Real.log u + (Real.log c + Real.log (Real.exp 1)) := by rw [Real.log_exp]
            _ = Real.log (u * (c * Real.exp 1)) := by
                rw [← Real.log_mul hc_pos.ne' (Real.exp_ne_zero 1),
                  ← Real.log_mul hu_pos.ne' (mul_pos hc_pos (Real.exp_pos 1)).ne']
            _ = Real.log (2 * Real.exp 1 * (m : ℝ) / d) := by
                dsimp [u]; rw [div_mul_cancel₀ _ (mul_pos hc_pos (Real.exp_pos 1)).ne']
        linarith
      have hdu : (d : ℝ) * u = (1 / 20 : ℝ) * ((m : ℝ) * ε ^ 2 / α) := by
        dsimp [u, c]; field_simp [hd_pos'.ne', hε0.ne', hα_pos.ne', Real.exp_ne_zero 1]; ring
      have hm_comb : 5 * (Real.log (4 / δ) + (d : ℝ) * Real.log c) ≤ (m : ℝ) * ε ^ 2 / α := by
        rw [le_div_iff₀ hα_pos]
        calc 5 * (Real.log (4 / δ) + (d : ℝ) * Real.log c) * α
            = relativeVCSampleBound d ε δ ρ * ε ^ 2 := by
              dsimp [c, relativeVCSampleBound, α]; field_simp [hε0.ne']
          _ ≤ (m : ℝ) * ε ^ 2 := mul_le_mul_of_nonneg_right hm (sq_nonneg ε)
      have hd_log_le : (d : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / d) ≤
          (1 / 20 : ℝ) * ((m : ℝ) * ε ^ 2 / α) + (d : ℝ) * Real.log c := by
        calc (d : ℝ) * Real.log (2 * Real.exp 1 * (m : ℝ) / d)
            ≤ (d : ℝ) * (u + Real.log c) := mul_le_mul_of_nonneg_left hlog_u hd_pos'.le
          _ = (1 / 20 : ℝ) * ((m : ℝ) * ε ^ 2 / α) + (d : ℝ) * Real.log c := by
              rw [mul_add, hdu]
      linarith
  exact hstep1.trans (hE2_le.trans hB_le)

end RelativeVCBound

end Papers.arxiv_2408_04406
