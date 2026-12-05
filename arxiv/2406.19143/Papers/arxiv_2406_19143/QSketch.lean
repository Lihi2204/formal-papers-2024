module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyan Qi, Rundong Li, Pinghui Wang, Yufang
   Sun, Rui Xing, "QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams",
   arXiv:2406.19143, https://arxiv.org/abs/2406.19143. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19143.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# QSketch: Quantized Register Distribution, MLE, and Theorem 1 (§4.2, Appendix A.2)

Formalization of Algorithm 2 (`alg:QSketch0`), single-register PMF (`eq:pri`), truncated
register PMF, MLE likelihood/score/observed Fisher information (`eq:likelihood`), and
Theorem 1 (`\label{theorem1}`, Appendix A.2) in `arXiv:2406.19143`.

## Main definitions

* `Papers.arxiv_2406_19143.qsketchRegWithBot`, `Papers.arxiv_2406_19143.qsketchReg`,
  `Papers.arxiv_2406_19143.qsketchTruncRegIter`,
  `Papers.arxiv_2406_19143.qsketchUpdateEarlyStop`:
  QSketch untruncated and truncated register trajectories and Algorithm 2 early-stopping update.
* `Papers.arxiv_2406_19143.qsketchLikelihood`, `Papers.arxiv_2406_19143.qsketchScore`,
  `Papers.arxiv_2406_19143.qsketchObservedFisherInfo`,
  `Papers.arxiv_2406_19143.qsketchNewtonStep`,
  `Papers.arxiv_2406_19143.qsketchInitEst`,
  `Papers.arxiv_2406_19143.qsketchTruncLikelihood`:
  likelihood, score function, observed Fisher information, Newton-Raphson iteration, and
  truncated likelihood (§4.2).

## Main results

* `qsketchRegWithBot_eq_quantize`, `qsketchTruncRegIter_eq_clampInt`, `qsketchUpdateEarlyStop_eq`:
  duplicate invariance, clamping commutation, and Algorithm 2 early-stopping correctness.
* `qsketch_register_pmf`, `qsketch_register_le_prob`, `qsketch_register_ge_prob`,
  `qsketch_truncRegister_pmf_min`, `qsketch_truncRegister_pmf_max`,
  `qsketch_truncRegister_pmf_mid`, `qsketch_truncRegister_pmf_sum`: exact untruncated and
  truncated single-register probability distributions (§4.2, eq. `eq:pri`).
* `hasDerivAt_log_qsketchLikelihood`, `hasDerivAt_qsketchScore`, `existsUnique_qsketchMLE`,
  `qsketchMLE_isStrictGlobalMax`: exact log-likelihood derivative, strict concavity, and unique
  positive MLE; plus `qsketchTruncLikelihood_strictAntiOn_of_all_le`,
  `qsketchTruncLikelihood_strictMonoOn_of_all_ge`, `existsUnique_qsketchTruncMLE`.
* `theorem1_register_truncation_prob_bound`, `theorem1_register_out_of_range_prob_bound`,
  `theorem1_sketch_union_bound`, `theorem1_eight_bit_example`: Theorem 1
  and its 8-bit register instantiation (§4.2, Appendix A.2).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2406_19143

/-! ### Algorithm 2: QSketch Updates, Clamping, and Early Stopping -/

section Algorithm2

variable {α : Type*}

/-- Untruncated single-register trajectory of QSketch (`eq:update`), initialized at `-∞` (`⊥`). -/
def qsketchRegWithBot (stream : ℕ → α) (w : α → ℝ) (h : α → ℝ) : ℕ → WithBot ℤ
  | 0 => ⊥
  | t + 1 =>
      max (qsketchRegWithBot stream w h t)
        (quantize (expFromUniform (w (stream t)) (h (stream t))) : WithBot ℤ)

/-- Untruncated QSketch register value after `t > 0` arrivals:
$\lfloor -\log_2(\min_{x \in N_\Pi^{(t)}} r(x)) \rfloor$. -/
def qsketchReg [DecidableEq α] (stream : ℕ → α) (w : α → ℝ) (h : α → ℝ)
    {t : ℕ} (ht : 0 < t) : ℤ :=
  quantize ((distinctElements stream t).inf' (distinctElements_nonempty_of_pos stream ht)
    (fun x ↦ expFromUniform (w x) (h x)))

/-- Duplicate invariance and quantization commutation: the iterative max-register equals
the quantization of the continuous min-register (§4.2). -/
theorem qsketchRegWithBot_eq_quantize [DecidableEq α] (stream : ℕ → α) (w h : α → ℝ)
    {t : ℕ} (ht : 0 < t)
    (hpos : ∀ x ∈ distinctElements stream t, 0 < expFromUniform (w x) (h x)) :
    qsketchRegWithBot stream w h t = (qsketchReg stream w h ht : WithBot ℤ) := by
  have hsup : qsketchRegWithBot stream w h t =
      (((distinctElements stream t).sup' (distinctElements_nonempty_of_pos stream ht)
        (fun x ↦ quantize (expFromUniform (w x) (h x))) : ℤ) : WithBot ℤ) := by
    induction t with
    | zero => exact absurd ht (Nat.lt_irrefl 0)
    | succ t ih =>
      cases t with
      | zero =>
        have hne : distinctElements stream 1 = {stream 0} := by
          rw [distinctElements_succ, distinctElements_zero]; rfl
        simp [qsketchRegWithBot, hne]
      | succ k =>
        have hk : 0 < k + 1 := Nat.succ_pos k
        have hpos' : ∀ x ∈ distinctElements stream (k + 1),
            0 < expFromUniform (w x) (h x) :=
          fun x hx ↦ hpos x (distinctElements_mono stream (Nat.le_succ _) hx)
        rw [qsketchRegWithBot, ih hk hpos']
        have hcoe_max : ∀ a b : ℤ,
            max (a : WithBot ℤ) (b : WithBot ℤ) = ((max a b : ℤ) : WithBot ℤ) :=
          fun _ _ ↦ rfl
        rw [hcoe_max]
        congr 1
        have hsucc : distinctElements stream (k + 2) =
            insert (stream (k + 1)) (distinctElements stream (k + 1)) :=
          distinctElements_succ stream (k + 1)
        have hsup_ins :
            (distinctElements stream (k + 2)).sup'
              (distinctElements_nonempty_of_pos stream (Nat.succ_pos (k + 1)))
              (fun x ↦ quantize (expFromUniform (w x) (h x))) =
            max (quantize (expFromUniform (w (stream (k + 1))) (h (stream (k + 1)))))
              ((distinctElements stream (k + 1)).sup'
                (distinctElements_nonempty_of_pos stream hk)
                (fun x ↦ quantize (expFromUniform (w x) (h x)))) := by
          simp_rw [hsucc]
          exact Finset.sup'_insert (distinctElements_nonempty_of_pos stream hk)
            (fun x ↦ quantize (expFromUniform (w x) (h x)))
        rw [hsup_ins, max_comm]
  rw [hsup, qsketchReg, quantize_inf' _ _ _ hpos]

/-- Truncated single-register trajectory of Algorithm 2 (`alg:QSketch0`), initialized at `rMin`
and updated via `R ← max(R, clampInt rMin rMax y)`. -/
def qsketchTruncRegIter (rMin rMax : ℤ) (stream : ℕ → α) (w h : α → ℝ) : ℕ → ℤ
  | 0 => rMin
  | t + 1 =>
      max (qsketchTruncRegIter rMin rMax stream w h t)
        (clampInt rMin rMax (quantize (expFromUniform (w (stream t)) (h (stream t)))))

/-- Truncating at every arrival equals truncating the final untruncated QSketch register
(§4.2, Algorithm 2). -/
theorem qsketchTruncRegIter_eq_clampInt [DecidableEq α] {rMin rMax : ℤ} (hrr : rMin ≤ rMax)
    (stream : ℕ → α) (w h : α → ℝ) {t : ℕ} (ht : 0 < t)
    (hpos : ∀ x ∈ distinctElements stream t, 0 < expFromUniform (w x) (h x)) :
    qsketchTruncRegIter rMin rMax stream w h t =
      clampInt rMin rMax (qsketchReg stream w h ht) := by
  have hsup : qsketchTruncRegIter rMin rMax stream w h t =
      (distinctElements stream t).sup' (distinctElements_nonempty_of_pos stream ht)
        (fun x ↦ clampInt rMin rMax (quantize (expFromUniform (w x) (h x)))) := by
    induction t with
    | zero => exact absurd ht (Nat.lt_irrefl 0)
    | succ t ih =>
      cases t with
      | zero =>
        have hne : distinctElements stream 1 = {stream 0} := by
          rw [distinctElements_succ, distinctElements_zero]; rfl
        simp only [qsketchTruncRegIter, hne, Finset.sup'_singleton]
        exact max_eq_right (le_clampInt_of_le hrr _)
      | succ k =>
        have hk : 0 < k + 1 := Nat.succ_pos k
        have hpos' : ∀ x ∈ distinctElements stream (k + 1),
            0 < expFromUniform (w x) (h x) :=
          fun x hx ↦ hpos x (distinctElements_mono stream (Nat.le_succ _) hx)
        rw [qsketchTruncRegIter, ih hk hpos']
        have hsucc : distinctElements stream (k + 2) =
            insert (stream (k + 1)) (distinctElements stream (k + 1)) :=
          distinctElements_succ stream (k + 1)
        have hsup_ins :
            (distinctElements stream (k + 2)).sup'
              (distinctElements_nonempty_of_pos stream (Nat.succ_pos (k + 1)))
              (fun x ↦ clampInt rMin rMax (quantize (expFromUniform (w x) (h x)))) =
            max (clampInt rMin rMax (quantize (expFromUniform (w (stream (k + 1)))
                (h (stream (k + 1))))))
              ((distinctElements stream (k + 1)).sup'
                (distinctElements_nonempty_of_pos stream hk)
                (fun x ↦ clampInt rMin rMax (quantize (expFromUniform (w x) (h x))))) := by
          simp_rw [hsucc]
          exact Finset.sup'_insert (distinctElements_nonempty_of_pos stream hk) _
        rw [hsup_ins, max_comm]
  rw [hsup, ← clampInt_sup', ← quantize_inf' _ _ _ hpos, qsketchReg]

/-- Full (non-early-stopping) single-element update of QSketch registers. -/
def qsketchUpdateAll {m : ℕ} (rMin rMax : ℤ) (R : Fin m → ℤ) (y : Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) : Fin m → ℤ :=
  fun i ↦ max (R i) (clampInt rMin rMax (y (σ⁻¹ i)))

/-- Forward early-stopping loop of Algorithm 2 (`alg:QSketch0`): breaks immediately when
`y k ≤ min_i R i` (equivalently `∀ i, y k ≤ R i`). -/
def qsketchUpdateLoop {m : ℕ} (rMin rMax : ℤ) (y : Fin m → ℤ) (σ : Equiv.Perm (Fin m))
    (k : ℕ) (R : Fin m → ℤ) : Fin m → ℤ :=
  if hk : k < m then
    if ∀ i : Fin m, y ⟨k, hk⟩ ≤ R i then R
    else
      let j := σ ⟨k, hk⟩
      let R' := if R j < y ⟨k, hk⟩ then Function.update R j (clampInt rMin rMax (y ⟨k, hk⟩)) else R
      qsketchUpdateLoop rMin rMax y σ (k + 1) R'
  else R
termination_by m - k

/-- Algorithm 2 single-element update with early stopping (§4.2, `alg:QSketch0`). -/
def qsketchUpdateEarlyStop {m : ℕ} (rMin rMax : ℤ) (R : Fin m → ℤ) (y : Fin m → ℤ)
    (σ : Equiv.Perm (Fin m)) : Fin m → ℤ :=
  qsketchUpdateLoop rMin rMax y σ 0 R

/-- Correctness of early stopping in Algorithm 2 (`alg:QSketch0`): when `y` is descending
(`Antitone y`) and registers lie in `[rMin, rMax]`, early stopping returns the exact same
register array as updating all $m$ registers. -/
theorem qsketchUpdateEarlyStop_eq {m : ℕ} {rMin rMax : ℤ} (hrr : rMin ≤ rMax)
    {R : Fin m → ℤ} (hR : ∀ i, rMin ≤ R i ∧ R i ≤ rMax)
    {y : Fin m → ℤ} (hy : Antitone y) (σ : Equiv.Perm (Fin m)) :
    qsketchUpdateEarlyStop rMin rMax R y σ = qsketchUpdateAll rMin rMax R y σ := by
  have haux : ∀ (d : ℕ) (k : ℕ) (hd : m - k = d) (S : Fin m → ℤ),
      (∀ i, rMin ≤ S i ∧ S i ≤ rMax) →
      qsketchUpdateLoop rMin rMax y σ k S =
        fun i ↦ if k ≤ (σ⁻¹ i).1 then max (S i) (clampInt rMin rMax (y (σ⁻¹ i))) else S i := by
    intro d
    induction d with
    | zero =>
      intro k hd S _
      have hge : m ≤ k := Nat.sub_eq_zero_iff_le.mp hd
      unfold qsketchUpdateLoop
      rw [dite_eq_right (not_lt.mpr hge)]
      ext i
      have hnot : ¬ k ≤ (σ⁻¹ i).1 := by omega
      rw [ite_eq_right hnot]
    | succ d ih =>
      intro k hd S hS
      have hk : k < m := by omega
      unfold qsketchUpdateLoop
      rw [dite_eq_left hk]
      split_ifs with hstop
      · ext i
        split_ifs with hle
        · have hy_le : y (σ⁻¹ i) ≤ y ⟨k, hk⟩ := hy hle
          have hclamp_le : clampInt rMin rMax (y (σ⁻¹ i)) ≤ S i := by
            have h1 := clampInt_le_max_left rMin rMax (y (σ⁻¹ i))
            have h2 : max (y (σ⁻¹ i)) rMin ≤ S i := max_le (hy_le.trans (hstop i)) (hS i).1
            exact h1.trans h2
          exact (max_eq_left hclamp_le).symm
        · rfl
      · have hd' : m - (k + 1) = d := by omega
        let j := σ ⟨k, hk⟩
        let S' := if S j < y ⟨k, hk⟩ then
          Function.update S j (clampInt rMin rMax (y ⟨k, hk⟩)) else S
        have hS' : ∀ i, rMin ≤ S' i ∧ S' i ≤ rMax := by
          intro i
          dsimp only [S']
          split_ifs
          · by_cases hij : i = j
            · subst hij
              rw [Function.update_self]
              exact ⟨le_clampInt_of_le hrr _, clampInt_le_max _ _ _⟩
            · rw [Function.update_of_ne hij]
              exact hS i
          · exact hS i
        have hrec := ih (k + 1) hd' S' hS'
        change qsketchUpdateLoop rMin rMax y σ (k + 1) S' = _
        rw [hrec]
        ext i
        by_cases hi : i = j
        · subst hi
          have hinv : σ⁻¹ j = ⟨k, hk⟩ := σ.symm_apply_apply ⟨k, hk⟩
          have hnot : ¬ k + 1 ≤ (σ⁻¹ j).1 := by rw [hinv]; change ¬ k + 1 ≤ k; omega
          have hle : k ≤ (σ⁻¹ j).1 := by rw [hinv]
          rw [ite_eq_right hnot, ite_eq_left hle, hinv]
          dsimp only [S']
          split_ifs with hlt
          · rw [Function.update_self]
            have hleS : S j ≤ clampInt rMin rMax (y ⟨k, hk⟩) :=
              le_clampInt_of_le_of_le hlt.le (hS j).2
            exact (max_eq_right hleS).symm
          · have hge : y ⟨k, hk⟩ ≤ S j := not_lt.mp hlt
            have hclamp_le : clampInt rMin rMax (y ⟨k, hk⟩) ≤ S j :=
              (clampInt_le_max_left rMin rMax (y ⟨k, hk⟩)).trans (max_le hge (hS j).1)
            exact (max_eq_left hclamp_le).symm
        · have hS'_eq : S' i = S i := by
            dsimp only [S']
            split_ifs
            · exact Function.update_of_ne hi _ _
            · rfl
          rw [hS'_eq]
          have hne : (σ⁻¹ i).1 ≠ k := by
            intro h
            apply hi
            have hfin : σ⁻¹ i = ⟨k, hk⟩ := Fin.ext h
            change i = σ ⟨k, hk⟩
            rw [← hfin]
            exact (σ.apply_symm_apply i).symm
          have hiff : k + 1 ≤ (σ⁻¹ i).1 ↔ k ≤ (σ⁻¹ i).1 := by omega
          by_cases hle : k ≤ (σ⁻¹ i).1
          · rw [ite_eq_left (hiff.mpr hle), ite_eq_left hle]
          · rw [ite_eq_right (mt hiff.mp hle), ite_eq_right hle]
  ext i
  rw [qsketchUpdateEarlyStop, haux m 0 (Nat.sub_zero m) R hR]
  simp [qsketchUpdateAll]

end Algorithm2

/-! ### Single-Register and Truncated Register Probability Distributions (§4.2, eq. `eq:pri`) -/

section RegisterDistribution

private lemma zpow_two_pos (k : ℤ) : (0 : ℝ) < (2 : ℝ) ^ k :=
  zpow_pos (by norm_num) k

private lemma zpow_two_lt_succ (r : ℤ) :
    (2 : ℝ) ^ (-(r + 1)) < (2 : ℝ) ^ (-r) := by
  have hlt : -(r + 1) < -r := by omega
  exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr hlt

/-- Exact dyadic integral of the exponential density (§4.2, eq. `eq:pri`). -/
theorem qsketch_exp_integral_dyadic (C : ℝ) (r : ℤ) :
    ∫ x in Ioc ((2 : ℝ) ^ (-(r + 1))) ((2 : ℝ) ^ (-r)), C * Real.exp (-(C * x)) =
      Real.exp (-C * (2 : ℝ) ^ (-(r + 1))) - Real.exp (-C * (2 : ℝ) ^ (-r)) := by
  rw [← intervalIntegral.integral_of_le (zpow_two_lt_succ r).le]
  have hderiv : ∀ x ∈ Set.uIcc ((2 : ℝ) ^ (-(r + 1))) ((2 : ℝ) ^ (-r)),
      HasDerivAt (fun t ↦ -Real.exp (-(C * t))) (C * Real.exp (-(C * x))) x :=
    fun x _ ↦ hasDerivAt_neg_exp_mul_exp
  have hint : IntervalIntegrable (fun x ↦ C * Real.exp (-(C * x))) volume
      ((2 : ℝ) ^ (-(r + 1))) ((2 : ℝ) ^ (-r)) :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring_nf

/-- Single-register probability mass function of QSketch (§4.2, eq. `eq:pri`):
$\Pr(R[j] = r \mid C) = e^{-C \cdot 2^{-(r+1)}} - e^{-C \cdot 2^{-r}}$. -/
theorem qsketch_register_pmf {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hX : HasLaw X (expMeasure C) P) (r : ℤ) :
    P.real {ω | quantize (X ω) = r} =
      Real.exp (-C * (2 : ℝ) ^ (-(r + 1))) - Real.exp (-C * (2 : ℝ) ^ (-r)) := by
  have hae : {ω | quantize (X ω) = r} =ᵐ[P]
      X ⁻¹' Ioc ((2 : ℝ) ^ (-(r + 1))) ((2 : ℝ) ^ (-r)) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX] with ω hpos
    exact quantize_eq_iff hpos r
  rw [measureReal_congr hae, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioc,
    hX.map_eq, ← measureReal_def]
  have ha : (0 : ℝ) ≤ (2 : ℝ) ^ (-(r + 1)) := (zpow_two_pos _).le
  have hb : (0 : ℝ) ≤ (2 : ℝ) ^ (-r) := (zpow_two_pos _).le
  have hab : (2 : ℝ) ^ (-(r + 1)) ≤ (2 : ℝ) ^ (-r) := (zpow_two_lt_succ r).le
  have hIoc : Ioc ((2 : ℝ) ^ (-(r + 1))) ((2 : ℝ) ^ (-r)) =
      Iic ((2 : ℝ) ^ (-r)) \ Iic ((2 : ℝ) ^ (-(r + 1))) := by
    ext x; simp [Ioc, Iic, and_comm]
  have hsub : Iic ((2 : ℝ) ^ (-(r + 1))) ⊆ Iic ((2 : ℝ) ^ (-r)) := Iic_subset_Iic.mpr hab
  have hprob : IsProbabilityMeasure (expMeasure C) := isProbabilityMeasure_expMeasure hC
  rw [hIoc, measureReal_sdiff hsub measurableSet_Iic]
  have hcdf : ∀ y : ℝ, 0 ≤ y → (expMeasure C).real (Iic y) = 1 - Real.exp (-(C * y)) := by
    intro y hy
    have h1 := cdf_expMeasure_eq hC y
    rw [cdf_eq_real] at h1
    simpa [hy] using h1
  rw [hcdf _ hb, hcdf _ ha]
  ring_nf

/-- Lower tail probability of a QSketch register (Appendix A.2):
$\Pr(R[j] \le r_{\min}) = e^{-C \cdot 2^{-(r_{\min}+1)}}$. -/
theorem qsketch_register_le_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hX : HasLaw X (expMeasure C) P) (rMin : ℤ) :
    P.real {ω | quantize (X ω) ≤ rMin} = Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1))) := by
  have hae : {ω | quantize (X ω) ≤ rMin} =ᵐ[P] X ⁻¹' Ioi ((2 : ℝ) ^ (-(rMin + 1))) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX] with ω hpos
    exact quantize_le_iff hpos rMin
  rw [measureReal_congr hae, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Ioi,
    hX.map_eq, ← measureReal_def, TauCeti.Probability.measureReal_Ioi_expMeasure hC,
    ite_eq_left (zpow_two_pos _).le]
  ring_nf

/-- Upper tail probability of a QSketch register (Appendix A.2):
$\Pr(R[j] \ge r_{\max}) = 1 - e^{-C \cdot 2^{-r_{\max}}}$. -/
theorem qsketch_register_ge_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hX : HasLaw X (expMeasure C) P) (rMax : ℤ) :
    P.real {ω | rMax ≤ quantize (X ω)} = 1 - Real.exp (-C * (2 : ℝ) ^ (-rMax)) := by
  have hae : {ω | rMax ≤ quantize (X ω)} =ᵐ[P] X ⁻¹' Iic ((2 : ℝ) ^ (-rMax)) := by
    filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hX] with ω hpos
    exact le_quantize_iff hpos rMax
  rw [measureReal_congr hae, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hX.aemeasurable measurableSet_Iic,
    hX.map_eq, ← measureReal_def]
  have hprob : IsProbabilityMeasure (expMeasure C) := isProbabilityMeasure_expMeasure hC
  have h1 := cdf_expMeasure_eq hC ((2 : ℝ) ^ (-rMax))
  rw [cdf_eq_real] at h1
  rw [h1, ite_eq_left (zpow_two_pos _).le]
  ring_nf

/-- Strict upper tail probability $\Pr(k < \mathrm{quantize}(X)) = 1 - e^{-C \cdot 2^{-(k+1)}}$
(used in §4.3 for QSketch-Dyn). -/
theorem qsketch_register_gt_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hX : HasLaw X (expMeasure C) P) (k : ℤ) :
    P.real {ω | k < quantize (X ω)} = 1 - Real.exp (-C * (2 : ℝ) ^ (-(k + 1))) := by
  have hset : {ω | k < quantize (X ω)} = {ω | k + 1 ≤ quantize (X ω)} := by
    ext ω; exact Int.lt_iff_add_one_le
  rw [hset]
  exact qsketch_register_ge_prob hC hX (k + 1)

/-- Truncated register probability at lower boundary $r_{\min}$ (§4.2). -/
theorem qsketch_truncRegister_pmf_min {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hX : HasLaw X (expMeasure C) P) {rMin rMax : ℤ} (hrr : rMin < rMax) :
    P.real {ω | clampInt rMin rMax (quantize (X ω)) = rMin} =
      Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1))) := by
  have hset : {ω | clampInt rMin rMax (quantize (X ω)) = rMin} =
      {ω | quantize (X ω) ≤ rMin} := by
    ext ω
    exact clampInt_eq_min_iff hrr
  rw [hset]
  exact qsketch_register_le_prob hC hX rMin

/-- Truncated register probability at upper boundary $r_{\max}$ (§4.2). -/
theorem qsketch_truncRegister_pmf_max {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hX : HasLaw X (expMeasure C) P) {rMin rMax : ℤ} (hrr : rMin < rMax) :
    P.real {ω | clampInt rMin rMax (quantize (X ω)) = rMax} =
      1 - Real.exp (-C * (2 : ℝ) ^ (-rMax)) := by
  have hset : {ω | clampInt rMin rMax (quantize (X ω)) = rMax} =
      {ω | rMax ≤ quantize (X ω)} := by
    ext ω
    exact clampInt_eq_max_iff hrr
  rw [hset]
  exact qsketch_register_ge_prob hC hX rMax

/-- Truncated register probability for an interior value $r_{\min} < r < r_{\max}$ (§4.2). -/
theorem qsketch_truncRegister_pmf_mid {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {C : ℝ} (hC : 0 < C)
    (hX : HasLaw X (expMeasure C) P) {rMin rMax r : ℤ} (h1 : rMin < r) (h2 : r < rMax) :
    P.real {ω | clampInt rMin rMax (quantize (X ω)) = r} =
      Real.exp (-C * (2 : ℝ) ^ (-(r + 1))) - Real.exp (-C * (2 : ℝ) ^ (-r)) := by
  have hset : {ω | clampInt rMin rMax (quantize (X ω)) = r} =
      {ω | quantize (X ω) = r} := by
    ext ω
    exact clampInt_eq_of_mem_Ioo h1 h2
  rw [hset]
  exact qsketch_register_pmf hC hX r

/-- Piecewise truncated register PMF formula from §4.2. -/
def qsketchTruncPMF (rMin rMax r : ℤ) (C : ℝ) : ℝ :=
  if r ≤ rMin then Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1)))
  else if rMax ≤ r then 1 - Real.exp (-C * (2 : ℝ) ^ (-rMax))
  else Real.exp (-C * (2 : ℝ) ^ (-(r + 1))) - Real.exp (-C * (2 : ℝ) ^ (-r))

/-- The truncated register PMF sums to `1` over `[rMin, rMax]` for `rMin < rMax`. -/
theorem qsketch_truncRegister_pmf_sum {rMin rMax : ℤ} (hrr : rMin < rMax) (C : ℝ) :
    ∑ r ∈ Finset.Icc rMin rMax, qsketchTruncPMF rMin rMax r C = 1 := by
  have htel : ∀ n : ℕ,
      ∑ k ∈ Finset.range n,
        (Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1 + (k : ℤ) + 1))) -
          Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1 + (k : ℤ))))) =
        Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1 + (n : ℤ)))) -
          Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring_nf
  have hsplit : Finset.Icc rMin rMax =
      insert rMin (insert rMax (Finset.Ioo rMin rMax)) := by
    ext r
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioo]
    omega
  have hrMin_notMem : rMin ∉ insert rMax (Finset.Ioo rMin rMax) := by
    simp only [Finset.mem_insert, Finset.mem_Ioo]; omega
  have hrMax_notMem : rMax ∉ Finset.Ioo rMin rMax := by
    simp only [Finset.mem_Ioo]; omega
  rw [hsplit, Finset.sum_insert hrMin_notMem, Finset.sum_insert hrMax_notMem]
  have hmin : qsketchTruncPMF rMin rMax rMin C = Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1))) := by
    simp [qsketchTruncPMF]
  have hmax : qsketchTruncPMF rMin rMax rMax C = 1 - Real.exp (-C * (2 : ℝ) ^ (-rMax)) := by
    simp [qsketchTruncPMF, not_le.mpr hrr]
  rw [hmin, hmax]
  let n : ℕ := (rMax - rMin - 1).toNat
  have hn : (n : ℤ) = rMax - rMin - 1 := Int.toNat_of_nonneg (by omega)
  have hbij : ∑ r ∈ Finset.Ioo rMin rMax, qsketchTruncPMF rMin rMax r C =
      ∑ k ∈ Finset.range n,
        (Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1 + (k : ℤ) + 1))) -
          Real.exp (-C * (2 : ℝ) ^ (-(rMin + 1 + (k : ℤ))))) := by
    refine Finset.sum_bij (fun r _ ↦ (r - rMin - 1).toNat) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_Ioo] at hr
      simp only [Finset.mem_range]
      omega
    · intro r₁ hr₁ r₂ hr₂ heq
      simp only [Finset.mem_Ioo] at hr₁ hr₂
      omega
    · intro k hk
      simp only [Finset.mem_range] at hk
      refine ⟨rMin + 1 + (k : ℤ), Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro r hr
      simp only [Finset.mem_Ioo] at hr
      have hnot1 : ¬ r ≤ rMin := by omega
      have hnot2 : ¬ rMax ≤ r := by omega
      have hcast : rMin + 1 + ((r - rMin - 1).toNat : ℤ) = r := by omega
      simp only [qsketchTruncPMF, ite_eq_right hnot1, ite_eq_right hnot2, hcast]
  rw [hbij, htel n]
  have hend : -(rMin + 1 + (n : ℤ)) = -rMax := by omega
  rw [hend]
  ring

end RegisterDistribution

/-! ### Likelihood, Score Function, Fisher Information, and MLE Uniqueness (§4.2) -/

section MLE

/-- Likelihood function $L(C)$ of QSketch given registers $R[1], \dots, R[m]$
(§4.2, eq. `eq:likelihood`). -/
def qsketchLikelihood {m : ℕ} (R : Fin m → ℤ) (C : ℝ) : ℝ :=
  ∏ j : Fin m, (Real.exp (-C * (2 : ℝ) ^ (-(R j + 1))) - Real.exp (-C * (2 : ℝ) ^ (-R j)))

/-- Score function $f(C) = \frac{d}{dC} \ln L(C)$ of QSketch (§4.2). -/
def qsketchScore {m : ℕ} (R : Fin m → ℤ) (C : ℝ) : ℝ :=
  ∑ j : Fin m, (2 : ℝ) ^ (-(R j + 1)) *
    ((2 - Real.exp (C * (2 : ℝ) ^ (-(R j + 1)))) /
      (Real.exp (C * (2 : ℝ) ^ (-(R j + 1))) - 1))

/-- Observed Fisher information $I_\Pi(C) = -f'(C) = -\frac{d^2}{dC^2} \ln L(C)$ (§4.2). -/
def qsketchObservedFisherInfo {m : ℕ} (R : Fin m → ℤ) (C : ℝ) : ℝ :=
  ∑ j : Fin m, ((2 : ℝ) ^ (-(R j + 1))) ^ 2 *
    Real.exp (C * (2 : ℝ) ^ (-(R j + 1))) /
      (Real.exp (C * (2 : ℝ) ^ (-(R j + 1))) - 1) ^ 2

/-- One Newton-Raphson update step
$\hat{C}^{(l+1)} = \hat{C}^{(l)} - f(\hat{C}^{(l)}) / f'(\hat{C}^{(l)})$ (§4.2). -/
def qsketchNewtonStep {m : ℕ} (R : Fin m → ℤ) (C : ℝ) : ℝ :=
  C + qsketchScore R C / qsketchObservedFisherInfo R C

/-- Initial cardinality estimate $\hat{C}^{(0)}_\Pi = (m - 1) / \sum_{j=1}^m 2^{-R[j]}$ for
Newton-Raphson (§4.2). -/
def qsketchInitEst {m : ℕ} (R : Fin m → ℤ) : ℝ :=
  ((m : ℝ) - 1) / ∑ j : Fin m, (2 : ℝ) ^ (-R j)

private lemma factor_pos (r : ℤ) {C : ℝ} (hC : 0 < C) :
    0 < Real.exp (-C * (2 : ℝ) ^ (-(r + 1))) - Real.exp (-C * (2 : ℝ) ^ (-r)) := by
  rw [sub_pos, Real.exp_lt_exp]
  have hlt := zpow_two_lt_succ r
  nlinarith

private lemma exp_pos_sub_one_pos (a : ℝ) (ha : 0 < a) {C : ℝ} (hC : 0 < C) :
    0 < Real.exp (C * a) - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hC ha))

/-- The QSketch likelihood $L(C)$ is strictly positive for $C > 0$. -/
theorem qsketchLikelihood_pos {m : ℕ} (R : Fin m → ℤ) {C : ℝ} (hC : 0 < C) :
    0 < qsketchLikelihood R C :=
  Finset.prod_pos fun j _ ↦ factor_pos (R j) hC

private lemma hasDerivAt_log_factor (r : ℤ) {C : ℝ} (hC : 0 < C) :
    HasDerivAt
      (fun x ↦ Real.log (Real.exp (-x * (2 : ℝ) ^ (-(r + 1))) - Real.exp (-x * (2 : ℝ) ^ (-r))))
      ((2 : ℝ) ^ (-(r + 1)) *
        ((2 - Real.exp (C * (2 : ℝ) ^ (-(r + 1)))) /
          (Real.exp (C * (2 : ℝ) ^ (-(r + 1))) - 1))) C := by
  let a : ℝ := (2 : ℝ) ^ (-(r + 1))
  have ha : 0 < a := zpow_two_pos _
  have h2a : (2 : ℝ) ^ (-r) = 2 * a := by
    dsimp only [a]
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]
    ring
  have hd1 : HasDerivAt (fun x ↦ Real.exp (-x * a)) (-a * Real.exp (-C * a)) C := by
    have hlin : HasDerivAt (fun x ↦ -x * a) (-a) C := by
      simpa using (hasDerivAt_id C).neg.mul_const a
    simpa [mul_comm] using hlin.exp
  have hd2 : HasDerivAt (fun x ↦ Real.exp (-x * (2 * a)))
      (-(2 * a) * Real.exp (-C * (2 * a))) C := by
    have hlin : HasDerivAt (fun x ↦ -x * (2 * a)) (-(2 * a)) C := by
      simpa using (hasDerivAt_id C).neg.mul_const (2 * a)
    simpa [mul_comm] using hlin.exp
  have hsub := hd1.fun_sub hd2
  have hpos : Real.exp (-C * a) - Real.exp (-C * (2 * a)) ≠ 0 := by
    rw [← h2a]
    exact (factor_pos r hC).ne'
  have hlog := hsub.log hpos
  have heq_fn : (fun x ↦ Real.log (Real.exp (-x * (2 : ℝ) ^ (-(r + 1))) -
      Real.exp (-x * (2 : ℝ) ^ (-r)))) =
      fun x ↦ Real.log (Real.exp (-x * a) - Real.exp (-x * (2 * a))) := by
    ext x; rw [h2a]
  rw [heq_fn]
  convert hlog using 1
  have hne : Real.exp (C * a) - 1 ≠ 0 := (exp_pos_sub_one_pos a ha hC).ne'
  have hexp_mul : Real.exp (-C * a) = Real.exp (-C * (2 * a)) * Real.exp (C * a) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_pos : Real.exp (-C * (2 * a)) ≠ 0 := (Real.exp_pos _).ne'
  change a * ((2 - Real.exp (C * a)) / (Real.exp (C * a) - 1)) =
    (-a * Real.exp (-C * a) - -(2 * a) * Real.exp (-C * (2 * a))) /
      (Real.exp (-C * a) - Real.exp (-C * (2 * a)))
  rw [hexp_mul]
  field_simp [hne, hexp_pos]
  ring

/-- Exact derivative of the log-likelihood function (§4.2):
$\frac{d}{dC} \ln L(C) = \sum_{j=1}^m 2^{-(R[j]+1)} \cdot
\frac{2 - e^{C \cdot 2^{-(R[j]+1)}}}{e^{C \cdot 2^{-(R[j]+1)}} - 1}$. -/
theorem hasDerivAt_log_qsketchLikelihood {m : ℕ} (R : Fin m → ℤ) {C : ℝ} (hC : 0 < C) :
    HasDerivAt (fun x ↦ Real.log (qsketchLikelihood R x)) (qsketchScore R C) C := by
  have hsum : HasDerivAt
      (fun x ↦ ∑ j : Fin m,
        Real.log (Real.exp (-x * (2 : ℝ) ^ (-(R j + 1))) - Real.exp (-x * (2 : ℝ) ^ (-R j))))
      (qsketchScore R C) C :=
    HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_log_factor (R j) hC
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hC] with x hx
  rw [qsketchLikelihood, Real.log_prod fun j _ ↦ (factor_pos (R j) hx).ne']

private lemma hasDerivAt_score_term (a : ℝ) (ha : 0 < a) {C : ℝ} (hC : 0 < C) :
    HasDerivAt (fun x ↦ a * ((2 - Real.exp (x * a)) / (Real.exp (x * a) - 1)))
      (-(a ^ 2 * Real.exp (C * a) / (Real.exp (C * a) - 1) ^ 2)) C := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (x * a)) (Real.exp (C * a) * a) C := by
    simpa using ((hasDerivAt_id C).mul_const a).exp
  have hnum : HasDerivAt (fun x ↦ 2 - Real.exp (x * a)) (-(Real.exp (C * a) * a)) C := by
    simpa using (hasDerivAt_const C (2 : ℝ)).fun_sub hexp
  have hden : HasDerivAt (fun x ↦ Real.exp (x * a) - 1) (Real.exp (C * a) * a) C := by
    simpa using hexp.fun_sub (hasDerivAt_const C (1 : ℝ))
  have hne : Real.exp (C * a) - 1 ≠ 0 := (exp_pos_sub_one_pos a ha hC).ne'
  have hdiv := (hnum.fun_div hden hne).const_mul a
  convert hdiv using 1
  field_simp [hne]
  ring

/-- Exact derivative of the score function (§4.2): $f'(C) = -I_\Pi(C)$. -/
theorem hasDerivAt_qsketchScore {m : ℕ} (R : Fin m → ℤ) {C : ℝ} (hC : 0 < C) :
    HasDerivAt (qsketchScore R) (-qsketchObservedFisherInfo R C) C := by
  unfold qsketchScore qsketchObservedFisherInfo
  rw [← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦
    hasDerivAt_score_term ((2 : ℝ) ^ (-(R j + 1))) (zpow_two_pos _) hC

/-- The observed Fisher information $I_\Pi(C) = -f'(C)$ is strictly positive for $m \ge 1$
and $C > 0$. -/
theorem qsketchObservedFisherInfo_pos {m : ℕ} (hm : 0 < m) (R : Fin m → ℤ)
    {C : ℝ} (hC : 0 < C) :
    0 < qsketchObservedFisherInfo R C := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine Finset.sum_pos (fun j _ ↦ ?_) Finset.univ_nonempty
  have ha : 0 < (2 : ℝ) ^ (-(R j + 1)) := zpow_two_pos _
  have hden : 0 < (Real.exp (C * (2 : ℝ) ^ (-(R j + 1))) - 1) ^ 2 :=
    sq_pos_of_pos (exp_pos_sub_one_pos _ ha hC)
  exact div_pos (mul_pos (sq_pos_of_pos ha) (Real.exp_pos _)) hden

/-- The score function $f(C)$ is strictly decreasing on $(0, \infty)$ for $m \ge 1$. -/
theorem qsketchScore_strictAntiOn {m : ℕ} (hm : 0 < m) (R : Fin m → ℤ) :
    StrictAntiOn (qsketchScore R) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_qsketchScore R hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_qsketchScore R hx).deriv]
    exact neg_neg_of_pos (qsketchObservedFisherInfo_pos hm R hx)

/-- Existence and uniqueness of the positive MLE root $f(\hat{C}) = 0$ of QSketch (§4.2). -/
theorem existsUnique_qsketchMLE {m : ℕ} (hm : 0 < m) (R : Fin m → ℤ) :
    ∃! C_hat : ℝ, 0 < C_hat ∧ qsketchScore R C_hat = 0 := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  let aMax : ℝ := Finset.univ.sup' hne (fun j ↦ (2 : ℝ) ^ (-(R j + 1)))
  let aMin : ℝ := Finset.univ.inf' hne (fun j ↦ (2 : ℝ) ^ (-(R j + 1)))
  have haMax_pos : 0 < aMax :=
    lt_of_lt_of_le (zpow_two_pos _) (Finset.le_sup' (fun j ↦ (2 : ℝ) ^ (-(R j + 1)))
      (Finset.mem_univ ⟨0, hm⟩))
  have haMin_pos : 0 < aMin :=
    (Finset.lt_inf'_iff hne).mpr fun j _ ↦ zpow_two_pos _
  let cLo : ℝ := Real.log (3 / 2) / aMax
  let cHi : ℝ := Real.log 3 / aMin
  have hcLo_pos : 0 < cLo :=
    div_pos (Real.log_pos (by norm_num)) haMax_pos
  have hcHi_pos : 0 < cHi :=
    div_pos (Real.log_pos (by norm_num)) haMin_pos
  have hf_lo : 0 < qsketchScore R cLo := by
    refine Finset.sum_pos (fun j _ ↦ ?_) hne
    have haj_pos : 0 < (2 : ℝ) ^ (-(R j + 1)) := zpow_two_pos _
    have haj_le : (2 : ℝ) ^ (-(R j + 1)) ≤ aMax :=
      Finset.le_sup' (fun k ↦ (2 : ℝ) ^ (-(R k + 1))) (Finset.mem_univ j)
    have hmul : cLo * (2 : ℝ) ^ (-(R j + 1)) ≤ Real.log (3 / 2) := by
      dsimp only [cLo]
      rw [div_mul_eq_mul_div, div_le_iff₀ haMax_pos]
      exact mul_le_mul_of_nonneg_left haj_le (Real.log_nonneg (by norm_num))
    have hexp_le : Real.exp (cLo * (2 : ℝ) ^ (-(R j + 1))) ≤ 3 / 2 := by
      calc Real.exp (cLo * (2 : ℝ) ^ (-(R j + 1)))
          ≤ Real.exp (Real.log (3 / 2)) := Real.exp_le_exp.mpr hmul
        _ = 3 / 2 := Real.exp_log (by norm_num)
    exact mul_pos haj_pos (div_pos (by linarith) (exp_pos_sub_one_pos _ haj_pos hcLo_pos))
  have hf_hi : qsketchScore R cHi < 0 := by
    refine Finset.sum_neg (fun j _ ↦ ?_) hne
    have haj_pos : 0 < (2 : ℝ) ^ (-(R j + 1)) := zpow_two_pos _
    have haj_ge : aMin ≤ (2 : ℝ) ^ (-(R j + 1)) :=
      Finset.inf'_le (fun k ↦ (2 : ℝ) ^ (-(R k + 1))) (Finset.mem_univ j)
    have hmul : Real.log 3 ≤ cHi * (2 : ℝ) ^ (-(R j + 1)) := by
      dsimp only [cHi]
      rw [div_mul_eq_mul_div, le_div_iff₀ haMin_pos]
      exact mul_le_mul_of_nonneg_left haj_ge (Real.log_nonneg (by norm_num))
    have hexp_ge : 3 ≤ Real.exp (cHi * (2 : ℝ) ^ (-(R j + 1))) := by
      calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp (cHi * (2 : ℝ) ^ (-(R j + 1))) := Real.exp_le_exp.mpr hmul
    exact mul_neg_of_pos_of_neg haj_pos
      (div_neg_of_neg_of_pos (by linarith) (exp_pos_sub_one_pos _ haj_pos hcHi_pos))
  have hlo_lt_hi : cLo < cHi := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hf_hi; linarith
    · have := qsketchScore_strictAntiOn hm R hcHi_pos hcLo_pos hlt
      linarith
  have hcont : ContinuousOn (qsketchScore R) (Set.Icc cLo cHi) := fun x hx ↦
    (hasDerivAt_qsketchScore R (lt_of_lt_of_le hcLo_pos hx.1)).continuousAt.continuousWithinAt
  have hzero_mem : (0 : ℝ) ∈ Set.Icc (qsketchScore R cHi) (qsketchScore R cLo) :=
    ⟨hf_hi.le, hf_lo.le⟩
  obtain ⟨C_hat, hC_mem, hC_zero⟩ := intermediate_value_Icc' hlo_lt_hi.le hcont hzero_mem
  have hC_pos : 0 < C_hat := lt_of_lt_of_le hcLo_pos hC_mem.1
  refine ⟨C_hat, ⟨hC_pos, hC_zero⟩, ?_⟩
  intro C' ⟨hC'_pos, hC'_zero⟩
  rcases lt_trichotomy C' C_hat with hlt | rfl | hgt
  · have := qsketchScore_strictAntiOn hm R hC'_pos hC_pos hlt
    linarith
  · rfl
  · have := qsketchScore_strictAntiOn hm R hC_pos hC'_pos hgt
    linarith

/-- Any positive zero of `qsketchScore R` is the strict global maximizer of `qsketchLikelihood R`
on `(0, ∞)` (§4.2). -/
theorem qsketchMLE_isStrictGlobalMax {m : ℕ} (hm : 0 < m) (R : Fin m → ℤ)
    {C_hat : ℝ} (hC_hat : 0 < C_hat) (hroot : qsketchScore R C_hat = 0)
    {C : ℝ} (hC : 0 < C) (hne : C ≠ C_hat) :
    qsketchLikelihood R C < qsketchLikelihood R C_hat := by
  rw [← Real.log_lt_log_iff (qsketchLikelihood_pos R hC) (qsketchLikelihood_pos R hC_hat)]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : StrictMonoOn (fun x ↦ Real.log (qsketchLikelihood R x)) (Set.Ioc 0 C_hat) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 C_hat) ?_ ?_
      · intro x hx
        exact (hasDerivAt_log_qsketchLikelihood R hx.1).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hasDerivAt_log_qsketchLikelihood R hx.1).deriv]
        have := qsketchScore_strictAntiOn hm R hx.1 hC_hat hx.2
        linarith
    exact hmono ⟨hC, hlt.le⟩ ⟨hC_hat, le_rfl⟩ hlt
  · have hanti : StrictAntiOn (fun x ↦ Real.log (qsketchLikelihood R x)) (Set.Ici C_hat) := by
      refine strictAntiOn_of_deriv_neg (convex_Ici C_hat) ?_ ?_
      · intro x hx
        exact (hasDerivAt_log_qsketchLikelihood R
          (lt_of_lt_of_le hC_hat hx)).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hxpos : 0 < x := lt_trans hC_hat hx
        rw [(hasDerivAt_log_qsketchLikelihood R hxpos).deriv]
        have := qsketchScore_strictAntiOn hm R hC_hat hxpos hx
        linarith
    exact hanti le_rfl hgt.le hgt

/-- Truncated QSketch likelihood function (§4.2). -/
def qsketchTruncLikelihood {m : ℕ} (rMin rMax : ℤ) (R : Fin m → ℤ) (C : ℝ) : ℝ :=
  ∏ j : Fin m, qsketchTruncPMF rMin rMax (R j) C

/-- When all registers equal `rMin` (or `≤ rMin`), the truncated likelihood is strictly
decreasing on `(0, ∞)` and hence has no extremum (§4.2). -/
theorem qsketchTruncLikelihood_strictAntiOn_of_all_le {m : ℕ} (hm : 0 < m)
    {rMin rMax : ℤ} {R : Fin m → ℤ} (hall : ∀ j, R j ≤ rMin) :
    StrictAntiOn (qsketchTruncLikelihood rMin rMax R) (Set.Ioi 0) := by
  intro C₁ hC₁ C₂ hC₂ hlt
  rw [mem_Ioi] at hC₁ hC₂
  have heq : ∀ C, qsketchTruncLikelihood rMin rMax R C =
      Real.exp (-((m : ℝ) * C * (2 : ℝ) ^ (-(rMin + 1)))) := by
    intro C
    unfold qsketchTruncLikelihood qsketchTruncPMF
    rw [Finset.prod_congr rfl fun j _ ↦ ite_eq_left (hall j),
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
    congr 1; ring
  rw [heq C₁, heq C₂, Real.exp_lt_exp]
  have hcoeff : (0 : ℝ) < (m : ℝ) * (2 : ℝ) ^ (-(rMin + 1)) :=
    mul_pos (Nat.cast_pos.mpr hm) (zpow_two_pos _)
  have hmul : (m : ℝ) * (2 : ℝ) ^ (-(rMin + 1)) * C₁ <
      (m : ℝ) * (2 : ℝ) ^ (-(rMin + 1)) * C₂ := mul_lt_mul_of_pos_left hlt hcoeff
  linarith

/-- When all registers equal `rMax` (or `≥ rMax`, with `rMin < rMax`), the truncated likelihood
is strictly increasing on `(0, ∞)` and hence has no extremum (§4.2). -/
theorem qsketchTruncLikelihood_strictMonoOn_of_all_ge {m : ℕ} (hm : 0 < m)
    {rMin rMax : ℤ} (hrr : rMin < rMax) {R : Fin m → ℤ} (hall : ∀ j, rMax ≤ R j) :
    StrictMonoOn (qsketchTruncLikelihood rMin rMax R) (Set.Ioi 0) := by
  intro C₁ hC₁ C₂ hC₂ hlt
  rw [mem_Ioi] at hC₁ hC₂
  have heq : ∀ C, qsketchTruncLikelihood rMin rMax R C =
      (1 - Real.exp (-C * (2 : ℝ) ^ (-rMax))) ^ m := by
    intro C
    unfold qsketchTruncLikelihood qsketchTruncPMF
    have hnot : ∀ j, ¬ R j ≤ rMin := fun j ↦ not_le.mpr (lt_of_lt_of_le hrr (hall j))
    rw [Finset.prod_congr rfl fun j _ ↦ by
        rw [ite_eq_right (hnot j), ite_eq_left (hall j)],
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [heq C₁, heq C₂]
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (-rMax) := zpow_two_pos _
  have hnonneg : 0 ≤ 1 - Real.exp (-C₁ * (2 : ℝ) ^ (-rMax)) := by
    have : Real.exp (-C₁ * (2 : ℝ) ^ (-rMax)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith
  have hbase : 1 - Real.exp (-C₁ * (2 : ℝ) ^ (-rMax)) <
      1 - Real.exp (-C₂ * (2 : ℝ) ^ (-rMax)) := by
    have : Real.exp (-C₂ * (2 : ℝ) ^ (-rMax)) < Real.exp (-C₁ * (2 : ℝ) ^ (-rMax)) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    linarith
  exact pow_lt_pow_left₀ hbase hnonneg (Nat.ne_of_gt hm)

end MLE

/-! ### Theorem 1: Truncation Probability Bound (§4.2, Appendix A.2) -/

section Theorem1

/-- **Theorem 1** (`\label{theorem1}`, §4.2 & Appendix A.2):
For $0 < \varepsilon < 1$, if
$-2^{r_{\min}+1} \ln \varepsilon < C_\Pi < -2^{r_{\max}} \ln(1 - \varepsilon)$,
then each register $R[j]$ satisfies
$\Pr(R[j] \le r_{\min} \vee R[j] \ge r_{\max}) < 2\varepsilon$. -/
theorem theorem1_register_truncation_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {rMin rMax : ℤ} {ε C : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC_lo : -((2 : ℝ) ^ (rMin + 1)) * Real.log ε < C)
    (hC_hi : C < -((2 : ℝ) ^ rMax) * Real.log (1 - ε))
    (hX : HasLaw X (expMeasure C) P) :
    P.real {ω | quantize (X ω) ≤ rMin ∨ rMax ≤ quantize (X ω)} < 2 * ε := by
  have hC_pos : 0 < C := by
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε0 hε1
    have hlo_pos : 0 < -((2 : ℝ) ^ (rMin + 1)) * Real.log ε :=
      mul_pos_of_neg_of_neg (neg_lt_zero.mpr (zpow_two_pos _)) hlog_neg
    exact lt_trans hlo_pos hC_lo
  have hlo_prob : P.real {ω | quantize (X ω) ≤ rMin} < ε := by
    rw [qsketch_register_le_prob hC_pos hX rMin, ← Real.exp_log hε0, Real.exp_lt_exp]
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (rMin + 1) := zpow_two_pos _
    have hinv : (2 : ℝ) ^ (-(rMin + 1)) = ((2 : ℝ) ^ (rMin + 1))⁻¹ := zpow_neg _ _
    rw [hinv, neg_mul, ← div_eq_mul_inv, neg_lt, lt_div_iff₀ hpow_pos]
    linarith
  have hhi_prob : P.real {ω | rMax ≤ quantize (X ω)} < ε := by
    rw [qsketch_register_ge_prob hC_pos hX rMax]
    have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
    have hexp : 1 - ε < Real.exp (-C * (2 : ℝ) ^ (-rMax)) := by
      rw [← Real.exp_log h1ε, Real.exp_lt_exp]
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ rMax := zpow_two_pos _
      have hinv : (2 : ℝ) ^ (-rMax) = ((2 : ℝ) ^ rMax)⁻¹ := zpow_neg _ _
      rw [hinv, neg_mul, ← div_eq_mul_inv, lt_neg, div_lt_iff₀ hpow_pos]
      linarith
    linarith
  have hunion : P.real {ω | quantize (X ω) ≤ rMin ∨ rMax ≤ quantize (X ω)} ≤
      P.real {ω | quantize (X ω) ≤ rMin} + P.real {ω | rMax ≤ quantize (X ω)} :=
    measureReal_union_le {ω | quantize (X ω) ≤ rMin} {ω | rMax ≤ quantize (X ω)}
  linarith

/-- Corollary of **Theorem 1**: the probability that a register value falls
outside the discrete set $\{r_{\min}, \dots, r_{\max}\}$ is strictly less than $2\varepsilon$. -/
theorem theorem1_register_out_of_range_prob_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {rMin rMax : ℤ} {ε C : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC_lo : -((2 : ℝ) ^ (rMin + 1)) * Real.log ε < C)
    (hC_hi : C < -((2 : ℝ) ^ rMax) * Real.log (1 - ε))
    (hX : HasLaw X (expMeasure C) P) :
    P.real {ω | quantize (X ω) < rMin ∨ rMax < quantize (X ω)} < 2 * ε := by
  have hsub : {ω | quantize (X ω) < rMin ∨ rMax < quantize (X ω)} ⊆
      {ω | quantize (X ω) ≤ rMin ∨ rMax ≤ quantize (X ω)} := by
    intro ω hω
    rcases hω with h | h
    · exact Or.inl h.le
    · exact Or.inr h.le
  exact lt_of_le_of_lt (measureReal_mono hsub)
    (theorem1_register_truncation_prob_bound hε0 hε1 hC_lo hC_hi hX)

/-- Union bound across all $m$ registers of a QSketch under Theorem 1's range hypothesis:
the probability that *any* register hits or exceeds the truncation boundaries is `< 2 * m * ε`. -/
theorem theorem1_sketch_union_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} (hm : 0 < m) {R : Fin m → Ω → ℝ} {rMin rMax : ℤ}
    {ε C : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hC_lo : -((2 : ℝ) ^ (rMin + 1)) * Real.log ε < C)
    (hC_hi : C < -((2 : ℝ) ^ rMax) * Real.log (1 - ε))
    (hR : ∀ j : Fin m, HasLaw (R j) (expMeasure C) P) :
    P.real {ω | ∃ j : Fin m, quantize (R j ω) ≤ rMin ∨ rMax ≤ quantize (R j ω)} <
      2 * (m : ℝ) * ε := by
  have hset : {ω | ∃ j : Fin m, quantize (R j ω) ≤ rMin ∨ rMax ≤ quantize (R j ω)} =
      ⋃ j ∈ (Finset.univ : Finset (Fin m)),
        {ω | quantize (R j ω) ≤ rMin ∨ rMax ≤ quantize (R j ω)} := by
    ext ω; simp
  rw [hset]
  have hle := measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset (Fin m))
    (fun j ↦ {ω | quantize (R j ω) ≤ rMin ∨ rMax ≤ quantize (R j ω)})
  have hlt : ∑ j : Fin m, P.real {ω | quantize (R j ω) ≤ rMin ∨ rMax ≤ quantize (R j ω)} <
      ∑ _j : Fin m, (2 * ε) := by
    refine Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩) fun j _ ↦ ?_
    exact theorem1_register_truncation_prob_bound hε0 hε1 hC_lo hC_hi (hR j)
  calc P.real (⋃ j ∈ (Finset.univ : Finset (Fin m)),
          {ω | quantize (R j ω) ≤ rMin ∨ rMax ≤ quantize (R j ω)})
      ≤ ∑ j : Fin m, P.real {ω | quantize (R j ω) ≤ rMin ∨ rMax ≤ quantize (R j ω)} := hle
    _ < ∑ _j : Fin m, (2 * ε) := hlt
    _ = 2 * (m : ℝ) * ε := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        ring

/-- Concrete 8-bit register instantiation of Theorem 1 (§4.2):
with `rMin = -127`, `rMax = 127`, and `ε = 1 / 1000`, whenever
`7 * 2^(-126) ≤ C ≤ 2^127 / 1000`, each register avoids truncation with probability
strictly greater than `998 / 1000`. -/
theorem theorem1_eight_bit_example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {C : ℝ}
    (hC_lo : 7 * (2 : ℝ) ^ (-126 : ℤ) ≤ C)
    (hC_hi : C ≤ (2 : ℝ) ^ (127 : ℤ) / 1000)
    (hX : HasLaw X (expMeasure C) P) :
    P.real {ω | quantize (X ω) ≤ -127 ∨ 127 ≤ quantize (X ω)} < 2 / 1000 := by
  have hε0 : (0 : ℝ) < 1 / 1000 := by norm_num
  have hε1 : (1 : ℝ) / 1000 < 1 := by norm_num
  have hlo : -((2 : ℝ) ^ ((-127 : ℤ) + 1)) * Real.log (1 / 1000) < C := by
    have hlog : -Real.log (1 / 1000 : ℝ) < 7 := by
      rw [one_div, Real.log_inv, neg_neg, Real.log_lt_iff_lt_exp (by norm_num)]
      have he : (2.71828 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2.71828 : ℝ) ^ (7 : ℕ) < (Real.exp 1) ^ (7 : ℕ) :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (-126 : ℤ) := zpow_two_pos _
    have h1 : -((2 : ℝ) ^ ((-127 : ℤ) + 1)) * Real.log (1 / 1000) =
        (2 : ℝ) ^ (-126 : ℤ) * (-Real.log (1 / 1000)) := by
      have hexp : (-127 : ℤ) + 1 = -126 := by omega
      rw [hexp]; ring
    rw [h1]
    have hmul : (2 : ℝ) ^ (-126 : ℤ) * (-Real.log (1 / 1000)) < 7 * (2 : ℝ) ^ (-126 : ℤ) := by
      rw [mul_comm (7 : ℝ)]
      exact mul_lt_mul_of_pos_left hlog h2
    exact lt_of_lt_of_le hmul hC_lo
  have hhi : C < -((2 : ℝ) ^ (127 : ℤ)) * Real.log (1 - 1 / 1000) := by
    have hlog : Real.log (1 - 1 / 1000 : ℝ) < -(1 / 1000 : ℝ) := by
      have h := Real.log_lt_sub_one_of_pos (x := 1 - 1 / 1000) (by norm_num) (by norm_num)
      linarith
    have h2 : (0 : ℝ) < (2 : ℝ) ^ (127 : ℤ) := zpow_two_pos _
    have hmul : (2 : ℝ) ^ (127 : ℤ) * Real.log (1 - 1 / 1000) <
        (2 : ℝ) ^ (127 : ℤ) * (-(1 / 1000 : ℝ)) := mul_lt_mul_of_pos_left hlog h2
    linarith
  simpa [div_eq_mul_inv] using theorem1_register_truncation_prob_bound hε0 hε1 hlo hhi hX

end Theorem1

end Papers.arxiv_2406_19143
