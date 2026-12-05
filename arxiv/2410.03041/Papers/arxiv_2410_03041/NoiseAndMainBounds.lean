module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabyasachi Chatterjee, "Minmax Trend
   Filtering: Generalizations of Total Variation Denoising via a Local Minmax/Maxmin Formula",
   arXiv:2410.03041 (v4), https://arxiv.org/abs/2410.03041. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03041.DiscretePolyProjection
public import Papers.arxiv_2410_03041.WellPosednessAndDeterm
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# Effective Noise Bound and Main Estimation Error Theorem (`arXiv:2410.03041v4`)

Formalization of sub-Gaussian linear-combination, tail, maximal (`lem:subgmax`), and $L^p$-moment
helpers, local polynomial projection sub-Gaussianity, standard-Gaussian coordinate helpers,
Proposition `prop:noise` (`1 - n^(-c)` effective noise bound for all `1 ≤ n`), and simultaneous
Theorem `thm:maingeneral` (both general closed-interval family and full MTF forms, uniform over
all signals `θstar`, tuning parameters `lam > 0`, valid estimators `θhat`, and locations `i`)
from `arXiv:2410.03041v4`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

`mainresults.tex` (`\label{thm:maingeneral}`, `\label{eq:thmbound}`) and `mainthmproof.tex`
(`\label{lem:subgmax}`, `\label{prop:noise}`) of `arXiv:2410.03041v4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2410_03041

open MeasureTheory ProbabilityTheory Finset Real
open scoped NNReal ENNReal BigOperators

/-! ### 1. Sub-Gaussian Linear Combinations, Tails, and $L^p$ Moment Bounds -/

/-- Monotonicity of `HasSubgaussianMGF` in the variance proxy parameter. -/
theorem hasSubgaussianMGF_mono {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} {v w : ℝ≥0} (hZ : HasSubgaussianMGF Z v P) (hvw : v ≤ w) :
    HasSubgaussianMGF Z w P where
  integrable_exp_mul := hZ.integrable_exp_mul
  mgf_le t := (hZ.mgf_le t).trans <| Real.exp_le_exp.mpr <| by
    have hv : (v : ℝ) ≤ w := hvw; have ht : 0 ≤ t ^ 2 / 2 := (by positivity); nlinarith

/-- Linear combination of independent sub-Gaussian random variables is sub-Gaussian with proxy
`‖w‖₂² * v`. -/
theorem hasSubgaussianMGF_linearComb {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [Fintype ι] {X : ι → Ω → ℝ} {v : ℝ≥0}
    (h_indep : iIndepFun X P) (h_subG : ∀ t, HasSubgaussianMGF (X t) v P) (w : ι → ℝ) :
    HasSubgaussianMGF (fun ω ↦ ∑ t : ι, w t * X t ω)
      (NNReal.mk (∑ t : ι, w t ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v) P := by
  have h_sum := HasSubgaussianMGF.sum_of_iIndepFun
    (h_indep.comp (fun t x ↦ w t * x) (fun t ↦ measurable_const_mul (w t)))
    (c := fun t ↦ NNReal.mk (w t ^ 2) (sq_nonneg (w t)) * v) (s := Finset.univ)
    (fun t _ ↦ (h_subG t).const_mul (w t))
  have h_proxy : (∑ t : ι, NNReal.mk (w t ^ 2) (sq_nonneg (w t)) * v) =
      NNReal.mk (∑ t : ι, w t ^ 2) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) * v := by
    apply NNReal.eq; push_cast; rw [Finset.sum_mul]
  rwa [h_proxy] at h_sum

/-- Two-sided Chernoff tail bound for a sub-Gaussian random variable. -/
theorem hasSubgaussianMGF_abs_tail {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasSubgaussianMGF Z v P) {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ |Z ω|} ≤ 2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
  have hsub : {ω | ε ≤ |Z ω|} ⊆ {ω | ε ≤ Z ω} ∪ {ω | ε ≤ -Z ω} := fun ω hω ↦
    (le_abs'.mp (Set.mem_ofPred_eq.mp hω)).elim
      (fun h ↦ Set.mem_union_right _ (Set.mem_ofPred_eq.mpr (le_neg.mpr h)))
      (fun h ↦ Set.mem_union_left _ (Set.mem_ofPred_eq.mpr h))
  calc P.real {ω | ε ≤ |Z ω|}
      ≤ P.real {ω | ε ≤ Z ω} + P.real {ω | ε ≤ -Z ω} :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ _ := add_le_add (hZ.measure_ge_le hε) (hZ.neg.measure_ge_le hε)
    _ = 2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by ring

/-- Union tail bound for the supremum of finitely many sub-Gaussian random variables. -/
theorem hasSubgaussianMGF_finset_sup'_tail {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset ι} (hS : S.Nonempty)
    {Z : ι → Ω → ℝ} {v : ℝ≥0} (hZ : ∀ k ∈ S, HasSubgaussianMGF (Z k) v P)
    {ε : ℝ} (hε : 0 ≤ ε) :
    P.real {ω | ε ≤ S.sup' hS (fun k ↦ |Z k ω|)} ≤
      2 * (S.card : ℝ) * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
  have hsub : {ω | ε ≤ S.sup' hS (fun k ↦ |Z k ω|)} ⊆ ⋃ k ∈ S, {ω | ε ≤ |Z k ω|} :=
    fun ω hω ↦ let ⟨k, hk, hle⟩ := (Finset.le_sup'_iff hS).mp (Set.mem_ofPred_eq.mp hω)
      Set.mem_iUnion₂.mpr ⟨k, hk, hle⟩
  calc P.real {ω | ε ≤ S.sup' hS (fun k ↦ |Z k ω|)}
      ≤ ∑ k ∈ S, P.real {ω | ε ≤ |Z k ω|} :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le S _)
    _ ≤ ∑ _k ∈ S, (2 * Real.exp (-ε ^ 2 / (2 * (v : ℝ)))) :=
        Finset.sum_le_sum fun k hk ↦ hasSubgaussianMGF_abs_tail (hZ k hk) hε
    _ = 2 * (S.card : ℝ) * Real.exp (-ε ^ 2 / (2 * (v : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

private lemma exp_one_le_four : Real.exp 1 ≤ 4 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  have h2 : Real.exp (1 / 2) ≤ 2 := by
    rw [show (1 / 2 : ℝ) = -(-1 / 2) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith)
  rw [show (1 : ℝ) = (2 : ℕ) * (1 / 2) by norm_num, Real.exp_nat_mul]
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

/-- Even-order moment bound `E[Z^(2m)] ≤ (4 * exp 1 * v * m)^m` for `m ≥ 1`. -/
theorem hasSubgaussianMGF_even_moment_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Z : Ω → ℝ} {v : ℝ≥0} (hZ : HasSubgaussianMGF Z v P) {m : ℕ} (hm : 0 < m) :
    Integrable (fun ω ↦ (Z ω) ^ (2 * m)) P ∧
      ∫ ω, (Z ω) ^ (2 * m) ∂P ≤ (4 * Real.exp 1 * (v : ℝ) * (m : ℝ)) ^ m := by
  have hpow_meas : AEStronglyMeasurable (fun ω ↦ (Z ω) ^ (2 * m)) P := by
    simpa [pow_mul] using
      (hZ.aestronglyMeasurable.aemeasurable.pow_const (2 * m)).aestronglyMeasurable
  have hpoint : ∀ (t : ℝ) (ht : 0 ≤ t) (ω : Ω), t ^ (2 * m) * (Z ω) ^ (2 * m) ≤
      ((2 * m).factorial : ℝ) * (Real.exp (t * Z ω) + Real.exp ((-t) * Z ω)) := fun t ht ω ↦ by
    have hfac := Real.pow_div_factorial_le_exp (t * |Z ω|) (mul_nonneg ht (abs_nonneg _)) (2 * m)
    have hfac_pos : (0 : ℝ) < ((2 * m).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hexp : Real.exp (t * |Z ω|) ≤ Real.exp (t * Z ω) + Real.exp ((-t) * Z ω) := by
      rcases le_or_gt 0 (Z ω) with h0 | h0
      · rw [abs_of_nonneg h0]; linarith [Real.exp_pos ((-t) * Z ω)]
      · rw [abs_of_neg h0, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * Z ω)]
    rw [show t ^ (2 * m) * (Z ω) ^ (2 * m) = (t * |Z ω|) ^ (2 * m) by
      rw [mul_pow, pow_mul |Z ω| 2 m, sq_abs, ← pow_mul]]
    exact ((div_le_iff₀ hfac_pos).mp hfac).trans_eq (mul_comm _ _) |>.trans
      (mul_le_mul_of_nonneg_left hexp hfac_pos.le)
  have hint : Integrable (fun ω ↦ (Z ω) ^ (2 * m)) P := by
    refine Integrable.mono' (((hZ.integrable_exp_mul 1).add
      (hZ.integrable_exp_mul (-1))).const_mul ((2 * m).factorial : ℝ)) hpow_meas
      (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity)]; simpa using hpoint 1 zero_le_one ω
  refine ⟨hint, ?_⟩
  by_cases hv : (v : ℝ) = 0
  · obtain rfl : v = 0 := NNReal.coe_injective hv
    have hzero : (fun ω ↦ (Z ω) ^ (2 * m)) =ᵐ[P] 0 := by
      filter_upwards [hZ.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω
      simp [hω, Nat.mul_ne_zero two_ne_zero hm.ne']
    rw [integral_congr_ae hzero]; simp [zero_pow hm.ne']
  · have hv_pos : 0 < (v : ℝ) := lt_of_le_of_ne v.coe_nonneg (Ne.symm hv)
    let t : ℝ := Real.sqrt ((2 * m : ℝ) / (v : ℝ))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have ht_sq : t ^ 2 = (2 * m : ℝ) / (v : ℝ) := Real.sq_sqrt (by positivity)
    have hmgf : ∀ s : ℝ, s ^ 2 = (2 * m : ℝ) / (v : ℝ) →
        ∫ ω, Real.exp (s * Z ω) ∂P ≤ Real.exp (m : ℝ) := fun s hs ↦ by
      simpa [mgf, hs, show (v : ℝ) * ((2 * m : ℝ) / (v : ℝ)) / 2 = m by
        field_simp [hv_pos.ne']] using hZ.mgf_le s
    have h_mono : t ^ (2 * m) * ∫ ω, (Z ω) ^ (2 * m) ∂P ≤
        ((2 * m).factorial : ℝ) * (2 * Real.exp (m : ℝ)) := by
      have hm1 := integral_mono (hint.const_mul _) (((hZ.integrable_exp_mul t).add
        (hZ.integrable_exp_mul (-t))).const_mul _) (fun ω ↦ hpoint t ht_pos.le ω)
      dsimp only [Pi.add_apply] at hm1
      rw [integral_const_mul, integral_const_mul,
        integral_add (hZ.integrable_exp_mul t) (hZ.integrable_exp_mul (-t))] at hm1
      exact hm1.trans (mul_le_mul_of_nonneg_left
        (by linarith [hmgf t ht_sq, hmgf (-t) (by rw [neg_sq, ht_sq])]) (by positivity))
    have h_fac_le : ((2 * m).factorial : ℝ) ≤ ((2 * m : ℝ) ^ 2) ^ m := by
      exact_mod_cast (show (2 * m).factorial ≤ ((2 * m) ^ 2) ^ m by
        rw [← pow_mul]; exact Nat.factorial_le_pow (2 * m))
    have h_exp_le : 2 * Real.exp (m : ℝ) ≤ (2 * Real.exp 1) ^ m := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_one]
      exact mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm) (Real.exp_pos _).le
    have h_le1 := h_mono.trans <|
      (mul_le_mul h_fac_le h_exp_le (by positivity) (by positivity)).trans_eq (mul_pow _ _ _).symm
    have h_div_eq : ((2 * m : ℝ) ^ 2 * (2 * Real.exp 1)) ^ m / t ^ (2 * m) =
        (4 * Real.exp 1 * (v : ℝ) * (m : ℝ)) ^ m := by
      rw [pow_mul, ht_sq, ← div_pow]; congr 1; field_simp [hv_pos.ne']; ring
    exact (le_div_iff₀' (pow_pos ht_pos _)).mpr h_le1 |>.trans_eq h_div_eq

private lemma eLpNorm_fin_even_pow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} {m : ℕ} (hm : 0 < m) (hf_meas : AEStronglyMeasurable f P)
    (hint : Integrable (fun ω ↦ (f ω) ^ (2 * m)) P) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∫ ω, (f ω) ^ (2 * m) ∂P ≤ B ^ m) :
    eLpNorm f (ENNReal.ofReal (2 * m : ℝ)) P ≤ ENNReal.ofReal (Real.sqrt B) := by
  have hq_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp [hm.ne']) ENNReal.ofReal_ne_top hf_meas,
    ENNReal.toReal_ofReal hq_pos.le]
  have h_eq : ∀ ω, ‖f ω‖ₑ ^ (2 * m : ℝ) = ENNReal.ofReal ((f ω) ^ (2 * m)) := fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le,
      show (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) by norm_cast, Real.rpow_natCast,
      pow_mul, sq_abs, ← pow_mul]
  have hint_nn : 0 ≤ ∫ ω, (f ω) ^ (2 * m) ∂P :=
    integral_nonneg fun ω ↦ by rw [pow_mul]; positivity
  simp_rw [h_eq]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all P fun ω ↦ by dsimp only; rw [pow_mul]; positivity),
    ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity)]
  refine ENNReal.ofReal_le_ofReal <|
    (Real.rpow_le_rpow hint_nn hbound (by positivity)).trans_eq ?_
  rw [← Real.rpow_natCast B m, ← Real.rpow_mul hB, Real.sqrt_eq_rpow]
  congr 1; have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'; field_simp [hm0]

/-- $L^p$ norm bound for a single sub-Gaussian random variable (`1 ≤ p`). -/
theorem hasSubgaussianMGF_eLpNorm_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ} {v : ℝ≥0}
    (hZ : HasSubgaussianMGF Z v P) {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm Z (ENNReal.ofReal p) P ≤ ENNReal.ofReal (5 * Real.sqrt (v : ℝ) * Real.sqrt p) := by
  let m : ℕ := Nat.ceil (p / 2)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hm_le : (m : ℝ) ≤ (3 / 2 : ℝ) * p := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ p / 2)]
  obtain ⟨hint, hmom⟩ := hasSubgaussianMGF_even_moment_le hZ hm_pos
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal
    (by linarith [Nat.le_ceil (p / 2)] : p ≤ (2 * m : ℝ)))).trans
    ((eLpNorm_fin_even_pow_le hm_pos hZ.aestronglyMeasurable hint (by positivity) hmom).trans
      (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)))
  have h1 : 4 * Real.exp 1 * (v : ℝ) * (m : ℝ) ≤ 4 * 4 * (v : ℝ) * ((3 / 2 : ℝ) * p) :=
    mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left exp_one_le_four (by norm_num)) v.coe_nonneg)
      hm_le (Nat.cast_nonneg m) (by positivity)
  have hsq : (5 * Real.sqrt (v : ℝ) * Real.sqrt p) ^ 2 = 25 * (v : ℝ) * p := by
    rw [mul_pow, mul_pow, Real.sq_sqrt v.coe_nonneg, Real.sq_sqrt (by linarith)]; ring
  nlinarith [mul_nonneg v.coe_nonneg (by linarith : 0 ≤ p)]

private lemma aesm_finset_sup'_abs {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ι → Ω → ℝ} :
    ∀ (S : Finset ι) (hS : S.Nonempty), (∀ k ∈ S, AEStronglyMeasurable (Z k) P) →
      AEStronglyMeasurable (fun ω ↦ S.sup' hS (fun k ↦ |Z k ω|)) P := by
  classical
  intro S; induction S using Finset.induction_on with
  | empty => intro hS _; exact (Finset.not_nonempty_empty hS).elim
  | @insert a s has ih =>
    intro hS hZ; by_cases hs : s.Nonempty
    · convert (hZ a (Finset.mem_insert_self a s)).norm.sup
        (ih hs fun k hk ↦ hZ k (Finset.mem_insert_of_mem hk)) using 1
      ext ω; exact Finset.sup'_insert hs (fun k ↦ |Z k ω|)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
      convert (hZ a (Finset.mem_insert_self a ∅)).norm using 1
      ext ω; exact Finset.sup'_singleton (f := fun k ↦ |Z k ω|) (b := a)

/-- $L^p$ norm bound for the maximum of finitely many sub-Gaussian random variables (`1 ≤ p`). -/
theorem finset_sup'_hasSubgaussianMGF_eLpNorm_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {S : Finset ι} (hS : S.Nonempty)
    {Z : ι → Ω → ℝ} {v : ℝ≥0} (hZ : ∀ k ∈ S, HasSubgaussianMGF (Z k) v P)
    {p : ℝ} (hp : 1 ≤ p) :
    eLpNorm (fun ω ↦ S.sup' hS (fun k ↦ |Z k ω|)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (20 * Real.sqrt (v : ℝ) * Real.sqrt (Real.log (S.card : ℝ) + p)) := by
  let L : ℝ := Real.log (S.card : ℝ)
  have hL0 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hS.card_pos)
  let m : ℕ := Nat.ceil ((p + L) / 2)
  have hm_pos : 0 < m := Nat.ceil_pos.mpr (by linarith)
  have hm_le : (m : ℝ) ≤ (3 / 2 : ℝ) * (p + L) := by
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ (p + L) / 2)]
  let M : Ω → ℝ := fun ω ↦ S.sup' hS (fun k ↦ |Z k ω|)
  have hM_meas : AEStronglyMeasurable M P :=
    aesm_finset_sup'_abs S hS (fun k hk ↦ (hZ k hk).aestronglyMeasurable)
  have hM_point : ∀ ω, (M ω) ^ (2 * m) ≤ ∑ k ∈ S, (Z k ω) ^ (2 * m) := fun ω ↦ by
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hS (fun k ↦ |Z k ω|)
    have heq : (M ω) ^ (2 * m) = (Z k ω) ^ (2 * m) := by
      dsimp [M]; rw [hkeq, pow_mul, sq_abs, ← pow_mul]
    rw [heq]
    exact Finset.single_le_sum (f := fun j ↦ (Z j ω) ^ (2 * m))
      (fun j _ ↦ by rw [pow_mul]; positivity) hk
  have h_each := fun k hk ↦ hasSubgaussianMGF_even_moment_le (hZ k hk) hm_pos
  have hint_sum : Integrable (fun ω ↦ ∑ k ∈ S, (Z k ω) ^ (2 * m)) P :=
    integrable_finsetSum S fun k hk ↦ (h_each k hk).1
  have hint_M : Integrable (fun ω ↦ (M ω) ^ (2 * m)) P := by
    refine Integrable.mono' hint_sum (by simpa [pow_mul] using
      (hM_meas.aemeasurable.pow_const (2 * m)).aestronglyMeasurable) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by rw [pow_mul]; positivity)]; exact hM_point ω
  have hcard_le : (S.card : ℝ) ≤ (Real.exp 2) ^ m := by
    calc (S.card : ℝ) = Real.exp L := (Real.exp_log (by exact_mod_cast hS.card_pos)).symm
      _ ≤ Real.exp (2 * m : ℝ) := Real.exp_le_exp.mpr (by linarith [Nat.le_ceil ((p + L) / 2)])
      _ = (Real.exp 2) ^ m := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hM_int : ∫ ω, (M ω) ^ (2 * m) ∂P ≤
      (Real.exp 2 * (4 * Real.exp 1 * (v : ℝ) * (m : ℝ))) ^ m := by
    calc ∫ ω, (M ω) ^ (2 * m) ∂P
        ≤ ∑ k ∈ S, ∫ ω, (Z k ω) ^ (2 * m) ∂P := (integral_mono hint_M hint_sum hM_point).trans_eq
          (integral_finsetSum S fun k hk ↦ (h_each k hk).1)
      _ ≤ (S.card : ℝ) * (4 * Real.exp 1 * (v : ℝ) * (m : ℝ)) ^ m := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun k hk ↦ (h_each k hk).2
      _ ≤ (Real.exp 2) ^ m * (4 * Real.exp 1 * (v : ℝ) * (m : ℝ)) ^ m :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = _ := (mul_pow _ _ _).symm
  refine (eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal
    (by linarith [Nat.le_ceil ((p + L) / 2)] : p ≤ (2 * m : ℝ)))).trans
    ((eLpNorm_fin_even_pow_le hm_pos hM_meas hint_M (by positivity) hM_int).trans
      (ENNReal.ofReal_le_ofReal (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)))
  have hexp2 : Real.exp 2 ≤ 16 := by
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [exp_one_le_four, Real.exp_pos (1 : ℝ)]
  have h1 : Real.exp 2 * (4 * Real.exp 1 * (v : ℝ) * (m : ℝ)) ≤
      16 * (4 * 4 * (v : ℝ) * ((3 / 2 : ℝ) * (p + L))) :=
    mul_le_mul hexp2 (mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left exp_one_le_four (by norm_num)) v.coe_nonneg)
      hm_le (Nat.cast_nonneg m) (by positivity)) (by positivity) (by norm_num)
  have hsq : (20 * Real.sqrt (v : ℝ) * Real.sqrt (L + p)) ^ 2 = 400 * (v : ℝ) * (L + p) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt v.coe_nonneg, Real.sq_sqrt (by linarith)]; ring
  nlinarith [mul_nonneg v.coe_nonneg (by linarith : 0 ≤ L + p)]

/-! ### 2. Local Polynomial Projection Sub-Gaussianity and Cardinality -/

/-- Expansion of `localPolyProj r I y j` as an inner-product linear combination of `y`. -/
theorem localPolyProj_eq_sum {n : ℕ} (r : ℕ) (I : Finset (Fin n))
    (y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    localPolyProj r I y j =
      ∑ t : Fin n,
        ((polyOnInterval n r I).starProjection (EuclideanSpace.single j (1 : ℝ))) t * y t := by
  rw [localPolyProj_def, show ((polyOnInterval n r I).starProjection y) j =
      inner ℝ (EuclideanSpace.single j (1 : ℝ)) ((polyOnInterval n r I).starProjection y) by
    rw [EuclideanSpace.inner_single_left]; simp, inner_starProjection_eq, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_; simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Sum of squared weights of `localPolyProj r I (·) j` is at most `C_r / |I|`. -/
theorem sum_sq_starProjection_polyOnInterval_single_le (r : ℕ) :
    ∃ C > 0, ∀ {n : ℕ} {I : Finset (Fin n)}, I ∈ discreteIntervals n →
      ∀ {j : Fin n}, j ∈ I →
        ∑ t : Fin n,
          (((polyOnInterval n r I).starProjection (EuclideanSpace.single j (1 : ℝ))) t) ^ 2 ≤
            C / (I.card : ℝ) := by
  obtain ⟨C, hCpos, hC⟩ := localPolyProj_single_diag_le r
  refine ⟨C, hCpos, fun {n} {I} hI {j} hj ↦ ?_⟩
  rw [← EuclideanSpace.real_norm_sq_eq, norm_sq_starProjection_polyOnInterval_single]
  exact hC hI hj

/-- For independent `Subgaussian(σ)` noise, `√|I| * (P^{(|I|,r)} ε_I)_j` is sub-Gaussian with
variance proxy `C_r * σ^2` independent of `n`, `I`, and `j`. -/
theorem hasSubgaussianMGF_localPolyProj_mul_sqrt (r : ℕ) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {n : ℕ} {I : Finset (Fin n)}, I ∈ discreteIntervals n →
      ∀ {j : Fin n}, j ∈ I → ∀ {σ : ℝ}, 0 ≤ σ →
        ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
          iIndepFun eps P →
          (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
          HasSubgaussianMGF
            (fun ω ↦ Real.sqrt (I.card : ℝ) *
              localPolyProj r I (WithLp.toLp 2 (fun t ↦ eps t ω)) j)
            (C * NNReal.mk (σ ^ 2) (sq_nonneg σ)) P := by
  obtain ⟨C, hCpos, hC⟩ := sum_sq_starProjection_polyOnInterval_single_le r
  refine ⟨NNReal.mk C hCpos.le, hCpos,
    fun {n} {I} hI {j} hj {σ} _ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  let w : Fin n → ℝ := fun t ↦
    ((polyOnInterval n r I).starProjection (EuclideanSpace.single j (1 : ℝ))) t
  have hmul := ((hasSubgaussianMGF_linearComb hindep hsub w).congr (ae_of_all P fun ω ↦
    (localPolyProj_eq_sum r I (WithLp.toLp 2 (fun t ↦ eps t ω)) j).symm)).const_mul
    (Real.sqrt (I.card : ℝ))
  refine hasSubgaussianMGF_mono hmul ?_
  have hcard_pos : (0 : ℝ) < (I.card : ℝ) :=
    Nat.cast_pos.mpr (card_pos_of_mem_discreteIntervals hI)
  have hle : (Real.sqrt (I.card : ℝ)) ^ 2 * ∑ t : Fin n, w t ^ 2 ≤ C := by
    rw [Real.sq_sqrt hcard_pos.le]
    exact (mul_le_mul_of_nonneg_left (hC hI hj) hcard_pos.le).trans_eq
      (mul_div_cancel₀ C hcard_pos.ne')
  refine NNReal.coe_le_coe.mp ?_
  change (Real.sqrt (I.card : ℝ)) ^ 2 * ((∑ t : Fin n, w t ^ 2) * σ ^ 2) ≤ C * σ ^ 2
  rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle (sq_nonneg σ)

/-- Cardinality bound `(discreteIntervals n).card ≤ n ^ 2`. -/
theorem card_discreteIntervals_le (n : ℕ) : (discreteIntervals n).card ≤ n ^ 2 := by
  rw [discreteIntervals_def]
  exact Finset.card_image_le.trans <| (Finset.card_filter_le _ _).trans <| by simp [sq]

/-- Cardinality bound `(effPairs n).card ≤ n ^ 3`. -/
theorem card_effPairs_le (n : ℕ) : (effPairs n).card ≤ n ^ 3 := by
  rw [effPairs_def]
  calc ((discreteIntervals n).biUnion fun I ↦ I.image (fun j ↦ (I, j))).card
      ≤ ∑ I ∈ discreteIntervals n, (I.image (fun j ↦ (I, j))).card := Finset.card_biUnion_le
    _ ≤ ∑ _I ∈ discreteIntervals n, n := Finset.sum_le_sum fun I _ ↦
        Finset.card_image_le.trans (by simpa using Finset.card_le_univ I)
    _ = (discreteIntervals n).card * n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n ^ 2 * n := Nat.mul_le_mul_right n (card_discreteIntervals_le n)
    _ = n ^ 3 := by ring

/-! ### 3. Lemma `lem:subgmax` and Proposition `prop:noise` -/

/-- Tail union bound of Lemma `lem:subgmax` (`mainthmproof.tex`): for `m` sub-Gaussian random
variables with variance proxy `v` and any `u > 0`,
`P(∃ k, u ≤ |X k|) ≤ 2 * m * exp(-u^2 / (2 * v))`. -/
theorem lem_subgmax_tail {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Fin m → Ω → ℝ} {v : ℝ≥0}
    (hX : ∀ k : Fin m, HasSubgaussianMGF (X k) v P) {u : ℝ} (hu : 0 < u) :
    P.real {ω | ∃ k : Fin m, u ≤ |X k ω|} ≤
      2 * (m : ℝ) * Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
  have hsub : {ω | ∃ k : Fin m, u ≤ |X k ω|} ⊆
      ⋃ k ∈ (Finset.univ : Finset (Fin m)), {ω | u ≤ |X k ω|} :=
    fun ω ⟨k, hk⟩ ↦ Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hk⟩
  calc P.real {ω | ∃ k : Fin m, u ≤ |X k ω|}
      ≤ ∑ k ∈ (Finset.univ : Finset (Fin m)), P.real {ω | u ≤ |X k ω|} :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ _k : Fin m, (2 * Real.exp (-u ^ 2 / (2 * (v : ℝ)))) :=
        Finset.sum_le_sum fun k _ ↦ hasSubgaussianMGF_abs_tail (hX k) hu.le
    _ = 2 * (m : ℝ) * Real.exp (-u ^ 2 / (2 * (v : ℝ))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- High-probability maximal inequality of Lemma `lem:subgmax`: for `0 < m` sub-Gaussian random
variables with variance proxy `v` and any `w > 0`, with probability at least `1 - exp(-w)`,
`|X k| ≤ √v * √(2 * log(2 * m) + 2 * w)` simultaneously for all `k : Fin m`. -/
theorem lem_subgmax {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} {X : Fin m → Ω → ℝ} {v : ℝ≥0}
    (hX : ∀ k : Fin m, HasSubgaussianMGF (X k) v P) (hm : 0 < m) {w : ℝ} (hw : 0 < w) :
    1 - Real.exp (-w) ≤
      P.real {ω | ∀ k : Fin m,
        |X k ω| ≤ Real.sqrt (v : ℝ) * Real.sqrt (2 * Real.log (2 * (m : ℝ)) + 2 * w)} := by
  let u : ℝ := Real.sqrt (v : ℝ) * Real.sqrt (2 * Real.log (2 * (m : ℝ)) + 2 * w)
  let E : Set Ω := {ω | ∀ k : Fin m, |X k ω| ≤ u}
  have huniv : 1 ≤ P.real E + P.real Eᶜ := by
    calc (1 : ℝ) = P.real (E ∪ Eᶜ) := by rw [Set.union_compl_self]; simp
      _ ≤ P.real E + P.real Eᶜ := measureReal_union_le E Eᶜ
  rcases eq_or_lt_of_le (NNReal.coe_nonneg v) with hv0 | hv_pos
  · obtain rfl : v = 0 := NNReal.coe_injective hv0.symm
    have hE_ae : ∀ᵐ ω ∂P, ω ∈ E := by
      filter_upwards [ae_all_iff.mpr fun k ↦
        (hX k).ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω k
      simp [u, hω k]
    have h0 : P Eᶜ = 0 := ae_iff.mp hE_ae
    have hcompl0 : P.real Eᶜ = 0 := by simp [measureReal_def, h0]
    linarith [Real.exp_pos (-w)]
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have h2m_ge : (2 : ℝ) ≤ 2 * (m : ℝ) := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have hlog_pos : 0 < Real.log (2 * (m : ℝ)) := Real.log_pos (by linarith)
    have hrad_pos : 0 < 2 * Real.log (2 * (m : ℝ)) + 2 * w := by linarith
    have hu_pos : 0 < u := mul_pos (Real.sqrt_pos.mpr hv_pos) (Real.sqrt_pos.mpr hrad_pos)
    have hsub : Eᶜ ⊆ {ω | ∃ k : Fin m, u ≤ |X k ω|} := fun ω hω ↦ by
      have hnot : ¬ ∀ k : Fin m, |X k ω| ≤ u := hω
      push Not at hnot
      exact hnot.imp fun _ hk ↦ hk.le
    have htail := lem_subgmax_tail hX hu_pos
    have harg : -u ^ 2 / (2 * (v : ℝ)) = -Real.log (2 * (m : ℝ)) + (-w) := by
      dsimp only [u]
      rw [mul_pow, Real.sq_sqrt hv_pos.le, Real.sq_sqrt hrad_pos.le]
      field_simp [hv_pos.ne']; ring
    have hexp_eq : 2 * (m : ℝ) * Real.exp (-u ^ 2 / (2 * (v : ℝ))) = Real.exp (-w) := by
      rw [harg, Real.exp_add, Real.exp_neg, Real.exp_log (by linarith : 0 < 2 * (m : ℝ))]
      field_simp [hm_pos.ne']
    have hcompl_le : P.real Eᶜ ≤ Real.exp (-w) :=
      ((measureReal_mono hsub (measure_ne_top P _)).trans htail).trans_eq hexp_eq
    linarith

/-- Proposition `prop:noise` (full MTF): for any `r : ℕ` and `c > 0`, there exists `C_r > 0`
such that for all `1 ≤ n`, `σ ≥ 0`, and independent `Subgaussian(σ)` noise, the effective noise
satisfies `effNoise r eps ≤ C_r * σ * √(log n)` with probability at least `1 - n^(-c)`. -/
theorem prop_noise (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | effNoise r (WithLp.toLp 2 (fun t ↦ eps t ω)) ≤
            C_r * σ * Real.sqrt (Real.log (n : ℝ))} := by
  obtain ⟨C₀, hC₀pos, hproj⟩ := hasSubgaussianMGF_localPolyProj_mul_sqrt r
  have hC₀_real : 0 < (C₀ : ℝ) := hC₀pos
  let C_r : ℝ := Real.sqrt (2 * (C₀ : ℝ) * (4 + c))
  refine ⟨C_r, Real.sqrt_pos.mpr (by positivity),
    fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  by_cases hn1 : n = 1
  · subst hn1
    simp only [Nat.cast_one, Real.one_rpow, sub_self]
    exact measureReal_nonneg
  · have hn2 : 2 ≤ n := by omega
    have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
    have hn_pos : 0 < n := by omega
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    let e : Fin (effPairs n).card ≃ effPairs n := (Finset.equivFin (effPairs n)).symm
    let X : Fin (effPairs n).card → Ω → ℝ := fun k ω ↦
      Real.sqrt ((e k).1.1.card : ℝ) *
        localPolyProj r (e k).1.1 (WithLp.toLp 2 (fun t ↦ eps t ω)) (e k).1.2
    have hX : ∀ k, HasSubgaussianMGF (X k) (C₀ * NNReal.mk (σ ^ 2) (sq_nonneg σ)) P := fun k ↦
      hproj (mem_effPairs.mp (e k).2).1 (mem_effPairs.mp (e k).2).2 hσ hindep hsub
    have hm_pos : 0 < (effPairs n).card := (effPairs_nonempty hn_pos).card_pos
    have hw_pos : 0 < c * Real.log (n : ℝ) := mul_pos hc hlog_pos
    have hmax := lem_subgmax hX hm_pos hw_pos
    have hexp_eq : Real.exp (-(c * Real.log (n : ℝ))) = (n : ℝ) ^ (-c) := by
      rw [show -(c * Real.log (n : ℝ)) = Real.log (n : ℝ) * (-c) by ring,
        ← Real.rpow_def_of_pos (by linarith)]
    have hc3 : ((effPairs n).card : ℝ) ≤ (n : ℝ) ^ 3 := by exact_mod_cast card_effPairs_le n
    have hcard_le : 2 * ((effPairs n).card : ℝ) ≤ (n : ℝ) ^ 4 := by
      nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 3 by positivity]
    have hlog_card : Real.log (2 * ((effPairs n).card : ℝ)) ≤ 4 * Real.log (n : ℝ) := by
      calc Real.log (2 * ((effPairs n).card : ℝ))
          ≤ Real.log ((n : ℝ) ^ 4) := Real.log_le_log (by positivity) hcard_le
        _ = 4 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
    have hbound_le :
        Real.sqrt ((C₀ * NNReal.mk (σ ^ 2) (sq_nonneg σ) : ℝ≥0) : ℝ) *
          Real.sqrt (2 * Real.log (2 * ((effPairs n).card : ℝ)) + 2 * (c * Real.log (n : ℝ))) ≤
          C_r * σ * Real.sqrt (Real.log (n : ℝ)) := by
      rw [NNReal.coe_mul, NNReal.coe_mk, Real.sqrt_mul C₀.coe_nonneg, Real.sqrt_sq hσ]
      have hinner :
          2 * Real.log (2 * ((effPairs n).card : ℝ)) + 2 * (c * Real.log (n : ℝ)) ≤
            2 * (4 + c) * Real.log (n : ℝ) := by linarith
      calc Real.sqrt (C₀ : ℝ) * σ *
            Real.sqrt (2 * Real.log (2 * ((effPairs n).card : ℝ)) +
              2 * (c * Real.log (n : ℝ)))
          ≤ Real.sqrt (C₀ : ℝ) * σ * Real.sqrt (2 * (4 + c) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by positivity)
        _ = C_r * σ * Real.sqrt (Real.log (n : ℝ)) := by
            dsimp only [C_r]
            rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (4 + c)),
              Real.sqrt_mul (by positivity : 0 ≤ 2 * (C₀ : ℝ)),
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
              Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            ring
    rw [hexp_eq] at hmax
    refine hmax.trans (measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _))
    change effNoise r (WithLp.toLp 2 (fun t ↦ eps t ω)) ≤
      C_r * σ * Real.sqrt (Real.log (n : ℝ))
    rw [effNoise_def]; split_ifs
    refine Finset.sup'_le _ _ fun p hp ↦ ?_
    have hk := hω (e.symm ⟨p, hp⟩)
    have hek : e (e.symm ⟨p, hp⟩) = ⟨p, hp⟩ := e.apply_symm_apply ⟨p, hp⟩
    dsimp only [X] at hk; rw [hek] at hk
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm] at hk
    exact hk.trans hbound_le

/-- Coordinate evaluation under `stdGaussian` has law `gaussianReal 0 1`. -/
theorem stdGaussian_coord_hasLaw {n : ℕ} (t : Fin n) :
    HasLaw (fun x : EuclideanSpace ℝ (Fin n) ↦ x t) (gaussianReal 0 1)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) where
  aemeasurable := (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) t).measurable.aemeasurable
  map_eq := by
    have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin n)))
      (S := (1 : Matrix (Fin n) (Fin n) ℝ)) Matrix.PosSemidef.one (i := t)
    rw [multivariateGaussian_zero_one] at hmp; simpa using hmp.map_eq

/-- Each coordinate under `stdGaussian` has sub-Gaussian MGF with parameter `1`. -/
theorem stdGaussian_coord_hasSubgaussianMGF {n : ℕ} (t : Fin n) :
    HasSubgaussianMGF (fun x : EuclideanSpace ℝ (Fin n) ↦ x t)
      (NNReal.mk (1 ^ 2) (sq_nonneg 1)) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have hl := stdGaussian_coord_hasLaw t
  have hid : HasSubgaussianMGF (id : ℝ → ℝ) (NNReal.mk (1 ^ 2) (sq_nonneg 1))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ x t)) := by
    rw [hl.map_eq]
    exact ⟨fun s ↦ integrable_exp_mul_gaussianReal s, fun s ↦ by rw [mgf_id_gaussianReal]; simp⟩
  exact hid.of_map hl.aemeasurable

/-- Coordinate projections under `stdGaussian` are mutually independent. -/
theorem stdGaussian_coord_iIndepFun (n : ℕ) :
    iIndepFun (fun t (x : EuclideanSpace ℝ (Fin n)) ↦ x t)
      (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  refine (iIndepFun_iff_map_fun_eq_pi_map fun t ↦
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) t).measurable.aemeasurable).mpr ?_
  rw [show Measure.pi (fun t : Fin n ↦
        (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun x ↦ x t)) =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) from by
    congr 1; ext1 t; exact (stdGaussian_coord_hasLaw t).map_eq]
  rw [← map_pi_eq_stdGaussian, Measure.map_map
    (PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable
    (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).measurable]
  exact Measure.map_id

/-- Singleton lower bound on `minmaxLower`: `x i - 2 * lam ≤ minmaxLower r lam x i` for
`0 ≤ lam`. -/
theorem minmaxLower_singleton_ge {n : ℕ} (r : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    x i - 2 * lam ≤ minmaxLower r lam x i := by
  refine le_trans ?_ (minmaxInnerMin_le_minmaxLower r lam x
    (mem_intervalsContaining.mpr
      ⟨singleton_mem_discreteIntervals i, Finset.mem_singleton_self i⟩))
  rw [minmaxInnerMin_def]; split_ifs with h
  · refine Finset.le_inf' _ _ fun I hI ↦ ?_
    obtain ⟨_, hiI, hsub⟩ := mem_subintervalsContaining.mp hI
    obtain rfl : I = {i} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hiI)
    rw [minmaxIntervalTerm_def, localPolyProj_singleton, Finset.card_singleton]
    have hcoeff : -1 ≤ intervalCoeff ({i} : Finset (Fin n)) {i} :=
      neg_one_le_intervalCoeff {i} {i}
    simp only [Nat.cast_one, div_one, one_mul]
    nlinarith
  · exact absurd (Finset.mem_singleton_self i) h

/-! ### 4. Standard-Error Bridges and Simultaneous Theorem `thm:maingeneral` -/

/-- Monotonicity bridge from `localSEOfNoise` to `localSD` when `0 ≤ M ≤ C₀ * σ * √(log n)`,
`C₀ ≤ C_r`, and `C₀ ^ 2 / 4 ≤ C_r`. -/
theorem localSEOfNoise_le_localSD_of_le {n : ℕ} (hn : 1 ≤ n)
    (i : Fin n) (J : Finset (Fin n)) {M lam σ C₀ C_r : ℝ}
    (hM : 0 ≤ M) (hlam : 0 < lam) (hσ : 0 ≤ σ)
    (hC1 : C₀ ≤ C_r) (hC2 : C₀ ^ 2 / 4 ≤ C_r)
    (hM_le : M ≤ C₀ * σ * Real.sqrt (Real.log (n : ℝ))) :
    localSEOfNoise M i J lam ≤ localSD C_r σ i J lam := by
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hM_Cr : M ≤ C_r * σ * Real.sqrt (Real.log (n : ℝ)) :=
    hM_le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC1 hσ) (Real.sqrt_nonneg _))
  have hterm_dist : interiorIndicator i * (M / Real.sqrt (distBoundary i J : ℝ)) ≤
      C_r * σ * Real.sqrt (Real.log (n : ℝ)) *
        (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hM_Cr (Real.sqrt_nonneg (distBoundary i J : ℝ)))
      (interiorIndicator_nonneg i)
    linarith [show interiorIndicator i *
        (C_r * σ * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (distBoundary i J : ℝ)) =
        C_r * σ * Real.sqrt (Real.log (n : ℝ)) *
          (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ)) by ring]
  have hterm_card : M / Real.sqrt (J.card : ℝ) ≤
      C_r * σ * Real.sqrt (Real.log (n : ℝ)) * (1 / Real.sqrt (J.card : ℝ)) := by
    have h2 := div_le_div_of_nonneg_right hM_Cr (Real.sqrt_nonneg (J.card : ℝ))
    linarith [show C_r * σ * Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (J.card : ℝ) =
        C_r * σ * Real.sqrt (Real.log (n : ℝ)) * (1 / Real.sqrt (J.card : ℝ)) by ring]
  have hsq : M ^ 2 ≤ C₀ ^ 2 * σ ^ 2 * Real.log (n : ℝ) :=
    (sq_le_sq' (by linarith) hM_le).trans_eq
      (by rw [mul_pow, mul_pow, Real.sq_sqrt hlog_nn])
  have hdiv : M ^ 2 / 4 ≤ C_r * σ ^ 2 * Real.log (n : ℝ) :=
    (by linarith : M ^ 2 / 4 ≤ (C₀ ^ 2 / 4) * σ ^ 2 * Real.log (n : ℝ)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC2 (sq_nonneg σ)) hlog_nn)
  have hterm_sq : M ^ 2 / (4 * lam) ≤ C_r * σ ^ 2 * Real.log (n : ℝ) / lam := by
    rw [show M ^ 2 / (4 * lam) = (M ^ 2 / 4) / lam by ring]
    exact div_le_div_of_nonneg_right hdiv hlam.le
  rw [localSEOfNoise_def, localSD_def]
  linarith [show C_r * σ * Real.sqrt (Real.log (n : ℝ)) *
      (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ) + 1 / Real.sqrt (J.card : ℝ)) =
      C_r * σ * Real.sqrt (Real.log (n : ℝ)) *
          (interiorIndicator i / Real.sqrt (distBoundary i J : ℝ)) +
        C_r * σ * Real.sqrt (Real.log (n : ℝ)) * (1 / Real.sqrt (J.card : ℝ)) by ring]

/-- Monotonicity bridge from `localSE` to `localSD` when `effNoise ≤ C₀ * σ * √(log n)`,
`C₀ ≤ C_r`, and `C₀ ^ 2 / 4 ≤ C_r`. -/
theorem localSE_le_localSD_of_effNoise_le {n r : ℕ} (hn : 1 ≤ n)
    (i : Fin n) (J : Finset (Fin n)) {lam σ C₀ C_r : ℝ}
    (hlam : 0 < lam) (hσ : 0 ≤ σ) (hC1 : C₀ ≤ C_r) (hC2 : C₀ ^ 2 / 4 ≤ C_r)
    {eps : EuclideanSpace ℝ (Fin n)}
    (heff : effNoise r eps ≤ C₀ * σ * Real.sqrt (Real.log (n : ℝ))) :
    localSE r i J lam eps ≤ localSD C_r σ i J lam := by
  rw [localSE_def, ← localSEOfNoise_def]
  exact localSEOfNoise_le_localSD_of_le hn i J (effNoise_nonneg r eps) hlam hσ hC1 hC2 heff

/-- Deterministic symmetric-interval error bound for any closed interval family whenever
`effNoise r eps ≤ M`, avoiding any `1 / √distBoundary` boundary penalty via
`familyTildeSE_symmInterval_le`. -/
theorem forall_symmInterval_bound_of_effNoise_le {n r : ℕ} {eps : EuclideanSpace ℝ (Fin n)}
    {M : ℝ} (heff : effNoise r eps ≤ M)
    {S : Fin n → Finset (Finset (Fin n))} (hS : IsClosedIntervalFamily S)
    {θstar θhat : EuclideanSpace ℝ (Fin n)} {lam : ℝ} (hlam : 0 < lam)
    (hhat : IsFamilyMinmaxTrendFilter S r lam (θstar + eps) θhat)
    {i : Fin n} {h : ℕ} (hJ : symmInterval i h ∈ S i) :
    familyBiasNeg (S i) r i (symmInterval i h) θstar -
        (2 * M / Real.sqrt ((symmInterval i h).card : ℝ) +
          M ^ 2 / (4 * lam) + 2 * lam / ((symmInterval i h).card : ℝ)) ≤ θhat i - θstar i ∧
      θhat i - θstar i ≤
        familyBiasPos (S i) r i (symmInterval i h) θstar +
          (2 * M / Real.sqrt ((symmInterval i h).card : ℝ) +
            M ^ 2 / (4 * lam) + 2 * lam / ((symmInterval i h).card : ℝ)) := by
  have hS_mem : ∀ I ∈ S i, I ∈ discreteIntervals n ∧ i ∈ I :=
    (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)).2.1
  have hM_nonneg : 0 ≤ M := (effNoise_nonneg r eps).trans heff
  have hloc_le : localEffNoise (S i) r i eps ≤ M :=
    (localEffNoise_le_effNoise r i hS_mem eps).trans heff
  obtain ⟨hlo, hhi⟩ := isFamilyMinmaxTrendFilter_sub_le_bias_add_tildeSE hS hhat hJ
  have hmono := familyTildeSE_mono_M (S i) i (symmInterval i h) lam hloc_le
  have hsymm := familyTildeSE_symmInterval_le hS_mem hJ hM_nonneg hlam
  exact ⟨by linarith, by linarith⟩

/-- Simultaneous general-family Theorem `thm:maingeneral`: for any `r : ℕ` and `c > 0`, there
exists `C_r > 0` such that for all `1 ≤ n`, `σ ≥ 0`, and independent `Subgaussian(σ)` noise,
with probability at least `1 - n^(-c)` the local bias-plus-SD bound holds simultaneously over
all closed interval families `S`, signals `θstar`, tuning parameters `lam > 0`, valid estimators
`θhat`, locations `i : Fin n`, and intervals `J ∈ S i`. -/
theorem thm_maingeneral_family (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (S : Fin n → Finset (Finset (Fin n))), IsClosedIntervalFamily S →
            ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ}, 0 < lam →
              ∀ θhat : EuclideanSpace ℝ (Fin n),
                IsFamilyMinmaxTrendFilter S r lam
                  (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
                ∀ (i : Fin n), ∀ J ∈ S i,
                  familyBiasNeg (S i) r i J θstar - localSD C_r σ i J lam ≤ θhat i - θstar i ∧
                    θhat i - θstar i ≤
                      familyBiasPos (S i) r i J θstar + localSD C_r σ i J lam} := by
  obtain ⟨C₀, hC₀, hnoise⟩ := prop_noise r hc
  let C_r : ℝ := max C₀ (C₀ ^ 2 / 4)
  refine ⟨C_r, lt_of_lt_of_le hC₀ (le_max_left _ _),
    fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine (hnoise hn hσ hindep hsub).trans
    (measureReal_mono (fun ω heff S hS θstar {lam} hlam θhat hhat i J hJ ↦ ?_)
      (measure_ne_top P _))
  have hS_mem : ∀ I ∈ S i, I ∈ discreteIntervals n ∧ i ∈ I :=
    (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)).2.1
  have hloc_le : localEffNoise (S i) r i (WithLp.toLp 2 (fun t ↦ eps t ω)) ≤
      C₀ * σ * Real.sqrt (Real.log (n : ℝ)) :=
    (localEffNoise_le_effNoise r i hS_mem _).trans heff
  obtain ⟨hlo, hhi⟩ := isFamilyMinmaxTrendFilter_sub_le_bias_add_localSE hS hlam hhat hJ
  have hsd := localSEOfNoise_le_localSD_of_le hn i J
    (localEffNoise_nonneg (S i) r i _) hlam hσ (le_max_left _ _) (le_max_right _ _) hloc_le
  exact ⟨by linarith, by linarith⟩

/-- Extremal `max`/`min` form of `thm_maingeneral_family` matching display `(eq:thmbound)`. -/
theorem thm_maingeneral_family_minmax (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (S : Fin n → Finset (Finset (Fin n))) (hS : IsClosedIntervalFamily S),
            ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ}, 0 < lam →
              ∀ θhat : EuclideanSpace ℝ (Fin n),
                IsFamilyMinmaxTrendFilter S r lam
                  (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
                ∀ i : Fin n,
                  ((S i).sup' (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)).1
                      fun J ↦ familyBiasNeg (S i) r i J θstar - localSD C_r σ i J lam) ≤
                    θhat i - θstar i ∧
                  θhat i - θstar i ≤
                    (S i).inf' (isClosedIntervalAt_iff.mp (isClosedIntervalFamily_iff.mp hS i)).1
                      fun J ↦ familyBiasPos (S i) r i J θstar + localSD C_r σ i J lam} := by
  obtain ⟨C_r, hC, hmain⟩ := thm_maingeneral_family r hc
  refine ⟨C_r, hC, fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (hmain hn hσ hindep hsub).trans (measureReal_mono
    (fun ω hω S hS θstar {lam} hlam θhat hhat i ↦
      ⟨Finset.sup'_le _ _ fun J hJ ↦ (hω S hS θstar hlam θhat hhat i J hJ).1,
        Finset.le_inf' _ _ fun J hJ ↦ (hω S hS θstar hlam θhat hhat i J hJ).2⟩)
    (measure_ne_top P _))

/-- Simultaneous Theorem `thm:maingeneral` (full MTF): for any `r : ℕ` and `c > 0`, there exists
`C_r > 0` such that for all `1 ≤ n`, `σ ≥ 0`, and independent `Subgaussian(σ)` noise, with
probability at least `1 - n^(-c)` every Minmax Trend Filter estimator satisfies the local
bias-plus-SD sandwich simultaneously over all signals `θstar`, tuning parameters `lam > 0`,
locations `i : Fin n`, and intervals `J ∈ intervalsContaining i`. -/
theorem thm_maingeneral (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ}, 0 < lam →
            ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsMinmaxTrendFilter r lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              ∀ (i : Fin n), ∀ J ∈ intervalsContaining i,
                biasNeg r i J θstar - localSD C_r σ i J lam ≤ θhat i - θstar i ∧
                  θhat i - θstar i ≤ biasPos r i J θstar + localSD C_r σ i J lam} := by
  obtain ⟨C_r, hC, hfam⟩ := thm_maingeneral_family r hc
  refine ⟨C_r, hC, fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  refine (hfam hn hσ hindep hsub).trans
    (measureReal_mono (fun ω hω θstar {lam} hlam θhat hhat i J hJ ↦ ?_) (measure_ne_top P _))
  have hhatF := (isFamilyMinmaxTrendFilter_intervalsContaining_iff r lam _ θhat).mpr hhat
  have hres := hω intervalsContaining (isClosedIntervalFamily_intervalsContaining n)
    θstar hlam θhat hhatF i J hJ
  have hJ_int := (mem_intervalsContaining.mp hJ).1
  rwa [familyBiasNeg_intervalsContaining r i hJ_int θstar,
    familyBiasPos_intervalsContaining r i hJ_int θstar] at hres

/-- Extremal `max`/`min` form of simultaneous Theorem `thm:maingeneral` matching display
`(eq:thmbound)`. -/
theorem thm_maingeneral_minmax (r : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C_r > 0, ∀ {n : ℕ}, 1 ≤ n → ∀ {σ : ℝ}, 0 ≤ σ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {eps : Fin n → Ω → ℝ},
        iIndepFun eps P →
        (∀ t : Fin n, HasSubgaussianMGF (eps t) (NNReal.mk (σ ^ 2) (sq_nonneg σ)) P) →
        1 - (n : ℝ) ^ (-c) ≤
          P.real {ω | ∀ (θstar : EuclideanSpace ℝ (Fin n)) {lam : ℝ}, 0 < lam →
            ∀ θhat : EuclideanSpace ℝ (Fin n),
              IsMinmaxTrendFilter r lam (θstar + WithLp.toLp 2 (fun t ↦ eps t ω)) θhat →
              ∀ i : Fin n,
                ((intervalsContaining i).sup' (intervalsContaining_nonempty i) fun J ↦
                    biasNeg r i J θstar - localSD C_r σ i J lam) ≤ θhat i - θstar i ∧
                  θhat i - θstar i ≤
                    (intervalsContaining i).inf' (intervalsContaining_nonempty i) fun J ↦
                      biasPos r i J θstar + localSD C_r σ i J lam} := by
  obtain ⟨C_r, hC, hmain⟩ := thm_maingeneral r hc
  refine ⟨C_r, hC, fun {n} hn {σ} hσ {Ω} _ {P} {eps} hindep hsub ↦ ?_⟩
  have hprob : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact (hmain hn hσ hindep hsub).trans (measureReal_mono
    (fun ω hω θstar {lam} hlam θhat hhat i ↦
      ⟨Finset.sup'_le _ _ fun J hJ ↦ (hω θstar hlam θhat hhat i J hJ).1,
        Finset.le_inf' _ _ fun J hJ ↦ (hω θstar hlam θhat hhat i J hJ).2⟩)
    (measure_ne_top P _))

end Papers.arxiv_2410_03041

end
