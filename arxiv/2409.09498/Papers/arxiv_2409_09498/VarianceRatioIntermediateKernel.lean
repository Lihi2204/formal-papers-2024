module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09498.LinearProcessCLT
public import Papers.arxiv_2409_09498.RandomVarianceMoments
public import Papers.arxiv_2409_09498.SampledCovariance

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Intermediate Regime Unit-Square Representation and Kernel Asymptotics

Formalizes `scaledRenewalDoubleSum`, its unit-square Riemann-sum integral identity, the pure
renewal kernel, diagonal-strip bounds, and pointwise kernel expectation convergence for
$1 - 2d < \alpha < 1$ (`arXiv:2409.09498`).

* `scaledRenewalDoubleSum`, `measurable_renewalSigma_scaledRenewalDoubleSum`
* `scaledRenewalDoubleSum_eq_unitSquare_integral`
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2409_09498

/-! ### 1. Scaled Renewal Double Sum and Unit-Square Integral Representation -/

section UnitSquareRepresentation

/-- Normalized renewal autocovariance double sum
$(n^2 b_n^{2d - 1})^{-1} \sum_{k = 0}^{n - 1} \sum_{k' = 0}^{n - 1}
\sigma_X(T_{k + 1} - T_{k' + 1})$. -/
@[expose] def scaledRenewalDoubleSum {Ω : Type*} (σ_X : ℤ → ℝ) (τ : ℕ → Ω → ℕ)
    (b : ℕ → ℝ) (d : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ((n : ℝ) ^ 2 * (b n) ^ (2 * d - 1))⁻¹ *
    ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
      σ_X ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ))

/-- Unapplied definitional equality for `scaledRenewalDoubleSum`. -/
theorem scaledRenewalDoubleSum_def {Ω : Type*} (σ_X : ℤ → ℝ) (τ : ℕ → Ω → ℕ) (b : ℕ → ℝ)
    (d : ℝ) (n : ℕ) :
    scaledRenewalDoubleSum σ_X τ b d n = fun ω ↦
      ((n : ℝ) ^ 2 * (b n) ^ (2 * d - 1))⁻¹ *
        ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
          σ_X ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ)) :=
  rfl

/-- Pointwise evaluation of `scaledRenewalDoubleSum`. -/
@[simp, grind =]
theorem scaledRenewalDoubleSum_apply {Ω : Type*} (σ_X : ℤ → ℝ) (τ : ℕ → Ω → ℕ) (b : ℕ → ℝ)
    (d : ℝ) (n : ℕ) (ω : Ω) :
    scaledRenewalDoubleSum σ_X τ b d n ω =
      ((n : ℝ) ^ 2 * (b n) ^ (2 * d - 1))⁻¹ *
        ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
          σ_X ((linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ)) :=
  rfl

/-- `scaledRenewalDoubleSum` is measurable with respect to `renewalSigma τ`. -/
theorem measurable_renewalSigma_scaledRenewalDoubleSum {Ω : Type*} (σ_X : ℤ → ℝ)
    (τ : ℕ → Ω → ℕ) (b : ℕ → ℝ) (d : ℝ) (n : ℕ) :
    Measurable[renewalSigma τ] (scaledRenewalDoubleSum σ_X τ b d n) := by
  have hm : ∀ i, Measurable[renewalSigma τ] (fun ω ↦ τ i ω) := fun i ↦
    (measurable_pi_apply i).comp (Measurable.of_comap_le (f := fun ω j ↦ τ j ω) le_rfl)
  have hS : ∀ m, Measurable[renewalSigma τ] (linearRenewalTime τ m) := fun m ↦
    Finset.measurable_sum (Finset.range m) fun r _ ↦ hm r
  have hφ : Measurable (fun p : ℕ × ℕ ↦ σ_X ((p.1 : ℤ) - (p.2 : ℤ))) := Measurable.of_discrete
  rw [scaledRenewalDoubleSum_def]
  exact measurable_const.mul (Finset.measurable_sum (M := ℝ) (Finset.range n) fun k _ ↦
    Finset.measurable_sum (M := ℝ) (Finset.range n) fun k' _ ↦
      hφ.comp ((hS (k + 1)).prodMk (hS (k' + 1))))

lemma measurable_scaledRenewalDoubleSum {Ω : Type*} [MeasurableSpace Ω] (σ_X : ℤ → ℝ)
    {τ : ℕ → Ω → ℕ} (hτ_meas : ∀ i, Measurable (τ i)) (b : ℕ → ℝ) (d : ℝ) (n : ℕ) :
    Measurable (scaledRenewalDoubleSum σ_X τ b d n) :=
  (measurable_renewalSigma_scaledRenewalDoubleSum σ_X τ b d n).mono (renewalSigma_le hτ_meas) le_rfl

lemma natAbs_shiftedRenewalTime_sub_eq {Ω : Type*} (τ : ℕ → Ω → ℕ) (k k' : ℕ) (ω : Ω) :
    ((Int.natAbs ((linearRenewalTime τ (k + 1) ω : ℤ) -
        (linearRenewalTime τ (k' + 1) ω : ℤ)) : ℕ) : ℝ) =
      |renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) k ω -
        renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) k' ω| := by
  have h1 (m : ℕ) : (linearRenewalTime τ (m + 1) ω : ℝ) =
      (τ 0 ω : ℝ) + renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) m ω := by
    rw [linearRenewalTime_apply, Finset.sum_range_succ', renewalWalk_apply, Nat.cast_add,
      Nat.cast_sum, add_comm]
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rw [h1 k, h1 k']; ring_nf

private lemma integrableOn_Icc_floor_mul (n : ℕ) (g : ℕ → ℝ) :
    IntegrableOn (fun x : ℝ ↦ g ⌊(n : ℝ) * x⌋₊) (Icc (0 : ℝ) 1) volume := by
  have hm : Measurable (fun x : ℝ ↦ g ⌊(n : ℝ) * x⌋₊) :=
    (measurable_of_countable g).comp
      (Nat.measurable_floor.comp (measurable_const.mul measurable_id))
  refine (integrableOn_const (C := (Finset.range (n + 1)).sup'
      ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩ (fun k ↦ |g k|))
      (hs := measure_Icc_lt_top.ne)).mono'
    hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ ?_)
  have hle : ⌊(n : ℝ) * x⌋₊ < n + 1 :=
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) hx.1)).mpr (by push_cast; nlinarith [hx.2])
  rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun k ↦ |g k|) (Finset.mem_range.mpr hle)

private lemma integral_Icc_floor_mul {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℝ) :
    ∫ x in Icc (0 : ℝ) 1, g ⌊(n : ℝ) * x⌋₊ = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g k := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let cell (k : ℕ) : Set ℝ := Ico ((k : ℝ) / n) (((k + 1 : ℕ) : ℝ) / n)
  have hpart : (⋃ k ∈ Finset.range n, cell k) = Ico (0 : ℝ) 1 := by
    ext x; simp only [mem_iUnion, Finset.mem_range, cell, mem_Ico]
    refine ⟨fun ⟨k, hk, hx1, hx2⟩ ↦ ⟨(div_nonneg (Nat.cast_nonneg k) hn_pos.le).trans hx1,
        hx2.trans_le ((div_le_one hn_pos).mpr (by exact_mod_cast hk))⟩,
      fun ⟨hx0, hx1⟩ ↦ ⟨⌊(n : ℝ) * x⌋₊,
        (Nat.floor_lt (mul_nonneg hn_pos.le hx0)).mpr (by nlinarith),
        (div_le_iff₀ hn_pos).mpr
          ((Nat.floor_le (mul_nonneg hn_pos.le hx0)).trans_eq (mul_comm _ _)),
        (lt_div_iff₀ hn_pos).mpr (by
          rw [mul_comm x (n : ℝ)]; push_cast; exact Nat.lt_floor_add_one _)⟩⟩
  have hdisj : ((Finset.range n : Set ℕ)).PairwiseDisjoint cell := fun i _ j _ hij ↦
    Set.disjoint_left.mpr fun x hxi hxj ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have hle : ((i + 1 : ℕ) : ℝ) / n ≤ (j : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hlt) hn_pos.le
        linarith [hxi.2, hxj.1]
      · have hle : ((j + 1 : ℕ) : ℝ) / n ≤ (i : ℝ) / n :=
          div_le_div_of_nonneg_right (by exact_mod_cast hgt) hn_pos.le
        linarith [hxj.2, hxi.1]
  have hint_Ico := (integrableOn_Icc_floor_mul n g).mono_set Ico_subset_Icc_self
  rw [← Measure.restrict_congr_set Ico_ae_eq_Icc, ← hpart,
    integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ico) hdisj
      fun k hk ↦ hint_Ico.mono_set (by
        rw [← hpart]; exact Set.subset_biUnion_of_mem (u := cell) hk), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcell_eq : EqOn (fun x : ℝ ↦ g ⌊(n : ℝ) * x⌋₊) (fun _ ↦ g k) (cell k) := fun x hx ↦ by
    have hfl : ⌊(n : ℝ) * x⌋₊ = k := (Nat.floor_eq_iff (mul_nonneg hn_pos.le
      ((div_nonneg (Nat.cast_nonneg k) hn_pos.le).trans hx.1))).mpr
      ⟨by rw [mul_comm (n : ℝ) x]; exact (div_le_iff₀ hn_pos).mp hx.1,
        by rw [mul_comm (n : ℝ) x]; exact_mod_cast (lt_div_iff₀ hn_pos).mp hx.2⟩
    dsimp only; rw [hfl]
  rw [setIntegral_congr_fun measurableSet_Ico hcell_eq, setIntegral_const, smul_eq_mul,
    Real.volume_real_Ico_of_le (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
      hn_pos.le)]
  push_cast; field_simp [hn_pos.ne']; ring

lemma integrableOn_prod_Icc_floor_mul (n : ℕ) (g : ℕ → ℕ → ℝ) :
    IntegrableOn (fun p : ℝ × ℝ ↦ g ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume := by
  have hm : Measurable (fun p : ℝ × ℝ ↦ g ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊) :=
    (measurable_of_countable (Function.uncurry g)).comp
      ((Nat.measurable_floor.comp (measurable_const.mul measurable_fst)).prodMk
        (Nat.measurable_floor.comp (measurable_const.mul measurable_snd)))
  let s : Finset (ℕ × ℕ) := Finset.range (n + 1) ×ˢ Finset.range (n + 1)
  have hs_ne : s.Nonempty := ⟨(0, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n),
    Finset.mem_range.mpr (Nat.succ_pos n)⟩⟩
  have hS_fin : volume (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
  refine (integrableOn_const (C := s.sup' hs_ne fun kl ↦ |g kl.1 kl.2|) (hs := hS_fin.ne)).mono'
    hm.aestronglyMeasurable
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ ?_)
  have h1 : ⌊(n : ℝ) * p.1⌋₊ < n + 1 :=
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) hp.1.1)).mpr (by push_cast; nlinarith [hp.1.2])
  have h2 : ⌊(n : ℝ) * p.2⌋₊ < n + 1 :=
    (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg n) hp.2.1)).mpr (by push_cast; nlinarith [hp.2.2])
  have hmem : (⌊(n : ℝ) * p.1⌋₊, ⌊(n : ℝ) * p.2⌋₊) ∈ s :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
  rw [Real.norm_eq_abs]; exact Finset.le_sup' (fun kl : ℕ × ℕ ↦ |g kl.1 kl.2|) hmem

lemma integral_prod_Icc_floor_mul {n : ℕ} (hn : 1 ≤ n) (g : ℕ → ℕ → ℝ) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊ =
      ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n, g k k' := by
  have hint : Integrable (fun p : ℝ × ℝ ↦ g ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact integrableOn_prod_Icc_floor_mul n g
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod _ hint]
  simp_rw [fun x : ℝ ↦ integral_Icc_floor_mul hn (fun k' ↦ g ⌊(n : ℝ) * x⌋₊ k'),
    integral_const_mul, integral_finsetSum _ fun k' _ ↦ integrableOn_Icc_floor_mul n fun k ↦ g k k']
  have heq : (∑ k' ∈ Finset.range n, ∫ x in Icc (0 : ℝ) 1, g ⌊(n : ℝ) * x⌋₊ k') =
      ∑ k' ∈ Finset.range n, (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, g k k' :=
    Finset.sum_congr rfl fun k' _ ↦ integral_Icc_floor_mul hn (fun k ↦ g k k')
  rw [heq, ← Finset.mul_sum, Finset.sum_comm]; ring_nf

/-- Unit-square integral representation of `scaledRenewalDoubleSum` (`\label{limit_ind_dist}`,
`subsampling.tex:685-701`). -/
theorem scaledRenewalDoubleSum_eq_unitSquare_integral {Ω : Type*} {σ_X : ℤ → ℝ}
    (hσ_symm : ∀ h : ℤ, σ_X (-h) = σ_X h) (τ : ℕ → Ω → ℕ) {b : ℕ → ℝ} (d : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (hb : 0 < b n) (ω : Ω) :
    scaledRenewalDoubleSum σ_X τ b d n ω =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        discCovSlowFactor σ_X d
          (⌊|renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) ⌊(n : ℝ) * p.1⌋₊ ω -
              renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) ⌊(n : ℝ) * p.2⌋₊ ω|⌋₊ + 1) *
          ((|renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) ⌊(n : ℝ) * p.1⌋₊ ω -
              renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) ⌊(n : ℝ) * p.2⌋₊ ω| + 1) / b n) ^
            (2 * d - 1) := by
  let Δ' : ℕ → Ω → ℝ := fun i ω' ↦ (τ (i + 1) ω' : ℝ)
  let g (k k' : ℕ) : ℝ :=
    discCovSlowFactor σ_X d (⌊|renewalWalk Δ' k ω - renewalWalk Δ' k' ω|⌋₊ + 1) *
      ((|renewalWalk Δ' k ω - renewalWalk Δ' k' ω| + 1) / b n) ^ (2 * d - 1)
  change scaledRenewalDoubleSum σ_X τ b d n ω =
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g ⌊(n : ℝ) * p.1⌋₊ ⌊(n : ℝ) * p.2⌋₊
  rw [integral_prod_Icc_floor_mul hn g, scaledRenewalDoubleSum_apply, mul_inv, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k' _ ↦ ?_
  let z : ℤ := (linearRenewalTime τ (k + 1) ω : ℤ) - (linearRenewalTime τ (k' + 1) ω : ℤ)
  let m : ℕ := z.natAbs
  have hm_eq : (m : ℝ) = |renewalWalk Δ' k ω - renewalWalk Δ' k' ω| :=
    natAbs_shiftedRenewalTime_sub_eq τ k k' ω
  have hσ_abs : σ_X z = σ_X (m : ℤ) := by
    rcases le_or_gt 0 z with hz | hz
    · congr 1; exact (Int.natAbs_of_nonneg hz).symm
    · rw [← hσ_symm z]; congr 1; dsimp [m]; omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  dsimp only [g]
  rw [← hm_eq, Nat.floor_natCast, hσ_abs, discCovSlowFactor_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)), Nat.add_sub_cancel, Nat.cast_add,
    Nat.cast_one, Real.div_rpow hm1_pos.le hb.le, div_eq_mul_inv, mul_assoc (σ_X (m : ℤ)),
    ← mul_assoc (((m : ℝ) + 1) ^ (1 - 2 * d)), ← Real.rpow_add hm1_pos,
    show (1 - 2 * d) + (2 * d - 1) = 0 by ring, Real.rpow_zero, one_mul, mul_comm]

end UnitSquareRepresentation

/-! ### 2. Pure Power Renewal Kernel and Expectation Convergence -/

section ExpectationConvergence

/-- Integrated shifted-power renewal kernel
`∫_{[0, 1]^2} ((|T_{⌊nx⌋} - T_{⌊ny⌋}| + 1) / b_n)^{-r} dx dy`. -/
@[expose] def pureRenewalKernel {Ω : Type*} (Δ : ℕ → Ω → ℝ) (b : ℕ → ℝ) (r : ℝ) (n : ℕ)
    (ω : Ω) : ℝ :=
  ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
    ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) / b n) ^ (-r)

/-- Definitional expansion of `pureRenewalKernel`. -/
lemma pureRenewalKernel_def {Ω : Type*} (Δ : ℕ → Ω → ℝ) (b : ℕ → ℝ) (r : ℝ) (n : ℕ) :
    pureRenewalKernel Δ b r n = fun ω ↦
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω -
          renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) / b n) ^ (-r) := rfl

/-- Pointwise evaluation of `pureRenewalKernel`. -/
lemma pureRenewalKernel_apply {Ω : Type*} (Δ : ℕ → Ω → ℝ) (b : ℕ → ℝ) (r : ℝ) (n : ℕ) (ω : Ω) :
    pureRenewalKernel Δ b r n ω =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω -
          renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) / b n) ^ (-r) := rfl

lemma pureRenewalKernel_eq_sum {Ω : Type*} (Δ : ℕ → Ω → ℝ) (b : ℕ → ℝ) (r : ℝ)
    {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    pureRenewalKernel Δ b r n ω =
      ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        ((|renewalWalk Δ k ω - renewalWalk Δ k' ω| + 1) / b n) ^ (-r) :=
  integral_prod_Icc_floor_mul hn fun k k' ↦
    ((|renewalWalk Δ k ω - renewalWalk Δ k' ω| + 1) / b n) ^ (-r)

lemma renewalWalk_nonneg {Ω : Type*} {Δ : ℕ → Ω → ℝ} (hΔ : ∀ j ω, 0 ≤ Δ j ω)
    (k : ℕ) (ω : Ω) : 0 ≤ renewalWalk Δ k ω := by
  rw [renewalWalk_apply]; exact Finset.sum_nonneg fun i _ ↦ hΔ i ω

lemma measurable_renewalWalk_sub_abs {Ω : Type*} [MeasurableSpace Ω] {Δ : ℕ → Ω → ℝ}
    (hΔ : ∀ j, Measurable (Δ j)) (k l : ℕ) :
    Measurable fun ω ↦ |renewalWalk Δ k ω - renewalWalk Δ l ω| :=
  continuous_abs.measurable.comp ((measurable_renewalWalk hΔ k).sub (measurable_renewalWalk hΔ l))

lemma integrable_rpow_neg_walk_add_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℝ} (hWm : Measurable W) (hW_nn : ∀ ω, 0 ≤ W ω)
    {c q : ℝ} (hc : 0 < c) (hq : 0 < q) :
    Integrable (fun ω ↦ ((W ω + 1) / c) ^ (-q)) P := by
  refine (integrable_const (c ^ q)).mono'
    (((hWm.add_const 1).div_const c).pow_const (-q)).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  have hge : 1 / c ≤ (W ω + 1) / c := div_le_div_of_nonneg_right (by linarith [hW_nn ω]) hc.le
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (lt_of_lt_of_le (one_div_pos.mpr hc) hge).le _)]
  calc ((W ω + 1) / c) ^ (-q) ≤ (1 / c) ^ (-q) :=
        Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hc) hge (neg_nonpos.mpr hq.le)
    _ = c ^ q := by rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le, neg_neg]

lemma integrable_pureRenewalKernel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ} (hΔ : ∀ j, Measurable (Δ j))
    {b : ℕ → ℝ} {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (hb : 0 < b n) :
    Integrable (pureRenewalKernel Δ b r n) P := by
  rw [show pureRenewalKernel Δ b r n = fun ω ↦
      ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        ((|renewalWalk Δ k ω - renewalWalk Δ k' ω| + 1) / b n) ^ (-r) from
      funext (pureRenewalKernel_eq_sum Δ b r hn)]
  exact (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦
    integrable_rpow_neg_walk_add_one (measurable_renewalWalk_sub_abs hΔ k k')
      (fun _ ↦ abs_nonneg _) hb hr).const_mul _

lemma integral_pureRenewalKernel_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ} (hΔ : ∀ j, Measurable (Δ j))
    {b : ℕ → ℝ} {r : ℝ} (hr : 0 < r) {n : ℕ} (hn : 1 ≤ n) (hb : 0 < b n) :
    ∫ ω, pureRenewalKernel Δ b r n ω ∂P =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ∫ ω, ((|renewalWalk Δ ⌊(n : ℝ) * p.1⌋₊ ω - renewalWalk Δ ⌊(n : ℝ) * p.2⌋₊ ω| + 1) /
          b n) ^ (-r) ∂P := by
  have hint (k k' : ℕ) := integrable_rpow_neg_walk_add_one (P := P)
    (measurable_renewalWalk_sub_abs hΔ k k') (fun _ ↦ abs_nonneg _) hb hr
  rw [show pureRenewalKernel Δ b r n = fun ω ↦
      ((n : ℝ) ^ 2)⁻¹ * ∑ k ∈ Finset.range n, ∑ k' ∈ Finset.range n,
        ((|renewalWalk Δ k ω - renewalWalk Δ k' ω| + 1) / b n) ^ (-r) from
      funext (pureRenewalKernel_eq_sum Δ b r hn),
    integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ hint k k']
  simp_rw [integral_finsetSum _ fun k' _ ↦ hint _ k']
  exact (integral_prod_Icc_floor_mul hn fun k k' ↦
    ∫ ω, ((|renewalWalk Δ k ω - renewalWalk Δ k' ω| + 1) / b n) ^ (-r) ∂P).symm

lemma shiftedRenewal_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P) :
    iIndepFun (fun i ω ↦ (τ (i + 1) ω : ℝ)) P :=
  (hτ_indep.precomp Nat.succ_injective).comp (fun _ m ↦ (m : ℝ)) (fun _ ↦ Measurable.of_discrete)

lemma shiftedRenewal_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {τ : ℕ → Ω → ℕ} (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P)
    (hτ_meas : ∀ i, Measurable (τ i)) (j : ℕ) :
    HasLaw (fun ω ↦ (τ (j + 1) ω : ℝ)) (P.map fun ω ↦ (τ 0 ω : ℝ)) P :=
  ⟨((Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ)).comp (hτ_meas (j + 1))).aemeasurable,
    ((hτ_ident (j + 1)).comp (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ))).map_eq⟩

lemma identDistrib_abs_shiftedWalk_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ : ℕ → Ω → ℕ} (hτ_indep : iIndepFun τ P)
    (hτ_ident : ∀ i, IdentDistrib (τ i) (τ 0) P P) (hτ_meas : ∀ i, Measurable (τ i))
    (k l : ℕ) :
    IdentDistrib
      (fun ω ↦ |renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) k ω -
        renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) l ω|)
      (renewalWalk (fun i ω' ↦ (τ (i + 1) ω' : ℝ)) (Int.natAbs ((k : ℤ) - l))) P P := by
  let τ' : ℕ → Ω → ℕ := fun i ω ↦ τ (i + 1) ω
  let Δ' : ℕ → Ω → ℝ := fun i ω ↦ (τ (i + 1) ω : ℝ)
  have hτ'_indep : iIndepFun τ' P := hτ_indep.precomp Nat.succ_injective
  have hτ'_ident : ∀ i, IdentDistrib (τ' i) (τ' 0) P P := fun i ↦
    (hτ_ident (i + 1)).trans (hτ_ident 1).symm
  have hτ'_meas : ∀ i, Measurable (τ' i) := fun i ↦ hτ_meas (i + 1)
  have hΔ'_meas : ∀ i, Measurable (Δ' i) := fun i ↦
    (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ)).comp (hτ'_meas i)
  refine ⟨(measurable_renewalWalk_sub_abs hΔ'_meas k l).aemeasurable,
    (measurable_renewalWalk hΔ'_meas _).aemeasurable, ?_⟩
  have hid (a b : ℕ) (hab : a ≤ b) :
      IdentDistrib (fun ω ↦ |renewalWalk Δ' b ω - renewalWalk Δ' a ω|)
        (renewalWalk Δ' (b - a)) P P := by
    have h1 : (fun ω ↦ |renewalWalk Δ' b ω - renewalWalk Δ' a ω|) =
        (fun m : ℕ ↦ (m : ℝ)) ∘ fun ω ↦ ∑ i ∈ Finset.Ico a (a + (b - a)), τ' i ω := by
      ext ω; simp only [Function.comp_apply, τ', Δ']
      rw [show a + (b - a) = b by omega, renewalWalk_sub_eq_sum_Ico _ hab ω, Nat.cast_sum,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
    have h2 : renewalWalk Δ' (b - a) =
        (fun m : ℕ ↦ (m : ℝ)) ∘ fun ω ↦ ∑ i ∈ Finset.range (b - a), τ' i ω := by
      ext ω; simp [Δ', τ', renewalWalk_apply]
    rw [h1, h2]
    exact (identDistrib_sum_Ico_range hτ'_indep hτ'_ident hτ'_meas a (b - a)).comp
      (Measurable.of_discrete : Measurable fun m : ℕ ↦ (m : ℝ))
  rcases le_total l k with hlk | hkl
  · rw [show Int.natAbs ((k : ℤ) - l) = k - l by omega]; exact (hid l k hlk).map_eq
  · rw [show (fun ω ↦ |renewalWalk Δ' k ω - renewalWalk Δ' l ω|) =
        fun ω ↦ |renewalWalk Δ' l ω - renewalWalk Δ' k ω| from funext fun ω ↦ abs_sub_comm _ _,
      show Int.natAbs ((k : ℤ) - l) = l - k by omega]
    exact (hid k l hkl).map_eq

lemma rpow_neg_le_add_rpow_neg {a p A z : ℝ} (ha : 0 < a) (hap : a < p) (hA : 0 < A)
    (hz : 0 < z) :
    z ^ (-a) ≤ A ^ a + A ^ (a - p) * z ^ (-p) := by
  rcases le_or_gt A⁻¹ z with hAz | hAz
  · have h1 : z ^ (-a) ≤ (A⁻¹) ^ (-a) :=
      Real.rpow_le_rpow_of_nonpos (inv_pos.mpr hA) hAz (neg_nonpos.mpr ha.le)
    rw [Real.inv_rpow hA.le, ← Real.rpow_neg hA.le, neg_neg] at h1
    linarith [mul_nonneg (Real.rpow_nonneg hA.le (a - p)) (Real.rpow_nonneg hz.le (-p))]
  · have hAz1 : A * z < 1 := (mul_lt_mul_of_pos_left hAz hA).trans_eq (mul_inv_cancel₀ hA.ne')
    have h1 : (A * z) ^ (-a) ≤ (A * z) ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_ge (mul_pos hA hz) hAz1.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hA.le a)
    rw [Real.mul_rpow hA.le hz.le, Real.mul_rpow hA.le hz.le, ← mul_assoc, ← mul_assoc,
      ← Real.rpow_add hA, add_neg_cancel, Real.rpow_zero, one_mul,
      ← Real.rpow_add hA, ← sub_eq_add_neg] at hmul
    linarith [Real.rpow_nonneg hA.le a]

lemma volume_diag_zero : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun continuous_fst.measurable continuous_snd.measurable
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  simp [show ∀ x : ℝ, Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) from
    fun x ↦ by ext y; simp [eq_comm]]

lemma volume_real_diag_strip_le {δ : ℝ} (hδ : 0 < δ) :
    volume.real {p : ℝ × ℝ | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ |p.1 - p.2| < δ} ≤ 2 * δ := by
  let D : Set (ℝ × ℝ) := {p | p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ∧ |p.1 - p.2| < δ}
  have hDm : MeasurableSet D := (measurableSet_Icc.prod measurableSet_Icc).inter
    (isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_snd))
      continuous_const).measurableSet
  have hD_fin : volume D < ∞ := (measure_mono (fun _ (hp : _ ∈ D) ↦ hp.1)).trans_lt (by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top)
  have hint_prod : Integrable (D.indicator (fun _ ↦ (1 : ℝ)))
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact ((integrableOn_const (C := 1) (hs := hD_fin.ne)).integrable_indicator hDm).integrableOn
  rw [show volume.real D = ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1,
      D.indicator (fun _ ↦ (1 : ℝ)) (x, y) by
    rw [← integral_prod _ hint_prod, Measure.prod_restrict, ← Measure.volume_eq_prod,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hp ↦
        indicator_of_notMem (fun (hD : _ ∈ D) ↦ hp hD.1) _,
      integral_indicator hDm, setIntegral_const, smul_eq_mul, mul_one]]
  have hslice (x : ℝ) :
      ∫ y in Icc (0 : ℝ) 1, D.indicator (fun _ ↦ (1 : ℝ)) (x, y) ≤ 2 * δ := by
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · have hint1 : IntegrableOn (fun y ↦ D.indicator (fun _ ↦ (1 : ℝ)) (x, y))
          (Icc (0 : ℝ) 1) volume :=
        (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).mono'
          ((measurable_const.indicator hDm).comp
            (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs, indicator_apply]; split_ifs <;> norm_num)
      have hint2 : Integrable ((Icc (x - δ) (x + δ)).indicator (fun _ ↦ (1 : ℝ))) volume :=
        (integrableOn_const (C := 1) (hs := measure_Icc_lt_top.ne)).integrable_indicator
          measurableSet_Icc
      calc ∫ y in Icc (0 : ℝ) 1, D.indicator (fun _ ↦ (1 : ℝ)) (x, y)
          ≤ ∫ y in Icc (0 : ℝ) 1, (Icc (x - δ) (x + δ)).indicator (fun _ ↦ (1 : ℝ)) y :=
            setIntegral_mono_on hint1 hint2.integrableOn measurableSet_Icc fun y _ ↦ by
              by_cases hm : (x, y) ∈ D
              · have habs := abs_lt.mp hm.2
                simp [hm, show y ∈ Icc (x - δ) (x + δ) from ⟨by linarith, by linarith⟩]
              · simp [hm, indicator_nonneg (fun _ _ ↦ zero_le_one)]
        _ ≤ ∫ y, (Icc (x - δ) (x + δ)).indicator (fun _ ↦ (1 : ℝ)) y :=
            setIntegral_le_integral hint2
              (ae_of_all _ fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        _ = 2 * δ := by
            rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
              Real.volume_real_Icc_of_le (by linarith)]; ring
    · simp_rw [show ∀ y, D.indicator (fun _ ↦ (1 : ℝ)) (x, y) = 0 from fun y ↦
        indicator_of_notMem (fun (hm : _ ∈ D) ↦ hx hm.1.1) _, integral_zero]; positivity
  calc ∫ x in Icc (0 : ℝ) 1, ∫ y in Icc (0 : ℝ) 1, D.indicator (fun _ ↦ (1 : ℝ)) (x, y)
      ≤ ∫ _ in Icc (0 : ℝ) 1, (2 * δ) :=
        setIntegral_mono_on hint_prod.integral_prod_left
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun x _ ↦ hslice x
    _ = 2 * δ := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one]; ring

private lemma natAbs_floor_sub_ge_bounds {n : ℕ} (hn : 2 ≤ n) {s : ℝ} (hs : 0 < s)
    (h4 : 4 / s < (n : ℝ)) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hs_le : s ≤ |p.1 - p.2|) :
    let k := Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)
    2 ≤ k ∧ k ≤ n ∧ (n : ℝ) / (k : ℝ) ≤ 2 / s := by
  intro k
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk_real : (k : ℝ) = |(⌊(n : ℝ) * p.1⌋₊ : ℝ) - (⌊(n : ℝ) * p.2⌋₊ : ℝ)| := by
    dsimp [k]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
  have h1 : (n : ℝ) * p.1 - 1 < ⌊(n : ℝ) * p.1⌋₊ ∧ (⌊(n : ℝ) * p.1⌋₊ : ℝ) ≤ (n : ℝ) * p.1 :=
    ⟨Nat.sub_one_lt_floor _, Nat.floor_le (mul_nonneg hn_pos.le hp.1.1)⟩
  have h2 : (n : ℝ) * p.2 - 1 < ⌊(n : ℝ) * p.2⌋₊ ∧ (⌊(n : ℝ) * p.2⌋₊ : ℝ) ≤ (n : ℝ) * p.2 :=
    ⟨Nat.sub_one_lt_floor _, Nat.floor_le (mul_nonneg hn_pos.le hp.2.1)⟩
  have hk_low : (n : ℝ) * |p.1 - p.2| - 1 < (k : ℝ) := by
    rw [hk_real]
    rcases le_total p.1 p.2 with h12 | h21
    · rw [abs_of_nonpos (sub_nonpos.mpr h12), neg_sub, abs_sub_comm]
      linarith [le_abs_self ((⌊(n : ℝ) * p.2⌋₊ : ℝ) - (⌊(n : ℝ) * p.1⌋₊ : ℝ))]
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      linarith [le_abs_self ((⌊(n : ℝ) * p.1⌋₊ : ℝ) - (⌊(n : ℝ) * p.2⌋₊ : ℝ))]
  have hns_gt4 : 4 < (n : ℝ) * s := by
    have := mul_lt_mul_of_pos_right h4 hs; rwa [div_mul_cancel₀ _ hs.ne'] at this
  have hk_half : (n : ℝ) * s / 2 < (k : ℝ) := by
    have := mul_le_mul_of_nonneg_left hs_le hn_pos.le; linarith
  have hk2 : 2 ≤ k := by exact_mod_cast (by linarith : (2 : ℝ) < (k : ℝ)).le
  have hfl (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ⌊(n : ℝ) * u⌋₊ ≤ n :=
    Nat.le_of_lt_succ
      ((Nat.floor_lt (mul_nonneg hn_pos.le hu.1)).mpr (by push_cast; nlinarith [hu.2]))
  have hf1 := hfl p.1 hp.1; have hf2 := hfl p.2 hp.2
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  exact ⟨hk2, by dsimp [k]; omega, (div_le_div_iff₀ hk_pos hs).mpr (by linarith)⟩

lemma integral_rpow_neg_shifted_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {α : ℝ} {ℓ : ℝ → ℝ}
    (hΔ_meas : ∀ j, Measurable (Δ j)) (hΔ_nn : ∀ j ω, 0 ≤ Δ j ω)
    (hht : HasHeavyTail μ α ℓ) {q C_pot C₁ : ℝ} (hq : 0 < q) (hC_pot : 0 < C_pot)
    (hpot : ∀ k n : ℕ, 2 ≤ k → k ≤ n →
      renewalQuantile μ n / renewalQuantile μ k ≤ C_pot * ((n : ℝ) / k) ^ (1 / α + 1))
    (hC₁ : ∀ k ≥ 2, ∫ ω, ((runningMax Δ k ω + 1) / renewalQuantile μ k) ^ (-q) ∂P ≤ C₁)
    {s : ℝ} (hs : 0 < s) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hs_le : s ≤ |p.1 - p.2|) {n : ℕ} (hn2 : 2 ≤ n) (h4 : 4 / s < (n : ℝ)) :
    ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
        renewalQuantile μ n) ^ (-q) ∂P ≤
      (C_pot * (2 / s) ^ (1 / α + 1)) ^ q * max 0 C₁ := by
  let k : ℕ := Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)
  obtain ⟨hk2, hkn_le, hrat⟩ := natAbs_floor_sub_ge_bounds hn2 hs h4 hp hs_le
  have hbn_pos := hht.renewalQuantile_pos hn2
  have hbk_pos := hht.renewalQuantile_pos hk2
  have hscale (ω : Ω) : ((renewalWalk Δ k ω + 1) / renewalQuantile μ n) ^ (-q) =
      (renewalQuantile μ n / renewalQuantile μ k) ^ q *
        ((renewalWalk Δ k ω + 1) / renewalQuantile μ k) ^ (-q) := by
    have hT_nn := renewalWalk_nonneg hΔ_nn k ω
    have hmul : (renewalWalk Δ k ω + 1) / renewalQuantile μ n =
        ((renewalWalk Δ k ω + 1) / renewalQuantile μ k) *
          (renewalQuantile μ k / renewalQuantile μ n) := by
      field_simp [hbk_pos.ne', hbn_pos.ne']; rw [div_self hbk_pos.ne']
    rw [hmul, Real.mul_rpow (div_nonneg (by linarith) hbk_pos.le)
        (div_nonneg hbk_pos.le hbn_pos.le),
      Real.rpow_neg (div_nonneg hbk_pos.le hbn_pos.le),
      ← Real.inv_rpow (div_nonneg hbk_pos.le hbn_pos.le), inv_div, mul_comm]
  change ∫ ω, ((renewalWalk Δ k ω + 1) / renewalQuantile μ n) ^ (-q) ∂P ≤ _
  simp_rw [hscale]; rw [integral_const_mul]
  have hpot_k : renewalQuantile μ n / renewalQuantile μ k ≤ C_pot * (2 / s) ^ (1 / α + 1) :=
    (hpot k n hk2 hkn_le).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hrat (by positivity [hht.alpha_pos])) hC_pot.le)
  have hM_nn (ω : Ω) : 0 ≤ runningMax Δ k ω := by
    rw [runningMax_of_pos Δ (by omega) ω]
    exact (hΔ_nn 0 ω).trans (Finset.le_sup' (Δ · ω) (Finset.mem_range.mpr (by omega)))
  have hint_max := integrable_rpow_neg_walk_add_one (P := P) (measurable_runningMax hΔ_meas k)
    hM_nn hbk_pos hq
  have hle_pt (ω : Ω) : ((renewalWalk Δ k ω + 1) / renewalQuantile μ k) ^ (-q) ≤
      ((runningMax Δ k ω + 1) / renewalQuantile μ k) ^ (-q) := by
    have hM_le : runningMax Δ k ω ≤ renewalWalk Δ k ω := by
      rw [runningMax_of_pos Δ (by omega) ω, renewalWalk_def]
      exact Finset.sup'_le _ _ fun j hj ↦ Finset.single_le_sum (fun i _ ↦ hΔ_nn i ω) hj
    exact Real.rpow_le_rpow_of_nonpos (div_pos (by linarith [hM_nn ω]) hbk_pos)
      (div_le_div_of_nonneg_right (by linarith) hbk_pos.le) (neg_nonpos.mpr hq.le)
  have hint_walk := integrable_rpow_neg_walk_add_one (P := P) (measurable_renewalWalk hΔ_meas k)
    (renewalWalk_nonneg hΔ_nn k) hbk_pos hq
  exact mul_le_mul (Real.rpow_le_rpow (div_nonneg hbn_pos.le hbk_pos.le) hpot_k hq.le)
    (((integral_mono hint_walk hint_max hle_pt).trans (hC₁ k hk2)).trans (le_max_right 0 C₁))
    (integral_nonneg fun ω ↦ Real.rpow_nonneg
      (div_nonneg (by linarith [renewalWalk_nonneg hΔ_nn k ω]) hbk_pos.le) _)
    (by positivity)

lemma tendsto_floor_mul_div_nat (c : ℝ) (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * c⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hn_pos, sub_mul, inv_mul_cancel₀ hn_pos.ne']
      linarith [Nat.lt_floor_add_one ((n : ℝ) * c)])
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [div_le_iff₀ hn_pos]
      exact (Nat.floor_le (mul_nonneg hn_pos.le hc)).trans_eq (mul_comm _ _))

lemma tendsto_pointwise_pureKernel_expectation {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Δ : ℕ → Ω → ℝ} {μ : Measure ℝ} {α : ℝ}
    {ℓ : ℝ → ℝ} (hindep : iIndepFun Δ P) (hΔ_meas : ∀ j, Measurable (Δ j))
    (hlaw : ∀ j, HasLaw (Δ j) μ P) (hΔ_nn : ∀ j ω, 0 ≤ Δ j ω)
    (hht : HasHeavyTail μ α ℓ) (hα1 : α < 1) {r : ℝ} (hr0 : 0 < r) (hrα : r < α)
    {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (hne : p.1 ≠ p.2) :
    Tendsto (fun n : ℕ ↦
      ∫ ω, ((renewalWalk Δ (Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)) ω + 1) /
        renewalQuantile μ n) ^ (-r) ∂P) atTop
      (𝓝 (Real.Gamma (1 - α) ^ (-r / α) *
        (Real.Gamma (r / α) / (α * Real.Gamma r)) * |p.1 - p.2| ^ (-r / α))) := by
  let s : ℝ := |p.1 - p.2|
  have hs_pos : 0 < s := abs_pos.mpr (sub_ne_zero.mpr hne)
  let k (n : ℕ) : ℕ := Int.natAbs ((⌊(n : ℝ) * p.1⌋₊ : ℤ) - ⌊(n : ℝ) * p.2⌋₊)
  have hk_lim : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 s) := by
    refine ((continuous_abs.tendsto (p.1 - p.2)).comp ((tendsto_floor_mul_div_nat p.1 hp.1.1).sub
      (tendsto_floor_mul_div_nat p.2 hp.2.1))).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hk_eq : (k n : ℝ) = |(⌊(n : ℝ) * p.1⌋₊ : ℝ) - (⌊(n : ℝ) * p.2⌋₊ : ℝ)| := by
      dsimp [k]; rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]; push_cast; rfl
    simp only [Function.comp_apply]; rw [hk_eq, ← sub_div, abs_div, abs_of_pos hn_pos]
  have hL := isUnitAlphaStableSubordinator_stableSubordinator hht.alpha_pos hα1
  have hd_walk := tendstoInDistribution_renewalWalk_div_gamma_seq hindep hΔ_meas hlaw hht hα1 hL
    hs_pos.le hk_lim
  let Z_n (n : ℕ) (ω : Ω) : ℝ := (renewalWalk Δ (k n) ω + 1) / renewalQuantile μ n
  have hZ_meas (n : ℕ) : Measurable (Z_n n) :=
    ((measurable_renewalWalk hΔ_meas (k n)).add_const 1).div_const _
  let W_s : Measure (ℝ × ℝ) → ℝ := fun ω' ↦ Real.Gamma (1 - α) ^ (1 / α) * stableSubordinator α s ω'
  have hW_meas : Measurable W_s := (hL.measurable_eval hs_pos.le).const_mul _
  have h1_bn : Tendsto (fun n : ℕ ↦ 1 / renewalQuantile μ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hht.tendsto_renewalQuantile_atTop
  have hd_Z : TendstoInDistribution Z_n atTop W_s (fun _ ↦ P) (stableSubordinatorProb α) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hd_walk
      (fun n ↦ (hZ_meas n).aemeasurable) fun ε hε ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2, h1_bn.eventually (gt_mem_nhds hε)] with n hn2 hlt
    have hempty : {ω | ε ≤ dist (Z_n n ω) (renewalWalk Δ (k n) ω / renewalQuantile μ n)} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, Real.dist_eq]
      rw [show Z_n n ω - renewalWalk Δ (k n) ω / renewalQuantile μ n = 1 / renewalQuantile μ n by
          dsimp [Z_n]; ring, abs_of_pos (one_div_pos.mpr (hht.renewalQuantile_pos hn2))]
      exact hlt
    rw [hempty, measureReal_empty]
  let r' : ℝ := (r + α) / 2
  have hr'0 : 0 < r' := by dsimp [r']; linarith
  have hrr' : r < r' := by dsimp [r']; linarith
  obtain ⟨C_pot, hC_pot, hpot⟩ := hht.exists_potter_bound_renewalQuantile zero_lt_one
  obtain ⟨C₁, hC₁⟩ := lemma_technical_i hindep hΔ_meas hlaw hht hr'0
  let n₀ : ℕ := max 2 (⌈4 / s⌉₊ + 1)
  have hn₀2 : 2 ≤ n₀ := le_max_left _ _
  have hZ_bd (n : ℕ) (hn : n₀ ≤ n) :
      ∫ ω, (Z_n n ω) ^ (-r') ∂P ≤ (C_pot * (2 / s) ^ (1 / α + 1)) ^ r' * max 0 C₁ :=
    integral_rpow_neg_shifted_le hΔ_meas hΔ_nn hht hr'0 hC_pot hpot hC₁ hs_pos hp le_rfl
      (hn₀2.trans hn)
      (lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast (le_max_right 2 _).trans hn))
  have hΓ_pos : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (sub_pos.mpr hα1)
  have hW_pos : ∀ᵐ ω' ∂(stableSubordinatorProb α), 0 < W_s ω' :=
    (hL.ae_pos hs_pos).mono fun _ hω' ↦ mul_pos (Real.rpow_pos_of_pos hΓ_pos _) hω'
  have hW_rpow (a : ℝ) (ω' : Measure (ℝ × ℝ)) : (W_s ω') ^ (-a) =
      Real.Gamma (1 - α) ^ (-a / α) *
        |stableSubordinator α s ω' - stableSubordinator α 0 ω'| ^ (-a) := by
    dsimp only [W_s]
    rw [hL.zero_apply ω', sub_zero, abs_of_nonneg (hL.nonneg ω' hs_pos.le),
      Real.mul_rpow (Real.rpow_nonneg hΓ_pos.le _) (hL.nonneg ω' hs_pos.le),
      ← Real.rpow_mul hΓ_pos.le, show (1 / α) * (-a) = -a / α by ring]
  have hW_int_p : Integrable (fun ω' ↦ (W_s ω') ^ (-r')) (stableSubordinatorProb α) := by
    simp_rw [hW_rpow r']; exact (hL.integrable_abs_sub_rpow_neg le_rfl hs_pos.le hr'0).const_mul _
  have hconv := tendsto_integral_rpow_neg_of_tendstoInDistribution hr0 hrr' hZ_meas hW_meas hd_Z
    (fun n hn ↦ ae_of_all _ fun ω ↦ div_pos
      (by linarith [renewalWalk_nonneg hΔ_nn (k n) ω]) (hht.renewalQuantile_pos (hn₀2.trans hn)))
    (fun n hn ↦ integrable_rpow_neg_walk_add_one (measurable_renewalWalk hΔ_meas (k n))
      (renewalWalk_nonneg hΔ_nn (k n)) (hht.renewalQuantile_pos (hn₀2.trans hn)) hr'0)
    hZ_bd hW_pos hW_int_p
  have hW_eval : ∫ ω', (W_s ω') ^ (-r) ∂(stableSubordinatorProb α) =
      Real.Gamma (1 - α) ^ (-r / α) * (Real.Gamma (r / α) / (α * Real.Gamma r)) *
        |p.1 - p.2| ^ (-r / α) := by
    simp_rw [hW_rpow r]
    rw [integral_const_mul, hL.integral_abs_sub_rpow_neg le_rfl hs_pos.le hr0, sub_zero,
      abs_of_pos hs_pos]
    dsimp only [s]; ring
  rwa [hW_eval] at hconv


end ExpectationConvergence

end Papers.arxiv_2409_09498

end
