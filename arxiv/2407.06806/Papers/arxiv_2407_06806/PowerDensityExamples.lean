module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06806.Defs

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Power-Law Lévy Densities and Kernel Envelope Integrability

Formalization of Example 1 (`main.tex`, lines 149–159) of Evgeny
Spodarev, *A Fubini-type limit theorem for the integrated hyperuniform infinitely divisible moving
averages* (`arXiv:2407.06806`):
- `isLevyMeasureReal_of_power_density`: power-bounded density `ψ(x) ≤ C / |x|^(1 + β)`
  (`0 < β < 2`) defines a valid real Lévy measure.
- `rajputRosinski_of_symmetric_power_density`: symmetric power-bounded Lévy density and
  `f ∈ L^β(ℝ^d)` imply Rajput–Rosiński conditions `(i)`–`(iii)`.
- `integrable_rpow_of_power_envelope`: two-regime power-law envelope off `0` gives `f ∈ L^β(ℝ^d)`.
- `rajputRosinski_of_power_envelope`: combined Rajput–Rosiński integrability under a two-regime
  power-law kernel envelope.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2407_06806

/-! ### Private integration and annulus helpers -/

section Helpers

private lemma ae_eq_Ioo_split (r : ℝ) : Set.Ioo (-r) r =ᵐ[volume] Set.Ioo (-r) 0 ∪ Set.Ioo 0 r :=
  Filter.eventuallyEqSet_iff.mpr (Filter.Eventually.mono
    (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))) fun _ hx ↦ by
      simp only [mem_Ioo, mem_union]
      exact ⟨fun ⟨h1, h2⟩ ↦ (lt_or_gt_of_ne hx).imp (fun h ↦ ⟨h1, h⟩) (fun h ↦ ⟨h, h2⟩),
        by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩⟩)

private lemma integrableOn_Ioo_neg_of_even {g : ℝ → ℝ} (hg : ∀ x, g (-x) = g x) {r : ℝ}
    (hpos : IntegrableOn g (Set.Ioo 0 r) volume) : IntegrableOn g (Set.Ioo (-r) r) volume := by
  have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioo 0 r)).mpr hpos
  rw [show Neg.neg ⁻¹' Set.Ioo 0 r = Set.Ioo (-r) 0 by ext x; simp] at hcomp
  rw [IntegrableOn, Measure.restrict_congr_set (ae_eq_Ioo_split r)]
  exact (hcomp.congr_fun (fun x _ ↦ by simp [hg x]) measurableSet_Ioo).union hpos

private lemma mul_sq_div_rpow_of_pos {r C β : ℝ} (hr : 0 < r) :
    r ^ 2 * (C / r ^ (1 + β)) = C * r ^ (1 - β) := by
  rw [div_eq_mul_inv, ← Real.rpow_neg hr.le, ← Real.rpow_natCast r 2, mul_left_comm,
    ← Real.rpow_add hr]
  ring_nf

private lemma integrableOn_abs_rpow_Ioo_neg_one_one {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Set.Ioo (-1) 1) volume :=
  integrableOn_Ioo_neg_of_even (fun x ↦ by simp [abs_neg])
    (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hp).congr_fun
      (fun x hx ↦ by simp [abs_of_pos hx.1]) measurableSet_Ioo)

private lemma integrableOn_abs_rpow_compl_Ioo_neg_one_one {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Set.Ioo (-1 : ℝ) 1)ᶜ volume := by
  have h1 : IntegrableOn (fun x : ℝ ↦ |x| ^ p) (Set.Ioi (1 : ℝ)) volume :=
    (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).congr_fun
      (fun x hx ↦ by simp [abs_of_pos (zero_lt_one.trans hx)]) measurableSet_Ioi
  have hun : (Set.Ioo (-1 : ℝ) 1)ᶜ =ᵐ[volume] Set.Iio (-1 : ℝ) ∪ Set.Ioi (1 : ℝ) :=
    Filter.eventuallyEqSet_iff.mpr (Filter.Eventually.mono (compl_mem_ae_iff.mpr
      (((Set.finite_singleton (1 : ℝ)).insert (-1)).measure_zero volume)) fun x hx ↦ by
        simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or, mem_Ioo, not_and,
          not_lt, mem_union, mem_Iio, mem_Ioi] at hx ⊢
        exact ⟨fun h ↦ (lt_or_gt_of_ne hx.1).imp id
          fun hgt ↦ lt_of_le_of_ne (h hgt) (Ne.symm hx.2), by rintro (h1 | h2) hgt <;> linarith⟩)
  have hcomp := ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding (s := Set.Ioi (1 : ℝ))).mpr h1
  rw [show Neg.neg ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1 : ℝ) by ext x; simp [lt_neg]] at hcomp
  rw [IntegrableOn, Measure.restrict_congr_set hun]
  exact (hcomp.congr_fun (fun x _ ↦ by simp [abs_neg]) measurableSet_Iio).union h1

private lemma setIntegral_eq_zero_of_symmetric_density {ψ : ℝ → ℝ}
    (hψ_symm : ∀ x, ψ (-x) = ψ x) {A : Set ℝ} (hA_meas : MeasurableSet A)
    (hA_symm : ∀ x, -x ∈ A ↔ x ∈ A) :
    ∫ x in A, x ∂(volume.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) = 0 := by
  let ν := volume.withDensity (fun x ↦ ENNReal.ofReal (ψ x))
  have hmp : MeasurePreserving Neg.neg ν ν := ⟨measurable_neg, by
    ext B hB
    rw [Measure.map_apply measurable_neg hB, withDensity_apply _ (measurable_neg hB),
      withDensity_apply _ hB,
      ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun x ↦ ENNReal.ofReal (ψ x)) B]
    exact setLIntegral_congr_fun (measurable_neg hB) fun x _ ↦ by simp [hψ_symm x]⟩
  have heq : (∫ x in A, x ∂ν) = ∫ x in A, (-x) ∂ν := by
    rw [← integral_indicator hA_meas, ← integral_indicator hA_meas,
      ← hmp.integral_comp (Homeomorph.neg ℝ).measurableEmbedding (A.indicator (fun x : ℝ ↦ x))]
    exact integral_congr_ae
      (ae_of_all _ fun x ↦ by by_cases hx : x ∈ A <;> simp [hx, hA_symm x])
  rw [integral_neg] at heq
  linarith

private lemma rajputRosinskiCondIII_of_ball_bound {E : Type*} [MeasurableSpace E]
    {μE : Measure E} {ν : Measure ℝ} {f : E → ℝ} (hf_meas : Measurable f)
    {C β : ℝ} (hβ0 : 0 < β) (hf_rpow : Integrable (fun s : E ↦ |f s| ^ β) μE)
    (hball : ∀ {r : ℝ}, 0 < r → IntegrableOn (fun x : ℝ ↦ x ^ 2) {x : ℝ | |x| < r} ν ∧
      0 ≤ (∫ x in {x : ℝ | |x| < r}, x ^ 2 ∂ν) ∧
      (∫ x in {x : ℝ | |x| < r}, x ^ 2 ∂ν) ≤ C * r ^ (2 - β)) :
    Integrable (fun s : E ↦ |f s| ^ 2 * ∫ x in {x : ℝ | |x| < |f s|⁻¹}, x ^ 2 ∂ν) μE := by
  have hψ₃_mono : Monotone fun r : ℝ ↦ ∫ x in {x : ℝ | |x| < r}, x ^ 2 ∂ν := fun r₁ r₂ hle ↦ by
    by_cases hr₂ : r₂ ≤ 0
    · have he {u : ℝ} (hu : u ≤ 0) : {x : ℝ | |x| < u} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ not_lt.mpr ((abs_nonneg x).trans' hu) hx
      simp [he (hle.trans hr₂), he hr₂]
    · exact setIntegral_mono_set (hball (not_le.mp hr₂)).1 (ae_of_all _ fun _ ↦ sq_nonneg _)
        (Filter.Eventually.of_forall fun _ hx ↦ lt_of_lt_of_le hx hle)
  refine (hf_rpow.const_mul C).mono' (((continuous_abs.measurable.comp hf_meas).pow_const 2).mul
    (hψ₃_mono.measurable.comp (continuous_abs.measurable.comp hf_meas).inv)).aestronglyMeasurable
    (ae_of_all _ fun s ↦ ?_)
  by_cases hfs : f s = 0
  · simp [hfs, Real.zero_rpow hβ0.ne']
  · have hb := hball (inv_pos.mpr (abs_pos.mpr hfs))
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hb.2.1)]
    refine (mul_le_mul_of_nonneg_left hb.2.2 (sq_nonneg _)).trans_eq ?_
    rw [Real.inv_rpow (abs_nonneg _), ← Real.rpow_neg (abs_nonneg _),
      ← Real.rpow_natCast |f s| 2, mul_left_comm, ← Real.rpow_add (abs_pos.mpr hfs)]
    ring_nf

private lemma lintegral_iUnion_geometric_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : ℕ → Set α} {g : α → ℝ≥0∞} {A : ℝ≥0∞} {q : ℝ} (hA : A < ⊤) (hq : q < 1)
    (hterm : ∀ n : ℕ, (∫⁻ x in S n, g x ∂μ) ≤ A * (ENNReal.ofReal q) ^ n) :
    (∫⁻ x in ⋃ n : ℕ, S n, g x ∂μ) < ⊤ := by
  refine (lintegral_iUnion_le (μ := μ) S g).trans_lt ((tsum_le_tsum hterm).trans_lt ?_)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_lt_top hA
    (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (ENNReal.ofReal_lt_one.mpr hq)))

private lemma lintegral_ball_annulus_iUnion_lt_top {d : ℕ} [Nonempty (Fin d)]
    {g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞} {T : Set (EuclideanSpace ℝ (Fin d))} {r₁ r₂ : ℕ → ℝ}
    {M p q : ℝ} (hM : 0 ≤ M) (hpq : p + q < 0) {B : ℝ≥0∞} (hB : B < ⊤)
    (hcov : T ⊆ ⋃ n : ℕ, Metric.ball 0 (r₁ n) \ Metric.ball 0 (r₂ n))
    (hg_le : ∀ n x, x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r₁ n) \ Metric.ball 0 (r₂ n) →
      g x ≤ ENNReal.ofReal (M * ((2 : ℝ) ^ p) ^ n))
    (hvol : ∀ n, ENNReal.ofReal (r₁ n) ^ d *
      ENNReal.ofReal (√π ^ d / Real.Gamma ((d : ℝ) / 2 + 1)) =
      B * (ENNReal.ofReal ((2 : ℝ) ^ q)) ^ n) : (∫⁻ x in T, g x) < ⊤ := by
  refine (lintegral_mono_set hcov).trans_lt (lintegral_iUnion_geometric_lt_top
    (A := ENNReal.ofReal M * B) (q := (2 : ℝ) ^ (p + q))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hB)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hpq) fun n ↦ ?_)
  refine (setLIntegral_mono'
    (Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet) (hg_le n)).trans ?_
  rw [setLIntegral_const, ENNReal.ofReal_mul hM,
    ENNReal.ofReal_pow (Real.rpow_nonneg (by norm_num) _)]
  refine (mul_le_mul_right (((measure_mono Set.sdiff_subset).trans_eq
    (by simpa using EuclideanSpace.volume_ball (Fin d) 0 (r₁ n))).trans_eq
      (hvol n)) _).trans_eq ?_
  rw [show ENNReal.ofReal M * (ENNReal.ofReal ((2 : ℝ) ^ p)) ^ n *
      (B * (ENNReal.ofReal ((2 : ℝ) ^ q)) ^ n) = (ENNReal.ofReal M * B) *
      (ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ q)) ^ n by rw [mul_pow]; ac_rfl,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← Real.rpow_add (by norm_num)]

private lemma exists_nat_pow_two_annulus {r : ℝ} (hr : 1 ≤ r) :
    ∃ k : ℕ, (2 : ℝ) ^ k ≤ r ∧ r < (2 : ℝ) ^ (k + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hex (m : ℕ) : r < (2 : ℝ) ^ m → ∃ k : ℕ, (2 : ℝ) ^ k ≤ r ∧ r < (2 : ℝ) ^ (k + 1) := by
    induction m with
    | zero => intro h0; rw [pow_zero] at h0; linarith
    | succ m ih =>
      exact fun hm1 ↦ if hm2 : (2 : ℝ) ^ m ≤ r then ⟨m, hm2, hm1⟩ else ih (not_le.mp hm2)
  exact hex n (hn.trans_le (by exact_mod_cast Nat.lt_two_pow_self.le))

end Helpers

/-! ### Power-law Lévy densities and envelope integrability -/

section PowerDensity

/-- A Borel measure on `ℝ` with density `ψ(x) ≤ C / |x| ^ (1 + β)` for `x ≠ 0` and
`0 < β < 2` is a real Lévy measure (`IsLevyMeasureReal`). -/
theorem isLevyMeasureReal_of_power_density {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ x, 0 ≤ ψ x) {C β : ℝ} (hβ0 : 0 < β) (hβ2 : β < 2)
    (hψ_bound : ∀ x ≠ 0, ψ x ≤ C / |x| ^ (1 + β)) :
    IsLevyMeasureReal (volume.withDensity (fun x ↦ ENNReal.ofReal (ψ x))) := by
  rw [isLevyMeasureReal_iff,
    integrable_withDensity_iff hψ_meas.ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun x : ℝ ↦ min (x ^ 2) 1 * (ENNReal.ofReal (ψ x)).toReal) = fun x ↦ min (x ^ 2) 1 * ψ x
      from funext fun x ↦ by rw [ENNReal.toReal_ofReal (hψ_nonneg x)],
    ← integrableOn_univ, ← Set.union_compl_self (Set.Ioo (-1 : ℝ) 1)]
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ min (x ^ 2) 1 * ψ x) volume :=
    (((continuous_pow 2).min continuous_const).measurable.mul hψ_meas).aestronglyMeasurable
  refine IntegrableOn.union ?_ ?_
  · refine ((integrableOn_abs_rpow_Ioo_neg_one_one (p := 1 - β) (by linarith)).const_mul C).mono'
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x _ hx0
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg x) zero_le_one) (hψ_nonneg x))]
    exact (mul_le_mul ((min_le_left _ _).trans_eq (sq_abs x).symm) (hψ_bound x hx0)
      (hψ_nonneg x) (sq_nonneg _)).trans_eq (mul_sq_div_rpow_of_pos (abs_pos.mpr hx0))
  · refine ((integrableOn_abs_rpow_compl_Ioo_neg_one_one (p := -(1 + β))
      (by linarith)).const_mul C).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with x hx
    have hx_ne : x ≠ 0 := fun h ↦ hx (by simp [h])
    rw [Real.norm_of_nonneg (mul_nonneg (le_min (sq_nonneg x) zero_le_one) (hψ_nonneg x))]
    exact (mul_le_mul (min_le_right _ _) (hψ_bound x hx_ne) (hψ_nonneg x) zero_le_one).trans_eq
      (by rw [one_mul, div_eq_mul_inv, ← Real.rpow_neg (abs_nonneg x)])

/-- A symmetric Borel Lévy measure on `ℝ` with density `ψ(x) ≤ C / |x| ^ (1 + β)` (`C > 0`,
`0 < β < 2`) satisfies Rajput–Rosiński conditions `(i)`–`(iii)` for every measurable kernel
`f ∈ L^β(ℝ^d)`. -/
theorem rajputRosinski_of_symmetric_power_density {d : ℕ} {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ x, 0 ≤ ψ x) (hψ_symm : ∀ x, ψ (-x) = ψ x) {C β : ℝ} (hC : 0 < C)
    (hβ0 : 0 < β) (hβ2 : β < 2) (hψ_bound : ∀ x ≠ 0, ψ x ≤ C / |x| ^ (1 + β))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_rpow : Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦ |f s| ^ β) volume) :
    let ν := volume.withDensity (fun x ↦ ENNReal.ofReal (ψ x))
    IsLevyMeasureReal ν ∧ rajputRosinskiCondI d ν f ∧
      rajputRosinskiCondII d ν f ∧ rajputRosinskiCondIII d ν f := by
  intro ν
  have hν_tail {r : ℝ} (hr : 0 < r) :
      ν {x : ℝ | r ≤ |x|} ≤ ENNReal.ofReal ((2 * C / β) * r ^ (-β)) := by
    rw [show {x : ℝ | r ≤ |x|} = Set.Iic (-r) ∪ Set.Ici r from
      Set.ext fun x ↦ by simp [le_abs, le_neg, or_comm],
      withDensity_apply _ (measurableSet_Iic.union measurableSet_Ici)]
    have hIoi :
        ∫⁻ x in Set.Ioi r, ENNReal.ofReal (ψ x) ≤ ENNReal.ofReal ((C / β) * r ^ (-β)) := by
      have hbd : ∀ x ∈ Set.Ioi r, ψ x ≤ C * x ^ (-(1 + β)) := fun x hx ↦
        (hψ_bound x (hr.trans hx).ne').trans_eq
          (by rw [abs_of_pos (hr.trans hx), div_eq_mul_inv, ← Real.rpow_neg (hr.trans hx).le])
      have hint_ψ : IntegrableOn ψ (Set.Ioi r) volume :=
        ((integrableOn_Ioi_rpow_of_lt (a := -(1 + β)) (by linarith) hr).const_mul C).mono'
          hψ_meas.aestronglyMeasurable.restrict (ae_restrict_of_forall_mem measurableSet_Ioi
            fun x hx ↦ by rw [Real.norm_of_nonneg (hψ_nonneg x)]; exact hbd x hx)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_ψ (ae_of_all _ hψ_nonneg)]
      refine ENNReal.ofReal_le_ofReal ((setIntegral_mono_on hint_ψ
        ((integrableOn_Ioi_rpow_of_lt (a := -(1 + β)) (by linarith) hr).const_mul C)
        measurableSet_Ioi hbd).trans ?_)
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (a := -(1 + β)) (by linarith) hr,
        show -(1 + β) + 1 = -β by ring, div_neg, neg_div, neg_neg]
      ring_nf
      exact le_rfl
    have hIci :
        ∫⁻ x in Set.Ici r, ENNReal.ofReal (ψ x) = ∫⁻ x in Set.Ioi r, ENNReal.ofReal (ψ x) := by
      rw [Measure.restrict_congr_set (s := Set.Ici r) (t := Set.Ioi r)
        (Filter.eventuallyEqSet_iff.mpr (Filter.Eventually.mono
          (compl_mem_ae_iff.mpr (measure_singleton r))
          fun _ hx ↦ ⟨fun h ↦ lt_of_le_of_ne h (Ne.symm hx), le_of_lt⟩))]
    have hIic :
        ∫⁻ x in Set.Iic (-r), ENNReal.ofReal (ψ x) = ∫⁻ x in Set.Ici r, ENNReal.ofReal (ψ x) := by
      rw [← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun x ↦ ENNReal.ofReal (ψ x)) (Set.Ici r),
        show Neg.neg ⁻¹' Set.Ici r = Set.Iic (-r) by ext x; simp]
      exact setLIntegral_congr_fun measurableSet_Iic fun x _ ↦ by simp [hψ_symm x]
    have hnn : 0 ≤ (C / β) * r ^ (-β) :=
      mul_nonneg (div_nonneg hC.le hβ0.le) (Real.rpow_nonneg hr.le _)
    exact (lintegral_union_le _ _ _).trans
      ((add_le_add (hIic ▸ hIci ▸ hIoi) (hIci ▸ hIoi)).trans_eq
        (by rw [← ENNReal.ofReal_add hnn hnn]; congr 1; ring))
  have hI : rajputRosinskiCondI d ν f := by
    rw [rajputRosinskiCondI_def]
    refine (integrable_zero (EuclideanSpace ℝ (Fin d)) ℝ volume).congr (ae_of_all _ fun s ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hfs : f s = 0
    · simp [hfs]
    · have hbox (a b : ℝ) : ∫ x in {x : ℝ | a ≤ |x| ∧ |x| ≤ b}, x ∂ν = 0 :=
        setIntegral_eq_zero_of_symmetric_density hψ_symm
          ((measurableSet_le measurable_const continuous_abs.measurable).inter
            (measurableSet_le continuous_abs.measurable measurable_const))
          (fun x ↦ by simp [abs_neg])
      simp [hbox 1 (|f s|⁻¹), hbox (|f s|⁻¹) 1]
  have hII : rajputRosinskiCondII d ν f := by
    rw [rajputRosinskiCondII_def]
    have hcoeff_nn : 0 ≤ 2 * C / β := div_nonneg (mul_nonneg zero_le_two hC.le) hβ0.le
    refine (lintegral_mono fun s ↦ ?_).trans_lt (hf_rpow.const_mul (2 * C / β)).hasFiniteIntegral
    have hnn : 0 ≤ (2 * C / β) * |f s| ^ β :=
      mul_nonneg hcoeff_nn (Real.rpow_nonneg (abs_nonneg _) _)
    rw [← ofReal_norm, Real.norm_of_nonneg hnn]
    by_cases hfs : f s = 0
    · have hempty : {x : ℝ | 1 ≤ |f s| * |x|} = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦ by
          simp only [Set.mem_ofPred_eq, hfs, abs_zero, zero_mul] at hx
          linarith
      simp [hempty]
    · have hset : {x : ℝ | 1 ≤ |f s| * |x|} = {x : ℝ | |f s|⁻¹ ≤ |x|} := by
        ext x
        simpa [mul_comm] using (inv_le_iff_one_le_mul₀' (abs_pos.mpr hfs)).symm
      rw [hset]
      refine (hν_tail (inv_pos.mpr (abs_pos.mpr hfs))).trans_eq ?_
      rw [Real.inv_rpow (abs_nonneg _), Real.rpow_neg (abs_nonneg _), inv_inv]
  have hball {r : ℝ} (hr : 0 < r) :
      IntegrableOn (fun x : ℝ ↦ x ^ 2) {x : ℝ | |x| < r} ν ∧
        0 ≤ (∫ x in {x : ℝ | |x| < r}, x ^ 2 ∂ν) ∧
        (∫ x in {x : ℝ | |x| < r}, x ^ 2 ∂ν) ≤ (2 * C / (2 - β)) * r ^ (2 - β) := by
    have hset : {x : ℝ | |x| < r} = Set.Ioo (-r) r := by ext x; simp [abs_lt]
    have hpos : IntegrableOn (fun x : ℝ ↦ C * x ^ (1 - β)) (Set.Ioo 0 r) volume :=
      ((intervalIntegral.integrableOn_Ioo_rpow_iff hr).mpr (by linarith)).const_mul C
    have hbd_pos : ∀ x ∈ Set.Ioo 0 r, x ^ 2 * ψ x ≤ C * x ^ (1 - β) := fun x hx ↦
      (mul_le_mul_of_nonneg_left (hψ_bound x hx.1.ne') (sq_nonneg x)).trans_eq
        (by rw [abs_of_pos hx.1]; exact mul_sq_div_rpow_of_pos hx.1)
    have hint_pos : IntegrableOn (fun x : ℝ ↦ x ^ 2 * ψ x) (Set.Ioo 0 r) volume := hpos.mono'
      (((continuous_pow 2).measurable.mul hψ_meas).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg x) (hψ_nonneg x))]; exact hbd_pos x hx)
    have hint_Ioo := integrableOn_Ioo_neg_of_even (fun x ↦ by simp [hψ_symm x]) hint_pos
    have hres : ν.restrict (Set.Ioo (-r) r) =
        (volume.restrict (Set.Ioo (-r) r)).withDensity (fun x ↦ ENNReal.ofReal (ψ x)) := by
      ext s hs
      rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_Ioo),
        withDensity_apply _ hs, Measure.restrict_restrict hs, Set.inter_comm]
    refine ⟨by
      rw [hset, IntegrableOn, hres, integrable_withDensity_iff hψ_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      exact hint_Ioo.congr_fun
        (fun x _ ↦ by rw [ENNReal.toReal_ofReal (hψ_nonneg x)]) measurableSet_Ioo,
      setIntegral_nonneg (measurableSet_lt continuous_abs.measurable measurable_const)
        fun _ _ ↦ sq_nonneg _, ?_⟩
    have hset_int : (∫ x in Set.Ioo (-r) r, x ^ 2 ∂ν) = ∫ x in Set.Ioo (-r) r, x ^ 2 * ψ x := by
      rw [hres, show (fun x ↦ ENNReal.ofReal (ψ x)) =
          fun x ↦ ((Real.toNNReal (ψ x) : ℝ≥0) : ℝ≥0∞) from rfl,
        integral_withDensity_eq_integral_smul hψ_meas.real_toNNReal]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hψ_nonneg x), mul_comm])
    have hneg_eq : (∫ x in Set.Ioo (-r) 0, x ^ 2 * ψ x) = ∫ x in Set.Ioo 0 r, x ^ 2 * ψ x := by
      rw [← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
        (Homeomorph.neg ℝ).measurableEmbedding (fun x ↦ x ^ 2 * ψ x) (Set.Ioo 0 r),
        show Neg.neg ⁻¹' Set.Ioo 0 r = Set.Ioo (-r) 0 by ext x; simp]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by simp [hψ_symm x]
    have hpos_le : (∫ x in Set.Ioo 0 r, x ^ 2 * ψ x) ≤ (C / (2 - β)) * r ^ (2 - β) := by
      refine (setIntegral_mono_on hint_pos hpos measurableSet_Ioo hbd_pos).trans ?_
      rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hr.le,
        integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - β)), Real.zero_rpow (by linarith),
        show (1 - β) + 1 = 2 - β by ring, sub_zero]
      ring_nf
      exact le_rfl
    rw [hset, hset_int, setIntegral_congr_set (ae_eq_Ioo_split r), setIntegral_union
      (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ioo (-r) 0)
        (h2 : _ ∈ Set.Ioo 0 r) ↦ h1.2.not_gt h2.1)
      measurableSet_Ioo (hint_Ioo.mono_set (Set.Ioo_subset_Ioo_right hr.le)) hint_pos, hneg_eq]
    linarith [show 2 * ((C / (2 - β)) * r ^ (2 - β)) = (2 * C / (2 - β)) * r ^ (2 - β) by ring]
  have hIII : rajputRosinskiCondIII d ν f := by
    rw [rajputRosinskiCondIII_def]
    have hintIII :=
      rajputRosinskiCondIII_of_ball_bound (C := 2 * C / (2 - β)) hf_meas hβ0 hf_rpow hball
    refine (lintegral_mono fun s ↦ ?_).trans_lt hintIII.hasFiniteIntegral
    by_cases hfs : f s = 0
    · simp [hfs]
    · have hr : 0 < |f s|⁻¹ := inv_pos.mpr (abs_pos.mpr hfs)
      have hb := hball hr
      have hset : {x : ℝ | |x| * |f s| < 1} = {x : ℝ | |x| < |f s|⁻¹} := by
        ext x
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← one_div, lt_div_iff₀ (abs_pos.mpr hfs)]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hfs), hset,
        ← ofReal_integral_eq_lintegral_ofReal hb.1 (ae_of_all _ fun _ ↦ sq_nonneg _),
        ← ENNReal.ofReal_mul (sq_nonneg _), ← ofReal_norm,
        Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hb.2.1)]
  exact ⟨isLevyMeasureReal_of_power_density hψ_meas hψ_nonneg hβ0 hβ2 hψ_bound, hI, hII, hIII⟩

/-- Any measurable kernel `f : ℝ^d → ℝ` (`1 ≤ d`) bounded off `0` by the two-regime power-law
envelope `K * (‖x‖^γ 1_{‖x‖ < 1} + ‖x‖^{-α} 1_{1 ≤ ‖x‖})` with `-(d : ℝ) < γ * β` and
`(d : ℝ) < α * β` satisfies `∫ |f x|^β dx < ∞`. -/
theorem integrable_rpow_of_power_envelope {d : ℕ} (hd : 1 ≤ d)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {K α β γ : ℝ} (hK : 0 ≤ K) (hβ0 : 0 < β) (hαβ : (d : ℝ) < α * β) (hγβ : -(d : ℝ) < γ * β)
    (henv : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      |f x| ≤ K * (({x | ‖x‖ < 1}.indicator (fun x ↦ ‖x‖ ^ γ) x) +
        ({x | 1 ≤ ‖x‖}.indicator (fun x ↦ ‖x‖ ^ (-α)) x))) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ |f x| ^ β) volume := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨((continuous_abs.measurable.comp hf_meas).pow_const β).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ x : EuclideanSpace ℝ (Fin d), ‖|f x| ^ β‖ₑ) =
      ∫⁻ x : EuclideanSpace ℝ (Fin d), ENNReal.ofReal (|f x| ^ β) from lintegral_congr fun x ↦ by
    rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]]
  let c_d : ℝ≥0∞ := ENNReal.ofReal (√π ^ d / Real.Gamma ((d : ℝ) / 2 + 1))
  have hc_lt : c_d < ⊤ := ENNReal.ofReal_lt_top
  have h_rpow_ofReal {x : EuclideanSpace ℝ (Fin d)} {p : ℝ} (hfx : |f x| ≤ K * ‖x‖ ^ p) :
      ENNReal.ofReal (|f x| ^ β) ≤ ENNReal.ofReal (K ^ β * ‖x‖ ^ (p * β)) :=
    ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (abs_nonneg _) hfx hβ0.le).trans_eq (by
      rw [Real.mul_rpow hK (Real.rpow_nonneg (norm_nonneg _) _),
        ← Real.rpow_mul (norm_nonneg _)]))
  have houter :
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | 1 ≤ ‖x‖}, ENNReal.ofReal (|f x| ^ β)) < ⊤ := by
    refine lintegral_ball_annulus_iUnion_lt_top (M := K ^ β) (p := -α * β) (q := d)
      (B := ENNReal.ofReal 2 ^ d * c_d)
      (r₁ := fun n ↦ (2 : ℝ) ^ (n + 1)) (r₂ := fun n ↦ (2 : ℝ) ^ n)
      (Real.rpow_nonneg hK _) (by linarith)
      (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) hc_lt)
      (fun x hx ↦ by
        obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_two_annulus hx
        exact Set.mem_iUnion.mpr ⟨k, by
          simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]; exact ⟨hk2, hk1⟩⟩)
      (fun n x hx ↦ ?_) (fun n ↦ ?_)
    · simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] at hx
      have hge : 1 ≤ ‖x‖ := (one_le_pow₀ (by norm_num)).trans hx.2
      have hx0 : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hge)
      refine (h_rpow_ofReal (by simpa [not_lt.mpr hge, hge] using henv x hx0)).trans
        (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hx.2 (by nlinarith))
          (Real.rpow_nonneg hK _)).trans_eq ?_))
      rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num), mul_comm (n : ℝ),
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    · rw [pow_succ, ENNReal.ofReal_mul (by positivity), mul_pow, ENNReal.ofReal_pow (by norm_num),
        ENNReal.ofReal_ofNat, ← pow_mul, mul_comm n d, Real.rpow_natCast,
        ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, ← pow_mul]
      simp [c_d, mul_assoc, mul_left_comm, mul_comm]
  have hinner :
      (∫⁻ x in {x : EuclideanSpace ℝ (Fin d) | ‖x‖ < 1}, ENNReal.ofReal (|f x| ^ β)) < ⊤ := by
    have hne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin d), x ≠ 0 :=
      compl_mem_ae_iff.mpr (measure_singleton _)
    rcases le_or_gt 0 (γ * β) with hgb | hgb
    · rw [show {x : EuclideanSpace ℝ (Fin d) | ‖x‖ < 1} = Metric.ball 0 1 from
        Set.ext fun x ↦ by simp [dist_zero_right]]
      refine (setLIntegral_mono_ae' (g := fun _ ↦ ENNReal.ofReal (K ^ β))
        Metric.isOpen_ball.measurableSet ?_).trans_lt ?_
      · filter_upwards [hne0] with x hx0 hx
        simp only [Metric.mem_ball, dist_zero_right] at hx
        refine (h_rpow_ofReal (by simpa [hx, not_le.mpr hx] using henv x hx0)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        simpa using mul_le_mul_of_nonneg_left
          (Real.rpow_le_one (norm_nonneg _) hx.le hgb) (Real.rpow_nonneg hK _)
      · rw [setLIntegral_const, EuclideanSpace.volume_ball (Fin d) 0 1]
        simp only [ENNReal.ofReal_one, one_pow, one_mul, Fintype.card_fin]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hc_lt
    · rw [Measure.restrict_congr_set (s := {x : EuclideanSpace ℝ (Fin d) | ‖x‖ < 1})
        (t := {x : EuclideanSpace ℝ (Fin d) | ‖x‖ < 1} \ {(0 : EuclideanSpace ℝ (Fin d))})
        (Filter.eventuallyEqSet_iff.mpr (hne0.mono fun _ hx ↦ ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩))]
      refine lintegral_ball_annulus_iUnion_lt_top (M := K ^ β * (2 : ℝ) ^ (-γ * β))
        (p := -γ * β) (q := -(d : ℝ)) (B := c_d)
        (r₁ := fun n ↦ (2 : ℝ)⁻¹ ^ n) (r₂ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1))
        (mul_nonneg (Real.rpow_nonneg hK _) (Real.rpow_nonneg (by norm_num) _))
        (by linarith) hc_lt
        (fun x hx ↦ ?_) (fun n x hx ↦ ?_) (fun n ↦ ?_)
      · simp only [Set.mem_sdiff, mem_ofPred_eq, mem_singleton_iff] at hx
        have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
        obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_two_annulus ((one_le_inv₀ hpos).mpr hx.1.le)
        have hk1' : ‖x‖ ≤ (2 : ℝ)⁻¹ ^ k := by
          simpa [inv_pow] using inv_anti₀ (by positivity) hk1
        have hk2' : (2 : ℝ)⁻¹ ^ (k + 1) < ‖x‖ := by
          simpa [inv_pow] using
            (inv_lt_inv₀ (pow_pos (by norm_num) (k + 1)) (inv_pos.mpr hpos)).mpr hk2
        rcases lt_or_eq_of_le hk1' with hlt | heq
        · exact Set.mem_iUnion.mpr ⟨k, by
            simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
            exact ⟨hlt, hk2'.le⟩⟩
        · cases k with
          | zero => simp at heq; linarith [hx.1]
          | succ m => exact Set.mem_iUnion.mpr ⟨m, by
              simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt]
              exact ⟨heq ▸ pow_lt_pow_right_of_lt_one₀ (by positivity) (by norm_num)
                (Nat.lt_succ_self m), heq.ge⟩⟩
      · simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt] at hx
        have hlt1 : ‖x‖ < 1 := hx.1.trans_le (pow_le_one₀ (by positivity) (by norm_num))
        have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx.2)
        refine (h_rpow_ofReal (by simpa [hlt1, not_le.mpr hlt1] using henv x hx0)).trans
          (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by positivity) hx.2 hgb.le)
            (Real.rpow_nonneg hK _)).trans_eq ?_))
        rw [inv_pow, ← Real.rpow_natCast (2 : ℝ) (n + 1), Real.inv_rpow (by positivity),
          ← Real.rpow_neg (by positivity), ← Real.rpow_mul (by positivity), Nat.cast_add,
          Nat.cast_one, show ((n : ℝ) + 1) * -(γ * β) = (-γ * β) + (-γ * β) * (n : ℝ) by ring,
          Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-γ * β)) n,
          ← Real.rpow_mul (by positivity)]
        ring
      · rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), mul_comm,
          ← pow_mul, mul_comm n d, pow_mul, inv_pow, ← Real.rpow_natCast (2 : ℝ) d,
          ← Real.rpow_neg (by norm_num)]
  rw [← setLIntegral_univ, show (Set.univ : Set (EuclideanSpace ℝ (Fin d))) =
      {x | ‖x‖ < 1} ∪ {x | 1 ≤ ‖x‖} by ext x; simp [lt_or_ge]]
  exact (lintegral_union_le _ _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hinner, houter⟩)

/-- A symmetric Borel Lévy measure on `ℝ` with density `ψ(x) ≤ C / |x| ^ (1 + β)` (`C > 0`,
`0 < β < 2`) and a measurable kernel `f : ℝ^d → ℝ` (`1 ≤ d`) bounded off `0` by a two-regime
power-law envelope (`(d : ℝ) < α * β`, `-(d : ℝ) < γ * β`) satisfy Rajput–Rosiński conditions
`(i)`–`(iii)`. -/
theorem rajputRosinski_of_power_envelope {d : ℕ} (hd : 1 ≤ d) {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    (hψ_nonneg : ∀ x, 0 ≤ ψ x) (hψ_symm : ∀ x, ψ (-x) = ψ x) {C β : ℝ} (hC : 0 < C)
    (hβ0 : 0 < β) (hβ2 : β < 2) (hψ_bound : ∀ x ≠ 0, ψ x ≤ C / |x| ^ (1 + β))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    {K α γ : ℝ} (hK : 0 ≤ K) (hαβ : (d : ℝ) < α * β) (hγβ : -(d : ℝ) < γ * β)
    (henv : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 →
      |f x| ≤ K * (({x | ‖x‖ < 1}.indicator (fun x ↦ ‖x‖ ^ γ) x) +
        ({x | 1 ≤ ‖x‖}.indicator (fun x ↦ ‖x‖ ^ (-α)) x))) :
    let ν := volume.withDensity (fun x ↦ ENNReal.ofReal (ψ x))
    IsLevyMeasureReal ν ∧ rajputRosinskiCondI d ν f ∧
      rajputRosinskiCondII d ν f ∧ rajputRosinskiCondIII d ν f :=
  rajputRosinski_of_symmetric_power_density hψ_meas hψ_nonneg hψ_symm hC hβ0 hβ2 hψ_bound hf_meas
    (integrable_rpow_of_power_envelope hd hf_meas hK hβ0 hαβ hγβ henv)

end PowerDensity

end Papers.arxiv_2407_06806
