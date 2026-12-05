module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.InterpolationNecessity

import TauCeti.MeasureTheory.Function.Lp.Multiplication

/-!
# Critical-Lattice Interpolation, Uniqueness, and Sharpness Counterexamples

Formalization of the critical vertical lattice `Z₀ = vertStripLattice 0 1 = {i k : k ∈ ℤ}` for
`\mathcal{F}_{2,0}^\pi(\mathbb{C}/\mathbb{Z})` (`α = π`, `ν = 0`):
1. The positive `1`-periodic Gaussian periodization `criticalGaussianPeriodization` induces a
   self-adjoint topological linear automorphism `criticalLatticeMult` on `QuasiPeriodicL2 0`
   mapping the orthonormal exponential basis `quasiPeriodicModeBasis 0` onto the theta-Gabor system
   `thetaGaborFamily 0 Z₀`.
2. Consequently `thetaGaborFamily 0 Z₀` is a Riesz basis (hence both a Riesz sequence and a
   Hilbert frame) in `QuasiPeriodicL2 0`, so `Z₀` is BOTH an interpolating set and a uniqueness set
   for `CylinderFockSpace Real.pi 0` with `D⁺(Z₀) = 1 = π / π`.
3. This gives compiling counterexamples refuting:
   - the unrestricted non-uniqueness / positivity claim of Lemma 8 (`L1449`–`L1462`), and
   - the strict inequality `D⁺(Z) < α / π` in Theorem 7 (`L1539`–`L1543`),
     Theorem 2 (`L599`–`L603`), and Corollary 2 (`L622`–`L626`).

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Critical-lattice Riesz basis / interpolation (`α = π`, `ν = 0`):
  `criticalLattice_isRieszBasis_thetaGabor`, `criticalLattice_isCylinderFockInterpolatingSet`,
  `criticalLattice_eq_zero_of_eq_zero_on`.
- Source discrepancy counterexamples (`L599`–`L603`, `L622`–`L626`, `L1449`–`L1462`,
  `L1539`–`L1543`):
  `not_lemma8_uniqueness_at_criticalLattice`, `not_lemma8_interpDist_pos_at_criticalLattice`,
  `not_theorem7_strict_upperBeurlingDensity`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex Gabor
open scoped Real ENNReal NNReal ComplexConjugate Pointwise lp

namespace Papers.arxiv_2412_21094

/-! ### 1. Positive `1`-Periodic Gaussian Periodization `θ₀(t)` -/

/-- `1`-periodic Gaussian periodization
`θ₀(t) = ∑' m : ℤ, 2^{1/4} exp (-π (t - m)²)` arising from the critical lattice
`Z₀ = vertStripLattice 0 1` at `ν = 0`. -/
@[expose] def criticalGaussianPeriodization (t : ℝ) : ℝ :=
  ∑' m : ℤ, (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t - (m : ℝ)) ^ 2)

/-- Definitional equation for `criticalGaussianPeriodization`. -/
theorem criticalGaussianPeriodization_def (t : ℝ) :
    criticalGaussianPeriodization t =
      ∑' m : ℤ, (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t - (m : ℝ)) ^ 2) := rfl

private lemma summable_exp_neg_half_pi_sq :
    Summable (fun m : ℤ ↦ Real.exp (-(Real.pi / 2) * (m : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-(Real.pi / 2) * (n : ℝ))) := by
    have heq : (fun n : ℕ ↦ Real.exp (-(Real.pi / 2) * (n : ℝ))) =
        fun n : ℕ ↦ (Real.exp (-(Real.pi / 2))) ^ n :=
      funext fun n ↦ by rw [← Real.exp_nat_mul]; ring_nf
    rw [heq]
    exact summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  have habs : Summable (fun k : ℤ ↦ Real.exp (-(Real.pi / 2) * |(k : ℝ)|)) :=
    summable_int_iff_summable_nat_and_neg.mpr
      ⟨by simpa only [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat,
       by simpa only [Int.cast_neg, Int.cast_natCast, abs_neg,
         abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)] using hnat⟩
  refine habs.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) fun k ↦ Real.exp_le_exp.mpr ?_
  have hle : |(k : ℝ)| ≤ (k : ℝ) ^ 2 := by
    rw [← sq_abs (k : ℝ)]
    by_cases hk0 : k = 0
    · simp [hk0]
    · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      nlinarith
  nlinarith [Real.pi_pos]

private lemma criticalGaussianPeriodization_term_le (t : ℝ) (m : ℤ) :
    (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t - (m : ℝ)) ^ 2) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (Real.pi * t ^ 2) *
        Real.exp (-(Real.pi / 2) * (m : ℝ) ^ 2) := by
  have hsq : (m : ℝ) ^ 2 / 2 - t ^ 2 ≤ (t - (m : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (2 * t - (m : ℝ))]
  rw [mul_assoc ((2 : ℝ) ^ (1 / 4 : ℝ)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith [Real.pi_pos]

private lemma summable_criticalGaussianPeriodization (t : ℝ) :
    Summable (fun m : ℤ ↦ (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (t - (m : ℝ)) ^ 2)) :=
  (summable_exp_neg_half_pi_sq.mul_left
    ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (Real.pi * t ^ 2))).of_nonneg_of_le
    (fun _ ↦ by positivity) (criticalGaussianPeriodization_term_le t)

/-- `1`-periodicity `criticalGaussianPeriodization (t + 1) = criticalGaussianPeriodization t`. -/
theorem criticalGaussianPeriodization_add_one (t : ℝ) :
    criticalGaussianPeriodization (t + 1) = criticalGaussianPeriodization t := by
  rw [criticalGaussianPeriodization_def, criticalGaussianPeriodization_def,
    ← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
  congr 3; ring

/-- Integer shift invariance
`criticalGaussianPeriodization (t + k) = criticalGaussianPeriodization t`. -/
theorem criticalGaussianPeriodization_add_int (t : ℝ) (k : ℤ) :
    criticalGaussianPeriodization (t + (k : ℝ)) = criticalGaussianPeriodization t := by
  rw [criticalGaussianPeriodization_def, criticalGaussianPeriodization_def,
    ← (Equiv.addRight k).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.coe_addRight, Int.cast_add]
  congr 3; ring

/-- Continuity of `criticalGaussianPeriodization` on `ℝ`. -/
@[fun_prop]
theorem continuous_criticalGaussianPeriodization : Continuous criticalGaussianPeriodization := by
  rw [continuous_iff_continuousAt]; intro t₀
  let R : ℝ := |t₀| + 1
  have hIcc_cont : Continuous (fun u : Icc (t₀ - 1) (t₀ + 1) ↦
      criticalGaussianPeriodization u.1) := by
    simp_rw [criticalGaussianPeriodization_def]
    refine continuous_tsum (fun m ↦ by fun_prop)
      (summable_exp_neg_half_pi_sq.mul_left ((2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (Real.pi * R ^ 2)))
      fun m u ↦ ?_
    have hu_abs : |u.1| ≤ R := by
      have hu1 := u.2.1; have hu2 := u.2.2
      rw [abs_le]; constructor <;> linarith [neg_le_abs t₀, le_abs_self t₀]
    have hu_sq : u.1 ^ 2 ≤ R ^ 2 := by
      rw [← sq_abs u.1]; exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
    have hterm := criticalGaussianPeriodization_term_le u.1 m
    rw [Real.norm_of_nonneg (by positivity)]
    refine hterm.trans ?_
    gcongr
  exact (continuousOn_iff_continuous_domRestrict.mpr hIcc_cont).continuousAt
    (Icc_mem_nhds (by linarith) (by linarith))

private def criticalMultLo : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi)

private def criticalMultHi : ℝ :=
  (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp Real.pi *
    ∑' m : ℤ, Real.exp (-(Real.pi / 2) * (m : ℝ) ^ 2)

private lemma criticalMultLo_pos : 0 < criticalMultLo := by
  dsimp only [criticalMultLo]; positivity

private lemma criticalGaussianPeriodization_bounds (t : ℝ) :
    criticalMultLo ≤ criticalGaussianPeriodization t ∧
      criticalGaussianPeriodization t ≤ criticalMultHi := by
  let u : ℝ := t - (⌊t⌋ : ℝ)
  have hu : u ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩
  have hper : criticalGaussianPeriodization t = criticalGaussianPeriodization u := by
    have heq : t = u + (⌊t⌋ : ℝ) := by dsimp only [u]; ring
    rw [heq]; exact criticalGaussianPeriodization_add_int u ⌊t⌋
  rw [hper, criticalGaussianPeriodization_def]
  have hu_sq : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  refine ⟨?_, ?_⟩
  · have hle0 := (summable_criticalGaussianPeriodization u).le_tsum (0 : ℤ)
      (fun _ _ ↦ by positivity)
    refine le_trans ?_ hle0
    dsimp only [criticalMultLo]
    rw [Int.cast_zero, sub_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos]))
      (by positivity)
  · have hterm : ∀ m : ℤ,
        (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (u - (m : ℝ)) ^ 2) ≤
          (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp Real.pi *
            Real.exp (-(Real.pi / 2) * (m : ℝ) ^ 2) := fun m ↦
      (criticalGaussianPeriodization_term_le u m).trans (by
        gcongr
        nlinarith [Real.pi_pos, hu_sq])
    calc ∑' m : ℤ, (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp (-Real.pi * (u - (m : ℝ)) ^ 2)
        ≤ ∑' m : ℤ, (2 : ℝ) ^ (1 / 4 : ℝ) * Real.exp Real.pi *
            Real.exp (-(Real.pi / 2) * (m : ℝ) ^ 2) :=
          (summable_criticalGaussianPeriodization u).tsum_le_tsum hterm
            (summable_exp_neg_half_pi_sq.mul_left _)
      _ = criticalMultHi := tsum_mul_left

private lemma criticalGaussianPeriodization_pos (t : ℝ) :
    0 < criticalGaussianPeriodization t :=
  criticalMultLo_pos.trans_le (criticalGaussianPeriodization_bounds t).1

/-! ### 2. Multiplication Automorphism `M_θ` on `QuasiPeriodicL2 0` -/

private def criticalMultSym : Lp ℂ ∞ (volume.restrict (Ico (0 : ℝ) 1)) :=
  (memLp_top_of_bound
    (Complex.continuous_ofReal.comp continuous_criticalGaussianPeriodization).aestronglyMeasurable
    criticalMultHi (.of_forall fun t ↦ by
      dsimp only [Function.comp_def]
      rw [Complex.norm_real, Real.norm_of_nonneg (criticalGaussianPeriodization_pos t).le]
      exact (criticalGaussianPeriodization_bounds t).2)).toLp
    (fun t : ℝ ↦ (criticalGaussianPeriodization t : ℂ))

private def criticalMultInvSym : Lp ℂ ∞ (volume.restrict (Ico (0 : ℝ) 1)) :=
  (memLp_top_of_bound
    ((Complex.continuous_ofReal.comp continuous_criticalGaussianPeriodization).inv₀ fun t ↦
      Complex.ofReal_ne_zero.mpr (criticalGaussianPeriodization_pos t).ne').aestronglyMeasurable
    criticalMultLo⁻¹ (.of_forall fun t ↦ by
      dsimp only [Pi.inv_apply, Function.comp_def]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (criticalGaussianPeriodization_pos t).le]
      exact inv_anti₀ criticalMultLo_pos (criticalGaussianPeriodization_bounds t).1)).toLp
    (fun t : ℝ ↦ ((criticalGaussianPeriodization t : ℂ)⁻¹))

private lemma coeFn_criticalMultSym :
    (⇑criticalMultSym : ℝ → ℂ) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun t : ℝ ↦ (criticalGaussianPeriodization t : ℂ) :=
  MemLp.coeFn_toLp _

private lemma coeFn_criticalMultInvSym :
    (⇑criticalMultInvSym : ℝ → ℂ) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun t : ℝ ↦ (criticalGaussianPeriodization t : ℂ)⁻¹ :=
  MemLp.coeFn_toLp _

private lemma criticalMultOp_comp_inv :
    Lp.multiplicationOperator (E := ℂ) criticalMultSym ∘L
      Lp.multiplicationOperator (E := ℂ) criticalMultInvSym = ContinuousLinearMap.id ℂ _ := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(criticalMultSym * criticalMultInvSym) : ℝ → ℂ) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun _ : ℝ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul criticalMultSym criticalMultInvSym,
      coeFn_criticalMultSym, coeFn_criticalMultInvSym] with t hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (criticalGaussianPeriodization_pos t).ne')]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

private lemma criticalMultInvOp_comp :
    Lp.multiplicationOperator (E := ℂ) criticalMultInvSym ∘L
      Lp.multiplicationOperator (E := ℂ) criticalMultSym = ContinuousLinearMap.id ℂ _ := by
  rw [Lp.multiplicationOperator_comp_multiplicationOperator]
  have hm : (⇑(criticalMultInvSym * criticalMultSym) : ℝ → ℂ) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun _ : ℝ ↦ (1 : ℂ) := by
    filter_upwards [Lp.coeFn_mul criticalMultInvSym criticalMultSym,
      coeFn_criticalMultInvSym, coeFn_criticalMultSym] with t hmul h1 h2
    rw [hmul, Pi.mul_apply, h1, h2,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (criticalGaussianPeriodization_pos t).ne')]
  rw [Lp.multiplicationOperator_of_ae_eq_const hm, one_smul]

private def criticalMultLpEquiv :
    Lp ℂ 2 (volume.restrict (Ico (0 : ℝ) 1)) ≃L[ℂ] Lp ℂ 2 (volume.restrict (Ico (0 : ℝ) 1)) :=
  ContinuousLinearEquiv.equivOfInverse
    (Lp.multiplicationOperator (E := ℂ) criticalMultSym)
    (Lp.multiplicationOperator (E := ℂ) criticalMultInvSym)
    (fun f ↦ by
      simpa using congrArg (fun T : _ →L[ℂ] _ ↦ T f) criticalMultInvOp_comp)
    (fun f ↦ by
      simpa using congrArg (fun T : _ →L[ℂ] _ ↦ T f) criticalMultOp_comp_inv)

/-- Topological linear automorphism `f ↦ θ₀ * f` on `QuasiPeriodicL2 0`. -/
def criticalLatticeMult : QuasiPeriodicL2 0 ≃L[ℂ] QuasiPeriodicL2 0 :=
  (toIcoLpEquiv 0).toContinuousLinearEquiv.trans
    (criticalMultLpEquiv.trans (toIcoLpEquiv 0).symm.toContinuousLinearEquiv)

private lemma coeFn_criticalLatticeMult_Ico (f : QuasiPeriodicL2 0) :
    (criticalLatticeMult f : ℝ → ℂ) =ᵐ[volume.restrict (Ico (0 : ℝ) 1)]
      fun t : ℝ ↦ (criticalGaussianPeriodization t : ℂ) * f t := by
  have heq : (criticalLatticeMult f).toIcoLp =
      Lp.multiplicationOperator (E := ℂ) criticalMultSym f.toIcoLp := by
    rw [← toIcoLpEquiv_apply (ν := 0) (criticalLatticeMult f)]
    dsimp only [criticalLatticeMult, ContinuousLinearEquiv.trans_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rw [(toIcoLpEquiv 0).apply_symm_apply, toIcoLpEquiv_apply]
    rfl
  filter_upwards [coeFn_coe_Ico (criticalLatticeMult f), coeFn_coe_Ico f,
    Lp.multiplicationOperator_ae criticalMultSym f.toIcoLp, coeFn_criticalMultSym] with
    t h1 h2 hmul hsym
  rw [h1, heq, hmul, hsym, smul_eq_mul, h2]

/-- Self-adjointness `⟪criticalLatticeMult f, g⟫_ℂ = ⟪f, criticalLatticeMult g⟫_ℂ`. -/
theorem inner_criticalLatticeMult_left (f g : QuasiPeriodicL2 0) :
    ⟪criticalLatticeMult f, g⟫_ℂ = ⟪f, criticalLatticeMult g⟫_ℂ := by
  rw [inner_eq_integral_Ico, inner_eq_integral_Ico]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_criticalLatticeMult_Ico f, coeFn_criticalLatticeMult_Ico g] with t hf hg
  rw [hf, hg, map_mul, Complex.conj_ofReal]; ring

/-- Two-sided norm pinching `criticalMultLo * ‖f‖ ≤ ‖criticalLatticeMult f‖ ≤ criticalMultHi * ‖f‖`.
-/
private lemma criticalLatticeMult_norm_pinch (f : QuasiPeriodicL2 0) :
    criticalMultLo * ‖f‖ ≤ ‖criticalLatticeMult f‖ ∧
      ‖criticalLatticeMult f‖ ≤ criticalMultHi * ‖f‖ := by
  have hc_lo := criticalMultLo_pos
  have hc_hi : 0 < criticalMultHi := hc_lo.trans_le
    ((criticalGaussianPeriodization_bounds 0).1.trans (criticalGaussianPeriodization_bounds 0).2)
  have hsq_eq : ‖criticalLatticeMult f‖ ^ 2 =
      ∫ t in Ico (0 : ℝ) 1, criticalGaussianPeriodization t ^ 2 * ‖f t‖ ^ 2 := by
    rw [norm_sq_eq_integral_Ico]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_criticalLatticeMult_Ico f] with t ht
    rw [ht, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (criticalGaussianPeriodization_pos t).le, mul_pow]
  have hint_f : IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Ico (0 : ℝ) 1) :=
    (memLp_Ico_coe f).norm.integrable_sq
  have hint_Mf : IntegrableOn (fun t : ℝ ↦ criticalGaussianPeriodization t ^ 2 * ‖f t‖ ^ 2)
      (Ico (0 : ℝ) 1) := by
    refine Integrable.congr (memLp_Ico_coe (criticalLatticeMult f)).norm.integrable_sq ?_
    filter_upwards [coeFn_criticalLatticeMult_Ico f] with t ht
    rw [ht, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (criticalGaussianPeriodization_pos t).le, mul_pow]
  have hsq_lo : (criticalMultLo * ‖f‖) ^ 2 ≤ ‖criticalLatticeMult f‖ ^ 2 := by
    rw [mul_pow, hsq_eq, norm_sq_eq_integral_Ico, ← integral_const_mul]
    exact setIntegral_mono_on (hint_f.const_mul _) hint_Mf measurableSet_Ico fun t _ ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hc_lo.le (criticalGaussianPeriodization_bounds t).1 2) (sq_nonneg _)
  have hsq_hi : ‖criticalLatticeMult f‖ ^ 2 ≤ (criticalMultHi * ‖f‖) ^ 2 := by
    rw [mul_pow, hsq_eq, norm_sq_eq_integral_Ico, ← integral_const_mul]
    exact setIntegral_mono_on hint_Mf (hint_f.const_mul _) measurableSet_Ico fun t _ ↦
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (criticalGaussianPeriodization_pos t).le
          (criticalGaussianPeriodization_bounds t).2 2) (sq_nonneg _)
  exact ⟨(sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq_lo,
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq_hi⟩

/-- Action of `criticalLatticeMult` on the orthonormal mode basis `quasiPeriodicModeBasis 0`:
`criticalLatticeMult (quasiPeriodicModeBasis 0 k)` equals
`thetaGaborFamily 0 (vertStripLattice 0 1) (k * i)`. -/
theorem criticalLatticeMult_quasiPeriodicModeBasis (k : ℤ) :
    criticalLatticeMult (quasiPeriodicModeBasis 0 k) =
      thetaGaborFamily 0 (vertStripLattice 0 1)
        ⟨(k : ℂ) * Complex.I, mem_vertStripLattice_iff.mpr ⟨k, by simp⟩⟩ := by
  refine QuasiPeriodicL2.ext_ae_Ico ?_
  have htg := coeFn_periodizeQuasiLp_Ico 0
    (MemWienerShiftSpace.timeFreqShift memWienerShiftSpace_gaussianWindow 0 (k : ℝ))
  filter_upwards [coeFn_criticalLatticeMult_Ico (quasiPeriodicModeBasis 0 k),
    coeFn_quasiPeriodicMode_Ico 0 k, htg] with t ht_m ht_mode ht_tg
  have hleft : (criticalLatticeMult (quasiPeriodicModeBasis 0 k) : ℝ → ℂ) t =
      (criticalGaussianPeriodization t : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
    rw [ht_m, quasiPeriodicModeBasis_apply, ht_mode]
    simp only [add_zero, Complex.ofReal_zero]
  have hright : (thetaGaborFamily 0 (vertStripLattice 0 1)
      ⟨(k : ℂ) * Complex.I, mem_vertStripLattice_iff.mpr ⟨k, by simp⟩⟩ : ℝ → ℂ) t =
      (criticalGaussianPeriodization t : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
    rw [thetaGaborFamily_def]
    have hre_im : (((k : ℂ) * Complex.I).re) = 0 ∧ (((k : ℂ) * Complex.I).im) = (k : ℝ) := by
      simp
    have ht_tg' : (periodizeQuasiLp 0 (MemWienerShiftSpace.timeFreqShift
        memWienerShiftSpace_gaussianWindow ((k : ℂ) * Complex.I).re
        ((k : ℂ) * Complex.I).im) : ℝ → ℂ) t =
        periodizeQuasi 0 (timeFreqShiftFun 0 (k : ℝ) gaussianWindow) t := by
      simpa only [hre_im.1, hre_im.2] using ht_tg
    rw [ht_tg', periodizeQuasi_apply, criticalGaussianPeriodization_def, Complex.ofReal_tsum,
      ← tsum_mul_right]
    refine tsum_congr fun m ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((t - (m : ℝ) : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) := by
      have hid : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * ((t - (m : ℝ) : ℝ) : ℂ) +
          ((k * m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
          2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (t : ℂ) := by
        push_cast; ring
      rw [← mul_one (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * _)),
        ← Complex.exp_int_mul_two_pi_mul_I (k * m), ← Complex.exp_add, hid]
    rw [timeFreqShiftFun_apply, gaussianWindow_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, sub_zero,
      Complex.ofReal_intCast] at hexp ⊢
    rw [hexp]
    simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
      Complex.ofReal_sub, neg_mul]
    ring
  exact hleft.trans hright.symm

/-! ### 3. Critical Lattice Riesz Basis, Interpolation, and Uniqueness -/

private def criticalLatticeIndexEquiv : ℤ ≃ ↥(vertStripLattice 0 1) where
  toFun k := ⟨(k : ℂ) * Complex.I, mem_vertStripLattice_iff.mpr ⟨k, by simp⟩⟩
  invFun z := ⌊z.1.im⌋
  left_inv k := by simp
  right_inv z := by
    obtain ⟨k, hk⟩ := mem_vertStripLattice_iff.mp z.2
    ext; simp [hk]

/-- The theta-Gabor system `thetaGaborFamily 0 (vertStripLattice 0 1)` at the critical lattice
`Z₀ = {i k : k ∈ ℤ}` is a Riesz basis of `QuasiPeriodicL2 0`. -/
theorem criticalLattice_isRieszBasis_thetaGabor :
    ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ
      (thetaGaborFamily 0 (vertStripLattice 0 1)) A B := by
  have hc_lo := criticalMultLo_pos
  have hc_lo_le_hi : criticalMultLo ≤ criticalMultHi :=
    (criticalGaussianPeriodization_bounds 0).1.trans (criticalGaussianPeriodization_bounds 0).2
  refine ⟨criticalMultLo ^ 2, criticalMultHi ^ 2, ?_⟩
  rw [← InnerProductSpace.isRieszBasis_comp_equiv_iff criticalLatticeIndexEquiv,
    InnerProductSpace.isRieszBasis_iff]
  have hcomp : (thetaGaborFamily 0 (vertStripLattice 0 1) ∘ criticalLatticeIndexEquiv) =
      fun k : ℤ ↦ criticalLatticeMult (quasiPeriodicModeBasis 0 k) :=
    funext fun k ↦ (criticalLatticeMult_quasiPeriodicModeBasis k).symm
  rw [hcomp]
  constructor
  · refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨by positivity,
      pow_le_pow_left₀ hc_lo.le hc_lo_le_hi 2, fun s c ↦ ?_⟩
    have hsum_vec : ∑ k ∈ s, c k • criticalLatticeMult (quasiPeriodicModeBasis 0 k) =
        criticalLatticeMult (∑ k ∈ s, c k • quasiPeriodicModeBasis 0 k) := by
      rw [map_sum]; refine Finset.sum_congr rfl fun k _ ↦ (map_smul _ _ _).symm
    have horth := (quasiPeriodicModeBasis 0).orthonormal.isRieszSequence
    have hbase : ‖∑ k ∈ s, c k • quasiPeriodicModeBasis 0 k‖ ^ 2 = ∑ k ∈ s, ‖c k‖ ^ 2 := by
      have h1 := horth.le_norm_sum_sq s c; have h2 := horth.norm_sum_sq_le s c
      rw [one_mul] at h1 h2; exact le_antisymm h2 h1
    have hpinch := criticalLatticeMult_norm_pinch (∑ k ∈ s, c k • quasiPeriodicModeBasis 0 k)
    have hsq_lo := pow_le_pow_left₀ (by positivity) hpinch.1 2
    have hsq_hi := pow_le_pow_left₀ (norm_nonneg _) hpinch.2 2
    rw [mul_pow, hbase] at hsq_lo hsq_hi
    rw [hsum_vec]
    exact ⟨hsq_lo, hsq_hi⟩
  · have hd0 : Dense (Submodule.span ℂ (Set.range (quasiPeriodicModeBasis 0)) :
        Set (QuasiPeriodicL2 0)) :=
      Submodule.dense_iff_topologicalClosure_eq_top.mpr (quasiPeriodicModeBasis 0).dense_span
    rw [Metric.dense_iff] at hd0 ⊢
    intro y ε hε
    obtain ⟨x, hdist, hx⟩ := hd0 (criticalLatticeMult.symm y)
      (ε / criticalMultHi) (div_pos hε (hc_lo.trans_le hc_lo_le_hi))
    have hx_mem : criticalLatticeMult x ∈ Submodule.span ℂ
        (Set.range fun k : ℤ ↦ criticalLatticeMult (quasiPeriodicModeBasis 0 k)) := by
      refine Submodule.span_induction
        (fun z ⟨k, hk⟩ ↦ hk ▸ Submodule.subset_span ⟨k, rfl⟩)
        (by simp) (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hx
    refine ⟨criticalLatticeMult x, ?_, hx_mem⟩
    rw [Metric.mem_ball, dist_eq_norm] at hdist ⊢
    calc ‖criticalLatticeMult x - y‖
        = ‖criticalLatticeMult (x - criticalLatticeMult.symm y)‖ := by
          rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
      _ ≤ criticalMultHi * ‖x - criticalLatticeMult.symm y‖ :=
          (criticalLatticeMult_norm_pinch _).2
      _ < criticalMultHi * (ε / criticalMultHi) :=
          mul_lt_mul_of_pos_left hdist (hc_lo.trans_le hc_lo_le_hi)
      _ = ε := mul_div_cancel₀ _ (hc_lo.trans_le hc_lo_le_hi).ne'

/-- At `α = π`, `ν = 0`, the critical vertical lattice `vertStripLattice 0 1 = {i k : k ∈ ℤ}`
is an interpolating set for `CylinderFockSpace Real.pi 0`. -/
theorem criticalLattice_isCylinderFockInterpolatingSet :
    @IsCylinderFockInterpolatingSet Real.pi 0 ⟨Real.pi_pos⟩ (vertStripLattice 0 1) := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hstar : star '' vertStripLattice 0 1 = vertStripLattice 0 1 := by
    ext w; simp only [mem_image, mem_vertStripLattice_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨-n, by simp [conj_I]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(0 : ℂ) + (((1 * ((-n : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I, ⟨-n, rfl⟩,
        by simp [conj_I]⟩
  obtain ⟨A, B, hb⟩ := criticalLattice_isRieszBasis_thetaGabor
  have hriesz : ∃ M : ℝ, RKHS.IsInterpolatingSet (CylinderFockSpace Real.pi 0)
      (vertStripLattice 0 1) M := by
    rw [← hstar, ← isRieszSequence_thetaGaborFamily_iff_rkhs 0 (vertStripLattice 0 1)]
    exact ⟨A, B, (InnerProductSpace.isRieszBasis_iff.mp hb).1⟩
  exact (@isCylinderFockInterpolatingSet_def Real.pi 0 instPi (vertStripLattice 0 1)).mpr
    ⟨vertStripLattice_subset_cylinderStrip le_rfl zero_lt_one, hriesz⟩

/-- Any `F : CylinderFockSpace Real.pi 0` vanishing on the critical lattice `vertStripLattice 0 1`
is identically zero (`vertStripLattice 0 1` is a uniqueness set). -/
theorem criticalLattice_eq_zero_of_eq_zero_on (F : @CylinderFockSpace Real.pi 0)
    (hF : ∀ ζ ∈ vertStripLattice 0 1, F ζ = 0) : F = 0 := by
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  obtain ⟨A, B, hb⟩ := criticalLattice_isRieszBasis_thetaGabor
  have hf : InnerProductSpace.IsHilbertFrame ℂ (thetaGaborFamily 0 (vertStripLattice 0 1)) A B :=
    hb.isHilbertFrame
  let g : QuasiPeriodicL2 0 := (cylinderBargmannPi 0).symm F
  have hinner : ∀ ζ : ↥(vertStripLattice 0 1),
      ⟪thetaGaborFamily 0 (vertStripLattice 0 1) ζ, g⟫_ℂ = 0 := fun ζ ↦ by
    have hnorm := norm_inner_thetaGaborFamily_eq 0 (vertStripLattice 0 1) ζ g
    have hstar_mem : star ζ.1 ∈ vertStripLattice 0 1 := by
      obtain ⟨k, hk⟩ := mem_vertStripLattice_iff.mp ζ.2
      exact mem_vertStripLattice_iff.mpr ⟨-k, by simp [hk, conj_I]⟩
    have hFg : (cylinderBargmannPi 0 g : ℂ → ℂ) (star ζ.1) = 0 := by
      rw [(cylinderBargmannPi 0).apply_symm_apply F]; exact hF (star ζ.1) hstar_mem
    rw [hFg, norm_zero, zero_mul] at hnorm
    exact norm_eq_zero.mp hnorm
  have hg0 : g = 0 := hf.eq_zero_of_forall_inner_eq_zero hinner
  rw [← (cylinderBargmannPi 0).apply_symm_apply F]
  change cylinderBargmannPi 0 g = 0
  rw [hg0, map_zero]

/-! ### 4. Refutations of Lemma 8 and Strict Theorem 7 (`arXiv:2412.21094v2`) -/

/-- **Source erratum counterexample (`L1456`, `\label{lem-sup}`)**: at `α = π`, `ν = 0`, the
critical lattice `vertStripLattice 0 1` is an interpolating set that IS a set of uniqueness for
`CylinderFockSpace Real.pi 0`. -/
theorem not_lemma8_uniqueness_at_criticalLattice :
    ¬ (∀ (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ), IsCylinderFockInterpolatingSet α ν Z →
        ∃ F : CylinderFockSpace α ν, (F : ℂ → ℂ) ≠ 0 ∧ ∀ ζ ∈ Z, F ζ = 0) := by
  intro hall
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  obtain ⟨F, hF_ne, hFZ⟩ := @hall Real.pi 0 instPi (vertStripLattice 0 1)
    criticalLattice_isCylinderFockInterpolatingSet
  have hF0 := criticalLattice_eq_zero_of_eq_zero_on F hFZ
  exact hF_ne (by rw [hF0, RKHS.coe_zero])

/-- **Source erratum counterexample (`L1449`–`L1452`, `\label{lem-sup}`)**: at `α = π`, `ν = 0`,
`Z₀ = vertStripLattice 0 1`, and `z₀ = 1 / 2 ∈ cylinderStrip \ Z₀`, `Z₀` is interpolating yet
`cylinderInterpDist Real.pi 0 Z₀ (1 / 2) = 0`. -/
theorem not_lemma8_interpDist_pos_at_criticalLattice :
    ¬ (∀ (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ), IsCylinderFockInterpolatingSet α ν Z →
        ∀ z₀ ∈ cylinderStrip \ Z, 0 < cylinderInterpDist α ν Z z₀) := by
  intro hall
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hz₀ : (1 / 2 : ℂ) ∈ cylinderStrip \ vertStripLattice 0 1 := by
    refine ⟨mem_cylinderStrip_iff.mpr (by norm_num), fun hm ↦ ?_⟩
    obtain ⟨k, hk⟩ := mem_vertStripLattice_iff.mp hm
    have hre := congrArg Complex.re hk; simp at hre
  have hpos := @hall Real.pi 0 instPi (vertStripLattice 0 1)
    criticalLattice_isCylinderFockInterpolatingSet (1 / 2 : ℂ) hz₀
  obtain ⟨F, hFZ, _, hF_val⟩ :=
    @exists_attain_cylinderInterpDist Real.pi 0 instPi (vertStripLattice 0 1) (1 / 2 : ℂ)
  have hF0 := criticalLattice_eq_zero_of_eq_zero_on F hFZ
  rw [hF0, RKHS.coe_zero, Pi.zero_apply, norm_zero, zero_mul] at hF_val
  linarith

/-- **Source erratum counterexample (`L599`–`L603`, `L622`–`L626`, `L1539`–`L1543`)**: strict
inequality `D⁺(Z) < α / π` fails as a necessary condition for interpolation at `α = π`, `ν = 0`,
`Z₀ = vertStripLattice 0 1`, where `D⁺(Z₀) = 1 = π / π`. -/
theorem not_theorem7_strict_upperBeurlingDensity :
    ¬ (∀ (α ν : ℝ) [Fact (0 < α)] (Z : Set ℂ), IsCylinderFockInterpolatingSet α ν Z →
        cylinderUpperBeurlingDensity Z < α / Real.pi) := by
  intro hall
  let instPi : Fact (0 < Real.pi) := ⟨Real.pi_pos⟩
  have hlt := @hall Real.pi 0 instPi (vertStripLattice 0 1)
    criticalLattice_isCylinderFockInterpolatingSet
  have hdens : cylinderUpperBeurlingDensity (vertStripLattice 0 1) = 1 := by
    simpa using cylinderUpperBeurlingDensity_vertStripLattice le_rfl zero_lt_one zero_lt_one
  rw [hdens, div_self Real.pi_ne_zero] at hlt
  exact lt_irrefl 1 hlt

end Papers.arxiv_2412_21094
