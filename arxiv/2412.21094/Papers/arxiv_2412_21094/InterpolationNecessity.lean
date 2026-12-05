module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luis Daniel Abreu, Franz Luef, and Mohammed Ziyat, "Beurling density theorems for sampling and
interpolation on the flat cylinder", arXiv:2412.21094 (v2), https://arxiv.org/abs/2412.21094
(DOI: 10.1016/j.bulsci.2026.103892). Original paper copyright (c) 2024-2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_21094.InterpolationInsertion

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Necessary Beurling Density Condition for Cylinder Fock Interpolation (Sharp Theorem 7)

Formalization of the sharp necessary Beurling density theorem for interpolation in
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` (`0 < α`) from Section 4 of
`Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- **Sharp Theorem 7**: every interpolating set `Z` for
  `\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` is cylindrically separated
  (`IsCylinderSeparated Z`) and satisfies `cylinderUpperBeurlingDensity Z ≤ α / π`
  (`IsCylinderFockInterpolatingSet.isCylinderSeparated_and_upperBeurlingDensity_le`).
- Proof via Landau's finite-subspace projection trace identity over vertical slabs of height `π / α`
  combined with the exponential off-diagonal decay of the cylindrical reproducing kernel.
  (The strict inequality `D⁺(Z) < α / π` stated literally at `L1539`–`L1543` fails at the critical
  lattice `vertStripLattice 0 1` when `α = π, ν = 0`; see `InterpolationErrata.lean`.)

## Source correspondence

From `Manuscript_Quasi_Tori.tex` (`arXiv:2412.21094v2`):
- Theorem 7 (`L1539`–`L1605`, sharp repaired version):
  `IsCylinderFockInterpolatingSet.isCylinderSeparated_and_upperBeurlingDensity_le`.

## Formalization notes

See `README.md#formalization-notes` and `InterpolationErrata.lean`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology InnerProductSpace Complex
open scoped Real ENNReal NNReal ComplexConjugate Pointwise lp

namespace Papers.arxiv_2412_21094

/-! ### 1. Strip Product Measure and Vertical Slab Helpers -/

private lemma integrableOn_cylinderStrip_iff_prod {E : Type*} [NormedAddCommGroup E]
    (f : ℂ → E) :
    IntegrableOn f cylinderStrip volume ↔
      Integrable (fun p : ℝ × ℝ ↦ f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I))
        ((volume.restrict (Ico (0 : ℝ) 1)).prod volume) := by
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' cylinderStrip = Ico (0 : ℝ) 1 ×ˢ univ := by
    ext p; simp [Ico]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.integrableOn_comp_preimage he,
    hpre, IntegrableOn, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  exact integrable_congr (ae_of_all _ fun p ↦ by
    change f (Complex.measurableEquivRealProd.symm p) = f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
    congr 1; apply Complex.ext <;> simp)

private lemma integral_cylinderStrip_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) :
    (∫ z in cylinderStrip, f z) =
      ∫ p : ℝ × ℝ, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
        ∂((volume.restrict (Ico (0 : ℝ) 1)).prod volume) := by
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' cylinderStrip = Ico (0 : ℝ) 1 ×ˢ univ := by
    ext p; simp [Ico]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb he f cylinderStrip,
    hpre, Measure.volume_eq_prod, Measure.restrict_prod_eq_prod_univ]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only; congr 1
  apply Complex.ext <;> simp

private def stripSlab (y₀ y₁ : ℝ) : Set ℂ :=
  {z ∈ cylinderStrip | y₀ ≤ z.im ∧ z.im < y₁}

private lemma measurableSet_stripSlab (y₀ y₁ : ℝ) : MeasurableSet (stripSlab y₀ y₁) :=
  measurableSet_cylinderStrip.inter
    ((continuous_im.measurable measurableSet_Ici).inter
      (continuous_im.measurable measurableSet_Iio))

private lemma integral_stripSlab_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (y₀ y₁ : ℝ) (f : ℂ → E) :
    (∫ z in stripSlab y₀ y₁, f z) =
      ∫ p : ℝ × ℝ, f ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
        ∂((volume.restrict (Ico (0 : ℝ) 1)).prod (volume.restrict (Ico y₀ y₁))) := by
  have he := Complex.measurableEquivRealProd.symm.measurableEmbedding
  have hpre : Complex.measurableEquivRealProd.symm ⁻¹' stripSlab y₀ y₁ =
      Ico (0 : ℝ) 1 ×ˢ Ico y₀ y₁ := by
    ext p; simp [stripSlab, Ico]
  rw [← Complex.volume_preserving_equiv_real_prod.symm.setIntegral_preimage_emb he f
      (stripSlab y₀ y₁), hpre, Measure.volume_eq_prod, Measure.prod_restrict]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only; congr 1
  apply Complex.ext <;> simp

/-! ### 2. Reproducing Kernel Period Integral Over Height `π / α` -/

private lemma summable_exp_neg_mul_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) := by
    have heq : (fun n : ℕ ↦ Real.exp (-c * (n : ℝ))) = fun n : ℕ ↦ (Real.exp (-c)) ^ n :=
      funext fun n ↦ by rw [← Real.exp_nat_mul]; ring_nf
    rw [heq]
    exact summable_geometric_of_lt_one (Real.exp_nonneg _)
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  have habs : Summable (fun k : ℤ ↦ Real.exp (-c * |(k : ℝ)|)) :=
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
  nlinarith

private lemma kernel_diag_mul_exp_eq (α ν : ℝ) [Fact (0 < α)] (x y : ℝ) :
    ((‖cylinderFockKernel α ν ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 *
        Real.exp (-α * ‖(x : ℂ) + (y : ℂ) * Complex.I‖ ^ 2) : ℝ) : ℂ) =
      ((α / Real.pi : ℝ) : ℂ) * ∑' k : ℤ,
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
          2 * (α : ℂ) * Complex.I * (k : ℂ) * (y : ℂ) -
          (α / 2 : ℂ) * (k : ℂ) ^ 2) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hdiag : ((‖cylinderFockKernel α ν z‖ ^ 2 : ℝ) : ℂ) = cylinderFockKernel α ν z z := by
    rw [← inner_cylinderFockKernel_left z (cylinderFockKernel α ν z), inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]
    push_cast; rfl
  have hnorm_sq : z * conj z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.conj_mul']
    push_cast; rfl
  have hz_sub : z - conj z = ((2 * y : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z]; ring
  calc ((‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) : ℝ) : ℂ)
      = cylinderFockKernel α ν z z * Complex.exp ((-α * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, hdiag, Complex.ofReal_exp]
    _ = ((α / Real.pi : ℝ) : ℂ) *
          (Complex.exp ((α : ℂ) * z * conj z) * Complex.exp ((-α * ‖z‖ ^ 2 : ℝ) : ℂ)) *
          ∑' k : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
            (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj z -
            (α / 2 : ℂ) * (k : ℂ) ^ 2) := by
        rw [cylinderFockKernel_eq_periodization (α := α) (ν := ν) z z]; ring
    _ = ((α / Real.pi : ℝ) : ℂ) * ∑' k : ℤ,
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
            (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj z -
            (α / 2 : ℂ) * (k : ℂ) ^ 2) := by
        rw [mul_assoc (α : ℂ) z (conj z), hnorm_sq, ← Complex.exp_add,
          show (α : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) + ((-α * ‖z‖ ^ 2 : ℝ) : ℂ) = 0 by push_cast; ring,
          Complex.exp_zero, mul_one]
    _ = _ := by
        congr 1; refine tsum_congr fun k ↦ ?_; congr 1
        have hsub : -(α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj z =
            -2 * (α : ℂ) * Complex.I * (k : ℂ) * (y : ℂ) := by
          calc -(α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj z
              = -(α : ℂ) * (k : ℂ) * (z - conj z) := by ring
            _ = -(α : ℂ) * (k : ℂ) * (((2 * y : ℝ) : ℂ) * Complex.I) := by rw [hz_sub]
            _ = -2 * (α : ℂ) * Complex.I * (k : ℂ) * (y : ℂ) := by push_cast; ring
        linear_combination hsub

private lemma integral_stripSlab_kernel_diag {α ν : ℝ} [hα : Fact (0 < α)] (y₀ : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
        (stripSlab y₀ (y₀ + Real.pi / α)) volume ∧
      (∫ z in stripSlab y₀ (y₀ + Real.pi / α),
        ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) = 1 := by
  have hpos : 0 < α := hα.out
  let y₁ : ℝ := y₀ + Real.pi / α
  have hy₀₁ : y₀ ≤ y₁ := by dsimp only [y₁]; linarith [div_pos Real.pi_pos hpos]
  let g : ℂ → ℝ := fun z ↦ ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
  have hg_bd : ∀ z : ℂ, ‖g z‖ ≤ (cylinderFockPointwiseConst α) ^ 2 := fun z ↦ by
    have hnn : 0 ≤ g z := mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    have hle := norm_cylinderFockKernel_mul_exp_le (α := α) (ν := ν) z
    have hsq := (sq_le_sq₀ (by positivity) (cylinderFockPointwiseConst_pos α).le).mpr hle
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
    simpa [g, show -(2 * (α / 2 * ‖z‖ ^ 2)) = -α * ‖z‖ ^ 2 by ring] using hsq
  have hg_meas : Measurable g := by
    have h1 : Continuous (fun z : ℂ ↦ ‖cylinderFockKernel α ν z‖ ^ 2) := by
      have hdiag : (fun z : ℂ ↦ ‖cylinderFockKernel α ν z‖ ^ 2) = fun z ↦
          (((α / Real.pi : ℝ) : ℂ) * Complex.exp ((α : ℂ) * z * conj z) * ∑' k : ℤ,
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
              (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj z -
              (α / 2 : ℂ) * (k : ℂ) ^ 2)).re := funext fun z ↦ by
        have hz : ((‖cylinderFockKernel α ν z‖ ^ 2 : ℝ) : ℂ) = cylinderFockKernel α ν z z := by
          rw [← inner_cylinderFockKernel_left z (cylinderFockKernel α ν z),
            inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
          push_cast; rfl
        rw [← cylinderFockKernel_eq_periodization (α := α) (ν := ν) z z, ← hz, Complex.ofReal_re]
      rw [hdiag]
      refine Complex.continuous_re.comp ((continuous_const.mul (by fun_prop)).mul ?_)
      refine continuous_tsum (fun k ↦ by fun_prop)
        (summable_exp_neg_mul_sq_int (by positivity : 0 < α / 2)) ?_
      intro k z
      have hre : (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) - (α : ℂ) * z * (k : ℂ) +
          (α : ℂ) * (k : ℂ) * conj z - (α / 2 : ℂ) * (k : ℂ) ^ 2).re =
          -(α / 2) * (k : ℝ) ^ 2 := by
        simp [Complex.sub_re, Complex.add_re, Complex.mul_re, sq]
        ring
      rw [Complex.norm_exp, hre]
    exact (h1.mul (by fun_prop)).measurable
  have hslab_fin : volume (stripSlab y₀ y₁) < ⊤ := by
    have hpre : Complex.measurableEquivRealProd.symm ⁻¹' stripSlab y₀ y₁ =
        Ico (0 : ℝ) 1 ×ˢ Ico y₀ y₁ := by
      ext p; simp [stripSlab, Ico]
    rw [← Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
      (measurableSet_stripSlab y₀ y₁).nullMeasurableSet, hpre, Measure.volume_eq_prod,
      Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul]
    exact ENNReal.ofReal_lt_top
  have hg_int : IntegrableOn g (stripSlab y₀ y₁) volume :=
    IntegrableOn.of_bound hslab_fin hg_meas.aestronglyMeasurable
      ((cylinderFockPointwiseConst α) ^ 2) (ae_of_all _ hg_bd)
  refine ⟨hg_int, ?_⟩
  let F_k : ℤ → ℝ → ℂ := fun k y ↦
    ((α / Real.pi : ℝ) : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
      2 * (α : ℂ) * Complex.I * (k : ℂ) * (y : ℂ) - (α / 2 : ℂ) * (k : ℂ) ^ 2)
  have hF_norm : ∀ (k : ℤ) (y : ℝ), ‖F_k k y‖ = (α / Real.pi) * Real.exp (-(α / 2) * k ^ 2) := by
    intro k y
    have hre : (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
        2 * (α : ℂ) * Complex.I * (k : ℂ) * (y : ℂ) - (α / 2 : ℂ) * (k : ℂ) ^ 2).re =
        -(α / 2) * (k : ℝ) ^ 2 := by
      simp [Complex.sub_re, Complex.mul_re, sq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp, hre]
  have hF_int : ∀ k : ℤ, Integrable (F_k k) (volume.restrict (Ico y₀ y₁)) := fun k ↦
    IntegrableOn.of_bound (Real.volume_Ico ▸ ENNReal.ofReal_lt_top)
      (by dsimp only [F_k]; fun_prop : Continuous (F_k k)).aestronglyMeasurable
      ((α / Real.pi) * Real.exp (-(α / 2) * k ^ 2)) (ae_of_all _ fun y ↦ (hF_norm k y).le)
  have hF_sum : Summable (fun k : ℤ ↦ ∫ y in Ico y₀ y₁, ‖F_k k y‖) := by
    have hval : ∀ k : ℤ, (∫ y in Ico y₀ y₁, ‖F_k k y‖) = Real.exp (-(α / 2) * (k : ℝ) ^ 2) := by
      intro k
      simp_rw [hF_norm k]
      rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ico,
        ENNReal.toReal_ofReal (by dsimp only [y₁]; positivity)]
      dsimp only [y₁]; field_simp [hpos.ne', Real.pi_pos.ne']; ring
    simp_rw [hval]
    exact summable_exp_neg_mul_sq_int (by positivity : 0 < α / 2)
  have htsum_y : (∫ y in Ico y₀ y₁, ∑' k : ℤ, F_k k y) =
      ∑' k : ℤ, ∫ y in Ico y₀ y₁, F_k k y :=
    (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  have hterm : ∀ k : ℤ, (∫ y in Ico y₀ y₁, F_k k y) = if k = 0 then (1 : ℂ) else 0 := by
    intro k
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hy₀₁]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, F_k, Int.cast_zero, mul_zero, zero_mul, sub_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.exp_zero, mul_one,
        intervalIntegral.integral_const, Complex.real_smul]
      dsimp only [y₁]; push_cast; field_simp [hpos.ne', Real.pi_pos.ne']; ring
    · simp only [hk0, ↓reduceIte]
      have hc : (-2 * (α : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
        simp [hpos.ne', Complex.I_ne_zero, hk0]
      have hfac : ∀ y : ℝ, F_k k y =
          (((α / Real.pi : ℝ) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
              (α / 2 : ℂ) * (k : ℂ) ^ 2)) *
            Complex.exp ((-2 * (α : ℂ) * Complex.I * (k : ℂ)) * (y : ℂ)) := fun y ↦ by
        dsimp only [F_k]
        rw [mul_assoc (((α / Real.pi : ℝ) : ℂ)), ← Complex.exp_add]
        congr 2; ring
      simp_rw [hfac, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
      have hexp : Complex.exp ((-2 * (α : ℂ) * Complex.I * (k : ℂ)) * (y₁ : ℂ)) =
          Complex.exp ((-2 * (α : ℂ) * Complex.I * (k : ℂ)) * (y₀ : ℂ)) := by
        have harg : (-2 * (α : ℂ) * Complex.I * (k : ℂ)) * (y₁ : ℂ) =
            (-2 * (α : ℂ) * Complex.I * (k : ℂ)) * (y₀ : ℂ) +
              ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [y₁]; push_cast; field_simp [hpos.ne']; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hexp, sub_self, zero_div, mul_zero]
  have hsum_one : (∫ y in Ico y₀ y₁, ∑' k : ℤ, F_k k y) = (1 : ℂ) := by
    rw [htsum_y]; simp_rw [hterm]; simp
  have hprod : (∫ z in stripSlab y₀ y₁, ((g z : ℝ) : ℂ)) = (1 : ℂ) := by
    rw [integral_stripSlab_eq_prod y₀ y₁ (fun z ↦ ((g z : ℝ) : ℂ))]
    have hfun : (fun p : ℝ × ℝ ↦ ((g ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) : ℝ) : ℂ)) =
        fun p : ℝ × ℝ ↦ (fun _ : ℝ ↦ (1 : ℂ)) p.1 * (fun y : ℝ ↦ ∑' k : ℤ, F_k k y) p.2 :=
      funext fun p ↦ by
        dsimp only [g, F_k]; rw [one_mul, tsum_mul_left]
        exact kernel_diag_mul_exp_eq α ν p.1 p.2
    rw [hfun, integral_prod_mul (fun _ : ℝ ↦ (1 : ℂ)) (fun y : ℝ ↦ ∑' k : ℤ, F_k k y),
      setIntegral_const, Measure.real_def, Real.volume_Ico, sub_zero,
      ENNReal.toReal_ofReal zero_le_one, one_smul, hsum_one, mul_one]
  have hre := congrArg Complex.re hprod
  rw [show (∫ z in stripSlab y₀ y₁, ((g z : ℝ) : ℂ)) =
      (((∫ z in stripSlab y₀ y₁, g z) : ℝ) : ℂ) from integral_ofReal, Complex.ofReal_re,
    Complex.one_re] at hre
  exact hre

/-! ### 3. Off-Diagonal Exponential Kernel Decay on `cylinderStrip` -/

private noncomputable def kernelStripHorizSum (α : ℝ) : ℝ :=
  ∑' k : ℤ, if k.natAbs ≤ 1 then 1 else Real.exp (-(α / 8) * (k : ℝ) ^ 2)

private lemma kernelStripHorizSum_nonneg (α : ℝ) : 0 ≤ kernelStripHorizSum α :=
  tsum_nonneg fun k ↦ by split_ifs <;> positivity

private lemma norm_inner_normKer_ker_mul_exp_sq_le {α ν : ℝ} [hα : Fact (0 < α)]
    {ζ z : ℂ} (hζ : ζ ∈ cylinderStrip) (hz : z ∈ cylinderStrip) :
    ‖⟪cylinderFockNormKernel α ν ζ, cylinderFockKernel α ν z⟫_ℂ‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) ≤
      ((cylinderKernelLowerBound α)⁻¹ * (α / Real.pi) * kernelStripHorizSum α) ^ 2 *
        Real.exp (-α * (z.im - ζ.im) ^ 2) := by
  have hpos : 0 < α := hα.out
  have hker_eq : ‖⟪cylinderFockNormKernel α ν ζ, cylinderFockKernel α ν z⟫_ℂ‖ *
        Real.exp (-(α / 2) * ‖z‖ ^ 2) =
      (‖cylinderFockKernel α ν ζ‖ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2))⁻¹ *
        (‖cylinderFockKernel α ν ζ z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) *
          Real.exp (-(α / 2) * ‖ζ‖ ^ 2)) := by
    rw [cylinderFockNormKernel_def, RKHS.normKerFun_eq_smul, ← cylinderFockKernel_def,
      inner_smul_left, RCLike.ofReal_eq_complex_ofReal, map_inv₀, Complex.conj_ofReal,
      inner_cylinderFockKernel_left, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _),
      ← inner_cylinderFockKernel_left ζ (cylinderFockKernel α ν z),
      norm_inner_symm, inner_cylinderFockKernel_left, mul_inv]
    have hne : Real.exp (-(α / 2) * ‖ζ‖ ^ 2) ≠ 0 := (Real.exp_pos _).ne'
    calc ‖cylinderFockKernel α ν ζ‖⁻¹ * ‖(cylinderFockKernel α ν ζ) z‖ *
          Real.exp (-(α / 2) * ‖z‖ ^ 2)
        = (‖cylinderFockKernel α ν ζ‖⁻¹ * ‖(cylinderFockKernel α ν ζ) z‖ *
            Real.exp (-(α / 2) * ‖z‖ ^ 2)) *
            ((Real.exp (-(α / 2) * ‖ζ‖ ^ 2))⁻¹ * Real.exp (-(α / 2) * ‖ζ‖ ^ 2)) := by
          rw [inv_mul_cancel₀ hne, mul_one]
      _ = _ := by ring
  let g_x : ℤ → ℝ := fun k ↦ if k.natAbs ≤ 1 then 1 else Real.exp (-(α / 8) * (k : ℝ) ^ 2)
  have hg_sum : Summable g_x := by
    have hsplit : g_x = fun k : ℤ ↦ Real.exp (-(α / 8) * (k : ℝ) ^ 2) +
        if k ∈ Finset.Icc (-1 : ℤ) 1 then 1 - Real.exp (-(α / 8) * (k : ℝ) ^ 2) else 0 := by
      ext k; dsimp only [g_x]
      have hk : k.natAbs ≤ 1 ↔ k ∈ Finset.Icc (-1 : ℤ) 1 := by simp [Finset.mem_Icc]; omega
      by_cases h1 : k.natAbs ≤ 1
      · simp [h1, hk.mp h1]
      · have h2 : k ∉ Finset.Icc (-1 : ℤ) 1 := fun h ↦ h1 (hk.mpr h)
        simp [h1, h2]
    rw [hsplit]
    exact (summable_exp_neg_mul_sq_int (by positivity : 0 < α / 8)).add
      (summable_of_ne_finset_zero (s := Finset.Icc (-1 : ℤ) 1) fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hk)
  have hterm_le : ∀ k : ℤ,
      ‖Complex.exp ((α : ℂ) * z * conj ζ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
            (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj ζ -
            (α / 2 : ℂ) * (k : ℂ) ^ 2)‖ *
        Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) ≤
        Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2) * g_x k := fun k ↦ by
    have hre : (((α : ℂ) * z * conj ζ) + (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
          (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj ζ -
          (α / 2 : ℂ) * (k : ℂ) ^ 2)).re - (α / 2) * ‖z‖ ^ 2 - (α / 2) * ‖ζ‖ ^ 2 =
        -(α / 2) * (z.im - ζ.im) ^ 2 - (α / 2) * (z.re - ζ.re + (k : ℝ)) ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp [sq]; ring
    rw [← Complex.exp_add, Complex.norm_exp, mul_assoc _ (Real.exp _), ← Real.exp_add,
      ← Real.exp_add, show _ + (-(α / 2) * ‖z‖ ^ 2 + -(α / 2) * ‖ζ‖ ^ 2) =
        -(α / 2) * (z.im - ζ.im) ^ 2 + -(α / 2) * (z.re - ζ.re + (k : ℝ)) ^ 2 by linarith,
      Real.exp_add]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    dsimp only [g_x]
    split_ifs with hk
    · exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (z.re - ζ.re + (k : ℝ))])
    · refine Real.exp_le_exp.mpr ?_
      have hk2 : 2 ≤ k.natAbs := Nat.lt_of_not_le hk
      have hre_z := mem_cylinderStrip_iff.mp hz
      have hre_ζ := mem_cylinderStrip_iff.mp hζ
      have hdiff_lt : |z.re - ζ.re| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      have hlow : (k.natAbs : ℝ) / 2 ≤ |z.re - ζ.re + (k : ℝ)| := by
        have h1 : |(k : ℝ)| - |-(z.re - ζ.re)| ≤ |(k : ℝ) - (-(z.re - ζ.re))| :=
          abs_sub_abs_le_abs_sub (k : ℝ) (-(z.re - ζ.re))
        rw [abs_neg, show (k : ℝ) - (-(z.re - ζ.re)) = z.re - ζ.re + (k : ℝ) by ring] at h1
        have h2 : (2 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk2
        linarith
      have hsq_le : (k : ℝ) ^ 2 / 4 ≤ (z.re - ζ.re + (k : ℝ)) ^ 2 := by
        have hsq1 : ((k.natAbs : ℝ) / 2) ^ 2 ≤ |z.re - ζ.re + (k : ℝ)| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlow 2
        rw [sq_abs, div_pow, ← hk_abs, sq_abs] at hsq1; linarith
      nlinarith
  have hsum_prod : Summable (fun k : ℤ ↦
      ‖Complex.exp ((α : ℂ) * z * conj ζ) *
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
            (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj ζ -
            (α / 2 : ℂ) * (k : ℂ) ^ 2)‖) := by
    refine ((hg_sum.mul_left (Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2))).mul_right
      (Real.exp ((α / 2) * ‖z‖ ^ 2) * Real.exp ((α / 2) * ‖ζ‖ ^ 2))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hle := hterm_le k
    calc ‖Complex.exp ((α : ℂ) * z * conj ζ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
              (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj ζ -
              (α / 2 : ℂ) * (k : ℂ) ^ 2)‖
        = ‖Complex.exp ((α : ℂ) * z * conj ζ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
              (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj ζ -
              (α / 2 : ℂ) * (k : ℂ) ^ 2)‖ *
            (Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp ((α / 2) * ‖z‖ ^ 2)) *
            (Real.exp (-(α / 2) * ‖ζ‖ ^ 2) * Real.exp ((α / 2) * ‖ζ‖ ^ 2)) := by
            rw [← Real.exp_add, show -(α / 2) * ‖z‖ ^ 2 + (α / 2) * ‖z‖ ^ 2 = 0 by ring,
              Real.exp_zero, mul_one, ← Real.exp_add,
              show -(α / 2) * ‖ζ‖ ^ 2 + (α / 2) * ‖ζ‖ ^ 2 = 0 by ring,
              Real.exp_zero, mul_one]
      _ = (‖Complex.exp ((α : ℂ) * z * conj ζ) *
            Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
              (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj ζ -
              (α / 2 : ℂ) * (k : ℂ) ^ 2)‖ *
            Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2)) *
          (Real.exp ((α / 2) * ‖z‖ ^ 2) * Real.exp ((α / 2) * ‖ζ‖ ^ 2)) := by ring
      _ ≤ (Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2) * g_x k) *
            (Real.exp ((α / 2) * ‖z‖ ^ 2) * Real.exp ((α / 2) * ‖ζ‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
  have hsum_terms : Summable (fun k : ℤ ↦
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
        (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj ζ - (α / 2 : ℂ) * (k : ℂ) ^ 2)) := by
    refine Summable.of_norm ?_
    refine (hsum_prod.mul_left ‖Complex.exp ((α : ℂ) * z * conj ζ)‖⁻¹).congr fun k ↦ ?_
    rw [norm_mul, ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (Complex.exp_ne_zero _)),
      one_mul]
  have hker_pt : ‖cylinderFockKernel α ν ζ z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2) *
      Real.exp (-(α / 2) * ‖ζ‖ ^ 2) ≤
      (α / Real.pi) * kernelStripHorizSum α * Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2) := by
    let term : ℤ → ℂ := fun k ↦
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (ν : ℂ) -
        (α : ℂ) * z * (k : ℂ) + (α : ℂ) * (k : ℂ) * conj ζ - (α / 2 : ℂ) * (k : ℂ) ^ 2)
    have hsum_terms' : Summable term := hsum_terms
    rw [cylinderFockKernel_eq_periodization (α := α) (ν := ν) ζ z,
      mul_assoc ((α / Real.pi : ℝ) : ℂ), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have htsum_norm : ‖Complex.exp ((α : ℂ) * z * conj ζ) * ∑' k : ℤ, term k‖ *
        Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) ≤
        ∑' k : ℤ, Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2) * g_x k := by
      calc ‖Complex.exp ((α : ℂ) * z * conj ζ) * ∑' k : ℤ, term k‖ *
            Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2)
          = (‖Complex.exp ((α : ℂ) * z * conj ζ)‖ * ‖∑' k : ℤ, term k‖) *
              Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) := by
            rw [norm_mul]
        _ ≤ (‖Complex.exp ((α : ℂ) * z * conj ζ)‖ * ∑' k : ℤ, ‖term k‖) *
              Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) := by
            gcongr; exact norm_tsum_le_tsum_norm hsum_terms'.norm
        _ = (∑' k : ℤ, ‖Complex.exp ((α : ℂ) * z * conj ζ) * term k‖) *
              Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) := by
            simp_rw [← tsum_mul_left, norm_mul]
        _ = ∑' k : ℤ, ‖Complex.exp ((α : ℂ) * z * conj ζ) * term k‖ *
              Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2) := by
            simp_rw [tsum_mul_right]
        _ ≤ ∑' k : ℤ, Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2) * g_x k :=
            ((hsum_prod.mul_right _).mul_right _).tsum_le_tsum hterm_le (hg_sum.mul_left _)
    calc (α / Real.pi) * ‖Complex.exp ((α : ℂ) * z * conj ζ) * ∑' k : ℤ, term k‖ *
          Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2)
        = (α / Real.pi) * (‖Complex.exp ((α : ℂ) * z * conj ζ) * ∑' k : ℤ, term k‖ *
            Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖ζ‖ ^ 2)) := by ring
      _ ≤ (α / Real.pi) * (∑' k : ℤ, Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2) * g_x k) :=
          mul_le_mul_of_nonneg_left htsum_norm (by positivity)
      _ = (α / Real.pi) * kernelStripHorizSum α * Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2) := by
          rw [tsum_mul_left]; change (α / Real.pi) * (_ * kernelStripHorizSum α) = _; ring
  have hlow_pos := cylinderKernelLowerBound_pos hpos
  have hlow_le := cylinderKernelLowerBound_le_norm_cylinderFockKernel_mul_exp (α := α) (ν := ν) ζ
  have hksh_nn := kernelStripHorizSum_nonneg α
  have hlin : ‖⟪cylinderFockNormKernel α ν ζ, cylinderFockKernel α ν z⟫_ℂ‖ *
        Real.exp (-(α / 2) * ‖z‖ ^ 2) ≤
      ((cylinderKernelLowerBound α)⁻¹ * (α / Real.pi) * kernelStripHorizSum α) *
        Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2) := by
    rw [hker_eq]
    calc _ ≤ (cylinderKernelLowerBound α)⁻¹ *
          ((α / Real.pi) * kernelStripHorizSum α * Real.exp (-(α / 2) * (z.im - ζ.im) ^ 2)) :=
        mul_le_mul (inv_anti₀ hlow_pos hlow_le) hker_pt (by positivity) (by positivity)
      _ = _ := by ring
  have hsq := (sq_le_sq₀ (by positivity) (mul_nonneg (by positivity) (Real.exp_pos _).le)).mpr hlin
  rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, Nat.cast_ofNat] at hsq
  simpa [show -(2 * (α / 2 * ‖z‖ ^ 2)) = -α * ‖z‖ ^ 2 by ring,
    show -(2 * (α / 2 * (z.im - ζ.im) ^ 2)) = -α * (z.im - ζ.im) ^ 2 by ring] using hsq

/-! ### 4. Landau Projection-Trace Bound and Sharp Theorem 7 -/

private lemma norm_starProjection_sq_eq_sum_on_cylinderFock {α ν : ℝ} [Fact (0 < α)]
    (V : Submodule ℂ (CylinderFockSpace α ν)) [FiniteDimensional ℂ V] (z : ℂ) :
    ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 =
      ∑ i : Fin (Module.finrank ℂ V),
        ‖((stdOrthonormalBasis ℂ V i : CylinderFockSpace α ν) z)‖ ^ 2 := by
  let b := stdOrthonormalBasis ℂ V
  have h1 : ‖V.starProjection (cylinderFockKernel α ν z)‖ =
      ‖V.orthogonalProjectionOnto (cylinderFockKernel α ν z)‖ := V.norm_coe _
  rw [h1, ← b.sum_sq_norm_inner_right (V.orthogonalProjectionOnto (cylinderFockKernel α ν z))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, norm_inner_symm,
    inner_cylinderFockKernel_left]

private lemma finrank_span_trace_eq {α ν : ℝ} [Fact (0 < α)]
    (V : Submodule ℂ (CylinderFockSpace α ν)) [FiniteDimensional ℂ V] :
    IntegrableOn (fun z : ℂ ↦
        ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
        cylinderStrip volume ∧
      (∫ z in cylinderStrip,
        ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) =
        (Module.finrank ℂ V : ℝ) := by
  let b := stdOrthonormalBasis ℂ V
  have heq : (fun z : ℂ ↦
        ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) =
      fun z : ℂ ↦ ∑ i : Fin (Module.finrank ℂ V),
        Real.exp (-α * ‖z‖ ^ 2) • ‖(b i : CylinderFockSpace α ν) z‖ ^ 2 := funext fun z ↦ by
    rw [norm_starProjection_sq_eq_sum_on_cylinderFock V z, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_eq_mul, mul_comm]
  have hint_i : ∀ i : Fin (Module.finrank ℂ V),
      IntegrableOn (fun z : ℂ ↦ Real.exp (-α * ‖z‖ ^ 2) • ‖(b i : CylinderFockSpace α ν) z‖ ^ 2)
        cylinderStrip volume := fun i ↦
    (integrable_cylinderGaussianMeasure_iff α).mp (b i : CylinderFockSpace α ν).integrable_norm_sq
  have hval_i : ∀ i : Fin (Module.finrank ℂ V),
      (∫ z in cylinderStrip, Real.exp (-α * ‖z‖ ^ 2) • ‖(b i : CylinderFockSpace α ν) z‖ ^ 2) =
        1 := fun i ↦ by
    have hnorm := (b i : CylinderFockSpace α ν).norm_sq_eq_integral
    rw [integral_cylinderGaussianMeasure] at hnorm
    rw [← hnorm, V.norm_coe, b.orthonormal.1 i, one_pow]
  rw [heq]
  refine ⟨integrable_finsetSum Finset.univ fun i _ ↦ hint_i i, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
  simp_rw [hval_i]; simp

private lemma integral_tail_gaussian_le {α : ℝ} (hα : 0 < α) {w : ℂ} {R S : ℝ}
    {ζ : ℂ} (hζ : ζ ∈ stripRect w R) :
    IntegrableOn (fun z : ℂ ↦ Real.exp (-α * (z.im - ζ.im) ^ 2))
        (cylinderStrip \ stripRect w (R + 2 * S)) volume ∧
      (∫ z in cylinderStrip \ stripRect w (R + 2 * S), Real.exp (-α * (z.im - ζ.im) ^ 2)) ≤
        ∫ u in {u : ℝ | S ≤ |u|}, Real.exp (-α * u ^ 2) := by
  have hint_full : IntegrableOn (fun z : ℂ ↦ Real.exp (-α * (z.im - ζ.im) ^ 2))
      cylinderStrip volume := by
    rw [integrableOn_cylinderStrip_iff_prod]
    have h1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) (volume.restrict (Ico (0 : ℝ) 1)) :=
      integrableOn_const (hs := by simp)
    have h2 : Integrable (fun y : ℝ ↦ Real.exp (-α * (y - ζ.im) ^ 2)) volume := by
      simpa [sub_eq_add_neg] using
        (integrable_exp_neg_mul_sq (b := α) hα).comp_sub_right ζ.im
    simpa [mul_comm] using h1.mul_prod h2
  have hdiff_meas : MeasurableSet (cylinderStrip \ stripRect w (R + 2 * S)) :=
    measurableSet_cylinderStrip.diff (measurableSet_stripRect w (R + 2 * S))
  refine ⟨hint_full.mono_set sdiff_subset, ?_⟩
  have hle_ind : (∫ z in cylinderStrip \ stripRect w (R + 2 * S),
        Real.exp (-α * (z.im - ζ.im) ^ 2)) ≤
      ∫ z in cylinderStrip,
        {z : ℂ | S ≤ |z.im - ζ.im|}.indicator (fun z ↦ Real.exp (-α * (z.im - ζ.im) ^ 2)) z := by
    rw [← integral_indicator hdiff_meas, ← integral_indicator measurableSet_cylinderStrip]
    refine integral_mono ?_ ?_ fun z ↦ ?_
    · exact (hint_full.mono_set sdiff_subset).integrable_indicator hdiff_meas
    · have hsub_on : IntegrableOn
          ({z : ℂ | S ≤ |z.im - ζ.im|}.indicator (fun z ↦ Real.exp (-α * (z.im - ζ.im) ^ 2)))
          cylinderStrip volume :=
        hint_full.mono' (AEStronglyMeasurable.indicator hint_full.aestronglyMeasurable
          (continuous_im.sub continuous_const |>.abs.measurable measurableSet_Ici))
          (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)]
            by_cases hm : z ∈ {z : ℂ | S ≤ |z.im - ζ.im|}
            · rw [Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem hm]; exact (Real.exp_pos _).le)
      exact hsub_on.integrable_indicator measurableSet_cylinderStrip
    · by_cases hz_sdiff : z ∈ cylinderStrip \ stripRect w (R + 2 * S)
      · have hz_strip := hz_sdiff.1
        have hz_not := hz_sdiff.2
        rw [mem_stripRect_iff] at hz_not
        have hgt : R / 2 + S < |z.im - w.im| := by
          by_contra hle; push Not at hle
          have ha := abs_le.mp hle
          exact hz_not ⟨hz_strip, by linarith [ha.1], by linarith [ha.2]⟩
        have hζ' := mem_stripRect_iff.mp hζ
        have hζ_im : |ζ.im - w.im| ≤ R / 2 :=
          abs_le.mpr ⟨by linarith [hζ'.2.1], by linarith [hζ'.2.2]⟩
        have hS_le : S ≤ |z.im - ζ.im| := by
          have htri := abs_sub_abs_le_abs_sub (z.im - w.im) (ζ.im - w.im)
          have hsub : (z.im - w.im) - (ζ.im - w.im) = z.im - ζ.im := by ring
          rw [hsub] at htri; linarith
        rw [Set.indicator_of_mem hz_sdiff, Set.indicator_of_mem hz_strip,
          Set.indicator_of_mem hS_le]
      · rw [Set.indicator_of_notMem hz_sdiff]
        exact Set.indicator_nonneg (fun _ _ ↦
          Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _) z
  refine hle_ind.trans_eq ?_
  rw [integral_cylinderStrip_eq_prod]
  have hfun : (fun p : ℝ × ℝ ↦ {z : ℂ | S ≤ |z.im - ζ.im|}.indicator
        (fun z ↦ Real.exp (-α * (z.im - ζ.im) ^ 2)) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =
      fun p : ℝ × ℝ ↦ (fun _ : ℝ ↦ (1 : ℝ)) p.1 *
        (fun y : ℝ ↦ {u : ℝ | S ≤ |u|}.indicator
          (fun u ↦ Real.exp (-α * u ^ 2)) (y - ζ.im)) p.2 :=
    funext fun p ↦ by
      dsimp only
      rw [one_mul, Set.indicator_apply, Set.indicator_apply]
      simp [Complex.add_im, Complex.mul_im]
  rw [hfun, integral_prod_mul (fun _ : ℝ ↦ (1 : ℝ))
      (fun y : ℝ ↦ {u : ℝ | S ≤ |u|}.indicator (fun u ↦ Real.exp (-α * u ^ 2)) (y - ζ.im)),
    setIntegral_const, Measure.real_def, Real.volume_Ico, sub_zero,
    ENNReal.toReal_ofReal zero_le_one, one_smul, integral_sub_right_eq_self, one_mul]
  have hmeas_u : MeasurableSet {u : ℝ | S ≤ |u|} :=
    measurableSet_Ici.preimage continuous_abs.measurable
  exact integral_indicator (f := fun u : ℝ ↦ Real.exp (-α * u ^ 2)) hmeas_u

/-- **Theorem 7 (`L1539`–`L1605`, sharp repaired statement)**: every interpolating set `Z` for
`\mathcal{F}_{2,\nu}^\alpha(\mathbb{C}/\mathbb{Z})` (`0 < α`) is cylindrically separated and
satisfies `cylinderUpperBeurlingDensity Z ≤ α / π`. -/
theorem IsCylinderFockInterpolatingSet.isCylinderSeparated_and_upperBeurlingDensity_le
    {α ν : ℝ} [hα : Fact (0 < α)] {Z : Set ℂ} (hZ : IsCylinderFockInterpolatingSet α ν Z) :
    IsCylinderSeparated Z ∧ cylinderUpperBeurlingDensity Z ≤ α / Real.pi := by
  have hpos : 0 < α := hα.out
  have hZ_sep : IsCylinderSeparated Z := hZ.isCylinderSeparated
  refine ⟨hZ_sep, ?_⟩
  obtain ⟨hZ_sub, M₀, hM₀⟩ := (isCylinderFockInterpolatingSet_def α ν Z).mp hZ
  obtain ⟨A, B, hRiesz⟩ :=
    (exists_isInterpolatingSet_cylinderFock_iff_exists_isRieszSequence (α := α) (ν := ν) Z).mp
      ⟨M₀, hM₀⟩
  have hA : 0 < A := (InnerProductSpace.isRieszSequence_iff.mp hRiesz).1
  let C_tail : ℝ :=
    A⁻¹ * ((cylinderKernelLowerBound α)⁻¹ * (α / Real.pi) * kernelStripHorizSum α) ^ 2
  have hC_tail_nn : 0 ≤ C_tail := by
    have hksh_nn := kernelStripHorizSum_nonneg α
    positivity
  refine le_of_forall_pos_lt_add fun ε₀ hε₀ ↦ ?_
  let ε : ℝ := min (1 / 2) (ε₀ / (3 * (α / Real.pi + 1)))
  have hε_pos : 0 < ε := by positivity
  have hε_lt_one : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have htend_tail : Tendsto (fun S : ℝ ↦ ∫ u in {u : ℝ | S ≤ |u|}, Real.exp (-α * u ^ 2))
      atTop (𝓝 0) := by
    have hint_u : Integrable (fun u : ℝ ↦ Real.exp (-α * u ^ 2)) volume :=
      integrable_exp_neg_mul_sq hα.out
    have hlim : Tendsto (fun n : ℝ ↦
        ∫ u : ℝ, {u : ℝ | n ≤ |u|}.indicator (fun u ↦ Real.exp (-α * u ^ 2)) u)
        atTop (𝓝 <| ∫ _ : ℝ, (0 : ℝ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun u : ℝ ↦ Real.exp (-α * u ^ 2))
        (Eventually.of_forall fun n ↦ (hint_u.aestronglyMeasurable.indicator
          (measurableSet_Ici.preimage continuous_abs.measurable)))
        (Eventually.of_forall fun n ↦ ae_of_all _ fun u ↦ by
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)]
          by_cases hm : u ∈ {u : ℝ | n ≤ |u|}
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]; exact (Real.exp_pos _).le)
        hint_u (ae_of_all _ fun u ↦ tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_gt_atTop |u|] with n hn
      exact (Set.indicator_of_notMem (not_le.mpr hn) _).symm
    rw [integral_zero] at hlim
    exact hlim.congr fun n ↦
      integral_indicator (measurableSet_Ici.preimage continuous_abs.measurable)
  have hev_S := htend_tail.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < ε / (C_tail + 1)))
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp hev_S
  let S : ℝ := max S₀ 1
  have hS_pos : 0 < S := (zero_lt_one).trans_le (le_max_right _ _)
  have hS_tail : C_tail * (∫ u in {u : ℝ | S ≤ |u|}, Real.exp (-α * u ^ 2)) ≤ ε := by
    have hlt := hS₀ S (le_max_left _ _)
    have hint_nn : 0 ≤ ∫ u in {u : ℝ | S ≤ |u|}, Real.exp (-α * u ^ 2) :=
      setIntegral_nonneg (measurableSet_Ici.preimage continuous_abs.measurable)
        fun _ _ ↦ (Real.exp_pos _).le
    calc C_tail * (∫ u in {u : ℝ | S ≤ |u|}, Real.exp (-α * u ^ 2))
        ≤ (C_tail + 1) * (∫ u in {u : ℝ | S ≤ |u|}, Real.exp (-α * u ^ 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) hint_nn
      _ ≤ (C_tail + 1) * (ε / (C_tail + 1)) :=
          mul_le_mul_of_nonneg_left hlt.le (by linarith)
      _ = ε := mul_div_cancel₀ _ (by linarith)
  have hrect_bound : ∀ (w : ℂ) (R : ℝ), w ∈ cylinderStrip → 0 < R →
      ((Z ∩ stripRect w R).ncard : ℝ) ≤
        ((α / Real.pi) * (R + 2 * S) + 2) / (1 - ε) := by
    intro w R hw hR
    have hF_fin : (Z ∩ stripRect w R).Finite :=
      hZ_sep.hasBoundedStripCounts.finite_inter_stripRect w R
    let F_Z : Finset Z := (hF_fin.preimage Subtype.val_injective.injOn).toFinset
    have hFZ_card : (F_Z.card : ℝ) = ((Z ∩ stripRect w R).ncard : ℝ) := by
      have himg : Subtype.val '' (F_Z : Set Z) = Z ∩ stripRect w R := by
        ext z
        simp only [F_Z, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
          Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.1, h⟩⟩
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    let kZ : Z → CylinderFockSpace α ν := fun x ↦ cylinderFockNormKernel α ν x.1
    let V : Submodule ℂ (CylinderFockSpace α ν) := Submodule.span ℂ (kZ '' (F_Z : Set Z))
    have hV_fin : FiniteDimensional ℂ V :=
      FiniteDimensional.span_of_finite ℂ (F_Z.finite_toSet.image kZ)
    have hV_rank : (Module.finrank ℂ V : ℝ) = ((Z ∩ stripRect w R).ncard : ℝ) := by
      rw [hRiesz.finrank_span_image_eq_card F_Z, hFZ_card]
    have htrace := finrank_span_trace_eq V
    have hsplit_eq :
        (∫ z in cylinderStrip,
          ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) =
        (∫ z in stripRect w (R + 2 * S),
          ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) +
        (∫ z in cylinderStrip \ stripRect w (R + 2 * S),
          ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) := by
      have hdisj : Disjoint (stripRect w (R + 2 * S)) (cylinderStrip \ stripRect w (R + 2 * S)) :=
        disjoint_sdiff_self_right
      have hunion : stripRect w (R + 2 * S) ∪ (cylinderStrip \ stripRect w (R + 2 * S)) =
          cylinderStrip := Set.union_sdiff_cancel (stripRect_subset_cylinderStrip w (R + 2 * S))
      rw [← setIntegral_union hdisj (measurableSet_cylinderStrip.diff (measurableSet_stripRect w _))
        (htrace.1.mono_set (stripRect_subset_cylinderStrip w (R + 2 * S)))
        (htrace.1.mono_set sdiff_subset), hunion]
    have hinner_bd :
        (∫ z in stripRect w (R + 2 * S),
          ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ≤
        (α / Real.pi) * (R + 2 * S) + 2 := by
      let y₀ : ℝ := w.im - (R / 2 + S)
      let M : ℕ := Nat.ceil ((R + 2 * S) / (Real.pi / α)) + 1
      let slab (m : ℕ) : Set ℂ :=
        stripSlab (y₀ + (m : ℝ) * (Real.pi / α)) (y₀ + ((m : ℝ) + 1) * (Real.pi / α))
      have hslab_cov : stripRect w (R + 2 * S) ⊆ ⋃ m ∈ Finset.range M, slab m := by
        intro z hz
        rw [mem_stripRect_iff] at hz
        have hy_diff : 0 ≤ z.im - y₀ := by dsimp only [y₀]; linarith [hz.2.1]
        have hy_hi : z.im - y₀ ≤ R + 2 * S := by dsimp only [y₀]; linarith [hz.2.2]
        let m : ℕ := Nat.floor ((z.im - y₀) / (Real.pi / α))
        have hm_le : (m : ℝ) ≤ (z.im - y₀) / (Real.pi / α) :=
          Nat.floor_le (div_nonneg hy_diff (div_pos Real.pi_pos hpos).le)
        have hm_lt : (z.im - y₀) / (Real.pi / α) < (m : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hm_M : m < M := by
          have hq : (z.im - y₀) / (Real.pi / α) ≤ (R + 2 * S) / (Real.pi / α) :=
            div_le_div_of_nonneg_right hy_hi (div_pos Real.pi_pos hpos).le
          have hc : (R + 2 * S) / (Real.pi / α) ≤ Nat.ceil ((R + 2 * S) / (Real.pi / α)) :=
            Nat.le_ceil _
          have hlt_real : (m : ℝ) < (M : ℝ) := by dsimp only [M]; push_cast; linarith
          exact Nat.cast_lt.mp hlt_real
        refine mem_biUnion (Finset.mem_range.mpr hm_M) ⟨hz.1, ?_, ?_⟩
        · have := (le_div_iff₀ (div_pos Real.pi_pos hpos)).mp hm_le; linarith
        · have := (div_lt_iff₀ (div_pos Real.pi_pos hpos)).mp hm_lt; linarith
      have hslab_int : ∀ m : ℕ,
          IntegrableOn (fun z : ℂ ↦ ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
            (slab m) volume ∧
          (∫ z in slab m, ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) = 1 := by
        intro m
        have heq : slab m = stripSlab (y₀ + (m : ℝ) * (Real.pi / α))
            ((y₀ + (m : ℝ) * (Real.pi / α)) + Real.pi / α) := by
          dsimp only [slab]; congr 1; ring
        rw [heq]; exact integral_stripSlab_kernel_diag _
      have hslab_disj :
          Set.Pairwise (↑(Finset.range M) : Set ℕ) (Function.onFun Disjoint slab) := by
        intro m₁ _ m₂ _ hne
        dsimp only [Function.onFun]; rw [Set.disjoint_left]; intro z hz1 hz2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have hm1 : (m₁ + 1 : ℝ) ≤ m₂ := by exact_mod_cast hlt
          have hpos_step : 0 < Real.pi / α := div_pos Real.pi_pos hpos
          have hz1_hi : z.im < y₀ + ((m₁ : ℝ) + 1) * (Real.pi / α) := hz1.2.2
          have hz2_lo : y₀ + (m₂ : ℝ) * (Real.pi / α) ≤ z.im := hz2.2.1
          nlinarith
        · have hm2 : (m₂ + 1 : ℝ) ≤ m₁ := by exact_mod_cast hlt
          have hpos_step : 0 < Real.pi / α := div_pos Real.pi_pos hpos
          have hz2_hi : z.im < y₀ + ((m₂ : ℝ) + 1) * (Real.pi / α) := hz2.2.2
          have hz1_lo : y₀ + (m₁ : ℝ) * (Real.pi / α) ≤ z.im := hz1.2.1
          nlinarith
      have hint_cov :
          IntegrableOn (fun z : ℂ ↦ ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
            (⋃ m ∈ Finset.range M, slab m) volume :=
        integrableOn_finset_iUnion.mpr fun m _ ↦ (hslab_int m).1
      calc (∫ z in stripRect w (R + 2 * S),
              ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
          ≤ ∫ z in stripRect w (R + 2 * S),
              ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) := by
            refine setIntegral_mono_on (htrace.1.mono_set (stripRect_subset_cylinderStrip w _))
              (hint_cov.mono_set hslab_cov) (measurableSet_stripRect w _) fun z _ ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _)
                (Submodule.norm_starProjection_apply_le V (cylinderFockKernel α ν z)) 2)
              (Real.exp_pos _).le
        _ ≤ ∫ z in (⋃ m ∈ Finset.range M, slab m),
              ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) :=
            setIntegral_mono_set hint_cov (ae_of_all _ fun _ ↦ by positivity)
              (Eventually.of_forall fun _ h ↦ hslab_cov h)
        _ = ∑ m ∈ Finset.range M,
              ∫ z in slab m, ‖cylinderFockKernel α ν z‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) :=
            integral_biUnion_finset (Finset.range M) (fun _ _ ↦ measurableSet_stripSlab _ _)
              hslab_disj (fun m _ ↦ (hslab_int m).1)
        _ = (M : ℝ) := by simp_rw [fun m ↦ (hslab_int m).2]; simp
        _ ≤ ((R + 2 * S) / (Real.pi / α) + 1) + 1 := by
            dsimp only [M]; push_cast
            linarith [Nat.ceil_lt_add_one (div_nonneg (by positivity : 0 ≤ R + 2 * S)
              (div_pos Real.pi_pos hpos).le)]
        _ = (α / Real.pi) * (R + 2 * S) + 2 := by field_simp [Real.pi_pos.ne', hpos.ne']; ring
    have houter_bd :
        (∫ z in cylinderStrip \ stripRect w (R + 2 * S),
          ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)) ≤
        ε * ((Z ∩ stripRect w R).ncard : ℝ) := by
      have hdom_int : IntegrableOn (fun z : ℂ ↦
          ∑ x ∈ F_Z, C_tail * Real.exp (-α * (z.im - x.1.im) ^ 2))
          (cylinderStrip \ stripRect w (R + 2 * S)) volume := by
        refine integrable_finsetSum F_Z fun x hx ↦ ?_
        have hx_rect : x.1 ∈ stripRect w R :=
          ((hF_fin.preimage Subtype.val_injective.injOn).mem_toFinset.mp hx).2
        exact (integral_tail_gaussian_le hpos hx_rect).1.const_mul C_tail
      have hdom_pt : ∀ z ∈ cylinderStrip \ stripRect w (R + 2 * S),
          ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2) ≤
            ∑ x ∈ F_Z, C_tail * Real.exp (-α * (z.im - x.1.im) ^ 2) := fun z hz ↦ by
        have hproj := hRiesz.norm_starProjection_span_image_sq_le F_Z (cylinderFockKernel α ν z)
        calc ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2)
            ≤ (A⁻¹ * ∑ x ∈ F_Z, ‖⟪kZ x, cylinderFockKernel α ν z⟫_ℂ‖ ^ 2) *
                Real.exp (-α * ‖z‖ ^ 2) :=
              mul_le_mul_of_nonneg_right hproj (Real.exp_pos _).le
          _ = ∑ x ∈ F_Z, A⁻¹ * (‖⟪kZ x, cylinderFockKernel α ν z⟫_ℂ‖ ^ 2 *
                Real.exp (-α * ‖z‖ ^ 2)) := by
              rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ ∑ x ∈ F_Z, C_tail * Real.exp (-α * (z.im - x.1.im) ^ 2) := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              have hle := norm_inner_normKer_ker_mul_exp_sq_le (α := α) (ν := ν)
                (hZ_sub x.2) hz.1
              have hmul := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hA.le)
              simpa only [C_tail, mul_assoc] using hmul
      calc (∫ z in cylinderStrip \ stripRect w (R + 2 * S),
              ‖V.starProjection (cylinderFockKernel α ν z)‖ ^ 2 * Real.exp (-α * ‖z‖ ^ 2))
          ≤ ∫ z in cylinderStrip \ stripRect w (R + 2 * S),
              ∑ x ∈ F_Z, C_tail * Real.exp (-α * (z.im - x.1.im) ^ 2) :=
            setIntegral_mono_on (htrace.1.mono_set sdiff_subset) hdom_int
              (measurableSet_cylinderStrip.diff (measurableSet_stripRect w _)) hdom_pt
        _ = ∑ x ∈ F_Z, ∫ z in cylinderStrip \ stripRect w (R + 2 * S),
              C_tail * Real.exp (-α * (z.im - x.1.im) ^ 2) := by
            refine integral_finsetSum F_Z fun x hx ↦ ?_
            have hx_rect : x.1 ∈ stripRect w R :=
              ((hF_fin.preimage Subtype.val_injective.injOn).mem_toFinset.mp hx).2
            exact (integral_tail_gaussian_le hpos hx_rect).1.const_mul C_tail
        _ ≤ ∑ _ ∈ F_Z, ε := by
            refine Finset.sum_le_sum fun x hx ↦ ?_
            have hx_rect : x.1 ∈ stripRect w R :=
              ((hF_fin.preimage Subtype.val_injective.injOn).mem_toFinset.mp hx).2
            rw [integral_const_mul]
            exact (mul_le_mul_of_nonneg_left
              (integral_tail_gaussian_le hpos hx_rect).2 hC_tail_nn).trans hS_tail
        _ = ε * ((Z ∩ stripRect w R).ncard : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, hFZ_card, mul_comm]
    have hcombine :
        (1 - ε) * ((Z ∩ stripRect w R).ncard : ℝ) ≤ (α / Real.pi) * (R + 2 * S) + 2 := by
      linarith [htrace.2, hV_rank]
    exact (le_div_iff₀' (sub_pos.mpr hε_lt_one)).mpr hcombine
  have hmax_bound : ∀ R : ℝ, 0 < R →
      (cylinderMaxRectCount Z R : ℝ) / R ≤
        (((α / Real.pi) * (R + 2 * S) + 2) / (1 - ε)) / R := by
    intro R hR
    refine div_le_div_of_nonneg_right ?_ hR.le
    let B : ℝ := ((α / Real.pi) * (R + 2 * S) + 2) / (1 - ε)
    have hB_nn : 0 ≤ B := div_nonneg (by positivity) (sub_nonneg.mpr hε_lt_one.le)
    have hle_floor : cylinderMaxRectCount Z R ≤ Nat.floor B :=
      (cylinderMaxRectCount_le_iff hZ_sep.hasBoundedStripCounts hR).mpr fun w hw ↦
        Nat.le_floor (hrect_bound w R hw hR)
    exact (Nat.cast_le.mpr hle_floor).trans (Nat.floor_le hB_nn)
  have hlim_rhs : Tendsto (fun R : ℝ ↦ (((α / Real.pi) * (R + 2 * S) + 2) / (1 - ε)) / R)
      atTop (𝓝 ((α / Real.pi) / (1 - ε))) := by
    have h1 : Tendsto (fun R : ℝ ↦ (α / Real.pi) / (1 - ε) +
        ((α / Real.pi) * (2 * S) + 2) / (1 - ε) * R⁻¹) atTop
        (𝓝 ((α / Real.pi) / (1 - ε) + ((α / Real.pi) * (2 * S) + 2) / (1 - ε) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atTop_zero)
    rw [mul_zero, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    field_simp [hR.ne', (sub_pos.mpr hε_lt_one).ne']; ring
  have hb_Z_ge : IsBoundedUnder (· ≥ ·) atTop
      (fun r : ℝ ↦ (cylinderMaxRectCount Z r : ℝ) / r) :=
    isBoundedUnder_of_eventually_ge (a := 0)
      ((eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ div_nonneg (Nat.cast_nonneg _) (by linarith))
  have hdens_le : cylinderUpperBeurlingDensity Z ≤ (α / Real.pi) / (1 - ε) := by
    rw [cylinderUpperBeurlingDensity_def]
    refine le_of_forall_gt_imp_ge_of_dense fun B' hB' ↦ ?_
    have hev := (hlim_rhs.eventually (gt_mem_nhds hB')).and (eventually_gt_atTop (0 : ℝ))
    refine limsup_le_of_le hb_Z_ge.isCobounded_flip (hev.mono fun R ⟨hR1, hR2⟩ ↦ ?_)
    exact (hmax_bound R hR2).trans hR1.le
  have hfinal : (α / Real.pi) / (1 - ε) < α / Real.pi + ε₀ := by
    have h1 : (α / Real.pi) / (1 - ε) - α / Real.pi = (α / Real.pi) * ε / (1 - ε) := by
      field_simp [(sub_pos.mpr hε_lt_one).ne']; ring
    have hhalf : 1 / 2 ≤ 1 - ε := by
      linarith [min_le_left (1 / 2 : ℝ) (ε₀ / (3 * (α / Real.pi + 1)))]
    have hnum : (α / Real.pi) * ε ≤ ε₀ / 3 := by
      have hmin := min_le_right (1 / 2 : ℝ) (ε₀ / (3 * (α / Real.pi + 1)))
      calc (α / Real.pi) * ε ≤ (α / Real.pi) * (ε₀ / (3 * (α / Real.pi + 1))) :=
            mul_le_mul_of_nonneg_left hmin (by positivity)
        _ ≤ (α / Real.pi + 1) * (ε₀ / (3 * (α / Real.pi + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε₀ / 3 := by field_simp [(by positivity : 0 < α / Real.pi + 1).ne']
    have hdiff : (α / Real.pi) * ε / (1 - ε) ≤ (ε₀ / 3) / (1 / 2) :=
      div_le_div₀ (by positivity) hnum (by norm_num) hhalf
    linarith
  exact hdens_le.trans_lt hfinal

end Papers.arxiv_2412_21094
