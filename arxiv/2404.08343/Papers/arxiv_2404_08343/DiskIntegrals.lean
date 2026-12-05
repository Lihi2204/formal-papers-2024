module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Boqun Zhao,
   Xingqi Zhang, Yuanwei Liu, "On the Impact of Reactive Region on the Near-Field Channel Gain",
   arXiv:2404.08343 (v1), https://arxiv.org/abs/2404.08343. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_08343.SystemModel

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polar Disk Bounds and Asymptotic Double Integrals (arXiv:2404.08343v1, Appendix)

Formalizes the geometric inscribed/circumscribed disk sandwich (`Figure: Geometry`), the exact
polar-coordinate evaluation of the radial disk integral `f̂ₙ(R)`, the shift-invariance ratio
limit, and the asymptotic convergence of the rectangular double integrals `∬_ℋ fₙ(x, z) dx dz`
as `Mₓ, M_z → ∞` and `Lₓ, L_z → ∞`.

## Main declarations
* `Papers.arxiv_2404_08343.closedDisk`: closed disk `{p ∈ ℝ × ℝ | p.1² + p.2² ≤ R²}`.
* `Papers.arxiv_2404_08343.radialDiskIntegral`: closed-form radial integral `f̂ₙ(R)`.
* `Papers.arxiv_2404_08343.integral_closedDisk_eq_radialDiskIntegral`: polar evaluation of
  `∬_{D(R)} (x² + z² + Ψ²)^(-n/2) dx dz = f̂ₙ(R)`.
* `Papers.arxiv_2404_08343.radialDiskIntegral_inscribed_lt_box_integral`,
  `box_integral_lt_radialDiskIntegral_circumscribed`: strict inscribed and circumscribed disk
  sandwich bounds.
* `Papers.arxiv_2404_08343.tendsto_spdBox_kernelFn_integral`,
  `tendsto_capBox_kernelFn_integral`: asymptotic double-integral limits for `n ≥ 3`.

## Source correspondence
* `Manuscript.tex`, Appendix, equations (34)–(42) and Figure 5.
-/

public section

namespace Papers.arxiv_2404_08343

open Real MeasureTheory Set Filter
open scoped Topology

/-! ### Closed Disks and Radial Polar Integral Formula -/

/-- Closed disk `{(x, z) ∈ ℝ × ℝ | x² + z² ≤ R²}` of radius `R`. -/
noncomputable def closedDisk (R : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2}

theorem closedDisk_def (R : ℝ) :
    closedDisk R = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2} := by
  unfold closedDisk; rfl

theorem mem_closedDisk_iff {R : ℝ} {p : ℝ × ℝ} :
    p ∈ closedDisk R ↔ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := by
  rw [closedDisk_def]; rfl

theorem isCompact_closedDisk (R : ℝ) : IsCompact (closedDisk R) := by
  rw [closedDisk_def]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact isClosed_le (by fun_prop) continuous_const
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨|R|, fun p hp ↦ ?_⟩
    change p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 at hp
    have h1 : |p.1| ≤ |R| := by
      have : p.1 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg p.2]
      exact sq_le_sq.mp this
    have h2 : |p.2| ≤ |R| := by
      have : p.2 ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg p.1]
      exact sq_le_sq.mp this
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le h1 h2

theorem measurableSet_closedDisk (R : ℝ) : MeasurableSet (closedDisk R) :=
  (isCompact_closedDisk R).measurableSet

/-- Closed-form radial integral `f̂ₙ(R) = (π / (n/2 - 1)) (Ψ^(2 - n) - (Ψ² + R²)^(1 - n/2))`
over the disk of radius `R` (Appendix, eq. (36)–(37)). -/
noncomputable def radialDiskIntegral (Ψ : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  (Real.pi / ((n : ℝ) / 2 - 1)) * (Ψ ^ (2 - (n : ℤ)) - (Ψ ^ 2 + R ^ 2) ^ (1 - (n : ℝ) / 2))

theorem radialDiskIntegral_def (Ψ : ℝ) (n : ℕ) (R : ℝ) :
    radialDiskIntegral Ψ n R =
      (Real.pi / ((n : ℝ) / 2 - 1)) *
        (Ψ ^ (2 - (n : ℤ)) - (Ψ ^ 2 + R ^ 2) ^ (1 - (n : ℝ) / 2)) := by
  unfold radialDiskIntegral; rfl

/-- Inscribed disk inclusion `D(min(Aₓ, A_z)) ⊆ [-Aₓ, Aₓ] × [-A_z, A_z]` (Figure 5). -/
theorem closedDisk_inscribed_subset_box {Ax Az : ℝ} (hAx : 0 ≤ Ax) (hAz : 0 ≤ Az) :
    closedDisk (min Ax Az) ⊆ Icc (-Ax) Ax ×ˢ Icc (-Az) Az := by
  intro p hp
  rw [mem_closedDisk_iff] at hp
  have hmin : 0 ≤ min Ax Az := le_min hAx hAz
  have hxsq : p.1 ^ 2 ≤ Ax ^ 2 := by
    calc
      p.1 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := le_add_of_nonneg_right (sq_nonneg p.2)
      _ ≤ (min Ax Az) ^ 2 := hp
      _ ≤ Ax ^ 2 := pow_le_pow_left₀ hmin (min_le_left Ax Az) 2
  have hzsq : p.2 ^ 2 ≤ Az ^ 2 := by
    calc
      p.2 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := le_add_of_nonneg_left (sq_nonneg p.1)
      _ ≤ (min Ax Az) ^ 2 := hp
      _ ≤ Az ^ 2 := pow_le_pow_left₀ hmin (min_le_right Ax Az) 2
  rw [mem_prod, mem_Icc, mem_Icc]
  exact ⟨abs_le_of_sq_le_sq' hxsq hAx, abs_le_of_sq_le_sq' hzsq hAz⟩

/-- Circumscribed disk inclusion `[-Aₓ, Aₓ] × [-A_z, A_z] ⊆ D(√(Aₓ² + A_z²))` (Figure 5). -/
theorem box_subset_closedDisk_circumscribed (Ax Az : ℝ) :
    Icc (-Ax) Ax ×ˢ Icc (-Az) Az ⊆ closedDisk (Real.sqrt (Ax ^ 2 + Az ^ 2)) := by
  intro p hp
  rw [mem_prod, mem_Icc, mem_Icc] at hp
  rw [mem_closedDisk_iff, Real.sq_sqrt (by positivity)]
  have hx : p.1 ^ 2 ≤ Ax ^ 2 :=
    sq_le_sq.mpr (abs_le.mpr ⟨by linarith [hp.1.1, le_abs_self Ax],
      le_trans hp.1.2 (le_abs_self Ax)⟩)
  have hz : p.2 ^ 2 ≤ Az ^ 2 :=
    sq_le_sq.mpr (abs_le.mpr ⟨by linarith [hp.2.1, le_abs_self Az],
      le_trans hp.2.2 (le_abs_self Az)⟩)
  linarith

private lemma hasDerivAt_radialPrimitive {Ψ : ℝ} (hΨ : 0 < Ψ) {n : ℕ} (hn : 3 ≤ n) (ρ : ℝ) :
    HasDerivAt (fun t ↦ -((t ^ 2 + Ψ ^ 2) ^ (1 - (n : ℝ) / 2)) / ((n : ℝ) - 2))
      (ρ * (ρ ^ 2 + Ψ ^ 2) ^ (-(n : ℝ) / 2)) ρ := by
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hden : (n : ℝ) - 2 ≠ 0 := by linarith
  have hbase : ρ ^ 2 + Ψ ^ 2 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + Ψ ^ 2) (2 * ρ) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).add_const (Ψ ^ 2)
  have h2 :
      HasDerivAt (fun t : ℝ ↦ (t ^ 2 + Ψ ^ 2) ^ (1 - (n : ℝ) / 2))
        ((2 * ρ) * (1 - (n : ℝ) / 2) * (ρ ^ 2 + Ψ ^ 2) ^ ((1 - (n : ℝ) / 2) - 1)) ρ :=
    HasDerivAt.rpow_const (p := 1 - (n : ℝ) / 2) h1 (Or.inl hbase)
  have h3 :
      HasDerivAt (fun t ↦ -((t ^ 2 + Ψ ^ 2) ^ (1 - (n : ℝ) / 2)) / ((n : ℝ) - 2))
        (-((2 * ρ) * (1 - (n : ℝ) / 2) * (ρ ^ 2 + Ψ ^ 2) ^ ((1 - (n : ℝ) / 2) - 1)) /
          ((n : ℝ) - 2)) ρ :=
    (h2.neg).div_const ((n : ℝ) - 2)
  convert h3 using 1
  have hexp : (1 - (n : ℝ) / 2) - 1 = -(n : ℝ) / 2 := by ring
  rw [hexp]
  field_simp [hden]
  ring

private lemma intervalIntegral_radial {Ψ : ℝ} (hΨ : 0 < Ψ) {n : ℕ} (hn : 3 ≤ n) (R : ℝ) :
    ∫ ρ in (0 : ℝ)..R, ρ * (ρ ^ 2 + Ψ ^ 2) ^ (-(n : ℝ) / 2) =
      (1 / ((n : ℝ) - 2)) * (Ψ ^ (2 - (n : ℤ)) - (Ψ ^ 2 + R ^ 2) ^ (1 - (n : ℝ) / 2)) := by
  have hcont : Continuous (fun ρ : ℝ ↦ ρ * (ρ ^ 2 + Ψ ^ 2) ^ (-(n : ℝ) / 2)) := by
    refine continuous_id.mul (Continuous.rpow (by fun_prop) continuous_const fun ρ ↦ Or.inl ?_)
    positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun ρ _ ↦ hasDerivAt_radialPrimitive hΨ hn ρ) (hcont.intervalIntegrable (a := 0) (b := R))]
  have hzero : (0 ^ 2 + Ψ ^ 2) ^ (1 - (n : ℝ) / 2) = Ψ ^ (2 - (n : ℤ)) := by
    rw [zero_pow two_ne_zero, zero_add]
    have hpow2 : Ψ ^ 2 = Ψ ^ (2 : ℝ) := (Real.rpow_two Ψ).symm
    rw [hpow2, ← Real.rpow_mul hΨ.le]
    have hexp : (2 : ℝ) * (1 - (n : ℝ) / 2) = ((2 - (n : ℤ) : ℤ) : ℝ) := by
      push_cast
      ring
    rw [hexp, Real.rpow_intCast]
  rw [hzero]
  have hcomm : R ^ 2 + Ψ ^ 2 = Ψ ^ 2 + R ^ 2 := add_comm _ _
  rw [hcomm]
  ring

/-- Polar-coordinate evaluation of the 2D integral of `(x² + z² + Ψ²)^(-n/2)` over the closed
disk of radius `R > 0` (Appendix, eq. (36)–(37)). -/
theorem integral_closedDisk_eq_radialDiskIntegral
    {Ψ : ℝ} (hΨ : 0 < Ψ) {n : ℕ} (hn : 3 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∫ p in closedDisk R, kernelFn 0 Ψ 0 n p.1 p.2 = radialDiskIntegral Ψ n R := by
  rw [← integral_indicator (measurableSet_closedDisk R), ← integral_comp_polarCoord_symm]
  have heq_on :
      EqOn
        (fun p : ℝ × ℝ ↦ p.1 • (closedDisk R).indicator (fun q ↦ kernelFn 0 Ψ 0 n q.1 q.2)
          (polarCoord.symm p))
        ((Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi).indicator
          (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2 + Ψ ^ 2) ^ (-(n : ℝ) / 2)))
        polarCoord.target := by
    intro p hp
    rw [polarCoord_target, mem_prod, mem_Ioi] at hp
    have hnorm :
        (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
      simp only [polarCoord_symm_apply]
      calc
        (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
            = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hmem :
        polarCoord.symm p ∈ closedDisk R ↔ p ∈ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi := by
      rw [mem_closedDisk_iff, hnorm, mem_prod, mem_Ioc]
      refine ⟨fun hsq ↦ ⟨⟨hp.1, ?_⟩, hp.2⟩, fun hmem' ↦ ?_⟩
      · nlinarith [hp.1, hR]
      · exact pow_le_pow_left₀ hp.1.le hmem'.1.2 2
    by_cases hmemD : polarCoord.symm p ∈ closedDisk R
    · have hmemP : p ∈ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi := hmem.mp hmemD
      dsimp only
      rw [indicator_of_mem hmemD, indicator_of_mem hmemP, smul_eq_mul, kernelFn_def]
      congr 2
      linarith [hnorm]
    · have hmemP : p ∉ Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi := fun h ↦ hmemD (hmem.mpr h)
      dsimp only
      rw [indicator_of_notMem hmemD, indicator_of_notMem hmemP, smul_zero]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet heq_on]
  have hsub : Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    exact prod_mono Ioc_subset_Ioi_self Subset.rfl
  rw [setIntegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo), inter_eq_right.mpr hsub]
  have hint_compact :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2 + Ψ ^ 2) ^ (-(n : ℝ) / 2))
        (Icc 0 R ×ˢ Icc (-Real.pi) Real.pi) := by
    refine ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc) ?_
    refine Continuous.continuousOn (continuous_fst.mul
      (Continuous.rpow (by fun_prop) continuous_const fun p ↦ Or.inl ?_))
    positivity
  have hint_prod :
      IntegrableOn (fun p : ℝ × ℝ ↦ p.1 * (p.1 ^ 2 + Ψ ^ 2) ^ (-(n : ℝ) / 2))
        (Ioc 0 R ×ˢ Ioo (-Real.pi) Real.pi) :=
    hint_compact.mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  rw [MeasureTheory.Measure.volume_eq_prod, setIntegral_prod _ hint_prod]
  simp_rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_neg_eq_add, ← two_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hR.le,
    intervalIntegral_radial hΨ hn R, radialDiskIntegral_def]
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hd1 : (n : ℝ) - 2 ≠ 0 := by linarith
  have hd2 : (n : ℝ) / 2 - 1 ≠ 0 := by linarith
  field_simp [hd1, hd2]

/-! ### Strict Inscribed and Circumscribed Disk Sandwich Bounds -/

/-- Strict monotonicity of `R ↦ f̂ₙ(R)` for `R > 0`, `Ψ > 0`, and `n ≥ 3`. -/
theorem radialDiskIntegral_strictMono
    {Ψ : ℝ} (hΨ : 0 < Ψ) {n : ℕ} (hn : 3 ≤ n) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hlt : R₁ < R₂) :
    radialDiskIntegral Ψ n R₁ < radialDiskIntegral Ψ n R₂ := by
  rw [radialDiskIntegral_def, radialDiskIntegral_def]
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpre : 0 < Real.pi / ((n : ℝ) / 2 - 1) := div_pos Real.pi_pos (by linarith)
  have hexp : 1 - (n : ℝ) / 2 < 0 := by linarith
  have hbase1 : 0 < Ψ ^ 2 + R₁ ^ 2 := by positivity
  have hbase_lt : Ψ ^ 2 + R₁ ^ 2 < Ψ ^ 2 + R₂ ^ 2 := by nlinarith
  have hrpow_lt :
      (Ψ ^ 2 + R₂ ^ 2) ^ (1 - (n : ℝ) / 2) < (Ψ ^ 2 + R₁ ^ 2) ^ (1 - (n : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_neg hbase1 hbase_lt hexp
  exact mul_lt_mul_of_pos_left (by linarith) hpre

private lemma setIntegral_strict_mono_of_open_gap
    {f : ℝ × ℝ → ℝ} (hf_cont : Continuous f) (hf_pos : ∀ p, 0 < f p)
    {S T : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S) (hT_comp : IsCompact T)
    (hST : S ⊆ T) {U : Set (ℝ × ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hUT : U ⊆ T) (hUS : Disjoint U S) :
    ∫ p in S, f p < ∫ p in T, f p := by
  have hf_intT : IntegrableOn f T := hf_cont.continuousOn.integrableOn_compact hT_comp
  have hf_intS : IntegrableOn f S := hf_intT.mono_set hST
  have hdiff_meas : MeasurableSet (T \ S) := hT_comp.measurableSet.diff hS_meas
  have hsplit : ∫ p in T, f p = (∫ p in S, f p) + (∫ p in T \ S, f p) := by
    rw [← setIntegral_union (disjoint_sdiff_self_right) hdiff_meas hf_intS
      (hf_intT.mono_set sdiff_subset), union_sdiff_cancel hST]
  have hU_sub : U ⊆ T \ S := subset_sdiff.mpr ⟨hUT, hUS⟩
  have hpos_diff : 0 < ∫ p in T \ S, f p := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun p ↦ (hf_pos p).le) (hf_intT.mono_set sdiff_subset)]
    have hsupp : Function.support f = univ := by
      ext p
      simp [(hf_pos p).ne']
    rw [hsupp, univ_inter]
    exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)
  linarith

/-- Strict lower disk bound `f̂ₙ(min(Aₓ, A_z)) < ∬_{[-Aₓ, Aₓ] × [-A_z, A_z]} (x² + z² + Ψ²)^(-n/2)`
for `Aₓ, A_z > 0` (Appendix, eq. (38) lower bound). -/
theorem radialDiskIntegral_inscribed_lt_box_integral
    {Ψ : ℝ} (hΨ : 0 < Ψ) {n : ℕ} (hn : 3 ≤ n) {Ax Az : ℝ} (hAx : 0 < Ax) (hAz : 0 < Az) :
    radialDiskIntegral Ψ n (min Ax Az) <
      ∫ p in Icc (-Ax) Ax ×ˢ Icc (-Az) Az, kernelFn 0 Ψ 0 n p.1 p.2 := by
  set R₁ := min Ax Az
  have hR₁ : 0 < R₁ := lt_min hAx hAz
  rw [← integral_closedDisk_eq_radialDiskIntegral hΨ hn hR₁]
  set U : Set (ℝ × ℝ) := (Ioo (-Ax) Ax ×ˢ Ioo (-Az) Az) ∩ {p | R₁ ^ 2 < p.1 ^ 2 + p.2 ^ 2}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_const (by fun_prop))
  have hU_ne : U.Nonempty := by
    refine ⟨(Ax * (3 / 4), Az * (3 / 4)), ⟨⟨⟨by linarith, by linarith⟩,
      ⟨by linarith, by linarith⟩⟩, ?_⟩⟩
    have h1 : R₁ ^ 2 ≤ Ax ^ 2 := pow_le_pow_left₀ hR₁.le (min_le_left Ax Az) 2
    have h2 : R₁ ^ 2 ≤ Az ^ 2 := pow_le_pow_left₀ hR₁.le (min_le_right Ax Az) 2
    change R₁ ^ 2 < (Ax * (3 / 4)) ^ 2 + (Az * (3 / 4)) ^ 2
    nlinarith [sq_pos_of_pos hR₁]
  refine setIntegral_strict_mono_of_open_gap
    (continuous_kernelFn 0 hΨ.ne' 0 n) (fun p ↦ kernelFn_pos 0 hΨ.ne' 0 n p.1 p.2)
    (measurableSet_closedDisk R₁) (isCompact_Icc.prod isCompact_Icc)
    (closedDisk_inscribed_subset_box hAx.le hAz.le) hU_open hU_ne ?_ ?_
  · intro p hp
    exact prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp.1
  · rw [disjoint_left]
    intro p hpU hpD
    rw [mem_closedDisk_iff] at hpD
    exact not_lt_of_ge hpD hpU.2

/-- Strict upper disk bound `∬_{[-Aₓ, Aₓ] × [-A_z, A_z]} (x² + z² + Ψ²)^(-n/2) < f̂ₙ(√(Aₓ² + A_z²))`
for `Aₓ, A_z > 0` (Appendix, eq. (38) upper bound). -/
theorem box_integral_lt_radialDiskIntegral_circumscribed
    {Ψ : ℝ} (hΨ : 0 < Ψ) {n : ℕ} (hn : 3 ≤ n) {Ax Az : ℝ} (hAx : 0 < Ax) (hAz : 0 < Az) :
    ∫ p in Icc (-Ax) Ax ×ˢ Icc (-Az) Az, kernelFn 0 Ψ 0 n p.1 p.2 <
      radialDiskIntegral Ψ n (Real.sqrt (Ax ^ 2 + Az ^ 2)) := by
  set R₂ := Real.sqrt (Ax ^ 2 + Az ^ 2)
  have hR₂ : 0 < R₂ := Real.sqrt_pos.mpr (by positivity)
  rw [← integral_closedDisk_eq_radialDiskIntegral hΨ hn hR₂]
  set U : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R₂ ^ 2} ∩ {p : ℝ × ℝ | Az < p.2}
  have hU_open : IsOpen U :=
    (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt continuous_const continuous_snd)
  have hAz_lt_R₂ : Az < R₂ := by
    rw [← Real.sqrt_sq hAz.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg Az) (by nlinarith)
  have hU_ne : U.Nonempty := by
    refine ⟨(0, (Az + R₂) / 2), ⟨?_, ?_⟩⟩
    · change (0 : ℝ) ^ 2 + ((Az + R₂) / 2) ^ 2 < R₂ ^ 2
      rw [zero_pow two_ne_zero, zero_add]
      nlinarith
    · change Az < (Az + R₂) / 2
      linarith
  refine setIntegral_strict_mono_of_open_gap
    (continuous_kernelFn 0 hΨ.ne' 0 n) (fun p ↦ kernelFn_pos 0 hΨ.ne' 0 n p.1 p.2)
    (measurableSet_Icc.prod measurableSet_Icc) (isCompact_closedDisk R₂)
    (box_subset_closedDisk_circumscribed Ax Az) hU_open hU_ne ?_ ?_
  · intro p hp
    rw [mem_closedDisk_iff]
    exact le_of_lt hp.1
  · rw [disjoint_left]
    intro p hpU hpB
    rw [mem_prod, mem_Icc, mem_Icc] at hpB
    exact not_lt_of_ge hpB.2.2 hpU.2

/-! ### Asymptotic Double-Integral Limits -/

/-- Asymptotic limit `lim_{R → ∞} f̂ₙ(R) = π Ψ^(2 - n) / (n / 2 - 1)` for `Ψ > 0` and `n ≥ 3`
(Appendix, eq. (39), `Double_Integral_Bound_Limitataion`). -/
theorem tendsto_radialDiskIntegral_atTop
    {Ψ : ℝ} (_hΨ : 0 < Ψ) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (radialDiskIntegral Ψ n) atTop
      (nhds (Real.pi * Ψ ^ (2 - (n : ℤ)) / ((n : ℝ) / 2 - 1))) := by
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hpos_exp : 0 < (n : ℝ) / 2 - 1 := by linarith
  have hbase_tendsto : Tendsto (fun R : ℝ ↦ Ψ ^ 2 + R ^ 2) atTop atTop :=
    tendsto_atTop_add_const_left atTop (Ψ ^ 2) (tendsto_pow_atTop two_ne_zero)
  have hrpow_tendsto :
      Tendsto (fun R : ℝ ↦ (Ψ ^ 2 + R ^ 2) ^ (1 - (n : ℝ) / 2)) atTop (nhds 0) := by
    refine ((tendsto_rpow_neg_atTop hpos_exp).comp hbase_tendsto).congr fun R ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1
    ring
  have hsub :
      Tendsto (fun R : ℝ ↦ Ψ ^ (2 - (n : ℤ)) - (Ψ ^ 2 + R ^ 2) ^ (1 - (n : ℝ) / 2))
        atTop (nhds (Ψ ^ (2 - (n : ℤ)) - 0)) :=
    tendsto_const_nhds.sub hrpow_tendsto
  have hmul := hsub.const_mul (Real.pi / ((n : ℝ) / 2 - 1))
  convert hmul using 2 with R
  · rw [radialDiskIntegral_def]
  · ring

/-- Translation identity `∬_{[a₁, b₁] × [a₂, b₂]} fₙ(x, z) dx dz =
∬_{[a₁ - Φ, b₁ - Φ] × [a₂ - Θ, b₂ - Θ]} (x² + z² + Ψ²)^(-n/2) dx dz` (Appendix, eq. (34)). -/
theorem integral_shiftedBox_eq_centered
    (Φ Ψ Θ : ℝ) (n : ℕ) (a₁ b₁ a₂ b₂ : ℝ) :
    ∫ p in Icc a₁ b₁ ×ˢ Icc a₂ b₂, kernelFn Φ Ψ Θ n p.1 p.2 =
      ∫ p in Icc (a₁ - Φ) (b₁ - Φ) ×ˢ Icc (a₂ - Θ) (b₂ - Θ), kernelFn 0 Ψ 0 n p.1 p.2 := by
  rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
    ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  rw [← integral_add_right_eq_self _ (Φ, Θ)]
  congr 1 with p
  have hmem :
      p + (Φ, Θ) ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂ ↔
        p ∈ Icc (a₁ - Φ) (b₁ - Φ) ×ˢ Icc (a₂ - Θ) (b₂ - Θ) := by
    simp only [Prod.fst_add, Prod.snd_add, mem_prod, mem_Icc]
    constructor <;> intro h <;> exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  by_cases hp : p ∈ Icc (a₁ - Φ) (b₁ - Φ) ×ˢ Icc (a₂ - Θ) (b₂ - Θ)
  · rw [indicator_of_mem (hmem.mpr hp), indicator_of_mem hp, kernelFn_def, kernelFn_def]
    simp only [Prod.fst_add, Prod.snd_add, add_sub_cancel_right, sub_zero]
  · rw [indicator_of_notMem (fun h ↦ hp (hmem.mp h)), indicator_of_notMem hp]

/-- General rectangular double-integral limit for `kernelFn Φ Ψ Θ n` as half-widths
`(Ax, Az) → (∞, ∞)` (Appendix, eq. (42), `Double_Integral_Limitataion`). -/
theorem tendsto_halfWidthBox_kernelFn_integral
    (Φ : ℝ) {Ψ : ℝ} (hΨ : 0 < Ψ) (Θ : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun p : ℝ × ℝ ↦
      ∫ q in Icc (-p.1) p.1 ×ˢ Icc (-p.2) p.2, kernelFn Φ Ψ Θ n q.1 q.2)
      (atTop ×ˢ atTop)
      (nhds (Real.pi * Ψ ^ (2 - (n : ℤ)) / ((n : ℝ) / 2 - 1))) := by
  have hlim := tendsto_radialDiskIntegral_atTop hΨ hn
  have hEvent : ∀ᶠ p : ℝ × ℝ in atTop ×ˢ atTop, |Φ| + 1 ≤ p.1 ∧ |Θ| + 1 ≤ p.2 :=
    (eventually_ge_atTop (|Φ| + 1)).prod_mk (eventually_ge_atTop (|Θ| + 1))
  have hRin_tendsto :
      Tendsto (fun p : ℝ × ℝ ↦ min (p.1 - |Φ|) (p.2 - |Θ|)) (atTop ×ˢ atTop) atTop := by
    rw [tendsto_atTop]
    intro B
    refine ((eventually_ge_atTop (B + |Φ|)).prod_mk (eventually_ge_atTop (B + |Θ|))).mono
      fun p hp ↦ le_min (by linarith [hp.1]) (by linarith [hp.2])
  have hRout_tendsto :
      Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt ((p.1 + |Φ|) ^ 2 + (p.2 + |Θ|) ^ 2))
        (atTop ×ˢ atTop) atTop := by
    rw [tendsto_atTop]
    intro B
    refine ((eventually_ge_atTop (max B 0)).prod_mk (eventually_ge_atTop (max B 0))).mono
      fun p hp ↦ ?_
    have hp1 : max B 0 ≤ p.1 := hp.1
    have hB0 : B ≤ max B 0 := le_max_left B 0
    have hnonneg : 0 ≤ max B 0 := le_max_right B 0
    calc
      B ≤ max B 0 := hB0
      _ = Real.sqrt ((max B 0) ^ 2) := (Real.sqrt_sq hnonneg).symm
      _ ≤ Real.sqrt ((p.1 + |Φ|) ^ 2 + (p.2 + |Θ|) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have habs : 0 ≤ |Φ| := abs_nonneg Φ
        nlinarith [sq_nonneg (p.2 + |Θ|)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim.comp hRin_tendsto) (hlim.comp hRout_tendsto) ?_ ?_
  · refine hEvent.mono fun p hp ↦ ?_
    dsimp only [Function.comp_apply]
    have hAx_sub : 0 < p.1 - |Φ| := by linarith [hp.1]
    have hAz_sub : 0 < p.2 - |Θ| := by linarith [hp.2]
    rw [integral_shiftedBox_eq_centered]
    have hsub_box :
        Icc (-(p.1 - |Φ|)) (p.1 - |Φ|) ×ˢ Icc (-(p.2 - |Θ|)) (p.2 - |Θ|) ⊆
          Icc (-p.1 - Φ) (p.1 - Φ) ×ˢ Icc (-p.2 - Θ) (p.2 - Θ) := by
      refine prod_mono (Icc_subset_Icc ?_ ?_) (Icc_subset_Icc ?_ ?_)
      · linarith [neg_abs_le Φ]
      · linarith [le_abs_self Φ]
      · linarith [neg_abs_le Θ]
      · linarith [le_abs_self Θ]
    have hint_outer :
        IntegrableOn (fun q : ℝ × ℝ ↦ kernelFn 0 Ψ 0 n q.1 q.2)
          (Icc (-p.1 - Φ) (p.1 - Φ) ×ˢ Icc (-p.2 - Θ) (p.2 - Θ)) :=
      (continuous_kernelFn 0 hΨ.ne' 0 n).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    calc
      radialDiskIntegral Ψ n (min (p.1 - |Φ|) (p.2 - |Θ|))
          ≤ ∫ q in Icc (-(p.1 - |Φ|)) (p.1 - |Φ|) ×ˢ Icc (-(p.2 - |Θ|)) (p.2 - |Θ|),
              kernelFn 0 Ψ 0 n q.1 q.2 :=
            le_of_lt (radialDiskIntegral_inscribed_lt_box_integral hΨ hn hAx_sub hAz_sub)
      _ ≤ ∫ q in Icc (-p.1 - Φ) (p.1 - Φ) ×ˢ Icc (-p.2 - Θ) (p.2 - Θ),
              kernelFn 0 Ψ 0 n q.1 q.2 :=
            setIntegral_mono_set hint_outer
              (ae_of_all _ fun q ↦ (kernelFn_pos 0 hΨ.ne' 0 n q.1 q.2).le)
              (Eventually.of_forall hsub_box)
  · refine hEvent.mono fun p hp ↦ ?_
    dsimp only [Function.comp_apply]
    have hAx_add : 0 < p.1 + |Φ| := by linarith [hp.1, abs_nonneg Φ]
    have hAz_add : 0 < p.2 + |Θ| := by linarith [hp.2, abs_nonneg Θ]
    rw [integral_shiftedBox_eq_centered]
    have hsub_box :
        Icc (-p.1 - Φ) (p.1 - Φ) ×ˢ Icc (-p.2 - Θ) (p.2 - Θ) ⊆
          Icc (-(p.1 + |Φ|)) (p.1 + |Φ|) ×ˢ Icc (-(p.2 + |Θ|)) (p.2 + |Θ|) := by
      refine prod_mono (Icc_subset_Icc ?_ ?_) (Icc_subset_Icc ?_ ?_)
      · linarith [le_abs_self Φ]
      · linarith [neg_abs_le Φ]
      · linarith [le_abs_self Θ]
      · linarith [neg_abs_le Θ]
    have hint_outer :
        IntegrableOn (fun q : ℝ × ℝ ↦ kernelFn 0 Ψ 0 n q.1 q.2)
          (Icc (-(p.1 + |Φ|)) (p.1 + |Φ|) ×ˢ Icc (-(p.2 + |Θ|)) (p.2 + |Θ|)) :=
      (continuous_kernelFn 0 hΨ.ne' 0 n).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    calc
      ∫ q in Icc (-p.1 - Φ) (p.1 - Φ) ×ˢ Icc (-p.2 - Θ) (p.2 - Θ),
          kernelFn 0 Ψ 0 n q.1 q.2
        ≤ ∫ q in Icc (-(p.1 + |Φ|)) (p.1 + |Φ|) ×ˢ Icc (-(p.2 + |Θ|)) (p.2 + |Θ|),
            kernelFn 0 Ψ 0 n q.1 q.2 :=
          setIntegral_mono_set hint_outer
            (ae_of_all _ fun q ↦ (kernelFn_pos 0 hΨ.ne' 0 n q.1 q.2).le)
            (Eventually.of_forall hsub_box)
      _ ≤ radialDiskIntegral Ψ n (Real.sqrt ((p.1 + |Φ|) ^ 2 + (p.2 + |Θ|) ^ 2)) :=
          le_of_lt (box_integral_lt_radialDiskIntegral_circumscribed hΨ hn hAx_add hAz_add)

/-- Asymptotic limit of the SPD rectangular double integral `∬_ℋ fₙ(x, z) dx dz` as
`(Mₓ, M_z) → (∞, ∞)` (Appendix, eq. (42), `Double_Integral_Limitataion`). -/
theorem tendsto_spdBox_kernelFn_integral
    {φ θ d r : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi)
    (hd : 0 < d) (hr : 0 < r) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun p : ℕ × ℕ ↦
      ∫ q in spdBox p.1 p.2 (d / r),
        kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) n q.1 q.2)
      (atTop ×ˢ atTop)
      (nhds (Real.pi * dirCosY φ θ ^ (2 - (n : ℤ)) / ((n : ℝ) / 2 - 1))) := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have hε : 0 < d / r := div_pos hd hr
  have hhalf : 0 < (d / r) / 2 := half_pos hε
  have hmap :
      Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) * (d / r) / 2, (p.2 : ℝ) * (d / r) / 2))
        (atTop ×ˢ atTop) (atTop ×ˢ atTop) := by
    refine Tendsto.prodMk ?_ ?_
    · have h1 : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((d / r) / 2)) atTop atTop :=
        Tendsto.atTop_mul_const hhalf tendsto_natCast_atTop_atTop
      exact (h1.comp tendsto_fst).congr fun p ↦ by dsimp; ring
    · have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) * ((d / r) / 2)) atTop atTop :=
        Tendsto.atTop_mul_const hhalf tendsto_natCast_atTop_atTop
      exact (h2.comp tendsto_snd).congr fun p ↦ by dsimp; ring
  refine ((tendsto_halfWidthBox_kernelFn_integral (dirCosX φ θ) hΨ (dirCosZ θ) hn).comp hmap).congr
    fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [spdBox_def]
  congr 2
  refine Set.ext fun q ↦ ?_
  simp only [mem_prod, mem_Icc]
  constructor <;> intro h <;> exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
    ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩

/-- Shift-invariance ratio limit `lim_{(Mₓ, M_z) → (∞, ∞)} (∬_ℋ fₙ(x, z)) /
(∬_{[-Mₓε/2, Mₓε/2] × [-M_zε/2, M_zε/2]} (x² + z² + Ψ²)^(-n/2)) = 1` (Appendix, eq. (35),
`Received_SNR_Analog_SU_Near_Field_Trans3`). -/
theorem tendsto_shiftedBox_integral_div_centeredBox_integral
    {φ θ d r : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi)
    (hd : 0 < d) (hr : 0 < r) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun p : ℕ × ℕ ↦
      (∫ q in spdBox p.1 p.2 (d / r),
        kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) n q.1 q.2) /
      (∫ q in spdBox p.1 p.2 (d / r),
        kernelFn 0 (dirCosY φ θ) 0 n q.1 q.2))
      (atTop ×ˢ atTop) (nhds 1) := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have hnum := tendsto_spdBox_kernelFn_integral hφ hθ hd hr hn
  have hε : 0 < d / r := div_pos hd hr
  have hhalf : 0 < (d / r) / 2 := half_pos hε
  have hmap :
      Tendsto (fun p : ℕ × ℕ ↦ ((p.1 : ℝ) * (d / r) / 2, (p.2 : ℝ) * (d / r) / 2))
        (atTop ×ˢ atTop) (atTop ×ˢ atTop) := by
    refine Tendsto.prodMk ?_ ?_
    · exact ((Tendsto.atTop_mul_const hhalf tendsto_natCast_atTop_atTop).comp tendsto_fst).congr
        fun p ↦ by dsimp; ring
    · exact ((Tendsto.atTop_mul_const hhalf tendsto_natCast_atTop_atTop).comp tendsto_snd).congr
        fun p ↦ by dsimp; ring
  have hden :
      Tendsto (fun p : ℕ × ℕ ↦
        ∫ q in spdBox p.1 p.2 (d / r), kernelFn 0 (dirCosY φ θ) 0 n q.1 q.2)
        (atTop ×ˢ atTop)
        (nhds (Real.pi * dirCosY φ θ ^ (2 - (n : ℤ)) / ((n : ℝ) / 2 - 1))) := by
    refine ((tendsto_halfWidthBox_kernelFn_integral 0 hΨ 0 hn).comp hmap).congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [spdBox_def]
    congr 2
    refine Set.ext fun q ↦ ?_
    simp only [mem_prod, mem_Icc]
    constructor <;> intro h <;> exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
      ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  have hn_cast : (3 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  have hlim_ne : Real.pi * dirCosY φ θ ^ (2 - (n : ℤ)) / ((n : ℝ) / 2 - 1) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero Real.pi_ne_zero (zpow_ne_zero _ hΨ.ne')) ?_
    linarith
  have hdiv := hnum.div hden hlim_ne
  rw [div_self hlim_ne] at hdiv
  exact hdiv

/-- Asymptotic limit of the CAP rectangular double integral `∬_{ℋ̃} fₙ(x, z) dx dz` as
`(Lₓ, L_z) → (∞, ∞)` (Section IV, Corollary 3, eq. (28)). -/
theorem tendsto_capBox_kernelFn_integral
    {φ θ r : ℝ} (hφ : φ ∈ Ioo 0 Real.pi) (hθ : θ ∈ Ioo 0 Real.pi)
    (hr : 0 < r) {n : ℕ} (hn : 3 ≤ n) :
    Tendsto (fun p : ℝ × ℝ ↦
      ∫ q in capBox p.1 p.2 r,
        kernelFn (dirCosX φ θ) (dirCosY φ θ) (dirCosZ θ) n q.1 q.2)
      (atTop ×ˢ atTop)
      (nhds (Real.pi * dirCosY φ θ ^ (2 - (n : ℤ)) / ((n : ℝ) / 2 - 1))) := by
  have hΨ : 0 < dirCosY φ θ := dirCosY_pos hφ hθ
  have htwo_r_inv : 0 < (2 * r)⁻¹ := inv_pos.mpr (by positivity)
  have hmap :
      Tendsto (fun p : ℝ × ℝ ↦ (p.1 / (2 * r), p.2 / (2 * r)))
        (atTop ×ˢ atTop) (atTop ×ˢ atTop) := by
    have h1 : Tendsto (fun x : ℝ ↦ x / (2 * r)) atTop atTop :=
      (Tendsto.atTop_mul_const htwo_r_inv tendsto_id).congr fun x ↦ (div_eq_mul_inv x (2 * r)).symm
    exact h1.prodMap h1
  refine ((tendsto_halfWidthBox_kernelFn_integral (dirCosX φ θ) hΨ (dirCosZ θ) hn).comp hmap).congr
    fun p ↦ ?_
  dsimp only [Function.comp_apply]
  rw [capBox_def]
  congr 2
  refine Set.ext fun q ↦ ?_
  simp only [mem_prod, mem_Icc, neg_div]

end Papers.arxiv_2404_08343
