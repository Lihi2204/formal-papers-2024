module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Papers.arxiv_2411_19152.Defs
public import TauCeti.Analysis.Fourier.Fejer

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Fejér's Theorem, Reflected Periodic Extensions, and Fourier's Theorem

This module proves:

- **Fejér's theorem** (`th.fejer`, `main.tex:680-685`) for arbitrary period `T > 0` via
  convolution with `TauCeti.fejerKernel`, together with the uniform norm bound
  `‖cesaroMean N f x‖ ≤ M` (`main.tex:673-675`) and the continuous `T`-periodic reflected
  extension `reflectPeriodic` (`eq.aux_function`, `main.tex:704-709`).
- **Fourier's theorem** (`th.fourier`, `main.tex:494-503`): the public counterexample
  `not_universal_fourier_nat` refuting the literal `ℕ^m`-indexed statement, and the sharp
  repaired `ℤ^m`-indexed `L²`-universality theorem `fourier_universal_L2`.
-/

public section

open scoped BigOperators ComplexConjugate Topology
open Complex MeasureTheory AddCircle Filter

namespace Papers.arxiv_2411_19152

/-! ### Fejér's Theorem (`th.fejer`, `main.tex:680-685`) -/

/-- Expansion of `TauCeti.fejerKernel (N + 1)` as the triangular-weighted Fourier sum. -/
theorem fejerKernel_eq_sum_Icc {T : ℝ} (N : ℕ) (t : AddCircle T) :
    (TauCeti.fejerKernel (N + 1) t : ℂ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N,
        (((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) * fourier k t := by
  rw [TauCeti.ofReal_fejerKernel (N + 1) t]
  have hcount :
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1), fourier ((i : ℤ) - j) t =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, ((N + 1 - k.natAbs : ℕ) : ℂ) * fourier k t := by
    rw [← Finset.sum_product']
    have hmap : ∀ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1),
        ((p.1 : ℤ) - p.2) ∈ Finset.Icc (-(N : ℤ)) N := by
      intro ⟨i, j⟩ hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_Icc]
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkN : k.natAbs ≤ N := by
      have ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
      omega
    have hconst : ∀ p ∈ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
        (fun p ↦ (p.1 : ℤ) - p.2 = k), fourier ((p.1 : ℤ) - p.2) t = fourier k t := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hcard :
        ((Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
          (fun p ↦ (p.1 : ℤ) - p.2 = k)).card = N + 1 - k.natAbs := by
      by_cases hk0 : 0 ≤ k
      · let e : ℕ → ℕ × ℕ := fun j ↦ (j + k.natAbs, j)
        have hbij : Finset.image e (Finset.range (N + 1 - k.natAbs)) =
            (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p ↦ (p.1 : ℤ) - p.2 = k) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
            e, Prod.mk.injEq]
          constructor
          · rintro ⟨a, ha, rfl, rfl⟩
            refine ⟨⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨⟨hi, hj⟩, heq⟩
            exact ⟨j, by omega, by omega, rfl⟩
        rw [← hbij, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).2),
          Finset.card_range]
      · let e : ℕ → ℕ × ℕ := fun i ↦ (i, i + k.natAbs)
        have hbij : Finset.image e (Finset.range (N + 1 - k.natAbs)) =
            (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter
              (fun p ↦ (p.1 : ℤ) - p.2 = k) := by
          ext ⟨i, j⟩
          simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_product,
            e, Prod.mk.injEq]
          constructor
          · rintro ⟨a, ha, rfl, rfl⟩
            refine ⟨⟨by omega, by omega⟩, by omega⟩
          · rintro ⟨⟨hi, hj⟩, heq⟩
            exact ⟨i, by omega, rfl, by omega⟩
        rw [← hbij, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
          Finset.card_range]
    rw [hcard]
  rw [hcount, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Convolution identity for Cesàro means (`main.tex:664-671`):
`cesaroMean N f x = ∫ t, fejerKernel (N + 1) t * f (x - t) ∂haarAddCircle`. -/
theorem cesaroMean_eq_convolution {T : ℝ} [Fact (0 < T)] (N : ℕ)
    {f : AddCircle T → ℂ} (hf : Continuous f) (x : AddCircle T) :
    cesaroMean N f x =
      ∫ t : AddCircle T, (TauCeti.fejerKernel (N + 1) t : ℂ) * f (x - t) ∂haarAddCircle := by
  have hint_term : ∀ k : ℤ,
      Integrable (fun y : AddCircle T ↦
        (((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
          fourier k (x - y) * f y) haarAddCircle := by
    intro k
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    fun_prop
  have h1 : cesaroMean N f x =
      ∫ y : AddCircle T, (TauCeti.fejerKernel (N + 1) (x - y) : ℂ) * f y ∂haarAddCircle := by
    rw [cesaroMean_eq_sum]
    have hcoeff : ∀ k : ℤ,
        (((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) * fourierCoeff f k * fourier k x =
        ∫ y : AddCircle T,
          (((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
            fourier k (x - y) * f y ∂haarAddCircle := by
      intro k
      change (((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
        (∫ y : AddCircle T, fourier (-k) y • f y ∂haarAddCircle) * fourier k x = _
      have hconst :
          (((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) *
            (∫ y : AddCircle T, fourier (-k) y • f y ∂haarAddCircle) * fourier k x =
          ∫ y : AddCircle T,
            ((((N + 1 - k.natAbs : ℕ) : ℂ) / ((N + 1 : ℕ) : ℂ)) * fourier k x) *
              (fourier (-k) y * f y) ∂haarAddCircle := by
        rw [MeasureTheory.integral_const_mul]
        simp only [smul_eq_mul]
        ring
      rw [hconst]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      have hsub : fourier k (x - y) = fourier k x * fourier (-k) y := by
        rw [sub_eq_add_neg, fourier_apply, smul_add, toCircle_add, Circle.coe_mul,
          ← fourier_apply, smul_neg, ← neg_smul, ← fourier_apply]
      dsimp only
      rw [hsub]
      ring
    simp_rw [hcoeff]
    rw [← MeasureTheory.integral_finsetSum _ (fun k _ ↦ hint_term k)]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [fejerKernel_eq_sum_Icc, Finset.sum_mul]
  rw [h1]
  have hsub := MeasureTheory.integral_sub_left_eq_self
    (fun t : AddCircle T ↦ (TauCeti.fejerKernel (N + 1) t : ℂ) * f (x - t)) haarAddCircle x
  simpa [sub_sub_cancel] using hsub

/-- Uniform bound `‖cesaroMean N f x‖ ≤ M` whenever `‖f y‖ ≤ M` (`main.tex:673-675`). -/
theorem norm_cesaroMean_le {T : ℝ} [Fact (0 < T)] (N : ℕ)
    {f : AddCircle T → ℂ} (hf : Continuous f) {M : ℝ}
    (hfM : ∀ y : AddCircle T, ‖f y‖ ≤ M) (x : AddCircle T) :
    ‖cesaroMean N f x‖ ≤ M := by
  rw [cesaroMean_eq_convolution N hf x]
  have hint_ker : Integrable (fun t : AddCircle T ↦ TauCeti.fejerKernel (N + 1) t * M)
      haarAddCircle :=
    ((TauCeti.continuous_fejerKernel (N + 1)).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ‖∫ t : AddCircle T, (TauCeti.fejerKernel (N + 1) t : ℂ) * f (x - t) ∂haarAddCircle‖
      ≤ ∫ t : AddCircle T, ‖(TauCeti.fejerKernel (N + 1) t : ℂ) * f (x - t)‖ ∂haarAddCircle :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t : AddCircle T, TauCeti.fejerKernel (N + 1) t * M ∂haarAddCircle := by
        refine MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦
          norm_nonneg _) hint_ker (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (TauCeti.fejerKernel_nonneg _ t)]
        exact mul_le_mul_of_nonneg_left (hfM (x - t)) (TauCeti.fejerKernel_nonneg _ t)
    _ = (∫ t : AddCircle T, TauCeti.fejerKernel (N + 1) t ∂haarAddCircle) * M :=
        MeasureTheory.integral_mul_const _ _
    _ = M := by rw [TauCeti.integral_fejerKernel (N + 1) (Nat.succ_pos N), one_mul]

/-- `fourier 1 t = 1` on `AddCircle T` iff `t = 0`. -/
theorem fourier_one_eq_one_iff {T : ℝ} [hT : Fact (0 < T)] (t : AddCircle T) :
    fourier 1 t = 1 ↔ t = 0 := by
  rw [fourier_one]
  constructor
  · intro h
    have h0 : (toCircle (0 : AddCircle T) : ℂ) = 1 := fourier_zero'
    have heq : toCircle t = toCircle (0 : AddCircle T) := Subtype.ext (h.trans h0.symm)
    exact AddCircle.injective_toCircle hT.out.ne' heq
  · rintro rfl
    exact fourier_zero'

/-- Fejér's theorem (`th.fejer`, `main.tex:680-685`) on `AddCircle T` for any period `T > 0`:
the Cesàro means `cesaroMean N f` converge uniformly to `f`. -/
theorem fejer_tendstoUniformly {T : ℝ} [Fact (0 < T)]
    {f : AddCircle T → ℂ} (hf : Continuous f) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ x : AddCircle T, ‖cesaroMean N f x - f x‖ ≤ ε := by
  intro ε hε
  have huc : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨M, hMpos, hfM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ y : AddCircle T, ‖f y‖ ≤ M := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
    refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun y ↦
      (hB y (Set.mem_univ y)).trans (le_max_left _ _)⟩
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ, hδ, hclose⟩ := huc (ε / 2) (half_pos hε)
  let U : Set (AddCircle T) := Metric.ball (0 : AddCircle T) δ
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hUc_compact : IsCompact Uᶜ := hU_open.isClosed_compl.isCompact
  have hsmall : ∀ t ∈ U, ∀ x : AddCircle T, ‖f (x - t) - f x‖ ≤ ε / 2 := by
    intro t ht x
    have hd : dist (x - t) x < δ := by
      have h1 : dist (x - t) x = dist t 0 := by
        calc dist (x - t) x = dist (-t) 0 := by simp [sub_eq_add_neg]
          _ = dist 0 t := by simp
          _ = dist t 0 := dist_comm 0 t
      rw [h1]
      exact Metric.mem_ball.mp ht
    rw [← dist_eq_norm]
    exact (hclose hd).le
  have hphi_cont : Continuous (fun t : AddCircle T ↦ ‖fourier 1 t - 1‖ ^ 2) := by
    fun_prop
  obtain ⟨c, hcpos, hcle⟩ : ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Uᶜ, c ≤ ‖fourier 1 t - 1‖ ^ 2 := by
    by_cases hne : Uᶜ.Nonempty
    · obtain ⟨t₀, ht₀, hmin⟩ := hUc_compact.exists_isMinOn hne hphi_cont.continuousOn
      have ht₀_ne : t₀ ≠ 0 := by
        intro h0
        apply ht₀
        rw [h0]
        exact Metric.mem_ball_self hδ
      have hf_ne : fourier 1 t₀ ≠ 1 := mt (fourier_one_eq_one_iff t₀).mp ht₀_ne
      have hpos : 0 < ‖fourier 1 t₀ - 1‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hf_ne)
      exact ⟨‖fourier 1 t₀ - 1‖ ^ 2, hpos, fun t ht ↦ hmin ht⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun t ht ↦ absurd (hne ▸ ht) (Set.notMem_empty t)⟩
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (16 * M / (c * ε))
  refine ⟨N₀, fun N hN x ↦ ?_⟩
  have hker_one : ∫ t : AddCircle T, (TauCeti.fejerKernel (N + 1) t : ℂ) ∂haarAddCircle = 1 := by
    have hre := TauCeti.integral_fejerKernel (T := T) (N + 1) (Nat.succ_pos N)
    have hcoe : ∫ t : AddCircle T, (TauCeti.fejerKernel (N + 1) t : ℂ) ∂haarAddCircle =
        ((∫ t : AddCircle T, TauCeti.fejerKernel (N + 1) t ∂haarAddCircle : ℝ) : ℂ) := by
      simpa using (integral_ofReal (𝕜 := ℂ) (μ := haarAddCircle)
        (f := TauCeti.fejerKernel (T := T) (N + 1)))
    rw [hcoe, hre, Complex.ofReal_one]
  have hdiff : cesaroMean N f x - f x =
      ∫ t : AddCircle T, (TauCeti.fejerKernel (N + 1) t : ℂ) * (f (x - t) - f x)
        ∂haarAddCircle := by
    rw [cesaroMean_eq_convolution N hf x]
    have hfx : f x = ∫ t : AddCircle T, (TauCeti.fejerKernel (N + 1) t : ℂ) * f x
        ∂haarAddCircle := by
      rw [MeasureTheory.integral_mul_const, hker_one, one_mul]
    conv_lhs => rw [hfx]
    rw [← MeasureTheory.integral_sub]
    · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      ring
    · exact ((Complex.continuous_ofReal.comp (TauCeti.continuous_fejerKernel (N + 1))).mul
        (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((Complex.continuous_ofReal.comp (TauCeti.continuous_fejerKernel (N + 1))).mul
        continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [hdiff]
  let g : AddCircle T → ℝ := fun t ↦ ‖(TauCeti.fejerKernel (N + 1) t : ℂ) * (f (x - t) - f x)‖
  have hg_cont : Continuous g := by
    have h1 : Continuous (fun t : AddCircle T ↦ (TauCeti.fejerKernel (N + 1) t : ℂ)) :=
      Complex.continuous_ofReal.comp (TauCeti.continuous_fejerKernel (N + 1))
    have h2 : Continuous (fun t : AddCircle T ↦ f (x - t) - f x) :=
      (hf.comp (continuous_const.sub continuous_id)).sub continuous_const
    exact (h1.mul h2).norm
  have hg_int : Integrable g haarAddCircle :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsplit : ∫ t, g t ∂haarAddCircle =
      (∫ t in U, g t ∂haarAddCircle) + (∫ t in Uᶜ, g t ∂haarAddCircle) :=
    (MeasureTheory.integral_add_compl hU_open.measurableSet hg_int).symm
  have hpart1 : ∫ t in U, g t ∂haarAddCircle ≤ ε / 2 := by
    have hint_k : Integrable (fun t : AddCircle T ↦ TauCeti.fejerKernel (N + 1) t * (ε / 2))
        (haarAddCircle.restrict U) :=
      ((TauCeti.continuous_fejerKernel (N + 1)).mul
        continuous_const).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _) |>.restrict
    have hker_int : Integrable (TauCeti.fejerKernel (T := T) (N + 1)) haarAddCircle :=
      (TauCeti.continuous_fejerKernel (N + 1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ t in U, g t ∂haarAddCircle
        ≤ ∫ t in U, TauCeti.fejerKernel (N + 1) t * (ε / 2) ∂haarAddCircle := by
          refine MeasureTheory.setIntegral_mono_on hg_int.integrableOn hint_k
            hU_open.measurableSet fun t ht ↦ ?_
          simp only [g, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (TauCeti.fejerKernel_nonneg _ t)]
          exact mul_le_mul_of_nonneg_left (hsmall t ht x) (TauCeti.fejerKernel_nonneg _ t)
      _ = (∫ t in U, TauCeti.fejerKernel (N + 1) t ∂haarAddCircle) * (ε / 2) :=
          MeasureTheory.integral_mul_const _ _
      _ ≤ (∫ t : AddCircle T, TauCeti.fejerKernel (N + 1) t ∂haarAddCircle) * (ε / 2) :=
          mul_le_mul_of_nonneg_right
            (MeasureTheory.setIntegral_le_integral hker_int
              (Filter.Eventually.of_forall (TauCeti.fejerKernel_nonneg _)))
            (half_pos hε).le
      _ = ε / 2 := by rw [TauCeti.integral_fejerKernel (N + 1) (Nat.succ_pos N), one_mul]
  have hpart2 : ∫ t in Uᶜ, g t ∂haarAddCircle ≤ ε / 2 := by
    have hbound : ∀ t ∈ Uᶜ, g t ≤ (4 / ((N + 1 : ℕ) : ℝ) / c) * (2 * M) := by
      intro t ht
      have ht_ne : t ≠ 0 := by
        intro h0
        apply ht
        rw [h0]
        exact Metric.mem_ball_self hδ
      have hf_ne : fourier 1 t ≠ 1 := mt (fourier_one_eq_one_iff t).mp ht_ne
      have hker_le : TauCeti.fejerKernel (N + 1) t ≤ (4 / ((N + 1 : ℕ) : ℝ)) / c := by
        calc TauCeti.fejerKernel (N + 1) t
            ≤ (4 / ((N + 1 : ℕ) : ℝ)) / ‖fourier 1 t - 1‖ ^ 2 :=
              TauCeti.fejerKernel_le (N + 1) t hf_ne
          _ ≤ (4 / ((N + 1 : ℕ) : ℝ)) / c := by
              gcongr
              exact hcle t ht
      have hdiff_le : ‖f (x - t) - f x‖ ≤ 2 * M := by
        calc ‖f (x - t) - f x‖ ≤ ‖f (x - t)‖ + ‖f x‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hfM _) (hfM _)
          _ = 2 * M := by ring
      simp only [g, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (TauCeti.fejerKernel_nonneg _ t)]
      exact mul_le_mul hker_le hdiff_le (norm_nonneg _) (by positivity)
    have hN1_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hconst_le : (4 / ((N + 1 : ℕ) : ℝ) / c) * (2 * M) ≤ ε / 2 := by
      have hN_cast : 16 * M / (c * ε) < ((N + 1 : ℕ) : ℝ) := by
        have h1 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        have h2 : (N : ℝ) < ((N + 1 : ℕ) : ℝ) := by push_cast; linarith
        linarith
      rw [div_lt_iff₀ (mul_pos hcpos hε)] at hN_cast
      rw [div_div, div_mul_eq_mul_div,
        div_le_div_iff₀ (mul_pos hN1_pos hcpos) (by norm_num : (0 : ℝ) < 2)]
      nlinarith
    calc ∫ t in Uᶜ, g t ∂haarAddCircle
        ≤ ∫ _ in Uᶜ, (4 / ((N + 1 : ℕ) : ℝ) / c) * (2 * M) ∂haarAddCircle :=
          MeasureTheory.setIntegral_mono_on hg_int.integrableOn integrableOn_const
            hU_open.isClosed_compl.measurableSet hbound
      _ = haarAddCircle.real Uᶜ * ((4 / ((N + 1 : ℕ) : ℝ) / c) * (2 * M)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (ε / 2) := by
          have hprob : haarAddCircle.real Uᶜ ≤ 1 := by
            simpa [Measure.real] using
              ENNReal.toReal_mono ENNReal.one_ne_top
                (MeasureTheory.prob_le_one (μ := haarAddCircle) (s := Uᶜ))
          exact mul_le_mul hprob hconst_le (by positivity) zero_le_one
      _ = ε / 2 := one_mul _
  calc ‖∫ t : AddCircle T, (TauCeti.fejerKernel (N + 1) t : ℂ) * (f (x - t) - f x)
          ∂haarAddCircle‖
      ≤ ∫ t, g t ∂haarAddCircle := MeasureTheory.norm_integral_le_integral_norm _
    _ = (∫ t in U, g t ∂haarAddCircle) + (∫ t in Uᶜ, g t ∂haarAddCircle) := hsplit
    _ ≤ ε / 2 + ε / 2 := add_le_add hpart1 hpart2
    _ = ε := add_halves ε

/-- Fejér's theorem (`th.fejer`, `main.tex:680-685`) stated directly for continuous `T`-periodic
functions `f : ℝ → ℂ` (including `T = 2π` and `T = 2`). -/
theorem fejer_theorem {T : ℝ} [Fact (0 < T)] {f : ℝ → ℂ}
    (hf : Continuous f) (hper : Function.Periodic f T) :
    ∀ ε > 0, ∃ N : ℕ, ∀ x : ℝ,
      ‖f x - cesaroMean N (hper.lift) (x : AddCircle T)‖ ≤ ε := by
  intro ε hε
  have hlift_cont : Continuous (hper.lift : AddCircle T → ℂ) :=
    continuous_quot_lift _ hf
  obtain ⟨N₀, hN₀⟩ := fejer_tendstoUniformly hlift_cont ε hε
  refine ⟨N₀, fun x ↦ ?_⟩
  rw [norm_sub_rev]
  simpa [Function.Periodic.lift_coe] using hN₀ N₀ le_rfl (x : AddCircle T)

/-! ### Reflected Periodic Extension (`eq.aux_function`, `main.tex:704-709`) -/

/-- Piecewise-linear triangle map `ℝ → [0, 1]` of period `T > 1`: sends `t ∈ [0, 1]` to `t`
and `t ∈ [1, T]` linearly back to `0` via `(T - t) / (T - 1)`. At `T = 2`, this equals
`t` on `[0, 1]` and `2 - t` on `[1, 2]` (`eq.aux_function`, `main.tex:704-709`). -/
noncomputable def reflectCoord (T : ℝ) (t : ℝ) : ℝ :=
  let r := t - T * ⌊t / T⌋
  if r ≤ 1 then r else (T - r) / (T - 1)

/-- `reflectCoord T` is `T`-periodic for `T > 0`. -/
theorem reflectCoord_periodic {T : ℝ} (hT : 0 < T) :
    Function.Periodic (reflectCoord T) T := by
  intro t
  unfold reflectCoord
  have hfl : ⌊(t + T) / T⌋ = ⌊t / T⌋ + 1 := by
    rw [add_div, div_self hT.ne', Int.floor_add_one]
  rw [hfl]
  have hsub : t + T - T * ↑(⌊t / T⌋ + 1) = t - T * ↑⌊t / T⌋ := by push_cast; ring
  rw [hsub]

/-- `reflectCoord T t = t` for `t ∈ [0, 1]` when `1 < T`. -/
theorem reflectCoord_eq_self {T : ℝ} (hT : 1 < T) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    reflectCoord T t = t := by
  unfold reflectCoord
  have hTpos : 0 < T := lt_trans zero_lt_one hT
  have hdiv0 : 0 ≤ t / T := div_nonneg ht0 hTpos.le
  have hdiv1 : t / T < 1 := (div_lt_one hTpos).mpr (lt_of_le_of_lt ht1 hT)
  have hfl : ⌊t / T⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hdiv0, hdiv1⟩
  simp [hfl, ht1]

/-- `reflectCoord T t = (T - t) / (T - 1)` for `t ∈ [1, T)` when `1 < T`. -/
theorem reflectCoord_eq_right {T : ℝ} (hT : 1 < T) {t : ℝ} (ht1 : 1 ≤ t) (htT : t < T) :
    reflectCoord T t = (T - t) / (T - 1) := by
  unfold reflectCoord
  have hTpos : 0 < T := lt_trans zero_lt_one hT
  have hdiv0 : 0 ≤ t / T := div_nonneg (le_trans zero_le_one ht1) hTpos.le
  have hdiv1 : t / T < 1 := (div_lt_one hTpos).mpr htT
  have hfl : ⌊t / T⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hdiv0, hdiv1⟩
  have hr : t - T * ↑⌊t / T⌋ = t := by simp [hfl]
  dsimp only
  rw [hr]
  by_cases h1 : t = 1
  · subst h1
    have hne : T - 1 ≠ 0 := by linarith
    simp [div_self hne]
  · have hgt : ¬ t ≤ 1 := by push Not; exact lt_of_le_of_ne ht1 (Ne.symm h1)
    simp [hgt]

/-- `reflectCoord T t ∈ [0, 1]` for all `t ∈ ℝ` when `1 < T`. -/
theorem reflectCoord_mem_Icc {T : ℝ} (hT : 1 < T) (t : ℝ) :
    reflectCoord T t ∈ Set.Icc (0 : ℝ) 1 := by
  have hTpos : 0 < T := lt_trans zero_lt_one hT
  unfold reflectCoord
  dsimp only
  set r := t - T * ⌊t / T⌋
  have hr0 : 0 ≤ r := by
    have hle : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have := mul_le_mul_of_nonneg_left hle hTpos.le
    rw [mul_div_cancel₀ _ hTpos.ne'] at this
    linarith
  have hrT : r < T := by
    have hlt : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    have := mul_lt_mul_of_pos_left hlt hTpos
    rw [mul_div_cancel₀ _ hTpos.ne'] at this
    linarith
  split_ifs with h1
  · exact ⟨hr0, h1⟩
  · push Not at h1
    have hden : 0 < T - 1 := by linarith
    exact ⟨div_nonneg (by linarith) hden.le, (div_le_one hden).mpr (by linarith)⟩

/-- Continuity of `reflectCoord T` for `1 < T`. -/
@[fun_prop]
theorem continuous_reflectCoord {T : ℝ} (hT : 1 < T) : Continuous (reflectCoord T) := by
  have hTpos : 0 < T := lt_trans zero_lt_one hT
  have hper : Function.Periodic (reflectCoord T) T := reflectCoord_periodic hTpos
  let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then t else (T - t) / (T - 1)
  have hg_cont : Continuous g := by
    refine Continuous.if_le continuous_id ((continuous_const.sub continuous_id).div_const _)
      continuous_id continuous_const fun t ht ↦ ?_
    have hne : T - 1 ≠ 0 := by linarith
    rw [ht, div_self hne]
  have hagree : ∀ t ∈ Set.Icc (0 : ℝ) T, reflectCoord T t = g t := by
    intro t ⟨ht0, htT⟩
    rcases eq_or_lt_of_le htT with rfl | hlt
    · have h0 : reflectCoord t t = reflectCoord t 0 := by
        simpa [zero_add] using hper 0
      rw [h0, reflectCoord_eq_self hT le_rfl zero_le_one]
      have hgt : ¬ t ≤ 1 := by linarith
      simp [g, hgt]
    · by_cases h1 : t ≤ 1
      · rw [reflectCoord_eq_self hT ht0 h1]
        simp [g, h1]
      · push Not at h1
        rw [reflectCoord_eq_right hT h1.le hlt]
        have hgt : ¬ t ≤ 1 := by linarith
        simp [g, hgt]
  rw [continuous_iff_continuousAt]
  intro x
  let k : ℤ := ⌊x / T⌋
  let y : ℝ := x - T * k
  have hy0 : 0 ≤ y := by
    have hle : (k : ℝ) ≤ x / T := Int.floor_le (x / T)
    have := mul_le_mul_of_nonneg_left hle hTpos.le
    rw [mul_div_cancel₀ _ hTpos.ne'] at this
    linarith
  have hyT : y < T := by
    have hlt : x / T < (k : ℝ) + 1 := Int.lt_floor_add_one (x / T)
    have := mul_lt_mul_of_pos_left hlt hTpos
    rw [mul_div_cancel₀ _ hTpos.ne'] at this
    linarith
  have hshift : ∀ z, reflectCoord T z = reflectCoord T (z - T * k) := by
    intro z
    have h := hper.int_mul k (z - T * k)
    have harg : z - T * k + k * T = z := by ring
    rwa [harg] at h
  have hcy : ContinuousAt (reflectCoord T) y := by
    rcases eq_or_lt_of_le hy0 with h0 | hypos
    · rw [← h0]
      refine continuousAt_iff_continuous_left'_right'.mpr ⟨?_, ?_⟩
      · have hev : reflectCoord T =ᶠ[𝓝[≤] (0 : ℝ)] fun t ↦ g (t + T) := by
          filter_upwards [Icc_mem_nhdsLE (show (-T : ℝ) < 0 by linarith)] with t ⟨ht1, ht2⟩
          rw [← hper t, hagree (t + T) ⟨by linarith, by linarith⟩]
        have hcg : ContinuousWithinAt (fun t ↦ g (t + T)) (Set.Iic 0) 0 :=
          (hg_cont.comp (continuous_id.add continuous_const)).continuousWithinAt
        have hval : reflectCoord T 0 = g (0 + T) := by
          have h1 := hagree T ⟨hTpos.le, le_rfl⟩
          have h2 : reflectCoord T T = reflectCoord T 0 := by simpa using hper 0
          rw [zero_add, ← h2, h1]
        exact (hcg.congr_of_eventuallyEq hev hval).mono Set.Iio_subset_Iic_self
      · have hev : reflectCoord T =ᶠ[𝓝[≥] (0 : ℝ)] g := by
          filter_upwards [Icc_mem_nhdsGE hTpos] with t ht
          exact hagree t ht
        exact (hg_cont.continuousWithinAt.congr_of_eventuallyEq hev
          (hagree 0 ⟨le_rfl, hTpos.le⟩)).mono Set.Ioi_subset_Ici_self
    · have hev : reflectCoord T =ᶠ[𝓝 y] g := by
        filter_upwards [Ioo_mem_nhds hypos hyT] with t ⟨ht0, htT⟩
        exact hagree t ⟨ht0.le, htT.le⟩
      exact hg_cont.continuousAt.congr_of_eventuallyEq hev
  have hsub : ContinuousAt (fun z : ℝ ↦ z - T * k) x :=
    continuousAt_id.sub continuousAt_const
  have hcomp : ContinuousAt (fun z ↦ reflectCoord T (z - T * k)) x :=
    ContinuousAt.comp (f := fun z : ℝ ↦ z - T * k) (g := reflectCoord T) hcy hsub
  have hcongr : (fun z ↦ reflectCoord T z) = (fun z ↦ reflectCoord T (z - T * k)) :=
    funext hshift
  change ContinuousAt (fun z ↦ reflectCoord T z) x
  rwa [hcongr]

/-- Continuous `T`-periodic reflection extension of a continuous function `f : ℝ → ℂ`
(restricting to `[0, 1]`) onto `AddCircle T` for any `1 < T`. -/
noncomputable def reflectPeriodic {T : ℝ} (hT : 1 < T) (f : ℝ → ℂ) : AddCircle T → ℂ :=
  ((reflectCoord_periodic (lt_trans zero_lt_one hT)).comp f).lift

/-- Continuity of `reflectPeriodic`. -/
@[fun_prop]
theorem continuous_reflectPeriodic {T : ℝ} (hT : 1 < T) {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (reflectPeriodic hT f) :=
  continuous_quot_lift _ (hf.comp (continuous_reflectCoord hT))

/-- `reflectPeriodic hT f` agrees with `f` on `[0, 1]`. -/
theorem reflectPeriodic_coe_eq {T : ℝ} (hT : 1 < T) (f : ℝ → ℂ)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    reflectPeriodic hT f (x : AddCircle T) = f x := by
  simp [reflectPeriodic, Function.Periodic.lift_coe, reflectCoord_eq_self hT hx0 hx1]

/-- `reflectPeriodic hT f` evaluates to `f ((T - x) / (T - 1))` for `x ∈ [1, T)`. -/
theorem reflectPeriodic_coe_right {T : ℝ} (hT : 1 < T) (f : ℝ → ℂ)
    {x : ℝ} (hx1 : 1 ≤ x) (hxT : x < T) :
    reflectPeriodic hT f (x : AddCircle T) = f ((T - x) / (T - 1)) := by
  simp [reflectPeriodic, Function.Periodic.lift_coe, reflectCoord_eq_right hT hx1 hxT]

/-- `reflectPeriodic hT f` preserves any uniform bound on `[0, 1]`. -/
theorem norm_reflectPeriodic_le {T : ℝ} (hT : 1 < T) {f : ℝ → ℂ} {M : ℝ}
    (hfM : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ≤ M) (y : AddCircle T) :
    ‖reflectPeriodic hT f y‖ ≤ M := by
  induction y using QuotientAddGroup.induction_on with
  | H t =>
    simp only [reflectPeriodic, Function.Periodic.lift_coe, Function.comp_apply]
    exact hfM _ (reflectCoord_mem_Icc hT t)

/-! ### Theorem A1: Fourier Theorem (`th.fourier`, `main.tex:494-503`) -/

/-- Fourier coefficient `c_n = ∫_{[0,1]^m} f(x) e^{-2π i n · x} dx` (`main.tex:501`). -/
noncomputable def cubeFourierCoeff {m : ℕ} (f : (Fin m → ℝ) → ℂ) (n : Fin m → ℤ) : ℂ :=
  ∫ x in unitCubeSet m,
    f x * Complex.exp (-(2 * Real.pi * I * ∑ k : Fin m, (n k : ℂ) * x k))

/-- Multivariate Fourier partial sum indexed over `ℕ^m` (`‖n‖_∞ ≤ L`), matching the literal
statement of Theorem A1 (`th.fourier`, `main.tex:497-499`). -/
noncomputable def fourierSumNat {m : ℕ} (L : ℕ) (c : (Fin m → ℕ) → ℂ) (x : Fin m → ℝ) : ℂ :=
  ∑ n ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range (L + 1)),
    c n * Complex.exp (2 * Real.pi * I * ∑ k : Fin m, (n k : ℂ) * x k)

/-- Multivariate Fourier partial sum indexed over `ℤ^m` (`‖n‖_∞ ≤ L`), matching the repaired
statement of Theorem A1 (`main.tex:164, 505`). -/
noncomputable def fourierSumInt {m : ℕ} (L : ℕ) (c : (Fin m → ℤ) → ℂ) (x : Fin m → ℝ) : ℂ :=
  ∑ n ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(L : ℤ)) L),
    c n * Complex.exp (2 * Real.pi * I * ∑ k : Fin m, (n k : ℂ) * x k)

/-- Expansion formula for `fourierSumInt`. -/
theorem fourierSumInt_eq {m : ℕ} (L : ℕ) (c : (Fin m → ℤ) → ℂ) (x : Fin m → ℝ) :
    fourierSumInt L c x =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(L : ℤ)) L),
        c n * Complex.exp (2 * Real.pi * I * ∑ k : Fin m, (n k : ℂ) * x k) := by rfl

/-- Measure of `[0, 1]^m \ (0, 1]^m` is zero, so integrals over `[0, 1]^m` and `(0, 1]^m` agree. -/
theorem unitCubeMeasure_eq_Ioc (m : ℕ) :
    unitCubeMeasure m =
      volume.restrict (Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1)) := by
  rw [unitCubeMeasure_eq_restrict, unitCubeSet_eq_pi]
  refine Measure.restrict_congr_set ?_
  have hpi : (Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1)) =ᵐ[
      Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)]
      (Set.univ.pi (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)) :=
    MeasureTheory.Measure.ae_eq_set_pi fun _ _ ↦ MeasureTheory.Ioc_ae_eq_Icc
  exact hpi.symm

section FourierTorus

private noncomputable local instance instMeasureSpaceUnitAddCircleHaar :
    MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩
private local instance instIsAddHaarUnitAddCircleHaar :
    Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
private local instance instIsProbUnitAddCircleHaar :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Public counterexample to the literal `ℕ^m`-indexed statement of Theorem A1
(`th.fourier`, `main.tex:494-503`): for every `m ≥ 1`, `f(x) = e^{-2π i x_0}` is smooth and
square-integrable on `[0, 1]^m`, yet its `L²`-distance from ANY `ℕ^m`-indexed trigonometric
polynomial `∑_{n ∈ ℕ^m, ‖n‖_∞ ≤ L} c_n e^{2π i n · x}` is at least `1`. -/
theorem not_universal_fourier_nat {m : ℕ} (hm : 0 < m) :
    let f : (Fin m → ℝ) → ℂ := fun x ↦ Complex.exp (-(2 * Real.pi * I * x ⟨0, hm⟩))
    Continuous f ∧
      ∀ (L : ℕ) (c : (Fin m → ℕ) → ℂ),
        1 ≤ Real.sqrt (∫ x, ‖f x - fourierSumNat L c x‖ ^ 2 ∂unitCubeMeasure m) := by
  intro f
  refine ⟨by fun_prop, fun L c ↦ ?_⟩
  let i0 : Fin m := ⟨0, hm⟩
  let negMode : Fin m → ℤ := Pi.single i0 (-1)
  let gT : UnitAddTorus (Fin m) → ℂ := fun y ↦
    ∑ n ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range (L + 1)),
      c n * UnitAddTorus.mFourier (fun k ↦ (n k : ℤ)) y
  have hf_eq : ∀ x : Fin m → ℝ,
      f x = UnitAddTorus.mFourier negMode (fun k ↦ (x k : UnitAddCircle)) := by
    intro x
    have hprod : UnitAddTorus.mFourier negMode (fun k ↦ (x k : UnitAddCircle)) =
        fourier (-1 : ℤ) (x i0 : UnitAddCircle) := by
      simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
      rw [Finset.prod_eq_single i0]
      · simp [negMode]
      · intro k _ hki
        simp [negMode, Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hprod, fourier_coe_apply]
    simp only [f, i0, Int.cast_neg, Int.cast_one, Complex.ofReal_one, div_one]
    congr 1
    ring
  have hg_eq : ∀ x : Fin m → ℝ,
      fourierSumNat L c x = gT (fun k ↦ (x k : UnitAddCircle)) := by
    intro x
    simp only [fourierSumNat, gT]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one,
      div_one, ← Complex.exp_sum, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    push_cast; ring
  have hint_eq :
      ∫ x, ‖f x - fourierSumNat L c x‖ ^ 2 ∂unitCubeMeasure m =
      ∫ y : UnitAddTorus (Fin m), ‖UnitAddTorus.mFourier negMode y - gT y‖ ^ 2 := by
    rw [unitCubeMeasure_eq_Ioc]
    have hpre := UnitAddTorus.integral_preimage
      (fun y : UnitAddTorus (Fin m) ↦ ‖UnitAddTorus.mFourier negMode y - gT y‖ ^ 2)
      (fun _ : Fin m ↦ (0 : ℝ))
    have hset : {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} =
        Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1) := by
      ext x; simp
    rw [hset] at hpre
    rw [hpre]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [hf_eq x, hg_eq x]
  rw [hint_eq]
  have hg_cont : Continuous gT := by
    dsimp only [gT]
    fun_prop
  have hcont : Continuous (fun y : UnitAddTorus (Fin m) ↦
      UnitAddTorus.mFourier negMode y - gT y) :=
    (UnitAddTorus.mFourier negMode).continuous.sub hg_cont
  let hC : C(UnitAddTorus (Fin m), ℂ) := ⟨_, hcont⟩
  let hL2 : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin m))) :=
    ContinuousMap.toLp 2 volume ℂ hC
  have hparseval := UnitAddTorus.hasSum_sq_mFourierCoeff hL2
  have hle : ‖UnitAddTorus.mFourierCoeff hL2 negMode‖ ^ 2 ≤
      ∫ y : UnitAddTorus (Fin m), ‖hL2 y‖ ^ 2 :=
    le_hasSum hparseval negMode (fun _ _ ↦ sq_nonneg _)
  have hL2_eq : ∫ y : UnitAddTorus (Fin m), ‖hL2 y‖ ^ 2 =
      ∫ y : UnitAddTorus (Fin m), ‖UnitAddTorus.mFourier negMode y - gT y‖ ^ 2 := by
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2)
      (μ := (volume : Measure (UnitAddTorus (Fin m)))) (𝕜 := ℂ) hC] with y hy
    rw [hy]
    rfl
  have hcoeff_val : UnitAddTorus.mFourierCoeff hL2 negMode = 1 := by
    rw [UnitAddTorus.mFourierCoeff_toLp]
    have hcoeff_mF : ∀ k : Fin m → ℤ,
        UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier k) negMode =
          if k = negMode then 1 else 0 := by
      intro k
      have horth := UnitAddTorus.orthonormal_mFourier (d := Fin m)
      have hinner :
          inner ℂ (UnitAddTorus.mFourierLp 2 negMode) (UnitAddTorus.mFourierLp 2 k) =
          UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier k) negMode := by
        rw [L2.inner_def]
        have hae : (fun y ↦ inner ℂ (UnitAddTorus.mFourierLp 2 negMode y)
            (UnitAddTorus.mFourierLp 2 k y)) =ᵐ[volume]
            (fun y ↦ UnitAddTorus.mFourier (-negMode) y • UnitAddTorus.mFourier k y) := by
          filter_upwards [UnitAddTorus.coeFn_mFourierLp 2 negMode,
            UnitAddTorus.coeFn_mFourierLp 2 k] with y hy1 hy2
          rw [hy1, hy2, RCLike.inner_apply, UnitAddTorus.mFourier_neg, smul_eq_mul, mul_comm]
        rw [MeasureTheory.integral_congr_ae hae]
        rfl
      rw [← hinner, orthonormal_iff_ite.mp horth]
      simp [eq_comm]
    have hsub_coeff :
        UnitAddTorus.mFourierCoeff hC negMode =
        UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier negMode) negMode -
          ∑ n ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range (L + 1)),
            c n * UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier (fun k ↦ (n k : ℤ)))
              negMode := by
      change ∫ y : UnitAddTorus (Fin m),
          UnitAddTorus.mFourier (-negMode) y • (UnitAddTorus.mFourier negMode y - gT y) = _
      have hint1 : Integrable (fun y : UnitAddTorus (Fin m) ↦
          UnitAddTorus.mFourier (-negMode) y • UnitAddTorus.mFourier negMode y) :=
        ((UnitAddTorus.mFourier (-negMode)).continuous.smul
          (UnitAddTorus.mFourier negMode).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun y : UnitAddTorus (Fin m) ↦
          UnitAddTorus.mFourier (-negMode) y • gT y) :=
        ((UnitAddTorus.mFourier (-negMode)).continuous.smul
          hg_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [smul_sub]
      rw [MeasureTheory.integral_sub hint1 hint2]
      congr 1
      simp only [gT, smul_eq_mul, Finset.mul_sum]
      rw [MeasureTheory.integral_finsetSum]
      · refine Finset.sum_congr rfl fun n _ ↦ ?_
        have hpull : (fun y : UnitAddTorus (Fin m) ↦
            UnitAddTorus.mFourier (-negMode) y *
              (c n * UnitAddTorus.mFourier (fun k ↦ (n k : ℤ)) y)) =
            (fun y ↦ c n * (UnitAddTorus.mFourier (-negMode) y •
              UnitAddTorus.mFourier (fun k ↦ (n k : ℤ)) y)) := by
          ext y; simp only [smul_eq_mul]; ring
        rw [hpull, MeasureTheory.integral_const_mul]
        rfl
      · intro n _
        exact ((UnitAddTorus.mFourier (-negMode)).continuous.mul
          (continuous_const.mul
            (UnitAddTorus.mFourier _).continuous)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    rw [hsub_coeff, hcoeff_mF negMode]
    simp only [↓reduceIte]
    have hzero : ∑ n ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.range (L + 1)),
        c n * UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier (fun k ↦ (n k : ℤ)))
          negMode = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [hcoeff_mF]
      have hne : (fun k : Fin m ↦ (n k : ℤ)) ≠ negMode := by
        intro heq
        have h0 := congr_fun heq i0
        simp [negMode] at h0
      simp [hne]
    rw [hzero, sub_zero]
  rw [← hL2_eq]
  rw [hcoeff_val, norm_one, one_pow] at hle
  have h1 : Real.sqrt 1 ≤ Real.sqrt (∫ y : UnitAddTorus (Fin m), ‖hL2 y‖ ^ 2) :=
    Real.sqrt_le_sqrt hle
  simpa using h1

/-- Explicit-coefficient **Theorem A1** (`th.fourier`, `main.tex:494-503`): for every
square-integrable `f : (Fin m → ℝ) → ℂ` on `[0, 1]^m`, the `ℤ^m`-indexed Fourier partial sums
with exact Fourier coefficients `cubeFourierCoeff f` converge to `f` in `L²([0, 1]^m)`. -/
theorem fourier_universal_L2_coeff (m : ℕ) :
    ∀ f ∈ {f : (Fin m → ℝ) → ℂ | MemLp f 2 (unitCubeMeasure m)}, ∀ ε > 0,
      ∃ L₀ : ℕ, ∀ L ≥ L₀,
        Real.sqrt (∫ x, ‖f x - fourierSumInt L (cubeFourierCoeff f) x‖ ^ 2 ∂unitCubeMeasure m) ≤
          ε := by
  intro f hf ε hε
  let e := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin m ↦ (0 : ℝ))
  let fT : UnitAddTorus (Fin m) → ℂ := fun y ↦ f (e y).1
  have hmp := UnitAddTorus.measurePreserving_equivPiIoc (fun _ : Fin m ↦ (0 : ℝ))
  have hmem : MemLp fT 2 (volume : Measure (UnitAddTorus (Fin m))) := by
    have hf' : MemLp f 2 (volume.restrict (Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1))) := by
      rwa [← unitCubeMeasure_eq_Ioc]
    have hset : {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} =
        Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1) := by
      ext x; simp
    have hmeas : MeasurableSet {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} := by
      rw [hset]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hmp_sub : MeasurePreserving
        (Subtype.val : {x : Fin m → ℝ // ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} → Fin m → ℝ)
        (Measure.comap Subtype.val volume)
        (volume.restrict {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)}) :=
      MeasureTheory.measurePreserving_subtype_coe hmeas
    have hcomp : MeasurePreserving (fun y : UnitAddTorus (Fin m) ↦ (e y).1) volume
        (volume.restrict (Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1))) := by
      rw [← hset]
      exact hmp_sub.comp hmp
    exact hf'.comp_measurePreserving hcomp
  let F : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin m))) := hmem.toLp fT
  have hsum := UnitAddTorus.hasSum_mFourier_series_L2 F
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at hsum
  obtain ⟨S, hS⟩ := hsum ε hε
  let L₀ : ℕ := S.sup (fun n ↦ Finset.univ.sup (fun k : Fin m ↦ (n k).natAbs))
  refine ⟨L₀, fun L hL ↦ ?_⟩
  let boxL : Finset (Fin m → ℤ) := Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(L : ℤ)) L)
  have hS_sub : S ⊆ boxL := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro k
    have hk1 : (n k).natAbs ≤ Finset.univ.sup (fun j : Fin m ↦ (n j).natAbs) :=
      Finset.le_sup (f := fun j : Fin m ↦ (n j).natAbs) (Finset.mem_univ k)
    have hk2 : Finset.univ.sup (fun j : Fin m ↦ (n j).natAbs) ≤ L₀ :=
      Finset.le_sup (f := fun n : Fin m → ℤ ↦ Finset.univ.sup (fun j : Fin m ↦ (n j).natAbs)) hn
    have hle : (n k).natAbs ≤ L := (hk1.trans hk2).trans hL
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hdist : dist
      (∑ n ∈ boxL, UnitAddTorus.mFourierCoeff F n • UnitAddTorus.mFourierLp 2 n) F < ε :=
    hS boxL hS_sub
  have hcoeff_eq : ∀ n : Fin m → ℤ, UnitAddTorus.mFourierCoeff F n = cubeFourierCoeff f n := by
    intro n
    have h1 : UnitAddTorus.mFourierCoeff F n = UnitAddTorus.mFourierCoeff fT n := by
      unfold UnitAddTorus.mFourierCoeff
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hmem.coeFn_toLp] with y hy
      rw [hy]
    rw [h1, UnitAddTorus.mFourierCoeff_eq_integral fT n (fun _ ↦ 0), cubeFourierCoeff,
      ← unitCubeMeasure_eq_restrict, unitCubeMeasure_eq_Ioc]
    have hset : {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} =
        Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1) := by
      ext x; simp
    rw [hset]
    refine MeasureTheory.setIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x hx ↦ ?_
    have hx' : ∀ i : Fin m, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
      intro i; simpa using hx i (Set.mem_univ i)
    have he_eq : (e (fun i ↦ (x i : UnitAddCircle))).1 = x := by
      have hsymm := e.apply_symm_apply ⟨x, hx'⟩
      have hval := congr_arg Subtype.val hsymm
      simpa [e, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using hval
    simp only [fT, he_eq, smul_eq_mul, UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      fourier_coe_apply, Complex.ofReal_one, div_one, Pi.neg_apply, Int.cast_neg,
      ← Complex.exp_sum, Finset.mul_sum, mul_comm (f x)]
    congr 2
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hlp_norm :
      Real.sqrt (∫ x, ‖f x - fourierSumInt L (cubeFourierCoeff f) x‖ ^ 2 ∂unitCubeMeasure m) =
      dist (∑ n ∈ boxL, UnitAddTorus.mFourierCoeff F n • UnitAddTorus.mFourierLp 2 n) F := by
    rw [dist_eq_norm, norm_sub_rev]
    let gT : UnitAddTorus (Fin m) → ℂ := fun y ↦
      ∑ n ∈ boxL, UnitAddTorus.mFourierCoeff F n * UnitAddTorus.mFourier n y
    let sumLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin m))) :=
      ∑ n ∈ boxL, UnitAddTorus.mFourierCoeff F n • UnitAddTorus.mFourierLp 2 n
    have hsum_ae : (sumLp : UnitAddTorus (Fin m) → ℂ) =ᵐ[volume] gT := by
      change ((∑ n ∈ boxL, UnitAddTorus.mFourierCoeff F n • UnitAddTorus.mFourierLp 2 n :
          Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin m)))) : UnitAddTorus (Fin m) → ℂ) =ᵐ[volume]
          fun y ↦ ∑ n ∈ boxL, UnitAddTorus.mFourierCoeff F n * UnitAddTorus.mFourier n y
      induction boxL using Finset.cons_induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero ℂ 2 (volume : Measure (UnitAddTorus (Fin m)))
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        filter_upwards [Lp.coeFn_add
            (UnitAddTorus.mFourierCoeff F a • UnitAddTorus.mFourierLp 2 a)
            (∑ n ∈ s, UnitAddTorus.mFourierCoeff F n • UnitAddTorus.mFourierLp 2 n),
          Lp.coeFn_smul (UnitAddTorus.mFourierCoeff F a) (UnitAddTorus.mFourierLp 2 a),
          UnitAddTorus.coeFn_mFourierLp 2 a, ih] with y hy1 hy2 hy3 hy4
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hy1 hy2 ⊢
        rw [hy1, hy2, hy3, hy4]
    have hdiff_ae : ((F - sumLp : Lp ℂ 2 (volume : Measure (UnitAddTorus (Fin m)))) :
        UnitAddTorus (Fin m) → ℂ) =ᵐ[volume] (fun y ↦ fT y - gT y) := by
      filter_upwards [Lp.coeFn_sub F sumLp, hmem.coeFn_toLp, hsum_ae] with y hy1 hy2 hy3
      rw [hy1, Pi.sub_apply, hy2, hy3]
    have hL2_sq :
        ‖F - sumLp‖ ^ 2 = ∫ y : UnitAddTorus (Fin m), ‖fT y - gT y‖ ^ 2 := by
      have hnorm2 : ‖F - sumLp‖ ^ 2 = RCLike.re (inner ℂ (F - sumLp) (F - sumLp)) :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (F - sumLp)).symm
      rw [hnorm2, L2.inner_def, ← integral_re (L2.integrable_inner (F - sumLp) (F - sumLp))]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hdiff_ae] with y hy
      rw [hy]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) (fT y - gT y)
    have hint_eq :
        ∫ x, ‖f x - fourierSumInt L (cubeFourierCoeff f) x‖ ^ 2 ∂unitCubeMeasure m =
        ∫ y : UnitAddTorus (Fin m), ‖fT y - gT y‖ ^ 2 := by
      rw [unitCubeMeasure_eq_Ioc]
      have hpre := UnitAddTorus.integral_preimage
        (fun y : UnitAddTorus (Fin m) ↦ ‖fT y - gT y‖ ^ 2) (fun _ : Fin m ↦ (0 : ℝ))
      have hset : {x : Fin m → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) (0 + 1)} =
          Set.univ.pi (fun _ : Fin m ↦ Set.Ioc (0 : ℝ) 1) := by
        ext x; simp
      rw [hset] at hpre
      rw [hpre]
      refine MeasureTheory.setIntegral_congr_fun
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x hx ↦ ?_
      have hx' : ∀ i : Fin m, x i ∈ Set.Ioc (0 : ℝ) (0 + 1) := by
        intro i; simpa using hx i (Set.mem_univ i)
      have he_eq : (e (fun i ↦ (x i : UnitAddCircle))).1 = x := by
        have hsymm := e.apply_symm_apply ⟨x, hx'⟩
        have hval := congr_arg Subtype.val hsymm
        simpa [e, UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using hval
      have hg_eq : gT (fun i ↦ (x i : UnitAddCircle)) =
          fourierSumInt L (cubeFourierCoeff f) x := by
        simp only [gT, fourierSumInt, boxL]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [hcoeff_eq n]
        congr 1
        simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
          Complex.ofReal_one, div_one, ← Complex.exp_sum, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      simp [fT, he_eq, hg_eq]
    rw [hint_eq, ← hL2_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [hlp_norm]
  exact hdist.le

/-- Repaired Theorem A1 (`th.fourier`, `main.tex:494-503`): for every square-integrable
`f : (Fin m → ℝ) → ℂ` on `[0, 1]^m`, the `ℤ^m`-indexed Fourier partial sums with exact
coefficients `cubeFourierCoeff f n` converge to `f` in `L²([0, 1]^m)`. -/
theorem fourier_universal_L2 (m : ℕ) :
    IsUniversalL2 (unitCubeMeasure m)
      (fun L ↦ {g | ∃ c : (Fin m → ℤ) → ℂ, g = fourierSumInt L c})
      {f | MemLp f 2 (unitCubeMeasure m)} := by
  rw [isUniversalL2_iff]
  constructor
  · rintro L g ⟨c, rfl⟩
    refine ⟨fun n ↦ if ∀ k, n k ∈ Finset.Icc (-(L : ℤ)) L then c n else 0, ?_⟩
    ext x
    simp only [fourierSumInt]
    symm
    have hsub : Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(L : ℤ)) L) ⊆
        Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-((L + 1 : ℕ) : ℤ)) ((L + 1 : ℕ) : ℤ)) := by
      intro n hn
      rw [Fintype.mem_piFinset] at hn ⊢
      intro k
      have hk := Finset.mem_Icc.mp (hn k)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [Fintype.mem_piFinset.mp hn]
    · intro n _ hn
      have hnot : ¬ ∀ k : Fin m, n k ∈ Finset.Icc (-(L : ℤ)) L :=
        fun h ↦ hn (Fintype.mem_piFinset.mpr h)
      simp only [hnot, ↓reduceIte, zero_mul]
  · intro f hf ε hε
    obtain ⟨L, hL⟩ := fourier_universal_L2_coeff m f hf ε hε
    let g := fourierSumInt L (cubeFourierCoeff f)
    have hg_cont : Continuous g := by
      change Continuous (fun x : Fin m → ℝ ↦
        ∑ n ∈ Fintype.piFinset (fun _ : Fin m ↦ Finset.Icc (-(L : ℤ)) L),
          cubeFourierCoeff f n *
            Complex.exp (2 * Real.pi * I * ∑ k : Fin m, (n k : ℂ) * x k))
      fun_prop
    have hcomp : IsCompact (Set.pi Set.univ (fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi fun _ : Fin m ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)
    have hfin : IsFiniteMeasure (unitCubeMeasure m) := ⟨by
      rw [unitCubeMeasure_eq_restrict, Measure.restrict_apply_univ, unitCubeSet_eq_pi]
      exact hcomp.measure_lt_top⟩
    obtain ⟨B, hB⟩ := hcomp.exists_bound_of_continuousOn hg_cont.continuousOn
    have hg_mem : MemLp g 2 (unitCubeMeasure m) := by
      refine MemLp.of_bound hg_cont.aestronglyMeasurable B ?_
      rw [unitCubeMeasure_eq_restrict, unitCubeSet_eq_pi]
      filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)]
        with x hx
      exact hB x hx
    exact ⟨L, g, ⟨cubeFourierCoeff f, rfl⟩,
      (hf.sub hg_mem).integrable_norm_pow (by norm_num), hL L le_rfl⟩

end FourierTorus

end Papers.arxiv_2411_19152
