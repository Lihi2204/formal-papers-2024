module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Salzmann, "Quantitative Quantum Zeno
   and Strong Damping Limits in Strong Topology", arXiv:2409.06469 (v1),
   https://arxiv.org/abs/2409.06469v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06469.AttenuatorZeno

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.Semigroups.Duhamel
import Papers.arxiv_2409_06469.DuhamelSemigroup

/-!
# Attenuator Semigroup Perturbation, Remark 5.7, and Joint Non-Vacuity Witness

This module formalizes Remark 5.7 (,
`General_Bino_Formel_and_Application.tex:735-746`) of Robert Salzmann,
*Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology* (`arXiv:2409.06469v1`),
together with an intended-domain joint non-vacuity witness on `ℓ²(ℕ, ℂ)`.

## Main declarations

- `Papers.arxiv_2409_06469.tendsto_duhamel_inv_smul_sub_atZero`:
  Duhamel right-derivative identity `lim_{t → 0+} t⁻¹ • (exp(t(γK + L))x - S(γt)x) = Lx` for
  every `x` in a complex Banach space.
- `Papers.arxiv_2409_06469.hermiticityAndTraceless_of_dampedSemigroup`:
  if `S` and `exp(t(γK + L))` (`t ≥ 0`) are CPTP on `TraceClassEnd H`, then `L` is
  hermiticity-preserving and maps every trace-class operator into the kernel of
  `traceClassTraceCLM`.
- `Papers.arxiv_2409_06469.exists_jordan_parts_vacuum_of_dampedSemigroup_cptp`,
  `Papers.arxiv_2409_06469.norm_zenoProd_attenuatorChannel_density_le`,
  `Papers.arxiv_2409_06469.norm_dampedEvolution_attenuatorSemigroup_density_le`,
  `Papers.arxiv_2409_06469.tendsto_zenoProd_attenuatorChannel_density`, and
  `Papers.arxiv_2409_06469.tendsto_dampedEvolution_attenuatorSemigroup_density`:
  simplified Zeno and strong damping convergence and `O(log n / n)` / `O(log γ / γ)` speed bounds
  for finite-particle density states (`Remark 5.7`).
- `Papers.arxiv_2409_06469.exists_attenuator_zeno_damping_witness`:
  concrete non-vacuity witness on `ℓ²(ℕ, ℂ)` with `L = Tr(·) |1⟩⟨1| - id ≠ 0` whose damped
  semigroup `exp(t(γ K_att + L))` is CPTP for all `γ, t ≥ 0`, satisfying all hypotheses of
  Proposition 5.6 and Remark 5.7 jointly.

## Source correspondence

- `General_Bino_Formel_and_Application.tex:735-746`:
  `hermiticityAndTraceless_of_dampedSemigroup`,
  `exists_jordan_parts_vacuum_of_dampedSemigroup_cptp`,
  `norm_zenoProd_attenuatorChannel_density_le`,
  `norm_dampedEvolution_attenuatorSemigroup_density_le`,
  `tendsto_zenoProd_attenuatorChannel_density`,
  `tendsto_dampedEvolution_attenuatorSemigroup_density`,
  `exists_attenuator_zeno_damping_witness`.

## Formalization Notes

None (minor typographic omission of `(` in `(N + 1) ρ` at
`General_Bino_Formel_and_Application.tex:739,743` is noted in `README.md`).
-/

public section
noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set TauCeti.Semigroups Topology
open PaperLib.OperatorIdeal
open scoped ENNReal InnerProductSpace NNReal lp

namespace Papers.arxiv_2409_06469

universe u

/-! ### Section 1: Duhamel differentiation at `t = 0+` and CPTP generator properties -/

section DuhamelAndHermiticity

/-- Duhamel right-derivative identity at `t = 0+` for every vector `x` in a complex Banach space:
`lim_{t → 0+} t⁻¹ • (exp(t (γ K + L)) x - S(γ t) x) = L x`. -/
theorem tendsto_duhamel_inv_smul_sub_atZero {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] [CompleteSpace X] (S : ContractionSemigroup X) (hS : S.IsComplexLinear)
    (L : X →L[ℂ] X) (γ : ℝ≥0) (x : X) :
    Tendsto
      (fun t : ℝ ↦
        t⁻¹ • ((dampedSemigroup S hS L γ).realOperator t x - (S.rescale γ).realOperator t x))
      (𝓝[>] 0) (𝓝 (L x)) := by
  let T : StronglyContinuousSemigroup X := dampedSemigroup S hS L γ
  let S₀ : ContractionSemigroup X := S.rescale γ
  let f : ℝ → X := fun s ↦ (L.restrictScalars ℝ : X →L[ℝ] X) (T.realOperator s x)
  have hgen : T.generator = ((L.restrictScalars ℝ : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ S₀.generator := by
    dsimp [T, S₀]
    rw [dampedSemigroup_def]
    exact perturbedSemigroup_generator_eq_vadd (S.rescale γ)
      (isComplexLinear_contractionRescale hS γ) L
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (L.restrictScalars ℝ).continuous.comp_continuousOn (T.realOperator_continuousOn_Ici x)
  have hf_zero : f 0 = L x := by simp [f]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ :=
    Metric.continuousWithinAt_iff.1 (hf_cont 0 self_mem_Ici) (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hδ₂_bound⟩ :=
    Metric.continuousAt_iff.1 (S₀.realOperator_continuousAt_zero (L x)) (ε / 4) (by positivity)
  have hIoo_mem : Set.Ioo (0 : ℝ) (min δ₁ δ₂) ∈ 𝓝[>] (0 : ℝ) :=
    Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂)
  refine Filter.eventually_of_mem hIoo_mem fun t ht_mem ↦ ?_
  have ht_pos : 0 < t := ht_mem.1
  have ht_lt₁ : t < δ₁ := lt_of_lt_of_le ht_mem.2 (min_le_left _ _)
  have ht_lt₂ : t < δ₂ := lt_of_lt_of_le ht_mem.2 (min_le_right _ _)
  have hdu :=
    StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd hgen x ht_pos.le
  rw [S₀.toStronglyContinuousSemigroup.duhamel_apply] at hdu
  have hdiff_eq : T.realOperator t x - S₀.realOperator t x =
      ∫ s in Set.Ioc 0 t, S₀.realOperator (t - s) (f s) :=
    sub_eq_of_eq_add' hdu
  have hconv_int :
      IntegrableOn (fun s ↦ S₀.realOperator (t - s) (f s)) (Set.Ioc 0 t) volume :=
    ((continuous_contraction_realOperator_uncurry S₀).comp_continuousOn
      ((continuousOn_const.sub continuousOn_id).prodMk
        (hf_cont.mono Set.Icc_subset_Ici_self))).integrableOn_compact
      isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ L x) (Set.Ioc 0 t) volume :=
    (continuousOn_const.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self
  have hconst_eq : ∫ _s in Set.Ioc (0 : ℝ) t, L x = t • L x := by
    rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le ht_pos.le, sub_zero]
  have hquot_diff :
      t⁻¹ • (T.realOperator t x - S₀.realOperator t x) - L x =
        t⁻¹ • ∫ s in Set.Ioc 0 t, (S₀.realOperator (t - s) (f s) - L x) := by
    rw [hdiff_eq, MeasureTheory.integral_sub hconv_int hconst_int, hconst_eq, smul_sub,
      inv_smul_smul₀ ht_pos.ne']
  have hpt (s : ℝ) (hs : s ∈ Set.Ioc 0 t) :
      ‖S₀.realOperator (t - s) (f s) - L x‖ ≤ ε / 2 := by
    have hs0 : 0 ≤ s := hs.1.le
    have hts0 : 0 ≤ t - s := sub_nonneg.2 hs.2
    have hf_s : ‖f s - L x‖ < ε / 4 := by
      have hs_dist : dist s 0 < δ₁ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact lt_of_le_of_lt hs.2 ht_lt₁
      simpa [hf_zero, dist_eq_norm] using hδ₁_bound hs0 hs_dist
    have hS_s : ‖S₀.realOperator (t - s) (L x) - L x‖ < ε / 4 := by
      have hts_dist : dist (t - s) 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hts0]; linarith [hs.1]
      simpa [S₀.realOperator_zero_apply, dist_eq_norm] using hδ₂_bound hts_dist
    have hsplit : S₀.realOperator (t - s) (f s) - L x =
        S₀.realOperator (t - s) (f s - L x) + (S₀.realOperator (t - s) (L x) - L x) := by
      rw [map_sub]; abel
    have h1 : ‖S₀.realOperator (t - s) (f s - L x)‖ ≤ ε / 4 :=
      ((S₀.realOperator (t - s)).le_opNorm _).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (S₀.contracting_real (t - s))).trans hf_s.le)
    calc ‖S₀.realOperator (t - s) (f s) - L x‖
        = ‖S₀.realOperator (t - s) (f s - L x) + (S₀.realOperator (t - s) (L x) - L x)‖ := by
          rw [hsplit]
      _ ≤ ‖S₀.realOperator (t - s) (f s - L x)‖ + ‖S₀.realOperator (t - s) (L x) - L x‖ :=
          norm_add_le _ _
      _ ≤ ε / 4 + ε / 4 := add_le_add h1 hS_s.le
      _ = ε / 2 := by ring
  have hnorm_int :
      ‖∫ s in Set.Ioc 0 t, (S₀.realOperator (t - s) (f s) - L x)‖ ≤ t * (ε / 2) := by
    have hsub_int : IntegrableOn (fun s ↦ S₀.realOperator (t - s) (f s) - L x) (Set.Ioc 0 t)
        volume := hconv_int.sub hconst_int
    have hrhs_eq : ∫ _s in Set.Ioc (0 : ℝ) t, (ε / 2) = t * (ε / 2) := by
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioc_of_le ht_pos.le, sub_zero,
        smul_eq_mul]
    calc ‖∫ s in Set.Ioc 0 t, (S₀.realOperator (t - s) (f s) - L x)‖
        ≤ ∫ s in Set.Ioc 0 t, ‖S₀.realOperator (t - s) (f s) - L x‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ _s in Set.Ioc (0 : ℝ) t, (ε / 2) :=
          MeasureTheory.setIntegral_mono_on hsub_int.norm
            ((continuousOn_const.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self)
            measurableSet_Ioc hpt
      _ = t * (ε / 2) := hrhs_eq
  rw [dist_eq_norm, hquot_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht_pos.le)]
  calc t⁻¹ * ‖∫ s in Set.Ioc 0 t, (S₀.realOperator (t - s) (f s) - L x)‖
      ≤ t⁻¹ * (t * (ε / 2)) := mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.2 ht_pos.le)
    _ = ε / 2 := by field_simp [ht_pos.ne']
    _ < ε := half_lt_self hε

/-- If `S` is a complex-linear semigroup of CPTP channels on `TraceClassEnd H` and
`dampedEvolution S hS L γ t` is CPTP for all `t ≥ 0` (at some `γ : ℝ≥0`), then `L` is
hermiticity-preserving (`(L x)* = L (x*)`) and every operator in the image of `L` is traceless
(`Tr(L x) = 0`) (`Remark 5.7`, ). -/
theorem hermiticityAndTraceless_of_dampedSemigroup {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : ContractionSemigroup (TraceClassEnd H)} (hS : S.IsComplexLinear)
    (hScptp : ∀ t : ℝ≥0, IsTraceClassCPTP (S.complexLinearOperator hS t))
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (γ : ℝ≥0)
    (hTcptp : ∀ t : ℝ, 0 ≤ t →
      IsTraceClassCPTP (dampedEvolution S hS L (γ : ℝ) t))
    (x : TraceClassEnd H) :
    TauCeti.traceClassTraceCLM ℂ H (L x) = 0 ∧
      traceClassAdjointLIE (L x) = L (traceClassAdjointLIE x) := by
  have htend (y : TraceClassEnd H) := tendsto_duhamel_inv_smul_sub_atZero S hS L γ y
  have hT_eq (t : ℝ) (y : TraceClassEnd H) :
      (dampedSemigroup S hS L γ).realOperator t y = dampedEvolution S hS L (γ : ℝ) t y := by
    simp only [dampedEvolution_apply_eq_realOperator, Real.toNNReal_coe]
  have hS_eq {t : ℝ} (ht : 0 ≤ t) (y : TraceClassEnd H) :
      (S.rescale γ).realOperator t y = S.complexLinearOperator hS (γ * t.toNNReal) y := by
    rw [StronglyContinuousSemigroup.complexLinearOperator_apply, ← S.realOperator_coe,
      NNReal.coe_mul, Real.coe_toNNReal t ht,
      S.rescale_toStronglyContinuousSemigroup, StronglyContinuousSemigroup.rescale_realOperator]
  have htr : TauCeti.traceClassTraceCLM ℂ H (L x) = 0 := by
    have ht_lim : Tendsto (fun t : ℝ ↦ TauCeti.traceClassTraceCLM ℂ H
        (t⁻¹ • ((dampedSemigroup S hS L γ).realOperator t x -
          (S.rescale γ).realOperator t x))) (𝓝[>] 0)
        (𝓝 (TauCeti.traceClassTraceCLM ℂ H (L x))) :=
      ((TauCeti.traceClassTraceCLM ℂ H).continuous.tendsto (L x)).comp (htend x)
    have hzero : (fun t : ℝ ↦ TauCeti.traceClassTraceCLM ℂ H
        (t⁻¹ • ((dampedSemigroup S hS L γ).realOperator t x -
          (S.rescale γ).realOperator t x))) =ᶠ[𝓝[>] 0] fun _ ↦ (0 : ℂ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht_mem
      have ht : 0 ≤ t := le_of_lt ht_mem
      rw [← Complex.coe_smul, map_smul, map_sub, hT_eq t x, hS_eq ht x,
        (isTracePreserving_iff.1 (isTraceClassCPTP_iff.1 (hTcptp t ht)).2) x,
        (isTracePreserving_iff.1
          (isTraceClassCPTP_iff.1 (hScptp (γ * t.toNNReal))).2) x,
        sub_self, smul_zero]
    exact tendsto_nhds_unique ht_lim (tendsto_const_nhds.congr' hzero.symm)
  have hadj : traceClassAdjointLIE (L x) = L (traceClassAdjointLIE x) := by
    have hlhs : Tendsto (fun t : ℝ ↦ traceClassAdjointLIE
        (t⁻¹ • ((dampedSemigroup S hS L γ).realOperator t x -
          (S.rescale γ).realOperator t x))) (𝓝[>] 0)
        (𝓝 (traceClassAdjointLIE (L x))) :=
      (traceClassAdjointLIE.continuous.tendsto (L x)).comp (htend x)
    have hrhs := htend (traceClassAdjointLIE x)
    have heq : (fun t : ℝ ↦ traceClassAdjointLIE
        (t⁻¹ • ((dampedSemigroup S hS L γ).realOperator t x -
          (S.rescale γ).realOperator t x))) =ᶠ[𝓝[>] 0]
        (fun t : ℝ ↦ t⁻¹ • ((dampedSemigroup S hS L γ).realOperator t
          (traceClassAdjointLIE x) -
          (S.rescale γ).realOperator t (traceClassAdjointLIE x))) := by
      filter_upwards [self_mem_nhdsWithin] with t ht_mem
      have ht : 0 ≤ t := le_of_lt ht_mem
      rw [← Complex.coe_smul, traceClassAdjointLIE.map_smulₛₗ, Complex.conj_ofReal,
        Complex.coe_smul, map_sub, hT_eq t x, hS_eq ht x,
        (isTraceClassCPTP_iff.1 (hTcptp t ht)).1.map_adjoint x,
        (isTraceClassCPTP_iff.1 (hScptp (γ * t.toNNReal))).1.map_adjoint x,
        ← hT_eq t _, ← hS_eq ht _]
    exact tendsto_nhds_unique (hlhs.congr' heq) hrhs
  exact ⟨htr, hadj⟩

end DuhamelAndHermiticity

/-! ### Section 2: Remark 5.7 (`rem:AttZeno`) for density states -/

section Remark57

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Under the hypotheses of Remark 5.7, `L(|0⟩⟨0|)` is traceless and self-adjoint, so it admits a
Jordan decomposition `L(|0⟩⟨0|) = L_pos - L_neg` into positive trace-class operators with
`‖L_pos‖ + ‖L_neg‖ = ‖L(|0⟩⟨0|)‖`. -/
theorem exists_jordan_parts_vacuum_of_dampedSemigroup_cptp (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (γ₀ : ℝ≥0)
    (hTcptp : ∀ s : ℝ, 0 ≤ s →
      IsTraceClassCPTP
        (dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
          L (γ₀ : ℝ) s)) :
    TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b)) = 0 ∧
      traceClassAdjointLIE (L (vacuumState b)) = L (vacuumState b) ∧
      ∃ L_pos L_neg : TraceClassEnd H,
        IsTraceClassPositive L_pos ∧ IsTraceClassPositive L_neg ∧
          L (vacuumState b) = L_pos - L_neg ∧ ‖L_pos‖ + ‖L_neg‖ = ‖L (vacuumState b)‖ := by
  have hht := hermiticityAndTraceless_of_dampedSemigroup (isComplexLinear_attenuatorSemigroup b)
    (isTraceClassCPTP_attenuatorSemigroup b) L γ₀ hTcptp (vacuumState b)
  have hvac_sa : traceClassAdjointLIE (vacuumState b) = vacuumState b :=
    (isDensityState_iff.1 (isDensityState_vacuumState b)).1.adjoint_eq
  have hsa : traceClassAdjointLIE (L (vacuumState b)) = L (vacuumState b) := by
    rw [hht.2, hvac_sa]
  exact ⟨hht.1, hsa, exists_pos_sub_pos_of_adjoint_eq hsa⟩

/-- Simplified `O(log n / n)` Zeno speed bound for finite-particle density states when
`exp(t (γ₀ K_att + L))` is CPTP (`Remark 5.7`, ). -/
theorem norm_zenoProd_attenuatorChannel_density_le (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (hL : L ≠ 0) (γ₀ : ℝ≥0)
    (hTcptp : ∀ s : ℝ, 0 ≤ s →
      IsTraceClassCPTP
        (dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
          L (γ₀ : ℝ) s))
    {η : ℂ} (hη : ‖η‖ < 1) {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ n : ℕ, 2 ≤ n →
        ∀ ρ L_pos L_neg : TraceClassEnd H,
          IsDensityState ρ → particleNumber b ρ ≠ ⊤ →
          IsTraceClassPositive L_pos → IsTraceClassPositive L_neg →
          L (vacuumState b) = L_pos - L_neg →
          particleNumber b L_pos ≠ ⊤ → particleNumber b L_neg ≠ ⊤ →
          ‖zenoProd (attenuatorChannel b η) L t n ρ - vacuumState b‖ ≤
            (C * Real.log (n : ℝ) / (n : ℝ)) *
              ((particleNumberPlusOne b ρ).toReal +
                ((particleNumberPlusOne b L_pos).toReal +
                  (particleNumberPlusOne b L_neg).toReal) / ‖L‖) := by
  have htr0 : TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b)) = 0 :=
    (exists_jordan_parts_vacuum_of_dampedSemigroup_cptp b L γ₀ hTcptp).1
  obtain ⟨C, hC1, hb⟩ := norm_zenoProd_sub_effectiveZenoOp_attenuator_le b L hL hη ht
  refine ⟨C, hC1, fun n hn ρ L_pos L_neg hρ hfρ hLp hLn hLdec hfLp hfLn ↦ ?_⟩
  have h0_pos : IsTraceClassPositive (0 : TraceClassEnd H) :=
    isTraceClassPositive_zero
  have h0_fin : particleNumber b (0 : TraceClassEnd H) ≠ ⊤ := by
    simp [particleNumber_def]
  have h0_plus : (particleNumberPlusOne b (0 : TraceClassEnd H)).toReal = 0 := by
    simp [particleNumberPlusOne_def]
  have hmain := hb n hn ρ ρ 0 0 0 L_pos L_neg 0 0
    (isDensityState_iff.1 hρ).1 h0_pos h0_pos h0_pos hLp hLn h0_pos h0_pos
    hfρ h0_fin h0_fin h0_fin hfLp hfLn h0_fin h0_fin
    (by simp) (by rw [hLdec]; simp)
  rw [htr0, mul_zero, Complex.exp_zero, one_smul, (isDensityState_iff.1 hρ).2, one_smul,
    h0_plus, hρ.norm_eq_one] at hmain
  simpa [div_eq_mul_inv] using hmain

/-- Simplified `O(log γ / γ)` strong damping speed bound for finite-particle density states when
`exp(t (γ₀ K_att + L))` is CPTP (`Remark 5.7`, ). -/
theorem norm_dampedEvolution_attenuatorSemigroup_density_le (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (hL : L ≠ 0) (γ₀ : ℝ≥0)
    (hTcptp : ∀ s : ℝ, 0 ≤ s →
      IsTraceClassCPTP
        (dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
          L (γ₀ : ℝ) s))
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ γ : ℝ, 2 ≤ γ →
        ∀ ρ L_pos L_neg : TraceClassEnd H,
          IsDensityState ρ → particleNumber b ρ ≠ ⊤ →
          IsTraceClassPositive L_pos → IsTraceClassPositive L_neg →
          L (vacuumState b) = L_pos - L_neg →
          particleNumber b L_pos ≠ ⊤ → particleNumber b L_neg ≠ ⊤ →
          ‖dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b) L γ t ρ -
            vacuumState b‖ ≤
            (C * Real.log γ / γ) *
              ((particleNumberPlusOne b ρ).toReal +
                ((particleNumberPlusOne b L_pos).toReal +
                  (particleNumberPlusOne b L_neg).toReal) / ‖L‖) := by
  have htr0 : TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b)) = 0 :=
    (exists_jordan_parts_vacuum_of_dampedSemigroup_cptp b L γ₀ hTcptp).1
  obtain ⟨C, hC1, hb⟩ := norm_dampedEvolution_sub_effectiveZenoOp_attenuator_le b L hL ht
  refine ⟨C, hC1, fun γ hγ ρ L_pos L_neg hρ hfρ hLp hLn hLdec hfLp hfLn ↦ ?_⟩
  have h0_pos : IsTraceClassPositive (0 : TraceClassEnd H) :=
    isTraceClassPositive_zero
  have h0_fin : particleNumber b (0 : TraceClassEnd H) ≠ ⊤ := by
    simp [particleNumber_def]
  have h0_plus : (particleNumberPlusOne b (0 : TraceClassEnd H)).toReal = 0 := by
    simp [particleNumberPlusOne_def]
  have hmain := hb γ hγ ρ ρ 0 0 0 L_pos L_neg 0 0
    (isDensityState_iff.1 hρ).1 h0_pos h0_pos h0_pos hLp hLn h0_pos h0_pos
    hfρ h0_fin h0_fin h0_fin hfLp hfLn h0_fin h0_fin
    (by simp) (by rw [hLdec]; simp)
  rw [htr0, mul_zero, Complex.exp_zero, one_smul, (isDensityState_iff.1 hρ).2, one_smul,
    h0_plus, hρ.norm_eq_one] at hmain
  simpa [div_eq_mul_inv] using hmain

/-- Under Remark 5.7, any density state `ρ` converges in trace norm to the vacuum state
`vacuumState b` in the Zeno limit. -/
theorem tendsto_zenoProd_attenuatorChannel_density (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (γ₀ : ℝ≥0)
    (hTcptp : ∀ s : ℝ, 0 ≤ s →
      IsTraceClassCPTP
        (dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
          L (γ₀ : ℝ) s))
    {η : ℂ} (hη : ‖η‖ < 1) {t : ℝ} (ht : 0 ≤ t) {ρ : TraceClassEnd H}
    (hρ : IsDensityState ρ) :
    Tendsto (fun n : ℕ ↦ zenoProd (attenuatorChannel b η) L t n ρ) atTop (𝓝 (vacuumState b)) := by
  have htr0 : TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b)) = 0 :=
    (exists_jordan_parts_vacuum_of_dampedSemigroup_cptp b L γ₀ hTcptp).1
  simpa [htr0, (isDensityState_iff.1 hρ).2] using
    tendsto_zenoProd_attenuatorChannel b L hη ht ρ

/-- Under Remark 5.7, any density state `ρ` converges in trace norm to the vacuum state
`vacuumState b` in the strong damping limit. -/
theorem tendsto_dampedEvolution_attenuatorSemigroup_density (b : HilbertBasis ℕ ℂ H)
    (L : TraceClassEnd H →L[ℂ] TraceClassEnd H) (γ₀ : ℝ≥0)
    (hTcptp : ∀ s : ℝ, 0 ≤ s →
      IsTraceClassCPTP
        (dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
          L (γ₀ : ℝ) s))
    {t : ℝ} (ht : 0 < t) {ρ : TraceClassEnd H} (hρ : IsDensityState ρ) :
    Tendsto
      (fun γ : ℝ ↦
        dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b) L γ t ρ)
      atTop (𝓝 (vacuumState b)) := by
  have htr0 : TauCeti.traceClassTraceCLM ℂ H (L (vacuumState b)) = 0 :=
    (exists_jordan_parts_vacuum_of_dampedSemigroup_cptp b L γ₀ hTcptp).1
  simpa [htr0, (isDensityState_iff.1 hρ).2] using
    tendsto_dampedEvolution_attenuatorSemigroup b L ht ρ

end Remark57

/-! ### Section 3: Intended-domain joint non-vacuity witness on `ℓ²(ℕ, ℂ)` -/

section JointWitness

private abbrev l2Hilbert : Type := lp (fun _ : ℕ ↦ ℂ) 2

private noncomputable def l2Basis : HilbertBasis ℕ ℂ l2Hilbert :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ l2Hilbert)

private lemma unitaryConjCLM_traceClassRankOne_self {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H) (u : H) :
    unitaryConjCLM K (traceClassRankOne u u) =
      traceClassRankOne (K u) (K u) := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext v
  simp only [toContinuousLinearMap_unitaryConjCLM,
    toContinuousLinearMap_traceClassRankOne, ContinuousLinearMap.comp_apply,
    rankOne_apply, map_smul, ContinuousLinearMap.adjoint_inner_right]

private lemma traceClassRankOne_smul_self {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℂ) (u : H) :
    traceClassRankOne (c • u) (c • u) =
      ((‖c‖ ^ 2 : ℝ) : ℂ) • traceClassRankOne u u := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext v
  have hc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj', ← Complex.ofReal_pow]
  simp only [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
    toContinuousLinearMap_traceClassRankOne, smul_apply, rankOne_apply, inner_smul_left,
    smul_smul]
  congr 1; rw [← hc]; ring

private lemma attenuatorChannel_basis_one {H : Type u} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (b : HilbertBasis ℕ ℂ H) {η : ℂ} (hη : ‖η‖ ≤ 1) :
    attenuatorChannel b η (traceClassRankOne (b 1) (b 1)) =
      ((‖η‖ ^ 2 : ℝ) : ℂ) • traceClassRankOne (b 1) (b 1) +
        ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) • vacuumState b := by
  have h1η : 0 ≤ 1 - ‖η‖ ^ 2 := by nlinarith [norm_nonneg η]
  have hsum := hasSum_attenuatorKraus b η (traceClassRankOne (b 1) (b 1))
  have hterm (l : ℕ) :
      unitaryConjCLM (attenuatorKraus b η l) (traceClassRankOne (b 1) (b 1)) =
        if l = 0 then ((‖η‖ ^ 2 : ℝ) : ℂ) • traceClassRankOne (b 1) (b 1)
        else if l = 1 then ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) • vacuumState b
        else 0 := by
    rw [unitaryConjCLM_traceClassRankOne_self]
    rcases l with _ | l
    · rw [attenuatorKraus_basis b hη 0 1]
      simp [traceClassRankOne_smul_self]
    · rcases l with _ | l
      · rw [attenuatorKraus_basis b hη 1 1]
        have hne : (0 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero 0
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
          pow_one, one_mul, pow_zero, mul_one, hne]
        rw [traceClassRankOne_smul_self, Complex.norm_real,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt h1η, vacuumState_def]
      · have h0 : attenuatorKraus b η (l + 2) (b 1) = 0 :=
          attenuatorKraus_basis_eq_zero_of_lt b η (by omega)
        rw [h0]
        have h0ne : l + 2 ≠ 0 := by omega
        have h1ne : l + 2 ≠ 1 := by omega
        simp only [h0ne, h1ne, ↓reduceIte]
        apply TauCeti.OperatorGauge.Carrier.ext; ext v
        simp [toContinuousLinearMap_traceClassRankOne]
  have hfin : HasSum
      (fun l : ℕ ↦
        if l = 0 then ((‖η‖ ^ 2 : ℝ) : ℂ) • traceClassRankOne (b 1) (b 1)
        else if l = 1 then ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) • vacuumState b
        else 0)
      (((‖η‖ ^ 2 : ℝ) : ℂ) • traceClassRankOne (b 1) (b 1) +
        ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) • vacuumState b) := by
    have hsup : ∀ l ∉ Finset.range 2,
        (if l = 0 then ((‖η‖ ^ 2 : ℝ) : ℂ) • traceClassRankOne (b 1) (b 1)
        else if l = 1 then ((1 - ‖η‖ ^ 2 : ℝ) : ℂ) • vacuumState b
        else 0) = 0 := fun l hl ↦ by
      simp only [Finset.mem_range, not_lt] at hl
      have h0 : l ≠ 0 := by omega
      have h1 : l ≠ 1 := by omega
      simp [h0, h1]
    have hs : HasSum _ _ :=
      hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) hsup
    simpa [Finset.sum_range_succ] using hs
  exact (hsum.congr_fun fun l ↦ (hterm l).symm).unique hfin

private lemma memℓp_swap (ψ : l2Hilbert) :
    Memℓp (fun n : ℕ ↦ ψ (Equiv.swap (0 : ℕ) 1 n)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact (Equiv.swap (0 : ℕ) 1).summable_iff.2
    ((memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).1 (lp.memℓp ψ))

private noncomputable def swap01Fun (ψ : l2Hilbert) : l2Hilbert :=
  ⟨fun n ↦ ψ (Equiv.swap (0 : ℕ) 1 n), memℓp_swap ψ⟩

private noncomputable def swap01LI : l2Hilbert →ₗᵢ[ℂ] l2Hilbert where
  toFun := swap01Fun
  map_add' ψ φ := by ext n; rfl
  map_smul' c ψ := by ext n; rfl
  norm_map' ψ := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    change ‖swap01Fun ψ‖ = ‖ψ‖
    rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (swap01Fun ψ),
      lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) ψ, h2]
    congr 1
    exact (Equiv.swap (0 : ℕ) 1).tsum_eq fun n ↦ ‖ψ n‖ ^ (2 : ℝ)

private lemma swap01LI_invol (ψ : l2Hilbert) : swap01LI (swap01LI ψ) = ψ := by
  ext n
  have h : Equiv.swap (0 : ℕ) 1 (Equiv.swap (0 : ℕ) 1 n) = n := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp
      · simp [Equiv.swap_apply_of_ne_of_ne hn0 hn1]
  exact congrArg (fun k ↦ (ψ : ℕ → ℂ) k) h

private lemma swap01LI_basis_zero : swap01LI (l2Basis 0) = l2Basis 1 := by
  apply l2Basis.repr.injective; ext k
  change (l2Basis 0) (Equiv.swap (0 : ℕ) 1 k) = (l2Basis 1) k
  change l2Basis.repr (l2Basis 0) (Equiv.swap (0 : ℕ) 1 k) = l2Basis.repr (l2Basis 1) k
  rw [l2Basis.repr_apply_apply, l2Basis.repr_apply_apply]
  rcases eq_or_ne k 1 with rfl | hk1
  · simp [Equiv.swap_apply_right, inner_self_eq_norm_sq_to_K, l2Basis.orthonormal.1]
  · have hkn : Equiv.swap (0 : ℕ) 1 k ≠ 0 := by
      intro heq
      have := congrArg (Equiv.swap (0 : ℕ) 1) heq
      simp only [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
      exact hk1 this
    rw [l2Basis.orthonormal.2 hkn, l2Basis.orthonormal.2 hk1]

private lemma swap01CLM_mem_unitary :
    swap01LI.toContinuousLinearMap ∈ unitary (l2Hilbert →L[ℂ] l2Hilbert) := by
  let U : l2Hilbert →L[ℂ] l2Hilbert := swap01LI.toContinuousLinearMap
  have hUU : U ∘L U = 1 := by
    ext x : 1; exact swap01LI_invol x
  have hadj : U.adjoint = U := by
    ext x : 1; apply ext_inner_right ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_left]
    change ⟪x, swap01LI y⟫_ℂ = ⟪swap01LI x, y⟫_ℂ
    rw [← swap01LI.inner_map_map x (swap01LI y), swap01LI_invol]
  rw [Unitary.mem_iff]
  change U.adjoint ∘L U = 1 ∧ U ∘L U.adjoint = 1
  rw [hadj]
  exact ⟨hUU, hUU⟩

private lemma isTraceClassCPTP_Q1 :
    let σ₁ : TraceClassEnd l2Hilbert :=
      traceClassRankOne (l2Basis 1) (l2Basis 1)
    let Q₁ : TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert :=
      (TauCeti.traceClassTraceCLM ℂ l2Hilbert).smulRight σ₁
    IsTraceClassCPTP Q₁ := by
  intro σ₁ Q₁
  let U : l2Hilbert →L[ℂ] l2Hilbert := swap01LI.toContinuousLinearMap
  have hQ₁_eq : Q₁ = (unitaryConjCLM U).comp (vacuumProj l2Basis) := by
    ext x : 1
    rw [ContinuousLinearMap.comp_apply, vacuumProj_apply, map_smul, vacuumState_def,
      unitaryConjCLM_traceClassRankOne_self]
    change TauCeti.traceClassTraceCLM ℂ l2Hilbert x • σ₁ =
      TauCeti.traceClassTraceCLM ℂ l2Hilbert x •
        traceClassRankOne (swap01LI (l2Basis 0)) (swap01LI (l2Basis 0))
    rw [swap01LI_basis_zero]
  rw [hQ₁_eq]
  exact (isTraceClassCPTP_unitaryConjCLM swap01CLM_mem_unitary).comp
    (isTraceClassCPTP_vacuumProj l2Basis)

private lemma witness_a_nonneg (γ : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 - Real.exp (-(1 + 2 * (γ : ℝ)) * t)) / (1 + 2 * (γ : ℝ)) := by
  have hden : 0 < 1 + 2 * (γ : ℝ) := by positivity
  have hexp : Real.exp (-(1 + 2 * (γ : ℝ)) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [NNReal.coe_nonneg γ]
  exact div_nonneg (sub_nonneg.2 hexp) hden.le

private lemma witness_bcoef_nonneg (γ : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 - Real.exp (-t)) -
      (1 - Real.exp (-(1 + 2 * (γ : ℝ)) * t)) / (1 + 2 * (γ : ℝ)) := by
  have hden : 0 < 1 + 2 * (γ : ℝ) := by positivity
  let φ : ℝ → ℝ := fun u ↦
    2 * (γ : ℝ) - (1 + 2 * (γ : ℝ)) * Real.exp (-u) + Real.exp (-(1 + 2 * (γ : ℝ)) * u)
  let φ' : ℝ → ℝ := fun u ↦
    (1 + 2 * (γ : ℝ)) * (Real.exp (-u) - Real.exp (-(1 + 2 * (γ : ℝ)) * u))
  have hderiv (u : ℝ) : HasDerivAt φ (φ' u) u := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 2 * (γ : ℝ) - (1 + 2 * (γ : ℝ)) * Real.exp (-s))
        ((1 + 2 * (γ : ℝ)) * Real.exp (-u)) u := by
      have h := (((hasDerivAt_neg u).exp).const_mul (1 + 2 * (γ : ℝ))).const_sub (2 * (γ : ℝ))
      convert h using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 + 2 * (γ : ℝ)) * s))
        (-(1 + 2 * (γ : ℝ)) * Real.exp (-(1 + 2 * (γ : ℝ)) * u)) u := by
      have h := ((hasDerivAt_neg u).const_mul (1 + 2 * (γ : ℝ))).exp
      have heqfun : (fun s : ℝ ↦ Real.exp (-(1 + 2 * (γ : ℝ)) * s)) =
          fun s : ℝ ↦ Real.exp ((1 + 2 * (γ : ℝ)) * -s) := by
        funext s; congr 1; ring
      rw [heqfun]
      convert h using 1
      have hexp_eq : -(1 + 2 * (γ : ℝ)) * u = (1 + 2 * (γ : ℝ)) * -u := by ring
      rw [hexp_eq]; ring
    convert h1.add h2 using 1
    dsimp [φ']; ring
  have hcont : ContinuousOn φ' (Set.uIcc 0 t) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.mul ((Real.continuous_exp.comp continuous_neg).sub
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    hcont.intervalIntegrable
  have hnonneg_int : 0 ≤ ∫ u in (0 : ℝ)..t, φ' u := by
    refine intervalIntegral.integral_nonneg ht fun u hu ↦ ?_
    have hu0 : 0 ≤ u := hu.1
    have hle : -(1 + 2 * (γ : ℝ)) * u ≤ -u := by nlinarith [NNReal.coe_nonneg γ]
    exact mul_nonneg hden.le (sub_nonneg.2 (Real.exp_le_exp.2 hle))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφt : 0 ≤ φ t := by linarith
  have heq : (1 - Real.exp (-t)) -
      (1 - Real.exp (-(1 + 2 * (γ : ℝ)) * t)) / (1 + 2 * (γ : ℝ)) =
      φ t / (1 + 2 * (γ : ℝ)) := by
    dsimp [φ]; field_simp [hden.ne']; ring
  rw [heq]; exact div_nonneg hφt hden.le

private lemma real_coe_smul_l2 (r : ℝ) (y : TraceClassEnd l2Hilbert) :
    (r : ℂ) • y = r • y := by
  apply TauCeti.OperatorGauge.Carrier.ext; ext v; rfl

private lemma clm_real_smul_apply_l2 (r : ℝ)
    (T : TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert)
    (y : TraceClassEnd l2Hilbert) :
    (r • T) y = (r : ℂ) • T y := by
  rw [_root_.smul_apply]; apply TauCeti.OperatorGauge.Carrier.ext; ext v; rfl

private lemma witness_duhamel_W_eq (γ : ℝ≥0) {t : ℝ} (ht : 0 ≤ t)
    (x : TraceClassEnd l2Hilbert) :
    let σ₁ : TraceClassEnd l2Hilbert :=
      traceClassRankOne (l2Basis 1) (l2Basis 1)
    let Q₁ : TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert :=
      (TauCeti.traceClassTraceCLM ℂ l2Hilbert).smulRight σ₁
    let L : TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert := Q₁ - 1
    let a : ℝ → ℝ := fun u ↦ (1 - Real.exp (-(1 + 2 * (γ : ℝ)) * u)) / (1 + 2 * (γ : ℝ))
    let bcoef : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) - a u
    let Sγ : ContractionSemigroup (TraceClassEnd l2Hilbert) :=
      (attenuatorSemigroup l2Basis).rescale γ
    let W : ℝ → TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert :=
      fun u ↦ Real.exp (-u) • Sγ.complexLinearOperator
        (isComplexLinear_contractionRescale (isComplexLinear_attenuatorSemigroup l2Basis) γ)
        u.toNNReal + a u • Q₁ + bcoef u • vacuumProj l2Basis
    W t x = Sγ.realOperator t x + ∫ s in Set.Ioc 0 t, Sγ.realOperator (t - s) (L (W s x)) := by
  intro σ₁ Q₁ L a bcoef Sγ W
  have hden : 0 < 1 + 2 * (γ : ℝ) := by positivity
  have hS_eq {u : ℝ} (hu : 0 ≤ u) (y : TraceClassEnd l2Hilbert) :
      Sγ.realOperator u y = attenuatorChannel l2Basis (Real.exp (-((γ : ℝ) * u)) : ℂ) y := by
    dsimp only [Sγ]
    rw [ContractionSemigroup.rescale_toStronglyContinuousSemigroup,
      StronglyContinuousSemigroup.rescale_realOperator,
      attenuatorSemigroup_realOperator l2Basis (mul_nonneg γ.coe_nonneg hu)]
  have hW_eval {u : ℝ} (_hu : 0 ≤ u) (y : TraceClassEnd l2Hilbert) :
      W u y = (Real.exp (-u) : ℂ) • Sγ.realOperator u y + (a u : ℂ) • Q₁ y +
        (bcoef u : ℂ) • vacuumProj l2Basis y := by
    dsimp only [W]
    rw [_root_.add_apply, _root_.add_apply, clm_real_smul_apply_l2, clm_real_smul_apply_l2,
      clm_real_smul_apply_l2]
    rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
      StronglyContinuousSemigroup.realOperator_def]
  have hQ₁_S {u : ℝ} (hu : 0 ≤ u) (y : TraceClassEnd l2Hilbert) :
      Q₁ (Sγ.realOperator u y) = Q₁ y := by
    rw [hS_eq hu y]
    have hη : ‖(Real.exp (-((γ : ℝ) * u)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      nlinarith [NNReal.coe_nonneg γ]
    have htp := (isTracePreserving_iff.1
      (isTraceClassCPTP_iff.1 (isTraceClassCPTP_attenuatorChannel l2Basis hη)).2) y
    change TauCeti.traceClassTraceCLM ℂ l2Hilbert _ • σ₁ =
      TauCeti.traceClassTraceCLM ℂ l2Hilbert y • σ₁
    rw [htp]
  have hQ₁_Q₁ (y : TraceClassEnd l2Hilbert) : Q₁ (Q₁ y) = Q₁ y := by
    have htr : TauCeti.traceClassTraceCLM ℂ l2Hilbert σ₁ = 1 := by
      rw [traceClassTraceCLM_traceClassRankOne, inner_self_eq_norm_sq_to_K,
        l2Basis.orthonormal.1 1]
      simp
    dsimp only [Q₁]
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, htr, one_smul]
  have hQ₁_P (y : TraceClassEnd l2Hilbert) : Q₁ (vacuumProj l2Basis y) = Q₁ y := by
    rw [vacuumProj_apply]
    dsimp only [Q₁]
    simp only [ContinuousLinearMap.smulRight_apply, map_smul, traceClassTraceCLM_vacuumState,
      one_smul]
  have hQ₁_W {u : ℝ} (hu : 0 ≤ u) (y : TraceClassEnd l2Hilbert) : Q₁ (W u y) = Q₁ y := by
    rw [hW_eval hu y, map_add, map_add, map_smul, map_smul, map_smul, hQ₁_S hu y, hQ₁_Q₁ y,
      hQ₁_P y, ← add_smul, ← add_smul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    have hsum : Real.exp (-u) + a u + bcoef u = 1 := by dsimp [bcoef]; ring
    rw [hsum, Complex.ofReal_one, one_smul]
  have hS_Q₁ {r : ℝ} (hr : 0 ≤ r) (y : TraceClassEnd l2Hilbert) :
      Sγ.realOperator r (Q₁ y) =
        (Real.exp (-2 * (γ : ℝ) * r) : ℂ) • Q₁ y +
          (1 - Real.exp (-2 * (γ : ℝ) * r) : ℂ) • vacuumProj l2Basis y := by
    rw [hS_eq hr (Q₁ y)]
    have hη : ‖(Real.exp (-((γ : ℝ) * r)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      nlinarith [NNReal.coe_nonneg γ]
    have hnorm_sq : ‖(Real.exp (-((γ : ℝ) * r)) : ℂ)‖ ^ 2 = Real.exp (-2 * (γ : ℝ) * r) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_nat_mul]
      congr 1; push_cast; ring
    change attenuatorChannel l2Basis (Real.exp (-((γ : ℝ) * r)) : ℂ)
        (TauCeti.traceClassTraceCLM ℂ l2Hilbert y • σ₁) = _
    rw [map_smul, attenuatorChannel_basis_one l2Basis hη, hnorm_sq, smul_add, smul_smul, smul_smul]
    have hc₁ : TauCeti.traceClassTraceCLM ℂ l2Hilbert y * (Real.exp (-2 * (γ : ℝ) * r) : ℂ) =
        (Real.exp (-2 * (γ : ℝ) * r) : ℂ) * TauCeti.traceClassTraceCLM ℂ l2Hilbert y := mul_comm _ _
    have hc₂ : TauCeti.traceClassTraceCLM ℂ l2Hilbert y *
        ((1 - Real.exp (-2 * (γ : ℝ) * r) : ℝ) : ℂ) =
        ((1 - Real.exp (-2 * (γ : ℝ) * r) : ℝ) : ℂ) * TauCeti.traceClassTraceCLM ℂ l2Hilbert y :=
      mul_comm _ _
    rw [hc₁, hc₂, ← smul_smul, ← smul_smul]
    dsimp only [Q₁, σ₁]
    simp only [ContinuousLinearMap.smulRight_apply, vacuumProj_apply, Complex.ofReal_sub,
      Complex.ofReal_one]
  have hS_P {r : ℝ} (hr : 0 ≤ r) (y : TraceClassEnd l2Hilbert) :
      Sγ.realOperator r (vacuumProj l2Basis y) = vacuumProj l2Basis y := by
    rw [hS_eq hr (vacuumProj l2Basis y), vacuumProj_apply, map_smul, ← coherentState_zero l2Basis]
    have hη : ‖(Real.exp (-((γ : ℝ) * r)) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
      nlinarith [NNReal.coe_nonneg γ]
    rw [attenuatorChannel_coherentState l2Basis hη, mul_zero, coherentState_zero l2Basis]
  have hS_S {s : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
      Sγ.realOperator (t - s) (Sγ.realOperator s x) = Sγ.realOperator t x := by
    rw [← Sγ.realOperator_add_apply (t - s) s (sub_nonneg.2 hst) hs x, sub_add_cancel]
  let g₁ : ℝ → ℝ := fun s ↦ -Real.exp (-s)
  let g₂ : ℝ → ℝ := fun s ↦ Real.exp (-2 * (γ : ℝ) * (t - s)) * (1 - a s)
  let g₃ : ℝ → ℝ := fun s ↦ Real.exp (-s) - g₂ s
  have hintegrand (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      Sγ.realOperator (t - s) (L (W s x)) =
        (g₁ s : ℂ) • Sγ.realOperator t x + (g₂ s : ℂ) • Q₁ x +
          (g₃ s : ℂ) • vacuumProj l2Basis x := by
    have hs0 : 0 ≤ s := hs.1
    have hst : s ≤ t := hs.2
    have hts0 : 0 ≤ t - s := sub_nonneg.2 hst
    have hLW : L (W s x) = Q₁ x - W s x := by
      change (Q₁ - 1) (W s x) = Q₁ x - W s x
      rw [sub_apply, one_apply_eq_self, hQ₁_W hs0 x]
    have hS_coe (r : ℝ) (y : TraceClassEnd l2Hilbert) :
        Sγ.realOperator (t - s) ((r : ℂ) • y) = (r : ℂ) • Sγ.realOperator (t - s) y := by
      rw [real_coe_smul_l2, real_coe_smul_l2, map_smul]
    rw [hLW, map_sub, hS_Q₁ hts0 x, hW_eval hs0 x, map_add, map_add, hS_coe, hS_coe, hS_coe,
      hS_S hs0 hst, hS_Q₁ hts0 x, hS_P hts0 x]
    have hsum_s : bcoef s = 1 - Real.exp (-s) - a s := by dsimp [bcoef]
    dsimp only [g₁, g₂, g₃]
    simp only [smul_add, smul_smul, ← Complex.ofReal_mul]
    rw [hsum_s]
    push_cast
    module
  rw [← intervalIntegral.integral_of_le ht]
  have hcongr := intervalIntegral.integral_congr (a := 0) (b := t) (μ := volume) fun s hs ↦
    hintegrand s (by rwa [Set.uIcc_of_le ht] at hs)
  rw [hcongr]
  have hg₁_cont : Continuous g₁ := (Real.continuous_exp.comp continuous_neg).neg
  have hg₂_cont : Continuous g₂ :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (continuous_const.sub ((continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const _))
  have hg₃_cont : Continuous g₃ := (Real.continuous_exp.comp continuous_neg).sub hg₂_cont
  have h1_int : IntervalIntegrable (fun s ↦ (g₁ s : ℂ) • Sγ.realOperator t x) volume 0 t :=
    ((Complex.continuous_ofReal.comp hg₁_cont).smul continuous_const).intervalIntegrable 0 t
  have h2_int : IntervalIntegrable (fun s ↦ (g₂ s : ℂ) • Q₁ x) volume 0 t :=
    ((Complex.continuous_ofReal.comp hg₂_cont).smul continuous_const).intervalIntegrable 0 t
  have h3_int : IntervalIntegrable (fun s ↦ (g₃ s : ℂ) • vacuumProj l2Basis x) volume 0 t :=
    ((Complex.continuous_ofReal.comp hg₃_cont).smul continuous_const).intervalIntegrable 0 t
  rw [intervalIntegral.integral_add (h1_int.add h2_int) h3_int,
    intervalIntegral.integral_add h1_int h2_int]
  have h1_eval : ∫ s in (0 : ℝ)..t, (g₁ s : ℂ) • Sγ.realOperator t x =
      ((Real.exp (-t) - 1 : ℝ) : ℂ) • Sγ.realOperator t x := by
    have hsc : ∫ s in (0 : ℝ)..t, g₁ s = Real.exp (-t) - 1 := by
      have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (g₁ s) s := by
        simpa [g₁] using (hasDerivAt_neg s).exp
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
        (hg₁_cont.intervalIntegrable 0 t)
    have hsm := intervalIntegral.integral_smul_const (μ := volume) (f := fun s ↦ (g₁ s : ℂ))
      (Sγ.realOperator t x) (a := 0) (b := t)
    rw [hsm, intervalIntegral.integral_ofReal, hsc]
  have hg₂_eq : ∫ s in (0 : ℝ)..t, g₂ s = a t := by
    let G : ℝ → ℝ := fun u ↦
      Real.exp (-2 * (γ : ℝ) * t) * ((Real.exp (2 * (γ : ℝ) * u) - Real.exp (-u)) /
        (1 + 2 * (γ : ℝ)))
    have hd (s : ℝ) : HasDerivAt G (g₂ s) s := by
      have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (2 * (γ : ℝ) * u))
          ((2 * (γ : ℝ)) * Real.exp (2 * (γ : ℝ) * s)) s := by
        have h := ((hasDerivAt_id' s).const_mul (2 * (γ : ℝ))).exp
        convert h using 1; ring
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-s)) s := by
        have h := (hasDerivAt_neg s).exp
        convert h using 1; ring
      have h12 := ((h1.sub h2).div_const (1 + 2 * (γ : ℝ))).const_mul (Real.exp (-2 * (γ : ℝ) * t))
      refine h12.congr_deriv ?_
      have h1a : 1 - a s = (2 * (γ : ℝ) + Real.exp (-(1 + 2 * (γ : ℝ)) * s)) /
          (1 + 2 * (γ : ℝ)) := by
        dsimp [a]; field_simp [hden.ne']; ring
      dsimp [g₂]; rw [h1a]
      have hexp1 : Real.exp (-2 * (γ : ℝ) * (t - s)) =
          Real.exp (-2 * (γ : ℝ) * t) * Real.exp (2 * (γ : ℝ) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (2 * (γ : ℝ) * s) * Real.exp (-(1 + 2 * (γ : ℝ)) * s) =
          Real.exp (-s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp1]
      calc Real.exp (-2 * (γ : ℝ) * t) * ((2 * (γ : ℝ) * Real.exp (2 * (γ : ℝ) * s) -
              -Real.exp (-s)) / (1 + 2 * (γ : ℝ)))
          = Real.exp (-2 * (γ : ℝ) * t) * ((2 * (γ : ℝ) * Real.exp (2 * (γ : ℝ) * s) +
              Real.exp (2 * (γ : ℝ) * s) * Real.exp (-(1 + 2 * (γ : ℝ)) * s)) /
              (1 + 2 * (γ : ℝ))) := by rw [hexp2, sub_neg_eq_add]
        _ = Real.exp (-2 * (γ : ℝ) * t) * Real.exp (2 * (γ : ℝ) * s) *
              ((2 * (γ : ℝ) + Real.exp (-(1 + 2 * (γ : ℝ)) * s)) / (1 + 2 * (γ : ℝ))) := by ring
    have hG0 : G 0 = 0 := by simp [G]
    have hGt : G t = a t := by
      dsimp [G, a]
      have hexp3 : Real.exp (-2 * (γ : ℝ) * t) * Real.exp (2 * (γ : ℝ) * t) = 1 := by
        rw [← Real.exp_add]
        have hzero : -2 * (γ : ℝ) * t + 2 * (γ : ℝ) * t = 0 := by ring
        rw [hzero, Real.exp_zero]
      have hexp4 : Real.exp (-2 * (γ : ℝ) * t) * Real.exp (-t) =
          Real.exp (-(1 + 2 * (γ : ℝ)) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-2 * (γ : ℝ) * t) *
            ((Real.exp (2 * (γ : ℝ) * t) - Real.exp (-t)) / (1 + 2 * (γ : ℝ)))
          = (Real.exp (-2 * (γ : ℝ) * t) * Real.exp (2 * (γ : ℝ) * t) -
              Real.exp (-2 * (γ : ℝ) * t) * Real.exp (-t)) / (1 + 2 * (γ : ℝ)) := by ring
        _ = (1 - Real.exp (-(1 + 2 * (γ : ℝ)) * t)) / (1 + 2 * (γ : ℝ)) := by
            rw [hexp3, hexp4]
    calc ∫ s in (0 : ℝ)..t, g₂ s = G t - G 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
            (hg₂_cont.intervalIntegrable 0 t)
      _ = a t := by rw [hGt, hG0, sub_zero]
  have h2_eval : ∫ s in (0 : ℝ)..t, (g₂ s : ℂ) • Q₁ x = (a t : ℂ) • Q₁ x := by
    have hsm := intervalIntegral.integral_smul_const (μ := volume) (f := fun s ↦ (g₂ s : ℂ))
      (Q₁ x) (a := 0) (b := t)
    rw [hsm, intervalIntegral.integral_ofReal, hg₂_eq]
  have h3_eval : ∫ s in (0 : ℝ)..t, (g₃ s : ℂ) • vacuumProj l2Basis x =
      (bcoef t : ℂ) • vacuumProj l2Basis x := by
    have hsc : ∫ s in (0 : ℝ)..t, g₃ s = bcoef t := by
      have hexp_ib : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-s)) volume 0 t :=
        (Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 t
      have hexp_int : ∫ s in (0 : ℝ)..t, Real.exp (-s) = 1 - Real.exp (-t) := by
        have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ -Real.exp (-u)) (Real.exp (-s)) s := by
          have h := ((hasDerivAt_neg s).exp).neg
          convert h using 1; ring
        have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s) hexp_ib
        simp only [neg_zero, Real.exp_zero] at hint
        linarith
      dsimp only [g₃]
      rw [intervalIntegral.integral_sub hexp_ib (hg₂_cont.intervalIntegrable 0 t),
        hexp_int, hg₂_eq]
    have hsm := intervalIntegral.integral_smul_const (μ := volume) (f := fun s ↦ (g₃ s : ℂ))
      (vacuumProj l2Basis x) (a := 0) (b := t)
    rw [hsm, intervalIntegral.integral_ofReal, hsc]
  rw [h1_eval, h2_eval, h3_eval, hW_eval ht x]
  have heq_S : Sγ.realOperator t x + ((Real.exp (-t) - 1 : ℝ) : ℂ) • Sγ.realOperator t x =
      (Real.exp (-t) : ℂ) • Sγ.realOperator t x := by
    have := add_smul (1 : ℂ) ((Real.exp (-t) - 1 : ℝ) : ℂ) (Sγ.realOperator t x)
    push_cast at this ⊢
    rw [one_smul] at this
    rw [← this]
    congr 1; ring
  rw [← add_assoc, ← add_assoc, heq_S, add_assoc]

private lemma witness_picard_cptp (γ : ℝ≥0) {t : ℝ} (ht : 0 ≤ t) :
    let σ₁ : TraceClassEnd l2Hilbert :=
      traceClassRankOne (l2Basis 1) (l2Basis 1)
    let Q₁ : TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert :=
      (TauCeti.traceClassTraceCLM ℂ l2Hilbert).smulRight σ₁
    let L : TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert := Q₁ - 1
    IsTraceClassCPTP
      (dampedEvolution (attenuatorSemigroup l2Basis)
        (isComplexLinear_attenuatorSemigroup l2Basis) L (γ : ℝ) t) := by
  intro σ₁ Q₁ L
  let a : ℝ → ℝ := fun u ↦ (1 - Real.exp (-(1 + 2 * (γ : ℝ)) * u)) / (1 + 2 * (γ : ℝ))
  let bcoef : ℝ → ℝ := fun u ↦ (1 - Real.exp (-u)) - a u
  let Sγ : ContractionSemigroup (TraceClassEnd l2Hilbert) :=
    (attenuatorSemigroup l2Basis).rescale γ
  let hSγ := isComplexLinear_contractionRescale (isComplexLinear_attenuatorSemigroup l2Basis) γ
  let W : ℝ → TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert :=
    fun u ↦ Real.exp (-u) • Sγ.complexLinearOperator hSγ u.toNNReal +
      a u • Q₁ + bcoef u • vacuumProj l2Basis
  have hW_cptp (u : ℝ) (hu : 0 ≤ u) : IsTraceClassCPTP (W u) := by
    let w : Fin 3 → ℝ := ![Real.exp (-u), a u, bcoef u]
    let Φ : Fin 3 → TraceClassEnd l2Hilbert →L[ℂ] TraceClassEnd l2Hilbert :=
      ![Sγ.complexLinearOperator hSγ u.toNNReal, Q₁, vacuumProj l2Basis]
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
      intro i _; fin_cases i
      · exact (Real.exp_pos (-u)).le
      · exact witness_a_nonneg γ hu
      · exact witness_bcoef_nonneg γ hu
    have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
      simp only [Fin.sum_univ_three, w, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]
      dsimp [bcoef]; ring
    have hΦ : ∀ i ∈ (Finset.univ : Finset (Fin 3)), IsTraceClassCPTP (Φ i) := by
      have hS_cptp : IsTraceClassCPTP (Sγ.complexLinearOperator hSγ u.toNNReal) := by
        have hS_eq : Sγ.complexLinearOperator hSγ u.toNNReal =
            (attenuatorSemigroup l2Basis).complexLinearOperator
              (isComplexLinear_attenuatorSemigroup l2Basis) (γ * u.toNNReal) := by
          ext y : 1
          rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
            StronglyContinuousSemigroup.complexLinearOperator_apply]
          dsimp only [Sγ]
          rw [ContractionSemigroup.rescale_toStronglyContinuousSemigroup,
            StronglyContinuousSemigroup.rescale_apply]
        rw [hS_eq]
        exact isTraceClassCPTP_attenuatorSemigroup l2Basis _
      intro i _; fin_cases i
      · simpa [Φ] using hS_cptp
      · simpa [Φ] using isTraceClassCPTP_Q1
      · simpa [Φ] using isTraceClassCPTP_vacuumProj l2Basis
    have heq : W u = ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i • Φ i := by
      simp only [Fin.sum_univ_three, w, Φ, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, W, add_assoc]
    rw [heq]
    exact isTraceClassCPTP_sum_smul Finset.univ hw0 hw1 hΦ
  have hT_eq : dampedEvolution (attenuatorSemigroup l2Basis)
      (isComplexLinear_attenuatorSemigroup l2Basis) L (γ : ℝ) t = W t := by
    ext x : 1
    let T : StronglyContinuousSemigroup (TraceClassEnd l2Hilbert) :=
      dampedSemigroup (attenuatorSemigroup l2Basis)
        (isComplexLinear_attenuatorSemigroup l2Basis) L γ
    have hgen : T.generator =
        ((L.restrictScalars ℝ : TraceClassEnd l2Hilbert →L[ℝ]
          TraceClassEnd l2Hilbert) :
          TraceClassEnd l2Hilbert →ₗ[ℝ] TraceClassEnd l2Hilbert) +ᵥ
          Sγ.generator := by
      dsimp [T, Sγ]
      rw [dampedSemigroup_def]
      exact perturbedSemigroup_generator_eq_vadd _ _ _
    let D : ℝ → TraceClassEnd l2Hilbert := fun u ↦ T.realOperator u x - W u x
    have hD_cont : ContinuousOn D (Set.Ici 0) := by
      have hW_cont : ContinuousOn (fun u ↦ W u x) (Set.Ici 0) := by
        have hS_cont : ContinuousOn
            (fun u : ℝ ↦ (Real.exp (-u) : ℂ) • Sγ.realOperator u x) (Set.Ici 0) :=
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp continuous_neg)).continuousOn.smul
            (Sγ.realOperator_continuousOn_Ici x)
        have hW_eq_Ici : Set.EqOn (fun u ↦ W u x) (fun u ↦
            (Real.exp (-u) : ℂ) • Sγ.realOperator u x + (a u : ℂ) • Q₁ x +
              (bcoef u : ℂ) • vacuumProj l2Basis x) (Set.Ici 0) := fun u _hu ↦ by
          dsimp only [W]
          rw [_root_.add_apply, _root_.add_apply, clm_real_smul_apply_l2, clm_real_smul_apply_l2,
            clm_real_smul_apply_l2]
          rw [StronglyContinuousSemigroup.complexLinearOperator_apply,
            StronglyContinuousSemigroup.realOperator_def]
        have ha_cont : Continuous a := (continuous_const.sub
          (Real.continuous_exp.comp (continuous_const.mul continuous_id))).div_const _
        have hb_cont : Continuous bcoef :=
          (continuous_const.sub (Real.continuous_exp.comp continuous_neg)).sub ha_cont
        exact (hS_cont.add ((Complex.continuous_ofReal.comp ha_cont).continuousOn.smul
          continuousOn_const) |>.add ((Complex.continuous_ofReal.comp hb_cont).continuousOn.smul
          continuousOn_const)).congr hW_eq_Ici
      exact (T.realOperator_continuousOn_Ici x).sub hW_cont
    have hD_int_eq {u : ℝ} (hu : 0 ≤ u) :
        D u = ∫ s in Set.Ioc 0 u, Sγ.realOperator (u - s) (L (D s)) := by
      have hT_du :=
        StronglyContinuousSemigroup.realOperator_eq_duhamel_of_generator_eq_vadd hgen x hu
      rw [Sγ.toStronglyContinuousSemigroup.duhamel_apply] at hT_du
      have hW_du := witness_duhamel_W_eq γ hu x
      have hT_int : IntegrableOn (fun s ↦ Sγ.realOperator (u - s) (L (T.realOperator s x)))
          (Set.Ioc 0 u) volume :=
        ((continuous_contraction_realOperator_uncurry Sγ).comp_continuousOn
          ((continuousOn_const.sub continuousOn_id).prodMk
            ((L.restrictScalars ℝ).continuous.comp_continuousOn
              ((T.realOperator_continuousOn_Ici x).mono
                Set.Icc_subset_Ici_self)))).integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
      have hW_cont_u : ContinuousOn (fun s ↦ W s x) (Set.Ici 0) :=
        (T.realOperator_continuousOn_Ici x).sub hD_cont |>.congr fun s _ ↦ by dsimp [D]; abel
      have hW_int : IntegrableOn (fun s ↦ Sγ.realOperator (u - s) (L (W s x)))
          (Set.Ioc 0 u) volume :=
        ((continuous_contraction_realOperator_uncurry Sγ).comp_continuousOn
          ((continuousOn_const.sub continuousOn_id).prodMk
            ((L.restrictScalars ℝ).continuous.comp_continuousOn
              (hW_cont_u.mono Set.Icc_subset_Ici_self)))).integrableOn_compact
          isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
      dsimp only [D]
      rw [hT_du, hW_du]
      have hsub :
          (Sγ.realOperator u x +
              ∫ s in Set.Ioc 0 u,
                Sγ.realOperator (u - s) ((L.restrictScalars ℝ) (T.realOperator s x))) -
            (Sγ.realOperator u x +
              ∫ s in Set.Ioc 0 u, Sγ.realOperator (u - s) (L (W s x))) =
            (∫ s in Set.Ioc 0 u, Sγ.realOperator (u - s) (L (T.realOperator s x))) -
              (∫ s in Set.Ioc 0 u, Sγ.realOperator (u - s) (L (W s x))) := by
        change (Sγ.realOperator u x +
            ∫ s in Set.Ioc 0 u, Sγ.realOperator (u - s) (L (T.realOperator s x))) -
            (Sγ.realOperator u x +
              ∫ s in Set.Ioc 0 u, Sγ.realOperator (u - s) (L (W s x))) = _
        abel
      change (Sγ.realOperator u x +
          ∫ s in Set.Ioc 0 u,
            Sγ.realOperator (u - s) ((L.restrictScalars ℝ) (T.realOperator s x))) -
          (Sγ.realOperator u x +
            ∫ s in Set.Ioc 0 u, Sγ.realOperator (u - s) (L (W s x))) = _
      rw [hsub, ← MeasureTheory.integral_sub hT_int hW_int]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [← map_sub, ← map_sub]
    obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
      (hD_cont.mono Set.Icc_subset_Ici_self)
    let M : ℝ := max M₀ 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hD_bound : ∀ k : ℕ, ∀ u ∈ Set.Icc (0 : ℝ) t,
        ‖D u‖ ≤ M * (‖L‖ * u) ^ k / (k.factorial : ℝ) := by
      intro k
      induction k with
      | zero =>
          intro u hu
          rw [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
          exact (hM₀ u hu).trans (le_max_left M₀ 0)
      | succ k ih =>
          intro u hu
          have hu0 : 0 ≤ u := hu.1
          have hIoc_sub : Set.Ioc 0 u ⊆ Set.Icc 0 t := fun s hs ↦ ⟨hs.1.le, hs.2.trans hu.2⟩
          have hcont_pow : Continuous (fun s : ℝ ↦ M * ‖L‖ ^ (k + 1) / (k.factorial : ℝ) * s ^ k) :=
            continuous_const.mul (continuous_pow k)
          have hpow_int : IntegrableOn
              (fun s : ℝ ↦ M * ‖L‖ ^ (k + 1) / (k.factorial : ℝ) * s ^ k)
              (Set.Ioc 0 u) volume :=
            (hcont_pow.continuousOn.integrableOn_compact isCompact_Icc).mono_set
              Set.Ioc_subset_Icc_self
          have hLD_int : IntegrableOn (fun s ↦ Sγ.realOperator (u - s) (L (D s)))
              (Set.Ioc 0 u) volume :=
            ((continuous_contraction_realOperator_uncurry Sγ).comp_continuousOn
              ((continuousOn_const.sub continuousOn_id).prodMk
                ((L.restrictScalars ℝ).continuous.comp_continuousOn
                  (hD_cont.mono Set.Icc_subset_Ici_self)))).integrableOn_compact
              isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self
          have hpt_le (s : ℝ) (hs : s ∈ Set.Ioc 0 u) :
              ‖Sγ.realOperator (u - s) (L (D s))‖ ≤
                M * ‖L‖ ^ (k + 1) / (k.factorial : ℝ) * s ^ k := by
            have hs_cc : s ∈ Set.Icc (0 : ℝ) t := hIoc_sub hs
            calc ‖Sγ.realOperator (u - s) (L (D s))‖
                ≤ 1 * ‖L (D s)‖ := ((Sγ.realOperator (u - s)).le_opNorm _).trans
                    (mul_le_mul_of_nonneg_right (Sγ.contracting_real _) (norm_nonneg _))
              _ ≤ ‖L‖ * ‖D s‖ := by rw [one_mul]; exact L.le_opNorm _
              _ ≤ ‖L‖ * (M * (‖L‖ * s) ^ k / (k.factorial : ℝ)) :=
                  mul_le_mul_of_nonneg_left (ih s hs_cc) (norm_nonneg L)
              _ = M * ‖L‖ ^ (k + 1) / (k.factorial : ℝ) * s ^ k := by
                  rw [mul_pow, pow_succ']; ring
          have hpow_eval : ∫ s in (0 : ℝ)..u, s ^ k = u ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
            have hd (s : ℝ) : HasDerivAt (fun v : ℝ ↦ v ^ (k + 1) / ((k + 1 : ℕ) : ℝ))
                (s ^ k) s := by
              have h := (hasDerivAt_pow (k + 1) s).div_const ((k + 1 : ℕ) : ℝ)
              convert h using 1
              have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
              push_cast; field_simp [hk1]
            exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd s)
              ((continuous_pow k).intervalIntegrable 0 u)).trans (by simp)
          calc ‖D u‖
              = ‖∫ s in Set.Ioc 0 u, Sγ.realOperator (u - s) (L (D s))‖ := by rw [hD_int_eq hu0]
            _ ≤ ∫ s in Set.Ioc 0 u, ‖Sγ.realOperator (u - s) (L (D s))‖ :=
                MeasureTheory.norm_integral_le_integral_norm _
            _ ≤ ∫ s in Set.Ioc 0 u, M * ‖L‖ ^ (k + 1) / (k.factorial : ℝ) * s ^ k :=
                MeasureTheory.setIntegral_mono_on hLD_int.norm hpow_int measurableSet_Ioc hpt_le
            _ = M * ‖L‖ ^ (k + 1) / (k.factorial : ℝ) * ∫ s in (0 : ℝ)..u, s ^ k := by
                rw [← intervalIntegral.integral_of_le hu0, intervalIntegral.integral_const_mul]
            _ = M * (‖L‖ * u) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
                rw [hpow_eval, Nat.factorial_succ, mul_pow]
                have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
                have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
                push_cast; field_simp
    have hD_tend : Tendsto (fun k : ℕ ↦ M * (‖L‖ * t) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
      have htend := (Real.summable_pow_div_factorial (‖L‖ * t)).tendsto_atTop_zero
      simpa only [mul_div_assoc, mul_zero] using htend.const_mul M
    have hDt_le : ‖D t‖ ≤ 0 :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hD_tend
        (Eventually.of_forall fun k ↦ hD_bound k t ⟨ht, le_rfl⟩)
    have hDt0 : D t = 0 := norm_le_zero_iff.1 hDt_le
    have hTeq : dampedEvolution (attenuatorSemigroup l2Basis)
        (isComplexLinear_attenuatorSemigroup l2Basis) L (γ : ℝ) t x = T.realOperator t x := by
      rw [dampedEvolution_apply_eq_realOperator, Real.toNNReal_coe]
    exact hTeq.trans (sub_eq_zero.1 hDt0)
  rw [hT_eq]
  exact hW_cptp t ht

/-- Intended-domain joint non-vacuity witness on `H₀ := lp (fun _ : ℕ ↦ ℂ) 2`: taking
`L = Tr(·) |1⟩⟨1| - id`, `ρ = |1⟩⟨1|` (coherent state at `α = 1`), `η = 1 / 2`, and `t = 1`, all
hypotheses of Proposition 5.6 and Remark 5.7 hold jointly (`L ≠ 0`,
`L(|0⟩⟨0|) = |1⟩⟨1| - |0⟩⟨0| ≠ 0` is self-adjoint and traceless, `exp(t (γ K_att + L))` is CPTP
for every `γ ≥ 0, t ≥ 0`, `ρ`, `L_pos`, and `L_neg` have finite particle number), together with
the simplified Zeno and strong damping limits and quantitative speed bounds. -/
theorem exists_attenuator_zeno_damping_witness :
    let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
    let b : HilbertBasis ℕ ℂ H₀ := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H₀)
    let σ₁ : TraceClassEnd H₀ := traceClassRankOne (b 1) (b 1)
    let Q₁ : TraceClassEnd H₀ →L[ℂ] TraceClassEnd H₀ :=
      (TauCeti.traceClassTraceCLM ℂ H₀).smulRight σ₁
    let L : TraceClassEnd H₀ →L[ℂ] TraceClassEnd H₀ := Q₁ - 1
    let ρ : TraceClassEnd H₀ := coherentState b 1
    let η : ℂ := 1 / 2
    let t : ℝ := 1
    L ≠ 0 ∧ L (vacuumState b) ≠ 0 ∧
      TauCeti.traceClassTraceCLM ℂ H₀ (L (vacuumState b)) = 0 ∧
      ‖η‖ < 1 ∧ 0 < t ∧ IsDensityState ρ ∧ particleNumber b ρ ≠ ⊤ ∧
      (∀ (γ : ℝ≥0) (s : ℝ), 0 ≤ s →
        IsTraceClassCPTP
          (dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
            L (γ : ℝ) s)) ∧
      (IsTraceClassPositive σ₁ ∧ IsTraceClassPositive (vacuumState b) ∧
        L (vacuumState b) = σ₁ - vacuumState b ∧
        ‖σ₁‖ + ‖vacuumState b‖ = ‖L (vacuumState b)‖ ∧
        particleNumber b σ₁ ≠ ⊤ ∧ particleNumber b (vacuumState b) ≠ ⊤) ∧
      Tendsto (fun n : ℕ ↦ zenoProd (attenuatorChannel b η) L t n ρ) atTop (𝓝 (vacuumState b)) ∧
      Tendsto
        (fun γ : ℝ ↦
          dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b) L γ t ρ)
        atTop (𝓝 (vacuumState b)) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
        ‖zenoProd (attenuatorChannel b η) L t n ρ - vacuumState b‖ ≤
          (C * Real.log (n : ℝ) / (n : ℝ)) *
            ((particleNumberPlusOne b ρ).toReal +
              ((particleNumberPlusOne b σ₁).toReal +
                (particleNumberPlusOne b (vacuumState b)).toReal) / ‖L‖)) ∧
      (∃ C : ℝ, 1 ≤ C ∧ ∀ γ : ℝ, 2 ≤ γ →
        ‖dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b) L γ t ρ -
            vacuumState b‖ ≤
          (C * Real.log γ / γ) *
            ((particleNumberPlusOne b ρ).toReal +
              ((particleNumberPlusOne b σ₁).toReal +
                (particleNumberPlusOne b (vacuumState b)).toReal) / ‖L‖)) := by
  intro H₀ b σ₁ Q₁ L ρ η t
  have hL_vac : L (vacuumState b) = σ₁ - vacuumState b := by
    change (Q₁ - 1) (vacuumState b) = σ₁ - vacuumState b
    rw [sub_apply, one_apply_eq_self]
    change TauCeti.traceClassTraceCLM ℂ H₀ (vacuumState b) • σ₁ - vacuumState b = _
    rw [traceClassTraceCLM_vacuumState, one_smul]
  have hσ₁_pos : IsTraceClassPositive σ₁ :=
    isTraceClassPositive_traceClassRankOne_self (b 1)
  have hvac_pos : IsTraceClassPositive (vacuumState b) :=
    (isDensityState_iff.1 (isDensityState_vacuumState b)).1
  have hnorm_diff : ‖σ₁ - vacuumState b‖ = 2 := by
    rw [vacuumState_def, norm_traceClassRankOne_self_sub_self (b.orthonormal.1 1)
      (b.orthonormal.1 0), b.orthonormal.2 (by decide : (0 : ℕ) ≠ 1)]
    norm_num
  have hL_vac_ne : L (vacuumState b) ≠ 0 := by
    rw [hL_vac]; intro h0; rw [h0, norm_zero] at hnorm_diff; norm_num at hnorm_diff
  have hL_ne : L ≠ 0 := fun h0 ↦ hL_vac_ne (by rw [h0, _root_.zero_apply])
  have htr_vac : TauCeti.traceClassTraceCLM ℂ H₀ (L (vacuumState b)) = 0 := by
    rw [hL_vac, map_sub, traceClassTraceCLM_vacuumState,
      traceClassTraceCLM_traceClassRankOne, inner_self_eq_norm_sq_to_K,
      b.orthonormal.1 1]
    norm_num
  have hη : ‖η‖ < 1 := by norm_num [η]
  have ht : (0 : ℝ) < t := by norm_num [t]
  have hρ : IsDensityState ρ := isDensityState_coherentState b 1
  have hfρ : particleNumber b ρ ≠ ⊤ := by
    dsimp only [ρ]; rw [particleNumber_coherentState b 1]; simp
  have hcptp : ∀ (γ : ℝ≥0) (s : ℝ), 0 ≤ s →
      IsTraceClassCPTP
        (dampedEvolution (attenuatorSemigroup b) (isComplexLinear_attenuatorSemigroup b)
          L (γ : ℝ) s) :=
    fun γ s hs ↦ witness_picard_cptp γ hs
  have hnorm_sum : ‖σ₁‖ + ‖vacuumState b‖ = ‖L (vacuumState b)‖ := by
    rw [hL_vac, hnorm_diff, norm_traceClassRankOne, b.orthonormal.1 1, norm_vacuumState]
    norm_num
  have hfσ₁ : particleNumber b σ₁ ≠ ⊤ := by
    rw [particleNumber_def]
    have hsum : (∑' n : ℕ, (n : ℝ≥0∞) *
        ENNReal.ofReal (⟪b n, σ₁.toContinuousLinearMap (b n)⟫_ℂ).re) = 1 := by
      have hterm (n : ℕ) : (n : ℝ≥0∞) *
          ENNReal.ofReal (⟪b n, σ₁.toContinuousLinearMap (b n)⟫_ℂ).re =
          if n = 1 then 1 else 0 := by
        simp only [σ₁, toContinuousLinearMap_traceClassRankOne, rankOne_apply,
          inner_smul_right]
        rcases eq_or_ne n 1 with rfl | hn1
        · simp [inner_self_eq_norm_sq_to_K, b.orthonormal.1]
        · simp [b.orthonormal.2 hn1, hn1]
      simp_rw [hterm]
      rw [tsum_ite_eq]
    rw [hsum]
    exact ENNReal.one_ne_top
  have hfvac : particleNumber b (vacuumState b) ≠ ⊤ := by
    rw [← coherentState_zero b, particleNumber_coherentState b 0]
    simp
  obtain ⟨Cz, hCz1, hbZ⟩ := norm_zenoProd_attenuatorChannel_density_le b L hL_ne 0 (hcptp 0) hη ht
  obtain ⟨Cd, hCd1, hbD⟩ :=
    norm_dampedEvolution_attenuatorSemigroup_density_le b L hL_ne 0 (hcptp 0) ht
  refine ⟨hL_ne, hL_vac_ne, htr_vac, hη, ht, hρ, hfρ, hcptp,
    ⟨hσ₁_pos, hvac_pos, hL_vac, hnorm_sum, hfσ₁, hfvac⟩,
    tendsto_zenoProd_attenuatorChannel_density b L 0 (hcptp 0) hη ht.le hρ,
    tendsto_dampedEvolution_attenuatorSemigroup_density b L 0 (hcptp 0) ht hρ,
    ⟨Cz, hCz1, fun n hn ↦ hbZ n hn ρ σ₁ (vacuumState b) hρ hfρ hσ₁_pos hvac_pos hL_vac hfσ₁ hfvac⟩,
    ⟨Cd, hCd1, fun γ hγ ↦ hbD γ hγ ρ σ₁ (vacuumState b) hρ hfρ hσ₁_pos hvac_pos hL_vac hfσ₁ hfvac⟩⟩

end JointWitness

end Papers.arxiv_2409_06469
