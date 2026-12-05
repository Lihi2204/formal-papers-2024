module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaemin Oh, Seung Yeon Cho, Seok-Bae Yun,
   Eunbyung Park, Youngjoon Hong, "Separable Physics-Informed Neural Networks for Solving the
   BGK Model of the Boltzmann Equation", arXiv:2403.06342, https://arxiv.org/abs/2403.06342,
   DOI: https://doi.org/10.1137/24m1668809. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06342.BGKModel
public import Papers.arxiv_2403_06342.SeparableApproximation
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Source Proof Errata and Sharp Repairs (`arXiv:2403.06342`)

Formalization, explicit counterexamples on genuine Theorem 2 carriers, and sharp repairs for the
three proof-level discrepancies in `main.tex` (`arXiv:2403.06342`,
standard Lean axioms):

1. **Erratum 1 (`main.tex:355`, weight exponent `1/2` vs `1`)**: Constructing
   `err1Omega ⊆ ℝ¹`, `err1VelSet = closedBall 0 2 ⊆ ℝ³`, `err1Target = 1_C`, and the zero-rank
   network `err1ZeroNet : SeparableANN (1 + 3) 0` satisfying all standing and local hypotheses of
   Theorem 2, we prove `erratum1_claimed_bound_counterexample` (showing the claimed factor
   `(1 + |C|²)^{1/2} m(C)^{1/2}` strictly fails) and prove the sharp repaired bound
   `erratum1_repaired_weight_bound` with factor `(1 + R²)¹ m(C)^{1/2}`.
2. **Erratum 2 (`main.tex:335`, discontinuous zero extension outside `C`)**:
   `erratum2_piecewise_extension_not_continuous_spinn` and `erratum2_const_ball_not_spinn` prove
   that extending a nonzero continuous SPINN by `0` outside a compact set `C` violates
   continuity across `∂C` (`frontier C`), hence cannot be realized by any `SeparableANN` with
   continuous activation. The continuity repair uses global un-truncated `Real.sigmoid`
   `SeparableANN` networks with exponential tails (`PhaseSpaceUAT.lean` and
   `Papers/arxiv_2403_06342.lean`).
3. **Erratum 3 (`main.tex:267` vs `main.tex:332`, unequal spatial/velocity dimensions)**:
   `erratum3_dim_mismatch_and_repair` records `(1 : ℕ) ≠ 3 ∧ (2 : ℕ) ≠ 3` and invokes the
   unequal-dimension theorem `spinn_universal_approx_L2_prod` for all `0 < d₁ + d₂` (hence all
   `d ∈ {1, 2, 3}` paired with `3`).
-/

public section

namespace Papers.arxiv_2403_06342

open MeasureTheory Metric NeuralNetwork
open scoped ENNReal

/-! ### 1. Erratum 1 (`main.tex:355`): Weight Exponent `1/2` vs `1` -/

section Erratum1

/-- Compact spatial interval `[0, 1]` embedded in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def err1Omega : Set (EuclideanSpace ℝ (Fin 1)) :=
  (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc 0 1

lemma err1Omega_def :
    err1Omega = (fun t : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ t)) '' Set.Icc 0 1 := by rfl

/-- Compact velocity ball `closedBall 0 2 ⊆ EuclideanSpace ℝ (Fin 3)` (`|C| = 2`). -/
noncomputable def err1VelSet : Set (EuclideanSpace ℝ (Fin 3)) := closedBall 0 2

lemma err1VelSet_def : err1VelSet = closedBall (0 : EuclideanSpace ℝ (Fin 3)) 2 := by rfl

@[simp, grind =]
lemma mem_err1VelSet_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ err1VelSet ↔ ‖v‖ ≤ 2 := by
  rw [err1VelSet_def, mem_closedBall_zero_iff]

/-- Nonnegative indicator target `f(x, v) = 1_C(v)` on `EuclideanSpace ℝ (Fin 1) × ℝ³`. -/
noncomputable def err1Target (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) : ℝ :=
  let _ := Classical.propDecidable
  if p.2 ∈ err1VelSet then 1 else 0

lemma err1Target_def :
    err1Target = fun p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3) ↦
      let _ := Classical.propDecidable
      if p.2 ∈ err1VelSet then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
lemma err1Target_apply (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :
    err1Target p =
      let _ := Classical.propDecidable
      if p.2 ∈ err1VelSet then 1 else 0 := by rfl

/-- Rank-`0` separable network in dimension `1 + 3`, realizing the identically zero function. -/
noncomputable def err1ZeroNet : SeparableANN (1 + 3) 0 where
  body _ := ANN.single ⟨0, 0⟩
  body_inDim _ := ANN.inDim_single _
  body_outDim _ := ANN.outDim_single _

lemma err1ZeroNet_def :
    err1ZeroNet = {
      body := fun _ ↦ ANN.single ⟨0, 0⟩
      body_inDim := fun _ ↦ ANN.inDim_single _
      body_outDim := fun _ ↦ ANN.outDim_single _ } := by rfl

@[simp, grind =]
lemma spinnProdEval_err1ZeroNet (a : ℝ → ℝ) :
    spinnProdEval a err1ZeroNet = 0 := by
  ext p
  simp [spinnProdEval_apply, SeparableANN.evalEuclid_apply, SeparableANN.eval_zero_rank]

private lemma norm_fin_one_eq_abs (y : EuclideanSpace ℝ (Fin 1)) : ‖y‖ = |y 0| := by
  rw [EuclideanSpace.norm_eq, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma err1Omega_eq_closedBall :
    err1Omega = closedBall (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ))) (1 / 2) := by
  ext x
  rw [err1Omega_def, mem_closedBall_iff_norm, norm_fin_one_eq_abs]
  simp only [PiLp.sub_apply]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [abs_le]
    constructor <;> linarith
  · intro hx
    rw [abs_le] at hx
    refine ⟨x 0, ⟨by linarith, by linarith⟩, ?_⟩
    ext i
    simp [Fin.eq_zero i]

/-- `err1Omega` is compact. -/
theorem err1Omega_isCompact : IsCompact err1Omega := by
  rw [err1Omega_eq_closedBall]
  exact isCompact_closedBall _ _

/-- `err1Omega` has unit 1D Lebesgue volume. -/
theorem err1Omega_volume : volume err1Omega = 1 := by
  rw [err1Omega_eq_closedBall, EuclideanSpace.volume_closedBall]
  simp only [Fintype.card_fin, Nat.cast_one, pow_one]
  have hg : Real.Gamma (1 / 2 + 1 : ℝ) = (1 / 2 : ℝ) * √Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hg, show √Real.pi / ((1 / 2 : ℝ) * √Real.pi) = 2 by
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]]
  rw [← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- `err1VelSet` is compact. -/
theorem err1VelSet_isCompact : IsCompact err1VelSet := by
  rw [err1VelSet_def]
  exact isCompact_closedBall 0 2

/-- `err1Target` is everywhere nonnegative. -/
theorem err1Target_nonneg (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) :
    0 ≤ err1Target p := by
  rw [err1Target_apply]
  split_ifs <;> norm_num

/-- `err1Target` belongs to `L²(err1Omega × ℝ³)`. -/
theorem err1Target_memLp :
    MemLp err1Target 2 (volume.restrict (err1Omega ×ˢ Set.univ)) := by
  have hK : IsCompact (err1Omega ×ˢ err1VelSet) := err1Omega_isCompact.prod err1VelSet_isCompact
  have hK_meas : MeasurableSet (err1Omega ×ˢ err1VelSet) := hK.isClosed.measurableSet
  have hO_meas : MeasurableSet (err1Omega ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))) :=
    err1Omega_isCompact.isClosed.measurableSet.prod MeasurableSet.univ
  have hind : MemLp ((err1Omega ×ˢ err1VelSet).indicator fun _ ↦ (1 : ℝ)) 2 volume :=
    memLp_indicator_const 2 hK_meas.nullMeasurableSet 1 (Or.inr hK.measure_lt_top.ne)
  have heq : (err1Omega ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 3)))).indicator err1Target =
      (err1Omega ×ˢ err1VelSet).indicator fun _ ↦ (1 : ℝ) := by
    ext p
    by_cases hp1 : p.1 ∈ err1Omega <;> by_cases hp2 : p.2 ∈ err1VelSet <;>
      simp [Set.indicator, err1Target_apply, hp1, hp2]
  rw [← memLp_indicator_iff_restrict hO_meas.nullMeasurableSet, heq]
  exact hind

private lemma err1Target_mul_bgkWeight_eq (x : EuclideanSpace ℝ (Fin 1)) :
    (fun v ↦ err1Target (x, v) * bgkWeight v) = err1VelSet.indicator bgkWeight := by
  ext v
  by_cases hv : v ∈ err1VelSet <;> simp [err1Target_apply, hv]

/-- For every `x`, `v ↦ err1Target (x, v) * bgkWeight v` is integrable on `ℝ³`. -/
theorem err1Target_weighted_integrable (x : EuclideanSpace ℝ (Fin 1)) :
    Integrable (fun v ↦ err1Target (x, v) * bgkWeight v) volume := by
  rw [err1Target_mul_bgkWeight_eq]
  have hintOn : IntegrableOn bgkWeight err1VelSet volume :=
    continuous_bgkWeight.continuousOn.integrableOn_compact err1VelSet_isCompact
  exact (integrable_indicator_iff err1VelSet_isCompact.isClosed.measurableSet).mpr hintOn

/-- The weighted velocity moment `x ↦ ∫ v, err1Target (x, v) * bgkWeight v` is in
`L²(err1Omega)`. -/
theorem err1Target_moment_memLp :
    MemLp (fun x ↦ ∫ v, err1Target (x, v) * bgkWeight v) 2 (volume.restrict err1Omega) := by
  have hconst : (fun x ↦ ∫ v, err1Target (x, v) * bgkWeight v) =
      fun _ ↦ ∫ v in err1VelSet, bgkWeight v := by
    ext x
    rw [err1Target_mul_bgkWeight_eq,
      integral_indicator err1VelSet_isCompact.isClosed.measurableSet]
  rw [hconst]
  have : IsFiniteMeasure (volume.restrict err1Omega) :=
    ⟨by simpa using err1Omega_isCompact.measure_lt_top⟩
  exact memLp_const _

private lemma volume_err1VelSet_toReal : (volume err1VelSet).toReal = 32 * Real.pi / 3 := by
  rw [err1VelSet_def, EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma volume_annulus_toReal :
    (volume (err1VelSet \ closedBall 0 (3 / 2 : ℝ))).toReal = 37 * Real.pi / 6 := by
  let B := closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2)
  have hsub : B ⊆ err1VelSet := fun v hv ↦ by
    rw [mem_err1VelSet_iff]; rw [mem_closedBall_zero_iff] at hv; linarith
  have hB_ne : volume B ≠ ⊤ := (isCompact_closedBall 0 (3 / 2)).measure_lt_top.ne
  rw [measure_sdiff hsub (measurableSet_closedBall.nullMeasurableSet) hB_ne,
    ENNReal.toReal_sub_of_le (measure_mono hsub) err1VelSet_isCompact.measure_lt_top.ne,
    volume_err1VelSet_toReal]
  have hB_real : (volume B).toReal = 9 * Real.pi / 2 := by
    rw [show B = closedBall (0 : EuclideanSpace ℝ (Fin 3)) (3 / 2) from rfl,
      EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hB_real]; ring

/-- **Erratum 1 Counterexample (`main.tex:355`)**: On genuine phase-space objects (`err1Omega`,
`err1VelSet = closedBall 0 2`, `err1Target = 1_C`, `err1ZeroNet`), the claimed bound with
exponent `1/2` on `1 + |C|²` strictly fails (`LHS < RHS`). -/
theorem erratum1_claimed_bound_counterexample :
    Real.sqrt (∫ p in err1Omega ×ˢ err1VelSet,
        (err1Target p - spinnProdEval Real.sigmoid err1ZeroNet p) ^ 2) *
        Real.sqrt (1 + (2 : ℝ) ^ 2) * Real.sqrt (volume err1VelSet).toReal <
      Real.sqrt (∫ x in err1Omega,
        (∫ v in err1VelSet,
          (err1Target (x, v) - spinnProdEval Real.sigmoid err1ZeroNet (x, v)) ^ 2) *
        (∫ v in err1VelSet, bgkWeight v ^ 2)) := by
  have hmC_pos : 0 < (volume err1VelSet).toReal := by
    rw [volume_err1VelSet_toReal]
    exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by norm_num)
  have hprod_eq : (∫ p in err1Omega ×ˢ err1VelSet,
      (err1Target p - spinnProdEval Real.sigmoid err1ZeroNet p) ^ 2) =
      (volume err1VelSet).toReal := by
    have hae : ∀ᵐ p ∂(volume.restrict (err1Omega ×ˢ err1VelSet)),
        (err1Target p - spinnProdEval Real.sigmoid err1ZeroNet p) ^ 2 = (1 : ℝ) := by
      filter_upwards [ae_restrict_mem
        (err1Omega_isCompact.isClosed.measurableSet.prod
          err1VelSet_isCompact.isClosed.measurableSet)] with p hp
      simp [err1Target_apply, hp.2]
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, err1Omega_volume, one_mul]
  have hrhs_eq : (∫ x in err1Omega,
      (∫ v in err1VelSet,
        (err1Target (x, v) - spinnProdEval Real.sigmoid err1ZeroNet (x, v)) ^ 2) *
      (∫ v in err1VelSet, bgkWeight v ^ 2)) =
      (volume err1VelSet).toReal * ∫ v in err1VelSet, bgkWeight v ^ 2 := by
    have hcon : (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (∫ v in err1VelSet,
          (err1Target (x, v) - spinnProdEval Real.sigmoid err1ZeroNet (x, v)) ^ 2) *
        (∫ v in err1VelSet, bgkWeight v ^ 2)) =
        fun _ ↦ (volume err1VelSet).toReal * ∫ v in err1VelSet, bgkWeight v ^ 2 := by
      ext x
      have hae : ∀ᵐ v ∂(volume.restrict err1VelSet),
          (err1Target (x, v) - spinnProdEval Real.sigmoid err1ZeroNet (x, v)) ^ 2 = (1 : ℝ) := by
        filter_upwards [ae_restrict_mem err1VelSet_isCompact.isClosed.measurableSet] with v hv
        simp [err1Target_apply, hv]
      rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
    rw [hcon, setIntegral_const, smul_eq_mul, measureReal_def, err1Omega_volume,
      ENNReal.toReal_one, one_mul]
  let A : Set (EuclideanSpace ℝ (Fin 3)) := err1VelSet \ closedBall 0 (3 / 2 : ℝ)
  have hA_sub : A ⊆ err1VelSet := Set.sdiff_subset
  have hA_meas : MeasurableSet A :=
    err1VelSet_isCompact.isClosed.measurableSet.diff measurableSet_closedBall
  have hbgk_int : IntegrableOn (fun v ↦ bgkWeight v ^ 2) err1VelSet volume :=
    (continuous_bgkWeight.pow 2).continuousOn.integrableOn_compact err1VelSet_isCompact
  have hAnn_lb : (6253 / 1024 : ℝ) * (volume err1VelSet).toReal ≤
      ∫ v in err1VelSet, bgkWeight v ^ 2 := by
    have h1 : (169 / 16 : ℝ) * (volume A).toReal ≤ ∫ v in A, bgkWeight v ^ 2 := by
      rw [mul_comm, ← smul_eq_mul, ← measureReal_def, ← setIntegral_const]
      refine setIntegral_mono_on
        (integrableOn_const (C := (169 / 16 : ℝ))
          (hs := ((measure_mono hA_sub).trans_lt err1VelSet_isCompact.measure_lt_top).ne))
        (hbgk_int.mono_set hA_sub) hA_meas fun v hv ↦ ?_
      have hv_norm : (3 / 2 : ℝ) < ‖v‖ := by
        simpa [A, mem_closedBall_zero_iff] using hv.2
      have hbgk_lb : (13 / 4 : ℝ) ≤ bgkWeight v := by rw [bgkWeight_apply]; nlinarith
      nlinarith
    have h2 : ∫ v in A, bgkWeight v ^ 2 ≤ ∫ v in err1VelSet, bgkWeight v ^ 2 :=
      setIntegral_mono_set hbgk_int (Filter.Eventually.of_forall fun v ↦ sq_nonneg _)
        hA_sub.eventuallySubset
    have h3 : (6253 / 1024 : ℝ) * (volume err1VelSet).toReal =
        (169 / 16 : ℝ) * (volume A).toReal := by
      rw [volume_err1VelSet_toReal, volume_annulus_toReal]; ring
    linarith
  have hLHS : Real.sqrt (∫ p in err1Omega ×ˢ err1VelSet,
      (err1Target p - spinnProdEval Real.sigmoid err1ZeroNet p) ^ 2) *
      Real.sqrt (1 + (2 : ℝ) ^ 2) * Real.sqrt (volume err1VelSet).toReal =
      Real.sqrt (5 * (volume err1VelSet).toReal ^ 2) := by
    rw [hprod_eq, mul_assoc, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul hmC_pos.le]
    ring_nf
  rw [hLHS, hrhs_eq]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have h5 : (5 : ℝ) * (volume err1VelSet).toReal <
      (6253 / 1024 : ℝ) * (volume err1VelSet).toReal := by nlinarith [hmC_pos]
  nlinarith [hmC_pos]

private lemma sq_integral_le_measure_mul_integral_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : MemLp f 2 μ) :
    (∫ x, f x ∂μ) ^ 2 ≤ (μ Set.univ).toReal * ∫ x, f x ^ 2 ∂μ := by
  have h1 : MemLp (fun _ : α ↦ (1 : ℝ)) (ENNReal.ofReal 2) μ := by
    simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : α ↦ (1 : ℝ)) 2 μ)
  have hf' : MemLp f (ENNReal.ofReal 2) μ := by simpa using hf
  have hconj : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs := integral_mul_norm_le_Lp_mul_Lq hconj h1 hf'
  simp only [norm_one, Real.one_rpow, integral_const, smul_eq_mul, measureReal_def,
    Real.norm_eq_abs, one_div] at hcs
  have hsq_abs : (∫ x, |f x| ∂μ) ^ 2 ≤ ((μ Set.univ).toReal ^ (2 : ℝ)⁻¹ *
      (∫ x, |f x| ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (integral_nonneg fun _ ↦ abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using hcs) 2
  have hle : |∫ x, f x ∂μ| ≤ ∫ x, |f x| ∂μ := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  have hsq1 : (∫ x, f x ∂μ) ^ 2 ≤ (∫ x, |f x| ∂μ) ^ 2 := by
    rw [← sq_abs (∫ x, f x ∂μ)]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  have hrhs : ((μ Set.univ).toReal ^ (2 : ℝ)⁻¹ *
      (∫ x, |f x| ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹) ^ 2 = (μ Set.univ).toReal * ∫ x, f x ^ 2 ∂μ := by
    rw [mul_pow, ← Real.rpow_two ((μ Set.univ).toReal ^ (2 : ℝ)⁻¹),
      ← Real.rpow_two ((∫ x, |f x| ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹),
      ← Real.rpow_mul ENNReal.toReal_nonneg,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) 2)]
    norm_num
  exact hsq1.trans (hsq_abs.trans_eq hrhs)

/-- **Sharp Repaired Weight Bound (`main.tex:355`)**: for compact `Ω ⊆ ℝ^d` and `C ⊆ ℝ³` with
`∀ v ∈ C, ‖v‖ ≤ R`, and `g ∈ L²(Ω × C)`,
`‖∫_C g(·, v) φ(v) dv‖_{L²(Ω)} ≤ ‖g‖_{L²(Ω × C)} (1 + R²)¹ m(C)^{1/2}`. -/
theorem erratum1_repaired_weight_bound {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hΩ : IsCompact Ω) (hC : IsCompact C) {R : ℝ} (hR : ∀ v ∈ C, ‖v‖ ≤ R)
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω ×ˢ C))) :
    Real.sqrt (∫ x in Ω, (∫ v in C, g (x, v) * bgkWeight v) ^ 2) ≤
      Real.sqrt (∫ p in Ω ×ˢ C, (g p) ^ 2) * (1 + R ^ 2) * Real.sqrt (volume C).toReal := by
  let μΩ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Ω
  let μC : Measure (EuclideanSpace ℝ (Fin 3)) := volume.restrict C
  have : IsFiniteMeasure μΩ := ⟨by simpa [μΩ] using hΩ.measure_lt_top⟩
  have : IsFiniteMeasure μC := ⟨by simpa [μC] using hC.measure_lt_top⟩
  have hμP : volume.restrict (Ω ×ˢ C) = μΩ.prod μC := by
    rw [Measure.volume_eq_prod, Measure.prod_restrict]
  have hg_prod : MemLp g 2 (μΩ.prod μC) := hμP ▸ hg
  let gw : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun p ↦ g p * bgkWeight p.2
  have hbgk_bdd : ∀ v ∈ C, ‖bgkWeight v‖ ≤ 1 + R ^ 2 := fun v hv ↦ by
    rw [Real.norm_of_nonneg (bgkWeight_pos v).le, bgkWeight_apply]
    linarith [sq_le_sq' (by linarith [norm_nonneg v, hR v hv]) (hR v hv)]
  have hgw_ae_bdd : ∀ᵐ p ∂(μΩ.prod μC), ‖gw p‖ ≤ (1 + R ^ 2) * ‖g p‖ := by
    rw [← hμP]
    filter_upwards [ae_restrict_mem
      (hΩ.isClosed.measurableSet.prod hC.isClosed.measurableSet)] with p hp
    rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbgk_bdd p.2 hp.2) (norm_nonneg _)
  have hgw_meas : AEStronglyMeasurable gw (μΩ.prod μC) :=
    hg_prod.aestronglyMeasurable.mul
      (continuous_bgkWeight.comp continuous_snd).aestronglyMeasurable
  have hgw_mem : MemLp gw 2 (μΩ.prod μC) :=
    (hg_prod.const_mul (1 + R ^ 2)).of_le hgw_meas (by
      filter_upwards [hgw_ae_bdd] with p hp
      calc ‖gw p‖ ≤ (1 + R ^ 2) * ‖g p‖ := hp
        _ = ‖(1 + R ^ 2) * g p‖ := by
            rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 + R ^ 2)])
  have hgw_int : Integrable gw (μΩ.prod μC) := hgw_mem.integrable one_le_two
  have hgw_sq_int : Integrable (fun p ↦ gw p ^ 2) (μΩ.prod μC) := by
    simpa [Real.norm_eq_abs, sq_abs] using hgw_mem.integrable_sq
  have hgw_prod_sq : Integrable (fun x ↦ ∫ v in C, gw (x, v) ^ 2) μΩ :=
    hgw_sq_int.integral_prod_left
  have hslice_ae : ∀ᵐ x ∂μΩ, MemLp (fun v ↦ gw (x, v)) 2 μC := by
    filter_upwards [hgw_sq_int.prod_right_ae, hgw_int.aestronglyMeasurable.prodMk_left]
      with x hx hx_meas
    exact (memLp_two_iff_integrable_sq hx_meas).mpr hx
  have hpt_ae : ∀ᵐ x ∂μΩ,
      (∫ v in C, gw (x, v)) ^ 2 ≤ (volume C).toReal * ∫ v in C, gw (x, v) ^ 2 := by
    filter_upwards [hslice_ae] with x hx
    simpa [μC, Measure.restrict_apply_univ] using sq_integral_le_measure_mul_integral_sq hx
  have hlhs_meas : AEStronglyMeasurable (fun x ↦ (∫ v in C, gw (x, v)) ^ 2) μΩ :=
    (hgw_int.aestronglyMeasurable.integral_prod_right').pow 2
  have hlhs_int : Integrable (fun x ↦ (∫ v in C, gw (x, v)) ^ 2) μΩ :=
    (hgw_prod_sq.const_mul (volume C).toReal).mono' hlhs_meas
      (by filter_upwards [hpt_ae] with x hx; rwa [Real.norm_of_nonneg (sq_nonneg _)])
  have h1 : ∫ x in Ω, (∫ v in C, gw (x, v)) ^ 2 ≤
      (volume C).toReal * ∫ x in Ω, ∫ v in C, gw (x, v) ^ 2 := by
    rw [← integral_const_mul]; exact integral_mono_ae hlhs_int (hgw_prod_sq.const_mul _) hpt_ae
  have h2 : (∫ x in Ω, ∫ v in C, gw (x, v) ^ 2) = ∫ p in Ω ×ˢ C, gw p ^ 2 := by
    rw [hμP]; exact (integral_prod (fun p ↦ gw p ^ 2) hgw_sq_int).symm
  have hg_sq_int : Integrable (fun p ↦ g p ^ 2) (volume.restrict (Ω ×ˢ C)) := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  have h3 : ∫ p in Ω ×ˢ C, gw p ^ 2 ≤ (1 + R ^ 2) ^ 2 * ∫ p in Ω ×ˢ C, g p ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hμP ▸ hgw_sq_int) (hg_sq_int.const_mul _) ?_
    filter_upwards [ae_restrict_mem
      (hΩ.isClosed.measurableSet.prod hC.isClosed.measurableSet)] with p hp
    have hbp : bgkWeight p.2 ^ 2 ≤ (1 + R ^ 2) ^ 2 := by
      have h0 : 0 ≤ bgkWeight p.2 := (bgkWeight_pos p.2).le
      have hb := hbgk_bdd p.2 hp.2
      rw [Real.norm_of_nonneg h0] at hb
      exact pow_le_pow_left₀ h0 hb 2
    calc gw p ^ 2 = g p ^ 2 * bgkWeight p.2 ^ 2 := by dsimp [gw]; ring
      _ ≤ g p ^ 2 * (1 + R ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hbp (sq_nonneg _)
      _ = (1 + R ^ 2) ^ 2 * g p ^ 2 := by ring
  have hcomb : ∫ x in Ω, (∫ v in C, g (x, v) * bgkWeight v) ^ 2 ≤
      (∫ p in Ω ×ˢ C, g p ^ 2) * (1 + R ^ 2) ^ 2 * (volume C).toReal := by
    calc ∫ x in Ω, (∫ v in C, g (x, v) * bgkWeight v) ^ 2
        = ∫ x in Ω, (∫ v in C, gw (x, v)) ^ 2 := rfl
      _ ≤ (volume C).toReal * ∫ x in Ω, ∫ v in C, gw (x, v) ^ 2 := h1
      _ = (volume C).toReal * ∫ p in Ω ×ˢ C, gw p ^ 2 := by rw [h2]
      _ ≤ (volume C).toReal * ((1 + R ^ 2) ^ 2 * ∫ p in Ω ×ˢ C, g p ^ 2) :=
          mul_le_mul_of_nonneg_left h3 ENNReal.toReal_nonneg
      _ = (∫ p in Ω ×ˢ C, g p ^ 2) * (1 + R ^ 2) ^ 2 * (volume C).toReal := by ring
  have hsqrt := Real.sqrt_le_sqrt hcomb
  have hg0 : 0 ≤ ∫ p in Ω ×ˢ C, g p ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.sqrt_mul (mul_nonneg hg0 (sq_nonneg _)), Real.sqrt_mul hg0,
    Real.sqrt_sq (by positivity : 0 ≤ 1 + R ^ 2)] at hsqrt
  exact hsqrt

end Erratum1

/-! ### 2. Erratum 2 (`main.tex:335`): Discontinuous Zero Extension Outside `C` -/

section Erratum2

private lemma erratum2_frontier_eq_zero {d r : ℕ} {a : ℝ → ℝ} (ha : Continuous a)
    {C : Set (EuclideanSpace ℝ (Fin 3))} [DecidablePred (· ∈ C)]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : v₀ ∈ closure Cᶜ) (S : SeparableANN (d + 3) r)
    (hS : ∀ x v, spinnProdEval a S (x, v) = if v ∈ C then g (x, v) else 0) :
    spinnProdEval a S (x₀, v₀) = 0 := by
  have hS_cont : Continuous (fun v ↦ spinnProdEval a S (x₀, v)) :=
    (continuous_spinnProdEval ha S).comp (continuous_const.prodMk continuous_id)
  have hzero_set : Cᶜ ⊆ {v : EuclideanSpace ℝ (Fin 3) | spinnProdEval a S (x₀, v) = 0} :=
    fun v hv ↦ by rw [Set.mem_ofPred_eq, hS x₀ v, ite_eq_right_iff.mpr fun h ↦ False.elim (hv h)]
  exact closure_minimal hzero_set (isClosed_eq hS_cont continuous_const) hv₀

/-- **Erratum 2 Impossibility (`main.tex:335`)**: For any continuous activation `a : ℝ → ℝ`,
set `C ⊆ ℝ³`, and function `g` continuous at `(x₀, v₀)` with `v₀ ∈ frontier C` and
`g (x₀, v₀) ≠ 0`, no `S : SeparableANN (d + 3) r` can agree with the piecewise zero extension
`if v ∈ C then g (x, v) else 0` everywhere on `ℝ^d × ℝ³`.

The continuity repair in the formalization uses global un-truncated `Real.sigmoid` `SeparableANN`
networks with exponential decay multipliers (formalized in `PhaseSpaceUAT.lean` and
`Papers/arxiv_2403_06342.lean`). -/
theorem erratum2_piecewise_extension_not_continuous_spinn {d r : ℕ} {a : ℝ → ℝ}
    (ha : Continuous a) {C : Set (EuclideanSpace ℝ (Fin 3))} [DecidablePred (· ∈ C)]
    {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : v₀ ∈ frontier C) (hg_cont : ContinuousAt g (x₀, v₀))
    (hg_ne : g (x₀, v₀) ≠ 0) (S : SeparableANN (d + 3) r) :
    ¬ ∀ x v, spinnProdEval a S (x, v) = if v ∈ C then g (x, v) else 0 := by
  intro hS
  rw [frontier_eq_closure_inter_closure] at hv₀
  have hv₀_zero : spinnProdEval a S (x₀, v₀) = 0 :=
    erratum2_frontier_eq_zero ha hv₀.2 S hS
  have hS_cont : Continuous (fun v ↦ spinnProdEval a S (x₀, v)) :=
    (continuous_spinnProdEval ha S).comp (continuous_const.prodMk continuous_id)
  have hg_slice : ContinuousAt (fun v ↦ spinnProdEval a S (x₀, v) - g (x₀, v)) v₀ :=
    hS_cont.continuousAt.sub (hg_cont.comp (continuous_const.prodMk continuous_id).continuousAt)
  have heq_on : Set.EqOn (fun v ↦ spinnProdEval a S (x₀, v) - g (x₀, v)) (fun _ ↦ 0) C :=
    fun v hv ↦ by
      dsimp only
      rw [hS x₀ v, ite_eq_left_iff.mpr fun h ↦ False.elim (h hv), sub_self]
  have : Filter.NeBot (nhdsWithin v₀ C) := mem_closure_iff_nhdsWithin_neBot.mp hv₀.1
  have hv₀_eq : spinnProdEval a S (x₀, v₀) - g (x₀, v₀) = 0 :=
    tendsto_nhds_unique (hg_slice.continuousWithinAt.tendsto.congr'
      (eventually_nhdsWithin_of_forall heq_on)) tendsto_const_nhds
  exact hg_ne (by linarith)

/-- Compact-domain variant of `erratum2_piecewise_extension_not_continuous_spinn`: when `C` is
compact (hence closed), `v₀ ∈ frontier C` directly implies `v₀ ∈ C`, so no continuity assumption
on `g` is needed. -/
theorem erratum2_compact_piecewise_extension_not_continuous_spinn {d r : ℕ} {a : ℝ → ℝ}
    (ha : Continuous a) {C : Set (EuclideanSpace ℝ (Fin 3))} [DecidablePred (· ∈ C)]
    (hC : IsCompact C) {g : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 3) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin d)} {v₀ : EuclideanSpace ℝ (Fin 3)}
    (hv₀ : v₀ ∈ frontier C) (hg_ne : g (x₀, v₀) ≠ 0) (S : SeparableANN (d + 3) r) :
    ¬ ∀ x v, spinnProdEval a S (x, v) = if v ∈ C then g (x, v) else 0 := by
  intro hS
  have hv₀_mem : v₀ ∈ C := hC.isClosed.frontier_subset hv₀
  rw [frontier_eq_closure_inter_closure] at hv₀
  have hv₀_zero : spinnProdEval a S (x₀, v₀) = 0 := erratum2_frontier_eq_zero ha hv₀.2 S hS
  have hv₀_val : spinnProdEval a S (x₀, v₀) = g (x₀, v₀) := by
    rw [hS x₀ v₀, ite_eq_left_iff.mpr fun h ↦ False.elim (h hv₀_mem)]
  exact hg_ne (hv₀_val.symm.trans hv₀_zero)

/-- Concrete Erratum 2 counterexample: no `SeparableANN (1 + 3) r` with `Real.sigmoid`
activation can represent the indicator of the unit ball `closedBall 0 1 ⊆ ℝ³`. -/
theorem erratum2_const_ball_not_spinn (r : ℕ) (S : SeparableANN (1 + 3) r) :
    ∃ x v, spinnProdEval Real.sigmoid S (x, v) ≠
      let _ := Classical.propDecidable
      if v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 then 1 else 0 := by
  by_contra h
  push Not at h
  let _ := Classical.propDecidable
  let v₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hv₀ : v₀ ∈ frontier (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
    rw [frontier_closedBall 0 one_ne_zero, mem_sphere_zero_iff_norm]
    simp [v₀, PiLp.norm_single]
  exact erratum2_piecewise_extension_not_continuous_spinn
    (contDiff_sigmoid' (k := 1)).continuous (x₀ := 0) hv₀ continuousAt_const one_ne_zero S h

end Erratum2

/-! ### 3. Erratum 3 (`main.tex:267` vs `332`): Dimension Mismatch and Repair -/

section Erratum3

/-- **Erratum 3 (`main.tex:267` vs `main.tex:332`)**: The product-domain universal
approximation statement is stated only for equal ambient dimensions
`X, Y ⊆ ℝ^d`, whereas the phase-space universal approximation proof
invokes it for `Ω ⊆ ℝ^d` (`d ∈ {1, 2, 3}`) and `C ⊆ ℝ³`, which have unequal dimensions for
`d ∈ {1, 2}`. Invoking `spinn_universal_approx_L2_prod` repairs the gap for all `d₁, d₂ : ℕ`
with `0 < d₁ + d₂`. -/
theorem erratum3_dim_mismatch_and_repair :
    ((1 : ℕ) ≠ 3 ∧ (2 : ℕ) ≠ 3) ∧
      (∀ {d₁ d₂ : ℕ}, 0 < d₁ + d₂ →
        ∀ {X : Set (EuclideanSpace ℝ (Fin d₁))} {Y : Set (EuclideanSpace ℝ (Fin d₂))},
          IsCompact X → IsCompact Y →
          ∀ {φ : EuclideanSpace ℝ (Fin d₁) × EuclideanSpace ℝ (Fin d₂) → ℝ},
            MemLp φ 2 (volume.restrict (X ×ˢ Y)) → ∀ {ε : ℝ}, 0 < ε →
              ∃ (r : ℕ) (S : SeparableANN (d₁ + d₂) r),
                (∀ i, (S.body i).length = 2) ∧
                eLpNorm (fun p ↦ φ p - spinnProdEval Real.sigmoid S p) 2
                  (volume.restrict (X ×ˢ Y)) < ENNReal.ofReal ε ∧
                Real.sqrt (∫ p in X ×ˢ Y, (φ p - spinnProdEval Real.sigmoid S p) ^ 2) < ε) :=
  ⟨⟨by decide, by decide⟩, fun hd _ _ hX hY _ hφ _ hε ↦
    spinn_universal_approx_L2_prod hd hX hY hφ hε⟩

end Erratum3

end Papers.arxiv_2403_06342
