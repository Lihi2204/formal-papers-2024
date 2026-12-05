module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vina Apriliani, Masato Kimura, Hiroshi
   Ohtsuka, "Two-step minimization approach to an $L^\infty$-constrained variational problem
   with a generalized potential", arXiv:2405.00730, https://arxiv.org/abs/2405.00730. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.VectorMeasure.BoundedVariation
public import Papers.arxiv_2405_00730.PotentialSpace
public import TauCeti.MeasureTheory.VectorMeasure.ScalarIntegral

import PaperLib.Analysis.ODE.LebesgueGronwall
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Embeddings of $L^p(\mathbb{R})$ and $\mathcal{M}_1(\mathbb{R})$ into `PotentialSpace`

This module constructs the continuous injective linear embeddings `ofLp`
($L^p(\mathbb{R}) \hookrightarrow X$ for $1 \le p \le \infty$) and `ofSignedMeasure`
($\mathcal{M}_1(\mathbb{R}) \hookrightarrow X$), the Dirac measure `diracBV`, and the compatible
inclusion `lpOneToSignedMeasure` ($L^1(\mathbb{R}) \hookrightarrow \mathcal{M}_1(\mathbb{R})$),
matching Section 2 of `arXiv:2405.00730`.

## Main declarations

* `Papers.«arxiv-2405.00730».ofLp`, `Papers.«arxiv-2405.00730».ofLp_injective`: continuous
  injective embedding $L^p(\mathbb{R}) \toL[\mathbb{R}] X$ for $1 \le p \le \infty$.
* `Papers.«arxiv-2405.00730».SignedMeasureBV`, `Papers.«arxiv-2405.00730».diracBV`,
  `Papers.«arxiv-2405.00730».ofSignedMeasure`,
  `Papers.«arxiv-2405.00730».ofSignedMeasure_injective`: total-variation Banach space
  $\mathcal{M}_1(\mathbb{R})$, Dirac measures $\delta_a$, and continuous injective embedding
  $\mathcal{M}_1(\mathbb{R}) \toL[\mathbb{R}] X$.
* `Papers.«arxiv-2405.00730».lpOneToSignedMeasure`,
  `Papers.«arxiv-2405.00730».ofLp_one_eq_ofSignedMeasure`: isometric compatibility
  $L^1(\mathbb{R}) \subset \mathcal{M}_1(\mathbb{R}) \subset X$.

## Source correspondence

* Section 2 (`\label{sec:3.1}`, embeddings $L^p(\mathbb{R}) \subset X$ and
  $\mathcal{M}_1(\mathbb{R}) \subset X$, $L^1(\mathbb{R}) \subset \mathcal{M}_1(\mathbb{R})$)
  of `main.tex` (`arXiv:2405.00730`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

namespace Papers.arxiv_2405_00730

open TauCeti TauCeti.W1p

/-- Product `realLineEval u * realLineEval v` belongs to `L^1(ℝ)`. -/
lemma integrable_realLineEval_mul (u v : H1R) :
    Integrable (fun x ↦ realLineEval u x * realLineEval v x) volume :=
  ((Lp.memLp (h1ValueL u)).ae_eq (h1ValueL_ae_eq_realLineEval u)).integrable_mul
    ((Lp.memLp (h1ValueL v)).ae_eq (h1ValueL_ae_eq_realLineEval v))

lemma integral_abs_realLineEval_mul_le (u v : H1R) :
    ∫ x, |realLineEval u x * realLineEval v x| ≤ ‖u‖ * ‖v‖ := by
  have hcs := sq_integral_mul_le_integral_sq_mul_integral_sq
    ((Lp.memLp (h1ValueL u)).ae_eq (h1ValueL_ae_eq_realLineEval u)).norm
    ((Lp.memLp (h1ValueL v)).ae_eq (h1ValueL_ae_eq_realLineEval v)).norm
  simp only [Real.norm_eq_abs, sq_abs] at hcs
  have h1 : ∫ t, (realLineEval u t) ^ 2 = ‖h1ValueL u‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL u)]
    refine integral_congr_ae ((h1ValueL_ae_eq_realLineEval u).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Real.norm_eq_abs, sq_abs]
  have h2 : ∫ t, (realLineEval v t) ^ 2 = ‖h1ValueL v‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq (h1ValueL v)]
    refine integral_congr_ae ((h1ValueL_ae_eq_realLineEval v).mono fun x hx ↦ ?_)
    dsimp only
    rw [hx, Real.norm_eq_abs, sq_abs]
  rw [h1, h2, ← mul_pow] at hcs
  have hsq :
      (∫ x, |realLineEval u x * realLineEval v x|) ^ 2 ≤ (‖h1ValueL u‖ * ‖h1ValueL v‖) ^ 2 := by
    simpa only [abs_mul] using hcs
  have hint := (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  exact hint.trans (mul_le_mul (norm_h1ValueL_le u) (norm_h1ValueL_le v)
    (norm_nonneg _) (norm_nonneg _))

/-- Product `realLineEval u * realLineEval v` belongs to `L^q(ℝ)` for every `q ≥ 1`, with
`eLpNorm ≤ ofReal (‖u‖ * ‖v‖)`. -/
lemma memLp_realLineEval_mul {q : ℝ≥0∞} (hq : 1 ≤ q) (u v : H1R) :
    MemLp (fun x ↦ realLineEval u x * realLineEval v x) q volume ∧
      eLpNorm (fun x ↦ realLineEval u x * realLineEval v x) q volume ≤
        ENNReal.ofReal (‖u‖ * ‖v‖) := by
  let f : ℝ → ℝ := fun x ↦ realLineEval u x * realLineEval v x
  have hf_meas : AEStronglyMeasurable f volume :=
    ((continuous_realLineEval u).mul (continuous_realLineEval v)).aestronglyMeasurable
  have hf_bdd : ∀ x, |f x| ≤ ‖u‖ * ‖v‖ := fun x ↦ by
    have h1 := abs_realLineEval_le_inv_sqrt_two_mul_norm u x
    have h2 := abs_realLineEval_le_inv_sqrt_two_mul_norm v x
    have hle1 : (Real.sqrt 2)⁻¹ * ‖u‖ ≤ ‖u‖ :=
      mul_le_of_le_one_left (norm_nonneg u)
        (inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; norm_num))
    have hle2 : (Real.sqrt 2)⁻¹ * ‖v‖ ≤ ‖v‖ :=
      mul_le_of_le_one_left (norm_nonneg v)
        (inv_le_one_of_one_le₀ (by rw [Real.one_le_sqrt]; norm_num))
    simpa only [f, abs_mul] using mul_le_mul (h1.trans hle1) (h2.trans hle2)
      (abs_nonneg _) (norm_nonneg _)
  rcases eq_or_ne q ⊤ with rfl | hqt
  · refine ⟨memLp_top_of_bound hf_meas (‖u‖ * ‖v‖) (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using hf_bdd x), ?_⟩
    rw [eLpNorm_exponent_top hf_meas]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ by
      simpa only [Real.norm_eq_abs] using hf_bdd x)
  · have hq0 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq).ne' hqt
    have hq1 : 1 ≤ q.toReal := ENNReal.toReal_mono hqt hq
    have hf1 := integrable_realLineEval_mul u v
    have h_enorm_le : ∀ x, ‖f x‖ₑ ≤ ENNReal.ofReal (‖u‖ * ‖v‖) := fun x ↦ by
      rw [← ofReal_norm, Real.norm_eq_abs]
      exact ENNReal.ofReal_le_ofReal (hf_bdd x)
    have h_lint_1 : ∫⁻ x, ‖f x‖ₑ ≤ ENNReal.ofReal (‖u‖ * ‖v‖) := by
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hf1]
      exact ENNReal.ofReal_le_ofReal (by
        simpa only [Real.norm_eq_abs] using integral_abs_realLineEval_mul_le u v)
    have h_rpow_le : ∀ x, ‖f x‖ₑ ^ q.toReal ≤
        ENNReal.ofReal (‖u‖ * ‖v‖) ^ (q.toReal - 1) * ‖f x‖ₑ := fun x ↦ by
      have hsplit : q.toReal = (q.toReal - 1) + 1 := by ring
      calc ‖f x‖ₑ ^ q.toReal
          = ‖f x‖ₑ ^ ((q.toReal - 1) + 1) := by conv_lhs => rw [hsplit]
        _ = ‖f x‖ₑ ^ (q.toReal - 1) * ‖f x‖ₑ ^ (1 : ℝ) :=
            ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq1) zero_le_one
        _ = ‖f x‖ₑ ^ (q.toReal - 1) * ‖f x‖ₑ := by rw [ENNReal.rpow_one]
        _ ≤ ENNReal.ofReal (‖u‖ * ‖v‖) ^ (q.toReal - 1) * ‖f x‖ₑ :=
            mul_le_mul_of_nonneg_right (ENNReal.rpow_le_rpow (h_enorm_le x)
              (sub_nonneg.mpr hq1)) (by positivity)
    have h_lint_q : ∫⁻ x, ‖f x‖ₑ ^ q.toReal ≤ ENNReal.ofReal (‖u‖ * ‖v‖) ^ q.toReal := by
      calc ∫⁻ x, ‖f x‖ₑ ^ q.toReal
          ≤ ∫⁻ x, ENNReal.ofReal (‖u‖ * ‖v‖) ^ (q.toReal - 1) * ‖f x‖ₑ :=
            lintegral_mono h_rpow_le
        _ = ENNReal.ofReal (‖u‖ * ‖v‖) ^ (q.toReal - 1) * ∫⁻ x, ‖f x‖ₑ :=
            lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hq1)
              ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal (‖u‖ * ‖v‖) ^ (q.toReal - 1) * ENNReal.ofReal (‖u‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left h_lint_1 (by positivity)
        _ = ENNReal.ofReal (‖u‖ * ‖v‖) ^ ((q.toReal - 1) + 1) := by
            rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq1) zero_le_one, ENNReal.rpow_one]
        _ = ENNReal.ofReal (‖u‖ * ‖v‖) ^ q.toReal := by
            rw [sub_add_cancel]
    have heLp : eLpNorm f q volume ≤ ENNReal.ofReal (‖u‖ * ‖v‖) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hq).ne' hqt hf_meas]
      calc (∫⁻ x, ‖f x‖ₑ ^ q.toReal) ^ (1 / q.toReal)
          ≤ (ENNReal.ofReal (‖u‖ * ‖v‖) ^ q.toReal) ^ (1 / q.toReal) :=
            ENNReal.rpow_le_rpow h_lint_q (by positivity)
        _ = ENNReal.ofReal (‖u‖ * ‖v‖) := by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
    exact ⟨memLp_iff.mpr (lt_of_le_of_lt heLp ENNReal.ofReal_lt_top), heLp⟩

private def conjExp (p : ℝ≥0∞) : ℝ≥0∞ := (1 - p⁻¹)⁻¹

private lemma holderConjugate_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ENNReal.HolderConjugate p (conjExp p) := by
  rw [ENNReal.holderConjugate_iff, conjExp, inv_inv]
  have hp_inv : p⁻¹ ≤ 1 := by simpa using ENNReal.inv_le_inv.mpr hp
  exact add_tsub_cancel_of_le hp_inv

private lemma one_le_conjExp {p : ℝ≥0∞} (hp : 1 ≤ p) : 1 ≤ conjExp p :=
  have := holderConjugate_conjExp hp
  ENNReal.HolderConjugate.one_le (conjExp p) p

/-- Bilinear product `V(x) * realLineEval u x * realLineEval v x` is integrable for `V ∈ L^p(ℝ)`. -/
lemma integrable_lp_mul_realLineEval {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (V : Lp ℝ p volume) (u v : H1R) :
    Integrable (fun x ↦ (V : ℝ → ℝ) x * realLineEval u x * realLineEval v x) volume := by
  have hp : 1 ≤ p := Fact.out
  have hconj := holderConjugate_conjExp hp
  have hmem := (memLp_realLineEval_mul (one_le_conjExp hp) u v).1
  have hmul := (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin (r := 1) (Lp.memLp V) hmem
  rw [memLp_one_iff_integrable] at hmul
  refine hmul.congr (Eventually.of_forall fun x ↦ ?_)
  simp [ContinuousLinearMap.mul_apply', mul_assoc]

private lemma abs_integral_lp_mul_realLineEval_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (V : Lp ℝ p (volume : Measure ℝ)) (u v : H1R) :
    |∫ x, (V : ℝ → ℝ) x * realLineEval u x * realLineEval v x| ≤ ‖V‖ * ‖u‖ * ‖v‖ := by
  have hp : 1 ≤ p := Fact.out
  have hconj := holderConjugate_conjExp hp
  have hq : 1 ≤ conjExp p := one_le_conjExp hp
  have : Fact (1 ≤ conjExp p) := ⟨hq⟩
  have hmem := memLp_realLineEval_mul hq u v
  let g : Lp ℝ (conjExp p) (volume : Measure ℝ) :=
    hmem.1.toLp (fun x ↦ realLineEval u x * realLineEval v x)
  have hpair := (ContinuousLinearMap.mul ℝ ℝ).lpPairing_eq_integral (μ := (volume : Measure ℝ)) V g
  have hnorm_pair :
      ‖(ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℝ) p (conjExp p) V g‖ ≤
        ‖V‖ * ‖g‖ := by
    rw [ContinuousLinearMap.lpPairing, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.postcomp_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hint_norm :
        ‖L1.integralCLM' ℝ (α := ℝ) (E := ℝ) (μ := (volume : Measure ℝ))‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
      rw [one_mul, ← L1.integral_eq']
      exact L1.norm_integral_le ψ
    have hhold_norm :
        ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) p (conjExp p) 1 V‖ ≤
          ‖V‖ := by
      have h1 := ContinuousLinearMap.le_opNorm
        ((ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) p (conjExp p) 1) V
      have h2 : ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) p (conjExp p) 1‖ ≤
          ‖ContinuousLinearMap.mul ℝ ℝ‖ := ContinuousLinearMap.norm_holderL_le _
      have hmul1 : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y ↦ by simp
      exact h1.trans (mul_le_of_le_one_left (norm_nonneg V) (h2.trans hmul1))
    calc ‖L1.integralCLM' ℝ (α := ℝ) (E := ℝ) (μ := (volume : Measure ℝ)) ∘SL
            (ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) p (conjExp p) 1 V‖ * ‖g‖
        ≤ (‖L1.integralCLM' ℝ (α := ℝ) (E := ℝ) (μ := (volume : Measure ℝ))‖ *
            ‖(ContinuousLinearMap.mul ℝ ℝ).holderL (volume : Measure ℝ) p (conjExp p) 1 V‖) *
              ‖g‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg g)
      _ ≤ (1 * ‖V‖) * ‖g‖ := by gcongr
      _ = ‖V‖ * ‖g‖ := by ring
  have heq :
      (ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume : Measure ℝ) p (conjExp p) V g =
        ∫ x, (V : ℝ → ℝ) x * realLineEval u x * realLineEval v x := by
    rw [hpair]
    refine integral_congr_ae ?_
    filter_upwards [hmem.1.coeFn_toLp] with x hx
    rw [ContinuousLinearMap.mul_apply', hx, mul_assoc]
  have hg_norm : ‖g‖ ≤ ‖u‖ * ‖v‖ := by
    rw [Lp.norm_def]
    refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    calc eLpNorm (g : ℝ → ℝ) (conjExp p) (volume : Measure ℝ)
        = eLpNorm (fun x ↦ realLineEval u x * realLineEval v x) (conjExp p) (volume : Measure ℝ) :=
          eLpNorm_congr_ae hmem.1.coeFn_toLp
      _ ≤ ENNReal.ofReal (‖u‖ * ‖v‖) := hmem.2
  rw [heq, Real.norm_eq_abs] at hnorm_pair
  calc |∫ x, (V : ℝ → ℝ) x * realLineEval u x * realLineEval v x|
      ≤ ‖V‖ * ‖g‖ := hnorm_pair
    _ ≤ ‖V‖ * (‖u‖ * ‖v‖) := by gcongr
    _ = ‖V‖ * ‖u‖ * ‖v‖ := by ring

private def ofLpPotential {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (V : Lp ℝ p (volume : Measure ℝ)) : PotentialSpace :=
  PotentialSpace.mkOfBound
    (LinearMap.mk₂ ℝ (fun u v ↦ ∫ x, (V : ℝ → ℝ) x * realLineEval u x * realLineEval v x)
      (fun u₁ u₂ v ↦ by
        simp_rw [realLineEval_add, mul_add, add_mul]
        exact integral_add (integrable_lp_mul_realLineEval V u₁ v)
          (integrable_lp_mul_realLineEval V u₂ v))
      (fun c u v ↦ by
        have heq : (fun x ↦ (V : ℝ → ℝ) x * realLineEval (c • u) x * realLineEval v x) =
            fun x ↦ c * ((V : ℝ → ℝ) x * realLineEval u x * realLineEval v x) := by
          ext x; simp only [realLineEval_smul]; ring
        rw [heq, integral_const_mul]; rfl)
      (fun u v₁ v₂ ↦ by
        simp_rw [realLineEval_add, mul_add]
        exact integral_add (integrable_lp_mul_realLineEval V u v₁)
          (integrable_lp_mul_realLineEval V u v₂))
      (fun c u v ↦ by
        have heq : (fun x ↦ (V : ℝ → ℝ) x * realLineEval u x * realLineEval (c • v) x) =
            fun x ↦ c * ((V : ℝ → ℝ) x * realLineEval u x * realLineEval v x) := by
          ext x; simp only [realLineEval_smul]; ring
        rw [heq, integral_const_mul]; rfl))
    ‖V‖ (abs_integral_lp_mul_realLineEval_le V)
    (fun u v ↦ integral_congr_ae (Eventually.of_forall fun x ↦ by ring))

private lemma ofLpPotential_apply {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (V : Lp ℝ p (volume : Measure ℝ)) (u v : H1R) :
    (ofLpPotential V).val u v = ∫ x, (V : ℝ → ℝ) x * realLineEval u x * realLineEval v x := by
  unfold ofLpPotential
  exact PotentialSpace.mkOfBound_apply _ _ _ _ u v

private lemma ofLpPotential_add {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (V W : Lp ℝ p (volume : Measure ℝ)) :
    ofLpPotential (V + W) = ofLpPotential V + ofLpPotential W := by
  apply PotentialSpace.ext
  intro u v
  rw [PotentialSpace.add_apply, ofLpPotential_apply, ofLpPotential_apply, ofLpPotential_apply]
  have hcoe :
      ∫ x, ((V + W : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) x *
        realLineEval u x * realLineEval v x =
      ∫ x, ((V : ℝ → ℝ) x + (W : ℝ → ℝ) x) * realLineEval u x * realLineEval v x := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add V W] with x hx
    rw [hx, Pi.add_apply]
  rw [hcoe]
  simp_rw [add_mul]
  exact integral_add (integrable_lp_mul_realLineEval V u v)
    (integrable_lp_mul_realLineEval W u v)

private lemma ofLpPotential_smul {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (c : ℝ) (V : Lp ℝ p (volume : Measure ℝ)) :
    ofLpPotential (c • V) = c • ofLpPotential V := by
  apply PotentialSpace.ext
  intro u v
  rw [PotentialSpace.smul_apply, ofLpPotential_apply, ofLpPotential_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c V] with x hx
  simp only [hx, Pi.smul_apply, smul_eq_mul]
  ring

private lemma norm_ofLpPotential_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (V : Lp ℝ p (volume : Measure ℝ)) : ‖ofLpPotential V‖ ≤ ‖V‖ :=
  PotentialSpace.norm_mkOfBound_le _ (norm_nonneg V) (abs_integral_lp_mul_realLineEval_le V) _

/-- Continuous linear embedding $L^p(\mathbb{R}) \hookrightarrow X$ for $1 \le p \le \infty$,
identifying $V \in L^p(\mathbb{R})$ with $(u, v) \mapsto \int_{\mathbb{R}} V(x) u(x) v(x)\,dx$. -/
def ofLp (p : ℝ≥0∞) [Fact (1 ≤ p)] : Lp ℝ p (volume : Measure ℝ) →L[ℝ] PotentialSpace :=
  LinearMap.mkContinuous
    { toFun := ofLpPotential
      map_add' := ofLpPotential_add
      map_smul' := fun c V ↦ ofLpPotential_smul c V }
    1 (fun V ↦ by rw [one_mul]; exact norm_ofLpPotential_le V)

@[simp]
theorem ofLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (V : Lp ℝ p (volume : Measure ℝ)) (u v : H1R) :
    (ofLp p V).val u v = ∫ x, (V : ℝ → ℝ) x * realLineEval u x * realLineEval v x := by
  rw [ofLp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, ofLpPotential_apply]

theorem norm_ofLp_apply_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (V : Lp ℝ p (volume : Measure ℝ)) :
    ‖ofLp p V‖ ≤ ‖V‖ :=
  norm_ofLpPotential_le V

theorem norm_ofLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖ofLp p‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun V ↦ by
    simpa only [one_mul] using norm_ofLp_apply_le p V

/-- Construct an `H1R` smooth compactly supported test function from `ContDiff ℝ ∞` and
`HasCompactSupport`. -/
lemma exists_h1R_of_contDiff_hasCompactSupport {φ : ℝ → ℝ} (hφ : ContDiff ℝ (∞ : WithTop ℕ∞) φ)
    (hsupp : HasCompactSupport φ) : ∃ u : H1R, ∀ x : ℝ, realLineEval u x = φ x := by
  have hφ_mem : MemLp φ 2 (volume : Measure ℝ) :=
    hφ.continuous.memLp_of_hasCompactSupport hsupp
  have hφ'_cont : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  have hφ'_mem : MemLp (deriv φ) 2 (volume : Measure ℝ) :=
    hφ'_cont.memLp_of_hasCompactSupport hsupp.deriv
  have hftc : ∀ a b : ℝ, a ≤ b → φ b - φ a = ∫ t in a..b, deriv φ t := fun a b _ ↦
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hφ.differentiable (by simp) x).hasDerivAt)
      (hφ'_cont.intervalIntegrable a b)).symm
  refine ⟨ofRealLineFTC hφ.continuous hφ_mem hφ'_mem hftc, fun x ↦ ?_⟩
  exact realLineEval_ofRealLineFTC _ _ _ _ x

/-- A smooth compactly supported plateau equal to `1` on `tsupport φ` in `H1R`. -/
lemma exists_h1R_plateau {φ : ℝ → ℝ} (hsupp : HasCompactSupport φ) :
    ∃ η : H1R, ∀ x ∈ tsupport φ, realLineEval η x = 1 := by
  obtain ⟨m, hm⟩ := hsupp.bddBelow
  obtain ⟨M, hM⟩ := hsupp.bddAbove
  let s : ℝ := min m M - 2
  let τ : ℝ := max m M + 1
  let ηf : ℝ → ℝ := MeasureTheory.smoothBumpCutoff s τ 1 0
  have hη_cd : ContDiff ℝ (∞ : WithTop ℕ∞) ηf := MeasureTheory.contDiff_smoothBumpCutoff s τ 1 0
  have hsτ : s ≤ τ := by
    have : min m M ≤ max m M := min_le_max
    dsimp only [s, τ]; linarith
  have hη_supp : HasCompactSupport ηf :=
    MeasureTheory.hasCompactSupport_smoothBumpCutoff zero_lt_one hsτ 0
  obtain ⟨η, hη⟩ := exists_h1R_of_contDiff_hasCompactSupport hη_cd hη_supp
  refine ⟨η, fun x hx ↦ ?_⟩
  rw [hη x]
  refine MeasureTheory.smoothBumpCutoff_of_mem_Icc zero_lt_one 0 ⟨?_, ?_⟩
  · have hxm : m ≤ x := hm hx
    dsimp only [s]; linarith [min_le_left m M]
  · have hxM : x ≤ M := hM hx
    dsimp only [τ]; linarith [le_max_right m M]

/-- The embedding `ofLp p : Lp ℝ p volume →L[ℝ] PotentialSpace` is injective for all
`1 ≤ p ≤ ∞`. -/
theorem ofLp_injective (p : ℝ≥0∞) [Fact (1 ≤ p)] : Function.Injective (ofLp p) := by
  intro V W hVW
  have hdiff : ofLp p (V - W) = 0 := by rw [map_sub, hVW, sub_self]
  suffices h0 : V - W = 0 from sub_eq_zero.mp h0
  apply Lp.ext
  have hloc : LocallyIntegrable ((V - W : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ)
      (volume : Measure ℝ) :=
    (Lp.memLp (V - W)).locallyIntegrable Fact.out
  have hzero : ((V - W : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) =ᵐ[volume] 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun φ hφ hsupp ↦ by
      obtain ⟨uφ, huφ⟩ := exists_h1R_of_contDiff_hasCompactSupport hφ hsupp
      obtain ⟨η, hη⟩ := exists_h1R_plateau hsupp
      have heq0 : (ofLp p (V - W)).val uφ η = 0 := by rw [hdiff, PotentialSpace.zero_apply]
      rw [ofLp_apply] at heq0
      have hcongr : (fun x ↦ ((V - W : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) x *
          realLineEval uφ x * realLineEval η x) =
          fun x ↦ φ x • ((V - W : Lp ℝ p (volume : Measure ℝ)) : ℝ → ℝ) x := by
        ext x
        rw [huφ x, smul_eq_mul]
        by_cases hx : x ∈ tsupport φ
        · rw [hη x hx]; ring
        · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport hx
          simp [hφ0]
      rwa [← hcongr]
  exact hzero.trans (Lp.coeFn_zero ℝ p (volume : Measure ℝ)).symm

/-- Banach space $\mathcal{M}_1(\mathbb{R})$ of finite signed Borel measures on $\mathbb{R}$
equipped with the total-variation norm $\lVert \mu \rVert = |\mu|_{TV}$. -/
abbrev SignedMeasureBV : Type :=
  MeasureTheory.VectorMeasure.boundedVariationSubmodule ℝ ℝ

/-- Extract the underlying `SignedMeasure ℝ` from `μ : SignedMeasureBV`. -/
def SignedMeasureBV.toSignedMeasure (μ : SignedMeasureBV) : SignedMeasure ℝ := μ.1

/-- The Dirac measure $\delta_a \in \mathcal{M}_1(\mathbb{R})$ at point `a : ℝ`. -/
def diracBV (a : ℝ) : SignedMeasureBV :=
  ⟨(Measure.dirac a).toSignedMeasure, by
    rw [MeasureTheory.VectorMeasure.boundedVariationSubmodule_eq_top_of_rclike]
    trivial⟩

/-- Set evaluation of `diracBV a` on a measurable set `A`. -/
theorem diracBV_apply (a : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (diracBV a).toSignedMeasure A = A.indicator (fun _ ↦ (1 : ℝ)) a := by
  rw [diracBV, SignedMeasureBV.toSignedMeasure, Measure.toSignedMeasure_apply_measurable hA,
    Measure.real, Measure.dirac_apply' a hA]
  by_cases ha : a ∈ A
  · rw [Set.indicator_of_mem ha, Pi.one_apply, ENNReal.toReal_one, Set.indicator_of_mem ha]
  · rw [Set.indicator_of_notMem ha, ENNReal.toReal_zero, Set.indicator_of_notMem ha]

/-- Total variation norm of `diracBV a` equals `1`. -/
@[simp]
theorem norm_diracBV (a : ℝ) : ‖diracBV a‖ = 1 := by
  rw [MeasureTheory.VectorMeasure.boundedVariationSubmodule.norm_def, diracBV]
  have hvar : ((Measure.dirac a).toSignedMeasure).variation = Measure.dirac a := by
    have hsm : ((Measure.dirac a).toSignedMeasure) = VectorMeasure.dirac a (1 : ℝ) := by
      ext s hs
      rw [Measure.toSignedMeasure_apply_measurable hs, Measure.real, Measure.dirac_apply' a hs]
      by_cases ha : a ∈ s
      · rw [Set.indicator_of_mem ha, Pi.one_apply, ENNReal.toReal_one,
          VectorMeasure.dirac_apply_of_mem hs ha]
      · rw [Set.indicator_of_notMem ha, ENNReal.toReal_zero,
          VectorMeasure.dirac_apply_of_notMem ha]
    rw [hsm, VectorMeasure.variation_dirac]
    simp
  rw [hvar, Measure.real, Measure.dirac_apply_of_mem (mem_univ a)]
  simp

private lemma integrable_signedMeasure_realLineEval_mul (μ : SignedMeasureBV) (u v : H1R) :
    μ.toSignedMeasure.Integrable (fun x ↦ realLineEval u x * realLineEval v x) := by
  have hf_meas : AEStronglyMeasurable (fun x ↦ realLineEval u x * realLineEval v x)
      μ.toSignedMeasure.variation :=
    ((continuous_realLineEval u).mul (continuous_realLineEval v)).aestronglyMeasurable
  refine Integrable.of_bound hf_meas (realLineSupNorm u * realLineSupNorm v)
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_realLineEval_le_realLineSupNorm u x)
    (abs_realLineEval_le_realLineSupNorm v x) (abs_nonneg _) (realLineSupNorm_nonneg u)

/-- Total variation of a signed measure equals the sum of its Jordan positive and negative
variations. -/
theorem posPart_add_negPart_eq_norm (μ : SignedMeasureBV) :
    μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
      μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ = ‖μ‖ := by
  have hvar := SignedMeasure.totalVariation_eq_variation μ.toSignedMeasure
  have hfin_var : IsFiniteMeasure μ.toSignedMeasure.variation := inferInstance
  have hfin_tot : IsFiniteMeasure (SignedMeasure.totalVariation μ.toSignedMeasure) := by
    rwa [hvar]
  have hfin_p : IsFiniteMeasure μ.toSignedMeasure.toJordanDecomposition.posPart :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation μ.toSignedMeasure)
      (Measure.le_add_right le_rfl)
  have hfin_n : IsFiniteMeasure μ.toSignedMeasure.toJordanDecomposition.negPart :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation μ.toSignedMeasure)
      (Measure.le_add_left le_rfl)
  rw [VectorMeasure.boundedVariationSubmodule.norm_def]
  change μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
    μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ =
    μ.toSignedMeasure.variation.real Set.univ
  rw [← hvar, SignedMeasure.totalVariation, measureReal_add_apply]

private lemma abs_integral_signedMeasure_le_sup (μ : SignedMeasureBV) (u v : H1R) :
    |∫ᵛ x, realLineEval u x * realLineEval v x ∂[ContinuousLinearMap.mul ℝ ℝ;
      μ.toSignedMeasure]| ≤ realLineSupNorm u * realLineSupNorm v * ‖μ‖ := by
  have hint := integrable_signedMeasure_realLineEval_mul μ u v
  have hsplit := VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
    μ.toSignedMeasure hint
  have hvar := SignedMeasure.totalVariation_eq_variation μ.toSignedMeasure
  have hfin_var : IsFiniteMeasure μ.toSignedMeasure.variation := inferInstance
  have hfin_tot : IsFiniteMeasure (SignedMeasure.totalVariation μ.toSignedMeasure) := by
    rwa [hvar]
  have hfin_p : IsFiniteMeasure μ.toSignedMeasure.toJordanDecomposition.posPart :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation μ.toSignedMeasure)
      (Measure.le_add_right le_rfl)
  have hfin_n : IsFiniteMeasure μ.toSignedMeasure.toJordanDecomposition.negPart :=
    isFiniteMeasure_of_le (SignedMeasure.totalVariation μ.toSignedMeasure)
      (Measure.le_add_left le_rfl)
  have hp_int : Integrable (fun x ↦ realLineEval u x * realLineEval v x)
      μ.toSignedMeasure.toJordanDecomposition.posPart :=
    hint.mono_measure (by rw [← hvar]; exact Measure.le_add_right le_rfl)
  have hn_int : Integrable (fun x ↦ realLineEval u x * realLineEval v x)
      μ.toSignedMeasure.toJordanDecomposition.negPart :=
    hint.mono_measure (by rw [← hvar]; exact Measure.le_add_left le_rfl)
  have hbd : ∀ x, |realLineEval u x * realLineEval v x| ≤ realLineSupNorm u * realLineSupNorm v :=
    fun x ↦ by
      rw [abs_mul]
      exact mul_le_mul (abs_realLineEval_le_realLineSupNorm u x)
        (abs_realLineEval_le_realLineSupNorm v x) (abs_nonneg _) (realLineSupNorm_nonneg u)
  have hp_le : |∫ x, realLineEval u x * realLineEval v x
      ∂μ.toSignedMeasure.toJordanDecomposition.posPart| ≤
      realLineSupNorm u * realLineSupNorm v *
        μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm
      (fun x ↦ realLineEval u x * realLineEval v x)
      (μ := μ.toSignedMeasure.toJordanDecomposition.posPart)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((integral_mono hp_int.norm (integrable_const _) fun x ↦ by
      simpa only [Real.norm_eq_abs] using hbd x).trans_eq ?_)
    simp [measureReal_def, mul_comm]
  have hn_le : |∫ x, realLineEval u x * realLineEval v x
      ∂μ.toSignedMeasure.toJordanDecomposition.negPart| ≤
      realLineSupNorm u * realLineSupNorm v *
        μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ := by
    have h1 := MeasureTheory.norm_integral_le_integral_norm
      (fun x ↦ realLineEval u x * realLineEval v x)
      (μ := μ.toSignedMeasure.toJordanDecomposition.negPart)
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((integral_mono hn_int.norm (integrable_const _) fun x ↦ by
      simpa only [Real.norm_eq_abs] using hbd x).trans_eq ?_)
    simp [measureReal_def, mul_comm]
  have hsum_real := posPart_add_negPart_eq_norm μ
  rw [hsplit]
  calc |∫ x, realLineEval u x * realLineEval v x
        ∂μ.toSignedMeasure.toJordanDecomposition.posPart -
        ∫ x, realLineEval u x * realLineEval v x
        ∂μ.toSignedMeasure.toJordanDecomposition.negPart|
      ≤ |∫ x, realLineEval u x * realLineEval v x
          ∂μ.toSignedMeasure.toJordanDecomposition.posPart| +
          |∫ x, realLineEval u x * realLineEval v x
          ∂μ.toSignedMeasure.toJordanDecomposition.negPart| := abs_sub _ _
    _ ≤ realLineSupNorm u * realLineSupNorm v *
          μ.toSignedMeasure.toJordanDecomposition.posPart.real Set.univ +
          realLineSupNorm u * realLineSupNorm v *
          μ.toSignedMeasure.toJordanDecomposition.negPart.real Set.univ := add_le_add hp_le hn_le
    _ = realLineSupNorm u * realLineSupNorm v * ‖μ‖ := by rw [← mul_add, hsum_real]

private lemma abs_integral_signedMeasure_le (μ : SignedMeasureBV) (u v : H1R) :
    |∫ᵛ x, realLineEval u x * realLineEval v x ∂[ContinuousLinearMap.mul ℝ ℝ;
      μ.toSignedMeasure]| ≤ 2 * ‖μ‖ * ‖u‖ * ‖v‖ := by
  refine (abs_integral_signedMeasure_le_sup μ u v).trans ?_
  have hu := realLineSupNorm_le_inv_sqrt_two_mul_norm u
  have hv := realLineSupNorm_le_inv_sqrt_two_mul_norm v
  have hinv_sq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  calc realLineSupNorm u * realLineSupNorm v * ‖μ‖
      ≤ ((Real.sqrt 2)⁻¹ * ‖u‖) * ((Real.sqrt 2)⁻¹ * ‖v‖) * ‖μ‖ := by
        gcongr; exact realLineSupNorm_nonneg v
    _ = (1 / 2 : ℝ) * ‖μ‖ * ‖u‖ * ‖v‖ := by
        calc ((Real.sqrt 2)⁻¹ * ‖u‖) * ((Real.sqrt 2)⁻¹ * ‖v‖) * ‖μ‖
            = ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) * ‖μ‖ * ‖u‖ * ‖v‖ := by ring
          _ = (1 / 2 : ℝ) * ‖μ‖ * ‖u‖ * ‖v‖ := by rw [hinv_sq]
    _ ≤ 2 * ‖μ‖ * ‖u‖ * ‖v‖ := by
        have hnn : 0 ≤ ‖μ‖ * ‖u‖ * ‖v‖ :=
          mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        nlinarith

private def ofSignedMeasurePotential (μ : SignedMeasureBV) : PotentialSpace :=
  PotentialSpace.mkOfBound
    (LinearMap.mk₂ ℝ
      (fun u v ↦ ∫ᵛ x, realLineEval u x * realLineEval v x ∂[ContinuousLinearMap.mul ℝ ℝ;
        μ.toSignedMeasure])
      (fun u₁ u₂ v ↦ by
        simp_rw [realLineEval_add, add_mul]
        exact VectorMeasure.integral_fun_add (integrable_signedMeasure_realLineEval_mul μ u₁ v)
          (integrable_signedMeasure_realLineEval_mul μ u₂ v))
      (fun c u v ↦ by
        simp_rw [realLineEval_smul, mul_assoc, VectorMeasure.integral_const_mul]
        rfl)
      (fun u v₁ v₂ ↦ by
        simp_rw [realLineEval_add, mul_add]
        exact VectorMeasure.integral_fun_add (integrable_signedMeasure_realLineEval_mul μ u v₁)
          (integrable_signedMeasure_realLineEval_mul μ u v₂))
      (fun c u v ↦ by
        have heq : (fun x ↦ realLineEval u x * realLineEval (c • v) x) =
            fun x ↦ c * (realLineEval u x * realLineEval v x) := by
          ext x; simp only [realLineEval_smul]; ring
        rw [heq, VectorMeasure.integral_const_mul]; rfl))
    (2 * ‖μ‖) (abs_integral_signedMeasure_le μ)
    (fun u v ↦ by
      simp only [LinearMap.mk₂_apply]
      congr 1
      ext x
      ring)

private lemma ofSignedMeasurePotential_apply (μ : SignedMeasureBV) (u v : H1R) :
    (ofSignedMeasurePotential μ).val u v =
      ∫ᵛ x, realLineEval u x * realLineEval v x ∂[ContinuousLinearMap.mul ℝ ℝ;
        μ.toSignedMeasure] := by
  unfold ofSignedMeasurePotential
  exact PotentialSpace.mkOfBound_apply _ _ _ _ u v

private lemma ofSignedMeasurePotential_add (μ ν : SignedMeasureBV) :
    ofSignedMeasurePotential (μ + ν) =
      ofSignedMeasurePotential μ + ofSignedMeasurePotential ν := by
  apply PotentialSpace.ext
  intro u v
  rw [PotentialSpace.add_apply, ofSignedMeasurePotential_apply, ofSignedMeasurePotential_apply,
    ofSignedMeasurePotential_apply]
  have hadd : (μ + ν).toSignedMeasure = μ.toSignedMeasure + ν.toSignedMeasure := rfl
  rw [hadd]
  exact VectorMeasure.integral_add_vectorMeasure
    (B := ContinuousLinearMap.mul ℝ ℝ)
    (integrable_signedMeasure_realLineEval_mul μ u v)
    (integrable_signedMeasure_realLineEval_mul ν u v)

private lemma ofSignedMeasurePotential_smul (c : ℝ) (μ : SignedMeasureBV) :
    ofSignedMeasurePotential (c • μ) = c • ofSignedMeasurePotential μ := by
  apply PotentialSpace.ext
  intro u v
  rw [PotentialSpace.smul_apply, ofSignedMeasurePotential_apply, ofSignedMeasurePotential_apply]
  have hsmul : (c • μ).toSignedMeasure = c • μ.toSignedMeasure := rfl
  rw [hsmul]
  exact VectorMeasure.integral_smul_vectorMeasure_mul μ.toSignedMeasure c
    (fun x ↦ realLineEval u x * realLineEval v x)

private lemma norm_ofSignedMeasurePotential_le (μ : SignedMeasureBV) :
    ‖ofSignedMeasurePotential μ‖ ≤ 2 * ‖μ‖ :=
  PotentialSpace.norm_mkOfBound_le _ (mul_nonneg zero_le_two (norm_nonneg μ))
    (abs_integral_signedMeasure_le μ) _

/-- Continuous linear embedding $\mathcal{M}_1(\mathbb{R}) \hookrightarrow X$,
identifying $\mu \in \mathcal{M}_1(\mathbb{R})$ with $(u, v) \mapsto \int_{\mathbb{R}} uv\,d\mu$. -/
def ofSignedMeasure : SignedMeasureBV →L[ℝ] PotentialSpace :=
  LinearMap.mkContinuous
    { toFun := ofSignedMeasurePotential
      map_add' := ofSignedMeasurePotential_add
      map_smul' := fun c μ ↦ ofSignedMeasurePotential_smul c μ }
    2 norm_ofSignedMeasurePotential_le

@[simp]
theorem ofSignedMeasure_apply (μ : SignedMeasureBV) (u v : H1R) :
    (ofSignedMeasure μ).val u v =
      ∫ᵛ x, realLineEval u x * realLineEval v x ∂[ContinuousLinearMap.mul ℝ ℝ;
        μ.toSignedMeasure] := by
  rw [ofSignedMeasure, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ofSignedMeasurePotential_apply]

theorem norm_ofSignedMeasure_apply_le (μ : SignedMeasureBV) :
    ‖ofSignedMeasure μ‖ ≤ 2 * ‖μ‖ :=
  norm_ofSignedMeasurePotential_le μ

/-- Sharp bound `|(ofSignedMeasure μ).val u v| ≤ realLineSupNorm u * realLineSupNorm v * ‖μ‖`. -/
theorem abs_ofSignedMeasure_apply_le (μ : SignedMeasureBV) (u v : H1R) :
    |(ofSignedMeasure μ).val u v| ≤ realLineSupNorm u * realLineSupNorm v * ‖μ‖ := by
  rw [ofSignedMeasure_apply]
  exact abs_integral_signedMeasure_le_sup μ u v

/-- The embedding `ofSignedMeasure : SignedMeasureBV →L[ℝ] PotentialSpace` is injective. -/
theorem ofSignedMeasure_injective : Function.Injective ofSignedMeasure := by
  intro μ ν hμν
  have hdiff : ofSignedMeasure (μ - ν) = 0 := by rw [map_sub, hμν, sub_self]
  suffices h0 : μ - ν = 0 from sub_eq_zero.mp h0
  let σ : SignedMeasureBV := μ - ν
  have h_eq_Ioo : ∀ a b : ℚ,
      σ.toSignedMeasure.toJordanDecomposition.posPart (Ioo (a : ℝ) (b : ℝ)) =
        σ.toSignedMeasure.toJordanDecomposition.negPart (Ioo (a : ℝ) (b : ℝ)) := fun a b ↦ by
    rcases le_or_gt b a with hba | hab
    · have hba' : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hba
      simp [Ioo_eq_empty (not_lt.mpr hba')]
    · have hab' : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (half_pos (sub_pos.mpr hab'))
      let δ : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + N₀ + 1)
      let τ : ℕ → ℝ := fun n ↦ (b : ℝ) - δ n
      have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
      have hsep : ∀ n : ℕ, (a : ℝ) + δ n ≤ τ n := fun n ↦ by
        have hle : δ n ≤ 1 / ((N₀ : ℝ) + 1) := by
          dsimp only [δ]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
        dsimp only [τ]; linarith
      have haτ : ∀ n : ℕ, (a : ℝ) ≤ τ n := fun n ↦ by linarith [hδ_pos n, hsep n]
      let φ : ℕ → ℝ → ℝ := fun n ↦ MeasureTheory.smoothBumpCutoff (a : ℝ) (τ n) (δ n) 0
      have h_int_eq : ∀ n : ℕ,
          ∫ x, φ n x ∂σ.toSignedMeasure.toJordanDecomposition.posPart =
            ∫ x, φ n x ∂σ.toSignedMeasure.toJordanDecomposition.negPart := fun n ↦ by
        have hcd : ContDiff ℝ (∞ : WithTop ℕ∞) (φ n) :=
          MeasureTheory.contDiff_smoothBumpCutoff _ _ _ 0
        have hsupp : HasCompactSupport (φ n) :=
          MeasureTheory.hasCompactSupport_smoothBumpCutoff (hδ_pos n) (haτ n) 0
        obtain ⟨u, hu⟩ := exists_h1R_of_contDiff_hasCompactSupport hcd hsupp
        obtain ⟨η, hη⟩ := exists_h1R_plateau hsupp
        have heq0 : (ofSignedMeasure σ).val u η = 0 := by
          dsimp only [σ]; rw [hdiff, PotentialSpace.zero_apply]
        rw [ofSignedMeasure_apply] at heq0
        have hfun : (fun x ↦ realLineEval u x * realLineEval η x) = φ n := by
          ext x
          rw [hu x]
          by_cases hx : x ∈ tsupport (φ n)
          · rw [hη x hx, mul_one]
          · simp [image_eq_zero_of_notMem_tsupport hx]
        rw [hfun] at heq0
        have hint : σ.toSignedMeasure.Integrable (φ n) := by
          have hmeas : AEStronglyMeasurable (φ n) σ.toSignedMeasure.variation :=
            hcd.continuous.aestronglyMeasurable
          refine Integrable.of_bound hmeas 1 (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [MeasureTheory.smoothBumpCutoff_nonneg (hδ_pos n) (hsep n) 0 x],
            MeasureTheory.smoothBumpCutoff_le_one (hδ_pos n) 0 x⟩
        have hsplit := VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart
          σ.toSignedMeasure hint
        exact sub_eq_zero.mp (hsplit.symm.trans heq0)
      have h_lim : ∀ x : ℝ, Tendsto (fun n ↦ φ n x) atTop
          (𝓝 ((Ioo (a : ℝ) (b : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x)) := fun x ↦ by
        by_cases hxa : x ≤ (a : ℝ)
        · rw [indicator_of_notMem (fun hx : x ∈ Ioo (a : ℝ) (b : ℝ) ↦ (not_le.mpr hx.1) hxa)]
          have h0 : ∀ n, φ n x = 0 := fun n ↦
            MeasureTheory.smoothBumpCutoff_of_le (hδ_pos n) (haτ n) 0 hxa
          simp_rw [h0]; exact tendsto_const_nhds
        · by_cases hbx : (b : ℝ) ≤ x
          · rw [indicator_of_notMem (fun hx : x ∈ Ioo (a : ℝ) (b : ℝ) ↦ (not_le.mpr hx.2) hbx)]
            have h0 : ∀ n, φ n x = 0 := fun n ↦
              MeasureTheory.smoothBumpCutoff_of_ge (hδ_pos n) (haτ n) 0
                (by dsimp only [τ]; linarith)
            simp_rw [h0]; exact tendsto_const_nhds
          · have hx_mem : x ∈ Ioo (a : ℝ) (b : ℝ) := ⟨not_le.mp hxa, not_le.mp hbx⟩
            rw [indicator_of_mem hx_mem]
            obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hx_mem.1)
              (sub_pos.mpr hx_mem.2))
            refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
            have hδ_lt : δ n ≤ 1 / ((N : ℝ) + 1) := by
              dsimp only [δ]
              exact one_div_le_one_div_of_le (by positivity) (by
                have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
                linarith)
            have h1 : (a : ℝ) + δ n ≤ x := by linarith [hN.trans_le (min_le_left _ _)]
            have h2 : x ≤ τ n := by dsimp only [τ]; linarith [hN.trans_le (min_le_right _ _)]
            exact (MeasureTheory.smoothBumpCutoff_of_mem_Icc (hδ_pos n) 0 ⟨h1, h2⟩).symm
      have hφ_meas : ∀ n : ℕ, Continuous (φ n) := fun n ↦
        (MeasureTheory.contDiff_smoothBumpCutoff (n := (⊤ : ℕ∞)) _ _ _ 0).continuous
      have hφ_bd : ∀ n : ℕ, ∀ x : ℝ, ‖φ n x‖ ≤ (1 : ℝ) := fun n x ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [MeasureTheory.smoothBumpCutoff_nonneg (hδ_pos n) (hsep n) 0 x],
          MeasureTheory.smoothBumpCutoff_le_one (hδ_pos n) 0 x⟩
      have h_lim_p := tendsto_integral_of_dominated_convergence
        (μ := σ.toSignedMeasure.toJordanDecomposition.posPart) (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hφ_meas n).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Eventually.of_forall (hφ_bd n)) (Eventually.of_forall h_lim)
      have h_lim_n := tendsto_integral_of_dominated_convergence
        (μ := σ.toSignedMeasure.toJordanDecomposition.negPart) (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hφ_meas n).aestronglyMeasurable) (integrable_const 1)
        (fun n ↦ Eventually.of_forall (hφ_bd n)) (Eventually.of_forall h_lim)
      have h_eq_ind : ∫ x, (Ioo (a : ℝ) (b : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
          ∂σ.toSignedMeasure.toJordanDecomposition.posPart =
          ∫ x, (Ioo (a : ℝ) (b : ℝ)).indicator (fun _ ↦ (1 : ℝ)) x
          ∂σ.toSignedMeasure.toJordanDecomposition.negPart :=
        tendsto_nhds_unique h_lim_p (by simpa only [h_int_eq] using h_lim_n)
      simp only [integral_indicator measurableSet_Ioo, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def] at h_eq_ind
      exact (ENNReal.toReal_eq_toReal_iff'
        (measure_ne_top σ.toSignedMeasure.toJordanDecomposition.posPart _)
        (measure_ne_top σ.toSignedMeasure.toJordanDecomposition.negPart _)).mp h_eq_ind
  have h_meas_eq : σ.toSignedMeasure.toJordanDecomposition.posPart =
      σ.toSignedMeasure.toJordanDecomposition.negPart :=
    Real.measure_ext_Ioo_rat h_eq_Ioo
  apply Subtype.ext
  change σ.toSignedMeasure = 0
  rw [← σ.toSignedMeasure.toSignedMeasure_toJordanDecomposition,
    JordanDecomposition.toSignedMeasure]
  ext s hs
  simp [h_meas_eq]

/-- Point-evaluation formula for `diracBV`:
`(ofSignedMeasure (diracBV a)).val u v = u(a) v(a)`. -/
theorem ofSignedMeasure_diracBV (a : ℝ) (u v : H1R) :
    (ofSignedMeasure (diracBV a)).val u v = realLineEval u a * realLineEval v a := by
  rw [ofSignedMeasure_apply, diracBV, SignedMeasureBV.toSignedMeasure,
    VectorMeasure.integral_mul_toSignedMeasure, integral_dirac _ a]

/-- Embed `V : Lp ℝ 1 volume` into `SignedMeasureBV` via `volume.withDensityᵥ`. -/
def lpOneToSignedMeasure (V : Lp ℝ 1 (volume : Measure ℝ)) : SignedMeasureBV :=
  ⟨(volume : Measure ℝ).withDensityᵥ (V : ℝ → ℝ), by
    rw [MeasureTheory.VectorMeasure.boundedVariationSubmodule_eq_top_of_rclike]
    trivial⟩

/-- Total variation norm of `lpOneToSignedMeasure V` equals `‖V‖_{L¹(ℝ)}`. -/
theorem norm_lpOneToSignedMeasure (V : Lp ℝ 1 (volume : Measure ℝ)) :
    ‖lpOneToSignedMeasure V‖ = ‖V‖ := by
  have hint : Integrable (V : ℝ → ℝ) (volume : Measure ℝ) :=
    memLp_one_iff_integrable.mp (Lp.memLp V)
  rw [VectorMeasure.boundedVariationSubmodule.norm_def, lpOneToSignedMeasure, measureReal_def,
    VectorMeasure.variation_withDensityᵥ_univ hint, Lp.norm_def,
    eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable V)]

/-- Compatibility of `L^1(ℝ) ↪ X` and `L^1(ℝ) ↪ ℳ₁(ℝ) ↪ X`. -/
theorem ofLp_one_eq_ofSignedMeasure (V : Lp ℝ 1 (volume : Measure ℝ)) :
    ofLp 1 V = ofSignedMeasure (lpOneToSignedMeasure V) := by
  apply PotentialSpace.ext
  intro u v
  have hint : Integrable (V : ℝ → ℝ) (volume : Measure ℝ) :=
    memLp_one_iff_integrable.mp (Lp.memLp V)
  rw [ofLp_apply, ofSignedMeasure_apply, lpOneToSignedMeasure, SignedMeasureBV.toSignedMeasure,
    VectorMeasure.integral_mul_withDensityᵥ hint]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  ring

end Papers.arxiv_2405_00730
