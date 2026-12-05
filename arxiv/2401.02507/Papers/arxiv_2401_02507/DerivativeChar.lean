module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2401_02507.BergmanSpaces
public import Papers.arxiv_2401_02507.DerivativeCharCauchy
public import Papers.arxiv_2401_02507.HilbertOperatorLp

import PaperLib.Analysis.Interpolation.MixedLp
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Derivative Characterization of Weighted Mixed-Norm Bergman Spaces

Formalization of Section 4.2 (`\label{thm:derivcharact}`, `ll. 555–587`) of Jean-Marcel Tanoh Dje,
Felix Ofori, and Benoît F. Sehba, *Boundedness of the Bergman projection on some weighted mixed
norm Lebesgue spaces of the upper-half space* (`arXiv:2401.02507v1`,
`main.tex`), together with the repaired equivalence under vertical
decay at infinity (see `DerivativeCharCauchy` for the constant-function counterexample $f(z) = 1$
and interior Cauchy estimates).

## Main declarations

* `exists_pointwise_bound_mixedBergman`, `antitoneOn_slice_eLpNorm`:
  pointwise growth (`prop:basicineq` (i)) and monotonicity of the horizontal $L^p$ slice norm
  $y \mapsto \|f(\cdot + iy)\|_{L^p(\mathbb{R})}$ (`ll. 570–571`) for
  $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$.
* `slice_eLpNorm_im_mul_deriv_le`, `memProdLp_im_mul_deriv_of_memMixedBergman`:
  direction `(a) ⇒ (b)` (`ll. 565–575`).
* `enorm_le_setLIntegral_deriv_Ioi`, `memMixedBergman_of_memProdLp_im_mul_deriv`,
  `memMixedBergman_iff_memProdLp_im_mul_deriv`:
  repaired direction `(b) ⇒ (a)` and full equivalence under vertical decay at infinity
  (`ll. 580–587`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.02507v1`):
* Section 4.2 (`ll. 555–587`): `\label{thm:derivcharact}`.

## Formalization Notes

In `main.tex` (`arXiv:2401.02507v1`, Theorem `thm:derivcharact`,
`ll. 557–563`), the equivalence between $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ and
$x + iy \mapsto y f'(x + iy) \in L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ is stated for an
arbitrary holomorphic function $f$ on $\mathbb{C}_+$ without a decay or normalization condition
at infinity. Taking the constant function $f(z) = 1$ (`exists_counterexample_derivcharact_constant`
in `DerivativeCharCauchy`) gives $y f'(x + iy) = 0 \in L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$
while $1 \notin A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. Adding the vertical vanishing condition
$\lim_{y \to \infty} f(x + iy) = 0$ for all $x \in \mathbb{R}$ restores the equivalence
(`memMixedBergman_iff_memProdLp_im_mul_deriv`).
-/

@[expose] public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 3. Necessity:
$A^{p,q}_{\omega^k, \alpha}(\mathbb{C}_+) \subseteq
\mathcal{D}^{p,q}_{\omega^k, \alpha}(\mathbb{C}_+)$ -/

section Necessity

/-- **Pointwise bound for $A^{p,q}_{\omega^k, \alpha}(\mathbb{C}_+)$ (`prop:basicineq` (i))**:
for $1 \le p, q < \infty$, $\alpha > -1$, and $f \in A^{p,q}_{\omega^k, \alpha}(\mathbb{C}_+)$,
$|f(x + iy)| \lesssim \|f\|_{A^{p,q}_{\omega^k,\alpha}}
(\mathcal{T}_\Phi^{\vec{\varepsilon}}(y))^{-k/q} y^{-(1+\alpha)/q - 1/p}$
for all $y > 0$ and $x \in \mathbb{R}$. -/
theorem exists_pointwise_bound_mixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ)
    {f : ℂ → ℂ} (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y x : ℝ), 0 < y →
      ‖f (uhpCoord (y, x))‖ ≤
        C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p)) := by
  let Ω : ℝ → ℝ := fun y ↦ (weightOmega Φ ε y) ^ k
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqe0 : qe ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hqetop : qe ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : qe.toReal = q := ENNReal.toReal_ofReal hq0.le
  obtain ⟨Cw, hCw1, hCw⟩ := weightOmega_comparable_Ioo hΦ
  let C_Ω : ℝ := max (Cw ^ k) (Cw ^ (-k))
  have hC_Ωpos : 0 < C_Ω :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hCw1) k) (le_max_left _ _)
  let C_α : ℝ := max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (-α))
  have hC_αpos : 0 < C_α :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos zero_lt_two α) (le_max_left _ _)
  let Mf : ℝ := ENNReal.toReal (eMixedUhNorm Ω α p q f)
  have hMf_lt : eMixedUhNorm Ω α p q f < ∞ := (MeasureTheory.memProdLp_iff.mp hf.2).2
  let C : ℝ := (32 / Real.pi) * (C_Ω * C_α) ^ (1 / q) * Mf
  refine ⟨C, by positivity, fun y x hy ↦ ?_⟩
  have hbox := norm_le_disk_average_box hf.1 (y := y) (x := x) (r := y / 4)
    (by linarith) (by linarith)
  let Ix : Set ℝ := Set.Ioo (x - y / 4) (x + y / 4)
  let Iv : Set ℝ := Set.Ioo (y - y / 4) (y + y / 4)
  have hIx_vol : volume Ix = ENNReal.ofReal (y / 2) := by
    dsimp [Ix]; rw [Real.volume_Ioo]; congr 1; ring
  have hIv_vol : volume Iv = ENNReal.ofReal (y / 2) := by
    dsimp [Iv]; rw [Real.volume_Ioo]; congr 1; ring
  let Sp : ℝ → ℝ≥0∞ := fun v ↦ eLpNorm (fun u : ℝ ↦ f (uhpCoord (v, u))) pe volume
  have hinner_u : ∀ v ∈ Iv,
      (∫⁻ u in Ix, ‖f (uhpCoord (v, u))‖ₑ) ≤ Sp v * ENNReal.ofReal (y ^ (1 - 1 / p)) := by
    intro v hv
    have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
    refine (setLIntegral_enorm_le_eLpNorm measurableSet_Ioo hp
      (aestronglyMeasurable_uhpCoord_slice hf.1 (by linarith [hv.1]))).trans
      (mul_le_mul_of_nonneg_left ?_ bot_le)
    rw [hIx_vol]
    exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith : y / 2 ≤ y))
      hexp_nn).trans_eq (ENNReal.ofReal_rpow_of_nonneg hy.le hexp_nn)
  have hmeas_Sp_Ioi : AEMeasurable Sp (volume.restrict (Set.Ioi 0)) := by
    refine aemeasurable_slice_eLpNorm_of_continuousOn hp0
      (by
        rw [Measure.restrict_apply measurableSet_Ioi.compl, Set.compl_inter_self, measure_empty]) ?_
    exact hf.1.continuousOn.comp continuous_uhpCoord.continuousOn
      fun _ hv ↦ uhpCoord_mem_upperHalfPlaneSet hv
  have hmeas_Sp : AEMeasurable Sp (volume.restrict Iv) :=
    hmeas_Sp_Ioi.mono_measure (Measure.restrict_mono (fun v (hv : v ∈ Iv) ↦ by
      have hv1 : y - y / 4 < v := (Set.mem_Ioo.mp hv).1; change 0 < v; linarith) le_rfl)
  let scale : ℝ := (C_Ω * C_α) * ((weightOmega Φ ε y) ^ (-k) * y ^ (-α))
  have hscale_pos : 0 < scale := mul_pos (mul_pos hC_Ωpos hC_αpos)
    (mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε y) _) (Real.rpow_pos_of_pos hy _))
  have hwt_lo : ∀ v ∈ Iv, (1 : ℝ≥0∞) ≤ ENNReal.ofReal scale * ENNReal.ofReal (Ω v * v ^ α) := by
    intro v hv
    have hv1 : y - y / 4 < v := (Set.mem_Ioo.mp hv).1
    have hv2 : v < y + y / 4 := (Set.mem_Ioo.mp hv).2
    have hvpos : 0 < v := by linarith
    rw [← ENNReal.ofReal_mul hscale_pos.le, ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hvw1, hvw2⟩ := hCw ε (y := y) (v := v) hy ⟨by linarith, by linarith⟩
    have hw_lo := rpow_le_of_comparable (weightOmega_pos Φ ε y) (weightOmega_pos Φ ε v)
      hCw1 hvw1 hvw2 k
    have hv_lo := rpow_le_of_comparable hy hvpos one_le_two (by linarith) (by linarith) α
    have hprod : (weightOmega Φ ε y) ^ k * y ^ α ≤ (C_Ω * C_α) * (Ω v * v ^ α) :=
      (mul_le_mul hw_lo hv_lo (Real.rpow_nonneg hy.le α)
        (mul_nonneg hC_Ωpos.le (Real.rpow_nonneg (weightOmega_pos Φ ε v).le k))).trans_eq (by ring)
    have hinv1 : (weightOmega Φ ε y) ^ (-k) * (weightOmega Φ ε y) ^ k = 1 := by
      rw [← Real.rpow_add (weightOmega_pos Φ ε y), neg_add_cancel, Real.rpow_zero]
    have hinv2 : y ^ (-α) * y ^ α = 1 := by
      rw [← Real.rpow_add hy, neg_add_cancel, Real.rpow_zero]
    calc (1 : ℝ) = ((weightOmega Φ ε y) ^ (-k) * (weightOmega Φ ε y) ^ k) *
            (y ^ (-α) * y ^ α) := by rw [hinv1, hinv2, mul_one]
      _ = ((weightOmega Φ ε y) ^ (-k) * y ^ (-α)) * ((weightOmega Φ ε y) ^ k * y ^ α) := by ring
      _ ≤ ((weightOmega Φ ε y) ^ (-k) * y ^ (-α)) * ((C_Ω * C_α) * (Ω v * v ^ α)) :=
          mul_le_mul_of_nonneg_left hprod (mul_nonneg
            (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _) (Real.rpow_nonneg hy.le _))
      _ = scale * (Ω v * v ^ α) := by dsimp [scale]; ring
  have hLq_v : (∫⁻ v in Iv, (Sp v) ^ qe.toReal) ^ (1 / qe.toReal) ≤
      ENNReal.ofReal ((C_Ω * C_α) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
        y ^ (-α / q)) * eMixedUhNorm Ω α p q f := by
    have hlin_v : (∫⁻ v in Iv, (Sp v) ^ qe.toReal) ≤
        ENNReal.ofReal scale * (eMixedUhNorm Ω α p q f) ^ qe.toReal := by
      have hnorm_q : (∫⁻ v in Set.Ioi 0, ENNReal.ofReal (Ω v * v ^ α) * (Sp v) ^ qe.toReal) =
          (eMixedUhNorm Ω α p q f) ^ qe.toReal := by
        rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def,
          eLpNorm_eq_eLpNorm' hqe0 hqetop, eLpNorm'_eq_lintegral_eNorm]
        · rw [← ENNReal.rpow_mul, one_div_mul_cancel (by rw [hq_real]; exact hq0.ne'),
            ENNReal.rpow_one]
          change (∫⁻ v in Set.Ioi 0, (lineWeightDensity Φ ε k α * fun v ↦ (Sp v) ^ qe.toReal) v) = _
          rw [← lintegral_withDensity_eq_lintegral_mul₀
            (aemeasurable_lineWeightDensity hΦ.isGrowthFunction ε k α)
            (hmeas_Sp_Ioi.pow_const qe.toReal), uhpVerticalMeasure_def]; rfl
        · exact (hmeas_Sp_Ioi.mono_ac (withDensity_absolutelyContinuous _ _)).aestronglyMeasurable
      calc (∫⁻ v in Iv, (Sp v) ^ qe.toReal)
          ≤ ∫⁻ v in Iv, ENNReal.ofReal scale * ENNReal.ofReal (Ω v * v ^ α) * (Sp v) ^ qe.toReal :=
            setLIntegral_mono' measurableSet_Ioo fun v hv ↦ by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right (hwt_lo v hv) bot_le
        _ ≤ ENNReal.ofReal scale *
              ∫⁻ v in Set.Ioi 0, ENNReal.ofReal (Ω v * v ^ α) * (Sp v) ^ qe.toReal := by
            rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine (setLIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by ring).trans_le
              (lintegral_mono_set fun v (hv : v ∈ Iv) ↦ ?_)
            have hv1 : y - y / 4 < v := (Set.mem_Ioo.mp hv).1; change 0 < v; linarith
        _ = ENNReal.ofReal scale * (eMixedUhNorm Ω α p q f) ^ qe.toReal := by rw [hnorm_q]
    refine (ENNReal.rpow_le_rpow hlin_v (by positivity)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel (by rw [hq_real]; exact hq0.ne'), ENNReal.rpow_one, hq_real,
      ENNReal.ofReal_rpow_of_pos hscale_pos]
    congr 2
    have hw_nn : 0 ≤ (weightOmega Φ ε y) ^ (-k) := Real.rpow_nonneg (weightOmega_pos Φ ε y).le _
    have hy_nn : 0 ≤ y ^ (-α) := Real.rpow_nonneg hy.le _
    rw [show scale = (C_Ω * C_α) * ((weightOmega Φ ε y) ^ (-k) * y ^ (-α)) from rfl,
      Real.mul_rpow (by positivity) (mul_nonneg hw_nn hy_nn), Real.mul_rpow hw_nn hy_nn,
      ← Real.rpow_mul (weightOmega_pos Φ ε y).le, ← Real.rpow_mul hy.le, ← mul_assoc]
    congr 1; · congr 1; congr 1; ring
    · congr 1; ring
  have houter_v : (∫⁻ v in Iv, Sp v) ≤
      ENNReal.ofReal ((C_Ω * C_α) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
        y ^ (-α / q + (1 - 1 / q))) * eMixedUhNorm Ω α p q f := by
    rcases eq_or_lt_of_le hq with rfl | hq1
    · simpa [qe, hq_real] using hLq_v
    let qe' : ℝ≥0∞ := qe.conjExponent
    have hqqe' := ENNReal.HolderConjugate.conjExponent (ENNReal.one_lt_ofReal.mpr hq1).le
    have hq_conj : qe.toReal.HolderConjugate qe'.toReal := hqqe'.toReal (by rwa [hq_real])
    have hexp_q : 1 / qe'.toReal = 1 - 1 / q := by
      have hsum := hq_conj.inv_add_inv_eq_one
      rw [hq_real] at hsum; simp only [one_div] at *; linarith
    have hexp_q_nn : 0 ≤ 1 - 1 / q := sub_nonneg.mpr ((div_le_one hq0).mpr hq)
    have hLq_eq : (∫⁻ _ in Iv, ‖(1 : ℝ)‖ₑ ^ qe'.toReal) ^ (1 / qe'.toReal) ≤
        ENNReal.ofReal (y ^ (1 - 1 / q)) := by
      simp only [eNorm_one, ENNReal.one_rpow, lintegral_const, Measure.restrict_apply_univ,
        one_mul, hIv_vol, hexp_q]
      exact (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (by linarith : y / 2 ≤ y))
        hexp_q_nn).trans_eq (ENNReal.ofReal_rpow_of_nonneg hy.le hexp_q_nn)
    rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun v ↦ Sp v * ‖(1 : ℝ)‖ₑ) fun _ _ ↦ by simp]
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict Iv) hq_conj
      hmeas_Sp (aemeasurable_const (b := ‖(1 : ℝ)‖ₑ))).trans
      ((mul_le_mul' hLq_v hLq_eq).trans_eq ?_)
    have hc1 : 0 ≤ (C_Ω * C_α) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) * y ^ (-α / q) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hC_Ωpos.le hC_αpos.le) _)
        (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)) (Real.rpow_nonneg hy.le _)
    rw [mul_right_comm, ← ENNReal.ofReal_mul hc1]
    congr 2; rw [mul_assoc, mul_assoc, ← Real.rpow_add hy, ← mul_assoc]
  have henorm_box : ‖f (uhpCoord (y, x))‖ₑ ≤
      ENNReal.ofReal (32 / (Real.pi * y ^ 2)) *
        ∫⁻ v in Iv, ∫⁻ u in Ix, ‖f (uhpCoord (v, u))‖ₑ := by
    have hint_prod := integrableOn_norm_uhpCoord_box hf.1 (by linarith : 0 < y - y / 4)
      (b := y + y / 4) (c := x - y / 4) (d := x + y / 4)
    rw [IntegrableOn, ← Measure.prod_restrict] at hint_prod
    have hbox_e : ‖f (uhpCoord (y, x))‖ₑ ≤
        ENNReal.ofReal ((32 / (Real.pi * y ^ 2)) *
          ∫ v in Iv, ∫ u in Ix, ‖f (uhpCoord (v, u))‖) := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbox.trans_eq (by
        rw [show 2 / (Real.pi * (y / 4) ^ 2) = 32 / (Real.pi * y ^ 2) by ring]))
    refine hbox_e.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ← setLIntegral_ofReal_nonneg measurableSet_Ioo hint_prod.integral_prod_left fun _ _ ↦
        setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
    have hint_u : IntegrableOn (fun u : ℝ ↦ ‖f (uhpCoord (v, u))‖) Ix :=
      ((hf.1.continuousOn.comp_continuous (continuous_uhpCoord_slice v)
        fun u ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (v, u))
          (by linarith [hv.1])).norm.continuousOn.integrableOn_Icc).mono_set
        Set.Ioo_subset_Icc_self
    rw [← setLIntegral_ofReal_nonneg measurableSet_Ioo hint_u fun _ _ ↦ norm_nonneg _]
    exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ofReal_norm _
  have hdouble : (∫⁻ v in Iv, ∫⁻ u in Ix, ‖f (uhpCoord (v, u))‖ₑ) ≤
      (∫⁻ v in Iv, Sp v) * ENNReal.ofReal (y ^ (1 - 1 / p)) := by
    rw [mul_comm, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioo fun v hv ↦ (hinner_u v hv).trans_eq (mul_comm _ _)
  have hfinal_e : ‖f (uhpCoord (y, x))‖ₑ ≤
      ENNReal.ofReal (C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p))) := by
    refine (henorm_box.trans (mul_le_mul_of_nonneg_left
      (hdouble.trans (mul_le_mul_of_nonneg_right houter_v bot_le)) bot_le)).trans_eq ?_
    have ha_nn : 0 ≤ (C_Ω * C_α) ^ (1 / q) * (weightOmega Φ ε y) ^ (-k / q) *
        y ^ (-α / q + (1 - 1 / q)) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hC_Ωpos.le hC_αpos.le) _)
        (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)) (Real.rpow_nonneg hy.le _)
    rw [(ENNReal.ofReal_toReal hMf_lt.ne).symm, ← ENNReal.ofReal_mul ha_nn,
      ← ENNReal.ofReal_mul (mul_nonneg ha_nn ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 32 / (Real.pi * y ^ 2))]
    congr 1
    have hy2 : (32 / (Real.pi * y ^ 2)) = (32 / Real.pi) * y ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hy.le, Real.rpow_two]; ring
    have hypow : y ^ (-2 : ℝ) * y ^ (-α / q + (1 - 1 / q)) * y ^ (1 - 1 / p) =
        y ^ (-(1 + α) / q - 1 / p) := by
      rw [← Real.rpow_add hy, ← Real.rpow_add hy]; congr 1; ring
    dsimp [C]; rw [hy2, ← hypow]; ring
  have hpow_nn : 0 ≤ (weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p) :=
    mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _) (Real.rpow_nonneg hy.le _)
  rw [← ofReal_norm] at hfinal_e
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) hpow_nn)).mp hfinal_e

private lemma tendsto_im_atTop_uniform_zero {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f) :
    ∀ η : ℝ, 0 < η → ∃ Y : ℝ, 1 ≤ Y ∧ ∀ {y x : ℝ}, Y ≤ y → ‖f (uhpCoord (y, x))‖ < η := by
  intro η hη
  obtain ⟨C, hC0, hpt⟩ := exists_pointwise_bound_mixedBergman hΦ hp hq ε k hf
  obtain ⟨Cw0, hCw0, hlog⟩ := weightOmega_le_one_add_posLog hΦ
  have hα1 : 0 < 1 + α := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let γ : ℝ := (1 + α) / q + 1 / p
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let δ : ℝ := γ / (2 * (|k / q| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let B : ℝ := max ((Cw0 * (1 + 1 / δ)) ^ (-k / q)) 1
  have hB1 : 1 ≤ B := le_max_right _ _
  have hBpos : 0 < B := zero_lt_one.trans_le hB1
  have hbound1 : ∀ {y x : ℝ}, 1 ≤ y → ‖f (uhpCoord (y, x))‖ ≤ (C * B) * y ^ (-γ / 2) := by
    intro y x hy1
    have hy : 0 < y := zero_lt_one.trans_le hy1
    have hw_log : weightOmega Φ ε y ≤ Cw0 * (1 + Real.log y) := by
      refine (hlog ε y hy).trans (mul_le_mul_of_nonneg_left ?_ hCw0.le)
      rw [max_eq_right (Real.log_nonpos (inv_nonneg.mpr hy.le) (inv_le_one_of_one_le₀ hy1)),
        max_eq_left (Real.log_nonneg hy1), add_zero]
    have hlog_pow : Real.log y ≤ y ^ δ / δ := by
      refine (le_div_iff₀' hδ).mpr ?_; rw [← Real.log_rpow hy δ]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy δ)).trans (by linarith)
    have hw_pow : weightOmega Φ ε y ≤ (Cw0 * (1 + 1 / δ)) * y ^ δ := by
      rw [mul_assoc]; refine hw_log.trans (mul_le_mul_of_nonneg_left ?_ hCw0.le)
      have hyδ1 : 1 ≤ y ^ δ := Real.one_le_rpow hy1 hδ.le
      rw [add_mul, one_mul, one_div_mul_eq_div]; linarith
    have hw_kq : (weightOmega Φ ε y) ^ (-k / q) ≤ B * y ^ (γ / 2) := by
      rcases le_or_gt 0 (-k / q) with hkq | hkq
      · have h1 := Real.rpow_le_rpow (weightOmega_pos Φ ε y).le hw_pow hkq
        have hexp : δ * (-k / q) ≤ γ / 2 := by
          have h2 : δ * (-k / q) ≤ δ * |k / q| :=
            mul_le_mul_of_nonneg_left ((neg_div q k ▸ (abs_neg (k / q)).symm) ▸ le_abs_self _) hδ.le
          refine h2.trans ?_; dsimp [δ]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
          have h3 : γ * |k / q| ≤ γ * (|k / q| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hγ.le
          linarith
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hy.le _), ← Real.rpow_mul hy.le] at h1
        exact h1.trans (mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le hy1 hexp) (Real.rpow_nonneg hy.le _) hBpos.le)
      · exact ((Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_weightOmega Φ ε y) hkq.le).trans_eq
          (Real.one_rpow _)).trans ((le_mul_of_one_le_left zero_le_one hB1).trans
          (mul_le_mul_of_nonneg_left (Real.one_le_rpow hy1 (half_pos hγ).le) hBpos.le))
    refine (hpt (y := y) (x := x) hy).trans ?_
    calc C * ((weightOmega Φ ε y) ^ (-k / q) * y ^ (-(1 + α) / q - 1 / p))
        ≤ C * ((B * y ^ (γ / 2)) * y ^ (-γ)) :=
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw_kq
            (Real.rpow_nonneg hy.le _)) hC0).trans_eq (by congr 3; dsimp [γ]; ring)
      _ = (C * B) * y ^ (-γ / 2) := by
          rw [mul_assoc B, ← Real.rpow_add hy, ← mul_assoc]; congr 2; ring
  have htend : Tendsto (fun y : ℝ ↦ (C * B) * y ^ (-γ / 2)) atTop (nhds 0) := by
    simpa [neg_div, mul_zero] using
      (tendsto_rpow_neg_atTop (by linarith : 0 < γ / 2)).const_mul (C * B)
  obtain ⟨Y, hY_lt, hY1⟩ := ((htend.eventually (gt_mem_nhds hη)).and
    (eventually_ge_atTop (1 : ℝ))).exists
  refine ⟨Y, hY1, fun {y x} hyY ↦ (hbound1 (hY1.trans hyY)).trans_lt ?_⟩
  exact (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hY1) hyY (by linarith))
    (mul_nonneg hC0 hBpos.le)).trans_lt hY_lt

private lemma exists_bdd_uhpCoord_ge {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f)
    {a : ℝ} (ha : 0 < a) :
    ∃ M : ℝ, 0 < M ∧ ∀ {y x : ℝ}, a ≤ y → ‖f (uhpCoord (y, x))‖ ≤ M := by
  obtain ⟨Y, _, hY⟩ := tendsto_im_atTop_uniform_zero hΦ hα hp hq ε k hf 1 zero_lt_one
  obtain ⟨C, hC0, hpt⟩ := exists_pointwise_bound_mixedBergman hΦ hp hq ε k hf
  obtain ⟨Cw0, hCw0, hlog⟩ := weightOmega_le_one_add_posLog hΦ
  have hα1 : 0 < 1 + α := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  let γ : ℝ := (1 + α) / q + 1 / p
  have hγ : 0 < γ := by dsimp [γ]; positivity
  let W : ℝ := Cw0 * (1 + max (Real.log a⁻¹) 0 + max (Real.log Y) 0)
  let M : ℝ := max 1 (C * (max (W ^ (-k / q)) 1 * a ^ (-γ)))
  refine ⟨M, zero_lt_one.trans_le (le_max_left _ _), fun {y x} hya ↦ ?_⟩
  rcases le_or_gt Y y with hyY | hyY
  · exact (hY hyY).le.trans (le_max_left _ _)
  · have hy : 0 < y := ha.trans_le hya
    have hwW : weightOmega Φ ε y ≤ W := by
      refine (hlog ε y hy).trans (mul_le_mul_of_nonneg_left ?_ hCw0.le)
      linarith [max_le_max_right 0 (Real.log_le_log (inv_pos.mpr hy) (inv_anti₀ ha hya)),
        max_le_max_right 0 (Real.log_le_log hy hyY.le)]
    have hw_pow : (weightOmega Φ ε y) ^ (-k / q) ≤ max (W ^ (-k / q)) 1 := by
      rcases le_or_gt 0 (-k / q) with hkq | hkq
      · exact (Real.rpow_le_rpow (weightOmega_pos Φ ε y).le hwW hkq).trans (le_max_left _ _)
      · exact ((Real.rpow_le_rpow_of_nonpos zero_lt_one (one_le_weightOmega Φ ε y) hkq.le).trans_eq
          (Real.one_rpow _)).trans (le_max_right _ _)
    have hy_pow : y ^ (-(1 + α) / q - 1 / p) ≤ a ^ (-γ) := by
      rw [show -(1 + α) / q - 1 / p = -γ by dsimp [γ]; ring]
      exact Real.rpow_le_rpow_of_nonpos ha hya (by linarith)
    refine (hpt (y := y) (x := x) hy).trans ((mul_le_mul_of_nonneg_left (mul_le_mul hw_pow hy_pow
      (Real.rpow_nonneg hy.le _) (zero_le_one.trans (le_max_right _ _))) hC0).trans
      (le_max_right _ _))

private lemma differentiableOn_shift_integral {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    {y₁ M Mg : ℝ} (hy₁0 : 0 < y₁) (hMpos : 0 < M)
    (hM : ∀ {y x : ℝ}, y₁ / 2 ≤ y → ‖f (uhpCoord (y, x))‖ ≤ M)
    (hderiv_bdd : ∀ {w : ℂ}, 3 * y₁ / 4 ≤ w.im → ‖deriv f w‖ ≤ (4 / y₁) * M)
    {g : ℝ → ℂ} (hg_inf : MemLp g ∞ volume) (hMg_ae : ∀ᵐ x ∂volume, ‖g x‖ ≤ Mg) (N : ℕ) :
    DifferentiableOn ℂ
      (fun z ↦ ∫ x in Set.Icc (-(N : ℝ)) (N : ℝ),
        f (z + (x : ℂ)) * starRingEnd ℂ ((Set.Icc (-(N : ℝ)) (N : ℝ)).indicator g x))
      {z : ℂ | 3 * y₁ / 4 < z.im} := by
  intro z₀ hz₀
  have hz₀' : 3 * y₁ / 4 < z₀.im := hz₀
  let r₀ : ℝ := (z₀.im - 3 * y₁ / 4) / 2
  have hr₀ : 0 < r₀ := by dsimp [r₀]; linarith
  have hzim_ball : ∀ {z : ℂ}, z ∈ Metric.ball z₀ r₀ → 3 * y₁ / 4 < z.im := by
    intro z hz; rw [Metric.mem_ball, Complex.dist_eq] at hz
    have him_lt : |z.im - z₀.im| < r₀ := by
      simpa [Complex.sub_im] using (Complex.abs_im_le_norm (z - z₀)).trans_lt hz
    rw [abs_lt] at him_lt; dsimp [r₀] at him_lt; linarith
  have hI_fin : volume (Set.Icc (-(N : ℝ)) (N : ℝ)) ≠ ∞ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  let gN : ℝ → ℂ := (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator g
  have hgN_aes : AEStronglyMeasurable (fun x : ℝ ↦ starRingEnd ℂ (gN x)) volume :=
    (hg_inf.aestronglyMeasurable.indicator measurableSet_Icc).star
  have hMg0 : 0 ≤ Mg := by
    obtain ⟨x₀, hx₀⟩ := hMg_ae.exists; exact (norm_nonneg (g x₀)).trans hx₀
  have hgN_bound : ∀ {x : ℝ}, ‖g x‖ ≤ Mg → ‖gN x‖ ≤ Mg := fun {x} hx ↦ by
    by_cases hxm : x ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
    · simpa [gN, hxm] using hx
    · simp only [gN, Set.indicator_of_notMem hxm, norm_zero]; exact hMg0
  have hdiff_at := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z x ↦ f (z + (x : ℂ)) * starRingEnd ℂ (gN x))
    (F' := fun z x ↦ deriv f (z + (x : ℂ)) * starRingEnd ℂ (gN x))
    (s := Metric.ball z₀ r₀) (μ := volume.restrict (Set.Icc (-(N : ℝ)) (N : ℝ)))
    (Metric.ball_mem_nhds z₀ hr₀)
    (eventually_of_mem (Metric.ball_mem_nhds z₀ hr₀) fun z hz ↦ ?_) ?_ ?_ ?_
    (integrableOn_const (C := ((4 / y₁) * M) * Mg) hI_fin) ?_).2
  · exact hdiff_at.differentiableAt.differentiableWithinAt
  · have hzim := hzim_ball hz
    exact ((hf.continuousOn.comp_continuous (continuous_const.add Complex.continuous_ofReal)
      fun x ↦ by change 0 < (z + (x : ℂ)).im; simp; linarith).aestronglyMeasurable.mul
      hgN_aes).restrict
  · have hcf : Continuous (fun x : ℝ ↦ f (z₀ + (x : ℂ))) :=
      hf.continuousOn.comp_continuous (continuous_const.add Complex.continuous_ofReal)
        fun x ↦ by change 0 < (z₀ + (x : ℂ)).im; simp; linarith
    refine Integrable.mono' (g := fun _ : ℝ ↦ M * Mg) (integrableOn_const hI_fin)
      (hcf.aestronglyMeasurable.mul hgN_aes).restrict ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mpr (hMg_ae.mono fun _ h _ ↦ h)] with x hx
    rw [norm_mul, RCLike.norm_conj, ← uhpCoord_im_re (z₀ + (x : ℂ))]
    exact mul_le_mul (hM (by simp; linarith)) (hgN_bound hx) (norm_nonneg _) hMpos.le
  · have hcd : Continuous (fun x : ℝ ↦ deriv f (z₀ + (x : ℂ))) :=
      (hf.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.comp_continuous
        (continuous_const.add Complex.continuous_ofReal)
        fun x ↦ by change 0 < (z₀ + (x : ℂ)).im; simp; linarith
    exact (hcd.aestronglyMeasurable.mul hgN_aes).restrict
  · filter_upwards [(ae_restrict_iff' measurableSet_Icc).mpr (hMg_ae.mono fun _ h _ ↦ h)]
      with x hx z hz
    rw [norm_mul, RCLike.norm_conj]
    exact mul_le_mul (hderiv_bdd (by simpa using (hzim_ball hz).le)) (hgN_bound hx)
      (norm_nonneg _) (mul_nonneg (div_nonneg (by norm_num) hy₁0.le) hMpos.le)
  · refine Filter.Eventually.of_forall fun x z hz ↦ ?_
    have hzim := hzim_ball hz
    have hmem : z + (x : ℂ) ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < (z + (x : ℂ)).im; simp; linarith
    simpa using ((hf.differentiableAt
      (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hmem)).hasDerivAt.comp
      z ((hasDerivAt_id z).add_const (x : ℂ))).mul_const (starRingEnd ℂ (gN x))

/-- Horizontal $L^p(\mathbb{R})$ slice monotonicity (`ll. 570–571`): for $1 \le p, q < \infty$,
$\alpha > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, and
$f \in A^{p,q}_{\omega^k, \alpha}(\mathbb{C}_+)$, the slice norm
$v \mapsto \|f(\cdot + iv)\|_{L^p(\mathbb{R})}$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_slice_eLpNorm {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f) :
    AntitoneOn
      (fun v : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (v, x))) (ENNReal.ofReal p) volume)
      (Set.Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy₁₂
  have hy₁0 : 0 < y₁ := hy₁
  have hy₂0 : 0 < y₂ := hy₂
  rcases eq_or_lt_of_le hy₁₂ with rfl | hy_lt
  · exact le_rfl
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let pe' : ℝ≥0∞ := pe.conjExponent
  have hpe1 : 1 ≤ pe := ENNReal.one_le_ofReal.mpr hp
  have hppe' := ENNReal.HolderConjugate.conjExponent hpe1
  have hpetop : pe ≠ ∞ := ENNReal.ofReal_ne_top
  let Sa : ℝ≥0∞ := eLpNorm (fun x : ℝ ↦ f (uhpCoord (y₁, x))) pe volume
  rcases eq_top_or_lt_top Sa with hSa_top | hSa_lt
  · exact le_top.trans_eq hSa_top.symm
  refine
    (aestronglyMeasurable_uhpCoord_slice hf.1 hy₂0).eLpNorm_le_of_forall_enorm_integral_inner_le
      (𝕜 := ℂ) (q' := pe') hpetop fun g s hs_fin hg_supp hg_inf ↦ ?_
  obtain ⟨M, hMpos, hM⟩ := exists_bdd_uhpCoord_ge hΦ hα hp hq ε k hf (half_pos hy₁0)
  have hderiv_bdd : ∀ {w : ℂ}, 3 * y₁ / 4 ≤ w.im → ‖deriv f w‖ ≤ (4 / y₁) * M := by
    intro w hw
    have hcl : closure (Metric.ball w (y₁ / 4)) ⊆ UpperHalfPlane.upperHalfPlaneSet := by
      rw [closure_ball w (div_ne_zero hy₁0.ne' (by norm_num))]; intro ζ hζ
      rw [Metric.mem_closedBall, Complex.dist_eq] at hζ
      have him : |ζ.im - w.im| ≤ y₁ / 4 := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (ζ - w)).trans hζ
      rw [abs_le] at him; change 0 < ζ.im; linarith
    have hsph : ∀ ζ ∈ Metric.sphere w (y₁ / 4), ‖f ζ‖ ≤ M := by
      intro ζ hζ; rw [Metric.mem_sphere, Complex.dist_eq] at hζ
      have him : |ζ.im - w.im| ≤ y₁ / 4 := by
        simpa [Complex.sub_im] using (Complex.abs_im_le_norm (ζ - w)).trans_eq hζ
      rw [abs_le] at him; rw [← uhpCoord_im_re ζ]; exact hM (by linarith)
    refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (div_pos hy₁0 (by norm_num)) ((hf.1.mono hcl).diffContOnCl) hsph).trans_eq ?_
    field_simp [hy₁0.ne']
  let Mg : ℝ := (eLpNorm g ∞ volume).toReal
  have hMg_ae : ∀ᵐ x ∂volume, ‖g x‖ ≤ Mg := ae_norm_le_eLpNorm_infty_toReal hg_inf
  obtain ⟨hg_pe', hg_int⟩ := memLp_conjExponent_and_integrable_of_supp
    hppe'.symm.ne_zero hs_fin hg_supp hg_inf
  let gN : ℕ → ℝ → ℂ := fun N ↦ (Set.Icc (-(N : ℝ)) (N : ℝ)).indicator g
  let FN : ℕ → ℂ → ℂ := fun N z ↦ ∫ x in Set.Icc (-(N : ℝ)) (N : ℝ),
    f (z + (x : ℂ)) * starRingEnd ℂ (gN N x)
  have hgN_bound : ∀ (N : ℕ) {x : ℝ}, ‖g x‖ ≤ Mg → ‖gN N x‖ ≤ Mg := fun N x hx ↦ by
    by_cases hxm : x ∈ Set.Icc (-(N : ℝ)) (N : ℝ)
    · simpa [gN, hxm] using hx
    · have hMg0 : 0 ≤ Mg := ENNReal.toReal_nonneg (a := eLpNorm g ∞ volume)
      simp only [gN, Set.indicator_of_notMem hxm, norm_zero]; exact hMg0
  have hgN_aes : ∀ N : ℕ, AEStronglyMeasurable (fun x : ℝ ↦ starRingEnd ℂ (gN N x)) volume :=
    fun N ↦ (hg_inf.aestronglyMeasurable.indicator measurableSet_Icc).star
  let Ca : ℝ := (Sa * eLpNorm g pe' volume).toReal
  have hCa_lt : Sa * eLpNorm g pe' volume < ∞ := ENNReal.mul_lt_top hSa_lt hg_pe'
  have hFN_eq : ∀ (N : ℕ) (z : ℂ),
      FN N z = ∫ x : ℝ, f (z + (x : ℂ)) * starRingEnd ℂ (gN N x) := by
    intro N z; dsimp [FN]; rw [← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (-(N : ℝ)) (N : ℝ) <;> simp [gN, hx]
  have hFN_y₂ : ∀ N : ℕ, ‖FN N ((y₂ : ℂ) * Complex.I)‖ ≤ Ca := by
    intro N; refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨Y, _, hY⟩ := tendsto_im_atTop_uniform_zero hΦ hα hp hq ε k hf
      (η / ((2 * (N : ℝ) + 1) * (Mg + 1))) (by positivity)
    let b : ℝ := max (y₂ + 1) Y
    have hyb : y₁ < b := hy_lt.trans (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    have hstrip : DiffContOnCl ℂ (FN N) (Complex.im ⁻¹' Set.Ioo y₁ b) := by
      refine ((differentiableOn_shift_integral hf.1 hy₁0 hMpos hM hderiv_bdd hg_inf hMg_ae N).mono
        fun z hz ↦ ?_).diffContOnCl
      have hcl : z ∈ Complex.im ⁻¹' Set.Icc y₁ b :=
        (isClosed_Icc.preimage continuous_im).closure_subset_iff.mpr
          (fun _ hw ↦ Set.Ioo_subset_Icc_self hw) hz
      change 3 * y₁ / 4 < z.im; linarith [hcl.1, hy₁0]
    have hvol_N : volume.real (Set.Icc (-(N : ℝ)) (N : ℝ)) = 2 * (N : ℝ) := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
    have hB : ∃ c < Real.pi / (b - y₁), ∃ B : ℝ,
        FN N =O[Filter.comap (_root_.abs ∘ Complex.re) atTop ⊓
          Filter.principal (Complex.im ⁻¹' Set.Ioo y₁ b)]
          fun z ↦ Real.exp (B * Real.exp (c * |z.re|)) := by
      refine ⟨0, div_pos Real.pi_pos (sub_pos.mpr hyb), 0,
        Asymptotics.IsBigO.of_bound ((2 * (N : ℝ)) * (M * Mg)) ?_⟩
      refine Filter.eventually_inf_principal.mpr (Filter.Eventually.of_forall fun z hz ↦ ?_)
      simp only [Real.norm_eq_abs, zero_mul, Real.exp_zero, mul_one]
      change ‖∫ x in Set.Icc (-(N : ℝ)) (N : ℝ), f (z + (x : ℂ)) * starRingEnd ℂ (gN N x)‖ ≤ _
      have hzim1 : y₁ < z.im := (Set.mem_Ioo.mp hz).1
      refine (norm_setIntegral_le_of_norm_le_const_ae (C := M * Mg)
        (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_).trans_eq (by rw [hvol_N]; ring)
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mpr
        (hMg_ae.mono fun _ h _ ↦ h)] with x hx
      rw [norm_mul, RCLike.norm_conj, ← uhpCoord_im_re (z + (x : ℂ))]
      exact mul_le_mul (hM (by simp; linarith)) (hgN_bound N hx) (norm_nonneg _) hMpos.le
    have hbot : ∀ z : ℂ, z.im = y₁ → ‖FN N z‖ ≤ Ca + η := by
      intro z hz; rw [hFN_eq]
      have hfn_eq : (fun x : ℝ ↦ f (z + (x : ℂ)) * starRingEnd ℂ (gN N x)) =
          fun x : ℝ ↦ f (uhpCoord (y₁, z.re + x)) * starRingEnd ℂ (gN N x) := by
        ext x; congr 2; rw [uhpCoord_def, Complex.ext_iff]; simp [hz, add_comm]
      rw [hfn_eq]
      let e : ℝ ≃ᵐ ℝ := (Homeomorph.addLeft z.re).toMeasurableEquiv
      have htrans : eLpNorm (fun x : ℝ ↦ f (uhpCoord (y₁, z.re + x))) pe volume = Sa := by
        change eLpNorm ((fun u : ℝ ↦ f (uhpCoord (y₁, u))) ∘ e) pe volume = Sa
        rw [eLpNorm_comp_measurableEquiv,
          show Measure.map e volume = volume from (measurePreserving_add_left volume z.re).map_eq]
      have hgN_le : eLpNorm (fun x : ℝ ↦ starRingEnd ℂ (gN N x)) pe' volume ≤
          eLpNorm g pe' volume := by
        refine eLpNorm_mono_eNorm_ae (hgN_aes N) (Filter.Eventually.of_forall fun x ↦ ?_)
        rw [← ofReal_norm, ← ofReal_norm, RCLike.norm_conj]
        by_cases hx : x ∈ Set.Icc (-(N : ℝ)) (N : ℝ) <;> simp [gN, hx]
      have hle_e : ‖∫ x, f (uhpCoord (y₁, z.re + x)) * starRingEnd ℂ (gN N x)‖ₑ ≤
          Sa * eLpNorm g pe' volume :=
        TauCeti.enorm_integral_mul_le.trans (by
          rw [htrans]; exact mul_le_mul_of_nonneg_left hgN_le bot_le)
      rw [← ofReal_norm] at hle_e
      have htr : ‖∫ x, f (uhpCoord (y₁, z.re + x)) * starRingEnd ℂ (gN N x)‖ ≤ Ca :=
        ((ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hCa_lt.ne).mpr hle_e).trans'
          (ENNReal.toReal_ofReal (norm_nonneg _)).symm.le
      linarith
    have htop : ∀ z : ℂ, z.im = b → ‖FN N z‖ ≤ Ca + η := by
      intro z hz
      change ‖∫ x in Set.Icc (-(N : ℝ)) (N : ℝ), f (z + (x : ℂ)) * starRingEnd ℂ (gN N x)‖ ≤ Ca + η
      have h1 : ‖∫ x in Set.Icc (-(N : ℝ)) (N : ℝ), f (z + (x : ℂ)) * starRingEnd ℂ (gN N x)‖ ≤
          (η / ((2 * (N : ℝ) + 1) * (Mg + 1))) * Mg * volume.real (Set.Icc (-(N : ℝ)) (N : ℝ)) := by
        refine norm_setIntegral_le_of_norm_le_const_ae
          (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mpr
          (hMg_ae.mono fun _ h _ ↦ h)] with x hx
        rw [norm_mul, RCLike.norm_conj,
          ← show uhpCoord (b, z.re + x) = z + (x : ℂ) by
            rw [uhpCoord_def, Complex.ext_iff]; simp [hz, add_comm]]
        exact mul_le_mul (hY (le_max_right _ _)).le (hgN_bound N hx) (norm_nonneg _) (by positivity)
      rw [hvol_N] at h1
      have hden_pos : 0 < (2 * (N : ℝ) + 1) * (Mg + 1) := by positivity
      have hle_η : 2 * (N : ℝ) * (η / ((2 * (N : ℝ) + 1) * (Mg + 1)) * Mg) ≤ η := by
        rw [div_mul_eq_mul_div, mul_div_assoc']
        refine (div_le_iff₀ hden_pos).mpr ?_
        have hMg0 : 0 ≤ Mg := ENNReal.toReal_nonneg (a := eLpNorm g ∞ volume)
        have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
        nlinarith
      linarith [show 0 ≤ Ca from ENNReal.toReal_nonneg]
    exact PhragmenLindelof.horizontal_strip hstrip hB hbot htop
      (by simp [hy_lt.le]) (by simp; linarith [le_max_left (y₂ + 1) Y])
  have htend_int : Tendsto (fun N : ℕ ↦ FN N ((y₂ : ℂ) * Complex.I)) atTop
      (nhds (∫ x, inner ℂ (g x) (f (uhpCoord (y₂, x))))) := by
    simp_rw [hFN_eq]
    have hcf : Continuous (fun x : ℝ ↦ f ((y₂ : ℂ) * Complex.I + (x : ℂ))) :=
      hf.1.continuousOn.comp_continuous (continuous_const.add Complex.continuous_ofReal)
        fun x ↦ by
          change 0 < ((y₂ : ℂ) * Complex.I + (x : ℂ)).im
          simp only [add_im, mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
          exact hy₂0
    refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ M * ‖g x‖)
      (Filter.Eventually.of_forall fun N ↦ hcf.aestronglyMeasurable.mul (hgN_aes N))
      (Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun x ↦ ?_)
      (hg_int.norm.const_mul M) (Filter.Eventually.of_forall fun x ↦ ?_)
    · rw [norm_mul, RCLike.norm_conj,
        ← show uhpCoord (y₂, x) = (y₂ : ℂ) * Complex.I + (x : ℂ) by rw [uhpCoord_def, add_comm]]
      refine mul_le_mul (hM (by linarith)) ?_ (norm_nonneg _) hMpos.le
      by_cases hx : x ∈ Set.Icc (-(N : ℝ)) (N : ℝ) <;> simp [gN, hx]
    · obtain ⟨N₀, hN₀⟩ := exists_nat_ge |x|
      have hlim : ∀ᶠ N : ℕ in atTop,
          f ((y₂ : ℂ) * Complex.I + (x : ℂ)) * starRingEnd ℂ (gN N x) =
            inner ℂ (g x) (f (uhpCoord (y₂, x))) := by
        filter_upwards [eventually_ge_atTop N₀] with N hN
        rw [show uhpCoord (y₂, x) = (y₂ : ℂ) * Complex.I + (x : ℂ) by rw [uhpCoord_def, add_comm]]
        simp [gN, abs_le.mp (hN₀.trans (Nat.cast_le.mpr hN)), RCLike.inner_apply, mul_comm]
      exact tendsto_const_nhds.congr' (hlim.mono fun _ h ↦ h.symm)
  have hlim_le : ‖∫ x, inner ℂ (f (uhpCoord (y₂, x))) (g x)‖ ≤ Ca := by
    have hconj_eq : (∫ x, inner ℂ (f (uhpCoord (y₂, x))) (g x)) =
        starRingEnd ℂ (∫ x, inner ℂ (g x) (f (uhpCoord (y₂, x)))) := by
      rw [← integral_conj]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
        (inner_conj_symm (𝕜 := ℂ) (f (uhpCoord (y₂, x))) (g x)).symm)
    rw [hconj_eq, RCLike.norm_conj]
    exact le_of_tendsto htend_int.norm (Filter.Eventually.of_forall hFN_y₂)
  rw [← ofReal_norm]
  exact (ENNReal.ofReal_le_ofReal hlim_le).trans_eq (ENNReal.ofReal_toReal hCa_lt.ne)

/-- Horizontal $L^p(\mathbb{R})$ slice bound for $y f'(\cdot + iy)$ (`l. 571`): for
$1 \le p, q < \infty$, $\alpha > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$,
$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, and $y > 0$,
$$y \|f'(\cdot + iy)\|_{L^p(\mathbb{R})} \le
  \frac{768}{\pi} \|f(\cdot + iy/2)\|_{L^p(\mathbb{R})}.$$ -/
theorem slice_eLpNorm_im_mul_deriv_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f)
    {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal y *
        eLpNorm (fun x : ℝ ↦ deriv f (uhpCoord (y, x))) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (768 / Real.pi) *
        eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) (ENNReal.ofReal p) volume := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  have hp0 : 0 < p := by linarith
  let S_half : ℝ≥0∞ := eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) pe volume
  change ENNReal.ofReal y * eLpNorm (fun x : ℝ ↦ deriv f (uhpCoord (y, x))) pe volume ≤
    ENNReal.ofReal (768 / Real.pi) * S_half
  rcases eq_top_or_lt_top S_half with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']; exact le_top
  have hslice_le : ∀ {v : ℝ} (hv : y / 2 ≤ v) (u : ℝ),
      eLpNorm (fun x : ℝ ↦ ‖f (uhpCoord (v, x + u))‖) pe volume ≤ S_half := by
    intro v hv u
    have hvpos : 0 < v := by linarith [half_pos hy]
    have haes_vu : AEStronglyMeasurable (fun x : ℝ ↦ f (uhpCoord (v, x + u))) volume :=
      (hf.1.continuousOn.comp_continuous
        ((continuous_uhpCoord_slice v).comp (continuous_id.add continuous_const))
        fun x ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (v, x + u)) hvpos).aestronglyMeasurable
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.addRight u).toMeasurableEquiv
    rw [eLpNorm_norm (hf := haes_vu)]
    change eLpNorm ((fun x : ℝ ↦ f (uhpCoord (v, x))) ∘ e) pe volume ≤ S_half
    rw [eLpNorm_comp_measurableEquiv,
      show Measure.map e volume = volume from (measurePreserving_add_right volume u).map_eq]
    exact antitoneOn_slice_eLpNorm hΦ hα hp hq ε k hf (half_pos hy) hvpos hv
  let G₂ : ℝ → ℝ → ℝ → ℝ := fun v u x ↦ if 0 < v then ‖f (uhpCoord (v, x + u))‖ else 0
  have hG₂_eval : ∀ {v : ℝ} (hv : 0 < v) (u x : ℝ),
      G₂ v u x = ‖f (uhpCoord (v, x + u))‖ := fun hv _ _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hv h
  have hG₂_nonneg : ∀ v u x, 0 ≤ G₂ v u x := fun v u x ↦ by dsimp [G₂]; split_ifs <;> positivity
  have hG₂_meas : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ G₂ q.1.1 q.1.2 q.2) := by
    let U : Set ((ℝ × ℝ) × ℝ) := {q | 0 < q.1.1}
    have hcont : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ G₂ q.1.1 q.1.2 q.2) U :=
      (hf.1.continuousOn.comp
        ((Complex.continuous_ofReal.comp
          (continuous_snd.add (continuous_snd.comp continuous_fst))).add
          ((Complex.continuous_ofReal.comp
            (continuous_fst.comp continuous_fst)).mul continuous_const)).continuousOn
        fun q hq ↦ uhpCoord_mem_upperHalfPlaneSet (yx := (q.1.1, q.2 + q.1.2)) hq).norm.congr
        fun q hq ↦ hG₂_eval hq q.1.2 q.2
    have heq_pw : (fun q : (ℝ × ℝ) × ℝ ↦ G₂ q.1.1 q.1.2 q.2) =
        U.piecewise (fun q ↦ G₂ q.1.1 q.1.2 q.2) 0 := by
      ext q; by_cases hq : q ∈ U
      · simp [G₂, U, hq]
      · have hq' : ¬ (0 : ℝ) < q.1.1 := hq; simp [G₂, U, hq, hq']
    rw [heq_pw]
    exact hcont.measurable_piecewise continuous_zero.continuousOn
      (isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).measurableSet
  let G₁ : ℝ → ℝ → ℝ := fun v x ↦ ∫ u in Set.Ioo (-y) y, G₂ v u x
  have hG₁_meas : Measurable (Function.uncurry G₁) := by
    have hG₂_swap : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ G₂ q.1.1 q.2 q.1.2) :=
      hG₂_meas.comp
        (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          (measurable_snd.comp measurable_fst))
    have heq_ind : (Function.uncurry G₁) =
        fun vx : ℝ × ℝ ↦ ∫ u : ℝ,
          ((Set.univ : Set (ℝ × ℝ)) ×ˢ Set.Ioo (-y) y).indicator
            (fun q : (ℝ × ℝ) × ℝ ↦ G₂ q.1.1 q.2 q.1.2) (vx, u) := by
      ext ⟨v, x⟩; dsimp only [Function.uncurry, G₁]; rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      by_cases hu : u ∈ Set.Ioo (-y) y <;> simp [hu]
    rw [heq_ind]
    exact (hG₂_swap.indicator (MeasurableSet.univ.prod measurableSet_Ioo)).stronglyMeasurable
      |>.integral_prod_right'.measurable
  let M_half : ℝ := ENNReal.toReal S_half
  have hG₁_bound : ∀ {v : ℝ}, v ∈ Set.Ioo (y / 2) (2 * y) →
      eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume ≤ ENNReal.ofReal ((2 * y) * M_half) := by
    intro v hv
    have hvpos : 0 < v := by linarith [hv.1, half_pos hy]
    have hmeas_u : Measurable (Function.uncurry fun u x : ℝ ↦ G₂ v u x) :=
      hG₂_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hslice_u : ∀ u : ℝ, eLpNorm (fun x : ℝ ↦ G₂ v u x) pe volume ≤ S_half := fun u ↦ by
      rw [show (fun x : ℝ ↦ G₂ v u x) = fun x : ℝ ↦ ‖f (uhpCoord (v, x + u))‖ from
        funext fun x ↦ hG₂_eval hvpos u x]
      exact hslice_le hv.1.le u
    have hle_M : ∀ u : ℝ,
        ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₂ v u x) pe volume) ≤ M_half := fun u ↦
      (ENNReal.toReal_le_toReal ((hslice_u u).trans_lt hlt).ne hlt.ne).mpr (hslice_u u)
    have hint_u : IntegrableOn
        (fun u : ℝ ↦ ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₂ v u x) pe volume)) (Set.Ioo (-y) y) :=
      Integrable.mono' (g := fun _ : ℝ ↦ M_half)
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
        (ENNReal.measurable_toReal.comp
          (measurable_eLpNorm_real_right hmeas_u (hG₂_nonneg v) hp0)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun u ↦ by
          rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hle_M u)
    refine (eLpNorm_integral_le_integral_eLpNorm hp measurableSet_Ioo hmeas_u
      (hG₂_nonneg v) hint_u (Filter.Eventually.of_forall fun u ↦ (hslice_u u).trans_lt hlt)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hvol : volume.real (Set.Ioo (-y) y) = 2 * y := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
    exact (setIntegral_mono_on hint_u
      (integrableOn_const (C := M_half) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun u _ ↦ hle_M u).trans_eq (by rw [setIntegral_const, hvol, smul_eq_mul])
  have hpt_x : ∀ x : ℝ,
      ‖(y : ℂ) * deriv f (uhpCoord (y, x))‖ₑ ≤
        ‖ENNReal.ofReal ((256 / Real.pi) / y ^ 2) *
          ‖∫ v in Set.Ioo (y / 2) (2 * y), G₁ v x‖ₑ‖ₑ := by
    intro x
    rw [eNorm_eq_self, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.le]
    refine (norm_im_mul_deriv_le_integral_box hf.1 (y := y) (x := x) hy).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun v _ ↦
      setIntegral_nonneg measurableSet_Ioo fun u _ ↦ hG₂_nonneg v u x)]
    refine le_of_eq (setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_)
    have hvpos : 0 < v := by linarith [hv.1, half_pos hy]
    have hshift : (∫ u in Set.Ioo (x - y) (x + y), ‖f (uhpCoord (v, u))‖) =
        ∫ u in Set.Ioo (-y) y, ‖f (uhpCoord (v, x + u))‖ := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioo,
        ← MeasureTheory.integral_add_left_eq_self
          (fun u : ℝ ↦ (Set.Ioo (x - y) (x + y)).indicator
            (fun u ↦ ‖f (uhpCoord (v, u))‖) u) x]
      congr 1 with u; by_cases hu : u ∈ Set.Ioo (-y) y
      · rw [Set.indicator_of_mem hu,
          Set.indicator_of_mem (⟨by linarith [hu.1], by linarith [hu.2]⟩ :
            x + u ∈ Set.Ioo (x - y) (x + y))]
      · rw [Set.indicator_of_notMem hu,
          Set.indicator_of_notMem fun h ↦ hu ⟨by linarith [h.1], by linarith [h.2]⟩]
    rw [hshift]; exact setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ (hG₂_eval hvpos u x).symm
  have hsmul : ENNReal.ofReal y * eLpNorm (fun x : ℝ ↦ deriv f (uhpCoord (y, x))) pe volume =
      eLpNorm (fun x : ℝ ↦ ((y : ℂ) * deriv f (uhpCoord (y, x)))) pe volume := by
    change _ = eLpNorm ((y : ℂ) • fun x : ℝ ↦ deriv f (uhpCoord (y, x))) pe volume
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have haes_rhs :
      AEStronglyMeasurable (fun x : ℝ ↦ ∫ v in Set.Ioo (y / 2) (2 * y), G₁ v x) volume := by
    have hswap : Measurable (Function.uncurry fun x v : ℝ ↦
        (Set.Ioo (y / 2) (2 * y)).indicator (fun v ↦ G₁ v x) v) := by
      have heq : (Function.uncurry fun x v : ℝ ↦
          (Set.Ioo (y / 2) (2 * y)).indicator (fun v ↦ G₁ v x) v) =
          (Set.univ ×ˢ Set.Ioo (y / 2) (2 * y)).indicator (fun xv : ℝ × ℝ ↦ G₁ xv.2 xv.1) := by
        ext ⟨x, v⟩; by_cases hv : v ∈ Set.Ioo (y / 2) (2 * y) <;> simp [hv]
      rw [heq]
      exact (hG₁_meas.comp measurable_swap).indicator (MeasurableSet.univ.prod measurableSet_Ioo)
    rw [show (fun x : ℝ ↦ ∫ v in Set.Ioo (y / 2) (2 * y), G₁ v x) =
      fun x : ℝ ↦ ∫ v, (Set.Ioo (y / 2) (2 * y)).indicator (fun v ↦ G₁ v x) v from
      funext fun _ ↦ (integral_indicator measurableSet_Ioo).symm]
    exact hswap.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hG₁_toReal_le : ∀ {v : ℝ}, v ∈ Set.Ioo (y / 2) (2 * y) →
      ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume) ≤ (2 * y) * M_half := fun hv ↦
    ((ENNReal.toReal_le_toReal
      ((hG₁_bound hv).trans_lt ENNReal.ofReal_lt_top).ne ENNReal.ofReal_ne_top).mpr
      (hG₁_bound hv)).trans_eq (ENNReal.toReal_ofReal (by positivity))
  have hint_G₁ : IntegrableOn
      (fun v : ℝ ↦ ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume))
      (Set.Ioo (y / 2) (2 * y)) :=
    Integrable.mono' (g := fun _ : ℝ ↦ (2 * y) * M_half)
      (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      (ENNReal.measurable_toReal.comp
        (measurable_eLpNorm_real_right hG₁_meas
          (fun v x ↦ setIntegral_nonneg measurableSet_Ioo fun u _ ↦ hG₂_nonneg v u x)
          hp0)).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun v hv ↦ by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]; exact hG₁_toReal_le hv))
  have hmem_G₁ : ∀ᵐ v ∂volume.restrict (Set.Ioo (y / 2) (2 * y)),
      MemLp (fun x : ℝ ↦ G₁ v x) pe volume :=
    (ae_restrict_iff' measurableSet_Ioo).mpr
      (Filter.Eventually.of_forall fun v hv ↦ (hG₁_bound hv).trans_lt ENNReal.ofReal_lt_top)
  rw [hsmul]
  refine (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_im_mul_deriv_slice hf.1 hy)
    (Filter.Eventually.of_forall hpt_x)).trans ?_
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp0), eLpNorm_eNorm (hf := haes_rhs)]
  refine (mul_le_mul_of_nonneg_left
    (eLpNorm_integral_le_integral_eLpNorm hp measurableSet_Ioo hG₁_meas
      (fun v x ↦ setIntegral_nonneg measurableSet_Ioo fun u _ ↦ hG₂_nonneg v u x)
      hint_G₁ hmem_G₁) bot_le).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hvol_v : volume.real (Set.Ioo (y / 2) (2 * y)) = (3 / 2) * y := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]; ring
  have houter_le : (∫ v in Set.Ioo (y / 2) (2 * y),
      ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G₁ v x) pe volume)) ≤
      ((3 / 2) * y) * ((2 * y) * M_half) :=
    (setIntegral_mono_on hint_G₁
      (integrableOn_const (C := (2 * y) * M_half)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo fun _ hv ↦ hG₁_toReal_le hv).trans_eq
      (by rw [setIntegral_const, hvol_v, smul_eq_mul])
  have hcalc : ((256 / Real.pi) / y ^ 2) * (((3 / 2) * y) * ((2 * y) * M_half)) =
      (768 / Real.pi) * M_half := by
    calc ((256 / Real.pi) / y ^ 2) * (((3 / 2) * y) * ((2 * y) * M_half))
        = (768 / Real.pi) * M_half * (y ^ 2 / y ^ 2) := by ring
      _ = (768 / Real.pi) * M_half := by rw [div_self (pow_ne_zero 2 hy.ne'), mul_one]
  refine (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left houter_le (by positivity)).trans_eq
    hcalc)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hlt.ne]

private lemma eLpNorm_half_slice_lt_top_of_memMixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f) :
    eLpNorm (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) (ENNReal.ofReal p) volume)
      (ENNReal.ofReal q) (uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) < ∞ := by
  let Ω : ℝ → ℝ := fun y ↦ (weightOmega Φ ε y) ^ k
  let μ : Measure ℝ := uhpVerticalMeasure Ω α
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let qe : ℝ≥0∞ := ENNReal.ofReal q
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqepos : 0 < qe := ENNReal.ofReal_pos.mpr hq0
  have hdil := eMixedUhNorm_dilate_pos Ω α hp0 hq0 (by norm_num : (0 : ℝ) < 1 / 2) f
  have hdil_lhs : eMixedUhNorm Ω α p q (fun z ↦ f (((1 / 2 : ℝ) : ℂ) * z)) =
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (-1 / p)) *
        eLpNorm (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) pe volume) qe μ := by
    simp only [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def]
    have hinner : ∀ y : ℝ,
        eLpNorm (fun x : ℝ ↦ f (((1 / 2 : ℝ) : ℂ) * uhpCoord (y, x))) (ENNReal.ofReal p) volume =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (-1 / p)) *
            eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) pe volume := by
      intro y
      let e : ℝ ≃ᵐ ℝ := (Homeomorph.mulLeft₀ (1 / 2 : ℝ) (by norm_num)).toMeasurableEquiv
      have hcomp : (fun x : ℝ ↦ f (((1 / 2 : ℝ) : ℂ) * uhpCoord (y, x))) =
          (fun u : ℝ ↦ f (uhpCoord (y / 2, u))) ∘ e := by
        ext x; have hex : e x = (1 / 2 : ℝ) * x := rfl
        simp only [Function.comp_apply, hex, uhpCoord_def, Complex.ofReal_mul]; push_cast; ring_nf
      have hmap : Measure.map e volume = ENNReal.ofReal (1 / 2 : ℝ)⁻¹ • volume := by
        change Measure.map ((1 / 2 : ℝ) * ·) volume = ENNReal.ofReal (1 / 2 : ℝ)⁻¹ • volume
        rw [Real.map_volume_mul_left (by norm_num), abs_of_pos (by norm_num)]
      rw [hcomp, eLpNorm_comp_measurableEquiv e _ pe volume, hmap,
        eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr (by norm_num)).ne', smul_eq_mul]
      congr 1
      rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofReal hp0.le,
        ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.inv_rpow,
        ENNReal.ofReal_rpow_of_pos (by norm_num),
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
        ← Real.rpow_neg (by norm_num), neg_div]
    rw [show (fun y : ℝ ↦
        eLpNorm (fun x : ℝ ↦ f (((1 / 2 : ℝ) : ℂ) * uhpCoord (y, x))) (ENNReal.ofReal p) volume) =
      fun y : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (-1 / p)) *
        eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) pe volume from funext hinner,
      eLpNorm_const_mul_ennreal_of_pos hqepos]
  obtain ⟨C₀, _, h2z⟩ := weightOmega_two_zpow_mul_le hΦ
  obtain ⟨C₁, _, hle2z⟩ := weightOmega_le_two_zpow_mul hΦ
  let Cw : ℝ := max 1 (max (2 * C₀) (2 * C₁))
  have hCw1 : 1 ≤ Cw := le_max_left _ _
  let Ck : ℝ := max (Cw ^ k) (Cw ^ (-k))
  have hCk_pos : 0 < Ck :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (zero_lt_one.trans_le hCw1) k) (le_max_left _ _)
  have hwt_le : ∀ {y : ℝ}, 0 < y → Ω ((1 / 2 : ℝ)⁻¹ * y) ≤ Ck * Ω y := by
    intro y hy
    rw [show (1 / 2 : ℝ)⁻¹ * y = 2 * y by norm_num]
    have h1 : weightOmega Φ ε (2 * y) ≤ Cw * weightOmega Φ ε y := by
      have ha := h2z ε 1 y hy
      rw [zpow_one, Int.cast_one, abs_one, show C₀ * ((1 : ℝ) + 1) = 2 * C₀ by ring] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) (weightOmega_pos Φ ε y).le)
    have h2 : weightOmega Φ ε y ≤ Cw * weightOmega Φ ε (2 * y) := by
      have hb := hle2z ε 1 y hy
      rw [zpow_one, Int.cast_one, abs_one, show C₁ * ((1 : ℝ) + 1) = 2 * C₁ by ring] at hb
      exact hb.trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (weightOmega_pos Φ ε (2 * y)).le)
    exact rpow_le_of_comparable (weightOmega_pos Φ ε (2 * y)) (weightOmega_pos Φ ε y) hCw1 h2 h1 k
  have hμ_le : uhpVerticalMeasure (fun y ↦ Ω ((1 / 2 : ℝ)⁻¹ * y)) α ≤ ENNReal.ofReal Ck • μ := by
    refine Measure.le_iff.mpr fun s hs ↦ ?_
    dsimp [μ]
    rw [smul_apply, smul_eq_mul, uhpVerticalMeasure_def, uhpVerticalMeasure_def,
      withDensity_apply _ hs, withDensity_apply _ hs,
      Measure.restrict_restrict hs, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' (hs.inter measurableSet_Ioi) fun y hy ↦ ?_
    rw [← ENNReal.ofReal_mul hCk_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := mul_le_mul_of_nonneg_right (hwt_le hy.2) (Real.rpow_nonneg hy.2.le α)
    linarith [show Ck * (Ω y * y ^ α) = (Ck * Ω y) * y ^ α by ring]
  have hdil_lt : eMixedUhNorm Ω α p q (fun z ↦ f (((1 / 2 : ℝ) : ℂ) * z)) < ∞ := by
    rw [hdil]; refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
    rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def]
    refine (eLpNorm_mono_measure _ hμ_le).trans_lt ?_
    rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hCk_pos).ne', smul_eq_mul]
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top)
      (MeasureTheory.memProdLp_iff.mp hf.2).2
  rw [hdil_lhs] at hdil_lt
  rcases ENNReal.mul_lt_top_iff.mp hdil_lt with ⟨_, h⟩ | h0 | h0
  · exact h
  · exact absurd h0 (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos (by norm_num) _)).ne'
  · rw [h0]; exact ENNReal.zero_lt_top

private lemma eLpNorm_im_mul_deriv_outer_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f)
    (μ : Measure ℝ) (hμ0 : μ (Set.Ioi (0 : ℝ))ᶜ = 0) :
    eLpNorm (fun y : ℝ ↦
      eLpNorm (fun x : ℝ ↦ ((y : ℂ) * deriv f (uhpCoord (y, x)))) (ENNReal.ofReal p) volume)
      (ENNReal.ofReal q) μ ≤
      ENNReal.ofReal (768 / Real.pi) *
        eLpNorm (fun y : ℝ ↦
          eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) (ENNReal.ofReal p) volume)
          (ENNReal.ofReal q) μ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hae_slice : ∀ᵐ y : ℝ ∂μ,
      eLpNorm (fun x : ℝ ↦ ((y : ℂ) * deriv f (uhpCoord (y, x)))) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (768 / Real.pi) *
          eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) (ENNReal.ofReal p) volume := by
    filter_upwards [ae_iff.mpr hμ0] with y hy_mem
    have hy : 0 < y := hy_mem
    change eLpNorm ((y : ℂ) • fun x : ℝ ↦ deriv f (uhpCoord (y, x)))
      (ENNReal.ofReal p) volume ≤ _
    rw [eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hy.le]
    exact slice_eLpNorm_im_mul_deriv_le hΦ hα hp hq ε k hf hy
  have haemeas_lhs : AEMeasurable
      (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ ((y : ℂ) * deriv f (uhpCoord (y, x))))
        (ENNReal.ofReal p) volume) μ :=
    aemeasurable_slice_eLpNorm_of_continuousOn
      (g := fun y x : ℝ ↦ ((y : ℂ) * deriv f (uhpCoord (y, x)))) hp0 hμ0
      ((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        ((hf.1.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.comp
          continuous_uhpCoord.continuousOn fun _ hyx ↦ uhpCoord_mem_upperHalfPlaneSet hyx))
  refine (eLpNorm_mono_eNorm_ae
    (g := fun y : ℝ ↦ ENNReal.ofReal (768 / Real.pi) *
      eLpNorm (fun x : ℝ ↦ f (uhpCoord (y / 2, x))) (ENNReal.ofReal p) volume)
    haemeas_lhs.aestronglyMeasurable
    (hae_slice.mono fun y hy ↦ by simpa only [eNorm_eq_self] using hy)).trans ?_
  rw [eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hq0)]

/-- **Necessity in `thm:derivcharact` (`ll. 565–575`)**: for $1 \le p, q < \infty$, $\alpha > -1$,
$\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon}$, and $k \in \mathbb{R}$, if
$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, then $x + iy \mapsto y f'(x + iy)$ belongs to
$L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. -/
theorem memProdLp_im_mul_deriv_of_memMixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f) :
    MeasureTheory.MemProdLp
      (fun yx : ℝ × ℝ ↦ ((yx.1 : ℂ) * deriv f (uhpCoord yx)))
      (ENNReal.ofReal q) (ENNReal.ofReal p)
      (uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) volume := by
  have : SigmaFinite (uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) :=
    sigmaFinite_uhpVerticalMeasure _ α
  have hcont_deriv : ContinuousOn (fun yx : ℝ × ℝ ↦ ((yx.1 : ℂ) * deriv f (uhpCoord yx)))
      {yx : ℝ × ℝ | 0 < yx.1} :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      ((hf.1.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.comp
        continuous_uhpCoord.continuousOn fun _ hyx ↦ uhpCoord_mem_upperHalfPlaneSet hyx)
  have haes_prod : AEStronglyMeasurable
      (fun yx : ℝ × ℝ ↦ ((yx.1 : ℂ) * deriv f (uhpCoord yx)))
      ((uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α).prod volume) := by
    let S : Set (ℝ × ℝ) := {yx : ℝ × ℝ | 0 < yx.1}
    have hcompl :
        ((uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α).prod volume) Sᶜ = 0 := by
      refine measure_mono_null (s := Sᶜ) (t := (Set.Ioi (0 : ℝ))ᶜ ×ˢ (Set.univ : Set ℝ))
        (fun yx (hyx : yx ∈ Sᶜ) ↦ (⟨hyx, trivial⟩ : yx ∈ (Set.Ioi (0 : ℝ))ᶜ ×ˢ Set.univ)) ?_
      rw [Measure.prod_prod, uhpVerticalMeasure_compl_Ioi, zero_mul]
    rw [← (Measure.restrict_congr_set (Filter.eventuallyEqSet_univ.mpr hcompl)).trans
      Measure.restrict_univ]
    exact hcont_deriv.aestronglyMeasurable (isOpen_lt continuous_const continuous_fst).measurableSet
  refine MeasureTheory.memProdLp_iff.mpr ⟨haes_prod, ?_⟩
  rw [MeasureTheory.eProdLpNorm_def]
  exact (eLpNorm_im_mul_deriv_outer_le hΦ hα hp hq ε k hf _
    (uhpVerticalMeasure_compl_Ioi _ α)).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (eLpNorm_half_slice_lt_top_of_memMixedBergman hΦ hp hq ε k hf))

end Necessity

/-! ### 4. Repaired Sufficiency (`ll. 580–587`) and Equivalence (`thm:derivcharact`) -/

section Sufficiency

private lemma ae_lintegral_Ioi_lt_top_of_slice_fin {p y : ℝ} (hp : 1 ≤ p)
    {G : ℝ → ℝ → ℝ} (hG_meas : Measurable (Function.uncurry G)) (hG_nonneg : ∀ v x, 0 ≤ G v x)
    (hint_v_fin : (∫⁻ v in Set.Ioi y, eLpNorm (fun x : ℝ ↦ G v x) (ENNReal.ofReal p) volume) < ∞) :
    ∀ᵐ x ∂volume, (∫⁻ v in Set.Ioi y, ENNReal.ofReal (G v x)) < ∞ := by
  have hp0 : 0 < p := by linarith
  have hexp_nn : 0 ≤ 1 - 1 / p := sub_nonneg.mpr ((div_le_one hp0).mpr hp)
  have hae_N : ∀ N : ℕ, ∀ᵐ x ∂volume.restrict (Set.Icc (-(N : ℝ)) (N : ℝ)),
      (∫⁻ v in Set.Ioi y, ENNReal.ofReal (G v x)) < ∞ := by
    intro N; let IN : Set ℝ := Set.Icc (-(N : ℝ)) (N : ℝ)
    have hIN_fin : volume IN < ∞ := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
    have hIN_rpow : (volume IN) ^ (1 - 1 / p) < ∞ :=
      ENNReal.rpow_lt_top_of_nonneg hexp_nn hIN_fin.ne
    have hmeas_G : Measurable (Function.uncurry fun v x ↦ ENNReal.ofReal (G v x)) :=
      ENNReal.measurable_ofReal.comp hG_meas
    have hinner_N : ∀ v ∈ Set.Ioi y,
        (∫⁻ x in IN, ENNReal.ofReal (G v x)) ≤
          eLpNorm (fun x : ℝ ↦ G v x) (ENNReal.ofReal p) volume * (volume IN) ^ (1 - 1 / p) := by
      intro v _
      rw [setLIntegral_congr_fun measurableSet_Icc (g := fun x ↦ ‖G v x‖ₑ)
        fun x _ ↦ (Real.eNorm_of_nonneg (hG_nonneg v x)).symm]
      exact setLIntegral_enorm_le_eLpNorm measurableSet_Icc hp
        hG_meas.of_uncurry_left.aestronglyMeasurable
    have htot_lt : (∫⁻ x in IN, ∫⁻ v in Set.Ioi y, ENNReal.ofReal (G v x)) < ∞ := by
      rw [← lintegral_indicator measurableSet_Icc]
      let K : ℝ → ℝ → ℝ≥0∞ := fun v x ↦
        (Set.Ioi y ×ˢ IN).indicator (fun vx : ℝ × ℝ ↦ ENNReal.ofReal (G vx.1 vx.2)) (v, x)
      have h1 : (fun x ↦ IN.indicator (fun x ↦ ∫⁻ v in Set.Ioi y, ENNReal.ofReal (G v x)) x) =
          fun x ↦ ∫⁻ v, K v x := by
        ext x; dsimp only [K]; by_cases hx : x ∈ IN
        · rw [Set.indicator_of_mem hx, ← lintegral_indicator measurableSet_Ioi]
          exact lintegral_congr fun v ↦ by
            by_cases hv : v ∈ Set.Ioi y
            · rw [Set.indicator_of_mem hv,
                Set.indicator_of_mem (⟨hv, hx⟩ : (v, x) ∈ Set.Ioi y ×ˢ IN)]
            · rw [Set.indicator_of_notMem hv,
                Set.indicator_of_notMem (fun h ↦ hv h.1 : (v, x) ∉ Set.Ioi y ×ˢ IN)]
        · rw [Set.indicator_of_notMem hx]; symm; convert lintegral_zero with v
          exact Set.indicator_of_notMem
            (fun (h : (v, x) ∈ Set.Ioi y ×ˢ IN) ↦ hx h.2)
            (fun vx : ℝ × ℝ ↦ ENNReal.ofReal (G vx.1 vx.2))
      have h2 : (∫⁻ v in Set.Ioi y, ∫⁻ x in IN, ENNReal.ofReal (G v x)) =
          ∫⁻ v, ∫⁻ x, K v x := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun v ↦ ?_
        dsimp only [K]; by_cases hv : v ∈ Set.Ioi y
        · rw [Set.indicator_of_mem hv, ← lintegral_indicator measurableSet_Icc]
          exact lintegral_congr fun x ↦ by
            by_cases hx : x ∈ IN
            · rw [Set.indicator_of_mem hx,
                Set.indicator_of_mem (⟨hv, hx⟩ : (v, x) ∈ Set.Ioi y ×ˢ IN)]
            · rw [Set.indicator_of_notMem hx,
                Set.indicator_of_notMem (fun h ↦ hx h.2 : (v, x) ∉ Set.Ioi y ×ˢ IN)]
        · rw [Set.indicator_of_notMem hv]; symm; convert lintegral_zero with x
          exact Set.indicator_of_notMem
            (fun (h : (v, x) ∈ Set.Ioi y ×ˢ IN) ↦ hv h.1)
            (fun vx : ℝ × ℝ ↦ ENNReal.ofReal (G vx.1 vx.2))
      rw [h1, (lintegral_lintegral_swap (f := K)
        (hmeas_G.indicator (measurableSet_Ioi.prod measurableSet_Icc)).aemeasurable).symm, ← h2]
      refine (setLIntegral_mono' measurableSet_Ioi hinner_N).trans_lt ?_
      rw [lintegral_mul_const' _ _ hIN_rpow.ne]
      exact ENNReal.mul_lt_top hint_v_fin hIN_rpow
    exact ae_lt_top' (hmeas_G.lintegral_prod_left').aemeasurable htot_lt.ne
  rw [ae_iff]
  refine measure_mono_null
    (s := {x | ¬ (∫⁻ v in Set.Ioi y, ENNReal.ofReal (G v x)) < ∞})
    (t := ⋃ N : ℕ, Set.Icc (-(N : ℝ)) (N : ℝ) ∩
      {x | ¬ (∫⁻ v in Set.Ioi y, ENNReal.ofReal (G v x)) < ∞})
    (fun x hx ↦ ?_) (measure_iUnion_null fun N ↦ ?_)
  · obtain ⟨N, hN⟩ := exists_nat_ge |x|
    exact Set.mem_iUnion.mpr ⟨N, ⟨abs_le.mp hN, hx⟩⟩
  · have h1 := ae_iff.mp (hae_N N)
    rwa [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm] at h1

/-- Fundamental theorem of calculus bound along vertical rays (`l. 581`): if $f$ is holomorphic
on $\mathbb{C}_+$ and $\lim_{v \to \infty} f(x + iv) = 0$, then for every $y > 0$ and
$x \in \mathbb{R}$,
$$|f(x + iy)| \le \int_y^\infty |f'(x + iv)|\, dv.$$ -/
theorem enorm_le_setLIntegral_deriv_Ioi {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hdecay : ∀ x : ℝ, Tendsto (fun v : ℝ ↦ f (uhpCoord (v, x))) atTop (nhds 0))
    {y x : ℝ} (hy : 0 < y) :
    ‖f (uhpCoord (y, x))‖ₑ ≤ ∫⁻ v in Set.Ioi y, ‖deriv f (uhpCoord (v, x))‖ₑ := by
  let γ : ℝ → ℂ := fun v ↦ uhpCoord (v, x)
  have hγ_cont : Continuous γ := continuous_uhpCoord_vert x
  have hR_bound : ∀ᶠ R : ℝ in atTop,
      ‖f (γ y)‖ₑ ≤ ‖f (γ R)‖ₑ + ∫⁻ v in Set.Ioi y, ‖deriv f (γ v)‖ₑ := by
    filter_upwards [eventually_ge_atTop y] with R hR
    have hderiv_v : ∀ v ∈ Set.uIcc y R,
        HasDerivAt (fun t : ℝ ↦ f (γ t)) (deriv f (γ v) * Complex.I) v := by
      intro v hv; rw [Set.uIcc_of_le hR] at hv
      have hmem : γ v ∈ UpperHalfPlane.upperHalfPlaneSet :=
        uhpCoord_mem_upperHalfPlaneSet (yx := (v, x)) (hy.trans_le (Set.mem_Icc.mp hv).1)
      have hg : HasDerivAt γ Complex.I v := by
        simpa [γ, uhpCoord_def] using
          ((hasDerivAt_id v).ofReal_comp.mul_const Complex.I).const_add (x : ℂ)
      exact (hf.differentiableAt
        (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hmem)).hasDerivAt.comp v hg
    have hint_v : IntervalIntegrable (fun v : ℝ ↦ deriv f (γ v) * Complex.I) volume y R := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hR]
      exact ((hf.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.comp
        hγ_cont.continuousOn fun v hv ↦
          uhpCoord_mem_upperHalfPlaneSet (yx := (v, x)) (hy.trans_le (Set.mem_Icc.mp hv).1)).mul
        continuousOn_const
    have hnorm_le : ‖f (γ y)‖ ≤ ‖f (γ R)‖ + ∫ v in Set.Ioo y R, ‖deriv f (γ v)‖ := by
      calc ‖f (γ y)‖ = ‖f (γ R) - ∫ v in y..R, deriv f (γ v) * Complex.I‖ := by
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hint_v]; ring_nf
        _ ≤ ‖f (γ R)‖ + ‖∫ v in y..R, deriv f (γ v) * Complex.I‖ := norm_sub_le _ _
        _ ≤ ‖f (γ R)‖ + ∫ v in y..R, ‖deriv f (γ v) * Complex.I‖ := by
            gcongr; exact intervalIntegral.norm_integral_le_integral_norm hR
        _ = ‖f (γ R)‖ + ∫ v in Set.Ioo y R, ‖deriv f (γ v)‖ := by
            rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo]
            simp [Complex.norm_I]
    have hint_nonneg : IntegrableOn (fun v : ℝ ↦ ‖deriv f (γ v)‖) (Set.Ioo y R) :=
      (((hf.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.comp
        hγ_cont.continuousOn fun v hv ↦
          uhpCoord_mem_upperHalfPlaneSet (yx := (v, x))
            (hy.trans_le (Set.mem_Icc.mp hv).1)).norm).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
    calc ‖f (γ y)‖ₑ
        ≤ ENNReal.ofReal (‖f (γ R)‖ + ∫ v in Set.Ioo y R, ‖deriv f (γ v)‖) := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal hnorm_le
      _ = ‖f (γ R)‖ₑ + ∫⁻ v in Set.Ioo y R, ‖deriv f (γ v)‖ₑ := by
          rw [ENNReal.ofReal_add (norm_nonneg _)
            (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ norm_nonneg _), ofReal_norm,
            ← setLIntegral_ofReal_nonneg measurableSet_Ioo hint_nonneg fun _ _ ↦ norm_nonneg _]
          congr 1; exact setLIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ ofReal_norm _
      _ ≤ ‖f (γ R)‖ₑ + ∫⁻ v in Set.Ioi y, ‖deriv f (γ v)‖ₑ := by
          gcongr; exact Set.Ioo_subset_Ioi_self
  have htend_rhs : Tendsto (fun R : ℝ ↦ ‖f (γ R)‖ₑ + ∫⁻ v in Set.Ioi y, ‖deriv f (γ v)‖ₑ) atTop
      (nhds (0 + ∫⁻ v in Set.Ioi y, ‖deriv f (γ v)‖ₑ)) := by
    simpa [eNorm_zero] using (hdecay x).eNorm.add
      (tendsto_const_nhds (x := ∫⁻ v in Set.Ioi y, ‖deriv f (γ v)‖ₑ))
  rw [zero_add] at htend_rhs
  exact ge_of_tendsto htend_rhs hR_bound

private lemma slice_eLpNorm_le_hilbertOp_of_decay {α p : ℝ} (hα : -1 < α) (hp : 1 < p)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hdecay : ∀ x : ℝ, Tendsto (fun y : ℝ ↦ f (uhpCoord (y, x))) atTop (nhds 0))
    (hae_D_fin : ∀ᵐ v : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
      eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x)))) (ENNReal.ofReal p) volume < ∞)
    {y : ℝ} (hy : 0 < y)
    (hint_y : IntegrableOn (fun v : ℝ ↦
      ENNReal.toReal (eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
        (ENNReal.ofReal p) volume) * (v ^ α / (y + v) ^ (1 + α))) (Set.Ioi 0)) :
    eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 ^ (1 + α) *
        hilbertOpReal α (fun v : ℝ ↦ ENNReal.toReal
          (eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
            (ENNReal.ofReal p) volume)) y) := by
  let pe : ℝ≥0∞ := ENNReal.ofReal p
  let D_enn : ℝ → ℝ≥0∞ := fun v ↦
    eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x)))) pe volume
  let D : ℝ → ℝ := fun v ↦ ENNReal.toReal (D_enn v)
  let K : ℝ → ℝ := fun v ↦ 2 ^ (1 + α) * (v ^ α / (y + v) ^ (1 + α))
  have hK_nn : ∀ {v : ℝ}, 0 < v → 0 ≤ K v := fun hv ↦
    mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (div_nonneg (Real.rpow_nonneg hv.le α) (Real.rpow_nonneg (by linarith) _))
  let G : ℝ → ℝ → ℝ := fun v x ↦
    if 0 < v then K v * ‖(v : ℂ) * deriv f (uhpCoord (v, x))‖ else 0
  have hG_eval : ∀ {v : ℝ} (hv : 0 < v) (x : ℝ),
      G v x = K v * ‖(v : ℂ) * deriv f (uhpCoord (v, x))‖ :=
    fun hv _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd hv h
  have hcont_deriv : ContinuousOn (fun vx : ℝ × ℝ ↦ ((vx.1 : ℂ) * deriv f (uhpCoord vx)))
      {vx : ℝ × ℝ | 0 < vx.1} :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      ((hf.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.comp
        continuous_uhpCoord.continuousOn fun _ hvx ↦ uhpCoord_mem_upperHalfPlaneSet hvx)
  have hG_meas : Measurable (Function.uncurry G) := by
    let U : Set (ℝ × ℝ) := {vx | 0 < vx.1}
    have hcont : ContinuousOn (Function.uncurry G) U := by
      have hk : ContinuousOn (fun vx : ℝ × ℝ ↦ K vx.1) U := by
        refine continuousOn_const.mul ((continuousOn_fst.rpow_const fun vx hv ↦ ?_).div
          (((continuous_const.add continuous_fst).continuousOn).rpow_const fun vx hv ↦ ?_)
          fun vx hv ↦ ?_)
        · have hv0 : 0 < vx.1 := hv; exact Or.inl hv0.ne'
        · have hv0 : 0 < vx.1 := hv; exact Or.inl (by linarith : 0 < y + vx.1).ne'
        · have hv0 : 0 < vx.1 := hv; exact (Real.rpow_pos_of_pos (by linarith : 0 < y + vx.1) _).ne'
      exact (hk.mul hcont_deriv.norm).congr fun vx hv ↦ hG_eval hv vx.2
    rw [show Function.uncurry G = U.piecewise (Function.uncurry G) 0 from by
      ext ⟨v, x⟩; by_cases hv : (0 : ℝ) < v <;> simp [Function.uncurry, G, U, hv]]
    exact hcont.measurable_piecewise continuous_zero.continuousOn
      (isOpen_lt continuous_const continuous_fst).measurableSet
  have hG_nonneg : ∀ v x, 0 ≤ G v x := fun v x ↦ by
    dsimp [G]; split_ifs with hv
    · exact mul_nonneg (hK_nn hv) (norm_nonneg _)
    · exact le_rfl
  have hG_slice : ∀ {v : ℝ} (hv : 0 < v),
      eLpNorm (fun x : ℝ ↦ G v x) pe volume = ENNReal.ofReal (K v) * D_enn v := by
    intro v hv
    rw [show (fun x : ℝ ↦ G v x) = K v •
        fun x : ℝ ↦ ‖(v : ℂ) * deriv f (uhpCoord (v, x))‖ from funext fun x ↦ hG_eval hv x,
      eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (hK_nn hv),
      eLpNorm_norm (hf := aestronglyMeasurable_im_mul_deriv_slice hf hv)]
  have hG_toReal : ∀ {v : ℝ} (hv : 0 < v),
      ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) pe volume) =
        2 ^ (1 + α) * (D v * (v ^ α / (y + v) ^ (1 + α))) := by
    intro v hv; rw [hG_slice hv, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hK_nn hv)]
    dsimp [D, K]; ring
  have hint_G : IntegrableOn
      (fun v : ℝ ↦ ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) pe volume)) (Set.Ioi y) :=
    IntegrableOn.congr_fun_ae
      ((hint_y.mono_set (Set.Ioi_subset_Ioi hy.le)).const_mul (2 ^ (1 + α)))
      ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun v hv ↦ (hG_toReal (hy.trans hv)).symm))
  have hae_y : ∀ᵐ v ∂volume.restrict (Set.Ioi y), D_enn v < ∞ :=
    ae_restrict_of_ae_restrict_of_subset (Set.Ioi_subset_Ioi hy.le) hae_D_fin
  have hmem_G : ∀ᵐ v ∂volume.restrict (Set.Ioi y), MemLp (fun x : ℝ ↦ G v x) pe volume := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi, hae_y] with v hv hv_fin
    rw [MemLp, hG_slice (hy.trans hv)]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hv_fin
  have hint_bound : (∫ v in Set.Ioi y, ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) pe volume)) ≤
      2 ^ (1 + α) * hilbertOpReal α D y := by
    rw [show (∫ v in Set.Ioi y, ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) pe volume)) =
      2 ^ (1 + α) * ∫ v in Set.Ioi y, D v * (v ^ α / (y + v) ^ (1 + α)) from by
        rw [← integral_const_mul]
        exact setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ hG_toReal (hy.trans hv)]
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_set hint_y
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun v hv ↦
        mul_nonneg ENNReal.toReal_nonneg
          (div_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hv).le α)
            (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hv]) _))))
      (Filter.Eventually.of_forall (Set.Ioi_subset_Ioi hy.le))) (Real.rpow_nonneg zero_le_two _)
  have hint_v_fin : (∫⁻ v in Set.Ioi y, eLpNorm (fun x : ℝ ↦ G v x) pe volume) < ∞ := by
    have heq_ofReal : (∫⁻ v in Set.Ioi y, eLpNorm (fun x : ℝ ↦ G v x) pe volume) =
        ∫⁻ v in Set.Ioi y,
          ENNReal.ofReal (ENNReal.toReal (eLpNorm (fun x : ℝ ↦ G v x) pe volume)) := by
      refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hae_D_fin] with v hv_pos hv_y
      have hfin_v : eLpNorm (fun x : ℝ ↦ G v x) pe volume < ∞ := by
        rw [hG_slice (hy.trans hv_y)]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hv_pos (hy.trans hv_y))
      exact (ENNReal.ofReal_toReal hfin_v.ne).symm
    rw [heq_ofReal, setLIntegral_ofReal_nonneg measurableSet_Ioi hint_G
      fun _ _ ↦ ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_lt_top
  have hae_pt_x : ∀ᵐ x ∂volume, ‖f (uhpCoord (y, x))‖ₑ ≤ ‖∫ v in Set.Ioi y, G v x‖ₑ := by
    filter_upwards [ae_lintegral_Ioi_lt_top_of_slice_fin hp.le hG_meas hG_nonneg hint_v_fin]
      with x hx_fin
    have hdom_v : ∀ v ∈ Set.Ioi y, ‖deriv f (uhpCoord (v, x))‖ₑ ≤ ENNReal.ofReal (G v x) := by
      intro v hv; have hvpos : 0 < v := hy.trans hv
      rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
      rw [hG_eval hvpos x, norm_mul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      calc ‖deriv f (uhpCoord (v, x))‖ = 1 * ‖deriv f (uhpCoord (v, x))‖ := (one_mul _).symm
        _ ≤ (K v * v) * ‖deriv f (uhpCoord (v, x))‖ :=
            mul_le_mul_of_nonneg_right (one_le_hilbertKernel_mul_self hα hy hv) (norm_nonneg _)
        _ = K v * (v * ‖deriv f (uhpCoord (v, x))‖) := by ring
    have hint_x : IntegrableOn (fun v : ℝ ↦ G v x) (Set.Ioi y) :=
      ⟨hG_meas.of_uncurry_right.aestronglyMeasurable, by
        rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioi fun v _ ↦
          Real.eNorm_of_nonneg (hG_nonneg v x)]; exact hx_fin⟩
    refine (enorm_le_setLIntegral_deriv_Ioi hf hdecay hy).trans
      ((setLIntegral_mono' measurableSet_Ioi hdom_v).trans_eq ?_)
    rw [setLIntegral_ofReal_nonneg measurableSet_Ioi hint_x fun v _ ↦ hG_nonneg v x,
      Real.eNorm_of_nonneg (setIntegral_nonneg measurableSet_Ioi fun v _ ↦ hG_nonneg v x)]
  exact (eLpNorm_mono_eNorm_ae (aestronglyMeasurable_uhpCoord_slice hf hy) hae_pt_x).trans
    ((eLpNorm_integral_le_integral_eLpNorm hp.le measurableSet_Ioi hG_meas
      hG_nonneg hint_G hmem_G).trans (ENNReal.ofReal_le_ofReal hint_bound))

private lemma memLp_derivSliceNorm_lineWeightMeasure {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hp : 1 < p) (hq : 1 < q) (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hderiv : MeasureTheory.MemProdLp
      (fun yx : ℝ × ℝ ↦ ((yx.1 : ℂ) * deriv f (uhpCoord yx)))
      (ENNReal.ofReal q) (ENNReal.ofReal p)
      (uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) volume) :
    MemLp
        (fun v : ℝ ↦ ((ENNReal.toReal (eLpNorm
          (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
          (ENNReal.ofReal p) volume) : ℝ) : ℂ))
        (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α) ∧
      ∀ᵐ v : ℝ ∂volume.restrict (Set.Ioi (0 : ℝ)),
        eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
          (ENNReal.ofReal p) volume < ∞ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqepos : 0 < ENNReal.ofReal q := ENNReal.ofReal_pos.mpr hq0
  have hqe0 : ENNReal.ofReal q ≠ 0 := hqepos.ne'
  have hqetop : ENNReal.ofReal q ≠ ∞ := ENNReal.ofReal_ne_top
  obtain ⟨_, hderiv_fin⟩ := MeasureTheory.memProdLp_iff.mp hderiv
  rw [MeasureTheory.eProdLpNorm_def] at hderiv_fin
  have hcont_deriv : ContinuousOn (fun vx : ℝ × ℝ ↦ ((vx.1 : ℂ) * deriv f (uhpCoord vx)))
      {vx : ℝ × ℝ | 0 < vx.1} :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
      ((hf.deriv UpperHalfPlane.isOpen_upperHalfPlaneSet).continuousOn.comp
        continuous_uhpCoord.continuousOn fun _ hvx ↦ uhpCoord_mem_upperHalfPlaneSet hvx)
  have hD_enn_meas : AEMeasurable
      (fun v : ℝ ↦ eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
        (ENNReal.ofReal p) volume)
      (lineWeightMeasure Φ ε k α) :=
    aemeasurable_slice_eLpNorm_of_continuousOn
      (g := fun v x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x)))) hp0
      (uhpVerticalMeasure_compl_Ioi (fun y ↦ (weightOmega Φ ε y) ^ k) α) hcont_deriv
  have hae_D_fin : ∀ᵐ v : ℝ ∂lineWeightMeasure Φ ε k α,
      eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
        (ENNReal.ofReal p) volume < ∞ := by
    have hint_lt := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hqe0 hqetop hderiv_fin
    filter_upwards [ae_lt_top' (hD_enn_meas.pow_const (ENNReal.ofReal q).toReal) hint_lt.ne]
      with v hv
    exact (ENNReal.rpow_lt_top_iff_of_pos (ENNReal.toReal_pos hqe0 hqetop)).mp hv
  have hDC_meas : AEStronglyMeasurable (fun v : ℝ ↦ ((ENNReal.toReal (eLpNorm
      (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
      (ENNReal.ofReal p) volume) : ℝ) : ℂ)) (lineWeightMeasure Φ ε k α) :=
    (Complex.measurable_ofReal.comp_aemeasurable
      (ENNReal.measurable_toReal.comp_aemeasurable hD_enn_meas)).aestronglyMeasurable
  have hDC_lt : eLpNorm (fun v : ℝ ↦ ((ENNReal.toReal (eLpNorm
      (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
      (ENNReal.ofReal p) volume) : ℝ) : ℂ))
      (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α) < ∞ := by
    have heq :
        eLpNorm (fun v : ℝ ↦ ((ENNReal.toReal (eLpNorm
          (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
          (ENNReal.ofReal p) volume) : ℝ) : ℂ))
          (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α) =
        eLpNorm (fun v : ℝ ↦ eLpNorm
          (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
          (ENNReal.ofReal p) volume)
          (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α) := by
      refine le_antisymm
        (eLpNorm_mono_eNorm_ae hDC_meas (hae_D_fin.mono fun v hv ↦ ?_))
        (eLpNorm_mono_eNorm_ae hD_enn_meas.aestronglyMeasurable (hae_D_fin.mono fun v hv ↦ ?_))
      · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hv.ne, eNorm_eq_self]
      · rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal hv.ne, eNorm_eq_self]
    exact heq.trans_lt hderiv_fin
  have h1 :
      (fun v : ℝ ↦ if eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
        (ENNReal.ofReal p) volume < ∞ then (1 : ℂ) else 0) =ᵐ[lineWeightMeasure Φ ε k α]
      fun _ ↦ (1 : ℂ) :=
    hae_D_fin.mono fun v hv ↦ ite_eq_left_iff.mpr fun h ↦ absurd hv h
  have hDC_memLp : MemLp (fun v : ℝ ↦ ((ENNReal.toReal (eLpNorm
      (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x))))
      (ENNReal.ofReal p) volume) : ℝ) : ℂ))
      (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α) := by
    rw [MemLp]; exact hDC_lt
  exact And.intro hDC_memLp
    (((lineWeightMeasure_ae_eq_iff hΦ.isGrowthFunction ε k α).mp h1).mono fun v hv ↦ by
      by_contra hnot; simp [hnot] at hv)

private lemma eMixedUhNorm_lt_top_of_hilbertOp_bound {Φ : ℝ → ℝ}
    {α p q : ℝ} (hp : 1 < p) (hq : 1 < q) (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    {C_H : ℝ}
    (hCH : ∀ g : Lp ℂ (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α),
      (∀ᵐ x ∂lineWeightMeasure Φ ε k α,
        IntegrableOn (fun v : ℝ ↦ g v * ((v ^ α / (x + v) ^ (1 + α) : ℝ) : ℂ)) (Set.Ioi 0)) ∧
      eLpNorm (hilbertOp α g) (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α) ≤
        ENNReal.ofReal C_H * eLpNorm g (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α))
    (gLp : Lp ℂ (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α))
    (hae_slice : ∀ᵐ y : ℝ ∂lineWeightMeasure Φ ε k α,
      eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (2 ^ (1 + α)) * ‖hilbertOp α gLp y‖ₑ) :
    MeasureTheory.eProdLpNorm (fun yx : ℝ × ℝ ↦ f (uhpCoord yx))
      (ENNReal.ofReal q) (ENNReal.ofReal p) (lineWeightMeasure Φ ε k α) volume < ∞ := by
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hhil_meas : StronglyMeasurable (hilbertOp α gLp) :=
    stronglyMeasurable_hilbertOp α (Lp.stronglyMeasurable gLp)
  have haemeas_lhs : AEMeasurable
      (fun y : ℝ ↦ eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume)
      (lineWeightMeasure Φ ε k α) :=
    aemeasurable_slice_eLpNorm_of_continuousOn hp0
      (uhpVerticalMeasure_compl_Ioi (fun y ↦ (weightOmega Φ ε y) ^ k) α)
      (hf.continuousOn.comp continuous_uhpCoord.continuousOn
        fun _ hyx ↦ uhpCoord_mem_upperHalfPlaneSet hyx)
  rw [MeasureTheory.eProdLpNorm_def]
  refine (eLpNorm_mono_eNorm_ae
    (g := fun y : ℝ ↦ ENNReal.ofReal (2 ^ (1 + α)) * ‖hilbertOp α gLp y‖ₑ)
    haemeas_lhs.aestronglyMeasurable
    (hae_slice.mono fun y hy ↦ by simpa only [eNorm_eq_self] using hy)).trans_lt ?_
  rw [eLpNorm_const_mul_ennreal_of_pos (p := ENNReal.ofReal q) (ENNReal.ofReal_pos.mpr hq0)]
  have hop_lt : eLpNorm (fun y : ℝ ↦ ‖hilbertOp α gLp y‖ₑ)
      (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α) < ∞ := by
    rw [eLpNorm_eNorm (hf := hhil_meas.aestronglyMeasurable)]
    exact (hCH gLp).2.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Lp.eLpNorm_lt_top gLp))
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hop_lt

/-- **Repaired sufficiency in `thm:derivcharact` (`ll. 580–587`)**: for $1 < p, q < \infty$,
$\alpha > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon}$, and $k \in \mathbb{R}$,
if $f$ is holomorphic on $\mathbb{C}_+$, $x + iy \mapsto y f'(x + iy)$ belongs to
$L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$, and $\lim_{y \to \infty} f(x + iy) = 0$ for every
$x \in \mathbb{R}$, then $f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$. -/
theorem memMixedBergman_of_memProdLp_im_mul_deriv {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hderiv : MeasureTheory.MemProdLp
      (fun yx : ℝ × ℝ ↦ ((yx.1 : ℂ) * deriv f (uhpCoord yx)))
      (ENNReal.ofReal q) (ENNReal.ofReal p)
      (uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) volume)
    (hdecay : ∀ x : ℝ, Tendsto (fun y : ℝ ↦ f (uhpCoord (y, x))) atTop (nhds 0)) :
    MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f := by
  refine memMixedBergman_of_eMixedUhNorm_lt_top hf ?_
  let D : ℝ → ℝ := fun v ↦ ENNReal.toReal
    (eLpNorm (fun x : ℝ ↦ ((v : ℂ) * deriv f (uhpCoord (v, x)))) (ENNReal.ofReal p) volume)
  let D_C : ℝ → ℂ := fun v ↦ (D v : ℂ)
  obtain ⟨hD_C_memLp, hae_D_fin_leb⟩ :=
    memLp_derivSliceNorm_lineWeightMeasure hΦ hp hq ε k hf hderiv
  obtain ⟨C_H, _, hCH⟩ := hilbertOp_bounded_of_one_lt hΦ hα hα hq (by nlinarith) ε k
  let gLp : Lp ℂ (ENNReal.ofReal q) (lineWeightMeasure Φ ε k α) := hD_C_memLp.toLp D_C
  have hgLp_ae_Ioi : (gLp : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioi 0)] D_C :=
    (lineWeightMeasure_ae_eq_iff hΦ.isGrowthFunction ε k α).mp (MemLp.coeFn_toLp hD_C_memLp)
  have hop_eq : hilbertOp α gLp = fun y : ℝ ↦ ((hilbertOpReal α D y : ℝ) : ℂ) := by
    rw [hilbertOp_congr_ae α hgLp_ae_Ioi]; ext y
    change ∫ v in Set.Ioi 0, ((D v : ℂ) * ((v ^ α / (y + v) ^ (1 + α) : ℝ) : ℂ)) =
      ((∫ v in Set.Ioi 0, D v * (v ^ α / (y + v) ^ (1 + α)) : ℝ) : ℂ)
    rw [show (fun v : ℝ ↦ ((D v : ℂ) * ((v ^ α / (y + v) ^ (1 + α) : ℝ) : ℂ))) =
      fun v : ℝ ↦ ((D v * (v ^ α / (y + v) ^ (1 + α)) : ℝ) : ℂ) from by ext v; push_cast; rfl]
    exact integral_ofReal (μ := volume.restrict (Set.Ioi 0))
  have hae_int_Ioi : ∀ᵐ y : ℝ ∂uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α,
      IntegrableOn (fun v : ℝ ↦ D v * (v ^ α / (y + v) ^ (1 + α))) (Set.Ioi 0) := by
    filter_upwards [(hCH gLp).1] with y hy
    have hcongr :
        (fun v : ℝ ↦ gLp v * ((v ^ α / (y + v) ^ (1 + α) : ℝ) : ℂ)) =ᵐ[volume.restrict (Set.Ioi 0)]
          fun v : ℝ ↦ ((D v * (v ^ α / (y + v) ^ (1 + α)) : ℝ) : ℂ) :=
      hgLp_ae_Ioi.mono fun v hv ↦ by dsimp only; rw [hv]; dsimp [D_C]; push_cast; rfl
    exact Complex.reCLM.integrable_comp (hy.congr_fun_ae hcongr)
  have hae_slice : ∀ᵐ y : ℝ ∂uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α,
      eLpNorm (fun x : ℝ ↦ f (uhpCoord (y, x))) (ENNReal.ofReal p) volume ≤
        ENNReal.ofReal (2 ^ (1 + α)) * ‖hilbertOp α gLp y‖ₑ := by
    filter_upwards [ae_iff.mpr
      (uhpVerticalMeasure_compl_Ioi (fun y ↦ (weightOmega Φ ε y) ^ k) α),
      hae_int_Ioi] with y hy_mem hint_y
    have hy : 0 < y := hy_mem
    have hhil_nn : 0 ≤ hilbertOpReal α D y :=
      setIntegral_nonneg measurableSet_Ioi fun v hv ↦
        mul_nonneg ENNReal.toReal_nonneg (div_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hv).le α)
          (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hv]) _))
    rw [hop_eq, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hhil_nn,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
    exact slice_eLpNorm_le_hilbertOp_of_decay hα hp hf hdecay hae_D_fin_leb hy hint_y
  exact eMixedUhNorm_lt_top_of_hilbertOp_bound hp hq ε k hf hCH gLp hae_slice

/-- **Repaired Theorem (`thm:derivcharact`, `ll. 557–563`)**: for $1 < p, q < \infty$,
$\alpha > -1$, $\Phi \in \mathscr{L} \cup \mathscr{U}$, $\vec{\varepsilon}$, $k \in \mathbb{R}$,
and a holomorphic function $f$ on $\mathbb{C}_+$ satisfying
$\lim_{y \to \infty} f(x + iy) = 0$ for every $x \in \mathbb{R}$,
$$f \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+) \iff
  (x + iy \mapsto y f'(x + iy)) \in L^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+).$$ -/
theorem memMixedBergman_iff_memProdLp_im_mul_deriv {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (ε : Bool × Bool) (k : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f UpperHalfPlane.upperHalfPlaneSet)
    (hdecay : ∀ x : ℝ, Tendsto (fun y : ℝ ↦ f (uhpCoord (y, x))) atTop (nhds 0)) :
    MemMixedBergman (fun y ↦ (weightOmega Φ ε y) ^ k) α p q f ↔
      MeasureTheory.MemProdLp
        (fun yx : ℝ × ℝ ↦ ((yx.1 : ℂ) * deriv f (uhpCoord yx)))
        (ENNReal.ofReal q) (ENNReal.ofReal p)
        (uhpVerticalMeasure (fun y ↦ (weightOmega Φ ε y) ^ k) α) volume :=
  ⟨fun hf ↦ memProdLp_im_mul_deriv_of_memMixedBergman hΦ hα hp.le hq.le ε k hf,
   fun hderiv ↦ memMixedBergman_of_memProdLp_im_mul_deriv hΦ hα hp hq ε k hf hderiv hdecay⟩

end Sufficiency

end

end Papers.arxiv_2401_02507
