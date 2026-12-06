module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_07503.FirstMoment

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.RpowLaplace
import TauCeti.Probability.Process.Progressive

/-!
# Truncated Power Representation, Generator Laplace Identities, and Gronwall Moment Finiteness

Formalization under standard Lean axioms of the truncated Laplace power representation and
Gronwall moment-finiteness proof for Proposition `\label{moments_r}` of Barski–Łochowski
(`arXiv:2402.07503v1`, Section 3.2):
- `cp`, `truncRpow`, `lintegral_rpow_eq_laplace`, `integral_rpow_eq_laplace_of_integrable`.
- `genLaplaceComb`, `genLaplaceComb_eq_generator_add`, `genLaplaceComb_split`,
  `cp_integral_genLaplaceComb_eq`, `laplace_comp_sub_eq_double_integral`, `cp_diff_eq_prod`.
- `gronwall_of_integral_le`, `exists_uniform_gronwall_const_truncRpow`,
  `integrable_rpow_of_lt_one_two`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2402_07503

/-- Normalization constant $c_p = p (p - 1) / \Gamma(2 - p)$ ($p \in (1, 2)$). -/
def cp (p : ℝ) : ℝ := p * (p - 1) / Real.Gamma (2 - p)

/-- Definitional unfolding of `cp`. -/
theorem cp_def (p : ℝ) : cp p = p * (p - 1) / Real.Gamma (2 - p) := by rfl

/-- Strict positivity of `cp p` for $p \in (1, 2)$. -/
theorem cp_pos {p : ℝ} (hp : p ∈ Ioo 1 2) : 0 < cp p := by
  rw [cp_def]
  exact div_pos (mul_pos (zero_lt_one.trans hp.1) (by linarith [hp.1]))
    (Real.Gamma_pos_of_pos (by linarith [hp.2]))

/-- Exact compensated Laplace identity $c_p \int_0^\infty (e^{-\lambda z} - 1 + \lambda z)
\lambda^{-1 - p}\,\mathrm{d}\lambda = z^p$ for $p \in (1, 2)$ and $z \ge 0$. -/
theorem cp_mul_integral_exp_sub {p z : ℝ} (hp : p ∈ Ioo 1 2) (hz : 0 ≤ z) :
    cp p * ∫ lam in Ioi (0 : ℝ), (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p) = z ^ p := by
  rw [integral_exp_sub_one_add_mul_rpow hp hz, cp_def]
  have hΓ : Real.Gamma (2 - p) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hp.2])).ne'
  have hpp : p * (p - 1) ≠ 0 := (mul_pos (zero_lt_one.trans hp.1) (by linarith [hp.1])).ne'
  field_simp [hΓ, hpp]; simp [hpp]

/-- Truncated compensated Laplace power $z \mapsto c_p \int_\varepsilon^\infty
(e^{-\lambda z} - 1 + \lambda z) \lambda^{-1 - p}\,\mathrm{d}\lambda$ ($\varepsilon > 0$). -/
def truncRpow (ε p z : ℝ) : ℝ :=
  cp p * ∫ lam in Ioi ε, (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p)

/-- Definitional unfolding of `truncRpow`. -/
theorem truncRpow_def (ε p z : ℝ) :
    truncRpow ε p z =
      cp p * ∫ lam in Ioi ε, (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p) := by rfl

/-- Nonnegativity of `truncRpow ε p z` for $p \in (1, 2)$ and $\varepsilon > 0$. -/
theorem truncRpow_nonneg {ε p z : ℝ} (hp : p ∈ Ioo 1 2) (hε : 0 < ε) :
    0 ≤ truncRpow ε p z := by
  rw [truncRpow_def]
  exact mul_nonneg (cp_pos hp).le (setIntegral_nonneg measurableSet_Ioi fun lam hlam ↦ mul_nonneg
    (by linarith [Real.add_one_le_exp (-lam * z)]) (Real.rpow_nonneg (hε.trans hlam).le _))

/-- Monotone upper bound `truncRpow ε p z ≤ z ^ p` for $p \in (1, 2)$, $\varepsilon > 0$, and
$z \ge 0$. -/
theorem truncRpow_le_rpow {ε p z : ℝ} (hp : p ∈ Ioo 1 2) (hε : 0 < ε) (hz : 0 ≤ z) :
    truncRpow ε p z ≤ z ^ p := by
  rw [truncRpow_def]
  exact (mul_le_mul_of_nonneg_left (setIntegral_mono_set
    (integrableOn_exp_sub_one_add_mul_rpow hp hz)
    ((ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ mul_nonneg
      (by linarith [Real.add_one_le_exp (-lam * z)]) (Real.rpow_nonneg hlam.le _))
    (ae_of_all _ (Ioi_subset_Ioi hε.le))) (cp_pos hp).le).trans_eq (cp_mul_integral_exp_sub hp hz)

private lemma truncRpow_le_mul_self {ε p z : ℝ} (hp : p ∈ Ioo 1 2) (hε : 0 < ε) (hz : 0 ≤ z) :
    truncRpow ε p z ≤ (cp p * (ε ^ (1 - p) / (p - 1))) * z := by
  have hval_rp : ∫ lam in Ioi ε, lam ^ (-p) = ε ^ (1 - p) / (p - 1) := by
    rw [integral_Ioi_rpow_of_lt (by linarith [hp.1]) hε, show -p + 1 = 1 - p by ring]
    field_simp [show p - 1 ≠ 0 by linarith [hp.1], show 1 - p ≠ 0 by linarith [hp.1]]; ring
  have hmono : ∫ lam in Ioi ε, (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p) ≤
      ∫ lam in Ioi ε, z * lam ^ (-p) := by
    refine setIntegral_mono_on ((integrableOn_exp_sub_one_add_mul_rpow hp hz).mono_set
      (Ioi_subset_Ioi hε.le)) ((integrableOn_Ioi_rpow_of_lt (by linarith [hp.1]) hε).const_mul z)
      measurableSet_Ioi fun lam hlam ↦ ?_
    have hlam0 : 0 < lam := hε.trans hlam
    have hpow : lam * lam ^ (-1 - p) = lam ^ (-p) := by
      rw [← Real.rpow_one_add' hlam0.le (by linarith [hp.1] : 1 + (-1 - p) ≠ 0)]; congr 1; ring
    have h1 : Real.exp (-lam * z) - 1 + lam * z ≤ lam * z := by
      linarith [Real.exp_le_one_iff.mpr (by nlinarith : -lam * z ≤ 0)]
    exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hlam0.le _)).trans_eq
      (by rw [← hpow]; ring)
  rw [MeasureTheory.integral_const_mul, hval_rp] at hmono
  rw [truncRpow_def]
  exact (mul_le_mul_of_nonneg_left hmono (cp_pos hp).le).trans_eq (by ring)

private lemma continuousOn_truncRpow {ε p : ℝ} (hp : p ∈ Ioo 1 2) (hε : 0 < ε) :
    ContinuousOn (truncRpow ε p) (Ici 0) := by
  have hfun : truncRpow ε p = fun z ↦
      cp p * ∫ lam in Ioi ε, (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p) :=
    funext (truncRpow_def ε p)
  rw [hfun]
  intro z₀ hz₀; let M : ℝ := z₀ + 1
  have hM : ContinuousOn (fun z : ℝ ↦ ∫ lam in Ioi ε,
      (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p)) (Icc 0 M) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine MeasureTheory.continuous_of_dominated (bound := fun lam : ℝ ↦ M * lam ^ (-p))
      (fun z ↦ ((Continuous.continuousOn (f := fun lam : ℝ ↦
          Real.exp (-lam * (z : ℝ)) - 1 + lam * (z : ℝ)) (by fun_prop)).mul
        (continuousOn_id.rpow_const fun lam hlam ↦ Or.inl (hε.trans hlam).ne')).aestronglyMeasurable
        measurableSet_Ioi)
      (fun z ↦ (ae_restrict_mem measurableSet_Ioi).mono fun lam (hlam : ε < lam) ↦ ?_)
      ((integrableOn_Ioi_rpow_of_lt (by linarith [hp.1] : -p < -1) hε).const_mul M)
      (ae_of_all _ fun lam ↦ by fun_prop)
    have hlam0 : 0 < lam := hε.trans hlam
    have hb1 : 0 ≤ Real.exp (-lam * (z : ℝ)) - 1 + lam * (z : ℝ) := by
      linarith [Real.add_one_le_exp (-lam * (z : ℝ))]
    have hb2 : Real.exp (-lam * (z : ℝ)) - 1 + lam * (z : ℝ) ≤ lam * M := by
      have hexp1 : Real.exp (-lam * (z : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam0.le) z.2.1)
      nlinarith [z.2.2]
    have hpow : lam * lam ^ (-1 - p) = lam ^ (-p) := by
      rw [← Real.rpow_one_add' hlam0.le (by linarith [hp.1] : 1 + (-1 - p) ≠ 0)]; congr 1; ring
    rw [Real.norm_of_nonneg (mul_nonneg hb1 (Real.rpow_nonneg hlam0.le _))]
    exact (mul_le_mul_of_nonneg_right hb2 (Real.rpow_nonneg hlam0.le _)).trans_eq
      (by rw [← hpow]; ring)
  exact ((hM z₀ ⟨hz₀, by simp [M]⟩).mono_left (nhdsWithin_le_iff.mpr
    (mem_nhdsWithin.mpr ⟨Iio M, isOpen_Iio, by simp [M], fun x hx ↦ ⟨hx.2, hx.1.le⟩⟩))).const_mul _

private lemma integrable_truncRpow {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {ε p : ℝ} (hp : p ∈ Ioo 1 2) (hε : 0 < ε) {Z : Ω → ℝ} (hZm : Measurable Z)
    (hZnn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZi : Integrable Z μ) :
    Integrable (fun ω ↦ truncRpow ε p (Z ω)) μ :=
  ((hZi.const_mul (cp p * (ε ^ (1 - p) / (p - 1)))).mono'
    ((((continuousOn_truncRpow hp hε).comp_continuous (continuous_const.max continuous_id)
      fun _ ↦ le_max_left 0 _).measurable.comp hZm).aestronglyMeasurable.congr
      (hZnn.mono fun ω hω ↦ by simp only [Function.comp_apply, id_eq, max_eq_right hω]))
    (hZnn.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (truncRpow_nonneg hp hε)]
      exact truncRpow_le_mul_self hp hε hω))

private lemma rpow_lt_one_le_truncRpow {p q : ℝ} (hp : p ∈ Ioo 1 2) (hq : q ∈ Ioo 0 1) :
    ∃ C > 0, (∀ ε' ∈ Ioc 0 1, ∀ z' ≥ 0, z' ^ q ≤ 1 + C * truncRpow ε' p z') := by
  let k : ℝ → ℝ := fun u ↦ (Real.exp (-u) - 1 + u) * u ^ (-1 - p)
  have hk_int : ∀ a > (0 : ℝ), IntegrableOn k (Ioi a) volume := fun a ha ↦
    ((integrableOn_exp_sub_one_add_mul_rpow hp zero_le_one).mono_set
      (Ioi_subset_Ioi ha.le)).congr_fun (fun _ _ ↦ by simp [k]) measurableSet_Ioi
  have hk_nn : ∀ a > (0 : ℝ), ∀ᵐ u ∂(volume.restrict (Ioi a)), 0 ≤ k u := fun a ha ↦
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ mul_nonneg
      (by linarith [Real.add_one_le_exp (-u)]) (Real.rpow_nonneg (ha.trans hu).le _)
  let J2 : ℝ := ∫ u in Ioi (2 : ℝ), k u
  have hJ2_pos : 0 < J2 := (setIntegral_pos_iff_support_of_nonneg_ae (hk_nn 2 two_pos)
    (hk_int 2 two_pos)).mpr (by
      rw [inter_eq_right.mpr fun u hu ↦ (mul_pos (by
        linarith [Real.add_one_lt_exp (x := -u) (neg_ne_zero.mpr (two_pos.trans hu).ne')])
        (Real.rpow_pos_of_pos (two_pos.trans hu) _)).ne']; simp)
  let c1 : ℝ := cp p * J2
  let c2 : ℝ := cp p * (1 / 2) / (p - 1)
  have hc1_pos : 0 < c1 := mul_pos (cp_pos hp) hJ2_pos
  have hc2_pos : 0 < c2 := div_pos (mul_pos (cp_pos hp) one_half_pos) (by linarith [hp.1])
  let C : ℝ := max c1⁻¹ c2⁻¹
  have hC_pos : 0 < C := lt_max_of_lt_left (inv_pos.mpr hc1_pos)
  refine ⟨C, hC_pos, fun ε' hε' z' hz' ↦ ?_⟩
  rcases le_or_gt z' 1 with hz1 | hz1
  · linarith [Real.rpow_le_one hz' hz1 hq.1.le,
      mul_nonneg hC_pos.le (truncRpow_nonneg (z := z') hp hε'.1)]
  · have hz'_pos : 0 < z' := zero_lt_one.trans hz1
    have hscale : truncRpow ε' p z' = cp p * z' ^ p * ∫ u in Ioi (ε' * z'), k u := by
      have hcongr : ∫ lam in Ioi ε', (Real.exp (-lam * z') - 1 + lam * z') * lam ^ (-1 - p) =
          ∫ lam in Ioi ε', z' ^ (1 + p) * k (z' * lam) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun lam hlam ↦ ?_
        have hcancel : z' ^ (1 + p) * z' ^ (-1 - p) = 1 := by
          rw [← Real.rpow_add hz'_pos, show 1 + p + (-1 - p) = 0 by ring, Real.rpow_zero]
        dsimp only [k]; rw [Real.mul_rpow hz'_pos.le (hε'.1.trans hlam).le,
          show -(z' * lam) = -lam * z' by ring, mul_comm z' lam]
        calc (Real.exp (-lam * z') - 1 + lam * z') * lam ^ (-1 - p)
            = z' ^ (1 + p) * z' ^ (-1 - p) *
                ((Real.exp (-lam * z') - 1 + lam * z') * lam ^ (-1 - p)) := by rw [hcancel, one_mul]
          _ = _ := by ring
      have hzp : z' ^ (1 + p) * z'⁻¹ = z' ^ p := by
        rw [Real.rpow_add hz'_pos, Real.rpow_one]; field_simp [hz'_pos.ne']
      rw [truncRpow_def, hcongr, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_comp_mul_left_Ioi k ε' hz'_pos, smul_eq_mul, mul_comm z' ε']
      rw [← mul_assoc (z' ^ (1 + p)), hzp]; ring
    rcases le_or_gt (ε' * z') 2 with hεz | hεz
    · have hJ_ge := setIntegral_mono_set (hk_int (ε' * z') (mul_pos hε'.1 hz'_pos))
        (hk_nn _ (mul_pos hε'.1 hz'_pos)) (ae_of_all _ (Ioi_subset_Ioi hεz))
      have hz_pq := Real.rpow_le_rpow_of_exponent_le hz1.le (hq.2.le.trans hp.1.le)
      have hz_tr : z' ^ p ≤ C * truncRpow ε' p z' :=
        (show z' ^ p = c1⁻¹ * (cp p * z' ^ p * J2) by
          dsimp [c1]; field_simp [(cp_pos hp).ne', hJ2_pos.ne']).trans_le
          (((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ_ge
            (mul_nonneg (cp_pos hp).le (Real.rpow_nonneg hz' p)))
            (inv_pos.mpr hc1_pos).le).trans_eq (by rw [← hscale])).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (truncRpow_nonneg hp hε'.1)))
      linarith
    · have hJ_ge : (1 / 2 : ℝ) * ((ε' * z') ^ (1 - p) / (p - 1)) ≤
          ∫ u in Ioi (ε' * z'), k u := by
        have hval_rp : ∫ u in Ioi (ε' * z'), (1 / 2 : ℝ) * u ^ (-p) =
            (1 / 2 : ℝ) * ((ε' * z') ^ (1 - p) / (p - 1)) := by
          rw [MeasureTheory.integral_const_mul,
            integral_Ioi_rpow_of_lt (by linarith [hp.1]) (two_pos.trans hεz),
            show -p + 1 = 1 - p by ring]
          field_simp [show p - 1 ≠ 0 by linarith [hp.1], show 1 - p ≠ 0 by linarith [hp.1]]; ring
        rw [← hval_rp]; refine setIntegral_mono_on
          ((integrableOn_Ioi_rpow_of_lt (by linarith [hp.1]) (two_pos.trans hεz)).const_mul _)
          (hk_int _ (two_pos.trans hεz)) measurableSet_Ioi fun u hu ↦ ?_
        have hu2 : 2 ≤ u := (hεz.trans hu).le
        have hpow : u * u ^ (-1 - p) = u ^ (-p) := by
          rw [← Real.rpow_one_add' (two_pos.trans_le hu2).le
            (by linarith [hp.1] : 1 + (-1 - p) ≠ 0)]; congr 1; ring
        dsimp only [k]
        rw [show (1 / 2 : ℝ) * u ^ (-p) = ((1 / 2 : ℝ) * u) * u ^ (-1 - p) by rw [← hpow]; ring]
        exact mul_le_mul_of_nonneg_right (by linarith [Real.exp_pos (-u)])
          (Real.rpow_nonneg (two_pos.trans_le hu2).le _)
      have hε_pow : 1 ≤ ε' ^ (1 - p) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε'.1 hε'.2 (sub_nonpos.mpr hp.1.le)
      have htr_ge : c2 * z' ≤ truncRpow ε' p z' := by
        rw [hscale]
        have hprod : z' ^ p * (ε' * z') ^ (1 - p) = ε' ^ (1 - p) * z' := by
          rw [Real.mul_rpow hε'.1.le hz', ← mul_assoc, mul_comm (z' ^ p), mul_assoc,
            ← Real.rpow_add hz'_pos, show p + (1 - p) = 1 by ring, Real.rpow_one]
        calc c2 * z' = cp p * (1 / 2) / (p - 1) * (1 * z') := by dsimp [c2]; ring
          _ ≤ cp p * (1 / 2) / (p - 1) * (ε' ^ (1 - p) * z') :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hε_pow hz') (by positivity)
          _ = cp p * z' ^ p * ((1 / 2 : ℝ) * ((ε' * z') ^ (1 - p) / (p - 1))) := by
              rw [← hprod]; ring
          _ ≤ cp p * z' ^ p * ∫ u in Ioi (ε' * z'), k u :=
              mul_le_mul_of_nonneg_left hJ_ge (mul_nonneg (cp_pos hp).le (Real.rpow_nonneg hz' p))
      have hz_q1 : z' ^ q ≤ z' := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hz1.le hq.2.le
      have hz_tr : z' ≤ C * truncRpow ε' p z' :=
        (show z' = c2⁻¹ * (c2 * z') by field_simp [hc2_pos.ne']).trans_le
          ((mul_le_mul_of_nonneg_left htr_ge (inv_pos.mpr hc2_pos).le).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (truncRpow_nonneg hp hε'.1)))
      linarith

/-- Generator-plus-drift Laplace combination for `P : AgParams`. -/
def genLaplaceComb (P : AgParams) (lam z : ℝ) : ℝ :=
  P.a * lam * z * (1 - Real.exp (-lam * z)) + P.b * lam * (1 - Real.exp (-lam * z)) +
    (∑ k : Fin P.g, P.η k * lam ^ P.α k) * z * Real.exp (-lam * z)

/-- Definitional unfolding of `genLaplaceComb`. -/
theorem genLaplaceComb_def (P : AgParams) (lam z : ℝ) :
    genLaplaceComb P lam z =
      P.a * lam * z * (1 - Real.exp (-lam * z)) + P.b * lam * (1 - Real.exp (-lam * z)) +
        (∑ k : Fin P.g, P.η k * lam ^ P.α k) * z * Real.exp (-lam * z) := by rfl

/-- Exact identification of $\lambda (a z + b) + \mathcal{A}(\mathrm{expNegTest}\,\lambda)(z)$
with `genLaplaceComb P lam z` ($\lambda \ge 0$). -/
theorem genLaplaceComb_eq_generator_add (P : AgParams) {lam z : ℝ} (hlam : 0 ≤ lam) :
    lam * (P.a * z + P.b) +
        ProbabilityTheory.cbiGenerator P.toCBIParams (ProbabilityTheory.expNegTest lam) z =
      genLaplaceComb P lam z := by
  rw [ProbabilityTheory.cbiGenerator_expNegTest, P.branchingMechanism_toCBIParams hlam,
    P.immigrationMechanism_toCBIParams, P.branchingMech_def, P.immigrationMech_def,
    ProbabilityTheory.expNegTest_apply, genLaplaceComb_def]
  ring

/-- Integrability on $(0, \infty)$ of the $k$-th jump Laplace term in `genLaplaceComb` against
$\lambda^{-1 - p}$ ($p \in (1, \alpha_g)$, $z \ge 0$). -/
theorem integrableOn_genTerm3_comp (P : AgParams) {p z : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (hz : 0 ≤ z) (k : Fin P.g) :
    IntegrableOn (fun lam : ℝ ↦ P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)))
      (Ioi 0) volume := by
  rcases hz.eq_or_lt with rfl | hz_pos
  · simp
  · refine IntegrableOn.congr_fun ((TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi
      (by linarith [hp.2.trans_le (P.last_le_α k)] : 0 < P.α k - p) hz_pos).const_mul (P.η k * z))
      (fun lam _ ↦ ?_) measurableSet_Ioi
    rw [show (P.α k - p) - 1 = P.α k - 1 - p by ring, show -(z * lam) = -lam * z by ring]; ring

/-- Elementary bound $z e^{-\lambda z} \le \lambda^{-1}$ for $\lambda > 0$ and $z \ge 0$. -/
theorem r_mul_exp_neg_le {lam z : ℝ} (hlam : 0 < lam) (_hz : 0 ≤ z) :
    z * Real.exp (-lam * z) ≤ lam⁻¹ := by
  have h1 : lam * z ≤ Real.exp (lam * z) := by linarith [Real.add_one_le_exp (lam * z)]
  rw [show -lam * z = -(lam * z) by ring, Real.exp_neg]
  calc z * (Real.exp (lam * z))⁻¹ = lam⁻¹ * (lam * z / Real.exp (lam * z)) := by
        field_simp [hlam.ne']
    _ ≤ lam⁻¹ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (Real.exp_pos _)).mpr h1)
        (inv_nonneg.mpr hlam.le)
    _ = lam⁻¹ := mul_one _

/-- Pointwise bound on $|`genLaplaceComb`\,P\,\lambda\,z|$ linear in $z \ge 0$ for $\lambda > 0$.
-/
theorem abs_genLaplaceComb_le (P : AgParams) {lam z : ℝ} (hlam : 0 < lam) (hz : 0 ≤ z) :
    |genLaplaceComb P lam z| ≤
      (|P.a| * z + P.b) * lam + (∑ k : Fin P.g, P.η k * lam ^ P.α k) * lam⁻¹ := by
  have h1m : 0 ≤ 1 - Real.exp (-lam * z) ∧ 1 - Real.exp (-lam * z) ≤ 1 :=
    ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith)), by linarith [Real.exp_pos (-lam * z)]⟩
  have ha : |P.a * lam * z * (1 - Real.exp (-lam * z))| ≤ |P.a| * lam * z := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hlam.le, abs_of_nonneg hz, abs_of_nonneg h1m.1]
    exact mul_le_of_le_one_right (mul_nonneg (mul_nonneg (abs_nonneg _) hlam.le) hz) h1m.2
  have hb : |P.b * lam * (1 - Real.exp (-lam * z))| ≤ P.b * lam := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg P.hb hlam.le), abs_of_nonneg h1m.1]
    exact mul_le_of_le_one_right (mul_nonneg P.hb hlam.le) h1m.2
  have hsnn : 0 ≤ ∑ k : Fin P.g, P.η k * lam ^ P.α k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (P.hη_pos k).le (Real.rpow_nonneg hlam.le _)
  have hc : |(∑ k : Fin P.g, P.η k * lam ^ P.α k) * z * Real.exp (-lam * z)| ≤
      (∑ k : Fin P.g, P.η k * lam ^ P.α k) * lam⁻¹ := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hsnn hz) (Real.exp_nonneg _)), mul_assoc]
    exact mul_le_mul_of_nonneg_left (r_mul_exp_neg_le hlam hz) hsnn
  rw [genLaplaceComb_def]
  exact ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)).trans_eq (by ring)

/-- Norm bound for `genLaplaceComb P lam z * lam ^ (-1 - p)` when $\lambda > 0$ and $z \ge 0$. -/
theorem norm_genLaplaceComb_mul_rpow_le (P : AgParams) {p lam z : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (hlam : 0 < lam) (hz : 0 ≤ z) :
    ‖genLaplaceComb P lam z * lam ^ (-1 - p)‖ ≤
      (|P.a| * z + P.b) * lam ^ (-p) + ∑ k : Fin P.g, P.η k * lam ^ (P.α k - 2 - p) := by
  have hlam1 : lam * lam ^ (-1 - p) = lam ^ (-p) := by
    rw [← Real.rpow_one_add' hlam.le (by linarith [hp.1] : 1 + (-1 - p) ≠ 0)]; congr 1; ring
  have hlam_k : ∀ k : Fin P.g, lam ^ P.α k * lam⁻¹ * lam ^ (-1 - p) = lam ^ (P.α k - 2 - p) :=
    fun k ↦ by
      rw [← Real.rpow_neg_one lam, ← Real.rpow_add hlam, ← Real.rpow_add hlam]; congr 1; ring
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hlam.le _)]
  refine (mul_le_mul_of_nonneg_right (abs_genLaplaceComb_le P hlam hz)
    (Real.rpow_nonneg hlam.le _)).trans_eq ?_
  rw [add_mul, mul_assoc (|P.a| * z + P.b), hlam1, Finset.sum_mul, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
    rw [mul_assoc (P.η k), mul_assoc (P.η k), hlam_k k]

/-- Joint product measurability of `(lam, x) ↦ genLaplaceComb P lam (Z x) * lam ^ (-1 - p)`. -/
theorem measurable_genLaplaceComb_mul_rpow (P : AgParams) (p : ℝ) {α : Type*}
    {mα : MeasurableSpace α} {Z : α → ℝ} (hZm : Measurable Z) :
    Measurable (fun q : ℝ × α ↦ genLaplaceComb P q.1 (Z q.2) * q.1 ^ (-1 - p)) := by
  have hZq : Measurable (fun q : ℝ × α ↦ Z q.2) := hZm.comp measurable_snd
  have hrew : (fun q : ℝ × α ↦ genLaplaceComb P q.1 (Z q.2) * q.1 ^ (-1 - p)) = fun q ↦
      (P.a * q.1 * Z q.2 * (1 - Real.exp (-q.1 * Z q.2)) +
        P.b * q.1 * (1 - Real.exp (-q.1 * Z q.2)) +
        (∑ k : Fin P.g, P.η k * q.1 ^ P.α k) * Z q.2 * Real.exp (-q.1 * Z q.2)) *
        q.1 ^ (-1 - p) := funext fun q ↦ by rw [genLaplaceComb_def]
  rw [hrew]
  refine (((((measurable_fst.const_mul P.a).mul hZq).mul
    (measurable_const.sub (Real.continuous_exp.measurable.comp
      ((measurable_fst.neg).mul hZq)))).add
    ((measurable_fst.const_mul P.b).mul
      (measurable_const.sub (Real.continuous_exp.measurable.comp
        ((measurable_fst.neg).mul hZq))))).add
    (((Finset.measurable_sum Finset.univ fun k _ ↦
      (measurable_fst.pow_const (P.α k)).const_mul (P.η k)).mul hZq).mul
      (Real.continuous_exp.measurable.comp ((measurable_fst.neg).mul hZq)))).mul
    (measurable_fst.pow_const (-1 - p))

/-- Joint product integrability on `(Ioi ε) × ν` of `(lam, x) ↦ genLaplaceComb P lam (Z x) *
lam ^ (-1 - p)` when $\varepsilon > 0$ and $Z \in L^1(\nu)$ is nonnegative. -/
theorem integrable_genLaplaceComb_prod (P : AgParams) {α : Type*}
    {mα : MeasurableSpace α} {ν : Measure α} [IsFiniteMeasure ν] {Z : α → ℝ}
    (hZm : Measurable Z) (hZnn : ∀ x, 0 ≤ Z x) (hZi : Integrable Z ν)
    {p ε : ℝ} (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (hε : 0 < ε) :
    Integrable (fun q : ℝ × α ↦ genLaplaceComb P q.1 (Z q.2) * q.1 ^ (-1 - p))
      ((volume.restrict (Ioi ε)).prod ν) := by
  have hint_1 : Integrable (fun q : ℝ × α ↦ q.1 ^ (-p) * (|P.a| * Z q.2 + P.b))
      ((volume.restrict (Ioi ε)).prod ν) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith [hp.1] : -p < -1) hε).mul_prod
      ((hZi.const_mul |P.a|).add (integrable_const P.b))
  have hint_k : ∀ k : Fin P.g, Integrable (fun q : ℝ × α ↦ P.η k * q.1 ^ (P.α k - 2 - p))
      ((volume.restrict (Ioi ε)).prod ν) := fun k ↦
    ((integrableOn_Ioi_rpow_of_lt
      (by linarith [hp.1, (P.hα_mem k).2] : P.α k - 2 - p < -1) hε).const_mul (P.η k)).comp_fst ν
  refine (hint_1.add (MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hint_k k)).mono'
    (measurable_genLaplaceComb_mul_rpow P p hZm).aestronglyMeasurable ?_
  have hae : ∀ᵐ q ∂((volume.restrict (Ioi ε)).prod ν), ε < q.1 := by
    rw [ae_iff, show {q : ℝ × α | ¬ ε < q.1} = Iic ε ×ˢ univ by ext; simp, Measure.prod_prod,
      Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty, zero_mul]
  filter_upwards [hae] with q hq1
  simpa only [Pi.add_apply, mul_comm (q.1 ^ (-p))] using
    norm_genLaplaceComb_mul_rpow_le P hp (hε.trans hq1) (hZnn q.2)

/-- Exact splitting of $\int_\varepsilon^\infty `genLaplaceComb`\,P\,\lambda\,z\,
\lambda^{-1 - p}\,\mathrm{d}\lambda$ into its three integrable drift and jump components
($\varepsilon \ge 0$, $z \ge 0$). -/
theorem genLaplaceComb_split (P : AgParams) {p ε z : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (hε : 0 ≤ ε) (hz : 0 ≤ z) :
    IntegrableOn (fun lam ↦ genLaplaceComb P lam z * lam ^ (-1 - p)) (Ioi ε) volume ∧
      ∫ lam in Ioi ε, genLaplaceComb P lam z * lam ^ (-1 - p) =
        P.a * z * (∫ lam in Ioi ε, lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) +
        P.b * (∫ lam in Ioi ε, lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) +
        ∑ k : Fin P.g, P.η k *
          ∫ lam in Ioi ε, z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p) := by
  have hp2 : p < 2 := hp.2.trans_le (P.hα_mem P.lastIdx).2
  have h12_int := (integrableOn_laplace_weight_one_sub_exp hp.1 hp2 hz).mono_set
    (Ioi_subset_Ioi hε)
  have hk_int : ∀ k : Fin P.g,
      IntegrableOn (fun lam ↦ P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)))
        (Ioi ε) volume := fun k ↦
    (integrableOn_genTerm3_comp P hp hz k).mono_set (Ioi_subset_Ioi hε)
  have h12_sum : IntegrableOn (fun lam ↦ (P.a * z) * (lam * (1 - Real.exp (-lam * z)) *
      lam ^ (-1 - p)) + P.b * (lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)))
      (Ioi ε) volume := (h12_int.const_mul (P.a * z)).add (h12_int.const_mul P.b)
  have h3_int : IntegrableOn (fun lam ↦ ∑ k : Fin P.g,
      P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p))) (Ioi ε) volume :=
    MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hk_int k
  have hrew : ∀ lam ∈ Ioi ε, genLaplaceComb P lam z * lam ^ (-1 - p) =
      (P.a * z) * (lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) +
      P.b * (lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) +
      ∑ k : Fin P.g, P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)) := fun lam hlam ↦ by
    have hlam0 : 0 < lam := hε.trans_lt hlam
    have hsum : (∑ k : Fin P.g, P.η k * lam ^ P.α k) * z * Real.exp (-lam * z) * lam ^ (-1 - p) =
        ∑ k : Fin P.g, P.η k * (z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)) := by
      rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show P.η k * lam ^ P.α k * z * Real.exp (-lam * z) * lam ^ (-1 - p) =
          P.η k * (z * Real.exp (-lam * z) * (lam ^ P.α k * lam ^ (-1 - p))) by ring,
        ← Real.rpow_add hlam0, show P.α k + (-1 - p) = P.α k - 1 - p by ring]
    rw [genLaplaceComb_def, add_mul, add_mul, hsum]; ring
  refine ⟨(h12_sum.add h3_int).congr_fun
      (fun lam hlam ↦ (hrew lam hlam).symm) measurableSet_Ioi, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_add h12_sum h3_int,
    integral_add (h12_int.const_mul _) (h12_int.const_mul _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hk_int k]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ MeasureTheory.integral_const_mul _ _

/-- Exact identification $c_p \int_0^\infty `genLaplaceComb`\,P\,\lambda\,z\,\lambda^{-1 - p}\,
\mathrm{d}\lambda = \Psi_p(z^p)$ (`P.autonomousMomentField p (z ^ p)`) for $p \in (1, \alpha_g)$
and $z \ge 0$. -/
theorem cp_integral_genLaplaceComb_eq (P : AgParams) {p z : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (hz : 0 ≤ z) :
    IntegrableOn (fun lam ↦ genLaplaceComb P lam z * lam ^ (-1 - p)) (Ioi 0) volume ∧
      cp p * ∫ lam in Ioi (0 : ℝ), genLaplaceComb P lam z * lam ^ (-1 - p) =
        P.autonomousMomentField p (z ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp.1
  have hp2 : p < 2 := hp.2.trans_le (P.hα_mem P.lastIdx).2
  obtain ⟨hint, hsplit⟩ := genLaplaceComb_split P hp le_rfl hz
  refine ⟨hint, ?_⟩
  have hz_m1 : z * z ^ (p - 1) = z ^ p := by
    rcases hz.eq_or_lt with rfl | hz_pos
    · simp [Real.zero_rpow hp0.ne']
    · rw [← Real.rpow_one_add' hz_pos.le (by linarith [hp.1] : 1 + (p - 1) ≠ 0)]; congr 1; ring
  have hz_pow : ∀ θ : ℝ, (z ^ p) ^ (θ / p) = z ^ θ :=
    fun θ ↦ by rw [← Real.rpow_mul hz, mul_div_cancel₀ _ hp0.ne']
  rw [hsplit, mul_add, mul_add]
  have h1 : cp p * (P.a * z * ∫ lam in Ioi (0 : ℝ),
        lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) = P.a * p * z ^ p := by
    rw [mul_left_comm (cp p), cp_def, laplace_weight_one_sub_exp hp.1 hp2 hz, ← hz_m1]; ring
  have h2 : cp p * (P.b * ∫ lam in Ioi (0 : ℝ),
        lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) =
      P.b * p * (z ^ p) ^ ((p - 1) / p) := by
    rw [mul_left_comm (cp p), cp_def, laplace_weight_one_sub_exp hp.1 hp2 hz, hz_pow (p - 1)]; ring
  have h3 : cp p * ∑ k : Fin P.g, P.η k *
        ∫ lam in Ioi (0 : ℝ), z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p) =
      ∑ k : Fin P.g, if P.α k = 2 then P.η k * (p * (p - 1)) * (z ^ p) ^ ((p - 1) / p) else
        P.momentCoeff p k * (z ^ p) ^ ((p + 1 - P.α k) / p) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_left_comm (cp p), cp_def]
    by_cases hk : P.α k = 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hk, show (2 : ℝ) - 1 - p = 1 - p by ring,
        laplace_weight_mul_exp_one_sub_p hp.1 hp2 hz, hz_pow (p - 1)]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk,
        laplace_weight_mul_exp_alpha_sub_one_sub_p hp.1 (hp.2.trans_le (P.last_le_α k))
          (lt_of_le_of_ne (P.hα_mem k).2 hk) hz, hz_pow (p + 1 - P.α k), P.momentCoeff_def]
      ring
  have hfirst : (⟨0, P.hg⟩ : Fin P.g) = P.firstIdx := rfl
  rw [h1, h2, h3, P.autonomousMomentField_def, max_eq_right (Real.rpow_nonneg hz p),
    P.diffCoeff_def, hfirst]
  change P.a * p * z ^ p + P.b * p * (z ^ p) ^ ((p - 1) / p) +
      ∑ k : Fin P.g, (if P.α k = 2 then P.η k * (p * (p - 1)) * (z ^ p) ^ ((p - 1) / p) else
        P.momentCoeff p k * (z ^ p) ^ ((p + 1 - P.α k) / p)) = _
  by_cases h2' : P.α P.firstIdx = 2
  · have hfilt : Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2) =
        Finset.univ.erase P.firstIdx := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      exact ⟨fun hk ↦ ⟨fun hEq ↦ hk.ne (hEq ▸ h2'), trivial⟩, fun h ↦ P.α_lt_two_of_ne_first h.1⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ P.firstIdx), hfilt]
    have hsum_er : ∑ k ∈ Finset.univ.erase P.firstIdx,
          (if P.α k = 2 then P.η k * (p * (p - 1)) * (z ^ p) ^ ((p - 1) / p) else
            P.momentCoeff p k * (z ^ p) ^ ((p + 1 - P.α k) / p)) =
        ∑ k ∈ Finset.univ.erase P.firstIdx,
          P.momentCoeff p k * (z ^ p) ^ ((p + 1 - P.α k) / p) := Finset.sum_congr rfl fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ absurd h (P.α_lt_two_of_ne_first (Finset.mem_erase.mp hk).1).ne
    rw [hsum_er]; simp only [h2', ↓reduceIte]; ring
  · have hk_lt : ∀ k : Fin P.g, P.α k < 2 := fun k ↦ (eq_or_ne k P.firstIdx).elim
      (fun h ↦ h ▸ lt_of_le_of_ne (P.hα_mem P.firstIdx).2 h2') P.α_lt_two_of_ne_first
    have hfilt : Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2) = Finset.univ :=
      Finset.filter_true_of_mem fun k _ ↦ hk_lt k
    have hsum_all : ∑ k : Fin P.g,
          (if P.α k = 2 then P.η k * (p * (p - 1)) * (z ^ p) ^ ((p - 1) / p) else
            P.momentCoeff p k * (z ^ p) ^ ((p + 1 - P.α k) / p)) =
        ∑ k : Fin P.g, P.momentCoeff p k * (z ^ p) ^ ((p + 1 - P.α k) / p) :=
      Finset.sum_congr rfl fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hk_lt k).ne
    rw [hsum_all, hfilt]; simp only [h2', ↓reduceIte]; ring

/-- Uniform exponential Gronwall constant for `genLaplaceComb` against `truncRpow` over
$\varepsilon \in (0, 1]$ and $z \ge 0$ ($p \in (1, \alpha_g)$). -/
theorem exists_uniform_gronwall_const_truncRpow (P : AgParams) {p : ℝ}
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z ≥ 0,
      cp p * ∫ lam in Ioi ε, genLaplaceComb P lam z * lam ^ (-1 - p) ≤
        K * (1 + truncRpow ε p z) := by
  have hp2 : p < 2 := hp.2.trans_le (P.hα_mem P.lastIdx).2
  have hp12 : p ∈ Ioo 1 2 := ⟨hp.1, hp2⟩
  obtain ⟨C₀, hC₀_pos, hbd₀⟩ :=
    rpow_lt_one_le_truncRpow (q := p - 1) hp12 ⟨by linarith [hp.1], by linarith [hp2]⟩
  have hk_ex : ∀ k : Fin P.g, ∃ Ck > 0, ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ z ≥ 0,
      z ^ (if P.α k = 2 then p - 1 else p + 1 - P.α k) ≤ 1 + Ck * truncRpow ε p z := fun k ↦ by
    by_cases hk : P.α k = 2
    · simp only [hk, ↓reduceIte]; exact ⟨C₀, hC₀_pos, hbd₀⟩
    · simp only [hk, ↓reduceIte]
      exact rpow_lt_one_le_truncRpow (q := p + 1 - P.α k) hp12
        ⟨by linarith [hp.1, (P.hα_mem k).2], by linarith [hp.2.trans_le (P.last_le_α k)]⟩
  choose Ck hCk_pos hCk_bd using hk_ex
  let w : Fin P.g → ℝ := fun k ↦
    if P.α k = 2 then p * (p - 1) else Real.Gamma (P.α k - p) * cp p
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
    dsimp [w]; split_ifs
    · exact mul_nonneg (zero_lt_one.trans hp.1).le (by linarith [hp.1])
    · exact mul_nonneg (Real.Gamma_pos_of_pos (by linarith [hp.2.trans_le (P.last_le_α k)])).le
        (cp_pos hp12).le
  let K : ℝ := 2 * |P.a| + P.b * p * (1 + C₀) + ∑ k : Fin P.g, P.η k * w k * (1 + Ck k)
  refine ⟨K, add_nonneg (add_nonneg (by positivity)
      (mul_nonneg (mul_nonneg P.hb (zero_lt_one.trans hp.1).le) (by linarith [hC₀_pos])))
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (P.hη_pos k).le (hw_nn k))
        (by linarith [hCk_pos k])), fun ε hε z hz ↦ ?_⟩
  obtain ⟨_, hsplit⟩ := genLaplaceComb_split P hp hε.1.le hz
  have htr_nn : 0 ≤ truncRpow ε p z := truncRpow_nonneg hp12 hε.1
  have ht1 : cp p * (P.a * z * ∫ lam in Ioi ε, lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) ≤
      2 * |P.a| * (1 + truncRpow ε p z) := by
    have hnn : 0 ≤ ∫ lam in Ioi ε, lam * z * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p) :=
      setIntegral_nonneg measurableSet_Ioi fun lam hlam ↦ mul_nonneg (mul_nonneg
        (mul_nonneg (hε.1.trans hlam).le hz) (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [hε.1.trans hlam, hz])))) (Real.rpow_nonneg (hε.1.trans hlam).le _)
    have hle2 : ∫ lam in Ioi ε, lam * z * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p) ≤
        2 * ∫ lam in Ioi ε, (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_mono_on
        (IntegrableOn.congr_fun (((integrableOn_laplace_weight_one_sub_exp hp.1 hp2 hz).mono_set
          (Ioi_subset_Ioi hε.1.le)).const_mul z) (fun _ _ ↦ by ring) measurableSet_Ioi)
        (((integrableOn_exp_sub_one_add_mul_rpow hp12 hz).mono_set
          (Ioi_subset_Ioi hε.1.le)).const_mul 2) measurableSet_Ioi fun lam hlam ↦ ?_
      rcases hz.eq_or_lt with rfl | hz_pos
      · simp
      · have ht := (exp_neg_sub_one_add_lt_mul_lt_two_mul (mul_pos (hε.1.trans hlam) hz_pos)).2
        rw [mul_comm (1 - Real.exp _), ← neg_mul] at ht
        exact (mul_le_mul_of_nonneg_right ht.le (Real.rpow_nonneg (hε.1.trans hlam).le _)).trans_eq
          (by ring)
    have hrew : z * ∫ lam in Ioi ε, lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p) =
        ∫ lam in Ioi ε, lam * z * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p) := by
      rw [← MeasureTheory.integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    have hstep := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_abs_self P.a) hnn).trans
        (mul_le_mul_of_nonneg_left hle2 (abs_nonneg _))) (cp_pos hp12).le
    rw [show cp p * (P.a * z * ∫ lam in Ioi ε, lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) =
        cp p * (P.a * ∫ lam in Ioi ε, lam * z * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) by
      rw [← hrew]; ring]
    refine hstep.trans ?_
    calc cp p * (|P.a| *
          (2 * ∫ lam in Ioi ε, (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p)))
        = 2 * |P.a| * truncRpow ε p z := by rw [truncRpow_def]; ring
      _ ≤ 2 * |P.a| * (1 + truncRpow ε p z) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have ht2 : cp p * (P.b * ∫ lam in Ioi ε, lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) ≤
      P.b * p * (1 + C₀) * (1 + truncRpow ε p z) := by
    have hmono := setIntegral_mono_set (integrableOn_laplace_weight_one_sub_exp hp.1 hp2 hz)
      ((ae_restrict_mem measurableSet_Ioi).mono fun lam (hlam : 0 < lam) ↦
        mul_nonneg (mul_nonneg hlam.le (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))))
          (Real.rpow_nonneg hlam.le _)) (ae_of_all _ (Ioi_subset_Ioi hε.1.le))
    have hstep : cp p * (P.b * ∫ lam in Ioi ε, lam * (1 - Real.exp (-lam * z)) * lam ^ (-1 - p)) ≤
        P.b * p * z ^ (p - 1) := by
      rw [mul_left_comm (cp p) P.b]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono (cp_pos hp12).le)
        P.hb).trans_eq ?_
      rw [cp_def, laplace_weight_one_sub_exp hp.1 hp2 hz]; ring
    have hbdz : z ^ (p - 1) ≤ (1 + C₀) * (1 + truncRpow ε p z) := by
      have h := hbd₀ ε hε z hz; nlinarith [hC₀_pos, htr_nn]
    exact hstep.trans ((mul_le_mul_of_nonneg_left hbdz
      (mul_nonneg P.hb (zero_lt_one.trans hp.1).le)).trans_eq (by ring))
  have ht3 : cp p * ∑ k : Fin P.g, P.η k *
        ∫ lam in Ioi ε, z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p) ≤
      (∑ k : Fin P.g, P.η k * w k * (1 + Ck k)) * (1 + truncRpow ε p z) := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_mono := setIntegral_mono_set (integrableOn_genTerm3_comp P hp hz k)
      ((ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ mul_nonneg (P.hη_pos k).le
        (mul_nonneg (mul_nonneg hz (Real.exp_nonneg _)) (Real.rpow_nonneg hlam.le _)))
      (ae_of_all _ (Ioi_subset_Ioi hε.1.le))
    simp_rw [MeasureTheory.integral_const_mul] at hk_mono
    have hck_bd : z ^ (if P.α k = 2 then p - 1 else p + 1 - P.α k) ≤
        (1 + Ck k) * (1 + truncRpow ε p z) := by
      have h := hCk_bd k ε hε z hz; nlinarith [hCk_pos k, htr_nn]
    have hstep : cp p * (P.η k * ∫ lam in Ioi (0 : ℝ),
          z * Real.exp (-lam * z) * lam ^ (P.α k - 1 - p)) =
        P.η k * w k * z ^ (if P.α k = 2 then p - 1 else p + 1 - P.α k) := by
      dsimp only [w]; rw [cp_def]; by_cases hk : P.α k = 2
      · simp only [hk, ↓reduceIte]; rw [show (2 : ℝ) - 1 - p = 1 - p by ring,
          mul_left_comm (p * (p - 1) / Real.Gamma (2 - p)),
          laplace_weight_mul_exp_one_sub_p hp.1 hp2 hz]; ring
      · simp only [hk, ↓reduceIte]; rw [mul_left_comm (p * (p - 1) / Real.Gamma (2 - p)),
          laplace_weight_mul_exp_alpha_sub_one_sub_p hp.1
            (hp.2.trans_le (P.last_le_α k)) (lt_of_le_of_ne (P.hα_mem k).2 hk) hz]; ring
    exact (mul_le_mul_of_nonneg_left hk_mono (cp_pos hp12).le).trans_eq hstep |>.trans
      ((mul_le_mul_of_nonneg_left hck_bd (mul_nonneg (P.hη_pos k).le (hw_nn k))).trans_eq (by ring))
  rw [hsplit, mul_add, mul_add]; dsimp only [K]; linarith

/-- Tonelli identity in $\mathbb{R}_{\ge 0}^\infty$ relating the $p$-th moment of a nonnegative
integrable random variable $Z$ to its compensated Laplace transform ($p \in (1, 2)$). -/
theorem lintegral_rpow_eq_laplace {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Ioo 1 2) {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZnn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZi : Integrable Z μ) :
    ENNReal.ofReal ((cp p)⁻¹) * ∫⁻ ω, ENNReal.ofReal ((max 0 (Z ω)) ^ p) ∂μ =
      ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal
        (((∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) * lam ^ (-1 - p)) := by
  let Zp : Ω → ℝ := fun ω ↦ max 0 (Z ω)
  have hZp_m : Measurable Zp := measurable_const.max hZm
  have hZp_ae : Zp =ᵐ[μ] Z := hZnn.mono fun ω hω ↦ max_eq_right hω
  have hZp_i : Integrable Zp μ := hZi.congr hZp_ae.symm
  let F : ℝ → Ω → ℝ := fun lam ω ↦ (Real.exp (-lam * Zp ω) - 1 + lam * Zp ω) * lam ^ (-1 - p)
  have hF_m : Measurable (Function.uncurry F) :=
    (((Real.continuous_exp.measurable.comp
      ((measurable_fst.neg).mul (hZp_m.comp measurable_snd))).sub measurable_const).add
      (measurable_fst.mul (hZp_m.comp measurable_snd))).mul (measurable_fst.pow_const (-1 - p))
  have hF_nn : ∀ lam > (0 : ℝ), ∀ ω, 0 ≤ F lam ω := fun lam hlam ω ↦
    mul_nonneg (by linarith [Real.add_one_le_exp (-lam * Zp ω)]) (Real.rpow_nonneg hlam.le _)
  have hswap := MeasureTheory.lintegral_lintegral_swap (f := fun lam ω ↦ ENNReal.ofReal (F lam ω))
    (μ := volume.restrict (Ioi (0 : ℝ))) (ν := μ) hF_m.ennreal_ofReal.aemeasurable
  have hlhs : ∫⁻ lam in Ioi (0 : ℝ), ∫⁻ ω, ENNReal.ofReal (F lam ω) ∂μ =
      ∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal
        (((∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) * lam ^ (-1 - p)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun lam (hlam : 0 < lam) ↦ ?_
    have hexp_i :=
      integrable_exp_neg_mul (μ := μ) hZp_m (ae_of_all _ fun _ ↦ le_max_left 0 _) hlam.le
    have hF_i : Integrable (F lam) μ :=
      ((hexp_i.sub (integrable_const 1)).add (hZp_i.const_mul lam)).mul_const (lam ^ (-1 - p))
    have hI_eq : ∫ ω, F lam ω ∂μ =
        ((∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) * lam ^ (-1 - p) := by
      dsimp only [F]
      rw [MeasureTheory.integral_mul_const, integral_exp_neg_sub_one_add_mul_eq (μ := μ) hZp_m
        (ae_of_all _ fun _ ↦ le_max_left 0 _) hZp_i hlam.le,
        integral_congr_ae (hZp_ae.mono fun ω hω ↦ congrArg (fun x ↦ Real.exp (-lam * x)) hω),
        integral_congr_ae hZp_ae]
    rw [← ofReal_integral_eq_lintegral_ofReal hF_i (ae_of_all _ (hF_nn lam hlam)), hI_eq]
  have hrhs : ∫⁻ ω, (∫⁻ lam in Ioi (0 : ℝ), ENNReal.ofReal (F lam ω)) ∂μ =
      ENNReal.ofReal ((cp p)⁻¹) * ∫⁻ ω, ENNReal.ofReal (Zp ω ^ p) ∂μ := by
    rw [← lintegral_const_mul _ (hZp_m.pow_const p).ennreal_ofReal]
    refine lintegral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    have hZω : 0 ≤ Zp ω := le_max_left 0 (Z ω)
    have h_eq := ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_sub_one_add_mul_rpow hp hZω)
      ((ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦ hF_nn lam hlam ω)
    rw [integral_exp_sub_one_add_mul_rpow hp hZω,
      show Real.Gamma (2 - p) / (p * (p - 1)) = (cp p)⁻¹ by rw [cp_def, inv_div],
      ENNReal.ofReal_mul (inv_pos.mpr (cp_pos hp)).le] at h_eq
    exact h_eq.symm
  exact (hrhs.symm.trans hswap.symm).trans hlhs

private lemma continuousOn_laplaceDiff {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hZm : Measurable Z) (hZnn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) :
    ContinuousOn (fun lam : ℝ ↦
      (∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) (Ici 0) := by
  have heq : EqOn (fun lam : ℝ ↦ ∫ ω, Real.exp (-lam * Z ω) ∂μ)
      (fun lam : ℝ ↦ ∫ ω, Real.exp (-lam * max 0 (Z ω)) ∂μ) (Ici 0) := fun _ _ ↦
    integral_congr_ae (hZnn.mono fun ω hω ↦ by dsimp only; rw [max_eq_right hω])
  have hcont : ContinuousOn (fun lam : ℝ ↦ ∫ ω, Real.exp (-lam * max 0 (Z ω)) ∂μ) (Ici 0) :=
    continuousOn_of_dominated (bound := fun _ ↦ (1 : ℝ))
      (fun lam _ ↦ (Real.continuous_exp.measurable.comp
        ((measurable_const.max hZm).const_mul (-lam))).aestronglyMeasurable)
      (fun lam hlam ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp hlam, le_max_left 0 (Z ω)]))
      (integrable_const 1)
      (ae_of_all _ fun ω ↦ Continuous.continuousOn (f := fun lam : ℝ ↦
        Real.exp (-lam * max 0 (Z ω))) (by fun_prop))
  exact ((hcont.congr heq).sub continuousOn_const).add (continuousOn_id.mul continuousOn_const)

/-- Exact real-valued Laplace representation of the $p$-th moment of a nonnegative integrable
random variable $Z$ with finite $p$-th moment ($p \in (1, 2)$). -/
theorem integral_rpow_eq_laplace_of_integrable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {p : ℝ} (hp : p ∈ Ioo 1 2) {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZnn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZi : Integrable Z μ)
    (hZpi : Integrable (fun ω ↦ Z ω ^ p) μ) :
    IntegrableOn (fun lam : ℝ ↦
        ((∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) * lam ^ (-1 - p))
        (Ioi 0) volume ∧
      ∫ ω, Z ω ^ p ∂μ = cp p * ∫ lam in Ioi (0 : ℝ),
        ((∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) * lam ^ (-1 - p) := by
  let L : ℝ → ℝ := fun lam ↦ (∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)
  have hL_nn : ∀ lam > (0 : ℝ), 0 ≤ L lam := fun lam hlam ↦ by
    dsimp [L]; rw [← integral_exp_neg_sub_one_add_mul_eq (μ := μ) hZm hZnn hZi hlam.le]
    exact integral_nonneg_of_ae (hZnn.mono fun ω _ ↦
      show (0 : ℝ) ≤ Real.exp (-lam * Z ω) - 1 + lam * Z ω by
        linarith [Real.add_one_le_exp (-lam * Z ω)])
  have hton := lintegral_rpow_eq_laplace hp hZm hZnn hZi
  have hZp_ae : (fun ω ↦ (max 0 (Z ω)) ^ p) =ᵐ[μ] fun ω ↦ Z ω ^ p :=
    hZnn.mono fun ω hω ↦ by dsimp only; rw [max_eq_right hω]
  have hl_lhs : ENNReal.ofReal ((cp p)⁻¹) * ∫⁻ ω, ENNReal.ofReal ((max 0 (Z ω)) ^ p) ∂μ =
      ENNReal.ofReal ((cp p)⁻¹ * ∫ ω, Z ω ^ p ∂μ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hZpi.congr hZp_ae.symm)
        (ae_of_all _ fun ω ↦ Real.rpow_nonneg (le_max_left _ _) _),
      integral_congr_ae hZp_ae, ENNReal.ofReal_mul (inv_pos.mpr (cp_pos hp)).le]
  have hcont : ContinuousOn (fun lam ↦ L lam * lam ^ (-1 - p)) (Ioi 0) :=
    ((continuousOn_laplaceDiff hZm hZnn).mono Ioi_subset_Ici_self).mul
      (continuousOn_id.rpow_const fun lam hlam ↦ Or.inl hlam.ne')
  have hfin : IntegrableOn (fun lam ↦ L lam * lam ^ (-1 - p)) (Ioi 0) volume := by
    refine ⟨hcont.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [HasFiniteIntegral]
    refine (setLIntegral_congr_fun measurableSet_Ioi fun lam (hlam : 0 < lam) ↦
      Real.eNorm_eq_ofReal (mul_nonneg (hL_nn lam hlam) (Real.rpow_nonneg hlam.le _))).trans_lt ?_
    rw [← hton, hl_lhs]; exact ENNReal.ofReal_lt_top
  refine ⟨hfin, ?_⟩
  have heq := ofReal_integral_eq_lintegral_ofReal hfin
    ((ae_restrict_mem measurableSet_Ioi).mono fun lam hlam ↦
      mul_nonneg (hL_nn lam hlam) (Real.rpow_nonneg hlam.le _))
  have hval := (ENNReal.ofReal_eq_ofReal_iff
    (mul_nonneg (inv_pos.mpr (cp_pos hp)).le
      (integral_nonneg_of_ae (hZnn.mono fun ω hω ↦ Real.rpow_nonneg hω _)))
    (setIntegral_nonneg measurableSet_Ioi fun lam hlam ↦
      mul_nonneg (hL_nn lam hlam) (Real.rpow_nonneg hlam.le _))).mp
    (hl_lhs.symm.trans (hton.trans heq.symm))
  rw [← hval, ← mul_assoc, mul_inv_cancel₀ (cp_pos hp).ne', one_mul]

private lemma truncRpow_integral_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p ε : ℝ} (hp : p ∈ Ioo 1 2) (hε : 0 < ε) {Z : Ω → ℝ}
    (hZm : Measurable Z) (hZnn : ∀ᵐ ω ∂μ, 0 ≤ Z ω) (hZi : Integrable Z μ) :
    IntegrableOn (fun lam : ℝ ↦
        ((∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) * lam ^ (-1 - p))
        (Ioi ε) volume ∧
      ∫ ω, truncRpow ε p (Z ω) ∂μ = cp p * ∫ lam in Ioi ε,
        ((∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) * lam ^ (-1 - p) := by
  let Zp : Ω → ℝ := fun ω ↦ max 0 (Z ω)
  have hZp_m : Measurable Zp := measurable_const.max hZm
  have hZp_ae : Zp =ᵐ[μ] Z := hZnn.mono fun ω hω ↦ max_eq_right hω
  let F : ℝ × Ω → ℝ := fun q ↦ (Real.exp (-q.1 * Zp q.2) - 1 + q.1 * Zp q.2) * q.1 ^ (-1 - p)
  have hm_F : Measurable F :=
    (((Real.continuous_exp.measurable.comp ((measurable_fst.neg).mul
      (hZp_m.comp measurable_snd))).sub measurable_const).add
      (measurable_fst.mul (hZp_m.comp measurable_snd))).mul (measurable_fst.pow_const (-1 - p))
  have hint_F : Integrable F ((volume.restrict (Ioi ε)).prod μ) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by linarith [hp.1] : -p < -1) hε).mul_prod
      (hZi.congr hZp_ae.symm)).mono' hm_F.aestronglyMeasurable ?_
    have hae : ∀ᵐ q ∂((volume.restrict (Ioi ε)).prod μ), ε < q.1 := by
      rw [ae_iff, show {q : ℝ × Ω | ¬ ε < q.1} = Iic ε ×ˢ univ by ext; simp, Measure.prod_prod,
        Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty, zero_mul]
    filter_upwards [hae] with q hq1
    have hq1_pos : 0 < q.1 := hε.trans hq1
    have hb1 : 0 ≤ Real.exp (-q.1 * Zp q.2) - 1 + q.1 * Zp q.2 := by
      linarith [Real.add_one_le_exp (-q.1 * Zp q.2)]
    have hb2 : Real.exp (-q.1 * Zp q.2) - 1 + q.1 * Zp q.2 ≤ q.1 * Zp q.2 := by
      linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hq1_pos.le) (le_max_left 0 (Z q.2)))]
    have hpow : q.1 * q.1 ^ (-1 - p) = q.1 ^ (-p) := by
      rw [← Real.rpow_one_add' hq1_pos.le (by linarith [hp.1] : 1 + (-1 - p) ≠ 0)]; congr 1; ring
    rw [Real.norm_of_nonneg (mul_nonneg hb1 (Real.rpow_nonneg hq1_pos.le _))]
    exact (mul_le_mul_of_nonneg_right hb2 (Real.rpow_nonneg hq1_pos.le _)).trans_eq
      (by rw [← hpow]; ring)
  have hinner : ∀ lam ∈ Ioi ε, ∫ ω, F (lam, ω) ∂μ =
      ((∫ ω, Real.exp (-lam * Z ω) ∂μ) - 1 + lam * (∫ ω, Z ω ∂μ)) * lam ^ (-1 - p) :=
    fun lam hlam ↦ by
      dsimp only [F]
      rw [MeasureTheory.integral_mul_const, integral_exp_neg_sub_one_add_mul_eq (μ := μ) hZp_m
        (ae_of_all _ fun _ ↦ le_max_left 0 _) (hZi.congr hZp_ae.symm) (hε.trans hlam).le,
        integral_congr_ae (hZp_ae.mono fun ω hω ↦ congrArg (fun x ↦ Real.exp (-lam * x)) hω),
        integral_congr_ae hZp_ae]
  refine ⟨hint_F.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono hinner), ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hinner, MeasureTheory.integral_integral_swap hint_F,
    ← MeasureTheory.integral_const_mul]
  exact integral_congr_ae (hZp_ae.symm.mono fun ω hω ↦ by dsimp only [F]; rw [truncRpow_def, hω])

/-- Joint product measurability of `(u, ω) ↦ max 0 (R (min u.toNNReal T) ω)`. -/
theorem measurable_RT {P : AgParams} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) (T : ℝ≥0) :
    Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ max 0 (R (min u.toNNReal T) ω)) := by
  have hCBI := isAgProcess_iff.mp hAg
  have hprog := hCBI.markov.stronglyAdapted.isStronglyProgressive_of_isRightContinuous fun ω ↦
    (hCBI.markov.isCadlag ω).isRightContinuous
  have hRm : Measurable (fun q : Set.Iic T × Ω ↦ R q.1 q.2) :=
    (hprog T).measurable.mono (MeasurableSpace.prod_mono le_rfl (ℱ.le T)) le_rfl
  have hcl : Measurable (fun u : ℝ ↦ (⟨min u.toNNReal T, min_le_right _ _⟩ : Set.Iic T)) :=
    Measurable.subtype_mk (continuous_real_toNNReal.min continuous_const).measurable
  exact measurable_const.max (hRm.comp ((hcl.comp measurable_fst).prodMk measurable_snd))

/-- Joint product integrability of `(u, ω) ↦ max 0 (R (min u.toNNReal T) ω)` on
`(Ioc s t) × (Prob r₀)` for `0 ≤ s` and `t ≤ T`. -/
theorem integrable_RT_prod (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {T : ℝ≥0}
    (hm_RT : Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦
      max 0 (R (min u.toNNReal T) ω)))
    {s t : ℝ} (hs : 0 ≤ s) (htT : t ≤ (T : ℝ)) :
    Integrable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦ max 0 (R (min u.toNNReal T) ω))
      ((volume.restrict (Ioc s t)).prod (Prob r₀)) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_meanRate P r₀).continuousOn (s := Icc 0 (T : ℝ)))
  refine ⟨hm_RT.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lintegral_prod _ hm_RT.eNorm.aemeasurable]
  have hbd : ∀ u ∈ Ioc s t,
      ∫⁻ ω, ‖max 0 (R (min u.toNNReal T) ω)‖ₑ ∂(Prob r₀) ≤ ENNReal.ofReal M := fun u hu ↦ by
    have hu0 : 0 ≤ u := hs.trans hu.1.le
    have huT : u ≤ (T : ℝ) := hu.2.trans htT
    have hmin : min u.toNNReal T = u.toNNReal :=
      min_eq_left (Real.toNNReal_le_iff_le_coe.mpr huT)
    have hae : (fun ω ↦ ‖max 0 (R (min u.toNNReal T) ω)‖ₑ) =ᵐ[Prob r₀]
        fun ω ↦ ENNReal.ofReal (R u.toNNReal ω) :=
      (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
        dsimp only; rw [hmin, max_eq_right (hω u.toNNReal), Real.eNorm_eq_ofReal (hω u.toNNReal)]
    rw [lintegral_congr_ae hae,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_rate_of_isAgProcess P hAg hr₀ _)
        ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ hω u.toNNReal),
      integral_rate_eq_meanRate P hAg hr₀ u.toNNReal, Real.coe_toNNReal u hu0]
    exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using hM u ⟨hu0, huT⟩))
  calc ∫⁻ u in Ioc s t, ∫⁻ ω, ‖max 0 (R (min u.toNNReal T) ω)‖ₑ ∂(Prob r₀)
      ≤ ∫⁻ _ in Ioc s t, ENNReal.ofReal M :=
        lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ hbd u hu)
    _ < ∞ := by
        rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Fixed-time integrability and mean of `ω ↦ max 0 (R (min u.toNNReal T) ω)` (`u ≤ T`). -/
theorem integrable_RT_at (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {T : ℝ≥0} {u : ℝ} (huT : u ≤ (T : ℝ)) :
    Integrable (fun ω ↦ max 0 (R (min u.toNNReal T) ω)) (Prob r₀) ∧
      ∫ ω, max 0 (R (min u.toNNReal T) ω) ∂(Prob r₀) = P.meanRate r₀ (u.toNNReal : ℝ) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  have hmin : min u.toNNReal T = u.toNNReal := min_eq_left (Real.toNNReal_le_iff_le_coe.mpr huT)
  have hae : (fun ω ↦ max 0 (R (min u.toNNReal T) ω)) =ᵐ[Prob r₀] fun ω ↦ R u.toNNReal ω :=
    (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by dsimp only; rw [hmin, max_eq_right (hω _)]
  exact ⟨(integrable_rate_of_isAgProcess P hAg hr₀ u.toNNReal).congr hae.symm,
    (integral_congr_ae hae).trans (integral_rate_eq_meanRate P hAg hr₀ u.toNNReal)⟩

/-- Martingale-problem difference formula for the compensated Laplace transform over $[s, t]$ in
terms of `genLaplaceComb`. -/
theorem laplace_comp_sub_eq_double_integral (P : AgParams) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ : ℝ} (hr₀ : 0 ≤ r₀) {T : ℝ≥0}
    (hm_RT : Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦
      max 0 (R (min u.toNNReal T) ω)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ (T : ℝ)) {lam : ℝ} (hlam : 0 < lam) :
    ((∫ ω, Real.exp (-lam * R t.toNNReal ω) ∂(Prob r₀)) - 1 + lam * P.meanRate r₀ t) -
        ((∫ ω, Real.exp (-lam * R s.toNNReal ω) ∂(Prob r₀)) - 1 + lam * P.meanRate r₀ s) =
      ∫ q : ℝ × Ω, genLaplaceComb P lam (max 0 (R (min q.1.toNNReal T) q.2))
        ∂((volume.restrict (Ioc s t)).prod (Prob r₀)) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  let RT : ℝ → Ω → ℝ := fun u ω ↦ max 0 (R (min u.toNNReal T) ω)
  let μ_uΩ : Measure (ℝ × Ω) := (volume.restrict (Ioc s t)).prod (Prob r₀)
  let L_lam : ℝ → ℝ :=
    ProbabilityTheory.cbiGenerator P.toCBIParams (ProbabilityTheory.expNegTest lam)
  have hL_rew : ∀ z : ℝ, 0 ≤ z → L_lam z =
      -(P.branchingMech lam * z + P.b * lam) * Real.exp (-lam * z) := fun z _ ↦ by
    dsimp [L_lam]; rw [ProbabilityTheory.cbiGenerator_expNegTest,
      P.branchingMechanism_toCBIParams hlam.le, P.immigrationMechanism_toCBIParams,
      P.immigrationMech_def, ProbabilityTheory.expNegTest_apply]
  have hL_bd : ∀ z : ℝ, 0 ≤ z → |L_lam z| ≤ |P.branchingMech lam| * lam⁻¹ + P.b * lam :=
    fun z hz ↦ by
      rw [hL_rew z hz, show -(P.branchingMech lam * z + P.b * lam) * Real.exp (-lam * z) =
        -(P.branchingMech lam * (z * Real.exp (-lam * z)) + P.b * lam * Real.exp (-lam * z)) by
          ring, abs_neg]
      have h1 : |P.branchingMech lam * (z * Real.exp (-lam * z))| ≤
          |P.branchingMech lam| * lam⁻¹ := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg hz (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_left (r_mul_exp_neg_le hlam hz) (abs_nonneg _)
      have h2 : |P.b * lam * Real.exp (-lam * z)| ≤ P.b * lam := by
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg P.hb hlam.le) (Real.exp_nonneg _))]
        exact mul_le_of_le_one_right (mul_nonneg P.hb hlam.le)
          (Real.exp_le_one_iff.mpr (by nlinarith))
      exact (abs_add_le _ _).trans (add_le_add h1 h2)
  have hL_clamped_cont : Continuous (fun w : ℝ ↦ L_lam (max 0 w)) :=
    ((Continuous.continuousOn (f := fun w : ℝ ↦ -(P.branchingMech lam * w + P.b * lam) *
      Real.exp (-lam * w)) (by fun_prop)).congr (s := Ici 0) fun w hw ↦ hL_rew w hw).comp_continuous
      (continuous_const.max continuous_id) fun x ↦ mem_Ici.mpr (le_max_left 0 x)
  have hint_L_prod : Integrable (fun q : ℝ × Ω ↦ L_lam (RT q.1 q.2)) μ_uΩ :=
    Integrable.of_bound ((hL_clamped_cont.measurable.comp hm_RT).aestronglyMeasurable.congr
      (ae_of_all _ fun q ↦ congrArg L_lam (max_eq_right (le_max_left 0 _))))
      (|P.branchingMech lam| * lam⁻¹ + P.b * lam)
      (ae_of_all _ fun p ↦ by rw [Real.norm_eq_abs]; exact hL_bd (RT p.1 p.2) (le_max_left _ _))
  have hmp := hCBI.martingaleProblem hr₀
  have hmem := ProbabilityTheory.expNegTest_mem_atsTestDomain hlam
  have hf_exp : ∀ u₀ : ℝ≥0,
      Integrable (fun ω ↦ ProbabilityTheory.expNegTest lam (R u₀ ω)) (Prob r₀) := fun u₀ ↦
    (integrable_exp_neg_mul ((hCBI.markov.stronglyAdapted u₀).mono (ℱ.le u₀)).measurable
      ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ hω u₀) hlam.le).congr
      (ae_of_all _ fun ω ↦ by simp [ProbabilityTheory.expNegTest_apply])
  have hdiff_exp : (∫ ω, Real.exp (-lam * R t.toNNReal ω) ∂(Prob r₀)) -
        (∫ ω, Real.exp (-lam * R s.toNNReal ω) ∂(Prob r₀)) =
      ∫ u in Ioc s t, ∫ ω, L_lam (RT u ω) ∂(Prob r₀) := by
    have hs_id := hmp.integral_comp_sub_eq hmem (hf_exp s.toNNReal) (hf_exp 0)
    have ht_id := hmp.integral_comp_sub_eq hmem (hf_exp t.toNNReal) (hf_exp 0)
    simp_rw [ProbabilityTheory.expNegTest_apply] at ht_id hs_id
    have h1 : (∫ ω, Real.exp (-lam * R t.toNNReal ω) ∂(Prob r₀)) -
          (∫ ω, Real.exp (-lam * R s.toNNReal ω) ∂(Prob r₀)) =
        ∫ ω, ((∫ u in (0 : ℝ)..(t.toNNReal : ℝ), L_lam (R u.toNNReal ω)) -
          (∫ u in (0 : ℝ)..(s.toNNReal : ℝ), L_lam (R u.toNNReal ω))) ∂(Prob r₀) := by
      rw [show (∫ ω, Real.exp (-lam * R t.toNNReal ω) ∂(Prob r₀)) -
          (∫ ω, Real.exp (-lam * R s.toNNReal ω) ∂(Prob r₀)) =
        (∫ ω, Real.exp (-lam * R t.toNNReal ω) ∂(Prob r₀) -
          ∫ ω, Real.exp (-lam * R 0 ω) ∂(Prob r₀)) -
        (∫ ω, Real.exp (-lam * R s.toNNReal ω) ∂(Prob r₀) -
          ∫ ω, Real.exp (-lam * R 0 ω) ∂(Prob r₀)) by
          ring, ht_id, hs_id,
        integral_sub (hmp.integrable_intervalIntegral hmem (hf_exp t.toNNReal) (hf_exp 0))
          (hmp.integrable_intervalIntegral hmem (hf_exp s.toNNReal) (hf_exp 0))]
    have h2 : ∀ᵐ ω ∂(Prob r₀),
        (∫ u in (0 : ℝ)..(t.toNNReal : ℝ), L_lam (R u.toNNReal ω)) -
          (∫ u in (0 : ℝ)..(s.toNNReal : ℝ), L_lam (R u.toNNReal ω)) =
        ∫ u in Ioc s t, L_lam (RT u ω) := by
      filter_upwards [hmp.integrableOn_Icc hmem t.toNNReal, hCBI.markov.ae_nonneg hr₀]
        with ω hIcc hω
      have h0t : IntervalIntegrable (fun u : ℝ ↦ L_lam (R u.toNNReal ω)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le (hs.trans hst)).mpr
          (by simpa only [Real.coe_toNNReal t (hs.trans hst)] using hIcc)
      have h0s : IntervalIntegrable (fun u : ℝ ↦ L_lam (R u.toNNReal ω)) volume 0 s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs).mpr (hIcc.mono_set
          (Icc_subset_Icc_right (by rw [Real.coe_toNNReal _ (hs.trans hst)]; exact hst)))
      rw [Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs,
        intervalIntegral.integral_interval_sub_left h0t h0s, intervalIntegral.integral_of_le hst]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      dsimp [RT]; rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hu.2.trans htT)),
        max_eq_right (hω u.toNNReal)]
    rw [h1, integral_congr_ae h2]
    exact (MeasureTheory.integral_integral_swap hint_L_prod).symm
  have hdiff_mean : lam * P.meanRate r₀ t - lam * P.meanRate r₀ s =
      ∫ u in Ioc s t, ∫ ω, lam * (P.a * RT u ω + P.b) ∂(Prob r₀) := by
    have hftc : P.meanRate r₀ t - P.meanRate r₀ s = ∫ u in s..t, (P.a * P.meanRate r₀ u + P.b) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ P.hasDerivAt_meanRate r₀ u)
        (((continuous_meanRate P r₀).const_mul P.a).add
          continuous_const |>.intervalIntegrable s t)).symm
    rw [← mul_sub, hftc, intervalIntegral.integral_of_le hst, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    obtain ⟨hint_RT, hint_eq⟩ := integrable_RT_at P hAg hr₀ (hu.2.trans htT)
    rw [Real.coe_toNNReal u (hs.trans hu.1.le)] at hint_eq
    rw [show lam * (P.a * P.meanRate r₀ u + P.b) =
        (lam * P.a) * ∫ ω, RT u ω ∂(Prob r₀) + ∫ _ : Ω, (lam * P.b) ∂(Prob r₀) by
      rw [← hint_eq, integral_const, probReal_univ, smul_eq_mul, one_mul]; ring,
      ← MeasureTheory.integral_const_mul,
      ← integral_add (hint_RT.const_mul (lam * P.a)) (integrable_const (lam * P.b))]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by ring)
  have hRT_p := integrable_RT_prod P hAg hr₀ hm_RT hs htT
  have hint_g : Integrable (fun q : ℝ × Ω ↦ genLaplaceComb P lam (RT q.1 q.2)) μ_uΩ := by
    have hm_g : Measurable (fun q : ℝ × Ω ↦ genLaplaceComb P lam (RT q.1 q.2)) := by
      have hrew : (fun q : ℝ × Ω ↦ genLaplaceComb P lam (RT q.1 q.2)) = fun q ↦
          P.a * lam * RT q.1 q.2 * (1 - Real.exp (-lam * RT q.1 q.2)) +
            P.b * lam * (1 - Real.exp (-lam * RT q.1 q.2)) +
            (∑ k : Fin P.g, P.η k * lam ^ P.α k) * RT q.1 q.2 *
              Real.exp (-lam * RT q.1 q.2) :=
        funext fun q ↦ genLaplaceComb_def P lam (RT q.1 q.2)
      rw [hrew]
      exact (((hm_RT.const_mul (P.a * lam)).mul (measurable_const.sub
        (Real.continuous_exp.measurable.comp (hm_RT.const_mul (-lam))))).add
        ((measurable_const.sub (Real.continuous_exp.measurable.comp
          (hm_RT.const_mul (-lam)))).const_mul (P.b * lam))).add
        ((hm_RT.const_mul (∑ k : Fin P.g, P.η k * lam ^ P.α k)).mul
          (Real.continuous_exp.measurable.comp (hm_RT.const_mul (-lam))))
    refine ((hRT_p.const_mul (|P.a| * lam)).add
      (integrable_const (P.b * lam + (∑ k : Fin P.g, P.η k * lam ^ P.α k) * lam⁻¹))).mono'
      hm_g.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_genLaplaceComb_le P hlam (le_max_left _ _)).trans_eq
      (by dsimp [Function.uncurry]; ring)
  have hu_int1 := hint_L_prod.integral_prod_left
  have hu_int2 : Integrable (fun u : ℝ ↦ ∫ ω, lam * (P.a * RT u ω + P.b) ∂(Prob r₀))
      (volume.restrict (Ioc s t)) :=
    (((hRT_p.const_mul P.a).add (integrable_const P.b)).const_mul lam).integral_prod_left.congr
      (ae_of_all _ fun u ↦ integral_congr_ae (ae_of_all _ fun ω ↦ rfl))
  rw [show ((∫ ω, Real.exp (-lam * R t.toNNReal ω) ∂(Prob r₀)) - 1 + lam * P.meanRate r₀ t) -
      ((∫ ω, Real.exp (-lam * R s.toNNReal ω) ∂(Prob r₀)) - 1 + lam * P.meanRate r₀ s) =
      ((∫ ω, Real.exp (-lam * R t.toNNReal ω) ∂(Prob r₀)) -
        (∫ ω, Real.exp (-lam * R s.toNNReal ω) ∂(Prob r₀))) +
        (lam * P.meanRate r₀ t - lam * P.meanRate r₀ s) by ring,
    hdiff_exp, hdiff_mean, ← integral_add hu_int1 hu_int2]
  refine (setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_).trans
    (MeasureTheory.integral_prod _ hint_g).symm
  dsimp only
  have h1 : Integrable (fun ω ↦ L_lam (RT u ω)) (Prob r₀) := Integrable.of_bound
    ((hL_clamped_cont.measurable.comp
      (hm_RT.comp ((measurable_const : Measurable fun _ : Ω ↦ u).prodMk
        measurable_id))).aestronglyMeasurable.congr
      (ae_of_all _ fun ω ↦ congrArg L_lam (max_eq_right (le_max_left 0 _))))
    (|P.branchingMech lam| * lam⁻¹ + P.b * lam)
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs]; exact hL_bd (RT u ω) (le_max_left _ _))
  have h2 : Integrable (fun ω ↦ lam * (P.a * RT u ω + P.b)) (Prob r₀) :=
    (((integrable_RT_at P hAg hr₀ (hu.2.trans htT)).1.const_mul P.a).add
      (integrable_const P.b)).const_mul lam |>.congr (ae_of_all _ fun _ ↦ rfl)
  rw [← integral_add h1 h2]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by
    dsimp only; rw [add_comm, ← genLaplaceComb_eq_generator_add P hlam.le])

/-- Increment identity for Laplace-represented functionals `Φ` over `[s, t]` (`ε ≥ 0`). -/
theorem cp_diff_eq_prod (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ p ε : ℝ} (hr₀ : 0 ≤ r₀) (hε : 0 ≤ ε)
    {T : ℝ≥0} (hm_RT : Measurable (Function.uncurry fun (u : ℝ) (ω : Ω) ↦
      max 0 (R (min u.toNNReal T) ω)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ (T : ℝ)) {Φ : ℝ → ℝ}
    (hΦ_eq : ∀ u₀ : ℝ≥0, ∫ ω, Φ (R u₀ ω) ∂(Prob r₀) =
      cp p * ∫ lam in Ioi ε, ((∫ ω, Real.exp (-lam * R u₀ ω) ∂(Prob r₀)) - 1 +
        lam * P.meanRate r₀ (u₀ : ℝ)) * lam ^ (-1 - p))
    (hΦ_int : ∀ u₀ : ℝ≥0, IntegrableOn (fun lam : ℝ ↦
      ((∫ ω, Real.exp (-lam * R u₀ ω) ∂(Prob r₀)) - 1 + lam * P.meanRate r₀ (u₀ : ℝ)) *
        lam ^ (-1 - p)) (Ioi ε) volume)
    (hint_prod : Integrable (fun q : ℝ × (ℝ × Ω) ↦
      genLaplaceComb P q.1 (max 0 (R (min q.2.1.toNNReal T) q.2.2)) * q.1 ^ (-1 - p))
      ((volume.restrict (Ioi ε)).prod ((volume.restrict (Ioc s t)).prod (Prob r₀)))) :
    (∫ ω, Φ (R t.toNNReal ω) ∂(Prob r₀)) - (∫ ω, Φ (R s.toNNReal ω) ∂(Prob r₀)) =
      ∫ u in s..t, cp p * ∫ ω, (∫ lam in Ioi ε,
        genLaplaceComb P lam (max 0 (R (min u.toNNReal T) ω)) * lam ^ (-1 - p)) ∂(Prob r₀) := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  rw [hΦ_eq t.toNNReal, hΦ_eq s.toNNReal, ← mul_sub,
    ← integral_sub (hΦ_int t.toNNReal) (hΦ_int s.toNNReal)]
  have heq_lam : ∫ lam in Ioi ε,
        (((∫ ω, Real.exp (-lam * R t.toNNReal ω) ∂(Prob r₀)) - 1 +
            lam * P.meanRate r₀ (t.toNNReal : ℝ)) * lam ^ (-1 - p) -
          ((∫ ω, Real.exp (-lam * R s.toNNReal ω) ∂(Prob r₀)) - 1 +
            lam * P.meanRate r₀ (s.toNNReal : ℝ)) * lam ^ (-1 - p)) =
      ∫ lam in Ioi ε, ∫ q : ℝ × Ω,
        genLaplaceComb P lam (max 0 (R (min q.1.toNNReal T) q.2)) * lam ^ (-1 - p)
          ∂((volume.restrict (Ioc s t)).prod (Prob r₀)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun lam (hlam : ε < lam) ↦ ?_
    rw [← sub_mul, Real.coe_toNNReal t (hs.trans hst), Real.coe_toNNReal s hs,
      laplace_comp_sub_eq_double_integral P hAg hr₀ hm_RT hs hst htT (hε.trans_lt hlam),
      MeasureTheory.integral_mul_const]
  rw [heq_lam, MeasureTheory.integral_integral_swap hint_prod,
    MeasureTheory.integral_prod _ hint_prod.integral_prod_right,
    ← MeasureTheory.integral_const_mul, ← intervalIntegral.integral_of_le hst]

/-- Integral Gronwall inequality on $[0, T]$ for continuous functions $w$ satisfying
$w(t) - w(s) = \int_s^t g(u)\,\mathrm{d}u$ with $g(u) \le K w(u)$. -/
theorem gronwall_of_integral_le {w g : ℝ → ℝ} {T K w₀ : ℝ}
    (hw_cont : ContinuousOn w (Icc 0 T)) (hw0 : w 0 ≤ w₀) (_hK : 0 ≤ K) (_hT : 0 ≤ T)
    (hint : IntervalIntegrable g volume 0 T)
    (hdiff : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T → w t - w s = ∫ u in s..t, g u)
    (hle : ∀ u ∈ Icc 0 T, g u ≤ K * w u) :
    ∀ u ∈ Icc 0 T, w u ≤ w₀ * Real.exp (K * u) := by
  have hf' : ∀ x ∈ Ico (0 : ℝ) T, ∀ r : ℝ, K * w x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (w z - w x) < r := fun x hx r hr ↦ by
    let m : ℝ := (K * w x + r) / 2
    have hm_lt : K * w x < m := by dsimp [m]; linarith
    have hcontK : ContinuousWithinAt (fun y ↦ K * w y) (Icc 0 T) x :=
      (hw_cont x (Ico_subset_Icc_self hx)).const_mul K
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hcontK (Iio_mem_nhds hm_lt))
    refine (eventually_of_mem (Ioo_mem_nhdsGT (lt_min hx.2 (lt_add_of_pos_right x hδ_pos)))
      fun z hz ↦ ?_).frequently
    have hzT : z ≤ T := hz.2.le.trans (min_le_left _ _)
    have hint_xz : IntervalIntegrable g volume x z :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hz.1.le).mpr
        (hint.1.mono_set (Ioc_subset_Ioc hx.1 hzT))
    have hint_mono : ∫ u in x..z, g u ≤ (z - x) * m := by
      have hconst : ∫ _ in Ioc x z, m = (z - x) * m := by
        rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hz.1.le), smul_eq_mul]
      rw [intervalIntegral.integral_of_le hz.1.le, ← hconst]
      refine setIntegral_mono_on hint_xz.1
        (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun u hu ↦ ?_
      have hu_Icc : u ∈ Icc 0 T := ⟨hx.1.trans hu.1.le, hu.2.trans hzT⟩
      have hu_ball : u ∈ Metric.ball x δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        linarith [hu.2, hz.2.trans_le (min_le_right _ _)]
      exact (hle u hu_Icc).trans (mem_Iio.mp (hδ ⟨hu_ball, hu_Icc⟩)).le
    have hzx : 0 < z - x := sub_pos.mpr hz.1
    calc (z - x)⁻¹ * (w z - w x) = (z - x)⁻¹ * ∫ u in x..z, g u := by rw [hdiff hx.1 hz.1.le hzT]
      _ ≤ (z - x)⁻¹ * ((z - x) * m) := mul_le_mul_of_nonneg_left hint_mono (inv_pos.mpr hzx).le
      _ = m := by field_simp [hzx.ne']
      _ < r := by dsimp [m]; linarith
  intro u hu
  have h := le_gronwallBound_of_liminf_deriv_right_le (ε := 0) hw_cont hf' hw0
    (fun _ _ ↦ by rw [add_zero]) u hu
  rwa [sub_zero, gronwallBound_ε0] at h

/-- Finiteness and uniform exponential Gronwall bound for the $p$-th moment of `R t` when
$p \in (1, \alpha_g)$ and $r_0 \ge 0$. -/
theorem integrable_rpow_of_lt_one_two (P : AgParams) {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {Prob : ℝ → Measure Ω} {R : ℝ≥0 → Ω → ℝ}
    (hAg : IsAgProcess P ℱ Prob R) {r₀ p : ℝ} (hr₀ : 0 ≤ r₀)
    (hp : p ∈ Ioo 1 (P.α P.lastIdx)) (t : ℝ≥0) :
    Integrable (fun ω ↦ (R t ω) ^ p) (Prob r₀) ∧
      ∫ ω, (R t ω) ^ p ∂(Prob r₀) ≤
        (1 + r₀ ^ p) * Real.exp
          ((exists_uniform_gronwall_const_truncRpow P hp).choose * (t : ℝ)) - 1 := by
  have hCBI := isAgProcess_iff.mp hAg
  let _ : IsProbabilityMeasure (Prob r₀) := hCBI.markov.isProbabilityMeasure hr₀
  have hp12 : p ∈ Ioo 1 2 := ⟨hp.1, hp.2.trans_le (P.hα_mem P.lastIdx).2⟩
  let K : ℝ := (exists_uniform_gronwall_const_truncRpow P hp).choose
  have hK_spec := (exists_uniform_gronwall_const_truncRpow P hp).choose_spec
  have hm_RT := measurable_RT hAg t
  let RT : ℝ → Ω → ℝ := fun u ω ↦ max 0 (R (min u.toNNReal t) ω)
  let ℰ : ℝ → ℝ → ℝ := fun ε u ↦ ∫ ω, truncRpow ε p (R u.toNNReal ω) ∂(Prob r₀)
  have hℰ_bound : ∀ ε ∈ Ioc (0 : ℝ) 1,
      ℰ ε (t : ℝ) ≤ (1 + r₀ ^ p) * Real.exp (K * (t : ℝ)) - 1 := fun ε hε ↦ by
    have hΦ : ∀ u₀ : ℝ≥0,
        IntegrableOn (fun lam : ℝ ↦ ((∫ ω, Real.exp (-lam * R u₀ ω) ∂(Prob r₀)) - 1 +
          lam * P.meanRate r₀ (u₀ : ℝ)) * lam ^ (-1 - p)) (Ioi ε) volume ∧
        ∫ ω, truncRpow ε p (R u₀ ω) ∂(Prob r₀) =
          cp p * ∫ lam in Ioi ε, ((∫ ω, Real.exp (-lam * R u₀ ω) ∂(Prob r₀)) - 1 +
            lam * P.meanRate r₀ (u₀ : ℝ)) * lam ^ (-1 - p) := fun u₀ ↦ by
      have h := truncRpow_integral_eq hp12 hε.1
        ((hCBI.markov.stronglyAdapted u₀).mono (ℱ.le u₀)).measurable
        ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ hω u₀)
        (integrable_rate_of_isAgProcess P hAg hr₀ u₀)
      rwa [integral_rate_eq_meanRate P hAg hr₀ u₀] at h
    have hint_prod : ∀ {s' t' : ℝ}, 0 ≤ s' → s' ≤ t' → t' ≤ (t : ℝ) →
        Integrable (fun q : ℝ × (ℝ × Ω) ↦
          genLaplaceComb P q.1 (RT q.2.1 q.2.2) * q.1 ^ (-1 - p))
          ((volume.restrict (Ioi ε)).prod ((volume.restrict (Ioc s' t')).prod (Prob r₀))) :=
      fun {s' t'} hs' _ ht' ↦ integrable_genLaplaceComb_prod P hm_RT (fun _ ↦ le_max_left 0 _)
        (integrable_RT_prod P hAg hr₀ hm_RT hs' ht') hp hε.1
    let g : ℝ → ℝ := fun u ↦ cp p * ∫ ω, (∫ lam in Ioi ε,
      genLaplaceComb P lam (RT u ω) * lam ^ (-1 - p)) ∂(Prob r₀)
    have hdiff : ∀ {s' t' : ℝ}, 0 ≤ s' → s' ≤ t' → t' ≤ (t : ℝ) →
        (1 + ℰ ε t') - (1 + ℰ ε s') = ∫ u in s'..t', g u := fun hs' hst' ht' ↦ by
      rw [add_sub_add_left_eq_sub]
      exact cp_diff_eq_prod P hAg hr₀ hε.1.le hm_RT hs' hst' ht'
        (fun u₀ ↦ (hΦ u₀).2) (fun u₀ ↦ (hΦ u₀).1) (hint_prod hs' hst' ht')
    have hint_g0t : IntervalIntegrable g volume 0 (t : ℝ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mpr
        (((hint_prod le_rfl t.coe_nonneg le_rfl).integral_prod_right.integral_prod_left).const_mul
          (cp p))
    have hℰ_cont : ContinuousOn (fun u ↦ 1 + ℰ ε u) (Icc 0 (t : ℝ)) :=
      ((continuousOn_const (c := 1 + ℰ ε 0)).add (uIcc_of_le t.coe_nonneg ▸
        intervalIntegral.continuousOn_primitive_interval' (a := 0) hint_g0t
          (by rw [uIcc_of_le t.coe_nonneg]; exact left_mem_Icc.mpr t.coe_nonneg))).congr
        fun u hu ↦ by dsimp only [Pi.add_apply]; linarith [hdiff le_rfl hu.1 hu.2]
    have h_gron_pt : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), g u ≤ K * (1 + ℰ ε u) := fun u hu ↦ by
      have hm_sl : Measurable (fun ω ↦ RT u ω) := hm_RT.comp (measurable_const.prodMk measurable_id)
      have hint_lhs : Integrable (fun ω ↦ cp p * (∫ lam in Ioi ε,
          genLaplaceComb P lam (RT u ω) * lam ^ (-1 - p))) (Prob r₀) :=
        (integrable_genLaplaceComb_prod P hm_sl (fun _ ↦ le_max_left 0 _)
          (integrable_RT_at P hAg hr₀ hu.2).1 hp hε.1).integral_prod_right.const_mul (cp p)
      have hint_tr := integrable_truncRpow hp12 hε.1
        ((hCBI.markov.stronglyAdapted u.toNNReal).mono (ℱ.le u.toNNReal)).measurable
        ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ hω u.toNNReal)
        (integrable_rate_of_isAgProcess P hAg hr₀ u.toNNReal)
      have hae_le : (fun ω ↦ cp p * ∫ lam in Ioi ε,
            genLaplaceComb P lam (RT u ω) * lam ^ (-1 - p)) ≤ᵐ[Prob r₀]
          fun ω ↦ K * (1 + truncRpow ε p (R u.toNNReal ω)) :=
        (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
          dsimp only [RT]
          rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hu.2), max_eq_right (hω u.toNNReal)]
          exact hK_spec.2 ε hε (R u.toNNReal ω) (hω u.toNNReal)
      have hrhs_eq : ∫ ω, K * (1 + truncRpow ε p (R u.toNNReal ω)) ∂(Prob r₀) =
          K * (1 + ℰ ε u) := by
        rw [MeasureTheory.integral_const_mul,
          integral_add (integrable_const 1) hint_tr, integral_const, probReal_univ, one_smul]
      rw [← hrhs_eq, show g u = ∫ ω, cp p * (∫ lam in Ioi ε,
          genLaplaceComb P lam (RT u ω) * lam ^ (-1 - p)) ∂(Prob r₀) from
        (MeasureTheory.integral_const_mul _ _).symm]
      exact integral_mono_ae hint_lhs (((integrable_const 1).add hint_tr).const_mul K) hae_le
    have hℰ0 : 1 + ℰ ε 0 ≤ 1 + r₀ ^ p := by
      have hae0 : (fun ω ↦ truncRpow ε p (R (0 : ℝ).toNNReal ω)) =ᵐ[Prob r₀]
          fun _ ↦ truncRpow ε p r₀ :=
        (hCBI.markov.ae_init hr₀).mono fun ω hω ↦ by simp only [Real.toNNReal_zero, hω]
      have heq0 : ℰ ε 0 = truncRpow ε p r₀ := by
        dsimp [ℰ]; rw [integral_congr_ae hae0, integral_const, probReal_univ, one_smul]
      linarith [truncRpow_le_rpow hp12 hε.1 hr₀]
    have hgron := gronwall_of_integral_le hℰ_cont hℰ0 hK_spec.1 t.coe_nonneg hint_g0t
      hdiff h_gron_pt (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
    have hℰt : ℰ ε (t : ℝ) = ∫ ω, truncRpow ε p (R t ω) ∂(Prob r₀) := by simp [ℰ]
    linarith
  let B : ℝ := (1 + r₀ ^ p) * Real.exp (K * (t : ℝ)) - 1
  have hB_nn : 0 ≤ B := by
    have h1 : 1 ≤ 1 + r₀ ^ p := by linarith [Real.rpow_nonneg hr₀ p]
    have h2 : 1 ≤ Real.exp (K * (t : ℝ)) := Real.one_le_exp (mul_nonneg hK_spec.1 t.coe_nonneg)
    dsimp [B]; nlinarith
  let εSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hε_mem : ∀ n : ℕ, εSeq n ∈ Ioc (0 : ℝ) 1 := fun n ↦
    ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hm_t : Measurable (R t) := ((hCBI.markov.stronglyAdapted t).mono (ℱ.le t)).measurable
  let f : ℕ → Ω → ℝ := fun n ω ↦ truncRpow (εSeq n) p (max 0 (R t ω))
  have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n ↦
    ((continuousOn_truncRpow hp12 (hε_mem n).1).comp_continuous (continuous_const.max continuous_id)
      fun _ ↦ le_max_left 0 _).measurable.comp hm_t
  have hf_int : ∀ n : ℕ, Integrable (f n) (Prob r₀) := fun n ↦
    (integrable_truncRpow hp12 (hε_mem n).1 hm_t
      ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ hω t)
      (integrable_rate_of_isAgProcess P hAg hr₀ t)).congr
      ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by dsimp [f]; rw [max_eq_right (hω t)])
  have hf_tend : ∀ z ≥ (0 : ℝ), Tendsto (fun n ↦ truncRpow (εSeq n) p z) atTop (𝓝 (z ^ p)) := by
    intro z hz; rw [← cp_mul_integral_exp_sub hp12 hz]
    have hrew : ∀ n : ℕ, truncRpow (εSeq n) p z = cp p * ∫ lam in Ioi (0 : ℝ),
        (Ioi (εSeq n)).indicator (fun lam ↦
          (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p)) lam := fun n ↦ by
      rw [truncRpow_def]; congr 1
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi (hε_mem n).1.le)]
    simp_rw [hrew]
    refine (tendsto_integral_of_dominated_convergence
      (bound := fun lam ↦ (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p))
      (fun n ↦ ((integrableOn_exp_sub_one_add_mul_rpow hp12 hz).aestronglyMeasurable).indicator
        measurableSet_Ioi) (integrableOn_exp_sub_one_add_mul_rpow hp12 hz) (fun n ↦ ?_)
      ?_).const_mul (cp p)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
      have hnn : 0 ≤ (Real.exp (-lam * z) - 1 + lam * z) * lam ^ (-1 - p) :=
        mul_nonneg (by linarith [Real.add_one_le_exp (-lam * z)]) (Real.rpow_nonneg hlam.le _)
      by_cases hmem : lam ∈ Ioi (εSeq n)
      · rw [indicator_of_mem hmem, Real.norm_of_nonneg hnn]
      · rw [indicator_of_notMem hmem, norm_zero]; exact hnn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with lam (hlam : 0 < lam)
      refine tendsto_const_nhds.congr' ?_
      have hlim0 : Tendsto εSeq atTop (𝓝 0) := by
        simpa [εSeq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      filter_upwards [hlim0.eventually (Iio_mem_nhds hlam)] with n hn; simp [mem_Ioi.mpr hn]
  have hfatou : ∫⁻ ω, ENNReal.ofReal ((max 0 (R t ω)) ^ p) ∂(Prob r₀) ≤ ENNReal.ofReal B := by
    have h1 := MeasureTheory.lintegral_liminf_le (u := atTop) (μ := Prob r₀)
      (fun n ↦ (hf_meas n).ennreal_ofReal)
    have hlhs : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal (f n ω)) atTop ∂(Prob r₀) =
        ∫⁻ ω, ENNReal.ofReal ((max 0 (R t ω)) ^ p) ∂(Prob r₀) :=
      lintegral_congr_ae (ae_of_all _ fun ω ↦
        (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (hf_tend _ (le_max_left 0 (R t ω)))).liminf_eq)
    have hrhs_le : ∀ n : ℕ, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂(Prob r₀) ≤ ENNReal.ofReal B := fun n ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hf_int n)
        (ae_of_all _ fun ω ↦ truncRpow_nonneg hp12 (hε_mem n).1)]
      have heq_n : ∫ ω, f n ω ∂(Prob r₀) = ℰ (εSeq n) (t : ℝ) := by
        dsimp [ℰ]; rw [Real.toNNReal_coe]
        exact integral_congr_ae ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
          dsimp [f]; rw [max_eq_right (hω t)])
      rw [heq_n]; exact ENNReal.ofReal_le_ofReal (hℰ_bound (εSeq n) (hε_mem n))
    exact (hlhs ▸ h1).trans
      (Filter.liminf_le_of_frequently_le (Eventually.of_forall hrhs_le).frequently)
  have hint_rp : Integrable (fun ω ↦ R t ω ^ p) (Prob r₀) := by
    refine ⟨(hm_t.pow_const p).aestronglyMeasurable, ?_⟩
    have h_enorm : (fun ω ↦ ‖R t ω ^ p‖ₑ) =ᵐ[Prob r₀]
        fun ω ↦ ENNReal.ofReal ((max 0 (R t ω)) ^ p) :=
      (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by
        dsimp only; rw [max_eq_right (hω t), Real.eNorm_eq_ofReal (Real.rpow_nonneg (hω t) p)]
    rw [HasFiniteIntegral, lintegral_congr_ae h_enorm]; exact hfatou.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_rp, ?_⟩
  have heq_rp : (fun ω ↦ ENNReal.ofReal (R t ω ^ p)) =ᵐ[Prob r₀]
      fun ω ↦ ENNReal.ofReal ((max 0 (R t ω)) ^ p) :=
    (hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦ by dsimp only; rw [max_eq_right (hω t)]
  rw [integral_eq_lintegral_of_nonneg_ae ((hCBI.markov.ae_nonneg hr₀).mono fun ω hω ↦
      Real.rpow_nonneg (hω t) p) hint_rp.aestronglyMeasurable, lintegral_congr_ae heq_rp]
  exact ENNReal.toReal_le_of_le_ofReal hB_nn hfatou

end Papers.arxiv_2402_07503
