module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jean-Marcel Tanoh Dje, Felix Ofori, and Benoît F. Sehba, "Boundedness of the Bergman projection on
some weighted mixed norm Lebesgue spaces of the upper-half space", arXiv:2401.02507 (v1),
https://arxiv.org/abs/2401.02507v1. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_02507/README.md. -/

public import Papers.arxiv_2401_02507.BergmanDuality
public import Papers.arxiv_2401_02507.SamplingTheorem
public import Papers.arxiv_2401_02507.WeightedMixedSeq

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.MeasureTheory.Function.Lp.Iterated

/-!
# Bergman Atoms and Sampling Restriction Operator (`thm:atomicdecomp`)

Holomorphic representatives, normalized Bergman atoms
$a_{l,j}(z) = 2^{\gamma j(\alpha + 2)} K_\alpha(z, z_{l,j})$, two-sided mixed-norm bounds, and the
bounded sampling restriction operator
$R \colon A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+) \to \ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$
(`arXiv:2401.02507v1`, `main.tex`, ll. 810–833).
-/

public section

namespace Papers.arxiv_2401_02507

noncomputable section

open Complex Filter MeasureTheory Metric Real Set Topology
open scoped ENNReal NNReal

/-! ### 1. Bergman Atoms and Two-Sided Mixed-Norm Estimates -/

section BergmanAtoms

/-- The normalized Bergman atom
$a_{l,j}(z) = 2^{\gamma j(\alpha + 2)} K_\alpha(z, z_{l,j})$ on $\mathbb{C}_+$ (`l. 815`). -/
@[expose] def bergmanAtom (α δ γ : ℝ) (l j : ℤ) (z : ℂ) : ℂ :=
  ((2 ^ (γ * (j : ℝ) * (α + 2)) : ℝ) : ℂ) * bergmanKernel α z (whitneyLattice δ γ l j)

theorem bergmanAtom_def (α δ γ : ℝ) (l j : ℤ) (z : ℂ) :
    bergmanAtom α δ γ l j z =
      ((2 ^ (γ * (j : ℝ) * (α + 2)) : ℝ) : ℂ) *
        bergmanKernel α z (whitneyLattice δ γ l j) := rfl

/-- Holomorphicity of $z \mapsto K_\alpha(z, w)$ on $\mathbb{C}_+$ for fixed
$w \in \mathbb{C}_+$. -/
theorem differentiableOn_bergmanKernel_left (α : ℝ) {w : ℂ}
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    DifferentiableOn ℂ (fun z : ℂ ↦ bergmanKernel α z w) UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  have hz_im : 0 < z.im := hz
  have hw_im : 0 < w.im := hw
  have hslit : z - star w ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inr (by simp; linarith))
  have hden_diff : DifferentiableAt ℂ
      (fun u : ℂ ↦ (u - star w) ^ ((2 + α : ℝ) : ℂ)) z :=
    DifferentiableAt.cpow_const (differentiableAt_id.sub_const (star w)) hslit
  have hden_ne : (z - star w) ^ ((2 + α : ℝ) : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hslit))
  exact ((differentiableAt_const (bergmanConst α)).div hden_diff hden_ne).differentiableWithinAt

/-- Holomorphicity of `bergmanAtom α δ γ l j` on $\mathbb{C}_+$. -/
theorem differentiableOn_bergmanAtom (α δ γ : ℝ) (l j : ℤ) :
    DifferentiableOn ℂ (bergmanAtom α δ γ l j) UpperHalfPlane.upperHalfPlaneSet :=
  (differentiableOn_bergmanKernel_left α (whitneyLattice_mem_upperHalfPlaneSet δ γ l j)).const_mul _

private lemma cpow_two_mul_I_div_of_im_pos_atom (α : ℝ) {ζ : ℂ} (hζ : 0 < ζ.im) :
    ((2 * Complex.I) / ζ) ^ ((2 + α : ℝ) : ℂ) =
      (2 * Complex.I) ^ ((2 + α : ℝ) : ℂ) / (ζ ^ ((2 + α : ℝ) : ℂ)) := by
  have harg_2I : (2 * Complex.I).arg = Real.pi / 2 := by
    have h2 : ((2 : ℝ) : ℂ) * Complex.I = 2 * Complex.I := by norm_num
    rw [← h2, Complex.arg_real_mul Complex.I (by norm_num : (0 : ℝ) < 2), Complex.arg_I]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hζ; linarith
  have harg_pos : 0 < ζ.arg := by
    by_contra hle
    push Not at hle
    have hsin1 : Real.sin ζ.arg ≤ 0 :=
      Real.sin_nonpos_of_nonpos_of_neg_pi_le hle (Complex.neg_pi_lt_arg ζ).le
    have hsin2 : 0 < Real.sin ζ.arg := by
      rw [Complex.sin_arg]; exact div_pos hζ (norm_pos_iff.mpr hζ_ne)
    linarith
  have harg_lt : ζ.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr hζ.ne')
  have hsum_arg : (2 * Complex.I).arg + (ζ⁻¹).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [harg_2I, Complex.arg_inv, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_lt.ne)]
    exact ⟨by linarith, by linarith⟩
  rw [div_eq_mul_inv, TauCeti.mul_cpow_of_arg_add_mem hsum_arg,
    Complex.inv_cpow_eq_ite, ite_eq_right_iff.mpr (fun h ↦ absurd h harg_lt.ne), div_eq_mul_inv]

/-- Conjugate symmetry $\overline{K_\alpha(w, z)} = K_\alpha(z, w)$ on $\mathbb{C}_+$. -/
theorem star_bergmanKernel_uhp (α : ℝ) {z w : ℂ}
    (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet)
    (hw : w ∈ UpperHalfPlane.upperHalfPlaneSet) :
    star (bergmanKernel α w z) = bergmanKernel α z w := by
  have hz_im : 0 < z.im := hz
  have hw_im : 0 < w.im := hw
  have hu_im : 0 < (w - star z).im := by simp; linarith
  have hv_im : 0 < (z - star w).im := by simp; linarith
  have hstar_q :
      starRingEnd ℂ ((2 * Complex.I) / (w - star z)) = (2 * Complex.I) / (z - star w) := by
    have hden : starRingEnd ℂ (w - star z) = -(z - star w) := by
      apply Complex.ext <;> simp
    rw [map_div₀, hden]
    simp only [map_mul, Complex.conj_ofNat, Complex.conj_I]
    rw [div_neg]
    ring
  have hq_re : 0 < ((2 * Complex.I) / (w - star z)).re := by
    have hnum : (2 * Complex.I).re * (w - star z).re + (2 * Complex.I).im * (w - star z).im =
        2 * (w - star z).im := by simp
    rw [Complex.div_re, ← add_div, hnum]
    exact div_pos (by linarith)
      (Complex.normSq_pos.mpr fun h0 ↦ by rw [h0, zero_im] at hu_im; linarith)
  have hq_arg : ((2 * Complex.I) / (w - star z)).arg ≠ Real.pi := by
    have habs := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hq_re)
    linarith [(abs_lt.mp habs).2, Real.pi_pos]
  have hcp := Complex.conj_cpow ((2 * Complex.I) / (w - star z)) ((2 + α : ℝ) : ℂ) hq_arg
  rw [hstar_q, Complex.conj_ofReal] at hcp
  dsimp only [Complex.star_def] at hcp
  rw [bergmanKernel_def, bergmanKernel_def, bergmanConst_def,
    mul_div_assoc, mul_div_assoc,
    ← cpow_two_mul_I_div_of_im_pos_atom α hu_im, ← cpow_two_mul_I_div_of_im_pos_atom α hv_im,
    Complex.star_def, map_mul, Complex.conj_ofReal, ← hcp]

private lemma exists_slice_integral_bergmanKernel_left {α p : ℝ} (hα : -1 < α) (hp : 1 < p) :
    ∃ C_s : ℝ, 0 < C_s ∧ ∀ {w : ℂ}, w ∈ UpperHalfPlane.upperHalfPlaneSet → ∀ {y : ℝ}, 0 < y →
      Integrable (fun x : ℝ ↦ ‖bergmanKernel α (uhpCoord (y, x)) w‖ ^ p) volume ∧
      ∫ x : ℝ, ‖bergmanKernel α (uhpCoord (y, x)) w‖ ^ p =
        C_s * (y + w.im) ^ (1 - p * (2 + α)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let β' : ℝ := p * (2 + α) - 2
  have hβ' : -1 < β' := by
    have h2α : 1 < 2 + α := by linarith
    have hmul : 1 * 1 < p * (2 + α) := mul_lt_mul'' hp h2α zero_le_one zero_le_one
    dsimp [β']; linarith
  let g : ℝ → ℝ := fun t ↦ (t ^ 2 + 1) ^ (-(2 + β') / 2)
  have hg_cont : Continuous g :=
    ((continuous_pow 2).add continuous_const).rpow_const fun t ↦
      Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg t) zero_lt_one).ne'
  have h_ioi : IntegrableOn g (Set.Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (show -(2 + β') < -1 by linarith) zero_lt_one)).mono'
      hg_cont.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Eventually.of_forall fun t (ht1 : 1 < t) ↦ ?_))
    have ht0 : 0 < t := zero_lt_one.trans ht1
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (add_nonneg (sq_nonneg t) zero_le_one) _)]
    exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht0) (by linarith) (by linarith)).trans_eq
      (by rw [show t ^ 2 = t ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ht0.le]; congr 1; ring)
  have h_iio : IntegrableOn g (Set.Iio (-1)) := by
    have hcomp : IntegrableOn (g ∘ Neg.neg) (Neg.neg ⁻¹' Set.Iio (-1 : ℝ)) := by
      rw [show Neg.neg ⁻¹' Set.Iio (-1 : ℝ) = Set.Ioi 1 by ext x; simp]
      exact h_ioi.congr_fun (fun t _ ↦ by dsimp [g]; ring_nf) measurableSet_Ioi
    exact ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hcomp
  have hg_int : Integrable g volume := by
    rw [← integrableOn_univ, ← show Set.Iio (-1 : ℝ) ∪ (Set.Icc (-1) 1 ∪ Set.Ioi 1) = Set.univ by
      ext x; simp only [Set.mem_union, Set.mem_Iio, Set.mem_Icc, Set.mem_Ioi, Set.mem_univ,
        iff_true]
      rcases lt_or_ge x (-1) with h1 | h1
      · exact Or.inl h1
      · rcases le_or_gt x 1 with h2 | h2
        · exact Or.inr (Or.inl ⟨h1, h2⟩)
        · exact Or.inr (Or.inr h2)]
    exact h_iio.union (hg_cont.continuousOn.integrableOn_Icc.union h_ioi)
  have hg_int_pos : 0 < ∫ t : ℝ, g t :=
    (integral_pos_iff_support_of_nonneg (fun t ↦ Real.rpow_nonneg
      (add_nonneg (sq_nonneg t) zero_le_one) _) hg_int).mpr
      (hg_cont.isOpen_support.measure_pos volume ⟨0, by simp [Function.mem_support, g]⟩)
  refine ⟨‖bergmanConst α‖ ^ p * ∫ t : ℝ, g t,
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (bergmanConst_ne_zero hα)) p) hg_int_pos,
    fun {w} hw {y} hy ↦ ?_⟩
  have hw_im : 0 < w.im := hw
  let a : ℝ := y + w.im
  have ha : 0 < a := by dsimp [a]; linarith
  have hnorm_eq : ∀ x : ℝ,
      ‖bergmanKernel α (uhpCoord (y, x)) w‖ ^ p =
        ‖bergmanConst α‖ ^ p * a ^ (-(2 + β')) * g (a⁻¹ * (x - w.re)) := fun x ↦ by
    have hsub_im : (uhpCoord (y, x) - star w).im = a := by simp [a]
    have hsub_ne : uhpCoord (y, x) - star w ≠ 0 := fun h0 ↦ by
      rw [h0, zero_im] at hsub_im; linarith
    have hnorm_sq : ‖uhpCoord (y, x) - star w‖ ^ 2 = (x - w.re) ^ 2 + a ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [a]; ring
    have hnorm_sub : ‖uhpCoord (y, x) - star w‖ = ((x - w.re) ^ 2 + a ^ 2) ^ ((1 : ℝ) / 2) := by
      rw [← hnorm_sq, ← Real.rpow_natCast ‖uhpCoord (y, x) - star w‖ 2,
        ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    have hker : ‖bergmanKernel α (uhpCoord (y, x)) w‖ =
        ‖bergmanConst α‖ * ((x - w.re) ^ 2 + a ^ 2) ^ (-(2 + α) / 2) := by
      rw [bergmanKernel_def, norm_div, norm_cpow_ofReal_of_ne_zero hsub_ne, hnorm_sub,
        ← Real.rpow_mul (by positivity), div_eq_mul_inv, ← Real.rpow_neg (by positivity)]
      congr 2; ring
    have hscale : ((x - w.re) ^ 2 + a ^ 2) ^ (-(2 + β') / 2) =
        a ^ (-(2 + β')) * g (a⁻¹ * (x - w.re)) := by
      rw [show (x - w.re) ^ 2 + a ^ 2 = a ^ 2 * ((a⁻¹ * (x - w.re)) ^ 2 + 1) by
          field_simp [ha.ne'],
        Real.mul_rpow (sq_nonneg a) (add_nonneg (sq_nonneg _) zero_le_one),
        show a ^ 2 = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ha.le]
      congr 2; ring
    rw [hker, Real.mul_rpow (norm_nonneg _) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity),
      show (-(2 + α) / 2) * p = -(2 + β') / 2 by dsimp [β']; ring, hscale]
    ring
  have hscale_int : Integrable (fun s : ℝ ↦ g (a⁻¹ * s)) volume :=
    hg_int.comp_mul_left' (inv_ne_zero ha.ne')
  have htrans_int : Integrable (fun x : ℝ ↦ g (a⁻¹ * (x - w.re))) volume :=
    (measurePreserving_sub_right volume w.re).integrable_comp_emb
      (Homeomorph.subRight w.re).measurableEmbedding |>.mpr hscale_int
  refine ⟨(htrans_int.const_mul (‖bergmanConst α‖ ^ p * a ^ (-(2 + β')))).congr
    (Eventually.of_forall fun x ↦ (hnorm_eq x).symm), ?_⟩
  simp_rw [hnorm_eq]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun s : ℝ ↦ g (a⁻¹ * s)) w.re,
    Measure.integral_comp_mul_left g (a⁻¹),
    abs_of_pos (inv_pos.mpr (inv_pos.mpr ha)), inv_inv, smul_eq_mul]
  have hexp_a : a ^ (-(2 + β')) * a = a ^ (1 - p * (2 + α)) := by
    conv_lhs => rhs; rw [← Real.rpow_one a]
    rw [← Real.rpow_add ha]
    congr 1; dsimp [β']; ring
  calc ‖bergmanConst α‖ ^ p * a ^ (-(2 + β')) * (a * ∫ t : ℝ, g t)
      = (‖bergmanConst α‖ ^ p * ∫ t : ℝ, g t) * (a ^ (-(2 + β')) * a) := by ring
    _ = (‖bergmanConst α‖ ^ p * ∫ t : ℝ, g t) * (y + w.im) ^ (1 - p * (2 + α)) := by
        rw [hexp_a]

/-- Membership and two-sided uniform mixed-norm comparability for the Bergman kernel
$z \mapsto K_\alpha(z, w)$ in $A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ for all $k \in \mathbb{R}$
and $w \in \mathbb{C}_+$. -/
theorem exists_eMixedUhNorm_bergmanKernel_equiv
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p q : ℝ}
    (hα : -1 < α) (hp : 1 < p) (hq : 1 < q) (ε : Bool × Bool) (k : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ {w : ℂ}, w ∈ UpperHalfPlane.upperHalfPlaneSet →
        MemMixedBergman (omegaWeight Φ ε k) α p q (fun z : ℂ ↦ bergmanKernel α z w) ∧
        c₁ * ((weightOmega Φ ε w.im) ^ (k / q) * w.im ^ (-(α + 2) + (α + 1 + q / p) / q)) ≤
          (eMixedUhNorm (omegaWeight Φ ε k) α p q (fun z : ℂ ↦ bergmanKernel α z w)).toReal ∧
        (eMixedUhNorm (omegaWeight Φ ε k) α p q (fun z : ℂ ↦ bergmanKernel α z w)).toReal ≤
          c₂ * ((weightOmega Φ ε w.im) ^ (k / q) * w.im ^ (-(α + 2) + (α + 1 + q / p) / q)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hpe0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hqe0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  obtain ⟨C_s, hCs0, hslice⟩ := exists_slice_integral_bergmanKernel_left hα hp
  let α_FR : ℝ := q * (2 + α) - q / p - (1 + α)
  have hα_FR : 0 < α_FR := by
    have h1 : 0 < (1 + α) * (q - 1) := mul_pos (by linarith) (by linarith)
    have h2 : 0 < q * (1 - 1 / p) := mul_pos hq0 (sub_pos.mpr ((div_lt_one hp0).mpr hp))
    have hid : α_FR = (1 + α) * (q - 1) + q * (1 - 1 / p) := by
      dsimp [α_FR]; field_simp [hp0.ne']; ring
    linarith
  obtain ⟨d₁, d₂, hd₁0, hd₁₂, hfr⟩ :=
    integral_weightOmega_rpow_forelliRudin_Ioi_equiv hΦ hα_FR hα ε k
  let C_q : ℝ := (C_s ^ (1 / p)) ^ q
  have hCq0 : 0 < C_q := by positivity
  let c₁ : ℝ := (C_q * d₁) ^ (1 / q)
  let c₂ : ℝ := (C_q * d₂) ^ (1 / q)
  refine ⟨c₁, c₂, by positivity, Real.rpow_le_rpow (by positivity)
    (mul_le_mul_of_nonneg_left hd₁₂ hCq0.le) (by positivity), fun {w} hw ↦ ?_⟩
  have hw_im : 0 < w.im := hw
  have hholo := differentiableOn_bergmanKernel_left α hw
  have haesm : AEStronglyMeasurable (fun yx : ℝ × ℝ ↦ bergmanKernel α (uhpCoord yx) w)
      ((uhpVerticalMeasure (omegaWeight Φ ε k) α).prod volume) :=
    aestronglyMeasurable_uhpCoord_of_differentiableOn (omegaWeight Φ ε k) α hholo
  let S : ℝ → ℝ≥0∞ := fun y ↦
    eLpNorm (fun x : ℝ ↦ bergmanKernel α (uhpCoord (y, x)) w) (ENNReal.ofReal p) volume
  have hS_meas : AEStronglyMeasurable S (uhpVerticalMeasure (omegaWeight Φ ε k) α) :=
    MeasureTheory.AEStronglyMeasurable.eLpNorm_prod_right haesm
  have hac_vol : volume.restrict (Set.Ioi (0 : ℝ)) ≪
      uhpVerticalMeasure (omegaWeight Φ ε k) α := by
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [uhpVerticalMeasure_def, withDensity_apply _ hs] at h0
    have hcont_w : ContinuousOn (fun y : ℝ ↦ ENNReal.ofReal (omegaWeight Φ ε k y * y ^ α))
        (Set.Ioi 0) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((continuousOn_weightOmega hΦ.isGrowthFunction ε).rpow_const (fun _ _ ↦ Or.inl
          (weightOmega_pos Φ ε _).ne')).mul (continuousOn_id.rpow_const fun _ hy ↦
          Or.inl (Set.mem_Ioi.mp hy).ne'))
    rw [setLIntegral_eq_zero_iff' hs
      ((hcont_w.aestronglyMeasurable measurableSet_Ioi).mono_measure
        Measure.restrict_le_self).aemeasurable,
      ae_restrict_iff' measurableSet_Ioi] at h0
    rw [Measure.restrict_apply hs, Set.inter_comm, measure_eq_zero_iff_ae_notMem]
    filter_upwards [h0] with y hy0 hy_mem
    have hy : 0 < y := hy_mem.1
    have hpos : 0 < ENNReal.ofReal (omegaWeight Φ ε k y * y ^ α) :=
      ENNReal.ofReal_pos.mpr (mul_pos (Real.rpow_pos_of_pos (weightOmega_pos Φ ε y) _)
        (Real.rpow_pos_of_pos hy _))
    exact absurd (hy0 hy_mem.1 hy_mem.2) hpos.ne'
  have hS_meas_vol : AEStronglyMeasurable S (volume.restrict (Set.Ioi (0 : ℝ))) :=
    hS_meas.mono_ac hac_vol
  have hlint_dens : (∫⁻ y : ℝ, ‖S y‖ₑ ^ q ∂uhpVerticalMeasure (omegaWeight Φ ε k) α) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (omegaWeight Φ ε k y * y ^ α) * ‖S y‖ₑ ^ q := by
    have hcont_w : ContinuousOn (fun y : ℝ ↦ ENNReal.ofReal (omegaWeight Φ ε k y * y ^ α))
        (Set.Ioi 0) :=
      ENNReal.continuous_ofReal.comp_continuousOn
        (((continuousOn_weightOmega hΦ.isGrowthFunction ε).rpow_const (fun _ _ ↦ Or.inl
          (weightOmega_pos Φ ε _).ne')).mul (continuousOn_id.rpow_const fun _ hy ↦
          Or.inl (Set.mem_Ioi.mp hy).ne'))
    rw [uhpVerticalMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (hcont_w.aestronglyMeasurable measurableSet_Ioi).aemeasurable
      (hS_meas_vol.aemeasurable.eNorm.pow_const q)]
    simp only [Pi.mul_apply]
  have hlint_eq : (∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (omegaWeight Φ ε k y * y ^ α) * ‖S y‖ₑ ^ q) =
      ENNReal.ofReal (C_q * ∫ y in Set.Ioi (0 : ℝ),
        (weightOmega Φ ε y) ^ k * y ^ α / (w.im + y) ^ (1 + α_FR + α)) := by
    have hfr_int := integrableOn_weightOmega_rpow_forelliRudin_Ioi hΦ hα_FR hα ε k hw_im
    have hpt : Set.EqOn
        (fun y : ℝ ↦ ENNReal.ofReal (omegaWeight Φ ε k y * y ^ α) * ‖S y‖ₑ ^ q)
        (fun y : ℝ ↦ ENNReal.ofReal (C_q * ((weightOmega Φ ε y) ^ k * y ^ α /
          (w.im + y) ^ (1 + α_FR + α)))) (Set.Ioi 0) := by
      intro y (hy : 0 < y)
      obtain ⟨hint_y, heval_y⟩ := hslice hw hy
      have hmeas_x : AEStronglyMeasurable
          (fun x : ℝ ↦ bergmanKernel α (uhpCoord (y, x)) w) volume :=
        (hholo.continuousOn.comp_continuous (by simp only [uhpCoord_def]; fun_prop :
          Continuous fun x : ℝ ↦ uhpCoord (y, x))
          fun _ ↦ uhpCoord_mem_upperHalfPlaneSet hy).aestronglyMeasurable
      have hSy_val : S y = ENNReal.ofReal (C_s ^ (1 / p) * (y + w.im) ^ (1 / p - (2 + α))) := by
        dsimp only [S]
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpe0 ENNReal.ofReal_ne_top hmeas_x,
          ENNReal.toReal_ofReal hp0.le]
        have hlint_x : ∫⁻ x : ℝ, ‖bergmanKernel α (uhpCoord (y, x)) w‖ₑ ^ p =
            ENNReal.ofReal (C_s * (y + w.im) ^ (1 - p * (2 + α))) := by
          have hc_eq : (fun x : ℝ ↦ ‖bergmanKernel α (uhpCoord (y, x)) w‖ₑ ^ p) =
              fun x : ℝ ↦ ENNReal.ofReal (‖bergmanKernel α (uhpCoord (y, x)) w‖ ^ p) := by
            ext x; rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
          rw [hc_eq, ← ofReal_integral_eq_lintegral_ofReal hint_y
            (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p), heval_y]
        rw [hlint_x,
          ENNReal.ofReal_rpow_of_nonneg
            (mul_nonneg hCs0.le (Real.rpow_nonneg (add_nonneg hy.le hw_im.le) _))
            (one_div_nonneg.mpr hp0.le),
          Real.mul_rpow hCs0.le (Real.rpow_nonneg (add_nonneg hy.le hw_im.le) _),
          ← Real.rpow_mul (add_nonneg hy.le hw_im.le)]
        congr 3; field_simp [hp0.ne']
      simp only [eNorm_eq_self, omegaWeight_apply, hSy_val]
      rw [ENNReal.ofReal_rpow_of_nonneg
          (mul_nonneg (Real.rpow_nonneg hCs0.le _)
            (Real.rpow_nonneg (add_nonneg hy.le hw_im.le) _)) hq0.le,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)
          (Real.rpow_nonneg hy.le _))]
      congr 1
      have h_exp_match : (1 / p - (2 + α)) * q = -(1 + α_FR + α) := by
        dsimp [α_FR]; ring
      rw [Real.mul_rpow (Real.rpow_nonneg hCs0.le _)
          (Real.rpow_nonneg (add_nonneg hy.le hw_im.le) _),
        ← Real.rpow_mul (add_nonneg hy.le hw_im.le), add_comm y w.im, h_exp_match,
        Real.rpow_neg (add_nonneg hw_im.le hy.le), div_eq_mul_inv]
      dsimp only [C_q]; ring_nf
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt,
      ← ofReal_integral_eq_lintegral_ofReal (hfr_int.const_mul C_q)
        ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun y (hy : 0 < y) ↦
          mul_nonneg hCq0.le (div_nonneg (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)
            (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg (add_nonneg hw_im.le hy.le) _)))),
      integral_const_mul]
  have hint_nn : 0 ≤ C_q * ∫ y in Set.Ioi (0 : ℝ),
      (weightOmega Φ ε y) ^ k * y ^ α / (w.im + y) ^ (1 + α_FR + α) :=
    mul_nonneg hCq0.le (setIntegral_nonneg measurableSet_Ioi
      fun y (hy : 0 < y) ↦ div_nonneg (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε y).le _)
        (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg (add_nonneg hw_im.le hy.le) _))
  have hnorm_val :
      (eMixedUhNorm (omegaWeight Φ ε k) α p q (fun z : ℂ ↦ bergmanKernel α z w)).toReal =
        (C_q * ∫ y in Set.Ioi (0 : ℝ),
          (weightOmega Φ ε y) ^ k * y ^ α / (w.im + y) ^ (1 + α_FR + α)) ^ (1 / q) := by
    rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqe0 ENNReal.ofReal_ne_top hS_meas,
      ENNReal.toReal_ofReal hq0.le, hlint_dens, hlint_eq,
      ENNReal.ofReal_rpow_of_nonneg hint_nn (one_div_nonneg.mpr hq0.le),
      ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]
  have hnorm_lt :
      eMixedUhNorm (omegaWeight Φ ε k) α p q (fun z : ℂ ↦ bergmanKernel α z w) < ∞ := by
    rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_def,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hqe0 ENNReal.ofReal_ne_top hS_meas,
      ENNReal.toReal_ofReal hq0.le, hlint_dens, hlint_eq]
    exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) ENNReal.ofReal_lt_top.ne
  obtain ⟨hfr_lo, hfr_hi⟩ := hfr w.im hw_im
  have hbase_eq :
      ((weightOmega Φ ε w.im) ^ k * w.im ^ (-α_FR)) ^ (1 / q) =
        (weightOmega Φ ε w.im) ^ (k / q) * w.im ^ (-(α + 2) + (α + 1 + q / p) / q) := by
    rw [Real.mul_rpow (Real.rpow_nonneg (weightOmega_pos Φ ε w.im).le _)
        (Real.rpow_nonneg hw_im.le _),
      ← Real.rpow_mul (weightOmega_pos Φ ε w.im).le, ← Real.rpow_mul hw_im.le]
    congr 2
    · ring
    · dsimp [α_FR]; field_simp [hq0.ne']; ring
  have hc₁_eq : c₁ = (C_q * d₁) ^ (1 / q) := rfl
  have hc₂_eq : c₂ = (C_q * d₂) ^ (1 / q) := rfl
  have hd₂0 : 0 < d₂ := hd₁0.trans_le hd₁₂
  have hbase_nn : 0 ≤ (weightOmega Φ ε w.im) ^ k * w.im ^ (-α_FR) :=
    mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε w.im).le _)
      (Real.rpow_nonneg hw_im.le _)
  refine ⟨memMixedBergman_of_eMixedUhNorm_lt_top hholo hnorm_lt, ?_, ?_⟩
  · rw [hnorm_val, ← hbase_eq]
    calc c₁ * ((weightOmega Φ ε w.im) ^ k * w.im ^ (-α_FR)) ^ (1 / q)
        = ((C_q * d₁) * ((weightOmega Φ ε w.im) ^ k * w.im ^ (-α_FR))) ^ (1 / q) := by
          rw [hc₁_eq, Real.mul_rpow (mul_nonneg hCq0.le hd₁0.le) hbase_nn]
      _ ≤ (C_q * ∫ y in Set.Ioi (0 : ℝ),
            (weightOmega Φ ε y) ^ k * y ^ α / (w.im + y) ^ (1 + α_FR + α)) ^ (1 / q) := by
          refine Real.rpow_le_rpow (mul_nonneg (mul_nonneg hCq0.le hd₁0.le) hbase_nn) ?_
            (one_div_nonneg.mpr hq0.le)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hfr_lo hCq0.le
  · rw [hnorm_val, ← hbase_eq]
    calc (C_q * ∫ y in Set.Ioi (0 : ℝ),
          (weightOmega Φ ε y) ^ k * y ^ α / (w.im + y) ^ (1 + α_FR + α)) ^ (1 / q)
        ≤ ((C_q * d₂) * ((weightOmega Φ ε w.im) ^ k * w.im ^ (-α_FR))) ^ (1 / q) := by
          refine Real.rpow_le_rpow hint_nn ?_ (one_div_nonneg.mpr hq0.le)
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hfr_hi hCq0.le
      _ = c₂ * ((weightOmega Φ ε w.im) ^ k * w.im ^ (-α_FR)) ^ (1 / q) := by
          rw [hc₂_eq, Real.mul_rpow (mul_nonneg hCq0.le hd₂0.le) hbase_nn]

/-- Every normalized Bergman atom `bergmanAtom α δ γ l j` belongs to
$A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ for all $k \in \mathbb{R}$. -/
theorem memMixedBergman_bergmanAtom
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p q : ℝ}
    (hα : -1 < α) (hp : 1 < p) (hq : 1 < q) (ε : Bool × Bool) (k δ γ : ℝ) (l j : ℤ) :
    MemMixedBergman (omegaWeight Φ ε k) α p q (bergmanAtom α δ γ l j) := by
  obtain ⟨_, _, _, _, hker⟩ := exists_eMixedUhNorm_bergmanKernel_equiv hΦ hα hp hq ε k
  have hk := (hker (whitneyLattice_mem_upperHalfPlaneSet δ γ l j)).1
  exact ⟨hk.1.const_mul _, hk.2.smul ((2 ^ (γ * (j : ℝ) * (α + 2)) : ℝ) : ℂ)⟩

/-- Uniform two-sided norm comparability for normalized Bergman atoms:
$c_1 W_1(j)^{1/q} \le \|a_{l,j}\|_{A^{p,q}_{\omega^k,\alpha}} \le c_2 W_1(j)^{1/q}$
for all $l, j \in \mathbb{Z}$. -/
theorem exists_norm_bergmanAtom_equiv
    {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ) {α p q : ℝ}
    (hα : -1 < α) (hp : 1 < p) (hq : 1 < q) (ε : Bool × Bool) (k δ γ : ℝ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ l j : ℤ,
        c₁ * (seqVerticalWeight Φ ε k α γ p q j) ^ (1 / q) ≤
          ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanAtom α δ γ l j)) ∧
        ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanAtom α δ γ l j)) ≤
          c₂ * (seqVerticalWeight Φ ε k α γ p q j) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨c₁, c₂, hc₁, hc₁₂, hker⟩ :=
    exists_eMixedUhNorm_bergmanKernel_equiv hΦ hα hp hq ε k
  refine ⟨c₁, c₂, hc₁, hc₁₂, fun l j ↦ ?_⟩
  obtain ⟨_, hlo, hhi⟩ := hker (whitneyLattice_mem_upperHalfPlaneSet δ γ l j)
  rw [whitneyLattice_im, whitneyY_def] at hlo hhi
  have hnorm_atom :
      ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanAtom α δ γ l j)) =
        (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
          ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q
            (fun z ↦ bergmanKernel α z (whitneyLattice δ γ l j))) := by
    have hsmul : bergmanAtom α δ γ l j =
        ((2 ^ (γ * (j : ℝ) * (α + 2)) : ℝ) : ℂ) •
          (fun z ↦ bergmanKernel α z (whitneyLattice δ γ l j)) := by
      ext z; simp [bergmanAtom_def, smul_eq_mul]
    rw [hsmul, eMixedUhNorm_smul, ENNReal.toReal_mul, toReal_eNorm,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg zero_le_two _)]
  have hw_eq :
      (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
        ((weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ (k / q) *
          ((2 : ℝ) ^ (γ * (j : ℝ))) ^ (-(α + 2) + (α + 1 + q / p) / q)) =
      (seqVerticalWeight Φ ε k α γ p q j) ^ (1 / q) := by
    rw [seqVerticalWeight_def,
      Real.mul_rpow (Real.rpow_nonneg (weightOmega_pos Φ ε _).le _)
        (Real.rpow_nonneg zero_le_two _),
      ← Real.rpow_mul (weightOmega_pos Φ ε _).le,
      ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two]
    have hpow2 : (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
        (2 : ℝ) ^ (γ * (j : ℝ) * (-(α + 2) + (α + 1 + q / p) / q)) =
        (2 : ℝ) ^ (γ * (j : ℝ) * (α + 1 + q / p) * (1 / q)) := by
      rw [← Real.rpow_add zero_lt_two]
      congr 1; ring
    calc (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
          ((weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ (k / q) *
            (2 : ℝ) ^ (γ * (j : ℝ) * (-(α + 2) + (α + 1 + q / p) / q)))
        = (weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ (k * (1 / q)) *
            ((2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
              (2 : ℝ) ^ (γ * (j : ℝ) * (-(α + 2) + (α + 1 + q / p) / q))) := by
          rw [div_eq_mul_inv, one_div]; ring
      _ = (weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ (k * (1 / q)) *
            (2 : ℝ) ^ (γ * (j : ℝ) * (α + 1 + q / p) * (1 / q)) := by rw [hpow2]
  rw [hnorm_atom, ← hw_eq]
  refine ⟨?_, ?_⟩
  · calc c₁ * ((2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
          ((weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ (k / q) *
            ((2 : ℝ) ^ (γ * (j : ℝ))) ^ (-(α + 2) + (α + 1 + q / p) / q)))
        = (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
            (c₁ * ((weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ (k / q) *
              ((2 : ℝ) ^ (γ * (j : ℝ))) ^ (-(α + 2) + (α + 1 + q / p) / q))) := by ring
      _ ≤ (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
            ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q
              (fun z ↦ bergmanKernel α z (whitneyLattice δ γ l j))) :=
          mul_le_mul_of_nonneg_left hlo (Real.rpow_nonneg zero_le_two _)
  · calc (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
          ENNReal.toReal (eMixedUhNorm (omegaWeight Φ ε k) α p q
            (fun z ↦ bergmanKernel α z (whitneyLattice δ γ l j)))
        ≤ (2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
            (c₂ * ((weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ (k / q) *
              ((2 : ℝ) ^ (γ * (j : ℝ))) ^ (-(α + 2) + (α + 1 + q / p) / q))) :=
          mul_le_mul_of_nonneg_left hhi (Real.rpow_nonneg zero_le_two _)
      _ = c₂ * ((2 : ℝ) ^ (γ * (j : ℝ) * (α + 2)) *
            ((weightOmega Φ ε ((2 : ℝ) ^ (γ * (j : ℝ)))) ^ (k / q) *
              ((2 : ℝ) ^ (γ * (j : ℝ))) ^ (-(α + 2) + (α + 1 + q / p) / q))) := by ring

end BergmanAtoms

/-! ### 2. Canonical Holomorphic Representatives and Sampling Restriction $R$ -/

section SamplingOperator

/-- Extract a canonical holomorphic representative $F_0 \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$
for any element $F$ of `MixedBergmanSpace (omegaWeight Φ ε k) α p q`. -/
def bergmanHoloRep {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α p q : ℝ}
    (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q) : ℂ → ℂ :=
  F.2.choose

theorem memMixedBergman_bergmanHoloRep {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α p q : ℝ}
    (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q) :
    MemMixedBergman (omegaWeight Φ ε k) α p q (bergmanHoloRep F) :=
  F.2.choose_spec.1

theorem ae_eq_bergmanHoloRep {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α p q : ℝ}
    (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q) :
    (⇑(F.1) : ℝ × ℝ → ℂ) =ᵐ[(uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)]
      fun yx ↦ bergmanHoloRep F (uhpCoord yx) :=
  F.2.choose_spec.2

theorem toReal_eMixedUhNorm_bergmanHoloRep {Φ : ℝ → ℝ} {ε : Bool × Bool} {k α p q : ℝ}
    (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] :
    (eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanHoloRep F)).toReal = ‖F‖ := by
  change (eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanHoloRep F)).toReal = ‖F.1‖
  rw [MeasureTheory.MixedLp.norm_def, eMixedUhNorm_def,
    MeasureTheory.eProdLpNorm_congr_ae (ae_eq_bergmanHoloRep F)]

/-- Uniqueness of holomorphic representatives on $\mathbb{C}_+$: if $f$ satisfies
`MemMixedBergman (omegaWeight Φ ε k) α p q f` and agrees a.e. in $(y, x)$ with $F$, then
`bergmanHoloRep F z = f z` for every $z \in \mathbb{C}_+$. -/
theorem bergmanHoloRep_eq_on_uhp {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {ε : Bool × Bool} {k α p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q) {f : ℂ → ℂ}
    (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    (hae : (⇑(F.1) : ℝ × ℝ → ℂ) =ᵐ[(uhpVerticalMeasure (omegaWeight Φ ε k) α).prod
      (volume : Measure ℝ)] fun yx ↦ f (uhpCoord yx))
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanHoloRep F z = f z := by
  have hF0 := memMixedBergman_bergmanHoloRep F
  have hdiff : MemMixedBergman (omegaWeight Φ ε k) α p q (bergmanHoloRep F - f) :=
    ⟨hF0.1.sub hf.1, hF0.2.sub hf.2⟩
  have hzero_ae : (fun yx : ℝ × ℝ ↦ (bergmanHoloRep F - f) (uhpCoord yx)) =ᵐ[
      (uhpVerticalMeasure (omegaWeight Φ ε k) α).prod (volume : Measure ℝ)] 0 := by
    filter_upwards [ae_eq_bergmanHoloRep F, hae] with yx h1 h2
    simp only [Pi.sub_apply, Pi.zero_apply, ← h1, ← h2, sub_self]
  have hnorm_zero : eMixedUhNorm (omegaWeight Φ ε k) α p q (bergmanHoloRep F - f) = 0 := by
    rw [eMixedUhNorm_def, MeasureTheory.eProdLpNorm_congr_ae hzero_ae]
    simp
  obtain ⟨C₀, _, hpt⟩ := exists_const_pointwise_bound_mixedBergman hΦ (α := α) hp.le hq.le ε k
  have h1 := hpt hdiff z.im z.re hz
  have hcoord : uhpCoord (z.im, z.re) = z := by rw [uhpCoord_def, Complex.re_add_im]
  rw [hcoord, hnorm_zero, ENNReal.toReal_zero, mul_zero, zero_mul, norm_le_zero_iff,
    Pi.sub_apply, sub_eq_zero] at h1
  exact h1

theorem bergmanHoloRep_toMixedBergman {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {ε : Bool × Bool} {k α p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {f : ℂ → ℂ} (hf : MemMixedBergman (omegaWeight Φ ε k) α p q f)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanHoloRep hf.toMixedBergman z = f z :=
  bergmanHoloRep_eq_on_uhp hΦ hp hq hf.toMixedBergman hf hf.2.coeFn_toMixedLp hz

theorem bergmanHoloRep_zero {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {ε : Bool × Bool} {k α p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanHoloRep (0 : MixedBergmanSpace (omegaWeight Φ ε k) α p q) z = 0 :=
  bergmanHoloRep_eq_on_uhp hΦ hp hq 0
    ⟨fun _ _ ↦ differentiableWithinAt_const (0 : ℂ), MeasureTheory.MemProdLp.zero⟩
    MeasureTheory.MixedLp.coeFn_zero hz

theorem bergmanHoloRep_add {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {ε : Bool × Bool} {k α p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (F G : MixedBergmanSpace (omegaWeight Φ ε k) α p q)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanHoloRep (F + G) z = bergmanHoloRep F z + bergmanHoloRep G z := by
  have hF := memMixedBergman_bergmanHoloRep F
  have hG := memMixedBergman_bergmanHoloRep G
  refine bergmanHoloRep_eq_on_uhp hΦ hp hq (F + G) ⟨hF.1.add hG.1, hF.2.add hG.2⟩ ?_ hz
  filter_upwards [MeasureTheory.MixedLp.coeFn_add F.1 G.1,
    ae_eq_bergmanHoloRep F, ae_eq_bergmanHoloRep G] with yx hadd h1 h2
  have hFG : ((F + G).1 : ℝ × ℝ → ℂ) yx = (F.1 + G.1 : _) yx := rfl
  rw [hFG, hadd, Pi.add_apply, h1, h2]; rfl

theorem bergmanHoloRep_smul {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {ε : Bool × Bool} {k α p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (c : ℂ) (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanHoloRep (c • F) z = c * bergmanHoloRep F z := by
  have hF := memMixedBergman_bergmanHoloRep F
  refine bergmanHoloRep_eq_on_uhp hΦ hp hq (c • F) ⟨hF.1.const_smul c, hF.2.smul c⟩ ?_ hz
  filter_upwards [MeasureTheory.MixedLp.coeFn_smul c F.1, ae_eq_bergmanHoloRep F] with yx hsmul h1
  have hcF : ((c • F).1 : ℝ × ℝ → ℂ) yx = (c • F.1 : _) yx := rfl
  rw [hcF, hsmul, Pi.smul_apply, h1]; rfl

theorem bergmanHoloRep_sub {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {ε : Bool × Bool} {k α p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (F G : MixedBergmanSpace (omegaWeight Φ ε k) α p q)
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    bergmanHoloRep (F - G) z = bergmanHoloRep F z - bergmanHoloRep G z := by
  rw [sub_eq_add_neg, bergmanHoloRep_add hΦ hp hq F (-G) hz,
    show -G = (-1 : ℂ) • G by simp, bergmanHoloRep_smul hΦ hp hq (-1 : ℂ) G hz]
  ring

/-- Pointwise evaluation functional bound on `MixedBergmanSpace` at any $z \in \mathbb{C}_+$. -/
theorem exists_const_norm_bergmanHoloRep_le {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {ε : Bool × Bool} {k α p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    {z : ℂ} (hz : z ∈ UpperHalfPlane.upperHalfPlaneSet) :
    ∃ C_z : ℝ, 0 ≤ C_z ∧ ∀ F : MixedBergmanSpace (omegaWeight Φ ε k) α p q,
      ‖bergmanHoloRep F z‖ ≤ C_z * ‖F‖ := by
  obtain ⟨C₀, hC₀, hpt⟩ := exists_const_pointwise_bound_mixedBergman hΦ (α := α) hp.le hq.le ε k
  let w : ℝ := (weightOmega Φ ε z.im) ^ (-k / q) * z.im ^ (-(1 + α) / q - 1 / p)
  refine ⟨C₀ * w, mul_nonneg hC₀.le (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε z.im).le _)
    (Real.rpow_nonneg (show 0 < z.im from hz).le _)), fun F ↦ ?_⟩
  have h1 := hpt (memMixedBergman_bergmanHoloRep F) z.im z.re hz
  have hcoord : uhpCoord (z.im, z.re) = z := by rw [uhpCoord_def, Complex.re_add_im]
  rw [hcoord, toReal_eMixedUhNorm_bergmanHoloRep] at h1
  calc ‖bergmanHoloRep F z‖ ≤ C₀ * ‖F‖ * w := h1
    _ = (C₀ * w) * ‖F‖ := by ring

private lemma seqVerticalWeight_eq_whitneyY
    (Φ : ℝ → ℝ) (ε : Bool × Bool) (k α γ p q : ℝ) (j : ℤ) :
    seqVerticalWeight Φ ε k α γ p q j =
      (weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p) := by
  rw [seqVerticalWeight_def, whitneyY_def, ← Real.rpow_mul zero_le_two]

/-- Every $F \in A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ samples into
$\ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$ (`eq:sampling1`). -/
theorem memMixedSeq_sampling {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ)
    (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q) :
    MemMixedSeq Φ ε k α γ p q
      (fun jl : ℤ × ℤ ↦ bergmanHoloRep F (whitneyLattice δ γ jl.2 jl.1)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨_, _, hreal⟩ :=
    real_tsum_whitneyLattice_le hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
  obtain ⟨hsum_l, hsum_j, _⟩ := hreal (memMixedBergman_bergmanHoloRep F)
  rw [memMixedSeq_iff, eMixedSeqNorm_eq_tsum hp0 hq0]
  refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hq0.le) ?_
  have hterm_eq : ∀ j : ℤ,
      (∑' l : ℤ, ‖bergmanHoloRep F (whitneyLattice δ γ l j)‖ₑ ^ p) ^ (q / p) *
        ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) =
      ENNReal.ofReal ((∑' l : ℤ, ‖bergmanHoloRep F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
        ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p))) := by
    intro j
    have hl_eq : (∑' l : ℤ, ‖bergmanHoloRep F (whitneyLattice δ γ l j)‖ₑ ^ p) =
        ENNReal.ofReal (∑' l : ℤ, ‖bergmanHoloRep F (whitneyLattice δ γ l j)‖ ^ p) := by
      have hc : (fun l : ℤ ↦ ‖bergmanHoloRep F (whitneyLattice δ γ l j)‖ₑ ^ p) =
          fun l : ℤ ↦ ENNReal.ofReal (‖bergmanHoloRep F (whitneyLattice δ γ l j)‖ ^ p) := by
        ext l; rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
      rw [hc, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_l j)]
    have hqp_nn : 0 ≤ q / p := div_nonneg hq0.le hp0.le
    have hsum_nn : 0 ≤ ∑' l : ℤ, ‖bergmanHoloRep F (whitneyLattice δ γ l j)‖ ^ p :=
      tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
    rw [hl_eq, ENNReal.ofReal_rpow_of_nonneg hsum_nn hqp_nn,
      seqVerticalWeight_eq_whitneyY, ← ENNReal.ofReal_mul (Real.rpow_nonneg hsum_nn _)]
  simp_rw [hterm_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg
    (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
    (mul_nonneg (Real.rpow_nonneg (weightOmega_pos Φ ε _).le _)
      (Real.rpow_nonneg (whitneyY_pos γ j).le _))) hsum_j]
  exact ENNReal.ofReal_lt_top.ne

/-- Underlying $\mathbb{C}$-linear map of `samplingRestriction`. -/
def samplingRestrictionLinearMap {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ) :
    MixedBergmanSpace (omegaWeight Φ ε k) α p q →ₗ[ℂ] MixedSeqSpace Φ ε k α γ p q where
  toFun F :=
    (memMixedSeq_sampling hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k F).toMixedSeq
  map_add' F G := by
    apply mixedSeqSpace_ext; intro jl
    rw [coeFn_toMixedSeq,
      (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_add _ _)) jl,
      Pi.add_apply, coeFn_toMixedSeq, coeFn_toMixedSeq]
    exact bergmanHoloRep_add hΦ hp hq F G (whitneyLattice_mem_upperHalfPlaneSet δ γ jl.2 jl.1)
  map_smul' c F := by
    apply mixedSeqSpace_ext; intro jl
    rw [RingHom.id_apply, coeFn_toMixedSeq,
      (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_smul c _)) jl,
      Pi.smul_apply, coeFn_toMixedSeq, smul_eq_mul]
    exact bergmanHoloRep_smul hΦ hp hq c F (whitneyLattice_mem_upperHalfPlaneSet δ γ jl.2 jl.1)

/-- The bounded $\mathbb{C}$-linear sampling restriction operator
$R \colon A^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+) \to \ell^{p,q}_{\omega^k,\alpha}(\mathbb{C}_+)$,
$F \mapsto \{F_0(z_{l,j})\}_{l,j \in \mathbb{Z}}$ (`ll. 810–812`). -/
def samplingRestriction {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] :
    MixedBergmanSpace (omegaWeight Φ ε k) α p q →L[ℂ] MixedSeqSpace Φ ε k α γ p q := by
  have : CompleteSpace (MixedBergmanSpace (omegaWeight Φ ε k) α p q) :=
    completeSpace_mixedBergmanSpace_weightOmega_rpow hΦ hp.le hq.le ε k
  refine ContinuousLinearMap.ofSeqClosedGraph
    (g := samplingRestrictionLinearMap hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k)
    fun u F lam hu hRu ↦ ?_
  apply mixedSeqSpace_ext; intro jl
  have hpt_F : Tendsto (fun n : ℕ ↦ bergmanHoloRep (u n) (whitneyLattice δ γ jl.2 jl.1))
      atTop (𝓝 (bergmanHoloRep F (whitneyLattice δ γ jl.2 jl.1))) := by
    obtain ⟨Cz, _, hCz⟩ := exists_const_norm_bergmanHoloRep_le hΦ (ε := ε) (k := k)
      (α := α) hp hq (whitneyLattice_mem_upperHalfPlaneSet δ γ jl.2 jl.1)
    rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      ((hu.const_mul Cz).trans_eq (by rw [mul_zero]))
    rw [← bergmanHoloRep_sub hΦ hp hq (u n) F (whitneyLattice_mem_upperHalfPlaneSet δ γ jl.2 jl.1)]
    exact hCz (u n - F)
  have hpt_lam : Tendsto (fun n : ℕ ↦ (samplingRestrictionLinearMap hΦ hα hp hq
      hδ₀ hδ₁ hγ_min hγ_max ε k (u n)) jl) atTop (𝓝 (lam jl)) := by
    have hp0 : 0 < p := zero_lt_one.trans hp
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hw_pos : 0 < seqVerticalWeight Φ ε k α γ p q jl.1 :=
      seqVerticalWeight_pos Φ ε k α γ p q jl.1
    have hcoeff_pos : 0 < (seqVerticalWeight Φ ε k α γ p q jl.1) ^ (1 / q) :=
      Real.rpow_pos_of_pos hw_pos _
    rw [tendsto_iff_norm_sub_tendsto_zero] at hRu ⊢
    have hbound : ∀ n : ℕ,
        ‖(samplingRestrictionLinearMap hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k (u n)) jl - lam jl‖ ≤
          ((seqVerticalWeight Φ ε k α γ p q jl.1) ^ (1 / q))⁻¹ *
            ‖samplingRestrictionLinearMap hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k (u n) - lam‖ := by
      intro n
      set diff := samplingRestrictionLinearMap hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k (u n) - lam
      have hdiff_jl : (diff : ℤ × ℤ → ℂ) jl =
          (samplingRestrictionLinearMap hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k (u n)) jl - lam jl :=
        (ae_prod_seqVerticalMeasure_iff.mp (MeasureTheory.MixedLp.coeFn_sub _ _)) jl
      rw [← hdiff_jl, le_inv_mul_iff₀ hcoeff_pos]
      have hsingle : ENNReal.ofReal ((seqVerticalWeight Φ ε k α γ p q jl.1) ^ (1 / q) *
          ‖(diff : ℤ × ℤ → ℂ) jl‖) ≤ eMixedSeqNorm Φ ε k α γ p q (⇑diff) := by
        rw [eMixedSeqNorm_eq_tsum hp0 hq0]
        have hl_le : ‖(diff : ℤ × ℤ → ℂ) jl‖ₑ ^ p ≤
            ∑' l : ℤ, ‖(diff : ℤ × ℤ → ℂ) (jl.1, l)‖ₑ ^ p :=
          le_tsum (f := fun l : ℤ ↦ ‖(diff : ℤ × ℤ → ℂ) (jl.1, l)‖ₑ ^ p) jl.2
        have hqp_le : (‖(diff : ℤ × ℤ → ℂ) jl‖ₑ ^ p) ^ (q / p) ≤
            (∑' l : ℤ, ‖(diff : ℤ × ℤ → ℂ) (jl.1, l)‖ₑ ^ p) ^ (q / p) :=
          ENNReal.rpow_le_rpow hl_le (div_nonneg hq0.le hp0.le)
        have hj_le := le_tsum (f := fun j : ℤ ↦
          (∑' l : ℤ, ‖(diff : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) ^ (q / p) *
            ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j)) jl.1
        have hterm_le : ‖(diff : ℤ × ℤ → ℂ) jl‖ₑ ^ q *
            ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q jl.1) ≤
            ∑' j : ℤ, (∑' l : ℤ, ‖(diff : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) ^ (q / p) *
              ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) := by
          calc ‖(diff : ℤ × ℤ → ℂ) jl‖ₑ ^ q *
                ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q jl.1)
              = (‖(diff : ℤ × ℤ → ℂ) jl‖ₑ ^ p) ^ (q / p) *
                  ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q jl.1) := by
                rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hp0.ne']
            _ ≤ (∑' l : ℤ, ‖(diff : ℤ × ℤ → ℂ) (jl.1, l)‖ₑ ^ p) ^ (q / p) *
                  ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q jl.1) :=
                mul_le_mul_of_nonneg_right hqp_le bot_le
            _ ≤ _ := hj_le
        have hrpow := ENNReal.rpow_le_rpow hterm_le (one_div_nonneg.mpr hq0.le)
        rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq0.le),
          ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hw_pos.le (one_div_nonneg.mpr hq0.le),
          mul_comm, ← ofReal_norm, ← ENNReal.ofReal_mul hcoeff_pos.le] at hrpow
        exact hrpow
      have htoReal := ENNReal.toReal_mono diff.prop.ne hsingle
      rwa [ENNReal.toReal_ofReal (mul_nonneg hcoeff_pos.le (norm_nonneg _)),
        eMixedSeqNorm_def, ← MeasureTheory.MixedLp.norm_def] at htoReal
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound
      ((hRu.const_mul _).trans_eq (by rw [mul_zero]))
  have h_eq_fn : (fun n : ℕ ↦ (samplingRestrictionLinearMap hΦ hα hp hq
      hδ₀ hδ₁ hγ_min hγ_max ε k (u n)) jl) =
      fun n : ℕ ↦ bergmanHoloRep (u n) (whitneyLattice δ γ jl.2 jl.1) := by
    ext n
    exact coeFn_toMixedSeq (memMixedSeq_sampling hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k (u n)) jl
  rw [h_eq_fn] at hpt_lam
  rw [samplingRestrictionLinearMap, LinearMap.coe_mk, AddHom.coe_mk, coeFn_toMixedSeq]
  exact tendsto_nhds_unique hpt_lam hpt_F

@[simp]
theorem samplingRestriction_apply {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q δ γ : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q)
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ)
    (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)]
    (F : MixedBergmanSpace (omegaWeight Φ ε k) α p q) (jl : ℤ × ℤ) :
    (samplingRestriction hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k F) jl =
      bergmanHoloRep F (whitneyLattice δ γ jl.2 jl.1) := by
  have : CompleteSpace (MixedBergmanSpace (omegaWeight Φ ε k) α p q) :=
    completeSpace_mixedBergmanSpace_weightOmega_rpow hΦ hp.le hq.le ε k
  rw [samplingRestriction, ContinuousLinearMap.coeFn_ofSeqClosedGraph,
    samplingRestrictionLinearMap, LinearMap.coe_mk, AddHom.coe_mk, coeFn_toMixedSeq]

/-- Lower coercivity bound for `samplingRestriction` for sufficiently small $\delta > 0$
(`thm:sampling`, `eq:sampling2`, `l. 832`). -/
theorem exists_pos_norm_le_norm_samplingRestriction {Φ : ℝ → ℝ} (hΦ : IsAdmissibleGrowth Φ)
    {α p q : ℝ} (hα : -1 < α) (hp : 1 < p) (hq : 1 < q) (ε : Bool × Bool) (k : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p)] :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ hδ₀_lt1 : δ₀ < 1,
      ∀ {δ γ : ℝ} (hδ₀ : 0 < δ) (hδ_lt : δ < δ₀)
        (hγ_min : gammaMin δ < γ) (hγ_max : γ < gammaMax δ),
      ∃ C₀ : ℝ, 0 < C₀ ∧
        ∀ F : MixedBergmanSpace (omegaWeight Φ ε k) α p q,
          ‖F‖ ≤ C₀ * ‖samplingRestriction hΦ hα hp hq hδ₀ (hδ_lt.trans hδ₀_lt1)
            hγ_min hγ_max ε k F‖ := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨δ₀, hδ₀_pos, hδ₀_lt1, hmain⟩ :=
    exists_delta_norm_mixedBergman_le_tsum_whitneyLattice hΦ hα hp hq ε k
  refine ⟨δ₀, hδ₀_pos, hδ₀_lt1, fun {δ γ} hδ₀ hδ_lt hγ_min hγ_max ↦ ?_⟩
  obtain ⟨C', hC'0, hle⟩ := hmain hδ₀ hδ_lt hγ_min hγ_max
  refine ⟨C' ^ (1 / q), Real.rpow_pos_of_pos hC'0 _, fun F ↦ ?_⟩
  have hδ₁ : δ < 1 := hδ_lt.trans hδ₀_lt1
  let R := samplingRestriction hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
  have h1 := hle (memMixedBergman_bergmanHoloRep F)
  rw [← omegaWeight_def, toReal_eMixedUhNorm_bergmanHoloRep F] at h1
  have htsum_eq :
      (∑' j : ℤ,
        (∑' l : ℤ, ‖bergmanHoloRep F (whitneyLattice δ γ l j)‖ ^ p) ^ (q / p) *
          ((weightOmega Φ ε (whitneyY γ j)) ^ k * (whitneyY γ j) ^ (α + 1 + q / p))) =
      ‖R F‖ ^ q := by
    have hR_norm := norm_mixedSeqSpace_eq_tsum (Φ := Φ) (ε := ε) (k := k) (α := α) (γ := γ)
      hp0 hq0 (R F)
    have hsum_l : ∀ j : ℤ, Summable (fun l : ℤ ↦ ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
      intro j
      obtain ⟨_, _, hreal⟩ := real_tsum_whitneyLattice_le hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
      obtain ⟨hsl, _, _⟩ := hreal (memMixedBergman_bergmanHoloRep F)
      exact (hsl j).congr fun l ↦ by rw [samplingRestriction_apply]
    have hsum_j : Summable (fun j : ℤ ↦
        (∑' l : ℤ, ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ^ (q / p) *
          seqVerticalWeight Φ ε k α γ p q j) := by
      obtain ⟨_, _, hreal⟩ := real_tsum_whitneyLattice_le hΦ hα hp hq hδ₀ hδ₁ hγ_min hγ_max ε k
      obtain ⟨_, hsj, _⟩ := hreal (memMixedBergman_bergmanHoloRep F)
      refine hsj.congr fun j ↦ ?_
      rw [seqVerticalWeight_eq_whitneyY]
      congr 1
      refine congr_arg (fun s : ℝ ↦ s ^ (q / p)) (tsum_congr fun l ↦ ?_)
      rw [samplingRestriction_apply]
    have hterm_e : ∀ j : ℤ,
        (∑' l : ℤ, ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) ^ (q / p) *
          ENNReal.ofReal (seqVerticalWeight Φ ε k α γ p q j) =
        ENNReal.ofReal ((∑' l : ℤ, ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ^ (q / p) *
          seqVerticalWeight Φ ε k α γ p q j) := by
      intro j
      have hsnn : 0 ≤ ∑' l : ℤ, ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ ^ p :=
        tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p
      have hl : (∑' l : ℤ, ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) =
          ENNReal.ofReal (∑' l : ℤ, ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
        have hc : (fun l : ℤ ↦ ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ₑ ^ p) =
            fun l : ℤ ↦ ENNReal.ofReal (‖(R F : ℤ × ℤ → ℂ) (j, l)‖ ^ p) := by
          ext l; rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
        rw [hc, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hsum_l j)]
      rw [hl, ENNReal.ofReal_rpow_of_nonneg hsnn (div_nonneg hq0.le hp0.le),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hsnn _)]
    have houter_nn : 0 ≤ ∑' j : ℤ,
        (∑' l : ℤ, ‖(R F : ℤ × ℤ → ℂ) (j, l)‖ ^ p) ^ (q / p) *
          seqVerticalWeight Φ ε k α γ p q j :=
      tsum_nonneg fun j ↦ mul_nonneg
        (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
        (seqVerticalWeight_pos Φ ε k α γ p q j).le
    simp_rw [hterm_e] at hR_norm
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg
        (Real.rpow_nonneg (tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p) _)
        (seqVerticalWeight_pos Φ ε k α γ p q j).le) hsum_j,
      ENNReal.ofReal_rpow_of_nonneg houter_nn (one_div_nonneg.mpr hq0.le),
      ENNReal.toReal_ofReal (Real.rpow_nonneg houter_nn _)] at hR_norm
    rw [hR_norm, ← Real.rpow_mul houter_nn, one_div_mul_cancel hq0.ne', Real.rpow_one]
    refine tsum_congr fun j ↦ ?_
    rw [seqVerticalWeight_eq_whitneyY]
    congr 1
    refine congr_arg (fun s : ℝ ↦ s ^ (q / p)) (tsum_congr fun l ↦ ?_)
    rw [samplingRestriction_apply]
  rw [htsum_eq] at h1
  have hrpow := Real.rpow_le_rpow (by positivity) h1 (one_div_nonneg.mpr hq0.le)
  rw [← Real.rpow_mul (norm_nonneg F), mul_one_div_cancel hq0.ne', Real.rpow_one,
    Real.mul_rpow hC'0.le (Real.rpow_nonneg (norm_nonneg (R F)) q),
    ← Real.rpow_mul (norm_nonneg (R F)), mul_one_div_cancel hq0.ne', Real.rpow_one] at hrpow
  exact hrpow

end SamplingOperator

end
end Papers.arxiv_2401_02507
