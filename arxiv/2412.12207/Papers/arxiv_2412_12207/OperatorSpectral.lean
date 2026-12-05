module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin A. Rybakov, "Spectral
   Representation and Simulation of Fractional Brownian Motion", arXiv:2412.12207 (v1),
   https://arxiv.org/abs/2412.12207, DOI: https://doi.org/10.3390/computation13010019. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_12207.PowerSpectral
public import Papers.arxiv_2412_12207.SpectralCalculus

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

/-!
# Spectral Characteristics of Operators Relative to Legendre Polynomials

Formalizes the Legendre-basis results of Section 6 (`\label{secSpOper}`) of Konstantin A. Rybakov,
*Spectral Representation and Simulation of Fractional Brownian Motion* (`arXiv:2412.12207v1`,
*Computation* 2025, 13(1), 19): explicit column and row expansions for the multiplication operator
$A^\alpha$, diagonalization of the time-inversion operator $M$, explicit Pochhammer expansions for
the left- and right-sided Riemann–Liouville fractional integration operators $P^{-\beta}$ and
$D^{-\beta}$, mutual-inverse matrix products $A^\alpha A^{-\alpha} = I$, symmetric/skew-symmetric
parity decomposition $P^{-\beta} = P_s^{-\beta} + P_a^{-\beta}$ and conjugation
$P^{-\beta} = M D^{-\beta} M$, and the Legendre-basis covariance spectral characteristic $S^H$.
All results are proved under standard Lean axioms.

## Main declarations

* Proposition 1 & Remark 3: `mulPowerSpectralChar_eq_sum`,
  `mulPowerSpectralChar_eq_clmSpectralChar`, `mulPowerSpectralChar_symm`,
  `mulPowerSpectralChar_row_eq_sum`.
* Proposition 2: `inversionSpectralChar_eq_kronecker`, `inversionSpectralChar_eq_clmSpectralChar`.
* Proposition 3: `riemannLiouvilleIntegral_scaledLegendre`, `fracIntLeftSpectralChar_eq_sum`,
  `fracIntLeftSpectralChar_eq_clmSpectralChar`, `fracIntRightSpectralChar_eq_clmSpectralChar`.
* Remark 4: `mulPowerOp_neg_cancel`, `hasSum_mulPowerSpectralChar_mul_neg`,
  `tsum_mulPowerSpectralChar_mul_neg`, `tsum_mulPowerSpectralChar_hurst_left`,
  `tsum_mulPowerSpectralChar_hurst_right`.
* Proposition 4 (Legendre), Remark 5 & erratum witness: `fracIntRightSpectralChar_eq_transpose`,
  `rlKernelLeft`, `rlKernelRight`, `rlKernelLeft_eq_rlKernelRight_swap`,
  `fracIntRightSpectralChar_row_eq_sum`, `fracIntRightSpectralChar_row_printed_false`.
* Proposition 5 & Remark 6: `fracIntLeftSpectralChar_eq_sign_right`,
  `fracIntLeftSpectralChar_swap`, `fracIntLeftSpectralChar_eq_symm_add_skew`,
  `fracIntRightSpectralChar_eq_symm_sub_skew`, `fracIntSymmSpectralChar_symm`,
  `fracIntSkewSpectralChar_skew`, `fracIntSymmSpectralChar_eq_ite`,
  `fracIntSkewSpectralChar_eq_ite`, `fracIntLeftSpectralChar_eq_inversion_conj`,
  `fracIntLeftSpectralChar_eq_inversion_conj_transpose`, `clmSpectralChar_fracIntLeft_eq_conj`.
* Proposition 6 (Legendre): `fbmCovSpectralChar_scaledLegendreBasis`.

## Source correspondence

`Rybakov_arXiv_v2.tex` (`arXiv:2412.12207v1`):
Section 6 (`\label{secSpOper}`): Propositions `\label{propSpAOperAlphaExplicit}`,
`\label{propSpMOper}`, `\label{propSpOperIFracLExplicit}`, `\label{propSpOperIFracRExplicit}`
(Legendre specialization), `\label{propSpOperIFracLR}`, `\label{propSpFBMCov}` (Legendre
specialization), and Remarks `\label{remSpAOper1}`, `\label{remSpAOper2}`,
`\label{propSpOperIFrac}`, and the conjugation remark following Proposition 5.

## Formalization notes

* **Section 6, Remark 5 (`\label{propSpOperIFrac}`)**: the row expansion for $D_{i*}^{-\beta}$
  prints the Legendre coefficient $l_{jk}$ inside the sum over $k = 0, \dots, i$ instead of
  $l_{ik}$. At $T = 1$, $\beta = 1$, $i = 0$, $j = 1$, the true value is $D_{0,1}^{-1} =
  \sqrt{3}/6$ whereas replacing $l_{0,0} = 1$ by $l_{1,0} = -1$ yields $-\sqrt{3}/6$. We prove
  the corrected identity `fracIntRightSpectralChar_row_eq_sum` and disprove the printed formula in
  `fracIntRightSpectralChar_row_printed_false`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2412_12207

/-! ### Private analytic and measure-theoretic helpers -/

section Helpers

private lemma integrableOn_Ioo_rpow_mul_scaledLegendre' {T α : ℝ} (hT : 0 < T) (hα : -1 < α)
    (i : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ α * scaledLegendre T i t) (Ioo 0 T) := by
  have hrpow : IntegrableOn (fun t : ℝ ↦ t ^ α) (Ioo 0 T) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT).mpr hα
  refine (hrpow.const_mul (Real.sqrt ((2 * (i : ℝ) + 1) / T))).mono' ?_ ?_
  · exact ((measurable_id.pow_const α).mul
      (continuous_scaledLegendre T i).measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le α), mul_comm]
    exact mul_le_mul_of_nonneg_right
      (abs_scaledLegendre_le hT i (Ioo_subset_Icc_self ht)) (Real.rpow_nonneg ht.1.le α)

private lemma mulPower_scaledLegendre_memLp {T : ℝ≥0} (hT : 0 < T) {α : ℝ} (hα : -1 / 2 < α)
    (j : ℕ) :
    MemLp (fun t : ℝ≥0 ↦ (t : ℝ) ^ α * scaledLegendre (T : ℝ) j (t : ℝ)) 2 (timeMeasure T) := by
  have hT' : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  refine memLp_comp_coe_timeMeasure_of_Ioo T
    (f := fun t : ℝ ↦ t ^ α * scaledLegendre (T : ℝ) j t) ?_
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ t ^ α * scaledLegendre (T : ℝ) j t)
      (volume.restrict (Ioo (0 : ℝ) (T : ℝ))) :=
    ((measurable_id.pow_const α).mul
      (continuous_scaledLegendre (T : ℝ) j).measurable).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have h2α : IntegrableOn (fun t : ℝ ↦ t ^ (2 * α)) (Ioo (0 : ℝ) (T : ℝ)) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hT').mpr (by linarith)
  refine (h2α.const_mul ((2 * (j : ℝ) + 1) / (T : ℝ))).mono' (hmeas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← Real.rpow_natCast,
    ← Real.rpow_mul ht.1.le, Nat.cast_ofNat, mul_comm α 2]
  have habs : (scaledLegendre (T : ℝ) j t) ^ 2 ≤ (2 * (j : ℝ) + 1) / (T : ℝ) := by
    rw [← sq_abs]
    have hle := abs_scaledLegendre_le hT' j (Ioo_subset_Icc_self ht)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hle 2
    rwa [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 * (j : ℝ) + 1) / (T : ℝ))] at hsq
  calc t ^ (2 * α) * (scaledLegendre (T : ℝ) j t) ^ 2
      ≤ t ^ (2 * α) * ((2 * (j : ℝ) + 1) / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left habs (Real.rpow_nonneg ht.1.le _)
    _ = ((2 * (j : ℝ) + 1) / (T : ℝ)) * t ^ (2 * α) := mul_comm _ _

private lemma measurePreserving_sub_left_Ioo' (T : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ T - t)
      (volume.restrict (Ioo 0 T)) (volume.restrict (Ioo 0 T)) := by
  have hpre : (fun t : ℝ ↦ T - t) ⁻¹' Ioo 0 T = Ioo 0 T := by
    ext t
    simp only [mem_preimage, mem_Ioo]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hmp := (Measure.measurePreserving_sub_left volume T).restrict_preimage
    (s := Ioo 0 T) measurableSet_Ioo
  rwa [hpre] at hmp

private lemma ae_timeMeasure_of_ae_Ioo' {T : ℝ≥0} {p : ℝ → Prop}
    (h : ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) (T : ℝ))), p x) :
    ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T), p (t : ℝ) := by
  have h1 : ∀ᵐ x ∂(Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasure T)), p x := by
    rw [map_coe_timeMeasure T, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact h
  exact ae_of_ae_map NNReal.continuous_coe.measurable.aemeasurable h1

private lemma timeInversionCLM_scaledLegendreBasis {T : ℝ≥0} (hT : 0 < T) (k : ℕ) :
    timeInversionCLM T (scaledLegendreBasis T hT k) =
      (-1 : ℝ) ^ k • scaledLegendreBasis T hT k := by
  have hT' : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT
  have hreflect_Ioo :
      (fun x : ℝ ↦ scaledLegendreBasis T hT k ((T : ℝ) - x).toNNReal) =ᵐ[
        volume.restrict (Ioo (0 : ℝ) (T : ℝ))]
        fun x ↦ scaledLegendre (T : ℝ) k ((T : ℝ) - x) :=
    (measurePreserving_sub_left_Ioo' (T : ℝ)).quasiMeasurePreserving.ae
      (scaledLegendreBasis_apply_ae_Ioo T hT k)
  have hreflect_tm : ∀ᵐ (t : ℝ≥0) ∂(timeMeasure T),
      scaledLegendreBasis T hT k ((T : ℝ) - (t : ℝ)).toNNReal =
        scaledLegendre (T : ℝ) k ((T : ℝ) - (t : ℝ)) :=
    ae_timeMeasure_of_ae_Ioo' hreflect_Ioo
  refine Lp.ext ?_
  filter_upwards [timeInversionCLM_coeFn_ae T (scaledLegendreBasis T hT k),
    Lp.coeFn_smul ((-1 : ℝ) ^ k) (scaledLegendreBasis T hT k),
    scaledLegendreBasis_apply_ae T hT k, hreflect_tm] with t ht_inv ht_smul ht_leg ht_ref
  rw [ht_inv, timeInversionOp_apply, ht_ref, ht_smul, Pi.smul_apply, smul_eq_mul, ht_leg]
  have href := scaledLegendre_reflect hT'.ne' k ((T : ℝ) - (t : ℝ))
  rwa [sub_sub_cancel] at href

private lemma gamma_add_nat_add_one {β : ℝ} (hβ : 0 < β) (k : ℕ) :
    Real.Gamma (β + (k : ℝ) + 1) =
      Real.Gamma (β + 1) * (ascPochhammer ℝ k).eval (β + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one,
      show β + ((k : ℝ) + 1) + 1 = (β + (k : ℝ) + 1) + 1 by ring,
      Real.Gamma_add_one (by positivity), ih, ascPochhammer_succ_eval]
    ring

private lemma riemannLiouvilleIntegral_finsetSum {ι : Type*} {β a t : ℝ} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ k ∈ s, RiemannLiouvilleIntegrable β a (f k) t) :
    riemannLiouvilleIntegral β a (fun τ ↦ ∑ k ∈ s, f k τ) t =
      ∑ k ∈ s, riemannLiouvilleIntegral β a (f k) t := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact riemannLiouvilleIntegral_zero β a t
  | @insert k s hks ih =>
    have hsum_eq : (fun τ ↦ ∑ m ∈ insert k s, f m τ) =
        f k + fun τ ↦ ∑ m ∈ s, f m τ := by
      ext τ
      simp only [Finset.sum_insert hks, Pi.add_apply]
    have hfk : RiemannLiouvilleIntegrable β a (f k) t := hf k (Finset.mem_insert_self k s)
    have hfs : ∀ m ∈ s, RiemannLiouvilleIntegrable β a (f m) t :=
      fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    have hsum_int : RiemannLiouvilleIntegrable β a (fun τ ↦ ∑ m ∈ s, f m τ) t := by
      clear ih hsum_eq hfk hks hf
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        exact riemannLiouvilleIntegrable_zero β a t
      | @insert m s' hms' ihs =>
        have h1 : (fun τ ↦ ∑ r ∈ insert m s', f r τ) =
            f m + fun τ ↦ ∑ r ∈ s', f r τ := by
          ext τ
          simp only [Finset.sum_insert hms', Pi.add_apply]
        rw [h1]
        exact (hfs m (Finset.mem_insert_self m s')).add
          (ihs fun r hr ↦ hfs r (Finset.mem_insert_of_mem hr))
    rw [hsum_eq, riemannLiouvilleIntegral_add hfk hsum_int, Finset.sum_insert hks, ih hfs]

end Helpers

/-! ### Proposition 1 and Remark 3: Multiplication operator spectral characteristic $A^\alpha$ -/

section Proposition1AndRemark3

/-- **Proposition 1** (`propSpAOperAlphaExplicit`, `eqSpAOperAlphaExplicit`): explicit column
expansion of the spectral characteristic $A^\alpha$ of $\mathcal{A}_{f_\alpha}$ relative to the
Legendre polynomials on $[0, T]$ for $T > 0$ and $\alpha > -1$:
$$A_{ij}^\alpha = \sqrt{\frac{2j + 1}{T}} \sum_{k=0}^j \frac{l_{jk}}{T^k} F_i^{\alpha + k}.$$ -/
theorem mulPowerSpectralChar_eq_sum {T α : ℝ} (hT : 0 < T) (hα : -1 < α) (i j : ℕ) :
    mulPowerSpectralChar T α i j =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (j + 1),
          (legendreCoeffL j k / T ^ k) * powerSpectralChar T (α + (k : ℝ)) i := by
  rw [mulPowerSpectralChar_def]
  have hcongr :
      ∫ t in Ioo 0 T, scaledLegendre T i t * (t ^ α * scaledLegendre T j t) =
        ∫ t in Ioo 0 T,
          Real.sqrt ((2 * (j : ℝ) + 1) / T) *
            ∑ k ∈ Finset.range (j + 1),
              (legendreCoeffL j k / T ^ k) * (t ^ (α + (k : ℝ)) * scaledLegendre T i t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [scaledLegendre_eq_sum hT j t]
    have hmul :
        scaledLegendre T i t *
            (t ^ α *
              (Real.sqrt ((2 * (j : ℝ) + 1) / T) *
                ∑ k ∈ Finset.range (j + 1), legendreCoeffL j k * (t ^ k / T ^ k))) =
          Real.sqrt ((2 * (j : ℝ) + 1) / T) *
            ((scaledLegendre T i t * t ^ α) *
              ∑ k ∈ Finset.range (j + 1), legendreCoeffL j k * (t ^ k / T ^ k)) := by ring
    rw [hmul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.rpow_add ht.1, Real.rpow_natCast]
    ring
  rw [hcongr, integral_const_mul]
  congr 1
  have hint : ∀ k ∈ Finset.range (j + 1),
      IntegrableOn
        (fun t : ℝ ↦ (legendreCoeffL j k / T ^ k) * (t ^ (α + (k : ℝ)) * scaledLegendre T i t))
        (Ioo 0 T) := fun k _ ↦
    (integrableOn_Ioo_rpow_mul_scaledLegendre' hT
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) i).const_mul _
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, powerSpectralChar_def]

/-- Identification of `mulPowerSpectralChar` with the operator spectral characteristic
`clmSpectralChar (scaledLegendreBasis T hT) (mulPowerCLM T α hα)` for $\alpha \ge 0$. -/
theorem mulPowerSpectralChar_eq_clmSpectralChar {T : ℝ≥0} (hT : 0 < T) {α : ℝ} (hα : 0 ≤ α)
    (i j : ℕ) :
    mulPowerSpectralChar (T : ℝ) α i j =
      clmSpectralChar (scaledLegendreBasis T hT) (mulPowerCLM T α hα) i j := by
  rw [clmSpectralChar_def, L2.inner_def]
  have hcongr :
      ∫ t, ⟪scaledLegendreBasis T hT i t,
          mulPowerCLM T α hα (scaledLegendreBasis T hT j) t⟫_ℝ ∂(timeMeasure T) =
        ∫ t, scaledLegendre (T : ℝ) i (t : ℝ) *
          ((t : ℝ) ^ α * scaledLegendre (T : ℝ) j (t : ℝ)) ∂(timeMeasure T) := by
    refine integral_congr_ae ?_
    filter_upwards [scaledLegendreBasis_apply_ae T hT i,
      mulPowerCLM_coeFn_ae T hα (scaledLegendreBasis T hT j),
      scaledLegendreBasis_apply_ae T hT j] with t hi hmul hj
    rw [hi, hmul, hj, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hcongr,
    integral_timeMeasure_eq_Ioo T
      (fun t : ℝ ↦ scaledLegendre (T : ℝ) i t * (t ^ α * scaledLegendre (T : ℝ) j t)),
    mulPowerSpectralChar_def]

/-- **Remark 3** (`remSpAOper1`): symmetry $A_{ij}^\alpha = A_{ji}^\alpha$ of the Legendre-basis
spectral characteristic of $\mathcal{A}_{f_\alpha}$. -/
theorem mulPowerSpectralChar_symm (T α : ℝ) (i j : ℕ) :
    mulPowerSpectralChar T α i j = mulPowerSpectralChar T α j i := by
  rw [mulPowerSpectralChar_def, mulPowerSpectralChar_def]
  exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring

/-- **Remark 3** (`remSpAOper1`): row expansion of $A^\alpha$:
$$A_{ij}^\alpha = \sqrt{\frac{2i + 1}{T}} \sum_{k=0}^i \frac{l_{ik}}{T^k} F_j^{\alpha + k}.$$ -/
theorem mulPowerSpectralChar_row_eq_sum {T α : ℝ} (hT : 0 < T) (hα : -1 < α) (i j : ℕ) :
    mulPowerSpectralChar T α i j =
      Real.sqrt ((2 * (i : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (i + 1),
          (legendreCoeffL i k / T ^ k) * powerSpectralChar T (α + (k : ℝ)) j := by
  rw [mulPowerSpectralChar_symm, mulPowerSpectralChar_eq_sum hT hα j i]

end Proposition1AndRemark3

/-! ### Proposition 2: Time-inversion operator spectral characteristic $M$ -/

section Proposition2

/-- **Proposition 2** (`propSpMOper`, `eqSpMOper`): the Legendre-basis spectral characteristic of
the time-inversion operator $\mathcal{M}$ is the diagonal sign matrix
$M_{ij} = (-1)^j \delta_{ij}$. -/
theorem inversionSpectralChar_eq_kronecker {T : ℝ} (hT : 0 < T) (i j : ℕ) :
    inversionSpectralChar T i j = if i = j then (-1 : ℝ) ^ j else 0 := by
  rw [inversionSpectralChar_def]
  have hcongr :
      ∫ t in Ioo 0 T, scaledLegendre T i t * scaledLegendre T j (T - t) =
        ∫ t in Ioo 0 T, (-1 : ℝ) ^ j * (scaledLegendre T i t * scaledLegendre T j t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    have href := scaledLegendre_reflect hT.ne' j (T - t)
    rw [sub_sub_cancel] at href
    rw [href]
    ring
  rw [hcongr, integral_const_mul, integral_scaledLegendre_mul hT i j]
  split_ifs <;> ring

/-- Identification of `inversionSpectralChar` with the operator spectral characteristic
`clmSpectralChar (scaledLegendreBasis T hT) (timeInversionCLM T)`. -/
theorem inversionSpectralChar_eq_clmSpectralChar {T : ℝ≥0} (hT : 0 < T) (i j : ℕ) :
    inversionSpectralChar (T : ℝ) i j =
      clmSpectralChar (scaledLegendreBasis T hT) (timeInversionCLM T) i j := by
  rw [inversionSpectralChar_eq_kronecker (NNReal.coe_pos.mpr hT) i j, clmSpectralChar_def,
    timeInversionCLM_scaledLegendreBasis hT j, inner_smul_right,
    orthonormal_iff_ite.mp (scaledLegendreBasis T hT).orthonormal]
  split_ifs <;> ring

end Proposition2

/-! ### Proposition 3: Left-sided fractional integration operator spectral characteristic
$P^{-\beta}$ -/

section Proposition3

/-- Explicit polynomial expansion of $(\mathcal{J}_{0+}^\beta \hat P(j, \cdot))(t)$ for $t > 0$,
$T > 0$, and $\beta > 0$. -/
theorem riemannLiouvilleIntegral_scaledLegendre {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (j : ℕ)
    {t : ℝ} (ht : 0 < t) :
    riemannLiouvilleIntegral β 0 (scaledLegendre T j) t =
      Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (j + 1),
          (legendreCoeffL j k / T ^ k) *
            ((k.factorial : ℝ) / Real.Gamma (β + (k : ℝ) + 1)) * t ^ (β + (k : ℝ)) := by
  have hcongr : EqOn (scaledLegendre T j)
      (Real.sqrt ((2 * (j : ℝ) + 1) / T) •
        fun τ : ℝ ↦ ∑ k ∈ Finset.range (j + 1),
          (legendreCoeffL j k / T ^ k) * powerFun (k : ℝ) τ)
      (Ioo 0 t) := fun τ hτ ↦ by
    rw [scaledLegendre_eq_sum hT j τ, Pi.smul_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [powerFun_apply, Real.rpow_natCast]
    ring
  rw [riemannLiouvilleIntegral_congr hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  congr 1
  have hint : ∀ k ∈ Finset.range (j + 1),
      RiemannLiouvilleIntegrable β 0
        (fun τ : ℝ ↦ (legendreCoeffL j k / T ^ k) * powerFun (k : ℝ) τ) t := fun k _ ↦ by
    have hcont : ContinuousOn
        (fun τ : ℝ ↦ (legendreCoeffL j k / T ^ k) * powerFun (k : ℝ) τ) (Icc 0 t) := by
      have heq : (fun τ : ℝ ↦ (legendreCoeffL j k / T ^ k) * powerFun (k : ℝ) τ) =
          fun τ ↦ (legendreCoeffL j k / T ^ k) * τ ^ k := by
        ext τ
        rw [powerFun_apply, Real.rpow_natCast]
      rw [heq]
      fun_prop
    exact hcont.riemannLiouvilleIntegrable hβ
  rw [riemannLiouvilleIntegral_finsetSum (Finset.range (j + 1)) _ hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul : (fun τ : ℝ ↦ (legendreCoeffL j k / T ^ k) * powerFun (k : ℝ) τ) =
      (legendreCoeffL j k / T ^ k) • powerFun (k : ℝ) := rfl
  rw [hsmul, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_powerFun hβ (by linarith [Nat.cast_nonneg (α := ℝ) k]) ht,
    Real.Gamma_nat_eq_factorial, add_comm (k : ℝ) β]
  ring

/-- **Proposition 3** (`propSpOperIFracLExplicit`, `eqSpOperIFracLExplicit`): explicit column
expansion of the spectral characteristic $P^{-\beta}$ of $\mathcal{J}_{0+}^\beta$ relative to the
Legendre polynomials on $[0, T]$ for $T > 0$ and $\beta > 0$:
$$P_{ij}^{-\beta} = \frac{1}{\Gamma(\beta + 1)} \sqrt{\frac{2j + 1}{T}} \sum_{k=0}^j
\frac{l_{jk}\,k!}{T^k (\beta + 1)^{\overline{k}}}\,F_i^{\beta + k}.$$ -/
theorem fracIntLeftSpectralChar_eq_sum {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntLeftSpectralChar T β i j =
      (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (j : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (j + 1),
          (legendreCoeffL j k * (k.factorial : ℝ) /
            (T ^ k * (ascPochhammer ℝ k).eval (β + 1))) *
            powerSpectralChar T (β + (k : ℝ)) i := by
  rw [fracIntLeftSpectralChar_def]
  have hcongr :
      ∫ t in Ioo 0 T,
          scaledLegendre T i t * riemannLiouvilleIntegral β 0 (scaledLegendre T j) t =
        ∫ t in Ioo 0 T,
          Real.sqrt ((2 * (j : ℝ) + 1) / T) *
            ∑ k ∈ Finset.range (j + 1),
              ((legendreCoeffL j k / T ^ k) *
                ((k.factorial : ℝ) / Real.Gamma (β + (k : ℝ) + 1))) *
                (t ^ (β + (k : ℝ)) * scaledLegendre T i t) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    rw [riemannLiouvilleIntegral_scaledLegendre hT hβ j ht.1, mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hcongr, integral_const_mul]
  have hint : ∀ k ∈ Finset.range (j + 1),
      IntegrableOn
        (fun t : ℝ ↦
          ((legendreCoeffL j k / T ^ k) *
            ((k.factorial : ℝ) / Real.Gamma (β + (k : ℝ) + 1))) *
            (t ^ (β + (k : ℝ)) * scaledLegendre T i t))
        (Ioo 0 T) := fun k _ ↦
    (integrableOn_Ioo_rpow_mul_scaledLegendre' hT
      (by linarith [Nat.cast_nonneg (α := ℝ) k]) i).const_mul _
  rw [integral_finsetSum _ hint, mul_assoc, mul_comm (1 / Real.Gamma (β + 1)), mul_assoc]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, ← powerSpectralChar_def, gamma_add_nat_add_one hβ k]
  have hG : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hTk : T ^ k ≠ 0 := pow_ne_zero k hT.ne'
  have hpoch : (ascPochhammer ℝ k).eval (β + 1) ≠ 0 :=
    (ascPochhammer_pos k (β + 1) (by linarith)).ne'
  field_simp [hG, hTk, hpoch]

/-- Identification of `fracIntLeftSpectralChar` with `clmSpectralChar` of `fracIntLeftCLM`. -/
theorem fracIntLeftSpectralChar_eq_clmSpectralChar {T : ℝ≥0} (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (i j : ℕ) :
    fracIntLeftSpectralChar (T : ℝ) β i j =
      clmSpectralChar (scaledLegendreBasis T hT) (fracIntLeftCLM T β hβ) i j := by
  rw [← basisFracIntLeftChar_scaledLegendreBasis T hT β i j,
    basisFracIntLeftChar_eq_clmSpectralChar]

/-- Identification of `fracIntRightSpectralChar` with `clmSpectralChar` of `fracIntRightCLM`. -/
theorem fracIntRightSpectralChar_eq_clmSpectralChar {T : ℝ≥0} (hT : 0 < T) {β : ℝ} (hβ : 0 < β)
    (i j : ℕ) :
    fracIntRightSpectralChar (T : ℝ) β i j =
      clmSpectralChar (scaledLegendreBasis T hT) (fracIntRightCLM T β hβ) i j := by
  rw [← basisFracIntRightChar_scaledLegendreBasis T hT β i j,
    basisFracIntRightChar_eq_clmSpectralChar]

end Proposition3

/-! ### Remark 4: Mutual-inverse multiplication spectral characteristics $A^\alpha A^{-\alpha} = I$
-/

section Remark4

/-- Pointwise cancellation $(\mathcal{A}_{f_\alpha} \circ \mathcal{A}_{f_{-\alpha}} \varphi)(t)
= \varphi(t)$ for $t > 0$. -/
theorem mulPowerOp_neg_cancel {α t : ℝ} (ht : 0 < t) (φ : ℝ → ℝ) :
    mulPowerOp α (mulPowerOp (-α) φ) t = φ t := by
  simp only [mulPowerOp_apply, ← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero,
    one_mul]

/-- **Remark 4** (`remSpAOper2`, `HasSum` form): for $\alpha \in (-1/2, 1/2)$ and $T > 0$,
the spectral characteristics $A^\alpha$ and $A^{-\alpha}$ are mutually inverse infinite matrices:
$$\sum_{r=0}^\infty A_{ir}^\alpha A_{rj}^{-\alpha} = \delta_{ij}.$$ -/
theorem hasSum_mulPowerSpectralChar_mul_neg {T α : ℝ} (hT : 0 < T) (hα1 : -1 / 2 < α)
    (hα2 : α < 1 / 2) (i j : ℕ) :
    HasSum (fun r ↦ mulPowerSpectralChar T α i r * mulPowerSpectralChar T (-α) r j)
      (if i = j then 1 else 0) := by
  let T₀ : ℝ≥0 := ⟨T, hT.le⟩
  have hT₀ : 0 < T₀ := NNReal.coe_pos.mp hT
  let b := scaledLegendreBasis T₀ hT₀
  have hu := mulPower_scaledLegendre_memLp hT₀ hα1 i
  have hv := mulPower_scaledLegendre_memLp hT₀ (by linarith : -1 / 2 < -α) j
  let u := hu.toLp (fun t : ℝ≥0 ↦ (t : ℝ) ^ α * scaledLegendre (T₀ : ℝ) i (t : ℝ))
  let v := hv.toLp (fun t : ℝ≥0 ↦ (t : ℝ) ^ (-α) * scaledLegendre (T₀ : ℝ) j (t : ℝ))
  have hparseval := b.hasSum_inner_mul_inner u v
  have huv : ⟪u, v⟫_ℝ = if i = j then 1 else 0 := by
    dsimp only [u, v]
    rw [inner_toLp_timeMeasure T₀
      (f := fun t : ℝ ↦ t ^ α * scaledLegendre (T₀ : ℝ) i t)
      (g := fun t : ℝ ↦ t ^ (-α) * scaledLegendre (T₀ : ℝ) j t) hu hv]
    have hcongr :
        ∫ t in Ioo (0 : ℝ) (T₀ : ℝ),
            (t ^ α * scaledLegendre (T₀ : ℝ) i t) *
              (t ^ (-α) * scaledLegendre (T₀ : ℝ) j t) =
          ∫ t in Ioo (0 : ℝ) T, scaledLegendre T i t * scaledLegendre T j t := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      calc (t ^ α * scaledLegendre T i t) * (t ^ (-α) * scaledLegendre T j t)
          = (t ^ α * t ^ (-α)) * (scaledLegendre T i t * scaledLegendre T j t) := by ring
        _ = t ^ (α + -α) * (scaledLegendre T i t * scaledLegendre T j t) := by
            rw [← Real.rpow_add ht.1]
        _ = scaledLegendre T i t * scaledLegendre T j t := by
            rw [add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hcongr, integral_scaledLegendre_mul hT i j]
  rw [huv] at hparseval
  refine hparseval.congr_fun fun r ↦ ?_
  have h1 : ⟪u, b r⟫_ℝ = mulPowerSpectralChar T α i r := by
    dsimp only [b, u]
    rw [scaledLegendreBasis_apply_toLp,
      inner_toLp_timeMeasure T₀ (f := fun t : ℝ ↦ t ^ α * scaledLegendre (T₀ : ℝ) i t)
        (g := scaledLegendre (T₀ : ℝ) r) hu (scaledLegendre_memLp T₀ r),
      mulPowerSpectralChar_def]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by
      change (_ ^ α * scaledLegendre T i _) * scaledLegendre T r _ = _
      ring
  have h2 : ⟪b r, v⟫_ℝ = mulPowerSpectralChar T (-α) r j := by
    dsimp only [b, v]
    rw [scaledLegendreBasis_apply_toLp,
      inner_toLp_timeMeasure T₀ (f := scaledLegendre (T₀ : ℝ) r)
        (g := fun t : ℝ ↦ t ^ (-α) * scaledLegendre (T₀ : ℝ) j t) (scaledLegendre_memLp T₀ r) hv,
      mulPowerSpectralChar_def]
    rfl
  rw [h1, h2]

/-- **Remark 4** (`remSpAOper2`, `tsum` form): for $\alpha \in (-1/2, 1/2)$ and $T > 0$,
$\sum_{r=0}^\infty A_{ir}^\alpha A_{rj}^{-\alpha} = \delta_{ij}$. -/
theorem tsum_mulPowerSpectralChar_mul_neg {T α : ℝ} (hT : 0 < T) (hα1 : -1 / 2 < α)
    (hα2 : α < 1 / 2) (i j : ℕ) :
    (∑' r, mulPowerSpectralChar T α i r * mulPowerSpectralChar T (-α) r j) =
      if i = j then 1 else 0 :=
  (hasSum_mulPowerSpectralChar_mul_neg hT hα1 hα2 i j).tsum_eq

/-- **Remark 4** Hurst specialization: $A^{1/2 - H} A^{H - 1/2} = I$ for $H \in (0, 1)$. -/
theorem tsum_mulPowerSpectralChar_hurst_left {T H : ℝ} (hT : 0 < T) (hH0 : 0 < H) (hH1 : H < 1)
    (i j : ℕ) :
    (∑' r, mulPowerSpectralChar T (1 / 2 - H) i r * mulPowerSpectralChar T (H - 1 / 2) r j) =
      if i = j then 1 else 0 := by
  simpa only [show -(1 / 2 - H) = H - 1 / 2 by ring] using
    tsum_mulPowerSpectralChar_mul_neg hT (by linarith : -1 / 2 < 1 / 2 - H)
      (by linarith : 1 / 2 - H < 1 / 2) i j

/-- **Remark 4** Hurst specialization: $A^{H - 1/2} A^{1/2 - H} = I$ for $H \in (0, 1)$. -/
theorem tsum_mulPowerSpectralChar_hurst_right {T H : ℝ} (hT : 0 < T) (hH0 : 0 < H) (hH1 : H < 1)
    (i j : ℕ) :
    (∑' r, mulPowerSpectralChar T (H - 1 / 2) i r * mulPowerSpectralChar T (1 / 2 - H) r j) =
      if i = j then 1 else 0 := by
  simpa only [show -(H - 1 / 2) = 1 / 2 - H by ring] using
    tsum_mulPowerSpectralChar_mul_neg hT (by linarith : -1 / 2 < H - 1 / 2)
      (by linarith : H - 1 / 2 < 1 / 2) i j

end Remark4

/-! ### Proposition 4 (Legendre), Remark 5, and row-expansion erratum counterexample -/

section Proposition4AndRemark5

/-- **Proposition 4** (Legendre specialization, `propSpOperIFracRExplicit`):
$D_{ij}^{-\beta} = P_{ji}^{-\beta}$ for $T > 0$ and $\beta > 0$. -/
theorem fracIntRightSpectralChar_eq_transpose {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntRightSpectralChar T β i j = fracIntLeftSpectralChar T β j i := by
  let T₀ : ℝ≥0 := ⟨T, hT.le⟩
  have hT₀ : 0 < T₀ := NNReal.coe_pos.mp hT
  have h := prop_fracIntRight_eq_transpose (scaledLegendreBasis T₀ hT₀) hβ i j
  rwa [basisFracIntRightChar_scaledLegendreBasis, basisFracIntLeftChar_scaledLegendreBasis] at h

/-- Left-sided Riemann–Liouville integral kernel
$k_{0+}(t, \tau) = \frac{\mathbf{1}_{\{\tau < t\}}}{\Gamma(\beta)(t - \tau)^{1 - \beta}}$
(Remark 5, `\label{propSpOperIFrac}`). -/
def rlKernelLeft (β t τ : ℝ) : ℝ :=
  if τ < t then (t - τ) ^ (β - 1) / Real.Gamma β else 0

/-- Definitional unfolding of `rlKernelLeft`. -/
lemma rlKernelLeft_def (β t τ : ℝ) :
    rlKernelLeft β t τ = if τ < t then (t - τ) ^ (β - 1) / Real.Gamma β else 0 := by
  rfl

/-- Right-sided Riemann–Liouville integral kernel
$k_{T-}(t, \tau) = \frac{\mathbf{1}_{\{t < \tau\}}}{\Gamma(\beta)(\tau - t)^{1 - \beta}}$
(Remark 5, `\label{propSpOperIFrac}`). -/
def rlKernelRight (β t τ : ℝ) : ℝ :=
  if t < τ then (τ - t) ^ (β - 1) / Real.Gamma β else 0

/-- Definitional unfolding of `rlKernelRight`. -/
lemma rlKernelRight_def (β t τ : ℝ) :
    rlKernelRight β t τ = if t < τ then (τ - t) ^ (β - 1) / Real.Gamma β else 0 := by
  rfl

/-- **Remark 5** (`propSpOperIFrac`): kernel transpose identity $k_{0+}(t, \tau) = k_{T-}(\tau, t)$.
-/
theorem rlKernelLeft_eq_rlKernelRight_swap (β t τ : ℝ) :
    rlKernelLeft β t τ = rlKernelRight β τ t := by
  rw [rlKernelLeft_def, rlKernelRight_def]

/-- **Remark 5** (corrected row expansion for $D^{-\beta}$):
$$D_{ij}^{-\beta} = \frac{1}{\Gamma(\beta + 1)} \sqrt{\frac{2i + 1}{T}} \sum_{k=0}^i
\frac{l_{ik}\,k!}{T^k (\beta + 1)^{\overline{k}}}\,F_j^{\beta + k}.$$ -/
theorem fracIntRightSpectralChar_row_eq_sum {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntRightSpectralChar T β i j =
      (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (i : ℝ) + 1) / T) *
        ∑ k ∈ Finset.range (i + 1),
          (legendreCoeffL i k * (k.factorial : ℝ) /
            (T ^ k * (ascPochhammer ℝ k).eval (β + 1))) *
            powerSpectralChar T (β + (k : ℝ)) j := by
  rw [fracIntRightSpectralChar_eq_transpose hT hβ i j, fracIntLeftSpectralChar_eq_sum hT hβ j i]

/-- **Source erratum witness for Section 6, Remark 5 (`\label{propSpOperIFrac}`)**: the printed
row formula for $D_{i*}^{-\beta}$ has $l_{jk}$ instead of $l_{ik}$. At $T = 1$, $\beta = 1$,
$i = 0$, $j = 1$ (where $k = 0 \le i \le j$), the true value is $D_{0,1}^{-1} = \sqrt{3}/6$
whereas the printed formula yields $-\sqrt{3}/6$. -/
theorem fracIntRightSpectralChar_row_printed_false :
    ¬ ∀ (T β : ℝ), 0 < T → 0 < β → ∀ i j : ℕ,
      fracIntRightSpectralChar T β i j =
        (1 / Real.Gamma (β + 1)) * Real.sqrt ((2 * (i : ℝ) + 1) / T) *
          ∑ k ∈ Finset.range (i + 1),
            (legendreCoeffL j k * (k.factorial : ℝ) /
              (T ^ k * (ascPochhammer ℝ k).eval (β + 1))) *
              powerSpectralChar T (β + (k : ℝ)) j := by
  intro h
  have hbad := h 1 1 one_pos one_pos 0 1
  have hgood := fracIntRightSpectralChar_row_eq_sum (T := 1) (β := 1) one_pos one_pos 0 1
  have heq := hgood.symm.trans hbad
  have hl0 : legendreCoeffL 0 0 = 1 := legendreCoeffL_zero 0
  have hl1 : legendreCoeffL 1 0 = -1 := by simp [legendreCoeffL_def]
  have hG2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [show (1 + 1 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num
  have hF : powerSpectralChar 1 (1 + 0) 1 = Real.sqrt 3 / 6 := by
    rw [add_zero, powerSpectralChar_one_exp one_pos 1]
    norm_num
  simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add, div_one,
    Real.sqrt_one, mul_one, pow_zero, Nat.factorial_zero, Nat.cast_one, ascPochhammer_zero,
    Polynomial.eval_one, hG2, hl0, hl1, hF] at heq
  have hpos : (0 : ℝ) < Real.sqrt 3 / 6 := div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

end Proposition4AndRemark5

/-! ### Proposition 5 and Remark 6: Symmetry decomposition and inversion conjugation -/

section Proposition5AndRemark6

/-- **Proposition 5** (sign relation): $P_{ij}^{-\beta} = (-1)^{i + j} D_{ij}^{-\beta}$ for
$T > 0$ and $\beta > 0$. -/
theorem fracIntLeftSpectralChar_eq_sign_right {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntLeftSpectralChar T β i j = (-1 : ℝ) ^ (i + j) * fracIntRightSpectralChar T β i j := by
  let T₀ : ℝ≥0 := ⟨T, hT.le⟩
  have hT₀ : 0 < T₀ := NNReal.coe_pos.mp hT
  have hR :
      fracIntRightSpectralChar (T₀ : ℝ) β i j =
        (-1 : ℝ) ^ (i + j) * fracIntLeftSpectralChar (T₀ : ℝ) β i j := by
    rw [fracIntRightSpectralChar_eq_clmSpectralChar hT₀ hβ i j,
      fracIntLeftSpectralChar_eq_clmSpectralChar hT₀ hβ i j, clmSpectralChar_def,
      clmSpectralChar_def, fracIntRightCLM_eq_conj, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← timeInversionCLM_isSymmetric,
      timeInversionCLM_scaledLegendreBasis hT₀ i, timeInversionCLM_scaledLegendreBasis hT₀ j,
      map_smul, inner_smul_left, inner_smul_right, conj_trivial, pow_add]
    ring
  have hsq : (-1 : ℝ) ^ (i + j) * (-1 : ℝ) ^ (i + j) = 1 := by
    rw [← mul_pow]
    norm_num
  change fracIntLeftSpectralChar (T₀ : ℝ) β i j =
    (-1 : ℝ) ^ (i + j) * fracIntRightSpectralChar (T₀ : ℝ) β i j
  rw [hR, ← mul_assoc, hsq, one_mul]

/-- **Proposition 5** (index-swap parity): $P_{ij}^{-\beta} = (-1)^{i + j} P_{ji}^{-\beta}$. -/
theorem fracIntLeftSpectralChar_swap {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntLeftSpectralChar T β i j = (-1 : ℝ) ^ (i + j) * fracIntLeftSpectralChar T β j i := by
  rw [fracIntLeftSpectralChar_eq_sign_right hT hβ i j,
    fracIntRightSpectralChar_eq_transpose hT hβ i j]

/-- **Proposition 5** (`eqSpOperIFracLR`): $P^{-\beta} = P_s^{-\beta} + P_a^{-\beta}$. -/
theorem fracIntLeftSpectralChar_eq_symm_add_skew (T β : ℝ) (i j : ℕ) :
    fracIntLeftSpectralChar T β i j =
      fracIntSymmSpectralChar T β i j + fracIntSkewSpectralChar T β i j := by
  rw [fracIntSymmSpectralChar_def, fracIntSkewSpectralChar_def]
  ring

/-- **Proposition 5** (`eqSpOperIFracLR`): $D^{-\beta} = P_s^{-\beta} - P_a^{-\beta}$. -/
theorem fracIntRightSpectralChar_eq_symm_sub_skew {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntRightSpectralChar T β i j =
      fracIntSymmSpectralChar T β i j - fracIntSkewSpectralChar T β i j := by
  rw [fracIntRightSpectralChar_eq_transpose hT hβ i j, fracIntSymmSpectralChar_def,
    fracIntSkewSpectralChar_def]
  ring

/-- Symmetry of $P_s^{-\beta}$: $(P_s^{-\beta})_{ij} = (P_s^{-\beta})_{ji}$. -/
theorem fracIntSymmSpectralChar_symm (T β : ℝ) (i j : ℕ) :
    fracIntSymmSpectralChar T β i j = fracIntSymmSpectralChar T β j i := by
  rw [fracIntSymmSpectralChar_def, fracIntSymmSpectralChar_def]
  ring

/-- Skew-symmetry of $P_a^{-\beta}$: $(P_a^{-\beta})_{ij} = -(P_a^{-\beta})_{ji}$. -/
theorem fracIntSkewSpectralChar_skew (T β : ℝ) (i j : ℕ) :
    fracIntSkewSpectralChar T β i j = -fracIntSkewSpectralChar T β j i := by
  rw [fracIntSkewSpectralChar_def, fracIntSkewSpectralChar_def]
  ring

/-- **Proposition 5** (`propSpOperIFracLR`): $(P_s^{-\beta})_{ij} = P_{ij}^{-\beta}$ for even
$i + j$ and $0$ for odd $i + j$. -/
theorem fracIntSymmSpectralChar_eq_ite {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntSymmSpectralChar T β i j =
      if Even (i + j) then fracIntLeftSpectralChar T β i j else 0 := by
  rw [fracIntSymmSpectralChar_def]
  have h := fracIntLeftSpectralChar_swap hT hβ j i
  rw [add_comm] at h
  split_ifs with he
  · rw [he.neg_one_pow, one_mul] at h
    linarith
  · have ho : Odd (i + j) := Nat.not_even_iff_odd.mp he
    rw [ho.neg_one_pow, neg_one_mul] at h
    linarith

/-- **Proposition 5** (`propSpOperIFracLR`): $(P_a^{-\beta})_{ij} = 0$ for even $i + j$ and
$P_{ij}^{-\beta}$ for odd $i + j$. -/
theorem fracIntSkewSpectralChar_eq_ite {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntSkewSpectralChar T β i j =
      if Even (i + j) then 0 else fracIntLeftSpectralChar T β i j := by
  rw [fracIntSkewSpectralChar_def]
  have h := fracIntLeftSpectralChar_swap hT hβ j i
  rw [add_comm] at h
  split_ifs with he
  · rw [he.neg_one_pow, one_mul] at h
    linarith
  · have ho : Odd (i + j) := Nat.not_even_iff_odd.mp he
    rw [ho.neg_one_pow, neg_one_mul] at h
    linarith

/-- **Remark 6**: matrix conjugation $P^{-\beta} = M D^{-\beta} M$ in the Legendre basis. -/
theorem fracIntLeftSpectralChar_eq_inversion_conj {T β : ℝ} (hT : 0 < T) (hβ : 0 < β) (i j : ℕ) :
    fracIntLeftSpectralChar T β i j =
      ∑' r, ∑' s,
        inversionSpectralChar T i r * fracIntRightSpectralChar T β r s *
          inversionSpectralChar T s j := by
  simp_rw [inversionSpectralChar_eq_kronecker hT]
  rw [tsum_eq_single i]
  · rw [tsum_eq_single j]
    · simp only [↓reduceIte]
      rw [fracIntLeftSpectralChar_eq_sign_right hT hβ i j, pow_add]
      ring
    · intro s hs
      simp [hs]
  · intro r hr
    have hne : i ≠ r := hr.symm
    simp [hne]

/-- **Remark 6**: matrix conjugation $P^{-\beta} = M (P^{-\beta})^\top M$ in the Legendre basis. -/
theorem fracIntLeftSpectralChar_eq_inversion_conj_transpose {T β : ℝ} (hT : 0 < T) (hβ : 0 < β)
    (i j : ℕ) :
    fracIntLeftSpectralChar T β i j =
      ∑' r, ∑' s,
        inversionSpectralChar T i r * fracIntLeftSpectralChar T β s r *
          inversionSpectralChar T s j := by
  rw [fracIntLeftSpectralChar_eq_inversion_conj hT hβ i j]
  simp_rw [fracIntRightSpectralChar_eq_transpose hT hβ]

/-- **Remark 6** (general-basis operator identity):
$\mathbb{S}[\mathcal{J}_{0+}^\beta] = \mathbb{S}[\mathcal{M}]\,\mathbb{S}[\mathcal{J}_{T-}^\beta]\,
\mathbb{S}[\mathcal{M}]$ for any orthonormal basis `q` of `Lp ℝ 2 (timeMeasure T)`. -/
theorem clmSpectralChar_fracIntLeft_eq_conj {T : ℝ≥0}
    (q : HilbertBasis ℕ ℝ (Lp ℝ 2 (timeMeasure T))) {β : ℝ} (hβ : 0 < β) (i j : ℕ) :
    clmSpectralChar q (fracIntLeftCLM T β hβ) i j =
      ∑' r, clmSpectralChar q (timeInversionCLM T) i r *
        ∑' s, clmSpectralChar q (fracIntRightCLM T β hβ) r s *
          clmSpectralChar q (timeInversionCLM T) s j := by
  have hop : fracIntLeftCLM T β hβ =
      (timeInversionCLM T).comp ((fracIntRightCLM T β hβ).comp (timeInversionCLM T)) :=
    ContinuousLinearMap.ext fun φ ↦ by
      simp only [ContinuousLinearMap.comp_apply, fracIntRightCLM_eq_conj,
        timeInversionCLM_involutive]
  rw [hop, clmSpectralChar_comp_eq_tsum]
  refine tsum_congr fun r ↦ ?_
  rw [clmSpectralChar_comp_eq_tsum]

end Proposition5AndRemark6

/-! ### Proposition 6 (Legendre specialization): Covariance spectral characteristic $S^H$ -/

section Proposition6Legendre

/-- **Proposition 6** (Legendre specialization, `propSpFBMCov`, `eqSpFBMCov`):
$$S_{ij}^H = \frac{1}{2}\Bigl(F_i^{2H} F_j^0 + F_i^0 F_j^{2H}
  - \Gamma(2H + 1) P_{ij}^{-(2H + 1)} - \Gamma(2H + 1) P_{ji}^{-(2H + 1)}\Bigr)$$
relative to `scaledLegendreBasis T hT` for $T > 0$ and $H > 0$. -/
theorem fbmCovSpectralChar_scaledLegendreBasis {T : ℝ≥0} (hT : 0 < T) {H : ℝ} (hH0 : 0 < H)
    (i j : ℕ) :
    fbmCovSpectralChar (scaledLegendreBasis T hT) H i j =
      (1 / 2) * (powerSpectralChar (T : ℝ) (2 * H) i * powerSpectralChar (T : ℝ) 0 j +
        powerSpectralChar (T : ℝ) 0 i * powerSpectralChar (T : ℝ) (2 * H) j -
        Real.Gamma (2 * H + 1) * fracIntLeftSpectralChar (T : ℝ) (2 * H + 1) i j -
        Real.Gamma (2 * H + 1) * fracIntLeftSpectralChar (T : ℝ) (2 * H + 1) j i) := by
  rw [prop_fbmCovSpectralChar (scaledLegendreBasis T hT) hH0 i j]
  simp_rw [basisPowerChar_scaledLegendreBasis, basisFracIntLeftChar_scaledLegendreBasis]

end Proposition6Legendre

end Papers.arxiv_2412_12207
