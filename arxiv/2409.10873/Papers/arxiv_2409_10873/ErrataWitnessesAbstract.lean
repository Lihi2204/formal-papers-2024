module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.RealMultiplication
public import Papers.arxiv_2409_10873.ErrataRankOneOp

import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Counterexamples for Resolvent-Domain Invariance (`lemA.2`) and HS Remainder Order (`lemHSj-rep`)

This module constructs concrete, compiling counterexamples on canonical Hilbert-space operators
for the two abstract Helffer–Sjöstrand / domain-invariance statement discrepancies in Jingxuan
Zhang, *"Spectral localization estimates for abstract linear Schrödinger equations"*,
`arXiv:2409.10873v1`, in Lean with standard axioms (see also `ErrataWitnessesRME.lean` for
differential RME and geometric cutoff errata):

1. **Resolvent-domain invariance in Section 2.1 & Lemma 5.4 (`lemA.2`, lines 542, 1895–1935):**
   using `A = LinearPMap.hsWitnessDiag` on `ℓ²(ℕ, ℂ)` and the self-adjoint rank-one extension
   `φ = rankOneOp` from `ErrataRankOneOp.lean`, all standing hypotheses `(C1)`–`(C2)`
   (`[A, φ] = 0` on dense `A.domain ∩ φ.domain`) hold, yet `φ.resolvent i u₀ ∉ A.domain`,
   Eq. `(4.A.26)` fails, and `[A, (1 + φ²)⁻¹]` fails to extend to a bounded operator on `A.domain`.
2. **Missing order bound `p ≤ ν` in Lemma 5.3 (`lemHSj-rep`, line 1873):**
   `invOneAddSqSymbol` satisfies `IsWeightedHelfferSjostrandSymbol 0 1` (`ν = 0, p = 1`), yet
   `z ↦ dbar f̃(z) • (A.resolvent z)^2` fails to be Bochner integrable for
   `A = mulRealLp volume id`.

## Main declarations

* `erratum_lemA2_counterexample`
* `erratum_lemHSj_rep_missing_p_le_nu`

## Source correspondence

* `MVENonLoc7.tex`, Section 2.1 (line 542) and Section 5.2 (`lemHSj-rep`, line 1873; `lemA.2`,
  lines 1895–1935).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace TauCeti.LinearPMap ENNReal ContDiff BigOperators

/-! ### 1. Missing Resolvent-Domain Invariance in Section 2.1 & Lemma 5.4 (`lemA.2`) -/

section Erratum2ResolventInvariance

private abbrev l2Seq := lp (fun _ : ℕ ↦ ℂ) 2

private lemma rankOneOp_resolvent_I_params :
    ∃ (d : l2Seq) (_ : d ∈ rankOneDom0) (c : ℂ),
      rankOneOp.resolvent Complex.I witnessU0 = d + c • (witnessU0 + witnessV0) ∧ c.im < 0 := by
  have hφ : IsSelfAdjoint rankOneOp := isSelfAdjoint_rankOneOp
  have hres := hφ.mem_resolventSet_of_im_ne_zero (z := Complex.I) (by simp)
  set wPos : l2Seq := rankOneOp.resolvent Complex.I witnessU0
  have hwPos_mem : wPos ∈ rankOneOp.domain := LinearPMap.resolvent_mem_domain hres witnessU0
  obtain ⟨d, hd, c, hwPos_eq⟩ := mem_rankOneOp_domain_iff.mp hwPos_mem
  refine ⟨d, hd, c, hwPos_eq, ?_⟩
  have hsol : Complex.I • wPos - rankOneOp ⟨wPos, hwPos_mem⟩ = witnessU0 :=
    rankOneOp.smul_sub_apply_resolvent hres witnessU0
  have hmem' : d + c • (witnessU0 + witnessV0) ∈ rankOneOp.domain := hwPos_eq ▸ hwPos_mem
  have happ : rankOneOp ⟨wPos, hwPos_mem⟩ =
      LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩ + c • witnessV0 := by
    have hsub : (⟨wPos, hwPos_mem⟩ : rankOneOp.domain) =
        ⟨d + c • (witnessU0 + witnessV0), hmem'⟩ := Subtype.ext hwPos_eq
    rw [hsub, rankOneOp_apply hd c hmem']
  rw [happ, hwPos_eq] at hsol
  have hAd (n : ℕ) : LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩ n =
      ((1 + c) * (Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ - c * (1 - Complex.I)) * witnessV0 n := by
    have hcoord := congrArg (fun z : l2Seq ↦ z n) hsol
    simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, LinearPMap.hsWitnessDiag_apply] at hcoord
    have hne : Complex.I - ((n + 1 : ℕ) : ℂ) ≠ 0 := by
      intro h0
      have him := congrArg Complex.im h0
      simp at him
    have hne_n : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have hu : witnessU0 n = (((n + 1 : ℕ) : ℂ))⁻¹ * witnessV0 n := witnessU0_apply n
    have hd_eq : (Complex.I - ((n + 1 : ℕ) : ℂ)) * d n =
        (1 - c * Complex.I) * witnessU0 n + c * (1 - Complex.I) * witnessV0 n := by
      linear_combination hcoord
    have hd_val : d n = (Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ *
        ((1 - c * Complex.I) * ((((n + 1 : ℕ) : ℂ))⁻¹ * witnessV0 n) +
          c * (1 - Complex.I) * witnessV0 n) := by
      rw [← hu, ← hd_eq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [LinearPMap.hsWitnessDiag_apply, hd_val]
    field_simp [hne, hne_n]
    ring_nf
    rw [Complex.I_sq]
    ring
  let α : ℂ := ∑' n : ℕ, (Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ * ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ)
  have hsumm_norm : Summable (fun n : ℕ ↦ ‖witnessV0 n‖ ^ 2) := by
    simpa [Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp witnessV0.2
  have hsumm_v : Summable (fun n : ℕ ↦ (Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ *
      ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded hsumm_norm fun n ↦ ?_
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hge : 1 ≤ ‖Complex.I - ((n + 1 : ℕ) : ℂ)‖ := by
      have him : |(Complex.I - ((n + 1 : ℕ) : ℂ)).im| = 1 := by simp
      calc (1 : ℝ) = |(Complex.I - ((n + 1 : ℕ) : ℂ)).im| := him.symm
        _ ≤ ‖Complex.I - ((n + 1 : ℕ) : ℂ)‖ := Complex.abs_im_le_norm _
    exact mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ hge)
  have htsum_v0 : ⟪witnessV0, witnessV0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_witnessV0]
    norm_num
  have hinner_Ad : ⟪witnessV0, LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩⟫_ℂ =
      (1 + c) * α - c * (1 - Complex.I) := by
    rw [lp.inner_eq_tsum]
    have hterm (n : ℕ) :
        ⟪witnessV0 n, LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩ n⟫_ℂ =
        (1 + c) * ((Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ * ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ)) -
          c * (1 - Complex.I) * ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ) := by
      rw [hAd n, RCLike.inner_apply]
      have hsq : starRingEnd ℂ (witnessV0 n) * witnessV0 n = ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      linear_combination (((1 + c) * (Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ - c * (1 - Complex.I)) *
        hsq)
    simp_rw [hterm]
    have hsumm_c : Summable (fun n : ℕ ↦ c * (1 - Complex.I) * ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.summable hsumm_norm).mul_left (c * (1 - Complex.I))
    rw [Summable.tsum_sub (hsumm_v.mul_left (1 + c)) hsumm_c, tsum_mul_left, tsum_mul_left]
    have hsum_vsq : (∑' n : ℕ, ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ)) = 1 := by
      calc ∑' n : ℕ, ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ)
          = ∑' n : ℕ, ⟪witnessV0 n, witnessV0 n⟫_ℂ := by
            congr 1; ext n
            simp [inner_self_eq_norm_sq_to_K]
        _ = ⟪witnessV0, witnessV0⟫_ℂ := (lp.inner_eq_tsum witnessV0 witnessV0).symm
        _ = 1 := htsum_v0
    rw [hsum_vsq, mul_one]
  rw [rankOneDom0_inner_eq_zero hd] at hinner_Ad
  have hrel : c * (1 - Complex.I - α) = α := by linear_combination hinner_Ad
  have hinv_expr (n : ℕ) : (Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ =
      (-((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) : ℝ) +
        (-(1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) : ℝ) * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    push_cast
    have hden : ((n : ℂ) + 1) ^ 2 + 1 ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 2 + 1).ne'
    field_simp [hden]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hre_term (n : ℕ) :
      ((Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ * ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ)).re =
      -((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 n‖ ^ 2 := by
    rw [hinv_expr n]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      mul_zero, sub_zero, Complex.ofReal_im]
    ring
  have him_term (n : ℕ) :
      ((Complex.I - ((n + 1 : ℕ) : ℂ))⁻¹ * ((‖witnessV0 n‖ ^ 2 : ℝ) : ℂ)).im =
      -(1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 n‖ ^ 2 := by
    rw [hinv_expr n]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, Complex.ofReal_re]
    ring
  have hα_re : α.re = ∑' n : ℕ, -((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) *
      ‖witnessV0 n‖ ^ 2 := by
    rw [← Complex.reCLM_apply]
    dsimp only [α]
    rw [Complex.reCLM.map_tsum hsumm_v]
    congr 1; ext n
    exact hre_term n
  have hα_im : α.im = ∑' n : ℕ, -(1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) *
      ‖witnessV0 n‖ ^ 2 := by
    rw [← Complex.imCLM_apply]
    dsimp only [α]
    rw [Complex.imCLM.map_tsum hsumm_v]
    congr 1; ext n
    exact him_term n
  have hv0_nz : ‖witnessV0 0‖ ≠ 0 := by
    rw [witnessV0_apply]
    simp [norm_pos_iff.mpr witnessW_ne_zero |>.ne']
  have hs_re : Summable (fun n : ℕ ↦ -((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) *
      ‖witnessV0 n‖ ^ 2) :=
    (Complex.reCLM.summable hsumm_v).congr fun n ↦ hre_term n
  have hs_im : Summable (fun n : ℕ ↦ -(1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) *
      ‖witnessV0 n‖ ^ 2) :=
    (Complex.imCLM.summable hsumm_v).congr fun n ↦ him_term n
  have hre_neg : α.re < 0 := by
    rw [hα_re]
    have h0 : -((0 + 1 : ℕ) : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 0‖ ^ 2 < 0 := by
      have : 0 < ‖witnessV0 0‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hv0_nz.symm)
      norm_num; linarith
    have hle : ∑' n : ℕ, -((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) *
        ‖witnessV0 n‖ ^ 2 ≤
        -((0 + 1 : ℕ) : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 0‖ ^ 2 := by
      have hneg := hs_re.neg.le_tsum 0 fun k _ ↦ by
        rw [← neg_mul, neg_div, neg_neg]
        positivity
      rw [tsum_neg] at hneg
      linarith
    linarith
  have him_neg : α.im < 0 := by
    rw [hα_im]
    have h0 : -(1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 0‖ ^ 2 < 0 := by
      have : 0 < ‖witnessV0 0‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) hv0_nz.symm)
      norm_num; linarith
    have hle : ∑' n : ℕ, -(1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 n‖ ^ 2 ≤
        -(1 : ℝ) / (((0 + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 0‖ ^ 2 := by
      have hneg := hs_im.neg.le_tsum 0 fun k _ ↦ by
        rw [← neg_mul, neg_div, neg_neg]
        positivity
      rw [tsum_neg] at hneg
      linarith
    linarith
  have him_ge : -(1 / 2 : ℝ) ≤ α.im := by
    rw [hα_im]
    have hsum_one : ∑' n : ℕ, (1 / 2 : ℝ) * ‖witnessV0 n‖ ^ 2 = 1 / 2 := by
      rw [tsum_mul_left]
      have h1 : ∑' n : ℕ, ‖witnessV0 n‖ ^ 2 = 1 := by
        have hp := lp.norm_rpow_eq_tsum (p := 2) (by norm_num : 0 < (2 : ℝ≥0∞).toReal) witnessV0
        rw [norm_witnessV0, ENNReal.toReal_ofNat, Real.one_rpow] at hp
        simpa [Real.rpow_two] using hp.symm
      rw [h1, mul_one]
    have hle : ∑' n : ℕ, -(1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 n‖ ^ 2 ≥
        -(1 / 2 : ℝ) := by
      have hbound : ∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 n‖ ^ 2 ≤
          ∑' n : ℕ, (1 / 2 : ℝ) * ‖witnessV0 n‖ ^ 2 := by
        refine (hs_im.neg.congr fun n ↦ by ring).tsum_le_tsum (fun n ↦ ?_)
          (hsumm_norm.mul_left (1 / 2))
        have hden : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 + 1 := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
        exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hden)
          (sq_nonneg _)
      have hneg : ∑' n : ℕ, -(1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 n‖ ^ 2 =
          -∑' n : ℕ, (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2 + 1) * ‖witnessV0 n‖ ^ 2 := by
        rw [← tsum_neg]; congr 1; ext n; ring
      linarith
    exact hle
  set a : ℝ := -α.re
  set b : ℝ := -α.im
  set u : ℝ := 1 + a
  set v : ℝ := b - 1
  have ha : 0 < a := neg_pos.mpr hre_neg
  have hb : 0 < b := neg_pos.mpr him_neg
  have hu : 1 < u := by linarith
  have hv : v ≤ -(1 / 2 : ℝ) := by dsimp only [v, b]; linarith
  have h1 := congrArg Complex.re hrel
  have h2 := congrArg Complex.im hrel
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, sub_zero, zero_sub] at h1 h2
  have heq1 : c.re * u - c.im * v = -a := by dsimp only [u, v, a, b]; linarith
  have heq2 : c.re * v + c.im * u = -b := by dsimp only [u, v, a, b]; linarith
  have hc_mul : c.im * (u ^ 2 + v ^ 2) = -b * u + a * v := by nlinarith
  have hrhs_neg : -b * u + a * v < 0 := by nlinarith
  have hden_pos : 0 < u ^ 2 + v ^ 2 := by positivity
  nlinarith

private lemma boundedBorelInvOneAddSq_eq_sub_resolvent :
    let hφ := isSelfAdjoint_rankOneOp
    let f₁ := LinearPMap.boundedBorelIteratedDeriv
      (LinearPMap.isWeightedHelfferSjostrandSymbol_invOneAddSqSymbol 2 0) (Nat.zero_le 2)
    LinearPMap.scaledSpectralOp rankOneOp hφ 1 0 f₁ =
      (-(2 * Complex.I)⁻¹) •
        (rankOneOp.resolvent Complex.I - rankOneOp.resolvent (-Complex.I)) := by
  intro hφ f₁
  have hzI : Complex.I.im ≠ 0 := by simp
  have hzmI : (-Complex.I).im ≠ 0 := by simp
  have hres1 := LinearPMap.spectralPVM_resolvent hφ (z := Complex.I) hzI
  have hres2 := LinearPMap.spectralPVM_resolvent hφ (z := -Complex.I) hzmI
  rw [LinearPMap.scaledSpectralOp_def, ← hres1, ← hres2,
    ← map_sub (rankOneOp.spectralPVM hφ).integral,
    ← _root_.map_smul (rankOneOp.spectralPVM hφ).integral]
  congr 1; ext r
  simp only [TauCeti.BoundedBorelFunction.compStarAlgHom'_apply, sub_zero, inv_one, one_mul,
    f₁, LinearPMap.boundedBorelIteratedDeriv_apply, iteratedDeriv_zero,
    LinearPMap.invOneAddSqSymbol_def, TauCeti.BoundedBorelFunction.smul_apply,
    TauCeti.BoundedBorelFunction.sub_apply, LinearPMap.resolventSymbol_apply]
  have h1 : Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
  have h2 : -Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
  have h3 : (1 + (r : ℂ) ^ 2) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 1 + r ^ 2).ne'
  push_cast
  field_simp [h1, h2, h3]
  ring_nf
  rw [show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq]
  ring

/-- **Erratum #2 (Section 2.1, `MVENonLoc7.tex` line 542 & Lemma 5.4 `lemA.2`, lines 1895–1935):**
on `H = ℓ²(ℕ, ℂ)` with `A = LinearPMap.hsWitnessDiag` and the self-adjoint rank-one extension
`φ = rankOneOp`, `A.domain ∩ φ.domain` is dense and `[A, φ] = 0` on `A.domain ∩ φ.domain`
(hence `IsIteratedCommutatorSeq φ 0 n` for all `n`), and `invOneAddSqSymbol` satisfies
`IsWeightedHelfferSjostrandSymbol 2 1`, yet:
1. `(I - φ)⁻¹ u₀ ∉ A.domain` (violating resolvent-domain invariance),
2. Eq. `(4.A.26)` `[A, R] = 0` fails on `A.domain`, and
3. `[A, (1 + φ²)⁻¹]` fails to extend to any bounded operator on `A.domain` (violating `lemA.2`). -/
theorem erratum_lemA2_counterexample :
    ∃ (φ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (hφ : IsSelfAdjoint φ),
      Dense ((LinearPMap.hsWitnessDiag.domain ⊓ φ.domain :
          Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2)) : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      LinearPMap.HasBoundedFormCommutator φ LinearPMap.hsWitnessDiag 0 ∧
      (∀ n : ℕ, LinearPMap.IsIteratedCommutatorSeq φ 0 n) ∧
      LinearPMap.IsWeightedHelfferSjostrandSymbol 2 1 LinearPMap.invOneAddSqSymbol ∧
      (∃ x ∈ LinearPMap.hsWitnessDiag.domain,
        φ.resolvent Complex.I x ∉ LinearPMap.hsWitnessDiag.domain) ∧
      (¬ ∀ x y : LinearPMap.hsWitnessDiag.domain,
        ⟪LinearPMap.hsWitnessDiag x, φ.resolvent Complex.I (y : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ -
          ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), φ.resolvent Complex.I (LinearPMap.hsWitnessDiag y)⟫_ℂ =
            0) ∧
      (¬ ∃ T : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2,
        let f₁ := LinearPMap.boundedBorelIteratedDeriv
          (LinearPMap.isWeightedHelfferSjostrandSymbol_invOneAddSqSymbol 2 0) (Nat.zero_le 2)
        ∀ x y : LinearPMap.hsWitnessDiag.domain,
          ⟪LinearPMap.hsWitnessDiag x,
              LinearPMap.scaledSpectralOp φ hφ 1 0 f₁ (y : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ -
            ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), LinearPMap.scaledSpectralOp φ hφ 1 0 f₁
              (LinearPMap.hsWitnessDiag y)⟫_ℂ =
            ⟪(x : lp (fun _ : ℕ ↦ ℂ) 2), T (y : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ) := by
  refine ⟨rankOneOp, isSelfAdjoint_rankOneOp, ?_, hasBoundedFormCommutator_rankOneOp,
    fun _ _ _ _ _ _ ↦ by simp, LinearPMap.isWeightedHelfferSjostrandSymbol_invOneAddSqSymbol 2 1,
    ?_, ?_, ?_⟩
  · simpa [domain_inf_rankOneOp] using dense_rankOneDom0
  · obtain ⟨d, hd, c, hwPos_eq, hc_im⟩ := rankOneOp_resolvent_I_params
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc_im
    refine ⟨witnessU0, witnessU0_mem_domain, fun hmem ↦ ?_⟩
    have hv_mem : c • witnessV0 ∈ LinearPMap.hsWitnessDiag.domain := by
      have heq : c • witnessV0 = (rankOneOp.resolvent Complex.I witnessU0 - d) - c • witnessU0 := by
        rw [hwPos_eq, smul_add]; abel
      rw [heq]
      exact LinearPMap.hsWitnessDiag.domain.sub_mem
        (LinearPMap.hsWitnessDiag.domain.sub_mem hmem (rankOneDom0_mem_domain hd))
        (LinearPMap.hsWitnessDiag.domain.smul_mem c witnessU0_mem_domain)
    have hv0 : witnessV0 ∈ LinearPMap.hsWitnessDiag.domain := by
      rw [show witnessV0 = c⁻¹ • (c • witnessV0) by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]]
      exact LinearPMap.hsWitnessDiag.domain.smul_mem _ hv_mem
    exact witnessV0_notMem_domain hv0
  · obtain ⟨d, hd, c, hwPos_eq, hc_im⟩ := rankOneOp_resolvent_I_params
    have hc_ne : c ≠ 0 := fun h0 ↦ by simp [h0] at hc_im
    intro h4a26
    have hw_dom : rankOneOp.resolvent Complex.I witnessU0 ∈ LinearPMap.hsWitnessDiag.domain := by
      refine mem_hsWitnessDiag_domain_of_eq_inner _
        (rankOneOp.resolvent Complex.I
          (LinearPMap.hsWitnessDiag ⟨witnessU0, witnessU0_mem_domain⟩)) fun x ↦ ?_
      exact sub_eq_zero.mp (h4a26 x ⟨witnessU0, witnessU0_mem_domain⟩)
    have hv_mem : c • witnessV0 ∈ LinearPMap.hsWitnessDiag.domain := by
      have heq : c • witnessV0 = (rankOneOp.resolvent Complex.I witnessU0 - d) - c • witnessU0 := by
        rw [hwPos_eq, smul_add]; abel
      rw [heq]
      exact LinearPMap.hsWitnessDiag.domain.sub_mem
        (LinearPMap.hsWitnessDiag.domain.sub_mem hw_dom (rankOneDom0_mem_domain hd))
        (LinearPMap.hsWitnessDiag.domain.smul_mem c witnessU0_mem_domain)
    exact witnessV0_notMem_domain (by
      rw [show witnessV0 = c⁻¹ • (c • witnessV0) by rw [smul_smul, inv_mul_cancel₀ hc_ne, one_smul]]
      exact LinearPMap.hsWitnessDiag.domain.smul_mem _ hv_mem)
  · rintro ⟨T, hT⟩
    obtain ⟨d, hd, c, hwPos_eq, hc_im⟩ := rankOneOp_resolvent_I_params
    set hφ := isSelfAdjoint_rankOneOp
    have hres_mI := hφ.mem_resolventSet_of_im_ne_zero (z := -Complex.I) (by simp)
    have hres_I := hφ.mem_resolventSet_of_im_ne_zero (z := Complex.I) (by simp)
    have hsol_I : Complex.I • rankOneOp.resolvent Complex.I witnessU0 -
        rankOneOp ⟨rankOneOp.resolvent Complex.I witnessU0,
          LinearPMap.resolvent_mem_domain hres_I witnessU0⟩ = witnessU0 :=
      rankOneOp.smul_sub_apply_resolvent hres_I witnessU0
    have hd'_mem : conjSeq d ∈ rankOneDom0 := conjSeq_mem_rankOneDom0 hd
    have hmem_conj : conjSeq d + starRingEnd ℂ c • (witnessU0 + witnessV0) ∈ rankOneOp.domain :=
      mem_rankOneOp_domain_iff.mpr ⟨conjSeq d, hd'_mem, starRingEnd ℂ c, rfl⟩
    have hsol_conj : (-Complex.I) • (conjSeq d + starRingEnd ℂ c • (witnessU0 + witnessV0)) -
        rankOneOp ⟨conjSeq d + starRingEnd ℂ c • (witnessU0 + witnessV0), hmem_conj⟩ =
        witnessU0 := by
      rw [rankOneOp_apply hd'_mem (starRingEnd ℂ c) hmem_conj]
      ext n
      have hc0 := congrArg (starRingEnd ℂ) (congrArg (fun z : l2Seq ↦ z n) hsol_I)
      have happ_I : rankOneOp ⟨rankOneOp.resolvent Complex.I witnessU0,
            LinearPMap.resolvent_mem_domain hres_I witnessU0⟩ =
          LinearPMap.hsWitnessDiag ⟨d, rankOneDom0_mem_domain hd⟩ + c • witnessV0 := by
        have hmem' : d + c • (witnessU0 + witnessV0) ∈ rankOneOp.domain := hwPos_eq ▸
          LinearPMap.resolvent_mem_domain hres_I witnessU0
        have hsub : (⟨rankOneOp.resolvent Complex.I witnessU0,
            LinearPMap.resolvent_mem_domain hres_I witnessU0⟩ : rankOneOp.domain) =
            ⟨d + c • (witnessU0 + witnessV0), hmem'⟩ := Subtype.ext hwPos_eq
        rw [hsub, rankOneOp_apply hd c hmem']
      rw [happ_I, hwPos_eq] at hc0
      simp only [lp.coeFn_sub, lp.coeFn_add, lp.coeFn_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, LinearPMap.hsWitnessDiag_apply, map_sub, map_add, map_mul,
        Complex.conj_I, map_natCast, conjSeq_apply] at hc0 ⊢
      have hu_real : starRingEnd ℂ (witnessU0 n) = witnessU0 n := by
        simpa [conjSeq_apply] using congrArg (fun z : l2Seq ↦ z n) conjSeq_witnessU0
      have hv_real : starRingEnd ℂ (witnessV0 n) = witnessV0 n := by
        simpa [conjSeq_apply] using congrArg (fun z : l2Seq ↦ z n) conjSeq_witnessV0
      rw [hu_real, hv_real] at hc0
      exact hc0
    have hwNeg_eq : rankOneOp.resolvent (-Complex.I) witnessU0 =
        conjSeq d + starRingEnd ℂ c • (witnessU0 + witnessV0) := by
      have h := congrArg (rankOneOp.resolvent (-Complex.I)) hsol_conj
      rw [rankOneOp.resolvent_smul_sub_apply hres_mI ⟨_, hmem_conj⟩] at h
      exact h.symm
    set f₁ := LinearPMap.boundedBorelIteratedDeriv
      (LinearPMap.isWeightedHelfferSjostrandSymbol_invOneAddSqSymbol 2 0) (Nat.zero_le 2)
    have hf₁_u₀ : LinearPMap.scaledSpectralOp rankOneOp hφ 1 0 f₁ witnessU0 =
        (-(2 * Complex.I)⁻¹) • (d - conjSeq d) + ((-c.im : ℝ) : ℂ) • (witnessU0 + witnessV0) := by
      have heq := DFunLike.congr_fun boundedBorelInvOneAddSq_eq_sub_resolvent witnessU0
      rw [heq, _root_.smul_apply, sub_apply, hwPos_eq, hwNeg_eq]
      have hdiff : (d + c • (witnessU0 + witnessV0)) -
          (conjSeq d + starRingEnd ℂ c • (witnessU0 + witnessV0)) =
          (d - conjSeq d) + (c - starRingEnd ℂ c) • (witnessU0 + witnessV0) := by
        rw [sub_smul]; abel
      have hc_im : (-(2 * Complex.I)⁻¹) * (c - starRingEnd ℂ c) = ((-c.im : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [Complex.conj_re, Complex.conj_im]; ring
        · simp [Complex.conj_re, Complex.conj_im]
      rw [hdiff, smul_add, smul_smul, hc_im]
    have hf₁_mem : LinearPMap.scaledSpectralOp rankOneOp hφ 1 0 f₁ witnessU0 ∈
        LinearPMap.hsWitnessDiag.domain := by
      refine mem_hsWitnessDiag_domain_of_eq_inner _
        (LinearPMap.scaledSpectralOp rankOneOp hφ 1 0 f₁
          (LinearPMap.hsWitnessDiag ⟨witnessU0, witnessU0_mem_domain⟩) + T witnessU0) fun x ↦ ?_
      have h := hT x ⟨witnessU0, witnessU0_mem_domain⟩
      rw [inner_add_right]
      linear_combination h
    have hv_mem : ((-c.im : ℝ) : ℂ) • witnessV0 ∈ LinearPMap.hsWitnessDiag.domain := by
      have heq : ((-c.im : ℝ) : ℂ) • witnessV0 =
          (LinearPMap.scaledSpectralOp rankOneOp hφ 1 0 f₁ witnessU0 -
            (-(2 * Complex.I)⁻¹) • (d - conjSeq d)) -
            ((-c.im : ℝ) : ℂ) • witnessU0 := by
        rw [hf₁_u₀, smul_add]; abel
      rw [heq]
      exact LinearPMap.hsWitnessDiag.domain.sub_mem
        (LinearPMap.hsWitnessDiag.domain.sub_mem hf₁_mem
          (LinearPMap.hsWitnessDiag.domain.smul_mem _
            (LinearPMap.hsWitnessDiag.domain.sub_mem (rankOneDom0_mem_domain hd)
              (conjSeq_mem_domain (rankOneDom0_mem_domain hd)))))
        (LinearPMap.hsWitnessDiag.domain.smul_mem _ witnessU0_mem_domain)
    have hcim_ne : ((-c.im : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr hc_im.ne)
    exact witnessV0_notMem_domain (by
      rw [show witnessV0 = ((-c.im : ℝ) : ℂ)⁻¹ • (((-c.im : ℝ) : ℂ) • witnessV0) by
        rw [smul_smul, inv_mul_cancel₀ hcim_ne, one_smul]]
      exact LinearPMap.hsWitnessDiag.domain.smul_mem _ hv_mem)

end Erratum2ResolventInvariance

/-! ### 2. Missing Remainder Order Bound `p ≤ ν` in `lemHSj-rep` -/

section Erratum6HelfferSjostrand

/-- **Erratum #6 (`lemHSj-rep`, Section 5.2, `MVENonLoc7.tex` line 1873):**
for `ν = 0`, `p = 1`, `f = invOneAddSqSymbol`, and `A = mulRealLp volume id` on `L²(ℝ)`, `f`
belongs to `C^{ν+2}(ℝ)` and satisfies `N_ν(f, p) < ∞`
(`IsWeightedHelfferSjostrandSymbol 0 1 invOneAddSqSymbol`), yet the planar resolvent-power integrand
`z ↦ dbar f̃(z) • (A.resolvent z)^2` fails to be Bochner integrable on `ℂ`. -/
theorem erratum_lemHSj_rep_missing_p_le_nu :
    let H := Lp ℂ 2 (volume : Measure ℝ)
    let A : H →ₗ.[ℂ] H := mulRealLp volume id
    IsSelfAdjoint A ∧
    LinearPMap.IsWeightedHelfferSjostrandSymbol 0 1 LinearPMap.invOneAddSqSymbol ∧
    ¬ Integrable (fun z : ℂ ↦
      LinearPMap.dbarAlmostAnalyticExt LinearPMap.invOneAddSqSymbol
        LinearPMap.stdHelfferSjostrandCutoff 1 z.re z.im • (A.resolvent z) ^ 2) volume := by
  intro H A
  have hA : IsSelfAdjoint A := isSelfAdjoint_mulRealLp volume id measurable_id.aemeasurable
  refine ⟨hA, LinearPMap.not_integrable_dbarAlmostAnalyticExt_invOneAddSqSymbol.1, fun hInt ↦ ?_⟩
  have hnorm_ge : ∀ z : ℂ, z.im ≠ 0 → (1 / 2 : ℝ) * |z.im|⁻¹ ^ 2 ≤ ‖(A.resolvent z) ^ 2‖ := by
    intro z hz
    set r : ℝ := |z.im|
    have hr : 0 < r := abs_pos.mpr hz
    set S : Set ℝ := Set.Icc (z.re - r) (z.re + r)
    set ψ : H := indicatorConstLp (s := S) 2 measurableSet_Icc measure_Icc_lt_top.ne (1 : ℂ)
    have hvol : (volume : Measure ℝ) S ≠ 0 := by
      simp only [S, Real.volume_Icc]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hψ_pos : 0 < ‖ψ‖ := by
      dsimp only [ψ]
      rw [norm_indicatorConstLp (by norm_num) (by simp), norm_one, one_mul]
      exact Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol measure_Icc_lt_top.ne) _
    have hsq_eq : ⇑((A.resolvent z) ^ 2 <| ψ) =ᵐ[volume]
        fun x : ℝ ↦ ((z - (x : ℂ))⁻¹) ^ 2 * (ψ : ℝ → ℂ) x := by
      filter_upwards
        [resolvent_mulRealLp_apply_ae_of_im_ne_zero volume id measurable_id.aemeasurable hz
          ((A.resolvent z) ψ),
         resolvent_mulRealLp_apply_ae_of_im_ne_zero volume id measurable_id.aemeasurable hz ψ]
        with x h1 h2
      change ((A.resolvent z) ((A.resolvent z) ψ) : ℝ → ℂ) x = _
      rw [h1, h2]
      simp only [id_eq]
      ring
    have hnorm_sq :
        ((1 / 2 : ℝ) * |z.im|⁻¹ ^ 2) ^ 2 * ‖ψ‖ ^ 2 ≤ ‖((A.resolvent z) ^ 2) ψ‖ ^ 2 := by
      have hlhs : ‖ψ‖ ^ 2 = ∫ x : ℝ, ‖(ψ : ℝ → ℂ) x‖ ^ 2 ∂volume := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal]
        calc ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
          _ = ∫ x, ⟪(ψ : ℝ → ℂ) x, (ψ : ℝ → ℂ) x⟫_ℂ ∂volume := L2.inner_def ψ ψ
          _ = ∫ x, ((‖(ψ : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂volume := by
              congr 1; ext x; simp [inner_self_eq_norm_sq_to_K]
      have hrhs : ‖((A.resolvent z) ^ 2) ψ‖ ^ 2 =
          ∫ x : ℝ, ‖(((A.resolvent z) ^ 2) ψ : ℝ → ℂ) x‖ ^ 2 ∂volume := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal]
        calc ((‖((A.resolvent z) ^ 2) ψ‖ ^ 2 : ℝ) : ℂ) = ⟪((A.resolvent z) ^ 2) ψ,
              ((A.resolvent z) ^ 2) ψ⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
          _ = ∫ x, ⟪(((A.resolvent z) ^ 2) ψ : ℝ → ℂ) x,
                (((A.resolvent z) ^ 2) ψ : ℝ → ℂ) x⟫_ℂ ∂volume := L2.inner_def _ _
          _ = ∫ x, ((‖(((A.resolvent z) ^ 2) ψ : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂volume := by
              congr 1; ext x; simp [inner_self_eq_norm_sq_to_K]
      rw [hlhs, hrhs, ← integral_const_mul]
      refine integral_mono_ae ((Lp.memLp ψ).norm.integrable_sq.const_mul _)
        (Lp.memLp (((A.resolvent z) ^ 2) ψ)).norm.integrable_sq ?_
      filter_upwards [hsq_eq,
        indicatorConstLp_coeFn (p := 2) (s := S) (hs := measurableSet_Icc)
          (hμs := measure_Icc_lt_top.ne) (c := (1 : ℂ))] with x hfx hψx
      rw [hfx, norm_mul, norm_pow, norm_inv]
      by_cases hmem : x ∈ S
      · have hdist : ‖z - (x : ℂ)‖ ^ 2 ≤ 2 * |z.im| ^ 2 := by
          have heq : ‖z - (x : ℂ)‖ ^ 2 = (z.re - x) ^ 2 + z.im ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im,
              sub_zero]
            ring
          have hxr : (z.re - x) ^ 2 ≤ z.im ^ 2 := by
            have habs : |z.re - x| ≤ r := abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
            have hsq_le : (z.re - x) ^ 2 ≤ r ^ 2 := by
              simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
            rwa [sq_abs] at hsq_le
          rw [heq, sq_abs]
          linarith
        have hinv_ge : (1 / 2 : ℝ) * |z.im|⁻¹ ^ 2 ≤ (‖z - (x : ℂ)‖⁻¹) ^ 2 := by
          have hpos_d : 0 < ‖z - (x : ℂ)‖ ^ 2 := by
            refine sq_pos_of_pos (lt_of_lt_of_le (abs_pos.mpr hz) ?_)
            simpa using Complex.abs_im_le_norm (z - (x : ℂ))
          rw [inv_pow, inv_pow, show (1 / 2 : ℝ) * (|z.im| ^ 2)⁻¹ = (2 * |z.im| ^ 2)⁻¹ by ring]
          exact inv_anti₀ hpos_d hdist
        have hinv_sq : ((1 / 2 : ℝ) * |z.im|⁻¹ ^ 2) ^ 2 ≤ ((‖z - (x : ℂ)‖⁻¹) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hinv_ge 2
        have hψ1 : ‖(ψ : ℝ → ℂ) x‖ = 1 := by
          rw [hψx, Set.indicator_of_mem hmem, norm_one]
        simpa [hψ1] using hinv_sq
      · have h0 : (ψ : ℝ → ℂ) x = 0 := by rw [hψx, Set.indicator_of_notMem hmem]
        simp [h0]
    have hnorm_le : (1 / 2 : ℝ) * |z.im|⁻¹ ^ 2 * ‖ψ‖ ≤ ‖((A.resolvent z) ^ 2) ψ‖ := by
      apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
      rwa [mul_pow]
    exact (le_of_mul_le_mul_right (hnorm_le.trans (((A.resolvent z) ^ 2).le_opNorm ψ)) hψ_pos)
  have hae : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 :=
    ae_iff.mpr (by simpa [not_not] using Complex.volume_setOf_im_eq 0)
  have hmaj : Integrable (fun z : ℂ ↦
      (2 : ℝ) * ‖LinearPMap.dbarAlmostAnalyticExt LinearPMap.invOneAddSqSymbol
        LinearPMap.stdHelfferSjostrandCutoff 1 z.re z.im • (A.resolvent z) ^ 2‖) volume :=
    hInt.norm.const_mul 2
  have haes : AEStronglyMeasurable (fun z : ℂ ↦
      ‖LinearPMap.dbarAlmostAnalyticExt LinearPMap.invOneAddSqSymbol
        LinearPMap.stdHelfferSjostrandCutoff 1 z.re z.im‖ * |z.im|⁻¹ ^ 2) volume := by
    rw [← Measure.restrict_eq_self_of_ae_mem (s := {z : ℂ | z.im ≠ 0}) (μ := volume) hae]
    have hcont : ContinuousOn (fun z : ℂ ↦
        ‖LinearPMap.dbarAlmostAnalyticExt LinearPMap.invOneAddSqSymbol
          LinearPMap.stdHelfferSjostrandCutoff 1 z.re z.im‖ * |z.im|⁻¹ ^ 2)
        {z : ℂ | z.im ≠ 0} := by
      have hdbar := (LinearPMap.continuous_dbarAlmostAnalyticExt
        LinearPMap.not_integrable_dbarAlmostAnalyticExt_invOneAddSqSymbol.1.contDiff
        LinearPMap.isHelfferSjostrandCutoff_stdHelfferSjostrandCutoff).comp
        (Complex.continuous_re.prodMk Complex.continuous_im)
      exact hdbar.norm.continuousOn.mul
        ((Complex.continuous_im.abs.continuousOn.inv₀ fun _ hz ↦ abs_ne_zero.mpr hz).pow 2)
    exact hcont.aestronglyMeasurable (isOpen_ne.preimage Complex.continuous_im).measurableSet
  refine LinearPMap.not_integrable_dbarAlmostAnalyticExt_invOneAddSqSymbol.2 (hmaj.mono' haes ?_)
  filter_upwards [hae] with z hz
  rw [Real.norm_of_nonneg (by positivity), norm_smul]
  have hge := mul_le_mul_of_nonneg_left (hnorm_ge z hz) (norm_nonneg
    (LinearPMap.dbarAlmostAnalyticExt LinearPMap.invOneAddSqSymbol
      LinearPMap.stdHelfferSjostrandCutoff 1 z.re z.im))
  calc ‖LinearPMap.dbarAlmostAnalyticExt LinearPMap.invOneAddSqSymbol
          LinearPMap.stdHelfferSjostrandCutoff 1 z.re z.im‖ * |z.im|⁻¹ ^ 2
      = 2 * (‖LinearPMap.dbarAlmostAnalyticExt LinearPMap.invOneAddSqSymbol
          LinearPMap.stdHelfferSjostrandCutoff 1 z.re z.im‖ * ((1 / 2 : ℝ) * |z.im|⁻¹ ^ 2)) := by
        ring
    _ ≤ 2 * (‖LinearPMap.dbarAlmostAnalyticExt LinearPMap.invOneAddSqSymbol
          LinearPMap.stdHelfferSjostrandCutoff 1 z.re z.im‖ * ‖(A.resolvent z) ^ 2‖) :=
        mul_le_mul_of_nonneg_left hge zero_le_two

end Erratum6HelfferSjostrand

end Papers.arxiv_2409_10873

end
