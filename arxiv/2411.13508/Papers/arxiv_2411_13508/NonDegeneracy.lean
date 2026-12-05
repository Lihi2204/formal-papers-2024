module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan P. Creedon, "Existence of All Wilton
   Ripples of the Kawahara Equation", arXiv:2411.13508 (arXiv:2411.13508v2),
   https://arxiv.org/abs/2411.13508, DOI: https://doi.org/10.1007/s00021-026-01014-9. Original
   paper copyright (c) 2026 Ryan P. Creedon, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md. -/

public import Papers.arxiv_2411_13508.BifurcationHighK

/-!
# Kawahara Equation: Non-Degeneracy of High-Harmonic Wilton Ripples ($K \ge 4$)

Strong-induction proof over the amplitude-expansion ODE hierarchy showing that for every $K \ge 4$,
the rescaled branch amplitude $\tilde{b}(a)$ satisfies $\tilde{b}(a) = \mathcal{O}(a^{K-3})$ as
$a \to 0$, has strictly nonzero $(K - 3)$-th derivative at $a = 0$, and hence is nonzero on a
punctured neighborhood of $0$, ensuring that the $K$-th Fourier cosine coefficient of the
constructed Wilton ripple `uKHigh K hK a` does not vanish for small $a \neq 0$. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_13508.cosCoeffCLM_one_uKHigh`: exact first-harmonic normalization
  `EvenCircleSobolev.cosCoeffCLM 4 1 (uKHigh K hK a) = a`.
- `Papers.arxiv_2411_13508.kHighBranch_isBigO_and_ne_zero`: asymptotic order
  `kHighBranchB K hK =O[𝓝 0] (fun a ↦ a ^ (K - 3))`, nonvanishing `(K - 3)`-th derivative at `0`,
  and punctured-neighborhood nonvanishing of `kHighBranchB K hK`.
- `Papers.arxiv_2411_13508.kHighBranch_cosCoeff_K_ne_zero`: punctured-neighborhood nonvanishing
  of `EvenCircleSobolev.cosCoeffCLM 4 K (uKHigh K hK a)`.

## Source correspondence

In `Kawahara_Wilton_Ripples_v2.tex` (`arXiv:2411.13508v2`):
- Section 2.3.3, Lemma 1 (`\label{caexp}`--`\label{ODESolv}`):
  `Papers.arxiv_2411_13508.cosCoeffCLM_one_uKHigh`,
  `Papers.arxiv_2411_13508.kHighBranch_isBigO_and_ne_zero`,
  `Papers.arxiv_2411_13508.kHighBranch_cosCoeff_K_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set Topology
open TauCeti (CircleSobolev)
open AddCircle (EvenCircleSobolev)
open scoped ContDiff Real

namespace Papers.arxiv_2411_13508

local instance instFactTwoPiPosNonDeg : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩
local instance instFactHalfLtFourNonDeg : Fact ((1 / 2 : ℝ) < 4) := ⟨by norm_num⟩

/-! ### 1. Power-Series Hierarchy and Strong-Induction Non-Degeneracy for `K ≥ 4` -/

section Lemma1NonDegeneracy

/-- The first Fourier cosine coefficient of `uKHigh K hK a` equals the amplitude parameter `a`. -/
@[simp] theorem cosCoeffCLM_one_uKHigh {K : ℕ} (hK : 4 ≤ K) (a : ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 1 (uKHigh K hK a) = a := by
  rw [uKHigh_def]
  simp only [map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode, ↓reduceIte,
    mul_one, show (1 : ℕ) ≠ K by omega, mul_zero, add_zero, cosCoeffCLM_ur_one]

private lemma cosCoeffCLM_K_uKHigh {K : ℕ} (hK : 4 ≤ K) (a : ℝ) :
    EvenCircleSobolev.cosCoeffCLM 4 K (uKHigh K hK a) = a * kHighBranchB K hK a := by
  rw [uKHigh_def]
  simp only [map_add, map_smul, smul_eq_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
    show K ≠ 1 by omega, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one, cosCoeffCLM_ur_K]

private def cCoeff {K : ℕ} (hK : 4 ≤ K) (j : ℕ) : ℝ :=
  (j.factorial : ℝ)⁻¹ * iteratedDeriv j (cKHigh K hK) 0

private def uCoeff {K : ℕ} (hK : 4 ≤ K) (j : ℕ) : EvenCircleSobolev 4 :=
  (j.factorial : ℝ)⁻¹ • iteratedDeriv j (uKHigh K hK) 0

private def fCoeff {K : ℕ} (hK : 4 ≤ K) (j k : ℕ) : ℝ :=
  EvenCircleSobolev.cosCoeffCLM 4 k (uCoeff hK j)

private lemma analyticAt_cKHigh {K : ℕ} (hK : 4 ≤ K) : AnalyticAt ℝ (cKHigh K hK) 0 := by
  have heq : cKHigh K hK = fun a ↦ baseSpeed K + a ^ 2 * kHighBranchCr K hK a :=
    funext (cKHigh_def K hK)
  rw [heq]
  exact analyticAt_const.add ((analyticAt_id.pow 2).mul (kHighBranch_analyticAt hK).2)

private lemma analyticAt_uKHigh {K : ℕ} (hK : 4 ≤ K) : AnalyticAt ℝ (uKHigh K hK) 0 := by
  have hb := (kHighBranch_analyticAt hK).1
  have hc := (kHighBranch_analyticAt hK).2
  have hp : AnalyticAt ℝ (fun a : ℝ ↦
      (a, a * kHighBranchB K hK a, a ^ 2 * kHighBranchCr K hK a)) 0 :=
    analyticAt_id.prod ((analyticAt_id.mul hb).prod ((analyticAt_id.pow 2).mul hc))
  have hp0 : ((0 : ℝ), (0 : ℝ) * kHighBranchB K hK 0,
      (0 : ℝ) ^ 2 * kHighBranchCr K hK 0) = (0, 0, 0) := by simp
  have hur : AnalyticAt ℝ (fun a : ℝ ↦
      ur K (by omega) (a, a * kHighBranchB K hK a, a ^ 2 * kHighBranchCr K hK a)) 0 :=
    (analyticAt_ur K (by omega)).comp_of_eq hp hp0
  rw [funext (uKHigh_def K hK)]
  exact ((analyticAt_id.smul analyticAt_const).add
    ((analyticAt_id.mul hb).smul analyticAt_const)).add hur

private lemma uCoeff_zero {K : ℕ} (hK : 4 ≤ K) : uCoeff hK 0 = 0 := by simp [uCoeff, uKHigh_def]

private lemma cCoeff_zero {K : ℕ} (hK : 4 ≤ K) : cCoeff hK 0 = baseSpeed K := by
  simp [cCoeff, cKHigh_def]

private lemma cCoeff_one {K : ℕ} (hK : 4 ≤ K) : cCoeff hK 1 = 0 := by
  have hc_diff : DifferentiableAt ℝ (kHighBranchCr K hK) 0 :=
    (kHighBranch_analyticAt hK).2.differentiableAt
  have hsq : HasDerivAt (fun a : ℝ ↦ a * a) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))
  have hmul : HasDerivAt (fun a : ℝ ↦ a * a * kHighBranchCr K hK a) 0 0 := by
    simpa using hsq.fun_mul hc_diff.hasDerivAt
  have hc_eq : cKHigh K hK = fun a : ℝ ↦ baseSpeed K + a * a * kHighBranchCr K hK a :=
    funext fun a ↦ by simp [cKHigh_def, sq]
  have hd : deriv (cKHigh K hK) 0 = 0 := by rw [hc_eq, deriv_const_add]; exact hmul.deriv
  simp [cCoeff, iteratedDeriv_one, hd]

private lemma cCoeff_two {K : ℕ} (hK : 4 ≤ K) : cCoeff hK 2 = -v300 K := by
  have hc_cd : ContDiffAt ℝ 2 (kHighBranchCr K hK) 0 :=
    (kHighBranch_analyticAt hK).2.contDiffAt.of_le le_top
  have hsq_cd : ContDiffAt ℝ 2 (fun a : ℝ ↦ a ^ 2) 0 := contDiffAt_id.pow 2
  have hprod := Bifurcation.iteratedDeriv_mul_zero hsq_cd hc_cd
  have hmul_val : (fun a : ℝ ↦ a ^ 2 * kHighBranchCr K hK a) =
      fun a ↦ cKHigh K hK a - baseSpeed K := funext fun a ↦ by simp [cKHigh_def]
  have hid : iteratedDeriv 2 (fun a : ℝ ↦ cKHigh K hK a - baseSpeed K) 0 =
      iteratedDeriv 2 (cKHigh K hK) 0 := by
    rw [iteratedDeriv_fun_sub ((analyticAt_cKHigh hK).contDiffAt.of_le le_top) contDiffAt_const,
      iteratedDeriv_const]; norm_num
  rw [hmul_val, hid] at hprod
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, iteratedDeriv_zero, smul_eq_mul, inv_one, one_mul,
    (kHighBranch_zero hK).2] at hprod
  have hd1 : iteratedDeriv 1 (fun a : ℝ ↦ a ^ 2) 0 = 0 := by
    rw [iteratedDeriv_fun_pow_zero]; simp
  have hd2 : iteratedDeriv 2 (fun a : ℝ ↦ a ^ 2) 0 = 2 := by
    rw [iteratedDeriv_fun_pow_zero]; norm_num
  rw [show (0 : ℝ) ^ 2 = 0 by norm_num, hd1, hd2] at hprod
  simp only [cCoeff, Nat.factorial_two, Nat.cast_ofNat]; linarith

private lemma uCoeff_one {K : ℕ} (hK : 4 ≤ K) : uCoeff hK 1 = EvenCircleSobolev.cosMode 4 1 := by
  have hb : HasDerivAt (kHighBranchB K hK) (deriv (kHighBranchB K hK) 0) 0 :=
    (kHighBranch_analyticAt hK).1.differentiableAt.hasDerivAt
  have hc : DifferentiableAt ℝ (kHighBranchCr K hK) 0 :=
    (kHighBranch_analyticAt hK).2.differentiableAt
  have hd1 : HasDerivAt (fun a : ℝ ↦ a • EvenCircleSobolev.cosMode 4 1)
      (EvenCircleSobolev.cosMode 4 1) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const (EvenCircleSobolev.cosMode 4 1)
  have hd2 : HasDerivAt (fun a : ℝ ↦ (a * kHighBranchB K hK a) • EvenCircleSobolev.cosMode 4 K)
      0 0 := by
    have hmb : HasDerivAt (fun a : ℝ ↦ a * kHighBranchB K hK a) 0 0 := by
      simpa [(kHighBranch_zero hK).1] using (hasDerivAt_id (0 : ℝ)).fun_mul hb
    simpa using hmb.smul_const (EvenCircleSobolev.cosMode 4 K)
  let p : ℝ → ℝ × ℝ × ℝ := fun a ↦ (a, a * kHighBranchB K hK a, a ^ 2 * kHighBranchCr K hK a)
  have hp_diff : DifferentiableAt ℝ p 0 :=
    differentiableAt_id.prodMk ((differentiableAt_id.fun_mul hb.differentiableAt).prodMk
      ((analyticAt_id.pow 2).differentiableAt.fun_mul hc))
  have hur0 : DifferentiableAt ℝ (ur K (by omega)) (p 0) := by
    rw [show p 0 = (0, 0, 0) by simp [p]]; exact (analyticAt_ur K (by omega)).differentiableAt
  have hdur : HasDerivAt (fun a ↦ ur K (by omega) (p a)) 0 0 := by
    have hfd := hur0.hasFDerivAt.comp 0 hp_diff.hasFDerivAt
    rw [show p 0 = (0, 0, 0) by simp [p], fderiv_ur_zero K (by omega),
      ContinuousLinearMap.zero_comp] at hfd
    exact hfd.hasDerivAt
  have hdu : deriv (uKHigh K hK) 0 = EvenCircleSobolev.cosMode 4 1 := by
    rw [funext (uKHigh_def K hK)]; simpa using ((hd1.fun_add hd2).fun_add hdur).deriv
  simp [uCoeff, iteratedDeriv_one, hdu]

private lemma iteratedDeriv_id_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    iteratedDeriv n (id : ℝ → ℝ) 0 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hid2 : deriv (deriv (id : ℝ → ℝ)) = 0 := by funext x; simp
  rw [iteratedDeriv_succ', iteratedDeriv_succ', hid2]; simp

private lemma fCoeff_one_eq {K : ℕ} (hK : 4 ≤ K) (j : ℕ) :
    fCoeff hK j 1 = if j = 1 then 1 else 0 := by
  have hfun : (fun a : ℝ ↦ EvenCircleSobolev.cosCoeffCLM 4 1 (uKHigh K hK a)) = id :=
    funext (cosCoeffCLM_one_uKHigh hK)
  have hcomp := Bifurcation.iteratedDeriv_comp_continuousLinearMap
    (EvenCircleSobolev.cosCoeffCLM 4 1) ((analyticAt_uKHigh hK).contDiffAt.of_le le_top) (m := j)
  have hder_id : iteratedDeriv j id (0 : ℝ) = if j = 1 then 1 else 0 := by
    rcases eq_or_ne j 0 with rfl | hj0; · simp
    rcases eq_or_ne j 1 with rfl | hj1; · simp
    simp [hj1, iteratedDeriv_id_of_two_le (n := j) (by omega)]
  simp only [fCoeff, uCoeff, map_smul, smul_eq_mul, ← hcomp, hfun, hder_id]
  split_ifs with hj <;> [subst hj; skip] <;> norm_num

private lemma fCoeff_K_eq_bTilde_deriv {K : ℕ} (hK : 4 ≤ K) (m : ℕ) :
    fCoeff hK (m + 1) K = (m.factorial : ℝ)⁻¹ * iteratedDeriv m (kHighBranchB K hK) 0 := by
  have hfun : (fun a : ℝ ↦ EvenCircleSobolev.cosCoeffCLM 4 K (uKHigh K hK a)) =
      fun a : ℝ ↦ a * kHighBranchB K hK a := funext (cosCoeffCLM_K_uKHigh hK)
  have hcomp := Bifurcation.iteratedDeriv_comp_continuousLinearMap
    (EvenCircleSobolev.cosCoeffCLM 4 K) ((analyticAt_uKHigh hK).contDiffAt.of_le le_top)
    (m := m + 1)
  have hprod := Bifurcation.iteratedDeriv_mul_zero (u := fun a : ℝ ↦ a) (m := m + 1)
    contDiffAt_id ((kHighBranch_analyticAt hK).1.contDiffAt.of_le le_top)
  simp only [fCoeff, uCoeff, map_smul, smul_eq_mul, ← hcomp, hfun]
  rw [← smul_eq_mul, hprod]
  simp only [smul_eq_mul]
  have hsingle : ∀ i ∈ Finset.range (m + 1 + 1), i ≠ m →
      (((m + 1 - i).factorial : ℝ)⁻¹ * iteratedDeriv (m + 1 - i) (fun a : ℝ ↦ a) 0) *
        ((i.factorial : ℝ)⁻¹ * iteratedDeriv i (kHighBranchB K hK) 0) = 0 := by
    intro i hi him
    have hi_le : i ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hid0 : iteratedDeriv (m + 1 - i) (fun a : ℝ ↦ a) (0 : ℝ) = 0 := by
      rcases eq_or_ne (m + 1 - i) 0 with h0 | hne0
      · simp [h0]
      · exact iteratedDeriv_id_of_two_le (n := m + 1 - i) (by omega)
    simp [hid0]
  rw [Finset.sum_eq_single m (fun i hi him ↦ hsingle i hi him)
    (fun hm ↦ absurd (Finset.mem_range.mpr (by omega)) hm)]
  simp [show m + 1 - m = 1 by omega, show (fun a : ℝ ↦ a) = id from rfl]

private lemma sum_Ico_one_of_eq_zero {M : Type*} [AddCommMonoid M] {j : ℕ} (hj : 1 ≤ j)
    {g : ℕ → M} (hg0 : g 0 = 0) (hgj : g j = 0) :
    ∑ i ∈ Finset.range (j + 1), g i = ∑ i ∈ Finset.Ico 1 j, g i := by
  rw [Finset.sum_range_succ, hgj, add_zero, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot hj, hg0, zero_add]

private lemma shiftedLin_uCoeff_eq {K : ℕ} (hK : 4 ≤ K) {j : ℕ} (hj : 1 ≤ j) :
    shiftedLin K (uCoeff hK j) =
      -∑ i ∈ Finset.Ico 1 j,
        (cCoeff hK (j - i) • EvenCircleSobolev.inclusion (by norm_num) (uCoeff hK i) +
          EvenCircleSobolev.inclusion (by norm_num) (uCoeff hK (j - i) * uCoeff hK i)) := by
  have hev : (fun a : ℝ ↦ kawaharaOp K (cKHigh K hK a, uKHigh K hK a)) =ᶠ[𝓝 (0 : ℝ)] 0 :=
    (kHighBranch_solves_kawaharaOp hK).mono fun a ha ↦ ha.1
  have hder0 := Bifurcation.iteratedDeriv_eq_zero_of_eventuallyEq_zero hev j
  have hc_cd : ContDiffAt ℝ j (cKHigh K hK) 0 := (analyticAt_cKHigh hK).contDiffAt.of_le le_top
  have hu_cd : ContDiffAt ℝ j (uKHigh K hK) 0 := (analyticAt_uKHigh hK).contDiffAt.of_le le_top
  let inc := EvenCircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 4)
  have hinc_u : ContDiffAt ℝ j (fun a ↦ inc (uKHigh K hK a)) 0 :=
    (inc.contDiff.contDiffAt).comp 0 hu_cd
  have hmul_cd : ContDiffAt ℝ j (fun a ↦ uKHigh K hK a * uKHigh K hK a) 0 := by
    simpa only [Function.comp_def, EvenCircleSobolev.mulCLM_apply] using
      ((EvenCircleSobolev.mulCLM (s := 4)).contDiff.contDiffAt.comp 0 hu_cd).clm_apply hu_cd
  have hsmul_cd : ContDiffAt ℝ j (fun a ↦ cKHigh K hK a • inc (uKHigh K hK a)) 0 :=
    hc_cd.smul hinc_u
  have hlin_cd : ContDiffAt ℝ j (fun a ↦ kawaharaLin K (uKHigh K hK a)) 0 :=
    ((kawaharaLin K).contDiff.contDiffAt).comp 0 hu_cd
  have hinc_mul_cd : ContDiffAt ℝ j (fun a ↦ inc (uKHigh K hK a * uKHigh K hK a)) 0 :=
    (inc.contDiff.contDiffAt).comp 0 hmul_cd
  have hop_eq : (fun a : ℝ ↦ kawaharaOp K (cKHigh K hK a, uKHigh K hK a)) =
      fun a ↦ (cKHigh K hK a • inc (uKHigh K hK a) + kawaharaLin K (uKHigh K hK a)) +
        inc (uKHigh K hK a * uKHigh K hK a) := by
    ext a; simp [kawaharaOp_apply, inc]
  rw [hop_eq, iteratedDeriv_fun_add (hsmul_cd.add hlin_cd) hinc_mul_cd,
    iteratedDeriv_fun_add hsmul_cd hlin_cd] at hder0
  have h0_scaled := congrArg ((j.factorial : ℝ)⁻¹ • ·) hder0
  rw [smul_zero, smul_add, smul_add] at h0_scaled
  have hinc_uCoeff (i : ℕ) (hi : i ≤ j) :
      (i.factorial : ℝ)⁻¹ • iteratedDeriv i (fun a ↦ inc (uKHigh K hK a)) 0 =
        inc (uCoeff hK i) := by
    rw [Bifurcation.iteratedDeriv_comp_continuousLinearMap inc (hu_cd.of_le (by exact_mod_cast hi)),
      ← map_smul]; rfl
  have h1 : (j.factorial : ℝ)⁻¹ • iteratedDeriv j (fun a ↦ cKHigh K hK a • inc (uKHigh K hK a)) 0 =
      baseSpeed K • inc (uCoeff hK j) +
        ∑ i ∈ Finset.Ico 1 j, cCoeff hK (j - i) • inc (uCoeff hK i) := by
    rw [Bifurcation.iteratedDeriv_smul_zero hc_cd hinc_u]
    have hcongr : ∑ i ∈ Finset.range (j + 1),
        (((j - i).factorial : ℝ)⁻¹ * iteratedDeriv (j - i) (cKHigh K hK) 0) •
          ((i.factorial : ℝ)⁻¹ • iteratedDeriv i (fun a ↦ inc (uKHigh K hK a)) 0) =
        ∑ i ∈ Finset.range (j + 1), cCoeff hK (j - i) • inc (uCoeff hK i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hinc_uCoeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; rfl
    rw [hcongr, Finset.sum_range_succ, Nat.sub_self, cCoeff_zero, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot hj, Nat.sub_zero, uCoeff_zero, map_zero, smul_zero, zero_add]
    abel
  have h2 : (j.factorial : ℝ)⁻¹ • iteratedDeriv j (fun a ↦ kawaharaLin K (uKHigh K hK a)) 0 =
      kawaharaLin K (uCoeff hK j) := by
    rw [Bifurcation.iteratedDeriv_comp_continuousLinearMap (kawaharaLin K) hu_cd, ← map_smul]; rfl
  have h3 : (j.factorial : ℝ)⁻¹ •
      iteratedDeriv j (fun a ↦ inc (uKHigh K hK a * uKHigh K hK a)) 0 =
      ∑ i ∈ Finset.Ico 1 j, inc (uCoeff hK (j - i) * uCoeff hK i) := by
    rw [Bifurcation.iteratedDeriv_comp_continuousLinearMap inc hmul_cd, ← map_smul,
      iteratedDeriv_mul_zero_evenCircleSobolev hu_cd hu_cd, map_sum]
    change ∑ i ∈ Finset.range (j + 1), inc (uCoeff hK (j - i) * uCoeff hK i) = _
    exact sum_Ico_one_of_eq_zero hj (by simp [uCoeff_zero]) (by simp [uCoeff_zero])
  rw [h1, h2, h3] at h0_scaled
  rw [shiftedLin_apply]
  have hsum_eq :
      (baseSpeed K • inc (uCoeff hK j) +
          ∑ i ∈ Finset.Ico 1 j, cCoeff hK (j - i) • inc (uCoeff hK i)) +
        kawaharaLin K (uCoeff hK j) +
        ∑ i ∈ Finset.Ico 1 j, inc (uCoeff hK (j - i) * uCoeff hK i) =
      (baseSpeed K • inc (uCoeff hK j) + kawaharaLin K (uCoeff hK j)) +
        ∑ i ∈ Finset.Ico 1 j,
          (cCoeff hK (j - i) • inc (uCoeff hK i) + inc (uCoeff hK (j - i) * uCoeff hK i)) := by
    rw [Finset.sum_add_distrib]; abel
  rw [hsum_eq] at h0_scaled
  exact eq_neg_of_add_eq_zero_left h0_scaled

private lemma odeHeir_fCoeff {K : ℕ} (hK : 4 ≤ K) {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    shiftedLinSymbol K k * fCoeff hK j k =
      -∑ i ∈ Finset.Ico 1 j,
        (cCoeff hK (j - i) * fCoeff hK i k +
          EvenCircleSobolev.cosCoeffCLM 4 k (uCoeff hK (j - i) * uCoeff hK i)) := by
  have h := congrArg (EvenCircleSobolev.cosCoeffCLM 0 k) (shiftedLin_uCoeff_eq hK hj)
  simpa [fCoeff, map_neg, map_sum, map_add, map_smul, smul_eq_mul] using h

private lemma odeSolv_K {K : ℕ} (hK : 4 ≤ K) {j : ℕ} (hj : 1 ≤ j) :
    ∑ i ∈ Finset.Ico 1 j,
      (cCoeff hK (j - i) * fCoeff hK i K +
        EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK (j - i) * uCoeff hK i)) = 0 := by
  have h := odeHeir_fCoeff hK hj K
  simp only [shiftedLinSymbol_self, zero_mul] at h; linarith

private lemma two_mul_cosCoeffCLM_one_mul {K : ℕ} (hK : 4 ≤ K) {k : ℕ} (hk : 2 ≤ k)
    (v : EvenCircleSobolev 4) :
    2 * EvenCircleSobolev.cosCoeffCLM 4 k (uCoeff hK 1 * v) =
      EvenCircleSobolev.cosCoeffCLM 4 (k - 1) v + EvenCircleSobolev.cosCoeffCLM 4 (k + 1) v := by
  rw [uCoeff_one hK, cosCoeffCLM_cosMode_mul]
  have hk0 : k ≠ 0 := by omega
  have h1k : (1 : ℕ) ≠ k := by omega
  have hnat : ((k : ℤ) - 1).natAbs = k - 1 := by omega
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), ite_eq_right_iff.mpr (fun h ↦ absurd h h1k)]
  simp only [Nat.cast_one, hnat]; ring

private lemma neg_inv_symbol_pair_mul {K : ℕ} (hK : 4 ≤ K) (x : ℝ) :
    (-(shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ -
      (shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹) * x = w210 K * x + (baseSpeed K)⁻¹ * x := by
  rw [← sym_inv_expr_w210 hK]; ring

private lemma fCoeff_two_eq_zero_of_ne {K : ℕ} (hK : 4 ≤ K) {k : ℕ} (hk2 : 2 < k) (hkK : k ≠ K) :
    fCoeff hK 2 k = 0 := by
  have h := odeHeir_fCoeff hK (by norm_num : 1 ≤ 2) k
  rw [Nat.Ico_succ_singleton] at h
  simp only [Finset.sum_singleton, show 2 - 1 = 1 by rfl, cCoeff_one, zero_mul, zero_add,
    uCoeff_one, cosCoeffCLM_cosMode_mul, EvenCircleSobolev.cosCoeffCLM_cosMode, Nat.cast_one] at h
  simp only [show k ≠ 0 by omega, ↓reduceIte, show (1 : ℕ) ≠ k by omega,
    show ((k : ℤ) - 1).natAbs = k - 1 by omega, show k - 1 ≠ 1 by omega,
    show k + 1 ≠ 1 by omega, mul_zero, add_zero, neg_zero] at h
  exact (mul_eq_zero.mp h).resolve_left (shiftedLinSymbol_ne_zero (by omega) (by omega))

private lemma fCoeff_two_zero {K : ℕ} (hK : 4 ≤ K) :
    fCoeff hK 2 0 = -(2 * baseSpeed K)⁻¹ := by
  have h := odeHeir_fCoeff hK (by norm_num : 1 ≤ 2) 0
  rw [Nat.Ico_succ_singleton] at h
  simp only [Finset.sum_singleton, show 2 - 1 = 1 by rfl, cCoeff_one, zero_mul, zero_add,
    uCoeff_one, cosCoeffCLM_cosMode_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
    Nat.one_ne_zero, ↓reduceIte] at h
  have hsym0 : shiftedLinSymbol K ((0 : ℕ) : ℤ) = baseSpeed K := by
    rw [shiftedLinSymbol_def, baseSpeed_eq]; simp
  have hb_pos : 0 < baseSpeed K := baseSpeed_pos (by omega)
  rw [hsym0] at h; field_simp [hb_pos.ne'] at h ⊢; linarith

private lemma fCoeff_two_two {K : ℕ} (hK : 4 ≤ K) :
    fCoeff hK 2 2 = -(2 * shiftedLinSymbol K 2)⁻¹ := by
  have h := odeHeir_fCoeff hK (by norm_num : 1 ≤ 2) 2
  rw [Nat.Ico_succ_singleton] at h
  simp only [Finset.sum_singleton, show 2 - 1 = 1 by rfl, cCoeff_one, zero_mul, zero_add,
    uCoeff_one, cosCoeffCLM_cosMode_mul, EvenCircleSobolev.cosCoeffCLM_cosMode,
    Nat.cast_one, Nat.cast_ofNat] at h
  have hsym2 : shiftedLinSymbol K 2 ≠ 0 := shiftedLinSymbol_ne_zero (by omega) (by omega)
  simp only [show (2 : ℕ) ≠ 0 by norm_num, show (1 : ℕ) ≠ 2 by norm_num,
    show ((2 : ℤ) - 1).natAbs = 1 by norm_num, show (2 + 1 : ℕ) ≠ 1 by norm_num, ↓reduceIte,
    mul_one, mul_zero, add_zero] at h
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hsym2)
  have hi : (2 * shiftedLinSymbol K 2) * (2 * shiftedLinSymbol K 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero (by norm_num) hsym2)
  linear_combination 2 * h + hi

private lemma cosCoeffCLM_K_uCoeff_two_mul {K : ℕ} (hK : 4 ≤ K) {v : EvenCircleSobolev 4}
    (hv_hi : ∀ l > K, EvenCircleSobolev.cosCoeffCLM 4 l v = 0) :
    EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 2 * v) =
      fCoeff hK 2 0 * EvenCircleSobolev.cosCoeffCLM 4 K v +
        (1 / 2 : ℝ) * fCoeff hK 2 2 * EvenCircleSobolev.cosCoeffCLM 4 (K - 2) v +
        fCoeff hK 2 K * EvenCircleSobolev.cosCoeffCLM 4 0 v := by
  rw [EvenCircleSobolev.cosCoeffCLM_of_pos 4 (by omega : 0 < K), EvenCircleSobolev.realCoeff_mul]
  have hswap : (∑' m : ℤ, (uCoeff hK 2).realCoeff ((K : ℤ) - m) * v.realCoeff m) =
      ∑' n : ℤ, (uCoeff hK 2).realCoeff n * v.realCoeff ((K : ℤ) - n) := by
    let e : ℤ ≃ ℤ :=
      { toFun := fun m ↦ (K : ℤ) - m, invFun := fun n ↦ (K : ℤ) - n
        left_inv := fun m ↦ by ring, right_inv := fun n ↦ by ring }
    simpa [e] using e.tsum_eq (fun n ↦ (uCoeff hK 2).realCoeff n * v.realCoeff ((K : ℤ) - n))
  rw [hswap]
  let S : Finset ℤ := {0, 2, -2, (K : ℤ), -(K : ℤ)}
  have hzero : ∀ n : ℤ, n ∉ S →
      (uCoeff hK 2).realCoeff n * v.realCoeff ((K : ℤ) - n) = 0 := by
    intro n hn; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hna : n.natAbs ≠ 0 ∧ n.natAbs ≠ 2 ∧ n.natAbs ≠ K := by omega
    have hu0 : (uCoeff hK 2).realCoeff n = 0 := by
      rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM]; simp only [hn.1, ↓reduceIte]
      rcases eq_or_ne n.natAbs 1 with h1 | h1
      · change fCoeff hK 2 n.natAbs / 2 = 0; rw [h1, fCoeff_one_eq hK 2]; norm_num
      · change fCoeff hK 2 n.natAbs / 2 = 0
        rw [fCoeff_two_eq_zero_of_ne hK (by omega) hna.2.2]; norm_num
    rw [hu0, zero_mul]
  rw [tsum_eq_sum (s := S) hzero]
  have hv_gt : ∀ n : ℕ, K < n → v.realCoeff n = 0 := fun n hn ↦ by
    rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM]; simp [show n ≠ 0 by omega, hv_hi n hn]
  have hvKp2 : v.realCoeff ((K : ℤ) + 2) = 0 := by
    rw [show (K : ℤ) + 2 = ((K + 2 : ℕ) : ℤ) by push_cast; rfl]; exact hv_gt (K + 2) (by omega)
  have hv2K : v.realCoeff ((K : ℤ) + (K : ℤ)) = 0 := by
    rw [show (K : ℤ) + (K : ℤ) = ((K + K : ℕ) : ℤ) by push_cast; rfl]
    exact hv_gt (K + K) (by omega)
  dsimp only [S]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega),
    sub_zero, sub_neg_eq_add, sub_neg_eq_add, hvKp2, hv2K, mul_zero, mul_zero, add_zero, zero_add]
  have hK0 : K ≠ 0 := by omega
  have hu0 : (uCoeff hK 2).realCoeff 0 = fCoeff hK 2 0 := by
    simp [fCoeff, EvenCircleSobolev.cosCoeffCLM_zero]
  have hu2 : (uCoeff hK 2).realCoeff 2 = fCoeff hK 2 2 / 2 := by
    rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM]; simp [fCoeff]
  have huK : (uCoeff hK 2).realCoeff K = fCoeff hK 2 K / 2 := by
    rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM]; simp [hK0, fCoeff]
  have hv0 : v.realCoeff ((K : ℤ) - K) = EvenCircleSobolev.cosCoeffCLM 4 0 v := by
    simp [EvenCircleSobolev.cosCoeffCLM_zero]
  have hvK : v.realCoeff K = EvenCircleSobolev.cosCoeffCLM 4 K v / 2 := by
    rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM]; simp [hK0]
  have hvKm2 : v.realCoeff ((K : ℤ) - 2) = EvenCircleSobolev.cosCoeffCLM 4 (K - 2) v / 2 := by
    rw [EvenCircleSobolev.realCoeff_eq_cosCoeffCLM]
    simp [show (K : ℤ) - 2 ≠ 0 by omega, show ((K : ℤ) - 2).natAbs = K - 2 by omega]
  rw [hu0, hu2, huK, hv0, hvK, hvKm2]; ring

private lemma odeHeir_step_from_below {K : ℕ} (hK : 4 ≤ K) {m k : ℕ} (hm2 : 2 ≤ m)
    (hmK : m ≤ K - 3) (hk_ge : K - 1 ≤ k) (hk_ne : k ≠ K)
    (hih : ∀ i < m, 1 ≤ i → i ≤ K - 3 → (∀ l > i, fCoeff hK i l = 0) ∧ 0 < fCoeff hK i i) :
    shiftedLinSymbol K (k : ℤ) * fCoeff hK (m + 1) k =
      -(EvenCircleSobolev.cosCoeffCLM 4 (k - 1) (uCoeff hK m) +
        EvenCircleSobolev.cosCoeffCLM 4 (k + 1) (uCoeff hK m)) := by
  have h := odeHeir_fCoeff hK (by omega : 1 ≤ m + 1) k
  have hmid0 : ∑ i ∈ Finset.Ico 2 m,
      (cCoeff hK ((m + 1) - i) * fCoeff hK i k +
        EvenCircleSobolev.cosCoeffCLM 4 k (uCoeff hK ((m + 1) - i) * uCoeff hK i)) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
    have hih_i := (hih i hi.2 (by omega) (by omega)).1
    have hih_ji := (hih ((m + 1) - i) (by omega) (by omega) (by omega)).1
    rw [hih_i k (by omega), mul_zero, zero_add]
    exact cosCoeffCLM_mul_eq_zero_of_gt hih_ji hih_i (by omega)
  have hsplit : Finset.Ico 1 (m + 1) = insert 1 (insert m (Finset.Ico 2 m)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), hmid0, add_zero,
    show (m + 1) - 1 = m by omega, show (m + 1) - m = 1 by omega, cCoeff_one, zero_mul,
    (hih 1 hm2 (by norm_num) (by omega)).1 k (by omega), mul_zero, zero_add, zero_add,
    mul_comm (uCoeff hK m) (uCoeff hK 1)] at h
  linarith [two_mul_cosCoeffCLM_one_mul hK (by omega : 2 ≤ k) (uCoeff hK m)]

private lemma fCoeff_step_hi_and_diag_pos {K m : ℕ} (hK : 4 ≤ K) (hm2 : 2 ≤ m) (hmK : m ≤ K - 2)
    (hih : ∀ i < m, 1 ≤ i → i ≤ K - 3 → (∀ l > i, fCoeff hK i l = 0) ∧ 0 < fCoeff hK i i) :
    (∀ k > m, k ≠ K → fCoeff hK m k = 0) ∧ 0 < fCoeff hK m m := by
  have hm1 : 1 ≤ m := by omega
  have hm_lt_K : m < K := by omega
  refine ⟨fun k hkm hkK ↦ ?_, ?_⟩
  · have h := odeHeir_fCoeff hK hm1 k
    have hsum0 : ∑ i ∈ Finset.Ico 1 m,
        (cCoeff hK (m - i) * fCoeff hK i k +
          EvenCircleSobolev.cosCoeffCLM 4 k (uCoeff hK (m - i) * uCoeff hK i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
      have hih_i := (hih i hi.2 hi.1 (by omega)).1
      have hih_ji := (hih (m - i) (by omega) (by omega) (by omega)).1
      rw [hih_i k (by omega), mul_zero, zero_add]
      exact cosCoeffCLM_mul_eq_zero_of_gt hih_ji hih_i (by omega)
    rw [hsum0, neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (shiftedLinSymbol_ne_zero (by omega) (by omega))
  · have h := odeHeir_fCoeff hK hm1 m
    have hsum_pos : 0 < ∑ i ∈ Finset.Ico 1 m,
        (cCoeff hK (m - i) * fCoeff hK i m +
          EvenCircleSobolev.cosCoeffCLM 4 m (uCoeff hK (m - i) * uCoeff hK i)) := by
      refine Finset.sum_pos (fun i hi ↦ ?_) ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, hm2⟩⟩
      rw [Finset.mem_Ico] at hi
      have hih_i := hih i hi.2 hi.1 (by omega)
      have hih_ji := hih (m - i) (by omega) (by omega) (by omega)
      rw [hih_i.1 m hi.2, mul_zero, zero_add]
      have hadd := cosCoeffCLM_add_mul_of_le (s := 4) (by omega : 1 ≤ m - i) hi.1
        hih_ji.1 hih_i.1
      rw [show (m - i) + i = m by omega] at hadd; rw [hadd]
      exact mul_pos (mul_pos (by norm_num) hih_ji.2) hih_i.2
    nlinarith [shiftedLinSymbol_neg hm2 hm_lt_K]

private lemma lemma1_induction {K : ℕ} (hK : 4 ≤ K) :
    ∀ m : ℕ, 1 ≤ m → m ≤ K - 3 →
      (∀ k > m, fCoeff hK m k = 0) ∧ 0 < fCoeff hK m m := by
  intro m hm1 hmK
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm1 with rfl | hm2
    · exact ⟨fun k hk ↦ by simp [fCoeff, uCoeff_one hK, hk.ne'],
        by simp [fCoeff, uCoeff_one hK]⟩
    · obtain ⟨h_hi_ne_K, hmm_pos⟩ := fCoeff_step_hi_and_diag_pos hK hm2 (by omega) ih
      have hK_zero : fCoeff hK m K = 0 := by
        have hsolv := odeSolv_K hK (by omega : 1 ≤ m + 2)
        have h2_le_m : 2 ≤ m := hm2
        have h_Km1 := odeHeir_step_from_below hK h2_le_m hmK (le_refl _) (by omega : K - 1 ≠ K) ih
        have h_Kp1 := odeHeir_step_from_below hK h2_le_m hmK (by omega : K - 1 ≤ K + 1)
          (by omega : K + 1 ≠ K) ih
        have hKm2_z : fCoeff hK m (K - 2) = 0 := h_hi_ne_K (K - 2) (by omega) (by omega)
        have hKp2_z : fCoeff hK m (K + 2) = 0 := h_hi_ne_K (K + 2) (by omega) (by omega)
        change _ = -(fCoeff hK m ((K - 1) - 1) + fCoeff hK m ((K - 1) + 1)) at h_Km1
        change _ = -(fCoeff hK m ((K + 1) - 1) + fCoeff hK m ((K + 1) + 1)) at h_Kp1
        rw [show (K - 1) - 1 = K - 2 by omega, show (K - 1) + 1 = K by omega, hKm2_z,
          zero_add] at h_Km1
        rw [show (K + 1) - 1 = K by omega, show (K + 1) + 1 = K + 2 by omega, hKp2_z,
          add_zero] at h_Kp1
        have hsymKm : shiftedLinSymbol K ((K - 1 : ℕ) : ℤ) ≠ 0 :=
          shiftedLinSymbol_ne_zero (by omega) (by omega)
        have hsymKp : shiftedLinSymbol K ((K + 1 : ℕ) : ℤ) ≠ 0 :=
          shiftedLinSymbol_ne_zero (by omega) (by omega)
        have hf_Km1 : fCoeff hK (m + 1) (K - 1) =
            -(shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ * fCoeff hK m K := by
          field_simp [hsymKm] at h_Km1 ⊢; linarith
        have hf_Kp1 : fCoeff hK (m + 1) (K + 1) =
            -(shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹ * fCoeff hK m K := by
          field_simp [hsymKp] at h_Kp1 ⊢; linarith
        have h_pair1 : 2 * EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 1 * uCoeff hK (m + 1)) =
            (-(shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ -
              (shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹) * fCoeff hK m K := by
          have h2 := two_mul_cosCoeffCLM_one_mul hK (by omega : 2 ≤ K) (uCoeff hK (m + 1))
          change _ = fCoeff hK (m + 1) (K - 1) + fCoeff hK (m + 1) (K + 1) at h2
          rw [h2, hf_Km1, hf_Kp1]; ring
        have hm_hi : ∀ l > K, EvenCircleSobolev.cosCoeffCLM 4 l (uCoeff hK m) = 0 :=
          fun l hl ↦ h_hi_ne_K l (by omega) (by omega)
        rcases eq_or_lt_of_le h2_le_m with hm2_eq | hm3
        · subst hm2_eq
          have hsplit2 : Finset.Ico 1 4 = {1, 2, 3} := by decide
          rw [hsplit2] at hsolv
          simp only [Finset.mem_insert, Finset.mem_singleton, show (1 : ℕ) ≠ 2 by norm_num,
            show (1 : ℕ) ≠ 3 by norm_num, show (2 : ℕ) ≠ 3 by norm_num, or_self,
            not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
            show (2 + 2 - 1 : ℕ) = 3 by rfl, show (2 + 2 - 2 : ℕ) = 2 by rfl,
            show (2 + 2 - 3 : ℕ) = 1 by rfl, cCoeff_one, cCoeff_two, zero_mul, zero_add,
            (ih 1 hm2 (by norm_num) (by omega)).1 K (by omega), mul_zero] at hsolv
          have h22 := cosCoeffCLM_K_uCoeff_two_mul hK hm_hi
          change EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 2 * uCoeff hK 2) =
            fCoeff hK 2 0 * fCoeff hK 2 K + (1 / 2 : ℝ) * fCoeff hK 2 2 * fCoeff hK 2 (K - 2) +
              fCoeff hK 2 K * fCoeff hK 2 0 at h22
          rw [fCoeff_two_zero hK, hKm2_z, mul_zero, add_zero] at h22
          have h22' : EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 2 * uCoeff hK 2) =
              -((baseSpeed K)⁻¹ * fCoeff hK 2 K) := by rw [h22, mul_inv]; ring
          have h31 : EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 3 * uCoeff hK 1) +
              EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 1 * uCoeff hK 3) =
              2 * EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 1 * uCoeff hK 3) := by
            rw [mul_comm (uCoeff hK 3)]; ring
          rw [show (2 + 1 : ℕ) = 3 by rfl] at h_pair1
          have hw' := neg_inv_symbol_pair_mul hK (fCoeff hK 2 K)
          have hcomb : (w210 K - v300 K) * fCoeff hK 2 K = 0 := by
            rw [h22'] at hsolv; rw [sub_mul]; linarith [hsolv, h31, h_pair1, hw']
          exact (mul_eq_zero.mp hcomb).resolve_left (by linarith [v300_sub_w210_pos hK])
        · have houter0 : ∑ i ∈ Finset.Ico 3 m,
              (cCoeff hK ((m + 2) - i) * fCoeff hK i K +
                EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK ((m + 2) - i) * uCoeff hK i)) = 0 := by
            refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
            have hih_i := (ih i (by omega) (by omega) (by omega)).1
            have hih_ji := (ih ((m + 2) - i) (by omega) (by omega) (by omega)).1
            rw [hih_i K (by omega), mul_zero, zero_add]
            exact cosCoeffCLM_mul_eq_zero_of_gt hih_ji hih_i (by omega)
          have hsplit_m : Finset.Ico 1 (m + 2) =
              insert 1 (insert (m + 1) (insert 2 (insert m (Finset.Ico 3 m)))) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hsplit_m, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
            Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), houter0,
            add_zero] at hsolv
          have hu2_K : fCoeff hK 2 K = 0 :=
            (ih 2 (by omega) (by norm_num) (by omega)).1 K (by omega)
          have hu1_K : fCoeff hK 1 K = 0 := (ih 1 hm2 (by norm_num) (by omega)).1 K (by omega)
          have h2m := cosCoeffCLM_K_uCoeff_two_mul hK hm_hi
          change EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 2 * uCoeff hK m) =
            fCoeff hK 2 0 * fCoeff hK m K + (1 / 2 : ℝ) * fCoeff hK 2 2 * fCoeff hK m (K - 2) +
              fCoeff hK 2 K * fCoeff hK m 0 at h2m
          rw [fCoeff_two_zero hK, hu2_K, hKm2_z, mul_zero, zero_mul, add_zero, add_zero] at h2m
          rw [show (m + 2 - 1 : ℕ) = m + 1 by omega, show (m + 2 - (m + 1) : ℕ) = 1 by omega,
            show (m + 2 - 2 : ℕ) = m by omega, show (m + 2 - m : ℕ) = 2 by omega,
            cCoeff_one, cCoeff_two, zero_mul, zero_add, hu1_K, hu2_K,
            mul_comm (uCoeff hK (m + 1)) (uCoeff hK 1), mul_comm (uCoeff hK m) (uCoeff hK 2),
            h2m] at hsolv
          simp only [mul_zero, zero_add] at hsolv
          have h2m_sum : -(2 * baseSpeed K)⁻¹ * fCoeff hK m K +
              -(2 * baseSpeed K)⁻¹ * fCoeff hK m K = -((baseSpeed K)⁻¹ * fCoeff hK m K) := by
            rw [mul_inv]; ring
          have hw' := neg_inv_symbol_pair_mul hK (fCoeff hK m K)
          have hfac : (w210 K - v300 K) * fCoeff hK m K = 0 := by
            rw [sub_mul]; linarith [hsolv, h_pair1, h2m_sum, hw']
          exact (mul_eq_zero.mp hfac).resolve_left (by linarith [v300_sub_w210_pos hK])
      exact ⟨fun k hkm ↦ if hkK : k = K then hkK ▸ hK_zero else h_hi_ne_K k hkm hkK, hmm_pos⟩

private lemma fCoeff_K_sub_one_pair_K {K : ℕ} (hK : 4 ≤ K)
    (hKm2_hi_ne_K : ∀ k > K - 2, k ≠ K → fCoeff hK (K - 2) k = 0)
    (hKm2_pos : 0 < fCoeff hK (K - 2) (K - 2)) :
    ∃ extraKm1 > 0,
      2 * EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 1 * uCoeff hK (K - 1)) =
        extraKm1 + (-(shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ -
          (shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹) * fCoeff hK (K - 2) K := by
  have hind := lemma1_induction hK
  let S_Km1 : ℝ := ∑ i ∈ Finset.Ico 2 (K - 2),
    EvenCircleSobolev.cosCoeffCLM 4 (K - 1) (uCoeff hK ((K - 1) - i) * uCoeff hK i)
  have hS_Km1_nn : 0 ≤ S_Km1 := by
    refine Finset.sum_nonneg fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
    have hih_i := hind i (by omega) (by omega)
    have hih_ji := hind ((K - 1) - i) (by omega) (by omega)
    have hadd := cosCoeffCLM_add_mul_of_le (s := 4) (by omega : 1 ≤ (K - 1) - i)
      (by omega : 1 ≤ i) hih_ji.1 hih_i.1
    rw [show (K - 1) - i + i = K - 1 by omega] at hadd; rw [hadd]
    exact mul_nonneg (mul_nonneg (by norm_num) hih_ji.2.le) hih_i.2.le
  have hsplit : Finset.Ico 1 (K - 1) = insert 1 (insert (K - 2) (Finset.Ico 2 (K - 2))) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  have h_Km1 : shiftedLinSymbol K ((K - 1 : ℕ) : ℤ) * fCoeff hK (K - 1) (K - 1) =
      -(S_Km1 + fCoeff hK (K - 2) (K - 2) + fCoeff hK (K - 2) K) := by
    have h := odeHeir_fCoeff hK (by omega : 1 ≤ K - 1) (K - 1)
    have hlin0 : ∀ i ∈ Finset.Ico 2 (K - 2),
        cCoeff hK ((K - 1) - i) * fCoeff hK i (K - 1) +
          EvenCircleSobolev.cosCoeffCLM 4 (K - 1) (uCoeff hK ((K - 1) - i) * uCoeff hK i) =
        EvenCircleSobolev.cosCoeffCLM 4 (K - 1) (uCoeff hK ((K - 1) - i) * uCoeff hK i) := by
      intro i hi; rw [Finset.mem_Ico] at hi
      rw [(hind i (by omega) (by omega)).1 (K - 1) (by omega), mul_zero, zero_add]
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp),
      Finset.sum_congr rfl hlin0] at h
    have hcov := two_mul_cosCoeffCLM_one_mul hK (by omega : 2 ≤ K - 1) (uCoeff hK (K - 2))
    change _ = fCoeff hK (K - 2) ((K - 1) - 1) + fCoeff hK (K - 2) ((K - 1) + 1) at hcov
    rw [show (K - 1) - 1 = K - 2 by omega, show (K - 1) + 1 = K by omega] at hcov
    rw [show (K - 1) - 1 = K - 2 by omega, show (K - 1) - (K - 2) = 1 by omega, cCoeff_one,
      zero_mul, (hind 1 (by norm_num) (by omega)).1 (K - 1) (by omega), mul_zero, zero_add,
      zero_add, mul_comm (uCoeff hK (K - 2)) (uCoeff hK 1)] at h
    dsimp only [S_Km1]; linarith [h, hcov]
  have h_Kp1 : shiftedLinSymbol K ((K + 1 : ℕ) : ℤ) * fCoeff hK (K - 1) (K + 1) =
      -fCoeff hK (K - 2) K := by
    have h := odeHeir_fCoeff hK (by omega : 1 ≤ K - 1) (K + 1)
    have hmid0 : ∑ i ∈ Finset.Ico 2 (K - 2),
        (cCoeff hK ((K - 1) - i) * fCoeff hK i (K + 1) +
          EvenCircleSobolev.cosCoeffCLM 4 (K + 1) (uCoeff hK ((K - 1) - i) * uCoeff hK i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
      have hih_i := (hind i (by omega) (by omega)).1
      have hih_ji := (hind ((K - 1) - i) (by omega) (by omega)).1
      rw [hih_i (K + 1) (by omega), mul_zero, zero_add]
      exact cosCoeffCLM_mul_eq_zero_of_gt hih_ji hih_i (by omega)
    rw [hsplit, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), hmid0, add_zero,
      show (K - 1) - 1 = K - 2 by omega, show (K - 1) - (K - 2) = 1 by omega, cCoeff_one, zero_mul,
      (hind 1 (by norm_num) (by omega)).1 (K + 1) (by omega), mul_zero, zero_add, zero_add,
      mul_comm (uCoeff hK (K - 2)) (uCoeff hK 1)] at h
    have hcov := two_mul_cosCoeffCLM_one_mul hK (by omega : 2 ≤ K + 1) (uCoeff hK (K - 2))
    change _ = fCoeff hK (K - 2) ((K + 1) - 1) + fCoeff hK (K - 2) ((K + 1) + 1) at hcov
    have hKp2_0 : fCoeff hK (K - 2) (K + 2) = 0 := hKm2_hi_ne_K (K + 2) (by omega) (by omega)
    rw [show (K + 1) - 1 = K by omega, show (K + 1) + 1 = K + 2 by omega, hKp2_0, add_zero] at hcov
    linarith [h, hcov]
  have hsymKm_neg : shiftedLinSymbol K ((K - 1 : ℕ) : ℤ) < 0 :=
    shiftedLinSymbol_neg (by omega) (by omega)
  have hsymKp_pos : 0 < shiftedLinSymbol K ((K + 1 : ℕ) : ℤ) :=
    shiftedLinSymbol_pos_of_gt (by omega) (by omega)
  let extraKm1 : ℝ :=
    -(shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ * (S_Km1 + fCoeff hK (K - 2) (K - 2))
  have hextraKm1_pos : 0 < extraKm1 :=
    mul_pos (neg_pos.mpr (inv_lt_zero.mpr hsymKm_neg)) (by linarith)
  have hf_Km1 : fCoeff hK (K - 1) (K - 1) =
      extraKm1 - (shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ * fCoeff hK (K - 2) K := by
    dsimp only [extraKm1]; apply mul_left_cancel₀ hsymKm_neg.ne
    have hi : shiftedLinSymbol K ((K - 1 : ℕ) : ℤ) *
        (shiftedLinSymbol K ((K - 1 : ℕ) : ℤ))⁻¹ = 1 := mul_inv_cancel₀ hsymKm_neg.ne
    linear_combination h_Km1 + (S_Km1 + fCoeff hK (K - 2) (K - 2) + fCoeff hK (K - 2) K) * hi
  have hf_Kp1 : fCoeff hK (K - 1) (K + 1) =
      -(shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹ * fCoeff hK (K - 2) K := by
    apply mul_left_cancel₀ hsymKp_pos.ne'
    have hi : shiftedLinSymbol K ((K + 1 : ℕ) : ℤ) *
        (shiftedLinSymbol K ((K + 1 : ℕ) : ℤ))⁻¹ = 1 := mul_inv_cancel₀ hsymKp_pos.ne'
    linear_combination h_Kp1 + fCoeff hK (K - 2) K * hi
  refine ⟨extraKm1, hextraKm1_pos, ?_⟩
  have h2 := two_mul_cosCoeffCLM_one_mul hK (by omega : 2 ≤ K) (uCoeff hK (K - 1))
  change _ = fCoeff hK (K - 1) (K - 1) + fCoeff hK (K - 1) (K + 1) at h2
  rw [h2, hf_Km1, hf_Kp1]; ring

private lemma fCoeff_K_sub_two_pos {K : ℕ} (hK : 4 ≤ K) : 0 < fCoeff hK (K - 2) K := by
  have hind := lemma1_induction hK
  obtain ⟨hKm2_hi_ne_K, hKm2_pos⟩ := fCoeff_step_hi_and_diag_pos hK (by omega : 2 ≤ K - 2) le_rfl
    (fun i _ hi1 hi_le ↦ hind i hi1 hi_le)
  obtain ⟨extraKm1, hextraKm1_pos, h_pair1⟩ := fCoeff_K_sub_one_pair_K hK hKm2_hi_ne_K hKm2_pos
  have hsolv := odeSolv_K hK (by omega : 1 ≤ K)
  have hKm2_hi : ∀ l > K, EvenCircleSobolev.cosCoeffCLM 4 l (uCoeff hK (K - 2)) = 0 :=
    fun l hl ↦ hKm2_hi_ne_K l (by omega) (by omega)
  have hmain_pos : ∃ extPos > 0, 0 = extPos + (w210 K - v300 K) * fCoeff hK (K - 2) K := by
    rcases eq_or_lt_of_le hK with rfl | hK5
    · have hsplit4 : Finset.Ico 1 4 = {1, 2, 3} := by decide
      rw [hsplit4] at hsolv
      simp only [Finset.mem_insert, Finset.mem_singleton, show (1 : ℕ) ≠ 2 by norm_num,
        show (1 : ℕ) ≠ 3 by norm_num, show (2 : ℕ) ≠ 3 by norm_num, or_self,
        not_false_eq_true, Finset.sum_insert, Finset.sum_singleton,
        show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl,
        show (4 - 3 : ℕ) = 1 by rfl, cCoeff_one, cCoeff_two, zero_mul, zero_add,
        (hind 1 (by norm_num) (by omega)).1 4 (by omega), mul_zero] at hsolv
      have h22 := cosCoeffCLM_K_uCoeff_two_mul hK hKm2_hi
      change EvenCircleSobolev.cosCoeffCLM 4 4 (uCoeff hK 2 * uCoeff hK 2) =
        fCoeff hK 2 0 * fCoeff hK 2 4 + (1 / 2 : ℝ) * fCoeff hK 2 2 * fCoeff hK 2 (4 - 2) +
          fCoeff hK 2 4 * fCoeff hK 2 0 at h22
      rw [fCoeff_two_zero hK] at h22; nth_rw 1 [fCoeff_two_two hK] at h22
      have hsym2_neg : shiftedLinSymbol 4 2 < 0 := shiftedLinSymbol_neg (by norm_num) (by norm_num)
      have hf2_pos : 0 < (1 / 2 : ℝ) * (-(2 * shiftedLinSymbol 4 2)⁻¹) * fCoeff hK 2 2 :=
        mul_pos (mul_pos (by norm_num) (neg_pos.mpr (inv_lt_zero.mpr (by linarith)))) hKm2_pos
      have h31 : EvenCircleSobolev.cosCoeffCLM 4 4 (uCoeff hK 3 * uCoeff hK 1) +
          EvenCircleSobolev.cosCoeffCLM 4 4 (uCoeff hK 1 * uCoeff hK 3) =
          2 * EvenCircleSobolev.cosCoeffCLM 4 4 (uCoeff hK 1 * uCoeff hK 3) := by
        rw [mul_comm (uCoeff hK 3)]; ring
      rw [h22] at hsolv
      rw [show (4 - 1 : ℕ) = 3 by rfl, show (4 - 2 : ℕ) = 2 by rfl] at h_pair1
      have h22_inv : -(2 * baseSpeed 4)⁻¹ * fCoeff hK 2 4 +
          fCoeff hK 2 4 * -(2 * baseSpeed 4)⁻¹ = -((baseSpeed 4)⁻¹ * fCoeff hK 2 4) := by
        rw [mul_inv]; ring
      have hw' := neg_inv_symbol_pair_mul hK (fCoeff hK 2 4)
      refine ⟨extraKm1 + (1 / 2 : ℝ) * (-(2 * shiftedLinSymbol 4 2)⁻¹) * fCoeff hK 2 2,
        add_pos hextraKm1_pos hf2_pos, ?_⟩
      rw [show (4 - 2 : ℕ) = 2 by rfl, sub_mul]
      linarith [hsolv, h31, h_pair1, h22_inv, hw']
    · have hsplit5 : Finset.Ico 1 K =
          insert 1 (insert (K - 1) (insert 2 (insert (K - 2) (Finset.Ico 3 (K - 2))))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      let S_mid : ℝ := ∑ i ∈ Finset.Ico 3 (K - 2),
        (1 / 2 : ℝ) * fCoeff hK (K - i) (K - i) * fCoeff hK i i
      have hmid_eq : ∑ i ∈ Finset.Ico 3 (K - 2),
          (cCoeff hK (K - i) * fCoeff hK i K +
            EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK (K - i) * uCoeff hK i)) = S_mid := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.mem_Ico] at hi
        have hih_i := hind i (by omega) (by omega)
        have hih_ji := hind (K - i) (by omega) (by omega)
        rw [hih_i.1 K (by omega), mul_zero, zero_add]
        have hadd := cosCoeffCLM_add_mul_of_le (s := 4) (by omega : 1 ≤ K - i)
          (by omega : 1 ≤ i) hih_ji.1 hih_i.1
        rw [show (K - i) + i = K by omega] at hadd; exact hadd
      have hmid_nn : 0 ≤ S_mid :=
        Finset.sum_nonneg fun i hi ↦ by
          rw [Finset.mem_Ico] at hi
          exact mul_nonneg (mul_nonneg (by norm_num) (hind (K - i) (by omega) (by omega)).2.le)
            (hind i (by omega) (by omega)).2.le
      have h2m := cosCoeffCLM_K_uCoeff_two_mul hK hKm2_hi
      change EvenCircleSobolev.cosCoeffCLM 4 K (uCoeff hK 2 * uCoeff hK (K - 2)) =
        fCoeff hK 2 0 * fCoeff hK (K - 2) K +
          (1 / 2 : ℝ) * fCoeff hK 2 2 * fCoeff hK (K - 2) (K - 2) +
          fCoeff hK 2 K * fCoeff hK (K - 2) 0 at h2m
      have hu2_K : fCoeff hK 2 K = 0 := (hind 2 (by norm_num) (by omega)).1 K (by omega)
      have hu1_K : fCoeff hK 1 K = 0 := (hind 1 (by norm_num) (by omega)).1 K (by omega)
      rw [fCoeff_two_zero hK, fCoeff_two_two hK, hu2_K, zero_mul, add_zero] at h2m
      have hsym2_neg : shiftedLinSymbol K 2 < 0 :=
        shiftedLinSymbol_neg (k := 2) (by norm_num) (by linarith [hK5])
      have hf2_pos : 0 < -(2 * shiftedLinSymbol K 2)⁻¹ * fCoeff hK (K - 2) (K - 2) :=
        mul_pos (neg_pos.mpr (inv_lt_zero.mpr (by linarith))) hKm2_pos
      rw [hsplit5, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp), hmid_eq,
        show K - (K - 1) = 1 by omega, show K - (K - 2) = 2 by omega, cCoeff_one, cCoeff_two,
        zero_mul, zero_add, hu1_K, hu2_K, mul_comm (uCoeff hK (K - 1)) (uCoeff hK 1),
        mul_comm (uCoeff hK (K - 2)) (uCoeff hK 2), h2m] at hsolv
      simp only [mul_zero, zero_add] at hsolv
      have h2m_sum : -(2 * baseSpeed K)⁻¹ * fCoeff hK (K - 2) K +
          -(2 * baseSpeed K)⁻¹ * fCoeff hK (K - 2) K =
          -((baseSpeed K)⁻¹ * fCoeff hK (K - 2) K) := by rw [mul_inv]; ring
      have hf2_sum : (1 / 2 : ℝ) * -(2 * shiftedLinSymbol K 2)⁻¹ * fCoeff hK (K - 2) (K - 2) +
          (1 / 2 : ℝ) * -(2 * shiftedLinSymbol K 2)⁻¹ * fCoeff hK (K - 2) (K - 2) =
          -(2 * shiftedLinSymbol K 2)⁻¹ * fCoeff hK (K - 2) (K - 2) := by ring
      have hw' := neg_inv_symbol_pair_mul hK (fCoeff hK (K - 2) K)
      refine ⟨extraKm1 + -(2 * shiftedLinSymbol K 2)⁻¹ * fCoeff hK (K - 2) (K - 2) + S_mid,
        by linarith, ?_⟩
      rw [sub_mul]; linarith [hsolv, h_pair1, h2m_sum, hf2_sum, hw']
  obtain ⟨extPos, hext_pos, h0⟩ := hmain_pos
  nlinarith [v300_sub_w210_pos hK]

/-- For every `K ≥ 4`, the rescaled amplitude branch `kHighBranchB K hK` satisfies
`kHighBranchB K hK =O[𝓝 0] (fun a ↦ a ^ (K - 3))`, has nonzero `(K - 3)`-th derivative at `0`,
and is nonzero on a punctured neighborhood of `0`. -/
theorem kHighBranch_isBigO_and_ne_zero {K : ℕ} (hK : 4 ≤ K) :
    kHighBranchB K hK =O[𝓝 (0 : ℝ)] (fun a : ℝ ↦ a ^ (K - 3)) ∧
      iteratedDeriv (K - 3) (kHighBranchB K hK) 0 ≠ 0 ∧
      ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), kHighBranchB K hK a ≠ 0 := by
  have han : AnalyticAt ℝ (kHighBranchB K hK) 0 := (kHighBranch_analyticAt hK).1
  have hvan : ∀ j < K - 3, iteratedDeriv j (kHighBranchB K hK) 0 = 0 := by
    intro j hj
    have hind := (lemma1_induction hK (j + 1) (by omega) (by omega)).1 K (by omega)
    rw [fCoeff_K_eq_bTilde_deriv hK j] at hind
    exact (mul_eq_zero.mp hind).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr j.factorial_ne_zero))
  have hne : iteratedDeriv (K - 3) (kHighBranchB K hK) 0 ≠ 0 := by
    have hpos := fCoeff_K_sub_two_pos hK
    rw [show K - 2 = (K - 3) + 1 by omega, fCoeff_K_eq_bTilde_deriv hK (K - 3)] at hpos
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨Bifurcation.isBigO_of_iteratedDeriv_lt_eq_zero han hvan, hne,
    han.eventually_ne_zero_of_iteratedDeriv_ne_zero hne⟩

/-- For every `K ≥ 4`, the `K`-th Fourier cosine coefficient of `uKHigh K hK a` is nonzero on a
punctured neighborhood of `0`. -/
theorem kHighBranch_cosCoeff_K_ne_zero {K : ℕ} (hK : 4 ≤ K) :
    ∀ᶠ a : ℝ in 𝓝[≠] (0 : ℝ), EvenCircleSobolev.cosCoeffCLM 4 K (uKHigh K hK a) ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin, (kHighBranch_isBigO_and_ne_zero hK).2.2] with a ha0 hb0
  rw [cosCoeffCLM_K_uKHigh hK a]
  exact mul_ne_zero ha0 hb0

end Lemma1NonDegeneracy

end Papers.arxiv_2411_13508

end
