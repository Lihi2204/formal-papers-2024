module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Yurko, "Global Solution of the
   Inverse Spectral Problem for Differential Operators on a Finite Interval with Complex
   Weights", arXiv:2402.05697 (v1), https://arxiv.org/abs/2402.05697. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_05697.MainEquationTheorem
public import Papers.arxiv_2402_05697.MainEquationBenchmarks
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Remark 3.1 Eq. (3.7) Expanding-Circle Spectral Series and Weighted Reconstruction

This module proves Remark 3.1 Eq. `(3.7)` genuinely from the expanding-circle spectral residue
partial sums equal to `(2πi)⁻¹ ∮_{C(0, r_N²)} mapP0Left L Ltilde μ x`:

1. `contour_integral_mapP0Left_eq_sum_weylRes` and `remark31ResidueSum_eq_contour_integral`:
   exact identification of `(2πi)⁻¹ ∮_{C(0, (P.rSeq N)²)} mapP0Left L Ltilde μ x` with the
   paired Eq. `(3.7)` residue sum `remark31ResidueSum L Ltilde P N x`.
2. `shiftWeightJumpSL` and its exact shifted solutions (`phiLeft`, `phiRight`, `psiRight`,
   `psiLeft`, `weylPhiLeft`, `charDelta`, simple zeros).
3. `shiftWeightJumpSL_remark31ResidueSum_tendsto`: expanding-circle convergence
   `remark31ResidueSum L Lt P N x → -(∫ t in 0..x, L.q t - Lt.q t) / (2 * L.a₁ ^ 2)` on
   `x ∈ (0, 1)` for `(shiftWeightJumpSL c, zeroPotentialJumpSL)`.
4. `repaired_remark_3_1_spectral_recovery` and `counterexample_literal_remark_3_1_missing_weight`:
   spatial differentiability of `remark31SpectralSumLimit` yielding
   `remark31SpectralF L Lt P x := deriv (remark31SpectralSumLimit L Lt P) x`, verifying
   `L.q x = Lt.q x - 2 * L.weightR x * remark31SpectralF L Lt P x` and disproving the literal
   unweighted formula `Lt.q x - 2 * remark31SpectralF L Lt P x = L.q x` at `c = 1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology

namespace Papers.arxiv_2402_05697

/-- Contour-integral representation of `mapP0Left` as the difference of simple Weyl-residue sums
over `charDeltaZeroFinset L R` and `charDeltaZeroFinset Ltilde R`. -/
theorem contour_integral_mapP0Left_eq_sum_weylRes (L Ltilde : JumpSturmLiouville)
    {R : ℝ} (hR : 0 < R)
    (hsph : ∀ z ∈ sphere (0 : ℂ) R, L.charDelta z ≠ 0)
    (hspht : ∀ z ∈ sphere (0 : ℂ) R, Ltilde.charDelta z ≠ 0)
    (hsimple : ∀ z ∈ charDeltaZeroFinset L R, deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ w ∈ charDeltaZeroFinset Ltilde R, deriv Ltilde.charDelta w ≠ 0)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ∮ μ in C(0, R), mapP0Left L Ltilde μ x =
      ∑ z ∈ charDeltaZeroFinset L R, weylRes L z * L.phiLeft z x * Ltilde.phiLeft z x -
        ∑ w ∈ charDeltaZeroFinset Ltilde R,
          weylRes Ltilde w * L.phiLeft w x * Ltilde.phiLeft w x := by
  let fE : ℂ → ℂ := fun μ ↦ entireP0Left L Ltilde μ x
  let N₁ : ℂ → ℂ := fun μ ↦ L.charDeltaZero μ * L.phiLeft μ x * Ltilde.phiLeft μ x
  let N₂ : ℂ → ℂ := fun μ ↦ Ltilde.charDeltaZero μ * L.phiLeft μ x * Ltilde.phiLeft μ x
  have hfE : Differentiable ℂ fE := differentiable_entireP0Left L Ltilde hx hx'
  have hN₁ : Differentiable ℂ N₁ :=
    ((L.differentiable_charDeltaZero.mul (L.differentiable_phiLeft hx)).mul
      (Ltilde.differentiable_phiLeft hx'))
  have hN₂ : Differentiable ℂ N₂ :=
    ((Ltilde.differentiable_charDeltaZero.mul (L.differentiable_phiLeft hx)).mul
      (Ltilde.differentiable_phiLeft hx'))
  have h0_eq : ∮ μ in C(0, R), fE μ = 0 := by
    have hz := circleIntegral_div_entire_eq_sum_simple_residues hfE (differentiable_const (1 : ℂ))
      hR (fun _ _ ↦ one_ne_zero) ∅ (by ext z; simp) (by simp)
    simpa using hz
  have h1_eq := circleIntegral_div_entire_eq_sum_simple_residues hN₁ L.differentiable_charDelta hR
    hsph (charDeltaZeroFinset L R) (coe_charDeltaZeroFinset L hR hsph) hsimple
  have h2_eq := circleIntegral_div_entire_eq_sum_simple_residues hN₂
    Ltilde.differentiable_charDelta hR hspht (charDeltaZeroFinset Ltilde R)
    (coe_charDeltaZeroFinset Ltilde hR hspht) hsimple_tilde
  have hc0 : CircleIntegrable fE 0 R := hfE.continuous.continuousOn.circleIntegrable hR.le
  have hc1 : CircleIntegrable (fun μ ↦ N₁ μ / L.charDelta μ) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact hN₁.continuous.continuousOn.div L.differentiable_charDelta.continuous.continuousOn hsph
  have hc2 : CircleIntegrable (fun μ ↦ N₂ μ / Ltilde.charDelta μ) 0 R := by
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact hN₂.continuous.continuousOn.div Ltilde.differentiable_charDelta.continuous.continuousOn
      hspht
  let G₁ : ℂ → ℂ := fun μ ↦ N₁ μ / L.charDelta μ
  let G₂ : ℂ → ℂ := fun μ ↦ N₂ μ / Ltilde.charDelta μ
  have hc1' : CircleIntegrable G₁ 0 R := hc1
  have hc2' : CircleIntegrable G₂ 0 R := hc2
  have hcongr : (∮ μ in C(0, R), mapP0Left L Ltilde μ x) =
      ∮ μ in C(0, R), (fE + (G₁ - G₂)) μ := by
    refine circleIntegral.integral_congr hR.le fun μ _ ↦ ?_
    rw [mapP0Left_eq_entireP0Left_add L Ltilde μ hx hx', JumpSturmLiouville.weylM_def,
      JumpSturmLiouville.weylM_def]
    dsimp only [fE, G₁, G₂, N₁, N₂, Pi.add_apply, Pi.sub_apply]; ring
  have hadd : (∮ μ in C(0, R), (fE + (G₁ - G₂)) μ) =
      (∮ μ in C(0, R), fE μ) + ∮ μ in C(0, R), (G₁ - G₂) μ :=
    circleIntegral.integral_add hc0 (hc1'.sub hc2')
  have hsub : (∮ μ in C(0, R), (G₁ - G₂) μ) =
      (∮ μ in C(0, R), G₁ μ) - ∮ μ in C(0, R), G₂ μ :=
    circleIntegral.integral_sub hc1' hc2'
  rw [hcongr, hadd, hsub, h0_eq, zero_add, h1_eq, h2_eq]
  have h2pi0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  rw [← mul_sub, inv_mul_cancel_left₀ h2pi0]
  congr 1 <;> refine Finset.sum_congr rfl fun z _ ↦ ?_ <;>
    simp only [N₁, N₂, weylRes_apply] <;> ring

/-- Exact Remark 3.1 Eq. `(3.7)` spectral partial sum over paired eigenvalues inside
`C(0, (P.rSeq N)²)`:
`∑_{k ∈ P.pairFinset N} (M_k φ̃(x, λ_k) φ(x, λ_k) - M̃_k φ̃(x, λ̃_k) φ(x, λ̃_k))`. -/
def remark31ResidueSum (L Ltilde : JumpSturmLiouville) (P : SpectralPairing L Ltilde)
    (N : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ P.pairFinset N,
    (P.Mseq k * Ltilde.phiLeft (P.lam k) x * L.phiLeft (P.lam k) x -
      P.Mtseq k * Ltilde.phiLeft (P.lamt k) x * L.phiLeft (P.lamt k) x)

/-- Expanding-circle limit of the Remark 3.1 Eq. `(3.7)` spectral partial sums as `N → ∞`. -/
def remark31SpectralSumLimit (L Ltilde : JumpSturmLiouville) (P : SpectralPairing L Ltilde)
    (x : ℝ) : ℂ :=
  limUnder atTop fun N : ℕ ↦ remark31ResidueSum L Ltilde P N x

/-- Remark 3.1 Eq. `(3.7)` spectral derivative
`ℱ(x) := d/dx (remark31SpectralSumLimit L Ltilde P x)`. -/
def remark31SpectralF (L Ltilde : JumpSturmLiouville) (P : SpectralPairing L Ltilde)
    (x : ℝ) : ℂ :=
  deriv (remark31SpectralSumLimit L Ltilde P) x

/-- Exact equality between the Eq. `(3.7)` paired spectral residue partial sum `remark31ResidueSum`
and the contour integral `(2πi)⁻¹ ∮_{C(0, (P.rSeq N)²)} mapP0Left L Ltilde μ x` for `N ≥ P.N₀`. -/
theorem remark31ResidueSum_eq_contour_integral (L Ltilde : JumpSturmLiouville)
    (hsimple : ∀ z : ℂ, L.charDelta z = 0 → deriv L.charDelta z ≠ 0)
    (hsimple_tilde : ∀ z : ℂ, Ltilde.charDelta z = 0 → deriv Ltilde.charDelta z ≠ 0)
    (P : SpectralPairing L Ltilde) {N : ℕ} (hN : P.N₀ ≤ N)
    {x : ℝ} (hx : x ∈ Icc 0 L.b) (hx' : x ∈ Icc 0 Ltilde.b) :
    remark31ResidueSum L Ltilde P N x =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ μ in C(0, (P.rSeq N) ^ 2), mapP0Left L Ltilde μ x := by
  have hr_pos : 0 < P.rSeq N := lt_of_lt_of_le zero_lt_one (P.rSeq_ge_one N)
  have hR_pos : 0 < (P.rSeq N) ^ 2 := sq_pos_of_pos hr_pos
  have hsph : ∀ μ ∈ sphere (0 : ℂ) ((P.rSeq N) ^ 2), L.charDelta μ ≠ 0 := by
    intro μ hμ h0
    rw [mem_sphere_zero_iff_norm] at hμ
    let ρ := sqrtUpperHalf μ
    have hρ_sq : ρ ^ 2 = μ := sq_sqrtUpperHalf μ
    have hρ_norm : ‖ρ‖ = P.rSeq N := by
      have hsq : ‖ρ‖ ^ 2 = (P.rSeq N) ^ 2 := by rw [← norm_pow, hρ_sq, hμ]
      nlinarith [norm_nonneg ρ, hr_pos]
    have hoff := (P.rSeq_offSpectrum N ρ hρ_norm).1
    rw [mem_offSpectrumGDelta] at hoff
    have hge := hoff ρ (by rw [hρ_sq]; exact h0)
    rw [sub_self, norm_zero] at hge
    linarith [P.delta_pos]
  have hspht : ∀ μ ∈ sphere (0 : ℂ) ((P.rSeq N) ^ 2), Ltilde.charDelta μ ≠ 0 := by
    intro μ hμ h0
    rw [mem_sphere_zero_iff_norm] at hμ
    let ρ := sqrtUpperHalf μ
    have hρ_sq : ρ ^ 2 = μ := sq_sqrtUpperHalf μ
    have hρ_norm : ‖ρ‖ = P.rSeq N := by
      have hsq : ‖ρ‖ ^ 2 = (P.rSeq N) ^ 2 := by rw [← norm_pow, hρ_sq, hμ]
      nlinarith [norm_nonneg ρ, hr_pos]
    have hoff := (P.rSeq_offSpectrum N ρ hρ_norm).2
    rw [mem_offSpectrumGDelta] at hoff
    have hge := hoff ρ (by rw [hρ_sq]; exact h0)
    rw [sub_self, norm_zero] at hge
    linarith [P.delta_pos]
  have hsimpL : ∀ z ∈ charDeltaZeroFinset L ((P.rSeq N) ^ 2), deriv L.charDelta z ≠ 0 := by
    intro z hz
    rw [mem_charDeltaZeroFinset L hR_pos hsph] at hz
    exact hsimple z hz.2
  have hsimpLt :
      ∀ w ∈ charDeltaZeroFinset Ltilde ((P.rSeq N) ^ 2), deriv Ltilde.charDelta w ≠ 0 := by
    intro w hw
    rw [mem_charDeltaZeroFinset Ltilde hR_pos hspht] at hw
    exact hsimple_tilde w hw.2
  rw [contour_integral_mapP0Left_eq_sum_weylRes L Ltilde hR_pos hsph hspht hsimpL hsimpLt hx hx']
  have hsum1 :
      (∑ z ∈ charDeltaZeroFinset L ((P.rSeq N) ^ 2),
          weylRes L z * L.phiLeft z x * Ltilde.phiLeft z x) =
        ∑ k ∈ P.pairFinset N, P.Mseq k * Ltilde.phiLeft (P.lam k) x * L.phiLeft (P.lam k) x := by
    rw [← P.pairFinset_image_lam N hN, Finset.sum_image (fun a _ b _ hab ↦ P.lam_inj hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [P.Mseq_eq k]; ring
  have hsum2 :
      (∑ w ∈ charDeltaZeroFinset Ltilde ((P.rSeq N) ^ 2),
          weylRes Ltilde w * L.phiLeft w x * Ltilde.phiLeft w x) =
        ∑ k ∈ P.pairFinset N, P.Mtseq k * Ltilde.phiLeft (P.lamt k) x * L.phiLeft (P.lamt k) x := by
    rw [← P.pairFinset_image_lamt N hN, Finset.sum_image (fun a _ b _ hab ↦ P.lamt_inj hab)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [P.Mtseq_eq k]; ring
  rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
  rfl

/-- Weight-shifted regular benchmark operator `L` sharing `(T, b, a₁, a₂, h, H, d₁, d₂)` with
`zeroPotentialJumpSL` and potential `q(x) = c * weightR(x)`. -/
@[expose]
def shiftWeightJumpSL (c : ℂ) : JumpSturmLiouville where
  T := 2
  b := 1
  q := fun x ↦ c * zeroPotentialJumpSL.weightR x
  a₁ := 2 * Complex.I
  a₂ := 1
  h := 0
  H := 0
  d₁ := 1
  d₂ := 0
  hb_pos := by norm_num
  hb_lt := by norm_num
  hq_int := by
    have hL : IntervalIntegrable (fun x ↦ c * zeroPotentialJumpSL.weightR x) volume 0 1 := by
      refine (intervalIntegrable_const (c := c * (2 * Complex.I) ^ 2)).congr_ae ?_
      rw [uIoc_of_le zero_le_one]
      have hne : ∀ᵐ x ∂volume.restrict (Ioc (0 : ℝ) 1), x ≠ (1 : ℝ) := by
        rw [ae_iff]; simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hne] with x hx hx1
      have hxlt : x < zeroPotentialJumpSL.b := by
        rw [zeroPotentialJumpSL_b]; exact lt_of_le_of_ne hx.2 hx1
      rw [zeroPotentialJumpSL.weightR_of_lt hxlt, zeroPotentialJumpSL_a₁]
    have hR : IntervalIntegrable (fun x ↦ c * zeroPotentialJumpSL.weightR x) volume 1 2 := by
      refine (intervalIntegrable_const (c := c * (1 : ℂ) ^ 2)).congr_ae ?_
      rw [uIoc_of_le one_le_two]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      have hxgt : zeroPotentialJumpSL.b < x := by rw [zeroPotentialJumpSL_b]; exact hx.1
      rw [zeroPotentialJumpSL.weightR_of_gt hxgt, zeroPotentialJumpSL_a₂]
    exact hL.trans hR
  ha₁_ne := mul_ne_zero two_ne_zero Complex.I_ne_zero
  ha₂_ne := one_ne_zero
  hd₁_ne := one_ne_zero
  hd₁_arg := hasUpperHalfArg_one

scoped instance instIsRegularShiftWeightJumpSL (c : ℂ) : IsRegularJumpSL (shiftWeightJumpSL c) where
  exists_polar := instIsRegularZeroPotentialJumpSL.exists_polar
  omegaPlus_ne := instIsRegularZeroPotentialJumpSL.omegaPlus_ne
  omegaMinus_ne := instIsRegularZeroPotentialJumpSL.omegaMinus_ne

/-- Exact identity `(shiftWeightJumpSL c).phiLeft lam x = zeroPotentialJumpSL.phiLeft (lam - c) x`
and derivative equality on `[0, 1]`. -/
theorem shiftWeightJumpSL_phiLeft_eq (c lam : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (shiftWeightJumpSL c).phiLeft lam x = zeroPotentialJumpSL.phiLeft (lam - c) x ∧
      (shiftWeightJumpSL c).phiDerivLeft lam x = zeroPotentialJumpSL.phiDerivLeft (lam - c) x := by
  have hsol_orig := (zeroPotentialJumpSL.phi_isJumpODESol (lam - c)).1
  rw [zeroPotentialJumpSL_b] at hsol_orig
  have hsol_shift : IsIntervalODESol (shiftWeightJumpSL c).q (shiftWeightJumpSL c).a₁ lam 0 1
      (zeroPotentialJumpSL.phiLeft (lam - c)) (zeroPotentialJumpSL.phiDerivLeft (lam - c)) := by
    refine ⟨hsol_orig.1, hsol_orig.2.1, hsol_orig.2.2.1, fun t ht ↦ ?_⟩
    rw [hsol_orig.2.2.2 t ht]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with s hs1 hs
    rw [uIoc_of_le ht.1] at hs
    have hslt : s < zeroPotentialJumpSL.b := by
      rw [zeroPotentialJumpSL_b]; exact lt_of_le_of_ne (le_trans hs.2 ht.2) hs1
    simp only [shiftWeightJumpSL, zeroPotentialJumpSL_q, zeroPotentialJumpSL.weightR_of_lt hslt,
      zeroPotentialJumpSL_a₁]
    ring
  have huniq := intervalODESol_unique_forward (by norm_num : (0 : ℝ) ≤ 1)
    (by simpa [shiftWeightJumpSL] using (shiftWeightJumpSL c).hq_int_left)
    ((shiftWeightJumpSL c).phi_isJumpODESol lam).1 hsol_shift
    (by simp [JumpSturmLiouville.phiLeft_zero, zeroPotentialJumpSL.phiLeft_zero])
    (by simp [JumpSturmLiouville.phiDerivLeft_zero, zeroPotentialJumpSL.phiDerivLeft_zero,
      shiftWeightJumpSL, zeroPotentialJumpSL_h])
  exact huniq x hx

/-- Exact identity `(shiftWeightJumpSL c).phiRight lam x = zeroPotentialJumpSL.phiRight (lam - c) x`
and derivative equality on `[1, 2]`. -/
theorem shiftWeightJumpSL_phiRight_eq (c lam : ℂ) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    (shiftWeightJumpSL c).phiRight lam x = zeroPotentialJumpSL.phiRight (lam - c) x ∧
      (shiftWeightJumpSL c).phiDerivRight lam x =
        zeroPotentialJumpSL.phiDerivRight (lam - c) x := by
  have hsol_orig := (zeroPotentialJumpSL.phi_isJumpODESol (lam - c)).2.1
  rw [zeroPotentialJumpSL_b, zeroPotentialJumpSL_T] at hsol_orig
  have hsol_shift : IsIntervalODESol (shiftWeightJumpSL c).q (shiftWeightJumpSL c).a₂ lam 1 2
      (zeroPotentialJumpSL.phiRight (lam - c)) (zeroPotentialJumpSL.phiDerivRight (lam - c)) := by
    refine ⟨hsol_orig.1, hsol_orig.2.1, hsol_orig.2.2.1, fun t ht ↦ ?_⟩
    rw [hsol_orig.2.2.2 t ht]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    have hsgt : zeroPotentialJumpSL.b < s := by rw [zeroPotentialJumpSL_b]; exact hs.1
    simp only [shiftWeightJumpSL, zeroPotentialJumpSL_q, zeroPotentialJumpSL.weightR_of_gt hsgt,
      zeroPotentialJumpSL_a₂]
    ring
  have hb_left := shiftWeightJumpSL_phiLeft_eq c lam (right_mem_Icc.mpr zero_le_one)
  have h1 : (shiftWeightJumpSL c).phiRight lam 1 = zeroPotentialJumpSL.phiRight (lam - c) 1 := by
    change (shiftWeightJumpSL c).phiRight lam (shiftWeightJumpSL c).b = _
    rw [(shiftWeightJumpSL c).phiRight_b]
    conv_rhs => rw [← zeroPotentialJumpSL_b, zeroPotentialJumpSL.phiRight_b, zeroPotentialJumpSL_b]
    change (shiftWeightJumpSL c).d₁ * (shiftWeightJumpSL c).phiLeft lam 1 =
      zeroPotentialJumpSL.d₁ * zeroPotentialJumpSL.phiLeft (lam - c) 1
    rw [show (shiftWeightJumpSL c).d₁ = 1 from rfl, zeroPotentialJumpSL_d₁, hb_left.1]
  have h1' : (shiftWeightJumpSL c).phiDerivRight lam 1 =
      zeroPotentialJumpSL.phiDerivRight (lam - c) 1 := by
    change (shiftWeightJumpSL c).phiDerivRight lam (shiftWeightJumpSL c).b = _
    rw [(shiftWeightJumpSL c).phiDerivRight_b]
    conv_rhs =>
      rw [← zeroPotentialJumpSL_b, zeroPotentialJumpSL.phiDerivRight_b, zeroPotentialJumpSL_b]
    change (shiftWeightJumpSL c).phiDerivLeft lam 1 / (shiftWeightJumpSL c).d₁ +
        (shiftWeightJumpSL c).d₂ * (shiftWeightJumpSL c).phiLeft lam 1 =
      zeroPotentialJumpSL.phiDerivLeft (lam - c) 1 / zeroPotentialJumpSL.d₁ +
        zeroPotentialJumpSL.d₂ * zeroPotentialJumpSL.phiLeft (lam - c) 1
    rw [show (shiftWeightJumpSL c).d₁ = 1 from rfl, show (shiftWeightJumpSL c).d₂ = 0 from rfl,
      zeroPotentialJumpSL_d₁, zeroPotentialJumpSL_d₂, hb_left.1, hb_left.2]
  have huniq := intervalODESol_unique_forward (by norm_num : (1 : ℝ) ≤ 2)
    (by simpa [shiftWeightJumpSL] using (shiftWeightJumpSL c).hq_int_right)
    ((shiftWeightJumpSL c).phi_isJumpODESol lam).2.1 hsol_shift h1 h1'
  exact huniq x hx

/-- Exact spectral shift
`(shiftWeightJumpSL c).charDelta lam = zeroPotentialJumpSL.charDelta (lam - c)`. -/
theorem shiftWeightJumpSL_charDelta_eq (c lam : ℂ) :
    (shiftWeightJumpSL c).charDelta lam = zeroPotentialJumpSL.charDelta (lam - c) := by
  have h2 := shiftWeightJumpSL_phiRight_eq c lam (right_mem_Icc.mpr one_le_two)
  rw [(shiftWeightJumpSL c).charDelta_eq_neg_boundaryV,
    zeroPotentialJumpSL.charDelta_eq_neg_boundaryV, JumpSturmLiouville.boundaryV_apply,
    JumpSturmLiouville.boundaryV_apply]
  change -((shiftWeightJumpSL c).phiDerivRight lam 2 +
      (shiftWeightJumpSL c).H * (shiftWeightJumpSL c).phiRight lam 2) =
    -(zeroPotentialJumpSL.phiDerivRight (lam - c) zeroPotentialJumpSL.T +
      zeroPotentialJumpSL.H * zeroPotentialJumpSL.phiRight (lam - c) zeroPotentialJumpSL.T)
  rw [zeroPotentialJumpSL_T, zeroPotentialJumpSL_H,
    show (shiftWeightJumpSL c).H = 0 from rfl, h2.1, h2.2]

/-- Every eigenvalue of `shiftWeightJumpSL c` is simple. -/
theorem shiftWeightJumpSL_simple_zeros (c : ℂ) :
    ∀ lam : ℂ, (shiftWeightJumpSL c).charDelta lam = 0 →
      deriv (shiftWeightJumpSL c).charDelta lam ≠ 0 := by
  intro lam hlam
  rw [shiftWeightJumpSL_charDelta_eq] at hlam
  have hfn : (shiftWeightJumpSL c).charDelta = fun z ↦ zeroPotentialJumpSL.charDelta (z - c) :=
    funext (shiftWeightJumpSL_charDelta_eq c)
  have hderiv : HasDerivAt (shiftWeightJumpSL c).charDelta
      (deriv zeroPotentialJumpSL.charDelta (lam - c)) lam := by
    rw [hfn]
    exact (zeroPotentialJumpSL.differentiable_charDelta (lam - c)).hasDerivAt.comp_sub_const lam c
  rw [hderiv.deriv]
  exact zeroPotentialJumpSL_simple_zeros (lam - c) hlam

private lemma shiftWeightJumpSL_psiRight_eq (c lam : ℂ) {x : ℝ} (hx : x ∈ Icc (1 : ℝ) 2) :
    (shiftWeightJumpSL c).psiRight lam x = zeroPotentialJumpSL.psiRight (lam - c) x ∧
      (shiftWeightJumpSL c).psiDerivRight lam x =
        zeroPotentialJumpSL.psiDerivRight (lam - c) x := by
  have hsol_orig := (zeroPotentialJumpSL.psi_isJumpODESol (lam - c)).2.1
  rw [zeroPotentialJumpSL_b, zeroPotentialJumpSL_T] at hsol_orig
  have hsol_shift : IsIntervalODESol (shiftWeightJumpSL c).q (shiftWeightJumpSL c).a₂ lam 1 2
      (zeroPotentialJumpSL.psiRight (lam - c)) (zeroPotentialJumpSL.psiDerivRight (lam - c)) := by
    refine ⟨hsol_orig.1, hsol_orig.2.1, hsol_orig.2.2.1, fun t ht ↦ ?_⟩
    rw [hsol_orig.2.2.2 t ht]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs
    have hsgt : zeroPotentialJumpSL.b < s := by rw [zeroPotentialJumpSL_b]; exact hs.1
    simp only [shiftWeightJumpSL, zeroPotentialJumpSL_q, zeroPotentialJumpSL.weightR_of_gt hsgt,
      zeroPotentialJumpSL_a₂]
    ring
  have h2 : (shiftWeightJumpSL c).psiRight lam 2 = zeroPotentialJumpSL.psiRight (lam - c) 2 := by
    change (shiftWeightJumpSL c).psiRight lam (shiftWeightJumpSL c).T = _
    rw [(shiftWeightJumpSL c).psiRight_T]
    conv_rhs => rw [← zeroPotentialJumpSL_T, zeroPotentialJumpSL.psiRight_T]
  have h2' : (shiftWeightJumpSL c).psiDerivRight lam 2 =
      zeroPotentialJumpSL.psiDerivRight (lam - c) 2 := by
    change (shiftWeightJumpSL c).psiDerivRight lam (shiftWeightJumpSL c).T = _
    rw [(shiftWeightJumpSL c).psiDerivRight_T]
    conv_rhs => rw [← zeroPotentialJumpSL_T, zeroPotentialJumpSL.psiDerivRight_T]
    simp [shiftWeightJumpSL, zeroPotentialJumpSL_H]
  have huniq := intervalODESol_unique_backward (by norm_num : (1 : ℝ) ≤ 2)
    (by simpa [shiftWeightJumpSL] using (shiftWeightJumpSL c).hq_int_right)
    ((shiftWeightJumpSL c).psi_isJumpODESol lam).2.1 hsol_shift h2 h2'
  exact huniq x hx

private lemma shiftWeightJumpSL_psiLeft_eq (c lam : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (shiftWeightJumpSL c).psiLeft lam x = zeroPotentialJumpSL.psiLeft (lam - c) x ∧
      (shiftWeightJumpSL c).psiDerivLeft lam x =
        zeroPotentialJumpSL.psiDerivLeft (lam - c) x := by
  have hsol_orig := (zeroPotentialJumpSL.psi_isJumpODESol (lam - c)).1
  rw [zeroPotentialJumpSL_b] at hsol_orig
  have hsol_shift : IsIntervalODESol (shiftWeightJumpSL c).q (shiftWeightJumpSL c).a₁ lam 0 1
      (zeroPotentialJumpSL.psiLeft (lam - c)) (zeroPotentialJumpSL.psiDerivLeft (lam - c)) := by
    refine ⟨hsol_orig.1, hsol_orig.2.1, hsol_orig.2.2.1, fun t ht ↦ ?_⟩
    rw [hsol_orig.2.2.2 t ht]
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ s ∂volume, s ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with s hs1 hs
    rw [uIoc_of_le ht.1] at hs
    have hslt : s < zeroPotentialJumpSL.b := by
      rw [zeroPotentialJumpSL_b]; exact lt_of_le_of_ne (le_trans hs.2 ht.2) hs1
    simp only [shiftWeightJumpSL, zeroPotentialJumpSL_q, zeroPotentialJumpSL.weightR_of_lt hslt,
      zeroPotentialJumpSL_a₁]
    ring
  have hb_right := shiftWeightJumpSL_psiRight_eq c lam (left_mem_Icc.mpr one_le_two)
  have h1 : (shiftWeightJumpSL c).psiLeft lam 1 = zeroPotentialJumpSL.psiLeft (lam - c) 1 := by
    change (shiftWeightJumpSL c).psiLeft lam (shiftWeightJumpSL c).b = _
    rw [(shiftWeightJumpSL c).psiLeft_b]
    conv_rhs => rw [← zeroPotentialJumpSL_b, zeroPotentialJumpSL.psiLeft_b, zeroPotentialJumpSL_b]
    rw [show (shiftWeightJumpSL c).b = 1 from rfl, show (shiftWeightJumpSL c).d₁ = 1 from rfl,
      zeroPotentialJumpSL_d₁, hb_right.1]
  have h1' : (shiftWeightJumpSL c).psiDerivLeft lam 1 =
      zeroPotentialJumpSL.psiDerivLeft (lam - c) 1 := by
    change (shiftWeightJumpSL c).psiDerivLeft lam (shiftWeightJumpSL c).b = _
    rw [(shiftWeightJumpSL c).psiDerivLeft_b]
    conv_rhs =>
      rw [← zeroPotentialJumpSL_b, zeroPotentialJumpSL.psiDerivLeft_b, zeroPotentialJumpSL_b]
    rw [show (shiftWeightJumpSL c).b = 1 from rfl, show (shiftWeightJumpSL c).d₁ = 1 from rfl,
      show (shiftWeightJumpSL c).d₂ = 0 from rfl, zeroPotentialJumpSL_d₁, zeroPotentialJumpSL_d₂,
      hb_right.1, hb_right.2]
  have huniq := intervalODESol_unique_backward (by norm_num : (0 : ℝ) ≤ 1)
    (by simpa [shiftWeightJumpSL] using (shiftWeightJumpSL c).hq_int_left)
    ((shiftWeightJumpSL c).psi_isJumpODESol lam).1 hsol_shift h1 h1'
  exact huniq x hx

private lemma shiftWeightJumpSL_weylPhiLeft_eq (c : ℂ) {lam : ℂ}
    (hΔ : (shiftWeightJumpSL c).charDelta lam ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (shiftWeightJumpSL c).weylPhiLeft lam x = zeroPotentialJumpSL.weylPhiLeft (lam - c) x := by
  have hΔ' : zeroPotentialJumpSL.charDelta (lam - c) ≠ 0 := by
    rwa [← shiftWeightJumpSL_charDelta_eq c lam]
  have hx1 : x ∈ Icc 0 (shiftWeightJumpSL c).b := hx
  have hx2 : x ∈ Icc 0 zeroPotentialJumpSL.b := by simpa [zeroPotentialJumpSL_b] using hx
  rw [(((shiftWeightJumpSL c).weylPhi_eq_psi_div hΔ).1 x hx1).1,
    ((zeroPotentialJumpSL.weylPhi_eq_psi_div hΔ').1 x hx2).1,
    (shiftWeightJumpSL_psiLeft_eq c lam hx).1, shiftWeightJumpSL_charDelta_eq c lam]

private def zeroPotTailCoeff (z : ℂ) : ℂ :=
  (2 * Complex.cos z + Complex.sin z) * Complex.exp (-2 * z) /
    (2 * zeroPotentialJumpSL.charDelta (z ^ 2))

private lemma zeroPotentialJumpSL_weylPhiLeft_decomp {z : ℂ} (hz : z ≠ 0)
    (hΔ : zeroPotentialJumpSL.charDelta (z ^ 2) ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    zeroPotentialJumpSL.weylPhiLeft (z ^ 2) x =
      -(2 * z)⁻¹ * Complex.exp (-2 * z * (x : ℂ)) +
        zeroPotTailCoeff z * Complex.cosh (2 * z * (x : ℂ)) := by
  have hx' : x ∈ Icc 0 zeroPotentialJumpSL.b := by simpa [zeroPotentialJumpSL_b] using hx
  rw [((zeroPotentialJumpSL.weylPhi_eq_psi_div hΔ).1 x hx').1,
    (zeroPotentialJumpSL_psiLeft_eq z hx).1]
  dsimp only [zeroPotTailCoeff]
  have hΔeq := zeroPotentialJumpSL_charDelta_eq z
  set u : ℂ := 2 * z
  set v : ℂ := 2 * z * (x : ℂ)
  have huv : 2 * z * ((1 - x : ℝ) : ℂ) = u - v := by
    dsimp only [u, v]; push_cast; ring
  have hexp_u : Complex.exp (-u) = Complex.cosh u - Complex.sinh u := by
    rw [Complex.cosh, Complex.sinh]; ring
  have hexp_v : Complex.exp (-v) = Complex.cosh v - Complex.sinh v := by
    rw [Complex.cosh, Complex.sinh]; ring
  rw [huv, Complex.cosh_sub, Complex.sinh_sub, show (-2 * z) = -u by ring,
    show (-u * (x : ℂ)) = -v by dsimp only [u, v]; ring, hexp_u, hexp_v]
  have hu0 : u ≠ 0 := mul_ne_zero two_ne_zero hz
  field_simp [hΔ, hu0]
  rw [hΔeq]
  dsimp only [u]
  ring

private lemma norm_sub_le_of_ball_bound_on {g : ℂ → ℂ} {w₀ w₁ : ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : ∀ z ∈ closedBall w₀ R, DifferentiableAt ℂ g z)
    (hw₁ : w₁ ∈ closedBall w₀ (R / 2))
    (hbound : ∀ z ∈ closedBall w₀ R, ‖g z‖ ≤ M) :
    ‖g w₁ - g w₀‖ ≤ (2 * M / R) * ‖w₁ - w₀‖ := by
  have hderiv_bound : ∀ z ∈ closedBall w₀ (R / 2), ‖deriv g z‖ ≤ 2 * M / R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    have hsub : closedBall z (R / 2) ⊆ closedBall w₀ R := by
      intro ζ hζ
      rw [mem_closedBall, dist_eq_norm] at hζ ⊢
      have htri : ‖ζ - w₀‖ ≤ ‖ζ - z‖ + ‖z - w₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ζ - z) (z - w₀)
      linarith
    have hdiff : DifferentiableOn ℂ g (closedBall z (R / 2)) :=
      fun ζ hζ ↦ (hg ζ (hsub hζ)).differentiableWithinAt
    have hc_eq : deriv g z =
        (2 * ↑Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(z, R / 2), (1 / (ζ - z) ^ 2) • g ζ := by
      have hcif := hdiff.deriv_eq_smul_circleIntegral (half_pos hR)
      have hne : (2 * ↑Real.pi * I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      rw [hcif, smul_smul, inv_mul_cancel₀ hne, one_smul]
    have hint_le : ‖(2 * ↑Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(z, R / 2), (1 / (ζ - z) ^ 2) • g ζ‖ ≤
        (R / 2) * (M / (R / 2) ^ 2) := by
      refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (half_pos hR).le
        fun ζ hζ ↦ ?_
      have hζ_norm : ‖ζ - z‖ = R / 2 := mem_sphere_iff_norm.mp hζ
      have hζ_mem : ζ ∈ closedBall w₀ R := hsub (mem_closedBall_iff_norm.mpr hζ_norm.le)
      rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hζ_norm, one_div]
      calc ((R / 2) ^ 2)⁻¹ * ‖g ζ‖ ≤ ((R / 2) ^ 2)⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hbound ζ hζ_mem) (by positivity)
        _ = M / (R / 2) ^ 2 := (div_eq_inv_mul _ _).symm
    rw [hc_eq]
    calc ‖(2 * ↑Real.pi * I : ℂ)⁻¹ • ∮ ζ in C(z, R / 2), (1 / (ζ - z) ^ 2) • g ζ‖
        ≤ (R / 2) * (M / (R / 2) ^ 2) := hint_le
      _ = 2 * M / R := by field_simp [hR.ne']
  let γ : ℝ → ℂ := fun t ↦ w₀ + (t : ℂ) * (w₁ - w₀)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closedBall w₀ (R / 2) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm]
    dsimp only [γ]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    rw [mem_closedBall, dist_eq_norm] at hw₁
    nlinarith [ht.2, norm_nonneg (w₁ - w₀)]
  have hsub_ball : closedBall w₀ (R / 2) ⊆ closedBall w₀ R :=
    closedBall_subset_closedBall (by linarith)
  have hhasDeriv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ g (γ s)) (deriv g (γ t) * (w₁ - w₀)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hγ_deriv : HasDerivAt γ (w₁ - w₀) t := by
      have hid := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (w₁ - w₀)
      have hid' := hid.const_add w₀
      dsimp only [γ]
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul] using hid'
    exact ((hg (γ t) (hsub_ball (hγ_mem t ht))).hasDerivAt.scomp t hγ_deriv).congr_deriv
      (by rw [smul_eq_mul, mul_comm])
  have hcont : ContinuousOn (fun t : ℝ ↦ deriv g (γ t) * (w₁ - w₀)) (uIcc (0 : ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    have hcont_g : ContinuousOn (fun z ↦ deriv g z) (ball w₀ R) :=
      (DifferentiableOn.deriv
        (fun z hz ↦ (hg z (ball_subset_closedBall hz)).differentiableWithinAt)
        isOpen_ball).continuousOn
    have hγ_ball : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ ball w₀ R := fun t ht ↦
      closedBall_subset_ball (by linarith) (hγ_mem t ht)
    have hγ_cont : Continuous γ :=
      continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
    exact (hcont_g.comp hγ_cont.continuousOn hγ_ball).mul continuousOn_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hhasDeriv hcont.intervalIntegrable
  have heq : g w₁ - g w₀ = ∫ t in (0 : ℝ)..1, deriv g (γ t) * (w₁ - w₀) := by
    have h1 : g (γ 1) = g w₁ := by simp [γ]
    have h0 : g (γ 0) = g w₀ := by simp [γ]
    rw [← h1, ← h0]
    exact hftc.symm
  rw [heq]
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ ↦ deriv g (γ t) * (w₁ - w₀)) (a := (0 : ℝ)) (b := 1)
    (C := (2 * M / R) * ‖w₁ - w₀‖) fun t ht ↦ ?_
  · simpa using hint
  · rw [uIoc_of_le zero_le_one] at ht
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hderiv_bound (γ t) (hγ_mem t ht_icc)) (norm_nonneg _)

private lemma norm_cos_le_exp_abs_im (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  rw [Complex.cos, _root_.add_div]
  have h1 : ‖Complex.exp (z * Complex.I) / 2‖ = Real.exp (-z.im) / 2 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_exp, Complex.mul_I_re]
  have h2 : ‖Complex.exp (-z * Complex.I) / 2‖ = Real.exp z.im / 2 := by
    rw [norm_div, Complex.norm_ofNat, Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re,
      neg_neg]
  calc ‖Complex.exp (z * Complex.I) / 2 + Complex.exp (-z * Complex.I) / 2‖
      ≤ ‖Complex.exp (z * Complex.I) / 2‖ + ‖Complex.exp (-z * Complex.I) / 2‖ := norm_add_le _ _
    _ = Real.exp (-z.im) / 2 + Real.exp z.im / 2 := by rw [h1, h2]
    _ ≤ Real.exp |z.im| / 2 + Real.exp |z.im| / 2 :=
        add_le_add (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_abs z.im))
            two_pos.le)
          (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (le_abs_self z.im)) two_pos.le)
    _ = Real.exp |z.im| := by ring

private lemma norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h1 : ‖Complex.exp (-z * Complex.I)‖ = Real.exp z.im := by
    rw [Complex.norm_exp, neg_mul, Complex.neg_re, Complex.mul_I_re, neg_neg]
  have h2 : ‖Complex.exp (z * Complex.I)‖ = Real.exp (-z.im) := by
    rw [Complex.norm_exp, Complex.mul_I_re]
  rw [norm_div, Complex.norm_ofNat]
  calc ‖(Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I‖ / 2
      = ‖Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)‖ / 2 := by
        rw [norm_mul, Complex.norm_I, mul_one]
    _ ≤ (‖Complex.exp (-z * Complex.I)‖ + ‖Complex.exp (z * Complex.I)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_sub_le _ _) two_pos.le
    _ = (Real.exp z.im + Real.exp (-z.im)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.im| + Real.exp |z.im|) / 2 :=
        div_le_div_of_nonneg_right (add_le_add (Real.exp_le_exp.mpr (le_abs_self z.im))
          (Real.exp_le_exp.mpr (neg_le_abs z.im))) two_pos.le
    _ = Real.exp |z.im| := by ring

private lemma norm_cosh_le_exp_abs_re (z : ℂ) : ‖Complex.cosh z‖ ≤ Real.exp |z.re| := by
  rw [Complex.cosh]
  have h1 : ‖Complex.exp z‖ = Real.exp z.re := Complex.norm_exp z
  have h2 : ‖Complex.exp (-z)‖ = Real.exp (-z.re) := by rw [Complex.norm_exp, Complex.neg_re]
  rw [norm_div, Complex.norm_ofNat]
  calc ‖Complex.exp z + Complex.exp (-z)‖ / 2
      ≤ (‖Complex.exp z‖ + ‖Complex.exp (-z)‖) / 2 :=
        div_le_div_of_nonneg_right (norm_add_le _ _) two_pos.le
    _ = (Real.exp z.re + Real.exp (-z.re)) / 2 := by rw [h1, h2]
    _ ≤ (Real.exp |z.re| + Real.exp |z.re|) / 2 :=
        div_le_div_of_nonneg_right (add_le_add (Real.exp_le_exp.mpr (le_abs_self z.re))
          (Real.exp_le_exp.mpr (neg_le_abs z.re))) two_pos.le
    _ = Real.exp |z.re| := by ring

private lemma complex_sqrt_one_add_spec {u : ℂ} (hu : ‖u‖ ≤ 1 / 2) :
    let s := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + u))
    s ^ 2 = 1 + u ∧ ‖s - 1‖ ≤ ‖u‖ := by
  intro s
  have hre_ge : (1 / 2 : ℝ) ≤ (1 + u).re := by
    have hab := (Complex.abs_re_le_norm u).trans hu
    rw [Complex.add_re, Complex.one_re]
    linarith [neg_abs_le u.re]
  have hre_pos : 0 < (1 + u).re := by linarith
  have hne : 1 + u ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos
  have hsq : s ^ 2 = 1 + u := by
    dsimp only [s]
    rw [sq, ← Complex.exp_add]
    have h2 : (1 / 2 : ℂ) * Complex.log (1 + u) + (1 / 2 : ℂ) * Complex.log (1 + u) =
        Complex.log (1 + u) := by ring
    rw [h2, Complex.exp_log hne]
  have hcos_arg : 0 < Real.cos (Complex.arg (1 + u)) := by
    rw [Complex.cos_arg hne]
    exact div_pos hre_pos (norm_pos_iff.mpr hne)
  have harg_bd : |Complex.arg (1 + u)| < Real.pi / 2 := by
    rw [abs_lt]
    have hlo : -Real.pi ≤ Complex.arg (1 + u) := Complex.neg_pi_lt_arg (1 + u) |>.le
    have hhi : Complex.arg (1 + u) ≤ Real.pi := Complex.arg_le_pi (1 + u)
    refine ⟨?_, ?_⟩
    · by_contra hnot
      push Not at hnot
      have hmem : Complex.arg (1 + u) + Real.pi ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [Real.pi_pos]
      have h0 : 0 ≤ Real.cos (Complex.arg (1 + u) + Real.pi) := Real.cos_nonneg_of_mem_Icc hmem
      rw [Real.cos_add_pi] at h0
      linarith
    · by_contra hnot
      push Not at hnot
      have hmem : Real.pi - Complex.arg (1 + u) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
        constructor <;> linarith [Real.pi_pos]
      have h0 : 0 ≤ Real.cos (Real.pi - Complex.arg (1 + u)) := Real.cos_nonneg_of_mem_Icc hmem
      rw [Real.cos_pi_sub] at h0
      linarith
  have hs_re : 0 < s.re := by
    dsimp only [s]
    rw [Complex.exp_re]
    have him : ((1 / 2 : ℂ) * Complex.log (1 + u)).im = (1 / 2 : ℝ) * Complex.arg (1 + u) := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul,
        Complex.log_im]
    rw [him]
    have hmem : (1 / 2 : ℝ) * Complex.arg (1 + u) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      rw [abs_lt] at harg_bd
      constructor <;> linarith [Real.pi_pos]
    exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo hmem)
  have hs1 : 1 ≤ ‖s + 1‖ := by
    have hre1 : (1 : ℝ) ≤ (s + 1).re := by
      rw [Complex.add_re, Complex.one_re]; linarith
    exact hre1.trans (Complex.re_le_norm (s + 1))
  have hs1_ne : s + 1 ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hs1; norm_num at hs1
  have hmul : (s - 1) * (s + 1) = u := by
    calc (s - 1) * (s + 1) = s ^ 2 - 1 := by ring
      _ = (1 + u) - 1 := by rw [hsq]
      _ = u := by ring
  refine ⟨hsq, ?_⟩
  have heq : s - 1 = u / (s + 1) := (eq_div_iff hs1_ne).mpr hmul
  rw [heq, norm_div]
  exact div_le_self (norm_nonneg u) hs1

private lemma zeroPotTailCoeff_differentiableOn {δ₂ : ℝ} (hδ₂ : 0 < δ₂)
    {ρ : ℂ} (hρ_off : ρ ∈ offSpectrumGDelta zeroPotentialJumpSL (2 * δ₂))
    (hρ_norm : δ₂ + 1 ≤ ‖ρ‖) :
    ∀ z ∈ closedBall ρ δ₂, DifferentiableAt ℂ zeroPotTailCoeff z := by
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  have hz_ne : z ≠ 0 := by
    have htri := norm_sub_norm_le ρ (ρ - z)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    have hz_pos : 0 < ‖z‖ := by linarith
    exact norm_pos_iff.mp hz_pos
  have hΔ_ne : zeroPotentialJumpSL.charDelta (z ^ 2) ≠ 0 := by
    intro h0
    rw [mem_offSpectrumGDelta] at hρ_off
    have hge := hρ_off z h0
    rw [norm_sub_rev] at hge
    linarith
  have hnum : DifferentiableAt ℂ
      (fun w ↦ (2 * Complex.cos w + Complex.sin w) * Complex.exp (-2 * w)) z :=
    (((differentiable_const (2 : ℂ) |>.mul Complex.differentiable_cos).add
      Complex.differentiable_sin).mul
      (Complex.differentiable_exp.comp (differentiable_const (-2 : ℂ) |>.mul differentiable_id))) z
  have hden : DifferentiableAt ℂ (fun w ↦ 2 * zeroPotentialJumpSL.charDelta (w ^ 2)) z :=
    ((zeroPotentialJumpSL.differentiable_charDelta.comp (differentiable_pow 2)).const_mul 2) z
  exact hnum.div hden (mul_ne_zero two_ne_zero hΔ_ne)

private lemma shiftWeightJumpSL_Tmain_bound {c ρ ρ₁ : ℂ} {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hρ_re : 0 ≤ ρ.re)
    (hρ_ne : ρ ≠ 0) (hρ₁_ne : ρ₁ ≠ 0) (hρ₁_sq : ρ₁ ^ 2 = ρ ^ 2 - c)
    (hρ₁_sub : ‖ρ₁ - ρ‖ ≤ ‖c‖ / ‖ρ‖) (hρ_add_ge : ‖ρ‖ ≤ ‖ρ + ρ₁‖)
    (hρ_add_ne : ρ + ρ₁ ≠ 0) (hρ₁_ge : ‖ρ‖ / 2 ≤ ‖ρ₁‖) (hρ₁_le_14 : ‖ρ₁ - ρ‖ ≤ 1 / 4)
    (hr_c4 : 4 * ‖c‖ + 4 ≤ ‖ρ‖) :
    ‖(-(2 * ρ₁)⁻¹ * Complex.exp (-2 * ρ₁ * (x : ℂ)) * Complex.cosh (2 * ρ * (x : ℂ)) +
          (2 * ρ)⁻¹ * Complex.exp (-2 * ρ * (x : ℂ)) * Complex.cosh (2 * ρ₁ * (x : ℂ))) +
        c * (x : ℂ) / (2 * ρ ^ 2)‖ ≤
      (‖c‖ * Real.exp 1 + 3 * ‖c‖ ^ 2) / ‖ρ‖ ^ 3 := by
  set r : ℝ := ‖ρ‖
  have hr1 : 1 ≤ r := by linarith only [norm_nonneg c, hr_c4]
  have hr_pos : 0 < r := by linarith only [hr1]
  set δ_ρ : ℂ := ρ - ρ₁
  have hδρ_mul : δ_ρ * (ρ + ρ₁) = c := by
    calc δ_ρ * (ρ + ρ₁) = ρ ^ 2 - ρ₁ ^ 2 := by dsimp only [δ_ρ]; ring
      _ = c := by rw [hρ₁_sq]; ring
  have hδρ_norm : ‖δ_ρ‖ ≤ ‖c‖ / r := by dsimp only [δ_ρ]; rw [norm_sub_rev]; exact hρ₁_sub
  have hδρ_err : ‖δ_ρ - c / (2 * ρ)‖ ≤ ‖c‖ ^ 2 / (2 * r ^ 3) := by
    have heq : δ_ρ - c / (2 * ρ) = c * δ_ρ / (2 * ρ * (ρ + ρ₁)) := by
      have hc : c = δ_ρ * (ρ + ρ₁) := hδρ_mul.symm
      rw [hc]
      field_simp [hρ_ne, hρ_add_ne]
      ring
    rw [heq, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    calc ‖c‖ * ‖δ_ρ‖ / (2 * r * ‖ρ + ρ₁‖)
        ≤ ‖c‖ * (‖c‖ / r) / (2 * r * r) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hδρ_norm (norm_nonneg _))
            (by positivity) (mul_le_mul_of_nonneg_left hρ_add_ge (by positivity))
      _ = ‖c‖ ^ 2 / (2 * r ^ 3) := by field_simp [hr_pos.ne']
  have hinv_diff : ‖(4 * ρ₁)⁻¹ - (4 * ρ)⁻¹‖ ≤ ‖c‖ / (2 * r ^ 3) := by
    have heq : (4 * ρ₁)⁻¹ - (4 * ρ)⁻¹ = δ_ρ / (4 * ρ₁ * ρ) := by
      dsimp only [δ_ρ]; field_simp [hρ₁_ne, hρ_ne]
    rw [heq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat]
    calc ‖δ_ρ‖ / (4 * ‖ρ₁‖ * r)
        ≤ (‖c‖ / r) / (4 * (r / 2) * r) :=
          div_le_div₀ (by positivity) hδρ_norm (by positivity)
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ₁_ge (by norm_num))
              hr_pos.le)
      _ = ‖c‖ / (2 * r ^ 3) := by field_simp [hr_pos.ne']; ring
  have h2δx_bd : ‖2 * δ_ρ * (x : ℂ)‖ ≤ 1 := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
    calc 2 * ‖δ_ρ‖ * x ≤ 2 * (‖c‖ / r) * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hδρ_norm two_pos.le) hx.2.le hx.1.le
            (by positivity)
      _ ≤ 1 := by
          rw [mul_one, mul_div_assoc', div_le_one hr_pos]
          linarith only [hr_c4, norm_nonneg c]
  have hid : (-(2 * ρ₁)⁻¹ * Complex.exp (-2 * ρ₁ * (x : ℂ)) * Complex.cosh (2 * ρ * (x : ℂ)) +
        (2 * ρ)⁻¹ * Complex.exp (-2 * ρ * (x : ℂ)) * Complex.cosh (2 * ρ₁ * (x : ℂ))) +
      c * (x : ℂ) / (2 * ρ ^ 2) =
      ((4 * ρ)⁻¹ - (4 * ρ₁)⁻¹) * Complex.exp (-2 * (ρ + ρ₁) * (x : ℂ)) +
        ((4 * ρ)⁻¹ - (4 * ρ₁)⁻¹) * Complex.exp (2 * δ_ρ * (x : ℂ)) -
        (4 * ρ)⁻¹ * ((Complex.exp (2 * δ_ρ * (x : ℂ)) - 1 - 2 * δ_ρ * (x : ℂ)) -
          (Complex.exp (-2 * δ_ρ * (x : ℂ)) - 1 - (-2 * δ_ρ * (x : ℂ)))) -
        (4 * ρ)⁻¹ * (4 * (δ_ρ - c / (2 * ρ)) * (x : ℂ)) := by
    have hexp1 : Complex.exp (-2 * ρ₁ * (x : ℂ)) * Complex.exp (2 * ρ * (x : ℂ)) =
        Complex.exp (2 * δ_ρ * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [δ_ρ]; ring
    have hexp2 : Complex.exp (-2 * ρ₁ * (x : ℂ)) * Complex.exp (-(2 * ρ * (x : ℂ))) =
        Complex.exp (-2 * (ρ + ρ₁) * (x : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
    have hexp3 : Complex.exp (-2 * ρ * (x : ℂ)) * Complex.exp (2 * ρ₁ * (x : ℂ)) =
        Complex.exp (-2 * δ_ρ * (x : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [δ_ρ]; ring
    have hexp4 : Complex.exp (-2 * ρ * (x : ℂ)) * Complex.exp (-(2 * ρ₁ * (x : ℂ))) =
        Complex.exp (-2 * (ρ + ρ₁) * (x : ℂ)) := by rw [← Complex.exp_add]; congr 1; ring
    rw [Complex.cosh, Complex.cosh]
    have hL1 : -(2 * ρ₁)⁻¹ * Complex.exp (-2 * ρ₁ * (x : ℂ)) *
          ((Complex.exp (2 * ρ * (x : ℂ)) + Complex.exp (-(2 * ρ * (x : ℂ)))) / 2) =
        -(4 * ρ₁)⁻¹ * (Complex.exp (2 * δ_ρ * (x : ℂ)) +
          Complex.exp (-2 * (ρ + ρ₁) * (x : ℂ))) := by
      rw [← hexp1, ← hexp2]; field_simp [hρ₁_ne]; ring
    have hL2 : (2 * ρ)⁻¹ * Complex.exp (-2 * ρ * (x : ℂ)) *
          ((Complex.exp (2 * ρ₁ * (x : ℂ)) + Complex.exp (-(2 * ρ₁ * (x : ℂ)))) / 2) =
        (4 * ρ)⁻¹ * (Complex.exp (-2 * δ_ρ * (x : ℂ)) +
          Complex.exp (-2 * (ρ + ρ₁) * (x : ℂ))) := by
      rw [← hexp3, ← hexp4]; field_simp [hρ_ne]; ring
    rw [hL1, hL2]
    field_simp [hρ₁_ne, hρ_ne]
    ring
  have hre_ρ₁ : -(1 / 4 : ℝ) ≤ ρ₁.re := by
    have h1 := (Complex.abs_re_le_norm (ρ₁ - ρ)).trans hρ₁_le_14
    rw [Complex.sub_re] at h1
    linarith only [h1, neg_abs_le (ρ₁.re - ρ.re), hρ_re]
  have hexp_sum_le : ‖Complex.exp (-2 * (ρ + ρ₁) * (x : ℂ))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp, show (-2 * (ρ + ρ₁) * (x : ℂ)).re = -2 * (ρ.re + ρ₁.re) * x by
      simp [Complex.add_re]]
    exact Real.exp_le_exp.mpr (by nlinarith only [hx.1, hx.2, hρ_re, hre_ρ₁])
  have hexp_d_le : ‖Complex.exp (2 * δ_ρ * (x : ℂ))‖ ≤ Real.exp 1 := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans h2δx_bd)
  have h4ρ : ‖(4 * ρ)⁻¹‖ = (4 * r)⁻¹ := by rw [norm_inv, norm_mul, Complex.norm_ofNat]
  have hp1 : ‖((4 * ρ)⁻¹ - (4 * ρ₁)⁻¹) * Complex.exp (-2 * (ρ + ρ₁) * (x : ℂ))‖ ≤
      (‖c‖ * Real.exp 1 / 2) / r ^ 3 := by
    rw [norm_mul, norm_sub_rev]
    calc ‖(4 * ρ₁)⁻¹ - (4 * ρ)⁻¹‖ * ‖Complex.exp (-2 * (ρ + ρ₁) * (x : ℂ))‖
        ≤ (‖c‖ / (2 * r ^ 3)) * Real.exp 1 :=
          mul_le_mul hinv_diff hexp_sum_le (norm_nonneg _) (by positivity)
      _ = (‖c‖ * Real.exp 1 / 2) / r ^ 3 := by ring
  have hp2 : ‖((4 * ρ)⁻¹ - (4 * ρ₁)⁻¹) * Complex.exp (2 * δ_ρ * (x : ℂ))‖ ≤
      (‖c‖ * Real.exp 1 / 2) / r ^ 3 := by
    rw [norm_mul, norm_sub_rev]
    calc ‖(4 * ρ₁)⁻¹ - (4 * ρ)⁻¹‖ * ‖Complex.exp (2 * δ_ρ * (x : ℂ))‖
        ≤ (‖c‖ / (2 * r ^ 3)) * Real.exp 1 :=
          mul_le_mul hinv_diff hexp_d_le (norm_nonneg _) (by positivity)
      _ = (‖c‖ * Real.exp 1 / 2) / r ^ 3 := by ring
  have hp3 : ‖(4 * ρ)⁻¹ * ((Complex.exp (2 * δ_ρ * (x : ℂ)) - 1 - 2 * δ_ρ * (x : ℂ)) -
        (Complex.exp (-2 * δ_ρ * (x : ℂ)) - 1 - (-2 * δ_ρ * (x : ℂ))))‖ ≤
      2 * ‖c‖ ^ 2 / r ^ 3 := by
    rw [norm_mul, h4ρ]
    have he1 := Complex.norm_exp_sub_one_sub_id_le h2δx_bd
    have h2δx_neg : ‖-2 * δ_ρ * (x : ℂ)‖ ≤ 1 := by
      simpa [show -2 * δ_ρ * (x : ℂ) = -(2 * δ_ρ * (x : ℂ)) by ring] using h2δx_bd
    have he2 : ‖Complex.exp (-2 * δ_ρ * (x : ℂ)) - 1 - (-2 * δ_ρ * (x : ℂ))‖ ≤
        ‖2 * δ_ρ * (x : ℂ)‖ ^ 2 := by
      refine (Complex.norm_exp_sub_one_sub_id_le h2δx_neg).trans_eq ?_
      rw [show (-2 * δ_ρ * (x : ℂ)) = -(2 * δ_ρ * (x : ℂ)) by ring, norm_neg]
    have hsq_bd : ‖2 * δ_ρ * (x : ℂ)‖ ^ 2 ≤ 4 * ‖c‖ ^ 2 / r ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
      have hx0 : 0 ≤ x := hx.1.le
      have h21 : 2 * ‖δ_ρ‖ * x ≤ 2 * (‖c‖ / r) := by
        calc 2 * ‖δ_ρ‖ * x ≤ 2 * (‖c‖ / r) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left hδρ_norm two_pos.le) hx.2.le hx.1.le
                (by positivity)
          _ = 2 * (‖c‖ / r) := mul_one _
      calc (2 * ‖δ_ρ‖ * x) ^ 2 ≤ (2 * (‖c‖ / r)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h21 2
        _ = 4 * ‖c‖ ^ 2 / r ^ 2 := by ring
    calc (4 * r)⁻¹ * ‖_ - _‖
        ≤ (4 * r)⁻¹ * (‖2 * δ_ρ * (x : ℂ)‖ ^ 2 + ‖2 * δ_ρ * (x : ℂ)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add he1 he2)) (by positivity)
      _ ≤ (4 * r)⁻¹ * (4 * ‖c‖ ^ 2 / r ^ 2 + 4 * ‖c‖ ^ 2 / r ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add hsq_bd hsq_bd) (by positivity)
      _ = 2 * ‖c‖ ^ 2 / r ^ 3 := by field_simp [hr_pos.ne']; ring
  have hp4 : ‖(4 * ρ)⁻¹ * (4 * (δ_ρ - c / (2 * ρ)) * (x : ℂ))‖ ≤ ‖c‖ ^ 2 / r ^ 3 := by
    rw [norm_mul, h4ρ, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hx.1.le]
    calc (4 * r)⁻¹ * (4 * ‖δ_ρ - c / (2 * ρ)‖ * x)
        ≤ (4 * r)⁻¹ * (4 * (‖c‖ ^ 2 / (2 * r ^ 3)) * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hδρ_err (by norm_num))
            hx.2.le hx.1.le (by positivity)) (by positivity)
      _ = ‖c‖ ^ 2 / (2 * r ^ 4) := by field_simp [hr_pos.ne']
      _ ≤ ‖c‖ ^ 2 / r ^ 3 := by
          have hr4 : r ^ 3 ≤ 2 * r ^ 4 := by nlinarith only [hr1, pow_pos hr_pos 3]
          exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hr4
  rw [hid]
  have htri := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add hp1 hp2)) hp3)) hp4)
  refine htri.trans (le_of_eq ?_)
  ring

private lemma shiftWeightJumpSL_mapP0Left_add_main_bound (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r₀ ≥ (1 : ℝ), ∃ C_m ≥ (0 : ℝ), ∃ C_T ≥ (0 : ℝ),
      ∀ (ρ : ℂ), r₀ ≤ ‖ρ‖ → 0 ≤ ρ.re →
        ρ ∈ offSpectrumGDelta (shiftWeightJumpSL c) δ ∩
          offSpectrumGDelta zeroPotentialJumpSL δ →
        ∀ x ∈ Ioo (0 : ℝ) 1,
          ‖mapP0Left (shiftWeightJumpSL c) zeroPotentialJumpSL (ρ ^ 2) x +
              c * (x : ℂ) / (2 * ρ ^ 2)‖ ≤
            C_m / ‖ρ‖ ^ 3 + C_T / ‖ρ‖ ^ 2 * Real.exp (-4 * (1 - x) * ρ.re) := by
  let Lt := zeroPotentialJumpSL
  let : IsRegularJumpSL Lt := instIsRegularZeroPotentialJumpSL
  let L := shiftWeightJumpSL c
  let δ₂ : ℝ := min (δ / 2) (1 / 2)
  have hδ₂ : 0 < δ₂ := lt_min (half_pos hδ) (by norm_num)
  have hδ₂_le_half : δ₂ ≤ 1 / 2 := min_le_right _ _
  have h2δ₂_le : 2 * δ₂ ≤ δ := by linarith only [min_le_left (δ / 2) (1 / 2)]
  obtain ⟨ρ_c, hρ_c, c_Δ, hc_Δ, hΔ_lb⟩ :=
    charDelta_lower_bound_on_offSpectrumGDelta Lt (canonicalBirkhoffSectorFSS Lt) hδ₂
  let r₀ : ℝ := max (max (ρ_c + δ₂ + 1) (4 * ‖c‖ + 4)) (2 * (‖c‖ + 1) / δ₂ + 2)
  have hr₀ : 1 ≤ r₀ :=
    le_trans (by linarith [norm_nonneg c]) (le_trans (le_max_right _ _) (le_max_left _ _))
  let C_E : ℝ := (3 / (2 * c_Δ)) * 2 * Real.exp (4 * δ₂)
  let C_m : ℝ := ‖c‖ * Real.exp 1 + 3 * ‖c‖ ^ 2
  let C_T : ℝ := (2 * C_E * ‖c‖ / δ₂) * Real.exp 1
  refine ⟨r₀, hr₀, C_m, by positivity, C_T, by positivity, fun ρ hρ hρ_re hρ_off x hx ↦ ?_⟩
  set r : ℝ := ‖ρ‖
  have hr_rc : ρ_c + δ₂ + 1 ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hρ)
  have hr_c4 : 4 * ‖c‖ + 4 ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hρ)
  have hr_δ₂ : 2 * (‖c‖ + 1) / δ₂ + 2 ≤ r := le_trans (le_max_right _ _) hρ
  have hr1 : 1 ≤ r := le_trans hr₀ hρ
  have hr_pos : 0 < r := by linarith only [hr1]
  have hu_bd : ‖-c / (ρ ^ 2)‖ ≤ 1 / 2 := by
    rw [norm_div, norm_neg, norm_pow]
    have hr2 : 2 * ‖c‖ ≤ r ^ 2 := by nlinarith only [norm_nonneg c, hr_c4]
    rw [div_le_iff₀ (sq_pos_of_pos hr_pos)]
    linarith only [hr2]
  set s : ℂ := Complex.exp ((1 / 2 : ℂ) * Complex.log (1 + (-c / (ρ ^ 2))))
  have hs_spec := complex_sqrt_one_add_spec hu_bd
  have hs_sq : s ^ 2 = 1 - c / (ρ ^ 2) := by rw [hs_spec.1]; ring
  set ρ₁ : ℂ := ρ * s
  have hρ_ne : ρ ≠ 0 := norm_pos_iff.mp hr_pos
  have hρ₁_sq : ρ₁ ^ 2 = ρ ^ 2 - c := by
    dsimp only [ρ₁]
    rw [mul_pow, hs_sq, mul_sub, mul_one, mul_div_cancel₀ _ (pow_ne_zero 2 hρ_ne)]
  have hρ₁_sub : ‖ρ₁ - ρ‖ ≤ ‖c‖ / r := by
    have heq : ρ₁ - ρ = ρ * (s - 1) := by dsimp only [ρ₁]; ring
    rw [heq, norm_mul]
    calc r * ‖s - 1‖ ≤ r * ‖-c / (ρ ^ 2)‖ := mul_le_mul_of_nonneg_left hs_spec.2 hr_pos.le
      _ = r * (‖c‖ / r ^ 2) := by rw [norm_div, norm_neg, norm_pow]
      _ = ‖c‖ / r := by field_simp [hr_pos.ne']
  have hρ₁_le_half : ‖ρ₁ - ρ‖ ≤ δ₂ / 2 := by
    have hc1 : ‖c‖ / r ≤ δ₂ / 2 := by
      rw [div_le_div_iff₀ hr_pos two_pos]
      have h1 : 2 * (‖c‖ + 1) ≤ r * δ₂ := (div_le_iff₀ hδ₂).mp (by linarith only [hr_δ₂])
      linarith only [h1]
    exact hρ₁_sub.trans hc1
  have hρ₁_le_14 : ‖ρ₁ - ρ‖ ≤ 1 / 4 := hρ₁_le_half.trans (by linarith only [hδ₂_le_half])
  have hρ₁_mem : ρ₁ ∈ closedBall ρ (δ₂ / 2) := mem_closedBall_iff_norm.mpr hρ₁_le_half
  have hc_div_le : ‖c‖ / r ≤ r / 2 := by
    rw [div_le_div_iff₀ hr_pos two_pos]; nlinarith only [norm_nonneg c, hr_c4]
  have hρ₁_ge : r / 2 ≤ ‖ρ₁‖ := by
    have htri := norm_sub_norm_le ρ (ρ - ρ₁)
    rw [sub_sub_cancel, norm_sub_rev] at htri
    linarith only [htri, hρ₁_sub, hc_div_le]
  have hρ₁_ne : ρ₁ ≠ 0 := norm_pos_iff.mp (by linarith only [hr_pos, hρ₁_ge])
  have hρ_add_ge : r ≤ ‖ρ + ρ₁‖ := by
    have htri := norm_sub_norm_le (2 * ρ) (ρ - ρ₁)
    rw [show 2 * ρ - (ρ - ρ₁) = ρ + ρ₁ by ring, norm_mul, Complex.norm_ofNat] at htri
    change 2 * r - ‖ρ - ρ₁‖ ≤ ‖ρ + ρ₁‖ at htri
    have hrev : ‖ρ - ρ₁‖ ≤ ‖c‖ / r := by rwa [norm_sub_rev]
    linarith only [htri, hrev, hc_div_le, hr_pos]
  have hρ_add_ne : ρ + ρ₁ ≠ 0 := norm_pos_iff.mp (by linarith only [hr_pos, hρ_add_ge])
  have hΔ_ρ : Lt.charDelta (ρ ^ 2) ≠ 0 := by
    intro h0
    have hmem := hρ_off.2
    rw [mem_offSpectrumGDelta] at hmem
    have hge := hmem ρ h0
    rw [sub_self, norm_zero] at hge
    linarith only [hge, hδ]
  have hΔ_L : L.charDelta (ρ ^ 2) ≠ 0 := by
    intro h0
    have hmem := hρ_off.1
    rw [mem_offSpectrumGDelta] at hmem
    have hge := hmem ρ h0
    rw [sub_self, norm_zero] at hge
    linarith only [hge, hδ]
  have hΔ_ρ₁ : Lt.charDelta (ρ₁ ^ 2) ≠ 0 := by
    rwa [hρ₁_sq, ← shiftWeightJumpSL_charDelta_eq c (ρ ^ 2)]
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  have hφ_L : L.phiLeft (ρ ^ 2) x = Complex.cosh (2 * ρ₁ * (x : ℂ)) := by
    rw [(shiftWeightJumpSL_phiLeft_eq c (ρ ^ 2) hx_icc).1, ← hρ₁_sq]
    exact (zeroPotentialJumpSL_phiLeft_eq ρ₁ hx_icc).1
  have hφ_Lt : Lt.phiLeft (ρ ^ 2) x = Complex.cosh (2 * ρ * (x : ℂ)) :=
    (zeroPotentialJumpSL_phiLeft_eq ρ hx_icc).1
  have hΦ_L : L.weylPhiLeft (ρ ^ 2) x =
      -(2 * ρ₁)⁻¹ * Complex.exp (-2 * ρ₁ * (x : ℂ)) +
        zeroPotTailCoeff ρ₁ * Complex.cosh (2 * ρ₁ * (x : ℂ)) := by
    rw [shiftWeightJumpSL_weylPhiLeft_eq c hΔ_L hx_icc, ← hρ₁_sq]
    exact zeroPotentialJumpSL_weylPhiLeft_decomp hρ₁_ne hΔ_ρ₁ hx_icc
  have hΦ_Lt : Lt.weylPhiLeft (ρ ^ 2) x =
      -(2 * ρ)⁻¹ * Complex.exp (-2 * ρ * (x : ℂ)) +
        zeroPotTailCoeff ρ * Complex.cosh (2 * ρ * (x : ℂ)) :=
    zeroPotentialJumpSL_weylPhiLeft_decomp hρ_ne hΔ_ρ hx_icc
  set T_main : ℂ :=
    -(2 * ρ₁)⁻¹ * Complex.exp (-2 * ρ₁ * (x : ℂ)) * Complex.cosh (2 * ρ * (x : ℂ)) +
      (2 * ρ)⁻¹ * Complex.exp (-2 * ρ * (x : ℂ)) * Complex.cosh (2 * ρ₁ * (x : ℂ))
  set T_E : ℂ :=
    (zeroPotTailCoeff ρ₁ - zeroPotTailCoeff ρ) *
      Complex.cosh (2 * ρ₁ * (x : ℂ)) * Complex.cosh (2 * ρ * (x : ℂ))
  have hmap_eq : mapP0Left L Lt (ρ ^ 2) x = T_main + T_E := by
    rw [mapP0Left_apply, hΦ_L, hφ_Lt, hφ_L, hΦ_Lt]
    dsimp only [T_main, T_E]
    ring
  have hTmain_bd : ‖T_main + c * (x : ℂ) / (2 * ρ ^ 2)‖ ≤ C_m / r ^ 3 :=
    shiftWeightJumpSL_Tmain_bound hx hρ_re hρ_ne hρ₁_ne hρ₁_sq hρ₁_sub hρ_add_ge hρ_add_ne
      hρ₁_ge hρ₁_le_14 hr_c4
  have htail_ball : ∀ z ∈ closedBall ρ δ₂,
      ‖zeroPotTailCoeff z‖ ≤ C_E * r⁻¹ * Real.exp (-4 * ρ.re) := by
    intro z hz
    have hz_dist : ‖z - ρ‖ ≤ δ₂ := mem_closedBall_iff_norm.mp hz
    have htri_z : ‖ρ‖ - ‖ρ - z‖ ≤ ‖z‖ := by
      have htri := norm_sub_norm_le ρ (ρ - z)
      rwa [sub_sub_cancel] at htri
    have hz_dist' : ‖ρ - z‖ ≤ δ₂ := by rwa [norm_sub_rev]
    have hz_norm_ge : r / 2 ≤ ‖z‖ := by linarith only [htri_z, hz_dist', hδ₂_le_half, hr1]
    have hz_ρc : ρ_c ≤ ‖z‖ := by linarith only [htri_z, hz_dist', hr_rc]
    have hz_off : z ∈ offSpectrumGDelta Lt δ₂ := by
      have hρLt := hρ_off.2
      rw [mem_offSpectrumGDelta] at hρLt ⊢
      intro w hw
      have hge := hρLt w hw
      have htri : ‖ρ - w‖ ≤ ‖ρ - z‖ + ‖z - w‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (ρ - z) (z - w)
      rw [norm_sub_rev] at hz_dist
      linarith only [hge, htri, hz_dist, h2δ₂_le]
    have hΔz := hΔ_lb z hz_off hz_ρc
    have hE₁ : ‖expGrowthE Lt.a₁ z Lt.l₁‖ = Real.exp (2 * |z.re|) := by
      rw [norm_expGrowthE, Lt.l₁_apply, zeroPotentialJumpSL_b, mul_one, zeroPotentialJumpSL_a₁,
        show (z * (2 * Complex.I)).im = 2 * z.re by simp; ring, abs_mul, abs_of_pos two_pos]
    have hE₂ : ‖expGrowthE Lt.a₂ z Lt.l₂‖ = Real.exp |z.im| := by
      rw [norm_expGrowthE, Lt.l₂_apply, zeroPotentialJumpSL_T, zeroPotentialJumpSL_b,
        zeroPotentialJumpSL_a₂, mul_one, show (2 - 1 : ℝ) = 1 by norm_num, mul_one]
    rw [hE₁, hE₂] at hΔz
    have hΔ_bd : c_Δ * (r / 2) * Real.exp (2 * |z.re| + |z.im|) ≤ ‖Lt.charDelta (z ^ 2)‖ := by
      calc c_Δ * (r / 2) * Real.exp (2 * |z.re| + |z.im|)
          = c_Δ * (r / 2) * (Real.exp (2 * |z.re|) * Real.exp |z.im|) := by rw [Real.exp_add]
        _ ≤ c_Δ * ‖z‖ * (Real.exp (2 * |z.re|) * Real.exp |z.im|) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz_norm_ge hc_Δ.le)
              (by positivity)
        _ = c_Δ * ‖z‖ * Real.exp (2 * |z.re|) * Real.exp |z.im| := by ring
        _ ≤ ‖Lt.charDelta (z ^ 2)‖ := hΔz
    have hnum_bd : ‖(2 * Complex.cos z + Complex.sin z) * Complex.exp (-2 * z)‖ ≤
        3 * Real.exp |z.im| * Real.exp (-2 * z.re) := by
      rw [norm_mul, Complex.norm_exp, show (-2 * z).re = -2 * z.re by simp]
      have htri : ‖2 * Complex.cos z + Complex.sin z‖ ≤ 3 * Real.exp |z.im| := by
        calc ‖2 * Complex.cos z + Complex.sin z‖
            ≤ ‖2 * Complex.cos z‖ + ‖Complex.sin z‖ := norm_add_le _ _
          _ = 2 * ‖Complex.cos z‖ + ‖Complex.sin z‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * Real.exp |z.im| + Real.exp |z.im| :=
              add_le_add (mul_le_mul_of_nonneg_left (norm_cos_le_exp_abs_im z) two_pos.le)
                (norm_sin_le_exp_abs_im z)
          _ = 3 * Real.exp |z.im| := by ring
      exact mul_le_mul_of_nonneg_right htri (Real.exp_pos _).le
    have hexp_re_bd : Real.exp (-2 * z.re - 2 * |z.re|) ≤
        Real.exp (4 * δ₂) * Real.exp (-4 * ρ.re) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : z.re ≤ |z.re| := le_abs_self z.re
      have h2 : |z.re - ρ.re| ≤ δ₂ := (Complex.abs_re_le_norm (z - ρ)).trans hz_dist
      have h3 : ρ.re - δ₂ ≤ z.re := by
        linarith only [h2, neg_abs_le (z.re - ρ.re), show (z - ρ).re = z.re - ρ.re from rfl]
      linarith only [h1, h3]
    dsimp only [zeroPotTailCoeff]
    rw [norm_div, norm_mul (2 : ℂ), Complex.norm_ofNat]
    have hden_pos : 0 < 2 * (c_Δ * (r / 2) * Real.exp (2 * |z.re| + |z.im|)) := by positivity
    calc ‖(2 * Complex.cos z + Complex.sin z) * Complex.exp (-2 * z)‖ /
          (2 * ‖Lt.charDelta (z ^ 2)‖)
        ≤ (3 * Real.exp |z.im| * Real.exp (-2 * z.re)) /
            (2 * (c_Δ * (r / 2) * Real.exp (2 * |z.re| + |z.im|))) :=
          div_le_div₀ (by positivity) hnum_bd hden_pos
            (mul_le_mul_of_nonneg_left hΔ_bd two_pos.le)
      _ = (3 / (2 * c_Δ)) * 2 * r⁻¹ * Real.exp (-2 * z.re - 2 * |z.re|) := by
          rw [Real.exp_add, show (-2 * z.re - 2 * |z.re|) = -2 * z.re + -(2 * |z.re|) by ring,
            Real.exp_add, Real.exp_neg]
          have hne_im : Real.exp |z.im| ≠ 0 := (Real.exp_pos _).ne'
          have hne_re : Real.exp (2 * |z.re|) ≠ 0 := (Real.exp_pos _).ne'
          have hcΔ0 : c_Δ ≠ 0 := hc_Δ.ne'
          field_simp [hr_pos.ne', hcΔ0, hne_im, hne_re]
      _ ≤ (3 / (2 * c_Δ)) * 2 * r⁻¹ * (Real.exp (4 * δ₂) * Real.exp (-4 * ρ.re)) :=
          mul_le_mul_of_nonneg_left hexp_re_bd (by positivity)
      _ = C_E * r⁻¹ * Real.exp (-4 * ρ.re) := by dsimp only [C_E]; ring
  have hρ_Lt2 : ρ ∈ offSpectrumGDelta Lt (2 * δ₂) := by
    have hmem := hρ_off.2
    rw [mem_offSpectrumGDelta] at hmem ⊢
    exact fun w hw ↦ le_trans h2δ₂_le (hmem w hw)
  have hdiff_tail := zeroPotTailCoeff_differentiableOn hδ₂ hρ_Lt2 (by linarith only [hr_rc, hρ_c])
  have htail_diff := norm_sub_le_of_ball_bound_on hδ₂ hdiff_tail hρ₁_mem htail_ball
  have htail_diff_bd : ‖zeroPotTailCoeff ρ₁ - zeroPotTailCoeff ρ‖ ≤
      (2 * C_E * ‖c‖ / δ₂) / r ^ 2 * Real.exp (-4 * ρ.re) := by
    calc ‖zeroPotTailCoeff ρ₁ - zeroPotTailCoeff ρ‖
        ≤ 2 * (C_E * r⁻¹ * Real.exp (-4 * ρ.re)) / δ₂ * ‖ρ₁ - ρ‖ := htail_diff
      _ ≤ 2 * (C_E * r⁻¹ * Real.exp (-4 * ρ.re)) / δ₂ * (‖c‖ / r) :=
          mul_le_mul_of_nonneg_left hρ₁_sub (by positivity)
      _ = (2 * C_E * ‖c‖ / δ₂) / r ^ 2 * Real.exp (-4 * ρ.re) := by
          field_simp [hr_pos.ne', hδ₂.ne']
  have hcosh_ρ : ‖Complex.cosh (2 * ρ * (x : ℂ))‖ ≤ Real.exp (2 * x * ρ.re) := by
    refine (norm_cosh_le_exp_abs_re _).trans (Real.exp_le_exp.mpr ?_)
    have hre : (2 * ρ * (x : ℂ)).re = 2 * x * ρ.re := by simp; ring
    rw [hre, abs_of_nonneg (by nlinarith only [hx.1, hρ_re])]
  have hcosh_ρ₁ : ‖Complex.cosh (2 * ρ₁ * (x : ℂ))‖ ≤ Real.exp (2 * x * ρ.re) * Real.exp 1 := by
    rw [← Real.exp_add]
    refine (norm_cosh_le_exp_abs_re _).trans (Real.exp_le_exp.mpr ?_)
    have hre : (2 * ρ₁ * (x : ℂ)).re = 2 * x * ρ₁.re := by simp; ring
    have h1 : |ρ₁.re - ρ.re| ≤ 1 / 4 := (Complex.abs_re_le_norm (ρ₁ - ρ)).trans hρ₁_le_14
    have habs_ρ₁ : |ρ₁.re| ≤ ρ.re + 1 / 4 := by
      have htri := abs_add_le ρ.re (ρ₁.re - ρ.re)
      rw [add_sub_cancel, abs_of_nonneg hρ_re] at htri
      linarith only [htri, h1]
    have hx2 : 0 ≤ 2 * x := by linarith only [hx.1]
    have hmul := mul_le_mul_of_nonneg_left habs_ρ₁ hx2
    rw [hre, abs_mul, abs_of_nonneg hx2]
    nlinarith only [hmul, hx.1, hx.2]
  have hTE_bd : ‖T_E‖ ≤ C_T / r ^ 2 * Real.exp (-4 * (1 - x) * ρ.re) := by
    dsimp only [T_E]
    rw [norm_mul, norm_mul]
    calc ‖zeroPotTailCoeff ρ₁ - zeroPotTailCoeff ρ‖ *
          ‖Complex.cosh (2 * ρ₁ * (x : ℂ))‖ * ‖Complex.cosh (2 * ρ * (x : ℂ))‖
        ≤ ((2 * C_E * ‖c‖ / δ₂) / r ^ 2 * Real.exp (-4 * ρ.re)) *
            (Real.exp (2 * x * ρ.re) * Real.exp 1) * Real.exp (2 * x * ρ.re) :=
          mul_le_mul (mul_le_mul htail_diff_bd hcosh_ρ₁ (norm_nonneg _) (by positivity))
            hcosh_ρ (norm_nonneg _) (by positivity)
      _ = C_T / r ^ 2 * (Real.exp (-4 * ρ.re) * Real.exp (2 * x * ρ.re) *
            Real.exp (2 * x * ρ.re)) := by dsimp only [C_T]; ring
      _ = C_T / r ^ 2 * Real.exp (-4 * (1 - x) * ρ.re) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
  rw [hmap_eq, add_right_comm]
  exact (norm_add_le _ _).trans (add_le_add hTmain_bd hTE_bd)

private lemma abs_cos_half_pos_of_mem_Ioc_ne_pi {θ : ℝ} (hθ : θ ∈ Ioc (0 : ℝ) (2 * Real.pi))
    (hne : θ ≠ Real.pi) : 0 < |Real.cos (θ / 2)| := by
  rw [abs_pos]
  intro h0
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [hθ.1, Real.pi_pos]
    exact (Real.cos_pos_of_mem_Ioo hmem).ne' h0
  · have hmem : Real.pi - θ / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
      constructor <;> linarith [hθ.2, Real.pi_pos]
    have hc := Real.cos_pos_of_mem_Ioo hmem
    rw [Real.cos_pi_sub] at hc
    linarith

private lemma shiftWeightJumpSL_integral_q_diff (c : ℂ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    -(∫ t in (0 : ℝ)..x, ((shiftWeightJumpSL c).q t - zeroPotentialJumpSL.q t)) /
        (2 * (shiftWeightJumpSL c).a₁ ^ 2) =
      -c * (x : ℂ) / 2 := by
  have hint_eq : ∫ t in (0 : ℝ)..x, ((shiftWeightJumpSL c).q t - zeroPotentialJumpSL.q t) =
      ∫ _t in (0 : ℝ)..x, c * (shiftWeightJumpSL c).a₁ ^ 2 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hne : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hne] with t ht1 ht
    rw [uIoc_of_le hx.1] at ht
    have ht_lt : t < zeroPotentialJumpSL.b := by
      rw [zeroPotentialJumpSL_b]
      exact lt_of_le_of_ne (le_trans ht.2 hx.2) ht1
    simp only [shiftWeightJumpSL, zeroPotentialJumpSL_q, sub_zero,
      zeroPotentialJumpSL.weightR_of_lt ht_lt, zeroPotentialJumpSL_a₁]
  rw [hint_eq, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  field_simp [(shiftWeightJumpSL c).ha₁_ne]

/-- Expanding-circle convergence of Remark 3.1 Eq. `(3.7)` residue sums
`remark31ResidueSum L Lt P N x` as `N → ∞` to `-(∫_0^x (L.q - Lt.q)) / (2 * L.a₁ ^ 2)` on
`Ioo 0 1` for `L = shiftWeightJumpSL c`, `Lt = zeroPotentialJumpSL`, and any pairing `P`. -/
theorem shiftWeightJumpSL_remark31ResidueSum_tendsto (c : ℂ)
    (P : SpectralPairing (shiftWeightJumpSL c) zeroPotentialJumpSL)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun N : ℕ ↦ remark31ResidueSum (shiftWeightJumpSL c) zeroPotentialJumpSL P N x)
      atTop
      (𝓝 (-(∫ t in (0 : ℝ)..x, ((shiftWeightJumpSL c).q t - zeroPotentialJumpSL.q t)) /
        (2 * (shiftWeightJumpSL c).a₁ ^ 2))) := by
  let L := shiftWeightJumpSL c
  let Lt := zeroPotentialJumpSL
  have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
  rw [shiftWeightJumpSL_integral_q_diff c hx_icc]
  obtain ⟨r₀, hr₀, C_m, hCm, C_T, hCT, hbd⟩ :=
    shiftWeightJumpSL_mapP0Left_add_main_bound c P.delta_pos
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (P.rSeq_tendsto.eventually_ge_atTop r₀)
  have h2pi0 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hlim_zero : Tendsto (fun N : ℕ ↦
      C_m / P.rSeq N + (C_T / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.exp (-4 * (1 - x) * P.rSeq N * |Real.cos (θ / 2)|)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun N : ℕ ↦ C_m / P.rSeq N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop P.rSeq_tendsto
    have ht2 : Tendsto (fun N : ℕ ↦ ∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.exp (-4 * (1 - x) * P.rSeq N * |Real.cos (θ / 2)|)) atTop (𝓝 0) := by
      have h0_eq : (0 : ℝ) = ∫ _θ in (0 : ℝ)..2 * Real.pi, (0 : ℝ) := by simp
      conv_rhs => rw [h0_eq]
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (F := fun (N : ℕ) (θ : ℝ) ↦
          Real.exp (-4 * (1 - x) * P.rSeq N * |Real.cos (θ / 2)|))
        (bound := fun _ ↦ (1 : ℝ)) (l := atTop)
        (Eventually.of_forall fun N ↦ ?_) (Eventually.of_forall fun N ↦ ?_) ?_ ?_
      · exact (by fun_prop : Continuous fun θ : ℝ ↦
          Real.exp (-4 * (1 - x) * P.rSeq N * |Real.cos (θ / 2)|)).aestronglyMeasurable
      · refine Eventually.of_forall fun θ _ ↦ ?_
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        have hrN : 0 ≤ P.rSeq N := le_trans zero_le_one (P.rSeq_ge_one N)
        have hprod : 0 ≤ 4 * (1 - x) * P.rSeq N * |Real.cos (θ / 2)| :=
          mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2.le)) hrN)
            (abs_nonneg _)
        linarith only [hprod]
      · exact intervalIntegrable_const
      · have hne_pi : ∀ᵐ θ ∂volume, θ ≠ Real.pi := by rw [ae_iff]; simp
        filter_upwards [hne_pi] with θ hne hθ
        rw [uIoc_of_le Real.two_pi_pos.le] at hθ
        have hcpos : 0 < 4 * (1 - x) * |Real.cos (θ / 2)| :=
          mul_pos (mul_pos (by norm_num) (sub_pos.mpr hx.2))
            (abs_cos_half_pos_of_mem_Ioc_ne_pi hθ hne)
        have hmul : Tendsto (fun N : ℕ ↦ -(4 * (1 - x) * |Real.cos (θ / 2)|) * P.rSeq N)
            atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos hcpos) P.rSeq_tendsto
        exact (Real.tendsto_exp_atBot.comp hmul).congr fun N ↦ by dsimp; ring_nf
    have ht2' : Tendsto (fun N : ℕ ↦ (C_T / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.exp (-4 * (1 - x) * P.rSeq N * |Real.cos (θ / 2)|)) atTop (𝓝 0) := by
      simpa using ht2.const_mul (C_T / (2 * Real.pi))
    simpa using ht1.add ht2'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim_zero
  filter_upwards [eventually_ge_atTop (max P.N₀ N₁)] with N hN
  have hNP : P.N₀ ≤ N := (le_max_left _ _).trans hN
  have hNr : r₀ ≤ P.rSeq N := hN₁ N ((le_max_right _ _).trans hN)
  set r : ℝ := P.rSeq N
  set R : ℝ := r ^ 2
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one (P.rSeq_ge_one N)
  have hR_pos : 0 < R := sq_pos_of_pos hr_pos
  have hxL : x ∈ Icc 0 L.b := hx_icc
  have hxLt : x ∈ Icc 0 Lt.b := by simpa [Lt, zeroPotentialJumpSL_b] using hx_icc
  rw [remark31ResidueSum_eq_contour_integral L Lt (shiftWeightJumpSL_simple_zeros c)
    zeroPotentialJumpSL_simple_zeros P hNP hxL hxLt]
  have hsph : ∀ μ ∈ sphere (0 : ℂ) R, L.charDelta μ ≠ 0 ∧ Lt.charDelta μ ≠ 0 ∧ μ ≠ 0 := by
    intro μ hμ
    rw [mem_sphere_zero_iff_norm] at hμ
    have hμ0 : μ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hμ; exact hR_pos.ne hμ
    let ρ := sqrtUpperHalf μ
    have hρ_sq : ρ ^ 2 = μ := sq_sqrtUpperHalf μ
    have hρ_norm : ‖ρ‖ = r := by
      have hsq : ‖ρ‖ ^ 2 = r ^ 2 := by rw [← norm_pow, hρ_sq, hμ]
      nlinarith [norm_nonneg ρ, hr_pos]
    have hoff := P.rSeq_offSpectrum N ρ hρ_norm
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, hμ0⟩
    · have hmem := hoff.1
      rw [mem_offSpectrumGDelta] at hmem
      have hge := hmem ρ (by rw [hρ_sq]; exact h0)
      rw [sub_self, norm_zero] at hge
      linarith [P.delta_pos]
    · have hmem := hoff.2
      rw [mem_offSpectrumGDelta] at hmem
      have hge := hmem ρ (by rw [hρ_sq]; exact h0)
      rw [sub_self, norm_zero] at hge
      linarith [P.delta_pos]
  have hc_main : (-c * (x : ℂ) / 2) = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      (∮ μ in C(0, R), (-c * (x : ℂ) / (2 * μ))) := by
    have hinv : (∮ μ in C(0, R), (μ - 0)⁻¹) = 2 * (Real.pi : ℂ) * Complex.I :=
      circleIntegral.integral_sub_inv_of_mem_ball (by simpa using hR_pos)
    have hconst : (∮ μ in C(0, R), (-c * (x : ℂ) / (2 * μ))) =
        (-c * (x : ℂ) / 2) * ∮ μ in C(0, R), (μ - 0)⁻¹ := by
      have heq : (fun μ : ℂ ↦ (-c * (x : ℂ) / (2 * μ))) =
          fun μ : ℂ ↦ (-c * (x : ℂ) / 2) • (μ - 0)⁻¹ := by
        ext μ; simp only [sub_zero, smul_eq_mul]; ring
      rw [heq, circleIntegral.integral_smul]
      rfl
    rw [hconst, hinv]
    field_simp [h2pi0]
  have hc_int_map : CircleIntegrable (fun μ ↦ mapP0Left L Lt μ x) 0 R := by
    have hfE : Differentiable ℂ (fun μ ↦ entireP0Left L Lt μ x) :=
      differentiable_entireP0Left L Lt hxL hxLt
    have hN₁ : Differentiable ℂ (fun μ ↦ L.charDeltaZero μ * L.phiLeft μ x * Lt.phiLeft μ x) :=
      ((L.differentiable_charDeltaZero.mul (L.differentiable_phiLeft hxL)).mul
        (Lt.differentiable_phiLeft hxLt))
    have hN₂ : Differentiable ℂ (fun μ ↦ Lt.charDeltaZero μ * L.phiLeft μ x * Lt.phiLeft μ x) :=
      ((Lt.differentiable_charDeltaZero.mul (L.differentiable_phiLeft hxL)).mul
        (Lt.differentiable_phiLeft hxLt))
    have hcont : ContinuousOn (fun μ ↦ entireP0Left L Lt μ x +
        (L.charDeltaZero μ * L.phiLeft μ x * Lt.phiLeft μ x / L.charDelta μ -
         Lt.charDeltaZero μ * L.phiLeft μ x * Lt.phiLeft μ x / Lt.charDelta μ)) (sphere 0 R) :=
      hfE.continuous.continuousOn.add
        ((hN₁.continuous.continuousOn.div L.differentiable_charDelta.continuous.continuousOn
          fun μ hμ ↦ (hsph μ hμ).1).sub
          (hN₂.continuous.continuousOn.div Lt.differentiable_charDelta.continuous.continuousOn
            fun μ hμ ↦ (hsph μ hμ).2.1))
    refine (hcont.circleIntegrable hR_pos.le).congr fun θ _ ↦ ?_
    dsimp only
    rw [mapP0Left_eq_entireP0Left_add L Lt (circleMap 0 R θ) hxL hxLt, JumpSturmLiouville.weylM_def,
      JumpSturmLiouville.weylM_def]
    ring
  have hc_int_pole : CircleIntegrable (fun μ ↦ -c * (x : ℂ) / (2 * μ)) 0 R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact continuousOn_const.div (continuousOn_const.mul continuousOn_id)
      fun μ hμ ↦ mul_ne_zero two_ne_zero (hsph μ hμ).2.2
  have hdiff_int : ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ μ in C(0, R), mapP0Left L Lt μ x) - (-c * (x : ℂ) / 2) =
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ∮ μ in C(0, R), (mapP0Left L Lt μ x + c * (x : ℂ) / (2 * μ)) := by
    have hsub_int : (∮ μ in C(0, R), mapP0Left L Lt μ x) -
          (∮ μ in C(0, R), (-c * (x : ℂ) / (2 * μ))) =
        ∮ μ in C(0, R), (mapP0Left L Lt μ x + c * (x : ℂ) / (2 * μ)) := by
      rw [← circleIntegral.integral_sub hc_int_map hc_int_pole]
      refine circleIntegral.integral_congr hR_pos.le fun μ _ ↦ ?_
      ring
    calc ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ μ in C(0, R), mapP0Left L Lt μ x) - (-c * (x : ℂ) / 2)
        = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ((∮ μ in C(0, R), mapP0Left L Lt μ x) -
              ∮ μ in C(0, R), (-c * (x : ℂ) / (2 * μ))) := by
          conv_lhs => rw [hc_main]
          ring
      _ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            ∮ μ in C(0, R), (mapP0Left L Lt μ x + c * (x : ℂ) / (2 * μ)) := by
          rw [hsub_int]
  change ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ∮ μ in C(0, R), mapP0Left L Lt μ x) - (-c * (x : ℂ) / 2)‖ ≤ _
  rw [hdiff_int, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  change (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi,
      deriv (circleMap 0 R) θ •
        (mapP0Left L Lt (circleMap 0 R θ) x + c * (x : ℂ) / (2 * circleMap 0 R θ))‖ ≤ _
  have hθ_bound : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      ‖deriv (circleMap 0 R) θ •
        (mapP0Left L Lt (circleMap 0 R θ) x + c * (x : ℂ) / (2 * circleMap 0 R θ))‖ ≤
        C_m / r + C_T * Real.exp (-4 * (1 - x) * r * |Real.cos (θ / 2)|) := by
    intro θ hθ
    rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, norm_circleMap_zero,
      abs_of_pos hR_pos, Complex.norm_I, mul_one]
    let ρ_pos : ℂ := if θ ≤ Real.pi then (r : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I)
      else -(r : ℂ) * Complex.exp ((θ / 2 : ℝ) * Complex.I)
    have hρ_sq : ρ_pos ^ 2 = circleMap 0 R θ := by
      dsimp only [ρ_pos]
      split_ifs with hle
      · rw [mul_pow, ← Complex.exp_nat_mul]
        simp only [circleMap, zero_add, R]
        push_cast
        congr 2; ring
      · rw [neg_mul, neg_sq, mul_pow, ← Complex.exp_nat_mul]
        simp only [circleMap, zero_add, R]
        push_cast
        congr 2; ring
    have hρ_norm : ‖ρ_pos‖ = r := by
      dsimp only [ρ_pos]
      split_ifs with hle
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      · rw [neg_mul, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hρ_re : ρ_pos.re = r * |Real.cos (θ / 2)| := by
      dsimp only [ρ_pos]
      split_ifs with hle
      · have hmem : θ / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor <;> linarith [hθ.1, Real.pi_pos]
        have hcos : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc hmem
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          Complex.exp_ofReal_mul_I_re, abs_of_nonneg hcos]
      · have hmem : Real.pi - θ / 2 ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          constructor <;> linarith [hθ.2, Real.pi_pos]
        have hcos : Real.cos (θ / 2) ≤ 0 := by
          have hc := Real.cos_nonneg_of_mem_Icc hmem
          rw [Real.cos_pi_sub] at hc
          linarith
        rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, abs_of_nonpos hcos]
        ring
    have hρ_re_nn : 0 ≤ ρ_pos.re := by rw [hρ_re]; positivity
    have hρ_off := P.rSeq_offSpectrum N ρ_pos hρ_norm
    have hpt := hbd ρ_pos (hρ_norm.symm ▸ hNr) hρ_re_nn hρ_off x hx
    rw [hρ_sq, hρ_norm, hρ_re] at hpt
    calc R * ‖mapP0Left L Lt (circleMap 0 R θ) x + c * (x : ℂ) / (2 * circleMap 0 R θ)‖
        ≤ r ^ 2 * (C_m / r ^ 3 +
            C_T / r ^ 2 * Real.exp (-4 * (1 - x) * (r * |Real.cos (θ / 2)|))) :=
          mul_le_mul_of_nonneg_left hpt hR_pos.le
      _ = C_m / r + C_T * Real.exp (-4 * (1 - x) * r * |Real.cos (θ / 2)|) := by
          field_simp [hr_pos.ne']
  have hc_int_diff : CircleIntegrable
      (fun μ ↦ mapP0Left L Lt μ x + c * (x : ℂ) / (2 * μ)) 0 R := by
    refine (hc_int_map.sub hc_int_pole).congr fun θ _ ↦ ?_
    dsimp only [Pi.sub_apply]; ring
  have hint_lhs : IntervalIntegrable (fun θ : ℝ ↦ deriv (circleMap 0 R) θ •
      (mapP0Left L Lt (circleMap 0 R θ) x + c * (x : ℂ) / (2 * circleMap 0 R θ)))
      volume 0 (2 * Real.pi) := (circleIntegrable_iff R).mp hc_int_diff
  have hint_rhs : IntervalIntegrable (fun θ : ℝ ↦
      C_m / r + C_T * Real.exp (-4 * (1 - x) * r * |Real.cos (θ / 2)|))
      volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  have hint_le : ‖∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 R) θ •
        (mapP0Left L Lt (circleMap 0 R θ) x + c * (x : ℂ) / (2 * circleMap 0 R θ))‖ ≤
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (C_m / r + C_T * Real.exp (-4 * (1 - x) * r * |Real.cos (θ / 2)|)) := by
    refine (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le).trans
      (intervalIntegral.integral_mono_ae_restrict Real.two_pi_pos.le hint_lhs.norm hint_rhs ?_)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact hθ_bound θ hθ
  have hrhs_eq : ∫ θ in (0 : ℝ)..2 * Real.pi,
        (C_m / r + C_T * Real.exp (-4 * (1 - x) * r * |Real.cos (θ / 2)|)) =
      2 * Real.pi * (C_m / r) + C_T * ∫ θ in (0 : ℝ)..2 * Real.pi,
        Real.exp (-4 * (1 - x) * r * |Real.cos (θ / 2)|) := by
    rw [intervalIntegral.integral_add intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi, deriv (circleMap 0 R) θ •
          (mapP0Left L Lt (circleMap 0 R θ) x + c * (x : ℂ) / (2 * circleMap 0 R θ))‖
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (C_m / r) + C_T * ∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.exp (-4 * (1 - x) * r * |Real.cos (θ / 2)|)) := by
        gcongr; exact hrhs_eq ▸ hint_le
    _ = C_m / r + (C_T / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..2 * Real.pi,
          Real.exp (-4 * (1 - x) * r * |Real.cos (θ / 2)|) := by
        field_simp [Real.pi_ne_zero]

/-- Explicit value of `remark31SpectralSumLimit (shiftWeightJumpSL c) zeroPotentialJumpSL P x`
on `Ioo 0 1` from `shiftWeightJumpSL_remark31ResidueSum_tendsto`. -/
theorem shiftWeightJumpSL_remark31SpectralSumLimit_eq (c : ℂ)
    (P : SpectralPairing (shiftWeightJumpSL c) zeroPotentialJumpSL)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    remark31SpectralSumLimit (shiftWeightJumpSL c) zeroPotentialJumpSL P x =
      -c * (x : ℂ) / 2 := by
  have hlim := shiftWeightJumpSL_remark31ResidueSum_tendsto c P hx
  rw [shiftWeightJumpSL_integral_q_diff c ⟨hx.1.le, hx.2.le⟩] at hlim
  exact hlim.limUnder_eq

/-- Spatial differentiability of the Remark 3.1 Eq. `(3.7)` spectral series limit
`remark31SpectralSumLimit` on `Ioo 0 1`, yielding derivative `-(L.q x -
  Lt.q x) / (2 * L.weightR x)`. -/
theorem hasDerivAt_shiftWeightJumpSL_remark31SpectralSumLimit (c : ℂ)
    (P : SpectralPairing (shiftWeightJumpSL c) zeroPotentialJumpSL)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (remark31SpectralSumLimit (shiftWeightJumpSL c) zeroPotentialJumpSL P)
      (-((shiftWeightJumpSL c).q x - zeroPotentialJumpSL.q x) /
        (2 * (shiftWeightJumpSL c).weightR x)) x := by
  let L := shiftWeightJumpSL c
  let Lt := zeroPotentialJumpSL
  have hlin : HasDerivAt (fun t : ℝ ↦ (-c / 2) * (t : ℂ)) (-c / 2) x := by
    have h1 := ((hasDerivAt_id x).ofReal_comp).const_mul (-c / 2)
    simpa [mul_one] using h1
  have hev : (fun t : ℝ ↦ remark31SpectralSumLimit L Lt P t) =ᶠ[𝓝 x]
      (fun t : ℝ ↦ (-c / 2) * (t : ℂ)) := by
    filter_upwards [isOpen_Ioo.eventually_mem hx] with t ht
    rw [shiftWeightJumpSL_remark31SpectralSumLimit_eq c P ht]
    ring
  have hder := hlin.congr_of_eventuallyEq hev
  have hval : -c / 2 = -(L.q x - Lt.q x) / (2 * L.weightR x) := by
    have hx_lt : x < Lt.b := by rw [zeroPotentialJumpSL_b]; exact hx.2
    have hxb : x < L.b := hx.2
    have hr : L.weightR x = L.a₁ ^ 2 := L.weightR_of_lt hxb
    have hqL : L.q x = c * L.a₁ ^ 2 := by
      dsimp only [L, shiftWeightJumpSL]
      rw [Lt.weightR_of_lt hx_lt, zeroPotentialJumpSL_a₁]
    have hqLt : Lt.q x = 0 := zeroPotentialJumpSL_q x
    rw [hr, hqL, hqLt, sub_zero]
    field_simp [L.ha₁_ne]
  rwa [← hval]

/-- **Remark 3.1 Eq. `(3.7)` repaired weighted spectral reconstruction on `(0, 1)`**:
for `L = shiftWeightJumpSL c`, `Lt = zeroPotentialJumpSL`, and any `P : SpectralPairing L Lt`,
defining `ℱ(x) := remark31SpectralF L Lt P x = d/dx lim_{N → ∞} S_N(x)` from the expanding-circle
residue series `S_N(x) = (2πi)⁻¹ ∮_{C(0, r_N²)} P₀(x, μ) dμ`, one recovers
`L.q x = Lt.q x - 2 * L.weightR x * ℱ(x)` for all `x ∈ Ioo 0 1`. -/
theorem repaired_remark_3_1_spectral_recovery (c : ℂ)
    (P : SpectralPairing (shiftWeightJumpSL c) zeroPotentialJumpSL)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    let L := shiftWeightJumpSL c
    let Lt := zeroPotentialJumpSL
    L.q x = Lt.q x - 2 * L.weightR x * remark31SpectralF L Lt P x := by
  intro L Lt
  have hder := hasDerivAt_shiftWeightJumpSL_remark31SpectralSumLimit c P hx
  have hF : remark31SpectralF L Lt P x = -(L.q x - Lt.q x) / (2 * L.weightR x) := hder.deriv
  have hxb : x < L.b := hx.2
  have hr : L.weightR x = L.a₁ ^ 2 := L.weightR_of_lt hxb
  have ha₁ : 2 * L.a₁ ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 L.ha₁_ne)
  rw [hF, hr, mul_comm (2 * L.a₁ ^ 2) _, div_mul_cancel₀ _ ha₁]
  ring

/-- **Source discrepancy (`main.tex:503–509`, Remark 3.1 `(3.7)`)**:
The printed formula `q(x) = q̃(x) - 2 ℱ(x)` omits the complex weight factor `r(x) = a_k²`.
For the genuine regular simple-spectrum pair `L = shiftWeightJumpSL 1` (`q(x) = -4`, `r(x) = -4`
on `(0, 1)`) and `Lt = zeroPotentialJumpSL` (`q̃ ≡ 0`), and for every `P : SpectralPairing L Lt`
and `x ∈ (0, 1)`:
1. The expanding-circle Remark 3.1 Eq. `(3.7)` residue sums converge to `-x / 2`
   (`remark31ResidueSum`),
2. Their spatial derivative is `remark31SpectralF L Lt P x = -1 / 2`,
3. The repaired formula recovers `Lt.q x - 2 * L.weightR x * remark31SpectralF L Lt P x = L.q x`,
4. The literal printed formula gives `Lt.q x - 2 * remark31SpectralF L Lt P x = 1 ≠ -4 = L.q x`. -/
theorem counterexample_literal_remark_3_1_missing_weight
    (P : SpectralPairing (shiftWeightJumpSL 1) zeroPotentialJumpSL)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) zeroPotentialJumpSL.b) :
    let L := shiftWeightJumpSL 1
    let Lt := zeroPotentialJumpSL
    Tendsto (fun N : ℕ ↦ remark31ResidueSum L Lt P N x) atTop (𝓝 (-(x : ℂ) / 2)) ∧
      remark31SpectralF L Lt P x = (-1 / 2 : ℂ) ∧
      Lt.q x - 2 * L.weightR x * remark31SpectralF L Lt P x = L.q x ∧
      Lt.q x - 2 * remark31SpectralF L Lt P x ≠ L.q x := by
  intro L Lt
  have hx1 : x ∈ Ioo (0 : ℝ) 1 := by simpa [Lt, zeroPotentialJumpSL_b] using hx
  have htend := shiftWeightJumpSL_remark31ResidueSum_tendsto 1 P hx1
  rw [shiftWeightJumpSL_integral_q_diff 1 ⟨hx1.1.le, hx1.2.le⟩, neg_one_mul] at htend
  have hxb : x < L.b := hx1.2
  have hxLt : x < Lt.b := by simpa [Lt, zeroPotentialJumpSL_b] using hx1.2
  have hr : L.weightR x = -4 := by
    rw [L.weightR_of_lt hxb]
    change (shiftWeightJumpSL 1).a₁ ^ 2 = -4
    dsimp only [shiftWeightJumpSL]
    ring_nf; rw [Complex.I_sq]; ring
  have hq1 : L.q x = -4 := by
    change 1 * Lt.weightR x = -4
    rw [one_mul, Lt.weightR_of_lt hxLt, zeroPotentialJumpSL_a₁]
    ring_nf; rw [Complex.I_sq]; ring
  have hq0 : Lt.q x = 0 := zeroPotentialJumpSL_q x
  have hder := hasDerivAt_shiftWeightJumpSL_remark31SpectralSumLimit 1 P hx1
  have hF : remark31SpectralF L Lt P x = (-1 / 2 : ℂ) := by
    rw [remark31SpectralF, hder.deriv, hq1, hq0, hr]
    norm_num
  refine ⟨htend, hF, ?_, ?_⟩
  · exact (repaired_remark_3_1_spectral_recovery 1 P hx1).symm
  · rw [hF, hq1, hq0]
    norm_num

end Papers.arxiv_2402_05697
