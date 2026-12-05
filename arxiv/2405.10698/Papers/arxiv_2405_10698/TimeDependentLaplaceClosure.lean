module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Roberts, Emir Sezik, Eloise Lardet,
   "Ratchet-mediated resetting: Current, efficiency, and exact solution", arXiv:2405.10698 (v1),
   https://arxiv.org/abs/2405.10698, DOI: https://doi.org/10.1088/1751-8121/ad62c9. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_10698.TimeDependentLaplaceSolution

/-!
# Full Laplace-Space BVP Closure: Mass Identity, Origin-Jump Solution, and `(B22)` Witness

This module continues Appendix B (`App:Sec:DensitySolutions`, `main.tex` lines 734–765) of
`arXiv:2405.10698v1`:
1. Mass conservation identity $1 - \Phi_0(s) = \frac{s}{s + r} + s \int_0^L \hat{P}_{R,0}(x, s)\,dx
   \ge \frac{s}{s + r} > 0$ (`one_sub_laplaceUnitJump_eq`).
2. Closed-form origin jump $\hat{J}_R^{[2]}(L^-, s) - \hat{J}_R^{[1]}(0^+, s) =
   \Phi_0(s) / (1 - \Phi_0(s))$ (`laplaceJDiff`) and coefficient vector `laplaceCoeffs`
   simultaneously solving `(B22)` and `(B23)`.
3. Full BVP instantiation of total Laplace-space probability conservation `1/s`
   (`laplaceSolution_total_prob_conservation`) and a `(B23)`-closed witness for the printed `(B22)`
   row-3 sign discrepancy (`printedLaplaceMatrix_row3_false_bvp_witness`).

## Source correspondence

* Appendix B (`App:Sec:DensitySolutions`), Eqs. `(B22)`–`(B23)` (`eq:BCsMatrixEq_Appendix`,
  `eq:JumpConditionResettingOrigin_Appendix`) and text lines 734–765 of `main.tex`.
-/

namespace Papers.arxiv_2405_10698

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Unit-forcing mass identity and full `(B22)`–`(B23)` BVP solution -/

/-- Mass conservation identity for unit forcing:
$1 - \Phi_0(s) = \frac{s}{s + r} + s \left(\int_0^a \hat{P}_{R,0}^{[1]} +
\int_a^L \hat{P}_{R,0}^{[2]}\right)$. -/
theorem one_sub_laplaceUnitJump_eq {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 ≤ s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    let c := laplaceUnitCoeffs h a L D₀ s r
    1 - laplaceUnitJump h a L D₀ s r =
      s / (s + r) +
        s * ((∫ x in (0 : ℝ)..a, laplacePR1 h a L D₀ s r 0 c x) +
          (∫ x in a..L, laplacePR2 h a L D₀ s r 0 c x)) := by
  intro c
  have hL : 0 < L := ha0.trans haL
  have hLa : L - a ≠ 0 := (sub_pos.mpr haL).ne'
  have hrs : 0 < r + s := by linarith
  have hsr_ne : s + r ≠ 0 := by linarith
  obtain ⟨hbc0, hbcL, hcont_a, hjump_a⟩ :=
    (laplaceMatrix_mulVec_iff hD.ne' c).mp (laplaceMatrix_mulVec_unitCoeffs r hh ha0 haL hD hs)
  let P_D := laplaceDiffDensity L s r D₀ 0
  let P_R1 := laplacePR1 h a L D₀ s r 0 c
  let P_R1' := laplacePR1Deriv h a L D₀ s r 0 c
  let P_R2 := laplacePR2 h a L D₀ s r 0 c
  let P_R2' := laplacePR2Deriv h a L D₀ s r 0 c
  have hPD_cont : ContinuousOn P_D (Set.Icc 0 L) :=
    (continuous_laplaceDiffDensity L s r D₀ 0).continuousOn
  have hPD_int_0a : IntervalIntegrable P_D volume 0 a :=
    (hPD_cont.mono (Set.Icc_subset_Icc_right haL.le)).intervalIntegrable_of_Icc ha0.le
  have hPD_int_aL : IntervalIntegrable P_D volume a L :=
    (hPD_cont.mono (Set.Icc_subset_Icc_left ha0.le)).intervalIntegrable_of_Icc haL.le
  have hPR1_cont : ContinuousOn P_R1 (Set.Icc 0 a) :=
    (continuous_laplacePR1 h a L D₀ s r 0 c).continuousOn
  have hPR1'_cont : ContinuousOn P_R1' (Set.Icc 0 a) :=
    (continuous_laplacePR1Deriv h a L D₀ s r 0 c).continuousOn
  have hPR2_cont : ContinuousOn P_R2 (Set.Icc a L) :=
    (continuous_laplacePR2 h a L D₀ s r 0 c).continuousOn
  have hPR2'_cont : ContinuousOn P_R2' (Set.Icc a L) :=
    (continuous_laplacePR2Deriv h a L D₀ s r 0 c).continuousOn
  have hPR1_int : IntervalIntegrable P_R1 volume 0 a := hPR1_cont.intervalIntegrable_of_Icc ha0.le
  have hPR2_int : IntervalIntegrable P_R2 volume a L := hPR2_cont.intervalIntegrable_of_Icc haL.le
  have hI_R1 : ∫ x in (0 : ℝ)..a, (s * P_R1 x - r * P_D x) =
      (D₀ * P_R1' a + (h / a) * P_R1 a) - (D₀ * P_R1' 0 + (h / a) * P_R1 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha0.le
      ((hPR1'_cont.const_mul D₀).add (hPR1_cont.const_mul (h / a)))
      (fun x _ ↦ by
        have h1 := ((@hasDerivAt_laplacePR1_ode h a L D₀ s r 0 c x ha0.ne' hD hr.le hs
          hden1).const_mul D₀).add ((hasDerivAt_laplacePR1 h a L D₀ s r 0 c x).const_mul (h / a))
        rwa [mul_div_cancel₀ _ hD.ne', sub_add_cancel] at h1)
      ((hPR1_int.const_mul s).sub (hPD_int_0a.const_mul r))
  have hI_R2 : ∫ x in a..L, (s * P_R2 x - r * P_D x) =
      (D₀ * P_R2' L - (h / (L - a)) * P_R2 L) - (D₀ * P_R2' a - (h / (L - a)) * P_R2 a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le haL.le
      ((hPR2'_cont.const_mul D₀).sub (hPR2_cont.const_mul (h / (L - a))))
      (fun x _ ↦ by
        have h1 := ((@hasDerivAt_laplacePR2_ode h a L D₀ s r 0 c x hLa hD hr.le hs
          hden2).const_mul D₀).sub
          ((hasDerivAt_laplacePR2 h a L D₀ s r 0 c x).const_mul (h / (L - a)))
        rwa [mul_div_cancel₀ _ hD.ne', add_sub_cancel_right] at h1)
      ((hPR2_int.const_mul s).sub (hPD_int_aL.const_mul r))
  have hbc0' : P_R1 0 = 0 := hbc0
  have hbcL' : P_R2 L = 0 := hbcL
  have hcont_a' : P_R1 a = P_R2 a := hcont_a
  have hjump_a' : D₀ * (P_R2' a - P_R1' a) = (h / a + h / (L - a)) * P_R1 a := hjump_a
  have hjump_0 : laplaceUnitJump h a L D₀ s r = D₀ * (P_R1' 0 - P_R2' L) :=
    laplaceUnitJump_eq_deriv_jump hh ha0 haL hD hs
  have hI_R1' : s * (∫ x in (0 : ℝ)..a, P_R1 x) - r * (∫ x in (0 : ℝ)..a, P_D x) =
      (D₀ * P_R1' a + (h / a) * P_R1 a) - D₀ * P_R1' 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hPR1_int.const_mul s) (hPD_int_0a.const_mul r), hI_R1,
      hbc0']; ring
  have hI_R2' : s * (∫ x in a..L, P_R2 x) - r * (∫ x in a..L, P_D x) =
      D₀ * P_R2' L - (D₀ * P_R2' a - (h / (L - a)) * P_R2 a) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hPR2_int.const_mul s) (hPD_int_aL.const_mul r), hI_R2,
      hbcL']; ring
  have hD_split : (∫ x in (0 : ℝ)..a, P_D x) + (∫ x in a..L, P_D x) = 1 / (s + r) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hPD_int_0a hPD_int_aL]
    simpa [P_D] using integral_laplaceDiffDensity 0 hL.ne' hD hrs
  have hsum : s * ((∫ x in (0 : ℝ)..a, P_R1 x) + (∫ x in a..L, P_R2 x)) -
      r * ((∫ x in (0 : ℝ)..a, P_D x) + (∫ x in a..L, P_D x)) =
      -laplaceUnitJump h a L D₀ s r := by
    linear_combination hI_R1' + hI_R2' - hjump_a' - (h / (L - a)) * hcont_a' + hjump_0
  rw [hD_split] at hsum
  have h1_eq : 1 - r * (1 / (s + r)) = s / (s + r) := by field_simp [hsr_ne]; ring
  linear_combination h1_eq - hsum

theorem s_div_add_le_one_sub_laplaceUnitJump {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 < s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    s / (s + r) ≤ 1 - laplaceUnitJump h a L D₀ s r := by
  rw [one_sub_laplaceUnitJump_eq hh ha0 haL hD hr hs.le hden1 hden2]
  have hI1 : 0 ≤ ∫ x in (0 : ℝ)..a,
      laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x :=
    intervalIntegral.integral_nonneg ha0.le fun x hx ↦
      laplaceUnitPR1_nonneg hh ha0 haL hD hr hs.le hden1 hden2 hx
  have hI2 : 0 ≤ ∫ x in a..L,
      laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x :=
    intervalIntegral.integral_nonneg haL.le fun x hx ↦
      laplaceUnitPR2_nonneg hh ha0 haL hD hr hs.le hden1 hden2 hx
  nlinarith

theorem one_sub_laplaceUnitJump_pos {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 < s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    0 < 1 - laplaceUnitJump h a L D₀ s r :=
  lt_of_lt_of_le (div_pos hs (by linarith))
    (s_div_add_le_one_sub_laplaceUnitJump hh ha0 haL hD hr hs hden1 hden2)

/-- Closed-form resetting origin jump
$\hat{J}_R^{[2]}(L^-, s) - \hat{J}_R^{[1]}(0^+, s) =
  \Phi_0(s) / (1 - \Phi_0(s))$ (`main.tex:764`). -/
noncomputable def laplaceJDiff (h a L D₀ s r : ℝ) : ℝ :=
  laplaceUnitJump h a L D₀ s r / (1 - laplaceUnitJump h a L D₀ s r)

theorem laplaceJDiff_def (h a L D₀ s r : ℝ) :
    laplaceJDiff h a L D₀ s r =
      laplaceUnitJump h a L D₀ s r / (1 - laplaceUnitJump h a L D₀ s r) := by rfl

/-- Full $4$-vector of resetting-phase coefficients
$\mathbf{c}(s) = (1 + j_{\mathrm{diff}}(s)) \mathbf{c}_0(s)$ solving `(B22)` and `(B23)`. -/
noncomputable def laplaceCoeffs (h a L D₀ s r : ℝ) : Fin 4 → ℝ :=
  (1 + laplaceJDiff h a L D₀ s r) • laplaceUnitCoeffs h a L D₀ s r

theorem laplaceCoeffs_def (h a L D₀ s r : ℝ) :
    laplaceCoeffs h a L D₀ s r =
      (1 + laplaceJDiff h a L D₀ s r) • laplaceUnitCoeffs h a L D₀ s r := by rfl

private lemma laplaceDiffNormConst_eq_mul_zero (s r D₀ jDiff : ℝ) :
    laplaceDiffNormConst s r D₀ jDiff = (1 + jDiff) * laplaceDiffNormConst s r D₀ 0 := by
  rw [laplaceDiffNormConst_def, laplaceDiffNormConst_def]; ring

private lemma laplaceRHS_eq_smul_zero (h a L D₀ s r jDiff : ℝ) :
    laplaceRHS h a L D₀ s r jDiff = (1 + jDiff) • laplaceRHS h a L D₀ s r 0 := by
  ext i
  rw [laplaceRHS_def, laplaceRHS_def]
  fin_cases i <;> simp only [Pi.smul_apply, smul_eq_mul]
  · change -laplacePart1 h a L D₀ s r jDiff 0 = (1 + jDiff) * (-laplacePart1 h a L D₀ s r 0 0)
    rw [laplacePart1_def, laplacePart1_def, laplaceDiffNormConst_eq_mul_zero]; ring
  · change -laplacePart2 h a L D₀ s r jDiff L = (1 + jDiff) * (-laplacePart2 h a L D₀ s r 0 L)
    rw [laplacePart2_def, laplacePart2_def, laplaceDiffNormConst_eq_mul_zero]; ring
  · change -(laplacePart1 h a L D₀ s r jDiff a - laplacePart2 h a L D₀ s r jDiff a) =
      (1 + jDiff) * (-(laplacePart1 h a L D₀ s r 0 a - laplacePart2 h a L D₀ s r 0 a))
    rw [laplacePart1_def, laplacePart1_def, laplacePart2_def, laplacePart2_def,
      laplaceDiffNormConst_eq_mul_zero]; ring
  · change -(laplacePart1Deriv h a L D₀ s r jDiff a - laplacePart2Deriv h a L D₀ s r jDiff a +
        (h / a + h / (L - a)) / D₀ * laplacePart1 h a L D₀ s r jDiff a) =
      (1 + jDiff) * (-(laplacePart1Deriv h a L D₀ s r 0 a - laplacePart2Deriv h a L D₀ s r 0 a +
        (h / a + h / (L - a)) / D₀ * laplacePart1 h a L D₀ s r 0 a))
    rw [laplacePart1Deriv_def, laplacePart1Deriv_def, laplacePart2Deriv_def,
      laplacePart2Deriv_def, laplacePart1_def, laplacePart1_def,
      laplaceDiffNormConst_eq_mul_zero]; ring

theorem laplacePR1_smul (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    laplacePR1 h a L D₀ s r jDiff ((1 + jDiff) • c) x =
      (1 + jDiff) * laplacePR1 h a L D₀ s r 0 c x := by
  rw [laplacePR1_def, laplacePR1_def, laplacePart1_def, laplacePart1_def,
    laplaceDiffNormConst_eq_mul_zero]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem laplacePR1Deriv_smul (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    laplacePR1Deriv h a L D₀ s r jDiff ((1 + jDiff) • c) x =
      (1 + jDiff) * laplacePR1Deriv h a L D₀ s r 0 c x := by
  rw [laplacePR1Deriv_def, laplacePR1Deriv_def, laplacePart1Deriv_def, laplacePart1Deriv_def,
    laplaceDiffNormConst_eq_mul_zero]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem laplacePR2_smul (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    laplacePR2 h a L D₀ s r jDiff ((1 + jDiff) • c) x =
      (1 + jDiff) * laplacePR2 h a L D₀ s r 0 c x := by
  rw [laplacePR2_def, laplacePR2_def, laplacePart2_def, laplacePart2_def,
    laplaceDiffNormConst_eq_mul_zero]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem laplacePR2Deriv_smul (h a L D₀ s r jDiff : ℝ) (c : Fin 4 → ℝ) (x : ℝ) :
    laplacePR2Deriv h a L D₀ s r jDiff ((1 + jDiff) • c) x =
      (1 + jDiff) * laplacePR2Deriv h a L D₀ s r 0 c x := by
  rw [laplacePR2Deriv_def, laplacePR2Deriv_def, laplacePart2Deriv_def, laplacePart2Deriv_def,
    laplaceDiffNormConst_eq_mul_zero]
  simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem one_add_laplaceJDiff_eq {h a L D₀ s r : ℝ}
    (hne : 1 - laplaceUnitJump h a L D₀ s r ≠ 0) :
    1 + laplaceJDiff h a L D₀ s r = 1 / (1 - laplaceUnitJump h a L D₀ s r) := by
  rw [laplaceJDiff_def]; field_simp [hne]; ring

/-- The explicit coefficient vector `laplaceCoeffs` solves the $4 \times 4$ matrix system
`(B22)` with jump parameter `laplaceJDiff`. -/
theorem laplaceMatrix_mulVec_coeffs {h a L D₀ s : ℝ} (r : ℝ)
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hs : 0 ≤ s) :
    (laplaceMatrix h a L D₀ s).mulVec (laplaceCoeffs h a L D₀ s r) =
      laplaceRHS h a L D₀ s r (laplaceJDiff h a L D₀ s r) := by
  rw [laplaceCoeffs_def, Matrix.mulVec_smul, laplaceMatrix_mulVec_unitCoeffs r hh ha0 haL hD hs,
    ← laplaceRHS_eq_smul_zero]

/-- The closed-form jump `laplaceJDiff` satisfies the origin jump closure `(B23)`. -/
theorem laplaceJDiff_eq_origin_jump {h a L D₀ s r : ℝ}
    (hne : 1 - laplaceUnitJump h a L D₀ s r ≠ 0) :
    let jDiff := laplaceJDiff h a L D₀ s r
    let c := laplaceCoeffs h a L D₀ s r
    jDiff =
      laplaceResetCurrent2 h a L D₀
          (laplacePR2 h a L D₀ s r jDiff c) (laplacePR2Deriv h a L D₀ s r jDiff c) L -
        laplaceResetCurrent1 h a D₀
          (laplacePR1 h a L D₀ s r jDiff c) (laplacePR1Deriv h a L D₀ s r jDiff c) 0 := by
  intro jDiff c
  rw [show laplacePR1 h a L D₀ s r jDiff c =
      fun x ↦ (1 + jDiff) * laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x from
      funext (laplacePR1_smul h a L D₀ s r jDiff _),
    show laplacePR1Deriv h a L D₀ s r jDiff c =
      fun x ↦ (1 + jDiff) * laplacePR1Deriv h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x from
      funext (laplacePR1Deriv_smul h a L D₀ s r jDiff _),
    show laplacePR2 h a L D₀ s r jDiff c =
      fun x ↦ (1 + jDiff) * laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x from
      funext (laplacePR2_smul h a L D₀ s r jDiff _),
    show laplacePR2Deriv h a L D₀ s r jDiff c =
      fun x ↦ (1 + jDiff) * laplacePR2Deriv h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x from
      funext (laplacePR2Deriv_smul h a L D₀ s r jDiff _)]
  have hmul :
      laplaceResetCurrent2 h a L D₀
          (fun x ↦ (1 + jDiff) * laplacePR2 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x)
          (fun x ↦ (1 + jDiff) * laplacePR2Deriv h a L D₀ s r 0
            (laplaceUnitCoeffs h a L D₀ s r) x) L -
        laplaceResetCurrent1 h a D₀
          (fun x ↦ (1 + jDiff) * laplacePR1 h a L D₀ s r 0 (laplaceUnitCoeffs h a L D₀ s r) x)
          (fun x ↦ (1 + jDiff) * laplacePR1Deriv h a L D₀ s r 0
            (laplaceUnitCoeffs h a L D₀ s r) x) 0 =
        (1 + jDiff) * laplaceUnitJump h a L D₀ s r := by
    simp only [laplaceUnitJump_def, laplaceResetCurrent2_def, laplaceResetCurrent1_def]; ring
  rw [hmul]; dsimp only [jDiff]; rw [one_add_laplaceJDiff_eq hne, laplaceJDiff_def]; ring

/-- Full BVP instantiation of total Laplace-space probability conservation:
$\int_0^L \hat{P}_D(x, s)\,dx + \int_0^a \hat{P}_R^{[1]}(x, s)\,dx +
\int_a^L \hat{P}_R^{[2]}(x, s)\,dx = 1 / s$. -/
theorem laplaceSolution_total_prob_conservation {h a L D₀ s r : ℝ}
    (hh : 0 < h) (ha0 : 0 < a) (haL : a < L) (hD : 0 < D₀) (hr : 0 < r) (hs : 0 < s)
    (hden1 : (r + s) * h ^ 2 - D₀ * r ^ 2 * a ^ 2 ≠ 0)
    (hden2 : (r + s) * h ^ 2 - D₀ * r ^ 2 * (L - a) ^ 2 ≠ 0) :
    let jDiff := laplaceJDiff h a L D₀ s r
    let c := laplaceCoeffs h a L D₀ s r
    (∫ x in (0 : ℝ)..L, laplaceDiffDensity L s r D₀ jDiff x) +
      (∫ x in (0 : ℝ)..a, laplacePR1 h a L D₀ s r jDiff c x) +
      (∫ x in a..L, laplacePR2 h a L D₀ s r jDiff c x) = 1 / s := by
  intro jDiff c
  have hL : 0 < L := ha0.trans haL
  have hrs : 0 < r + s := by linarith
  have hne := (one_sub_laplaceUnitJump_pos hh ha0 haL hD hr hs hden1 hden2).ne'
  obtain ⟨hbc0, hbcL, hcont_a, hjump_a⟩ :=
    (laplaceMatrix_mulVec_iff hD.ne' c).mp (laplaceMatrix_mulVec_coeffs r hh ha0 haL hD hs.le)
  exact laplace_total_prob_conservation ha0 haL hD.ne' hs.ne'
    (continuous_laplaceDiffDensity L s r D₀ jDiff).continuousOn
    (continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_laplaceDiffDensityDeriv jDiff x hD hrs.le).continuousAt).continuousOn
    (fun x _ ↦ hasDerivAt_laplaceDiffDensityDeriv jDiff x hD hrs.le)
    (continuous_laplacePR1 h a L D₀ s r jDiff c).continuousOn
    (continuous_laplacePR1Deriv h a L D₀ s r jDiff c).continuousOn
    (fun x _ ↦ hasDerivAt_laplacePR1 h a L D₀ s r jDiff c x)
    (fun x _ ↦ @hasDerivAt_laplacePR1_ode h a L D₀ s r jDiff c x ha0.ne' hD hr.le hs.le hden1)
    (continuous_laplacePR2 h a L D₀ s r jDiff c).continuousOn
    (continuous_laplacePR2Deriv h a L D₀ s r jDiff c).continuousOn
    (fun x _ ↦ hasDerivAt_laplacePR2 h a L D₀ s r jDiff c x)
    (fun x _ ↦ @hasDerivAt_laplacePR2_ode h a L D₀ s r jDiff c x (sub_pos.mpr haL).ne'
      hD hr.le hs.le hden2)
    hbc0 hbcL hcont_a hjump_a (laplaceDiffDensity_jump jDiff hL.ne' hD hrs)
    (laplaceJDiff_eq_origin_jump hne)

/-! ### Full `(B23)`-closed witness for `(B22)` row-3 sign discrepancy -/

private lemma unitCoeffs_witness_hom2_pos :
    let c := laplaceUnitCoeffs 2 1 2 1 3 1
    0 < c 2 * laplaceHomA2 2 1 2 1 3 1 + c 3 * laplaceHomB2 2 1 2 1 3 1 := by
  let u0 : ℝ := -laplacePart1 2 1 2 1 3 1 0 0
  let rhs3 : ℝ := laplaceRHS 2 1 2 1 3 1 0 3
  let c0 : ℝ := (6 * Real.exp 1 * u0 - rhs3) / (2 * Real.exp (-3) + 6 * Real.exp 1)
  let c1 : ℝ := u0 - c0
  let cw : Fin 4 → ℝ := ![c0, c1, Real.exp (-6) * c0, Real.exp 2 * c1]
  have hR1 : Real.sqrt ((2 : ℝ) ^ 2 + 4 * 1 * 1 ^ 2 * 3) = 4 := by
    rw [show (2 : ℝ) ^ 2 + 4 * 1 * 1 ^ 2 * 3 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR2 : Real.sqrt ((2 : ℝ) ^ 2 + 4 * 1 * (2 - 1) ^ 2 * 3) = 4 := by
    rw [show (2 : ℝ) ^ 2 + 4 * 1 * (2 - 1) ^ 2 * 3 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hq : laplaceRate 3 1 1 = 2 := by
    rw [laplaceRate_def, show ((3 : ℝ) + 1) / 1 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA : laplaceDiffNormConst 3 1 1 0 = 1 / 4 := by
    rw [laplaceDiffNormConst_def, show (1 : ℝ) * (1 + 3) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  have ha10 : laplaceHomA1 2 1 1 3 0 = 1 := by simp [laplaceHomA1_def]
  have hb10 : laplaceHomB1 2 1 1 3 0 = 1 := by simp [laplaceHomB1_def]
  have ha11 : laplaceHomA1 2 1 1 3 1 = Real.exp (-3) := by
    rw [laplaceHomA1_def, hR1]; congr 1; norm_num
  have hb11 : laplaceHomB1 2 1 1 3 1 = Real.exp 1 := by
    rw [laplaceHomB1_def, hR1]; congr 1; norm_num
  have ha11' : laplaceHomA1Deriv 2 1 1 3 1 = -3 * Real.exp (-3) := by
    rw [laplaceHomA1Deriv_def, hR1, ha11]; norm_num
  have hb11' : laplaceHomB1Deriv 2 1 1 3 1 = Real.exp 1 := by
    rw [laplaceHomB1Deriv_def, hR1, hb11]; norm_num
  have ha21 : laplaceHomA2 2 1 2 1 3 1 = Real.exp 3 := by
    rw [laplaceHomA2_def, hR2]; congr 1; norm_num
  have hb21 : laplaceHomB2 2 1 2 1 3 1 = Real.exp (-1) := by
    rw [laplaceHomB2_def, hR2]; congr 1; norm_num
  have ha22 : laplaceHomA2 2 1 2 1 3 2 = Real.exp 6 := by
    rw [laplaceHomA2_def, hR2]; congr 1; norm_num
  have hb22 : laplaceHomB2 2 1 2 1 3 2 = Real.exp (-2) := by
    rw [laplaceHomB2_def, hR2]; congr 1; norm_num
  have ha21' : laplaceHomA2Deriv 2 1 2 1 3 1 = 3 * Real.exp 3 := by
    rw [laplaceHomA2Deriv_def, hR2, ha21]; norm_num
  have hb21' : laplaceHomB2Deriv 2 1 2 1 3 1 = -Real.exp (-1) := by
    rw [laplaceHomB2Deriv_def, hR2, hb21]; norm_num
  have hg1_0 : laplacePart1 2 1 2 1 3 1 0 0 =
      (Real.cosh 2 + 4 * Real.sinh 2) / (60 * Real.sinh 2) := by
    rw [laplacePart1_def, hA, hq]; norm_num [Real.cosh_neg, Real.sinh_neg]; ring
  have hg2_2 : laplacePart2 2 1 2 1 3 1 0 2 = laplacePart1 2 1 2 1 3 1 0 0 := by
    rw [laplacePart2_def, hg1_0, hA, hq]; norm_num; ring
  have hg1_1 : laplacePart1 2 1 2 1 3 1 0 1 = 1 / (60 * Real.sinh 2) := by
    rw [laplacePart1_def, hA, hq]; norm_num; ring
  have hg2_1 : laplacePart2 2 1 2 1 3 1 0 1 = 1 / (60 * Real.sinh 2) := by
    rw [laplacePart2_def, hA, hq]; norm_num; ring
  have hg1'_1 : laplacePart1Deriv 2 1 2 1 3 1 0 1 = -8 / (60 * Real.sinh 2) := by
    rw [laplacePart1Deriv_def, hA, hq]; norm_num; ring
  have hg2'_1 : laplacePart2Deriv 2 1 2 1 3 1 0 1 = 8 / (60 * Real.sinh 2) := by
    rw [laplacePart2Deriv_def, hA, hq]; norm_num; ring
  have hrhs3 : rhs3 = 12 / (60 * Real.sinh 2) := by
    dsimp only [rhs3]; rw [laplaceRHS_def]
    change -(laplacePart1Deriv 2 1 2 1 3 1 0 1 - laplacePart2Deriv 2 1 2 1 3 1 0 1 +
      (2 / 1 + 2 / (2 - 1)) / 1 * laplacePart1 2 1 2 1 3 1 0 1) = 12 / (60 * Real.sinh 2)
    rw [hg1'_1, hg2'_1, hg1_1]; ring
  have hden : 2 * Real.exp (-3) + 6 * Real.exp 1 ≠ 0 := by positivity
  have hexp6 : Real.exp 6 * Real.exp (-6) = 1 := by rw [← Real.exp_add]; norm_num
  have hexp2 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have hexp3 : Real.exp 3 * Real.exp (-6) = Real.exp (-3) := by rw [← Real.exp_add]; norm_num
  have hexp1 : Real.exp (-1) * Real.exp 2 = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hc0_eq : (2 * Real.exp (-3) + 6 * Real.exp 1) * c0 = 6 * Real.exp 1 * u0 - rhs3 := by
    dsimp only [c0]; exact mul_div_cancel₀ _ hden
  have hcw0 : cw 0 = c0 := rfl
  have hcw1 : cw 1 = c1 := rfl
  have hcw2 : cw 2 = Real.exp (-6) * c0 := rfl
  have hcw3 : cw 3 = Real.exp 2 * c1 := rfl
  have hsol_w : (laplaceMatrix 2 1 2 1 3).mulVec cw = laplaceRHS 2 1 2 1 3 1 0 := by
    refine (laplaceMatrix_mulVec_iff one_ne_zero cw).mpr ⟨?_, ?_, ?_, ?_⟩
    · rw [laplacePR1_def, hcw0, hcw1, ha10, hb10]; dsimp only [c1, u0]; ring
    · rw [laplacePR2_def, hcw2, hcw3, ha22, hb22, hg2_2]
      dsimp only [c1, u0]; linear_combination c0 * hexp6 + (u0 - c0) * hexp2
    · rw [laplacePR1_def, laplacePR2_def, hcw0, hcw1, hcw2, hcw3, ha11, hb11, ha21, hb21,
        hg1_1, hg2_1]
      linear_combination -c0 * hexp3 - c1 * hexp1
    · rw [laplacePR2Deriv_def, laplacePR1Deriv_def, laplacePR1_def, hcw0, hcw1, hcw2, hcw3,
        ha11, hb11, ha11', hb11', ha21', hb21', hg1'_1, hg2'_1, hg1_1]
      dsimp only [c1]; linear_combination 3 * c0 * hexp3 - (u0 - c0) * hexp1 + hc0_eq - hrhs3
  have hcw_eq := laplaceUnitCoeffs_unique (by norm_num) (by norm_num) (by norm_num) one_pos
    (by norm_num) hsol_w
  rw [← hcw_eq]; change 0 < Real.exp (-6) * c0 * _ + Real.exp 2 * c1 * _; rw [ha21, hb21]
  have hsh2 : 0 < Real.sinh 2 := Real.sinh_pos_iff.mpr (by norm_num)
  have hnum_pos : 0 < -20 + 12 * Real.exp (-4) + 12 * Real.exp 1 - 12 * Real.exp (-3) := by
    have hsum : (65 / 24 : ℝ) ≤ Real.exp 1 := by
      have h1 := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) zero_le_one 5
      have h2 : ∑ i ∈ Finset.range 5, (1 : ℝ) ^ i / (Nat.factorial i : ℝ) = 65 / 24 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have he3_lt : Real.exp (-3) < 1 / 19 := by
      rw [Real.exp_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul, one_div]
      exact inv_strictAnti₀ (by norm_num)
        (by linarith [show (65 / 24 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 by gcongr,
          show (19 : ℝ) < (65 / 24 : ℝ) ^ 3 by norm_num])
    linarith [Real.exp_pos (-4)]
  have h2_ne : Real.exp 2 - Real.exp (-2) ≠ 0 :=
    sub_ne_zero.mpr (Real.exp_lt_exp.mpr (by norm_num : (-2 : ℝ) < 2)).ne'
  have hu0_eq : 60 * Real.sinh 2 * u0 = -(5 * Real.exp 2 - 3 * Real.exp (-2)) / 2 := by
    dsimp only [u0]; rw [hg1_0, Real.cosh_eq, Real.sinh_eq]; field_simp [h2_ne]; ring
  have hm22 : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; norm_num
  have hm24 : Real.exp (-2) * Real.exp (-2) = Real.exp (-4) := by rw [← Real.exp_add]; norm_num
  have hm1 : Real.exp (-6) * Real.exp 3 = Real.exp (-3) := by rw [← Real.exp_add]; norm_num
  have hm2 : Real.exp 2 * Real.exp (-1) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hm3 : Real.exp 1 * Real.exp (-3) = Real.exp (-2) := by rw [← Real.exp_add]; norm_num
  have hrhs3_eq : 60 * Real.sinh 2 * rhs3 = 12 := by rw [hrhs3]; field_simp [hsh2.ne']
  have hcomb : Real.exp (-6) * c0 * Real.exp 3 + Real.exp 2 * c1 * Real.exp (-1) =
      (-20 + 12 * Real.exp (-4) + 12 * Real.exp 1 - 12 * Real.exp (-3)) /
        (60 * Real.sinh 2 * (2 * Real.exp (-3) + 6 * Real.exp 1)) := by
    refine (eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) hsh2.ne') hden)).mpr ?_
    have hLHS : (Real.exp (-6) * c0 * Real.exp 3 + Real.exp 2 * c1 * Real.exp (-1)) *
          (2 * Real.exp (-3) + 6 * Real.exp 1) =
        8 * Real.exp (-2) * u0 + (Real.exp 1 - Real.exp (-3)) * rhs3 := by
      dsimp only [c1]
      linear_combination (Real.exp (-3) - Real.exp 1) * hc0_eq +
        (c0 * (2 * Real.exp (-3) + 6 * Real.exp 1)) * hm1 +
        ((u0 - c0) * (2 * Real.exp (-3) + 6 * Real.exp 1)) * hm2 + (8 * u0) * hm3
    calc (Real.exp (-6) * c0 * Real.exp 3 + Real.exp 2 * c1 * Real.exp (-1)) *
          (60 * Real.sinh 2 * (2 * Real.exp (-3) + 6 * Real.exp 1))
        = 60 * Real.sinh 2 * ((Real.exp (-6) * c0 * Real.exp 3 +
            Real.exp 2 * c1 * Real.exp (-1)) * (2 * Real.exp (-3) + 6 * Real.exp 1)) := by ring
      _ = 8 * Real.exp (-2) * (60 * Real.sinh 2 * u0) +
            (Real.exp 1 - Real.exp (-3)) * (60 * Real.sinh 2 * rhs3) := by rw [hLHS]; ring
      _ = -20 * (Real.exp (-2) * Real.exp 2) + 12 * (Real.exp (-2) * Real.exp (-2)) +
            (Real.exp 1 - Real.exp (-3)) * 12 := by rw [hu0_eq, hrhs3_eq]; ring
      _ = _ := by rw [hm22, hm24]; ring
  rw [hcomb]; exact div_pos hnum_pos (mul_pos (mul_pos (by norm_num) hsh2) (by positivity))

/-- Full `(B23)`-closed witness for `printedLaplaceMatrix_row3_false` at
`(h, a, L, D₀, s, r) = (2, 1, 2, 1, 3, 1)`: `laplaceCoeffs 2 1 2 1 3 1` solves all four rows of
the repaired `(B22)` system AND the origin jump closure `(B23)` with
`jDiff = laplaceJDiff 2 1 2 1 3 1`, has nonzero region-2 homogeneous contribution at $x = a$,
and violates row 3 of `printedLaplaceMatrix 2 1 2 1 3`. -/
theorem printedLaplaceMatrix_row3_false_bvp_witness :
    let jDiff := laplaceJDiff 2 1 2 1 3 1
    let c := laplaceCoeffs 2 1 2 1 3 1
    (laplaceMatrix 2 1 2 1 3).mulVec c = laplaceRHS 2 1 2 1 3 1 jDiff ∧
      jDiff =
        laplaceResetCurrent2 2 1 2 1
            (laplacePR2 2 1 2 1 3 1 jDiff c) (laplacePR2Deriv 2 1 2 1 3 1 jDiff c) 2 -
          laplaceResetCurrent1 2 1 1
            (laplacePR1 2 1 2 1 3 1 jDiff c) (laplacePR1Deriv 2 1 2 1 3 1 jDiff c) 0 ∧
      c 2 * laplaceHomA2 2 1 2 1 3 1 + c 3 * laplaceHomB2 2 1 2 1 3 1 ≠ 0 ∧
      (printedLaplaceMatrix 2 1 2 1 3).mulVec c 2 ≠ laplaceRHS 2 1 2 1 3 1 jDiff 2 ∧
      (printedLaplaceMatrix 2 1 2 1 3).mulVec c ≠ laplaceRHS 2 1 2 1 3 1 jDiff := by
  intro jDiff c
  have hB22 := laplaceMatrix_mulVec_coeffs (h := 2) (a := 1) (L := 2) (D₀ := 1) (s := 3) 1
    (by norm_num) (by norm_num) (by norm_num) one_pos (by norm_num)
  have h1mPhi_pos := one_sub_laplaceUnitJump_pos (h := 2) (a := 1) (L := 2) (D₀ := 1) (s := 3)
    (r := 1) (by norm_num) (by norm_num) (by norm_num) one_pos one_pos (by norm_num)
    (by norm_num) (by norm_num)
  have hB23 := laplaceJDiff_eq_origin_jump h1mPhi_pos.ne'
  have h1j_pos : 0 < 1 + jDiff := by
    dsimp only [jDiff]
    rw [one_add_laplaceJDiff_eq h1mPhi_pos.ne']
    exact one_div_pos.mpr h1mPhi_pos
  have hhom_ne : c 2 * laplaceHomA2 2 1 2 1 3 1 + c 3 * laplaceHomB2 2 1 2 1 3 1 ≠ 0 := by
    have hc_eq : c 2 * laplaceHomA2 2 1 2 1 3 1 + c 3 * laplaceHomB2 2 1 2 1 3 1 =
        (1 + jDiff) * (laplaceUnitCoeffs 2 1 2 1 3 1 2 * laplaceHomA2 2 1 2 1 3 1 +
          laplaceUnitCoeffs 2 1 2 1 3 1 3 * laplaceHomB2 2 1 2 1 3 1) := by
      dsimp only [c]; rw [laplaceCoeffs_def]; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [hc_eq]; exact (mul_pos h1j_pos unitCoeffs_witness_hom2_pos).ne'
  have hrow3 := printedLaplaceMatrix_row3_false
    ((laplaceMatrix_mulVec_iff one_ne_zero c).mp hB22).2.2.1 hhom_ne
  exact ⟨hB22, hB23, hhom_ne, hrow3, fun heq ↦ hrow3 (congrFun heq 2)⟩

end

end Papers.arxiv_2405_10698
