module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. A. Galyaev, Yu. L. Sachkov,
   "Lorentzian problems on the Heisenberg group" ("Лоренцева задача на группе Гейзенберга"),
   arXiv:2407.07379 (2025-07-08), https://arxiv.org/abs/2407.07379. Original paper copyright
   (c) 2024-2025 I. A. Galyaev, Yu. L. Sachkov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07379.ThirdAbnormal
public import Papers.arxiv_2407_07379.ThirdNormal

/-!
# Third Lorentzian Problem on the Heisenberg Group: Pontryagin Maximum Principle and Extremals

Unified interface re-exporting the third left-invariant Lorentzian problem on `ℝ × ℝ × ℝ`:
control system, covector equivalence, abnormal PMP classification and extremals (`ThirdAbnormal`),
and normal PMP classification, Hamiltonian ODEs, and unit-speed geodesics (`ThirdNormal`), together
with the `ν < 0` Pontryagin scaling reduction and a joint non-vacuity witness.

## Main declarations

In `namespace Papers.arxiv_2407_07379`:

* `pontryagin3_neg_eq_mul_norm`, `isGreatest_pontryagin3_neg_iff`, `leftInvHam3_smul`: scaling
  reduction from arbitrary `ν < 0` to the canonical normal parameter `ν = -1` (line 641).
* `nonvacuity_problem3_witness`: joint non-vacuity witness exhibiting nondegenerate abnormal and
  unit-speed timelike normal extremals of positive Lorentzian length.
* `pontryagin3_pos_nu_sign_witness`: concrete sign-slip witness for `main.tex` line 633 vs line 638
  (`+ ν` vs `- ν` at `ν = -1`).
* Re-exports all public declarations of `ThirdAbnormal` and `ThirdNormal`.

## Source correspondence

* `main.tex` (`arXiv:2407.07379`, 2025-07-08, Section 4,
  lines 605–792; scaling reduction at line 641).

## Formalization Notes

* Subsection 4.1, line 633 (`arXiv:2407.07379`, 2025-07-08): writes
  `+ ν √(u₁² - u₂² - u₃²)` with `ν ≤ 0`, whereas line 638 uses `- ν √(u₁² - u₂² - u₃²)` so that
  normal (`ν = -1`) maximizers yield `+ √(u₁² - u₂² - u₃²)` (`pontryagin3_pos_nu_sign_witness`).
* Subsection 4.2, line 730 and Subsection 4.3, line 777 (`arXiv:2407.07379`, 2025-07-08): in
  `z = h₃ t - c h₂₀ t² - c³ t³ / 3`, the linear coefficient written `h₃` omits the subscript `0` and
  denotes `h₃₀` rather than `h₃(t) = h₃₀ - 2 c h₂₀ t - 2 c³ t²` (`abnTraj3_z_sub_zero_witness`,
  `normTraj3_z_sub_zero_witness`).
-/

public section

noncomputable section

namespace Papers.arxiv_2407_07379

/-- Scaling identity reducing `pontryagin3 ν h u` for `ν < 0` to
`(-ν) * pontryagin3Norm ((-ν)⁻¹ • h) u` (Subsection 4.1, line 641). -/
theorem pontryagin3_neg_eq_mul_norm {ν : ℝ} (hν : ν < 0) (h u : ℝ × ℝ × ℝ) :
    pontryagin3 ν h u = (-ν) * pontryagin3Norm ((-ν)⁻¹ • h) u := by
  have hne : -ν ≠ 0 := (neg_pos.mpr hν).ne'
  rw [pontryagin3_def, pontryagin3Norm_eq]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  calc u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 - ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)
      = u.1 * ((-ν) * ((-ν)⁻¹ * h.1)) + u.2.1 * ((-ν) * ((-ν)⁻¹ * h.2.1)) +
          u.2.2 * ((-ν) * ((-ν)⁻¹ * h.2.2)) - ν * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) := by
        simp only [mul_inv_cancel_left₀ hne]
    _ = (-ν) * (u.1 * ((-ν)⁻¹ * h.1) + u.2.1 * ((-ν)⁻¹ * h.2.1) + u.2.2 * ((-ν)⁻¹ * h.2.2) +
          √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2)) := by ring

/-- Equivalence of PMP maximization over `controlSet3` for `ν < 0` and the normalized case `ν = -1`
with rescaled covector `(-ν)⁻¹ • h` (Subsection 4.1, line 641). -/
theorem isGreatest_pontryagin3_neg_iff {ν : ℝ} (hν : ν < 0) (h u₀ : ℝ × ℝ × ℝ)
    (hu₀ : u₀ ∈ controlSet3) :
    IsGreatest ((pontryagin3 ν h) '' controlSet3) (pontryagin3 ν h u₀) ↔
      IsGreatest ((pontryagin3Norm ((-ν)⁻¹ • h)) '' controlSet3)
        (pontryagin3Norm ((-ν)⁻¹ • h) u₀) := by
  have hpos : 0 < -ν := neg_pos.mpr hν
  constructor
  · rintro ⟨_, hmax⟩
    refine ⟨⟨u₀, hu₀, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    have hle := hmax ⟨u, hu, rfl⟩
    rw [pontryagin3_neg_eq_mul_norm hν h u, pontryagin3_neg_eq_mul_norm hν h u₀] at hle
    exact le_of_mul_le_mul_left hle hpos
  · rintro ⟨_, hmax⟩
    refine ⟨⟨u₀, hu₀, rfl⟩, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    rw [pontryagin3_neg_eq_mul_norm hν h u, pontryagin3_neg_eq_mul_norm hν h u₀]
    exact mul_le_mul_of_nonneg_left (hmax ⟨u, hu, rfl⟩) hpos.le

/-- Linearity of `leftInvHam3 q` under scalar multiplication `c • p`. -/
theorem leftInvHam3_smul (c : ℝ) (q p : ℝ × ℝ × ℝ) :
    leftInvHam3 q (c • p) = c • leftInvHam3 q p := by
  rw [← leftInvHam3Equiv_apply, ← leftInvHam3Equiv_apply]
  exact (leftInvHam3Equiv q).map_smul c p

/-- Joint non-vacuity witness for the third Lorentzian problem exhibiting nondegenerate abnormal
and unit-speed timelike normal extremals of positive Lorentzian length. -/
theorem nonvacuity_problem3_witness :
    ((1 : ℝ), (1 : ℝ)) ≠ (0, 0) ∧ abnConstC3 1 1 ≠ 0 ∧
      IsAdmissible3 (abnTraj3 1 1) (0, 0, 0) (abnTraj3 1 1 1) 1 ∧
      IsAdmissible3 (normTraj3 1 1) (0, 0, 0) (normTraj3 1 1 1) 1 ∧
      lorentzianLength3 (normTraj3 1 1) 1 = 1 ∧ 0 < lorentzianLength3 (normTraj3 1 1) 1 := by
  refine ⟨by norm_num, ?_, isAdmissible3_abnTraj3 1 1 zero_le_one,
    isAdmissible3_normTraj3 1 1 zero_le_one, lorentzianLength3_normTraj3 1 1 zero_le_one, ?_⟩
  · intro h0
    rw [abnConstC3_def] at h0
    have hsq : √((1 : ℝ) ^ 2 + 1 ^ 2) = 1 := by linarith
    have hs := congrArg (· ^ 2) hsq
    rw [Real.sq_sqrt (by positivity)] at hs
    norm_num at hs
  · rw [lorentzianLength3_normTraj3 1 1 zero_le_one]
    exact zero_lt_one

/-- Concrete sign-slip witness for `main.tex` line 633 (`+ ν` vs `- ν` at
`ν = -1`): at `h = (-1, 0, 0)` and unit-speed control `u = (1, 0, 0) ∈ controlSet3`, the `+ ν`
formula of line 633 evaluates to `-2`, whereas `pontryagin3 (-1) h u = pontryagin3Norm h u = 0`
(matching line 638) achieves the global maximum of `pontryagin3Norm h` on `controlSet3`. -/
theorem pontryagin3_pos_nu_sign_witness :
    let h : ℝ × ℝ × ℝ := (-1, 0, 0)
    let u : ℝ × ℝ × ℝ := (1, 0, 0)
    u ∈ controlSet3 ∧
      u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 +
        (-1 : ℝ) * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) = -2 ∧
      pontryagin3 (-1) h u = 0 ∧
      pontryagin3 (-1) h u ≠
        u.1 * h.1 + u.2.1 * h.2.1 + u.2.2 * h.2.2 +
          (-1 : ℝ) * √(u.1 ^ 2 - u.2.1 ^ 2 - u.2.2 ^ 2) := by
  dsimp only
  refine ⟨mem_controlSet3_iff.mpr ⟨by norm_num, zero_le_one⟩, ?_, ?_, ?_⟩
  · norm_num
  · rw [pontryagin3_def]; norm_num
  · rw [pontryagin3_def]; norm_num

end Papers.arxiv_2407_07379

end
