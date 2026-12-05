module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14671.OneSeminormSpectrum
public import Papers.arxiv_2402_14671.SimilarityWeighted

import PaperLib.Dynamics.Complex.BlaschkeProduct

/-!
# Section 5.2 Case 1 Spectral Corollaries and Errata Counterexamples

Composes `OneSeminormSpectrum.blaschkeWeightedCompOp_eq_rotIsoOp` (`A = 0`) with
`TwoSeminormSpectrum` to record the full Case 1 spectral classification of Section 5.2
(`main.tex` line 916), and compiles counterexamples on `HolUnitDisc` under all standing paper
assumptions for the source statement discrepancies in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_zero_periodic`
- `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_zero_aperiodic`
- `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_zero_exp_diophantine`
- `Papers.arxiv_2402_14671.main_tex_795_eigenfunction_zero_counterexample`
- `Papers.arxiv_2402_14671.main_tex_922_periodic_one_counterexample`
- `Papers.arxiv_2402_14671.main_tex_935_boundary_pole_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`, Section 5.2, Case 1, line 916):
  `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_zero_periodic`,
  `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_zero_aperiodic`,
  `Papers.arxiv_2402_14671.spectrum_blaschkeWeightedCompOp_zero_exp_diophantine`.
- Discrepancy witnesses corresponding to `README.md#formalization-notes`:
  - `main.tex` line 795: `Papers.arxiv_2402_14671.main_tex_795_eigenfunction_zero_counterexample`.
  - `main.tex` line 922: `Papers.arxiv_2402_14671.main_tex_922_periodic_one_counterexample`.
  - `main.tex` line 935: `Papers.arxiv_2402_14671.main_tex_935_boundary_pole_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` for full details on the counterexamples formalized below
and `TwoSeminormSpectrum.main_tex_907_unshifted_counterexample`.
-/

public section

namespace Papers.arxiv_2402_14671

open Complex Filter Metric Set Topology

/-! ### 1. Section 5.2 Case 1 (`A = 0`): composition with Section 5.1 spectra -/

/-- **Section 5.2 Case 1 (`A = 0`, periodic `β`)**: when `A = 0` and `β` is periodic, the
spectrum and point spectrum of `blaschkeWeightedCompOp hr0 u hAr β` coincide and equal
`{u * β ^ k | k : ℕ}` (`main.tex` line 916). -/
theorem spectrum_blaschkeWeightedCompOp_zero_periodic {r : ℝ} (hr0 : 0 < r) (u : Circle)
    (hAr : ∀ a ∈ (0 : Multiset ℂ), ‖a‖ ≤ r) {β : Circle} (hβ : IsPeriodicRotation β) :
    spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr β) =
        pointSpectrum (blaschkeWeightedCompOp hr0 u hAr β) ∧
      pointSpectrum (blaschkeWeightedCompOp hr0 u hAr β) =
        {μ : ℂ | ∃ k : ℕ, μ = (u : ℂ) * (β : ℂ) ^ k} := by
  rw [blaschkeWeightedCompOp_eq_rotIsoOp]
  exact spectrum_rotIsoOp_of_isPeriodicRotation u β hβ

/-- **Section 5.2 Case 1 (`A = 0`, aperiodic `β`)**: when `A = 0` and `β` is aperiodic, the point
spectrum of `blaschkeWeightedCompOp hr0 u hAr β` is `{u * β ^ k | k : ℕ}`, contained in the
spectrum, which lies in the unit circle (`main.tex` line 916). -/
theorem spectrum_blaschkeWeightedCompOp_zero_aperiodic {r : ℝ} (hr0 : 0 < r) (u : Circle)
    (hAr : ∀ a ∈ (0 : Multiset ℂ), ‖a‖ ≤ r) {β : Circle} (hβ : IsAperiodicRotation β) :
    pointSpectrum (blaschkeWeightedCompOp hr0 u hAr β) =
        {μ : ℂ | ∃ k : ℕ, μ = (u : ℂ) * (β : ℂ) ^ k} ∧
      pointSpectrum (blaschkeWeightedCompOp hr0 u hAr β) ⊆
        spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr β) ∧
      spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr β) ⊆ {μ : ℂ | ‖μ‖ = 1} := by
  rw [blaschkeWeightedCompOp_eq_rotIsoOp]
  exact spectrum_rotIsoOp_of_isAperiodicRotation u β hβ

/-- **Section 5.2 Case 1 (`A = 0`, Diophantine `β`)**: when `A = 0` and
`β = Circle.exp (2 * π * ξ)` with `ξ ∈ DiophantineOrderSet τ`, the corrected Diophantine
spectral exclusion holds (`main.tex` line 916). -/
theorem spectrum_blaschkeWeightedCompOp_zero_exp_diophantine {r : ℝ} (hr0 : 0 < r) (u : Circle)
    (hAr : ∀ a ∈ (0 : Multiset ℂ), ‖a‖ ≤ r) {τ ξ : ℝ} (hξ : ξ ∈ DiophantineOrderSet τ) :
    spectrum ℂ (blaschkeWeightedCompOp hr0 u hAr (Circle.exp (2 * Real.pi * ξ))) ⊆
      {(u : ℂ) * (Circle.exp (2 * Real.pi * x) : ℂ) |
        (x : ℝ) (_ : ¬ ∃ q : ℚ, (q : ℝ) = x)} ∪ {(u : ℂ)} := by
  rw [blaschkeWeightedCompOp_eq_rotIsoOp]
  exact spectrum_rotIsoOp_exp_diophantine u hξ

/-! ### 2. Compiling errata counterexamples on genuine carriers -/

/-- **Counterexample for `main.tex` line 795 (Section 3.3, Case 3)**: with `m = 1` (zero-free on
`ball 0 1`), elliptic aperiodic rotation `β = Circle.exp (2 * π * √2)`, `φ = (β : ℂ) • monom 1 1`,
`W = weightedCompOp 1 φ (mapsTo_rot β)` (invertible), eigenvalue `λ = (β : ℂ)` on the unit
circle, and nonzero eigenfunction `f = monom 1 1`, all standing assumptions hold yet
`extendDisc f 0 = 0` and `mulOp f` is not a unit. -/
theorem main_tex_795_eigenfunction_zero_counterexample :
    let β : Circle := Circle.exp (2 * Real.pi * Real.sqrt 2)
    let φ : HolUnitDisc := (β : ℂ) • monom 1 1
    let W := weightedCompOp (1 : HolUnitDisc) φ (mapsTo_rot β)
    let f : HolUnitDisc := monom 1 1
    Complex.IsEllipticAut (extendDisc φ) ∧
      IsAperiodicRotation β ∧
      IsUnit W ∧
      (∀ z ∈ ball (0 : ℂ) 1, extendDisc (1 : HolUnitDisc) z ≠ 0) ∧
      f ≠ 0 ∧
      W f = (β : ℂ) • f ∧
      (β : ℂ) ∈ pointSpectrum W ∩ {μ : ℂ | ‖μ‖ = 1} ∧
      extendDisc f 0 = 0 ∧
      ¬ IsUnit (mulOp f) := by
  intro β φ W f
  have hβ : IsAperiodicRotation β :=
    (isAperiodicRotation_exp_iff (Real.sqrt 2)).mpr irrational_sqrt_two
  have hell : Complex.IsEllipticAut (extendDisc φ) := by
    rw [Complex.isEllipticAut_iff]
    have hbij : Set.BijOn (extendDisc φ) (ball (0 : ℂ) 1) (ball 0 1) := by
      refine ⟨mapsTo_rot β, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ?_⟩
      · rw [extendDisc_smul, extendDisc_monom 1 hx, extendDisc_smul, extendDisc_monom 1 hy,
          pow_one, pow_one] at hxy
        exact mul_left_cancel₀ (Circle.coe_ne_zero β) hxy
      · refine ⟨((β⁻¹ : Circle) : ℂ) * y, by
          simpa [mem_ball, dist_zero_right, norm_mul] using hy, ?_⟩
        rw [extendDisc_smul, extendDisc_monom 1 (by
          simpa [mem_ball, dist_zero_right, norm_mul] using hy), pow_one, ← mul_assoc,
          ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
    refine ⟨differentiableOn_extendDisc φ, hbij, 0, mem_ball_self one_pos, ?_⟩
    rw [extendDisc_smul, extendDisc_monom 1 (mem_ball_self one_pos), pow_one, mul_zero]
  have hm0 : ∀ z ∈ ball (0 : ℂ) 1, extendDisc (1 : HolUnitDisc) z ≠ 0 := fun z hz ↦ by
    rw [extendDisc_one hz]
    exact one_ne_zero
  have huW : IsUnit W := (isUnit_weightedCompOp_iff 1 φ (mapsTo_rot β)).mpr ⟨
    (Complex.isEllipticAut_iff.mp hell).2.1, hm0⟩
  have hf0 : f ≠ 0 := by
    intro hf
    have hev := congrArg (fun g : HolUnitDisc ↦ extendDisc g (1 / 2 : ℂ)) hf
    have hhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    rw [extendDisc_monom 1 hhalf, pow_one, extendDisc_zero] at hev
    norm_num at hev
  have hWf : W f = (β : ℂ) • f := HolOpenDisk.ext_ball fun z hz ↦ by
    have hbz : (β : ℂ) * z ∈ ball (0 : ℂ) 1 := by
      simpa [mem_ball, dist_zero_right, norm_mul] using hz
    change extendDisc (weightedCompOp (1 : HolUnitDisc) φ (mapsTo_rot β) f) z =
      extendDisc ((β : ℂ) • f) z
    simp [φ, f, hz, hbz]
  have hmem : (β : ℂ) ∈ pointSpectrum W ∩ {μ : ℂ | ‖μ‖ = 1} :=
    ⟨⟨f, hf0, hWf⟩, Circle.norm_coe β⟩
  have hf_at_0 : extendDisc f 0 = 0 := by
    rw [extendDisc_monom 1 (mem_ball_self one_pos), pow_one]
  have hnot_u : ¬ IsUnit (mulOp f) := fun hu ↦
    (isUnit_mulOp_iff f).mp hu 0 (mem_ball_self one_pos) hf_at_0
  exact ⟨hell, hβ, huW, hm0, hf0, hWf, hmem, hf_at_0, hnot_u⟩

/-- **Counterexample for `main.tex` line 922 (Section 5.2, periodic case)**: the rotation
`β = (1 : Circle)` is periodic (`IsPeriodicRotation 1` with `orderOf 1 = 1`), yet admits no
integer `N ≥ 2` satisfying `(1 : Circle) ^ N = 1` and `(1 : Circle) ^ k ≠ 1` for `0 < k < N`,
while the spectral formula `spectrum ℂ W = ball 0 2` still holds for `r = 1/2, A = {0}, N = 1`. -/
theorem main_tex_922_periodic_one_counterexample :
    let hr0 : (0 : ℝ) < 1 / 2 := by norm_num
    let A : Multiset ℂ := {(0 : ℂ)}
    let hAr : ∀ a ∈ A, ‖a‖ ≤ 1 / 2 := fun a ha ↦ by
      rw [Multiset.mem_singleton.mp ha, norm_zero]
      norm_num
    IsPeriodicRotation (1 : Circle) ∧
      orderOf (1 : Circle) = 1 ∧
      ¬ (∃ N : ℕ, 2 ≤ N ∧ (1 : Circle) ^ N = 1 ∧
          ∀ k : ℕ, 0 < k → k < N → (1 : Circle) ^ k ≠ 1) ∧
      spectrum ℂ (blaschkeWeightedCompOp hr0 1 hAr 1) = ball (0 : ℂ) 2 := by
  intro hr0 A hAr
  obtain ⟨hper, hord, _, hspec⟩ := oneSeminormSpectrum_periodic_one_witness
  refine ⟨hper, hord, ?_, hspec⟩
  rintro ⟨N, hN2, _, hmin⟩
  exact hmin 1 one_pos (by omega) (pow_one (1 : Circle))

/-- **Counterexample for `main.tex` line 935 (Section 5.2, aperiodic Blaschke boundary pole)**:
for `r = 1 / 2`, `u = 1`, `A = {(1 / 2 : ℂ)}`, and `β = Circle.exp (2 * π * √2)`, all standing
hypotheses of Theorem 4.2 and Section 5.2 hold (`blaschkeWeightedCompOp hr0 1 hAr β` preserves
`discSeminorm` at radius `1 / 2`), yet at `z = 1 ∈ closedBall 0 1` the denominator
`1 - starRingEnd ℂ (1 / 2 : ℂ) * (1 / (1 / 2))` vanishes while the numerator `1 / (1 / 2) - 1 / 2`
is nonzero, and `z ↦ ‖blaschkeProduct 1 A (z / (1 / 2))‖` is unbounded on `ball 0 1` (hence not
well-defined/continuous on `closedBall 0 1`). -/
theorem main_tex_935_boundary_pole_counterexample :
    let hr0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hr1 : (1 / 2 : ℝ) < 1 := by norm_num
    let A : Multiset ℂ := {(1 / 2 : ℂ)}
    let hAr : ∀ a ∈ A, ‖a‖ ≤ 1 / 2 := fun a ha ↦ by
      rw [Multiset.mem_singleton.mp ha]
      norm_num
    let β : Circle := Circle.exp (2 * Real.pi * Real.sqrt 2)
    let mFun : ℂ → ℂ := fun z ↦ Complex.blaschkeProduct 1 A (z / ((1 / 2 : ℝ) : ℂ))
    Complex.IsUnitDiscBlaschkeZeros A ∧
      IsAperiodicRotation β ∧
      (∀ f : HolUnitDisc,
        discSeminorm hr0.le hr1 (blaschkeWeightedCompOp hr0 1 hAr β f) =
          discSeminorm hr0.le hr1 f) ∧
      (1 : ℂ) ∈ closedBall (0 : ℂ) 1 ∧
      1 - starRingEnd ℂ (1 / 2 : ℂ) * ((1 : ℂ) / ((1 / 2 : ℝ) : ℂ)) = 0 ∧
      (1 : ℂ) / ((1 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) ≠ 0 ∧
      ¬ BddAbove (norm '' (mFun '' ball (0 : ℂ) 1)) := by
  intro hr0 hr1 A hAr β mFun
  have hA : Complex.IsUnitDiscBlaschkeZeros A := by
    rw [Complex.isUnitDiscBlaschkeZeros_singleton]
    norm_num
  have hβ : IsAperiodicRotation β :=
    (isAperiodicRotation_exp_iff (Real.sqrt 2)).mpr irrational_sqrt_two
  refine ⟨hA, hβ, preserves_one_discSeminorm_of_blaschke_weightedComp hr0 hr1 1 hA hAr β,
    by simp, ?_, ?_, ?_⟩
  · rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
    push_cast
    norm_num
  · norm_num
  · rintro ⟨M, hM⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * max M 1)
    let x : ℝ := 1 - 1 / ((n : ℝ) + 2)
    have hx0 : 0 < x := by
      dsimp only [x]
      have hdiv : (1 : ℝ) / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hx1 : x < 1 := by
      dsimp only [x]
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    have hx_ball : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_of_nonneg hx0.le]
      exact hx1
    have hval : mFun (x : ℂ) = (((2 * x - 1 / 2) / (1 - x) : ℝ) : ℂ) := by
      dsimp only [mFun, A]
      rw [Complex.blaschkeProduct_singleton, Complex.blaschkeFactor_def, Circle.coe_one, one_mul]
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.conj_ofReal]
      push_cast
      ring
    have hnorm : ‖mFun (x : ℂ)‖ = |(2 * x - 1 / 2) / (1 - x)| := by
      rw [hval, Complex.norm_real, Real.norm_eq_abs]
    have h_gt_M : M < ‖mFun (x : ℂ)‖ := by
      have hden : 1 - x = 1 / ((n : ℝ) + 2) := by dsimp only [x]; ring
      have hx_half : (1 / 2 : ℝ) ≤ x := by
        dsimp only [x]
        have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) (by linarith)
        linarith
      have hnum_ge : (1 / 2 : ℝ) ≤ 2 * x - 1 / 2 := by linarith
      have hdiv_ge : ((n : ℝ) + 2) / 2 ≤ (2 * x - 1 / 2) / (1 - x) := by
        rw [hden, div_div_eq_mul_div, div_one]
        nlinarith
      have hnn : 0 ≤ (2 * x - 1 / 2) / (1 - x) :=
        div_nonneg (by linarith) (sub_pos.mpr hx1).le
      rw [hnorm, abs_of_nonneg hnn]
      have hM_lt : M < ((n : ℝ) + 2) / 2 := by
        have hlt1 : M ≤ max M 1 := le_max_left M 1
        linarith
      linarith
    have hle_M := hM ⟨mFun (x : ℂ), ⟨(x : ℂ), hx_ball, rfl⟩, rfl⟩
    linarith

end Papers.arxiv_2402_14671

end
