module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saee A. Joshi, Vinayak M. Sholapurkar,
   "Completely hyperexpansive operators with finite rank defect operator and de Branges-Rovnyak
   spaces", arXiv:2405.14694v1, https://arxiv.org/abs/2405.14694v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14694.MainTheorem

import PaperLib.Analysis.DeBrangesRovnyak.PolynomialDensity

/-!
# Examples 4.1–4.2, Corollary 1.2 (Boundary Case on $\mathbb{T}$), and Counterexamples

Formalizes the concrete point-mass examples (Examples 4.1 and 4.2, lines 496–506) and the
Chevrot–Guillot–Ransford boundary-measure corollary (Corollary 1.2, lines 189–191
and 511–528) deduced from Theorem 1.3 (`MainTheorem.lean`), together with compiling
counterexamples documenting the compiled-source discrepancies recorded in
`README.md#formalization-notes`.

## Main declarations

* `Papers.«arxiv-2405.14694».example_delta_zero`: Example 4.1 (`μ = δ_0`, `A_0 = 1/√2`, `B_0 = 0`).
* `Papers.«arxiv-2405.14694».example_delta_half`: Example 4.2 (`μ = δ_{1/2}`,
  `A_{1/2} = √((9 - √65) / 2)`, `B_{1/2} = (9 - √65) / 4`).
* `Papers.«arxiv-2405.14694».sameHilbertSubspaceOfHardy_circle_iff`: Corollary 1.2,
  deducing the boundary-measure characterization on `Metric.sphere (0 : ℂ) 1` from Theorem 1.3.
* `Papers.«arxiv-2405.14694».erratum_theorem_1_1_two_isometry_counterexample`: counterexample
  to the missing factor of `2` in Theorem 1.1 (line 187).
* `Papers.«arxiv-2405.14694».erratum_proposition_3_1_mate_arg_counterexample`: counterexample
  to `\arg(\rho) = \arg(\beta + \overline{c}\gamma)` in Proposition 3.1's proof (line 387).
* `Papers.«arxiv-2405.14694».erratum_theorem_1_3_lambda_zero_counterexample`: counterexample
  to `|A_0|^2 = 1 / (1 + |\alpha|^2)` in Theorem 1.3 (lines 198 & 471).
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace Papers.arxiv_2405_14694

section ExamplesAndCorollary

/-- **Example 4.1 (lines 496–500)**: For `μ = δ_0` (`α = 1`, `λ = 0`), `A_0 = 1 / √2` and
`B_0 = 0`, so `b(z) = z / √2` satisfies `D(δ_0) = ℋ(b)` with equality of norms. -/
theorem example_delta_zero :
    let A : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    let b := rationalMultiplier 0 A 0 (by norm_num)
    SameHilbertSubspaceOfHardy (Measure.dirac (0 : ℂ))
      (by simp [Metric.mem_closedBall]) b
      (norm_rationalMultiplier_le_of_sphere 0 A 0 (by norm_num) zero_le_one fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz
        dsimp only [A]
        rw [rationalDiskFun_def, zero_add, norm_div, norm_mul,
          Complex.norm_of_nonneg (by positivity), hz, mul_one,
          zero_mul, sub_zero, norm_one, div_one,
          div_le_one (Real.sqrt_pos.mpr (by norm_num))]
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by norm_num)) := by
  dsimp only
  let A : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hB0 : dirichletB 1 0 = 0 := by rw [dirichletB_def]; simp
  have hA_sq : ‖A‖ ^ 2 = dirichletASq 1 0 := by
    dsimp only [A]
    have hA_nonneg : (0 : ℝ) ≤ 1 / Real.sqrt 2 := by positivity
    rw [dirichletASq_def, Complex.norm_of_nonneg hA_nonneg]
    simp only [↓reduceIte, div_pow, one_pow]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine sameHilbertSubspaceOfHardy_of_pointMass_params _ _ one_ne_zero
    (Metric.mem_closedBall_self zero_le_one) (by simp) hA_sq fun w hw ↦ ?_
  rw [hB0, symbolDiskFun_rationalMultiplier _ _ _ (by norm_num) hw]

/-- **Example 4.2 (lines 501–506)**: For `μ = δ_{1/2}` (`α = 1`, `λ = 1/2`),
`A_{1/2} = √((9 - √65) / 2)` and `B_{1/2} = (9 - √65) / 4`, so
`b(z) = A_{1/2} z / (1 - B_{1/2} z)` satisfies `D(δ_{1/2}) = ℋ(b)` with equality of norms. -/
theorem example_delta_half :
    let B : ℂ := (((9 - Real.sqrt 65) / 4 : ℝ) : ℂ)
    let A : ℂ := ((Real.sqrt ((9 - Real.sqrt 65) / 2) : ℝ) : ℂ)
    have hB_lt : ‖B‖ < 1 := by
      have hsq_gt : 8 < Real.sqrt 65 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsq_lt : Real.sqrt 65 < 9 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      dsimp only [B]
      rw [Complex.norm_of_nonneg (by linarith)]
      linarith
    let b := rationalMultiplier 0 A B hB_lt
    SameHilbertSubspaceOfHardy (Measure.dirac (1 / 2 : ℂ))
      (by
        rw [Measure.dirac_apply' _ (measurableSet_closedBall.compl),
          Set.indicator_of_notMem]
        simp only [Set.mem_compl_iff, mem_closedBall_zero_iff]
        norm_num) b
      (norm_rationalMultiplier_le_of_sphere 0 A B hB_lt zero_le_one fun z hz ↦ by
        rw [mem_sphere_zero_iff_norm] at hz
        have hsq_gt : 8 < Real.sqrt 65 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hsq_lt : Real.sqrt 65 < 9 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        have hsq_sq : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
        have hB_nonneg : 0 ≤ (9 - Real.sqrt 65) / 4 := by linarith
        have hnum : ‖0 + A * z‖ = Real.sqrt ((9 - Real.sqrt 65) / 2) := by
          dsimp only [A]
          rw [zero_add, norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _), hz, mul_one]
        have hden : 1 - (9 - Real.sqrt 65) / 4 ≤ ‖1 - B * z‖ := by
          calc 1 - (9 - Real.sqrt 65) / 4
              = ‖(1 : ℂ)‖ - ‖B * z‖ := by
                dsimp only [B]
                rw [norm_one, norm_mul, Complex.norm_of_nonneg hB_nonneg, hz, mul_one]
            _ ≤ ‖1 - B * z‖ := norm_sub_norm_le _ _
        rw [rationalDiskFun_def, norm_div, hnum]
        have hden_pos : 0 < ‖1 - B * z‖ := by linarith
        rw [div_le_one hden_pos]
        refine (sq_le_sq₀ (Real.sqrt_nonneg _) hden_pos.le).mp ?_
        rw [Real.sq_sqrt (by linarith)]
        have hsq_le : (1 - (9 - Real.sqrt 65) / 4) ^ 2 ≤ ‖1 - B * z‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) hden 2
        nlinarith) := by
  dsimp only
  have hsq_pos : 0 < Real.sqrt 65 := Real.sqrt_pos.mpr (by norm_num)
  have hsq_lt : Real.sqrt 65 < 9 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq_sq : Real.sqrt 65 ^ 2 = 65 := Real.sq_sqrt (by norm_num)
  have hhalf_mem : (1 / 2 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]; norm_num
  have hhalf_ne : (1 / 2 : ℂ) ≠ 0 := by norm_num
  have hA_val : dirichletASq 1 (1 / 2 : ℂ) = (9 - Real.sqrt 65) / 2 := by
    simp only [dirichletASq_def, hhalf_ne, ↓reduceIte]
    have hn1 : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
    have hnh : ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 := by norm_num
    rw [hn1, hnh]
    have hsqrt_eq : Real.sqrt ((1 + 1 + 1 / 4) ^ 2 - 4 * (1 / 4)) = Real.sqrt 65 / 4 := by
      have hid : (1 + 1 + 1 / 4 : ℝ) ^ 2 - 4 * (1 / 4) = (Real.sqrt 65 / 4) ^ 2 := by
        nlinarith
      rw [hid, Real.sqrt_sq (by positivity)]
    rw [hsqrt_eq]
    ring
  have hB_val : dirichletB 1 (1 / 2 : ℂ) = (((9 - Real.sqrt 65) / 4 : ℝ) : ℂ) := by
    rw [dirichletB_def, hA_val]
    have hn1 : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
    rw [hn1, div_one,
      show starRingEnd ℂ (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by
        rw [map_div₀, map_one, map_ofNat]; push_cast; rfl,
      ← Complex.ofReal_mul]
    congr 1; ring
  have hA_sq : ‖((Real.sqrt ((9 - Real.sqrt 65) / 2) : ℝ) : ℂ)‖ ^ 2 =
      dirichletASq 1 (1 / 2 : ℂ) := by
    rw [hA_val, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith)]
  refine sameHilbertSubspaceOfHardy_of_pointMass_params _ _ one_ne_zero hhalf_mem
    (by simp) hA_sq fun w hw ↦ ?_
  rw [hB_val, symbolDiskFun_rationalMultiplier _ _ _ _ hw]

private lemma isNonExtremeSymbol_of_sameHilbertSubspaceOfHardy
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    {hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0}
    {b : TauCeti.hardyMultiplierAlgebra}
    {hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1}
    (hsame : SameHilbertSubspaceOfHardy μ hμ b hb) :
    IsNonExtremeSymbol b := by
  let B := Complex.hInftyBoundaryEquiv.symm b
  have hb_eq : b = Complex.hInftyBoundaryEquiv B :=
    (Complex.hInftyBoundaryEquiv.apply_symm_apply b).symm
  have hB_mem :
      B ∈ Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [← Complex.norm_hInftyBoundaryEquiv B, ← hb_eq]
    exact hb
  have hpoly : ∀ n : ℕ, TauCeti.hardyBasis n ∈
      LinearMap.range ((DeBrangesRovnyak.DeBrangesRovnyakSpace.toHardy B :
        DeBrangesRovnyak.DeBrangesRovnyakSpace B →L[ℂ] TauCeti.HardySpace) :
          DeBrangesRovnyak.DeBrangesRovnyakSpace B →ₗ[ℂ] TauCeti.HardySpace) := by
    intro n
    have hmem := (hsame.1 (TauCeti.hardyBasis n)).mp (dirichletMonomial hμ n).2
    change _ ∈ (DeBrangesRovnyak.DeBrangesRovnyakSpace.toHardy B).range
    rw [DeBrangesRovnyak.DeBrangesRovnyakSpace.range_toHardy]
    have hdef : DeBrangesRovnyak.defectOp B = defectContractionOp b := by
      rw [DeBrangesRovnyak.defectOp_def, defectContractionOp_def,
        DeBrangesRovnyak.analyticToeplitz_def, ← hb_eq]
      rfl
    simpa only [defectSqrtOp_def, hdef] using hmem
  have hB_non : B ∉ extremePoints ℝ
      (Metric.closedBall (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1) :=
    (DeBrangesRovnyak.DeBrangesRovnyakSpace.containsPolynomials_iff_not_mem_extremePoints
      hB_mem).mp hpoly
  refine ⟨by rwa [Metric.mem_closedBall, dist_zero_right], fun h ↦ hB_non ?_⟩
  let L := Complex.hInftyBoundaryEquiv.toLinearEquiv.restrictScalars ℝ
  have himg : L '' Metric.closedBall
      (0 : Complex.HInftyBanachAlg (Metric.ball (0 : ℂ) 1)) 1 =
      Metric.closedBall (0 : TauCeti.hardyMultiplierAlgebra) 1 := by
    ext x
    constructor
    · rintro ⟨X, hX, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hX ⊢
      change ‖(Complex.hInftyBoundaryEquiv X : LinfT)‖ ≤ 1
      rwa [Complex.norm_hInftyBoundaryEquiv]
    · intro hx
      refine ⟨Complex.hInftyBoundaryEquiv.symm x, ?_,
        Complex.hInftyBoundaryEquiv.apply_symm_apply x⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hx ⊢
      rw [← Complex.norm_hInftyBoundaryEquiv (Complex.hInftyBoundaryEquiv.symm x),
        Complex.hInftyBoundaryEquiv.apply_symm_apply]
      exact hx
  rw [← himg, ← image_extremePoints L] at h
  exact (L.injective.mem_set_image).mp (hb_eq ▸ h)

/-- **Corollary 1.2 (Chevrot–Guillot–Ransford boundary characterization,
lines 189–191 and 511–528)**: For a finite positive Borel measure `μ` supported on the unit
circle `Metric.sphere (0 : ℂ) 1` and a symbol `b` in the unit ball of `H^∞(𝕋)`,
`D(μ) = ℋ(b)` with equality of norms if and only if either `μ = 0` and `b = 0`, or there exist
`c > 0`, `λ ∈ Metric.sphere (0 : ℂ) 1`, and `γ, β ∈ ℂ` with `β ≠ 0`, `γ ≠ 0`, `‖β‖ + ‖γ‖ = 1`,
`c = ‖γ‖^2 / ‖β‖`, `λ = \overline{β} / ‖β‖`, `μ = ENNReal.ofReal c • Measure.dirac λ`, and
`b(w) = γ w / (1 - β w)` on `Metric.ball (0 : ℂ) 1`. -/
theorem sameHilbertSubspaceOfHardy_circle_iff
    {μ : MeasureTheory.Measure ℂ} [MeasureTheory.IsFiniteMeasure μ]
    (hμ_circle : μ (Metric.sphere (0 : ℂ) 1)ᶜ = 0)
    (b : TauCeti.hardyMultiplierAlgebra)
    (hb : ‖(b : MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1) :
    let hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr Metric.sphere_subset_closedBall) hμ_circle
    SameHilbertSubspaceOfHardy μ hμ b hb ↔
      (μ = 0 ∧ b = 0) ∨
        ∃ (c : ℝ) (lam γ β : ℂ),
          0 < c ∧
          lam ∈ Metric.sphere (0 : ℂ) 1 ∧
          β ≠ 0 ∧
          γ ≠ 0 ∧
          ‖β‖ + ‖γ‖ = 1 ∧
          c = ‖γ‖ ^ 2 / ‖β‖ ∧
          lam = starRingEnd ℂ β / ‖β‖ ∧
          μ = ENNReal.ofReal c • Measure.dirac lam ∧
          ∀ w ∈ Metric.ball (0 : ℂ) 1,
            symbolDiskFun b w = rationalDiskFun 0 γ β w := by
  dsimp only
  let hμ : μ (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Metric.sphere_subset_closedBall) hμ_circle
  constructor
  · intro hsame
    have hne := isNonExtremeSymbol_of_sameHilbertSubspaceOfHardy hsame
    rcases (sameHilbertSubspaceOfHardy_iff hμ b hb hne).mp hsame with
      h0 | ⟨α, lam, A, hα, _, hmeas, hA, hb_eq⟩
    · exact Or.inl h0
    · right
      have hα_pos : 0 < ‖α‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hα)
      have hlam_norm : ‖lam‖ = 1 := by
        by_contra hne1
        have hnot_mem : lam ∈ (Metric.sphere (0 : ℂ) 1)ᶜ := by
          simp [hne1]
        have hμ_lam : μ {lam} = 0 :=
          measure_mono_null (Set.singleton_subset_iff.mpr hnot_mem) hμ_circle
        rw [hmeas, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton _),
          Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one] at hμ_lam
        exact (ENNReal.ofReal_pos.mpr hα_pos).ne' hμ_lam
      have hlam_mem : lam ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]; exact hlam_norm.le
      let r : ℝ := dirichletRatio α lam
      have hr_pos : 0 < r := dirichletRatio_pos hα hlam_mem
      have hquad : r ^ 2 - (2 + ‖α‖ ^ 2) * r + 1 = 0 := by
        have hq := dirichletRatio_quad hα hlam_mem
        rw [hlam_norm, one_pow, one_mul] at hq
        linarith
      let β : ℂ := dirichletB α lam
      have hβ_eq : β = (r : ℂ) * starRingEnd ℂ lam := dirichletB_eq_dirichletRatio_mul hα hlam_mem
      have hβ_norm : ‖β‖ = r := by
        rw [hβ_eq, norm_mul, Complex.norm_of_nonneg hr_pos.le, Complex.norm_conj,
          hlam_norm, mul_one]
      have hβ_ne : β ≠ 0 := norm_ne_zero_iff.mp (by rw [hβ_norm]; exact hr_pos.ne')
      have hβ_lt : ‖β‖ < 1 := norm_dirichletB_lt_one hα hlam_mem
      have hA_eq : ‖A‖ ^ 2 = ‖α‖ ^ 2 * r :=
        hA.trans (dirichletASq_eq_mul_dirichletRatio hα hlam_mem)
      have hA_norm : ‖A‖ = 1 - r := by
        have hsq : ‖A‖ ^ 2 = (1 - r) ^ 2 := by nlinarith
        refine (sq_eq_sq₀ (norm_nonneg _) (by linarith [hβ_norm, hβ_lt])).mp hsq
      have hA_ne : A ≠ 0 := norm_ne_zero_iff.mp (by linarith [hβ_norm, hβ_lt])
      refine ⟨‖α‖ ^ 2, lam, A, β, hα_pos, by simp [hlam_norm],
        hβ_ne, hA_ne, by linarith, ?_, ?_, hmeas, hb_eq⟩
      · rw [hA_eq, hβ_norm, mul_div_cancel_right₀ _ hr_pos.ne']
      · rw [hβ_norm, hβ_eq, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
          mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
  · rintro (⟨rfl, rfl⟩ |
      ⟨c, lam, γ, β, hc, hlam_sph, hβ_ne, hγ_ne, hsum1, hc_eq, hlam_eq, hmeas, hb_eq⟩)
    · exact (sameHilbertSubspaceOfHardy_zero_iff 0 hb).mpr rfl
    · have hlam_norm : ‖lam‖ = 1 := by simpa [Metric.mem_sphere] using hlam_sph
      have hlam_mem : lam ∈ Metric.closedBall (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff]; exact hlam_norm.le
      have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ_ne
      have hγ_pos : 0 < ‖γ‖ := norm_pos_iff.mpr hγ_ne
      have hβ_lt : ‖β‖ < 1 := by linarith
      let α : ℂ := ((Real.sqrt c : ℝ) : ℂ)
      have hα : α ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne'
      have hα_sq : ‖α‖ ^ 2 = c := by
        dsimp only [α]
        rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hc.le]
      have hquad_β : ‖β‖ ^ 2 - (2 + ‖α‖ ^ 2) * ‖β‖ + 1 = 0 := by
        have hγ_eq : ‖γ‖ = 1 - ‖β‖ := by linarith
        rw [hα_sq, hc_eq, hγ_eq]
        field_simp [hβ_pos.ne']
        ring
      have hr_eq : ‖β‖ = dirichletRatio α lam := by
        set S : ℝ := 1 + ‖α‖ ^ 2 + ‖lam‖ ^ 2
        set D : ℝ := S ^ 2 - 4 * ‖lam‖ ^ 2
        have hD : 0 < D := dirichletDisc_pos hα hlam_mem
        have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
        have hS_eq : S = 2 + ‖α‖ ^ 2 := by dsimp [S]; rw [hlam_norm]; ring
        have hfac : (2 * ‖β‖ - (S - Real.sqrt D)) * (2 * ‖β‖ - (S + Real.sqrt D)) = 0 := by
          have h1 : (2 * ‖β‖ - S) ^ 2 - Real.sqrt D ^ 2 =
              4 * (‖β‖ ^ 2 - (2 + ‖α‖ ^ 2) * ‖β‖ + 1) := by
            rw [hsqD]; dsimp [D]; rw [hS_eq, hlam_norm]; ring
          have h2 : (2 * ‖β‖ - (S - Real.sqrt D)) * (2 * ‖β‖ - (S + Real.sqrt D)) =
              (2 * ‖β‖ - S) ^ 2 - Real.sqrt D ^ 2 := by ring
          rw [h2, h1, hquad_β, mul_zero]
        rcases mul_eq_zero.mp hfac with hminus | hplus
        · have hsum_pos : 0 < S + Real.sqrt D := by positivity [Real.sqrt_nonneg D]
          have hconj : (S - Real.sqrt D) * (S + Real.sqrt D) = 4 := by
            dsimp [D] at hsqD; rw [hlam_norm] at hsqD; nlinarith
          rw [dirichletRatio_def]
          change ‖β‖ = 2 / (S + Real.sqrt D)
          field_simp [hsum_pos.ne']
          nlinarith
        · exfalso
          have hsqrt_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
          nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hα)]
      have hB_eq : β = dirichletB α lam := by
        rw [dirichletB_eq_dirichletRatio_mul hα hlam_mem, ← hr_eq, hlam_eq,
          map_div₀, starRingEnd_self_apply, Complex.conj_ofReal,
          mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hβ_pos.ne')]
      have hγ_sq : ‖γ‖ ^ 2 = dirichletASq α lam := by
        rw [dirichletASq_eq_mul_dirichletRatio hα hlam_mem, ← hr_eq, hα_sq, hc_eq,
          div_mul_cancel₀ _ hβ_pos.ne']
      refine sameHilbertSubspaceOfHardy_of_pointMass_params
        hμ hb hα hlam_mem ?_ hγ_sq fun w hw ↦ ?_
      · rw [hmeas, hα_sq]
      · rw [hb_eq w hw, ← hB_eq]

end ExamplesAndCorollary

section ErrataCounterexamples

/-- **Erratum 1 counterexample (`Theorem 1.1`, line 187)**:
For `c = 0`, `β = 1/2`, `γ = 1/2`, the rational symbol `b(z) = (z/2) / (1 - z/2)` has `‖β‖ < 1`
and satisfies `1 + ‖β‖^2 - ‖c‖^2 - ‖γ‖^2 = 1 = 2 * ‖β + star c * γ‖` (so `S|_{\mathcal{H}(b)}` is a
`2`-isometry by `isTwoIsometry_deBrangesRovnyakShift_iff`), whereas the paper's stated equation
`1 + |β|^2 - |c|^2 - |γ|^2 = |β + \overline{c}γ|` (missing the factor `2`) fails (`1 ≠ 1/2`). -/
theorem erratum_theorem_1_1_two_isometry_counterexample :
    let c : ℂ := 0
    let γ : ℂ := 1 / 2
    let β : ℂ := 1 / 2
    1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2 = 2 * ‖β + star c * γ‖ ∧
      1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2 ≠ ‖β + star c * γ‖ := by
  dsimp only
  norm_num

/-- **Erratum 1b counterexample (`Theorem 1.1`, line 187, constant symbol)**:
For the non-extreme symbol `b = 0` (`S^* b = 0`, so `Δ_{S|_{\mathcal{H}(0)}} = 0`), the shift
`S|_{\mathcal{H}(0)}` is an isometry (hence a `2`-isometry), yet `b = 0` cannot be written as
`(c + γ z) / (1 - β z)` with `‖β‖ < 1` and `1 + ‖β‖^2 - ‖c‖^2 - ‖γ‖^2 = 2 * ‖β + star c * γ‖`. -/
theorem erratum_theorem_1_1_constant_symbol_counterexample
    (hb : ‖((0 : TauCeti.hardyMultiplierAlgebra) :
      MeasureTheory.Lp ℂ ∞ (AddCircle.haarAddCircle (T := 1)))‖ ≤ 1)
    (hne : IsNonExtremeSymbol (0 : TauCeti.hardyMultiplierAlgebra)) :
    IsTwoIsometry (deBrangesRovnyakShift (0 : TauCeti.hardyMultiplierAlgebra) hb hne) ∧
      ¬ ∃ c γ β : ℂ, ‖β‖ < 1 ∧
        (∀ w ∈ Metric.ball (0 : ℂ) 1,
          symbolDiskFun (0 : TauCeti.hardyMultiplierAlgebra) w = rationalDiskFun c γ β w) ∧
        1 + ‖β‖ ^ 2 - ‖c‖ ^ 2 - ‖γ‖ ^ 2 = 2 * ‖β + star c * γ‖ := by
  refine ⟨(isTwoIsometry_deBrangesRovnyakShift_iff 0 hb hne).mpr (Or.inl ⟨0, fun w hw ↦ by
    rw [symbolDiskFun_def, Subalgebra.coe_zero, map_zero,
      zero_apply, TauCeti.HardySpace.diskFunction_zero]⟩), ?_⟩
  rintro ⟨c, γ, β, hβ, heq, hcond⟩
  have h0 := heq 0 (Metric.mem_ball_self zero_lt_one)
  rw [symbolDiskFun_def, Subalgebra.coe_zero, map_zero,
    zero_apply, TauCeti.HardySpace.diskFunction_zero,
    rationalDiskFun_def] at h0
  simp only [mul_zero, add_zero, sub_zero, div_one] at h0
  have hc : c = 0 := h0.symm
  have hhalf_mem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right]; norm_num
  have hhalf := heq (1 / 2) hhalf_mem
  rw [symbolDiskFun_def, Subalgebra.coe_zero, map_zero,
    zero_apply, TauCeti.HardySpace.diskFunction_zero,
    rationalDiskFun_def, hc, zero_add, eq_comm, div_eq_zero_iff] at hhalf
  have hden_ne : 1 - β * (1 / 2 : ℂ) ≠ 0 := by
    intro hzero
    have h1 : β * (1 / 2 : ℂ) = 1 := sub_eq_zero.mp hzero |>.symm
    have hnorm := congrArg norm h1
    rw [norm_mul, norm_one] at hnorm
    have hhalf_norm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf_norm] at hnorm
    linarith
  have hγ : γ = 0 := by
    rcases hhalf with hnum | hden
    · exact (mul_eq_zero.mp hnum).resolve_right (by norm_num)
    · exact absurd hden hden_ne
  rw [hc, hγ] at hcond
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, star_zero, mul_zero, add_zero] at hcond
  nlinarith [norm_nonneg β]

/-- **Erratum 2 counterexample (`Proposition 3.1` proof, line 387)**:
For `c = 0`, `β = i/2`, `γ = 1/2`, `b(z) = (z/2) / (1 - (i/2) z)` has `‖β‖ < 1` and
`β + star c * γ = i/2` (argument `π/2`), whereas its Pythagorean mate
`a(z) = (ρ - σ z) / (1 - (i/2) z)` has `a(0) = ρ > 0` (`Complex.arg ρ = 0 ≠ Complex.arg (i/2)`),
while `σ` satisfies `ρ * σ = β + star c * γ` (`Complex.arg σ = Complex.arg (β + star c * γ)`). -/
theorem erratum_proposition_3_1_mate_arg_counterexample :
    let c : ℂ := 0
    let γ : ℂ := 1 / 2
    let β : ℂ := Complex.I / 2
    ∀ (ρ : ℝ) (σ : ℂ), 0 < ρ → (ρ : ℂ) * σ = β + star c * γ →
      Complex.arg (ρ : ℂ) ≠ Complex.arg (β + star c * γ) ∧
        Complex.arg σ = Complex.arg (β + star c * γ) := by
  dsimp only
  intro ρ σ hρ hprod
  have hQ : (Complex.I / 2 : ℂ) + star (0 : ℂ) * (1 / 2 : ℂ) = Complex.I / 2 := by simp
  rw [hQ] at hprod ⊢
  have harg_ρ : Complex.arg (ρ : ℂ) = 0 := Complex.arg_ofReal_of_nonneg hρ.le
  have harg_Q : Complex.arg (Complex.I / 2) = Real.pi / 2 := by
    rw [show Complex.I / 2 = ((1 / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.arg_real_mul _ (by norm_num), Complex.arg_I]
  refine ⟨?_, ?_⟩
  · rw [harg_ρ, harg_Q]
    exact (div_ne_zero Real.pi_ne_zero (by norm_num)).symm
  · have hσ : σ = ((ρ⁻¹ : ℝ) : ℂ) * (Complex.I / 2) := by
      have h1 : ((ρ⁻¹ : ℝ) : ℂ) * ((ρ : ℂ) * σ) = ((ρ⁻¹ : ℝ) : ℂ) * (Complex.I / 2) :=
        congrArg _ hprod
      rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hρ.ne', Complex.ofReal_one,
        one_mul] at h1
      exact h1
    rw [hσ, Complex.arg_real_mul _ (inv_pos.mpr hρ)]

/-- **Erratum 3 counterexample (`Theorem 1.3`, lines 195–200 and 470–471)**:
For `α = 2` (`μ = 4 δ_0`, `λ = 0`), `D(4 δ_0) = ℋ(b)` holds with equality of norms for
`b(z) = (2 / √5) z` (`|A_0|^2 = |α|^2 / (1 + |α|^2) = 4/5`), whereas the paper's formula
`1 / (1 + |α|^2)` gives `1/5 ≠ 4/5`. -/
theorem erratum_theorem_1_3_lambda_zero_counterexample :
    let α : ℂ := 2
    dirichletASq α 0 = 4 / 5 ∧
      dirichletASq α 0 ≠ 1 / (1 + ‖α‖ ^ 2) := by
  dsimp only
  simp only [dirichletASq_def, ↓reduceIte]
  norm_num

end ErrataCounterexamples

end Papers.arxiv_2405_14694
