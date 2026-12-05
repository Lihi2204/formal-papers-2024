module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Stempak, "Genuinely sharp
   estimates for heat kernels on some planar cones being Weyl chambers", arXiv:2401.03957,
   https://arxiv.org/abs/2401.03957, DOI: https://doi.org/10.1016/j.jde.2024.05.052. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2401.03957/README.md.
-/

public import Papers.arxiv_2401_03957.AppendixGeometry
public import Papers.arxiv_2401_03957.DihedralThree
public import Papers.arxiv_2401_03957.DihedralFourDirichlet

/-!
# Final Assembly: Hyperbolic Identities, Neumann Bounds, Unconditional $m = 3, 4$,
  Wedge `\eqref{hip222}`, and `\eqref{xyz}`

Completes the formalization of `arXiv:2401.03957v1` by uniting `AppendixGeometry`, `DihedralThree`,
and `DihedralFourDirichlet`:

* Hyperbolic product-to-sum identities `\eqref{sin-sin}`–`\eqref{cos-cos}` (`main.tex:280–286`,
  `hyperbolic_sin_sin`, `hyperbolic_sin_cos`, `hyperbolic_cos_cos`) and paper-level
  specializations of the general Neumann bound `\eqref{Neu}` (`main.tex:201–205`) and chamber ball
  volume `|B(x, r) ∩ C_+| ≃ r^d`.
* Unconditional proof of the Section 6 Appendix (A) dihedral conjecture `\eqref{hip}` (and hence
  distance formulation `\eqref{hip22}`) for `m = 3, 4`
  (`dihedralChamberHeatKernelConjectureFor_three`, `dihedralChamberHeatKernelConjectureFor_four`),
  together with the 3-factor reformulation of `\eqref{sgn}` noted at `main.tex:180–182`.
* Unconditional proof of Appendix (B) `\eqref{hip222}` and Erratum 5 refutations for `m = 3, 4`
  and all `d ≥ 3` (`wedge_heatKernel_comparable_{three,four}`).
* Unconditional Appendix (C) Gyrya–Saloff-Coste bounds `\eqref{xyz}` (`c₁ = 1/4`, `∀ c₂ < 1/4`,
  `dihedralThree_gsc`, `dihedralFour_gsc`) together with strict separation proofs showing that
  `\eqref{sgn1}`, `\eqref{sgn}`, and `\eqref{hip}` are strictly stronger than the `c = 1/4`
  `h_m(x_{*,√t})` denominator ratio (`not_dihedralDenominator_comparable_adjusted`,
  `not_dihedralChamber_sharp_comparable_gsc_quarter`).

## Source correspondence

* `main.tex` (`arXiv:2401.03957v1`): Section 1 (`\eqref{Neu}`,
  lines 180–182, 200–205), Section 2 (`\eqref{sin-sin}`–`\eqref{cos-cos}`, lines 279–287), and
  Section 6 Appendix (A)–(C) (lines 1661–1829).
-/

public section

namespace Papers.arxiv_2401_03957

open WeylChamber
open scoped RealInnerProductSpace

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

/-! ### Section 1–2 preliminaries: hyperbolic identities and Neumann / ball-volume bounds -/

section PreliminariesAndNeumann

/-- Hyperbolic product-to-sum identity `\eqref{sin-sin}` (`main.tex:280`). -/
theorem hyperbolic_sin_sin (α β : ℝ) :
    Real.sinh α * Real.sinh β = (Real.cosh (α + β) - Real.cosh (α - β)) / 2 := by
  rw [Real.cosh_add, Real.cosh_sub]; ring

/-- Hyperbolic product-to-sum identity `\eqref{sin-cos}` (`main.tex:283`). -/
theorem hyperbolic_sin_cos (α β : ℝ) :
    Real.sinh α * Real.cosh β = (Real.sinh (α + β) + Real.sinh (α - β)) / 2 := by
  rw [Real.sinh_add, Real.sinh_sub]; ring

/-- Hyperbolic product-to-sum identity `\eqref{cos-cos}` (`main.tex:286`). -/
theorem hyperbolic_cos_cos (α β : ℝ) :
    Real.cosh α * Real.cosh β = (Real.cosh (α + β) + Real.cosh (α - β)) / 2 := by
  rw [Real.cosh_add, Real.cosh_sub]; ring

/-- Paper specialization of `\eqref{Neu}` (`main.tex:201`) for an arbitrary finite Euclidean root
system `R` and Weyl chamber `weylChamber R x₀`. -/
theorem neumannHeatKernel_comparable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : Set E} (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsUniformlyComparableOn
      {p : E × E × ℝ | p.1 ∈ weylChamber R x₀ ∧ p.2.1 ∈ weylChamber R x₀ ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
  isUniformlyComparableOn_weylEtaHeatKernel_triv hR hx₀

/-- Paper specialization of chamber ball-volume comparability `|B(x, r) ∩ C_+| ≃ r^d`
(`main.tex:205`). -/
theorem weylChamber_ballVolume_comparable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {R : Set E} (hR : IsFiniteEuclideanRootSystem R) (x₀ : E) :
    IsUniformlyComparableOn {p : E × ℝ | p.1 ∈ weylChamber R x₀ ∧ 0 < p.2}
      (fun p ↦ (MeasureTheory.volume (Metric.ball p.1 p.2 ∩ weylChamber R x₀)).toReal)
      (fun p ↦ p.2 ^ Module.finrank ℝ E) :=
  isUniformlyComparableOn_measure_ball_inter_weylChamber hR x₀

/-- Paper specialization of genuinely sharp Gaussian Neumann bound with `c₁ = c₂ = 1 / 4`
(`main.tex:205`). -/
theorem neumannHeatKernel_genuinelySharpGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {R : Set E} (hR : IsFiniteEuclideanRootSystem R) {x₀ : E} (hx₀ : x₀ ∉ weylWallUnion R) :
    IsGenuinelySharpGaussianOn
      {p : E × E × ℝ | p.1 ∈ weylChamber R x₀ ∧ p.2.1 ∈ weylChamber R x₀ ∧ 0 < p.2.2} (1 / 4)
      (fun p ↦ weylEtaHeatKernel R (weylSignTriv R) p.2.2 p.1 p.2.1)
      (fun p ↦ ((MeasureTheory.volume
        (Metric.ball p.1 (Real.sqrt p.2.2) ∩ weylChamber R x₀)).toReal)⁻¹)
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) :=
  isGenuinelySharpGaussianOn_weylEtaHeatKernel_triv hR hx₀

end PreliminariesAndNeumann

/-! ### Unconditional conjecture `\eqref{hip}` & `\eqref{hip22}` for `m = 3, 4` -/

section UnconditionalConjectureThreeAndFour

/-- Unconditional proof of Conjecture `\eqref{hip}` (`main.tex:1658, 1662`) for `m = 3` from
Theorem 1.2 (`isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det`). -/
theorem dihedralChamberHeatKernelConjectureFor_three :
    DihedralChamberHeatKernelConjectureFor 3 := by
  intro _
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun p _ ↦ ?_).mp
    isUniformlyComparableOn_weylEtaHeatKernel_dihedralThree_det
  rw [Fin.prod_univ_three]
  have h0 : ∀ x : E₂, dihedralHarmonicFactor 3 0 x = x 0 :=
    fun x ↦ dihedralHarmonicFactor_zero (by decide) x
  have h1 : ∀ x : E₂, dihedralHarmonicFactor 3 1 x = x 0 - Real.sqrt 3 * x 1 := fun x ↦ by
    simpa [dihedralRootSlope_three_zero] using
      dihedralHarmonicFactor_two_mul_add_one_of_odd (m := 3) (k := 0) (by decide) (by decide) x
  have h2 : ∀ x : E₂, dihedralHarmonicFactor 3 2 x = x 0 + Real.sqrt 3 * x 1 := fun x ↦ by
    simpa [dihedralRootSlope_three_zero] using
      dihedralHarmonicFactor_two_mul_add_two_of_odd (m := 3) (k := 0) (by decide) (by decide) x
  rw [h0 p.1, h0 p.2.1, h1 p.1, h1 p.2.1, h2 p.1, h2 p.2.1]

/-- Unconditional proof of Conjecture `\eqref{hip}` (`main.tex:1658, 1662`) for `m = 4` from
Theorem 1.3 (`isUniformlyComparableOn_weylEtaHeatKernel_dihedralFour_det`). -/
theorem dihedralChamberHeatKernelConjectureFor_four :
    DihedralChamberHeatKernelConjectureFor 4 := by
  intro _
  refine (IsUniformlyComparableOn.congr (fun _ _ ↦ rfl) fun p _ ↦ ?_).mp
    isUniformlyComparableOn_weylEtaHeatKernel_dihedralFour_det
  rw [Fin.prod_univ_four]
  have h0 : ∀ x : E₂, dihedralHarmonicFactor 4 0 x = x 0 :=
    fun x ↦ dihedralHarmonicFactor_zero (by decide) x
  have h1 : ∀ x : E₂, dihedralHarmonicFactor 4 1 x = x 1 :=
    fun x ↦ dihedralHarmonicFactor_one_of_even (by decide) (by decide) x
  have h2 : ∀ x : E₂, dihedralHarmonicFactor 4 2 x = x 0 - x 1 := fun x ↦ by
    simpa [dihedralRootSlope_four_one] using
      dihedralHarmonicFactor_two_mul_of_even (m := 4) (k := 1) (by decide) le_rfl (by decide) x
  have h3 : ∀ x : E₂, dihedralHarmonicFactor 4 3 x = x 0 + x 1 := fun x ↦ by
    simpa [dihedralRootSlope_four_one] using
      dihedralHarmonicFactor_two_mul_add_one_of_even (m := 4) (k := 1) (by decide) le_rfl
        (by decide) x
  rw [h0 p.1, h0 p.2.1, h1 p.1, h1 p.2.1, h2 p.1, h2 p.2.1, h3 p.1, h3 p.2.1]

/-- Unified unconditional validity of `DihedralChamberHeatKernelConjectureFor m` for all
`1 ≤ m ≤ 4` (`main.tex:1661–1662`). -/
theorem dihedralChamberHeatKernelConjectureFor_small {m : ℕ} (hm1 : 1 ≤ m) (hm4 : m ≤ 4) :
    DihedralChamberHeatKernelConjectureFor m := by
  interval_cases m
  · exact dihedralChamberHeatKernelConjectureFor_one
  · exact dihedralChamberHeatKernelConjectureFor_two
  · exact dihedralChamberHeatKernelConjectureFor_three
  · exact dihedralChamberHeatKernelConjectureFor_four

/-- Reformulation of `\eqref{sgn}` noted at `main.tex:180–182`: replacing the `(x₁ + x₂)(y₁ + y₂)`
factor by a second `x₁ y₁ / (x₁ y₁ + t)` factor on `dihedralChamber 4`. -/
theorem dihedralFour_det_three_factor_reformulation :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4))
        p.2.2 p.1 p.2.1)
      (fun p ↦ ((p.1 0 * p.2.1 0 / (p.1 0 * p.2.1 0 + p.2.2)) ^ 2) *
        (p.1 1 * p.2.1 1 / (p.1 1 * p.2.1 1 + p.2.2)) *
        (((p.1 0 - p.1 1) * (p.2.1 0 - p.2.1 1)) /
          ((p.1 0 - p.1 1) * (p.2.1 0 - p.2.1 1) + p.2.2)) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) := by
  let S : Set (E₂ × E₂ × ℝ) :=
    {p | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
  have hlast := isUniformlyComparableOn_dihedralHarmonicFactor_div_add_even (m := 4)
    (by decide) (by decide) (j := ⟨3, by decide⟩) (Or.inr (by decide))
  have h3 : ∀ x : E₂, dihedralHarmonicFactor 4 ⟨3, by decide⟩ x = x 0 + x 1 := fun x ↦ by
    simpa [dihedralRootSlope_four_one] using
      dihedralHarmonicFactor_two_mul_add_one_of_even (m := 4) (k := 1) (by decide) le_rfl
        (by decide) x
  have hlast' : IsUniformlyComparableOn S
      (fun p ↦ ((p.1 0 + p.1 1) * (p.2.1 0 + p.2.1 1)) /
        ((p.1 0 + p.1 1) * (p.2.1 0 + p.2.1 1) + p.2.2))
      (fun p ↦ p.1 0 * p.2.1 0 / (p.1 0 * p.2.1 0 + p.2.2)) :=
    (IsUniformlyComparableOn.congr (fun p _ ↦ by dsimp only; rw [h3 p.1, h3 p.2.1])
      (fun _ _ ↦ rfl)).mp hlast
  have href := IsUniformlyComparableOn.refl (S := S)
    (X := fun p ↦ (p.1 0 * p.2.1 0 / (p.1 0 * p.2.1 0 + p.2.2)) *
      (p.1 1 * p.2.1 1 / (p.1 1 * p.2.1 1 + p.2.2)) *
      (((p.1 0 - p.1 1) * (p.2.1 0 - p.2.1 1)) /
        ((p.1 0 - p.1 1) * (p.2.1 0 - p.2.1 1) + p.2.2)) *
      TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) fun p hp ↦ by
    have hm1 := mem_dihedralChamber_four_iff.mp hp.1
    have hm2 := mem_dihedralChamber_four_iff.mp hp.2.1
    have ht := hp.2.2
    exact mul_pos (mul_pos (mul_pos
      (div_pos (mul_pos (hm1.1.trans hm1.2) (hm2.1.trans hm2.2))
        (by nlinarith [hm1.1, hm1.2, hm2.1, hm2.2]))
      (div_pos (mul_pos hm1.1 hm2.1) (by nlinarith [hm1.1, hm2.1])))
      (div_pos (mul_pos (sub_pos.mpr hm1.2) (sub_pos.mpr hm2.2))
        (by nlinarith [hm1.2, hm2.2])))
      (TauCeti.heatKernel_pos ht (p.1 - p.2.1))
  refine isUniformlyComparableOn_weylEtaHeatKernel_dihedralFour_det.trans
    ((IsUniformlyComparableOn.congr (fun _ _ ↦ by dsimp only; ring)
      (fun _ _ ↦ by dsimp only; ring)).mp (href.mul hlast'))

/-- Unconditional boundary-and-vertex distance form `\eqref{hip22}` for `m = 3`. -/
theorem weylEtaHeatKernel_dihedralThree_det_comparable_dist :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 3 ∧ p.2.1 ∈ dihedralChamber 3 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3))
        p.2.2 p.1 p.2.1)
      (fun p ↦ (min 1 (‖p.1‖ * ‖p.2.1‖ / p.2.2)) ^ 1 *
        min 1 (Metric.infDist p.1 (dihedralBoundaryRay1 3) *
          Metric.infDist p.2.1 (dihedralBoundaryRay1 3) / p.2.2) *
        min 1 (Metric.infDist p.1 (dihedralBoundaryRay2 3) *
          Metric.infDist p.2.1 (dihedralBoundaryRay2 3) / p.2.2) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
  (dihedralChamberHeatKernelConjectureFor_iff_dist (m := 3) (by decide)).mp
    dihedralChamberHeatKernelConjectureFor_three

/-- Unconditional boundary-and-vertex distance form `\eqref{hip22}` for `m = 4`. -/
theorem weylEtaHeatKernel_dihedralFour_det_comparable_dist :
    IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4))
        p.2.2 p.1 p.2.1)
      (fun p ↦ (min 1 (‖p.1‖ * ‖p.2.1‖ / p.2.2)) ^ 2 *
        min 1 (Metric.infDist p.1 (dihedralBoundaryRay1 4) *
          Metric.infDist p.2.1 (dihedralBoundaryRay1 4) / p.2.2) *
        min 1 (Metric.infDist p.1 (dihedralBoundaryRay2 4) *
          Metric.infDist p.2.1 (dihedralBoundaryRay2 4) / p.2.2) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1)) :=
  (dihedralChamberHeatKernelConjectureFor_iff_dist (m := 4) (by decide)).mp
    dihedralChamberHeatKernelConjectureFor_four

end UnconditionalConjectureThreeAndFour

/-! ### Unconditional Appendix (B) wedge estimates `\eqref{hip222}` for `m = 3, 4` -/

section UnconditionalWedgeThreeAndFour

/-- Unconditional `\eqref{hip222}` (`main.tex:1690–1693, 1725`) for `m = 3` and all `3 ≤ d`. -/
theorem wedge_heatKernel_comparable_three {d : ℕ} (hd : 3 ≤ d) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ wedgeChamber d 3 ∧ p.2.1 ∈ wedgeChamber d 3 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (wedgeRootSystem d 3) (weylSignDet (wedgeRootSystem d 3))
        p.2.2 p.1 p.2.1)
      (fun p ↦ wedgeBoundRHS d 3 p.2.2 p.1 p.2.1) :=
  wedge_heatKernel_comparable_of_conjecture hd (by decide)
    dihedralChamberHeatKernelConjectureFor_three

/-- Unconditional `\eqref{hip222}` (`main.tex:1690–1693, 1725`) for `m = 4` and all `3 ≤ d`. -/
theorem wedge_heatKernel_comparable_four {d : ℕ} (hd : 3 ≤ d) :
    IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ wedgeChamber d 4 ∧ p.2.1 ∈ wedgeChamber d 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (wedgeRootSystem d 4) (weylSignDet (wedgeRootSystem d 4))
        p.2.2 p.1 p.2.1)
      (fun p ↦ wedgeBoundRHS d 4 p.2.2 p.1 p.2.1) :=
  wedge_heatKernel_comparable_of_conjecture hd (by decide)
    dihedralChamberHeatKernelConjectureFor_four

/-- Unconditional Erratum 5 (`main.tex:1726`) at `m = 3`: the true Dirichlet heat kernel on
`wedgeChamber d 3` (`3 ≤ d`) is NOT comparable to `printedWedgeDuplicateRHS d 3`. -/
theorem not_wedge_heatKernel_comparable_printed_duplicate_three {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ wedgeChamber d 3 ∧ p.2.1 ∈ wedgeChamber d 3 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (wedgeRootSystem d 3) (weylSignDet (wedgeRootSystem d 3))
        p.2.2 p.1 p.2.1)
      (fun p ↦ printedWedgeDuplicateRHS d 3 p.2.2 p.1 p.2.1) := fun h ↦
  not_wedgeBoundRHS_comparable_printed hd (by decide)
    ((wedge_heatKernel_comparable_three hd).symm.trans h)

/-- Unconditional Erratum 5 (`main.tex:1726`) at `m = 4`: the true Dirichlet heat kernel on
`wedgeChamber d 4` (`3 ≤ d`) is NOT comparable to `printedWedgeDuplicateRHS d 4`. -/
theorem not_wedge_heatKernel_comparable_printed_duplicate_four {d : ℕ} (hd : 3 ≤ d) :
    ¬ IsUniformlyComparableOn
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × ℝ |
        p.1 ∈ wedgeChamber d 4 ∧ p.2.1 ∈ wedgeChamber d 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (wedgeRootSystem d 4) (weylSignDet (wedgeRootSystem d 4))
        p.2.2 p.1 p.2.1)
      (fun p ↦ printedWedgeDuplicateRHS d 4 p.2.2 p.1 p.2.1) := fun h ↦
  not_wedgeBoundRHS_comparable_printed hd (by decide)
    ((wedge_heatKernel_comparable_four hd).symm.trans h)

end UnconditionalWedgeThreeAndFour

/-! ### Unconditional Appendix (C) `\eqref{xyz}` (`m = 3, 4`) and strict strength separation -/

section UnconditionalXyzAndSeparation

/-- Unconditional Gaussian lower bound (`c₁ = 1 / 4`, `\eqref{xyz}`) for `C_+^{(3)}`. -/
theorem dihedralThree_gaussian_lower_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ dihedralChamber 3, ∀ y ∈ dihedralChamber 3, ∀ t > 0,
      C⁻¹ * (t⁻¹ * (dihedralHarmonicProfile 3 x * dihedralHarmonicProfile 3 y) /
          (dihedralHarmonicProfile 3 (dihedralAdjustedPoint 3 t x) *
            dihedralHarmonicProfile 3 (dihedralAdjustedPoint 3 t y))) *
        Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t)) ≤
      weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) t x y :=
  dihedralChamber_gaussian_lower_bound_of_conjecture (by decide)
    dihedralChamberHeatKernelConjectureFor_three

/-- Unconditional Gaussian upper bound (`∀ c₂ < 1 / 4`, `\eqref{xyz}`) for `C_+^{(3)}`. -/
theorem dihedralThree_gaussian_upper_bound {c₂ : ℝ} (hc₂ : c₂ < 1 / 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ dihedralChamber 3, ∀ y ∈ dihedralChamber 3, ∀ t > 0,
      weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3)) t x y ≤
        C * (t⁻¹ * (dihedralHarmonicProfile 3 x * dihedralHarmonicProfile 3 y) /
            (dihedralHarmonicProfile 3 (dihedralAdjustedPoint 3 t x) *
              dihedralHarmonicProfile 3 (dihedralAdjustedPoint 3 t y))) *
          Real.exp (-c₂ * (‖x - y‖ ^ 2 / t)) :=
  dihedralChamber_gaussian_upper_bound_of_conjecture (by decide)
    dihedralChamberHeatKernelConjectureFor_three hc₂

/-- Unconditional qualitatively sharp Gaussian bound `\eqref{xyz}` on `C_+^{(3)}`. -/
theorem dihedralThree_gsc :
    IsQualitativelySharpGaussianOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 3 ∧ p.2.1 ∈ dihedralChamber 3 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3))
        p.2.2 p.1 p.2.1)
      (fun p ↦ p.2.2⁻¹ * (dihedralHarmonicProfile 3 p.1 * dihedralHarmonicProfile 3 p.2.1) /
        (dihedralHarmonicProfile 3 (dihedralAdjustedPoint 3 p.2.2 p.1) *
          dihedralHarmonicProfile 3 (dihedralAdjustedPoint 3 p.2.2 p.2.1)))
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) :=
  dihedralChamber_gsc_of_conjecture (by decide) dihedralChamberHeatKernelConjectureFor_three

/-- Unconditional Gaussian lower bound (`c₁ = 1 / 4`, `\eqref{xyz}`) for `C_+^{(4)}`. -/
theorem dihedralFour_gaussian_lower_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ dihedralChamber 4, ∀ y ∈ dihedralChamber 4, ∀ t > 0,
      C⁻¹ * (t⁻¹ * (dihedralHarmonicProfile 4 x * dihedralHarmonicProfile 4 y) /
          (dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 t x) *
            dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 t y))) *
        Real.exp (-(1 / 4 : ℝ) * (‖x - y‖ ^ 2 / t)) ≤
      weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y :=
  dihedralChamber_gaussian_lower_bound_of_conjecture (by decide)
    dihedralChamberHeatKernelConjectureFor_four

/-- Unconditional Gaussian upper bound (`∀ c₂ < 1 / 4`, `\eqref{xyz}`) for `C_+^{(4)}`. -/
theorem dihedralFour_gaussian_upper_bound {c₂ : ℝ} (hc₂ : c₂ < 1 / 4) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x ∈ dihedralChamber 4, ∀ y ∈ dihedralChamber 4, ∀ t > 0,
      weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4)) t x y ≤
        C * (t⁻¹ * (dihedralHarmonicProfile 4 x * dihedralHarmonicProfile 4 y) /
            (dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 t x) *
              dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 t y))) *
          Real.exp (-c₂ * (‖x - y‖ ^ 2 / t)) :=
  dihedralChamber_gaussian_upper_bound_of_conjecture (by decide)
    dihedralChamberHeatKernelConjectureFor_four hc₂

/-- Unconditional qualitatively sharp Gaussian bound `\eqref{xyz}` on `C_+^{(4)}` (`main.tex:1751`).
-/
theorem dihedralFour_gsc :
    IsQualitativelySharpGaussianOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4))
        p.2.2 p.1 p.2.1)
      (fun p ↦ p.2.2⁻¹ * (dihedralHarmonicProfile 4 p.1 * dihedralHarmonicProfile 4 p.2.1) /
        (dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 p.2.2 p.1) *
          dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 p.2.2 p.2.1)))
      (fun p ↦ ‖p.1 - p.2.1‖ ^ 2 / p.2.2) :=
  dihedralChamber_gsc_of_conjecture (by decide) dihedralChamberHeatKernelConjectureFor_four

private lemma dihedralHarmonicFactor_smul' (m : ℕ) (j : Fin m) (c : ℝ) (x : E₂) :
    dihedralHarmonicFactor m j (c • x) = c * dihedralHarmonicFactor m j x := by
  simp only [dihedralHarmonicFactor_def, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring

private lemma dihedralChamber_smul_axis {m : ℕ} {r : ℝ} (hr : 0 < r) :
    r • dihedralAxisVec m ∈ dihedralChamber m := by
  rw [dihedralChamber_def, mem_weylChamber_iff]
  intro α hα; rw [real_inner_smul_left]
  exact mul_pos hr (mem_weylChamber_self α hα)

/-- Strict separation (`main.tex:1732–1733`): along `(R • v, R⁻¹ • v, 1)` (`v = dihedralAxisVec m`),
the conjectured denominator `D_m(x, y, t)` remains bounded while
`h_m(x_{*,√t}) h_m(y_{*,√t}) ~ R^m → ∞`, so the two denominators are NOT uniformly comparable
for any `m ≥ 1`. -/
theorem not_dihedralDenominator_comparable_adjusted {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
      (fun p ↦ dihedralDenominator m p.2.2 p.1 p.2.1)
      (fun p ↦ dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.1) *
        dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.2.1)) := by
  rintro ⟨C, hC, hcomp⟩
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  let v := dihedralAxisVec m
  have hv_mem : v ∈ dihedralChamber m := mem_weylChamber_self
  have hv_pos : 0 < dihedralHarmonicProfile m v :=
    dihedralHarmonicProfile_pos_of_mem_dihedralChamber hm hv_mem
  let D₀ : ℝ := ∏ j : Fin m, (dihedralHarmonicFactor m j v ^ 2 + 1)
  have hD₀ : 0 < D₀ := Finset.prod_pos fun j _ ↦ by positivity
  let R : ℝ := max 1 (2 * C * D₀ / (dihedralHarmonicProfile m v ^ 2))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR0 : 0 < R := zero_lt_one.trans_le hR1
  have hmem : (R • v, R⁻¹ • v, (1 : ℝ)) ∈
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2} :=
    ⟨dihedralChamber_smul_axis hR0, dihedralChamber_smul_axis (inv_pos.mpr hR0), zero_lt_one⟩
  obtain ⟨_, hlo, _⟩ := hcomp _ hmem; dsimp only at hlo
  have hD_eq : dihedralDenominator m 1 (R • v) (R⁻¹ • v) = D₀ := by
    rw [dihedralDenominator_def]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [dihedralHarmonicFactor_smul', dihedralHarmonicFactor_smul']
    have hRR : R * dihedralHarmonicFactor m j v * (R⁻¹ * dihedralHarmonicFactor m j v) =
        dihedralHarmonicFactor m j v ^ 2 := by field_simp [hR0.ne']
    rw [hRR]
  have hadj1 : dihedralAdjustedPoint m 1 (R • v) = (R + 1) • v := by
    rw [dihedralAdjustedPoint_def, Real.sqrt_one, one_smul, add_smul, one_smul]
  have hadj2 : dihedralAdjustedPoint m 1 (R⁻¹ • v) = (R⁻¹ + 1) • v := by
    rw [dihedralAdjustedPoint_def, Real.sqrt_one, one_smul, add_smul, one_smul]
  rw [hD_eq, hadj1, hadj2, dihedralHarmonicProfile_smul, dihedralHarmonicProfile_smul] at hlo
  have hpow1 : R ≤ (R + 1) ^ m := by
    have hm_pow : R + 1 ≤ (R + 1) ^ m := le_self_pow₀ (by linarith) (by omega)
    linarith
  have hpow2 : (1 : ℝ) ≤ (R⁻¹ + 1) ^ m :=
    one_le_pow₀ (by linarith [inv_pos.mpr hR0])
  have hbound : R * dihedralHarmonicProfile m v ^ 2 ≤
      (R + 1) ^ m * dihedralHarmonicProfile m v *
        ((R⁻¹ + 1) ^ m * dihedralHarmonicProfile m v) := by
    calc R * dihedralHarmonicProfile m v ^ 2
        = R * 1 * (dihedralHarmonicProfile m v * dihedralHarmonicProfile m v) := by ring
      _ ≤ (R + 1) ^ m * (R⁻¹ + 1) ^ m *
            (dihedralHarmonicProfile m v * dihedralHarmonicProfile m v) := by
          gcongr
      _ = _ := by ring
  have hlo2 : C⁻¹ * (R * dihedralHarmonicProfile m v ^ 2) ≤ D₀ :=
    (mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hC0.le)).trans hlo
  have hC_lt : D₀ < C⁻¹ * (R * dihedralHarmonicProfile m v ^ 2) := by
    rw [lt_inv_mul_iff₀ hC0]
    have hRge : 2 * C * D₀ / (dihedralHarmonicProfile m v ^ 2) ≤ R := le_max_right _ _
    have hp2 : 0 < dihedralHarmonicProfile m v ^ 2 := sq_pos_of_pos hv_pos
    have hcd : 2 * C * D₀ ≤ R * dihedralHarmonicProfile m v ^ 2 := (div_le_iff₀ hp2).mp hRge
    nlinarith [mul_pos hC0 hD₀]
  linarith

/-- Strict separation (`main.tex:1732–1733`) for the full profile vs. the fixed-exponent
`c = 1 / 4` Gyrya–Saloff-Coste profile for all `m ≥ 1`: the conjectured `\eqref{hip}` right-hand
side is NOT uniformly comparable to
`t⁻¹ * (h_m(x) h_m(y) / (h_m(x_{*,√t}) h_m(y_{*,√t}))) * exp(-‖x - y‖^2 / (4t))`. -/
theorem not_dihedralChamber_sharp_comparable_gsc_quarter {m : ℕ} (hm : 1 ≤ m) :
    ¬ IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
      (fun p ↦ (∏ j : Fin m,
          (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
            (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2)) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1))
      (fun p ↦ (p.2.2⁻¹ * (dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1) /
          (dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.1) *
            dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.2.1))) *
        Real.exp (-(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2))) := by
  intro hcomp
  let S : Set (E₂ × E₂ × ℝ) :=
    {p | p.1 ∈ dihedralChamber m ∧ p.2.1 ∈ dihedralChamber m ∧ 0 < p.2.2}
  let c : ℝ := if Even m then (m : ℝ) else 1
  have hc : 0 < c := by dsimp [c]; split_ifs <;> positivity
  have hpos_num : ∀ p ∈ S,
      0 < dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1 := fun p hp ↦
    mul_pos (dihedralHarmonicProfile_pos_of_mem_dihedralChamber hm hp.1)
      (dihedralHarmonicProfile_pos_of_mem_dihedralChamber hm hp.2.1)
  have hpos_den : ∀ p ∈ S, 0 < dihedralDenominator m p.2.2 p.1 p.2.1 := fun p hp ↦ by
    rw [dihedralDenominator_def]
    exact Finset.prod_pos fun j _ ↦ add_pos
      (mul_pos (dihedralHarmonicFactor_pos_of_mem_dihedralChamber hm j hp.1)
        (dihedralHarmonicFactor_pos_of_mem_dihedralChamber hm j hp.2.1)) hp.2.2
  have hpos_adj : ∀ p ∈ S,
      0 < dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.1) *
        dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.2.1) := fun p hp ↦ by
    have hch : ∀ z ∈ dihedralChamber m, dihedralAdjustedPoint m p.2.2 z ∈ dihedralChamber m := by
      intro z hz
      rw [dihedralAdjustedPoint_def, dihedralChamber_def, mem_weylChamber_iff]
      intro α hα; rw [inner_add_left, real_inner_smul_left]
      exact add_pos (mem_weylChamber_iff.mp hz α hα)
        (mul_pos (Real.sqrt_pos.mpr hp.2.2) (mem_weylChamber_self α hα))
    exact mul_pos (dihedralHarmonicProfile_pos_of_mem_dihedralChamber hm (hch p.1 hp.1))
      (dihedralHarmonicProfile_pos_of_mem_dihedralChamber hm (hch p.2.1 hp.2.1))
  have hcancel : IsUniformlyComparableOn S
      (fun p ↦ p.2.2⁻¹ * (dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1) *
        Real.exp (-(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2)))
      (fun p ↦ p.2.2⁻¹ * (dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1) *
        Real.exp (-(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2))) :=
    IsUniformlyComparableOn.refl fun p hp ↦
      mul_pos (mul_pos (inv_pos.mpr hp.2.2) (hpos_num p hp)) (Real.exp_pos _)
  have heq_left : ∀ p ∈ S,
      (∏ j : Fin m, (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) /
          (dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1 + p.2.2)) *
        TauCeti.heatKernel p.2.2 (p.1 - p.2.1) =
      ((4 * Real.pi)⁻¹ * c⁻¹ ^ 2) *
        ((p.2.2⁻¹ * (dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1) *
          Real.exp (-(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2))) /
          dihedralDenominator m p.2.2 p.1 p.2.1) := fun p _ ↦ by
    rw [Finset.prod_div_distrib, ← dihedralDenominator_def, TauCeti.heatKernel_apply,
      finrank_euclideanSpace_fin, show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num,
      Real.rpow_neg_one, mul_inv]
    have hnum : (∏ j : Fin m, dihedralHarmonicFactor m j p.1 * dihedralHarmonicFactor m j p.2.1) =
        c⁻¹ ^ 2 * (dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1) := by
      rw [dihedralHarmonicProfile_eq_mul_prod_dihedralHarmonicFactor,
        dihedralHarmonicProfile_eq_mul_prod_dihedralHarmonicFactor, Finset.prod_mul_distrib]
      dsimp [c]; field_simp
    rw [hnum, show -‖p.1 - p.2.1‖ ^ 2 / (4 * p.2.2) =
      -(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2) by ring]
    dsimp [c]; ring
  have hdiv := hcancel.div
    ((IsUniformlyComparableOn.congr (fun p hp ↦ (heq_left p hp).symm)
      (fun _ _ ↦ rfl)).mpr hcomp)
  have hden_comp : IsUniformlyComparableOn S
      (fun p ↦ dihedralDenominator m p.2.2 p.1 p.2.1)
      (fun p ↦ dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.1) *
        dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.2.1)) := by
    refine (IsUniformlyComparableOn.congr (fun p hp ↦ ?_) (fun p hp ↦ ?_)).mp
      (hdiv.const_mul_left (c := (4 * Real.pi)⁻¹ * c⁻¹ ^ 2) (by positivity))
    · have ht0 : p.2.2 ≠ 0 := hp.2.2.ne'
      have hn0 : dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1 ≠ 0 :=
        (hpos_num p hp).ne'
      have hd : dihedralDenominator m p.2.2 p.1 p.2.1 ≠ 0 := (hpos_den p hp).ne'
      have he0 : Real.exp (-(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2)) ≠ 0 :=
        (Real.exp_pos _).ne'
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hc0 : c ≠ 0 := hc.ne'
      dsimp only [c] at hc0 ⊢; field_simp; exact div_self hn0
    · have ht0 : p.2.2 ≠ 0 := hp.2.2.ne'
      have hn0 : dihedralHarmonicProfile m p.1 * dihedralHarmonicProfile m p.2.1 ≠ 0 :=
        (hpos_num p hp).ne'
      have ha : dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.1) *
          dihedralHarmonicProfile m (dihedralAdjustedPoint m p.2.2 p.2.1) ≠ 0 :=
        (hpos_adj p hp).ne'
      have he0 : Real.exp (-(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2)) ≠ 0 :=
        (Real.exp_pos _).ne'
      field_simp; exact (div_eq_iff hn0).mpr (by ring)
  exact not_dihedralDenominator_comparable_adjusted hm hden_comp

/-- Strict separation for `I_2(3)`: the Dirichlet heat kernel on `C_+^{(3)}` is NOT uniformly
comparable to the fixed-exponent `c = 1 / 4` Gyrya–Saloff-Coste profile (`main.tex:1732–1733`). -/
theorem not_dihedralThree_comparable_gsc_quarter :
    ¬ IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 3 ∧ p.2.1 ∈ dihedralChamber 3 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 3) (weylSignDet (dihedralRootSystem 3))
        p.2.2 p.1 p.2.1)
      (fun p ↦ (p.2.2⁻¹ * (dihedralHarmonicProfile 3 p.1 * dihedralHarmonicProfile 3 p.2.1) /
          (dihedralHarmonicProfile 3 (dihedralAdjustedPoint 3 p.2.2 p.1) *
            dihedralHarmonicProfile 3 (dihedralAdjustedPoint 3 p.2.2 p.2.1))) *
        Real.exp (-(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2))) := fun h ↦
  not_dihedralChamber_sharp_comparable_gsc_quarter (m := 3) (by decide)
    ((dihedralChamberHeatKernelConjectureFor_three (by decide)).symm.trans h)

/-- Strict separation for `I_2(4)`: the Dirichlet heat kernel on `C_+^{(4)}` is NOT uniformly
comparable to the fixed-exponent `c = 1 / 4` Gyrya–Saloff-Coste profile (`main.tex:1732–1733`). -/
theorem not_dihedralFour_comparable_gsc_quarter :
    ¬ IsUniformlyComparableOn
      {p : E₂ × E₂ × ℝ | p.1 ∈ dihedralChamber 4 ∧ p.2.1 ∈ dihedralChamber 4 ∧ 0 < p.2.2}
      (fun p ↦ weylEtaHeatKernel (dihedralRootSystem 4) (weylSignDet (dihedralRootSystem 4))
        p.2.2 p.1 p.2.1)
      (fun p ↦ (p.2.2⁻¹ * (dihedralHarmonicProfile 4 p.1 * dihedralHarmonicProfile 4 p.2.1) /
          (dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 p.2.2 p.1) *
            dihedralHarmonicProfile 4 (dihedralAdjustedPoint 4 p.2.2 p.2.1))) *
        Real.exp (-(1 / 4 : ℝ) * (‖p.1 - p.2.1‖ ^ 2 / p.2.2))) := fun h ↦
  not_dihedralChamber_sharp_comparable_gsc_quarter (m := 4) (by decide)
    ((dihedralChamberHeatKernelConjectureFor_four (by decide)).symm.trans h)

end UnconditionalXyzAndSeparation

end Papers.arxiv_2401_03957
