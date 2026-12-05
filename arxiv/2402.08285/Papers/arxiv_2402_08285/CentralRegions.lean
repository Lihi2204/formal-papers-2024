module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Nagy, Petra Laketa, "Theoretical
   properties of angular halfspace depth", arXiv:2402.08285v1, https://arxiv.org/abs/2402.08285v1,
   DOI: https://doi.org/10.3150/24-bej1756. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Topology.Semicontinuity.LevelSetHausdorff
public import Papers.arxiv_2402_08285.Desiderata

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Continuity of Central Regions and Strict-Monotonicity Counterexample

Formalization of Section 4.3 (`\label{theorem: continuity of central regions}`, equation
`\label{eq: computed ahd}`) and Appendix A.12 of Stanislav Nagy
and Petra Laketa, *Theoretical properties of angular halfspace depth* (`arXiv:2402.08285v1`).

## Main declarations

1. **Theorem 11**:
   `tendsto_iSup_hausdorffDist_angularHalfspaceRegion`.
2. **Example 4 (`\label{example: sets}`, equation `\label{eq: computed ahd}`)**:
   `circlePt`, `fourIntervalAngleMeasure`, `fourIntervalCircleMeasure`,
   `isProbabilityMeasure_fourIntervalCircleMeasure`,
   `isSmoothSphereMeasure_fourIntervalCircleMeasure`,
   `angularHalfspaceDepth_fourIntervalCircleMeasure_zero`,
   `angularHalfspaceRegion_fourIntervalCircleMeasure_zero_three_eighths`,
   `closure_gt_angularHalfspaceDepth_fourIntervalCircleMeasure_zero_three_eighths`,
   `not_isStrictlyMonotoneLevels_angularHalfspaceDepth_fourIntervalCircleMeasure_zero`,
   `tendsto_fourIntervalCircleMeasure`,
   `not_tendsto_fourIntervalCircleMeasure_fixed_eps`,
   `exampleFour_fixed_eps_nonvacuous`,
   `not_tendsto_hausdorffDist_angularHalfspaceRegion_fourIntervalCircleMeasure`.

## Source correspondence

* `arxiv.tex`:
  - Section 4.3: Theorem 11 (lines 539–552) and Example 4
    (`\label{example: sets}`, lines 556–581).
  - Appendix A.12: proof of Theorem 11 (lines 820–844).

## Formalization notes

See `Papers/arxiv_2402_08285/README.md` (`## Formalization Notes`, Note 7) for the fixed-`ε` vs.
vanishing-`ε / (n + 1)` perturbation in Example 4 (`arxiv.tex:580`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_08285

open ProbabilityTheory

private abbrev Euc2 := EuclideanSpace ℝ (Fin 2)
private abbrev Sph (E : Type*) [NormedAddCommGroup E] := Metric.sphere (0 : E) 1

private lemma compactSpace_unitSphere' (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] : CompactSpace (Sph E) :=
  isCompact_iff_compactSpace.1 (isCompact_sphere (0 : E) 1)

private lemma nonempty_unitSphere' (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : Nonempty (Sph E) :=
  (NormedSpace.sphere_nonempty.2 zero_le_one).to_subtype

private lemma bddAbove_abs_angularHalfspaceDepth_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] (P Q : Measure (Sph E))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    BddAbove (Set.range fun x : Sph E ↦
      |angularHalfspaceDepth P x - angularHalfspaceDepth Q x|) :=
  ⟨2, Set.forall_mem_range.2 fun x ↦ abs_le.2 ⟨by
    linarith [angularHalfspaceDepth_nonneg P x, angularHalfspaceDepth_le_one P x,
      angularHalfspaceDepth_nonneg Q x, angularHalfspaceDepth_le_one Q x], by
    linarith [angularHalfspaceDepth_nonneg P x, angularHalfspaceDepth_le_one P x,
      angularHalfspaceDepth_nonneg Q x, angularHalfspaceDepth_le_one Q x]⟩⟩

/-! ### 1. Theorem 11: Uniform Continuity of Central Regions -/

section ContinuityOfCentralRegions

/-- **Theorem 11**: if `angularHalfspaceDepth P`
is strictly monotone on `(min ahD, max ahD)` and `angularHalfspaceDepth (P_n n)` converges
uniformly to `angularHalfspaceDepth P`, then the central regions `angularHalfspaceRegion (P_n n) α`
converge to `angularHalfspaceRegion P α` in Hausdorff distance uniformly over `α ∈ [α₁, α₂]`. -/
theorem tendsto_iSup_hausdorffDist_angularHalfspaceRegion
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    (P : Measure (Metric.sphere (0 : E) 1)) [IsProbabilityMeasure P]
    (P_n : ℕ → Measure (Metric.sphere (0 : E) 1)) [∀ n, IsProbabilityMeasure (P_n n)]
    (hMono : Topology.IsStrictlyMonotoneLevels (ProbabilityTheory.angularHalfspaceDepth P)
      (⨅ x : Metric.sphere (0 : E) 1, ProbabilityTheory.angularHalfspaceDepth P x)
      (⨆ x : Metric.sphere (0 : E) 1, ProbabilityTheory.angularHalfspaceDepth P x))
    (hUnif : Tendsto (fun n ↦ ⨆ x : Metric.sphere (0 : E) 1,
      |ProbabilityTheory.angularHalfspaceDepth (P_n n) x -
        ProbabilityTheory.angularHalfspaceDepth P x|) atTop (𝓝 0))
    {α₁ α₂ : ℝ}
    (hα₁ : (⨅ x : Metric.sphere (0 : E) 1, ProbabilityTheory.angularHalfspaceDepth P x) < α₁)
    (hα₁₂ : α₁ ≤ α₂)
    (hα₂ : α₂ < (⨆ x : Metric.sphere (0 : E) 1, ProbabilityTheory.angularHalfspaceDepth P x)) :
    Tendsto (fun n ↦ ⨆ α ∈ Set.Icc α₁ α₂,
      Metric.hausdorffDist (ProbabilityTheory.angularHalfspaceRegion (P_n n) α)
        (ProbabilityTheory.angularHalfspaceRegion P α)) atTop (𝓝 0) := by
  have := compactSpace_unitSphere' E
  have := nonempty_unitSphere' E
  have hUSC : UpperSemicontinuous (angularHalfspaceDepth P) :=
    satisfiesSphericalUSC_iff.1 (angularHalfspaceDepth_satisfiesSphericalUSC (E := E)) P
  have h_unif' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x : Sph E,
      |angularHalfspaceDepth (P_n n) x - angularHalfspaceDepth P x| ≤ ε := fun ε hε ↦ by
    filter_upwards [Metric.tendsto_nhds.1 hUnif ε hε] with n hn x
    have hle := le_ciSup (bddAbove_abs_angularHalfspaceDepth_sub (P_n n) P) x
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ((abs_nonneg _).trans hle)] at hn
    exact hle.trans hn.le
  have hIcc : Set.Icc α₁ α₂ ⊆ Set.Ioo (⨅ x : Sph E, angularHalfspaceDepth P x)
      (⨆ x : Sph E, angularHalfspaceDepth P x) :=
    fun _ hα ↦ ⟨lt_of_lt_of_le hα₁ hα.1, lt_of_le_of_lt hα.2 hα₂⟩
  have _ := hα₁.trans (hα₁₂.trans_lt hα₂)
  simpa only [angularHalfspaceRegion_def] using
    (Metric.tendsto_uniform_hausdorffDist_superlevel h_unif' hUSC hMono le_rfl hIcc).2

end ContinuityOfCentralRegions

/-! ### 2. Example 4: Flat Depth Plateau and Central-Region Discontinuity on `S¹` -/

section FourIntervalExample

/-- Unit circle parametrization `θ ↦ (cos θ, sin θ)` on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`. -/
noncomputable def circlePt (θ : ℝ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]⟩

theorem circlePt_def (θ : ℝ) :
    circlePt θ = ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.cos_sq_add_sin_sq]⟩ := (rfl)

@[simp]
theorem coe_circlePt_zero (θ : ℝ) : (circlePt θ : EuclideanSpace ℝ (Fin 2)) 0 = Real.cos θ := (rfl)

@[simp]
theorem coe_circlePt_one (θ : ℝ) : (circlePt θ : EuclideanSpace ℝ (Fin 2)) 1 = Real.sin θ := (rfl)

private lemma continuous_circlePt : Continuous circlePt :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i; exacts [Real.continuous_cos, Real.continuous_sin])) _

private lemma measurableSet_sphereEquator' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] (u : E) :
    MeasurableSet (TauCeti.sphereEquator u) := by
  have heq : TauCeti.sphereEquator u = {x : Sph E | ⟪(x : E), u⟫ = 0} := by
    ext x; exact TauCeti.mem_sphereEquator
  rw [heq]
  exact (isClosed_eq (continuous_subtype_val.inner continuous_const) continuous_const).measurableSet

/-- Inner product of two points on the unit circle is `cos (θ - φ)`. -/
theorem inner_circlePt (θ φ : ℝ) :
    ⟪(circlePt θ : EuclideanSpace ℝ (Fin 2)), (circlePt φ : EuclideanSpace ℝ (Fin 2))⟫ =
      Real.cos (θ - φ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [Real.cos_sub, mul_comm]

/-- Shifting the angle by `π` negates `circlePt`. -/
theorem circlePt_add_pi (θ : ℝ) : circlePt (θ + Real.pi) = -circlePt θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

private lemma exists_angle_Ioc_eq_circlePt (u : Sph Euc2) :
    ∃ φ ∈ Set.Ioc (-Real.pi) Real.pi, circlePt φ = u := by
  let z : ℂ := ⟨(u : Euc2) 0, (u : Euc2) 1⟩
  have hnorm_sq : ((u : Euc2) 0) ^ 2 + ((u : Euc2) 1) ^ 2 = 1 := by
    have hn := norm_eq_of_mem_sphere u
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hn
    simp only [Real.norm_eq_abs, sq_abs] at hn
    have hsq := congrArg (fun r ↦ r ^ 2) hn
    rwa [Real.sq_sqrt (by positivity), one_pow] at hsq
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [z, ← sq, hnorm_sq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by intro h0; simp [h0] at hz_norm
  refine ⟨z.arg, ⟨Complex.neg_pi_lt_arg z, Complex.arg_le_pi z⟩, ?_⟩
  ext i; fin_cases i
  · change Real.cos z.arg = z.re; have hc := Complex.cos_arg hz_ne; rwa [hz_norm, div_one] at hc
  · change Real.sin z.arg = z.im; have hs := Complex.sin_arg z; rwa [hz_norm, div_one] at hs

/-- Four-interval angle mixture measure on `ℝ` for Example 4:
masses `1/2 + ε` on `(π/2, π]`, `1/4 - ε` on `(0, π/4]`, `1/8` on `[π/4, π/2)`, and
`1/8` on `[-3π/4, -π/2)`. -/
noncomputable def fourIntervalAngleMeasure (ε : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((1 / 2 + ε) / (Real.pi / 2)) • volume.restrict (Set.Ioc (Real.pi / 2) Real.pi) +
    ENNReal.ofReal ((1 / 4 - ε) / (Real.pi / 4)) • volume.restrict (Set.Ioc 0 (Real.pi / 4)) +
    ENNReal.ofReal ((1 / 8) / (Real.pi / 4)) •
      volume.restrict (Set.Ico (Real.pi / 4) (Real.pi / 2)) +
    ENNReal.ofReal ((1 / 8) / (Real.pi / 4)) •
      volume.restrict (Set.Ico (-3 * Real.pi / 4) (-Real.pi / 2))

theorem fourIntervalAngleMeasure_def (ε : ℝ) :
    fourIntervalAngleMeasure ε =
      ENNReal.ofReal ((1 / 2 + ε) / (Real.pi / 2)) •
        volume.restrict (Set.Ioc (Real.pi / 2) Real.pi) +
      ENNReal.ofReal ((1 / 4 - ε) / (Real.pi / 4)) • volume.restrict (Set.Ioc 0 (Real.pi / 4)) +
      ENNReal.ofReal ((1 / 8) / (Real.pi / 4)) •
        volume.restrict (Set.Ico (Real.pi / 4) (Real.pi / 2)) +
      ENNReal.ofReal ((1 / 8) / (Real.pi / 4)) •
        volume.restrict (Set.Ico (-3 * Real.pi / 4) (-Real.pi / 2)) :=
  (rfl)

/-- Pushforward of `fourIntervalAngleMeasure ε` to the unit circle `S¹`. -/
noncomputable def fourIntervalCircleMeasure (ε : ℝ) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  (fourIntervalAngleMeasure ε).map circlePt

theorem fourIntervalCircleMeasure_def (ε : ℝ) :
    fourIntervalCircleMeasure ε = (fourIntervalAngleMeasure ε).map circlePt := (rfl)

private lemma fourIntervalAngleMeasure_univ {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    fourIntervalAngleMeasure ε Set.univ = 1 := by
  have hpi := Real.pi_pos
  have hw1 : 0 ≤ (1 / 2 + ε) / (Real.pi / 2) :=
    div_nonneg (by linarith [(abs_le.1 hε).1]) (by linarith)
  have hw2 : 0 ≤ (1 / 4 - ε) / (Real.pi / 4) :=
    div_nonneg (by linarith [(abs_le.1 hε).2]) (by linarith)
  have hw3 : 0 ≤ (1 / 8 : ℝ) / (Real.pi / 4) := by positivity
  rw [fourIntervalAngleMeasure_def, add_apply, add_apply, add_apply,
    smul_apply, smul_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, Measure.restrict_apply_univ, Measure.restrict_apply_univ,
    Measure.restrict_apply_univ, Measure.restrict_apply_univ, Real.volume_Ioc, Real.volume_Ioc,
    Real.volume_Ico, Real.volume_Ico, ← ENNReal.ofReal_mul hw1, ← ENNReal.ofReal_mul hw2,
    ← ENNReal.ofReal_mul hw3, ← ENNReal.ofReal_mul hw3,
    show (1 / 2 + ε) / (Real.pi / 2) * (Real.pi - Real.pi / 2) = 1 / 2 + ε by
      field_simp [hpi.ne']; ring,
    show (1 / 4 - ε) / (Real.pi / 4) * (Real.pi / 4 - 0) = 1 / 4 - ε by
      field_simp [hpi.ne']; ring,
    show (1 / 8 : ℝ) / (Real.pi / 4) * (Real.pi / 2 - Real.pi / 4) = 1 / 8 by
      field_simp [hpi.ne']; ring,
    show (1 / 8 : ℝ) / (Real.pi / 4) * (-Real.pi / 2 - -3 * Real.pi / 4) = 1 / 8 by
      field_simp [hpi.ne']; ring,
    ← ENNReal.ofReal_add (by linarith [(abs_le.1 hε).1]) (by linarith [(abs_le.1 hε).2]),
    ← ENNReal.ofReal_add (by linarith [(abs_le.1 hε).1, (abs_le.1 hε).2]) (by norm_num),
    ← ENNReal.ofReal_add (by linarith [(abs_le.1 hε).1, (abs_le.1 hε).2]) (by norm_num)]
  norm_num

/-- `fourIntervalCircleMeasure ε` is a probability measure whenever `|ε| ≤ 1 / 4`. -/
theorem isProbabilityMeasure_fourIntervalCircleMeasure {ε : ℝ} (hε : |ε| ≤ 1 / 4) :
    IsProbabilityMeasure (fourIntervalCircleMeasure ε) :=
  ⟨by rw [fourIntervalCircleMeasure_def,
    Measure.map_apply continuous_circlePt.measurable MeasurableSet.univ,
    Set.preimage_univ, fourIntervalAngleMeasure_univ hε]⟩

/-- `fourIntervalCircleMeasure ε` is smooth for every `ε : ℝ`. -/
theorem isSmoothSphereMeasure_fourIntervalCircleMeasure (ε : ℝ) :
    ProbabilityTheory.IsSmoothSphereMeasure (fourIntervalCircleMeasure ε) := by
  rw [isSmoothSphereMeasure_iff]; intro u
  obtain ⟨φ, hφ, rfl⟩ := exists_angle_Ioc_eq_circlePt u
  have heq_meas : MeasurableSet (TauCeti.sphereEquator (circlePt φ : Euc2)) :=
    measurableSet_sphereEquator' _
  rw [fourIntervalCircleMeasure_def, Measure.map_apply continuous_circlePt.measurable heq_meas]
  let S : Set ℝ := {φ - 3 * Real.pi / 2, φ - Real.pi / 2, φ + Real.pi / 2, φ + 3 * Real.pi / 2}
  have hS_null : volume S = 0 := by
    simp only [S, Set.insert_eq, measure_union_null_iff, measure_singleton, and_self]
  have hpre_sub : (circlePt ⁻¹' TauCeti.sphereEquator (circlePt φ : Euc2)) ∩
      Set.Icc (-Real.pi) Real.pi ⊆ S := by
    rintro θ ⟨hθ_eq, hθ_icc⟩
    rw [Set.mem_preimage, TauCeti.mem_sphereEquator, inner_circlePt, Real.cos_eq_zero_iff] at hθ_eq
    obtain ⟨k, hk⟩ := hθ_eq; have hpi := Real.pi_pos
    have hk_gt : (-6 : ℤ) < 2 * k + 1 := by
      exact_mod_cast (show (-6 : ℝ) < 2 * (k : ℝ) + 1 by
        have : (-3 : ℝ) * Real.pi < (2 * (k : ℝ) + 1) * Real.pi / 2 := by
          rw [← hk]; linarith [hφ.2, hθ_icc.1]
        nlinarith)
    have hk_lt : 2 * k + 1 < (5 : ℤ) := by
      exact_mod_cast (show 2 * (k : ℝ) + 1 < 5 by
        have : (2 * (k : ℝ) + 1) * Real.pi / 2 < 5 / 2 * Real.pi := by
          rw [← hk]; linarith [hφ.1, hθ_icc.2]
        nlinarith)
    have hk_int : k ∈ ({-3, -2, -1, 0, 1} : Finset ℤ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases Finset.mem_insert.1 hk_int with rfl | hk0
    · exfalso; linarith [hφ.2, hθ_icc.1]
    · rcases Finset.mem_insert.1 hk0 with rfl | hk1
      · exact Or.inl (by linarith)
      · rcases Finset.mem_insert.1 hk1 with rfl | hk2
        · exact Or.inr (Or.inl (by linarith))
        · rcases Finset.mem_insert.1 hk2 with rfl | hk3
          · exact Or.inr (Or.inr (Or.inl (by linarith)))
          · rw [Finset.mem_singleton] at hk3; subst hk3
            exact Or.inr (Or.inr (Or.inr (by linarith)))
  have hnull_int : ∀ (s : Set ℝ), s ⊆ Set.Icc (-Real.pi) Real.pi →
      (volume.restrict s) (circlePt ⁻¹' TauCeti.sphereEquator (circlePt φ : Euc2)) = 0 := by
    intro s hs; rw [Measure.restrict_apply (continuous_circlePt.measurable heq_meas)]
    exact measure_mono_null ((Set.inter_subset_inter_right _ hs).trans hpre_sub) hS_null
  have hpi := Real.pi_pos
  have h1 := hnull_int (Set.Ioc (Real.pi / 2) Real.pi)
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) le_rfl))
  have h2 := hnull_int (Set.Ioc 0 (Real.pi / 4))
    (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))
  have h3 := hnull_int (Set.Ico (Real.pi / 4) (Real.pi / 2))
    (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))
  have h4 := hnull_int (Set.Ico (-3 * Real.pi / 4) (-Real.pi / 2))
    (Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc (by linarith) (by linarith)))
  rw [fourIntervalAngleMeasure_def]; simp only [add_apply, smul_apply, smul_eq_mul]
  rw [h1, h2, h3, h4]; simp

private lemma volume_restrict_Ioc_real_inter_Icc {a b c d : ℝ} :
    (volume.restrict (Set.Ioc a b)).real (Set.Icc c d) = max 0 (min b d - max a c) := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Icc]
  have hsub1 : Set.Ioc (max a c) (min b d) ⊆ Set.Icc c d ∩ Set.Ioc a b := fun x ⟨hx1, hx2⟩ ↦ by
    rw [max_lt_iff] at hx1; rw [le_min_iff] at hx2; exact ⟨⟨hx1.2.le, hx2.2⟩, ⟨hx1.1, hx2.1⟩⟩
  have hsub2 : (Set.Icc c d ∩ Set.Ioc a b) \ Set.Ioc (max a c) (min b d) ⊆ {c} := by
    rintro x ⟨⟨⟨hcx, hxd⟩, ⟨hax, hxb⟩⟩, hxnot⟩
    rw [Set.mem_singleton_iff]; by_contra hne
    exact hxnot ⟨max_lt hax (lt_of_le_of_ne hcx (Ne.symm hne)), le_min hxb hxd⟩
  have hvol_eq : volume (Set.Icc c d ∩ Set.Ioc a b) = volume (Set.Ioc (max a c) (min b d)) := by
    rw [← measure_sdiff_add_inter (Set.Icc c d ∩ Set.Ioc a b) measurableSet_Ioc,
      Set.inter_eq_right.2 hsub1, measure_mono_null hsub2 (measure_singleton c), zero_add]
  rw [hvol_eq, Real.volume_Ioc]
  rcases le_total 0 (min b d - max a c) with h | h
  · rw [ENNReal.toReal_ofReal h, max_eq_right h]
  · rw [ENNReal.ofReal_of_nonpos h, ENNReal.toReal_zero, max_eq_left h]

private lemma cos_sub_nonneg_angle_cases {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcos : 0 ≤ Real.cos (θ - φ)) :
    (φ - Real.pi / 2 ≤ θ ∧ θ ≤ φ + Real.pi / 2) ∨
      θ ≤ φ - 3 * Real.pi / 2 ∨ φ + 3 * Real.pi / 2 ≤ θ := by
  have hpi := Real.pi_pos; have hθ1 := hθ.1; have hθ2 := hθ.2; have hφ1 := hφ.1; have hφ2 := hφ.2
  by_cases h1 : θ < φ - Real.pi / 2
  · right; left; by_contra hgt; push Not at hgt
    have hneg : Real.cos (θ - φ) < 0 := by
      rcases le_or_gt (-Real.pi) (θ - φ) with hge | hlt
      · rw [← Real.cos_neg]; exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      · rw [← Real.cos_add_two_pi]
        exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    linarith
  · by_cases h2 : φ + Real.pi / 2 < θ
    · right; right; by_contra hlt; push Not at hlt
      have hneg : Real.cos (θ - φ) < 0 := by
        rcases le_or_gt (θ - φ) Real.pi with hle | hgt
        · exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
        · rw [← Real.cos_sub_two_pi, ← Real.cos_neg]
          exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
      linarith
    · exact Or.inl ⟨not_lt.1 h1, not_lt.1 h2⟩

private lemma isFiniteMeasure_ofReal_restrict_Ioc {c a b : ℝ} :
    IsFiniteMeasure (ENNReal.ofReal c • volume.restrict (Set.Ioc a b)) :=
  ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

private lemma isFiniteMeasure_ofReal_restrict_Ico {c a b : ℝ} :
    IsFiniteMeasure (ENNReal.ofReal c • volume.restrict (Set.Ico a b)) :=
  ⟨by rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

private lemma fourIntervalCircleMeasure_real_closedHemisphere {ε : ℝ} (hε : |ε| ≤ 1 / 4)
    {φ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (fourIntervalCircleMeasure ε).real (Metric.closedHemisphere (circlePt φ : Euc2)) =
      1 / 8 +
        (1 / 2 + ε) / (Real.pi / 2) *
          (max 0 (min Real.pi (φ + Real.pi / 2) - max (Real.pi / 2) (φ - Real.pi / 2)) +
           max 0 (min Real.pi (φ + 2 * Real.pi) - max (Real.pi / 2) (φ + 3 * Real.pi / 2))) +
        (1 / 4 - ε) / (Real.pi / 4) *
          max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2)) := by
  have hpi := Real.pi_pos
  have hw1 : 0 ≤ (1 / 2 + ε) / (Real.pi / 2) :=
    div_nonneg (by linarith [(abs_le.1 hε).1]) (by linarith)
  have hw2 : 0 ≤ (1 / 4 - ε) / (Real.pi / 4) :=
    div_nonneg (by linarith [(abs_le.1 hε).2]) (by linarith)
  have hw3 : 0 ≤ (1 / 8 : ℝ) / (Real.pi / 4) := by positivity
  let H := circlePt ⁻¹' Metric.closedHemisphere (circlePt φ : Euc2)
  have hH_meas : MeasurableSet H :=
    continuous_circlePt.measurable (Metric.isClosed_closedHemisphere _).measurableSet
  let μ₁ := ENNReal.ofReal ((1 / 2 + ε) / (Real.pi / 2)) •
    volume.restrict (Set.Ioc (Real.pi / 2) Real.pi)
  let μ₂ := ENNReal.ofReal ((1 / 4 - ε) / (Real.pi / 4)) • volume.restrict (Set.Ioc 0 (Real.pi / 4))
  let μ₃ := ENNReal.ofReal ((1 / 8) / (Real.pi / 4)) •
    volume.restrict (Set.Ico (Real.pi / 4) (Real.pi / 2))
  let μ₄ := ENNReal.ofReal ((1 / 8) / (Real.pi / 4)) •
    volume.restrict (Set.Ico (-3 * Real.pi / 4) (-Real.pi / 2))
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_ofReal_restrict_Ioc
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_ofReal_restrict_Ioc
  have : IsFiniteMeasure μ₃ := isFiniteMeasure_ofReal_restrict_Ico
  have : IsFiniteMeasure μ₄ := isFiniteMeasure_ofReal_restrict_Ico
  have hμ₃₄ : μ₃.real H + μ₄.real H = 1 / 8 := by
    have hmap : μ₃ = μ₄.map (· + Real.pi) := by
      ext B hB
      rw [Measure.map_apply (measurable_add_const Real.pi) hB, smul_apply, smul_apply, smul_eq_mul,
        smul_eq_mul, Measure.restrict_apply hB,
        Measure.restrict_apply ((measurable_add_const Real.pi) hB)]
      congr 1
      have hpre_eq : (· + Real.pi) ⁻¹' B ∩ Set.Ico (-3 * Real.pi / 4) (-Real.pi / 2) =
          (· + Real.pi) ⁻¹' (B ∩ Set.Ico (Real.pi / 4) (Real.pi / 2)) := by
        ext t; simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ico]
        exact ⟨fun ⟨htB, h1, h2⟩ ↦ ⟨htB, by linarith, by linarith⟩,
          fun ⟨htB, h1, h2⟩ ↦ ⟨htB, by linarith, by linarith⟩⟩
      rw [hpre_eq]
      calc volume (B ∩ Set.Ico (Real.pi / 4) (Real.pi / 2))
          = (volume.map (· + Real.pi)) (B ∩ Set.Ico (Real.pi / 4) (Real.pi / 2)) := by
            rw [map_add_right_eq_self volume Real.pi]
        _ = volume ((· + Real.pi) ⁻¹' (B ∩ Set.Ico (Real.pi / 4) (Real.pi / 2))) :=
            Measure.map_apply (measurable_add_const Real.pi) (hB.inter measurableSet_Ico)
    have heq_meas : MeasurableSet (TauCeti.sphereEquator (circlePt φ : Euc2)) :=
      measurableSet_sphereEquator' _
    have hnull_eq : μ₄ (circlePt ⁻¹' TauCeti.sphereEquator (circlePt φ : Euc2)) = 0 := by
      have h0 :=
        isSmoothSphereMeasure_iff.1 (isSmoothSphereMeasure_fourIntervalCircleMeasure 0) (circlePt φ)
      rw [fourIntervalCircleMeasure_def, Measure.map_apply continuous_circlePt.measurable heq_meas,
        fourIntervalAngleMeasure_def] at h0
      simp only [add_apply] at h0; exact (add_eq_zero.1 h0).2
    have hsym : (· + Real.pi) ⁻¹' H =
        Hᶜ ∪ (circlePt ⁻¹' TauCeti.sphereEquator (circlePt φ : Euc2)) := by
      ext t; simp only [H, Set.mem_preimage, Metric.mem_closedHemisphere, inner_circlePt,
        Set.mem_union, Set.mem_compl_iff, not_le, TauCeti.mem_sphereEquator]
      rw [show t + Real.pi - φ = (t - φ) + Real.pi by ring, Real.cos_add_pi]
      exact ⟨fun h ↦ (lt_or_eq_of_le (by linarith : Real.cos (t - φ) ≤ 0)).imp id id,
        by rintro (hlt | heq) <;> linarith⟩
    have hμ₃_H : μ₃.real H = μ₄.real (Hᶜ) := by
      rw [measureReal_def, measureReal_def, hmap,
        Measure.map_apply (measurable_add_const Real.pi) hH_meas, hsym,
        le_antisymm ((measure_union_le _ _).trans (by simp [hnull_eq]))
          (measure_mono Set.subset_union_left)]
    rw [hμ₃_H, add_comm, measureReal_add_measureReal_compl (μ := μ₄) hH_meas, measureReal_def,
      smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ico,
      ← ENNReal.ofReal_mul hw3, ENNReal.toReal_ofReal (mul_nonneg hw3 (sub_nonneg.2 (by linarith))),
      show -Real.pi / 2 - -3 * Real.pi / 4 = Real.pi / 4 by ring]
    field_simp [hpi.ne']
  have hcos_iff : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi,
      t ∈ H ↔ t ∈ Set.Icc (φ - Real.pi / 2) (φ + Real.pi / 2) ∪
        Set.Icc (φ + 3 * Real.pi / 2) (φ + 2 * Real.pi) := fun t ht ↦ by
    simp only [H, Set.mem_preimage, Metric.mem_closedHemisphere, inner_circlePt, Set.mem_union,
      Set.mem_Icc]
    refine ⟨fun hcos ↦ ?_, ?_⟩
    · rcases cos_sub_nonneg_angle_cases (⟨by linarith [ht.1, hpi], ht.2⟩ : t ∈ Set.Ioc _ _) hφ
        hcos with h | h | h
      · exact Or.inl h
      · exfalso; linarith [ht.1, hφ.2]
      · exact Or.inr ⟨h, by linarith [ht.2, hφ.1]⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      · rw [← Real.cos_sub_two_pi]; exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hsum : (fourIntervalCircleMeasure ε).real (Metric.closedHemisphere (circlePt φ : Euc2)) =
      μ₁.real H + μ₂.real H + (μ₃.real H + μ₄.real H) := by
    rw [measureReal_def, fourIntervalCircleMeasure_def,
      Measure.map_apply continuous_circlePt.measurable
        (Metric.isClosed_closedHemisphere _).measurableSet,
      ← measureReal_def, fourIntervalAngleMeasure_def]
    change (μ₁ + μ₂ + μ₃ + μ₄).real H = _
    rw [measureReal_add_apply, measureReal_add_apply, measureReal_add_apply]; ring
  rw [hsum, hμ₃₄, measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
    ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw2]
  have hpart1 : (volume.restrict (Set.Ioc (Real.pi / 2) Real.pi)).real H =
      max 0 (min Real.pi (φ + Real.pi / 2) - max (Real.pi / 2) (φ - Real.pi / 2)) +
      max 0 (min Real.pi (φ + 2 * Real.pi) - max (Real.pi / 2) (φ + 3 * Real.pi / 2)) := by
    have heq : H ∩ Set.Ioc (Real.pi / 2) Real.pi =
        (Set.Icc (φ - Real.pi / 2) (φ + Real.pi / 2) ∩ Set.Ioc (Real.pi / 2) Real.pi) ∪
        (Set.Icc (φ + 3 * Real.pi / 2) (φ + 2 * Real.pi) ∩ Set.Ioc (Real.pi / 2) Real.pi) := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_union]
      exact ⟨fun ⟨htH, htI⟩ ↦ ((hcos_iff t ⟨by linarith [htI.1, hpi], htI.2⟩).1 htH).imp
          (⟨·, htI⟩) (⟨·, htI⟩),
        fun h ↦ h.elim
          (fun ⟨hA, htI⟩ ↦ ⟨(hcos_iff t ⟨by linarith [htI.1, hpi], htI.2⟩).2 (Or.inl hA), htI⟩)
          (fun ⟨hB, htI⟩ ↦ ⟨(hcos_iff t ⟨by linarith [htI.1, hpi], htI.2⟩).2 (Or.inr hB), htI⟩)⟩
    have hdisj : Disjoint
        (Set.Icc (φ - Real.pi / 2) (φ + Real.pi / 2) ∩ Set.Ioc (Real.pi / 2) Real.pi)
        (Set.Icc (φ + 3 * Real.pi / 2) (φ + 2 * Real.pi) ∩ Set.Ioc (Real.pi / 2) Real.pi) :=
      Set.disjoint_left.2 fun t ⟨⟨_, h1⟩, _⟩ ⟨⟨h2, _⟩, _⟩ ↦ by linarith
    have hfin1 :
        volume (Set.Icc (φ - Real.pi / 2) (φ + Real.pi / 2) ∩ Set.Ioc (Real.pi / 2) Real.pi) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono Set.inter_subset_right)
    have hfin2 : volume (Set.Icc (φ + 3 * Real.pi / 2) (φ + 2 * Real.pi) ∩
        Set.Ioc (Real.pi / 2) Real.pi) ≠ ∞ :=
      ne_top_of_le_ne_top (by simp [Real.volume_Ioc]) (measure_mono Set.inter_subset_right)
    rw [measureReal_def, Measure.restrict_apply hH_meas, heq,
      measure_union hdisj (measurableSet_Icc.inter measurableSet_Ioc),
      ENNReal.toReal_add hfin1 hfin2, ← Measure.restrict_apply measurableSet_Icc,
      ← Measure.restrict_apply measurableSet_Icc, ← measureReal_def, ← measureReal_def,
      volume_restrict_Ioc_real_inter_Icc, volume_restrict_Ioc_real_inter_Icc]
  have hpart2 : (volume.restrict (Set.Ioc 0 (Real.pi / 4))).real H =
      max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2)) := by
    have heq : H ∩ Set.Ioc 0 (Real.pi / 4) =
        Set.Icc (φ - Real.pi / 2) (φ + Real.pi / 2) ∩ Set.Ioc 0 (Real.pi / 4) := by
      ext t; simp only [Set.mem_inter_iff]
      refine ⟨fun ⟨htH, htI⟩ ↦ ⟨?_, htI⟩, fun ⟨hA, htI⟩ ↦
        ⟨(hcos_iff t ⟨htI.1, by linarith [htI.2, hpi]⟩).2 (Or.inl hA), htI⟩⟩
      rcases (hcos_iff t ⟨htI.1, by linarith [htI.2, hpi]⟩).1 htH with hA | hB
      · exact hA
      · exfalso; linarith [hB.1, hφ.1, htI.2]
    rw [measureReal_def, Measure.restrict_apply hH_meas, heq,
      ← Measure.restrict_apply measurableSet_Icc, ← measureReal_def,
      volume_restrict_Ioc_real_inter_Icc]
  rw [hpart1, hpart2]; ring

private lemma fourIntervalCircleMeasure_zero_real_closedHemisphere
    {φ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (fourIntervalCircleMeasure 0).real (Metric.closedHemisphere (circlePt φ : Euc2)) =
      1 / 8 +
        (max 0 (min Real.pi (φ + Real.pi / 2) - max (Real.pi / 2) (φ - Real.pi / 2)) +
         max 0 (min Real.pi (φ + 2 * Real.pi) - max (Real.pi / 2) (φ + 3 * Real.pi / 2)) +
         max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2))) / Real.pi := by
  have hpi := Real.pi_pos
  rw [fourIntervalCircleMeasure_real_closedHemisphere (ε := 0) (by norm_num) hφ]
  field_simp [hpi.ne']; ring

private lemma max_zero_sub_eq_zero {x y : ℝ} (h : x ≤ y) : max 0 (x - y) = 0 :=
  max_eq_left (sub_nonpos.2 h)

private lemma max_zero_sub_eq_self {x y : ℝ} (h : y ≤ x) : max 0 (x - y) = x - y :=
  max_eq_right (sub_nonneg.2 h)

private lemma fourIntervalCircleMeasure_zero_real_piecewise
    {φ : ℝ} (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (fourIntervalCircleMeasure 0).real (Metric.closedHemisphere (circlePt φ : Euc2)) =
      if φ ≤ -Real.pi / 2 then 1 / 8 + (-Real.pi / 2 - φ) / Real.pi
      else if φ ≤ -Real.pi / 4 then 1 / 8 + (φ + Real.pi / 2) / Real.pi
      else if φ ≤ 0 then 3 / 8
      else if φ ≤ Real.pi / 2 then 3 / 8 + φ / Real.pi
      else if φ ≤ 3 * Real.pi / 4 then 5 / 8 + (3 * Real.pi / 4 - φ) / Real.pi
      else 5 / 8 := by
  have hpi := Real.pi_pos
  have hA0 : ∀ {ψ : ℝ}, ψ ≤ 0 →
      max 0 (min Real.pi (ψ + Real.pi / 2) - max (Real.pi / 2) (ψ - Real.pi / 2)) = 0 :=
    fun hψ ↦ max_zero_sub_eq_zero
      (le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _)))
  have hB0 : ∀ {ψ : ℝ}, -Real.pi / 2 < ψ →
      max 0 (min Real.pi (ψ + 2 * Real.pi) - max (Real.pi / 2) (ψ + 3 * Real.pi / 2)) = 0 :=
    fun hψ ↦ max_zero_sub_eq_zero
      (le_trans (min_le_left _ _) (le_trans (by linarith) (le_max_right _ _)))
  rw [fourIntervalCircleMeasure_zero_real_closedHemisphere hφ]
  split_ifs with h1 h2 h3 h4 h5
  · have hC0 : max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2)) = 0 :=
      max_zero_sub_eq_zero
        (le_trans (min_le_right _ _) (le_trans (by linarith) (le_max_left _ _)))
    rw [hA0 (by linarith), hC0, min_eq_left (by linarith [hφ.1]),
      max_zero_sub_eq_self (max_le (by linarith) (by linarith)),
      max_eq_right (by linarith [hφ.1])]; ring
  · rw [hA0 (by linarith), hB0 (not_le.1 h1), min_eq_right (by linarith),
      max_zero_sub_eq_self (max_le (by linarith [not_le.1 h1]) (by linarith)),
      max_eq_left (by linarith)]; ring
  · rw [hA0 h3, hB0 (not_le.1 h1), min_eq_left (by linarith [not_le.1 h2]),
      max_zero_sub_eq_self (max_le (by linarith) (by linarith)), max_eq_left (by linarith)]
    field_simp [hpi.ne']; ring
  · rw [hB0 (not_le.1 h1), min_eq_right (by linarith),
      max_zero_sub_eq_self (max_le (by linarith [not_le.1 h3]) (by linarith)),
      max_eq_left (by linarith), min_eq_left (by linarith [not_le.1 h3]),
      max_zero_sub_eq_self (max_le (by linarith) (by linarith)), max_eq_left (by linarith)]
    field_simp [hpi.ne']; ring
  · rw [hB0 (not_le.1 h1), min_eq_left (by linarith [not_le.1 h4]),
      max_zero_sub_eq_self (max_le (by linarith) (by linarith)), max_eq_left (by linarith),
      min_eq_left (by linarith [not_le.1 h4]),
      max_zero_sub_eq_self (max_le (by linarith) (by linarith)),
      max_eq_right (by linarith [not_le.1 h4])]
    field_simp [hpi.ne']; ring
  · have hC0 : max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2)) = 0 :=
      max_zero_sub_eq_zero
        (le_trans (min_le_left _ _) (le_trans (by linarith [not_le.1 h5]) (le_max_right _ _)))
    rw [hB0 (not_le.1 h1), hC0, min_eq_left (by linarith [not_le.1 h4]),
      max_zero_sub_eq_self (max_le (by linarith) (by linarith [hφ.2])),
      max_eq_left (by linarith [hφ.2])]
    field_simp [hpi.ne']; ring

private lemma one_eighth_le_fourIntervalCircleMeasure_zero_real_closedHemisphere (u : Sph Euc2) :
    1 / 8 ≤ (fourIntervalCircleMeasure 0).real (Metric.closedHemisphere (u : Euc2)) := by
  obtain ⟨φ, hφ, rfl⟩ := exists_angle_Ioc_eq_circlePt u
  rw [fourIntervalCircleMeasure_zero_real_closedHemisphere hφ]
  have : 0 ≤ (max 0 (min Real.pi (φ + Real.pi / 2) - max (Real.pi / 2) (φ - Real.pi / 2)) +
      max 0 (min Real.pi (φ + 2 * Real.pi) - max (Real.pi / 2) (φ + 3 * Real.pi / 2)) +
      max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2))) / Real.pi := by
    positivity
  linarith

private lemma inner_circlePt_nonneg_angle_cases {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) (hφ : φ ∈ Set.Ioc (-Real.pi) Real.pi)
    (hcos : 0 ≤ Real.cos (θ - φ)) :
    (θ - Real.pi / 2 ≤ φ ∧ φ ≤ θ + Real.pi / 2) ∨
      φ ≤ θ - 3 * Real.pi / 2 ∨ θ + 3 * Real.pi / 2 ≤ φ := by
  rcases cos_sub_nonneg_angle_cases hθ hφ hcos with ⟨h1, h2⟩ | h | h
  · exact Or.inl ⟨by linarith, by linarith⟩
  · exact Or.inr (Or.inr (by linarith))
  · exact Or.inr (Or.inl (by linarith))

/-- **Example 4 (equation (24), exact piecewise depth)**: for `P = fourIntervalCircleMeasure 0`
and `θ ∈ (-π, π]`, `angularHalfspaceDepth P (circlePt θ)` equals the five-piece formula in
equation (24). -/
theorem angularHalfspaceDepth_fourIntervalCircleMeasure_zero {θ : ℝ}
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ProbabilityTheory.angularHalfspaceDepth (fourIntervalCircleMeasure 0) (circlePt θ) =
      if θ ≤ 0 then 1 / 8
      else if θ ≤ Real.pi / 4 then 1 / 8 + θ / Real.pi
      else if θ ≤ Real.pi / 2 then 3 / 8
      else if θ ≤ 3 * Real.pi / 4 then 1 / 2 - |θ - 5 * Real.pi / 8| / Real.pi
      else 1 / 8 + (Real.pi - θ) / Real.pi := by
  have hpi := Real.pi_pos
  have hcos_half : ∀ α : ℝ,
      circlePt (α + Real.pi / 2) ∈ Metric.closedHemisphere (circlePt α : Euc2) := fun α ↦ by
    rw [Metric.mem_closedHemisphere, inner_circlePt,
      show α + Real.pi / 2 - α = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcos_three_half : ∀ α : ℝ,
      circlePt (α + 3 * Real.pi / 2) ∈ Metric.closedHemisphere (circlePt α : Euc2) := fun α ↦ by
    rw [Metric.mem_closedHemisphere, inner_circlePt,
      show α + 3 * Real.pi / 2 - α = Real.pi / 2 + Real.pi by ring,
      Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
  have hdiv_le : ∀ a b : ℝ, a ≤ b → a / Real.pi ≤ b / Real.pi :=
    fun a b hab ↦ div_le_div_of_nonneg_right hab hpi.le
  have hpi4 : (Real.pi / 4) / Real.pi = 1 / 4 := by field_simp [hpi.ne']
  have hpi2 : (Real.pi / 2) / Real.pi = 1 / 2 := by field_simp [hpi.ne']
  split_ifs with h1 h2 h3 h4
  · refine le_antisymm ?_ (le_angularHalfspaceDepth_iff _ _ _ |>.2 fun u _ ↦
      one_eighth_le_fourIntervalCircleMeasure_zero_real_closedHemisphere u)
    have hmem : circlePt θ ∈ Metric.closedHemisphere (circlePt (-Real.pi / 2) : Euc2) := by
      rw [Metric.mem_closedHemisphere, inner_circlePt]
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, hpi], by linarith⟩
    have hval := fourIntervalCircleMeasure_zero_real_piecewise (φ := -Real.pi / 2)
      ⟨by linarith, by linarith⟩
    simp only [le_refl, ↓reduceIte] at hval; norm_num at hval
    exact (angularHalfspaceDepth_le_measureReal_closedHemisphere _ hmem).trans_eq hval
  · have hval₀ := fourIntervalCircleMeasure_zero_real_piecewise (φ := θ - Real.pi / 2)
      ⟨by linarith [not_le.1 h1], by linarith⟩
    simp only [show ¬ (θ - Real.pi / 2 ≤ -Real.pi / 2) by linarith [not_le.1 h1], ↓reduceIte,
      show θ - Real.pi / 2 ≤ -Real.pi / 4 by linarith] at hval₀
    have heq₀ : (fourIntervalCircleMeasure 0).real
        (Metric.closedHemisphere (circlePt (θ - Real.pi / 2) : Euc2)) = 1 / 8 + θ / Real.pi := by
      rw [hval₀]; ring
    refine le_antisymm ((angularHalfspaceDepth_le_measureReal_closedHemisphere _
      (by simpa [sub_add_cancel] using hcos_half (θ - Real.pi / 2))).trans_eq heq₀) ?_
    rw [le_angularHalfspaceDepth_iff]; intro u hu
    obtain ⟨φ, hφ, rfl⟩ := exists_angle_Ioc_eq_circlePt u
    rw [Metric.mem_closedHemisphere, inner_circlePt] at hu
    have hφ_ge : θ - Real.pi / 2 ≤ φ := by
      rcases inner_circlePt_nonneg_angle_cases hθ hφ hu with ⟨h, _⟩ | h | h
      · exact h
      · linarith [hφ.1, not_le.1 h1]
      · linarith [hφ.2]
    rw [fourIntervalCircleMeasure_zero_real_piecewise hφ]
    split_ifs with c1 c2 c3 c4 c5
    · linarith [hdiv_le θ (Real.pi / 4) h2, hpi4,
        div_nonneg (by linarith : (0 : ℝ) ≤ -Real.pi / 2 - φ) hpi.le]
    · exact add_le_add_right (hdiv_le _ _ (by linarith)) (1 / 8 : ℝ)
    · linarith [hdiv_le _ _ h2, hpi4]
    · linarith [hdiv_le _ _ h2, hpi4, div_nonneg (by linarith : (0 : ℝ) ≤ φ) hpi.le]
    · linarith [hdiv_le _ _ h2, hpi4,
        div_nonneg (by linarith : (0 : ℝ) ≤ 3 * Real.pi / 4 - φ) hpi.le]
    · linarith [hdiv_le _ _ h2, hpi4]
  · have hval₀ := fourIntervalCircleMeasure_zero_real_piecewise (φ := θ - Real.pi / 2)
      ⟨by linarith [not_le.1 h2], by linarith⟩
    simp only [show ¬ (θ - Real.pi / 2 ≤ -Real.pi / 2) by linarith [not_le.1 h2],
      show ¬ (θ - Real.pi / 2 ≤ -Real.pi / 4) by linarith [not_le.1 h2], ↓reduceIte,
      show θ - Real.pi / 2 ≤ 0 by linarith] at hval₀
    refine le_antisymm ((angularHalfspaceDepth_le_measureReal_closedHemisphere _
      (by simpa [sub_add_cancel] using hcos_half (θ - Real.pi / 2))).trans_eq hval₀) ?_
    rw [le_angularHalfspaceDepth_iff]; intro u hu
    obtain ⟨φ, hφ, rfl⟩ := exists_angle_Ioc_eq_circlePt u
    rw [Metric.mem_closedHemisphere, inner_circlePt] at hu
    have hφ_ge : -Real.pi / 4 < φ := by
      rcases inner_circlePt_nonneg_angle_cases hθ hφ hu with ⟨h, _⟩ | h | h
      · linarith [not_le.1 h2]
      · linarith [hφ.1, not_le.1 h2]
      · linarith [hφ.2]
    rw [fourIntervalCircleMeasure_zero_real_piecewise hφ]
    split_ifs with c1 c2 c3 c4 c5 <;> try linarith
    · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ φ) hpi.le]
    · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 3 * Real.pi / 4 - φ) hpi.le]
  · have hval₁ := fourIntervalCircleMeasure_zero_real_piecewise (φ := θ - Real.pi / 2)
      ⟨by linarith [not_le.1 h3], by linarith⟩
    simp only [show ¬ (θ - Real.pi / 2 ≤ -Real.pi / 2) by linarith [not_le.1 h3],
      show ¬ (θ - Real.pi / 2 ≤ -Real.pi / 4) by linarith [not_le.1 h3],
      show ¬ (θ - Real.pi / 2 ≤ 0) by linarith [not_le.1 h3], ↓reduceIte,
      show θ - Real.pi / 2 ≤ Real.pi / 2 by linarith [hpi]] at hval₁
    have hval₂ := fourIntervalCircleMeasure_zero_real_piecewise (φ := θ - 3 * Real.pi / 2)
      ⟨by linarith [not_le.1 h3], by linarith⟩
    simp only [show θ - 3 * Real.pi / 2 ≤ -Real.pi / 2 by linarith, ↓reduceIte] at hval₂
    have hmin_eq : min (3 / 8 + (θ - Real.pi / 2) / Real.pi)
        (1 / 8 + (-Real.pi / 2 - (θ - 3 * Real.pi / 2)) / Real.pi) =
        1 / 2 - |θ - 5 * Real.pi / 8| / Real.pi := by
      have hdiff : (3 / 8 + (θ - Real.pi / 2) / Real.pi) -
          (1 / 8 + (-Real.pi / 2 - (θ - 3 * Real.pi / 2)) / Real.pi) =
          (2 * θ - 5 * Real.pi / 4) / Real.pi := by field_simp [hpi.ne']; ring
      rcases le_total θ (5 * Real.pi / 8) with hle | hge
      · rw [abs_of_nonpos (by linarith), min_eq_left (sub_nonpos.1
          (hdiff.symm ▸ div_nonpos_of_nonpos_of_nonneg (by linarith) hpi.le))]
        field_simp [hpi.ne']; ring
      · rw [abs_of_nonneg (by linarith), min_eq_right (sub_nonneg.1
          (hdiff.symm ▸ div_nonneg (by linarith) hpi.le))]
        field_simp [hpi.ne']; ring
    refine le_antisymm ?_ ?_
    · rw [← hmin_eq, le_min_iff]
      exact ⟨(angularHalfspaceDepth_le_measureReal_closedHemisphere _
        (by simpa [sub_add_cancel] using hcos_half (θ - Real.pi / 2))).trans_eq hval₁,
        (angularHalfspaceDepth_le_measureReal_closedHemisphere _
        (by simpa [sub_add_cancel] using hcos_three_half (θ - 3 * Real.pi / 2))).trans_eq hval₂⟩
    · rw [le_angularHalfspaceDepth_iff, ← hmin_eq]; intro u hu
      obtain ⟨φ, hφ, rfl⟩ := exists_angle_Ioc_eq_circlePt u
      rw [Metric.mem_closedHemisphere, inner_circlePt] at hu
      have hcases : φ ≤ θ - 3 * Real.pi / 2 ∨ θ - Real.pi / 2 ≤ φ := by
        rcases inner_circlePt_nonneg_angle_cases hθ hφ hu with ⟨h, _⟩ | h | h
        · exact Or.inr h
        · exact Or.inl h
        · linarith [hφ.2, not_le.1 h3]
      rw [fourIntervalCircleMeasure_zero_real_piecewise hφ]
      rcases hcases with hleft | hright
      · refine (min_le_right _ _).trans ?_
        simp only [show φ ≤ -Real.pi / 2 by linarith, ↓reduceIte]
        exact add_le_add_right (hdiv_le _ _ (by linarith)) (1 / 8 : ℝ)
      · refine (min_le_left _ _).trans ?_
        have hstep : 3 / 8 + (θ - Real.pi / 2) / Real.pi ≤ 5 / 8 := by
          linarith [hdiv_le (θ - Real.pi / 2) (Real.pi / 4) (by linarith), hpi4]
        split_ifs with c1 c2 c3 c4 c5
        · linarith [hstep, div_nonneg (by linarith : (0 : ℝ) ≤ -Real.pi / 2 - φ) hpi.le]
        · linarith [hstep, div_nonneg (by linarith : (0 : ℝ) ≤ φ + Real.pi / 2) hpi.le]
        · linarith [hdiv_le (θ - Real.pi / 2) 0 (by linarith)]
        · exact add_le_add_right (hdiv_le _ _ hright) (3 / 8 : ℝ)
        · linarith [hstep, div_nonneg (by linarith : (0 : ℝ) ≤ 3 * Real.pi / 4 - φ) hpi.le]
        · exact hstep
  · have hval₀ := fourIntervalCircleMeasure_zero_real_piecewise (φ := θ - 3 * Real.pi / 2)
      ⟨by linarith [not_le.1 h4], by linarith [hθ.2]⟩
    simp only [show θ - 3 * Real.pi / 2 ≤ -Real.pi / 2 by linarith [hθ.2], ↓reduceIte] at hval₀
    have heq₀ : (fourIntervalCircleMeasure 0).real
        (Metric.closedHemisphere (circlePt (θ - 3 * Real.pi / 2) : Euc2)) =
        1 / 8 + (Real.pi - θ) / Real.pi := by rw [hval₀]; ring
    refine le_antisymm ((angularHalfspaceDepth_le_measureReal_closedHemisphere _
      (by simpa [sub_add_cancel] using hcos_three_half (θ - 3 * Real.pi / 2))).trans_eq heq₀) ?_
    rw [le_angularHalfspaceDepth_iff]; intro u hu
    obtain ⟨φ, hφ, rfl⟩ := exists_angle_Ioc_eq_circlePt u
    rw [Metric.mem_closedHemisphere, inner_circlePt] at hu
    have hcases : φ ≤ θ - 3 * Real.pi / 2 ∨ θ - Real.pi / 2 ≤ φ := by
      rcases inner_circlePt_nonneg_angle_cases hθ hφ hu with ⟨h, _⟩ | h | h
      · exact Or.inr h
      · exact Or.inl h
      · linarith [hφ.2, not_le.1 h4]
    rw [fourIntervalCircleMeasure_zero_real_piecewise hφ]
    rcases hcases with hleft | hright
    · simp only [show φ ≤ -Real.pi / 2 by linarith [hθ.2], ↓reduceIte]
      exact add_le_add_right (hdiv_le _ _ (by linarith)) (1 / 8 : ℝ)
    · have h38 : 1 / 8 + (Real.pi - θ) / Real.pi ≤ 3 / 8 := by
        linarith [hdiv_le (Real.pi - θ) (Real.pi / 4) (by linarith), hpi4]
      split_ifs with c1 c2 c3 c4 c5
      · linarith
      · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ φ + Real.pi / 2) hpi.le]
      · exact h38
      · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ φ) hpi.le]
      · linarith [div_nonneg (by linarith : (0 : ℝ) ≤ 3 * Real.pi / 4 - φ) hpi.le]
      · linarith

/-- **Example 4 (central region at `α = 3 / 8`)**: for `P = fourIntervalCircleMeasure 0`,
`angularHalfspaceRegion P (3 / 8) = circlePt '' Set.Icc (π / 4) (3 * π / 4)`. -/
theorem angularHalfspaceRegion_fourIntervalCircleMeasure_zero_three_eighths :
    ProbabilityTheory.angularHalfspaceRegion (fourIntervalCircleMeasure 0) (3 / 8) =
      circlePt '' Set.Icc (Real.pi / 4) (3 * Real.pi / 4) := by
  have hpi := Real.pi_pos
  have hpi4 : (Real.pi / 4) / Real.pi = 1 / 4 := by field_simp [hpi.ne']
  ext x; rw [mem_angularHalfspaceRegion]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨θ, hθ, rfl⟩ := exists_angle_Ioc_eq_circlePt x
    rw [angularHalfspaceDepth_fourIntervalCircleMeasure_zero hθ] at hx
    refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
    · by_contra hlt; push Not at hlt; split_ifs at hx
      all_goals linarith [div_lt_div_of_pos_right (by linarith : θ < Real.pi / 4) hpi, hpi4]
    · by_contra hgt; push Not at hgt; split_ifs at hx
      all_goals linarith [div_lt_div_of_pos_right (by linarith : Real.pi - θ < Real.pi / 4) hpi,
        hpi4]
  · rintro ⟨θ, hθ, rfl⟩
    rw [angularHalfspaceDepth_fourIntervalCircleMeasure_zero
      ⟨by linarith [hθ.1, hpi], by linarith [hθ.2, hpi]⟩]
    split_ifs with h1 h2 h3 h4
    · linarith [hθ.1, hpi]
    · have : θ = Real.pi / 4 := le_antisymm h2 hθ.1
      subst this; rw [hpi4]; linarith
    · linarith
    · have habs : |θ - 5 * Real.pi / 8| ≤ Real.pi / 8 := by rw [abs_le]; constructor <;> linarith
      have hdiv := div_le_div_of_nonneg_right habs hpi.le
      rw [show (Real.pi / 8) / Real.pi = 1 / 8 by field_simp [hpi.ne']] at hdiv; linarith
    · linarith [hθ.2]

/-- **Example 4 (closure of strict superlevel set at `α = 3 / 8`)**:
`closure {x | 3 / 8 < angularHalfspaceDepth P x} = circlePt '' Set.Icc (π / 2) (3 * π / 4)`. -/
theorem closure_gt_angularHalfspaceDepth_fourIntervalCircleMeasure_zero_three_eighths :
    closure {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      (3 / 8 : ℝ) < ProbabilityTheory.angularHalfspaceDepth (fourIntervalCircleMeasure 0) x} =
      circlePt '' Set.Icc (Real.pi / 2) (3 * Real.pi / 4) := by
  have hpi := Real.pi_pos
  have hpi4 : (Real.pi / 4) / Real.pi = 1 / 4 := by field_simp [hpi.ne']
  have hpi8 : (Real.pi / 8) / Real.pi = 1 / 8 := by field_simp [hpi.ne']
  have hgt_eq : {x : Sph Euc2 |
      (3 / 8 : ℝ) < angularHalfspaceDepth (fourIntervalCircleMeasure 0) x} =
      circlePt '' Set.Ioo (Real.pi / 2) (3 * Real.pi / 4) := by
    ext x; rw [Set.mem_ofPred_eq]
    refine ⟨fun hx ↦ ?_, ?_⟩
    · obtain ⟨θ, hθ, rfl⟩ := exists_angle_Ioc_eq_circlePt x
      rw [angularHalfspaceDepth_fourIntervalCircleMeasure_zero hθ] at hx
      refine ⟨θ, ⟨?_, ?_⟩, rfl⟩
      · by_contra hle; push Not at hle; split_ifs at hx
        all_goals linarith [div_le_div_of_nonneg_right (by linarith : θ ≤ Real.pi / 4) hpi.le, hpi4]
      · by_contra hge; push Not at hge; split_ifs at hx
        all_goals try linarith
        · have : θ = 3 * Real.pi / 4 := by linarith
          subst this
          rw [show 3 * Real.pi / 4 - 5 * Real.pi / 8 = Real.pi / 8 by ring,
            abs_of_pos (by linarith), hpi8] at hx; linarith
        · linarith [div_lt_div_of_pos_right (by linarith : Real.pi - θ < Real.pi / 4) hpi, hpi4]
    · rintro ⟨θ, hθ, rfl⟩
      rw [angularHalfspaceDepth_fourIntervalCircleMeasure_zero
        ⟨by linarith [hθ.1, hpi], by linarith [hθ.2, hpi]⟩]
      simp only [show ¬ θ ≤ 0 by linarith [hθ.1, hpi],
        show ¬ θ ≤ Real.pi / 4 by linarith [hθ.1, hpi],
        show ¬ θ ≤ Real.pi / 2 by linarith [hθ.1], hθ.2.le, ↓reduceIte]
      have habs : |θ - 5 * Real.pi / 8| < Real.pi / 8 := by
        rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]
      linarith [div_lt_div_of_pos_right habs hpi, hpi8]
  rw [hgt_eq]
  refine le_antisymm
    ((isCompact_Icc.image continuous_circlePt).isClosed.closure_subset_iff.2
      (Set.image_mono Set.Ioo_subset_Icc_self)) ?_
  calc circlePt '' Set.Icc (Real.pi / 2) (3 * Real.pi / 4)
      = circlePt '' closure (Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)) := by
          rw [closure_Ioo (by linarith)]
    _ ⊆ closure (circlePt '' Set.Ioo (Real.pi / 2) (3 * Real.pi / 4)) :=
          image_closure_subset_closure_image continuous_circlePt

/-- **Example 4 (failure of strict monotonicity)**: `angularHalfspaceDepth
(fourIntervalCircleMeasure 0)` is not strictly monotone on `(min ahD, max ahD)`. -/
theorem not_isStrictlyMonotoneLevels_angularHalfspaceDepth_fourIntervalCircleMeasure_zero :
    ¬ Topology.IsStrictlyMonotoneLevels
      (ProbabilityTheory.angularHalfspaceDepth (fourIntervalCircleMeasure 0))
      (⨅ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ProbabilityTheory.angularHalfspaceDepth (fourIntervalCircleMeasure 0) x)
      (⨆ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        ProbabilityTheory.angularHalfspaceDepth (fourIntervalCircleMeasure 0) x) := by
  intro hmono
  have := isProbabilityMeasure_fourIntervalCircleMeasure (ε := 0) (by norm_num)
  have hpi := Real.pi_pos
  have hmin : (⨅ x : Sph Euc2, angularHalfspaceDepth (fourIntervalCircleMeasure 0) x) ≤ 1 / 8 := by
    have h0 := angularHalfspaceDepth_fourIntervalCircleMeasure_zero (θ := 0)
      ⟨by linarith, by linarith⟩
    simp only [le_refl, ↓reduceIte] at h0
    exact h0 ▸ ciInf_le ⟨0, Set.forall_mem_range.2 (angularHalfspaceDepth_nonneg _)⟩ (circlePt 0)
  have hmax : (1 / 2 : ℝ) ≤
      ⨆ x : Sph Euc2, angularHalfspaceDepth (fourIntervalCircleMeasure 0) x := by
    have h58 := angularHalfspaceDepth_fourIntervalCircleMeasure_zero (θ := 5 * Real.pi / 8)
      ⟨by linarith, by linarith⟩
    simp only [show ¬ 5 * Real.pi / 8 ≤ 0 by linarith,
      show ¬ 5 * Real.pi / 8 ≤ Real.pi / 4 by linarith,
      show ¬ 5 * Real.pi / 8 ≤ Real.pi / 2 by linarith,
      show 5 * Real.pi / 8 ≤ 3 * Real.pi / 4 by linarith, ↓reduceIte, sub_self, abs_zero,
      zero_div, sub_zero] at h58
    exact h58 ▸ le_ciSup ⟨1, Set.forall_mem_range.2 (angularHalfspaceDepth_le_one _)⟩
      (circlePt (5 * Real.pi / 8))
  have heq := Topology.isStrictlyMonotoneLevels_iff.1 hmono (3 / 8) ⟨by linarith, by linarith⟩
  change angularHalfspaceRegion (fourIntervalCircleMeasure 0) (3 / 8) = _ at heq
  rw [angularHalfspaceRegion_fourIntervalCircleMeasure_zero_three_eighths,
    closure_gt_angularHalfspaceDepth_fourIntervalCircleMeasure_zero_three_eighths] at heq
  have hmem : circlePt (Real.pi / 4) ∈ circlePt '' Set.Icc (Real.pi / 4) (3 * Real.pi / 4) :=
    ⟨Real.pi / 4, ⟨le_rfl, by linarith⟩, rfl⟩
  rw [heq] at hmem; rcases hmem with ⟨θ, hθ, hpt⟩
  have hcos := congrArg (fun x : Sph Euc2 ↦ (x : Euc2) 0) hpt
  simp only [coe_circlePt_zero] at hcos
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2])
    (by linarith [hθ.1] : Real.pi / 4 < θ)]

private lemma abs_neg_one_pow_mul_div_lt {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) (n : ℕ) :
    |(-1 : ℝ) ^ n * (ε / ((n : ℝ) + 1))| < 1 / 16 := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (div_pos hε.1 (by positivity))]
  have hle : ε / ((n : ℝ) + 1) ≤ ε := div_le_self hε.1.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith [hε.2]

private lemma integral_fourIntervalCircleMeasure
    (f : BoundedContinuousFunction (Sph Euc2) ℝ) {δ : ℝ} (hδ : |δ| ≤ 1 / 4) :
    let g : ℝ → ℝ := fun θ ↦ f (circlePt θ)
    ∫ x, f x ∂(fourIntervalCircleMeasure δ) =
      ((1 / 2 + δ) / (Real.pi / 2)) * (∫ θ in Set.Ioc (Real.pi / 2) Real.pi, g θ) +
      ((1 / 4 - δ) / (Real.pi / 4)) * (∫ θ in Set.Ioc 0 (Real.pi / 4), g θ) +
      ((1 / 8) / (Real.pi / 4)) * (∫ θ in Set.Ico (Real.pi / 4) (Real.pi / 2), g θ) +
      ((1 / 8) / (Real.pi / 4)) * (∫ θ in Set.Ico (-3 * Real.pi / 4) (-Real.pi / 2), g θ) := by
  intro g; have hpi := Real.pi_pos
  have hg_cont : Continuous g := f.continuous.comp continuous_circlePt
  have hg_ico : ∀ a b : ℝ, IntegrableOn g (Set.Ico a b) volume :=
    fun _ _ ↦ hg_cont.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hw1 : 0 ≤ (1 / 2 + δ) / (Real.pi / 2) :=
    div_nonneg (by linarith [(abs_le.1 hδ).1]) (by linarith)
  have hw2 : 0 ≤ (1 / 4 - δ) / (Real.pi / 4) :=
    div_nonneg (by linarith [(abs_le.1 hδ).2]) (by linarith)
  rw [fourIntervalCircleMeasure_def,
    integral_map continuous_circlePt.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  change ∫ θ, g θ ∂(fourIntervalAngleMeasure δ) = _
  rw [fourIntervalAngleMeasure_def,
    integral_add_measure
      (((hg_cont.integrableOn_Ioc.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hg_cont.integrableOn_Ioc.smul_measure ENNReal.ofReal_ne_top)).add_measure
        ((hg_ico _ _).smul_measure ENNReal.ofReal_ne_top))
      ((hg_ico _ _).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure
      ((hg_cont.integrableOn_Ioc.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hg_cont.integrableOn_Ioc.smul_measure ENNReal.ofReal_ne_top))
      ((hg_ico _ _).smul_measure ENNReal.ofReal_ne_top),
    integral_add_measure (hg_cont.integrableOn_Ioc.smul_measure ENNReal.ofReal_ne_top)
      (hg_cont.integrableOn_Ioc.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal hw1, ENNReal.toReal_ofReal hw2,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (1 / 8 : ℝ) / (Real.pi / 4))]

/-- **Example 4 (weak convergence)**: for `ε ∈ (0, 1 / 16)`,
`P_n n := fourIntervalCircleMeasure ((-1 : ℝ) ^ n * (ε / (n + 1)))` converges weakly to
`fourIntervalCircleMeasure 0`. -/
theorem tendsto_fourIntervalCircleMeasure {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    let P_n : ℕ → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      fun n ↦ fourIntervalCircleMeasure ((-1 : ℝ) ^ n * (ε / ((n : ℝ) + 1)))
    have hP_n : ∀ n, IsProbabilityMeasure (P_n n) := fun n ↦
      isProbabilityMeasure_fourIntervalCircleMeasure (by linarith [abs_neg_one_pow_mul_div_lt hε n])
    have _ : IsProbabilityMeasure (fourIntervalCircleMeasure 0) :=
      isProbabilityMeasure_fourIntervalCircleMeasure (by norm_num)
    Tendsto (fun n ↦ (P_n n).toProbabilityMeasure) atTop
      (𝓝 (fourIntervalCircleMeasure 0).toProbabilityMeasure) := by
  intro P_n hP_n _
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  have hlim_δ : Tendsto (fun n : ℕ ↦ (-1 : ℝ) ^ n * (ε / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun n : ℕ ↦ ‖(-1 : ℝ) ^ n * (ε / ((n : ℝ) + 1))‖) =
        fun n : ℕ ↦ ε / ((n : ℝ) + 1) := by
      ext n; rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (div_pos hε.1 (by positivity))]
    rw [hnorm]
    exact (tendsto_const_nhds (x := ε)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simp only [Measure.coe_toProbabilityMeasure]
  have h_lhs : (fun n : ℕ ↦ ∫ x, f x ∂(P_n n)) = fun n : ℕ ↦
      ((((1 / 2 + (-1 : ℝ) ^ n * (ε / ((n : ℝ) + 1))) / (Real.pi / 2) *
          ∫ θ in Set.Ioc (Real.pi / 2) Real.pi, f (circlePt θ)) +
        (1 / 4 - (-1 : ℝ) ^ n * (ε / ((n : ℝ) + 1))) / (Real.pi / 4) *
          ∫ θ in Set.Ioc 0 (Real.pi / 4), f (circlePt θ)) +
        (1 / 8 : ℝ) / (Real.pi / 4) *
          ∫ θ in Set.Ico (Real.pi / 4) (Real.pi / 2), f (circlePt θ)) +
        (1 / 8 : ℝ) / (Real.pi / 4) *
          ∫ θ in Set.Ico (-3 * Real.pi / 4) (-Real.pi / 2), f (circlePt θ) :=
    funext fun n ↦ integral_fourIntervalCircleMeasure f
      (by linarith [abs_neg_one_pow_mul_div_lt hε n])
  rw [h_lhs, integral_fourIntervalCircleMeasure f (by norm_num)]
  exact (((((tendsto_const_nhds.add hlim_δ).div_const _).mul_const _).add
    (((tendsto_const_nhds.sub hlim_δ).div_const _).mul_const _)).add
    tendsto_const_nhds).add tendsto_const_nhds

/-- **Disproof of the literal fixed-`ε` weak-convergence statement in Example 4 (`arxiv.tex:580`)**:
with a fixed `ε ∈ (0, 1 / 4)` independent of `n`, the alternating sequence
`P_n n := fourIntervalCircleMeasure ((-1 : ℝ) ^ n * ε)` oscillates and does not converge weakly to
`fourIntervalCircleMeasure 0`. Replacing fixed `ε` by `ε / (n + 1)` restores weak convergence
(`tendsto_fourIntervalCircleMeasure`) while preserving the Hausdorff non-convergence of Example 4.
-/
theorem not_tendsto_fourIntervalCircleMeasure_fixed_eps
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 4)) :
    let P_n : ℕ → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      fun n ↦ fourIntervalCircleMeasure ((-1 : ℝ) ^ n * ε)
    have hP_n : ∀ n, IsProbabilityMeasure (P_n n) := fun n ↦
      isProbabilityMeasure_fourIntervalCircleMeasure (by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hε.1]; exact hε.2.le)
    have _ : IsProbabilityMeasure (fourIntervalCircleMeasure 0) :=
      isProbabilityMeasure_fourIntervalCircleMeasure (by norm_num)
    ¬ Tendsto (fun n ↦ (P_n n).toProbabilityMeasure) atTop
      (𝓝 (fourIntervalCircleMeasure 0).toProbabilityMeasure) := by
  intro P_n hP_n _ htend; have hpi := Real.pi_pos
  have := compactSpace_unitSphere' Euc2
  let f : BoundedContinuousFunction (Sph Euc2) ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x ↦ max 0 (-(x : Euc2) 0) * max 0 ((x : Euc2) 1),
        (continuous_const.max (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).neg)).mul
          (continuous_const.max ((PiLp.continuous_apply 2 _ 1).comp continuous_subtype_val))⟩
  have hf_val : ∀ θ : ℝ, f (circlePt θ) = max 0 (-Real.cos θ) * max 0 (Real.sin θ) := fun _ ↦ rfl
  have hf_nn : ∀ θ : ℝ, 0 ≤ f (circlePt θ) := fun θ ↦
    mul_nonneg (le_max_left _ _) (le_max_left _ _)
  have hzero1 : ∫ θ in Set.Ioc 0 (Real.pi / 4), f (circlePt θ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
      rw [hf_val]
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [max_eq_left (by linarith), zero_mul]
  have hzero2 : ∫ θ in Set.Ico (Real.pi / 4) (Real.pi / 2), f (circlePt θ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
      rw [hf_val]
      have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
      rw [max_eq_left (by linarith), zero_mul]
  have hzero3 : ∫ θ in Set.Ico (-3 * Real.pi / 4) (-Real.pi / 2), f (circlePt θ) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun θ hθ ↦ by
      rw [hf_val]
      have hs : Real.sin θ < 0 := by
        have := Real.sin_pos_of_pos_of_lt_pi (show 0 < -θ by linarith [hθ.2])
          (show -θ < Real.pi by linarith [hθ.1])
        rw [Real.sin_neg] at this; linarith
      rw [max_eq_left hs.le, mul_zero]
  let I : ℝ := ∫ θ in Set.Ioc (Real.pi / 2) Real.pi, f (circlePt θ)
  have hI_pos : 0 < I := by
    have hsub : Set.Ioc (2 * Real.pi / 3) (5 * Real.pi / 6) ⊆ Set.Ioc (Real.pi / 2) Real.pi :=
      fun _ hθ ↦ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hcont : Continuous fun θ : ℝ ↦ f (circlePt θ) := f.continuous.comp continuous_circlePt
    have h1 : (∫ _ in Set.Ioc (2 * Real.pi / 3) (5 * Real.pi / 6), (1 / 4 : ℝ)) ≤
        ∫ θ in Set.Ioc (2 * Real.pi / 3) (5 * Real.pi / 6), f (circlePt θ) := by
      refine setIntegral_mono_on
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        hcont.integrableOn_Ioc measurableSet_Ioc fun θ hθ ↦ ?_
      rw [hf_val]
      have hcos : 1 / 2 ≤ -Real.cos θ := by
        have hle := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ Real.pi - θ by linarith [hθ.2])
          (show Real.pi / 3 ≤ Real.pi by linarith)
          (show Real.pi - θ ≤ Real.pi / 3 by linarith [hθ.1])
        rw [Real.cos_pi_sub, Real.cos_pi_div_three] at hle; exact hle
      have hsin : 1 / 2 ≤ Real.sin θ := by
        have hle := Real.sin_le_sin_of_le_of_le_pi_div_two
          (show -(Real.pi / 2) ≤ Real.pi / 6 by linarith)
          (show Real.pi - θ ≤ Real.pi / 2 by linarith [hθ.1])
          (show Real.pi / 6 ≤ Real.pi - θ by linarith [hθ.2])
        rw [Real.sin_pi_sub, Real.sin_pi_div_six] at hle; exact hle
      have h1' : (1 / 2 : ℝ) ≤ max 0 (-Real.cos θ) := le_max_of_le_right hcos
      have h2' : (1 / 2 : ℝ) ≤ max 0 (Real.sin θ) := le_max_of_le_right hsin
      nlinarith
    have h2 : (∫ θ in Set.Ioc (2 * Real.pi / 3) (5 * Real.pi / 6), f (circlePt θ)) ≤ I :=
      setIntegral_mono_set hcont.integrableOn_Ioc (Eventually.of_forall hf_nn)
        (Eventually.of_forall hsub)
    have hconst : (∫ _ in Set.Ioc (2 * Real.pi / 3) (5 * Real.pi / 6), (1 / 4 : ℝ)) =
        Real.pi / 24 := by
      rw [setIntegral_const, Measure.real_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by linarith), smul_eq_mul]; ring
    linarith
  have hlim := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 htend) f
  simp only [Measure.coe_toProbabilityMeasure] at hlim
  have hstep : 0 < ε / (Real.pi / 2) * I := mul_pos (div_pos hε.1 (by linarith)) hI_pos
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / (Real.pi / 2) * I) hstep
  have hdist := hN N le_rfl
  rw [Real.dist_eq, integral_fourIntervalCircleMeasure f (by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hε.1]; exact hε.2.le),
    integral_fourIntervalCircleMeasure f (by norm_num),
    hzero1, hzero2, hzero3] at hdist
  have hsimp :
      (((1 / 2 + (-1 : ℝ) ^ N * ε) / (Real.pi / 2) * I +
          (1 / 4 - (-1 : ℝ) ^ N * ε) / (Real.pi / 4) * 0 +
        1 / 8 / (Real.pi / 4) * 0 + 1 / 8 / (Real.pi / 4) * 0) -
      ((1 / 2 + 0) / (Real.pi / 2) * I + (1 / 4 - 0) / (Real.pi / 4) * 0 +
        1 / 8 / (Real.pi / 4) * 0 + 1 / 8 / (Real.pi / 4) * 0)) =
      (-1 : ℝ) ^ N * (ε / (Real.pi / 2) * I) := by ring
  rw [hsimp, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hstep] at hdist
  exact lt_irrefl _ hdist

/-- Non-vacuity witness for `not_tendsto_fourIntervalCircleMeasure_fixed_eps` and
`not_tendsto_hausdorffDist_angularHalfspaceRegion_fourIntervalCircleMeasure`. -/
theorem exampleFour_fixed_eps_nonvacuous :
    (1 / 32 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 16) ∧ (1 / 32 : ℝ) ∈ Set.Ioo (0 : ℝ) (1 / 4) := by
  constructor <;> norm_num

private lemma abs_fourIntervalCircleMeasure_sub_zero_le {δ : ℝ} (hδ : |δ| < 1 / 16)
    (u : Sph Euc2) :
    |(fourIntervalCircleMeasure δ).real (Metric.closedHemisphere (u : Euc2)) -
      (fourIntervalCircleMeasure 0).real (Metric.closedHemisphere (u : Euc2))| ≤ 2 * |δ| := by
  have hpi := Real.pi_pos
  obtain ⟨φ, hφ, rfl⟩ := exists_angle_Ioc_eq_circlePt u
  rw [fourIntervalCircleMeasure_real_closedHemisphere (by linarith) hφ,
    fourIntervalCircleMeasure_real_closedHemisphere (ε := 0) (by norm_num) hφ]
  let A := max 0 (min Real.pi (φ + Real.pi / 2) - max (Real.pi / 2) (φ - Real.pi / 2)) +
    max 0 (min Real.pi (φ + 2 * Real.pi) - max (Real.pi / 2) (φ + 3 * Real.pi / 2))
  let B := max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2))
  have hA_bounds : 0 ≤ A ∧ A ≤ Real.pi / 2 := by
    refine ⟨add_nonneg (le_max_left _ _) (le_max_left _ _), ?_⟩
    by_cases hφ_pos : 0 ≤ φ
    · have hb : max 0 (min Real.pi (φ + 2 * Real.pi) -
          max (Real.pi / 2) (φ + 3 * Real.pi / 2)) = 0 := max_eq_left (sub_nonpos.2
        ((min_le_left _ _).trans
          (by linarith [le_max_right (Real.pi / 2) (φ + 3 * Real.pi / 2)])))
      have ha : max 0 (min Real.pi (φ + Real.pi / 2) -
          max (Real.pi / 2) (φ - Real.pi / 2)) ≤ Real.pi / 2 := max_le (by linarith)
        (by linarith [min_le_left Real.pi (φ + Real.pi / 2),
          le_max_left (Real.pi / 2) (φ - Real.pi / 2)])
      dsimp [A]; linarith
    · push Not at hφ_pos
      have ha : max 0 (min Real.pi (φ + Real.pi / 2) -
          max (Real.pi / 2) (φ - Real.pi / 2)) = 0 := max_eq_left (sub_nonpos.2
        ((min_le_right _ _).trans (by linarith [le_max_left (Real.pi / 2) (φ - Real.pi / 2)])))
      have hb : max 0 (min Real.pi (φ + 2 * Real.pi) -
          max (Real.pi / 2) (φ + 3 * Real.pi / 2)) ≤ Real.pi / 2 := max_le (by linarith)
        (by linarith [min_le_left Real.pi (φ + 2 * Real.pi),
          le_max_left (Real.pi / 2) (φ + 3 * Real.pi / 2)])
      dsimp [A]; linarith
  have hB_bounds : 0 ≤ B ∧ B ≤ Real.pi / 4 :=
    ⟨le_max_left _ _, max_le (by linarith) (by
      linarith [min_le_left (Real.pi / 4) (φ + Real.pi / 2),
        le_max_left (0 : ℝ) (φ - Real.pi / 2)])⟩
  have halg : (1 / 8 + (1 / 2 + δ) / (Real.pi / 2) * A + (1 / 4 - δ) / (Real.pi / 4) * B) -
      (1 / 8 + (1 / 2 + 0) / (Real.pi / 2) * A + (1 / 4 - 0) / (Real.pi / 4) * B) =
      δ * (A / (Real.pi / 2) - B / (Real.pi / 4)) := by field_simp [hpi.ne']; ring
  rw [halg, abs_mul]
  have hdiff_AB : |A / (Real.pi / 2) - B / (Real.pi / 4)| ≤ 2 := by
    have hA_div := (div_le_one (by linarith [hpi])).2 hA_bounds.2
    have hB_div := (div_le_one (by linarith [hpi])).2 hB_bounds.2
    have hA_nn : 0 ≤ A / (Real.pi / 2) := by positivity
    have hB_nn : 0 ≤ B / (Real.pi / 4) := by positivity
    rw [abs_le]; constructor <;> linarith
  exact (mul_le_mul_of_nonneg_left hdiff_AB (abs_nonneg _)).trans_eq (by ring)

private lemma abs_angularHalfspaceDepth_fourIntervalCircleMeasure_sub_zero_le
    {δ : ℝ} (hδ : |δ| < 1 / 16) (x : Sph Euc2) :
    |angularHalfspaceDepth (fourIntervalCircleMeasure δ) x -
      angularHalfspaceDepth (fourIntervalCircleMeasure 0) x| ≤ 2 * |δ| := by
  let ι := {u : Sph Euc2 // x ∈ Metric.closedHemisphere (u : Euc2)}
  have : Nonempty ι := ⟨⟨x, Metric.mem_closedHemisphere.2 real_inner_self_nonneg⟩⟩
  have hbdd : ∀ ε : ℝ, BddBelow (Set.range fun u : ι ↦
      (fourIntervalCircleMeasure ε).real (Metric.closedHemisphere (u.1 : Euc2))) :=
    fun _ ↦ ⟨0, Set.forall_mem_range.2 fun _ ↦ measureReal_nonneg⟩
  rw [angularHalfspaceDepth_def, angularHalfspaceDepth_def, abs_le]
  refine ⟨?_, ?_⟩
  · have : (⨅ u : ι, (fourIntervalCircleMeasure 0).real (Metric.closedHemisphere (u.1 : Euc2))) -
        2 * |δ| ≤
        ⨅ u : ι, (fourIntervalCircleMeasure δ).real (Metric.closedHemisphere (u.1 : Euc2)) :=
      le_ciInf fun u ↦ by
        linarith [ciInf_le (hbdd 0) u,
          (abs_le.1 (abs_fourIntervalCircleMeasure_sub_zero_le hδ u.1)).1]
    linarith
  · have : (⨅ u : ι, (fourIntervalCircleMeasure δ).real (Metric.closedHemisphere (u.1 : Euc2))) -
        2 * |δ| ≤
        ⨅ u : ι, (fourIntervalCircleMeasure 0).real (Metric.closedHemisphere (u.1 : Euc2)) :=
      le_ciInf fun u ↦ by
        linarith [ciInf_le (hbdd δ) u,
          (abs_le.1 (abs_fourIntervalCircleMeasure_sub_zero_le hδ u.1)).2]
    linarith

private lemma mem_angularHalfspaceRegion_fourInterval_odd {δ : ℝ}
    (hδ : δ ∈ Set.Ioo (-1 / 16 : ℝ) 0) :
    circlePt (Real.pi / 4) ∈ angularHalfspaceRegion (fourIntervalCircleMeasure δ) (3 / 8) := by
  have hpi := Real.pi_pos
  have hδ_le : |δ| ≤ 1 / 4 := by rw [abs_le]; constructor <;> linarith [hδ.1, hδ.2]
  have hw1 : 0 ≤ (1 / 2 + δ) / (Real.pi / 2) := div_nonneg (by linarith [hδ.1]) (by linarith)
  have hw2 : 0 ≤ (1 / 4 - δ) / (Real.pi / 4) := div_nonneg (by linarith [hδ.2]) (by linarith)
  have := isProbabilityMeasure_fourIntervalCircleMeasure hδ_le
  rw [mem_angularHalfspaceRegion, le_angularHalfspaceDepth_iff]
  intro u hu; obtain ⟨φ, hφ, rfl⟩ := exists_angle_Ioc_eq_circlePt u
  rw [Metric.mem_closedHemisphere, inner_circlePt] at hu
  have hφ_bounds : -Real.pi / 4 ≤ φ ∧ φ ≤ 3 * Real.pi / 4 := by
    rcases inner_circlePt_nonneg_angle_cases ⟨by linarith, by linarith⟩ hφ hu with h | h | h
    · exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · linarith [hφ.1]
    · linarith [hφ.2]
  rw [fourIntervalCircleMeasure_real_closedHemisphere hδ_le hφ]
  have ha_nn : 0 ≤ (1 / 2 + δ) / (Real.pi / 2) *
      (max 0 (min Real.pi (φ + Real.pi / 2) - max (Real.pi / 2) (φ - Real.pi / 2)) +
       max 0 (min Real.pi (φ + 2 * Real.pi) - max (Real.pi / 2) (φ + 3 * Real.pi / 2))) :=
    mul_nonneg hw1 (add_nonneg (le_max_left _ _) (le_max_left _ _))
  by_cases hφ_le : φ ≤ Real.pi / 2
  · have hc : Real.pi / 4 ≤
        max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2)) := by
      have hmin : min (Real.pi / 4) (φ + Real.pi / 2) = Real.pi / 4 :=
        min_eq_left (by linarith [hφ_bounds.1])
      have hmax : max 0 (φ - Real.pi / 2) = 0 := max_eq_left (by linarith)
      rw [hmin, hmax, sub_zero]; exact le_max_of_le_right le_rfl
    have hmul := mul_le_mul_of_nonneg_left hc hw2
    have hq : (1 / 4 - δ) / (Real.pi / 4) * (Real.pi / 4) = 1 / 4 - δ := by field_simp [hpi.ne']
    linarith [hδ.2]
  · push Not at hφ_le
    have ha : Real.pi / 2 ≤
        max 0 (min Real.pi (φ + Real.pi / 2) - max (Real.pi / 2) (φ - Real.pi / 2)) := by
      have hmin : min Real.pi (φ + Real.pi / 2) = Real.pi := min_eq_left (by linarith)
      have hmax : max (Real.pi / 2) (φ - Real.pi / 2) = Real.pi / 2 :=
        max_eq_left (by linarith [hφ_bounds.2])
      rw [hmin, hmax]; exact le_max_of_le_right (by linarith)
    have hmul := mul_le_mul_of_nonneg_left ha hw1
    have hb_nn : 0 ≤ (1 / 2 + δ) / (Real.pi / 2) *
        max 0 (min Real.pi (φ + 2 * Real.pi) - max (Real.pi / 2) (φ + 3 * Real.pi / 2)) :=
      mul_nonneg hw1 (le_max_left _ _)
    have hc_nn : 0 ≤ (1 / 4 - δ) / (Real.pi / 4) *
        max 0 (min (Real.pi / 4) (φ + Real.pi / 2) - max 0 (φ - Real.pi / 2)) :=
      mul_nonneg hw2 (le_max_left _ _)
    have hq : (1 / 2 + δ) / (Real.pi / 2) * (Real.pi / 2) = 1 / 2 + δ := by field_simp [hpi.ne']
    linarith [hδ.1]

private lemma dist_le_hausdorffDist_fourInterval_even {δ : ℝ} (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    dist (circlePt (Real.pi / 4)) (circlePt (Real.pi / 2)) ≤
      Metric.hausdorffDist (angularHalfspaceRegion (fourIntervalCircleMeasure δ) (3 / 8))
        (angularHalfspaceRegion (fourIntervalCircleMeasure 0) (3 / 8)) := by
  have hpi := Real.pi_pos
  have := isProbabilityMeasure_fourIntervalCircleMeasure (ε := 0) (by norm_num)
  have := isProbabilityMeasure_fourIntervalCircleMeasure (ε := δ)
    (by rw [abs_of_pos hδ.1]; linarith [hδ.2])
  have hx_mem : circlePt (Real.pi / 4) ∈
      angularHalfspaceRegion (fourIntervalCircleMeasure 0) (3 / 8) :=
    angularHalfspaceRegion_fourIntervalCircleMeasure_zero_three_eighths ▸
      ⟨Real.pi / 4, ⟨le_rfl, by linarith⟩, rfl⟩
  have hcomp_even : IsCompact (angularHalfspaceRegion (fourIntervalCircleMeasure δ) (3 / 8)) := by
    have := compactSpace_unitSphere' Euc2
    exact ((satisfiesSphericalUSC_iff.1 (angularHalfspaceDepth_satisfiesSphericalUSC (E := Euc2))
      _).isClosed_preimage (3 / 8)).isCompact
  have hcomp_P : IsCompact (angularHalfspaceRegion (fourIntervalCircleMeasure 0) (3 / 8)) := by
    rw [angularHalfspaceRegion_fourIntervalCircleMeasure_zero_three_eighths]
    exact isCompact_Icc.image continuous_circlePt
  have hne_even : (angularHalfspaceRegion (fourIntervalCircleMeasure δ) (3 / 8)).Nonempty := by
    refine ⟨circlePt (5 * Real.pi / 8), ?_⟩
    rw [mem_angularHalfspaceRegion]
    have hdepth_P := angularHalfspaceDepth_fourIntervalCircleMeasure_zero (θ := 5 * Real.pi / 8)
      ⟨by linarith, by linarith⟩
    simp only [show ¬ 5 * Real.pi / 8 ≤ 0 by linarith,
      show ¬ 5 * Real.pi / 8 ≤ Real.pi / 4 by linarith,
      show ¬ 5 * Real.pi / 8 ≤ Real.pi / 2 by linarith,
      show 5 * Real.pi / 8 ≤ 3 * Real.pi / 4 by linarith, ↓reduceIte, sub_self, abs_zero,
      zero_div, sub_zero] at hdepth_P
    have hdiff := abs_angularHalfspaceDepth_fourIntervalCircleMeasure_sub_zero_le
      (by rw [abs_of_pos hδ.1]; exact hδ.2) (circlePt (5 * Real.pi / 8))
    rw [hdepth_P, abs_of_pos hδ.1] at hdiff; linarith [(abs_le.1 hdiff).1, hδ.2]
  have : Nonempty (angularHalfspaceRegion (fourIntervalCircleMeasure δ) (3 / 8)) :=
    hne_even.to_subtype
  have hfin : Metric.hausdorffEDist
      (angularHalfspaceRegion (fourIntervalCircleMeasure δ) (3 / 8))
      (angularHalfspaceRegion (fourIntervalCircleMeasure 0) (3 / 8)) ≠ ∞ :=
    Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hne_even ⟨circlePt (Real.pi / 4), hx_mem⟩
      hcomp_even.isBounded hcomp_P.isBounded
  rw [Metric.hausdorffDist_comm]
  refine le_trans ?_
    (Metric.infDist_le_hausdorffDist_of_mem hx_mem (by rwa [Metric.hausdorffEDist_comm]))
  rw [Metric.infDist_eq_iInf]; refine le_ciInf fun ⟨y, hy⟩ ↦ ?_
  obtain ⟨θ, hθ, rfl⟩ := exists_angle_Ioc_eq_circlePt y
  have hθ_gt : Real.pi / 2 < θ := by
    by_contra hle; push Not at hle
    rw [mem_angularHalfspaceRegion] at hy
    by_cases hθ0 : θ ≤ 0
    · have hdepth0 := angularHalfspaceDepth_fourIntervalCircleMeasure_zero hθ
      simp only [hθ0, ↓reduceIte] at hdepth0
      have hdiff := abs_angularHalfspaceDepth_fourIntervalCircleMeasure_sub_zero_le
        (by rw [abs_of_pos hδ.1]; exact hδ.2) (circlePt θ)
      rw [hdepth0, abs_of_pos hδ.1] at hdiff; linarith [(abs_le.1 hdiff).2, hδ.2]
    · push Not at hθ0
      have hδ_le : |δ| ≤ 1 / 4 := by rw [abs_of_pos hδ.1]; linarith [hδ.2]
      have hw2 : 0 ≤ (1 / 4 - δ) / (Real.pi / 4) := div_nonneg (by linarith [hδ.2]) (by linarith)
      have hmem : circlePt θ ∈ Metric.closedHemisphere (circlePt (θ - Real.pi / 2) : Euc2) := by
        rw [Metric.mem_closedHemisphere, inner_circlePt,
          show θ - (θ - Real.pi / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two]
      have hval : (fourIntervalCircleMeasure δ).real
          (Metric.closedHemisphere (circlePt (θ - Real.pi / 2) : Euc2)) ≤ 3 / 8 - δ := by
        rw [fourIntervalCircleMeasure_real_closedHemisphere hδ_le ⟨by linarith, by linarith⟩]
        have ha : min Real.pi (θ - Real.pi / 2 + Real.pi / 2) -
            max (Real.pi / 2) (θ - Real.pi / 2 - Real.pi / 2) ≤ 0 := by
          linarith [min_le_right Real.pi (θ - Real.pi / 2 + Real.pi / 2),
            le_max_left (Real.pi / 2) (θ - Real.pi / 2 - Real.pi / 2)]
        have hb : min Real.pi (θ - Real.pi / 2 + 2 * Real.pi) -
            max (Real.pi / 2) (θ - Real.pi / 2 + 3 * Real.pi / 2) ≤ 0 := by
          linarith [min_le_left Real.pi (θ - Real.pi / 2 + 2 * Real.pi),
            le_max_right (Real.pi / 2) (θ - Real.pi / 2 + 3 * Real.pi / 2)]
        have hc : max 0 (min (Real.pi / 4) (θ - Real.pi / 2 + Real.pi / 2) -
            max 0 (θ - Real.pi / 2 - Real.pi / 2)) ≤ Real.pi / 4 := max_le (by linarith) (by
          linarith [min_le_left (Real.pi / 4) (θ - Real.pi / 2 + Real.pi / 2),
            le_max_left (0 : ℝ) (θ - Real.pi / 2 - Real.pi / 2)])
        rw [max_eq_left ha, max_eq_left hb]
        have hmul := mul_le_mul_of_nonneg_left hc hw2
        have hq : (1 / 4 - δ) / (Real.pi / 4) * (Real.pi / 4) = 1 / 4 - δ := by
          field_simp [hpi.ne']
        linarith
      linarith [(angularHalfspaceDepth_le_measureReal_closedHemisphere _ hmem).trans hval, hδ.1]
  have hdist_sq : ∀ α : ℝ,
      dist (circlePt (Real.pi / 4)) (circlePt α) ^ 2 = 2 - 2 * Real.cos (α - Real.pi / 4) := by
    intro α; rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two,
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    simp only [coe_circlePt_zero, coe_circlePt_one, Real.dist_eq, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq (Real.pi / 4); have h2 := Real.cos_sq_add_sin_sq α
    rw [Real.cos_sub]
    linarith [show (Real.cos (Real.pi / 4) - Real.cos α) ^ 2 +
        (Real.sin (Real.pi / 4) - Real.sin α) ^ 2 =
        (Real.cos (Real.pi / 4) ^ 2 + Real.sin (Real.pi / 4) ^ 2) +
        (Real.cos α ^ 2 + Real.sin α ^ 2) -
        2 * (Real.cos α * Real.cos (Real.pi / 4) + Real.sin α * Real.sin (Real.pi / 4)) by ring]
  have hcos_le : Real.cos (θ - Real.pi / 4) ≤ Real.cos (Real.pi / 2 - Real.pi / 4) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [hθ.2]) (by linarith)
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).1 (by rw [hdist_sq, hdist_sq]; linarith)

/-- **Example 4 (non-convergence of central regions at `α = 3 / 8`)**:
for `P_n n := fourIntervalCircleMeasure ((-1 : ℝ) ^ n * (ε / (n + 1)))` (`0 < ε < 1 / 16`),
`P_n n → P` weakly and `sup_x |ahD(x; P_n) - ahD(x; P)| → 0`, yet
`angularHalfspaceRegion (P_n n) (3 / 8)` contains `circlePt (π / 4)` for odd `n` while staying at
Hausdorff distance `≥ dist (circlePt (π / 4)) (circlePt (π / 2)) > 0` from
`angularHalfspaceRegion P (3 / 8)` for even `n`, so
`hausdorffDist (angularHalfspaceRegion (P_n n) (3 / 8)) (angularHalfspaceRegion P (3 / 8))`
does not converge to `0`. -/
theorem not_tendsto_hausdorffDist_angularHalfspaceRegion_fourIntervalCircleMeasure
    {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) (1 / 16)) :
    let P := fourIntervalCircleMeasure 0
    let P_n : ℕ → Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
      fun n ↦ fourIntervalCircleMeasure ((-1 : ℝ) ^ n * (ε / ((n : ℝ) + 1)))
    have hP_n : ∀ n, IsProbabilityMeasure (P_n n) := fun n ↦
      isProbabilityMeasure_fourIntervalCircleMeasure (by linarith [abs_neg_one_pow_mul_div_lt hε n])
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_fourIntervalCircleMeasure (by norm_num)
    Tendsto (fun n ↦ (P_n n).toProbabilityMeasure) atTop (𝓝 P.toProbabilityMeasure) ∧
    Tendsto (fun n ↦ ⨆ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      |ProbabilityTheory.angularHalfspaceDepth (P_n n) x -
        ProbabilityTheory.angularHalfspaceDepth P x|) atTop (𝓝 0) ∧
    (∀ k : ℕ, circlePt (Real.pi / 4) ∈
      ProbabilityTheory.angularHalfspaceRegion (P_n (2 * k + 1)) (3 / 8)) ∧
    (∀ k : ℕ, dist (circlePt (Real.pi / 4)) (circlePt (Real.pi / 2)) ≤
      Metric.hausdorffDist (ProbabilityTheory.angularHalfspaceRegion (P_n (2 * k)) (3 / 8))
        (ProbabilityTheory.angularHalfspaceRegion P (3 / 8))) ∧
    ¬ Tendsto (fun n ↦
      Metric.hausdorffDist (ProbabilityTheory.angularHalfspaceRegion (P_n n) (3 / 8))
        (ProbabilityTheory.angularHalfspaceRegion P (3 / 8))) atTop (𝓝 0) := by
  intro P P_n hP_n _; have hpi := Real.pi_pos
  have := nonempty_unitSphere' Euc2
  have hunif : Tendsto (fun n ↦ ⨆ x : Sph Euc2,
      |angularHalfspaceDepth (P_n n) x - angularHalfspaceDepth P x|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Real.iSup_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ ciSup_le fun x ↦
        abs_angularHalfspaceDepth_fourIntervalCircleMeasure_sub_zero_le
          (abs_neg_one_pow_mul_div_lt hε n) x) ?_
    have hlim : Tendsto (fun n : ℕ ↦ 2 * (ε / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := ε)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul 2
    refine hlim.congr fun n ↦ ?_
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (div_pos hε.1 (by positivity))]
  have hodd : ∀ k : ℕ, circlePt (Real.pi / 4) ∈ angularHalfspaceRegion (P_n (2 * k + 1)) (3 / 8) :=
    fun k ↦ by
      refine mem_angularHalfspaceRegion_fourInterval_odd ⟨?_, ?_⟩
      · linarith [(abs_lt.1 (abs_neg_one_pow_mul_div_lt hε (2 * k + 1))).1]
      · rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
        have : 0 < ε / (((2 * k + 1 : ℕ) : ℝ) + 1) := div_pos hε.1 (by positivity); linarith
  have heven : ∀ k : ℕ, dist (circlePt (Real.pi / 4)) (circlePt (Real.pi / 2)) ≤
      Metric.hausdorffDist (angularHalfspaceRegion (P_n (2 * k)) (3 / 8))
        (angularHalfspaceRegion P (3 / 8)) := fun k ↦ by
    refine dist_le_hausdorffDist_fourInterval_even ⟨?_, ?_⟩
    · rw [pow_mul, neg_one_sq, one_pow, one_mul]; exact div_pos hε.1 (by positivity)
    · exact (abs_lt.1 (abs_neg_one_pow_mul_div_lt hε (2 * k))).2
  refine ⟨tendsto_fourIntervalCircleMeasure hε, hunif, hodd, heven, fun ht ↦ ?_⟩
  have hpos : 0 < dist (circlePt (Real.pi / 4)) (circlePt (Real.pi / 2)) := by
    rw [dist_pos]; intro heq
    have hc := congrArg (fun x : Sph Euc2 ↦ (x : Euc2) 0) heq
    simp only [coe_circlePt_zero, Real.cos_pi_div_two] at hc
    linarith [Real.cos_pos_of_mem_Ioo (⟨by linarith, by linarith⟩ : Real.pi / 4 ∈ Set.Ioo _ _)]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht
    (dist (circlePt (Real.pi / 4)) (circlePt (Real.pi / 2))) hpos
  have hd := hN (2 * N) (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg] at hd
  linarith [heven N]

end FourIntervalExample

end Papers.arxiv_2402_08285
