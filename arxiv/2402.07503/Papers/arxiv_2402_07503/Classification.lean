module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Barski, Rafał Łochowski, "Affine
   term structure models driven by independent L\'evy processes", arXiv:2402.07503,
   https://arxiv.org/abs/2402.07503. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2402_07503.MomentCore
public import Papers.arxiv_2402_07503.PrelimSDE

import PaperLib.Probability.BrownianMotion.BesselProcess
import PaperLib.Probability.FunctionalLimit.BrownianGluing
import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2402_07503.LowDimensions
import TauCeti.Probability.BrownianMotion.Filtered
import TauCeti.Probability.BrownianMotion.Martingale

/-!
# Classification of Generating Equations with Independent Coordinates

This module formalizes Section 3.1 of Michał Barski and Rafał Łochowski,
*Affine term structure models driven by independent Lévy processes* (`arXiv:2402.07503v1`),
under standard Lean axioms plus the two allowlisted affine-process pillars imported via
`PrelimSDE`:

1. **Independent-coordinate Lévy triplet decomposition (`independent_coords_triplet_decomp`)**
   and coordinate-sum Laplace exponent (`multivariateLevyLaplace_of_independent_coords`).
2. **Proposition 3.5 (`G_zero_eq_zero_of_infinite_variation`)**: `G 0 = 0` under infinite-variation
   independent coordinates.
3. **Theorem 3.1, Corollary 3.2, and Proposition 3.3**: `thm3_1_independent_coords_iff`,
   `thm3_1_zero_profile_counterexample`, `cor3_2_branchMeasure_decomp`, `canonicalCov`,
   `canonicalLevyMeasure`, `canonicalF`, `canonicalG`, `prop3_3_canonical_representation`, and
   `prop3_3_canonical_map_eq`.

## Source correspondence & errata

Corresponds to `CIR_independent_new12022024.tex`
(`arXiv:2402.07503v1`, lines `528–886`). See `README.md#formalization-notes` regarding
Theorem 3.1 nontriviality (`thm3_1_zero_profile_counterexample`).
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open ProbabilityTheory (CBIParams IsLevyMeasure IsLevyTripletProcess IsMartingaleProblemSolution
  LevyTriplet alphaStableLevyMeasure atsTestDomain cbiGenerator continuous_levyKhintchineExponent
  discountedBondProcess isLevyMeasure_zero isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure
  levyKhintchineExponent levyKhintchineExponent_add levyKhintchineExponent_gaussian
  levyKhintchineExponent_mapLinear levyKhintchineExponent_zero levyKhintchineSemigroup
  levyKhintchineSemigroup_eq_of_charFun levyTriplet_eq_of_levyKhintchineExponent_eq)
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2402_07503

/-! ### 1. Independent-Coordinate Characteristic Triplet Decomposition -/

private def projAxis {d : ℕ} (i : Fin d) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v := EuclideanSpace.single i (v i)
  map_add' _ _ := by ext j; by_cases h : j = i <;> simp [h]
  map_smul' _ _ := by ext j; by_cases h : j = i <;> simp [h]

private lemma foldl_add_hom {d : ℕ} {M : Type*} [AddCommMonoid M] (φ : LevyTriplet d → M)
    (h0 : φ (LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero) = 0)
    (hadd : ∀ τ₁ τ₂, φ (τ₁.add τ₂) = φ τ₁ + φ τ₂) :
    ∀ (n : ℕ) (f : Fin n → LevyTriplet d), φ (Fin.foldl n (fun acc i ↦ acc.add (f i))
      (LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero)) = ∑ i : Fin n, φ (f i)
  | 0, _ => by simp [h0]
  | n + 1, f => by
    rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, hadd, foldl_add_hom φ h0 hadd n _]

private lemma projAxis_mapLinear_exponent {d : ℕ} (τ : LevyTriplet d) (i : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) : levyKhintchineExponent (τ.mapLinear (projAxis i)) u =
      levyKhintchineExponent τ (EuclideanSpace.single i (u i)) := by
  rw [levyKhintchineExponent_mapLinear]; congr 1; ext j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, projAxis,
    LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_apply]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  by_cases hij : i = j <;> simp [hij, Ne.symm]

private lemma projAxis_mapLinear_cov {d : ℕ} (τ : LevyTriplet d) (i r s : Fin d) :
    (τ.mapLinear (projAxis i)).cov r s = if r = i ∧ s = i then τ.cov i i else 0 := by
  rw [LevyTriplet.mapLinear_cov]; simp only [Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, projAxis, LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_apply]
  by_cases hri : r = i <;> by_cases hsi : s = i <;> simp [hri, hsi]

private lemma projAxis_mapLinear_levyMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (i : Fin d) : ((ν.map (projAxis i)).restrict {(0 : EuclideanSpace ℝ (Fin d))}ᶜ) =
      ((ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)).map
        (EuclideanSpace.single i) := by
  ext s hs
  have hL : Measurable (projAxis i) := (projAxis i).continuous_of_finiteDimensional.measurable
  have hpi : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) :=
    (PiLp.continuous_apply 2 _ i).measurable
  rw [Measure.restrict_apply hs, Measure.map_apply hL (hs.inter (MeasurableSet.singleton 0).compl),
    Measure.map_apply (measurable_single i) hs, Measure.restrict_apply (measurable_single i hs),
    Measure.map_apply hpi ((measurable_single i hs).inter (MeasurableSet.singleton 0).compl)]
  congr 1; ext y; simp only [mem_preimage, mem_inter_iff, mem_compl_iff, mem_singleton_iff,
    projAxis, LinearMap.coe_mk, AddHom.coe_mk, PiLp.single_eq_zero_iff]

private lemma isLevyMeasure_coord_and_largeJumps {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν) (i : Fin d) :
    let νi := (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
    IsLevyMeasure νi ∧ IntegrableOn (fun v : ℝ ↦ ‖v‖) {v | 1 < ‖v‖} νi := by
  intro νi
  have hνi_eq : νi = projectedJumpMeasure ν (EuclideanSpace.single i 1) := by
    rw [projectedJumpMeasure_def]; dsimp [νi]
    congr 2; ext y; simp [EuclideanSpace.inner_single_left]
  refine ⟨hνi_eq ▸ isLevyMeasure_projectedJumpMeasure hν (EuclideanSpace.single i 1), ?_⟩
  have hpi : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) :=
    (PiLp.continuous_apply 2 _ i).measurable
  have hm : MeasurableSet {v : ℝ | 1 < ‖v‖} := measurableSet_lt measurable_const measurable_norm
  have hm' : MeasurableSet {y : EuclideanSpace ℝ (Fin d) | 1 < ‖y‖} :=
    measurableSet_lt measurable_const measurable_norm
  refine IntegrableOn.mono_measure ?_ Measure.restrict_le_self
  rw [← integrable_indicator_iff hm, integrable_map_measure
    (measurable_norm.indicator hm).aestronglyMeasurable hpi.aemeasurable]
  refine ((integrable_indicator_iff hm').mpr hmom).mono'
    ((measurable_norm.indicator hm).comp hpi).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_def]
  rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) (y i))]
  dsimp only [Set.indicator]; split_ifs with h1 h2 h2
  · exact PiLp.norm_apply_le y i
  · exact absurd (lt_of_lt_of_le h1 (PiLp.norm_apply_le y i)) h2
  · exact norm_nonneg _
  · exact le_rfl

/-- **Independent-coordinate characteristic triplet decomposition (Sato p. 67):**
if `Z` is a `d`-dimensional càdlàg Lévy martingale with characteristic triplet `(Q, ν)` and
mutually independent coordinates `Z 1 ω i`, then `Q` is diagonal with nonnegative diagonal entries,
`ν = ∑ i, (νCoord i).map (EuclideanSpace.single i)`, and each coordinate jump measure `νCoord i` is
a Lévy measure with finite first moment on `{v | 1 < ‖v‖}`. -/
theorem independent_coords_triplet_decomp {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin d ↦ fun ω ↦ Z 1 ω i) P₀) :
    let νCoord : Fin d → Measure ℝ :=
      fun i ↦ (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
    ((∀ i j : Fin d, i ≠ j → Q i j = 0) ∧ (∀ i : Fin d, 0 ≤ Q i i)) ∧
      ν = ∑ i : Fin d, (νCoord i).map (EuclideanSpace.single i) ∧
      ∀ i : Fin d, IsLevyMeasure (νCoord i) ∧
        IntegrableOn (fun v : ℝ ↦ ‖v‖) {v | 1 < ‖v‖} (νCoord i) := by
  intro νCoord; obtain ⟨τ, hτQ, hτν, hproc⟩ := hZ.exists_triplet
  have _ : IsProbabilityMeasure P₀ := hZ.isProbabilityMeasure
  let σ : LevyTriplet d := Fin.foldl d (fun acc i ↦ acc.add (τ.mapLinear (projAxis i)))
    (LevyTriplet.gaussian 0 0 Matrix.PosSemidef.zero)
  have hZ1_meas : Measurable (Z 1) := ((hZ.stronglyAdapted 1).mono (ℱ.le 1)).measurable
  have hexp_eq : ∀ u : EuclideanSpace ℝ (Fin d),
      Complex.exp (levyKhintchineExponent σ u) = Complex.exp (levyKhintchineExponent τ u) :=
    fun u ↦ by
      have hσ_exp : levyKhintchineExponent σ u =
          ∑ i : Fin d, levyKhintchineExponent τ (EuclideanSpace.single i (u i)) := by
        rw [show σ = Fin.foldl d (fun acc i ↦ acc.add (τ.mapLinear (projAxis i))) _ from rfl,
          foldl_add_hom (fun t : LevyTriplet d ↦ levyKhintchineExponent t u)
            (by simp [levyKhintchineExponent_gaussian])
            (fun t₁ t₂ ↦ levyKhintchineExponent_add t₁ t₂ u) d _]
        exact Finset.sum_congr rfl fun i _ ↦ projAxis_mapLinear_exponent τ i u
      have hchar_i : ∀ i : Fin d,
          Complex.exp (levyKhintchineExponent τ (EuclideanSpace.single i (u i))) =
            ∫ ω, Complex.exp (((Z 1 ω i * u i : ℝ) : ℂ) * Complex.I) ∂P₀ := fun i ↦ by
        have hc := hproc.charFun_map 1 (EuclideanSpace.single i (u i))
        simp only [NNReal.coe_one, Complex.ofReal_one, one_mul] at hc
        rw [← hc, charFun_apply, integral_map hZ1_meas.aemeasurable (by fun_prop)]
        exact integral_congr_ae (ae_of_all _ fun ω ↦ by
          simp [EuclideanSpace.inner_single_right, mul_comm])
      have hchar_u : Complex.exp (levyKhintchineExponent τ u) =
          ∫ ω, ∏ i : Fin d, Complex.exp (((Z 1 ω i * u i : ℝ) : ℂ) * Complex.I) ∂P₀ := by
        have hc := hproc.charFun_map 1 u
        simp only [NNReal.coe_one, Complex.ofReal_one, one_mul] at hc
        rw [← hc, charFun_apply, integral_map hZ1_meas.aemeasurable (by fun_prop)]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
        have hsum : ⟪Z 1 ω, u⟫ = ∑ i : Fin d, Z 1 ω i * u i := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
            simp [RCLike.inner_apply, mul_comm]
        dsimp only; rw [hsum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      rw [hσ_exp, Complex.exp_sum, hchar_u]; simp_rw [hchar_i]
      exact (hIndep.integral_fun_prod_comp (f := fun i (r : ℝ) ↦
          Complex.exp (((r * u i : ℝ) : ℂ) * Complex.I))
        (fun i ↦ ((PiLp.continuous_apply 2 _ i).measurable.comp hZ1_meas).aemeasurable)
        (fun _ ↦ by fun_prop)).symm
  have hlexp_eq : levyKhintchineExponent σ = levyKhintchineExponent τ := by
    ext u
    let g : ℝ → ℂ := fun t ↦ levyKhintchineExponent σ (t • u) - levyKhintchineExponent τ (t • u)
    let h : ℝ → ℝ := fun t ↦ (g t / (2 * Real.pi * Complex.I)).re
    have hh_cont : Continuous h := Complex.continuous_re.comp
      ((((continuous_levyKhintchineExponent σ).comp (continuous_id.smul continuous_const)).sub
        ((continuous_levyKhintchineExponent τ).comp
          (continuous_id.smul continuous_const))).div_const _)
    have hh_int : ∀ t : ℝ, ∃ n : ℤ, h t = (n : ℝ) ∧ g t = (n : ℂ) * (2 * Real.pi * Complex.I) :=
      fun t ↦ by
        obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp_eq (t • u))
        have hg_eq : g t = (n : ℂ) * (2 * Real.pi * Complex.I) := by dsimp [g]; rw [hn]; ring
        have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
          (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
        exact ⟨n, by dsimp [h]; rw [hg_eq, mul_div_cancel_right₀ _ hpiI, Complex.intCast_re], hg_eq⟩
    have hh0 : h 0 = 0 := by dsimp [h, g]; simp [levyKhintchineExponent_zero]
    have hh1 : h 1 = 0 := by
      by_contra hne; let y : ℝ := if 0 < h 1 then 1 / 2 else -1 / 2
      have hy : y ∈ uIcc (h 0) (h 1) := by
        obtain ⟨n₁, hn₁, _⟩ := hh_int 1
        have h1_abs : (1 : ℝ) ≤ |h 1| := by
          rw [hn₁, ← Int.cast_abs]
          exact_mod_cast Int.one_le_abs fun h0 ↦ hne (by simpa [h0] using hn₁)
        dsimp [y]; split_ifs with hpos
        · exact mem_uIcc.mpr (Or.inl ⟨by linarith [hh0], by linarith [abs_of_pos hpos]⟩)
        · have := abs_of_nonpos (not_lt.mp hpos)
          exact mem_uIcc.mpr (Or.inr ⟨by linarith, by linarith [hh0]⟩)
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc hh_cont.continuousOn hy
      obtain ⟨n, hn, _⟩ := hh_int s
      have hn_abs : |(n : ℝ)| = 1 / 2 := by rw [← hn, hs]; dsimp [y]; split_ifs <;> norm_num
      rcases eq_or_ne n 0 with rfl | hn0
      · norm_num at hn_abs
      · exact absurd (hn_abs ▸ (by exact_mod_cast Int.one_le_abs hn0 : (1 : ℝ) ≤ |(n : ℝ)|))
          (by norm_num)
    obtain ⟨n, hn_re, hn_g⟩ := hh_int 1; have hn0 : n = 0 := by exact_mod_cast hn_re.symm.trans hh1
    simpa [g, one_smul] using sub_eq_zero.mp (by rw [hn_g, hn0, Int.cast_zero, zero_mul] : g 1 = 0)
  have hστ : σ = τ := levyTriplet_eq_of_levyKhintchineExponent_eq hlexp_eq
  refine ⟨⟨fun i j hij ↦ ?_, fun _ ↦ hZ.posSemidef_Q.diag_nonneg⟩, ?_,
    fun i ↦ isLevyMeasure_coord_and_largeJumps hZ.isLevyMeasure_ν hZ.integrableOn_largeJumps i⟩
  · rw [← hτQ, ← congr_arg LevyTriplet.cov hστ, foldl_add_hom (fun t : LevyTriplet d ↦ t.cov)
      (LevyTriplet.gaussian_cov 0 0 Matrix.PosSemidef.zero) LevyTriplet.add_cov d _,
      Matrix.sum_apply]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [projAxis_mapLinear_cov]; split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hij
      · rfl
  · rw [← hτν, ← congr_arg LevyTriplet.levyMeasure hστ,
      foldl_add_hom (fun t : LevyTriplet d ↦ t.levyMeasure)
        (LevyTriplet.gaussian_levyMeasure 0 0 Matrix.PosSemidef.zero)
        LevyTriplet.add_levyMeasure d _]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [LevyTriplet.mapLinear_levyMeasure, hτν]; exact projAxis_mapLinear_levyMeasure ν i

/-- A coordinate Lévy measure `ν` with finite large-jump first moment on `{v | 1 < ‖v‖}` and
no negative jumps (`ν (Iio 0) = 0`) is a positive martingale jump measure. -/
theorem isPosMartingaleJumpMeasure_coord {ν : Measure ℝ} (hlevy : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun v : ℝ ↦ ‖v‖) {v | 1 < ‖v‖} ν) (hno : ν (Iio 0) = 0) :
    IsPosMartingaleJumpMeasure ν := by
  have hIic : ν (Iic 0) = 0 := by
    rw [← Iio_union_right, measure_union (disjoint_singleton_right.mpr (lt_irrefl 0))
      (MeasurableSet.singleton 0), hno, hlevy.measure_singleton_zero, add_zero]
  refine isPosMartingaleJumpMeasure_iff_spectrallyPositive_integrableOn_Ioi_one.mpr
    ⟨ProbabilityTheory.isSpectrallyPositiveLevyMeasure_iff_Ioi.mpr ⟨hIic,
      (setLIntegral_le_lintegral _ _).trans_lt ((lintegral_congr fun v ↦ by
        dsimp only; rw [Real.norm_eq_abs, sq_abs,
          Real.eNorm_eq_ofReal (le_min zero_le_one (sq_nonneg v))]).trans_lt
        hlevy.integrable_min_one_norm_sq.hasFiniteIntegral)⟩, ?_⟩
  have h1 : IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioi 1) ν :=
    hmom.mono_set fun v (hv : v ∈ Ioi (1 : ℝ)) ↦ by
      change 1 < ‖v‖
      rwa [Real.norm_of_nonneg (zero_le_one.trans (mem_Ioi.mp hv).le)]
  exact h1.congr_fun (fun v (hv : v ∈ Ioi (1 : ℝ)) ↦ by
    dsimp only; exact Real.norm_of_nonneg (zero_le_one.trans (mem_Ioi.mp hv).le)) measurableSet_Ioi

private lemma jumpLaplaceExponent_eq_integral {ρ : Measure ℝ} (hρ : IsPosMartingaleJumpMeasure ρ)
    (a : ℝ) : jumpLaplaceExponent ρ a = ∫ v : ℝ, (Real.exp (-a * v) - 1 + a * v) ∂ρ := by
  rw [jumpLaplaceExponent_def]
  conv_rhs => rw [← setIntegral_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
  by_cases hInt : IntegrableOn (fun v : ℝ ↦ Real.exp (-a * v) - 1 + a * v) (Ioi 0) ρ
  · rw [setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2) measurableSet_Ioi
      (by rw [IntegrableOn, Measure.restrict_eq_zero.mpr hρ.1]; exact integrable_zero_measure) hInt]
    simp [Measure.restrict_eq_zero.mpr hρ.1]
  · exact (integral_undef hInt).trans (integral_undef
      fun h ↦ hInt (IntegrableOn.mono_set h subset_union_right)).symm

private lemma integrable_finsetSum_measure {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]; exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finsetSum_measure {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    ∫ x, f x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, f x ∂(μ i) := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, integral_add_measure
      (hf a (Finset.mem_insert_self a s)) (integrable_finsetSum_measure s μ fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma measure_finsetSum_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) : (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical induction s using Finset.induction_on with
  | empty => simp | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma projectedJumpMeasure_finsetSum {d : ℕ} {ι : Type*} (s : Finset ι)
    (ν : ι → Measure (EuclideanSpace ℝ (Fin d))) (g : EuclideanSpace ℝ (Fin d)) :
    projectedJumpMeasure (∑ i ∈ s, ν i) g = ∑ i ∈ s, projectedJumpMeasure (ν i) g := by
  classical induction s using Finset.induction_on with
  | empty => simp [projectedJumpMeasure_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, projectedJumpMeasure_add, ih]

/-- Diagonal-covariance quadratic form identity: if `Q` is diagonal (`i ≠ j → Q i j = 0`), then
`⟪Q v, v⟫ = ∑ i, Q i i * (v i) ^ 2`. -/
theorem diag_quad_eq {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ}
    (hQ_diag : ∀ i j : Fin d, i ≠ j → Q i j = 0) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec v), v⟫ = ∑ i : Fin d, Q i i * (v i) ^ 2 := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h0 : ((EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec v)) i = ∑ j : Fin d, Q i j * v j := by
    change (Q.mulVec v.ofLp) i = _; simp [Matrix.mulVec, dotProduct]
  rw [RCLike.inner_apply, conj_trivial, h0, Finset.sum_eq_single i]
  · ring
  · intro j _ hji; rw [hQ_diag i j (Ne.symm hji), zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- **Coordinate-sum Laplace exponent identity (`\eqref{Laplace Zi}`):**
when `Q` is diagonal and `ν = ∑ i, (νCoord i).map (EuclideanSpace.single i)` with each
`νCoord i` a positive martingale jump measure, for every `b ≥ 0` and `g ≥ 0`,
`multivariateLevyLaplace Q ν (b • g) = ∑ i, levyMartingaleLaplaceExponent (Q i i) (νCoord i)
(b * g i)`. -/
theorem multivariateLevyLaplace_of_independent_coords {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {νCoord : Fin d → Measure ℝ} (hQ_diag : ∀ i j : Fin d, i ≠ j → Q i j = 0)
    (hν_sum : ν = ∑ i : Fin d, (νCoord i).map (EuclideanSpace.single i))
    (hν_pm : ∀ i : Fin d, IsPosMartingaleJumpMeasure (νCoord i))
    {b : ℝ} (hb : 0 ≤ b) {g : EuclideanSpace ℝ (Fin d)} (hg : ∀ i : Fin d, 0 ≤ g i) :
    multivariateLevyLaplace Q ν (b • g) =
      ∑ i : Fin d, levyMartingaleLaplaceExponent (Q i i) (νCoord i) (b * g i) := by
  rw [multivariateLevyLaplace_def, multivariateJumpLaplace_def]
  have hquad : ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (b • g).ofLp), b • g⟫ =
      ∑ i : Fin d, Q i i * (b * g i) ^ 2 := by
    simpa [PiLp.smul_apply, smul_eq_mul] using diag_quad_eq hQ_diag (b • g)
  have hint : ∀ i : Fin d,
      Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-⟪b • g, y⟫) - 1 + ⟪b • g, y⟫)
        ((νCoord i).map (EuclideanSpace.single i)) := fun i ↦ by
    have hker : Integrable (fun v : ℝ ↦ Real.exp (-(b * g i) * v) - 1 + (b * g i) * v)
        (νCoord i) := by
      rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
      have h0 : IntegrableOn (fun v : ℝ ↦ Real.exp (-(b * g i) * v) - 1 + (b * g i) * v)
          (Iic 0) (νCoord i) := by
        change Integrable _ _; rw [Measure.restrict_eq_zero.mpr (hν_pm i).1]
        exact integrable_zero_measure
      exact h0.union (integrableOn_jumpLaplaceKernel (hν_pm i) (mul_nonneg hb (hg i)))
    exact (integrable_map_measure (by fun_prop) (measurable_single i).aemeasurable).mpr
      (hker.congr (ae_of_all _ fun v ↦ by simp [EuclideanSpace.inner_single_right]; ring_nf))
  have hjump : ∫ y : EuclideanSpace ℝ (Fin d), (Real.exp (-⟪b • g, y⟫) - 1 + ⟪b • g, y⟫) ∂ν =
      ∑ i : Fin d, jumpLaplaceExponent (νCoord i) (b * g i) := by
    rw [hν_sum, integral_finsetSum_measure Finset.univ _ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_map (measurable_single i).aemeasurable (by fun_prop),
      jumpLaplaceExponent_eq_integral (hν_pm i) (b * g i)]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by
      simp [EuclideanSpace.inner_single_right]; ring_nf)
  rw [hquad, hjump, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [levyMartingaleLaplaceExponent_def]; ring

/-- Nonnegativity of projected jumps for an independent-coordinate Lévy measure whose coordinate
jump measures are supported on `[0, ∞)` and a nonnegative projection direction `g`. -/
theorem projectedJumpMeasure_Iio_zero_of_independent_coords {d : ℕ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {νCoord : Fin d → Measure ℝ}
    (hν_sum : ν = ∑ i : Fin d, (νCoord i).map (EuclideanSpace.single i))
    (hno : ∀ i : Fin d, νCoord i (Iio 0) = 0)
    {g : EuclideanSpace ℝ (Fin d)} (hg : ∀ i : Fin d, 0 ≤ g i) :
    projectedJumpMeasure ν g (Iio 0) = 0 := by
  rw [hν_sum, projectedJumpMeasure_finsetSum, measure_finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [projectedJumpMeasure_map_single_eq, Measure.restrict_apply measurableSet_Iio]
  refine le_antisymm ((measure_mono inter_subset_left).trans_eq (le_antisymm ?_ bot_le)) bot_le
  rw [Measure.map_apply (measurable_const_mul (g i)) measurableSet_Iio]
  refine (measure_mono fun v (hv : v ∈ (fun w : ℝ ↦ g i * w) ⁻¹' Iio 0) ↦ ?_).trans_eq (hno i)
  by_contra h0; exact (mul_nonneg (hg i) (not_lt.mp h0)).not_gt hv

/-! ### 2. Proposition 3.5: Vanishing of `G(0)` under Infinite Variation -/

private lemma integrable_norm_of_scaled_proj_nonneg_int {νi : Measure ℝ}
    (hνi_levy : IsLevyMeasure νi) {c : ℝ} (hc : c ≠ 0)
    (hneg : ((νi.map (fun v : ℝ ↦ c * v)).restrict ({0}ᶜ)) (Iio 0) = 0)
    (hint : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0)
      ((νi.map (fun v : ℝ ↦ c * v)).restrict ({0}ᶜ))) : Integrable (fun v : ℝ ↦ ‖v‖) νi := by
  have hint' : IntegrableOn id (Ioi 0) (νi.map (fun v : ℝ ↦ c * v)) := by
    change IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (νi.map (fun v : ℝ ↦ c * v))
    rwa [IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left fun v (hv : v ∈ Ioi (0 : ℝ)) ↦ ne_of_gt hv] at hint
  have hm := ((integrable_indicator_iff measurableSet_Ioi).mpr hint')
  rw [integrable_map_measure (measurable_id.indicator measurableSet_Ioi).aestronglyMeasurable
    (measurable_const_mul c).aemeasurable] at hm
  rw [Measure.restrict_apply measurableSet_Iio, Measure.map_apply (measurable_const_mul c)
    (measurableSet_Iio.inter (MeasurableSet.singleton 0).compl)] at hneg
  rcases lt_or_gt_of_ne hc with hc_neg | hc_pos
  · have hνi_pos : νi (Ioi 0) = 0 := by
      rwa [show (fun v : ℝ ↦ c * v) ⁻¹' (Iio 0 ∩ ({0}ᶜ : Set ℝ)) = Ioi 0 from by
        ext v; simp only [mem_preimage, mem_inter_iff, mem_Iio, mem_compl_iff, mem_singleton_iff,
          mem_Ioi]
        exact ⟨fun hv ↦ pos_of_mul_neg_right hv.1 hc_neg.le,
          fun hv ↦ ⟨mul_neg_of_neg_of_pos hc_neg hv, mul_ne_zero hc_neg.ne hv.ne'⟩⟩] at hneg
    have hνi_Ici : νi (Ici 0) = 0 := by
      rw [show Ici (0 : ℝ) = {0} ∪ Ioi 0 from by ext x; simp [le_iff_eq_or_lt, eq_comm],
        measure_union (disjoint_singleton_left.mpr (lt_irrefl 0)) measurableSet_Ioi,
        hνi_levy.measure_singleton_zero, hνi_pos, add_zero]
    rw [show ((Ioi (0 : ℝ)).indicator id ∘ (fun v ↦ c * v)) =
        fun v ↦ c * (Iio (0 : ℝ)).indicator (fun w : ℝ ↦ w) v from by
      ext v; dsimp [Function.comp_def, Set.indicator]; split_ifs with h1 h2 h2
      · rfl
      · exact absurd (mul_nonpos_of_nonpos_of_nonneg hc_neg.le (not_lt.mp h2)) h1.not_ge
      · exact absurd (mul_pos_of_neg_of_neg hc_neg h2) (not_lt.mp h1).not_gt
      · simp] at hm
    have hIio : IntegrableOn (fun v : ℝ ↦ ‖v‖) (Iio 0) νi :=
      ((integrable_indicator_iff measurableSet_Iio).mp (by
        simpa [← mul_assoc, inv_mul_cancel₀ hc_neg.ne] using hm.const_mul c⁻¹)).neg.congr_fun
        (fun v (hv : v < 0) ↦ by simp [Real.norm_of_nonpos hv.le]) measurableSet_Iio
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iio 0 ∪ Ici 0 from Iio_union_Ici.symm]
    exact hIio.union (by rw [IntegrableOn, Measure.restrict_eq_zero.mpr hνi_Ici]; simp)
  · have hνi_neg : νi (Iio 0) = 0 := by
      rwa [show (fun v : ℝ ↦ c * v) ⁻¹' (Iio 0 ∩ ({0}ᶜ : Set ℝ)) = Iio 0 from by
        ext v; simp only [mem_preimage, mem_inter_iff, mem_Iio, mem_compl_iff, mem_singleton_iff]
        exact ⟨fun hv ↦ neg_of_mul_neg_right hv.1 hc_pos.le,
          fun hv ↦ ⟨mul_neg_of_pos_of_neg hc_pos hv, mul_ne_zero hc_pos.ne' hv.ne⟩⟩] at hneg
    have hνi_Iic : νi (Iic 0) = 0 := by
      rw [← Iio_union_right, measure_union (disjoint_singleton_right.mpr (lt_irrefl 0))
        (MeasurableSet.singleton 0), hνi_neg, hνi_levy.measure_singleton_zero, add_zero]
    rw [show ((Ioi (0 : ℝ)).indicator id ∘ (fun v ↦ c * v)) =
        fun v ↦ c * (Ioi (0 : ℝ)).indicator (fun w : ℝ ↦ w) v from by
      ext v; dsimp [Function.comp_def, Set.indicator]; split_ifs with h1 h2 h2
      · rfl
      · exact absurd (pos_of_mul_pos_right h1 hc_pos.le) h2
      · exact absurd (mul_pos hc_pos h2) h1
      · simp] at hm
    have hIoi : IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioi 0) νi :=
      ((integrable_indicator_iff measurableSet_Ioi).mp (by
        simpa [← mul_assoc, inv_mul_cancel₀ hc_pos.ne'] using hm.const_mul c⁻¹)).congr_fun
        (fun v (hv : 0 < v) ↦ by simp [Real.norm_of_nonneg hv.le]) measurableSet_Ioi
    rw [← integrableOn_univ, show (univ : Set ℝ) = Iic 0 ∪ Ioi 0 from Iic_union_Ioi.symm]
    exact IntegrableOn.union
      (by rw [IntegrableOn, Measure.restrict_eq_zero.mpr hνi_Iic]; simp) hIoi

/-- **Proposition 3.5 (`\label{rem o G(0)=0}`):**
if `(G, (Q, ν))` is a generating pair (`IsGeneratingPair Q ν G`), `Z` has independent coordinates,
and every coordinate `i : Fin d` has infinite variation (`0 < Q i i` or
`¬ IntegrableOn (fun v ↦ ‖v‖) (Ioo (-1) 1) (νCoord i)`), then `G 0 = 0`. -/
theorem G_zero_eq_zero_of_infinite_variation {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin d ↦ fun ω ↦ Z 1 ω i) P₀)
    (hPair : IsGeneratingPair Q ν G) (hinfVar : ∀ i : Fin d,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
      0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord) : G 0 = 0 := by
  obtain ⟨⟨hQ_diag, hQ_nn⟩, hν_sum, hν_coord⟩ := independent_coords_triplet_decomp hZ hIndep
  obtain ⟨c, μ, _, _, hdiff, _⟩ := hPair.exists_linear_triplet
  have hquad0 : ∑ j : Fin d, Q j j * (G 0 j) ^ 2 = 0 := by
    have h0 := hdiff le_rfl; rw [mul_zero, diag_quad_eq hQ_diag] at h0; linarith
  have hproj0_neg : projectedJumpMeasure ν (G 0) (Iio 0) = 0 := hPair.no_neg_jumps le_rfl
  have hproj0_int : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0)) :=
    hPair.integrableOn_boundary_jumps
  ext i; rcases hinfVar i with hQ_pos | hnot_int
  · have hle : Q i i * (G 0 i) ^ 2 ≤ ∑ j : Fin d, Q j j * (G 0 j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hQ_nn j) (sq_nonneg _)) (Finset.mem_univ i)
    have hsq0 : (G 0 i) ^ 2 = 0 := le_antisymm
      (le_of_not_gt fun hpos ↦ (mul_pos hQ_pos hpos).not_ge (hle.trans_eq hquad0)) (sq_nonneg _)
    simpa using sq_eq_zero_iff.mp hsq0
  · let νi : Measure ℝ := (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
    have hsum_proj : projectedJumpMeasure ν (G 0) =
        ∑ j : Fin d, (((ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y j).restrict ({0}ᶜ)).map
          (fun v : ℝ ↦ G 0 j * v)).restrict ({0}ᶜ) := by
      conv_lhs => rw [hν_sum]
      rw [projectedJumpMeasure_finsetSum]
      exact Finset.sum_congr rfl fun j _ ↦ projectedJumpMeasure_map_single_eq j _ (G 0)
    have hle_meas : ((νi.map (fun v : ℝ ↦ G 0 i * v)).restrict ({0}ᶜ)) ≤
        projectedJumpMeasure ν (G 0) := Measure.le_iff.mpr fun s _ ↦ by
      rw [hsum_proj, measure_finsetSum_apply]
      exact Finset.single_le_sum (f := fun j ↦ (((ν.map fun y : EuclideanSpace ℝ (Fin d) ↦
          y j).restrict ({0}ᶜ)).map (fun v : ℝ ↦ G 0 j * v)).restrict ({0}ᶜ) s)
        (fun _ _ ↦ zero_le) (Finset.mem_univ i)
    have hneg_i : ((νi.map (fun v : ℝ ↦ G 0 i * v)).restrict ({0}ᶜ)) (Iio 0) = 0 := le_antisymm
      ((Measure.le_iff.mp hle_meas (Iio 0) measurableSet_Iio).trans_eq hproj0_neg) bot_le
    by_contra hGi_ne
    exact hnot_int (integrable_norm_of_scaled_proj_nonneg_int (hν_coord i).1 hGi_ne hneg_i
      (hproj0_int.mono_measure hle_meas)).integrableOn

/-! ### 3. Theorem 3.1, Corollary 3.2, and Proposition 3.3 (Canonical Representation) -/

private lemma eq_zero_of_jumpLaplaceExponent_one_eq_zero {ρ : Measure ℝ}
    (hρ : IsPosMartingaleJumpMeasure ρ) (h1 : jumpLaplaceExponent ρ 1 = 0) : ρ = 0 := by
  refine eq_of_jumpLaplaceExponent_eq hρ isPosMartingaleJumpMeasure_zero fun b hb ↦ ?_
  rw [jumpLaplaceExponent_zero_measure]; refine le_antisymm ?_ (jumpLaplaceExponent_nonneg ρ b)
  rcases le_total b 1 with hb1 | hb1
  · simpa [h1] using (jumpLaplaceExponent_bounds_le hρ one_pos hb.le hb1).2
  · have hbd := (jumpLaplaceExponent_bounds_le hρ hb zero_le_one hb1).1
    rw [one_pow, mul_one, h1] at hbd
    calc jumpLaplaceExponent ρ b = (jumpLaplaceExponent ρ b / b ^ 2) * b ^ 2 := by
          field_simp [hb.ne']
      _ ≤ 0 * b ^ 2 := mul_le_mul_of_nonneg_right hbd (sq_nonneg b)
      _ = 0 := zero_mul _

private lemma eq_of_quad_add_jumpLaplaceExponent_eq {c₁ c₂ : ℝ} {μ₁ μ₂ : Measure ℝ}
    (hμ₁ : IsPosMartingaleJumpMeasure μ₁) (hμ₂ : IsPosMartingaleJumpMeasure μ₂)
    (heq : ∀ b ≥ 0,
      c₁ * b ^ 2 + jumpLaplaceExponent μ₁ b = c₂ * b ^ 2 + jumpLaplaceExponent μ₂ b) :
    c₁ = c₂ ∧ μ₁ = μ₂ := by
  have hlim : ∀ {c : ℝ} {μ : Measure ℝ}, IsPosMartingaleJumpMeasure μ →
      Tendsto (fun b : ℝ ↦ (c * b ^ 2 + jumpLaplaceExponent μ b) / b ^ 2) atTop (𝓝 c) :=
    fun {c μ} hμ ↦ by
      have h0 := (tendsto_jumpLaplaceExponent_div_sq_atTop_of_posMartingale hμ).const_add c
      rw [add_zero] at h0
      exact h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun b hb ↦ by field_simp [hb.ne'])
  have hc : c₁ = c₂ := tendsto_nhds_unique
    ((hlim hμ₁).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun b hb ↦ by rw [heq b hb.le]))
    (hlim hμ₂)
  refine ⟨hc, eq_of_jumpLaplaceExponent_eq hμ₁ hμ₂ fun b hb ↦ ?_⟩
  have h := heq b hb.le; rw [hc] at h; linarith

/-- Existence of a standard `d`-dimensional Brownian motion `(Z)` realized as a multivariate
càdlàg Lévy martingale with identity covariance matrix, zero jump measure, and mutually independent
coordinates `Z 1 · i`. -/
theorem exists_stdBrownian_multivariateLevyMartingale (d : ℕ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P₀ : Measure Ω)
      (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)),
      IsMultivariateLevyMartingale ℱ P₀ 1 0 Z ∧
      ProbabilityTheory.iIndepFun (fun i : Fin d ↦ fun ω ↦ Z 1 ω i) P₀ := by
  have hfib := ProbabilityTheory.isFilteredIndepPreBrownian_piGluedWienerProcess (Fin d)
  let P₀ := ProbabilityTheory.piGluedWienerMeasure (Fin d)
  let W := ProbabilityTheory.piGluedWienerProcess (Fin d)
  obtain ⟨_, hpre, hadp, hindep_inc⟩ := ProbabilityTheory.isFilteredIndepPreBrownian_iff.mp hfib
  let Z : ℝ≥0 → (Fin d → ℕ → C(unitInterval, ℝ)) → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ WithLp.toLp 2 fun i ↦ W i t ω
  have hZ0 : ∀ ω, Z 0 ω = 0 := fun ω ↦ by
    ext i; simp [Z, W, ProbabilityTheory.piGluedWienerProcess_apply,
      ProbabilityTheory.gluedWienerProcess_zero]
  have hZ_meas : ∀ t : ℝ≥0,
      Measurable[Filtration.natural (fun u ω (i : Fin d) ↦ W i u ω) _ t] (Z t) := fun t ↦
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
      (@Measurable.of_eval _ _ _ (Filtration.natural (fun u ω (i : Fin d) ↦ W i u ω) _ t) _ _
        fun i ↦ hadp i t)
  have hindep_filt : ∀ s t : ℝ≥0,
      ProbabilityTheory.Indep (Filtration.natural (fun u ω (i : Fin d) ↦ W i u ω) _ s)
        (MeasurableSpace.comap (fun ω ↦ Z (s + t) ω - Z s ω) inferInstance) P₀ := fun s t ↦
    ProbabilityTheory.indep_of_indep_of_le_right ((hindep_inc (le_self_add : s ≤ s + t)).2.symm)
      (by rw [show (fun ω ↦ Z (s + t) ω - Z s ω) = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
            (fun ω i ↦ W i (s + t) ω - W i s ω) from funext fun ω ↦ by ext i; rfl]
          refine Measurable.comap_le ?_
          exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
            (measurable_iff_comap_le.mpr (le_refl _)))
  let τ : LevyTriplet d := LevyTriplet.gaussian 0 1 Matrix.PosSemidef.one
  have hlaw_inc : ∀ s t : ℝ≥0, ProbabilityTheory.HasLaw (fun ω ↦ Z (s + t) ω - Z s ω)
      (levyKhintchineSemigroup τ t) P₀ := fun s t ↦ by
    have hΔ_meas : Measurable (fun ω ↦ Z (s + t) ω - Z s ω) :=
      ((hZ_meas (s + t)).mono (Filtration.le _ _) le_rfl).sub
        ((hZ_meas s).mono (Filtration.le _ _) le_rfl)
    refine ⟨hΔ_meas.aemeasurable, levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_⟩
    rw [charFun_apply, integral_map hΔ_meas.aemeasurable (by fun_prop)]
    have hcongr : (fun ω ↦ Complex.exp (((⟪Z (s + t) ω - Z s ω, u⟫ : ℝ) : ℂ) * Complex.I)) =
        fun ω ↦ ∏ i : Fin d,
          Complex.exp (((((W i (s + t) ω - W i s ω) * u i : ℝ) : ℂ)) * Complex.I) := by
      ext ω; have hs : ⟪Z (s + t) ω - Z s ω, u⟫ = ∑ i : Fin d, (W i (s + t) ω - W i s ω) * u i := by
        rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
          simp [Z, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [hs, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    rw [hcongr, (hindep_inc (le_self_add : s ≤ s + t)).1.integral_fun_prod_comp
      (f := fun i (r : ℝ) ↦ Complex.exp (((r * u i : ℝ) : ℂ) * Complex.I))
      (fun i ↦ (((hadp i (s + t)).mono (Filtration.le _ _) le_rfl).sub
        ((hadp i s).mono (Filtration.le _ _) le_rfl)).aemeasurable) (fun _ ↦ by fun_prop)]
    have hcoord : ∀ i : Fin d,
        (∫ ω, Complex.exp (((((W i (s + t) ω - W i s ω) * u i : ℝ) : ℂ)) * Complex.I) ∂P₀) =
          Complex.exp (-((t : ℂ) * (u i : ℂ) ^ 2 / 2)) := fun i ↦ by
      have hl := (hpre i).hasLaw_sub_of_le (le_self_add : s ≤ s + t)
      have hsub_meas : Measurable (W i (s + t) - W i s) :=
        ((hadp i (s + t)).mono (Filtration.le _ _) le_rfl).sub
          ((hadp i s).mono (Filtration.le _ _) le_rfl)
      have hc := ProbabilityTheory.charFun_gaussianReal (μ := 0) (v := t) (u i)
      rw [show (s + t - s : ℝ≥0) = t from add_tsub_cancel_left s t] at hl
      rw [← hl.map_eq, charFun_apply, integral_map hsub_meas.aemeasurable (by fun_prop)] at hc
      simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub] at hc; rw [← hc]
      exact integral_congr_ae (ae_of_all _ fun ω ↦ by
        simp [Pi.sub_apply, RCLike.inner_apply, conj_trivial, mul_comm])
    rw [Finset.prod_congr rfl fun i _ ↦ hcoord i, ← Complex.exp_sum]
    dsimp only [τ]; rw [levyKhintchineExponent_gaussian]; congr 1
    simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, zero_sub, mul_neg,
      Matrix.one_mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat, Finset.mul_sum, Finset.sum_neg_distrib]
    exact congr_arg Neg.neg (Finset.sum_congr rfl fun i _ ↦ by ring)
  have hZ_cadlag : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ Z t ω) := fun ω ↦
    have hcont : Continuous (fun t : ℝ≥0 ↦ Z t ω) :=
      (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
        simpa [Z, W, ProbabilityTheory.piGluedWienerProcess_apply] using
          ProbabilityTheory.continuous_gluedWienerProcess (ω i))
    ⟨fun t ↦ hcont.continuousAt.continuousWithinAt,
      fun t ↦ ⟨Z t ω, hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩
  refine ⟨_, _, _, P₀, Z, ⟨⟨τ, LevyTriplet.gaussian_cov _ _ _,
    LevyTriplet.gaussian_levyMeasure _ _ _,
    (ProbabilityTheory.isLevyTripletProcess_iff τ Z P₀).mpr ⟨ae_of_all _ hZ0,
      fun s t ↦ ProbabilityTheory.indep_of_indep_of_le_left (hindep_filt s t)
        (hZ_meas s).comap_le, fun t ↦ by simpa [hZ0] using hlaw_inc 0 t, hlaw_inc⟩⟩,
    by simp [IntegrableOn], fun t ↦ (hZ_meas t).stronglyMeasurable, hindep_filt, hZ_cadlag,
    fun i ↦ (hfib.coord_isFilteredPreBrownianReal i).martingale⟩,
    (ProbabilityTheory.isIndepPreBrownian_piGluedWienerProcess (Fin d)).iIndepFun_eval 1⟩

/-- Sufficient criterion for `IsGeneratingPair Q ν G` from matching the Laplace exponent of a
canonical `P : AgParams` model on `[0, ∞)` and vanishing boundary jumps (`projectedJumpMeasure ν
(G 0) = 0`). -/
theorem isGeneratingPair_of_laplace_agParams {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {G : ℝ → EuclideanSpace ℝ (Fin d)} (P : AgParams) (hQ : Q.PosSemidef) (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hGc : ContinuousOn G (Ici 0))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    (h0 : projectedJumpMeasure ν (G 0) = 0)
    (hlap : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
      multivariateLevyLaplace Q ν (b • G x) = x * ∑ k : Fin P.g, P.η k * b ^ (P.α k)) :
    IsGeneratingPair Q ν G :=
  (isGeneratingPair_iff_laplace_decomp hQ hν hmom hGc hno (by rw [h0]; simp [IntegrableOn])).mpr
    ⟨P.diffCoeff, P.jumpMeasure, P.diffCoeff_nonneg, P.isPosMartingaleJumpMeasure_jumpMeasure,
      fun b hb x hx ↦ by
        rw [hlap hx hb, h0, Measure.restrict_zero, jumpLaplaceExponent_zero_measure, add_zero,
          ← P.jumpLaplace_eq hb]; ring⟩

/-- **Theorem 3.1 (`\label{TwNiez}`):**
for a `d`-dimensional Lévy martingale `Z` with independent, spectrally positive, regularly varying
coordinates satisfying either infinite variation or `G 0 = 0`, together with continuous `F, G` on
`[0, ∞)`, `G ≥ 0`, and nontriviality `∃ i, ∃ x > 0, 0 < G x i`, the SDE generates an affine
short-rate model if and only if `F x = a * x + b` (`b ≥ 0`) on `[0, ∞)` and
`multivariateLevyLaplace Q ν (b • G x) = x * ∑ k : Fin g, η k * b ^ (β k)` with `1 ≤ g ≤ d`,
strictly decreasing `β k ∈ (1, 2]` chosen from `{α i}`, and `η k > 0`. -/
theorem thm3_1_independent_coords_iff.{u} {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {α : Fin d → ℝ}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin d ↦ fun ω ↦ Z 1 ω i) P₀)
    (hno_coord : ∀ i : Fin d,
      ((ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)) (Iio 0) = 0)
    (hass : (∀ i : Fin d,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
      0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord) ∨ G 0 = 0)
    (hrv : ∀ i : Fin d,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
      Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent (Q i i) νCoord) (α i))
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0))
    (hG_nn : ∀ x ≥ 0, ∀ i : Fin d, 0 ≤ G x i) (hG_pos : ∃ i : Fin d, ∃ x > 0, 0 < G x i) :
    GeneratesAffineShortRateSDE.{u} Q ν F G ↔
      (∃ a b : ℝ, 0 ≤ b ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → F x = a * x + b) ∧
      ∃ (g : ℕ) (β η : Fin g → ℝ),
        1 ≤ g ∧ g ≤ d ∧ StrictAnti β ∧ (∀ k, β k ∈ Ioc 1 2) ∧ (∀ k, 0 < η k) ∧
        (∀ k, ∃ i, α i = β k) ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
          multivariateLevyLaplace Q ν (b • G x) = x * ∑ k : Fin g, η k * b ^ (β k) := by
  let νCoord : Fin d → Measure ℝ :=
    fun i ↦ (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
  obtain ⟨⟨hQ_diag, hQ_nn⟩, hν_sum, hν_coord⟩ := independent_coords_triplet_decomp hZ hIndep
  have hν_pm : ∀ i : Fin d, IsPosMartingaleJumpMeasure (νCoord i) := fun i ↦
    isPosMartingaleJumpMeasure_coord (hν_coord i).1 (hν_coord i).2 (hno_coord i)
  have hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0 := fun x hx ↦
    projectedJumpMeasure_Iio_zero_of_independent_coords hν_sum hno_coord (hG_nn x hx)
  constructor
  · intro hgen
    have hcoeff := (generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients.{u}
      hZ.posSemidef_Q hZ.isLevyMeasure_ν hZ.integrableOn_largeJumps hF_cont hG_cont).mp hgen
    have hG0 : G 0 = 0 := hass.elim
      (fun hinf ↦ G_zero_eq_zero_of_infinite_variation hZ hIndep hcoeff.generatingPair hinf) id
    obtain ⟨a, b, hF_eq, hb_ge⟩ := hcoeff.exists_affine_drift
    obtain ⟨c, μ, hc, hμ, hlap⟩ := (isGeneratingPair_iff_laplace_decomp hZ.posSemidef_Q
      hZ.isLevyMeasure_ν hZ.integrableOn_largeJumps hG_cont hno
      hcoeff.generatingPair.integrableOn_boundary_jumps).mp hcoeff.generatingPair
    have heq : ∀ x ≥ 0, ∀ b' ≥ 0,
        ∑ i : Fin d, levyMartingaleLaplaceExponent (Q i i) (νCoord i) (b' * G x i) =
          x * (c * b' ^ 2 + jumpLaplaceExponent μ b') := fun x hx b' hb' ↦ by
      rw [← multivariateLevyLaplace_of_independent_coords hQ_diag hν_sum hν_pm hb' (hG_nn x hx),
        hlap hb' hx, hG0, projectedJumpMeasure_zero_right, Measure.restrict_zero,
        jumpLaplaceExponent_zero_measure]; ring
    obtain ⟨g, β, η, hg, hgd, hβ_anti, hβ_mem, hη_pos, hβ_src, hsum⟩ :=
      exists_pos_power_sum_of_generating_laplace_eq hQ_nn hν_pm hrv
        (fun i ↦ (PiLp.continuous_apply 2 _ i).comp_continuousOn hG_cont)
        (fun i ↦ by simp [hG0]) (fun i x hx ↦ hG_nn x hx i) hG_pos hc hμ heq
    refine ⟨⟨a, b, by simpa [hG0] using hb_ge, hF_eq⟩, g, β, η, hg, hgd, hβ_anti, hβ_mem,
      hη_pos, hβ_src, fun x hx b' hb' ↦ ?_⟩
    rw [multivariateLevyLaplace_of_independent_coords hQ_diag hν_sum hν_pm hb' (hG_nn x hx),
      heq x hx b' hb', hsum b' hb']
  · rintro ⟨⟨a, b, hb_nn, hF_eq⟩, g, β, η, hg, _, hβ_anti, hβ_mem, hη_pos, _, hlap⟩
    have hG0 : G 0 = 0 := by
      have h0 := hlap le_rfl zero_le_one
      rw [zero_mul, one_smul, ← one_smul ℝ (G 0), multivariateLevyLaplace_of_independent_coords
        hQ_diag hν_sum hν_pm zero_le_one (hG_nn 0 le_rfl)] at h0
      ext i; have hle : levyMartingaleLaplaceExponent (Q i i) (νCoord i) (1 * G 0 i) ≤ 0 :=
        (Finset.single_le_sum (f := fun j ↦
            levyMartingaleLaplaceExponent (Q j j) (νCoord j) (1 * G 0 j))
          (fun j _ ↦ levyMartingaleLaplaceExponent_nonneg (hQ_nn j) (νCoord j) _)
          (Finset.mem_univ i)).trans_eq h0
      by_contra hne; have hpos := levyMartingaleLaplaceExponent_pos_of_pos (hQ_nn i)
        (nontrivial_of_isRegularlyVaryingAtZero_levyMartingaleLaplaceExponent
          (hQ_nn i) (hν_pm i) (hrv i)) (lt_of_le_of_ne (hG_nn 0 le_rfl i) (Ne.symm hne))
      rw [one_mul] at hle; linarith
    let P : AgParams := ⟨g, hg, a, b, hb_nn, β, η, hβ_mem, hβ_anti, hη_pos⟩
    exact gen_of_coeff.{u}
      ⟨isGeneratingPair_of_laplace_agParams P hZ.posSemidef_Q hZ.isLevyMeasure_ν
          hZ.integrableOn_largeJumps hG_cont hno (by simp [hG0]) hlap,
        hF_cont, a, b, hF_eq, by simpa [hG0] using hb_nn⟩

/-- Boundary witness for Theorem 3.1 with `G ≡ 0`: a 1D standard Brownian motion with
`F x = a * x + b` (`b ≥ 0`) and `G ≡ 0` satisfies every hypothesis of Theorem 3.1 except
nontriviality `hG_pos`, generates an affine short-rate model, yet admits no `g ≥ 1` strictly
positive power-sum representation. -/
theorem thm3_1_zero_profile_counterexample (a b : ℝ) (hb : 0 ≤ b) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 mΩ) (P₀ : Measure Ω)
      (Q : Matrix (Fin 1) (Fin 1) ℝ) (ν : Measure (EuclideanSpace ℝ (Fin 1)))
      (Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)) (F : ℝ → ℝ)
      (G : ℝ → EuclideanSpace ℝ (Fin 1)) (α : Fin 1 → ℝ),
      IsMultivariateLevyMartingale ℱ P₀ Q ν Z ∧
      ProbabilityTheory.iIndepFun (fun i : Fin 1 ↦ fun ω ↦ Z 1 ω i) P₀ ∧
      (∀ i : Fin 1,
        let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin 1) ↦ y i).restrict ({0}ᶜ)
        νCoord (Iio 0) = 0 ∧
        (0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord) ∧
        Asymptotics.IsRegularlyVaryingAtZero
          (levyMartingaleLaplaceExponent (Q i i) νCoord) (α i)) ∧
      ContinuousOn F (Ici 0) ∧ ContinuousOn G (Ici 0) ∧
      (∀ x ≥ 0, ∀ i : Fin 1, 0 ≤ G x i) ∧ G 0 = 0 ∧
      (∀ x ≥ 0, G x = 0) ∧ (∀ x ≥ 0, F x = a * x + b) ∧
      GeneratesAffineShortRateSDE.{0} Q ν F G ∧
      ¬ ∃ (g : ℕ) (β η : Fin g → ℝ), 1 ≤ g ∧ (∀ k, 0 < η k) ∧
        ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b' : ℝ⦄, 0 ≤ b' →
          multivariateLevyLaplace Q ν (b' • G x) = x * ∑ k : Fin g, η k * b' ^ (β k) := by
  obtain ⟨Ω, mΩ, ℱ, P₀, Z, hZ, hIndep⟩ := exists_stdBrownian_multivariateLevyMartingale 1
  let F : ℝ → ℝ := fun x ↦ a * x + b; let G : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  have hG_eq : G = fun x ↦ (0 * Real.sqrt x) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext x i; simp [G]
  refine ⟨Ω, mΩ, ℱ, P₀, 1, 0, Z, F, G, fun _ ↦ 2, hZ, hIndep, fun i ↦ ?_, by fun_prop,
    continuousOn_const, fun _ _ _ ↦ le_rfl, rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_⟩
  · simp only [Measure.map_zero, Measure.restrict_zero, FunLike.coe_zero, Pi.zero_apply,
      Matrix.one_apply_eq, zero_lt_one, true_or, true_and]
    exact generating_laplace_eq_zero_profile.1
  · rw [hG_eq]; exact oneDimCIR_generatesAffineShortRateSDE.{0} a b 0 hb
  · rintro ⟨g, β, η, hg, hη, hlap⟩
    exact generating_laplace_eq_zero_profile.2.2 ⟨g, β, η, hg, hη, fun b' hb' ↦ by
      have h1 := hlap zero_le_one hb'; simpa [G, F, multivariateLevyLaplace_def] using h1⟩

/-- **Corollary 3.2 (`\label{cor o postaci mu}`):**
under the independent-coordinate hypotheses of Theorem 3.1, if the SDE generates an affine
short-rate model, then `HasCBILevySDECoefficients Q ν F G` holds with `G 0 = 0`,
`hcoeff.toCBIParams.immMeasure = 0`, and `(hcoeff.toCBIParams.diffCoeff,
hcoeff.toCBIParams.branchMeasure)` decomposes into either `diffCoeff = 0` and a sum of `g`
spectrally positive `β k`-stable Lévy measures (`β k ∈ (1, 2)`), or `β 0 = 2`, `diffCoeff = η 0`,
and a sum of the remaining `g - 1` `β k`-stable Lévy measures. -/
theorem cor3_2_branchMeasure_decomp.{u} {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P₀ : Measure Ω} {Q : Matrix (Fin d) (Fin d) ℝ}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} {Z : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} {α : Fin d → ℝ}
    (hZ : IsMultivariateLevyMartingale ℱ P₀ Q ν Z)
    (hIndep : ProbabilityTheory.iIndepFun (fun i : Fin d ↦ fun ω ↦ Z 1 ω i) P₀)
    (hno_coord : ∀ i : Fin d,
      ((ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)) (Iio 0) = 0)
    (hass : (∀ i : Fin d,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
      0 < Q i i ∨ ¬ IntegrableOn (fun v : ℝ ↦ ‖v‖) (Ioo (-1) 1) νCoord) ∨ G 0 = 0)
    (hrv : ∀ i : Fin d,
      let νCoord := (ν.map fun y : EuclideanSpace ℝ (Fin d) ↦ y i).restrict ({0}ᶜ)
      Asymptotics.IsRegularlyVaryingAtZero (levyMartingaleLaplaceExponent (Q i i) νCoord) (α i))
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0))
    (hG_nn : ∀ x ≥ 0, ∀ i : Fin d, 0 ≤ G x i) (hG_pos : ∃ i : Fin d, ∃ x > 0, 0 < G x i)
    (hgen : GeneratesAffineShortRateSDE.{u} Q ν F G) :
    ∃ hcoeff : HasCBILevySDECoefficients Q ν F G,
      G 0 = 0 ∧ hcoeff.toCBIParams.immMeasure = 0 ∧
      (∃ a b : ℝ, 0 ≤ b ∧ ∀ ⦃x : ℝ⦄, 0 ≤ x → F x = a * x + b) ∧
      ∃ (g : ℕ) (β η : Fin g → ℝ) (hg : 1 ≤ g),
        g ≤ d ∧ StrictAnti β ∧ (∀ k, β k ∈ Ioc 1 2) ∧ (∀ k, 0 < η k) ∧ (∀ k, ∃ i, α i = β k) ∧
        let k₀ : Fin g := ⟨0, hg⟩
        ((hcoeff.toCBIParams.diffCoeff = 0 ∧ (∀ k : Fin g, β k ∈ Ioo 1 2) ∧
          (∀ ⦃b : ℝ⦄, 0 ≤ b →
            jumpLaplaceExponent hcoeff.toCBIParams.branchMeasure b = ∑ k : Fin g, η k * b ^ (β k)) ∧
          hcoeff.toCBIParams.branchMeasure = ∑ k : Fin g,
            alphaStableLevyMeasure (β k) (η k / canonicalStableConst (β k))) ∨
         (β k₀ = 2 ∧ hcoeff.toCBIParams.diffCoeff = η k₀ ∧ (∀ k : Fin g, k ≠ k₀ → β k ∈ Ioo 1 2) ∧
          (∀ ⦃b : ℝ⦄, 0 ≤ b →
            jumpLaplaceExponent hcoeff.toCBIParams.branchMeasure b =
              ∑ k ∈ Finset.univ.erase k₀, η k * b ^ (β k)) ∧
          hcoeff.toCBIParams.branchMeasure = ∑ k ∈ Finset.univ.erase k₀,
            alphaStableLevyMeasure (β k) (η k / canonicalStableConst (β k)))) := by
  have hcoeff := (generatesAffineShortRateSDE_iff_hasCBILevySDECoefficients.{u}
    hZ.posSemidef_Q hZ.isLevyMeasure_ν hZ.integrableOn_largeJumps hF_cont hG_cont).mp hgen
  have hG0 : G 0 = 0 := hass.elim
    (fun hinf ↦ G_zero_eq_zero_of_infinite_variation hZ hIndep hcoeff.generatingPair hinf) id
  have himm0 : hcoeff.toCBIParams.immMeasure = 0 := by
    rw [hcoeff.toCBIParams_immMeasure, hG0, projectedJumpMeasure_zero_right, Measure.restrict_zero]
  obtain ⟨⟨a, b, hb_nn, hF_eq⟩, g, β, η, hg, hgd, hβ_anti, hβ_mem, hη_pos, hβ_src, hlap⟩ :=
    (thm3_1_independent_coords_iff.{u} hZ hIndep hno_coord hass hrv hF_cont hG_cont
      hG_nn hG_pos).mp hgen
  have hsum : ∀ b' ≥ 0,
      hcoeff.toCBIParams.diffCoeff * b' ^ 2 +
        jumpLaplaceExponent hcoeff.toCBIParams.branchMeasure b' =
      ∑ k : Fin g, η k * b' ^ (β k) := fun b' hb' ↦ by
    have hL := hlap zero_le_one hb'
    have hd := hcoeff.toCBIParams_diffCoeff_mul zero_le_one; rw [mul_one] at hd
    rw [one_mul, multivariateLevyLaplace_smul_eq_jumpLaplaceExponent Q hZ.isLevyMeasure_ν
        hZ.integrableOn_largeJumps (hcoeff.generatingPair.no_neg_jumps zero_le_one) hb',
      show (1 / 2 : ℝ) * b' ^ 2 * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G 1)), G 1⟫ =
        b' ^ 2 * ((1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G 1)), G 1⟫)
        by ring, ← hd, ← jumpLaplaceExponent_restrict_Ioi (projectedJumpMeasure ν (G 1)) b',
      hcoeff.toCBIParams_branchMeasure_add zero_le_one, himm0, zero_add,
      ENNReal.ofReal_one, one_smul] at hL; linarith
  have hdecomp := levy_measure_decomposition_of_power_sum
    hcoeff.toCBIParams_isPosMartingaleJumpMeasure_branchMeasure hg hβ_anti hβ_mem hη_pos hsum
  refine ⟨hcoeff, hG0, himm0, ⟨a, b, hb_nn, hF_eq⟩, g, β, η, hg, hgd, hβ_anti, hβ_mem, hη_pos,
    hβ_src, ?_⟩
  rcases hdecomp with ⟨hc0, hk_lt, hJ, hμ⟩ | ⟨hk2, hc_eq, hk_lt, hJ, hμ⟩
  · exact Or.inl ⟨hc0, hk_lt, fun _ hb' ↦ hJ _ hb', hμ⟩
  · exact Or.inr ⟨hk2, hc_eq, hk_lt, fun _ hb' ↦ hJ _ hb', hμ⟩

/-- Canonical diagonal Gaussian covariance matrix for `P : AgParams` (entry `1` at `P.α k = 2` and
`0` elsewhere). -/
def canonicalCov (P : AgParams) : Matrix (Fin P.g) (Fin P.g) ℝ :=
  Matrix.diagonal fun k : Fin P.g ↦ if P.α k = 2 then (1 : ℝ) else 0

theorem canonicalCov_def (P : AgParams) :
    canonicalCov P = Matrix.diagonal fun k : Fin P.g ↦ if P.α k = 2 then (1 : ℝ) else 0 := by rfl

@[simp, grind =]
theorem canonicalCov_apply (P : AgParams) (i j : Fin P.g) :
    canonicalCov P i j = if i = j then (if P.α i = 2 then 1 else 0) else 0 := by
  rw [canonicalCov_def, Matrix.diagonal_apply]

/-- Canonical independent-coordinate Lévy jump measure for `P : AgParams`, placing canonical
spectrally positive `P.α k`-stable jump measures on each coordinate axis with `P.α k < 2`. -/
def canonicalLevyMeasure (P : AgParams) : Measure (EuclideanSpace ℝ (Fin P.g)) :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
    (alphaStableLevyMeasure (P.α k) 1).map (EuclideanSpace.single k)

theorem canonicalLevyMeasure_def (P : AgParams) :
    canonicalLevyMeasure P = ∑ k ∈ Finset.univ.filter (fun k : Fin P.g ↦ P.α k < 2),
      (alphaStableLevyMeasure (P.α k) 1).map (EuclideanSpace.single k) := by rfl

/-- Canonical affine drift `canonicalF P x = P.a * x + P.b`. -/
def canonicalF (P : AgParams) (x : ℝ) : ℝ := P.a * x + P.b

theorem canonicalF_def (P : AgParams) (x : ℝ) : canonicalF P x = P.a * x + P.b := by rfl

@[simp, grind =]
theorem canonicalF_apply (P : AgParams) (x : ℝ) : canonicalF P x = P.a * x + P.b := by
  rw [canonicalF_def]

/-- Canonical diffusion profile `canonicalG P x k = (P.d k) ^ (P.α k)⁻¹ * x ^ (P.α k)⁻¹`
for `P : AgParams`. -/
def canonicalG (P : AgParams) (x : ℝ) : EuclideanSpace ℝ (Fin P.g) :=
  WithLp.toLp 2 fun k ↦ (P.d k) ^ (P.α k)⁻¹ * x ^ (P.α k)⁻¹

theorem canonicalG_def (P : AgParams) (x : ℝ) :
    canonicalG P x = WithLp.toLp 2 fun k ↦ (P.d k) ^ (P.α k)⁻¹ * x ^ (P.α k)⁻¹ := by rfl

@[simp, grind =]
theorem canonicalG_apply (P : AgParams) (x : ℝ) (k : Fin P.g) :
    canonicalG P x k = (P.d k) ^ (P.α k)⁻¹ * x ^ (P.α k)⁻¹ := by rw [canonicalG_def]

@[simp, grind =]
theorem canonicalG_zero (P : AgParams) : canonicalG P 0 = 0 := by
  ext k
  simp [canonicalG_apply, Real.zero_rpow (inv_pos.mpr (zero_lt_one.trans (P.hα_mem k).1)).ne']

private lemma prop3_3_match (P : AgParams)
    {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} (hQ : Q.PosSemidef) (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hFc : ContinuousOn F (Ici 0)) (hGc : ContinuousOn G (Ici 0))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    (hFeq : ∀ ⦃x : ℝ⦄, 0 ≤ x → F x = P.a * x + P.b)
    (hlap : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
      multivariateLevyLaplace Q ν (b • G x) = x * ∑ k : Fin P.g, P.η k * b ^ (P.α k)) :
    HasCBILevySDECoefficients Q ν F G ∧
    (∀ hc : HasCBILevySDECoefficients Q ν F G, hc.toCBIParams = P.toCBIParams) ∧
    (∀ ⦃f : ℝ → ℝ⦄, f ∈ atsTestDomain → ∀ ⦃x : ℝ⦄, 0 ≤ x →
      sdeGenerator Q ν F G f x = cbiGenerator P.toCBIParams f x) := by
  have h0 : projectedJumpMeasure ν (G 0) = 0 := by
    have hlap0 := hlap le_rfl zero_le_one
    rw [one_smul, zero_mul, ← one_smul ℝ (G 0), multivariateLevyLaplace_smul_eq_jumpLaplaceExponent
      Q hν hmom (hno le_rfl) zero_le_one] at hlap0
    have hq_nn : 0 ≤ (1 / 2 : ℝ) * (1 : ℝ) ^ 2 *
        ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G 0)), G 0⟫ :=
      mul_nonneg (by positivity) (by
        simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm] using
          hQ.dotProduct_mulVec_nonneg (G 0).ofLp)
    exact eq_zero_of_jumpLaplaceExponent_one_eq_zero
      (isPosMartingaleJumpMeasure_projectedJumpMeasure hν hmom (hno le_rfl))
      (le_antisymm (by linarith) (jumpLaplaceExponent_nonneg _ 1))
  have hbnd : IntegrableOn (fun v : ℝ ↦ v) (Ioi 0) (projectedJumpMeasure ν (G 0)) := by
    rw [h0]; simp [IntegrableOn]
  have hPair := isGeneratingPair_of_laplace_agParams P hQ hν hmom hGc hno h0 hlap
  have hc : HasCBILevySDECoefficients Q ν F G :=
    ⟨hPair, hFc, P.a, P.b, hFeq, by rw [h0]; simpa using P.hb⟩
  have hdiff_br : ∀ ⦃x : ℝ⦄, 0 ≤ x → P.toCBIParams.diffCoeff * x =
        (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫ ∧
      (projectedJumpMeasure ν (G x)).restrict (Ioi 0) =
        P.toCBIParams.immMeasure + ENNReal.ofReal x • P.toCBIParams.branchMeasure := fun x hx ↦ by
    have hsub := eq_of_quad_add_jumpLaplaceExponent_eq
      (c₁ := (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin d) ℝ).symm (Q.mulVec (G x)), G x⟫)
      (c₂ := P.diffCoeff * x)
      (isPosMartingaleJumpMeasure_restrict_Ioi
        (isPosMartingaleJumpMeasure_projectedJumpMeasure hν hmom (hno hx)))
      (isPosMartingaleJumpMeasure_smul_ofReal P.isPosMartingaleJumpMeasure_jumpMeasure x)
      fun b hb ↦ by
        have hL := hlap hx hb
        rw [multivariateLevyLaplace_smul_eq_jumpLaplaceExponent Q hν hmom (hno hx) hb,
          ← P.jumpLaplace_eq hb] at hL
        rw [jumpLaplaceExponent_restrict_Ioi, jumpLaplaceExponent_smul_ofReal _ hx b]; linarith
    rw [P.toCBIParams_diffCoeff, P.toCBIParams_immMeasure, P.toCBIParams_branchMeasure, zero_add]
    exact ⟨hsub.1.symm, hsub.2⟩
  have hlin_a :
      P.toCBIParams.linDrift + ∫ v in Ioi 1, (v - 1) ∂P.toCBIParams.branchMeasure = P.a := by
    have hm : IntegrableOn (fun y : ℝ ↦ y) (Ioi 1) P.toCBIParams.branchMeasure := by
      rw [P.toCBIParams_branchMeasure]; exact P.integrableOn_Ioi_one_jumpMeasure
    have h1 := P.toCBIParams.branchingMechanism_eq_linearComp hm zero_le_one
    have h2 := (P.branchingMechanism_toCBIParams zero_le_one).trans
      (P.branchingMech_eq_jumpLaplace zero_le_one)
    rw [P.toCBIParams_diffCoeff, P.toCBIParams_branchMeasure] at h1
    rw [jumpLaplaceExponent_def] at h2; rw [P.toCBIParams_branchMeasure]; linarith
  have hgen : ∀ ⦃f : ℝ → ℝ⦄, f ∈ atsTestDomain → ∀ ⦃x : ℝ⦄, 0 ≤ x →
      cbiGenerator P.toCBIParams f x = sdeGenerator Q ν F G f x := fun f hf x hx ↦
    cbiGenerator_eq_sdeGenerator_of_witness hν hmom hno hbnd P.toCBIParams
      (by rw [P.toCBIParams_immMeasure, h0, Measure.restrict_zero])
      (by rw [P.toCBIParams_branchMeasure]; exact P.isPosMartingaleJumpMeasure_jumpMeasure)
      (fun y hy ↦ (hdiff_br hy).1) (fun y hy ↦ (hdiff_br hy).2)
      (fun y hy ↦ by
        rw [hFeq hy, P.toCBIParams_immDrift, h0, Measure.restrict_zero, integral_zero_measure,
          add_zero, hlin_a]) hf hx
  exact ⟨hc, fun hc' ↦ hc'.toCBIParams_eq_of_cbiGenerator_eq P.toCBIParams hgen,
    fun f hf x hx ↦ (hgen hf hx).symm⟩

/-- **Proposition 3.3 (`\label{prop canonical representation}`):**
for any `P : AgParams`, the canonical SDE `(canonicalCov P, canonicalLevyMeasure P, canonicalF P,
canonicalG P)` satisfies `HasCBILevySDECoefficients`, generates an affine short-rate model with
canonical CBI parameters `P.toCBIParams` and Laplace exponent `x * ∑ k, P.η k * b ^ (P.α k)`, and
every SDE `(Q, ν, F, G)` matching `F = canonicalF P` and that Laplace exponent on `[0, ∞)` has
identical Laplace exponents, `toCBIParams = P.toCBIParams`, and identical `sdeGenerator` on
`atsTestDomain × [0, ∞)`. -/
theorem prop3_3_canonical_representation.{u} (P : AgParams) :
    HasCBILevySDECoefficients (canonicalCov P) (canonicalLevyMeasure P)
      (canonicalF P) (canonicalG P) ∧
    GeneratesAffineShortRateSDE.{u} (canonicalCov P) (canonicalLevyMeasure P)
      (canonicalF P) (canonicalG P) ∧
    (∀ hc : HasCBILevySDECoefficients (canonicalCov P) (canonicalLevyMeasure P)
        (canonicalF P) (canonicalG P), hc.toCBIParams = P.toCBIParams) ∧
    (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
      multivariateLevyLaplace (canonicalCov P) (canonicalLevyMeasure P)
        (b • canonicalG P x) = x * ∑ k : Fin P.g, P.η k * b ^ (P.α k)) ∧
    ∀ {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
        {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)},
      Q.PosSemidef → IsLevyMeasure ν →
      IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν →
      ContinuousOn F (Ici 0) → ContinuousOn G (Ici 0) →
      (∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0) →
      (∀ ⦃x : ℝ⦄, 0 ≤ x → F x = P.a * x + P.b) →
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
        multivariateLevyLaplace Q ν (b • G x) = x * ∑ k : Fin P.g, P.η k * b ^ (P.α k)) →
      HasCBILevySDECoefficients Q ν F G ∧
      (∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
        multivariateLevyLaplace Q ν (b • G x) =
          multivariateLevyLaplace (canonicalCov P) (canonicalLevyMeasure P)
            (b • canonicalG P x)) ∧
      (∀ hc : HasCBILevySDECoefficients Q ν F G, hc.toCBIParams = P.toCBIParams) ∧
      (∀ ⦃f : ℝ → ℝ⦄, f ∈ atsTestDomain → ∀ ⦃x : ℝ⦄, 0 ≤ x →
        sdeGenerator Q ν F G f x =
          sdeGenerator (canonicalCov P) (canonicalLevyMeasure P)
            (canonicalF P) (canonicalG P) f x) := by
  have hQ_can : (canonicalCov P).PosSemidef := by
    rw [canonicalCov_def, Matrix.posSemidef_diagonal_iff]; intro k; split_ifs <;> norm_num
  have hν_can : IsLevyMeasure (canonicalLevyMeasure P) := by
    rw [canonicalLevyMeasure_def]
    exact Finset.sum_induction _ IsLevyMeasure (fun _ _ ha hb ↦ ha.add hb) isLevyMeasure_zero
      fun k hk ↦ isLevyMeasure_map_single k (isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure
        (zero_lt_one.trans (P.hα_mem k).1) (Finset.mem_filter.mp hk).2 zero_lt_one).1
  have hmom_can : IntegrableOn (fun y : EuclideanSpace ℝ (Fin P.g) ↦ ‖y‖) {y | 1 < ‖y‖}
      (canonicalLevyMeasure P) := by
    rw [canonicalLevyMeasure_def]
    exact Finset.sum_induction _ (fun μ ↦ IntegrableOn (fun y : EuclideanSpace ℝ (Fin P.g) ↦ ‖y‖)
        {y | 1 < ‖y‖} μ) (fun _ _ ha hb ↦ ha.add_measure hb) (by simp [IntegrableOn])
      fun k hk ↦ integrableOn_largeJumps_map_single k
        (integrableOn_largeJumps_alphaStable (P.hα_mem k).1 (Finset.mem_filter.mp hk).2 zero_lt_one)
  have hF_can : ContinuousOn (canonicalF P) (Ici 0) :=
    Continuous.continuousOn (by rw [funext (canonicalF_def P)]; fun_prop)
  have hG_can : ContinuousOn (canonicalG P) (Ici 0) :=
    Continuous.continuousOn ((EuclideanSpace.equiv (Fin P.g) ℝ).symm.continuous.comp
      (continuous_pi fun k ↦ continuous_const.mul (Continuous.rpow_const continuous_id
        fun _ ↦ Or.inr (inv_pos.mpr (zero_lt_one.trans (P.hα_mem k).1)).le)))
  have hquad_can : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      (1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin P.g) ℝ).symm
        ((canonicalCov P).mulVec (canonicalG P x)), canonicalG P x⟫ = P.diffCoeff * x :=
    fun x hx ↦ by
      rw [diag_quad_eq (fun i j hij ↦ by rw [canonicalCov_apply, ite_eq_right hij]),
        Finset.sum_eq_single P.firstIdx]
      · simp only [canonicalCov_apply, ↓reduceIte, P.diffCoeff_def]
        change (1 / 2 : ℝ) * ((if P.α P.firstIdx = 2 then (1 : ℝ) else 0) *
            (canonicalG P x P.firstIdx) ^ 2) =
          (if P.α P.firstIdx = 2 then P.η P.firstIdx else 0) * x
        split_ifs with h2
        · have hpow : (canonicalG P x P.firstIdx) ^ 2 = P.d P.firstIdx * x := by
            rw [canonicalG_apply, mul_pow, ← Real.rpow_natCast ((P.d P.firstIdx) ^ _),
              ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul (P.d_pos _).le,
              ← Real.rpow_mul hx, h2, Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero,
              Real.rpow_one, Real.rpow_one]
          rw [one_mul, hpow, P.d_def, h2, canonicalStableConst_two]; ring
        · ring
      · intro k _ hk; rw [canonicalCov_apply, ite_eq_left rfl,
          ite_eq_right (P.α_lt_two_of_ne_first hk).ne, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ _) hi
  have hproj_can : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      projectedJumpMeasure (canonicalLevyMeasure P) (canonicalG P x) =
        ENNReal.ofReal x • P.jumpMeasure := fun x hx ↦ by
    rw [canonicalLevyMeasure_def, projectedJumpMeasure_finsetSum, P.jumpMeasure_def,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk2 : P.α k < 2 := (Finset.mem_filter.mp hk).2
    have hα0 : 0 < P.α k := zero_lt_one.trans (P.hα_mem k).1
    rw [projectedJumpMeasure_map_single_eq,
      show (fun v : ℝ ↦ canonicalG P x k * v) =
        fun v ↦ ((P.d k) ^ (P.α k)⁻¹ * x ^ (P.α k)⁻¹) * v from rfl,
      map_alphaStable_rpow_compl_zero hα0 hk2 (Real.rpow_pos_of_pos (P.d_pos k) _) hx,
      ← Real.rpow_mul (P.d_pos k).le, inv_mul_cancel₀ hα0.ne', Real.rpow_one]
  have hno_can : ∀ ⦃x : ℝ⦄, 0 ≤ x →
      projectedJumpMeasure (canonicalLevyMeasure P) (canonicalG P x) (Iio 0) = 0 := fun x hx ↦ by
    rw [hproj_can hx, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      le_antisymm ((measure_mono Iio_subset_Iic_self).trans_eq
        P.isPosMartingaleJumpMeasure_jumpMeasure.1) bot_le, mul_zero]
  have hlap_can : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
      multivariateLevyLaplace (canonicalCov P) (canonicalLevyMeasure P) (b • canonicalG P x) =
        x * ∑ k : Fin P.g, P.η k * b ^ (P.α k) := fun x hx b hb ↦ by
    rw [multivariateLevyLaplace_smul_eq_jumpLaplaceExponent (canonicalCov P) hν_can hmom_can
        (hno_can hx) hb,
      show (1 / 2 : ℝ) * b ^ 2 * ⟪(EuclideanSpace.equiv (Fin P.g) ℝ).symm
        ((canonicalCov P).mulVec (canonicalG P x)), canonicalG P x⟫ =
        b ^ 2 * ((1 / 2 : ℝ) * ⟪(EuclideanSpace.equiv (Fin P.g) ℝ).symm
          ((canonicalCov P).mulVec (canonicalG P x)), canonicalG P x⟫) by ring,
      hquad_can hx, hproj_can hx, jumpLaplaceExponent_smul_ofReal _ hx b, ← P.jumpLaplace_eq hb]
    ring
  obtain ⟨hc_can, hto_can, hgen_can⟩ := prop3_3_match P hQ_can hν_can hmom_can hF_can hG_can
    hno_can (fun _ _ ↦ rfl) hlap_can
  refine ⟨hc_can, gen_of_coeff.{u} hc_can, hto_can, hlap_can,
    fun hQ hν hmom hFc hGc hno hFeq hlap ↦ ?_⟩
  obtain ⟨hc, hto, hgen⟩ := prop3_3_match P hQ hν hmom hFc hGc hno hFeq hlap
  exact ⟨hc, fun x hx b hb ↦ (hlap hx hb).trans (hlap_can hx hb).symm, hto,
    fun f hf x hx ↦ (hgen hf hx).trans (hgen_can hf hx).symm⟩

/-- Marginal transition law equality in Proposition 3.3: any martingale-bond weak solution of an
SDE satisfying the canonical drift and Laplace exponent of `P : AgParams` has identical 1D
marginal distributions to any martingale-bond weak solution of the canonical SDE for `P`. -/
theorem prop3_3_canonical_map_eq (P : AgParams)
    {d : ℕ} {Q : Matrix (Fin d) (Fin d) ℝ} {ν : Measure (EuclideanSpace ℝ (Fin d))}
    {F : ℝ → ℝ} {G : ℝ → EuclideanSpace ℝ (Fin d)} (hQ : Q.PosSemidef) (hν : IsLevyMeasure ν)
    (hmom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) {y | 1 < ‖y‖} ν)
    (hF_cont : ContinuousOn F (Ici 0)) (hG_cont : ContinuousOn G (Ici 0))
    (hno : ∀ ⦃x : ℝ⦄, 0 ≤ x → projectedJumpMeasure ν (G x) (Iio 0) = 0)
    (hF_eq : ∀ ⦃x : ℝ⦄, 0 ≤ x → F x = P.a * x + P.b)
    (hlap : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ ⦃b : ℝ⦄, 0 ≤ b →
      multivariateLevyLaplace Q ν (b • G x) = x * ∑ k : Fin P.g, P.η k * b ^ (P.α k))
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {ℱ₁ : Filtration ℝ≥0 mΩ₁}
    {P₁ : ℝ → Measure Ω₁} {R₁ : ℝ≥0 → Ω₁ → ℝ} {A₁ B₁ : ℝ → ℝ}
    (hsol₁ : IsAutonomousLevyMartingaleSDESolution Q ν F G ℱ₁ P₁ R₁)
    (hA₁ : ContDiffOn ℝ 1 A₁ (Ici 0)) (hB₁ : ContDiffOn ℝ 1 B₁ (Ici 0))
    (hA₁0 : A₁ 0 = 0) (hB₁0 : B₁ 0 = 0)
    (hmart₁ : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R₁ A₁ B₁ T) ℱ₁ (P₁ x))
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {ℱ₂ : Filtration ℝ≥0 mΩ₂}
    {P₂ : ℝ → Measure Ω₂} {R₂ : ℝ≥0 → Ω₂ → ℝ} {A₂ B₂ : ℝ → ℝ}
    (hsol₂ : IsAutonomousLevyMartingaleSDESolution (canonicalCov P) (canonicalLevyMeasure P)
      (canonicalF P) (canonicalG P) ℱ₂ P₂ R₂)
    (hA₂ : ContDiffOn ℝ 1 A₂ (Ici 0)) (hB₂ : ContDiffOn ℝ 1 B₂ (Ici 0))
    (hA₂0 : A₂ 0 = 0) (hB₂0 : B₂ 0 = 0)
    (hmart₂ : ∀ ⦃x : ℝ⦄, 0 ≤ x → ∀ T : ℝ≥0,
      Martingale (discountedBondProcess R₂ A₂ B₂ T) ℱ₂ (P₂ x))
    {x : ℝ} (hx : 0 ≤ x) (t : ℝ≥0) : (P₁ x).map (R₁ t) = (P₂ x).map (R₂ t) := by
  obtain ⟨hc₂, _, hto₂, _, hrest⟩ := prop3_3_canonical_representation.{0} P
  obtain ⟨hc₁, _, hto₁, _⟩ := hrest hQ hν hmom hF_cont hG_cont hno hF_eq hlap
  have h1 := isConservativeCBIFamily_toCBIParams_of_martingale_bonds
    hc₁ hsol₁ hA₁ hB₁ hA₁0 hB₁0 hmart₁
  have h2 := isConservativeCBIFamily_toCBIParams_of_martingale_bonds
    hc₂ hsol₂ hA₂ hB₂ hA₂0 hB₂0 hmart₂
  rw [hto₁ hc₁] at h1; rw [hto₂ hc₂] at h2; exact h1.map_eq h2 hx t

end Papers.arxiv_2402_07503
