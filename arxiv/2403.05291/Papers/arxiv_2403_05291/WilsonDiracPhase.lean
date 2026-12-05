module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05291.WilsonDiracFlux
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Three-Dimensional Wilson–Dirac Winding Number Phase Diagram

Formalization of the Wilson–Dirac / chiral topological insulator model $g_0(k_x, k_y, k_z)$ from
Section III (`arXiv:2403.05291v3`, "Model calculation"):
1. Asymptotic outer and inner face-flux limits (`tendsto_faceFluxX_bSeq`,
   `integral_unitCubeFace_eq`, `tendsto_faceFluxX_δSeq`) via dominated convergence.
2. Closed-form analytic continuum winding number phase diagram
   $W_3[g_0] \in \{-2\,\mathrm{sgn}(t), \mathrm{sgn}(t), 0\}$ across $|m| < 1$, $1 < |m| < 3$, and
   $|m| > 3$ (`analyticWindingG0_eq_of_abs_lt_one`, `analyticWindingG0_eq_of_one_lt_abs_lt_three`,
   `analyticWindingG0_eq_of_three_lt_abs`, `analyticWindingG0_eq`).
3. Brillouin-zone momentum grid (`latticeMomentum`), polar lattice eigenframes
   (`exists_vertexEigenframe_modelG0`, `exists_eigenframe_thetaGap_modelG0`), and discrete integer
   quantization (`exists_int_discreteWindingNumber_modelG0`).

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix MeasureTheory Set
open scoped Real


private noncomputable def faceFluxXOuterLim (t m s₂ s₃ : ℝ) : ℝ :=
  let wLim (y z : ℝ) : ℝ := m + s₂ * Real.sqrt (1 - y ^ 2) + s₃ * Real.sqrt (1 - z ^ 2)
  let ρLim (y z : ℝ) : ℝ := Real.sqrt (1 + y ^ 2 + z ^ 2)
  let φLim (y z : ℝ) : ℝ :=
    Real.arctan (wLim y z / (|t| * ρLim y z)) +
      (|t| * ρLim y z * wLim y z) / (wLim y z ^ 2 + t ^ 2 * ρLim y z ^ 2)
  ∫ p : ℝ × ℝ in Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
    2 * (-(Real.sign t / (4 * Real.pi ^ 2)) * φLim p.1 p.2 * (1 / ρLim p.1 p.2 ^ 3))

private lemma abs_octantFluxComp_le (t m s₁ s₂ s₃ y z r : ℝ) (hr : 2 / 3 ≤ |r|) :
    |octantFluxComp t m s₁ s₂ s₃ r y z r| ≤
      (|Real.sign t| / (4 * Real.pi ^ 2)) * (Real.pi / 2 + 1 / 2) * (1 / (2 / 3) ^ 3) := by
  have hrho_ge : 2 / 3 ≤ rho3 r y z := by
    calc 2 / 3 ≤ |r| := hr
      _ = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
      _ ≤ rho3 r y z := by
        rw [rho3_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y, sq_nonneg z])
  have hrho_pos : 0 < rho3 r y z := by linarith
  rw [octantFluxComp_def]
  simp only [abs_mul, abs_neg, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2),
    abs_of_pos (pow_pos hrho_pos 3)]
  have hr_le : |r| ≤ rho3 r y z := by
    calc |r| = Real.sqrt (r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
      _ ≤ rho3 r y z := by
        rw [rho3_def]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg y, sq_nonneg z])
  have hdiv_le : |r| / rho3 r y z ^ 3 ≤ 1 / (2 / 3) ^ 3 := by
    calc |r| / rho3 r y z ^ 3 ≤ rho3 r y z / rho3 r y z ^ 3 := by gcongr
      _ = 1 / rho3 r y z ^ 2 := by field_simp [hrho_pos.ne']
      _ ≤ 1 / (2 / 3) ^ 2 := by gcongr
      _ ≤ 1 / (2 / 3) ^ 3 := by norm_num
  have hphi := abs_octantPhi_le t m s₁ s₂ s₃ r y z
  gcongr

private lemma tendsto_faceFluxX_bSeq {t m s₁ s₂ s₃ : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ faceFluxX t m s₁ s₂ s₃ (bSeq n))
      Filter.atTop (nhds (faceFluxXOuterLim t m s₂ s₃)) := by
  let Q2 : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let wLim (y z : ℝ) : ℝ := m + s₂ * Real.sqrt (1 - y ^ 2) + s₃ * Real.sqrt (1 - z ^ 2)
  let ρLim (y z : ℝ) : ℝ := Real.sqrt (1 + y ^ 2 + z ^ 2)
  let φLim (y z : ℝ) : ℝ :=
    Real.arctan (wLim y z / (|t| * ρLim y z)) +
      (|t| * ρLim y z * wLim y z) / (wLim y z ^ 2 + t ^ 2 * ρLim y z ^ 2)
  let gLim : ℝ × ℝ → ℝ := fun p ↦
    2 * (-(Real.sign t / (4 * Real.pi ^ 2)) * φLim p.1 p.2 * (1 / ρLim p.1 p.2 ^ 3))
  change Filter.Tendsto (fun n : ℕ ↦ faceFluxX t m s₁ s₂ s₃ (bSeq n))
    Filter.atTop (nhds (∫ p in Q2, gLim p))
  let gSeq (n : ℕ) : ℝ × ℝ → ℝ :=
    (Ioc (-bSeq n) (bSeq n) ×ˢ Ioc (-bSeq n) (bSeq n)).indicator fun p ↦
      octantFluxComp t m s₁ s₂ s₃ (bSeq n) p.1 p.2 (bSeq n) -
        octantFluxComp t m s₁ s₂ s₃ (-bSeq n) p.1 p.2 (-bSeq n)
  have hcont_b (n : ℕ) (hb0 : 0 < bSeq n) :
      Continuous fun p : ℝ × ℝ ↦
        octantFluxComp t m s₁ s₂ s₃ (bSeq n) p.1 p.2 (bSeq n) -
          octantFluxComp t m s₁ s₂ s₃ (-bSeq n) p.1 p.2 (-bSeq n) := by
    simp only [octantFluxComp_def, octantPhi_def, wOct_def, rho3_def]
    have hr1 : ∀ q : ℝ × ℝ, 0 < bSeq n ^ 2 + q.1 ^ 2 + q.2 ^ 2 := fun q ↦
      add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (sq_pos_of_pos hb0) (sq_nonneg _))
        (sq_nonneg _)
    have hr2 : ∀ q : ℝ × ℝ, 0 < (-bSeq n) ^ 2 + q.1 ^ 2 + q.2 ^ 2 := fun q ↦ by
      rw [neg_sq]; exact hr1 q
    have hD1 : ∀ q : ℝ × ℝ, (m + s₁ * Real.sqrt (1 - bSeq n ^ 2) +
        s₂ * Real.sqrt (1 - q.1 ^ 2) + s₃ * Real.sqrt (1 - q.2 ^ 2)) ^ 2 +
        t ^ 2 * Real.sqrt (bSeq n ^ 2 + q.1 ^ 2 + q.2 ^ 2) ^ 2 ≠ 0 := fun q ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sq_pos_of_ne_zero ht) (sq_pos_of_pos (Real.sqrt_pos.mpr (hr1 q))))).ne'
    have hD2 : ∀ q : ℝ × ℝ, (m + s₁ * Real.sqrt (1 - (-bSeq n) ^ 2) +
        s₂ * Real.sqrt (1 - q.1 ^ 2) + s₃ * Real.sqrt (1 - q.2 ^ 2)) ^ 2 +
        t ^ 2 * Real.sqrt ((-bSeq n) ^ 2 + q.1 ^ 2 + q.2 ^ 2) ^ 2 ≠ 0 := fun q ↦
      (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sq_pos_of_ne_zero ht) (sq_pos_of_pos (Real.sqrt_pos.mpr (hr2 q))))).ne'
    fun_prop (disch := first
      | exact fun q ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (hr1 q)).ne'
      | exact fun q ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (hr2 q)).ne'
      | exact fun q ↦ mul_ne_zero (abs_ne_zero.mpr ht) (Real.sqrt_pos.mpr (hr1 q)).ne'
      | exact fun q ↦ mul_ne_zero (abs_ne_zero.mpr ht) (Real.sqrt_pos.mpr (hr2 q)).ne'
      | exact hD1
      | exact hD2)
  have heq (n : ℕ) : faceFluxX t m s₁ s₂ s₃ (bSeq n) = ∫ p in Q2, gSeq n p := by
    have hb0 : 0 < bSeq n := by linarith [(bSeq_bounds n).1, (bSeq_bounds n).2.1]
    simp only [faceFluxX_def, intervalIntegral.integral_of_le (by linarith : -bSeq n ≤ bSeq n)]
    have hcont : ContinuousOn (fun p : ℝ × ℝ ↦
        octantFluxComp t m s₁ s₂ s₃ (bSeq n) p.1 p.2 (bSeq n) -
          octantFluxComp t m s₁ s₂ s₃ (-bSeq n) p.1 p.2 (-bSeq n))
        (Icc (-bSeq n) (bSeq n) ×ˢ Icc (-bSeq n) (bSeq n)) :=
      (hcont_b n hb0).continuousOn
    have hint : IntegrableOn (fun p : ℝ × ℝ ↦
        octantFluxComp t m s₁ s₂ s₃ (bSeq n) p.1 p.2 (bSeq n) -
          octantFluxComp t m s₁ s₂ s₃ (-bSeq n) p.1 p.2 (-bSeq n))
        (Ioc (-bSeq n) (bSeq n) ×ˢ Ioc (-bSeq n) (bSeq n)) volume :=
      (hcont.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hrest : volume.restrict (Ioc (-bSeq n) (bSeq n) ×ˢ Ioc (-bSeq n) (bSeq n)) =
        (volume.restrict (Ioc (-bSeq n) (bSeq n))).prod
          (volume.restrict (Ioc (-bSeq n) (bSeq n))) := by
      simp only [Measure.volume_eq_prod, Measure.prod_restrict]
    have hprod := MeasureTheory.integral_prod _
      (by unfold IntegrableOn at hint; rwa [hrest] at hint)
    rw [← hrest] at hprod
    rw [← hprod, ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc),
      ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc),
      Set.indicator_indicator, Set.inter_eq_right.mpr]
    intro p hp; have hb1 := (bSeq_bounds n).2.2
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  simp_rw [heq]
  let C : ℝ := 2 * (|Real.sign t| / (4 * Real.pi ^ 2)) * (Real.pi / 2 + 1 / 2) * (1 / (2 / 3) ^ 3)
  have hb_ge (n : ℕ) : 2 / 3 ≤ bSeq n := by
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n; rw [bSeq_def]
    have h : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Filter.Eventually.of_forall fun n ↦ ?_)
    (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun p ↦ ?_)
    (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne)) ?_
  · exact (hcont_b n (by linarith [hb_ge n])).aestronglyMeasurable.indicator
      (measurableSet_Ioc.prod measurableSet_Ioc)
  · rw [Real.norm_eq_abs]
    by_cases hp : p ∈ Ioc (-bSeq n) (bSeq n) ×ˢ Ioc (-bSeq n) (bSeq n)
    · dsimp only [gSeq]
      rw [Set.indicator_of_mem hp]
      have hb0 : 2 / 3 ≤ bSeq n := hb_ge n
      have h1 := abs_octantFluxComp_le t m s₁ s₂ s₃ p.1 p.2 (bSeq n)
        (by rw [abs_of_pos (by linarith)]; exact hb0)
      have h2 := abs_octantFluxComp_le t m s₁ s₂ s₃ p.1 p.2 (-bSeq n)
        (by rw [abs_neg, abs_of_pos (by linarith)]; exact hb0)
      exact (abs_sub _ _).trans (by dsimp only [C]; linarith)
    · dsimp only [gSeq]
      rw [Set.indicator_of_notMem hp, abs_zero]
      positivity
  · have hae_Q2 : ∀ᵐ p ∂volume.restrict Q2, p ∈ Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
      rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
      have hae1 : (Icc (-1 : ℝ) 1 : Set ℝ) =ᵐ[volume] Ioo (-1) 1 := Ioo_ae_eq_Icc.symm
      have hae2 : Q2 =ᵐ[volume] (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 : Set (ℝ × ℝ)) := by
        change (Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] _
        rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq hae1 hae1
      have hdiff0 : volume (Q2 \ (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1)) = 0 := (ae_eq_set.mp hae2).1
      filter_upwards [compl_mem_ae_iff.mpr hdiff0] with p hp_not hQ
      by_contra hnot
      exact hp_not ⟨hQ, hnot⟩
    filter_upwards [hae_Q2] with p hp
    have hev : ∀ᶠ n in Filter.atTop, max (|p.1|) (|p.2|) < bSeq n :=
      tendsto_bSeq.eventually (eventually_gt_nhds (max_lt (abs_lt.mpr hp.1) (abs_lt.mpr hp.2)))
    have hpt_tendsto : Filter.Tendsto (fun n : ℕ ↦
        octantFluxComp t m s₁ s₂ s₃ (bSeq n) p.1 p.2 (bSeq n) -
          octantFluxComp t m s₁ s₂ s₃ (-bSeq n) p.1 p.2 (-bSeq n))
        Filter.atTop (nhds (gLim p)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦
          octantFluxComp t m s₁ s₂ s₃ (bSeq n) p.1 p.2 (bSeq n))
          Filter.atTop (nhds (-(Real.sign t / (4 * Real.pi ^ 2)) * φLim p.1 p.2 *
            (1 / ρLim p.1 p.2 ^ 3))) := by
        simp only [octantFluxComp_def, octantPhi_def, wOct_def, rho3_def]
        have hsqrt0 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 - bSeq n ^ 2))
            Filter.atTop (nhds 0) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_bSeq.pow 2)).sqrt
        have hw_t : Filter.Tendsto (fun n : ℕ ↦
            m + s₁ * Real.sqrt (1 - bSeq n ^ 2) + s₂ * Real.sqrt (1 - p.1 ^ 2) +
              s₃ * Real.sqrt (1 - p.2 ^ 2)) Filter.atTop (nhds (wLim p.1 p.2)) := by
          simpa [wLim] using
            (((tendsto_const_nhds.add (hsqrt0.const_mul s₁)).add tendsto_const_nhds).add
              tendsto_const_nhds)
        have hrho_t : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (bSeq n ^ 2 + p.1 ^ 2 + p.2 ^ 2))
            Filter.atTop (nhds (ρLim p.1 p.2)) := by
          simpa [ρLim] using
            (((tendsto_bSeq.pow 2).add tendsto_const_nhds).add tendsto_const_nhds).sqrt
        have hrho_ne : ρLim p.1 p.2 ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hden_ne : wLim p.1 p.2 ^ 2 + t ^ 2 * ρLim p.1 p.2 ^ 2 ≠ 0 :=
          (add_pos_of_nonneg_of_pos (sq_nonneg _)
            (mul_pos (sq_pos_of_ne_zero ht) (pow_pos (Real.sqrt_pos.mpr (by positivity)) 2))).ne'
        have harctan := (Real.continuous_arctan.tendsto _).comp
          (hw_t.div (hrho_t.const_mul |t|) (mul_ne_zero (abs_ne_zero.mpr ht) hrho_ne))
        have hrat := ((hrho_t.const_mul |t|).mul hw_t).div
          ((hw_t.pow 2).add ((hrho_t.pow 2).const_mul (t ^ 2))) hden_ne
        have htail := tendsto_bSeq.div (hrho_t.pow 3) (pow_ne_zero 3 hrho_ne)
        simpa [Pi.div_def, φLim, one_div] using
          ((tendsto_const_nhds.mul (harctan.add hrat)).mul htail)
      have heq_neg (n : ℕ) :
          octantFluxComp t m s₁ s₂ s₃ (-bSeq n) p.1 p.2 (-bSeq n) =
            -octantFluxComp t m s₁ s₂ s₃ (bSeq n) p.1 p.2 (bSeq n) := by
        simp only [octantFluxComp_def, octantPhi_def, wOct_def, rho3_def, neg_sq]; ring
      simp_rw [heq_neg]
      convert h1.sub h1.neg using 2; simp only [gLim]; ring
    refine hpt_tendsto.congr' ?_
    filter_upwards [hev] with n hnb
    have hp1 := abs_lt.mp (lt_of_le_of_lt (le_max_left _ _) hnb)
    have hp2 := abs_lt.mp (lt_of_le_of_lt (le_max_right _ _) hnb)
    dsimp only [gSeq]
    have hmem : p ∈ Ioc (-bSeq n) (bSeq n) ×ˢ Ioc (-bSeq n) (bSeq n) :=
      ⟨⟨hp1.1, hp1.2.le⟩, ⟨hp2.1, hp2.2.le⟩⟩
    rw [Set.indicator_of_mem hmem]

private lemma integral_unitCubeFace_eq :
    (∫ y in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1,
      (Real.sqrt (1 + y ^ 2 + z ^ 2))⁻¹ ^ 3) = 2 * Real.pi / 3 := by
  let G (y z : ℝ) : ℝ := Real.arctan (y * z / Real.sqrt (1 + y ^ 2 + z ^ 2))
  have hG_deriv (y z : ℝ) :
      HasDerivAt (fun z' ↦ G y z')
        (y / ((1 + z ^ 2) * Real.sqrt (1 + y ^ 2 + z ^ 2))) z := by
    have hsq_pos : 0 < 1 + y ^ 2 + z ^ 2 := by positivity
    have hr : HasDerivAt (fun z' ↦ Real.sqrt (1 + y ^ 2 + z' ^ 2))
        (z / Real.sqrt (1 + y ^ 2 + z ^ 2)) z := by
      refine (((hasDerivAt_pow 2 z).const_add (1 + y ^ 2)).sqrt hsq_pos.ne').congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      field_simp [(Real.sqrt_pos.mpr hsq_pos).ne']
    have hderiv : HasDerivAt (fun z' ↦ y * z' / Real.sqrt (1 + y ^ 2 + z' ^ 2))
        (y * (1 + y ^ 2) / Real.sqrt (1 + y ^ 2 + z ^ 2) ^ 3) z := by
      refine (((hasDerivAt_id z).const_mul y).div hr (Real.sqrt_pos.mpr hsq_pos).ne').congr_deriv ?_
      dsimp only [id_eq]
      have hsq := Real.sq_sqrt hsq_pos.le
      field_simp [(Real.sqrt_pos.mpr hsq_pos).ne']
      rw [hsq]; ring
    refine ((Real.hasDerivAt_arctan _).comp z hderiv).congr_deriv ?_
    have hsq := Real.sq_sqrt hsq_pos.le
    have hr_ne : Real.sqrt (1 + y ^ 2 + z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsq_pos).ne'
    field_simp [hr_ne, (by positivity : 1 + y ^ 2 ≠ 0), (by positivity : 1 + z ^ 2 ≠ 0),
      (by positivity : 1 + (y * z / Real.sqrt (1 + y ^ 2 + z ^ 2)) ^ 2 ≠ 0)]
    rw [hsq]; ring
  have hG_deriv_y (y z : ℝ) :
      HasDerivAt (fun y' ↦ G y' z)
        (z / ((1 + y ^ 2) * Real.sqrt (1 + z ^ 2 + y ^ 2))) y := by
    have hsymm : (fun y' ↦ G y' z) = (fun y' ↦ G z y') := by
      ext y'; simp only [G]; ring_nf
    rw [hsymm]; exact hG_deriv z y
  have hinner (y : ℝ) :
      HasDerivAt (fun y' ↦ G y' 1 - G y' (-1))
        (∫ z in (-1 : ℝ)..1, (Real.sqrt (1 + y ^ 2 + z ^ 2))⁻¹ ^ 3) y := by
    have hsymm : (fun z ↦ (Real.sqrt (1 + y ^ 2 + z ^ 2))⁻¹ ^ 3) =
        fun z ↦ (Real.sqrt (1 + z ^ 2 + y ^ 2))⁻¹ ^ 3 := by
      ext z; congr 3; ring
    rw [hsymm]
    have hderiv_w (z : ℝ) :
        HasDerivAt (fun w ↦ w / ((1 + y ^ 2) * Real.sqrt (1 + w ^ 2 + y ^ 2)))
          ((Real.sqrt (1 + z ^ 2 + y ^ 2))⁻¹ ^ 3) z := by
      have hsq_pos : 0 < 1 + z ^ 2 + y ^ 2 := by positivity
      have hr : HasDerivAt (fun w ↦ Real.sqrt (1 + w ^ 2 + y ^ 2))
          (z / Real.sqrt (1 + z ^ 2 + y ^ 2)) z := by
        refine ((((hasDerivAt_pow 2 z).const_add 1).add_const (y ^ 2)).sqrt
          hsq_pos.ne').congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
        field_simp [(Real.sqrt_pos.mpr hsq_pos).ne']
      refine ((hasDerivAt_id z).div (hr.const_mul (1 + y ^ 2))
        (mul_ne_zero (by positivity) (Real.sqrt_pos.mpr hsq_pos).ne')).congr_deriv ?_
      dsimp only [id_eq]
      have hsq := Real.sq_sqrt hsq_pos.le
      field_simp [(Real.sqrt_pos.mpr hsq_pos).ne', (by positivity : 1 + y ^ 2 ≠ 0)]
      rw [hsq]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hderiv_w z)
      (Continuous.intervalIntegrable (by
        fun_prop (disch := exact fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne')) (-1) 1)
    rw [hftc]
    exact (hG_deriv_y y 1).sub (hG_deriv_y y (-1))
  have hint_inner : IntervalIntegrable
      (fun y ↦ ∫ z in (-1 : ℝ)..1, (Real.sqrt (1 + y ^ 2 + z ^ 2))⁻¹ ^ 3) volume (-1) 1 :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (by fun_prop (disch := exact fun q : ℝ × ℝ ↦
        (Real.sqrt_pos.mpr (by positivity)).ne')) (-1) 1).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hinner y) hint_inner]
  have h11 : G 1 1 = Real.pi / 6 := by
    have harg : (1 : ℝ) * 1 / Real.sqrt (1 + 1 ^ 2 + 1 ^ 2) = (Real.sqrt 3)⁻¹ := by
      norm_num [one_div]
    simp only [G, harg, Real.arctan_inv_sqrt_three]
  have h1m1 : G 1 (-1) = -(Real.pi / 6) := by
    have harg : (1 : ℝ) * (-1) / Real.sqrt (1 + 1 ^ 2 + (-1) ^ 2) = -(Real.sqrt 3)⁻¹ := by
      norm_num [neg_div, one_div]
    simp only [G, harg, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  have hm11 : G (-1) 1 = -(Real.pi / 6) := by
    have harg : (-1 : ℝ) * 1 / Real.sqrt (1 + (-1) ^ 2 + 1 ^ 2) = -(Real.sqrt 3)⁻¹ := by
      norm_num [neg_div, one_div]
    simp only [G, harg, Real.arctan_neg, Real.arctan_inv_sqrt_three]
  have hm1m1 : G (-1) (-1) = Real.pi / 6 := by
    have harg : (-1 : ℝ) * (-1) / Real.sqrt (1 + (-1) ^ 2 + (-1) ^ 2) = (Real.sqrt 3)⁻¹ := by
      norm_num [one_div]
    simp only [G, harg, Real.arctan_inv_sqrt_three]
  rw [h11, h1m1, hm11, hm1m1]; ring

private lemma tendsto_faceFluxX_δSeq {t m s₁ s₂ s₃ : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1) :
    Filter.Tendsto (fun n : ℕ ↦ faceFluxX t m s₁ s₂ s₃ (δSeq n))
      Filter.atTop (nhds (-(1 / 6) * Real.sign t * Real.sign (m + s₁ + s₂ + s₃))) := by
  let w₀ : ℝ := m + s₁ + s₂ + s₃
  have hw₀ : w₀ ≠ 0 := by
    intro h0
    have hm_eq : m = -(s₁ + s₂ + s₃) := by dsimp [w₀] at h0; linarith
    rcases sq_eq_one_iff.mp hs₁ with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hs₂ with rfl | rfl <;>
    rcases sq_eq_one_iff.mp hs₃ with rfl | rfl <;>
    · rw [hm_eq] at hm
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
      exact hm (by norm_num)
  let Q2 : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1
  let R (η ζ : ℝ) : ℝ := Real.sqrt (1 + η ^ 2 + ζ ^ 2)
  let wSc (n : ℕ) (η ζ : ℝ) : ℝ :=
    m + s₁ * Real.sqrt (1 - δSeq n ^ 2) + s₂ * Real.sqrt (1 - (δSeq n * η) ^ 2) +
      s₃ * Real.sqrt (1 - (δSeq n * ζ) ^ 2)
  let φSc (n : ℕ) (η ζ : ℝ) : ℝ :=
    Real.arctan (wSc n η ζ / ((|t| * R η ζ) * δSeq n)) +
      ((|t| * R η ζ) * δSeq n * wSc n η ζ) /
        (wSc n η ζ ^ 2 + t ^ 2 * (δSeq n ^ 2 * (1 + η ^ 2 + ζ ^ 2)))
  let hSeq (n : ℕ) (p : ℝ × ℝ) : ℝ :=
    2 * (-(Real.sign t / (4 * Real.pi ^ 2)) * φSc n p.1 p.2 * (1 / R p.1 p.2 ^ 3))
  let hLim (p : ℝ × ℝ) : ℝ :=
    (-(Real.sign t * Real.sign w₀) / (4 * Real.pi)) * (R p.1 p.2)⁻¹ ^ 3
  have hcont_δ (n : ℕ) : Continuous (fun p : ℝ × ℝ ↦ hSeq n p) := by
    have hδ0 : 0 < δSeq n := (bSeq_bounds n).1
    unfold hSeq φSc wSc R
    fun_prop (disch := first
      | exact fun q ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'
      | exact fun q ↦ mul_ne_zero (mul_ne_zero (abs_ne_zero.mpr ht)
          (Real.sqrt_pos.mpr (by positivity)).ne') hδ0.ne'
      | exact fun q ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _)
          (mul_pos (sq_pos_of_ne_zero ht)
            (mul_pos (sq_pos_of_pos hδ0) (by positivity)))).ne')
  have hrewrite (n : ℕ) : faceFluxX t m s₁ s₂ s₃ (δSeq n) = ∫ p in Q2, hSeq n p := by
    have hδ0 : 0 < δSeq n := (bSeq_bounds n).1
    have hneg_comp (y z : ℝ) :
        octantFluxComp t m s₁ s₂ s₃ (-δSeq n) y z (-δSeq n) =
          -octantFluxComp t m s₁ s₂ s₃ (δSeq n) y z (δSeq n) := by
      simp only [octantFluxComp_def, octantPhi_def, wOct_def, rho3_def, neg_sq]; ring
    have hface_eq : faceFluxX t m s₁ s₂ s₃ (δSeq n) =
        ∫ η in (-1 : ℝ)..1, ∫ ζ in (-1 : ℝ)..1, hSeq n (η, ζ) := by
      simp only [faceFluxX_def, hneg_comp, sub_neg_eq_add, ← two_mul]
      have hscale_y := intervalIntegral.integral_comp_mul_left
        (fun y ↦ ∫ z in (-δSeq n)..(δSeq n), 2 * octantFluxComp t m s₁ s₂ s₃ (δSeq n) y z (δSeq n))
        hδ0.ne' (a := -1) (b := 1)
      simp only [mul_neg, mul_one, smul_eq_mul] at hscale_y
      have hy_eq : (∫ y in (-δSeq n)..(δSeq n),
          ∫ z in (-δSeq n)..(δSeq n), 2 * octantFluxComp t m s₁ s₂ s₃ (δSeq n) y z (δSeq n)) =
          δSeq n * ∫ η in (-1 : ℝ)..1,
            ∫ z in (-δSeq n)..(δSeq n),
              2 * octantFluxComp t m s₁ s₂ s₃ (δSeq n) (δSeq n * η) z (δSeq n) := by
        rw [hscale_y, ← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul]
      rw [hy_eq, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun η _ ↦ ?_
      have hscale_z := intervalIntegral.integral_comp_mul_left
        (fun z ↦ 2 * octantFluxComp t m s₁ s₂ s₃ (δSeq n) (δSeq n * η) z (δSeq n))
        hδ0.ne' (a := -1) (b := 1)
      simp only [mul_neg, mul_one, smul_eq_mul] at hscale_z
      have hz_eq : (∫ z in (-δSeq n)..(δSeq n),
          2 * octantFluxComp t m s₁ s₂ s₃ (δSeq n) (δSeq n * η) z (δSeq n)) =
          δSeq n * ∫ ζ in (-1 : ℝ)..1,
            2 * octantFluxComp t m s₁ s₂ s₃ (δSeq n) (δSeq n * η) (δSeq n * ζ) (δSeq n) := by
        rw [hscale_z, ← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul]
      rw [hz_eq, ← mul_assoc, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun ζ _ ↦ ?_
      have hrho_sc : rho3 (δSeq n) (δSeq n * η) (δSeq n * ζ) = δSeq n * R η ζ := by
        rw [rho3_def]; dsimp only [R]
        have hsq : δSeq n ^ 2 + (δSeq n * η) ^ 2 + (δSeq n * ζ) ^ 2 =
            δSeq n ^ 2 * (1 + η ^ 2 + ζ ^ 2) := by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ0.le]
      have hphi_sc : octantPhi t m s₁ s₂ s₃ (δSeq n) (δSeq n * η) (δSeq n * ζ) = φSc n η ζ := by
        have hR2 : (δSeq n * R η ζ) ^ 2 = δSeq n ^ 2 * (1 + η ^ 2 + ζ ^ 2) := by
          dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        simp only [octantPhi_def, wOct_def, hrho_sc, φSc, wSc, hR2]
        congr 3 <;> ring
      simp only [octantFluxComp_def, hrho_sc, hphi_sc, hSeq]
      have hR_ne : R η ζ ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      field_simp [hδ0.ne', hR_ne]
    rw [hface_eq]
    have hcont : Continuous (fun p : ℝ × ℝ ↦ hSeq n p) := hcont_δ n
    have hrest : volume.restrict Q2 =
        (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1)) := by
      simp only [Q2, Measure.volume_eq_prod, Measure.prod_restrict]
    have hi_seq : Integrable (fun p : ℝ × ℝ ↦ hSeq n p)
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
      have hi : IntegrableOn (fun p : ℝ × ℝ ↦ hSeq n p) Q2 volume :=
        hcont.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)
      unfold IntegrableOn at hi
      rwa [hrest] at hi
    rw [hrest, MeasureTheory.integral_prod _ hi_seq]
    simp only [intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Icc_eq_integral_Ioc]
  have hlim_eq : -(1 / 6) * Real.sign t * Real.sign w₀ = ∫ p in Q2, hLim p := by
    have hrest : volume.restrict Q2 =
        (volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1)) := by
      simp only [Q2, Measure.volume_eq_prod, Measure.prod_restrict]
    have hcont_lim : Continuous hLim := by
      unfold hLim R
      fun_prop (disch := exact fun q ↦ (Real.sqrt_pos.mpr (by positivity)).ne')
    have hi_lim : Integrable hLim
        ((volume.restrict (Icc (-1 : ℝ) 1)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
      have hi : IntegrableOn hLim Q2 volume :=
        hcont_lim.continuousOn.integrableOn_compact (μ := volume)
          (isCompact_Icc.prod isCompact_Icc)
      unfold IntegrableOn at hi
      rwa [hrest] at hi
    rw [hrest, MeasureTheory.integral_prod _ hi_lim]
    have hinner_eq (x : ℝ) :
        (∫ t_1 in Icc (-1 : ℝ) 1, hLim (x, t_1)) =
          (-(Real.sign t * Real.sign w₀) / (4 * Real.pi)) *
            ∫ z in (-1 : ℝ)..1, (Real.sqrt (1 + x ^ 2 + z ^ 2))⁻¹ ^ 3 := by
      rw [← integral_Icc_eq_integral_Ioc.symm,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      dsimp only [hLim, R]
      exact intervalIntegral.integral_const_mul _ _
    have houter_eq :
        (∫ x in Icc (-1 : ℝ) 1, ∫ t_1 in Icc (-1 : ℝ) 1, hLim (x, t_1)) =
          (-(Real.sign t * Real.sign w₀) / (4 * Real.pi)) *
            ∫ x in (-1 : ℝ)..1, ∫ z in (-1 : ℝ)..1,
              (Real.sqrt (1 + x ^ 2 + z ^ 2))⁻¹ ^ 3 := by
      simp_rw [hinner_eq]
      rw [← integral_Icc_eq_integral_Ioc.symm,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_const_mul]
    rw [houter_eq, integral_unitCubeFace_eq]
    field_simp [Real.pi_ne_zero]
    ring
  simp_rw [hrewrite]; rw [hlim_eq]
  let C : ℝ := 2 * (|Real.sign t| / (4 * Real.pi ^ 2)) * (Real.pi / 2 + 1 / 2) * 1
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
    (Filter.Eventually.of_forall fun n ↦ ?_)
    (Filter.Eventually.of_forall fun n ↦ Filter.Eventually.of_forall fun p ↦ ?_)
    (integrableOn_const (hs := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne))
    (Filter.Eventually.of_forall fun p ↦ ?_)
  · exact (hcont_δ n).aestronglyMeasurable
  · have hδ0 : 0 < δSeq n := (bSeq_bounds n).1
    have hphi_eq : φSc n p.1 p.2 =
        octantPhi t m s₁ s₂ s₃ (δSeq n) (δSeq n * p.1) (δSeq n * p.2) := by
      have hrho_sc : rho3 (δSeq n) (δSeq n * p.1) (δSeq n * p.2) = δSeq n * R p.1 p.2 := by
        rw [rho3_def]; dsimp only [R]
        have hsq : δSeq n ^ 2 + (δSeq n * p.1) ^ 2 + (δSeq n * p.2) ^ 2 =
            δSeq n ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := by ring
        rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ0.le]
      have hR2 : (δSeq n * R p.1 p.2) ^ 2 = δSeq n ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2) := by
        dsimp [R]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      simp only [octantPhi_def, wOct_def, hrho_sc, φSc, wSc, hR2]
      congr 3 <;> ring
    have hR_ge : 1 ≤ R p.1 p.2 := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ R p.1 p.2 := Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1, sq_nonneg p.2])
    have hR_inv : 1 / R p.1 p.2 ^ 3 ≤ 1 := by
      rw [div_le_one (pow_pos (by linarith) 3)]; exact one_le_pow₀ hR_ge
    rw [Real.norm_eq_abs]
    dsimp only [hSeq, C]
    simp only [abs_mul, abs_neg, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2),
      abs_one, abs_of_pos (by positivity : (0 : ℝ) < R p.1 p.2 ^ 3), hphi_eq, ← mul_assoc]
    have hphi := abs_octantPhi_le t m s₁ s₂ s₃ (δSeq n) (δSeq n * p.1) (δSeq n * p.2)
    gcongr
  · have hw_t : Filter.Tendsto (fun n : ℕ ↦ wSc n p.1 p.2) Filter.atTop (nhds w₀) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 - δSeq n ^ 2)) Filter.atTop (nhds 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_δSeq.pow 2)).sqrt
      have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 - (δSeq n * p.1) ^ 2))
          Filter.atTop (nhds 1) := by
        simpa using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_δSeq.mul_const p.1).pow 2)).sqrt
      have h3 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (1 - (δSeq n * p.2) ^ 2))
          Filter.atTop (nhds 1) := by
        simpa using
          ((tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_δSeq.mul_const p.2).pow 2)).sqrt
      simpa [wSc, w₀] using
        (((tendsto_const_nhds.add (h1.const_mul s₁)).add (h2.const_mul s₂)).add (h3.const_mul s₃))
    have hc_pos : 0 < |t| * R p.1 p.2 :=
      mul_pos (abs_pos.mpr ht) (Real.sqrt_pos.mpr (by positivity))
    have hcd_t : Filter.Tendsto (fun n : ℕ ↦ (|t| * R p.1 p.2) * δSeq n)
        Filter.atTop (nhds 0) := by
      simpa using tendsto_δSeq.const_mul (|t| * R p.1 p.2)
    have harctan_t : Filter.Tendsto
        (fun n : ℕ ↦ Real.arctan (wSc n p.1 p.2 / ((|t| * R p.1 p.2) * δSeq n)))
        Filter.atTop (nhds ((Real.pi / 2) * Real.sign w₀)) := by
      rcases lt_trichotomy w₀ 0 with hw_neg | hw_zero | hw_pos
      · have hbot : Filter.Tendsto
            (fun n : ℕ ↦ wSc n p.1 p.2 / ((|t| * R p.1 p.2) * δSeq n))
            Filter.atTop Filter.atBot := by
          rw [Filter.tendsto_atBot]
          intro B
          let M : ℝ := max (-B) 1
          have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          have h1 := hw_t.eventually (eventually_lt_nhds (by linarith : w₀ < w₀ / 2))
          have h2 := hcd_t.eventually (eventually_lt_nhds (div_pos (by linarith : 0 < -w₀ / 2) hM))
          filter_upwards [h1, h2] with n hn1 hn2
          have hcd_pos : 0 < (|t| * R p.1 p.2) * δSeq n := mul_pos hc_pos (bSeq_bounds n).1
          have hle1 : M ≤ (-w₀ / 2) / ((|t| * R p.1 p.2) * δSeq n) := by
            rw [le_div_iff₀ hcd_pos, mul_comm]; exact (lt_div_iff₀ hM).mp hn2 |>.le
          have hle2 : wSc n p.1 p.2 / ((|t| * R p.1 p.2) * δSeq n) ≤
              (w₀ / 2) / ((|t| * R p.1 p.2) * δSeq n) :=
            div_le_div_of_nonneg_right hn1.le hcd_pos.le
          have hB : -M ≤ B := by linarith [le_max_left (-B) 1]
          linarith [show (w₀ / 2) / ((|t| * R p.1 p.2) * δSeq n) =
            -((-w₀ / 2) / ((|t| * R p.1 p.2) * δSeq n)) by ring]
        rw [Real.sign_of_neg hw_neg, mul_neg_one]
        exact (Real.tendsto_arctan_atBot.comp hbot).mono_right nhdsWithin_le_nhds
      · exact False.elim (hw₀ hw_zero)
      · have htop : Filter.Tendsto
            (fun n : ℕ ↦ wSc n p.1 p.2 / ((|t| * R p.1 p.2) * δSeq n))
            Filter.atTop Filter.atTop := by
          rw [Filter.tendsto_atTop]
          intro B
          let M : ℝ := max B 1
          have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          have h1 := hw_t.eventually (eventually_gt_nhds (by linarith : w₀ / 2 < w₀))
          have h2 := hcd_t.eventually (eventually_lt_nhds (div_pos (by linarith : 0 < w₀ / 2) hM))
          filter_upwards [h1, h2] with n hn1 hn2
          have hcd_pos : 0 < (|t| * R p.1 p.2) * δSeq n := mul_pos hc_pos (bSeq_bounds n).1
          have hle1 : M ≤ (w₀ / 2) / ((|t| * R p.1 p.2) * δSeq n) := by
            rw [le_div_iff₀ hcd_pos, mul_comm]; exact (lt_div_iff₀ hM).mp hn2 |>.le
          have hle2 : (w₀ / 2) / ((|t| * R p.1 p.2) * δSeq n) ≤
              wSc n p.1 p.2 / ((|t| * R p.1 p.2) * δSeq n) :=
            div_le_div_of_nonneg_right hn1.le hcd_pos.le
          linarith [le_max_left B 1]
        rw [Real.sign_of_pos hw_pos, mul_one]
        exact (Real.tendsto_arctan_atTop.comp htop).mono_right nhdsWithin_le_nhds
    have hrem_t : Filter.Tendsto
        (fun n : ℕ ↦ ((|t| * R p.1 p.2) * δSeq n * wSc n p.1 p.2) /
          (wSc n p.1 p.2 ^ 2 + t ^ 2 * (δSeq n ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2))))
        Filter.atTop (nhds 0) := by
      have hnum : Filter.Tendsto
          (fun n : ℕ ↦ (|t| * R p.1 p.2) * δSeq n * wSc n p.1 p.2) Filter.atTop (nhds 0) := by
        simpa using hcd_t.mul hw_t
      have hden : Filter.Tendsto
          (fun n : ℕ ↦ wSc n p.1 p.2 ^ 2 + t ^ 2 * (δSeq n ^ 2 * (1 + p.1 ^ 2 + p.2 ^ 2)))
          Filter.atTop (nhds (w₀ ^ 2)) := by
        simpa using (hw_t.pow 2).add
          (((tendsto_δSeq.pow 2).mul_const (1 + p.1 ^ 2 + p.2 ^ 2)).const_mul (t ^ 2))
      have hdiv := hnum.div hden (pow_ne_zero 2 hw₀)
      simpa [Pi.div_def, zero_div] using hdiv
    have hphi_t : Filter.Tendsto (fun n : ℕ ↦ φSc n p.1 p.2) Filter.atTop
        (nhds ((Real.pi / 2) * Real.sign w₀)) := by
      simpa [φSc] using harctan_t.add hrem_t
    convert ((tendsto_const_nhds.mul hphi_t).mul tendsto_const_nhds).const_mul 2 using 2
    simp only [hLim]
    field_simp [Real.pi_ne_zero]

private theorem analyticWindingG0_eq_octant_sign_sum {t m : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ)) :
    analyticWindingG0 t m =
      (1 / 2) * Real.sign t *
        ∑ bx : Bool, ∑ by_ : Bool, ∑ bz : Bool,
          signOctant bx * signOctant by_ * signOctant bz *
            Real.sign (m + signOctant bx + signOctant by_ + signOctant bz) := by
  rw [analyticWindingG0_eq_sum_octants ht hm]
  have hsign_sq (b : Bool) : signOctant b ^ 2 = 1 := by cases b <;> norm_num [signOctant_def]
  have hoct (bx by_ bz : Bool) :
      (∫ ux in (-1 : ℝ)..1, ∫ uy in (-1 : ℝ)..1, ∫ uz in (-1 : ℝ)..1,
        octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz) ux uy uz) =
      (faceFluxXOuterLim t m (signOctant by_) (signOctant bz) +
       faceFluxXOuterLim t m (signOctant bx) (signOctant bz) +
       faceFluxXOuterLim t m (signOctant bx) (signOctant by_)) +
      (1 / 2) * Real.sign t *
        Real.sign (m + signOctant bx + signOctant by_ + signOctant bz) := by
    rw [← octantIntegrand_triple_integral_eq ht hm (hsign_sq bx) (hsign_sq by_) (hsign_sq bz)]
    have ht1 := tendsto_integral_shellSet_octantIntegrand ht hm
      (hsign_sq bx) (hsign_sq by_) (hsign_sq bz)
    have heq (n : ℕ) :
        (∫ u in shellSet (bSeq n) (δSeq n),
          octantIntegrand t m (signOctant bx) (signOctant by_) (signOctant bz) u.1 u.2.1 u.2.2) =
        (faceFluxX t m (signOctant bx) (signOctant by_) (signOctant bz) (bSeq n) +
         faceFluxX t m (signOctant by_) (signOctant bx) (signOctant bz) (bSeq n) +
         faceFluxX t m (signOctant bz) (signOctant bx) (signOctant by_) (bSeq n)) -
        (faceFluxX t m (signOctant bx) (signOctant by_) (signOctant bz) (δSeq n) +
         faceFluxX t m (signOctant by_) (signOctant bx) (signOctant bz) (δSeq n) +
         faceFluxX t m (signOctant bz) (signOctant bx) (signOctant by_) (δSeq n)) := by
      rw [integral_shellSet_eq_fluxDiff ht hm (hsign_sq bx) (hsign_sq by_) (hsign_sq bz)
        (bSeq_bounds n).1 (bSeq_bounds n).2.1 (bSeq_bounds n).2.2,
        faceFluxY_eq, faceFluxZ_eq, faceFluxY_eq, faceFluxZ_eq]
    simp_rw [heq] at ht1
    have hout := ((tendsto_faceFluxX_bSeq (m := m) (s₁ := signOctant bx) (s₂ := signOctant by_)
        (s₃ := signOctant bz) ht).add
      (tendsto_faceFluxX_bSeq (m := m) (s₁ := signOctant by_) (s₂ := signOctant bx)
        (s₃ := signOctant bz) ht)).add
      (tendsto_faceFluxX_bSeq (m := m) (s₁ := signOctant bz) (s₂ := signOctant bx)
        (s₃ := signOctant by_) ht)
    have hin := ((tendsto_faceFluxX_δSeq ht hm (hsign_sq bx) (hsign_sq by_) (hsign_sq bz)).add
      (tendsto_faceFluxX_δSeq ht hm (hsign_sq by_) (hsign_sq bx) (hsign_sq bz))).add
      (tendsto_faceFluxX_δSeq ht hm (hsign_sq bz) (hsign_sq bx) (hsign_sq by_))
    have hlim_eq := tendsto_nhds_unique ht1 (hout.sub hin)
    have hperm1 : m + signOctant by_ + signOctant bx + signOctant bz =
        m + signOctant bx + signOctant by_ + signOctant bz := by ring
    have hperm2 : m + signOctant bz + signOctant bx + signOctant by_ =
        m + signOctant bx + signOctant by_ + signOctant bz := by ring
    rw [hperm1, hperm2] at hlim_eq
    linarith
  simp_rw [hoct]
  simp only [Fintype.sum_bool, signOctant_def, ↓reduceIte, Bool.false_eq_true]
  ring

/-- Closed-form continuum winding number $W_3[g_0] = -2\,\mathrm{sgn}(t)$ in the topological
phase $|m| < 1$ (Section III). -/
theorem analyticWindingG0_eq_of_abs_lt_one {t m : ℝ} (ht : t ≠ 0) (hm : |m| < 1) :
    analyticWindingG0 t m = -2 * Real.sign t := by
  have hm_not : m ∉ ({-3, -1, 1, 3} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases abs_lt.mp hm with ⟨h1, h2⟩
    rintro (rfl | rfl | rfl | rfl) <;> linarith
  rw [analyticWindingG0_eq_octant_sign_sum ht hm_not]
  simp only [Fintype.sum_bool, signOctant_def, ↓reduceIte, Bool.false_eq_true]
  rcases abs_lt.mp hm with ⟨hm1, hm2⟩
  rw [Real.sign_of_pos (by linarith : 0 < m + 1 + 1 + 1),
    Real.sign_of_pos (by linarith : 0 < m + 1 + 1 + -1),
    Real.sign_of_pos (by linarith : 0 < m + 1 + -1 + 1),
    Real.sign_of_neg (by linarith : m + 1 + -1 + -1 < 0),
    Real.sign_of_pos (by linarith : 0 < m + -1 + 1 + 1),
    Real.sign_of_neg (by linarith : m + -1 + 1 + -1 < 0),
    Real.sign_of_neg (by linarith : m + -1 + -1 + 1 < 0),
    Real.sign_of_neg (by linarith : m + -1 + -1 + -1 < 0)]
  ring

/-- Closed-form continuum winding number $W_3[g_0] = \mathrm{sgn}(t)$ in the topological
phases $1 < |m| < 3$ (Section III). -/
theorem analyticWindingG0_eq_of_one_lt_abs_lt_three {t m : ℝ}
    (ht : t ≠ 0) (hm1 : 1 < |m|) (hm3 : |m| < 3) :
    analyticWindingG0 t m = Real.sign t := by
  have hm_not : m ∉ ({-3, -1, 1, 3} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl)
    · norm_num at hm3
    · norm_num at hm1
    · norm_num at hm1
    · norm_num at hm3
  rw [analyticWindingG0_eq_octant_sign_sum ht hm_not]
  simp only [Fintype.sum_bool, signOctant_def, ↓reduceIte, Bool.false_eq_true]
  rcases lt_abs.mp hm1 with hgt1 | hltm1
  · have hlt3 : m < 3 := (abs_lt.mp hm3).2
    rw [Real.sign_of_pos (by linarith : 0 < m + 1 + 1 + 1),
      Real.sign_of_pos (by linarith : 0 < m + 1 + 1 + -1),
      Real.sign_of_pos (by linarith : 0 < m + 1 + -1 + 1),
      Real.sign_of_pos (by linarith : 0 < m + 1 + -1 + -1),
      Real.sign_of_pos (by linarith : 0 < m + -1 + 1 + 1),
      Real.sign_of_pos (by linarith : 0 < m + -1 + 1 + -1),
      Real.sign_of_pos (by linarith : 0 < m + -1 + -1 + 1),
      Real.sign_of_neg (by linarith : m + -1 + -1 + -1 < 0)]
    ring
  · have hgtm3 : -3 < m := (abs_lt.mp hm3).1
    rw [Real.sign_of_pos (by linarith : 0 < m + 1 + 1 + 1),
      Real.sign_of_neg (by linarith : m + 1 + 1 + -1 < 0),
      Real.sign_of_neg (by linarith : m + 1 + -1 + 1 < 0),
      Real.sign_of_neg (by linarith : m + 1 + -1 + -1 < 0),
      Real.sign_of_neg (by linarith : m + -1 + 1 + 1 < 0),
      Real.sign_of_neg (by linarith : m + -1 + 1 + -1 < 0),
      Real.sign_of_neg (by linarith : m + -1 + -1 + 1 < 0),
      Real.sign_of_neg (by linarith : m + -1 + -1 + -1 < 0)]
    ring

/-- Closed-form continuum winding number $W_3[g_0] = 0$ in the trivial insulator phases
$|m| > 3$ (Section III). -/
theorem analyticWindingG0_eq_of_three_lt_abs {t m : ℝ} (ht : t ≠ 0) (hm : 3 < |m|) :
    analyticWindingG0 t m = 0 := by
  have hm_not : m ∉ ({-3, -1, 1, 3} : Set ℝ) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl | rfl | rfl) <;> norm_num at hm
  rw [analyticWindingG0_eq_octant_sign_sum ht hm_not]
  simp only [Fintype.sum_bool, signOctant_def, ↓reduceIte, Bool.false_eq_true]
  rcases lt_abs.mp hm with hgt3 | hltm3
  · rw [Real.sign_of_pos (by linarith : 0 < m + 1 + 1 + 1),
      Real.sign_of_pos (by linarith : 0 < m + 1 + 1 + -1),
      Real.sign_of_pos (by linarith : 0 < m + 1 + -1 + 1),
      Real.sign_of_pos (by linarith : 0 < m + 1 + -1 + -1),
      Real.sign_of_pos (by linarith : 0 < m + -1 + 1 + 1),
      Real.sign_of_pos (by linarith : 0 < m + -1 + 1 + -1),
      Real.sign_of_pos (by linarith : 0 < m + -1 + -1 + 1),
      Real.sign_of_pos (by linarith : 0 < m + -1 + -1 + -1)]
    ring
  · rw [Real.sign_of_neg (by linarith : m + 1 + 1 + 1 < 0),
      Real.sign_of_neg (by linarith : m + 1 + 1 + -1 < 0),
      Real.sign_of_neg (by linarith : m + 1 + -1 + 1 < 0),
      Real.sign_of_neg (by linarith : m + 1 + -1 + -1 < 0),
      Real.sign_of_neg (by linarith : m + -1 + 1 + 1 < 0),
      Real.sign_of_neg (by linarith : m + -1 + 1 + -1 < 0),
      Real.sign_of_neg (by linarith : m + -1 + -1 + 1 < 0),
      Real.sign_of_neg (by linarith : m + -1 + -1 + -1 < 0)]
    ring

/-- Combined phase diagram of the continuum three-dimensional winding number $W_3[g_0]$ away
from the gap-closing masses $m \in \{-3, -1, 1, 3\}$ (Section III). -/
theorem analyticWindingG0_eq {t m : ℝ} (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ)) :
    analyticWindingG0 t m =
      if |m| < 1 then -2 * Real.sign t else if |m| < 3 then Real.sign t else 0 := by
  by_cases h1 : |m| < 1
  · simp only [h1, ↓reduceIte, analyticWindingG0_eq_of_abs_lt_one ht h1]
  · simp only [h1, ↓reduceIte]
    have h1_gt : 1 < |m| := by
      refine lt_of_le_of_ne (not_lt.mp h1) fun heq ↦ hm ?_
      rcases (abs_eq (by norm_num)).mp heq.symm with rfl | rfl <;> simp
    by_cases h3 : |m| < 3
    · simp only [h3, ↓reduceIte, analyticWindingG0_eq_of_one_lt_abs_lt_three ht h1_gt h3]
    · simp only [h3, ↓reduceIte]
      have h3_gt : 3 < |m| := by
        refine lt_of_le_of_ne (not_lt.mp h3) fun heq ↦ hm ?_
        rcases (abs_eq (by norm_num)).mp heq.symm with rfl | rfl <;> simp
      exact analyticWindingG0_eq_of_three_lt_abs ht h3_gt

/-- Brillouin-zone momentum grid sampling $(k_x, k_y, k_z) \in [-\pi, \pi)^3$ for an
$L_x \times L_y \times L_z$ periodic cubic mesh (Section III, e.g., $20 \times 20 \times 20$). -/
noncomputable def latticeMomentum (Lx Ly Lz : ℕ) (v : LatticeVertex Lx Ly Lz) : ℝ × ℝ × ℝ :=
  (-Real.pi + 2 * Real.pi * (v.1.val : ℝ) / Lx,
   -Real.pi + 2 * Real.pi * (v.2.1.val : ℝ) / Ly,
   -Real.pi + 2 * Real.pi * (v.2.2.val : ℝ) / Lz)

theorem latticeMomentum_def (Lx Ly Lz : ℕ) (v : LatticeVertex Lx Ly Lz) :
    latticeMomentum Lx Ly Lz v =
      (-Real.pi + 2 * Real.pi * (v.1.val : ℝ) / Lx,
       -Real.pi + 2 * Real.pi * (v.2.1.val : ℝ) / Ly,
       -Real.pi + 2 * Real.pi * (v.2.2.val : ℝ) / Lz) := by rfl

/-- Existence of a lattice eigenframe field realizing the polar unitary projection of $g_0$ on
any periodic cubic mesh (Section III). -/
theorem exists_vertexEigenframe_modelG0 (L : PeriodicCubicLattice3) {t m : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ)) :
    ∃ E : LatticeVertex L.Lx L.Ly L.Lz → VertexEigenframe 2,
      ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
        let k := latticeMomentum L.Lx L.Ly L.Lz v
        (E v).toMatrix = (polarUnitaryProj (modelG0 t m k.1 k.2.1 k.2.2)
          (isUnit_modelG0 (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)) :
            Matrix (Fin 2) (Fin 2) ℂ) := by
  choose E hE using fun v : LatticeVertex L.Lx L.Ly L.Lz ↦
    let k := latticeMomentum L.Lx L.Ly L.Lz v
    exists_vertexEigenframe_of_unitary
      (polarUnitaryProj (modelG0 t m k.1 k.2.1 k.2.2)
        (isUnit_modelG0 (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)))
  exact ⟨E, hE⟩

/-- Existence of a lattice eigenframe field and smeared cube $\theta$-gaps $\theta_c \in [0, 2\pi)
\setminus I_c$ for the Wilson–Dirac model $g_0$ away from $m \in \{-3, -1, 1, 3\}$
(Section III). -/
theorem exists_eigenframe_thetaGap_modelG0 (L : PeriodicCubicLattice3) {t m : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ)) {β : ℝ} (hβ₀ : 0 < β)
    (hβπ : β < Real.pi / 4) :
    ∃ (E : LatticeVertex L.Lx L.Ly L.Lz → VertexEigenframe 2)
      (θ : LatticeVertex L.Lx L.Ly L.Lz → ℝ),
      (∀ v : LatticeVertex L.Lx L.Ly L.Lz,
        let k := latticeMomentum L.Lx L.Ly L.Lz v
        (E v).toMatrix = (polarUnitaryProj (modelG0 t m k.1 k.2.1 k.2.2)
          (isUnit_modelG0 (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)) :
            Matrix (Fin 2) (Fin 2) ℂ)) ∧
      (∀ c : LatticeVertex L.Lx L.Ly L.Lz,
        θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E β c) ∧
      (∀ (c : LatticeVertex L.Lx L.Ly L.Lz) (d : Fin 2 × Fin 2 × Fin 2),
        HasThetaGap (E (cubeCorner c d)).toMatrix (θ c)) := by
  obtain ⟨E, hE⟩ := exists_vertexEigenframe_modelG0 L ht hm
  choose θ hθ_mem hθ_gap using fun c : LatticeVertex L.Lx L.Ly L.Lz ↦
    exists_thetaGap_notMem_smearedEigenvalueSet E hβ₀ hβπ (by norm_num) c
  exact ⟨E, θ, hE, hθ_mem, hθ_gap⟩

/-- **Discrete Integer Quantization for $g_0$**: for any periodic cubic mesh $L$ (such as
$20 \times 20 \times 20$), polar eigenframe field `E` of $g_0$, and smeared cube $\theta$-gap
choice `θ` avoiding $I_c$, every corner of cube $c$ exhibits a $\theta_c$-gap and the modified
discrete winding number $W_3^{\mathrm{dis}}[g_0]$ is an exact integer (Section III). -/
theorem exists_int_discreteWindingNumber_modelG0 (L : PeriodicCubicLattice3) {t m : ℝ}
    (ht : t ≠ 0) (hm : m ∉ ({-3, -1, 1, 3} : Set ℝ))
    (E : LatticeVertex L.Lx L.Ly L.Lz → VertexEigenframe 2)
    (hE : ∀ v : LatticeVertex L.Lx L.Ly L.Lz,
      let k := latticeMomentum L.Lx L.Ly L.Lz v
      (E v).toMatrix = (polarUnitaryProj (modelG0 t m k.1 k.2.1 k.2.2)
        (isUnit_modelG0 (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)) :
          Matrix (Fin 2) (Fin 2) ℂ))
    {β : ℝ} (hβ₀ : 0 < β) (θ : LatticeVertex L.Lx L.Ly L.Lz → ℝ)
    (hθ : ∀ c : LatticeVertex L.Lx L.Ly L.Lz,
      θ c ∈ Set.Ico 0 (2 * Real.pi) \ smearedEigenvalueSet E β c)
    (hcount : EdgeSortedCountCompatible E θ)
    (hne : ∀ (e : LatticeEdge L.Lx L.Ly L.Lz) (j : Fin 3),
      sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        j (hcount e j) ≠ 0) :
    (∀ (c : LatticeVertex L.Lx L.Ly L.Lz) (d : Fin 2 × Fin 2 × Fin 2),
      let k := latticeMomentum L.Lx L.Ly L.Lz (cubeCorner c d)
      HasThetaGap (polarUnitaryProj (modelG0 t m k.1 k.2.1 k.2.2)
        (isUnit_modelG0 (modelG0NormSq_pos ht hm k.1 k.2.1 k.2.2)) :
          Matrix (Fin 2) (Fin 2) ℂ) (θ c)) ∧
    ∃ n : ℤ, discreteWindingNumber E θ hcount = (n : ℝ) := by
  refine ⟨fun c d ↦ ?_, exists_int_discreteWindingNumber E θ hcount hne⟩
  dsimp only
  have hEcd := hE (cubeCorner c d)
  dsimp only at hEcd
  rw [← hEcd,
    (E (cubeCorner c d)).hasThetaGap_toMatrix_iff_branchArg (hθ c).1.1 (hθ c).1.2]
  intro n heq
  apply (hθ c).2
  rw [mem_smearedEigenvalueSet_iff]
  refine ⟨d, n, (hθ c).1, 0, ?_⟩
  rw [heq]
  simpa using div_pos hβ₀ (by positivity : (0 : ℝ) < 2 * (2 : ℝ))

end Papers.arxiv_2403_05291
