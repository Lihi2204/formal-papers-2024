module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07734.HarmonicPOP
public import Papers.arxiv_2401_07734.SobolevFunctional

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Compactness.Compact

/-!
# Algebraic Sobolev POP, Full Moment Cones, Theorem 2, Remark 1, and Example 5.2.1 (Section 5.2)

Formalization of the optimization theory, full infinite-dimensional moment cones, truncated
moment-SOS hierarchies, Theorem 2, Remark 1, and Example 5.2.1 of Section 5.2 (Algebraic Sobolev
POP) of Didier Henrion and Alessandro Rudi, *Solving Moment and Polynomial Optimization Problems on
Sobolev Spaces*, arXiv:2401.07734v3
(`sobolevmoments-arxiv3.tex`, lines 440–510).

## Source correspondence

* Equivalent formulations and full moment cones (lines 440–469): `algPOPVal`, `algFourierPOPVal`,
  `algProbEllipsoidVal`, `algFourier_attained`, `algPOP_attained`,
  `algPOPVal_eq_algFourierPOPVal`, `algPOPVal_eq_algProbEllipsoidVal`, `fullMomentCone`,
  `fullOuterMomentCone`, `fullOuterMomentConeInf`, `fullInnerMomentCone`,
  `fullInnerMomentConeInf`, `fullInnerMomentCone_subset_fullMomentCone`,
  `fullMomentCone_subset_fullOuterMomentCone`, `fullOuterMomentConeInf_eq_fullMomentCone`,
  `closure_fullInnerMomentConeInf_eq_closure_fullMomentCone`, `isClosed_fullMomentCone_slice`,
  `algPOPVal_eq_fullOuterMomentConeInf_lp`.
* Truncated moment-SOS hierarchies and Theorem 2 (lines 470–489): `algPOPTruncVal`, `algPOPOut`,
  `algPOPInn`, `algPOPOut_le_algPOPTruncVal`, `algPOPTruncVal_le_algPOPInn`,
  `tendsto_algPOPOut_r`, `tendsto_algPOPInn_r`, `tendsto_algPOPTruncVal`,
  `theorem_two_algebraic_momsos`.
* Remark 1 (lines 492–495): `remark1_outer_gt_algPOPVal`, `remark1_inner_lt_algPOPVal`, and
  the complementary bound `algPOPVal_le_algPOPTruncVal` / `algPOPVal_le_algPOPInn` when only the
  harmonic degree is truncated.
* Example 5.2.1 (`\label{sec:example-algebraic-pop}`, lines 497–510, on supercritical `m ≥ 1`):
  `exampleAlgL`, `exampleAlgP`, `exampleAlgMin`, `functionalMoment_exampleAlgL`,
  `algSobolevObj_exampleAlg`, `exampleAlg_exact_relaxation`.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2401_07734

/-! ### Private Auxiliary Helpers -/

section PrivateHelpers

private lemma zero_mem_fourierEllipsoidReal_alg (n m : ℕ) :
    (0 : LpReal n) ∈ fourierEllipsoidReal n m := by
  rw [fourierEllipsoidReal_eq_diagWeightOpReal_image]; exact ⟨0, by simp, map_zero _⟩

private lemma fourierTransformReal_mem_fourierEllipsoidReal_alg {n m : ℕ}
    {f : TorusSobolevReal n m} (hf : f ∈ sobolevBallReal n m) :
    fourierTransformReal n m f ∈ fourierEllipsoidReal n m := by
  rw [fourierEllipsoidReal_eq_diagWeightOpReal_image]
  refine ⟨(invFourierDiagEquivReal n m).symm f,
    by simpa [Metric.mem_closedBall, dist_zero_right] using mem_sobolevBallReal_iff.1 hf,
    by rw [← fourierTransformReal_invFourierDiagEquivReal, LinearIsometryEquiv.apply_symm_apply]⟩

private lemma norm_fourierMonomial_le_alg {n m : ℕ} (a : Multiset (Fin n → ℤ))
    {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    ‖fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ≤ 1 := by
  have hcE := mem_fourierEllipsoidReal_iff.1 hc
  induction a using Multiset.induction_on with
  | empty => simp
  | cons v a ih =>
    rw [fourierMonomial_cons, norm_mul]
    have hv : ‖(c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) v‖ ≤ 1 :=
      (fourierEllipsoid_subset_hilbertBox hcE v).trans
        (Real.rpow_le_one_of_one_le_of_nonpos (one_le_sobolevWeight n m v) (by norm_num))
    exact (mul_le_mul hv ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma norm_evalFourierPoly_le_alg {n m : ℕ} (p : SobolevPoly n) {c : LpReal n}
    (hc : c ∈ fourierEllipsoidReal n m) :
    ‖evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ≤ ∑ a ∈ p.support, ‖p a‖ := by
  rw [evalFourierPoly_def, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_fourierMonomial_le_alg a hc)

private lemma integrableOn_algFourierObj {n m l : ℕ}
    (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
    (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ))
    (a : Fin l → Fin n → ℕ) (hm : n + 2 * maxDerivOrder a < 2 * m)
    (ν : Measure (LpReal n)) [IsFiniteMeasure (ν.restrict (fourierEllipsoidReal n m))] :
    IntegrableOn (algFourierObj L P a hm) (fourierEllipsoidReal n m) ν := by
  obtain ⟨M, hM⟩ := algSobolevObj_bddOn_sobolevBallReal L P a hm
  refine Integrable.of_bound
    ((continuousOn_algFourierObj L P a hm).aestronglyMeasurable
      (measurableSet_fourierEllipsoidReal n m)) M ?_
  filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
  rw [Real.norm_eq_abs, algFourierObj_def]
  exact hM (invFourierEllipsoidReal n m c) (invFourierEllipsoidReal_mem_sobolevBallReal hc)

private lemma fourierMomentReal_zero_eq_mass {n m : ℕ} (ν : Measure (LpReal n)) :
    fourierMomentReal m ν 0 = (ν.real (fourierEllipsoidReal n m) : ℂ) := by
  rw [fourierMomentReal_def]; simp [fourierMonomial_zero, Complex.real_smul]

private lemma measure_real_fourierEllipsoidReal_eq_one {n m : ℕ} (ν : Measure (LpReal n))
    [IsProbabilityMeasure ν] (hsupp : ν (fourierEllipsoidReal n m)ᶜ = 0) :
    ν.real (fourierEllipsoidReal n m) = 1 := by
  have h1 : (ν.restrict (fourierEllipsoidReal n m)).real Set.univ = 1 := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]; simp [Measure.real]
  simpa [Measure.real] using h1

private lemma dirac_compl_fourierEllipsoidReal {n m : ℕ} {c : LpReal n}
    (hc : c ∈ fourierEllipsoidReal n m) :
    (Measure.dirac c) (fourierEllipsoidReal n m)ᶜ = 0 := by
  rw [Measure.dirac_apply' _ (measurableSet_fourierEllipsoidReal n m).compl]
  simp [Set.indicator_of_notMem, hc]

private lemma rieszEval_re_fourierMomentReal_eq_integral {n m : ℕ} (ν : Measure (LpReal n))
    [IsFiniteMeasure (ν.restrict (fourierEllipsoidReal n m))] {p : SobolevPoly n}
    (hpH : IsHermitianPoly p) :
    (rieszEval (fourierMomentReal m ν) p).re =
      ∫ c in fourierEllipsoidReal n m, evalRealPoly p c ∂ν := by
  have heq : (fun c : LpReal n ↦ evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) =
      fun c ↦ (evalRealPoly p c : ℂ) := funext fun c ↦ (hpH.ofReal_evalRealPoly c).symm
  rw [rieszEval_fourierMomentReal, heq, integral_complex_ofReal, Complex.ofReal_re]

private lemma rieszEval_fourierMomentReal_re_nonneg_alg {n m : ℕ} (ν : Measure (LpReal n))
    [IsFiniteMeasure (ν.restrict (fourierEllipsoidReal n m))] {p : SobolevPoly n}
    (hpH : IsHermitianPoly p) (hpnn : ∀ c ∈ fourierEllipsoidReal n m, 0 ≤ evalRealPoly p c) :
    0 ≤ (rieszEval (fourierMomentReal m ν) p).re := by
  rw [rieszEval_re_fourierMomentReal_eq_integral ν hpH]
  exact setIntegral_nonneg (measurableSet_fourierEllipsoidReal n m) hpnn

private lemma isProbabilityMeasure_of_fourierMomentReal_zero {n m : ℕ} {ν : Measure (LpReal n)}
    (hfin : IsFiniteMeasure ν) (hsupp : ν (fourierEllipsoidReal n m)ᶜ = 0)
    (h0 : fourierMomentReal m ν 0 = 1) : IsProbabilityMeasure ν := by
  have : IsFiniteMeasure ν := hfin
  rw [fourierMomentReal_zero_eq_mass] at h0
  have hreal : ν.real (fourierEllipsoidReal n m) = 1 := by simpa using congrArg Complex.re h0
  have huniv : ν.real Set.univ = 1 := by
    have h1 : (ν.restrict (fourierEllipsoidReal n m)).real Set.univ = ν.real Set.univ := by
      rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]
    rw [← h1]; simpa [Measure.real] using hreal
  refine ⟨?_⟩; rw [Measure.real] at huniv; exact (ENNReal.toReal_eq_one_iff (ν Set.univ)).1 huniv

private lemma mFourier_zero_pt {n : ℕ} (a : Fin n → ℤ) :
    UnitAddTorus.mFourier a (0 : UnitAddTorus (Fin n)) = 1 := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk]
  have hzero : (0 : UnitAddTorus (Fin n)) = fun _ ↦ ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    funext i; rfl
  rw [hzero]; simp

private lemma fourierMonomial_replicate_zero {n : ℕ} (k : ℕ)
    (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    fourierMonomial (Multiset.replicate k (0 : Fin n → ℤ)) c = (c 0) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Multiset.replicate_succ, fourierMonomial_cons, ih, pow_succ']

private lemma modeBoxInt_one_zero : modeBoxInt 1 0 = {0} := by
  ext v; simp only [mem_modeBoxInt_iff, Finset.mem_singleton]
  exact ⟨fun h ↦ funext fun i ↦ Int.natAbs_eq_zero.1 (Nat.le_zero.1 (h i)), by rintro rfl i; simp⟩

end PrivateHelpers

/-! ### 1. Equivalent Formulations and Full Moment Cones (lines 440–469) -/

section EquivalentFormulationsAndFullCones

section AlgValues
variable {n m l : ℕ}
  (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
  (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ))
  (a : Fin l → Fin n → ℕ)
  (hm : n + 2 * maxDerivOrder a < 2 * m)

/-- Optimal value `p^* = inf_{f ∈ B_ℝ} L(P(f, D^{a_1} f, ..., D^{a_l} f))` of the algebraic
Sobolev POP (Section 5.2, `\eqref{aspop}`). -/
def algPOPVal : ℝ :=
  sInf (algSobolevObj L P a hm '' sobolevBallReal n m)
theorem algPOPVal_def :
    algPOPVal L P a hm = sInf (algSobolevObj L P a hm '' sobolevBallReal n m) := by rfl

/-- Equivalent algebraic Fourier POP value `inf_{c ∈ E_ℝ} q(c)` on the real Fourier ellipsoid
(line 442). -/
def algFourierPOPVal : ℝ :=
  sInf (algFourierObj L P a hm '' fourierEllipsoidReal n m)
theorem algFourierPOPVal_def :
    algFourierPOPVal L P a hm = sInf (algFourierObj L P a hm '' fourierEllipsoidReal n m) := by rfl

/-- Equivalent infinite-dimensional linear relaxation over probability measures `P(E_ℝ)` on the
real Fourier ellipsoid (line 447). -/
def algProbEllipsoidVal : ℝ :=
  sInf {t : ℝ | ∃ ν : Measure (LpReal n), IsProbabilityMeasure ν ∧
    ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
    t = ∫ c in fourierEllipsoidReal n m, algFourierObj L P a hm c ∂ν}
theorem algProbEllipsoidVal_def :
    algProbEllipsoidVal L P a hm =
      sInf {t : ℝ | ∃ ν : Measure (LpReal n), IsProbabilityMeasure ν ∧
        ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
        t = ∫ c in fourierEllipsoidReal n m, algFourierObj L P a hm c ∂ν} := by rfl

/-- Attainment of the algebraic Fourier POP minimum on the compact real Fourier ellipsoid
`fourierEllipsoidReal n m` (supercriticality `n + 2 * s < 2 * m` implies `1 ≤ m`). -/
theorem algFourier_attained :
    ∃ c₀ ∈ fourierEllipsoidReal n m,
      ∀ c ∈ fourierEllipsoidReal n m,
        algFourierObj L P a hm c₀ ≤ algFourierObj L P a hm c := by
  have hm1 : 1 ≤ m := by omega
  obtain ⟨c₀, hc₀, hc₀min⟩ := (isCompact_fourierEllipsoidReal n hm1).exists_isMinOn
    ⟨0, zero_mem_fourierEllipsoidReal_alg n m⟩ (continuousOn_algFourierObj L P a hm)
  exact ⟨c₀, hc₀, fun c hc ↦ hc₀min hc⟩

/-- Attainment of the algebraic Sobolev POP minimum on `sobolevBallReal n m`. -/
theorem algPOP_attained :
    ∃ f₀ ∈ sobolevBallReal n m,
      ∀ f ∈ sobolevBallReal n m,
        algSobolevObj L P a hm f₀ ≤ algSobolevObj L P a hm f := by
  obtain ⟨c₀, hc₀, hc₀min⟩ := algFourier_attained L P a hm
  refine ⟨invFourierEllipsoidReal n m c₀, invFourierEllipsoidReal_mem_sobolevBallReal hc₀,
    fun f hf ↦ ?_⟩
  rw [← algFourierObj_def L P a hm c₀, ← algFourierObj_fourierTransformReal L P a hm hf]
  exact hc₀min (fourierTransformReal n m f) (fourierTransformReal_mem_fourierEllipsoidReal_alg hf)

/-- Exact equality of the algebraic Sobolev POP and algebraic Fourier POP values (line 442). -/
theorem algPOPVal_eq_algFourierPOPVal :
    algPOPVal L P a hm = algFourierPOPVal L P a hm := by
  rw [algPOPVal_def, algFourierPOPVal_def]; congr 1; ext t; constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fourierTransformReal n m f, fourierTransformReal_mem_fourierEllipsoidReal_alg hf,
      algFourierObj_fourierTransformReal L P a hm hf⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨invFourierEllipsoidReal n m c, invFourierEllipsoidReal_mem_sobolevBallReal hc,
      (algFourierObj_def L P a hm c).symm⟩

/-- Exact equality of the algebraic Sobolev POP and probability-measure relaxation on `P(E_ℝ)`
(line 447). -/
theorem algPOPVal_eq_algProbEllipsoidVal :
    algPOPVal L P a hm = algProbEllipsoidVal L P a hm := by
  rw [algPOPVal_eq_algFourierPOPVal]
  obtain ⟨c₀, hc₀, hc₀min⟩ := algFourier_attained L P a hm
  have hleast_f : IsLeast (algFourierObj L P a hm '' fourierEllipsoidReal n m)
      (algFourierObj L P a hm c₀) :=
    ⟨⟨c₀, hc₀, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact hc₀min c hc⟩
  have hleast_prob : IsLeast
      {t : ℝ | ∃ ν : Measure (LpReal n), IsProbabilityMeasure ν ∧
        ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
        t = ∫ c in fourierEllipsoidReal n m, algFourierObj L P a hm c ∂ν}
      (algFourierObj L P a hm c₀) := by
    refine ⟨?_, ?_⟩
    · have hsupp := dirac_compl_fourierEllipsoidReal hc₀
      refine ⟨Measure.dirac c₀, inferInstance, hsupp, ?_⟩
      rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp), integral_dirac]
    · rintro _ ⟨ν, hprob, hsupp, rfl⟩
      have : IsProbabilityMeasure ν := hprob
      calc algFourierObj L P a hm c₀
          = ∫ _ in fourierEllipsoidReal n m, algFourierObj L P a hm c₀ ∂ν := by
            rw [setIntegral_const, smul_eq_mul,
              measure_real_fourierEllipsoidReal_eq_one ν hsupp, one_mul]
        _ ≤ ∫ c in fourierEllipsoidReal n m, algFourierObj L P a hm c ∂ν := by
            refine integral_mono_ae (integrable_const _) (integrableOn_algFourierObj L P a hm ν) ?_
            filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
            exact hc₀min c hc
  rw [algFourierPOPVal_def, algProbEllipsoidVal_def, hleast_f.csInf_eq, hleast_prob.csInf_eq]

end AlgValues

section FullMomentCones

/-- Full infinite-dimensional moment cone `C(ℤⁿ)` of finite Borel measures supported on
`fourierEllipsoidReal n m` (line 455). -/
def fullMomentCone (n m : ℕ) : Set (Multiset (Fin n → ℤ) → ℂ) :=
  {y | ∃ ν : Measure (LpReal n), IsFiniteMeasure ν ∧
    ν (fourierEllipsoidReal n m)ᶜ = 0 ∧ y = fourierMomentReal m ν}
theorem fullMomentCone_def (n m : ℕ) :
    fullMomentCone n m = {y | ∃ ν : Measure (LpReal n), IsFiniteMeasure ν ∧
      ν (fourierEllipsoidReal n m)ᶜ = 0 ∧ y = fourierMomentReal m ν} := by rfl
@[simp] theorem mem_fullMomentCone_iff {n m : ℕ} {y : Multiset (Fin n → ℤ) → ℂ} :
    y ∈ fullMomentCone n m ↔ ∃ ν : Measure (LpReal n), IsFiniteMeasure ν ∧
      ν (fourierEllipsoidReal n m)ᶜ = 0 ∧ y = fourierMomentReal m ν := Iff.rfl

/-- Full outer moment cone approximation `C^{out}_{r,ρ}(ℤⁿ)` (line 461). -/
def fullOuterMomentCone (n m r ρ : ℕ) : Set (Multiset (Fin n → ℤ) → ℂ) :=
  {y | IsHermitianSeq y ∧ ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re}
theorem fullOuterMomentCone_def (n m r ρ : ℕ) :
    fullOuterMomentCone n m r ρ =
      {y | IsHermitianSeq y ∧ ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re} := by rfl
@[simp] theorem mem_fullOuterMomentCone_iff {n m r ρ : ℕ} {y : Multiset (Fin n → ℤ) → ℂ} :
    y ∈ fullOuterMomentCone n m r ρ ↔
      IsHermitianSeq y ∧ ∀ p ∈ quadModule n m r ρ, 0 ≤ (rieszEval y p).re := Iff.rfl

/-- Asymptotic full outer moment cone `C^{out}_{∞,∞}(ℤⁿ)` defined by `Q_{∞,∞}` (line 468). -/
def fullOuterMomentConeInf (n m : ℕ) : Set (Multiset (Fin n → ℤ) → ℂ) :=
  {y | IsHermitianSeq y ∧ ∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re}
theorem fullOuterMomentConeInf_def (n m : ℕ) :
    fullOuterMomentConeInf n m =
      {y | IsHermitianSeq y ∧ ∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re} := by rfl
@[simp] theorem mem_fullOuterMomentConeInf_iff {n m : ℕ} {y : Multiset (Fin n → ℤ) → ℂ} :
    y ∈ fullOuterMomentConeInf n m ↔
      IsHermitianSeq y ∧ ∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re := Iff.rfl

/-- Full inner moment cone approximation `C^{inn}_{r,ρ}(ℤⁿ)` relative to `γ` (line 465). -/
def fullInnerMomentCone (n m r ρ : ℕ) (γ : Measure (LpReal n)) :
    Set (Multiset (Fin n → ℤ) → ℂ) :=
  {y | ∃ p ∈ quadModule n m r ρ, ∀ a,
    y a = ∫ c in fourierEllipsoidReal n m,
      fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * (evalRealPoly p c : ℂ) ∂γ}
theorem fullInnerMomentCone_def (n m r ρ : ℕ) (γ : Measure (LpReal n)) :
    fullInnerMomentCone n m r ρ γ =
      {y | ∃ p ∈ quadModule n m r ρ, ∀ a,
        y a = ∫ c in fourierEllipsoidReal n m,
          fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * (evalRealPoly p c : ℂ) ∂γ} := by
  rfl
@[simp] theorem mem_fullInnerMomentCone_iff {n m r ρ : ℕ} {γ : Measure (LpReal n)}
    {y : Multiset (Fin n → ℤ) → ℂ} :
    y ∈ fullInnerMomentCone n m r ρ γ ↔
      ∃ p ∈ quadModule n m r ρ, ∀ a,
        y a = ∫ c in fourierEllipsoidReal n m,
          fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * (evalRealPoly p c : ℂ) ∂γ :=
  Iff.rfl

/-- Asymptotic full inner moment cone `C^{inn}_{∞,∞}(ℤⁿ) = ⋃_{r,ρ} C^{inn}_{r,ρ}(ℤⁿ)`
(line 468). -/
def fullInnerMomentConeInf (n m : ℕ) (γ : Measure (LpReal n)) :
    Set (Multiset (Fin n → ℤ) → ℂ) :=
  ⋃ r, ⋃ ρ, fullInnerMomentCone n m r ρ γ
theorem fullInnerMomentConeInf_def (n m : ℕ) (γ : Measure (LpReal n)) :
    fullInnerMomentConeInf n m γ = ⋃ r, ⋃ ρ, fullInnerMomentCone n m r ρ γ := by rfl
@[simp] theorem mem_fullInnerMomentConeInf_iff {n m : ℕ} {γ : Measure (LpReal n)}
    {y : Multiset (Fin n → ℤ) → ℂ} :
    y ∈ fullInnerMomentConeInf n m γ ↔ ∃ r ρ, y ∈ fullInnerMomentCone n m r ρ γ := by
  simp [fullInnerMomentConeInf_def]

/-- Full inner cone inclusion `C^{inn}_{r,ρ}(ℤⁿ) ⊆ C(ℤⁿ)` (line 467). -/
theorem fullInnerMomentCone_subset_fullMomentCone (n m r ρ : ℕ) (γ : Measure (LpReal n))
    [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))] :
    fullInnerMomentCone n m r ρ γ ⊆ fullMomentCone n m := by
  rintro y ⟨p, hp, hy⟩
  let γE := γ.restrict (fourierEllipsoidReal n m)
  let dens : LpReal n → ℝ≥0∞ := fun c ↦ ENNReal.ofReal (evalRealPoly p c)
  let ν : Measure (LpReal n) := γE.withDensity dens
  have hmeas_d : Measurable dens :=
    ENNReal.measurable_ofReal.comp (continuous_evalRealPoly p).measurable
  have hfin : IsFiniteMeasure ν := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal (∑ a ∈ p.support, ‖p a‖)) ?_).trans_lt
      (by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
    filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
    dsimp only [dens]
    rw [evalRealPoly_def]
    exact ENNReal.ofReal_le_ofReal
      ((Complex.re_le_norm _).trans (norm_evalFourierPoly_le_alg p hc))⟩
  have hsupp : ν (fourierEllipsoidReal n m)ᶜ = 0 := by
    rw [withDensity_apply _ (measurableSet_fourierEllipsoidReal n m).compl]
    have hzero : γE (fourierEllipsoidReal n m)ᶜ = 0 := by
      simp [γE, Measure.restrict_apply (measurableSet_fourierEllipsoidReal n m).compl]
    simp [Measure.restrict_eq_zero.2 hzero]
  refine ⟨ν, hfin, hsupp, funext fun a ↦ ?_⟩
  rw [hy a, fourierMomentReal_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp),
    integral_withDensity_eq_integral_toReal_smul hmeas_d
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
  rw [ENNReal.toReal_ofReal (evalRealPoly_nonneg_of_mem_quadModule hp hc), Complex.real_smul,
    mul_comm]

theorem fullInnerMomentConeInf_subset_fullMomentCone (n m : ℕ) (γ : Measure (LpReal n))
    [IsFiniteMeasure (γ.restrict (fourierEllipsoidReal n m))] :
    fullInnerMomentConeInf n m γ ⊆ fullMomentCone n m := fun _ hy ↦ by
  rcases mem_fullInnerMomentConeInf_iff.1 hy with ⟨r, ρ, hy'⟩
  exact fullInnerMomentCone_subset_fullMomentCone n m r ρ γ hy'

/-- Full outer cone inclusion `C(ℤⁿ) ⊆ C^{out}_{r,ρ}(ℤⁿ)` (line 467). -/
theorem fullMomentCone_subset_fullOuterMomentCone (n m r ρ : ℕ) :
    fullMomentCone n m ⊆ fullOuterMomentCone n m r ρ := by
  rintro y ⟨ν, hfin, _, rfl⟩; have : IsFiniteMeasure ν := hfin
  exact ⟨isHermitianSeq_fourierMomentReal m ν, fun _ hp ↦
    rieszEval_fourierMomentReal_re_nonneg_alg ν (isHermitianPoly_of_mem_quadModule hp)
      fun _ hc ↦ evalRealPoly_nonneg_of_mem_quadModule hp hc⟩

/-- Exact full outer asymptotic characterization `C^{out}_{∞,∞}(ℤⁿ) = C(ℤⁿ)` for `1 ≤ m`
(line 468), directly via the infinite-dimensional Riesz–Haviland theorem on `E_ℝ`. -/
theorem fullOuterMomentConeInf_eq_fullMomentCone {n m : ℕ} (hm : 1 ≤ m) :
    fullOuterMomentConeInf n m = fullMomentCone n m := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨hyH, hyQ⟩
    obtain ⟨ν, hfin, hsupp, hmom⟩ := exists_measure_of_nonneg_quadModuleInf hm hyH hyQ
    exact ⟨ν, hfin, hsupp, funext hmom⟩
  · rintro y ⟨ν, hfin, _, rfl⟩; have : IsFiniteMeasure ν := hfin
    exact ⟨isHermitianSeq_fourierMomentReal m ν, fun _ hp ↦
      rieszEval_fourierMomentReal_re_nonneg_alg ν (isHermitianPoly_of_mem_quadModuleInf hp)
        fun _ hc ↦ evalRealPoly_nonneg_of_mem_quadModuleInf hp hc⟩

/-- Closedness of `fullOuterMomentConeInf n m` in the product topology on
`Multiset (Fin n → ℤ) → ℂ`. -/
theorem isClosed_fullOuterMomentConeInf (n m : ℕ) :
    IsClosed (fullOuterMomentConeInf n m) := by
  have h1 : IsClosed {y : Multiset (Fin n → ℤ) → ℂ | IsHermitianSeq y} := by
    have heq : {y : Multiset (Fin n → ℤ) → ℂ | IsHermitianSeq y} =
        ⋂ a : Multiset (Fin n → ℤ), {y | y (a.map Neg.neg) = starRingEnd ℂ (y a)} := by
      ext y; simp
    rw [heq]
    exact isClosed_iInter fun a ↦ isClosed_eq (continuous_apply _)
      (Complex.continuous_conj.comp (continuous_apply a))
  have h2 : IsClosed {y : Multiset (Fin n → ℤ) → ℂ |
      ∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re} := by
    have heq : {y : Multiset (Fin n → ℤ) → ℂ |
          ∀ p ∈ quadModuleInf n m, 0 ≤ (rieszEval y p).re} =
        ⋂ p : SobolevPoly n, ⋂ (_ : p ∈ quadModuleInf n m), {y | 0 ≤ (rieszEval y p).re} := by
      ext y; simp
    rw [heq]
    refine isClosed_iInter fun p ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const ?_
    have hfun : (fun y : Multiset (Fin n → ℤ) → ℂ ↦ (rieszEval y p).re) =
        fun y ↦ (∑ a ∈ p.support, p a * y a).re := funext fun y ↦ by rw [rieszEval_def, Finsupp.sum]
    rw [hfun]
    exact Complex.continuous_re.comp <|
      continuous_finsetSum p.support fun a _ ↦ continuous_const.mul (continuous_apply a)
  exact h1.inter h2

/-- Closedness of the full moment cone `C(ℤⁿ)` in the product topology for `1 ≤ m`. -/
theorem isClosed_fullMomentCone {n m : ℕ} (hm : 1 ≤ m) : IsClosed (fullMomentCone n m) := by
  rw [← fullOuterMomentConeInf_eq_fullMomentCone hm]; exact isClosed_fullOuterMomentConeInf n m

/-- Closedness of the normalized probability slice `{y ∈ C(ℤⁿ) | y 0 = 1}` in the product
topology for `1 ≤ m`. -/
theorem isClosed_fullMomentCone_slice {n m : ℕ} (hm : 1 ≤ m) :
    IsClosed {y ∈ fullMomentCone n m | y 0 = 1} :=
  (isClosed_fullMomentCone hm).inter (isClosed_eq (continuous_apply 0) continuous_const)

/-- Full inner cone density `\overline{C^{inn}_{∞,∞}(ℤⁿ)} = \overline{C(ℤⁿ)}` in the product
topology on `Multiset (Fin n → ℤ) → ℂ` for any full-support reference measure `γ` (line 468). -/
theorem closure_fullInnerMomentConeInf_eq_closure_fullMomentCone {n m : ℕ}
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ) :
    closure (fullInnerMomentConeInf n m γ) = closure (fullMomentCone n m) := by
  have : IsFiniteMeasure γ := (hasFullSupportOnEllipsoid_iff.1 hγ).1
  refine Set.Subset.antisymm (closure_mono (fullInnerMomentConeInf_subset_fullMomentCone n m γ))
    (closure_minimal ?_ isClosed_closure)
  intro y hy; rw [mem_closure_iff_nhds]; intro U hU
  rw [nhds_pi, Filter.mem_pi'] at hU; rcases hU with ⟨I, t, ht, hIt⟩
  let N := I.card
  let A : Fin N → Multiset (Fin n → ℤ) := fun i ↦ (I.equivFin.symm i : Multiset (Fin n → ℤ))
  have hv_mem : (fun i : Fin N ↦ y (A i)) ∈ sobolevMomentConeReal n m N A := by
    rcases mem_fullMomentCone_iff.1 hy with ⟨ν, hfin, hsupp, rfl⟩
    rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
    exact ⟨ν, hfin, hsupp, fun _ ↦ rfl⟩
  have hv_cl : (fun i : Fin N ↦ y (A i)) ∈ closure (innerMomentConeInf n m N γ A) := by
    rw [closure_innerMomentConeInf_eq_closure_sobolevMomentConeReal hγ A]
    exact subset_closure hv_mem
  have hV_nhds : {w : Fin N → ℂ | ∀ i, w i ∈ t (A i)} ∈ 𝓝 (fun i : Fin N ↦ y (A i)) := by
    rw [nhds_pi, Filter.mem_pi']
    exact ⟨Finset.univ, fun i ↦ t (A i), fun i ↦ ht (A i), fun w hw i ↦ hw i (Finset.mem_univ i)⟩
  obtain ⟨w, hwV, hwI⟩ := mem_closure_iff_nhds.1 hv_cl _ hV_nhds
  rcases mem_innerMomentConeInf_iff.1 hwI with ⟨r, ρ, hw_r⟩
  rcases mem_innerMomentCone_iff.1 hw_r with ⟨p, hp, hwp⟩
  let y' : Multiset (Fin n → ℤ) → ℂ := fun a ↦
    ∫ c in fourierEllipsoidReal n m,
      fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * (evalRealPoly p c : ℂ) ∂γ
  refine ⟨y', hIt ?_, mem_fullInnerMomentConeInf_iff.2 ⟨r, ρ, p, hp, fun _ ↦ rfl⟩⟩
  intro a ha
  let i : Fin N := I.equivFin ⟨a, ha⟩
  have hAi : A i = a := by simp [A, i]
  have hy'_eq : y' a = w i := by
    rw [← hAi, hwp i]; refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
    dsimp only; rw [(isHermitianPoly_of_mem_quadModule hp).ofReal_evalRealPoly c]
  rw [hy'_eq, ← hAi]; exact hwV i

/-- Exact full asymptotic characterization `\overline{C^{inn}_{∞,∞}(ℤⁿ)} = C(ℤⁿ)` for `1 ≤ m`
(line 468). -/
theorem closure_fullInnerMomentConeInf_eq_fullMomentCone {n m : ℕ} (hm : 1 ≤ m)
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ) :
    closure (fullInnerMomentConeInf n m γ) = fullMomentCone n m := by
  rw [closure_fullInnerMomentConeInf_eq_closure_fullMomentCone hγ,
    (isClosed_fullMomentCone hm).closure_eq]

end FullMomentCones

end EquivalentFormulationsAndFullCones

/-! ### 2. Truncated Moment-SOS Hierarchies and Theorem 2 (lines 470–489) -/

section TruncatedHierarchiesAndTheorem2

section Definitions
variable {n l : ℕ} (m : ℕ)
  (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
  (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ))
  (a : Fin l → Fin n → ℕ)

/-- Harmonically truncated algebraic Sobolev POP value `p^*_ρ` associated with
`algTruncPoly L P a ρ` (line 472). -/
def algPOPTruncVal (ρ : ℕ) : ℝ := harmonicPOPVal n m (algTruncPoly L P a ρ)
theorem algPOPTruncVal_def (ρ : ℕ) :
    algPOPTruncVal m L P a ρ = harmonicPOPVal n m (algTruncPoly L P a ρ) := by rfl

/-- Outer moment-SOS hierarchy value `p^{out}_{r,ρ}` for the algebraic Sobolev POP (line 477). -/
def algPOPOut (r ρ : ℕ) : ℝ := harmonicPOPOut n m r ρ (algTruncPoly L P a ρ)
theorem algPOPOut_def (r ρ : ℕ) :
    algPOPOut m L P a r ρ = harmonicPOPOut n m r ρ (algTruncPoly L P a ρ) := by rfl

/-- Inner moment-SOS hierarchy value `p^{inn}_{r,ρ}` for the algebraic Sobolev POP relative to
reference measure `γ` (line 481). -/
def algPOPInn (r ρ : ℕ) (γ : Measure (LpReal n)) : ℝ :=
  harmonicPOPInn n m r ρ γ (algTruncPoly L P a ρ)
theorem algPOPInn_def (r ρ : ℕ) (γ : Measure (LpReal n)) :
    algPOPInn m L P a r ρ γ = harmonicPOPInn n m r ρ γ (algTruncPoly L P a ρ) := by rfl

end Definitions

section EquivalenceWithFullAndIndexCones

/-- Equivalence between `harmonicPOPOut n m r ρ p` and minimizing `(rieszEval y p).re` over the
normalized full outer moment cone `{y ∈ fullOuterMomentCone n m r ρ | y 0 = 1}`. -/
theorem harmonicPOPOut_eq_sInf_fullOuterMomentCone {n m r ρ : ℕ} (p : SobolevPoly n) :
    harmonicPOPOut n m r ρ p =
      sInf {t : ℝ | ∃ y ∈ fullOuterMomentCone n m r ρ, y 0 = 1 ∧ t = (rieszEval y p).re} := by
  rw [harmonicPOPOut_def]; congr 1; ext t; constructor
  · rintro ⟨v, hv, rfl⟩
    rcases mem_outerMomentSlice_iff.1 hv with ⟨hvC, hv1⟩
    rcases mem_outerMomentCone_iff.1 hvC with ⟨y, hyH, hyQ, hvy⟩
    refine ⟨y, ⟨hyH, hyQ⟩, ?_, ?_⟩
    · have h0 := hvy (polyIndexZero p); rw [hv1, polyIndexTuple_polyIndexZero] at h0; exact h0.symm
    · have hv_eq : v = fun i ↦ y (polyIndexTuple p i) := funext hvy
      rw [hv_eq, polyLinearObj_eq_rieszEval_re (polyIndexTuple_injective p)
        (support_subset_image_polyIndexTuple p)]
  · rintro ⟨y, ⟨hyH, hyQ⟩, hy0, rfl⟩
    refine ⟨fun i ↦ y (polyIndexTuple p i),
      mem_outerMomentSlice_iff.2 ⟨mem_outerMomentCone_iff.2 ⟨y, hyH, hyQ, fun _ ↦ rfl⟩,
        by rw [polyIndexTuple_polyIndexZero, hy0]⟩,
      polyLinearObj_eq_rieszEval_re (polyIndexTuple_injective p)
        (support_subset_image_polyIndexTuple p) y⟩

/-- Independence of `harmonicPOPOut` from the chosen injective index tuple `A` covering
`p.support` and containing `0` (matching the `A_{r,ρ}`-indexed outer LP of line 477). -/
theorem harmonicPOPOut_eq_sInf_outerMomentSlice {n m N r ρ : ℕ} {p : SobolevPoly n}
    {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N} (hA : Function.Injective A)
    (hi₀ : A i₀ = 0) (hsupp : p.support ⊆ Finset.image A Finset.univ) :
    harmonicPOPOut n m r ρ p = sInf (polyLinearObj p A '' outerMomentSlice n m N r ρ A i₀) := by
  rw [harmonicPOPOut_eq_sInf_fullOuterMomentCone]; congr 1; ext t; constructor
  · rintro ⟨y, ⟨hyH, hyQ⟩, hy0, rfl⟩
    refine ⟨fun i ↦ y (A i),
      mem_outerMomentSlice_iff.2 ⟨mem_outerMomentCone_iff.2 ⟨y, hyH, hyQ, fun _ ↦ rfl⟩,
        by rw [hi₀, hy0]⟩, polyLinearObj_eq_rieszEval_re hA hsupp y⟩
  · rintro ⟨v, hv, rfl⟩
    rcases mem_outerMomentSlice_iff.1 hv with ⟨hvC, hv1⟩
    rcases mem_outerMomentCone_iff.1 hvC with ⟨y, hyH, hyQ, hvy⟩
    refine ⟨y, ⟨hyH, hyQ⟩, ?_, ?_⟩
    · have h0 := hvy i₀; rw [hv1, hi₀] at h0; exact h0.symm
    · have hv_eq : v = fun i ↦ y (A i) := funext hvy
      rw [hv_eq, polyLinearObj_eq_rieszEval_re hA hsupp]

/-- Independence of `harmonicPOPInn` from the chosen injective index tuple `A` covering
`p.support` and containing `0` (matching the `A_{r,ρ}`-indexed inner LP of line 481). -/
theorem harmonicPOPInn_eq_sInf_innerMomentSlice {n m N r ρ : ℕ} {γ : Measure (LpReal n)}
    {p : SobolevPoly n} {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N}
    (hA : Function.Injective A) (hi₀ : A i₀ = 0)
    (hsupp : p.support ⊆ Finset.image A Finset.univ) :
    harmonicPOPInn n m r ρ γ p =
      sInf (polyLinearObj p A '' innerMomentSlice n m N r ρ γ A i₀) := by
  have hfull : ∀ {M : ℕ} (B : Fin M → Multiset (Fin n → ℤ)) (j₀ : Fin M),
      Function.Injective B → B j₀ = 0 → p.support ⊆ Finset.image B Finset.univ →
      polyLinearObj p B '' innerMomentSlice n m M r ρ γ B j₀ =
        {t : ℝ | ∃ y ∈ fullInnerMomentCone n m r ρ γ, y 0 = 1 ∧ t = (rieszEval y p).re} := by
    intro M B j₀ hB hj₀ hBsupp; ext t; constructor
    · rintro ⟨v, hv, rfl⟩
      rcases mem_innerMomentSlice_iff.1 hv with ⟨hvC, hv1⟩
      rcases mem_innerMomentCone_iff.1 hvC with ⟨q, hq, hvq⟩
      let y : Multiset (Fin n → ℤ) → ℂ := fun a ↦
        ∫ c in fourierEllipsoidReal n m,
          fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) * (evalRealPoly q c : ℂ) ∂γ
      have hvy : ∀ i, v i = y (B i) := fun i ↦ by
        rw [hvq i]; refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
        dsimp only; rw [(isHermitianPoly_of_mem_quadModule hq).ofReal_evalRealPoly c]
      refine ⟨y, ⟨q, hq, fun _ ↦ rfl⟩, ?_, ?_⟩
      · have h0 := hvy j₀; rw [hv1, hj₀] at h0; exact h0.symm
      · have hv_eq : v = fun i ↦ y (B i) := funext hvy
        rw [hv_eq, polyLinearObj_eq_rieszEval_re hB hBsupp]
    · rintro ⟨y, ⟨q, hq, hyq⟩, hy0, rfl⟩
      refine ⟨fun i ↦ y (B i),
        mem_innerMomentSlice_iff.2 ⟨mem_innerMomentCone_iff.2 ⟨q, hq, fun i ↦ ?_⟩,
          by rw [hj₀, hy0]⟩, polyLinearObj_eq_rieszEval_re hB hBsupp y⟩
      rw [hyq (B i)]; refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
      dsimp only; rw [(isHermitianPoly_of_mem_quadModule hq).ofReal_evalRealPoly c]
  rw [harmonicPOPInn_def,
    hfull (polyIndexTuple p) (polyIndexZero p) (polyIndexTuple_injective p)
      (polyIndexTuple_polyIndexZero p) (support_subset_image_polyIndexTuple p),
    hfull A i₀ hA hi₀ hsupp]

/-- Full-cone infinite-dimensional LP formulation at `(∞, ∞)` (lines 451 and 468): for every
`y ∈ fullOuterMomentConeInf n m` with `y 0 = 1`, the truncated Riesz sums
`(rieszEval y (algTruncPoly L P a ρ)).re` converge as `ρ → ∞`, and minimizing their limit over
`{y ∈ fullOuterMomentConeInf n m | y 0 = 1}` equals `algPOPVal L P a hm`. -/
theorem algPOPVal_eq_fullOuterMomentConeInf_lp {n m l : ℕ}
    (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
    (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ))
    (a : Fin l → Fin n → ℕ) (hm : n + 2 * maxDerivOrder a < 2 * m) :
    algPOPVal L P a hm =
      sInf {t : ℝ | ∃ y ∈ fullOuterMomentConeInf n m, y 0 = 1 ∧
        Tendsto (fun ρ ↦ (rieszEval y (algTruncPoly L P a ρ)).re) atTop (𝓝 t)} := by
  have hm1 : 1 ≤ m := by omega
  rw [algPOPVal_eq_algProbEllipsoidVal, algProbEllipsoidVal_def]; congr 1; ext t
  have hlim (ν : Measure (LpReal n)) [IsProbabilityMeasure ν]
      (hsupp : ν (fourierEllipsoidReal n m)ᶜ = 0) :
      Tendsto (fun ρ ↦ (rieszEval (fourierMomentReal m ν) (algTruncPoly L P a ρ)).re) atTop
        (𝓝 (∫ c in fourierEllipsoidReal n m, algFourierObj L P a hm c ∂ν)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨ρ₀, hρ₀⟩ := uniform_tendsto_algTruncPoly L P a hm (ε / 2) (by linarith)
    refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
    rw [Real.dist_eq, rieszEval_re_fourierMomentReal_eq_integral ν
      (isHermitianPoly_algTruncPoly L P a ρ)]
    have hint1 : IntegrableOn (evalRealPoly (algTruncPoly L P a ρ))
        (fourierEllipsoidReal n m) ν := by
      refine Integrable.of_bound (continuous_evalRealPoly _).aestronglyMeasurable
        (∑ u ∈ (algTruncPoly L P a ρ).support, ‖algTruncPoly L P a ρ u‖) ?_
      filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
      rw [Real.norm_eq_abs, evalRealPoly_def]
      exact (Complex.abs_re_le_norm _).trans (norm_evalFourierPoly_le_alg _ hc)
    have hint2 := integrableOn_algFourierObj L P a hm ν
    rw [← integral_sub hint1 hint2]
    calc |∫ c in fourierEllipsoidReal n m,
            (evalRealPoly (algTruncPoly L P a ρ) c - algFourierObj L P a hm c) ∂ν|
        ≤ ∫ c in fourierEllipsoidReal n m,
            ‖evalRealPoly (algTruncPoly L P a ρ) c - algFourierObj L P a hm c‖ ∂ν := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (f := fun c ↦ evalRealPoly (algTruncPoly L P a ρ) c - algFourierObj L P a hm c)
            (μ := ν.restrict (fourierEllipsoidReal n m))
      _ ≤ ∫ _ in fourierEllipsoidReal n m, (ε / 2) ∂ν := by
          refine integral_mono_ae (hint1.sub hint2).norm (integrable_const _) ?_
          filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
          rw [Real.norm_eq_abs]; exact (hρ₀ ρ hρ c hc).le
      _ = ε / 2 := by
          rw [setIntegral_const, smul_eq_mul,
            measure_real_fourierEllipsoidReal_eq_one ν hsupp, one_mul]
      _ < ε := by linarith
  constructor
  · rintro ⟨ν, hprob, hsupp, rfl⟩; have : IsProbabilityMeasure ν := hprob
    refine ⟨fourierMomentReal m ν, by
        rw [fullOuterMomentConeInf_eq_fullMomentCone hm1]
        exact ⟨ν, inferInstance, hsupp, rfl⟩,
      by rw [fourierMomentReal_zero_eq_mass, measure_real_fourierEllipsoidReal_eq_one ν hsupp,
        Complex.ofReal_one], hlim ν hsupp⟩
  · rintro ⟨y, hy, hy0, ht⟩
    rw [fullOuterMomentConeInf_eq_fullMomentCone hm1] at hy
    rcases hy with ⟨ν, hfin, hsupp, rfl⟩
    have : IsProbabilityMeasure ν := isProbabilityMeasure_of_fourierMomentReal_zero hfin hsupp hy0
    exact ⟨ν, inferInstance, hsupp, tendsto_nhds_unique ht (hlim ν hsupp)⟩

end EquivalenceWithFullAndIndexCones

section Theorem2
variable {n m l : ℕ}
  (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
  (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ))
  (a : Fin l → Fin n → ℕ)

/-- Finite-`(r, ρ)` outer sandwiching `p^{out}_{r,ρ} ≤ p^*_ρ` whenever `P.totalDegree ≤ 2 * r`
(line 487). -/
theorem algPOPOut_le_algPOPTruncVal {r ρ : ℕ} (hr : P.totalDegree ≤ 2 * r) :
    algPOPOut m L P a r ρ ≤ algPOPTruncVal m L P a ρ :=
  harmonicPOPOut_le_harmonicPOPVal ((algebraicDegree_algTruncPoly_le L P a ρ).trans hr)
    (harmonicDegree_algTruncPoly_le L P a ρ)

/-- Finite-`(r, ρ)` inner sandwiching `p^*_ρ ≤ p^{inn}_{r,ρ}` for any full-support reference
measure `γ` (line 487). -/
theorem algPOPTruncVal_le_algPOPInn {r ρ : ℕ} {γ : Measure (LpReal n)}
    (hγ : HasFullSupportOnEllipsoid n m γ) :
    algPOPTruncVal m L P a ρ ≤ algPOPInn m L P a r ρ γ :=
  harmonicPOPVal_le_harmonicPOPInn hγ (algTruncPoly L P a ρ)

/-- Exact convergence `p^{out}_{r,ρ} → p^*_ρ` as `r → ∞` for each fixed harmonic degree `ρ`. -/
theorem tendsto_algPOPOut_r (ρ : ℕ) :
    Tendsto (fun r ↦ algPOPOut m L P a r ρ) atTop (𝓝 (algPOPTruncVal m L P a ρ)) :=
  tendsto_harmonicPOPOut (harmonicDegree_algTruncPoly_le L P a ρ)

/-- Exact convergence `p^{inn}_{r,ρ} → p^*_ρ` as `r → ∞` for each fixed harmonic degree `ρ` and
full-support reference measure `γ`. -/
theorem tendsto_algPOPInn_r {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ)
    (ρ : ℕ) :
    Tendsto (fun r ↦ algPOPInn m L P a r ρ γ) atTop (𝓝 (algPOPTruncVal m L P a ρ)) :=
  tendsto_harmonicPOPInn hγ (harmonicDegree_algTruncPoly_le L P a ρ)

/-- Positive truncation bound: since harmonic truncation `f ↦ f_ρ` maps `sobolevBallReal n m`
into itself, restricting the algebraic objective to `f_ρ` always yields `p^* ≤ p^*_ρ`. -/
theorem algPOPVal_le_algPOPTruncVal (hm : n + 2 * maxDerivOrder a < 2 * m) (ρ : ℕ) :
    algPOPVal L P a hm ≤ algPOPTruncVal m L P a ρ := by
  rw [algPOPTruncVal_def, harmonicPOPVal_eq_harmonicFourierVal, harmonicFourierVal_def,
    algPOPVal_def]
  obtain ⟨f₀, _, hf₀min⟩ := algPOP_attained L P a hm
  have hbdd : BddBelow (algSobolevObj L P a hm '' sobolevBallReal n m) :=
    ⟨algSobolevObj L P a hm f₀, by rintro _ ⟨f, hf, rfl⟩; exact hf₀min f hf⟩
  refine le_csInf ⟨evalRealPoly (algTruncPoly L P a ρ) 0,
    0, zero_mem_fourierEllipsoidReal_alg n m, rfl⟩ ?_
  rintro _ ⟨c, hc, rfl⟩
  rw [evalRealPoly_algTruncPoly L P a hm ρ hc, invFourierEllipsoidReal_truncModeLpReal hc]
  exact csInf_le hbdd ⟨truncSobolevReal n m ρ (invFourierEllipsoidReal n m c),
    truncSobolevReal_mem_sobolevBallReal (invFourierEllipsoidReal_mem_sobolevBallReal hc), rfl⟩

/-- Complementary positive observation for Remark 1: when the algebraic degree is preserved
(`algTruncPoly L P a ρ` keeps full algebraic degree `≤ P.totalDegree`), the inner hierarchy
`algPOPInn` is always an upper bound on `algPOPVal`. -/
theorem algPOPVal_le_algPOPInn (hm : n + 2 * maxDerivOrder a < 2 * m) {r ρ : ℕ}
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ) :
    algPOPVal L P a hm ≤ algPOPInn m L P a r ρ γ :=
  (algPOPVal_le_algPOPTruncVal L P a hm ρ).trans (algPOPTruncVal_le_algPOPInn L P a hγ)

/-- Exact convergence `p^*_ρ → p^*` as `ρ → ∞` from uniform convergence of `algTruncPoly` on
`fourierEllipsoidReal n m`. -/
theorem tendsto_algPOPTruncVal (hm : n + 2 * maxDerivOrder a < 2 * m) :
    Tendsto (fun ρ ↦ algPOPTruncVal m L P a ρ) atTop (𝓝 (algPOPVal L P a hm)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ρ₀, hρ₀⟩ := uniform_tendsto_algTruncPoly L P a hm (ε / 2) (by linarith)
  obtain ⟨c₀, hc₀, hc₀min⟩ := algFourier_attained L P a hm
  have hval : algPOPVal L P a hm = algFourierObj L P a hm c₀ := by
    rw [algPOPVal_eq_algFourierPOPVal, algFourierPOPVal_def]
    exact IsLeast.csInf_eq ⟨⟨c₀, hc₀, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact hc₀min c hc⟩
  refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
  obtain ⟨cρ, hcρ, hcρmin⟩ := harmonicFourier_attained (m := m) (algTruncPoly L P a ρ)
  have htrunc : algPOPTruncVal m L P a ρ = evalRealPoly (algTruncPoly L P a ρ) cρ := by
    rw [algPOPTruncVal_def, harmonicPOPVal_eq_harmonicFourierVal, harmonicFourierVal_def]
    exact IsLeast.csInf_eq ⟨⟨cρ, hcρ, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact hcρmin c hc⟩
  have h1 := abs_lt.1 (hρ₀ ρ hρ c₀ hc₀); have h2 := abs_lt.1 (hρ₀ ρ hρ cρ hcρ)
  have hle1 := hcρmin c₀ hc₀; have hle2 := hc₀min cρ hcρ
  rw [Real.dist_eq, htrunc, hval, abs_lt]; constructor <;> linarith

/-- **Theorem 2 (Section 5.2, lines 486–489)**: For any supercritical algebraic Sobolev POP
(`n + 2 * maxDerivOrder a < 2 * m`) and full-support reference measure `γ`:
1. Iterated limits `lim_{ρ → ∞} (lim_{r → ∞} p^{out}_{r,ρ}) = p^*` and
   `lim_{ρ → ∞} (lim_{r → ∞} p^{inn}_{r,ρ}) = p^*`.
2. Joint convergence: for every `ε > 0`, there exists `ρ₀` such that for all `ρ ≥ ρ₀`, there
   exists `r₀` such that for all `r ≥ r₀`, both `|p^{out}_{r,ρ} - p^*| < ε` and
   `|p^{inn}_{r,ρ} - p^*| < ε`. -/
theorem theorem_two_algebraic_momsos (hm : n + 2 * maxDerivOrder a < 2 * m)
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ) :
    Tendsto (fun ρ ↦ limUnder atTop (fun r ↦ algPOPOut m L P a r ρ))
        atTop (𝓝 (algPOPVal L P a hm)) ∧
      Tendsto (fun ρ ↦ limUnder atTop (fun r ↦ algPOPInn m L P a r ρ γ))
        atTop (𝓝 (algPOPVal L P a hm)) ∧
      ∀ ε > 0, ∃ ρ₀ : ℕ, ∀ ρ ≥ ρ₀, ∃ r₀ : ℕ, ∀ r ≥ r₀,
        |algPOPOut m L P a r ρ - algPOPVal L P a hm| < ε ∧
          |algPOPInn m L P a r ρ γ - algPOPVal L P a hm| < ε := by
  have hout_lim : (fun ρ ↦ limUnder atTop (fun r ↦ algPOPOut m L P a r ρ)) =
      fun ρ ↦ algPOPTruncVal m L P a ρ :=
    funext fun ρ ↦ (tendsto_algPOPOut_r (m := m) L P a ρ).limUnder_eq
  have hinn_lim : (fun ρ ↦ limUnder atTop (fun r ↦ algPOPInn m L P a r ρ γ)) =
      fun ρ ↦ algPOPTruncVal m L P a ρ :=
    funext fun ρ ↦ (tendsto_algPOPInn_r L P a hγ ρ).limUnder_eq
  refine ⟨by rw [hout_lim]; exact tendsto_algPOPTruncVal L P a hm,
    by rw [hinn_lim]; exact tendsto_algPOPTruncVal L P a hm, fun ε hε ↦ ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := Metric.tendsto_atTop.1 (tendsto_algPOPTruncVal L P a hm) (ε / 2) (by linarith)
  refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
  obtain ⟨r₁, hr₁⟩ :=
    Metric.tendsto_atTop.1 (tendsto_algPOPOut_r (m := m) L P a ρ) (ε / 2) (by linarith)
  obtain ⟨r₂, hr₂⟩ :=
    Metric.tendsto_atTop.1 (tendsto_algPOPInn_r L P a hγ ρ) (ε / 2) (by linarith)
  refine ⟨max r₁ r₂, fun r hr ↦ ?_⟩
  have htrunc := hρ₀ ρ hρ; have hout := hr₁ r ((le_max_left r₁ r₂).trans hr)
  have hinn := hr₂ r ((le_max_right r₁ r₂).trans hr)
  rw [Real.dist_eq, abs_lt] at htrunc hout hinn
  exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩

end Theorem2

end TruncatedHierarchiesAndTheorem2

/-! ### 3. Shared 1D Point-Evaluation Machinery, Remark 1, and Example 5.2.1 -/

section PointEvalAndExamples

/-- Pointwise evaluation functional `L(g) = g(0)` on `C(T¹, ℝ)` given by the Dirac measure at
`0` (used in Remark 1 and Example 5.2.1, line 500). -/
def exampleAlgL : StrongDual ℝ C(UnitAddTorus (Fin 1), ℝ) :=
  integralFunctional (Measure.dirac (0 : UnitAddTorus (Fin 1)))
theorem exampleAlgL_def :
    exampleAlgL = integralFunctional (Measure.dirac (0 : UnitAddTorus (Fin 1))) := by rfl
@[simp] theorem exampleAlgL_apply (g : C(UnitAddTorus (Fin 1), ℝ)) : exampleAlgL g = g 0 := by
  rw [exampleAlgL_def, integralFunctional_apply, integral_dirac]

/-- **Example 5.2.1 (line 503)**: Every Fourier moment `z_a = L(e_a) = e_a(0)` of the Dirac
functional `exampleAlgL` equals `1` for all `a : Fin 1 → ℤ`. -/
theorem functionalMoment_exampleAlgL (a : Fin 1 → ℤ) : functionalMoment exampleAlgL a = 1 := by
  rw [functionalMoment_def, complexifyFunctional_def, exampleAlgL_apply, exampleAlgL_apply]
  change (((UnitAddTorus.mFourier (-a) 0).re : ℝ) : ℂ) +
      Complex.I * (((UnitAddTorus.mFourier (-a) 0).im : ℝ) : ℂ) = 1
  rw [mFourier_zero_pt]; simp

/-- Zero-mode linear monomial `c_0 ∈ SobolevPoly 1`. -/
def modeZeroVar : SobolevPoly 1 := Finsupp.single ({(0 : Fin 1 → ℤ)} : Multiset (Fin 1 → ℤ)) 1
theorem modeZeroVar_def :
    modeZeroVar = Finsupp.single ({(0 : Fin 1 → ℤ)} : Multiset (Fin 1 → ℤ)) 1 := by rfl

/-- Constant function `f(x) = t` in `TorusSobolevReal 1 m`, represented by a single zero-mode
Fourier coefficient `c_0 = t`. -/
def constSobolevReal (m : ℕ) (t : ℝ) : TorusSobolevReal 1 m :=
  ⟨single 1 m 0 (t : ℂ), by
    rw [mem_torusSobolevRealSubmodule_iff]; intro a
    simp only [single_coeff, star_def, neg_eq_zero]; split_ifs <;> simp [Complex.conj_ofReal]⟩
theorem constSobolevReal_def (m : ℕ) (t : ℝ) :
    (constSobolevReal m t : TorusSobolev 1 m) = single 1 m 0 (t : ℂ) := by rfl
theorem norm_constSobolevReal (m : ℕ) (t : ℝ) : ‖constSobolevReal m t‖ = |t| := by
  change ‖(constSobolevReal m t : TorusSobolev 1 m)‖ = |t|
  rw [constSobolevReal_def, norm_single, sobolevWeight_def]
  simp [Complex.norm_real, Real.norm_eq_abs]
theorem constSobolevReal_mem_sobolevBallReal {m : ℕ} {t : ℝ} (ht : |t| ≤ 1) :
    constSobolevReal m t ∈ sobolevBallReal 1 m := by
  rw [mem_sobolevBallReal_iff, norm_constSobolevReal]; exact ht

/-- Supercriticality proof `1 + 2 * 0 < 2 * 1` for `n = 1, m = 1, l = 0`. -/
theorem remark1Supercritical :
    1 + 2 * maxDerivOrder (Fin.elim0 : Fin 0 → Fin 1 → ℕ) < 2 * 1 := by
  simp [maxDerivOrder_def]

private lemma supercritical_zero_of_elim0 {m : ℕ}
    (hm : 1 + 2 * maxDerivOrder (Fin.elim0 : Fin 0 → Fin 1 → ℕ) < 2 * m) :
    1 + 2 * multiIndexOrder (0 : Fin 1 → ℕ) < 2 * m := by
  simpa [maxDerivOrder_def] using hm

private lemma evalDerivTorusReal_augZero {m : ℕ}
    (hm : 1 + 2 * maxDerivOrder (Fin.elim0 : Fin 0 → Fin 1 → ℕ) < 2 * m)
    (f : TorusSobolevReal 1 m) (x : UnitAddTorus (Fin 1)) :
    evalDerivTorusReal 1 m (augMultiIndex (Fin.elim0 : Fin 0 → Fin 1 → ℕ) 0)
        (augMultiIndex_supercritical (Fin.elim0 : Fin 0 → Fin 1 → ℕ) hm 0) f x =
      evalDerivTorusReal 1 m 0 (supercritical_zero_of_elim0 hm) f x := by
  rw [evalDerivTorusReal_apply, evalDerivTorusReal_apply]
  have haug : augMultiIndex (Fin.elim0 : Fin 0 → Fin 1 → ℕ) 0 = 0 := by simp [augMultiIndex_def]
  rw [haug]

private lemma evalDerivTorusReal_zero_constSobolevReal (m : ℕ)
    (h0 : 1 + 2 * multiIndexOrder (0 : Fin 1 → ℕ) < 2 * m) (t : ℝ) :
    evalDerivTorusReal 1 m 0 h0 (constSobolevReal m t) 0 = t := by
  rw [evalDerivTorusReal_apply, constSobolevReal_def]
  have htsum : (∑' a : Fin 1 → ℤ,
      derivFactor (0 : Fin 1 → ℕ) a * (single 1 m 0 (t : ℂ)).coeff a *
        UnitAddTorus.mFourier a 0) = (t : ℂ) := by
    rw [tsum_eq_single (0 : Fin 1 → ℤ)]
    · simp [mFourier_zero_pt]
    · intro a ha; simp [single_coeff, ha]
  rw [htsum, Complex.ofReal_re]

private lemma algSobolevObj_exampleAlgL_constCoeffPoly {m : ℕ}
    (P₀ : MvPolynomial (Fin 1) ℝ)
    (hm : 1 + 2 * maxDerivOrder (Fin.elim0 : Fin 0 → Fin 1 → ℕ) < 2 * m)
    (f : TorusSobolevReal 1 m) :
    algSobolevObj exampleAlgL (constCoeffPoly (n := 1) P₀) Fin.elim0 hm f =
      MvPolynomial.eval
        (fun _ : Fin 1 ↦ evalDerivTorusReal 1 m 0 (supercritical_zero_of_elim0 hm) f 0) P₀ := by
  rw [algSobolevObj_def, exampleAlgL_apply, algSobolevEval_def, constCoeffPoly_def]
  let ev0 : C(UnitAddTorus (Fin 1), ℝ) →+* ℝ :=
    { toFun := fun g ↦ g 0, map_one' := rfl, map_mul' := fun _ _ ↦ rfl,
      map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  change ev0 (MvPolynomial.eval (derivTuple (Fin.elim0 : Fin 0 → Fin 1 → ℕ) hm f)
    (MvPolynomial.map (algebraMap ℝ C(UnitAddTorus (Fin 1), ℝ)) P₀)) = _
  rw [MvPolynomial.eval_map, MvPolynomial.hom_eval₂]
  have hcomp : ev0.comp (algebraMap ℝ C(UnitAddTorus (Fin 1), ℝ)) = RingHom.id ℝ := by ext r; rfl
  rw [hcomp, MvPolynomial.eval]
  refine MvPolynomial.eval₂_congr (RingHom.id ℝ) _ _ fun {j _} _ _ ↦ ?_
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  change derivTuple (Fin.elim0 : Fin 0 → Fin 1 → ℕ) hm f 0 0 = _
  rw [derivTuple_def, evalDerivTorusReal_augZero hm f 0]

private lemma truncSobolevReal_zero_constSobolevReal (m : ℕ) (t : ℝ) :
    truncSobolevReal 1 m 0 (constSobolevReal m t) = constSobolevReal m t := by
  apply Subtype.ext; apply TorusSobolev.ext; funext a
  rw [coe_truncSobolevReal, constSobolevReal_def, truncSobolev_coeff, modeBoxInt_one_zero]
  by_cases ha : a = 0 <;> simp [single_coeff, ha]

private lemma isHermitianPoly_zero : IsHermitianPoly (0 : SobolevPoly 1) := by
  rw [isHermitianPoly_iff, polyStar_zero]

private lemma isHermitianPoly_modeZeroVar : IsHermitianPoly modeZeroVar := by
  rw [isHermitianPoly_iff, modeZeroVar_def, polyStar_single]; simp

private lemma algebraicDegree_modeZeroVar_le : modeZeroVar.algebraicDegree ≤ 1 :=
  SobolevPoly.algebraicDegree_le_iff.2 fun u hu ↦ by
    rw [modeZeroVar_def] at hu
    rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hu) with rfl
    simp [algebraicDegree_def]

private lemma harmonicDegree_modeZeroVar_le : modeZeroVar.harmonicDegree ≤ 0 :=
  SobolevPoly.harmonicDegree_le_iff.2 fun u hu ↦ by
    rw [modeZeroVar_def] at hu
    rcases Finset.mem_singleton.1 (Finsupp.support_single_subset hu) with rfl
    simp [harmonicDegree_def]

private lemma evalRealPoly_modeZeroVar_constSobolevReal (t : ℝ) :
    evalRealPoly modeZeroVar (fourierTransformReal 1 1 (constSobolevReal 1 t)) = t := by
  rw [evalRealPoly_def, modeZeroVar_def, evalFourierPoly_single, one_mul,
    fourierMonomial_singleton, coe_fourierTransformReal, fourierTransform_apply,
    constSobolevReal_def, single_coeff]; simp

private lemma truncNormPoly_one_one_zero :
    truncNormPoly 1 1 0 = polyOne 1 - polyMul modeZeroVar modeZeroVar := by
  rw [truncNormPoly_def, modeBoxInt_one_zero, Finset.sum_singleton, sobolevWeight_def]
  simp [modeZeroVar_def, polyMul_single]

private lemma diracZero_mem_fullOuterMomentCone_slice (m r ρ : ℕ) :
    fourierMomentReal m (Measure.dirac (0 : LpReal 1)) ∈ fullOuterMomentCone 1 m r ρ ∧
      fourierMomentReal m (Measure.dirac (0 : LpReal 1)) 0 = 1 := by
  have hsupp := dirac_compl_fourierEllipsoidReal (zero_mem_fourierEllipsoidReal_alg 1 m)
  refine ⟨fullMomentCone_subset_fullOuterMomentCone 1 m r ρ ⟨Measure.dirac 0, inferInstance,
    hsupp, rfl⟩, by rw [fourierMomentReal_zero_eq_mass,
      measure_real_fourierEllipsoidReal_eq_one (Measure.dirac 0) hsupp, Complex.ofReal_one]⟩

private lemma eq_replicate_of_harmonicDegree_le_zero {u : Multiset (Fin 1 → ℤ)}
    (hu : harmonicDegree u ≤ 0) : u = Multiset.replicate u.card (0 : Fin 1 → ℤ) :=
  Multiset.eq_replicate.2 ⟨rfl, fun _ hv ↦
    funext fun i ↦ Int.natAbs_eq_zero.1 (Nat.le_zero.1 ((natAbs_le_harmonicDegree hv i).trans hu))⟩

private lemma eq_of_harmonicDegree_zero_of_evalRealPoly_eq {p q : SobolevPoly 1}
    (hpH : IsHermitianPoly p) (hqH : IsHermitianPoly q)
    (hp0 : p.harmonicDegree ≤ 0) (hq0 : q.harmonicDegree ≤ 0)
    (heval : ∀ t : ℝ, |t| ≤ 1 →
      evalRealPoly p (fourierTransformReal 1 1 (constSobolevReal 1 t)) =
        evalRealPoly q (fourierTransformReal 1 1 (constSobolevReal 1 t))) : p = q := by
  let d : SobolevPoly 1 := p - q
  have hdH : IsHermitianPoly d := hpH.sub hqH
  have hd0 : d.harmonicDegree ≤ 0 :=
    (SobolevPoly.harmonicDegree_sub_le p q).trans (max_le hp0 hq0)
  have hd_im (k : ℕ) : (d (Multiset.replicate k (0 : Fin 1 → ℤ))).im = 0 := by
    have hmap : (Multiset.replicate k (0 : Fin 1 → ℤ)).map Neg.neg =
        Multiset.replicate k (0 : Fin 1 → ℤ) := by simp
    have h := congrFun (congrArg DFunLike.coe (isHermitianPoly_iff.1 hdH))
      (Multiset.replicate k (0 : Fin 1 → ℤ))
    rw [polyStar_apply, hmap] at h; exact Complex.conj_eq_iff_im.1 h
  let R : Polynomial ℝ := ∑ k ∈ Finset.range (d.algebraicDegree + 1),
    Polynomial.C (d (Multiset.replicate k (0 : Fin 1 → ℤ))).re * Polynomial.X ^ k
  have hR_eval (t : ℝ) (ht : |t| ≤ 1) : Polynomial.eval t R = 0 := by
    have h0 : evalRealPoly d (fourierTransformReal 1 1 (constSobolevReal 1 t)) = 0 := by
      rw [show d = p - q from rfl, evalRealPoly_sub, heval t ht, sub_self]
    rw [← h0, evalRealPoly_def, evalFourierPoly_def, Finsupp.sum]
    have hre : (∑ u ∈ d.support, d u *
        fourierMonomial u (fourierTransformReal 1 1 (constSobolevReal 1 t) :
          lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)).re = ∑ u ∈ d.support, (d u).re * t ^ u.card := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hurep := eq_replicate_of_harmonicDegree_le_zero
        (SobolevPoly.harmonicDegree_le_iff.1 hd0 u hu)
      have hmon : fourierMonomial u (fourierTransformReal 1 1 (constSobolevReal 1 t) :
          lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) = ((t ^ u.card : ℝ) : ℂ) := by
        conv_lhs => rw [hurep]
        rw [fourierMonomial_replicate_zero, coe_fourierTransformReal, fourierTransform_apply,
          constSobolevReal_def, single_coeff]; simp
      rw [hmon, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]
    have hR : Polynomial.eval t R = ∑ k ∈ Finset.range (d.algebraicDegree + 1),
        (d (Multiset.replicate k (0 : Fin 1 → ℤ))).re * t ^ k := by
      rw [show Polynomial.eval t R = Polynomial.evalRingHom t R from rfl, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    rw [hR]
    have hsub : d.support ⊆ (Finset.range (d.algebraicDegree + 1)).image
        (fun k ↦ Multiset.replicate k (0 : Fin 1 → ℤ)) := fun u hu ↦ by
      refine Finset.mem_image.2 ⟨u.card, Finset.mem_range.2 ?_,
        (eq_replicate_of_harmonicDegree_le_zero
          (SobolevPoly.harmonicDegree_le_iff.1 hd0 u hu)).symm⟩
      have hdeg := SobolevPoly.algebraicDegree_le_iff.1 (le_refl d.algebraicDegree) u hu
      rw [algebraicDegree_def] at hdeg; omega
    rw [Finset.sum_subset hsub]
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl fun k _ ↦ by simp
      · intro k₁ _ k₂ _ hk; simpa using congrArg Multiset.card hk
    · intro u _ hu; rw [Finsupp.notMem_support_iff.1 hu, Complex.zero_re, zero_mul]
  have hR_zero : R = 0 := Polynomial.eq_zero_of_infinite_isRoot R <|
    Set.Infinite.mono (s := Set.Icc (-1 : ℝ) 1) (fun t ht ↦ hR_eval t (abs_le.2 ht))
      (Set.Icc_infinite (by norm_num))
  have hd_zero : d = 0 := by
    ext u; by_cases hu : u ∈ d.support
    · exfalso
      have hu0 := SobolevPoly.harmonicDegree_le_iff.1 hd0 u hu
      have hdeg : u.card < d.algebraicDegree + 1 := by
        have h := SobolevPoly.algebraicDegree_le_iff.1 (le_refl d.algebraicDegree) u hu
        rw [algebraicDegree_def] at h; omega
      have hcoeff : R.coeff u.card = (d (Multiset.replicate u.card (0 : Fin 1 → ℤ))).re := by
        rw [show R.coeff u.card = Polynomial.lcoeff ℝ u.card R from rfl, map_sum]
        simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single u.card]
        · simp
        · intro k _ hk; simp [hk.symm]
        · intro h; exact absurd (Finset.mem_range.2 hdeg) h
      have hre0 : (d (Multiset.replicate u.card (0 : Fin 1 → ℤ))).re = 0 := by
        rw [← hcoeff, hR_zero, Polynomial.coeff_zero]
      exact Finsupp.mem_support_iff.1 hu
        (by rw [eq_replicate_of_harmonicDegree_le_zero hu0]; exact Complex.ext hre0 (hd_im u.card))
    · exact Finsupp.notMem_support_iff.1 hu
  exact sub_eq_zero.1 hd_zero

/-! #### 3A. Remark 1 (lines 492–495) -/

section Remark1

/-- Polynomial `P(t) = -t^2` witnessing `p^{out}_{2,0} > p^*` in Remark 1 (lines 492–495). -/
def remark1OuterPoly : MvPolynomial (Fin 1) C(UnitAddTorus (Fin 1), ℝ) :=
  constCoeffPoly (n := 1) (-(MvPolynomial.X 0 ^ 2))
theorem remark1OuterPoly_def :
    remark1OuterPoly = constCoeffPoly (n := 1) (-(MvPolynomial.X 0 ^ 2)) := by rfl

/-- Three-mode real Sobolev witness `f(x) = 4/5 + (3/5) cos(2πx)` on the unit sphere of `H^1(T)`
achieving `f(0) = 7/5` and `-f(0)^2 = -49/25 < -1`. -/
def remark1OuterWitness : TorusSobolevReal 1 1 :=
  ⟨single 1 1 0 ((4 / 5 : ℝ) : ℂ) + single 1 1 (fun _ ↦ 1) ((3 / 10 : ℝ) : ℂ) +
      single 1 1 (fun _ ↦ -1) ((3 / 10 : ℝ) : ℂ), by
    rw [mem_torusSobolevRealSubmodule_iff]; intro a
    have hpos : (-a = fun _ : Fin 1 ↦ (1 : ℤ)) ↔ (a = fun _ ↦ -1) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;> simp at hi ⊢ <;> omega
    have hneg : (-a = fun _ : Fin 1 ↦ (-1 : ℤ)) ↔ (a = fun _ ↦ 1) := by
      constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;> simp at hi ⊢ <;> omega
    simp only [add_coeff, single_coeff, star_def, neg_eq_zero]
    rw [if_congr hpos rfl rfl, if_congr hneg rfl rfl]
    split_ifs <;> simp [map_div₀, map_ofNat, add_comm, add_left_comm]⟩

theorem remark1OuterWitness_def :
    (remark1OuterWitness : TorusSobolev 1 1) =
      single 1 1 0 ((4 / 5 : ℝ) : ℂ) + single 1 1 (fun _ ↦ 1) ((3 / 10 : ℝ) : ℂ) +
        single 1 1 (fun _ ↦ -1) ((3 / 10 : ℝ) : ℂ) := by rfl

private lemma remark1OuterWitness_coeff_eq_zero {a : Fin 1 → ℤ}
    (ha : a ∉ ({0, (fun _ ↦ 1), (fun _ ↦ -1)} : Finset (Fin 1 → ℤ))) :
    (remark1OuterWitness : TorusSobolev 1 1).coeff a = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  rw [remark1OuterWitness_def]
  simp [add_coeff, single_coeff, ha.1, ha.2.1, ha.2.2]

theorem remark1OuterWitness_mem_sobolevBallReal :
    remark1OuterWitness ∈ sobolevBallReal 1 1 := by
  rw [mem_sobolevBallReal_iff]; change ‖(remark1OuterWitness : TorusSobolev 1 1)‖ ≤ 1
  have hsq : ‖(remark1OuterWitness : TorusSobolev 1 1)‖ ^ 2 = 1 := by
    rw [norm_sq_eq_tsum_weighted]
    have h01 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := fun h ↦ absurd (congrFun h 0) (by decide)
    have h0n1 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ -1) := fun h ↦ absurd (congrFun h 0) (by decide)
    have h1n1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (fun _ ↦ -1) :=
      fun h ↦ absurd (congrFun h 0) (by decide)
    rw [tsum_eq_sum (s := ({0, (fun _ ↦ 1), (fun _ ↦ -1)} : Finset (Fin 1 → ℤ)))
        fun a ha ↦ by rw [remark1OuterWitness_coeff_eq_zero ha]; simp,
      Finset.sum_insert (by simp [h01, h0n1]), Finset.sum_insert (by simp [h1n1]),
      Finset.sum_singleton, remark1OuterWitness_def]
    simp only [add_coeff, single_coeff, sobolevWeight_def,
      ite_true, ite_eq_right h01, ite_eq_right h01.symm, ite_eq_right h0n1,
      ite_eq_right h0n1.symm, ite_eq_right h1n1, ite_eq_right h1n1.symm,
      add_zero, zero_add, Fin.sum_univ_one, Pi.zero_apply, Int.cast_zero, Int.cast_one,
      Int.cast_neg, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  nlinarith [norm_nonneg (remark1OuterWitness : TorusSobolev 1 1)]

/-- **Remark 1 (outer half, lines 492–495)**: The outer truncated hierarchy value
`p^{out}_{2,0}` need NOT be a lower bound on the true algebraic Sobolev POP value `p^*`. For
`L(g) = g(0)` and `P(t) = -t^2` on `H^1(T)`, we have `p^* ≤ -49/25 < -1 = p^{out}_{2,0}`. -/
theorem remark1_outer_gt_algPOPVal :
    algPOPVal exampleAlgL remark1OuterPoly Fin.elim0 remark1Supercritical ≤ -(49 / 25 : ℝ) ∧
      algPOPOut 1 exampleAlgL remark1OuterPoly Fin.elim0 2 0 = -1 ∧
      algPOPVal exampleAlgL remark1OuterPoly Fin.elim0 remark1Supercritical <
        algPOPOut 1 exampleAlgL remark1OuterPoly Fin.elim0 2 0 := by
  let negX2 : SobolevPoly 1 := 0 - polyMul modeZeroVar modeZeroVar
  have hnegX2_H : IsHermitianPoly negX2 :=
    isHermitianPoly_zero.sub (isHermitianPoly_modeZeroVar.polyMul isHermitianPoly_modeZeroVar)
  have hnegX2_h0 : negX2.harmonicDegree ≤ 0 :=
    (SobolevPoly.harmonicDegree_sub_le _ _).trans
      (max_le (by simp) ((harmonicDegree_polyMul_le _ _).trans
        (max_le harmonicDegree_modeZeroVar_le harmonicDegree_modeZeroVar_le)))
  have htrunc_eq : algTruncPoly exampleAlgL remark1OuterPoly Fin.elim0 0 = negX2 := by
    refine eq_of_harmonicDegree_zero_of_evalRealPoly_eq
      (isHermitianPoly_algTruncPoly _ _ _ 0) hnegX2_H
      (harmonicDegree_algTruncPoly_le _ _ _ 0) hnegX2_h0 fun t _ ↦ ?_
    rw [evalRealPoly_algTruncPoly_fourierTransformReal _ _ _ remark1Supercritical 0,
      truncSobolevReal_zero_constSobolevReal, remark1OuterPoly_def,
      algSobolevObj_exampleAlgL_constCoeffPoly, evalDerivTorusReal_zero_constSobolevReal]
    change _ = evalRealPoly (0 - polyMul modeZeroVar modeZeroVar) _
    rw [evalRealPoly_sub, evalRealPoly_zero,
      evalRealPoly_polyMul_of_isHermitianPoly isHermitianPoly_modeZeroVar
        isHermitianPoly_modeZeroVar, evalRealPoly_modeZeroVar_constSobolevReal]
    simp [sq]
  have hout_ge : -1 ≤ algPOPOut 1 exampleAlgL remark1OuterPoly Fin.elim0 2 0 := by
    rw [algPOPOut_def, htrunc_eq, harmonicPOPOut_eq_sInf_fullOuterMomentCone]
    refine le_csInf ⟨_, _, (diracZero_mem_fullOuterMomentCone_slice 1 2 0).1,
      (diracZero_mem_fullOuterMomentCone_slice 1 2 0).2, rfl⟩ ?_
    rintro _ ⟨y, ⟨_, hyQ⟩, hy0, rfl⟩
    have hmem : truncNormPoly 1 1 0 ∈ quadModule 1 1 2 0 :=
      quadModule_mono (r' := 1) (ρ' := 0) (by decide) le_rfl <| by
        rw [quadModule_succ_def]
        exact ⟨0, zero_mem_hermitianSOS 1 1 0, polyOne 1, polyOne_mem_hermitianSOS 1 0 0,
          by rw [zero_add, polyMul_comm, polyMul_polyOne]⟩
    have hnn := hyQ (truncNormPoly 1 1 0) hmem
    have htn : truncNormPoly 1 1 0 = polyOne 1 + negX2 := by
      rw [truncNormPoly_one_one_zero]; simp [negX2, sub_eq_add_neg]
    rw [htn, rieszEval_add, Complex.add_re, polyOne_def, rieszEval_single, one_mul, hy0,
      Complex.one_re] at hnn
    linarith
  have hout_le : algPOPOut 1 exampleAlgL remark1OuterPoly Fin.elim0 2 0 ≤ -1 := by
    have hdeg : negX2.algebraicDegree ≤ 2 * 2 :=
      (SobolevPoly.algebraicDegree_sub_le _ _).trans
        (max_le (by simp) ((algebraicDegree_polyMul_le _ _).trans
          (by have := algebraicDegree_modeZeroVar_le; omega)))
    have h1 : algPOPOut 1 exampleAlgL remark1OuterPoly Fin.elim0 2 0 ≤
        algPOPTruncVal 1 exampleAlgL remark1OuterPoly Fin.elim0 0 := by
      rw [algPOPOut_def, algPOPTruncVal_def, htrunc_eq]
      exact harmonicPOPOut_le_harmonicPOPVal hdeg hnegX2_h0
    have h2 : algPOPTruncVal 1 exampleAlgL remark1OuterPoly Fin.elim0 0 ≤ -1 := by
      rw [algPOPTruncVal_def, harmonicPOPVal_eq_harmonicFourierVal, harmonicFourierVal_def]
      obtain ⟨c₀, _, hc₀min⟩ :=
        harmonicFourier_attained (m := 1) (algTruncPoly exampleAlgL remark1OuterPoly Fin.elim0 0)
      have hbdd : BddBelow (evalRealPoly (algTruncPoly exampleAlgL remark1OuterPoly Fin.elim0 0) ''
          fourierEllipsoidReal 1 1) :=
        ⟨evalRealPoly _ c₀, by rintro _ ⟨c, hc, rfl⟩; exact hc₀min c hc⟩
      calc sInf (evalRealPoly (algTruncPoly exampleAlgL remark1OuterPoly Fin.elim0 0) ''
              fourierEllipsoidReal 1 1)
          ≤ evalRealPoly (algTruncPoly exampleAlgL remark1OuterPoly Fin.elim0 0)
              (fourierTransformReal 1 1 (constSobolevReal 1 1)) :=
            csInf_le hbdd ⟨fourierTransformReal 1 1 (constSobolevReal 1 1),
              fourierTransformReal_mem_fourierEllipsoidReal_alg
                (constSobolevReal_mem_sobolevBallReal (by norm_num)), rfl⟩
        _ = -1 := by
            rw [htrunc_eq]; change evalRealPoly (0 - polyMul modeZeroVar modeZeroVar) _ = -1
            rw [evalRealPoly_sub, evalRealPoly_zero,
              evalRealPoly_polyMul_of_isHermitianPoly isHermitianPoly_modeZeroVar
                isHermitianPoly_modeZeroVar, evalRealPoly_modeZeroVar_constSobolevReal]
            norm_num
    linarith
  have hval_le :
      algPOPVal exampleAlgL remark1OuterPoly Fin.elim0 remark1Supercritical ≤ -(49 / 25 : ℝ) := by
    rw [algPOPVal_def]
    obtain ⟨f₀, _, hf₀min⟩ :=
      algPOP_attained exampleAlgL remark1OuterPoly Fin.elim0 remark1Supercritical
    have hbdd : BddBelow (algSobolevObj exampleAlgL remark1OuterPoly Fin.elim0
        remark1Supercritical '' sobolevBallReal 1 1) :=
      ⟨algSobolevObj _ _ _ _ f₀, by rintro _ ⟨f, hf, rfl⟩; exact hf₀min f hf⟩
    calc sInf (algSobolevObj exampleAlgL remark1OuterPoly Fin.elim0 remark1Supercritical ''
            sobolevBallReal 1 1)
        ≤ algSobolevObj exampleAlgL remark1OuterPoly Fin.elim0 remark1Supercritical
            remark1OuterWitness :=
          csInf_le hbdd ⟨remark1OuterWitness, remark1OuterWitness_mem_sobolevBallReal, rfl⟩
      _ = -(49 / 25 : ℝ) := by
          rw [remark1OuterPoly_def, algSobolevObj_exampleAlgL_constCoeffPoly]
          have hev : evalDerivTorusReal 1 1 0
              (supercritical_zero_of_elim0 remark1Supercritical) remark1OuterWitness 0 = 7 / 5 := by
            rw [evalDerivTorusReal_apply]
            have h01 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := fun h ↦ absurd (congrFun h 0) (by decide)
            have h0n1 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ -1) := fun h ↦ absurd (congrFun h 0) (by decide)
            have h1n1 : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (fun _ ↦ -1) :=
              fun h ↦ absurd (congrFun h 0) (by decide)
            rw [tsum_eq_sum (s := ({0, (fun _ ↦ 1), (fun _ ↦ -1)} : Finset (Fin 1 → ℤ)))
                fun a ha ↦ by rw [remark1OuterWitness_coeff_eq_zero ha]; simp,
              Finset.sum_insert (by simp [h01, h0n1]), Finset.sum_insert (by simp [h1n1]),
              Finset.sum_singleton, remark1OuterWitness_def]
            simp only [derivFactor_zero, one_mul, mFourier_zero_pt, mul_one,
              add_coeff, single_coeff, ite_true, ite_eq_right h01, ite_eq_right h01.symm,
              ite_eq_right h0n1, ite_eq_right h0n1.symm, ite_eq_right h1n1, ite_eq_right h1n1.symm,
              add_zero, zero_add, Complex.add_re, Complex.ofReal_re]
            norm_num
          simp [hev]; norm_num
  have hout_eq : algPOPOut 1 exampleAlgL remark1OuterPoly Fin.elim0 2 0 = -1 :=
    le_antisymm hout_le hout_ge
  exact ⟨hval_le, hout_eq, by linarith⟩

/-- Truncate a Fourier polynomial `p` to the index set `A_{r,ρ} = monomialIndexFinset n r ρ`
(matching `∑_{a ∈ A_{r,ρ}} q_a y_a` in lines 472, 477, and 481). -/
def polyTruncDeg (n r ρ : ℕ) (p : SobolevPoly n) : SobolevPoly n :=
  p.filter fun a ↦ a ∈ monomialIndexFinset n r ρ
theorem polyTruncDeg_def (n r ρ : ℕ) (p : SobolevPoly n) :
    polyTruncDeg n r ρ p = p.filter fun a ↦ a ∈ monomialIndexFinset n r ρ := by rfl

/-- Polynomial `P(t) = t^4 - t^2 + 1` witnessing that truncating the algebraic degree (`r < d_p`)
can cause the inner hierarchy value to drop strictly below `p^*` (Remark 1, lines 492–495). -/
def remark1InnerPoly : MvPolynomial (Fin 1) C(UnitAddTorus (Fin 1), ℝ) :=
  constCoeffPoly (n := 1) (MvPolynomial.X 0 ^ 4 - MvPolynomial.X 0 ^ 2 + 1)
theorem remark1InnerPoly_def :
    remark1InnerPoly =
      constCoeffPoly (n := 1) (MvPolynomial.X 0 ^ 4 - MvPolynomial.X 0 ^ 2 + 1) := by rfl

/-- **Remark 1 (inner half, lines 492–495)**: For `L(g) = g(0)` and `P(t) = t^4 - t^2 + 1` on
`H^1(T)`, the exact optimal value is `p^* = 3/4`. Truncating the objective polynomial to
`A_{2,0}` drops the degree-4 term, leaving `1 - c_0^2` whose minimum on `E_ℝ` is `0`; hence for
every full-support reference measure `γ`, there exists an inner SOS order `r'` with
`harmonicPOPInn 1 1 r' 0 γ (polyTruncDeg 1 2 0 (algTruncPoly ... 0)) < 1/2 < 3/4 = p^*`. -/
theorem remark1_inner_lt_algPOPVal {γ : Measure (LpReal 1)}
    (hγ : HasFullSupportOnEllipsoid 1 1 γ) :
    algPOPVal exampleAlgL remark1InnerPoly Fin.elim0 remark1Supercritical = 3 / 4 ∧
      polyTruncDeg 1 2 0 (algTruncPoly exampleAlgL remark1InnerPoly Fin.elim0 0) =
        polyOne 1 - polyMul modeZeroVar modeZeroVar ∧
      ∃ r' : ℕ,
        harmonicPOPInn 1 1 r' 0 γ
            (polyTruncDeg 1 2 0 (algTruncPoly exampleAlgL remark1InnerPoly Fin.elim0 0)) <
          algPOPVal exampleAlgL remark1InnerPoly Fin.elim0 remark1Supercritical := by
  have hval : algPOPVal exampleAlgL remark1InnerPoly Fin.elim0 remark1Supercritical = 3 / 4 := by
    rw [algPOPVal_def]; refine IsLeast.csInf_eq ⟨?_, ?_⟩
    · refine ⟨constSobolevReal 1 (Real.sqrt 2 / 2), constSobolevReal_mem_sobolevBallReal ?_, ?_⟩
      · rw [abs_of_nonneg (by positivity)]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
      · rw [remark1InnerPoly_def, algSobolevObj_exampleAlgL_constCoeffPoly,
          evalDerivTorusReal_zero_constSobolevReal]
        simp only [map_add, map_sub, map_pow, map_one, MvPolynomial.eval_X]
        have hsq : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
          rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith [hsq]
    · rintro _ ⟨f, _, rfl⟩
      rw [remark1InnerPoly_def, algSobolevObj_exampleAlgL_constCoeffPoly]
      simp only [map_add, map_sub, map_pow, map_one, MvPolynomial.eval_X]
      nlinarith [sq_nonneg (evalDerivTorusReal 1 1 0
        (supercritical_zero_of_elim0 remark1Supercritical) f 0 ^ 2 - 1 / 2)]
  let x2 : SobolevPoly 1 := polyMul modeZeroVar modeZeroVar
  let x4 : SobolevPoly 1 := polyMul x2 x2
  have hx2_H : IsHermitianPoly x2 := isHermitianPoly_modeZeroVar.polyMul isHermitianPoly_modeZeroVar
  have hx4_H : IsHermitianPoly x4 := hx2_H.polyMul hx2_H
  have hx2_h0 : x2.harmonicDegree ≤ 0 :=
    (harmonicDegree_polyMul_le _ _).trans
      (max_le harmonicDegree_modeZeroVar_le harmonicDegree_modeZeroVar_le)
  have hx4_h0 : x4.harmonicDegree ≤ 0 :=
    (harmonicDegree_polyMul_le _ _).trans (max_le hx2_h0 hx2_h0)
  have hq0 : algTruncPoly exampleAlgL remark1InnerPoly Fin.elim0 0 = x4 - x2 + polyOne 1 := by
    refine eq_of_harmonicDegree_zero_of_evalRealPoly_eq
      (isHermitianPoly_algTruncPoly _ _ _ 0) ((hx4_H.sub hx2_H).add isHermitianPoly_polyOne)
      (harmonicDegree_algTruncPoly_le _ _ _ 0)
      ((SobolevPoly.harmonicDegree_add_le _ _).trans
        (max_le ((SobolevPoly.harmonicDegree_sub_le _ _).trans (max_le hx4_h0 hx2_h0)) (by simp)))
      fun t _ ↦ ?_
    rw [evalRealPoly_algTruncPoly_fourierTransformReal _ _ _ remark1Supercritical 0,
      truncSobolevReal_zero_constSobolevReal, remark1InnerPoly_def,
      algSobolevObj_exampleAlgL_constCoeffPoly, evalDerivTorusReal_zero_constSobolevReal,
      evalRealPoly_add, evalRealPoly_sub, evalRealPoly_polyOne]
    have he2 : evalRealPoly x2 (fourierTransformReal 1 1 (constSobolevReal 1 t)) = t ^ 2 := by
      rw [evalRealPoly_polyMul_of_isHermitianPoly isHermitianPoly_modeZeroVar
        isHermitianPoly_modeZeroVar, evalRealPoly_modeZeroVar_constSobolevReal, sq]
    have he4 : evalRealPoly x4 (fourierTransformReal 1 1 (constSobolevReal 1 t)) = t ^ 4 := by
      rw [evalRealPoly_polyMul_of_isHermitianPoly hx2_H hx2_H, he2]; ring
    rw [he2, he4]; simp
  have hx2_eq : x2 = Finsupp.single (Multiset.replicate 2 (0 : Fin 1 → ℤ)) 1 := by
    change polyMul modeZeroVar modeZeroVar = _; rw [modeZeroVar_def, polyMul_single, one_mul]; rfl
  have hx4_eq : x4 = Finsupp.single (Multiset.replicate 4 (0 : Fin 1 → ℤ)) 1 := by
    change polyMul x2 x2 = _; rw [hx2_eq, polyMul_single, one_mul]; rfl
  have htrunc20 : polyTruncDeg 1 2 0 (algTruncPoly exampleAlgL remark1InnerPoly Fin.elim0 0) =
      polyOne 1 - x2 := by
    rw [hq0, polyTruncDeg_def]; ext u; rw [Finsupp.filter_apply]
    simp only [Finsupp.add_apply, Finsupp.sub_apply, hx4_eq, hx2_eq, polyOne_def,
      Finsupp.single_apply]
    have h4_not : Multiset.replicate 4 (0 : Fin 1 → ℤ) ∉ monomialIndexFinset 1 2 0 := by
      rw [mem_monomialIndexFinset_iff]; simp [algebraicDegree_def]
    have h2_mem : Multiset.replicate 2 (0 : Fin 1 → ℤ) ∈ monomialIndexFinset 1 2 0 := by
      rw [mem_monomialIndexFinset_iff]; simp [algebraicDegree_def, harmonicDegree_def]
    have h0_mem : (0 : Multiset (Fin 1 → ℤ)) ∈ monomialIndexFinset 1 2 0 := by
      rw [mem_monomialIndexFinset_iff]; simp [algebraicDegree_def, harmonicDegree_def]
    by_cases hu : u ∈ monomialIndexFinset 1 2 0
    · have hne4 : Multiset.replicate 4 (0 : Fin 1 → ℤ) ≠ u := fun h ↦ h4_not (h ▸ hu)
      rw [ite_eq_left hu, ite_eq_right hne4]; ring
    · have hne2 : Multiset.replicate 2 (0 : Fin 1 → ℤ) ≠ u := fun h ↦ hu (h ▸ h2_mem)
      have hne0 : (0 : Multiset (Fin 1 → ℤ)) ≠ u := fun h ↦ hu (h ▸ h0_mem)
      rw [ite_eq_right hu, ite_eq_right hne0, ite_eq_right hne2, sub_self]
  have hmin_q20 : harmonicPOPVal 1 1 (polyOne 1 - x2) = 0 := by
    rw [harmonicPOPVal_eq_harmonicFourierVal, harmonicFourierVal_def]
    refine IsLeast.csInf_eq ⟨⟨fourierTransformReal 1 1 (constSobolevReal 1 1),
        fourierTransformReal_mem_fourierEllipsoidReal_alg
          (constSobolevReal_mem_sobolevBallReal (by norm_num)), by
        rw [evalRealPoly_sub, evalRealPoly_polyOne,
          evalRealPoly_polyMul_of_isHermitianPoly isHermitianPoly_modeZeroVar
            isHermitianPoly_modeZeroVar, evalRealPoly_modeZeroVar_constSobolevReal]; norm_num⟩,
      by rintro _ ⟨c, hc, rfl⟩; rw [← truncNormPoly_one_one_zero]
         exact evalRealPoly_truncNormPoly_nonneg hc⟩
  have hhd_q20 : (polyOne 1 - x2).harmonicDegree ≤ 0 :=
    (SobolevPoly.harmonicDegree_sub_le (polyOne 1) x2).trans (max_le (by simp) hx2_h0)
  have hlim := tendsto_harmonicPOPInn (m := 1) (ρ := 0) hγ hhd_q20
  rw [hmin_q20] at hlim
  obtain ⟨r', hr'⟩ := Metric.tendsto_atTop.1 hlim (1 / 2) (by norm_num)
  have hr'_lt : harmonicPOPInn 1 1 r' 0 γ (polyOne 1 - x2) < 1 / 2 := by
    have h := hr' r' le_rfl; rw [Real.dist_eq, sub_zero, abs_lt] at h; exact h.2
  exact ⟨hval, htrunc20, r', by rw [htrunc20, hval]; linarith⟩

end Remark1

/-! #### 3B. Example 5.2.1 (`\label{sec:example-algebraic-pop}`, lines 497–510) -/

section Example521

/-- Objective polynomial `P(t) = (t^2 - 1/2)^2` from Example 5.2.1 (line 500). -/
def exampleAlgP : MvPolynomial (Fin 1) C(UnitAddTorus (Fin 1), ℝ) :=
  constCoeffPoly (n := 1) ((MvPolynomial.X 0 ^ 2 - MvPolynomial.C (1 / 2 : ℝ)) ^ 2)
theorem exampleAlgP_def :
    exampleAlgP =
      constCoeffPoly (n := 1) ((MvPolynomial.X 0 ^ 2 - MvPolynomial.C (1 / 2 : ℝ)) ^ 2) := by rfl

/-- Global minimizers `f^*_±(x) = ± (√2 / 2)` in `TorusSobolevReal 1 m` for Example 5.2.1
(line 508). -/
def exampleAlgMin (m : ℕ) (s : ℝ) : TorusSobolevReal 1 m :=
  constSobolevReal m (s * Real.sqrt 2 / 2)
theorem exampleAlgMin_def (m : ℕ) (s : ℝ) :
    exampleAlgMin m s = constSobolevReal m (s * Real.sqrt 2 / 2) := by rfl

theorem exampleAlgMin_mem_sobolevBallReal {m : ℕ} {s : ℝ} (hs : s = 1 ∨ s = -1) :
    exampleAlgMin m s ∈ sobolevBallReal 1 m := by
  rw [exampleAlgMin_def]; refine constSobolevReal_mem_sobolevBallReal ?_
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rcases hs with rfl | rfl
  · rw [one_mul, abs_of_nonneg (by positivity)]; nlinarith
  · rw [neg_one_mul, neg_div, abs_neg, abs_of_nonneg (by positivity)]; nlinarith

/-- Exact objective formula `algSobolevObj = (f(0)^2 - 1/2)^2` for Example 5.2.1 on any
supercritical Sobolev space `H^m(T)` with `1 ≤ m` (`1 < 2 * m`). -/
theorem algSobolevObj_exampleAlg {m : ℕ}
    (hm : 1 + 2 * maxDerivOrder (Fin.elim0 : Fin 0 → Fin 1 → ℕ) < 2 * m)
    (f : TorusSobolevReal 1 m) :
    algSobolevObj exampleAlgL exampleAlgP Fin.elim0 hm f =
      (evalDerivTorusReal 1 m 0 (by simpa [maxDerivOrder_def] using hm) f 0 ^ 2 - 1 / 2) ^ 2 := by
  rw [exampleAlgP_def, algSobolevObj_exampleAlgL_constCoeffPoly]; simp

theorem algSobolevObj_exampleAlg_nonneg {m : ℕ}
    (hm : 1 + 2 * maxDerivOrder (Fin.elim0 : Fin 0 → Fin 1 → ℕ) < 2 * m)
    (f : TorusSobolevReal 1 m) :
    0 ≤ algSobolevObj exampleAlgL exampleAlgP Fin.elim0 hm f := by
  rw [algSobolevObj_exampleAlg]; positivity

theorem algSobolevObj_exampleAlg_min {m : ℕ}
    (hm : 1 + 2 * maxDerivOrder (Fin.elim0 : Fin 0 → Fin 1 → ℕ) < 2 * m)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    algSobolevObj exampleAlgL exampleAlgP Fin.elim0 hm (exampleAlgMin m s) = 0 := by
  rw [algSobolevObj_exampleAlg, exampleAlgMin_def, evalDerivTorusReal_zero_constSobolevReal]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rcases hs with rfl | rfl <;> (rw [mul_div_assoc]; nlinarith)

/-- Exact identification of the `ρ = 0` harmonic truncation in Example 5.2.1:
`algTruncPoly exampleAlgL exampleAlgP Fin.elim0 0 = (c_0^2 - 1/2)^2 ∈ hermitianSOS 1 2 0`. -/
theorem algTruncPoly_exampleAlg_zero_mem_quadModule (m : ℕ) :
    algTruncPoly exampleAlgL exampleAlgP Fin.elim0 0 ∈ quadModule 1 m 2 0 := by
  let q₀ : SobolevPoly 1 := polyMul modeZeroVar modeZeroVar - (1 / 2 : ℂ) • polyOne 1
  have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  have hq₀_H : IsHermitianPoly q₀ :=
    (isHermitianPoly_modeZeroVar.polyMul isHermitianPoly_modeZeroVar).sub
      (by rw [h12]; exact isHermitianPoly_polyOne.smul_real (1 / 2))
  have hq₀_sub : inPolySubspace 2 0 q₀ := by
    rw [inPolySubspace_def]
    exact ⟨(SobolevPoly.algebraicDegree_sub_le _ _).trans
        (max_le ((algebraicDegree_polyMul_le _ _).trans
            (by have := algebraicDegree_modeZeroVar_le; omega))
          ((SobolevPoly.algebraicDegree_smul_le _ _).trans (by simp))),
      (SobolevPoly.harmonicDegree_sub_le _ _).trans
        (max_le ((harmonicDegree_polyMul_le _ _).trans
            (max_le harmonicDegree_modeZeroVar_le harmonicDegree_modeZeroVar_le))
          ((SobolevPoly.harmonicDegree_smul_le _ _).trans (by simp)))⟩
  have hsq_mem : polyMul (polyStar q₀) q₀ ∈ quadModule 1 m 2 0 :=
    hermitianSOS_subset_quadModule 1 m 2 0 (polyMul_polyStar_self_mem_hermitianSOS hq₀_sub)
  have heq : algTruncPoly exampleAlgL exampleAlgP Fin.elim0 0 = polyMul (polyStar q₀) q₀ := by
    rw [isHermitianPoly_iff.1 hq₀_H]
    refine eq_of_harmonicDegree_zero_of_evalRealPoly_eq
      (isHermitianPoly_algTruncPoly _ _ _ 0) (hq₀_H.polyMul hq₀_H)
      (harmonicDegree_algTruncPoly_le _ _ _ 0)
      ((harmonicDegree_polyMul_le _ _).trans
        (max_le (inPolySubspace_def _ _ _ ▸ hq₀_sub).2 (inPolySubspace_def _ _ _ ▸ hq₀_sub).2))
      fun t _ ↦ ?_
    rw [evalRealPoly_algTruncPoly_fourierTransformReal _ _ _ remark1Supercritical 0,
      truncSobolevReal_zero_constSobolevReal, algSobolevObj_exampleAlg,
      evalDerivTorusReal_zero_constSobolevReal,
      evalRealPoly_polyMul_of_isHermitianPoly hq₀_H hq₀_H]
    have hq₀_ev : evalRealPoly q₀ (fourierTransformReal 1 1 (constSobolevReal 1 t)) =
        t ^ 2 - 1 / 2 := by
      change evalRealPoly (polyMul modeZeroVar modeZeroVar - (1 / 2 : ℂ) • polyOne 1) _ = _
      rw [h12, evalRealPoly_sub, evalRealPoly_smul_real, evalRealPoly_polyOne,
        evalRealPoly_polyMul_of_isHermitianPoly isHermitianPoly_modeZeroVar
          isHermitianPoly_modeZeroVar, evalRealPoly_modeZeroVar_constSobolevReal]
      ring
    rw [hq₀_ev, sq]
  rw [heq]; exact hsq_mem

/-- **Example 5.2.1 (lines 497–510, exact relaxation at `r = 2, ρ = 0`)**: On any supercritical
Sobolev space `H^m(T)` with `1 ≤ m` (`1 < 2 * m`), the algebraic Sobolev POP with `L(g) = g(0)`
and `P(t) = (t^2 - 1/2)^2` has exact optimal value `p^* = 0`, attained at `f^*_± = ± √2 / 2 ∈ B_ℝ`,
and the outer moment-SOS relaxation is already exact at `r = 2, ρ = 0`:
`p^{out}_{2,0} = p^* = 0`. -/
theorem exampleAlg_exact_relaxation {m : ℕ}
    (hm : 1 + 2 * maxDerivOrder (Fin.elim0 : Fin 0 → Fin 1 → ℕ) < 2 * m) :
    algPOPOut m exampleAlgL exampleAlgP Fin.elim0 2 0 = 0 ∧
      algPOPVal exampleAlgL exampleAlgP Fin.elim0 hm = 0 := by
  have hval_eq : algPOPVal exampleAlgL exampleAlgP Fin.elim0 hm = 0 := by
    rw [algPOPVal_def]
    refine IsLeast.csInf_eq ⟨⟨exampleAlgMin m 1,
        exampleAlgMin_mem_sobolevBallReal (Or.inl rfl),
        algSobolevObj_exampleAlg_min hm (Or.inl rfl)⟩,
      by rintro _ ⟨f, _, rfl⟩; exact algSobolevObj_exampleAlg_nonneg hm f⟩
  have hout_nonneg : 0 ≤ algPOPOut m exampleAlgL exampleAlgP Fin.elim0 2 0 := by
    rw [algPOPOut_def, harmonicPOPOut_eq_sInf_fullOuterMomentCone]
    refine le_csInf ⟨_, _, (diracZero_mem_fullOuterMomentCone_slice m 2 0).1,
      (diracZero_mem_fullOuterMomentCone_slice m 2 0).2, rfl⟩ ?_
    rintro _ ⟨y, ⟨_, hyQ⟩, _, rfl⟩
    exact hyQ _ (algTruncPoly_exampleAlg_zero_mem_quadModule m)
  have hout_le : algPOPOut m exampleAlgL exampleAlgP Fin.elim0 2 0 ≤
      algPOPTruncVal m exampleAlgL exampleAlgP Fin.elim0 0 := by
    rw [algPOPOut_def, algPOPTruncVal_def]
    exact harmonicPOPOut_le_harmonicPOPVal
      (algebraicDegree_le_of_mem_quadModule (algTruncPoly_exampleAlg_zero_mem_quadModule m))
      (harmonicDegree_algTruncPoly_le _ _ _ 0)
  have htrunc_le : algPOPTruncVal m exampleAlgL exampleAlgP Fin.elim0 0 ≤ 0 := by
    rw [algPOPTruncVal_def, harmonicPOPVal_eq_harmonicFourierVal, harmonicFourierVal_def]
    obtain ⟨c₀, _, hc₀min⟩ :=
      harmonicFourier_attained (m := m) (algTruncPoly exampleAlgL exampleAlgP Fin.elim0 0)
    have hbdd : BddBelow (evalRealPoly (algTruncPoly exampleAlgL exampleAlgP Fin.elim0 0) ''
        fourierEllipsoidReal 1 m) :=
      ⟨evalRealPoly _ c₀, by rintro _ ⟨c, hc, rfl⟩; exact hc₀min c hc⟩
    calc sInf (evalRealPoly (algTruncPoly exampleAlgL exampleAlgP Fin.elim0 0) ''
            fourierEllipsoidReal 1 m)
        ≤ evalRealPoly (algTruncPoly exampleAlgL exampleAlgP Fin.elim0 0)
            (fourierTransformReal 1 m (exampleAlgMin m 1)) :=
          csInf_le hbdd ⟨fourierTransformReal 1 m (exampleAlgMin m 1),
            fourierTransformReal_mem_fourierEllipsoidReal_alg
              (exampleAlgMin_mem_sobolevBallReal (Or.inl rfl)), rfl⟩
      _ = 0 := by
          rw [evalRealPoly_algTruncPoly_fourierTransformReal _ _ _ hm 0,
            exampleAlgMin_def, truncSobolevReal_zero_constSobolevReal,
            ← exampleAlgMin_def, algSobolevObj_exampleAlg_min hm (Or.inl rfl)]
  exact ⟨by linarith, hval_eq⟩

end Example521

end PointEvalAndExamples

end Papers.arxiv_2401_07734
