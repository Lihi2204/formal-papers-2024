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

public import Papers.arxiv_2401_07734.ConeApproximation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Harmonic Sobolev Polynomial Optimization Problems (Section 5.1)

Formalization of Section 5.1 (Harmonic Sobolev POP), Theorem 1, and
Example 5.1.1 of Didier Henrion and Alessandro Rudi, *Solving Moment and Polynomial Optimization
Problems on Sobolev Spaces*, arXiv:2401.07734v3,
`sobolevmoments-arxiv3.tex` (lines 336–403).

## Main declarations

* `Papers.arxiv_2401_07734.polySupportWithZero`, `Papers.arxiv_2401_07734.polyIndexCard`,
  `Papers.arxiv_2401_07734.polyIndexTuple`, `Papers.arxiv_2401_07734.polyIndexZero`,
  `Papers.arxiv_2401_07734.polyLinearObj`: canonical finite support tuple covering
  `insert 0 p.support` and linear objective `v ↦ (∑ i, p (A i) * v i).re`.
* `Papers.arxiv_2401_07734.harmonicPOPVal`,
  `Papers.arxiv_2401_07734.harmonicProbBallVal`,
  `Papers.arxiv_2401_07734.harmonicFourierVal`,
  `Papers.arxiv_2401_07734.harmonicProbEllipsoidVal`,
  `Papers.arxiv_2401_07734.harmonicMomentLPVal`: the five equivalent formulations of the harmonic
  Sobolev POP (`\eqref{hspop}` through `\eqref{hlp}`), attainment (`harmonicPOP_attained`), and
  their mutual equalities for all `n, m : ℕ`.
* `Papers.arxiv_2401_07734.harmonicPOPOut`, `Papers.arxiv_2401_07734.harmonicPOPInn`,
  `Papers.arxiv_2401_07734.nonempty_innerMomentSlice`,
  `Papers.arxiv_2401_07734.theorem_one_harmonic_momsos`: outer and inner moment-SOS hierarchies
  and Theorem 1 establishing monotonicity, sandwiching, and exact
  convergence at fixed harmonic relaxation order `ρ = p.harmonicDegree` for all `m : ℕ`.
* `Papers.arxiv_2401_07734.exampleHarmonicRealObj`,
  `Papers.arxiv_2401_07734.exampleHarmonicHermPoly`,
  `Papers.arxiv_2401_07734.exampleHarmonicCosMin`: Example 5.1.1 (lines 387–403) in both the
  real-coefficient display formulation and the Hermitian real-Sobolev formulation on
  `sobolevBallReal 1 0`, including exact relaxation `p^{out}_{2,1} = p^* = 0` at `r = 2, ρ = 1`.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2401_07734

/-! ### Private Auxiliary Helpers -/

section PrivateHelpers

private lemma zero_mem_fourierEllipsoidReal' (n m : ℕ) :
    (0 : LpReal n) ∈ fourierEllipsoidReal n m := by
  rw [fourierEllipsoidReal_eq_diagWeightOpReal_image]
  exact ⟨0, by simp, map_zero _⟩

private lemma fourierTransformReal_mem_fourierEllipsoidReal {n m : ℕ} {f : TorusSobolevReal n m}
    (hf : f ∈ sobolevBallReal n m) :
    fourierTransformReal n m f ∈ fourierEllipsoidReal n m := by
  rw [fourierEllipsoidReal_eq_diagWeightOpReal_image]
  refine ⟨(invFourierDiagEquivReal n m).symm f, ?_, ?_⟩
  · simpa [Metric.mem_closedBall, dist_zero_right] using mem_sobolevBallReal_iff.1 hf
  · rw [← fourierTransformReal_invFourierDiagEquivReal, LinearIsometryEquiv.apply_symm_apply]

private lemma fourierMonomial_truncModeLpReal' {n ρ : ℕ} {a : Multiset (Fin n → ℤ)}
    (ha : harmonicDegree a ≤ ρ) (c : LpReal n) :
    fourierMonomial a (truncModeLpReal n ρ c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      fourierMonomial a (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) := by
  induction a using Multiset.induction_on with
  | empty => simp
  | cons v a ih =>
    have hv : v ∈ modeBoxInt n ρ := mem_modeBoxInt_iff.2 fun i ↦
      (natAbs_le_harmonicDegree (Multiset.mem_cons_self v a) i).trans ha
    have ha' : harmonicDegree a ≤ ρ := harmonicDegree_le_iff.2 fun w hw ↦
      harmonicDegree_le_iff.1 ha w (Multiset.mem_cons_of_mem hw)
    rw [fourierMonomial_cons, fourierMonomial_cons, truncModeLpReal_apply, ite_eq_left hv, ih ha']

private lemma evalRealPoly_truncModeLpReal' {n ρ : ℕ} {p : SobolevPoly n}
    (hp : p.harmonicDegree ≤ ρ) (c : LpReal n) :
    evalRealPoly p (truncModeLpReal n ρ c) = evalRealPoly p c := by
  rw [evalRealPoly_def, evalRealPoly_def, evalFourierPoly_def, evalFourierPoly_def]
  congr 1
  refine Finsupp.sum_congr fun a ha ↦ ?_
  rw [fourierMonomial_truncModeLpReal' (SobolevPoly.harmonicDegree_le_iff.1 hp a ha) c]

private lemma norm_evalPoly_le_of_mem_sobolevBallReal {n m : ℕ} (p : SobolevPoly n)
    {f : TorusSobolevReal n m} (hf : f ∈ sobolevBallReal n m) :
    ‖evalPoly p (f : TorusSobolev n m)‖ ≤ ∑ a ∈ p.support, ‖p a‖ := by
  rw [evalPoly_def, Finsupp.sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (norm_sobolevMonomial_le_of_mem_sobolevBall a (by simpa [mem_sobolevBall_iff] using hf))

private lemma norm_evalFourierPoly_le_of_mem_fourierEllipsoidReal' {n m : ℕ} (p : SobolevPoly n)
    {c : LpReal n} (hc : c ∈ fourierEllipsoidReal n m) :
    ‖evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)‖ ≤ ∑ a ∈ p.support, ‖p a‖ := by
  have hf := invFourierEllipsoidReal_mem_sobolevBallReal hc
  have heq : evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) =
      evalPoly p (invFourierEllipsoidReal n m c : TorusSobolev n m) := by
    rw [← evalFourierPoly_fourierTransform, ← coe_fourierTransformReal,
      fourierTransformReal_invFourierEllipsoidReal hc]
  rw [heq]
  exact norm_evalPoly_le_of_mem_sobolevBallReal p hf

private lemma integrableOn_evalPoly {n m : ℕ} (p : SobolevPoly n)
    (μ : Measure (TorusSobolevReal n m)) [IsFiniteMeasure μ] :
    IntegrableOn (fun f : TorusSobolevReal n m ↦ evalPoly p (f : TorusSobolev n m))
      (sobolevBallReal n m) μ :=
  Integrable.of_bound
    ((continuous_evalPoly (m := m) p).comp continuous_subtype_val).aestronglyMeasurable
    (∑ a ∈ p.support, ‖p a‖) <| by
      filter_upwards [ae_restrict_mem (measurableSet_sobolevBallReal n m)] with f hf
      exact norm_evalPoly_le_of_mem_sobolevBallReal p hf

private lemma integrableOn_evalFourierPoly {n m : ℕ} (p : SobolevPoly n)
    (ν : Measure (LpReal n)) [IsFiniteMeasure ν] :
    IntegrableOn (fun c : LpReal n ↦ evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
      (fourierEllipsoidReal n m) ν :=
  Integrable.of_bound
    ((continuous_evalFourierPoly p).comp continuous_subtype_val).aestronglyMeasurable
    (∑ a ∈ p.support, ‖p a‖) <| by
      filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
      exact norm_evalFourierPoly_le_of_mem_fourierEllipsoidReal' p hc

private lemma fourierMomentReal_zero' {n m : ℕ} (ν : Measure (LpReal n)) :
    fourierMomentReal m ν 0 = ((ν.restrict (fourierEllipsoidReal n m)).real Set.univ : ℂ) := by
  rw [fourierMomentReal_def]
  simp only [fourierMonomial_zero, integral_const, Complex.real_smul, mul_one]

private lemma evalPoly_re_eq_evalRealPoly_fourierTransformReal {n m : ℕ} (p : SobolevPoly n)
    (f : TorusSobolevReal n m) :
    (evalPoly p (f : TorusSobolev n m)).re = evalRealPoly p (fourierTransformReal n m f) := by
  rw [evalRealPoly_def, coe_fourierTransformReal, evalFourierPoly_fourierTransform]

private lemma image_evalRealPoly_fourierEllipsoidReal_eq {n m : ℕ} (p : SobolevPoly n) :
    evalRealPoly p '' fourierEllipsoidReal n m =
      (fun f : TorusSobolevReal n m ↦ (evalPoly p (f : TorusSobolev n m)).re) ''
        sobolevBallReal n m := by
  ext t; constructor
  · rintro ⟨c, hc, rfl⟩
    refine ⟨invFourierEllipsoidReal n m c, invFourierEllipsoidReal_mem_sobolevBallReal hc, ?_⟩
    dsimp only
    rw [evalPoly_re_eq_evalRealPoly_fourierTransformReal,
      fourierTransformReal_invFourierEllipsoidReal hc]
  · rintro ⟨f, hf, rfl⟩
    exact ⟨fourierTransformReal n m f, fourierTransformReal_mem_fourierEllipsoidReal hf,
      (evalPoly_re_eq_evalRealPoly_fourierTransformReal p f).symm⟩

end PrivateHelpers

/-! ### 1. Canonical Support Index Tuple and Linear Objective -/

section SupportAndObjective

/-- Finite index set `insert 0 p.support` guaranteeing inclusion of the mass index `0`. -/
def polySupportWithZero {n : ℕ} (p : SobolevPoly n) : Finset (Multiset (Fin n → ℤ)) :=
  insert 0 p.support

theorem polySupportWithZero_def {n : ℕ} (p : SobolevPoly n) :
    polySupportWithZero p = insert 0 p.support := by rfl

theorem zero_mem_polySupportWithZero {n : ℕ} (p : SobolevPoly n) :
    (0 : Multiset (Fin n → ℤ)) ∈ polySupportWithZero p := by
  rw [polySupportWithZero_def]
  exact Finset.mem_insert_self 0 p.support

/-- Cardinality of the canonical support index tuple `insert 0 p.support`. -/
def polyIndexCard {n : ℕ} (p : SobolevPoly n) : ℕ :=
  (polySupportWithZero p).card

theorem polyIndexCard_def {n : ℕ} (p : SobolevPoly n) :
    polyIndexCard p = (polySupportWithZero p).card := by rfl

/-- Canonical injective tuple enumerating `insert 0 p.support`. -/
def polyIndexTuple {n : ℕ} (p : SobolevPoly n) :
    Fin (polyIndexCard p) → Multiset (Fin n → ℤ) :=
  fun i ↦ ((polySupportWithZero p).equivFin.symm (Fin.cast (polyIndexCard_def p) i) :
    Multiset (Fin n → ℤ))

theorem polyIndexTuple_def {n : ℕ} (p : SobolevPoly n) (i : Fin (polyIndexCard p)) :
    polyIndexTuple p i =
      ((polySupportWithZero p).equivFin.symm (Fin.cast (polyIndexCard_def p) i) :
        Multiset (Fin n → ℤ)) := by rfl

/-- Canonical coordinate index `i₀` satisfying `polyIndexTuple p i₀ = 0`. -/
def polyIndexZero {n : ℕ} (p : SobolevPoly n) : Fin (polyIndexCard p) :=
  Fin.cast (polyIndexCard_def p).symm
    ((polySupportWithZero p).equivFin ⟨0, zero_mem_polySupportWithZero p⟩)

theorem polyIndexZero_def {n : ℕ} (p : SobolevPoly n) :
    polyIndexZero p =
      Fin.cast (polyIndexCard_def p).symm
        ((polySupportWithZero p).equivFin ⟨0, zero_mem_polySupportWithZero p⟩) := by rfl

theorem polyIndexTuple_injective {n : ℕ} (p : SobolevPoly n) :
    Function.Injective (polyIndexTuple p) :=
  Subtype.val_injective.comp <|
    (polySupportWithZero p).equivFin.symm.injective.comp (Fin.cast_injective _)

@[simp] theorem polyIndexTuple_polyIndexZero {n : ℕ} (p : SobolevPoly n) :
    polyIndexTuple p (polyIndexZero p) = 0 := by
  simp [polyIndexTuple_def, polyIndexZero_def]

theorem image_polyIndexTuple_univ {n : ℕ} (p : SobolevPoly n) :
    Finset.image (polyIndexTuple p) Finset.univ = polySupportWithZero p := by
  ext a
  simp only [Finset.mem_image, Finset.mem_univ, true_and, polyIndexTuple_def]
  constructor
  · rintro ⟨i, rfl⟩
    exact ((polySupportWithZero p).equivFin.symm (Fin.cast (polyIndexCard_def p) i)).2
  · intro ha
    refine ⟨Fin.cast (polyIndexCard_def p).symm ((polySupportWithZero p).equivFin ⟨a, ha⟩), ?_⟩
    simp

theorem range_polyIndexTuple {n : ℕ} (p : SobolevPoly n) :
    Set.range (polyIndexTuple p) = (polySupportWithZero p : Set (Multiset (Fin n → ℤ))) := by
  rw [← image_polyIndexTuple_univ]
  ext a
  simp

theorem support_subset_image_polyIndexTuple {n : ℕ} (p : SobolevPoly n) :
    p.support ⊆ Finset.image (polyIndexTuple p) Finset.univ := by
  rw [image_polyIndexTuple_univ, polySupportWithZero_def]
  exact Finset.subset_insert 0 p.support

@[simp] theorem indexAlgDegree_polyIndexTuple {n : ℕ} (p : SobolevPoly n) :
    indexAlgDegree (polyIndexTuple p) = p.algebraicDegree := by
  rw [indexAlgDegree_def, show (Finset.univ.sup fun i ↦ algebraicDegree (polyIndexTuple p i)) =
      (Finset.image (polyIndexTuple p) Finset.univ).sup algebraicDegree from
      (Finset.sup_image Finset.univ (polyIndexTuple p) algebraicDegree).symm,
    image_polyIndexTuple_univ, polySupportWithZero_def, Finset.sup_insert,
    show algebraicDegree (0 : Multiset (Fin n → ℤ)) = 0 by simp [algebraicDegree_def],
    SobolevPoly.algebraicDegree_def]
  exact Nat.zero_max _

@[simp] theorem indexHarmDegree_polyIndexTuple {n : ℕ} (p : SobolevPoly n) :
    indexHarmDegree (polyIndexTuple p) = p.harmonicDegree := by
  rw [indexHarmDegree_def, show (Finset.univ.sup fun i ↦ harmonicDegree (polyIndexTuple p i)) =
      (Finset.image (polyIndexTuple p) Finset.univ).sup harmonicDegree from
      (Finset.sup_image Finset.univ (polyIndexTuple p) harmonicDegree).symm,
    image_polyIndexTuple_univ, polySupportWithZero_def, Finset.sup_insert,
    show harmonicDegree (0 : Multiset (Fin n → ℤ)) = 0 by simp [harmonicDegree_def],
    SobolevPoly.harmonicDegree_def]
  exact Nat.zero_max _

/-- Real linear objective `v ↦ (∑ i, p (A i) * v i).re` on truncated moment vectors. -/
def polyLinearObj {n N : ℕ} (p : SobolevPoly n) (A : Fin N → Multiset (Fin n → ℤ))
    (v : Fin N → ℂ) : ℝ :=
  (∑ i : Fin N, p (A i) * v i).re

theorem polyLinearObj_def {n N : ℕ} (p : SobolevPoly n) (A : Fin N → Multiset (Fin n → ℤ))
    (v : Fin N → ℂ) : polyLinearObj p A v = (∑ i : Fin N, p (A i) * v i).re := by rfl

theorem continuous_polyLinearObj {n N : ℕ} (p : SobolevPoly n)
    (A : Fin N → Multiset (Fin n → ℤ)) : Continuous (polyLinearObj p A) :=
  Complex.continuous_re.comp <|
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul (continuous_apply i)

theorem sum_poly_mul_eq_rieszEval {n N : ℕ} {p : SobolevPoly n}
    {A : Fin N → Multiset (Fin n → ℤ)} (hA : Function.Injective A)
    (hsupp : p.support ⊆ Finset.image A Finset.univ) (y : Multiset (Fin n → ℤ) → ℂ) :
    ∑ i : Fin N, p (A i) * y (A i) = rieszEval y p := by
  rw [rieszEval_def, Finsupp.sum]
  calc ∑ i : Fin N, p (A i) * y (A i)
      = ∑ a ∈ Finset.image A Finset.univ, p a * y a :=
        (Finset.sum_image (f := fun a ↦ p a * y a) fun i _ j _ hij ↦ hA hij).symm
    _ = ∑ a ∈ p.support, p a * y a :=
        (Finset.sum_subset hsupp fun a _ ha ↦ by
          rw [Finsupp.notMem_support_iff.1 ha, zero_mul]).symm

theorem polyLinearObj_eq_rieszEval_re {n N : ℕ} {p : SobolevPoly n}
    {A : Fin N → Multiset (Fin n → ℤ)} (hA : Function.Injective A)
    (hsupp : p.support ⊆ Finset.image A Finset.univ) (y : Multiset (Fin n → ℤ) → ℂ) :
    polyLinearObj p A (fun i ↦ y (A i)) = (rieszEval y p).re := by
  rw [polyLinearObj_def, sum_poly_mul_eq_rieszEval hA hsupp y]

theorem evalPoly_im_eq_zero_of_isHermitian {n m : ℕ} {p : SobolevPoly n}
    (hp : IsHermitianPoly p) (f : TorusSobolevReal n m) :
    (evalPoly p (f : TorusSobolev n m)).im = 0 := by
  rw [← evalFourierPoly_fourierTransform, ← coe_fourierTransformReal]
  exact hp.evalFourierPoly_im_eq_zero (fourierTransformReal n m f)

theorem sum_poly_mul_im_eq_zero_of_mem_outerMomentCone {n m N r ρ : ℕ} {p : SobolevPoly n}
    (hp : IsHermitianPoly p) {A : Fin N → Multiset (Fin n → ℤ)} (hA : Function.Injective A)
    (hsupp : p.support ⊆ Finset.image A Finset.univ) {v : Fin N → ℂ}
    (hv : v ∈ outerMomentCone n m N r ρ A) :
    (∑ i : Fin N, p (A i) * v i).im = 0 := by
  rcases mem_outerMomentCone_iff.1 hv with ⟨y, hyH, _, hvy⟩
  have hsum : ∑ i : Fin N, p (A i) * v i = rieszEval y p := by
    simp_rw [hvy]
    exact sum_poly_mul_eq_rieszEval hA hsupp y
  rw [hsum]
  exact rieszEval_im_eq_zero hyH hp

end SupportAndObjective

/-! ### 2. Five Equivalent Formulations of the Harmonic Sobolev POP and Attainment -/

section EquivalentFormulations

/-- Harmonic Sobolev POP value `p^* = inf_{f ∈ B_ℝ} p(f)` (`\eqref{hspop}`, line 340). -/
def harmonicPOPVal (n m : ℕ) (p : SobolevPoly n) : ℝ :=
  sInf ((fun f : TorusSobolevReal n m ↦ (evalPoly p (f : TorusSobolev n m)).re) ''
    sobolevBallReal n m)

theorem harmonicPOPVal_def (n m : ℕ) (p : SobolevPoly n) :
    harmonicPOPVal n m p =
      sInf ((fun f : TorusSobolevReal n m ↦ (evalPoly p (f : TorusSobolev n m)).re) ''
        sobolevBallReal n m) := by rfl

/-- Linear relaxation over probability measures `P(B_ℝ)` on the Sobolev ball (line 350). -/
def harmonicProbBallVal (n m : ℕ) (p : SobolevPoly n) : ℝ :=
  sInf {t : ℝ | ∃ μ : Measure (TorusSobolevReal n m), IsProbabilityMeasure μ ∧
    μ (sobolevBallReal n m)ᶜ = 0 ∧
    t = (∫ f in sobolevBallReal n m, evalPoly p (f : TorusSobolev n m) ∂μ).re}

theorem harmonicProbBallVal_def (n m : ℕ) (p : SobolevPoly n) :
    harmonicProbBallVal n m p =
      sInf {t : ℝ | ∃ μ : Measure (TorusSobolevReal n m), IsProbabilityMeasure μ ∧
        μ (sobolevBallReal n m)ᶜ = 0 ∧
        t = (∫ f in sobolevBallReal n m, evalPoly p (f : TorusSobolev n m) ∂μ).re} := by rfl

/-- Harmonic Fourier POP value `inf_{c ∈ E_ℝ} p(c)` on the Fourier ellipsoid (line 355). -/
def harmonicFourierVal (n m : ℕ) (p : SobolevPoly n) : ℝ :=
  sInf (evalRealPoly p '' fourierEllipsoidReal n m)

theorem harmonicFourierVal_def (n m : ℕ) (p : SobolevPoly n) :
    harmonicFourierVal n m p = sInf (evalRealPoly p '' fourierEllipsoidReal n m) := by rfl

/-- Linear relaxation over probability measures `P(E_ℝ)` on the Fourier ellipsoid (line 359). -/
def harmonicProbEllipsoidVal (n m : ℕ) (p : SobolevPoly n) : ℝ :=
  sInf {t : ℝ | ∃ ν : Measure (LpReal n), IsProbabilityMeasure ν ∧
    ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
    t = (∫ c in fourierEllipsoidReal n m,
      evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν).re}

theorem harmonicProbEllipsoidVal_def (n m : ℕ) (p : SobolevPoly n) :
    harmonicProbEllipsoidVal n m p =
      sInf {t : ℝ | ∃ ν : Measure (LpReal n), IsProbabilityMeasure ν ∧
        ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
        t = (∫ c in fourierEllipsoidReal n m,
          evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν).re} := by rfl

/-- Moment linear program value `\min_{y ∈ C(A), y_∅ = 1} ∑ p_a y_a` (`\eqref{hlp}`, line 363). -/
def harmonicMomentLPVal (n m : ℕ) (p : SobolevPoly n) : ℝ :=
  sInf (polyLinearObj p (polyIndexTuple p) ''
    sobolevMomentSlice n m (polyIndexCard p) (polyIndexTuple p) (polyIndexZero p))

theorem harmonicMomentLPVal_def (n m : ℕ) (p : SobolevPoly n) :
    harmonicMomentLPVal n m p =
      sInf (polyLinearObj p (polyIndexTuple p) ''
        sobolevMomentSlice n m (polyIndexCard p) (polyIndexTuple p) (polyIndexZero p)) := by rfl

/-- Attainment of the harmonic Fourier POP minimum for all `n, m : ℕ`, proved by finite-harmonic
truncation and compactness of `truncModeLpReal n p.harmonicDegree '' fourierEllipsoidReal n m`. -/
theorem harmonicFourier_attained {n m : ℕ} (p : SobolevPoly n) :
    ∃ c₀ ∈ fourierEllipsoidReal n m,
      ∀ c ∈ fourierEllipsoidReal n m, evalRealPoly p c₀ ≤ evalRealPoly p c := by
  let K : Set (LpReal n) := truncModeLpReal n p.harmonicDegree '' fourierEllipsoidReal n m
  have hK_comp : IsCompact K := isCompact_truncModeLpReal_image n m p.harmonicDegree
  have hK_ne : K.Nonempty := ⟨truncModeLpReal n p.harmonicDegree 0, 0,
    zero_mem_fourierEllipsoidReal' n m, rfl⟩
  obtain ⟨x₀, hx₀K, hx₀min⟩ := hK_comp.exists_isMinOn hK_ne (continuous_evalRealPoly p).continuousOn
  rcases hx₀K with ⟨c₀, hc₀, rfl⟩
  refine ⟨c₀, hc₀, fun c hc ↦ ?_⟩
  rw [← evalRealPoly_truncModeLpReal' le_rfl c₀, ← evalRealPoly_truncModeLpReal' le_rfl c]
  exact hx₀min ⟨c, hc, rfl⟩

/-- Attainment of the harmonic Sobolev POP minimum on `sobolevBallReal n m` for all `n, m : ℕ`
(line 346). -/
theorem harmonicPOP_attained {n m : ℕ} (p : SobolevPoly n) :
    ∃ f₀ ∈ sobolevBallReal n m, ∀ f ∈ sobolevBallReal n m,
      (evalPoly p (f₀ : TorusSobolev n m)).re ≤ (evalPoly p (f : TorusSobolev n m)).re := by
  obtain ⟨c₀, hc₀, hc₀min⟩ := harmonicFourier_attained (m := m) p
  refine ⟨invFourierEllipsoidReal n m c₀, invFourierEllipsoidReal_mem_sobolevBallReal hc₀,
    fun f hf ↦ ?_⟩
  rw [evalPoly_re_eq_evalRealPoly_fourierTransformReal,
    evalPoly_re_eq_evalRealPoly_fourierTransformReal,
    fourierTransformReal_invFourierEllipsoidReal hc₀]
  exact hc₀min (fourierTransformReal n m f) (fourierTransformReal_mem_fourierEllipsoidReal hf)

theorem harmonicPOPVal_eq_harmonicFourierVal (n m : ℕ) (p : SobolevPoly n) :
    harmonicPOPVal n m p = harmonicFourierVal n m p := by
  rw [harmonicPOPVal_def, harmonicFourierVal_def, image_evalRealPoly_fourierEllipsoidReal_eq]

theorem harmonicPOPVal_eq_harmonicProbBallVal (n m : ℕ) (p : SobolevPoly n) :
    harmonicPOPVal n m p = harmonicProbBallVal n m p := by
  obtain ⟨f₀, hf₀, hf₀min⟩ := harmonicPOP_attained (m := m) p
  have hleast_pop : IsLeast
      ((fun f : TorusSobolevReal n m ↦ (evalPoly p (f : TorusSobolev n m)).re) ''
        sobolevBallReal n m)
      (evalPoly p (f₀ : TorusSobolev n m)).re :=
    ⟨⟨f₀, hf₀, rfl⟩, by rintro _ ⟨f, hf, rfl⟩; exact hf₀min f hf⟩
  have hleast_prob : IsLeast
      {t : ℝ | ∃ μ : Measure (TorusSobolevReal n m), IsProbabilityMeasure μ ∧
        μ (sobolevBallReal n m)ᶜ = 0 ∧
        t = (∫ f in sobolevBallReal n m, evalPoly p (f : TorusSobolev n m) ∂μ).re}
      (evalPoly p (f₀ : TorusSobolev n m)).re := by
    refine ⟨?_, ?_⟩
    · have hsupp : (Measure.dirac f₀) (sobolevBallReal n m)ᶜ = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_sobolevBallReal n m).compl]
        simp [Set.indicator_of_notMem, hf₀]
      refine ⟨Measure.dirac f₀, inferInstance, hsupp, ?_⟩
      rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]
      have hdir : ∫ f : TorusSobolevReal n m, evalPoly p (f : TorusSobolev n m) ∂Measure.dirac f₀ =
          evalPoly p (f₀ : TorusSobolev n m) :=
        integral_dirac' (f := fun f : TorusSobolevReal n m ↦ evalPoly p (f : TorusSobolev n m)) f₀
          ((continuous_evalPoly (m := m) p).comp continuous_subtype_val).stronglyMeasurable
      rw [hdir]
    · rintro _ ⟨μ, hprob, hsupp, rfl⟩
      have : IsProbabilityMeasure μ := hprob
      have hint : IntegrableOn
          (fun f : TorusSobolevReal n m ↦ evalPoly p (f : TorusSobolev n m))
          (sobolevBallReal n m) μ := integrableOn_evalPoly p μ
      have hre : (∫ f in sobolevBallReal n m, evalPoly p (f : TorusSobolev n m) ∂μ).re =
          ∫ f in sobolevBallReal n m, (evalPoly p (f : TorusSobolev n m)).re ∂μ := by
        simpa using (Complex.reCLM.integral_comp_comm hint).symm
      rw [hre]
      have hmass : μ.real (sobolevBallReal n m) = 1 := by
        have h1 : (μ.restrict (sobolevBallReal n m)).real Set.univ = 1 := by
          rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]
          simp [Measure.real]
        simpa [Measure.real] using h1
      calc (evalPoly p (f₀ : TorusSobolev n m)).re
          = ∫ _ in sobolevBallReal n m, (evalPoly p (f₀ : TorusSobolev n m)).re ∂μ := by
            rw [setIntegral_const, smul_eq_mul, hmass, one_mul]
        _ ≤ ∫ f in sobolevBallReal n m, (evalPoly p (f : TorusSobolev n m)).re ∂μ := by
            refine integral_mono_ae (integrable_const _) (Complex.reCLM.integrable_comp hint) ?_
            filter_upwards [ae_restrict_mem (measurableSet_sobolevBallReal n m)] with f hf
            exact hf₀min f hf
  rw [harmonicPOPVal_def, harmonicProbBallVal_def, hleast_pop.csInf_eq, hleast_prob.csInf_eq]

theorem harmonicPOPVal_eq_harmonicProbEllipsoidVal (n m : ℕ) (p : SobolevPoly n) :
    harmonicPOPVal n m p = harmonicProbEllipsoidVal n m p := by
  rw [harmonicPOPVal_eq_harmonicFourierVal]
  obtain ⟨c₀, hc₀, hc₀min⟩ := harmonicFourier_attained (m := m) p
  have hleast_f : IsLeast (evalRealPoly p '' fourierEllipsoidReal n m) (evalRealPoly p c₀) :=
    ⟨⟨c₀, hc₀, rfl⟩, by rintro _ ⟨c, hc, rfl⟩; exact hc₀min c hc⟩
  have hleast_prob : IsLeast
      {t : ℝ | ∃ ν : Measure (LpReal n), IsProbabilityMeasure ν ∧
        ν (fourierEllipsoidReal n m)ᶜ = 0 ∧
        t = (∫ c in fourierEllipsoidReal n m,
          evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν).re}
      (evalRealPoly p c₀) := by
    refine ⟨?_, ?_⟩
    · have hsupp : (Measure.dirac c₀) (fourierEllipsoidReal n m)ᶜ = 0 := by
        rw [Measure.dirac_apply' _ (measurableSet_fourierEllipsoidReal n m).compl]
        simp [Set.indicator_of_notMem, hc₀]
      refine ⟨Measure.dirac c₀, inferInstance, hsupp, ?_⟩
      rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]
      have hdir : ∫ c : LpReal n,
            evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂Measure.dirac c₀ =
          evalFourierPoly p (c₀ : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :=
        integral_dirac' (f := fun c : LpReal n ↦
            evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) c₀
          ((continuous_evalFourierPoly p).comp continuous_subtype_val).stronglyMeasurable
      rw [hdir, evalRealPoly_def]
    · rintro _ ⟨ν, hprob, hsupp, rfl⟩
      have : IsProbabilityMeasure ν := hprob
      have hint : IntegrableOn
          (fun c : LpReal n ↦ evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
          (fourierEllipsoidReal n m) ν := integrableOn_evalFourierPoly p ν
      have hre : (∫ c in fourierEllipsoidReal n m,
            evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν).re =
          ∫ c in fourierEllipsoidReal n m, evalRealPoly p c ∂ν := by
        have h1 : (∫ c in fourierEllipsoidReal n m,
              evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂ν).re =
            ∫ c in fourierEllipsoidReal n m,
              (evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).re ∂ν := by
          simpa using (Complex.reCLM.integral_comp_comm hint).symm
        rw [h1]
        exact integral_congr_ae (Eventually.of_forall fun c ↦ (evalRealPoly_def p c).symm)
      rw [hre]
      have hmass : ν.real (fourierEllipsoidReal n m) = 1 := by
        have h1 : (ν.restrict (fourierEllipsoidReal n m)).real Set.univ = 1 := by
          rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]
          simp [Measure.real]
        simpa [Measure.real] using h1
      have hint_real : Integrable (evalRealPoly p) (ν.restrict (fourierEllipsoidReal n m)) := by
        have hfun : evalRealPoly p =
            fun c : LpReal n ↦ (evalFourierPoly p (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)).re :=
          funext fun c ↦ evalRealPoly_def p c
        rw [hfun]
        exact Complex.reCLM.integrable_comp hint
      calc evalRealPoly p c₀
          = ∫ _ in fourierEllipsoidReal n m, evalRealPoly p c₀ ∂ν := by
            rw [setIntegral_const, smul_eq_mul, hmass, one_mul]
        _ ≤ ∫ c in fourierEllipsoidReal n m, evalRealPoly p c ∂ν := by
            refine integral_mono_ae (integrable_const _) hint_real ?_
            filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
            exact hc₀min c hc
  rw [harmonicFourierVal_def, harmonicProbEllipsoidVal_def,
    hleast_f.csInf_eq, hleast_prob.csInf_eq]

theorem harmonicPOPVal_eq_harmonicMomentLPVal (n m : ℕ) (p : SobolevPoly n) :
    harmonicPOPVal n m p = harmonicMomentLPVal n m p := by
  rw [harmonicPOPVal_eq_harmonicProbEllipsoidVal, harmonicProbEllipsoidVal_def,
    harmonicMomentLPVal_def]
  congr 1
  ext t
  constructor
  · rintro ⟨ν, hprob, hsupp, rfl⟩
    have : IsProbabilityMeasure ν := hprob
    refine ⟨fun i ↦ fourierMomentReal m ν (polyIndexTuple p i),
      mem_sobolevMomentSlice_iff.2 ⟨?_, ?_⟩, ?_⟩
    · rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
      exact ⟨ν, inferInstance, hsupp, fun _ ↦ rfl⟩
    · rw [polyIndexTuple_polyIndexZero, fourierMomentReal_zero',
        Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)]
      simp [Measure.real]
    · rw [polyLinearObj_eq_rieszEval_re (polyIndexTuple_injective p)
        (support_subset_image_polyIndexTuple p), rieszEval_fourierMomentReal]
  · rintro ⟨v, hv, rfl⟩
    rcases mem_sobolevMomentSlice_iff.1 hv with ⟨hvC, hv1⟩
    rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff] at hvC
    rcases hvC with ⟨ν, hfin, hsupp, hν⟩
    have : IsFiniteMeasure ν := hfin
    have hprob : IsProbabilityMeasure ν := by
      have h0 := hν (polyIndexZero p)
      rw [hv1, polyIndexTuple_polyIndexZero, fourierMomentReal_zero',
        Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp)] at h0
      have hreal : ν.real Set.univ = 1 := by
        simpa using (congrArg Complex.re h0).symm
      refine ⟨?_⟩
      rw [Measure.real] at hreal
      exact (ENNReal.toReal_eq_one_iff (ν Set.univ)).1 hreal
    refine ⟨ν, hprob, hsupp, ?_⟩
    have hv_eq : v = fun i ↦ fourierMomentReal m ν (polyIndexTuple p i) := funext hν
    rw [hv_eq, polyLinearObj_eq_rieszEval_re (polyIndexTuple_injective p)
      (support_subset_image_polyIndexTuple p), rieszEval_fourierMomentReal]

end EquivalentFormulations

/-! ### 3. Outer and Inner Moment-SOS Hierarchies and Theorem 1 -/

section MomentSOSHierarchy

/-- Outer moment-SOS lower bound `p^{out}_{r,ρ}` (line 369). -/
def harmonicPOPOut (n m r ρ : ℕ) (p : SobolevPoly n) : ℝ :=
  sInf (polyLinearObj p (polyIndexTuple p) ''
    outerMomentSlice n m (polyIndexCard p) r ρ (polyIndexTuple p) (polyIndexZero p))

theorem harmonicPOPOut_def (n m r ρ : ℕ) (p : SobolevPoly n) :
    harmonicPOPOut n m r ρ p =
      sInf (polyLinearObj p (polyIndexTuple p) ''
        outerMomentSlice n m (polyIndexCard p) r ρ (polyIndexTuple p) (polyIndexZero p)) := by
  rfl

/-- Inner moment-SOS upper bound `p^{inn}_{r,ρ}` relative to reference measure `γ` (line 373). -/
def harmonicPOPInn (n m r ρ : ℕ) (γ : Measure (LpReal n)) (p : SobolevPoly n) : ℝ :=
  sInf (polyLinearObj p (polyIndexTuple p) ''
    innerMomentSlice n m (polyIndexCard p) r ρ γ (polyIndexTuple p) (polyIndexZero p))

theorem harmonicPOPInn_def (n m r ρ : ℕ) (γ : Measure (LpReal n)) (p : SobolevPoly n) :
    harmonicPOPInn n m r ρ γ p =
      sInf (polyLinearObj p (polyIndexTuple p) ''
        innerMomentSlice n m (polyIndexCard p) r ρ γ (polyIndexTuple p) (polyIndexZero p)) := by
  rfl

/-- For any reference measure `γ` with full support on `fourierEllipsoidReal n m`, the normalized
inner moment slice `innerMomentSlice n m N r ρ γ A i₀` is nonempty for all `r, ρ : ℕ` whenever
`A i₀ = 0`, witnessed by the scaled constant density `(γ.real E_ℝ)⁻¹ • 1 ∈ Q_{r,ρ}`. -/
theorem nonempty_innerMomentSlice {n m N r ρ : ℕ} {γ : Measure (LpReal n)}
    (hγ : HasFullSupportOnEllipsoid n m γ) {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N}
    (hi₀ : A i₀ = 0) :
    (innerMomentSlice n m N r ρ γ A i₀).Nonempty := by
  rcases hasFullSupportOnEllipsoid_iff.1 hγ with ⟨hfin, _, hpos⟩
  have : IsFiniteMeasure γ := hfin
  have hmeas_pos : 0 < γ (fourierEllipsoidReal n m) := by
    have h := hpos Set.univ isOpen_univ ⟨0, trivial, zero_mem_fourierEllipsoidReal' n m⟩
    simpa [Set.univ_inter] using h
  have hreal_pos : 0 < γ.real (fourierEllipsoidReal n m) :=
    ENNReal.toReal_pos hmeas_pos.ne' (measure_ne_top γ _)
  let α : ℝ := (γ.real (fourierEllipsoidReal n m))⁻¹
  have hα_nonneg : 0 ≤ α := inv_nonneg.2 hreal_pos.le
  let q : SobolevPoly n := (α : ℂ) • polyOne n
  have hq : q ∈ quadModule n m r ρ :=
    smul_mem_quadModule hα_nonneg (polyOne_mem_quadModule n m r ρ)
  refine ⟨fun i ↦ ∫ c in fourierEllipsoidReal n m,
      fourierMonomial (A i) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
        evalFourierPoly q (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) ∂γ,
    mem_innerMomentSlice_iff.2 ⟨mem_innerMomentCone_iff.2 ⟨q, hq, fun _ ↦ rfl⟩, ?_⟩⟩
  have hfun : (fun c : LpReal n ↦
      fourierMonomial (A i₀) (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) *
        evalFourierPoly q (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)) = fun _ ↦ (α : ℂ) := by
    funext c
    simp [hi₀, q, polyOne_def]
  rw [hfun, setIntegral_const, Complex.real_smul, ← Complex.ofReal_mul,
    mul_inv_cancel₀ hreal_pos.ne', Complex.ofReal_one]

private lemma bddBelow_image_outerMomentSlice {n m r ρ : ℕ} {p : SobolevPoly n}
    (hr : p.algebraicDegree ≤ 2 * r) (hρ : p.harmonicDegree ≤ ρ) :
    BddBelow (polyLinearObj p (polyIndexTuple p) ''
      outerMomentSlice n m (polyIndexCard p) r ρ (polyIndexTuple p) (polyIndexZero p)) := by
  have hcomp : IsCompact
      (outerMomentSlice n m (polyIndexCard p) r ρ (polyIndexTuple p) (polyIndexZero p)) :=
    isCompact_outerMomentSlice (polyIndexTuple_polyIndexZero p)
      (by rwa [indexAlgDegree_polyIndexTuple]) (by rwa [indexHarmDegree_polyIndexTuple])
  exact (hcomp.image (continuous_polyLinearObj p (polyIndexTuple p))).bddBelow

private lemma bddBelow_image_sobolevMomentSlice {n m : ℕ} (p : SobolevPoly n) :
    BddBelow (polyLinearObj p (polyIndexTuple p) ''
      sobolevMomentSlice n m (polyIndexCard p) (polyIndexTuple p) (polyIndexZero p)) :=
  ((isCompact_sobolevMomentSlice (polyIndexTuple_polyIndexZero p)).image
    (continuous_polyLinearObj p (polyIndexTuple p))).bddBelow

theorem harmonicPOPOut_mono {n m r' r ρ : ℕ} {p : SobolevPoly n}
    (hr' : p.algebraicDegree ≤ 2 * r') (hrr : r' ≤ r) (hρ : p.harmonicDegree ≤ ρ) :
    harmonicPOPOut n m r' ρ p ≤ harmonicPOPOut n m r ρ p := by
  rw [harmonicPOPOut_def, harmonicPOPOut_def]
  refine csInf_le_csInf (bddBelow_image_outerMomentSlice hr' hρ) ?_
    (Set.image_mono (outerMomentSlice_anti hrr le_rfl _ _))
  exact ((nonempty_sobolevMomentSlice (polyIndexTuple_polyIndexZero p)).mono
    (sobolevMomentSlice_subset_outerMomentSlice n m _ r ρ _ _)).image _

theorem harmonicPOPOut_le_harmonicPOPVal {n m r ρ : ℕ} {p : SobolevPoly n}
    (hr : p.algebraicDegree ≤ 2 * r) (hρ : p.harmonicDegree ≤ ρ) :
    harmonicPOPOut n m r ρ p ≤ harmonicPOPVal n m p := by
  rw [harmonicPOPVal_eq_harmonicMomentLPVal, harmonicPOPOut_def, harmonicMomentLPVal_def]
  exact csInf_le_csInf (bddBelow_image_outerMomentSlice hr hρ)
    ((nonempty_sobolevMomentSlice (polyIndexTuple_polyIndexZero p)).image _)
    (Set.image_mono (sobolevMomentSlice_subset_outerMomentSlice n m _ r ρ _ _))

theorem harmonicPOPVal_le_harmonicPOPInn {n m r ρ : ℕ} {γ : Measure (LpReal n)}
    (hγ : HasFullSupportOnEllipsoid n m γ) (p : SobolevPoly n) :
    harmonicPOPVal n m p ≤ harmonicPOPInn n m r ρ γ p := by
  have : IsFiniteMeasure γ := (hasFullSupportOnEllipsoid_iff.1 hγ).1
  rw [harmonicPOPVal_eq_harmonicMomentLPVal, harmonicMomentLPVal_def, harmonicPOPInn_def]
  exact csInf_le_csInf (bddBelow_image_sobolevMomentSlice p)
    ((nonempty_innerMomentSlice hγ (polyIndexTuple_polyIndexZero p)).image _)
    (Set.image_mono (innerMomentSlice_subset_sobolevMomentSlice n m _ r ρ γ _ _))

theorem harmonicPOPInn_anti {n m r' r ρ : ℕ} {γ : Measure (LpReal n)}
    (hγ : HasFullSupportOnEllipsoid n m γ) (hrr : r' ≤ r) (p : SobolevPoly n) :
    harmonicPOPInn n m r ρ γ p ≤ harmonicPOPInn n m r' ρ γ p := by
  have : IsFiniteMeasure γ := (hasFullSupportOnEllipsoid_iff.1 hγ).1
  rw [harmonicPOPInn_def, harmonicPOPInn_def]
  refine csInf_le_csInf ?_
    ((nonempty_innerMomentSlice hγ (polyIndexTuple_polyIndexZero p)).image _)
    (Set.image_mono (innerMomentSlice_mono hrr le_rfl γ _ _))
  exact (bddBelow_image_sobolevMomentSlice p).mono
    (Set.image_mono (innerMomentSlice_subset_sobolevMomentSlice n m _ r ρ γ _ _))

/-- Exact asymptotic convergence `p^{out}_{r,ρ} → p^*` as `r → ∞` at fixed `ρ ≥ δ(p)` for all
`m : ℕ` (Theorem 1, outer half). -/
theorem tendsto_harmonicPOPOut {n m ρ : ℕ} {p : SobolevPoly n} (hρ : p.harmonicDegree ≤ ρ) :
    Tendsto (fun r ↦ harmonicPOPOut n m r ρ p) atTop (𝓝 (harmonicPOPVal n m p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hex : ∃ k : ℕ,
      harmonicPOPVal n m p - ε / 2 < harmonicPOPOut n m (p.algebraicDegree + k) ρ p := by
    by_contra hnot
    push Not at hnot
    let K : ℕ → Set (Fin (polyIndexCard p) → ℂ) := fun k ↦
      outerMomentSlice n m (polyIndexCard p) (p.algebraicDegree + k) ρ
        (polyIndexTuple p) (polyIndexZero p) ∩
      {v | polyLinearObj p (polyIndexTuple p) v ≤ harmonicPOPVal n m p - ε / 2}
    have hK_comp : ∀ k, IsCompact (K k) := fun k ↦
      (isCompact_outerMomentSlice (polyIndexTuple_polyIndexZero p)
        (by rw [indexAlgDegree_polyIndexTuple]; omega)
        (by rwa [indexHarmDegree_polyIndexTuple])).inter_right
        (isClosed_le (continuous_polyLinearObj p (polyIndexTuple p)) continuous_const)
    have hK_ne : ∀ k, (K k).Nonempty := fun k ↦ by
      have hcomp := isCompact_outerMomentSlice (n := n) (m := m) (r := p.algebraicDegree + k)
        (ρ := ρ) (polyIndexTuple_polyIndexZero p)
        (by rw [indexAlgDegree_polyIndexTuple]; omega)
        (by rwa [indexHarmDegree_polyIndexTuple])
      have hne : (outerMomentSlice n m (polyIndexCard p) (p.algebraicDegree + k) ρ
          (polyIndexTuple p) (polyIndexZero p)).Nonempty :=
        (nonempty_sobolevMomentSlice (polyIndexTuple_polyIndexZero p)).mono
          (sobolevMomentSlice_subset_outerMomentSlice n m _ _ _ _ _)
      obtain ⟨v, hv_mem, hv_min⟩ := hcomp.exists_isMinOn hne
        (continuous_polyLinearObj p (polyIndexTuple p)).continuousOn
      have hval : polyLinearObj p (polyIndexTuple p) v =
          harmonicPOPOut n m (p.algebraicDegree + k) ρ p := by
        rw [harmonicPOPOut_def]
        have hleast : IsLeast
            (polyLinearObj p (polyIndexTuple p) ''
              outerMomentSlice n m (polyIndexCard p) (p.algebraicDegree + k) ρ
                (polyIndexTuple p) (polyIndexZero p))
            (polyLinearObj p (polyIndexTuple p) v) :=
          ⟨⟨v, hv_mem, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hv_min hw⟩
        exact hleast.csInf_eq.symm
      exact ⟨v, hv_mem, hval.trans_le (hnot k)⟩
    have hK_anti : ∀ k, K (k + 1) ⊆ K k := fun k v ⟨hv1, hv2⟩ ↦
      ⟨outerMomentSlice_anti (Nat.add_le_add_left (Nat.le_succ k) _) le_rfl _ _ hv1, hv2⟩
    obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      K hK_anti hK_ne (hK_comp 0) fun k ↦ (hK_comp k).isClosed
    have hv_slice : v ∈ sobolevMomentSlice n m (polyIndexCard p)
        (polyIndexTuple p) (polyIndexZero p) := by
      rw [← iInter_outerMomentSlice_eq_sobolevMomentSlice (ρ := ρ)
        (polyIndexTuple_polyIndexZero p) (by rwa [indexHarmDegree_polyIndexTuple])]
      refine Set.mem_iInter₂.2 fun r hr ↦ ?_
      rw [indexAlgDegree_polyIndexTuple] at hr
      have hmem := (Set.mem_iInter.1 hv (r - p.algebraicDegree)).1
      rwa [Nat.add_sub_of_le hr] at hmem
    have hle1 : harmonicPOPVal n m p ≤ polyLinearObj p (polyIndexTuple p) v := by
      rw [harmonicPOPVal_eq_harmonicMomentLPVal, harmonicMomentLPVal_def]
      exact csInf_le (bddBelow_image_sobolevMomentSlice p) ⟨v, hv_slice, rfl⟩
    have hle2 : polyLinearObj p (polyIndexTuple p) v ≤ harmonicPOPVal n m p - ε / 2 :=
      (Set.mem_iInter.1 hv 0).2
    linarith
  obtain ⟨k, hk⟩ := hex
  refine ⟨p.algebraicDegree + k, fun r hr ↦ ?_⟩
  have h1 : harmonicPOPOut n m (p.algebraicDegree + k) ρ p ≤ harmonicPOPOut n m r ρ p :=
    harmonicPOPOut_mono (by omega) hr hρ
  have h2 : harmonicPOPOut n m r ρ p ≤ harmonicPOPVal n m p :=
    harmonicPOPOut_le_harmonicPOPVal (by omega) hρ
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Exact asymptotic convergence `p^{inn}_{r,ρ} → p^*` as `r → ∞` at fixed `ρ ≥ δ(p)` for all
`m : ℕ` (Theorem 1, inner half). -/
theorem tendsto_harmonicPOPInn {n m ρ : ℕ} {γ : Measure (LpReal n)} {p : SobolevPoly n}
    (hγ : HasFullSupportOnEllipsoid n m γ) (hρ : p.harmonicDegree ≤ ρ) :
    Tendsto (fun r ↦ harmonicPOPInn n m r ρ γ p) atTop (𝓝 (harmonicPOPVal n m p)) := by
  have : IsFiniteMeasure γ := (hasFullSupportOnEllipsoid_iff.1 hγ).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ :=
    (isCompact_sobolevMomentSlice (n := n) (m := m) (polyIndexTuple_polyIndexZero p)).exists_isMinOn
      (nonempty_sobolevMomentSlice (polyIndexTuple_polyIndexZero p))
      (continuous_polyLinearObj p (polyIndexTuple p)).continuousOn
  have hv₀_val : polyLinearObj p (polyIndexTuple p) v₀ = harmonicPOPVal n m p := by
    rw [harmonicPOPVal_eq_harmonicMomentLPVal, harmonicMomentLPVal_def]
    have hleast : IsLeast
        (polyLinearObj p (polyIndexTuple p) ''
          sobolevMomentSlice n m (polyIndexCard p) (polyIndexTuple p) (polyIndexZero p))
        (polyLinearObj p (polyIndexTuple p) v₀) :=
      ⟨⟨v₀, hv₀_mem, rfl⟩, by rintro _ ⟨w, hw, rfl⟩; exact hv₀_min hw⟩
    exact hleast.csInf_eq.symm
  have hv₀_cl : v₀ ∈ closure (⋃ r,
      innerMomentSlice n m (polyIndexCard p) r ρ γ (polyIndexTuple p) (polyIndexZero p)) := by
    rw [closure_innerMomentSliceFixedRhoInf_eq_sobolevMomentSlice hγ
      (polyIndexTuple_polyIndexZero p) (by rwa [indexHarmDegree_polyIndexTuple])]
    exact hv₀_mem
  let U : Set (Fin (polyIndexCard p) → ℂ) :=
    {v | polyLinearObj p (polyIndexTuple p) v < harmonicPOPVal n m p + ε}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_polyLinearObj p (polyIndexTuple p)) continuous_const
  have hv₀_U : v₀ ∈ U := by
    change polyLinearObj p (polyIndexTuple p) v₀ < harmonicPOPVal n m p + ε
    linarith
  obtain ⟨v, hvU, hvI⟩ := mem_closure_iff.1 hv₀_cl U hU_open hv₀_U
  rcases Set.mem_iUnion.1 hvI with ⟨R, hvR⟩
  refine ⟨R, fun r hr ↦ ?_⟩
  have h1 : harmonicPOPVal n m p ≤ harmonicPOPInn n m r ρ γ p :=
    harmonicPOPVal_le_harmonicPOPInn hγ p
  have h2 : harmonicPOPInn n m r ρ γ p ≤ harmonicPOPInn n m R ρ γ p :=
    harmonicPOPInn_anti hγ hr p
  have h3 : harmonicPOPInn n m R ρ γ p ≤ polyLinearObj p (polyIndexTuple p) v := by
    rw [harmonicPOPInn_def]
    refine csInf_le ?_ ⟨v, hvR, rfl⟩
    exact (bddBelow_image_sobolevMomentSlice p).mono
      (Set.image_mono (innerMomentSlice_subset_sobolevMomentSlice n m _ R ρ γ _ _))
  have h4 : polyLinearObj p (polyIndexTuple p) v < harmonicPOPVal n m p + ε := hvU
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Theorem 1 (`\label{thm:momsos}`, lines 377–385)**: For all `n, m : ℕ`, `p : SobolevPoly n`,
full-support reference measure `γ`, relaxation orders `r ≥ r' ≥ d(p)`, and fixed harmonic degree
`ρ = δ(p)`:
`p^{out}_{r',ρ} ≤ p^{out}_{r,ρ} ≤ p^{out}_{∞,ρ} = p^* = p^{inn}_{∞,ρ} ≤ p^{inn}_{r,ρ}`
and `p^{inn}_{r,ρ} ≤ p^{inn}_{r',ρ}`. -/
theorem theorem_one_harmonic_momsos {n m r' r : ℕ} {p : SobolevPoly n}
    {γ : Measure (LpReal n)} (hγ : HasFullSupportOnEllipsoid n m γ)
    (hr' : p.algebraicDegree ≤ r') (hrr : r' ≤ r) :
    let ρ := p.harmonicDegree
    harmonicPOPOut n m r' ρ p ≤ harmonicPOPOut n m r ρ p ∧
    harmonicPOPOut n m r ρ p ≤ harmonicPOPVal n m p ∧
    harmonicPOPVal n m p ≤ harmonicPOPInn n m r ρ γ p ∧
    harmonicPOPInn n m r ρ γ p ≤ harmonicPOPInn n m r' ρ γ p ∧
    Tendsto (fun k ↦ harmonicPOPOut n m k ρ p) atTop (𝓝 (harmonicPOPVal n m p)) ∧
    Tendsto (fun k ↦ harmonicPOPInn n m k ρ γ p) atTop (𝓝 (harmonicPOPVal n m p)) :=
  ⟨harmonicPOPOut_mono (by omega) hrr le_rfl,
   harmonicPOPOut_le_harmonicPOPVal (by omega) le_rfl,
   harmonicPOPVal_le_harmonicPOPInn hγ p,
   harmonicPOPInn_anti hγ hrr p,
   tendsto_harmonicPOPOut le_rfl,
   tendsto_harmonicPOPInn hγ le_rfl⟩

end MomentSOSHierarchy

/-! ### 4. Example 5.1.1 (lines 387–403) -/

section Example511

/-- Real-coefficient objective `c_0^4 + (c_1^2 - 1/4)^2` from Example 5.1.1 (line 398),
with coordinates `c 0 = c_{-1}`, `c 1 = c_0`, `c 2 = c_1`. -/
def exampleHarmonicRealObj (c : Fin 3 → ℝ) : ℝ :=
  c 1 ^ 4 + (c 2 ^ 2 - 1 / 4) ^ 2

theorem exampleHarmonicRealObj_def (c : Fin 3 → ℝ) :
    exampleHarmonicRealObj c = c 1 ^ 4 + (c 2 ^ 2 - 1 / 4) ^ 2 := by rfl

theorem exampleHarmonicRealObj_nonneg (c : Fin 3 → ℝ) : 0 ≤ exampleHarmonicRealObj c := by
  rw [exampleHarmonicRealObj_def]
  positivity

theorem exampleHarmonicRealObj_eq_zero_iff (c : Fin 3 → ℝ) :
    exampleHarmonicRealObj c = 0 ↔ c 1 = 0 ∧ (c 2 = 1 / 2 ∨ c 2 = -(1 / 2)) := by
  rw [exampleHarmonicRealObj_def]
  constructor
  · intro h
    have h1 : c 1 ^ 4 = 0 := by nlinarith [sq_nonneg (c 1 ^ 2), sq_nonneg (c 2 ^ 2 - 1 / 4)]
    have h2 : (c 2 ^ 2 - 1 / 4) ^ 2 = 0 := by nlinarith [sq_nonneg (c 1 ^ 2)]
    have hc1 : c 1 = 0 := by
      have : (c 1 ^ 2) ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.1 (sq_eq_zero_iff.1 this)
    have hc2sq : c 2 ^ 2 = (1 / 2 : ℝ) ^ 2 := by nlinarith [sq_eq_zero_iff.1 h2]
    exact ⟨hc1, sq_eq_sq_iff_eq_or_eq_neg.1 hc2sq⟩
  · rintro ⟨hc1, hc2 | hc2⟩ <;> simp [hc1, hc2] <;> norm_num

/-- Minimum value `p^* = 0` for the real-coefficient Fourier POP of Example 5.1.1 (line 398). -/
theorem exampleHarmonicReal_sInf_eq_zero :
    sInf (exampleHarmonicRealObj '' {c : Fin 3 → ℝ | c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≤ 1}) = 0 := by
  refine IsLeast.csInf_eq ⟨?_, ?_⟩
  · refine ⟨![0, 0, 1 / 2], ?_, ?_⟩
    · change (0 : ℝ) ^ 2 + 0 ^ 2 + (1 / 2) ^ 2 ≤ 1; norm_num
    · rw [exampleHarmonicRealObj_eq_zero_iff]; exact ⟨rfl, Or.inl rfl⟩
  · rintro _ ⟨c, _, rfl⟩
    exact exampleHarmonicRealObj_nonneg c

/-- Setting `c_{-1} = c 0 = 0` in Example 5.1.1 yields the two unique global minimizers
`c^* = (0, 0, ± 1/2)` (line 402). -/
theorem exampleHarmonicReal_minimizers_of_first_zero {c : Fin 3 → ℝ} (hc0 : c 0 = 0) :
    exampleHarmonicRealObj c = 0 ↔ c = ![0, 0, 1 / 2] ∨ c = ![0, 0, -(1 / 2)] := by
  rw [exampleHarmonicRealObj_eq_zero_iff]
  constructor
  · rintro ⟨hc1, hc2 | hc2⟩
    · left; ext i; fin_cases i <;> simp [hc0, hc1, hc2]
    · right; ext i; fin_cases i <;> simp [hc0, hc1, hc2]
  · rintro (rfl | rfl)
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩

/-- Both minimizers `(0, 0, ± 1/2)` lie in the unit ball `c_{-1}^2 + c_0^2 + c_1^2 ≤ 1`. -/
theorem exampleHarmonicReal_minimizers_mem_ball {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let c : Fin 3 → ℝ := ![0, 0, s / 2]
    c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≤ 1 ∧ exampleHarmonicRealObj c = 0 := by
  intro c
  rcases hs with rfl | rfl <;>
    refine ⟨by simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num,
      by rw [exampleHarmonicRealObj_eq_zero_iff]
         simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; norm_num⟩

/-- The complex Sobolev functions `f^*(x) = ± (1/2) e_1` from Example 5.1.1 (line 402) lie in the
unit ball `sobolevBall 1 0` and annihilate `⟨f, e_0⟩^4 + (⟨f, e_1⟩^2 - 1/4)^2`. -/
theorem exampleHarmonicComplex_minimizers (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let f : TorusSobolev 1 0 := single 1 0 (fun _ ↦ 1) ((s / 2 : ℝ) : ℂ)
    f ∈ sobolevBall 1 0 ∧
      (f.coeff 0) ^ 4 + ((f.coeff (fun _ ↦ 1)) ^ 2 - 1 / 4) ^ 2 = 0 := by
  intro f
  have h01 : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := by
    intro h; exact absurd (congrFun h 0) (by decide)
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hnorm : ‖f‖ ≤ 1 := by
    rw [norm_single, sobolevWeight_def]
    simp only [pow_zero, Real.sqrt_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> norm_num
  refine ⟨mem_sobolevBall_iff.2 hnorm, ?_⟩
  simp only [f, single_coeff, ite_eq_right h01, ite_true]
  have hsq : (((s / 2 : ℝ) : ℂ) ^ 2) = (1 / 4 : ℂ) := by
    rw [← Complex.ofReal_pow]
    have : (s / 2 : ℝ) ^ 2 = 1 / 4 := by nlinarith [hs2]
    rw [this]; push_cast; rfl
  rw [hsq]; ring

private def modeZero1 : Fin 1 → ℤ := 0
private def modePos1 : Fin 1 → ℤ := fun _ ↦ 1
private def modeNeg1 : Fin 1 → ℤ := fun _ ↦ -1

private lemma neg_modePos1 : -modePos1 = modeNeg1 := funext fun _ ↦ rfl

private def exampleHermFactor1 : SobolevPoly 1 :=
  Finsupp.single (modeZero1 ::ₘ modeZero1 ::ₘ 0) 1

private def exampleHermFactor2 : SobolevPoly 1 :=
  Finsupp.single (modePos1 ::ₘ modeNeg1 ::ₘ 0) 1 - (1 / 4 : ℂ) • polyOne 1

private lemma inPolySubspace_exampleHermFactor1 : inPolySubspace 2 1 exampleHermFactor1 := by
  rw [inPolySubspace_def, exampleHermFactor1]
  refine ⟨?_, ?_⟩
  · rw [SobolevPoly.algebraicDegree_single _ one_ne_zero, algebraicDegree_def]; simp
  · rw [SobolevPoly.harmonicDegree_single _ one_ne_zero]
    exact harmonicDegree_le_iff.2 fun v hv i ↦ by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hv
      rcases hv with rfl | rfl <;> simp [modeZero1]

private lemma inPolySubspace_exampleHermFactor2 : inPolySubspace 2 1 exampleHermFactor2 := by
  rw [inPolySubspace_def, exampleHermFactor2]
  refine ⟨(SobolevPoly.algebraicDegree_sub_le _ _).trans (max_le ?_ ?_),
    (SobolevPoly.harmonicDegree_sub_le _ _).trans (max_le ?_ ?_)⟩
  · rw [SobolevPoly.algebraicDegree_single _ one_ne_zero, algebraicDegree_def]; simp
  · exact (SobolevPoly.algebraicDegree_smul_le _ _).trans (by simp [polyOne_def])
  · rw [SobolevPoly.harmonicDegree_single _ one_ne_zero]
    exact harmonicDegree_le_iff.2 fun v hv i ↦ by
      simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hv
      rcases hv with rfl | rfl <;> simp [modePos1, modeNeg1]
  · exact (SobolevPoly.harmonicDegree_smul_le _ _).trans (by simp [polyOne_def, harmonicDegree_def])

/-- Hermitian real-Sobolev polynomial `c_0^4 + (c_1 c_{-1} - 1/4)^2` on `H^0(T; ℝ)` for
Example 5.1.1, constructed directly as a degree-`(2, 1)` Hermitian sum of squares. -/
def exampleHarmonicHermPoly : SobolevPoly 1 :=
  polyMul (polyStar exampleHermFactor1) exampleHermFactor1 +
    polyMul (polyStar exampleHermFactor2) exampleHermFactor2

theorem exampleHarmonicHermPoly_def :
    exampleHarmonicHermPoly =
      let q₁ : SobolevPoly 1 := Finsupp.single ((0 : Fin 1 → ℤ) ::ₘ 0 ::ₘ 0) 1
      let q₂ : SobolevPoly 1 :=
        Finsupp.single ((fun _ ↦ (1 : ℤ)) ::ₘ (fun _ ↦ (-1 : ℤ)) ::ₘ 0) 1 -
          (1 / 4 : ℂ) • polyOne 1
      polyMul (polyStar q₁) q₁ + polyMul (polyStar q₂) q₂ := by rfl

theorem exampleHarmonicHermPoly_mem_hermitianSOS :
    exampleHarmonicHermPoly ∈ hermitianSOS 1 2 1 :=
  add_mem_hermitianSOS (polyMul_polyStar_self_mem_hermitianSOS inPolySubspace_exampleHermFactor1)
    (polyMul_polyStar_self_mem_hermitianSOS inPolySubspace_exampleHermFactor2)

theorem exampleHarmonicHermPoly_mem_quadModule :
    exampleHarmonicHermPoly ∈ quadModule 1 0 2 1 :=
  hermitianSOS_subset_quadModule 1 0 2 1 exampleHarmonicHermPoly_mem_hermitianSOS

theorem isHermitianPoly_exampleHarmonicHermPoly : IsHermitianPoly exampleHarmonicHermPoly :=
  isHermitianPoly_of_mem_hermitianSOS exampleHarmonicHermPoly_mem_hermitianSOS

theorem algebraicDegree_exampleHarmonicHermPoly_le :
    exampleHarmonicHermPoly.algebraicDegree ≤ 4 :=
  algebraicDegree_le_of_mem_hermitianSOS exampleHarmonicHermPoly_mem_hermitianSOS

theorem harmonicDegree_exampleHarmonicHermPoly_le :
    exampleHarmonicHermPoly.harmonicDegree ≤ 1 :=
  harmonicDegree_le_of_mem_hermitianSOS exampleHarmonicHermPoly_mem_hermitianSOS

private lemma exampleHarmonicHermPoly_coeff_top :
    exampleHarmonicHermPoly (modePos1 ::ₘ modeNeg1 ::ₘ modePos1 ::ₘ modeNeg1 ::ₘ 0) = 1 := by
  have hstar1 : polyStar exampleHermFactor1 = exampleHermFactor1 := by
    simp [exampleHermFactor1, modeZero1]
  have hstar2 : polyStar exampleHermFactor2 = exampleHermFactor2 := by
    have hmap : (modePos1 ::ₘ modeNeg1 ::ₘ (0 : Multiset (Fin 1 → ℤ))).map (-·) =
        modePos1 ::ₘ modeNeg1 ::ₘ 0 := by
      simp only [Multiset.map_cons, Multiset.map_zero, neg_modePos1]
      rw [show -modeNeg1 = modePos1 from funext fun _ ↦ by simp [modeNeg1, modePos1],
        Multiset.cons_swap]
    rw [exampleHermFactor2, sub_eq_add_neg, ← neg_smul, polyStar_add, polyStar_single, hmap,
      polyStar_smul, polyStar_polyOne]
    simp [map_ofNat]
  let m0 : Multiset (Fin 1 → ℤ) := modeZero1 ::ₘ modeZero1 ::ₘ 0
  let m1 : Multiset (Fin 1 → ℤ) := modePos1 ::ₘ modeNeg1 ::ₘ 0
  have hexp : exampleHarmonicHermPoly =
      Finsupp.single (m0 + m0) 1 +
      (Finsupp.single (m1 + m1) 1 +
        (-(1 / 4 : ℂ)) • Finsupp.single m1 1 +
        ((-(1 / 4 : ℂ)) • Finsupp.single m1 1 +
          ((-(1 / 4 : ℂ)) * (-(1 / 4 : ℂ))) • polyOne 1)) := by
    change polyMul (polyStar exampleHermFactor1) exampleHermFactor1 +
        polyMul (polyStar exampleHermFactor2) exampleHermFactor2 = _
    rw [hstar1, hstar2]
    simp only [exampleHermFactor1, exampleHermFactor2, sub_eq_add_neg, ← neg_smul,
      polyMul_single, mul_one, add_polyMul, polyMul_add, polyMul_smul, smul_polyMul,
      polyMul_polyOne, polyOne_polyMul, smul_add, smul_smul, m0, m1]
  have htarget : modePos1 ::ₘ modeNeg1 ::ₘ modePos1 ::ₘ modeNeg1 ::ₘ 0 = m1 + m1 := by
    simp only [m1, Multiset.cons_add, Multiset.zero_add]
  have hne0 : m0 + m0 ≠ m1 + m1 := by
    intro h
    have hmem : modePos1 ∈ m0 + m0 := by rw [h]; simp [m1]
    simp only [m0, Multiset.mem_add, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
    rcases hmem with (h1 | h1) | (h1 | h1) <;> exact absurd (congrFun h1 0) (by decide)
  have hne1 : m1 ≠ m1 + m1 := fun h ↦ by
    have := congrArg Multiset.card h; simp [m1] at this
  have hne2 : (0 : Multiset (Fin 1 → ℤ)) ≠ m1 + m1 := fun h ↦ by
    have := congrArg Multiset.card h; simp [m1] at this
  rw [htarget, hexp]
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, polyOne_def,
    Finsupp.single_apply, ite_eq_right hne0, ite_eq_right hne1, ite_eq_right hne2, ite_true,
    smul_zero, add_zero, zero_add]

theorem algebraicDegree_exampleHarmonicHermPoly :
    exampleHarmonicHermPoly.algebraicDegree = 4 := by
  refine le_antisymm algebraicDegree_exampleHarmonicHermPoly_le ?_
  have hmem : (modePos1 ::ₘ modeNeg1 ::ₘ modePos1 ::ₘ modeNeg1 ::ₘ 0) ∈
      exampleHarmonicHermPoly.support := by
    rw [Finsupp.mem_support_iff, exampleHarmonicHermPoly_coeff_top]
    exact one_ne_zero
  have hle : algebraicDegree (modePos1 ::ₘ modeNeg1 ::ₘ modePos1 ::ₘ modeNeg1 ::ₘ 0) ≤
      exampleHarmonicHermPoly.algebraicDegree :=
    SobolevPoly.algebraicDegree_le_iff.1 le_rfl _ hmem
  simpa [algebraicDegree_def] using hle

theorem harmonicDegree_exampleHarmonicHermPoly :
    exampleHarmonicHermPoly.harmonicDegree = 1 := by
  refine le_antisymm harmonicDegree_exampleHarmonicHermPoly_le ?_
  have hmem : (modePos1 ::ₘ modeNeg1 ::ₘ modePos1 ::ₘ modeNeg1 ::ₘ 0) ∈
      exampleHarmonicHermPoly.support := by
    rw [Finsupp.mem_support_iff, exampleHarmonicHermPoly_coeff_top]
    exact one_ne_zero
  have hle : harmonicDegree (modePos1 ::ₘ modeNeg1 ::ₘ modePos1 ::ₘ modeNeg1 ::ₘ 0) ≤
      exampleHarmonicHermPoly.harmonicDegree :=
    SobolevPoly.harmonicDegree_le_iff.1 le_rfl _ hmem
  have h1 : 1 ≤ harmonicDegree (modePos1 ::ₘ modeNeg1 ::ₘ modePos1 ::ₘ modeNeg1 ::ₘ 0) :=
    natAbs_le_harmonicDegree (Multiset.mem_cons_self modePos1 _) 0
  exact h1.trans hle

/-- Explicit evaluation formula `p(c) = ‖c_0‖^4 + (‖c_1‖^2 - 1/4)^2` on `LpReal 1`. -/
theorem evalRealPoly_exampleHarmonicHermPoly (c : LpReal 1) :
    evalRealPoly exampleHarmonicHermPoly c =
      ‖(c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0‖ ^ 4 +
        (‖(c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1)‖ ^ 2 - 1 / 4) ^ 2 := by
  change evalRealPoly (polyMul (polyStar exampleHermFactor1) exampleHermFactor1 +
      polyMul (polyStar exampleHermFactor2) exampleHermFactor2) c = _
  rw [evalRealPoly_add, evalRealPoly_polyMul_polyStar_self,
    evalRealPoly_polyMul_polyStar_self]
  have h1 : ‖evalFourierPoly exampleHermFactor1 (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)‖ ^ 2 =
      ‖(c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0‖ ^ 4 := by
    simp only [exampleHermFactor1, evalFourierPoly_single, one_mul, fourierMonomial_cons,
      fourierMonomial_zero, mul_one, modeZero1, norm_mul]
    ring
  have h2 : ‖evalFourierPoly exampleHermFactor2 (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)‖ ^ 2 =
      (‖(c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1)‖ ^ 2 - 1 / 4) ^ 2 := by
    have hev : evalFourierPoly exampleHermFactor2 (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) =
        (((‖(c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) modePos1‖ ^ 2 - 1 / 4 : ℝ)) : ℂ) := by
      have hmul : (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) modePos1 *
          (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) modeNeg1 =
          ((‖(c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) modePos1‖ ^ 2 : ℝ) : ℂ) := by
        rw [← neg_modePos1, LpReal.mul_neg_eq_normSq, Complex.normSq_eq_norm_sq]
      simp only [exampleHermFactor2, sub_eq_add_neg, evalFourierPoly_add, evalFourierPoly_single,
        evalFourierPoly_smul, polyOne_def, fourierMonomial_cons, fourierMonomial_zero,
        one_mul, mul_one, ← neg_smul]
      rw [hmul]
      push_cast; ring
    rw [hev, Complex.norm_real, Real.norm_eq_abs, sq_abs]; rfl
  rw [h1, h2]

private lemma single_pair_mem_torusSobolevReal (s : ℝ) :
    single 1 0 modePos1 ((s / 2 : ℝ) : ℂ) + single 1 0 modeNeg1 ((s / 2 : ℝ) : ℂ) ∈
      torusSobolevRealSubmodule 1 0 := by
  rw [mem_torusSobolevRealSubmodule_iff]
  intro a
  simp only [add_coeff, single_coeff, star_def]
  have hpos : (-a = modePos1) ↔ (a = modeNeg1) := by
    rw [← neg_modePos1, neg_eq_iff_eq_neg]
  have hneg : (-a = modeNeg1) ↔ (a = modePos1) := by
    rw [← neg_modePos1, neg_inj]
  rw [if_congr hpos rfl rfl, if_congr hneg rfl rfl]
  split_ifs <;> simp [map_div₀, map_ofNat, Complex.conj_ofReal, add_comm]

/-- Real-valued cosine minimizer `f_s(x) = s cos(2πx)` in `TorusSobolevReal 1 0` with Fourier
coefficients `c_1 = c_{-1} = s/2` and all other coefficients `0`. -/
def exampleHarmonicCosMin (s : ℝ) : TorusSobolevReal 1 0 :=
  ⟨single 1 0 modePos1 ((s / 2 : ℝ) : ℂ) + single 1 0 modeNeg1 ((s / 2 : ℝ) : ℂ),
    single_pair_mem_torusSobolevReal s⟩

theorem exampleHarmonicCosMin_def (s : ℝ) :
    (exampleHarmonicCosMin s : TorusSobolev 1 0) =
      single 1 0 (fun _ ↦ 1) ((s / 2 : ℝ) : ℂ) + single 1 0 (fun _ ↦ -1) ((s / 2 : ℝ) : ℂ) := by
  rfl

/-- The Fourier synthesis of `exampleHarmonicCosMin s` equals `s cos(2πx)`. -/
theorem exampleHarmonicCosMin_fourier_sum (s x : ℝ) :
    (exampleHarmonicCosMin s : TorusSobolev 1 0).coeff (fun _ ↦ 1) *
        Complex.exp (2 * Real.pi * Complex.I * x) +
      (exampleHarmonicCosMin s : TorusSobolev 1 0).coeff (fun _ ↦ -1) *
        Complex.exp (-(2 * Real.pi * Complex.I * x)) =
      ((s * Real.cos (2 * Real.pi * x) : ℝ) : ℂ) := by
  have hne : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (fun _ : Fin 1 ↦ (-1 : ℤ)) :=
    fun h ↦ absurd (congrFun h 0) (by decide)
  rw [exampleHarmonicCosMin_def]
  simp only [add_coeff, single_coeff, ite_true, ite_eq_right hne, ite_eq_right hne.symm,
    add_zero, zero_add]
  rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]
  push_cast
  have h1 : (2 * (Real.pi : ℂ) * (x : ℂ)) * Complex.I = 2 * Real.pi * Complex.I * x := by ring
  have h2 : -(2 * (Real.pi : ℂ) * (x : ℂ)) * Complex.I = -(2 * Real.pi * Complex.I * x) := by ring
  rw [h1, h2]; ring

theorem exampleHarmonicCosMin_mem_sobolevBallReal {s : ℝ} (hs : s = 1 ∨ s = -1) :
    exampleHarmonicCosMin s ∈ sobolevBallReal 1 0 := by
  rw [mem_sobolevBallReal_iff]
  have hle : ‖(exampleHarmonicCosMin s : TorusSobolev 1 0)‖ ≤ 1 := by
    rw [exampleHarmonicCosMin_def]
    refine (norm_add_le _ _).trans ?_
    rw [norm_single, norm_single, sobolevWeight_def, sobolevWeight_def]
    simp only [pow_zero, Real.sqrt_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl <;> norm_num
  exact hle

theorem evalPoly_exampleHarmonicHermPoly_cosMin {s : ℝ} (hs : s = 1 ∨ s = -1) :
    (evalPoly exampleHarmonicHermPoly (exampleHarmonicCosMin s : TorusSobolev 1 0)).re = 0 := by
  rw [evalPoly_re_eq_evalRealPoly_fourierTransformReal, evalRealPoly_exampleHarmonicHermPoly]
  have h0pos : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ 1) := fun h ↦ absurd (congrFun h 0) (by decide)
  have h0neg : (0 : Fin 1 → ℤ) ≠ (fun _ ↦ -1) := fun h ↦ absurd (congrFun h 0) (by decide)
  have hpn : (fun _ : Fin 1 ↦ (1 : ℤ)) ≠ (fun _ : Fin 1 ↦ (-1 : ℤ)) :=
    fun h ↦ absurd (congrFun h 0) (by decide)
  have hc0 : (fourierTransformReal 1 0 (exampleHarmonicCosMin s) :
      lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) 0 = 0 := by
    rw [coe_fourierTransformReal, fourierTransform_apply, exampleHarmonicCosMin_def]
    simp [add_coeff, single_coeff, h0pos, h0neg]
  have hc1 : (fourierTransformReal 1 0 (exampleHarmonicCosMin s) :
      lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1) = ((s / 2 : ℝ) : ℂ) := by
    rw [coe_fourierTransformReal, fourierTransform_apply, exampleHarmonicCosMin_def]
    simp [add_coeff, single_coeff, hpn]
  rw [hc0, hc1, norm_zero, Complex.norm_real, Real.norm_eq_abs]
  rcases hs with rfl | rfl <;> norm_num

/-- **Example 5.1.1 (exact relaxation at `r = 2, ρ = 1`)**: for `exampleHarmonicHermPoly` on
`sobolevBallReal 1 0`, the outer relaxation at `(r, ρ) = (2, 1)` is already exact with
`p^{out}_{2,1} = p^* = 0`, attained at `f^*(x) = ± cos(2πx) ∈ sobolevBallReal 1 0`. -/
theorem exampleHarmonicHerm_exact_relaxation :
    harmonicPOPOut 1 0 2 1 exampleHarmonicHermPoly = 0 ∧
      harmonicPOPVal 1 0 exampleHarmonicHermPoly = 0 := by
  have hout_nonneg : 0 ≤ harmonicPOPOut 1 0 2 1 exampleHarmonicHermPoly := by
    rw [harmonicPOPOut_def]
    refine le_csInf
      (((nonempty_sobolevMomentSlice (polyIndexTuple_polyIndexZero _)).mono
        (sobolevMomentSlice_subset_outerMomentSlice 1 0 _ 2 1 _ _)).image _) ?_
    rintro _ ⟨v, hv, rfl⟩
    rcases mem_outerMomentSlice_iff.1 hv with ⟨hvC, _⟩
    rcases mem_outerMomentCone_iff.1 hvC with ⟨y, _, hyQ, hvy⟩
    have hv_eq : v = fun i ↦ y (polyIndexTuple exampleHarmonicHermPoly i) := funext hvy
    rw [hv_eq, polyLinearObj_eq_rieszEval_re (polyIndexTuple_injective _)
      (support_subset_image_polyIndexTuple _)]
    exact hyQ exampleHarmonicHermPoly exampleHarmonicHermPoly_mem_quadModule
  have hout_le_val : harmonicPOPOut 1 0 2 1 exampleHarmonicHermPoly ≤
      harmonicPOPVal 1 0 exampleHarmonicHermPoly :=
    harmonicPOPOut_le_harmonicPOPVal
      (algebraicDegree_exampleHarmonicHermPoly_le.trans (by decide))
      harmonicDegree_exampleHarmonicHermPoly_le
  have hval_le_zero : harmonicPOPVal 1 0 exampleHarmonicHermPoly ≤ 0 := by
    rw [harmonicPOPVal_def]
    have hbdd : BddBelow ((fun f : TorusSobolevReal 1 0 ↦
        (evalPoly exampleHarmonicHermPoly (f : TorusSobolev 1 0)).re) '' sobolevBallReal 1 0) :=
      ⟨0, by
        rintro _ ⟨f, _, rfl⟩
        dsimp only
        rw [evalPoly_re_eq_evalRealPoly_fourierTransformReal,
          evalRealPoly_exampleHarmonicHermPoly]
        positivity⟩
    calc sInf ((fun f : TorusSobolevReal 1 0 ↦
            (evalPoly exampleHarmonicHermPoly (f : TorusSobolev 1 0)).re) '' sobolevBallReal 1 0)
        ≤ (evalPoly exampleHarmonicHermPoly (exampleHarmonicCosMin 1 : TorusSobolev 1 0)).re :=
          csInf_le hbdd ⟨exampleHarmonicCosMin 1,
            exampleHarmonicCosMin_mem_sobolevBallReal (Or.inl rfl), rfl⟩
      _ = 0 := evalPoly_exampleHarmonicHermPoly_cosMin (Or.inl rfl)
  exact ⟨by linarith, by linarith⟩

end Example511

end Papers.arxiv_2401_07734
