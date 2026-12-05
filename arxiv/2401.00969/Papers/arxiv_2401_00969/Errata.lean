module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Massit, Mohamed Rossafi, and
   Choonkil Park, "Weaving continuous generalized frames for operators", arXiv:2401.00969 (v1),
   https://arxiv.org/abs/2401.00969v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00969.DualityAndPerturbation

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2401.00969v1`

Formal counterexamples accompanying `README.md#formalization-notes` for Hafida Massit, Mohamed
Rossafi, and Choonkil Park, *"Weaving continuous generalized frames for operators"*
(`arXiv:2401.00969v1`). Every counterexample is constructed on genuine separable Hilbert spaces
(`EuclideanSpace ℝ (Fin 2)` or `ℝ`) over `(Unit, Measure.count)` with closed-range bounded linear
operators `L`, satisfying all standing assumptions of the paper
(`main.tex`, lines 82–84).

## Main declarations

- Lemma 2.6 counterexample (`Papers.arxiv_2401_00969`):
  `exists_counterexample_lemma2_6_asymmetric` — `‖S_{ξ, χ} f‖ = ‖L^* f‖` (`γ = 1`) for continuous
  $g$-Bessel families `χ, ξ` on `EuclideanSpace ℝ (Fin 2)` with closed-range `L`, while
  `¬ IsContinuousLGFrame Measure.count L ξ`.
- Proposition 2.7 counterexample (`Papers.arxiv_2401_00969`):
  `exists_counterexample_prop2_7_asymmetric` — `‖(S_{χ, χ'}^J + S_{ξ, ξ'}^{Jᶜ}) f‖ = ‖L^* f‖`
  (`γ = 1`) for all measurable `J ⊆ Unit`, while `¬ IsWovenContinuousLGFrame Measure.count L χ ξ`.
- Theorem 2.11 counterexamples (`Papers.arxiv_2401_00969`):
  `exists_counterexample_thm2_11_exact_dual` — `D * G < 1` for an exact `L`-dual `Φ` with upper
  $g$-Bessel bound `D`, yet `¬ IsApproxContinuousLDual he Measure.count L ξ Φ`.
  `exists_counterexample_thm2_11_approx_dual` — `Real.sqrt (D * G) < 1 - t` for an approximate
  `L`-dual `Φ` with rate `t` and upper $g$-Bessel bound `D`, yet
  `¬ IsApproxContinuousLDual he Measure.count L ξ Φ`.
- Theorem 2.12 counterexamples (`Papers.arxiv_2401_00969`):
  `exists_counterexample_thm2_12_missing_lower` — `α * ‖v‖ ≤ ‖T₁ ς v‖` and `‖T₂ ς v‖ ≤ β * ‖v‖`
  (`0 < α < β`) without a lower bound on `T₂`, yet the composed pair is not woven.
  `exists_counterexample_thm2_12_missing_upper` — `α * ‖v‖ ≤ ‖T₁ ς v‖` and `‖T₂ ς v‖ ≤ β * ‖v‖`
  (`0 < α < β`) without an upper bound on `T₁`, yet `(α ^ 2 * a, β ^ 2 * b * ‖T‖ ^ 2)` fails as
  universal weaving bounds.

## Source correspondence

From `main.tex` (`arXiv:2401.00969v1`):

- Lemma 2.6 (lines 207–228): `Papers.arxiv_2401_00969.exists_counterexample_lemma2_6_asymmetric`.
- Proposition 2.7 (lines 231–254):
  `Papers.arxiv_2401_00969.exists_counterexample_prop2_7_asymmetric`.
- Theorem 2.11 (lines 335–358): `Papers.arxiv_2401_00969.exists_counterexample_thm2_11_exact_dual`,
  `Papers.arxiv_2401_00969.exists_counterexample_thm2_11_approx_dual`.
- Theorem 2.12 (lines 361–379):
  `Papers.arxiv_2401_00969.exists_counterexample_thm2_12_missing_lower`,
  `Papers.arxiv_2401_00969.exists_counterexample_thm2_12_missing_upper`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2401_00969

/-! ### Helper definitions on `(Unit, Measure.count)` -/

section UnitHelpers

private lemma integral_unit_count {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Unit → E) :
    (∫ ς : Unit, f ς ∂Measure.count) = f () := by
  rw [integral_fintype Integrable.of_finite, Finset.univ_unique, Finset.sum_singleton]
  have h1 : (Measure.count : Measure Unit).real {()} = 1 := by
    simp [measureReal_def]
  rw [h1, one_smul]

private lemma integrable_unit_count {E : Type*} [NormedAddCommGroup E] (f : Unit → E) :
    Integrable f (Measure.count : Measure Unit) :=
  Integrable.of_finite

private def realBasisSeq : ℕ → Unit → ℝ := fun _ _ ↦ 1

private lemma isMeasurableFiberSeq_realBasisSeq :
    IsMeasurableFiberSeq ℝ realBasisSeq := by
  refine ⟨fun _ x ↦ subset_closure ?_, fun _ _ ↦ Measurable.of_discrete⟩
  rw [SetLike.mem_coe]
  have h1 : (1 : ℝ) ∈ Submodule.span ℝ (Set.range fun n : ℕ ↦ realBasisSeq n ()) :=
    Submodule.subset_span ⟨0, rfl⟩
  simpa using Submodule.smul_mem _ x h1

private lemma isMeasurableGFamily_realBasisSeq (χ : Unit → ℝ →L[ℝ] ℝ) :
    IsMeasurableGFamily realBasisSeq Measure.count χ :=
  fun _ _ ↦ Measurable.aestronglyMeasurable Measurable.of_discrete

private lemma contGMixedFrameCLM_real_unit (ξ χ : Unit → ℝ →L[ℝ] ℝ)
    (hξ : IsContinuousGBessel (Measure.count : Measure Unit) ξ)
    (hχ : IsContinuousGBessel (Measure.count : Measure Unit) χ) (f : ℝ) :
    contGMixedFrameCLM isMeasurableFiberSeq_realBasisSeq Measure.count ξ χ f =
      (ξ ()).adjoint (χ () f) := by
  rw [contGMixedFrameCLM_eq_integral isMeasurableFiberSeq_realBasisSeq
    (isMeasurableGFamily_realBasisSeq ξ) hξ (isMeasurableGFamily_realBasisSeq χ) hχ f
    (integrable_unit_count _), integral_unit_count]

/-! ### Lemma 2.6 and Proposition 2.7 counterexamples on `EuclideanSpace ℝ (Fin 2)` -/

private abbrev Euc2 : Type := EuclideanSpace ℝ (Fin 2)

private noncomputable def euc2BasisSeq (n : ℕ) (_ : Unit) : Euc2 :=
  if h : n < 2 then EuclideanSpace.basisFun (Fin 2) ℝ ⟨n, h⟩ else 0

private lemma isMeasurableFiberSeq_euc2BasisSeq :
    IsMeasurableFiberSeq ℝ euc2BasisSeq := by
  refine ⟨fun _ x ↦ subset_closure ?_, fun _ _ ↦ Measurable.of_discrete⟩
  rw [SetLike.mem_coe]
  have hspan : Submodule.span ℝ (Set.range fun n : ℕ ↦ euc2BasisSeq n ()) = ⊤ := by
    rw [eq_top_iff]
    have hbasis := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.span_eq
    rw [← hbasis]
    refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨i.1, ?_⟩
    simp [euc2BasisSeq, i.2]
  rw [hspan]
  trivial

private lemma isMeasurableGFamily_euc2BasisSeq (χ : Unit → Euc2 →L[ℝ] Euc2) :
    IsMeasurableGFamily euc2BasisSeq Measure.count χ :=
  fun _ _ ↦ Measurable.aestronglyMeasurable (Measurable.of_discrete)

private noncomputable def proj0CLM : Euc2 →L[ℝ] Euc2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }

private noncomputable def shift0To1CLM : Euc2 →L[ℝ] Euc2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![0, x 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }

private noncomputable def proj1CLM : Euc2 →L[ℝ] Euc2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![0, x 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by
        ext i; fin_cases i <;> simp }

private lemma norm_euc2_sq (x : Euc2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma inner_euc2 (x y : Euc2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma adjoint_proj0CLM : proj0CLM.adjoint = proj0CLM := by
  ext x : 1
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_euc2, inner_euc2]
  simp [proj0CLM]

private lemma adjoint_proj1CLM_comp_shift0To1CLM (x : Euc2) :
    proj1CLM.adjoint (shift0To1CLM x) = shift0To1CLM x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_euc2, inner_euc2]
  simp [proj1CLM, shift0To1CLM]

private lemma adjoint_shift0To1CLM_comp_shift0To1CLM (x : Euc2) :
    shift0To1CLM.adjoint (shift0To1CLM x) = proj0CLM x := by
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, inner_euc2, inner_euc2]
  simp [proj0CLM, shift0To1CLM]

private lemma norm_proj0CLM_sq (x : Euc2) : ‖proj0CLM x‖ ^ 2 = x 0 ^ 2 := by
  rw [norm_euc2_sq]
  simp [proj0CLM]

private lemma norm_shift0To1CLM_sq (x : Euc2) : ‖shift0To1CLM x‖ ^ 2 = x 0 ^ 2 := by
  rw [norm_euc2_sq]
  simp [shift0To1CLM]

private lemma norm_proj1CLM_sq (x : Euc2) : ‖proj1CLM x‖ ^ 2 = x 1 ^ 2 := by
  rw [norm_euc2_sq]
  simp [proj1CLM]

private lemma isContinuousGBesselWithBound_shift0To1 :
    IsContinuousGBesselWithBound (Measure.count : Measure Unit) (fun _ ↦ shift0To1CLM) 1 := by
  refine ⟨zero_le_one, fun f ↦ ⟨integrable_unit_count _, ?_⟩⟩
  rw [integral_unit_count, norm_shift0To1CLM_sq, norm_euc2_sq, one_mul]
  linarith [sq_nonneg (f 1)]

private lemma isContinuousGBesselWithBound_proj1 :
    IsContinuousGBesselWithBound (Measure.count : Measure Unit) (fun _ ↦ proj1CLM) 1 := by
  refine ⟨zero_le_one, fun f ↦ ⟨integrable_unit_count _, ?_⟩⟩
  rw [integral_unit_count, norm_proj1CLM_sq, norm_euc2_sq, one_mul]
  linarith [sq_nonneg (f 0)]

private lemma not_isContinuousLGFrame_proj1 :
    ¬ IsContinuousLGFrame (Measure.count : Measure Unit) proj0CLM (fun _ ↦ proj1CLM) := by
  rintro ⟨a, _, hab⟩
  let e₀ : Euc2 := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have hlow := hab.lower_le e₀
  rw [integral_unit_count, adjoint_proj0CLM, norm_proj0CLM_sq, norm_proj1CLM_sq] at hlow
  have he0 : e₀ 0 = 1 := by simp [e₀]
  have he1 : e₀ 1 = 0 := by simp [e₀]
  rw [he0, he1] at hlow
  linarith [hab.lower_pos]

/-- **Counterexample to Lemma 2.6** (`arXiv:2401.00969v1`, lines 207–210): On the separable Hilbert
space `H = EuclideanSpace ℝ (Fin 2)` over `(Unit, Measure.count)`, there exist a closed-range
operator `L : H →L[ℝ] H` and weakly measurable `1`-$g$-Bessel families `χ, ξ : Unit → H →L[ℝ] H`
such that `‖contGMixedFrameCLM he Measure.count ξ χ f‖ = 1 * ‖L.adjoint f‖` for all `f : H`, yet `ξ`
is **not** a continuous `L`-$g$-frame. -/
theorem exists_counterexample_lemma2_6_asymmetric :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (e : ℕ → Unit → EuclideanSpace ℝ (Fin 2))
      (he : IsMeasurableFiberSeq ℝ e)
      (χ ξ : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsClosed (LinearMap.range (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsMeasurableGFamily e Measure.count χ ∧
      IsContinuousGBesselWithBound Measure.count χ 1 ∧
      IsMeasurableGFamily e Measure.count ξ ∧
      IsContinuousGBesselWithBound Measure.count ξ 1 ∧
      (∀ f, 1 * ‖L.adjoint f‖ ≤ ‖contGMixedFrameCLM he Measure.count ξ χ f‖) ∧
      IsContinuousLGFrame Measure.count L χ ∧
      ¬ IsContinuousLGFrame Measure.count L ξ := by
  let he := isMeasurableFiberSeq_euc2BasisSeq
  let χ : Unit → Euc2 →L[ℝ] Euc2 := fun _ ↦ shift0To1CLM
  let ξ : Unit → Euc2 →L[ℝ] Euc2 := fun _ ↦ proj1CLM
  have hclosed : IsClosed (LinearMap.range (proj0CLM : Euc2 →ₗ[ℝ] Euc2) : Set Euc2) :=
    Submodule.isClosed_of_finiteDimensional _
  have hχ_m := isMeasurableGFamily_euc2BasisSeq χ
  have hξ_m := isMeasurableGFamily_euc2BasisSeq ξ
  have hχ_b := isContinuousGBesselWithBound_shift0To1
  have hξ_b := isContinuousGBesselWithBound_proj1
  have hbound : ∀ f : Euc2, 1 * ‖proj0CLM.adjoint f‖ ≤
      ‖contGMixedFrameCLM he Measure.count ξ χ f‖ := fun f ↦ by
    rw [contGMixedFrameCLM_eq_integral he hξ_m hξ_b.isContinuousGBessel hχ_m
      hχ_b.isContinuousGBessel f (integrable_unit_count _), integral_unit_count,
      adjoint_proj1CLM_comp_shift0To1CLM, adjoint_proj0CLM, one_mul, ← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (norm_nonneg (shift0To1CLM f)), norm_proj0CLM_sq, norm_shift0To1CLM_sq]
  refine ⟨proj0CLM, euc2BasisSeq, he, χ, ξ, hclosed, hχ_m, hχ_b, hξ_m, hξ_b, hbound,
    isContinuousLGFrame_of_opNorm_contGMixedFrameCLM_ge he hχ_m hχ_b.isContinuousGBessel
      hξ_b.isContinuousGBessel zero_lt_one hbound,
    not_isContinuousLGFrame_proj1⟩

/-- **Counterexample to Proposition 2.7** (`arXiv:2401.00969v1`, lines 231–235): On the separable
Hilbert space `H = EuclideanSpace ℝ (Fin 2)` over `(Unit, Measure.count)`, there exist a
closed-range operator `L : H →L[ℝ] H` and `1`-$g$-Bessel families `χ, ξ, χ', ξ'` such that
`1 * ‖L.adjoint f‖ ≤ ‖(S_{χ, χ'}^J + S_{ξ, ξ'}^{Jᶜ}) f‖` for every measurable `J ⊆ Unit` and
`f : H`, `(χ', ξ')` are woven continuous `L`-$g$-frames, yet `(χ, ξ)` are **not** woven continuous
`L`-$g$-frames. -/
theorem exists_counterexample_prop2_7_asymmetric :
    ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (e : ℕ → Unit → EuclideanSpace ℝ (Fin 2))
      (he : IsMeasurableFiberSeq ℝ e)
      (χ ξ χ' ξ' : Unit → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)),
      IsClosed (LinearMap.range (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
        Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsMeasurableGFamily e Measure.count χ ∧ IsContinuousGBesselWithBound Measure.count χ 1 ∧
      IsMeasurableGFamily e Measure.count ξ ∧ IsContinuousGBesselWithBound Measure.count ξ 1 ∧
      IsMeasurableGFamily e Measure.count χ' ∧ IsContinuousGBesselWithBound Measure.count χ' 1 ∧
      IsMeasurableGFamily e Measure.count ξ' ∧ IsContinuousGBesselWithBound Measure.count ξ' 1 ∧
      (∀ ⦃J : Set Unit⦄, MeasurableSet J → ∀ f,
        1 * ‖L.adjoint f‖ ≤
          ‖(contGMixedFrameOnCLM he Measure.count J χ χ' +
              contGMixedFrameOnCLM he Measure.count Jᶜ ξ ξ') f‖) ∧
      IsWovenContinuousLGFrame Measure.count L χ' ξ' ∧
      ¬ IsWovenContinuousLGFrame Measure.count L χ ξ := by
  let he := isMeasurableFiberSeq_euc2BasisSeq
  let χ : Unit → Euc2 →L[ℝ] Euc2 := fun _ ↦ proj1CLM
  let χ' : Unit → Euc2 →L[ℝ] Euc2 := fun _ ↦ shift0To1CLM
  have hclosed : IsClosed (LinearMap.range (proj0CLM : Euc2 →ₗ[ℝ] Euc2) : Set Euc2) :=
    Submodule.isClosed_of_finiteDimensional _
  have hχ_m := isMeasurableGFamily_euc2BasisSeq χ
  have hχ'_m := isMeasurableGFamily_euc2BasisSeq χ'
  have hχ_b := isContinuousGBesselWithBound_proj1
  have hχ'_b := isContinuousGBesselWithBound_shift0To1
  have hS_unit : contGMixedFrameCLM he Measure.count χ χ' = shift0To1CLM := by
    ext f : 1
    rw [contGMixedFrameCLM_eq_integral he hχ_m hχ_b.isContinuousGBessel hχ'_m
      hχ'_b.isContinuousGBessel f (integrable_unit_count _), integral_unit_count]
    exact adjoint_proj1CLM_comp_shift0To1CLM f
  have hbound : ∀ ⦃J : Set Unit⦄, MeasurableSet J → ∀ f : Euc2,
      1 * ‖proj0CLM.adjoint f‖ ≤
        ‖(contGMixedFrameOnCLM he Measure.count J χ χ' +
            contGMixedFrameOnCLM he Measure.count Jᶜ χ χ') f‖ := fun J _ f ↦ by
    have hsum : contGMixedFrameOnCLM he Measure.count J χ χ' f +
        contGMixedFrameOnCLM he Measure.count Jᶜ χ χ' f = shift0To1CLM f := by
      by_cases hmem : () ∈ J
      · have hJ_eq : J = Set.univ := eq_univ_of_forall fun u ↦ by cases u; exact hmem
        have hzero : contGMixedFrameOnCLM he Measure.count (Set.univ : Set Unit)ᶜ χ χ' f = 0 := by
          refine ext_inner_right ℝ fun g ↦ ?_
          rw [inner_contGMixedFrameOnCLM he _ hχ_m hχ_b.isContinuousGBessel hχ'_m
            hχ'_b.isContinuousGBessel f g, compl_univ, Measure.restrict_empty,
            integral_zero_measure, inner_zero_left]
        rw [hJ_eq, hzero, add_zero, contGMixedFrameOnCLM_def, Measure.restrict_univ, hS_unit]
      · have hJ_eq : J = ∅ := eq_empty_iff_forall_notMem.mpr fun u ↦ by cases u; exact hmem
        have hzero : contGMixedFrameOnCLM he Measure.count (∅ : Set Unit) χ χ' f = 0 := by
          refine ext_inner_right ℝ fun g ↦ ?_
          rw [inner_contGMixedFrameOnCLM he _ hχ_m hχ_b.isContinuousGBessel hχ'_m
            hχ'_b.isContinuousGBessel f g, Measure.restrict_empty, integral_zero_measure,
            inner_zero_left]
        rw [hJ_eq, hzero, zero_add, compl_empty, contGMixedFrameOnCLM_def, Measure.restrict_univ,
          hS_unit]
    rw [add_apply, hsum, adjoint_proj0CLM, one_mul, ← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (norm_nonneg (shift0To1CLM f)), norm_proj0CLM_sq, norm_shift0To1CLM_sq]
  have hnot_woven : ¬ IsWovenContinuousLGFrame Measure.count proj0CLM χ χ := by
    rintro ⟨_, _, h, _⟩
    exact not_isContinuousLGFrame_proj1 h
  exact ⟨proj0CLM, euc2BasisSeq, he, χ, χ, χ', χ', hclosed, hχ_m, hχ_b, hχ_m, hχ_b, hχ'_m, hχ'_b,
    hχ'_m, hχ'_b, hbound,
    isWovenContinuousLGFrame_of_opNorm_mixed_sum_ge he hχ_b hχ_b hχ'_m hχ'_b hχ'_m hχ'_b
      zero_lt_one hbound,
    hnot_woven⟩

/-! ### Theorem 2.11 counterexamples on `H = ℝ`, `(Unit, Measure.count)` -/

private lemma adjoint_smul_id_real (c : ℝ) :
    (c • ContinuousLinearMap.id ℝ ℝ).adjoint = c • ContinuousLinearMap.id ℝ ℝ := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  refine ext_inner_right ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, RCLike.inner_apply,
    RCLike.conj_to_real]
  ring

/-- **Counterexample to Theorem 2.11 (exact $L$-dual branch)** (`arXiv:2401.00969v1`,
lines 335–340): On `H = ℝ` over `(Unit, Measure.count)` with `L = id`, `Φ = (1 / 2) • id`
(`D = 1 / 4`), `χ = 2 • id` (`S_{Φ, χ} = id`), and `ξ = (-1) • id` (`G = 3`), the printed condition
`D * G < 1` (`3 / 4 < 1`) holds, yet `Φ` is **not** an approximate `L`-dual of `ξ`
(`‖L 1 - S_{Φ, ξ} 1‖ = 3 / 2 > 1 = ‖L 1‖`). -/
theorem exists_counterexample_thm2_11_exact_dual :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ (e : ℕ → Unit → ℝ) (he : IsMeasurableFiberSeq ℝ e)
      (χ Φ ξ : Unit → ℝ →L[ℝ] ℝ) (D G : ℝ),
      IsClosed (LinearMap.range (L : ℝ →ₗ[ℝ] ℝ) : Set ℝ) ∧
      IsContinuousLDual he Measure.count L χ Φ ∧
      IsContinuousGBesselWithBound Measure.count Φ D ∧
      IsMeasurableGFamily e Measure.count ξ ∧
      0 ≤ G ∧
      (∀ f : ℝ, Integrable (fun ς ↦ ‖(χ ς - ξ ς) f‖ ^ 2) Measure.count) ∧
      (∀ f : ℝ, Real.sqrt (∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂Measure.count) ≤ G * ‖L f‖) ∧
      D * G < 1 ∧
      ¬ IsApproxContinuousLDual he Measure.count L ξ Φ := by
  intro L
  let he := isMeasurableFiberSeq_realBasisSeq
  let χ : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let Φ : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let ξ : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hclosed : IsClosed (LinearMap.range (L : ℝ →ₗ[ℝ] ℝ) : Set ℝ) :=
    Submodule.isClosed_of_finiteDimensional _
  have hχ_b : IsContinuousGBesselWithBound Measure.count χ 4 := by
    refine ⟨by norm_num, fun f ↦ ⟨integrable_unit_count _, ?_⟩⟩
    rw [integral_unit_count]
    simp only [χ, smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow]
    norm_num
  have hΦ_D : IsContinuousGBesselWithBound Measure.count Φ (1 / 4) := by
    refine ⟨by norm_num, fun f ↦ ⟨integrable_unit_count _, ?_⟩⟩
    rw [integral_unit_count]
    simp only [Φ, smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow]
    norm_num
  have hξ_b : IsContinuousGBesselWithBound Measure.count ξ 1 := by
    refine ⟨by norm_num, fun f ↦ ⟨integrable_unit_count _, ?_⟩⟩
    rw [integral_unit_count]
    simp only [ξ, smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow]
    norm_num
  have hdual : IsContinuousLDual he Measure.count L χ Φ := by
    refine ⟨isMeasurableGFamily_realBasisSeq χ, hχ_b.isContinuousGBessel,
      isMeasurableGFamily_realBasisSeq Φ, hΦ_D.isContinuousGBessel, fun f ↦ ?_⟩
    rw [contGMixedFrameCLM_real_unit Φ χ hΦ_D.isContinuousGBessel hχ_b.isContinuousGBessel f]
    simp only [Φ, χ, adjoint_smul_id_real, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    change f = 1 / 2 * (2 * f)
    ring
  have hdiff : ∀ f : ℝ,
      Real.sqrt (∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂Measure.count) ≤ 3 * ‖L f‖ := fun f ↦ by
    rw [integral_unit_count]
    have heq : ‖(χ () - ξ ()) f‖ ^ 2 = (3 * ‖L f‖) ^ 2 := by
      simp only [L, χ, ξ, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs]
      calc |2 * f - -1 * f| ^ 2 = (2 * f - -1 * f) ^ 2 := sq_abs _
        _ = 9 * f ^ 2 := by ring
        _ = 9 * |f| ^ 2 := by rw [sq_abs]
        _ = (3 * |f|) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hnot_approx : ¬ IsApproxContinuousLDual he Measure.count L ξ Φ := by
    rintro ⟨t, _, _, _, _, _, ht1, hrate⟩
    have h1 := hrate 1
    rw [contGMixedFrameCLM_real_unit Φ ξ hΦ_D.isContinuousGBessel hξ_b.isContinuousGBessel 1] at h1
    simp only [L, Φ, ξ, adjoint_smul_id_real, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs] at h1
    norm_num at h1
    linarith
  exact ⟨realBasisSeq, he, χ, Φ, ξ, 1 / 4, 3, hclosed, hdual, hΦ_D,
    isMeasurableGFamily_realBasisSeq ξ, by norm_num, fun _ ↦ integrable_unit_count _, hdiff,
    by norm_num, hnot_approx⟩

/-- **Counterexample to Theorem 2.11 (approximate $L$-dual branch)** (`arXiv:2401.00969v1`,
lines 335–340): On `H = ℝ` over `(Unit, Measure.count)` with `L = id`, `Φ = (1 / 4) • id`
(`D = 1 / 16`), `χ = 3 • id` (approximate `L`-dual rate `t = 1 / 4`), and `ξ = (-5) • id`
(`G = 8`), the printed condition `Real.sqrt (D * G) < 1 - t` (`√(1 / 2) < 3 / 4`) holds, yet `Φ` is
**not** an approximate `L`-dual of `ξ` (`‖L 1 - S_{Φ, ξ} 1‖ = 9 / 4 > 1 = ‖L 1‖`). -/
theorem exists_counterexample_thm2_11_approx_dual :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ (e : ℕ → Unit → ℝ) (he : IsMeasurableFiberSeq ℝ e)
      (χ Φ ξ : Unit → ℝ →L[ℝ] ℝ) (t D G : ℝ),
      IsClosed (LinearMap.range (L : ℝ →ₗ[ℝ] ℝ) : Set ℝ) ∧
      IsApproxContinuousLDualWithRate he Measure.count L χ Φ t ∧
      IsContinuousGBesselWithBound Measure.count Φ D ∧
      IsMeasurableGFamily e Measure.count ξ ∧
      0 ≤ G ∧
      (∀ f : ℝ, Integrable (fun ς ↦ ‖(χ ς - ξ ς) f‖ ^ 2) Measure.count) ∧
      (∀ f : ℝ, Real.sqrt (∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂Measure.count) ≤ G * ‖L f‖) ∧
      Real.sqrt (D * G) < 1 - t ∧
      ¬ IsApproxContinuousLDual he Measure.count L ξ Φ := by
  intro L
  let he := isMeasurableFiberSeq_realBasisSeq
  let χ : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let Φ : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  let ξ : Unit → ℝ →L[ℝ] ℝ := fun _ ↦ (-5 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hclosed : IsClosed (LinearMap.range (L : ℝ →ₗ[ℝ] ℝ) : Set ℝ) :=
    Submodule.isClosed_of_finiteDimensional _
  have hχ_b : IsContinuousGBesselWithBound Measure.count χ 9 := by
    refine ⟨by norm_num, fun f ↦ ⟨integrable_unit_count _, ?_⟩⟩
    rw [integral_unit_count]
    simp only [χ, smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow]
    norm_num
  have hΦ_D : IsContinuousGBesselWithBound Measure.count Φ (1 / 16) := by
    refine ⟨by norm_num, fun f ↦ ⟨integrable_unit_count _, ?_⟩⟩
    rw [integral_unit_count]
    simp only [Φ, smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow]
    norm_num
  have hξ_b : IsContinuousGBesselWithBound Measure.count ξ 25 := by
    refine ⟨by norm_num, fun f ↦ ⟨integrable_unit_count _, ?_⟩⟩
    rw [integral_unit_count]
    simp only [ξ, smul_apply, ContinuousLinearMap.id_apply, norm_smul, mul_pow]
    norm_num
  have happrox : IsApproxContinuousLDualWithRate he Measure.count L χ Φ (1 / 4) := by
    refine ⟨isMeasurableGFamily_realBasisSeq χ, hχ_b.isContinuousGBessel,
      isMeasurableGFamily_realBasisSeq Φ, hΦ_D.isContinuousGBessel, by norm_num, by norm_num,
      fun f ↦ ?_⟩
    rw [contGMixedFrameCLM_real_unit Φ χ hΦ_D.isContinuousGBessel hχ_b.isContinuousGBessel f]
    simp only [L, Φ, χ, adjoint_smul_id_real, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs]
    have hsub : f - 1 / 4 * (3 * f) = (1 / 4 : ℝ) * f := by ring
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hdiff : ∀ f : ℝ,
      Real.sqrt (∫ ς, ‖(χ ς - ξ ς) f‖ ^ 2 ∂Measure.count) ≤ 8 * ‖L f‖ := fun f ↦ by
    rw [integral_unit_count]
    have heq : ‖(χ () - ξ ()) f‖ ^ 2 = (8 * ‖L f‖) ^ 2 := by
      simp only [L, χ, ξ, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.norm_eq_abs]
      calc |3 * f - -5 * f| ^ 2 = (3 * f - -5 * f) ^ 2 := sq_abs _
        _ = 64 * f ^ 2 := by ring
        _ = 64 * |f| ^ 2 := by rw [sq_abs]
        _ = (8 * |f|) ^ 2 := by ring
    rw [heq, Real.sqrt_sq (by positivity)]
  have hsqrt_lt : Real.sqrt ((1 / 16 : ℝ) * 8) < 1 - 1 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 - 1 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hnot_approx : ¬ IsApproxContinuousLDual he Measure.count L ξ Φ := by
    rintro ⟨t, _, _, _, _, _, ht1, hrate⟩
    have h1 := hrate 1
    rw [contGMixedFrameCLM_real_unit Φ ξ hΦ_D.isContinuousGBessel hξ_b.isContinuousGBessel 1] at h1
    simp only [L, Φ, ξ, adjoint_smul_id_real, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      Real.norm_eq_abs] at h1
    norm_num at h1
    linarith
  exact ⟨realBasisSeq, he, χ, Φ, ξ, 1 / 4, 1 / 16, 8, hclosed, happrox, hΦ_D,
    isMeasurableGFamily_realBasisSeq ξ, by norm_num, fun _ ↦ integrable_unit_count _, hdiff,
    hsqrt_lt, hnot_approx⟩

/-! ### Theorem 2.12 counterexamples on `H = ℝ`, `(Unit, Measure.count)` -/

private lemma isWoven_id_unit :
    IsWovenContinuousLGFrameWithBounds (Measure.count : Measure Unit)
      (ContinuousLinearMap.id ℝ ℝ)
      (fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ)
      (fun _ : Unit ↦ ContinuousLinearMap.id ℝ ℝ) 1 1 := by
  rw [isWovenContinuousLGFrameWithBounds_self_iff]
  refine ⟨zero_lt_one, le_rfl, fun f ↦ ⟨integrable_unit_count _, ?_, ?_⟩⟩
  · rw [integral_unit_count, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, one_mul]
  · rw [integral_unit_count, ContinuousLinearMap.id_apply, one_mul]

/-- **Counterexample to Theorem 2.12 (omitted lower bound on `K'_ς`)** (`arXiv:2401.00969v1`,
lines 361–364): On `H = ℝ` over `(Unit, Measure.count)` with `L = T = id`, `(χ, ξ) = (id, id)`
(`(1, 1)`-woven), `α = 1`, `β = 2`, `T₁ = id`, and `T₂ = 0`, the printed one-sided hypotheses
`α * ‖v‖ ≤ ‖T₁ ς v‖` and `‖T₂ ς v‖ ≤ β * ‖v‖` (`0 < α < β`) hold, yet the composed pair is **not**
woven for `T^* L`. -/
theorem exists_counterexample_thm2_12_missing_lower :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let T : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ (χ ξ T₁ T₂ : Unit → ℝ →L[ℝ] ℝ) (a b α β : ℝ),
      IsClosed (LinearMap.range (L : ℝ →ₗ[ℝ] ℝ) : Set ℝ) ∧
      IsWovenContinuousLGFrameWithBounds Measure.count L χ ξ a b ∧
      0 < α ∧ α < β ∧
      (∀ ς (v : ℝ), α * ‖v‖ ≤ ‖T₁ ς v‖) ∧
      (∀ ς (v : ℝ), ‖T₂ ς v‖ ≤ β * ‖v‖) ∧
      ¬ IsWovenContinuousLGFrame Measure.count (T.adjoint.comp L)
          (fun ς ↦ (T₁ ς).comp ((χ ς).comp T))
          (fun ς ↦ (T₂ ς).comp ((ξ ς).comp T)) := by
  intro L T
  let idR : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  refine ⟨fun _ ↦ idR, fun _ ↦ idR, fun _ ↦ idR, fun _ ↦ 0, 1, 1, 1, 2,
    Submodule.isClosed_of_finiteDimensional _, isWoven_id_unit, zero_lt_one, by norm_num,
    fun _ v ↦ by simp [idR], fun _ v ↦ by rw [zero_apply, norm_zero]; positivity, ?_⟩
  rintro ⟨a', _, _, ⟨c, _, hc⟩, _⟩
  have hlow := hc.lower_le 1
  rw [integral_unit_count] at hlow
  have hadj1 : (T.adjoint.comp L).adjoint 1 = 1 := by
    rw [ContinuousLinearMap.adjoint_comp, T.adjoint_adjoint, ContinuousLinearMap.comp_apply]
    simp [L, T, ContinuousLinearMap.adjoint_id]
  rw [hadj1] at hlow
  simp only [T, idR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, zero_apply,
    norm_zero, norm_one] at hlow
  norm_num at hlow
  linarith [hc.lower_pos]

/-- **Counterexample to Theorem 2.12 (omitted upper bound on `K_ς`)** (`arXiv:2401.00969v1`,
lines 361–364): On `H = ℝ` over `(Unit, Measure.count)` with `L = T = id`, `(χ, ξ) = (id, id)`
(`(1, 1)`-woven), `α = 1`, `β = 2`, `T₁ = 3 • id`, and `T₂ = id`, the printed one-sided hypotheses
`α * ‖v‖ ≤ ‖T₁ ς v‖` and `‖T₂ ς v‖ ≤ β * ‖v‖` (`0 < α < β`) hold, yet
`(α ^ 2 * a, β ^ 2 * b * ‖T‖ ^ 2)` (`= (1, 4)`) fails as universal weaving bounds because
`∫_univ ‖T₁ ς (χ ς (T 1))‖^2 = 9 > 4`. -/
theorem exists_counterexample_thm2_12_missing_upper :
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let T : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    ∃ (χ ξ T₁ T₂ : Unit → ℝ →L[ℝ] ℝ) (a b α β : ℝ),
      IsClosed (LinearMap.range (L : ℝ →ₗ[ℝ] ℝ) : Set ℝ) ∧
      IsWovenContinuousLGFrameWithBounds Measure.count L χ ξ a b ∧
      0 < α ∧ α < β ∧
      (∀ ς (v : ℝ), α * ‖v‖ ≤ ‖T₁ ς v‖) ∧
      (∀ ς (v : ℝ), ‖T₂ ς v‖ ≤ β * ‖v‖) ∧
      ¬ IsWovenContinuousLGFrameWithBounds Measure.count (T.adjoint.comp L)
          (fun ς ↦ (T₁ ς).comp ((χ ς).comp T))
          (fun ς ↦ (T₂ ς).comp ((ξ ς).comp T))
          (α ^ 2 * a) (β ^ 2 * b * ‖T‖ ^ 2) := by
  intro L T
  let idR : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  refine ⟨fun _ ↦ idR, fun _ ↦ idR, fun _ ↦ (3 : ℝ) • idR, fun _ ↦ idR, 1, 1, 1, 2,
    Submodule.isClosed_of_finiteDimensional _, isWoven_id_unit, zero_lt_one, by norm_num,
    fun _ v ↦ ?_, fun _ v ↦ ?_, ?_⟩
  · simp only [idR, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs]
    have h3 : |(3 : ℝ)| = 3 := by norm_num
    rw [h3]
    linarith [abs_nonneg v]
  · simp only [idR, ContinuousLinearMap.id_apply, Real.norm_eq_abs]
    linarith [abs_nonneg v]
  · rintro ⟨_, _, _, _, hweave⟩
    have hhi := (hweave MeasurableSet.univ 1).2
    rw [Measure.restrict_univ, compl_univ, Measure.restrict_empty, integral_zero_measure, add_zero,
      integral_unit_count] at hhi
    have hop : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [T]
    have hop_sq : ‖T‖ ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (norm_nonneg T) hop 2
    have hlhs : ‖(((3 : ℝ) • idR).comp (idR.comp T)) 1‖ ^ 2 = 9 := by
      simp only [T, idR, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, smul_apply,
        norm_smul, norm_one, Real.norm_eq_abs]
      norm_num
    have hrhs : (2 : ℝ) ^ 2 * 1 * ‖T‖ ^ 2 * ‖(1 : ℝ)‖ ^ 2 ≤ 4 := by
      rw [norm_one]
      linarith [hop_sq]
    linarith [hhi, hlhs, hrhs]

end UnitHelpers

end Papers.arxiv_2401_00969
