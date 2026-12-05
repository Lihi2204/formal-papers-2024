module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Defant, Daniel Galicer, Martín
   Mansilla, Mieczysław Mastyło, Santiago Muro, "Ryll-Wojtaszczyk Formulas for bihomogeneous
   polynomials on the sphere", arXiv:2411.12579 (v2), https://arxiv.org/abs/2411.12579v2, DOI:
   https://doi.org/10.1016/j.jfa.2026.111360. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Papers.arxiv_2411_12579.SphereRudinTriple

import Papers.arxiv_2411_12579.UpperBounds

/-!
# Non-Compact Inclusions and Variants of Ryll–Wojtaszczyk Results

Formalizes under standard Lean axioms Section 7 of `arXiv:2411.12579v2`: Rutovitz's exact complex
Hilbert projection constant formula and its `√n` lower bound, the reproducing-kernel `L²`-to-`L^∞`
norm inequality and general Ryll–Wojtaszczyk `L²` lower bound on Rudin triples, the abstract
non-compactness criterion for the canonical inclusion `X →L[ℂ] L¹(μ)`, and the non-compactness of
the `L¹(S^{2n-1}, σ_n)` inclusion on any subspace containing the closed infinite-degree biharmonic
spans `ℋ_{J, q}` or `ℋ_{p, J}` (`n ≥ 2`).

## Main declarations

* `Papers.arxiv_2411_12579.projectionConstant_euclideanSpace_complex`,
  `Papers.arxiv_2411_12579.sqrt_pi_div_two_mul_sqrt_le_projectionConstant_euclideanSpace_complex`
* `Papers.arxiv_2411_12579.inclusionL1`,
  `Papers.arxiv_2411_12579.inclusionL1_def`,
  `Papers.arxiv_2411_12579.inclusionL1_apply`
* `Papers.arxiv_2411_12579.norm_le_sqrt_finrank_mul_l2_of_mem`,
  `Papers.arxiv_2411_12579.exists_norm_one_l2_ge`,
  `Papers.arxiv_2411_12579.exists_bihomogeneousSphere_zero_right_norm_one_l2_ge`,
  `Papers.arxiv_2411_12579.not_isCompactOperator_inclusion_L1`
* `Papers.arxiv_2411_12579.biharmonicSphereLeftClosure`,
  `Papers.arxiv_2411_12579.biharmonicSphereLeftClosure_def`,
  `Papers.arxiv_2411_12579.isClosed_biharmonicSphereLeftClosure`,
  `Papers.arxiv_2411_12579.biharmonicSphereSubmodule_le_biharmonicSphereLeftClosure`,
  `Papers.arxiv_2411_12579.not_isCompactOperator_inclusion_L1_of_biharmonicSphereLeftClosure`,
  `Papers.arxiv_2411_12579.not_isCompactOperator_inclusion_L1_biharmonicSphereLeftClosure`
* `Papers.arxiv_2411_12579.biharmonicSphereRightClosure`,
  `Papers.arxiv_2411_12579.biharmonicSphereRightClosure_def`,
  `Papers.arxiv_2411_12579.isClosed_biharmonicSphereRightClosure`,
  `Papers.arxiv_2411_12579.biharmonicSphereSubmodule_le_biharmonicSphereRightClosure`,
  `Papers.arxiv_2411_12579.not_isCompactOperator_inclusion_L1_of_biharmonicSphereRightClosure`,
  `Papers.arxiv_2411_12579.not_isCompactOperator_inclusion_L1_biharmonicSphereRightClosure`

## Source correspondence

All references are to `JFA_revised__1_.tex` (`arXiv:2411.12579v2`):
* Ryll–Wojtaszczyk holomorphic `L²` lower bound (line 2316):
  `exists_bihomogeneousSphere_zero_right_norm_one_l2_ge`
* Equation (27) (lines 2319–2323, 2357–2358): `projectionConstant_euclideanSpace_complex`,
  `sqrt_pi_div_two_mul_sqrt_le_projectionConstant_euclideanSpace_complex`
* Theorem 7.1, Equation (28) (lines 2330–2375):
  `norm_le_sqrt_finrank_mul_l2_of_mem`, `exists_norm_one_l2_ge`
* Corollary 7.2 (lines 2382–2402): `inclusionL1`, `inclusionL1_def`, `inclusionL1_apply`,
  `not_isCompactOperator_inclusion_L1`
* Infinite-index biharmonic subspace `ℋ_{J, q}` and Corollary 7.3
  (lines 2405–2418): `biharmonicSphereLeftClosure`, `biharmonicSphereLeftClosure_def`,
  `isClosed_biharmonicSphereLeftClosure`,
  `biharmonicSphereSubmodule_le_biharmonicSphereLeftClosure`,
  `not_isCompactOperator_inclusion_L1_of_biharmonicSphereLeftClosure`,
  `not_isCompactOperator_inclusion_L1_biharmonicSphereLeftClosure`
* Symmetric infinite-index biharmonic subspace `ℋ_{p, J}` observation (lines 2421–2422):
  `biharmonicSphereRightClosure`, `biharmonicSphereRightClosure_def`,
  `isClosed_biharmonicSphereRightClosure`,
  `biharmonicSphereSubmodule_le_biharmonicSphereRightClosure`,
  `not_isCompactOperator_inclusion_L1_of_biharmonicSphereRightClosure`,
  `not_isCompactOperator_inclusion_L1_biharmonicSphereRightClosure`
-/

public section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MvPolynomial NNReal

namespace Papers.arxiv_2411_12579

/-! ### Section 1: Rutovitz's projection constant formula for complex Hilbert spaces -/

section RutovitzFormula

private noncomputable def linearHoloPoly {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial (Fin n ⊕ Fin n) ℂ :=
  ∑ r : Fin n, MvPolynomial.C (v r) * MvPolynomial.X (Sum.inl r)

private lemma linearHoloPoly_mem_biharmonic {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    linearHoloPoly v ∈ MvPolynomial.biharmonicSubmodule n 1 0 := by
  rw [MvPolynomial.biharmonicSubmodule_zero_right]
  refine Submodule.sum_mem _ fun r _ ↦ MvPolynomial.mem_bihomogeneousSubmodule_iff.mpr ?_
  simpa using (MvPolynomial.isBihomogeneous_C n (v r)).mul (MvPolynomial.isBihomogeneous_X_inl r)

private lemma evalComplexConj_linearHoloPoly {n : ℕ} (v ζ : EuclideanSpace ℂ (Fin n)) :
    MvPolynomial.evalComplexConj ζ (linearHoloPoly v) = ∑ r : Fin n, v r * ζ r := by
  simp [linearHoloPoly]

private lemma linearHoloPoly_surjective {n : ℕ}
    {P : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hP : P ∈ MvPolynomial.biharmonicSubmodule n 1 0) :
    ∃ v : EuclideanSpace ℂ (Fin n), linearHoloPoly v = P := by
  rw [MvPolynomial.biharmonicSubmodule_zero_right, MvPolynomial.mem_bihomogeneousSubmodule_iff]
    at hP
  refine ⟨WithLp.toLp 2 (fun r ↦ P.coeff (Finsupp.single (Sum.inl r) 1)), ?_⟩
  have hterm : ∀ s ∈ P.support, ∃ r : Fin n, s = Finsupp.single (Sum.inl r) 1 := fun s hs ↦ by
    obtain ⟨h1, h0⟩ := hP s hs
    rw [MvPolynomial.holoDeg_def] at h1
    rw [MvPolynomial.antiHoloDeg_def, Finset.sum_eq_zero_iff] at h0
    obtain ⟨r, hr⟩ : ∃ r : Fin n, s (Sum.inl r) ≠ 0 := by
      by_contra! hall
      have := Finset.sum_eq_zero (s := Finset.univ) fun r _ ↦ hall r
      omega
    have hsp := (Finset.add_sum_erase Finset.univ (fun x ↦ s (Sum.inl x))
      (Finset.mem_univ r)).symm
    have hrest : ∑ x ∈ (Finset.univ : Finset (Fin n)).erase r, s (Sum.inl x) = 0 := by omega
    refine ⟨r, Finsupp.ext fun i ↦ ?_⟩
    cases i with
    | inl r' =>
      by_cases hrr : r' = r
      · subst hrr; simp [show s (Sum.inl r') = 1 by omega]
      · rw [Finset.sum_eq_zero_iff.mp hrest r' (Finset.mem_erase.mpr ⟨hrr, Finset.mem_univ _⟩),
          Finsupp.single_apply, ite_eq_right (fun h ↦ hrr (Sum.inl.inj h).symm)]
    | inr r' => rw [h0 r' (Finset.mem_univ r'), Finsupp.single_apply, ite_eq_right (by simp)]
  classical
  have hsub : P.support ⊆ Finset.univ.image (fun r : Fin n ↦ Finsupp.single (Sum.inl r) 1) :=
    fun s hs ↦ let ⟨r, hr⟩ := hterm s hs; hr ▸ Finset.mem_image_of_mem _ (Finset.mem_univ r)
  conv_rhs => rw [P.as_sum]
  rw [Finset.sum_subset hsub (fun s _ hs ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hs, map_zero]),
    Finset.sum_image fun r₁ _ r₂ _ h ↦ by
      by_contra hne
      have h1 := Finsupp.ext_iff.mp h (Sum.inl r₁)
      rw [Finsupp.single_eq_same, Finsupp.single_apply,
        ite_eq_right (fun he ↦ hne (Sum.inl.inj he).symm)] at h1
      exact one_ne_zero h1]
  exact Finset.sum_congr rfl fun _ _ ↦ MvPolynomial.C_mul_X_eq_monomial

private noncomputable def euclideanToBiharmonicOneZeroLM (n : ℕ) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] MvPolynomial.biharmonicSphereSubmodule n 1 0 where
  toFun v := ⟨MvPolynomial.complexSphereEval n (linearHoloPoly v),
    MvPolynomial.mem_biharmonicSphereSubmodule_iff.mpr
      ⟨linearHoloPoly v, linearHoloPoly_mem_biharmonic v, rfl⟩⟩
  map_add' _ _ := Subtype.ext <| by
    ext ζ; simp [evalComplexConj_linearHoloPoly, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := Subtype.ext <| by
    ext ζ
    simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, ContinuousMap.smul_apply,
      smul_eq_mul, MvPolynomial.complexSphereEval_apply, evalComplexConj_linearHoloPoly,
      PiLp.smul_apply, Finset.mul_sum, mul_assoc]

private noncomputable def euclideanToBiharmonicOneZeroLinear (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗ[ℂ] MvPolynomial.biharmonicSphereSubmodule n 1 0 :=
  LinearEquiv.ofBijective (euclideanToBiharmonicOneZeroLM n)
    ⟨fun u v huv ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · ext r; exact Fin.elim0 r
      · have _ : NeZero n := ⟨hn⟩
        ext r
        let ζr : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := ⟨EuclideanSpace.single r 1, by simp⟩
        simpa [euclideanToBiharmonicOneZeroLM, ζr, evalComplexConj_linearHoloPoly,
          PiLp.single_apply] using congrArg (fun f : MvPolynomial.biharmonicSphereSubmodule n 1 0 ↦
            f.1 ζr) huv,
     fun ⟨_, hf⟩ ↦ by
      rcases MvPolynomial.mem_biharmonicSphereSubmodule_iff.mp hf with ⟨P, hP, rfl⟩
      obtain ⟨v, rfl⟩ := linearHoloPoly_surjective hP
      exact ⟨v, rfl⟩⟩

private noncomputable def euclideanToBiharmonicOneZero (n : ℕ) :
    EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] MvPolynomial.biharmonicSphereSubmodule n 1 0 :=
  { euclideanToBiharmonicOneZeroLinear n with
    norm_map' := fun v ↦ by
      change ‖MvPolynomial.complexSphereEval n (linearHoloPoly v)‖ = ‖v‖
      refine le_antisymm ?_ ?_
      · rw [ContinuousMap.norm_le _ (norm_nonneg v)]
        intro ζ
        rw [MvPolynomial.complexSphereEval_apply, evalComplexConj_linearHoloPoly]
        let cv := conjEuclideanEquiv n v
        rw [show (∑ r : Fin n, v r * ζ.1 r) = inner ℂ cv ζ.1 by
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          exact Finset.sum_congr rfl fun r _ ↦ by
            simp only [Pi.star_apply, cv, conjEuclideanEquiv_apply, star_star, mul_comm]]
        calc ‖inner ℂ cv ζ.1‖ ≤ ‖cv‖ * ‖ζ.1‖ := norm_inner_le_norm cv ζ.1
          _ = ‖v‖ := by rw [(conjEuclideanEquiv n).norm_map, norm_eq_of_mem_sphere ζ, mul_one]
      · by_cases hv : v = 0
        · rw [hv, norm_zero]; exact norm_nonneg _
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          let ζv : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
            ⟨((‖v‖ : ℂ)⁻¹) • conjEuclideanEquiv n v, by
              rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
                Real.norm_eq_abs, abs_of_pos hv_pos, (conjEuclideanEquiv n).norm_map,
                inv_mul_cancel₀ hv_pos.ne']⟩
          have heval : MvPolynomial.complexSphereEval n (linearHoloPoly v) ζv = (‖v‖ : ℂ) := by
            rw [MvPolynomial.complexSphereEval_apply, evalComplexConj_linearHoloPoly,
              show (∑ r : Fin n, v r * ζv.1 r) =
                ((‖v‖ : ℂ)⁻¹) * ∑ r : Fin n, ((‖v r‖ ^ 2 : ℝ) : ℂ) by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun r _ ↦ ?_
                change v r * (((‖v‖ : ℂ)⁻¹) * conjEuclideanEquiv n v r) =
                  ((‖v‖ : ℂ)⁻¹) * ((‖v r‖ ^ 2 : ℝ) : ℂ)
                rw [conjEuclideanEquiv_apply, ← mul_assoc, mul_comm (v r), mul_assoc,
                  Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq],
              show (∑ r : Fin n, ((‖v r‖ ^ 2 : ℝ) : ℂ)) = ((‖v‖ ^ 2 : ℝ) : ℂ) by
                norm_cast; exact (EuclideanSpace.norm_sq_eq v).symm,
              Complex.ofReal_pow, sq, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne')]
          have hle := (MvPolynomial.complexSphereEval n (linearHoloPoly v)).norm_coe_le_norm ζv
          rwa [heval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos] at hle }

/-- **Rutovitz's formula**: for every `n ≥ 1`, the absolute complex projection constant of the
`n`-dimensional complex Hilbert space `EuclideanSpace ℂ (Fin n)` equals
`(√π / 2) * n! / Γ(n + 1 / 2)`. -/
theorem projectionConstant_euclideanSpace_complex (n : ℕ) [NeZero n] :
    (NormedSpace.projectionConstant ℂ (EuclideanSpace ℂ (Fin n))).toReal =
      (Real.sqrt Real.pi / 2) * (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2) := by
  have hG32 : Real.Gamma (1 + (1 : ℝ) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (1 : ℝ) + (1 : ℝ) / 2 = 1 / 2 + 1 by ring,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
    ring
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (NeZero.pos n)) with hn1 | hn2
  · subst hn1
    have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin 1)) = 1 := by simp
    have hle : NormedSpace.projectionConstant ℂ (EuclideanSpace ℂ (Fin 1)) ≤ 1 := by
      simpa [hfin] using NormedSpace.projectionConstant_le_sqrt_finrank (𝕜 := ℂ)
        (EuclideanSpace ℂ (Fin 1))
    have heq : NormedSpace.projectionConstant ℂ (EuclideanSpace ℂ (Fin 1)) = 1 :=
      le_antisymm hle NormedSpace.one_le_projectionConstant
    rw [heq, ENNReal.toReal_one, Nat.factorial_one, Nat.cast_one, mul_one,
      show (1 : ℝ) + 1 / 2 = 1 + (1 : ℝ) / 2 by ring, hG32,
      div_self (div_pos (Real.sqrt_pos.mpr Real.pi_pos) zero_lt_two).ne']
  · have hn : 2 ≤ n := hn2
    rw [(euclideanToBiharmonicOneZero n).projectionConstant_eq,
      (projectionConstant_biharmonicSphere_zero_right hn 1).2,
      Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial, hG32,
      show ((1 + 1 : ℕ) : ℝ) = (1 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, one_mul,
      show (n : ℝ) + (1 : ℝ) / 2 = (n : ℝ) + 1 / 2 by ring]
    ring

private lemma sqrt_le_factorial_div_Gamma_add_half (n : ℕ) [NeZero n] :
    Real.sqrt n ≤ (n.factorial : ℝ) / Real.Gamma ((n : ℝ) + 1 / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hGn_pos := Real.Gamma_pos_of_pos hn_pos
  have hlogconv := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma hn_pos
    (by linarith : (0 : ℝ) < (n : ℝ) + 1) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) * (n : ℝ) + (1 / 2 : ℝ) * ((n : ℝ) + 1) = (n : ℝ) + 1 / 2 by ring,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hGn_pos.le,
    Real.Gamma_add_one hn_pos.ne'] at hlogconv
  have hsq : Real.Gamma ((n : ℝ) + 1 / 2) * Real.sqrt n ≤ (n.factorial : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hlogconv (Real.sqrt_nonneg n)
    rwa [show Real.sqrt (Real.Gamma (n : ℝ) * ((n : ℝ) * Real.Gamma (n : ℝ))) * Real.sqrt n =
        (n : ℝ) * Real.Gamma (n : ℝ) by
      rw [show Real.Gamma (n : ℝ) * ((n : ℝ) * Real.Gamma (n : ℝ)) =
          Real.Gamma (n : ℝ) ^ 2 * (n : ℝ) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hGn_pos.le, mul_assoc, Real.mul_self_sqrt hn_pos.le, mul_comm],
      ← Real.Gamma_add_one hn_pos.ne', Real.Gamma_nat_eq_factorial] at hmul
  rwa [le_div_iff₀ (Real.Gamma_pos_of_pos (by linarith)), mul_comm]

/-- Dimension lower bound for Rutovitz's constant: for every `n ≥ 1`,
`(√π / 2) * √n ≤ λ_ℂ(ℓ₂^n(ℂ))`. -/
theorem sqrt_pi_div_two_mul_sqrt_le_projectionConstant_euclideanSpace_complex
    (n : ℕ) [NeZero n] :
    (Real.sqrt Real.pi / 2) * Real.sqrt n ≤
      (NormedSpace.projectionConstant ℂ (EuclideanSpace ℂ (Fin n))).toReal := by
  rw [projectionConstant_euclideanSpace_complex n]
  have h1 := mul_le_mul_of_nonneg_left (sqrt_le_factorial_div_Gamma_add_half n)
    (div_nonneg (Real.sqrt_nonneg Real.pi) zero_le_two)
  rwa [← mul_div_assoc] at h1

private lemma sqrt_pi_div_two_mul_sqrt_le_projectionConstant_ulift_euclideanSpace.{u}
    (n : ℕ) [NeZero n] :
    (Real.sqrt Real.pi / 2) * Real.sqrt n ≤
      (NormedSpace.projectionConstant ℂ (ULift.{u} (EuclideanSpace ℂ (Fin n)))).toReal := by
  let S0 := MvPolynomial.biharmonicSphereSubmodule n 1 0
  let liftCK : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) ≃ₗᵢ[ℂ]
      C(ULift.{u} (sphere (0 : EuclideanSpace ℂ (Fin n)) 1), ℂ) :=
    { toFun := fun f ↦ f.comp ⟨ULift.down, continuous_uliftDown⟩
      invFun := fun g ↦ g.comp ⟨ULift.up, continuous_uliftUp⟩
      map_add' := fun _ _ ↦ by ext ⟨ζ⟩; rfl
      map_smul' := fun _ _ ↦ by ext ⟨ζ⟩; rfl
      left_inv := fun _ ↦ by ext ζ; rfl
      right_inv := fun _ ↦ by ext ⟨ζ⟩; rfl
      norm_map' := fun f ↦ le_antisymm
        ((ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun ⟨ζ⟩ ↦ f.norm_coe_le_norm ζ)
        ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ζ ↦
          (f.comp ⟨ULift.down, continuous_uliftDown⟩).norm_coe_le_norm (ULift.up ζ)) }
  let SU : Submodule ℂ C(ULift.{u} (sphere (0 : EuclideanSpace ℂ (Fin n)) 1), ℂ) :=
    S0.map liftCK.toLinearEquiv.toLinearMap
  have hrel_eq := S0.relativeProjectionConstant_map_linearIsometryEquiv liftCK
  have _ : FiniteDimensional ℂ SU := LinearEquiv.finiteDimensional
    (liftCK.toLinearEquiv.submoduleMap S0)
  let upE : ULift.{u} (EuclideanSpace ℂ (Fin n)) ≃ₗᵢ[ℂ] SU :=
    { toFun := fun v ↦
        let s := euclideanToBiharmonicOneZero n v.down
        ⟨liftCK s.1, ⟨s.1, s.2, rfl⟩⟩
      invFun := fun g ↦ ULift.up ((euclideanToBiharmonicOneZero n).symm
        ((liftCK.toLinearEquiv.submoduleMap S0).symm g))
      map_add' := fun u v ↦ Subtype.ext <| by
        change liftCK ((euclideanToBiharmonicOneZero n (u.down + v.down)).1) = _
        rw [map_add]; rfl
      map_smul' := fun c v ↦ Subtype.ext <| by
        change liftCK ((euclideanToBiharmonicOneZero n (c • v.down)).1) = _
        rw [map_smul]; rfl
      left_inv := fun v ↦ by
        ext r
        change ((euclideanToBiharmonicOneZero n).symm ⟨liftCK.symm (liftCK
          (euclideanToBiharmonicOneZero n v.down).1), _⟩) r = v.down r
        simp
      right_inv := fun ⟨_, f, _, rfl⟩ ↦ Subtype.ext <| by
        change liftCK ((euclideanToBiharmonicOneZero n
          ((euclideanToBiharmonicOneZero n).symm ⟨liftCK.symm (liftCK f), _⟩)).1) = liftCK f
        simp
      norm_map' := fun v ↦ (liftCK.norm_map _).trans
        ((euclideanToBiharmonicOneZero n).norm_map v.down) }
  have hpc_eq : NormedSpace.projectionConstant ℂ (ULift.{u} (EuclideanSpace ℂ (Fin n))) =
      NormedSpace.projectionConstant ℂ (EuclideanSpace ℂ (Fin n)) := by
    rw [upE.projectionConstant_eq,
      Submodule.projectionConstant_eq_relativeProjectionConstant_continuousMap SU, hrel_eq,
      ← Submodule.projectionConstant_eq_relativeProjectionConstant_continuousMap S0,
      (euclideanToBiharmonicOneZero n).projectionConstant_eq]
  rw [hpc_eq]
  exact sqrt_pi_div_two_mul_sqrt_le_projectionConstant_euclideanSpace_complex n

end RutovitzFormula

/-! ### Section 2: General Ryll–Wojtaszczyk `L²` lower bound and abstract `L¹` non-compactness -/

section InclusionL1

variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Canonical continuous linear inclusion `X →L[ℂ] Lp ℂ 1 μ` of a subspace `X ⊆ C(K, ℂ)` into
`L¹(μ)`. -/
noncomputable def inclusionL1 (μ : Measure K) [IsFiniteMeasure μ]
    (X : Submodule ℂ C(K, ℂ)) : X →L[ℂ] Lp ℂ 1 μ :=
  (ContinuousMap.toLp 1 μ ℂ).comp X.subtypeL

/-- Defining formula for `inclusionL1` as composition with `X.subtypeL`. -/
theorem inclusionL1_def (μ : Measure K) [IsFiniteMeasure μ]
    (X : Submodule ℂ C(K, ℂ)) :
    inclusionL1 μ X = (ContinuousMap.toLp 1 μ ℂ).comp X.subtypeL := by rfl

@[simp, grind =]
theorem inclusionL1_apply (μ : Measure K) [IsFiniteMeasure μ]
    (X : Submodule ℂ C(K, ℂ)) (f : X) :
    inclusionL1 μ X f = ContinuousMap.toLp 1 μ ℂ f.1 := by rfl

private lemma norm_toLp_one_eq_integral (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℂ)) :
    ‖ContinuousMap.toLp 1 μ ℂ f‖ = ∫ x, ‖f x‖ ∂μ := by
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp (p := 1) (𝕜 := ℂ) μ] with x hx
  rw [hx]

private lemma norm_sq_toLp_two (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℂ)) :
    ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hinner := ContinuousMap.inner_toLp (μ := μ) (𝕜 := ℂ) f f
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hinner
  have hpt : (fun x : K ↦ f x * conj (f x)) = fun x : K ↦ ((‖f x‖ ^ 2 : ℝ) : ℂ) :=
    funext fun x ↦ by rw [Complex.mul_conj', Complex.ofReal_pow]
  rw [hpt, integral_complex_ofReal] at hinner
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hinner)

private lemma norm_toLp_two_eq_sqrt (μ : Measure K) [IsFiniteMeasure μ] (f : C(K, ℂ)) :
    ‖ContinuousMap.toLp 2 μ ℂ f‖ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← norm_sq_toLp_two μ f, Real.sqrt_sq (norm_nonneg _)]

end InclusionL1

section RyllWojtaszczyk

universe u v

variable {K : Type u} {G : Type v}
  [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [MulAction G K] [ContinuousSMul G K]
  {μ : Measure K} [IsProbabilityMeasure μ]
  {m : Measure G} [IsProbabilityMeasure m] [m.IsMulLeftInvariant]

private lemma sup_norm_le_sqrt_finrank_mul_toLp_two (hR : IsRudinTriple μ m)
    (S : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ S] (hS_inv : S.IsSmulInvariant G)
    (f : S) :
    ‖f.1‖ ≤ Real.sqrt (Module.finrank ℂ S) * ‖ContinuousMap.toLp 2 μ ℂ f.1‖ := by
  rw [ContinuousMap.norm_le _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
  intro x
  have hrepr : f.1 x =
      inner ℂ (ContinuousMap.toLp 2 μ ℂ (hR.reproducingKernelSection S x))
        (ContinuousMap.toLp 2 μ ℂ f.1) := by
    have h1 := hR.orthoProjLp_apply_eq_inner S (ContinuousMap.toLp 2 μ ℂ f.1) x
    rwa [← hR.orthoProjCLM_eq_orthoProjLp, hR.orthoProjCLM_apply_mem S f] at h1
  have hker_norm : ‖ContinuousMap.toLp 2 μ ℂ (hR.reproducingKernelSection S x)‖ =
      Real.sqrt (Module.finrank ℂ S) := by
    rw [norm_toLp_two_eq_sqrt μ]
    simpa only [hR.reproducingKernelSection_apply] using
      hR.sqrt_integral_norm_sq_reproducingKernel S hS_inv x
  rw [hrepr]
  calc ‖inner ℂ (ContinuousMap.toLp 2 μ ℂ (hR.reproducingKernelSection S x))
          (ContinuousMap.toLp 2 μ ℂ f.1)‖
      ≤ ‖ContinuousMap.toLp 2 μ ℂ (hR.reproducingKernelSection S x)‖ *
          ‖ContinuousMap.toLp 2 μ ℂ f.1‖ := norm_inner_le_norm _ _
    _ = Real.sqrt (Module.finrank ℂ S) * ‖ContinuousMap.toLp 2 μ ℂ f.1‖ := by rw [hker_norm]

/-- Reproducing-kernel `L²`-to-`L^∞` norm bound on Rudin triples: for every finite-dimensional
`G`-invariant subspace `S ⊆ C(K, ℂ)` and `f ∈ S`,
`‖f‖ ≤ √(dim_ℂ S) * √(∫ x, ‖f x‖ ^ 2 ∂μ)`. -/
theorem norm_le_sqrt_finrank_mul_l2_of_mem (hR : IsRudinTriple μ m)
    {S : Submodule ℂ C(K, ℂ)} [FiniteDimensional ℂ S] (hS : S.IsSmulInvariant G)
    {f : C(K, ℂ)} (hf : f ∈ S) :
    ‖f‖ ≤ Real.sqrt (Module.finrank ℂ S) * Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← norm_toLp_two_eq_sqrt μ f]
  exact sup_norm_le_sqrt_finrank_mul_toLp_two hR S hS ⟨f, hf⟩

/-- **General Ryll–Wojtaszczyk theorem on Rudin triples.** For every nontrivial finite-dimensional
`G`-invariant subspace `S ⊆ C(K, ℂ)`, there exists `f ∈ S` with uniform norm `‖f‖ = 1` and `L²(μ)`
norm at least `(√π / 2) / λ_ℂ(S)`. -/
theorem exists_norm_one_l2_ge (hR : IsRudinTriple μ m)
    (S : Submodule ℂ C(K, ℂ)) [FiniteDimensional ℂ S] [Nontrivial S]
    (hS : S.IsSmulInvariant G) :
    ∃ f ∈ S, ‖f‖ = 1 ∧
      (Real.sqrt Real.pi / 2) / (NormedSpace.projectionConstant ℂ S).toReal ≤
        Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have _ : μ.IsOpenPosMeasure := hR.isOpenPosMeasure
  let d : ℕ := Module.finrank ℂ S
  have hd_pos : 0 < d := Module.finrank_pos
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  let S₂ : Submodule ℂ (Lp ℂ 2 μ) := S.map (ContinuousMap.toLp 2 μ ℂ).toLinearMap
  let e_lin : S ≃ₗ[ℂ] S₂ := Submodule.equivMapOfInjective (ContinuousMap.toLp 2 μ ℂ).toLinearMap
    (ContinuousMap.toLp_injective μ) S
  have _ : FiniteDimensional ℂ S₂ := e_lin.finiteDimensional
  have _ : CompleteSpace S := FiniteDimensional.completeSpace ℂ S
  have _ : CompleteSpace S₂ := FiniteDimensional.completeSpace ℂ S₂
  let id_to_S₂ : S →L[ℂ] S₂ := LinearMap.mkContinuous e_lin.toLinearMap 1 fun f ↦ by
    rw [one_mul]; change ‖ContinuousMap.toLp 2 μ ℂ f.1‖ ≤ ‖f.1‖
    rw [norm_toLp_two_eq_sqrt μ, ← Real.sqrt_sq (norm_nonneg f.1)]
    refine Real.sqrt_le_sqrt ?_
    calc ∫ x, ‖f.1 x‖ ^ 2 ∂μ
        ≤ ∫ _ : K, ‖f.1‖ ^ 2 ∂μ := integral_mono
          (((continuous_norm.comp f.1.continuous).pow 2).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          (integrable_const _) fun x ↦ sq_le_sq'
            (by linarith [norm_nonneg (f.1 x), f.1.norm_coe_le_norm x])
            (f.1.norm_coe_le_norm x)
      _ = ‖f.1‖ ^ 2 := by rw [integral_const]; simp
  let id_from_S₂ : S₂ →L[ℂ] S := LinearMap.mkContinuous e_lin.symm.toLinearMap (Real.sqrt d)
    fun g ↦ by
      set f : S := e_lin.symm g
      change ‖f.1‖ ≤ Real.sqrt d * ‖(g : Lp ℂ 2 μ)‖
      rw [(congrArg Subtype.val (e_lin.apply_symm_apply g)).symm]
      exact sup_norm_le_sqrt_finrank_mul_toLp_two hR S hS f
  let T : S ≃L[ℂ] S₂ :=
    ContinuousLinearEquiv.equivOfInverse id_to_S₂ id_from_S₂ e_lin.left_inv e_lin.right_inv
  have hnorm_inv : ‖(T.symm : S₂ →L[ℂ] S)‖ ≤ Real.sqrt d := by
    change ‖id_from_S₂‖ ≤ Real.sqrt d
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg d) _
  let ulift_hilb : EuclideanSpace ℂ (Fin d) ≃ₗᵢ[ℂ] ULift.{u} (EuclideanSpace ℂ (Fin d)) :=
    { toFun := ULift.up
      invFun := ULift.down
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      norm_map' := fun _ ↦ rfl }
  let iso_hilb : S₂ ≃ₗᵢ[ℂ] ULift.{u} (EuclideanSpace ℂ (Fin d)) :=
    ((stdOrthonormalBasis ℂ S₂).reindex (finCongr e_lin.symm.finrank_eq)).repr.trans ulift_hilb
  have hruto : (Real.sqrt Real.pi / 2) * Real.sqrt d ≤
      (NormedSpace.projectionConstant ℂ S₂).toReal := by
    rw [iso_hilb.projectionConstant_eq]
    exact sqrt_pi_div_two_mul_sqrt_le_projectionConstant_ulift_euclideanSpace d
  have hpc_S_lt_top := NormedSpace.projectionConstant_lt_top_of_finiteDimensional (𝕜 := ℂ) S
  have hpc_S_pos : 0 < (NormedSpace.projectionConstant ℂ S).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le NormedSpace.one_le_projectionConstant).ne'
      hpc_S_lt_top.ne
  have hstab_real : (NormedSpace.projectionConstant ℂ S₂).toReal ≤
      ‖(T : S →L[ℂ] S₂)‖ * ‖(T.symm : S₂ →L[ℂ] S)‖ *
        (NormedSpace.projectionConstant ℂ S).toReal := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top) hpc_S_lt_top.ne)
      T.projectionConstant_le
    rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ofReal_norm, ← ofReal_norm,
      ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_ofReal (norm_nonneg _)] at htr
  have hop_lower : (Real.sqrt Real.pi / 2) / (NormedSpace.projectionConstant ℂ S).toReal ≤
      ‖(T : S →L[ℂ] S₂)‖ := by
    rw [div_le_iff₀ hpc_S_pos]
    refine le_of_mul_le_mul_right ?_ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd_pos))
    calc (Real.sqrt Real.pi / 2) * Real.sqrt d
        ≤ (NormedSpace.projectionConstant ℂ S₂).toReal := hruto
      _ ≤ ‖(T : S →L[ℂ] S₂)‖ * ‖(T.symm : S₂ →L[ℂ] S)‖ *
            (NormedSpace.projectionConstant ℂ S).toReal := hstab_real
      _ ≤ ‖(T : S →L[ℂ] S₂)‖ * Real.sqrt d *
            (NormedSpace.projectionConstant ℂ S).toReal := by gcongr
      _ = (‖(T : S →L[ℂ] S₂)‖ * (NormedSpace.projectionConstant ℂ S).toReal) *
            Real.sqrt d := by ring
  have _ : ProperSpace S := FiniteDimensional.proper_rclike ℂ S
  obtain ⟨u₀, hu₀_mem, hu₀_max⟩ :=
    (isCompact_sphere (0 : S) 1).exists_isMaxOn (NormedSpace.sphere_nonempty.mpr zero_le_one)
      (continuous_norm.comp (T : S →L[ℂ] S₂).continuous).continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := norm_eq_of_mem_sphere ⟨u₀, hu₀_mem⟩
  have hTu₀_eq : ‖(T : S →L[ℂ] S₂) u₀‖ = ‖(T : S →L[ℂ] S₂)‖ := by
    refine le_antisymm ((T : S →L[ℂ] S₂).unit_le_opNorm u₀ hu₀_norm.le) <|
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let w : S := ((‖v‖ : ℂ)⁻¹) • v
      have hle : ‖(T : S →L[ℂ] S₂) w‖ ≤ ‖(T : S →L[ℂ] S₂) u₀‖ := hu₀_max <| by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
      rwa [show ‖(T : S →L[ℂ] S₂) w‖ = ‖v‖⁻¹ * ‖(T : S →L[ℂ] S₂) v‖ by
        dsimp only [w]
        rw [map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv_pos],
        inv_mul_le_iff₀ hv_pos, mul_comm] at hle
  refine ⟨u₀.1, u₀.2, hu₀_norm, ?_⟩
  rwa [← norm_toLp_two_eq_sqrt μ u₀.1, show ‖ContinuousMap.toLp 2 μ ℂ u₀.1‖ =
    ‖(T : S →L[ℂ] S₂) u₀‖ from rfl, hTu₀_eq]

/-- **Ryll–Wojtaszczyk `L¹` non-compactness theorem on Rudin triples.** Let `X ⊆ C(K, ℂ)` be a
subspace containing a sequence `(S k)` of nontrivial finite-dimensional `G`-invariant subspaces that
are pairwise orthogonal in `L²(μ)` and have uniformly bounded projection constants
`∃ γ, ∀ k, (λ_ℂ(S k)).toReal ≤ γ`. Then the canonical inclusion `X →L[ℂ] Lp ℂ 1 μ` is not a compact
operator. -/
theorem not_isCompactOperator_inclusion_L1 (hR : IsRudinTriple μ m)
    (X : Submodule ℂ C(K, ℂ))
    (S : ℕ → Submodule ℂ C(K, ℂ))
    [∀ k, FiniteDimensional ℂ (S k)] [∀ k, Nontrivial (S k)]
    (hS_inv : ∀ k, (S k).IsSmulInvariant G)
    (hS_le : ∀ k, S k ≤ X)
    (hS_orth : ∀ j k, j ≠ k → ∀ f ∈ S j, ∀ g ∈ S k, ∫ x, star (f x) * g x ∂μ = 0)
    (hS_bdd : ∃ γ : ℝ, ∀ k, (NormedSpace.projectionConstant ℂ (S k)).toReal ≤ γ) :
    ¬ IsCompactOperator (inclusionL1 μ X) := by
  intro hcomp
  obtain ⟨γ₀, hγ₀⟩ := hS_bdd
  set γ : ℝ := max γ₀ 1
  have hc_pos : 0 < (Real.sqrt Real.pi / 2) / γ :=
    div_pos (div_pos (Real.sqrt_pos.mpr Real.pi_pos) zero_lt_two)
      (lt_of_lt_of_le zero_lt_one (le_max_right γ₀ 1))
  set c : ℝ := (Real.sqrt Real.pi / 2) / γ
  choose f hf_mem hf_norm hf_l2 using fun k ↦ exists_norm_one_l2_ge hR (S k) (hS_inv k)
  have hf_l2_c : ∀ k, c ≤ ‖ContinuousMap.toLp 2 μ ℂ (f k)‖ := fun k ↦ by
    have hpc_pos : 0 < (NormedSpace.projectionConstant ℂ (S k)).toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le NormedSpace.one_le_projectionConstant).ne'
        (NormedSpace.projectionConstant_lt_top_of_finiteDimensional (S k)).ne
    rw [norm_toLp_two_eq_sqrt μ]
    exact (div_le_div_of_nonneg_left (div_nonneg (Real.sqrt_nonneg _) zero_le_two) hpc_pos
      ((hγ₀ k).trans (le_max_left γ₀ 1))).trans (hf_l2 k)
  have hdist_l2_sq : ∀ j k, j ≠ k →
      2 * c ^ 2 ≤ ‖ContinuousMap.toLp 2 μ ℂ (f j - f k)‖ ^ 2 := fun j k hjk ↦ by
    have horth : inner ℂ (ContinuousMap.toLp 2 μ ℂ (f j)) (ContinuousMap.toLp 2 μ ℂ (f k)) = 0 := by
      rw [ContinuousMap.inner_toLp]
      simpa only [RCLike.star_def, mul_comm] using hS_orth j k hjk (f j) (hf_mem j) (f k) (hf_mem k)
    rw [map_sub]
    have hpyth := norm_sub_sq (𝕜 := ℂ)
      (ContinuousMap.toLp 2 μ ℂ (f j)) (ContinuousMap.toLp 2 μ ℂ (f k))
    rw [horth, map_zero, mul_zero, sub_zero] at hpyth
    linarith [hpyth, sq_le_sq' (by linarith [hf_l2_c j]) (hf_l2_c j),
      sq_le_sq' (by linarith [hf_l2_c k]) (hf_l2_c k)]
  have hl2_sq_le_sup_mul_l1 : ∀ g : C(K, ℂ),
      ‖ContinuousMap.toLp 2 μ ℂ g‖ ^ 2 ≤ ‖g‖ * ‖ContinuousMap.toLp 1 μ ℂ g‖ := fun g ↦ by
    rw [norm_sq_toLp_two μ g, norm_toLp_one_eq_integral μ g, ← integral_const_mul]
    exact integral_mono
      (((continuous_norm.comp g.continuous).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((continuous_const.mul (continuous_norm.comp g.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      fun x ↦ by
        rw [sq]
        exact mul_le_mul_of_nonneg_right (g.norm_coe_le_norm x) (norm_nonneg _)
  have hdist_l1 : ∀ j k, j ≠ k →
      c ^ 2 ≤ ‖ContinuousMap.toLp 1 μ ℂ (f j) - ContinuousMap.toLp 1 μ ℂ (f k)‖ :=
    fun j k hjk ↦ by
      rw [← map_sub]
      have hsup : ‖f j - f k‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [hf_norm j, hf_norm k]; norm_num)
      have h1 := hl2_sq_le_sup_mul_l1 (f j - f k)
      have h2 :=
        mul_le_mul_of_nonneg_right hsup (norm_nonneg (ContinuousMap.toLp 1 μ ℂ (f j - f k)))
      linarith [hdist_l2_sq j k hjk]
  let xSeq : ℕ → X := fun k ↦ ⟨f k, hS_le k (hf_mem k)⟩
  have hx_ball : ∀ k, inclusionL1 μ X (xSeq k) ∈
      closure (inclusionL1 μ X '' Metric.closedBall 0 1) := fun k ↦
    subset_closure ⟨xSeq k, mem_closedBall_zero_iff.mpr (by simp [xSeq, hf_norm k]), rfl⟩
  obtain ⟨_, _, φ, hφ_mono, hφ_lim⟩ :=
    (hcomp.isCompact_closure_image_closedBall 1).tendsto_subseq hx_ball
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hφ_lim.cauchySeq (c ^ 2) (sq_pos_of_pos hc_pos)
  have hlt := hN N le_rfl (N + 1) (Nat.le_succ N)
  dsimp only [Function.comp_apply] at hlt
  rw [dist_eq_norm, inclusionL1_apply, inclusionL1_apply] at hlt
  linarith [hdist_l1 (φ N) (φ (N + 1)) (hφ_mono (Nat.lt_succ_self N)).ne]

end RyllWojtaszczyk

/-! ### Section 3: Infinite-index biharmonic spans `ℋ_{J, q}` and `ℋ_{p, J}` on the sphere -/

section BiharmonicClosures

/-- Closed uniform-norm linear span `ℋ_{J, q}` in `C(S^{2n-1}, ℂ)` of the `(p, q)`-bihomogeneous
spherical harmonic subspaces over `p ∈ J` for a fixed anti-holomorphic degree `q`. -/
noncomputable def biharmonicSphereLeftClosure (n : ℕ) (J : Set ℕ) (q : ℕ) :
    Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
  (⨆ p ∈ J, MvPolynomial.biharmonicSphereSubmodule n p q).topologicalClosure

/-- Defining formula for `biharmonicSphereLeftClosure`. -/
theorem biharmonicSphereLeftClosure_def (n : ℕ) (J : Set ℕ) (q : ℕ) :
    biharmonicSphereLeftClosure n J q =
      (⨆ p ∈ J, MvPolynomial.biharmonicSphereSubmodule n p q).topologicalClosure := by rfl

/-- `biharmonicSphereLeftClosure n J q` is a closed subspace of `C(S^{2n-1}, ℂ)`. -/
theorem isClosed_biharmonicSphereLeftClosure (n : ℕ) (J : Set ℕ) (q : ℕ) :
    IsClosed (biharmonicSphereLeftClosure n J q :
      Set C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :=
  Submodule.isClosed_topologicalClosure _

/-- Every harmonic component `ℋ_{p, q}(S^{2n-1})` with `p ∈ J` is contained in
`biharmonicSphereLeftClosure n J q`. -/
theorem biharmonicSphereSubmodule_le_biharmonicSphereLeftClosure {n : ℕ} {J : Set ℕ} {p : ℕ}
    (hp : p ∈ J) (q : ℕ) :
    MvPolynomial.biharmonicSphereSubmodule n p q ≤ biharmonicSphereLeftClosure n J q :=
  (le_biSup (fun r ↦ MvPolynomial.biharmonicSphereSubmodule n r q) hp).trans
    (Submodule.le_topologicalClosure _)

/-- Closed uniform-norm linear span `ℋ_{p, J}` in `C(S^{2n-1}, ℂ)` of the `(p, q)`-bihomogeneous
spherical harmonic subspaces over `q ∈ J` for a fixed holomorphic degree `p`. -/
noncomputable def biharmonicSphereRightClosure (n : ℕ) (p : ℕ) (J : Set ℕ) :
    Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
  (⨆ q ∈ J, MvPolynomial.biharmonicSphereSubmodule n p q).topologicalClosure

/-- Defining formula for `biharmonicSphereRightClosure`. -/
theorem biharmonicSphereRightClosure_def (n : ℕ) (p : ℕ) (J : Set ℕ) :
    biharmonicSphereRightClosure n p J =
      (⨆ q ∈ J, MvPolynomial.biharmonicSphereSubmodule n p q).topologicalClosure := by rfl

/-- `biharmonicSphereRightClosure n p J` is a closed subspace of `C(S^{2n-1}, ℂ)`. -/
theorem isClosed_biharmonicSphereRightClosure (n : ℕ) (p : ℕ) (J : Set ℕ) :
    IsClosed (biharmonicSphereRightClosure n p J :
      Set C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)) :=
  Submodule.isClosed_topologicalClosure _

/-- Every harmonic component `ℋ_{p, q}(S^{2n-1})` with `q ∈ J` is contained in
`biharmonicSphereRightClosure n p J`. -/
theorem biharmonicSphereSubmodule_le_biharmonicSphereRightClosure {n : ℕ} (p : ℕ) {J : Set ℕ}
    {q : ℕ} (hq : q ∈ J) :
    MvPolynomial.biharmonicSphereSubmodule n p q ≤ biharmonicSphereRightClosure n p J :=
  (le_biSup (fun s ↦ MvPolynomial.biharmonicSphereSubmodule n p s) hq).trans
    (Submodule.le_topologicalClosure _)

private lemma exists_strictMono_mem_of_infinite {J : Set ℕ} (hJ : J.Infinite) :
    ∃ seq : ℕ → ℕ, StrictMono seq ∧ ∀ k, seq k ∈ J := by
  have hstep : ∀ m : ℕ, ∃ p ∈ J, m < p := fun m ↦ by
    obtain ⟨p, hpJ, hpm⟩ := (hJ.sdiff (Set.finite_Iic m)).nonempty
    exact ⟨p, hpJ, not_le.mp (Set.mem_Iic.not.mp hpm)⟩
  let seq : ℕ → ℕ := Nat.rec hJ.nonempty.some fun _ prev ↦ Classical.choose (hstep prev)
  refine ⟨seq, strictMono_nat_of_lt_succ fun k ↦ (Classical.choose_spec (hstep (seq k))).2,
    fun k ↦ ?_⟩
  cases k with
  | zero => exact hJ.nonempty.some_mem
  | succ k => exact (Classical.choose_spec (hstep (seq k))).1

private lemma nontrivial_biharmonicSphereSubmodule {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    Nontrivial (MvPolynomial.biharmonicSphereSubmodule n p q) := by
  have hpos_real :
      (0 : ℝ) < (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) := by
    rw [finrank_biharmonicSphere_eq_factorial hn p q]
    have hnum : 0 < n + p + q - 1 := by omega
    positivity
  have hpos : 0 < Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) :=
    Nat.cast_pos.mp hpos_real
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  exact hpos.ne' Module.finrank_zero_of_subsingleton

/-- Classical Ryll–Wojtaszczyk specialization (`q = 0`) on the complex unit sphere (`n ≥ 2`): for
every degree `k : ℕ`, there exists a holomorphic `k`-homogeneous polynomial `f ∈ 𝔓_{k, 0}(S^{2n-1})`
with `‖f‖ = 1` and `√π / 2 ^ n ≤ √(∫ ζ, ‖f ζ‖ ^ 2 ∂σ_n)`. -/
theorem exists_bihomogeneousSphere_zero_right_norm_one_l2_ge {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ∃ f ∈ MvPolynomial.bihomogeneousSphereSubmodule n k 0,
      ‖f‖ = 1 ∧
        Real.sqrt Real.pi / (2 : ℝ) ^ n ≤
          Real.sqrt (∫ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ‖f ζ‖ ^ 2
            ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  have _ : NeZero n := ⟨by omega⟩
  let S := MvPolynomial.biharmonicSphereSubmodule n k 0
  have _ : Nontrivial S := nontrivial_biharmonicSphereSubmodule hn k 0
  obtain ⟨f, hf_mem, hf_norm, hf_l2⟩ :=
    exists_norm_one_l2_ge (isRudinTriple_complexSphere n) S
      (biharmonicSphereSubmodule_isSmulInvariant n k 0)
  have hpc_pos : 0 < (NormedSpace.projectionConstant ℂ S).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le NormedSpace.one_le_projectionConstant).ne'
      (NormedSpace.projectionConstant_lt_top_of_finiteDimensional S).ne
  have hpc_le : (NormedSpace.projectionConstant ℂ S).toReal ≤ (2 : ℝ) ^ (n - 1) := by
    rw [← projectionConstant_bihomogeneousSphere_zero_right_eq_biharmonic]
    exact projectionConstant_bihomogeneousSphere_zero_right_le_two_pow hn k
  refine ⟨f, (bihomogeneousSphereSubmodule_zero_right n k).symm ▸ hf_mem, hf_norm, ?_⟩
  refine (le_trans ?_ (div_le_div_of_nonneg_left (div_nonneg (Real.sqrt_nonneg _) zero_le_two)
    hpc_pos hpc_le)).trans hf_l2
  rw [div_div, show (2 : ℝ) * (2 : ℝ) ^ (n - 1) = (2 : ℝ) ^ n by
    rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]]

/-- **Non-compactness of `L¹(S^{2n-1}, σ_n)` inclusions above `ℋ_{J, q}`**: for `n ≥ 2`, an
infinite degree set `J ⊆ ℕ`, and fixed degree `q : ℕ`, any subspace `X ⊆ C(S^{2n-1}, ℂ)` containing
`biharmonicSphereLeftClosure n J q` has non-compact canonical inclusion into `L¹(S^{2n-1}, σ_n)`. -/
theorem not_isCompactOperator_inclusion_L1_of_biharmonicSphereLeftClosure {n : ℕ} (hn : 2 ≤ n)
    {J : Set ℕ} (hJ : J.Infinite) (q : ℕ)
    {X : Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hX : biharmonicSphereLeftClosure n J q ≤ X) :
    ¬ IsCompactOperator
      (inclusionL1 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) X) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨pSeq, hp_mono, hp_mem⟩ := exists_strictMono_mem_of_infinite hJ
  let S : ℕ → Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
    fun k ↦ MvPolynomial.biharmonicSphereSubmodule n (pSeq k) q
  have _ : ∀ k, Nontrivial (S k) := fun k ↦ nontrivial_biharmonicSphereSubmodule hn (pSeq k) q
  obtain ⟨γ, hγ⟩ := exists_projectionConstant_biharmonicSphere_le hn q
  exact not_isCompactOperator_inclusion_L1 (isRudinTriple_complexSphere n) X S
    (fun k ↦ biharmonicSphereSubmodule_isSmulInvariant n (pSeq k) q)
    (fun k ↦ (biharmonicSphereSubmodule_le_biharmonicSphereLeftClosure (hp_mem k) q).trans hX)
    (fun j k hjk _ hf _ hg ↦ biharmonicSphereSubmodule_orthogonal
      (fun h ↦ hjk (hp_mono.injective (congrArg Prod.fst h))) hf hg)
    ⟨γ, fun k ↦ hγ (pSeq k)⟩

/-- For `n ≥ 2`, an infinite degree set `J ⊆ ℕ`, and fixed degree `q : ℕ`, the closed biharmonic
subspace `biharmonicSphereLeftClosure n J q` (`ℋ_{J, q}`) is not compactly included in
`L¹(S^{2n-1}, σ_n)`. -/
theorem not_isCompactOperator_inclusion_L1_biharmonicSphereLeftClosure {n : ℕ} (hn : 2 ≤ n)
    {J : Set ℕ} (hJ : J.Infinite) (q : ℕ) :
    ¬ IsCompactOperator
      (inclusionL1 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
        (biharmonicSphereLeftClosure n J q)) :=
  not_isCompactOperator_inclusion_L1_of_biharmonicSphereLeftClosure hn hJ q le_rfl

/-- **Non-compactness of `L¹(S^{2n-1}, σ_n)` inclusions above `ℋ_{p, J}`**: for `n ≥ 2`, fixed
degree `p : ℕ`, and an infinite degree set `J ⊆ ℕ`, any subspace `X ⊆ C(S^{2n-1}, ℂ)` containing
`biharmonicSphereRightClosure n p J` has non-compact canonical inclusion into
`L¹(S^{2n-1}, σ_n)`. -/
theorem not_isCompactOperator_inclusion_L1_of_biharmonicSphereRightClosure {n : ℕ} (hn : 2 ≤ n)
    (p : ℕ) {J : Set ℕ} (hJ : J.Infinite)
    {X : Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    (hX : biharmonicSphereRightClosure n p J ≤ X) :
    ¬ IsCompactOperator
      (inclusionL1 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) X) := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨qSeq, hq_mono, hq_mem⟩ := exists_strictMono_mem_of_infinite hJ
  let S : ℕ → Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) :=
    fun k ↦ MvPolynomial.biharmonicSphereSubmodule n p (qSeq k)
  have _ : ∀ k, Nontrivial (S k) := fun k ↦ nontrivial_biharmonicSphereSubmodule hn p (qSeq k)
  obtain ⟨γ, hγ⟩ := exists_projectionConstant_biharmonicSphere_le_right hn p
  exact not_isCompactOperator_inclusion_L1 (isRudinTriple_complexSphere n) X S
    (fun k ↦ biharmonicSphereSubmodule_isSmulInvariant n p (qSeq k))
    (fun k ↦ (biharmonicSphereSubmodule_le_biharmonicSphereRightClosure p (hq_mem k)).trans hX)
    (fun j k hjk _ hf _ hg ↦ biharmonicSphereSubmodule_orthogonal
      (fun h ↦ hjk (hq_mono.injective (congrArg Prod.snd h))) hf hg)
    ⟨γ, fun k ↦ hγ (qSeq k)⟩

/-- For `n ≥ 2`, fixed degree `p : ℕ`, and an infinite degree set `J ⊆ ℕ`, the closed biharmonic
subspace `biharmonicSphereRightClosure n p J` (`ℋ_{p, J}`) is not compactly included in
`L¹(S^{2n-1}, σ_n)`. -/
theorem not_isCompactOperator_inclusion_L1_biharmonicSphereRightClosure {n : ℕ} (hn : 2 ≤ n)
    (p : ℕ) {J : Set ℕ} (hJ : J.Infinite) :
    ¬ IsCompactOperator
      (inclusionL1 (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)))
        (biharmonicSphereRightClosure n p J)) :=
  not_isCompactOperator_inclusion_L1_of_biharmonicSphereRightClosure hn p hJ le_rfl

end BiharmonicClosures

end Papers.arxiv_2411_12579
