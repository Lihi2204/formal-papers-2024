module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuzana Masáková, Edita Pelantová,
   "Periodicity and pure periodicity in alternate base systems", arXiv:2402.01367v1,
   https://arxiv.org/abs/2402.01367v1, DOI: https://doi.org/10.1007/s40993-024-00542-5. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2402_01367.AlgebraicUnits

import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Quadratic Pisot Unit Family and Natural-Extension Domain $\Omega_m$

This module formalizes the quadratic Pisot units $\delta_m > 1$ with minimal polynomial
$X^2 - (m + 1) X - 1$, their involutive Galois conjugation $\delta_m \mapsto -\delta_m^{-1}$,
the natural-extension domain $\Omega_m \subseteq \mathbb{Q}(\delta_m)$ in Rényi base
$\delta_m$, and vanishing of the final period digit (`\eqref{eq:r}`) in Section 6
(`\label{sec:example}`) of `main.tex` (`arXiv:2402.01367`).

## Main declarations

* `Papers.«arxiv-2402.01367».quadPisotPoly`, `Papers.«arxiv-2402.01367».quadPisotDelta`,
  `Papers.«arxiv-2402.01367».isPisot_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».isPisotUnit_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».quadPisotConjAut`
* `Papers.«arxiv-2402.01367».InQuadOmega`, `Papers.«arxiv-2402.01367».quadGreedyStep`,
  `Papers.«arxiv-2402.01367».inQuadOmega_algebraMap_rat`,
  `Papers.«arxiv-2402.01367».InQuadOmega.quadGreedyStep`,
  `Papers.«arxiv-2402.01367».quadGreedyStep_injective_of_inQuadOmega`,
  `Papers.«arxiv-2402.01367».inQuadOmega_of_periodic_quadGreedyStep`,
  `Papers.«arxiv-2402.01367».eq_zero_of_inQuadOmega_of_mem_adjoin_int`
* `Papers.«arxiv-2402.01367».last_digit_eq_zero_of_mul_pow_sub_one`

## Source correspondence

- `main.tex` (`arXiv:2402.01367`), Section 6 (`\label{sec:example}`)
  and Proposition 14 (`\label{pro:gama1}`):
  `Papers.«arxiv-2402.01367».quadPisotPoly`, `Papers.«arxiv-2402.01367».quadPisotDelta`,
  `Papers.«arxiv-2402.01367».minpoly_int_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».minpoly_rat_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».isPisot_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».isPisotUnit_quadPisotDelta`,
  `Papers.«arxiv-2402.01367».quadPisotConjAut`,
  `Papers.«arxiv-2402.01367».InQuadOmega`, `Papers.«arxiv-2402.01367».quadGreedyStep`,
  `Papers.«arxiv-2402.01367».inQuadOmega_of_periodic_quadGreedyStep`,
  `Papers.«arxiv-2402.01367».eq_zero_of_inQuadOmega_of_mem_adjoin_int`.
- `main.tex` (`arXiv:2402.01367`), Equation (`\eqref{eq:r}`):
  `Papers.«arxiv-2402.01367».last_digit_eq_zero_of_mul_pow_sub_one`.
-/

public section

namespace Papers.arxiv_2402_01367

open Polynomial
open scoped IntermediateField

/-! ### 1. Quadratic Pisot Unit Family `quadPisotDelta` and Galois Conjugation -/

/-- The integer polynomial `X ^ 2 - (m + 1) * X - 1` defining `quadPisotDelta m`. -/
@[expose] noncomputable def quadPisotPoly (m : ℕ) : ℤ[X] := X ^ 2 - C ((m : ℤ) + 1) * X - 1
/-- Definitional expansion of `quadPisotPoly`. -/
theorem quadPisotPoly_def (m : ℕ) : quadPisotPoly m = X ^ 2 - C ((m : ℤ) + 1) * X - 1 := rfl
/-- For every `m : ℕ`, `quadPisotPoly m` is monic. -/
theorem monic_quadPisotPoly (m : ℕ) : (quadPisotPoly m).Monic := by
  rw [quadPisotPoly_def]; monicity!
/-- For every `m : ℕ`, `quadPisotPoly m` has natural degree `2`. -/
@[simp, grind =] theorem natDegree_quadPisotPoly (m : ℕ) : (quadPisotPoly m).natDegree = 2 := by
  rw [quadPisotPoly_def]; compute_degree!
/-- Evaluation of `quadPisotPoly m` in any commutative ring `R`. -/
@[simp, grind =] theorem aeval_quadPisotPoly {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    aeval x (quadPisotPoly m) = x ^ 2 - ((m : R) + 1) * x - 1 := by simp [quadPisotPoly_def]

/-- Unique positive root `((m + 1) + √((m + 1)^2 + 4)) / 2` of `X ^ 2 - (m + 1) * X - 1`. -/
@[expose] noncomputable def quadPisotDelta (m : ℕ) : ℝ :=
  ((m + 1 : ℝ) + Real.sqrt (((m + 1 : ℝ) ^ 2) + 4)) / 2
/-- Definitional expansion of `quadPisotDelta`. -/
theorem quadPisotDelta_def (m : ℕ) :
    quadPisotDelta m = ((m + 1 : ℝ) + Real.sqrt (((m + 1 : ℝ) ^ 2) + 4)) / 2 := rfl

/-- The quadratic root `quadPisotDelta m` satisfies `δ ^ 2 - (m + 1) * δ - 1 = 0`. -/
theorem quadPisotDelta_sq_sub (m : ℕ) :
    (quadPisotDelta m) ^ 2 - ((m : ℝ) + 1) * quadPisotDelta m - 1 = 0 := by
  rw [quadPisotDelta_def]
  linear_combination (1 / 4 : ℝ) * (Real.sq_sqrt (by positivity : 0 ≤ ((m : ℝ) + 1) ^ 2 + 4))

/-- `quadPisotDelta m` is a root of `quadPisotPoly m`. -/
theorem aeval_quadPisotDelta_quadPisotPoly (m : ℕ) :
    aeval (quadPisotDelta m) (quadPisotPoly m) = 0 := by
  rw [aeval_quadPisotPoly, quadPisotDelta_sq_sub]

/-- Strict unit-interval enclosure `m + 1 < quadPisotDelta m < m + 2`. -/
theorem quadPisotDelta_bounds (m : ℕ) :
    (m : ℝ) + 1 < quadPisotDelta m ∧ quadPisotDelta m < (m : ℝ) + 2 := by
  have hm1 : 0 ≤ (m : ℝ) + 1 := by positivity
  have hm3 : 0 ≤ (m : ℝ) + 3 := by positivity
  have hl : (m : ℝ) + 1 < Real.sqrt (((m : ℝ) + 1) ^ 2 + 4) :=
    (Real.sqrt_sq hm1).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
  have hu : Real.sqrt (((m : ℝ) + 1) ^ 2 + 4) < (m : ℝ) + 3 :=
    (Real.sqrt_lt_sqrt (by positivity) (by nlinarith)).trans_eq (Real.sqrt_sq hm3)
  rw [quadPisotDelta_def]; exact ⟨by linarith, by linarith⟩

/-- For every `m : ℕ`, `1 < quadPisotDelta m`. -/
theorem one_lt_quadPisotDelta (m : ℕ) : 1 < quadPisotDelta m := by
  linarith [(quadPisotDelta_bounds m).1, Nat.cast_nonneg (α := ℝ) m]
/-- For every `m : ℕ`, `0 < quadPisotDelta m`. -/
theorem quadPisotDelta_pos (m : ℕ) : 0 < quadPisotDelta m :=
  zero_lt_one.trans (one_lt_quadPisotDelta m)
/-- For `1 ≤ m`, `2 < quadPisotDelta m`. -/
theorem two_lt_quadPisotDelta {m : ℕ} (hm : 1 ≤ m) : 2 < quadPisotDelta m := by
  linarith [(quadPisotDelta_bounds m).1, (Nat.one_le_cast.mpr hm : (1 : ℝ) ≤ m)]

/-- The natural floor of `quadPisotDelta m` is `m + 1`. -/
@[simp, grind =] theorem floor_quadPisotDelta (m : ℕ) : ⌊quadPisotDelta m⌋₊ = m + 1 := by
  obtain ⟨hl, hu⟩ := quadPisotDelta_bounds m
  exact (Nat.floor_eq_iff (quadPisotDelta_pos m).le).mpr ⟨by push_cast; linarith,
    by push_cast; linarith⟩

/-- Fractional-part reciprocal identity `quadPisotDelta m - (m + 1) = (quadPisotDelta m)⁻¹`. -/
theorem quadPisotDelta_sub_add_one (m : ℕ) :
    quadPisotDelta m - ((m : ℝ) + 1) = (quadPisotDelta m)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by nlinarith [quadPisotDelta_sq_sub m])

/-- `quadPisotDelta m` is the unique positive real root of `X ^ 2 - (m + 1) * X - 1`. -/
theorem pos_and_quadPisotPoly_eq_zero_iff {m : ℕ} {δ : ℝ} :
    0 < δ ∧ δ ^ 2 - ((m : ℝ) + 1) * δ - 1 = 0 ↔ δ = quadPisotDelta m := by
  refine ⟨fun ⟨hpos, heq⟩ ↦ ?_, fun h ↦ h ▸ ⟨quadPisotDelta_pos m, quadPisotDelta_sq_sub m⟩⟩
  have hfac : (δ - quadPisotDelta m) * (δ + (quadPisotDelta m)⁻¹) = 0 := by
    have := mul_inv_cancel₀ (quadPisotDelta_pos m).ne'
    nlinarith [quadPisotDelta_sub_add_one m, quadPisotDelta_sq_sub m]
  rcases mul_eq_zero.mp hfac with hsub | hadd <;> linarith [inv_pos.mpr (quadPisotDelta_pos m)]

/-- `quadPisotDelta m` is the unique real root `> 1` of `X ^ 2 - (m + 1) * X - 1`. -/
theorem one_lt_and_quadPisotPoly_eq_zero_iff {m : ℕ} {δ : ℝ} :
    1 < δ ∧ δ ^ 2 - ((m : ℝ) + 1) * δ - 1 = 0 ↔ δ = quadPisotDelta m :=
  ⟨fun ⟨h1, heq⟩ ↦ pos_and_quadPisotPoly_eq_zero_iff.mp ⟨zero_lt_one.trans h1, heq⟩,
    fun h ↦ h ▸ ⟨one_lt_quadPisotDelta m, quadPisotDelta_sq_sub m⟩⟩

/-- `quadPisotPoly m` is irreducible in `ℤ[X]`. -/
theorem irreducible_quadPisotPoly_int (m : ℕ) : Irreducible (quadPisotPoly m) := by
  have hm := monic_quadPisotPoly m; have hd := natDegree_quadPisotPoly m
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega),
    roots_eq_zero_iff_not_isRoot hm.ne_zero]
  intro r hr; rw [IsRoot.def, quadPisotPoly_def] at hr
  simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_C, eval_one] at hr
  by_cases hr2 : r ≤ -2
  · nlinarith [Int.natCast_nonneg m]
  · by_cases hge2 : 2 ≤ r
    · by_cases hpos : r - ((m : ℤ) + 1) ≤ 0 <;> nlinarith
    · interval_cases r <;> omega

/-- The rational cast of `quadPisotPoly m` is irreducible in `ℚ[X]`. -/
theorem irreducible_quadPisotPoly_rat (m : ℕ) :
    Irreducible ((quadPisotPoly m).map (algebraMap ℤ ℚ)) :=
  (monic_quadPisotPoly m).irreducible_iff_irreducible_map_fraction_map.mp
    (irreducible_quadPisotPoly_int m)

private lemma isIntegral_quadPisotDelta (m : ℕ) : IsIntegral ℤ (quadPisotDelta m) :=
  ⟨quadPisotPoly m, monic_quadPisotPoly m, aeval_quadPisotDelta_quadPisotPoly m⟩
private lemma isIntegral_rat_quadPisotDelta (m : ℕ) : IsIntegral ℚ (quadPisotDelta m) :=
  (isIntegral_quadPisotDelta m).tower_top

/-- The integer minimal polynomial of `quadPisotDelta m` is `quadPisotPoly m`. -/
@[simp, grind =] theorem minpoly_int_quadPisotDelta (m : ℕ) :
    minpoly ℤ (quadPisotDelta m) = quadPisotPoly m :=
  minpoly_int_eq_of_irreducible_rat (monic_quadPisotPoly m) (irreducible_quadPisotPoly_rat m)
    (aeval_quadPisotDelta_quadPisotPoly m)
/-- The rational minimal polynomial of `quadPisotDelta m` is the cast of `quadPisotPoly m`. -/
@[simp, grind =] theorem minpoly_rat_quadPisotDelta (m : ℕ) :
    minpoly ℚ (quadPisotDelta m) = (quadPisotPoly m).map (algebraMap ℤ ℚ) := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (isIntegral_quadPisotDelta m),
    minpoly_int_quadPisotDelta]

/-- The complex Galois conjugates of `quadPisotDelta m` are `δ_m` and `-δ_m⁻¹`. -/
theorem rootSet_minpoly_quadPisotDelta (m : ℕ) :
    (minpoly ℚ (quadPisotDelta m)).rootSet ℂ =
      {(quadPisotDelta m : ℂ), (-(quadPisotDelta m)⁻¹ : ℂ)} := by
  have hsum : (quadPisotDelta m : ℂ) + -(quadPisotDelta m : ℂ)⁻¹ = (m : ℂ) + 1 := by
    exact_mod_cast (by linarith [quadPisotDelta_sub_add_one m] :
      quadPisotDelta m + -(quadPisotDelta m)⁻¹ = (m : ℝ) + 1)
  have hprod : (quadPisotDelta m : ℂ) * -(quadPisotDelta m : ℂ)⁻¹ = -1 := by
    rw [mul_neg, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (quadPisotDelta_pos m).ne')]
  ext γ; rw [mem_rootSet_of_ne (minpoly.ne_zero (isIntegral_rat_quadPisotDelta m)),
    minpoly_rat_quadPisotDelta, aeval_map_algebraMap, aeval_quadPisotPoly, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hfac : γ ^ 2 - ((m : ℂ) + 1) * γ - 1 =
      (γ - (quadPisotDelta m : ℂ)) * (γ - (-(quadPisotDelta m)⁻¹ : ℂ)) := by
    push_cast; rw [← hsum]; linear_combination -hprod
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- For every `m : ℕ`, `quadPisotDelta m` is a Pisot number. -/
theorem isPisot_quadPisotDelta (m : ℕ) : TauCeti.IsPisot (quadPisotDelta m) := by
  rw [TauCeti.isPisot_iff_rootSet_minpoly_rat]
  refine ⟨one_lt_quadPisotDelta m, isIntegral_quadPisotDelta m, fun γ hγ hne ↦ ?_⟩
  rw [rootSet_minpoly_quadPisotDelta, Set.mem_insert_iff, Set.mem_singleton_iff] at hγ
  rcases hγ with rfl | rfl
  · exact (hne rfl).elim
  · rw [norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (quadPisotDelta_pos m))]
    exact inv_lt_one_of_one_lt₀ (one_lt_quadPisotDelta m)

/-- For every `m : ℕ`, `quadPisotDelta m` is a Pisot unit. -/
theorem isPisotUnit_quadPisotDelta (m : ℕ) : (quadPisotDelta m).IsPisotUnit :=
  ⟨isPisot_quadPisotDelta m, Real.isAlgebraicUnit_iff_isUnit_minpoly_coeff_zero.mpr
    ⟨isIntegral_quadPisotDelta m, by rw [minpoly_int_quadPisotDelta, quadPisotPoly_def]; simp⟩⟩

private lemma aeval_neg_inv_gen_minpoly (m : ℕ) :
    aeval (-(IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m))⁻¹)
      (minpoly ℚ (IntermediateField.adjoin.powerBasis (isIntegral_rat_quadPisotDelta m)).gen) =
      0 := by
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen,
    minpoly_rat_quadPisotDelta, aeval_map_algebraMap, aeval_quadPisotPoly]
  apply ℚ⟮quadPisotDelta m⟯.val.injective
  change (-(quadPisotDelta m)⁻¹) ^ 2 - ((m : ℝ) + 1) * (-(quadPisotDelta m)⁻¹) - 1 = 0
  field_simp [(quadPisotDelta_pos m).ne']; linarith [quadPisotDelta_sq_sub m]
private noncomputable def quadPisotConjHom (m : ℕ) :
    ℚ⟮quadPisotDelta m⟯ →ₐ[ℚ] ℚ⟮quadPisotDelta m⟯ :=
  (IntermediateField.adjoin.powerBasis (isIntegral_rat_quadPisotDelta m)).lift
    (-(IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m))⁻¹) (aeval_neg_inv_gen_minpoly m)
private lemma quadPisotConjHom_gen (m : ℕ) :
    quadPisotConjHom m (IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m)) =
      -(IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m))⁻¹ :=
  PowerBasis.lift_gen (IntermediateField.adjoin.powerBasis (isIntegral_rat_quadPisotDelta m))
    _ (aeval_neg_inv_gen_minpoly m)
private lemma quadPisotConjHom_comp_self (m : ℕ) :
    (quadPisotConjHom m).comp (quadPisotConjHom m) = AlgHom.id ℚ ℚ⟮quadPisotDelta m⟯ := by
  have hsub : quadPisotConjHom m (IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m)) =
      ((m : ℚ⟮quadPisotDelta m⟯) + 1) -
        IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m) := by
    rw [quadPisotConjHom_gen]; apply ℚ⟮quadPisotDelta m⟯.val.injective
    change -(quadPisotDelta m)⁻¹ = ((m : ℝ) + 1) - quadPisotDelta m
    linarith [quadPisotDelta_sub_add_one m]
  refine IntermediateField.adjoin_algHom_ext ℚ fun x hx ↦ ?_
  rcases Set.mem_singleton_iff.mp hx with rfl
  change quadPisotConjHom m
      (quadPisotConjHom m (IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m))) =
    IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m)
  rw [hsub, map_sub, map_add, map_natCast, map_one, hsub]; ring

/-- Non-identical Galois automorphism of `ℚ⟮quadPisotDelta m⟯` mapping `δ_m` to `-δ_m⁻¹`. -/
noncomputable def quadPisotConjAut (m : ℕ) : ℚ⟮quadPisotDelta m⟯ ≃ₐ[ℚ] ℚ⟮quadPisotDelta m⟯ :=
  AlgEquiv.ofAlgHom (quadPisotConjHom m) (quadPisotConjHom m)
    (quadPisotConjHom_comp_self m) (quadPisotConjHom_comp_self m)
/-- `quadPisotConjAut m` maps `AdjoinSimple.gen ℚ (quadPisotDelta m)` to its negative inverse. -/
@[simp, grind =] theorem quadPisotConjAut_gen (m : ℕ) :
    quadPisotConjAut m (IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m)) =
      -(IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m))⁻¹ := by
  rw [quadPisotConjAut, AlgEquiv.ofAlgHom_apply, quadPisotConjHom_gen]
/-- Generator characterization of `quadPisotConjAut m`. -/
theorem quadPisotConjAut_def (m : ℕ) :
    quadPisotConjAut m (IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m)) =
      -(IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m))⁻¹ := quadPisotConjAut_gen m
/-- Real value of `quadPisotConjAut m` on the generator `quadPisotDelta m`. -/
@[simp, grind =] theorem coe_quadPisotConjAut_gen (m : ℕ) :
    (quadPisotConjAut m
      ⟨quadPisotDelta m, IntermediateField.mem_adjoin_simple_self ℚ (quadPisotDelta m)⟩ : ℝ) =
        -(quadPisotDelta m)⁻¹ := by
  change (quadPisotConjAut m (IntermediateField.AdjoinSimple.gen ℚ _) : ℝ) = _
  rw [quadPisotConjAut_gen]; rfl
/-- Additive trace formula `(quadPisotConjAut m δ : ℝ) = (m + 1) - quadPisotDelta m`. -/
theorem coe_quadPisotConjAut_gen_eq_sub (m : ℕ) :
    (quadPisotConjAut m
      ⟨quadPisotDelta m, IntermediateField.mem_adjoin_simple_self ℚ (quadPisotDelta m)⟩ : ℝ) =
        ((m : ℝ) + 1) - quadPisotDelta m := by
  rw [coe_quadPisotConjAut_gen]; linarith [quadPisotDelta_sub_add_one m]
/-- `quadPisotConjAut m` is self-inverse. -/
@[simp, grind =] theorem quadPisotConjAut_symm (m : ℕ) :
    (quadPisotConjAut m).symm = quadPisotConjAut m := by ext; rfl
/-- `quadPisotConjAut m` is an involution. -/
@[simp, grind =] theorem quadPisotConjAut_apply_apply (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) :
    quadPisotConjAut m (quadPisotConjAut m u) = u := by
  conv_lhs => rw [← quadPisotConjAut_symm m]
  exact (quadPisotConjAut m).symm_apply_apply u

/-- Every non-identical complex embedding of `ℚ⟮quadPisotDelta m⟯` factors through
`quadPisotConjAut m`. -/
theorem algHom_eq_canonicalComplexEmbedding_comp_quadPisotConjAut {m : ℕ}
    {ψ : ℚ⟮quadPisotDelta m⟯ →ₐ[ℚ] ℂ} (hψ : ψ ≠ canonicalComplexEmbedding (quadPisotDelta m)) :
    ψ = (canonicalComplexEmbedding (quadPisotDelta m)).comp (quadPisotConjAut m).toAlgHom := by
  have hmem := algHom_gen_mem_rootSet (isIntegral_rat_quadPisotDelta m).isAlgebraic ψ
  rw [rootSet_minpoly_quadPisotDelta, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with hid | hconj
  · exact (hψ ((algHom_eq_canonicalComplexEmbedding_iff ψ).mpr hid)).elim
  · refine IntermediateField.adjoin_algHom_ext ℚ fun x hx ↦ ?_
    rcases Set.mem_singleton_iff.mp hx with rfl; simpa [coe_quadPisotConjAut_gen] using hconj

/-! ### 2. Natural-Extension Domain `InQuadOmega` and Algebraic Greedy Map `quadGreedyStep` -/

/-- Natural-extension domain `Ω_m ⊆ ℚ⟮quadPisotDelta m⟯` for Rényi base `quadPisotDelta m`. -/
@[expose] def InQuadOmega (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) : Prop :=
  (u : ℝ) ∈ Set.Ico 0 1 ∧
    ((quadPisotConjAut m u : ℝ) ∈ Set.Ioo (1 - quadPisotDelta m) 1 ∨
      ((u : ℝ) < (quadPisotDelta m)⁻¹ ∧
        (quadPisotConjAut m u : ℝ) ∈ Set.Ioc (-quadPisotDelta m) (1 - quadPisotDelta m)))
/-- Definitional expansion of `InQuadOmega`. -/
theorem inQuadOmega_def (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) :
    InQuadOmega m u ↔ (u : ℝ) ∈ Set.Ico 0 1 ∧
      ((quadPisotConjAut m u : ℝ) ∈ Set.Ioo (1 - quadPisotDelta m) 1 ∨
        ((u : ℝ) < (quadPisotDelta m)⁻¹ ∧
          (quadPisotConjAut m u : ℝ) ∈ Set.Ioc (-quadPisotDelta m) (1 - quadPisotDelta m))) :=
  Iff.rfl
/-- Unfolding characterization of `InQuadOmega`. -/
@[simp, grind =] theorem inQuadOmega_iff (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) :
    InQuadOmega m u ↔ (0 ≤ (u : ℝ) ∧ (u : ℝ) < 1) ∧
      ((1 - quadPisotDelta m < (quadPisotConjAut m u : ℝ) ∧ (quadPisotConjAut m u : ℝ) < 1) ∨
        (u : ℝ) < (quadPisotDelta m)⁻¹ ∧ -quadPisotDelta m < (quadPisotConjAut m u : ℝ) ∧
          (quadPisotConjAut m u : ℝ) ≤ 1 - quadPisotDelta m) := by
  simp [InQuadOmega, Set.mem_Ico, Set.mem_Ioo, Set.mem_Ioc]

/-- Algebraic Rényi greedy transformation `u ↦ δ_m * u - ⌊δ_m * u⌋₊` on `ℚ⟮quadPisotDelta m⟯`. -/
@[expose] noncomputable def quadGreedyStep (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) :
    ℚ⟮quadPisotDelta m⟯ :=
  IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m) * u -
    (⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℚ⟮quadPisotDelta m⟯)
/-- Definitional expansion of `Papers.«arxiv-2402.01367».quadGreedyStep`. -/
theorem quadGreedyStep_def (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) :
    quadGreedyStep m u = IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m) * u -
      (⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℚ⟮quadPisotDelta m⟯) := rfl
/-- Real coercion of `quadGreedyStep m u`. -/
@[simp, grind =] theorem coe_quadGreedyStep (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) :
    (quadGreedyStep m u : ℝ) =
      quadPisotDelta m * (u : ℝ) - (⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℝ) := by
  simp [quadGreedyStep_def]
/-- Action of Galois conjugation `quadPisotConjAut m` on `quadGreedyStep m u`. -/
@[simp, grind =] theorem coe_quadPisotConjAut_quadGreedyStep (m : ℕ) (u : ℚ⟮quadPisotDelta m⟯) :
    (quadPisotConjAut m (quadGreedyStep m u) : ℝ) =
      -(quadPisotDelta m)⁻¹ * (quadPisotConjAut m u : ℝ) - (⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℝ) := by
  rw [quadGreedyStep_def, map_sub, map_mul, map_natCast, quadPisotConjAut_gen]; rfl

private lemma quadGreedyStep_mem_Ico {m : ℕ} {u : ℚ⟮quadPisotDelta m⟯} (hu : 0 ≤ (u : ℝ)) :
    (quadGreedyStep m u : ℝ) ∈ Set.Ico 0 1 := by
  rw [coe_quadGreedyStep, Set.mem_Ico]
  exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (quadPisotDelta_pos m).le hu)),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩
private lemma floor_mul_quadPisotDelta_le {m : ℕ} {u : ℚ⟮quadPisotDelta m⟯}
    (hu0 : 0 ≤ (u : ℝ)) (hu1 : (u : ℝ) < 1) : ⌊quadPisotDelta m * (u : ℝ)⌋₊ ≤ m + 1 := by
  have hpos := quadPisotDelta_pos m
  have hlt : quadPisotDelta m * (u : ℝ) < ((m + 2 : ℕ) : ℝ) :=
    (mul_lt_mul_of_pos_left hu1 hpos).trans (by push_cast; linarith [(quadPisotDelta_bounds m).2])
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt (mul_nonneg hpos.le hu0)).mpr hlt)
private lemma conj_quadGreedyStep_bounds_of_inQuadOmega {m : ℕ} {u : ℚ⟮quadPisotDelta m⟯}
    (hu : InQuadOmega m u) :
    (⌊quadPisotDelta m * (u : ℝ)⌋₊ = 0 →
      -(quadPisotDelta m)⁻¹ < (quadPisotConjAut m (quadGreedyStep m u) : ℝ) ∧
        (quadPisotConjAut m (quadGreedyStep m u) : ℝ) < 1) ∧
    (1 ≤ ⌊quadPisotDelta m * (u : ℝ)⌋₊ →
      -(⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℝ) - (quadPisotDelta m)⁻¹ <
          (quadPisotConjAut m (quadGreedyStep m u) : ℝ) ∧
        (quadPisotConjAut m (quadGreedyStep m u) : ℝ) <
          1 - (⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℝ) - (quadPisotDelta m)⁻¹) := by
  have hδ := one_lt_quadPisotDelta m; have hδ0 := quadPisotDelta_pos m
  have hinv_pos : 0 < (quadPisotDelta m)⁻¹ := inv_pos.mpr hδ0
  obtain ⟨⟨hx0, _⟩, hbranch⟩ := hu; rw [coe_quadPisotConjAut_quadGreedyStep]
  refine ⟨fun ha0 ↦ ?_, fun ha1 ↦ ?_⟩
  · have hy : -quadPisotDelta m < (quadPisotConjAut m u : ℝ) ∧ (quadPisotConjAut m u : ℝ) < 1 := by
      rcases hbranch with ⟨h1, h2⟩ | ⟨_, h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [ha0, Nat.cast_zero, sub_zero]
    have hlt := mul_lt_mul_of_neg_left hy.1 (neg_neg_of_pos hinv_pos)
    rw [neg_mul_neg, inv_mul_cancel₀ hδ0.ne'] at hlt; exact ⟨by nlinarith [hy.2], hlt⟩
  · have h1le : (1 : ℝ) ≤ quadPisotDelta m * (u : ℝ) :=
      (Nat.one_le_cast.mpr ha1).trans (Nat.floor_le (mul_nonneg hδ0.le hx0))
    have hx_ge : (quadPisotDelta m)⁻¹ ≤ (u : ℝ) := by rwa [← one_div, div_le_iff₀' hδ0]
    obtain ⟨hy1, hy2⟩ := hbranch.resolve_right fun ⟨hlt, _⟩ ↦ (not_lt_of_ge hx_ge) hlt
    have hlow : -(quadPisotDelta m)⁻¹ < -(quadPisotDelta m)⁻¹ * (quadPisotConjAut m u : ℝ) := by
      nlinarith
    have hlt : -(quadPisotDelta m)⁻¹ * (quadPisotConjAut m u : ℝ) <
        -(quadPisotDelta m)⁻¹ * (1 - quadPisotDelta m) := by nlinarith
    have hid : -(quadPisotDelta m)⁻¹ * (1 - quadPisotDelta m) = 1 - (quadPisotDelta m)⁻¹ := by
      rw [show -(quadPisotDelta m)⁻¹ * (1 - quadPisotDelta m) =
        (quadPisotDelta m)⁻¹ * quadPisotDelta m - (quadPisotDelta m)⁻¹ by ring,
        inv_mul_cancel₀ hδ0.ne']
    exact ⟨by linarith, by linarith⟩

/-- Every rational number `q : ℚ` in `[0, 1)` belongs to `InQuadOmega m`. -/
theorem inQuadOmega_algebraMap_rat (m : ℕ) {q : ℚ} (hq : (q : ℝ) ∈ Set.Ico 0 1) :
    InQuadOmega m (algebraMap ℚ ℚ⟮quadPisotDelta m⟯ q) := by
  have hδ := one_lt_quadPisotDelta m; refine ⟨by simpa using hq, Or.inl ?_⟩; rw [AlgEquiv.commutes]
  exact ⟨by simpa using (by linarith [hq.1] : 1 - quadPisotDelta m < (q : ℝ)), by simpa using hq.2⟩

/-- `InQuadOmega m` is forward-invariant under `quadGreedyStep m`. -/
theorem InQuadOmega.quadGreedyStep {m : ℕ} {u : ℚ⟮quadPisotDelta m⟯} (hu : InQuadOmega m u) :
    InQuadOmega m (Papers.arxiv_2402_01367.quadGreedyStep m u) := by
  have hsub := quadPisotDelta_sub_add_one m; have ha_le := floor_mul_quadPisotDelta_le hu.1.1 hu.1.2
  have hb := conj_quadGreedyStep_bounds_of_inQuadOmega hu
  refine ⟨quadGreedyStep_mem_Ico hu.1.1, ?_⟩
  rcases Nat.eq_zero_or_pos ⌊quadPisotDelta m * (u : ℝ)⌋₊ with ha0 | ha1
  · obtain ⟨hl, hr⟩ := hb.1 ha0; exact Or.inl ⟨by linarith [Nat.cast_nonneg (α := ℝ) m], hr⟩
  · obtain ⟨hl, hr⟩ := hb.2 ha1; rcases lt_or_eq_of_le ha_le with ha_lt | ha_eq
    · have ha_le_m : (⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℝ) ≤ m := by
        exact_mod_cast Nat.lt_succ_iff.mp ha_lt
      have ha1_r : (1 : ℝ) ≤ ⌊quadPisotDelta m * (u : ℝ)⌋₊ := by exact_mod_cast ha1
      exact Or.inl ⟨by linarith, by linarith [inv_pos.mpr (quadPisotDelta_pos m)]⟩
    · have ha_r : (⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℝ) = (m : ℝ) + 1 := by
        rw [ha_eq]; push_cast; ring
      have hx' : (Papers.arxiv_2402_01367.quadGreedyStep m u : ℝ) < (quadPisotDelta m)⁻¹ := by
        rw [coe_quadGreedyStep, ha_r]
        have := mul_lt_mul_of_pos_left hu.1.2 (quadPisotDelta_pos m); linarith
      exact Or.inr ⟨hx', by linarith, by linarith⟩

/-- `quadGreedyStep m` is injective on `InQuadOmega m`. -/
theorem quadGreedyStep_injective_of_inQuadOmega {m : ℕ} {u v : ℚ⟮quadPisotDelta m⟯}
    (hu : InQuadOmega m u) (hv : InQuadOmega m v)
    (heq : quadGreedyStep m u = quadGreedyStep m v) : u = v := by
  have hconj_eq : (quadPisotConjAut m (quadGreedyStep m u) : ℝ) =
      (quadPisotConjAut m (quadGreedyStep m v) : ℝ) := by rw [heq]
  have hbu := conj_quadGreedyStep_bounds_of_inQuadOmega hu
  have hbv := conj_quadGreedyStep_bounds_of_inQuadOmega hv
  have hau_eq_av : ⌊quadPisotDelta m * (u : ℝ)⌋₊ = ⌊quadPisotDelta m * (v : ℝ)⌋₊ := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hav1 : 1 ≤ ⌊quadPisotDelta m * (v : ℝ)⌋₊ := by omega
      obtain ⟨_, hv_hi⟩ := hbv.2 hav1
      rcases Nat.eq_zero_or_pos ⌊quadPisotDelta m * (u : ℝ)⌋₊ with hau0 | hau1
      · linarith [(hbu.1 hau0).1, (Nat.one_le_cast.mpr hav1 : (1 : ℝ) ≤ _)]
      · have hdiff : (⌊quadPisotDelta m * (u : ℝ)⌋₊ : ℝ) + 1 ≤
            ⌊quadPisotDelta m * (v : ℝ)⌋₊ := by exact_mod_cast Nat.lt_iff_add_one_le.mp hlt
        linarith [(hbu.2 hau1).1]
    · have hau1 : 1 ≤ ⌊quadPisotDelta m * (u : ℝ)⌋₊ := by omega
      obtain ⟨_, hu_hi⟩ := hbu.2 hau1
      rcases Nat.eq_zero_or_pos ⌊quadPisotDelta m * (v : ℝ)⌋₊ with hav0 | hav1
      · linarith [(hbv.1 hav0).1, (Nat.one_le_cast.mpr hau1 : (1 : ℝ) ≤ _)]
      · have hdiff : (⌊quadPisotDelta m * (v : ℝ)⌋₊ : ℝ) + 1 ≤
            ⌊quadPisotDelta m * (u : ℝ)⌋₊ := by exact_mod_cast Nat.lt_iff_add_one_le.mp hgt
        linarith [(hbv.2 hav1).1]
  apply ℚ⟮quadPisotDelta m⟯.val.injective; change (u : ℝ) = (v : ℝ)
  have hval := congr_arg (Subtype.val : ℚ⟮quadPisotDelta m⟯ → ℝ) heq
  simp only [coe_quadGreedyStep] at hval; rw [hau_eq_av] at hval
  exact mul_left_cancel₀ (quadPisotDelta_pos m).ne' (by linarith)

/-- No greedy trajectory `(u k)` in `[0, 1)` can have digits alternating `(m + 1, 0, m + 1, 0, …)`
for all `k`. -/
theorem not_forall_floor_mul_quadPisotDelta_alternating {m : ℕ}
    {u : ℕ → ℚ⟮quadPisotDelta m⟯} (hu_mem : ∀ k, (u k : ℝ) ∈ Set.Ico 0 1)
    (hu_step : ∀ k, u (k + 1) = quadGreedyStep m (u k)) :
    ¬ ∀ k, ⌊quadPisotDelta m * (u (2 * k) : ℝ)⌋₊ = m + 1 ∧
      ⌊quadPisotDelta m * (u (2 * k + 1) : ℝ)⌋₊ = 0 := by
  intro halt
  have h2step : ∀ k, (u (2 * k) : ℝ) - 1 = (quadPisotDelta m ^ 2) ^ k * ((u 0 : ℝ) - 1) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨ha0, ha1⟩ := halt k
      have h1 : (u (2 * k + 1) : ℝ) = quadPisotDelta m * (u (2 * k) : ℝ) - ((m : ℝ) + 1) := by
        rw [hu_step (2 * k), coe_quadGreedyStep, ha0]; push_cast; ring
      have h2 : (u (2 * (k + 1)) : ℝ) = quadPisotDelta m * (u (2 * k + 1) : ℝ) := by
        have hs1 := hu_step (2 * k + 1); rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at hs1
        rw [hs1, coe_quadGreedyStep, ha1, Nat.cast_zero, sub_zero]
      calc (u (2 * (k + 1)) : ℝ) - 1
          = quadPisotDelta m ^ 2 * (u (2 * k) : ℝ) - ((m : ℝ) + 1) * quadPisotDelta m - 1 := by
            rw [h2, h1]; ring
        _ = quadPisotDelta m ^ 2 * ((u (2 * k) : ℝ) - 1) := by
            linear_combination quadPisotDelta_sq_sub m
        _ = (quadPisotDelta m ^ 2) ^ (k + 1) * ((u 0 : ℝ) - 1) := by rw [ih, pow_succ']; ring
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (1 - (u 0 : ℝ)))
    (one_lt_pow₀ (one_lt_quadPisotDelta m) (by norm_num : 2 ≠ 0))
  linarith [h2step k, (div_lt_iff₀ (sub_pos.mpr (hu_mem 0).2)).mp hk, (hu_mem (2 * k)).1]

private lemma conj_lt_one_of_periodic_quadGreedyStep {m : ℕ} {u : ℕ → ℚ⟮quadPisotDelta m⟯}
    (hu_mem : ∀ k, (u k : ℝ) ∈ Set.Ico 0 1) (hu_step : ∀ k, u (k + 1) = quadGreedyStep m (u k))
    {s : ℕ} (hs : 0 < s) (hper_add : ∀ k, u (k + s) = u k) :
    ∀ k, (quadPisotConjAut m (u k) : ℝ) < 1 := by
  have hδ1 := one_lt_quadPisotDelta m; have hδ0 := quadPisotDelta_pos m
  have hper_mod : ∀ k, u k = u (k % s) := fun k ↦ by
    have hdiv : ∀ q r, u (r + s * q) = u r := fun q r ↦ by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, hper_add, ih]
    conv_lhs => rw [← Nat.mod_add_div k s]; exact hdiv (k / s) (k % s)
  let y : ℕ → ℝ := fun k ↦ (quadPisotConjAut m (u k) : ℝ)
  let a : ℕ → ℕ := fun k ↦ ⌊quadPisotDelta m * (u k : ℝ)⌋₊
  have hy_per : ∀ k, y (k + s) = y k := fun k ↦ by dsimp [y]; rw [hper_add]
  have ha_le : ∀ k, a k ≤ m + 1 := fun k ↦ floor_mul_quadPisotDelta_le (hu_mem k).1 (hu_mem k).2
  have hy_step : ∀ k, y (k + 1) = -(quadPisotDelta m)⁻¹ * y k - (a k : ℝ) := fun k ↦ by
    dsimp only [y, a]; rw [hu_step k, coe_quadPisotConjAut_quadGreedyStep]
  have hy_step2 : ∀ k, y (k + 2) = (quadPisotDelta m ^ 2)⁻¹ * y k +
      (a k : ℝ) * (quadPisotDelta m)⁻¹ - (a (k + 1) : ℝ) := fun k ↦ by
    rw [show k + 2 = (k + 1) + 1 by omega, hy_step (k + 1), hy_step k]; ring
  have hid_div : ((m : ℝ) + 1) * (quadPisotDelta m)⁻¹ = 1 - (quadPisotDelta m ^ 2)⁻¹ := by
    have hsq := quadPisotDelta_sq_sub m; field_simp [hδ0.ne']; linarith
  have hterm_le : ∀ k, (a k : ℝ) * (quadPisotDelta m)⁻¹ - (a (k + 1) : ℝ) ≤
      1 - (quadPisotDelta m ^ 2)⁻¹ := fun k ↦ by
    have hmul : (a k : ℝ) * (quadPisotDelta m)⁻¹ ≤ ((m : ℝ) + 1) * (quadPisotDelta m)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha_le k) (inv_pos.mpr hδ0).le
    linarith [Nat.cast_nonneg (α := ℝ) (a (k + 1))]
  obtain ⟨k₀, _, hk₀_max⟩ := Finset.exists_max_image (Finset.range s) y
    (Finset.nonempty_range_iff.mpr hs.ne')
  have hy_le : ∀ k, y k ≤ y k₀ := fun k ↦ by
    have hmod : y k = y (k % s) := by dsimp [y]; rw [hper_mod]
    exact hmod ▸ hk₀_max (k % s) (Finset.mem_range.mpr (Nat.mod_lt k hs))
  have hyk₀_le : y k₀ ≤ 1 := by
    let k₁ := k₀ + 2 * s - 2; have hsk₁ := hy_step2 k₁
    rw [show k₁ + 2 = (k₀ + s) + s by omega, hy_per, hy_per] at hsk₁
    have hle1 : (quadPisotDelta m ^ 2)⁻¹ * y k₁ ≤ (quadPisotDelta m ^ 2)⁻¹ * y k₀ :=
      mul_le_mul_of_nonneg_left (hy_le k₁) (by positivity)
    have hpos : 0 < 1 - (quadPisotDelta m ^ 2)⁻¹ :=
      sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_pow₀ hδ1 (by norm_num)))
    nlinarith [hterm_le k₁]
  suffices hlt : y k₀ < 1 from fun k ↦ (hy_le k).trans_lt hlt
  refine lt_of_le_of_ne hyk₀_le fun hy1 ↦ ?_
  have hback : ∀ n, y (n + 2) = 1 → y n = 1 ∧ a n = m + 1 ∧ a (n + 1) = 0 := fun n hn2 ↦ by
    have hs2 := hy_step2 n; rw [hn2] at hs2
    have hinv2 : 0 < (quadPisotDelta m ^ 2)⁻¹ := by positivity
    have hyn_mul : (quadPisotDelta m ^ 2)⁻¹ * y n ≤ (quadPisotDelta m ^ 2)⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left ((hy_le n).trans_eq hy1) hinv2.le
    have hyn_eq : y n = 1 := mul_left_cancel₀ hinv2.ne' (by linarith [hterm_le n])
    rw [hyn_eq, mul_one] at hs2
    have han_le : (a n : ℝ) * (quadPisotDelta m)⁻¹ ≤ ((m : ℝ) + 1) * (quadPisotDelta m)⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast ha_le n) (inv_pos.mpr hδ0).le
    have han1_r : (a (n + 1) : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) (a (n + 1))]
    have han_r : (a n : ℝ) = (m : ℝ) + 1 :=
      mul_right_cancel₀ (inv_ne_zero hδ0.ne') (by linarith)
    exact ⟨hyn_eq, by exact_mod_cast han_r, Nat.cast_eq_zero.mp han1_r⟩
  have hback_iter : ∀ d n, y (n + 2 * d) = 1 → y n = 1 := fun d ↦ by
    induction d with
    | zero => intro n hn; simpa using hn
    | succ d ih =>
      intro n hn; exact ih n (hback _ (by rwa [show n + 2 * d + 2 = n + 2 * (d + 1) by omega])).1
  have htop : ∀ t, y (k₀ + 2 * (t * s)) = 1 := fun t ↦ by
    induction t with
    | zero => simpa using hy1
    | succ t ih =>
      rwa [show k₀ + 2 * ((t + 1) * s) = (k₀ + 2 * (t * s) + s) + s by ring, hy_per, hy_per]
  have hy_even : ∀ j, a (k₀ + 2 * j) = m + 1 ∧ a (k₀ + 2 * j + 1) = 0 := fun j ↦ by
    have hle_js : j + 1 ≤ (j + 1) * s := Nat.le_mul_of_pos_right (j + 1) hs
    have hy_2j1 : y (k₀ + 2 * j + 2) = 1 := hback_iter ((j + 1) * s - (j + 1)) (k₀ + 2 * j + 2)
      (by rw [show (k₀ + 2 * j + 2) + 2 * ((j + 1) * s - (j + 1)) =
            k₀ + 2 * ((j + 1) * s) by omega]; exact htop (j + 1))
    exact (hback (k₀ + 2 * j) hy_2j1).2
  refine not_forall_floor_mul_quadPisotDelta_alternating (u := fun k ↦ u (k₀ + k))
    (fun k ↦ hu_mem (k₀ + k)) (fun k ↦ by rw [← Nat.add_assoc, hu_step]) fun k ↦
    ⟨(hy_even k).1, by rw [← Nat.add_assoc]; exact (hy_even k).2⟩

/-- Every periodic greedy orbit `(u k)` in `[0, 1)` lies in `InQuadOmega m`. -/
theorem inQuadOmega_of_periodic_quadGreedyStep {m : ℕ} {u : ℕ → ℚ⟮quadPisotDelta m⟯}
    (hu_mem : ∀ k, (u k : ℝ) ∈ Set.Ico 0 1) (hu_step : ∀ k, u (k + 1) = quadGreedyStep m (u k))
    {s : ℕ} (hs : 0 < s) (hu_per : u s = u 0) : InQuadOmega m (u 0) := by
  have hδ0 := quadPisotDelta_pos m
  have hper_add : ∀ k, u (k + s) = u k := fun k ↦ by
    induction k with
    | zero => simpa using hu_per
    | succ k ih => rw [show k + 1 + s = (k + s) + 1 by omega, hu_step, ih, ← hu_step]
  have hy_lt := conj_lt_one_of_periodic_quadGreedyStep hu_mem hu_step hs hper_add
  let y0 := (quadPisotConjAut m (u 0) : ℝ); let a_last := ⌊quadPisotDelta m * (u (s - 1) : ℝ)⌋₊
  have hus : u 0 = quadGreedyStep m (u (s - 1)) := by
    rw [← hu_per]; conv_lhs => rw [← show (s - 1) + 1 = s by omega]
    exact hu_step (s - 1)
  have hy0_eq : y0 = -(quadPisotDelta m)⁻¹ * (quadPisotConjAut m (u (s - 1)) : ℝ) - (a_last : ℝ) :=
    by dsimp [y0, a_last]; rw [hus, coe_quadPisotConjAut_quadGreedyStep]
  have hy0_gt : -(quadPisotDelta m)⁻¹ - (a_last : ℝ) < y0 := by
    have := hy_lt (s - 1); have := inv_pos.mpr hδ0; nlinarith
  have hsub := quadPisotDelta_sub_add_one m
  have ha_le : a_last ≤ m + 1 :=
    floor_mul_quadPisotDelta_le (hu_mem (s - 1)).1 (hu_mem (s - 1)).2
  refine ⟨hu_mem 0, ?_⟩
  change y0 ∈ Set.Ioo (1 - quadPisotDelta m) 1 ∨
    ((u 0 : ℝ) < (quadPisotDelta m)⁻¹ ∧ y0 ∈ Set.Ioc (-quadPisotDelta m) (1 - quadPisotDelta m))
  rcases lt_or_eq_of_le ha_le with hlt_m | heq_m1
  · have ha_le_m : (a_last : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.mp hlt_m
    exact Or.inl ⟨by linarith, hy_lt 0⟩
  · by_cases hy_gt : 1 - quadPisotDelta m < y0
    · exact Or.inl ⟨hy_gt, hy_lt 0⟩
    · have hu0_eq : (u 0 : ℝ) = quadPisotDelta m * (u (s - 1) : ℝ) - ((m : ℝ) + 1) := by
        rw [hus, coe_quadGreedyStep]
        change quadPisotDelta m * (u (s - 1) : ℝ) - (a_last : ℝ) = _
        rw [heq_m1]; push_cast; ring
      have hmul := mul_lt_mul_of_pos_left (hu_mem (s - 1)).2 hδ0
      have ha_r : (a_last : ℝ) = (m : ℝ) + 1 := by rw [heq_m1]; push_cast; ring
      exact Or.inr ⟨by linarith, ⟨by linarith, not_lt.mp hy_gt⟩⟩

/-- The intersection of `InQuadOmega m` with the integer ring `ℤ[quadPisotDelta m]` is `{0}`. -/
theorem eq_zero_of_inQuadOmega_of_mem_adjoin_int {m : ℕ} {u : ℚ⟮quadPisotDelta m⟯}
    (hu : InQuadOmega m u)
    (hadj : (u : ℝ) ∈ Algebra.adjoin ℤ ({quadPisotDelta m} : Set ℝ)) : u = 0 := by
  have hδ0 := quadPisotDelta_pos m; have hδ1 := one_lt_quadPisotDelta m
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hadj; obtain ⟨P, hP⟩ := hadj
  let R : ℤ[X] := P %ₘ quadPisotPoly m
  have hR_eval : aeval (quadPisotDelta m) R = (u : ℝ) := by
    have hdiv := congr_arg (aeval (quadPisotDelta m)) (modByMonic_add_div P (quadPisotPoly m))
    rw [map_add, map_mul, aeval_quadPisotDelta_quadPisotPoly, zero_mul, add_zero] at hdiv
    exact hdiv.trans hP
  have hR_le : R.natDegree ≤ 1 := by
    have hp1 : quadPisotPoly m ≠ 1 := fun h1 ↦ by
      have hd := natDegree_quadPisotPoly m; rw [h1, natDegree_one] at hd; omega
    have hlt := natDegree_modByMonic_lt P (monic_quadPisotPoly m) hp1
    rw [natDegree_quadPisotPoly] at hlt; exact Nat.lt_succ_iff.mp hlt
  obtain ⟨b, a, hR_deg⟩ := exists_eq_X_add_C_of_natDegree_le_one hR_le
  have hu_eq : u = (a : ℚ⟮quadPisotDelta m⟯) +
      (b : ℚ⟮quadPisotDelta m⟯) * IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m) := by
    apply ℚ⟮quadPisotDelta m⟯.val.injective
    change (u : ℝ) = ((a : ℚ⟮quadPisotDelta m⟯) +
      (b : ℚ⟮quadPisotDelta m⟯) * IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m) : ℝ)
    rw [← hR_eval, hR_deg]; simp [add_comm]
  have hconj_eq : (quadPisotConjAut m u : ℝ) = (a : ℝ) + (b : ℝ) * (-(quadPisotDelta m)⁻¹) := by
    rw [hu_eq, map_add, map_mul, map_intCast, map_intCast, quadPisotConjAut_gen]; rfl
  have hu_real : (u : ℝ) = (a : ℝ) + (b : ℝ) * quadPisotDelta m := by
    simpa using congr_arg (Subtype.val : ℚ⟮quadPisotDelta m⟯ → ℝ) hu_eq
  have hdiff : (u : ℝ) - (quadPisotConjAut m u : ℝ) =
      (b : ℝ) * (quadPisotDelta m + (quadPisotDelta m)⁻¹) := by rw [hu_real, hconj_eq]; ring
  have hinv_pos : 0 < (quadPisotDelta m)⁻¹ := inv_pos.mpr hδ0
  obtain ⟨⟨hx0, hx1⟩, hbranch⟩ := hu
  have hdiff_gt : -(quadPisotDelta m + (quadPisotDelta m)⁻¹) <
      (u : ℝ) - (quadPisotConjAut m u : ℝ) := by
    rcases hbranch with ⟨_, hy2⟩ | ⟨_, _, hy2⟩ <;> linarith
  have hdiff_lt : (u : ℝ) - (quadPisotConjAut m u : ℝ) <
      quadPisotDelta m + (quadPisotDelta m)⁻¹ := by
    rcases hbranch with ⟨hy1, _⟩ | ⟨hx_inv, hy1, _⟩ <;> linarith
  have hb0 : b = 0 := by
    have hb1 : (-1 : ℤ) < b := by exact_mod_cast (by nlinarith : (-1 : ℝ) < b)
    have hb2 : b < (1 : ℤ) := by exact_mod_cast (by nlinarith : (b : ℝ) < 1)
    omega
  rw [hb0, Int.cast_zero, zero_mul, add_zero] at hu_real
  have ha0 : a = 0 := by
    have ha1 : (0 : ℤ) ≤ a := by exact_mod_cast (hu_real ▸ hx0 : (0 : ℝ) ≤ a)
    have ha2 : a < (1 : ℤ) := by exact_mod_cast (hu_real ▸ hx1 : (a : ℝ) < 1)
    omega
  apply ℚ⟮quadPisotDelta m⟯.val.injective; change (u : ℝ) = 0; rw [hu_real, ha0, Int.cast_zero]

/-- If `r : ℚ` lies in `(0, 1)` and `r * (δ_m ^ n - 1) = ∑_{k < n} d_k * δ_m ^ (n - 1 - k)` with
digits `d_k ≤ m + 1`, then the final digit `d_{n - 1}` is zero. -/
theorem last_digit_eq_zero_of_mul_pow_sub_one {m n : ℕ} (hn : 1 ≤ n) {r : ℚ}
    (hr : (0 : ℝ) < r ∧ (r : ℝ) < 1) {d : Fin n → ℕ} (hd : ∀ k, d k ≤ m + 1)
    (hsum : (r : ℝ) * ((quadPisotDelta m) ^ n - 1) =
      ∑ k : Fin n, (d k : ℝ) * (quadPisotDelta m) ^ (n - 1 - (k : ℕ))) :
    d ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ = 0 := by
  have hδ1 := one_lt_quadPisotDelta m; have hδ0 := quadPisotDelta_pos m
  let g := IntermediateField.AdjoinSimple.gen ℚ (quadPisotDelta m)
  have hsum_field : algebraMap ℚ ℚ⟮quadPisotDelta m⟯ r * (g ^ n - 1) =
      ∑ k : Fin n, (d k : ℚ⟮quadPisotDelta m⟯) * g ^ (n - 1 - (k : ℕ)) :=
    ℚ⟮quadPisotDelta m⟯.val.injective (by simpa [g] using hsum)
  have hconj_sum : (r : ℝ) * ((-(quadPisotDelta m)⁻¹) ^ n - 1) =
      ∑ k : Fin n, (d k : ℝ) * (-(quadPisotDelta m)⁻¹) ^ (n - 1 - (k : ℕ)) := by
    have hc := congr_arg (fun z : ℚ⟮quadPisotDelta m⟯ ↦ (quadPisotConjAut m z : ℝ)) hsum_field
    simp only [map_mul, map_sub, map_pow, map_one, map_sum, map_natCast] at hc
    rw [AlgEquiv.commutes, quadPisotConjAut_gen] at hc; push_cast at hc; exact hc
  have hlhs_neg : (r : ℝ) * ((-(quadPisotDelta m)⁻¹) ^ n - 1) < 0 := by
    have hnorm : |(-(quadPisotDelta m)⁻¹) ^ n| < 1 := by
      rw [abs_pow, abs_neg, abs_of_pos (inv_pos.mpr hδ0)]
      exact pow_lt_one₀ (inv_nonneg.mpr hδ0.le) (inv_lt_one_of_one_lt₀ hδ1) (by omega)
    exact mul_neg_of_pos_of_neg hr.1 (sub_neg.mpr ((le_abs_self _).trans_lt hnorm))
  let pot : ℕ → ℝ := fun j ↦
    if j % 2 = 1 then (quadPisotDelta m)⁻¹ ^ (j - 1) else (quadPisotDelta m)⁻¹ ^ j
  have hpot_step : ∀ j, 1 ≤ j → ∀ c : ℕ, c ≤ m + 1 →
      pot (j + 1) - pot j ≤ (c : ℝ) * (-(quadPisotDelta m)⁻¹) ^ j := fun j hj c hc ↦ by
    rcases Nat.mod_two_eq_zero_or_one j with heven | hodd
    · have hodd1 : (j + 1) % 2 = 1 := by omega
      rw [show pot (j + 1) - pot j = 0 by simp [pot, heven, hodd1],
        Even.neg_pow (Nat.even_iff.mpr heven)]; positivity
    · have hne1 : (j + 1) % 2 ≠ 1 := by omega
      have hpot_diff : pot j - pot (j + 1) = ((m : ℝ) + 1) * (quadPisotDelta m)⁻¹ ^ j := by
        simp only [pot, hodd, hne1, ↓reduceIte]
        calc (quadPisotDelta m)⁻¹ ^ (j - 1) - (quadPisotDelta m)⁻¹ ^ (j + 1)
            = (quadPisotDelta m)⁻¹ ^ (j - 1) * (1 - ((quadPisotDelta m)⁻¹) ^ 2) := by
              rw [show j + 1 = (j - 1) + 2 by omega, pow_add]; ring
          _ = (quadPisotDelta m)⁻¹ ^ (j - 1) * (((m : ℝ) + 1) * (quadPisotDelta m)⁻¹) := by
              congr 1; have hsq := quadPisotDelta_sq_sub m; field_simp [hδ0.ne']; linarith
          _ = ((m : ℝ) + 1) * (quadPisotDelta m)⁻¹ ^ j := by
              conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
              ring
      rw [Odd.neg_pow (Nat.odd_iff.mpr hodd)]
      have hc_r : (c : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hc
      nlinarith [pow_nonneg (inv_nonneg.mpr hδ0.le) j]
  let lastIdx : Fin n := ⟨n - 1, Nat.sub_lt (by omega) Nat.one_pos⟩
  have hsplit : ∑ k : Fin n, (d k : ℝ) * (-(quadPisotDelta m)⁻¹) ^ (n - 1 - (k : ℕ)) =
      (d lastIdx : ℝ) + ∑ j ∈ Finset.Ico 1 n,
        (d ⟨n - 1 - j, by omega⟩ : ℝ) * (-(quadPisotDelta m)⁻¹) ^ j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx),
      show (d lastIdx : ℝ) * (-(quadPisotDelta m)⁻¹) ^ (n - 1 - (lastIdx : ℕ)) = (d lastIdx : ℝ) by
        simp [lastIdx]]
    refine congr_arg _ (Finset.sum_bij (fun k _ ↦ n - 1 - (k : ℕ)) ?_ ?_ ?_ ?_)
    · intro k hk; have : (k : ℕ) ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro k₁ _ k₂ _ heq; have := k₁.2; have := k₂.2; exact Fin.ext (by omega)
    · intro j hj; rw [Finset.mem_Ico] at hj
      refine ⟨⟨n - 1 - j, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩,
        by dsimp; omega⟩
      have hv := congr_arg Fin.val h; dsimp [lastIdx] at hv; omega
    · intro k _; have := k.2
      rw [show (⟨n - 1 - (n - 1 - (k : ℕ)), by omega⟩ : Fin n) = k by ext; dsimp; omega]
  have hle_sum : ∑ j ∈ Finset.Ico 1 n, (pot (j + 1) - pot j) ≤
      ∑ j ∈ Finset.Ico 1 n, (d ⟨n - 1 - j, by omega⟩ : ℝ) * (-(quadPisotDelta m)⁻¹) ^ j :=
    Finset.sum_le_sum fun j hj ↦ hpot_step j (Finset.mem_Ico.mp hj).1 _ (hd _)
  have htele := Finset.sum_Ico_sub pot hn; have hpot1 : pot 1 = 1 := by simp [pot]
  have hpotn : 0 < pot n := by dsimp [pot]; split_ifs <;> exact pow_pos (inv_pos.mpr hδ0) _
  exact Nat.lt_one_iff.mp (by exact_mod_cast (by linarith : (d lastIdx : ℝ) < 1))


end Papers.arxiv_2402_01367
