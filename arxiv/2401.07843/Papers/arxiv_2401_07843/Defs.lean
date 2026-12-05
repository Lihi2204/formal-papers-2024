module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Jana, "Characterization and
   dynamics of certain classes of polynomial vector fields on the torus", arXiv:2401.07843,
   https://arxiv.org/abs/2401.07843, DOI: https://doi.org/10.1016/j.jmaa.2024.128875. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Algebraic
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals

import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Torus Carrier, Cofactor Degree Bound, and Polynomial Vector Field Normal Forms

Core definitions of the embedded torus $\mathbb{T}^2_a \subset \mathbb{R}^3$, polynomial vector
fields tangent to $\mathbb{T}^2_a$, the general cofactor total-degree bound, pseudo-type-$n$
vector fields, and cubic/Kolmogorov/quadratic normal forms for Supriyo Jana, *"Characterization
and dynamics of certain classes of polynomial vector fields on the torus"* (`arXiv:2401.07843`,
`manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.torusPoly`, `Papers.arxiv_2401_07843.torusSet`,
  `Papers.arxiv_2401_07843.isCompact_torusSet`: defining quartic polynomial and compact embedded
  torus in `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2401_07843.IsVecFieldOnTorus`,
  `Papers.arxiv_2401_07843.degree_cofactor_torusPoly_le`: polynomial cofactor tangency to
  `torusSet a` and general cofactor total-degree bound `K.totalDegree ≤ n - 1`.
* `Papers.arxiv_2401_07843.IsPseudoType`: pseudo-type-$n$ polynomial vector fields.
* `Papers.arxiv_2401_07843.cubicTorusField`,
  `Papers.arxiv_2401_07843.cubicKolmogorovTorusField`,
  `Papers.arxiv_2401_07843.quadTorusField`,
  `Papers.arxiv_2401_07843.twoParallelCubicField`: algebraic normal forms of vector fields on
  `torusSet a` and their cofactor tangency identities.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`,
Sections 1, 2, and 4):
* Torus equation and vector fields on $\mathbb{T}^2$: L154–158.
* Pseudo-type-$n$ definition: L165.
* Normal forms: `\eqref{eq:cubic-vfld}` (L175–180), `\eqref{eq:cubic-kolm}` (L392–397),
  `\eqref{eq:quad-form}` (L408–413), and `\eqref{1.4}` (L207–212).

## Formalization Notes

None.

Developed under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_07843

open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial

/-! ### 1. Torus Polynomial, Torus Surface, Compactness, and Cofactor Degree Bound -/

section TorusSurface

/-- The defining quartic polynomial `(x² + y² - a²)² + z² - 1` of the torus `T²_a` in `ℝ³`. -/
noncomputable def torusPoly (a : ℝ) : MvPolynomial (Fin 3) ℝ :=
  (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) ^ 2 + X 2 ^ 2 - 1

/-- Definitional expansion of `torusPoly`. -/
theorem torusPoly_def (a : ℝ) :
    torusPoly a = (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) ^ 2 + X 2 ^ 2 - 1 := by rfl

@[simp, grind =]
theorem evalEuclidean_torusPoly (a : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial.evalEuclidean (torusPoly a) p =
      (p 0 ^ 2 + p 1 ^ 2 - a ^ 2) ^ 2 + p 2 ^ 2 - 1 := by simp [torusPoly_def]

/-- The defining torus polynomial `torusPoly a` is nonzero for every parameter `a : ℝ`. -/
theorem torusPoly_ne_zero (a : ℝ) : torusPoly a ≠ 0 := by
  intro h0
  have hev := congr_arg (fun q ↦ MvPolynomial.evalEuclidean q !₂[a, 0, 0]) h0
  simp only [evalEuclidean_torusPoly, evalEuclidean_zero] at hev; norm_num at hev

/-- Explicit formula for the polynomial derivation `mkDerivation ℝ χ` applied to `torusPoly a`. -/
theorem mkDerivation_torusPoly (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.mkDerivation ℝ χ (torusPoly a) =
      4 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * (χ 0 * X 0 + χ 1 * X 1) + 2 * χ 2 * X 2 := by
  rw [torusPoly_def]
  simp only [map_sub, map_add, Derivation.map_one_eq_zero, sub_zero, pow_two, Derivation.leibniz,
    smul_eq_mul, ← algebraMap_eq, Derivation.map_algebraMap, mkDerivation_X]
  ring

/-- The torus surface `T²_a ⊆ ℝ³` as the Euclidean zero locus of `torusPoly a`. -/
def torusSet (a : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | MvPolynomial.evalEuclidean (torusPoly a) p = 0}

/-- Definitional expansion of `torusSet`. -/
theorem torusSet_def (a : ℝ) :
    torusSet a = {p | MvPolynomial.evalEuclidean (torusPoly a) p = 0} := by rfl

@[simp, grind =]
theorem mem_torusSet_iff {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ torusSet a ↔ (p 0 ^ 2 + p 1 ^ 2 - a ^ 2) ^ 2 + p 2 ^ 2 - 1 = 0 := by simp [torusSet_def]

/-- Membership in `torusSet a` in terms of `MvPolynomial.evalEuclidean`. -/
theorem mem_torusSet_iff_evalEuclidean {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ torusSet a ↔ MvPolynomial.evalEuclidean (torusPoly a) p = 0 := by rfl

/-- Every torus `torusSet a` is nonempty. -/
theorem torusSet_nonempty (a : ℝ) : (torusSet a).Nonempty :=
  ⟨!₂[a, 0, 1], by rw [mem_torusSet_iff]; norm_num⟩

/-- Cylindrical coordinate bounds on any point `p ∈ torusSet a`. -/
theorem mem_torusSet_bounds {a : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ torusSet a) :
    a ^ 2 - 1 ≤ p 0 ^ 2 + p 1 ^ 2 ∧ p 0 ^ 2 + p 1 ^ 2 ≤ a ^ 2 + 1 ∧ -1 ≤ p 2 ∧ p 2 ≤ 1 := by
  rw [mem_torusSet_iff] at hp; set u := p 0 ^ 2 + p 1 ^ 2 - a ^ 2
  have hu2 : u ^ 2 ≤ 1 := by nlinarith [sq_nonneg (p 2)]
  have hz2 : p 2 ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
  exact ⟨by nlinarith [sq_nonneg (u + 1)], by nlinarith [sq_nonneg (u - 1)],
    by nlinarith [sq_nonneg (p 2 + 1)], by nlinarith [sq_nonneg (p 2 - 1)]⟩

/-- For `1 < a`, every point on `torusSet a` has strictly positive `x² + y²`. -/
theorem radSq_pos_of_mem_torusSet {a : ℝ} (ha : 1 < a) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ torusSet a) : 0 < p 0 ^ 2 + p 1 ^ 2 := by
  have hb := (mem_torusSet_bounds hp).1; nlinarith

/-- For `1 < a`, no point on `torusSet a` lies on the `z`-axis. -/
theorem xy_ne_zero_of_mem_torusSet {a : ℝ} (ha : 1 < a) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ torusSet a) : p 0 ≠ 0 ∨ p 1 ≠ 0 := by
  by_contra! h0; have hpos := radSq_pos_of_mem_torusSet ha hp
  rw [h0.1, h0.2] at hpos; norm_num at hpos

/-- The torus surface `torusSet a` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_torusSet (a : ℝ) : IsCompact (torusSet a) := by
  refine IsCompact.of_isClosed_subset
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (a ^ 2 + 2)))
    (isClosed_singleton.preimage (MvPolynomial.continuous_evalEuclidean (torusPoly a)))
    fun p hp ↦ ?_
  have hb := mem_torusSet_bounds hp
  have hnorm_sq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (by nlinarith [hnorm_sq, hb.2.1, hb.2.2.1, hb.2.2.2])

/-- A polynomial vector field `χ` is tangent to `torusSet a` when `torusPoly a` admits a
polynomial cofactor under `χ`. -/
def IsVecFieldOnTorus (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) : Prop :=
  ∃ K : MvPolynomial (Fin 3) ℝ, MvPolynomial.HasCofactor χ (torusPoly a) K

/-- Definitional expansion of `IsVecFieldOnTorus`. -/
theorem isVecFieldOnTorus_def (a : ℝ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    IsVecFieldOnTorus a χ =
      ∃ K : MvPolynomial (Fin 3) ℝ, MvPolynomial.HasCofactor χ (torusPoly a) K := by rfl

@[simp, grind =]
theorem isVecFieldOnTorus_iff {a : ℝ} {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} :
    IsVecFieldOnTorus a χ ↔
      ∃ K : MvPolynomial (Fin 3) ℝ, MvPolynomial.HasCofactor χ (torusPoly a) K := by rfl

/-- Analytic cofactor tangency identity for `evalEuclidean (torusPoly a)` along
`realPolyVecField χ`. -/
theorem fderiv_torusPoly_realPolyVecField_of_hasCofactor {a : ℝ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {K : MvPolynomial (Fin 3) ℝ}
    (hK : MvPolynomial.HasCofactor χ (torusPoly a) K) (p : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (MvPolynomial.evalEuclidean (torusPoly a)) p (MvPolynomial.realPolyVecField χ p) =
      MvPolynomial.evalEuclidean K p * MvPolynomial.evalEuclidean (torusPoly a) p := by
  rw [MvPolynomial.fderiv_evalEuclidean_apply_realPolyVecField, MvPolynomial.hasCofactor_iff.mp hK,
    MvPolynomial.evalEuclidean_mul]

private lemma homogeneousComponent_mul_isHomogeneous_right {σ R : Type*} [CommRing R]
    (B v : MvPolynomial σ R) {k dv : ℕ} (hv : v.IsHomogeneous dv) :
    homogeneousComponent (k + dv) (B * v) = homogeneousComponent k B * v := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent B]; rw [Finset.sum_mul, map_sum]
  by_cases hk : k ∈ Finset.range (B.totalDegree + 1)
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk' ↦ absurd hk hk')]
    · exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous k B).mul hv)
    · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i B).mul hv),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · have hk_gt : B.totalDegree < k := by rw [Finset.mem_range, not_lt] at hk; omega
    rw [homogeneousComponent_eq_zero k B hk_gt, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i B).mul hv),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma homogeneousComponent_totalDegree_ne_zero {σ R : Type*} [CommRing R]
    {P : MvPolynomial σ R} (hP : P ≠ 0) : homogeneousComponent P.totalDegree P ≠ 0 := by
  classical
  intro hc0
  have hsum : P = ∑ i ∈ Finset.range P.totalDegree, homogeneousComponent i P := by
    conv_lhs => rw [← sum_homogeneousComponent P]; rw [Finset.sum_range_succ, hc0, add_zero]
  rcases Nat.eq_zero_or_pos P.totalDegree with hdeg | hdeg
  · rw [hdeg, Finset.range_zero, Finset.sum_empty] at hsum; exact hP hsum
  · have hle : P.totalDegree ≤ P.totalDegree - 1 := by
      conv_lhs => rw [hsum]
      refine totalDegree_finsetSum_le fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      exact (homogeneousComponent_isHomogeneous i P).totalDegree_le.trans (by omega)
    omega

/-- Any polynomial cofactor `K` of a polynomial vector field `χ` of degree at most `n` on
`torusSet a` has total degree at most `n - 1`. -/
theorem degree_cofactor_torusPoly_le {a : ℝ} {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    {K : MvPolynomial (Fin 3) ℝ} {n : ℕ} (hχ : MvPolynomial.vecFieldDegree χ ≤ n)
    (hcof : MvPolynomial.HasCofactor χ (torusPoly a) K) : K.totalDegree ≤ n - 1 := by
  by_cases hK0 : K = 0
  · subst hK0; simp
  set k := K.totalDegree
  let T4 : MvPolynomial (Fin 3) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ 2
  let Tlo : MvPolynomial (Fin 3) ℝ :=
    -(2 * C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)
  have hT_split : torusPoly a = T4 + Tlo := by
    rw [torusPoly_def]; simp only [T4, Tlo, map_sub, map_pow, map_one]; ring
  have hT4_hom : T4.IsHomogeneous 4 :=
    ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2 |>.add ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)).pow 2
  have hT4_ne : T4 ≠ 0 := fun h0 ↦ by
    have hev := congr_arg (eval ![1, 0, 0]) h0; simp [T4] at hev
  have hX2 : ∀ i : Fin 3, (X i ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
    fun i ↦ (totalDegree_X_pow i 2).le
  have hquad_xy : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
    (totalDegree_add _ _).trans (max_le (hX2 0) (hX2 1))
  have hTlo_deg : Tlo.totalDegree ≤ 2 := by
    have hc2 : (2 * C (a ^ 2) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 0 := by
      rw [← map_ofNat C 2, ← map_mul]; exact (totalDegree_C (2 * a ^ 2)).le
    have h1 : (-(2 * C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
      (totalDegree_neg _).le.trans ((totalDegree_mul _ _).trans (by omega))
    have h2 : (-(2 * C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 :
        MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := (totalDegree_add _ _).trans (max_le h1 (hX2 2))
    exact (totalDegree_add _ _).trans (max_le h2 (by rw [totalDegree_C]; omega))
  have hKT_ne : homogeneousComponent (k + 4) (K * torusPoly a) ≠ 0 := by
    rw [hT_split, mul_add, map_add, homogeneousComponent_mul_isHomogeneous_right K T4 hT4_hom,
      homogeneousComponent_eq_zero (k + 4) (K * Tlo) ((totalDegree_mul K Tlo).trans_lt (by omega)),
      add_zero]
    exact mul_ne_zero (homogeneousComponent_totalDegree_ne_zero hK0) hT4_ne
  have hderiv_deg : (MvPolynomial.mkDerivation ℝ χ (torusPoly a)).totalDegree ≤ n + 3 := by
    rw [mkDerivation_torusPoly]
    have h0 := (vecFieldDegree_le_iff.mp hχ) 0; have h1 := (vecFieldDegree_le_iff.mp hχ) 1
    have h2 := (vecFieldDegree_le_iff.mp hχ) 2
    have h4 : (4 : MvPolynomial (Fin 3) ℝ).totalDegree = 0 := by rw [← map_ofNat C 4, totalDegree_C]
    have h2' : (2 : MvPolynomial (Fin 3) ℝ).totalDegree = 0 := by
      rw [← map_ofNat C 2, totalDegree_C]
    set Qxy : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)
    set Lxy : MvPolynomial (Fin 3) ℝ := χ 0 * X 0 + χ 1 * X 1
    have hq_sub : Qxy.totalDegree ≤ 2 :=
      (totalDegree_sub _ _).trans (max_le hquad_xy (by rw [totalDegree_C]; omega))
    have hq_mul := totalDegree_mul (4 : MvPolynomial (Fin 3) ℝ) Qxy
    have hq : (4 * Qxy).totalDegree ≤ 2 := by omega
    have hl : Lxy.totalDegree ≤ n + 1 := (totalDegree_add _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by simp [totalDegree_X]; omega))
      ((totalDegree_mul _ _).trans (by simp [totalDegree_X]; omega)))
    have ht1_mul := totalDegree_mul (4 * Qxy) Lxy
    have ht1 : (4 * Qxy * Lxy).totalDegree ≤ n + 3 := by omega
    have h2_mul := totalDegree_mul (2 : MvPolynomial (Fin 3) ℝ) (χ 2)
    have ht2 : (2 * χ 2 * X 2).totalDegree ≤ n + 3 :=
      (totalDegree_mul _ _).trans (by simp [totalDegree_X]; omega)
    exact (totalDegree_add _ _).trans (max_le ht1 ht2)
  by_contra! hgt
  have h0 : homogeneousComponent (k + 4) (MvPolynomial.mkDerivation ℝ χ (torusPoly a)) = 0 :=
    homogeneousComponent_eq_zero (k + 4) _ (hderiv_deg.trans_lt (by omega))
  rw [MvPolynomial.hasCofactor_iff.mp hcof] at h0; exact hKT_ne h0

end TorusSurface

/-! ### 2. Pseudo-Type-`n` Vector Fields and Torus Normal Forms -/

section NormalForms

/-- A polynomial vector field `χ = (P, Q, R)` is of pseudo-type `n` (`n ≥ 1`) if `P` and `Q` are
homogeneous of degree `n`, `R = 0`, and `χ ≠ 0`. -/
def IsPseudoType (n : ℕ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) : Prop :=
  1 ≤ n ∧ (χ 0).IsHomogeneous n ∧ (χ 1).IsHomogeneous n ∧ χ 2 = 0 ∧ χ ≠ 0

/-- Definitional expansion of `IsPseudoType`. -/
theorem isPseudoType_def (n : ℕ) (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    IsPseudoType n χ =
      (1 ≤ n ∧ (χ 0).IsHomogeneous n ∧ (χ 1).IsHomogeneous n ∧ χ 2 = 0 ∧ χ ≠ 0) := by rfl

@[simp, grind =]
theorem isPseudoType_iff {n : ℕ} {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} :
    IsPseudoType n χ ↔
      1 ≤ n ∧ (χ 0).IsHomogeneous n ∧ (χ 1).IsHomogeneous n ∧ χ 2 = 0 ∧ χ ≠ 0 := by rfl

/-- Every pseudo-type-`n` vector field has vector-field degree equal to `n`. -/
theorem IsPseudoType.vecFieldDegree_eq {n : ℕ} {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (h : IsPseudoType n χ) : MvPolynomial.vecFieldDegree χ = n := by
  obtain ⟨_, h0, h1, h2, hne⟩ := isPseudoType_iff.mp h
  have hle : MvPolynomial.vecFieldDegree χ ≤ n := by
    rw [vecFieldDegree_le_iff]; intro i; fin_cases i
    · exact h0.totalDegree_le
    · exact h1.totalDegree_le
    · simp [h2]
  have hex : χ 0 ≠ 0 ∨ χ 1 ≠ 0 := by
    by_contra! h01; apply hne; ext i; fin_cases i <;> simp [h01.1, h01.2, h2]
  refine le_antisymm hle ?_
  rcases hex with hc0 | hc1
  · simpa [h0.totalDegree hc0] using totalDegree_le_vecFieldDegree χ 0
  · simpa [h1.totalDegree hc1] using totalDegree_le_vecFieldDegree χ 1

/-- General cubic vector field normal form on `torusSet a` parameterized by `(f, K', β, γ)`. -/
noncomputable def cubicTorusField (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![C (1 / 4 : ℝ) * (K' * X 2) * X 0 + f * X 1 + C β * X 2,
    C (1 / 4 : ℝ) * (K' * X 2) * X 1 - f * X 0 + C γ * X 2,
    C (1 / 2 : ℝ) * K' * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) -
      2 * (C β * X 0 + C γ * X 1) * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2))]

/-- Definitional expansion of `cubicTorusField`. -/
theorem cubicTorusField_def (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ) :
    cubicTorusField a f K' β γ =
      ![C (1 / 4 : ℝ) * (K' * X 2) * X 0 + f * X 1 + C β * X 2,
        C (1 / 4 : ℝ) * (K' * X 2) * X 1 - f * X 0 + C γ * X 2,
        C (1 / 2 : ℝ) * K' * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) -
          2 * (C β * X 0 + C γ * X 1) * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2))] := by rfl

@[simp, grind =]
theorem cubicTorusField_zero (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ) :
    cubicTorusField a f K' β γ 0 =
      C (1 / 4 : ℝ) * (K' * X 2) * X 0 + f * X 1 + C β * X 2 := by rfl

@[simp, grind =]
theorem cubicTorusField_one (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ) :
    cubicTorusField a f K' β γ 1 =
      C (1 / 4 : ℝ) * (K' * X 2) * X 1 - f * X 0 + C γ * X 2 := by rfl

@[simp, grind =]
theorem cubicTorusField_two (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ) :
    cubicTorusField a f K' β γ 2 =
      C (1 / 2 : ℝ) * K' * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) -
        2 * (C β * X 0 + C γ * X 1) * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) := by rfl

/-- Every `cubicTorusField a f K' β γ` has cofactor `K' * X 2` on `torusPoly a`. -/
theorem hasCofactor_cubicTorusField (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ) :
    MvPolynomial.HasCofactor (cubicTorusField a f K' β γ) (torusPoly a) (K' * X 2) := by
  rw [MvPolynomial.hasCofactor_iff, mkDerivation_torusPoly, torusPoly_def]
  simp only [cubicTorusField_zero, cubicTorusField_one, cubicTorusField_two]
  have h4 : (4 : MvPolynomial (Fin 3) ℝ) * C (1 / 4 : ℝ) = 1 := by
    rw [← map_ofNat C 4, ← map_mul]; norm_num
  have h2 : (2 : MvPolynomial (Fin 3) ℝ) * C (1 / 2 : ℝ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have ha : C (a ^ 2) ^ 2 - (1 : MvPolynomial (Fin 3) ℝ) = C (a ^ 4 - 1) := by
    rw [← map_pow, ← C_1]; change C ((a ^ 2) ^ 2) - C (1 : ℝ) = C (a ^ 4 - 1)
    rw [← map_sub]; congr 1; ring
  calc
    4 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) *
        ((C (1 / 4 : ℝ) * (K' * X 2) * X 0 + f * X 1 + C β * X 2) * X 0 +
          (C (1 / 4 : ℝ) * (K' * X 2) * X 1 - f * X 0 + C γ * X 2) * X 1) +
        2 * (C (1 / 2 : ℝ) * K' *
            (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) -
          2 * (C β * X 0 + C γ * X 1) * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2))) * X 2
      = (4 * C (1 / 4 : ℝ)) * (K' * X 2) * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) *
            (X 0 ^ 2 + X 1 ^ 2) +
          (2 * C (1 / 2 : ℝ)) * (K' * X 2) *
            (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) := by ring
    _ = K' * X 2 * ((X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * (X 0 ^ 2 + X 1 ^ 2) -
          C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2) + X 2 ^ 2 + C (a ^ 4 - 1)) := by rw [h4, h2]; ring
    _ = K' * X 2 * ((X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) ^ 2 + X 2 ^ 2 - 1) := by rw [← ha]; ring

/-- Every `cubicTorusField` is a vector field on `torusSet a`. -/
theorem isVecFieldOnTorus_cubicTorusField (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ) :
    IsVecFieldOnTorus a (cubicTorusField a f K' β γ) :=
  ⟨K' * X 2, hasCofactor_cubicTorusField a f K' β γ⟩

/-- Cubic Kolmogorov vector field normal form on `torusSet a`. -/
noncomputable def cubicKolmogorovTorusField (a c₁ c₂ : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![C (1 / 4 : ℝ) * (C c₂ * X 2 ^ 2) * X 0 + C c₁ * X 0 * X 1 ^ 2,
    C (1 / 4 : ℝ) * (C c₂ * X 2 ^ 2) * X 1 - C c₁ * X 0 ^ 2 * X 1,
    C (c₂ / 2 : ℝ) * X 2 * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))]

/-- Definitional expansion of `cubicKolmogorovTorusField`. -/
theorem cubicKolmogorovTorusField_def (a c₁ c₂ : ℝ) :
    cubicKolmogorovTorusField a c₁ c₂ =
      ![C (1 / 4 : ℝ) * (C c₂ * X 2 ^ 2) * X 0 + C c₁ * X 0 * X 1 ^ 2,
        C (1 / 4 : ℝ) * (C c₂ * X 2 ^ 2) * X 1 - C c₁ * X 0 ^ 2 * X 1,
        C (c₂ / 2 : ℝ) * X 2 * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))] :=
  by rfl

@[simp, grind =]
theorem cubicKolmogorovTorusField_zero (a c₁ c₂ : ℝ) :
    cubicKolmogorovTorusField a c₁ c₂ 0 =
      C (1 / 4 : ℝ) * (C c₂ * X 2 ^ 2) * X 0 + C c₁ * X 0 * X 1 ^ 2 := by rfl

@[simp, grind =]
theorem cubicKolmogorovTorusField_one (a c₁ c₂ : ℝ) :
    cubicKolmogorovTorusField a c₁ c₂ 1 =
      C (1 / 4 : ℝ) * (C c₂ * X 2 ^ 2) * X 1 - C c₁ * X 0 ^ 2 * X 1 := by rfl

@[simp, grind =]
theorem cubicKolmogorovTorusField_two (a c₁ c₂ : ℝ) :
    cubicKolmogorovTorusField a c₁ c₂ 2 =
      C (c₂ / 2 : ℝ) * X 2 * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) :=
  by rfl

/-- `cubicKolmogorovTorusField` is an instance of `cubicTorusField`. -/
theorem cubicKolmogorovTorusField_eq_cubicTorusField (a c₁ c₂ : ℝ) :
    cubicKolmogorovTorusField a c₁ c₂ =
      cubicTorusField a (C c₁ * X 0 * X 1) (C c₂ * X 2) 0 0 := by
  funext i
  have hc : (C (1 / 2 : ℝ) * C c₂ : MvPolynomial (Fin 3) ℝ) = C (c₂ / 2 : ℝ) := by
    rw [← map_mul]; congr 1; ring
  fin_cases i <;> dsimp
  · rw [cubicKolmogorovTorusField_zero, cubicTorusField_zero, map_zero, zero_mul, add_zero]; ring
  · rw [cubicKolmogorovTorusField_one, cubicTorusField_one, map_zero, zero_mul, add_zero]; ring
  · rw [cubicKolmogorovTorusField_two, cubicTorusField_two, map_zero, zero_mul, zero_add, zero_mul,
      mul_zero, zero_mul, sub_zero, ← mul_assoc, hc]

/-- Quadratic vector field normal form on `torusSet a`. -/
noncomputable def quadTorusField (a α : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![C (α / 4 : ℝ) * X 0 * X 2 + f * X 1,
    C (α / 4 : ℝ) * X 1 * X 2 - f * X 0,
    C (α / 2 : ℝ) * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))]

/-- Definitional expansion of `quadTorusField`. -/
theorem quadTorusField_def (a α : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    quadTorusField a α f =
      ![C (α / 4 : ℝ) * X 0 * X 2 + f * X 1,
        C (α / 4 : ℝ) * X 1 * X 2 - f * X 0,
        C (α / 2 : ℝ) * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))] := by rfl

@[simp, grind =]
theorem quadTorusField_zero (a α : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    quadTorusField a α f 0 = C (α / 4 : ℝ) * X 0 * X 2 + f * X 1 := by rfl

@[simp, grind =]
theorem quadTorusField_one (a α : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    quadTorusField a α f 1 = C (α / 4 : ℝ) * X 1 * X 2 - f * X 0 := by rfl

@[simp, grind =]
theorem quadTorusField_two (a α : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    quadTorusField a α f 2 =
      C (α / 2 : ℝ) * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) := by rfl

/-- `quadTorusField` is an instance of `cubicTorusField`. -/
theorem quadTorusField_eq_cubicTorusField (a α : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
    quadTorusField a α f = cubicTorusField a f (C α) 0 0 := by
  funext i
  have h4 : (C (1 / 4 : ℝ) * C α : MvPolynomial (Fin 3) ℝ) = C (α / 4 : ℝ) := by
    rw [← map_mul]; congr 1; ring
  have h2 : (C (1 / 2 : ℝ) * C α : MvPolynomial (Fin 3) ℝ) = C (α / 2 : ℝ) := by
    rw [← map_mul]; congr 1; ring
  fin_cases i <;> dsimp
  · rw [quadTorusField_zero, cubicTorusField_zero, map_zero, zero_mul, add_zero]
    linear_combination -(X 2 * X 0) * h4
  · rw [quadTorusField_one, cubicTorusField_one, map_zero, zero_mul, add_zero]
    linear_combination -(X 2 * X 1) * h4
  · rw [quadTorusField_two, cubicTorusField_two, map_zero, zero_mul, zero_add, zero_mul,
      mul_zero, zero_mul, sub_zero, h2]

/-- Cubic vector field normal form on `torusSet a` admitting two invariant parallel planes. -/
noncomputable def twoParallelCubicField (a : ℝ) (f : MvPolynomial (Fin 3) ℝ) (p q : ℝ) :
    Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![C (1 / 2 : ℝ) * X 0 * X 2 * (C p * X 0 + C q * X 1) + f * X 1 - C (a ^ 2 * p / 2) * X 2,
    C (1 / 2 : ℝ) * X 1 * X 2 * (C p * X 0 + C q * X 1) - f * X 0 - C (a ^ 2 * q / 2) * X 2,
    (C p * X 0 + C q * X 1) * (X 2 ^ 2 - 1)]

/-- Definitional expansion of `twoParallelCubicField`. -/
theorem twoParallelCubicField_def (a : ℝ) (f : MvPolynomial (Fin 3) ℝ) (p q : ℝ) :
    twoParallelCubicField a f p q =
      ![C (1 / 2 : ℝ) * X 0 * X 2 * (C p * X 0 + C q * X 1) + f * X 1 - C (a ^ 2 * p / 2) * X 2,
        C (1 / 2 : ℝ) * X 1 * X 2 * (C p * X 0 + C q * X 1) - f * X 0 - C (a ^ 2 * q / 2) * X 2,
        (C p * X 0 + C q * X 1) * (X 2 ^ 2 - 1)] := by rfl

@[simp, grind =]
theorem twoParallelCubicField_zero (a : ℝ) (f : MvPolynomial (Fin 3) ℝ) (p q : ℝ) :
    twoParallelCubicField a f p q 0 =
      C (1 / 2 : ℝ) * X 0 * X 2 * (C p * X 0 + C q * X 1) + f * X 1 - C (a ^ 2 * p / 2) * X 2 :=
  by rfl

@[simp, grind =]
theorem twoParallelCubicField_one (a : ℝ) (f : MvPolynomial (Fin 3) ℝ) (p q : ℝ) :
    twoParallelCubicField a f p q 1 =
      C (1 / 2 : ℝ) * X 1 * X 2 * (C p * X 0 + C q * X 1) - f * X 0 - C (a ^ 2 * q / 2) * X 2 :=
  by rfl

@[simp, grind =]
theorem twoParallelCubicField_two (a : ℝ) (f : MvPolynomial (Fin 3) ℝ) (p q : ℝ) :
    twoParallelCubicField a f p q 2 = (C p * X 0 + C q * X 1) * (X 2 ^ 2 - 1) := by rfl

/-- `twoParallelCubicField` is an instance of `cubicTorusField`. -/
theorem twoParallelCubicField_eq_cubicTorusField (a : ℝ) (f : MvPolynomial (Fin 3) ℝ) (p q : ℝ) :
    twoParallelCubicField a f p q =
      cubicTorusField a f (2 * (C p * X 0 + C q * X 1)) (-(a ^ 2 * p / 2)) (-(a ^ 2 * q / 2)) := by
  funext i
  have h14 : (C (1 / 4 : ℝ) * 2 : MvPolynomial (Fin 3) ℝ) = C (1 / 2 : ℝ) := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have h12 : (C (1 / 2 : ℝ) * 2 : MvPolynomial (Fin 3) ℝ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hp : (2 * C (-(a ^ 2 * p / 2)) : MvPolynomial (Fin 3) ℝ) = -C (a ^ 2) * C p := by
    rw [← map_ofNat C 2, ← map_mul, ← map_neg, ← map_mul]; congr 1; ring
  have hq : (2 * C (-(a ^ 2 * q / 2)) : MvPolynomial (Fin 3) ℝ) = -C (a ^ 2) * C q := by
    rw [← map_ofNat C 2, ← map_mul, ← map_neg, ← map_mul]; congr 1; ring
  have ha : (C (a ^ 4 - 1) : MvPolynomial (Fin 3) ℝ) = C (a ^ 2) ^ 2 - 1 := by
    rw [← map_pow, ← C_1]; change C (a ^ 4 - 1) = C ((a ^ 2) ^ 2) - C (1 : ℝ)
    rw [← map_sub]; congr 1; ring
  fin_cases i <;> dsimp
  · rw [twoParallelCubicField_zero, cubicTorusField_zero, map_neg]
    linear_combination -(X 0 * X 2 * (C p * X 0 + C q * X 1)) * h14
  · rw [twoParallelCubicField_one, cubicTorusField_one, map_neg]
    linear_combination -(X 1 * X 2 * (C p * X 0 + C q * X 1)) * h14
  · rw [twoParallelCubicField_two, cubicTorusField_two]
    linear_combination
      -((C p * X 0 + C q * X 1) * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))) *
        h12 - (C p * X 0 + C q * X 1) * ha +
      (X 0 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2))) * hp +
      (X 1 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2))) * hq

end NormalForms

end Papers.arxiv_2401_07843
