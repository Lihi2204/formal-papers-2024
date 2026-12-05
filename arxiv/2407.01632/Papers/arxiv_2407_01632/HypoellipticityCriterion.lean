module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. P. Burskii, "On differential operators
   and linear differential equations on torus", arXiv:2407.01632,
   https://arxiv.org/abs/2407.01632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01632.FunctionSpaces
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Group.Quotient

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.PSeries
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Real.Irrational

/-!
# Hypoellipticity Criterion on the 2-Torus and Rational-Approximation Equivalence

Formalizes under standard Lean axioms the core torus hypoellipticity framework for homogeneous
differential operators $P(-i\partial_1, -i\partial_2)$ on $\mathbb{T}^2$: quotient and zero-mean
Sobolev spaces, the frequency lower-bound criterion (`lemma1_hypoelliptic_iff`), the plane-vs.-torus
comparison (`HasPlaneHypoellipticLowerBound.isTorusHypoelliptic`,
`isTorusHypoelliptic_sub_two_sq`), and the repaired rational-approximation criterion
(`prop6_unamended_counterexample`, `prop6_hypoelliptic_iff`).

## Main declarations

* `Papers.«arxiv-2407.01632».IsTorusHypoelliptic`, `Papers.«arxiv-2407.01632».constSubmodule`,
  `Papers.«arxiv-2407.01632».zeroMeanSubmodule`, `Papers.«arxiv-2407.01632».ZeroMeanSobolev`,
  `Papers.«arxiv-2407.01632».RealSobolevQuot`,
  `Papers.«arxiv-2407.01632».realSobolevQuotEquivZeroMean`,
  `Papers.«arxiv-2407.01632».zeroMeanToLower`,
  `Papers.«arxiv-2407.01632».polyOpZeroMeanCLM`, `Papers.«arxiv-2407.01632».polyOpQuotCLM`:
  torus hypoellipticity and Sobolev quotients modulo constants.
* `Papers.«arxiv-2407.01632».lemma1_hypoelliptic_iff`,
  `Papers.«arxiv-2407.01632».lemma1_hypoelliptic_iff_strict`,
  `Papers.«arxiv-2407.01632».eval_ne_zero_of_isTorusHypoelliptic`,
  `Papers.«arxiv-2407.01632».rpow_freqSq_comparable`: frequency lower-bound criterion.
* `Papers.«arxiv-2407.01632».HasPlaneHypoellipticLowerBound`,
  `Papers.«arxiv-2407.01632».HasPlaneHypoellipticLowerBound.isTorusHypoelliptic`,
  `Papers.«arxiv-2407.01632».not_hasPlaneHypoellipticLowerBound_sub_two_sq`,
  `Papers.«arxiv-2407.01632».isTorusHypoelliptic_sub_two_sq`: plane vs. torus comparison.
* `Papers.«arxiv-2407.01632».slicePoly`, `Papers.«arxiv-2407.01632».slicePolyRat`,
  `Papers.«arxiv-2407.01632».IsRealRoot`, `Papers.«arxiv-2407.01632».maxRealRootMultiplicity`,
  `Papers.«arxiv-2407.01632».maxRealRootMultiplicity_le_one_of_nodup`,
  `Papers.«arxiv-2407.01632».prop6_unamended_counterexample`,
  `Papers.«arxiv-2407.01632».lowerBound_of_root_diophantine`,
  `Papers.«arxiv-2407.01632».prop6_hypoelliptic_iff`,
  `Papers.«arxiv-2407.01632».prop6_hypoelliptic_iff_rat`,
  `Papers.«arxiv-2407.01632».prop6_hypoelliptic_iff_strict`: repaired rational-approximation
  criterion and quantitative multiplicity-dependent lower bound.

## Source correspondence

* `main.tex` (Section 3, lines 517–650): `\label{Lem1}`,
  plane-vs.-torus comparison (lines 586–595), and `\label{St6}` (where `prop6_hypoelliptic_iff`
  adds the omitted $P(1, 0) \neq 0$ condition, and `prop6_unamended_counterexample` refutes the
  unamended root-only claim via $P = X_1^2$).
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate InnerProductSpace Nat

namespace Papers.arxiv_2407_01632

/-- Coordinate-sum identity `d 0 + d 1 = p` for any monomial in the support of a homogeneous
bivariate polynomial of degree `p`. -/
theorem deg_eq_of_isHomogeneous {R : Type*} [CommRing R] {P : MvPolynomial (Fin 2) R}
    {p : ℕ} (hP : P.IsHomogeneous p) {d : Fin 2 →₀ ℕ} (hd : d ∈ P.support) : d 0 + d 1 = p := by
  simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using
    hP (MvPolynomial.mem_support_iff.1 hd)

private abbrev evZ (P : MvPolynomial (Fin 2) ℂ) (n : Fin 2 → ℤ) : ℂ :=
  MvPolynomial.eval (fun i ↦ (n i : ℂ)) P

private theorem finset_pos_min {α : Type*} (S : Finset α) (f : α → ℝ)
    (hf : ∀ a ∈ S, 0 < f a) : ∃ c > (0 : ℝ), c ≤ 1 ∧ ∀ a ∈ S, c ≤ f a := by
  classical
  let V := insert (1 : ℝ) (S.attach.image fun a ↦ f a.1)
  refine ⟨V.min' (Finset.insert_nonempty _ _), (Finset.lt_min'_iff _ _).2 fun y hy ↦ ?_,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), fun a ha ↦ Finset.min'_le _ _
      (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨⟨a, ha⟩, Finset.mem_attach _ _, rfl⟩))⟩
  rcases Finset.mem_insert.1 hy with rfl | hy'
  · exact zero_lt_one
  · rcases Finset.mem_image.1 hy' with ⟨⟨a, ha⟩, _, rfl⟩; exact hf a ha

private theorem finset_nonneg_max {α : Type*} (S : Finset α) (f : α → ℝ) :
    ∃ M ≥ (0 : ℝ), ∀ a ∈ S, f a ≤ M := by
  classical
  let V := insert (0 : ℝ) (S.image f)
  exact ⟨V.max' (Finset.insert_nonempty _ _), Finset.le_max' _ _ (Finset.mem_insert_self _ _),
    fun a ha ↦ Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem f ha))⟩

/-! ### 1. Torus Hypoellipticity and Quotient by Constants -/
section HypoellipticityAndQuotient

/-- Periodic distribution hypoellipticity on the 2-torus. -/
def IsTorusHypoelliptic (P : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ u : FormalSeries, MemHNegInfty u → MemHInfty (polyOp P u) → MemHInfty u

/-- Definitional characterization of `IsTorusHypoelliptic`. -/
theorem isTorusHypoelliptic_def (P : MvPolynomial (Fin 2) ℂ) :
    IsTorusHypoelliptic P ↔
      ∀ u : FormalSeries, MemHNegInfty u → MemHInfty (polyOp P u) → MemHInfty u := by rfl

/-- One-dimensional subspace of constant functions in `RealSobolev m`. -/
def constSubmodule (m : ℝ) : Submodule ℂ (RealSobolev m) :=
  Submodule.span ℂ {RealSobolev.monomial m 0}

/-- Membership in `constSubmodule m` means being a scalar multiple of `RealSobolev.monomial m 0`.
-/
theorem mem_constSubmodule_iff (m : ℝ) (u : RealSobolev m) :
    u ∈ constSubmodule m ↔ ∃ c : ℂ, u = c • RealSobolev.monomial m 0 := by
  simp [constSubmodule, Submodule.mem_span_singleton, eq_comm]

/-- A Sobolev element belongs to `constSubmodule m` iff all nonzero Fourier modes vanish. -/
theorem mem_constSubmodule_iff_coeff (m : ℝ) (u : RealSobolev m) :
    u ∈ constSubmodule m ↔ ∀ k : Fin 2 → ℤ, k ≠ 0 → u.coeff k = 0 := by
  rw [mem_constSubmodule_iff]
  refine ⟨fun ⟨c, hc⟩ k hk ↦ by simp [hc, RealSobolev.coeff_monomial, Pi.single_eq_of_ne hk],
    fun hk ↦ ⟨u.coeff 0, RealSobolev.ext (funext fun j ↦ by
      by_cases hj : j = 0 <;> simp [hj, hk, RealSobolev.coeff_monomial])⟩⟩

/-- The subspace of constants `constSubmodule m` is closed in `RealSobolev m`. -/
theorem isClosed_constSubmodule (m : ℝ) : IsClosed (constSubmodule m : Set (RealSobolev m)) := by
  have hEq : (constSubmodule m : Set (RealSobolev m)) =
      ⋂ k : {k : Fin 2 → ℤ // k ≠ 0}, ((RealSobolev.coeffCLM m k.1).ker : Set (RealSobolev m)) := by
    ext u; simp only [SetLike.mem_coe, mem_constSubmodule_iff_coeff, Set.mem_iInter,
      LinearMap.mem_ker, ContinuousLinearMap.coe_coe, RealSobolev.coeffCLM_apply]
    exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩
  rw [hEq]; exact isClosed_iInter fun k ↦ (RealSobolev.coeffCLM m k.1).isClosed_ker

/-- Closed submodule of zero-mean Sobolev functions `u ∈ RealSobolev m` with `u.coeff 0 = 0`. -/
def zeroMeanSubmodule (m : ℝ) : Submodule ℂ (RealSobolev m) := (RealSobolev.coeffCLM m 0).ker

/-- Membership in `zeroMeanSubmodule m` means vanishing of the zeroth Fourier coefficient. -/
@[simp] theorem mem_zeroMeanSubmodule_iff (m : ℝ) (u : RealSobolev m) :
    u ∈ zeroMeanSubmodule m ↔ u.coeff 0 = 0 := by simp [zeroMeanSubmodule]

/-- `zeroMeanSubmodule m` is a closed subspace of `RealSobolev m`. -/
theorem isClosed_zeroMeanSubmodule (m : ℝ) : IsClosed (zeroMeanSubmodule m : Set (RealSobolev m)) :=
  (RealSobolev.coeffCLM m 0).isClosed_ker

/-- The orthogonal complement of `constSubmodule m` is `zeroMeanSubmodule m`. -/
theorem orthogonal_constSubmodule (m : ℝ) : (constSubmodule m)ᗮ = zeroMeanSubmodule m := by
  ext u; rw [constSubmodule, Submodule.mem_orthogonal_singleton_iff_inner_right,
    RealSobolev.inner_monomial_left, oneAddFreqSq_zero, Real.one_rpow, Complex.ofReal_one,
    one_mul, mem_zeroMeanSubmodule_iff]

/-- Zero-mean periodic Sobolev Hilbert space `H_0^m(𝕋²) = {u ∈ RealSobolev m | u.coeff 0 = 0}`.
-/
abbrev ZeroMeanSobolev (m : ℝ) : Type := ↥(zeroMeanSubmodule m)

instance instCompleteSpaceZeroMeanSobolev (m : ℝ) : CompleteSpace (ZeroMeanSobolev m) :=
  (isClosed_zeroMeanSubmodule m).completeSpace_coe

/-- Quotient Hilbert space `RealSobolev m ⧸ constSubmodule m` modulo constant functions. -/
abbrev RealSobolevQuot (m : ℝ) : Type := RealSobolev m ⧸ constSubmodule m

instance instNormedAddCommGroupRealSobolevQuot (m : ℝ) :
    NormedAddCommGroup (RealSobolevQuot m) :=
  let _ : IsClosed (constSubmodule m : Set (RealSobolev m)) := isClosed_constSubmodule m
  inferInstance

instance instCompleteSpaceRealSobolevQuot (m : ℝ) : CompleteSpace (RealSobolevQuot m) :=
  Submodule.Quotient.completeSpace (constSubmodule m)

/-- The orthogonal complement of `zeroMeanSubmodule m` is `constSubmodule m`. -/
theorem orthogonal_zeroMeanSubmodule (m : ℝ) : (zeroMeanSubmodule m)ᗮ = constSubmodule m := by
  have hc := (isClosed_constSubmodule m).completeSpace_coe
  have := Submodule.HasOrthogonalProjection.ofCompleteSpace (constSubmodule m)
  rw [← orthogonal_constSubmodule m, Submodule.orthogonal_orthogonal]

private def zeroMeanProjLin (m : ℝ) : RealSobolev m →ₗ[ℂ] ZeroMeanSobolev m where
  toFun u := ⟨u - u.coeff 0 • RealSobolev.monomial m 0,
    by simp [RealSobolev.coeff_monomial, Pi.single_eq_same]⟩
  map_add' _ _ := by
    apply Subtype.ext; apply RealSobolev.ext; ext _; simp [RealSobolev.coeff_monomial]; ring
  map_smul' _ _ := by
    apply Subtype.ext; apply RealSobolev.ext; ext _; simp [RealSobolev.coeff_monomial]; ring

private theorem ker_zeroMeanProjLin (m : ℝ) :
    LinearMap.ker (zeroMeanProjLin m) = constSubmodule m := by
  ext u; rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.coe_zero]
  change u - u.coeff 0 • RealSobolev.monomial m 0 = 0 ↔ u ∈ constSubmodule m
  rw [sub_eq_zero, mem_constSubmodule_iff]; refine ⟨fun h ↦ ⟨u.coeff 0, h⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have h0 : u.coeff 0 = c := by
    have h1 := congrArg (fun x : RealSobolev m ↦ x.coeff 0) hc
    simpa [RealSobolev.coeff_monomial, Pi.single_eq_same] using h1
  rwa [h0]

private theorem norm_zeroMeanProjLin_eq_infDist (m : ℝ) (u : RealSobolev m) :
    ‖zeroMeanProjLin m u‖ = Metric.infDist u (constSubmodule m : Set (RealSobolev m)) := by
  let p := zeroMeanProjLin m u
  refine le_antisymm ?_ ((Metric.infDist_le_dist_of_mem
    ((mem_constSubmodule_iff m _).2 ⟨u.coeff 0, rfl⟩)).trans_eq (by rw [dist_eq_norm]; rfl))
  refine (Metric.le_infDist ⟨0, (constSubmodule m).zero_mem⟩).2 fun w hw ↦ ?_
  obtain ⟨c, rfl⟩ := (mem_constSubmodule_iff m w).1 hw; rw [dist_eq_norm]
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _)
    (hasSum_le (fun k ↦ ?_) (RealSobolev.hasSum_norm_sq p.1)
      (RealSobolev.hasSum_norm_sq (u - c • RealSobolev.monomial m 0)))
  by_cases hk : k = 0
  · subst hk; rw [(mem_zeroMeanSubmodule_iff m p.1).1 p.2, norm_zero, sq, mul_zero, mul_zero]
    exact mul_nonneg (oneAddFreqSq_rpow_pos m 0).le (sq_nonneg _)
  · simp [p, zeroMeanProjLin, RealSobolev.coeff_monomial, Pi.single_eq_of_ne hk]

/-- Canonical isometric isomorphism `RealSobolevQuot m ≃ₗᵢ[ℂ] ZeroMeanSobolev m`. -/
def realSobolevQuotEquivZeroMean (m : ℝ) : RealSobolevQuot m ≃ₗᵢ[ℂ] ZeroMeanSobolev m :=
  let lift := Submodule.liftQ (constSubmodule m) (zeroMeanProjLin m) (ker_zeroMeanProjLin m).ge
  { toLinearEquiv := LinearEquiv.ofBijective lift
      ⟨fun x y hxy ↦ by
        rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩
        rcases Submodule.Quotient.mk_surjective _ y with ⟨v, rfl⟩
        rw [Submodule.Quotient.eq, ← ker_zeroMeanProjLin m, LinearMap.mem_ker, map_sub, sub_eq_zero]
        exact hxy,
       fun v ↦ ⟨Submodule.Quotient.mk v.1, by
         apply Subtype.ext; apply RealSobolev.ext
         simp [lift, zeroMeanProjLin, (mem_zeroMeanSubmodule_iff m v.1).1 v.2]⟩⟩
    norm_map' := fun x ↦ by
      rcases Submodule.Quotient.mk_surjective _ x with ⟨u, rfl⟩
      change ‖zeroMeanProjLin m u‖ = ‖(Submodule.Quotient.mk u : RealSobolevQuot m)‖
      rw [norm_zeroMeanProjLin_eq_infDist]
      change _ = ‖QuotientAddGroup.mk' (constSubmodule m).toAddSubgroup u‖
      rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.norm_mk]; rfl }

/-- Evaluation of `realSobolevQuotEquivZeroMean` on `Submodule.Quotient.mk u`. -/
@[simp] theorem realSobolevQuotEquivZeroMean_mk_coeff (m : ℝ) (u : RealSobolev m)
    (k : Fin 2 → ℤ) :
    (realSobolevQuotEquivZeroMean m (Submodule.Quotient.mk u)).1.coeff k =
      if k = 0 then 0 else u.coeff k := by
  change (zeroMeanProjLin m u).1.coeff k = if k = 0 then 0 else u.coeff k
  by_cases hk : k = 0
  · subst hk; simp [zeroMeanProjLin, RealSobolev.coeff_monomial, Pi.single_eq_same]
  · simp [zeroMeanProjLin, RealSobolev.coeff_monomial, hk]

/-- Inverse evaluation of `realSobolevQuotEquivZeroMean` on `v : ZeroMeanSobolev m`. -/
@[simp] theorem realSobolevQuotEquivZeroMean_symm_apply (m : ℝ) (v : ZeroMeanSobolev m) :
    (realSobolevQuotEquivZeroMean m).symm v = Submodule.Quotient.mk v.1 := by
  apply (realSobolevQuotEquivZeroMean m).injective; rw [LinearIsometryEquiv.apply_symm_apply]
  apply Subtype.ext; apply RealSobolev.ext; ext k; rw [realSobolevQuotEquivZeroMean_mk_coeff]
  by_cases hk : k = 0 <;> simp [hk, (mem_zeroMeanSubmodule_iff m v.1).1 v.2]

/-- Continuous complex-linear inclusion `ZeroMeanSobolev s₂ →L[ℂ] ZeroMeanSobolev s₁`. -/
def zeroMeanToLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) : ZeroMeanSobolev s₂ →L[ℂ] ZeroMeanSobolev s₁ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨RealSobolev.toLower h u.1, by
        rw [mem_zeroMeanSubmodule_iff, RealSobolev.coeff_toLower]
        exact (mem_zeroMeanSubmodule_iff s₂ u.1).1 u.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (RealSobolev.ext (funext fun _ ↦ by
        simp [RealSobolev.coeff_toLower]))
      map_smul' := fun _ _ ↦ Subtype.ext (RealSobolev.ext (funext fun _ ↦ by
        simp [RealSobolev.coeff_toLower])) }
    1 (fun u ↦ by rw [one_mul]; exact RealSobolev.norm_toLower_le h u.1)

/-- Coefficients of `zeroMeanToLower`. -/
@[simp] theorem coeff_zeroMeanToLower {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : ZeroMeanSobolev s₂) :
    (zeroMeanToLower h u).1.coeff = u.1.coeff := by
  ext k; simp [zeroMeanToLower, RealSobolev.coeff_toLower]

/-- Homogeneous polynomial differential operator `ZeroMeanSobolev m →L[ℂ] ZeroMeanSobolev (m-p)`.
-/
def polyOpZeroMeanCLM (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p) (m : ℝ) :
    ZeroMeanSobolev m →L[ℂ] ZeroMeanSobolev (m - p) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨polyOpCLM P p hP m u.1, by
        rw [mem_zeroMeanSubmodule_iff, coeff_polyOpCLM, polyOp_apply,
          (mem_zeroMeanSubmodule_iff m u.1).1 u.2, mul_zero]⟩
      map_add' := fun u v ↦ Subtype.ext (map_add (polyOpCLM P p hP m) u.1 v.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul (polyOpCLM P p hP m) c u.1) }
    (∑ d ∈ P.support, ‖P.coeff d‖) (fun u ↦ norm_polyOpCLM_le P p hP m u.1)

/-- Coefficients of `polyOpZeroMeanCLM`. -/
@[simp] theorem coeff_polyOpZeroMeanCLM (P : MvPolynomial (Fin 2) ℂ) (p : ℕ)
    (hP : P.IsHomogeneous p) (m : ℝ) (u : ZeroMeanSobolev m) :
    (polyOpZeroMeanCLM P p hP m u).1.coeff = polyOp P u.1.coeff := by
  ext k; change ((polyOpCLM P p hP m) u.1).coeff k = polyOp P u.1.coeff k
  rw [coeff_polyOpCLM, polyOp_apply]

/-- Scaling homogeneity identity `P(c * x) = c^p * P(x)` for a homogeneous polynomial `P` of
degree `p`. -/
theorem eval_smul_of_isHomogeneous {R : Type*} [CommRing R] {P : MvPolynomial (Fin 2) R}
    {p : ℕ} (hP : P.IsHomogeneous p) (c : R) (x : Fin 2 → R) :
    MvPolynomial.eval (fun i ↦ c * x i) P = c ^ p * MvPolynomial.eval x P := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [map_sum, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_two, mul_pow, mul_pow, ← deg_eq_of_isHomogeneous hP hd,
    pow_add]; ring

private theorem eval_zero_of_isHomogeneous {R : Type*} [CommRing R] {P : MvPolynomial (Fin 2) R}
    {p : ℕ} (hp : 1 ≤ p) (hP : P.IsHomogeneous p) : MvPolynomial.eval (fun _ ↦ (0 : R)) P = 0 := by
  simpa only [zero_mul, zero_pow (by omega : p ≠ 0)] using
    eval_smul_of_isHomogeneous hP (0 : R) (fun _ ↦ 0)

/-- Homogeneous polynomial differential operator `RealSobolevQuot m →L[ℂ] RealSobolevQuot (m-p)`.
-/
def polyOpQuotCLM (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p) (m : ℝ) :
    RealSobolevQuot m →L[ℂ] RealSobolevQuot (m - p) :=
  ((realSobolevQuotEquivZeroMean (m - p)).symm :
      ZeroMeanSobolev (m - p) →L[ℂ] RealSobolevQuot (m - p)) ∘L
    polyOpZeroMeanCLM P p hP m ∘L
    ((realSobolevQuotEquivZeroMean m) : RealSobolevQuot m →L[ℂ] ZeroMeanSobolev m)

/-- Intertwining between `realSobolevQuotEquivZeroMean` and `polyOpQuotCLM`. -/
@[simp] theorem realSobolevQuotEquivZeroMean_polyOpQuotCLM (P : MvPolynomial (Fin 2) ℂ) (p : ℕ)
    (hP : P.IsHomogeneous p) (m : ℝ) (x : RealSobolevQuot m) :
    realSobolevQuotEquivZeroMean (m - p) (polyOpQuotCLM P p hP m x) =
      polyOpZeroMeanCLM P p hP m (realSobolevQuotEquivZeroMean m x) := by
  change (realSobolevQuotEquivZeroMean (m - p)) ((realSobolevQuotEquivZeroMean (m - p)).symm
    (polyOpZeroMeanCLM P p hP m (realSobolevQuotEquivZeroMean m x))) = _
  exact LinearIsometryEquiv.apply_symm_apply _ _

/-- On quotient classes `Submodule.Quotient.mk u`, `polyOpQuotCLM` agrees with
`Submodule.Quotient.mk (polyOpCLM P p hP m u)` whenever `1 ≤ p`. -/
@[simp] theorem polyOpQuotCLM_mk (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p)
    (hp : 1 ≤ p) (m : ℝ) (u : RealSobolev m) :
    polyOpQuotCLM P p hP m (Submodule.Quotient.mk u) =
      Submodule.Quotient.mk (polyOpCLM P p hP m u) := by
  apply (realSobolevQuotEquivZeroMean (m - p)).injective
  rw [realSobolevQuotEquivZeroMean_polyOpQuotCLM]
  apply Subtype.ext; apply RealSobolev.ext; ext k
  rw [coeff_polyOpZeroMeanCLM, polyOp_apply, realSobolevQuotEquivZeroMean_mk_coeff,
    realSobolevQuotEquivZeroMean_mk_coeff, coeff_polyOpCLM, polyOp_apply]
  by_cases hk : k = 0
  · subst hk; have hP0 : evZ P 0 = 0 := by simpa [evZ] using eval_zero_of_isHomogeneous hp hP
    rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h), ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
      show MvPolynomial.eval (fun i ↦ ((0 : Fin 2 → ℤ) i : ℂ)) P = evZ P 0 from rfl, hP0, mul_zero]
  · simp [hk]

end HypoellipticityAndQuotient

/-! ### 2. Lemma 1: Frequency Lower-Bound Criterion -/
section Lemma1

private theorem summable_inv_oneAddFreqSq_sq :
    Summable fun k : Fin 2 → ℤ ↦ (oneAddFreqSq k ^ 2)⁻¹ := by
  have hint : Summable fun n : ℤ ↦ (1 + (n : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually
      (Real.summable_one_div_int_pow.2 (by norm_num : 1 < (2 : ℕ))) ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with n hn
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hn)) (by linarith)
  have hg := hint.mul_of_nonneg hint (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  let e : (Fin 2 → ℤ) ≃ ℤ × ℤ := ⟨fun k ↦ (k 0, k 1), fun p ↦ ![p.1, p.2],
    fun k ↦ by ext i; fin_cases i <;> rfl, fun p ↦ by ext <;> rfl⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) ((e.summable_iff).2 hg)
  have h1 : 1 + (k 0 : ℝ) ^ 2 ≤ oneAddFreqSq k := by
    rw [oneAddFreqSq_def, freqSq_def]; linarith [sq_nonneg (k 1 : ℝ)]
  have h2 : 1 + (k 1 : ℝ) ^ 2 ≤ oneAddFreqSq k := by
    rw [oneAddFreqSq_def, freqSq_def]; linarith [sq_nonneg (k 0 : ℝ)]
  simpa only [Function.comp_apply, e, Equiv.coe_fn_mk, mul_inv, ← sq (oneAddFreqSq k)] using
    inv_anti₀ (by positivity) (mul_le_mul h1 h2 (by positivity) (oneAddFreqSq_pos k).le)

/-- Two-sided comparability between `(1 + k₀² + k₁²)^s` and `(k₀² + k₁²)^s` for `k ≠ 0`. -/
theorem rpow_freqSq_comparable {k : Fin 2 → ℤ} (hk : k ≠ 0) (s : ℝ) :
    min 1 ((2 : ℝ) ^ (-s)) * oneAddFreqSq k ^ s ≤ freqSq k ^ s ∧
      min 1 ((2 : ℝ) ^ s) * freqSq k ^ s ≤ oneAddFreqSq k ^ s := by
  have hf := freqSq_pos_of_ne_zero hk; have ho := oneAddFreqSq_pos k
  have h1 : freqSq k ≤ oneAddFreqSq k := by rw [oneAddFreqSq_def]; linarith
  have h2 : oneAddFreqSq k ≤ 2 * freqSq k := by
    rw [oneAddFreqSq_def]; linarith [one_le_freqSq_of_ne_zero hk]
  rcases le_or_gt 0 s with hs | hs
  · have hA : (2 : ℝ) ^ (-s) * oneAddFreqSq k ^ s ≤ freqSq k ^ s := by
      have hmul := Real.rpow_le_rpow ho.le h2 hs; rw [Real.mul_rpow (by positivity) hf.le] at hmul
      rwa [Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)]
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg ho.le _)).trans hA,
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hf.le _)).trans
        (by simpa only [one_mul] using Real.rpow_le_rpow hf.le h1 hs)⟩
  · have hB := Real.rpow_le_rpow_of_nonpos ho h2 hs.le
    rw [Real.mul_rpow (by norm_num) hf.le] at hB
    exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg ho.le _)).trans
        (by simpa only [one_mul] using Real.rpow_le_rpow_of_nonpos hf h1 hs.le),
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hf.le _)).trans hB⟩

/-- Equivalence between polynomial lower bounds in `freqSq n` and in `oneAddFreqSq n`. -/
theorem lowerBound_freqSq_iff_oneAddFreqSq (P : MvPolynomial (Fin 2) ℂ) :
    (∃ C > (0 : ℝ), ∃ k₁ : ℝ, ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * freqSq n ^ k₁ ≤ ‖MvPolynomial.eval (fun i ↦ (n i : ℂ)) P‖) ↔
    (∃ C > (0 : ℝ), ∃ k₁ : ℝ, ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * oneAddFreqSq n ^ k₁ ≤ ‖MvPolynomial.eval (fun i ↦ (n i : ℂ)) P‖) := by
  constructor <;> rintro ⟨C, hC, k₁, h⟩
  · refine ⟨C * min 1 ((2 : ℝ) ^ (-k₁)), mul_pos hC (lt_min zero_lt_one (by positivity)), k₁,
      fun n hn ↦ ?_⟩
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (rpow_freqSq_comparable hn k₁).1 hC.le).trans (h n hn)
  · refine ⟨C * min 1 ((2 : ℝ) ^ k₁), mul_pos hC (lt_min zero_lt_one (by positivity)), k₁,
      fun n hn ↦ ?_⟩
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (rpow_freqSq_comparable hn k₁).2 hC.le).trans (h n hn)

private theorem exists_bad_freq_of_not_lowerBound (P : MvPolynomial (Fin 2) ℂ) (p : ℕ)
    (hP : P.IsHomogeneous p) (hnot : ¬∃ C > (0 : ℝ), ∃ k₁ : ℝ, ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * oneAddFreqSq n ^ k₁ ≤ ‖evZ P n‖) (N j : ℕ) :
    ∃ m : Fin 2 → ℤ, m ≠ 0 ∧ m ∉ sphereBall N ∧ ‖evZ P m‖ ≤ oneAddFreqSq m ^ (-(j : ℝ) - 2) := by
  classical
  by_cases hzero : ∃ n₀ : Fin 2 → ℤ, n₀ ≠ 0 ∧ evZ P n₀ = 0
  · obtain ⟨n₀, hn₀, hPn₀⟩ := hzero
    let t : ℤ := (N + 1 : ℕ); let m : Fin 2 → ℤ := fun i ↦ t * n₀ i
    have ht0 : t ≠ 0 := Int.natCast_ne_zero.2 (Nat.succ_ne_zero N)
    have hm0 : m ≠ 0 := fun hm ↦ hn₀ (funext fun i ↦ mul_left_cancel₀ ht0
      (by simpa [m] using congrFun hm i))
    have hm_not : m ∉ sphereBall N := by
      rw [mem_sphereBall, not_le]
      have h1 : 1 ≤ (n₀ 0).natAbs ^ 2 + (n₀ 1).natAbs ^ 2 := by
        by_contra hlt; have : (n₀ 0).natAbs ^ 2 = 0 := by omega
        have : (n₀ 1).natAbs ^ 2 = 0 := by omega
        apply hn₀; ext i; fin_cases i <;>
          exact Int.natAbs_eq_zero.1 (sq_eq_zero_iff.1 (by assumption))
      rw [show (m 0).natAbs ^ 2 + (m 1).natAbs ^ 2 =
        (N + 1) ^ 2 * ((n₀ 0).natAbs ^ 2 + (n₀ 1).natAbs ^ 2) by
          simp only [m, t, Int.natAbs_mul, Int.natAbs_natCast, mul_pow]; ring]
      exact (Nat.lt_succ_self N).trans_le ((Nat.le_self_pow two_ne_zero (N + 1)).trans
        (Nat.le_mul_of_pos_right _ h1))
    have hPm : evZ P m = 0 := by
      rw [evZ, show (fun i ↦ (m i : ℂ)) = fun i ↦ (t : ℂ) * (n₀ i : ℂ) from by funext i; simp [m],
        eval_smul_of_isHomogeneous hP]; simp [evZ] at hPn₀; simp [hPn₀]
    exact ⟨m, hm0, hm_not, by rw [hPm, norm_zero]; exact (oneAddFreqSq_rpow_pos _ m).le⟩
  · push Not at hzero; let S := (sphereBall N).erase 0
    obtain ⟨c, hc_pos, hc_le1, hc_bd⟩ := finset_pos_min S
      (fun k ↦ ‖evZ P k‖ / oneAddFreqSq k ^ (-(j : ℝ) - 2)) fun k hk ↦
      div_pos (norm_pos_iff.2 (hzero k (Finset.mem_erase.1 hk).1)) (oneAddFreqSq_rpow_pos _ k)
    let c₀ := c / 2
    have hnot' : ¬∀ n : Fin 2 → ℤ, n ≠ 0 → c₀ * oneAddFreqSq n ^ (-(j : ℝ) - 2) ≤ ‖evZ P n‖ :=
      fun h ↦ hnot ⟨c₀, half_pos hc_pos, -(j : ℝ) - 2, h⟩
    push Not at hnot'; obtain ⟨m, hm0, hm_lt⟩ := hnot'
    refine ⟨m, hm0, fun hmB ↦ ?_, hm_lt.le.trans (mul_le_of_le_one_left
      (oneAddFreqSq_rpow_pos _ m).le (show c₀ ≤ 1 by dsimp only [c₀]; linarith))⟩
    have h1 := hc_bd m (Finset.mem_erase.2 ⟨hm0, hmB⟩)
    have hpos := oneAddFreqSq_rpow_pos (-(j : ℝ) - 2) m
    have hstrict : c₀ * oneAddFreqSq m ^ (-(j : ℝ) - 2) < ‖evZ P m‖ := by
      calc c₀ * oneAddFreqSq m ^ (-(j : ℝ) - 2) < c * oneAddFreqSq m ^ (-(j : ℝ) - 2) :=
            mul_lt_mul_of_pos_right (half_lt_self hc_pos) hpos
        _ ≤ (‖evZ P m‖ / oneAddFreqSq m ^ (-(j : ℝ) - 2)) * oneAddFreqSq m ^ (-(j : ℝ) - 2) :=
            mul_le_mul_of_nonneg_right h1 hpos.le
        _ = ‖evZ P m‖ := div_mul_cancel₀ _ hpos.ne'
    exact hstrict.not_gt hm_lt

private noncomputable def badSeq (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p)
    (hnot : ¬∃ C > (0 : ℝ), ∃ k₁ : ℝ, ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * oneAddFreqSq n ^ k₁ ≤ ‖evZ P n‖) : ℕ → Fin 2 → ℤ
  | 0 => Classical.choose (exists_bad_freq_of_not_lowerBound P p hP hnot 0 0)
  | j + 1 => let prev := badSeq P p hP hnot j
    Classical.choose (exists_bad_freq_of_not_lowerBound P p hP hnot
      ((prev 0).natAbs ^ 2 + (prev 1).natAbs ^ 2) (j + 1))

private theorem badSeq_spec (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p)
    (hnot : ¬∃ C > (0 : ℝ), ∃ k₁ : ℝ, ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * oneAddFreqSq n ^ k₁ ≤ ‖evZ P n‖) :
    Function.Injective (badSeq P p hP hnot) ∧
      ∀ j : ℕ, ‖evZ P (badSeq P p hP hnot j)‖ ≤
        oneAddFreqSq (badSeq P p hP hnot j) ^ (-(j : ℝ) - 2) := by
  let nsq : (Fin 2 → ℤ) → ℕ := fun k ↦ (k 0).natAbs ^ 2 + (k 1).natAbs ^ 2
  have hstrict : StrictMono (fun j ↦ nsq (badSeq P p hP hnot j)) :=
    strictMono_nat_of_lt_succ fun j ↦ by
      have h := (Classical.choose_spec (exists_bad_freq_of_not_lowerBound P p hP hnot
        (nsq (badSeq P p hP hnot j)) (j + 1))).2.1
      rwa [mem_sphereBall, not_le] at h
  refine ⟨fun j₁ j₂ hj ↦ hstrict.injective (congrArg nsq hj), ?_⟩
  rintro (_ | j)
  · exact (Classical.choose_spec (exists_bad_freq_of_not_lowerBound P p hP hnot 0 0)).2.2
  · exact (Classical.choose_spec (exists_bad_freq_of_not_lowerBound P p hP hnot
      (nsq (badSeq P p hP hnot j)) (j + 1))).2.2

/-- **Torus hypoellipticity frequency criterion**: `polyOp P` is hypoelliptic on the torus iff
there exist `C > 0` and `k₁ : ℝ` with `C * freqSq n ^ k₁ ≤ ‖P(n)‖` for all `n ≠ 0`. -/
theorem lemma1_hypoelliptic_iff (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p) :
    IsTorusHypoelliptic P ↔ ∃ C > (0 : ℝ), ∃ k₁ : ℝ, ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * freqSq n ^ k₁ ≤ ‖MvPolynomial.eval (fun i ↦ (n i : ℂ)) P‖ := by
  rw [lowerBound_freqSq_iff_oneAddFreqSq]; constructor
  · intro hL; by_contra hnot
    obtain ⟨hinj, hbound_j⟩ := badSeq_spec P p hP hnot; let seq := badSeq P p hP hnot; classical
    let u : FormalSeries := fun k ↦ if ∃ j : ℕ, seq j = k then 1 else 0
    have hu_neg : MemHNegInfty u := by
      refine (memHNegInfty_def u).2 ⟨-2, (memRealSobolev_iff (-2) u).2 (Summable.of_nonneg_of_le
        (fun k ↦ by positivity [oneAddFreqSq_rpow_pos (-2) k]) (fun k ↦ ?_)
        summable_inv_oneAddFreqSq_sq)⟩
      have hunorm : ‖u k‖ ^ 2 ≤ 1 := by dsimp only [u]; split_ifs <;> norm_num
      rw [← show oneAddFreqSq k ^ (-2 : ℝ) = (oneAddFreqSq k ^ 2)⁻¹ by
        rw [Real.rpow_neg (oneAddFreqSq_pos k).le, Real.rpow_two]]
      exact mul_le_of_le_one_right (oneAddFreqSq_rpow_pos (-2) k).le hunorm
    have hLu_inf : MemHInfty (polyOp P u) := by
      rw [memHInfty_iff_forall_bound]; intro l
      refine ⟨1 + ∑ j ∈ Finset.range l, oneAddFreqSq (seq j) ^ l * ‖evZ P (seq j)‖, fun k ↦ ?_⟩
      by_cases hk : ∃ j : ℕ, seq j = k
      · obtain ⟨j, rfl⟩ := hk
        have huk : ‖u (seq j)‖ = 1 := by
          dsimp only [u]; rw [ite_eq_left_iff.2 (fun h ↦ absurd ⟨j, rfl⟩ h), norm_one]
        rw [polyOp_apply, norm_mul, huk, mul_one]; rcases lt_or_ge j l with hj | hj
        · exact (Finset.single_le_sum (f := fun m ↦ oneAddFreqSq (seq m) ^ l * ‖evZ P (seq m)‖)
            (fun m _ ↦ by positivity [oneAddFreqSq_pos (seq m)]) (Finset.mem_range.2 hj)).trans
            (by linarith)
        · have hjR : (l : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
          have hpow : oneAddFreqSq (seq j) ^ l * ‖evZ P (seq j)‖ ≤ 1 := by
            refine (mul_le_mul_of_nonneg_left (hbound_j j)
              (pow_nonneg (oneAddFreqSq_pos _).le _)).trans ?_
            rw [← Real.rpow_natCast (oneAddFreqSq (seq j)) l, ← Real.rpow_add (oneAddFreqSq_pos _)]
            exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_oneAddFreqSq _) (by linarith)
          linarith [Finset.sum_nonneg (s := Finset.range l)
            (f := fun m ↦ oneAddFreqSq (seq m) ^ l * ‖evZ P (seq m)‖)
            fun m _ ↦ by positivity [oneAddFreqSq_pos (seq m)]]
      · have huk : u k = 0 := by dsimp only [u]; rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk)]
        rw [polyOp_apply, huk, mul_zero, norm_zero, mul_zero]
        exact add_nonneg zero_le_one
          (Finset.sum_nonneg fun m _ ↦ by positivity [oneAddFreqSq_pos (seq m)])
    have hu0 : Summable fun k : Fin 2 → ℤ ↦ ‖u k‖ ^ 2 :=
      ((memRealSobolev_iff 0 u).1 ((memHInfty_def u).1 (hL u hu_neg hLu_inf) 0)).congr
        fun k ↦ by rw [Real.rpow_zero, one_mul]
    have htend := hu0.tendsto_cofinite_zero.comp (Nat.cofinite_eq_atTop ▸ hinj.tendsto_cofinite)
    have hconst : ((fun k ↦ ‖u k‖ ^ 2) ∘ seq) = fun _ ↦ 1 := by
      funext j; dsimp only [Function.comp_apply, u]
      rw [ite_eq_left_iff.2 (fun h ↦ absurd ⟨j, rfl⟩ h), norm_one, one_pow]
    rw [hconst] at htend
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) htend)
  · rintro ⟨C, hC, k₁, hbound⟩ u _ hu_Lu; rw [memHInfty_iff_forall_bound] at hu_Lu ⊢; intro l
    let l' : ℕ := l + Nat.ceil (max (-k₁) 0); obtain ⟨B, hB⟩ := hu_Lu l'
    have hl' : (l : ℝ) - k₁ ≤ (l' : ℝ) := by
      have := (le_max_left (-k₁) 0).trans (Nat.le_ceil (max (-k₁) 0))
      dsimp only [l']; push_cast; linarith
    refine ⟨max (‖u 0‖) (C⁻¹ * B), fun k ↦ ?_⟩; by_cases hk : k = 0
    · subst hk; simp [oneAddFreqSq_zero]
    · have huk_le : ‖u k‖ ≤ C⁻¹ * oneAddFreqSq k ^ (-k₁) * ‖polyOp P u k‖ := by
        rw [polyOp_apply, norm_mul]
        have h2 := (le_inv_mul_iff₀ (mul_pos hC (oneAddFreqSq_rpow_pos k₁ k))).2
          (mul_le_mul_of_nonneg_right (hbound k hk) (norm_nonneg (u k)))
        rwa [mul_inv, ← Real.rpow_neg (oneAddFreqSq_pos k).le] at h2
      have hpow_le := Real.rpow_le_rpow_of_exponent_le (one_le_oneAddFreqSq k) hl'
      have hadd := Real.rpow_add (oneAddFreqSq_pos k) (l : ℝ) (-k₁); rw [← sub_eq_add_neg] at hadd
      calc oneAddFreqSq k ^ l * ‖u k‖
          ≤ oneAddFreqSq k ^ (l : ℝ) * (C⁻¹ * oneAddFreqSq k ^ (-k₁) * ‖polyOp P u k‖) := by
            rw [Real.rpow_natCast]
            exact mul_le_mul_of_nonneg_left huk_le (pow_nonneg (oneAddFreqSq_pos k).le l)
        _ = C⁻¹ * (oneAddFreqSq k ^ ((l : ℝ) - k₁) * ‖polyOp P u k‖) := by rw [hadd]; ring
        _ ≤ C⁻¹ * (oneAddFreqSq k ^ l' * ‖polyOp P u k‖) := by
            rw [← Real.rpow_natCast (oneAddFreqSq k) l']
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _))
              (inv_nonneg.2 hC.le)
        _ ≤ max ‖u 0‖ (C⁻¹ * B) :=
            (mul_le_mul_of_nonneg_left (hB k) (inv_nonneg.2 hC.le)).trans (le_max_right _ _)

/-- Strict-inequality form of the frequency lower-bound criterion for torus hypoellipticity. -/
theorem lemma1_hypoelliptic_iff_strict (P : MvPolynomial (Fin 2) ℂ) (p : ℕ)
    (hP : P.IsHomogeneous p) :
    IsTorusHypoelliptic P ↔ ∃ C > (0 : ℝ), ∃ k₁ : ℝ, ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * freqSq n ^ k₁ < ‖MvPolynomial.eval (fun i ↦ (n i : ℂ)) P‖ := by
  rw [lemma1_hypoelliptic_iff P p hP]; constructor
  · rintro ⟨C, hC, k₁, h⟩; refine ⟨C / 2, half_pos hC, k₁, fun n hn ↦ ?_⟩
    have hpos := mul_pos hC (Real.rpow_pos_of_pos (freqSq_pos_of_ne_zero hn) k₁)
    exact (by linarith : (C / 2) * freqSq n ^ k₁ < C * freqSq n ^ k₁).trans_le (h n hn)
  · rintro ⟨C, hC, k₁, h⟩; exact ⟨C, hC, k₁, fun n hn ↦ (h n hn).le⟩

/-- If `P` is homogeneous and `polyOp P` is hypoelliptic on the torus, then `P(n) ≠ 0` for all
`n ≠ 0`. -/
theorem eval_ne_zero_of_isTorusHypoelliptic {P : MvPolynomial (Fin 2) ℂ} {p : ℕ}
    (hP : P.IsHomogeneous p) (hL : IsTorusHypoelliptic P) {n : Fin 2 → ℤ} (hn : n ≠ 0) :
    MvPolynomial.eval (fun i ↦ (n i : ℂ)) P ≠ 0 := by
  obtain ⟨C, hC, k₁, h⟩ := (lemma1_hypoelliptic_iff_strict P p hP).1 hL
  exact norm_pos_iff.1
    (lt_trans (mul_pos hC (Real.rpow_pos_of_pos (freqSq_pos_of_ne_zero hn) _)) (h n hn))

end Lemma1

/-! ### 3. Plane vs. Torus Hypoellipticity Comparison -/
section PlaneVsTorus

/-- Hörmander-type polynomial lower bound characterizing constant-coefficient hypoellipticity on
$\mathbb{R}^2$. -/
def HasPlaneHypoellipticLowerBound (P : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∃ C > (0 : ℝ), ∃ σ > (0 : ℝ), ∃ R > (0 : ℝ),
    ∀ ξ : Fin 2 → ℝ, R ≤ ‖ξ‖ → C * ‖ξ‖ ^ σ ≤ ‖MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P‖

/-- Definitional characterization of `HasPlaneHypoellipticLowerBound`. -/
theorem hasPlaneHypoellipticLowerBound_def (P : MvPolynomial (Fin 2) ℂ) :
    HasPlaneHypoellipticLowerBound P ↔ ∃ C > (0 : ℝ), ∃ σ > (0 : ℝ), ∃ R > (0 : ℝ),
      ∀ ξ : Fin 2 → ℝ, R ≤ ‖ξ‖ → C * ‖ξ‖ ^ σ ≤ ‖MvPolynomial.eval (fun i ↦ (ξ i : ℂ)) P‖ :=
  Iff.rfl

/-- Every operator satisfying the plane hypoelliptic lower bound is hypoelliptic on the torus. -/
theorem HasPlaneHypoellipticLowerBound.isTorusHypoelliptic {P : MvPolynomial (Fin 2) ℂ}
    (h : HasPlaneHypoellipticLowerBound P) : IsTorusHypoelliptic P := by
  obtain ⟨C, hC, σ, hσ, R, hR, hbd⟩ := h; intro u _ hu_Lu
  rw [memHInfty_iff_forall_bound] at hu_Lu ⊢; intro l; obtain ⟨B, hB⟩ := hu_Lu l
  let N : ℕ := Nat.ceil (2 * R ^ 2); let c₀ := C * R ^ σ; have hc₀ : 0 < c₀ := by positivity
  let S := sphereBall N; let M_fin := ∑ k ∈ S, oneAddFreqSq k ^ l * ‖u k‖
  refine ⟨max M_fin (c₀⁻¹ * B), fun k ↦ ?_⟩; by_cases hk : k ∈ S
  · exact (Finset.single_le_sum (f := fun j : Fin 2 → ℤ ↦ oneAddFreqSq j ^ l * ‖u j‖)
      (fun j _ ↦ by positivity [oneAddFreqSq_pos j]) hk).trans (le_max_left _ _)
  · have hnorm_ge : R ≤ ‖fun i : Fin 2 ↦ (k i : ℝ)‖ := by
      have hR_le : 2 * R ^ 2 < freqSq k :=
        (Nat.le_ceil _).trans_lt (by rwa [mem_sphereBall_iff_freqSq, not_le] at hk)
      let x : Fin 2 → ℝ := fun i ↦ (k i : ℝ)
      have h0sq : (k 0 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x 0) 2
      have h1sq : (k 1 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
        simpa [Real.norm_eq_abs] using pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x 1) 2
      have hsup : freqSq k ≤ 2 * ‖x‖ ^ 2 := by rw [freqSq_def]; linarith
      nlinarith [norm_nonneg x]
    have hP_ge : c₀ ≤ ‖MvPolynomial.eval (fun i ↦ (k i : ℂ)) P‖ := by
      have hP1 := hbd (fun i ↦ (k i : ℝ)) hnorm_ge
      rw [show (fun i : Fin 2 ↦ ((k i : ℝ) : ℂ)) = fun i ↦ (k i : ℂ) from by funext i; simp] at hP1
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hnorm_ge hσ.le) hC.le).trans hP1
    have huk : ‖u k‖ ≤ c₀⁻¹ * ‖polyOp P u k‖ := by
      rw [polyOp_apply, norm_mul]
      exact (le_inv_mul_iff₀ hc₀).2 (mul_le_mul_of_nonneg_right hP_ge (norm_nonneg _))
    calc oneAddFreqSq k ^ l * ‖u k‖ ≤ oneAddFreqSq k ^ l * (c₀⁻¹ * ‖polyOp P u k‖) :=
          mul_le_mul_of_nonneg_left huk (pow_nonneg (oneAddFreqSq_pos k).le l)
      _ ≤ c₀⁻¹ * B := by
          rw [show oneAddFreqSq k ^ l * (c₀⁻¹ * ‖polyOp P u k‖) =
            c₀⁻¹ * (oneAddFreqSq k ^ l * ‖polyOp P u k‖) by ring]
          exact mul_le_mul_of_nonneg_left (hB k) (inv_nonneg.2 hc₀.le)
      _ ≤ max M_fin (c₀⁻¹ * B) := le_max_right _ _

/-- `X₀^2 - 2 X₁^2` does not satisfy the plane hypoelliptic lower bound. -/
theorem not_hasPlaneHypoellipticLowerBound_sub_two_sq :
    ¬HasPlaneHypoellipticLowerBound (MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1 ^ 2) := by
  rintro ⟨C, hC, σ, hσ, R, hR, hbd⟩
  let t : ℝ := max R 1; let ξ : Fin 2 → ℝ := ![t * Real.sqrt 2, t]
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have h1 : |ξ 1| ≤ ‖ξ‖ := norm_le_pi_norm ξ 1
  have hnorm_ge : R ≤ ‖ξ‖ :=
    (le_max_left R 1).trans (by rwa [show |ξ 1| = t from abs_of_pos ht_pos] at h1)
  have hzero : MvPolynomial.eval (fun i ↦ (ξ i : ℂ))
      (MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1 ^ 2) = 0 := by
    simp only [map_sub, map_mul, map_pow, MvPolynomial.eval_X, map_ofNat, ξ,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
    calc ((t * Real.sqrt 2 : ℝ) : ℂ) ^ 2 - 2 * (t : ℂ) ^ 2
        = (t : ℂ) ^ 2 * ((Real.sqrt 2 : ℂ) ^ 2 - 2) := by push_cast; ring
      _ = 0 := by rw [hsq, sub_self, mul_zero]
  have hle := hbd ξ hnorm_ge; rw [hzero, norm_zero] at hle
  exact (mul_pos hC (Real.rpow_pos_of_pos (lt_of_lt_of_le hR hnorm_ge) σ)).not_ge hle

/-- The operator associated to `X₀^2 - 2 X₁^2` is hypoelliptic on the torus. -/
theorem isTorusHypoelliptic_sub_two_sq :
    IsTorusHypoelliptic (MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1 ^ 2) := by
  let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ 2 - 2 * MvPolynomial.X 1 ^ 2
  have hP : P.IsHomogeneous 2 := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) 0 2).sub
    (by simpa only [map_ofNat] using (MvPolynomial.isHomogeneous_X_pow (R := ℂ) 1 2).C_mul 2)
  rw [lemma1_hypoelliptic_iff P 2 hP]; refine ⟨1, zero_lt_one, 0, fun n hn ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  have hneZ : n 0 ^ 2 - 2 * n 1 ^ 2 ≠ 0 := fun h0 ↦ by
    rcases eq_or_ne (n 1) 0 with h1 | h1
    · have h0' : n 0 = 0 := by rw [h1] at h0; simpa using h0
      apply hn; ext i; fin_cases i <;> assumption
    · have h0R : (n 0 : ℝ) ^ 2 - 2 * (n 1 : ℝ) ^ 2 = 0 := by exact_mod_cast h0
      have hdiv : ((n 0 : ℝ) / (n 1 : ℝ)) ^ 2 = 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 (Int.cast_ne_zero.2 h1))]; linarith
      exact irrational_sqrt_two.ne_rat (|(n 0 : ℚ) / (n 1 : ℚ)|) (by simpa [Rat.cast_abs] using
        (by rw [← Real.sqrt_sq_eq_abs, hdiv] : |(n 0 : ℝ) / (n 1 : ℝ)| = Real.sqrt 2).symm)
  have heq : MvPolynomial.eval (fun i ↦ (n i : ℂ)) P = ((n 0 ^ 2 - 2 * n 1 ^ 2 : ℤ) : ℂ) := by
    simp [P]
  rw [heq, Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hneZ

end PlaneVsTorus

/-! ### 4. Proposition 6: Rational-Approximation Criterion and Counterexample -/
section Proposition6

/-- Univariate slice polynomial `P(x, 1) ∈ ℂ[X]` associated to `P ∈ ℂ[X₀, X₁]`. -/
def slicePoly (P : MvPolynomial (Fin 2) ℂ) : Polynomial ℂ :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] P

/-- Definitional characterization of `slicePoly`. -/
theorem slicePoly_def (P : MvPolynomial (Fin 2) ℂ) :
    slicePoly P = MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] P := by rfl

/-- Rational univariate slice polynomial `P(x, 1) ∈ ℚ[X]` associated to `P ∈ ℚ[X₀, X₁]`. -/
def slicePolyRat (P : MvPolynomial (Fin 2) ℚ) : Polynomial ℚ :=
  MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] P

/-- Definitional characterization of `slicePolyRat`. -/
theorem slicePolyRat_def (P : MvPolynomial (Fin 2) ℚ) :
    slicePolyRat P = MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] P := by rfl

/-- Predicate expressing that `α : ℝ` is a real root of `P(x, 1)`. -/
def IsRealRoot (P : MvPolynomial (Fin 2) ℂ) (α : ℝ) : Prop := (slicePoly P).eval (α : ℂ) = 0

/-- Definitional characterization of `IsRealRoot`. -/
theorem isRealRoot_def (P : MvPolynomial (Fin 2) ℂ) (α : ℝ) :
    IsRealRoot P α ↔ (slicePoly P).eval (α : ℂ) = 0 := by rfl

@[simp] theorem slicePoly_eval (P : MvPolynomial (Fin 2) ℂ) (z : ℂ) :
    (slicePoly P).eval z = MvPolynomial.eval ![z, 1] P := by
  rw [slicePoly_def, ← Polynomial.coe_evalRingHom, ← MvPolynomial.coe_eval₂Hom,
    ← RingHom.comp_apply]
  congr 1; ext x <;> [simp; (fin_cases x <;> simp)]

@[simp] theorem slicePolyRat_eval (P : MvPolynomial (Fin 2) ℚ) (x : ℚ) :
    (slicePolyRat P).eval x = MvPolynomial.eval ![x, 1] P := by
  rw [slicePolyRat_def, ← Polynomial.coe_evalRingHom, ← MvPolynomial.coe_eval₂Hom,
    ← RingHom.comp_apply]
  congr 1; ext y <;> [simp; (fin_cases y <;> simp)]

theorem slicePoly_map_rat (P : MvPolynomial (Fin 2) ℚ) :
    slicePoly (MvPolynomial.map (algebraMap ℚ ℂ) P) = (slicePolyRat P).map (algebraMap ℚ ℂ) := by
  rw [slicePoly_def, slicePolyRat_def, MvPolynomial.map_eq_eval₂Hom_C_comp]
  change (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]).comp
      (MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℚ ℂ)) MvPolynomial.X) P =
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
      (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, 1]) P
  congr 1; ext i <;> [simp; (fin_cases i <;> simp)]

private theorem eval_eq_pow_mul_slicePoly {P : MvPolynomial (Fin 2) ℂ} {p : ℕ}
    (hP : P.IsHomogeneous p) (z₁ : ℂ) {z₂ : ℂ} (hz₂ : z₂ ≠ 0) :
    MvPolynomial.eval ![z₁, z₂] P = z₂ ^ p * (slicePoly P).eval (z₁ / z₂) := by
  rw [slicePoly_eval, show (![z₁, z₂] : Fin 2 → ℂ) = fun i ↦ z₂ * (![z₁ / z₂, 1] i) from by
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hz₂], eval_smul_of_isHomogeneous hP]

private theorem eval_zero_right_of_isHomogeneous {R : Type*} [CommRing R]
    {P : MvPolynomial (Fin 2) R} {p : ℕ} (hP : P.IsHomogeneous p) (z : R) :
    MvPolynomial.eval ![z, 0] P = z ^ p * MvPolynomial.eval ![1, 0] P := by
  rw [show (![z, 0] : Fin 2 → R) = fun i ↦ z * (![1, 0] i) from by
    ext i; fin_cases i <;> simp, eval_smul_of_isHomogeneous hP]

private theorem natDegree_slicePoly_le {P : MvPolynomial (Fin 2) ℂ} {p : ℕ}
    (hP : P.IsHomogeneous p) : (slicePoly P).natDegree ≤ p := by
  rw [slicePoly_def]; conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [MvPolynomial.eval₂_sum]; refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le ?_)
  intro d hd; dsimp only [Function.comp_def]; have hdeg := deg_eq_of_isHomogeneous hP hd
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _
    (fun _ _ ↦ pow_zero _), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le _).trans (by omega))

private theorem coeff_slicePoly_eq_eval_one_zero {P : MvPolynomial (Fin 2) ℂ} {p : ℕ}
    (hP : P.IsHomogeneous p) : (slicePoly P).coeff p = MvPolynomial.eval ![1, 0] P := by
  rw [slicePoly_def]; conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff P]
  rw [MvPolynomial.eval₂_sum, map_sum, ← Polynomial.lcoeff_apply, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_; have hdeg := deg_eq_of_isHomogeneous hP hd
  rw [Polynomial.lcoeff_apply, MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
    Finsupp.prod_of_support_subset _ (Finset.subset_univ d.support) _ (fun _ _ ↦ pow_zero _),
    Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.coeff_C_mul_X_pow]
  by_cases hd1 : d 1 = 0 <;> [simp [show d 0 = p by omega, hd1];
    simp [show p ≠ d 0 by omega, zero_pow hd1]]

/-- If `P` is homogeneous of degree `p` and `P(1, 0) ≠ 0`, then `slicePoly P` is nonzero of degree
`p` with leading coefficient `P(1, 0)`. -/
theorem slicePoly_ne_zero_of_eval_ne_zero {P : MvPolynomial (Fin 2) ℂ} {p : ℕ}
    (hP : P.IsHomogeneous p) (h10 : MvPolynomial.eval ![1, 0] P ≠ 0) :
    slicePoly P ≠ 0 ∧ (slicePoly P).natDegree = p ∧
      (slicePoly P).leadingCoeff = MvPolynomial.eval ![1, 0] P := by
  have hcp : (slicePoly P).coeff p ≠ 0 := by rwa [coeff_slicePoly_eq_eval_one_zero hP]
  have hdeg := le_antisymm (natDegree_slicePoly_le hP) (Polynomial.le_natDegree_of_ne_zero hcp)
  exact ⟨fun h ↦ hcp (by simp [h]), hdeg,
    by rw [Polynomial.leadingCoeff, hdeg, coeff_slicePoly_eq_eval_one_zero hP]⟩

/-- **Counterexample to the unamended root-only statement**: `P = X₁^2` is homogeneous of degree
`2`, `P(x, 1) = 1` has no real roots, yet `polyOp P` is not hypoelliptic on the torus. -/
theorem prop6_unamended_counterexample :
    let P : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 1 ^ 2
    P.IsHomogeneous 2 ∧ (∀ α : ℝ, ¬IsRealRoot P α) ∧ ¬IsTorusHypoelliptic P := by
  refine ⟨MvPolynomial.isHomogeneous_X_pow (R := ℂ) 1 2, fun α hα ↦ ?_, fun hL ↦ ?_⟩
  · rw [isRealRoot_def, slicePoly_eval] at hα; simp at hα
  · have hne := eval_ne_zero_of_isTorusHypoelliptic
      (MvPolynomial.isHomogeneous_X_pow (R := ℂ) 1 2) hL (n := ![1, 0])
      (fun h0 ↦ by simpa using congrFun h0 0)
    simp at hne

private theorem norm_multiset_prod (s : Multiset ℂ) : ‖s.prod‖ = (s.map (‖·‖)).prod := by
  induction s using Multiset.induction_on with | empty => simp | @cons a s ih => simp [ih]

private theorem multiset_prod_split_eq_count {α : Type*} [DecidableEq α] (m : Multiset α)
    (f : α → ℝ) (w₀ : α) :
    (m.map f).prod = f w₀ ^ m.count w₀ * ((m.filter (· ≠ w₀)).map f).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.filter_cons]
    by_cases ha : a = w₀
    · subst ha; simp [ih, pow_succ]; ring
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd ha h), Multiset.count_cons_of_ne (Ne.symm ha),
        Multiset.map_add, Multiset.prod_add, Multiset.map_singleton, Multiset.prod_singleton, ih]
      ring

private theorem norm_eval_int_nat_eq_prod {P : MvPolynomial (Fin 2) ℂ} {p : ℕ}
    (hP : P.IsHomogeneous p) (hsplit : (slicePoly P).Splits)
    (hlc : (slicePoly P).leadingCoeff = MvPolynomial.eval ![1, 0] P)
    (p_num : ℤ) {q : ℕ} (hq : 0 < q) :
    ‖MvPolynomial.eval (fun i ↦ (![p_num, (q : ℤ)] i : ℂ)) P‖ =
      (q : ℝ) ^ p * (‖MvPolynomial.eval ![1, 0] P‖ *
        ((slicePoly P).roots.map fun w ↦ ‖((p_num : ℝ) / q : ℂ) - w‖).prod) := by
  rw [show (fun i : Fin 2 ↦ (![p_num, (q : ℤ)] i : ℂ)) = ![(p_num : ℂ), (q : ℂ)] from by
    ext i; fin_cases i <;> simp,
    eval_eq_pow_mul_slicePoly hP (p_num : ℂ) (Nat.cast_ne_zero.2 hq.ne'),
    norm_mul, norm_pow, Complex.norm_natCast, hsplit.eval_eq_prod_roots, norm_mul,
    norm_multiset_prod, hlc, Multiset.map_map]; rfl

private theorem freqSq_rpow_le_of_ratio_le {p_num : ℤ} {q : ℕ} (hq : 0 < q) {R₀ : ℝ}
    (hR₀ : |(p_num : ℝ) / q| ≤ R₀) (k₁ : ℝ) :
    freqSq ![p_num, (q : ℤ)] ^ k₁ ≤ max 1 ((R₀ ^ 2 + 1) ^ k₁) * (q : ℝ) ^ (2 * k₁) ∧
      (q : ℝ) ^ (2 * k₁) ≤ max 1 ((R₀ ^ 2 + 1) ^ (-k₁)) * freqSq ![p_num, (q : ℤ)] ^ k₁ := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos hqpos
  have hxp : |(p_num : ℝ)| ≤ R₀ * q := by rwa [abs_div, abs_of_pos hqpos, div_le_iff₀ hqpos] at hR₀
  have hfreq_lo : (q : ℝ) ^ 2 ≤ freqSq ![p_num, (q : ℤ)] := by
    rw [freqSq_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
    linarith [sq_nonneg (p_num : ℝ)]
  have hfreq_hi : freqSq ![p_num, (q : ℤ)] ≤ (R₀ ^ 2 + 1) * (q : ℝ) ^ 2 := by
    rw [freqSq_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
    have hsq : (p_num : ℝ) ^ 2 ≤ R₀ ^ 2 * (q : ℝ) ^ 2 := by
      rw [← sq_abs (p_num : ℝ), ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hxp 2
    linarith
  have hq2rpow : ((q : ℝ) ^ 2) ^ k₁ = (q : ℝ) ^ (2 * k₁) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hqpos.le]; ring_nf
  have hBpos : 0 < R₀ ^ 2 + 1 := by positivity
  constructor
  · rcases le_or_gt 0 k₁ with hk1 | hk1
    · have hle := Real.rpow_le_rpow (freqSq_nonneg _) hfreq_hi hk1
      rw [Real.mul_rpow hBpos.le hq2pos.le, hq2rpow] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hqpos.le _))
    · have hle := Real.rpow_le_rpow_of_nonpos hq2pos hfreq_lo hk1.le; rw [hq2rpow] at hle
      exact hle.trans ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
        (le_max_left 1 ((R₀ ^ 2 + 1) ^ k₁)) (Real.rpow_nonneg hqpos.le _)))
  · rcases le_or_gt 0 k₁ with hk1 | hk1
    · have hle := Real.rpow_le_rpow hq2pos.le hfreq_lo hk1; rw [hq2rpow] at hle
      exact hle.trans ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right
        (le_max_left 1 ((R₀ ^ 2 + 1) ^ (-k₁)))
        (Real.rpow_nonneg (freqSq_nonneg ![p_num, (q : ℤ)]) _)))
    · have hle := Real.rpow_le_rpow_of_nonpos
        (freqSq_pos_of_ne_zero (fun h0 ↦ by have := congrFun h0 1; simp at this; omega))
        hfreq_hi hk1.le
      rw [Real.mul_rpow hBpos.le hq2pos.le, hq2rpow] at hle
      have hmul : (R₀ ^ 2 + 1) ^ (-k₁) * ((R₀ ^ 2 + 1) ^ k₁ * (q : ℝ) ^ (2 * k₁)) =
          (q : ℝ) ^ (2 * k₁) := by
        rw [← mul_assoc, ← Real.rpow_add hBpos, neg_add_cancel, Real.rpow_zero, one_mul]
      exact hmul.symm.trans_le ((mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hBpos.le _)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (freqSq_nonneg _) _)))

/-- **Maximum real-root multiplicity** of `slicePoly P` in `ℂ[X]`. -/
def maxRealRootMultiplicity (P : MvPolynomial (Fin 2) ℂ) : ℕ :=
  let _ := Classical.decEq ℂ
  ((slicePoly P).roots.toFinset.filter fun w : ℂ ↦ w.im = 0).sup
    fun w ↦ (slicePoly P).roots.count w

/-- Definitional characterization of `maxRealRootMultiplicity`. -/
theorem maxRealRootMultiplicity_def (P : MvPolynomial (Fin 2) ℂ) :
    maxRealRootMultiplicity P =
      let _ := Classical.decEq ℂ
      ((slicePoly P).roots.toFinset.filter fun w : ℂ ↦ w.im = 0).sup
        fun w ↦ (slicePoly P).roots.count w := by
  rfl

/-- Every real root multiplicity of `slicePoly P` is bounded by `maxRealRootMultiplicity P`. -/
theorem count_le_maxRealRootMultiplicity {P : MvPolynomial (Fin 2) ℂ} {w : ℂ}
    (hw : w ∈ (slicePoly P).roots) (him : w.im = 0) :
    let _ := Classical.decEq ℂ
    (slicePoly P).roots.count w ≤ maxRealRootMultiplicity P := by
  classical
  exact Finset.le_sup (f := fun u ↦ (slicePoly P).roots.count u)
    (Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 hw, him⟩)

/-- If `slicePoly P` has no repeated roots, then `maxRealRootMultiplicity P ≤ 1`. -/
theorem maxRealRootMultiplicity_le_one_of_nodup {P : MvPolynomial (Fin 2) ℂ}
    (hnodup : (slicePoly P).roots.Nodup) : maxRealRootMultiplicity P ≤ 1 := by
  classical
  rw [maxRealRootMultiplicity_def]
  exact Finset.sup_le fun w _ ↦ Multiset.nodup_iff_count_le_one.1 hnodup w

private theorem roots_prod_diophantine_lowerBound {P : MvPolynomial (Fin 2) ℂ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hroots : ∀ α : ℝ, IsRealRoot P α → ∃ C > (0 : ℝ),
      ∀ (p_num : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ κ ≤ |α - (p_num : ℝ) / q|) :
    ∃ Cs > (0 : ℝ), ∀ (p_num : ℤ) (q : ℕ), 0 < q →
      Cs / (q : ℝ) ^ ((maxRealRootMultiplicity P : ℝ) * κ) ≤
        ((slicePoly P).roots.map fun w ↦ ‖((p_num : ℝ) / q : ℂ) - w‖).prod := by
  classical
  let m := (slicePoly P).roots; let S := m.toFinset; let realS := S.filter fun w ↦ w.im = 0
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le1, hδ₀_bd⟩ := finset_pos_min S.offDiag (fun uv ↦ ‖uv.1 - uv.2‖ / 2)
    fun _ huv ↦ half_pos (norm_pos_iff.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 huv).2.2))
  obtain ⟨cIm0, hcIm0_pos, _, hcIm0_bd⟩ := finset_pos_min S
    (fun w ↦ if w.im = 0 then 1 else |w.im|) fun w _ ↦ by
    split_ifs with him <;> [exact zero_lt_one; exact abs_pos.2 him]
  let cIm := min δ₀ cIm0; have hcIm_pos : 0 < cIm := lt_min hδ₀_pos hcIm0_pos
  have hcIm_le1 : cIm ≤ 1 := (min_le_left _ _).trans hδ₀_le1
  have hper : ∀ w : {w : ℂ // w ∈ realS}, ∃ c > (0 : ℝ),
      ∀ (p_num : ℤ) (q : ℕ), 0 < q → c / (q : ℝ) ^ κ ≤ |w.1.re - (p_num : ℝ) / q| := by
    rintro ⟨w, hw⟩; exact hroots w.re (by
      rw [isRealRoot_def, show (w.re : ℂ) = w from Complex.ext rfl (Finset.mem_filter.1 hw).2.symm]
      exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hw).1))
  choose c hc_pos hc_bd using hper
  obtain ⟨cR', hcR'_pos, hcR'_le1, hcR'_bd⟩ := finset_pos_min realS.attach c fun u _ ↦ hc_pos u
  let r := maxRealRootMultiplicity P
  refine ⟨cIm ^ m.card * cR' ^ r, mul_pos (pow_pos hcIm_pos _) (pow_pos hcR'_pos _),
    fun p_num q hq ↦ ?_⟩
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let x : ℝ := (p_num : ℝ) / q
  rw [show ((p_num : ℝ) / q : ℂ) = (x : ℂ) from by
    simp [x, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast]]
  have him_le : ∀ w ∈ S, w.im ≠ 0 → cIm ≤ ‖(x : ℂ) - w‖ := fun w hw him ↦
    ((min_le_right _ _).trans (by simpa [him] using hcIm0_bd w hw)).trans
      (by simpa [Complex.sub_im, abs_neg] using Complex.abs_im_le_norm ((x : ℂ) - w))
  by_cases hnear : ∃ w₀ ∈ realS, ‖(x : ℂ) - w₀‖ < δ₀
  · obtain ⟨w₀, hw₀, _⟩ := hnear
    have hw₀S := (Finset.mem_filter.1 hw₀).1; have hw₀_im := (Finset.mem_filter.1 hw₀).2
    have hother : ∀ w ∈ m.filter (· ≠ w₀), cIm ≤ ‖(x : ℂ) - w‖ := fun w hw ↦ by
      obtain ⟨hwm, hne⟩ := Multiset.mem_filter.1 hw; have hwS := Multiset.mem_toFinset.2 hwm
      by_cases him : w.im = 0
      · have h2δ := hδ₀_bd (w₀, w) (Finset.mem_offDiag.2 ⟨hw₀S, hwS, Ne.symm hne⟩)
        have htri := norm_sub_le_norm_sub_add_norm_sub w₀ (x : ℂ) w
        rw [norm_sub_rev w₀ (x : ℂ)] at htri; exact (min_le_left _ _).trans (by linarith)
      · exact him_le w hwS him
    have hprod_other : cIm ^ m.card ≤ ((m.filter (· ≠ w₀)).map fun w ↦ ‖(x : ℂ) - w‖).prod :=
      (pow_le_pow_of_le_one hcIm_pos.le hcIm_le1 (Multiset.card_le_card (m.filter_le _))).trans
        (by simpa using Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hcIm_pos.le) hother)
    have hw₀_dist : cR' / (q : ℝ) ^ κ ≤ ‖(x : ℂ) - w₀‖ := by
      have hnorm_eq : ‖(x : ℂ) - w₀‖ = |w₀.re - x| := by
        conv_lhs => rw [← (Complex.ext rfl hw₀_im.symm : (w₀.re : ℂ) = w₀)]
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      rw [hnorm_eq]; exact (div_le_div_of_nonneg_right (hcR'_bd ⟨w₀, hw₀⟩
        (Finset.mem_attach _ _)) (Real.rpow_nonneg hqpos.le _)).trans (hc_bd ⟨w₀, hw₀⟩ p_num q hq)
    have hpow_w₀ : cR' ^ r / (q : ℝ) ^ ((r : ℝ) * κ) ≤ ‖(x : ℂ) - w₀‖ ^ m.count w₀ := by
      rw [show cR' ^ r / (q : ℝ) ^ ((r : ℝ) * κ) = (cR' / (q : ℝ) ^ κ) ^ r by
        rw [div_pow, ← Real.rpow_natCast _ r, ← Real.rpow_natCast ((q : ℝ) ^ κ) r,
          ← Real.rpow_mul hqpos.le, mul_comm κ (r : ℝ)]]
      exact (pow_le_pow_of_le_one (by positivity)
        ((div_le_self hcR'_pos.le (Real.one_le_rpow hq1 hκ)).trans hcR'_le1)
        (count_le_maxRealRootMultiplicity (Multiset.mem_toFinset.1 hw₀S) hw₀_im)).trans
        (pow_le_pow_left₀ (by positivity) hw₀_dist _)
    rw [multiset_prod_split_eq_count m (fun w ↦ ‖(x : ℂ) - w‖) w₀,
      show cIm ^ m.card * cR' ^ r / (q : ℝ) ^ ((r : ℝ) * κ) =
        (cR' ^ r / (q : ℝ) ^ ((r : ℝ) * κ)) * cIm ^ m.card by ring]
    exact mul_le_mul hpow_w₀ hprod_other (pow_nonneg hcIm_pos.le _) (pow_nonneg (norm_nonneg _) _)
  · push Not at hnear
    have hall : ∀ w ∈ m, cIm ≤ ‖(x : ℂ) - w‖ := fun w hw ↦ by
      have hwS := Multiset.mem_toFinset.2 hw; by_cases him : w.im = 0
      · exact (min_le_left _ _).trans (hnear w (Finset.mem_filter.2 ⟨hwS, him⟩))
      · exact him_le w hwS him
    exact (div_le_self (by positivity)
      (Real.one_le_rpow hq1 (mul_nonneg (Nat.cast_nonneg _) hκ))).trans
      ((mul_le_mul_of_nonneg_left (pow_le_one₀ hcR'_pos.le hcR'_le1) (by positivity)).trans (by
        simpa using Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ hcIm_pos.le) hall))

/-- Quantitative polynomial lower bound `C * freqSq n ^ ((p - r * κ) / 2) ≤ ‖P(n)‖` derived
from a uniform Diophantine approximation bound of exponent `κ` on all real roots of `P(x, 1)`. -/
theorem lowerBound_of_root_diophantine {P : MvPolynomial (Fin 2) ℂ} {p : ℕ}
    (hP : P.IsHomogeneous p) (h10 : MvPolynomial.eval ![1, 0] P ≠ 0) {κ : ℝ} (hκ : 0 ≤ κ)
    (hroots : ∀ α : ℝ, IsRealRoot P α → ∃ C > (0 : ℝ),
      ∀ (p_num : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ κ ≤ |α - (p_num : ℝ) / q|) :
    ∃ C > (0 : ℝ), ∀ n : Fin 2 → ℤ, n ≠ 0 →
      C * freqSq n ^ (((p : ℝ) - (maxRealRootMultiplicity P : ℝ) * κ) / 2) ≤
        ‖MvPolynomial.eval (fun i ↦ (n i : ℂ)) P‖ := by
  classical
  obtain ⟨_, hdeg, hlc⟩ := slicePoly_ne_zero_of_eval_ne_zero hP h10
  have hsplit : (slicePoly P).Splits := IsAlgClosed.splits _
  let m := (slicePoly P).roots
  have hm_card : m.card = p := by rw [← hsplit.natDegree_eq_card_roots, hdeg]
  obtain ⟨Cs, hCs_pos, hprod⟩ := roots_prod_diophantine_lowerBound hκ hroots
  let R₀ := 1 + 2 * (m.map (‖·‖)).sum
  have hR₀1 : 1 ≤ R₀ := by
    have hsum0 : 0 ≤ (m.map (‖·‖)).sum := Multiset.sum_nonneg fun _ hx ↦ by
      rcases Multiset.mem_map.1 hx with ⟨u, _, rfl⟩; exact norm_nonneg u
    linarith
  let r := maxRealRootMultiplicity P; let k₁ := ((p : ℝ) - (r : ℝ) * κ) / 2
  have hk₁_le : k₁ ≤ (p : ℝ) / 2 := by dsimp only [k₁]; linarith [mul_nonneg (Nat.cast_nonneg r) hκ]
  let c_near := ‖MvPolynomial.eval ![1, 0] P‖ * Cs / max 1 ((R₀ ^ 2 + 1) ^ k₁)
  let c_far := ‖MvPolynomial.eval ![1, 0] P‖ / (2 ^ p * (2 : ℝ) ^ ((p : ℝ) / 2))
  let C₀ := min ‖MvPolynomial.eval ![1, 0] P‖ (min c_near c_far)
  have hC₀ : 0 < C₀ := lt_min (norm_pos_iff.2 h10) (lt_min
    (div_pos (mul_pos (norm_pos_iff.2 h10) hCs_pos) (lt_max_of_lt_left zero_lt_one))
    (div_pos (norm_pos_iff.2 h10) (mul_pos (by positivity) (Real.rpow_pos_of_pos (by norm_num) _))))
  have hpos_half : ∀ (p_num : ℤ) (q : ℕ), 0 < q →
      C₀ * freqSq ![p_num, (q : ℤ)] ^ k₁ ≤ ‖evZ P ![p_num, (q : ℤ)]‖ := fun p_num q hq ↦ by
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hfreq1 : 1 ≤ freqSq ![p_num, (q : ℤ)] :=
      one_le_freqSq_of_ne_zero (fun h0 ↦ by have := congrFun h0 1; simp at this; omega)
    rw [evZ, norm_eval_int_nat_eq_prod hP hsplit hlc p_num hq]
    by_cases hfar : R₀ ≤ |(p_num : ℝ) / q|
    · have hq_le_p : (q : ℝ) ≤ |(p_num : ℝ)| := by
        rw [abs_div, abs_of_pos hqpos, le_div_iff₀ hqpos] at hfar
        exact (le_mul_of_one_le_left hqpos.le hR₀1).trans hfar
      have hfreq_le : freqSq ![p_num, (q : ℤ)] ≤ 2 * (p_num : ℝ) ^ 2 := by
        rw [freqSq_def]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_natCast]
        linarith [(by rw [← sq_abs (p_num : ℝ)]; exact pow_le_pow_left₀ hqpos.le hq_le_p 2 :
          (q : ℝ) ^ 2 ≤ (p_num : ℝ) ^ 2)]
      have hfreq_p : freqSq ![p_num, (q : ℤ)] ^ ((p : ℝ) / 2) ≤
          (2 : ℝ) ^ ((p : ℝ) / 2) * |(p_num : ℝ)| ^ p := by
        have hmul :=
          Real.rpow_le_rpow (freqSq_nonneg _) hfreq_le (by positivity : (0 : ℝ) ≤ (p : ℝ) / 2)
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _), ← sq_abs (p_num : ℝ),
          ← Real.rpow_natCast |(p_num : ℝ)| 2, ← Real.rpow_mul (abs_nonneg _)] at hmul
        simpa [show (2 : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by ring, Real.rpow_natCast] using hmul
      have hroot_ge : ∀ w ∈ m, |(p_num : ℝ) / q| / 2 ≤ ‖((p_num : ℝ) / q : ℂ) - w‖ := fun w hw ↦ by
        have hw_le := Multiset.single_le_sum (fun _ hx ↦ by
          rcases Multiset.mem_map.1 hx with ⟨u, _, rfl⟩; exact norm_nonneg u)
          ‖w‖ (Multiset.mem_map_of_mem _ hw)
        have hnorm_x : ‖((p_num : ℝ) / q : ℂ)‖ = |(p_num : ℝ) / q| := by
          rw [show ((p_num : ℝ) / q : ℂ) = (((p_num : ℝ) / q : ℝ) : ℂ) from by push_cast; rfl,
            Complex.norm_real, Real.norm_eq_abs]
        have htri := hnorm_x ▸ norm_sub_norm_le ((p_num : ℝ) / q : ℂ) w
        have hhalf : ‖w‖ ≤ |(p_num : ℝ) / q| / 2 := by dsimp only [R₀] at hfar; linarith
        linarith
      have hprod_ge :
          (|(p_num : ℝ) / q| / 2) ^ p ≤ (m.map fun w ↦ ‖((p_num : ℝ) / q : ℂ) - w‖).prod := by
        rw [← hm_card]
        simpa using Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ by positivity) hroot_ge
      have hq_cancel : (q : ℝ) ^ p * (|(p_num : ℝ) / q| / 2) ^ p = |(p_num : ℝ)| ^ p / 2 ^ p := by
        rw [div_pow, abs_div, abs_of_pos hqpos, div_pow]; field_simp [hqpos.ne']
      calc C₀ * freqSq ![p_num, (q : ℤ)] ^ k₁ ≤ c_far * freqSq ![p_num, (q : ℤ)] ^ ((p : ℝ) / 2) :=
            mul_le_mul ((min_le_right _ _).trans (min_le_right _ _))
              (Real.rpow_le_rpow_of_exponent_le hfreq1 hk₁_le) (by positivity) (by positivity)
        _ ≤ (q : ℝ) ^ p * (‖MvPolynomial.eval ![1, 0] P‖ * (|(p_num : ℝ) / q| / 2) ^ p) := by
            refine (mul_le_mul_of_nonneg_left hfreq_p (by positivity)).trans_eq ?_
            rw [mul_left_comm ((q : ℝ) ^ p), hq_cancel]; dsimp only [c_far]; field_simp
        _ ≤ (q : ℝ) ^ p * (‖MvPolynomial.eval ![1, 0] P‖ *
              (m.map fun w ↦ ‖((p_num : ℝ) / q : ℂ) - w‖).prod) := by gcongr
    · push Not at hfar
      have hq_exp : (q : ℝ) ^ p * (Cs / (q : ℝ) ^ ((r : ℝ) * κ)) = Cs * (q : ℝ) ^ (2 * k₁) := by
        rw [show (2 * k₁ : ℝ) = (p : ℝ) - (r : ℝ) * κ from by dsimp only [k₁]; ring,
          Real.rpow_sub hqpos, Real.rpow_natCast]; ring
      have hmin_le : C₀ * max 1 ((R₀ ^ 2 + 1) ^ k₁) ≤ ‖MvPolynomial.eval ![1, 0] P‖ * Cs :=
        (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _))
          (le_trans zero_le_one (le_max_left _ _))).trans
          (by dsimp only [c_near]; rw [div_mul_cancel₀ _ (lt_max_of_lt_left zero_lt_one).ne'])
      calc C₀ * freqSq ![p_num, (q : ℤ)] ^ k₁
          ≤ (C₀ * max 1 ((R₀ ^ 2 + 1) ^ k₁)) * (q : ℝ) ^ (2 * k₁) :=
            (mul_le_mul_of_nonneg_left (freqSq_rpow_le_of_ratio_le hq hfar.le k₁).1 hC₀.le).trans_eq
              (by ring)
        _ ≤ (q : ℝ) ^ p * (‖MvPolynomial.eval ![1, 0] P‖ * (Cs / (q : ℝ) ^ ((r : ℝ) * κ))) := by
            rw [mul_left_comm ((q : ℝ) ^ p), hq_exp]
            exact (mul_le_mul_of_nonneg_right hmin_le (Real.rpow_nonneg hqpos.le _)).trans_eq
              (by ring)
        _ ≤ (q : ℝ) ^ p * (‖MvPolynomial.eval ![1, 0] P‖ *
              (m.map fun w ↦ ‖((p_num : ℝ) / q : ℂ) - w‖).prod) := by gcongr; exact hprod p_num q hq
  refine ⟨C₀, hC₀, fun n hn ↦ ?_⟩
  rcases lt_trichotomy (n 1) 0 with hn1_lt | hn1_eq | hn1_gt
  · lift -(n 1) to ℕ using (by omega) with q hq
    have hPneg : ‖evZ P (-n)‖ = ‖evZ P n‖ := by
      rw [evZ, evZ, show (fun i ↦ ((-n) i : ℂ)) = fun i ↦ (-1 : ℂ) * (n i : ℂ) from by
        funext i; simp, eval_smul_of_isHomogeneous hP, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul]
    have hspec := hpos_half (-(n 0)) q (by omega)
    rw [show ![-(n 0), (q : ℤ)] = -n from by ext i; fin_cases i <;> simp [hq], freqSq_neg] at hspec
    simpa only [k₁, hPneg] using hspec
  · have hP_eval : ‖evZ P n‖ = ‖(n 0 : ℂ)‖ ^ p * ‖MvPolynomial.eval ![1, 0] P‖ := by
      rw [evZ, show (fun i ↦ (n i : ℂ)) = ![(n 0 : ℂ), 0] from by
          ext i; fin_cases i <;> simp [hn1_eq],
        eval_zero_right_of_isHomogeneous hP (n 0 : ℂ), norm_mul, norm_pow]
    have hfreq_eq : freqSq n = ‖(n 0 : ℂ)‖ ^ 2 := by
      rw [freqSq_def, hn1_eq]; simp [Complex.norm_intCast]
    have hrpow_le : freqSq n ^ k₁ ≤ ‖(n 0 : ℂ)‖ ^ p := by
      refine (Real.rpow_le_rpow_of_exponent_le (one_le_freqSq_of_ne_zero hn) hk₁_le).trans_eq ?_
      rw [hfreq_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]
      push_cast; rw [show (2 : ℝ) * ((p : ℝ) / 2) = (p : ℝ) by ring, Real.rpow_natCast]
    exact (mul_le_mul (min_le_left _ _) hrpow_le (Real.rpow_nonneg (freqSq_nonneg _) _)
      (norm_nonneg _)).trans_eq (by rw [hP_eval, mul_comm])
  · lift n 1 to ℕ using hn1_gt.le with q hq
    simpa only [k₁, show ![n 0, (q : ℤ)] = n from by ext i; fin_cases i <;> simp [hq]] using
      hpos_half (n 0) q (by omega)

/-- **Repaired rational-approximation criterion for torus hypoellipticity**: `P` homogeneous of
degree `p` is torus-hypoelliptic iff `P(1, 0) ≠ 0` and every real root `α` of `P(x, 1)` satisfies
a polynomial rational-approximation lower bound `C / q ^ k ≤ |α - p_num / q|`. -/
theorem prop6_hypoelliptic_iff (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p) :
    IsTorusHypoelliptic P ↔ MvPolynomial.eval ![1, 0] P ≠ 0 ∧
      ∀ α : ℝ, IsRealRoot P α → ∃ C > (0 : ℝ), ∃ k : ℝ, ∀ (p_num : ℤ) (q : ℕ), 0 < q →
        C / (q : ℝ) ^ k ≤ |α - (p_num : ℝ) / q| := by
  constructor
  · intro hL; obtain ⟨C, hC, k₁, hbound⟩ := (lemma1_hypoelliptic_iff P p hP).1 hL
    have hP10 : MvPolynomial.eval ![1, 0] P ≠ 0 := by
      have h := eval_ne_zero_of_isTorusHypoelliptic hP hL (n := ![1, 0])
        (fun h0 ↦ by simpa using congrFun h0 0)
      rwa [show (fun i : Fin 2 ↦ ((![1, 0] : Fin 2 → ℤ) i : ℂ)) = ![1, 0] from by
        ext i; fin_cases i <;> simp] at h
    refine ⟨hP10, fun α hα ↦ ?_⟩
    obtain ⟨hf0, _, hlc⟩ := slicePoly_ne_zero_of_eval_ne_zero hP hP10
    have hsplit : (slicePoly P).Splits := IsAlgClosed.splits _
    have hmem : (α : ℂ) ∈ (slicePoly P).roots := (Polynomial.mem_roots hf0).2 hα
    let rem := (slicePoly P).roots.erase (α : ℂ)
    let M := ‖(slicePoly P).leadingCoeff‖ * (rem.map fun w ↦ 1 + ‖(α : ℂ) - w‖).prod
    have hMpos : 0 < M := mul_pos (norm_pos_iff.2 (Polynomial.leadingCoeff_ne_zero.2 hf0))
      (Multiset.prod_pos fun x hx ↦ by
        rcases Multiset.mem_map.1 hx with ⟨u, _, rfl⟩; linarith [norm_nonneg ((α : ℂ) - u)])
    let c₁ := (max 1 (((|α| + 1) ^ 2 + 1) ^ (-k₁)))⁻¹
    have hc₁ : 0 < c₁ := inv_pos.2 (lt_max_of_lt_left zero_lt_one)
    let C' := min 1 (C * c₁ / M); have hC' : 0 < C' := lt_min zero_lt_one (by positivity)
    refine ⟨C', hC', max ((p : ℝ) - 2 * k₁) 0, fun p_num q hq ↦ ?_⟩
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    by_cases hfar : 1 ≤ |α - (p_num : ℝ) / q|
    · exact ((div_le_self hC'.le (Real.one_le_rpow hq1 (le_max_right _ _))).trans
        (min_le_left _ _)).trans hfar
    · push Not at hfar; let n : Fin 2 → ℤ := ![p_num, (q : ℤ)]
      have hn0 : n ≠ 0 := by intro h0; have := congrFun h0 1; simp [n] at this; omega
      have hxp : |(p_num : ℝ) / q| ≤ |α| + 1 := by
        have htri := abs_sub_abs_le_abs_sub ((p_num : ℝ) / q) α; rw [abs_sub_comm] at htri; linarith
      have hfreq_k₁ : c₁ * (q : ℝ) ^ (2 * k₁) ≤ freqSq n ^ k₁ :=
        (inv_mul_le_iff₀ (lt_max_of_lt_left zero_lt_one)).2 (freqSq_rpow_le_of_ratio_le hq hxp k₁).2
      have hPn_lo : C * c₁ * (q : ℝ) ^ (2 * k₁) ≤ ‖evZ P n‖ := by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hfreq_k₁ hC.le).trans (hbound n hn0)
      have hPn_hi : ‖evZ P n‖ ≤ (q : ℝ) ^ p * M * |α - (p_num : ℝ) / q| := by
        rw [evZ, norm_eval_int_nat_eq_prod hP hsplit hlc p_num hq, ← Multiset.cons_erase hmem,
          Multiset.map_cons, Multiset.prod_cons]
        have hdiff : ‖((p_num : ℝ) / q : ℂ) - (α : ℂ)‖ = |α - (p_num : ℝ) / q| := by
          rw [show ((p_num : ℝ) / q : ℂ) - (α : ℂ) = (((p_num : ℝ) / q - α : ℝ) : ℂ) from by
            push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        have hrem_le : (rem.map fun w ↦ ‖((p_num : ℝ) / q : ℂ) - w‖).prod ≤
            (rem.map fun w ↦ 1 + ‖(α : ℂ) - w‖).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ by
            have htri := norm_sub_le_norm_sub_add_norm_sub ((p_num : ℝ) / q : ℂ) (α : ℂ) w
            rw [hdiff] at htri; linarith
        rw [hdiff, ← hlc]; dsimp only [M]
        exact (by gcongr : (q : ℝ) ^ p * (‖(slicePoly P).leadingCoeff‖ *
          (|α - (p_num : ℝ) / q| * (rem.map fun w ↦ ‖((p_num : ℝ) / q : ℂ) - w‖).prod)) ≤
          (q : ℝ) ^ p * (‖(slicePoly P).leadingCoeff‖ *
          (|α - (p_num : ℝ) / q| * (rem.map fun w ↦ 1 + ‖(α : ℂ) - w‖).prod))).trans_eq (by ring)
      have hfin : (C * c₁ / M) / (q : ℝ) ^ ((p : ℝ) - 2 * k₁) ≤ |α - (p_num : ℝ) / q| := by
        have hq_exp : (q : ℝ) ^ (2 * k₁) / (q : ℝ) ^ p = ((q : ℝ) ^ ((p : ℝ) - 2 * k₁))⁻¹ := by
          rw [← Real.rpow_natCast (q : ℝ) p, ← Real.rpow_sub hqpos, ← Real.rpow_neg hqpos.le]
          congr 1; ring
        have h2 : (C * c₁ / M) * ((q : ℝ) ^ (2 * k₁) / (q : ℝ) ^ p) ≤ |α - (p_num : ℝ) / q| := by
          rw [div_mul_div_comm, div_le_iff₀ (by positivity)]; linarith [hPn_lo.trans hPn_hi]
        rwa [hq_exp, ← div_eq_mul_inv] at h2
      exact (div_le_div₀ (by positivity) (min_le_right _ _) (Real.rpow_pos_of_pos hqpos _)
        (Real.rpow_le_rpow_of_exponent_le hq1 (le_max_left _ _))).trans hfin
  · rintro ⟨hP10, hroots⟩
    classical
    rw [lemma1_hypoelliptic_iff P p hP]
    let realRoots := (slicePoly P).roots.toFinset.filter fun w : ℂ ↦ w.im = 0
    have hper : ∀ w : {w : ℂ // w ∈ realRoots}, ∃ C > (0 : ℝ), ∃ k : ℝ,
        ∀ (p_num : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ k ≤ |w.1.re - (p_num : ℝ) / q| := by
      rintro ⟨w, hw⟩; exact hroots w.re (by
        have hwre : (w.re : ℂ) = w := Complex.ext rfl (Finset.mem_filter.1 hw).2.symm
        rw [isRealRoot_def, hwre]
        exact Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 (Finset.mem_filter.1 hw).1))
    choose c hc k hk using hper
    obtain ⟨kmax, hkmax0, hkmax_bd⟩ := finset_nonneg_max realRoots.attach k
    have hroots' : ∀ α : ℝ, IsRealRoot P α → ∃ C > (0 : ℝ),
        ∀ (p_num : ℤ) (q : ℕ), 0 < q → C / (q : ℝ) ^ kmax ≤ |α - (p_num : ℝ) / q| := fun α hα ↦ by
      obtain ⟨hf0, _, _⟩ := slicePoly_ne_zero_of_eval_ne_zero hP hP10
      have hmem : (α : ℂ) ∈ realRoots :=
        Finset.mem_filter.2 ⟨Multiset.mem_toFinset.2 ((Polynomial.mem_roots hf0).2 hα), rfl⟩
      refine ⟨c ⟨(α : ℂ), hmem⟩, hc _, fun p_num q hq ↦ ?_⟩
      exact (div_le_div_of_nonneg_left (hc _).le (Real.rpow_pos_of_pos (by exact_mod_cast hq) _)
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
          (hkmax_bd _ (Finset.mem_attach _ _)))).trans (hk ⟨(α : ℂ), hmem⟩ p_num q hq)
    obtain ⟨C, hC, hbd⟩ := lowerBound_of_root_diophantine hP hP10 hkmax0 hroots'
    exact ⟨C, hC, _, hbd⟩

/-- Rational-argument version of the repaired rational-approximation criterion. -/
theorem prop6_hypoelliptic_iff_rat (P : MvPolynomial (Fin 2) ℂ) (p : ℕ) (hP : P.IsHomogeneous p) :
    IsTorusHypoelliptic P ↔ MvPolynomial.eval ![1, 0] P ≠ 0 ∧
      ∀ α : ℝ, IsRealRoot P α →
        ∃ C > (0 : ℝ), ∃ k : ℝ, ∀ r : ℚ, C / (r.den : ℝ) ^ k ≤ |α - (r : ℝ)| := by
  rw [prop6_hypoelliptic_iff P p hP]
  refine and_congr_right fun _ ↦ forall₂_congr fun α _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hC, k, h⟩
    exact ⟨C, hC, k, fun r ↦ by simpa [Rat.cast_def] using h r.num r.den r.pos⟩
  · rintro ⟨C, hC, k, h⟩; refine ⟨C, hC, max k 0, fun p_num q hq ↦ ?_⟩
    set r : ℚ := (p_num : ℚ) / q
    have hden : r.den ≤ q := by
      have hdvd := Rat.den_dvd p_num q; rw [Rat.divInt_eq_div] at hdvd
      exact Nat.le_of_dvd hq (Int.natCast_dvd_natCast.1 hdvd)
    calc C / (q : ℝ) ^ max k 0 ≤ C / (r.den : ℝ) ^ max k 0 :=
          div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos (by exact_mod_cast r.pos) _)
            (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hden) (le_max_right _ _))
      _ ≤ C / (r.den : ℝ) ^ k :=
          div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos (by exact_mod_cast r.pos) _)
            (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast r.pos) (le_max_left _ _))
      _ ≤ |α - (p_num : ℝ) / q| := by simpa [r] using h r

/-- Strict neighborhood form of the repaired rational-approximation criterion. -/
theorem prop6_hypoelliptic_iff_strict (P : MvPolynomial (Fin 2) ℂ) (p : ℕ)
    (hP : P.IsHomogeneous p) :
    IsTorusHypoelliptic P ↔ MvPolynomial.eval ![1, 0] P ≠ 0 ∧
      ∀ α : ℝ, IsRealRoot P α →
        ∃ C > (0 : ℝ), ∃ k : ℝ, ∃ δ > (0 : ℝ), ∀ (p_num : ℤ) (q : ℕ), 0 < q →
          |α - (p_num : ℝ) / q| < δ → C / (q : ℝ) ^ k < |α - (p_num : ℝ) / q| := by
  rw [prop6_hypoelliptic_iff P p hP]
  refine and_congr_right fun _ ↦ forall₂_congr fun α _ ↦ ⟨?_, ?_⟩
  · rintro ⟨C, hC, k, h⟩; refine ⟨C / 2, half_pos hC, k, 1, zero_lt_one, fun p_num q hq _ ↦ ?_⟩
    exact (div_lt_div_of_pos_right (half_lt_self hC)
      (Real.rpow_pos_of_pos (by exact_mod_cast hq) k)).trans_le (h p_num q hq)
  · rintro ⟨C, hC, k, δ, hδ, h⟩; refine ⟨min C δ, lt_min hC hδ, max k 0, fun p_num q hq ↦ ?_⟩
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    by_cases hnear : |α - (p_num : ℝ) / q| < δ
    · exact (div_le_div₀ hC.le (min_le_left _ _) (Real.rpow_pos_of_pos (by linarith) _)
        (Real.rpow_le_rpow_of_exponent_le hq1 (le_max_left _ _))).trans (h p_num q hq hnear).le
    · push Not at hnear; exact ((div_le_self (le_min hC.le hδ.le)
        (Real.one_le_rpow hq1 (le_max_right _ _))).trans (min_le_right _ _)).trans hnear

end Proposition6

end Papers.arxiv_2407_01632

end
