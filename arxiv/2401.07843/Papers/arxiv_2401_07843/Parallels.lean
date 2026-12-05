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
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.CompactFlows
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2401_07843.Classification
public import Papers.arxiv_2401_07843.Defs
public import Papers.arxiv_2401_07843.InvariantCurves
public import Papers.arxiv_2401_07843.TorusCharts

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Papers.arxiv_2401_07843.PseudoType

/-!
# Invariant Parallels, Cubic Kolmogorov Planes, and Periodic Parallel Orbits

Algebraic and dynamical theory of invariant parallel planes and parallel circles on the embedded
torus $\mathbb{T}^2_a \subset \mathbb{R}^3$ ($a > 1$) for Supriyo Jana, *"Characterization and
dynamics of certain classes of polynomial vector fields on the torus"* (`arXiv:2401.07843`,
`manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.parallelPlanePoly_irreducible`,
  `Papers.arxiv_2401_07843.finite_invariantParallelPlanes_iff_chi_two_ne_zero`,
  `Papers.arxiv_2401_07843.finite_invariantParallels_iff_chi_two_ne_zero`,
  `Papers.arxiv_2401_07843.isInvariantParallel_of_isPseudoType`: irreducibility of `z - k`,
  finiteness and degree bounds for invariant parallels, and pseudo-type-$n$ parallel invariance.
* `Papers.arxiv_2401_07843.cubic_kolmogorov_invariant_planes`,
  `Papers.arxiv_2401_07843.cubic_kolmogorov_invariantMeridian_singular_and_not_periodic`,
  `Papers.arxiv_2401_07843.cubic_kolmogorov_invariantParallel_singular_and_not_periodic`:
  invariant planes and non-periodicity of meridians and parallels for cubic Kolmogorov fields.
* `Papers.arxiv_2401_07843.cubic_two_invariantParallelPlanes_normalForm`,
  `Papers.arxiv_2401_07843.ncard_invariantParallelPlanes_cubic_le_two`,
  `Papers.arxiv_2401_07843.isPeriodicOrbitIn_topParallel_twoParallelCubicField_iff`,
  `Papers.arxiv_2401_07843.isPeriodicOrbitIn_bottomParallel_twoParallelCubicField_iff`,
  `Papers.arxiv_2401_07843.twoParallelCubicField_periodic_witness`: normal form, sharp bound
  `≤ 2`, periodic-orbit criteria on `z = ±1`, and non-vacuity witness.
* `Papers.arxiv_2401_07843.infinite_invariantParallels_cubic_le_iff`,
  `Papers.arxiv_2401_07843.infinite_invariantParallels_cubic_eq_three_iff`,
  `Papers.arxiv_2401_07843.not_isVecFieldOnTorus_transposed_of_ne_zero`,
  `Papers.arxiv_2401_07843.counterexample_infiniteParallels_transposed`: cubic fields with
  infinitely many invariant parallels and counterexample to the transposed coordinate formula.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`, §§2, 5):
Theorem 2.5 (`\label{kolm-mer-par}`, L197–199, L632–640), Remark 5.6 (L641–643), cubic bound `≤ 2`
(L201–203), pseudo-type-$n$ invariance (L652), Theorem 2.6 (`\label{parallel-periodic}`,
`\eqref{1.4}`, L204–216, L653–673), and Theorem 5.8 (`\label{infinite-par}`, L674–684).

## Formalization Notes

* **Statement discrepancy in Theorem 5.8 (`\label{infinite-par}`, `manuscript_rev2.tex` L675)**:
  The displayed statement writes $P = f x, Q = -f y, R = 0$ with transposed coordinate factors,
  whereas the proof at L681 derives $P = f y, Q = -f x$ from `\eqref{eq:cubic-vfld}` upon setting
  $K = 0$ and $\beta = \gamma = 0$. For $a > 1$ and nonzero $f$ of degree at most $2$,
  $(f x, -f y, 0)$ is not tangent to $\mathbb{T}^2_a$
  (`not_isVecFieldOnTorus_transposed_of_ne_zero`), and `exampleCubicFieldY` ($(y^3, -x y^2, 0)$)
  is a cubic vector field on $\mathbb{T}^2_a$ with infinitely many invariant parallels not of the
  form $(f x, -f y, 0)$ (`counterexample_infiniteParallels_transposed`). Both the degree-$\le 3$
  and exact degree-$3$ forms with $(f y, -f x, 0)$ are proved in
  `infinite_invariantParallels_cubic_le_iff` and `infinite_invariantParallels_cubic_eq_three_iff`.

Developed under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2401_07843
open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial PaperLib.Dynamics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Poly3" => MvPolynomial (Fin 3) ℝ

/-! ### 1. Parallel Polynomial Algebra, Finiteness Criteria, and Pseudo-Type Parallels -/

private lemma isUnit_of_totalDegree_eq_zero {P : Poly3} (hP : P ≠ 0) (hdeg : P.totalDegree = 0) :
    IsUnit P := by
  have hC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg
  rw [hC]; exact (IsUnit.mk0 _ (fun hc0 ↦ hP (by rw [hC, hc0, map_zero]))).map C

/-- Every parallel-plane linear polynomial `parallelPlanePoly k` (`z - k`) is nonzero. -/
theorem parallelPlanePoly_ne_zero (k : ℝ) : parallelPlanePoly k ≠ 0 := fun h0 ↦ by
  have hev := congr_arg (fun q ↦ evalEuclidean q !₂[0, 0, k + 1]) h0
  simp only [evalEuclidean_parallelPlanePoly, evalEuclidean_zero, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hev; linarith

/-- Every parallel-plane polynomial `parallelPlanePoly k` (`z - k`) has total degree `1`. -/
theorem totalDegree_parallelPlanePoly (k : ℝ) : (parallelPlanePoly k).totalDegree = 1 := by
  have hle : (parallelPlanePoly k).totalDegree ≤ 1 := by
    rw [parallelPlanePoly_def]
    exact (totalDegree_sub _ _).trans (max_le (totalDegree_X 2).le (by rw [totalDegree_C]; decide))
  refine le_antisymm hle ?_; by_contra! hlt
  have hhom := homogeneousComponent_eq_zero 1 (parallelPlanePoly k) hlt
  rw [parallelPlanePoly_def, map_sub, homogeneousComponent_eq_self (isHomogeneous_X ℝ 2),
    homogeneousComponent_eq_zero 1 (C k : Poly3) (by rw [totalDegree_C]; decide), sub_zero] at hhom
  exact X_ne_zero (2 : Fin 3) hhom

/-- Every parallel-plane linear polynomial `parallelPlanePoly k` (`z - k`) is irreducible. -/
theorem parallelPlanePoly_irreducible (k : ℝ) : Irreducible (parallelPlanePoly k) := by
  have hne := parallelPlanePoly_ne_zero k; have hdeg := totalDegree_parallelPlanePoly k
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hu.exists_right_inv; have hmul := congr_arg totalDegree hw
    rw [totalDegree_mul_of_isDomain hne (fun hw0 ↦ by simp [hw0] at hw), hdeg,
      totalDegree_one] at hmul; omega
  · have hp : p ≠ 0 := fun h0 ↦ hne (by simp [hpq, h0])
    have hq : q ≠ 0 := fun h0 ↦ hne (by simp [hpq, h0])
    have hmul := congr_arg totalDegree hpq; rw [hdeg, totalDegree_mul_of_isDomain hp hq] at hmul
    exact (show p.totalDegree = 0 ∨ q.totalDegree = 0 by omega).imp
      (isUnit_of_totalDegree_eq_zero hp) (isUnit_of_totalDegree_eq_zero hq)

/-- Distinct heights `k₁ ≠ k₂` give relatively prime parallel-plane polynomials. -/
theorem parallelPlanePoly_isRelPrime_of_ne {k₁ k₂ : ℝ} (hne : k₁ ≠ k₂) :
    IsRelPrime (parallelPlanePoly k₁) (parallelPlanePoly k₂) := by
  rw [(parallelPlanePoly_irreducible k₁).isRelPrime_iff_not_dvd]; rintro ⟨Q, hQ⟩
  have hev := congr_arg (eval ![0, 0, k₁]) hQ
  simp only [parallelPlanePoly_def, map_mul, map_sub, eval_X, eval_C, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, sub_self, zero_mul] at hev; exact hne (by linarith)

/-- Set-level invariance of `parallelPlaneSet k` is equivalent to `IsInvariantParallelPlane χ k`. -/
theorem isInvariantParallelPlaneSet_parallelPlaneSet_iff {χ : Fin 3 → Poly3} {k : ℝ} :
    IsInvariantParallelPlaneSet χ (parallelPlaneSet k) ↔ IsInvariantParallelPlane χ k := by
  rw [isInvariantParallelPlaneSet_iff]
  exact ⟨fun ⟨_, hk', hinv⟩ ↦ parallelPlaneSet_inj.mp hk' ▸ hinv, fun hinv ↦ ⟨k, rfl, hinv⟩⟩

private lemma parallelRadSq_pos {a k : ℝ} (ha : 1 < a) (sgn : Bool) :
    0 < (if sgn then a ^ 2 + Real.sqrt (1 - k ^ 2) else a ^ 2 - Real.sqrt (1 - k ^ 2)) := by
  have hsqrt_le : Real.sqrt (1 - k ^ 2) ≤ 1 := Real.sqrt_le_one.mpr (by nlinarith [sq_nonneg k])
  have hsqrt_nn : 0 ≤ Real.sqrt (1 - k ^ 2) := Real.sqrt_nonneg _
  have ha2 : 1 < a ^ 2 := by nlinarith
  cases sgn <;> simp <;> linarith
private lemma mem_parallelCircle_xAxis {a k : ℝ} (ha : 1 < a) (hk : k ∈ Set.Icc (-1 : ℝ) 1)
    (sgn : Bool) :
    !₂[Real.sqrt (if sgn then a ^ 2 + Real.sqrt (1 - k ^ 2) else a ^ 2 - Real.sqrt (1 - k ^ 2)),
      0, k] ∈ parallelCircle a k sgn := by
  set r2 : ℝ := if sgn then a ^ 2 + Real.sqrt (1 - k ^ 2) else a ^ 2 - Real.sqrt (1 - k ^ 2)
  have hr2_pos : 0 < r2 := parallelRadSq_pos ha sgn
  have hdiff : (r2 - a ^ 2) ^ 2 = 1 - k ^ 2 := by
    have hsq := Real.sq_sqrt (show 0 ≤ 1 - k ^ 2 by nlinarith [hk.1, hk.2])
    cases sgn <;> simp only [r2, ite_true, Bool.false_eq_true, ite_false] <;> nlinarith
  rw [mem_parallelCircle_iff, mem_torusSet_iff]
  refine ⟨?_, by simp, by simp [r2, Real.sq_sqrt hr2_pos.le]⟩
  rw [show (!₂[Real.sqrt r2, 0, k] : ℝ³) 0 = Real.sqrt r2 by simp,
    show (!₂[Real.sqrt r2, 0, k] : ℝ³) 1 = 0 by simp,
    show (!₂[Real.sqrt r2, 0, k] : ℝ³) 2 = k by simp, Real.sq_sqrt hr2_pos.le]; linarith

/-- For `1 < a` and `k ∈ [-1, 1]`, both parallel circles `parallelCircle a k sgn` are nonempty. -/
theorem parallelCircle_nonempty {a k : ℝ} (ha : 1 < a) (hk : k ∈ Set.Icc (-1 : ℝ) 1)
    (sgn : Bool) : (parallelCircle a k sgn).Nonempty := ⟨_, mem_parallelCircle_xAxis ha hk sgn⟩

/-- For `1 < a` and `sgn : Bool`, `k ↦ parallelCircle a k sgn` is injective on `[-1, 1]`. -/
theorem injOn_parallelCircle {a : ℝ} (ha : 1 < a) (sgn : Bool) :
    Set.InjOn (fun k ↦ parallelCircle a k sgn) (Set.Icc (-1 : ℝ) 1) := by
  intro k₁ hk₁ k₂ _ heq; dsimp only at heq; obtain ⟨p, hp₁⟩ := parallelCircle_nonempty ha hk₁ sgn
  exact (mem_parallelCircle_iff.mp hp₁).2.1.symm.trans (mem_parallelCircle_iff.mp (heq ▸ hp₁)).2.1

private lemma prod_parallelPlanePoly_ne_zero_and_deg (S : Finset ℝ) :
    (∏ k ∈ S, parallelPlanePoly k) ≠ 0 ∧
      (∏ k ∈ S, parallelPlanePoly k).totalDegree = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.prod_insert hk, Finset.card_insert_of_notMem hk]
    exact ⟨mul_ne_zero (parallelPlanePoly_ne_zero k) ih.1, by
      rw [totalDegree_mul_of_isDomain (parallelPlanePoly_ne_zero k) ih.1,
        totalDegree_parallelPlanePoly, ih.2, Nat.add_comm]⟩
private lemma finite_and_ncard_le_of_dvd_chi_two {P : Poly3} (hP : P ≠ 0) :
    {k : ℝ | parallelPlanePoly k ∣ P}.Finite ∧
      {k : ℝ | parallelPlanePoly k ∣ P}.ncard ≤ P.totalDegree := by
  classical
  have hcard : ∀ S : Finset ℝ, (S : Set ℝ) ⊆ {k : ℝ | parallelPlanePoly k ∣ P} →
      S.card ≤ P.totalDegree := fun S hS ↦ by
    have hcop : (S : Set ℝ).Pairwise (Function.onFun IsRelPrime parallelPlanePoly) :=
      fun _ _ _ _ hne ↦ parallelPlanePoly_isRelPrime_of_ne hne
    obtain ⟨Q, hQ⟩ := Finset.prod_dvd_of_isRelPrime hcop fun k hk ↦ hS hk
    obtain ⟨hprod_ne, hprod_deg⟩ := prod_parallelPlanePoly_ne_zero_and_deg S
    have hdeg := congr_arg totalDegree hQ
    rw [totalDegree_mul_of_isDomain hprod_ne (fun h0 ↦ hP (by rw [hQ, h0, mul_zero])),
      hprod_deg] at hdeg; omega
  have hfin : {k : ℝ | parallelPlanePoly k ∣ P}.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hSc⟩ := Set.Infinite.exists_subset_card_eq hinf (P.totalDegree + 1)
    have hle := hcard S hS; omega
  exact ⟨hfin, by rw [← hfin.coe_toFinset, Set.ncard_coe_finset]; exact hcard _ (by simp)⟩
private lemma invariantParallelPlaneSet_eq_image (χ : Fin 3 → Poly3) :
    {H | IsInvariantParallelPlaneSet χ H} =
      parallelPlaneSet '' {k : ℝ | parallelPlanePoly k ∣ χ 2} := by
  ext H; simp only [Set.mem_ofPred_eq, isInvariantParallelPlaneSet_iff,
    isInvariantParallelPlane_iff_dvd, Set.mem_image]
  exact ⟨fun ⟨k, hH, hd⟩ ↦ ⟨k, hd, hH.symm⟩, fun ⟨k, hd, hH⟩ ↦ ⟨k, hH.symm, hd⟩⟩
private lemma parallelPlaneSet_injective : Function.Injective parallelPlaneSet :=
  fun _ _ h ↦ parallelPlaneSet_inj.mp h

/-- `χ` admits finitely many invariant parallel planes if and only if `χ 2 ≠ 0`. -/
theorem finite_invariantParallelPlanes_iff_chi_two_ne_zero (χ : Fin 3 → Poly3) :
    {H | IsInvariantParallelPlaneSet χ H}.Finite ↔ χ 2 ≠ 0 := by
  rw [invariantParallelPlaneSet_eq_image]
  refine ⟨fun hfin h0 ↦ ?_, fun hne ↦ (finite_and_ncard_le_of_dvd_chi_two hne).1.image _⟩
  have huniv : {k : ℝ | parallelPlanePoly k ∣ χ 2} = Set.univ := by simp [h0]
  rw [huniv, Set.image_univ] at hfin
  exact Set.infinite_range_of_injective (parallelPlaneSet_injective.comp Nat.cast_injective)
    (hfin.subset (by rintro _ ⟨n, rfl⟩; exact ⟨(n : ℝ), rfl⟩))

/-- Whenever `χ 2 ≠ 0`, `χ` has at most `(χ 2).totalDegree` invariant parallel planes. -/
theorem ncard_invariantParallelPlanes_le_totalDegree {χ : Fin 3 → Poly3} (h2 : χ 2 ≠ 0) :
    {H | IsInvariantParallelPlaneSet χ H}.ncard ≤ (χ 2).totalDegree := by
  rw [invariantParallelPlaneSet_eq_image, Set.ncard_image_of_injective _ parallelPlaneSet_injective]
  exact (finite_and_ncard_le_of_dvd_chi_two h2).2

private lemma seqIcc_mem (n : ℕ) : (1 / ((n : ℝ) + 2)) ∈ Set.Icc (-1 : ℝ) 1 := by
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hge1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ⟨by linarith [div_nonneg zero_le_one hpos.le], div_le_one_of_le₀ hge1 hpos.le⟩
private lemma seqIcc_injective : Function.Injective (fun n : ℕ ↦ (1 / ((n : ℝ) + 2))) := by
  intro m n heq; have hm : ((m : ℝ) + 2) ≠ 0 := by positivity
  have hn : ((n : ℝ) + 2) ≠ 0 := by positivity
  exact Nat.cast_injective (R := ℝ) (by field_simp [hm, hn] at heq; linarith)

/-- For `1 < a`, `χ` admits finitely many invariant parallels on `torusSet a` iff `χ 2 ≠ 0`. -/
theorem finite_invariantParallels_iff_chi_two_ne_zero {a : ℝ} (ha : 1 < a) (χ : Fin 3 → Poly3) :
    {Γ | IsInvariantParallel a χ Γ}.Finite ↔ χ 2 ≠ 0 := by
  refine ⟨fun hfin h0 ↦ ?_, fun hne ↦ ?_⟩
  · have hinj : Function.Injective (fun n : ℕ ↦ parallelCircle a (1 / ((n : ℝ) + 2)) true) :=
      fun m n h ↦ seqIcc_injective (injOn_parallelCircle ha true (seqIcc_mem m) (seqIcc_mem n) h)
    refine Set.infinite_range_of_injective hinj (hfin.subset fun _ ⟨n, h⟩ ↦ h ▸ ?_)
    exact isInvariantParallel_iff.mpr ⟨_, seqIcc_mem n,
      isInvariantParallelPlane_iff_dvd.mpr (by simp [h0]), true, rfl⟩
  · set K := {k : ℝ | parallelPlanePoly k ∣ χ 2}
    have hKfin : K.Finite := (finite_and_ncard_le_of_dvd_chi_two hne).1
    refine ((hKfin.image (fun k ↦ parallelCircle a k true)).union
      (hKfin.image (fun k ↦ parallelCircle a k false))).subset fun Γ hΓ ↦ ?_
    obtain ⟨k, _, hinv, sgn, rfl⟩ := isInvariantParallel_iff.mp hΓ
    have hkK : k ∈ K := isInvariantParallelPlane_iff_dvd.mp hinv
    exact Bool.rec (Or.inr ⟨k, hkK, rfl⟩) (Or.inl ⟨k, hkK, rfl⟩) sgn

/-- For `1 < a`, `χ` admits infinitely many invariant parallels on `torusSet a` iff `χ 2 = 0`. -/
theorem infinite_invariantParallels_iff_chi_two_eq_zero {a : ℝ} (ha : 1 < a) (χ : Fin 3 → Poly3) :
    {Γ | IsInvariantParallel a χ Γ}.Infinite ↔ χ 2 = 0 := by
  rw [Set.Infinite, finite_invariantParallels_iff_chi_two_ne_zero ha, not_not]

/-- Every parallel plane `{z - k = 0}` is invariant under any pseudo-type-`n` vector field `χ`. -/
theorem isInvariantParallelPlane_of_isPseudoType {n : ℕ} {χ : Fin 3 → Poly3}
    (hpt : IsPseudoType n χ) (k : ℝ) : IsInvariantParallelPlane χ k := by
  rw [isInvariantParallelPlane_iff_dvd, (isPseudoType_iff.mp hpt).2.2.2.1]; exact dvd_zero _

/-- Every parallel circle `parallelCircle a k sgn` (`k ∈ [-1, 1]`) is invariant under any
pseudo-type-`n` vector field `χ`. -/
theorem isInvariantParallel_of_isPseudoType {a : ℝ} {n : ℕ} {χ : Fin 3 → Poly3}
    (hpt : IsPseudoType n χ) {k : ℝ} (hk : k ∈ Set.Icc (-1 : ℝ) 1) (sgn : Bool) :
    IsInvariantParallel a χ (parallelCircle a k sgn) :=
  isInvariantParallel_iff.mpr ⟨k, hk, isInvariantParallelPlane_of_isPseudoType hpt k, sgn, rfl⟩

/-- For `1 < a`, every pseudo-type-`n` vector field admits infinitely many invariant parallels. -/
theorem infinite_invariantParallels_of_isPseudoType {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → Poly3} (hpt : IsPseudoType n χ) : {Γ | IsInvariantParallel a χ Γ}.Infinite :=
  (infinite_invariantParallels_iff_chi_two_eq_zero ha χ).mpr (isPseudoType_iff.mp hpt).2.2.2.1

/-! ### 2. Cubic Kolmogorov Invariant Planes, Singular Points, and Non-Periodicity -/

private lemma meridianExtacticPoly_cubicKolmogorov (a c₁ c₂ : ℝ) :
    meridianExtacticPoly (cubicKolmogorovTorusField a c₁ c₂) =
      -C c₁ * X 0 * X 1 * (X 0 ^ 2 + X 1 ^ 2) := by
  rw [meridianExtacticPoly_eq, cubicKolmogorovTorusField_zero, cubicKolmogorovTorusField_one]; ring
private lemma kolm_meridian_coeff_prod_eq_zero {a c₁ c₂ u v : ℝ}
    (hinv : IsInvariantMeridianPlane (cubicKolmogorovTorusField a c₁ c₂) u v) :
    c₁ * u * v = 0 := by
  have huv := (isInvariantMeridianPlane_iff.mp hinv).1
  have hsq : 0 < u ^ 2 + v ^ 2 := huv.elim
    (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
    (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))
  obtain ⟨Q, hQ⟩ := meridianPlanePoly_dvd_meridianExtacticPoly hinv
  rw [meridianExtacticPoly_cubicKolmogorov] at hQ
  have hev := congr_arg (eval ![-v, u, 0]) hQ
  simp only [meridianPlanePoly_def, map_mul, map_neg, map_add, map_pow, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  rw [show u * -v + v * u = 0 by ring, zero_mul] at hev
  exact (mul_eq_zero.mp (by linear_combination hev :
    (c₁ * u * v) * (u ^ 2 + v ^ 2) = 0)).resolve_right hsq.ne'
private lemma kolm_parallel_coeff_mul_eq_zero {a c₁ c₂ k : ℝ} (ha : 1 < a)
    (hinv : IsInvariantParallelPlane (cubicKolmogorovTorusField a c₁ c₂) k) :
    c₂ * k = 0 := by
  obtain ⟨Q, hQ⟩ := isInvariantParallelPlane_iff_dvd.mp hinv
  rw [cubicKolmogorovTorusField_two, parallelPlanePoly_def] at hQ
  have hev1 := congr_arg (eval ![1, 0, k]) hQ; have hev0 := congr_arg (eval ![0, 0, k]) hQ
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, eval_C, eval_X, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_self,
    zero_mul] at hev1 hev0
  have ha2 : 0 < a ^ 2 := by nlinarith
  exact (mul_eq_zero.mp (by linear_combination 2 * hev0 - 2 * hev1 :
    (c₂ * k) * a ^ 2 = 0)).resolve_right ha2.ne'
private lemma isInvariantMeridianPlane_of_kolmogorov {χ : Fin 3 → Poly3}
    (hkolm : IsKolmogorovField χ) :
    IsInvariantMeridianPlane χ 1 0 ∧ IsInvariantMeridianPlane χ 0 1 := by
  obtain ⟨P₀, hP₀⟩ := hkolm.hasCofactor_X 0; obtain ⟨P₁, hP₁⟩ := hkolm.hasCofactor_X 1
  have hm0 : meridianPlanePoly 1 0 = X 0 := by simp [meridianPlanePoly_def]
  have hm1 : meridianPlanePoly 0 1 = X 1 := by simp [meridianPlanePoly_def]
  exact ⟨isInvariantMeridianPlane_iff.mpr ⟨Or.inl one_ne_zero, P₀, hm0 ▸ hP₀⟩,
    isInvariantMeridianPlane_iff.mpr ⟨Or.inr one_ne_zero, P₁, hm1 ▸ hP₁⟩⟩

/-- For `1 < a`, if a cubic Kolmogorov vector field `χ` on `torusSet a` admits finitely many
invariant meridians and parallels, then `{x = 0}` and `{y = 0}` are its only invariant meridian
planes and `{z = 0}` is its only invariant parallel plane. -/
theorem cubic_kolmogorov_invariant_planes {a : ℝ} (ha : 1 < a) {χ : Fin 3 → Poly3}
    (hχ : vecFieldDegree χ ≤ 3) (hkolm : IsKolmogorovField χ) (htorus : IsVecFieldOnTorus a χ)
    (hfinM : {M | IsInvariantMeridian a χ M}.Finite)
    (hfinP : {Γ | IsInvariantParallel a χ Γ}.Finite) :
    {H | IsInvariantMeridianPlaneSet χ H} = {meridianPlaneSet 1 0, meridianPlaneSet 0 1} ∧
      {H | IsInvariantParallelPlaneSet χ H} = {parallelPlaneSet 0} := by
  obtain ⟨c₁, c₂, rfl, _⟩ := (isVecFieldOnTorus_cubic_kolmogorov_iff ha hχ hkolm).mp htorus
  have hE_ne := (finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha _).mp hfinM
  have hc₁ : c₁ ≠ 0 := fun h0 ↦ hE_ne (by rw [meridianExtacticPoly_cubicKolmogorov, h0]; simp)
  have hR_ne := (finite_invariantParallels_iff_chi_two_ne_zero ha _).mp hfinP
  have hc₂ : c₂ ≠ 0 := fun h0 ↦ hR_ne (by simp [cubicKolmogorovTorusField_two, h0])
  obtain ⟨hinv10, hinv01⟩ := isInvariantMeridianPlane_of_kolmogorov hkolm
  refine ⟨Set.Subset.antisymm (fun H hH ↦ ?_) ?_, Set.Subset.antisymm (fun H hH ↦ ?_) ?_⟩
  · obtain ⟨u, v, hinv, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp hH
    have huv := (isInvariantMeridianPlane_iff.mp hinv).1
    have huv0 : u * v = 0 :=
      (mul_eq_zero.mp (by linear_combination kolm_meridian_coeff_prod_eq_zero hinv :
        c₁ * (u * v) = 0)).resolve_left hc₁
    rcases mul_eq_zero.mp huv0 with rfl | rfl
    · have hv : v ≠ 0 := huv.resolve_left (by simp)
      exact Or.inr ((meridianPlaneSet_eq_iff huv (Or.inr one_ne_zero)).mpr
        ⟨v⁻¹, inv_ne_zero hv, by ring, (inv_mul_cancel₀ hv).symm⟩)
    · have hu : u ≠ 0 := huv.resolve_right (by simp)
      exact Or.inl ((meridianPlaneSet_eq_iff huv (Or.inl one_ne_zero)).mpr
        ⟨u⁻¹, inv_ne_zero hu, (inv_mul_cancel₀ hu).symm, by ring⟩)
  · rintro H (rfl | rfl)
    exacts [isInvariantMeridianPlaneSet_iff.mpr ⟨1, 0, hinv10, rfl⟩,
      isInvariantMeridianPlaneSet_iff.mpr ⟨0, 1, hinv01, rfl⟩]
  · obtain ⟨k, rfl, hinv⟩ := isInvariantParallelPlaneSet_iff.mp hH
    simp [(mul_eq_zero.mp (kolm_parallel_coeff_mul_eq_zero ha hinv)).resolve_left hc₂]
  · rintro H rfl; obtain ⟨P₂, hP₂⟩ := hkolm.hasCofactor_X 2
    exact isInvariantParallelPlaneSet_parallelPlaneSet_iff.mpr
      (isInvariantParallelPlane_iff.mpr ⟨P₂, by simpa [parallelPlanePoly_def] using hP₂⟩)

private lemma not_isPeriodicOrbitIn_torusSet_of_inter_singularSet_nonempty {a : ℝ}
    {χ : Fin 3 → Poly3} (htorus : IsVecFieldOnTorus a χ) {C : Set ℝ³}
    (hsing : (C ∩ singularPtSet (realPolyVecField χ)).Nonempty) :
    ¬ IsPeriodicOrbitIn (realPolyVecField χ) (torusSet a) C := fun hper ↦ by
  obtain ⟨K, hK⟩ := isVecFieldOnTorus_iff.mp htorus; obtain ⟨p, hpC, hpS⟩ := hsing
  have hS : IsCompact {x : ℝ³ | evalEuclidean (torusPoly a) x = 0} := by
    rw [← torusSet_def]; exact isCompact_torusSet a
  have hper' : IsPeriodicOrbitIn (realPolyVecField χ)
      {x : ℝ³ | evalEuclidean (torusPoly a) x = 0} C := by rwa [← torusSet_def]
  exact hper'.forall_ne_zero (contDiff_realPolyVecField χ) (contDiff_evalEuclidean (torusPoly a))
    (continuous_evalEuclidean K) (fderiv_torusPoly_realPolyVecField_of_hasCofactor hK) hS p hpC
    (mem_singularPtSet_iff.mp hpS)

/-- Every invariant meridian `M` of a cubic Kolmogorov vector field `χ` on `torusSet a` (`1 < a`)
contains at least one singular point of `χ` and is therefore not a periodic orbit. -/
theorem cubic_kolmogorov_invariantMeridian_singular_and_not_periodic {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → Poly3} (hχ : vecFieldDegree χ ≤ 3) (hkolm : IsKolmogorovField χ)
    (htorus : IsVecFieldOnTorus a χ) {M : Set ℝ³} (hM : IsInvariantMeridian a χ M) :
    (M ∩ singularPtSet (realPolyVecField χ)).Nonempty ∧
      ¬ IsPeriodicOrbitIn (realPolyVecField χ) (torusSet a) M := by
  have hsing : (M ∩ singularPtSet (realPolyVecField χ)).Nonempty := by
    obtain ⟨c₁, c₂, rfl, _⟩ := (isVecFieldOnTorus_cubic_kolmogorov_iff ha hχ hkolm).mp htorus
    obtain ⟨u, v, hinv, hM_or⟩ := isInvariantMeridian_iff.mp hM
    have huv := (isInvariantMeridianPlane_iff.mp hinv).1
    have hsq : 0 < u ^ 2 + v ^ 2 := huv.elim
      (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
      (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))
    set d := Real.sqrt (u ^ 2 + v ^ 2); have hd : 0 < d := Real.sqrt_pos.mpr hsq
    have hnorm1 : (-v / d) ^ 2 + (u / d) ^ 2 = 1 := by
      field_simp [hd.ne']; rw [Real.sq_sqrt hsq.le]; ring
    obtain ⟨c, s, hcs, rfl⟩ : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ M = rayMeridian a c s :=
      hM_or.elim (fun h ↦ ⟨_, _, hnorm1, h⟩) (fun h ↦ ⟨_, _, by linear_combination hnorm1, h⟩)
    have hprod0 :=
      kolm_meridian_coeff_prod_eq_zero ((isInvariantMeridian_rayMeridian_iff ha hcs).mp hM)
    have hcs0 : c₁ = 0 ∨ s = 0 ∨ c = 0 := (mul_eq_zero.mp hprod0).elim
      (fun h ↦ (mul_eq_zero.mp h).imp id fun hs ↦ Or.inl (neg_eq_zero.mp hs))
      (fun hc ↦ Or.inr (Or.inr hc))
    have ha1 : 0 < a ^ 2 + 1 := by positivity
    set r := Real.sqrt (a ^ 2 + 1); let p : ℝ³ := !₂[r * c, r * s, 0]
    refine ⟨p, ?_, ?_⟩
    · rw [mem_rayMeridian_iff, mem_torusSet_iff]
      refine ⟨?_, r, Real.sqrt_pos.mpr ha1, by simp [p], by simp [p]⟩
      have hr : (r * c) ^ 2 + (r * s) ^ 2 = a ^ 2 + 1 := by
        calc (r * c) ^ 2 + (r * s) ^ 2 = r ^ 2 * (c ^ 2 + s ^ 2) := by ring
          _ = a ^ 2 + 1 := by rw [Real.sq_sqrt ha1.le, hcs, mul_one]
      rw [show p 0 = r * c by simp [p], show p 1 = r * s by simp [p],
        show p 2 = 0 by simp [p], hr]; ring
    · rw [mem_singularPtSet_iff, realPolyVecField_eq_zero_iff]; intro i
      rcases hcs0 with rfl | rfl | rfl <;> fin_cases i <;>
        simp [p, evalEuclidean_def, cubicKolmogorovTorusField_zero,
          cubicKolmogorovTorusField_one, cubicKolmogorovTorusField_two]
  exact ⟨hsing, not_isPeriodicOrbitIn_torusSet_of_inter_singularSet_nonempty htorus hsing⟩

/-- Every invariant parallel `Γ` of a cubic Kolmogorov vector field `χ` on `torusSet a` (`1 < a`)
contains at least one singular point of `χ` and is therefore not a periodic orbit. -/
theorem cubic_kolmogorov_invariantParallel_singular_and_not_periodic {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → Poly3} (hχ : vecFieldDegree χ ≤ 3) (hkolm : IsKolmogorovField χ)
    (htorus : IsVecFieldOnTorus a χ) {Γ : Set ℝ³} (hΓ : IsInvariantParallel a χ Γ) :
    (Γ ∩ singularPtSet (realPolyVecField χ)).Nonempty ∧
      ¬ IsPeriodicOrbitIn (realPolyVecField χ) (torusSet a) Γ := by
  have hsing : (Γ ∩ singularPtSet (realPolyVecField χ)).Nonempty := by
    obtain ⟨c₁, c₂, rfl, _⟩ := (isVecFieldOnTorus_cubic_kolmogorov_iff ha hχ hkolm).mp htorus
    obtain ⟨k, hk, hinv, sgn, rfl⟩ := isInvariantParallel_iff.mp hΓ
    have hc2k : c₂ * k = 0 := kolm_parallel_coeff_mul_eq_zero ha hinv
    refine ⟨_, mem_parallelCircle_xAxis ha hk sgn, ?_⟩
    rw [mem_singularPtSet_iff, realPolyVecField_eq_zero_iff]
    rcases mul_eq_zero.mp hc2k with rfl | rfl <;> intro i <;> fin_cases i <;>
      simp [evalEuclidean_def, cubicKolmogorovTorusField_zero,
        cubicKolmogorovTorusField_one, cubicKolmogorovTorusField_two]
  exact ⟨hsing, not_isPeriodicOrbitIn_torusSet_of_inter_singularSet_nonempty htorus hsing⟩

/-! ### 3. Cubic Vector Fields with Two Invariant Parallel Planes and Periodic Parallels -/

private lemma eq_affine_of_totalDegree_le_one {P : Poly3} (hP : P.totalDegree ≤ 1) :
    P = C (P.coeff (Finsupp.single 0 1)) * X 0 + C (P.coeff (Finsupp.single 1 1)) * X 1 +
      C (P.coeff (Finsupp.single 2 1)) * X 2 + C (P.coeff 0) := by
  ext d; simp only [X, C_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
  by_cases hd : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 2 1 ∨ d = 0
  · rcases hd with rfl | rfl | rfl | rfl <;>
      simp [Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0),
        Finsupp.single_eq_zero, (Finsupp.single_ne_zero.mpr one_ne_zero).symm]
  · push Not at hd
    have hP0 : P.coeff d = 0 := by
      by_contra hne
      have hle := (le_totalDegree (mem_support_iff.mpr hne)).trans hP
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hle
      rcases (show (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
          (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) ∨ (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 0) by omega) with
        ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩ | ⟨u, v, w⟩
      · exact hd.1 (by ext j; fin_cases j <;> simp [u, v, w])
      · exact hd.2.1 (by ext j; fin_cases j <;> simp [u, v, w])
      · exact hd.2.2.1 (by ext j; fin_cases j <;> simp [u, v, w])
      · exact hd.2.2.2 (by ext j; fin_cases j <;> simp [u, v, w])
    simp [hP0, hd.1.symm, hd.2.1.symm, hd.2.2.1.symm, hd.2.2.2.symm]
private lemma cubic_parallel_plane_relations {a p q r s β γ k : ℝ} (ha : 1 < a) {f K' : Poly3}
    (hK'_half : C (1 / 2 : ℝ) * K' = C p * X 0 + C q * X 1 + C r * X 2 + C s)
    (hinv : IsInvariantParallelPlane (cubicTorusField a f K' β γ) k) :
    r * k + s = 0 ∧ β = -(a ^ 2 * p / 2) ∧ γ = -(a ^ 2 * q / 2) ∧
      p * (k ^ 2 - 1) = 0 ∧ q * (k ^ 2 - 1) = 0 := by
  obtain ⟨Q, hQ⟩ := isInvariantParallelPlane_iff_dvd.mp hinv
  rw [cubicTorusField_two, hK'_half, parallelPlanePoly_def] at hQ
  have hev : ∀ x y : ℝ, (p * x + q * y + r * k + s) *
      (-(a ^ 2 * (x ^ 2 + y ^ 2)) + k ^ 2 + (a ^ 4 - 1)) -
      2 * (β * x + γ * y) * (x ^ 2 + y ^ 2 - a ^ 2) = 0 := fun x y ↦ by
    have h := congr_arg (eval ![x, y, k]) hQ
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, eval_C, eval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sub_self, zero_mul] at h; linarith
  have ha2 : 0 < a ^ 2 := by nlinarith
  have hc : r * k + s = 0 := (mul_eq_zero.mp (by
    linear_combination hev 1 0 + hev (-1) 0 - 2 * hev 0 0 :
    (-2 * a ^ 2) * (r * k + s) = 0)).resolve_left (by nlinarith)
  have hev' : ∀ x y : ℝ, (p * x + q * y) * (-(a ^ 2 * (x ^ 2 + y ^ 2)) + k ^ 2 + (a ^ 4 - 1)) -
      2 * (β * x + γ * y) * (x ^ 2 + y ^ 2 - a ^ 2) = 0 := fun x y ↦ by
    linear_combination hev x y - (-(a ^ 2 * (x ^ 2 + y ^ 2)) + k ^ 2 + (a ^ 4 - 1)) * hc
  have h10 := hev' 1 0; have h20 := hev' 2 0; have h01 := hev' 0 1; have h02 := hev' 0 2
  have hβ0 : a ^ 2 * p + 2 * β = 0 := by linear_combination -(1 / 6 : ℝ) * (h20 - 2 * h10)
  have hγ0 : a ^ 2 * q + 2 * γ = 0 := by linear_combination -(1 / 6 : ℝ) * (h02 - 2 * h01)
  exact ⟨hc, by linarith, by linarith, by linear_combination h10 + (1 - a ^ 2) * hβ0,
    by linear_combination h01 + (1 - a ^ 2) * hγ0⟩

/-- If a polynomial vector field `χ` of degree at most `3` on `torusSet a` (`1 < a`) admits two
distinct invariant parallel planes, then `χ = twoParallelCubicField a f p q` (`deg f ≤ 2`). -/
theorem cubic_two_invariantParallelPlanes_normalForm {a : ℝ} (ha : 1 < a) {χ : Fin 3 → Poly3}
    (hχ : vecFieldDegree χ ≤ 3) (htorus : IsVecFieldOnTorus a χ)
    (hpar : ∃ k₁ k₂ : ℝ, k₁ ≠ k₂ ∧ IsInvariantParallelPlane χ k₁ ∧
      IsInvariantParallelPlane χ k₂) :
    ∃ (f : Poly3) (p q : ℝ), f.totalDegree ≤ 2 ∧ χ = twoParallelCubicField a f p q := by
  obtain ⟨f, K', β, γ, hf_deg, hK_deg, rfl, _⟩ := (isVecFieldOnTorus_cubic_iff ha hχ).mp htorus
  obtain ⟨k₁, k₂, hne, hinv₁, hinv₂⟩ := hpar
  set H : Poly3 := C (1 / 2 : ℝ) * K'
  have hH_deg : H.totalDegree ≤ 1 := (totalDegree_mul _ _).trans
    (by rw [totalDegree_C, zero_add]; exact (totalDegree_mul_X_two_le_two_iff K').mp hK_deg)
  set p := H.coeff (Finsupp.single 0 1); set q := H.coeff (Finsupp.single 1 1)
  set r := H.coeff (Finsupp.single 2 1); set s := H.coeff 0
  have hH_eq : C (1 / 2 : ℝ) * K' = C p * X 0 + C q * X 1 + C r * X 2 + C s :=
    eq_affine_of_totalDegree_le_one hH_deg
  obtain ⟨hc₁, hβ, hγ, _, _⟩ := cubic_parallel_plane_relations ha hH_eq hinv₁
  obtain ⟨hc₂, _, _, _, _⟩ := cubic_parallel_plane_relations ha hH_eq hinv₂
  have hr : r = 0 := (mul_eq_zero.mp (by
    linear_combination hc₁ - hc₂ : r * (k₁ - k₂) = 0)).resolve_right (sub_ne_zero.mpr hne)
  have hs : s = 0 := by linear_combination hc₁ - k₁ * hr
  have hK'_eq : K' = 2 * (C p * X 0 + C q * X 1) := by
    have h2 : (2 : Poly3) * C (1 / 2 : ℝ) = 1 := by rw [← map_ofNat C 2, ← map_mul]; norm_num
    rw [hr, hs, map_zero, zero_mul, add_zero, add_zero] at hH_eq
    calc K' = (2 * C (1 / 2 : ℝ)) * K' := by rw [h2, one_mul]
      _ = 2 * (C p * X 0 + C q * X 1) := by rw [mul_assoc, hH_eq]
  exact ⟨f, p, q, hf_deg, by rw [hK'_eq, hβ, hγ, ← twoParallelCubicField_eq_cubicTorusField]⟩

/-- The top parallel plane `{z - 1 = 0}` is invariant under `twoParallelCubicField a f p q`. -/
theorem isInvariantParallelPlane_twoParallelCubicField_one (a : ℝ) (f : Poly3) (p q : ℝ) :
    IsInvariantParallelPlane (twoParallelCubicField a f p q) 1 := by
  rw [isInvariantParallelPlane_iff_dvd, twoParallelCubicField_two, parallelPlanePoly_def, C_1]
  exact ⟨(C p * X 0 + C q * X 1) * (X 2 + 1), by ring⟩

/-- The bottom parallel plane `{z + 1 = 0}` is invariant under `twoParallelCubicField a f p q`. -/
theorem isInvariantParallelPlane_twoParallelCubicField_neg_one (a : ℝ) (f : Poly3) (p q : ℝ) :
    IsInvariantParallelPlane (twoParallelCubicField a f p q) (-1) := by
  rw [isInvariantParallelPlane_iff_dvd, twoParallelCubicField_two, parallelPlanePoly_def, map_neg,
    C_1, sub_neg_eq_add]
  exact ⟨(C p * X 0 + C q * X 1) * (X 2 - 1), by ring⟩

/-- When `p ≠ 0 ∨ q ≠ 0`, the invariant parallel planes of `twoParallelCubicField a f p q` are
precisely `{z - 1 = 0}` and `{z + 1 = 0}`. -/
theorem invariantParallelPlanes_twoParallelCubicField_eq (a : ℝ) (f : Poly3) {p q : ℝ}
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    {H | IsInvariantParallelPlaneSet (twoParallelCubicField a f p q) H} =
      {parallelPlaneSet 1, parallelPlaneSet (-1)} := by
  refine Set.Subset.antisymm (fun H hH ↦ ?_) ?_
  · obtain ⟨k, rfl, hinv⟩ := isInvariantParallelPlaneSet_iff.mp hH
    obtain ⟨Q, hQ⟩ := isInvariantParallelPlane_iff_dvd.mp hinv
    rw [twoParallelCubicField_two, parallelPlanePoly_def] at hQ
    have hk1 := congr_arg (eval ![1, 0, k]) hQ; have hk2 := congr_arg (eval ![0, 1, k]) hQ
    simp only [map_mul, map_add, map_sub, map_pow, map_one, eval_C, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_self,
      zero_mul] at hk1 hk2
    have hsq : k ^ 2 - 1 = 0 := hpq.elim
      (fun hp ↦ (mul_eq_zero.mp (by linear_combination hk1 : p * (k ^ 2 - 1) = 0)).resolve_left hp)
      (fun hq ↦ (mul_eq_zero.mp (by linear_combination hk2 : q * (k ^ 2 - 1) = 0)).resolve_left hq)
    exact (sq_eq_one_iff.mp (sub_eq_zero.mp hsq)).imp (congrArg parallelPlaneSet)
      (congrArg parallelPlaneSet)
  · rintro H (rfl | rfl)
    exacts [isInvariantParallelPlaneSet_parallelPlaneSet_iff.mpr
      (isInvariantParallelPlane_twoParallelCubicField_one a f p q),
      isInvariantParallelPlaneSet_parallelPlaneSet_iff.mpr
      (isInvariantParallelPlane_twoParallelCubicField_neg_one a f p q)]

private lemma ncard_pair_parallelPlaneSet :
    ({parallelPlaneSet 1, parallelPlaneSet (-1)} : Set (Set ℝ³)).ncard = 2 :=
  Set.ncard_pair (mt parallelPlaneSet_inj.mp (by norm_num))

/-- Any polynomial vector field `χ` of degree at most `3` on `torusSet a` (`1 < a`) with finitely
many invariant parallel planes has at most `2` invariant parallel planes, and equality holds only
when the invariant parallel planes are `{z - 1 = 0}` and `{z + 1 = 0}`. -/
theorem ncard_invariantParallelPlanes_cubic_le_two {a : ℝ} (ha : 1 < a) {χ : Fin 3 → Poly3}
    (hχ : vecFieldDegree χ ≤ 3) (htorus : IsVecFieldOnTorus a χ)
    (hfin : {H | IsInvariantParallelPlaneSet χ H}.Finite) :
    {H | IsInvariantParallelPlaneSet χ H}.ncard ≤ 2 ∧
      ({H | IsInvariantParallelPlaneSet χ H}.ncard = 2 →
        {H | IsInvariantParallelPlaneSet χ H} = {parallelPlaneSet 1, parallelPlaneSet (-1)}) := by
  by_cases hle1 : {H | IsInvariantParallelPlaneSet χ H}.ncard ≤ 1
  · exact ⟨by omega, fun h2 ↦ absurd h2 (by omega)⟩
  · rw [Set.ncard_le_one_iff hfin] at hle1; push Not at hle1
    obtain ⟨H₁, H₂, hH₁, hH₂, hneH⟩ := hle1
    obtain ⟨k₁, rfl, hinv₁⟩ := isInvariantParallelPlaneSet_iff.mp hH₁
    obtain ⟨k₂, rfl, hinv₂⟩ := isInvariantParallelPlaneSet_iff.mp hH₂
    obtain ⟨f, p, q, _, rfl⟩ := cubic_two_invariantParallelPlanes_normalForm ha hχ htorus
      ⟨k₁, k₂, fun hk ↦ hneH (hk ▸ rfl), hinv₁, hinv₂⟩
    have hR_ne := (finite_invariantParallelPlanes_iff_chi_two_ne_zero _).mp hfin
    have hpq : p ≠ 0 ∨ q ≠ 0 := by
      by_contra! hpq0; apply hR_ne; simp [twoParallelCubicField_two, hpq0.1, hpq0.2]
    have heq := invariantParallelPlanes_twoParallelCubicField_eq a f hpq
    exact ⟨by rw [heq, ncard_pair_parallelPlaneSet], fun _ ↦ heq⟩

private noncomputable def parallelImmersion (a ε θ : ℝ) : ℝ³ :=
  (a * Real.cos θ) • EuclideanSpace.single 0 1 +
    (a * Real.sin θ) • EuclideanSpace.single 1 1 + ε • EuclideanSpace.single 2 1
private lemma parallelImmersion_ofLp_eq (a ε θ : ℝ) :
    (parallelImmersion a ε θ).ofLp = ![a * Real.cos θ, a * Real.sin θ, ε] := by
  ext i; fin_cases i <;> simp [parallelImmersion]
private lemma circle_cos_sin_sq (a θ : ℝ) :
    (a * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2 = a ^ 2 := by
  calc (a * Real.cos θ) ^ 2 + (a * Real.sin θ) ^ 2
      = a ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = a ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
private lemma exists_angle_of_circle {a x y : ℝ} (ha : 0 < a) (hxy : x ^ 2 + y ^ 2 = a ^ 2) :
    ∃ θ : ℝ, x = a * Real.cos θ ∧ y = a * Real.sin θ := by
  let z : ℂ := ⟨x / a, y / a⟩
  have hnorm : ‖z‖ = 1 := (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by
    rw [Complex.sq_norm, Complex.normSq_mk]; field_simp [ha.ne']; linarith)
  have hz_ne : z ≠ 0 := fun hz ↦ by rw [hz, norm_zero] at hnorm; norm_num at hnorm
  have hcos := Complex.cos_arg hz_ne; have hsin := Complex.sin_arg z
  rw [hnorm, div_one] at hcos hsin
  exact ⟨z.arg, by rw [hcos]; dsimp [z]; field_simp [ha.ne'],
    by rw [hsin]; dsimp [z]; field_simp [ha.ne']⟩
private lemma range_parallelImmersion_eq {a ε : ℝ} (ha : 1 < a) (hε : ε ^ 2 = 1) :
    Set.range (parallelImmersion a ε) = {p ∈ torusSet a | p 2 = ε} := by
  ext p; simp only [Set.mem_range, Set.mem_ofPred_eq, mem_torusSet_iff]; constructor
  · rintro ⟨θ, rfl⟩
    rw [show parallelImmersion a ε θ 0 = a * Real.cos θ by simp [parallelImmersion],
      show parallelImmersion a ε θ 1 = a * Real.sin θ by simp [parallelImmersion],
      show parallelImmersion a ε θ 2 = ε by simp [parallelImmersion], circle_cos_sin_sq, hε]
    exact ⟨by ring, rfl⟩
  · rintro ⟨hp, hp2⟩
    have hxy : p 0 ^ 2 + p 1 ^ 2 = a ^ 2 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by rw [hp2, hε] at hp; linarith))
    obtain ⟨θ, hx, hy⟩ := exists_angle_of_circle (by linarith) hxy
    refine ⟨θ, ?_⟩; ext i; fin_cases i <;> simp [parallelImmersion, hx, hy, hp2]
private lemma isPeriodicOrbitIn_parallel_eps_iff {a ε : ℝ} (ha : 1 < a) (hε : ε ^ 2 = 1)
    (f : Poly3) (p q : ℝ) :
    IsPeriodicOrbitIn (realPolyVecField (twoParallelCubicField a f p q)) (torusSet a)
      {pt ∈ torusSet a | pt 2 = ε} ↔
      ∀ x y : ℝ, x ^ 2 + y ^ 2 = a ^ 2 →
        eval ![x, y, ε] f - (1 / 2 : ℝ) * ε * (p * y - q * x) ≠ 0 := by
  let χ := twoParallelCubicField a f p q; set c := parallelImmersion a ε
  have hK : HasCofactor χ (torusPoly a) (2 * (C p * X 0 + C q * X 1) * X 2) := by
    rw [show χ = _ from twoParallelCubicField_eq_cubicTorusField a f p q]
    exact hasCofactor_cubicTorusField a f _ _ _
  have hc_cd : ContDiff ℝ 1 c :=
    (((contDiff_const.mul Real.contDiff_cos).smul contDiff_const).add
      ((contDiff_const.mul Real.contDiff_sin).smul contDiff_const)).add contDiff_const
  have hc_deriv : ∀ θ : ℝ, deriv c θ = (-a * Real.sin θ) • EuclideanSpace.single 0 1 +
      (a * Real.cos θ) • EuclideanSpace.single 1 1 := fun θ ↦ by
    have hd0 : HasDerivAt (fun s ↦ a * Real.cos s) (-a * Real.sin θ) θ := by
      simpa [neg_mul] using (Real.hasDerivAt_cos θ).const_mul a
    exact (((hd0.smul_const (EuclideanSpace.single 0 1)).add
      (((Real.hasDerivAt_sin θ).const_mul a).smul_const (EuclideanSpace.single 1 1))).add_const
      (ε • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).deriv
  have himm : ∀ θ : ℝ, deriv c θ ≠ 0 := fun θ h0 ↦ by
    have hsin : -a * Real.sin θ = 0 := by simpa [hc_deriv θ] using congrArg (fun u : ℝ³ ↦ u 0) h0
    have hcos : a * Real.cos θ = 0 := by simpa [hc_deriv θ] using congrArg (fun u : ℝ³ ↦ u 1) h0
    have hs0 : Real.sin θ = 0 := (mul_eq_zero.mp hsin).resolve_left (by linarith)
    have hc0 : Real.cos θ = 0 := (mul_eq_zero.mp hcos).resolve_left (by linarith)
    have hcs := Real.cos_sq_add_sin_sq θ; rw [hc0, hs0] at hcs; norm_num at hcs
  have hper : Function.Periodic c (2 * Real.pi) := fun θ ↦ by
    simp [c, parallelImmersion, Real.cos_periodic θ, Real.sin_periodic θ]
  let ω : ℝ → ℝ := fun θ ↦ -(eval ![a * Real.cos θ, a * Real.sin θ, ε] f -
    (1 / 2 : ℝ) * ε * (p * (a * Real.sin θ) - q * (a * Real.cos θ)))
  have htan : ∀ θ : ℝ, realPolyVecField χ (c θ) = ω θ • deriv c θ := fun θ ↦ by
    have hxy := circle_cos_sin_sq a θ; ext i; fin_cases i <;> dsimp
    · rw [show (deriv c θ).ofLp 0 = -a * Real.sin θ by simp [hc_deriv θ],
        realPolyVecField_ofLp_apply, evalEuclidean_def, parallelImmersion_ofLp_eq]
      dsimp [χ]; rw [twoParallelCubicField_zero]
      simp only [map_sub, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ω]
      linear_combination (p * ε / 2) * hxy
    · rw [show (deriv c θ).ofLp 1 = a * Real.cos θ by simp [hc_deriv θ],
        realPolyVecField_ofLp_apply, evalEuclidean_def, parallelImmersion_ofLp_eq]
      dsimp [χ]; rw [twoParallelCubicField_one]
      simp only [map_sub, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ω]
      linear_combination (q * ε / 2) * hxy
    · rw [show (deriv c θ).ofLp 2 = 0 by simp [hc_deriv θ], mul_zero,
        realPolyVecField_ofLp_apply, evalEuclidean_def, parallelImmersion_ofLp_eq]
      dsimp [χ]; rw [twoParallelCubicField_two]; simp [hε]
  have hS : IsCompact {pt : ℝ³ | evalEuclidean (torusPoly a) pt = 0} := by
    rw [← torusSet_def]; exact isCompact_torusSet a
  have hrange : Set.range c ⊆ {pt : ℝ³ | evalEuclidean (torusPoly a) pt = 0} := by
    rw [← torusSet_def, range_parallelImmersion_eq ha hε]; exact fun _ h ↦ h.1
  rw [← range_parallelImmersion_eq ha hε, torusSet_def,
    isPeriodicOrbitIn_range_iff_forall_ne_zero (contDiff_realPolyVecField χ)
      (contDiff_evalEuclidean (torusPoly a)) (continuous_evalEuclidean _)
      (fderiv_torusPoly_realPolyVecField_of_hasCofactor hK) hS hc_cd himm
      (mul_pos two_pos Real.pi_pos) hper hrange ⟨ω, htan⟩]
  constructor
  · intro hall x y hxy hzero
    obtain ⟨θ, rfl, rfl⟩ := exists_angle_of_circle (by linarith) hxy
    exact hall (c θ) ⟨θ, rfl⟩ (by rw [htan θ, show ω θ = 0 by dsimp [ω]; linarith, zero_smul])
  · rintro hall _ ⟨θ, rfl⟩ hv0; rw [htan θ, smul_eq_zero] at hv0
    exact hall _ _ (circle_cos_sin_sq a θ) (neg_eq_zero.mp (hv0.resolve_right (himm θ)))

/-- For `1 < a`, `topParallel a` (`{z = 1}`) is a periodic orbit of `twoParallelCubicField a f p q`
on `torusSet a` iff `f(x, y, 1) - (p y - q x) / 2 ≠ 0` on `x² + y² = a²`. -/
theorem isPeriodicOrbitIn_topParallel_twoParallelCubicField_iff {a : ℝ} (ha : 1 < a)
    (f : Poly3) (p q : ℝ) :
    IsPeriodicOrbitIn (realPolyVecField (twoParallelCubicField a f p q)) (torusSet a)
      (topParallel a) ↔ ∀ x y : ℝ, x ^ 2 + y ^ 2 = a ^ 2 →
        eval ![x, y, 1] f - (1 / 2 : ℝ) * (p * y - q * x) ≠ 0 := by
  have htop : topParallel a = {pt ∈ torusSet a | pt 2 = 1} := by ext; simp [mem_topParallel_iff]
  rw [htop, isPeriodicOrbitIn_parallel_eps_iff ha (by norm_num) f p q]; simp only [mul_one]

/-- For `1 < a`, `bottomParallel a` (`{z = -1}`) is a periodic orbit of
`twoParallelCubicField a f p q` on `torusSet a` iff `f(x, y, -1) + (p y - q x) / 2 ≠ 0` on
`x² + y² = a²`. -/
theorem isPeriodicOrbitIn_bottomParallel_twoParallelCubicField_iff {a : ℝ} (ha : 1 < a)
    (f : Poly3) (p q : ℝ) :
    IsPeriodicOrbitIn (realPolyVecField (twoParallelCubicField a f p q)) (torusSet a)
      (bottomParallel a) ↔ ∀ x y : ℝ, x ^ 2 + y ^ 2 = a ^ 2 →
        eval ![x, y, -1] f + (1 / 2 : ℝ) * (p * y - q * x) ≠ 0 := by
  have hbot : bottomParallel a = {pt ∈ torusSet a | pt 2 = -1} := by
    ext; simp [mem_bottomParallel_iff]
  rw [hbot, isPeriodicOrbitIn_parallel_eps_iff ha (by norm_num) f p q]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦
    not_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Non-vacuity witness (`1 < a`): `twoParallelCubicField a (C a) 1 0` has degree `3`, is tangent
to `torusSet a`, admits `{z = ±1}` as its two invariant parallel planes, and makes both
`topParallel a` and `bottomParallel a` periodic orbits. -/
theorem twoParallelCubicField_periodic_witness {a : ℝ} (ha : 1 < a) :
    vecFieldDegree (twoParallelCubicField a (C a) 1 0) = 3 ∧
      IsVecFieldOnTorus a (twoParallelCubicField a (C a) 1 0) ∧
      {H | IsInvariantParallelPlaneSet (twoParallelCubicField a (C a) 1 0) H} =
        {parallelPlaneSet 1, parallelPlaneSet (-1)} ∧
      {H | IsInvariantParallelPlaneSet (twoParallelCubicField a (C a) 1 0) H}.ncard = 2 ∧
      IsPeriodicOrbitIn (realPolyVecField (twoParallelCubicField a (C a) 1 0)) (torusSet a)
        (topParallel a) ∧
      IsPeriodicOrbitIn (realPolyVecField (twoParallelCubicField a (C a) 1 0)) (torusSet a)
        (bottomParallel a) := by
  have hK' : (2 * (C (1 : ℝ) * X 0 + C (0 : ℝ) * X 1) : Poly3).totalDegree ≤ 1 := by
    simp only [C_1, one_mul, map_zero, zero_mul, add_zero, ← map_ofNat C 2]
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])
  have hdeg_le : vecFieldDegree (twoParallelCubicField a (C a) 1 0) ≤ 3 := by
    rw [twoParallelCubicField_eq_cubicTorusField]
    exact vecFieldDegree_cubicTorusField_le a (by rw [totalDegree_C]; decide) hK' _ _
  have hfac : twoParallelCubicField a (C a) 1 0 2 =
      X 0 * parallelPlanePoly 1 * parallelPlanePoly (-1) := by
    rw [twoParallelCubicField_two, parallelPlanePoly_def, parallelPlanePoly_def]
    simp only [C_1, map_zero, map_neg]; ring
  have h01 := mul_ne_zero (X_ne_zero (0 : Fin 3)) (parallelPlanePoly_ne_zero 1)
  have hdeg2 : (twoParallelCubicField a (C a) 1 0 2).totalDegree = 3 := by
    rw [hfac, totalDegree_mul_of_isDomain h01 (parallelPlanePoly_ne_zero (-1)),
      totalDegree_mul_of_isDomain (X_ne_zero 0) (parallelPlanePoly_ne_zero 1),
      totalDegree_X, totalDegree_parallelPlanePoly, totalDegree_parallelPlanePoly]
  have hplanes :=
    invariantParallelPlanes_twoParallelCubicField_eq a (C a) (p := 1) (q := 0) (Or.inl one_ne_zero)
  refine ⟨le_antisymm hdeg_le (le_of_eq_of_le hdeg2.symm (totalDegree_le_vecFieldDegree _ 2)),
    twoParallelCubicField_eq_cubicTorusField a (C a) 1 0 ▸
      isVecFieldOnTorus_cubicTorusField _ _ _ _ _,
    hplanes, by rw [hplanes, ncard_pair_parallelPlaneSet], ?_, ?_⟩
  · rw [isPeriodicOrbitIn_topParallel_twoParallelCubicField_iff ha]
    intro x y hxy h0; simp only [eval_C] at h0; nlinarith [sq_nonneg x]
  · rw [isPeriodicOrbitIn_bottomParallel_twoParallelCubicField_iff ha]
    intro x y hxy h0; simp only [eval_C] at h0; nlinarith [sq_nonneg x]

/-! ### 4. Cubic Vector Fields with Infinitely Many Parallels and Transposed Counterexample -/

private lemma vecFieldDegree_planarMul_le {f : Poly3} {i j : Fin 3} {d : ℕ}
    (hf : f.totalDegree ≤ d) :
    vecFieldDegree (![f * X i, -f * X j, 0] : Fin 3 → Poly3) ≤ d + 1 := by
  rw [vecFieldDegree_le_iff]; intro m; fin_cases m <;> dsimp
  · exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · rw [neg_mul, totalDegree_neg]; exact (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)
  · simp

/-- For `1 < a`, a polynomial vector field `χ` of degree at most `3` on `torusSet a` admits
infinitely many invariant parallels iff `χ = ![f * X 1, -f * X 0, 0]` with `deg f ≤ 2`. -/
theorem infinite_invariantParallels_cubic_le_iff {a : ℝ} (ha : 1 < a) {χ : Fin 3 → Poly3}
    (hχ : vecFieldDegree χ ≤ 3) (htorus : IsVecFieldOnTorus a χ) :
    {Γ | IsInvariantParallel a χ Γ}.Infinite ↔
      ∃ f : Poly3, f.totalDegree ≤ 2 ∧ χ = ![f * X 1, -f * X 0, 0] := by
  rw [infinite_invariantParallels_iff_chi_two_eq_zero ha]
  refine ⟨fun h2 ↦ ?_, fun ⟨f, _, h⟩ ↦ by simp [h]⟩
  obtain ⟨f, K', β, γ, hf, hK, rfl, _⟩ := (isVecFieldOnTorus_cubic_iff ha hχ).mp htorus
  obtain ⟨rfl, rfl, rfl⟩ :=
    (cubicTorusField_two_eq_zero_iff ha ((totalDegree_mul_X_two_le_two_iff K').mp hK)).mp h2
  exact ⟨f, hf, by
    funext i; fin_cases i <;> simp [cubicTorusField_zero, cubicTorusField_one, cubicTorusField_two]⟩

/-- For `1 < a` and `vecFieldDegree χ = 3`, `χ` is on `torusSet a` with infinitely many invariant
parallels iff `χ = ![f * X 1, -f * X 0, 0]` for some `f` with `f.totalDegree = 2`. -/
theorem infinite_invariantParallels_cubic_eq_three_iff {a : ℝ} (ha : 1 < a) {χ : Fin 3 → Poly3}
    (hχ : vecFieldDegree χ = 3) :
    (IsVecFieldOnTorus a χ ∧ {Γ | IsInvariantParallel a χ Γ}.Infinite) ↔
      ∃ f : Poly3, f.totalDegree = 2 ∧ χ = ![f * X 1, -f * X 0, 0] := by
  refine ⟨fun ⟨htorus, hinf⟩ ↦ ?_, fun ⟨f, _, h⟩ ↦ h ▸
    ⟨isVecFieldOnTorus_iff.mpr ⟨0, hasCofactor_axialRotational_torusPoly a f⟩,
      (infinite_invariantParallels_iff_chi_two_eq_zero ha _).mpr rfl⟩⟩
  obtain ⟨f, hf_le, rfl⟩ := (infinite_invariantParallels_cubic_le_iff ha hχ.le htorus).mp hinf
  refine ⟨f, le_antisymm hf_le ?_, rfl⟩; by_contra! hlt
  have hvle := vecFieldDegree_planarMul_le (i := 1) (j := 0) (Nat.le_of_lt_succ hlt); omega

/-- For `1 < a` and nonzero `f` of total degree at most `2`, the transposed vector field
`![f * X 0, -f * X 1, 0]` is not tangent to `torusSet a`. -/
theorem not_isVecFieldOnTorus_transposed_of_ne_zero {a : ℝ} (ha : 1 < a) {f : Poly3}
    (hf : f.totalDegree ≤ 2) (hf_ne : f ≠ 0) :
    ¬ IsVecFieldOnTorus a ![f * X 0, -f * X 1, 0] := fun htorus ↦ by
  obtain ⟨g, _, h_eq⟩ := (infinite_invariantParallels_cubic_le_iff ha
    (vecFieldDegree_planarMul_le hf) htorus).mp
    ((infinite_invariantParallels_iff_chi_two_eq_zero ha _).mpr rfl)
  have h0 : f * X 0 = g * X 1 := by simpa using congr_fun h_eq 0
  have h1 : -f * X 1 = -g * X 0 := by simpa using congr_fun h_eq 1
  have hprod : f * (X 0 ^ 2 - X 1 ^ 2) = 0 := by linear_combination X 0 * h0 + X 1 * h1
  have hdiff_ne : (X 0 ^ 2 - X 1 ^ 2 : Poly3) ≠ 0 := fun h ↦ by
    have hev := congr_arg (eval ![1, 0, 0]) h; simp at hev
  exact hf_ne ((mul_eq_zero.mp hprod).resolve_right hdiff_ne)

/-- Genuine-carrier counterexample (`1 < a`): `exampleCubicFieldY` (`(y³, -x y², 0)`) has degree
`3`, is tangent to `torusSet a`, and has infinitely many invariant parallels, yet is not of the
transposed form `![f * X 0, -f * X 1, 0]`. -/
theorem counterexample_infiniteParallels_transposed {a : ℝ} (ha : 1 < a) :
    vecFieldDegree exampleCubicFieldY = 3 ∧ IsVecFieldOnTorus a exampleCubicFieldY ∧
      {Γ | IsInvariantParallel a exampleCubicFieldY Γ}.Infinite ∧
      ¬ ∃ f : Poly3, exampleCubicFieldY = ![f * X 0, -f * X 1, 0] := by
  refine ⟨vecFieldDegree_exampleCubicFieldY, isVecFieldOnTorus_exampleCubicFieldY a,
    (infinite_invariantParallels_iff_chi_two_eq_zero ha _).mpr exampleCubicFieldY_two,
    fun ⟨f, hf⟩ ↦ ?_⟩
  have h0 : (X 1 ^ 3 : Poly3) = f * X 0 := by simpa [exampleCubicFieldY_zero] using congr_fun hf 0
  have hev := congr_arg (eval ![0, 1, 0]) h0; simp at hev

end Papers.arxiv_2401_07843
