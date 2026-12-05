module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eda Yilmaz, Georgii Oblapenko, Manuel
   Torrilhon, "On Nonlinear Closures for Moment Equations Based on Orthogonal Polynomials",
   arXiv:2407.05894, https://arxiv.org/abs/2407.05894, DOI: https://doi.org/10.1137/24m1679069.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05894.MomentClosures
public import Papers.arxiv_2407_05894.OrthogonalPolynomials
public import Mathlib.Basic.Real.Sign

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Odd-Order Gramian Closures, Model Kinetic Distributions, and Realizability Boundary

This module formalizes Section 7 (`\label{sec:The-Odd-Case}`) and the mathematical results of
Section 8 (`\label{sec:numerical}`) of Eda Yilmaz, Georgii Oblapenko, and Manuel Torrilhon, *On
Nonlinear Closures for Moment Equations Based on Orthogonal Polynomials* (`arXiv:2407.05894`),
under standard Lean axioms:
1. **Simple odd Gramian / QMOM closure** (`\label{eq:gram-closure-odd}`): smoothness,
   $\mathcal{P}_{2n}(z) = p_n(z)^2$, weak/non-strict hyperbolicity, gauge invariance, defect $n!$.
2. **Extended odd Gramian closure** (`\label{eq:gramian-closure-ext-odd}`): $M = 1, 3, 5$
   formulas, characteristic polynomial factorization, factor root simplicity on $\sigma_{n,n} > 0$,
   gauge invariance ($\chi = \frac{n+1}{2n}$ uniqueness), and Gaussian defect $\frac{(n+1)!}{2}$.
3. **Model distributions and realizability boundary** (`\label{sec:realizboundary}`):
   `closureRelativeError`, `bimodalMaxwellian`, `mottSmithDensity`, `electronHoleDensity`, and
   $m$-Dirac mixture Gramian positivity and singularity thresholds.

## Main declarations

* `Papers.arxiv_2407_05894.oddGramianClosure`, `isMomentClosure_oddGramianClosure`,
  `closureCharPoly_oddGramianClosure`, `isWeaklyHyperbolic_oddGramianClosure`,
  `not_isStrictlyHyperbolic_oddGramianClosure`, `isGaugeInvariantClosure_oddGramianClosure`,
  `not_isGaussianEquilibriumPreserving_oddGramianClosure`.
* `Papers.arxiv_2407_05894.extendedOddGramianClosure`, `extendedOddGramianClosure_two`,
  `extendedOddGramianClosure_three`, `closureCharPoly_extendedOddGramianClosure`,
  `hasDistinctRealRoots_factors_extendedOddGramianClosure_of_sigmaDiag_pos`,
  `splits_closureCharPoly_extendedOddGramianClosure_of_sigmaDiag_pos`,
  `isGaugeInvariantClosure_extendedOddGramianClosure_iff`,
  `not_isGaussianEquilibriumPreserving_extendedOddGramianClosure`.
* `Papers.arxiv_2407_05894.closureRelativeError`, `bimodalMaxwellian`, `mottSmithDensity`,
  `electronHoleDensity`, `diracMixtureMoments`, `posDef_gramianMatrix_diracMixtureMoments`,
  `det_gramianMatrix_diracMixtureMoments_eq_zero_iff`,
  `det_evenClosureGramian_diracMixtureMoments_eq_zero_iff`,
  `det_oddClosureGramian_diracMixtureMoments_eq_zero_iff`,
  `det_extendedOddClosureGramian_diracMixtureMoments_eq_zero_iff`.

## Source correspondence

* Section 7 intro (`\label{sec:The-Odd-Case}`, `\label{eq:gram-closure-odd}`):
  `oddGramianClosure` through `not_isStructurePreserving_oddGramianClosure`.
* Section 7.1 & 7.2 (`\label{eq:closure-relation-ext-odd}`, `\label{eq:gramian-closure-ext-odd}`,
  `\label{eq:example_odd_u4}`, `\label{eq:gram-charac-ext-odd}`, `\label{eq:p_n+1-tilde}`):
  `extendedOddGramianClosure` through `not_isStructurePreserving_extendedOddGramianClosure`.
* Section 8 (`\label{sec:numerical}`, `\label{eq:Bimodal distr.}`, `\label{subsec:mottsmith}`,
  `\label{subsec:electronhole}`, `\label{sec:realizboundary}`): `closureRelativeError`,
  `bimodalMaxwellian`, `mottSmithDensity`, `electronHoleDensity`, `diracMixtureMoments`.

## Formalization notes

* For the extended odd Gramian closure, factor root simplicity and real splitting hold on
  $\sigma_{n,n} > 0$ (`hasDistinctRealRoots_factors_extendedOddGramianClosure_of_sigmaDiag_pos`),
  while `not_isWeaklyHyperbolic_extendedOddGramianClosure_two_three_fourths`,
  `rootMultiplicity_zero_extendedOddGramianClosure_two_stdMaxwellian`, and
  `not_isWeaklyHyperbolic_extendedOddGramianClosure_three` establish the exact root behavior on
  realizable carriers at $M = 3$ and $M = 5$ (see `README.md`).
-/

public section
open MeasureTheory ProbabilityTheory Polynomial Set Filter
open scoped Matrix Topology NNReal ENNReal
namespace Papers.arxiv_2407_05894

/-! ### Part 1: Moment-Gradient Characteristic Polynomial and Orthogonality Helpers -/
private lemma closureCharPoly_eq_momentGradPoly_sub {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    {u : Fin (M + 1) → ℝ} (hC : DifferentiableAt ℝ C u) (x : ℝ) :
    closureCharPoly C u = momentGradPoly
      (fun w' : Fin ((M + 1) + 1) → ℝ ↦ w' (Fin.last (M + 1)) - C (Fin.init w'))
      (Fin.snoc u x) := by
  let L_init : (Fin ((M + 1) + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ) :=
    ContinuousLinearMap.pi fun j : Fin (M + 1) ↦ ContinuousLinearMap.proj j.castSucc
  have hinit_eq : ∀ w', L_init w' = Fin.init w' := fun _ ↦ by ext j; rfl
  let w : Fin ((M + 1) + 1) → ℝ := Fin.snoc u x
  have hw_init : L_init w = u := by rw [hinit_eq, Fin.init_snoc]
  have hcomp : HasFDerivAt (fun w' ↦ C (Fin.init w')) ((fderiv ℝ C u).comp L_init) w := by
    rw [(_root_.funext fun w' ↦ congrArg C (hinit_eq w').symm :
      (fun w' ↦ C (Fin.init w')) = C ∘ L_init)]
    exact (hw_init.symm ▸ hC.hasFDerivAt : HasFDerivAt C (fderiv ℝ C u) (L_init w)).comp w
      L_init.hasFDerivAt
  have hlast := (contDiff_apply (n := (⊤ : ℕ∞)) ℝ (fun _ : Fin ((M + 1) + 1) ↦ ℝ)
    (Fin.last (M + 1))).contDiffAt.differentiableAt (x := w) (by simp)
  rw [momentGradPoly_sub hlast hcomp.differentiableAt, momentGradPoly_coord w (Fin.last (M + 1)),
    Fin.val_last, closureCharPoly_def]; congr 1; apply Polynomial.funext; intro c
  rw [eval_momentGradPoly_eq_fderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    show L_init (fun j : Fin ((M + 1) + 1) ↦ c ^ (j : ℕ)) = fun j : Fin (M + 1) ↦ c ^ (j : ℕ)
      by ext j; simp [L_init], ← eval_momentGradPoly_eq_fderiv C u c, momentGradPoly_def]
  exact congrArg (eval c) (Finset.sum_congr rfl fun j _ ↦ by rw [closurePartial_def])
private lemma degree_X_mul_derivative_sub_lt (q : ℝ[X]) (m : ℕ)
    (hq : q.degree ≤ (m : WithBot ℕ)) :
    (X * derivative q - C (m : ℝ) * q).degree < (m : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]; intro k hk; rw [coeff_sub, coeff_C_mul]
  rcases eq_or_ne k 0 with rfl | hk0
  · obtain rfl : m = 0 := by omega
    simp
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    rw [mul_comm X _, coeff_mul_X, coeff_derivative]; rcases eq_or_lt_of_le hk with rfl | hkm
    · push_cast; ring
    · rw [coeff_eq_zero_of_degree_lt (hq.trans_lt (Nat.cast_lt.mpr hkm))]; ring
private lemma apply_X_pow_mul_tildeOrthPoly {M : ℕ} {w : Fin (M + 1) → ℝ} {n : ℕ}
    (hn : 2 * n ≤ M) (hG : IsUnit (gramianSubmatrix w n (by omega))) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ k (hk : k ≤ 2 * n), L (X ^ k) = w ⟨k, by omega⟩) {j : ℕ} (hj : j < n) :
    L (X ^ j * tildeOrthPoly w n hn) = 0 := by
  let G := gramianSubmatrix w n (by omega); let x := G⁻¹ *ᵥ momentSlice w (n + 1) n (by omega)
  rw [tildeOrthPoly_def, mul_sub, map_sub, ← pow_add, hL (j + (n + 1)) (by omega),
    Finset.mul_sum, map_sum, show (∑ i : Fin n, L (X ^ j * (C (x i) * X ^ (i : ℕ)))) =
      (G *ᵥ x) ⟨j, hj⟩ by
      simp only [G, Matrix.mulVec, dotProduct, gramianSubmatrix_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show X ^ j * (C (x i) * X ^ (i : ℕ)) = x i • X ^ (j + (i : ℕ))
        by rw [smul_eq_C_mul, pow_add]; ring, map_smul, smul_eq_mul, hL _ (by omega), mul_comm]]
  dsimp only [x]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G
      ((Matrix.isUnit_iff_isUnit_det G).mp hG), Matrix.one_mulVec, momentSlice_apply,
    show (⟨n + 1 + j, by omega⟩ : Fin (M + 1)) = ⟨j + (n + 1), by omega⟩ by ext; simp; omega,
    sub_self]
private lemma apply_tildeOrthPoly_mul_of_degree_lt {M : ℕ} {w : Fin (M + 1) → ℝ} {n : ℕ}
    (hn : 2 * n ≤ M) (hG : IsUnit (gramianSubmatrix w n (by omega))) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ k (hk : k ≤ 2 * n), L (X ^ k) = w ⟨k, by omega⟩) {q : ℝ[X]}
    (hq : q.degree < (n : WithBot ℕ)) : L (tildeOrthPoly w n hn * q) = 0 :=
  apply_mul_eq_zero_of_forall_lt_X_pow (fun _ hj ↦ apply_X_pow_mul_tildeOrthPoly hn hG L hL hj) hq
private lemma closedMomentFunctional_snoc_X_pow {M : ℕ} (C₀ : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) (k : ℕ) (hk : k ≤ M + 1) : closedMomentFunctional C₀ u (X ^ k) =
      (Fin.snoc u (C₀ u) : Fin ((M + 1) + 1) → ℝ) ⟨k, by omega⟩ := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [closedMomentFunctional_X_pow_eq,
      show (⟨M + 1, by omega⟩ : Fin ((M + 1) + 1)) = Fin.last (M + 1) from Fin.ext rfl,
      Fin.snoc_last]
  · rw [closedMomentFunctional_X_pow_lt C₀ u hlt,
      show (⟨k, by omega⟩ : Fin ((M + 1) + 1)) = (⟨k, hlt⟩ : Fin (M + 1)).castSucc from
        Fin.ext rfl, Fin.snoc_castSucc]
private lemma prod_X_sub_C_card_roots {m : ℕ} (r : Fin m → ℝ) :
    (∏ i : Fin m, (X - C (r i))).roots.card = m := by
  rw [roots_prod _ _ (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (r i)).ne_zero]
  simp [roots_X_sub_C]
private lemma splits_of_mul_splits {m₁ m₂ : ℕ} {p₁ p₂ : ℝ[X]}
    (h₁ : ∃ r₁ : Fin m₁ → ℝ, p₁ = ∏ i : Fin m₁, (X - C (r₁ i)))
    (h₂ : ∃ r₂ : Fin m₂ → ℝ, p₂ = ∏ j : Fin m₂, (X - C (r₂ j))) :
    ∃ r : Fin (m₁ + m₂) → ℝ, p₁ * p₂ = ∏ k : Fin (m₁ + m₂), (X - C (r k)) := by
  obtain ⟨r₁, rfl⟩ := h₁; obtain ⟨r₂, rfl⟩ := h₂; refine ⟨Fin.append r₁ r₂, ?_⟩
  rw [Fin.prod_univ_add]; congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · simp [Fin.append_left]
  · simp [Fin.append_right]
private lemma maxwellianMoments_std_eq_gaussianPDFReal (M : ℕ) (k : Fin (M + 1)) :
    maxwellianMoments M 1 0 1 k = ∫ c : ℝ, c ^ (k : ℕ) * gaussianPDFReal 0 1 c := by
  rw [maxwellianMoments_apply, distributionMoment_def]; exact integral_congr_ae
    (Filter.Eventually.of_forall fun c ↦ by
      dsimp only; rw [maxwellianDensity_eq_mul_gaussianPDFReal zero_lt_one c, one_mul]; rfl)

/-! ### Part 2: Simple Odd-Order Gramian / QMOM Closure -/
/-- Simple odd-order Gramian (QMOM) closure $u_{2n} = u_{n,2n-1}^T G_{n-1}^{-1} u_{n,2n-1}$. -/
noncomputable def oddGramianClosure (n : ℕ) (hn : 1 ≤ n) (u : Fin ((2 * n - 1) + 1) → ℝ) : ℝ :=
  dotProduct (momentSlice u n n (by omega))
    ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega))
/-- Definitional unfolding of `oddGramianClosure`. -/
theorem oddGramianClosure_def (n : ℕ) (hn : 1 ≤ n) :
    oddGramianClosure n hn = fun u : Fin ((2 * n - 1) + 1) → ℝ ↦
      dotProduct (momentSlice u n n (by omega))
        ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)) := by rfl
/-- Evaluation formula for `oddGramianClosure`. -/
@[simp, grind =] theorem oddGramianClosure_apply (n : ℕ) (hn : 1 ≤ n)
    (u : Fin ((2 * n - 1) + 1) → ℝ) : oddGramianClosure n hn u =
      dotProduct (momentSlice u n n (by omega))
        ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)) := by rfl
/-- Explicit formula for `oddGramianClosure` at lowest odd order $M = 1$ ($n = 1$). -/
theorem oddGramianClosure_one (u : Fin 2 → ℝ) :
    oddGramianClosure 1 (by omega) u = u 1 ^ 2 / u 0 := by
  rw [oddGramianClosure_apply]; simp only [dotProduct, Fin.sum_univ_one, Matrix.mulVec,
    momentSlice_apply, Fin.val_zero, add_zero]
  rw [show (gramianSubmatrix u 1 (by omega))⁻¹ 0 0 = (u 0)⁻¹ by
      rw [Matrix.inv_def]; simp [Matrix.adjugate_fin_one, gramianSubmatrix_apply],
    show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]; ring
/-- Simple odd Gramian closure relation $u_{2n} = \mathcal{C}(u) \iff \sigma_{n,n} = 0$. -/
theorem eq_oddGramianClosure_iff_sigmaDiag_eq_zero {n : ℕ} (hn : 1 ≤ n)
    (u : Fin ((2 * n - 1) + 1) → ℝ) (u_next : ℝ) :
    u_next = oddGramianClosure n hn u ↔ sigmaDiag (Fin.snoc u u_next) n (by omega) = 0 := by
  rw [sigmaDiag_def, momentSlice_snoc u u_next n n (by omega),
    gramianSubmatrix_snoc u u_next n (by omega), oddGramianClosure_apply,
    show (Fin.snoc u u_next : Fin (((2 * n - 1) + 1) + 1) → ℝ) ⟨2 * n, by omega⟩ = u_next by
      rw [show (⟨2 * n, by omega⟩ : Fin (((2 * n - 1) + 1) + 1)) = Fin.last ((2 * n - 1) + 1)
        from Fin.ext (by simp; omega), Fin.snoc_last], sub_eq_zero]
/-- Appending `oddGramianClosure n hn u` makes $\sigma_{n,n}$ vanish. -/
theorem sigmaDiag_snoc_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) (u : Fin ((2 * n - 1) + 1) → ℝ) :
    sigmaDiag (Fin.snoc u (oddGramianClosure n hn u)) n (by omega) = 0 :=
  (eq_oddGramianClosure_iff_sigmaDiag_eq_zero hn u _).mp rfl
/-- Smoothness of `oddGramianClosure` on the open locus where $G_{n-1}$ is invertible. -/
theorem contDiffOn_oddGramianClosure_isUnit {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ (⊤ : ℕ∞) (oddGramianClosure n hn)
      {u | IsUnit (gramianSubmatrix u n (by omega))} := fun _ hu ↦ by
  rw [oddGramianClosure_def]; exact (contDiffAt_dotProduct_gramianSubmatrix_inv (by omega)
    (by omega) (by omega) hu).contDiffWithinAt
/-- `oddGramianClosure` is a smooth moment closure on `realizableMoments (2 * n - 1)`. -/
theorem isMomentClosure_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    IsMomentClosure (2 * n - 1) (oddGramianClosure n hn) :=
  isMomentClosure_iff.mpr ((contDiffOn_oddGramianClosure_isUnit hn).mono fun _ hu ↦
    (posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)).isUnit)
/-- Characteristic polynomial $\mathcal{P}_{2n}(z) = p_n(z)^2$ when $G_{n-1}(u)$ is invertible. -/
theorem closureCharPoly_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) {u : Fin ((2 * n - 1) + 1) → ℝ}
    (hG : IsUnit (gramianSubmatrix u n (by omega))) :
    closureCharPoly (oddGramianClosure n hn) u = gramianOrthPoly u n (by omega) ^ 2 := by
  have hdiff : DifferentiableAt ℝ (oddGramianClosure n hn) u := by
    rw [oddGramianClosure_def]; exact (contDiffAt_dotProduct_gramianSubmatrix_inv (by omega)
      (by omega) (by omega) hG).differentiableAt (by simp)
  have hfun : (fun w' : Fin (((2 * n - 1) + 1) + 1) → ℝ ↦
      w' (Fin.last ((2 * n - 1) + 1)) - oddGramianClosure n hn (Fin.init w')) =
      fun w' ↦ sigmaDiag w' n (by omega) := by
    ext w'; rw [sigmaDiag_def, oddGramianClosure_apply,
      congrArg w' (Fin.ext (by simp; omega) : Fin.last ((2 * n - 1) + 1) = ⟨2 * n, by omega⟩),
      momentSlice_congr (u₁ := Fin.init w') (u₂ := w') (by omega) (by omega) fun _ _ _ ↦ rfl,
      gramianSubmatrix_congr (u₁ := Fin.init w') (u₂ := w') (by omega) (by omega) fun _ _ ↦ rfl]
  rw [closureCharPoly_eq_momentGradPoly_sub hdiff (oddGramianClosure n hn u), hfun,
    momentGradPoly_sigmaDiag n (by omega) (by rwa [gramianSubmatrix_snoc u _ n (by omega)]),
    gramianOrthPoly_snoc u _ n (by omega), sq]
/-- On `realizableMoments (2 * n - 1)`, `closureCharPoly` of `oddGramianClosure` is $p_n^2$. -/
theorem closureCharPoly_oddGramianClosure_of_mem_realizableMoments {n : ℕ} (hn : 1 ≤ n)
    {u : Fin ((2 * n - 1) + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n - 1)) :
    closureCharPoly (oddGramianClosure n hn) u = gramianOrthPoly u n (by omega) ^ 2 :=
  closureCharPoly_oddGramianClosure hn
    (posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)).isUnit
/-- `oddGramianClosure` is weakly hyperbolic on `realizableMoments (2 * n - 1)`. -/
theorem isWeaklyHyperbolic_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    IsWeaklyHyperbolic (2 * n - 1) (oddGramianClosure n hn) := by
  rw [isWeaklyHyperbolic_iff]; refine ⟨isMomentClosure_oddGramianClosure hn, fun u hu ↦ ?_⟩
  obtain ⟨r₀, hr_mono, hr_root⟩ := exists_strictMono_roots_gramianOrthPoly hu n (by omega)
  have hp := eq_prod_X_sub_C_of_monic_of_strictMono_roots (monic_gramianOrthPoly u n (by omega))
    (natDegree_gramianOrthPoly u n (by omega)) hr_mono hr_root
  obtain ⟨r, hr⟩ := splits_of_mul_splits ⟨r₀, hp⟩ ⟨r₀, hp⟩
  refine ⟨fun i ↦ r (Fin.cast (by omega) i), ?_⟩
  rw [closureCharPoly_oddGramianClosure_of_mem_realizableMoments hn hu, sq, hr]
  exact (Equiv.prod_comp (Fin.castOrderIso (by omega)).toEquiv (fun k ↦ X - C (r k))).symm
/-- `oddGramianClosure` is never strictly hyperbolic for $1 \le n$ due to double roots. -/
theorem not_isStrictlyHyperbolic_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsStrictlyHyperbolic (2 * n - 1) (oddGramianClosure n hn) := fun hstrict ↦ by
  have hu := maxwellianMoments_mem_realizableMoments (M := 2 * n - 1) (v := 0)
    zero_lt_one zero_lt_one
  have hroots := (isStrictlyHyperbolic_iff.mp hstrict).2 _ hu
  rw [closureCharPoly_oddGramianClosure_of_mem_realizableMoments hn hu, hasDistinctRealRoots_iff]
    at hroots; obtain ⟨r, hr_mono, hr_root⟩ := hroots
  let p := gramianOrthPoly (maxwellianMoments (2 * n - 1) 1 0 1) n (by omega)
  have hp_ne := (monic_gramianOrthPoly (maxwellianMoments (2 * n - 1) 1 0 1) n (by omega)).ne_zero
  have hsub : (Finset.image r Finset.univ).val ≤ p.roots :=
    Finset.val_le_iff_val_subset.mpr fun x hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_def.mpr hx) with ⟨i, _, rfl⟩
      have h0 := hr_root i; rw [IsRoot.def, eval_pow, sq_eq_zero_iff] at h0
      exact (mem_roots hp_ne).mpr h0
  have hc1 : (Finset.image r Finset.univ).card = (2 * n - 1) + 1 := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin]
  have hc2 : (Finset.image r Finset.univ).card ≤ n := (Multiset.card_le_card hsub).trans
    ((card_roots' p).trans_eq (natDegree_gramianOrthPoly _ n (by omega))); omega
/-- `oddGramianClosure` is fully gauge-invariant for every $1 \le n$. -/
theorem isGaugeInvariantClosure_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    IsGaugeInvariantClosure (2 * n - 1) (oddGramianClosure n hn) := by
  rw [isGaugeInvariantClosure_iff_charPoly_conditions (isMomentClosure_oddGramianClosure hn)]
  intro u hu; let C₀ := oddGramianClosure n hn; let L := closedMomentFunctional C₀ u
  let w : Fin (((2 * n - 1) + 1) + 1) → ℝ := Fin.snoc u (C₀ u)
  have hLw : ∀ k (hk : k ≤ 2 * n), L (X ^ k) = w ⟨k, by omega⟩ := fun k _ ↦
    closedMomentFunctional_snoc_X_pow C₀ u k (by omega)
  have hG := (posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)).isUnit
  let pn := gramianOrthPoly u n (by omega); have hcond1 : L (pn ^ 2) = 0 := by
    rw [show pn = gramianOrthPoly w n (by omega) from (gramianOrthPoly_snoc u (C₀ u) n _).symm,
      sigmaDiag_eq_apply_gramianOrthPoly_sq w n (by omega)
        (by rwa [gramianSubmatrix_snoc u (C₀ u) n (by omega)]) L hLw,
      sigmaDiag_snoc_oddGramianClosure hn u]
  have hderiv_sq : derivative (pn ^ 2) = C 2 * (pn * derivative pn) := by
    rw [sq, derivative_mul, map_ofNat]; ring
  have hdeg_dpn := (degree_derivative_lt (monic_gramianOrthPoly u n (by omega)).ne_zero).trans_eq
    (degree_gramianOrthPoly u n (by omega))
  have hcond2 : L (derivative (pn ^ 2)) = 0 := by
    rw [hderiv_sq, show C (2 : ℝ) * (pn * derivative pn) = (2 : ℝ) • (pn * derivative pn)
        by rw [smul_eq_C_mul], map_smul, apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG L
        (fun k _ ↦ closedMomentFunctional_X_pow_lt C₀ u (by omega)) hdeg_dpn, smul_zero]
  have hcond3 : L (X * derivative (pn ^ 2)) = 0 := by
    let r := X * derivative pn - C (n : ℝ) * pn
    have hr_deg := degree_X_mul_derivative_sub_lt pn n (degree_gramianOrthPoly u n (by omega)).le
    rw [hderiv_sq, show X * (C (2 : ℝ) * (pn * derivative pn)) =
        (2 * (n : ℝ)) • (pn ^ 2) + (2 : ℝ) • (pn * r) by
          simp only [r, smul_eq_C_mul, map_mul, map_ofNat, sq]; ring,
      map_add, map_smul, map_smul, hcond1, apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG L
        (fun k _ ↦ closedMomentFunctional_X_pow_lt C₀ u (by omega)) hr_deg,
      smul_zero, smul_zero, add_zero]
  rw [closureCharPoly_oddGramianClosure_of_mem_realizableMoments hn hu]
  exact ⟨hcond1, hcond2, hcond3⟩
/-- On standard Maxwellian $(1, 0, 1)$, $u_{2n}^{(\mathrm{eq})} - \mathcal{C}(u) = n!$. -/
theorem stdMaxwellian_moment_sub_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    distributionMoment (maxwellianDensity 1 0 1) (2 * n) -
      oddGramianClosure n hn (maxwellianMoments (2 * n - 1) 1 0 1) = (n.factorial : ℝ) := by
  let u_eq := maxwellianMoments (2 * n) 1 0 1
  rw [show distributionMoment (maxwellianDensity 1 0 1) (2 * n) = u_eq ⟨2 * n, by omega⟩ by
      simp [u_eq, maxwellianMoments_apply], oddGramianClosure_apply,
    momentSlice_congr (u₂ := u_eq) (by omega) (by omega) fun _ _ _ ↦ by
      simp [u_eq, maxwellianMoments_apply],
    gramianSubmatrix_congr (u₂ := u_eq) (by omega) (by omega) fun _ _ ↦ by
      simp [u_eq, maxwellianMoments_apply], ← sigmaDiag_def u_eq n (by omega)]
  exact sigmaDiag_stdGaussian (maxwellianMoments_std_eq_gaussianPDFReal (2 * n)) n (by omega)
/-- `oddGramianClosure` does not preserve centered Gaussian equilibria for any $1 \le n$. -/
theorem not_isCenteredGaussianEquilibriumPreserving_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsCenteredGaussianEquilibriumPreserving (2 * n - 1) (oddGramianClosure n hn) := fun heq ↦ by
  have h1 := (isCenteredGaussianEquilibriumPreserving_iff.mp heq).2 1 1 zero_lt_one zero_lt_one
  have hsub := stdMaxwellian_moment_sub_oddGramianClosure hn
  rw [congrArg (distributionMoment (maxwellianDensity 1 0 1))
    (by omega : 2 * n = (2 * n - 1) + 1), h1, sub_self] at hsub
  exact (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne' hsub.symm
/-- `oddGramianClosure` does not preserve Gaussian equilibria for any $1 \le n$. -/
theorem not_isGaussianEquilibriumPreserving_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsGaussianEquilibriumPreserving (2 * n - 1) (oddGramianClosure n hn) := fun heq ↦
  not_isCenteredGaussianEquilibriumPreserving_oddGramianClosure hn
    heq.isCenteredGaussianEquilibriumPreserving
/-- `oddGramianClosure` is not structure-preserving for any $1 \le n$. -/
theorem not_isStructurePreserving_oddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsStructurePreserving (2 * n - 1) (oddGramianClosure n hn) := fun hsp ↦
  not_isStrictlyHyperbolic_oddGramianClosure hn hsp.isStrictlyHyperbolic

/-! ### Part 3: Extended Odd-Order Gramian Closure and Characteristic Polynomial -/
/-- Extended odd-order Gramian closure for odd order $M = 2n - 1$ ($1 \le n$). -/
noncomputable def extendedOddGramianClosure (n : ℕ) (hn : 1 ≤ n) (χ : ℝ)
    (u : Fin ((2 * n - 1) + 1) → ℝ) : ℝ :=
  dotProduct (momentSlice u (n + 1) (n - 1) (by omega))
      ((gramianSubmatrix u (n - 1) (by omega))⁻¹ *ᵥ momentSlice u (n - 1) (n - 1) (by omega)) +
    χ * (sigmaSuper u (n - 1) (by omega)) ^ 2 / sigmaDiag u (n - 1) (by omega)
/-- Definitional unfolding of `extendedOddGramianClosure`. -/
theorem extendedOddGramianClosure_def (n : ℕ) (hn : 1 ≤ n) (χ : ℝ) :
    extendedOddGramianClosure n hn χ = fun u : Fin ((2 * n - 1) + 1) → ℝ ↦
      dotProduct (momentSlice u (n + 1) (n - 1) (by omega))
        ((gramianSubmatrix u (n - 1) (by omega))⁻¹ *ᵥ momentSlice u (n - 1) (n - 1) (by omega)) +
      χ * (sigmaSuper u (n - 1) (by omega)) ^ 2 / sigmaDiag u (n - 1) (by omega) := by rfl
/-- Evaluation formula for `extendedOddGramianClosure`. -/
@[simp, grind =] theorem extendedOddGramianClosure_apply (n : ℕ) (hn : 1 ≤ n) (χ : ℝ)
    (u : Fin ((2 * n - 1) + 1) → ℝ) : extendedOddGramianClosure n hn χ u =
      dotProduct (momentSlice u (n + 1) (n - 1) (by omega))
        ((gramianSubmatrix u (n - 1) (by omega))⁻¹ *ᵥ momentSlice u (n - 1) (n - 1) (by omega)) +
      χ * (sigmaSuper u (n - 1) (by omega)) ^ 2 / sigmaDiag u (n - 1) (by omega) := by rfl
/-- Residual relation $\sigma_{n-1,n+1}\sigma_{n-1,n-1} = \chi\sigma_{n-1,n}^2$ for
`extendedOddGramianClosure`. -/
theorem eq_extendedOddGramianClosure_iff_sigmaSkip {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin ((2 * n - 1) + 1) → ℝ} (hσ : sigmaDiag u (n - 1) (by omega) ≠ 0) (u_next : ℝ) :
    u_next = extendedOddGramianClosure n hn χ u ↔
      sigmaSkip (Fin.snoc u u_next) n hn (by omega) * sigmaDiag u (n - 1) (by omega) =
        χ * (sigmaSuper u (n - 1) (by omega)) ^ 2 := by
  rw [sigmaSkip_def, momentSlice_snoc u u_next (n + 1) (n - 1) (by omega),
    momentSlice_snoc u u_next (n - 1) (n - 1) (by omega),
    gramianSubmatrix_snoc u u_next (n - 1) (by omega),
    show (Fin.snoc u u_next : Fin (((2 * n - 1) + 1) + 1) → ℝ) ⟨2 * n, by omega⟩ = u_next by
      rw [show (⟨2 * n, by omega⟩ : Fin (((2 * n - 1) + 1) + 1)) = Fin.last ((2 * n - 1) + 1)
        from Fin.ext (by simp; omega), Fin.snoc_last], extendedOddGramianClosure_apply]
  refine ⟨fun h ↦ by rw [h]; field_simp [hσ]; ring, fun h ↦ ?_⟩
  have hdiv := congrArg (· / sigmaDiag u (n - 1) (by omega)) h
  rw [mul_div_cancel_right₀ _ hσ] at hdiv; linarith
/-- Integral form of the extended odd Gramian closure relation for any realizing density $f$. -/
theorem eq_extendedOddGramianClosure_iff_integral {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin ((2 * n - 1) + 1) → ℝ} {u_next : ℝ} {f : ℝ → ℝ} (hf : IsDistributionDensity f)
    (hmom : ∀ j : Fin (((2 * n - 1) + 1) + 1),
      distributionMoment f j = (Fin.snoc u u_next : Fin (((2 * n - 1) + 1) + 1) → ℝ) j) :
    u_next = extendedOddGramianClosure n hn χ u ↔
      (∫ c : ℝ, (gramianOrthPoly u (n - 1) (by omega)).eval c * c ^ (n + 1) * f c) *
          (∫ c : ℝ, (gramianOrthPoly u (n - 1) (by omega)).eval c * c ^ (n - 1) * f c) =
        χ * (∫ c : ℝ, (gramianOrthPoly u (n - 1) (by omega)).eval c * c ^ n * f c) ^ 2 := by
  have hmom_u : ∀ j : Fin ((2 * n - 1) + 1), distributionMoment f j = u j := fun j ↦ by
    have h := hmom j.castSucc; rwa [Fin.snoc_castSucc] at h
  have hu : u ∈ realizableMoments (2 * n - 1) := mem_realizableMoments_iff.mpr ⟨f, hf, hmom_u⟩
  rw [eq_extendedOddGramianClosure_iff_sigmaSkip hn χ
      (sigmaDiag_pos_of_mem_realizableMoments hu (n - 1) (by omega)).ne' u_next,
    ← sigmaSkip_eq_integral hf hmom n hn (by omega),
    gramianOrthPoly_snoc u u_next (n - 1) (by omega),
    ← sigmaDiag_eq_integral hf hmom_u (n - 1) (by omega),
    ← sigmaSuper_eq_integral hf hmom_u (n - 1) (by omega)]
  simp only [show n - 1 + 1 = n by omega]
/-- Appending `extendedOddGramianClosure` sets $\sigma_{n-1,n+1}$ to the $\chi$-ratio. -/
theorem sigmaSkip_snoc_extendedOddGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin ((2 * n - 1) + 1) → ℝ} (hσ : sigmaDiag u (n - 1) (by omega) ≠ 0) :
    sigmaSkip (Fin.snoc u (extendedOddGramianClosure n hn χ u)) n hn (by omega) =
      χ * (sigmaSuper u (n - 1) (by omega)) ^ 2 / sigmaDiag u (n - 1) (by omega) :=
  (eq_div_iff hσ).mpr ((eq_extendedOddGramianClosure_iff_sigmaSkip hn χ hσ _).mp rfl)
/-- Smoothness of `extendedOddGramianClosure` on the open nonsingular locus. -/
theorem contDiffOn_extendedOddGramianClosure_isUnit {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (extendedOddGramianClosure n hn χ)
      {u | IsUnit (gramianSubmatrix u (n - 1) (by omega)) ∧
        sigmaDiag u (n - 1) (by omega) ≠ 0} := fun _ ⟨hG, hσ⟩ ↦ by
  rw [extendedOddGramianClosure_def]
  exact ((contDiffAt_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG).add
    ((contDiff_const.contDiffAt.mul ((contDiffAt_sigmaSuper (by omega) hG).pow 2)).div
      (contDiffAt_sigmaDiag (by omega) hG) hσ)).contDiffWithinAt
/-- `extendedOddGramianClosure` is a smooth moment closure on `realizableMoments (2 * n - 1)`. -/
theorem isMomentClosure_extendedOddGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    IsMomentClosure (2 * n - 1) (extendedOddGramianClosure n hn χ) :=
  isMomentClosure_iff.mpr ((contDiffOn_extendedOddGramianClosure_isUnit hn χ).mono fun _ hu ↦
    ⟨(posDef_gramianSubmatrix_of_mem_realizableMoments hu (n - 1) (by omega)).isUnit,
      (sigmaDiag_pos_of_mem_realizableMoments hu (n - 1) (by omega)).ne'⟩)
/-- Explicit formula for `extendedOddGramianClosure` at order $M = 1$ ($n = 1$). -/
theorem extendedOddGramianClosure_one (χ : ℝ) (u : Fin 2 → ℝ) :
    extendedOddGramianClosure 1 (by omega) χ u = χ * u 1 ^ 2 / u 0 := by
  rw [extendedOddGramianClosure_apply]; simp [dotProduct, sigmaSuper_zero, sigmaDiag_zero]
/-- Explicit closed-form expression for `extendedOddGramianClosure` at order $M = 3$ ($n = 2$). -/
theorem extendedOddGramianClosure_two (χ : ℝ) (u : Fin 4 → ℝ) :
    extendedOddGramianClosure 2 (by omega) χ u =
      u 3 * u 1 / u 0 + χ * (u 3 - u 2 * u 1 / u 0) ^ 2 / (u 2 - u 1 * u 1 / u 0) := by
  rw [extendedOddGramianClosure_apply, sigmaSuper_def, sigmaDiag_def]
  have hG : (gramianSubmatrix u 1 (by omega))⁻¹ 0 0 = (u 0)⁻¹ := by
    rw [Matrix.inv_def]; simp [Matrix.adjugate_fin_one, gramianSubmatrix_apply]
  simp only [Nat.reduceSub, Nat.reduceAdd, dotProduct, Fin.sum_univ_one, Matrix.mulVec,
    momentSlice_apply, Fin.val_zero, add_zero, hG]
  rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, show (⟨2, by omega⟩ : Fin 4) = 2 from rfl,
    show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]; ring
/-- Explicit linear-solve expression for `extendedOddGramianClosure` at $M = 5$ ($n = 3$). -/
theorem extendedOddGramianClosure_three (χ : ℝ) (u : Fin 6 → ℝ) :
    let b : Fin 2 → ℝ := (gramianSubmatrix u 2 (by omega))⁻¹ *ᵥ ![u 2, u 3]
    extendedOddGramianClosure 3 (by omega) χ u = (u 4 * b 0 + u 5 * b 1) +
      χ * (u 5 - (u 3 * b 0 + u 4 * b 1)) ^ 2 / (u 4 - (u 2 * b 0 + u 3 * b 1)) := by
  intro b; have hslice2 : momentSlice u 2 2 (by omega) = ![u 2, u 3] := by
    ext i; fin_cases i <;> simp [momentSlice_apply]
  rw [extendedOddGramianClosure_apply, sigmaSuper_def, sigmaDiag_def]
  simp only [Nat.reduceSub, Nat.reduceAdd, hslice2]
  change dotProduct (momentSlice u 4 2 (by omega)) b +
    χ * (u 5 - dotProduct (momentSlice u 3 2 (by omega)) b) ^ 2 /
      (u 4 - dotProduct ![u 2, u 3] b) = _
  simp only [dotProduct, Fin.sum_univ_two, momentSlice_apply, Fin.val_zero, Fin.val_one, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]; rfl
/-- Characteristic polynomial of `extendedOddGramianClosure` on the nonsingular locus. -/
theorem closureCharPoly_extendedOddGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin ((2 * n - 1) + 1) → ℝ} (hG : IsUnit (gramianSubmatrix u (n - 1) (by omega)))
    (hσ : sigmaDiag u (n - 1) (by omega) ≠ 0) :
    closureCharPoly (extendedOddGramianClosure n hn χ) u = gramianOrthPoly u (n - 1) (by omega) *
      (tildeOrthPoly (Fin.snoc u (extendedOddGramianClosure n hn χ u)) n (by omega) -
        C (2 * χ * (sigmaSuper u (n - 1) (by omega) / sigmaDiag u (n - 1) (by omega))) *
          gramianOrthPoly u n (by omega)) := by
  let C₀ := extendedOddGramianClosure n hn χ; have hdiff : DifferentiableAt ℝ C₀ u := by
    dsimp only [C₀]; rw [extendedOddGramianClosure_def]
    exact ((contDiffAt_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG).add
      ((contDiff_const.contDiffAt.mul ((contDiffAt_sigmaSuper (by omega) hG).pow 2)).div
        (contDiffAt_sigmaDiag (by omega) hG) hσ)).differentiableAt (by simp)
  let w : Fin (((2 * n - 1) + 1) + 1) → ℝ := Fin.snoc u (C₀ u)
  rw [closureCharPoly_eq_momentGradPoly_sub hdiff (C₀ u)]
  have hfun : (fun w' : Fin (((2 * n - 1) + 1) + 1) → ℝ ↦
        w' (Fin.last ((2 * n - 1) + 1)) - C₀ (Fin.init w')) =
      fun w' ↦ sigmaSkip w' n hn (by omega) -
        χ * ((sigmaSuper w' (n - 1) (by omega) * sigmaSuper w' (n - 1) (by omega)) /
          sigmaDiag w' (n - 1) (by omega)) := by
    ext w'; dsimp only [C₀]; rw [sigmaSkip_def, extendedOddGramianClosure_apply, sq,
      congrArg w' (Fin.ext (by simp; omega) : Fin.last ((2 * n - 1) + 1) = ⟨2 * n, by omega⟩),
      momentSlice_congr (u₁ := Fin.init w') (u₂ := w') (start := n + 1) (by omega) (by omega)
        fun _ _ _ ↦ rfl,
      momentSlice_congr (u₁ := Fin.init w') (u₂ := w') (start := n - 1) (by omega) (by omega)
        fun _ _ _ ↦ rfl,
      gramianSubmatrix_congr (u₁ := Fin.init w') (u₂ := w') (by omega) (by omega) fun _ _ ↦ rfl,
      sigmaSuper_congr (u₁ := Fin.init w') (u₂ := w') (by omega) (by omega) fun _ _ ↦ rfl,
      sigmaDiag_congr (u₁ := Fin.init w') (u₂ := w') (by omega) (by omega) fun _ _ ↦ rfl]; ring
  have hGw : IsUnit (gramianSubmatrix w (n - 1) (by omega)) := by
    rwa [gramianSubmatrix_snoc u (C₀ u) (n - 1) (by omega)]
  have hσw : sigmaDiag w (n - 1) (by omega) ≠ 0 := by
    rwa [sigmaDiag_snoc u (C₀ u) (n - 1) (by omega)]
  have hd_skip := (contDiffAt_sigmaSkip hn (by omega) hGw).differentiableAt (by simp)
  have hc_sup := contDiffAt_sigmaSuper (by omega) hGw
  have hd_sup := hc_sup.differentiableAt (by simp)
  have hd_diag := (contDiffAt_sigmaDiag (by omega) hGw).differentiableAt (by simp)
  have hd_sup2 : DifferentiableAt ℝ (fun w' ↦
      sigmaSuper w' (n - 1) (by omega) * sigmaSuper w' (n - 1) (by omega)) w :=
    (hc_sup.mul hc_sup).differentiableAt (by simp)
  have hd_quot : DifferentiableAt ℝ (fun w' ↦ (sigmaSuper w' (n - 1) (by omega) *
      sigmaSuper w' (n - 1) (by omega)) / sigmaDiag w' (n - 1) (by omega)) w :=
    ((hc_sup.mul hc_sup).div (contDiffAt_sigmaDiag (by omega) hGw) hσw).differentiableAt (by simp)
  have hp_cur : gramianOrthPoly w (n - 1 + 1) (by omega) = gramianOrthPoly u n (by omega) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    exact gramianOrthPoly_snoc u (C₀ u) (m + 1) (by omega)
  rw [hfun, momentGradPoly_sub hd_skip (hd_quot.const_mul χ), momentGradPoly_const_mul χ hd_quot,
    momentGradPoly_div hd_sup2 hd_diag hσw, momentGradPoly_mul hd_sup hd_sup,
    momentGradPoly_sigmaSkip_eq_tildeOrthPoly_add n hn (by omega) hGw hσw,
    momentGradPoly_sigmaSuper_eq_add (n - 1) (by omega) hGw hσw,
    momentGradPoly_sigmaDiag (n - 1) (by omega) hGw,
    gramianOrthPoly_snoc u (C₀ u) (n - 1) (by omega), hp_cur,
    sigmaSuper_snoc u (C₀ u) (n - 1) (by omega), sigmaDiag_snoc u (C₀ u) (n - 1) (by omega),
    sigmaSkip_snoc_extendedOddGramianClosure hn χ hσ]
  apply Polynomial.funext; intro c; simp only [eval_sub, eval_add, eval_mul, eval_C]
  field_simp [hσ]; ring
/-- Factorization of `closureCharPoly` for `extendedOddGramianClosure` on realizable moments. -/
theorem closureCharPoly_extendedOddGramianClosure_of_mem_realizableMoments {n : ℕ} (hn : 1 ≤ n)
    (χ : ℝ) {u : Fin ((2 * n - 1) + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n - 1)) :
    closureCharPoly (extendedOddGramianClosure n hn χ) u = gramianOrthPoly u (n - 1) (by omega) *
      (tildeOrthPoly (Fin.snoc u (extendedOddGramianClosure n hn χ u)) n (by omega) -
        C (2 * χ * (sigmaSuper u (n - 1) (by omega) / sigmaDiag u (n - 1) (by omega))) *
          gramianOrthPoly u n (by omega)) := closureCharPoly_extendedOddGramianClosure hn χ
  (posDef_gramianSubmatrix_of_mem_realizableMoments hu (n - 1) (by omega)).isUnit
  (sigmaDiag_pos_of_mem_realizableMoments hu (n - 1) (by omega)).ne'

/-! ### Part 4: Hyperbolicity Analysis and Real-Carrier Counterexamples -/
/-- On $u \in \mathcal{R}$ with $\sigma_{n,n} > 0$, both factors have simple real roots. -/
theorem hasDistinctRealRoots_factors_extendedOddGramianClosure_of_sigmaDiag_pos {n : ℕ}
    (hn : 1 ≤ n) (χ : ℝ) {u : Fin ((2 * n - 1) + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n - 1))
    (hσn : 0 < sigmaDiag (Fin.snoc u (extendedOddGramianClosure n hn χ u)) n (by omega)) :
    HasDistinctRealRoots (n - 1) (gramianOrthPoly u (n - 1) (by omega)) ∧
      HasDistinctRealRoots (n + 1)
        (tildeOrthPoly (Fin.snoc u (extendedOddGramianClosure n hn χ u)) n (by omega) -
          C (2 * χ * (sigmaSuper u (n - 1) (by omega) / sigmaDiag u (n - 1) (by omega))) *
            gramianOrthPoly u n (by omega)) := by
  refine ⟨hasDistinctRealRoots_iff.mpr
    (exists_strictMono_roots_gramianOrthPoly hu (n - 1) (by omega)), ?_⟩
  let w : Fin (((2 * n - 1) + 1) + 1) → ℝ := Fin.snoc u (extendedOddGramianClosure n hn χ u)
  let w_ext : Fin ((((2 * n - 1) + 1) + 1) + 1) → ℝ := Fin.snoc w 0
  have hw_sub : (gramianSubmatrix w n (by omega)).PosDef := by
    rw [gramianSubmatrix_snoc u _ n (by omega)]
    exact posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)
  have hw_ext_pd : (gramianMatrix w_ext n (by omega)).PosDef := by
    rw [gramianMatrix_def, gramianSubmatrix_snoc w 0 (n + 1) (by omega), ← gramianMatrix_def]
    exact (posDef_gramianMatrix_iff_sigmaDiag_pos w n (by omega)).mpr ⟨hw_sub, hσn⟩
  have hG_prev : IsUnit (gramianSubmatrix w_ext (n - 1) (by omega)) := by
    rw [gramianSubmatrix_snoc w 0 (n - 1) (by omega),
      gramianSubmatrix_snoc u _ (n - 1) (by omega)]
    exact (posDef_gramianSubmatrix_of_mem_realizableMoments hu (n - 1) (by omega)).isUnit
  have hG_cur : IsUnit (gramianSubmatrix w_ext n (by omega)) := by
    rw [gramianSubmatrix_snoc w 0 n (by omega)]; exact hw_sub.isUnit
  have hσ_prev : sigmaDiag w_ext (n - 1) (by omega) ≠ 0 := by
    rw [sigmaDiag_snoc w 0 (n - 1) (by omega), sigmaDiag_snoc u _ (n - 1) (by omega)]
    exact (sigmaDiag_pos_of_mem_realizableMoments hu (n - 1) (by omega)).ne'
  have hσ_cur : sigmaDiag w_ext n (by omega) ≠ 0 := by
    rw [sigmaDiag_snoc w 0 n (by omega)]; exact hσn.ne'
  have htilde_eq : tildeOrthPoly w n (by omega) = gramianOrthPoly w_ext (n + 1) (by omega) +
      C (sigmaSuper w_ext n (by omega) / sigmaDiag w_ext n (by omega)) *
        gramianOrthPoly w_ext n (by omega) := by
    rw [← tildeOrthPoly_snoc w 0 n (by omega),
      gramianOrthPoly_succ_eq_tildeOrthPoly_sub w_ext n (by omega) hG_cur hσ_cur]; ring
  let α₀ := gramianThreeTermAlpha w_ext; let β₀ := gramianThreeTermBeta w_ext
  let r_ratio := sigmaSuper u (n - 1) (by omega) / sigmaDiag u (n - 1) (by omega)
  let α' : ℕ → ℝ := fun k ↦ if k = n then (2 * χ - 1) * r_ratio else α₀ k
  have hp_w_ext : gramianOrthPoly w_ext n (by omega) = monicThreeTermPoly α' β₀ n := by
    rw [gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := n) (by omega) hw_ext_pd (by omega)]
    exact monicThreeTerm_congr (fun k hk ↦ by simp [α', α₀, Nat.ne_of_lt hk]) (fun _ _ _ ↦ rfl)
  have hp_n : gramianOrthPoly u n (by omega) = monicThreeTermPoly α' β₀ n := by
    rwa [← gramianOrthPoly_snoc u _ n (by omega), ← gramianOrthPoly_snoc w 0 n (by omega)]
  have hp_prev : gramianOrthPoly w_ext (n - 1) (by omega) = monicThreeTermPoly α' β₀ (n - 1) := by
    rw [gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := n) (by omega) hw_ext_pd (by omega)]
    exact monicThreeTerm_congr (fun k hk ↦ by simp [α', α₀, show k ≠ n by omega]) fun _ _ _ ↦ rfl
  have hαn : gramianThreeTermAlpha w_ext n =
      sigmaSuper w_ext n (by omega) / sigmaDiag w_ext n (by omega) - r_ratio := by
    rw [gramianThreeTermAlpha_of_pos w_ext hn (by omega),
      sigmaSuper_snoc w 0 (n - 1) (by omega), sigmaSuper_snoc u _ (n - 1) (by omega),
      sigmaDiag_snoc w 0 (n - 1) (by omega), sigmaDiag_snoc u _ (n - 1) (by omega)]
  have hQ_eq : tildeOrthPoly w n (by omega) - C (2 * χ * r_ratio) *
      gramianOrthPoly u n (by omega) = monicThreeTermPoly α' β₀ (n + 1) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hmon_succ : monicThreeTermPoly α' β₀ (n + 1) =
        (X - C (α' n)) * monicThreeTermPoly α' β₀ n -
          C (β₀ n) * monicThreeTermPoly α' β₀ (n - 1) := by
      subst hm; exact monicThreeTermPoly_add_two α' β₀ m
    rw [htilde_eq, gramianOrthPoly_succ_succ_eq_threeTerm w_ext hn (by omega) hG_prev hG_cur
      hσ_prev hσ_cur, hαn, hp_w_ext, hp_n, hp_prev, hmon_succ]
    dsimp only [β₀]; simp only [α', ite_true, map_sub, map_mul, map_ofNat, map_one]; ring
  rw [hasDistinctRealRoots_iff, hQ_eq]
  exact exists_strictMono_roots_monicThreeTerm (n + 1) fun k hk1 _ ↦
    gramianThreeTermBeta_pos_of_posDef (by omega) hw_ext_pd hk1 (by omega)
/-- On $u \in \mathcal{R}$ with $\sigma_{n,n} > 0$, `closureCharPoly` splits over $\mathbb{R}$. -/
theorem splits_closureCharPoly_extendedOddGramianClosure_of_sigmaDiag_pos {n : ℕ}
    (hn : 1 ≤ n) (χ : ℝ) {u : Fin ((2 * n - 1) + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n - 1))
    (hσn : 0 < sigmaDiag (Fin.snoc u (extendedOddGramianClosure n hn χ u)) n (by omega)) :
    ∃ r : Fin ((2 * n - 1) + 1) → ℝ, closureCharPoly (extendedOddGramianClosure n hn χ) u =
      ∏ i : Fin ((2 * n - 1) + 1), (X - C (r i)) := by
  obtain ⟨h1, h2⟩ :=
    hasDistinctRealRoots_factors_extendedOddGramianClosure_of_sigmaDiag_pos hn χ hu hσn
  obtain ⟨r₁, hr₁_mono, hr₁_root⟩ := hasDistinctRealRoots_iff.mp h1
  obtain ⟨r₂, hr₂_mono, hr₂_root⟩ := hasDistinctRealRoots_iff.mp h2
  let α₀ := 2 * χ * (sigmaSuper u (n - 1) (by omega) / sigmaDiag u (n - 1) (by omega))
  have hQ_deg_lt : (C α₀ * gramianOrthPoly u n (by omega)).degree <
      (tildeOrthPoly (Fin.snoc u (extendedOddGramianClosure n hn χ u)) n (by omega)).degree := by
    rw [degree_tildeOrthPoly]; exact degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
      ((natDegree_C_mul_le _ _).trans_lt (by rw [natDegree_gramianOrthPoly]; omega)))
  have hp1 := eq_prod_X_sub_C_of_monic_of_strictMono_roots
    (monic_gramianOrthPoly u (n - 1) (by omega))
    (natDegree_gramianOrthPoly u (n - 1) (by omega)) hr₁_mono hr₁_root
  have hp2 := eq_prod_X_sub_C_of_monic_of_strictMono_roots
    ((monic_tildeOrthPoly _ n (by omega)).sub_of_left hQ_deg_lt) (natDegree_eq_of_degree_eq_some
      ((degree_sub_eq_left_of_degree_lt hQ_deg_lt).trans (degree_tildeOrthPoly _ n _)))
    hr₂_mono hr₂_root
  obtain ⟨r, hr⟩ := splits_of_mul_splits ⟨r₁, hp1⟩ ⟨r₂, hp2⟩
  refine ⟨fun i ↦ r (Fin.cast (by omega) i), ?_⟩
  rw [closureCharPoly_extendedOddGramianClosure_of_mem_realizableMoments hn χ hu, hr]
  exact (Equiv.prod_comp (Fin.castOrderIso (by omega)).toEquiv (fun k ↦ X - C (r k))).symm
private lemma inv_gramianSubmatrix_skew_one :
    (gramianSubmatrix (![1, 0, 1, 1] : Fin 4 → ℝ) 1 (by omega))⁻¹ = 1 := by
  rw [show gramianSubmatrix (![1, 0, 1, 1] : Fin 4 → ℝ) 1 (by omega) = 1 by
    ext i j; fin_cases i; fin_cases j; simp [gramianSubmatrix_apply], inv_one]
/-- The skewed moment vector $(1, 0, 1, 1) \in \mathbb{R}^4$ belongs to `realizableMoments 3`. -/
theorem mem_realizableMoments_skewCounterexample_three :
    (![1, 0, 1, 1] : Fin 4 → ℝ) ∈ realizableMoments 3 := by
  let u : Fin 4 → ℝ := ![1, 0, 1, 1]
  rw [mem_realizableMoments_iff_posDef_gramianMatrix,
    posDef_gramianMatrix_iff_sigmaDiag_pos u 1 (by omega)]
  have hsub0 : (gramianSubmatrix u 0 (by omega)).PosDef :=
    ⟨isHermitian_gramianSubmatrix u 0 (by omega),
      fun _ hv ↦ False.elim (hv (Subsingleton.elim _ _))⟩
  refine ⟨by rw [← gramianMatrix_def u 0 (by omega), posDef_gramianMatrix_iff_sigmaDiag_pos]
             exact ⟨hsub0, by simp [u]⟩, ?_⟩
  rw [sigmaDiag_def]; dsimp only [u]; rw [inv_gramianSubmatrix_skew_one]
  simp [dotProduct, momentSlice_apply]
/-- At $M = 3, \chi = 3/4, u = (1,0,1,1)$, `closureCharPoly` is $X((X - 1/2)^3 + 5/8)$. -/
theorem closureCharPoly_extendedOddGramianClosure_skewCounterexample_three :
    closureCharPoly (extendedOddGramianClosure 2 (by omega) (3 / 4)) (![1, 0, 1, 1] : Fin 4 → ℝ) =
      X * ((X - C (1 / 2)) ^ 3 + C (5 / 8)) := by
  let u : Fin 4 → ℝ := ![1, 0, 1, 1]
  rw [closureCharPoly_extendedOddGramianClosure_of_mem_realizableMoments (by omega) (3 / 4)
    mem_realizableMoments_skewCounterexample_three]
  have hw : Fin.snoc u (extendedOddGramianClosure 2 (by omega) (3 / 4) u) =
      (![1, 0, 1, 1, 3 / 4] : Fin 5 → ℝ) := by
    rw [extendedOddGramianClosure_two]; ext i; fin_cases i <;> simp [u]
  have hG2 : (gramianSubmatrix u 2 (by omega))⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show gramianSubmatrix u 2 (by omega) = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [u, gramianSubmatrix_apply], inv_one]
  have hp1 : gramianOrthPoly u 1 (by omega) = X := by
    rw [gramianOrthPoly_def]; simp [u, momentSlice_apply]
  have hp2 : gramianOrthPoly u 2 (by omega) = X ^ 2 - X - 1 := by
    rw [gramianOrthPoly_def, hG2]; simp [u, Fin.sum_univ_two, momentSlice_apply]; ring
  have htilde : tildeOrthPoly (![1, 0, 1, 1, 3 / 4] : Fin 5 → ℝ) 2 (by omega) =
      X ^ 3 - C (3 / 4) * X - 1 := by
    rw [tildeOrthPoly_def, ← hw, gramianSubmatrix_snoc u _ 2 (by omega), hG2, hw]
    simp [Fin.sum_univ_two, momentSlice_apply]; ring
  have hs1 : sigmaSuper u 1 (by omega) = 1 := by
    rw [sigmaSuper_def]; simp [u, dotProduct, momentSlice_apply]
  have hs0 : sigmaDiag u 1 (by omega) = 1 := by
    rw [sigmaDiag_def]; simp [u, dotProduct, momentSlice_apply]
  simp only [Nat.reduceSub]; rw [hw, hp1, hp2, htilde, hs1, hs0]; apply Polynomial.funext; intro c
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]; ring
/-- At $M = 3$ and $\chi = 3 / 4$, `extendedOddGramianClosure` is not weakly hyperbolic. -/
theorem not_isWeaklyHyperbolic_extendedOddGramianClosure_two_three_fourths :
    ¬ IsWeaklyHyperbolic 3 (extendedOddGramianClosure 2 (by omega) (3 / 4)) := fun hweak ↦ by
  obtain ⟨r, hr⟩ :=
    (isWeaklyHyperbolic_iff.mp hweak).2 _ mem_realizableMoments_skewCounterexample_three
  rw [closureCharPoly_extendedOddGramianClosure_skewCounterexample_three] at hr
  let q : ℝ[X] := (X - C (1 / 2)) ^ 3 + C (5 / 8)
  have hlt : (C (5 / 8 : ℝ)).degree < ((X - C (1 / 2 : ℝ)) ^ 3).degree := by
    rw [degree_pow, degree_X_sub_C]; exact degree_C_le.trans_lt (by decide)
  have hq_monic : q.Monic := ((monic_X_sub_C (1 / 2 : ℝ)).pow 3).add_of_left hlt
  have hq_deg : q.natDegree = 3 := natDegree_eq_of_degree_eq_some
    ((degree_add_eq_left_of_degree_lt hlt).trans (by simp [degree_X_sub_C]))
  have hprod_roots := congrArg (fun p : ℝ[X] ↦ p.roots.card) hr
  rw [prod_X_sub_C_card_roots, roots_mul (mul_ne_zero X_ne_zero hq_monic.ne_zero),
    Multiset.card_add] at hprod_roots
  have hX_card := (card_roots' (X : ℝ[X])).trans_eq natDegree_X
  obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega : 0 < q.roots.card)
  have ha_eval : q.eval a = 0 := (mem_roots hq_monic.ne_zero).mp ha
  have hall_eq : ∀ b ∈ q.roots, b = a := fun b hb ↦ by
    have hb_eval : q.eval b = 0 := (mem_roots hq_monic.ne_zero).mp hb
    have hpow_eq : (b - 1 / 2) ^ 3 = (a - 1 / 2) ^ 3 := by
      simp only [q, eval_add, eval_pow, eval_sub, eval_X, eval_C] at ha_eval hb_eval; linarith
    linarith [(Odd.strictMono_pow (R := ℝ) (by decide : Odd 3)).injective hpow_eq]
  have hmult : 3 ≤ q.rootMultiplicity a := by
    rw [← count_roots, Multiset.eq_replicate_card.mpr hall_eq, Multiset.count_replicate_self]
    omega
  have hdeg_a : ((X - C a) ^ 3).natDegree = 3 := by rw [natDegree_pow, natDegree_X_sub_C, mul_one]
  have heq_poly : q = (X - C a) ^ 3 := eq_of_monic_of_dvd_of_natDegree_le
    ((monic_X_sub_C a).pow 3) hq_monic
    ((pow_dvd_pow _ hmult).trans (pow_rootMultiplicity_dvd q a)) (by omega)
  have hev0 := congrArg (eval 0) heq_poly; have hev1 := congrArg (eval 1) heq_poly
  simp only [q, eval_add, eval_pow, eval_sub, eval_X, eval_C] at hev0 hev1
  nlinarith [sq_nonneg a, sq_nonneg (1 - a)]
/-- At $M = 3$ and $\chi = 3 / 4$, `extendedOddGramianClosure` is not strictly hyperbolic. -/
theorem not_isStrictlyHyperbolic_extendedOddGramianClosure_two_three_fourths :
    ¬ IsStrictlyHyperbolic 3 (extendedOddGramianClosure 2 (by omega) (3 / 4)) := fun hstrict ↦
  not_isWeaklyHyperbolic_extendedOddGramianClosure_two_three_fourths hstrict.isWeaklyHyperbolic
/-- Closed-form extended odd Gramian characteristic polynomial at standard equilibrium. -/
theorem closureCharPoly_extendedOddGramianClosure_stdMaxwellian {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    closureCharPoly (extendedOddGramianClosure n hn χ) (maxwellianMoments (2 * n - 1) 1 0 1) =
      TauCeti.hermiteℝ (n - 1) * (TauCeti.hermiteℝ (n + 1) +
        C ((n : ℝ) * ((n : ℝ) + 1) / 2) * TauCeti.hermiteℝ (n - 1)) := by
  let u := maxwellianMoments (2 * n - 1) 1 0 1; let u_eq := maxwellianMoments (2 * n + 1) 1 0 1
  have hu := maxwellianMoments_mem_realizableMoments (M := 2 * n - 1) (v := 0)
    zero_lt_one zero_lt_one
  have hu_eq := maxwellianMoments_mem_realizableMoments (M := 2 * n + 1) (v := 0)
    zero_lt_one zero_lt_one
  have hstd_u := maxwellianMoments_std_eq_gaussianPDFReal (2 * n - 1)
  have hstd_eq := maxwellianMoments_std_eq_gaussianPDFReal (2 * n + 1)
  rw [closureCharPoly_extendedOddGramianClosure_of_mem_realizableMoments hn χ hu,
    gramianOrthPoly_stdGaussian_eq_hermiteℝ hstd_u (n - 1) (by omega),
    sigmaSuper_stdGaussian hstd_u (n - 1) (by omega), zero_div, mul_zero, map_zero, zero_mul,
    sub_zero]; congr 1
  let w : Fin (((2 * n - 1) + 1) + 1) → ℝ := Fin.snoc u (extendedOddGramianClosure n hn χ u)
  have hσ_u := (sigmaDiag_pos_of_mem_realizableMoments hu (n - 1) (by omega)).ne'
  have htilde_w := tildeOrthPoly_eq_sub_sigmaSkip w n hn (by omega)
    (by rw [gramianSubmatrix_snoc u _ (n - 1) (by omega)]
        exact (posDef_gramianSubmatrix_of_mem_realizableMoments hu (n - 1) (by omega)).isUnit)
    (by rwa [sigmaDiag_snoc u _ (n - 1) (by omega)])
  rw [sigmaSkip_snoc_extendedOddGramianClosure hn χ hσ_u,
    sigmaSuper_stdGaussian hstd_u (n - 1) (by omega), zero_pow two_ne_zero, mul_zero, zero_div,
    zero_div, map_zero, zero_mul, sub_zero] at htilde_w
  have htilde_eq := tildeOrthPoly_eq_sub_sigmaSkip u_eq n hn (by omega)
    (posDef_gramianSubmatrix_of_mem_realizableMoments hu_eq (n - 1) (by omega)).isUnit
    (sigmaDiag_pos_of_mem_realizableMoments hu_eq (n - 1) (by omega)).ne'
  have hg : gramianSubmatrix w (n - 1) (by omega) = gramianSubmatrix u_eq (n - 1) (by omega) := by
    rw [gramianSubmatrix_snoc u _ (n - 1) (by omega)]; exact gramianSubmatrix_congr (by omega)
      (by omega) fun _ _ ↦ by simp [u, u_eq, maxwellianMoments_apply]
  have hm : momentSlice w (n + 1) (n - 1) (by omega) =
      momentSlice u_eq (n + 1) (n - 1) (by omega) := by
    rw [momentSlice_snoc u _ (n + 1) (n - 1) (by omega)]; exact momentSlice_congr (by omega)
      (by omega) fun _ _ _ ↦ by simp [u, u_eq, maxwellianMoments_apply]
  have htilde_u_eq : tildeOrthPoly u_eq n (by omega) = TauCeti.hermiteℝ (n + 1) := by
    have hsucc := gramianOrthPoly_succ_eq_tildeOrthPoly_sub u_eq n (by omega)
      (posDef_gramianSubmatrix_of_mem_realizableMoments hu_eq n (by omega)).isUnit
      (sigmaDiag_pos_of_mem_realizableMoments hu_eq n (by omega)).ne'
    rw [gramianOrthPoly_stdGaussian_eq_hermiteℝ hstd_eq (n + 1) (by omega),
      sigmaSuper_stdGaussian hstd_eq n (by omega), zero_div, map_zero, zero_mul, sub_zero]
      at hsucc; exact hsucc.symm
  rw [htilde_u_eq, gramianOrthPoly_stdGaussian_eq_hermiteℝ hstd_eq (n - 1) (by omega),
    sigmaSkip_stdGaussian hstd_eq n hn (by omega),
    sigmaDiag_stdGaussian hstd_eq (n - 1) (by omega),
    show ((n + 1).factorial : ℝ) / 2 / ((n - 1).factorial : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]; field_simp [hfm]] at htilde_eq
  rw [htilde_w, hg, hm]; linear_combination -htilde_eq
private lemma hermiteℝ_one_eq : TauCeti.hermiteℝ 1 = X := by simp [hermiteℝ_eq_map_hermite]
private lemma hermiteℝ_two_eq : TauCeti.hermiteℝ 2 = X ^ 2 - 1 := by
  apply Polynomial.funext; intro c; rw [TauCeti.eval_hermiteℝ]; simp [sq]
private lemma hermiteℝ_three_eq : TauCeti.hermiteℝ 3 = X ^ 3 - C 3 * X := by
  apply Polynomial.funext; intro c; rw [TauCeti.eval_hermiteℝ]; simp; ring
private lemma hermiteℝ_four_eq : TauCeti.hermiteℝ 4 = X ^ 4 - C 6 * X ^ 2 + C 3 := by
  apply Polynomial.funext; intro c; rw [TauCeti.eval_hermiteℝ]; simp; ring
/-- At $M = 3$ ($n = 2$), `closureCharPoly` at standard Gaussian equilibrium is $X^4$. -/
theorem closureCharPoly_extendedOddGramianClosure_two_stdMaxwellian (χ : ℝ) :
    closureCharPoly (extendedOddGramianClosure 2 (by omega) χ) (maxwellianMoments 3 1 0 1) =
      X ^ 4 :=
  (closureCharPoly_extendedOddGramianClosure_stdMaxwellian (n := 2) (by omega) χ).trans <| by
    simp only [Nat.reduceSub, Nat.reduceAdd, hermiteℝ_one_eq, hermiteℝ_three_eq]
    apply Polynomial.funext; intro c; simp; ring
/-- At $M = 3$ ($n = 2$), root $0$ of `closureCharPoly` at equilibrium has multiplicity $4$. -/
theorem rootMultiplicity_zero_extendedOddGramianClosure_two_stdMaxwellian (χ : ℝ) :
    (closureCharPoly (extendedOddGramianClosure 2 (by omega) χ)
      (maxwellianMoments 3 1 0 1)).rootMultiplicity 0 = 4 := by
  rw [closureCharPoly_extendedOddGramianClosure_two_stdMaxwellian]
  simpa using rootMultiplicity_X_sub_C_pow (0 : ℝ) 4
/-- Non-diagonalizability of the $M = 3$ equilibrium Jacobian of `extendedOddGramianClosure`. -/
theorem not_exists_diag_fluxJacobian_extendedOddGramianClosure_two_stdMaxwellian (χ : ℝ) :
    ¬ ∃ (P : Matrix (Fin 4) (Fin 4) ℝ) (d : Fin 4 → ℝ), IsUnit P ∧
      P⁻¹ * fluxJacobian (extendedOddGramianClosure 2 (by omega) χ) (maxwellianMoments 3 1 0 1) *
        P = Matrix.diagonal d := by rintro ⟨P, d, hP, hsim⟩; (
  let J := fluxJacobian (extendedOddGramianClosure 2 (by omega) χ) (maxwellianMoments 3 1 0 1)
  have hdetP : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hcp : (Matrix.diagonal d).charpoly = X ^ 4 := by
    rw [← hsim, mul_assoc, Matrix.charpoly_mul_comm, mul_assoc, Matrix.mul_nonsing_inv P hdetP,
      mul_one, charpoly_fluxJacobian_eq_closureCharPoly,
      closureCharPoly_extendedOddGramianClosure_two_stdMaxwellian]
  have hd0 : d = 0 := by
    ext i; have hev := congrArg (eval (d i)) hcp
    rw [Matrix.charpoly_diagonal, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp),
      eval_pow, eval_X] at hev; exact (pow_eq_zero_iff (by omega)).mp hev.symm
  have h1 := congrArg (fun M ↦ P * M * P⁻¹) (show P⁻¹ * J * P = 0 by ext i j; simp [J, hsim, hd0])
  rw [← mul_assoc, ← mul_assoc, Matrix.mul_nonsing_inv P hdetP, one_mul, mul_assoc,
    Matrix.mul_nonsing_inv P hdetP, mul_one, mul_zero, zero_mul] at h1
  have hJ01 : J (0 : Fin 3).castSucc (0 : Fin 3).succ = 1 := fluxJacobian_castSucc_succ _ _ 0
  rw [h1, Matrix.zero_apply] at hJ01; exact one_ne_zero hJ01.symm)
/-- At $M = 3$ ($n = 2$), `extendedOddGramianClosure` is not strictly hyperbolic for $\chi$. -/
theorem not_isStrictlyHyperbolic_extendedOddGramianClosure_two (χ : ℝ) :
    ¬ IsStrictlyHyperbolic 3 (extendedOddGramianClosure 2 (by omega) χ) := fun hstrict ↦ by
  obtain ⟨P, hP, r, _, hJP⟩ := exists_invertible_diagonalization_fluxJacobian hstrict
    (maxwellianMoments_mem_realizableMoments (M := 3) (v := 0) zero_lt_one zero_lt_one)
  exact not_exists_diag_fluxJacobian_extendedOddGramianClosure_two_stdMaxwellian χ ⟨P, r, hP, hJP⟩
/-- At $M = 5$, `closureCharPoly` at equilibrium is $(X^2 - 1)(X^4 - 3)$ for any $\chi$. -/
theorem closureCharPoly_extendedOddGramianClosure_three_stdMaxwellian (χ : ℝ) :
    closureCharPoly (extendedOddGramianClosure 3 (by omega) χ) (maxwellianMoments 5 1 0 1) =
      (X ^ 2 - 1) * (X ^ 4 - C 3) :=
  (closureCharPoly_extendedOddGramianClosure_stdMaxwellian (n := 3) (by omega) χ).trans <| by
    simp only [Nat.reduceSub, Nat.reduceAdd, hermiteℝ_two_eq, hermiteℝ_four_eq]
    apply Polynomial.funext; intro c
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C, eval_one]; ring
/-- At $M = 5$ ($n = 3$), `extendedOddGramianClosure` is not weakly hyperbolic for any $\chi$. -/
theorem not_isWeaklyHyperbolic_extendedOddGramianClosure_three (χ : ℝ) :
    ¬ IsWeaklyHyperbolic 5 (extendedOddGramianClosure 3 (by omega) χ) := fun hweak ↦ by
  obtain ⟨r, hr⟩ := (isWeaklyHyperbolic_iff.mp hweak).2 _
    (maxwellianMoments_mem_realizableMoments (M := 5) (v := 0) zero_lt_one zero_lt_one)
  rw [closureCharPoly_extendedOddGramianClosure_three_stdMaxwellian] at hr
  let p₁ : ℝ[X] := (X ^ 2 - 1) * (X ^ 2 - C (Real.sqrt 3))
  let p₂ : ℝ[X] := X ^ 2 + C (Real.sqrt 3)
  have hfac : (X ^ 2 - 1) * (X ^ 4 - C (3 : ℝ)) = p₁ * p₂ := by
    apply Polynomial.funext; intro c
    simp only [p₁, p₂, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C, eval_one]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hp₁_monic : p₁.Monic := ((monic_X_pow 2).sub_of_left (by simp)).mul
    ((monic_X_pow 2).sub_of_left (degree_C_le.trans_lt (by simp)))
  have hp₂_monic : p₂.Monic := (monic_X_pow 2).add_of_left (degree_C_le.trans_lt (by simp))
  have hp₁_deg : p₁.natDegree ≤ 4 := natDegree_mul_le.trans (add_le_add (b := 2) (d := 2)
    ((natDegree_sub_le _ _).trans (by simp)) ((natDegree_sub_le _ _).trans (by simp)))
  have hp₂_roots : p₂.roots = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun x hx ↦ by
    have hev : p₂.eval x = 0 := (mem_roots hp₂_monic.ne_zero).mp hx
    simp only [p₂, eval_add, eval_pow, eval_X, eval_C] at hev
    linarith [add_pos_of_nonneg_of_pos (sq_nonneg x)
      (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]
  have hcard := congrArg (fun p : ℝ[X] ↦ p.roots.card) (hfac.symm.trans hr)
  rw [prod_X_sub_C_card_roots, roots_mul (mul_ne_zero hp₁_monic.ne_zero hp₂_monic.ne_zero),
    hp₂_roots, add_zero] at hcard
  have hle : p₁.roots.card ≤ 4 := (card_roots' p₁).trans hp₁_deg; omega
/-- At $M = 5$, `extendedOddGramianClosure` is not strictly hyperbolic for any $\chi$. -/
theorem not_isStrictlyHyperbolic_extendedOddGramianClosure_three (χ : ℝ) :
    ¬ IsStrictlyHyperbolic 5 (extendedOddGramianClosure 3 (by omega) χ) := fun hstrict ↦
  not_isWeaklyHyperbolic_extendedOddGramianClosure_three χ hstrict.isWeaklyHyperbolic

/-! ### Part 5: Gauge Invariance, Parameter Uniqueness, and Equilibrium Non-Preservation -/
private lemma degree_sum_fin_lt (d : ℕ) (v : Fin d → ℝ) :
    (∑ i : Fin d, C (v i) * X ^ (i : ℕ)).degree < (d : WithBot ℕ) := by
  rcases eq_or_ne d 0 with rfl | _; · simp
  exact (degree_sum_le Finset.univ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr
    fun i _ ↦ (degree_C_mul_X_pow_le (i : ℕ) (v i)).trans_lt (Nat.cast_lt.mpr i.isLt))
private lemma degree_X_mul_derivative_le {q : ℝ[X]} {m : ℕ} (hq : q.degree ≤ (m : WithBot ℕ)) :
    (X * derivative q).degree ≤ (m : WithBot ℕ) := by
  have hcm : (C (m : ℝ) * q).degree ≤ (m : WithBot ℕ) := by
    rcases eq_or_ne (m : ℝ) 0 with h0 | hm0; · simp [h0]
    exact (degree_C_mul hm0).trans_le hq
  simpa using degree_add_le_of_degree_le (degree_X_mul_derivative_sub_lt q m hq).le hcm
private lemma degree_X_mul_derivative_lt_of_lt {q : ℝ[X]} {m : ℕ}
    (hq : q.degree < (m : WithBot ℕ)) : (X * derivative q).degree < (m : WithBot ℕ) := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp [degree_eq_bot.mp (WithBot.lt_coe_bot.mp hq)]
  rcases eq_or_ne q 0 with rfl | hq0; · simp
  have hle : q.degree ≤ ((m - 1 : ℕ) : WithBot ℕ) := by
    rw [degree_eq_natDegree hq0] at hq ⊢
    exact Nat.cast_le.mpr (by have := Nat.cast_lt.mp hq; omega)
  exact (degree_X_mul_derivative_le hle).trans_lt (Nat.cast_lt.mpr (by omega))
private lemma apply_mul_derivative_decomp {L : ℝ[X] →ₗ[ℝ] ℝ} {p_prev q R : ℝ[X]} {n k : ℕ}
    {β : ℝ} (horth : ∀ {r : ℝ[X]}, r.degree < ((n - 1 : ℕ) : WithBot ℕ) → L (p_prev * r) = 0)
    (hdp : (derivative p_prev).degree < ((n - 1 : ℕ) : WithBot ℕ))
    (hq : q = X ^ (k + 1) - R - C β * p_prev) (hR : R.degree < ((n - 1 : ℕ) : WithBot ℕ)) :
    L (p_prev * derivative q) = ((k : ℝ) + 1) * L (p_prev * X ^ k) := by
  have hexp : derivative q = C ((k : ℝ) + 1) * X ^ k - derivative R -
      C β * derivative p_prev := by
    rw [hq, derivative_sub, derivative_sub, derivative_C_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]
  rw [hexp, mul_sub, mul_sub, map_sub, map_sub,
    show p_prev * (C ((k : ℝ) + 1) * X ^ k) = ((k : ℝ) + 1) • (p_prev * X ^ k)
      by rw [smul_eq_C_mul]; ring,
    show p_prev * (C β * derivative p_prev) = β • (p_prev * derivative p_prev)
      by rw [smul_eq_C_mul]; ring,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    horth (degree_derivative_le.trans_lt hR), horth hdp, mul_zero, sub_zero, sub_zero]
private lemma apply_mul_X_derivative_decomp {L : ℝ[X] →ₗ[ℝ] ℝ} {p_prev q R : ℝ[X]} {n k : ℕ}
    {β S0 : ℝ} (horth : ∀ {r : ℝ[X]}, r.degree < ((n - 1 : ℕ) : WithBot ℕ) → L (p_prev * r) = 0)
    (hXdp : L (p_prev * (X * derivative p_prev)) = ((n - 1 : ℕ) : ℝ) * S0)
    (hq : q = X ^ (k + 1) - R - C β * p_prev) (hR : R.degree < ((n - 1 : ℕ) : WithBot ℕ)) :
    L (p_prev * (X * derivative q)) =
      ((k : ℝ) + 1) * L (p_prev * X ^ (k + 1)) - β * (((n - 1 : ℕ) : ℝ) * S0) := by
  have hexp : X * derivative q = C ((k : ℝ) + 1) * X ^ (k + 1) - X * derivative R -
      C β * (X * derivative p_prev) := by
    rw [hq, derivative_sub, derivative_sub, derivative_C_mul, derivative_X_pow]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one,
      pow_succ]; ring
  rw [hexp, mul_sub, mul_sub, map_sub, map_sub,
    show p_prev * (C ((k : ℝ) + 1) * X ^ (k + 1)) = ((k : ℝ) + 1) • (p_prev * X ^ (k + 1))
      by rw [smul_eq_C_mul]; ring,
    show p_prev * (C β * (X * derivative p_prev)) = β • (p_prev * (X * derivative p_prev))
      by rw [smul_eq_C_mul]; ring,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    horth (degree_X_mul_derivative_lt_of_lt hR), hXdp, sub_zero]
private lemma closedMomentFunctional_charPoly_extendedOddGramianClosure {n : ℕ} (hn : 1 ≤ n)
    (χ : ℝ) {u : Fin ((2 * n - 1) + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n - 1)) :
    let C₀ := extendedOddGramianClosure n hn χ; let L := closedMomentFunctional C₀ u
    let P := closureCharPoly C₀ u; L P = 0 ∧
      L (derivative P) = ((n : ℝ) + 1 - 2 * χ * (n : ℝ)) * sigmaSuper u (n - 1) (by omega) ∧
      L (X * derivative P) = 0 := by
  intro C₀ L P; let w : Fin (((2 * n - 1) + 1) + 1) → ℝ := Fin.snoc u (C₀ u)
  have hLw : ∀ k (hk : k ≤ 2 * n), L (X ^ k) = w ⟨k, by omega⟩ := fun k _ ↦
    closedMomentFunctional_snoc_X_pow C₀ u k (by omega)
  have hLu : ∀ k (hk : k < 2 * n), L (X ^ k) = u ⟨k, by omega⟩ := fun k _ ↦
    closedMomentFunctional_X_pow_lt C₀ u (by omega)
  have hG_prev := (posDef_gramianSubmatrix_of_mem_realizableMoments hu (n - 1) (by omega)).isUnit
  have hG_cur := (posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)).isUnit
  have hGw_prev : IsUnit (gramianSubmatrix w (n - 1) (by omega)) := by
    rwa [gramianSubmatrix_snoc u (C₀ u) (n - 1) (by omega)]
  have hGw_cur : IsUnit (gramianSubmatrix w n (by omega)) := by
    rwa [gramianSubmatrix_snoc u (C₀ u) n (by omega)]
  have hσ_prev := (sigmaDiag_pos_of_mem_realizableMoments hu (n - 1) (by omega)).ne'
  have hσw_prev : sigmaDiag w (n - 1) (by omega) ≠ 0 := by
    rwa [sigmaDiag_snoc u (C₀ u) (n - 1) (by omega)]
  let p_prev := gramianOrthPoly u (n - 1) (by omega); let p_cur := gramianOrthPoly u n (by omega)
  let p_tilde := tildeOrthPoly w n (by omega); let S1 := sigmaSuper u (n - 1) (by omega)
  let S0 := sigmaDiag u (n - 1) (by omega); let α₀ := 2 * χ * (S1 / S0)
  have hp_prev_deg := degree_gramianOrthPoly u (n - 1) (by omega)
  have hp_prev_lt_n := hp_prev_deg.trans_lt (Nat.cast_lt.mpr (by omega) : _ < (n : WithBot ℕ))
  have hdp_prev := (degree_derivative_lt
    (monic_gramianOrthPoly u (n - 1) (by omega)).ne_zero).trans_eq hp_prev_deg
  have horth_prev : ∀ {q : ℝ[X]}, q.degree < ((n - 1 : ℕ) : WithBot ℕ) → L (p_prev * q) = 0 :=
    fun hq ↦ apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG_prev L
      (fun k _ ↦ hLu k (by omega)) hq
  have horth_cur : ∀ {q : ℝ[X]}, q.degree < (n : WithBot ℕ) → L (p_cur * q) = 0 :=
    fun hq ↦ apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG_cur L
      (fun k _ ↦ hLu k (by omega)) hq
  have horth_tilde : ∀ {q : ℝ[X]}, q.degree < (n : WithBot ℕ) → L (p_tilde * q) = 0 :=
    fun hq ↦ apply_tildeOrthPoly_mul_of_degree_lt (by omega) hGw_cur L hLw hq
  have hP_eq : P = p_prev * (p_tilde - C α₀ * p_cur) :=
    closureCharPoly_extendedOddGramianClosure_of_mem_realizableMoments hn χ hu
  have hL_p_sq : L (p_prev * p_prev) = S0 := by
    rw [← sq]; exact sigmaDiag_eq_apply_gramianOrthPoly_sq u (n - 1) (by omega) hG_prev L
      fun j _ ↦ hLu j (by omega)
  have hL_sup : L (p_prev * X ^ n) = S1 := by
    simpa only [show n - 1 + 1 = n by omega] using sigmaSuper_eq_apply_gramianOrthPoly_mul_X_pow u
      (n - 1) (by omega) L fun j _ ↦ hLu j (by omega)
  have hL_skip : L (p_prev * X ^ (n + 1)) = sigmaSkip w n hn (by omega) := by
    rw [show p_prev = gramianOrthPoly w (n - 1) (by omega) from
      (gramianOrthPoly_snoc u (C₀ u) (n - 1) (by omega)).symm]
    exact sigmaSkip_eq_apply_gramianOrthPoly_mul_X_pow w n hn (by omega) L hLw
  have hcond1 : L P = 0 := by
    rw [hP_eq, show p_prev * (p_tilde - C α₀ * p_cur) = p_tilde * p_prev - α₀ • (p_cur * p_prev)
      by rw [smul_eq_C_mul]; ring, map_sub, map_smul, horth_tilde hp_prev_lt_n,
      horth_cur hp_prev_lt_n, smul_zero, sub_zero]
  let R_tilde : ℝ[X] := ∑ i : Fin (n - 1), C (((gramianSubmatrix w (n - 1) (by omega))⁻¹ *ᵥ
    momentSlice w (n + 1) (n - 1) (by omega)) i) * X ^ (i : ℕ)
  have hR_tilde_deg := degree_sum_fin_lt (n - 1)
    ((gramianSubmatrix w (n - 1) (by omega))⁻¹ *ᵥ momentSlice w (n + 1) (n - 1) (by omega))
  let β_skip : ℝ := sigmaSkip w n hn (by omega) / S0
  have htilde_decomp : p_tilde = X ^ (n + 1) - R_tilde - C β_skip * p_prev := by
    have h := tildeOrthPoly_eq_sub_sigmaSkip w n hn (by omega) hGw_prev hσw_prev
    rwa [gramianOrthPoly_snoc u (C₀ u) (n - 1) (by omega),
      sigmaDiag_snoc u (C₀ u) (n - 1) (by omega)] at h
  let R_cur : ℝ[X] := ∑ i : Fin (n - 1), C (((gramianSubmatrix u (n - 1) (by omega))⁻¹ *ᵥ
    momentSlice u (n - 1 + 1) (n - 1) (by omega)) i) * X ^ (i : ℕ)
  have hR_cur_deg := degree_sum_fin_lt (n - 1)
    ((gramianSubmatrix u (n - 1) (by omega))⁻¹ *ᵥ momentSlice u (n - 1 + 1) (n - 1) (by omega))
  have hcur_decomp : p_cur = X ^ ((n - 1) + 1) - R_cur - C (S1 / S0) * p_prev := by
    dsimp only [p_cur, p_prev, S1, S0, R_cur]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
    rw [gramianOrthPoly_succ_eq_tildeOrthPoly_sub u m (by omega) hG_prev hσ_prev,
      tildeOrthPoly_def]
  have hderivP : derivative P = p_tilde * derivative p_prev - α₀ • (p_cur * derivative p_prev) +
      p_prev * derivative p_tilde - α₀ • (p_prev * derivative p_cur) := by
    rw [hP_eq, derivative_mul, derivative_sub, derivative_C_mul, smul_eq_C_mul, smul_eq_C_mul]
    ring
  have hcond2 : L (derivative P) = ((n : ℝ) + 1 - 2 * χ * (n : ℝ)) * S1 := by
    have hdp_lt_n := degree_derivative_le.trans_lt hp_prev_lt_n
    rw [hderivP, map_sub, map_add, map_sub, map_smul, map_smul, horth_tilde hdp_lt_n,
      horth_cur hdp_lt_n, apply_mul_derivative_decomp horth_prev hdp_prev htilde_decomp
        hR_tilde_deg, apply_mul_derivative_decomp horth_prev hdp_prev hcur_decomp hR_cur_deg,
      hL_sup, sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow u (n - 1) (by omega) L
        fun j _ ↦ hLu j (by omega), Nat.cast_sub hn]
    simp only [smul_eq_mul, mul_zero, sub_zero, zero_add, α₀]
    dsimp only [S1, S0]; field_simp [hσ_prev]; push_cast; ring
  have hcond3 : L (X * derivative P) = 0 := by
    have hXdp_lt_n := (degree_X_mul_derivative_le hp_prev_deg.le).trans_lt
      (Nat.cast_lt.mpr (by omega) : ((n - 1 : ℕ) : WithBot ℕ) < (n : WithBot ℕ))
    let r_prev := X * derivative p_prev - C ((n - 1 : ℕ) : ℝ) * p_prev
    have hL_Xdp_prev : L (p_prev * (X * derivative p_prev)) = ((n - 1 : ℕ) : ℝ) * S0 := by
      rw [show p_prev * (X * derivative p_prev) = ((n - 1 : ℕ) : ℝ) • (p_prev * p_prev) +
          p_prev * r_prev by simp only [r_prev, smul_eq_C_mul]; ring,
        map_add, map_smul, smul_eq_mul, hL_p_sq,
        horth_prev (degree_X_mul_derivative_sub_lt p_prev (n - 1) hp_prev_deg.le), add_zero]
    have hXderivP : X * derivative P = p_tilde * (X * derivative p_prev) -
        α₀ • (p_cur * (X * derivative p_prev)) + p_prev * (X * derivative p_tilde) -
        α₀ • (p_prev * (X * derivative p_cur)) := by rw [hderivP]; simp only [smul_eq_C_mul]; ring
    rw [hXderivP, map_sub, map_add, map_sub, map_smul, map_smul, horth_tilde hXdp_lt_n,
      horth_cur hXdp_lt_n, apply_mul_X_derivative_decomp horth_prev hL_Xdp_prev htilde_decomp
        hR_tilde_deg, apply_mul_X_derivative_decomp horth_prev hL_Xdp_prev hcur_decomp hR_cur_deg,
      show (n - 1) + 1 = n by omega, hL_skip, hL_sup, Nat.cast_sub hn]
    simp only [smul_eq_mul, mul_zero, sub_zero, zero_add, α₀]; dsimp only [β_skip, w, C₀, S1, S0]
    rw [sigmaSkip_snoc_extendedOddGramianClosure hn χ hσ_prev]; field_simp [hσ_prev]; ring
  exact ⟨hcond1, hcond2, hcond3⟩
private lemma exists_mem_realizableMoments_sigmaSuper_ne_zero {n : ℕ} (hn : 1 ≤ n) :
    ∃ u ∈ realizableMoments (2 * n - 1), sigmaSuper u (n - 1) (by omega) ≠ 0 := by
  let u₀ := maxwellianMoments (2 * n - 1) 1 0 1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_realizableMoments (2 * n - 1)) u₀
    (maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one)
  let idx : Fin ((2 * n - 1) + 1) := Fin.last (2 * n - 1)
  let u₁ := Function.update u₀ idx (u₀ idx + ε / 2)
  have hu₁ : u₁ ∈ realizableMoments (2 * n - 1) := hball <| Metric.mem_ball.mpr <|
    (dist_pi_lt_iff hε).mpr fun b ↦ by
      by_cases hb : b = idx
      · subst hb; simp [u₁, abs_of_pos hε, half_lt_self hε]
      · simp [u₁, Function.update_of_ne hb, hε]
  have hlt : ∀ j (hj : j < 2 * n - 1), u₁ ⟨j, by omega⟩ = u₀ ⟨j, by omega⟩ := fun _ hj ↦
    Function.update_of_ne (Fin.ne_of_val_ne (by simp [idx]; omega)) _ _
  have hdiff : sigmaSuper u₁ (n - 1) (by omega) - sigmaSuper u₀ (n - 1) (by omega) = ε / 2 := by
    rw [sigmaSuper_def, sigmaSuper_def,
      show u₁ ⟨2 * (n - 1) + 1, by omega⟩ = u₀ ⟨2 * (n - 1) + 1, by omega⟩ + ε / 2 by
        rw [show (⟨2 * (n - 1) + 1, by omega⟩ : Fin ((2 * n - 1) + 1)) = idx from
          Fin.ext (by simp [idx]; omega)]; simp [u₁],
      momentSlice_congr (u₁ := u₁) (u₂ := u₀) (start := n - 1 + 1) (by omega) (by omega)
        (fun _ _ _ ↦ hlt _ (by omega)),
      momentSlice_congr (u₁ := u₁) (u₂ := u₀) (start := n - 1) (by omega) (by omega)
        (fun _ _ _ ↦ hlt _ (by omega)),
      gramianSubmatrix_congr (u₁ := u₁) (u₂ := u₀) (by omega) (by omega)
        fun _ _ ↦ hlt _ (by omega)]; ring
  rw [sigmaSuper_stdGaussian (maxwellianMoments_std_eq_gaussianPDFReal (2 * n - 1)) (n - 1)
    (by omega), sub_zero] at hdiff; exact ⟨u₁, hu₁, hdiff ▸ (half_pos hε).ne'⟩
/-- `extendedOddGramianClosure n hn χ` is gauge-invariant iff $\chi = \frac{n + 1}{2n}$. -/
theorem isGaugeInvariantClosure_extendedOddGramianClosure_iff {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    IsGaugeInvariantClosure (2 * n - 1) (extendedOddGramianClosure n hn χ) ↔
      χ = ((n : ℝ) + 1) / (2 * (n : ℝ)) := by
  rw [isGaugeInvariantClosure_iff_charPoly_conditions
    (isMomentClosure_extendedOddGramianClosure hn χ)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n : (2 * (n : ℝ)) ≠ 0 := by positivity
  refine ⟨fun hall ↦ ?_, fun hχ ↦ ?_⟩
  · obtain ⟨u, hu, hsup⟩ := exists_mem_realizableMoments_sigmaSuper_ne_zero hn
    have h2 := (hall u hu).2.1
    rw [(closedMomentFunctional_charPoly_extendedOddGramianClosure hn χ hu).2.1] at h2
    exact (eq_div_iff h2n).mpr (by linarith [(mul_eq_zero.mp h2).resolve_right hsup])
  · subst hχ; intro u hu
    obtain ⟨h1, h2, h3⟩ := closedMomentFunctional_charPoly_extendedOddGramianClosure hn
      (((n : ℝ) + 1) / (2 * (n : ℝ))) hu
    refine ⟨h1, ?_, h3⟩; rw [h2, show (n : ℝ) + 1 - 2 * (((n : ℝ) + 1) / (2 * (n : ℝ))) * (n : ℝ)
      = 0 by field_simp [h2n]; ring, zero_mul]
/-- `extendedOddGramianClosure` with $\chi = \frac{n + 1}{2n}$ is fully gauge-invariant. -/
theorem isGaugeInvariantClosure_extendedOddGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    IsGaugeInvariantClosure (2 * n - 1)
      (extendedOddGramianClosure n hn (((n : ℝ) + 1) / (2 * (n : ℝ)))) :=
  (isGaugeInvariantClosure_extendedOddGramianClosure_iff hn _).mpr rfl
/-- Standard Maxwellian $(1, 0, 1)$ defect of `extendedOddGramianClosure` is $(n + 1)! / 2$. -/
theorem stdMaxwellian_moment_sub_extendedOddGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    distributionMoment (maxwellianDensity 1 0 1) (2 * n) -
      extendedOddGramianClosure n hn χ (maxwellianMoments (2 * n - 1) 1 0 1) =
      ((n + 1).factorial : ℝ) / 2 := by
  let u_eq := maxwellianMoments (2 * n) 1 0 1
  rw [show distributionMoment (maxwellianDensity 1 0 1) (2 * n) = u_eq ⟨2 * n, by omega⟩ by
      simp [u_eq, maxwellianMoments_apply], extendedOddGramianClosure_apply,
    sigmaSuper_stdGaussian (maxwellianMoments_std_eq_gaussianPDFReal (2 * n - 1)) (n - 1)
      (by omega), zero_pow two_ne_zero, mul_zero, zero_div, add_zero,
    momentSlice_congr (u₁ := maxwellianMoments (2 * n - 1) 1 0 1) (u₂ := u_eq) (start := n + 1)
      (by omega) (by omega) fun _ _ _ ↦ by simp [u_eq, maxwellianMoments_apply],
    momentSlice_congr (u₁ := maxwellianMoments (2 * n - 1) 1 0 1) (u₂ := u_eq) (start := n - 1)
      (by omega) (by omega) fun _ _ _ ↦ by simp [u_eq, maxwellianMoments_apply],
    gramianSubmatrix_congr (u₁ := maxwellianMoments (2 * n - 1) 1 0 1) (u₂ := u_eq)
      (by omega) (by omega) fun _ _ ↦ by simp [u_eq, maxwellianMoments_apply],
    ← sigmaSkip_def u_eq n hn (by omega)]
  exact sigmaSkip_stdGaussian (maxwellianMoments_std_eq_gaussianPDFReal (2 * n)) n hn (by omega)
/-- `extendedOddGramianClosure` does not preserve centered Gaussian equilibria for $1 \le n$. -/
theorem not_isCenteredGaussianEquilibriumPreserving_extendedOddGramianClosure {n : ℕ}
    (hn : 1 ≤ n) (χ : ℝ) : ¬ IsCenteredGaussianEquilibriumPreserving (2 * n - 1)
      (extendedOddGramianClosure n hn χ) := fun heq ↦ by
  have h1 := (isCenteredGaussianEquilibriumPreserving_iff.mp heq).2 1 1 zero_lt_one zero_lt_one
  have hsub := stdMaxwellian_moment_sub_extendedOddGramianClosure hn χ
  rw [congrArg (distributionMoment (maxwellianDensity 1 0 1))
    (by omega : 2 * n = (2 * n - 1) + 1), h1, sub_self] at hsub
  exact (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))) zero_lt_two).ne' hsub.symm
/-- `extendedOddGramianClosure` does not preserve Gaussian equilibria for $1 \le n$ and $\chi$. -/
theorem not_isGaussianEquilibriumPreserving_extendedOddGramianClosure {n : ℕ} (hn : 1 ≤ n)
    (χ : ℝ) : ¬ IsGaussianEquilibriumPreserving (2 * n - 1)
      (extendedOddGramianClosure n hn χ) := fun heq ↦
  not_isCenteredGaussianEquilibriumPreserving_extendedOddGramianClosure hn χ
    heq.isCenteredGaussianEquilibriumPreserving
/-- `extendedOddGramianClosure` is not structure-preserving for any $1 \le n$ and $\chi$. -/
theorem not_isStructurePreserving_extendedOddGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    ¬ IsStructurePreserving (2 * n - 1) (extendedOddGramianClosure n hn χ) := fun hsp ↦
  not_isGaussianEquilibriumPreserving_extendedOddGramianClosure hn χ
    hsp.isGaussianEquilibriumPreserving

/-! ### Part 6: Relative Closure Error, Model Kinetic Distributions, and Realizability Boundary -/
/-- Relative moment error $|(u_{\mathrm{closure}} - u_{\mathrm{true}}) / u_{\mathrm{true}}|$. -/
noncomputable def closureRelativeError (u_closure u_true : ℝ) : ℝ :=
  |(u_closure - u_true) / u_true|
/-- Definitional unfolding of `closureRelativeError`. -/
theorem closureRelativeError_def :
    closureRelativeError = fun u_closure u_true : ℝ ↦ |(u_closure - u_true) / u_true| := by rfl
/-- Evaluation formula for `closureRelativeError`. -/
@[simp, grind =] theorem closureRelativeError_apply (u_closure u_true : ℝ) :
    closureRelativeError u_closure u_true = |(u_closure - u_true) / u_true| := by rfl
/-- `closureRelativeError` is always nonnegative. -/
theorem closureRelativeError_nonneg (u_closure u_true : ℝ) :
    0 ≤ closureRelativeError u_closure u_true := abs_nonneg _
/-- For $u_{\mathrm{true}} \ne 0$, `closureRelativeError` vanishes iff the prediction is exact. -/
theorem closureRelativeError_eq_zero_iff {u_closure u_true : ℝ} (hu : u_true ≠ 0) :
    closureRelativeError u_closure u_true = 0 ↔ u_closure = u_true := by
  rw [closureRelativeError_apply, abs_eq_zero, div_eq_zero_iff, sub_eq_zero]; exact or_iff_left hu
/-- Bimodal superposition of two Maxwellian velocity distributions. -/
noncomputable def bimodalMaxwellian (ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ c : ℝ) : ℝ :=
  maxwellianDensity ρ₁ v₁ θ₁ c + maxwellianDensity ρ₂ v₂ θ₂ c
/-- Definitional unfolding of `bimodalMaxwellian`. -/
theorem bimodalMaxwellian_def (ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ : ℝ) : bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ =
    fun c ↦ maxwellianDensity ρ₁ v₁ θ₁ c + maxwellianDensity ρ₂ v₂ θ₂ c := by rfl
/-- Evaluation formula for `bimodalMaxwellian`. -/
@[simp, grind =] theorem bimodalMaxwellian_apply (ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ c : ℝ) :
    bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ c =
      maxwellianDensity ρ₁ v₁ θ₁ c + maxwellianDensity ρ₂ v₂ θ₂ c := by rfl
private lemma maxwellianDensity_eq_rho_mul_unit {ρ v θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    maxwellianDensity ρ v θ c = ρ * maxwellianDensity 1 v θ c := by
  rw [maxwellianDensity_eq_mul_gaussianPDFReal hθ c,
    maxwellianDensity_eq_mul_gaussianPDFReal hθ c, one_mul]
/-- Total mass $\int f_{\mathrm{BM}}\,dc = \rho_1 + \rho_2$ for $\theta_1, \theta_2 > 0$. -/
theorem integral_bimodalMaxwellian {ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) :
    (∫ c : ℝ, bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ c) = ρ₁ + ρ₂ := by
  have hint : ∀ {v θ : ℝ} (hθ : 0 < θ), Integrable (fun c ↦ gaussianPDFReal v ⟨θ, hθ.le⟩ c) :=
    fun {v _} hθ ↦
      (isDistributionDensity_maxwellianDensity (v := v) zero_lt_one hθ).integrable.congr
        (Filter.Eventually.of_forall fun c ↦ by
          dsimp only; rw [maxwellianDensity_eq_mul_gaussianPDFReal hθ, one_mul])
  have hfn : (∫ c : ℝ, bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ c) =
      ∫ c : ℝ, ρ₁ * gaussianPDFReal v₁ ⟨θ₁, hθ₁.le⟩ c + ρ₂ * gaussianPDFReal v₂ ⟨θ₂, hθ₂.le⟩ c :=
    integral_congr_ae (Filter.Eventually.of_forall fun c ↦ by
      dsimp only; rw [bimodalMaxwellian_apply, maxwellianDensity_eq_mul_gaussianPDFReal hθ₁,
        maxwellianDensity_eq_mul_gaussianPDFReal hθ₂])
  rw [hfn, integral_add ((hint hθ₁).const_mul ρ₁) ((hint hθ₂).const_mul ρ₂), integral_const_mul,
    integral_const_mul, integral_gaussianPDFReal_eq_one v₁ (Subtype.ext_iff.not.mpr hθ₁.ne'),
    integral_gaussianPDFReal_eq_one v₂ (Subtype.ext_iff.not.mpr hθ₂.ne'), mul_one, mul_one]
/-- Linearity of velocity moments of `bimodalMaxwellian` for $\theta_1, \theta_2 > 0$. -/
theorem distributionMoment_bimodalMaxwellian {ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (k : ℕ) : distributionMoment (bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂) k =
      ρ₁ * distributionMoment (maxwellianDensity 1 v₁ θ₁) k +
        ρ₂ * distributionMoment (maxwellianDensity 1 v₂ θ₂) k := by
  have h1 := isDistributionDensity_maxwellianDensity (v := v₁) zero_lt_one hθ₁
  have h2 := isDistributionDensity_maxwellianDensity (v := v₂) zero_lt_one hθ₂
  rw [distributionMoment_def, distributionMoment_def, distributionMoment_def]
  have hfn : (∫ c : ℝ, c ^ k * bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ c) = ∫ c : ℝ,
      ρ₁ * (c ^ k * maxwellianDensity 1 v₁ θ₁ c) + ρ₂ * (c ^ k * maxwellianDensity 1 v₂ θ₂ c) :=
    integral_congr_ae (Filter.Eventually.of_forall fun c ↦ by
      dsimp only; rw [bimodalMaxwellian_apply, maxwellianDensity_eq_rho_mul_unit hθ₁,
        maxwellianDensity_eq_rho_mul_unit hθ₂]; ring)
  rw [hfn, integral_add ((h1.integrable_pow_mul k).const_mul ρ₁)
    ((h2.integrable_pow_mul k).const_mul ρ₂), integral_const_mul, integral_const_mul]
/-- `bimodalMaxwellian` is a density for $\theta_i > 0$, $\rho_i \ge 0$, $\rho_1 + \rho_2 > 0$. -/
theorem isDistributionDensity_bimodalMaxwellian {ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (hθ₂ : 0 < θ₂) (hρ₁ : 0 ≤ ρ₁) (hρ₂ : 0 ≤ ρ₂) (hρ_pos : 0 < ρ₁ + ρ₂) :
    IsDistributionDensity (bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂) := by
  have hd1 := isDistributionDensity_maxwellianDensity (v := v₁) zero_lt_one hθ₁
  have hd2 := isDistributionDensity_maxwellianDensity (v := v₂) zero_lt_one hθ₂
  have hfn : bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ =
      fun c ↦ ρ₁ * maxwellianDensity 1 v₁ θ₁ c + ρ₂ * maxwellianDensity 1 v₂ θ₂ c := by
    ext c; rw [bimodalMaxwellian_apply, maxwellianDensity_eq_rho_mul_unit hθ₁,
      maxwellianDensity_eq_rho_mul_unit hθ₂]
  rw [isDistributionDensity_iff]; refine ⟨by
      rw [hfn]; exact (hd1.measurable.const_mul ρ₁).add (hd2.measurable.const_mul ρ₂), fun c ↦ by
      rw [hfn]; exact add_nonneg (mul_nonneg hρ₁ (hd1.nonneg c)) (mul_nonneg hρ₂ (hd2.nonneg c)),
    by rwa [integral_bimodalMaxwellian hθ₁ hθ₂], fun k ↦ ?_⟩
  rw [show (fun c : ℝ ↦ c ^ k * bimodalMaxwellian ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ c) = fun c ↦
    ρ₁ * (c ^ k * maxwellianDensity 1 v₁ θ₁ c) + ρ₂ * (c ^ k * maxwellianDensity 1 v₂ θ₂ c) by
    ext c; rw [hfn]; ring]
  exact ((hd1.integrable_pow_mul k).const_mul ρ₁).add ((hd2.integrable_pow_mul k).const_mul ρ₂)
/-- Rankine-Hugoniot downstream density ratio $\rho_*(\mathrm{Ma}, \gamma)$. -/
noncomputable def rankineHugoniotDensity (Ma γ : ℝ) : ℝ :=
  Ma ^ 2 * (γ + 1) / (2 + Ma ^ 2 * (γ - 1))
/-- Definitional unfolding of `rankineHugoniotDensity`. -/
theorem rankineHugoniotDensity_def :
    rankineHugoniotDensity = fun Ma γ : ℝ ↦ Ma ^ 2 * (γ + 1) / (2 + Ma ^ 2 * (γ - 1)) := by rfl
/-- Evaluation formula for `rankineHugoniotDensity`. -/
@[simp, grind =] theorem rankineHugoniotDensity_apply (Ma γ : ℝ) :
    rankineHugoniotDensity Ma γ = Ma ^ 2 * (γ + 1) / (2 + Ma ^ 2 * (γ - 1)) := by rfl
/-- Rankine-Hugoniot downstream velocity parameter $v_* = \mathrm{Ma} / \rho_*$. -/
noncomputable def rankineHugoniotVelocity (Ma γ : ℝ) : ℝ := Ma / rankineHugoniotDensity Ma γ
/-- Definitional unfolding of `rankineHugoniotVelocity`. -/
theorem rankineHugoniotVelocity_def :
    rankineHugoniotVelocity = fun Ma γ : ℝ ↦ Ma / rankineHugoniotDensity Ma γ := by rfl
/-- Evaluation formula for `rankineHugoniotVelocity`. -/
@[simp, grind =] theorem rankineHugoniotVelocity_apply (Ma γ : ℝ) :
    rankineHugoniotVelocity Ma γ = Ma / rankineHugoniotDensity Ma γ := by rfl
/-- Rankine-Hugoniot downstream temperature ratio $\theta_*(\mathrm{Ma}, \gamma)$. -/
noncomputable def rankineHugoniotTemperature (Ma γ : ℝ) : ℝ :=
  (1 - γ + 2 * γ * Ma ^ 2) / ((1 + γ) * rankineHugoniotDensity Ma γ)
/-- Definitional unfolding of `rankineHugoniotTemperature`. -/
theorem rankineHugoniotTemperature_def : rankineHugoniotTemperature = fun Ma γ : ℝ ↦
    (1 - γ + 2 * γ * Ma ^ 2) / ((1 + γ) * rankineHugoniotDensity Ma γ) := by rfl
/-- Evaluation formula for `rankineHugoniotTemperature`. -/
@[simp, grind =] theorem rankineHugoniotTemperature_apply (Ma γ : ℝ) :
    rankineHugoniotTemperature Ma γ =
      (1 - γ + 2 * γ * Ma ^ 2) / ((1 + γ) * rankineHugoniotDensity Ma γ) := by rfl
/-- Mott-Smith bimodal shock-wave velocity distribution at spatial position $x$. -/
noncomputable def mottSmithDensity (Ma x c γ : ℝ) : ℝ :=
  bimodalMaxwellian (1 / (1 + Real.exp x)) (Ma * Real.sqrt γ) 1
    ((1 - 1 / (1 + Real.exp x)) * rankineHugoniotDensity Ma γ)
    (rankineHugoniotVelocity Ma γ * Real.sqrt γ) (rankineHugoniotTemperature Ma γ) c
/-- Definitional unfolding of `mottSmithDensity`. -/
theorem mottSmithDensity_def (Ma x c γ : ℝ) :
    mottSmithDensity Ma x c γ = bimodalMaxwellian (1 / (1 + Real.exp x)) (Ma * Real.sqrt γ) 1
      ((1 - 1 / (1 + Real.exp x)) * rankineHugoniotDensity Ma γ)
      (rankineHugoniotVelocity Ma γ * Real.sqrt γ) (rankineHugoniotTemperature Ma γ) c := by rfl
/-- Evaluation formula for `mottSmithDensity`. -/
@[simp, grind =] theorem mottSmithDensity_apply (Ma x c γ : ℝ) :
    mottSmithDensity Ma x c γ = bimodalMaxwellian (1 / (1 + Real.exp x)) (Ma * Real.sqrt γ) 1
      ((1 - 1 / (1 + Real.exp x)) * rankineHugoniotDensity Ma γ)
      (rankineHugoniotVelocity Ma γ * Real.sqrt γ) (rankineHugoniotTemperature Ma γ) c := by rfl
/-- For $\mathrm{Ma} > 1$ and $\gamma > 1$, `mottSmithDensity` is a kinetic density at any $x$. -/
theorem isDistributionDensity_mottSmithDensity {Ma γ : ℝ} (hMa : 1 < Ma) (hγ : 1 < γ) (x : ℝ) :
    IsDistributionDensity (fun c ↦ mottSmithDensity Ma x c γ) := by
  have hρ_star : 0 < rankineHugoniotDensity Ma γ := by
    rw [rankineHugoniotDensity_apply]; exact div_pos (by nlinarith) (by nlinarith)
  have hθ_star : 0 < rankineHugoniotTemperature Ma γ := by
    rw [rankineHugoniotTemperature_apply]
    exact div_pos (by nlinarith [sq_nonneg (Ma - 1)]) (mul_pos (by linarith) hρ_star)
  have hexp := Real.exp_pos x
  have hw1 : 0 < 1 / (1 + Real.exp x) := div_pos zero_lt_one (by linarith)
  have hw2 : 0 ≤ (1 - 1 / (1 + Real.exp x)) * rankineHugoniotDensity Ma γ :=
    mul_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))) hρ_star.le
  exact isDistributionDensity_bimodalMaxwellian zero_lt_one hθ_star hw1.le hw2
    (add_pos_of_pos_of_nonneg hw1 hw2)
/-- At $\mathrm{Ma} = 1$ ($\gamma > 1$), `mottSmithDensity` equals `maxwellianDensity 1 √γ 1`. -/
theorem mottSmithDensity_sonic {γ : ℝ} (hγ : 1 < γ) (x c : ℝ) :
    mottSmithDensity 1 x c γ = maxwellianDensity 1 (Real.sqrt γ) 1 c := by
  have hden : γ + 1 ≠ 0 := by linarith
  have hρ : rankineHugoniotDensity 1 γ = 1 := by
    rw [rankineHugoniotDensity_apply]; field_simp [hden]; ring
  have hv : rankineHugoniotVelocity 1 γ = 1 := by rw [rankineHugoniotVelocity_apply, hρ, div_one]
  have hθ : rankineHugoniotTemperature 1 γ = 1 := by
    rw [rankineHugoniotTemperature_apply, hρ]; field_simp [hden]; ring
  rw [mottSmithDensity_apply, hρ, hv, hθ, mul_one, one_mul, bimodalMaxwellian_apply,
    maxwellianDensity_eq_rho_mul_unit (ρ := 1 / (1 + Real.exp x)) zero_lt_one,
    maxwellianDensity_eq_rho_mul_unit (ρ := 1 - 1 / (1 + Real.exp x)) zero_lt_one]; ring
/-- Piecewise electron-hole velocity distribution separating $v^2 > 2\phi$ and $v^2 \le 2\phi$. -/
noncomputable def electronHoleDensity (v φ v₀ β : ℝ) : ℝ :=
  if 2 * φ < v ^ 2 then 1 / Real.sqrt (2 * Real.pi) *
    Real.exp (-(1 / 2) * (Real.sign v * Real.sqrt (v ^ 2 - 2 * φ) - v₀) ^ 2)
  else 1 / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2) * (β * (v ^ 2 - 2 * φ) + v₀ ^ 2))
/-- Definitional unfolding of `electronHoleDensity`. -/
theorem electronHoleDensity_def (v φ v₀ β : ℝ) : electronHoleDensity v φ v₀ β =
    if 2 * φ < v ^ 2 then 1 / Real.sqrt (2 * Real.pi) *
      Real.exp (-(1 / 2) * (Real.sign v * Real.sqrt (v ^ 2 - 2 * φ) - v₀) ^ 2)
    else 1 / Real.sqrt (2 * Real.pi) *
      Real.exp (-(1 / 2) * (β * (v ^ 2 - 2 * φ) + v₀ ^ 2)) := by rfl
/-- Evaluation formula for `electronHoleDensity`. -/
@[simp, grind =] theorem electronHoleDensity_apply (v φ v₀ β : ℝ) : electronHoleDensity v φ v₀ β =
    if 2 * φ < v ^ 2 then 1 / Real.sqrt (2 * Real.pi) *
      Real.exp (-(1 / 2) * (Real.sign v * Real.sqrt (v ^ 2 - 2 * φ) - v₀) ^ 2)
    else 1 / Real.sqrt (2 * Real.pi) *
      Real.exp (-(1 / 2) * (β * (v ^ 2 - 2 * φ) + v₀ ^ 2)) := by rfl
/-- At zero potential $\phi = 0$, `electronHoleDensity` reduces to `maxwellianDensity 1 v₀ 1`. -/
theorem electronHoleDensity_zero_potential (v v₀ β : ℝ) :
    electronHoleDensity v 0 v₀ β = maxwellianDensity 1 v₀ 1 v := by
  rw [electronHoleDensity_apply, maxwellianDensity_apply]; split_ifs with hv
  · have hv_ne : v ≠ 0 := fun h0 ↦ by subst h0; norm_num at hv
    have hsign_sqrt : Real.sign v * Real.sqrt (v ^ 2 - 2 * 0) = v := by
      rw [mul_zero, sub_zero, Real.sqrt_sq_eq_abs]; rcases lt_or_gt_of_ne hv_ne with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    rw [hsign_sqrt, mul_one]; congr 2; ring
  · obtain rfl : v = 0 := by nlinarith [sq_nonneg v]
    rw [mul_one]; congr 2; ring
/-- At $\phi = 0$, every moment of `electronHoleDensity` matches `maxwellianDensity 1 v₀ 1`. -/
theorem distributionMoment_electronHoleDensity_zero_potential (v₀ β : ℝ) (k : ℕ) :
    distributionMoment (fun c ↦ electronHoleDensity c 0 v₀ β) k =
      distributionMoment (maxwellianDensity 1 v₀ 1) k := by
  congr 1; ext c; exact electronHoleDensity_zero_potential c v₀ β
/-- For $\phi \ge 0$, `electronHoleDensity` is a valid kinetic distribution density. -/
theorem isDistributionDensity_electronHoleDensity {φ : ℝ} (hφ : 0 ≤ φ) (v₀ β : ℝ) :
    IsDistributionDensity (fun c ↦ electronHoleDensity c φ v₀ β) := by
  have hsign_meas : Measurable Real.sign := by
    rw [show Real.sign = fun c : ℝ ↦ if c < 0 then (-1 : ℝ) else if 0 < c then 1 else 0 by
      ext c; rcases lt_trichotomy c 0 with h | rfl | h
      · simp [Real.sign_of_neg h, h]
      · simp
      · simp [Real.sign_of_pos h, h, not_lt_of_gt h]]
    exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const
        measurable_const)
  have hf_meas : Measurable (fun c ↦ electronHoleDensity c φ v₀ β) :=
    Measurable.ite (isOpen_lt continuous_const (continuous_pow 2)).measurableSet
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul (((hsign_meas.mul
        (Real.continuous_sqrt.measurable.comp ((measurable_id.pow_const 2).sub
          measurable_const))).sub measurable_const).pow_const 2))))
      (measurable_const.mul (Real.measurable_exp.comp (measurable_const.mul
        ((measurable_const.mul ((measurable_id.pow_const 2).sub measurable_const)).add
          measurable_const))))
  have hf_pos : ∀ c : ℝ, 0 < electronHoleDensity c φ v₀ β := fun c ↦ by
    rw [electronHoleDensity_apply]
    split_ifs <;> exact mul_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr (by positivity)))
      (Real.exp_pos _)
  let B := |β| * φ + (φ + v₀ ^ 2) / 2; let C₀ := Real.sqrt 2 * Real.exp B
  have hsqrt_eq : C₀ * (1 / Real.sqrt (2 * Real.pi * 2)) =
      1 / Real.sqrt (2 * Real.pi) * Real.exp B := by
    dsimp only [C₀]; rw [show 2 * Real.pi * 2 = (2 * Real.pi) * 2 by ring,
      Real.sqrt_mul (by positivity)]
    have hs2 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hsp := (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne'; field_simp [hs2, hsp]
  have hg_le : ∀ c : ℝ,
      electronHoleDensity c φ v₀ β ≤ C₀ * maxwellianDensity 1 0 2 c := fun c ↦ by
    have hexp_le : (if 2 * φ < c ^ 2 then
          -(1 / 2) * (Real.sign c * Real.sqrt (c ^ 2 - 2 * φ) - v₀) ^ 2
        else -(1 / 2) * (β * (c ^ 2 - 2 * φ) + v₀ ^ 2)) ≤ B + (-c ^ 2 / (2 * 2)) := by
      split_ifs with hc
      · have hc_ne : c ≠ 0 := fun h0 ↦ by subst h0; linarith
        have hsign_sq : Real.sign c ^ 2 = 1 := by
          rcases lt_or_gt_of_ne hc_ne with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
        have ha_sq : (Real.sign c * Real.sqrt (c ^ 2 - 2 * φ)) ^ 2 = c ^ 2 - 2 * φ := by
          rw [mul_pow, hsign_sq, one_mul, Real.sq_sqrt (by linarith)]
        have hβφ : 0 ≤ |β| * φ := mul_nonneg (abs_nonneg β) hφ; dsimp only [B]
        nlinarith [sq_nonneg (Real.sign c * Real.sqrt (c ^ 2 - 2 * φ) - 2 * v₀), ha_sq]
      · have h1 := mul_le_mul_of_nonneg_right (le_abs_self β) (by linarith : 0 ≤ 2 * φ - c ^ 2)
        have h2 := mul_nonneg (abs_nonneg β) (sq_nonneg c)
        have h3 : |β| * (2 * φ - c ^ 2) = 2 * (|β| * φ) - |β| * c ^ 2 := by ring
        dsimp only [B]; linarith [sq_nonneg v₀]
    rw [electronHoleDensity_apply, maxwellianDensity_apply, sub_zero,
      show (if 2 * φ < c ^ 2 then 1 / Real.sqrt (2 * Real.pi) *
            Real.exp (-(1 / 2) * (Real.sign c * Real.sqrt (c ^ 2 - 2 * φ) - v₀) ^ 2)
          else 1 / Real.sqrt (2 * Real.pi) *
            Real.exp (-(1 / 2) * (β * (c ^ 2 - 2 * φ) + v₀ ^ 2))) =
        1 / Real.sqrt (2 * Real.pi) * Real.exp (if 2 * φ < c ^ 2 then
            -(1 / 2) * (Real.sign c * Real.sqrt (c ^ 2 - 2 * φ) - v₀) ^ 2
          else -(1 / 2) * (β * (c ^ 2 - 2 * φ) + v₀ ^ 2)) by split_ifs <;> rfl]
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)).trans_eq ?_
    rw [Real.exp_add, ← mul_assoc, ← hsqrt_eq]; ring
  have hd := isDistributionDensity_maxwellianDensity (v := 0) zero_lt_one zero_lt_two
  have hint_pow : ∀ k : ℕ, Integrable (fun c ↦ c ^ k * electronHoleDensity c φ v₀ β) := fun k ↦
    ((hd.integrable_pow_mul k).norm.const_mul C₀).mono'
      ((measurable_id.pow_const k).mul hf_meas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun c ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hf_pos c),
          abs_of_nonneg (hd.nonneg c), ← mul_left_comm]
        exact mul_le_mul_of_nonneg_left (hg_le c) (abs_nonneg (c ^ k)))
  rw [isDistributionDensity_iff]; refine ⟨hf_meas, fun c ↦ (hf_pos c).le, ?_, hint_pow⟩
  rw [integral_pos_iff_support_of_nonneg (fun c ↦ (hf_pos c).le) (by simpa using hint_pow 0),
    (eq_univ_iff_forall.mpr fun c ↦ (hf_pos c).ne' : Function.support _ = univ)]
  have hstd := isDistributionDensity_stdGaussian
  exact ((integral_pos_iff_support_of_nonneg hstd.nonneg hstd.integrable).mp
    hstd.integral_pos).trans_le (measure_mono (subset_univ _))
/-- Moment vector $u_k = \sum_{r=0}^{m-1} w_r x_r^k$ of a discrete $m$-Dirac mixture. -/
def diracMixtureMoments {m : ℕ} (w x : Fin m → ℝ) (M : ℕ) : Fin (M + 1) → ℝ :=
  fun k ↦ ∑ r : Fin m, w r * (x r) ^ (k : ℕ)
/-- Definitional unfolding of `diracMixtureMoments`. -/
theorem diracMixtureMoments_def {m : ℕ} (w x : Fin m → ℝ) (M : ℕ) :
    diracMixtureMoments w x M = fun k : Fin (M + 1) ↦ ∑ r : Fin m, w r * (x r) ^ (k : ℕ) := by rfl
/-- Coordinate evaluation of `diracMixtureMoments`. -/
@[simp, grind =] theorem diracMixtureMoments_apply {m : ℕ} (w x : Fin m → ℝ) (M : ℕ)
    (k : Fin (M + 1)) : diracMixtureMoments w x M k = ∑ r : Fin m, w r * (x r) ^ (k : ℕ) := by rfl
private lemma diracMixture_mulVec_apply {m M d : ℕ} (w x : Fin m → ℝ) (hd : 2 * d ≤ M + 2)
    (v : Fin d → ℝ) (i : Fin d) : (gramianSubmatrix (diracMixtureMoments w x M) d hd *ᵥ v) i =
      ∑ r : Fin m, w r * (x r) ^ (i : ℕ) * (∑ j : Fin d, C (v j) * X ^ (j : ℕ)).eval (x r) := by
  simp only [Matrix.mulVec, dotProduct, gramianSubmatrix_apply, diracMixtureMoments_apply,
    eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  trans ∑ j : Fin d, ∑ r : Fin m, w r * (x r) ^ (i : ℕ) * (v j * (x r) ^ (j : ℕ))
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ ↦ by rw [pow_add]; ring
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun r _ ↦ (Finset.mul_sum _ _ _).symm
private lemma diracMixture_quadForm {m M d : ℕ} (w x : Fin m → ℝ) (hd : 2 * d ≤ M + 2)
    (v : Fin d → ℝ) :
    dotProduct (star v) (gramianSubmatrix (diracMixtureMoments w x M) d hd *ᵥ v) =
      ∑ r : Fin m, w r * (∑ i : Fin d, C (v i) * X ^ (i : ℕ)).eval (x r) ^ 2 := by
  let P : ℝ[X] := ∑ i : Fin d, C (v i) * X ^ (i : ℕ)
  simp only [dotProduct, Pi.star_apply, star_trivial, diracMixture_mulVec_apply]
  trans ∑ i : Fin d, ∑ r : Fin m, w r * P.eval (x r) * (v i * (x r) ^ (i : ℕ))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [P]; ring
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.mul_sum]; simp [P, eval_finsetSum, sq, mul_assoc]
/-- For $d \le m$, injective $x$, and $w_r > 0$, the $d \times d$ Dirac Gramian is `PosDef`. -/
theorem posDef_gramianSubmatrix_diracMixtureMoments {m M d : ℕ} {w x : Fin m → ℝ}
    (hx : Function.Injective x) (hw : ∀ r : Fin m, 0 < w r) (hd : 2 * d ≤ M + 2) (hdm : d ≤ m) :
    (gramianSubmatrix (diracMixtureMoments w x M) d hd).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_gramianSubmatrix (diracMixtureMoments w x M) d hd) fun v hv ↦ ?_
  rw [diracMixture_quadForm]; let P : ℝ[X] := ∑ i : Fin d, C (v i) * X ^ (i : ℕ)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv; have hP_ne : P ≠ 0 := fun h0 ↦ hi₀ <| by
    have hc : P.coeff (i₀ : ℕ) = v i₀ := by
      simp only [P, finsetSum_coeff]; rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by
        simp [coeff_X_pow, show (i₀ : ℕ) ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)])
        (by simp)]; simp
    rw [h0, coeff_zero] at hc; exact hc.symm
  have hP_deg : P.natDegree < d := (natDegree_lt_iff_degree_lt hP_ne).mpr (degree_sum_fin_lt d v)
  have hex_r : ∃ r : Fin m, P.eval (x r) ≠ 0 := by by_contra! hall; (
    have hsub : (Finset.image x Finset.univ).val ≤ P.roots :=
      Finset.val_le_iff_val_subset.mpr fun z hz ↦ by
        rcases Finset.mem_image.mp (Finset.mem_def.mpr hz) with ⟨r, _, rfl⟩
        exact (mem_roots hP_ne).mpr (hall r)
    have hc1 : (Finset.image x Finset.univ).card = m := by
      rw [Finset.card_image_of_injective _ hx, Finset.card_fin]
    have hc2 : (Finset.image x Finset.univ).card ≤ P.natDegree :=
      (Multiset.card_le_card hsub).trans (card_roots' P); omega)
  obtain ⟨r₀, hr₀⟩ := hex_r; exact Finset.sum_pos' (fun r _ ↦ mul_nonneg (hw r).le (sq_nonneg _))
    ⟨r₀, Finset.mem_univ r₀, mul_pos (hw r₀) (sq_pos_of_ne_zero hr₀)⟩
/-- When $m < d$, the $d \times d$ Gramian submatrix of any $m$-Dirac mixture is singular. -/
theorem det_gramianSubmatrix_diracMixtureMoments_eq_zero {m M d : ℕ} (w x : Fin m → ℝ)
    (hd : 2 * d ≤ M + 2) (hmd : m < d) :
    (gramianSubmatrix (diracMixtureMoments w x M) d hd).det = 0 := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]; let Q : ℝ[X] := ∏ r : Fin m, (X - C (x r))
  have hQ_monic : Q.Monic := monic_prod_of_monic _ _ fun r _ ↦ monic_X_sub_C (x r)
  have hQ_deg : Q.natDegree = m := by
    rw [natDegree_prod _ _ fun r _ ↦ (monic_X_sub_C (x r)).ne_zero]; simp
  let v : Fin d → ℝ := fun i ↦ Q.coeff (i : ℕ); have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have hm1 : v ⟨m, hmd⟩ = 1 := by dsimp only [v]; rw [← hQ_deg, coeff_natDegree]; exact hQ_monic
    rw [h0] at hm1; exact hm1.symm
  have hQ_eq : (∑ j : Fin d, C (v j) * X ^ (j : ℕ)) = Q := by ext k; rw [finsetSum_coeff]; (
    by_cases hk : k < d
    · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hj ↦ by
        simp [coeff_X_pow, show k ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)])
        (by simp)]; simp [v]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < k)]
      exact Finset.sum_eq_zero fun j _ ↦ by simp [coeff_X_pow, show k ≠ (j : ℕ) by omega])
  refine ⟨v, hv_ne, ?_⟩; ext i; rw [Pi.zero_apply, diracMixture_mulVec_apply, hQ_eq]
  exact Finset.sum_eq_zero fun r _ ↦ by rw [show Q.eval (x r) = 0 by
    simp only [Q, eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp), mul_zero]
/-- For `StrictMono x` and $w_r > 0$, the $d \times d$ Dirac Gramian is singular iff $m < d$. -/
theorem det_gramianSubmatrix_diracMixtureMoments_eq_zero_iff {m M d : ℕ} {w x : Fin m → ℝ}
    (hx : StrictMono x) (hw : ∀ r : Fin m, 0 < w r) (hd : 2 * d ≤ M + 2) :
    (gramianSubmatrix (diracMixtureMoments w x M) d hd).det = 0 ↔ m < d :=
  ⟨fun hdet ↦ by by_contra! hle; exact
    (posDef_gramianSubmatrix_diracMixtureMoments hx.injective hw hd hle).det_pos.ne' hdet,
    det_gramianSubmatrix_diracMixtureMoments_eq_zero w x hd⟩
/-- For `StrictMono x` and $w_r > 0$, $G_n$ of `diracMixtureMoments` is `PosDef` when $n < m$. -/
theorem posDef_gramianMatrix_diracMixtureMoments {m M n : ℕ} {w x : Fin m → ℝ}
    (hx : StrictMono x) (hw : ∀ r : Fin m, 0 < w r) (hn : 2 * n ≤ M) (hnm : n < m) :
    (gramianMatrix (diracMixtureMoments w x M) n hn).PosDef := by
  rw [gramianMatrix_def]; exact posDef_gramianSubmatrix_diracMixtureMoments hx.injective hw
    (by omega) (by omega)
/-- When $m \le n$, `gramianMatrix` $G_n$ ($2n \le M$) of any $m$-Dirac mixture is singular. -/
theorem det_gramianMatrix_diracMixtureMoments_eq_zero {m M n : ℕ} (w x : Fin m → ℝ)
    (hn : 2 * n ≤ M) (hmn : m ≤ n) :
    (gramianMatrix (diracMixtureMoments w x M) n hn).det = 0 := by
  rw [gramianMatrix_def]; exact det_gramianSubmatrix_diracMixtureMoments_eq_zero w x (by omega)
    (by omega)
/-- For `StrictMono x` and $w_r > 0$, `gramianMatrix` $G_n$ is singular iff $m \le n$. -/
theorem det_gramianMatrix_diracMixtureMoments_eq_zero_iff {m M n : ℕ} {w x : Fin m → ℝ}
    (hx : StrictMono x) (hw : ∀ r : Fin m, 0 < w r) (hn : 2 * n ≤ M) :
    (gramianMatrix (diracMixtureMoments w x M) n hn).det = 0 ↔ m ≤ n := by
  rw [gramianMatrix_def, det_gramianSubmatrix_diracMixtureMoments_eq_zero_iff hx hw (by omega)]
  omega
/-- Even-order closure ($M = 2n$) threshold: $G_{n-1}$ is singular iff $2m + 2 \le 2n$. -/
theorem det_evenClosureGramian_diracMixtureMoments_eq_zero_iff {m n : ℕ} {w x : Fin m → ℝ}
    (hx : StrictMono x) (hw : ∀ r : Fin m, 0 < w r) :
    (gramianSubmatrix (diracMixtureMoments w x (2 * n)) n (by omega)).det = 0 ↔
      2 * m + 2 ≤ 2 * n := by
  rw [det_gramianSubmatrix_diracMixtureMoments_eq_zero_iff hx hw (by omega)]; omega
/-- Simple odd closure ($M = 2n - 1$) threshold: $G_{n-1}$ singular iff $2m + 1 \le 2n - 1$. -/
theorem det_oddClosureGramian_diracMixtureMoments_eq_zero_iff {m n : ℕ} (hn : 1 ≤ n)
    {w x : Fin m → ℝ} (hx : StrictMono x) (hw : ∀ r : Fin m, 0 < w r) :
    (gramianSubmatrix (diracMixtureMoments w x (2 * n - 1)) n (by omega)).det = 0 ↔
      2 * m + 1 ≤ 2 * n - 1 := by
  rw [det_gramianSubmatrix_diracMixtureMoments_eq_zero_iff hx hw (by omega)]; omega
/-- Extended odd closure ($M = 2n - 1$) threshold: $G_{n-2}$ singular iff $2m + 3 \le 2n - 1$. -/
theorem det_extendedOddClosureGramian_diracMixtureMoments_eq_zero_iff {m n : ℕ} (hn : 1 ≤ n)
    {w x : Fin m → ℝ} (hx : StrictMono x) (hw : ∀ r : Fin m, 0 < w r) :
    (gramianSubmatrix (diracMixtureMoments w x (2 * n - 1)) (n - 1) (by omega)).det = 0 ↔
      2 * m + 3 ≤ 2 * n - 1 := by
  rw [det_gramianSubmatrix_diracMixtureMoments_eq_zero_iff hx hw (by omega)]; omega

end Papers.arxiv_2407_05894
