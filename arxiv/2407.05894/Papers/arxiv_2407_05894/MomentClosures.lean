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

public import Papers.arxiv_2407_05894.StructurePreserving
public import PaperLib.LinearAlgebra.Matrix.CompanionRegular
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Structure-Preserving Moment Closures

This module formalizes Section 3 (`\label{sec:structurepresmomclosure}`) and the standard
Maxwellian equilibrium moment formulas of Section 6.3 (`PaperGramianClosure.tex`, lines 214–386
and 895–902) of Eda Yilmaz, Georgii Oblapenko, and Manuel Torrilhon, *On Nonlinear Closures for
Moment Equations Based on Orthogonal Polynomials* (`arXiv:2407.05894`), under standard Lean
axioms:

1. **Moment flux, companion Jacobian, characteristic polynomial, and hyperbolicity**: hierarchical
   moment flux $F(U) = (u_1, \dots, u_M, \mathcal{C}(U))$, partial derivatives
   $\partial_j \mathcal{C}$, Kostant companion flux Jacobian $DF(U)$, closure characteristic
   polynomial $\mathcal{P}_{M+1}(z; U) = z^{M+1} - \sum_{j=0}^M \partial_j \mathcal{C}(U)\,z^j$,
   strict and weak hyperbolicity on $\mathcal{R}$, and Vandermonde diagonalization of $DF(U)$.
2. **Gauge transformations and differential characterization of gauge invariance**: rescaled
   densities $g(\widetilde{c}) = \rho^{-1} \theta^{1/2} f(\theta^{1/2}\widetilde{c} - v)$,
   transformed moments $\widetilde{u}_k$, group composition and inversion, preservation of
   $\mathcal{R}$, closed moment functionals on $\mathbb{R}[X]$, and the equivalence between gauge
   invariance and vanishing of the closed moment integrals of $\mathcal{P}_{M+1}$,
   $\mathcal{P}_{M+1}'$, and $c\,\mathcal{P}_{M+1}'$.
3. **Maxwellian equilibrium and structure preservation**: Maxwellian velocity distributions
   $f^{(\mathrm{eq})}$, bridge to `ProbabilityTheory.gaussianPDFReal`, gauge generation from the
   standard Maxwellian $(1, 0, 1)$, closed-form odd and even standard Maxwellian moments,
   reduction of Gaussian equilibrium preservation to $(1, 0, 1)$ under gauge invariance, and
   `IsStructurePreserving`.

## Main declarations

* `Papers.arxiv_2407_05894.momentFlux`, `Papers.arxiv_2407_05894.closurePartial`,
  `Papers.arxiv_2407_05894.fluxJacobian`, `Papers.arxiv_2407_05894.closureCharPoly`,
  `Papers.arxiv_2407_05894.fderiv_momentFlux_eq_fluxJacobian`,
  `Papers.arxiv_2407_05894.charpoly_fluxJacobian_eq_closureCharPoly`,
  `Papers.arxiv_2407_05894.HasDistinctRealRoots`,
  `Papers.arxiv_2407_05894.IsStrictlyHyperbolic`,
  `Papers.arxiv_2407_05894.IsWeaklyHyperbolic`,
  `Papers.arxiv_2407_05894.fluxJacobian_mul_vandermonde_transpose_eq`,
  `Papers.arxiv_2407_05894.exists_invertible_diagonalization_fluxJacobian`.
* `Papers.arxiv_2407_05894.gaugeTransformDensity`,
  `Papers.arxiv_2407_05894.gaugeTransformMoments`,
  `Papers.arxiv_2407_05894.gaugeTransformMoments_comp`,
  `Papers.arxiv_2407_05894.IsGaugeInvariantClosure`,
  `Papers.arxiv_2407_05894.closedMomentFunctional`,
  `Papers.arxiv_2407_05894.isGaugeInvariantClosure_iff_charPoly_conditions`,
  `Papers.arxiv_2407_05894.isGaugeInvariantClosure_iff_sum_conditions`.
* `Papers.arxiv_2407_05894.maxwellianDensity`, `Papers.arxiv_2407_05894.maxwellianMoments`,
  `Papers.arxiv_2407_05894.distributionMoment_stdMaxwellian_even`,
  `Papers.arxiv_2407_05894.distributionMoment_stdMaxwellian_odd`,
  `Papers.arxiv_2407_05894.IsEquilibriumPreservingFor`,
  `Papers.arxiv_2407_05894.IsGaussianEquilibriumPreserving`,
  `Papers.arxiv_2407_05894.IsCenteredGaussianEquilibriumPreserving`,
  `Papers.arxiv_2407_05894.isGaussianEquilibriumPreserving_of_gaugeInvariant_of_std`,
  `Papers.arxiv_2407_05894.IsStructurePreserving`.

## Source correspondence

* Section 3.1 (`\label{eq:characteristic-polynomial}`, lines 220–264): `momentFlux`,
  `closurePartial`, `fluxJacobian`, `fderiv_momentFlux_eq_fluxJacobian`, `closureCharPoly`,
  `charpoly_fluxJacobian_eq_closureCharPoly`, `HasDistinctRealRoots`, `IsStrictlyHyperbolic`,
  `IsWeaklyHyperbolic`, `fluxJacobian_mul_vandermonde_transpose_eq`,
  `isUnit_vandermonde_transpose_of_strictMono`, `exists_invertible_diagonalization_fluxJacobian`.
* Section 3.2 (`\label{eq:gaugeTransform}`, `\label{eq:gaugeTransformMoments}`,
  `\label{def:gauge-invariance}`, `\label{thm:gauge-invariance}`,
  `\label{eq:invarianceConditions}`, lines 265–363): `gaugeTransformDensity`,
  `gaugeTransformMoments`, `isDistributionDensity_gaugeTransformDensity`,
  `distributionMoment_gaugeTransformDensity`, `gaugeTransformMoments_id`,
  `gaugeTransformMoments_comp`, `gaugeTransformMoments_mem_realizableMoments`,
  `IsGaugeInvariantClosure`, `isGaugeInvariantClosure_iff_apply_eq`, `closedMomentFunctional`,
  `isGaugeInvariantClosure_iff_charPoly_conditions`, `isGaugeInvariantClosure_iff_sum_conditions`.
* Section 3.3 (`\label{eq:maxwellian}`, `\label{eq:equilibriumPreserv}`, lines 364–386) and
  Section 6.3 (lines 895–902): `maxwellianDensity`, `maxwellianDensity_eq_mul_gaussianPDFReal`,
  `isDistributionDensity_maxwellianDensity`, `maxwellianMoments`,
  `gaugeTransformDensity_stdMaxwellian`, `maxwellianMoments_eq_gaugeTransformMoments_std`,
  `distributionMoment_stdMaxwellian_odd`, `distributionMoment_stdMaxwellian_even`,
  `IsEquilibriumPreservingFor`, `IsGaussianEquilibriumPreserving`,
  `IsCenteredGaussianEquilibriumPreserving`,
  `isGaussianEquilibriumPreserving_of_gaugeInvariant_of_std`, `IsStructurePreserving`.

## Formalization notes

* For the standard Maxwellian $(\rho, v, \theta) = (1, 0, 1)$,
  `distributionMoment_stdMaxwellian_even` proves
  $u_{2m}^{(\mathrm{eq})} = \frac{2^m}{\sqrt{\pi}} \Gamma(m + \tfrac{1}{2})$, while
  `distributionMoment_stdMaxwellian_two_ne_omitted_two_pow` notes the factor $2^m$ relative to
  the variance-$\frac{1}{2}$ display in Section 6.3 (see `README.md`).
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Set Filter
open scoped Matrix Topology NNReal ENNReal

namespace Papers.arxiv_2407_05894

/-! ### Part 1: Moment Flux, Companion Jacobian, Characteristic Polynomial, and Hyperbolicity -/

section Hyperbolicity

/-- Hierarchical moment flux $F(u) = (u_1, \dots, u_M, \mathcal{C}(u)) \in \mathbb{R}^{M+1}$. -/
def momentFlux {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) : Fin (M + 1) → ℝ :=
  Fin.lastCases (C u) (fun i₀ : Fin M ↦ u i₀.succ)

/-- Definitional unfolding of `momentFlux`. -/
theorem momentFlux_def {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    momentFlux C u = Fin.lastCases (C u) (fun i₀ : Fin M ↦ u i₀.succ) := by rfl

/-- On the first $M$ components, `momentFlux` shifts the moment index upward by one. -/
@[simp, grind =]
theorem momentFlux_castSucc {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ)
    (i : Fin M) : momentFlux C u i.castSucc = u i.succ := by simp [momentFlux]

/-- On the final component $M$, `momentFlux` evaluates the moment closure $\mathcal{C}(u)$. -/
@[simp, grind =]
theorem momentFlux_last {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    momentFlux C u (Fin.last M) = C u := by simp [momentFlux]

/-- Partial derivative $\partial_j \mathcal{C}(u)$ with respect to moment coordinate $u_j$. -/
noncomputable def closurePartial {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) : ℝ := fderiv ℝ C u (Pi.single j 1)

/-- Definitional unfolding of `closurePartial`. -/
theorem closurePartial_def {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ)
    (j : Fin (M + 1)) : closurePartial C u j = fderiv ℝ C u (Pi.single j 1) := by rfl

/-- Coordinate expansion of a Fréchet derivative of $\mathcal{C}$ in terms of `closurePartial`. -/
theorem hasFDerivAt_apply_eq_sum_closurePartial {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    {L : (Fin (M + 1) → ℝ) →L[ℝ] ℝ} {u : Fin (M + 1) → ℝ} (hC : HasFDerivAt C L u)
    (v : Fin (M + 1) → ℝ) : L v = ∑ j : Fin (M + 1), v j * closurePartial C u j := by
  have hv : v = ∑ j : Fin (M + 1), v j • Pi.single j (1 : ℝ) := by ext i; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [L.map_smul, smul_eq_mul, closurePartial_def, hC.fderiv]

/-- Coordinate expansion of `fderiv ℝ C u v` when $\mathcal{C}$ is differentiable at $u$. -/
theorem fderiv_apply_eq_sum_closurePartial {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    {u : Fin (M + 1) → ℝ} (hC : DifferentiableAt ℝ C u) (v : Fin (M + 1) → ℝ) :
    fderiv ℝ C u v = ∑ j : Fin (M + 1), v j * closurePartial C u j :=
  hasFDerivAt_apply_eq_sum_closurePartial hC.hasFDerivAt v

/-- Companion Jacobian matrix $DF(u) \in \mathbb{R}^{(M+1)\times(M+1)}$ of `momentFlux C`. -/
noncomputable def fluxJacobian {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ :=
  Matrix.kostantCompanion (fun j : Fin (M + 1) ↦ -closurePartial C u (Fin.rev j))

/-- Definitional unfolding of `fluxJacobian` as a `Matrix.kostantCompanion`. -/
theorem fluxJacobian_def {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    fluxJacobian C u =
      Matrix.kostantCompanion (fun j : Fin (M + 1) ↦ -closurePartial C u (Fin.rev j)) := by rfl

/-- Superdiagonal entries of `fluxJacobian` equal $1$. -/
@[simp, grind =] theorem fluxJacobian_castSucc_succ {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) (i : Fin M) : fluxJacobian C u i.castSucc i.succ = 1 := by
  simp [fluxJacobian]

/-- Bottom-row entries of `fluxJacobian` equal the partial derivatives `closurePartial C u j`. -/
@[simp, grind =] theorem fluxJacobian_last {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    fluxJacobian C u (Fin.last M) j = closurePartial C u j := by simp [fluxJacobian]

/-- Above the bottom row, every off-superdiagonal entry of `fluxJacobian` vanishes. -/
@[simp] theorem fluxJacobian_of_lt_ne {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ)
    {i j : Fin (M + 1)} (hi : (i : ℕ) < M) (hij : (i : ℕ) + 1 ≠ (j : ℕ)) :
    fluxJacobian C u i j = 0 :=
  Matrix.kostantCompanion_apply_of_val_succ_lt _ (by omega) hij

/-- The Fréchet derivative of `momentFlux C` acts via `fluxJacobian C u`. -/
theorem fderiv_momentFlux_eq_fluxJacobian {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    {u : Fin (M + 1) → ℝ} (hC : DifferentiableAt ℝ C u) (v : Fin (M + 1) → ℝ) :
    fderiv ℝ (momentFlux C) u v = fluxJacobian C u *ᵥ v := by
  let L : (Fin (M + 1) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.lastCases (fderiv ℝ C u)
      (fun i₀ : Fin M ↦ ContinuousLinearMap.proj i₀.succ))
  have hF : HasFDerivAt (momentFlux C) L u := by
    rw [hasFDerivAt_pi]; refine fun i ↦ Fin.lastCases ?_ (fun i₀ ↦ ?_) i
    · have heq : (fun w ↦ momentFlux C w (Fin.last M)) = C := funext fun w ↦ momentFlux_last C w
      simpa [L, heq] using hC.hasFDerivAt
    · have heq : (fun w ↦ momentFlux C w i₀.castSucc) = fun w ↦ w i₀.succ :=
        funext fun w ↦ momentFlux_castSucc C w i₀
      simpa [L, heq] using hasFDerivAt_apply i₀.succ u
  rw [hF.fderiv]; ext i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · simp only [L, ContinuousLinearMap.pi_apply, Fin.lastCases_last,
      fderiv_apply_eq_sum_closurePartial hC v, Matrix.mulVec, dotProduct, fluxJacobian_last]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm (v j) _
  · simp only [L, ContinuousLinearMap.pi_apply, Fin.lastCases_castSucc,
      ContinuousLinearMap.proj_apply, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single i₀.succ]
    · simp [fluxJacobian_castSucc_succ]
    · intro j _ hj
      have hne : (i₀.castSucc : ℕ) + 1 ≠ (j : ℕ) := fun h ↦
        hj (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using h.symm))
      rw [fluxJacobian_of_lt_ne C u i₀.isLt hne, zero_mul]
    · simp

/-- **Characteristic polynomial** $\mathcal{P}_{M+1}(z; u) = z^{M+1} -
\sum_{j=0}^M \partial_j \mathcal{C}(u)\,z^j$ of a moment closure $\mathcal{C}$ at $u$. -/
noncomputable def closureCharPoly {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) : ℝ[X] :=
  Polynomial.X ^ (M + 1) -
    ∑ j : Fin (M + 1), Polynomial.C (closurePartial C u j) * Polynomial.X ^ (j : ℕ)

/-- Definitional unfolding of `closureCharPoly`. -/
theorem closureCharPoly_def {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    closureCharPoly C u = Polynomial.X ^ (M + 1) -
      ∑ j : Fin (M + 1), Polynomial.C (closurePartial C u j) * Polynomial.X ^ (j : ℕ) := by rfl

/-- The matrix characteristic polynomial of `fluxJacobian C u` equals `closureCharPoly C u`. -/
theorem charpoly_fluxJacobian_eq_closureCharPoly {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) : (fluxJacobian C u).charpoly = closureCharPoly C u := by
  rw [fluxJacobian_def, Matrix.charpoly_kostantCompanion, closureCharPoly_def, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by simp [Fin.rev_rev])

/-- The characteristic polynomial `closureCharPoly C u` is monic. -/
theorem monic_closureCharPoly {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    (closureCharPoly C u).Monic :=
  charpoly_fluxJacobian_eq_closureCharPoly C u ▸ Matrix.charpoly_monic _

/-- The degree of `closureCharPoly C u` is $M + 1$. -/
@[simp, grind =] theorem natDegree_closureCharPoly {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) : (closureCharPoly C u).natDegree = M + 1 := by
  rw [← charpoly_fluxJacobian_eq_closureCharPoly, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin]

/-- For $k < M + 1$, coefficient $k$ of `closureCharPoly C u` is $-\partial_k \mathcal{C}(u)$. -/
@[simp, grind =] theorem coeff_closureCharPoly_lt {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) {k : ℕ} (hk : k < M + 1) :
    (closureCharPoly C u).coeff k = -closurePartial C u ⟨k, hk⟩ := by
  rw [closureCharPoly_def, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.ne_of_lt hk), zero_sub, Polynomial.finsetSum_coeff]
  congr 1; rw [Finset.sum_eq_single ⟨k, hk⟩]
  · simp
  · intro j _ hj; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      show k ≠ (j : ℕ) from fun h ↦ hj (Fin.ext h.symm)]
  · simp

/-- Predicate asserting that $p \in \mathbb{R}[X]$ admits $n$ strictly increasing real roots. -/
def HasDistinctRealRoots (n : ℕ) (p : ℝ[X]) : Prop :=
  ∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i : Fin n, p.IsRoot (r i)

/-- Definitional unfolding of `HasDistinctRealRoots`. -/
theorem hasDistinctRealRoots_def (n : ℕ) (p : ℝ[X]) :
    HasDistinctRealRoots n p = (∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i : Fin n, p.IsRoot (r i)) := by
  rfl

/-- Logical characterization of `HasDistinctRealRoots`. -/
@[simp, grind =] theorem hasDistinctRealRoots_iff {n : ℕ} {p : ℝ[X]} :
    HasDistinctRealRoots n p ↔ ∃ r : Fin n → ℝ, StrictMono r ∧ ∀ i : Fin n, p.IsRoot (r i) := by
  rfl

/-- Every monic degree-$n$ polynomial with $n$ strictly increasing roots factors completely. -/
theorem eq_prod_X_sub_C_of_monic_of_strictMono_roots {n : ℕ} {p : ℝ[X]} (hmon : p.Monic)
    (hdeg : p.natDegree = n) {r : Fin n → ℝ} (hr_mono : StrictMono r)
    (hr_root : ∀ i : Fin n, p.IsRoot (r i)) :
    p = ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i)) := by
  let q : ℝ[X] := ∏ i : Fin n, (Polynomial.X - Polynomial.C (r i))
  have hq_mon : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (r i)
  have hq_deg : q.natDegree = n := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C (r i)]; simp
  by_contra hne
  have hd : p - q ≠ 0 := sub_ne_zero.mpr hne
  have hcoeff_ge : ∀ k : ℕ, n ≤ k → (p - q).coeff k = 0 := fun k hk ↦ by
    rw [Polynomial.coeff_sub]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · have hp_top : p.coeff p.natDegree = 1 := hmon.leadingCoeff
      have hq_top : q.coeff q.natDegree = 1 := hq_mon.leadingCoeff
      rw [hdeg] at hp_top; rw [hq_deg] at hq_top; rw [hp_top, hq_top, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hq_deg ▸ hgt), sub_self]
  have hdeg_lt : (p - q).natDegree < n := by
    by_contra hnot_lt
    exact Polynomial.leadingCoeff_ne_zero.mpr hd (hcoeff_ge _ (Nat.le_of_not_lt hnot_lt))
  let S : Finset ℝ := Finset.univ.image r
  have hS_card : S.card = n := by
    rw [Finset.card_image_of_injective _ hr_mono.injective, Finset.card_fin]
  have hS_sub : S ⊆ (p - q).roots.toFinset := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hd, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hr_root i, Polynomial.eval_prod,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp), sub_zero]
  exact Nat.lt_irrefl _ (hdeg_lt.trans_le (hS_card.symm.trans_le
    ((Finset.card_le_card hS_sub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (p - q))))))

/-- **Strict hyperbolicity**: a smooth moment closure whose characteristic polynomial has $M + 1$
distinct real roots for all $u \in \mathcal{R}$. -/
def IsStrictlyHyperbolic (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  IsMomentClosure M C ∧
    ∀ u ∈ realizableMoments M, HasDistinctRealRoots (M + 1) (closureCharPoly C u)

/-- Definitional unfolding of `IsStrictlyHyperbolic`. -/
theorem isStrictlyHyperbolic_def (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) :
    IsStrictlyHyperbolic M C = (IsMomentClosure M C ∧
      ∀ u ∈ realizableMoments M, HasDistinctRealRoots (M + 1) (closureCharPoly C u)) := by rfl

/-- Logical characterization of `IsStrictlyHyperbolic`. -/
@[simp, grind =] theorem isStrictlyHyperbolic_iff {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ} :
    IsStrictlyHyperbolic M C ↔ IsMomentClosure M C ∧
      ∀ u ∈ realizableMoments M, HasDistinctRealRoots (M + 1) (closureCharPoly C u) := by rfl

/-- A strictly hyperbolic closure is a smooth moment closure on $\mathcal{R}$. -/
theorem IsStrictlyHyperbolic.isMomentClosure {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsStrictlyHyperbolic M C) : IsMomentClosure M C := hC.1

/-- **Weak hyperbolicity**: a smooth moment closure whose characteristic polynomial splits into
real linear factors on $\mathcal{R}$. -/
def IsWeaklyHyperbolic (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  IsMomentClosure M C ∧ ∀ u ∈ realizableMoments M, ∃ r : Fin (M + 1) → ℝ,
    closureCharPoly C u = ∏ i : Fin (M + 1), (Polynomial.X - Polynomial.C (r i))

/-- Definitional unfolding of `IsWeaklyHyperbolic`. -/
theorem isWeaklyHyperbolic_def (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) :
    IsWeaklyHyperbolic M C = (IsMomentClosure M C ∧ ∀ u ∈ realizableMoments M,
      ∃ r : Fin (M + 1) → ℝ,
        closureCharPoly C u = ∏ i : Fin (M + 1), (Polynomial.X - Polynomial.C (r i))) := by rfl

/-- Logical characterization of `IsWeaklyHyperbolic`. -/
@[simp, grind =] theorem isWeaklyHyperbolic_iff {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ} :
    IsWeaklyHyperbolic M C ↔ IsMomentClosure M C ∧ ∀ u ∈ realizableMoments M,
      ∃ r : Fin (M + 1) → ℝ,
        closureCharPoly C u = ∏ i : Fin (M + 1), (Polynomial.X - Polynomial.C (r i)) := by rfl

/-- A weakly hyperbolic closure is a smooth moment closure on $\mathcal{R}$. -/
theorem IsWeaklyHyperbolic.isMomentClosure {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsWeaklyHyperbolic M C) : IsMomentClosure M C := hC.1

/-- Every strictly hyperbolic moment closure is weakly hyperbolic. -/
theorem IsStrictlyHyperbolic.isWeaklyHyperbolic {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsStrictlyHyperbolic M C) : IsWeaklyHyperbolic M C :=
  ⟨hC.1, fun u hu ↦ let ⟨r, hm, hr⟩ := hC.2 u hu
    ⟨r, eq_prod_X_sub_C_of_monic_of_strictMono_roots (monic_closureCharPoly C u)
      (natDegree_closureCharPoly C u) hm hr⟩⟩

/-- Right-eigenvector relation for `fluxJacobian C u` on `(Matrix.vandermonde r)ᵀ`. -/
theorem fluxJacobian_mul_vandermonde_transpose_eq {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    {u r : Fin (M + 1) → ℝ} (hr : ∀ i : Fin (M + 1), (closureCharPoly C u).IsRoot (r i)) :
    fluxJacobian C u * (Matrix.vandermonde r)ᵀ =
      (Matrix.vandermonde r)ᵀ * Matrix.diagonal r := by
  ext i k; rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply, ← pow_succ]
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i
  · rw [Matrix.mul_apply, Fin.val_last]
    have hroot : (closureCharPoly C u).eval (r k) = 0 := hr k
    simp only [closureCharPoly_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero] at hroot
    simpa [fluxJacobian_last, Matrix.transpose_apply, Matrix.vandermonde_apply] using hroot.symm
  · rw [Matrix.mul_apply, Finset.sum_eq_single i₀.succ]
    · simp [fluxJacobian_castSucc_succ]
    · intro j _ hj
      have hne : (i₀.castSucc : ℕ) + 1 ≠ (j : ℕ) := fun h ↦
        hj (Fin.ext (by simpa [Fin.val_succ, Fin.val_castSucc] using h.symm))
      rw [fluxJacobian_of_lt_ne C u i₀.isLt hne, zero_mul]
    · simp

/-- For strictly increasing nodes $r$, `(Matrix.vandermonde r)ᵀ` is invertible. -/
theorem isUnit_vandermonde_transpose_of_strictMono {n : ℕ} {r : Fin n → ℝ} (hr : StrictMono r) :
    IsUnit (Matrix.vandermonde r)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hr.injective

/-- Pointwise Vandermonde diagonalizability of `fluxJacobian C u` under distinct real roots. -/
theorem exists_invertible_diagonalization_of_hasDistinctRealRoots {M : ℕ}
    {C : (Fin (M + 1) → ℝ) → ℝ} {u : Fin (M + 1) → ℝ}
    (hroots : HasDistinctRealRoots (M + 1) (closureCharPoly C u)) :
    ∃ P : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ, IsUnit P ∧
      ∃ r : Fin (M + 1) → ℝ, StrictMono r ∧ P⁻¹ * fluxJacobian C u * P = Matrix.diagonal r := by
  rcases hroots with ⟨r, hr_mono, hr_root⟩
  let P : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ := (Matrix.vandermonde r)ᵀ
  have hP : IsUnit P := isUnit_vandermonde_transpose_of_strictMono hr_mono
  refine ⟨P, hP, r, hr_mono, ?_⟩
  rw [Matrix.mul_assoc, fluxJacobian_mul_vandermonde_transpose_eq hr_root, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul P ((Matrix.isUnit_iff_isUnit_det P).mp hP), Matrix.one_mul]

/-- Strict hyperbolicity implies real diagonalizability of `fluxJacobian C u` on $\mathcal{R}$. -/
theorem exists_invertible_diagonalization_fluxJacobian {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsStrictlyHyperbolic M C) {u : Fin (M + 1) → ℝ} (hu : u ∈ realizableMoments M) :
    ∃ P : Matrix (Fin (M + 1)) (Fin (M + 1)) ℝ, IsUnit P ∧
      ∃ r : Fin (M + 1) → ℝ, StrictMono r ∧ P⁻¹ * fluxJacobian C u * P = Matrix.diagonal r :=
  exists_invertible_diagonalization_of_hasDistinctRealRoots (hC.2 u hu)

end Hyperbolicity

/-! ### Part 2: Gauge Transformations and Differential Characterization of Gauge Invariance -/

section GaugeInvariance

/-- Gauge-transformed kinetic velocity distribution
$g(\widetilde{c}) = \rho^{-1} \theta^{1/2} f(\theta^{1/2}\widetilde{c} - v)$. -/
noncomputable def gaugeTransformDensity (ρ v θ : ℝ) (f : ℝ → ℝ) (c : ℝ) : ℝ :=
  ρ⁻¹ * Real.sqrt θ * f (Real.sqrt θ * c - v)

/-- Definitional unfolding of `gaugeTransformDensity`. -/
theorem gaugeTransformDensity_def (ρ v θ : ℝ) (f : ℝ → ℝ) :
    gaugeTransformDensity ρ v θ f = fun c ↦ ρ⁻¹ * Real.sqrt θ * f (Real.sqrt θ * c - v) := by rfl

/-- Pointwise evaluation of `gaugeTransformDensity`. -/
@[simp, grind =]
theorem gaugeTransformDensity_apply (ρ v θ : ℝ) (f : ℝ → ℝ) (c : ℝ) :
    gaugeTransformDensity ρ v θ f c = ρ⁻¹ * Real.sqrt θ * f (Real.sqrt θ * c - v) := by rfl

/-- At $(1, 0, 1)$, `gaugeTransformDensity` is the identity on distributions. -/
@[simp]
theorem gaugeTransformDensity_id (f : ℝ → ℝ) : gaugeTransformDensity 1 0 1 f = f := by
  ext c; simp [gaugeTransformDensity]

/-- Lower-triangular gauge transformation on moment vectors $u \in \mathbb{R}^{N+1}$:
$\widetilde{u}_k = (\rho\,\theta^{k/2})^{-1} \sum_{j=0}^k \binom{k}{j} v^j u_{k-j}$. -/
noncomputable def gaugeTransformMoments {N : ℕ} (ρ v θ : ℝ) (u : Fin (N + 1) → ℝ)
    (k : Fin (N + 1)) : ℝ :=
  (ρ * Real.sqrt θ ^ (k : ℕ))⁻¹ * ∑ j : Fin ((k : ℕ) + 1),
    ((k : ℕ).choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * u ⟨(k : ℕ) - (j : ℕ), by omega⟩

/-- Definitional unfolding of `gaugeTransformMoments`. -/
theorem gaugeTransformMoments_def {N : ℕ} (ρ v θ : ℝ) (u : Fin (N + 1) → ℝ) :
    gaugeTransformMoments ρ v θ u = fun k : Fin (N + 1) ↦ (ρ * Real.sqrt θ ^ (k : ℕ))⁻¹ *
      ∑ j : Fin ((k : ℕ) + 1),
        ((k : ℕ).choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * u ⟨(k : ℕ) - (j : ℕ), by omega⟩ := by rfl

/-- Componentwise evaluation of `gaugeTransformMoments`. -/
@[simp, grind =]
theorem gaugeTransformMoments_apply {N : ℕ} (ρ v θ : ℝ) (u : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    gaugeTransformMoments ρ v θ u k = (ρ * Real.sqrt θ ^ (k : ℕ))⁻¹ *
      ∑ j : Fin ((k : ℕ) + 1),
        ((k : ℕ).choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * u ⟨(k : ℕ) - (j : ℕ), by omega⟩ := by rfl

/-- At zero shift velocity $v = 0$, `gaugeTransformMoments` scales $u_k$ diagonally. -/
theorem gaugeTransformMoments_zero_vel {N : ℕ} (ρ θ : ℝ) (u : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    gaugeTransformMoments ρ 0 θ u k = (ρ * Real.sqrt θ ^ (k : ℕ))⁻¹ * u k := by
  rw [gaugeTransformMoments_apply]; congr 1; rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj; simp [zero_pow (fun h : (j : ℕ) = 0 ↦ hj (Fin.ext h))]
  · simp

/-- At $(1, 0, 1)$, `gaugeTransformMoments` is the identity map. -/
@[simp]
theorem gaugeTransformMoments_id {N : ℕ} (u : Fin (N + 1) → ℝ) :
    gaugeTransformMoments 1 0 1 u = u := by ext k; rw [gaugeTransformMoments_zero_vel]; simp

private lemma integrable_and_moment_gaugeTransformDensity {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → ℝ} (hf : IsDistributionDensity f) (k : ℕ) :
    Integrable (fun c : ℝ ↦ c ^ k * gaugeTransformDensity ρ v θ f c) ∧
      distributionMoment (gaugeTransformDensity ρ v θ f) k = (ρ * Real.sqrt θ ^ k)⁻¹ *
        ∑ j : Fin (k + 1),
          (k.choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * distributionMoment f (k - (j : ℕ)) := by
  let s : ℝ := Real.sqrt θ
  have hs : 0 < s := Real.sqrt_pos.mpr hθ
  have hpoly_int : Integrable (fun y : ℝ ↦ ((v + y) / s) ^ k * f y) := by
    have hexp : (fun y : ℝ ↦ ((v + y) / s) ^ k * f y) = fun y ↦ ∑ j ∈ Finset.range (k + 1),
        ((s ^ k)⁻¹ * (k.choose j : ℝ) * v ^ j) * (y ^ (k - j) * f y) := by
      ext y; rw [div_pow, div_eq_mul_inv, add_pow, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hexp]
    exact integrable_finsetSum _ fun j _ ↦ (hf.integrable_pow_mul (k - j)).const_mul _
  have hsame : (fun c : ℝ ↦ c ^ k * gaugeTransformDensity ρ v θ f c) =
      fun c ↦ (ρ⁻¹ * s) * (((v + (s * c - v)) / s) ^ k * f (s * c - v)) := by
    ext c; have hc : (v + (s * c - v)) / s = c := by field_simp [hs.ne']; ring
    simp only [gaugeTransformDensity_apply, s, hc]; ring
  refine ⟨by rw [hsame]; exact ((hpoly_int.comp_sub_right v).comp_mul_left' hs.ne').const_mul _,
    ?_⟩
  rw [distributionMoment_def, hsame, integral_const_mul]
  have hmul := Measure.integral_comp_mul_left
    (fun w : ℝ ↦ ((v + (w - v)) / s) ^ k * f (w - v)) s
  rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs)] at hmul
  rw [hmul, integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ ((v + y) / s) ^ k * f y) v]
  have hscale : ρ⁻¹ * s * (s⁻¹ * ∫ y : ℝ, ((v + y) / s) ^ k * f y) =
      ρ⁻¹ * ∫ y : ℝ, ((v + y) / s) ^ k * f y := by field_simp [hs.ne']
  have hexp : (fun y : ℝ ↦ ((v + y) / s) ^ k * f y) = fun y ↦ (s ^ k)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * v ^ j) * (y ^ (k - j) * f y) := by
    ext y; rw [div_pow, div_eq_mul_inv, add_pow, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hscale, hexp, integral_const_mul,
    integral_finsetSum _ fun j _ ↦ (hf.integrable_pow_mul (k - j)).const_mul _,
    ← Fin.sum_univ_eq_sum_range, ← mul_assoc]
  congr 1
  · dsimp only [s]; rw [mul_inv]
  · exact Finset.sum_congr rfl fun j _ ↦ by
      rw [integral_const_mul, ← distributionMoment_def, mul_assoc]

/-- For $\rho > 0$ and $\theta > 0$, `gaugeTransformDensity ρ v θ f` is a distribution density. -/
theorem isDistributionDensity_gaugeTransformDensity {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → ℝ} (hf : IsDistributionDensity f) :
    IsDistributionDensity (gaugeTransformDensity ρ v θ f) := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  rw [isDistributionDensity_iff]
  refine ⟨measurable_const.mul
      (hf.measurable.comp ((measurable_const.mul measurable_id).sub measurable_const)),
    fun c ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr hρ.le) hs.le) (hf.nonneg _), ?_,
    fun k ↦ (integrable_and_moment_gaugeTransformDensity (v := v) hρ hθ hf k).1⟩
  have h0 := (integrable_and_moment_gaugeTransformDensity (v := v) hρ hθ hf 0).2
  rw [Fin.sum_univ_one] at h0
  simp only [distributionMoment_zero, pow_zero, mul_one, Fin.val_zero, Nat.choose_self,
    Nat.cast_one, one_mul, Nat.sub_zero] at h0
  rw [h0]; exact mul_pos (inv_pos.mpr hρ) hf.integral_pos

/-- Exact formula for the $k$-th velocity moment of `gaugeTransformDensity ρ v θ f`. -/
theorem distributionMoment_gaugeTransformDensity {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {f : ℝ → ℝ} (hf : IsDistributionDensity f) (k : ℕ) :
    distributionMoment (gaugeTransformDensity ρ v θ f) k = (ρ * Real.sqrt θ ^ k)⁻¹ *
      ∑ j : Fin (k + 1),
        (k.choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * distributionMoment f (k - (j : ℕ)) :=
  (integrable_and_moment_gaugeTransformDensity (v := v) hρ hθ hf k).2

/-- On `Fin (N + 1)`, moments of `gaugeTransformDensity` equal `gaugeTransformMoments`. -/
theorem distributionMoment_gaugeTransformDensity_eq_gaugeTransformMoments {N : ℕ} {ρ v θ : ℝ}
    (hρ : 0 < ρ) (hθ : 0 < θ) {f : ℝ → ℝ} (hf : IsDistributionDensity f) (k : Fin (N + 1)) :
    distributionMoment (gaugeTransformDensity ρ v θ f) k =
      gaugeTransformMoments ρ v θ (fun i : Fin (N + 1) ↦ distributionMoment f i) k := by
  rw [distributionMoment_gaugeTransformDensity hρ hθ hf k, gaugeTransformMoments_apply]

private noncomputable def gaugeSeq (ρ v θ : ℝ) (w : ℕ → ℝ) (k : ℕ) : ℝ :=
  (ρ * Real.sqrt θ ^ k)⁻¹ * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * v ^ j * w (k - j)

private lemma gaugeSeq_eq_momentFunctional (ρ v θ : ℝ) (w : ℕ → ℝ) (k : ℕ) :
    gaugeSeq ρ v θ w k = (ρ * Real.sqrt θ ^ k)⁻¹ *
      formalMomentFunctional w ((Polynomial.C v + Polynomial.X) ^ k) := by
  rw [gaugeSeq]; congr 1
  have hexp : (Polynomial.C v + Polynomial.X : ℝ[X]) ^ k =
      ∑ j ∈ Finset.range (k + 1), Polynomial.monomial (k - j) ((k.choose j : ℝ) * v ^ j) := by
    rw [add_pow]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.C_eq_natCast, ← Polynomial.C_pow, mul_right_comm, ← Polynomial.C_mul,
      mul_comm (v ^ j), Polynomial.C_mul_X_pow_eq_monomial]
  rw [hexp, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (formalMomentFunctional_monomial w _ _).symm

private lemma momentFunctional_gaugeSeq_eq (ρ₁ v₁ θ₁ : ℝ) (w : ℕ → ℝ) :
    formalMomentFunctional (gaugeSeq ρ₁ v₁ θ₁ w) =
      ρ₁⁻¹ • ((formalMomentFunctional w).comp
        (Polynomial.aeval
          (Polynomial.C (Real.sqrt θ₁)⁻¹ * (Polynomial.C v₁ + Polynomial.X))).toLinearMap) := by
  apply linearMap_ext_X_pow; intro m
  simp only [formalMomentFunctional_X_pow, LinearMap.smul_apply, LinearMap.comp_apply,
    AlgHom.toLinearMap_apply, map_pow, Polynomial.aeval_X, smul_eq_mul,
    gaugeSeq_eq_momentFunctional]
  rw [mul_pow, ← Polynomial.C_pow, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul,
    inv_pow, mul_inv]; ring

/-- Group composition law for `gaugeTransformMoments`: applying $(\rho_1, v_1, \theta_1)$
(with $\theta_1 > 0$) followed by $(\rho_2, v_2, \theta_2)$ equals applying
$(\rho_1 \rho_2, v_1 + \sqrt{\theta_1}\,v_2, \theta_1 \theta_2)$. -/
theorem gaugeTransformMoments_comp {N : ℕ} {ρ₁ v₁ θ₁ ρ₂ v₂ θ₂ : ℝ} (hθ₁ : 0 < θ₁)
    (u : Fin (N + 1) → ℝ) :
    gaugeTransformMoments ρ₂ v₂ θ₂ (gaugeTransformMoments ρ₁ v₁ θ₁ u) =
      gaugeTransformMoments (ρ₁ * ρ₂) (v₁ + Real.sqrt θ₁ * v₂) (θ₁ * θ₂) u := by
  let w : ℕ → ℝ := fun m ↦ if hm : m < N + 1 then u ⟨m, hm⟩ else 0
  have hw_eq : ∀ (ρ v θ : ℝ) (v_vec : Fin (N + 1) → ℝ) (w_seq : ℕ → ℝ),
      (∀ m : Fin (N + 1), w_seq m = v_vec m) →
      ∀ k : Fin (N + 1), gaugeTransformMoments ρ v θ v_vec k = gaugeSeq ρ v θ w_seq k := by
    intro ρ v θ v_vec w_seq hmatch k
    rw [gaugeTransformMoments_apply, gaugeSeq]; congr 1
    have hfin : (∑ j : Fin ((k : ℕ) + 1),
        ((k : ℕ).choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * v_vec ⟨(k : ℕ) - (j : ℕ), by omega⟩) =
        ∑ j : Fin ((k : ℕ) + 1),
          ((k : ℕ).choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * w_seq ((k : ℕ) - (j : ℕ)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [← hmatch ⟨(k : ℕ) - (j : ℕ), by omega⟩]
    rw [hfin]
    exact Fin.sum_univ_eq_sum_range
      (fun j ↦ ((k : ℕ).choose j : ℝ) * v ^ j * w_seq ((k : ℕ) - j)) ((k : ℕ) + 1)
  have h1 : ∀ m : Fin (N + 1), w m = u m := fun m ↦ dite_eq_left m.isLt
  have h2 : ∀ m : Fin (N + 1), gaugeSeq ρ₁ v₁ θ₁ w m = gaugeTransformMoments ρ₁ v₁ θ₁ u m :=
    fun m ↦ (hw_eq ρ₁ v₁ θ₁ u w h1 m).symm
  ext k
  rw [hw_eq ρ₂ v₂ θ₂ _ _ h2 k, hw_eq (ρ₁ * ρ₂) (v₁ + Real.sqrt θ₁ * v₂) (θ₁ * θ₂) u w h1 k,
    gaugeSeq_eq_momentFunctional, momentFunctional_gaugeSeq_eq ρ₁ v₁ θ₁ w]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul]
  have hs₁ : Real.sqrt θ₁ ≠ 0 := (Real.sqrt_pos.mpr hθ₁).ne'
  have haeval : (Polynomial.aeval
      (Polynomial.C (Real.sqrt θ₁)⁻¹ * (Polynomial.C v₁ + Polynomial.X)))
        ((Polynomial.C v₂ + Polynomial.X) ^ (k : ℕ)) =
      Polynomial.C ((Real.sqrt θ₁)⁻¹ ^ (k : ℕ)) *
        (Polynomial.C (v₁ + Real.sqrt θ₁ * v₂) + Polynomial.X) ^ (k : ℕ) := by
    rw [map_pow, map_add, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.algebraMap_eq]
    have hv₂ : Polynomial.C v₂ =
        Polynomial.C (Real.sqrt θ₁)⁻¹ * Polynomial.C (Real.sqrt θ₁ * v₂) := by
      rw [← Polynomial.C_mul, inv_mul_cancel_left₀ hs₁]
    have hlin : Polynomial.C v₂ +
        Polynomial.C (Real.sqrt θ₁)⁻¹ * (Polynomial.C v₁ + Polynomial.X) =
        Polynomial.C (Real.sqrt θ₁)⁻¹ *
          (Polynomial.C (v₁ + Real.sqrt θ₁ * v₂) + Polynomial.X) := by
      conv_lhs => rw [hv₂]
      rw [← mul_add, ← add_assoc, ← Polynomial.C_add, add_comm (Real.sqrt θ₁ * v₂) v₁]
    rw [hlin, mul_pow, ← Polynomial.C_pow]
  rw [haeval, ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul,
    gaugeSeq_eq_momentFunctional, Real.sqrt_mul hθ₁.le θ₂, mul_pow, inv_pow]
  simp only [mul_inv]; ring

/-- Left inverse law for `gaugeTransformMoments` when $\rho > 0$ and $\theta > 0$. -/
@[simp]
theorem gaugeTransformMoments_inv_comp {N : ℕ} {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (u : Fin (N + 1) → ℝ) :
    gaugeTransformMoments ρ⁻¹ (-v / Real.sqrt θ) θ⁻¹ (gaugeTransformMoments ρ v θ u) = u := by
  have hs : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  rw [gaugeTransformMoments_comp hθ u, mul_inv_cancel₀ hρ.ne',
    show v + Real.sqrt θ * (-v / Real.sqrt θ) = 0 by field_simp [hs]; ring,
    mul_inv_cancel₀ hθ.ne', gaugeTransformMoments_id]

/-- Right inverse law for `gaugeTransformMoments` when $\rho > 0$ and $\theta > 0$. -/
@[simp]
theorem gaugeTransformMoments_comp_inv {N : ℕ} {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    (u : Fin (N + 1) → ℝ) :
    gaugeTransformMoments ρ v θ (gaugeTransformMoments ρ⁻¹ (-v / Real.sqrt θ) θ⁻¹ u) = u := by
  have hs : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
  rw [gaugeTransformMoments_comp (inv_pos.mpr hθ) u, inv_mul_cancel₀ hρ.ne',
    show -v / Real.sqrt θ + Real.sqrt θ⁻¹ * v = 0 by rw [Real.sqrt_inv]; field_simp [hs]; ring,
    inv_mul_cancel₀ hθ.ne', gaugeTransformMoments_id]

/-- Lower-triangularity: restricting `gaugeTransformMoments` on `Fin.snoc u w` to `Fin.init`
depends only on $u$. -/
@[simp]
theorem gaugeTransformMoments_init_snoc {M : ℕ} (ρ v θ : ℝ) (u : Fin (M + 1) → ℝ) (w : ℝ) :
    Fin.init (gaugeTransformMoments ρ v θ (Fin.snoc u w)) = gaugeTransformMoments ρ v θ u := by
  ext k; simp only [Fin.init, gaugeTransformMoments_apply, Fin.val_castSucc]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hlt : (k : ℕ) - (j : ℕ) < M + 1 := by omega
  have hidx : (⟨(k : ℕ) - (j : ℕ), by omega⟩ : Fin (M + 2)) =
      (⟨(k : ℕ) - (j : ℕ), hlt⟩ : Fin (M + 1)).castSucc := Fin.ext rfl
  rw [hidx, Fin.snoc_castSucc]

/-- Decomposition of the $(M+1)$-st entry of `gaugeTransformMoments ρ v θ (Fin.snoc u w)`. -/
theorem gaugeTransformMoments_snoc_last {M : ℕ} (ρ v θ : ℝ) (u : Fin (M + 1) → ℝ) (w : ℝ) :
    gaugeTransformMoments ρ v θ (Fin.snoc u w) (Fin.last (M + 1)) =
      (ρ * Real.sqrt θ ^ (M + 1))⁻¹ * (w + ∑ j : Fin (M + 1),
        ((M + 1).choose ((j : ℕ) + 1) : ℝ) * v ^ ((j : ℕ) + 1) *
          u ⟨M - (j : ℕ), by omega⟩) := by
  rw [gaugeTransformMoments_apply]; simp only [Fin.val_last]; congr 1
  rw [Fin.sum_univ_succ]; congr 1
  · have hlast : (⟨M + 1 - ((0 : Fin (M + 2)) : ℕ), by omega⟩ : Fin (M + 2)) =
        Fin.last (M + 1) := Fin.ext (by simp)
    rw [hlast, Fin.snoc_last]; simp
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hidx : (⟨M + 1 - (j.succ : ℕ), by omega⟩ : Fin (M + 2)) =
        (⟨M - (j : ℕ), by omega⟩ : Fin (M + 1)).castSucc := Fin.ext (by simp [Fin.val_succ])
    rw [hidx, Fin.snoc_castSucc, Fin.val_succ]

/-- The realizable moment cone $\mathcal{R}$ is invariant under `gaugeTransformMoments` for
$\rho > 0$ and $\theta > 0$. -/
theorem gaugeTransformMoments_mem_realizableMoments {M : ℕ} {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ)
    {u : Fin (M + 1) → ℝ} (hu : u ∈ realizableMoments M) :
    gaugeTransformMoments ρ v θ u ∈ realizableMoments M := by
  rw [mem_realizableMoments_iff] at hu ⊢; rcases hu with ⟨f, hf, hmom⟩
  refine ⟨gaugeTransformDensity ρ v θ f, isDistributionDensity_gaugeTransformDensity hρ hθ hf,
    fun k ↦ ?_⟩
  rw [distributionMoment_gaugeTransformDensity_eq_gaugeTransformMoments hρ hθ hf k]
  exact congrFun (congrArg _ (funext hmom)) k

/-- **Gauge-invariant moment closure**: a smooth closure $\mathcal{C}$ on $\mathcal{R}$ for which
$\widetilde{u}_{M+1} = \mathcal{C}(\widetilde{u})$ is equivalent to $u_{M+1} = \mathcal{C}(u)$
across all $\rho > 0$, $v \in \mathbb{R}$, and $\theta > 0$. -/
def IsGaugeInvariantClosure (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  IsMomentClosure M C ∧ ∀ u ∈ realizableMoments M, ∀ u_next : ℝ, ∀ ρ v θ : ℝ, 0 < ρ → 0 < θ →
    (gaugeTransformMoments ρ v θ (Fin.snoc u u_next) (Fin.last (M + 1)) =
      C (gaugeTransformMoments ρ v θ u) ↔ u_next = C u)

/-- Definitional unfolding of `IsGaugeInvariantClosure`. -/
theorem isGaugeInvariantClosure_def (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) :
    IsGaugeInvariantClosure M C = (IsMomentClosure M C ∧
      ∀ u ∈ realizableMoments M, ∀ u_next : ℝ, ∀ ρ v θ : ℝ, 0 < ρ → 0 < θ →
        (gaugeTransformMoments ρ v θ (Fin.snoc u u_next) (Fin.last (M + 1)) =
          C (gaugeTransformMoments ρ v θ u) ↔ u_next = C u)) := by rfl

/-- Logical characterization of `IsGaugeInvariantClosure`. -/
@[simp, grind =]
theorem isGaugeInvariantClosure_iff {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ} :
    IsGaugeInvariantClosure M C ↔ IsMomentClosure M C ∧
      ∀ u ∈ realizableMoments M, ∀ u_next : ℝ, ∀ ρ v θ : ℝ, 0 < ρ → 0 < θ →
        (gaugeTransformMoments ρ v θ (Fin.snoc u u_next) (Fin.last (M + 1)) =
          C (gaugeTransformMoments ρ v θ u) ↔ u_next = C u) := by rfl

/-- Every gauge-invariant closure is a smooth moment closure on $\mathcal{R}$. -/
theorem IsGaugeInvariantClosure.isMomentClosure {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsGaugeInvariantClosure M C) : IsMomentClosure M C := hC.1

/-- Equivariance characterization of `IsGaugeInvariantClosure` for smooth $\mathcal{C}$. -/
theorem isGaugeInvariantClosure_iff_apply_eq {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsMomentClosure M C) :
    IsGaugeInvariantClosure M C ↔ ∀ u ∈ realizableMoments M, ∀ ρ v θ : ℝ, 0 < ρ → 0 < θ →
      C (gaugeTransformMoments ρ v θ u) =
        gaugeTransformMoments ρ v θ (Fin.snoc u (C u)) (Fin.last (M + 1)) := by
  refine ⟨fun h u hu ρ v θ hρ hθ ↦ ((h.2 u hu (C u) ρ v θ hρ hθ).mpr rfl).symm, fun h ↦ ⟨hC, ?_⟩⟩
  intro u hu u_next ρ v θ hρ hθ
  rw [h u hu ρ v θ hρ hθ, gaugeTransformMoments_snoc_last, gaugeTransformMoments_snoc_last]
  have hfac : (ρ * Real.sqrt θ ^ (M + 1))⁻¹ ≠ 0 :=
    inv_ne_zero (mul_pos hρ (pow_pos (Real.sqrt_pos.mpr hθ) (M + 1))).ne'
  rw [mul_right_inj' hfac, add_left_inj]

/-- **Closed moment functional** on $\mathbb{R}[X]$ sending $X^k \mapsto u_k$ ($k \le M$),
$X^{M+1} \mapsto \mathcal{C}(u)$, and higher powers to $0$. -/
noncomputable def closedMomentFunctional {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  formalMomentFunctional
    (fun k ↦ if hk : k < M + 1 then u ⟨k, hk⟩ else if k = M + 1 then C u else 0)

/-- Definitional unfolding of `closedMomentFunctional`. -/
theorem closedMomentFunctional_def {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    closedMomentFunctional C u = formalMomentFunctional
      (fun k ↦ if hk : k < M + 1 then u ⟨k, hk⟩ else if k = M + 1 then C u else 0) := by rfl

/-- On monomials $X^k$ with $k < M + 1$, `closedMomentFunctional C u` evaluates to $u_k$. -/
@[simp, grind =] theorem closedMomentFunctional_X_pow_lt {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) {k : ℕ} (hk : k < M + 1) :
    closedMomentFunctional C u (Polynomial.X ^ k) = u ⟨k, hk⟩ := by
  rw [closedMomentFunctional_def, formalMomentFunctional_X_pow, dite_eq_left hk]

/-- On $X^{M+1}$, `closedMomentFunctional C u` evaluates to $\mathcal{C}(u)$. -/
@[simp, grind =] theorem closedMomentFunctional_X_pow_eq {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) : closedMomentFunctional C u (Polynomial.X ^ (M + 1)) = C u := by
  rw [closedMomentFunctional_def, formalMomentFunctional_X_pow]; simp

/-- Integral representation of `closedMomentFunctional C u p` for $\deg p \le M + 1$. -/
theorem closedMomentFunctional_eq_integral {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    {u : Fin (M + 1) → ℝ} {f : ℝ → ℝ} (hf : IsDistributionDensity f)
    (hu : ∀ k : Fin (M + 1), distributionMoment f k = u k)
    (hnext : distributionMoment f (M + 1) = C u) {p : ℝ[X]} (hp : p.natDegree ≤ M + 1) :
    closedMomentFunctional C u p = ∫ c : ℝ, p.eval c * f c := by
  rw [hf.integral_eval_mul p, closedMomentFunctional_def, formalMomentFunctional_apply]
  have hsub : p.support ⊆ Finset.range (p.natDegree + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp i hi))
  rw [Finset.sum_subset hsub (fun i _ hi ↦ by simp [Polynomial.notMem_support_iff.mp hi])]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ M + 1 := by have := Finset.mem_range.mp hi; omega
  rcases eq_or_lt_of_le hi_le with rfl | hlt
  · simp [hnext]
  · simp [hlt, hu ⟨i, hlt⟩]

private lemma closedMomentFunctional_closureCharPoly {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) : closedMomentFunctional C u (closureCharPoly C u) =
      C u - ∑ k : Fin (M + 1), u k * closurePartial C u k := by
  rw [closureCharPoly_def, map_sub, closedMomentFunctional_X_pow_eq, map_sum]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul,
    closedMomentFunctional_X_pow_lt C u k.isLt, mul_comm]

private lemma closedMomentFunctional_derivative_closureCharPoly {M : ℕ}
    (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    closedMomentFunctional C u (Polynomial.derivative (closureCharPoly C u)) =
      ((M : ℝ) + 1) * u (Fin.last M) -
        ∑ k : Fin M, (((k : ℕ) + 1 : ℝ)) * u k.castSucc * closurePartial C u k.succ := by
  rw [closureCharPoly_def, map_sub, map_sub, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
    ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul,
    closedMomentFunctional_X_pow_lt C u (Nat.lt_succ_self M), Nat.cast_add, Nat.cast_one]
  have hlast : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = Fin.last M := rfl
  rw [hlast]; congr 1; rw [Fin.sum_univ_succ, map_add, map_sum, map_add, map_sum]
  have h0 : closedMomentFunctional C u (Polynomial.derivative
      (Polynomial.C (closurePartial C u 0) * Polynomial.X ^ ((0 : Fin (M + 1)) : ℕ))) = 0 := by
    simp
  rw [h0, zero_add]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hlt : (k : ℕ) < M + 1 := by omega
  rw [Fin.val_succ, Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel,
    ← Polynomial.smul_eq_C_mul, LinearMap.map_smul, smul_eq_mul,
    closedMomentFunctional_X_pow_lt C u hlt, Nat.cast_add, Nat.cast_one]
  have hcast : (⟨(k : ℕ), hlt⟩ : Fin (M + 1)) = k.castSucc := Fin.ext rfl
  rw [hcast]; ring

private lemma closedMomentFunctional_X_mul_derivative_closureCharPoly {M : ℕ}
    (C : (Fin (M + 1) → ℝ) → ℝ) (u : Fin (M + 1) → ℝ) :
    closedMomentFunctional C u (Polynomial.X * Polynomial.derivative (closureCharPoly C u)) =
      ((M : ℝ) + 1) * C u - ∑ k : Fin (M + 1), (k : ℝ) * u k * closurePartial C u k := by
  have hXderiv : ∀ (a : ℝ) (n : ℕ),
      Polynomial.X * Polynomial.derivative (Polynomial.C a * Polynomial.X ^ n) =
        (a * (n : ℝ)) • Polynomial.X ^ n := fun a n ↦ by
    cases n with
    | zero => simp
    | succ m =>
      rw [Polynomial.derivative_C_mul_X_pow, Nat.add_sub_cancel, Polynomial.smul_eq_C_mul,
        mul_left_comm, ← pow_succ']
  rw [closureCharPoly_def, map_sub, mul_sub, map_sub]
  have hlead : Polynomial.X * Polynomial.derivative ((Polynomial.X : ℝ[X]) ^ (M + 1)) =
      ((M : ℝ) + 1) • Polynomial.X ^ (M + 1) := by simpa using hXderiv 1 (M + 1)
  rw [hlead, LinearMap.map_smul, smul_eq_mul, closedMomentFunctional_X_pow_eq]; congr 1
  rw [map_sum, Finset.mul_sum, map_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hXderiv (closurePartial C u k) (k : ℕ), LinearMap.map_smul, smul_eq_mul,
    closedMomentFunctional_X_pow_lt C u k.isLt]; ring

private lemma hasDerivAt_gaugeTransformMoments_rho {N : ℕ} {ρ v θ : ℝ} (hρ : 0 < ρ)
    (w : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    HasDerivAt (fun ρ' : ℝ ↦ gaugeTransformMoments ρ' v θ w k)
      (-ρ⁻¹ * gaugeTransformMoments ρ v θ w k) ρ := by
  have heq : (fun ρ' : ℝ ↦ gaugeTransformMoments ρ' v θ w k) = fun ρ' : ℝ ↦ ρ'⁻¹ *
      ((Real.sqrt θ ^ (k : ℕ))⁻¹ * ∑ j : Fin ((k : ℕ) + 1),
        ((k : ℕ).choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * w ⟨(k : ℕ) - (j : ℕ), by omega⟩) := by
    ext ρ'; rw [gaugeTransformMoments_apply, mul_inv, mul_assoc]
  rw [heq]; refine ((hasDerivAt_inv hρ.ne').mul_const _).congr_deriv ?_
  rw [gaugeTransformMoments_apply]; field_simp [hρ.ne']

private lemma hasDerivAt_gaugeTransformMoments_v_zero {N : ℕ} (ρ v θ : ℝ) (w : Fin (N + 1) → ℝ) :
    HasDerivAt (fun v' : ℝ ↦ gaugeTransformMoments ρ v' θ w 0) 0 v := by
  have heq : (fun v' : ℝ ↦ gaugeTransformMoments ρ v' θ w 0) = fun _ ↦ ρ⁻¹ * w 0 := by
    ext v'
    have hp : (ρ * Real.sqrt θ ^ ((0 : Fin (N + 1)) : ℕ))⁻¹ = ρ⁻¹ := by simp
    rw [gaugeTransformMoments_apply, hp]; congr 1
    rw [Finset.sum_eq_single 0
      (fun j _ hj ↦ absurd (Fin.ext (by have h := j.isLt; simp only [Fin.val_zero] at h ⊢; omega))
        hj)
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
    exact congrArg w (Fin.ext (by simp))
  rw [heq]; exact hasDerivAt_const v (ρ⁻¹ * w 0)

private lemma hasDerivAt_gaugeTransformMoments_v_succ {N : ℕ} (ρ v θ : ℝ)
    (w : Fin (N + 1) → ℝ) (m : Fin N) :
    HasDerivAt (fun v' : ℝ ↦ gaugeTransformMoments ρ v' θ w m.succ)
      ((((m : ℕ) + 1 : ℝ) * (Real.sqrt θ)⁻¹) * gaugeTransformMoments ρ v θ w m.castSucc) v := by
  have hsum : HasDerivAt
      (fun v' : ℝ ↦ ∑ j : Fin ((m.succ : ℕ) + 1),
        ((m.succ : ℕ).choose (j : ℕ) : ℝ) * v' ^ (j : ℕ) *
          w ⟨(m.succ : ℕ) - (j : ℕ), by omega⟩)
      ((((m : ℕ) + 1 : ℝ)) * ∑ l : Fin ((m : ℕ) + 1),
        ((m : ℕ).choose (l : ℕ) : ℝ) * v ^ (l : ℕ) * w ⟨(m : ℕ) - (l : ℕ), by omega⟩) v := by
    have hsplit : (fun v' : ℝ ↦ ∑ j : Fin ((m.succ : ℕ) + 1),
        ((m.succ : ℕ).choose (j : ℕ) : ℝ) * v' ^ (j : ℕ) *
          w ⟨(m.succ : ℕ) - (j : ℕ), by omega⟩) =
        fun v' : ℝ ↦ w m.succ + ∑ l : Fin ((m : ℕ) + 1),
          ((((m : ℕ) + 1).choose ((l : ℕ) + 1) : ℝ) *
            w ⟨(m : ℕ) - (l : ℕ), by omega⟩) * v' ^ ((l : ℕ) + 1) := by
      ext v'; simp only [Fin.val_succ]; rw [Fin.sum_univ_succ]; congr 1
      · have hm : (⟨(m : ℕ) + 1 - ((0 : Fin ((m : ℕ) + 2)) : ℕ), by omega⟩ : Fin (N + 1)) =
            m.succ := Fin.ext (by simp)
        rw [hm]; simp
      · refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hidx : (⟨(m : ℕ) + 1 - (l.succ : ℕ), by omega⟩ : Fin (N + 1)) =
            ⟨(m : ℕ) - (l : ℕ), by omega⟩ := Fin.ext (by simp [Fin.val_succ])
        rw [hidx, Fin.val_succ]; ring
    rw [hsplit]
    have hterms : HasDerivAt
        (fun v' : ℝ ↦ ∑ l : Fin ((m : ℕ) + 1),
          ((((m : ℕ) + 1).choose ((l : ℕ) + 1) : ℝ) *
            w ⟨(m : ℕ) - (l : ℕ), by omega⟩) * v' ^ ((l : ℕ) + 1))
        (∑ l : Fin ((m : ℕ) + 1),
          ((((m : ℕ) + 1).choose ((l : ℕ) + 1) : ℝ) * w ⟨(m : ℕ) - (l : ℕ), by omega⟩) *
            ((((l : ℕ) + 1 : ℕ) : ℝ) * v ^ (l : ℕ))) v :=
      HasDerivAt.fun_sum fun l _ ↦ by
        simpa using ((hasDerivAt_pow ((l : ℕ) + 1) v).const_mul
          ((((m : ℕ) + 1).choose ((l : ℕ) + 1) : ℝ) * w ⟨(m : ℕ) - (l : ℕ), by omega⟩))
    refine ((hasDerivAt_const v (w m.succ)).add hterms).congr_deriv ?_
    rw [zero_add, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hbinom : (((m : ℕ) + 1 : ℝ) * ((m : ℕ).choose (l : ℕ) : ℝ)) =
        (((m : ℕ) + 1).choose ((l : ℕ) + 1) : ℝ) * (((l : ℕ) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq (m : ℕ) (l : ℕ)
    calc (((m : ℕ) + 1).choose ((l : ℕ) + 1) : ℝ) * w ⟨(m : ℕ) - (l : ℕ), by omega⟩ *
          ((((l : ℕ) + 1 : ℕ) : ℝ) * v ^ (l : ℕ))
        = ((((m : ℕ) + 1).choose ((l : ℕ) + 1) : ℝ) * (((l : ℕ) + 1 : ℕ) : ℝ)) *
            v ^ (l : ℕ) * w ⟨(m : ℕ) - (l : ℕ), by omega⟩ := by ring
      _ = ((m : ℕ) + 1 : ℝ) *
            (((m : ℕ).choose (l : ℕ) : ℝ) * v ^ (l : ℕ) * w ⟨(m : ℕ) - (l : ℕ), by omega⟩) := by
          rw [← hbinom]; ring
  have hfun : (fun v' : ℝ ↦ gaugeTransformMoments ρ v' θ w m.succ) =
      fun v' : ℝ ↦ (ρ * Real.sqrt θ ^ (m.succ : ℕ))⁻¹ * ∑ j : Fin ((m.succ : ℕ) + 1),
        ((m.succ : ℕ).choose (j : ℕ) : ℝ) * v' ^ (j : ℕ) *
          w ⟨(m.succ : ℕ) - (j : ℕ), by omega⟩ :=
    funext fun v' ↦ gaugeTransformMoments_apply ρ v' θ w m.succ
  rw [hfun]
  refine (hsum.const_mul (ρ * Real.sqrt θ ^ (m.succ : ℕ))⁻¹).congr_deriv ?_
  rw [gaugeTransformMoments_apply]; simp only [Fin.val_succ, Fin.val_castSucc, pow_succ, mul_inv]
  ring

private lemma hasDerivAt_sqrt_pow {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    HasDerivAt (fun θ' : ℝ ↦ Real.sqrt θ' ^ k) ((k : ℝ) / (2 * θ) * Real.sqrt θ ^ k) θ := by
  cases k with
  | zero => simp [hasDerivAt_const]
  | succ m =>
    have hs : Real.sqrt θ ≠ 0 := (Real.sqrt_pos.mpr hθ).ne'
    refine ((Real.hasDerivAt_sqrt hθ.ne').fun_pow (m + 1)).congr_deriv ?_
    rw [show 2 * θ = 2 * Real.sqrt θ ^ 2 by rw [Real.sq_sqrt hθ.le]]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; field_simp [hs]

private lemma hasDerivAt_gaugeTransformMoments_theta {N : ℕ} {ρ v θ : ℝ} (hθ : 0 < θ)
    (w : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    HasDerivAt (fun θ' : ℝ ↦ gaugeTransformMoments ρ v θ' w k)
      (-(k : ℝ) / (2 * θ) * gaugeTransformMoments ρ v θ w k) θ := by
  have hs_pow : Real.sqrt θ ^ (k : ℕ) ≠ 0 := (pow_pos (Real.sqrt_pos.mpr hθ) (k : ℕ)).ne'
  have hinv : HasDerivAt (fun θ' : ℝ ↦ (Real.sqrt θ' ^ (k : ℕ))⁻¹)
      (-(k : ℝ) / (2 * θ) * (Real.sqrt θ ^ (k : ℕ))⁻¹) θ :=
    ((hasDerivAt_sqrt_pow hθ (k : ℕ)).inv hs_pow).congr_deriv (by field_simp [hθ.ne', hs_pow])
  have heq : (fun θ' : ℝ ↦ gaugeTransformMoments ρ v θ' w k) = fun θ' : ℝ ↦
      (Real.sqrt θ' ^ (k : ℕ))⁻¹ * (ρ⁻¹ * ∑ j : Fin ((k : ℕ) + 1),
        ((k : ℕ).choose (j : ℕ) : ℝ) * v ^ (j : ℕ) * w ⟨(k : ℕ) - (j : ℕ), by omega⟩) := by
    ext θ'; rw [gaugeTransformMoments_apply, mul_inv]; ring
  rw [heq]; refine (hinv.mul_const _).congr_deriv ?_
  rw [gaugeTransformMoments_apply, mul_inv]; ring

private lemma hasDerivAt_closure_comp {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsMomentClosure M C) (γ : ℝ → Fin (M + 1) → ℝ) (d : Fin (M + 1) → ℝ) (t₀ : ℝ)
    (hmem : γ t₀ ∈ realizableMoments M)
    (hγ : ∀ k : Fin (M + 1), HasDerivAt (fun t ↦ γ t k) (d k) t₀) :
    HasDerivAt (fun t ↦ C (γ t)) (∑ k : Fin (M + 1), d k * closurePartial C (γ t₀) k) t₀ := by
  have hpi : HasFDerivAt γ (ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (d k)) t₀ :=
    hasFDerivAt_pi.mpr fun k ↦ (hγ k).hasFDerivAt
  refine (((hC.differentiableAt hmem).hasFDerivAt.comp t₀ hpi).hasDerivAt).congr_deriv ?_
  have harg : (ContinuousLinearMap.pi fun k ↦
      ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (d k)) 1 = d := by ext k; simp
  rw [ContinuousLinearMap.comp_apply, harg,
    fderiv_apply_eq_sum_closurePartial (hC.differentiableAt hmem) d]

/-- **Differential sum characterization of gauge invariance**: a smooth moment closure
$\mathcal{C}$ is gauge-invariant if and only if the three partial-derivative moment identities
hold at every realizable moment vector $u \in \mathcal{R}$. -/
theorem isGaugeInvariantClosure_iff_sum_conditions {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsMomentClosure M C) :
    IsGaugeInvariantClosure M C ↔ ∀ u ∈ realizableMoments M,
      C u - ∑ k : Fin (M + 1), u k * closurePartial C u k = 0 ∧
      ((M : ℝ) + 1) * u (Fin.last M) -
        ∑ k : Fin M, (((k : ℕ) + 1 : ℝ)) * u k.castSucc * closurePartial C u k.succ = 0 ∧
      ((M : ℝ) + 1) * C u - ∑ k : Fin (M + 1), (k : ℝ) * u k * closurePartial C u k = 0 := by
  rw [isGaugeInvariantClosure_iff_apply_eq hC]
  refine ⟨fun hinv u hu ↦ ?_, fun hcond u hu ρ v θ hρ hθ ↦ ?_⟩
  · let w : Fin (M + 2) → ℝ := Fin.snoc u (C u)
    have hw_id : gaugeTransformMoments 1 0 1 w = w := gaugeTransformMoments_id w
    have hu_id : gaugeTransformMoments 1 0 1 u = u := gaugeTransformMoments_id u
    have hlast_w : w (Fin.last (M + 1)) = C u := by simp [w]
    have hw_cast : w (Fin.last M).castSucc = u (Fin.last M) := by simp [w]
    have hΦ_zero : ∀ {ρ' v' θ' : ℝ}, 0 < ρ' → 0 < θ' →
        gaugeTransformMoments ρ' v' θ' w (Fin.last (M + 1)) -
          C (gaugeTransformMoments ρ' v' θ' u) = 0 :=
      fun hρ' hθ' ↦ sub_eq_zero.mpr (hinv u hu _ _ _ hρ' hθ').symm
    have h1 : C u - ∑ k : Fin (M + 1), u k * closurePartial C u k = 0 := by
      have hd1 := hasDerivAt_gaugeTransformMoments_rho (v := 0) (θ := 1) zero_lt_one w
        (Fin.last (M + 1))
      have hd2 := hasDerivAt_closure_comp hC (fun ρ' ↦ gaugeTransformMoments ρ' 0 1 u)
        (fun k ↦ -1⁻¹ * gaugeTransformMoments 1 0 1 u k) 1 (by rwa [hu_id]) fun k ↦
        hasDerivAt_gaugeTransformMoments_rho (v := 0) (θ := 1) zero_lt_one u k
      have h0 : HasDerivAt (fun ρ' : ℝ ↦ gaugeTransformMoments ρ' 0 1 w (Fin.last (M + 1)) -
          C (gaugeTransformMoments ρ' 0 1 u)) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds zero_lt_one] with ρ' hρ' using hΦ_zero hρ' zero_lt_one
      have heq := (hd1.sub hd2).unique h0
      rw [hw_id, hu_id, hlast_w] at heq
      have hsum_neg : (∑ k : Fin (M + 1), (-1⁻¹ * u k) * closurePartial C u k) =
          -(∑ k : Fin (M + 1), u k * closurePartial C u k) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_neg] at heq; linarith
    have h2 : ((M : ℝ) + 1) * u (Fin.last M) -
        ∑ k : Fin M, (((k : ℕ) + 1 : ℝ)) * u k.castSucc * closurePartial C u k.succ = 0 := by
      have hlast_succ : (Fin.last M).succ = Fin.last (M + 1) := rfl
      have hd1 := hasDerivAt_gaugeTransformMoments_v_succ 1 0 1 w (Fin.last M)
      rw [hlast_succ] at hd1
      let dv : Fin (M + 1) → ℝ := Fin.cases 0 fun k : Fin M ↦ (((k : ℕ) + 1 : ℝ)) * u k.castSucc
      have hd2 := hasDerivAt_closure_comp hC (fun v' ↦ gaugeTransformMoments 1 v' 1 u) dv 0
        (by rwa [hu_id]) fun k ↦ Fin.cases (hasDerivAt_gaugeTransformMoments_v_zero 1 0 1 u)
          (fun j ↦ (hasDerivAt_gaugeTransformMoments_v_succ 1 0 1 u j).congr_deriv
            (by rw [hu_id]; simp [dv])) k
      have h0 : HasDerivAt (fun v' : ℝ ↦ gaugeTransformMoments 1 v' 1 w (Fin.last (M + 1)) -
          C (gaugeTransformMoments 1 v' 1 u)) 0 0 := by
        rw [show (fun v' : ℝ ↦ gaugeTransformMoments 1 v' 1 w (Fin.last (M + 1)) -
          C (gaugeTransformMoments 1 v' 1 u)) = fun _ ↦ 0 from
          funext fun _ ↦ hΦ_zero zero_lt_one zero_lt_one]
        exact hasDerivAt_const 0 0
      have heq := (hd1.sub hd2).unique h0
      rw [hw_id, hu_id, hw_cast, Fin.val_last, Real.sqrt_one, inv_one, mul_one,
        Fin.sum_univ_succ] at heq
      simpa only [dv, Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ] using heq
    have h3 : ((M : ℝ) + 1) * C u -
        ∑ k : Fin (M + 1), (k : ℝ) * u k * closurePartial C u k = 0 := by
      have hd1 := hasDerivAt_gaugeTransformMoments_theta (ρ := 1) (v := 0) zero_lt_one w
        (Fin.last (M + 1))
      have hd2 := hasDerivAt_closure_comp hC (fun θ' ↦ gaugeTransformMoments 1 0 θ' u)
        (fun k ↦ -(k : ℝ) / (2 * 1) * gaugeTransformMoments 1 0 1 u k) 1 (by rwa [hu_id])
        fun k ↦ hasDerivAt_gaugeTransformMoments_theta (ρ := 1) (v := 0) zero_lt_one u k
      have h0 : HasDerivAt (fun θ' : ℝ ↦ gaugeTransformMoments 1 0 θ' w (Fin.last (M + 1)) -
          C (gaugeTransformMoments 1 0 θ' u)) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds zero_lt_one] with θ' hθ' using hΦ_zero zero_lt_one hθ'
      have heq := (hd1.sub hd2).unique h0
      rw [hw_id, hu_id, hlast_w, Fin.val_last, Nat.cast_add, Nat.cast_one, mul_one] at heq
      have hsum_eq : (∑ k : Fin (M + 1), (-(k : ℝ) / 2 * u k) * closurePartial C u k) =
          -(1 / 2) * ∑ k : Fin (M + 1), (k : ℝ) * u k * closurePartial C u k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum_eq] at heq; linarith
    exact ⟨h1, h2, h3⟩
  · let w : Fin (M + 2) → ℝ := Fin.snoc u (C u)
    let Φ : ℝ → ℝ → ℝ → ℝ := fun ρ' v' θ' ↦
      gaugeTransformMoments ρ' v' θ' w (Fin.last (M + 1)) - C (gaugeTransformMoments ρ' v' θ' u)
    have hΦ_id : Φ 1 0 1 = 0 := by
      dsimp only [Φ, w]; rw [gaugeTransformMoments_id, gaugeTransformMoments_id, Fin.snoc_last,
        sub_self]
    have hΦ_v : ∀ v' : ℝ, Φ 1 v' 1 = 0 := by
      have hderiv_v : ∀ v' : ℝ, HasDerivAt (fun s ↦ Φ 1 s 1) 0 v' := fun v' ↦ by
        let uv := gaugeTransformMoments 1 v' 1 u
        have huv : uv ∈ realizableMoments M :=
          gaugeTransformMoments_mem_realizableMoments zero_lt_one zero_lt_one hu
        have hlast_succ : (Fin.last M).succ = Fin.last (M + 1) := rfl
        have hd1 := hasDerivAt_gaugeTransformMoments_v_succ 1 v' 1 w (Fin.last M)
        rw [hlast_succ] at hd1
        let dv : Fin (M + 1) → ℝ :=
          Fin.cases 0 fun k : Fin M ↦ (((k : ℕ) + 1 : ℝ)) * uv k.castSucc
        have hd2 := hasDerivAt_closure_comp hC (fun s ↦ gaugeTransformMoments 1 s 1 u) dv v' huv
          fun k ↦ Fin.cases (hasDerivAt_gaugeTransformMoments_v_zero 1 v' 1 u)
            (fun j ↦ (hasDerivAt_gaugeTransformMoments_v_succ 1 v' 1 u j).congr_deriv
              (by simp [dv, uv])) k
        refine (hd1.sub hd2).congr_deriv ?_
        have hw_cast : gaugeTransformMoments 1 v' 1 w (Fin.last M).castSucc = uv (Fin.last M) :=
          congrFun (gaugeTransformMoments_init_snoc 1 v' 1 u (C u)) (Fin.last M)
        rw [Real.sqrt_one, inv_one, mul_one, Fin.val_last, hw_cast, Fin.sum_univ_succ]
        simpa only [dv, Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ] using
          (hcond uv huv).2.1
      intro v'
      have hconst := is_const_of_deriv_eq_zero
        (fun s ↦ (hderiv_v s).differentiableAt) (fun s ↦ (hderiv_v s).deriv) v' 0
      rwa [hΦ_id] at hconst
    have hΦ_theta : ∀ {θ' : ℝ}, 0 < θ' → Φ 1 v θ' = 0 := by
      let ψ : ℝ → ℝ := fun θ' ↦ Real.sqrt θ' ^ (M + 1) * Φ 1 v θ'
      have hψ1 : ψ 1 = 0 := by simp [ψ, hΦ_v v]
      have hderiv_ψ : ∀ θ' ∈ Ioi (0 : ℝ), HasDerivAt ψ 0 θ' := fun θ' hθ' ↦ by
        have hθ_pos : 0 < θ' := hθ'
        let uθ := gaugeTransformMoments 1 v θ' u
        have huθ : uθ ∈ realizableMoments M :=
          gaugeTransformMoments_mem_realizableMoments zero_lt_one hθ_pos hu
        have hd_pow := hasDerivAt_sqrt_pow hθ_pos (M + 1)
        have hd1 := hasDerivAt_gaugeTransformMoments_theta hθ_pos w (Fin.last (M + 1)) (ρ := 1)
          (v := v)
        have hd2 := hasDerivAt_closure_comp hC (fun s ↦ gaugeTransformMoments 1 v s u)
          (fun k ↦ -(k : ℝ) / (2 * θ') * uθ k) θ' huθ fun k ↦
          hasDerivAt_gaugeTransformMoments_theta hθ_pos u k (ρ := 1) (v := v)
        refine (hd_pow.mul (hd1.sub hd2)).congr_deriv ?_
        have hc3 : ∑ k : Fin (M + 1), (k : ℝ) * uθ k * closurePartial C uθ k =
            ((M : ℝ) + 1) * C uθ := (sub_eq_zero.mp (hcond uθ huθ).2.2).symm
        have hsum_eq : (∑ k : Fin (M + 1),
            (-(k : ℝ) / (2 * θ') * uθ k) * closurePartial C uθ k) =
            -(1 / (2 * θ')) * ∑ k : Fin (M + 1), (k : ℝ) * uθ k * closurePartial C uθ k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        simp only [Fin.val_last, Nat.cast_add, Nat.cast_one]
        change (((M : ℝ) + 1) / (2 * θ') * Real.sqrt θ' ^ (M + 1)) *
            (gaugeTransformMoments 1 v θ' w (Fin.last (M + 1)) - C uθ) +
          Real.sqrt θ' ^ (M + 1) *
            (-((M : ℝ) + 1) / (2 * θ') * gaugeTransformMoments 1 v θ' w (Fin.last (M + 1)) -
              ∑ k : Fin (M + 1), (-(k : ℝ) / (2 * θ') * uθ k) * closurePartial C uθ k) = 0
        rw [hsum_eq, hc3]; field_simp [hθ_pos.ne']; ring
      intro θ' hθ'
      have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun s hs ↦ (hderiv_ψ s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hderiv_ψ s hs).deriv) hθ' (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
      rw [hψ1] at hconst
      exact (mul_eq_zero.mp hconst).resolve_left (pow_pos (Real.sqrt_pos.mpr hθ') (M + 1)).ne'
    let ω : ℝ → ℝ := fun ρ' ↦ ρ' * Φ ρ' v θ
    have hω1 : ω 1 = 0 := by simp [ω, hΦ_theta hθ]
    have hderiv_ω : ∀ ρ' ∈ Ioi (0 : ℝ), HasDerivAt ω 0 ρ' := fun ρ' hρ' ↦ by
      have hρ_pos : 0 < ρ' := hρ'
      let uρ := gaugeTransformMoments ρ' v θ u
      have huρ : uρ ∈ realizableMoments M :=
        gaugeTransformMoments_mem_realizableMoments hρ_pos hθ hu
      have hd1 := hasDerivAt_gaugeTransformMoments_rho (v := v) (θ := θ) hρ_pos w
        (Fin.last (M + 1))
      have hd2 := hasDerivAt_closure_comp hC (fun s ↦ gaugeTransformMoments s v θ u)
        (fun k ↦ -ρ'⁻¹ * uρ k) ρ' huρ fun k ↦
        hasDerivAt_gaugeTransformMoments_rho (v := v) (θ := θ) hρ_pos u k
      refine ((hasDerivAt_id' ρ').mul (hd1.sub hd2)).congr_deriv ?_
      have hc1 : ∑ k : Fin (M + 1), uρ k * closurePartial C uρ k = C uρ :=
        (sub_eq_zero.mp (hcond uρ huρ).1).symm
      have hsum_eq : (∑ k : Fin (M + 1), (-ρ'⁻¹ * uρ k) * closurePartial C uρ k) =
          -ρ'⁻¹ * ∑ k : Fin (M + 1), uρ k * closurePartial C uρ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      change 1 * (gaugeTransformMoments ρ' v θ w (Fin.last (M + 1)) - C uρ) +
        ρ' * (-ρ'⁻¹ * gaugeTransformMoments ρ' v θ w (Fin.last (M + 1)) -
          ∑ k : Fin (M + 1), (-ρ'⁻¹ * uρ k) * closurePartial C uρ k) = 0
      rw [hsum_eq, hc1]; field_simp [hρ_pos.ne']; ring
    have hconst := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun s hs ↦ (hderiv_ω s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hderiv_ω s hs).deriv) hρ (zero_lt_one : (1 : ℝ) ∈ Ioi 0)
    rw [hω1] at hconst
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hconst).resolve_left hρ.ne')).symm

/-- **Characteristic-polynomial characterization of gauge invariance**: a smooth moment closure
$\mathcal{C}$ is gauge-invariant if and only if for every $u \in \mathcal{R}$, the closed moment
functional annihilates $\mathcal{P}_{M+1}$, $\mathcal{P}_{M+1}'$, and $X\,\mathcal{P}_{M+1}'$. -/
theorem isGaugeInvariantClosure_iff_charPoly_conditions {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsMomentClosure M C) :
    IsGaugeInvariantClosure M C ↔ ∀ u ∈ realizableMoments M,
      closedMomentFunctional C u (closureCharPoly C u) = 0 ∧
      closedMomentFunctional C u (Polynomial.derivative (closureCharPoly C u)) = 0 ∧
      closedMomentFunctional C u
        (Polynomial.X * Polynomial.derivative (closureCharPoly C u)) = 0 := by
  rw [isGaugeInvariantClosure_iff_sum_conditions hC]
  refine forall₂_congr fun u _ ↦ ?_
  rw [closedMomentFunctional_closureCharPoly, closedMomentFunctional_derivative_closureCharPoly,
    closedMomentFunctional_X_mul_derivative_closureCharPoly]

end GaugeInvariance

/-! ### Part 3: Maxwellian Equilibrium and Structure Preservation -/

section Equilibrium

/-- **Maxwellian velocity distribution**
$f^{(\mathrm{eq})}(c) = \frac{\rho}{\sqrt{2\pi\theta}} \exp(-\frac{(c-v)^2}{2\theta})$ with
density $\rho$, bulk velocity $v$, and temperature $\theta$. -/
noncomputable def maxwellianDensity (ρ v θ : ℝ) (c : ℝ) : ℝ :=
  ρ / Real.sqrt (2 * Real.pi * θ) * Real.exp (-(c - v) ^ 2 / (2 * θ))

/-- Definitional unfolding of `maxwellianDensity`. -/
theorem maxwellianDensity_def (ρ v θ : ℝ) : maxwellianDensity ρ v θ =
    fun c ↦ ρ / Real.sqrt (2 * Real.pi * θ) * Real.exp (-(c - v) ^ 2 / (2 * θ)) := by rfl

/-- Pointwise evaluation of `maxwellianDensity`. -/
@[simp, grind =] theorem maxwellianDensity_apply (ρ v θ c : ℝ) : maxwellianDensity ρ v θ c =
    ρ / Real.sqrt (2 * Real.pi * θ) * Real.exp (-(c - v) ^ 2 / (2 * θ)) := by rfl

/-- Bridge from `maxwellianDensity` to `ProbabilityTheory.gaussianPDFReal` for $\theta > 0$. -/
theorem maxwellianDensity_eq_mul_gaussianPDFReal {ρ v θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    maxwellianDensity ρ v θ c = ρ * ProbabilityTheory.gaussianPDFReal v ⟨θ, hθ.le⟩ c := by
  rw [congrFun (ProbabilityTheory.gaussianPDFReal_def v ⟨θ, hθ.le⟩) c, maxwellianDensity_apply]
  change ρ / Real.sqrt (2 * Real.pi * θ) * Real.exp (-(c - v) ^ 2 / (2 * θ)) =
    ρ * ((Real.sqrt (2 * Real.pi * θ))⁻¹ * Real.exp (-(c - v) ^ 2 / (2 * θ)))
  ring

/-- For $\rho > 0$ and $\theta > 0$, `maxwellianDensity ρ v θ` is a distribution density. -/
theorem isDistributionDensity_maxwellianDensity {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    IsDistributionDensity (maxwellianDensity ρ v θ) := by
  let vnn : ℝ≥0 := ⟨θ, hθ.le⟩
  have hvnn : vnn ≠ 0 := fun h ↦ hθ.ne' (congrArg NNReal.toReal h)
  rw [funext (maxwellianDensity_eq_mul_gaussianPDFReal (ρ := ρ) (v := v) hθ),
    isDistributionDensity_iff]
  refine ⟨measurable_const.mul (measurable_gaussianPDFReal v vnn),
    fun c ↦ mul_nonneg hρ.le (gaussianPDFReal_nonneg v vnn c), ?_, fun k ↦ ?_⟩
  · rw [integral_const_mul, integral_gaussianPDFReal_eq_one v hvnn, mul_one]; exact hρ
  · have hpow : Integrable (fun c : ℝ ↦ c ^ k) (gaussianReal v vnn) :=
      integrable_pow_of_integrable_exp_mul (X := id) one_ne_zero
        (integrable_exp_mul_gaussianReal 1) (integrable_exp_mul_gaussianReal (-1)) k
    rw [gaussianReal_of_var_ne_zero v hvnn, integrable_withDensity_iff
      (measurable_gaussianPDF v vnn) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)] at hpow
    have hpdf : Integrable (fun c : ℝ ↦ c ^ k * gaussianPDFReal v vnn c) := by
      simpa [toReal_gaussianPDF, mul_comm] using hpow
    simpa [mul_left_comm, mul_assoc] using hpdf.const_mul ρ

/-- Vector of Maxwellian equilibrium moments $u_0^{(\mathrm{eq})}, \dots, u_M^{(\mathrm{eq})}$. -/
noncomputable def maxwellianMoments (M : ℕ) (ρ v θ : ℝ) : Fin (M + 1) → ℝ :=
  fun k ↦ distributionMoment (maxwellianDensity ρ v θ) k

/-- Definitional unfolding of `maxwellianMoments`. -/
theorem maxwellianMoments_def (M : ℕ) (ρ v θ : ℝ) : maxwellianMoments M ρ v θ =
    fun k : Fin (M + 1) ↦ distributionMoment (maxwellianDensity ρ v θ) k := by rfl

/-- Componentwise evaluation of `maxwellianMoments`. -/
@[simp, grind =] theorem maxwellianMoments_apply (M : ℕ) (ρ v θ : ℝ) (k : Fin (M + 1)) :
    maxwellianMoments M ρ v θ k = distributionMoment (maxwellianDensity ρ v θ) k := by rfl

/-- Every Maxwellian moment vector with $\rho > 0$ and $\theta > 0$ lies in $\mathcal{R}$. -/
theorem maxwellianMoments_mem_realizableMoments {M : ℕ} {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    maxwellianMoments M ρ v θ ∈ realizableMoments M :=
  mem_realizableMoments_iff.mpr
    ⟨maxwellianDensity ρ v θ, isDistributionDensity_maxwellianDensity hρ hθ, fun _ ↦ rfl⟩

/-- Every Maxwellian distribution with $\rho > 0$ and $\theta > 0$ is generated from $(1, 0, 1)$
by `gaugeTransformDensity ρ⁻¹ (v / Real.sqrt θ) θ⁻¹`. -/
theorem gaugeTransformDensity_stdMaxwellian {ρ v θ : ℝ} (hρ : 0 < ρ) (hθ : 0 < θ) :
    gaugeTransformDensity ρ⁻¹ (v / Real.sqrt θ) θ⁻¹ (maxwellianDensity 1 0 1) =
      maxwellianDensity ρ v θ := by
  have hs : 0 < Real.sqrt θ := Real.sqrt_pos.mpr hθ
  ext c; simp only [gaugeTransformDensity_apply, maxwellianDensity_apply, inv_inv, Real.sqrt_inv,
    mul_one, one_div, sub_zero]
  have harg : (Real.sqrt θ)⁻¹ * c - v / Real.sqrt θ = (c - v) / Real.sqrt θ := by
    field_simp [hs.ne']
  have hexp : -(((c - v) / Real.sqrt θ) ^ 2) / 2 = -(c - v) ^ 2 / (2 * θ) := by
    rw [div_pow, Real.sq_sqrt hθ.le]; field_simp [hθ.ne']
  rw [harg, hexp, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi) θ]
  field_simp [hs.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

/-- Maxwellian moments of $(\rho, v, \theta)$ equal the gauge transformation applied to
`maxwellianMoments M 1 0 1`. -/
theorem maxwellianMoments_eq_gaugeTransformMoments_std {M : ℕ} {ρ v θ : ℝ} (hρ : 0 < ρ)
    (hθ : 0 < θ) : maxwellianMoments M ρ v θ =
      gaugeTransformMoments ρ⁻¹ (v / Real.sqrt θ) θ⁻¹ (maxwellianMoments M 1 0 1) := by
  ext k; rw [maxwellianMoments_apply, ← gaugeTransformDensity_stdMaxwellian hρ hθ,
    distributionMoment_gaugeTransformDensity_eq_gaugeTransformMoments (inv_pos.mpr hρ)
      (inv_pos.mpr hθ) (isDistributionDensity_maxwellianDensity zero_lt_one zero_lt_one) k]; rfl

/-- Every odd moment of the standard Maxwellian $(1, 0, 1)$ vanishes by reflection symmetry. -/
@[simp] theorem distributionMoment_stdMaxwellian_odd (m : ℕ) :
    distributionMoment (maxwellianDensity 1 0 1) (2 * m + 1) = 0 := by
  rw [distributionMoment_def]
  have hneg := Measure.integral_comp_mul_left
    (fun c : ℝ ↦ c ^ (2 * m + 1) * maxwellianDensity 1 0 1 c) (-1 : ℝ)
  simp only [inv_neg, inv_one, abs_neg, abs_one, one_smul, neg_one_mul] at hneg
  have hodd : (fun c : ℝ ↦ (-c) ^ (2 * m + 1) * maxwellianDensity 1 0 1 (-c)) =
      fun c : ℝ ↦ -(c ^ (2 * m + 1) * maxwellianDensity 1 0 1 c) := by
    ext c; simp [maxwellianDensity_apply, sub_zero, (odd_two_mul_add_one m).neg_pow]
  rw [hodd, integral_neg] at hneg; linarith

/-- Closed-form formula for the even moments of the standard Maxwellian $(1, 0, 1)$:
$u_{2m}^{(\mathrm{eq})} = \frac{2^m}{\sqrt{\pi}} \Gamma(m + \tfrac{1}{2})$. -/
theorem distributionMoment_stdMaxwellian_even (m : ℕ) :
    distributionMoment (maxwellianDensity 1 0 1) (2 * m) =
      2 ^ m / Real.sqrt Real.pi * Real.Gamma ((m : ℝ) + 1 / 2) := by
  have hgauss := TauCeti.Probability.integral_abs_sub_pow_gaussianReal 0 1 (2 * m)
  have hlhs : (∫ c : ℝ, |c - 0| ^ (2 * m) ∂gaussianReal 0 1) =
      distributionMoment (maxwellianDensity 1 0 1) (2 * m) := by
    have habs : (fun c : ℝ ↦ |c - 0| ^ (2 * m)) = fun c : ℝ ↦ c ^ (2 * m) := by
      ext c; simp [pow_mul, sq_abs]
    rw [habs, integral_gaussianReal_eq_integral_smul one_ne_zero, distributionMoment_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun c ↦ ?_)
    have hmax : gaussianPDFReal 0 1 c = maxwellianDensity 1 0 1 c := by
      simp [maxwellianDensity_apply, ProbabilityTheory.gaussianPDFReal, div_eq_inv_mul]
    simp only [smul_eq_mul, hmax, mul_comm]
  rw [← hlhs, hgauss]; simp only [NNReal.coe_one, mul_one]
  rw [show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, Real.rpow_natCast,
    show (((2 * m : ℕ) : ℝ) + 1) / 2 = (m : ℝ) + 1 / 2 by push_cast; ring]; ring

/-- Zeroth moment of the standard Maxwellian $(1, 0, 1)$ equals $1$. -/
theorem distributionMoment_stdMaxwellian_zero :
    distributionMoment (maxwellianDensity 1 0 1) 0 = 1 := by
  rw [show (0 : ℕ) = 2 * 0 from rfl, distributionMoment_stdMaxwellian_even 0,
    Nat.cast_zero, zero_add, Real.Gamma_one_half_eq]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- Second moment of the standard Maxwellian $(1, 0, 1)$ equals $1$. -/
@[simp] theorem distributionMoment_stdMaxwellian_two :
    distributionMoment (maxwellianDensity 1 0 1) 2 = 1 := by
  rw [show (2 : ℕ) = 2 * 1 from rfl, distributionMoment_stdMaxwellian_even 1,
    show ((1 : ℕ) : ℝ) + 1 / 2 = 1 / 2 + 1 by push_cast; ring,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]

/-- Fourth moment of the standard Maxwellian $(1, 0, 1)$ equals $3$. -/
@[simp] theorem distributionMoment_stdMaxwellian_four :
    distributionMoment (maxwellianDensity 1 0 1) 4 = 3 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, distributionMoment_stdMaxwellian_even 2,
    show ((2 : ℕ) : ℝ) + 1 / 2 = (1 / 2 + 1) + 1 by push_cast; ring,
    Real.Gamma_add_one (by norm_num), Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]; ring

/-- Witness at $n = 2$ that omitting the $2^m$ factor in the standard Maxwellian even-moment
formula yields $\frac{1}{2}$ rather than the true second moment $1$. -/
theorem distributionMoment_stdMaxwellian_two_ne_omitted_two_pow :
    distributionMoment (maxwellianDensity 1 0 1) 2 ≠
      1 / Real.sqrt Real.pi * Real.Gamma ((2 + 1 : ℝ) / 2) := by
  rw [distributionMoment_stdMaxwellian_two, show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  intro h
  have hrhs : 1 / Real.sqrt Real.pi * (1 / 2 * Real.sqrt Real.pi) = 1 / 2 := by
    field_simp [Real.sqrt_ne_zero'.mpr Real.pi_pos]
  rw [hrhs] at h; norm_num at h

/-- **Equilibrium preservation** relative to a prescribed family `EqSet` of distributions. -/
def IsEquilibriumPreservingFor (M : ℕ) (EqSet : Set (ℝ → ℝ))
    (C : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  IsMomentClosure M C ∧ ∀ f ∈ EqSet, IsDistributionDensity f →
    distributionMoment f (M + 1) = C (fun k ↦ distributionMoment f k)

/-- Definitional unfolding of `IsEquilibriumPreservingFor`. -/
theorem isEquilibriumPreservingFor_def (M : ℕ) (EqSet : Set (ℝ → ℝ))
    (C : (Fin (M + 1) → ℝ) → ℝ) : IsEquilibriumPreservingFor M EqSet C =
      (IsMomentClosure M C ∧ ∀ f ∈ EqSet, IsDistributionDensity f →
        distributionMoment f (M + 1) = C (fun k ↦ distributionMoment f k)) := by rfl

/-- Logical characterization of `IsEquilibriumPreservingFor`. -/
@[simp, grind =] theorem isEquilibriumPreservingFor_iff {M : ℕ} {EqSet : Set (ℝ → ℝ)}
    {C : (Fin (M + 1) → ℝ) → ℝ} : IsEquilibriumPreservingFor M EqSet C ↔ IsMomentClosure M C ∧
      ∀ f ∈ EqSet, IsDistributionDensity f →
        distributionMoment f (M + 1) = C (fun k ↦ distributionMoment f k) := by rfl

/-- **Gaussian (Maxwellian) equilibrium preservation** across all $\rho > 0$, $v \in \mathbb{R}$,
and $\theta > 0$. -/
def IsGaussianEquilibriumPreserving (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  IsMomentClosure M C ∧ ∀ ρ v θ : ℝ, 0 < ρ → 0 < θ →
    distributionMoment (maxwellianDensity ρ v θ) (M + 1) = C (maxwellianMoments M ρ v θ)

/-- Definitional unfolding of `IsGaussianEquilibriumPreserving`. -/
theorem isGaussianEquilibriumPreserving_def (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) :
    IsGaussianEquilibriumPreserving M C = (IsMomentClosure M C ∧ ∀ ρ v θ : ℝ, 0 < ρ → 0 < θ →
      distributionMoment (maxwellianDensity ρ v θ) (M + 1) = C (maxwellianMoments M ρ v θ)) := by
  rfl

/-- Logical characterization of `IsGaussianEquilibriumPreserving`. -/
@[simp, grind =] theorem isGaussianEquilibriumPreserving_iff {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ} :
    IsGaussianEquilibriumPreserving M C ↔ IsMomentClosure M C ∧ ∀ ρ v θ : ℝ, 0 < ρ → 0 < θ →
      distributionMoment (maxwellianDensity ρ v θ) (M + 1) = C (maxwellianMoments M ρ v θ) := by
  rfl

/-- Every Gaussian-equilibrium-preserving closure is a smooth moment closure on $\mathcal{R}$. -/
theorem IsGaussianEquilibriumPreserving.isMomentClosure {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsGaussianEquilibriumPreserving M C) : IsMomentClosure M C := hC.1

/-- Equivalence between `IsGaussianEquilibriumPreserving` and `IsEquilibriumPreservingFor` on the
family of all Maxwellian densities with $\rho > 0$ and $\theta > 0$. -/
theorem isGaussianEquilibriumPreserving_iff_isEquilibriumPreservingFor {M : ℕ}
    {C : (Fin (M + 1) → ℝ) → ℝ} : IsGaussianEquilibriumPreserving M C ↔
      IsEquilibriumPreservingFor M
        {f | ∃ ρ v θ : ℝ, 0 < ρ ∧ 0 < θ ∧ f = maxwellianDensity ρ v θ} C :=
  ⟨fun ⟨hC, heq⟩ ↦ ⟨hC, by rintro _ ⟨ρ, v, θ, hρ, hθ, rfl⟩ _; exact heq ρ v θ hρ hθ⟩,
   fun ⟨hC, heq⟩ ↦ ⟨hC, fun ρ v θ hρ hθ ↦ heq _ ⟨ρ, v, θ, hρ, hθ, rfl⟩
     (isDistributionDensity_maxwellianDensity hρ hθ)⟩⟩

/-- **Centered Gaussian equilibrium preservation** ($v = 0$, $\rho > 0$, $\theta > 0$). -/
def IsCenteredGaussianEquilibriumPreserving (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  IsMomentClosure M C ∧ ∀ ρ θ : ℝ, 0 < ρ → 0 < θ →
    distributionMoment (maxwellianDensity ρ 0 θ) (M + 1) = C (maxwellianMoments M ρ 0 θ)

/-- Definitional unfolding of `IsCenteredGaussianEquilibriumPreserving`. -/
theorem isCenteredGaussianEquilibriumPreserving_def (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) :
    IsCenteredGaussianEquilibriumPreserving M C =
      (IsMomentClosure M C ∧ ∀ ρ θ : ℝ, 0 < ρ → 0 < θ →
        distributionMoment (maxwellianDensity ρ 0 θ) (M + 1) =
          C (maxwellianMoments M ρ 0 θ)) := by rfl

/-- Logical characterization of `IsCenteredGaussianEquilibriumPreserving`. -/
@[simp, grind =] theorem isCenteredGaussianEquilibriumPreserving_iff {M : ℕ}
    {C : (Fin (M + 1) → ℝ) → ℝ} : IsCenteredGaussianEquilibriumPreserving M C ↔
      IsMomentClosure M C ∧ ∀ ρ θ : ℝ, 0 < ρ → 0 < θ →
        distributionMoment (maxwellianDensity ρ 0 θ) (M + 1) =
          C (maxwellianMoments M ρ 0 θ) := by rfl

/-- Full Gaussian equilibrium preservation implies centered Gaussian equilibrium preservation. -/
theorem IsGaussianEquilibriumPreserving.isCenteredGaussianEquilibriumPreserving {M : ℕ}
    {C : (Fin (M + 1) → ℝ) → ℝ} (hC : IsGaussianEquilibriumPreserving M C) :
    IsCenteredGaussianEquilibriumPreserving M C :=
  ⟨hC.1, fun ρ θ hρ hθ ↦ hC.2 ρ 0 θ hρ hθ⟩

/-- Any gauge-invariant closure reproducing the $(M+1)$-st moment of $(1, 0, 1)$ preserves all
Maxwellian equilibria $(\rho, v, \theta)$ with $\rho > 0$ and $\theta > 0$. -/
theorem isGaussianEquilibriumPreserving_of_gaugeInvariant_of_std {M : ℕ}
    {C : (Fin (M + 1) → ℝ) → ℝ} (hG : IsGaugeInvariantClosure M C)
    (hstd : distributionMoment (maxwellianDensity 1 0 1) (M + 1) =
      C (maxwellianMoments M 1 0 1)) : IsGaussianEquilibriumPreserving M C := by
  refine ⟨hG.1, fun ρ v θ hρ hθ ↦ ?_⟩
  have hstd_dens : IsDistributionDensity (maxwellianDensity 1 0 1) :=
    isDistributionDensity_maxwellianDensity zero_lt_one zero_lt_one
  have hu0 : maxwellianMoments M 1 0 1 ∈ realizableMoments M :=
    maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one
  have hsnoc : (fun i : Fin (M + 2) ↦ distributionMoment (maxwellianDensity 1 0 1) i) =
      Fin.snoc (maxwellianMoments M 1 0 1)
        (distributionMoment (maxwellianDensity 1 0 1) (M + 1)) := by
    ext i; refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> simp [maxwellianMoments_apply]
  have hlast := distributionMoment_gaugeTransformDensity_eq_gaugeTransformMoments
    (N := M + 1) (ρ := ρ⁻¹) (v := v / Real.sqrt θ) (θ := θ⁻¹)
    (inv_pos.mpr hρ) (inv_pos.mpr hθ) hstd_dens (Fin.last (M + 1))
  rw [gaugeTransformDensity_stdMaxwellian hρ hθ, Fin.val_last, hsnoc] at hlast
  rw [hlast, maxwellianMoments_eq_gaugeTransformMoments_std hρ hθ]
  exact (hG.2 _ hu0 _ ρ⁻¹ (v / Real.sqrt θ) θ⁻¹ (inv_pos.mpr hρ) (inv_pos.mpr hθ)).mpr hstd

/-- **Structure-preserving moment closure**: a smooth closure that is strictly hyperbolic,
gauge-invariant, and Gaussian equilibrium-preserving. -/
def IsStructurePreserving (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) : Prop :=
  IsStrictlyHyperbolic M C ∧ IsGaugeInvariantClosure M C ∧ IsGaussianEquilibriumPreserving M C

/-- Definitional unfolding of `IsStructurePreserving`. -/
theorem isStructurePreserving_def (M : ℕ) (C : (Fin (M + 1) → ℝ) → ℝ) :
    IsStructurePreserving M C = (IsStrictlyHyperbolic M C ∧ IsGaugeInvariantClosure M C ∧
      IsGaussianEquilibriumPreserving M C) := by rfl

/-- Logical characterization of `IsStructurePreserving`. -/
@[simp, grind =]
theorem isStructurePreserving_iff {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ} :
    IsStructurePreserving M C ↔ IsStrictlyHyperbolic M C ∧ IsGaugeInvariantClosure M C ∧
      IsGaussianEquilibriumPreserving M C := by rfl

/-- A structure-preserving closure is strictly hyperbolic. -/
theorem IsStructurePreserving.isStrictlyHyperbolic {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsStructurePreserving M C) : IsStrictlyHyperbolic M C := hC.1

/-- A structure-preserving closure is gauge-invariant. -/
theorem IsStructurePreserving.isGaugeInvariantClosure {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsStructurePreserving M C) : IsGaugeInvariantClosure M C := hC.2.1

/-- A structure-preserving closure is Gaussian equilibrium-preserving. -/
theorem IsStructurePreserving.isGaussianEquilibriumPreserving {M : ℕ}
    {C : (Fin (M + 1) → ℝ) → ℝ} (hC : IsStructurePreserving M C) :
    IsGaussianEquilibriumPreserving M C := hC.2.2

/-- A structure-preserving closure is a smooth moment closure on $\mathcal{R}$. -/
theorem IsStructurePreserving.isMomentClosure {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    (hC : IsStructurePreserving M C) : IsMomentClosure M C := hC.1.isMomentClosure

end Equilibrium

end Papers.arxiv_2407_05894
