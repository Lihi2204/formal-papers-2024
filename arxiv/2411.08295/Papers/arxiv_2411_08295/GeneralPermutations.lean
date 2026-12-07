module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael C. H. Choi, Max Hird, Youjia Wang,
   "Improving the Convergence of Markov Chains via Permutations and Projections",
   arXiv:2411.08295v3, https://arxiv.org/abs/2411.08295v3, DOI: https://doi.org/10.1002/rsa.70016.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2411_08295.Defs

import PaperLib.Probability.MarkovChain.WeightedLp
import PaperLib.Probability.MonteCarlo.AnnealedImportance
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2411_08295.DeformedKL

/-!
# General Permutations for Discrete-Uniform Samplers

Formalization of Section 8 (`sec:general`) of Choi–Hird–Wang (`arXiv:2411.08295`), relaxing the
isometric involution requirement $Q \in \mathcal{I}(\pi) \cap \mathcal{L}$ to an arbitrary
permutation matrix $Q_\psi$ ($\psi \in \mathrm{Sym}(S)$) when $\pi$ is the discrete uniform
distribution on a finite state space $S$ (the Diaconis–Holmes–Neal example of Section 8.1 lives in
`Papers.arxiv_2411_08295.DiaconisHolmesNeal`). All results are proved unconditionally under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08295.fullSupportProbDist_uniformDist`,
  `Papers.arxiv_2411_08295.weightedAdjoint_uniformDist_apply`,
  `Papers.arxiv_2411_08295.weightedAdjoint_permMatrix_uniformDist`,
  `Papers.arxiv_2411_08295.permMatrix_mul_weightedAdjoint_uniformDist`,
  `Papers.arxiv_2411_08295.weightedAdjoint_mul_permMatrix_uniformDist`,
  `Papers.arxiv_2411_08295.permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply`:
  uniform-distribution adjoint and unitarity of arbitrary permutation matrices $Q_\psi$.
* `Papers.arxiv_2411_08295.permEdgeInvolution`,
  `Papers.arxiv_2411_08295.permEdgeInvolution_involutive`,
  `Papers.arxiv_2411_08295.permutedMixture_uniformDist_permEdgeInvolution`:
  the canonical edge involution $\tau(x, y) = (\psi^{-1}(y), \psi(x))$ on $S \times S$ and
  $\tau$-invariance of $\overline{P}(Q_\psi)$.
* `Papers.arxiv_2411_08295.weightedKLDiv_stationaryProj_uniformDist_eq_all`,
  `Papers.arxiv_2411_08295.klDobrushinCoeff_uniformDist_eq_all`:
  Proposition 8.1 (`prop:convergegeneral`).
* `Papers.arxiv_2411_08295.weightedKLDiv_permutedMixture_stationaryProj_pythagorean_uniformDist`,
  `Papers.arxiv_2411_08295.klDobrushinCoeff_permutedMixture_le_uniformDist`:
  Proposition 8.2 (`prop:converge2general`).
* `Papers.arxiv_2411_08295.generalPermMix`,
  `Papers.arxiv_2411_08295.generalPermMix_half_eq_permutedMixture`,
  `Papers.arxiv_2411_08295.permutedMixture_generalPermMix_uniformDist`,
  `Papers.arxiv_2411_08295.isLeast_weightedKLDiv_generalPermMix_uniformDist`,
  `Papers.arxiv_2411_08295.argmin_weightedKLDiv_permutedMixture_eq_argmax_uniformDist`:
  Corollary 8.1 (`cor:optimal1/2general`) and the KL-tuning/ELBO equivalence.

## Source correspondence

`main_May2025_black.tex` (`arXiv:2411.08295`):
* Section 8 setup (lines 1246–1260): `fullSupportProbDist_uniformDist`,
  `weightedAdjoint_permMatrix_uniformDist`, `permMatrix_mul_weightedAdjoint_uniformDist`,
  `weightedAdjoint_mul_permMatrix_uniformDist`, and $\mathcal{S}(\pi)$-preservation lemmas
  (`isStationaryMeasure_permMatrix_uniformDist`, `isStochasticMatrix_permMatrix_mul`,
  `isStationaryMeasure_permMatrix_mul_uniformDist`, `isStochasticMatrix_mul_permMatrix`,
  `isStationaryMeasure_mul_permMatrix_uniformDist`, `isStochasticMatrix_permMatrix_mul_permMatrix`,
  `isStationaryMeasure_permMatrix_mul_permMatrix_uniformDist`,
  `isStochasticMatrix_permutedMixture_uniformDist`,
  `isStationaryMeasure_permutedMixture_uniformDist`).
* Proposition 8.1 (`prop:convergegeneral`, lines 1264–1277):
  `weightedKLDiv_stationaryProj_uniformDist_eq_all`, `klDobrushinCoeff_uniformDist_eq_all`.
* Proposition 8.2 (`prop:converge2general`, lines 1281–1292):
  `weightedKLDiv_permutedMixture_stationaryProj_pythagorean_uniformDist`,
  `klDobrushinCoeff_permutedMixture_le_uniformDist`.
* Corollary 8.1 (`cor:optimal1/2general`, lines 1294–1311): `generalPermMix`,
  `permutedMixture_generalPermMix_uniformDist`,
  `weightedKLDiv_permutedMixture_le_generalPermMix_uniformDist`,
  `isLeast_weightedKLDiv_generalPermMix_uniformDist`,
  `argmin_weightedKLDiv_permutedMixture_eq_argmax_uniformDist`.
-/

public section

namespace Papers.arxiv_2411_08295

open scoped BigOperators Matrix ENNReal
open Finset Filter Matrix ProbabilityTheory Topology PaperLib.ProbabilityTheory

section UniformPermutations

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Every permutation matrix preserves the discrete uniform distribution. -/
theorem isStationaryMeasure_permMatrix_uniformDist (ψ : Equiv.Perm S) :
    IsStationaryMeasure (ψ.permMatrix ℝ) (uniformDist S) :=
  isStationaryMeasure_permMatrix_of_preserves (fun _ ↦ by simp [uniformDist_apply])

/-- Left multiplication by a permutation matrix preserves row-stochasticity. -/
theorem isStochasticMatrix_permMatrix_mul (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    IsStochasticMatrix (ψ.permMatrix ℝ * P) :=
  IsStochasticMatrix.mul (isStochasticMatrix_permMatrix ψ) hP

/-- Left multiplication by a permutation matrix preserves uniform stationarity. -/
theorem isStationaryMeasure_permMatrix_mul_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hPstat : IsStationaryMeasure P (uniformDist S)) :
    IsStationaryMeasure (ψ.permMatrix ℝ * P) (uniformDist S) :=
  IsStationaryMeasure.mul (isStationaryMeasure_permMatrix_uniformDist ψ) hPstat

/-- Right multiplication by a permutation matrix preserves row-stochasticity. -/
theorem isStochasticMatrix_mul_permMatrix (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    IsStochasticMatrix (P * ψ.permMatrix ℝ) :=
  IsStochasticMatrix.mul hP (isStochasticMatrix_permMatrix ψ)

/-- Right multiplication by a permutation matrix preserves uniform stationarity. -/
theorem isStationaryMeasure_mul_permMatrix_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hPstat : IsStationaryMeasure P (uniformDist S)) :
    IsStationaryMeasure (P * ψ.permMatrix ℝ) (uniformDist S) :=
  IsStationaryMeasure.mul hPstat (isStationaryMeasure_permMatrix_uniformDist ψ)

/-- Two-sided multiplication $Q_\psi P Q_\psi$ preserves row-stochasticity. -/
theorem isStochasticMatrix_permMatrix_mul_permMatrix (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    IsStochasticMatrix (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ) :=
  IsStochasticMatrix.mul (isStochasticMatrix_permMatrix_mul ψ hP)
    (isStochasticMatrix_permMatrix ψ)

/-- Two-sided multiplication $Q_\psi P Q_\psi$ preserves uniform stationarity. -/
theorem isStationaryMeasure_permMatrix_mul_permMatrix_uniformDist (ψ : Equiv.Perm S)
    {P : Matrix S S ℝ} (hPstat : IsStationaryMeasure P (uniformDist S)) :
    IsStationaryMeasure (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ) (uniformDist S) :=
  IsStationaryMeasure.mul (isStationaryMeasure_permMatrix_mul_uniformDist ψ hPstat)
    (isStationaryMeasure_permMatrix_uniformDist ψ)

variable [Nonempty S]

omit [DecidableEq S] in
/-- The discrete uniform distribution on a nonempty finite state space has full support. -/
theorem fullSupportProbDist_uniformDist : FullSupportProbDist (uniformDist S) := by
  rw [fullSupportProbDist_def]
  refine ⟨isProbDist_uniformDist S, fun x ↦ ?_⟩
  rw [uniformDist_apply]
  exact inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)

omit [DecidableEq S] in
/-- Under the discrete uniform distribution, the $\ell^2(\pi)$-adjoint is the matrix transpose:
$P^*(x, y) = P(y, x)$. -/
lemma weightedAdjoint_uniformDist_apply (P : Matrix S S ℝ) (x y : S) :
    weightedAdjoint (uniformDist S) P x y = P y x := by
  rw [weightedAdjoint_apply, uniformDist_apply, uniformDist_apply,
    div_self (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)), one_mul]

/-- For an arbitrary permutation $\psi \in \mathrm{Sym}(S)$ under the discrete uniform distribution,
the $\ell^2(\pi)$-adjoint of $Q_\psi$ is $Q_{\psi^{-1}}$. -/
theorem weightedAdjoint_permMatrix_uniformDist (ψ : Equiv.Perm S) :
    weightedAdjoint (uniformDist S) (ψ.permMatrix ℝ) = (ψ⁻¹).permMatrix ℝ :=
  weightedAdjoint_permMatrix_of_preserves
    (fullSupportProbDist_uniformDist (S := S)).pos
    (fun _ ↦ by simp [uniformDist_apply])

/-- Unitarity of a permutation matrix under the discrete uniform distribution: $Q Q^* = I$. -/
theorem permMatrix_mul_weightedAdjoint_uniformDist (ψ : Equiv.Perm S) :
    ψ.permMatrix ℝ * weightedAdjoint (uniformDist S) (ψ.permMatrix ℝ) = 1 := by
  rw [weightedAdjoint_permMatrix_uniformDist, ← Matrix.permMatrix_mul, inv_mul_cancel,
    Matrix.permMatrix_one]

/-- Unitarity of a permutation matrix under the discrete uniform distribution: $Q^* Q = I$. -/
theorem weightedAdjoint_mul_permMatrix_uniformDist (ψ : Equiv.Perm S) :
    weightedAdjoint (uniformDist S) (ψ.permMatrix ℝ) * ψ.permMatrix ℝ = 1 := by
  rw [weightedAdjoint_permMatrix_uniformDist, ← Matrix.permMatrix_mul, mul_inv_cancel,
    Matrix.permMatrix_one]

/-- For $P \in \mathcal{S}(\pi)$ and any permutation $\psi$, the mixture
$\overline{P}(Q_\psi) = \frac{1}{2}(P + Q_\psi P^* Q_\psi)$ is row-stochastic. -/
theorem isStochasticMatrix_permutedMixture_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S)) :
    IsStochasticMatrix (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P) :=
  isStochasticMatrix_permutedMixture (fullSupportProbDist_uniformDist (S := S)).pos hP hPstat
    (isStochasticMatrix_permMatrix ψ)

/-- For $P \in \mathcal{S}(\pi)$ and any permutation $\psi$, the mixture
$\overline{P}(Q_\psi)$ preserves the discrete uniform distribution. -/
theorem isStationaryMeasure_permutedMixture_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S)) :
    IsStationaryMeasure (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P) (uniformDist S) :=
  isStationaryMeasure_permutedMixture (fullSupportProbDist_uniformDist (S := S)).pos hP hPstat
    (isStationaryMeasure_permMatrix_uniformDist ψ)

/-- The canonical edge involution $\tau(x, y) = (\psi^{-1}(y), \psi(x))$ on $S \times S$
associated with an arbitrary permutation $\psi \in \mathrm{Sym}(S)$. -/
def permEdgeInvolution {T : Type*} (ψ : Equiv.Perm T) : T × T ≃ T × T where
  toFun p := (ψ.symm p.2, ψ p.1)
  invFun p := (ψ.symm p.2, ψ p.1)
  left_inv p := by simp
  right_inv p := by simp

@[simp]
lemma permEdgeInvolution_apply {T : Type*} (ψ : Equiv.Perm T) (p : T × T) :
    permEdgeInvolution ψ p = (ψ.symm p.2, ψ p.1) := by rfl

/-- $\tau(x, y) = (\psi^{-1}(y), \psi(x))$ is an involution for every permutation $\psi$. -/
theorem permEdgeInvolution_involutive {T : Type*} (ψ : Equiv.Perm T) (p : T × T) :
    permEdgeInvolution ψ (permEdgeInvolution ψ p) = p := by
  simp

/-- Entry formula for $Q_\psi P^* Q_\psi$ under the discrete uniform distribution:
$(Q_\psi P^* Q_\psi)(x, y) = P(\psi^{-1}(y), \psi(x))$. -/
theorem permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply
    (ψ : Equiv.Perm S) (P : Matrix S S ℝ) (x y : S) :
    (ψ.permMatrix ℝ * weightedAdjoint (uniformDist S) P * ψ.permMatrix ℝ) x y =
      P (ψ.symm y) (ψ x) := by
  rw [mul_permMatrix_apply, permMatrix_mul_apply, weightedAdjoint_uniformDist_apply]

/-- The permuted mixture $\overline{P}(Q_\psi)$ is invariant under the edge involution
$\tau(x, y) = (\psi^{-1}(y), \psi(x))$ for every permutation $\psi$. -/
theorem permutedMixture_uniformDist_permEdgeInvolution
    (ψ : Equiv.Perm S) (P : Matrix S S ℝ) (x y : S) :
    permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P (ψ.symm y) (ψ x) =
      permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P x y := by
  rw [permutedMixture_apply, permutedMixture_apply,
    permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply,
    permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply]
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  ring

end UniformPermutations

section Proposition71And72

variable {S : Type*} [Fintype S]

/-- Non-negativity of the finite KL sum when `P ≪ L` (Gibbs' inequality). -/
private theorem weightedKLDiv_sum_nonneg_aux {π : S → ℝ} {P L : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L)
    (hsupp : ∀ x y : S, L x y = 0 → P x y = 0) :
    0 ≤ ∑ x : S, π x * ∑ y : S, P x y * Real.log (P x y / L x y) := by
  refine sum_nonneg fun x _ ↦ mul_nonneg (hπ.nonneg x) ?_
  have hrow : ∑ y : S, (P x y - L x y) ≤ ∑ y : S, P x y * Real.log (P x y / L x y) := by
    refine sum_le_sum fun y _ ↦ ?_
    by_cases hP0 : P x y = 0
    · rw [hP0, zero_mul, zero_sub]
      exact neg_nonpos.mpr (hL.nonneg x y)
    · have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hP0)
      have hLne : L x y ≠ 0 := fun h ↦ hP0 (hsupp x y h)
      have hLpos : 0 < L x y := lt_of_le_of_ne (hL.nonneg x y) (Ne.symm hLne)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hLpos hPpos)
      have hneg : Real.log (L x y / P x y) = -Real.log (P x y / L x y) := by
        rw [Real.log_div hLpos.ne' hPpos.ne', Real.log_div hPpos.ne' hLpos.ne']
        ring
      rw [hneg] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hPpos.le
      have hrhs : P x y * (L x y / P x y - 1) = L x y - P x y := by field_simp [hP0]
      rw [hrhs] at hmul
      linarith
  have hdiff : ∑ y : S, (P x y - L x y) = 0 := by
    rw [sum_sub_distrib, hP.row_sum x, hL.row_sum x, sub_self]
  linarith

/-- Invariance of `weightedKLDiv` under any edge bijection preserving the weighted edge masses. -/
private theorem weightedKLDiv_eq_of_edge_bij_aux {π : S → ℝ} {P L P' L' : Matrix S S ℝ}
    (hπ : FullSupportProbDist π) (hP : IsStochasticMatrix P) (hL : IsStochasticMatrix L)
    (hP' : IsStochasticMatrix P') (hL' : IsStochasticMatrix L')
    (e : S × S ≃ S × S)
    (heP : ∀ p : S × S, π p.1 * P p.1 p.2 = π (e p).1 * P' (e p).1 (e p).2)
    (heL : ∀ p : S × S, π p.1 * L p.1 p.2 = π (e p).1 * L' (e p).1 (e p).2) :
    weightedKLDiv π P L = weightedKLDiv π P' L' := by
  have hsupp_iff : (∀ x y : S, L x y = 0 → P x y = 0) ↔
      (∀ x y : S, L' x y = 0 → P' x y = 0) := by
    constructor
    · intro h x y hL'0
      set p := e.symm (x, y)
      have hp : e p = (x, y) := e.apply_symm_apply (x, y)
      have hLp : π p.1 * L p.1 p.2 = 0 := by rw [heL p, hp, hL'0, mul_zero]
      have hL0 : L p.1 p.2 = 0 := (mul_eq_zero.mp hLp).resolve_left (hπ.ne_zero p.1)
      have hP0 : P p.1 p.2 = 0 := h p.1 p.2 hL0
      have hP'0 : π x * P' x y = 0 := by
        have := heP p
        rw [hp, hP0, mul_zero] at this
        exact this.symm
      exact (mul_eq_zero.mp hP'0).resolve_left (hπ.ne_zero x)
    · intro h x y hL0
      have hL'p : π (e (x, y)).1 * L' (e (x, y)).1 (e (x, y)).2 = 0 := by
        rw [← heL (x, y), hL0, mul_zero]
      have hL'0 : L' (e (x, y)).1 (e (x, y)).2 = 0 :=
        (mul_eq_zero.mp hL'p).resolve_left (hπ.ne_zero _)
      have hP'0 : P' (e (x, y)).1 (e (x, y)).2 = 0 := h _ _ hL'0
      have hP0 : π x * P x y = 0 := by rw [heP (x, y), hP'0, mul_zero]
      exact (mul_eq_zero.mp hP0).resolve_left (hπ.ne_zero x)
  by_cases hsupp : ∀ x y : S, L x y = 0 → P x y = 0
  · have hsupp' : ∀ x y : S, L' x y = 0 → P' x y = 0 := hsupp_iff.mp hsupp
    rw [weightedKLDiv_eq_ofReal_sum hπ hP hL hsupp,
      weightedKLDiv_eq_ofReal_sum hπ hP' hL' hsupp']
    congr 1
    have hrewrite : ∀ (A B : Matrix S S ℝ),
        ∑ x : S, π x * ∑ y : S, A x y * Real.log (A x y / B x y) =
          ∑ p : S × S, (π p.1 * A p.1 p.2) *
            Real.log ((π p.1 * A p.1 p.2) / (π p.1 * B p.1 p.2)) := by
      intro A B
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [mul_div_mul_left _ _ (hπ.ne_zero x), mul_assoc]
    rw [hrewrite P L, hrewrite P' L']
    rw [← Equiv.sum_comp e (fun p : S × S ↦
      (π p.1 * P' p.1 p.2) * Real.log ((π p.1 * P' p.1 p.2) / (π p.1 * L' p.1 p.2)))]
    refine sum_congr rfl fun p _ ↦ ?_
    rw [heP p, heL p]
  · have hsupp' : ¬ ∀ x y : S, L' x y = 0 → P' x y = 0 := fun h ↦ hsupp (hsupp_iff.mpr h)
    rw [weightedKLDiv_eq_top_of_not_supp hπ hP hL hsupp,
      weightedKLDiv_eq_top_of_not_supp hπ hP' hL' hsupp']

variable [DecidableEq S]

/-- Helper: `Q * stationaryProj π = stationaryProj π` for any permutation matrix `Q`. -/
private lemma mul_stationaryProj_uniformDist (ψ : Equiv.Perm S) :
    ψ.permMatrix ℝ * stationaryProj (uniformDist S) = stationaryProj (uniformDist S) := by
  ext x y
  simp [permMatrix_mul_apply, stationaryProj_apply]

/-- Helper: `stationaryProj π * Q = stationaryProj π` for any permutation matrix `Q`. -/
private lemma stationaryProj_mul_uniformDist (ψ : Equiv.Perm S) :
    stationaryProj (uniformDist S) * ψ.permMatrix ℝ = stationaryProj (uniformDist S) := by
  ext x y
  simp [mul_permMatrix_apply, stationaryProj_apply, uniformDist_apply]

variable [Nonempty S]

/-- Right multiplication by any permutation matrix preserves the uniform-weighted KL divergence. -/
theorem weightedKLDiv_uniformDist_eq_mul_permMatrix (ψ : Equiv.Perm S) {M N : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N) :
    weightedKLDiv (uniformDist S) M N =
      weightedKLDiv (uniformDist S) (M * ψ.permMatrix ℝ) (N * ψ.permMatrix ℝ) := by
  refine weightedKLDiv_eq_of_edge_bij_aux fullSupportProbDist_uniformDist hM hN
    (isStochasticMatrix_mul_permMatrix ψ hM) (isStochasticMatrix_mul_permMatrix ψ hN)
    (Equiv.prodCongr (Equiv.refl S) ψ) ?_ ?_
  · intro p; simp [mul_permMatrix_apply]
  · intro p; simp [mul_permMatrix_apply]

/-- Left multiplication by any permutation matrix preserves the uniform-weighted KL divergence. -/
theorem weightedKLDiv_uniformDist_eq_permMatrix_mul (ψ : Equiv.Perm S) {M N : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) (hN : IsStochasticMatrix N) :
    weightedKLDiv (uniformDist S) M N =
      weightedKLDiv (uniformDist S) (ψ.permMatrix ℝ * M) (ψ.permMatrix ℝ * N) := by
  refine weightedKLDiv_eq_of_edge_bij_aux fullSupportProbDist_uniformDist hM hN
    (isStochasticMatrix_permMatrix_mul ψ hM) (isStochasticMatrix_permMatrix_mul ψ hN)
    (Equiv.prodCongr ψ.symm (Equiv.refl S)) ?_ ?_
  · intro p; simp [permMatrix_mul_apply, uniformDist_apply]
  · intro p; simp [permMatrix_mul_apply, uniformDist_apply]

/-- Proposition 8.1 (`prop:convergegeneral`), one-step contraction measured by $D^\pi_{KL}$:
for discrete uniform $\pi$, stochastic $P$, and any permutation matrix $Q_\psi$,
$D^\pi_{KL}(P \| \Pi) = D^\pi_{KL}(P Q_\psi \| \Pi) = D^\pi_{KL}(Q_\psi P \| \Pi) =
D^\pi_{KL}(Q_\psi P Q_\psi \| \Pi)$. -/
theorem weightedKLDiv_stationaryProj_uniformDist_eq_all (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) :
    weightedKLDiv (uniformDist S) P (stationaryProj (uniformDist S)) =
      weightedKLDiv (uniformDist S) (P * ψ.permMatrix ℝ) (stationaryProj (uniformDist S)) ∧
    weightedKLDiv (uniformDist S) (P * ψ.permMatrix ℝ) (stationaryProj (uniformDist S)) =
      weightedKLDiv (uniformDist S) (ψ.permMatrix ℝ * P) (stationaryProj (uniformDist S)) ∧
    weightedKLDiv (uniformDist S) (ψ.permMatrix ℝ * P) (stationaryProj (uniformDist S)) =
      weightedKLDiv (uniformDist S) (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ)
        (stationaryProj (uniformDist S)) := by
  have hπ := fullSupportProbDist_uniformDist (S := S)
  have hStatProj : IsStochasticMatrix (stationaryProj (uniformDist S)) :=
    ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ by simp [stationaryProj_apply]⟩
  have h1 : weightedKLDiv (uniformDist S) P (stationaryProj (uniformDist S)) =
      weightedKLDiv (uniformDist S) (P * ψ.permMatrix ℝ) (stationaryProj (uniformDist S)) := by
    rw [weightedKLDiv_uniformDist_eq_mul_permMatrix ψ hP hStatProj,
      stationaryProj_mul_uniformDist ψ]
  have h2 : weightedKLDiv (uniformDist S) P (stationaryProj (uniformDist S)) =
      weightedKLDiv (uniformDist S) (ψ.permMatrix ℝ * P) (stationaryProj (uniformDist S)) := by
    rw [weightedKLDiv_uniformDist_eq_permMatrix_mul ψ hP hStatProj,
      mul_stationaryProj_uniformDist ψ]
  have h3 : weightedKLDiv (uniformDist S) (ψ.permMatrix ℝ * P) (stationaryProj (uniformDist S)) =
      weightedKLDiv (uniformDist S) (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ)
        (stationaryProj (uniformDist S)) := by
    rw [weightedKLDiv_uniformDist_eq_mul_permMatrix ψ (isStochasticMatrix_permMatrix_mul ψ hP)
        hStatProj,
      stationaryProj_mul_uniformDist ψ]
  exact ⟨h1, h1.symm.trans h2, h3⟩

/-- Proposition 8.1 (`prop:convergegeneral`), KL-divergence Dobrushin coefficient:
for discrete uniform $\pi$, $P \in \mathcal{S}(\pi)$, and any permutation matrix $Q_\psi$,
$c_{KL}(P) = c_{KL}(P Q_\psi) = c_{KL}(Q_\psi P) = c_{KL}(Q_\psi P Q_\psi)$. -/
theorem klDobrushinCoeff_uniformDist_eq_all (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S)) :
    klDobrushinCoeff (uniformDist S) P =
      klDobrushinCoeff (uniformDist S) (P * ψ.permMatrix ℝ) ∧
    klDobrushinCoeff (uniformDist S) (P * ψ.permMatrix ℝ) =
      klDobrushinCoeff (uniformDist S) (ψ.permMatrix ℝ * P) ∧
    klDobrushinCoeff (uniformDist S) (ψ.permMatrix ℝ * P) =
      klDobrushinCoeff (uniformDist S) (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ) := by
  have hπ := fullSupportProbDist_uniformDist (S := S)
  set Q := ψ.permMatrix ℝ
  set Qinv := (ψ⁻¹).permMatrix ℝ
  have hQst : IsStochasticMatrix Q := isStochasticMatrix_permMatrix ψ
  have hQstat : IsStationaryMeasure Q (uniformDist S) :=
    isStationaryMeasure_permMatrix_uniformDist ψ
  have hQinv_st : IsStochasticMatrix Qinv := isStochasticMatrix_permMatrix ψ⁻¹
  have hQinv_stat : IsStationaryMeasure Qinv (uniformDist S) :=
    isStationaryMeasure_permMatrix_uniformDist ψ⁻¹
  have hQQinv : Q * Qinv = 1 := by
    rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]
  have hQinvQ : Qinv * Q = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hQle : klDobrushinCoeff (uniformDist S) Q ≤ 1 := klDobrushinCoeff_le_one hπ hQst
  have hQinv_le : klDobrushinCoeff (uniformDist S) Qinv ≤ 1 := klDobrushinCoeff_le_one hπ hQinv_st
  have hright : ∀ A : Matrix S S ℝ, IsStochasticMatrix A → IsStationaryMeasure A (uniformDist S) →
      klDobrushinCoeff (uniformDist S) A = klDobrushinCoeff (uniformDist S) (A * Q) := by
    intro A hA hAstat
    apply le_antisymm
    · calc klDobrushinCoeff (uniformDist S) A
          = klDobrushinCoeff (uniformDist S) (A * Q * Qinv) := by
              rw [Matrix.mul_assoc, hQQinv, Matrix.mul_one]
        _ ≤ klDobrushinCoeff (uniformDist S) (A * Q) * klDobrushinCoeff (uniformDist S) Qinv :=
            klDobrushinCoeff_mul_le hπ (IsStochasticMatrix.mul hA hQst)
              (IsStationaryMeasure.mul hAstat hQstat) hQinv_st
        _ ≤ klDobrushinCoeff (uniformDist S) (A * Q) * 1 :=
            mul_le_mul_of_nonneg_left hQinv_le (klDobrushinCoeff_nonneg (uniformDist S) (A * Q))
        _ = klDobrushinCoeff (uniformDist S) (A * Q) := mul_one _
    · calc klDobrushinCoeff (uniformDist S) (A * Q)
          ≤ klDobrushinCoeff (uniformDist S) A * klDobrushinCoeff (uniformDist S) Q :=
            klDobrushinCoeff_mul_le hπ hA hAstat hQst
        _ ≤ klDobrushinCoeff (uniformDist S) A * 1 :=
            mul_le_mul_of_nonneg_left hQle (klDobrushinCoeff_nonneg (uniformDist S) A)
        _ = klDobrushinCoeff (uniformDist S) A := mul_one _
  have hleft : klDobrushinCoeff (uniformDist S) P = klDobrushinCoeff (uniformDist S) (Q * P) := by
    apply le_antisymm
    · calc klDobrushinCoeff (uniformDist S) P
          = klDobrushinCoeff (uniformDist S) (Qinv * (Q * P)) := by
              rw [← Matrix.mul_assoc, hQinvQ, Matrix.one_mul]
        _ ≤ klDobrushinCoeff (uniformDist S) Qinv * klDobrushinCoeff (uniformDist S) (Q * P) :=
            klDobrushinCoeff_mul_le hπ hQinv_st hQinv_stat (IsStochasticMatrix.mul hQst hP)
        _ ≤ 1 * klDobrushinCoeff (uniformDist S) (Q * P) :=
            mul_le_mul_of_nonneg_right hQinv_le (klDobrushinCoeff_nonneg (uniformDist S) (Q * P))
        _ = klDobrushinCoeff (uniformDist S) (Q * P) := one_mul _
    · calc klDobrushinCoeff (uniformDist S) (Q * P)
          ≤ klDobrushinCoeff (uniformDist S) Q * klDobrushinCoeff (uniformDist S) P :=
            klDobrushinCoeff_mul_le hπ hQst hQstat hP
        _ ≤ 1 * klDobrushinCoeff (uniformDist S) P :=
            mul_le_mul_of_nonneg_right hQle (klDobrushinCoeff_nonneg (uniformDist S) P)
        _ = klDobrushinCoeff (uniformDist S) P := one_mul _
  have h1 := hright P hP hPstat
  have h3 := hright (Q * P) (IsStochasticMatrix.mul hQst hP)
    (IsStationaryMeasure.mul hQstat hPstat)
  exact ⟨h1, h1.symm.trans hleft, h3⟩

/-- Proposition 8.2 (`prop:converge2general`), Pythagorean identity under discrete uniform $\pi$:
for $P \in \mathcal{S}(\pi)$ and any permutation matrix $Q_\psi$,
$D^\pi_{KL}(\overline{P}(Q_\psi) \| \Pi) \le D^\pi_{KL}(P \| \overline{P}(Q_\psi)) +
D^\pi_{KL}(\overline{P}(Q_\psi) \| \Pi) = D^\pi_{KL}(P \| \Pi)$,
with equality iff $\overline{P}(Q_\psi) = P$. -/
theorem weightedKLDiv_permutedMixture_stationaryProj_pythagorean_uniformDist
    (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S)) :
    weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P)
        (stationaryProj (uniformDist S)) ≤
      weightedKLDiv (uniformDist S) P (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P) +
      weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P)
        (stationaryProj (uniformDist S)) ∧
    weightedKLDiv (uniformDist S) P (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P) +
      weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P)
        (stationaryProj (uniformDist S)) =
      weightedKLDiv (uniformDist S) P (stationaryProj (uniformDist S)) ∧
    (weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P)
        (stationaryProj (uniformDist S)) =
      weightedKLDiv (uniformDist S) P (stationaryProj (uniformDist S)) ↔
        permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P = P) := by
  have hπ := fullSupportProbDist_uniformDist (S := S)
  set π := uniformDist S
  set Q := ψ.permMatrix ℝ
  set M := permutedMixture π Q P
  have hMst : IsStochasticMatrix M :=
    isStochasticMatrix_permutedMixture_uniformDist ψ hP hPstat
  have hStatProj : IsStochasticMatrix (stationaryProj π) :=
    ⟨fun _ y ↦ hπ.nonneg y, fun _ ↦ by simp [stationaryProj_apply, hπ.sum_eq_one]⟩
  have hP_ac_M : ∀ x y : S, M x y = 0 → P x y = 0 := by
    intro x y h0
    have hMxy : M x y = (1 / 2 : ℝ) * (P x y + P (ψ.symm y) (ψ x)) := by
      simp only [M, Q, π, permutedMixture_apply,
        permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply]
    rw [hMxy] at h0
    have h1 := hP.nonneg x y
    have h2 := hP.nonneg (ψ.symm y) (ψ x)
    linarith
  have hP_ac_Pi : ∀ x y : S, stationaryProj π x y = 0 → P x y = 0 := fun _ y h0 ↦ by
    rw [stationaryProj_apply] at h0
    exact absurd h0 (hπ.ne_zero y)
  have hM_ac_Pi : ∀ x y : S, stationaryProj π x y = 0 → M x y = 0 := fun _ y h0 ↦ by
    rw [stationaryProj_apply] at h0
    exact absurd h0 (hπ.ne_zero y)
  have hpyth : weightedKLDiv π P M + weightedKLDiv π M (stationaryProj π) =
      weightedKLDiv π P (stationaryProj π) := by
    rw [weightedKLDiv_eq_ofReal_sum hπ hP hMst hP_ac_M,
      weightedKLDiv_eq_ofReal_sum hπ hMst hStatProj hM_ac_Pi,
      weightedKLDiv_eq_ofReal_sum hπ hP hStatProj hP_ac_Pi,
      ← ENNReal.ofReal_add (weightedKLDiv_sum_nonneg_aux hπ hP hMst hP_ac_M)
        (weightedKLDiv_sum_nonneg_aux hπ hMst hStatProj hM_ac_Pi)]
    congr 1
    have hsplit : ∑ x : S, π x * ∑ y : S, P x y * Real.log (P x y / stationaryProj π x y) =
        (∑ x : S, π x * ∑ y : S, P x y * Real.log (P x y / M x y)) +
        (∑ x : S, π x * ∑ y : S, P x y * Real.log (M x y / stationaryProj π x y)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_add, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hP0 : P x y = 0
      · simp [hP0]
      · have hPpos : 0 < P x y := lt_of_le_of_ne (hP.nonneg x y) (Ne.symm hP0)
        have hMne : M x y ≠ 0 := fun h ↦ hP0 (hP_ac_M x y h)
        have hMpos : 0 < M x y := lt_of_le_of_ne (hMst.nonneg x y) (Ne.symm hMne)
        have hPi_pos : 0 < stationaryProj π x y := by rw [stationaryProj_apply]; exact hπ.pos y
        have hratio : P x y / stationaryProj π x y =
            (P x y / M x y) * (M x y / stationaryProj π x y) := by
          field_simp [hMne, hPi_pos.ne']
        rw [hratio, Real.log_mul (div_pos hPpos hMpos).ne' (div_pos hMpos hPi_pos).ne']
        ring
    rw [hsplit]
    congr 1
    have hconj_sum :
        ∑ x : S, π x * ∑ y : S,
          (Q * weightedAdjoint π P * Q) x y * Real.log (M x y / stationaryProj π x y) =
        ∑ x : S, π x * ∑ y : S, P x y * Real.log (M x y / stationaryProj π x y) := by
      have hprod : ∀ A : Matrix S S ℝ,
          ∑ x : S, π x * ∑ y : S, A x y * Real.log (M x y / stationaryProj π x y) =
          ∑ p : S × S,
            π p.1 * (A p.1 p.2 * Real.log (M p.1 p.2 / stationaryProj π p.1 p.2)) := by
        intro A
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ ↦ mul_sum ..
      rw [hprod (Q * weightedAdjoint π P * Q), hprod P]
      rw [← Equiv.sum_comp (permEdgeInvolution ψ)
        (fun p : S × S ↦ π p.1 * (P p.1 p.2 * Real.log (M p.1 p.2 / stationaryProj π p.1 p.2)))]
      refine sum_congr rfl fun p _ ↦ ?_
      simp only [permEdgeInvolution_apply, M, Q, π]
      rw [permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply,
        permutedMixture_uniformDist_permEdgeInvolution ψ P p.1 p.2]
      simp only [stationaryProj_apply, uniformDist_apply]
    have havg :
        ∑ x : S, π x * ∑ y : S, M x y * Real.log (M x y / stationaryProj π x y) =
        (1 / 2 : ℝ) * (∑ x : S, π x * ∑ y : S, P x y * Real.log (M x y / stationaryProj π x y)) +
        (1 / 2 : ℝ) * (∑ x : S, π x * ∑ y : S,
          (Q * weightedAdjoint π P * Q) x y * Real.log (M x y / stationaryProj π x y)) := by
      rw [← mul_add, ← sum_add_distrib, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [← mul_add, ← sum_add_distrib, ← mul_assoc, mul_comm (1 / 2 : ℝ) (π x), mul_assoc,
        mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun y _ ↦ ?_
      have hMxy : M x y = (1 / 2 : ℝ) * (P x y + (Q * weightedAdjoint π P * Q) x y) :=
        permutedMixture_apply π Q P x y
      rw [hMxy]
      ring
    rw [havg, hconj_sum]
    ring
  refine ⟨le_add_self, hpyth, ?_⟩
  rw [← hpyth]
  have hfin : weightedKLDiv π M (stationaryProj π) ≠ ⊤ :=
    weightedKLDiv_stationaryProj_ne_top hπ hMst
  constructor
  · intro heq
    have h0 : weightedKLDiv π P M = 0 :=
      (ENNReal.add_left_inj hfin).mp (by simpa [zero_add] using heq.symm)
    exact ((weightedKLDiv_eq_zero_iff hπ hP hMst).mp h0).symm
  · intro hMeq
    rw [hMeq, (weightedKLDiv_eq_zero_iff hπ hP hP).mpr rfl, zero_add]

/-- Consequence of Proposition 8.2 (`prop:converge2general`):
$D^\pi_{KL}(\overline{P}(Q_\psi) \| \Pi) \le D^\pi_{KL}(P \| \Pi)$. -/
theorem weightedKLDiv_permutedMixture_le_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S)) :
    weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P)
        (stationaryProj (uniformDist S)) ≤
      weightedKLDiv (uniformDist S) P (stationaryProj (uniformDist S)) := by
  have h := weightedKLDiv_permutedMixture_stationaryProj_pythagorean_uniformDist ψ hP hPstat
  exact h.1.trans_eq h.2.1

/-- Proposition 8.2 (`prop:converge2general`), Dobrushin monotonicity for uniformly reversible $P$:
$c_{KL}(\overline{P}(Q_\psi)) \le c_{KL}(P)$ for any permutation $\psi$. -/
theorem klDobrushinCoeff_permutedMixture_le_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hrev : IsReversibleMeasure P (uniformDist S)) :
    klDobrushinCoeff (uniformDist S) (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P) ≤
      klDobrushinCoeff (uniformDist S) P := by
  have hπ := fullSupportProbDist_uniformDist (S := S)
  have hPstat : IsStationaryMeasure P (uniformDist S) := hrev.isStationaryMeasure hP
  have hQPQ_st : IsStochasticMatrix (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ) :=
    isStochasticMatrix_permMatrix_mul_permMatrix ψ hP
  have hPadj : weightedAdjoint (uniformDist S) P = P :=
    (isReversibleMeasure_iff_weightedAdjoint_eq hπ.pos P).mp hrev
  have hmix : permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P =
      (1 / 2 : ℝ) • P + (1 - (1 / 2 : ℝ)) • (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ) := by
    rw [permutedMixture_def, hPadj, smul_add]
    norm_num
  have hconv := klDobrushinCoeff_convex_le hπ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hP hQPQ_st
  rw [← hmix] at hconv
  have hEq := klDobrushinCoeff_uniformDist_eq_all ψ hP hPstat
  have hQPQ_eq : klDobrushinCoeff (uniformDist S) (ψ.permMatrix ℝ * P * ψ.permMatrix ℝ) =
      klDobrushinCoeff (uniformDist S) P :=
    (hEq.1.trans (hEq.2.1.trans hEq.2.2)).symm
  rw [hQPQ_eq] at hconv
  linarith

end Proposition71And72

section Corollary71AndTuning

variable {S : Type*} [Fintype S]

/-- General convex-family mixture $\alpha P + (1 - \alpha) Q P^* Q$ considered in Corollary 8.1
(`cor:optimal1/2general`). -/
noncomputable def generalPermMix (π : S → ℝ) (Q P : Matrix S S ℝ) (α : ℝ) : Matrix S S ℝ :=
  α • P + (1 - α) • (Q * weightedAdjoint π P * Q)

lemma generalPermMix_def (π : S → ℝ) (Q P : Matrix S S ℝ) (α : ℝ) :
    generalPermMix π Q P α = α • P + (1 - α) • (Q * weightedAdjoint π P * Q) := by rfl

@[simp]
lemma generalPermMix_apply (π : S → ℝ) (Q P : Matrix S S ℝ) (α : ℝ) (x y : S) :
    generalPermMix π Q P α x y =
      α * P x y + (1 - α) * (Q * weightedAdjoint π P * Q) x y := by
  simp [generalPermMix_def]

/-- At $\alpha = 1/2$, `generalPermMix` coincides with `permutedMixture`. -/
theorem generalPermMix_half_eq_permutedMixture (π : S → ℝ) (Q P : Matrix S S ℝ) :
    generalPermMix π Q P (1 / 2 : ℝ) = permutedMixture π Q P := by
  rw [generalPermMix_def, permutedMixture_def, smul_add]
  norm_num

variable [Nonempty S] [DecidableEq S]

/-- For every $\alpha \in \mathbb{R}$ and any permutation $\psi$, applying
$\overline{\cdot}(Q_\psi)$ to $\alpha P + (1 - \alpha) Q_\psi P^* Q_\psi$ recovers
$\overline{P}(Q_\psi)$. -/
theorem permutedMixture_generalPermMix_uniformDist (ψ : Equiv.Perm S) (P : Matrix S S ℝ) (α : ℝ) :
    permutedMixture (uniformDist S) (ψ.permMatrix ℝ)
        (generalPermMix (uniformDist S) (ψ.permMatrix ℝ) P α) =
      permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P := by
  ext x y
  rw [permutedMixture_apply, permutedMixture_apply,
    permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply,
    permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply,
    generalPermMix_apply, generalPermMix_apply,
    permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply,
    permMatrix_mul_weightedAdjoint_mul_permMatrix_uniformDist_apply]
  simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  ring

/-- For $\alpha \in [0, 1]$ and $P \in \mathcal{S}(\pi)$, `generalPermMix` is row-stochastic. -/
theorem isStochasticMatrix_generalPermMix_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    {α : ℝ} (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S))
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsStochasticMatrix (generalPermMix (uniformDist S) (ψ.permMatrix ℝ) P α) := by
  have hπ := fullSupportProbDist_uniformDist (S := S)
  have hQPstarQ : IsStochasticMatrix
      (ψ.permMatrix ℝ * weightedAdjoint (uniformDist S) P * ψ.permMatrix ℝ) :=
    isStochasticMatrix_permMatrix_mul_permMatrix ψ
      (isStochasticMatrix_weightedAdjoint hP hPstat hπ.pos)
  rw [generalPermMix_def]
  exact isStochasticMatrix_convex hα.1 hα.2 hP hQPstarQ

/-- For $\alpha \in \mathbb{R}$ and $P \in \mathcal{S}(\pi)$, `generalPermMix` preserves the
discrete uniform distribution. -/
theorem isStationaryMeasure_generalPermMix_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S)) (α : ℝ) :
    IsStationaryMeasure (generalPermMix (uniformDist S) (ψ.permMatrix ℝ) P α) (uniformDist S) := by
  have hπ := fullSupportProbDist_uniformDist (S := S)
  have hQPstarQ : IsStationaryMeasure
      (ψ.permMatrix ℝ * weightedAdjoint (uniformDist S) P * ψ.permMatrix ℝ) (uniformDist S) :=
    isStationaryMeasure_permMatrix_mul_permMatrix_uniformDist ψ
      (isStationaryMeasure_weightedAdjoint hP hπ.ne_zero)
  rw [isStationaryMeasure_iff] at hPstat hQPstarQ ⊢
  rw [generalPermMix_def, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_smul,
    hPstat, hQPstarQ]
  ext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Corollary 8.1 (`cor:optimal1/2general`): for discrete uniform $\pi$, $P \in \mathcal{S}(\pi)$,
any permutation $\psi$, and $\alpha \in [0, 1]$,
$D^\pi_{KL}(\overline{P}(Q_\psi) \| \Pi) \le
D^\pi_{KL}(\alpha P + (1 - \alpha) Q_\psi P^* Q_\psi \| \Pi)$. -/
theorem weightedKLDiv_permutedMixture_le_generalPermMix_uniformDist (ψ : Equiv.Perm S)
    {P : Matrix S S ℝ} {α : ℝ} (hP : IsStochasticMatrix P)
    (hPstat : IsStationaryMeasure P (uniformDist S)) (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P)
        (stationaryProj (uniformDist S)) ≤
      weightedKLDiv (uniformDist S) (generalPermMix (uniformDist S) (ψ.permMatrix ℝ) P α)
        (stationaryProj (uniformDist S)) := by
  have hst := isStochasticMatrix_generalPermMix_uniformDist ψ hP hPstat hα
  have hstat := isStationaryMeasure_generalPermMix_uniformDist ψ hP hPstat α
  have hle := weightedKLDiv_permutedMixture_le_uniformDist ψ hst hstat
  rwa [permutedMixture_generalPermMix_uniformDist ψ P α] at hle

/-- Corollary 8.1 (`cor:optimal1/2general`), minimum attainment at $\alpha = 1/2$:
$\min_{\alpha \in [0, 1]} D^\pi_{KL}(\alpha P + (1 - \alpha) Q_\psi P^* Q_\psi \| \Pi) =
D^\pi_{KL}(\overline{P}(Q_\psi) \| \Pi)$. -/
theorem isLeast_weightedKLDiv_generalPermMix_uniformDist (ψ : Equiv.Perm S) {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S)) :
    IsLeast
      ((fun α : ℝ ↦ weightedKLDiv (uniformDist S)
          (generalPermMix (uniformDist S) (ψ.permMatrix ℝ) P α)
          (stationaryProj (uniformDist S))) '' Set.Icc (0 : ℝ) 1)
      (weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ.permMatrix ℝ) P)
        (stationaryProj (uniformDist S))) := by
  refine ⟨⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩, ?_⟩
  · dsimp only
    rw [generalPermMix_half_eq_permutedMixture]
  · rintro _ ⟨α, hα, rfl⟩
    exact weightedKLDiv_permutedMixture_le_generalPermMix_uniformDist ψ hP hPstat hα

/-- Pairwise KL-tuning / ELBO equivalence from Proposition 8.2: for any two permutations
$\psi_1, \psi_2 \in \mathrm{Sym}(S)$,
$D^\pi_{KL}(\overline{P}(Q_{\psi_1}) \| \Pi) \le D^\pi_{KL}(\overline{P}(Q_{\psi_2}) \| \Pi)
\iff D^\pi_{KL}(P \| \overline{P}(Q_{\psi_2})) \le D^\pi_{KL}(P \| \overline{P}(Q_{\psi_1}))$. -/
theorem weightedKLDiv_permutedMixture_le_iff_rev_uniformDist (ψ₁ ψ₂ : Equiv.Perm S)
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPstat : IsStationaryMeasure P (uniformDist S)) :
    weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ₁.permMatrix ℝ) P)
        (stationaryProj (uniformDist S)) ≤
      weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ₂.permMatrix ℝ) P)
        (stationaryProj (uniformDist S)) ↔
    weightedKLDiv (uniformDist S) P (permutedMixture (uniformDist S) (ψ₂.permMatrix ℝ) P) ≤
      weightedKLDiv (uniformDist S) P (permutedMixture (uniformDist S) (ψ₁.permMatrix ℝ) P) := by
  have hπ := fullSupportProbDist_uniformDist (S := S)
  set a₁ := weightedKLDiv (uniformDist S) P (permutedMixture (uniformDist S) (ψ₁.permMatrix ℝ) P)
  set b₁ := weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ₁.permMatrix ℝ) P)
    (stationaryProj (uniformDist S))
  set a₂ := weightedKLDiv (uniformDist S) P (permutedMixture (uniformDist S) (ψ₂.permMatrix ℝ) P)
  set b₂ := weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (ψ₂.permMatrix ℝ) P)
    (stationaryProj (uniformDist S))
  set c := weightedKLDiv (uniformDist S) P (stationaryProj (uniformDist S))
  have h1 : a₁ + b₁ = c :=
    (weightedKLDiv_permutedMixture_stationaryProj_pythagorean_uniformDist ψ₁ hP hPstat).2.1
  have h2 : a₂ + b₂ = c :=
    (weightedKLDiv_permutedMixture_stationaryProj_pythagorean_uniformDist ψ₂ hP hPstat).2.1
  have hc : c ≠ ⊤ := weightedKLDiv_stationaryProj_ne_top hπ hP
  have ha₁ : a₁ ≠ ⊤ := ne_top_of_le_ne_top hc (le_self_add.trans_eq h1)
  have hb₁ : b₁ ≠ ⊤ := ne_top_of_le_ne_top hc (le_add_self.trans_eq h1)
  have ha₂ : a₂ ≠ ⊤ := ne_top_of_le_ne_top hc (le_self_add.trans_eq h2)
  have hb₂ : b₂ ≠ ⊤ := ne_top_of_le_ne_top hc (le_add_self.trans_eq h2)
  have hr1 : a₁.toReal + b₁.toReal = c.toReal := by
    rw [← ENNReal.toReal_add ha₁ hb₁, h1]
  have hr2 : a₂.toReal + b₂.toReal = c.toReal := by
    rw [← ENNReal.toReal_add ha₂ hb₂, h2]
  rw [← ENNReal.toReal_le_toReal hb₁ hb₂, ← ENNReal.toReal_le_toReal ha₂ ha₁]
  constructor <;> intro h <;> linarith

/-- Tuning/ELBO identity (Section 8): minimizing $D^\pi_{KL}(\overline{P}(Q_\psi) \| \Pi)$ over
$\psi \in \mathrm{Sym}(S)$ is equivalent to maximizing
$D^\pi_{KL}(P \| \overline{P}(Q_\psi))$ over $\psi \in \mathrm{Sym}(S)$. -/
theorem argmin_weightedKLDiv_permutedMixture_eq_argmax_uniformDist {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPstat : IsStationaryMeasure P (uniformDist S)) :
    {ψ : Equiv.Perm S |
      IsMinOn (fun σ : Equiv.Perm S ↦
        weightedKLDiv (uniformDist S) (permutedMixture (uniformDist S) (σ.permMatrix ℝ) P)
          (stationaryProj (uniformDist S))) Set.univ ψ} =
    {ψ : Equiv.Perm S |
      IsMaxOn (fun σ : Equiv.Perm S ↦
        weightedKLDiv (uniformDist S) P
          (permutedMixture (uniformDist S) (σ.permMatrix ℝ) P)) Set.univ ψ} := by
  ext ψ
  simp only [Set.mem_ofPred_eq, isMinOn_univ_iff, isMaxOn_univ_iff]
  refine forall_congr' fun σ ↦ ?_
  exact weightedKLDiv_permutedMixture_le_iff_rev_uniformDist ψ σ hP hPstat

end Corollary71AndTuning

end Papers.arxiv_2411_08295
