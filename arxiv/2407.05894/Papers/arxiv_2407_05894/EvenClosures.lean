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

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Even and Extended Even Gramian Moment Closures

This module formalizes Section 5 (Even Gramian Closure), Section 6 (Extended Even Gramian
Closure), and the even-order summary properties of Section 7.5 (`PaperGramianClosure.tex`,
lines 469–929 and 1121–1146) of Eda Yilmaz, Georgii Oblapenko, and Manuel Torrilhon, *On
Nonlinear Closures for Moment Equations Based on Orthogonal Polynomials* (`arXiv:2407.05894`),
under standard Lean axioms:

1. **Even Gramian closure (`evenGramianClosure`)**: bilinear definition
   $u_{2n+1} = u_{n+1,2n}^T G_{n-1}^{-1} u_{n,2n-1}$, equivalence with $\sigma_{n,n+1} = 0$ and
   $\int_{\mathbb{R}} p_n(c) c^{n+1} f(c)\,dc = 0$, $C^\infty$ smoothness on
   $\{u \mid \mathrm{IsUnit}(G_{n-1})\}$ and $\mathcal{R}$, explicit $M = 2, 4, 6$ formulas,
   characteristic polynomial $\mathcal{P}_{2n+1}^{(\mathrm{G})} = p_n p_{n+1}$, strict
   hyperbolicity for all $n \in \mathbb{N}$, density/temperature scaling invariance together with
   Galilean residual $(n + 1)\sigma_{n,n} > 0$, equilibrium preservation for even densities and
   centered Maxwellians ($v = 0$), and failure on shifted Maxwellians ($v \ne 0$), including
   $20 \ne 26$ at $M = 4$, $(1, 1, 1)$.
2. **Extended even Gramian closure (`extendedEvenGramianClosure`)**: family
   $u_{2n+1} = u_{n+1,2n}^T G_{n-1}^{-1} u_{n,2n-1} + \chi (\sigma_{n,n}/\sigma_{n-1,n-1})
   \sigma_{n-1,n}$, reduction to `evenGramianClosure` at $\chi = 0$, integral closure equivalence,
   $C^\infty$ smoothness on $\{u \mid \mathrm{IsUnit}(G_{n-1}) \wedge \mathrm{IsUnit}(G_{n-2})\}$,
   explicit $M = 2, 4, 6$ formulas, characteristic polynomial
   $\mathcal{P}_{2n+1}^{(\mathrm{ext})} = p_n(p_{n+1} - \chi (\sigma_{n,n}/\sigma_{n-1,n-1})
   p_{n-1})$, strict hyperbolicity for $\chi > -1$ with sharpness at $\chi = -1$, unique gauge
   invariance and full Gaussian equilibrium preservation iff $\chi = \frac{n+1}{n}$, and joint
   `IsStructurePreserving` with a concrete shifted-Maxwellian witness at $M = 4$.

## Main declarations

* `Papers.arxiv_2407_05894.evenGramianClosure`, `eq_evenGramianClosure_iff_sigmaSuper_eq_zero`,
  `eq_evenGramianClosure_iff_integral_eq_zero`, `isMomentClosure_evenGramianClosure`,
  `evenGramianClosure_two`, `evenGramianClosure_three`, `closureCharPoly_evenGramianClosure`,
  `isStrictlyHyperbolic_evenGramianClosure`, `not_isGaugeInvariantClosure_evenGramianClosure`,
  `isCenteredGaussianEquilibriumPreserving_evenGramianClosure`,
  `not_isGaussianEquilibriumPreserving_evenGramianClosure`.
* `Papers.arxiv_2407_05894.extendedEvenGramianClosure`, `extendedEvenGramianClosure_zero_chi`,
  `eq_extendedEvenGramianClosure_iff_sigmaSuper`, `eq_extendedEvenGramianClosure_iff_integral`,
  `isMomentClosure_extendedEvenGramianClosure`, `extendedEvenGramianClosure_two`,
  `extendedEvenGramianClosure_three`, `closureCharPoly_extendedEvenGramianClosure`,
  `isStrictlyHyperbolic_extendedEvenGramianClosure`,
  `not_isStrictlyHyperbolic_extendedEvenGramianClosure_neg_one`,
  `isGaugeInvariantClosure_extendedEvenGramianClosure`,
  `isGaugeInvariantClosure_extendedEvenGramianClosure_iff`,
  `isGaussianEquilibriumPreserving_extendedEvenGramianClosure`,
  `isGaussianEquilibriumPreserving_extendedEvenGramianClosure_iff`,
  `isStructurePreserving_extendedEvenGramianClosure`.

## Source correspondence

* Section 5 (`\label{eq:closure-relation}`, `\label{eq:gramian-closure}`, Eqs. 513, 526, 631, 641,
  648, Theorem 5.1 `\label{eq:gram-charac}`, Corollary 5.1) & Section 7.5 (Table 1, line 1143):
  `evenGramianClosure` through `evenGramianClosure_two_maxwellian_ne`.
* Section 6 (`\label{eq:closure-relation-ext}`, `\label{eq:gramian-closure-ext}`, Eqs. 687 & 735,
  Theorem 6.1 `\label{eq:gram-charac-ext}`, Corollary 6.1, Theorem 6.2, Theorem 6.3):
  `extendedEvenGramianClosure` to `structurePreserving_witness_extendedEvenGramianClosure_two`.

## Formalization notes

* The unextended even Gramian closure preserves centered Maxwellian equilibria ($v = 0$,
  `isCenteredGaussianEquilibriumPreserving_evenGramianClosure`), whereas for shifted Maxwellians
  ($v \ne 0$) lack of Galilean invariance prevents full Maxwellian preservation
  (`not_isGaussianEquilibriumPreserving_evenGramianClosure`, with $20 \ne 26$ at $M = 4$; see
  `README.md`).
-/

public section

open MeasureTheory ProbabilityTheory Polynomial Set Filter
open scoped Matrix Topology NNReal ENNReal

namespace Papers.arxiv_2407_05894

/-! ### Part 1: Shared Moment-Gradient, Polynomial-Derivative, and Symmetry Helpers -/

/-- Characteristic polynomial of any moment closure expressed via `momentGradPoly` on `u`. -/
theorem closureCharPoly_eq_X_pow_sub_momentGradPoly {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) :
    closureCharPoly C u = Polynomial.X ^ (M + 1) - momentGradPoly C u := by
  rw [closureCharPoly_def, momentGradPoly_def]; simp only [closurePartial_def]

/-- Moment-gradient representation $\mathcal{P}_{M+1}(X; u) =
(1, \dots, X^{M+1}) \cdot \mathrm{grad}_{M+1}(w_{M+1} - \mathcal{C}(w_0, \dots, w_M))$. -/
theorem closureCharPoly_eq_momentGradPoly_sub {M : ℕ} {C : (Fin (M + 1) → ℝ) → ℝ}
    {u : Fin (M + 1) → ℝ} (hC : DifferentiableAt ℝ C u) (w_last : ℝ) :
    closureCharPoly C u = momentGradPoly
      (fun w : Fin (M + 2) → ℝ ↦ w (Fin.last (M + 1)) - C (Fin.init w))
      (Fin.snoc u w_last) := by
  let w : Fin (M + 2) → ℝ := Fin.snoc u w_last
  let initCLM : (Fin (M + 2) → ℝ) →L[ℝ] (Fin (M + 1) → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin (M + 1) ↦ ContinuousLinearMap.proj i.castSucc
  have hu : initCLM w = u := by ext i; simp [w, initCLM]
  have hC' : HasFDerivAt C (fderiv ℝ C u) (initCLM w) := by rw [hu]; exact hC.hasFDerivAt
  have hcomp : HasFDerivAt (fun w' : Fin (M + 2) → ℝ ↦ C (Fin.init w'))
      ((fderiv ℝ C u).comp initCLM) w := hC'.comp w initCLM.hasFDerivAt
  have hlast : DifferentiableAt ℝ (fun w' : Fin (M + 2) → ℝ ↦ w' (Fin.last (M + 1))) w :=
    (contDiff_apply (n := (⊤ : ℕ∞)) ℝ (fun _ : Fin (M + 2) ↦ ℝ)
      (Fin.last (M + 1))).contDiffAt.differentiableAt (by simp)
  rw [momentGradPoly_sub hlast hcomp.differentiableAt, momentGradPoly_coord w (Fin.last (M + 1)),
    Fin.val_last, closureCharPoly_eq_X_pow_sub_momentGradPoly]
  congr 1; apply Polynomial.funext; intro c
  rw [eval_momentGradPoly_eq_fderiv, eval_momentGradPoly_eq_fderiv, hcomp.fderiv,
    ContinuousLinearMap.comp_apply]; rfl

private lemma contDiff_det_gramianSubmatrix {N m : ℕ} (hm : 2 * m ≤ N + 2) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin (N + 1) → ℝ ↦ (gramianSubmatrix u m hm).det) := by
  have hprod : ∀ (s : Finset (Fin m)) (f : Fin m → (Fin (N + 1) → ℝ) → ℝ),
      (∀ i ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f i)) → ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ ∏ i ∈ s, f i u) := by
    intro s f hf; classical induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert a s has ih =>
      rw [funext fun _ ↦ Finset.prod_insert has]; exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  rw [show (fun u : Fin (N + 1) → ℝ ↦ (gramianSubmatrix u m hm).det) = fun u ↦
      ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin m, gramianSubmatrix u m hm (σ i) i by ext; simp [Matrix.det_apply']]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (hprod Finset.univ _ fun i _ ↦ ?_)
  simp only [gramianSubmatrix_apply]
  exact contDiff_apply ℝ (fun _ : Fin (N + 1) ↦ ℝ) ⟨(σ i : ℕ) + (i : ℕ), by omega⟩

/-- Openness of the locus where `gramianSubmatrix u m hm` is invertible. -/
theorem isOpen_isUnit_gramianSubmatrix {N : ℕ} (m : ℕ) (hm : 2 * m ≤ N + 2) :
    IsOpen {u : Fin (N + 1) → ℝ | IsUnit (gramianSubmatrix u m hm)} := by
  have heq : {u : Fin (N + 1) → ℝ | IsUnit (gramianSubmatrix u m hm)} =
      (fun u : Fin (N + 1) → ℝ ↦ (gramianSubmatrix u m hm).det) ⁻¹' {0}ᶜ := by
    ext u; simp [Matrix.isUnit_iff_isUnit_det]
  rw [heq]; exact isOpen_compl_singleton.preimage (contDiff_det_gramianSubmatrix hm).continuous

private lemma closedMomentFunctional_X_pow_eq_snoc {M : ℕ} (C : (Fin (M + 1) → ℝ) → ℝ)
    (u : Fin (M + 1) → ℝ) {j : ℕ} (hj : j ≤ M + 1) :
    closedMomentFunctional C u (Polynomial.X ^ j) =
      (Fin.snoc u (C u) : Fin (M + 2) → ℝ) ⟨j, by omega⟩ := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · rw [closedMomentFunctional_X_pow_eq,
      show (⟨M + 1, by omega⟩ : Fin (M + 2)) = Fin.last (M + 1) from Fin.ext rfl]; simp
  · rw [closedMomentFunctional_X_pow_lt C u hlt,
      show (⟨j, by omega⟩ : Fin (M + 2)) = (⟨j, hlt⟩ : Fin (M + 1)).castSucc from Fin.ext rfl,
      Fin.snoc_castSucc]

private lemma degree_sum_C_mul_X_pow_lt (k : ℕ) (v : Fin k → ℝ) :
    (∑ i : Fin k, Polynomial.C (v i) * Polynomial.X ^ (i : ℕ)).degree < (k : WithBot ℕ) := by
  rcases eq_or_ne k 0 with rfl | _
  · simp
  · refine (Polynomial.degree_sum_le Finset.univ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe k)).mpr fun i _ ↦
        (Polynomial.degree_C_mul_X_pow_le (i : ℕ) (v i)).trans_lt (Nat.cast_lt.mpr i.isLt))

private lemma degree_derivative_lt_of_degree_lt {r : ℝ[X]} {m : ℕ}
    (hr : r.degree < ((m + 1 : ℕ) : WithBot ℕ)) :
    (Polynomial.derivative r).degree < (m : WithBot ℕ) := by
  by_cases hd : Polynomial.derivative r = 0
  · rw [hd, Polynomial.degree_zero]; exact WithBot.bot_lt_coe m
  · have hr0 : r ≠ 0 := fun h ↦ hd (by simp [h])
    have hdeg : r.natDegree < m + 1 :=
      WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hr0).symm.trans_lt hr)
    have hr_nd : r.natDegree ≠ 0 := fun h0 ↦ hd (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp)
    have hlt := Polynomial.natDegree_derivative_lt hr_nd
    exact Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega))

private lemma degree_X_mul_derivative_lt_of_degree_lt {q : ℝ[X]} {m : ℕ}
    (hq : q.degree < (m : WithBot ℕ)) :
    (Polynomial.X * Polynomial.derivative q).degree < (m : WithBot ℕ) := by
  by_cases hd : Polynomial.derivative q = 0
  · simp [hd]
  · have hq0 : q ≠ 0 := fun h ↦ hd (by simp [h])
    have hdeg : q.natDegree < m :=
      WithBot.coe_lt_coe.mp ((Polynomial.degree_eq_natDegree hq0).symm.trans_lt hq)
    have hq_nd : q.natDegree ≠ 0 := fun h0 ↦ hd (by
      rw [Polynomial.eq_C_of_natDegree_eq_zero h0]; simp)
    have hlt := Polynomial.natDegree_derivative_lt hq_nd
    rw [Polynomial.degree_mul, Polynomial.degree_X, Polynomial.degree_eq_natDegree hd]
    exact_mod_cast (by omega : 1 + (Polynomial.derivative q).natDegree < m)

private lemma apply_gramianOrthPoly_mul_derivative_succ {N : ℕ} {w : Fin (N + 1) → ℝ} {k : ℕ}
    (hk : 2 * k + 1 ≤ N) (hG : IsUnit (gramianSubmatrix w k (by omega)))
    (L : ℝ[X] →ₗ[ℝ] ℝ) (hL : ∀ j (hj : j ≤ 2 * k), L (Polynomial.X ^ j) = w ⟨j, by omega⟩) :
    L (gramianOrthPoly w k (by omega) *
        Polynomial.derivative (gramianOrthPoly w (k + 1) (by omega))) =
      ((k : ℝ) + 1) * sigmaDiag w k (by omega) := by
  let pk := gramianOrthPoly w k (by omega); let pk1 := gramianOrthPoly w (k + 1) (by omega)
  let r : ℝ[X] := pk1 - Polynomial.X ^ (k + 1)
  have hr_deg : r.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
    have hdeg : pk1.degree = (Polynomial.X ^ (k + 1) : ℝ[X]).degree := by
      rw [degree_gramianOrthPoly, Polynomial.degree_X_pow]
    have hlc : pk1.leadingCoeff = (Polynomial.X ^ (k + 1) : ℝ[X]).leadingCoeff := by
      rw [(monic_gramianOrthPoly w (k + 1) (by omega)).leadingCoeff,
        (Polynomial.monic_X_pow (k + 1)).leadingCoeff]
    exact (Polynomial.degree_sub_lt_left hdeg (monic_gramianOrthPoly w (k + 1) (by omega)).ne_zero
      hlc).trans_eq (degree_gramianOrthPoly w (k + 1) (by omega))
  have hsplit : Polynomial.derivative pk1 =
      Polynomial.C ((k : ℝ) + 1) * Polynomial.X ^ k + Polynomial.derivative r := by
    rw [show pk1 = Polynomial.X ^ (k + 1) + r by dsimp [r]; ring, map_add,
      Polynomial.derivative_X_pow, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  change L (pk * Polynomial.derivative pk1) = _
  rw [hsplit, mul_add, map_add, show pk * (Polynomial.C ((k : ℝ) + 1) * Polynomial.X ^ k) =
      ((k : ℝ) + 1) • (pk * Polynomial.X ^ k) by rw [Polynomial.smul_eq_C_mul]; ring,
    map_smul, smul_eq_mul, sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow w k (by omega) L hL,
    apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG L (fun j _ ↦ hL j (by omega))
      (degree_derivative_lt_of_degree_lt hr_deg), add_zero]

private lemma apply_gramianOrthPoly_mul_X_mul_derivative_succ {N : ℕ} {w : Fin (N + 1) → ℝ}
    {k : ℕ} (hk : 2 * k + 1 ≤ N) (hG : IsUnit (gramianSubmatrix w k (by omega)))
    (hσ : sigmaDiag w k (by omega) ≠ 0) (L : ℝ[X] →ₗ[ℝ] ℝ)
    (hL : ∀ j (hj : j ≤ 2 * k + 1), L (Polynomial.X ^ j) = w ⟨j, by omega⟩) :
    L (gramianOrthPoly w k (by omega) *
        (Polynomial.X * Polynomial.derivative (gramianOrthPoly w (k + 1) (by omega)))) =
      sigmaSuper w k hk := by
  let pk := gramianOrthPoly w k (by omega)
  let qtilde : ℝ[X] := ∑ i : Fin k, Polynomial.C (((gramianSubmatrix w k (by omega))⁻¹ *ᵥ
    momentSlice w (k + 1) k (by omega)) i) * Polynomial.X ^ (i : ℕ)
  let qk : ℝ[X] := ∑ i : Fin k, Polynomial.C (((gramianSubmatrix w k (by omega))⁻¹ *ᵥ
    momentSlice w k k (by omega)) i) * Polynomial.X ^ (i : ℕ)
  have htilde : Polynomial.X * Polynomial.derivative (tildeOrthPoly w k (by omega)) =
      Polynomial.C ((k : ℝ) + 1) * Polynomial.X ^ (k + 1) -
        Polynomial.X * Polynomial.derivative qtilde := by
    rw [tildeOrthPoly_def, map_sub, Polynomial.derivative_X_pow, Nat.add_sub_cancel, Nat.cast_add,
      Nat.cast_one, mul_sub]; congr 1
    rw [← mul_assoc, mul_comm Polynomial.X _, mul_assoc, ← pow_succ']
  have hpk_der : Polynomial.X * Polynomial.derivative pk =
      Polynomial.C (k : ℝ) * Polynomial.X ^ k - Polynomial.X * Polynomial.derivative qk := by
    dsimp [pk]; rw [gramianOrthPoly_def, map_sub, Polynomial.derivative_X_pow, mul_sub]; congr 1
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · rw [← mul_assoc, mul_comm Polynomial.X _, mul_assoc, ← pow_succ',
        Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)]
  let s := sigmaSuper w k hk / sigmaDiag w k (by omega)
  rw [gramianOrthPoly_succ_eq_tildeOrthPoly_sub w k hk hG hσ, map_sub,
    Polynomial.derivative_C_mul, mul_sub, mul_sub, map_sub]
  have hterm1 : L (pk * (Polynomial.X * Polynomial.derivative (tildeOrthPoly w k (by omega)))) =
      ((k : ℝ) + 1) * sigmaSuper w k hk := by
    rw [htilde, mul_sub, map_sub,
      show pk * (Polynomial.C ((k : ℝ) + 1) * Polynomial.X ^ (k + 1)) =
        ((k : ℝ) + 1) • (pk * Polynomial.X ^ (k + 1)) by rw [Polynomial.smul_eq_C_mul]; ring,
      map_smul, smul_eq_mul, sigmaSuper_eq_apply_gramianOrthPoly_mul_X_pow w k hk L hL,
      apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG L (fun j _ ↦ hL j (by omega))
        (degree_X_mul_derivative_lt_of_degree_lt (degree_sum_C_mul_X_pow_lt k _)), sub_zero]
  have hterm2 : L (pk * (Polynomial.X * (Polynomial.C s * Polynomial.derivative pk))) =
      s * ((k : ℝ) * sigmaDiag w k (by omega)) := by
    rw [show pk * (Polynomial.X * (Polynomial.C s * Polynomial.derivative pk)) =
        s • (pk * (Polynomial.X * Polynomial.derivative pk)) by
          rw [Polynomial.smul_eq_C_mul]; ring,
      map_smul, smul_eq_mul, hpk_der, mul_sub, map_sub,
      show pk * (Polynomial.C (k : ℝ) * Polynomial.X ^ k) =
          (k : ℝ) • (pk * Polynomial.X ^ k) by rw [Polynomial.smul_eq_C_mul]; ring,
      map_smul, smul_eq_mul,
      sigmaDiag_eq_apply_gramianOrthPoly_mul_X_pow w k (by omega) L (fun j _ ↦ hL j (by omega)),
      apply_gramianOrthPoly_mul_of_degree_lt (by omega) hG L (fun j _ ↦ hL j (by omega))
        (degree_X_mul_derivative_lt_of_degree_lt (degree_sum_C_mul_X_pow_lt k _)), sub_zero]
  rw [hterm1, hterm2]; dsimp [s]; field_simp [hσ]; ring

private lemma closed_prod_orth {n k : ℕ} {C : (Fin (2 * n + 1) → ℝ) → ℝ}
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) (hk : k ≤ n) :
    let w : Fin (2 * n + 2) → ℝ := Fin.snoc u (C u)
    closedMomentFunctional C u
      (gramianOrthPoly w k (by omega) * gramianOrthPoly w (k + 1) (by omega)) = 0 ∧
    closedMomentFunctional C u (Polynomial.derivative
      (gramianOrthPoly w k (by omega) * gramianOrthPoly w (k + 1) (by omega))) =
      ((k : ℝ) + 1) * sigmaDiag u k (by omega) ∧
    closedMomentFunctional C u (Polynomial.X * Polynomial.derivative
      (gramianOrthPoly w k (by omega) * gramianOrthPoly w (k + 1) (by omega))) =
      sigmaSuper w k (by omega) := by
  intro w; let L := closedMomentFunctional C u
  have hL : ∀ j (hj : j ≤ 2 * n + 1), L (Polynomial.X ^ j) = w ⟨j, by omega⟩ :=
    fun _ hj ↦ closedMomentFunctional_X_pow_eq_snoc C u hj
  have hGk : IsUnit (gramianSubmatrix w k (by omega)) := by
    dsimp [w]; rw [gramianSubmatrix_snoc u _ k (by omega)]
    exact (posDef_gramianSubmatrix_of_mem_realizableMoments hu k (by omega)).isUnit
  have hGk1 : IsUnit (gramianSubmatrix w (k + 1) (by omega)) := by
    dsimp [w]; rw [gramianSubmatrix_snoc u _ (k + 1) (by omega)]
    exact (posDef_gramianSubmatrix_of_mem_realizableMoments hu (k + 1) (by omega)).isUnit
  have hσk : sigmaDiag w k (by omega) ≠ 0 := by
    dsimp [w]; rw [sigmaDiag_snoc u _ k (by omega)]
    exact (sigmaDiag_pos_of_mem_realizableMoments hu k (by omega)).ne'
  let pk := gramianOrthPoly w k (by omega); let pk1 := gramianOrthPoly w (k + 1) (by omega)
  have hdeg_lt : pk.degree < ((k + 1 : ℕ) : WithBot ℕ) :=
    (degree_gramianOrthPoly w k (by omega)).trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self k))
  refine ⟨?_, ?_, ?_⟩
  · change L (pk * pk1) = 0; rw [mul_comm]
    exact apply_gramianOrthPoly_mul_of_degree_lt (by omega) hGk1 L
      (fun j _ ↦ hL j (by omega)) hdeg_lt
  · change L (Polynomial.derivative (pk * pk1)) = _
    rw [Polynomial.derivative_mul, mul_comm (Polynomial.derivative pk) pk1, map_add,
      apply_gramianOrthPoly_mul_of_degree_lt (by omega) hGk1 L (fun j _ ↦ hL j (by omega))
        (Polynomial.degree_derivative_le.trans_lt hdeg_lt),
      apply_gramianOrthPoly_mul_derivative_succ (by omega) hGk L (fun j _ ↦ hL j (by omega)),
      zero_add]; dsimp [w]; rw [sigmaDiag_snoc]
  · change L (Polynomial.X * Polynomial.derivative (pk * pk1)) = _
    rw [Polynomial.derivative_mul,
      show Polynomial.X * (Polynomial.derivative pk * pk1 + pk * Polynomial.derivative pk1) =
        pk1 * (Polynomial.X * Polynomial.derivative pk) +
          pk * (Polynomial.X * Polynomial.derivative pk1) by ring, map_add,
      apply_gramianOrthPoly_mul_of_degree_lt (by omega) hGk1 L (fun j _ ↦ hL j (by omega))
        (degree_X_mul_derivative_lt_of_degree_lt hdeg_lt),
      apply_gramianOrthPoly_mul_X_mul_derivative_succ (by omega) hGk hσk L
        (fun j _ ↦ hL j (by omega)), zero_add]

private lemma closedMomentFunctional_derivative_closureCharPoly_eq {M : ℕ}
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
    closedMomentFunctional_X_pow_lt C u hlt, Nat.cast_add, Nat.cast_one,
    show (⟨(k : ℕ), hlt⟩ : Fin (M + 1)) = k.castSucc from Fin.ext rfl]; ring

private lemma hasDerivAt_gaugeTransform_unit_at_zero {N : ℕ} (z : Fin (N + 1) → ℝ)
    (i : Fin (N + 1)) : HasDerivAt (fun v : ℝ ↦ gaugeTransformMoments 1 v 1 z i)
      (((i : ℕ) : ℝ) * z ⟨(i : ℕ) - 1, by omega⟩) 0 := by
  have heq : (fun v : ℝ ↦ gaugeTransformMoments 1 v 1 z i) = fun v ↦
      ∑ j : Fin ((i : ℕ) + 1), (((i : ℕ).choose (j : ℕ) : ℝ) * z ⟨(i : ℕ) - (j : ℕ), by omega⟩) *
        v ^ (j : ℕ) := by
    ext v; rw [gaugeTransformMoments_apply]
    simp only [Real.sqrt_one, one_pow, mul_one, inv_one, one_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [heq]
  have hterm : ∀ j : Fin ((i : ℕ) + 1), HasDerivAt
      (fun v : ℝ ↦ (((i : ℕ).choose (j : ℕ) : ℝ) * z ⟨(i : ℕ) - (j : ℕ), by omega⟩) * v ^ (j : ℕ))
      (if (j : ℕ) = 1 then ((i : ℕ) : ℝ) * z ⟨(i : ℕ) - 1, by omega⟩ else 0) 0 := by
    rintro ⟨_ | _ | m, hj⟩
    · simp only [pow_zero, mul_one, Nat.reduceEqDiff, ite_false]; exact hasDerivAt_const 0 _
    · simp only [ite_true]
      simpa using (hasDerivAt_id (0 : ℝ)).const_mul (((i : ℕ) : ℝ) * z ⟨(i : ℕ) - 1, by omega⟩)
    · simp only [show m + 2 ≠ 1 by omega, ite_false]
      simpa [zero_pow (by omega : m + 1 ≠ 0)] using (hasDerivAt_pow (m + 2) (0 : ℝ)).const_mul
        (((i : ℕ).choose (m + 2) : ℝ) * z ⟨(i : ℕ) - (m + 2), by omega⟩)
  refine ((HasDerivAt.sum (u := Finset.univ) fun j _ ↦ hterm j).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv ?_
  rcases i with ⟨_ | k, hi⟩
  · simp
  · change (∑ j : Fin (k + 1 + 1), if (j : ℕ) = 1 then (((k + 1 : ℕ) : ℝ)) * z ⟨k, by omega⟩
        else 0) = (((k + 1 : ℕ) : ℝ)) * z ⟨k, by omega⟩
    rw [Finset.sum_eq_single ⟨1, by omega⟩]
    · simp
    · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hj
    · simp

/-- Necessary Galilean derivative condition at $(1, 0, 1)$ for any Gaussian-equilibrium-preserving
closure. -/
theorem closedMomentFunctional_derivative_charPoly_stdMaxwellian_eq_zero {M : ℕ}
    {C : (Fin (M + 1) → ℝ) → ℝ} (hC : IsGaussianEquilibriumPreserving M C) :
    closedMomentFunctional C (maxwellianMoments M 1 0 1)
      (Polynomial.derivative (closureCharPoly C (maxwellianMoments M 1 0 1))) = 0 := by
  obtain ⟨hCm, hCeq⟩ := isGaussianEquilibriumPreserving_iff.mp hC
  let u₀ := maxwellianMoments M 1 0 1; let w₀ := maxwellianMoments (M + 1) 1 0 1
  have hu₀ : u₀ ∈ realizableMoments M :=
    maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one
  have hcurve : ∀ v : ℝ, maxwellianMoments M 1 v 1 = gaugeTransformMoments 1 v 1 u₀ := fun v ↦ by
    simpa [u₀, Real.sqrt_one] using
      maxwellianMoments_eq_gaugeTransformMoments_std (M := M) (v := v) zero_lt_one zero_lt_one
  have hnext : ∀ v : ℝ, distributionMoment (maxwellianDensity 1 v 1) (M + 1) =
      gaugeTransformMoments 1 v 1 w₀ (Fin.last (M + 1)) := fun v ↦ by
    simpa [w₀, maxwellianMoments_apply, Real.sqrt_one] using
      congrFun (maxwellianMoments_eq_gaugeTransformMoments_std (M := M + 1) (v := v)
        zero_lt_one zero_lt_one) (Fin.last (M + 1))
  let d : Fin (M + 1) → ℝ := fun i ↦ ((i : ℕ) : ℝ) * u₀ ⟨(i : ℕ) - 1, by omega⟩
  have hd_curve : HasDerivAt (fun v : ℝ ↦ maxwellianMoments M 1 v 1) d 0 := by
    simp_rw [hcurve]
    exact ((hasFDerivAt_pi.mpr fun i ↦
      (hasDerivAt_gaugeTransform_unit_at_zero u₀ i).hasFDerivAt).hasDerivAt).congr_deriv
      (by ext i; simp [d])
  have hd_rhs : HasDerivAt (fun v : ℝ ↦ C (maxwellianMoments M 1 v 1))
      (∑ k : Fin M, (((k : ℕ) + 1 : ℝ)) * u₀ k.castSucc * closurePartial C u₀ k.succ) 0 := by
    have hcomp := (hCm.differentiableAt hu₀).hasFDerivAt.comp_hasDerivAt 0 hd_curve
    rw [fderiv_apply_eq_sum_closurePartial (hCm.differentiableAt hu₀) d,
      Fin.sum_univ_succ] at hcomp
    refine hcomp.congr_deriv ?_
    have hd0 : d 0 = 0 := by simp [d]
    rw [hd0, zero_mul, zero_add]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [d, Fin.val_succ, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; rfl
  have hd_lhs : HasDerivAt (fun v : ℝ ↦ distributionMoment (maxwellianDensity 1 v 1) (M + 1))
      (((M : ℝ) + 1) * u₀ (Fin.last M)) 0 := by
    simp_rw [hnext]
    refine (hasDerivAt_gaugeTransform_unit_at_zero w₀ (Fin.last (M + 1))).congr_deriv ?_
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, u₀, w₀,
      maxwellianMoments_apply]
  have heq_fn : (fun v : ℝ ↦ distributionMoment (maxwellianDensity 1 v 1) (M + 1)) =
      fun v ↦ C (maxwellianMoments M 1 v 1) := funext fun v ↦ hCeq 1 v 1 zero_lt_one zero_lt_one
  have hderiv_eq := (heq_fn ▸ hd_lhs).unique hd_rhs
  rw [closedMomentFunctional_derivative_closureCharPoly_eq]; linarith

private lemma eval_gramianOrthPoly_neg_of_even_density {M : ℕ} {u : Fin (M + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (heven : ∀ c, f (-c) = f c)
    (hmom : ∀ j : Fin (M + 1), distributionMoment f j = u j) {k : ℕ} (hk : 2 * k ≤ M + 1)
    (c : ℝ) :
    (gramianOrthPoly u k hk).eval (-c) = (-1 : ℝ) ^ k * (gramianOrthPoly u k hk).eval c := by
  let v : Fin k → ℝ := (gramianSubmatrix u k (by omega))⁻¹ *ᵥ momentSlice u k k (by omega)
  let wv : Fin k → ℝ := fun i ↦ (-1 : ℝ) ^ (k + (i : ℕ)) * v i
  let q : ℝ[X] := Polynomial.X ^ k - ∑ i : Fin k, Polynomial.C (wv i) * Polynomial.X ^ (i : ℕ)
  have hlt : (∑ i : Fin k, Polynomial.C (wv i) * Polynomial.X ^ (i : ℕ)).degree <
      (Polynomial.X ^ k : ℝ[X]).degree := by
    rw [Polynomial.degree_X_pow]; exact degree_sum_C_mul_X_pow_lt k wv
  have hq_monic : q.Monic := (Polynomial.monic_X_pow k).sub_of_left hlt
  have hq_deg : q.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some (by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt hlt, Polynomial.degree_X_pow])
  have hq_eval (x : ℝ) : q.eval x = (-1 : ℝ) ^ k * (gramianOrthPoly u k hk).eval (-x) := by
    dsimp [q]; rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_finsetSum, eval_gramianOrthPoly, mul_sub, ← mul_pow,
      show (-1 : ℝ) * -x = x by ring]
    congr 1; simp only [dotProduct, Finset.mul_sum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, wv, v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [neg_pow x (i : ℕ), pow_add]; ring
  have hG : IsUnit (gramianSubmatrix u k (by omega)) :=
    (posDef_gramianSubmatrix_of_mem_realizableMoments
      (mem_realizableMoments_iff.mpr ⟨f, hf, hmom⟩) k (by omega)).isUnit
  have hq_pk : q = gramianOrthPoly u k hk := by
    refine eq_gramianOrthPoly_of_monic_of_orth hk hG
      (formalMomentFunctional (distributionMoment f))
      (fun j _ ↦ by rw [formalMomentFunctional_X_pow]; exact hmom ⟨j, by omega⟩)
      hq_monic hq_deg fun j hj ↦ ?_
    rw [← hf.integral_eval_mul_eq_momentFunctional]
    let g : ℝ → ℝ := fun x ↦ x ^ j * (gramianOrthPoly u k hk).eval x * f x
    have hj_sq : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
    have hchg : (fun x : ℝ ↦ (Polynomial.X ^ j * q).eval x * f x) =
        fun x ↦ (-1 : ℝ) ^ (k + j) * g (-x) := by
      ext x; dsimp [g]; rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        hq_eval x, neg_pow x j, heven x, pow_add]
      linear_combination
        -((-1 : ℝ) ^ k * x ^ j * (gramianOrthPoly u k hk).eval (-x) * f x) * hj_sq
    rw [hchg, integral_const_mul, MeasureTheory.integral_neg_eq_self g volume,
      integral_pow_mul_gramianOrthPoly hf hmom hk hj, mul_zero]
  have hev := hq_eval (-c)
  rw [hq_pk, neg_neg] at hev; exact hev

private lemma sigmaSuper_eq_zero_of_even_density {M : ℕ} {u : Fin (M + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (heven : ∀ c, f (-c) = f c)
    (hmom : ∀ j : Fin (M + 1), distributionMoment f j = u j) (k : ℕ) (hk : 2 * k + 1 ≤ M) :
    sigmaSuper u k hk = 0 := by
  rw [← sigmaSuper_eq_integral hf hmom k hk]
  let g : ℝ → ℝ := fun c ↦ (gramianOrthPoly u k (by omega)).eval c * c ^ (k + 1) * f c
  have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
    rw [← pow_add, show k + (k + 1) = 2 * k + 1 by omega]
    exact (odd_two_mul_add_one k).neg_one_pow
  have hg : ∀ c, g (-c) = -g c := fun c ↦ by
    dsimp only [g]
    rw [eval_gramianOrthPoly_neg_of_even_density hf heven hmom (by omega) c, neg_pow c (k + 1),
      heven c]
    linear_combination ((gramianOrthPoly u k (by omega)).eval c * c ^ (k + 1) * f c) * hpow
  have h1 : (∫ c : ℝ, g (-c)) = ∫ c : ℝ, g c := MeasureTheory.integral_neg_eq_self g volume
  have h2 : (∫ c : ℝ, g (-c)) = -∫ c : ℝ, g c := by simp only [hg, integral_neg]
  change (∫ c : ℝ, g c) = 0; linarith

private lemma gramianSubmatrix_one {M : ℕ} (u : Fin (M + 1) → ℝ) (hm : 2 * 1 ≤ M + 2) :
    gramianSubmatrix u 1 hm = !![u 0] := by
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]; simp [gramianSubmatrix_apply]
private lemma gramianSubmatrix_two {M : ℕ} (u : Fin (M + 1) → ℝ) (hm : 2 * 2 ≤ M + 2) :
    gramianSubmatrix u 2 hm =
      !![u ⟨0, by omega⟩, u ⟨1, by omega⟩; u ⟨1, by omega⟩, u ⟨2, by omega⟩] := by
  rw [← Matrix.ext_iff, Fin.forall_fin_two]; simp [Fin.forall_fin_two, gramianSubmatrix_apply]
private lemma gramianSubmatrix_three {M : ℕ} (u : Fin (M + 1) → ℝ) (hm : 2 * 3 ≤ M + 2) :
    gramianSubmatrix u 3 hm =
      !![u ⟨0, by omega⟩, u ⟨1, by omega⟩, u ⟨2, by omega⟩;
         u ⟨1, by omega⟩, u ⟨2, by omega⟩, u ⟨3, by omega⟩;
         u ⟨2, by omega⟩, u ⟨3, by omega⟩, u ⟨4, by omega⟩] := by
  rw [← Matrix.ext_iff]; simp [Fin.forall_fin_succ, gramianSubmatrix_apply]
private lemma momentSlice_len_one {M s : ℕ} (u : Fin (M + 1) → ℝ) (h : s + 1 ≤ M + 1) :
    momentSlice u s 1 h = ![u ⟨s, by omega⟩] := by
  ext i; rw [Fin.eq_zero i]; simp [momentSlice_apply]
private lemma momentSlice_len_two {M s : ℕ} (u : Fin (M + 1) → ℝ) (h : s + 2 ≤ M + 1) :
    momentSlice u s 2 h = ![u ⟨s, by omega⟩, u ⟨s + 1, by omega⟩] := by
  rw [funext_iff, Fin.forall_fin_two]; simp [momentSlice_apply]
private lemma momentSlice_len_three {M s : ℕ} (u : Fin (M + 1) → ℝ) (h : s + 3 ≤ M + 1) :
    momentSlice u s 3 h = ![u ⟨s, by omega⟩, u ⟨s + 1, by omega⟩, u ⟨s + 2, by omega⟩] := by
  rw [funext_iff]; simp [Fin.forall_fin_succ, momentSlice_apply]

/-! ### Part 2: Even Gramian Moment Closure -/

/-- **Even Gramian moment closure** $u_{2n+1} = u_{n+1,2n}^T G_{n-1}^{-1} u_{n,2n-1}$ of order
$M = 2n$. -/
noncomputable def evenGramianClosure (n : ℕ) (u : Fin (2 * n + 1) → ℝ) : ℝ :=
  dotProduct (momentSlice u (n + 1) n (by omega))
    ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega))

/-- Unapplied definitional unfolding of `evenGramianClosure`. -/
theorem evenGramianClosure_def (n : ℕ) : evenGramianClosure n = fun u : Fin (2 * n + 1) → ℝ ↦
    dotProduct (momentSlice u (n + 1) n (by omega))
      ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)) := by rfl

/-- Pointwise evaluation of `evenGramianClosure`. -/
theorem evenGramianClosure_apply (n : ℕ) (u : Fin (2 * n + 1) → ℝ) :
    evenGramianClosure n u = dotProduct (momentSlice u (n + 1) n (by omega))
      ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)) := by rfl

/-- At $n = 0$ ($M = 0$), `evenGramianClosure 0` is identically zero. -/
@[simp, grind =] theorem evenGramianClosure_zero (u : Fin (2 * 0 + 1) → ℝ) :
    evenGramianClosure 0 u = 0 := by simp [evenGramianClosure_apply]

/-- Symmetry $u_{n+1,2n}^T G_{n-1}^{-1} u_{n,2n-1} = u_{n,2n-1}^T G_{n-1}^{-1} u_{n+1,2n}$. -/
theorem evenGramianClosure_eq_symm (n : ℕ) (u : Fin (2 * n + 1) → ℝ) :
    evenGramianClosure n u = dotProduct (momentSlice u n n (by omega))
      ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u (n + 1) n (by omega)) := by
  let G := gramianSubmatrix u n (by omega)
  have hsymm_inv : G⁻¹ᵀ = G⁻¹ := by
    rw [Matrix.inv_def, Matrix.transpose_smul, Matrix.adjugate_transpose,
      (isSymm_gramianSubmatrix u n (by omega)).eq, ← Matrix.inv_def]
  rw [evenGramianClosure_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsymm_inv,
    dotProduct_comm]

/-- Difference identity $\sigma_{n,n+1}(u, u_{\mathrm{next}}) = u_{\mathrm{next}} -
\mathcal{C}^{(\mathrm{G})}(u)$. -/
theorem sigmaSuper_snoc_eq_sub_evenGramianClosure (n : ℕ) (u : Fin (2 * n + 1) → ℝ)
    (u_next : ℝ) :
    sigmaSuper (Fin.snoc u u_next) n (by omega) = u_next - evenGramianClosure n u := by
  rw [sigmaSuper_def, evenGramianClosure_apply, momentSlice_snoc, momentSlice_snoc,
    gramianSubmatrix_snoc,
    show (⟨2 * n + 1, by omega⟩ : Fin (2 * n + 2)) = Fin.last (2 * n + 1) from Fin.ext rfl,
    Fin.snoc_last]

/-- Appending `evenGramianClosure n u` makes the residual scalar $\sigma_{n,n+1}$ vanish. -/
@[simp, grind =] theorem sigmaSuper_snoc_evenGramianClosure_self (n : ℕ)
    (u : Fin (2 * n + 1) → ℝ) :
    sigmaSuper (Fin.snoc u (evenGramianClosure n u)) n (by omega) = 0 := by
  rw [sigmaSuper_snoc_eq_sub_evenGramianClosure, sub_self]

/-- Algebraic characterization of `evenGramianClosure` via $\sigma_{n,n+1} = 0$. -/
theorem eq_evenGramianClosure_iff_sigmaSuper_eq_zero (n : ℕ) (u : Fin (2 * n + 1) → ℝ)
    (u_next : ℝ) :
    u_next = evenGramianClosure n u ↔ sigmaSuper (Fin.snoc u u_next) n (by omega) = 0 := by
  rw [sigmaSuper_snoc_eq_sub_evenGramianClosure, sub_eq_zero]

/-- Integral orthogonality characterization of `evenGramianClosure` on realizing densities. -/
theorem eq_evenGramianClosure_iff_integral_eq_zero (n : ℕ) {u : Fin (2 * n + 1) → ℝ} {f : ℝ → ℝ}
    (hf : IsDistributionDensity f) (hmom : ∀ k : Fin (2 * n + 1), distributionMoment f k = u k) :
    distributionMoment f (2 * n + 1) = evenGramianClosure n u ↔
      (∫ c : ℝ, (gramianOrthPoly u n (by omega)).eval c * c ^ (n + 1) * f c) = 0 := by
  let w : Fin (2 * n + 2) → ℝ := Fin.snoc u (distributionMoment f (2 * n + 1))
  have hwmom : ∀ j : Fin (2 * n + 2), distributionMoment f j = w j := fun j ↦
    Fin.lastCases (by simp [w]) (fun j₀ ↦ by simp [w, hmom j₀]) j
  have hint := sigmaSuper_eq_integral hf hwmom n (by omega)
  rw [gramianOrthPoly_snoc u (distributionMoment f (2 * n + 1)) n (by omega)] at hint
  rw [eq_evenGramianClosure_iff_sigmaSuper_eq_zero, hint]

/-- Closed-moment-functional orthogonality $\langle p_n(X) X^{n+1} \rangle_{\mathcal{C}} = 0$. -/
theorem closedMomentFunctional_evenGramianClosure_mul_X_pow (n : ℕ) (u : Fin (2 * n + 1) → ℝ) :
    closedMomentFunctional (evenGramianClosure n) u
      (gramianOrthPoly u n (by omega) * Polynomial.X ^ (n + 1)) = 0 := by
  let w : Fin (2 * n + 2) → ℝ := Fin.snoc u (evenGramianClosure n u)
  rw [← gramianOrthPoly_snoc u (evenGramianClosure n u) n (by omega),
    sigmaSuper_eq_apply_gramianOrthPoly_mul_X_pow w n le_rfl
      (closedMomentFunctional (evenGramianClosure n) u)
      (fun _ hj ↦ closedMomentFunctional_X_pow_eq_snoc _ u hj),
    sigmaSuper_snoc_evenGramianClosure_self]

/-- $C^\infty$ smoothness of `evenGramianClosure n` where $G_{n-1}$ is invertible. -/
theorem contDiffAt_evenGramianClosure {n : ℕ} {u : Fin (2 * n + 1) → ℝ}
    (hG : IsUnit (gramianSubmatrix u n (by omega))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (evenGramianClosure n) u := by
  rw [evenGramianClosure_def]
  exact contDiffAt_dotProduct_gramianSubmatrix_inv (by omega) (by omega) (by omega) hG

/-- $C^\infty$ smoothness of `evenGramianClosure n` on `{u | IsUnit (gramianSubmatrix u n _)}`. -/
theorem contDiffOn_evenGramianClosure (n : ℕ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (evenGramianClosure n)
      {u : Fin (2 * n + 1) → ℝ | IsUnit (gramianSubmatrix u n (by omega))} :=
  fun _ hG ↦ (contDiffAt_evenGramianClosure hG).contDiffWithinAt

/-- Every `evenGramianClosure n` is a smooth moment closure on `realizableMoments (2 * n)`. -/
theorem isMomentClosure_evenGramianClosure (n : ℕ) :
    IsMomentClosure (2 * n) (evenGramianClosure n) :=
  isMomentClosure_iff.mpr fun _ hu ↦
    (contDiffAt_evenGramianClosure
      (posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)).isUnit).contDiffWithinAt

/-- Explicit formula for `evenGramianClosure` at $M = 2$ ($n = 1$): $u_3 = u_2 u_0^{-1} u_1$. -/
theorem evenGramianClosure_one (u : Fin 3 → ℝ) :
    evenGramianClosure 1 u = u 2 * (u 0)⁻¹ * u 1 := by
  rw [evenGramianClosure_apply, gramianSubmatrix_one, momentSlice_len_one, momentSlice_len_one,
    Matrix.inv_def]; simp [Matrix.mulVec, dotProduct]; ring

/-- Explicit $2 \times 2$ matrix formula for `evenGramianClosure` at $M = 4$ ($n = 2$). -/
theorem evenGramianClosure_two (u : Fin 5 → ℝ) :
    evenGramianClosure 2 u =
      dotProduct ![u 3, u 4] ((!![u 0, u 1; u 1, u 2])⁻¹ *ᵥ ![u 2, u 3]) := by
  rw [evenGramianClosure_apply, gramianSubmatrix_two, momentSlice_len_two,
    momentSlice_len_two]; rfl

/-- Closed scalar rational formula for `evenGramianClosure 2` ($M = 4$). -/
theorem evenGramianClosure_two_explicit (u : Fin 5 → ℝ) :
    evenGramianClosure 2 u =
      (u 2 ^ 2 * u 3 - u 1 * u 3 ^ 2 - u 1 * u 2 * u 4 + u 0 * u 3 * u 4) /
        (u 0 * u 2 - u 1 ^ 2) := by
  rw [evenGramianClosure_two, Matrix.inv_def, Matrix.det_fin_two, Matrix.adjugate_fin_two]
  simp [Matrix.mulVec, dotProduct, div_eq_mul_inv]; ring

/-- Explicit $3 \times 3$ matrix formula for `evenGramianClosure` at $M = 6$ ($n = 3$). -/
theorem evenGramianClosure_three (u : Fin 7 → ℝ) :
    evenGramianClosure 3 u =
      dotProduct ![u 4, u 5, u 6]
        ((!![u 0, u 1, u 2; u 1, u 2, u 3; u 2, u 3, u 4])⁻¹ *ᵥ ![u 3, u 4, u 5]) := by
  rw [evenGramianClosure_apply, gramianSubmatrix_three, momentSlice_len_three,
    momentSlice_len_three]; rfl

/-- Under `evenGramianClosure n`, $p_{n+1}$ simplifies via Schur reduction to `tildeOrthPoly`. -/
theorem gramianOrthPoly_snoc_evenGramianClosure_succ {n : ℕ} {u : Fin (2 * n + 1) → ℝ}
    (hG : IsUnit (gramianSubmatrix u n (by omega))) (hσ : sigmaDiag u n le_rfl ≠ 0) :
    gramianOrthPoly (Fin.snoc u (evenGramianClosure n u)) (n + 1) (by omega) =
      tildeOrthPoly u n le_rfl := by
  let w : Fin (2 * n + 2) → ℝ := Fin.snoc u (evenGramianClosure n u)
  have hGw : IsUnit (gramianSubmatrix w n (by omega)) := by dsimp [w]; rwa [gramianSubmatrix_snoc]
  have hσw : sigmaDiag w n (by omega) ≠ 0 := by dsimp [w]; rwa [sigmaDiag_snoc]
  rw [gramianOrthPoly_succ_eq_tildeOrthPoly_sub w n (by omega) hGw hσw,
    sigmaSuper_snoc_evenGramianClosure_self, zero_div, map_zero, zero_mul, sub_zero]
  exact tildeOrthPoly_snoc u _ n le_rfl

/-- Characteristic polynomial $\mathcal{P}_{2n+1}^{(\mathrm{G})} = p_n p_{n+1}$ under
invertibility of $G_{n-1}$ and $\sigma_{n,n} \ne 0$. -/
theorem closureCharPoly_evenGramianClosure_of_isUnit {n : ℕ} {u : Fin (2 * n + 1) → ℝ}
    (hG : IsUnit (gramianSubmatrix u n (by omega))) (hσ : sigmaDiag u n le_rfl ≠ 0) :
    closureCharPoly (evenGramianClosure n) u =
      gramianOrthPoly u n (by omega) *
        gramianOrthPoly (Fin.snoc u (evenGramianClosure n u)) (n + 1) (by omega) := by
  let w : Fin (2 * n + 2) → ℝ := Fin.snoc u (evenGramianClosure n u)
  have hdiff := (contDiffAt_evenGramianClosure hG).differentiableAt (by simp)
  have hsub : (fun w' : Fin (2 * n + 2) → ℝ ↦
      w' (Fin.last (2 * n + 1)) - evenGramianClosure n (Fin.init w')) =
      fun w' ↦ sigmaSuper w' n le_rfl := by
    ext w'; conv_lhs => rw [← Fin.snoc_init_self w', Fin.snoc_last, Fin.init_snoc,
      ← sigmaSuper_snoc_eq_sub_evenGramianClosure]
    exact congrArg (fun z ↦ sigmaSuper z n le_rfl) (Fin.snoc_init_self w')
  have hGw : IsUnit (gramianSubmatrix w n (by omega)) := by dsimp [w]; rwa [gramianSubmatrix_snoc]
  rw [closureCharPoly_eq_momentGradPoly_sub hdiff (evenGramianClosure n u), hsub,
    momentGradPoly_sigmaSuper n le_rfl hGw, tildeOrthPoly_snoc u _ n le_rfl,
    gramianOrthPoly_snoc u _ n (by omega), ← gramianOrthPoly_snoc_evenGramianClosure_succ hG hσ,
    mul_comm]

/-- **Characteristic polynomial of the even Gramian closure**: on `realizableMoments (2 * n)`,
$\mathcal{P}_{2n+1}^{(\mathrm{G})}(z; u) = p_n(z)\,p_{n+1}(z)$. -/
theorem closureCharPoly_evenGramianClosure (n : ℕ) {u : Fin (2 * n + 1) → ℝ}
    (hu : u ∈ realizableMoments (2 * n)) :
    closureCharPoly (evenGramianClosure n) u =
      gramianOrthPoly u n (by omega) *
        gramianOrthPoly (Fin.snoc u (evenGramianClosure n u)) (n + 1) (by omega) :=
  closureCharPoly_evenGramianClosure_of_isUnit
    (posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)).isUnit
    (sigmaDiag_pos_of_mem_realizableMoments hu n le_rfl).ne'

private lemma posDef_gramianMatrix_snoc {n : ℕ} {u : Fin (2 * n + 1) → ℝ}
    (hu : u ∈ realizableMoments (2 * n)) (x : ℝ) :
    (gramianMatrix (Fin.snoc u x) n (by omega)).PosDef := by
  rw [gramianMatrix_def, gramianSubmatrix_snoc u x (n + 1) (by omega), ← gramianMatrix_def]
  exact posDef_gramianMatrix_of_mem_realizableMoments hu n le_rfl

/-- **Strict hyperbolicity of the even Gramian closure** for every $n \in \mathbb{N}$. -/
theorem isStrictlyHyperbolic_evenGramianClosure (n : ℕ) :
    IsStrictlyHyperbolic (2 * n) (evenGramianClosure n) := by
  refine isStrictlyHyperbolic_iff.mpr ⟨isMomentClosure_evenGramianClosure n, fun u hu ↦ ?_⟩
  have hw_pd := posDef_gramianMatrix_snoc hu (evenGramianClosure n u)
  rw [hasDistinctRealRoots_iff, closureCharPoly_evenGramianClosure n hu,
    ← gramianOrthPoly_snoc u (evenGramianClosure n u) n (by omega),
    gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := n) (by omega) hw_pd (by omega),
    gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := n) (by omega) hw_pd le_rfl]
  exact exists_strictMono_roots_mul_monicThreeTerm n fun k hk1 hkn ↦
    gramianThreeTermBeta_pos_of_posDef (by omega) hw_pd hk1 hkn

/-! ### Part 3: Invariance Analysis and Maxwellian Equilibrium Properties of Even Closures -/

/-- First gauge-invariance functional vanishes on `evenGramianClosure`. -/
theorem closedMomentFunctional_evenGramianClosure_charPoly (n : ℕ) {u : Fin (2 * n + 1) → ℝ}
    (hu : u ∈ realizableMoments (2 * n)) :
    closedMomentFunctional (evenGramianClosure n) u
      (closureCharPoly (evenGramianClosure n) u) = 0 := by
  rw [closureCharPoly_evenGramianClosure n hu,
    ← gramianOrthPoly_snoc u (evenGramianClosure n u) n (by omega)]
  exact (closed_prod_orth (C := evenGramianClosure n) hu le_rfl).1

/-- Third gauge-invariance functional vanishes on `evenGramianClosure`. -/
theorem closedMomentFunctional_evenGramianClosure_X_mul_derivative_charPoly (n : ℕ)
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    closedMomentFunctional (evenGramianClosure n) u
      (Polynomial.X * Polynomial.derivative (closureCharPoly (evenGramianClosure n) u)) = 0 := by
  rw [closureCharPoly_evenGramianClosure n hu,
    ← gramianOrthPoly_snoc u (evenGramianClosure n u) n (by omega),
    (closed_prod_orth (C := evenGramianClosure n) hu le_rfl).2.2,
    sigmaSuper_snoc_evenGramianClosure_self]

/-- Second gauge-invariance functional on `evenGramianClosure` is $(n + 1)\,\sigma_{n,n}(u)$. -/
theorem closedMomentFunctional_evenGramianClosure_derivative_charPoly (n : ℕ)
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    closedMomentFunctional (evenGramianClosure n) u
      (Polynomial.derivative (closureCharPoly (evenGramianClosure n) u)) =
      ((n : ℝ) + 1) * sigmaDiag u n le_rfl := by
  rw [closureCharPoly_evenGramianClosure n hu,
    ← gramianOrthPoly_snoc u (evenGramianClosure n u) n (by omega)]
  exact (closed_prod_orth (C := evenGramianClosure n) hu le_rfl).2.1

/-- Positive Galilean residual $(n + 1)\,\sigma_{n,n}(u) > 0$ on `realizableMoments (2 * n)`. -/
theorem closedMomentFunctional_evenGramianClosure_derivative_charPoly_pos (n : ℕ)
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    0 < closedMomentFunctional (evenGramianClosure n) u
      (Polynomial.derivative (closureCharPoly (evenGramianClosure n) u)) := by
  rw [closedMomentFunctional_evenGramianClosure_derivative_charPoly n hu]
  exact mul_pos (by positivity) (sigmaDiag_pos_of_mem_realizableMoments hu n le_rfl)

/-- The unextended even Gramian closure is never gauge-invariant (fails Galilean invariance). -/
theorem not_isGaugeInvariantClosure_evenGramianClosure (n : ℕ) :
    ¬ IsGaugeInvariantClosure (2 * n) (evenGramianClosure n) := by
  intro hG
  have hu : maxwellianMoments (2 * n) 1 0 1 ∈ realizableMoments (2 * n) :=
    maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one
  exact (closedMomentFunctional_evenGramianClosure_derivative_charPoly_pos n hu).ne'
    (((isGaugeInvariantClosure_iff_charPoly_conditions
      (isMomentClosure_evenGramianClosure n)).mp hG _ hu).2.1)

/-- `evenGramianClosure n` preserves the $(2n+1)$-st moment ($= 0$) of every even density. -/
theorem isEquilibriumPreservingFor_even_evenGramianClosure (n : ℕ) :
    IsEquilibriumPreservingFor (2 * n) {f : ℝ → ℝ | ∀ c, f (-c) = f c}
      (evenGramianClosure n) := by
  refine isEquilibriumPreservingFor_iff.mpr
    ⟨isMomentClosure_evenGramianClosure n, fun f he hf ↦ ?_⟩
  let w : Fin (2 * n + 2) → ℝ := fun j ↦ distributionMoment f j
  have hσ0 := sigmaSuper_eq_zero_of_even_density hf he (u := w) (fun _ ↦ rfl) n le_rfl
  have hw : w = Fin.snoc (fun k : Fin (2 * n + 1) ↦ distributionMoment f k)
      (distributionMoment f (2 * n + 1)) := by
    ext j; refine Fin.lastCases ?_ (fun _ ↦ ?_) j <;> simp [w]
  rw [hw] at hσ0; exact (eq_evenGramianClosure_iff_sigmaSuper_eq_zero n _ _).mpr hσ0

/-- `evenGramianClosure n` preserves all centered Maxwellian equilibria ($v = 0$). -/
theorem isCenteredGaussianEquilibriumPreserving_evenGramianClosure (n : ℕ) :
    IsCenteredGaussianEquilibriumPreserving (2 * n) (evenGramianClosure n) := by
  refine isCenteredGaussianEquilibriumPreserving_iff.mpr
    ⟨isMomentClosure_evenGramianClosure n, fun ρ θ hρ hθ ↦ ?_⟩
  rw [maxwellianMoments_def]
  exact (isEquilibriumPreservingFor_iff.mp
    (isEquilibriumPreservingFor_even_evenGramianClosure n)).2 _
    (fun c ↦ by simp [maxwellianDensity_apply]) (isDistributionDensity_maxwellianDensity hρ hθ)

/-- Failure of full Gaussian equilibrium preservation for `evenGramianClosure n`. -/
theorem not_isGaussianEquilibriumPreserving_evenGramianClosure (n : ℕ) :
    ¬ IsGaussianEquilibriumPreserving (2 * n) (evenGramianClosure n) := by
  intro hpres
  have hu : maxwellianMoments (2 * n) 1 0 1 ∈ realizableMoments (2 * n) :=
    maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one
  exact (closedMomentFunctional_evenGramianClosure_derivative_charPoly_pos n hu).ne'
    (closedMomentFunctional_derivative_charPoly_stdMaxwellian_eq_zero hpres)

private lemma maxwellianMoments_one_one_one_apply {M : ℕ} (k : Fin (M + 1)) :
    maxwellianMoments M 1 1 1 k = ∑ j : Fin ((k : ℕ) + 1), (((k : ℕ).choose (j : ℕ) : ℝ)) *
      distributionMoment (maxwellianDensity 1 0 1) ((k : ℕ) - (j : ℕ)) := by
  rw [congrFun (maxwellianMoments_eq_gaugeTransformMoments_std (M := M) (ρ := 1) (v := 1) (θ := 1)
    zero_lt_one zero_lt_one) k, gaugeTransformMoments_apply]
  simp [Real.sqrt_one, maxwellianMoments_apply]

private lemma maxwellianMoments_four_one_one_one :
    maxwellianMoments 4 1 1 1 = ![1, 1, 2, 4, 10] := by
  have h0 : distributionMoment (maxwellianDensity 1 0 1) 0 = 1 :=
    distributionMoment_stdMaxwellian_zero
  have h1 : distributionMoment (maxwellianDensity 1 0 1) 1 = 0 :=
    distributionMoment_stdMaxwellian_odd 0
  have h3 : distributionMoment (maxwellianDensity 1 0 1) 3 = 0 :=
    distributionMoment_stdMaxwellian_odd 1
  ext ⟨_ | _ | _ | _ | _ | k, hk⟩ <;> rw [maxwellianMoments_one_one_one_apply]
  · simp [h0]
  · simp [Fin.sum_univ_succ, h0, h1]
  · simp [Fin.sum_univ_succ, h0, h1, distributionMoment_stdMaxwellian_two]; norm_num
  · simp [Fin.sum_univ_succ, h0, h1, distributionMoment_stdMaxwellian_two, h3]
    norm_num [Nat.choose]
  · simp [Fin.sum_univ_succ, h0, h1, distributionMoment_stdMaxwellian_two, h3,
      distributionMoment_stdMaxwellian_four]; norm_num [Nat.choose]
  · omega

/-- Exact fifth moment $u_5 = 26$ of the shifted Maxwellian $(\rho, v, \theta) = (1, 1, 1)$. -/
theorem distributionMoment_maxwellian_one_one_one_five :
    distributionMoment (maxwellianDensity 1 1 1) 5 = 26 := by
  have h0 : distributionMoment (maxwellianDensity 1 0 1) 0 = 1 :=
    distributionMoment_stdMaxwellian_zero
  have h1 : distributionMoment (maxwellianDensity 1 0 1) 1 = 0 :=
    distributionMoment_stdMaxwellian_odd 0
  have h3 : distributionMoment (maxwellianDensity 1 0 1) 3 = 0 :=
    distributionMoment_stdMaxwellian_odd 1
  have h5 : distributionMoment (maxwellianDensity 1 0 1) 5 = 0 :=
    distributionMoment_stdMaxwellian_odd 2
  have hm := maxwellianMoments_one_one_one_apply (M := 5) (Fin.last 5)
  rw [maxwellianMoments_apply, Fin.val_last] at hm; rw [hm]
  simp [Fin.sum_univ_succ, h0, h1, distributionMoment_stdMaxwellian_two, h3,
    distributionMoment_stdMaxwellian_four, h5]; norm_num [Nat.choose]

/-- At $M = 4$ and $(\rho, v, \theta) = (1, 1, 1)$, `evenGramianClosure 2` predicts $20$. -/
theorem evenGramianClosure_two_maxwellian_one_one_one :
    evenGramianClosure 2 (maxwellianMoments 4 1 1 1) = 20 := by
  rw [maxwellianMoments_four_one_one_one, evenGramianClosure_two_explicit]; norm_num

/-- Shifted-Maxwellian counterexample at $M = 4$, $(1, 1, 1)$ witnessing $26 \ne 20$. -/
theorem evenGramianClosure_two_maxwellian_ne :
    distributionMoment (maxwellianDensity 1 1 1) 5 ≠
      evenGramianClosure 2 (maxwellianMoments 4 1 1 1) := by
  rw [distributionMoment_maxwellian_one_one_one_five,
    evenGramianClosure_two_maxwellian_one_one_one]; norm_num

/-! ### Part 4: Extended Even Gramian Closure -/

/-- **Extended even Gramian moment closure** of order $M = 2n$ with parameter $\chi$: for
$n \ge 1$, $u_{2n+1} = \mathcal{C}^{(\mathrm{G})}(u) + \chi (\sigma_{n,n}/\sigma_{n-1,n-1})
\sigma_{n-1,n}$ (reducing to `evenGramianClosure 0` at $n = 0$). -/
noncomputable def extendedEvenGramianClosure (n : ℕ) (χ : ℝ) (u : Fin (2 * n + 1) → ℝ) : ℝ :=
  if hn : 1 ≤ n then
    evenGramianClosure n u +
      χ * (sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega)) *
        sigmaSuper u (n - 1) (by omega)
  else evenGramianClosure n u

/-- Unapplied definitional unfolding of `extendedEvenGramianClosure`. -/
theorem extendedEvenGramianClosure_def (n : ℕ) (χ : ℝ) :
    extendedEvenGramianClosure n χ = fun u : Fin (2 * n + 1) → ℝ ↦
      if hn : 1 ≤ n then
        evenGramianClosure n u +
          χ * (sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega)) *
            sigmaSuper u (n - 1) (by omega)
      else evenGramianClosure n u := by rfl

/-- Pointwise evaluation of `extendedEvenGramianClosure`. -/
theorem extendedEvenGramianClosure_apply (n : ℕ) (χ : ℝ) (u : Fin (2 * n + 1) → ℝ) :
    extendedEvenGramianClosure n χ u =
      if hn : 1 ≤ n then
        evenGramianClosure n u +
          χ * (sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega)) *
            sigmaSuper u (n - 1) (by omega)
      else evenGramianClosure n u := by rfl

/-- Evaluation of `extendedEvenGramianClosure n χ u` for $1 \le n$. -/
theorem extendedEvenGramianClosure_of_one_le {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    (u : Fin (2 * n + 1) → ℝ) :
    extendedEvenGramianClosure n χ u = evenGramianClosure n u +
      χ * (sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega)) *
        sigmaSuper u (n - 1) (by omega) := by
  rw [extendedEvenGramianClosure_apply]; split_ifs; rfl

/-- At $\chi = 0$, `extendedEvenGramianClosure` reduces identically to `evenGramianClosure`. -/
@[simp, grind =] theorem extendedEvenGramianClosure_zero_chi (n : ℕ) :
    extendedEvenGramianClosure n 0 = evenGramianClosure n := by
  ext u; rw [extendedEvenGramianClosure_apply]; split_ifs <;> simp

/-- Explicit bilinear-solve expansion of `extendedEvenGramianClosure` via $G_{n-1}^{-1}$ and
$G_{n-2}^{-1}$ ($1 \le n$). -/
theorem extendedEvenGramianClosure_eq_gramianSubmatrix {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    (u : Fin (2 * n + 1) → ℝ) :
    extendedEvenGramianClosure n χ u =
      dotProduct (momentSlice u (n + 1) n (by omega))
        ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega)) +
      χ * ((u ⟨2 * n, by omega⟩ - dotProduct (momentSlice u n n (by omega))
            ((gramianSubmatrix u n (by omega))⁻¹ *ᵥ momentSlice u n n (by omega))) /
          (u ⟨2 * (n - 1), by omega⟩ - dotProduct (momentSlice u (n - 1) (n - 1) (by omega))
            ((gramianSubmatrix u (n - 1) (by omega))⁻¹ *ᵥ
              momentSlice u (n - 1) (n - 1) (by omega)))) *
        (u ⟨2 * (n - 1) + 1, by omega⟩ - dotProduct (momentSlice u n (n - 1) (by omega))
          ((gramianSubmatrix u (n - 1) (by omega))⁻¹ *ᵥ
            momentSlice u (n - 1) (n - 1) (by omega))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [extendedEvenGramianClosure_of_one_le hn, evenGramianClosure_apply, sigmaDiag_def,
    sigmaDiag_def, sigmaSuper_def]; rfl

/-- Residual identity $\sigma_{n,n+1}(u, \mathcal{C}^{(\mathrm{ext})}(u)) =
\chi (\sigma_{n,n}/\sigma_{n-1,n-1})\,\sigma_{n-1,n}$ for $1 \le n$. -/
theorem sigmaSuper_snoc_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    (u : Fin (2 * n + 1) → ℝ) :
    sigmaSuper (Fin.snoc u (extendedEvenGramianClosure n χ u)) n (by omega) =
      χ * (sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega)) *
        sigmaSuper u (n - 1) (by omega) := by
  rw [sigmaSuper_snoc_eq_sub_evenGramianClosure, extendedEvenGramianClosure_of_one_le hn]; ring

/-- Algebraic characterization of `extendedEvenGramianClosure` via
$\sigma_{n,n+1}\,\sigma_{n-1,n-1} = \chi\,\sigma_{n,n}\,\sigma_{n-1,n}$ when
$\sigma_{n-1,n-1} \ne 0$. -/
theorem eq_extendedEvenGramianClosure_iff_sigmaSuper_of_ne_zero {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin (2 * n + 1) → ℝ} (hσ1 : sigmaDiag u (n - 1) (by omega) ≠ 0) (u_next : ℝ) :
    u_next = extendedEvenGramianClosure n χ u ↔
      sigmaSuper (Fin.snoc u u_next) n (by omega) * sigmaDiag u (n - 1) (by omega) =
        χ * sigmaDiag u n le_rfl * sigmaSuper u (n - 1) (by omega) := by
  rw [sigmaSuper_snoc_eq_sub_evenGramianClosure, extendedEvenGramianClosure_of_one_le hn]
  refine ⟨fun h ↦ by rw [h]; field_simp [hσ1]; ring, fun h ↦ ?_⟩
  have hdiv : u_next - evenGramianClosure n u =
      χ * (sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega)) *
        sigmaSuper u (n - 1) (by omega) := by
    apply mul_right_cancel₀ hσ1; rw [h]; field_simp [hσ1]
  linarith

/-- Characterization of `extendedEvenGramianClosure` on `realizableMoments (2 * n)`. -/
theorem eq_extendedEvenGramianClosure_iff_sigmaSuper {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) (u_next : ℝ) :
    u_next = extendedEvenGramianClosure n χ u ↔
      sigmaSuper (Fin.snoc u u_next) n (by omega) * sigmaDiag u (n - 1) (by omega) =
        χ * sigmaDiag u n le_rfl * sigmaSuper u (n - 1) (by omega) :=
  eq_extendedEvenGramianClosure_iff_sigmaSuper_of_ne_zero hn χ
    (sigmaDiag_pos_of_mem_realizableMoments hu (n - 1) (by omega)).ne' u_next

/-- Integral form of `extendedEvenGramianClosure` on realizing densities ($1 \le n$). -/
theorem eq_extendedEvenGramianClosure_iff_integral {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin (2 * n + 1) → ℝ} {f : ℝ → ℝ} (hf : IsDistributionDensity f)
    (hmom : ∀ k : Fin (2 * n + 1), distributionMoment f k = u k) :
    distributionMoment f (2 * n + 1) = extendedEvenGramianClosure n χ u ↔
      (∫ c : ℝ, (gramianOrthPoly u n (by omega)).eval c * c ^ (n + 1) * f c) *
        (∫ c : ℝ, (gramianOrthPoly u (n - 1) (by omega)).eval c * c ^ (n - 1) * f c) =
      χ * (∫ c : ℝ, (gramianOrthPoly u n (by omega)).eval c * c ^ n * f c) *
        (∫ c : ℝ, (gramianOrthPoly u (n - 1) (by omega)).eval c * c ^ n * f c) := by
  have hu : u ∈ realizableMoments (2 * n) := mem_realizableMoments_iff.mpr ⟨f, hf, hmom⟩
  let w : Fin (2 * n + 2) → ℝ := Fin.snoc u (distributionMoment f (2 * n + 1))
  have hwmom : ∀ j : Fin (2 * n + 2), distributionMoment f j = w j := fun j ↦
    Fin.lastCases (by simp [w]) (fun j₀ ↦ by simp [w, hmom j₀]) j
  have hint_n := sigmaSuper_eq_integral hf hwmom n (by omega)
  rw [gramianOrthPoly_snoc u (distributionMoment f (2 * n + 1)) n (by omega)] at hint_n
  have hs_prev := sigmaSuper_eq_integral hf hmom (n - 1) (by omega)
  rw [show (n - 1) + 1 = n by omega] at hs_prev
  rw [eq_extendedEvenGramianClosure_iff_sigmaSuper hn χ hu, hint_n,
    sigmaDiag_eq_integral hf hmom (n - 1) (by omega), sigmaDiag_eq_integral hf hmom n le_rfl,
    hs_prev]

/-- Invertibility of $G_{n-1}$ and $G_{n-2}$ automatically forces $\sigma_{n-1,n-1} \ne 0$. -/
theorem sigmaDiag_pred_ne_zero_of_isUnit {n : ℕ} (hn : 1 ≤ n) {u : Fin (2 * n + 1) → ℝ}
    (hG_cur : IsUnit (gramianSubmatrix u n (by omega)))
    (hG_prev : IsUnit (gramianSubmatrix u (n - 1) (by omega))) :
    sigmaDiag u (n - 1) (by omega) ≠ 0 := by
  rcases n with _ | m
  · omega
  · have hdet : (gramianMatrix u m (by omega)).det ≠ 0 := by
      rw [gramianMatrix_def]; exact ((Matrix.isUnit_iff_isUnit_det _).mp hG_cur).ne_zero
    rw [det_gramianMatrix_eq_mul_sigmaDiag u m (by omega) hG_prev] at hdet
    exact right_ne_zero_of_mul hdet

/-- Openness of the locus where both $G_{n-1}$ and $G_{n-2}$ are invertible. -/
theorem isOpen_domain_extendedEvenGramianClosure (n : ℕ) :
    IsOpen {u : Fin (2 * n + 1) → ℝ |
      IsUnit (gramianSubmatrix u n (by omega)) ∧
        IsUnit (gramianSubmatrix u (n - 1) (by omega))} :=
  (isOpen_isUnit_gramianSubmatrix n (by omega)).inter
    (isOpen_isUnit_gramianSubmatrix (n - 1) (by omega))

/-- $C^\infty$ smoothness of `extendedEvenGramianClosure n χ` where $G_{n-1}$ and $G_{n-2}$ are
invertible ($1 \le n$). -/
theorem contDiffAt_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin (2 * n + 1) → ℝ} (hG_cur : IsUnit (gramianSubmatrix u n (by omega)))
    (hG_prev : IsUnit (gramianSubmatrix u (n - 1) (by omega))) :
    ContDiffAt ℝ (⊤ : ℕ∞) (extendedEvenGramianClosure n χ) u := by
  have hσ_prev := sigmaDiag_pred_ne_zero_of_isUnit hn hG_cur hG_prev
  rw [funext (extendedEvenGramianClosure_of_one_le hn χ)]
  exact (contDiffAt_evenGramianClosure hG_cur).add
    (((contDiff_const.contDiffAt.mul ((contDiffAt_sigmaDiag le_rfl hG_cur).div
      (contDiffAt_sigmaDiag (by omega) hG_prev) hσ_prev))).mul
      (contDiffAt_sigmaSuper (by omega) hG_prev))

/-- $C^\infty$ smoothness of `extendedEvenGramianClosure n χ` on the open set where $G_{n-1}$ and
$G_{n-2}$ are invertible ($1 \le n$). -/
theorem contDiffOn_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (extendedEvenGramianClosure n χ)
      {u : Fin (2 * n + 1) → ℝ |
        IsUnit (gramianSubmatrix u n (by omega)) ∧
          IsUnit (gramianSubmatrix u (n - 1) (by omega))} :=
  fun _ ⟨hG_cur, hG_prev⟩ ↦
    (contDiffAt_extendedEvenGramianClosure hn χ hG_cur hG_prev).contDiffWithinAt

/-- `extendedEvenGramianClosure n χ` ($1 \le n$) is a smooth moment closure on $\mathcal{R}$. -/
theorem isMomentClosure_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    IsMomentClosure (2 * n) (extendedEvenGramianClosure n χ) :=
  isMomentClosure_iff.mpr fun _ hu ↦
    (contDiffAt_extendedEvenGramianClosure hn χ
      (posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)).isUnit
      (posDef_gramianSubmatrix_of_mem_realizableMoments hu (n - 1) (by omega)).isUnit
      ).contDiffWithinAt

/-- Explicit formula for `extendedEvenGramianClosure` at $M = 2$ ($n = 1$). -/
theorem extendedEvenGramianClosure_one (χ : ℝ) (u : Fin 3 → ℝ) :
    extendedEvenGramianClosure 1 χ u =
      u 2 * (u 0)⁻¹ * u 1 + χ * ((u 2 - u 1 * (u 0)⁻¹ * u 1) / u 0) * u 1 := by
  have hd1 : sigmaDiag u 1 le_rfl = u 2 - u 1 * (u 0)⁻¹ * u 1 := by
    rw [sigmaDiag_def, gramianSubmatrix_one, momentSlice_len_one, Matrix.inv_def]
    simp [Matrix.mulVec, dotProduct]; ring
  rw [extendedEvenGramianClosure_of_one_le le_rfl, evenGramianClosure_one, hd1,
    show sigmaDiag u (1 - 1) (by omega) = u 0 from sigmaDiag_zero u (by omega),
    show sigmaSuper u (1 - 1) (by omega) = u 1 from sigmaSuper_zero u (by omega)]

/-- Explicit $M = 4$ ($n = 2$) formula for `extendedEvenGramianClosure`. -/
theorem extendedEvenGramianClosure_two (χ : ℝ) (u : Fin 5 → ℝ) :
    extendedEvenGramianClosure 2 χ u =
      dotProduct ![u 3, u 4] ((!![u 0, u 1; u 1, u 2])⁻¹ *ᵥ ![u 2, u 3]) +
        χ * ((u 3 - u 2 * (u 0)⁻¹ * u 1) / (u 2 - u 1 * (u 0)⁻¹ * u 1)) *
          (u 4 - dotProduct ![u 2, u 3] ((!![u 0, u 1; u 1, u 2])⁻¹ *ᵥ ![u 2, u 3])) := by
  have hd2 : sigmaDiag u 2 le_rfl =
      u 4 - dotProduct ![u 2, u 3] ((!![u 0, u 1; u 1, u 2])⁻¹ *ᵥ ![u 2, u 3]) := by
    rw [sigmaDiag_def, gramianSubmatrix_two, momentSlice_len_two]; rfl
  have hd1 : sigmaDiag u 1 (by omega) = u 2 - u 1 * (u 0)⁻¹ * u 1 := by
    rw [sigmaDiag_def, gramianSubmatrix_one, momentSlice_len_one, Matrix.inv_def]
    simp [Matrix.mulVec, dotProduct]; ring
  have hs1 : sigmaSuper u 1 (by omega) = u 3 - u 2 * (u 0)⁻¹ * u 1 := by
    rw [sigmaSuper_def, gramianSubmatrix_one, momentSlice_len_one, momentSlice_len_one,
      Matrix.inv_def]; simp [Matrix.mulVec, dotProduct]; ring
  rw [extendedEvenGramianClosure_of_one_le (by omega), evenGramianClosure_two]
  change _ + χ * (sigmaDiag u 2 le_rfl / sigmaDiag u 1 _) * sigmaSuper u 1 _ = _
  rw [hd2, hd1, hs1, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Explicit $M = 6$ ($n = 3$) formula for `extendedEvenGramianClosure`. -/
theorem extendedEvenGramianClosure_three (χ : ℝ) (u : Fin 7 → ℝ) :
    let b := (!![u 0, u 1, u 2; u 1, u 2, u 3; u 2, u 3, u 4])⁻¹ *ᵥ ![u 3, u 4, u 5]
    let c := (!![u 0, u 1; u 1, u 2])⁻¹ *ᵥ ![u 2, u 3]
    extendedEvenGramianClosure 3 χ u =
      dotProduct ![u 4, u 5, u 6] b +
        χ * ((u 5 - dotProduct ![u 3, u 4] c) / (u 4 - dotProduct ![u 2, u 3] c)) *
          (u 6 - dotProduct ![u 3, u 4, u 5] b) := by
  intro b c
  have hd3 : sigmaDiag u 3 le_rfl = u 6 - dotProduct ![u 3, u 4, u 5] b := by
    rw [sigmaDiag_def, gramianSubmatrix_three, momentSlice_len_three]; rfl
  have hd2 : sigmaDiag u 2 (by omega) = u 4 - dotProduct ![u 2, u 3] c := by
    rw [sigmaDiag_def, gramianSubmatrix_two, momentSlice_len_two]; rfl
  have hs2 : sigmaSuper u 2 (by omega) = u 5 - dotProduct ![u 3, u 4] c := by
    rw [sigmaSuper_def, gramianSubmatrix_two, momentSlice_len_two, momentSlice_len_two]; rfl
  rw [extendedEvenGramianClosure_of_one_le (by omega), evenGramianClosure_three]
  change dotProduct ![u 4, u 5, u 6] b +
      χ * (sigmaDiag u 3 le_rfl / sigmaDiag u 2 _) * sigmaSuper u 2 _ = _
  rw [hd3, hd2, hs2, div_eq_mul_inv, div_eq_mul_inv]; ring

/-- Characteristic polynomial of `extendedEvenGramianClosure` on its smooth locus. -/
theorem closureCharPoly_extendedEvenGramianClosure_of_isUnit {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin (2 * n + 1) → ℝ} (hG_cur : IsUnit (gramianSubmatrix u n (by omega)))
    (hG_prev : IsUnit (gramianSubmatrix u (n - 1) (by omega)))
    (hσ_cur : sigmaDiag u n le_rfl ≠ 0) :
    closureCharPoly (extendedEvenGramianClosure n χ) u =
      gramianOrthPoly u n (by omega) *
        (gramianOrthPoly (Fin.snoc u (extendedEvenGramianClosure n χ u)) (n + 1) (by omega) -
          Polynomial.C (χ * (sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega))) *
            gramianOrthPoly u (n - 1) (by omega)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hσ_prev := sigmaDiag_pred_ne_zero_of_isUnit hn hG_cur hG_prev
  let w : Fin (2 * (m + 1) + 2) → ℝ := Fin.snoc u (extendedEvenGramianClosure (m + 1) χ u)
  have hdiff := (contDiffAt_extendedEvenGramianClosure hn χ hG_cur hG_prev).differentiableAt
    (by simp)
  have hsub : (fun w' : Fin (2 * (m + 1) + 2) → ℝ ↦
      w' (Fin.last (2 * (m + 1) + 1)) - extendedEvenGramianClosure (m + 1) χ (Fin.init w')) =
      fun w' ↦ sigmaSuper w' (m + 1) le_rfl -
        χ * ((sigmaDiag w' (m + 1) (by omega) * sigmaSuper w' m (by omega)) /
          sigmaDiag w' m (by omega)) := by
    ext w'; conv_lhs => rw [← Fin.snoc_init_self w', Fin.snoc_last, Fin.init_snoc,
      extendedEvenGramianClosure_of_one_le hn]
    have h1 := sigmaSuper_snoc_eq_sub_evenGramianClosure (m + 1) (Fin.init w')
      (w' (Fin.last (2 * (m + 1) + 1)))
    rw [Fin.snoc_init_self] at h1
    have hd_cur : sigmaDiag (Fin.init w') (m + 1) le_rfl = sigmaDiag w' (m + 1) (by omega) :=
      sigmaDiag_congr le_rfl (by omega) fun _ _ ↦ rfl
    have hd_prev : sigmaDiag (Fin.init w') m (by omega) = sigmaDiag w' m (by omega) :=
      sigmaDiag_congr (by omega) (by omega) fun _ _ ↦ rfl
    have hs_prev : sigmaSuper (Fin.init w') m (by omega) = sigmaSuper w' m (by omega) :=
      sigmaSuper_congr (by omega) (by omega) fun _ _ ↦ rfl
    change w' (Fin.last (2 * (m + 1) + 1)) - (evenGramianClosure (m + 1) (Fin.init w') +
      χ * (sigmaDiag (Fin.init w') (m + 1) le_rfl / sigmaDiag (Fin.init w') m _) *
        sigmaSuper (Fin.init w') m _) = _
    rw [hd_cur, hd_prev, hs_prev]
    linarith [h1, show χ * (sigmaDiag w' (m + 1) (by omega) / sigmaDiag w' m (by omega)) *
        sigmaSuper w' m (by omega) =
        χ * ((sigmaDiag w' (m + 1) (by omega) * sigmaSuper w' m (by omega)) /
          sigmaDiag w' m (by omega)) by ring]
  have hGw_cur : IsUnit (gramianSubmatrix w (m + 1) (by omega)) := by
    dsimp [w]; rwa [gramianSubmatrix_snoc]
  have hGw_prev : IsUnit (gramianSubmatrix w m (by omega)) := by
    dsimp [w]; rwa [gramianSubmatrix_snoc]
  have hσw_cur : sigmaDiag w (m + 1) (by omega) ≠ 0 := by dsimp [w]; rwa [sigmaDiag_snoc]
  have hσw_prev : sigmaDiag w m (by omega) ≠ 0 := by dsimp [w]; rwa [sigmaDiag_snoc]
  have hd_Sn := (contDiffAt_sigmaSuper (w := w) le_rfl hGw_cur).differentiableAt (by simp)
  have hd_Dn := (contDiffAt_sigmaDiag (w := w) (k := m + 1) (by omega) hGw_cur).differentiableAt
    (by simp)
  have hd_Sn1 := (contDiffAt_sigmaSuper (w := w) (k := m) (by omega) hGw_prev).differentiableAt
    (by simp)
  have hd_Dn1 := (contDiffAt_sigmaDiag (w := w) (k := m) (by omega) hGw_prev).differentiableAt
    (by simp)
  have hd_prod : DifferentiableAt ℝ (fun w' : Fin (2 * (m + 1) + 2) → ℝ ↦
      sigmaDiag w' (m + 1) (by omega) * sigmaSuper w' m (by omega)) w := hd_Dn.mul hd_Sn1
  have hd_quot : DifferentiableAt ℝ (fun w' : Fin (2 * (m + 1) + 2) → ℝ ↦
      (sigmaDiag w' (m + 1) (by omega) * sigmaSuper w' m (by omega)) /
        sigmaDiag w' m (by omega)) w := by
    simp_rw [div_eq_mul_inv]
    exact hd_prod.mul ((((contDiffAt_id (n := (⊤ : ℕ∞))
      (x := sigmaDiag w m (by omega))).inv hσw_prev).differentiableAt (by simp)).comp w hd_Dn1)
  rw [closureCharPoly_eq_momentGradPoly_sub hdiff (extendedEvenGramianClosure (m + 1) χ u), hsub,
    momentGradPoly_sub hd_Sn (hd_quot.const_mul χ), momentGradPoly_const_mul χ hd_quot,
    momentGradPoly_div hd_prod hd_Dn1 hσw_prev, momentGradPoly_mul hd_Dn hd_Sn1,
    momentGradPoly_sigmaSuper_eq_add (m + 1) le_rfl hGw_cur hσw_cur,
    momentGradPoly_sigmaDiag (m + 1) (by omega) hGw_cur,
    momentGradPoly_sigmaSuper_eq_add m (by omega) hGw_prev hσw_prev,
    momentGradPoly_sigmaDiag m (by omega) hGw_prev]
  dsimp only [w]
  rw [gramianOrthPoly_snoc u _ (m + 1) (by omega), gramianOrthPoly_snoc u _ m (by omega),
    sigmaDiag_snoc u _ (m + 1) le_rfl, sigmaDiag_snoc u _ m (by omega),
    sigmaSuper_snoc u _ m (by omega), sigmaSuper_snoc_extendedEvenGramianClosure hn χ u]
  set Dn := sigmaDiag u (m + 1) le_rfl; set Dn1 := sigmaDiag u (m + 1 - 1) (by omega)
  set Sn1 := sigmaSuper u (m + 1 - 1) (by omega); set pn := gramianOrthPoly u (m + 1) (by omega)
  set pn1 := gramianOrthPoly u (m + 1 - 1) (by omega)
  have hc1 : Polynomial.C ((χ * (Dn / Dn1) * Sn1) / Dn) = Polynomial.C (χ * Sn1 * Dn1⁻¹) := by
    congr 1; field_simp [hσ_cur, hσ_prev]
  have hinv_cancel : Polynomial.C Dn1 * Polynomial.C Dn1⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hσ_prev, map_one]
  have hc2 : Polynomial.C (Dn1 ^ 2)⁻¹ * (Polynomial.C Dn1 * (Polynomial.C Sn1 * (pn * pn) +
        Polynomial.C Dn * ((pn + Polynomial.C (Sn1 / Dn1) * pn1) * pn1)) -
      Polynomial.C (Dn * Sn1) * (pn1 * pn1)) =
      Polynomial.C (Sn1 * Dn1⁻¹) * (pn * pn) + Polynomial.C (Dn / Dn1) * (pn * pn1) := by
    rw [show Polynomial.C (Sn1 / Dn1) = Polynomial.C Sn1 * Polynomial.C Dn1⁻¹ by
        rw [div_eq_mul_inv, map_mul],
      show Polynomial.C (Dn / Dn1) = Polynomial.C Dn * Polynomial.C Dn1⁻¹ by
        rw [div_eq_mul_inv, map_mul],
      show Polynomial.C (Dn1 ^ 2)⁻¹ = Polynomial.C Dn1⁻¹ * Polynomial.C Dn1⁻¹ by
        rw [sq, mul_inv, map_mul], map_mul Polynomial.C Dn Sn1, map_mul Polynomial.C Sn1 Dn1⁻¹]
    linear_combination (norm := ring) (Polynomial.C Dn1⁻¹ * Polynomial.C Sn1 * (pn * pn) +
      Polynomial.C Dn1⁻¹ * Polynomial.C Dn * (pn * pn1) +
      Polynomial.C Dn1⁻¹ * Polynomial.C Dn1⁻¹ * Polynomial.C Dn * Polynomial.C Sn1 *
        (pn1 * pn1)) * hinv_cancel
  change _ - Polynomial.C χ * (Polynomial.C (Dn1 ^ 2)⁻¹ *
      (Polynomial.C Dn1 * (Polynomial.C Sn1 * (pn * pn) +
          Polynomial.C Dn * ((pn + Polynomial.C (Sn1 / Dn1) * pn1) * pn1)) -
        Polynomial.C (Dn * Sn1) * (pn1 * pn1))) = _
  rw [hc1, hc2, show Polynomial.C χ *
      (Polynomial.C (Sn1 * Dn1⁻¹) * (pn * pn) + Polynomial.C (Dn / Dn1) * (pn * pn1)) =
      Polynomial.C (χ * Sn1 * Dn1⁻¹) * (pn * pn) +
        Polynomial.C (χ * (Dn / Dn1)) * (pn * pn1) by simp only [map_mul]; ring]; ring

/-- **Characteristic polynomial of the extended even Gramian closure** ($1 \le n$):
$\mathcal{P}_{2n+1}^{(\mathrm{ext})}(z; u) = p_n(z)\bigl(p_{n+1}(z) -
\chi \frac{\sigma_{n,n}}{\sigma_{n-1,n-1}} p_{n-1}(z)\bigr)$. -/
theorem closureCharPoly_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    closureCharPoly (extendedEvenGramianClosure n χ) u =
      gramianOrthPoly u n (by omega) *
        (gramianOrthPoly (Fin.snoc u (extendedEvenGramianClosure n χ u)) (n + 1) (by omega) -
          Polynomial.C (χ * (sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega))) *
            gramianOrthPoly u (n - 1) (by omega)) :=
  closureCharPoly_extendedEvenGramianClosure_of_isUnit hn χ
    (posDef_gramianSubmatrix_of_mem_realizableMoments hu n (by omega)).isUnit
    (posDef_gramianSubmatrix_of_mem_realizableMoments hu (n - 1) (by omega)).isUnit
    (sigmaDiag_pos_of_mem_realizableMoments hu n le_rfl).ne'

private lemma closureCharPoly_extendedEven_eq_modified_monicThreeTerm {n : ℕ} (hn : 1 ≤ n)
    (χ : ℝ) {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    let w : Fin (2 * n + 2) → ℝ := Fin.snoc u (extendedEvenGramianClosure n χ u)
    closureCharPoly (extendedEvenGramianClosure n χ) u =
      monicThreeTermPoly (gramianThreeTermAlpha w) (gramianThreeTermBeta w) n *
        (monicThreeTermPoly (gramianThreeTermAlpha w) (gramianThreeTermBeta w) (n + 1) -
          Polynomial.C (χ * gramianThreeTermBeta w n) * monicThreeTermPoly
            (gramianThreeTermAlpha w) (gramianThreeTermBeta w) (n - 1)) := by
  intro w; have hw_pd := posDef_gramianMatrix_snoc hu (extendedEvenGramianClosure n χ u)
  have hβn : gramianThreeTermBeta w n =
      sigmaDiag u n le_rfl / sigmaDiag u (n - 1) (by omega) := by
    rw [gramianThreeTermBeta_of_le w hn (by omega)]; dsimp [w]
    rw [sigmaDiag_snoc, sigmaDiag_snoc]
  rw [closureCharPoly_extendedEvenGramianClosure hn χ hu, ← hβn,
    ← gramianOrthPoly_snoc u (extendedEvenGramianClosure n χ u) n (by omega),
    ← gramianOrthPoly_snoc u (extendedEvenGramianClosure n χ u) (n - 1) (by omega),
    gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := n) (by omega) hw_pd (by omega),
    gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := n) (by omega) hw_pd le_rfl,
    gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := n) (by omega) hw_pd (by omega)]

/-- **Strict hyperbolicity of `extendedEvenGramianClosure`** for $1 \le n$ and $\chi > -1$. -/
theorem isStrictlyHyperbolic_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) {χ : ℝ}
    (hχ : -1 < χ) : IsStrictlyHyperbolic (2 * n) (extendedEvenGramianClosure n χ) := by
  refine isStrictlyHyperbolic_iff.mpr
    ⟨isMomentClosure_extendedEvenGramianClosure hn χ, fun u hu ↦ ?_⟩
  have hw_pd := posDef_gramianMatrix_snoc hu (extendedEvenGramianClosure n χ u)
  rw [hasDistinctRealRoots_iff, closureCharPoly_extendedEven_eq_modified_monicThreeTerm hn χ hu]
  exact exists_strictMono_roots_mul_modified_monicThreeTerm hn
    (fun k hk1 hkn ↦ gramianThreeTermBeta_pos_of_posDef (by omega) hw_pd hk1 hkn) hχ

/-- At $\chi = -1$, $\mathcal{P}_{2n+1}^{(\mathrm{ext})}(z; u) = (z - \alpha_n)\,p_n(z)^2$. -/
theorem closureCharPoly_extendedEvenGramianClosure_neg_one {n : ℕ} (hn : 1 ≤ n)
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    let w : Fin (2 * n + 2) → ℝ := Fin.snoc u (extendedEvenGramianClosure n (-1) u)
    closureCharPoly (extendedEvenGramianClosure n (-1)) u =
      (Polynomial.X - Polynomial.C (gramianThreeTermAlpha w n)) *
        gramianOrthPoly u n (by omega) ^ 2 := by
  intro w; have hw_pd := posDef_gramianMatrix_snoc hu (extendedEvenGramianClosure n (-1) u)
  rw [closureCharPoly_extendedEven_eq_modified_monicThreeTerm hn (-1) hu,
    modified_monicThreeTerm_neg_one hn,
    ← gramianOrthPoly_eq_monicThreeTerm_of_posDef (N := n) (by omega) hw_pd (k := n) (by omega),
    gramianOrthPoly_snoc u _ n (by omega)]; ring

/-- At $\chi = -1$ and $1 \le n$, `closureCharPoly` never has $2n + 1$ distinct real roots. -/
theorem not_hasDistinctRealRoots_extendedEvenGramianClosure_neg_one {n : ℕ} (hn : 1 ≤ n)
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    ¬ HasDistinctRealRoots (2 * n + 1)
      (closureCharPoly (extendedEvenGramianClosure n (-1)) u) := by
  rw [hasDistinctRealRoots_iff,
    closureCharPoly_extendedEven_eq_modified_monicThreeTerm hn (-1) hu]
  exact not_exists_strictMono_roots_mul_modified_monicThreeTerm_neg_one hn _ _

/-- Sharpness of $\chi > -1$: `extendedEvenGramianClosure n (-1)` is not strictly hyperbolic. -/
theorem not_isStrictlyHyperbolic_extendedEvenGramianClosure_neg_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsStrictlyHyperbolic (2 * n) (extendedEvenGramianClosure n (-1)) := by
  intro hsh
  have hu : maxwellianMoments (2 * n) 1 0 1 ∈ realizableMoments (2 * n) :=
    maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one
  exact not_hasDistinctRealRoots_extendedEvenGramianClosure_neg_one hn hu
    ((isStrictlyHyperbolic_iff.mp hsh).2 _ hu)

/-! ### Part 5: Gauge Invariance, Equilibrium Preservation, and Structure Preservation -/

private lemma closureCharPoly_ext_sub {m : ℕ} (χ : ℝ) {u : Fin (2 * (m + 1) + 1) → ℝ}
    (hu : u ∈ realizableMoments (2 * (m + 1))) :
    let w : Fin (2 * (m + 1) + 2) → ℝ := Fin.snoc u (extendedEvenGramianClosure (m + 1) χ u)
    closureCharPoly (extendedEvenGramianClosure (m + 1) χ) u =
      gramianOrthPoly w (m + 1) (by omega) * gramianOrthPoly w (m + 2) (by omega) -
        (χ * (sigmaDiag u (m + 1) le_rfl / sigmaDiag u m (by omega))) •
          (gramianOrthPoly w m (by omega) * gramianOrthPoly w (m + 1) (by omega)) := by
  intro w; rw [closureCharPoly_extendedEvenGramianClosure (n := m + 1) (by omega) χ hu]; dsimp [w]
  rw [gramianOrthPoly_snoc u _ (m + 1) (by omega), gramianOrthPoly_snoc u _ m (by omega),
    Polynomial.smul_eq_C_mul]; ring

/-- First gauge-invariance functional vanishes on `extendedEvenGramianClosure` for all $\chi$. -/
theorem closedMomentFunctional_extendedEvenGramianClosure_charPoly {n : ℕ} (hn : 1 ≤ n) (χ : ℝ)
    {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    closedMomentFunctional (extendedEvenGramianClosure n χ) u
      (closureCharPoly (extendedEvenGramianClosure n χ) u) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [closureCharPoly_ext_sub χ hu, map_sub, map_smul,
    (closed_prod_orth (C := extendedEvenGramianClosure (m + 1) χ) hu le_rfl).1,
    (closed_prod_orth (C := extendedEvenGramianClosure (m + 1) χ) hu (Nat.le_succ m)).1,
    smul_zero, sub_self]

/-- Second gauge-invariance functional on `extendedEvenGramianClosure` equals
$(n + 1 - \chi n)\,\sigma_{n,n}(u)$. -/
theorem closedMomentFunctional_extendedEvenGramianClosure_derivative_charPoly {n : ℕ} (hn : 1 ≤ n)
    (χ : ℝ) {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    closedMomentFunctional (extendedEvenGramianClosure n χ) u
      (Polynomial.derivative (closureCharPoly (extendedEvenGramianClosure n χ) u)) =
      ((n : ℝ) + 1 - χ * (n : ℝ)) * sigmaDiag u n le_rfl := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hσ_prev := (sigmaDiag_pos_of_mem_realizableMoments hu m (by omega)).ne'
  rw [closureCharPoly_ext_sub χ hu, map_sub, Polynomial.derivative_smul, map_sub, map_smul,
    smul_eq_mul, (closed_prod_orth (C := extendedEvenGramianClosure (m + 1) χ) hu le_rfl).2.1,
    (closed_prod_orth (C := extendedEvenGramianClosure (m + 1) χ) hu (Nat.le_succ m)).2.1]
  push_cast; field_simp [hσ_prev]

/-- Third gauge-invariance functional vanishes on `extendedEvenGramianClosure` for all $\chi$. -/
theorem closedMomentFunctional_extendedEvenGramianClosure_X_mul_derivative_charPoly {n : ℕ}
    (hn : 1 ≤ n) (χ : ℝ) {u : Fin (2 * n + 1) → ℝ} (hu : u ∈ realizableMoments (2 * n)) :
    closedMomentFunctional (extendedEvenGramianClosure n χ) u
      (Polynomial.X *
        Polynomial.derivative (closureCharPoly (extendedEvenGramianClosure n χ) u)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [closureCharPoly_ext_sub χ hu, map_sub, Polynomial.derivative_smul, mul_sub, mul_smul_comm,
    map_sub, map_smul, smul_eq_mul,
    (closed_prod_orth (C := extendedEvenGramianClosure (m + 1) χ) hu le_rfl).2.2,
    (closed_prod_orth (C := extendedEvenGramianClosure (m + 1) χ) hu (Nat.le_succ m)).2.2,
    sigmaSuper_snoc_extendedEvenGramianClosure hn χ u, sigmaSuper_snoc u _ m (by omega)]
  change χ * (sigmaDiag u (m + 1) le_rfl / sigmaDiag u m _) * sigmaSuper u m _ -
      χ * (sigmaDiag u (m + 1) le_rfl / sigmaDiag u m _) * sigmaSuper u m _ = 0
  exact sub_self _

/-- **Uniqueness of gauge invariance**: `extendedEvenGramianClosure n χ` ($1 \le n$) is
gauge-invariant if and only if $\chi = \frac{n + 1}{n}$. -/
theorem isGaugeInvariantClosure_extendedEvenGramianClosure_iff {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    IsGaugeInvariantClosure (2 * n) (extendedEvenGramianClosure n χ) ↔
      χ = ((n : ℝ) + 1) / (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [isGaugeInvariantClosure_iff_charPoly_conditions
    (isMomentClosure_extendedEvenGramianClosure hn χ)]
  constructor
  · intro hall
    have hu : maxwellianMoments (2 * n) 1 0 1 ∈ realizableMoments (2 * n) :=
      maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one
    have h2 := (hall _ hu).2.1
    rw [closedMomentFunctional_extendedEvenGramianClosure_derivative_charPoly hn χ hu] at h2
    have hlin : (n : ℝ) + 1 - χ * (n : ℝ) = 0 :=
      (mul_eq_zero.mp h2).resolve_right (sigmaDiag_pos_of_mem_realizableMoments hu n le_rfl).ne'
    exact eq_div_of_mul_eq hn0 (by linarith)
  · rintro rfl u hu
    refine ⟨closedMomentFunctional_extendedEvenGramianClosure_charPoly hn _ hu, ?_,
      closedMomentFunctional_extendedEvenGramianClosure_X_mul_derivative_charPoly hn _ hu⟩
    rw [closedMomentFunctional_extendedEvenGramianClosure_derivative_charPoly hn _ hu,
      div_mul_cancel₀ _ hn0, sub_self, zero_mul]

/-- **Gauge invariance of `extendedEvenGramianClosure` at $\chi = \frac{n+1}{n}$** ($1 \le n$). -/
theorem isGaugeInvariantClosure_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    IsGaugeInvariantClosure (2 * n) (extendedEvenGramianClosure n (((n : ℝ) + 1) / (n : ℝ))) :=
  (isGaugeInvariantClosure_extendedEvenGramianClosure_iff hn _).mpr rfl

/-- `extendedEvenGramianClosure n χ` preserves every even distribution density for all $\chi$. -/
theorem isEquilibriumPreservingFor_even_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    IsEquilibriumPreservingFor (2 * n) {f : ℝ → ℝ | ∀ c, f (-c) = f c}
      (extendedEvenGramianClosure n χ) := by
  refine isEquilibriumPreservingFor_iff.mpr
    ⟨isMomentClosure_extendedEvenGramianClosure hn χ, fun f heven hf ↦ ?_⟩
  let u : Fin (2 * n + 1) → ℝ := fun k ↦ distributionMoment f k
  have hσ_prev : sigmaSuper u (n - 1) (by omega) = 0 :=
    sigmaSuper_eq_zero_of_even_density hf heven (fun _ ↦ rfl) (n - 1) (by omega)
  change distributionMoment f (2 * n + 1) = extendedEvenGramianClosure n χ u
  rw [extendedEvenGramianClosure_of_one_le hn, hσ_prev, mul_zero, add_zero]
  exact (isEquilibriumPreservingFor_iff.mp
    (isEquilibriumPreservingFor_even_evenGramianClosure n)).2 f heven hf

/-- `extendedEvenGramianClosure n χ` preserves centered Maxwellian equilibria for all $\chi$. -/
theorem isCenteredGaussianEquilibriumPreserving_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n)
    (χ : ℝ) :
    IsCenteredGaussianEquilibriumPreserving (2 * n) (extendedEvenGramianClosure n χ) := by
  refine isCenteredGaussianEquilibriumPreserving_iff.mpr
    ⟨isMomentClosure_extendedEvenGramianClosure hn χ, fun ρ θ hρ hθ ↦ ?_⟩
  rw [maxwellianMoments_def]
  exact (isEquilibriumPreservingFor_iff.mp
    (isEquilibriumPreservingFor_even_extendedEvenGramianClosure hn χ)).2 _
    (fun c ↦ by simp [maxwellianDensity_apply]) (isDistributionDensity_maxwellianDensity hρ hθ)

/-- **Gaussian equilibrium preservation of `extendedEvenGramianClosure`** at
$\chi = \frac{n+1}{n}$ across all Maxwellians $(\rho, v, \theta)$ ($1 \le n$). -/
theorem isGaussianEquilibriumPreserving_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    IsGaussianEquilibriumPreserving (2 * n)
      (extendedEvenGramianClosure n (((n : ℝ) + 1) / (n : ℝ))) :=
  isGaussianEquilibriumPreserving_of_gaugeInvariant_of_std
    (isGaugeInvariantClosure_extendedEvenGramianClosure hn)
    ((isCenteredGaussianEquilibriumPreserving_iff.mp
      (isCenteredGaussianEquilibriumPreserving_extendedEvenGramianClosure hn _)).2
      1 1 zero_lt_one zero_lt_one)

/-- Full Gaussian equilibrium preservation holds for `extendedEvenGramianClosure n χ` ($1 \le n$)
if and only if $\chi = \frac{n + 1}{n}$. -/
theorem isGaussianEquilibriumPreserving_extendedEvenGramianClosure_iff {n : ℕ} (hn : 1 ≤ n)
    (χ : ℝ) :
    IsGaussianEquilibriumPreserving (2 * n) (extendedEvenGramianClosure n χ) ↔
      χ = ((n : ℝ) + 1) / (n : ℝ) := by
  refine ⟨fun hpres ↦ ?_,
    fun hχ ↦ hχ ▸ isGaussianEquilibriumPreserving_extendedEvenGramianClosure hn⟩
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hu : maxwellianMoments (2 * n) 1 0 1 ∈ realizableMoments (2 * n) :=
    maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one
  have h0 := closedMomentFunctional_derivative_charPoly_stdMaxwellian_eq_zero hpres
  rw [closedMomentFunctional_extendedEvenGramianClosure_derivative_charPoly hn χ hu] at h0
  have hlin : (n : ℝ) + 1 - χ * (n : ℝ) = 0 :=
    (mul_eq_zero.mp h0).resolve_right (sigmaDiag_pos_of_mem_realizableMoments hu n le_rfl).ne'
  exact eq_div_of_mul_eq hn0 (by linarith)

/-- **Structure preservation of `extendedEvenGramianClosure n ((n + 1) / n)`** ($1 \le n$). -/
theorem isStructurePreserving_extendedEvenGramianClosure {n : ℕ} (hn : 1 ≤ n) :
    IsStructurePreserving (2 * n) (extendedEvenGramianClosure n (((n : ℝ) + 1) / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hχ_pos : 0 < (((n : ℝ) + 1) / (n : ℝ)) := by positivity
  exact isStructurePreserving_iff.mpr
    ⟨isStrictlyHyperbolic_extendedEvenGramianClosure hn (by linarith),
     isGaugeInvariantClosure_extendedEvenGramianClosure hn,
     isGaussianEquilibriumPreserving_extendedEvenGramianClosure hn⟩

/-- Uniqueness of the structure-preserving parameter $\chi = \frac{n+1}{n}$ ($1 \le n$). -/
theorem isStructurePreserving_extendedEvenGramianClosure_iff {n : ℕ} (hn : 1 ≤ n) (χ : ℝ) :
    IsStructurePreserving (2 * n) (extendedEvenGramianClosure n χ) ↔
      χ = ((n : ℝ) + 1) / (n : ℝ) :=
  ⟨fun hS ↦ (isGaugeInvariantClosure_extendedEvenGramianClosure_iff hn χ).mp
    hS.isGaugeInvariantClosure,
   fun hχ ↦ hχ ▸ isStructurePreserving_extendedEvenGramianClosure hn⟩

/-- Non-degenerate intended-domain witness at $M = 4$ ($n = 2$, $\chi = \frac{3}{2}$) on the
shifted Maxwellian moment vector $u = (1, 1, 2, 4, 10) \in \mathrm{realizableMoments}(4)$. -/
theorem structurePreserving_witness_extendedEvenGramianClosure_two :
    let C := extendedEvenGramianClosure 2 (3 / 2)
    let u := maxwellianMoments 4 1 1 1
    u ∈ realizableMoments 4 ∧
      IsStructurePreserving 4 C ∧
      C u = 26 ∧
      C u = distributionMoment (maxwellianDensity 1 1 1) 5 ∧
      ∃ P : Matrix (Fin 5) (Fin 5) ℝ, IsUnit P ∧ ∃ r : Fin 5 → ℝ, StrictMono r ∧
        P⁻¹ * fluxJacobian C u * P = Matrix.diagonal r := by
  intro C u
  have hu : u ∈ realizableMoments 4 :=
    maxwellianMoments_mem_realizableMoments zero_lt_one zero_lt_one
  have hchi : (3 / 2 : ℝ) = (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) := by norm_num
  have hSP : IsStructurePreserving 4 C := by
    dsimp [C]; rw [hchi]
    exact isStructurePreserving_extendedEvenGramianClosure (n := 2) (by omega)
  have heq : distributionMoment (maxwellianDensity 1 1 1) 5 = C u :=
    (isGaussianEquilibriumPreserving_iff.mp hSP.isGaussianEquilibriumPreserving).2
      1 1 1 zero_lt_one zero_lt_one
  refine ⟨hu, hSP, ?_, heq.symm,
    exists_invertible_diagonalization_fluxJacobian hSP.isStrictlyHyperbolic hu⟩
  rw [← heq, distributionMoment_maxwellian_one_one_one_five]

end Papers.arxiv_2407_05894
