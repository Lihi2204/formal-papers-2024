module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqi Ma, Jin Zhang, Xinyi Feng, Chunxiao
   Zhang, "Supercloseness of the DDG method for a singularly perturbed convection diffusion
   problem on Shishkin mesh", arXiv:2402.08912 (v1), https://arxiv.org/abs/2402.08912. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08912.BrokenSpace

import PaperLib.Analysis.Approximation.LegendreProjection
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Topology.Algebra.Polynomial

/-!
# Direct Discontinuous Galerkin Scheme, Inverse Inequalities, and Energy Norms

This module formalizes one-dimensional polynomial inverse inequalities on mesh cells, the direct
discontinuous Galerkin (DDG) diffusive and upwind-biased convective numerical fluxes, the DDG
bilinear forms and weak formulation, the global and coarse/fine submesh DDG energy norms, and the
Shishkin-mesh penalty schedules for `arXiv:2402.08912v1`.

## Main declarations

- `Papers.arxiv_2402_08912.polyDerivInvConst`, `polyDerivSupInvConst`,
  `poly_eval_sq_le_of_degree_lt`, `abs_poly_eval_le_cellNorm`, `cellNorm_poly_derivative_le`:
  constructive 1D polynomial $L^\infty$-to-$L^2$ and $H^1$-to-$L^2$ inverse inequalities and
  `dgSpace` cell/trace counterparts.
- `Papers.arxiv_2402_08912.ddgDiffusiveFlux`, `ddgDiffusiveFluxLiteral`, `upwindTrace`,
  `upwindFlux`: repaired boundary-penalized DDG diffusive flux, literal boundary-unpenalized flux,
  and upwind-biased convective flux.
- `Papers.arxiv_2402_08912.ddgB1`, `ddgB2`, `ddgB3`, `ddgBilin`, `ddgRhs`, `IsDDGSolution`:
  DDG bilinear forms, right-hand side functional, Section 5 convective-reactive identity, and
  discrete weak solution predicate.
- `Papers.arxiv_2402_08912.ddgEnergyNorm`, `ddgCoarseEnergyNorm`, `ddgFineEnergyNorm`:
  global and coarse/fine subpartition DDG energy norms, Minkowski triangle inequalities, and
  coarse/fine decomposition bounds.
- `Papers.arxiv_2402_08912.penaltyScheduleThm3`, `penaltyScheduleThm4Literal`,
  `penaltyScheduleThm4`: penalty parameter schedules on $N$-cell Shishkin partitions.

## Source correspondence

- Section 3.1 (`\label{eq:weak form-1d}`,
  `lines 285–323`): DDG weak formulation, diffusive flux $\widehat{w_h}$, and upwind-biased
  convective flux $\widetilde{w_h}$.
- Section 3.3 (`\label{eq:energy norm}`, `lines 444–466`): DDG energy norm
  $\Vert \cdot \Vert_E$ and penalty schedule $\beta_{0, j}$.
- Section 4.2 & Section 5 (`lines 666–682`, `line 829`, `lines 1130–1136`,
  `lines 1255–1265`): polynomial inverse inequalities (Ciarlet 2002, Theorem 3.2.6), submesh
  energy norms, alternative representation of $B_2 + B_3$, and high-order penalty schedule.

## Formalization Notes

- In `\eqref{eq:A-1}` (`lines 303–304`), omitting the boundary penalty term
  $(\beta_{0, j} / \Delta h_j) [w_h]_j$ at $j = 0$ and $j = N$ breaks Definition 1 and Lemma 4 on
  nonzero boundary jumps; `ddgDiffusiveFlux` includes the standard boundary penalty matching
  `\eqref{eq:energy norm}`, `\eqref{eq:A-4}`, and `\eqref{eq:Arrr-4}`, while
  `ddgDiffusiveFluxLiteral` records the literal formula and coincides with `ddgDiffusiveFlux` on
  continuous functions vanishing at $a$ and $b$.
- In `\eqref{eq:Arrr-4}` (`line 1261`), $\beta_{0, N/2} = \beta_1^2 N^{-1} \to 0$ loses coercivity
  at the transition node; `penaltyScheduleThm4Literal` records `\eqref{eq:Arrr-4}` verbatim and
  `penaltyScheduleThm4` retains a uniform positive transition weight $\kappa_0$.
-/

public section

namespace Papers.arxiv_2402_08912

open MeasureTheory Set Filter Polynomial
open scoped Topology ENNReal ContDiff

/-! ### 1. Constructive One-Dimensional Polynomial Inverse Inequalities -/

section InverseInequalities

private lemma sum_range_two_mul_add_one (n : ℕ) :
    (∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1)) = (n : ℝ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma unit_eval_sq_le_of_degree_lt {p : ℝ[X]} {n : ℕ}
    (hp : p.degree < (n : WithBot ℕ)) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (p.eval t) ^ 2 ≤ (n : ℝ) ^ 2 * ∫ s in (0 : ℝ)..1, (p.eval s) ^ 2 := by
  have hf : IntervalIntegrable (fun s ↦ p.eval s) volume 0 1 := p.continuous.intervalIntegrable 0 1
  have hf2 : IntervalIntegrable (fun s ↦ (p.eval s) ^ 2) volume 0 1 :=
    (p.continuous.pow 2).intervalIntegrable 0 1
  rw [← Polynomial.legendreProj_eval_eq_of_degree_lt hp t, Polynomial.legendreProj_apply]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
    (fun m ↦ Polynomial.legendreCoeff (fun s ↦ p.eval s) m)
    (fun m ↦ Polynomial.shiftedLegendreOrthonormal m t)
  have hphi : (∑ m ∈ Finset.range n, (Polynomial.shiftedLegendreOrthonormal m t) ^ 2) ≤
      (n : ℝ) ^ 2 := by
    rw [← sum_range_two_mul_add_one n]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    calc (Polynomial.shiftedLegendreOrthonormal m t) ^ 2
        = |Polynomial.shiftedLegendreOrthonormal m t| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (2 * (m : ℝ) + 1)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (Polynomial.abs_shiftedLegendreOrthonormal_le m ht) 2
      _ = 2 * (m : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hbessel := Polynomial.sum_legendreCoeff_sq_le_integral_sq hf hf2 n
  exact hcs.trans ((mul_le_mul hbessel hphi (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)).trans_eq (mul_comm _ _))

private lemma abs_derivative_legendre_eval_le :
    ∀ (m : ℕ) {s : ℝ}, s ∈ Set.Icc (-1 : ℝ) 1 →
      |(Polynomial.derivative (Polynomial.legendre m)).eval s| ≤ (m : ℝ) * ((m : ℝ) + 1) / 2
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | m + 2, s, hs => by
    have hrec := congr_arg (Polynomial.eval s) (Polynomial.derivative_legendre_succ_two_sub m)
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hrec
    have heq : (Polynomial.derivative (Polynomial.legendre (m + 2))).eval s =
        (Polynomial.derivative (Polynomial.legendre m)).eval s +
          (2 * (m : ℝ) + 3) * (Polynomial.legendre (m + 1)).eval s := by linarith
    have hm_pos : 0 ≤ 2 * (m : ℝ) + 3 := by positivity
    have ih := abs_derivative_legendre_eval_le m hs
    have hleg := Polynomial.abs_legendre_eval_le_one (m + 1) hs
    rw [heq]
    calc |(Polynomial.derivative (Polynomial.legendre m)).eval s +
            (2 * (m : ℝ) + 3) * (Polynomial.legendre (m + 1)).eval s|
        ≤ |(Polynomial.derivative (Polynomial.legendre m)).eval s| +
            |(2 * (m : ℝ) + 3) * (Polynomial.legendre (m + 1)).eval s| := abs_add_le _ _
      _ = |(Polynomial.derivative (Polynomial.legendre m)).eval s| +
            (2 * (m : ℝ) + 3) * |(Polynomial.legendre (m + 1)).eval s| := by
          rw [abs_mul, abs_of_nonneg hm_pos]
      _ ≤ (m : ℝ) * ((m : ℝ) + 1) / 2 + (2 * (m : ℝ) + 3) * 1 := by gcongr
      _ = ((m + 2 : ℕ) : ℝ) * (((m + 2 : ℕ) : ℝ) + 1) / 2 := by push_cast; ring

private lemma degree_lt_succ_of_natDegree_le {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    p.degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  by_cases hp0 : p = 0
  · simp [hp0]
  · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]; omega

private lemma degree_lt_of_natDegree_lt {p : ℝ[X]} {k : ℕ} (hp : p.natDegree < k) :
    p.degree < (k : WithBot ℕ) := by
  by_cases hp0 : p = 0
  · rw [hp0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
  · rwa [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt]

private lemma natDegree_derivative_le_self (p : ℝ[X]) : p.derivative.natDegree ≤ p.natDegree :=
  (Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)

private lemma unit_derivative_eval_sq_le (k : ℕ) {p : ℝ[X]} (hp : p.natDegree ≤ k)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (p.derivative.eval t) ^ 2 ≤
      (((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1)) ^ 2 * ∫ s in (0 : ℝ)..1, (p.eval s) ^ 2 := by
  have hdeg := degree_lt_succ_of_natDegree_le hp
  have hf : IntervalIntegrable (fun s ↦ p.eval s) volume 0 1 := p.continuous.intervalIntegrable 0 1
  have hf2 : IntervalIntegrable (fun s ↦ (p.eval s) ^ 2) volume 0 1 :=
    (p.continuous.pow 2).intervalIntegrable 0 1
  let Φ : ℕ → ℝ[X] := fun m ↦ Polynomial.C (Real.sqrt (2 * (m : ℝ) + 1)) *
    (Polynomial.legendre m).comp (Polynomial.C 2 * Polynomial.X - 1)
  have hp_eq : p = ∑ m ∈ Finset.range (k + 1),
      Polynomial.C (Polynomial.legendreCoeff (fun s ↦ p.eval s) m) * Φ m := by
    apply Polynomial.funext; intro x
    rw [← Polynomial.legendreProj_eval_eq_of_degree_lt hdeg x, Polynomial.legendreProj_apply,
      Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun m _ ↦ by simp [Φ, Polynomial.shiftedLegendreOrthonormal_def]
  have hdp : p.derivative.eval t = ∑ m ∈ Finset.range (k + 1),
      Polynomial.legendreCoeff (fun s ↦ p.eval s) m * (Φ m).derivative.eval t := by
    conv_lhs => rw [hp_eq]
    rw [Polynomial.derivative_sum, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Polynomial.derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [hdp]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (k + 1))
    (fun m ↦ Polynomial.legendreCoeff (fun s ↦ p.eval s) m) (fun m ↦ (Φ m).derivative.eval t)
  have hs_mem : 2 * t - 1 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hΦd_sq : ∀ m ∈ Finset.range (k + 1), ((Φ m).derivative.eval t) ^ 2 ≤
      (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) := fun m hm ↦ by
    have hmk : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hder : (Φ m).derivative = Polynomial.C (2 * Real.sqrt (2 * (m : ℝ) + 1)) *
        (Polynomial.derivative (Polynomial.legendre m)).comp
          (Polynomial.C 2 * Polynomial.X - 1) := by
      dsimp [Φ]; rw [Polynomial.derivative_C_mul, Polynomial.derivative_comp]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, Polynomial.derivative_X, mul_one, zero_add, Polynomial.derivative_one, sub_zero]
      ext r; simp only [Polynomial.coeff_C_mul, mul_comm (Real.sqrt _), mul_assoc]
    have habs_m : |(Φ m).derivative.eval t| ≤
        Real.sqrt (2 * (m : ℝ) + 1) * ((m : ℝ) * ((m : ℝ) + 1)) := by
      rw [hder, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      have hsqrt_nn : 0 ≤ 2 * Real.sqrt (2 * (m : ℝ) + 1) := by positivity
      rw [abs_mul, abs_of_nonneg hsqrt_nn]
      exact (mul_le_mul_of_nonneg_left (abs_derivative_legendre_eval_le m hs_mem)
        hsqrt_nn).trans_eq (by ring)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have h2m : 2 * (m : ℝ) + 1 ≤ 2 * (k : ℝ) + 1 := by linarith
    have hm1 : (m : ℝ) + 1 ≤ (k : ℝ) + 1 := by linarith
    calc ((Φ m).derivative.eval t) ^ 2 = |(Φ m).derivative.eval t| ^ 2 := (sq_abs _).symm
      _ ≤ (Real.sqrt (2 * (m : ℝ) + 1) * ((m : ℝ) * ((m : ℝ) + 1))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) habs_m 2
      _ = (2 * (m : ℝ) + 1) * ((m : ℝ) ^ 2 * ((m : ℝ) + 1) ^ 2) := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ (2 * (k : ℝ) + 1) * ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by gcongr
      _ = (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) := by ring
  have hsum_d : (∑ m ∈ Finset.range (k + 1), ((Φ m).derivative.eval t) ^ 2) ≤
      (((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1)) ^ 2 := by
    refine (Finset.sum_le_sum hΦd_sq).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have hfac : 0 ≤ ((k : ℝ) + 1) ^ 3 * (2 * (k : ℝ) + 1) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hbessel := Polynomial.sum_legendreCoeff_sq_le_integral_sq hf hf2 (k + 1)
  exact hcs.trans ((mul_le_mul hbessel hsum_d (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)).trans_eq (mul_comm _ _))

/-- Explicit mesh-independent constant in the 1D polynomial $H^1$-to-$L^2$ inverse inequality
$\Vert p' \Vert_{I_j} \le C_{\mathrm{inv}}(k) h_j^{-1} \Vert p \Vert_{I_j}$. -/
noncomputable def polyDerivInvConst (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1)

/-- Definitional unfolding of `polyDerivInvConst`. -/
theorem polyDerivInvConst_def (k : ℕ) :
    polyDerivInvConst k = ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) := by rfl

/-- Strict positivity `0 < polyDerivInvConst k` for every polynomial degree `k : ℕ`. -/
theorem polyDerivInvConst_pos (k : ℕ) : 0 < polyDerivInvConst k := by
  rw [polyDerivInvConst_def]; positivity

/-- Explicit mesh-independent constant in the 1D polynomial derivative $L^\infty$-to-$L^2$ inverse
inequality $|p'(x)| \le C_{\mathrm{sup}}(k) h_j^{-3/2} \Vert p \Vert_{I_j}$. -/
noncomputable def polyDerivSupInvConst (k : ℕ) : ℝ := ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1)

/-- Definitional unfolding of `polyDerivSupInvConst`. -/
theorem polyDerivSupInvConst_def (k : ℕ) :
    polyDerivSupInvConst k = ((k : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) := by rfl

/-- Strict positivity `0 < polyDerivSupInvConst k` for every polynomial degree `k : ℕ`. -/
theorem polyDerivSupInvConst_pos (k : ℕ) : 0 < polyDerivSupInvConst k := by
  rw [polyDerivSupInvConst_def]; positivity

section CellPolyInverse

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

private lemma rescale_poly_unit_integral (j : Fin N) (p : ℝ[X]) :
    (∫ s in (0 : ℝ)..1, ((p.comp (Polynomial.C (P.cellLen j) * Polynomial.X +
        Polynomial.C (P.node j.castSucc))).eval s) ^ 2) =
      (P.cellLen j)⁻¹ * cellNormSq P j (fun y ↦ p.eval y) := by
  have hcongr : (fun s : ℝ ↦ ((p.comp (Polynomial.C (P.cellLen j) * Polynomial.X +
      Polynomial.C (P.node j.castSucc))).eval s) ^ 2) =
      fun s : ℝ ↦ (p.eval (P.cellLen j * s + P.node j.castSucc)) ^ 2 := by ext s; simp
  rw [hcongr, intervalIntegral.integral_comp_mul_add (fun y ↦ (p.eval y) ^ 2) (P.cellLen_ne_zero j),
    mul_zero, zero_add, mul_one, Partition1D.cellLen_def, sub_add_cancel,
    ← Partition1D.cellLen_def, smul_eq_mul, cellNormSq_eq_intervalIntegral]

private lemma rpow_neg_half_eq_inv_sqrt {h : ℝ} (hh : 0 < h) :
    h ^ (-(1 / 2 : ℝ)) = (Real.sqrt h)⁻¹ := by
  rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]

private lemma rpow_neg_three_halves_eq {h : ℝ} (hh : 0 < h) :
    h ^ (-(3 / 2 : ℝ)) = h⁻¹ * (Real.sqrt h)⁻¹ := by
  rw [show (-(3 / 2 : ℝ)) = (-1 : ℝ) + (-(1 / 2 : ℝ)) by norm_num,
    Real.rpow_add hh, Real.rpow_neg_one, rpow_neg_half_eq_inv_sqrt hh]

private lemma affine_natDegree_le_one (c d : ℝ) :
    (Polynomial.C c * Polynomial.X + Polynomial.C d).natDegree ≤ 1 :=
  (Polynomial.natDegree_add_C).trans_le
    ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)

/-- Sharp squared 1D polynomial $L^\infty$-to-$L^2$ inverse inequality on `P.closedCell j` for any
polynomial `p : ℝ[X]` of degree `< k`. -/
theorem poly_eval_sq_le_of_degree_lt (j : Fin N) {k : ℕ} {p : ℝ[X]}
    (hp : p.degree < (k : WithBot ℕ)) {x : ℝ} (hx : x ∈ P.closedCell j) :
    (p.eval x) ^ 2 ≤ (k : ℝ) ^ 2 / P.cellLen j * cellNormSq P j (fun y ↦ p.eval y) := by
  have hh_pos : 0 < P.cellLen j := P.cellLen_pos j
  let L : ℝ[X] := Polynomial.C (P.cellLen j) * Polynomial.X + Polynomial.C (P.node j.castSucc)
  have hq_deg : (p.comp L).degree < (k : WithBot ℕ) := by
    by_cases hp0 : p = 0
    · rw [hp0, Polynomial.zero_comp, Polynomial.degree_zero]; exact WithBot.bot_lt_coe k
    · rw [Polynomial.degree_eq_natDegree hp0, Nat.cast_lt] at hp
      exact degree_lt_of_natDegree_lt ((Polynomial.natDegree_comp_le).trans_lt
        ((Nat.mul_le_mul_left _ (affine_natDegree_le_one _ _)).trans_lt (by omega)))
  have ht_mem : (x - P.node j.castSucc) / P.cellLen j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Partition1D.mem_closedCell] at hx; have := P.cellLen_def j
    exact ⟨div_nonneg (by linarith) hh_pos.le, (div_le_one hh_pos).mpr (by linarith)⟩
  have hbound := unit_eval_sq_le_of_degree_lt hq_deg ht_mem
  rw [show (p.comp L).eval ((x - P.node j.castSucc) / P.cellLen j) = p.eval x by
    simp [L, mul_div_cancel₀ _ hh_pos.ne', sub_add_cancel],
    rescale_poly_unit_integral P j p] at hbound
  simpa [div_eq_mul_inv, mul_assoc] using hbound

/-- Sharp left-endpoint trace square bound on `P.closedCell j` for `q : ℝ[X]` with
`q.natDegree < k`. -/
theorem poly_eval_castSucc_sq_le_of_natDegree_lt (j : Fin N) {k : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < k) :
    (q.eval (P.node j.castSucc)) ^ 2 ≤
      (k : ℝ) ^ 2 / P.cellLen j * cellNormSq P j (fun x ↦ q.eval x) :=
  poly_eval_sq_le_of_degree_lt P j (degree_lt_of_natDegree_lt hq) (P.left_mem_closedCell j)

/-- Sharp right-endpoint trace square bound on `P.closedCell j` for `q : ℝ[X]` with
`q.natDegree < k`. -/
theorem poly_eval_succ_sq_le_of_natDegree_lt (j : Fin N) {k : ℕ} {q : ℝ[X]}
    (hq : q.natDegree < k) :
    (q.eval (P.node j.succ)) ^ 2 ≤
      (k : ℝ) ^ 2 / P.cellLen j * cellNormSq P j (fun x ↦ q.eval x) :=
  poly_eval_sq_le_of_degree_lt P j (degree_lt_of_natDegree_lt hq) (P.right_mem_closedCell j)

/-- Pointwise 1D polynomial $L^\infty$-to-$L^2$ inverse inequality on `P.closedCell j` for
`p : ℝ[X]` with `p.natDegree ≤ k`, with sharp constant `(k : ℝ) + 1`. -/
theorem abs_poly_eval_le_cellNorm (j : Fin N) {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    {x : ℝ} (hx : x ∈ P.closedCell j) :
    |p.eval x| ≤
      ((k : ℝ) + 1) * (P.cellLen j) ^ (-(1 / 2 : ℝ)) * cellNorm P j (fun y ↦ p.eval y) := by
  have hh_pos := P.cellLen_pos j
  have hsq := poly_eval_sq_le_of_degree_lt P j (degree_lt_succ_of_natDegree_le hp) hx
  push_cast at hsq
  have hrhs_nn : 0 ≤ ((k : ℝ) + 1) * (P.cellLen j) ^ (-(1 / 2 : ℝ)) *
      cellNorm P j (fun y ↦ p.eval y) := by positivity [cellNorm_nonneg P j (fun y ↦ p.eval y)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
  refine Real.sqrt_le_sqrt (hsq.trans_eq ?_)
  rw [rpow_neg_half_eq_inv_sqrt hh_pos, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hh_pos.le,
    cellNorm_sq, div_eq_mul_inv, mul_assoc]

/-- Pointwise 1D polynomial derivative $L^\infty$-to-$L^2$ inverse inequality on `P.closedCell j`
for `p : ℝ[X]` with `p.natDegree ≤ k`. -/
theorem abs_poly_derivative_eval_le_cellNorm (j : Fin N) {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k)
    {x : ℝ} (hx : x ∈ P.closedCell j) :
    |p.derivative.eval x| ≤
      polyDerivSupInvConst k * (P.cellLen j) ^ (-(3 / 2 : ℝ)) *
        cellNorm P j (fun y ↦ p.eval y) := by
  have hh_pos := P.cellLen_pos j
  let L : ℝ[X] := Polynomial.C (P.cellLen j) * Polynomial.X + Polynomial.C (P.node j.castSucc)
  have hq_nd : (p.comp L).natDegree ≤ k :=
    (Polynomial.natDegree_comp_le).trans
      ((Nat.mul_le_mul_left _ (affine_natDegree_le_one _ _)).trans (by omega))
  have ht_mem : (x - P.node j.castSucc) / P.cellLen j ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Partition1D.mem_closedCell] at hx; have := P.cellLen_def j
    exact ⟨div_nonneg (by linarith) hh_pos.le, (div_le_one hh_pos).mpr (by linarith)⟩
  have hq_der : (p.comp L).derivative.eval ((x - P.node j.castSucc) / P.cellLen j) =
      P.cellLen j * p.derivative.eval x := by
    simp only [L, Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_mul,
      Polynomial.derivative_C, zero_mul, Polynomial.derivative_X, mul_one, zero_add, add_zero,
      Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_X]
    rw [mul_div_cancel₀ _ hh_pos.ne', sub_add_cancel, mul_comm]
  have hunit := unit_derivative_eval_sq_le k hq_nd ht_mem
  rw [hq_der, rescale_poly_unit_integral P j p, ← polyDerivSupInvConst_def] at hunit
  have hsq : (p.derivative.eval x) ^ 2 ≤
      (polyDerivSupInvConst k * (P.cellLen j) ^ (-(3 / 2 : ℝ)) *
        cellNorm P j (fun y ↦ p.eval y)) ^ 2 := by
    rw [rpow_neg_three_halves_eq hh_pos, cellNorm_def]
    refine (mul_le_mul_iff_right₀ (sq_pos_of_pos hh_pos)).mp ?_
    calc (P.cellLen j) ^ 2 * (p.derivative.eval x) ^ 2
        = (P.cellLen j * p.derivative.eval x) ^ 2 := by ring
      _ ≤ (polyDerivSupInvConst k) ^ 2 *
            ((P.cellLen j)⁻¹ * cellNormSq P j (fun y ↦ p.eval y)) := hunit
      _ = (P.cellLen j) ^ 2 * (polyDerivSupInvConst k *
            ((P.cellLen j)⁻¹ * (Real.sqrt (P.cellLen j))⁻¹) *
            Real.sqrt (cellNormSq P j (fun y ↦ p.eval y))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hh_pos.le,
            Real.sq_sqrt (cellNormSq_nonneg P j _)]
          field_simp [hh_pos.ne']
  have hrhs_nn : 0 ≤ polyDerivSupInvConst k * (P.cellLen j) ^ (-(3 / 2 : ℝ)) *
      cellNorm P j (fun y ↦ p.eval y) := by
    have := polyDerivSupInvConst_pos k; positivity [cellNorm_nonneg P j (fun y ↦ p.eval y)]
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

/-- Cellwise $H^1$-to-$L^2$ Markov inverse inequality on `P.cell j` for `p : ℝ[X]` with
`p.natDegree ≤ k`. -/
theorem cellNorm_poly_derivative_le (j : Fin N) {k : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ k) :
    cellNorm P j (fun x ↦ p.derivative.eval x) ≤
      polyDerivInvConst k * (P.cellLen j)⁻¹ * cellNorm P j (fun x ↦ p.eval x) := by
  have hh_pos := P.cellLen_pos j
  have hint : IntegrableOn (fun x ↦ (p.derivative.eval x) ^ 2) (P.cell j) :=
    ((p.derivative.continuous.pow 2).continuousOn.integrableOn_compact
      (P.isCompact_closedCell j)).mono_set (P.cell_subset_closedCell j)
  have hsq := cellNormSq_le_cellLen_mul_sq P j hint fun x hx ↦
    abs_poly_derivative_eval_le_cellNorm P j hp (P.cell_subset_closedCell j hx)
  rw [polyDerivSupInvConst_def, ← polyDerivInvConst_def, rpow_neg_three_halves_eq hh_pos,
    show P.cellLen j * (polyDerivInvConst k * ((P.cellLen j)⁻¹ * (Real.sqrt (P.cellLen j))⁻¹) *
        cellNorm P j (fun y ↦ p.eval y)) ^ 2 =
      (polyDerivInvConst k * (P.cellLen j)⁻¹ * cellNorm P j (fun y ↦ p.eval y)) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hh_pos.le]
      field_simp [hh_pos.ne']] at hsq
  have hrhs_nn : 0 ≤ polyDerivInvConst k * (P.cellLen j)⁻¹ * cellNorm P j (fun x ↦ p.eval x) := by
    have := polyDerivInvConst_pos k; positivity [cellNorm_nonneg P j (fun x ↦ p.eval x)]
  rw [cellNorm_def, ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

private lemma eqOn_deriv_dgSpace_cell {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    Set.EqOn (deriv v.1) (fun x ↦ (dgCellPoly P v j).derivative.eval x) (P.cell j) := by
  rw [← piecewisePoly_dgCellPoly P v]
  exact eqOn_deriv_piecewisePoly_cell P (dgCellPoly P v) j

private lemma natDegree_derivative_lt_of_le {p : ℝ[X]} {k : ℕ} (hk : 1 ≤ k)
    (hp : p.natDegree ≤ k) : p.derivative.natDegree < k := by
  rcases eq_or_ne p.natDegree 0 with h0 | hne
  · exact (natDegree_derivative_le_self p).trans_lt (by omega)
  · exact (Polynomial.natDegree_derivative_lt hne).trans_le hp

/-- Pointwise $L^\infty$-to-$L^2$ inverse inequality on `P.cell j` for `v : dgSpace P k`. -/
theorem abs_dgSpace_le_cellNorm {k : ℕ} (v : dgSpace P k) (j : Fin N) {x : ℝ}
    (hx : x ∈ P.cell j) :
    |v.1 x| ≤ ((k : ℝ) + 1) * (P.cellLen j) ^ (-(1 / 2 : ℝ)) * cellNorm P j v.1 := by
  rw [eqOn_dgCellPoly_cell P v j hx, cellNorm_congr_eqOn P j (eqOn_dgCellPoly_cell P v j)]
  exact abs_poly_eval_le_cellNorm P j (natDegree_dgCellPoly_le P v j)
    (P.cell_subset_closedCell j hx)

/-- Right-trace $L^\infty$-to-$L^2$ inverse bound at `P.node j.castSucc` for `v : dgSpace P k`. -/
theorem abs_rightLim_dgSpace_le_cellNorm {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    |rightLim v.1 (P.node j.castSucc)| ≤
      ((k : ℝ) + 1) * (P.cellLen j) ^ (-(1 / 2 : ℝ)) * cellNorm P j v.1 := by
  rw [← piecewisePoly_dgCellPoly P v, rightLim_piecewisePoly_castSucc,
    piecewisePoly_dgCellPoly P v, cellNorm_congr_eqOn P j (eqOn_dgCellPoly_cell P v j)]
  exact abs_poly_eval_le_cellNorm P j (natDegree_dgCellPoly_le P v j) (P.left_mem_closedCell j)

/-- Left-trace $L^\infty$-to-$L^2$ inverse bound at `P.node j.succ` for `v : dgSpace P k`. -/
theorem abs_leftLim_dgSpace_le_cellNorm {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    |leftLim v.1 (P.node j.succ)| ≤
      ((k : ℝ) + 1) * (P.cellLen j) ^ (-(1 / 2 : ℝ)) * cellNorm P j v.1 := by
  rw [← piecewisePoly_dgCellPoly P v, leftLim_piecewisePoly_succ,
    piecewisePoly_dgCellPoly P v, cellNorm_congr_eqOn P j (eqOn_dgCellPoly_cell P v j)]
  exact abs_poly_eval_le_cellNorm P j (natDegree_dgCellPoly_le P v j) (P.right_mem_closedCell j)

/-- Sharp right-derivative trace square bound at `P.node j.castSucc` for `v : dgSpace P k`
(`1 ≤ k`), with constant `(k : ℝ) ^ 2 / P.cellLen j`. -/
theorem rightLim_deriv_dgSpace_sq_le_sharp {k : ℕ} (hk : 1 ≤ k) (v : dgSpace P k) (j : Fin N) :
    (rightLim (deriv v.1) (P.node j.castSucc)) ^ 2 ≤
      (k : ℝ) ^ 2 / P.cellLen j * cellNormSq P j (deriv v.1) := by
  rw [← piecewisePoly_dgCellPoly P v, rightLim_deriv_piecewisePoly_castSucc,
    piecewisePoly_dgCellPoly P v, cellNormSq_congr_eqOn P j (eqOn_deriv_dgSpace_cell P v j)]
  exact poly_eval_castSucc_sq_le_of_natDegree_lt P j
    (natDegree_derivative_lt_of_le hk (natDegree_dgCellPoly_le P v j))

/-- Sharp left-derivative trace square bound at `P.node j.succ` for `v : dgSpace P k` (`1 ≤ k`),
with constant `(k : ℝ) ^ 2 / P.cellLen j`. -/
theorem leftLim_deriv_dgSpace_sq_le_sharp {k : ℕ} (hk : 1 ≤ k) (v : dgSpace P k) (j : Fin N) :
    (leftLim (deriv v.1) (P.node j.succ)) ^ 2 ≤
      (k : ℝ) ^ 2 / P.cellLen j * cellNormSq P j (deriv v.1) := by
  rw [← piecewisePoly_dgCellPoly P v, leftLim_deriv_piecewisePoly_succ,
    piecewisePoly_dgCellPoly P v, cellNormSq_congr_eqOn P j (eqOn_deriv_dgSpace_cell P v j)]
  exact poly_eval_succ_sq_le_of_natDegree_lt P j
    (natDegree_derivative_lt_of_le hk (natDegree_dgCellPoly_le P v j))

/-- Right-derivative trace square bound at `P.node j.castSucc` for `v : dgSpace P k`. -/
theorem rightLim_deriv_dgSpace_sq_le {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    (rightLim (deriv v.1) (P.node j.castSucc)) ^ 2 ≤
      ((k : ℝ) + 1) ^ 2 / P.cellLen j * cellNormSq P j (deriv v.1) := by
  rw [← piecewisePoly_dgCellPoly P v, rightLim_deriv_piecewisePoly_castSucc,
    piecewisePoly_dgCellPoly P v, cellNormSq_congr_eqOn P j (eqOn_deriv_dgSpace_cell P v j)]
  have hnd := (natDegree_derivative_le_self _).trans (natDegree_dgCellPoly_le P v j)
  simpa using poly_eval_sq_le_of_degree_lt P j (degree_lt_succ_of_natDegree_le hnd)
    (P.left_mem_closedCell j)

/-- Left-derivative trace square bound at `P.node j.succ` for `v : dgSpace P k`. -/
theorem leftLim_deriv_dgSpace_sq_le {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    (leftLim (deriv v.1) (P.node j.succ)) ^ 2 ≤
      ((k : ℝ) + 1) ^ 2 / P.cellLen j * cellNormSq P j (deriv v.1) := by
  rw [← piecewisePoly_dgCellPoly P v, leftLim_deriv_piecewisePoly_succ,
    piecewisePoly_dgCellPoly P v, cellNormSq_congr_eqOn P j (eqOn_deriv_dgSpace_cell P v j)]
  have hnd := (natDegree_derivative_le_self _).trans (natDegree_dgCellPoly_le P v j)
  simpa using poly_eval_sq_le_of_degree_lt P j (degree_lt_succ_of_natDegree_le hnd)
    (P.right_mem_closedCell j)

/-- Right second-derivative trace inverse bound at `P.node j.castSucc` in terms of
`cellNorm P j (deriv v.1)` for `v : dgSpace P k`. -/
theorem abs_rightLim_deriv_deriv_dgSpace_le {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    |rightLim (deriv (deriv v.1)) (P.node j.castSucc)| ≤
      polyDerivSupInvConst k * (P.cellLen j) ^ (-(3 / 2 : ℝ)) * cellNorm P j (deriv v.1) := by
  rw [← piecewisePoly_dgCellPoly P v, rightLim_deriv_deriv_piecewisePoly_castSucc,
    piecewisePoly_dgCellPoly P v, cellNorm_congr_eqOn P j (eqOn_deriv_dgSpace_cell P v j)]
  exact abs_poly_derivative_eval_le_cellNorm P j
    ((natDegree_derivative_le_self _).trans (natDegree_dgCellPoly_le P v j))
    (P.left_mem_closedCell j)

/-- Left second-derivative trace inverse bound at `P.node j.succ` in terms of
`cellNorm P j (deriv v.1)` for `v : dgSpace P k`. -/
theorem abs_leftLim_deriv_deriv_dgSpace_le {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    |leftLim (deriv (deriv v.1)) (P.node j.succ)| ≤
      polyDerivSupInvConst k * (P.cellLen j) ^ (-(3 / 2 : ℝ)) * cellNorm P j (deriv v.1) := by
  rw [← piecewisePoly_dgCellPoly P v, leftLim_deriv_deriv_piecewisePoly_succ,
    piecewisePoly_dgCellPoly P v, cellNorm_congr_eqOn P j (eqOn_deriv_dgSpace_cell P v j)]
  exact abs_poly_derivative_eval_le_cellNorm P j
    ((natDegree_derivative_le_self _).trans (natDegree_dgCellPoly_le P v j))
    (P.right_mem_closedCell j)

/-- Cellwise $H^1$-to-$L^2$ inverse inequality for `v : dgSpace P k`. -/
theorem cellNorm_deriv_dgSpace_le {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    cellNorm P j (deriv v.1) ≤ polyDerivInvConst k * (P.cellLen j)⁻¹ * cellNorm P j v.1 := by
  rw [cellNorm_congr_eqOn P j (eqOn_deriv_dgSpace_cell P v j),
    cellNorm_congr_eqOn P j (eqOn_dgCellPoly_cell P v j)]
  exact cellNorm_poly_derivative_le P j (natDegree_dgCellPoly_le P v j)

/-- Pointwise derivative $L^\infty$-to-$L^2$ inverse inequality on `P.cell j` for
`v : dgSpace P k`. -/
theorem abs_deriv_dgSpace_le_cellNorm {k : ℕ} (v : dgSpace P k) (j : Fin N) {x : ℝ}
    (hx : x ∈ P.cell j) :
    |deriv v.1 x| ≤
      polyDerivSupInvConst k * (P.cellLen j) ^ (-(3 / 2 : ℝ)) * cellNorm P j v.1 := by
  rw [eqOn_deriv_dgSpace_cell P v j hx, cellNorm_congr_eqOn P j (eqOn_dgCellPoly_cell P v j)]
  exact abs_poly_derivative_eval_le_cellNorm P j (natDegree_dgCellPoly_le P v j)
    (P.cell_subset_closedCell j hx)

/-- Right-derivative trace $L^\infty$-to-$L^2$ inverse bound in terms of `cellNorm P j v.1` for
`v : dgSpace P k`. -/
theorem abs_rightLim_deriv_dgSpace_le_cellNorm {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    |rightLim (deriv v.1) (P.node j.castSucc)| ≤
      polyDerivSupInvConst k * (P.cellLen j) ^ (-(3 / 2 : ℝ)) * cellNorm P j v.1 := by
  rw [← piecewisePoly_dgCellPoly P v, rightLim_deriv_piecewisePoly_castSucc,
    piecewisePoly_dgCellPoly P v, cellNorm_congr_eqOn P j (eqOn_dgCellPoly_cell P v j)]
  exact abs_poly_derivative_eval_le_cellNorm P j (natDegree_dgCellPoly_le P v j)
    (P.left_mem_closedCell j)

/-- Left-derivative trace $L^\infty$-to-$L^2$ inverse bound in terms of `cellNorm P j v.1` for
`v : dgSpace P k`. -/
theorem abs_leftLim_deriv_dgSpace_le_cellNorm {k : ℕ} (v : dgSpace P k) (j : Fin N) :
    |leftLim (deriv v.1) (P.node j.succ)| ≤
      polyDerivSupInvConst k * (P.cellLen j) ^ (-(3 / 2 : ℝ)) * cellNorm P j v.1 := by
  rw [← piecewisePoly_dgCellPoly P v, leftLim_deriv_piecewisePoly_succ,
    piecewisePoly_dgCellPoly P v, cellNorm_congr_eqOn P j (eqOn_dgCellPoly_cell P v j)]
  exact abs_poly_derivative_eval_le_cellNorm P j (natDegree_dgCellPoly_le P v j)
    (P.right_mem_closedCell j)

end CellPolyInverse

end InverseInequalities

/-! ### 2. DDG Diffusive and Upwind-Biased Convective Numerical Fluxes -/

section NumericalFluxes

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

private lemma left_lt_node_of_pos {j : Fin (N + 1)} (hj : 0 < j.val) : a < P.node j :=
  P.node_zero.symm.trans_lt (P.strictMono_node (Fin.lt_def.mpr (by simpa using hj)))

private lemma node_lt_right_of_lt {j : Fin (N + 1)} (hj : j.val < N) : P.node j < b :=
  (P.strictMono_node (Fin.lt_def.mpr (by simpa using hj))).trans_eq P.node_last

/-- Canonical DDG diffusive numerical flux $\widehat{w}(x_j)$ on `Partition1D a b N`, including the
standard boundary jump penalty $(\beta_{0, j} / \Delta h_j) [w]_j$ at $j = 0$ and $j = N$. -/
noncomputable def ddgDiffusiveFlux (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ)
    (j : Fin (N + 1)) : ℝ :=
  (β0 j / P.minStep j) * nodeJump P w j + nodeAvg P (deriv w) j +
    if 0 < j.val ∧ j.val < N then β1 * P.minStep j * nodeJump P (deriv (deriv w)) j else 0

/-- Definitional unfolding of `ddgDiffusiveFlux`. -/
theorem ddgDiffusiveFlux_def (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ) (j : Fin (N + 1)) :
    ddgDiffusiveFlux P β0 β1 w j =
      (β0 j / P.minStep j) * nodeJump P w j + nodeAvg P (deriv w) j +
        if 0 < j.val ∧ j.val < N then β1 * P.minStep j * nodeJump P (deriv (deriv w)) j else 0 := by
  rfl

@[simp, grind =] theorem ddgDiffusiveFlux_zero (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ) :
    ddgDiffusiveFlux P β0 β1 w 0 =
      (β0 0 / P.minStep 0) * rightLim w a + rightLim (deriv w) a := by simp [ddgDiffusiveFlux_def]

@[simp, grind =] theorem ddgDiffusiveFlux_last (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ) :
    ddgDiffusiveFlux P β0 β1 w (Fin.last N) =
      (β0 (Fin.last N) / P.minStep (Fin.last N)) * (-leftLim w b) + leftLim (deriv w) b := by
  simp [ddgDiffusiveFlux_def]

/-- Interior evaluation (`0 < j < N`) of `ddgDiffusiveFlux`. -/
theorem ddgDiffusiveFlux_interior (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ) {j : Fin (N + 1)}
    (hj0 : 0 < j.val) (hjN : j.val < N) :
    ddgDiffusiveFlux P β0 β1 w j =
      (β0 j / P.minStep j) * nodeJump P w j + nodeAvg P (deriv w) j +
        β1 * P.minStep j * nodeJump P (deriv (deriv w)) j := by
  simp [ddgDiffusiveFlux_def, hj0, hjN]

/-- Literal boundary-unpenalized diffusive flux omitting $(\beta_{0, j} / \Delta h_j) [w]_j$ at
the boundary nodes $j = 0$ and $j = N$. -/
noncomputable def ddgDiffusiveFluxLiteral (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ)
    (j : Fin (N + 1)) : ℝ :=
  if 0 < j.val ∧ j.val < N then
    (β0 j / P.minStep j) * nodeJump P w j + nodeAvg P (deriv w) j +
      β1 * P.minStep j * nodeJump P (deriv (deriv w)) j
  else nodeAvg P (deriv w) j

/-- Definitional unfolding of `ddgDiffusiveFluxLiteral`. -/
theorem ddgDiffusiveFluxLiteral_def (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ)
    (j : Fin (N + 1)) :
    ddgDiffusiveFluxLiteral P β0 β1 w j =
      if 0 < j.val ∧ j.val < N then
        (β0 j / P.minStep j) * nodeJump P w j + nodeAvg P (deriv w) j +
          β1 * P.minStep j * nodeJump P (deriv (deriv w)) j
      else nodeAvg P (deriv w) j := by rfl

@[simp, grind =] theorem ddgDiffusiveFluxLiteral_zero (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ) :
    ddgDiffusiveFluxLiteral P β0 β1 w 0 = rightLim (deriv w) a := by
  simp [ddgDiffusiveFluxLiteral_def]

@[simp, grind =] theorem ddgDiffusiveFluxLiteral_last (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ) :
    ddgDiffusiveFluxLiteral P β0 β1 w (Fin.last N) = leftLim (deriv w) b := by
  simp [ddgDiffusiveFluxLiteral_def]

/-- Interior evaluation (`0 < j < N`) of `ddgDiffusiveFluxLiteral`. -/
theorem ddgDiffusiveFluxLiteral_interior (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w : ℝ → ℝ)
    {j : Fin (N + 1)} (hj0 : 0 < j.val) (hjN : j.val < N) :
    ddgDiffusiveFluxLiteral P β0 β1 w j =
      (β0 j / P.minStep j) * nodeJump P w j + nodeAvg P (deriv w) j +
        β1 * P.minStep j * nodeJump P (deriv (deriv w)) j := by
  simp [ddgDiffusiveFluxLiteral_def, hj0, hjN]

/-- For `w` continuous on `[a, b]` with `w a = 0` and `w b = 0`, all node jumps `[w]_j` vanish. -/
theorem nodeJump_eq_zero_of_continuousOn_zero {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b))
    (hwa : w a = 0) (hwb : w b = 0) (j : Fin (N + 1)) : nodeJump P w j = 0 := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), nodeJump_zero_of_continuousOn_Icc P hw, hwa]
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N), nodeJump_last_of_continuousOn_Icc P hw, hwb, neg_zero]
    · exact nodeJump_of_continuousOn_Icc_interior P hw (by omega) (by omega)

/-- When `w` is continuous on `[a, b]` with `w a = 0` and `w b = 0`, `ddgDiffusiveFlux` and
`ddgDiffusiveFluxLiteral` coincide at every mesh node `0 ≤ j ≤ N`. -/
theorem ddgDiffusiveFlux_eq_literal_of_continuousOn_zero (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Set.Icc a b)) (hwa : w a = 0) (hwb : w b = 0)
    (j : Fin (N + 1)) :
    ddgDiffusiveFlux P β0 β1 w j = ddgDiffusiveFluxLiteral P β0 β1 w j := by
  rw [ddgDiffusiveFlux_def, ddgDiffusiveFluxLiteral_def,
    nodeJump_eq_zero_of_continuousOn_zero P hw hwa hwb j]
  split_ifs <;> ring

private lemma eqOn_deriv_derivWithin_Ioo {u : ℝ → ℝ} :
    Set.EqOn (deriv u) (derivWithin u (Set.Icc a b)) (Set.Ioo a b) := fun _ hx ↦
  (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm

private lemma eqOn_deriv_deriv_Ioo {w : ℝ → ℝ} :
    Set.EqOn (deriv (deriv w))
      (derivWithin (derivWithin w (Set.Icc a b)) (Set.Icc a b)) (Set.Ioo a b) := fun _ hx ↦
  (eqOn_deriv_of_eqOn_Ioo eqOn_deriv_derivWithin_Ioo hx).trans
    (derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)).symm

/-- Consistency of `ddgDiffusiveFlux` on `ContDiffOn ℝ 2 w (Set.Icc a b)` with `w a = 0` and
`w b = 0`: `ddgDiffusiveFlux P β0 β1 w j = derivWithin w (Set.Icc a b) (P.node j)`. -/
theorem ddgDiffusiveFlux_eq_derivWithin_of_contDiffOn (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) (hwa : w a = 0) (hwb : w b = 0)
    (j : Fin (N + 1)) :
    ddgDiffusiveFlux P β0 β1 w j = derivWithin w (Set.Icc a b) (P.node j) := by
  have hlt := P.lt_endpoints
  have hw1 : ContDiffOn ℝ 1 (derivWithin w (Set.Icc a b)) (Set.Icc a b) :=
    (hw : ContDiffOn ℝ ((1 : ℕ) + 1) w (Set.Icc a b)).derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have hdw_c := hw1.continuousOn
  have hd2w_c := hw1.continuousOn_derivWithin (uniqueDiffOn_Icc hlt) le_rfl
  have havg : nodeAvg P (deriv w) j = derivWithin w (Set.Icc a b) (P.node j) := by
    by_cases hj0 : j.val = 0
    · rw [(Fin.ext hj0 : j = 0), nodeAvg_zero, P.node_zero_eq,
        rightLim_congr_Ioo hlt eqOn_deriv_derivWithin_Ioo,
        rightLim_eq_of_continuousOn_Icc hlt hdw_c]
    · by_cases hjN : j.val = N
      · rw [(Fin.ext hjN : j = Fin.last N), nodeAvg_last, P.node_last_eq,
          leftLim_congr_Ioo hlt eqOn_deriv_derivWithin_Ioo,
          leftLim_eq_of_continuousOn_Icc hlt hdw_c]
      · have hp : 0 < j.val := by omega
        have hl : j.val < N := by omega
        have hlt_a := left_lt_node_of_pos P hp
        have hlt_b := node_lt_right_of_lt P hl
        rw [nodeAvg_interior P _ hp hl,
          rightLim_congr_Ioo hlt_b (eqOn_deriv_derivWithin_Ioo.mono
            (Set.Ioo_subset_Ioo_left (P.left_le_node j))),
          leftLim_congr_Ioo hlt_a (eqOn_deriv_derivWithin_Ioo.mono
            (Set.Ioo_subset_Ioo_right (P.node_le_right j))),
          rightLim_eq_of_continuousOn_Icc hlt_b
            (hdw_c.mono (Set.Icc_subset_Icc_left (P.left_le_node j))),
          leftLim_eq_of_continuousOn_Icc hlt_a
            (hdw_c.mono (Set.Icc_subset_Icc_right (P.node_le_right j)))]
        ring
  rw [ddgDiffusiveFlux_def, nodeJump_eq_zero_of_continuousOn_zero P hw.continuousOn hwa hwb j,
    mul_zero, zero_add, havg]
  split_ifs with hji
  · have hlt_a := left_lt_node_of_pos P hji.1
    have hlt_b := node_lt_right_of_lt P hji.2
    rw [nodeJump_interior P _ hji.1 hji.2,
      rightLim_congr_Ioo hlt_b (eqOn_deriv_deriv_Ioo.mono
        (Set.Ioo_subset_Ioo_left (P.left_le_node j))),
      leftLim_congr_Ioo hlt_a (eqOn_deriv_deriv_Ioo.mono
        (Set.Ioo_subset_Ioo_right (P.node_le_right j))),
      rightLim_eq_of_continuousOn_Icc hlt_b
        (hd2w_c.mono (Set.Icc_subset_Icc_left (P.left_le_node j))),
      leftLim_eq_of_continuousOn_Icc hlt_a
        (hd2w_c.mono (Set.Icc_subset_Icc_right (P.node_le_right j))), sub_self, mul_zero, add_zero]
  · simp

/-- Consistency of `ddgDiffusiveFlux` and `ddgDiffusiveFluxLiteral` with `deriv w (P.node j)` when
`ContDiffOn ℝ 2 w (Set.Icc a b)`, `DifferentiableAt ℝ w a`, `DifferentiableAt ℝ w b`, `w a = 0`,
and `w b = 0`. -/
theorem ddgDiffusiveFlux_eq_deriv_of_contDiffOn (β0 : Fin (N + 1) → ℝ) (β1 : ℝ)
    {w : ℝ → ℝ} (hw : ContDiffOn ℝ 2 w (Set.Icc a b)) (hda : DifferentiableAt ℝ w a)
    (hdb : DifferentiableAt ℝ w b) (hwa : w a = 0) (hwb : w b = 0) (j : Fin (N + 1)) :
    ddgDiffusiveFlux P β0 β1 w j = deriv w (P.node j) ∧
      ddgDiffusiveFluxLiteral P β0 β1 w j = deriv w (P.node j) := by
  have heq_lit := ddgDiffusiveFlux_eq_literal_of_continuousOn_zero P β0 β1 hw.continuousOn hwa hwb j
  have hval := ddgDiffusiveFlux_eq_derivWithin_of_contDiffOn P β0 β1 hw hwa hwb j
  have hdiff_j : DifferentiableAt ℝ w (P.node j) := by
    by_cases hj0 : j.val = 0
    · rwa [(Fin.ext hj0 : j = 0), P.node_zero_eq]
    · by_cases hjN : j.val = N
      · rwa [(Fin.ext hjN : j = Fin.last N), P.node_last_eq]
      · exact (hw.differentiableOn (by norm_num) (P.node j) (P.node_mem_Icc j)).differentiableAt
          (Icc_mem_nhds (left_lt_node_of_pos P (by omega)) (node_lt_right_of_lt P (by omega)))
  have hd := hdiff_j.derivWithin (uniqueDiffOn_Icc P.lt_endpoints (P.node j) (P.node_mem_Icc j))
  exact ⟨hval.trans hd, heq_lit.symm.trans (hval.trans hd)⟩

/-- Upwind-biased interior trace $\theta w(x_j^-) + (1 - \theta) w(x_j^+)$ at mesh node `j`. -/
noncomputable def upwindTrace (θ : ℝ) (w : ℝ → ℝ) (j : Fin (N + 1)) : ℝ :=
  θ * leftLim w (P.node j) + (1 - θ) * rightLim w (P.node j)

/-- Definitional unfolding of `upwindTrace`. -/
theorem upwindTrace_def (θ : ℝ) (w : ℝ → ℝ) (j : Fin (N + 1)) :
    upwindTrace P θ w j = θ * leftLim w (P.node j) + (1 - θ) * rightLim w (P.node j) := by rfl

/-- Upwind-biased convective numerical flux $\widetilde{w}(x_j)$ on `Partition1D a b N`:
`0` at `j = 0`, `leftLim w b` at `j = N`, and `upwindTrace P θ w j` at `0 < j < N`. -/
noncomputable def upwindFlux (θ : ℝ) (w : ℝ → ℝ) (j : Fin (N + 1)) : ℝ :=
  if j.val = 0 then 0 else if j.val = N then leftLim w (P.node j) else upwindTrace P θ w j

/-- Definitional unfolding of `upwindFlux`. -/
theorem upwindFlux_def (θ : ℝ) (w : ℝ → ℝ) (j : Fin (N + 1)) :
    upwindFlux P θ w j =
      if j.val = 0 then 0
      else if j.val = N then leftLim w (P.node j) else upwindTrace P θ w j := by rfl

@[simp, grind =] theorem upwindFlux_zero (θ : ℝ) (w : ℝ → ℝ) : upwindFlux P θ w 0 = 0 := by
  simp [upwindFlux_def]

@[simp, grind =] theorem upwindFlux_last (θ : ℝ) (w : ℝ → ℝ) :
    upwindFlux P θ w (Fin.last N) = leftLim w b := by simp [upwindFlux_def, P.ne_zero_N]

/-- Interior evaluation (`0 < j < N`) of `upwindFlux`. -/
theorem upwindFlux_interior (θ : ℝ) (w : ℝ → ℝ) {j : Fin (N + 1)} (hj0 : 0 < j.val)
    (hjN : j.val < N) : upwindFlux P θ w j = upwindTrace P θ w j := by
  simp [upwindFlux_def, show j.val ≠ 0 by omega, show j.val ≠ N by omega]

/-- Consistency of `upwindFlux` for `w` continuous on `[a, b]` with `w a = 0`. -/
theorem upwindFlux_of_continuousOn_zero_left (θ : ℝ) {w : ℝ → ℝ}
    (hw : ContinuousOn w (Set.Icc a b)) (hwa : w a = 0) (j : Fin (N + 1)) :
    upwindFlux P θ w j = w (P.node j) := by
  by_cases hj0 : j.val = 0
  · rw [(Fin.ext hj0 : j = 0), upwindFlux_zero, P.node_zero_eq, hwa]
  · by_cases hjN : j.val = N
    · rw [(Fin.ext hjN : j = Fin.last N), upwindFlux_last, P.node_last_eq,
        leftLim_eq_of_continuousOn_Icc P.lt_endpoints hw]
    · have hp : 0 < j.val := by omega
      have hl : j.val < N := by omega
      rw [upwindFlux_interior P θ w hp hl, upwindTrace_def,
        leftLim_eq_of_continuousOn_Icc (left_lt_node_of_pos P hp)
          (hw.mono (Set.Icc_subset_Icc_right (P.node_le_right j))),
        rightLim_eq_of_continuousOn_Icc (node_lt_right_of_lt P hl)
          (hw.mono (Set.Icc_subset_Icc_left (P.left_le_node j)))]
      ring

end NumericalFluxes

/-! ### 3. DDG Bilinear Forms, Weak Formulation, and Section 5 Representation -/

section BilinearForms

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Diffusive DDG bilinear form
$B_1(w, v) = \sum_{j=1}^N \int_{I_j} \varepsilon w' v' \, \mathrm{d}x
  + \varepsilon \sum_{j=0}^N (\widehat{w}(x_j) [v]_j + [w]_j \{v'\}_j)$. -/
noncomputable def ddgB1 (ε : ℝ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w v : ℝ → ℝ) : ℝ :=
  (∑ j : Fin N, ε * cellInner P j (deriv w) (deriv v)) +
    ε * ∑ j : Fin (N + 1),
      (ddgDiffusiveFlux P β0 β1 w j * nodeJump P v j + nodeJump P w j * nodeAvg P (deriv v) j)

/-- Definitional unfolding of `ddgB1`. -/
theorem ddgB1_def (ε : ℝ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w v : ℝ → ℝ) :
    ddgB1 P ε β0 β1 w v =
      (∑ j : Fin N, ε * cellInner P j (deriv w) (deriv v)) +
        ε * ∑ j : Fin (N + 1),
          (ddgDiffusiveFlux P β0 β1 w j * nodeJump P v j +
            nodeJump P w j * nodeAvg P (deriv v) j) := by rfl

/-- Literal boundary-unpenalized counterpart of `ddgB1` formed with `ddgDiffusiveFluxLiteral`. -/
noncomputable def ddgB1Literal (ε : ℝ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w v : ℝ → ℝ) : ℝ :=
  (∑ j : Fin N, ε * cellInner P j (deriv w) (deriv v)) +
    ε * ∑ j : Fin (N + 1),
      (ddgDiffusiveFluxLiteral P β0 β1 w j * nodeJump P v j +
        nodeJump P w j * nodeAvg P (deriv v) j)

/-- Definitional unfolding of `ddgB1Literal`. -/
theorem ddgB1Literal_def (ε : ℝ) (β0 : Fin (N + 1) → ℝ) (β1 : ℝ) (w v : ℝ → ℝ) :
    ddgB1Literal P ε β0 β1 w v =
      (∑ j : Fin N, ε * cellInner P j (deriv w) (deriv v)) +
        ε * ∑ j : Fin (N + 1),
          (ddgDiffusiveFluxLiteral P β0 β1 w j * nodeJump P v j +
            nodeJump P w j * nodeAvg P (deriv v) j) := by rfl

/-- Convective DDG bilinear form
$B_2(w, v) = -\sum_{j=1}^N (a w, v')_{I_j} - \sum_{j=1}^N (a' w, v)_{I_j}
  - \sum_{j=0}^N a(x_j) \widetilde{w}(x_j) [v]_j$. -/
noncomputable def ddgB2 (aFn : ℝ → ℝ) (θ : ℝ) (w v : ℝ → ℝ) : ℝ :=
  -(∑ j : Fin N, cellInner P j (fun x ↦ aFn x * w x) (deriv v)) -
    (∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * w x) v) -
    ∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ w j * nodeJump P v j

/-- Definitional unfolding of `ddgB2`. -/
theorem ddgB2_def (aFn : ℝ → ℝ) (θ : ℝ) (w v : ℝ → ℝ) :
    ddgB2 P aFn θ w v =
      -(∑ j : Fin N, cellInner P j (fun x ↦ aFn x * w x) (deriv v)) -
        (∑ j : Fin N, cellInner P j (fun x ↦ deriv aFn x * w x) v) -
        ∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ w j * nodeJump P v j := by rfl

/-- Reactive DDG bilinear form $B_3(w, v) = \sum_{j=1}^N (b w, v)_{I_j}$. -/
noncomputable def ddgB3 (bFn : ℝ → ℝ) (w v : ℝ → ℝ) : ℝ :=
  ∑ j : Fin N, cellInner P j (fun x ↦ bFn x * w x) v

/-- Definitional unfolding of `ddgB3`. -/
theorem ddgB3_def (bFn : ℝ → ℝ) (w v : ℝ → ℝ) :
    ddgB3 P bFn w v = ∑ j : Fin N, cellInner P j (fun x ↦ bFn x * w x) v := by rfl

/-- Full DDG bilinear form $B(w, v) = B_1(w, v) + B_2(w, v) + B_3(w, v)$. -/
noncomputable def ddgBilin (ε : ℝ) (aFn bFn : ℝ → ℝ) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ)
    (w v : ℝ → ℝ) : ℝ :=
  ddgB1 P ε β0 β1 w v + ddgB2 P aFn θ w v + ddgB3 P bFn w v

/-- Definitional unfolding of `ddgBilin`. -/
theorem ddgBilin_def (ε : ℝ) (aFn bFn : ℝ → ℝ) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ)
    (w v : ℝ → ℝ) :
    ddgBilin P ε aFn bFn β0 β1 θ w v =
      ddgB1 P ε β0 β1 w v + ddgB2 P aFn θ w v + ddgB3 P bFn w v := by rfl

/-- Literal boundary-unpenalized counterpart of `ddgBilin` formed with `ddgB1Literal`. -/
noncomputable def ddgBilinLiteral (ε : ℝ) (aFn bFn : ℝ → ℝ) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ)
    (w v : ℝ → ℝ) : ℝ :=
  ddgB1Literal P ε β0 β1 w v + ddgB2 P aFn θ w v + ddgB3 P bFn w v

/-- Definitional unfolding of `ddgBilinLiteral`. -/
theorem ddgBilinLiteral_def (ε : ℝ) (aFn bFn : ℝ → ℝ) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ)
    (w v : ℝ → ℝ) :
    ddgBilinLiteral P ε aFn bFn β0 β1 θ w v =
      ddgB1Literal P ε β0 β1 w v + ddgB2 P aFn θ w v + ddgB3 P bFn w v := by rfl

/-- Right-hand side linear functional $F(v) = \sum_{j=1}^N (f, v)_{I_j}$. -/
noncomputable def ddgRhs (f v : ℝ → ℝ) : ℝ := ∑ j : Fin N, cellInner P j f v

/-- Definitional unfolding of `ddgRhs`. -/
theorem ddgRhs_def (f v : ℝ → ℝ) : ddgRhs P f v = ∑ j : Fin N, cellInner P j f v := by rfl

/-- Alternative representation combining the `a'` term of `ddgB2` with `ddgB3` into `(b - a')`
for integrable cellwise products. -/
theorem ddgB2_add_ddgB3_eq (aFn bFn : ℝ → ℝ) (θ : ℝ) {w v : ℝ → ℝ}
    (ha' : ∀ j : Fin N, IntegrableOn (fun x ↦ deriv aFn x * w x * v x) (P.cell j))
    (hb : ∀ j : Fin N, IntegrableOn (fun x ↦ bFn x * w x * v x) (P.cell j)) :
    ddgB2 P aFn θ w v + ddgB3 P bFn w v =
      -(∑ j : Fin N, cellInner P j (fun x ↦ aFn x * w x) (deriv v)) -
        (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ w j * nodeJump P v j) +
        ∑ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * w x) v := by
  rw [ddgB2_def, ddgB3_def]
  have hcomb : ∀ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * w x) v =
      cellInner P j (fun x ↦ bFn x * w x) v - cellInner P j (fun x ↦ deriv aFn x * w x) v := by
    intro j
    rw [show (fun x ↦ (bFn x - deriv aFn x) * w x) =
      (fun x ↦ bFn x * w x) - (fun x ↦ deriv aFn x * w x) by ext x; simp only [Pi.sub_apply]; ring,
      cellInner_sub_left P j (hb j) (ha' j)]
  simp_rw [hcomb, Finset.sum_sub_distrib]; ring

/-- Alternative representation of `ddgB2 + ddgB3` when `aFn` is $C^1$ on `[a, b]`, `bFn` is
continuous on `[a, b]`, and `w, v ∈ L^2(a, b)`. -/
theorem ddgB2_add_ddgB3_eq_of_memLp {aFn bFn : ℝ → ℝ} (ha : ContDiffOn ℝ 1 aFn (Set.Icc a b))
    (hb : ContinuousOn bFn (Set.Icc a b)) (θ : ℝ) {w v : ℝ → ℝ}
    (hw : MemLp w 2 (volume.restrict (Set.Ioo a b)))
    (hv : MemLp v 2 (volume.restrict (Set.Ioo a b))) :
    ddgB2 P aFn θ w v + ddgB3 P bFn w v =
      -(∑ j : Fin N, cellInner P j (fun x ↦ aFn x * w x) (deriv v)) -
        (∑ j : Fin (N + 1), aFn (P.node j) * upwindFlux P θ w j * nodeJump P v j) +
        ∑ j : Fin N, cellInner P j (fun x ↦ (bFn x - deriv aFn x) * w x) v := by
  have hprod_int : ∀ j : Fin N, IntegrableOn (fun x ↦ w x * v x) (P.cell j) := fun j ↦
    ((memLp_Ioo_iff_forall_cell P).mp hw j).integrable_mul ((memLp_Ioo_iff_forall_cell P).mp hv j)
  have hda_c := ha.continuousOn_derivWithin (uniqueDiffOn_Icc P.lt_endpoints) le_rfl
  refine ddgB2_add_ddgB3_eq P aFn bFn θ (fun j ↦ ?_) (fun j ↦ ?_)
  · have hda_j := hda_c.mono (P.closedCell_subset_Icc j)
    obtain ⟨C, hC⟩ := (P.isCompact_closedCell j).exists_bound_of_continuousOn hda_j
    refine IntegrableOn.congr_fun (Integrable.bdd_mul (hprod_int j)
      ((hda_j.mono (P.cell_subset_closedCell j)).aestronglyMeasurable (P.measurableSet_cell j))
      (Filter.eventually_of_mem (ae_restrict_mem (P.measurableSet_cell j)) fun x hx ↦
        hC x (P.cell_subset_closedCell j hx))) (fun x hx ↦ ?_) (P.measurableSet_cell j)
    rw [← eqOn_deriv_derivWithin_Ioo (P.cell_subset_Ioo j hx), mul_assoc]
  · have hb_j := hb.mono (P.closedCell_subset_Icc j)
    obtain ⟨C, hC⟩ := (P.isCompact_closedCell j).exists_bound_of_continuousOn hb_j
    exact IntegrableOn.congr_fun (Integrable.bdd_mul (hprod_int j)
      ((hb_j.mono (P.cell_subset_closedCell j)).aestronglyMeasurable (P.measurableSet_cell j))
      (Filter.eventually_of_mem (ae_restrict_mem (P.measurableSet_cell j)) fun x hx ↦
        hC x (P.cell_subset_closedCell j hx))) (fun _ _ ↦ by ring) (P.measurableSet_cell j)

/-- Discrete weak solution predicate `IsDDGSolution`: `wh ∈ V_h` satisfies
`B(wh, vh) = F(vh)` for all `vh ∈ V_h`. -/
def IsDDGSolution (k : ℕ) (ε : ℝ) (aFn bFn f : ℝ → ℝ) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ)
    (wh : dgSpace P k) : Prop :=
  ∀ vh : dgSpace P k, ddgBilin P ε aFn bFn β0 β1 θ wh.1 vh.1 = ddgRhs P f vh.1

/-- Definitional unfolding of `IsDDGSolution`. -/
theorem isDDGSolution_def (k : ℕ) (ε : ℝ) (aFn bFn f : ℝ → ℝ) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ)
    (wh : dgSpace P k) :
    IsDDGSolution P k ε aFn bFn f β0 β1 θ wh ↔
      ∀ vh : dgSpace P k, ddgBilin P ε aFn bFn β0 β1 θ wh.1 vh.1 = ddgRhs P f vh.1 := by rfl

@[simp, grind =]
theorem isDDGSolution_iff (k : ℕ) (ε : ℝ) (aFn bFn f : ℝ → ℝ) (β0 : Fin (N + 1) → ℝ) (β1 θ : ℝ)
    (wh : dgSpace P k) :
    IsDDGSolution P k ε aFn bFn f β0 β1 θ wh ↔
      ∀ vh : dgSpace P k, ddgBilin P ε aFn bFn β0 β1 θ wh.1 vh.1 = ddgRhs P f vh.1 := by rfl

end BilinearForms

/-! ### 4. DDG Energy Norms, Submesh Energy Norms, and Penalty Schedules -/

section EnergyNorms

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Squared global DDG energy norm
$\Vert v \Vert_E^2 = \varepsilon \sum_{j=1}^N \Vert v' \Vert_{I_j}^2
  + \gamma \sum_{j=1}^N \Vert v \Vert_{I_j}^2
  + \varepsilon \sum_{j=0}^N \frac{\beta_{0, j}}{\Delta h_j} [v]_j^2$. -/
noncomputable def ddgEnergyNormSq (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) : ℝ :=
  ε * (∑ j : Fin N, cellNormSq P j (deriv v)) + γ * (∑ j : Fin N, cellNormSq P j v) +
    ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * (nodeJump P v j) ^ 2

/-- Definitional unfolding of `ddgEnergyNormSq`. -/
theorem ddgEnergyNormSq_def (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) :
    ddgEnergyNormSq P ε γ β0 v =
      ε * (∑ j : Fin N, cellNormSq P j (deriv v)) + γ * (∑ j : Fin N, cellNormSq P j v) +
        ε * ∑ j : Fin (N + 1), (β0 j / P.minStep j) * (nodeJump P v j) ^ 2 := by rfl

/-- Global DDG energy norm $\Vert v \Vert_E = \sqrt{\Vert v \Vert_E^2}$. -/
noncomputable def ddgEnergyNorm (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) : ℝ :=
  Real.sqrt (ddgEnergyNormSq P ε γ β0 v)

/-- Definitional unfolding of `ddgEnergyNorm`. -/
theorem ddgEnergyNorm_def (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) :
    ddgEnergyNorm P ε γ β0 v = Real.sqrt (ddgEnergyNormSq P ε γ β0 v) := by rfl

/-- Nonnegativity of `ddgEnergyNormSq` under `0 ≤ ε`, `0 ≤ γ`, and `∀ j, 0 ≤ β0 j`. -/
theorem ddgEnergyNormSq_nonneg {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hβ0 : ∀ j, 0 ≤ β0 j) (v : ℝ → ℝ) : 0 ≤ ddgEnergyNormSq P ε γ β0 v :=
  add_nonneg (add_nonneg (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg P j _))
      (mul_nonneg hγ (Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg P j _)))
    (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦
      mul_nonneg (div_nonneg (hβ0 j) (P.minStep_nonneg j)) (sq_nonneg _)))

/-- Nonnegativity of `ddgEnergyNorm`. -/
theorem ddgEnergyNorm_nonneg (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) :
    0 ≤ ddgEnergyNorm P ε γ β0 v := Real.sqrt_nonneg _

/-- Squaring `ddgEnergyNorm` recovers `ddgEnergyNormSq` when weights are nonnegative. -/
theorem ddgEnergyNorm_sq {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hβ0 : ∀ j, 0 ≤ β0 j) (v : ℝ → ℝ) :
    (ddgEnergyNorm P ε γ β0 v) ^ 2 = ddgEnergyNormSq P ε γ β0 v :=
  Real.sq_sqrt (ddgEnergyNormSq_nonneg P hε hγ hβ0 v)

@[simp, grind =] theorem ddgEnergyNormSq_zero (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) :
    ddgEnergyNormSq P ε γ β0 0 = 0 := by
  have hd0 : deriv (0 : ℝ → ℝ) = 0 := by ext x; exact deriv_const x (0 : ℝ)
  simp [ddgEnergyNormSq_def, hd0]

@[simp, grind =] theorem ddgEnergyNorm_zero (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) :
    ddgEnergyNorm P ε γ β0 0 = 0 := by simp [ddgEnergyNorm_def]

/-- Squared coarse-submesh DDG energy norm on `[a, x_M]` (`1 ≤ M < N`). -/
noncomputable def ddgCoarseEnergyNormSq (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (ε γ : ℝ)
    (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) : ℝ :=
  let Pc := P.coarseSubpartition M hM₁ hMN
  ε * (∑ j : Fin M, cellNormSq Pc j (deriv v)) + γ * (∑ j : Fin M, cellNormSq Pc j v) +
    ε * ∑ j : Fin (M + 1),
      (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩) * (nodeJump Pc v j) ^ 2

/-- Definitional unfolding of `ddgCoarseEnergyNormSq`. -/
theorem ddgCoarseEnergyNormSq_def (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (ε γ : ℝ)
    (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) :
    ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v =
      ε * (∑ j : Fin M, cellNormSq (P.coarseSubpartition M hM₁ hMN) j (deriv v)) +
        γ * (∑ j : Fin M, cellNormSq (P.coarseSubpartition M hM₁ hMN) j v) +
        ε * ∑ j : Fin (M + 1),
          (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩) *
            (nodeJump (P.coarseSubpartition M hM₁ hMN) v j) ^ 2 := by rfl

/-- Coarse-submesh DDG energy norm $\Vert v \Vert_{E, [a, x_M]}$. -/
noncomputable def ddgCoarseEnergyNorm (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (ε γ : ℝ)
    (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) : ℝ :=
  Real.sqrt (ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v)

/-- Definitional unfolding of `ddgCoarseEnergyNorm`. -/
theorem ddgCoarseEnergyNorm_def (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (ε γ : ℝ)
    (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) :
    ddgCoarseEnergyNorm P M hM₁ hMN ε γ β0 v =
      Real.sqrt (ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v) := by rfl

/-- Nonnegativity of `ddgCoarseEnergyNormSq`. -/
theorem ddgCoarseEnergyNormSq_nonneg (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) {ε γ : ℝ}
    {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hβ0 : ∀ j, 0 ≤ β0 j) (v : ℝ → ℝ) :
    0 ≤ ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v :=
  add_nonneg (add_nonneg (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg _ j _))
      (mul_nonneg hγ (Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg _ j _)))
    (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (div_nonneg (hβ0 _) (P.minStep_nonneg _)) (sq_nonneg _)))

/-- Nonnegativity of `ddgCoarseEnergyNorm`. -/
theorem ddgCoarseEnergyNorm_nonneg (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N) (ε γ : ℝ)
    (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) :
    0 ≤ ddgCoarseEnergyNorm P M hM₁ hMN ε γ β0 v := Real.sqrt_nonneg _

/-- Squared fine-submesh DDG energy norm on `[x_M, b]` (`M < N`). -/
noncomputable def ddgFineEnergyNormSq (M : ℕ) (hMN : M < N) (ε γ : ℝ)
    (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) : ℝ :=
  let Pf := P.fineSubpartition M hMN
  ε * (∑ j : Fin (N - M), cellNormSq Pf j (deriv v)) + γ * (∑ j : Fin (N - M), cellNormSq Pf j v) +
    ε * ∑ j : Fin (N - M + 1),
      (β0 ⟨M + j.val, by omega⟩ / P.minStep ⟨M + j.val, by omega⟩) * (nodeJump Pf v j) ^ 2

/-- Definitional unfolding of `ddgFineEnergyNormSq`. -/
theorem ddgFineEnergyNormSq_def (M : ℕ) (hMN : M < N) (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ)
    (v : ℝ → ℝ) :
    ddgFineEnergyNormSq P M hMN ε γ β0 v =
      ε * (∑ j : Fin (N - M), cellNormSq (P.fineSubpartition M hMN) j (deriv v)) +
        γ * (∑ j : Fin (N - M), cellNormSq (P.fineSubpartition M hMN) j v) +
        ε * ∑ j : Fin (N - M + 1),
          (β0 ⟨M + j.val, by omega⟩ / P.minStep ⟨M + j.val, by omega⟩) *
            (nodeJump (P.fineSubpartition M hMN) v j) ^ 2 := by rfl

/-- Fine-submesh DDG energy norm $\Vert v \Vert_{E, [x_M, b]}$. -/
noncomputable def ddgFineEnergyNorm (M : ℕ) (hMN : M < N) (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ)
    (v : ℝ → ℝ) : ℝ :=
  Real.sqrt (ddgFineEnergyNormSq P M hMN ε γ β0 v)

/-- Definitional unfolding of `ddgFineEnergyNorm`. -/
theorem ddgFineEnergyNorm_def (M : ℕ) (hMN : M < N) (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ)
    (v : ℝ → ℝ) :
    ddgFineEnergyNorm P M hMN ε γ β0 v = Real.sqrt (ddgFineEnergyNormSq P M hMN ε γ β0 v) := by rfl

/-- Nonnegativity of `ddgFineEnergyNormSq`. -/
theorem ddgFineEnergyNormSq_nonneg (M : ℕ) (hMN : M < N) {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ}
    (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hβ0 : ∀ j, 0 ≤ β0 j) (v : ℝ → ℝ) :
    0 ≤ ddgFineEnergyNormSq P M hMN ε γ β0 v :=
  add_nonneg (add_nonneg (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg _ j _))
      (mul_nonneg hγ (Finset.sum_nonneg fun j _ ↦ cellNormSq_nonneg _ j _)))
    (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (div_nonneg (hβ0 _) (P.minStep_nonneg _)) (sq_nonneg _)))

/-- Nonnegativity of `ddgFineEnergyNorm`. -/
theorem ddgFineEnergyNorm_nonneg (M : ℕ) (hMN : M < N) (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ)
    (v : ℝ → ℝ) : 0 ≤ ddgFineEnergyNorm P M hMN ε γ β0 v := Real.sqrt_nonneg _

end EnergyNorms

section EnergyNormBounds

private lemma weighted_sum_sqrt_triangle {ι : Type*} (s : Finset ι) {w a b c : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hc : ∀ i ∈ s, 0 ≤ c i) (hadd : ∀ i ∈ s, c i ≤ a i + b i) :
    Real.sqrt (∑ i ∈ s, w i * (c i) ^ 2) ≤
      Real.sqrt (∑ i ∈ s, w i * (a i) ^ 2) + Real.sqrt (∑ i ∈ s, w i * (b i) ^ 2) := by
  have h1 : ∑ i ∈ s, w i * (c i) ^ 2 ≤ ∑ i ∈ s, w i * (a i + b i) ^ 2 :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hc i hi) (hadd i hi) 2) (hw i hi)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i ↦ Real.sqrt (w i) * a i) (fun i ↦ Real.sqrt (w i) * b i)
  have hcs' : (∑ i ∈ s, w i * (a i * b i)) ^ 2 ≤
      (∑ i ∈ s, w i * (a i) ^ 2) * (∑ i ∈ s, w i * (b i) ^ 2) := by
    have heq1 : (∑ i ∈ s, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i)) =
        ∑ i ∈ s, w i * (a i * b i) := Finset.sum_congr rfl fun i hi ↦ by
      rw [show (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i) =
          (Real.sqrt (w i)) ^ 2 * (a i * b i) by ring, Real.sq_sqrt (hw i hi)]
    have heq2 : (∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2) = ∑ i ∈ s, w i * (a i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    have heq3 : (∑ i ∈ s, (Real.sqrt (w i) * b i) ^ 2) = ∑ i ∈ s, w i * (b i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
    rwa [heq1, heq2, heq3] at hcs
  have hcross : ∑ i ∈ s, w i * (a i * b i) ≤
      Real.sqrt (∑ i ∈ s, w i * (a i) ^ 2) * Real.sqrt (∑ i ∈ s, w i * (b i) ^ 2) := by
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _))]
    exact Real.le_sqrt_of_sq_le hcs'
  have hsq : ∑ i ∈ s, w i * (a i + b i) ^ 2 ≤
      (Real.sqrt (∑ i ∈ s, w i * (a i) ^ 2) + Real.sqrt (∑ i ∈ s, w i * (b i) ^ 2)) ^ 2 := by
    have hexp : (∑ i ∈ s, w i * (a i + b i) ^ 2) = (∑ i ∈ s, w i * (a i) ^ 2) +
        (∑ i ∈ s, w i * (b i) ^ 2) + 2 * ∑ i ∈ s, w i * (a i * b i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    nlinarith [Real.sq_sqrt (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg (a i))),
      Real.sq_sqrt (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg (b i)))]
  exact (Real.sqrt_le_sqrt h1).trans (by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact Real.sqrt_le_sqrt hsq)

private lemma general_energy_triangle {a b : ℝ} {m : ℕ} (Q : Partition1D a b m)
    {ε γ : ℝ} {wt : Fin (m + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hwt : ∀ j, 0 ≤ wt j)
    {u v : ℝ → ℝ} (hu_tr : HasCellTraces Q u) (hv_tr : HasCellTraces Q v)
    (hu_diff : ∀ j : Fin m, DifferentiableOn ℝ u (Q.cell j))
    (hv_diff : ∀ j : Fin m, DifferentiableOn ℝ v (Q.cell j))
    (hu_lp : ∀ j : Fin m, MemLp u 2 (volume.restrict (Q.cell j)))
    (hv_lp : ∀ j : Fin m, MemLp v 2 (volume.restrict (Q.cell j)))
    (hdu_lp : ∀ j : Fin m, MemLp (deriv u) 2 (volume.restrict (Q.cell j)))
    (hdv_lp : ∀ j : Fin m, MemLp (deriv v) 2 (volume.restrict (Q.cell j))) :
    Real.sqrt (ε * (∑ j : Fin m, cellNormSq Q j (deriv (u + v))) +
        γ * (∑ j : Fin m, cellNormSq Q j (u + v)) +
        ε * ∑ j : Fin (m + 1), wt j * (nodeJump Q (u + v) j) ^ 2) ≤
      Real.sqrt (ε * (∑ j : Fin m, cellNormSq Q j (deriv u)) +
          γ * (∑ j : Fin m, cellNormSq Q j u) +
          ε * ∑ j : Fin (m + 1), wt j * (nodeJump Q u j) ^ 2) +
        Real.sqrt (ε * (∑ j : Fin m, cellNormSq Q j (deriv v)) +
            γ * (∑ j : Fin m, cellNormSq Q j v) +
            ε * ∑ j : Fin (m + 1), wt j * (nodeJump Q v j) ^ 2) := by
  have hd_cell : ∀ j : Fin m, cellNorm Q j (deriv (u + v)) ≤
      cellNorm Q j (deriv u) + cellNorm Q j (deriv v) := fun j ↦ by
    have heq : Set.EqOn (deriv (u + v)) (deriv u + deriv v) (Q.cell j) := fun x hx ↦
      deriv_add ((hu_diff j x hx).differentiableAt ((Q.isOpen_cell j).mem_nhds hx))
        ((hv_diff j x hx).differentiableAt ((Q.isOpen_cell j).mem_nhds hx))
    rw [cellNorm_congr_eqOn Q j heq]; exact cellNorm_add_le Q j (hdu_lp j) (hdv_lp j)
  have ht1 := weighted_sum_sqrt_triangle (Finset.univ : Finset (Fin m))
    (w := fun _ ↦ ε) (a := fun j ↦ cellNorm Q j (deriv u))
    (b := fun j ↦ cellNorm Q j (deriv v)) (c := fun j ↦ cellNorm Q j (deriv (u + v)))
    (fun _ _ ↦ hε) (fun j _ ↦ cellNorm_nonneg Q j _) (fun j _ ↦ hd_cell j)
  have ht2 := weighted_sum_sqrt_triangle (Finset.univ : Finset (Fin m))
    (w := fun _ ↦ γ) (a := fun j ↦ cellNorm Q j u)
    (b := fun j ↦ cellNorm Q j v) (c := fun j ↦ cellNorm Q j (u + v))
    (fun _ _ ↦ hγ) (fun j _ ↦ cellNorm_nonneg Q j _)
    (fun j _ ↦ cellNorm_add_le Q j (hu_lp j) (hv_lp j))
  have ht3 := weighted_sum_sqrt_triangle (Finset.univ : Finset (Fin (m + 1)))
    (w := fun j ↦ ε * wt j) (a := fun j ↦ |nodeJump Q u j|)
    (b := fun j ↦ |nodeJump Q v j|) (c := fun j ↦ |nodeJump Q (u + v) j|)
    (fun j _ ↦ mul_nonneg hε (hwt j)) (fun _ _ ↦ abs_nonneg _)
    (fun j _ ↦ by rw [nodeJump_add Q hu_tr hv_tr j]; exact abs_add_le _ _)
  simp only [cellNorm_sq, sq_abs, ← Finset.mul_sum, mul_assoc] at ht1 ht2 ht3
  have h3t := weighted_sum_sqrt_triangle (Finset.univ : Finset (Fin 3))
    (w := fun _ ↦ (1 : ℝ))
    (a := ![Real.sqrt (ε * ∑ j, cellNormSq Q j (deriv u)),
      Real.sqrt (γ * ∑ j, cellNormSq Q j u),
      Real.sqrt (ε * ∑ j, wt j * (nodeJump Q u j) ^ 2)])
    (b := ![Real.sqrt (ε * ∑ j, cellNormSq Q j (deriv v)),
      Real.sqrt (γ * ∑ j, cellNormSq Q j v),
      Real.sqrt (ε * ∑ j, wt j * (nodeJump Q v j) ^ 2)])
    (c := ![Real.sqrt (ε * ∑ j, cellNormSq Q j (deriv (u + v))),
      Real.sqrt (γ * ∑ j, cellNormSq Q j (u + v)),
      Real.sqrt (ε * ∑ j, wt j * (nodeJump Q (u + v) j) ^ 2)])
    (fun _ _ ↦ zero_le_one) (fun i _ ↦ by fin_cases i <;> exact Real.sqrt_nonneg _)
    (fun i _ ↦ by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_three, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at h3t
  have hsq : ∀ (x : ℝ), 0 ≤ x → (Real.sqrt x) ^ 2 = x := fun _ hx ↦ Real.sq_sqrt hx
  rwa [hsq _ (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg Q _ _)),
    hsq _ (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg Q _ _)),
    hsq _ (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwt j) (sq_nonneg _))),
    hsq _ (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg Q _ _)),
    hsq _ (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg Q _ _)),
    hsq _ (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwt j) (sq_nonneg _))),
    hsq _ (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg Q _ _)),
    hsq _ (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg Q _ _)),
    hsq _ (mul_nonneg hε (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hwt j) (sq_nonneg _)))] at h3t

variable {a b : ℝ} {N : ℕ} (P : Partition1D a b N)

/-- Minkowski triangle inequality for the global DDG energy norm `ddgEnergyNorm`. -/
theorem ddgEnergyNorm_add_le {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ)
    (hβ0 : ∀ j, 0 ≤ β0 j) {u v : ℝ → ℝ} (hu_tr : HasCellTraces P u) (hv_tr : HasCellTraces P v)
    (hu_diff : ∀ j : Fin N, DifferentiableOn ℝ u (P.cell j))
    (hv_diff : ∀ j : Fin N, DifferentiableOn ℝ v (P.cell j))
    (hu_lp : MemLp u 2 (volume.restrict (Set.Ioo a b)))
    (hv_lp : MemLp v 2 (volume.restrict (Set.Ioo a b)))
    (hdu_lp : MemLp (deriv u) 2 (volume.restrict (Set.Ioo a b)))
    (hdv_lp : MemLp (deriv v) 2 (volume.restrict (Set.Ioo a b))) :
    ddgEnergyNorm P ε γ β0 (u + v) ≤
      ddgEnergyNorm P ε γ β0 u + ddgEnergyNorm P ε γ β0 v :=
  general_energy_triangle P hε hγ (fun j ↦ div_nonneg (hβ0 j) (P.minStep_nonneg j))
    hu_tr hv_tr hu_diff hv_diff
    ((memLp_Ioo_iff_forall_cell P).mp hu_lp) ((memLp_Ioo_iff_forall_cell P).mp hv_lp)
    ((memLp_Ioo_iff_forall_cell P).mp hdu_lp) ((memLp_Ioo_iff_forall_cell P).mp hdv_lp)

/-- Minkowski triangle inequality for the coarse-submesh DDG energy norm `ddgCoarseEnergyNorm`. -/
theorem ddgCoarseEnergyNorm_add_le (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hβ0 : ∀ j, 0 ≤ β0 j)
    {u v : ℝ → ℝ} (hu_tr : HasCellTraces P u) (hv_tr : HasCellTraces P v)
    (hu_diff : ∀ j : Fin N, DifferentiableOn ℝ u (P.cell j))
    (hv_diff : ∀ j : Fin N, DifferentiableOn ℝ v (P.cell j))
    (hu_lp : MemLp u 2 (volume.restrict (Set.Ioo a b)))
    (hv_lp : MemLp v 2 (volume.restrict (Set.Ioo a b)))
    (hdu_lp : MemLp (deriv u) 2 (volume.restrict (Set.Ioo a b)))
    (hdv_lp : MemLp (deriv v) 2 (volume.restrict (Set.Ioo a b))) :
    ddgCoarseEnergyNorm P M hM₁ hMN ε γ β0 (u + v) ≤
      ddgCoarseEnergyNorm P M hM₁ hMN ε γ β0 u + ddgCoarseEnergyNorm P M hM₁ hMN ε γ β0 v :=
  general_energy_triangle (P.coarseSubpartition M hM₁ hMN) hε hγ
    (fun _ ↦ div_nonneg (hβ0 _) (P.minStep_nonneg _))
    (fun j ↦ hu_tr ⟨j.val, Nat.lt_trans j.isLt hMN⟩)
    (fun j ↦ hv_tr ⟨j.val, Nat.lt_trans j.isLt hMN⟩)
    (fun j ↦ hu_diff ⟨j.val, Nat.lt_trans j.isLt hMN⟩)
    (fun j ↦ hv_diff ⟨j.val, Nat.lt_trans j.isLt hMN⟩)
    (fun j ↦ (memLp_Ioo_iff_forall_cell P).mp hu_lp ⟨j.val, Nat.lt_trans j.isLt hMN⟩)
    (fun j ↦ (memLp_Ioo_iff_forall_cell P).mp hv_lp ⟨j.val, Nat.lt_trans j.isLt hMN⟩)
    (fun j ↦ (memLp_Ioo_iff_forall_cell P).mp hdu_lp ⟨j.val, Nat.lt_trans j.isLt hMN⟩)
    (fun j ↦ (memLp_Ioo_iff_forall_cell P).mp hdv_lp ⟨j.val, Nat.lt_trans j.isLt hMN⟩)

/-- Minkowski triangle inequality for the fine-submesh DDG energy norm `ddgFineEnergyNorm`. -/
theorem ddgFineEnergyNorm_add_le (M : ℕ) (hMN : M < N)
    {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hβ0 : ∀ j, 0 ≤ β0 j)
    {u v : ℝ → ℝ} (hu_tr : HasCellTraces P u) (hv_tr : HasCellTraces P v)
    (hu_diff : ∀ j : Fin N, DifferentiableOn ℝ u (P.cell j))
    (hv_diff : ∀ j : Fin N, DifferentiableOn ℝ v (P.cell j))
    (hu_lp : MemLp u 2 (volume.restrict (Set.Ioo a b)))
    (hv_lp : MemLp v 2 (volume.restrict (Set.Ioo a b)))
    (hdu_lp : MemLp (deriv u) 2 (volume.restrict (Set.Ioo a b)))
    (hdv_lp : MemLp (deriv v) 2 (volume.restrict (Set.Ioo a b))) :
    ddgFineEnergyNorm P M hMN ε γ β0 (u + v) ≤
      ddgFineEnergyNorm P M hMN ε γ β0 u + ddgFineEnergyNorm P M hMN ε γ β0 v :=
  general_energy_triangle (P.fineSubpartition M hMN) hε hγ
    (fun _ ↦ div_nonneg (hβ0 _) (P.minStep_nonneg _))
    (fun j ↦ by
      rw [P.fineSubpartition_closedCell M hMN j, P.fineSubpartition_cell M hMN j]
      exact hu_tr ⟨M + j.val, by omega⟩)
    (fun j ↦ by
      rw [P.fineSubpartition_closedCell M hMN j, P.fineSubpartition_cell M hMN j]
      exact hv_tr ⟨M + j.val, by omega⟩)
    (fun j ↦ by rw [P.fineSubpartition_cell M hMN j]; exact hu_diff ⟨M + j.val, by omega⟩)
    (fun j ↦ by rw [P.fineSubpartition_cell M hMN j]; exact hv_diff ⟨M + j.val, by omega⟩)
    (fun j ↦ by
      rw [P.fineSubpartition_cell M hMN j]
      exact (memLp_Ioo_iff_forall_cell P).mp hu_lp ⟨M + j.val, by omega⟩)
    (fun j ↦ by
      rw [P.fineSubpartition_cell M hMN j]
      exact (memLp_Ioo_iff_forall_cell P).mp hv_lp ⟨M + j.val, by omega⟩)
    (fun j ↦ by
      rw [P.fineSubpartition_cell M hMN j]
      exact (memLp_Ioo_iff_forall_cell P).mp hdu_lp ⟨M + j.val, by omega⟩)
    (fun j ↦ by
      rw [P.fineSubpartition_cell M hMN j]
      exact (memLp_Ioo_iff_forall_cell P).mp hdv_lp ⟨M + j.val, by omega⟩)

private lemma ddgEnergyNormSq_eq_coarse_add_fine_sub (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) (v : ℝ → ℝ) :
    ddgEnergyNormSq P ε γ β0 v =
      ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v + ddgFineEnergyNormSq P M hMN ε γ β0 v -
        2 * ε * (β0 ⟨M, by omega⟩ / P.minStep ⟨M, by omega⟩) *
          leftLim v (P.node ⟨M, by omega⟩) * rightLim v (P.node ⟨M, by omega⟩) := by
  have hdv : (∑ j : Fin N, cellNormSq P j (deriv v)) =
      (∑ j : Fin M, cellNormSq (P.coarseSubpartition M hM₁ hMN) j (deriv v)) +
        ∑ j : Fin (N - M), cellNormSq (P.fineSubpartition M hMN) j (deriv v) :=
    Partition1D.sum_cells_split M hMN _
  have hv_sum : (∑ j : Fin N, cellNormSq P j v) =
      (∑ j : Fin M, cellNormSq (P.coarseSubpartition M hM₁ hMN) j v) +
        ∑ j : Fin (N - M), cellNormSq (P.fineSubpartition M hMN) j v :=
    Partition1D.sum_cells_split M hMN _
  let F : Fin (N + 1) → ℝ := fun j ↦ (β0 j / P.minStep j) * (nodeJump P v j) ^ 2
  have hsplit := Partition1D.sum_cells_split (N := N + 1) M (Nat.lt_succ_of_lt hMN) F
  have htail : (∑ j : Fin (N + 1 - M), F ⟨M + j.val, by omega⟩) =
      F ⟨M, by omega⟩ + ∑ j : Fin (N - M), F ⟨M + 1 + j.val, by omega⟩ := by
    let e : Fin (N + 1 - M) ≃ Fin (N - M + 1) := finCongr (by omega)
    rw [← Equiv.sum_comp e.symm, Fin.sum_univ_succ]
    refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    congr 1; ext; simp [e]; omega
  rw [htail] at hsplit
  have hc_jmp : (∑ j : Fin (M + 1),
      (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩) *
        (nodeJump (P.coarseSubpartition M hM₁ hMN) v j) ^ 2) =
      (∑ j : Fin M, F ⟨j.val, by omega⟩) +
        (β0 ⟨M, by omega⟩ / P.minStep ⟨M, by omega⟩) *
          (-leftLim v (P.node ⟨M, by omega⟩)) ^ 2 := by
    rw [Fin.sum_univ_castSucc]; congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hjM : j.val ≠ M := ne_of_lt j.isLt
      have hjN : j.val ≠ N := by omega
      dsimp only [F, Fin.val_castSucc]; congr 2
      by_cases hj0 : j.val = 0 <;> simp [nodeJump_def, hj0, hjM, hjN]
    · rw [nodeJump_last]; rfl
  have hf_jmp : (∑ j : Fin (N - M + 1),
      (β0 ⟨M + j.val, by omega⟩ / P.minStep ⟨M + j.val, by omega⟩) *
        (nodeJump (P.fineSubpartition M hMN) v j) ^ 2) =
      (β0 ⟨M, by omega⟩ / P.minStep ⟨M, by omega⟩) *
          (rightLim v (P.node ⟨M, by omega⟩)) ^ 2 +
        ∑ j : Fin (N - M), F ⟨M + 1 + j.val, by omega⟩ := by
    rw [Fin.sum_univ_succ]
    refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    have hadd : M + (j.val + 1) = M + 1 + j.val := by omega
    dsimp only [F, Fin.val_succ]; simp only [hadd]; congr 2
    by_cases hjlast : j.val + 1 = N - M
    · have hN : M + 1 + j.val = N := by omega
      rw [(Fin.ext (by simpa using hjlast) : j.succ = Fin.last (N - M)),
        (Fin.ext hN : (⟨M + 1 + j.val, by omega⟩ : Fin (N + 1)) = Fin.last N),
        nodeJump_last, nodeJump_last]
    · rw [nodeJump_interior _ v (Nat.succ_pos j.val) (show j.val + 1 < N - M by omega),
        nodeJump_interior P v (show 0 < M + 1 + j.val by omega) (show M + 1 + j.val < N by omega)]
      simp only [Partition1D.fineSubpartition_node, Fin.val_succ, hadd]
  have hFM : F ⟨M, by omega⟩ = (β0 ⟨M, by omega⟩ / P.minStep ⟨M, by omega⟩) *
      (rightLim v (P.node ⟨M, by omega⟩) - leftLim v (P.node ⟨M, by omega⟩)) ^ 2 := by
    dsimp only [F]; rw [nodeJump_interior P v (by simp; omega) (by simp [hMN])]
  rw [ddgEnergyNormSq_def, ddgCoarseEnergyNormSq_def, ddgFineEnergyNormSq_def, hdv, hv_sum]
  change _ + _ + ε * ∑ j : Fin (N + 1), F j = _
  rw [hsplit, hFM, hc_jmp, hf_jmp]; ring

/-- Exact coarse-plus-fine decomposition of `ddgEnergyNormSq` when both one-sided traces at `x_M`
vanish (`leftLim v x_M = 0` and `rightLim v x_M = 0`). -/
theorem ddgEnergyNormSq_eq_coarse_add_fine_of_zero_traces (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) {v : ℝ → ℝ}
    (hleft : leftLim v (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) = 0)
    (hright : rightLim v (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) = 0) :
    ddgEnergyNormSq P ε γ β0 v =
      ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v + ddgFineEnergyNormSq P M hMN ε γ β0 v := by
  rw [ddgEnergyNormSq_eq_coarse_add_fine_sub P M hM₁ hMN ε γ β0 v, hleft, hright]; ring

/-- Global-from-coarse-plus-fine squared energy inequality:
`ddgEnergyNormSq ≤ 2 * (ddgCoarseEnergyNormSq + ddgFineEnergyNormSq)`. -/
theorem ddgEnergyNormSq_le_two_mul_coarse_add_fine (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (v : ℝ → ℝ) :
    ddgEnergyNormSq P ε γ β0 v ≤
      2 * (ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v + ddgFineEnergyNormSq P M hMN ε γ β0 v) := by
  rw [ddgEnergyNormSq_eq_coarse_add_fine_sub P M hM₁ hMN ε γ β0 v]
  let Pf := P.fineSubpartition M hMN
  let Pc := P.coarseSubpartition M hM₁ hMN
  have hwM : 0 ≤ ε * (β0 ⟨M, by omega⟩ / P.minStep ⟨M, by omega⟩) :=
    mul_nonneg hε (div_nonneg (hβ0 _) (P.minStep_nonneg _))
  have hc_last : ε * (β0 ⟨M, by omega⟩ / P.minStep ⟨M, by omega⟩) *
      (leftLim v (P.node ⟨M, by omega⟩)) ^ 2 ≤ ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v := by
    rw [ddgCoarseEnergyNormSq_def]
    have h1 := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin (M + 1) ↦
        (β0 ⟨j.val, by omega⟩ / P.minStep ⟨j.val, by omega⟩) * (nodeJump Pc v j) ^ 2)
      (fun _ _ ↦ mul_nonneg (div_nonneg (hβ0 _) (P.minStep_nonneg _)) (sq_nonneg _))
      (Finset.mem_univ (Fin.last M))) hε
    rw [nodeJump_last] at h1
    simp only [Pc, Fin.val_last, neg_sq, ← mul_assoc] at h1
    have hd_nn : 0 ≤ ε * (∑ j : Fin M, cellNormSq (P.coarseSubpartition M hM₁ hMN) j (deriv v)) +
        γ * (∑ j : Fin M, cellNormSq (P.coarseSubpartition M hM₁ hMN) j v) :=
      add_nonneg (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg _ _ _))
        (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg _ _ _))
    linarith
  have hf_zero : ε * (β0 ⟨M, by omega⟩ / P.minStep ⟨M, by omega⟩) *
      (rightLim v (P.node ⟨M, by omega⟩)) ^ 2 ≤ ddgFineEnergyNormSq P M hMN ε γ β0 v := by
    rw [ddgFineEnergyNormSq_def]
    have h1 := mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j : Fin (N - M + 1) ↦
        (β0 ⟨M + j.val, by omega⟩ / P.minStep ⟨M + j.val, by omega⟩) * (nodeJump Pf v j) ^ 2)
      (fun _ _ ↦ mul_nonneg (div_nonneg (hβ0 _) (P.minStep_nonneg _)) (sq_nonneg _))
      (Finset.mem_univ (0 : Fin (N - M + 1)))) hε
    rw [nodeJump_zero] at h1
    simp only [Pf, Fin.val_zero, Nat.add_zero, ← mul_assoc] at h1
    have hd_nn : 0 ≤ ε * (∑ j : Fin (N - M), cellNormSq (P.fineSubpartition M hMN) j (deriv v)) +
        γ * (∑ j : Fin (N - M), cellNormSq (P.fineSubpartition M hMN) j v) :=
      add_nonneg (mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg _ _ _))
        (mul_nonneg hγ (Finset.sum_nonneg fun _ _ ↦ cellNormSq_nonneg _ _ _))
    linarith
  nlinarith [mul_nonneg hwM
    (sq_nonneg (leftLim v (P.node ⟨M, by omega⟩) + rightLim v (P.node ⟨M, by omega⟩)))]

/-- Global-from-coarse-plus-fine DDG energy norm bound:
`ddgEnergyNorm ≤ √2 * (ddgCoarseEnergyNorm + ddgFineEnergyNorm)`. -/
theorem ddgEnergyNorm_le_sqrt_two_mul_coarse_add_fine (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    {ε γ : ℝ} {β0 : Fin (N + 1) → ℝ} (hε : 0 ≤ ε) (hγ : 0 ≤ γ) (hβ0 : ∀ j, 0 ≤ β0 j)
    (v : ℝ → ℝ) :
    ddgEnergyNorm P ε γ β0 v ≤
      Real.sqrt 2 *
        (ddgCoarseEnergyNorm P M hM₁ hMN ε γ β0 v + ddgFineEnergyNorm P M hMN ε γ β0 v) := by
  have hc_nn := ddgCoarseEnergyNormSq_nonneg P M hM₁ hMN hε hγ hβ0 v
  have hf_nn := ddgFineEnergyNormSq_nonneg P M hMN hε hγ hβ0 v
  have hsq := ddgEnergyNormSq_le_two_mul_coarse_add_fine P M hM₁ hMN hε hγ hβ0 v
  have hsum_le : ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v +
        ddgFineEnergyNormSq P M hMN ε γ β0 v ≤
      (ddgCoarseEnergyNorm P M hM₁ hMN ε γ β0 v + ddgFineEnergyNorm P M hMN ε γ β0 v) ^ 2 := by
    rw [ddgCoarseEnergyNorm_def, ddgFineEnergyNorm_def]
    nlinarith [Real.sq_sqrt hc_nn, Real.sq_sqrt hf_nn,
      mul_nonneg (Real.sqrt_nonneg (ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v))
        (Real.sqrt_nonneg (ddgFineEnergyNormSq P M hMN ε γ β0 v))]
  rw [ddgEnergyNorm_def]
  exact (Real.sqrt_le_sqrt (hsq.trans (mul_le_mul_of_nonneg_left hsum_le (by norm_num)))).trans_eq
    (by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (add_nonneg
      (ddgCoarseEnergyNorm_nonneg P M hM₁ hMN ε γ β0 v)
      (ddgFineEnergyNorm_nonneg P M hMN ε γ β0 v))])

/-- When `v` vanishes on `(P.node ⟨M, _⟩, b)`, the global squared DDG energy norm equals the
coarse-submesh squared DDG energy norm. -/
theorem ddgEnergyNormSq_eq_coarse_of_eqOn_zero (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) {v : ℝ → ℝ}
    (hv0 : Set.EqOn v 0 (Set.Ioo (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) b)) :
    ddgEnergyNormSq P ε γ β0 v = ddgCoarseEnergyNormSq P M hM₁ hMN ε γ β0 v := by
  let Pf := P.fineSubpartition M hMN
  let xM := P.node ⟨M, Nat.lt_succ_of_lt hMN⟩
  have hxM_lt : xM < b := node_lt_right_of_lt P hMN
  have hright0 : rightLim v xM = 0 := by
    rw [rightLim_congr_Ioo hxM_lt hv0]; exact rightLim_const 0 xM
  have hf_sub : ∀ j : Fin (N - M), Pf.cell j ⊆ Set.Ioo xM b := fun j x hx ↦ by
    rw [P.fineSubpartition_cell M hMN j, Partition1D.mem_cell] at hx
    exact ⟨(P.monotone_node (by simp [Fin.le_def])).trans_lt hx.1,
      hx.2.trans_le (P.node_le_right _)⟩
  have hf_v : ∀ j : Fin (N - M), cellNormSq Pf j v = 0 := fun j ↦ by
    rw [cellNormSq_congr_eqOn Pf j (hv0.mono (hf_sub j)), cellNormSq_zero]
  have hf_dv : ∀ j : Fin (N - M), cellNormSq Pf j (deriv v) = 0 := fun j ↦ by
    have hdv0 : Set.EqOn (deriv v) 0 (Set.Ioo xM b) :=
      (eqOn_deriv_of_eqOn_Ioo hv0).trans fun x _ ↦ deriv_const x (0 : ℝ)
    rw [cellNormSq_congr_eqOn Pf j (hdv0.mono (hf_sub j)), cellNormSq_zero]
  have hf_jmp : ∀ j : Fin (N - M + 1), nodeJump Pf v j = 0 := fun j ↦ by
    by_cases hj0 : j.val = 0
    · rw [(Fin.ext hj0 : j = 0), nodeJump_zero]; exact hright0
    · by_cases hjlast : j.val = N - M
      · rw [(Fin.ext hjlast : j = Fin.last (N - M)), nodeJump_last,
          leftLim_congr_Ioo hxM_lt hv0]
        change -leftLim (fun _ ↦ (0 : ℝ)) b = 0; simp
      · have hp : 0 < j.val := by omega
        have hl : j.val < N - M := by omega
        have hgt := left_lt_node_of_pos Pf hp
        have hlt := node_lt_right_of_lt Pf hl
        rw [nodeJump_interior Pf v hp hl,
          rightLim_congr_Ioo hlt (hv0.mono (Set.Ioo_subset_Ioo_left hgt.le)),
          leftLim_congr_Ioo hgt (hv0.mono (Set.Ioo_subset_Ioo_right hlt.le))]
        change rightLim (fun _ ↦ (0 : ℝ)) _ - leftLim (fun _ ↦ (0 : ℝ)) _ = 0; simp
  have hf_zero : ddgFineEnergyNormSq P M hMN ε γ β0 v = 0 := by
    rw [ddgFineEnergyNormSq_def]; simp [Pf, hf_v, hf_dv, hf_jmp]
  rw [ddgEnergyNormSq_eq_coarse_add_fine_sub P M hM₁ hMN ε γ β0 v, hright0, hf_zero]; ring

/-- When `v` vanishes on `(P.node ⟨M, _⟩, b]`, `ddgEnergyNorm` equals `ddgCoarseEnergyNorm`. -/
theorem ddgEnergyNorm_eq_coarse_of_eqOn_Ioc_zero (M : ℕ) (hM₁ : 1 ≤ M) (hMN : M < N)
    (ε γ : ℝ) (β0 : Fin (N + 1) → ℝ) {v : ℝ → ℝ}
    (hv0 : Set.EqOn v 0 (Set.Ioc (P.node ⟨M, Nat.lt_succ_of_lt hMN⟩) b)) :
    ddgEnergyNorm P ε γ β0 v = ddgCoarseEnergyNorm P M hM₁ hMN ε γ β0 v := by
  rw [ddgEnergyNorm_def, ddgCoarseEnergyNorm_def,
    ddgEnergyNormSq_eq_coarse_of_eqOn_zero P M hM₁ hMN ε γ β0 (hv0.mono Set.Ioo_subset_Ioc_self)]

end EnergyNormBounds

section PenaltySchedules

/-- Penalty schedule for order-$(k + 1/2)$ supercloseness:
$\kappa_0 \varepsilon^{-1} N^{-1}$ on $j < N / 2$, $\kappa_0$ at $j = N / 2$, and $\kappa_0 N$ on
$j > N / 2$ (recovering `\eqref{eq:A-4}` when $\kappa_0 = \beta_1^2$). -/
noncomputable def penaltyScheduleThm3 (ε κ₀ : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if j.val < N / 2 then κ₀ * ε⁻¹ * (N : ℝ)⁻¹
  else if j.val = N / 2 then κ₀ else κ₀ * (N : ℝ)

/-- Definitional unfolding of `penaltyScheduleThm3`. -/
theorem penaltyScheduleThm3_def (ε κ₀ : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    penaltyScheduleThm3 ε κ₀ N j =
      if j.val < N / 2 then κ₀ * ε⁻¹ * (N : ℝ)⁻¹
      else if j.val = N / 2 then κ₀ else κ₀ * (N : ℝ) := by rfl

/-- Uniform lower bound on `penaltyScheduleThm3` when `0 < ε`, `1 ≤ N`, `0 < C_ε`, and
`ε * N ≤ C_ε`. -/
theorem le_penaltyScheduleThm3 {ε κ₀ C_ε M₀ : ℝ} {N : ℕ} (hε : 0 < ε) (hN : 1 ≤ N)
    (hC : 0 < C_ε) (hεN : ε * (N : ℝ) ≤ C_ε) (hM₀ : 0 ≤ M₀)
    (hκ : max 1 C_ε * M₀ ≤ κ₀) (j : Fin (N + 1)) :
    M₀ ≤ penaltyScheduleThm3 ε κ₀ N j := by
  have h1 : M₀ ≤ κ₀ := by nlinarith [le_max_left 1 C_ε]
  have h2 : C_ε * M₀ ≤ κ₀ := (mul_le_mul_of_nonneg_right (le_max_right 1 C_ε) hM₀).trans hκ
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [penaltyScheduleThm3_def]
  split_ifs with hlt heq
  · rw [mul_assoc, ← mul_inv]
    calc M₀ = C_ε * M₀ * C_ε⁻¹ := by field_simp [hC.ne']
      _ ≤ κ₀ * C_ε⁻¹ := mul_le_mul_of_nonneg_right h2 (inv_nonneg.mpr hC.le)
      _ ≤ κ₀ * (ε * (N : ℝ))⁻¹ := mul_le_mul_of_nonneg_left
          (inv_anti₀ (mul_pos hε (by linarith)) hεN) (le_trans hM₀ h1)
  · exact h1
  · exact (mul_one M₀).symm.trans_le (mul_le_mul h1 hN_ge zero_le_one (le_trans hM₀ h1))

/-- Literal penalty schedule of `\eqref{eq:Arrr-4}`:
$\beta_1^2$ for $j < N / 2$, $\beta_1^2 N^{-1}$ at $j = N / 2$, and $\beta_1^2 N^2$ for
$j > N / 2$. -/
noncomputable def penaltyScheduleThm4Literal (β1 : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if j.val < N / 2 then β1 ^ 2
  else if j.val = N / 2 then β1 ^ 2 * (N : ℝ)⁻¹ else β1 ^ 2 * (N : ℝ) ^ 2

/-- Definitional unfolding of `penaltyScheduleThm4Literal`. -/
theorem penaltyScheduleThm4Literal_def (β1 : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    penaltyScheduleThm4Literal β1 N j =
      if j.val < N / 2 then β1 ^ 2
      else if j.val = N / 2 then β1 ^ 2 * (N : ℝ)⁻¹ else β1 ^ 2 * (N : ℝ) ^ 2 := by rfl

/-- Repaired coercivity-preserving penalty schedule for order-$(k + 1)$ supercloseness:
$\kappa_0$ on $j \le N / 2$ and $\kappa_0 N^2$ on $j > N / 2$. -/
noncomputable def penaltyScheduleThm4 (κ₀ : ℝ) (N : ℕ) (j : Fin (N + 1)) : ℝ :=
  if j.val ≤ N / 2 then κ₀ else κ₀ * (N : ℝ) ^ 2

/-- Definitional unfolding of `penaltyScheduleThm4`. -/
theorem penaltyScheduleThm4_def (κ₀ : ℝ) (N : ℕ) (j : Fin (N + 1)) :
    penaltyScheduleThm4 κ₀ N j = if j.val ≤ N / 2 then κ₀ else κ₀ * (N : ℝ) ^ 2 := by rfl

/-- Uniform lower bound on `penaltyScheduleThm4` when `1 ≤ N` and `0 ≤ M₀ ≤ κ₀`. -/
theorem le_penaltyScheduleThm4 {κ₀ M₀ : ℝ} {N : ℕ} (hN : 1 ≤ N) (hM₀ : 0 ≤ M₀)
    (hκ : M₀ ≤ κ₀) (j : Fin (N + 1)) :
    M₀ ≤ penaltyScheduleThm4 κ₀ N j := by
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  rw [penaltyScheduleThm4_def]
  split_ifs
  · exact hκ
  · exact (mul_one M₀).symm.trans_le (mul_le_mul hκ hN_ge zero_le_one (le_trans hM₀ hκ))

end PenaltySchedules

end Papers.arxiv_2402_08912
