module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulin Gong, Wenbo Li, Shiping Liu,
   "Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of
   regular graphs", arXiv:2406.17505 (v3), https://arxiv.org/abs/2406.17505. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
public import PaperLib.Combinatorics.SpectralGraph.NonBacktracking.ChebyshevPoly
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2406_17505.KestenMcKaySpectral
public import Papers.arxiv_2406_17505.NonBacktrackingOp
public import Papers.arxiv_2406_17505.NonBacktrackingWalks
public import Papers.arxiv_2406_17505.WalkCounting
public import TauCeti.Combinatorics.Graph.Serre.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Group
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Papers.arxiv_2406_17505.SpecialFunctionExpansions
import Papers.arxiv_2406_17505.StieltjesTransforms

/-!
# Operator Walk Decomposition and Banach-Algebra Chebyshev Exponential Expansion

This module formalizes the operator walk decomposition (`Proposition 6.1`) and the
Banach-algebra Serre–Chebyshev expansion of $\exp(z S)$ from Section 6.2 and the proof of
Proposition 6.2 (Section 6.3) of Gong, Li, and Liu (*Discrete trace formulas and holomorphic
functional calculus for the adjacency matrix of regular graphs*, `arXiv:2406.17505v3`) under
standard Lean axioms:

- `adjOp_pow_eq_sum_nbwOp`: operator form of `Proposition 6.1`, expressing $A^n$ in terms of the
  non-backtracking walk operators $A_{n - 2k}$.
- `inner_single_nbwOp_single` and `inner_single_adjOp_pow_single`: matrix-entry identities
  $\langle \mathbf{1}_u, A_r \mathbf{1}_v \rangle = N_r(u, v)$ and
  $\langle \mathbf{1}_u, A^n \mathbf{1}_v \rangle = W_n(u, v)$.
- `hasSum_exp_smul_serreChebyshev`: Banach-algebra expansion of $\exp(z S)$ in
  $X_{r,q}(S)$ with modified Bessel coefficients.
- Shared Bessel, Chebyshev, and Kesten–McKay integrability lemmas reused across the Section 6
  applications.
-/

public section

namespace Papers.arxiv_2406_17505

open Complex Filter MeasureTheory Metric Polynomial Set TauCeti TauCeti.SerreGraph Topology
open PaperLib PaperLib.Polynomial
open scoped BigOperators ENNReal InnerProductSpace

/-! ### Section 6.2: Operator Walk Decomposition (Proposition 6.1) -/

section OperatorWalkDecomposition

/-- **Proposition 6.1 (operator form)**: on a `(q + 1)`-regular Serre graph (`1 ≤ q`), the
`n`-th power of the adjacency operator decomposes along non-backtracking walk operators as
$$A^n = \sum_{k=0}^{\lfloor n/2 \rfloor}
\left(\sum_{m=0}^k \left(\binom{n}{m} - \binom{n}{m-1}\right) q^m\right) A_{n - 2k}.$$ -/
theorem adjOp_pow_eq_sum_nbwOp {Γ : SerreGraph} {q : ℕ} (hReg : IsRegular Γ (q + 1))
    (hq : 1 ≤ q) (n : ℕ) :
    adjOp Γ hReg ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (∑ m ∈ Finset.range (k + 1),
          ((Polynomial.ballotChooseDiff n m : ℂ) * (q : ℂ) ^ m)) •
          nbwOp Γ hReg (n - 2 * k) := by
  have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : lp (fun _ : Γ.V ↦ ℂ) 2 →L[ℂ] lp (fun _ : Γ.V ↦ ℂ) 2 :=
    ((q : ℂ) ^ (-(1 / 2 : ℂ))) • adjOp Γ hReg
  have hpow_n : (q : ℂ) ^ ((n : ℂ) / 2) = ((q : ℂ) ^ ((1 : ℂ) / 2)) ^ n := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ← ih, ← Complex.cpow_add _ _ hq_ne]
      congr 1; push_cast; ring
  have hq_half_mul : (q : ℂ) ^ ((1 : ℂ) / 2) * (q : ℂ) ^ (-(1 / 2 : ℂ)) = 1 := by
    rw [← Complex.cpow_add _ _ hq_ne]; norm_num
  have hq_scale : (q : ℂ) ^ ((n : ℂ) / 2) * ((q : ℂ) ^ (-(1 / 2 : ℂ))) ^ n = 1 := by
    rw [hpow_n, ← mul_pow, hq_half_mul, one_pow]
  have hpoly : (Polynomial.X : ℂ[X]) ^ n =
      ∑ k ∈ Finset.range (n / 2 + 1),
        Polynomial.C (∑ m ∈ Finset.range (k + 1),
          ((q : ℂ)⁻¹) ^ (k - m) * (Polynomial.ballotChooseDiff n m : ℂ)) *
          Polynomial.serreChebyshev ℂ (q : ℕ∞) (n - 2 * k) := by
    apply Polynomial.funext; intro x
    simpa [Polynomial.eval_finsetSum, Polynomial.serreParamInv_natCast] using
      pow_eq_sum_eval_serreChebyshev (q : ℕ∞) n x
  have haev : S ^ n = ∑ k ∈ Finset.range (n / 2 + 1),
      (∑ m ∈ Finset.range (k + 1),
        ((q : ℂ)⁻¹) ^ (k - m) * (Polynomial.ballotChooseDiff n m : ℂ)) •
        Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) (n - 2 * k)) := by
    have h := congrArg (Polynomial.aeval S) hpoly
    rw [map_pow, Polynomial.aeval_X, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, Algebra.smul_def]
  have hS_pow : ((q : ℂ) ^ ((n : ℂ) / 2)) • S ^ n = adjOp Γ hReg ^ n := by
    dsimp [S]; rw [smul_pow, smul_smul, hq_scale, one_smul]
  rw [← hS_pow, haev, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  have hk2 : 2 * k ≤ n := by omega
  rw [nbwOp_eq_serreChebyshev hReg hq (n - 2 * k), smul_smul, smul_smul, Finset.mul_sum,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  have hq_split : (q : ℂ) ^ ((n : ℂ) / 2) =
      (q : ℂ) ^ k * (q : ℂ) ^ (((n - 2 * k : ℕ) : ℂ) / 2) := by
    rw [← Complex.cpow_natCast (q : ℂ) k, ← Complex.cpow_add _ _ hq_ne]
    congr 1; rw [Nat.cast_sub hk2, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hq_pow_km : (q : ℂ) ^ k * ((q : ℂ)⁻¹) ^ (k - m) = (q : ℂ) ^ m := by
    have hkm : k = m + (k - m) := (Nat.add_sub_of_le (by omega)).symm
    conv_lhs => lhs; rw [hkm, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hq_ne, one_pow, mul_one]
  calc (q : ℂ) ^ ((n : ℂ) / 2) *
          (((q : ℂ)⁻¹) ^ (k - m) * (Polynomial.ballotChooseDiff n m : ℂ))
      = ((q : ℂ) ^ k * ((q : ℂ)⁻¹) ^ (k - m)) *
          ((Polynomial.ballotChooseDiff n m : ℂ) *
            (q : ℂ) ^ (((n - 2 * k : ℕ) : ℂ) / 2)) := by rw [hq_split]; ring
    _ = (Polynomial.ballotChooseDiff n m : ℂ) * (q : ℂ) ^ m *
          (q : ℂ) ^ (((n - 2 * k : ℕ) : ℂ) / 2) := by rw [hq_pow_km]; ring

/-- Matrix entry of the non-backtracking walk operator $A_r$ between indicator basis vectors:
$$\langle \mathbf{1}_u, A_r \mathbf{1}_v \rangle = N_r(u, v).$$ -/
theorem inner_single_nbwOp_single {Γ : SerreGraph} [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (r : ℕ) (u v : Γ.V) :
    ⟪lp.single 2 u 1, (nbwOp Γ hReg r) (lp.single 2 v 1)⟫_ℂ = (nbwCount Γ r u v : ℂ) := by
  rw [lp.inner_single_left, nbwOp_apply]
  simp only [lp.coeFn_single, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [tsum_eq_single v (fun w hw => ite_eq_right_iff.mpr fun h => absurd h hw)]
  simp [nbwMatrix_def]

/-- Matrix entry of the `n`-th power of the adjacency operator between indicator basis vectors:
$$\langle \mathbf{1}_u, A^n \mathbf{1}_v \rangle = W_n(u, v; \Gamma).$$ -/
theorem inner_single_adjOp_pow_single {Γ : SerreGraph} [DecidableEq Γ.V] {q : ℕ}
    (hReg : IsRegular Γ (q + 1)) (hq : 1 ≤ q) (n : ℕ) (u v : Γ.V) :
    ⟪lp.single 2 u 1, (adjOp Γ hReg ^ n) (lp.single 2 v 1)⟫_ℂ = (walkCount Γ n u v : ℂ) := by
  rw [adjOp_pow_eq_sum_nbwOp hReg hq n, sum_apply, inner_sum]
  have hsum :
      (∑ k ∈ Finset.range (n / 2 + 1),
        ⟪lp.single 2 u 1,
          ((∑ m ∈ Finset.range (k + 1),
            (Polynomial.ballotChooseDiff n m : ℂ) * (q : ℂ) ^ m) •
            nbwOp Γ hReg (n - 2 * k)) (lp.single 2 v 1)⟫_ℂ) =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (∑ m ∈ Finset.range (k + 1),
          (Polynomial.ballotChooseDiff n m : ℂ) * (q : ℂ) ^ m) *
          (nbwCount Γ (n - 2 * k) u v : ℂ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [smul_apply, inner_smul_right, inner_single_nbwOp_single]
  rw [hsum]
  have hcast := congrArg (Int.cast : ℤ → ℂ) (walkCount_eq_sum_nbwCount hReg n u v)
  push_cast at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.ballotChooseDiff_def]
  push_cast
  by_cases hm : m = 0 <;> simp [hm]

end OperatorWalkDecomposition

/-! ### Shared Analytic Bounds and Kesten–McKay Helpers -/

section SharedAnalyticBounds

private lemma hasSum_real_pow_div_factorial (x : ℝ) :
    HasSum (fun j : ℕ ↦ x ^ j / (j.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-- Every continuous function `ℝ → ℂ` is integrable against `kestenMcKayMeasure q`
for `1 ≤ q`. -/
theorem integrable_kestenMcKay_of_continuous {q : ℕ} (hq : 1 ≤ q) {f : ℝ → ℂ}
    (hf : Continuous f) : Integrable f (kestenMcKayMeasure (q : ℝ)) := by
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable M ?_
  filter_upwards [ae_mem_Icc_kestenMcKay_stieltjes hq] with x hx
  exact hM x hx

/-- Uniform norm bound for `Complex.besselI m w` at integer order `m : ℕ`. -/
theorem norm_besselI_natCast_le_two (m : ℕ) (w : ℂ) :
    ‖Complex.besselI m w‖ ≤ ((‖w‖ / 2) ^ m / m.factorial) * Real.exp ((‖w‖ / 2) ^ 2) := by
  have hdom :=
    (hasSum_real_pow_div_factorial ((‖w‖ / 2) ^ 2)).mul_left ((‖w‖ / 2) ^ m / m.factorial)
  have hterm_le : ∀ j : ℕ,
      ‖(w / 2) ^ (2 * j + m) / ((j.factorial : ℂ) * ((j + m).factorial : ℂ))‖ ≤
        ((‖w‖ / 2) ^ m / m.factorial) * (((‖w‖ / 2) ^ 2) ^ j / j.factorial) := by
    intro j
    simp only [norm_div, norm_pow, Complex.norm_ofNat, norm_mul, Complex.norm_natCast,
      pow_add, pow_mul]
    have hfact : (m.factorial : ℝ) * (j.factorial : ℝ) ≤
        (j.factorial : ℝ) * ((j + m).factorial : ℝ) := by
      exact_mod_cast (by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (Nat.factorial_le (by omega)))
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hfact).trans_eq (by ring)
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom.summable
  rw [← (Complex.hasSum_besselI_natCast m w).tsum_eq]
  exact (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hterm_le hdom.summable).trans_eq hdom.tsum_eq)

/-- Uniform norm bound for `Complex.besselJ m w` at integer order `m : ℕ`. -/
theorem norm_besselJ_natCast_le_two (m : ℕ) (w : ℂ) :
    ‖Complex.besselJ m w‖ ≤ ((‖w‖ / 2) ^ m / m.factorial) * Real.exp ((‖w‖ / 2) ^ 2) := by
  have hrel := besselI_I_mul_natCast m w
  have hnorm : ‖Complex.besselJ m w‖ = ‖Complex.besselI m (Complex.I * w)‖ := by
    rw [hrel, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  rw [hnorm]
  refine (norm_besselI_natCast_le_two m (Complex.I * w)).trans_eq ?_
  rw [norm_mul, Complex.norm_I, one_mul]

/-- Pointwise bound `‖X_{n,q}(x)‖ ≤ n + 1` on `x ∈ [-2, 2]` for `1 ≤ q`. -/
theorem norm_eval_serreChebyshev_le_of_mem_Icc {q : ℕ} (hq : 1 ≤ q) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-2 : ℝ) 2) :
    ‖(Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval (x : ℂ)‖ ≤ (n : ℝ) + 1 := by
  have h4 : 0 ≤ 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  let u : ℂ := ((x / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.I
  have hu_sq : Complex.normSq u = 1 := by
    dsimp [u]; rw [Complex.normSq_add_mul_I, div_pow, div_pow, Real.sq_sqrt h4]; ring
  have hu_norm : ‖u‖ = 1 := by rw [Complex.norm_def, hu_sq, Real.sqrt_one]
  have hu_inv : u⁻¹ =
      ((x / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [u]
    calc (((x / 2 : ℝ) : ℂ) + ((Real.sqrt (4 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.I) *
          (((x / 2 : ℝ) : ℂ) - ((Real.sqrt (4 - x ^ 2) / 2 : ℝ) : ℂ) * Complex.I)
        = (((x / 2 : ℝ) ^ 2 + (Real.sqrt (4 - x ^ 2) / 2) ^ 2 : ℝ) : ℂ) := by
            push_cast
            linear_combination -(((Real.sqrt (4 - x ^ 2) : ℂ) ^ 2) / 4) * Complex.I_sq
      _ = 1 := by
            norm_cast; rw [div_pow, div_pow, Real.sq_sqrt h4]; ring
  have hu_add : u + u⁻¹ = (x : ℂ) := by
    dsimp [u] at hu_inv ⊢; rw [hu_inv]; push_cast; ring
  rw [← hu_add]
  simpa [hu_norm] using Polynomial.norm_eval_serreChebyshev_add_inv_le (q := (q : ℕ∞))
    (by exact_mod_cast (by omega : q ≠ 0)) n (le_of_eq hu_norm.symm)

end SharedAnalyticBounds

/-! ### Banach-Algebra Serre–Chebyshev Exponential Expansion -/

section BanachExponential

private lemma factorial_mul_factorial_le_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  rw [Nat.add_sub_cancel_left] at h
  calc a.factorial * b.factorial = 1 * (a.factorial * b.factorial) := (one_mul _).symm
    _ ≤ (a + b).choose a * (a.factorial * b.factorial) :=
      Nat.mul_le_mul_right _ (Nat.choose_pos (Nat.le_add_right a b))
    _ = (a + b).factorial := by linarith

private lemma coeff_serreChebyshev_abs_le (q m i : ℕ) :
    |(Polynomial.serreChebyshev ℝ (q : ℕ∞) m).coeff i| ≤ (2 : ℝ) ^ m := by
  induction m using Nat.twoStepInduction generalizing i with
  | zero => cases i <;> simp [Polynomial.coeff_one]
  | one => rcases i with _ | _ | i <;> simp [Polynomial.coeff_X]
  | more m ihm0 ihm1 =>
    rcases m with _ | k
    · rw [zero_add, Polynomial.serreChebyshev_two, Polynomial.serreParamInv_natCast]
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      have hqinv : (0 : ℝ) ≤ (q : ℝ)⁻¹ ∧ (q : ℝ)⁻¹ ≤ 1 := by
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp
        · exact ⟨by positivity, inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq)⟩
      rcases i with _ | _ | _ | i
      · simp only [OfNat.zero_ne_ofNat, ↓reduceIte, zero_sub, abs_neg]
        rw [abs_of_nonneg (by linarith [hqinv.1])]
        linarith [hqinv.2]
      · simp
      · simp
      · simp
    · rw [show k + 1 + 2 = k + 3 by omega, Polynomial.serreChebyshev_add_three]
      rcases i with _ | i
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul_zero, zero_sub, abs_neg]
        exact (ihm0 0).trans (pow_le_pow_right₀ one_le_two (by omega))
      · simp only [Polynomial.coeff_sub, Polynomial.coeff_X_mul]
        have h1 := ihm1 i; have h2 := ihm0 (i + 1)
        have h3 : |(Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 2)).coeff i -
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 1)).coeff (i + 1)| ≤
            |(Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 2)).coeff i| +
              |(Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 1)).coeff (i + 1)| := by
          rw [abs_le]; constructor <;>
            linarith [neg_abs_le ((Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 2)).coeff i),
              le_abs_self ((Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 2)).coeff i),
              neg_abs_le ((Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 1)).coeff (i + 1)),
              le_abs_self ((Polynomial.serreChebyshev ℝ (q : ℕ∞) (k + 1)).coeff (i + 1))]
        have h2le : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1 + 1) :=
          pow_le_pow_right₀ one_le_two (by omega)
        calc _ ≤ (2 : ℝ) ^ (k + 1 + 1) + (2 : ℝ) ^ (k + 1) := by
              rw [show k + 2 = k + 1 + 1 by omega] at h3; linarith
          _ ≤ (2 : ℝ) ^ (k + 1 + 1) + (2 : ℝ) ^ (k + 1 + 1) := by linarith
          _ = (2 : ℝ) ^ (k + 3) := by
              rw [show k + 3 = (k + 1 + 1) + 1 by omega, pow_succ]; ring

private lemma norm_serreChebyshev_coeff_le (q n i : ℕ) (hi : i ≤ n) :
    ‖(Polynomial.serreChebyshev ℂ (q : ℕ∞) n).coeff i‖ ≤ (2 : ℝ) ^ n * (n.choose i : ℝ) := by
  rw [← Polynomial.map_algebraMap_serreChebyshev_real, Polynomial.coeff_map,
    Complex.coe_algebraMap, Complex.norm_real]
  have h1 : (1 : ℝ) ≤ (n.choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi
  calc |(Polynomial.serreChebyshev ℝ (q : ℕ∞) n).coeff i|
      ≤ (2 : ℝ) ^ n := coeff_serreChebyshev_abs_le q n i
    _ = (2 : ℝ) ^ n * 1 := (mul_one _).symm
    _ ≤ (2 : ℝ) ^ n * (n.choose i : ℝ) := mul_le_mul_of_nonneg_left h1 (by positivity)

private lemma norm_aeval_serreChebyshev_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    (q n : ℕ) (S : 𝔸) :
    ‖Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) n)‖ ≤
      max ‖(1 : 𝔸)‖ 1 * (2 * (‖S‖ + 1)) ^ n := by
  have hpow : ∀ i : ℕ, ‖S ^ i‖ ≤ max ‖(1 : 𝔸)‖ 1 * ‖S‖ ^ i := by
    intro i; induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, pow_succ]
      calc ‖S ^ i * S‖ ≤ ‖S ^ i‖ * ‖S‖ := norm_mul_le _ _
        _ ≤ (max ‖(1 : 𝔸)‖ 1 * ‖S‖ ^ i) * ‖S‖ :=
            mul_le_mul_of_nonneg_right ih (norm_nonneg _)
        _ = max ‖(1 : 𝔸)‖ 1 * (‖S‖ ^ i * ‖S‖) := by ring
  rw [Polynomial.aeval_eq_sum_range, Polynomial.natDegree_serreChebyshev]
  calc ‖∑ i ∈ Finset.range (n + 1),
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).coeff i • S ^ i‖
      ≤ ∑ i ∈ Finset.range (n + 1),
          ‖(Polynomial.serreChebyshev ℂ (q : ℕ∞) n).coeff i • S ^ i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1),
          ((2 : ℝ) ^ n * (n.choose i : ℝ)) * (max ‖(1 : 𝔸)‖ 1 * ‖S‖ ^ i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_smul]
        exact mul_le_mul (norm_serreChebyshev_coeff_le q n i hin)
          (hpow i) (norm_nonneg _) (by positivity)
    _ = max ‖(1 : 𝔸)‖ 1 * (2 : ℝ) ^ n *
          ∑ i ∈ Finset.range (n + 1), ‖S‖ ^ i * 1 ^ (n - i) * (n.choose i : ℝ) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; simp; ring
    _ = max ‖(1 : 𝔸)‖ 1 * (2 : ℝ) ^ n * (‖S‖ + 1) ^ n := by rw [add_pow]
    _ = max ‖(1 : 𝔸)‖ 1 * (2 * (‖S‖ + 1)) ^ n := by rw [mul_pow]; ring

private noncomputable def ballotTerm (q : ℕ) (z : ℂ) (n k : ℕ) : ℂ :=
  (z ^ (n + 2 * k) / ((n + 2 * k).factorial : ℂ)) *
    (∑ m ∈ Finset.range (k + 1),
      ((q : ℂ)⁻¹) ^ (k - m) * (Polynomial.ballotChooseDiff (n + 2 * k) m : ℂ))

private def ballotSigmaEquiv : (Σ m : ℕ, Finset.range (m / 2 + 1)) ≃ ℕ × ℕ where
  toFun s := (s.1 - 2 * s.2.1, s.2.1)
  invFun p := ⟨p.1 + 2 * p.2, ⟨p.2, Finset.mem_range.mpr (by omega)⟩⟩
  left_inv := fun ⟨m, ⟨k, hk⟩⟩ => by
    have hk' : k < m / 2 + 1 := Finset.mem_range.mp hk
    have hm : m - 2 * k + 2 * k = m := by omega
    refine Sigma.ext hm ?_
    have hfin : ∀ {a b : ℕ} (_ : a = b) (x : ℕ) (hx1 : x ∈ Finset.range a)
        (hx2 : x ∈ Finset.range b),
        HEq (⟨x, hx1⟩ : Finset.range a) (⟨x, hx2⟩ : Finset.range b) := by
      rintro a _ rfl x hx1 hx2; rfl
    exact hfin (by rw [hm]) k _ hk
  right_inv := fun ⟨n, k⟩ => by
    dsimp; exact Prod.ext (by omega) rfl

private lemma ballotTerm_norm_le {q : ℕ} (hq : 1 ≤ q) (z : ℂ) (n k : ℕ) :
    ‖ballotTerm q z n k‖ ≤
      (2 * (2 * ‖z‖) ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ)) * (k + 1 : ℝ) := by
  dsimp [ballotTerm]
  rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  have hsum_le : ‖∑ m ∈ Finset.range (k + 1),
      ((q : ℂ)⁻¹) ^ (k - m) * (Polynomial.ballotChooseDiff (n + 2 * k) m : ℂ)‖ ≤
      (k + 1 : ℝ) * 2 ^ (n + 2 * k + 1) := by
    calc _ ≤ ∑ m ∈ Finset.range (k + 1),
            ‖((q : ℂ)⁻¹) ^ (k - m) * (Polynomial.ballotChooseDiff (n + 2 * k) m : ℂ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ Finset.range (k + 1), (2 : ℝ) ^ (n + 2 * k + 1) := by
          refine Finset.sum_le_sum fun m _ => ?_
          rw [norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
          have hqinv : ((q : ℝ)⁻¹) ^ (k - m) ≤ 1 :=
            pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq))
          have hbd : ‖(Polynomial.ballotChooseDiff (n + 2 * k) m : ℂ)‖ ≤
              (2 : ℝ) ^ (n + 2 * k + 1) := by
            rw [Complex.norm_intCast, Polynomial.ballotChooseDiff_def]; rcases m with _ | m'
            · simp only [↓reduceIte, sub_zero, Nat.choose_zero_right]
              exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (n + 2 * k + 1))
            · simp only [Nat.add_eq_zero_iff, one_ne_zero,
                and_false, ↓reduceIte, Nat.add_sub_cancel, Int.cast_sub, Int.cast_natCast]
              have habs : |(Nat.choose (n + 2 * k) (m' + 1) : ℝ) -
                  (Nat.choose (n + 2 * k) m' : ℝ)| ≤
                  (Nat.choose (n + 2 * k) (m' + 1) : ℝ) +
                    (Nat.choose (n + 2 * k) m' : ℝ) := by
                rw [abs_le]; constructor <;>
                  linarith [Nat.cast_nonneg (α := ℝ) (Nat.choose (n + 2 * k) (m' + 1)),
                    Nat.cast_nonneg (α := ℝ) (Nat.choose (n + 2 * k) m')]
              have hch1 : (Nat.choose (n + 2 * k) (m' + 1) : ℝ) ≤ (2 : ℝ) ^ (n + 2 * k) := by
                exact_mod_cast Nat.choose_le_two_pow (n := n + 2 * k) (k := m' + 1)
              have hch2 : (Nat.choose (n + 2 * k) m' : ℝ) ≤ (2 : ℝ) ^ (n + 2 * k) := by
                exact_mod_cast Nat.choose_le_two_pow (n := n + 2 * k) (k := m')
              linarith [show (2 : ℝ) ^ (n + 2 * k + 1) =
                (2 : ℝ) ^ (n + 2 * k) + (2 : ℝ) ^ (n + 2 * k) by ring]
          calc ((q : ℝ)⁻¹) ^ (k - m) * ‖(Polynomial.ballotChooseDiff (n + 2 * k) m : ℂ)‖
              ≤ 1 * (2 : ℝ) ^ (n + 2 * k + 1) :=
                mul_le_mul hqinv hbd (norm_nonneg _) zero_le_one
            _ = (2 : ℝ) ^ (n + 2 * k + 1) := one_mul _
      _ = (k + 1 : ℝ) * 2 ^ (n + 2 * k + 1) := by simp
  calc ‖z‖ ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ) *
        ‖∑ m ∈ Finset.range (k + 1),
          ((q : ℂ)⁻¹) ^ (k - m) * (Polynomial.ballotChooseDiff (n + 2 * k) m : ℂ)‖
      ≤ ‖z‖ ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ) *
          ((k + 1 : ℝ) * 2 ^ (n + 2 * k + 1)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (2 * (2 * ‖z‖) ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ)) * (k + 1 : ℝ) := by
        rw [pow_succ', mul_pow]; ring

private lemma summable_ballot_prod_majorant (R : ℝ) (hR : 0 ≤ R) :
    Summable (fun p : ℕ × ℕ ↦
      (2 * R ^ (p.1 + 2 * p.2) / ((p.1 + 2 * p.2).factorial : ℝ)) * (p.2 + 1 : ℝ)) := by
  let u : ℝ := R + 1
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hf1 := (hasSum_real_pow_div_factorial u).summable.mul_left 2
  have hf2 : Summable (fun k : ℕ ↦ (k + 1 : ℝ) * ((u ^ 2) ^ k / (k.factorial : ℝ))) := by
    refine (hasSum_real_pow_div_factorial (2 * u ^ 2)).summable.of_nonneg_of_le
      (fun _ ↦ by positivity) fun k => ?_
    have hk2 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ k := by
      exact_mod_cast (Nat.lt_two_pow_self (n := k))
    calc (k + 1 : ℝ) * ((u ^ 2) ^ k / (k.factorial : ℝ))
        ≤ (2 : ℝ) ^ k * ((u ^ 2) ^ k / (k.factorial : ℝ)) := by gcongr
      _ = (2 * u ^ 2) ^ k / (k.factorial : ℝ) := by rw [mul_pow]; ring
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p => ?_)
    (hf1.mul_of_nonneg hf2 (fun _ ↦ by positivity) (fun _ ↦ by positivity))
  have hfact : (p.1.factorial : ℝ) * (p.2.factorial : ℝ) ≤
      ((p.1 + 2 * p.2).factorial : ℝ) := by
    exact_mod_cast (factorial_mul_factorial_le_add p.1 p.2).trans (Nat.factorial_le (by omega))
  have hpow : R ^ (p.1 + 2 * p.2) ≤ u ^ p.1 * (u ^ 2) ^ p.2 := by
    calc R ^ (p.1 + 2 * p.2) ≤ u ^ (p.1 + 2 * p.2) := pow_le_pow_left₀ hR (by linarith) _
      _ = u ^ p.1 * (u ^ 2) ^ p.2 := by rw [pow_add, pow_mul]
  calc (2 * R ^ (p.1 + 2 * p.2) / ((p.1 + 2 * p.2).factorial : ℝ)) * (p.2 + 1 : ℝ)
      ≤ (2 * (u ^ p.1 * (u ^ 2) ^ p.2) / ((p.1.factorial : ℝ) * (p.2.factorial : ℝ))) *
          (p.2 + 1 : ℝ) := by gcongr
    _ = (2 * (u ^ p.1 / (p.1.factorial : ℝ))) *
          ((p.2 + 1 : ℝ) * ((u ^ 2) ^ p.2 / (p.2.factorial : ℝ))) := by ring

private lemma hasSum_ballotSeries_mul_aeval {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {q : ℕ} (hq : 1 ≤ q) (z : ℂ) (S : 𝔸) :
    HasSum
      (fun r : ℕ ↦ (∑' k : ℕ, ballotTerm q z r k) •
        Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) r))
      (NormedSpace.exp (z • S)) := by
  let C : ℝ := max ‖(1 : 𝔸)‖ 1
  have hC : 0 ≤ C := by positivity
  let g : ℕ × ℕ → 𝔸 := fun p =>
    ballotTerm q z p.1 p.2 • Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) p.1)
  have hg_norm : Summable (fun p : ℕ × ℕ ↦ ‖g p‖) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p => ?_)
      ((summable_ballot_prod_majorant (2 * ‖z‖ * (2 * (‖S‖ + 1))) (by positivity)).mul_left C)
    dsimp [g]; rw [norm_smul]
    have hpow_m : (2 * ‖z‖ * (2 * (‖S‖ + 1))) ^ (p.1 + 2 * p.2) =
        (2 * ‖z‖) ^ (p.1 + 2 * p.2) * (2 * (‖S‖ + 1)) ^ (p.1 + 2 * p.2) := mul_pow _ _ _
    have hS_pow : (2 * (‖S‖ + 1)) ^ p.1 ≤ (2 * (‖S‖ + 1)) ^ (p.1 + 2 * p.2) :=
      pow_le_pow_right₀ (by linarith [norm_nonneg S]) (by omega)
    have h1 : 0 ≤ 2 * (2 * ‖z‖) ^ (p.1 + 2 * p.2) /
        ((p.1 + 2 * p.2).factorial : ℝ) * (p.2 + 1 : ℝ) := by positivity
    calc ‖ballotTerm q z p.1 p.2‖ *
          ‖Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) p.1)‖
        ≤ ((2 * (2 * ‖z‖) ^ (p.1 + 2 * p.2) / ((p.1 + 2 * p.2).factorial : ℝ)) *
            (p.2 + 1 : ℝ)) * (C * (2 * (‖S‖ + 1)) ^ p.1) :=
          mul_le_mul (ballotTerm_norm_le hq z p.1 p.2)
            (norm_aeval_serreChebyshev_le q p.1 S) (norm_nonneg _) (by positivity)
      _ = C * (((2 * (2 * ‖z‖) ^ (p.1 + 2 * p.2) / ((p.1 + 2 * p.2).factorial : ℝ)) *
            (p.2 + 1 : ℝ)) * (2 * (‖S‖ + 1)) ^ p.1) := by ring
      _ ≤ C * (((2 * (2 * ‖z‖) ^ (p.1 + 2 * p.2) / ((p.1 + 2 * p.2).factorial : ℝ)) *
            (p.2 + 1 : ℝ)) * (2 * (‖S‖ + 1)) ^ (p.1 + 2 * p.2)) := by gcongr
      _ = C * ((2 * (2 * ‖z‖ * (2 * (‖S‖ + 1))) ^ (p.1 + 2 * p.2) /
            ((p.1 + 2 * p.2).factorial : ℝ)) * (p.2 + 1 : ℝ)) := by
          rw [hpow_m]; ring
  have hg_summ : Summable g := hg_norm.of_norm
  have hc_summ : Summable (fun p : ℕ × ℕ ↦ ballotTerm q z p.1 p.2) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ ballotTerm_norm_le hq z p.1 p.2)
      (summable_ballot_prod_majorant (2 * ‖z‖) (by positivity))
  have h1 : HasSum (fun r : ℕ ↦ (∑' k : ℕ, ballotTerm q z r k) •
      Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) r)) (∑' p : ℕ × ℕ, g p) := by
    have hfib := hg_summ.hasSum.prod_fiberwise fun r => (hg_summ.prod_factor r).hasSum
    refine hfib.congr_fun fun r => ?_
    exact ((hc_summ.prod_factor r).hasSum.smul_const
      (Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) r))).tsum_eq.symm
  have h2 : HasSum
      (fun m : ℕ ↦ ∑ k ∈ Finset.range (m / 2 + 1), g (m - 2 * k, k))
      (∑' p : ℕ × ℕ, g p) := by
    have hsig := (ballotSigmaEquiv.hasSum_iff.mpr hg_summ.hasSum).sigma fun m => hasSum_fintype _
    refine hsig.congr_fun fun m => ?_
    dsimp only [Function.comp_def, ballotSigmaEquiv]
    exact (Finset.sum_coe_sort (Finset.range (m / 2 + 1)) (fun k => g (m - 2 * k, k))).symm
  have h2' : HasSum (fun m : ℕ ↦ (z ^ m / (m.factorial : ℂ)) • S ^ m) (∑' p : ℕ × ℕ, g p) := by
    refine h2.congr_fun fun m => ?_
    have hpoly : (Polynomial.X : ℂ[X]) ^ m =
        ∑ k ∈ Finset.range (m / 2 + 1),
          Polynomial.C (∑ j ∈ Finset.range (k + 1),
            ((q : ℂ)⁻¹) ^ (k - j) * (Polynomial.ballotChooseDiff m j : ℂ)) *
            Polynomial.serreChebyshev ℂ (q : ℕ∞) (m - 2 * k) := by
      apply Polynomial.funext; intro x
      simpa [Polynomial.eval_finsetSum, Polynomial.serreParamInv_natCast] using
        pow_eq_sum_eval_serreChebyshev (q : ℕ∞) m x
    have haev : S ^ m = ∑ k ∈ Finset.range (m / 2 + 1),
        (∑ j ∈ Finset.range (k + 1),
          ((q : ℂ)⁻¹) ^ (k - j) * (Polynomial.ballotChooseDiff m j : ℂ)) •
          Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) (m - 2 * k)) := by
      have h := congrArg (Polynomial.aeval S) hpoly
      rw [map_pow, Polynomial.aeval_X, map_sum] at h
      rw [h]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, Polynomial.aeval_C, Algebra.smul_def]
    rw [haev, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk; dsimp [g, ballotTerm]
    rw [Nat.sub_add_cancel (by omega : 2 * k ≤ m), smul_smul]
  have hexp_S : HasSum (fun m : ℕ ↦ (z ^ m / (m.factorial : ℂ)) • S ^ m)
      (NormedSpace.exp (z • S)) := by
    refine (NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (z • S)).congr_fun fun m => ?_
    rw [NormedSpace.expSeries_apply_eq, smul_pow, smul_smul, div_eq_inv_mul, mul_comm]
  rwa [h2'.unique hexp_S] at h1

private lemma bessel_series_norm_le {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : z ≠ 0) (n : ℕ) :
    ‖z⁻¹ * ∑' k : ℕ,
      ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
        Complex.besselI (n + 2 * k + 1) (2 * z)‖ ≤
      Real.exp (2 * ‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ)) := by
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hdom := (hasSum_real_pow_div_factorial (‖z‖ ^ 2)).mul_left
    (‖z‖ * Real.exp (‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ)))
  have hterm : ∀ k : ℕ,
      ‖((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
        Complex.besselI (n + 2 * k + 1) (2 * z)‖ ≤
      (‖z‖ * Real.exp (‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ))) *
        ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) := by
    intro k
    rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_natCast]
    have hqinv : ((q : ℝ)⁻¹) ^ k ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hq))
    have hcast : ‖(n : ℂ) + 2 * (k : ℂ) + 1‖ = ((n + 2 * k + 1 : ℕ) : ℝ) := by
      rw [show (n : ℂ) + 2 * (k : ℂ) + 1 = ((n + 2 * k + 1 : ℕ) : ℂ) by push_cast; ring,
        Complex.norm_natCast]
    have hb := norm_besselI_natCast_le_two (n + 2 * k + 1) (2 * z)
    push_cast at hb
    rw [show ‖2 * z‖ / 2 = ‖z‖ by
      rw [norm_mul, Complex.norm_ofNat, mul_div_cancel_left₀ _ two_ne_zero]] at hb
    have hfact_cancel : ((n + 2 * k + 1 : ℕ) : ℝ) *
        (‖z‖ ^ (n + 2 * k + 1) / ((n + 2 * k + 1).factorial : ℝ)) =
        ‖z‖ * (‖z‖ ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ']
      field_simp [(by positivity : ((n + 2 * k + 1 : ℕ) : ℝ) ≠ 0)]
    have hfact_le : (n.factorial : ℝ) * (k.factorial : ℝ) ≤ ((n + 2 * k).factorial : ℝ) := by
      exact_mod_cast (factorial_mul_factorial_le_add n k).trans (Nat.factorial_le (by omega))
    calc ((q : ℝ)⁻¹) ^ k * ‖(n : ℂ) + 2 * (k : ℂ) + 1‖ *
          ‖Complex.besselI (n + 2 * k + 1) (2 * z)‖
        ≤ 1 * ((n + 2 * k + 1 : ℕ) : ℝ) *
            ((‖z‖ ^ (n + 2 * k + 1) / ((n + 2 * k + 1).factorial : ℝ)) *
              Real.exp (‖z‖ ^ 2)) := by
          rw [hcast]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hqinv (by positivity)) hb
            (norm_nonneg _) (by positivity)
      _ = (‖z‖ * (‖z‖ ^ (n + 2 * k) / ((n + 2 * k).factorial : ℝ))) * Real.exp (‖z‖ ^ 2) := by
          rw [one_mul, ← mul_assoc, hfact_cancel]
      _ ≤ (‖z‖ * (‖z‖ ^ (n + 2 * k) / ((n.factorial : ℝ) * (k.factorial : ℝ)))) *
            Real.exp (‖z‖ ^ 2) := by gcongr
      _ = (‖z‖ * Real.exp (‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ))) *
            ((‖z‖ ^ 2) ^ k / (k.factorial : ℝ)) := by rw [pow_add, pow_mul]; ring
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom.summable
  rw [norm_mul, norm_inv]
  have htsum_le := (norm_tsum_le_tsum_norm hnorm_sum).trans
    ((hnorm_sum.tsum_le_tsum hterm hdom.summable).trans_eq hdom.tsum_eq)
  calc ‖z‖⁻¹ * ‖∑' k : ℕ, ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
          Complex.besselI (n + 2 * k + 1) (2 * z)‖
      ≤ ‖z‖⁻¹ * ((‖z‖ * Real.exp (‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ))) *
          Real.exp (‖z‖ ^ 2)) := mul_le_mul_of_nonneg_left htsum_le (by positivity)
    _ = Real.exp (2 * ‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ)) := by
        rw [show 2 * ‖z‖ ^ 2 = ‖z‖ ^ 2 + ‖z‖ ^ 2 by ring, Real.exp_add]
        field_simp [hz_pos.ne']

private lemma ballot_besselI_series_eq {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : z ≠ 0) (r : ℕ) :
    (∑' k : ℕ, ballotTerm q z r k) =
      z⁻¹ * ∑' k : ℕ, ((q : ℂ)⁻¹) ^ k * ((r : ℂ) + 2 * (k : ℂ) + 1) *
        Complex.besselI (r + 2 * k + 1) (2 * z) := by
  have : IsProbabilityMeasure (kestenMcKayMeasure (q : ℝ)) :=
    isProbabilityMeasure_kestenMcKayMeasure (Nat.one_le_cast.mpr hq)
  let d : ℕ → ℂ := fun n =>
    z⁻¹ * ∑' k : ℕ, ((q : ℂ)⁻¹) ^ k * ((n : ℂ) + 2 * (k : ℂ) + 1) *
      Complex.besselI (n + 2 * k + 1) (2 * z)
  have hc_prod_summ : Summable (fun p : ℕ × ℕ ↦ ballotTerm q z p.1 p.2) :=
    Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun p ↦ ballotTerm_norm_le hq z p.1 p.2)
      (summable_ballot_prod_majorant (2 * ‖z‖) (by positivity))
  have hdiff_zero : ∀ x : ℝ,
      HasSum (fun n : ℕ ↦ ((∑' k : ℕ, ballotTerm q z n k) - d n) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval (x : ℂ)) 0 := by
    intro x
    have hexp := hasSum_ballotSeries_mul_aeval hq z (x : ℂ)
    simp only [smul_eq_mul, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] at hexp
    rw [← Complex.exp_eq_exp_ℂ] at hexp
    have hexp' : HasSum (fun r : ℕ ↦ (∑' k : ℕ, ballotTerm q z r k) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)) (Complex.exp (z * (x : ℂ))) :=
      hexp.congr_fun fun n => by
        rw [show (algebraMap ℂ ℂ : ℂ →+* ℂ) = RingHom.id ℂ from rfl, Polynomial.map_id]
    have hsub := hexp'.sub (hasSum_exp_mul_eq_besselI_serreChebyshev_of_ne_zero hq hz (x : ℂ))
    simpa [sub_mul, sub_self, d, mul_assoc] using hsub
  have had_summ :
      Summable (fun n : ℕ ↦ ‖(∑' k : ℕ, ballotTerm q z n k) - d n‖ * ((n : ℝ) + 1)) := by
    have h1 : Summable (fun n : ℕ ↦ ‖∑' k : ℕ, ballotTerm q z n k‖ * ((n : ℝ) + 1)) := by
      have hprod1 :
          Summable (fun p : ℕ × ℕ ↦ ‖ballotTerm q z p.1 p.2‖ * ((p.1 : ℝ) + 1)) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p => ?_)
          (summable_ballot_prod_majorant (4 * ‖z‖) (by positivity))
        have hn1 : (p.1 : ℝ) + 1 ≤ (2 : ℝ) ^ (p.1 + 2 * p.2) := by
          exact_mod_cast (Nat.lt_two_pow_self (n := p.1)).trans_le
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right p.1 (2 * p.2)))
        have hpow4 : (4 * ‖z‖) ^ (p.1 + 2 * p.2) =
            (2 * ‖z‖) ^ (p.1 + 2 * p.2) * (2 : ℝ) ^ (p.1 + 2 * p.2) := by
          rw [← mul_pow]; congr 1; ring
        calc ‖ballotTerm q z p.1 p.2‖ * ((p.1 : ℝ) + 1)
            ≤ ((2 * (2 * ‖z‖) ^ (p.1 + 2 * p.2) / ((p.1 + 2 * p.2).factorial : ℝ)) *
                (p.2 + 1 : ℝ)) * (2 : ℝ) ^ (p.1 + 2 * p.2) :=
              mul_le_mul (ballotTerm_norm_le hq z p.1 p.2) hn1 (by positivity) (by positivity)
          _ = (2 * (4 * ‖z‖) ^ (p.1 + 2 * p.2) / ((p.1 + 2 * p.2).factorial : ℝ)) *
                (p.2 + 1 : ℝ) := by
              rw [hpow4]; ring
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n => ?_) hprod1.prod
      have ha_n : Summable (fun k : ℕ ↦ ballotTerm q z n k) := hc_prod_summ.prod_factor n
      calc ‖∑' k : ℕ, ballotTerm q z n k‖ * ((n : ℝ) + 1)
          ≤ (∑' k : ℕ, ‖ballotTerm q z n k‖) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm ha_n.norm) (by positivity)
        _ = ∑' k : ℕ, ‖ballotTerm q z n k‖ * ((n : ℝ) + 1) := tsum_mul_right.symm
    have h2 : Summable (fun n : ℕ ↦ ‖d n‖ * ((n : ℝ) + 1)) := by
      refine ((hasSum_real_pow_div_factorial (2 * ‖z‖)).summable.mul_left
        (Real.exp (2 * ‖z‖ ^ 2))).of_nonneg_of_le (fun _ ↦ by positivity) fun n => ?_
      have hn1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by
        exact_mod_cast (Nat.lt_two_pow_self (n := n))
      calc ‖d n‖ * ((n : ℝ) + 1)
          ≤ (Real.exp (2 * ‖z‖ ^ 2) * (‖z‖ ^ n / (n.factorial : ℝ))) * (2 : ℝ) ^ n :=
            mul_le_mul (bessel_series_norm_le hq hz n) hn1 (by positivity) (by positivity)
        _ = Real.exp (2 * ‖z‖ ^ 2) * ((2 * ‖z‖) ^ n / (n.factorial : ℝ)) := by rw [mul_pow]; ring
    exact (h1.add h2).of_nonneg_of_le (fun _ ↦ by positivity) fun n => by
      calc ‖(∑' k : ℕ, ballotTerm q z n k) - d n‖ * ((n : ℝ) + 1)
          ≤ (‖∑' k : ℕ, ballotTerm q z n k‖ + ‖d n‖) * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
        _ = ‖∑' k : ℕ, ballotTerm q z n k‖ * ((n : ℝ) + 1) + ‖d n‖ * ((n : ℝ) + 1) :=
            add_mul _ _ _
  have hint_zero :
      (∑' n : ℕ, ∫ x : ℝ, (((∑' k : ℕ, ballotTerm q z n k) - d n) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval (x : ℂ) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ))
        ∂kestenMcKayMeasure (q : ℝ)) = 0 := by
    have hcont : ∀ n : ℕ, Continuous (fun x : ℝ ↦ ((∑' k : ℕ, ballotTerm q z n k) - d n) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval (x : ℂ) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)) := fun n =>
      (continuous_const.mul ((Polynomial.continuous _).comp Complex.continuous_ofReal)).mul
        ((Polynomial.continuous _).comp Complex.continuous_ofReal)
    rw [MeasureTheory.integral_tsum_of_summable_integral_norm
      (fun n => integrable_kestenMcKay_of_continuous hq (hcont n)) ?_]
    · have heq0 : (fun x : ℝ ↦ ∑' n : ℕ, ((∑' k : ℕ, ballotTerm q z n k) - d n) *
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval (x : ℂ) *
          (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)) = fun _ ↦ 0 := by
        ext x
        exact ((hdiff_zero x).mul_right
          ((Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ))).tsum_eq.trans (zero_mul _)
      rw [heq0, integral_zero]
    · refine (had_summ.mul_right ((r : ℝ) + 1)).of_nonneg_of_le
        (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n => ?_
      have hae : ∀ᵐ (x : ℝ) ∂kestenMcKayMeasure (q : ℝ),
          ‖((∑' k : ℕ, ballotTerm q z n k) - d n) *
            (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval (x : ℂ) *
            (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)‖ ≤
          ‖(∑' k : ℕ, ballotTerm q z n k) - d n‖ * ((n : ℝ) + 1) * ((r : ℝ) + 1) := by
        filter_upwards [ae_mem_Icc_kestenMcKay_stieltjes hq] with x hx
        rw [norm_mul, norm_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (norm_eval_serreChebyshev_le_of_mem_Icc hq n hx) (norm_nonneg _))
          (norm_eval_serreChebyshev_le_of_mem_Icc hq r hx) (norm_nonneg _) (by positivity)
      exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const _) hae).trans_eq (by simp)
  have horth_c : ∀ n : ℕ,
      (∫ x : ℝ, (((∑' k : ℕ, ballotTerm q z n k) - d n) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval (x : ℂ) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ))
        ∂kestenMcKayMeasure (q : ℝ)) =
      ((∑' k : ℕ, ballotTerm q z n k) - d n) *
        (if r ≠ n then (0 : ℂ) else if n = 0 then 1 else 1 + (q : ℂ)⁻¹) := by
    intro n
    have hpull : (fun x : ℝ ↦ ((∑' k : ℕ, ballotTerm q z n k) - d n) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) n).eval (x : ℂ) *
        (Polynomial.serreChebyshev ℂ (q : ℕ∞) r).eval (x : ℂ)) =
        fun x : ℝ ↦ ((∑' k : ℕ, ballotTerm q z n k) - d n) *
          (((Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ) := by
      ext x
      rw [← Polynomial.ofReal_eval_serreChebyshev, ← Polynomial.ofReal_eval_serreChebyshev]
      push_cast; ring
    have hofReal :
        (∫ x : ℝ, (((Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x : ℝ) : ℂ)
          ∂kestenMcKayMeasure (q : ℝ)) =
        ((∫ x : ℝ, (Polynomial.serreChebyshev ℝ (q : ℕ∞) n).eval x *
            (Polynomial.serreChebyshev ℝ (q : ℕ∞) r).eval x
          ∂kestenMcKayMeasure (q : ℝ) : ℝ) : ℂ) := integral_ofReal
    rw [hpull, integral_const_mul, hofReal,
      integral_serreChebyshev_mul_kestenMcKayMeasure hq n r]
    by_cases hrn : r ≠ n
    · simp [hrn]
    · rw [ne_eq, not_not] at hrn; subst hrn
      by_cases hr0 : r = 0 <;> simp [hr0]
  simp_rw [horth_c] at hint_zero
  rw [tsum_eq_single r (fun n hnr => by simp [Ne.symm hnr])] at hint_zero
  simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hint_zero
  have hnorm_ne : (if r = 0 then (1 : ℂ) else 1 + (q : ℂ)⁻¹) ≠ 0 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · simp only [hr0, ↓reduceIte]; intro h0
      have hre0 := congrArg Complex.re h0
      simp only [add_re, one_re, inv_re, natCast_re, normSq_natCast, zero_re] at hre0
      have hnonneg : 0 ≤ (q : ℝ) / ((q : ℝ) * (q : ℝ)) := by positivity
      linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hint_zero).resolve_right hnorm_ne)

/-- Banach-algebra expansion of $\exp(z S)$ along Serre–Chebyshev polynomials
$X_{r,q}(S)$ for `1 ≤ q` and `z ≠ 0`. -/
theorem hasSum_exp_smul_serreChebyshev {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]
    [CompleteSpace 𝔸] {q : ℕ} (hq : 1 ≤ q) {z : ℂ} (hz : z ≠ 0) (S : 𝔸) :
    HasSum
      (fun r : ℕ ↦
        (z⁻¹ * ∑' k : ℕ,
          ((q : ℂ)⁻¹) ^ k * ((r : ℂ) + 2 * (k : ℂ) + 1) *
            Complex.besselI (r + 2 * k + 1) (2 * z)) •
          Polynomial.aeval S (Polynomial.serreChebyshev ℂ (q : ℕ∞) r))
      (NormedSpace.exp (z • S)) :=
  (hasSum_ballotSeries_mul_aeval hq z S).congr_fun fun r => by
    rw [ballot_besselI_series_eq hq hz r]

end BanachExponential

end Papers.arxiv_2406_17505
