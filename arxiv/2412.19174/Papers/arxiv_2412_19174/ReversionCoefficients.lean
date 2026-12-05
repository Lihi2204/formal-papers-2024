module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.LagrangeInversion
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2412_19174.Coefficients

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Appendix A (Part 2): Reversion Coefficients `d_{n,k}(x)`, `c_n(x)`, and Table 2

Formalizes the second half of Appendix A and Table 2
of Nemes (`arXiv:2412.19174`): series `u(Y)` and `\phi(Y) = u(Y^2)`, polynomials `d_{n,k}(x)` and
`c_n(x) = d_{n,n+1}(x)`, recurrence `\eqref{drec}`, degree/monicity, Lagrange–Bürmann reversion
(`PaperLib.Combinatorics.Analytic.LagrangeInversion`), Table 2 (`0 \le n \le 5`), and
conditional positivity (`paper.tex:662`).
-/

public section

namespace Papers.arxiv_2412_19174

open scoped BigOperators PowerSeries
open Polynomial Finset

/-! ### 1. Reversion series `u(Y)` and `φ(Y) = u(Y²)` and polynomials `d_{n,k}(x)`, `c_n(x)` -/

section ReversionSeries

/-- Formal power series `u(Y) = 1 - ∑_{k=0}^∞ (-1)^k (t_k(x)/(2k+1)) Y^{k+1}` (`paper.tex:652`). -/
noncomputable def phaseUnitSeries : PowerSeries (Polynomial ℚ) :=
  PowerSeries.mk fun k ↦ match k with
    | 0 => 1
    | m + 1 => ((-1 : ℚ) ^ (m + 1) / (2 * (m : ℚ) + 1)) • (phasePoly m).map (algebraMap ℤ ℚ)

/-- Explicit unfolding lemma for `phaseUnitSeries`. -/
theorem phaseUnitSeries_def : phaseUnitSeries = PowerSeries.mk fun k ↦ match k with
    | 0 => 1
    | m + 1 => ((-1 : ℚ) ^ (m + 1) / (2 * (m : ℚ) + 1)) • (phasePoly m).map (algebraMap ℤ ℚ) := by
  with_unfolding_all rfl
@[simp, grind =] theorem coeff_zero_phaseUnitSeries : PowerSeries.coeff 0 phaseUnitSeries = 1 := by
  rw [phaseUnitSeries_def, PowerSeries.coeff_mk]
@[simp, grind =]
theorem constantCoeff_phaseUnitSeries : PowerSeries.constantCoeff phaseUnitSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_phaseUnitSeries]
@[simp, grind =]
theorem coeff_succ_phaseUnitSeries (m : ℕ) : PowerSeries.coeff (m + 1) phaseUnitSeries =
    ((-1 : ℚ) ^ (m + 1) / (2 * (m : ℚ) + 1)) • (phasePoly m).map (algebraMap ℤ ℚ) := by
  rw [phaseUnitSeries_def, PowerSeries.coeff_mk]
theorem phaseUnitSeries_eq_one_sub_X_mul :
    phaseUnitSeries = 1 - PowerSeries.X * PowerSeries.mk fun k ↦
      ((-1 : ℚ) ^ k / (2 * (k : ℚ) + 1)) • (phasePoly k).map (algebraMap ℤ ℚ) := by
  refine PowerSeries.ext fun k ↦ ?_
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m =>
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_sub,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, coeff_succ_phaseUnitSeries, ← neg_smul]
    congr 1; rw [pow_succ]; ring

/-- Formal power series `φ(Y) = u(Y²)` in `Y = z⁻¹` (`constantCoeff phiSeries = 1`). -/
noncomputable def phiSeries : PowerSeries (Polynomial ℚ) :=
  phaseUnitSeries.subst (PowerSeries.X ^ 2)

/-- Explicit unfolding lemma for `phiSeries`. -/
theorem phiSeries_def :
    phiSeries = phaseUnitSeries.subst (PowerSeries.X ^ 2) := by with_unfolding_all rfl
private theorem hasSubst_X_sq :
    PowerSeries.HasSubst (PowerSeries.X ^ 2 : PowerSeries (Polynomial ℚ)) :=
  .of_constantCoeff_zero' (by simp)
@[simp, grind =] theorem coeff_two_mul_phiSeries_pow (m k : ℕ) :
    PowerSeries.coeff (2 * k) (phiSeries ^ m) = PowerSeries.coeff k (phaseUnitSeries ^ m) := by
  rw [phiSeries_def, ← PowerSeries.coe_substAlgHom hasSubst_X_sq, ← map_pow,
    PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
  simp [Nat.mul_div_right _ (by decide : 0 < 2)]
@[simp, grind =] theorem coeff_two_mul_add_one_phiSeries_pow (m k : ℕ) :
    PowerSeries.coeff (2 * k + 1) (phiSeries ^ m) = 0 := by
  rw [phiSeries_def, ← PowerSeries.coe_substAlgHom hasSubst_X_sq, ← map_pow,
    PowerSeries.coe_substAlgHom, PowerSeries.coeff_subst_X_pow (by decide : (2 : ℕ) ≠ 0)]
  simp [show ¬(2 ∣ 2 * k + 1) by omega]
@[simp, grind =] theorem constantCoeff_phiSeries : PowerSeries.constantCoeff phiSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← pow_one phiSeries,
    show (0 : ℕ) = 2 * 0 from rfl, coeff_two_mul_phiSeries_pow, pow_one,
    coeff_zero_phaseUnitSeries]
theorem isUnit_constantCoeff_phiSeries : IsUnit (PowerSeries.constantCoeff phiSeries) := by
  rw [constantCoeff_phiSeries]; exact isUnit_one

/-- Reversion auxiliary polynomial `d_{n,k}(x) ∈ ℚ[X]`, `[Y^k] u(Y)^{2n+1} = (-1)^k d_{n,k}(x)`
(`paper.tex:652`). -/
noncomputable def dPoly (n k : ℕ) : Polynomial ℚ :=
  ((-1 : ℚ) ^ k) • PowerSeries.coeff k (phaseUnitSeries ^ (2 * n + 1))

/-- Explicit unfolding lemma for `dPoly`. -/
theorem dPoly_def (n k : ℕ) :
    dPoly n k = ((-1 : ℚ) ^ k) • PowerSeries.coeff k (phaseUnitSeries ^ (2 * n + 1)) := by
  with_unfolding_all rfl
theorem coeff_phaseUnitSeries_pow (n k : ℕ) :
    PowerSeries.coeff k (phaseUnitSeries ^ (2 * n + 1)) = ((-1 : ℚ) ^ k) • dPoly n k := by
  rw [dPoly_def, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
theorem coeff_two_mul_phiSeries_pow_odd (n k : ℕ) :
    PowerSeries.coeff (2 * k) (phiSeries ^ (2 * n + 1)) = ((-1 : ℚ) ^ k) • dPoly n k := by
  rw [coeff_two_mul_phiSeries_pow, coeff_phaseUnitSeries_pow]
@[simp, grind =] theorem dPoly_zero (n : ℕ) : dPoly n 0 = 1 := by
  rw [dPoly_def, pow_zero, one_smul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow]; simp

/-- Inverse phase asymptotic coefficient polynomial `c_n(x) = d_{n,n+1}(x)` (`paper.tex:656`). -/
noncomputable def inversePhasePoly (n : ℕ) : Polynomial ℚ := dPoly n (n + 1)
/-- Explicit unfolding lemma for `inversePhasePoly`. -/
theorem inversePhasePoly_def (n : ℕ) :
    inversePhasePoly n = dPoly n (n + 1) := by with_unfolding_all rfl
/-- The real inverse phase asymptotic coefficient `c_n(x)`. -/
noncomputable def inversePhaseCoeff (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (inversePhasePoly n)
/-- Explicit unfolding lemma for `inversePhaseCoeff`. -/
theorem inversePhaseCoeff_def (n : ℕ) (x : ℝ) :
    inversePhaseCoeff n x = Polynomial.aeval x (inversePhasePoly n) := by with_unfolding_all rfl

end ReversionSeries

/-! ### 2. Recurrence `(A.6)`, degree, and monicity of `d_{n,k}` and `c_n` -/

section RecurrenceAndDegree

private theorem coeff_X_mul_derivative {R : Type*} [CommRing R] (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (PowerSeries.X * d⁄dX f) = (m : R) * PowerSeries.coeff m f := by
  cases m with
  | zero => rw [PowerSeries.coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm, Nat.cast_succ]
private theorem natCast_mul_poly_eq_smul (m : ℕ) (p : Polynomial ℚ) :
    ((m : ℕ) : Polynomial ℚ) * p = (m : ℚ) • p := by
  rw [← Polynomial.C_eq_natCast, Polynomial.smul_eq_C_mul]

/-- Exact recurrence for `d_{n,k}(x)` for `1 ≤ k` (generalizing `\eqref{drec}`, `paper.tex:660`). -/
theorem dPoly_rec_ge_one {n k : ℕ} (hk : 1 ≤ k) :
    dPoly n k =
      ((2 * (n : ℚ) + 1) / (2 * (k : ℚ) - 1)) • (phasePoly (k - 1)).map (algebraMap ℤ ℚ) +
        (1 / (k : ℚ)) • ∑ j ∈ Finset.Icc 1 (k - 1),
          ((2 * (j : ℚ) * ((n : ℚ) + 1) - (k : ℚ)) / (2 * (j : ℚ) - 1)) •
            ((phasePoly (j - 1)).map (algebraMap ℤ ℚ) * dPoly n (k - j)) := by
  let u : PowerSeries (Polynomial ℚ) := phaseUnitSeries
  let v : PowerSeries (Polynomial ℚ) := u ^ (2 * n + 1)
  let t (j : ℕ) : Polynomial ℚ := PowerSeries.coeff j u * PowerSeries.coeff (k - j) v
  have hid : u * (PowerSeries.X * d⁄dX v) =
      ((2 * n + 1 : ℕ) : PowerSeries (Polynomial ℚ)) * (v * (PowerSeries.X * d⁄dX u)) := by
    dsimp only [v]; rw [mul_left_comm u, PowerSeries.derivative_pow, Nat.add_sub_cancel, pow_succ']
    ring
  have hc := congrArg (PowerSeries.coeff k) hid
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_natCast_mul, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  have hlhs : ∀ j ∈ Finset.range (k + 1), PowerSeries.coeff j u *
      PowerSeries.coeff (k - j) (PowerSeries.X * d⁄dX v) = ((k - j : ℕ) : ℚ) • t j :=
    fun j _ ↦ by rw [coeff_X_mul_derivative, mul_left_comm, natCast_mul_poly_eq_smul]
  have hrhs : (∑ j ∈ Finset.range (k + 1), PowerSeries.coeff j v *
        PowerSeries.coeff (k - j) (PowerSeries.X * d⁄dX u)) =
      ∑ j ∈ Finset.range (k + 1), (j : ℚ) • t j := by
    rw [← Finset.sum_range_reflect _ (k + 1)]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega,
      coeff_X_mul_derivative, mul_left_comm, mul_comm (PowerSeries.coeff (k - j) v),
      natCast_mul_poly_eq_smul]
  have hsplit (f : ℕ → Polynomial ℚ) :
      (∑ j ∈ Finset.range (k + 1), f j) = f 0 + (∑ j ∈ Finset.Icc 1 (k - 1), f j) + f k := by
    rw [Finset.sum_range_succ, Finset.sum_range_eq_add_Ico _ hk,
      show Finset.Ico 1 k = Finset.Icc 1 (k - 1) by ext j; simp only [mem_Ico, mem_Icc]; omega]
  rw [Finset.sum_congr rfl hlhs, hrhs, natCast_mul_poly_eq_smul, hsplit, hsplit] at hc
  have ht0 : t 0 = PowerSeries.coeff k v := by dsimp only [t, u]; simp
  have htk : t k = PowerSeries.coeff k u := by dsimp only [t, v, u]; simp
  simp only [Nat.sub_zero, Nat.sub_self, Nat.cast_zero, zero_smul, add_zero, zero_add,
    ht0, htk] at hc
  have hu_pos : ∀ {j : ℕ}, 1 ≤ j → PowerSeries.coeff j u =
      ((-1 : ℚ) ^ j / (2 * (j : ℚ) - 1)) • (phasePoly (j - 1)).map (algebraMap ℤ ℚ) := by
    intro j hj; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    dsimp only [u]; rw [coeff_succ_phaseUnitSeries, Nat.add_sub_cancel]; congr 2; push_cast; ring
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, smul_add, Finset.smul_sum] at hc
  simp only [smul_smul] at hc
  have hdiff : (k : ℚ) • PowerSeries.coeff k v =
      (2 * (n : ℚ) + 1) • ((k : ℚ) • PowerSeries.coeff k u) + ((-1 : ℚ) ^ k) •
        ∑ j ∈ Finset.Icc 1 (k - 1),
          ((2 * (j : ℚ) * ((n : ℚ) + 1) - (k : ℚ)) / (2 * (j : ℚ) - 1)) •
            ((phasePoly (j - 1)).map (algebraMap ℤ ℚ) * dPoly n (k - j)) := by
    have hc' : (k : ℚ) • PowerSeries.coeff k v =
        (2 * (n : ℚ) + 1) • ((k : ℚ) • PowerSeries.coeff k u) + ∑ j ∈ Finset.Icc 1 (k - 1),
          ((2 * (n : ℚ) + 1) * (j : ℚ) - ((k - j : ℕ) : ℚ)) • t j := by
      simp only [smul_smul, sub_smul, Finset.sum_sub_distrib]; rw [eq_sub_of_add_eq hc]; abel
    rw [hc', Finset.smul_sum]; refine congrArg (_ + ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
    have hj_mem := Finset.mem_Icc.mp hj
    dsimp only [t]; rw [hu_pos hj_mem.1, coeff_phaseUnitSeries_pow n (k - j),
      smul_mul_smul_comm, smul_smul, smul_smul, Nat.cast_sub (by omega)]
    congr 1; rw [div_mul_eq_mul_div, ← pow_add, Nat.add_sub_of_le (by omega)]; ring
  rw [coeff_phaseUnitSeries_pow n k, hu_pos hk] at hdiff
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk2_ne : 2 * (k : ℚ) - 1 ≠ 0 := by linarith [(show (1 : ℚ) ≤ k by exact_mod_cast hk)]
  have hneg_sq : ((-1 : ℚ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hscale := congrArg (((-1 : ℚ) ^ k / (k : ℚ)) • ·) hdiff
  simp only [smul_add, smul_smul] at hscale
  rwa [show (-1 : ℚ) ^ k / (k : ℚ) * ((k : ℚ) * (-1 : ℚ) ^ k) = 1 by field_simp; rw [hneg_sq],
    one_smul, show (-1 : ℚ) ^ k / (k : ℚ) * ((2 * (n : ℚ) + 1) * ((k : ℚ) * ((-1 : ℚ) ^ k /
      (2 * (k : ℚ) - 1)))) = (2 * (n : ℚ) + 1) / (2 * (k : ℚ) - 1) by field_simp; rw [hneg_sq],
    show (-1 : ℚ) ^ k / (k : ℚ) * (-1 : ℚ) ^ k = 1 / (k : ℚ) by field_simp; rw [hneg_sq]]
    at hscale

/-- Exact recurrence for `d_{n,k}(x)` for `k ≥ 2` (`\eqref{drec}`, `paper.tex:660`). -/
theorem dPoly_rec {n k : ℕ} (hk : 2 ≤ k) :
    dPoly n k =
      ((2 * (n : ℚ) + 1) / (2 * (k : ℚ) - 1)) • (phasePoly (k - 1)).map (algebraMap ℤ ℚ) +
        (1 / (k : ℚ)) • ∑ j ∈ Finset.Icc 1 (k - 1),
          ((2 * (j : ℚ) * ((n : ℚ) + 1) - (k : ℚ)) / (2 * (j : ℚ) - 1)) •
            ((phasePoly (j - 1)).map (algebraMap ℤ ℚ) * dPoly n (k - j)) :=
  dPoly_rec_ge_one (by omega)
@[simp, grind =] theorem dPoly_one (n : ℕ) : dPoly n 1 = (2 * (n : ℚ) + 1) • Polynomial.X := by
  rw [dPoly_rec_ge_one le_rfl, show Finset.Icc 1 (1 - 1) = ∅ by decide, Finset.sum_empty,
    smul_zero, add_zero, Nat.sub_self, phasePoly_zero, Polynomial.map_X]; congr 1; norm_num
private theorem natDegree_phasePoly_map_rat (j : ℕ) :
    ((phasePoly j).map (algebraMap ℤ ℚ)).natDegree = 2 * j + 1 := by
  rw [(monic_phasePoly j).natDegree_map, natDegree_phasePoly]
private theorem natDegree_and_leadingCoeff_dPoly (n k : ℕ) (hk : 1 ≤ k) :
    (dPoly n k).natDegree = 2 * k - 1 ∧
      (dPoly n k).leadingCoeff = (2 * (n : ℚ) + 1) / (2 * (k : ℚ) - 1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [dPoly_one, Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul (by positivity),
        Polynomial.natDegree_X, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        Polynomial.leadingCoeff_X, mul_one]; norm_num
    · rw [dPoly_rec hk2]
      set A := ((2 * (n : ℚ) + 1) / (2 * (k : ℚ) - 1)) • (phasePoly (k - 1)).map (algebraMap ℤ ℚ)
      set B := (1 / (k : ℚ)) • ∑ j ∈ Finset.Icc 1 (k - 1),
        ((2 * (j : ℚ) * ((n : ℚ) + 1) - (k : ℚ)) / (2 * (j : ℚ) - 1)) •
          ((phasePoly (j - 1)).map (algebraMap ℤ ℚ) * dPoly n (k - j))
      have hden : 0 < 2 * (k : ℚ) - 1 := by linarith [(show (2 : ℚ) ≤ k by exact_mod_cast hk2)]
      have hdegA : A.natDegree = 2 * k - 1 := by
        dsimp only [A]; rw [Polynomial.smul_eq_C_mul, Polynomial.natDegree_C_mul
          (div_ne_zero (by positivity) hden.ne'), natDegree_phasePoly_map_rat]; omega
      have hdegB : B.natDegree < A.natDegree := by
        dsimp only [B]; rw [Polynomial.smul_eq_C_mul,
          Polynomial.natDegree_C_mul (one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))), hdegA]
        refine lt_of_le_of_lt
          (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := 2 * k - 2) fun j hj ↦ ?_)
          (by omega)
        have := Finset.mem_Icc.mp hj; obtain ⟨hd, _⟩ := ih (k - j) (by omega) (by omega)
        exact (Polynomial.natDegree_smul_le _ _).trans (Polynomial.natDegree_mul_le.trans
          (by rw [natDegree_phasePoly_map_rat, hd]; omega))
      refine ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hdegB, hdegA], ?_⟩
      rw [Polynomial.leadingCoeff, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdegB,
        Polynomial.coeff_add, Polynomial.coeff_eq_zero_of_natDegree_lt hdegB, add_zero,
        ← Polynomial.leadingCoeff]; dsimp only [A]
      rw [Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (monic_phasePoly (k - 1)).map (algebraMap ℤ ℚ), mul_one]

theorem natDegree_dPoly {n k : ℕ} (hk : 1 ≤ k) : (dPoly n k).natDegree = 2 * k - 1 :=
  (natDegree_and_leadingCoeff_dPoly n k hk).1
theorem leadingCoeff_dPoly {n k : ℕ} (hk : 1 ≤ k) :
    (dPoly n k).leadingCoeff = (2 * (n : ℚ) + 1) / (2 * (k : ℚ) - 1) :=
  (natDegree_and_leadingCoeff_dPoly n k hk).2
theorem monic_inversePhasePoly (n : ℕ) : (inversePhasePoly n).Monic := by
  rw [Polynomial.Monic, inversePhasePoly_def, leadingCoeff_dPoly (Nat.succ_pos n),
    show (2 * ((n + 1 : ℕ) : ℚ) - 1) = 2 * (n : ℚ) + 1 by push_cast; ring, div_self (by positivity)]
theorem natDegree_inversePhasePoly (n : ℕ) : (inversePhasePoly n).natDegree = 2 * n + 1 := by
  rw [inversePhasePoly_def, natDegree_dPoly (Nat.succ_pos n)]; omega
@[simp, grind =] theorem inversePhasePoly_zero : inversePhasePoly 0 = Polynomial.X := by
  rw [inversePhasePoly_def, dPoly_one]; simp
@[simp, grind =] theorem inversePhaseCoeff_zero (x : ℝ) : inversePhaseCoeff 0 x = x := by
  simp [inversePhaseCoeff_def]
end RecurrenceAndDegree

/-! ### 3. Lagrange–Bürmann reversion (`paper.tex:650-658`) -/

section LagrangeBurmann

/-- The Lagrange solution series `T_φ(V)` satisfying `T_φ(V) = V φ(T_φ(V))`
(`paper.tex:650`). -/
noncomputable def phaseLagrangeSeries : PowerSeries (Polynomial ℚ) :=
  PowerSeries.lagrangeSeries phiSeries isUnit_constantCoeff_phiSeries
/-- Explicit unfolding lemma for `phaseLagrangeSeries`. -/
theorem phaseLagrangeSeries_def : phaseLagrangeSeries =
    PowerSeries.lagrangeSeries phiSeries isUnit_constantCoeff_phiSeries := by with_unfolding_all rfl
theorem constantCoeff_subst_phiSeries :
    PowerSeries.constantCoeff (phiSeries.subst phaseLagrangeSeries) = 1 :=
  (PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (PowerSeries.constantCoeff_lagrangeSeries phiSeries isUnit_constantCoeff_phiSeries)
    phiSeries).trans (by simp)
theorem isUnit_subst_phiSeries : IsUnit (phiSeries.subst phaseLagrangeSeries) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_subst_phiSeries]; exact isUnit_one)

/-- The multiplicative inverse `φ(T_φ(V))⁻¹ = V / T_φ(V)` representing `w⁻¹ X(1 - x, w)` in
`V = w⁻¹`. -/
noncomputable def invPhiSubstSeries : PowerSeries (Polynomial ℚ) := ↑(isUnit_subst_phiSeries.unit⁻¹)
/-- Explicit unfolding lemma for `invPhiSubstSeries`. -/
theorem invPhiSubstSeries_def :
    invPhiSubstSeries = ↑(isUnit_subst_phiSeries.unit⁻¹) := by with_unfolding_all rfl
theorem invPhiSubstSeries_mul_subst :
    invPhiSubstSeries * phiSeries.subst phaseLagrangeSeries = 1 := by
  rw [invPhiSubstSeries_def]; exact isUnit_subst_phiSeries.unit.inv_mul
theorem phaseLagrangeSeries_mul_invPhiSubstSeries :
    phaseLagrangeSeries * invPhiSubstSeries = PowerSeries.X := by
  rw [phaseLagrangeSeries_def,
    PowerSeries.lagrangeSeries_eq_X_mul_subst phiSeries isUnit_constantCoeff_phiSeries,
    ← phaseLagrangeSeries_def, mul_assoc, mul_comm _ invPhiSubstSeries,
    invPhiSubstSeries_mul_subst, mul_one]
@[simp, grind =]
theorem constantCoeff_invPhiSubstSeries : PowerSeries.constantCoeff invPhiSubstSeries = 1 := by
  have hc := congrArg PowerSeries.constantCoeff invPhiSubstSeries_mul_subst
  rwa [map_mul, constantCoeff_subst_phiSeries, mul_one, map_one] at hc

private noncomputable def invPhiSeries : PowerSeries (Polynomial ℚ) :=
  ↑((PowerSeries.isUnit_iff_constantCoeff.mpr isUnit_constantCoeff_phiSeries).unit⁻¹)
private theorem invPhiSeries_mul : invPhiSeries * phiSeries = 1 :=
  (PowerSeries.isUnit_iff_constantCoeff.mpr isUnit_constantCoeff_phiSeries).unit.inv_mul
private theorem deriv_invPhiSeries_mul :
    d⁄dX invPhiSeries * phiSeries = -(invPhiSeries * d⁄dX phiSeries) := by
  have h0 := congrArg (PowerSeries.derivative (R := Polynomial ℚ)) invPhiSeries_mul
  simp only [Derivation.leibniz, smul_eq_mul, PowerSeries.derivative_one] at h0
  rw [mul_comm phiSeries, add_comm] at h0; exact eq_neg_of_add_eq_zero_left h0
private theorem invPhiSubstSeries_eq_inv_phi_subst :
    invPhiSubstSeries = invPhiSeries.subst phaseLagrangeSeries :=
  isUnit_subst_phiSeries.mul_right_cancel <| invPhiSubstSeries_mul_subst.trans <| by
    symm; rw [phaseLagrangeSeries_def, ← PowerSeries.coe_substAlgHom
      (PowerSeries.hasSubst_lagrangeSeries phiSeries isUnit_constantCoeff_phiSeries),
      ← map_mul, invPhiSeries_mul, map_one]
private theorem coeff_succ_invPhiSubstSeries_of_pos {m : ℕ} (hm : 1 ≤ m) :
    PowerSeries.coeff (m + 1) invPhiSubstSeries =
      (-1 / (m : ℚ)) • PowerSeries.coeff (m + 1) (phiSeries ^ m) := by
  have hm_deriv : ((m : ℕ) : PowerSeries (Polynomial ℚ)) *
      (d⁄dX invPhiSeries * phiSeries ^ (m + 1)) = -d⁄dX (phiSeries ^ m) := by
    have h1 : phiSeries ^ m = phiSeries ^ (m - 1) * phiSeries := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [PowerSeries.derivative_pow, pow_succ, h1]
    linear_combination ((m : PowerSeries (Polynomial ℚ)) * phiSeries ^ (m - 1) * phiSeries) *
      deriv_invPhiSeries_mul - ((m : PowerSeries (Polynomial ℚ)) * phiSeries ^ (m - 1) *
        d⁄dX phiSeries) * invPhiSeries_mul
  have hcm := congrArg (PowerSeries.coeff m) hm_deriv
  rw [PowerSeries.coeff_natCast_mul, map_neg, PowerSeries.coeff_derivative,
    mul_comm (PowerSeries.coeff (m + 1) _), natCast_mul_poly_eq_smul, ← Nat.cast_succ,
    natCast_mul_poly_eq_smul, ← neg_smul] at hcm
  push_cast at hcm
  have hlag := PowerSeries.coeff_succ_subst_lagrangeSeries phiSeries invPhiSeries
    isUnit_constantCoeff_phiSeries m
  rw [← phaseLagrangeSeries_def, ← invPhiSubstSeries_eq_inv_phi_subst, Polynomial.algebraMap_eq,
    ← Polynomial.smul_eq_C_mul] at hlag
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hlag, show (1 / ((m : ℚ) + 1)) •
        PowerSeries.coeff m (d⁄dX invPhiSeries * phiSeries ^ (m + 1)) =
      (1 / ((m : ℚ) * ((m : ℚ) + 1))) •
        ((m : ℚ) • PowerSeries.coeff m (d⁄dX invPhiSeries * phiSeries ^ (m + 1))) by
      rw [smul_smul]; congr 1; field_simp, hcm, smul_smul]
  congr 1; field_simp

/-- All odd-degree coefficients `[V^{2n+1}] φ(T_φ(V))⁻¹` vanish. -/
theorem coeff_odd_invPhiSubstSeries (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) invPhiSubstSeries = 0 := by
  cases n with
  | zero =>
    rw [invPhiSubstSeries_eq_inv_phi_subst, phaseLagrangeSeries_def,
      PowerSeries.coeff_succ_subst_lagrangeSeries _ _ isUnit_constantCoeff_phiSeries 0,
      Nat.zero_add, pow_one, deriv_invPhiSeries_mul, map_neg,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (invPhiSeries * d⁄dX phiSeries), map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (d⁄dX phiSeries),
      PowerSeries.coeff_derivative, show 0 + 1 = 2 * 0 + 1 from rfl, ← pow_one phiSeries,
      coeff_two_mul_add_one_phiSeries_pow]; simp
  | succ k =>
    rw [coeff_succ_invPhiSubstSeries_of_pos (by omega), coeff_two_mul_add_one_phiSeries_pow,
      smul_zero]

/-- **Lagrange–Bürmann reversion formula for `c_n(x)`** (`paper.tex:650-658`):
`[V^{2n+2}] φ(T_φ(V))⁻¹ = (-1)^n / (2n + 1) • c_n(x)`. -/
theorem coeff_even_succ_invPhiSubstSeries (n : ℕ) :
    PowerSeries.coeff (2 * n + 2) invPhiSubstSeries =
      ((-1 : ℚ) ^ n / (2 * (n : ℚ) + 1)) • inversePhasePoly n := by
  rw [show 2 * n + 2 = (2 * n + 1) + 1 from rfl, coeff_succ_invPhiSubstSeries_of_pos (by omega),
    show 2 * n + 1 + 1 = 2 * (n + 1) by omega, coeff_two_mul_phiSeries_pow_odd,
    ← inversePhasePoly_def, smul_smul]; congr 1; rw [pow_succ]; push_cast; ring
theorem coeff_even_phaseLagrangeSeries (n : ℕ) :
    PowerSeries.coeff (2 * n) phaseLagrangeSeries = 0 := by
  cases n with
  | zero => simp [phaseLagrangeSeries_def, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k => rw [phaseLagrangeSeries_def, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      PowerSeries.coeff_succ_lagrangeSeries, show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      coeff_two_mul_add_one_phiSeries_pow, mul_zero]
theorem coeff_odd_phaseLagrangeSeries (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) phaseLagrangeSeries =
      ((-1 : ℚ) ^ n / (2 * (n : ℚ) + 1)) • dPoly n n := by
  rw [phaseLagrangeSeries_def, PowerSeries.coeff_succ_lagrangeSeries,
    coeff_two_mul_phiSeries_pow_odd, Polynomial.algebraMap_eq, ← Polynomial.smul_eq_C_mul,
    smul_smul]; congr 1; push_cast; ring

/-- Laurent series reversion `T_φ(w⁻¹)⁻¹ = w + ∑_{n=0}^∞ (-1)^n (c_n(x)/(2n+1)) w^{-(2n+1)}`
over `K = FractionRing (Polynomial ℚ)`. -/
theorem inv_phaseLagrangeSeries_laurent :
    let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
    (((phaseLagrangeSeries.map ι : PowerSeries (FractionRing (Polynomial ℚ))) :
        LaurentSeries (FractionRing (Polynomial ℚ)))⁻¹) =
      HahnSeries.single (-1) 1 *
        ((invPhiSubstSeries.map ι : PowerSeries (FractionRing (Polynomial ℚ))) :
          LaurentSeries (FractionRing (Polynomial ℚ))) := by
  intro ι; refine inv_eq_of_mul_eq_one_right ?_
  rw [mul_left_comm, ← PowerSeries.coe_mul, ← map_mul, phaseLagrangeSeries_mul_invPhiSubstSeries,
    PowerSeries.map_X, PowerSeries.coe_X, HahnSeries.single_mul_single, neg_add_cancel, mul_one]
  rfl

private theorem coeff_inv_phaseLagrangeSeries_laurent (m : ℕ) :
    let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
    (((phaseLagrangeSeries.map ι : PowerSeries (FractionRing (Polynomial ℚ))) :
        LaurentSeries (FractionRing (Polynomial ℚ)))⁻¹).coeff ((m : ℤ) - 1) =
      ι (PowerSeries.coeff m invPhiSubstSeries) := by
  intro ι; rw [inv_phaseLagrangeSeries_laurent, HahnSeries.coeff_single_mul, one_mul,
    show ((m : ℤ) - 1) - -1 = (m : ℤ) by omega, PowerSeries.coeff_coe, Int.natAbs_natCast,
    ite_eq_right_iff.mpr (by omega), PowerSeries.coeff_map]
theorem coeff_odd_inv_phaseLagrangeSeries_laurent (n : ℕ) :
    let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
    (((phaseLagrangeSeries.map ι : PowerSeries (FractionRing (Polynomial ℚ))) :
        LaurentSeries (FractionRing (Polynomial ℚ)))⁻¹).coeff (2 * (n : ℤ) + 1) =
      ι (((-1 : ℚ) ^ n / (2 * (n : ℚ) + 1)) • inversePhasePoly n) := by
  intro ι; rw [show 2 * (n : ℤ) + 1 = ((2 * n + 2 : ℕ) : ℤ) - 1 by omega,
    coeff_inv_phaseLagrangeSeries_laurent, coeff_even_succ_invPhiSubstSeries]
theorem coeff_even_inv_phaseLagrangeSeries_laurent (n : ℕ) :
    let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
    (((phaseLagrangeSeries.map ι : PowerSeries (FractionRing (Polynomial ℚ))) :
        LaurentSeries (FractionRing (Polynomial ℚ)))⁻¹).coeff (2 * (n : ℤ)) = 0 := by
  intro ι; rw [show 2 * (n : ℤ) = ((2 * n + 1 : ℕ) : ℤ) - 1 by omega,
    coeff_inv_phaseLagrangeSeries_laurent, coeff_odd_invPhiSubstSeries, map_zero]
theorem coeff_neg_one_inv_phaseLagrangeSeries_laurent :
    let ι := algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))
    (((phaseLagrangeSeries.map ι : PowerSeries (FractionRing (Polynomial ℚ))) :
        LaurentSeries (FractionRing (Polynomial ℚ)))⁻¹).coeff (-1) = 1 := by
  intro ι; rw [show (-1 : ℤ) = ((0 : ℕ) : ℤ) - 1 by rfl, coeff_inv_phaseLagrangeSeries_laurent,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_invPhiSubstSeries, map_one]
end LagrangeBurmann

/-! ### 4. Conditional positivity theorem (`paper.tex:662`) -/

section ConditionalPositivity

@[simp] theorem coeff_zero_dPoly {n k : ℕ} (hk : 1 ≤ k) : (dPoly n k).coeff 0 = 0 := by
  rw [dPoly_rec_ge_one hk, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
    Polynomial.coeff_map, coeff_zero_phasePoly, map_zero, smul_zero, zero_add,
    AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_zero, smul_zero]
  intro j _; rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.mul_coeff_zero, Polynomial.coeff_map,
    coeff_zero_phasePoly, map_zero, zero_mul, smul_zero]
@[simp] theorem coeff_zero_inversePhasePoly (n : ℕ) : (inversePhasePoly n).coeff 0 = 0 :=
  coeff_zero_dPoly (Nat.succ_pos n)
private theorem coeff_mul_nonneg_of_coeff_nonneg {p q : Polynomial ℚ}
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (i : ℕ) : 0 ≤ (p * q).coeff i := by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun ab _ ↦ mul_nonneg (hp ab.1) (hq ab.2)
private theorem dPoly_rec_sum_nonneg {n k : ℕ} (hk2 : k ≤ n + 1)
    (h : ∀ j ≤ n, ∀ i, 0 ≤ (phasePoly j).coeff i)
    (hd : ∀ m, 1 ≤ m → m < k → ∀ i, 0 ≤ (dPoly n m).coeff i) (i : ℕ) :
    0 ≤ ∑ j ∈ Finset.Icc 1 (k - 1),
      (((2 * (j : ℚ) * ((n : ℚ) + 1) - (k : ℚ)) / (2 * (j : ℚ) - 1)) •
        ((phasePoly (j - 1)).map (algebraMap ℤ ℚ) * dPoly n (k - j))).coeff i := by
  refine Finset.sum_nonneg fun j hj ↦ ?_
  obtain ⟨hj1, hjk⟩ := Finset.mem_Icc.mp hj; rw [AddMonoidAlgebra.coeff_smul_apply]
  have : (1 : ℚ) ≤ j := by exact_mod_cast hj1
  have : (k : ℚ) ≤ (n : ℚ) + 1 := by exact_mod_cast hk2
  exact mul_nonneg (div_nonneg (by nlinarith) (by linarith)) (coeff_mul_nonneg_of_coeff_nonneg
    (fun r ↦ by rw [Polynomial.coeff_map]; exact Int.cast_nonneg (h (j - 1) (by omega) r))
    (fun r ↦ hd (k - j) (by omega) (by omega) r) i)

/-- Conditional coefficient nonnegativity (`paper.tex:662`): if `t_j(x)` has nonnegative
coefficients for all `j ≤ n`, then `d_{n,k}(x)` has nonnegative coefficients for all
`1 ≤ k ≤ n + 1`. -/
theorem dPoly_coeff_nonneg_of_phasePoly {n : ℕ}
    (h : ∀ j ≤ n, ∀ i, 0 ≤ (phasePoly j).coeff i) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1)
    (i : ℕ) : 0 ≤ (dPoly n k).coeff i := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk_lt
    · rw [dPoly_one, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X]
      split_ifs <;> positivity
    · rw [dPoly_rec hk_lt, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
        Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff]
      have hdenk : 0 < 2 * (k : ℚ) - 1 := by linarith [(show (2 : ℚ) ≤ k by exact_mod_cast hk_lt)]
      exact add_nonneg (mul_nonneg (div_nonneg (by positivity) hdenk.le)
          (Int.cast_nonneg (h (k - 1) (by omega) i)))
        (mul_nonneg (by positivity)
          (dPoly_rec_sum_nonneg hk2 h (fun m hm1 hmk ↦ ih m hmk hm1 (by omega)) i))

/-- Conditional coefficient nonnegativity for `c_n(x)` (`paper.tex:662`). -/
theorem inversePhasePoly_coeff_nonneg_of_phasePoly {n : ℕ}
    (h : ∀ j ≤ n, ∀ i, 0 ≤ (phasePoly j).coeff i) (i : ℕ) : 0 ≤ (inversePhasePoly n).coeff i :=
  dPoly_coeff_nonneg_of_phasePoly h (Nat.succ_pos n) le_rfl i

/-- Conditional strict coefficient positivity for `d_{n,k}(x)` (`1 ≤ k ≤ n + 1`,
`1 ≤ i ≤ 2k - 1`). -/
theorem dPoly_coeff_pos_of_phasePoly {n : ℕ}
    (hnn : ∀ j ≤ n, ∀ i, 0 ≤ (phasePoly j).coeff i)
    (hpos : ∀ j ≤ n, ∀ i, 1 ≤ i → i ≤ 2 * j + 1 → 0 < (phasePoly j).coeff i)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n + 1) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * k - 1) :
    0 < (dPoly n k).coeff i := by
  rcases eq_or_lt_of_le hk1 with rfl | hk_lt
  · obtain rfl : i = 1 := by omega
    rw [dPoly_one, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_one, smul_eq_mul, mul_one]
    positivity
  · rw [dPoly_rec hk_lt, Polynomial.coeff_add, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff]
    have hdenk : 0 < 2 * (k : ℚ) - 1 := by linarith [(show (2 : ℚ) ≤ k by exact_mod_cast hk_lt)]
    exact add_pos_of_pos_of_nonneg (mul_pos (div_pos (by positivity) hdenk)
        (Int.cast_pos.mpr (hpos (k - 1) (by omega) i hi1 (by omega))))
      (mul_nonneg (by positivity) (dPoly_rec_sum_nonneg hk2 hnn
        (fun m hm1 hmk ↦ dPoly_coeff_nonneg_of_phasePoly hnn hm1 (by omega)) i))

/-- Conditional strict coefficient positivity for `c_n(x)` (`1 ≤ i ≤ 2n + 1`, `paper.tex:662`). -/
theorem inversePhasePoly_coeff_pos_of_phasePoly {n : ℕ}
    (hnn : ∀ j ≤ n, ∀ i, 0 ≤ (phasePoly j).coeff i)
    (hpos : ∀ j ≤ n, ∀ i, 1 ≤ i → i ≤ 2 * j + 1 → 0 < (phasePoly j).coeff i)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * n + 1) : 0 < (inversePhasePoly n).coeff i :=
  dPoly_coeff_pos_of_phasePoly hnn hpos (Nat.succ_pos n) le_rfl hi1 (by omega)

/-- Any conditional nonnegativity of `t_j` (`j ≤ n`) implies `c_n(x) > 0` for `x > 0`. -/
theorem inversePhaseCoeff_pos_of_phasePoly {n : ℕ}
    (h : ∀ j ≤ n, ∀ i, 0 ≤ (phasePoly j).coeff i) {x : ℝ} (hx : 0 < x) :
    0 < inversePhaseCoeff n x := by
  rw [inversePhaseCoeff_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
  refine lt_of_lt_of_le
    (by rw [(monic_inversePhasePoly n).coeff_natDegree, map_one, one_mul]; exact pow_pos hx _)
    (Finset.single_le_sum (f := fun i ↦ algebraMap ℚ ℝ ((inversePhasePoly n).coeff i) * x ^ i)
      (fun i _ ↦ ?_) (Finset.mem_range.mpr (Nat.lt_succ_self _)))
  have hi : (0 : ℝ) ≤ ((inversePhasePoly n).coeff i : ℝ) :=
    Rat.cast_nonneg.mpr (inversePhasePoly_coeff_nonneg_of_phasePoly h i)
  exact mul_nonneg (by simpa using hi) (pow_nonneg hx.le i)
end ConditionalPositivity

/-! ### 5. Explicit formulas from Table 2 (`paper.tex:668-686`) and positivity for `n ≤ 5` -/

section Table2

private theorem algebraMap_poly_C_rat (q : ℚ) :
    algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (Polynomial.C q) = q := by
  simpa only [RingHom.comp_apply, Rat.cast_id] using
    map_ratCast ((algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ))).comp Polynomial.C) q
private theorem eq_of_map_frac {p q : Polynomial ℚ}
    (h : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) p =
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) q) : p = q :=
  IsFractionRing.injective _ _ h
private theorem sum_Icc_one_two (f : ℕ → Polynomial ℚ) : ∑ j ∈ Finset.Icc 1 2, f j = f 1 + f 2 :=
  by rw [Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton]
private theorem sum_Icc_one_three (f : ℕ → Polynomial ℚ) :
    ∑ j ∈ Finset.Icc 1 3, f j = f 1 + f 2 + f 3 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_one_two]
private theorem sum_Icc_one_four (f : ℕ → Polynomial ℚ) :
    ∑ j ∈ Finset.Icc 1 4, f j = f 1 + f 2 + f 3 + f 4 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_one_three]
private theorem sum_Icc_one_five (f : ℕ → Polynomial ℚ) :
    ∑ j ∈ Finset.Icc 1 5, f j = f 1 + f 2 + f 3 + f 4 + f 5 := by
  rw [Finset.sum_Icc_succ_top (by decide), sum_Icc_one_four]
private theorem map_phasePoly_zero : (phasePoly 0).map (algebraMap ℤ ℚ) = Polynomial.X := by simp
private theorem map_phasePoly_one : (phasePoly 1).map (algebraMap ℤ ℚ) =
    Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + 6 * Polynomial.X := by rw [phasePoly_one]; simp
private theorem map_phasePoly_two : (phasePoly 2).map (algebraMap ℤ ℚ) =
    Polynomial.X ^ 5 + 20 * Polynomial.X ^ 4 + 110 * Polynomial.X ^ 3 + 210 * Polynomial.X ^ 2 +
      120 * Polynomial.X := by rw [phasePoly_two]; simp
private theorem map_phasePoly_three : (phasePoly 3).map (algebraMap ℤ ℚ) =
    Polynomial.X ^ 7 + 42 * Polynomial.X ^ 6 + 560 * Polynomial.X ^ 5 +
      3248 * Polynomial.X ^ 4 + 8946 * Polynomial.X ^ 3 + 11256 * Polynomial.X ^ 2 +
      5040 * Polynomial.X := by rw [phasePoly_three]; simp
private theorem map_phasePoly_four : (phasePoly 4).map (algebraMap ℤ ℚ) =
    Polynomial.X ^ 9 + 72 * Polynomial.X ^ 8 + 1764 * Polynomial.X ^ 7 +
      20580 * Polynomial.X ^ 6 + 129834 * Polynomial.X ^ 5 + 463050 * Polynomial.X ^ 4 +
      920184 * Polynomial.X ^ 3 + 930960 * Polynomial.X ^ 2 + 362880 * Polynomial.X := by
  rw [phasePoly_four]; simp
private theorem map_phasePoly_five : (phasePoly 5).map (algebraMap ℤ ℚ) =
    Polynomial.X ^ 11 + 110 * Polynomial.X ^ 10 + 4290 * Polynomial.X ^ 9 +
      83688 * Polynomial.X ^ 8 + 939774 * Polynomial.X ^ 7 + 6494092 * Polynomial.X ^ 6 +
      28332282 * Polynomial.X ^ 5 + 77504328 * Polynomial.X ^ 4 + 127178832 * Polynomial.X ^ 3 +
      112289760 * Polynomial.X ^ 2 + 39916800 * Polynomial.X := by rw [phasePoly_five]; simp
private theorem dPoly_two (n : ℕ) :
    dPoly n 2 = ((2 * (n : ℚ) + 1) / 3) • Polynomial.X ^ 3 +
      ((2 * (n : ℚ) + 1) * ((n : ℚ) + 2)) • Polynomial.X ^ 2 +
      (2 * (2 * (n : ℚ) + 1)) • Polynomial.X := by
  rw [dPoly_rec (by decide), Finset.Icc_self, Finset.sum_singleton]; norm_num only
  rw [map_phasePoly_one, map_phasePoly_zero, dPoly_one]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num; ring
private theorem dPoly_three (n : ℕ) :
    dPoly n 3 = ((2 * (n : ℚ) + 1) / 5) • Polynomial.X ^ 5 +
      ((2 * (n : ℚ) + 1) * (2 * (n : ℚ) + 12) / 3) • Polynomial.X ^ 4 +
      ((2 * (n : ℚ) + 1) * (2 * (n : ℚ) ^ 2 + 11 * (n : ℚ) + 66) / 3) • Polynomial.X ^ 3 +
      ((2 * (n : ℚ) + 1) * (4 * (n : ℚ) + 42)) • Polynomial.X ^ 2 +
      (24 * (2 * (n : ℚ) + 1)) • Polynomial.X := by
  rw [dPoly_rec (by decide), sum_Icc_one_two]; norm_num only
  rw [map_phasePoly_two, map_phasePoly_one, map_phasePoly_zero, dPoly_one, dPoly_two]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num; ring
private theorem dPoly_4_4 :
    dPoly 4 4 = (9 / 7 : ℚ) • Polynomial.X ^ 7 + (362 / 5 : ℚ) • Polynomial.X ^ 6 +
      1140 * Polynomial.X ^ 5 + 6582 * Polynomial.X ^ 4 + 15318 * Polynomial.X ^ 3 +
      16344 * Polynomial.X ^ 2 + 6480 * Polynomial.X := by
  rw [dPoly_rec (by decide), sum_Icc_one_three]; norm_num only
  rw [map_phasePoly_three, map_phasePoly_two, map_phasePoly_one, map_phasePoly_zero,
    dPoly_one, dPoly_two, dPoly_three]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num; ring
private theorem dPoly_5_4 :
    dPoly 5 4 = (11 / 7 : ℚ) • Polynomial.X ^ 7 + (847 / 9 : ℚ) • Polynomial.X ^ 6 +
      (4675 / 3 : ℚ) • Polynomial.X ^ 5 + (27412 / 3 : ℚ) • Polynomial.X ^ 4 +
      20108 * Polynomial.X ^ 3 + 20548 * Polynomial.X ^ 2 + 7920 * Polynomial.X := by
  rw [dPoly_rec (by decide), sum_Icc_one_three]; norm_num only
  rw [map_phasePoly_three, map_phasePoly_two, map_phasePoly_one, map_phasePoly_zero,
    dPoly_one, dPoly_two, dPoly_three]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num; ring
private theorem dPoly_5_5 :
    dPoly 5 5 = (11 / 9 : ℚ) • Polynomial.X ^ 9 + (2332 / 21 : ℚ) • Polynomial.X ^ 8 +
      (9482 / 3 : ℚ) • Polynomial.X ^ 7 + 38764 * Polynomial.X ^ 6 + 233618 * Polynomial.X ^ 5 +
      748880 * Polynomial.X ^ 4 + (3989788 / 3 : ℚ) • Polynomial.X ^ 3 +
      1222320 * Polynomial.X ^ 2 + 443520 * Polynomial.X := by
  rw [dPoly_rec (by decide), sum_Icc_one_four]; norm_num only
  rw [map_phasePoly_four, map_phasePoly_three, map_phasePoly_two, map_phasePoly_one,
    map_phasePoly_zero, dPoly_one, dPoly_two, dPoly_three, dPoly_5_4]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num; ring
/-- Explicit formula for `c_1(x)` (`Table 2`, `paper.tex:674`). -/
theorem inversePhasePoly_one :
    inversePhasePoly 1 = Polynomial.X ^ 3 + 9 * Polynomial.X ^ 2 + 6 * Polynomial.X := by
  rw [inversePhasePoly_def, dPoly_two]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num
/-- Explicit formula for `c_2(x)` (`Table 2`, `paper.tex:675`). -/
theorem inversePhasePoly_two :
    inversePhasePoly 2 = Polynomial.X ^ 5 + (80 / 3 : ℚ) • Polynomial.X ^ 4 +
      160 * Polynomial.X ^ 3 + 250 * Polynomial.X ^ 2 + 120 * Polynomial.X := by
  rw [inversePhasePoly_def, dPoly_three]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num
/-- Explicit formula for `c_3(x)` (`Table 2`, `paper.tex:676`). -/
theorem inversePhasePoly_three :
    inversePhasePoly 3 = Polynomial.X ^ 7 + (791 / 15 : ℚ) • Polynomial.X ^ 6 +
      791 * Polynomial.X ^ 5 + 4529 * Polynomial.X ^ 4 + 11088 * Polynomial.X ^ 3 +
      12348 * Polynomial.X ^ 2 + 5040 * Polynomial.X := by
  rw [inversePhasePoly_def, dPoly_rec (by decide), sum_Icc_one_three]; norm_num only
  rw [map_phasePoly_three, map_phasePoly_two, map_phasePoly_one, map_phasePoly_zero,
    dPoly_one, dPoly_two, dPoly_three]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num; ring
/-- Explicit formula for `c_4(x)` (`Table 2`, `paper.tex:677-679`). -/
theorem inversePhasePoly_four :
    inversePhasePoly 4 = Polynomial.X ^ 9 + (3048 / 35 : ℚ) • Polynomial.X ^ 8 +
      (11996 / 5 : ℚ) • Polynomial.X ^ 7 + (144924 / 5 : ℚ) • Polynomial.X ^ 6 +
      176016 * Polynomial.X ^ 5 + 578466 * Polynomial.X ^ 4 + 1052520 * Polynomial.X ^ 3 +
      986256 * Polynomial.X ^ 2 + 362880 * Polynomial.X := by
  rw [inversePhasePoly_def, dPoly_rec (by decide), sum_Icc_one_four]; norm_num only
  rw [map_phasePoly_four, map_phasePoly_three, map_phasePoly_two, map_phasePoly_one,
    map_phasePoly_zero, dPoly_one, dPoly_two, dPoly_three, dPoly_4_4]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num; ring
/-- Explicit formula for `c_5(x)` (`Table 2`, `paper.tex:680-681`). -/
theorem inversePhasePoly_five :
    inversePhasePoly 5 = Polynomial.X ^ 11 + (40843 / 315 : ℚ) • Polynomial.X ^ 10 +
      (356092 / 63 : ℚ) • Polynomial.X ^ 9 + (2439712 / 21 : ℚ) • Polynomial.X ^ 8 +
      (3907442 / 3 : ℚ) • Polynomial.X ^ 7 + 8635462 * Polynomial.X ^ 6 +
      35393952 * Polynomial.X ^ 5 + (271612924 / 3 : ℚ) • Polynomial.X ^ 4 +
      139585512 * Polynomial.X ^ 3 + 116915040 * Polynomial.X ^ 2 + 39916800 * Polynomial.X := by
  rw [inversePhasePoly_def, dPoly_rec (by decide), sum_Icc_one_five]; norm_num only
  rw [map_phasePoly_five, map_phasePoly_four, map_phasePoly_three, map_phasePoly_two,
    map_phasePoly_one, map_phasePoly_zero, dPoly_one, dPoly_two, dPoly_three, dPoly_5_4,
    dPoly_5_5]
  apply eq_of_map_frac; simp only [Polynomial.smul_eq_C_mul, map_add, map_mul, map_pow, map_ofNat,
    algebraMap_poly_C_rat]; norm_num; ring
/-- All coefficients of `c_n(x)` are nonnegative for `0 ≤ n ≤ 5`. -/
theorem inversePhasePoly_coeff_nonneg_le_five {n : ℕ} (hn : n ≤ 5) (i : ℕ) :
    0 ≤ (inversePhasePoly n).coeff i :=
  inversePhasePoly_coeff_nonneg_of_phasePoly
    (fun _ hj ↦ phasePoly_coeff_nonneg_le_five (hj.trans hn)) i
/-- Every coefficient of `x^i` (`1 ≤ i ≤ 2n + 1`) in `c_n(x)` is strictly positive for
`0 ≤ n ≤ 5`. -/
theorem inversePhasePoly_coeff_pos_le_five {n : ℕ} (hn : n ≤ 5) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2 * n + 1) : 0 < (inversePhasePoly n).coeff i :=
  inversePhasePoly_coeff_pos_of_phasePoly (fun _ hj ↦ phasePoly_coeff_nonneg_le_five (hj.trans hn))
    (fun _ hj _ ↦ phasePoly_coeff_pos_le_five (hj.trans hn)) hi1 hi2
/-- For `0 ≤ n ≤ 5` and `x > 0`, `c_n(x) > 0`. -/
theorem inversePhaseCoeff_pos_le_five {n : ℕ} (hn : n ≤ 5) {x : ℝ} (hx : 0 < x) :
    0 < inversePhaseCoeff n x :=
  inversePhaseCoeff_pos_of_phasePoly (fun _ hj ↦ phasePoly_coeff_nonneg_le_five (hj.trans hn)) hx

end Table2

end Papers.arxiv_2412_19174
