module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boulos El Hilany, Sébastien Tavenas,
   "Improved fewnomial upper bounds from Wronskians and dessins d'enfant", arXiv:2409.01651,
   https://arxiv.org/abs/2409.01651v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Analytic.Order

/-!
# Analytic-to-Rational Perturbation on $]0, 1[$

Formalizes the parameter space $M_{r, s}$, Rolle finiteness, and the analytic-to-rational
perturbation on $I = ]0, 1[$ from `arXiv:2409.01651v1` under standard Lean axioms:

1. **Parameter space $M_{r, s}$, odd-parity rationals, and Rolle finiteness**: `polyFromCoeffs`,
   `ParamSpace`, `ratToRealParam`, `phiParam`, `twoTermFun`, `IsOddFraction`,
   `isOddFraction_iff_odd_num_odd_den`, `exists_isOddFraction_abs_sub_lt`,
   `analyticOnNhd_twoTermFun`, `finite_twoTermFun_zero_set`, `ncard_twoTermFun_zero_set_le`,
   `div_sub_one_eq_zero_iff_twoTermFun`, `phiOne_subset_twoTermFun_zero_set`,
   `phiOne_eq_twoTermFun_zero_set_of_no_common_root`.
2. **Rational perturbation to odd-parity exponents** (Prop. `\label{prp:analytic_to_rational}`,
   `trinomial_t-nomial.tex` lines 427–462): `IsRationalPerturbation`, `analytic_to_rational`,
   `analytic_to_rational_of_phiParam_ne_one`, `analytic_to_rational_of_isCoprime`.
-/

public section

open Filter Set Topology
open scoped Polynomial

namespace Papers.arxiv_2409_01651

/-! ### Part 1A: Coefficient-tuple polynomials, parameter space, and odd-parity fractions -/

/-- Real polynomial $a_0 + a_1 X + \cdots + a_d X^d \in \mathbb{R}[X]$ attached to a coefficient
tuple $c : \mathrm{Fin}(d + 1) \to \mathbb{R}$. -/
noncomputable def polyFromCoeffs {d : ℕ} (c : Fin (d + 1) → ℝ) : Polynomial ℝ :=
  ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

lemma polyFromCoeffs_def {d : ℕ} (c : Fin (d + 1) → ℝ) :
    polyFromCoeffs c = ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ) := (rfl)

@[simp, grind =] lemma eval_polyFromCoeffs {d : ℕ} (c : Fin (d + 1) → ℝ) (x : ℝ) :
    (polyFromCoeffs c).eval x = ∑ i : Fin (d + 1), c i * x ^ (i : ℕ) := by
  rw [polyFromCoeffs_def, ← Polynomial.coe_evalRingHom, map_sum]; simp

@[simp] lemma coeff_polyFromCoeffs_of_lt {d : ℕ} (c : Fin (d + 1) → ℝ) {k : ℕ} (hk : k < d + 1) :
    (polyFromCoeffs c).coeff k = c ⟨k, hk⟩ := by
  rw [polyFromCoeffs_def, ← Polynomial.lcoeff_apply (R := ℝ), map_sum,
    Finset.sum_eq_single ⟨k, hk⟩]
  · simp [Polynomial.coeff_X_pow]
  · exact fun b _ hb ↦ by
      simp [Polynomial.coeff_X_pow, show k ≠ (b : ℕ) from fun h ↦ hb (Fin.ext h.symm)]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

@[simp] lemma coeff_polyFromCoeffs_fin {d : ℕ} (c : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (polyFromCoeffs c).coeff (i : ℕ) = c i := coeff_polyFromCoeffs_of_lt c i.2

lemma coeff_polyFromCoeffs_of_gt {d : ℕ} (c : Fin (d + 1) → ℝ) {k : ℕ} (hk : d < k) :
    (polyFromCoeffs c).coeff k = 0 := by
  rw [polyFromCoeffs_def, ← Polynomial.lcoeff_apply (R := ℝ), map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by simp [Polynomial.coeff_X_pow, show k ≠ (i : ℕ) by omega]

/-- The degree of `polyFromCoeffs c` is at most $d$. -/
theorem natDegree_polyFromCoeffs_le {d : ℕ} (c : Fin (d + 1) → ℝ) :
    (polyFromCoeffs c).natDegree ≤ d :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun _ hk ↦ coeff_polyFromCoeffs_of_gt c hk

/-- The coefficient-to-polynomial map `polyFromCoeffs` is injective. -/
theorem polyFromCoeffs_injective {d : ℕ} : Function.Injective (@polyFromCoeffs d) := fun _ _ h ↦
  funext fun i ↦ by simpa using congr_arg (fun P : Polynomial ℝ ↦ P.coeff (i : ℕ)) h

@[simp] theorem polyFromCoeffs_eq_zero_iff {d : ℕ} (c : Fin (d + 1) → ℝ) :
    polyFromCoeffs c = 0 ↔ c = 0 :=
  ⟨fun h ↦ polyFromCoeffs_injective (by simpa [polyFromCoeffs_def] using h),
    fun h ↦ by subst h; simp [polyFromCoeffs_def]⟩

@[simp] lemma polyFromCoeffs_zero {d : ℕ} : polyFromCoeffs (0 : Fin (d + 1) → ℝ) = 0 :=
  (polyFromCoeffs_eq_zero_iff 0).mpr rfl

lemma polyFromCoeffs_add {d : ℕ} (c₁ c₂ : Fin (d + 1) → ℝ) :
    polyFromCoeffs (c₁ + c₂) = polyFromCoeffs c₁ + polyFromCoeffs c₂ := by
  ext k; by_cases hk : k < d + 1 <;> simp [coeff_polyFromCoeffs_of_lt, coeff_polyFromCoeffs_of_gt,
    hk, show ¬k < d + 1 → d < k by omega]

lemma polyFromCoeffs_smul {d : ℕ} (t : ℝ) (c : Fin (d + 1) → ℝ) :
    polyFromCoeffs (t • c) = t • polyFromCoeffs c := by
  ext k; by_cases hk : k < d + 1 <;> simp [coeff_polyFromCoeffs_of_lt, coeff_polyFromCoeffs_of_gt,
    hk, show ¬k < d + 1 → d < k by omega]

lemma eval_zero_polyFromCoeffs {d : ℕ} (c : Fin (d + 1) → ℝ) :
    (polyFromCoeffs c).eval 0 = c 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero]; exact coeff_polyFromCoeffs_of_lt c (Nat.zero_lt_succ d)

/-- Every real polynomial of degree at most $d$ lies in the image of `polyFromCoeffs`. -/
theorem exists_polyFromCoeffs_eq_of_natDegree_le {d : ℕ} {P : Polynomial ℝ}
    (hP : P.natDegree ≤ d) : ∃ c : Fin (d + 1) → ℝ, polyFromCoeffs c = P :=
  ⟨fun i ↦ P.coeff (i : ℕ), by
    ext k
    by_cases hk : k < d + 1
    · exact coeff_polyFromCoeffs_of_lt _ hk
    · rw [coeff_polyFromCoeffs_of_gt _ (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]⟩

/-- Parameter space $M_{r, s} = \{(\bm{a}, \bm{b}, \alpha, \beta) \mid \bm{a} \neq 0 \text{ and }
\bm{b} \neq 0\}$ of non-degenerate real parameter tuples. -/
def ParamSpace (r s : ℕ) : Set ((Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ) :=
  {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0}

lemma ParamSpace_def (r s : ℕ) : ParamSpace r s = {p | p.1 ≠ 0 ∧ p.2.1 ≠ 0} := (rfl)

@[simp, grind =] lemma mem_ParamSpace_iff {r s : ℕ}
    (p : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ) :
    p ∈ ParamSpace r s ↔ p.1 ≠ 0 ∧ p.2.1 ≠ 0 := Iff.rfl

/-- Coerce a rational parameter tuple in $\mathbb{Q}^{r+s+4}$ into $\mathbb{R}^{r+s+4}$. -/
def ratToRealParam {r s : ℕ} (q : (Fin (r + 1) → ℚ) × (Fin (s + 1) → ℚ) × ℚ × ℚ) :
    (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ :=
  (fun i ↦ (q.1 i : ℝ), fun j ↦ (q.2.1 j : ℝ), (q.2.2.1 : ℝ), (q.2.2.2 : ℝ))

lemma ratToRealParam_def {r s : ℕ} (q : (Fin (r + 1) → ℚ) × (Fin (s + 1) → ℚ) × ℚ × ℚ) :
    ratToRealParam q = (fun i ↦ (q.1 i : ℝ), fun j ↦ (q.2.1 j : ℝ),
      (q.2.2.1 : ℝ), (q.2.2.2 : ℝ)) := (rfl)

/-- Analytic ratio $\phi_{\bm{c}}(x) = x^\alpha (1 - x)^\beta P(x) / Q(x)$ attached to $p$. -/
noncomputable def phiParam {r s : ℕ}
    (p : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ) (x : ℝ) : ℝ :=
  x ^ p.2.2.1 * (1 - x) ^ p.2.2.2 * (polyFromCoeffs p.1).eval x / (polyFromCoeffs p.2.1).eval x

lemma phiParam_def {r s : ℕ} (p : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ) (x : ℝ) :
    phiParam p x = x ^ p.2.2.1 * (1 - x) ^ p.2.2.2 * (polyFromCoeffs p.1).eval x /
      (polyFromCoeffs p.2.1).eval x := (rfl)

/-- Two-term real function $x^\alpha (1 - x)^\beta P(x) - Q(x)$ on $\mathbb{R}$. -/
noncomputable def twoTermFun (P Q : Polynomial ℝ) (α β x : ℝ) : ℝ :=
  x ^ α * (1 - x) ^ β * P.eval x - Q.eval x

lemma twoTermFun_def (P Q : Polynomial ℝ) (α β x : ℝ) :
    twoTermFun P Q α β x = x ^ α * (1 - x) ^ β * P.eval x - Q.eval x := (rfl)

/-- Predicate that a rational $q \in \mathbb{Q}$ is a quotient $i / j$ of two odd integers. -/
def IsOddFraction (q : ℚ) : Prop := ∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ℚ) / (j : ℚ) = q

lemma IsOddFraction_def (q : ℚ) :
    IsOddFraction q ↔ ∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ℚ) / (j : ℚ) = q := Iff.rfl

@[simp, grind =] lemma isOddFraction_iff (q : ℚ) :
    IsOddFraction q ↔ ∃ i j : ℤ, Odd i ∧ Odd j ∧ (i : ℚ) / (j : ℚ) = q := Iff.rfl

/-- Representing $q \in \mathbb{Q}$ as a ratio of two odd integers is equivalent to both its
reduced numerator `q.num` and reduced denominator `q.den` being odd. -/
theorem isOddFraction_iff_odd_num_odd_den (q : ℚ) :
    IsOddFraction q ↔ Odd q.num ∧ Odd q.den := by
  refine ⟨?_, fun ⟨hnum, ⟨kd, hkd⟩⟩ ↦
    ⟨q.num, q.den, hnum, ⟨kd, by exact_mod_cast hkd⟩, Rat.num_div_den q⟩⟩
  rintro ⟨i, j, ⟨ki, rfl⟩, ⟨kj, rfl⟩, hij⟩
  have hmul : (2 * ki + 1) * (q.den : ℤ) = q.num * (2 * kj + 1) := by
    exact_mod_cast (div_eq_div_iff (Int.cast_ne_zero.mpr (by omega : (2 * kj + 1 : ℤ) ≠ 0))
      (Nat.cast_ne_zero.mpr q.den_nz)).mp (hij.trans (Rat.num_div_den q).symm)
  have hdiff : (q.den : ℤ) - q.num = 2 * (q.num * kj - ki * (q.den : ℤ)) := by linarith
  have hnot_even : q.num % 2 ≠ 0 := fun h0 ↦ by
    have := Nat.dvd_gcd (show 2 ∣ q.num.natAbs by omega) (show 2 ∣ q.den by omega)
    rw [q.reduced] at this; omega
  exact ⟨⟨q.num / 2, by omega⟩, ⟨q.den / 2, by omega⟩⟩

/-- Every rational number satisfying `IsOddFraction` is nonzero. -/
theorem IsOddFraction.ne_zero {q : ℚ} (hq : IsOddFraction q) : q ≠ 0 := by
  rcases hq with ⟨i, j, ⟨ki, rfl⟩, ⟨kj, rfl⟩, rfl⟩
  exact div_ne_zero (Int.cast_ne_zero.mpr (by omega)) (Int.cast_ne_zero.mpr (by omega))

/-- Rationals of the form odd/odd are dense in $\mathbb{R}$. -/
theorem exists_isOddFraction_abs_sub_lt (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : ℚ, IsOddFraction q ∧ |(q : ℝ) - x| < ε := by
  let K : ℕ := ⌈1 / ε⌉₊ + 1; let N : ℕ := 2 * K + 1
  have hN_gt : 2 / ε < (N : ℝ) := by
    have : 1 / ε < (K : ℝ) := by dsimp [K]; push_cast; linarith [Nat.le_ceil (1 / ε)]
    rw [show (2 : ℝ) / ε = 2 * (1 / ε) by ring]; dsimp [N]; push_cast; linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_trans (div_pos two_pos hε) hN_gt
  let m : ℤ := ⌊((N : ℝ) * x - 1) / 2⌋; let q : ℚ := (2 * m + 1 : ℤ) / (N : ℚ)
  refine ⟨q, ⟨2 * m + 1, (N : ℤ), ⟨m, rfl⟩, ⟨(K : ℤ), by push_cast [N]; ring⟩, by simp [q]⟩, ?_⟩
  rw [show (q : ℝ) - x = (2 * (m : ℝ) + 1 - (N : ℝ) * x) / (N : ℝ) by
    rw [show (q : ℝ) = (2 * (m : ℝ) + 1) / (N : ℝ) by dsimp [q]; push_cast; rfl]; field_simp,
    abs_div, abs_of_pos hN_pos, div_lt_iff₀ hN_pos]
  linarith [(abs_lt.mpr ⟨by linarith [Int.lt_floor_add_one (((N : ℝ) * x - 1) / 2)],
    by linarith [Int.floor_le (((N : ℝ) * x - 1) / 2)]⟩ : |2 * (m : ℝ) + 1 - (N : ℝ) * x| < 2),
    (div_lt_iff₀ hε).mp hN_gt]

/-! ### Part 1B: Analyticity and Rolle finiteness of roots in $]0, 1[$ -/

lemma analyticAt_eval (P : Polynomial ℝ) (x : ℝ) :
    AnalyticAt ℝ (fun y : ℝ ↦ P.eval y) x := by
  rw [show (fun y : ℝ ↦ P.eval y) = fun y ↦ ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * y ^ i
    from funext P.eval_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ analyticAt_const.mul (analyticAt_id.pow i)

private lemma analyticAt_rpow_const {α x : ℝ} (hx : 0 < x) : AnalyticAt ℝ (fun y : ℝ ↦ y ^ α) x :=
  (((analyticAt_log hx).mul (analyticAt_const (v := α))).rexp).congr
    (by filter_upwards [Ioi_mem_nhds hx] with y hy; exact (Real.rpow_def_of_pos hy α).symm)

lemma analyticAt_weight {α β x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    AnalyticAt ℝ (fun y : ℝ ↦ y ^ α * (1 - y) ^ β) x :=
  (analyticAt_rpow_const hx.1).mul ((analyticAt_rpow_const (sub_pos.mpr hx.2)).comp
    ((analyticAt_const (v := (1 : ℝ))).sub analyticAt_id))

/-- Every two-term function $x^\alpha (1 - x)^\beta P(x) - Q(x)$ is real-analytic on $]0, 1[$. -/
theorem analyticOnNhd_twoTermFun (P Q : Polynomial ℝ) (α β : ℝ) :
    AnalyticOnNhd ℝ (twoTermFun P Q α β) (Set.Ioo 0 1) :=
  fun x hx ↦ ((analyticAt_weight hx).mul (analyticAt_eval P x)).sub (analyticAt_eval Q x)

/-- Polynomial factor $\alpha(1 - X)P - \beta X P + X(1 - X)P'$ in the derivative of
$x^\alpha (1 - x)^\beta P(x)$ on $]0, 1[$. -/
noncomputable def weightDerivPoly (α β : ℝ) (P : Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C α * (1 - Polynomial.X) * P - Polynomial.C β * Polynomial.X * P +
    Polynomial.X * (1 - Polynomial.X) * P.derivative

private lemma natDegree_one_sub_X_le : ((1 : Polynomial ℝ) - Polynomial.X).natDegree ≤ 1 :=
  (Polynomial.natDegree_sub_le _ _).trans (by simp)

lemma natDegree_X_mul_one_sub_X_mul_deriv_le (P : Polynomial ℝ) :
    (Polynomial.X * (1 - Polynomial.X) * P.derivative).natDegree ≤ P.natDegree + 1 := by
  by_cases hP0 : P.derivative = 0
  · simp [hP0]
  · have h1 : 1 ≤ P.natDegree := by_contra fun hlt ↦
      hP0 (by rw [P.eq_C_of_natDegree_eq_zero (by omega), Polynomial.derivative_C])
    have hX : (Polynomial.X * ((1 : Polynomial ℝ) - Polynomial.X)).natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (by
        have := Polynomial.natDegree_X_le (R := ℝ); have := natDegree_one_sub_X_le; omega)
    exact Polynomial.natDegree_mul_le.trans (by have := Polynomial.natDegree_derivative_le P; omega)

lemma natDegree_weightDerivPoly_le (α β : ℝ) (P : Polynomial ℝ) :
    (weightDerivPoly α β P).natDegree ≤ P.natDegree + 1 :=
  (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
    (max_le (Polynomial.natDegree_mul_le.trans (by
        have := (Polynomial.natDegree_C_mul_le α (1 - Polynomial.X)).trans natDegree_one_sub_X_le
        omega))
      (Polynomial.natDegree_mul_le.trans (by
        have := (Polynomial.natDegree_C_mul_le β Polynomial.X).trans Polynomial.natDegree_X_le
        omega)))) (natDegree_X_mul_one_sub_X_mul_deriv_le P))

lemma hasDerivAt_weighted_poly (α β : ℝ) (P : Polynomial ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ y ^ α * (1 - y) ^ β * P.eval y)
      (x ^ (α - 1) * (1 - x) ^ (β - 1) * (weightDerivPoly α β P).eval x) x := by
  have hx0 : 0 < x := hx.1; have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hmul := ((Real.hasDerivAt_rpow_const (p := α) (Or.inl hx0.ne')).fun_mul
    (((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).rpow_const
      (p := β) (Or.inl hx1.ne'))).fun_mul (P.hasDerivAt x)
  dsimp only [id] at hmul; convert hmul using 1
  simp only [weightDerivPoly, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X,
    show x ^ α = x ^ (α - 1) * x by
      conv_lhs => rw [show α = α - 1 + 1 by ring]; rw [Real.rpow_add hx0, Real.rpow_one],
    show (1 - x) ^ β = (1 - x) ^ (β - 1) * (1 - x) by
      conv_lhs => rw [show β = β - 1 + 1 by ring]; rw [Real.rpow_add hx1, Real.rpow_one]]
  ring

private noncomputable def iterWeightDerivPoly (α β : ℝ) : ℕ → Polynomial ℝ → Polynomial ℝ
  | 0, P => P
  | n + 1, P => weightDerivPoly (α - n) (β - n) (iterWeightDerivPoly α β n P)

private lemma natDegree_iterWeightDerivPoly_le (α β : ℝ) (n : ℕ) (P : Polynomial ℝ) :
    (iterWeightDerivPoly α β n P).natDegree ≤ P.natDegree + n := by
  induction n with
  | zero => simp [iterWeightDerivPoly]
  | succ n ih => exact (natDegree_weightDerivPoly_le _ _ _).trans (by omega)

private lemma iteratedDeriv_twoTermFun_succ_natDegree (P Q : Polynomial ℝ) (α β : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv (Q.natDegree + 1) (twoTermFun P Q α β) x =
      x ^ (α - (Q.natDegree + 1 : ℕ)) * (1 - x) ^ (β - (Q.natDegree + 1 : ℕ)) *
        (iterWeightDerivPoly α β (Q.natDegree + 1) P).eval x := by
  have hw : ∀ (n : ℕ) {y : ℝ}, y ∈ Set.Ioo (0 : ℝ) 1 →
      iteratedDeriv n (fun z : ℝ ↦ z ^ α * (1 - z) ^ β * P.eval z) y =
        y ^ (α - n) * (1 - y) ^ (β - n) * (iterWeightDerivPoly α β n P).eval y := by
    intro n; induction n with
    | zero => intro _ _; simp [iterWeightDerivPoly]
    | succ n ih =>
      intro y hy
      have hev : iteratedDeriv n (fun z : ℝ ↦ z ^ α * (1 - z) ^ β * P.eval z) =ᶠ[𝓝 y]
          fun z : ℝ ↦ z ^ (α - n) * (1 - z) ^ (β - n) * (iterWeightDerivPoly α β n P).eval z :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hy) fun _ hz ↦ ih hz
      rw [iteratedDeriv_succ, hev.deriv_eq, (hasDerivAt_weighted_poly (α - n) (β - n) _ hy).deriv,
        show α - (n : ℝ) - 1 = α - ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        show β - (n : ℝ) - 1 = β - ((n + 1 : ℕ) : ℝ) by push_cast; ring]; rfl
  have hQ_zero : ∀ (k : ℕ) (R : Polynomial ℝ), R.natDegree < k →
      iteratedDeriv k (fun y : ℝ ↦ R.eval y) x = 0 := by
    intro k; induction k with
    | zero => intro _ h; omega
    | succ k ih =>
      intro R hR
      rw [iteratedDeriv_succ', show deriv (fun y : ℝ ↦ R.eval y) = fun y ↦ R.derivative.eval y from
        funext fun y ↦ (R.hasDerivAt y).deriv]
      by_cases hRd : R.derivative = 0
      · simp [hRd]
      · have : 1 ≤ R.natDegree := by_contra fun hlt ↦
          hRd (by rw [R.eq_C_of_natDegree_eq_zero (by omega), Polynomial.derivative_C])
        exact ih R.derivative (by have := Polynomial.natDegree_derivative_le R; omega)
  have hsub := iteratedDeriv_fun_sub (x := x) (n := Q.natDegree + 1)
    (((analyticAt_weight (α := α) (β := β) hx).fun_mul (analyticAt_eval P x)).contDiffAt)
    ((analyticAt_eval Q x).contDiffAt)
  change iteratedDeriv (Q.natDegree + 1) (twoTermFun P Q α β) x = _ at hsub
  rwa [hw _ hx, hQ_zero _ Q (Nat.lt_succ_self _), sub_zero] at hsub

private lemma rolle_finset_step {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f (Set.Ioo 0 1))
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | f x = 0}) (hcard : 1 ≤ S.card) :
    ∃ S' : Finset ℝ, (S' : Set ℝ) ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | deriv f x = 0} ∧
      S'.card = S.card - 1 := by
  let m := S.card; let e : Fin m ↪o ℝ := S.orderEmbOfFin rfl
  choose c hc_mem hc_deriv using fun j : Fin (m - 1) ↦ by
    have hL := hS (S.orderEmbOfFin_mem rfl ⟨j.1, by omega⟩)
    have hR := hS (S.orderEmbOfFin_mem rfl ⟨j.1 + 1, by omega⟩)
    exact exists_deriv_eq_zero (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1) :
        (⟨j.1, by omega⟩ : Fin m) < ⟨j.1 + 1, by omega⟩))
      (hf.mono fun y (hy : y ∈ Set.Icc _ _) ↦
        ⟨lt_of_lt_of_le hL.1.1 hy.1, lt_of_le_of_lt hy.2 hR.1.2⟩).continuousOn
      (hL.2.trans hR.2.symm)
  have hc_strict : StrictMono c := fun i j hij ↦
    lt_of_lt_of_le (hc_mem i).2 ((e.monotone (Fin.mk_le_mk.mpr hij)).trans (hc_mem j).1.le)
  refine ⟨Finset.univ.image c, fun y hy ↦ ?_,
    by rw [Finset.card_image_of_injective _ hc_strict.injective, Finset.card_fin]⟩
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨j, -, rfl⟩
  exact ⟨⟨lt_trans (hS (S.orderEmbOfFin_mem rfl ⟨j.1, by omega⟩)).1.1 (hc_mem j).1,
    lt_trans (hc_mem j).2 (hS (S.orderEmbOfFin_mem rfl ⟨j.1 + 1, by omega⟩)).1.2⟩, hc_deriv j⟩

private lemma rolle_iteratedDeriv_finset {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f (Set.Ioo 0 1)) :
    ∀ (n : ℕ) {S : Finset ℝ}, (S : Set ℝ) ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | f x = 0} → n ≤ S.card →
      ∃ S' : Finset ℝ, (S' : Set ℝ) ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | iteratedDeriv n f x = 0} ∧
        S'.card = S.card - n := by
  intro n; induction n generalizing f with
  | zero => intro S hS _; exact ⟨S, by simpa using hS, Nat.sub_zero _⟩
  | succ n ih =>
    intro S hS hn
    obtain ⟨S₁, hS₁, hc₁⟩ := rolle_finset_step
      (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt) hS (by omega)
    obtain ⟨S₂, hS₂, hc₂⟩ := ih hf.deriv hS₁ (by omega)
    exact ⟨S₂, fun y hy ↦ ⟨(hS₂ hy).1, by rw [iteratedDeriv_succ']; exact (hS₂ hy).2⟩, by omega⟩

private lemma card_le_of_iteratedDeriv_eq_zero_on_Ioo :
    ∀ (n : ℕ) {f : ℝ → ℝ}, AnalyticOnNhd ℝ f (Set.Ioo 0 1) →
      (∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, f x₀ ≠ 0) → (∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv n f x = 0) →
      ∀ {S : Finset ℝ}, (S : Set ℝ) ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | f x = 0} → S.card + 1 ≤ n := by
  intro n; induction n with
  | zero => intro f _ ⟨x₀, hx₀, hfx₀⟩ hzero; exact (hfx₀ (by simpa using hzero x₀ hx₀)).elim
  | succ n ih =>
    intro f hf ⟨x₀, hx₀, hfx₀⟩ hzero S hS; by_contra hgt
    by_cases hd_all : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv f x = 0
    · obtain ⟨s, hsS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      rcases hS hsS with ⟨hsI, hfs0⟩
      exact hf.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_Ioo hx₀ hsI
        (by simp [(hf x₀ hx₀).analyticOrderAt_eq_zero.mpr hfx₀])
        ((analyticOrderAt_deriv_eq_top_iff_of_eq_zero (hf s hsI) hfs0).mp
          (analyticOrderAt_eq_top.mpr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hsI) hd_all)))
    · push Not at hd_all
      obtain ⟨S', hS', hc'⟩ := rolle_finset_step
        (fun x hx ↦ (hf x hx).differentiableAt.differentiableWithinAt) hS (by omega)
      have := ih hf.deriv hd_all
        (fun x hx ↦ by rw [← iteratedDeriv_succ']; exact hzero x hx) hS'; omega

private lemma finset_card_twoTermFun_zero_le {P Q : Polynomial ℝ} {α β : ℝ}
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0)
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}) :
    S.card ≤ P.natDegree + 2 * Q.natDegree + 2 := by
  let δ := Q.natDegree + 1; let H := iterWeightDerivPoly α β δ P
  have hH_deg : H.natDegree ≤ P.natDegree + Q.natDegree + 1 := by
    simpa [H, δ, add_assoc] using natDegree_iterWeightDerivPoly_le α β δ P
  have hana := analyticOnNhd_twoTermFun P Q α β
  by_cases hH0 : H = 0
  · have := card_le_of_iteratedDeriv_eq_zero_on_Ioo δ hana hNeZero (fun x hx ↦ by
      rw [iteratedDeriv_twoTermFun_succ_natDegree P Q α β hx]; simp [H, δ, hH0]) hS; omega
  · by_contra hgt
    obtain ⟨S', hS', hc'⟩ := rolle_iteratedDeriv_finset hana δ hS (by omega)
    have hsub : S' ⊆ H.roots.toFinset := fun y hy ↦ by
      rcases hS' hy with ⟨hyI, hiy⟩
      rw [iteratedDeriv_twoTermFun_succ_natDegree P Q α β hyI] at hiy
      have hEval0 := (mul_eq_zero.mp hiy).resolve_left (mul_ne_zero
        (Real.rpow_pos_of_pos hyI.1 _).ne' (Real.rpow_pos_of_pos (sub_pos.mpr hyI.2) _).ne')
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH0).mpr hEval0)
    have := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le H.roots).trans ((Polynomial.card_roots' H).trans hH_deg)); omega

/-- Any non-identically-zero two-term function $x^\alpha (1 - x)^\beta P(x) - Q(x)$ on $]0, 1[$ has
only finitely many zeros in $]0, 1[$. -/
theorem finite_twoTermFun_zero_set {P Q : Polynomial ℝ} {α β : ℝ}
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.Finite := by_contra fun hInf ↦ by
  obtain ⟨S, hS, hc⟩ := Set.Infinite.exists_subset_card_eq hInf (P.natDegree + 2 * Q.natDegree + 3)
  have := finset_card_twoTermFun_zero_le hNeZero hS; omega

/-- Rolle upper bound on the number of distinct roots of a non-identically-zero two-term function
in $]0, 1[$. -/
theorem ncard_twoTermFun_zero_set_le {P Q : Polynomial ℝ} {α β : ℝ}
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P Q α β x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0}.ncard ≤
      P.natDegree + 2 * Q.natDegree + 2 := by
  rw [Set.ncard_eq_toFinset_card _ (finite_twoTermFun_zero_set hNeZero)]
  exact finset_card_twoTermFun_zero_le hNeZero (by simp)

/-- Exact characterization of the level-$1$ roots of $x^\alpha (1 - x)^\beta P(x) / Q(x)$: because
division by zero evaluates to $0 \neq 1$, every root of $\phi(x) - 1 = 0$ has $Q(x) \neq 0$ and
solves `twoTermFun P Q α β x = 0`. -/
theorem div_sub_one_eq_zero_iff_twoTermFun (P Q : Polynomial ℝ) (α β x : ℝ) :
    x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0 ↔
      Q.eval x ≠ 0 ∧ twoTermFun P Q α β x = 0 := by
  by_cases hQ : Q.eval x = 0 <;> simp [twoTermFun_def, hQ, sub_eq_zero, div_eq_iff]

/-- Every level-$1$ root of $x^\alpha (1 - x)^\beta P(x) / Q(x)$ in $]0, 1[$ is a root of
`twoTermFun P Q α β` in $]0, 1[$. -/
theorem phiOne_subset_twoTermFun_zero_set (P Q : Polynomial ℝ) (α β : ℝ) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0} ⊆
      {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0} :=
  fun x ⟨hx, h0⟩ ↦ ⟨hx, ((div_sub_one_eq_zero_iff_twoTermFun P Q α β x).mp h0).2⟩

/-- When $P$ and $Q$ share no real root in $]0, 1[$ (in particular when they are coprime), the
level-$1$ root set of $x^\alpha (1 - x)^\beta P(x) / Q(x) - 1$ in $]0, 1[$ coincides with the root
set of `twoTermFun P Q α β` in $]0, 1[$. -/
theorem phiOne_eq_twoTermFun_zero_set_of_no_common_root {P Q : Polynomial ℝ} (α β : ℝ)
    (hNoCommon : ∀ x ∈ Set.Ioo (0 : ℝ) 1, P.eval x = 0 → Q.eval x ≠ 0) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | x ^ α * (1 - x) ^ β * P.eval x / Q.eval x - 1 = 0} =
      {x ∈ Set.Ioo (0 : ℝ) 1 | twoTermFun P Q α β x = 0} :=
  Set.Subset.antisymm (phiOne_subset_twoTermFun_zero_set P Q α β) fun x ⟨hx, h0⟩ ↦
    ⟨hx, (div_sub_one_eq_zero_iff_twoTermFun P Q α β x).mpr ⟨fun hQx ↦ by
      rw [twoTermFun_def, hQx, sub_zero] at h0
      exact hNoCommon x hx ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero
        (Real.rpow_pos_of_pos hx.1 α).ne' (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) β).ne')) hQx,
      h0⟩⟩

/-! ### Part 1C: Perturbation from real analytic parameters to odd-parity rationals -/

private lemma exists_rat_btwn_notMem_finset {L R : ℝ} (hLR : L < R) (Bad : Finset ℝ) :
    ∃ q : ℚ, L < (q : ℝ) ∧ (q : ℝ) < R ∧ (q : ℝ) ∉ Bad := by
  let n : ℕ := Bad.card + 1; let δ : ℝ := (R - L) / (n : ℝ)
  have hn : (0 : ℝ) < (n : ℝ) := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hLR) hn
  choose q hq using fun m : Fin n ↦
    exists_rat_btwn (x := L + (m.1 : ℝ) * δ) (y := L + ((m.1 : ℝ) + 1) * δ) (by linarith)
  have hst : StrictMono (fun m : Fin n ↦ (q m : ℝ)) := fun i j hij ↦ by
    have : ((i.1 : ℝ) + 1) ≤ (j.1 : ℝ) := by exact_mod_cast hij
    linarith [(hq i).2, (hq j).1, mul_le_mul_of_nonneg_right this hδ.le]
  have hcard : Bad.card < (Finset.univ.image fun m : Fin n ↦ (q m : ℝ)).card := by
    rw [Finset.card_image_of_injective _ hst.injective, Finset.card_fin]; omega
  obtain ⟨_, hyQ, hyBad⟩ := Finset.not_subset.mp fun hs ↦
    (lt_irrefl _) (hcard.trans_le (Finset.card_le_card hs))
  rcases Finset.mem_image.mp hyQ with ⟨m, -, rfl⟩
  have hm1 : ((m.1 : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast m.2
  exact ⟨q m, by linarith [(hq m).1, mul_nonneg (Nat.cast_nonneg m.1) hδ.le],
    by linarith [(hq m).2, mul_le_mul_of_nonneg_right hm1 hδ.le, mul_div_cancel₀ (R - L) hn.ne'],
    hyBad⟩

private lemma exists_rat_coeffs_avoid {d : ℕ} (c : Fin (d + 1) → ℝ) {η : ℝ} (hη : 0 < η)
    (Avoid : Finset ℝ) :
    ∃ cq : Fin (d + 1) → ℚ, (∀ i, |(cq i : ℝ) - c i| < η) ∧ (fun i ↦ (cq i : ℝ)) ≠ 0 ∧
      (polyFromCoeffs fun i ↦ (cq i : ℝ)).eval 0 ≠ 0 ∧
      (polyFromCoeffs fun i ↦ (cq i : ℝ)).eval 1 ≠ 0 ∧
      ∀ z ∈ Avoid, (polyFromCoeffs fun i ↦ (cq i : ℝ)).eval z ≠ 0 := by
  classical
  choose c₁ hc₁ using fun i : Fin (d + 1) ↦
    exists_rat_btwn (x := c i - η) (y := c i + η) (by linarith)
  let rem : ℝ → ℝ := fun y ↦ ∑ i ∈ Finset.univ.erase (0 : Fin (d + 1)), (c₁ i : ℝ) * y ^ (i : ℕ)
  obtain ⟨q₀, hL, hR, hbad⟩ := exists_rat_btwn_notMem_finset (L := c 0 - η) (R := c 0 + η)
    (by linarith) (insert 0 (insert (-rem 1) (Avoid.image fun z ↦ -rem z)))
  let cq : Fin (d + 1) → ℚ := Function.update c₁ 0 q₀
  have hdec : ∀ y : ℝ, (polyFromCoeffs fun i ↦ (cq i : ℝ)).eval y = (q₀ : ℝ) + rem y := fun y ↦ by
    rw [eval_polyFromCoeffs, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (d + 1)))]
    simp only [Fin.val_zero, pow_zero, mul_one, cq, Function.update_self]
    exact congr_arg _ (Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])
  have h0 : (polyFromCoeffs fun i ↦ (cq i : ℝ)).eval 0 ≠ 0 := fun h ↦ by
    rw [eval_zero_polyFromCoeffs] at h
    exact hbad (Finset.mem_insert.mpr (Or.inl (by simpa [cq] using h)))
  refine ⟨cq, fun i ↦ ?_, fun h ↦ h0 (by simp [h]), h0,
    fun h ↦ hbad (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inl (by linarith [hdec 1]))))),
    fun z hz h ↦ hbad (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
      (Or.inr (Finset.mem_image.mpr ⟨z, hz, by linarith [hdec z]⟩)))))⟩
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [cq, Function.update_self]; exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · simp only [cq, Function.update_of_ne hi]
    exact abs_lt.mpr ⟨by linarith [(hc₁ i).1], by linarith [(hc₁ i).2]⟩

lemma exists_min_sep (S : Finset ℝ) :
    ∃ sep : ℝ, 0 < sep ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 * sep ≤ |x - y| := by
  classical
  by_cases hne : S.offDiag.Nonempty
  · let D := S.offDiag.image fun p : ℝ × ℝ ↦ |p.1 - p.2| / 3
    rcases Finset.mem_image.mp (Finset.min'_mem D (hne.image _)) with ⟨⟨u, v⟩, huv, heq⟩
    refine ⟨D.min' (hne.image _), heq ▸ div_pos (abs_pos.mpr (sub_ne_zero.mpr
      (Finset.mem_offDiag.mp huv).2.2)) (by norm_num), fun x hx y hy hxy ↦ ?_⟩
    linarith [Finset.min'_le D (|x - y| / 3)
      (Finset.mem_image.mpr ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩)]
  · exact ⟨1, zero_lt_one, fun x hx y hy hxy ↦
      (hne ⟨(x, y), Finset.mem_offDiag.mpr ⟨hx, hy, hxy⟩⟩).elim⟩

lemma sep_intervals_disjoint {S : Finset ℝ} {δ : ℝ → ℝ} {sep : ℝ}
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 3 * sep ≤ |x - y|)
    (hδ_pos : ∀ x ∈ S, 0 < δ x) (hδ_le : ∀ x ∈ S, δ x ≤ sep) :
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Disjoint (Set.Icc (x - δ x) (x + δ x)) (Set.Icc (y - δ y) (y + δ y)) :=
  fun x hx y hy hxy ↦ Set.disjoint_left.mpr fun z hzx hzy ↦ by
    have htri : |x - y| ≤ |x - z| + |z - y| := by
      simpa [sub_add_sub_cancel] using abs_add_le (x - z) (z - y)
    linarith [hsep x hx y hy hxy, hδ_le x hx, hδ_le y hy, hδ_pos x hx,
      (abs_le.mpr ⟨by linarith [hzx.2], by linarith [hzx.1]⟩ : |x - z| ≤ δ x),
      (abs_le.mpr ⟨by linarith [hzy.1], by linarith [hzy.2]⟩ : |z - y| ≤ δ y)]

lemma exists_local_factor_nhds {f : ℝ → ℝ} {x : ℝ} (hf : AnalyticAt ℝ f x)
    (htop : analyticOrderAt f x ≠ ⊤) :
    ∃ g : ℝ → ℝ, AnalyticAt ℝ g x ∧ g x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, f y = (y - x) ^ analyticOrderNatAt f x * g y ∧ 0 < g y * g x := by
  obtain ⟨g, hga, hgx, hfg⟩ := hf.analyticOrderAt_ne_top.mp htop
  exact ⟨g, hga, hgx, (hfg.mono fun _ hy ↦ by simpa [smul_eq_mul] using hy).and
    ((hga.continuousAt.mul continuousAt_const).eventually (Ioi_mem_nhds (mul_self_pos.mpr hgx)))⟩

lemma exists_Icc_of_eventually_nhds {x sep : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (hsep : 0 < sep) {P : ℝ → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ sep ∧ Set.Icc (x - δ) (x + δ) ⊆ Set.Ioo (0 : ℝ) 1 ∧
      ∀ y ∈ Set.Icc (x - δ) (x + δ), P y := by
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.eventually_nhds_iff_ball.mp hP
  let δ : ℝ := min (min sep (r₁ / 2)) (min (x / 2) ((1 - x) / 2))
  have h1 : δ ≤ x / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : δ ≤ (1 - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : δ < r₁ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₁_pos)
  refine ⟨δ, lt_min (lt_min hsep (half_pos hr₁_pos))
    (lt_min (half_pos hx.1) (half_pos (sub_pos.mpr hx.2))),
    (min_le_left _ _).trans (min_le_left _ _),
    fun y hy ↦ ⟨by linarith [hy.1, hx.1, h1], by linarith [hy.2, hx.2, h2]⟩, fun y hy ↦ hr₁ _ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩).trans_lt h3

lemma exists_root_in_Icc_of_mul_neg {f : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hcont : ContinuousOn f (Set.Icc u v)) (hopp : f u * f v < 0) :
    ∃ z ∈ Set.Icc u v, f z = 0 := by
  rcases lt_or_gt_of_ne (fun h0 ↦ by simp [h0] at hopp : f u ≠ 0) with hu | hu
  · exact intermediate_value_Icc huv.le hcont ⟨hu.le, (by nlinarith : 0 < f v).le⟩
  · exact intermediate_value_Icc' huv.le hcont ⟨(by nlinarith : f v < 0).le, hu.le⟩

lemma eval_ne_zero_of_isCoprime_of_twoTermFun_eq_zero {P Q : Polynomial ℝ} {α β x : ℝ}
    (hCop : IsCoprime P Q) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h0 : twoTermFun P Q α β x = 0) :
    Q.eval x ≠ 0 := fun hQ0 ↦ by
  rw [twoTermFun_def, hQ0, sub_zero] at h0
  obtain ⟨A, B, hAB⟩ := hCop; have hev := congr_arg (Polynomial.eval x) hAB
  simp [(mul_eq_zero.mp h0).resolve_left (mul_ne_zero (Real.rpow_pos_of_pos hx.1 α).ne'
    (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) β).ne'), hQ0] at hev

private lemma exists_sign_change_intervals {P Q : Polynomial ℝ} {α β w₀ : ℝ}
    (hw₀ : w₀ ∈ Set.Ioo (0 : ℝ) 1) (hGw₀ : twoTermFun P Q α β w₀ ≠ 0) :
    let G := twoTermFun P Q α β
    ∃ (c : ℝ) (AllIv : Finset (ℝ × ℝ)),
      {x ∈ Set.Ioo (0 : ℝ) 1 | G x = 0}.ncard ≤ AllIv.card ∧ G w₀ - c ≠ 0 ∧
      (∀ iv ∈ AllIv, iv.1 < iv.2 ∧ Set.Icc iv.1 iv.2 ⊆ Set.Ioo (0 : ℝ) 1 ∧
        (G iv.1 - c) * (G iv.2 - c) < 0) ∧
      (∀ iv₁ ∈ AllIv, ∀ iv₂ ∈ AllIv, iv₁ ≠ iv₂ →
        Disjoint (Set.Icc iv₁.1 iv₁.2) (Set.Icc iv₂.1 iv₂.2)) := by
  classical
  let G := twoTermFun P Q α β; have hana := analyticOnNhd_twoTermFun P Q α β
  have hfin := finite_twoTermFun_zero_set ⟨w₀, hw₀, hGw₀⟩
  set S : Finset ℝ := hfin.toFinset with hS_def; let m := analyticOrderNatAt G
  have hS_mem : ∀ x ∈ S, x ∈ Set.Ioo (0 : ℝ) 1 ∧ G x = 0 := fun x hx ↦ hfin.mem_toFinset.mp hx
  obtain ⟨sep, hsep_pos, hsep⟩ := exists_min_sep S
  choose gF δS hsp using fun x : ℝ ↦ (by
    by_cases hx : x ∈ S
    · obtain ⟨g, _, hgx, hev⟩ := exists_local_factor_nhds (hana x (hS_mem x hx).1)
        (hana.analyticOrderAt_ne_top_of_isPreconnected isPreconnected_Ioo hw₀ (hS_mem x hx).1
          (by simp [(hana w₀ hw₀).analyticOrderAt_eq_zero.mpr hGw₀]))
      obtain ⟨δ, hd0, hds, hdI, hprop⟩ := exists_Icc_of_eventually_nhds (hS_mem x hx).1 hsep_pos hev
      exact ⟨g, δ, fun _ ↦ ⟨hd0, hds, hdI, hgx, hprop⟩⟩
    · exact ⟨0, 1, fun h ↦ (hx h).elim⟩ :
      ∃ (g : ℝ → ℝ) (δ : ℝ), x ∈ S → 0 < δ ∧ δ ≤ sep ∧
        Set.Icc (x - δ) (x + δ) ⊆ Set.Ioo (0 : ℝ) 1 ∧ g x ≠ 0 ∧
        ∀ y ∈ Set.Icc (x - δ) (x + δ), G y = (y - x) ^ m x * g y ∧ 0 < g y * g x)
  have hdisj_S := sep_intervals_disjoint hsep (fun x hx ↦ (hsp x hx).1) (fun x hx ↦ (hsp x hx).2.1)
  let S_pos := S.filter fun x ↦ Even (m x) ∧ 0 < gF x x
  let S_neg := S.filter fun x ↦ Even (m x) ∧ gF x x < 0
  let sgn : ℝ := if S_neg.card ≤ S_pos.card then 1 else -1
  have hsgn_abs : |sgn| = 1 := by by_cases h : S_neg.card ≤ S_pos.card <;> simp [sgn, h]
  let w : ℝ → ℕ := fun x ↦ if Odd (m x) then 1 else if 0 < sgn * gF x x then 2 else 0
  have hcard_ge : S.card ≤ ∑ x ∈ S, w x := by
    have hbal : ∀ (A B : Finset ℝ), (∀ x ∈ S, w x + (if x ∈ B then 1 else 0) =
        1 + if x ∈ A then 1 else 0) → B ⊆ S → A ⊆ S → B.card ≤ A.card →
        S.card ≤ ∑ x ∈ S, w x := fun A B hpt hBS hAS hle ↦ by
      have hs := Finset.sum_congr rfl hpt
      simp only [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hBS,
        Finset.inter_eq_right.mpr hAS, Nat.cast_id] at hs; omega
    by_cases h : S_neg.card ≤ S_pos.card
    · refine hbal S_pos S_neg (fun x hx ↦ ?_) (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) h
      have hne := (hsp x hx).2.2.2.1; simp only [w, sgn, h, ↓reduceIte, one_mul, S_pos, S_neg,
        Finset.mem_filter, hx, true_and]
      rcases Nat.even_or_odd (m x) with hev | hodd
      · rcases lt_or_gt_of_ne hne with hg | hg <;>
          simp [Nat.not_odd_iff_even.mpr hev, hev, hg, hg.not_gt]
      · simp [hodd, Nat.not_even_iff_odd.mpr hodd]
    · refine hbal S_neg S_pos (fun x hx ↦ ?_) (Finset.filter_subset _ _)
        (Finset.filter_subset _ _) (by omega)
      have hne := (hsp x hx).2.2.2.1; simp only [w, sgn, h, ↓reduceIte, neg_one_mul, S_pos, S_neg,
        Finset.mem_filter, hx, true_and]
      rcases Nat.even_or_odd (m x) with hev | hodd
      · rcases lt_or_gt_of_ne hne with hg | hg <;>
          simp [Nat.not_odd_iff_even.mpr hev, hev, hg, hg.not_gt]
      · simp [hodd, Nat.not_even_iff_odd.mpr hodd]
  let vals : Finset ℝ := insert (|G w₀| / 2)
    (S.image fun x ↦ min |G (x - δS x)| |G (x + δS x)| / 2)
  have hvals_ne : vals.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let ε : ℝ := vals.min' hvals_ne
  have hGend_ne : ∀ x ∈ S, G (x - δS x) ≠ 0 ∧ G (x + δS x) ≠ 0 := fun x hx ↦ by
    obtain ⟨hd0, _, _, _, hp⟩ := hsp x hx
    obtain ⟨hGL, hSL⟩ := hp _ ⟨le_rfl, by linarith⟩; obtain ⟨hGR, hSR⟩ := hp _ ⟨by linarith, le_rfl⟩
    exact ⟨by rw [hGL]; exact mul_ne_zero (pow_ne_zero _ (by linarith)) fun h ↦ by simp [h] at hSL,
      by rw [hGR]; exact mul_ne_zero (pow_ne_zero _ (by linarith)) fun h ↦ by simp [h] at hSR⟩
  have hε_pos : 0 < ε := by
    rcases Finset.mem_insert.mp (Finset.min'_mem vals hvals_ne) with h0 | hm
    · rw [show ε = _ from h0]; exact half_pos (abs_pos.mpr hGw₀)
    · rcases Finset.mem_image.mp hm with ⟨x, hx, heq⟩; rw [show ε = _ from heq.symm]
      exact half_pos (lt_min (abs_pos.mpr (hGend_ne x hx).1) (abs_pos.mpr (hGend_ne x hx).2))
  have hsq : ∀ u v : ℝ, (sgn * u - ε) * (sgn * v - ε) = (u - sgn * ε) * (v - sgn * ε) :=
    fun u v ↦ by by_cases h : S_neg.card ≤ S_pos.card <;> (simp only [sgn, h, ↓reduceIte]; ring)
  have hIv_ex : ∀ x : ℝ, ∃ I : Finset (ℝ × ℝ), x ∈ S → I.card = w x ∧
      (∀ iv ∈ I, iv.1 < iv.2 ∧ Set.Icc iv.1 iv.2 ⊆ Set.Icc (x - δS x) (x + δS x) ∧
        (G iv.1 - sgn * ε) * (G iv.2 - sgn * ε) < 0) ∧
      ∀ iv₁ ∈ I, ∀ iv₂ ∈ I, iv₁ ≠ iv₂ → Disjoint (Set.Icc iv₁.1 iv₁.2) (Set.Icc iv₂.1 iv₂.2) := by
    intro x; by_cases hx : x ∈ S
    · obtain ⟨hd0, _, _, hgx0, hp⟩ := hsp x hx
      obtain ⟨hGL, hSL⟩ := hp _ ⟨le_rfl, by linarith⟩
      obtain ⟨hGR, hSR⟩ := hp _ ⟨by linarith, le_rfl⟩
      have hε_le := Finset.min'_le vals _
        (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨x, hx, rfl⟩))
      have hεL : ε < |sgn * G (x - δS x)| := by
        rw [abs_mul, hsgn_abs, one_mul]
        linarith [min_le_left |G (x - δS x)| |G (x + δS x)|, abs_pos.mpr (hGend_ne x hx).1]
      have hεR : ε < |sgn * G (x + δS x)| := by
        rw [abs_mul, hsgn_abs, one_mul]
        linarith [min_le_right |G (x - δS x)| |G (x + δS x)|, abs_pos.mpr (hGend_ne x hx).2]
      by_cases hodd : Odd (m x)
      · have hopp : (sgn * G (x - δS x)) * (sgn * G (x + δS x)) < 0 := by
          have hprod : 0 < gF x (x - δS x) * gF x (x + δS x) := pos_of_mul_pos_right
            (by convert mul_pos hSL hSR using 1; ring :
              0 < gF x x ^ 2 * (gF x (x - δS x) * gF x (x + δS x))) (sq_nonneg _)
          rw [hGL, hGR, show x - δS x - x = -δS x by ring, show x + δS x - x = δS x by ring,
            hodd.neg_pow, show (sgn * (-(δS x ^ m x) * gF x (x - δS x))) *
              (sgn * (δS x ^ m x * gF x (x + δS x))) =
              -(sgn ^ 2 * (δS x ^ m x) ^ 2 * (gF x (x - δS x) * gF x (x + δS x))) by ring]
          exact neg_lt_zero.mpr (mul_pos (mul_pos (sq_pos_of_ne_zero (abs_pos.mp (by linarith)))
            (sq_pos_of_pos (pow_pos hd0 _))) hprod)
        refine ⟨{(x - δS x, x + δS x)}, fun _ ↦ ⟨by simp [w, hodd], fun iv hiv ↦ ?_,
          fun _ h1 _ h2 hne ↦ by
            simp only [Finset.mem_singleton] at h1 h2; exact (hne (h1.trans h2.symm)).elim⟩⟩
        simp only [Finset.mem_singleton] at hiv; subst hiv
        refine ⟨by linarith, Subset.rfl, ?_⟩; rw [← hsq]
        have hneL : sgn * G (x - δS x) ≠ 0 :=
          mul_ne_zero (abs_pos.mp (by linarith)) (hGend_ne x hx).1
        rcases lt_or_gt_of_ne hneL with hL | hL
        · rw [abs_of_pos (by nlinarith : 0 < sgn * G (x + δS x))] at hεR
          exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
        · rw [abs_of_pos hL] at hεL
          exact mul_neg_of_pos_of_neg (by linarith)
            (by linarith [show sgn * G (x + δS x) < 0 by nlinarith])
      · have hev : Even (m x) := Nat.not_odd_iff_even.mp hodd
        by_cases hpos : 0 < sgn * gF x x
        · have hL_pos : 0 < sgn * G (x - δS x) := by
            rw [hGL, show x - δS x - x = -δS x by ring, hev.neg_pow,
              show sgn * (δS x ^ m x * gF x (x - δS x)) =
                δS x ^ m x * (sgn * gF x (x - δS x)) by ring]
            exact mul_pos (pow_pos hd0 _) (pos_of_mul_pos_right
              (by convert mul_pos hpos hSL using 1; ring :
                0 < gF x x ^ 2 * (sgn * gF x (x - δS x))) (sq_nonneg _))
          have hR_pos : 0 < sgn * G (x + δS x) := by
            rw [hGR, show x + δS x - x = δS x by ring,
              show sgn * (δS x ^ m x * gF x (x + δS x)) =
                δS x ^ m x * (sgn * gF x (x + δS x)) by ring]
            exact mul_pos (pow_pos hd0 _) (pos_of_mul_pos_right
              (by convert mul_pos hpos hSR using 1; ring :
                0 < gF x x ^ 2 * (sgn * gF x (x + δS x))) (sq_nonneg _))
          rw [abs_of_pos hL_pos] at hεL; rw [abs_of_pos hR_pos] at hεR
          have hcont_sG : ContinuousAt (fun y ↦ sgn * G y) x :=
            continuousAt_const.mul (hana x (hS_mem x hx).1).continuousAt
          obtain ⟨t, ht0, htl, _, htp⟩ := exists_Icc_of_eventually_nhds (hS_mem x hx).1
            (half_pos hd0) (hcont_sG.eventually (Iio_mem_nhds (show sgn * G x < ε / 2 by
              rw [(hS_mem x hx).2, mul_zero]; exact half_pos hε_pos)))
          have htd : t < δS x := lt_of_le_of_lt htl (half_lt_self hd0)
          have htL : sgn * G (x - t) < ε / 2 := htp _ ⟨le_rfl, by linarith⟩
          have htR : sgn * G (x + t) < ε / 2 := htp _ ⟨by linarith, le_rfl⟩
          have hpair : (x - δS x, x - t) ≠ (x + t, x + δS x) := fun heq ↦ by
            linarith [congr_arg Prod.fst heq]
          refine ⟨{(x - δS x, x - t), (x + t, x + δS x)}, fun _ ↦
            ⟨by simp [w, hodd, hpos, Finset.card_pair hpair], fun iv hiv ↦ ?_,
              fun iv₁ h1 iv₂ h2 hne ↦ ?_⟩⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hiv
            rcases hiv with rfl | rfl
            · exact ⟨by linarith, fun y hy ↦ ⟨hy.1, by linarith [hy.2]⟩,
                by rw [← hsq]; exact mul_neg_of_pos_of_neg (by linarith) (by linarith)⟩
            · exact ⟨by linarith, fun y hy ↦ ⟨by linarith [hy.1], hy.2⟩,
                by rw [← hsq]; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)⟩
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact (hne rfl).elim
            · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.2, hz2.1]
            · exact Set.disjoint_left.mpr fun z hz1 hz2 ↦ by linarith [hz1.1, hz2.2]
            · exact (hne rfl).elim
        · exact ⟨∅, fun _ ↦ ⟨by simp [w, hodd, hpos], by simp, by simp⟩⟩
    · exact ⟨∅, fun h ↦ (hx h).elim⟩
  choose Iv hIv using hIv_ex
  have hIv_disj : (S : Set ℝ).PairwiseDisjoint Iv := fun x hx y hy hxy ↦
    Finset.disjoint_left.mpr fun iv hivx hivy ↦ by
      obtain ⟨hlt, hsx, _⟩ := (hIv x hx).2.1 iv hivx
      exact Set.disjoint_left.mp (hdisj_S x hx y hy hxy) (hsx ⟨le_rfl, hlt.le⟩)
        (((hIv y hy).2.1 iv hivy).2.1 ⟨le_rfl, hlt.le⟩)
  refine ⟨sgn * ε, S.biUnion Iv, ?_, fun h0 ↦ by
      have hle := Finset.min'_le vals _ (Finset.mem_insert_self _ _)
      have habs : |G w₀| = ε := by
        rw [show G w₀ = sgn * ε from sub_eq_zero.mp h0, abs_mul, hsgn_abs, one_mul,
          abs_of_pos hε_pos]
      linarith [abs_pos.mpr hGw₀],
    fun iv hiv ↦ by rcases Finset.mem_biUnion.mp hiv with ⟨x, hxS, hivx⟩
                    obtain ⟨h1, h2, h3⟩ := (hIv x hxS).2.1 iv hivx
                    exact ⟨h1, h2.trans (hsp x hxS).2.2.1, h3⟩,
    fun iv₁ h1 iv₂ h2 hne ↦ by
      rcases Finset.mem_biUnion.mp h1 with ⟨x, hxS, h1x⟩
      rcases Finset.mem_biUnion.mp h2 with ⟨y, hyS, h2y⟩
      rcases eq_or_ne x y with rfl | hxy
      · exact (hIv x hxS).2.2 iv₁ h1x iv₂ h2y hne
      · exact (hdisj_S x hxS y hyS hxy).mono
          ((hIv x hxS).2.1 iv₁ h1x).2.1 ((hIv y hyS).2.1 iv₂ h2y).2.1⟩
  rw [Set.ncard_eq_toFinset_card _ hfin, ← hS_def, Finset.card_biUnion hIv_disj,
    Finset.sum_congr rfl fun x hx ↦ (hIv x hx).1]
  exact hcard_ge

/-- **Rational perturbation to odd-parity exponents**: for any parameter tuple $p \in M_{r, s}$
whose two-term difference $x^\alpha (1 - x)^\beta P(x) - Q(x)$ is not identically zero on $]0, 1[$,
there exists a rational parameter tuple $(a_q, b_q, \alpha_q, \beta_q)$ with odd-numerator and
odd-denominator exponents $\alpha_q, \beta_q$, non-vanishing endpoint values at $0$ and $1$, and at
least as many distinct level-$1$ roots in $]0, 1[$ as both $\phi_p - 1$ and the cleared two-term
equation of $p$. -/
theorem analytic_to_rational {r s : ℕ}
    {p : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ} (_hp : p ∈ ParamSpace r s)
    (hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      twoTermFun (polyFromCoeffs p.1) (polyFromCoeffs p.2.1) p.2.2.1 p.2.2.2 x ≠ 0) :
    ∃ q_rat : (Fin (r + 1) → ℚ) × (Fin (s + 1) → ℚ) × ℚ × ℚ,
      let q := ratToRealParam q_rat
      q ∈ ParamSpace r s ∧ IsOddFraction q_rat.2.2.1 ∧ IsOddFraction q_rat.2.2.2 ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.Finite ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.ncard ≤
        {x ∈ Set.Ioo (0 : ℝ) 1 |
          twoTermFun (polyFromCoeffs p.1) (polyFromCoeffs p.2.1) p.2.2.1 p.2.2.2 x = 0}.ncard ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 |
          twoTermFun (polyFromCoeffs p.1) (polyFromCoeffs p.2.1) p.2.2.1 p.2.2.2 x = 0}.ncard ≤
        {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.ncard ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.encard ≤
        {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.encard ∧
      (polyFromCoeffs q.1).eval 0 ≠ 0 ∧ (polyFromCoeffs q.1).eval 1 ≠ 0 ∧
      (polyFromCoeffs q.2.1).eval 0 ≠ 0 ∧ (polyFromCoeffs q.2.1).eval 1 ≠ 0 ∧
      (∃ x ∈ Set.Ioo (0 : ℝ) 1,
        twoTermFun (polyFromCoeffs q.1) (polyFromCoeffs q.2.1) q.2.2.1 q.2.2.2 x ≠ 0) := by
  classical
  obtain ⟨w₀, hw₀, hGw₀⟩ := hNeZero
  obtain ⟨c, AllIv, hkK, hGw₀_c, hiv_prop, hiv_disj⟩ := exists_sign_change_intervals hw₀ hGw₀
  let bStar : Fin (s + 1) → ℝ := Function.update p.2.1 0 (p.2.1 0 + c)
  let pStar : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ := (p.1, bStar, p.2.2.1, p.2.2.2)
  let evalF := fun (q : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ) (y : ℝ) ↦
    twoTermFun (polyFromCoeffs q.1) (polyFromCoeffs q.2.1) q.2.2.1 q.2.2.2 y
  have hpStar : ∀ y : ℝ, evalF pStar y = evalF p y - c := fun y ↦ by
    have hb : (polyFromCoeffs bStar).eval y = (polyFromCoeffs p.2.1).eval y + c := by
      simp only [eval_polyFromCoeffs, bStar]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (s + 1))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (s + 1)))]
      simp only [Fin.val_zero, pow_zero, mul_one, Function.update_self]
      rw [Finset.sum_congr rfl fun x hx ↦ by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]]; ring
    simp only [evalF, pStar, twoTermFun_def, hb]; ring
  have hcont : ∀ {y : ℝ}, y ∈ Set.Ioo (0 : ℝ) 1 → Continuous fun q ↦ evalF q y := fun {y} hy ↦ by
    simp only [evalF, twoTermFun_def, eval_polyFromCoeffs, Real.rpow_def_of_pos hy.1,
      Real.rpow_def_of_pos (sub_pos.mpr hy.2)]; fun_prop
  have hU_open : IsOpen ({q | evalF q w₀ ≠ 0} ∩
      ⋂ iv ∈ (AllIv : Set (ℝ × ℝ)), {q | evalF q iv.1 * evalF q iv.2 < 0}) :=
    (isOpen_ne_fun (hcont hw₀) continuous_const).inter (AllIv.finite_toSet.isOpen_biInter fun iv
      hiv ↦ by obtain ⟨hlt, hIoo, _⟩ := hiv_prop iv hiv
               exact isOpen_lt ((hcont (hIoo ⟨le_rfl, hlt.le⟩)).mul
                 (hcont (hIoo ⟨hlt.le, le_rfl⟩))) continuous_const)
  obtain ⟨η, hη_pos, hη_ball⟩ := Metric.isOpen_iff.mp hU_open pStar
    ⟨by simpa [hpStar] using hGw₀_c,
      Set.mem_biInter fun iv hiv ↦ by simpa [hpStar] using (hiv_prop iv hiv).2.2⟩
  obtain ⟨α_q, hα_odd, hα_dist⟩ := exists_isOddFraction_abs_sub_lt p.2.2.1 hη_pos
  obtain ⟨β_q, hβ_odd, hβ_dist⟩ := exists_isOddFraction_abs_sub_lt p.2.2.2 hη_pos
  obtain ⟨a_q, ha_dist, ha_real_ne, hPq_0, hPq_1, _⟩ := exists_rat_coeffs_avoid p.1 hη_pos ∅
  let P_q := polyFromCoeffs fun i ↦ (a_q i : ℝ)
  obtain ⟨b_q, hb_dist, hb_real_ne, hQq_0, hQq_1, hQq_avoid⟩ :=
    exists_rat_coeffs_avoid bStar hη_pos P_q.roots.toFinset
  let Q_q := polyFromCoeffs fun j ↦ (b_q j : ℝ)
  let q_rat : (Fin (r + 1) → ℚ) × (Fin (s + 1) → ℚ) × ℚ × ℚ := (a_q, b_q, α_q, β_q)
  let q := ratToRealParam q_rat
  obtain ⟨hq_w₀, hq_opp⟩ := hη_ball (show q ∈ Metric.ball pStar η by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff, Prod.dist_eq,
      max_lt_iff]
    refine ⟨(dist_pi_lt_iff hη_pos).mpr fun i ↦ ?_, (dist_pi_lt_iff hη_pos).mpr fun j ↦ ?_,
      by simpa [q, q_rat, ratToRealParam_def, pStar, Real.dist_eq] using hα_dist,
      by simpa [q, q_rat, ratToRealParam_def, pStar, Real.dist_eq] using hβ_dist⟩
    · simpa [q, q_rat, ratToRealParam_def, pStar, Real.dist_eq] using ha_dist i
    · simpa [q, q_rat, ratToRealParam_def, pStar, Real.dist_eq] using hb_dist j)
  have hq_neZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1, twoTermFun P_q Q_q (α_q : ℝ) (β_q : ℝ) x ≠ 0 :=
    ⟨w₀, hw₀, hq_w₀⟩
  choose zFun hz_spec using fun iv : ℝ × ℝ ↦ (by
    by_cases hiv : iv ∈ AllIv
    · obtain ⟨z, hzI, hz0⟩ := exists_root_in_Icc_of_mul_neg (hiv_prop iv hiv).1
        (((analyticOnNhd_twoTermFun P_q Q_q (α_q : ℝ) (β_q : ℝ)).mono
          (hiv_prop iv hiv).2.1).continuousOn)
        (Set.mem_iInter₂.mp hq_opp iv (Finset.mem_coe.mpr hiv))
      exact ⟨z, fun _ ↦ ⟨hzI, hz0⟩⟩
    · exact ⟨0, fun h ↦ (hiv h).elim⟩ :
      ∃ z : ℝ, iv ∈ AllIv → z ∈ Set.Icc iv.1 iv.2 ∧
        twoTermFun P_q Q_q (α_q : ℝ) (β_q : ℝ) z = 0)
  have hz_inj : Set.InjOn zFun AllIv := fun iv₁ h1 iv₂ h2 heq ↦ by_contra fun hne ↦
    Set.disjoint_left.mp (hiv_disj iv₁ h1 iv₂ h2 hne) (hz_spec iv₁ h1).1 (heq ▸ (hz_spec iv₂ h2).1)
  have hphi_q_eq := phiOne_eq_twoTermFun_zero_set_of_no_common_root (α_q : ℝ) (β_q : ℝ)
    (fun x _ hPx ↦ hQq_avoid x (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots ((polyFromCoeffs_eq_zero_iff _).not.mpr ha_real_ne)).mpr hPx)))
  have hfin_p_two := finite_twoTermFun_zero_set ⟨w₀, hw₀, hGw₀⟩
  have hsub_p :=
    phiOne_subset_twoTermFun_zero_set (polyFromCoeffs p.1) (polyFromCoeffs p.2.1) p.2.2.1 p.2.2.2
  have hfin_p : {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.Finite := hfin_p_two.subset hsub_p
  have hfin_q_two := finite_twoTermFun_zero_set hq_neZero
  have hfin_q : {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.Finite := hphi_q_eq ▸ hfin_q_two
  have hnc_two_le_q : {x ∈ Set.Ioo (0 : ℝ) 1 | evalF p x = 0}.ncard ≤
      {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.ncard := hkK.trans (by
    rw [show {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0} =
      {x ∈ Set.Ioo (0 : ℝ) 1 | evalF q x = 0} from hphi_q_eq]
    have hnc := Set.ncard_le_ncard (show ((AllIv.image zFun : Finset ℝ) : Set ℝ) ⊆
        {x ∈ Set.Ioo (0 : ℝ) 1 | evalF q x = 0} from fun x hx ↦ by
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨iv, hiv, rfl⟩
      exact ⟨(hiv_prop iv hiv).2.1 (hz_spec iv hiv).1, (hz_spec iv hiv).2⟩) hfin_q_two
    rwa [Set.ncard_coe_finset, Finset.card_image_of_injOn hz_inj] at hnc)
  have hnc_p_le := Set.ncard_le_ncard hsub_p hfin_p_two
  exact ⟨q_rat, ⟨ha_real_ne, hb_real_ne⟩, hα_odd, hβ_odd, hfin_p, hfin_q, hnc_p_le, hnc_two_le_q,
    by rw [← hfin_p.cast_ncard_eq, ← hfin_q.cast_ncard_eq]
       exact Nat.cast_le.mpr (hnc_p_le.trans hnc_two_le_q),
    hPq_0, hPq_1, hQq_0, hQq_1, hq_neZero⟩

/-- Predicate packaging the conclusion of `analytic_to_rational_of_phiParam_ne_one` and
`analytic_to_rational_of_isCoprime` for a rational perturbation `q_rat` of `p`. -/
def IsRationalPerturbation {r s : ℕ}
    (p : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ)
    (q_rat : (Fin (r + 1) → ℚ) × (Fin (s + 1) → ℚ) × ℚ × ℚ) : Prop :=
  let q := ratToRealParam q_rat
  q ∈ ParamSpace r s ∧ IsOddFraction q_rat.2.2.1 ∧ IsOddFraction q_rat.2.2.2 ∧
    {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.Finite ∧
    {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.Finite ∧
    {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.ncard ≤
      {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.ncard ∧
    {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam p x - 1 = 0}.encard ≤
      {x ∈ Set.Ioo (0 : ℝ) 1 | phiParam q x - 1 = 0}.encard ∧
    (polyFromCoeffs q.1).eval 0 ≠ 0 ∧ (polyFromCoeffs q.1).eval 1 ≠ 0 ∧
    (polyFromCoeffs q.2.1).eval 0 ≠ 0 ∧ (polyFromCoeffs q.2.1).eval 1 ≠ 0 ∧
    (∃ x ∈ Set.Ioo (0 : ℝ) 1,
      twoTermFun (polyFromCoeffs q.1) (polyFromCoeffs q.2.1) q.2.2.1 q.2.2.2 x ≠ 0)

/-- Variant of `analytic_to_rational` stated directly from a witness $x \in ]0, 1[$ where the
denominator polynomial does not vanish and $\phi_p(x) \neq 1$. -/
theorem analytic_to_rational_of_phiParam_ne_one {r s : ℕ}
    {p : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ} (hp : p ∈ ParamSpace r s)
    (hNeOne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, (polyFromCoeffs p.2.1).eval x ≠ 0 ∧ phiParam p x ≠ 1) :
    ∃ q_rat : (Fin (r + 1) → ℚ) × (Fin (s + 1) → ℚ) × ℚ × ℚ,
      IsRationalPerturbation p q_rat := by
  obtain ⟨x, hx, hQx, hphi⟩ := hNeOne
  obtain ⟨q_rat, hq, hα, hβ, hf_p, hf_q, h1, h2, henc, hP0, hP1, hQ0, hQ1, hne⟩ :=
    analytic_to_rational hp ⟨x, hx, fun h0 ↦ hphi (by
      rw [phiParam_def, div_eq_iff hQx, one_mul]; exact sub_eq_zero.mp h0)⟩
  exact ⟨q_rat, hq, hα, hβ, hf_p, hf_q, h1.trans h2, henc, hP0, hP1, hQ0, hQ1, hne⟩

/-- Coprime variant of `analytic_to_rational`: when `polyFromCoeffs p.1` and `polyFromCoeffs p.2.1`
are coprime and $\phi_p$ is not identically $1$ on $]0, 1[$, no denominator cancellation can occur
and `analytic_to_rational` applies directly from `∃ x ∈ Set.Ioo 0 1, phiParam p x ≠ 1`. -/
theorem analytic_to_rational_of_isCoprime {r s : ℕ}
    {p : (Fin (r + 1) → ℝ) × (Fin (s + 1) → ℝ) × ℝ × ℝ} (hp : p ∈ ParamSpace r s)
    (hCop : IsCoprime (polyFromCoeffs p.1) (polyFromCoeffs p.2.1))
    (hNeOne : ∃ x ∈ Set.Ioo (0 : ℝ) 1, phiParam p x ≠ 1) :
    ∃ q_rat : (Fin (r + 1) → ℚ) × (Fin (s + 1) → ℚ) × ℚ × ℚ,
      IsRationalPerturbation p q_rat := by
  have hNeZero : ∃ x ∈ Set.Ioo (0 : ℝ) 1,
      twoTermFun (polyFromCoeffs p.1) (polyFromCoeffs p.2.1) p.2.2.1 p.2.2.2 x ≠ 0 := by
    by_contra hAllZero; push Not at hAllZero; obtain ⟨x, hx, hphi⟩ := hNeOne
    have hQx := eval_ne_zero_of_isCoprime_of_twoTermFun_eq_zero hCop hx (hAllZero x hx)
    exact hphi (by rw [phiParam_def, div_eq_iff hQx, one_mul]; exact sub_eq_zero.mp (hAllZero x hx))
  obtain ⟨q_rat, hq, hα, hβ, hf_p, hf_q, h1, h2, henc, hP0, hP1, hQ0, hQ1, hne⟩ :=
    analytic_to_rational hp hNeZero
  exact ⟨q_rat, hq, hα, hβ, hf_p, hf_q, h1.trans h2, henc, hP0, hP1, hQ0, hQ1, hne⟩

end Papers.arxiv_2409_01651
