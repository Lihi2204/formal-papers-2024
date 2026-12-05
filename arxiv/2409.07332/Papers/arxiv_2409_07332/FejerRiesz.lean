module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver O'Brien, Christoph Sünderhauf,
   "Quantum state preparation via piecewise QSVT", arXiv:2409.07332,
   https://arxiv.org/abs/2409.07332, DOI: https://doi.org/10.22331/q-2025-07-03-1786. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Fejér–Riesz Factorization via Cayley Transform

Unconditional formalization (under standard Lean axioms) of the real Fejér–Riesz spectral
factorization theorem used to establish indefinite-parity QSP phase-factor existence in
`Papers.arxiv_2409_07332.QSP`.

## Main definitions

* `Papers.arxiv_2409_07332.polyRev`:
  fixed-degree `m` reversal `∑_{j=0}^m P_{m-j} X^j` of a real polynomial `P`.
* `Papers.arxiv_2409_07332.symmLift`:
  symmetric Laurent lift `z^d * p(-(z + z⁻¹)/2)` of a degree-`≤ d` real polynomial `p`.

## Main results

* `Papers.arxiv_2409_07332.exists_real_fejer_riesz`:
  for any real polynomial `p` of degree `≤ d` with `|p(t)| ≤ 1` for all `t ∈ [-1, 1]`, there
  exists `Q : ℝ[X]` of degree `≤ 2d` satisfying
  `symmLift d p * polyRev (2 * d) (symmLift d p) + Q * polyRev (2 * d) Q = X ^ (2 * d)`.
-/

public section

namespace Papers.arxiv_2409_07332

open Polynomial

/-! ### Fixed-degree polynomial reversal -/

/-- Fixed-degree `m` reversal of a real polynomial `P`: `∑_{j=0}^m P_{m-j} X^j`. -/
public noncomputable def polyRev (m : ℕ) (P : ℝ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (m + 1), C (P.coeff (m - j)) * X ^ j

/-- Helper: coefficient of a finite sum of polynomials. -/
private theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff ℝ k) f s

/-- Helper: representation of `p : ℝ[X]` with `p.natDegree ≤ m` as `∑_{k=0}^m p_k X^k`. -/
private theorem poly_eq_sum_range {m : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ m) :
    P = ∑ j ∈ Finset.range (m + 1), C (P.coeff j) * X ^ j := by
  ext k
  rw [coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ m
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact ite_eq_right_iff.mpr (fun h ↦ (hjk h.symm).elim)
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [Finset.sum_eq_zero]
    · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega))
    · intro j hj
      rw [Finset.mem_range] at hj
      exact ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Coefficient formula for `polyRev m P`. -/
public theorem coeff_polyRev (m : ℕ) (P : ℝ[X]) (k : ℕ) :
    (polyRev m P).coeff k = if k ≤ m then P.coeff (m - k) else 0 := by
  unfold polyRev
  rw [coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ m
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim)]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      exact ite_eq_right_iff.mpr (fun h ↦ (hjk h.symm).elim)
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).elim
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    exact ite_eq_right_iff.mpr (fun h ↦ (hk (by omega)).elim)

/-- The degree of `polyRev m P` is at most `m`. -/
public theorem natDegree_polyRev_le (m : ℕ) (P : ℝ[X]) : (polyRev m P).natDegree ≤ m := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_polyRev]
  exact ite_eq_right_iff.mpr (fun h ↦ by omega)

/-- Reversing twice at degree `m ≥ P.natDegree` recovers `P`. -/
public theorem polyRev_polyRev {m : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ m) :
    polyRev m (polyRev m P) = P := by
  ext k
  rw [coeff_polyRev]
  by_cases hk : k ≤ m
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hk).elim), coeff_polyRev]
    have hsub : m - k ≤ m := Nat.sub_le m k
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hsub).elim), Nat.sub_sub_self hk]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega))).symm

/-- `polyRev m` distributes over addition. -/
public theorem polyRev_add (m : ℕ) (P Q : ℝ[X]) :
    polyRev m (P + Q) = polyRev m P + polyRev m Q := by
  ext k
  simp only [coeff_polyRev, coeff_add]
  split_ifs <;> ring

/-- `polyRev m` distributes over subtraction. -/
public theorem polyRev_sub (m : ℕ) (P Q : ℝ[X]) :
    polyRev m (P - Q) = polyRev m P - polyRev m Q := by
  ext k
  simp only [coeff_polyRev, coeff_sub]
  split_ifs <;> ring

/-- `polyRev m` commutes with scalar multiplication. -/
public theorem polyRev_C_mul (m : ℕ) (a : ℝ) (P : ℝ[X]) :
    polyRev m (C a * P) = C a * polyRev m P := by
  ext k
  simp only [coeff_polyRev, coeff_C_mul]
  split_ifs <;> ring

/-- Complex evaluation of `polyRev m P` at `z ≠ 0`: `(polyRev m P)(z) = z^m * P(z⁻¹)`. -/
public theorem aeval_polyRev {m : ℕ} {P : ℝ[X]} (hP : P.natDegree ≤ m) {z : ℂ} (hz : z ≠ 0) :
    (polyRev m P).aeval z = z ^ m * P.aeval z⁻¹ := by
  conv_rhs => rw [poly_eq_sum_range hP]
  unfold polyRev
  simp only [map_sum, map_mul, aeval_C, aeval_X_pow, Finset.mul_sum]
  have hrhs :
      (∑ j ∈ Finset.range (m + 1), z ^ m * ((algebraMap ℝ ℂ) (P.coeff j) * (z⁻¹) ^ j)) =
      ∑ j ∈ Finset.range (m + 1), (algebraMap ℝ ℂ) (P.coeff j) * z ^ (m - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : z ^ m * (z⁻¹) ^ j = z ^ (m - j) := by
      rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j hz), ← pow_add, Nat.sub_add_cancel hjm]
    calc z ^ m * ((algebraMap ℝ ℂ) (P.coeff j) * (z⁻¹) ^ j)
        = (algebraMap ℝ ℂ) (P.coeff j) * (z ^ m * (z⁻¹) ^ j) := by ring
      _ = (algebraMap ℝ ℂ) (P.coeff j) * z ^ (m - j) := by rw [hpow]
  rw [hrhs, ← Finset.sum_range_reflect (fun j ↦ (algebraMap ℝ ℂ) (P.coeff j) * z ^ (m - j))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 : m + 1 - 1 - j = m - j := by omega
  have h2 : m - (m - j) = j := Nat.sub_sub_self hjm
  rw [h1, h2]

/-! ### Cayley lift and symmetric Laurent lift -/

/-- Cayley lift of `p` of degree `≤ d`: `(1 + X^2)^d * p((X^2 - 1)/(1 + X^2))`. -/
private noncomputable def cayleyLift (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (p.coeff k) * (X ^ 2 - 1) ^ k * (1 + X ^ 2) ^ (d - k)

private theorem cayleyLift_comp_neg_X (d : ℕ) (p : ℝ[X]) :
    (cayleyLift d p).comp (-X) = cayleyLift d p := by
  unfold cayleyLift
  simp [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
    Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]

private theorem natDegree_cayleyLift_le (d : ℕ) (p : ℝ[X]) :
    (cayleyLift d p).natDegree ≤ 2 * d := by
  unfold cayleyLift
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ((X ^ 2 - 1 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
    calc k * (X ^ 2 - 1 : ℝ[X]).natDegree ≤ k * 2 := Nat.mul_le_mul_left k hdeg
      _ = 2 * k := mul_comm k 2
  have h2 : ((1 + X ^ 2 : ℝ[X]) ^ (d - k)).natDegree ≤ 2 * (d - k) := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have hdeg : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    calc (d - k) * (1 + X ^ 2 : ℝ[X]).natDegree ≤ (d - k) * 2 := Nat.mul_le_mul_left _ hdeg
      _ = 2 * (d - k) := mul_comm _ 2
  have h3 := Polynomial.natDegree_mul_le
    (p := C (p.coeff k) * (X ^ 2 - 1 : ℝ[X]) ^ k) (q := (1 + X ^ 2 : ℝ[X]) ^ (d - k))
  have h4 := Polynomial.natDegree_C_mul_le (p.coeff k) ((X ^ 2 - 1 : ℝ[X]) ^ k)
  omega

private theorem eval_cayleyLift {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) (s : ℝ) :
    (cayleyLift d p).eval s = (1 + s ^ 2) ^ d * p.eval ((s ^ 2 - 1) / (1 + s ^ 2)) := by
  have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
  conv_rhs => rw [poly_eq_sum_range hp]
  unfold cayleyLift
  have hsumL :
      (∑ k ∈ Finset.range (d + 1), C (p.coeff k) * (X ^ 2 - 1) ^ k * (1 + X ^ 2) ^ (d - k)).eval s
      = ∑ k ∈ Finset.range (d + 1),
          (C (p.coeff k) * (X ^ 2 - 1) ^ k * (1 + X ^ 2) ^ (d - k)).eval s :=
    map_sum (Polynomial.evalRingHom s) _ _
  have hsumR :
      (∑ k ∈ Finset.range (d + 1), C (p.coeff k) * X ^ k).eval ((s ^ 2 - 1) / (1 + s ^ 2)) =
      ∑ k ∈ Finset.range (d + 1),
        (C (p.coeff k) * X ^ k).eval ((s ^ 2 - 1) / (1 + s ^ 2)) :=
    map_sum (Polynomial.evalRingHom ((s ^ 2 - 1) / (1 + s ^ 2))) _ _
  rw [hsumL, hsumR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one]
  rw [div_pow]
  have hpow : (1 + s ^ 2) ^ d = (1 + s ^ 2) ^ k * (1 + s ^ 2) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkd]
  rw [hpow]
  field_simp [hpos.ne']

/-- Symmetric lift of `p` to a degree-`≤ 2d` polynomial in `z`:
`z^d * p(-(z + z⁻¹)/2) = ∑_{k=0}^d p_k (-(z^2 + 1)/2)^k z^{d - k}`. -/
public noncomputable def symmLift (d : ℕ) (p : ℝ[X]) : ℝ[X] :=
  ∑ k ∈ Finset.range (d + 1),
    C (p.coeff k * (-1 / 2 : ℝ) ^ k) * (X ^ 2 + 1) ^ k * X ^ (d - k)

/-- The degree of `symmLift d p` is at most `2 * d`. -/
public theorem natDegree_symmLift_le (d : ℕ) (p : ℝ[X]) :
    (symmLift d p).natDegree ≤ 2 * d := by
  unfold symmLift
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : ((X ^ 2 + 1 : ℝ[X]) ^ k).natDegree ≤ 2 * k := by
    refine le_trans Polynomial.natDegree_pow_le ?_
    have hdeg : (X ^ 2 + 1 : ℝ[X]).natDegree ≤ 2 :=
      le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
    calc k * (X ^ 2 + 1 : ℝ[X]).natDegree ≤ k * 2 := Nat.mul_le_mul_left k hdeg
      _ = 2 * k := mul_comm k 2
  have h2 : ((X : ℝ[X]) ^ (d - k)).natDegree ≤ d - k := by simp
  calc (C (p.coeff k * (-1 / 2 : ℝ) ^ k) * (X ^ 2 + 1) ^ k * X ^ (d - k)).natDegree
      ≤ (C (p.coeff k * (-1 / 2 : ℝ) ^ k) * (X ^ 2 + 1) ^ k).natDegree +
          ((X : ℝ[X]) ^ (d - k)).natDegree := Polynomial.natDegree_mul_le
    _ ≤ ((X ^ 2 + 1) ^ k).natDegree + ((X : ℝ[X]) ^ (d - k)).natDegree :=
        Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
    _ ≤ 2 * k + (d - k) := Nat.add_le_add h1 h2
    _ ≤ 2 * d := by omega

/-- Complex evaluation of `symmLift d p` at `z ≠ 0`: `(symmLift d p)(z) = z^d * p(-(z + z⁻¹)/2)`.
-/
public theorem aeval_symmLift {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    {z : ℂ} (hz : z ≠ 0) :
    (symmLift d p).aeval z = z ^ d * p.aeval (-(z + z⁻¹) / 2) := by
  conv_rhs => rw [poly_eq_sum_range hp]
  unfold symmLift
  simp only [map_sum, map_mul, map_pow, map_add, map_one, aeval_C, aeval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hterm : (-(z + z⁻¹) / 2) = (-1 / 2 : ℂ) * ((z ^ 2 + 1) * z⁻¹) := by
    field_simp [hz]
  rw [hterm, mul_pow, mul_pow, inv_pow]
  have hpow : z ^ d = z ^ k * z ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkd]
  rw [hpow]
  have hzk : z ^ k ≠ 0 := pow_ne_zero k hz
  push_cast
  field_simp [hzk]

/-- Two real polynomials agreeing at all `z : ℂ` with `z ≠ 0` and `z ≠ -1` are equal. -/
private theorem real_poly_eq_of_aeval_eq_on_ne {P Q : ℝ[X]}
    (h : ∀ z : ℂ, z ≠ 0 → z ≠ -1 → P.aeval z = Q.aeval z) : P = Q := by
  have hsub : (P.map (algebraMap ℝ ℂ) - Q.map (algebraMap ℝ ℂ)) = 0 := by
    by_contra hne
    have hmem : ∀ n : ℕ, ((n + 1 : ℕ) : ℂ) ∈
        (P.map (algebraMap ℝ ℂ) - Q.map (algebraMap ℝ ℂ)).roots := by
      intro n
      rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def, Polynomial.eval_sub,
        Polynomial.eval_map, Polynomial.eval_map]
      have hnz : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      have hnm1 : ((n + 1 : ℕ) : ℂ) ≠ -1 := by
        intro hc
        have := congrArg Complex.re hc
        simp only [Complex.natCast_re, Complex.neg_re, Complex.one_re] at this
        linarith [show (0 : ℝ) ≤ n by positivity]
      exact sub_eq_zero.mpr (h _ hnz hnm1)
    have hinj : Function.Injective (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) := fun a b hab ↦
      Nat.succ_injective (@Nat.cast_injective ℂ _ _ (a + 1) (b + 1) hab)
    exact Set.infinite_range_of_injective hinj
      ((P.map (algebraMap ℝ ℂ) - Q.map (algebraMap ℝ ℂ)).roots.toFinset.finite_toSet.subset (by
        rintro _ ⟨n, rfl⟩
        exact Multiset.mem_toFinset.mpr (hmem n)))
  exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (sub_eq_zero.mp hsub)

/-- `symmLift d p` is self-reciprocal of degree `2 * d`. -/
public theorem polyRev_symmLift {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d) :
    polyRev (2 * d) (symmLift d p) = symmLift d p := by
  apply real_poly_eq_of_aeval_eq_on_ne
  intro z hz _
  rw [aeval_polyRev (natDegree_symmLift_le d p) hz,
    aeval_symmLift hp (inv_ne_zero hz), aeval_symmLift hp hz, inv_inv, add_comm z⁻¹ z]
  have hpow : z ^ (2 * d) * (z⁻¹) ^ d = z ^ d := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero d hz), ← pow_add, two_mul]
  rw [← mul_assoc, hpow]

/-! ### Elementary Fejér–Riesz factors and even nonnegative polynomial factorization -/

/-- Real Fejér–Riesz factor for a single symmetric quadratic `X^2 + C u` (`u ≥ 0`). -/
private noncomputable def fejerFactorZero (u : ℝ) : ℝ[X] :=
  C ((Real.sqrt u + 1) / 2) * X + C ((Real.sqrt u - 1) / 2)

/-- Real Fejér–Riesz factor for a mirrored pair `((X - r)^2 + v) * ((X + r)^2 + v)` (`v ≥ 0`). -/
private noncomputable def fejerFactorPair (r v : ℝ) : ℝ[X] :=
  C (1 / 4 : ℝ) * (-(X - 1) ^ 2 - C (r ^ 2 + v) * (X + 1) ^ 2 +
    C (2 * Real.sqrt v) * (X ^ 2 - 1))

private theorem natDegree_fejerFactorZero_le (u : ℝ) : (fejerFactorZero u).natDegree ≤ 1 := by
  unfold fejerFactorZero
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · simp

private theorem natDegree_fejerFactorPair_le (r v : ℝ) : (fejerFactorPair r v).natDegree ≤ 2 := by
  unfold fejerFactorPair
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
  · refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · rw [Polynomial.natDegree_neg]
      refine le_trans Polynomial.natDegree_pow_le ?_
      have : (X - 1 : ℝ[X]).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))
      omega
    · refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans Polynomial.natDegree_pow_le ?_)
      have : (X + 1 : ℝ[X]).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      omega
  · refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le (by simp) (by simp))

private theorem fejerFactorZero_identity {u : ℝ} (hu : 0 ≤ u) {z : ℂ} (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) :
    (fejerFactorZero u).aeval z * (fejerFactorZero u).aeval z⁻¹ =
      (X ^ 2 + C u : ℝ[X]).aeval (-Complex.I * ((z - 1) / (z + 1))) /
        (1 + (-Complex.I * ((z - 1) / (z + 1))) ^ 2) := by
  have hsqrt_sq : (Real.sqrt u : ℂ) ^ 2 = (u : ℂ) := by exact_mod_cast Real.sq_sqrt hu
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  have hdenom : 1 + (-Complex.I * ((z - 1) / (z + 1))) ^ 2 = 4 * z / (z + 1) ^ 2 := by
    rw [mul_pow, neg_sq, hi, div_pow]
    field_simp [hz1]; ring
  rw [hdenom]
  unfold fejerFactorZero
  simp only [map_add, map_mul, map_pow, aeval_C, aeval_X, Complex.coe_algebraMap]
  rw [mul_pow, neg_sq, hi, div_pow]
  have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  field_simp [hz, hz1, h4z]
  push_cast
  linear_combination (z + 1) ^ 2 * hsqrt_sq

private theorem fejerFactorPair_identity (r : ℝ) {v : ℝ} (hv : 0 ≤ v) {z : ℂ} (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) :
    (fejerFactorPair r v).aeval z * (fejerFactorPair r v).aeval z⁻¹ =
      (((X - C r) ^ 2 + C v) * ((X + C r) ^ 2 + C v) : ℝ[X]).aeval
          (-Complex.I * ((z - 1) / (z + 1))) /
        (1 + (-Complex.I * ((z - 1) / (z + 1))) ^ 2) ^ 2 := by
  have hsqrt_sq : (Real.sqrt v : ℂ) ^ 2 = (v : ℂ) := by exact_mod_cast Real.sq_sqrt hv
  have hi : Complex.I ^ 2 = -1 := Complex.I_sq
  set s : ℂ := -Complex.I * ((z - 1) / (z + 1))
  have hs2 : s ^ 2 = -((z - 1) / (z + 1)) ^ 2 := by
    simp only [s, mul_pow, neg_sq, hi]; ring
  have hdenom : 1 + s ^ 2 = 4 * z / (z + 1) ^ 2 := by
    rw [hs2, div_pow]; field_simp [hz1]; ring
  have hnum : (((X - C r) ^ 2 + C v) * ((X + C r) ^ 2 + C v) : ℝ[X]).aeval s =
      (s ^ 2 + (r : ℂ) ^ 2 + (v : ℂ)) ^ 2 - 4 * (r : ℂ) ^ 2 * s ^ 2 := by
    simp only [map_mul, map_add, map_sub, map_pow, aeval_X, aeval_C, Complex.coe_algebraMap]
    ring
  rw [hnum, hdenom, hs2]
  unfold fejerFactorPair
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, aeval_C, aeval_X,
    Complex.coe_algebraMap]
  have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz
  push_cast
  field_simp [hz, hz1, h4z]
  linear_combination -4 * (z - 1) ^ 2 * (z + 1) ^ 2 * hsqrt_sq

private theorem natDegree_monic_quad (b c : ℝ) :
    (X ^ 2 + C b * X + C c : ℝ[X]).natDegree = 2 := by
  compute_degree!

private theorem monic_quad (b c : ℝ) : (X ^ 2 + C b * X + C c : ℝ[X]).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_monic_quad]
  simp [coeff_X_pow]

/-- If a real polynomial `P ≥ 0` on `ℝ` vanishes at `r`, then `(X - C r)^2 ∣ P`. -/
private theorem sq_X_sub_C_dvd_of_nonneg {P : ℝ[X]} (hnn : ∀ s : ℝ, 0 ≤ P.eval s) {r : ℝ}
    (hr : P.eval r = 0) : (X - C r) ^ 2 ∣ P := by
  obtain ⟨H, hH⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  have hHr : H.eval r = 0 := by
    by_contra hne
    have hcont : Continuous fun s ↦ H.eval s := H.continuous
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hev : ∀ᶠ s in nhds r, H.eval s < 0 := hcont.continuousAt.eventually (gt_mem_nhds hneg)
      rcases (Metric.eventually_nhds_iff.mp hev) with ⟨δ, hδpos, hδ⟩
      have h1 := hδ (y := r + δ / 2) (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδpos)]
        linarith)
      have h2 := hnn (r + δ / 2)
      rw [hH, eval_mul, eval_sub, eval_X, eval_C] at h2
      nlinarith
    · have hev : ∀ᶠ s in nhds r, 0 < H.eval s := hcont.continuousAt.eventually (lt_mem_nhds hpos)
      rcases (Metric.eventually_nhds_iff.mp hev) with ⟨δ, hδpos, hδ⟩
      have h1 := hδ (y := r - δ / 2) (by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδpos)]
        linarith)
      have h2 := hnn (r - δ / 2)
      rw [hH, eval_mul, eval_sub, eval_X, eval_C] at h2
      nlinarith
  obtain ⟨K, hK⟩ := Polynomial.dvd_iff_isRoot.mpr hHr
  refine ⟨K, ?_⟩
  rw [hH, hK]; ring

/-- If `P = (X - C r)^2 * Q` and `P ≥ 0` on `ℝ`, then `Q ≥ 0` on `ℝ`. -/
private theorem nonneg_of_mul_sq_nonneg {P Q : ℝ[X]} {r : ℝ} (hP : P = (X - C r) ^ 2 * Q)
    (hnn : ∀ s : ℝ, 0 ≤ P.eval s) : ∀ s : ℝ, 0 ≤ Q.eval s := by
  intro s
  by_cases hs : s = r
  · subst hs
    have hseq : Filter.Tendsto (fun n : ℕ ↦ Q.eval (s + (1 : ℝ) / (n + 1))) Filter.atTop
        (nhds (Q.eval s)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ s + (1 : ℝ) / (n + 1)) Filter.atTop (nhds (s + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      rw [add_zero] at h1
      exact Q.continuous.continuousAt.tendsto.comp h1
    refine ge_of_tendsto hseq (Filter.Eventually.of_forall fun n ↦ ?_)
    have hpos : (0 : ℝ) < ((1 : ℝ) / (n + 1)) ^ 2 := by positivity
    have h2 := hnn (s + (1 : ℝ) / (n + 1))
    rw [hP, eval_mul, eval_pow, eval_sub, eval_X, eval_C, add_sub_cancel_left] at h2
    exact nonneg_of_mul_nonneg_right h2 hpos
  · have hpos : (0 : ℝ) < (s - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs)
    have h2 := hnn s
    rw [hP, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h2
    exact nonneg_of_mul_nonneg_right h2 hpos

/-- If a real polynomial `P` vanishes at a non-real complex root `z` (`z.im ≠ 0`), then
`((X - C z.re)^2 + C (z.im^2)) ∣ P` in `ℝ[X]`. -/
private theorem quad_dvd_of_complex_root {P : ℝ[X]} {z : ℂ} (hz : P.aeval z = 0)
    (him : z.im ≠ 0) : ((X - C z.re) ^ 2 + C (z.im ^ 2) : ℝ[X]) ∣ P := by
  let q : ℝ[X] := (X - C z.re) ^ 2 + C (z.im ^ 2)
  have hq_form : q = X ^ 2 + C (-2 * z.re) * X + C (z.re ^ 2 + z.im ^ 2) := by
    simp only [q, map_add, map_mul, map_neg, map_ofNat, map_pow]; ring
  have hq_mon : q.Monic := hq_form ▸ monic_quad (-2 * z.re) (z.re ^ 2 + z.im ^ 2)
  have hq_deg : q.natDegree = 2 := hq_form ▸ natDegree_monic_quad (-2 * z.re) (z.re ^ 2 + z.im ^ 2)
  have hq_z : q.aeval z = 0 := by
    simp only [q, map_add, map_pow, map_sub, aeval_X, aeval_C, Complex.coe_algebraMap]
    apply Complex.ext <;> simp [sq]
  have hrem := Polynomial.modByMonic_add_div P q
  set r := P %ₘ q
  have hr_deg : r.natDegree < q.natDegree ∨ r = 0 := by
    by_cases hr0 : r = 0
    · exact Or.inr hr0
    · exact Or.inl (Polynomial.natDegree_modByMonic_lt P hq_mon (by
        intro hq1; rw [hq1] at hq_deg; simp at hq_deg))
  have hr_z : r.aeval z = 0 := by
    have := congrArg (Polynomial.aeval z) hrem
    rw [map_add, map_mul, hq_z, zero_mul, add_zero] at this
    rw [this, hz]
  have hr_eq : r = C (r.coeff 1) * X + C (r.coeff 0) := by
    have hle : r.natDegree ≤ 1 := by
      rcases hr_deg with hlt | hr0
      · omega
      · simp [hr0]
    ext k
    rcases k with _ | _ | m
    · simp
    · simp
    · simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
      have h1 : r.coeff (m + 2) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [h1]
  have hr_im : r.coeff 1 * z.im = 0 := by
    rw [hr_eq] at hr_z
    simp only [map_add, map_mul, aeval_C, aeval_X, Complex.coe_algebraMap] at hr_z
    have := congrArg Complex.im hr_z
    simpa using this
  have hc1 : r.coeff 1 = 0 := (mul_eq_zero.mp hr_im).resolve_right him
  have hc0 : r.coeff 0 = 0 := by
    rw [hr_eq, hc1, map_zero, zero_mul, zero_add] at hr_z
    simp only [aeval_C, Complex.coe_algebraMap] at hr_z
    exact Complex.ofReal_eq_zero.mp hr_z
  have hr0 : r = 0 := by rw [hr_eq, hc1, hc0]; simp
  exact ⟨P /ₘ q, by rw [hr0, zero_add] at hrem; exact hrem.symm⟩

/-- Every monic, even, globally nonnegative real polynomial `P` factors into symmetric quadratics
`X^2 + C u` (`u ≥ 0`) and mirrored pairs `((X - C r)^2 + C v) * ((X + C r)^2 + C v)` (`v ≥ 0`),
giving an explicit Cayley-dual real Fejér–Riesz factor `R` with `R.natDegree ≤ P.natDegree / 2`.
-/
private theorem exists_even_nonneg_fejer_factor :
    ∀ n : ℕ, ∀ P : ℝ[X], P.natDegree = n → P.Monic → P.comp (-X) = P →
      (∀ s : ℝ, 0 ≤ P.eval s) →
      ∃ (k : ℕ) (R : ℝ[X]), 2 * k = n ∧ R.natDegree ≤ k ∧
        ∀ z : ℂ, z ≠ 0 → z + 1 ≠ 0 →
          R.aeval z * R.aeval z⁻¹ =
            P.aeval (-Complex.I * ((z - 1) / (z + 1))) /
              (1 + (-Complex.I * ((z - 1) / (z + 1))) ^ 2) ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro P hnd hmon heven hnn
    rcases eq_or_ne n 0 with rfl | hn0
    · rcases Polynomial.natDegree_eq_zero.mp hnd with ⟨c, hc⟩
      have hlc : c = 1 := by simpa [← hc] using hmon.leadingCoeff
      have hP1 : P = 1 := by rw [← hc, hlc, map_one]
      exact ⟨0, 1, rfl, by simp, fun z _ _ ↦ by simp [hP1]⟩
    · have hdeg_pos : 0 < (P.map (algebraMap ℝ ℂ)).natDegree := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hnd]
        exact Nat.pos_of_ne_zero hn0
      have hdeg_c_ne : (P.map (algebraMap ℝ ℂ)).degree ≠ 0 := by
        intro h0
        have := Polynomial.natDegree_eq_of_degree_eq_some (n := 0) h0
        omega
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℝ ℂ)) hdeg_c_ne
      rw [Polynomial.IsRoot.def, Polynomial.eval_map] at hz
      have haeval_z : P.aeval z = 0 := hz
      by_cases him : z.im = 0
      · -- Real root `r = z.re`
        set r : ℝ := z.re
        have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [him])
        have hPr : P.eval r = 0 := by
          rw [hz_eq] at haeval_z
          have h1 : P.aeval (algebraMap ℝ ℂ r) = algebraMap ℝ ℂ (P.eval r) :=
            Polynomial.aeval_algebraMap_apply ℂ r P
          rw [Complex.coe_algebraMap] at h1
          rw [haeval_z] at h1
          exact Complex.ofReal_eq_zero.mp h1.symm
        obtain ⟨Q, hQ⟩ := sq_X_sub_C_dvd_of_nonneg hnn hPr
        by_cases hr0 : r = 0
        · -- `r = 0`: `X^2 ∣ P`
          have hX2 : ((X - C r) ^ 2 : ℝ[X]) = X ^ 2 := by simp [hr0]
          rw [hX2] at hQ
          have hX2_mon : (X ^ 2 : ℝ[X]).Monic := Polynomial.monic_X_pow 2
          have hQ_mon : Q.Monic := hX2_mon.of_mul_monic_left (hQ ▸ hmon)
          have hQ_nn : ∀ s : ℝ, 0 ≤ Q.eval s := nonneg_of_mul_sq_nonneg (by rwa [hX2]) hnn
          have hQ_even : Q.comp (-X) = Q := by
            have h1 : (X ^ 2 : ℝ[X]) * Q.comp (-X) = X ^ 2 * Q := by
              calc (X ^ 2 : ℝ[X]) * Q.comp (-X)
                  = (X ^ 2 * Q).comp (-X) := by
                    simp [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp]
                _ = P.comp (-X) := by rw [← hQ]
                _ = P := heven
                _ = X ^ 2 * Q := hQ
            exact mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) h1
          have hQ_deg : Q.natDegree + 2 = n := by
            have h1 := Polynomial.natDegree_mul (pow_ne_zero 2 Polynomial.X_ne_zero) hQ_mon.ne_zero
            rw [← hQ, hnd, Polynomial.natDegree_X_pow] at h1
            omega
          obtain ⟨k', R', hk', hR'deg, hR'id⟩ :=
            ih Q.natDegree (by omega) Q rfl hQ_mon hQ_even hQ_nn
          refine ⟨k' + 1, fejerFactorZero 0 * R', by omega, ?_, ?_⟩
          · have h1 := Polynomial.natDegree_mul_le (p := fejerFactorZero 0) (q := R')
            have h2 := natDegree_fejerFactorZero_le 0
            omega
          · intro w hw hw1
            rw [map_mul, map_mul, hQ, map_mul]
            have hfac := fejerFactorZero_identity (u := 0) le_rfl hw hw1
            have hfac0 : (X ^ 2 + C (0 : ℝ) : ℝ[X]) = X ^ 2 := by simp
            rw [hfac0] at hfac
            calc (fejerFactorZero 0).aeval w * R'.aeval w *
                  ((fejerFactorZero 0).aeval w⁻¹ * R'.aeval w⁻¹)
                = ((fejerFactorZero 0).aeval w * (fejerFactorZero 0).aeval w⁻¹) *
                  (R'.aeval w * R'.aeval w⁻¹) := by ring
              _ = ((X ^ 2 : ℝ[X]).aeval (-Complex.I * ((w - 1) / (w + 1))) /
                    (1 + (-Complex.I * ((w - 1) / (w + 1))) ^ 2)) *
                  (Q.aeval (-Complex.I * ((w - 1) / (w + 1))) /
                    (1 + (-Complex.I * ((w - 1) / (w + 1))) ^ 2) ^ k') := by
                  rw [hfac, hR'id w hw hw1]
              _ = _ := by rw [div_mul_div_comm, ← pow_succ']
        · -- `r ≠ 0`: both `(X - r)^2` and `(X + r)^2` divide `P`
          have hQ_nn : ∀ s : ℝ, 0 ≤ Q.eval s := nonneg_of_mul_sq_nonneg hQ hnn
          have hPnr : P.eval (-r) = 0 := by
            have := congrArg (Polynomial.eval r) heven
            simpa [Polynomial.eval_comp, hPr] using this
          have hQnr : Q.eval (-r) = 0 := by
            rw [hQ, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hPnr
            have hne : (-r - r) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h ↦ hr0 (by linarith))
            exact (mul_eq_zero.mp hPnr).resolve_left hne
          obtain ⟨Q', hQ'⟩ := sq_X_sub_C_dvd_of_nonneg hQ_nn hQnr
          have hplus : (X - C (-r) : ℝ[X]) = X + C r := by simp [sub_neg_eq_add]
          rw [hplus] at hQ'
          have hP_eq : P = ((X - C r) ^ 2 * (X + C r) ^ 2) * Q' := by rw [hQ, hQ']; ring
          have hfac_mon : ((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]).Monic :=
            ((Polynomial.monic_X_sub_C r).pow 2).mul ((Polynomial.monic_X_add_C r).pow 2)
          have hQ'_mon : Q'.Monic := hfac_mon.of_mul_monic_left (hP_eq ▸ hmon)
          have hQ'_nn : ∀ s : ℝ, 0 ≤ Q'.eval s :=
            nonneg_of_mul_sq_nonneg (by rwa [hplus]) hQ_nn
          have hfac_even : ((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]).comp (-X) =
              (X - C r) ^ 2 * (X + C r) ^ 2 := by
            simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp,
              Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
            ring
          have hQ'_even : Q'.comp (-X) = Q' := by
            have h1 : ((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]) * Q'.comp (-X) =
                ((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]) * Q' := by
              calc ((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]) * Q'.comp (-X)
                  = (((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]) * Q').comp (-X) := by
                    rw [Polynomial.mul_comp, hfac_even]
                _ = P.comp (-X) := by rw [← hP_eq]
                _ = P := heven
                _ = ((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]) * Q' := hP_eq
            exact mul_left_cancel₀ hfac_mon.ne_zero h1
          have hfac_deg : ((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]).natDegree = 4 := by
            have h1 : (X - C r : ℝ[X]).Monic := Polynomial.monic_X_sub_C r
            have h2 : (X + C r : ℝ[X]).Monic := Polynomial.monic_X_add_C r
            rw [Polynomial.natDegree_mul (h1.pow 2).ne_zero (h2.pow 2).ne_zero,
              h1.natDegree_pow, h2.natDegree_pow, Polynomial.natDegree_X_sub_C,
              Polynomial.natDegree_X_add_C]
          have hQ'_deg : Q'.natDegree + 4 = n := by
            have h1 := Polynomial.natDegree_mul hfac_mon.ne_zero hQ'_mon.ne_zero
            rw [← hP_eq, hnd, hfac_deg] at h1
            omega
          obtain ⟨k', R', hk', hR'deg, hR'id⟩ :=
            ih Q'.natDegree (by omega) Q' rfl hQ'_mon hQ'_even hQ'_nn
          refine ⟨k' + 2, fejerFactorPair r 0 * R', by omega, ?_, ?_⟩
          · have h1 := Polynomial.natDegree_mul_le (p := fejerFactorPair r 0) (q := R')
            have h2 := natDegree_fejerFactorPair_le r 0
            omega
          · intro w hw hw1
            rw [map_mul, map_mul, hP_eq, map_mul]
            have hfac := fejerFactorPair_identity r (v := 0) le_rfl hw hw1
            have hfac0 :
                (((X - C r) ^ 2 + C (0 : ℝ)) * ((X + C r) ^ 2 + C (0 : ℝ)) : ℝ[X]) =
                (X - C r) ^ 2 * (X + C r) ^ 2 := by simp
            rw [hfac0] at hfac
            calc (fejerFactorPair r 0).aeval w * R'.aeval w *
                  ((fejerFactorPair r 0).aeval w⁻¹ * R'.aeval w⁻¹)
                = ((fejerFactorPair r 0).aeval w * (fejerFactorPair r 0).aeval w⁻¹) *
                  (R'.aeval w * R'.aeval w⁻¹) := by ring
              _ = (((X - C r) ^ 2 * (X + C r) ^ 2 : ℝ[X]).aeval
                    (-Complex.I * ((w - 1) / (w + 1))) /
                    (1 + (-Complex.I * ((w - 1) / (w + 1))) ^ 2) ^ 2) *
                  (Q'.aeval (-Complex.I * ((w - 1) / (w + 1))) /
                    (1 + (-Complex.I * ((w - 1) / (w + 1))) ^ 2) ^ k') := by
                  rw [hfac, hR'id w hw hw1]
              _ = _ := by rw [div_mul_div_comm, ← pow_add, add_comm 2 k']
      · -- Non-real root `z` (`z.im ≠ 0`)
        set r : ℝ := z.re
        set v : ℝ := z.im ^ 2
        have hv_pos : 0 < v := sq_pos_of_ne_zero him
        let q : ℝ[X] := (X - C r) ^ 2 + C v
        have hq_form : q = X ^ 2 + C (-2 * r) * X + C (r ^ 2 + v) := by
          simp only [q, map_add, map_mul, map_neg, map_ofNat, map_pow]; ring
        have hq_mon : q.Monic := hq_form ▸ monic_quad (-2 * r) (r ^ 2 + v)
        have hq_deg : q.natDegree = 2 := hq_form ▸ natDegree_monic_quad (-2 * r) (r ^ 2 + v)
        have hq_pos : ∀ s : ℝ, 0 < q.eval s := fun s ↦ by
          simp only [q, eval_add, eval_pow, eval_sub, eval_X, eval_C]
          nlinarith [sq_nonneg (s - r)]
        obtain ⟨Q, hQ⟩ := quad_dvd_of_complex_root haeval_z him
        have hQ_nn : ∀ s : ℝ, 0 ≤ Q.eval s := fun s ↦ by
          have h1 := hnn s
          rw [hQ, eval_mul] at h1
          exact nonneg_of_mul_nonneg_right h1 (hq_pos s)
        by_cases hr0 : r = 0
        · -- `r = 0`: `q = X^2 + C v` is even
          have hq_eq : q = X ^ 2 + C v := by simp [q, hr0]
          have hQ_mon : Q.Monic := hq_mon.of_mul_monic_left (hQ ▸ hmon)
          have hq_even : q.comp (-X) = q := by
            rw [hq_eq]; simp [Polynomial.add_comp, Polynomial.pow_comp, Polynomial.X_comp]
          have hQ_even : Q.comp (-X) = Q := by
            have h1 : q * Q.comp (-X) = q * Q := by
              calc q * Q.comp (-X) = (q * Q).comp (-X) := by rw [Polynomial.mul_comp, hq_even]
                _ = P.comp (-X) := by rw [← hQ]
                _ = P := heven
                _ = q * Q := hQ
            exact mul_left_cancel₀ hq_mon.ne_zero h1
          have hQ_deg : Q.natDegree + 2 = n := by
            have h1 := Polynomial.natDegree_mul hq_mon.ne_zero hQ_mon.ne_zero
            rw [← hQ, hnd, hq_deg] at h1
            omega
          obtain ⟨k', R', hk', hR'deg, hR'id⟩ :=
            ih Q.natDegree (by omega) Q rfl hQ_mon hQ_even hQ_nn
          refine ⟨k' + 1, fejerFactorZero v * R', by omega, ?_, ?_⟩
          · have h1 := Polynomial.natDegree_mul_le (p := fejerFactorZero v) (q := R')
            have h2 := natDegree_fejerFactorZero_le v
            omega
          · intro w hw hw1
            have hQ' : P = q * Q := hQ
            rw [map_mul, map_mul, hQ', map_mul, hq_eq]
            calc (fejerFactorZero v).aeval w * R'.aeval w *
                  ((fejerFactorZero v).aeval w⁻¹ * R'.aeval w⁻¹)
                = ((fejerFactorZero v).aeval w * (fejerFactorZero v).aeval w⁻¹) *
                  (R'.aeval w * R'.aeval w⁻¹) := by ring
              _ = ((X ^ 2 + C v : ℝ[X]).aeval (-Complex.I * ((w - 1) / (w + 1))) /
                    (1 + (-Complex.I * ((w - 1) / (w + 1))) ^ 2)) *
                  (Q.aeval (-Complex.I * ((w - 1) / (w + 1))) /
                    (1 + (-Complex.I * ((w - 1) / (w + 1))) ^ 2) ^ k') := by
                  rw [fejerFactorZero_identity hv_pos.le hw hw1, hR'id w hw hw1]
              _ = _ := by rw [div_mul_div_comm, ← pow_succ']
        · -- `r ≠ 0`: `-z` is a root of `P` and NOT a root of `q`, so `q(-X) ∣ Q`
          have hPnz : P.aeval (-z) = 0 := by
            have := congrArg (Polynomial.aeval z) heven
            simpa [Polynomial.aeval_comp, haeval_z] using this
          have hqnz : q.aeval (-z) ≠ 0 := by
            intro h0
            simp only [q, map_add, map_pow, map_sub, aeval_X, aeval_C,
              Complex.coe_algebraMap] at h0
            have him0 := congrArg Complex.im h0
            have hre : (-z - (r : ℂ)).re = -2 * r := by simp [r]; ring
            have himz : (-z - (r : ℂ)).im = -z.im := by simp
            simp only [sq, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.zero_im,
              add_zero, hre, himz] at him0
            have hprod : 4 * r * z.im = 0 := by linarith
            rcases mul_eq_zero.mp hprod with h4r | hzim
            · exact hr0 (by linarith)
            · exact him hzim
          have hQnz : Q.aeval (-z) = 0 := by
            rw [hQ, map_mul] at hPnz
            exact (mul_eq_zero.mp hPnz).resolve_left hqnz
          have hnz_im : (-z).im ≠ 0 := by simp [him]
          obtain ⟨Q', hQ'⟩ := quad_dvd_of_complex_root hQnz hnz_im
          let qm : ℝ[X] := (X + C r) ^ 2 + C v
          have hqm_eq : ((X - C (-z).re) ^ 2 + C ((-z).im ^ 2) : ℝ[X]) = qm := by
            simp [qm, r, v, sub_neg_eq_add]
          rw [hqm_eq] at hQ'
          have hP_eq : P = (q * qm) * Q' := by rw [hQ, hQ']; ring
          have hqm_form : qm = X ^ 2 + C (2 * r) * X + C (r ^ 2 + v) := by
            simp only [qm, map_add, map_mul, map_ofNat, map_pow]; ring
          have hqm_mon : qm.Monic := hqm_form ▸ monic_quad (2 * r) (r ^ 2 + v)
          have hqm_deg : qm.natDegree = 2 := hqm_form ▸ natDegree_monic_quad (2 * r) (r ^ 2 + v)
          have hfac_mon : (q * qm).Monic := hq_mon.mul hqm_mon
          have hQ'_mon : Q'.Monic := hfac_mon.of_mul_monic_left (hP_eq ▸ hmon)
          have hqm_pos : ∀ s : ℝ, 0 < qm.eval s := fun s ↦ by
            simp only [qm, eval_add, eval_pow, eval_add, eval_X, eval_C]
            nlinarith [sq_nonneg (s + r)]
          have hQ'_nn : ∀ s : ℝ, 0 ≤ Q'.eval s := fun s ↦ by
            have h1 := hQ_nn s
            rw [hQ', eval_mul] at h1
            exact nonneg_of_mul_nonneg_right h1 (hqm_pos s)
          have hfac_even : (q * qm).comp (-X) = q * qm := by
            simp only [q, qm, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.pow_comp,
              Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
            ring
          have hQ'_even : Q'.comp (-X) = Q' := by
            have h1 : (q * qm) * Q'.comp (-X) = (q * qm) * Q' := by
              calc (q * qm) * Q'.comp (-X) = ((q * qm) * Q').comp (-X) := by
                    rw [Polynomial.mul_comp, hfac_even]
                _ = P.comp (-X) := by rw [← hP_eq]
                _ = P := heven
                _ = (q * qm) * Q' := hP_eq
            exact mul_left_cancel₀ hfac_mon.ne_zero h1
          have hfac_deg : (q * qm).natDegree = 4 := by
            rw [Polynomial.natDegree_mul hq_mon.ne_zero hqm_mon.ne_zero, hq_deg, hqm_deg]
          have hQ'_deg : Q'.natDegree + 4 = n := by
            have h1 := Polynomial.natDegree_mul hfac_mon.ne_zero hQ'_mon.ne_zero
            rw [← hP_eq, hnd, hfac_deg] at h1
            omega
          obtain ⟨k', R', hk', hR'deg, hR'id⟩ :=
            ih Q'.natDegree (by omega) Q' rfl hQ'_mon hQ'_even hQ'_nn
          refine ⟨k' + 2, fejerFactorPair r v * R', by omega, ?_, ?_⟩
          · have h1 := Polynomial.natDegree_mul_le (p := fejerFactorPair r v) (q := R')
            have h2 := natDegree_fejerFactorPair_le r v
            omega
          · intro w hw hw1
            rw [map_mul, map_mul, hP_eq, map_mul]
            calc (fejerFactorPair r v).aeval w * R'.aeval w *
                  ((fejerFactorPair r v).aeval w⁻¹ * R'.aeval w⁻¹)
                = ((fejerFactorPair r v).aeval w * (fejerFactorPair r v).aeval w⁻¹) *
                  (R'.aeval w * R'.aeval w⁻¹) := by ring
              _ = ((q * qm).aeval (-Complex.I * ((w - 1) / (w + 1))) /
                    (1 + (-Complex.I * ((w - 1) / (w + 1))) ^ 2) ^ 2) *
                  (Q'.aeval (-Complex.I * ((w - 1) / (w + 1))) /
                    (1 + (-Complex.I * ((w - 1) / (w + 1))) ^ 2) ^ k') := by
                  rw [fejerFactorPair_identity r hv_pos.le hw hw1, hR'id w hw hw1]
              _ = _ := by rw [div_mul_div_comm, ← pow_add, add_comm 2 k']

/-- Leading coefficient of a nonzero globally nonnegative real polynomial is strictly positive. -/
private theorem leadingCoeff_pos_of_nonneg {P : ℝ[X]} (hP : P ≠ 0)
    (hnn : ∀ s : ℝ, 0 ≤ P.eval s) : 0 < P.leadingCoeff := by
  by_contra hle
  push Not at hle
  have hlt : P.leadingCoeff < 0 := lt_of_le_of_ne hle (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hneg_lc : 0 < (-P).leadingCoeff := by rw [Polynomial.leadingCoeff_neg]; linarith
  by_cases hd : P.natDegree = 0
  · have hPe := Polynomial.eq_C_of_natDegree_eq_zero hd
    have hc := hnn 0
    rw [hPe, eval_C] at hc
    have hlc : P.leadingCoeff = P.coeff 0 := by rw [Polynomial.leadingCoeff, hd]
    linarith
  · have hneg_deg : 0 < (-P).natDegree := by
      rw [Polynomial.natDegree_neg]; exact Nat.pos_of_ne_zero hd
    have htend : Filter.Tendsto (fun s : ℝ ↦ (-P).eval s) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := -P) (by
        rw [Polynomial.degree_eq_natDegree (neg_ne_zero.mpr hP)]
        exact_mod_cast hneg_deg) hneg_lc.le
    have hev : ∀ᶠ s : ℝ in Filter.atTop, (1 : ℝ) ≤ (-P).eval s :=
      htend (Filter.Ici_mem_atTop 1)
    rcases Filter.eventually_atTop.mp hev with ⟨M, hM⟩
    have h1 := hM M le_rfl
    rw [eval_neg] at h1
    linarith [hnn M]

/-- **Real Fejér–Riesz theorem** for bounded real polynomials on `[-1, 1]`:
given `p : ℝ[X]` with `p.natDegree ≤ d` and `|p(t)| ≤ 1` for all `t ∈ [-1, 1]`, there exists
`Q : ℝ[X]` with `Q.natDegree ≤ 2 * d` satisfying the algebraic identity
`symmLift d p * polyRev (2 * d) (symmLift d p) + Q * polyRev (2 * d) Q = X ^ (2 * d)`. -/
public theorem exists_real_fejer_riesz {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hbnd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |p.eval t| ≤ 1) :
    ∃ Q : ℝ[X], Q.natDegree ≤ 2 * d ∧
      symmLift d p * polyRev (2 * d) (symmLift d p) + Q * polyRev (2 * d) Q = X ^ (2 * d) := by
  let G : ℝ[X] := (1 + X ^ 2) ^ (2 * d) - (cayleyLift d p) ^ 2
  have hG_even : G.comp (-X) = G := by
    simp only [G, Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.add_comp,
      Polynomial.one_comp, Polynomial.X_comp, neg_sq, cayleyLift_comp_neg_X]
  have hG_deg : G.natDegree ≤ 4 * d := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · refine le_trans Polynomial.natDegree_pow_le ?_
      have hdeg : (1 + X ^ 2 : ℝ[X]).natDegree ≤ 2 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp))
      calc (2 * d) * (1 + X ^ 2 : ℝ[X]).natDegree ≤ (2 * d) * 2 := Nat.mul_le_mul_left _ hdeg
        _ = 4 * d := by ring
    · refine le_trans Polynomial.natDegree_pow_le ?_
      have hcl := natDegree_cayleyLift_le d p
      omega
  have hG_nonneg : ∀ s : ℝ, 0 ≤ G.eval s := by
    intro s
    simp only [G, eval_sub, eval_pow, eval_add, eval_one, eval_X, eval_cayleyLift hp s]
    have hpos : (0 : ℝ) < 1 + s ^ 2 := by positivity
    have ht_mem : (s ^ 2 - 1) / (1 + s ^ 2) ∈ Set.Icc (-1 : ℝ) 1 := by
      constructor
      · rw [le_div_iff₀ hpos]; nlinarith [sq_nonneg s]
      · rw [div_le_iff₀ hpos]; nlinarith [sq_nonneg s]
    have hp1 : |p.eval ((s ^ 2 - 1) / (1 + s ^ 2))| ≤ 1 := hbnd _ ht_mem
    have hpsq : (p.eval ((s ^ 2 - 1) / (1 + s ^ 2))) ^ 2 ≤ 1 := by
      nlinarith [abs_le.mp hp1]
    rw [mul_pow, ← pow_mul, mul_comm d 2]
    nlinarith [pow_nonneg hpos.le (2 * d)]
  have hG_cayley : ∀ z : ℂ, z ≠ 0 → z + 1 ≠ 0 →
      G.aeval (-Complex.I * ((z - 1) / (z + 1))) /
        (1 + (-Complex.I * ((z - 1) / (z + 1))) ^ 2) ^ (2 * d) =
        1 - (p.aeval (-(z + z⁻¹) / 2)) ^ 2 := by
    intro z hz hz1
    have hi : Complex.I ^ 2 = -1 := Complex.I_sq
    set s : ℂ := -Complex.I * ((z - 1) / (z + 1))
    have h1s2 : 1 + s ^ 2 = 4 * z / (z + 1) ^ 2 := by
      simp only [s, mul_pow, neg_sq, hi, div_pow]
      field_simp [hz1]; ring
    have h1s2_ne : 1 + s ^ 2 ≠ 0 := by
      rw [h1s2]
      exact div_ne_zero (mul_ne_zero (by norm_num) hz) (pow_ne_zero 2 hz1)
    have hratio : (s ^ 2 - 1) / (1 + s ^ 2) = -(z + z⁻¹) / 2 := by
      rw [h1s2]
      simp only [s, mul_pow, neg_sq, hi, div_pow]
      have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz
      field_simp [hz, hz1, h4z]; ring
    have hcl_c : (cayleyLift d p).aeval s =
        (1 + s ^ 2) ^ d * p.aeval ((s ^ 2 - 1) / (1 + s ^ 2)) := by
      conv_rhs => rw [poly_eq_sum_range hp]
      unfold cayleyLift
      simp only [map_sum, map_mul, map_pow, map_sub, map_add, map_one, aeval_C, aeval_X,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [div_pow]
      have hpow : (1 + s ^ 2) ^ d = (1 + s ^ 2) ^ k * (1 + s ^ 2) ^ (d - k) := by
        rw [← pow_add, Nat.add_sub_cancel' hkd]
      rw [hpow]
      field_simp [h1s2_ne]
    simp only [G, map_sub, map_pow, map_add, map_one, aeval_X, hcl_c, hratio, mul_pow, ← pow_mul,
      mul_comm d 2]
    have hpow_ne : (1 + s ^ 2) ^ (2 * d) ≠ 0 := pow_ne_zero (2 * d) h1s2_ne
    field_simp [hpow_ne]
  by_cases hG0 : G = 0
  · refine ⟨0, by simp, ?_⟩
    apply real_poly_eq_of_aeval_eq_on_ne
    intro z hz hzm1
    have hz1 : z + 1 ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)
    have h1 := hG_cayley z hz hz1
    rw [hG0, map_zero, zero_div] at h1
    have hp_sq : (p.aeval (-(z + z⁻¹) / 2)) ^ 2 = 1 := by linear_combination h1
    rw [polyRev_symmLift hp]
    simp only [map_mul, zero_mul, add_zero, aeval_X_pow, aeval_symmLift hp hz]
    calc z ^ d * p.aeval (-(z + z⁻¹) / 2) * (z ^ d * p.aeval (-(z + z⁻¹) / 2))
        = z ^ (2 * d) * (p.aeval (-(z + z⁻¹) / 2)) ^ 2 := by rw [two_mul, pow_add]; ring
      _ = z ^ (2 * d) := by rw [hp_sq, mul_one]
  · have hlc_pos : 0 < G.leadingCoeff := leadingCoeff_pos_of_nonneg hG0 hG_nonneg
    let c : ℝ := G.leadingCoeff
    let G₁ : ℝ[X] := C c⁻¹ * G
    have hG₁_mon : G₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
      exact inv_mul_cancel₀ hlc_pos.ne'
    have hG₁_nonneg : ∀ s : ℝ, 0 ≤ G₁.eval s := fun s ↦ by
      simp only [G₁, eval_mul, eval_C]
      exact mul_nonneg (inv_nonneg.mpr hlc_pos.le) (hG_nonneg s)
    have hG₁_even : G₁.comp (-X) = G₁ := by
      simp [G₁, Polynomial.mul_comp, Polynomial.C_comp, hG_even]
    have hG₁_deg : G₁.natDegree ≤ 4 * d := le_trans (Polynomial.natDegree_C_mul_le _ _) hG_deg
    obtain ⟨k, R, hk, hRdeg, hRid⟩ :=
      exists_even_nonneg_fejer_factor G₁.natDegree G₁ rfl hG₁_mon hG₁_even hG₁_nonneg
    have hkle : k ≤ 2 * d := by omega
    let k_rem : ℕ := 2 * d - k
    let Rrem : ℝ[X] := (C (1 / 2 : ℝ) * (X + 1)) ^ k_rem
    let Q : ℝ[X] := C (Real.sqrt c) * R * Rrem
    have hRrem_deg : Rrem.natDegree ≤ k_rem := by
      refine le_trans Polynomial.natDegree_pow_le ?_
      have h1 : (C (1 / 2 : ℝ) * (X + 1)).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_C_mul_le _ _)
          (le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (by simp)))
      calc k_rem * (C (1 / 2 : ℝ) * (X + 1)).natDegree ≤ k_rem * 1 := Nat.mul_le_mul_left _ h1
        _ = k_rem := mul_one _
    have hQ_deg : Q.natDegree ≤ 2 * d := by
      calc Q.natDegree
          ≤ (C (Real.sqrt c) * R).natDegree + Rrem.natDegree := Polynomial.natDegree_mul_le
        _ ≤ R.natDegree + Rrem.natDegree :=
            Nat.add_le_add_right (Polynomial.natDegree_C_mul_le _ _) _
        _ ≤ k + k_rem := Nat.add_le_add hRdeg hRrem_deg
        _ = 2 * d := by omega
    refine ⟨Q, hQ_deg, ?_⟩
    apply real_poly_eq_of_aeval_eq_on_ne
    intro z hz hzm1
    have hz1 : z + 1 ≠ 0 := fun h ↦ hzm1 (eq_neg_of_add_eq_zero_left h)
    have hhi : Complex.I ^ 2 = -1 := Complex.I_sq
    set s : ℂ := -Complex.I * ((z - 1) / (z + 1))
    have h1s2 : 1 + s ^ 2 = 4 * z / (z + 1) ^ 2 := by
      simp only [s, mul_pow, neg_sq, hhi, div_pow]
      field_simp [hz1]; ring
    have hRrem_id : Rrem.aeval z * Rrem.aeval z⁻¹ = 1 / (1 + s ^ 2) ^ k_rem := by
      have h1 : ((C (1 / 2 : ℝ) * (X + 1)).aeval z) * ((C (1 / 2 : ℝ) * (X + 1)).aeval z⁻¹) =
          1 / (1 + s ^ 2) := by
        rw [h1s2]
        simp only [map_mul, map_add, map_one, aeval_C, aeval_X, Complex.coe_algebraMap]
        have h4z : 4 * z ≠ 0 := mul_ne_zero (by norm_num) hz
        push_cast
        field_simp [hz, hz1, h4z]
        ring
      simp only [Rrem, map_pow]
      rw [← mul_pow, h1, one_div, inv_pow, one_div]
    have hQ_eval : Q.aeval z * Q.aeval z⁻¹ = G.aeval s / (1 + s ^ 2) ^ (2 * d) := by
      have hGeq : G = C c * G₁ := by
        change G = C c * (C c⁻¹ * G)
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlc_pos.ne', map_one, one_mul]
      have hcsq : ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = (c : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hlc_pos.le
      have hpow_tot : (1 + s ^ 2) ^ k * (1 + s ^ 2) ^ k_rem = (1 + s ^ 2) ^ (2 * d) := by
        rw [← pow_add]; congr 1; omega
      simp only [Q, map_mul, aeval_C, Complex.coe_algebraMap]
      calc (Real.sqrt c : ℂ) * R.aeval z * Rrem.aeval z *
            ((Real.sqrt c : ℂ) * R.aeval z⁻¹ * Rrem.aeval z⁻¹)
          = ((Real.sqrt c : ℂ) * (Real.sqrt c : ℂ)) * (R.aeval z * R.aeval z⁻¹) *
            (Rrem.aeval z * Rrem.aeval z⁻¹) := by ring
        _ = (c : ℂ) * (G₁.aeval s / (1 + s ^ 2) ^ k) * (1 / (1 + s ^ 2) ^ k_rem) := by
            rw [hcsq, hRid z hz hz1, hRrem_id]
        _ = ((c : ℂ) * G₁.aeval s) / ((1 + s ^ 2) ^ k * (1 + s ^ 2) ^ k_rem) := by ring
        _ = G.aeval s / (1 + s ^ 2) ^ (2 * d) := by
            rw [hpow_tot]
            conv_rhs => rw [hGeq, map_mul, aeval_C, Complex.coe_algebraMap]
    rw [polyRev_symmLift hp]
    simp only [map_add, map_mul, aeval_X_pow, aeval_polyRev hQ_deg hz, aeval_symmLift hp hz]
    have h1 := hG_cayley z hz hz1
    have h2 : Q.aeval z * Q.aeval z⁻¹ = 1 - (p.aeval (-(z + z⁻¹) / 2)) ^ 2 := by
      rw [hQ_eval, h1]
    calc z ^ d * p.aeval (-(z + z⁻¹) / 2) * (z ^ d * p.aeval (-(z + z⁻¹) / 2)) +
          Q.aeval z * (z ^ (2 * d) * Q.aeval z⁻¹)
        = z ^ (2 * d) * ((p.aeval (-(z + z⁻¹) / 2)) ^ 2 + Q.aeval z * Q.aeval z⁻¹) := by
          rw [two_mul, pow_add]; ring
      _ = z ^ (2 * d) := by rw [h2]; ring

end Papers.arxiv_2409_07332
