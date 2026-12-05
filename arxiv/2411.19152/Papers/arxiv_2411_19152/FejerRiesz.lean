module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Fejér–Riesz Factorization Theorem

This module proves the polynomial **Fejér–Riesz theorem** (`fejer_riesz`) on the unit circle from
first principles under standard Lean axioms, together with the reciprocal-conjugate polynomial
`polyStar` and unit-circle polynomial identity `poly_eq_of_eval_unitCircle` used in the proof of
Generalized Quantum Signal Processing (`GQSP.lean`).
-/

public section

open scoped BigOperators ComplexConjugate Topology Polynomial
open Complex Polynomial

namespace Papers.arxiv_2411_19152

/-- Reciprocal conjugate polynomial `P^*(z) = ∑_{k=0}^d conj(a_{d-k}) z^k` of degree parameter
`d`. -/
noncomputable def polyStar (d : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (d + 1), C (conj (P.coeff (d - k))) * X ^ k

/-- Degree bound for `polyStar d P`. -/
theorem polyStar_natDegree_le (d : ℕ) (P : ℂ[X]) : (polyStar d P).natDegree ≤ d := by
  unfold polyStar
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hk'

/-- Coefficient formula for `polyStar d P` at indices `k ≤ d`. -/
theorem polyStar_coeff (d : ℕ) (P : ℂ[X]) {k : ℕ} (hk : k ≤ d) :
    (polyStar d P).coeff k = conj (P.coeff (d - k)) := by
  unfold polyStar
  change Polynomial.lcoeff ℂ k (∑ j ∈ Finset.range (d + 1), C (conj (P.coeff (d - j))) * X ^ j) = _
  rw [map_sum]
  rw [Finset.sum_eq_single k]
  · simp [Polynomial.lcoeff_apply]
  · intro j _ hjk
    simp [Polynomial.lcoeff_apply, hjk.symm]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h

private lemma polyStar_eval_ne_zero {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) {z : ℂ}
    (hz : z ≠ 0) :
    (polyStar d P).eval z = z ^ d * conj (P.eval (conj z⁻¹)) := by
  unfold polyStar
  change Polynomial.evalRingHom z
    (∑ k ∈ Finset.range (d + 1), C (conj (P.coeff (d - k))) * X ^ k) = _
  rw [map_sum]
  have hP_eval : P.eval (conj z⁻¹) = ∑ j ∈ Finset.range (d + 1), P.coeff j * (conj z⁻¹) ^ j :=
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP) (conj z⁻¹)
  rw [hP_eval, map_sum, Finset.mul_sum]
  have hrefl := Finset.sum_range_reflect (fun k ↦ conj (P.coeff (d - k)) * z ^ k) (d + 1)
  have hterm : ∀ k ∈ Finset.range (d + 1),
      Polynomial.evalRingHom z (C (conj (P.coeff (d - k))) * X ^ k) =
        conj (P.coeff (d - k)) * z ^ k := by
    intro k _; simp
  rw [Finset.sum_congr rfl hterm, ← hrefl]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub1 : d + 1 - 1 - j = d - j := by omega
  have hsub2 : d - (d - j) = j := by omega
  rw [hsub1, hsub2, map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply, inv_pow]
  have hpow : z ^ d * (z ^ j)⁻¹ = z ^ (d - j) := by
    have hsplit : z ^ d = z ^ (d - j) * z ^ j := by rw [← pow_add, Nat.sub_add_cancel hjd]
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hz), mul_one]
  calc conj (P.coeff j) * z ^ (d - j)
      = conj (P.coeff j) * (z ^ d * (z ^ j)⁻¹) := by rw [hpow]
    _ = z ^ d * (conj (P.coeff j) * (z ^ j)⁻¹) := by ring

/-- Evaluation of `polyStar d P` on the unit circle `z = e^{iθ}`. -/
theorem polyStar_eval_exp {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) (θ : ℝ) :
    (polyStar d P).eval (Complex.exp (I * θ)) =
      Complex.exp (I * θ) ^ d * conj (P.eval (Complex.exp (I * θ))) := by
  have hz : Complex.exp (I * θ) ≠ 0 := Complex.exp_ne_zero _
  rw [polyStar_eval_ne_zero hP hz]
  have hinv : conj (Complex.exp (I * θ))⁻¹ = Complex.exp (I * θ) := by
    rw [map_inv₀, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      neg_mul, Complex.exp_neg, inv_inv]
  rw [hinv]

/-- Two complex polynomials that agree on the entire unit circle `{e^{iθ} | θ ∈ ℝ}` are equal. -/
theorem poly_eq_of_eval_unitCircle {p q : ℂ[X]}
    (h : ∀ θ : ℝ, p.eval (Complex.exp (I * θ)) = q.eval (Complex.exp (I * θ))) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let r : ℕ → ℂ := fun n ↦ Complex.exp (I * ((1 / ((n : ℝ) + 1) : ℝ) : ℂ))
  have hinj : Function.Injective r := by
    intro a b hab
    rw [Complex.exp_eq_exp_iff_exists_int] at hab
    obtain ⟨k, hk⟩ := hab
    have him := congr_arg Complex.im hk
    simp only [mul_im, I_re, zero_mul, I_im, one_mul, ofReal_re, ofReal_im, add_zero, add_im,
      mul_re, intCast_re, intCast_im, zero_add, re_ofNat, im_ofNat, mul_zero, sub_zero] at him
    have ha1 : (0 : ℝ) < 1 / ((a : ℝ) + 1) := by positivity
    have ha2 : 1 / ((a : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hb1 : (0 : ℝ) < 1 / ((b : ℝ) + 1) := by positivity
    have hb2 : 1 / ((b : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have hk0 : k = 0 := by
      by_contra hkne
      have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
      have h2pi : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
      have hdiff : |1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1)| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith
      have heq : 1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1) = k * (2 * Real.pi) := by linarith
      rw [heq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hdiff
      nlinarith
    rw [hk0, Int.cast_zero, zero_mul, add_zero] at him
    have hab' : ((a : ℝ) + 1) = ((b : ℝ) + 1) :=
      inv_injective (by simpa [one_div] using him)
    have hab'' : (a : ℝ) = (b : ℝ) := by linarith
    exact_mod_cast hab''
  let S : Finset ℂ := (Finset.range ((p - q).natDegree + 1)).image r
  have hcard : S.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hsub_roots : S.val ⊆ (p - q).roots := by
    intro z hz
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hz)
    rw [Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub]
    dsimp only [r]
    rw [h _, sub_self]
  have hle : S.card ≤ (p - q).roots.card :=
    Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub_roots)
  have hdeg := Polynomial.card_roots' (p - q)
  omega

private lemma polyStar_mul {n₁ n₂ : ℕ} {p q : ℂ[X]} (hp : p.natDegree ≤ n₁)
    (hq : q.natDegree ≤ n₂) :
    polyStar (n₁ + n₂) (p * q) = polyStar n₁ p * polyStar n₂ q := by
  apply poly_eq_of_eval_unitCircle
  intro θ
  have hpq : (p * q).natDegree ≤ n₁ + n₂ := (Polynomial.natDegree_mul_le).trans (add_le_add hp hq)
  rw [polyStar_eval_exp hpq, Polynomial.eval_mul, Polynomial.eval_mul,
    polyStar_eval_exp hp, polyStar_eval_exp hq, map_mul, pow_add]
  ring

private lemma polyStar_pow {n k : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    polyStar (k * n) (p ^ k) = (polyStar n p) ^ k := by
  induction k with
  | zero =>
    simp [polyStar]
  | succ k ih =>
    rw [Nat.succ_mul, pow_succ, pow_succ, polyStar_mul
      ((Polynomial.natDegree_pow_le).trans (Nat.mul_le_mul_left k hp)) hp, ih]

private lemma polyStar_X_sub_C (r : ℂ) :
    polyStar 1 (X - C r) = C (-conj r) * X + 1 := by
  ext k
  by_cases hk : k ≤ 1
  · rw [polyStar_coeff 1 _ hk]
    interval_cases k
    · simp
    · simp [Polynomial.coeff_one]
  · have h1 : (polyStar 1 (X - C r)).coeff k = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (polyStar_natDegree_le 1 _) (by omega))
    have h2 : (C (-conj r) * X + 1).coeff k = 0 := by
      have hcx : (C (-conj r) * X : ℂ[X]).natDegree ≤ 1 := by
        simpa using Polynomial.natDegree_C_mul_X_pow_le (-conj r) 1
      have hdeg : (C (-conj r) * X + 1 : ℂ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (max_le hcx (by simp))
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
    rw [h1, h2]

private lemma polyStar_X_sub_C_ne_zero {r : ℂ} (hr : r ≠ 0) :
    polyStar 1 (X - C r) = C (-conj r) * (X - C (conj r⁻¹)) := by
  have h1 : conj r * conj r⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hr, map_one]
  simp only [polyStar_X_sub_C, mul_sub, map_neg, neg_mul, sub_neg_eq_add]
  rw [← map_mul, h1, map_one]

private lemma polyStar_self_of_hermitian {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d) :
    polyStar (2 * d) (X ^ d - P * polyStar d P) = X ^ d - P * polyStar d P := by
  apply poly_eq_of_eval_unitCircle
  intro θ
  have hdeg : (X ^ d - P * polyStar d P).natDegree ≤ 2 * d := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp; omega
    · exact (Polynomial.natDegree_mul_le).trans
        (by have := polyStar_natDegree_le d P; omega)
  rw [polyStar_eval_exp hdeg]
  have heval : (X ^ d - P * polyStar d P).eval (Complex.exp (I * θ)) =
      Complex.exp (I * θ) ^ d * ((1 - ‖P.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ) := by
    rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      polyStar_eval_exp hP]
    have hnorm : P.eval (Complex.exp (I * θ)) * conj (P.eval (Complex.exp (I * θ))) =
        (‖P.eval (Complex.exp (I * θ))‖ : ℂ) ^ 2 := Complex.mul_conj' _
    push_cast
    linear_combination -Complex.exp (I * θ) ^ d * hnorm
  rw [heval, map_mul, map_pow, Complex.conj_ofReal]
  have hconj_exp : conj (Complex.exp (I * θ)) = (Complex.exp (I * θ))⁻¹ := by
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, Complex.exp_neg]
  rw [hconj_exp, inv_pow]
  have hpow : Complex.exp (I * θ) ^ (2 * d) * (Complex.exp (I * θ) ^ d)⁻¹ =
      Complex.exp (I * θ) ^ d := by
    rw [two_mul, pow_add, mul_assoc, mul_inv_cancel₀ (pow_ne_zero d (Complex.exp_ne_zero _)),
      mul_one]
  set v : ℂ := ((1 - ‖P.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ)
  calc Complex.exp (I * θ) ^ (2 * d) * ((Complex.exp (I * θ) ^ d)⁻¹ * v)
      = (Complex.exp (I * θ) ^ (2 * d) * (Complex.exp (I * θ) ^ d)⁻¹) * v := by ring
    _ = Complex.exp (I * θ) ^ d * v := by rw [hpow]

private lemma rootMultiplicity_X_sub_C_pow_eq (a b : ℂ) (n : ℕ) :
    ((X - C b) ^ n).rootMultiplicity a = if a = b then n else 0 := by
  by_cases hab : a = b
  · subst hab
    simp [Polynomial.rootMultiplicity_X_sub_C_pow]
  · simp only [hab, ↓reduceIte]
    refine Polynomial.rootMultiplicity_eq_zero ?_
    simp [Polynomial.IsRoot, sub_ne_zero.mpr hab]

private lemma rootMultiplicity_X_pow_eq (a : ℂ) (n : ℕ) :
    (X ^ n : ℂ[X]).rootMultiplicity a = if a = 0 then n else 0 := by
  simpa using rootMultiplicity_X_sub_C_pow_eq a 0 n

private lemma even_rootMultiplicity_on_unitCircle {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d)
    (hP1 : ∀ θ : ℝ, ‖P.eval (Complex.exp (I * θ))‖ ≤ 1)
    {F : ℂ[X]} (hF_def : F = X ^ d - P * polyStar d P) (hF0 : F ≠ 0)
    {r : ℂ} (hr : ‖r‖ = 1) : Even (F.rootMultiplicity r) := by
  let θ₀ : ℝ := r.arg
  have hr_eq : r = Complex.exp (I * θ₀) := by
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  let k : ℕ := F.rootMultiplicity r
  obtain ⟨G, hFG, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF0 r
  have hG_ne : G.eval r ≠ 0 := fun h0 ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  let c : ℂ := Complex.exp (-(I * d * θ₀)) * (I * r) ^ k * G.eval r
  have hc_ne : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero k ?_)) hG_ne
    refine mul_ne_zero Complex.I_ne_zero ?_
    intro h0; rw [h0, norm_zero] at hr; norm_num at hr
  have hreal_nonneg : ∀ t : ℝ,
      Complex.exp (-(I * d * ((θ₀ + t : ℝ) : ℂ))) * F.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ))) =
        ((1 - ‖P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))‖ ^ 2 : ℝ) : ℂ) := by
    intro t
    rw [hF_def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      polyStar_eval_exp hP (θ₀ + t)]
    have hnorm : P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ))) *
        conj (P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))) =
        (‖P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))‖ : ℂ) ^ 2 := Complex.mul_conj' _
    have hcancel : Complex.exp (-(I * d * ((θ₀ + t : ℝ) : ℂ))) *
        Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)) ^ d = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      have : -(I * (d : ℂ) * ((θ₀ + t : ℝ) : ℂ)) + (d : ℂ) * (I * ((θ₀ + t : ℝ) : ℂ)) = 0 := by
        ring
      rw [this, Complex.exp_zero]
    push_cast
    calc Complex.exp (-(I * d * (↑θ₀ + ↑t))) *
          (Complex.exp (I * (↑θ₀ + ↑t)) ^ d - P.eval (Complex.exp (I * (↑θ₀ + ↑t))) *
            (Complex.exp (I * (↑θ₀ + ↑t)) ^ d * conj (P.eval (Complex.exp (I * (↑θ₀ + ↑t))))))
        = (Complex.exp (-(I * d * (↑θ₀ + ↑t))) * Complex.exp (I * (↑θ₀ + ↑t)) ^ d) *
            (1 - P.eval (Complex.exp (I * (↑θ₀ + ↑t))) *
              conj (P.eval (Complex.exp (I * (↑θ₀ + ↑t))))) := by ring
      _ = 1 - (‖P.eval (Complex.exp (I * (↑θ₀ + ↑t)))‖ : ℂ) ^ 2 := by
          rw [show (↑θ₀ + ↑t : ℂ) = ((θ₀ + t : ℝ) : ℂ) by push_cast; rfl, hcancel, one_mul, hnorm]
  have hslope : Filter.Tendsto
      (fun t : ℝ ↦ (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)) - r) / (t : ℂ))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (I * r)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Complex.exp (I * ((θ₀ + t : ℝ) : ℂ))) (I * r) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ I * ((θ₀ + t : ℝ) : ℂ)) I 0 := by
        have hcoe : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
        have h2 := (hcoe.const_add (θ₀ : ℂ)).const_mul I
        simpa [Complex.ofReal_add] using h2
      simpa [hr_eq, mul_comm] using h1.cexp
    rw [hasDerivAt_iff_tendsto_slope] at hderiv
    refine hderiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [slope_def_module]
    simp only [sub_zero, hr_eq, add_zero, Complex.real_smul, div_eq_inv_mul, Complex.ofReal_inv]
  have hlim : Filter.Tendsto
      (fun t : ℝ ↦
        (Complex.exp (-(I * d * ((θ₀ + t : ℝ) : ℂ))) *
          F.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))) / (t : ℂ) ^ k)
      (nhdsWithin 0 {0}ᶜ) (𝓝 c) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ Complex.exp (-(I * d * ((θ₀ + t : ℝ) : ℂ))))
        (nhdsWithin 0 {0}ᶜ) (𝓝 (Complex.exp (-(I * d * θ₀)))) := by
      have hc1 : Continuous (fun t : ℝ ↦ Complex.exp (-(I * d * ((θ₀ + t : ℝ) : ℂ)))) := by
        fun_prop
      simpa using (hc1.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Filter.Tendsto
        (fun t : ℝ ↦ ((Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)) - r) / (t : ℂ)) ^ k)
        (nhdsWithin 0 {0}ᶜ) (𝓝 ((I * r) ^ k)) := hslope.pow k
    have h3 : Filter.Tendsto (fun t : ℝ ↦ G.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ))))
        (nhdsWithin 0 {0}ᶜ) (𝓝 (G.eval r)) := by
      have hc3 : Continuous (fun t : ℝ ↦ G.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))) :=
        G.continuous.comp (by fun_prop)
      simpa [hr_eq] using (hc3.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    refine ((h1.mul h2).mul h3).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_compl_singleton_iff.mp ht)
    rw [hFG, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C, div_pow]
    dsimp only [k]
    field_simp [ht0]
  have hlim_re : Filter.Tendsto
      (fun t : ℝ ↦ (1 - ‖P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))‖ ^ 2) / t ^ k)
      (nhdsWithin 0 {0}ᶜ) (𝓝 c.re) := by
    have hre := (Complex.continuous_re.tendsto c).comp hlim
    refine hre.congr fun t ↦ ?_
    simp only [Function.comp_apply, hreal_nonneg t, ← Complex.ofReal_pow, ← Complex.ofReal_div,
      Complex.ofReal_re]
  have hlim_im : c.im = 0 := by
    have him := (Complex.continuous_im.tendsto c).comp hlim
    have hconst : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (nhdsWithin 0 {0}ᶜ) (𝓝 0) :=
      tendsto_const_nhds
    have heq : (fun t : ℝ ↦
        ((Complex.exp (-(I * d * ((θ₀ + t : ℝ) : ℂ))) *
          F.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))) / (t : ℂ) ^ k).im) = fun _ ↦ 0 := by
      ext t
      rw [hreal_nonneg t, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_im]
    rw [Function.comp_def, heq] at him
    exact tendsto_nhds_unique him hconst
  have hcre_pos : 0 ≤ c.re := by
    have hpos_lim := hlim_re.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) (t := {0}ᶜ) fun t ht ↦ ne_of_gt ht)
    refine ge_of_tendsto hpos_lim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 : 0 ≤ 1 - ‖P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))‖ ^ 2 := by
      have hle := hP1 (θ₀ + t)
      nlinarith [norm_nonneg (P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ))))]
    exact div_nonneg h1 (pow_nonneg ht.le k)
  have hcre_ne : c.re ≠ 0 := fun h0 ↦ hc_ne (Complex.ext h0 hlim_im)
  have hcre_gt : 0 < c.re := lt_of_le_of_ne hcre_pos hcre_ne.symm
  by_contra hodd
  have hodd' : Odd k := Nat.not_even_iff_odd.mp hodd
  have hcre_le : c.re ≤ 0 := by
    have hneg_lim := hlim_re.mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Set.Iio 0) (t := {0}ᶜ) fun t ht ↦ ne_of_lt ht)
    refine le_of_tendsto hneg_lim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have h1 : 0 ≤ 1 - ‖P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ)))‖ ^ 2 := by
      have hle := hP1 (θ₀ + t)
      nlinarith [norm_nonneg (P.eval (Complex.exp (I * ((θ₀ + t : ℝ) : ℂ))))]
    have hpow_neg : t ^ k < 0 := hodd'.pow_neg ht
    exact div_nonpos_of_nonneg_of_nonpos h1 hpow_neg.le
  linarith

private lemma rootMultiplicity_prod_linear_pow (a : ℂ) (s : Finset ℂ) (g : ℂ → ℂ) (e : ℂ → ℕ) :
    (∏ r ∈ s, (X - C (g r)) ^ e r).rootMultiplicity a =
      ∑ r ∈ s, if a = g r then e r else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert b t hb ih =>
    rw [Finset.prod_insert hb, Finset.sum_insert hb]
    have hb_ne : (X - C (g b)) ^ e b ≠ 0 := pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    have ht_ne : (∏ r ∈ t, (X - C (g r)) ^ e r) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hb_ne ht_ne),
      rootMultiplicity_X_sub_C_pow_eq a (g b) (e b), ih]

private lemma rootMultiplicity_prod_X_sub_C_pow (a : ℂ) (s : Finset ℂ) (e : ℂ → ℕ) :
    (∏ r ∈ s, (X - C r) ^ e r).rootMultiplicity a = if a ∈ s then e a else 0 := by
  rw [rootMultiplicity_prod_linear_pow a s (fun r ↦ r) e]
  by_cases ha : a ∈ s
  · simp only [ha, ↓reduceIte]
    rw [Finset.sum_eq_single a]
    · simp
    · intro r _ hra; simp [Ne.symm hra]
    · intro h; exact absurd ha h
  · simp only [ha, ↓reduceIte]
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    have hne : a ≠ r := fun h ↦ ha (h ▸ hr)
    simp only [hne, ↓reduceIte]

private lemma fejer_riesz_star_mult {F : ℂ[X]}
    (hpair : ∀ {r : ℂ}, r ≠ 0 → F.rootMultiplicity (conj r⁻¹) = F.rootMultiplicity r)
    (Q₀star : ℂ[X]) (c0 : ℂ) (hc0 : c0 ≠ 0)
    (R_in R_unit : Finset ℂ)
    (hR_in : R_in = F.roots.toFinset.filter (fun r ↦ 0 < ‖r‖ ∧ ‖r‖ < 1))
    (hR_unit : R_unit = F.roots.toFinset.filter (fun r ↦ ‖r‖ = 1))
    (hQ₀star_eq : Q₀star =
      C c0 * ((∏ r ∈ R_in, (X - C (conj r⁻¹)) ^ F.rootMultiplicity r) *
        (∏ r ∈ R_unit, (X - C r) ^ (F.rootMultiplicity r / 2))))
    (a : ℂ) :
    Q₀star.rootMultiplicity a =
      if 1 < ‖a‖ then F.rootMultiplicity a
      else if ‖a‖ = 1 then F.rootMultiplicity a / 2 else 0 := by
  rw [hQ₀star_eq]
  have hc_ne : C c0 ≠ 0 := Polynomial.C_ne_zero.mpr hc0
  have h1_ne : (∏ r ∈ R_in, (X - C (conj r⁻¹)) ^ F.rootMultiplicity r) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have h2_ne : (∏ r ∈ R_unit, (X - C r) ^ (F.rootMultiplicity r / 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hc_ne (mul_ne_zero h1_ne h2_ne)),
    Polynomial.rootMultiplicity_C, zero_add,
    Polynomial.rootMultiplicity_mul (mul_ne_zero h1_ne h2_ne),
    rootMultiplicity_prod_linear_pow a R_in (fun r ↦ conj r⁻¹) _,
    rootMultiplicity_prod_linear_pow a R_unit (fun r ↦ r) _]
  by_cases hout : 1 < ‖a‖
  · simp only [hout, ↓reduceIte]
    have hunit0 : ∑ r ∈ R_unit, (if a = r then F.rootMultiplicity r / 2 else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [hR_unit] at hr
      have hr1 := (Finset.mem_filter.mp hr).2
      have hne : a ≠ r := fun h ↦ by linarith [h ▸ hr1]
      simp only [hne, ↓reduceIte]
    rw [hunit0, add_zero]
    have ha0 : a ≠ 0 := by intro h; rw [h, norm_zero] at hout; linarith
    by_cases haR : conj a⁻¹ ∈ R_in
    · rw [Finset.sum_eq_single (conj a⁻¹)]
      · have heq : a = conj (conj a⁻¹)⁻¹ := by simp
        simp only [← heq, ↓reduceIte]
        exact hpair ha0
      · intro r _ hrne
        have hne : a ≠ conj r⁻¹ := fun heq ↦ hrne (by rw [heq]; simp)
        simp only [hne, ↓reduceIte]
      · intro h; exact absurd haR h
    · have hzero_sum :
          ∑ r ∈ R_in, (if a = conj r⁻¹ then F.rootMultiplicity r else 0) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hne : a ≠ conj r⁻¹ := fun heq ↦ haR (by rw [heq]; simpa using hr)
        simp only [hne, ↓reduceIte]
      rw [hzero_sum]
      have hrm0 : F.rootMultiplicity a = 0 := by
        rw [← hpair ha0]
        have hnot : conj a⁻¹ ∉ F.roots := by
          intro hmem
          apply haR
          rw [hR_in]
          simp only [Finset.mem_filter, Multiset.mem_toFinset, Complex.norm_conj, norm_inv]
          exact ⟨hmem, inv_pos.mpr (lt_trans zero_lt_one hout), inv_lt_one_of_one_lt₀ hout⟩
        rw [← Polynomial.count_roots]
        exact Multiset.count_eq_zero.mpr hnot
      exact hrm0.symm
  · simp only [hout, ↓reduceIte]
    have hin0 : ∑ r ∈ R_in, (if a = conj r⁻¹ then F.rootMultiplicity r else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [hR_in] at hr
      have hr1 := (Finset.mem_filter.mp hr).2
      have hne : a ≠ conj r⁻¹ := by
        intro heq
        have hgt : 1 < ‖a‖ := by
          rw [heq, Complex.norm_conj, norm_inv]
          exact (one_lt_inv₀ hr1.1).mpr hr1.2
        exact hout hgt
      simp only [hne, ↓reduceIte]
    rw [hin0, zero_add]
    by_cases hu : ‖a‖ = 1
    · simp only [hu, ↓reduceIte]
      by_cases haR : a ∈ R_unit
      · rw [Finset.sum_eq_single a]
        · simp
        · intro r _ hrne; simp only [Ne.symm hrne, ↓reduceIte]
        · intro h; exact absurd haR h
      · have hzero_sum :
            ∑ r ∈ R_unit, (if a = r then F.rootMultiplicity r / 2 else 0) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          have hne : a ≠ r := fun h ↦ haR (h ▸ hr)
          simp only [hne, ↓reduceIte]
        rw [hzero_sum]
        have hrm0 : F.rootMultiplicity a = 0 := by
          have hnot : a ∉ F.roots := fun hmem ↦
            haR (hR_unit ▸ Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hmem, hu⟩)
          rw [← Polynomial.count_roots]
          exact Multiset.count_eq_zero.mpr hnot
        simp [hrm0]
    · simp only [hu, ↓reduceIte]
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      rw [hR_unit] at hr
      have hne : a ≠ r := fun h ↦ hu (h ▸ (Finset.mem_filter.mp hr).2)
      simp only [hne, ↓reduceIte]

/-- **Fejér–Riesz theorem**: for every complex polynomial `P` of degree `≤ d` satisfying
`‖P(e^{iθ})‖ ≤ 1` for all `θ ∈ ℝ`, there exists a polynomial `Q` of degree `≤ d` such that
`‖P(e^{iθ})‖² + ‖Q(e^{iθ})‖² = 1` for all `θ ∈ ℝ`. -/
theorem fejer_riesz {d : ℕ} {P : ℂ[X]} (hP : P.natDegree ≤ d)
    (hP1 : ∀ θ : ℝ, ‖P.eval (Complex.exp (I * θ))‖ ≤ 1) :
    ∃ Q : ℂ[X], Q.natDegree ≤ d ∧
      ∀ θ : ℝ, ‖P.eval (Complex.exp (I * θ))‖ ^ 2 + ‖Q.eval (Complex.exp (I * θ))‖ ^ 2 = 1 := by
  let F : ℂ[X] := X ^ d - P * polyStar d P
  have hF_eval_formula : ∀ θ : ℝ,
      F.eval (Complex.exp (I * θ)) =
        Complex.exp (I * θ) ^ d * ((1 - ‖P.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ) := by
    intro θ
    simp only [F, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
      polyStar_eval_exp hP]
    have hnorm : P.eval (Complex.exp (I * θ)) * conj (P.eval (Complex.exp (I * θ))) =
        (‖P.eval (Complex.exp (I * θ))‖ : ℂ) ^ 2 := Complex.mul_conj' _
    push_cast
    linear_combination -Complex.exp (I * θ) ^ d * hnorm
  by_cases hF0 : F = 0
  · refine ⟨0, by simp, fun θ ↦ ?_⟩
    have hev : F.eval (Complex.exp (I * θ)) = 0 := by rw [hF0]; simp
    rw [hF_eval_formula θ, mul_eq_zero] at hev
    have hsub : ((1 - ‖P.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ) = 0 :=
      hev.resolve_left (pow_ne_zero d (Complex.exp_ne_zero _))
    have hreal : 1 - ‖P.eval (Complex.exp (I * θ))‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hsub
    simp only [Polynomial.eval_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    linarith
  · have hF_deg : F.natDegree ≤ 2 * d := by
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
      · simp; omega
      · exact (Polynomial.natDegree_mul_le).trans (by have := polyStar_natDegree_le d P; omega)
    have hF_self : polyStar (2 * d) F = F := polyStar_self_of_hermitian hP
    have hpair_le : ∀ {r : ℂ}, r ≠ 0 → F.rootMultiplicity r ≤ F.rootMultiplicity (conj r⁻¹) := by
      intro r hr
      set k := F.rootMultiplicity r
      obtain ⟨G, hFG, _⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF0 r
      have hG0 : G ≠ 0 := right_ne_zero_of_mul (hFG ▸ hF0)
      have hXk : ((X - C r) ^ k).natDegree = k := by simp
      have hmul_deg : F.natDegree = k + G.natDegree := by
        rw [hFG, Polynomial.natDegree_mul (pow_ne_zero k (Polynomial.X_sub_C_ne_zero r)) hG0, hXk]
      have hGdeg : G.natDegree ≤ 2 * d - k := by omega
      have hk_le : k ≤ 2 * d := by omega
      have hstar : F = polyStar k ((X - C r) ^ k) * polyStar (2 * d - k) G := by
        have h1 := polyStar_mul (n₁ := k) (n₂ := 2 * d - k) (le_of_eq hXk) hGdeg
        rw [Nat.add_sub_of_le hk_le, ← hFG, hF_self] at h1
        exact h1
      have hstar_pow : polyStar k ((X - C r) ^ k) =
          (C (-conj r) * (X - C (conj r⁻¹))) ^ k := by
        have := polyStar_pow (n := 1) (k := k) (p := X - C r) (by simp)
        simpa [mul_one, polyStar_X_sub_C_ne_zero hr] using this
      rw [hstar_pow, mul_pow] at hstar
      have hdvd : (X - C (conj r⁻¹)) ^ k ∣ F :=
        ⟨C (-conj r) ^ k * polyStar (2 * d - k) G, by rw [hstar]; ring⟩
      exact (Polynomial.le_rootMultiplicity_iff hF0).mpr hdvd
    have hpair : ∀ {r : ℂ}, r ≠ 0 → F.rootMultiplicity (conj r⁻¹) = F.rootMultiplicity r := by
      intro r hr
      have hr' : conj r⁻¹ ≠ 0 := by simp [hr]
      have h1 := hpair_le hr
      have h2 := hpair_le hr'
      have hinv : conj (conj r⁻¹)⁻¹ = r := by simp
      rw [hinv] at h2
      exact le_antisymm h2 h1
    set m₀ : ℕ := F.rootMultiplicity 0 with hm₀_def
    have hne_m₀ : F.coeff m₀ ≠ 0 := by
      obtain ⟨G, hFG, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF0 0
      rw [map_zero, sub_zero] at hFG hndvd
      rw [← hm₀_def] at hFG
      rw [hFG, Polynomial.coeff_X_pow_mul']
      simp only [le_refl, ↓reduceIte, Nat.sub_self]
      exact fun h0 ↦ hndvd (Polynomial.X_dvd_iff.mpr h0)
    have hm₀_le_deg : m₀ ≤ F.natDegree := by
      by_contra hlt
      exact hne_m₀ (Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hlt))
    have hm₀_deg : F.natDegree = 2 * d - m₀ := by
      have hcoeff_sym : ∀ j ≤ 2 * d, F.coeff j = conj (F.coeff (2 * d - j)) := by
        intro j hj
        rw [← hF_self, polyStar_coeff (2 * d) F hj, hF_self]
      have hzero_lt : ∀ j < m₀, F.coeff j = 0 := by
        intro j hj
        obtain ⟨G, hFG, _⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd F hF0 0
        rw [map_zero, sub_zero, ← hm₀_def] at hFG
        rw [hFG, Polynomial.coeff_X_pow_mul']
        simp only [not_le.mpr hj, ↓reduceIte]
      have hm₀_le2d : m₀ ≤ 2 * d := hm₀_le_deg.trans hF_deg
      refine le_antisymm ?_ ?_
      · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ ?_
        by_cases hj2d : j ≤ 2 * d
        · rw [hcoeff_sym j hj2d, hzero_lt (2 * d - j) (by omega), map_zero]
        · exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hF_deg (by omega))
      · refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [hcoeff_sym (2 * d - m₀) (by omega), Nat.sub_sub_self hm₀_le2d]
        exact (_root_.map_ne_zero _).mpr hne_m₀
    have hm₀_le_d : m₀ ≤ d := by omega
    let R_in : Finset ℂ := F.roots.toFinset.filter (fun r ↦ 0 < ‖r‖ ∧ ‖r‖ < 1)
    let R_unit : Finset ℂ := F.roots.toFinset.filter (fun r ↦ ‖r‖ = 1)
    let Q₀ : ℂ[X] :=
      (∏ r ∈ R_in, (X - C r) ^ F.rootMultiplicity r) *
      (∏ r ∈ R_unit, (X - C r) ^ (F.rootMultiplicity r / 2))
    have hQ₀_monic : Q₀.Monic :=
      Polynomial.Monic.mul
        (Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _)
        (Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _)
    have hQ₀_ne : Q₀ ≠ 0 := hQ₀_monic.ne_zero
    have hQ₀_mult : ∀ a : ℂ,
        Q₀.rootMultiplicity a =
          if 0 < ‖a‖ ∧ ‖a‖ < 1 then F.rootMultiplicity a
          else if ‖a‖ = 1 then F.rootMultiplicity a / 2 else 0 := by
      intro a
      have h1 : (∏ r ∈ R_in, (X - C r) ^ F.rootMultiplicity r) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
      have h2 : (∏ r ∈ R_unit, (X - C r) ^ (F.rootMultiplicity r / 2)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (Polynomial.X_sub_C_ne_zero r)
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero h1 h2),
        rootMultiplicity_prod_X_sub_C_pow a R_in, rootMultiplicity_prod_X_sub_C_pow a R_unit]
      by_cases hin : 0 < ‖a‖ ∧ ‖a‖ < 1
      · have hnotu : a ∉ R_unit := by
          simp only [R_unit, Finset.mem_filter]; intro h; linarith [hin.2, h.2]
        simp only [hin.1, hin.2, and_self, ↓reduceIte, hnotu, add_zero]
        by_cases haR : a ∈ F.roots.toFinset
        · have ha_in : a ∈ R_in := Finset.mem_filter.mpr ⟨haR, hin⟩
          simp only [ha_in, ↓reduceIte]
        · have ha_notin : a ∉ R_in := fun h ↦ haR (Finset.mem_filter.mp h).1
          have hrm0 : F.rootMultiplicity a = 0 := by
            rw [← Polynomial.count_roots]
            exact Multiset.count_eq_zero.mpr (by simpa using haR)
          simp only [ha_notin, ↓reduceIte, hrm0]
      · have hnotin : a ∉ R_in := fun h ↦ hin (Finset.mem_filter.mp h).2
        simp only [hin, ↓reduceIte, hnotin, zero_add]
        by_cases hu : ‖a‖ = 1
        · simp only [hu, ↓reduceIte]
          by_cases haR : a ∈ F.roots.toFinset
          · have ha_u : a ∈ R_unit := Finset.mem_filter.mpr ⟨haR, hu⟩
            simp only [ha_u, ↓reduceIte]
          · have ha_notu : a ∉ R_unit := fun h ↦ haR (Finset.mem_filter.mp h).1
            have hrm0 : F.rootMultiplicity a = 0 := by
              rw [← Polynomial.count_roots]
              exact Multiset.count_eq_zero.mpr (by simpa using haR)
            simp only [ha_notu, ↓reduceIte, hrm0, Nat.zero_div]
        · have hnotu : a ∉ R_unit := fun h ↦ hu (Finset.mem_filter.mp h).2
          simp only [hu, ↓reduceIte, hnotu]
    have hQ₀_deg_sum : Q₀.natDegree =
        (∑ r ∈ R_in, F.rootMultiplicity r) + (∑ r ∈ R_unit, F.rootMultiplicity r / 2) := by
      have h1 : (∏ r ∈ R_in, (X - C r) ^ F.rootMultiplicity r).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _
      have h2 : (∏ r ∈ R_unit, (X - C r) ^ (F.rootMultiplicity r / 2)).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _
      rw [Polynomial.natDegree_mul h1.ne_zero h2.ne_zero,
        Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _),
        Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _)]
      simp
    have hQ₀_deg : Q₀.natDegree = d - m₀ := by
      have hF_split : F.Splits := IsAlgClosed.splits F
      have hcard_F : F.roots.card = 2 * d - m₀ := by
        rw [hF_split.natDegree_eq_card_roots.symm, hm₀_deg]
      have hsum_F : ∑ r ∈ F.roots.toFinset, F.rootMultiplicity r = 2 * d - m₀ := by
        rw [← hcard_F]
        have hcount : ∀ r, F.rootMultiplicity r = F.roots.count r := fun r ↦
          (Polynomial.count_roots F).symm
        simp_rw [hcount]
        exact Multiset.toFinset_sum_count_eq F.roots
      let R_out : Finset ℂ := F.roots.toFinset.filter (fun r ↦ 1 < ‖r‖)
      let R_zero : Finset ℂ := F.roots.toFinset.filter (fun r ↦ ‖r‖ = 0)
      have hdisj : F.roots.toFinset = R_zero ∪ (R_in ∪ (R_unit ∪ R_out)) := by
        ext r
        simp only [Finset.mem_union, R_zero, R_in, R_unit, R_out, Finset.mem_filter]
        constructor
        · intro hr
          rcases eq_or_lt_of_le (norm_nonneg r) with h0 | hpos
          · left; exact ⟨hr, h0.symm⟩
          · right
            rcases lt_trichotomy ‖r‖ 1 with hlt | heq | hgt
            · left; exact ⟨hr, hpos, hlt⟩
            · right; left; exact ⟨hr, heq⟩
            · right; right; exact ⟨hr, hgt⟩
        · rintro (h | h | h | h) <;> exact h.1
      have hsum_zero : ∑ r ∈ R_zero, F.rootMultiplicity r = m₀ := by
        by_cases h0 : (0 : ℂ) ∈ F.roots.toFinset
        · have hRz : R_zero = {0} := by
            ext r; simp only [R_zero, Finset.mem_filter, Finset.mem_singleton, norm_eq_zero]
            exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨h0, rfl⟩⟩
          rw [hRz, Finset.sum_singleton]
        · have hRz : R_zero = ∅ := by
            ext r; simp only [R_zero, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and,
              norm_eq_zero]
            intro hr hr0; exact h0 (hr0 ▸ hr)
          have hm0 : m₀ = 0 := by
            dsimp only [m₀]
            rw [← Polynomial.count_roots]
            exact Multiset.count_eq_zero.mpr (by simpa using h0)
          rw [hRz, Finset.sum_empty, hm0]
      have hsum_out : ∑ r ∈ R_out, F.rootMultiplicity r = ∑ r ∈ R_in, F.rootMultiplicity r := by
        refine Finset.sum_bij (fun r _ ↦ conj r⁻¹) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [R_out, Finset.mem_filter, Multiset.mem_toFinset] at hr
          have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr; linarith
          have hpos : 0 < F.rootMultiplicity (conj r⁻¹) := by
            rw [hpair hr0]
            exact (Polynomial.rootMultiplicity_pos hF0).mpr ((Polynomial.mem_roots hF0).mp hr.1)
          simp only [R_in, Finset.mem_filter, Multiset.mem_toFinset, Complex.norm_conj, norm_inv]
          refine ⟨(Polynomial.mem_roots hF0).mpr ((Polynomial.rootMultiplicity_pos hF0).mp hpos),
            inv_pos.mpr (lt_trans zero_lt_one hr.2), inv_lt_one_of_one_lt₀ hr.2⟩
        · intro a _ b _ hab
          have := congr_arg (fun z : ℂ ↦ (conj z)⁻¹) hab
          simpa using this
        · intro r hr
          simp only [R_in, Finset.mem_filter, Multiset.mem_toFinset] at hr
          have hr0 : r ≠ 0 := norm_pos_iff.mp hr.2.1
          refine ⟨conj r⁻¹, ?_, by simp⟩
          have hpos : 0 < F.rootMultiplicity (conj r⁻¹) := by
            rw [hpair hr0]
            exact (Polynomial.rootMultiplicity_pos hF0).mpr ((Polynomial.mem_roots hF0).mp hr.1)
          simp only [R_out, Finset.mem_filter, Multiset.mem_toFinset, Complex.norm_conj, norm_inv]
          exact ⟨(Polynomial.mem_roots hF0).mpr ((Polynomial.rootMultiplicity_pos hF0).mp hpos),
            (one_lt_inv₀ hr.2.1).mpr hr.2.2⟩
        · intro r hr
          simp only [R_out, Finset.mem_filter] at hr
          have hr0 : r ≠ 0 := by intro h; rw [h, norm_zero] at hr; linarith
          exact (hpair hr0).symm
      have hsum_split : ∑ r ∈ F.roots.toFinset, F.rootMultiplicity r =
          (∑ r ∈ R_zero, F.rootMultiplicity r) +
          (∑ r ∈ R_in, F.rootMultiplicity r) +
          (∑ r ∈ R_unit, F.rootMultiplicity r) +
          (∑ r ∈ R_out, F.rootMultiplicity r) := by
        rw [hdisj, Finset.sum_union, Finset.sum_union, Finset.sum_union]
        · ring
        · rw [Finset.disjoint_left]; intro r h1 h2
          simp only [R_unit, R_out, Finset.mem_filter] at h1 h2; linarith
        · rw [Finset.disjoint_left]; intro r h1 h2
          simp only [R_in, R_unit, R_out, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h2 with h2 | h2 <;> linarith
        · rw [Finset.disjoint_left]; intro r h1 h2
          simp only [R_zero, R_in, R_unit, R_out, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h2 with h2 | h2 | h2 <;> linarith
      have heven_unit : 2 * ∑ r ∈ R_unit, F.rootMultiplicity r / 2 =
          ∑ r ∈ R_unit, F.rootMultiplicity r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r hr ↦ ?_
        simp only [R_unit, Finset.mem_filter] at hr
        obtain ⟨k, hk⟩ := even_rootMultiplicity_on_unitCircle hP hP1 rfl hF0 hr.2
        have hk' : F.rootMultiplicity r = k + k := hk
        rw [hk']
        omega
      rw [hsum_split, hsum_zero, hsum_out, ← heven_unit] at hsum_F
      rw [hQ₀_deg_sum]
      omega
    let Q₀star : ℂ[X] := polyStar (d - m₀) Q₀
    have hQ₀_zero : Q₀.eval 0 ≠ 0 := by
      have hrm0 : Q₀.rootMultiplicity 0 = 0 := by simp [hQ₀_mult 0]
      exact fun h0 ↦ absurd ((Polynomial.rootMultiplicity_pos hQ₀_ne).mpr h0) (by omega)
    have hQ₀star_ne : Q₀star ≠ 0 := by
      intro h0
      have hc0 := congr_arg (fun p : ℂ[X] ↦ p.coeff 0) h0
      rw [polyStar_coeff (d - m₀) Q₀ (Nat.zero_le _), Nat.sub_zero, ← hQ₀_deg,
        Polynomial.coeff_natDegree, hQ₀_monic.leadingCoeff, map_one, Polynomial.coeff_zero] at hc0
      exact one_ne_zero hc0
    have hQ₀star_eq : Q₀star =
        C (conj (Q₀.eval 0)) *
          ((∏ r ∈ R_in, (X - C (conj r⁻¹)) ^ F.rootMultiplicity r) *
            (∏ r ∈ R_unit, (X - C r) ^ (F.rootMultiplicity r / 2))) := by
      have hprod_star : ∀ (s : Finset ℂ) (e : ℂ → ℕ), (∀ r ∈ s, r ≠ 0) →
          polyStar (∑ r ∈ s, e r) (∏ r ∈ s, (X - C r) ^ e r) =
            C (∏ r ∈ s, (-conj r) ^ e r) * (∏ r ∈ s, (X - C (conj r⁻¹)) ^ e r) := by
        intro s e hs
        classical
        induction s using Finset.induction_on with
        | empty => simp [polyStar]
        | insert b t hb ih =>
          rw [Finset.sum_insert hb, Finset.prod_insert hb, Finset.prod_insert hb,
            Finset.prod_insert hb, map_mul]
          have hdeg_b : ((X - C b) ^ e b).natDegree ≤ e b := by simp
          have hdeg_t : (∏ r ∈ t, (X - C r) ^ e r).natDegree ≤ ∑ r ∈ t, e r := by
            have hm : ∀ r ∈ t, ((X - C r) ^ e r).Monic := fun r _ ↦
              (Polynomial.monic_X_sub_C r).pow _
            rw [Polynomial.natDegree_prod_of_monic _ _ hm]; simp
          rw [polyStar_mul hdeg_b hdeg_t,
            ih (fun r hr ↦ hs r (Finset.mem_insert_of_mem hr))]
          have hb0 : b ≠ 0 := hs b (Finset.mem_insert_self b t)
          have hpb : polyStar (e b) ((X - C b) ^ e b) =
              C ((-conj b) ^ e b) * (X - C (conj b⁻¹)) ^ e b := by
            have h1 := polyStar_pow (n := 1) (k := e b) (p := X - C b) (by simp)
            rw [mul_one, polyStar_X_sub_C_ne_zero hb0, mul_pow, ← map_pow] at h1
            exact h1
          rw [hpb]
          ring
      have hdeg1 : (∏ r ∈ R_in, (X - C r) ^ F.rootMultiplicity r).natDegree ≤
          ∑ r ∈ R_in, F.rootMultiplicity r := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _)]
        simp
      have hdeg2 : (∏ r ∈ R_unit, (X - C r) ^ (F.rootMultiplicity r / 2)).natDegree ≤
          ∑ r ∈ R_unit, F.rootMultiplicity r / 2 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ (fun r _ ↦ (Polynomial.monic_X_sub_C r).pow _)]
        simp
      have hunit_inv : ∀ r ∈ R_unit, conj r⁻¹ = r := by
        intro r hr
        simp only [R_unit, Finset.mem_filter] at hr
        have hmul : r * conj r = 1 := by rw [Complex.mul_conj', hr.2]; norm_num
        rw [map_inv₀, eq_inv_of_mul_eq_one_right hmul, inv_inv]
      have hQ₀_eval0 : conj (Q₀.eval 0) =
          (∏ r ∈ R_in, (-conj r) ^ F.rootMultiplicity r) *
          (∏ r ∈ R_unit, (-conj r) ^ (F.rootMultiplicity r / 2)) := by
        simp only [Q₀, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_pow,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub, map_mul,
          map_prod, map_pow, map_neg]
      have hdm : d - m₀ =
          (∑ r ∈ R_in, F.rootMultiplicity r) + (∑ r ∈ R_unit, F.rootMultiplicity r / 2) :=
        hQ₀_deg.symm.trans hQ₀_deg_sum
      dsimp only [Q₀star, Q₀]
      rw [hdm, polyStar_mul hdeg1 hdeg2,
        hprod_star R_in _ (fun r hr ↦ norm_pos_iff.mp (Finset.mem_filter.mp hr).2.1),
        hprod_star R_unit _ (fun r hr ↦ by
          have h1 := (Finset.mem_filter.mp hr).2
          intro h; rw [h, norm_zero] at h1; norm_num at h1)]
      have hprod_unit_eq :
          ∏ r ∈ R_unit, (X - C (conj r⁻¹)) ^ (F.rootMultiplicity r / 2) =
          ∏ r ∈ R_unit, (X - C r) ^ (F.rootMultiplicity r / 2) :=
        Finset.prod_congr rfl fun r hr ↦ by rw [hunit_inv r hr]
      rw [hprod_unit_eq, hQ₀_eval0, map_mul]
      ring
    let H : ℂ[X] := X ^ m₀ * Q₀ * Q₀star
    have hH_ne : H ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero m₀ Polynomial.X_ne_zero) hQ₀_ne)
      hQ₀star_ne
    have hH_roots : F.roots = H.roots := by
      ext a
      rw [Polynomial.count_roots, Polynomial.count_roots]
      have hstar_mult := fejer_riesz_star_mult hpair Q₀star (conj (Q₀.eval 0))
        ((_root_.map_ne_zero _).mpr hQ₀_zero) R_in R_unit rfl rfl hQ₀star_eq a
      dsimp only [H]
      rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero
          (pow_ne_zero m₀ Polynomial.X_ne_zero) hQ₀_ne) hQ₀star_ne),
        Polynomial.rootMultiplicity_mul (mul_ne_zero
          (pow_ne_zero m₀ Polynomial.X_ne_zero) hQ₀_ne),
        rootMultiplicity_X_pow_eq a m₀, hQ₀_mult a, hstar_mult]
      by_cases ha0 : a = 0
      · subst ha0
        simp [hm₀_def]
      · have hpos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
        rcases lt_trichotomy ‖a‖ 1 with hlt | heq | hgt
        · simp [ha0, hpos, hlt, not_lt.mpr hlt.le, ne_of_lt hlt]
        · obtain ⟨k, hk⟩ := even_rootMultiplicity_on_unitCircle hP hP1 rfl hF0 heq
          have hk' : F.rootMultiplicity a = k + k := hk
          simp only [ha0, ↓reduceIte, heq, lt_self_iff_false, and_false, zero_add]
          rw [hk']
          omega
        · simp [ha0, hgt, not_lt.mpr hgt.le, ne_of_gt hgt]
    have hF_eq_cH : ∃ c : ℂ, F = C c * H := by
      have hF_prod := (IsAlgClosed.splits F).eq_prod_roots
      have hH_prod := (IsAlgClosed.splits H).eq_prod_roots
      have hHlc : H.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hH_ne
      refine ⟨F.leadingCoeff / H.leadingCoeff, ?_⟩
      calc F = C F.leadingCoeff * (F.roots.map (X - C ·)).prod := hF_prod
        _ = C F.leadingCoeff * (H.roots.map (X - C ·)).prod := by rw [hH_roots]
        _ = C (F.leadingCoeff / H.leadingCoeff) *
              (C H.leadingCoeff * (H.roots.map (X - C ·)).prod) := by
            rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hHlc]
        _ = C (F.leadingCoeff / H.leadingCoeff) * H := by rw [← hH_prod]
    obtain ⟨c, hc_eq⟩ := hF_eq_cH
    obtain ⟨θ₁, hθ₁⟩ : ∃ θ₁ : ℝ, F.eval (Complex.exp (I * θ₁)) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hF0 (poly_eq_of_eval_unitCircle fun θ ↦ by simpa using hall θ)
    have hH_eval : ∀ θ : ℝ,
        H.eval (Complex.exp (I * θ)) =
          Complex.exp (I * θ) ^ d * ((‖Q₀.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ) := by
      intro θ
      dsimp only [H, Q₀star]
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        polyStar_eval_exp (le_of_eq hQ₀_deg)]
      have hnorm : Q₀.eval (Complex.exp (I * θ)) * conj (Q₀.eval (Complex.exp (I * θ))) =
          ((‖Q₀.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hpow : Complex.exp (I * θ) ^ m₀ * Complex.exp (I * θ) ^ (d - m₀) =
          Complex.exp (I * θ) ^ d := by
        rw [← pow_add, Nat.add_sub_of_le hm₀_le_d]
      calc Complex.exp (I * θ) ^ m₀ * Q₀.eval (Complex.exp (I * θ)) *
            (Complex.exp (I * θ) ^ (d - m₀) * conj (Q₀.eval (Complex.exp (I * θ))))
          = (Complex.exp (I * θ) ^ m₀ * Complex.exp (I * θ) ^ (d - m₀)) *
              (Q₀.eval (Complex.exp (I * θ)) * conj (Q₀.eval (Complex.exp (I * θ)))) := by ring
        _ = Complex.exp (I * θ) ^ d * ((‖Q₀.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ) := by
            rw [hpow, hnorm]
    have hF_eval_all : ∀ θ : ℝ,
        ((1 - ‖P.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ) =
          c * ((‖Q₀.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ) := by
      intro θ
      have h1 := hF_eval_formula θ
      have h2 : F.eval (Complex.exp (I * θ)) =
          Complex.exp (I * θ) ^ d * (c * ((‖Q₀.eval (Complex.exp (I * θ))‖ ^ 2 : ℝ) : ℂ)) := by
        rw [hc_eq, Polynomial.eval_mul, Polynomial.eval_C, hH_eval θ]
        ring
      exact mul_left_cancel₀ (pow_ne_zero d (Complex.exp_ne_zero _)) (h1.symm.trans h2)
    have hQ₀_θ₁_ne : ‖Q₀.eval (Complex.exp (I * θ₁))‖ ^ 2 ≠ 0 := by
      intro h0
      apply hθ₁
      rw [hc_eq, Polynomial.eval_mul, Polynomial.eval_C, hH_eval θ₁, h0, Complex.ofReal_zero,
        mul_zero, mul_zero]
    have hc_real : c = (((1 - ‖P.eval (Complex.exp (I * θ₁))‖ ^ 2) /
        ‖Q₀.eval (Complex.exp (I * θ₁))‖ ^ 2 : ℝ) : ℂ) := by
      have h := hF_eval_all θ₁
      rw [Complex.ofReal_div]
      exact (eq_div_iff (Complex.ofReal_ne_zero.mpr hQ₀_θ₁_ne)).mpr h.symm
    let r : ℝ := (1 - ‖P.eval (Complex.exp (I * θ₁))‖ ^ 2) / ‖Q₀.eval (Complex.exp (I * θ₁))‖ ^ 2
    have hr_nonneg : 0 ≤ r := by
      refine div_nonneg ?_ (sq_nonneg _)
      have := hP1 θ₁
      nlinarith [norm_nonneg (P.eval (Complex.exp (I * θ₁)))]
    refine ⟨C (Real.sqrt r : ℂ) * Q₀, ?_, fun θ ↦ ?_⟩
    · exact (Polynomial.natDegree_C_mul_le _ _).trans (by omega)
    · have heq := hF_eval_all θ
      rw [hc_real, ← Complex.ofReal_mul] at heq
      have hreal : 1 - ‖P.eval (Complex.exp (I * θ))‖ ^ 2 =
          r * ‖Q₀.eval (Complex.exp (I * θ))‖ ^ 2 := Complex.ofReal_injective heq
      rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_pow, Real.sq_sqrt hr_nonneg]
      linarith

end Papers.arxiv_2411_19152
