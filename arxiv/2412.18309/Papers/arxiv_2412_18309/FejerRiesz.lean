module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nhat A. Nghiem, "Simple Quantum Gradient
   Descent Without Coherent Oracle Access", arXiv:2412.18309, https://arxiv.org/abs/2412.18309.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Basic

/-!
# Real Fejér–Riesz Factorization on the Unit Circle

Self-contained, axiom-free formalization of the real Fejér–Riesz theorem (`fejer_riesz_real`):
every self-reciprocal real polynomial `H ∈ ℝ[X]` of degree `≤ 2d` satisfying
`e^{-i d θ} H(e^{iθ}) ∈ ℝ≥0` for all `θ ∈ ℝ` admits a real spectral factor `B ∈ ℝ[X]` of degree
`≤ d` with `|B(e^{iθ})|² = e^{-i d θ} H(e^{iθ})`.

Used in `Papers.arxiv_2412_18309.QSP` to construct complementary QSP polynomials under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2412_18309

open Polynomial
open scoped ComplexOrder

/-- Self-reciprocal polynomials `H(z) = z^{2d} H(z⁻¹)` have symmetric coefficients
`H.coeff (2*d - k) = H.coeff k`. -/
private theorem coeff_selfReciprocal_eq {d : ℕ} {H : Polynomial ℂ} (hdeg : H.natDegree ≤ 2 * d)
    (hsym : ∀ θ : ℝ,
      H.eval (Complex.exp (-(θ * Complex.I))) =
        Complex.exp (-((2 * d : ℕ) : ℂ) * (θ * Complex.I)) * H.eval (Complex.exp (θ * Complex.I))) :
    ∀ k ≤ 2 * d, H.coeff (2 * d - k) = H.coeff k := by
  let Hrev : Polynomial ℂ :=
    ∑ k ∈ Finset.range (2 * d + 1), C (H.coeff (2 * d - k)) * X ^ k
  have hrev_eval : ∀ θ : ℝ,
      Hrev.eval (Complex.exp (θ * Complex.I)) =
        Complex.exp (((2 * d : ℕ) : ℂ) * (θ * Complex.I)) *
          H.eval (Complex.exp (-(θ * Complex.I))) := by
    intro θ
    change (Polynomial.evalRingHom (Complex.exp (θ * Complex.I))) Hrev = _
    simp only [Hrev, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum,
      Nat.succ_eq_add_one]
    rw [← Finset.sum_range_reflect
      (fun k ↦ Complex.exp (((2 * d : ℕ) : ℂ) * (θ * Complex.I)) *
        (H.coeff k * (Complex.exp (-(θ * Complex.I))) ^ k))
      (2 * d + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : 2 * d + 1 - 1 - k = 2 * d - k := by omega
    rw [hsub]
    have hexp :
        Complex.exp (((2 * d : ℕ) : ℂ) * (θ * Complex.I)) *
            (Complex.exp (-(θ * Complex.I))) ^ (2 * d - k) =
          (Complex.exp (θ * Complex.I)) ^ k := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      have hcast : ((2 * d - k : ℕ) : ℂ) = ((2 * d : ℕ) : ℂ) - (k : ℂ) :=
        Nat.cast_sub hk'
      rw [hcast]
      ring
    calc
      H.coeff (2 * d - k) * Complex.exp (θ * Complex.I) ^ k
        = H.coeff (2 * d - k) *
            (Complex.exp (((2 * d : ℕ) : ℂ) * (θ * Complex.I)) *
              Complex.exp (-(θ * Complex.I)) ^ (2 * d - k)) := by rw [hexp]
      _ = Complex.exp (((2 * d : ℕ) : ℂ) * (θ * Complex.I)) *
            (H.coeff (2 * d - k) * Complex.exp (-(θ * Complex.I)) ^ (2 * d - k)) := by ring
  have heq : Hrev = H := by
    by_contra hne
    have hsub : Hrev - H ≠ 0 := sub_ne_zero.mpr hne
    have hroots : ∀ θ : ℝ, (Hrev - H).eval (Complex.exp (θ * Complex.I)) = 0 := by
      intro θ
      rw [Polynomial.eval_sub, hrev_eval θ, hsym θ, ← mul_assoc, ← Complex.exp_add]
      have hzero : ((2 * d : ℕ) : ℂ) * (θ * Complex.I) +
          -((2 * d : ℕ) : ℂ) * (θ * Complex.I) = 0 := by ring
      rw [hzero, Complex.exp_zero, one_mul, sub_self]
    have hinj : Set.InjOn (fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) (Set.Ioo 0 1) := by
      intro a ha b hb hab
      rw [Complex.exp_eq_exp_iff_exists_int] at hab
      rcases hab with ⟨n, hn⟩
      have hre : a = b + n * (2 * Real.pi) := by
        have him := congrArg Complex.im hn
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, sub_zero, Complex.add_im,
          Complex.intCast_re, Complex.intCast_im, zero_mul, Complex.re_ofNat,
          Complex.im_ofNat] at him
        linarith
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hab1 : |a - b| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
      have hn0 : n = 0 := by
        by_contra hn'
        have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn'
        have h2pi : (0 : ℝ) < 2 * Real.pi := by linarith
        have hge : 2 * Real.pi ≤ |(n : ℝ) * (2 * Real.pi)| := by
          rw [abs_mul, abs_of_pos h2pi]
          nlinarith
        have heq_ab : |a - b| = |(n : ℝ) * (2 * Real.pi)| := by
          congr 1; linarith
        linarith
      rw [hn0, Int.cast_zero, zero_mul, add_zero] at hre
      exact hre
    have hinf : Set.Infinite ((fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) '' Set.Ioo 0 1) :=
      (Set.Ioo_infinite zero_lt_one).image hinj
    have hsubFin : ((fun θ : ℝ ↦ Complex.exp (θ * Complex.I)) '' Set.Ioo 0 1) ⊆
        (Hrev - H).roots.toFinset := by
      rintro z ⟨θ, _, rfl⟩
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hsub]
      exact hroots θ
    exact hinf ((Finset.finite_toSet _).subset hsubFin)
  intro k hk
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) heq
  have hrev_c : Hrev.coeff k = H.coeff (2 * d - k) := by
    change (Polynomial.lcoeff ℂ k) Hrev = _
    simp only [Hrev, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range,
      Nat.lt_succ_of_le hk, ite_true]
  rw [hrev_c] at hc
  exact hc

/-- Self-reciprocal evaluation identity for all nonzero `z : ℂ`. -/
private theorem eval_inv_selfReciprocal {d : ℕ} {H : Polynomial ℂ} (hdeg : H.natDegree ≤ 2 * d)
    (hsym : ∀ k ≤ 2 * d, H.coeff (2 * d - k) = H.coeff k) {z : ℂ} (hz : z ≠ 0) :
    H.eval z = z ^ (2 * d) * H.eval z⁻¹ := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.mul_sum]
  rw [← Finset.sum_range_reflect (fun k ↦ z ^ (2 * d) * (H.coeff k * z⁻¹ ^ k)) (2 * d + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk' : k ≤ 2 * d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : 2 * d + 1 - 1 - k = 2 * d - k := by omega
  rw [hsub, hsym k hk']
  have hpow : z ^ (2 * d) * z⁻¹ ^ (2 * d - k) = z ^ k := by
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hz), ← pow_add,
      Nat.add_sub_of_le hk']
  calc
    H.coeff k * z ^ k = H.coeff k * (z ^ (2 * d) * z⁻¹ ^ (2 * d - k)) := by rw [hpow]
    _ = z ^ (2 * d) * (H.coeff k * z⁻¹ ^ (2 * d - k)) := by ring

/-- For a nonzero self-reciprocal polynomial `H`, `rootMultiplicity r⁻¹ H = rootMultiplicity r H`
for every `r ≠ 0`. -/
private theorem rootMultiplicity_inv_of_selfReciprocal {d : ℕ} {H : Polynomial ℂ}
    (hH : H ≠ 0) (hdeg : H.natDegree ≤ 2 * d)
    (hsym : ∀ k ≤ 2 * d, H.coeff (2 * d - k) = H.coeff k) {r : ℂ} (hr : r ≠ 0) :
    H.rootMultiplicity r⁻¹ = H.rootMultiplicity r := by
  have hle : ∀ s : ℂ, s ≠ 0 → H.rootMultiplicity s ≤ H.rootMultiplicity s⁻¹ := by
    intro s hs
    set m := H.rootMultiplicity s
    rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd H hH s with ⟨Q, hQ, _⟩
    have hQ0 : Q ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hQ
      exact hH hQ
    have hdegQ : Q.natDegree ≤ 2 * d - m := by
      have hdm : H.natDegree = m + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (pow_ne_zero m (Polynomial.X_sub_C_ne_zero s)) hQ0,
          Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
      omega
    let Qrev : Polynomial ℂ :=
      ∑ k ∈ Finset.range (2 * d - m + 1), C (Q.coeff (2 * d - m - k)) * X ^ k
    have hfactor : H = (X - C s⁻¹) ^ m * (C ((-s) ^ m) * Qrev) := by
      have heval : ∀ z : ℂ, z ≠ 0 →
          H.eval z = ((X - C s⁻¹) ^ m * (C ((-s) ^ m) * Qrev)).eval z := by
        intro z hz
        rw [eval_inv_selfReciprocal hdeg hsym hz, hQ]
        simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        have hQrev : Qrev.eval z = z ^ (2 * d - m) * Q.eval z⁻¹ := by
          change (Polynomial.evalRingHom z) Qrev = _
          simp only [Qrev, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdegQ), Finset.mul_sum]
          rw [← Finset.sum_range_reflect (fun k ↦ z ^ (2 * d - m) * (Q.coeff k * z⁻¹ ^ k))
            (2 * d - m + 1)]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk' : k ≤ 2 * d - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have hsub : 2 * d - m + 1 - 1 - k = 2 * d - m - k := by omega
          rw [hsub]
          have hpow : z ^ (2 * d - m) * z⁻¹ ^ (2 * d - m - k) = z ^ k := by
            rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hz), ← pow_add,
              Nat.add_sub_of_le hk']
          calc
            Q.coeff (2 * d - m - k) * z ^ k
              = Q.coeff (2 * d - m - k) * (z ^ (2 * d - m) * z⁻¹ ^ (2 * d - m - k)) := by rw [hpow]
            _ = z ^ (2 * d - m) * (Q.coeff (2 * d - m - k) * z⁻¹ ^ (2 * d - m - k)) := by ring
        rw [hQrev]
        have hmle : m ≤ 2 * d := by
          have := Polynomial.natDegree_le_of_dvd (show (X - C s) ^ m ∣ H from ⟨Q, hQ⟩) hH
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one] at this
          omega
        have hlin : z * (z⁻¹ - s) = (-s) * (z - s⁻¹) := by
          field_simp [hz, hs]
          ring
        calc
          z ^ (2 * d) * ((z⁻¹ - s) ^ m * Q.eval z⁻¹)
            = z ^ (2 * d - m) * (z ^ m * (z⁻¹ - s) ^ m) * Q.eval z⁻¹ := by
                rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hmle]
          _ = z ^ (2 * d - m) * (z * (z⁻¹ - s)) ^ m * Q.eval z⁻¹ := by rw [mul_pow]
          _ = z ^ (2 * d - m) * ((-s) * (z - s⁻¹)) ^ m * Q.eval z⁻¹ := by rw [hlin]
          _ = (z - s⁻¹) ^ m * ((-s) ^ m * (z ^ (2 * d - m) * Q.eval z⁻¹)) := by
                rw [mul_pow]; ring
      have hdiff : H - (X - C s⁻¹) ^ m * (C ((-s) ^ m) * Qrev) = 0 := by
        by_contra hne
        have hsubFin : (Set.univ \ {(0 : ℂ)}) ⊆
            (H - (X - C s⁻¹) ^ m * (C ((-s) ^ m) * Qrev)).roots.toFinset := by
          intro z hz
          have hz0 : z ≠ 0 := by simpa using hz.2
          rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne,
            Polynomial.IsRoot.def, Polynomial.eval_sub, heval z hz0, sub_self]
        have hinf : (Set.univ \ {(0 : ℂ)}).Infinite :=
          Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ))
        exact hinf ((Finset.finite_toSet _).subset hsubFin)
      exact sub_eq_zero.mp hdiff
    exact (Polynomial.le_rootMultiplicity_iff hH).mpr ⟨C ((-s) ^ m) * Qrev, hfactor⟩
  exact le_antisymm (by simpa using hle r⁻¹ (inv_ne_zero hr)) (hle r hr)

/-- Real polynomial mapped to `ℂ` has conjugate-symmetric root multiplicities. -/
private theorem rootMultiplicity_star_of_real {H : Polynomial ℝ} (r : ℂ) :
    (H.map (algebraMap ℝ ℂ)).rootMultiplicity (star r) =
      (H.map (algebraMap ℝ ℂ)).rootMultiplicity r := by
  let Hc := H.map (algebraMap ℝ ℂ)
  have hmap : Hc.map (starRingEnd ℂ) = Hc := by
    rw [Polynomial.map_map]
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext x; simp
    rw [hcomp]
  by_cases hH : Hc = 0
  · simp [Hc, hH]
  · have hle : ∀ s : ℂ, Hc.rootMultiplicity s ≤ Hc.rootMultiplicity (star s) := by
      intro s
      rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Hc hH s with ⟨Q, hQ, _⟩
      have hdvd : (X - C (star s)) ^ Hc.rootMultiplicity s ∣ Hc := by
        refine ⟨Q.map (starRingEnd ℂ), ?_⟩
        have := congrArg (Polynomial.map (starRingEnd ℂ)) hQ
        simpa [hmap, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
          Polynomial.map_X, Polynomial.map_C] using this
      exact (Polynomial.le_rootMultiplicity_iff hH).mpr hdvd
    exact le_antisymm (by simpa using hle (star r)) (hle r)

/-- Every unit-circle root of a nonnegative real trigonometric polynomial has even multiplicity. -/
private theorem even_rootMultiplicity_on_unit_circle {d : ℕ} {H : Polynomial ℂ} (hH : H ≠ 0)
    (hpos : ∀ θ : ℝ, ∃ v : ℝ, 0 ≤ v ∧
      H.eval (Complex.exp (θ * Complex.I)) =
        Complex.exp ((d : ℂ) * (θ * Complex.I)) * (v : ℂ))
    {r : ℂ} (hr : ‖r‖ = 1) :
    Even (H.rootMultiplicity r) := by
  set m := H.rootMultiplicity r
  rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd H hH r with ⟨Q, hQ, hndvd⟩
  have hQr : Q.eval r ≠ 0 := by
    intro h0
    exact hndvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hr_eq : r = Complex.exp ((Complex.arg r : ℂ) * Complex.I) := by
    have h := Complex.norm_mul_exp_arg_mul_I r
    rw [hr, Complex.ofReal_one, one_mul] at h
    exact h.symm
  set θ₀ : ℝ := Complex.arg r
  let ψ : ℝ → ℂ := fun t ↦
    Complex.I ^ m *
      Complex.exp (((m : ℂ) * ((θ₀ + t / 2 : ℝ) : ℂ) -
        (d : ℂ) * ((θ₀ + t : ℝ) : ℂ)) * Complex.I) *
      Q.eval (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))
  have hψ_cont : Continuous ψ := by
    have h1 : Continuous (fun t : ℝ ↦
        Complex.exp (((m : ℂ) * ((θ₀ + t / 2 : ℝ) : ℂ) -
          (d : ℂ) * ((θ₀ + t : ℝ) : ℂ)) * Complex.I)) := by
      fun_prop
    have h2 : Continuous (fun t : ℝ ↦
        Q.eval (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I))) :=
      Q.continuous.comp (by fun_prop)
    exact (continuous_const.mul h1).mul h2
  have hψ_eq : ∀ t : ℝ, ∃ v : ℝ, 0 ≤ v ∧
      ((2 * Real.sin (t / 2)) ^ m : ℝ) * ψ t = (v : ℂ) := by
    intro t
    rcases hpos (θ₀ + t) with ⟨v, hv0, hv⟩
    refine ⟨v, hv0, ?_⟩
    have hsub : Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I) - r =
        Complex.exp (((θ₀ + t / 2 : ℝ) : ℂ) * Complex.I) *
          (Complex.I * ((2 * Real.sin (t / 2) : ℝ) : ℂ)) := by
      rw [hr_eq]
      have hsin : Complex.exp (((t / 2 : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((t / 2 : ℝ) : ℂ) * Complex.I)) =
          Complex.I * ((2 * Real.sin (t / 2) : ℝ) : ℂ) := by
        have hneg : -(((t / 2 : ℝ) : ℂ) * Complex.I) = (((-(t / 2) : ℝ) : ℂ) * Complex.I) := by
          push_cast; ring
        rw [hneg, Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin,
          Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      rw [← hsin, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> (push_cast; ring)
    have hHeval : H.eval (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I)) =
        (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I) - r) ^ m *
          Q.eval (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I)) := by
      rw [hQ, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
    have hcancel :
        Complex.exp (-((d : ℂ) * (((θ₀ + t : ℝ) : ℂ) * Complex.I))) *
          H.eval (Complex.exp (((θ₀ + t : ℝ) : ℂ) * Complex.I)) = (v : ℂ) := by
      rw [hv, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
    rw [← hcancel, hHeval, hsub, mul_pow, mul_pow]
    have hexp :
        Complex.exp (((m : ℂ) * ((θ₀ + t / 2 : ℝ) : ℂ) -
            (d : ℂ) * ((θ₀ + t : ℝ) : ℂ)) * Complex.I) =
        Complex.exp (-((d : ℂ) * (((θ₀ + t : ℝ) : ℂ) * Complex.I))) *
          Complex.exp (((θ₀ + t / 2 : ℝ) : ℂ) * Complex.I) ^ m := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; ring
    simp only [ψ, hexp]
    push_cast
    ring
  by_contra hnotEven
  have hodd : Odd m := Nat.not_even_iff_odd.mp hnotEven
  have hpos_right : ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi, 0 ≤ (ψ t).re ∧ (ψ t).im = 0 := by
    intro t ht
    rcases hψ_eq t with ⟨v, hv0, hv⟩
    have hsin : 0 < 2 * Real.sin (t / 2) := by
      have : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1])
        (by linarith [ht.2, Real.pi_pos])
      linarith
    have hpow : 0 < (2 * Real.sin (t / 2)) ^ m := pow_pos hsin m
    have hψ_val : ψ t = ((v / (2 * Real.sin (t / 2)) ^ m : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hpow))
      rw [hv, ← Complex.ofReal_mul, mul_div_cancel₀ _ (ne_of_gt hpow)]
    rw [hψ_val]
    exact ⟨div_nonneg hv0 (le_of_lt hpow), Complex.ofReal_im _⟩
  have hneg_left : ∀ t ∈ Set.Ioo (-Real.pi) (0 : ℝ), (ψ t).re ≤ 0 ∧ (ψ t).im = 0 := by
    intro t ht
    rcases hψ_eq t with ⟨v, hv0, hv⟩
    have hsin : 2 * Real.sin (t / 2) < 0 := by
      have : 0 < Real.sin (-(t / 2)) := Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.2])
        (by linarith [ht.1, Real.pi_pos])
      rw [Real.sin_neg] at this
      linarith
    have hpow : (2 * Real.sin (t / 2)) ^ m < 0 := hodd.pow_neg hsin
    have hψ_val : ψ t = ((v / (2 * Real.sin (t / 2)) ^ m : ℝ) : ℂ) := by
      apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_lt hpow))
      rw [hv, ← Complex.ofReal_mul, mul_div_cancel₀ _ (ne_of_lt hpow)]
    rw [hψ_val]
    exact ⟨div_nonpos_of_nonneg_of_nonpos hv0 (le_of_lt hpow), Complex.ofReal_im _⟩
  have hre_ge : 0 ≤ (ψ 0).re := by
    have hten : Filter.Tendsto (fun t ↦ (ψ t).re) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ 0).re) :=
      (Complex.continuous_re.comp hψ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hten ?_
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht using (hpos_right t ht).1
  have hre_le : (ψ 0).re ≤ 0 := by
    have hten : Filter.Tendsto (fun t ↦ (ψ t).re) (nhdsWithin 0 (Set.Iio 0)) (nhds (ψ 0).re) :=
      (Complex.continuous_re.comp hψ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hten ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr Real.pi_pos)] with t ht using
      (hneg_left t ht).1
  have him_eq : (ψ 0).im = 0 := by
    have hten : Filter.Tendsto (fun t ↦ (ψ t).im) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ψ 0).im) :=
      (Complex.continuous_im.comp hψ_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hconst : Filter.Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      tendsto_const_nhds
    have hev : (fun t ↦ (ψ t).im) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht using (hpos_right t ht).2
    exact tendsto_nhds_unique hten (hconst.congr' hev.symm)
  have hψ0 : ψ 0 = 0 := Complex.ext (le_antisymm hre_le hre_ge) him_eq
  have hψ0_ne : ψ 0 ≠ 0 := by
    simp only [ψ, zero_div, add_zero]
    rw [← hr_eq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero m Complex.I_ne_zero) (Complex.exp_ne_zero _)) hQr
  exact hψ0_ne hψ0

/-- Real Fejér–Riesz theorem: if `H ∈ ℝ[X]` has `natDegree ≤ 2*d` and
`e^{-i d θ} H(e^{iθ}) ∈ ℝ≥0` for all `θ`, then there exists `B ∈ ℝ[X]` of degree `≤ d` such that
`|B(e^{iθ})|² = e^{-i d θ} H(e^{iθ})` for all `θ : ℝ`. -/
theorem fejer_riesz_real {d : ℕ} (H : Polynomial ℝ) (hdeg : H.natDegree ≤ 2 * d)
    (hpos : ∀ θ : ℝ, ∃ v : ℝ, 0 ≤ v ∧
      (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (θ * Complex.I)) =
        Complex.exp ((d : ℂ) * (θ * Complex.I)) * (v : ℂ)) :
    ∃ B : Polynomial ℝ, B.natDegree ≤ d ∧
      ∀ θ : ℝ,
        Complex.exp ((d : ℂ) * (θ * Complex.I)) *
            ((‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (θ * Complex.I))‖ ^ 2 : ℝ) : ℂ) =
          (H.map (algebraMap ℝ ℂ)).eval (Complex.exp (θ * Complex.I)) := by
  classical
  let Hc : Polynomial ℂ := H.map (algebraMap ℝ ℂ)
  by_cases hH0 : H = 0
  · refine ⟨0, by simp, fun θ ↦ ?_⟩
    subst hH0
    simp
  have hHc0 : Hc ≠ 0 := by
    intro h0
    apply hH0
    exact Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
      (by simpa [Hc] using h0)
  have hdegC : Hc.natDegree ≤ 2 * d := by
    rw [Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective (algebraMap ℝ ℂ) from Complex.ofReal_injective)]
    exact hdeg
  have hsym_eval : ∀ θ : ℝ,
      Hc.eval (Complex.exp (-(θ * Complex.I))) =
        Complex.exp (-((2 * d : ℕ) : ℂ) * (θ * Complex.I)) *
          Hc.eval (Complex.exp (θ * Complex.I)) := by
    intro θ
    rcases hpos θ with ⟨v, _, hv⟩
    have hconj : Hc.eval (Complex.exp (-(θ * Complex.I))) =
        star (Hc.eval (Complex.exp (θ * Complex.I))) := by
      have harg : Complex.exp (-(θ * Complex.I)) =
          (starRingEnd ℂ) (Complex.exp (θ * Complex.I)) := by
        rw [← Complex.exp_conj]; simp
      have hmap : Hc.map (starRingEnd ℂ) = Hc := by
        rw [Polynomial.map_map]
        have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext x; simp
        rw [hcomp]
      rw [harg, Complex.star_def]
      conv_lhs => rw [← hmap]
      exact Polynomial.eval_map_apply (f := starRingEnd ℂ) (p := Hc)
        (x := Complex.exp (θ * Complex.I))
    rw [hconj, hv, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
    symm
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have hsym : ∀ k ≤ 2 * d, Hc.coeff (2 * d - k) = Hc.coeff k :=
    coeff_selfReciprocal_eq hdegC hsym_eval
  have hsplits : Hc.Splits := IsAlgClosed.splits Hc
  have hfact := hsplits.eq_prod_roots
  let R : Multiset ℂ := Hc.roots
  have hRcard : R.card = Hc.natDegree := (Polynomial.Splits.natDegree_eq_card_roots hsplits).symm
  let R0 := R.filter (fun r ↦ r = 0)
  let Rin := R.filter (fun r ↦ r ≠ 0 ∧ ‖r‖ < 1)
  let Rout := R.filter (fun r ↦ 1 < ‖r‖)
  let Runit := R.filter (fun r ↦ ‖r‖ = 1)
  have hRpart : R = R0 + Rin + Rout + Runit := by
    ext r
    simp only [R0, Rin, Rout, Runit, Multiset.count_add, Multiset.count_filter]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · rcases lt_trichotomy ‖r‖ 1 with hlt | heq | hgt
      · simp [hr0, hlt, ne_of_lt hlt, not_lt_of_gt hlt]
      · simp [hr0, heq]
      · simp [hr0, hgt, ne_of_gt hgt, not_lt_of_gt hgt]
  have hR0_card : R0.card = Hc.rootMultiplicity 0 := by
    have : R0 = Multiset.replicate (R.count 0) 0 := by
      ext x
      by_cases hx : x = 0
      · subst hx; simp [R0]
      · simp [R0, Multiset.count_replicate, hx, Ne.symm hx]
    rw [this, Multiset.card_replicate, Polynomial.count_roots]
  have hnatDeg_eq : Hc.natDegree = 2 * d - R0.card := by
    rw [hR0_card]
    set k0 := Hc.rootMultiplicity 0
    have hk0_le : k0 ≤ Hc.natDegree := by
      rw [← hRcard]
      simpa [k0, R, Polynomial.count_roots] using Multiset.count_le_card (0 : ℂ) R
    have hcoeff_k0 : Hc.coeff k0 ≠ 0 := by
      rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Hc hHc0 0 with ⟨Q, hQ, hnd⟩
      have hQ0 : Q.eval 0 ≠ 0 := fun h ↦ hnd (Polynomial.dvd_iff_isRoot.mpr h)
      have hc : Hc.coeff k0 = Q.coeff 0 := by
        rw [hQ, map_zero, sub_zero]
        simpa [k0] using Polynomial.coeff_X_pow_mul Q k0 0
      rw [hc]
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hQ0
    have hcoeff_lt : ∀ j < k0, Hc.coeff j = 0 := by
      intro j hj
      rcases Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Hc hHc0 0 with ⟨Q, hQ, _⟩
      rw [hQ, map_zero, sub_zero, Polynomial.coeff_X_pow_mul']
      have hnotle : ¬ Hc.rootMultiplicity 0 ≤ j := by omega
      simp only [hnotle, ite_false]
    have h2dk0 : Hc.coeff (2 * d - k0) ≠ 0 := by
      rw [hsym k0 (by omega)]
      exact hcoeff_k0
    have hle1 : 2 * d - k0 ≤ Hc.natDegree := Polynomial.le_natDegree_of_ne_zero h2dk0
    have hle2 : Hc.natDegree ≤ 2 * d - k0 := by
      by_contra hgt
      push Not at hgt
      have hne := Polynomial.leadingCoeff_ne_zero.mpr hHc0
      have hlt : 2 * d - Hc.natDegree < k0 := by omega
      have h0 : Hc.coeff Hc.natDegree = 0 := by
        rw [← hsym Hc.natDegree hdegC]
        exact hcoeff_lt _ hlt
      exact hne h0
    exact le_antisymm hle2 hle1
  have hmirror : Rin.map (fun r ↦ (star r)⁻¹) = Rout := by
    ext s
    rw [Multiset.count_map]
    by_cases hs : 1 < ‖s‖
    · have hs0 : s ≠ 0 := by
        rintro rfl; simp at hs; linarith
      have hsm_norm : ‖(star s)⁻¹‖ < 1 := by
        rw [norm_inv, norm_star]
        exact inv_lt_one_of_one_lt₀ hs
      have hsm0 : (star s)⁻¹ ≠ 0 := inv_ne_zero (star_ne_zero.mpr hs0)
      have hfilt : (Rin.filter (fun r ↦ s = (star r)⁻¹)) =
          Multiset.replicate (Rin.count (star s)⁻¹) (star s)⁻¹ := by
        ext r
        by_cases hr : r = (star s)⁻¹
        · subst hr
          simp [inv_inv]
        · have hne : s ≠ (star r)⁻¹ := by
            intro heq
            apply hr
            rw [heq, star_inv₀, star_star, inv_inv]
          rw [Multiset.count_filter, Multiset.count_replicate]
          simp only [eq_false hne, eq_false (Ne.symm hr), ite_false]
      rw [hfilt, Multiset.card_replicate]
      simp only [Rin, Rout, Multiset.count_filter, eq_true hsm0, eq_true hsm_norm, and_self,
        eq_true hs, ite_true]
      rw [Polynomial.count_roots, Polynomial.count_roots,
        rootMultiplicity_inv_of_selfReciprocal hHc0 hdegC hsym (star_ne_zero.mpr hs0),
        rootMultiplicity_star_of_real (H := H)]
    · simp only [Rout, Multiset.count_filter, hs, ite_false]
      rw [Multiset.card_eq_zero, Multiset.filter_eq_nil]
      intro r hr heq
      have hrin := (Multiset.mem_filter.mp hr).2
      have hgt : 1 < ‖s‖ := by
        rw [heq, norm_inv, norm_star]
        exact (one_lt_inv₀ (norm_pos_iff.mpr hrin.1)).mpr hrin.2
      exact hs hgt
  have hRin_conj : Rin.map (starRingEnd ℂ) = Rin := by
    ext s
    rw [Multiset.count_map]
    have hfilt : Rin.filter (fun r ↦ s = (starRingEnd ℂ) r) =
        Multiset.replicate (Rin.count (star s)) (star s) := by
      ext r
      by_cases hr : r = star s
      · subst hr; simp
      · have hne : s ≠ (starRingEnd ℂ) r := by
          intro h; apply hr; rw [h, Complex.star_def, Complex.conj_conj]
        rw [Multiset.count_filter, Multiset.count_replicate]
        simp only [eq_false hne, eq_false (Ne.symm hr), ite_false]
    rw [hfilt, Multiset.card_replicate]
    simp only [Rin, Multiset.count_filter, star_ne_zero, norm_star]
    by_cases hs : s ≠ 0 ∧ ‖s‖ < 1
    · simp only [eq_true hs.1, eq_true hs.2, and_self, ite_true]
      simpa only [R, Hc, Polynomial.count_roots] using rootMultiplicity_star_of_real (H := H) s
    · simp [hs]
  let Sunit : Finset ℂ := Runit.toFinset
  let RunitHalf : Multiset ℂ :=
    Sunit.val.bind (fun r ↦ Multiset.replicate (Hc.rootMultiplicity r / 2) r)
  have hRunit_eq : RunitHalf + RunitHalf = Runit := by
    ext r
    simp only [Multiset.count_add, RunitHalf, Multiset.count_bind, Multiset.count_replicate]
    have hsum : (Sunit.val.map (fun a ↦ if a = r then Hc.rootMultiplicity a / 2 else 0)).sum =
        if r ∈ Sunit then Hc.rootMultiplicity r / 2 else 0 := by
      have : (Sunit.val.map (fun a ↦ if a = r then Hc.rootMultiplicity a / 2 else 0)).sum =
          ∑ a ∈ Sunit, if a = r then Hc.rootMultiplicity a / 2 else 0 := rfl
      rw [this]
      by_cases hr : r ∈ Sunit
      · rw [Finset.sum_eq_single r]
        · simp [hr]
        · intro a _ har; simp [har]
        · intro hmem; exact (hmem hr).elim
      · simp only [hr, ite_false]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        have hne : a ≠ r := fun h ↦ hr (h ▸ ha)
        simp [hne]
    rw [hsum]
    by_cases hr : r ∈ Sunit
    · have hrU : r ∈ Runit := Multiset.mem_toFinset.mp hr
      have hr1 : ‖r‖ = 1 := (Multiset.mem_filter.mp hrU).2
      have heven := even_rootMultiplicity_on_unit_circle hHc0 hpos hr1
      rcases heven with ⟨k, hk⟩
      simp only [hr, ite_true, Runit, R, Multiset.count_filter, hr1, Polynomial.count_roots]
      omega
    · have hrU : r ∉ Runit := fun h ↦ hr (Multiset.mem_toFinset.mpr h)
      simp [hr, Multiset.count_eq_zero.mpr hrU]
  have hRunitHalf_conj : RunitHalf.map (starRingEnd ℂ) = RunitHalf := by
    ext s
    rw [Multiset.count_map]
    have hfilt : RunitHalf.filter (fun r ↦ s = (starRingEnd ℂ) r) =
        Multiset.replicate (RunitHalf.count (star s)) (star s) := by
      ext r
      by_cases hr : r = star s
      · subst hr; simp
      · have hne : s ≠ (starRingEnd ℂ) r := by
          intro h; apply hr; rw [h, Complex.star_def, Complex.conj_conj]
        rw [Multiset.count_filter, Multiset.count_replicate]
        simp only [eq_false hne, eq_false (Ne.symm hr), ite_false]
    rw [hfilt, Multiset.card_replicate]
    have h2 := congrArg (Multiset.count (star s)) hRunit_eq
    have h2' := congrArg (Multiset.count s) hRunit_eq
    simp only [Multiset.count_add] at h2 h2'
    have hRunit_eq_cnt : Runit.count (star s) = Runit.count s := by
      simp only [Runit, Multiset.count_filter, norm_star]
      by_cases hs : ‖s‖ = 1
      · simp only [hs, ite_true]
        simpa only [R, Hc, Polynomial.count_roots] using rootMultiplicity_star_of_real (H := H) s
      · simp [hs]
    omega
  let Rhalf : Multiset ℂ := Rin + RunitHalf
  let B₀ : Polynomial ℂ := (Rhalf.map (fun r ↦ X - C r)).prod
  have hB0_conj : B₀.map (starRingEnd ℂ) = B₀ := by
    simp only [B₀, Polynomial.map_multiset_prod, Multiset.map_map]
    have hmap : Rhalf.map (starRingEnd ℂ) = Rhalf := by
      simp [Rhalf, hRin_conj, hRunitHalf_conj]
    conv_rhs => rw [← hmap]
    rw [Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    simp [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  have hB0_deg : B₀.natDegree = Rhalf.card := by
    have hmon : ∀ p ∈ Rhalf.map (fun r ↦ X - C r), p.Monic := by
      intro p hp
      rcases Multiset.mem_map.mp hp with ⟨r, _, rfl⟩
      exact Polynomial.monic_X_sub_C r
    rw [Polynomial.natDegree_multiset_prod_of_monic _ hmon]
    simp
  have hRhalf_card : Rhalf.card ≤ d := by
    have hcard_eq : R.card = R0.card + Rin.card + Rout.card + Runit.card := by
      rw [hRpart]; simp [add_assoc]
    have hRout_card : Rout.card = Rin.card := by
      rw [← hmirror, Multiset.card_map]
    have hRunit_card : Runit.card = 2 * RunitHalf.card := by
      rw [← hRunit_eq, Multiset.card_add]; omega
    have htot : 2 * d - R0.card = R0.card + 2 * Rhalf.card := by
      rw [← hnatDeg_eq, ← hRcard, hcard_eq, hRout_card, hRunit_card]
      simp [Rhalf]; omega
    omega
  let Breal : Polynomial ℝ :=
    ∑ k ∈ Finset.range (B₀.natDegree + 1), C (B₀.coeff k).re * X ^ k
  have hBreal_map : Breal.map (algebraMap ℝ ℂ) = B₀ := by
    ext k
    rw [Polynomial.coeff_map]
    have hcoeff_Breal : Breal.coeff k = if k < B₀.natDegree + 1 then (B₀.coeff k).re else 0 := by
      change (Polynomial.lcoeff ℝ k) Breal = _
      simp only [Breal, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
    rw [hcoeff_Breal]
    have him : (B₀.coeff k).im = 0 := by
      have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hB0_conj
      rw [Polynomial.coeff_map] at hc
      have := congrArg Complex.im hc
      simp only [Complex.conj_im] at this
      linarith
    by_cases hk : k < B₀.natDegree + 1
    · simp only [hk, ite_true]
      exact Complex.ext (by simp) (by simp [him])
    · simp only [hk, ite_false, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  let γ : ℝ := Real.sqrt (‖Hc.leadingCoeff‖ * (Rin.map (fun r ↦ ‖r‖⁻¹)).prod)
  have hγ_nonneg : 0 ≤ ‖Hc.leadingCoeff‖ * (Rin.map (fun r ↦ ‖r‖⁻¹)).prod := by
    refine mul_nonneg (norm_nonneg _) (Multiset.prod_nonneg ?_)
    intro x hx
    rcases Multiset.mem_map.mp hx with ⟨r, _, rfl⟩
    exact inv_nonneg.mpr (norm_nonneg r)
  let B : Polynomial ℝ := C γ * Breal
  refine ⟨B, ?_, fun θ ↦ ?_⟩
  · calc
      B.natDegree ≤ (C γ).natDegree + Breal.natDegree := Polynomial.natDegree_mul_le
      _ = Breal.natDegree := by simp
      _ = B₀.natDegree := by
          rw [← Polynomial.natDegree_map_eq_of_injective
            (show Function.Injective (algebraMap ℝ ℂ) from Complex.ofReal_injective), hBreal_map]
      _ ≤ d := by rw [hB0_deg]; exact hRhalf_card
  · rcases hpos θ with ⟨v, hv0, hv⟩
    set z : ℂ := Complex.exp (θ * Complex.I)
    have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hmirror_norm : ∀ r ∈ Rin, ‖z - (star r)⁻¹‖ = ‖z - r‖ * ‖r‖⁻¹ := by
      intro r hr
      have hr0 : r ≠ 0 := (Multiset.mem_filter.mp hr).2.1
      have hsr0 : star r ≠ 0 := star_ne_zero.mpr hr0
      have hcalc : z - (star r)⁻¹ = (z * star r - 1) * (star r)⁻¹ := by
        field_simp [hsr0]
      have hconj : ‖z * star r - 1‖ = ‖z - r‖ := by
        have h1 : z * star z = 1 := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; simp
        have h2 : star (z * star r - 1) = star z * (r - z) := by
          rw [star_sub, star_mul', star_star, star_one, mul_sub, mul_comm (star z) z, h1]
        calc
          ‖z * star r - 1‖ = ‖star (z * star r - 1)‖ := (norm_star _).symm
          _ = ‖star z * (r - z)‖ := by rw [h2]
          _ = ‖star z‖ * ‖r - z‖ := norm_mul _ _
          _ = ‖z - r‖ := by rw [norm_star, hz1, one_mul, norm_sub_rev]
      rw [hcalc, norm_mul, hconj, norm_inv, norm_star]
    have hnorm_H : ‖Hc.eval z‖ = γ ^ 2 * ‖B₀.eval z‖ ^ 2 := by
      have hprod_eval : ∀ M : Multiset ℂ,
          ‖((M.map (fun r ↦ X - C r)).prod).eval z‖ = (M.map (fun r ↦ ‖z - r‖)).prod := by
        intro M
        induction M using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_mul, ih]
      have h1 : ‖Hc.eval z‖ = ‖Hc.leadingCoeff‖ * (R.map (fun r ↦ ‖z - r‖)).prod := by
        conv_lhs => rw [hfact]
        rw [Polynomial.eval_mul, Polynomial.eval_C, norm_mul, hprod_eval]
      have hR0_prod : (R0.map (fun r ↦ ‖z - r‖)).prod = 1 := by
        refine Multiset.prod_eq_one fun x hx ↦ ?_
        rcases Multiset.mem_map.mp hx with ⟨r, hr, rfl⟩
        have hr0 : r = 0 := (Multiset.mem_filter.mp hr).2
        simp [hr0, hz1]
      have hRout_prod : (Rout.map (fun r ↦ ‖z - r‖)).prod =
          (Rin.map (fun r ↦ ‖z - r‖)).prod * (Rin.map (fun r ↦ ‖r‖⁻¹)).prod := by
        rw [← hmirror, Multiset.map_map]
        have hcongr : Rin.map ((fun r ↦ ‖z - r‖) ∘ fun r ↦ (star r)⁻¹) =
            Rin.map (fun r ↦ ‖z - r‖ * ‖r‖⁻¹) := by
          refine Multiset.map_congr rfl fun r hr ↦ ?_
          exact hmirror_norm r hr
        rw [hcongr]
        clear hcongr
        induction Rin using Multiset.induction_on with
        | empty => simp
        | cons a s ih =>
          simp only [Multiset.map_cons, Multiset.prod_cons, ih]
          ring
      have hRunit_prod : (Runit.map (fun r ↦ ‖z - r‖)).prod =
          ((RunitHalf.map (fun r ↦ ‖z - r‖)).prod) ^ 2 := by
        rw [← hRunit_eq, Multiset.map_add, Multiset.prod_add, sq]
      rw [h1, hRpart]
      simp only [Multiset.map_add, Multiset.prod_add, hR0_prod, one_mul, hRout_prod, hRunit_prod]
      rw [Real.sq_sqrt hγ_nonneg, hprod_eval Rhalf]
      simp only [Rhalf, Multiset.map_add, Multiset.prod_add]
      ring
    have hnorm_B : ‖(B.map (algebraMap ℝ ℂ)).eval z‖ ^ 2 = v := by
      have hBmap : B.map (algebraMap ℝ ℂ) = C (γ : ℂ) * B₀ := by
        simp [B, Polynomial.map_mul, Polynomial.map_C, hBreal_map]
      rw [hBmap, Polynomial.eval_mul, Polynomial.eval_C, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, ← hnorm_H]
      rw [hv, norm_mul]
      have he1 : ‖Complex.exp ((d : ℂ) * (θ * Complex.I))‖ = 1 := by
        have : (d : ℂ) * (θ * Complex.I) = (((d : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [he1, one_mul, Complex.norm_real, Real.norm_of_nonneg hv0]
    rw [hnorm_B, ← hv]

end Papers.arxiv_2412_18309
