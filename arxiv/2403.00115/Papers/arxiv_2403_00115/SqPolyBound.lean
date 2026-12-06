module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2403_00115.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RootBound
import CslibFrontier.Foundations.NumberTheory.PrimeDensity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_00115.StepanovSieve

/-!
# Counting Square Values of Integer Polynomials (§4.2)

Unconditional formalization under standard Lean axioms of the polynomial-square results in
Section 4.2 of *PosSLP and Sum of Squares* (`arXiv:2403.00115`):

- `sqPolyRanBound_counterexample_size_zero`: explicit counterexample showing that the literal
  inequality of `cor:sqpolyranbound` (`S(f) < 2^800 * s^5 * 2^(183*s)`) fails at `s = 0` for
  `f(x) = x` (`S(f) = 1`, RHS `= 0`).
- `sqPolyRanBound`: Corollary (`cor:sqpolyranbound`) for every `PolySLP` of size `s ≥ 1` computing
  a non-square polynomial `f ∈ ℤ[X]`, proved unconditionally via Stepanov's polynomial method over
  `𝔽_p`, Turán's second-moment sieve (`StepanovSieve`), and Cauchy/Hadamard resultant bounds.
- `isSquare_poly_iff_forall_eval_isSquare`: Theorem (`thm:whenisfsqr`, Murty 2008 Theorem 4):
  `f ∈ ℤ[X]` is the square of an integer polynomial iff `f(t)` is a perfect square for all `t ∈ ℤ`.
-/

public section

namespace Papers.arxiv_2403_00115

open Polynomial

/-! ### Section 1: Boundary Counterexample at `s = 0` -/

/-- Counterexample showing that `cor:sqpolyranbound` requires `P.size ≥ 1`: for the size-`0`
SLP `P = PolySLP.varX` (`P.eval = X`), `X` is not a square in `ℤ[X]`, yet
`S(X) = |{1 ≤ t ≤ 1 | t is a square}| = 1` while `2^800 * 0^5 * 2^0 = 0`. -/
theorem sqPolyRanBound_counterexample_size_zero :
    ∃ P : PolySLP, P.size = 0 ∧ (¬ ∃ g : ℤ[X], P.eval = g ^ 2) ∧
      {t : ℕ | 1 ≤ t ∧ t ≤ 2 ^ (200 * P.size) ∧
        IsSquareInt (P.eval.eval (t : ℤ))}.ncard = 1 ∧
      2 ^ 800 * P.size ^ 5 * 2 ^ (183 * P.size) = 0 := by
  refine ⟨PolySLP.varX, rfl, ?_, ?_, ?_⟩
  · rintro ⟨g, hg⟩
    have hdeg := congrArg Polynomial.natDegree hg
    simp only [PolySLP.eval_varX, Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
    omega
  · have hset : {t : ℕ | 1 ≤ t ∧ t ≤ 2 ^ (200 * PolySLP.varX.size) ∧
        IsSquareInt (PolySLP.varX.eval.eval (t : ℤ))} = {1} := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, PolySLP.eval_varX, Polynomial.eval_X]
      rw [show PolySLP.varX.size = 0 from rfl, mul_zero, pow_zero]
      constructor
      · intro ⟨h1, h2, _⟩; omega
      · rintro rfl; exact ⟨le_rfl, le_rfl, 1, by norm_num⟩
    rw [hset, Set.ncard_singleton]
  · rw [show PolySLP.varX.size = 0 from rfl]
    simp only [zero_pow (by norm_num : 5 ≠ 0), mul_zero, zero_mul]

/-! ### Section 2: Squarefree Decomposition, Cauchy Root Bound & Resultant Bound -/

section PolyAlgebra

private theorem exists_sq_mul_squarefree_rat (q : ℚ[X]) (hq : q ≠ 0) :
    ∃ a b : ℚ[X], q = a ^ 2 * b ∧ Squarefree b := by
  induction hn : q.natDegree using Nat.strong_induction_on generalizing q with
  | _ d ih =>
    by_cases hsf : Squarefree q
    · exact ⟨1, q, by simp, hsf⟩
    · simp only [Squarefree, not_forall] at hsf
      obtain ⟨p, hp_dvd, hp_nu⟩ := hsf
      obtain ⟨r, rfl⟩ := hp_dvd
      have hp0 : p ≠ 0 := by intro h0; subst h0; simp at hq
      have hr0 : r ≠ 0 := right_ne_zero_of_mul hq
      have hp_deg : 1 ≤ p.natDegree := by
        by_contra h0
        have hdeg0 : p.natDegree = 0 := by omega
        have hpC : p = C (p.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
        have hc0 : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [hpC, h, map_zero])
        exact hp_nu (by rw [hpC]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0))
      have hdeg_eq : (p * p * r).natDegree = p.natDegree + p.natDegree + r.natDegree := by
        rw [Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hr0, Polynomial.natDegree_mul hp0 hp0]
      obtain ⟨a, b, rfl, hsf_b⟩ := ih r.natDegree (by omega) r hr0 rfl
      exact ⟨p * a, b, by ring, hsf_b⟩

private theorem exists_clear_denom (q : ℚ[X]) :
    ∃ (M : ℕ) (p : ℤ[X]), 0 < M ∧ C (M : ℚ) * q = p.map (algebraMap ℤ ℚ) := by
  let M : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hM_pos : 0 < M := Finset.prod_pos fun i _ => (q.coeff i).pos
  let p : ℤ[X] := ∑ i ∈ q.support,
    C ((q.coeff i).num * ((M / (q.coeff i).den : ℕ) : ℤ)) * X ^ i
  refine ⟨M, p, hM_pos, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
  have hp_coeff : p.coeff k =
      ∑ i ∈ q.support,
        (C ((q.coeff i).num * ((M / (q.coeff i).den : ℕ) : ℤ)) * X ^ i).coeff k :=
    map_sum (Polynomial.lcoeff ℤ k) _ _
  rw [hp_coeff, map_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  by_cases hk : k ∈ q.support
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte, mul_one, eq_intCast, Int.cast_mul, Int.cast_natCast]
      have hdvd : (q.coeff k).den ∣ M := Finset.dvd_prod_of_mem _ hk
      have hmul : ((q.coeff k).den : ℚ) * ((M / (q.coeff k).den : ℕ) : ℚ) = (M : ℚ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hden_ne : ((q.coeff k).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q.coeff k).pos.ne'
      conv_lhs => rw [← Rat.num_div_den (q.coeff k)]
      field_simp [hden_ne]
      linear_combination ((q.coeff k).num : ℚ) * hmul.symm
    · intro i _ hne; simp [hne.symm]
    · intro h; exact absurd hk h
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
    symm
    exact Finset.sum_eq_zero fun i hi => by
      simp [show k ≠ i from fun h => hk (h ▸ hi)]

private theorem int_exists_sq_mul_squarefree (n : ℤ) :
    ∃ u c : ℤ, n = u ^ 2 * c ∧ ∀ d : ℤ, d ^ 2 ∣ c → d = 1 ∨ d = -1 := by
  induction hn : n.natAbs using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    by_cases h0 : n = 0
    · subst h0; exact ⟨0, 1, by simp, fun d hd => by
        have h1 : d.natAbs ^ 2 ∣ 1 := by
          have := Int.natAbs_dvd_natAbs.mpr hd; simpa [Int.natAbs_pow] using this
        have h2 : d.natAbs = 1 :=
          (Nat.pow_eq_one.mp (Nat.eq_one_of_dvd_one h1)).resolve_right (by norm_num)
        rcases Int.natAbs_eq d with h | h <;> omega⟩
    · by_cases hex : ∃ d : ℤ, 1 < d.natAbs ∧ d ^ 2 ∣ n
      · obtain ⟨d, hd_gt, ⟨m, hm⟩⟩ := hex
        have hm_lt : m.natAbs < n.natAbs := by
          have hmul : n.natAbs = d.natAbs ^ 2 * m.natAbs := by
            rw [hm, Int.natAbs_mul, Int.natAbs_pow]
          have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr (fun h => h0 (by simp [hm, h]))
          have hd2 : 4 ≤ d.natAbs ^ 2 := by nlinarith
          nlinarith
        obtain ⟨u, c, rfl, hcf⟩ := ih m.natAbs (by omega) m rfl
        exact ⟨d * u, c, by rw [hm]; ring, hcf⟩
      · refine ⟨1, n, by simp, fun d hd => ?_⟩
        by_contra hne
        push Not at hne
        have hd0 : d ≠ 0 := by
          intro h; subst h; rw [zero_pow (by norm_num : 2 ≠ 0), zero_dvd_iff] at hd; exact h0 hd
        have hd_gt : 1 < d.natAbs := by
          rcases Int.natAbs_eq d with h | h <;> omega
        exact hex ⟨d, hd_gt, hd⟩

/-- Every nonzero `f ∈ ℤ[X]` factors as `f = g^2 * h` in `ℤ[X]` with `h` squarefree over `ℚ[X]`. -/
private theorem exists_sq_mul_squarefree_int (f : ℤ[X]) (hf : f ≠ 0) :
    ∃ g h : ℤ[X], f = g ^ 2 * h ∧
      IsCoprime (h.map (algebraMap ℤ ℚ)) (h.map (algebraMap ℤ ℚ)).derivative := by
  have hfQ : f.map (algebraMap ℤ ℚ) ≠ 0 := by
    intro h0
    exact hf (Polynomial.map_injective (algebraMap ℤ ℚ)
      (FaithfulSMul.algebraMap_injective ℤ ℚ) (by simpa using h0))
  obtain ⟨aQ, bQ, hfacQ, hsf_bQ⟩ := exists_sq_mul_squarefree_rat (f.map (algebraMap ℤ ℚ)) hfQ
  obtain ⟨Ma, g₁, hMa_pos, hg₁⟩ := exists_clear_denom aQ
  obtain ⟨Mb, h₁, hMb_pos, hh₁⟩ := exists_clear_denom bQ
  have hscaledQ : (C ((Ma ^ 2 * Mb : ℕ) : ℤ) * f).map (algebraMap ℤ ℚ) =
      (g₁ ^ 2 * h₁).map (algebraMap ℤ ℚ) := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_mul, Polynomial.map_pow,
      ← hg₁, ← hh₁, hfacQ]
    simp only [eq_intCast, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow]
    ring
  have hscaled : C ((Ma ^ 2 * Mb : ℕ) : ℤ) * f = g₁ ^ 2 * h₁ :=
    Polynomial.map_injective (algebraMap ℤ ℚ) (FaithfulSMul.algebraMap_injective ℤ ℚ) hscaledQ
  have hM_ne : ((Ma ^ 2 * Mb : ℕ) : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
  have hprod_ne : g₁ ^ 2 * h₁ ≠ 0 := by
    rw [← hscaled]; exact mul_ne_zero (Polynomial.C_ne_zero.mpr hM_ne) hf
  have hprim : f.primPart = g₁.primPart ^ 2 * h₁.primPart := by
    have h1 := congrArg Polynomial.primPart hscaled
    have hC_prim : (C ((Ma ^ 2 * Mb : ℕ) : ℤ)).primPart = 1 := by
      have hpos : (0 : ℤ) < ((Ma ^ 2 * Mb : ℕ) : ℤ) := by positivity
      have hcontent : (C ((Ma ^ 2 * Mb : ℕ) : ℤ)).content = ((Ma ^ 2 * Mb : ℕ) : ℤ) := by
        rw [Polynomial.content_C, Int.normalize_of_nonneg hpos.le]
      have heq := Polynomial.eq_C_content_mul_primPart (C ((Ma ^ 2 * Mb : ℕ) : ℤ))
      rw [hcontent] at heq
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hM_ne) (by simpa using heq.symm)
    have hg1sq : g₁ * g₁ ≠ 0 := by
      rw [← sq]; exact left_ne_zero_of_mul hprod_ne
    rw [Polynomial.primPart_mul (mul_ne_zero (Polynomial.C_ne_zero.mpr hM_ne) hf),
      hC_prim, one_mul, Polynomial.primPart_mul hprod_ne, sq,
      Polynomial.primPart_mul hg1sq, ← sq] at h1
    exact h1
  obtain ⟨u, c, huc, _⟩ := int_exists_sq_mul_squarefree f.content
  refine ⟨C u * g₁.primPart, C c * h₁.primPart, ?_, ?_⟩
  · calc f = C f.content * f.primPart := Polynomial.eq_C_content_mul_primPart f
      _ = C (u ^ 2 * c) * (g₁.primPart ^ 2 * h₁.primPart) := by rw [huc, hprim]
      _ = (C u * g₁.primPart) ^ 2 * (C c * h₁.primPart) := by simp [map_mul, map_pow]; ring
  · have hcop_bQ : IsCoprime bQ bQ.derivative := by
      by_contra hncop
      have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd bQ bQ.derivative) := fun hu =>
        hncop (EuclideanDomain.gcd_isUnit_iff.mp hu)
      have hgcd_ne0 : EuclideanDomain.gcd bQ bQ.derivative ≠ 0 := fun h0 => by
        have hb0 : bQ = 0 := EuclideanDomain.gcd_eq_zero_iff.mp h0 |>.1
        rw [hb0, mul_zero] at hfacQ
        exact hfQ hfacQ
      obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd_ne0
      have hp_bQ : p ∣ bQ := hp_dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      have hp_bQ' : p ∣ bQ.derivative := hp_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
      obtain ⟨r, hr⟩ := hp_bQ
      have hder : bQ.derivative = p.derivative * r + p * r.derivative := by
        rw [hr, Polynomial.derivative_mul]
      have hp_pr : p ∣ p.derivative * r := by
        rw [hder] at hp_bQ'
        exact (dvd_add_left (dvd_mul_right p r.derivative)).mp hp_bQ'
      have hp_r : p ∣ r := hp_irr.separable.dvd_of_dvd_mul_left hp_pr
      obtain ⟨s, rfl⟩ := hp_r
      exact hp_irr.not_isUnit (hsf_bQ p ⟨s, by rw [hr]; ring⟩)
    have hMb_ne : (Mb : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hMb_pos.ne'
    have hh1_ne : h₁ ≠ 0 := right_ne_zero_of_mul hprod_ne
    have hcont_ne : (h₁.content : ℚ) ≠ 0 :=
      Int.cast_ne_zero.mpr (Polynomial.content_eq_zero_iff.not.mpr hh1_ne)
    have hc_ne : (c : ℚ) ≠ 0 := by
      intro hc0
      have hc0' : c = 0 := Int.cast_eq_zero.mp hc0
      have : f.content = 0 := by rw [huc, hc0', mul_zero]
      exact hf (Polynomial.content_eq_zero_iff.mp this)
    let lam : ℚ := (c : ℚ) * (Mb : ℚ) / (h₁.content : ℚ)
    have hlam_ne : lam ≠ 0 := div_ne_zero (mul_ne_zero hc_ne hMb_ne) hcont_ne
    have hrel : (C c * h₁.primPart).map (algebraMap ℤ ℚ) = C lam * bQ := by
      have h1 : h₁.map (algebraMap ℤ ℚ) =
          C (h₁.content : ℚ) * h₁.primPart.map (algebraMap ℤ ℚ) := by
        simpa [Polynomial.map_mul, Polynomial.map_C] using
          congrArg (Polynomial.map (algebraMap ℤ ℚ)) (Polynomial.eq_C_content_mul_primPart h₁)
      have h2 : C (h₁.content : ℚ) * (C c * h₁.primPart).map (algebraMap ℤ ℚ) =
          C (h₁.content : ℚ) * (C lam * bQ) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        calc C (h₁.content : ℚ) * (C (c : ℚ) * h₁.primPart.map (algebraMap ℤ ℚ))
            = C (c : ℚ) * (C (h₁.content : ℚ) * h₁.primPart.map (algebraMap ℤ ℚ)) := by ring
          _ = C (c : ℚ) * h₁.map (algebraMap ℤ ℚ) := by rw [← h1]
          _ = C (c : ℚ) * (C (Mb : ℚ) * bQ) := by rw [← hh₁]
          _ = C (h₁.content : ℚ) * (C lam * bQ) := by
              rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
              congr 2; dsimp only [lam]; field_simp [hcont_ne]
      exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcont_ne) h2
    rw [hrel, Polynomial.derivative_C_mul]
    have hcop_lam : IsCoprime (C lam) (C lam * bQ.derivative) :=
      ⟨C lam⁻¹, 0, by rw [← map_mul, inv_mul_cancel₀ hlam_ne, map_one, zero_mul, add_zero]⟩
    have hcop_lamR : IsCoprime bQ (C lam) :=
      ⟨0, C lam⁻¹, by rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hlam_ne, map_one]⟩
    exact hcop_lam.mul_left (hcop_lamR.mul_right hcop_bQ)

/-- Cauchy's root bound over `ℂ`: every root `z` of a nonzero `f ∈ ℤ[X]` with coefficient height
`≤ H` satisfies `‖z‖ ≤ 1 + H`. -/
private theorem norm_root_le_one_add_height {f : ℤ[X]} {H : ℕ}
    (hcoeff : ∀ i, (f.coeff i).natAbs ≤ H) {z : ℂ} (hz : aeval z f = 0) (hf : f ≠ 0) :
    ‖z‖ ≤ 1 + (H : ℝ) := by
  by_cases hz1 : ‖z‖ ≤ 1
  · linarith [Nat.cast_nonneg (α := ℝ) H]
  · push Not at hz1
    set d := f.natDegree
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      have hfC := Polynomial.eq_C_of_natDegree_eq_zero hd0
      rw [hfC, aeval_C] at hz
      have hc0 : f.coeff 0 = 0 := by simpa using hz
      exact hf (by rw [hfC, hc0, map_zero])
    have hlead_ge : (1 : ℝ) ≤ ‖(f.coeff d : ℂ)‖ := by
      have hne : f.coeff d ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
      rw [Complex.norm_intCast]
      have : (1 : ℤ) ≤ |f.coeff d| := by have := abs_pos.mpr hne; omega
      exact_mod_cast this
    have hsum_eq : (f.coeff d : ℂ) * z ^ d =
        -∑ i ∈ Finset.range d, (f.coeff i : ℂ) * z ^ i := by
      have hev : aeval z f = ∑ i ∈ Finset.range (d + 1), (f.coeff i : ℂ) * z ^ i := by
        rw [aeval_eq_sum_range' (Nat.lt_succ_self d)]; simp [Algebra.smul_def]
      rw [hev, Finset.sum_range_succ] at hz
      linear_combination hz
    have hnorm_lhs : ‖z‖ ^ d ≤ ‖(f.coeff d : ℂ) * z ^ d‖ := by
      rw [norm_mul, norm_pow]
      nlinarith [pow_nonneg (norm_nonneg z) d]
    have hnorm_rhs : ‖-∑ i ∈ Finset.range d, (f.coeff i : ℂ) * z ^ i‖ ≤
        (H : ℝ) * ∑ i ∈ Finset.range d, ‖z‖ ^ i := by
      rw [norm_neg, Finset.mul_sum]
      calc ‖∑ i ∈ Finset.range d, (f.coeff i : ℂ) * z ^ i‖
          ≤ ∑ i ∈ Finset.range d, ‖(f.coeff i : ℂ) * z ^ i‖ := norm_sum_le _ _
        _ ≤ ∑ i ∈ Finset.range d, (H : ℝ) * ‖z‖ ^ i := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [norm_mul, norm_pow, Complex.norm_intCast]
            have hci : |(f.coeff i : ℝ)| ≤ (H : ℝ) := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
              exact_mod_cast hcoeff i
            exact mul_le_mul_of_nonneg_right hci (pow_nonneg (norm_nonneg z) i)
    have hgeom : (‖z‖ - 1) * ∑ i ∈ Finset.range d, ‖z‖ ^ i = ‖z‖ ^ d - 1 := by
      simpa [mul_comm] using geom_sum_mul ‖z‖ d
    have hge : ‖z‖ ^ d ≤ (H : ℝ) * ∑ i ∈ Finset.range d, ‖z‖ ^ i := by
      rw [hsum_eq] at hnorm_lhs; exact hnorm_lhs.trans hnorm_rhs
    nlinarith [pow_pos (by linarith : (0 : ℝ) < ‖z‖) d]

/-- Coefficient height bound for any factor `h ∣ f` in `ℤ[X]` from Cauchy's root bound on `f`. -/
private theorem natAbs_coeff_le_of_dvd {f h : ℤ[X]} {H : ℕ} (hf : f ≠ 0) (hdvd : h ∣ f)
    (hH : 1 ≤ H) (hcoeff : ∀ i, (f.coeff i).natAbs ≤ H) :
    ∀ i, (h.coeff i).natAbs ≤ H * (2 + H) ^ h.natDegree := by
  have hh0 : h ≠ 0 := by obtain ⟨q, hq⟩ := hdvd; exact left_ne_zero_of_mul (hq ▸ hf)
  have hlc_le : h.leadingCoeff.natAbs ≤ H := by
    obtain ⟨q, hq⟩ := hdvd
    have hlc_dvd : h.leadingCoeff ∣ f.leadingCoeff := ⟨q.leadingCoeff, by
      rw [hq, Polynomial.leadingCoeff_mul]⟩
    have hne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hlc_dvd)
    exact h1.trans (hcoeff f.natDegree)
  let hC : ℂ[X] := h.map (Int.castRingHom ℂ)
  have hsplit : hC.Splits := IsAlgClosed.splits hC
  have hfac := hsplit.eq_prod_roots
  have hlcC : hC.leadingCoeff = (h.leadingCoeff : ℂ) :=
    Polynomial.leadingCoeff_map_of_injective (f := Int.castRingHom ℂ) Int.cast_injective h
  have hdegC : hC.natDegree = h.natDegree :=
    Polynomial.natDegree_map_eq_of_injective Int.cast_injective h
  have hroots_card : hC.roots.card = h.natDegree := by
    rw [← hdegC]; exact Polynomial.splits_iff_card_roots.mp hsplit
  have hroots_bd : ∀ z ∈ hC.roots, ‖z‖ ≤ 1 + (H : ℝ) := by
    intro z hz
    have hC_ne : hC ≠ 0 := by
      intro h0
      exact hh0 (Polynomial.map_injective _ Int.cast_injective (by simpa [hC] using h0))
    have hzh : aeval z h = 0 := by
      have := (Polynomial.mem_roots hC_ne).mp hz
      simpa [hC, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using this
    obtain ⟨q, rfl⟩ := hdvd
    exact norm_root_le_one_add_height hcoeff (by simp [hzh]) hf
  have hprod_bd : ∀ (S : Multiset ℂ) (R : ℝ), 0 ≤ R → (∀ z ∈ S, ‖z‖ ≤ R) →
      ∀ i, ‖((S.map fun z => X - C z).prod).coeff i‖ ≤ (1 + R) ^ S.card := by
    intro S R hR
    induction S using Multiset.induction_on with
    | empty =>
      intro _ i
      simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
      by_cases hi : i = 0 <;> simp [hi, Polynomial.coeff_one]
    | cons z S ih =>
      intro hbd i
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      have hih := ih fun w hw => hbd w (Multiset.mem_cons_of_mem hw)
      have hz := hbd z (Multiset.mem_cons_self z S)
      set P := (S.map fun w => X - C w).prod
      have hcoeff_eq : ((X - C z) * P).coeff i =
          (if i = 0 then 0 else P.coeff (i - 1)) - z * P.coeff i := by
        rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
        cases i <;> simp [Polynomial.coeff_X_mul]
      rw [hcoeff_eq]
      have h1 : ‖if i = 0 then (0 : ℂ) else P.coeff (i - 1)‖ ≤ (1 + R) ^ S.card := by
        split_ifs
        · rw [norm_zero]; positivity
        · exact hih (i - 1)
      have h2 : ‖z * P.coeff i‖ ≤ R * (1 + R) ^ S.card := by
        rw [norm_mul]
        exact mul_le_mul hz (hih i) (norm_nonneg _) hR
      calc ‖(if i = 0 then 0 else P.coeff (i - 1)) - z * P.coeff i‖
          ≤ ‖if i = 0 then (0 : ℂ) else P.coeff (i - 1)‖ + ‖z * P.coeff i‖ := norm_sub_le _ _
        _ ≤ (1 + R) ^ S.card + R * (1 + R) ^ S.card := add_le_add h1 h2
        _ = (1 + R) * (1 + R) ^ S.card := by ring
  intro i
  have hci : ((h.coeff i).natAbs : ℝ) = ‖hC.coeff i‖ := by
    simp [hC, Polynomial.coeff_map, Complex.norm_intCast]
  have hbd : ‖hC.coeff i‖ ≤ (H : ℝ) * (2 + (H : ℝ)) ^ h.natDegree := by
    rw [hfac, hlcC, Polynomial.coeff_C_mul, norm_mul, Complex.norm_intCast]
    have hlcR : |(h.leadingCoeff : ℝ)| ≤ (H : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      exact_mod_cast hlc_le
    have hp := hprod_bd hC.roots (1 + (H : ℝ)) (by positivity) hroots_bd i
    rw [hroots_card, show (1 : ℝ) + (1 + (H : ℝ)) = 2 + (H : ℝ) by ring] at hp
    exact mul_le_mul hlcR hp (norm_nonneg _) (Nat.cast_nonneg _)
  rw [← hci] at hbd
  exact_mod_cast hbd

/-- Hadamard bound on `|Polynomial.resultant h h.derivative k (k - 1)|`. -/
private theorem natAbs_resultant_deriv_le {h : ℤ[X]} {k Hh : ℕ} (hk : 1 ≤ k)
    (hdeg : h.natDegree = k) (hcoeff : ∀ i, (h.coeff i).natAbs ≤ Hh) :
    (Polynomial.resultant h h.derivative k (k - 1)).natAbs ≤ (2 * k ^ 2 * Hh) ^ (2 * k - 1) := by
  let S : Matrix (Fin (k + (k - 1))) (Fin (k + (k - 1))) ℤ :=
    Polynomial.sylvester h h.derivative k (k - 1)
  have hdim : k + (k - 1) = 2 * k - 1 := by omega
  let A : Matrix (Fin (k + (k - 1))) (Fin (k + (k - 1))) ℂ := S.map (Int.castRingHom ℂ)
  have hhad := Matrix.hadamard_det_sq_le A
  have hdetA : ‖A.det‖ = ((Polynomial.resultant h h.derivative k (k - 1)).natAbs : ℝ) := by
    have hmap : A.det = (S.det : ℂ) := (RingHom.map_det (Int.castRingHom ℂ) S).symm
    rw [hmap, show S.det = Polynomial.resultant h h.derivative k (k - 1) from rfl,
      Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hentry : ∀ i j : Fin (k + (k - 1)), ‖A i j‖ ≤ ((k * Hh : ℕ) : ℝ) := by
    intro i j
    dsimp only [A, Matrix.map_apply, S, Polynomial.sylvester, Matrix.of_apply]
    induction j using Fin.addCases with
    | left j₁ =>
      simp only [Fin.addCases_left]
      split_ifs
      · simp only [eq_intCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast, Polynomial.coeff_derivative]
        have hnat : ((h.coeff (i.1 - j₁.1 + 1)) * ((i.1 - j₁.1 + 1 : ℕ) : ℤ)).natAbs ≤ k * Hh := by
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          by_cases hle : i.1 - j₁.1 + 1 ≤ k
          · exact (Nat.mul_le_mul (hcoeff _) hle).trans_eq (mul_comm Hh k)
          · have h0 : h.coeff (i.1 - j₁.1 + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            simp [h0]
        exact_mod_cast hnat
      · rw [map_zero, norm_zero]; positivity
    | right j₁ =>
      simp only [Fin.addCases_right]
      split_ifs
      · simp only [eq_intCast, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs,
          Int.cast_natCast]
        have hnat : (h.coeff (i.1 - j₁.1)).natAbs ≤ k * Hh :=
          (hcoeff _).trans (Nat.le_mul_of_pos_left Hh (by omega))
        exact_mod_cast hnat
      · rw [map_zero, norm_zero]; positivity
  have hrow : ∀ i : Fin (k + (k - 1)),
      ∑ j : Fin (k + (k - 1)), ‖A i j‖ ^ 2 ≤ ((2 * k ^ 2 * Hh : ℕ) : ℝ) ^ 2 := by
    intro i
    calc ∑ j : Fin (k + (k - 1)), ‖A i j‖ ^ 2
        ≤ ∑ _j : Fin (k + (k - 1)), ((k * Hh : ℕ) : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
      _ = ((k + (k - 1) : ℕ) : ℝ) * ((k * Hh : ℕ) : ℝ) ^ 2 := by simp
      _ ≤ ((2 * k ^ 2 * Hh : ℕ) : ℝ) ^ 2 := by
          have hnat : (k + (k - 1)) * (k * Hh) ^ 2 ≤ (2 * k ^ 2 * Hh) ^ 2 := by
            have hksub : k - 1 ≤ k := Nat.sub_le k 1
            have h1 : k + (k - 1) ≤ 4 * k ^ 2 := by nlinarith
            calc (k + (k - 1)) * (k * Hh) ^ 2
                ≤ (4 * k ^ 2) * (k * Hh) ^ 2 := Nat.mul_le_mul_right _ h1
              _ = (2 * k ^ 2 * Hh) ^ 2 := by ring
          exact_mod_cast hnat
  have hprod : ∏ i : Fin (k + (k - 1)), ∑ j : Fin (k + (k - 1)), ‖A i j‖ ^ 2 ≤
      (((2 * k ^ 2 * Hh : ℕ) : ℝ) ^ (k + (k - 1))) ^ 2 := by
    calc ∏ i : Fin (k + (k - 1)), ∑ j : Fin (k + (k - 1)), ‖A i j‖ ^ 2
        ≤ ∏ _i : Fin (k + (k - 1)), ((2 * k ^ 2 * Hh : ℕ) : ℝ) ^ 2 := by
          gcongr with i _
          exact hrow i
      _ = (((2 * k ^ 2 * Hh : ℕ) : ℝ) ^ 2) ^ (k + (k - 1)) := by simp
      _ = (((2 * k ^ 2 * Hh : ℕ) : ℝ) ^ (k + (k - 1))) ^ 2 := by
          rw [← pow_mul, mul_comm 2 (k + (k - 1)), pow_mul]
  have hsq : (((Polynomial.resultant h h.derivative k (k - 1)).natAbs : ℝ)) ^ 2 ≤
      (((2 * k ^ 2 * Hh : ℕ) : ℝ) ^ (k + (k - 1))) ^ 2 := by
    rw [← hdetA]; exact hhad.trans hprod
  have hnat_sq : ((Polynomial.resultant h h.derivative k (k - 1)).natAbs) ^ 2 ≤
      ((2 * k ^ 2 * Hh) ^ (k + (k - 1))) ^ 2 := by exact_mod_cast hsq
  have hnat_le : (Polynomial.resultant h h.derivative k (k - 1)).natAbs ≤
      (2 * k ^ 2 * Hh) ^ (k + (k - 1)) := by
    by_contra hlt
    push Not at hlt
    have := Nat.pow_lt_pow_left hlt (by norm_num : 2 ≠ 0)
    omega
  rwa [hdim] at hnat_le

/-- If `h ∈ ℤ[X]` has degree `k ≥ 1` and is squarefree over `ℚ[X]`, its resultant with `h'` is
nonzero. -/
private theorem resultant_deriv_ne_zero_of_coprime_rat {h : ℤ[X]} {k : ℕ} (hk : 1 ≤ k)
    (hdeg : h.natDegree = k)
    (hcop : IsCoprime (h.map (algebraMap ℤ ℚ)) (h.map (algebraMap ℤ ℚ)).derivative) :
    Polynomial.resultant h h.derivative k (k - 1) ≠ 0 := by
  let hQ : ℚ[X] := h.map (algebraMap ℤ ℚ)
  have hdegQ : hQ.natDegree = k := by
    rw [Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ), hdeg]
  have hQ0 : hQ ≠ 0 := by intro h0; rw [h0] at hdegQ; simp at hdegQ; omega
  have hdegQ' : hQ.derivative.natDegree = k - 1 := by
    apply le_antisymm
    · exact (Polynomial.natDegree_derivative_le hQ).trans (by omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hk,
        show ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) by exact_mod_cast Nat.sub_add_cancel hk]
      have hlc : hQ.coeff k ≠ 0 := by rw [← hdegQ]; exact Polynomial.leadingCoeff_ne_zero.mpr hQ0
      have hk0 : ((k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero hlc hk0
  have hresQ_ne : Polynomial.resultant hQ hQ.derivative k (k - 1) ≠ 0 := by
    rw [← hdegQ', ← hdegQ]
    intro h0
    exact ((Polynomial.resultant_eq_zero_iff).mp h0).2 hcop
  intro hres0
  apply hresQ_ne
  have hmap := Polynomial.resultant_map_map h h.derivative k (k - 1) (algebraMap ℤ ℚ)
  rw [← Polynomial.derivative_map] at hmap
  rw [hmap, hres0, map_zero]

/-- Good reduction modulo `p`: if `p > k` divides neither `h.leadingCoeff` nor
`resultant h h' k (k - 1)`, then `h mod p` retains degree `k` and is separable over `𝔽_p`. -/
private theorem isCoprime_mod_p_of_not_dvd_resultant {h : ℤ[X]} {k p : ℕ} [Fact p.Prime]
    (hk : 1 ≤ k) (hdeg : h.natDegree = k) (hkp : k < p)
    (hlc : ¬ (p : ℤ) ∣ h.leadingCoeff)
    (hres : ¬ (p : ℤ) ∣ Polynomial.resultant h h.derivative k (k - 1)) :
    (h.map (Int.castRingHom (ZMod p))).natDegree = k ∧
    IsCoprime (h.map (Int.castRingHom (ZMod p))) (h.map (Int.castRingHom (ZMod p))).derivative := by
  let hp : (ZMod p)[X] := h.map (Int.castRingHom (ZMod p))
  have hlc_ne : (h.coeff k : ZMod p) ≠ 0 := by
    intro h0
    apply hlc
    rw [Polynomial.leadingCoeff, hdeg]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0
  have hdeg_p : hp.natDegree = k := by
    apply le_antisymm
    · exact Polynomial.natDegree_map_le.trans hdeg.le
    · apply Polynomial.le_natDegree_of_ne_zero
      simpa [hp, Polynomial.coeff_map] using hlc_ne
  have hdeg_p' : hp.derivative.natDegree = k - 1 := by
    apply le_antisymm
    · exact (Polynomial.natDegree_derivative_le hp).trans (by omega)
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hk,
        show ((k - 1 : ℕ) : ZMod p) + 1 = (k : ZMod p) by
          rw [show ((k - 1 : ℕ) : ZMod p) + 1 = (((k - 1) + 1 : ℕ) : ZMod p) by push_cast; rfl,
            Nat.sub_add_cancel hk]]
      have hk_ne : (k : ZMod p) ≠ 0 := by
        intro h0
        have hdvd := (ZMod.natCast_eq_zero_iff k p).mp h0
        have := Nat.le_of_dvd (by omega) hdvd
        omega
      have hc : hp.coeff k = (h.coeff k : ZMod p) := by simp [hp, Polynomial.coeff_map]
      rw [hc]
      exact mul_ne_zero hlc_ne hk_ne
  have hres_p_ne : Polynomial.resultant hp hp.derivative ≠ 0 := by
    rw [hdeg_p, hdeg_p']
    have hmap := Polynomial.resultant_map_map h h.derivative k (k - 1) (Int.castRingHom (ZMod p))
    rw [← Polynomial.derivative_map] at hmap
    change Polynomial.resultant hp hp.derivative k (k - 1) ≠ 0
    rw [hmap]
    intro h0
    exact hres ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
  have hcop_p : IsCoprime hp hp.derivative := by
    by_contra hncop
    apply hres_p_ne
    rw [Polynomial.resultant_eq_zero_iff]
    refine ⟨Or.inl ?_, hncop⟩
    intro h0; rw [h0] at hdeg_p; simp at hdeg_p; omega
  exact ⟨hdeg_p, hcop_p⟩

/-- Any set of distinct primes dividing `N ≥ 1` has cardinality at most `log₂ N`, i.e.,
`2 ^ S.card ≤ N`. -/
private theorem two_pow_card_prime_divisors_le {N : ℕ} (hN : 1 ≤ N) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ N) : 2 ^ S.card ≤ N := by
  have hdvd : (∏ p ∈ S, p) ∣ N := by
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha_prime : a.Prime := (hS a (Finset.mem_insert_self a s)).1
      have ha_dvd : a ∣ N := (hS a (Finset.mem_insert_self a s)).2
      have hs_dvd : (∏ p ∈ s, p) ∣ N := ih fun p hp => hS p (Finset.mem_insert_of_mem hp)
      have hcop : Nat.Coprime a (∏ p ∈ s, p) :=
        Nat.Coprime.prod_right fun p hp =>
          (Nat.coprime_primes ha_prime (hS p (Finset.mem_insert_of_mem hp)).1).mpr
            (fun h => ha (h ▸ hp))
      exact hcop.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd
  have h2le : 2 ^ S.card ≤ ∏ p ∈ S, p := by
    calc 2 ^ S.card = ∏ _p ∈ S, 2 := by simp
      _ ≤ ∏ p ∈ S, p := by gcongr with p hp; exact (hS p hp).1.two_le
  exact h2le.trans (Nat.le_of_dvd (by omega) hdvd)

private theorem isSquareInt_of_sq_mul {a c : ℤ} (ha : a ≠ 0) (hsq : IsSquareInt (a ^ 2 * c)) :
    IsSquareInt c := by
  obtain ⟨y, hy⟩ := hsq
  have hdvd_sq : a.natAbs ^ 2 ∣ y.natAbs ^ 2 := by
    refine ⟨c.natAbs, ?_⟩
    have := congrArg Int.natAbs hy
    simpa [Int.natAbs_mul, Int.natAbs_pow, sq] using this.symm
  have hdvd_nat : a.natAbs ∣ y.natAbs := (Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hdvd_sq
  have hdvd : a ∣ y := Int.natAbs_dvd_natAbs.mp hdvd_nat
  obtain ⟨z, rfl⟩ := hdvd
  refine ⟨z, ?_⟩
  have h1 : a ^ 2 * c = a ^ 2 * z ^ 2 := by linear_combination hy
  exact mul_left_cancel₀ (pow_ne_zero 2 ha) h1

private theorem card_roots_Icc_le {g : ℤ[X]} (hg : g ≠ 0) (B : ℕ) :
    ((Finset.Icc 1 B).filter fun t : ℕ => g.eval (t : ℤ) = 0).card ≤ g.natDegree := by
  classical
  let R := ((Finset.Icc 1 B).filter fun t : ℕ => g.eval (t : ℤ) = 0)
  have hsub : R.image (Nat.cast : ℕ → ℤ) ⊆ g.roots.toFinset := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hg]
    exact (Finset.mem_filter.mp ht).2
  have hinj : Function.Injective (Nat.cast : ℕ → ℤ) := Nat.cast_injective
  calc R.card = (R.image (Nat.cast : ℕ → ℤ)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ g.roots.card := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := Polynomial.card_roots' g

private theorem one_lt_two_pow_of_pos {m : ℕ} (hm : 0 < m) : 1 < 2 ^ m := by
  cases m with
  | zero => omega
  | succ m =>
    have := Nat.one_le_two_pow (n := m)
    rw [pow_succ]
    omega

end PolyAlgebra

/-! ### Section 3: Main Results (`cor:sqpolyranbound` and `thm:whenisfsqr`) -/

section MainResults

/-- **Corollary (`cor:sqpolyranbound`)**: If a `PolySLP` `P` of size `s ≥ 1` computes a polynomial
`f ∈ ℤ[X]` that is not the square of a polynomial in `ℤ[X]`, then the number of integers
`t ∈ {1, ..., 2^(200 s)}` for which `f(t)` is a perfect square is strictly less than
`2^800 * s^5 * 2^(183 s)`. -/
theorem sqPolyRanBound (P : PolySLP) (hs : 1 ≤ P.size) (hnsq : ¬ ∃ g : ℤ[X], P.eval = g ^ 2) :
    {t : ℕ | 1 ≤ t ∧ t ≤ 2 ^ (200 * P.size) ∧
      IsSquareInt (P.eval.eval (t : ℤ))}.ncard <
      2 ^ 800 * P.size ^ 5 * 2 ^ (183 * P.size) := by
  classical
  set s := P.size
  set f := P.eval
  set B := 2 ^ (200 * s)
  have hnc_eq : {t : ℕ | 1 ≤ t ∧ t ≤ B ∧ IsSquareInt (f.eval (t : ℤ))}.ncard =
      ((Finset.Icc 1 B).filter fun t : ℕ => IsSquareInt (f.eval (t : ℤ))).card := by
    rw [← Set.ncard_coe_finset]
    congr 1; ext t; simp [Finset.mem_Icc, and_assoc]
  rw [hnc_eq]
  have hf0 : f ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
  have hdeg_f : f.natDegree ≤ 2 ^ s := P.natDegree_eval_le
  have hcoeff_f : ∀ i, (f.coeff i).natAbs ≤ 2 ^ (2 ^ s) := P.natAbs_coeff_eval_le
  obtain ⟨g, h, hfac, hcopQ⟩ := exists_sq_mul_squarefree_int f hf0
  have hg0 : g ≠ 0 := by
    rintro rfl
    rw [zero_pow (by decide), zero_mul] at hfac
    exact hf0 hfac
  have hh0 : h ≠ 0 := right_ne_zero_of_mul (by rwa [← hfac])
  have hg_deg : g.natDegree ≤ 2 ^ s := by
    have := Polynomial.natDegree_le_of_dvd ⟨g * h, by rw [hfac]; ring⟩ hf0
    exact this.trans hdeg_f
  have hh_deg : h.natDegree ≤ 2 ^ s :=
    (Polynomial.natDegree_le_of_dvd ⟨g ^ 2, by rw [hfac]; ring⟩ hf0).trans hdeg_f
  -- Case 1: `h.natDegree = 0` (`h` is a non-square constant).
  by_cases hk0 : h.natDegree = 0
  · have hhC : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hk0
    have hc_nsq : ¬ IsSquareInt (h.coeff 0) := by
      rintro ⟨u, hu⟩
      apply hnsq
      refine ⟨g * C u, ?_⟩
      rw [hfac, hhC, hu, map_pow, mul_pow]
    have hsub : ((Finset.Icc 1 B).filter fun t : ℕ => IsSquareInt (f.eval (t : ℤ))) ⊆
        ((Finset.Icc 1 B).filter fun t : ℕ => g.eval (t : ℤ) = 0) := by
      intro t ht
      rw [Finset.mem_filter] at ht ⊢
      refine ⟨ht.1, ?_⟩
      by_contra hgt
      have hft : f.eval (t : ℤ) = (g.eval (t : ℤ)) ^ 2 * h.coeff 0 := by
        rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow]
        nth_rw 1 [hhC]
        rw [Polynomial.eval_C]
      rw [hft] at ht
      exact hc_nsq (isSquareInt_of_sq_mul hgt ht.2)
    have hcard_le :
        ((Finset.Icc 1 B).filter fun t : ℕ => IsSquareInt (f.eval (t : ℤ))).card ≤ 2 ^ s :=
      (Finset.card_le_card hsub).trans ((card_roots_Icc_le hg0 B).trans hg_deg)
    have hpow_le : 2 ^ s ≤ 2 ^ (183 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hs5 : 1 ≤ s ^ 5 := one_le_pow₀ hs
    have h800 : 1 < 2 ^ 800 := one_lt_two_pow_of_pos (by decide)
    have h1 : 1 < 2 ^ 800 * s ^ 5 :=
      lt_of_lt_of_le h800 ((Nat.mul_one (2 ^ 800)).symm.le.trans (Nat.mul_le_mul_left _ hs5))
    calc ((Finset.Icc 1 B).filter fun t : ℕ => IsSquareInt (f.eval (t : ℤ))).card
        ≤ 2 ^ s := hcard_le
      _ ≤ 2 ^ (183 * s) := hpow_le
      _ = 1 * 2 ^ (183 * s) := (Nat.one_mul _).symm
      _ < (2 ^ 800 * s ^ 5) * 2 ^ (183 * s) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
  -- Case 2: `k := h.natDegree ≥ 1`.
  · set k := h.natDegree
    have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    set H := 2 ^ (2 ^ s)
    have hH1 : 1 ≤ H := Nat.one_le_two_pow
    have hcoeff_h : ∀ i, (h.coeff i).natAbs ≤ H * (2 + H) ^ k :=
      natAbs_coeff_le_of_dvd hf0 ⟨g ^ 2, by rw [hfac]; ring⟩ hH1 hcoeff_f
    set Hh := H * (2 + H) ^ k
    set R := Polynomial.resultant h h.derivative k (k - 1)
    have hR_ne : R ≠ 0 := resultant_deriv_ne_zero_of_coprime_rat hk1 rfl hcopQ
    have hR_bd : R.natAbs ≤ (2 * k ^ 2 * Hh) ^ (2 * k - 1) :=
      natAbs_resultant_deriv_le hk1 rfl hcoeff_h
    have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh0
    set N : ℕ := h.leadingCoeff.natAbs * R.natAbs
    have hN_pos : 1 ≤ N := Nat.mul_pos (Int.natAbs_pos.mpr hlc_ne) (Int.natAbs_pos.mpr hR_ne)
    -- Bound `N ≤ 2 ^ (15 * 2 ^ (3 * s))`.
    have hN_le : N ≤ 2 ^ (15 * 2 ^ (3 * s)) := by
      have h2s_ge2 : 2 ≤ 2 ^ s := by
        have : 2 ^ 1 ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) hs; simpa using this
      have h2_le_H : 2 ≤ H := by
        have : 2 ^ 1 ≤ 2 ^ (2 ^ s) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using this
      have hHh_le : Hh ≤ 2 ^ (3 * 2 ^ (2 * s)) := by
        have h2H : 2 + H ≤ 2 ^ (2 ^ s + 1) := by rw [pow_succ, mul_two]; omega
        have hpow1 : (2 + H) ^ k ≤ (2 ^ (2 ^ s + 1)) ^ (2 ^ s) :=
          (Nat.pow_le_pow_left h2H k).trans (Nat.pow_le_pow_right (by positivity) hh_deg)
        have h1 : Hh ≤ 2 ^ (2 ^ s + (2 ^ s + 1) * 2 ^ s) := by
          calc H * (2 + H) ^ k
              ≤ 2 ^ (2 ^ s) * (2 ^ (2 ^ s + 1)) ^ (2 ^ s) := Nat.mul_le_mul_left _ hpow1
            _ = 2 ^ (2 ^ s + (2 ^ s + 1) * 2 ^ s) := by rw [← pow_mul, ← pow_add]
        have hexp : 2 ^ s + (2 ^ s + 1) * 2 ^ s ≤ 3 * 2 ^ (2 * s) := by
          have h22 : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
          rw [h22]; nlinarith only [h2s_ge2]
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) hexp)
      have hbase_le : 2 * k ^ 2 * Hh ≤ 2 ^ (6 * 2 ^ (2 * s)) := by
        have hk2 : 2 * k ^ 2 ≤ 2 ^ (2 * s + 1) := by
          calc 2 * k ^ 2 ≤ 2 * (2 ^ s) ^ 2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hh_deg 2)
            _ = 2 ^ (2 * s + 1) := by rw [← pow_mul, mul_comm s 2, pow_succ, mul_comm]
        have h1 : 2 * k ^ 2 * Hh ≤ 2 ^ (2 * s + 1 + 3 * 2 ^ (2 * s)) := by
          calc 2 * k ^ 2 * Hh
              ≤ 2 ^ (2 * s + 1) * 2 ^ (3 * 2 ^ (2 * s)) := Nat.mul_le_mul hk2 hHh_le
            _ = 2 ^ (2 * s + 1 + 3 * 2 ^ (2 * s)) := by rw [← pow_add]
        have hlin : 2 * s + 1 ≤ 3 * 2 ^ (2 * s) := by
          have hs_lt : s < 2 ^ s := Nat.lt_two_pow_self
          have h22 : 2 ^ (2 * s) = 2 ^ s * 2 ^ s := by rw [two_mul, pow_add]
          nlinarith only [hs_lt, h2s_ge2, h22]
        exact h1.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hR_le : R.natAbs ≤ 2 ^ (12 * 2 ^ (3 * s)) := by
        have h1 : (2 * k ^ 2 * Hh) ^ (2 * k - 1) ≤ (2 ^ (6 * 2 ^ (2 * s))) ^ (2 * 2 ^ s) :=
          (Nat.pow_le_pow_left hbase_le _).trans
            (Nat.pow_le_pow_right (by positivity) (by omega))
        have h2 : (2 ^ (6 * 2 ^ (2 * s))) ^ (2 * 2 ^ s) = 2 ^ (12 * 2 ^ (3 * s)) := by
          rw [← pow_mul]
          congr 1
          have : 2 ^ (3 * s) = 2 ^ (2 * s) * 2 ^ s := by
            rw [show 3 * s = 2 * s + s by omega, pow_add]
          rw [this]; ring
        exact hR_bd.trans (h1.trans_eq h2)
      have hlc_le' : h.leadingCoeff.natAbs ≤ 2 ^ (3 * 2 ^ (2 * s)) :=
        (hcoeff_h k).trans hHh_le
      have hexpN : 3 * 2 ^ (2 * s) + 12 * 2 ^ (3 * s) ≤ 15 * 2 ^ (3 * s) := by
        have : 2 ^ (2 * s) ≤ 2 ^ (3 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      calc N = h.leadingCoeff.natAbs * R.natAbs := rfl
        _ ≤ 2 ^ (3 * 2 ^ (2 * s)) * 2 ^ (12 * 2 ^ (3 * s)) := Nat.mul_le_mul hlc_le' hR_le
        _ = 2 ^ (3 * 2 ^ (2 * s) + 12 * 2 ^ (3 * s)) := by rw [← pow_add]
        _ ≤ 2 ^ (15 * 2 ^ (3 * s)) := Nat.pow_le_pow_right (by norm_num) hexpN
    -- Choose prime window `p ∈ [2^(n - 1), 2^n)` with `n = 20 * s + 20`.
    set n := 20 * s + 20
    set Q := 2 ^ n
    set Pwin := (Finset.Ico (2 ^ (n - 1)) Q).filter Nat.Prime
    set Pbad := Pwin.filter fun p => p ∣ N
    set S := Pwin.filter fun p => ¬ p ∣ N
    have hPwin_card : 2 ^ (n - 1) ≤ 3 * n * Pwin.card :=
      Nat.two_pow_sub_one_le_three_mul_card_primes (by omega)
    have hPbad_card : Pbad.card ≤ 15 * 2 ^ (3 * s) := by
      have h2 := two_pow_card_prime_divisors_le hN_pos Pbad fun p hp => by
        rw [Finset.mem_filter] at hp
        exact ⟨(Finset.mem_filter.mp hp.1).2, hp.2⟩
      have h3 := h2.trans hN_le
      by_contra hgt
      push Not at hgt
      have : 2 ^ (15 * 2 ^ (3 * s)) < 2 ^ Pbad.card := Nat.pow_lt_pow_right (by norm_num) hgt
      omega
    have hS_split : Pwin.card = S.card + Pbad.card := by
      have h := Finset.card_filter_add_card_filter_not (s := Pwin) (p := fun p => p ∣ N)
      simpa [S, Pbad, add_comm] using h.symm
    have hS_lower : 2 ^ (20 * s + 18) ≤ 3 * n * S.card := by
      have hbad_small : 3 * n * Pbad.card ≤ 2 ^ (20 * s + 18) := by
        have hn_le : 3 * n ≤ 120 * s := by omega
        have h1 : 3 * n * Pbad.card ≤ (120 * s) * (15 * 2 ^ (3 * s)) :=
          Nat.mul_le_mul hn_le hPbad_card
        have hs_le : s ≤ 2 ^ s := (Nat.lt_two_pow_self).le
        have h2 : (120 * s) * (15 * 2 ^ (3 * s)) ≤ 1800 * 2 ^ (4 * s) := by
          calc (120 * s) * (15 * 2 ^ (3 * s))
              = 1800 * (s * 2 ^ (3 * s)) := by ring
            _ ≤ 1800 * (2 ^ s * 2 ^ (3 * s)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hs_le)
            _ = 1800 * 2 ^ (4 * s) := by
                rw [← pow_add, show s + 3 * s = 4 * s by omega]
        have h3 : 1800 * 2 ^ (4 * s) ≤ 2 ^ (20 * s + 18) := by
          have h1800 : 1800 ≤ 2 ^ 18 := by norm_num
          have h420 : 2 ^ (4 * s) ≤ 2 ^ (20 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [pow_add, mul_comm (2 ^ (20 * s))]
          exact Nat.mul_le_mul h1800 h420
        exact h1.trans (h2.trans h3)
      have hhalf : 2 ^ (n - 1) = 2 * 2 ^ (20 * s + 18) := by
        rw [show n - 1 = (20 * s + 18) + 1 by omega, pow_succ, mul_comm]
      rw [hhalf, hS_split, mul_add] at hPwin_card
      omega
    have hS_pos : 0 < S.card := by
      by_contra h0
      have hS0 : S.card = 0 := by omega
      rw [hS0, mul_zero] at hS_lower
      have : 0 < 2 ^ (20 * s + 18) := by positivity
      omega
    -- Apply Stepanov at every good prime `p ∈ S`.
    let W : ∀ p : ℕ, Finset (ZMod p) := fun p =>
      if hp0 : p = 0 then ∅
      else
        have : NeZero p := ⟨hp0⟩
        Finset.univ.filter fun a : ZMod p =>
          ∀ y : ZMod p, (h.map (Int.castRingHom (ZMod p))).eval a ≠ y * y
    have hW_step : ∀ p ∈ S, p ≤ 16 * (W p).card := by
      intro p hp
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hp
      have hp_prime : p.Prime := hp.1.2
      have hp0 : p ≠ 0 := hp_prime.ne_zero
      have : Fact p.Prime := ⟨hp_prime⟩
      have hp_gt : 500 * k ^ 2 < p := by
        have hk2 : k ^ 2 ≤ 2 ^ (2 * s) := by
          have := Nat.pow_le_pow_left hh_deg 2
          rwa [← pow_mul, mul_comm] at this
        have h500 : 500 * k ^ 2 < 2 ^ (2 * s + 9) := by
          have h9 : 500 < 2 ^ 9 := by norm_num
          calc 500 * k ^ 2 ≤ 500 * 2 ^ (2 * s) := Nat.mul_le_mul_left 500 hk2
            _ < 2 ^ 9 * 2 ^ (2 * s) := Nat.mul_lt_mul_of_pos_right h9 (by positivity)
            _ = 2 ^ (2 * s + 9) := by rw [pow_add, mul_comm]
        have hle : 2 ^ (2 * s + 9) ≤ 2 ^ (n - 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hkp : k < p := by nlinarith only [hk1, hp_gt]
      have hndvd_lc : ¬ (p : ℤ) ∣ h.leadingCoeff := fun hdiv =>
        hp.2 (dvd_mul_of_dvd_left (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv) R.natAbs)
      have hndvd_R : ¬ (p : ℤ) ∣ R := fun hdiv =>
        hp.2 (dvd_mul_of_dvd_right (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
          h.leadingCoeff.natAbs)
      obtain ⟨hdeg_p, hcop_p⟩ :=
        isCoprime_mod_p_of_not_dvd_resultant hk1 rfl hkp hndvd_lc hndvd_R
      simp only [W, hp0, ↓reduceDIte]
      exact stepanov_card_nonSquare_ge hk1 hdeg_p hcop_p hp_gt
    -- Apply Turán's sieve.
    set A := (Finset.Icc 1 B).filter fun t : ℕ => ∀ p ∈ S, (t : ZMod p) ∉ W p
    have hturan : A.card * S.card ^ 2 ≤ 256 * (B * S.card + 5 * S.card ^ 2 * Q ^ 2) :=
      turan_sieve_card_le S Q B
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
        (fun p hp =>
          ((Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2).le)
        W hW_step
    -- Every `t ∈ [1, B]` with `IsSquareInt (f(t))` is either a root of `g` or belongs to `A`.
    have hcover : ((Finset.Icc 1 B).filter fun t : ℕ => IsSquareInt (f.eval (t : ℤ))) ⊆
        A ∪ ((Finset.Icc 1 B).filter fun t : ℕ => g.eval (t : ℤ) = 0) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_union]
      by_cases hgt : g.eval (t : ℤ) = 0
      · exact Or.inr (Finset.mem_filter.mpr ⟨ht.1, hgt⟩)
      · left
        rw [Finset.mem_filter]
        refine ⟨ht.1, fun p hpS hpW => ?_⟩
        have hp0 : p ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2.ne_zero
        have hht : IsSquareInt (h.eval (t : ℤ)) := by
          have hft : f.eval (t : ℤ) = (g.eval (t : ℤ)) ^ 2 * h.eval (t : ℤ) := by
            rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow]
          rw [hft] at ht
          exact isSquareInt_of_sq_mul hgt ht.2
        obtain ⟨y, hy⟩ := hht
        simp only [W, hp0, ↓reduceDIte, Finset.mem_filter] at hpW
        apply hpW.2 (y : ZMod p)
        have hev : (h.map (Int.castRingHom (ZMod p))).eval ((t : ℤ) : ZMod p) =
            ((Polynomial.eval (t : ℤ) h : ℤ) : ZMod p) := by
          have hhom := Polynomial.hom_eval₂ h (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (t : ℤ)
          simp only [RingHom.comp_id, eq_intCast] at hhom
          rw [Polynomial.eval_map, ← hhom]
          rfl
        rw [show (t : ZMod p) = ((t : ℤ) : ZMod p) by simp, hev, hy, sq, Int.cast_mul]
    -- Bound `A.card < 2 ^ 790 * s ^ 5 * 2 ^ (183 * s)`.
    have hA_lt : A.card < 2 ^ 790 * s ^ 5 * 2 ^ (183 * s) := by
      suffices hmul : 256 * (B * S.card + 5 * S.card ^ 2 * Q ^ 2) <
          (2 ^ 790 * s ^ 5 * 2 ^ (183 * s)) * S.card ^ 2 by
        have hlt := lt_of_le_of_lt hturan hmul
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hterm1 : 256 * B < 2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * S.card := by
        suffices h3n : 3 * n * (256 * B) < 3 * n * (2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * S.card) from
          Nat.lt_of_mul_lt_mul_left h3n
        have hLHS : 3 * n * (256 * B) ≤ 2 ^ 16 * s * 2 ^ (200 * s) := by
          have : 3 * n * 256 ≤ 2 ^ 16 * s := by omega
          calc 3 * n * (256 * B) = (3 * n * 256) * 2 ^ (200 * s) := by ring
            _ ≤ (2 ^ 16 * s) * 2 ^ (200 * s) := Nat.mul_le_mul_right _ this
            _ = 2 ^ 16 * s * 2 ^ (200 * s) := by ring
        have hRHS : 2 ^ 807 * s ^ 5 * 2 ^ (203 * s) ≤
            3 * n * (2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * S.card) := by
          have heq1 : 2 ^ 807 * s ^ 5 * 2 ^ (203 * s) =
              2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * 2 ^ (20 * s + 18) := by
            rw [show 807 = 789 + 18 by decide, pow_add,
              show 203 * s = 183 * s + 20 * s by omega, pow_add, pow_add]
            simp only [Nat.mul_assoc]
            rw [Nat.mul_left_comm (2 ^ 18) (s ^ 5), Nat.mul_left_comm (2 ^ 18) (2 ^ (183 * s)),
              Nat.mul_comm (2 ^ 18) (2 ^ (20 * s))]
          have heq2 : 2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * (3 * n * S.card) =
              3 * n * (2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * S.card) := by
            rw [Nat.mul_left_comm (2 ^ 789 * s ^ 5 * 2 ^ (183 * s)) (3 * n) S.card,
              ← Nat.mul_assoc (3 * n)]
          calc 2 ^ 807 * s ^ 5 * 2 ^ (203 * s)
              = 2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * 2 ^ (20 * s + 18) := heq1
            _ ≤ 2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * (3 * n * S.card) :=
                  Nat.mul_le_mul_left _ hS_lower
            _ = 3 * n * (2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * S.card) := heq2
        have hstrict : 2 ^ 16 * s * 2 ^ (200 * s) < 2 ^ 807 * s ^ 5 * 2 ^ (203 * s) := by
          have hs_le5 : s ≤ s ^ 5 := le_self_pow₀ (by omega) (by norm_num)
          have hpow1 : 2 ^ (200 * s) ≤ 2 ^ (203 * s) :=
            Nat.pow_le_pow_right (by norm_num) (by omega)
          have h16 : 2 ^ 16 < 2 ^ 807 := by
            rw [show 807 = 16 + 791 by decide, pow_add]
            exact lt_mul_of_one_lt_right (by positivity) (one_lt_two_pow_of_pos (by decide))
          have hmul1 : 2 ^ 16 * s < 2 ^ 807 * s ^ 5 := by
            calc 2 ^ 16 * s < 2 ^ 807 * s := Nat.mul_lt_mul_of_pos_right h16 (by omega)
              _ ≤ 2 ^ 807 * s ^ 5 := Nat.mul_le_mul_left _ hs_le5
          calc 2 ^ 16 * s * 2 ^ (200 * s)
              < (2 ^ 807 * s ^ 5) * 2 ^ (200 * s) :=
                  Nat.mul_lt_mul_of_pos_right hmul1 (by positivity)
            _ ≤ (2 ^ 807 * s ^ 5) * 2 ^ (203 * s) := Nat.mul_le_mul_left _ hpow1
        exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hstrict hRHS)
      have hterm2 : 256 * (5 * Q ^ 2) < 2 ^ 789 * s ^ 5 * 2 ^ (183 * s) := by
        have hQ2 : Q ^ 2 = 2 ^ (40 * s + 40) := by
          dsimp only [Q]; rw [← pow_mul, show n * 2 = 40 * s + 40 by omega]
        have hLHS : 256 * (5 * Q ^ 2) < 2 ^ 51 * 2 ^ (40 * s) := by
          rw [hQ2, pow_add]
          have h51' : 256 * 5 * 2 ^ 40 < 2 ^ 51 := by norm_num
          calc 256 * (5 * (2 ^ (40 * s) * 2 ^ 40))
              = (256 * 5 * 2 ^ 40) * 2 ^ (40 * s) := by ring
            _ < 2 ^ 51 * 2 ^ (40 * s) := Nat.mul_lt_mul_of_pos_right h51' (by positivity)
        have h51 : 2 ^ 51 ≤ 2 ^ 789 := by
          rw [show 789 = 51 + 738 by decide, pow_add]
          exact Nat.le_of_lt (lt_mul_of_one_lt_right (by positivity)
            (one_lt_two_pow_of_pos (by decide)))
        have h40 : 2 ^ (40 * s) ≤ 2 ^ (183 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hs5 : 1 ≤ s ^ 5 := one_le_pow₀ hs
        have hRHS : 2 ^ 51 * 2 ^ (40 * s) ≤ 2 ^ 789 * s ^ 5 * 2 ^ (183 * s) := by
          calc 2 ^ 51 * 2 ^ (40 * s)
              = 2 ^ 51 * 1 * 2 ^ (40 * s) := by ring
            _ ≤ 2 ^ 789 * s ^ 5 * 2 ^ (183 * s) :=
                Nat.mul_le_mul (Nat.mul_le_mul h51 hs5) h40
        exact lt_of_lt_of_le hLHS hRHS
      have h1 : 256 * (B * S.card) < (2 ^ 789 * s ^ 5 * 2 ^ (183 * s)) * S.card ^ 2 := by
        calc 256 * (B * S.card) = (256 * B) * S.card := by ring
          _ < (2 ^ 789 * s ^ 5 * 2 ^ (183 * s) * S.card) * S.card :=
              Nat.mul_lt_mul_of_pos_right hterm1 hS_pos
          _ = (2 ^ 789 * s ^ 5 * 2 ^ (183 * s)) * S.card ^ 2 := by rw [Nat.mul_assoc, sq]
      have h2 : 256 * (5 * S.card ^ 2 * Q ^ 2) <
          (2 ^ 789 * s ^ 5 * 2 ^ (183 * s)) * S.card ^ 2 := by
        have hS2_pos : 0 < S.card ^ 2 := sq_pos_of_pos hS_pos
        calc 256 * (5 * S.card ^ 2 * Q ^ 2) = (256 * (5 * Q ^ 2)) * S.card ^ 2 := by ring
          _ < (2 ^ 789 * s ^ 5 * 2 ^ (183 * s)) * S.card ^ 2 :=
              Nat.mul_lt_mul_of_pos_right hterm2 hS2_pos
      have hsum := Nat.add_lt_add h1 h2
      rw [← mul_add, ← two_mul] at hsum
      have h790 : 2 * ((2 ^ 789 * s ^ 5 * 2 ^ (183 * s)) * S.card ^ 2) =
          (2 ^ 790 * s ^ 5 * 2 ^ (183 * s)) * S.card ^ 2 := by
        rw [show 790 = 1 + 789 by decide, pow_add, pow_one]
        simp only [Nat.mul_assoc]
      exact hsum.trans_eq h790
    -- Combine `A.card` and roots of `g`.
    have hg_lt : 2 ^ s < 2 ^ 790 * s ^ 5 * 2 ^ (183 * s) := by
      have hpow_le : 2 ^ s ≤ 2 ^ (183 * s) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hs5 : 1 ≤ s ^ 5 := one_le_pow₀ hs
      have h790 : 1 < 2 ^ 790 := one_lt_two_pow_of_pos (by decide)
      have h1 : 1 < 2 ^ 790 * s ^ 5 :=
        lt_of_lt_of_le h790 ((Nat.mul_one (2 ^ 790)).symm.le.trans (Nat.mul_le_mul_left _ hs5))
      calc 2 ^ s ≤ 1 * 2 ^ (183 * s) := by simpa using hpow_le
        _ < (2 ^ 790 * s ^ 5) * 2 ^ (183 * s) := Nat.mul_lt_mul_of_pos_right h1 (by positivity)
    have htot := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
    have hroots := (card_roots_Icc_le hg0 B).trans hg_deg
    have h800_ge : 2 * 2 ^ 790 ≤ 2 ^ 800 := by
      rw [show 800 = 10 + 790 by decide, pow_add]
      exact Nat.mul_le_mul_right _ (by decide)
    have hsum_le : 2 * (2 ^ 790 * s ^ 5 * 2 ^ (183 * s)) ≤ 2 ^ 800 * s ^ 5 * 2 ^ (183 * s) := by
      calc 2 * (2 ^ 790 * s ^ 5 * 2 ^ (183 * s))
          = (2 * 2 ^ 790) * (s ^ 5 * 2 ^ (183 * s)) := by simp only [Nat.mul_assoc]
        _ ≤ 2 ^ 800 * (s ^ 5 * 2 ^ (183 * s)) := Nat.mul_le_mul_right _ h800_ge
        _ = 2 ^ 800 * s ^ 5 * 2 ^ (183 * s) := by simp only [Nat.mul_assoc]
    calc ((Finset.Icc 1 B).filter fun t : ℕ => IsSquareInt (f.eval (t : ℤ))).card
        ≤ A.card + ((Finset.Icc 1 B).filter fun t : ℕ => g.eval (t : ℤ) = 0).card := htot
      _ ≤ A.card + 2 ^ s := Nat.add_le_add_left hroots _
      _ < 2 ^ 790 * s ^ 5 * 2 ^ (183 * s) + 2 ^ 790 * s ^ 5 * 2 ^ (183 * s) :=
          Nat.add_lt_add hA_lt hg_lt
      _ = 2 * (2 ^ 790 * s ^ 5 * 2 ^ (183 * s)) := (two_mul _).symm
      _ ≤ 2 ^ 800 * s ^ 5 * 2 ^ (183 * s) := hsum_le

private theorem murty_final_arith {a b s q : ℕ} (hs : 1000 ≤ s)
    (hturan : a * s ^ 2 ≤ 256 * (b * s + 5 * s ^ 2 * q ^ 2))
    (ha : 2 * b < 3 * a) (hqb : 3840 * q ^ 2 ≤ b) : False := by
  have hs2 : 0 < s ^ 2 := sq_pos_of_pos (by omega)
  have h1 : 3 * (a * s ^ 2) ≤ 3 * (256 * (b * s + 5 * s ^ 2 * q ^ 2)) :=
    Nat.mul_le_mul_left 3 hturan
  have h2 : 3 * 256 * (b * s) ≤ b * s ^ 2 := by
    calc 3 * 256 * (b * s) = b * (768 * s) := by ring
      _ ≤ b * (s * s) := Nat.mul_le_mul_left b (Nat.mul_le_mul_right s (by omega))
      _ = b * s ^ 2 := by ring
  have h3 : 3 * 256 * (5 * s ^ 2 * q ^ 2) ≤ b * s ^ 2 := by
    calc 3 * 256 * (5 * s ^ 2 * q ^ 2) = (3840 * q ^ 2) * s ^ 2 := by ring
      _ ≤ b * s ^ 2 := Nat.mul_le_mul_right (s ^ 2) hqb
  have h4 : 3 * a * s ^ 2 ≤ 2 * b * s ^ 2 := by
    calc 3 * a * s ^ 2 = 3 * (a * s ^ 2) := by ring
      _ ≤ 3 * (256 * (b * s + 5 * s ^ 2 * q ^ 2)) := h1
      _ = 3 * 256 * (b * s) + 3 * 256 * (5 * s ^ 2 * q ^ 2) := by ring
      _ ≤ b * s ^ 2 + b * s ^ 2 := Nat.add_le_add h2 h3
      _ = 2 * b * s ^ 2 := by ring
  have h5 : 2 * b * s ^ 2 < 3 * a * s ^ 2 := Nat.mul_lt_mul_of_pos_right ha hs2
  omega

/-- **Theorem (`thm:whenisfsqr`, Murty 2008 Theorem 4)**: An integer polynomial `f ∈ ℤ[X]` is the
square of a polynomial in `ℤ[X]` if and only if `f(t)` is a perfect square in `ℤ` for every
integer `t ∈ ℤ`. -/
theorem isSquare_poly_iff_forall_eval_isSquare (f : ℤ[X]) :
    (∃ g : ℤ[X], f = g ^ 2) ↔ ∀ t : ℤ, IsSquareInt (f.eval t) := by
  classical
  constructor
  · rintro ⟨g, rfl⟩ t
    exact ⟨g.eval t, by simp [sq]⟩
  · intro hall
    by_contra hnsq
    have hf0 : f ≠ 0 := fun h0 => hnsq ⟨0, by simp [h0]⟩
    obtain ⟨g, h, hfac, hcopQ⟩ := exists_sq_mul_squarefree_int f hf0
    have hg0 : g ≠ 0 := by
      rintro rfl
      rw [zero_pow (by decide), zero_mul] at hfac
      exact hf0 hfac
    have hh0 : h ≠ 0 := right_ne_zero_of_mul (by rwa [← hfac])
    by_cases hk0 : h.natDegree = 0
    · have hhC : h = C (h.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hk0
      have hc_nsq : ¬ IsSquareInt (h.coeff 0) := by
        rintro ⟨u, hu⟩
        apply hnsq
        refine ⟨g * C u, ?_⟩
        rw [hfac, hhC, hu, map_pow, mul_pow]
      have hcard := card_roots_Icc_le hg0 (g.natDegree + 1)
      have hex : ∃ t ∈ Finset.Icc 1 (g.natDegree + 1), g.eval (t : ℤ) ≠ 0 := by
        by_contra hnone
        push Not at hnone
        have heq : (Finset.Icc 1 (g.natDegree + 1)).filter (fun t : ℕ => g.eval (t : ℤ) = 0) =
            Finset.Icc 1 (g.natDegree + 1) :=
          Finset.filter_true_of_mem hnone
        rw [heq, Nat.card_Icc] at hcard
        omega
      obtain ⟨t, _, hgt⟩ := hex
      have hft : f.eval (t : ℤ) = (g.eval (t : ℤ)) ^ 2 * h.coeff 0 := by
        rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow]
        nth_rw 1 [hhC]
        rw [Polynomial.eval_C]
      have hsq := hall (t : ℤ)
      rw [hft] at hsq
      exact hc_nsq (isSquareInt_of_sq_mul hgt hsq)
    · set k := h.natDegree
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      set R := Polynomial.resultant h h.derivative k (k - 1)
      have hR_ne : R ≠ 0 := resultant_deriv_ne_zero_of_coprime_rat hk1 rfl hcopQ
      have hlc_ne : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh0
      set N : ℕ := h.leadingCoeff.natAbs * R.natAbs
      have hN_pos : 1 ≤ N := Nat.mul_pos (Int.natAbs_pos.mpr hlc_ne) (Int.natAbs_pos.mpr hR_ne)
      -- Choose `n` large enough that `2^(n - 1) > max(500 k^2, 3 n (N + 1000))`.
      set n := 500 * k ^ 2 + 6 * N + 6020
      set Q := 2 ^ n
      have hpow_quad : ∀ m : ℕ, 16 ≤ m → 3 * m * m < 2 ^ (m - 1) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm16 : m = 15
          · subst hm16; norm_num
          · have hm_ge : 16 ≤ m := by omega
            have h1 := ih hm_ge
            have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega]
              rw [pow_succ, mul_comm]
            have h3 : 3 * (m + 1) * (m + 1) ≤ 2 * (3 * m * m) := by nlinarith
            simpa only [Nat.add_sub_cancel] using lt_of_le_of_lt h3 (by omega)
      have hn_pow : 3 * n * (N + 1000) < 2 ^ (n - 1) := by
        have h1 := hpow_quad n (by omega)
        have h2 : N + 1000 ≤ n := by omega
        exact lt_of_le_of_lt (Nat.mul_le_mul_left (3 * n) h2) h1
      set Pwin := (Finset.Ico (2 ^ (n - 1)) Q).filter Nat.Prime
      set Pbad := Pwin.filter fun p => p ∣ N
      set S := Pwin.filter fun p => ¬ p ∣ N
      have hPwin_card : 2 ^ (n - 1) ≤ 3 * n * Pwin.card :=
        Nat.two_pow_sub_one_le_three_mul_card_primes (by omega)
      have hPbad_le : Pbad.card ≤ N := by
        have h2 := two_pow_card_prime_divisors_le hN_pos Pbad fun p hp => by
          rw [Finset.mem_filter] at hp
          exact ⟨(Finset.mem_filter.mp hp.1).2, hp.2⟩
        exact (Nat.lt_two_pow_self.le).trans h2
      have hS_split : Pwin.card = S.card + Pbad.card := by
        have h := Finset.card_filter_add_card_filter_not (s := Pwin) (p := fun p => p ∣ N)
        simpa [S, Pbad, add_comm] using h.symm
      have hS_ge1000 : 1000 ≤ S.card := by
        rw [hS_split, mul_add] at hPwin_card
        have h1 : 3 * n * Pbad.card ≤ 3 * n * N := Nat.mul_le_mul_left _ hPbad_le
        have h2 : 3 * n * 1000 < 3 * n * S.card := by linarith only [hn_pow, hPwin_card, h1]
        exact (Nat.lt_of_mul_lt_mul_left h2).le
      let W : ∀ p : ℕ, Finset (ZMod p) := fun p =>
        if hp0 : p = 0 then ∅
        else
          have : NeZero p := ⟨hp0⟩
          Finset.univ.filter fun a : ZMod p =>
            ∀ y : ZMod p, (h.map (Int.castRingHom (ZMod p))).eval a ≠ y * y
      have hW_step : ∀ p ∈ S, p ≤ 16 * (W p).card := by
        intro p hp
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Ico] at hp
        have hp_prime : p.Prime := hp.1.2
        have hp0 : p ≠ 0 := hp_prime.ne_zero
        have : Fact p.Prime := ⟨hp_prime⟩
        have hp_gt : 500 * k ^ 2 < p := by
          have h1 := hpow_quad n (by omega)
          have h500 : 500 * k ^ 2 < n := by omega
          have h2 : 500 * k ^ 2 < 3 * n * n := by
            have hn1 : 1 ≤ n := by omega
            calc 500 * k ^ 2 < n := h500
              _ = 1 * n * 1 := by ring
              _ ≤ 3 * n * n := Nat.mul_le_mul (Nat.mul_le_mul_right n (by norm_num)) hn1
          exact lt_of_lt_of_le (lt_trans h2 h1) hp.1.1.1
        have hkp : k < p := by nlinarith only [hk1, hp_gt]
        have hndvd_lc : ¬ (p : ℤ) ∣ h.leadingCoeff := fun hdiv =>
          hp.2 (dvd_mul_of_dvd_left (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv) R.natAbs)
        have hndvd_R : ¬ (p : ℤ) ∣ R := fun hdiv =>
          hp.2 (dvd_mul_of_dvd_right (by simpa using Int.natAbs_dvd_natAbs.mpr hdiv)
            h.leadingCoeff.natAbs)
        obtain ⟨hdeg_p, hcop_p⟩ :=
          isCoprime_mod_p_of_not_dvd_resultant hk1 rfl hkp hndvd_lc hndvd_R
        simp only [W, hp0, ↓reduceDIte]
        exact stepanov_card_nonSquare_ge hk1 hdeg_p hcop_p hp_gt
      set B := 4000 * Q ^ 2 + 4 * g.natDegree + 10
      set A := (Finset.Icc 1 B).filter fun t : ℕ => ∀ p ∈ S, (t : ZMod p) ∉ W p
      have hturan : A.card * S.card ^ 2 ≤ 256 * (B * S.card + 5 * S.card ^ 2 * Q ^ 2) :=
        turan_sieve_card_le S Q B
          (fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2)
          (fun p hp =>
            ((Finset.mem_Ico.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2).le)
          W hW_step
      have hcover : Finset.Icc 1 B ⊆
          A ∪ ((Finset.Icc 1 B).filter fun t : ℕ => g.eval (t : ℤ) = 0) := by
        intro t ht
        rw [Finset.mem_union]
        by_cases hgt : g.eval (t : ℤ) = 0
        · exact Or.inr (Finset.mem_filter.mpr ⟨ht, hgt⟩)
        · left
          rw [Finset.mem_filter]
          refine ⟨ht, fun p hpS hpW => ?_⟩
          have hp0 : p ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hpS).1).2.ne_zero
          have hht : IsSquareInt (h.eval (t : ℤ)) := by
            have hft : f.eval (t : ℤ) = (g.eval (t : ℤ)) ^ 2 * h.eval (t : ℤ) := by
              rw [hfac, Polynomial.eval_mul, Polynomial.eval_pow]
            have hsq := hall (t : ℤ)
            rw [hft] at hsq
            exact isSquareInt_of_sq_mul hgt hsq
          obtain ⟨y, hy⟩ := hht
          simp only [W, hp0, ↓reduceDIte, Finset.mem_filter] at hpW
          apply hpW.2 (y : ZMod p)
          have hev : (h.map (Int.castRingHom (ZMod p))).eval ((t : ℤ) : ZMod p) =
              ((Polynomial.eval (t : ℤ) h : ℤ) : ZMod p) := by
            have hhom := Polynomial.hom_eval₂ h (RingHom.id ℤ) (Int.castRingHom (ZMod p)) (t : ℤ)
            simp only [RingHom.comp_id, eq_intCast] at hhom
            rw [Polynomial.eval_map, ← hhom]
            rfl
          rw [show (t : ZMod p) = ((t : ℤ) : ZMod p) by simp, hev, hy, sq, Int.cast_mul]
      have hB_le : B ≤ A.card + g.natDegree := by
        have h1 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
        rw [Nat.card_Icc] at h1
        have h2 := card_roots_Icc_le hg0 B
        omega
      have hA_ge : 2 * B < 3 * A.card := by
        have h4g : 4 * g.natDegree < B := by omega
        omega
      have hqB : 3840 * Q ^ 2 ≤ B :=
        (Nat.mul_le_mul_right (Q ^ 2) (by decide : 3840 ≤ 4000)).trans
          ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
      exact murty_final_arith hS_ge1000 hturan hA_ge hqB

end MainResults

end Papers.arxiv_2403_00115
