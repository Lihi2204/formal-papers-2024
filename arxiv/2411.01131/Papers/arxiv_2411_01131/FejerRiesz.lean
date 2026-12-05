module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Guseynov, Nana Liu, "Efficient
   explicit circuit for quantum state preparation of piecewise continuous functions",
   arXiv:2411.01131, https://arxiv.org/abs/2411.01131, DOI: https://doi.org/10.1103/plc3-2jyx.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01131.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real Fejér–Riesz Factorization and QSP Polynomial Completion

Unconditional algebraic proof (under standard Lean axioms) of the real palindromic Fejér–Riesz
factorization for strictly positive trigonometric polynomials and the resulting QSP completion:

- `fejerRiesz_palindromic_real`: any palindromic `f ∈ ℝ[X]` of degree `≤ 2d` with
  `e^{-i d θ} f(e^{iθ}) > 0` for all `θ ∈ ℝ` admits `B ∈ ℝ[X]` of degree `≤ d` with
  `‖B(e^{iθ})‖² = e^{-i d θ} f(e^{iθ})`.
- `qsp_poly_completion`: any `P ∈ ℝ[X]` satisfying `IsValidPolyComponent q q P` (`q ≥ 1`,
  degree `≤ q`, parity `q mod 2`, strict `|P(x)| < 1` on `[-1, 1]`) admits real polynomials
  `P_im, Q ∈ ℝ[X]` of degrees `≤ q, q - 1` and parities `q, q - 1 (mod 2)` satisfying
  `P² + P_im² + (1 - X²) Q² = 1`.
-/

public section

namespace Papers.arxiv_2411_01131

open Polynomial Complex Finset

/-! ### Part 1: Reversed Polynomials and Palindromic Structure -/

/-- The degree-`N` reciprocal (reversed) polynomial `∑_{k=0}^N p.coeff (N - k) X^k`. -/
noncomputable def revPoly (N : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (N + 1), C (p.coeff (N - k)) * X ^ k

private theorem eval_finset_sum' {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x :=
  map_sum (Polynomial.evalRingHom x) f s

private theorem finset_sum_coeff' {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k :=
  map_sum (Polynomial.lcoeff R k) f s

private theorem algebraMap_real_complex (r : ℝ) : algebraMap ℝ ℂ r = (r : ℂ) := rfl

private theorem eval_map_ofReal (p : Polynomial ℝ) (x : ℝ) :
    (p.map (algebraMap ℝ ℂ)).eval (x : ℂ) = ((p.eval x : ℝ) : ℂ) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [algebraMap_real_complex]

private theorem coeff_comp_neg_X (p : Polynomial ℝ) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℝ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, hp, hq, Polynomial.coeff_add, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, show (-X : Polynomial ℝ) ^ n = C ((-1 : ℝ) ^ n) * X ^ n by
      rw [show (-X : Polynomial ℝ) = C (-1) * X by simp, mul_pow, ← map_pow]]
    rw [← mul_assoc, ← map_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
    by_cases h : n = k
    · subst h; simp [mul_comm]
    · simp [Ne.symm h]

private theorem natDegree_revPoly_le (N : ℕ) (p : Polynomial ℝ) :
    (revPoly N p).natDegree ≤ N := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans hle

private theorem eval_revPoly_complex (N : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ N)
    {z : ℂ} (hz : z ≠ 0) :
    ((revPoly N p).map (algebraMap ℝ ℂ)).eval z =
      z ^ N * (p.map (algebraMap ℝ ℂ)).eval z⁻¹ := by
  have hmap : (revPoly N p).map (algebraMap ℝ ℂ) =
      ∑ k ∈ Finset.range (N + 1), C (p.coeff (N - k) : ℂ) * X ^ k := by
    simp [revPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
      algebraMap_real_complex]
  rw [hmap, eval_finset_sum']
  have hp_eval : (p.map (algebraMap ℝ ℂ)).eval z⁻¹ =
      ∑ j ∈ Finset.range (N + 1), (p.coeff j : ℂ) * (z⁻¹) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (n := N + 1)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Polynomial.coeff_map, algebraMap_real_complex]
    · exact Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hp)
  rw [hp_eval, Finset.mul_sum]
  conv_rhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : N + 1 - 1 - k = N - k := by omega
  rw [hsub]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    inv_pow]
  have hpow : z ^ N * (z ^ (N - k))⁻¹ = z ^ k := by
    have hsplit : z ^ N = z ^ k * z ^ (N - k) := by rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hz), mul_one]
  linear_combination (p.coeff (N - k) : ℂ) * hpow.symm

private theorem eval_revPoly_real (N : ℕ) (p : Polynomial ℝ) (hp : p.natDegree ≤ N)
    {x : ℝ} (hx : x ≠ 0) :
    (revPoly N p).eval x = x ^ N * p.eval x⁻¹ := by
  have hc := eval_revPoly_complex N p hp (Complex.ofReal_ne_zero.mpr hx)
  have hL : ((revPoly N p).map (algebraMap ℝ ℂ)).eval (x : ℂ) = (((revPoly N p).eval x : ℝ) : ℂ) :=
    eval_map_ofReal _ _
  have hR : (p.map (algebraMap ℝ ℂ)).eval (x : ℂ)⁻¹ = ((p.eval x⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_inv]; exact eval_map_ofReal _ _
  rw [hL, hR, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hc
  exact Complex.ofReal_injective hc

private theorem poly_eq_of_eval_eq_nonzero {p q : Polynomial ℝ}
    (h : ∀ x : ℝ, x ≠ 0 → p.eval x = q.eval x) : p = q := by
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℝ := (Finset.range ((p - q).natDegree + 1)).image (fun n : ℕ ↦ (n + 1 : ℝ))
  have hsub_roots : S ⊆ (p - q).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot, Polynomial.eval_sub]
    rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    have hpos : (n + 1 : ℝ) ≠ 0 := by positivity
    exact sub_eq_zero.mpr (h _ hpos)
  have hcard1 : S.card = (p - q).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (fun a b hab ↦ by exact_mod_cast add_right_cancel hab),
      Finset.card_range]
  have hcard2 : (p - q).roots.toFinset.card ≤ (p - q).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have hle := Finset.card_le_card hsub_roots
  omega

private theorem revPoly_mul {M N : ℕ} {p q : Polynomial ℝ}
    (hp : p.natDegree ≤ M) (hq : q.natDegree ≤ N) :
    revPoly (M + N) (p * q) = revPoly M p * revPoly N q := by
  refine poly_eq_of_eval_eq_nonzero fun x hx ↦ ?_
  have hpq : (p * q).natDegree ≤ M + N := (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hp hq)
  rw [eval_revPoly_real (M + N) (p * q) hpq hx, Polynomial.eval_mul, Polynomial.eval_mul,
    eval_revPoly_real M p hp hx, eval_revPoly_real N q hq hx, pow_add]
  ring

private theorem revPoly_X_two : revPoly 2 (X : Polynomial ℝ) = X := by
  ext k
  simp only [revPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  rcases k with _ | _ | _ | k <;> simp

private theorem eval_real_map_conj (p : Polynomial ℝ) (z : ℂ) :
    (p.map (algebraMap ℝ ℂ)).eval ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) ((p.map (algebraMap ℝ ℂ)).eval z) := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Polynomial.coeff_map]

private theorem exp_neg_I_mul (θ : ℝ) :
    Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
      (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
  ring

private theorem exp_I_mul_inv (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ =
      (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) := by
  rw [← Complex.exp_neg, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

private theorem norm_sq_eq_mul_conj (w : ℂ) :
    ((‖w‖ ^ 2 : ℝ) : ℂ) = w * (starRingEnd ℂ) w := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem palindromic_eval_unitCircle {d : ℕ} {f : Polynomial ℝ}
    (hdeg : f.natDegree ≤ 2 * d) (hpal : revPoly (2 * d) f = f) (θ : ℝ) :
    ∃ v : ℝ, (f.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
      (v : ℂ) * Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) := by
  set w : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set u : ℂ := Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ))
  set val : ℂ := u⁻¹ * (f.map (algebraMap ℝ ℂ)).eval w
  have hu2 : u ^ 2 = w ^ (2 * d) := by
    simp only [u, w, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hconj : (starRingEnd ℂ) val = val := by
    have hrev := eval_revPoly_complex (2 * d) f hdeg (z := w) (Complex.exp_ne_zero _)
    rw [hpal, exp_I_mul_inv, eval_real_map_conj] at hrev
    have hu_conj : (starRingEnd ℂ) u = u⁻¹ := by
      simp only [u, ← Complex.exp_conj, ← Complex.exp_neg]
      congr 1; simp
    have hu_inv_conj : (starRingEnd ℂ) u⁻¹ = u := by
      rw [map_inv₀, hu_conj, inv_inv]
    simp only [val, map_mul, hu_inv_conj]
    have hmul : w ^ (2 * d) * (starRingEnd ℂ) ((f.map (algebraMap ℝ ℂ)).eval w) =
        (f.map (algebraMap ℝ ℂ)).eval w := hrev.symm
    rw [← hu2] at hmul
    have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
    calc u * (starRingEnd ℂ) ((f.map (algebraMap ℝ ℂ)).eval w)
        = u⁻¹ * (u ^ 2 * (starRingEnd ℂ) ((f.map (algebraMap ℝ ℂ)).eval w)) := by
          rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hu_ne, one_mul]
      _ = u⁻¹ * (f.map (algebraMap ℝ ℂ)).eval w := by rw [hmul]
  refine ⟨val.re, ?_⟩
  have hreal : (val.re : ℂ) = val := Complex.conj_eq_iff_re.mp hconj
  rw [hreal]
  dsimp only [val]
  rw [mul_comm, ← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul]

/-! ### Part 2: Strict Real Palindromic Fejér–Riesz Factorization -/

/-- Strict real palindromic Fejér–Riesz factorization:
any palindromic `f ∈ ℝ[X]` (`f.natDegree ≤ 2 * d`, `revPoly (2 * d) f = f`) whose unit-circle
trigonometric evaluation `e^{-i d θ} f(e^{iθ})` is strictly positive for all `θ ∈ ℝ` admits a
real spectral factor `B ∈ ℝ[X]` of degree `≤ d` such that
`f(e^{iθ}) = e^{i d θ} ‖B(e^{iθ})‖²` for every `θ ∈ ℝ`. -/
theorem fejerRiesz_palindromic_real (d : ℕ) :
    ∀ f : Polynomial ℝ,
      f.natDegree ≤ 2 * d →
      revPoly (2 * d) f = f →
      (∀ θ : ℝ, ∃ v : ℝ, 0 < v ∧
        (f.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
          (v : ℂ) * Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ))) →
      ∃ B : Polynomial ℝ, B.natDegree ≤ d ∧
        ∀ θ : ℝ,
          (f.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
            ((‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hdeg hpal hpos
    by_cases hd0 : d = 0
    · subst hd0
      have hdeg0 : f.natDegree = 0 := by omega
      obtain ⟨v, hv_pos, hv_eq⟩ := hpos 0
      have hf_eq : f = C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc0 : f.coeff 0 = v := by
        rw [hf_eq] at hv_eq
        simp only [Polynomial.map_C, Polynomial.eval_C, Nat.cast_zero, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, mul_one, algebraMap_real_complex] at hv_eq
        exact Complex.ofReal_injective hv_eq
      refine ⟨C (Real.sqrt v), (Polynomial.natDegree_C _).le, fun θ ↦ ?_⟩
      rw [hf_eq, hc0]
      simp only [Polynomial.map_C, Polynomial.eval_C, Nat.cast_zero, Complex.ofReal_zero, mul_zero,
        zero_mul, Complex.exp_zero, mul_one, algebraMap_real_complex, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg v), Real.sq_sqrt hv_pos.le]
    · have hd_pos : 1 ≤ d := by omega
      have hf_ne : f ≠ 0 := by
        intro hf0
        obtain ⟨v, hv_pos, hv_eq⟩ := hpos 0
        rw [hf0, Polynomial.map_zero, Polynomial.eval_zero] at hv_eq
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hv_eq
        have : v = 0 := Complex.ofReal_injective hv_eq.symm
        linarith
      by_cases hc0 : f.coeff 0 = 0
      · -- Factor out `X`: `f = X * f₁` with `f₁` palindromic of half-degree `d - 1`!
        have hX_dvd : X ∣ f := by
          rw [Polynomial.X_dvd_iff]; exact hc0
        obtain ⟨f₁, hf₁⟩ := hX_dvd
        have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf_ne (by rw [hf₁, h0, mul_zero])
        have hcoeff_top : f.coeff (2 * d) = 0 := by
          have h1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff (2 * d)) hpal.symm
          have hrev_top : (revPoly (2 * d) f).coeff (2 * d) = f.coeff 0 := by
            simp only [revPoly, finset_sum_coeff', Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single (2 * d)]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
          rw [h1, hrev_top, hc0]
        have hf_deg_lt : f.natDegree < 2 * d := by
          by_contra hge
          have heq : f.natDegree = 2 * d := by omega
          have hlc : f.coeff (2 * d) ≠ 0 := by
            rw [← heq]; exact Polynomial.leadingCoeff_ne_zero.mpr hf_ne
          exact hlc hcoeff_top
        have hf₁_deg : f₁.natDegree ≤ 2 * (d - 1) := by
          have hm : (X * f₁).natDegree = 1 + f₁.natDegree := by
            rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hf₁_ne, Polynomial.natDegree_X]
          rw [← hf₁] at hm
          omega
        have hf₁_pal : revPoly (2 * (d - 1)) f₁ = f₁ := by
          have hmul : revPoly (2 + 2 * (d - 1)) (X * f₁) =
              revPoly 2 X * revPoly (2 * (d - 1)) f₁ :=
            revPoly_mul (by simp) hf₁_deg
          rw [show 2 + 2 * (d - 1) = 2 * d by omega, ← hf₁, hpal, revPoly_X_two] at hmul
          rw [hf₁] at hmul
          exact (mul_left_cancel₀ Polynomial.X_ne_zero hmul).symm
        have hf₁_pos : ∀ θ : ℝ, ∃ v : ℝ, 0 < v ∧
            (f₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
              (v : ℂ) * Complex.exp (Complex.I * (((d - 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
          intro θ
          obtain ⟨v, hv_pos, hv_eq⟩ := hpos θ
          refine ⟨v, hv_pos, ?_⟩
          rw [hf₁, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
            Polynomial.eval_X] at hv_eq
          have hexp : Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) =
              Complex.exp (Complex.I * (θ : ℂ)) *
                Complex.exp (Complex.I * (((d - 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
            rw [← Complex.exp_add]
            congr 1
            have hd1 : ((d : ℝ) : ℂ) = 1 + (((d - 1 : ℕ) : ℝ) : ℂ) := by
              exact_mod_cast (show d = 1 + (d - 1) by omega)
            rw [hd1]; ring
          rw [hexp] at hv_eq
          have hmul : Complex.exp (Complex.I * (θ : ℂ)) *
              (f₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
            Complex.exp (Complex.I * (θ : ℂ)) *
              ((v : ℂ) * Complex.exp (Complex.I * (((d - 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ))) := by
            rw [hv_eq]; ring
          exact mul_left_cancel₀ (Complex.exp_ne_zero _) hmul
        obtain ⟨B, hB_deg, hB_eq⟩ := ih (d - 1) (by omega) f₁ hf₁_deg hf₁_pal hf₁_pos
        refine ⟨B, hB_deg.trans (by omega), fun θ ↦ ?_⟩
        rw [hf₁, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
          hB_eq θ]
        have hexp : Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * (θ : ℂ)) *
              Complex.exp (Complex.I * (((d - 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          have hd1 : ((d : ℝ) : ℂ) = 1 + (((d - 1 : ℕ) : ℝ) : ℂ) := by
            exact_mod_cast (show d = 1 + (d - 1) by omega)
          rw [hd1]; ring
        rw [hexp]; ring
      · -- `f.coeff 0 ≠ 0`, so `f.natDegree = 2 * d ≥ 2` and `f_ℂ` has a root `0 < ‖ρ‖ < 1`.
        have hcoeff_top : f.coeff (2 * d) ≠ 0 := by
          have h1 := congrArg (fun p : Polynomial ℝ ↦ p.coeff (2 * d)) hpal.symm
          have hrev_top : (revPoly (2 * d) f).coeff (2 * d) = f.coeff 0 := by
            simp only [revPoly, finset_sum_coeff', Polynomial.coeff_C_mul,
              Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
            rw [Finset.sum_eq_single (2 * d)]
            · simp
            · intro k _ hk; simp [Ne.symm hk]
            · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem
          rw [h1, hrev_top]; exact hc0
        have hf_deg : f.natDegree = 2 * d :=
          le_antisymm hdeg (Polynomial.le_natDegree_of_ne_zero hcoeff_top)
        have hfC_deg : 0 < (f.map (algebraMap ℝ ℂ)).degree := by
          have hnd : (f.map (algebraMap ℝ ℂ)).natDegree = 2 * d := by
            rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective, hf_deg]
          rw [Polynomial.degree_eq_natDegree (Polynomial.map_ne_zero hf_ne), hnd]
          exact_mod_cast (show 0 < 2 * d by omega)
        obtain ⟨ρ₀, hρ₀_root⟩ := Complex.exists_root hfC_deg
        have hroot_ne_zero : ∀ z : ℂ, (f.map (algebraMap ℝ ℂ)).eval z = 0 → z ≠ 0 := by
          intro z hz h0
          rw [h0, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map,
            algebraMap_real_complex] at hz
          exact hc0 (Complex.ofReal_injective hz)
        have hroot_norm_ne_one : ∀ z : ℂ, (f.map (algebraMap ℝ ℂ)).eval z = 0 → ‖z‖ ≠ 1 := by
          intro z hz hn1
          have hz_exp : z = Complex.exp (Complex.I * (z.arg : ℂ)) := by
            have := Complex.norm_mul_exp_arg_mul_I z
            rw [hn1, Complex.ofReal_one, one_mul, mul_comm] at this
            exact this.symm
          obtain ⟨v, hv_pos, hv_eq⟩ := hpos z.arg
          rw [hz_exp] at hz
          rw [hz] at hv_eq
          have hv0 : (v : ℂ) = 0 :=
            (mul_eq_zero.mp hv_eq.symm).resolve_right (Complex.exp_ne_zero _)
          have : v = 0 := Complex.ofReal_injective hv0
          linarith
        have hroot_inv : ∀ z : ℂ, (f.map (algebraMap ℝ ℂ)).eval z = 0 →
            (f.map (algebraMap ℝ ℂ)).eval z⁻¹ = 0 := by
          intro z hz
          have hne := hroot_ne_zero z hz
          have hrev := eval_revPoly_complex (2 * d) f hdeg hne
          rw [hpal, hz] at hrev
          exact (mul_eq_zero.mp hrev.symm).resolve_left (pow_ne_zero _ hne)
        -- Pick `ρ` among `{ρ₀, ρ₀⁻¹}` with `0 < ‖ρ‖ < 1`!
        obtain ⟨ρ, hρ_root, hρ_ne0, hρ_lt1⟩ :
            ∃ ρ : ℂ, (f.map (algebraMap ℝ ℂ)).eval ρ = 0 ∧ ρ ≠ 0 ∧ ‖ρ‖ < 1 := by
          have hne0 := hroot_ne_zero ρ₀ hρ₀_root
          have hne1 := hroot_norm_ne_one ρ₀ hρ₀_root
          rcases lt_or_gt_of_ne hne1 with hlt | hgt
          · exact ⟨ρ₀, hρ₀_root, hne0, hlt⟩
          · refine ⟨ρ₀⁻¹, hroot_inv ρ₀ hρ₀_root, inv_ne_zero hne0, ?_⟩
            rw [norm_inv]
            exact inv_lt_one_of_one_lt₀ hgt
        by_cases him : ρ.im = 0
        · -- Subcase A: real root `r = ρ.re` with `0 < |r| < 1`!
          set r : ℝ := ρ.re
          have hρ_eq : ρ = (r : ℂ) := Complex.ext rfl (by simpa using him)
          have hr_ne0 : r ≠ 0 := fun h0 ↦ hρ_ne0 (by rw [hρ_eq, h0, Complex.ofReal_zero])
          have hr_abs_lt1 : |r| < 1 := by
            rw [hρ_eq, Complex.norm_real, Real.norm_eq_abs] at hρ_lt1; exact hρ_lt1
          have hr_root : f.eval r = 0 := by
            rw [hρ_eq, eval_map_ofReal] at hρ_root
            exact Complex.ofReal_injective hρ_root
          have hrinv_root : f.eval r⁻¹ = 0 := by
            have h1 := hroot_inv ρ hρ_root
            rw [hρ_eq, ← Complex.ofReal_inv, eval_map_ofReal] at h1
            exact Complex.ofReal_injective h1
          let p₁ : Polynomial ℝ := X - C r
          let p₁s : Polynomial ℝ := 1 - C r * X
          have hp₁_dvd : p₁ ∣ f := Polynomial.dvd_iff_isRoot.mpr hr_root
          have hp₁s_dvd : p₁s ∣ f := by
            have hdiv : X - C r⁻¹ ∣ f := Polynomial.dvd_iff_isRoot.mpr hrinv_root
            obtain ⟨q, hq⟩ := hdiv
            refine ⟨C (-r⁻¹) * q, ?_⟩
            have hrel : p₁s * C (-r⁻¹) = X - C r⁻¹ := by
              refine poly_eq_of_eval_eq_nonzero fun x _ ↦ ?_
              simp only [p₁s, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_one,
                Polynomial.eval_C, Polynomial.eval_X]
              field_simp [hr_ne0]; ring
            rw [← mul_assoc, hrel, hq]
          have hcop : IsCoprime p₁ p₁s := by
            rw [(Polynomial.irreducible_X_sub_C r).coprime_iff_not_dvd]
            intro hdvd
            have h0 := Polynomial.dvd_iff_isRoot.mp hdvd
            simp only [p₁s, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_one,
              Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h0
            have hsq : r ^ 2 < 1 := by nlinarith [abs_lt.mp hr_abs_lt1]
            nlinarith
          have hq₁_dvd : p₁ * p₁s ∣ f := hcop.mul_dvd hp₁_dvd hp₁s_dvd
          obtain ⟨f₁, hf₁⟩ := hq₁_dvd
          have hf₁_ne : f₁ ≠ 0 := fun h0 ↦ hf_ne (by rw [hf₁, h0, mul_zero])
          have hq₁_deg : (p₁ * p₁s).natDegree = 2 := by
            have h1 : p₁.natDegree = 1 := Polynomial.natDegree_X_sub_C r
            have h2 : p₁s.natDegree = 1 := by
              have hle : p₁s.natDegree ≤ 1 :=
                (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
                  ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
              have hge : 1 ≤ p₁s.natDegree := by
                refine Polynomial.le_natDegree_of_ne_zero ?_
                rw [show p₁s.coeff 1 = -r by
                  simp [p₁s, Polynomial.coeff_one]]
                exact neg_ne_zero.mpr hr_ne0
              omega
            rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero r)
              (by intro h0; rw [h0] at h2; simp at h2), h1, h2]
          have hq₁_ne : p₁ * p₁s ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hq₁_deg; omega
          have hq₁_pal : revPoly 2 (p₁ * p₁s) = p₁ * p₁s := by
            refine poly_eq_of_eval_eq_nonzero fun x hx ↦ ?_
            rw [eval_revPoly_real 2 (p₁ * p₁s) (by omega) hx]
            simp only [p₁, p₁s, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_one]
            field_simp
          have hf₁_deg : f₁.natDegree ≤ 2 * (d - 1) := by
            have hm := Polynomial.natDegree_mul hq₁_ne hf₁_ne
            rw [← hf₁, hf_deg, hq₁_deg] at hm
            omega
          have hf₁_pal : revPoly (2 * (d - 1)) f₁ = f₁ := by
            have hmul := revPoly_mul (M := 2) (N := 2 * (d - 1)) (p := p₁ * p₁s) (q := f₁)
              (by omega) hf₁_deg
            rw [show 2 + 2 * (d - 1) = 2 * d by omega, ← hf₁, hpal, hq₁_pal] at hmul
            rw [hf₁] at hmul
            exact (mul_left_cancel₀ hq₁_ne hmul).symm
          have hq₁_unit (θ : ℝ) :
              ((p₁ * p₁s).map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
                ((‖(p₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 : ℝ) :
                  ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
            rw [Polynomial.map_mul, Polynomial.eval_mul, norm_sq_eq_mul_conj]
            simp only [p₁, p₁s, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
              Polynomial.map_one, Polynomial.map_mul, Polynomial.eval_sub, Polynomial.eval_X,
              Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_mul, algebraMap_real_complex,
              map_sub, Complex.conj_ofReal, ← exp_I_mul_inv]
            have hne := Complex.exp_ne_zero (Complex.I * (θ : ℂ))
            field_simp
          have hp₁_pos (θ : ℝ) :
              0 < ‖(p₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
            apply sq_pos_of_pos
            rw [norm_pos_iff]
            intro h0
            simp only [p₁, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, algebraMap_real_complex,
              sub_eq_zero] at h0
            have hn1 : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
              rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
            rw [h0, Complex.norm_real, Real.norm_eq_abs] at hn1
            linarith
          have hf₁_pos : ∀ θ : ℝ, ∃ v : ℝ, 0 < v ∧
              (f₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
                (v : ℂ) * Complex.exp (Complex.I * (((d - 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
            intro θ
            obtain ⟨v, hv_pos, hv_eq⟩ := hpos θ
            set w : ℝ := ‖(p₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2
            have hw_pos : 0 < w := hp₁_pos θ
            refine ⟨v / w, div_pos hv_pos hw_pos, ?_⟩
            rw [hf₁, Polynomial.map_mul, Polynomial.eval_mul, hq₁_unit θ] at hv_eq
            have hexp : Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) =
                Complex.exp (Complex.I * (θ : ℂ)) *
                  Complex.exp (Complex.I * (((d - 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
              rw [← Complex.exp_add]; congr 1
              have hd1 : ((d : ℝ) : ℂ) = 1 + (((d - 1 : ℕ) : ℝ) : ℂ) := by
                exact_mod_cast (show d = 1 + (d - 1) by omega)
              rw [hd1]; ring
            rw [hexp] at hv_eq
            have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
            have hfac : ((w : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
                (f₁.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
              ((w : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
                (((v / w : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((d - 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ))) := by
              rw [hv_eq, Complex.ofReal_div]
              field_simp
            exact mul_left_cancel₀ (mul_ne_zero hwC (Complex.exp_ne_zero _)) hfac
          obtain ⟨B₁, hB₁_deg, hB₁_eq⟩ := ih (d - 1) (by omega) f₁ hf₁_deg hf₁_pal hf₁_pos
          refine ⟨p₁ * B₁, ?_, fun θ ↦ ?_⟩
          · exact (Polynomial.natDegree_mul_le).trans (by rw [Polynomial.natDegree_X_sub_C]; omega)
          · rw [hf₁, Polynomial.map_mul, Polynomial.eval_mul, hq₁_unit θ, hB₁_eq θ,
              Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow, Complex.ofReal_mul]
            have hexp : Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) =
                Complex.exp (Complex.I * (θ : ℂ)) *
                  Complex.exp (Complex.I * (((d - 1 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
              rw [← Complex.exp_add]; congr 1
              have hd1 : ((d : ℝ) : ℂ) = 1 + (((d - 1 : ℕ) : ℝ) : ℂ) := by
                exact_mod_cast (show d = 1 + (d - 1) by omega)
              rw [hd1]; ring
            rw [hexp]; ring
        · -- Subcase B: non-real complex root `ρ` with `0 < ‖ρ‖ < 1` and `ρ.im ≠ 0`!
          let hρ : Polynomial ℝ := X ^ 2 - C (2 * ρ.re) * X + C (‖ρ‖ ^ 2)
          let hρs : Polynomial ℝ := C (‖ρ‖ ^ 2) * X ^ 2 - C (2 * ρ.re) * X + 1
          have hhρ_dvd : hρ ∣ f := by
            refine Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero f ?_ him
            rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
          have hρinv_im : (ρ⁻¹).im ≠ 0 := by
            rw [Complex.inv_im]
            exact div_ne_zero (neg_ne_zero.mpr him) (Complex.normSq_pos.mpr hρ_ne0).ne'
          have hρinv_dvd_raw :
              X ^ 2 - C (2 * (ρ⁻¹).re) * X + C (‖ρ⁻¹‖ ^ 2) ∣ f := by
            refine Polynomial.quadratic_dvd_of_aeval_eq_zero_im_ne_zero f ?_ hρinv_im
            rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
            exact hroot_inv ρ hρ_root
          have hnorm_pos : 0 < ‖ρ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ_ne0)
          have hρs_eq :
              C (‖ρ‖ ^ 2) * (X ^ 2 - C (2 * (ρ⁻¹).re) * X + C (‖ρ⁻¹‖ ^ 2)) = hρs := by
            have hre_inv : ‖ρ‖ ^ 2 * (ρ⁻¹).re = ρ.re := by
              rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
              field_simp [hnorm_pos.ne']
            have hnorm_inv : ‖ρ‖ ^ 2 * ‖ρ⁻¹‖ ^ 2 = 1 := by
              rw [norm_inv, inv_pow, mul_inv_cancel₀ hnorm_pos.ne']
            refine poly_eq_of_eval_eq_nonzero fun x _ ↦ ?_
            simp only [hρs, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
            linear_combination -(2 * x) * hre_inv + hnorm_inv
          have hhρs_dvd : hρs ∣ f := by
            obtain ⟨q, hq⟩ := hρinv_dvd_raw
            refine ⟨C ((‖ρ‖ ^ 2)⁻¹) * q, ?_⟩
            rw [← hρs_eq, hq]
            have h1 : C (‖ρ‖ ^ 2) * C ((‖ρ‖ ^ 2)⁻¹) = (1 : Polynomial ℝ) := by
              rw [← map_mul, mul_inv_cancel₀ hnorm_pos.ne', map_one]
            linear_combination
              -((X ^ 2 - C (2 * (ρ⁻¹).re) * X + C (‖ρ⁻¹‖ ^ 2)) * q) * h1
          have hhρ_eval_real (x : ℝ) : hρ.eval x > 0 := by
            simp only [hρ, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
            have hsq : ‖ρ‖ ^ 2 = ρ.re ^ 2 + ρ.im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
            rw [hsq]
            have him2 : 0 < ρ.im ^ 2 := sq_pos_of_ne_zero him
            nlinarith [sq_nonneg (x - ρ.re)]
          have hhρ_deg : hρ.natDegree = 2 := by
            have h1 : (X ^ 2 - C (2 * ρ.re) * X : Polynomial ℝ).natDegree = 2 := by
              rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
              · simp
              · exact (Polynomial.natDegree_C_mul_le _ X).trans_lt (by simp)
            rw [show hρ = (X ^ 2 - C (2 * ρ.re) * X) + C (‖ρ‖ ^ 2) from rfl,
              Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; simp), h1]
          have hhρs_deg : hρs.natDegree = 2 := by
            have h1 : (C (‖ρ‖ ^ 2) * X ^ 2 - C (2 * ρ.re) * X : Polynomial ℝ).natDegree = 2 := by
              rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
              · rw [Polynomial.natDegree_C_mul_X_pow 2 _ hnorm_pos.ne']
              · rw [Polynomial.natDegree_C_mul_X_pow 2 _ hnorm_pos.ne']
                exact (Polynomial.natDegree_C_mul_le _ X).trans_lt (by simp)
            rw [show hρs = (C (‖ρ‖ ^ 2) * X ^ 2 - C (2 * ρ.re) * X) + 1 from rfl,
              Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [h1]; simp), h1]
          have hhρ_irred : Irreducible hρ := by
            refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
            · have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu; omega
            · have ha_ne : a ≠ 0 := fun h0 ↦ by
                rw [h0, zero_mul] at hab; rw [hab, Polynomial.natDegree_zero] at hhρ_deg; omega
              have hb_ne : b ≠ 0 := fun h0 ↦ by
                rw [h0, mul_zero] at hab; rw [hab, Polynomial.natDegree_zero] at hhρ_deg; omega
              have hdeg_sum := Polynomial.natDegree_mul ha_ne hb_ne
              rw [← hab, hhρ_deg] at hdeg_sum
              by_cases ha0 : a.natDegree = 0
              · left
                rw [Polynomial.eq_C_of_natDegree_eq_zero ha0]
                exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
                  ha_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero ha0, h0, map_zero]))
              · by_cases hb0 : b.natDegree = 0
                · right
                  rw [Polynomial.eq_C_of_natDegree_eq_zero hb0]
                  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr fun h0 ↦
                    hb_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero hb0, h0, map_zero]))
                · exfalso
                  have ha1 : a.natDegree = 1 := by omega
                  have halc : a.coeff 1 ≠ 0 := by
                    rw [← ha1]; exact Polynomial.leadingCoeff_ne_zero.mpr ha_ne
                  have ha_eq : a = C (a.coeff 1) * X + C (a.coeff 0) := by
                    ext k
                    rcases k with _ | _ | k
                    · simp
                    · simp
                    · simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X,
                        Polynomial.coeff_C_succ, add_zero]
                      have h1 : a.coeff (k + 2) = 0 :=
                        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
                      have h2 : (C (a.coeff 1)).coeff (k + 1) = 0 := Polynomial.coeff_C_succ
                      simpa [h2] using h1
                  have hrt : a.eval (-(a.coeff 0 / a.coeff 1)) = 0 := by
                    rw [ha_eq]; simp; field_simp; ring
                  have h0 : hρ.eval (-(a.coeff 0 / a.coeff 1)) = 0 := by
                    rw [hab, Polynomial.eval_mul, hrt, zero_mul]
                  linarith [hhρ_eval_real (-(a.coeff 0 / a.coeff 1))]
          have hhρ_eval_ρ : (hρ.map (algebraMap ℝ ℂ)).eval ρ = 0 := by
            simp only [hρ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
              Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
              Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, algebraMap_real_complex]
            have hconj : ρ + (starRingEnd ℂ) ρ = (2 * ρ.re : ℂ) := by
              rw [Complex.add_conj]; push_cast; ring
            have hmul : ρ * (starRingEnd ℂ) ρ = ((‖ρ‖ ^ 2 : ℝ) : ℂ) :=
              (norm_sq_eq_mul_conj ρ).symm
            rw [← hmul, show ((2 * ρ.re : ℝ) : ℂ) = (2 * ρ.re : ℂ) by push_cast; rfl, ← hconj]
            ring
          have hhρs_eval_ρ : (hρs.map (algebraMap ℝ ℂ)).eval ρ ≠ 0 := by
            intro h0
            simp only [hρs, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
              Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
              Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
              Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one,
              algebraMap_real_complex] at h0
            have hsub := congrArg (fun z ↦ z) (sub_eq_zero.mpr (h0.trans hhρ_eval_ρ.symm))
            simp only [hρ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
              Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
              Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
              Polynomial.eval_C, algebraMap_real_complex] at hsub
            have hfac : (((‖ρ‖ ^ 2 - 1 : ℝ) : ℂ)) * (ρ ^ 2 - 1) = 0 := by
              rw [Complex.ofReal_sub, Complex.ofReal_one]; linear_combination hsub
            have h1 : ((‖ρ‖ ^ 2 - 1 : ℝ) : ℂ) ≠ 0 := by
              apply Complex.ofReal_ne_zero.mpr
              nlinarith [norm_nonneg ρ]
            have h2 : ρ ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left h1)
            have hn1 : ‖ρ‖ ^ 2 = 1 := by
              have := congrArg norm h2
              rw [norm_pow, norm_one] at this; exact this
            nlinarith [norm_nonneg ρ]
          have hcop : IsCoprime hρ hρs := by
            rw [hhρ_irred.coprime_iff_not_dvd]
            rintro ⟨q, hq⟩
            apply hhρs_eval_ρ
            rw [hq, Polynomial.map_mul, Polynomial.eval_mul, hhρ_eval_ρ, zero_mul]
          have hq₂_dvd : hρ * hρs ∣ f := hcop.mul_dvd hhρ_dvd hhρs_dvd
          obtain ⟨f₂, hf₂⟩ := hq₂_dvd
          have hf₂_ne : f₂ ≠ 0 := fun h0 ↦ hf_ne (by rw [hf₂, h0, mul_zero])
          have hq₂_deg : (hρ * hρs).natDegree = 4 := by
            rw [Polynomial.natDegree_mul (by intro h0; rw [h0] at hhρ_deg; simp at hhρ_deg)
              (by intro h0; rw [h0] at hhρs_deg; simp at hhρs_deg), hhρ_deg, hhρs_deg]
          have hq₂_ne : hρ * hρs ≠ 0 := by
            intro h0; rw [h0, Polynomial.natDegree_zero] at hq₂_deg; omega
          have hd2 : 2 ≤ d := by
            have hm := Polynomial.natDegree_mul hq₂_ne hf₂_ne
            rw [← hf₂, hf_deg, hq₂_deg] at hm
            omega
          have hq₂_pal : revPoly 4 (hρ * hρs) = hρ * hρs := by
            refine poly_eq_of_eval_eq_nonzero fun x hx ↦ ?_
            rw [eval_revPoly_real 4 (hρ * hρs) (by omega) hx]
            simp only [hρ, hρs, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
              Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one]
            field_simp; ring
          have hf₂_deg : f₂.natDegree ≤ 2 * (d - 2) := by
            have hm := Polynomial.natDegree_mul hq₂_ne hf₂_ne
            rw [← hf₂, hf_deg, hq₂_deg] at hm
            omega
          have hf₂_pal : revPoly (2 * (d - 2)) f₂ = f₂ := by
            have hmul := revPoly_mul (M := 4) (N := 2 * (d - 2)) (p := hρ * hρs) (q := f₂)
              (by omega) hf₂_deg
            rw [show 4 + 2 * (d - 2) = 2 * d by omega, ← hf₂, hpal, hq₂_pal] at hmul
            rw [hf₂] at hmul
            exact (mul_left_cancel₀ hq₂_ne hmul).symm
          have hq₂_unit (θ : ℝ) :
              ((hρ * hρs).map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
                ((‖(hρ.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 : ℝ) :
                  ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ)) := by
            rw [Polynomial.map_mul, Polynomial.eval_mul, norm_sq_eq_mul_conj, ← eval_real_map_conj,
              ← exp_I_mul_inv]
            have h2 : Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ)) =
                Complex.exp (Complex.I * (θ : ℂ)) ^ 2 := by
              rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
            rw [h2]
            have hne := Complex.exp_ne_zero (Complex.I * (θ : ℂ))
            have hrel : (hρs.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
                Complex.exp (Complex.I * (θ : ℂ)) ^ 2 *
                  (hρ.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
              simp only [hρ, hρs, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
                Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one,
                Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
                Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, algebraMap_real_complex]
              field_simp; ring
            rw [hrel]; ring
          have hhρ_unit_pos (θ : ℝ) :
              0 < ‖(hρ.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 := by
            apply sq_pos_of_pos
            rw [norm_pos_iff]
            intro h0
            set z := Complex.exp (Complex.I * (θ : ℂ))
            have hz_norm : ‖z‖ = 1 := by
              dsimp only [z]; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
            have hfac : (z - ρ) * (z - (starRingEnd ℂ) ρ) = 0 := by
              simp only [hρ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
                Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
                Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
                Polynomial.eval_C, algebraMap_real_complex] at h0
              have hconj : ρ + (starRingEnd ℂ) ρ = ((2 * ρ.re : ℝ) : ℂ) := by
                rw [Complex.add_conj]
              have hmul : ρ * (starRingEnd ℂ) ρ = ((‖ρ‖ ^ 2 : ℝ) : ℂ) :=
                (norm_sq_eq_mul_conj ρ).symm
              linear_combination h0 - z * hconj + hmul
            rcases mul_eq_zero.mp hfac with h1 | h2
            · have : z = ρ := sub_eq_zero.mp h1
              rw [this] at hz_norm; linarith
            · have : z = (starRingEnd ℂ) ρ := sub_eq_zero.mp h2
              rw [this, Complex.norm_conj] at hz_norm; linarith
          have hf₂_pos : ∀ θ : ℝ, ∃ v : ℝ, 0 < v ∧
              (f₂.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
                (v : ℂ) * Complex.exp (Complex.I * (((d - 2 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
            intro θ
            obtain ⟨v, hv_pos, hv_eq⟩ := hpos θ
            set w : ℝ := ‖(hρ.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2
            have hw_pos : 0 < w := hhρ_unit_pos θ
            refine ⟨v / w, div_pos hv_pos hw_pos, ?_⟩
            rw [hf₂, Polynomial.map_mul, Polynomial.eval_mul, hq₂_unit θ] at hv_eq
            have hexp : Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) =
                Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ)) *
                  Complex.exp (Complex.I * (((d - 2 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
              rw [← Complex.exp_add]; congr 1
              have hd2' : ((d : ℝ) : ℂ) = 2 + (((d - 2 : ℕ) : ℝ) : ℂ) := by
                exact_mod_cast (show d = 2 + (d - 2) by omega)
              rw [hd2']; ring
            rw [hexp] at hv_eq
            have hwC : (w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
            have hfac : ((w : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ))) *
                (f₂.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (θ : ℂ))) =
              ((w : ℂ) * Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ))) *
                (((v / w : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((d - 2 : ℕ) : ℝ) : ℂ) * (θ : ℂ))) := by
              rw [hv_eq, Complex.ofReal_div]
              field_simp
            exact mul_left_cancel₀ (mul_ne_zero hwC (Complex.exp_ne_zero _)) hfac
          obtain ⟨B₂, hB₂_deg, hB₂_eq⟩ := ih (d - 2) (by omega) f₂ hf₂_deg hf₂_pal hf₂_pos
          refine ⟨hρ * B₂, ?_, fun θ ↦ ?_⟩
          · exact (Polynomial.natDegree_mul_le).trans (by rw [hhρ_deg]; omega)
          · rw [hf₂, Polynomial.map_mul, Polynomial.eval_mul, hq₂_unit θ, hB₂_eq θ,
              Polynomial.map_mul, Polynomial.eval_mul, norm_mul, mul_pow, Complex.ofReal_mul]
            have hexp : Complex.exp (Complex.I * ((d : ℝ) : ℂ) * (θ : ℂ)) =
                Complex.exp (Complex.I * (2 : ℂ) * (θ : ℂ)) *
                  Complex.exp (Complex.I * (((d - 2 : ℕ) : ℝ) : ℂ) * (θ : ℂ)) := by
              rw [← Complex.exp_add]; congr 1
              have hd2' : ((d : ℝ) : ℂ) = 2 + (((d - 2 : ℕ) : ℝ) : ℂ) := by
                exact_mod_cast (show d = 2 + (d - 2) by omega)
              rw [hd2']; ring
            rw [hexp]; ring

/-! ### Part 3: QSP Polynomial Completion (`P² + P_im² + (1 - X²) Q² = 1`) -/

private theorem chebyshev_T_coeff_parity (m : ℤ) (k : ℕ) (hk : k % 2 ≠ m.natAbs % 2) :
    (Polynomial.Chebyshev.T ℝ m).coeff k = 0 := by
  have heval : ∀ x : ℝ, (Polynomial.Chebyshev.T ℝ m).eval (-x) =
      (-1 : ℝ) ^ m.natAbs * (Polynomial.Chebyshev.T ℝ m).eval x := by
    intro x
    rw [Polynomial.Chebyshev.T_eval_neg]
    have hpow : (m.negOnePow : ℝ) = (-1 : ℝ) ^ m.natAbs := by
      rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
      · have hev : Even m.natAbs := by
          have := congrArg Int.natAbs ht
          rw [← two_mul, Int.natAbs_mul] at this
          exact ⟨t.natAbs, by omega⟩
        rw [Int.negOnePow_even _ ⟨t, ht⟩, hev.neg_one_pow]; simp
      · have hodd : Odd m.natAbs := by
          have : m % 2 = 1 := by omega
          have h2 : m.natAbs % 2 = 1 := by omega
          exact Nat.odd_iff.mpr h2
        rw [Int.negOnePow_odd _ ⟨t, ht⟩, hodd.neg_one_pow]; simp
    rw [hpow]
  have hpoly : (Polynomial.Chebyshev.T ℝ m).comp (-X) =
      C ((-1 : ℝ) ^ m.natAbs) * Polynomial.Chebyshev.T ℝ m := by
    refine poly_eq_of_eval_eq_nonzero fun x _ ↦ ?_
    simp [Polynomial.eval_comp, heval]
  have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff k) hpoly
  have hcomp_coeff : ((Polynomial.Chebyshev.T ℝ m).comp (-X)).coeff k =
      (-1 : ℝ) ^ k * (Polynomial.Chebyshev.T ℝ m).coeff k :=
    coeff_comp_neg_X _ k
  rw [hcomp_coeff, Polynomial.coeff_C_mul] at hc
  have hne : (-1 : ℝ) ^ k ≠ (-1 : ℝ) ^ m.natAbs := by
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one m.natAbs with m0 | m1
    · omega
    · rw [(Nat.even_iff.mpr h0).neg_one_pow, (Nat.odd_iff.mpr m1).neg_one_pow]; norm_num
    · rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.even_iff.mpr m0).neg_one_pow]; norm_num
    · omega
  by_contra h0
  exact hne (mul_right_cancel₀ h0 hc)

private theorem chebyshev_U_coeff_parity (m : ℤ) (k : ℕ) (hk : k % 2 ≠ (m.natAbs - 1) % 2) :
    (Polynomial.Chebyshev.U ℝ (m - 1)).coeff k = 0 := by
  by_cases hm0 : m = 0
  · subst hm0; simp [Polynomial.Chebyshev.U_neg_one]
  · have hneg : ∀ x : ℝ, (Polynomial.Chebyshev.U ℝ (m - 1)).eval (-x) =
        (-1 : ℝ) ^ (m.natAbs - 1) * (Polynomial.Chebyshev.U ℝ (m - 1)).eval x := by
      -- Prove via `U_real_cos` on `(-1, 1)` and polynomial identity!
      have hpoly : (Polynomial.Chebyshev.U ℝ (m - 1)).comp (-X) =
          C ((-1 : ℝ) ^ (m.natAbs - 1)) * Polynomial.Chebyshev.U ℝ (m - 1) := by
        by_contra hne
        have hsub : (Polynomial.Chebyshev.U ℝ (m - 1)).comp (-X) -
            C ((-1 : ℝ) ^ (m.natAbs - 1)) * Polynomial.Chebyshev.U ℝ (m - 1) ≠ 0 :=
          sub_ne_zero.mpr hne
        set D := (Polynomial.Chebyshev.U ℝ (m - 1)).comp (-X) -
            C ((-1 : ℝ) ^ (m.natAbs - 1)) * Polynomial.Chebyshev.U ℝ (m - 1)
        let S : Finset ℝ :=
          (Finset.range (D.natDegree + 1)).image (fun n : ℕ ↦ Real.cos (Real.pi / (n + 2 : ℝ)))
        have hinj : Function.Injective (fun n : ℕ ↦ Real.cos (Real.pi / (n + 2 : ℝ))) := by
          intro a b hab
          have ha_mem : Real.pi / (a + 2 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
            constructor
            · positivity
            · exact div_le_self Real.pi_pos.le (by linarith)
          have hb_mem : Real.pi / (b + 2 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
            constructor
            · positivity
            · exact div_le_self Real.pi_pos.le (by linarith)
          have heq := Real.injOn_cos ha_mem hb_mem hab
          have hden : (a + 2 : ℝ) = (b + 2 : ℝ) := by
            have h1 : Real.pi / (a + 2 : ℝ) * (a + 2 : ℝ) * (b + 2 : ℝ) =
                Real.pi / (b + 2 : ℝ) * (a + 2 : ℝ) * (b + 2 : ℝ) := by rw [heq]
            have ha0 : (a + 2 : ℝ) ≠ 0 := by positivity
            have hb0 : (b + 2 : ℝ) ≠ 0 := by positivity
            field_simp [ha0, hb0] at h1
            exact h1.symm
          exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
        have hsub_roots : S ⊆ D.roots.toFinset := by
          intro x hx
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot]
          rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
          set θ : ℝ := Real.pi / (n + 2 : ℝ)
          have hθ_pos : 0 < θ := by dsimp only [θ]; positivity
          have hθ_lt : θ < Real.pi := by
            dsimp only [θ]; exact div_lt_self Real.pi_pos (by linarith)
          have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
          have h1 := Polynomial.Chebyshev.U_real_cos (n := m - 1) (θ := Real.pi - θ)
          have h2 := Polynomial.Chebyshev.U_real_cos (n := m - 1) (θ := θ)
          rw [Int.cast_sub, Int.cast_one, sub_add_cancel, Real.cos_pi_sub, Real.sin_pi_sub] at h1
          rw [Int.cast_sub, Int.cast_one, sub_add_cancel] at h2
          have hsin_m : Real.sin ((m : ℝ) * (Real.pi - θ)) =
              (-1 : ℝ) ^ (m.natAbs - 1) * Real.sin ((m : ℝ) * θ) := by
            have hmul : (m : ℝ) * (Real.pi - θ) = (m : ℝ) * Real.pi - (m : ℝ) * θ := by ring
            rw [hmul, Real.sin_sub, Real.sin_int_mul_pi, Real.cos_int_mul_pi, zero_mul, zero_sub]
            have hsign : -((-1 : ℝ) ^ m * Real.sin ((m : ℝ) * θ)) =
                (-1 : ℝ) ^ (m.natAbs - 1) * Real.sin ((m : ℝ) * θ) := by
              have hz : (-1 : ℝ) ^ m = (-1 : ℝ) ^ m.natAbs := by
                rcases Int.even_or_odd m with ⟨t, ht⟩ | ⟨t, ht⟩
                · have hev : Even m.natAbs := by
                    have := congrArg Int.natAbs ht
                    rw [← two_mul, Int.natAbs_mul] at this
                    exact ⟨t.natAbs, by omega⟩
                  rw [hev.neg_one_pow, ht, ← two_mul, zpow_mul, zpow_two,
                    show (-1 : ℝ) * -1 = 1 by norm_num, one_zpow]
                · have hodd : Odd m.natAbs := Nat.odd_iff.mpr (by omega)
                  rw [hodd.neg_one_pow, ht, zpow_add₀ (by norm_num), zpow_mul, zpow_two,
                    show (-1 : ℝ) * -1 = 1 by norm_num, one_zpow, zpow_one, one_mul]
              have hstep : (-1 : ℝ) ^ m.natAbs = (-1 : ℝ) * (-1 : ℝ) ^ (m.natAbs - 1) := by
                have hpos : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm0
                conv_lhs => rw [show m.natAbs = (m.natAbs - 1) + 1 by omega, pow_succ]
                ring
              rw [hz, hstep]; ring
            exact hsign
          rw [hsin_m, ← h2] at h1
          have heq_eval : (Polynomial.Chebyshev.U ℝ (m - 1)).eval (-Real.cos θ) =
              (-1 : ℝ) ^ (m.natAbs - 1) * (Polynomial.Chebyshev.U ℝ (m - 1)).eval (Real.cos θ) := by
            apply mul_right_cancel₀ hsin_ne
            linarith
          simp [D, Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_mul, heq_eval]
        have hcard1 : S.card = D.natDegree + 1 := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
        have hcard2 : D.roots.toFinset.card ≤ D.natDegree :=
          (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
        have hle := Finset.card_le_card hsub_roots
        omega
      intro x
      have := congrArg (fun p : Polynomial ℝ ↦ p.eval x) hpoly
      simpa [Polynomial.eval_comp] using this
    have hpoly : (Polynomial.Chebyshev.U ℝ (m - 1)).comp (-X) =
        C ((-1 : ℝ) ^ (m.natAbs - 1)) * Polynomial.Chebyshev.U ℝ (m - 1) := by
      refine poly_eq_of_eval_eq_nonzero fun x _ ↦ ?_
      simp [Polynomial.eval_comp, hneg]
    have hc := congrArg (fun p : Polynomial ℝ ↦ p.coeff k) hpoly
    have hcomp_coeff : ((Polynomial.Chebyshev.U ℝ (m - 1)).comp (-X)).coeff k =
        (-1 : ℝ) ^ k * (Polynomial.Chebyshev.U ℝ (m - 1)).coeff k :=
      coeff_comp_neg_X _ k
    rw [hcomp_coeff, Polynomial.coeff_C_mul] at hc
    have hne : (-1 : ℝ) ^ k ≠ (-1 : ℝ) ^ (m.natAbs - 1) := by
      rcases Nat.mod_two_eq_zero_or_one k with h0 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one (m.natAbs - 1) with m0 | m1
      · omega
      · rw [(Nat.even_iff.mpr h0).neg_one_pow, (Nat.odd_iff.mpr m1).neg_one_pow]; norm_num
      · rw [(Nat.odd_iff.mpr h1).neg_one_pow, (Nat.even_iff.mpr m0).neg_one_pow]; norm_num
      · omega
    by_contra h0
    exact hne (mul_right_cancel₀ h0 hc)

/-- Unconditional QSP polynomial completion (Haah / GSLW / Fejér–Riesz):
given `q ≥ 1` and a real polynomial `P` satisfying `IsValidPolyComponent q q P`
(`P.natDegree ≤ q`, parity `q mod 2`, strict `|P(x)| < 1` on `[-1, 1]`), there exist real
polynomials `P_im, Q ∈ ℝ[X]` such that:
- `P_im.natDegree ≤ q` with parity `q mod 2`,
- `Q.natDegree ≤ q - 1` with parity `(q - 1) mod 2`, and
- `P ^ 2 + P_im ^ 2 + (1 - X ^ 2) * Q ^ 2 = 1` in `ℝ[X]`. -/
theorem qsp_poly_completion {q : ℕ} (hq : 1 ≤ q) (P : Polynomial ℝ)
    (hP : IsValidPolyComponent q q P) :
    ∃ (P_im Q : Polynomial ℝ),
      P_im.natDegree ≤ q ∧
      (∀ k : ℕ, k % 2 ≠ q % 2 → P_im.coeff k = 0) ∧
      Q.natDegree ≤ q - 1 ∧
      (∀ k : ℕ, k % 2 ≠ (q - 1) % 2 → Q.coeff k = 0) ∧
      P ^ 2 + P_im ^ 2 + (1 - X ^ 2) * Q ^ 2 = 1 := by
  rw [isValidPolyComponent_iff] at hP
  obtain ⟨hP_deg, hP_par, hP_bnd⟩ := hP
  -- Step 1: `1 - P(x)²` is an even polynomial of degree `≤ 2q`, so `1 - P(x)² = R(x²)`.
  let G : Polynomial ℝ := 1 - P ^ 2
  have hG_deg : G.natDegree ≤ 2 * q := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_pow_le).trans (by omega)
  have hG_even : ∀ k : ℕ, k % 2 = 1 → G.coeff k = 0 := by
    intro k hk
    have hk0 : k ≠ 0 := by omega
    simp only [G, Polynomial.coeff_sub, Polynomial.coeff_one, ite_eq_right hk0, zero_sub,
      neg_eq_zero, sq, Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 % 2 = q % 2
    · have h2 : ab.2 % 2 ≠ q % 2 := by omega
      rw [hP_par ab.2 h2, mul_zero]
    · rw [hP_par ab.1 h1, zero_mul]
  let R : Polynomial ℝ := ∑ j ∈ Finset.range (q + 1), C (G.coeff (2 * j)) * X ^ j
  have hR_eval (x : ℝ) : R.eval (x ^ 2) = 1 - (P.eval x) ^ 2 := by
    rw [show 1 - (P.eval x) ^ 2 = G.eval x by simp [G]]
    rw [Polynomial.eval_eq_sum_range' (n := 2 * q + 1) (Nat.lt_succ_of_le hG_deg)]
    simp only [R, eval_finset_sum', Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, ← pow_mul]
    have hsplit :
        (∑ i ∈ Finset.range (2 * q + 1), G.coeff i * x ^ i) =
          (∑ j ∈ Finset.range (q + 1), G.coeff (2 * j) * x ^ (2 * j)) +
          (∑ j ∈ Finset.range q, G.coeff (2 * j + 1) * x ^ (2 * j + 1)) := by
      clear R hG_even hG_deg hP_bnd hP_par hP_deg hq
      induction q with
      | zero => simp
      | succ m ih =>
        have hL : ∑ j ∈ Finset.range (m + 1 + 1), G.coeff (2 * j) * x ^ (2 * j) =
            (∑ j ∈ Finset.range (m + 1), G.coeff (2 * j) * x ^ (2 * j)) +
              G.coeff (2 * (m + 1)) * x ^ (2 * (m + 1)) := Finset.sum_range_succ _ (m + 1)
        have hR : ∑ j ∈ Finset.range (m + 1), G.coeff (2 * j + 1) * x ^ (2 * j + 1) =
            (∑ j ∈ Finset.range m, G.coeff (2 * j + 1) * x ^ (2 * j + 1)) +
              G.coeff (2 * m + 1) * x ^ (2 * m + 1) := Finset.sum_range_succ _ m
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ, ih, hL, hR]
        have h1 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [h1]; ring
    rw [hsplit]
    have hodd0 : (∑ j ∈ Finset.range q, G.coeff (2 * j + 1) * x ^ (2 * j + 1)) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hG_even (2 * j + 1) (by omega), zero_mul]
    rw [hodd0, add_zero]
  -- Step 2: Palindromic `f(w) = ∑_{j=0}^q (R_j / 4^j) (w + 1)^{2j} w^{q - j}` of half-degree `q`.
  let f : Polynomial ℝ :=
    ∑ j ∈ Finset.range (q + 1), C (G.coeff (2 * j) / (4 : ℝ) ^ j) * (X + 1) ^ (2 * j) * X ^ (q - j)
  have hf_deg : f.natDegree ≤ 2 * q := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have h1 : (C (G.coeff (2 * j) / (4 : ℝ) ^ j) * (X + 1) ^ (2 * j)).natDegree ≤ 2 * j :=
      (Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_pow_le).trans (by
          have : (X + 1 : Polynomial ℝ).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (by simp)
          nlinarith))
    exact (Polynomial.natDegree_mul_le).trans (by
      rw [Polynomial.natDegree_X_pow]; omega)
  have hf_pal : revPoly (2 * q) f = f := by
    refine poly_eq_of_eval_eq_nonzero fun x hx ↦ ?_
    rw [eval_revPoly_real (2 * q) f hf_deg hx]
    simp only [f, eval_finset_sum', Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow : x ^ (2 * q) * ((x⁻¹ + 1) ^ (2 * j) * (x⁻¹) ^ (q - j)) =
        (x + 1) ^ (2 * j) * x ^ (q - j) := by
      have hx1 : x⁻¹ + 1 = (1 + x) * x⁻¹ := by field_simp
      rw [hx1, mul_pow, inv_pow, inv_pow]
      have hexp : x ^ (2 * q) = x ^ (2 * j) * x ^ (q - j) * x ^ (q - j) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hexp, add_comm 1 x]
      field_simp [pow_ne_zero _ hx]
    linear_combination (G.coeff (2 * j) / (4 : ℝ) ^ j) * hpow
  have hf_unit (φ : ℝ) :
      (f.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
        (((1 - (P.eval (Real.cos (φ / 2))) ^ 2) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((q : ℝ) : ℂ) * (φ : ℂ)) := by
    have hR := hR_eval (Real.cos (φ / 2))
    rw [← hR]
    simp only [R, f, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_one, eval_finset_sum',
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, algebraMap_real_complex, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcos : ((Real.cos (φ / 2) : ℝ) : ℂ) ^ 2 * Complex.exp (Complex.I * (φ : ℂ)) =
        (Complex.exp (Complex.I * (φ : ℂ)) + 1) ^ 2 / 4 := by
      rw [Complex.ofReal_cos, Complex.cos]
      set e : ℂ := Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I)
      set em : ℂ := Complex.exp (-((φ / 2 : ℝ) : ℂ) * Complex.I)
      have h1 : e * e = Complex.exp (Complex.I * (φ : ℂ)) := by
        dsimp only [e]; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h2 : em * e = 1 := by
        dsimp only [e, em]; rw [← Complex.exp_add]; convert Complex.exp_zero; ring
      have hsq : (e + em) ^ 2 * Complex.exp (Complex.I * (φ : ℂ)) =
          (Complex.exp (Complex.I * (φ : ℂ)) + 1) ^ 2 := by
        rw [← h1]
        linear_combination (2 * e ^ 2 + em * e + 1) * h2
      rw [div_pow, div_mul_eq_mul_div, hsq]; norm_num
    have hpow_eq :
        ((Complex.exp (Complex.I * (φ : ℂ)) + 1) ^ (2 * j) / (4 : ℂ) ^ j) *
            Complex.exp (Complex.I * (φ : ℂ)) ^ (q - j) =
          (((Real.cos (φ / 2) : ℝ) : ℂ) ^ 2) ^ j *
            Complex.exp (Complex.I * ((q : ℝ) : ℂ) * (φ : ℂ)) := by
      have h1 : (Complex.exp (Complex.I * (φ : ℂ)) + 1) ^ (2 * j) / (4 : ℂ) ^ j =
          ((Complex.exp (Complex.I * (φ : ℂ)) + 1) ^ 2 / 4) ^ j := by
        rw [div_pow, ← pow_mul]
      rw [h1, ← hcos, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hle, ← Complex.exp_nat_mul]
      congr 2; push_cast; ring
    have h4 : (((G.coeff (2 * j) / (4 : ℝ) ^ j : ℝ) : ℂ)) =
        (G.coeff (2 * j) : ℂ) / (4 : ℂ) ^ j := by push_cast; rfl
    rw [h4]
    calc (G.coeff (2 * j) : ℂ) / (4 : ℂ) ^ j * (Complex.exp (Complex.I * (φ : ℂ)) + 1) ^ (2 * j) *
            Complex.exp (Complex.I * (φ : ℂ)) ^ (q - j)
        = (G.coeff (2 * j) : ℂ) * (((Complex.exp (Complex.I * (φ : ℂ)) + 1) ^ (2 * j) /
            (4 : ℂ) ^ j) * Complex.exp (Complex.I * (φ : ℂ)) ^ (q - j)) := by ring
      _ = _ := by rw [hpow_eq]; ring
  have hf_pos : ∀ φ : ℝ, ∃ v : ℝ, 0 < v ∧
      (f.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * (φ : ℂ))) =
        (v : ℂ) * Complex.exp (Complex.I * ((q : ℝ) : ℂ) * (φ : ℂ)) := by
    intro φ
    refine ⟨1 - (P.eval (Real.cos (φ / 2))) ^ 2, ?_, hf_unit φ⟩
    have hlt : |P.eval (Real.cos (φ / 2))| < 1 :=
      hP_bnd _ ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    nlinarith [abs_lt.mp hlt]
  -- Step 3: Fejér–Riesz gives `B ∈ ℝ[X]` (`deg ≤ q`) with `‖B(e^{2iθ})‖² = 1 - P(cos θ)²`.
  obtain ⟨B, hB_deg, hB_eq⟩ := fejerRiesz_palindromic_real q f hf_deg hf_pal hf_pos
  have hB_norm (θ : ℝ) :
      ‖(B.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))‖ ^ 2 =
        1 - (P.eval (Real.cos θ)) ^ 2 := by
    have h1 := hB_eq (2 * θ)
    rw [hf_unit (2 * θ), mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h1
    have h2 := mul_right_cancel₀ (Complex.exp_ne_zero _) h1
    exact (Complex.ofReal_injective h2).symm
  -- Step 4: Expand `e^{-i q θ} B(e^{2iθ}) = P_im(cos θ) + i sin(θ) Q(cos θ)` via Chebyshev `T, U`.
  let P_im : Polynomial ℝ :=
    ∑ j ∈ Finset.range (q + 1), C (B.coeff j) * Polynomial.Chebyshev.T ℝ (2 * (j : ℤ) - q)
  let Q : Polynomial ℝ :=
    ∑ j ∈ Finset.range (q + 1), C (B.coeff j) * Polynomial.Chebyshev.U ℝ (2 * (j : ℤ) - q - 1)
  have hPim_deg : P_im.natDegree ≤ q := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_T]
    omega
  have hPim_par : ∀ k : ℕ, k % 2 ≠ q % 2 → P_im.coeff k = 0 := by
    intro k hk
    simp only [P_im, finset_sum_coeff', Polynomial.coeff_C_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmod : (2 * (j : ℤ) - q).natAbs % 2 = q % 2 := by omega
    rw [chebyshev_T_coeff_parity _ k (by omega), mul_zero]
  have hQ_deg : Q.natDegree ≤ q - 1 := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
    have hle : j ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.Chebyshev.natDegree_U, sub_add_cancel]
    omega
  have hQ_par : ∀ k : ℕ, k % 2 ≠ (q - 1) % 2 → Q.coeff k = 0 := by
    intro k hk
    simp only [Q, finset_sum_coeff', Polynomial.coeff_C_mul]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases h0 : (2 * (j : ℤ) - q) = 0
    · rw [h0, zero_sub, Polynomial.Chebyshev.U_neg_one, Polynomial.coeff_zero, mul_zero]
    · have hpos : 1 ≤ (2 * (j : ℤ) - q).natAbs := Int.natAbs_pos.mpr h0
      have hmod : ((2 * (j : ℤ) - q).natAbs - 1) % 2 = (q - 1) % 2 := by omega
      rw [chebyshev_U_coeff_parity _ k (by omega), mul_zero]
  have htrig (θ : ℝ) :
      (P.eval (Real.cos θ)) ^ 2 + (P_im.eval (Real.cos θ)) ^ 2 +
        (1 - (Real.cos θ) ^ 2) * (Q.eval (Real.cos θ)) ^ 2 = 1 := by
    set w : ℂ := Complex.exp (Complex.I * ((-(q : ℝ) * θ : ℝ) : ℂ)) *
      (B.map (algebraMap ℝ ℂ)).eval (Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)))
    have hw_norm : ‖w‖ ^ 2 = 1 - (P.eval (Real.cos θ)) ^ 2 := by
      dsimp only [w]
      rw [norm_mul, mul_pow, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_pow, one_mul,
        hB_norm θ]
    have hw_sum : w = ∑ j ∈ Finset.range (q + 1),
        (B.coeff j : ℂ) * Complex.exp (Complex.I * (((2 * (j : ℤ) - q : ℤ) * θ : ℝ) : ℂ)) := by
      dsimp only [w]
      rw [Polynomial.eval_eq_sum_range' (n := q + 1)
          (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans hB_deg)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_map, algebraMap_real_complex, ← Complex.exp_nat_mul]
      calc Complex.exp (Complex.I * ((-(q : ℝ) * θ : ℝ) : ℂ)) *
              ((B.coeff j : ℂ) * Complex.exp ((j : ℂ) * (Complex.I * ((2 * θ : ℝ) : ℂ))))
          = (B.coeff j : ℂ) *
              (Complex.exp (Complex.I * ((-(q : ℝ) * θ : ℝ) : ℂ)) *
                Complex.exp ((j : ℂ) * (Complex.I * ((2 * θ : ℝ) : ℂ)))) := by ring
        _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
    have hw_re : w.re = P_im.eval (Real.cos θ) := by
      rw [hw_sum, Complex.re_sum]
      simp only [P_im, eval_finset_sum', Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.Chebyshev.T_real_cos]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have hw_im : w.im = Q.eval (Real.cos θ) * Real.sin θ := by
      rw [hw_sum, Complex.im_sum]
      simp only [Q, eval_finset_sum', Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_im, mul_assoc,
        Polynomial.Chebyshev.U_real_cos]
      congr 2; push_cast; ring
    have hw_pyth : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hw_re, hw_im, hw_norm] at hw_pyth
    have hsin2 : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsin2]
    nlinarith [hw_pyth]
  -- Step 5: Promote identity on `[-1, 1]` to a polynomial identity in `ℝ[X]`!
  have hid : P ^ 2 + P_im ^ 2 + (1 - X ^ 2) * Q ^ 2 = 1 := by
    by_contra hne
    set D : Polynomial ℝ := P ^ 2 + P_im ^ 2 + (1 - X ^ 2) * Q ^ 2 - 1
    have hD_ne : D ≠ 0 := sub_ne_zero.mpr hne
    let S : Finset ℝ :=
      (Finset.range (D.natDegree + 1)).image (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ))
    have hinj : Function.Injective (fun n : ℕ ↦ (1 : ℝ) / (n + 2 : ℝ)) := by
      intro a b hab
      have ha : (a + 2 : ℝ) ≠ 0 := by positivity
      have hb : (b + 2 : ℝ) ≠ 0 := by positivity
      have h1 : (b + 2 : ℝ) = (a + 2 : ℝ) := by
        simpa [div_eq_div_iff ha hb] using hab.symm
      exact_mod_cast (by linarith : (a : ℝ) = (b : ℝ))
    have hsub_roots : S ⊆ D.roots.toFinset := by
      intro x hx
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hD_ne, Polynomial.IsRoot]
      rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
      have hpos : (0 : ℝ) ≤ (1 : ℝ) / (n + 2 : ℝ) := by positivity
      have hlo : -1 ≤ (1 : ℝ) / (n + 2 : ℝ) := by linarith
      have hhi : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hcos : Real.cos (Real.arccos ((1 : ℝ) / (n + 2 : ℝ))) = (1 : ℝ) / (n + 2 : ℝ) :=
        Real.cos_arccos hlo hhi
      have h1 := htrig (Real.arccos ((1 : ℝ) / (n + 2 : ℝ)))
      rw [hcos] at h1
      simp only [D, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_X]
      linarith
    have hcard1 : S.card = D.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
    have hcard2 : D.roots.toFinset.card ≤ D.natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    have hle := Finset.card_le_card hsub_roots
    omega
  exact ⟨P_im, Q, hPim_deg, hPim_par, hQ_deg, hQ_par, hid⟩

end Papers.arxiv_2411_01131
