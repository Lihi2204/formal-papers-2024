module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marko Slapar, "Polynomial convexity with
   degree bounds", arXiv:2403.14529, https://arxiv.org/abs/2403.14529. Original paper copyright
   (c) 2024 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# Torus Knots in $\mathbb{C}^2$: Degree Lower Bounds and Quadratic Level-Set Avoidance

Auxiliary geometry and trigonometric-polynomial analysis for the $(p, -q)$-torus knots in
$\mathbb{C}^2$ (`torusKnot p q`), establishing the Fourier mean-value degree lower bound
`p + q ≤ P.totalDegree`, the Bézout characterization of $\{z_0^q z_1^p = 1\} \cap
\overline{\mathbb{D}}^2$, and the explicit quadratic non-negativity obstructions on
$K_p = K_{p, -1}$ for $p = 2, 3, 4$.

## Main declarations

* `Papers.arxiv_2403_14529.TorusKnot.torusKnot`: the $(p, -q)$-torus knot
  $\{(e^{ip\theta}, e^{-iq\theta}) : 0 \le \theta \le 2\pi\} \subset \mathbb{C}^2$.
* `Papers.arxiv_2403_14529.TorusKnot.isCompact_torusKnot`,
  `Papers.arxiv_2403_14529.TorusKnot.zero_notMem_torusKnot`,
  `Papers.arxiv_2403_14529.TorusKnot.mem_torusKnot_of_pow_mul_pow_eq_one`: compactness, origin
  exclusion, and Bézout characterization on the closed bidisc.
* `Papers.arxiv_2403_14529.TorusKnot.add_le_totalDegree_of_eval_zero_eq_one`: every polynomial
  $P$ with $P(0,0) = 1$ and $\|P\|_{K_{p,-q}} < 1$ has total degree $\ge p + q$.
* `Papers.arxiv_2403_14529.TorusKnot.torusKnot_two_avoid`,
  `Papers.arxiv_2403_14529.TorusKnot.torusKnot_three_avoid`,
  `Papers.arxiv_2403_14529.TorusKnot.torusKnot_four_avoid`: avoidance of $[0, \infty)$ for the
  explicit quadratic polynomials on $K_2, K_3, K_4$.

## Source correspondence

In `main.tex` (Section 2):
* Proposition 6 (torus knots $K_{p,-q}$):
  `Papers.arxiv_2403_14529.TorusKnot.add_le_totalDegree_of_eval_zero_eq_one`,
  `Papers.arxiv_2403_14529.TorusKnot.mem_torusKnot_of_pow_mul_pow_eq_one`.
* Example (quadratic avoidance on $K_2, K_3, K_4$):
  `Papers.arxiv_2403_14529.TorusKnot.torusKnot_two_avoid`,
  `Papers.arxiv_2403_14529.TorusKnot.torusKnot_three_avoid`,
  `Papers.arxiv_2403_14529.TorusKnot.torusKnot_four_avoid`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_14529.TorusKnot

open Complex MeasureTheory MvPolynomial Set
open scoped Real

/-- The $(p, -q)$-torus knot
$\{(e^{ip\theta}, e^{-iq\theta}) : 0 \le \theta \le 2\pi\} \subset \mathbb{C}^2$. -/
@[expose] def torusKnot (p q : ℕ) : Set (Fin 2 → ℂ) :=
  {z | ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π),
    z 0 = Complex.exp ((p : ℂ) * θ * I) ∧ z 1 = Complex.exp (-(q : ℂ) * θ * I)}

theorem torusKnot_def (p q : ℕ) :
    torusKnot p q = {z | ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      z 0 = Complex.exp ((p : ℂ) * θ * I) ∧ z 1 = Complex.exp (-(q : ℂ) * θ * I)} :=
  rfl

@[simp, grind =]
theorem mem_torusKnot_iff {p q : ℕ} {z : Fin 2 → ℂ} :
    z ∈ torusKnot p q ↔ ∃ θ ∈ Set.Icc (0 : ℝ) (2 * π),
      z 0 = Complex.exp ((p : ℂ) * θ * I) ∧ z 1 = Complex.exp (-(q : ℂ) * θ * I) :=
  Iff.rfl

/-- Parametrization map $[0, 2\pi] \to \mathbb{C}^2$ of the $(p, -q)$-torus knot. -/
@[expose] noncomputable def torusKnotParam (p q : ℕ) (θ : ℝ) : Fin 2 → ℂ :=
  ![Complex.exp ((p : ℂ) * θ * I), Complex.exp (-(q : ℂ) * θ * I)]

@[simp, grind =]
theorem torusKnotParam_zero (p q : ℕ) (θ : ℝ) :
    torusKnotParam p q θ 0 = Complex.exp ((p : ℂ) * θ * I) :=
  rfl

@[simp, grind =]
theorem torusKnotParam_one (p q : ℕ) (θ : ℝ) :
    torusKnotParam p q θ 1 = Complex.exp (-(q : ℂ) * θ * I) :=
  rfl

theorem torusKnot_eq_image (p q : ℕ) :
    torusKnot p q = torusKnotParam p q '' Set.Icc (0 : ℝ) (2 * π) := by
  ext z
  simp only [mem_torusKnot_iff, Set.mem_image]
  constructor
  · rintro ⟨θ, hθ, h0, h1⟩
    refine ⟨θ, hθ, funext fun i ↦ ?_⟩
    fin_cases i <;> simp [h0, h1]
  · rintro ⟨θ, hθ, rfl⟩
    exact ⟨θ, hθ, rfl, rfl⟩

theorem continuous_torusKnotParam (p q : ℕ) : Continuous (torusKnotParam p q) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · change Continuous fun θ : ℝ ↦ Complex.exp ((p : ℂ) * (θ : ℂ) * I)
    fun_prop
  · change Continuous fun θ : ℝ ↦ Complex.exp (-(q : ℂ) * (θ : ℂ) * I)
    fun_prop

theorem isCompact_torusKnot (p q : ℕ) : IsCompact (torusKnot p q) := by
  rw [torusKnot_eq_image]
  exact isCompact_Icc.image (continuous_torusKnotParam p q)

theorem nonempty_torusKnot (p q : ℕ) : (torusKnot p q).Nonempty :=
  ⟨torusKnotParam p q 0, 0, Set.left_mem_Icc.mpr (by positivity), rfl, rfl⟩

theorem norm_coord_eq_one_of_mem_torusKnot {p q : ℕ} {z : Fin 2 → ℂ} (hz : z ∈ torusKnot p q)
    (i : Fin 2) : ‖z i‖ = 1 := by
  obtain ⟨θ, -, h0, h1⟩ := hz
  fin_cases i <;> dsimp
  · rw [h0, show (p : ℂ) * θ * I = (((p : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  · rw [h1, show -(q : ℂ) * θ * I = ((-(q : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

theorem norm_eq_one_of_mem_torusKnot {p q : ℕ} {z : Fin 2 → ℂ} (hz : z ∈ torusKnot p q) :
    ‖z‖ = 1 := by
  rw [Pi.norm_def]
  have h1 : ∀ i : Fin 2, ‖z i‖₊ = 1 := fun i ↦ by
    ext; exact norm_coord_eq_one_of_mem_torusKnot hz i
  simp [h1, Finset.sup_const]

theorem zero_notMem_torusKnot (p q : ℕ) : (0 : Fin 2 → ℂ) ∉ torusKnot p q := fun h ↦ by
  have := norm_eq_one_of_mem_torusKnot h
  norm_num at this

theorem mem_torusKnot_of_pow_mul_pow_eq_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    (heq : a ^ q * b ^ p = 1) : ![a, b] ∈ torusKnot p q := by
  have hnorm_prod : ‖a‖ ^ q * ‖b‖ ^ p = 1 := by
    simpa [norm_mul, norm_pow] using congrArg norm heq
  have ha1 : ‖a‖ = 1 := by
    by_contra hne
    have hlt : ‖a‖ < 1 := lt_of_le_of_ne ha hne
    have hq_lt : ‖a‖ ^ q < 1 := pow_lt_one₀ (norm_nonneg a) hlt (by omega)
    have hp_le : ‖b‖ ^ p ≤ 1 := pow_le_one₀ (norm_nonneg b) hb
    have hmul : ‖a‖ ^ q * ‖b‖ ^ p < 1 * 1 :=
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos hq_lt hp_le (pow_nonneg (norm_nonneg a) q) zero_lt_one
    linarith
  have hb1 : ‖b‖ = 1 := by
    by_contra hne
    have hlt : ‖b‖ < 1 := lt_of_le_of_ne hb hne
    have hp_lt : ‖b‖ ^ p < 1 := pow_lt_one₀ (norm_nonneg b) hlt (by omega)
    rw [ha1, one_pow, one_mul] at hnorm_prod
    linarith
  obtain ⟨α, rfl⟩ := (Complex.norm_eq_one_iff a).mp ha1
  obtain ⟨β, rfl⟩ := (Complex.norm_eq_one_iff b).mp hb1
  have hexp : Complex.exp (((q : ℝ) * α + (p : ℝ) * β : ℝ) * I) = 1 := by
    push_cast
    rw [add_mul, Complex.exp_add,
      show (q : ℂ) * (α : ℂ) * I = (q : ℂ) * ((α : ℂ) * I) by ring, Complex.exp_nat_mul,
      show (p : ℂ) * (β : ℂ) * I = (p : ℂ) * ((β : ℂ) * I) by ring, Complex.exp_nat_mul, heq]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  have hk_real : (q : ℝ) * α + (p : ℝ) * β = (k : ℝ) * (2 * π) := by
    have hre := congrArg (fun z : ℂ ↦ (z / I).re) hk
    simp only [mul_div_cancel_right₀ _ Complex.I_ne_zero, Complex.ofReal_re] at hre
    rw [show (k : ℂ) * (2 * ↑π * I) / I = ((k : ℝ) * (2 * π) : ℝ) by
      push_cast; field_simp [Complex.I_ne_zero]] at hre
    simpa using hre
  let u : ℤ := Nat.gcdA p q
  let v : ℤ := Nat.gcdB p q
  have hbez : (p : ℤ) * u + (q : ℤ) * v = 1 := by
    have := Nat.gcd_eq_gcd_ab p q
    rw [hcop.gcd_eq_one] at this
    exact this.symm
  let θ₀ : ℝ := (u : ℝ) * α - (v : ℝ) * β
  let m : ℤ := ⌊θ₀ / (2 * π)⌋
  let θ : ℝ := θ₀ - (m : ℝ) * (2 * π)
  have h2pi : 0 < 2 * π := by positivity
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) (2 * π) := by
    have hm1 : (m : ℝ) ≤ θ₀ / (2 * π) := Int.floor_le _
    have hm2 : θ₀ / (2 * π) < (m : ℝ) + 1 := Int.lt_floor_add_one _
    refine ⟨?_, ?_⟩
    · have := (le_div_iff₀ h2pi).mp hm1
      linarith
    · have := (div_lt_iff₀ h2pi).mp hm2
      linarith
  refine ⟨θ, hθ_mem, ?_, ?_⟩
  · have hpθ : (p : ℂ) * θ * I =
        (α : ℂ) * I + ((-(p : ℤ) * m - v * k : ℤ) : ℂ) * (2 * π * I) := by
      have hp_real : (p : ℝ) * θ = α - ((p : ℤ) * m + v * k : ℤ) * (2 * π) := by
        have hbezR : (p : ℝ) * (u : ℝ) + (q : ℝ) * (v : ℝ) = 1 := by exact_mod_cast hbez
        calc (p : ℝ) * θ
            = (p : ℝ) * (u : ℝ) * α - (p : ℝ) * (v : ℝ) * β - (p : ℝ) * (m : ℝ) * (2 * π) := by
              dsimp [θ, θ₀]; ring
          _ = (1 - (q : ℝ) * (v : ℝ)) * α - (v : ℝ) * ((k : ℝ) * (2 * π) - (q : ℝ) * α) -
                (p : ℝ) * (m : ℝ) * (2 * π) := by
              rw [show (p : ℝ) * (u : ℝ) = 1 - (q : ℝ) * (v : ℝ) by linarith,
                show (p : ℝ) * (v : ℝ) * β = (v : ℝ) * ((p : ℝ) * β) by ring,
                show (p : ℝ) * β = (k : ℝ) * (2 * π) - (q : ℝ) * α by linarith]
          _ = α - ((p : ℤ) * m + v * k : ℤ) * (2 * π) := by push_cast; ring
      have := congrArg (fun x : ℝ ↦ (x : ℂ) * I) hp_real
      push_cast at this ⊢
      linear_combination this
    rw [hpθ, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rfl
  · have hqθ : -(q : ℂ) * θ * I =
        (β : ℂ) * I + (((q : ℤ) * m - u * k : ℤ) : ℂ) * (2 * π * I) := by
      have hq_real : -(q : ℝ) * θ = β + ((q : ℤ) * m - u * k : ℤ) * (2 * π) := by
        have hbezR : (p : ℝ) * (u : ℝ) + (q : ℝ) * (v : ℝ) = 1 := by exact_mod_cast hbez
        calc -(q : ℝ) * θ
            = -(q : ℝ) * (u : ℝ) * α + (q : ℝ) * (v : ℝ) * β + (q : ℝ) * (m : ℝ) * (2 * π) := by
              dsimp [θ, θ₀]; ring
          _ = -(u : ℝ) * ((k : ℝ) * (2 * π) - (p : ℝ) * β) +
                (1 - (p : ℝ) * (u : ℝ)) * β + (q : ℝ) * (m : ℝ) * (2 * π) := by
              rw [show (q : ℝ) * (v : ℝ) = 1 - (p : ℝ) * (u : ℝ) by linarith,
                show -(q : ℝ) * (u : ℝ) * α = -(u : ℝ) * ((q : ℝ) * α) by ring,
                show (q : ℝ) * α = (k : ℝ) * (2 * π) - (p : ℝ) * β by linarith]
          _ = β + ((q : ℤ) * m - u * k : ℤ) * (2 * π) := by push_cast; ring
      have := congrArg (fun x : ℝ ↦ (x : ℂ) * I) hq_real
      push_cast at this ⊢
      linear_combination this
    rw [hqθ, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rfl

private lemma integral_exp_int_mul_I (m : ℤ) :
    ∫ θ in (0 : ℝ)..2 * π, Complex.exp ((m : ℂ) * θ * I) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hmI : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    let F : ℝ → ℂ := fun θ ↦ Complex.exp ((m : ℂ) * θ * I) / ((m : ℂ) * I)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
        HasDerivAt F (Complex.exp ((m : ℂ) * θ * I)) θ := fun θ _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ (m : ℂ) * x * I) ((m : ℂ) * 1 * I) θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp.const_mul (m : ℂ)).mul_const I
      have h2 : HasDerivAt (fun x : ℝ ↦ Complex.exp ((m : ℂ) * x * I))
          (Complex.exp ((m : ℂ) * θ * I) * ((m : ℂ) * 1 * I)) θ :=
        (Complex.hasDerivAt_exp _).comp θ h1
      simpa [F, mul_div_cancel_right₀ _ hmI] using h2.div_const ((m : ℂ) * I)
    have hcont : Continuous fun θ : ℝ ↦ Complex.exp ((m : ℂ) * θ * I) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 (2 * π))]
    have h2pi : Complex.exp ((m : ℂ) * (2 * π : ℝ) * I) = 1 := by
      rw [show (m : ℂ) * (2 * π : ℝ) * I = (m : ℂ) * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    dsimp [F]
    rw [h2pi]
    simp only [mul_zero, zero_mul, Complex.exp_zero, sub_self]

theorem add_le_totalDegree_of_eval_zero_eq_one {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcop : Nat.Coprime p q) {P : MvPolynomial (Fin 2) ℂ} (hP0 : eval 0 P = 1)
    (hPK : ∀ z ∈ torusKnot p q, ‖eval z P‖ < 1) :
    p + q ≤ P.totalDegree := by
  by_contra! hlt
  have hcoeff0 : P.coeff 0 = 1 := by
    simpa [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] using hP0
  let g : ℝ → ℂ := fun θ ↦ eval (torusKnotParam p q θ) P
  have hg_eq : ∀ θ : ℝ, g θ =
      ∑ m ∈ P.support, P.coeff m *
        Complex.exp (((p : ℤ) * m 0 - (q : ℤ) * m 1 : ℤ) * θ * I) := fun θ ↦ by
    dsimp [g]
    rw [MvPolynomial.eval_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [Fin.prod_univ_two, torusKnotParam_zero, torusKnotParam_one,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hint_eq : ∫ θ in (0 : ℝ)..2 * π, g θ = 2 * π := by
    simp_rw [hg_eq]
    rw [intervalIntegral.integral_finsetSum]
    · have hterm : ∀ m ∈ P.support,
          ∫ θ in (0 : ℝ)..2 * π, P.coeff m *
            Complex.exp (((p : ℤ) * m 0 - (q : ℤ) * m 1 : ℤ) * θ * I) =
          if m = 0 then (2 * π : ℂ) else 0 := fun m hm ↦ by
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
        by_cases hm0 : m = 0
        · subst hm0; simp [hcoeff0]
        · have hne : (p : ℤ) * m 0 - (q : ℤ) * m 1 ≠ 0 := by
            intro heq
            have hdeg : m 0 + m 1 < p + q := by
              have hsum : m 0 + m 1 = m.sum (fun _ e ↦ e) := by
                rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two]
              exact hsum ▸ (MvPolynomial.le_totalDegree hm).trans_lt hlt
            have hdvd1 : q ∣ m 0 := hcop.symm.dvd_of_dvd_mul_left ⟨m 1, by
              have : (q : ℤ) * m 1 = (p : ℤ) * m 0 := by linarith
              exact_mod_cast this.symm⟩
            have hdvd2 : p ∣ m 1 := hcop.dvd_of_dvd_mul_left ⟨m 0, by
              have : (p : ℤ) * m 0 = (q : ℤ) * m 1 := by linarith
              exact_mod_cast this.symm⟩
            rcases Nat.eq_zero_or_pos (m 0) with h0 | h0
            · have hm1 : m 1 = 0 := by
                have : (q : ℤ) * m 1 = 0 := by simpa [h0] using heq.symm
                exact_mod_cast (mul_eq_zero.mp this).resolve_left (by positivity)
              exact hm0 (Finsupp.ext fun i ↦ by fin_cases i <;> assumption)
            · have hm1_pos : 0 < m 1 := by
                have : 0 < (p : ℤ) * m 0 := by positivity
                have : 0 < (q : ℤ) * m 1 := by linarith
                exact_mod_cast pos_of_mul_pos_right this (by positivity)
              have hle0 : q ≤ m 0 := Nat.le_of_dvd h0 hdvd1
              have hle1 : p ≤ m 1 := Nat.le_of_dvd hm1_pos hdvd2
              omega
          simp [hm0, hne]
      rw [Finset.sum_congr rfl hterm]
      have h0mem : (0 : Fin 2 →₀ ℕ) ∈ P.support :=
        MvPolynomial.mem_support_iff.mpr (by rw [hcoeff0]; exact one_ne_zero)
      simp [Finset.sum_ite_eq', h0mem]
    · intro m _
      exact (Continuous.mul continuous_const (by fun_prop)).intervalIntegrable 0 (2 * π)
  have hcont_g : Continuous g :=
    (MvPolynomial.continuous_eval P).comp (continuous_torusKnotParam p q)
  have hpi_pos : 0 < 2 * π := by positivity
  have hnorm_lt : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * π), ‖g θ‖ < 1 := fun θ hθ ↦
    hPK (torusKnotParam p q θ) ⟨θ, hθ, rfl, rfl⟩
  have hbound : ‖∫ θ in (0 : ℝ)..2 * π, g θ‖ < 2 * π := by
    have hint_lt : ∫ θ in (0 : ℝ)..2 * π, ‖g θ‖ < ∫ _θ in (0 : ℝ)..2 * π, (1 : ℝ) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hpi_pos
        hcont_g.norm.continuousOn continuousOn_const
        (fun θ hθ ↦ (hnorm_lt θ (Ioc_subset_Icc_self hθ)).le)
        ⟨0, Set.left_mem_Icc.mpr hpi_pos.le, hnorm_lt 0 (Set.left_mem_Icc.mpr hpi_pos.le)⟩
    have hnorm_le : ‖∫ θ in (0 : ℝ)..2 * π, g θ‖ ≤ ∫ θ in (0 : ℝ)..2 * π, ‖g θ‖ :=
      intervalIntegral.norm_integral_le_integral_norm hpi_pos.le
    have h1_int : ∫ _θ in (0 : ℝ)..2 * π, (1 : ℝ) = 2 * π := by simp
    linarith
  rw [hint_eq] at hbound
  have hnorm_2pi : ‖(2 * π : ℂ)‖ = 2 * π := by
    rw [show (2 * π : ℂ) = ((2 * π : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hpi_pos.le]
  linarith [hbound]

theorem torusKnot_two_avoid {z : Fin 2 → ℂ} (hz : z ∈ torusKnot 2 1) {r : ℝ} (hr : 0 ≤ r) :
    z 0 * z 1 - z 0 - z 1 ≠ (r : ℂ) := by
  obtain ⟨θ, -, h0, h1⟩ := hz
  simp only [Nat.cast_ofNat, Nat.cast_one] at h0 h1
  intro heq
  rw [h0, h1] at heq
  have h2th : (2 : ℂ) * θ * I = ((2 * θ : ℝ) : ℂ) * I := by push_cast; rfl
  have hm1th : -(1 : ℂ) * θ * I = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
  have him : 2 * Real.sin θ - Real.sin (2 * θ) = 0 := by
    have h := congrArg Complex.im heq
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_im] at h
    rw [h2th, hm1th, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have hsum : Real.cos (2 * θ) * Real.sin (-θ) + Real.sin (2 * θ) * Real.cos (-θ) =
        Real.sin θ := by
      rw [Real.sin_neg, Real.cos_neg, Real.cos_two_mul, Real.sin_two_mul]
      ring
    rw [hsum, Real.sin_neg] at h
    linarith
  have hre : Real.cos θ - Real.cos (2 * θ) - Real.cos θ = r := by
    have h := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re] at h
    rw [h2th, hm1th, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h
    have hprod : Real.cos (2 * θ) * Real.cos (-θ) - Real.sin (2 * θ) * Real.sin (-θ) =
        Real.cos θ := by
      rw [Real.sin_neg, Real.cos_neg, Real.cos_two_mul, Real.sin_two_mul]
      linear_combination 2 * Real.cos θ * (Real.sin_sq_add_cos_sq θ)
    rw [hprod, Real.cos_neg] at h
    linarith
  have hcos2 : Real.cos (2 * θ) = 1 := by
    rw [Real.sin_two_mul] at him
    have hfac : 2 * Real.sin θ * (1 - Real.cos θ) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h2s | hc
    · have hs0 : Real.sin θ = 0 := by linarith
      rw [Real.cos_two_mul, show Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 by
        linarith [Real.sin_sq_add_cos_sq θ], hs0]
      ring
    · have hc1 : Real.cos θ = 1 := by linarith
      rw [Real.cos_two_mul, hc1]; ring
  linarith

private lemma complex_mul_sub_I (a b x y : ℝ) :
    ((a : ℂ) + (b : ℂ) * I) * ((x : ℂ) - (y : ℂ) * I) =
      ((a * x + b * y : ℝ) : ℂ) + ((b * x - a * y : ℝ) : ℂ) * I := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_im]
    ring
  · simp only [Complex.mul_im, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.sub_im,
      Complex.mul_re]
    ring

private lemma exp_neg_I_eq (θ : ℝ) :
    Complex.exp (-(1 : ℂ) * θ * I) = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * I := by
  rw [show -(1 : ℂ) * θ * I = ((-θ : ℝ) : ℂ) * I by push_cast; ring]
  apply Complex.ext
  · rw [Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero]
    ring
  · rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im, mul_one, mul_zero]
    ring

theorem torusKnot_three_avoid {z : Fin 2 → ℂ} (hz : z ∈ torusKnot 3 1) {r : ℝ} (hr : 0 ≤ r) :
    -2 * z 0 * z 1 + z 0 - 2 * z 1 ≠ (r : ℂ) := by
  obtain ⟨θ, -, h0, h1⟩ := hz
  simp only [Nat.cast_ofNat, Nat.cast_one] at h0 h1
  intro heq
  rw [h0, h1] at heq
  set c := Real.cos θ
  set s := Real.sin θ
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hz0 : Complex.exp ((3 : ℂ) * θ * I) = (4 * c ^ 3 - 3 * c : ℝ) +
      (s * (4 * c ^ 2 - 1) : ℝ) * I := by
    rw [show (3 : ℂ) * θ * I = ((3 * θ : ℝ) : ℂ) * I by push_cast; rfl]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_three_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero]
      dsimp [c]; linarith
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_three_mul]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add]
      dsimp [c, s]
      linear_combination -4 * s * hcs
  have hz1 : Complex.exp (-(1 : ℂ) * θ * I) = (c : ℂ) - (s : ℂ) * I := exp_neg_I_eq θ
  rw [hz0, hz1, mul_assoc (-2 : ℂ), complex_mul_sub_I] at heq
  have him : s * (2 * c - 1) ^ 2 = 0 := by
    have h := congrArg Complex.im heq
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at h
    rw [show (-2 : ℂ).re = -2 by norm_num, show (-2 : ℂ).im = 0 by norm_num,
      show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num] at h
    nlinarith [hcs]
  have hre : -2 * (2 * c ^ 2 - 1) + (4 * c ^ 3 - 3 * c) - 2 * c = r := by
    have h := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at h
    rw [show (-2 : ℂ).re = -2 by norm_num, show (-2 : ℂ).im = 0 by norm_num,
      show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num] at h
    simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    have hid : (4 * c ^ 3 - 3 * c) * c + s * (4 * c ^ 2 - 1) * s = 2 * c ^ 2 - 1 := by
      calc (4 * c ^ 3 - 3 * c) * c + s * (4 * c ^ 2 - 1) * s
          = (4 * c ^ 3 - 3 * c) * c + s ^ 2 * (4 * c ^ 2 - 1) := by ring
        _ = (4 * c ^ 3 - 3 * c) * c + (1 - c ^ 2) * (4 * c ^ 2 - 1) := by rw [hs2]
        _ = 2 * c ^ 2 - 1 := by ring
    linarith
  rcases mul_eq_zero.mp him with hs0 | hc1
  · have hc_sq : c ^ 2 = 1 := by nlinarith
    have hc_cases : c = 1 ∨ c = -1 := sq_eq_one_iff.mp hc_sq
    rcases hc_cases with hc | hc <;> nlinarith
  · have h2c : 2 * c = 1 := by nlinarith
    nlinarith

theorem torusKnot_four_avoid {z : Fin 2 → ℂ} (hz : z ∈ torusKnot 4 1) {r : ℝ} (hr : 0 ≤ r) :
    3 * z 0 * z 1 - 3 * z 0 - 5 * z 1 ≠ (r : ℂ) := by
  obtain ⟨θ, -, h0, h1⟩ := hz
  simp only [Nat.cast_ofNat, Nat.cast_one] at h0 h1
  intro heq
  rw [h0, h1] at heq
  set c := Real.cos θ
  set s := Real.sin θ
  have hcs : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hz0 : Complex.exp ((4 : ℂ) * θ * I) =
      (8 * c ^ 4 - 8 * c ^ 2 + 1 : ℝ) + (s * (8 * c ^ 3 - 4 * c) : ℝ) * I := by
    rw [show (4 : ℂ) * θ * I = ((2 * (2 * θ) : ℝ) : ℂ) * I by push_cast; ring]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Real.cos_two_mul, Real.cos_two_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, mul_zero]
      dsimp [c]; linarith
    · rw [Complex.exp_ofReal_mul_I_im, Real.sin_two_mul, Real.sin_two_mul, Real.cos_two_mul]
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add]
      dsimp [c, s]; ring
  have hz1 : Complex.exp (-(1 : ℂ) * θ * I) = (c : ℂ) - (s : ℂ) * I := exp_neg_I_eq θ
  rw [hz0, hz1, mul_assoc (3 : ℂ), complex_mul_sub_I] at heq
  have him : s * (-24 * c ^ 3 + 12 * c ^ 2 + 12 * c + 2) = 0 := by
    have h := congrArg Complex.im heq
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      Complex.I_im, Complex.I_re, mul_one, mul_zero, zero_add, add_zero] at h
    rw [show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num,
      show (5 : ℂ).re = 5 by norm_num, show (5 : ℂ).im = 0 by norm_num] at h
    nlinarith [hcs]
  have hre : 3 * (4 * c ^ 3 - 3 * c) - 3 * (8 * c ^ 4 - 8 * c ^ 2 + 1) - 5 * c = r := by
    have h := congrArg Complex.re heq
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im] at h
    rw [show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num,
      show (5 : ℂ).re = 5 by norm_num, show (5 : ℂ).im = 0 by norm_num] at h
    simp only [mul_zero, zero_mul, sub_zero, add_zero] at h
    have hs2 : s ^ 2 = 1 - c ^ 2 := by linarith
    have hid : (8 * c ^ 4 - 8 * c ^ 2 + 1) * c + s * (8 * c ^ 3 - 4 * c) * s =
        4 * c ^ 3 - 3 * c := by
      calc (8 * c ^ 4 - 8 * c ^ 2 + 1) * c + s * (8 * c ^ 3 - 4 * c) * s
          = (8 * c ^ 4 - 8 * c ^ 2 + 1) * c + s ^ 2 * (8 * c ^ 3 - 4 * c) := by ring
        _ = (8 * c ^ 4 - 8 * c ^ 2 + 1) * c + (1 - c ^ 2) * (8 * c ^ 3 - 4 * c) := by rw [hs2]
        _ = 4 * c ^ 3 - 3 * c := by ring
    linarith
  rcases mul_eq_zero.mp him with hs0 | hcubic
  · have hc_sq : c ^ 2 = 1 := by nlinarith
    rcases sq_eq_one_iff.mp hc_sq with hc | hc <;> nlinarith
  · have hc_abs : -1 ≤ c ∧ c ≤ 1 := ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    have hneg : 12 * c ^ 3 - 6 * c ^ 2 - 6 * c - 1 < 0 := by
      by_cases hc0 : 0 ≤ c
      · nlinarith
      · set t := -c
        have ht0 : 0 < t := by linarith
        by_cases ht3 : t ≤ 1 / 3
        · have hid : 4 * (12 * t ^ 3 + 6 * t ^ 2 - 6 * t + 1) =
              (4 * t - 1) ^ 2 * (3 * t + 3) + (1 - 3 * t) := by ring
          have hpos : 0 < 4 * (12 * t ^ 3 + 6 * t ^ 2 - 6 * t + 1) := by
            rw [hid]
            rcases eq_or_lt_of_le ht3 with ht3_eq | ht3'
            · rw [ht3_eq]; norm_num
            · have : 0 ≤ (4 * t - 1) ^ 2 * (3 * t + 3) := mul_nonneg (sq_nonneg _) (by linarith)
              linarith
          linarith
        · set u := t - 1 / 3
          have hu : 0 < u := by dsimp [u]; linarith
          have hid : 12 * t ^ 3 + 6 * t ^ 2 - 6 * t + 1 =
              1 / 9 + 2 * u + 18 * u ^ 2 + 12 * u ^ 3 := by
            dsimp [u]; ring
          have hpos : 0 < 12 * t ^ 3 + 6 * t ^ 2 - 6 * t + 1 := by
            rw [hid]
            have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
            have hu3 : 0 ≤ u ^ 3 := pow_nonneg hu.le 3
            linarith
          linarith
    linarith

end Papers.arxiv_2403_14529.TorusKnot
