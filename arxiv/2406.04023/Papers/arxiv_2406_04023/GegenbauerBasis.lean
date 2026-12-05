module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "Orbits of the hyperoctahedral
   group as Euclidean designs", arXiv:2406.04023, https://arxiv.org/abs/2406.04023. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Gegenbauer
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Gegenbauer Basis $\Phi_s^n$ of Homogeneous Harmonic Polynomials

Formalizes the Gegenbauer polynomial basis $\Phi_s^n$ of $\mathrm{Harm}_s(\mathbb{R}^n)$
for $n \ge 2$ (`\label{AABB}`) in Section 2 of Béla Bajnok, *Orbits of the hyperoctahedral
group as Euclidean designs* (`arXiv:2406.04023v1`, lines 475–499):

* Rodrigues formula (`ultrasphericalPoly_eval_eq_rodrigues`), degree/root-count/parity properties
  (`ultrasphericalPoly_degree_roots_parity`) for $\alpha > -1/2$, and the $\alpha = -1/2$
  degeneracy counterexample (`ultrasphericalPoly_neg_half_counterexample`).
* Two-variable harmonic generators `harm2Pair`, `harm2Re`, and `harm2Im`.
* Homogeneous polynomial Gegenbauer factors `polyFactorG`, their radial evaluation identity
  `eval_polyFactorG_eq_norm_pow_mul_ultrasphericalPoly`, and harmonicity under the ultraspherical
  differential equation.
* Recursive basis index `GegenbauerIndex`, basis polynomials `gegenbauerPolyElem`, cardinality
  identities `card_gegenbauerIndex_eq_choose_sub`, `card_gegenbauerIndex_eq_two_mul_choose_add`,
  and `card_gegenbauerIndex_eq_finrank`, and Proposition `\ref{AABB}` (`gegenbauerBasis`,
  `prop_AABB`).

## Main declarations

* `Papers.«arxiv-2406.04023».ultrasphericalPoly_eval_eq_rodrigues`,
  `Papers.«arxiv-2406.04023».ultrasphericalPoly_degree_roots_parity`,
  `Papers.«arxiv-2406.04023».ultrasphericalPoly_neg_half_counterexample`
* `Papers.«arxiv-2406.04023».harm2Pair`, `Papers.«arxiv-2406.04023».harm2Re`,
  `Papers.«arxiv-2406.04023».harm2Im`
* `Papers.«arxiv-2406.04023».polyFactorG`,
  `Papers.«arxiv-2406.04023».eval_polyFactorG_eq_norm_pow_mul_ultrasphericalPoly`
* `Papers.«arxiv-2406.04023».GegenbauerIndex`, `Papers.«arxiv-2406.04023».gegenbauerPolyElem`,
  `Papers.«arxiv-2406.04023».card_gegenbauerIndex_eq_choose_sub`,
  `Papers.«arxiv-2406.04023».card_gegenbauerIndex_eq_two_mul_choose_add`,
  `Papers.«arxiv-2406.04023».card_gegenbauerIndex_eq_finrank`,
  `Papers.«arxiv-2406.04023».gegenbauerBasis`, `Papers.«arxiv-2406.04023».prop_AABB`

## Source correspondence

* `main.tex`:
  * Section 2 (lines 475–499, `\label{AABB}`): `ultrasphericalPoly_eval_eq_rodrigues`,
    `ultrasphericalPoly_degree_roots_parity`, `harm2Re`, `harm2Im`, `polyFactorG`,
    `eval_polyFactorG_eq_norm_pow_mul_ultrasphericalPoly`, `GegenbauerIndex`,
    `gegenbauerPolyElem`, `card_gegenbauerIndex_eq_choose_sub`,
    `card_gegenbauerIndex_eq_two_mul_choose_add`, `gegenbauerBasis`, `prop_AABB`.

## Formalization notes

* In `main.tex` (Section 2, lines 475–476), the introductory recall
  states that for $\alpha > -1$, the Rodrigues-normalized Gegenbauer polynomial $P_s^\alpha$ has
  degree $s$ and $s$ distinct roots in $(-1, 1)$. Because $P_s^\alpha = P_s^{(\alpha - 1/2,
  \alpha - 1/2)}$ in Jacobi notation, the exact threshold for $s \ge 1$ is $\alpha > -1/2$: at
  $\alpha = -1/2 > -1$ and $s = 1$, $P_1^{-1/2} = 0$ identically
  (`ultrasphericalPoly_neg_half_counterexample`). All uses in Proposition `\ref{AABB}` have
  $\alpha = m_{k+1} + (n - k - 2)/2 \ge 0 > -1/2$ and are unaffected.
-/

@[expose] public section

open Finset MvPolynomial

namespace Papers.arxiv_2406_04023

/-! ### Gegenbauer Basis $\Phi_s^n$ -/

/-- Recursive pair $(\mathrm{Re}(X_0 + i X_1)^m, \mathrm{Im}(X_0 + i X_1)^m)$ in
$\mathbb{R}[X_0, X_1]$. -/
noncomputable def harm2Pair : ℕ → MvPolynomial (Fin 2) ℝ × MvPolynomial (Fin 2) ℝ
  | 0 => (1, 0)
  | m + 1 =>
      let p := harm2Pair m
      (X 0 * p.1 - X 1 * p.2, X 0 * p.2 + X 1 * p.1)

/-- The two-variable harmonic polynomial $h_1(x_0, x_1) = \mathrm{Re}(x_0 + i x_1)^m$. -/
noncomputable def harm2Re (m : ℕ) : MvPolynomial (Fin 2) ℝ := (harm2Pair m).1

/-- The two-variable harmonic polynomial $h_2(x_0, x_1) = \mathrm{Im}(x_0 + i x_1)^m$. -/
noncomputable def harm2Im (m : ℕ) : MvPolynomial (Fin 2) ℝ := (harm2Pair m).2

private lemma harm2Pair_eval (m : ℕ) (a b : ℝ) :
    (eval ![a, b] (harm2Pair m).1 : ℂ) + Complex.I * eval ![a, b] (harm2Pair m).2 =
      ((a : ℂ) + Complex.I * b) ^ m := by
  induction m with
  | zero => simp [harm2Pair]
  | succ m ih =>
    simp only [harm2Pair, map_sub, map_add, map_mul, eval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      pow_succ] at ih ⊢
    rw [← ih]
    calc ((a : ℂ) * ↑((eval ![a, b]) (harm2Pair m).1) -
            (b : ℂ) * ↑((eval ![a, b]) (harm2Pair m).2)) +
          Complex.I * ((a : ℂ) * ↑((eval ![a, b]) (harm2Pair m).2) +
            (b : ℂ) * ↑((eval ![a, b]) (harm2Pair m).1))
      _ = (↑((eval ![a, b]) (harm2Pair m).1) + Complex.I * ↑((eval ![a, b]) (harm2Pair m).2)) *
            ((a : ℂ) + Complex.I * b) +
          (b : ℂ) * ↑((eval ![a, b]) (harm2Pair m).2) * (-1 - Complex.I ^ 2) := by ring
      _ = (↑((eval ![a, b]) (harm2Pair m).1) + Complex.I * ↑((eval ![a, b]) (harm2Pair m).2)) *
            ((a : ℂ) + Complex.I * b) := by rw [Complex.I_sq]; ring

private lemma harm2Pair_isHomogeneous (m : ℕ) :
    (harm2Pair m).1.IsHomogeneous m ∧ (harm2Pair m).2.IsHomogeneous m := by
  induction m with
  | zero => exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ 0⟩
  | succ m ih =>
    simp only [harm2Pair]
    refine ⟨?_, ?_⟩
    · simpa [add_comm] using
        ((isHomogeneous_X ℝ (0 : Fin 2)).mul ih.1).sub ((isHomogeneous_X ℝ (1 : Fin 2)).mul ih.2)
    · simpa [add_comm] using
        ((isHomogeneous_X ℝ (0 : Fin 2)).mul ih.2).add ((isHomogeneous_X ℝ (1 : Fin 2)).mul ih.1)

private lemma harm2Pair_cauchyRiemann (m : ℕ) :
    pderiv 0 (harm2Pair m).1 = pderiv 1 (harm2Pair m).2 ∧
      pderiv 1 (harm2Pair m).1 = -pderiv 0 (harm2Pair m).2 := by
  induction m with
  | zero => simp [harm2Pair]
  | succ m ih =>
    simp only [harm2Pair, map_sub, map_add, pderiv_mul, pderiv_X_self,
      show pderiv (0 : Fin 2) (X 1 : MvPolynomial (Fin 2) ℝ) = 0 by simp,
      show pderiv (1 : Fin 2) (X 0 : MvPolynomial (Fin 2) ℝ) = 0 by simp,
      one_mul, zero_mul, zero_add] at ih ⊢
    exact ⟨by linear_combination X 0 * ih.1 - X 1 * ih.2,
      by linear_combination X 0 * ih.2 + X 1 * ih.1⟩

private lemma harm2Re_mem_harmonicSubmodule (m : ℕ) :
    harm2Re m ∈ harmonicSubmodule (Fin 2) ℝ m := by
  refine mem_harmonicSubmodule_iff.mpr ⟨(harm2Pair_isHomogeneous m).1, ?_⟩
  rw [harm2Re, laplacian_apply, Fin.sum_univ_two, (harm2Pair_cauchyRiemann m).1,
    (harm2Pair_cauchyRiemann m).2, map_neg, pderiv_comm]
  ring

private lemma harm2Im_mem_harmonicSubmodule (m : ℕ) :
    harm2Im m ∈ harmonicSubmodule (Fin 2) ℝ m := by
  refine mem_harmonicSubmodule_iff.mpr ⟨(harm2Pair_isHomogeneous m).2, ?_⟩
  have h2 : pderiv 0 (harm2Pair m).2 = -pderiv 1 (harm2Pair m).1 := by
    rw [(harm2Pair_cauchyRiemann m).2]; ring
  rw [harm2Im, laplacian_apply, Fin.sum_univ_two, h2, ← (harm2Pair_cauchyRiemann m).1,
    map_neg, pderiv_comm]
  ring

private lemma harm2_linearIndependent {m : ℕ} (hm : 1 ≤ m) :
    LinearIndependent ℝ ![harm2Re m, harm2Im m] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_two] at hc
  have hev0 : c 0 * eval ![1, 0] (harm2Re m) + c 1 * eval ![1, 0] (harm2Im m) = 0 := by
    simpa [smul_eq_mul] using congrArg (eval ![1, 0]) hc
  have hpair0 := harm2Pair_eval m 1 0
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero, one_pow] at hpair0
  have hre0 : eval ![1, 0] (harm2Re m) = 1 := by
    have := congrArg Complex.re hpair0; simpa [harm2Re] using this
  have him0 : eval ![1, 0] (harm2Im m) = 0 := by
    have := congrArg Complex.im hpair0; simpa [harm2Im] using this
  rw [hre0, him0, mul_one, mul_zero, add_zero] at hev0
  set θ : ℝ := Real.pi / (2 * (m : ℝ))
  have hev1 : c 0 * eval ![Real.cos θ, Real.sin θ] (harm2Re m) +
      c 1 * eval ![Real.cos θ, Real.sin θ] (harm2Im m) = 0 := by
    simpa [smul_eq_mul] using congrArg (eval ![Real.cos θ, Real.sin θ]) hc
  have hpair1 := harm2Pair_eval m (Real.cos θ) (Real.sin θ)
  have hdeMoivre : (Real.cos θ + Complex.I * Real.sin θ) ^ m =
      Real.cos ((m : ℝ) * θ) + Complex.I * Real.sin ((m : ℝ) * θ) := by
    simpa [mul_comm Complex.I] using Complex.cos_add_sin_mul_I_pow m θ
  rw [hdeMoivre] at hpair1
  have hmθ : (m : ℝ) * θ = Real.pi / 2 := by
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp [θ]; field_simp [hm0]
  rw [hmθ, Real.cos_pi_div_two, Real.sin_pi_div_two] at hpair1
  have hre1 : eval ![Real.cos θ, Real.sin θ] (harm2Re m) = 0 := by
    have := congrArg Complex.re hpair1; simpa [harm2Re] using this
  have him1 : eval ![Real.cos θ, Real.sin θ] (harm2Im m) = 1 := by
    have := congrArg Complex.im hpair1; simpa [harm2Im] using this
  rw [hre1, him1, mul_zero, mul_one, zero_add] at hev1
  intro i
  fin_cases i
  · exact hev0
  · exact hev1

private lemma iteratedDeriv_one_sub_sq_rpow :
    ∀ (s : ℕ) {α : ℝ}, -1 / 2 < α → ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      iteratedDeriv s (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + (s : ℝ) - 1 / 2)) x =
        (-2 : ℝ) ^ s * (s.factorial : ℝ) * (1 - x ^ 2) ^ (α - 1 / 2) *
          (Polynomial.ultrasphericalPoly ℝ α s).eval x
  | 0, α, _, x, _ => by
      simp [Polynomial.ultrasphericalPoly_zero]
  | s + 1, α, hα, x, hx => by
      have hfun :
          (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + ((s + 1 : ℕ) : ℝ) - 1 / 2)) =
            (fun t : ℝ ↦ (1 - t ^ 2) ^ ((α + 1) + (s : ℝ) - 1 / 2)) := by
        funext t; congr 1; push_cast; ring
      rw [hfun, iteratedDeriv_succ]
      let P := Polynomial.ultrasphericalPoly ℝ (α + 1) s
      let H : ℝ → ℝ := fun y ↦
        (-2 : ℝ) ^ s * (s.factorial : ℝ) * ((1 - y ^ 2) ^ (α + 1 / 2) * P.eval y)
      have hev : iteratedDeriv s (fun t : ℝ ↦ (1 - t ^ 2) ^ ((α + 1) + (s : ℝ) - 1 / 2)) =ᶠ[nhds x]
          H := by
        refine Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ ?_
        rw [iteratedDeriv_one_sub_sq_rpow s (by linarith) y hy,
          show α + 1 - 1 / 2 = α + 1 / 2 by ring]
        dsimp [H, P]; ring
      have h1x2 : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have hd1 : HasDerivAt (fun y : ℝ ↦ (1 - y ^ 2) ^ (α + 1 / 2))
          ((-2 * x) * (α + 1 / 2) * (1 - x ^ 2) ^ (α + 1 / 2 - 1)) x := by
        have hbase : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-(((2 : ℕ) : ℝ) * x ^ (2 - 1))) x :=
          (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
        exact (hbase.rpow_const (Or.inl h1x2.ne')).congr_deriv (by push_cast; ring)
      have hdH : HasDerivAt H
          ((-2 : ℝ) ^ s * (s.factorial : ℝ) *
            (((-2 * x) * (α + 1 / 2) * (1 - x ^ 2) ^ (α + 1 / 2 - 1)) * P.eval x +
              (1 - x ^ 2) ^ (α + 1 / 2) * P.derivative.eval x)) x :=
        (hd1.mul (P.hasDerivAt x)).const_mul ((-2 : ℝ) ^ s * (s.factorial : ℝ))
      rw [hev.deriv_eq, hdH.deriv]
      have hrpow_split : (1 - x ^ 2) ^ (α + 1 / 2) =
          (1 - x ^ 2) ^ (α - 1 / 2) * (1 - x ^ 2) := by
        rw [show α + 1 / 2 = (α - 1 / 2) + 1 by ring, Real.rpow_add_one h1x2.ne']
      rw [show α + 1 / 2 - 1 = α - 1 / 2 by ring, hrpow_split]
      have hode := congrArg (Polynomial.eval x)
        (Polynomial.ultrasphericalPoly_ode ℝ α (s + 1))
      have hd_succ := Polynomial.derivative_ultrasphericalPoly_succ ℝ α s
      have hdd_succ : (Polynomial.ultrasphericalPoly ℝ α (s + 1)).derivative.derivative =
          Polynomial.C (((s : ℝ) + 2 * α + 1) / 2) * P.derivative := by
        rw [hd_succ, Polynomial.derivative_C_mul]
      rw [hdd_succ, hd_succ] at hode
      simp only [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow,
        Polynomial.eval_one, Nat.cast_add, Nat.cast_one] at hode
      have hc_ne : ((s : ℝ) + 2 * α + 1) / 2 ≠ 0 := by linarith
      have hrel : (1 - x ^ 2) * P.derivative.eval x - (2 * α + 1) * x * P.eval x =
          -2 * ((s : ℝ) + 1) * (Polynomial.ultrasphericalPoly ℝ α (s + 1)).eval x := by
        apply mul_left_cancel₀ hc_ne
        linarith
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      calc (-2 : ℝ) ^ s * (s.factorial : ℝ) *
            (-2 * x * (α + 1 / 2) * (1 - x ^ 2) ^ (α - 1 / 2) * P.eval x +
              (1 - x ^ 2) ^ (α - 1 / 2) * (1 - x ^ 2) * P.derivative.eval x)
        _ = (-2 : ℝ) ^ s * (s.factorial : ℝ) * (1 - x ^ 2) ^ (α - 1 / 2) *
              ((1 - x ^ 2) * P.derivative.eval x - (2 * α + 1) * x * P.eval x) := by ring
        _ = (-2 : ℝ) ^ s * (s.factorial : ℝ) * (1 - x ^ 2) ^ (α - 1 / 2) *
              (-2 * ((s : ℝ) + 1) * (Polynomial.ultrasphericalPoly ℝ α (s + 1)).eval x) := by
              rw [hrel]
        _ = (-2 : ℝ) ^ s * (-2) * (((s : ℝ) + 1) * (s.factorial : ℝ)) *
              (1 - x ^ 2) ^ (α - 1 / 2) *
              (Polynomial.ultrasphericalPoly ℝ α (s + 1)).eval x := by ring

/-- **Rodrigues formula**: for $\alpha > -1/2$, $s \in \mathbb{N}$, and $x \in (-1, 1)$, the
Gegenbauer (ultraspherical) polynomial $P_s^\alpha(x)$ satisfies
$$P_s^\alpha(x) = \frac{(-1)^s}{2^s s! (1 - x^2)^{\alpha - 1/2}}
  \frac{d^s (1 - x^2)^{\alpha + s - 1/2}}{dx^s}.$$ -/
theorem ultrasphericalPoly_eval_eq_rodrigues {α : ℝ} (hα : -1 / 2 < α) (s : ℕ)
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    (Polynomial.ultrasphericalPoly ℝ α s).eval x =
      (-1 : ℝ) ^ s / (2 ^ s * (s.factorial : ℝ) * (1 - x ^ 2) ^ (α - 1 / 2)) *
        iteratedDeriv s (fun t : ℝ ↦ (1 - t ^ 2) ^ (α + (s : ℝ) - 1 / 2)) x := by
  rw [iteratedDeriv_one_sub_sq_rpow s hα x hx]
  have h1x2 : 0 < (1 - x ^ 2) ^ (α - 1 / 2) :=
    Real.rpow_pos_of_pos (by nlinarith [hx.1, hx.2]) _
  have hden : 2 ^ s * (s.factorial : ℝ) * (1 - x ^ 2) ^ (α - 1 / 2) ≠ 0 := by positivity
  have hneg2 : (-2 : ℝ) ^ s = (-1 : ℝ) ^ s * 2 ^ s := by rw [← mul_pow]; norm_num
  have hpm : (-1 : ℝ) ^ s * (-1 : ℝ) ^ s = 1 := by rw [← mul_pow]; norm_num
  have hrearr :
      (-1 : ℝ) ^ s * 2 ^ s * (s.factorial : ℝ) * (1 - x ^ 2) ^ (α - 1 / 2) *
          (Polynomial.ultrasphericalPoly ℝ α s).eval x =
        (2 ^ s * (s.factorial : ℝ) * (1 - x ^ 2) ^ (α - 1 / 2)) *
          ((-1 : ℝ) ^ s * (Polynomial.ultrasphericalPoly ℝ α s).eval x) := by ring
  rw [hneg2, hrearr, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ hden, ← mul_assoc,
    hpm, one_mul]

/-- For $\alpha > -1/2$ and $s \in \mathbb{N}$, the Gegenbauer polynomial $P_s^\alpha$ has degree
$s$, has $s$ distinct roots, all lying in $(-1, 1)$, and is an even function when $s$ is even and
an odd function when $s$ is odd. -/
theorem ultrasphericalPoly_degree_roots_parity {α : ℝ} (hα : -1 / 2 < α) (s : ℕ) :
    (Polynomial.ultrasphericalPoly ℝ α s).natDegree = s ∧
    (Polynomial.ultrasphericalPoly ℝ α s).roots.toFinset.card = s ∧
    (∀ r ∈ (Polynomial.ultrasphericalPoly ℝ α s).roots.toFinset, r ∈ Set.Ioo (-1 : ℝ) 1) ∧
    (Even s → ∀ x : ℝ,
      (Polynomial.ultrasphericalPoly ℝ α s).eval (-x) =
        (Polynomial.ultrasphericalPoly ℝ α s).eval x) ∧
    (Odd s → ∀ x : ℝ,
      (Polynomial.ultrasphericalPoly ℝ α s).eval (-x) =
        -(Polynomial.ultrasphericalPoly ℝ α s).eval x) := by
  refine ⟨Polynomial.natDegree_ultrasphericalPoly hα s,
    Polynomial.card_roots_toFinset_ultrasphericalPoly hα s,
    fun r hr ↦ Polynomial.mem_Ioo_of_mem_roots_ultrasphericalPoly hα
      (Multiset.mem_toFinset.mp hr),
    fun hs x ↦ ?_, fun hs x ↦ ?_⟩
  · rw [Polynomial.ultrasphericalPoly_eval_neg, hs.neg_one_pow, one_mul]
  · rw [Polynomial.ultrasphericalPoly_eval_neg, hs.neg_one_pow, neg_one_mul]

/-- Counterexample ($\alpha = -1/2 > -1$, $s = 1$) showing that the parameter bound $\alpha > -1$
is insufficient for $P_s^\alpha$ to have degree $s$ and $s$ distinct roots in $(-1, 1)$: both
`ultrasphericalPoly ℝ (-1/2) 1` and the Rodrigues formula vanish identically on $(-1, 1)$. -/
theorem ultrasphericalPoly_neg_half_counterexample :
    (-1 : ℝ) < -1 / 2 ∧
    Polynomial.ultrasphericalPoly ℝ (-1 / 2) 1 = 0 ∧
    (Polynomial.ultrasphericalPoly ℝ (-1 / 2) 1).natDegree ≠ 1 ∧
    (Polynomial.ultrasphericalPoly ℝ (-1 / 2) 1).roots.toFinset.card ≠ 1 ∧
    ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
      (-1 : ℝ) ^ 1 / (2 ^ 1 * (Nat.factorial 1 : ℝ) * (1 - x ^ 2) ^ ((-1 / 2 : ℝ) - 1 / 2)) *
        iteratedDeriv 1 (fun t : ℝ ↦ (1 - t ^ 2) ^ ((-1 / 2 : ℝ) + (1 : ℝ) - 1 / 2)) x = 0 := by
  have hp0 : Polynomial.ultrasphericalPoly ℝ (-1 / 2) 1 = 0 := by
    simpa [neg_div] using Polynomial.ultraspherical_witness_sharpness
  refine ⟨by norm_num, hp0, by simp [hp0], by simp [hp0], fun x _ ↦ ?_⟩
  have hconst : (fun t : ℝ ↦ (1 - t ^ 2) ^ ((-1 / 2 : ℝ) + (1 : ℝ) - 1 / 2)) = fun _ ↦ 1 := by
    funext t
    rw [show (-1 / 2 : ℝ) + (1 : ℝ) - 1 / 2 = 0 by ring, Real.rpow_zero]
  rw [hconst, iteratedDeriv_one, deriv_const, mul_zero]

/-- The polynomial Gegenbauer factor $g(x_0, \dots, x_n) = r^d P_d^\lambda(x_0 / r)$,
expressed cleanly as a homogeneous polynomial in $\mathbb{R}[X_0, \dots, X_n]$. -/
noncomputable def polyFactorG (n d : ℕ) (lam : ℝ) : MvPolynomial (Fin (n + 1)) ℝ :=
  ∑ j ∈ Finset.range (d + 1),
    C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j) *
      X (0 : Fin (n + 1)) ^ j * normSq (Fin (n + 1)) ℝ ^ ((d - j) / 2)

/-- Coefficients of $P_d^\lambda$ in degrees $j \le d$ with $d - j$ odd vanish by parity. -/
theorem coeff_ultrasphericalPoly_eq_zero_of_odd_sub {lam : ℝ} {d j : ℕ} (hjd : j ≤ d)
    (hodd : ¬ Even (d - j)) :
    (Polynomial.ultrasphericalPoly ℝ lam d).coeff j = 0 := by
  have hcomp := congrArg (fun p : Polynomial ℝ ↦ p.coeff j)
    (Polynomial.ultrasphericalPoly_comp_neg_X ℝ lam d)
  have hneg : ((Polynomial.ultrasphericalPoly ℝ lam d).comp (-Polynomial.X)).coeff j =
      (-1 : ℝ) ^ j * (Polynomial.ultrasphericalPoly ℝ lam d).coeff j := by
    rw [show (-Polynomial.X : Polynomial ℝ) = Polynomial.C (-1) * Polynomial.X by simp,
      Polynomial.comp_C_mul_X_coeff, mul_comm]
  rw [hneg, Polynomial.coeff_C_mul] at hcomp
  by_cases hj : Even j
  · have hd : ¬ Even d := fun hd ↦ hodd ((Nat.even_sub hjd).mpr (iff_of_true hd hj))
    rw [hj.neg_one_pow, (Nat.not_even_iff_odd.mp hd).neg_one_pow] at hcomp
    linarith
  · have hd : Even d := by
      by_contra hnd
      exact hodd ((Nat.even_sub hjd).mpr (iff_of_false hnd hj))
    rw [(Nat.not_even_iff_odd.mp hj).neg_one_pow, hd.neg_one_pow] at hcomp
    linarith

/-- **Radial Gegenbauer representation**: for every nonzero vector $x \in \mathbb{R}^{n + 1}$,
evaluating the homogeneous polynomial `polyFactorG n d lam` at $x$ yields
$\|x\|^d P_d^\lambda(x_0 / \|x\|)$. -/
theorem eval_polyFactorG_eq_norm_pow_mul_ultrasphericalPoly (n d : ℕ) (lam : ℝ)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ≠ 0) :
    MvPolynomial.eval (fun i ↦ x i) (polyFactorG n d lam) =
      ‖x‖ ^ d * (Polynomial.ultrasphericalPoly ℝ lam d).eval (x 0 / ‖x‖) := by
  have hnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  rw [polyFactorG, map_sum,
    Polynomial.eval_eq_sum_range'
      (Nat.lt_succ_of_le (Polynomial.natDegree_ultrasphericalPoly_le ℝ lam d)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hev : Even (d - j)
  · have hdeg : j + 2 * ((d - j) / 2) = d := by rcases hev with ⟨k, hk⟩; omega
    have hpow_d : ‖x‖ ^ d = ‖x‖ ^ j * ‖x‖ ^ (2 * ((d - j) / 2)) := by rw [← pow_add, hdeg]
    simp only [map_mul, map_pow, eval_C, eval_X, eval_normSq, ← EuclideanSpace.real_norm_sq_eq]
    rw [← pow_mul, div_pow, hpow_d]
    field_simp [hnorm]
  · rw [coeff_ultrasphericalPoly_eq_zero_of_odd_sub hjd hev]
    simp

private lemma polyFactorG_isHomogeneous (n d : ℕ) (lam : ℝ) :
    (polyFactorG n d lam).IsHomogeneous d := by
  refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hev : Even (d - j)
  · have hdeg : j + 2 * ((d - j) / 2) = d := by
      rcases hev with ⟨k, hk⟩
      omega
    have hterm : (C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j) *
        X (0 : Fin (n + 1)) ^ j * normSq (Fin (n + 1)) ℝ ^ ((d - j) / 2)).IsHomogeneous
        (j + 2 * ((d - j) / 2)) := by
      simpa using ((isHomogeneous_C (Fin (n + 1)) _).mul
        ((isHomogeneous_X ℝ (0 : Fin (n + 1))).pow j)).mul
        ((isHomogeneous_normSq (Fin (n + 1)) ℝ).pow ((d - j) / 2))
    rwa [hdeg] at hterm
  · rw [coeff_ultrasphericalPoly_eq_zero_of_odd_sub hjd hev, map_zero, zero_mul, zero_mul]
    exact isHomogeneous_zero _ _ d

private lemma pderiv_rename_succ_zero {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    pderiv (0 : Fin (n + 1)) (rename Fin.succ f) = 0 := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [rename_monomial, pderiv_monomial]
    simp [Finsupp.mapDomain_of_notMem_range]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]

private lemma mapDomain_succ_apply {n : ℕ} (s : Fin n →₀ ℕ) (k : Fin (n + 1)) :
    (Finsupp.mapDomain Fin.succ s) k =
      Fin.cases 0 (fun i ↦ s i) k := by
  induction s using Finsupp.induction with
  | zero => cases k using Fin.cases <;> simp
  | single_add a b f ha hb ih =>
    rw [Finsupp.mapDomain_add, Finsupp.add_apply, ih]
    cases k using Fin.cases <;> simp [Finsupp.mapDomain_single, Finsupp.single_apply]

private lemma pderiv_rename_succ_succ {n : ℕ} (j : Fin n) (f : MvPolynomial (Fin n) ℝ) :
    pderiv j.succ (rename Fin.succ f) = rename Fin.succ (pderiv j f) := by
  induction f using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [rename_monomial, pderiv_monomial, pderiv_monomial, rename_monomial]
    have hval : (Finsupp.mapDomain Fin.succ s) j.succ = s j := by
      simp [mapDomain_succ_apply]
    by_cases hj : s j = 0
    · simp [hj, hval]
    · simp only [hval]
      congr 2
      ext k
      cases k using Fin.cases <;> simp [mapDomain_succ_apply, Finsupp.single_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

private lemma laplacian_rename_succ {n : ℕ} (f : MvPolynomial (Fin n) ℝ) :
    laplacian (rename Fin.succ f) = rename Fin.succ (laplacian f) := by
  rw [laplacian_apply, Fin.sum_univ_succ, pderiv_rename_succ_zero, map_zero, zero_add,
    laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pderiv_rename_succ_succ, pderiv_rename_succ_succ]

private lemma laplacian_X0_pow_mul_rename {n r : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (hΔ : laplacian f = 0) :
    laplacian (X (0 : Fin (n + 1)) ^ r * rename Fin.succ f) =
      ((r * (r - 1) : ℕ) : ℝ) • (X (0 : Fin (n + 1)) ^ (r - 2) * rename Fin.succ f) := by
  have hX0 : laplacian ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ) ^ r) =
      ((r * (r - 1) : ℕ) : ℝ) • X (0 : Fin (n + 1)) ^ (r - 2) := by
    rw [laplacian_apply, Fin.sum_univ_succ]
    have hp1 (m : ℕ) : pderiv (0 : Fin (n + 1))
        ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ) ^ m) =
        C (m : ℝ) * X (0 : Fin (n + 1)) ^ (m - 1) := by
      rw [pderiv_pow, pderiv_X_self, mul_one, ← C_eq_natCast]
    have h0 : pderiv (0 : Fin (n + 1))
        (pderiv (0 : Fin (n + 1)) ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ) ^ r)) =
        ((r * (r - 1) : ℕ) : ℝ) • X (0 : Fin (n + 1)) ^ (r - 2) := by
      rw [hp1 r, pderiv_C_mul, hp1 (r - 1), ← mul_assoc, ← map_mul, ← Nat.cast_mul, smul_eq_C_mul,
        show r - 1 - 1 = r - 2 by omega]
    have hsucc : ∑ i : Fin n, pderiv i.succ (pderiv i.succ
        ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ) ^ r)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi : pderiv i.succ ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ) ^ r) = 0 := by
        rw [pderiv_pow, pderiv_X_of_ne i.succ_ne_zero.symm, mul_zero]
      rw [hi, map_zero]
    rw [h0, hsucc, add_zero]
  have hcross : ∑ i : Fin (n + 1),
      pderiv i ((X (0 : Fin (n + 1)) : MvPolynomial (Fin (n + 1)) ℝ) ^ r) *
        pderiv i (rename Fin.succ f) = 0 := by
    rw [Fin.sum_univ_succ, pderiv_rename_succ_zero, mul_zero, zero_add]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [pderiv_pow, pderiv_X_of_ne i.succ_ne_zero.symm, mul_zero, zero_mul]
  rw [laplacian_mul, hX0, hcross, laplacian_rename_succ, hΔ, map_zero, mul_zero, mul_zero,
    add_zero, add_zero, smul_mul_assoc]

private lemma laplacian_normSq_pow_mul_hom (n e : ℕ)
    {q : MvPolynomial (Fin (n + 1)) ℝ} (hq : q.IsHomogeneous e) (k : ℕ) :
    laplacian (normSq (Fin (n + 1)) ℝ ^ k * q) =
      normSq (Fin (n + 1)) ℝ ^ k * laplacian q +
      ((2 * k * (2 * e + 2 * k + n - 1) : ℕ) : ℝ) •
        (normSq (Fin (n + 1)) ℝ ^ (k - 1) * q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdeg : (normSq (Fin (n + 1)) ℝ ^ k * q).IsHomogeneous (2 * k + e) :=
      ((isHomogeneous_normSq (Fin (n + 1)) ℝ).pow k).mul hq
    rw [pow_succ', mul_assoc, laplacian_normSq_mul hdeg, ih, Fintype.card_fin]
    rcases k with _ | k'
    · simp only [pow_zero, one_mul, mul_zero, add_zero, Nat.add_sub_cancel]
      have hz : ((0 * (2 * e + n - 1) : ℕ) : ℝ) = 0 := by norm_num
      rw [hz, zero_smul, add_zero]
      congr 1
      · simp
      · have h0 : 2 * (n + 1) + 4 * (0 + e) = 2 * (0 + 1) * (2 * e + 2 * (0 + 1) + n - 1) := by
          omega
        rw [h0, Nat.cast_smul_eq_nsmul]
    · have hsub1 : (2 * e + 2 * (k' + 1) + n - 1) + 1 = 2 * e + 2 * (k' + 1) + n := by omega
      have hsub2 : (2 * e + 2 * (k' + 1 + 1) + n - 1) + 1 = 2 * e + 2 * (k' + 1 + 1) + n := by
        omega
      have hsum : 2 * (k' + 1) * (2 * e + 2 * (k' + 1) + n - 1) +
          (2 * (n + 1) + 4 * (2 * (k' + 1) + e)) =
          2 * (k' + 1 + 1) * (2 * e + 2 * (k' + 1 + 1) + n - 1) := by
        have hring : 2 * (k' + 1) * ((2 * e + 2 * (k' + 1) + n - 1) + 1) +
            (2 * (n + 1) + 4 * (2 * (k' + 1) + e)) + 2 =
            2 * (k' + 1 + 1) * ((2 * e + 2 * (k' + 1 + 1) + n - 1) + 1) := by
          rw [hsub1, hsub2]
          ring
        linarith
      simp only [Nat.add_sub_cancel, Nat.cast_smul_eq_nsmul]
      rw [mul_add, ← mul_assoc, ← pow_succ', mul_smul_comm, ← mul_assoc, ← pow_succ', add_assoc,
        ← add_smul, hsum]

private lemma polyFactorG_mul_rename_harmonic (n m d : ℕ)
    {f : MvPolynomial (Fin (n + 1)) ℝ} (hf : f ∈ harmonicSubmodule (Fin (n + 1)) ℝ m) :
    polyFactorG (n + 1) d ((m : ℝ) + (n : ℝ) / 2) * rename Fin.succ f ∈
      harmonicSubmodule (Fin (n + 2)) ℝ (d + m) := by
  obtain ⟨hf_hom, hf_lap⟩ := mem_harmonicSubmodule_iff.mp hf
  set lam : ℝ := (m : ℝ) + (n : ℝ) / 2
  have hren_hom : (rename Fin.succ f).IsHomogeneous m :=
    (IsHomogeneous.rename_isHomogeneous_iff (Fin.succ_injective (n + 1))).mpr hf_hom
  refine mem_harmonicSubmodule_iff.mpr
    ⟨(polyFactorG_isHomogeneous (n + 1) d lam).mul hren_hom, ?_⟩
  rw [polyFactorG, Finset.sum_mul, map_sum]
  let P := Polynomial.ultrasphericalPoly ℝ lam d
  have hterm (r : ℕ) (hr : r ∈ Finset.range (d + 1)) :
      laplacian (C (P.coeff r) * X (0 : Fin (n + 2)) ^ r *
        normSq (Fin (n + 2)) ℝ ^ ((d - r) / 2) * rename Fin.succ f) =
      (P.coeff r * ((r * (r - 1) : ℕ) : ℝ)) •
        (X (0 : Fin (n + 2)) ^ (r - 2) *
          normSq (Fin (n + 2)) ℝ ^ ((d - r) / 2) * rename Fin.succ f) +
      (P.coeff r * (((d - r) : ℝ) * ((d : ℝ) + (r : ℝ) + 2 * lam))) •
        (X (0 : Fin (n + 2)) ^ r *
          normSq (Fin (n + 2)) ℝ ^ ((d - r) / 2 - 1) * rename Fin.succ f) := by
    have hrd : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hev : Even (d - r)
    · have h2k : 2 * ((d - r) / 2) = d - r := by rcases hev with ⟨k, hk⟩; omega
      have hrearr : C (P.coeff r) * X (0 : Fin (n + 2)) ^ r *
          normSq (Fin (n + 2)) ℝ ^ ((d - r) / 2) * rename Fin.succ f =
          P.coeff r • (normSq (Fin (n + 2)) ℝ ^ ((d - r) / 2) *
            (X (0 : Fin (n + 2)) ^ r * rename Fin.succ f)) := by
        rw [smul_eq_C_mul]; ring
      have hq : (X (0 : Fin (n + 2)) ^ r * rename Fin.succ f).IsHomogeneous (r + m) := by
        simpa using ((isHomogeneous_X ℝ (0 : Fin (n + 2))).pow r).mul hren_hom
      rw [hrearr, map_smul, laplacian_normSq_pow_mul_hom (n + 1) (r + m) hq ((d - r) / 2),
        laplacian_X0_pow_mul_rename f hf_lap, smul_add, mul_smul_comm, smul_smul, smul_smul]
      have hcoeff : (((2 * ((d - r) / 2) * (2 * (r + m) + 2 * ((d - r) / 2) + (n + 1) - 1) : ℕ) :
          ℝ)) = ((d - r : ℕ) : ℝ) * ((d : ℝ) + (r : ℝ) + 2 * lam) := by
        rw [h2k]
        have h1 : 2 * (r + m) + (d - r) + (n + 1) - 1 = d + r + 2 * m + n := by omega
        rw [h1]
        push_cast
        dsimp [lam]
        ring
      rw [hcoeff, Nat.cast_sub hrd]
      congr 1
      · congr 1; ring
      · congr 1; ring
    · have hc0 : P.coeff r = 0 := coeff_ultrasphericalPoly_eq_zero_of_odd_sub hrd hev
      simp [hc0]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  let A : ℕ → MvPolynomial (Fin (n + 2)) ℝ := fun r ↦
    (P.coeff r * ((r * (r - 1) : ℕ) : ℝ)) •
      (X (0 : Fin (n + 2)) ^ (r - 2) *
        normSq (Fin (n + 2)) ℝ ^ ((d - r) / 2) * rename Fin.succ f)
  let B : ℕ → MvPolynomial (Fin (n + 2)) ℝ := fun r ↦
    (P.coeff r * (((d - r) : ℝ) * ((d : ℝ) + (r : ℝ) + 2 * lam))) •
      (X (0 : Fin (n + 2)) ^ r *
        normSq (Fin (n + 2)) ℝ ^ ((d - r) / 2 - 1) * rename Fin.succ f)
  change ∑ r ∈ Finset.range (d + 1), A r + ∑ r ∈ Finset.range (d + 1), B r = 0
  have hA0 : A 0 = 0 := by simp [A]
  have hA1 : A 1 = 0 := by simp [A]
  have hBd : B d = 0 := by simp [B]
  have hBd1 : d ≠ 0 → B (d - 1) = 0 := fun hd0 ↦ by
    have hodd : ¬ Even (d - (d - 1)) := by rw [show d - (d - 1) = 1 by omega]; decide
    simp [B, P, coeff_ultrasphericalPoly_eq_zero_of_odd_sub (Nat.sub_le d 1) hodd]
  have hpair (j : ℕ) (hj : j + 2 ≤ d) : A (j + 2) + B j = 0 := by
    have hode := congrArg (fun p : Polynomial ℝ ↦ p.coeff j)
      (Polynomial.ultrasphericalPoly_ode ℝ lam d)
    simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, sub_mul, one_mul] at hode
    have hx2 : ((Polynomial.X : Polynomial ℝ) ^ 2 * P.derivative.derivative).coeff j =
        (j * (j - 1) : ℕ) * P.coeff j := by
      rcases j with _ | j'
      · simp
      · rcases j' with _ | j''
        · simp [Polynomial.coeff_X_pow_mul']
        · simp only [Polynomial.coeff_X_pow_mul, Polynomial.coeff_derivative, Nat.add_sub_cancel]
          push_cast; ring
    have hderiv2 : P.derivative.derivative.coeff j =
        (((j + 2) * (j + 1) : ℕ) : ℝ) * P.coeff (j + 2) := by
      simp only [Polynomial.coeff_derivative]; push_cast; ring
    have hderiv1 : (Polynomial.C (2 * lam + 1) * Polynomial.X * P.derivative).coeff j =
        (2 * lam + 1) * (j : ℝ) * P.coeff j := by
      rw [mul_assoc, Polynomial.coeff_C_mul]
      rcases j with _ | j'
      · simp
      · simp only [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
        push_cast; ring
    change P.derivative.derivative.coeff j -
        ((Polynomial.X : Polynomial ℝ) ^ 2 * P.derivative.derivative).coeff j -
        (Polynomial.C (2 * lam + 1) * Polynomial.X * P.derivative).coeff j +
        (d : ℝ) * ((d : ℝ) + 2 * lam) * P.coeff j = 0 at hode
    rw [hderiv2, hx2, hderiv1] at hode
    have hrel : P.coeff (j + 2) * (((j + 2) * (j + 1) : ℕ) : ℝ) +
        P.coeff j * (((d - j) : ℝ) * ((d : ℝ) + (j : ℝ) + 2 * lam)) = 0 := by
      have hcast : ((j * (j - 1) : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) - 1) := by
        rcases j with _ | j' <;> simp
      rw [hcast] at hode
      linarith
    have hsub : (d - (j + 2)) / 2 = (d - j) / 2 - 1 := by omega
    dsimp only [A, B]
    rw [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega, hsub, ← add_smul, hrel, zero_smul]
  rcases d with _ | _ | d'
  · simp [hA0, hBd]
  · rw [Finset.sum_range_succ, Finset.sum_range_one, Finset.sum_range_succ, Finset.sum_range_one,
      hA0, hA1, hBd, hBd1 (by omega), add_zero, add_zero]
  · have hBd1' : B (d' + 1) = 0 := by simpa using hBd1 (by omega)
    rw [Finset.sum_range_succ', hA0, add_zero, Finset.sum_range_succ', hA1, add_zero,
      Finset.sum_range_succ _ (d' + 2), hBd, add_zero,
      Finset.sum_range_succ _ (d' + 1), hBd1', add_zero, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j hj ↦ hpair j (by have := Finset.mem_range.mp hj; omega)

private lemma finSuccEquiv_rename_succ {n : ℕ} (q : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.finSuccEquiv ℝ n (rename Fin.succ q) = Polynomial.C q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, rename_X, MvPolynomial.finSuccEquiv_X_succ, hp, ← map_mul]

private lemma finSuccEquiv_normSq (n : ℕ) :
    MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ) =
      Polynomial.X ^ 2 + Polynomial.C (normSq (Fin n) ℝ) := by
  rw [normSq_def, Fin.sum_univ_succ, map_add, map_pow, MvPolynomial.finSuccEquiv_X_zero]
  congr 1
  have htail : ∑ i : Fin n, X i.succ ^ 2 = rename Fin.succ (normSq (Fin n) ℝ) := by
    rw [normSq_def, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, rename_X]
  rw [htail, finSuccEquiv_rename_succ]

private lemma finSuccEquiv_polyFactorG_natDegree_le (n d : ℕ) (lam : ℝ) :
    (MvPolynomial.finSuccEquiv ℝ n (polyFactorG n d lam)).natDegree ≤ d := by
  have hdegV : (MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)).natDegree = 2 := by
    rw [finSuccEquiv_normSq]; exact Polynomial.natDegree_X_pow_add_C
  rw [polyFactorG, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.finSuccEquiv_X_zero]
  refine Polynomial.natDegree_mul_le.trans ?_
  have h1 : (MvPolynomial.finSuccEquiv ℝ n
      (C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j)) * Polynomial.X ^ j).natDegree ≤ j := by
    refine Polynomial.natDegree_mul_le.trans ?_
    have hC : (MvPolynomial.finSuccEquiv ℝ n
        (C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j))).natDegree = 0 := by
      simp [MvPolynomial.finSuccEquiv_apply]
    rw [hC, zero_add]
    exact Polynomial.natDegree_X_pow_le j
  have h2 : ((MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)) ^ ((d - j) / 2)).natDegree ≤
      2 * ((d - j) / 2) := by
    refine Polynomial.natDegree_pow_le.trans ?_
    rw [hdegV, mul_comm]
  omega

private lemma poly_sum_coeff {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha]

private lemma finSuccEquiv_polyFactorG_coeff_self (n d : ℕ) (lam : ℝ) :
    (MvPolynomial.finSuccEquiv ℝ n (polyFactorG n d lam)).coeff d =
      C ((Polynomial.ultrasphericalPoly ℝ lam d).eval 1) := by
  have hmonic : (MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)).Monic := by
    rw [finSuccEquiv_normSq]; exact Polynomial.monic_X_pow_add_C _ (by omega)
  have hnatDegV : (MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)).natDegree = 2 := by
    rw [finSuccEquiv_normSq]; exact Polynomial.natDegree_X_pow_add_C
  rw [polyFactorG, map_sum, poly_sum_coeff,
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le
      (Polynomial.natDegree_ultrasphericalPoly_le ℝ lam d)), map_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_mul, map_pow, map_pow, MvPolynomial.finSuccEquiv_X_zero]
  simp only [one_pow, mul_one]
  by_cases hev : Even (d - j)
  · have h2k : 2 * ((d - j) / 2) = d - j := by rcases hev with ⟨k, hk⟩; omega
    have hpow_monic :
        ((MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)) ^ ((d - j) / 2)).Monic :=
      hmonic.pow _
    have hpow_deg :
        ((MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)) ^ ((d - j) / 2)).natDegree =
          d - j := by
      rw [Polynomial.Monic.natDegree_pow hmonic, hnatDegV]; omega
    have hcoeff_pow :
        ((MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)) ^ ((d - j) / 2)).coeff
          (d - j) = 1 := by
      have hlc : ((MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)) ^
          ((d - j) / 2)).leadingCoeff = 1 := hpow_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hpow_deg] at hlc
    have hC : MvPolynomial.finSuccEquiv ℝ n
        (C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j)) =
        Polynomial.C (C ((Polynomial.ultrasphericalPoly ℝ lam d).coeff j)) := by
      simp [MvPolynomial.finSuccEquiv_apply]
    suffices hcoeff :
        (Polynomial.X ^ j *
          (MvPolynomial.finSuccEquiv ℝ n (normSq (Fin (n + 1)) ℝ)) ^ ((d - j) / 2)).coeff d =
        1 by
      rw [hC, mul_assoc, Polynomial.coeff_C_mul, hcoeff, mul_one]
    nth_rw 2 [← Nat.sub_add_cancel hjd]
    rw [Polynomial.coeff_X_pow_mul, hcoeff_pow]
  · rw [coeff_ultrasphericalPoly_eq_zero_of_odd_sub hjd hev]
    simp

/-- Recursive index type for the Gegenbauer harmonic polynomial basis $\Phi_s^{k + 2}$
($n = k + 2 \ge 2$), encoding $0 \le m_k \le \cdots \le m_1 \le m_0 = s$ and
$1 \le \mu \le \min(2, m_k + 1)$. -/
inductive GegenbauerIndex : ℕ → ℕ → Type
  | zero (s : ℕ) (μ : Fin (min 2 (s + 1))) : GegenbauerIndex 0 s
  | succ {k s : ℕ} (m₁ : Fin (s + 1)) (rest : GegenbauerIndex k m₁.1) :
      GegenbauerIndex (k + 1) s

deriving instance DecidableEq for GegenbauerIndex

/-- Equivalence splitting `GegenbauerIndex 0 s` into `Fin (min 2 (s + 1))`. -/
def gegenbauerIndexZeroEquiv (s : ℕ) : GegenbauerIndex 0 s ≃ Fin (min 2 (s + 1)) where
  toFun | .zero _ μ => μ
  invFun μ := .zero s μ
  left_inv | .zero _ _ => rfl
  right_inv _ := rfl

/-- Equivalence splitting `GegenbauerIndex (k + 1) s` into
`Σ m₁ : Fin (s + 1), GegenbauerIndex k m₁`. -/
def gegenbauerIndexSuccEquiv (k s : ℕ) :
    GegenbauerIndex (k + 1) s ≃ Σ m₁ : Fin (s + 1), GegenbauerIndex k m₁.1 where
  toFun | .succ m₁ rest => ⟨m₁, rest⟩
  invFun p := .succ p.1 p.2
  left_inv | .succ _ _ => rfl
  right_inv _ := rfl

/-- Recursive finiteness instance for `GegenbauerIndex k s`. -/
instance instFintypeGegenbauerIndex : ∀ (k s : ℕ), Fintype (GegenbauerIndex k s)
  | 0, s => Fintype.ofEquiv _ (gegenbauerIndexZeroEquiv s).symm
  | k + 1, s =>
    let _ : ∀ m₁ : Fin (s + 1), Fintype (GegenbauerIndex k m₁.1) :=
      fun m₁ ↦ instFintypeGegenbauerIndex k m₁.1
    Fintype.ofEquiv _ (gegenbauerIndexSuccEquiv k s).symm

/-- The tuple $(m_0, m_1, \dots, m_k)$ attached to an index in `GegenbauerIndex k s`
($n = k + 2$). -/
def GegenbauerIndex.coeffTuple : {k s : ℕ} → GegenbauerIndex k s → Fin (k + 1) → ℕ
  | 0, s, .zero _ _ => fun _ ↦ s
  | _ + 1, s, .succ _ rest => Fin.cons s (GegenbauerIndex.coeffTuple rest)

/-- In dimension $2$, the unique coefficient tuple entry of `.zero s μ` equals `s`. -/
@[simp]
theorem GegenbauerIndex.coeffTuple_zero (s : ℕ) (μ : Fin (min 2 (s + 1))) (a : Fin 1) :
    (GegenbauerIndex.zero s μ).coeffTuple a = s := rfl

/-- The coefficient tuple of `.succ m₁ rest` prepends `s` to `rest.coeffTuple`. -/
@[simp]
theorem GegenbauerIndex.coeffTuple_succ {k s : ℕ} (m₁ : Fin (s + 1))
    (rest : GegenbauerIndex k m₁.1) :
    (GegenbauerIndex.succ m₁ rest).coeffTuple = Fin.cons s rest.coeffTuple := rfl

/-- The index $\mu \in \{1, 2\}$ selecting $h_1$ or $h_2$ at the base of `GegenbauerIndex k s`. -/
def GegenbauerIndex.muVal : {k s : ℕ} → GegenbauerIndex k s → ℕ
  | 0, _, .zero _ μ => μ.1 + 1
  | _ + 1, _, .succ _ rest => GegenbauerIndex.muVal rest

/-- Base case of `GegenbauerIndex.muVal` for `.zero s μ`. -/
@[simp]
theorem GegenbauerIndex.muVal_zero (s : ℕ) (μ : Fin (min 2 (s + 1))) :
    (GegenbauerIndex.zero s μ).muVal = μ.1 + 1 := rfl

/-- Inductive step of `GegenbauerIndex.muVal` for `.succ m₁ rest`. -/
@[simp]
theorem GegenbauerIndex.muVal_succ {k s : ℕ} (m₁ : Fin (s + 1))
    (rest : GegenbauerIndex k m₁.1) :
    (GegenbauerIndex.succ m₁ rest).muVal = rest.muVal := rfl

/-- The homogeneous harmonic polynomial $f_{m_0,\dots,m_{n-2},\mu} \in \Phi_s^{k + 2}$ indexed by
`ι : GegenbauerIndex k s` (in dimension $n = k + 2$). -/
noncomputable def gegenbauerPolyElem :
    {k s : ℕ} → GegenbauerIndex k s → MvPolynomial (Fin (k + 2)) ℝ
  | 0, s, .zero _ μ => if μ.1 = 0 then harm2Re s else harm2Im s
  | k + 1, s, .succ m₁ rest =>
      polyFactorG (k + 2) (s - m₁.1) ((m₁.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
        rename Fin.succ (gegenbauerPolyElem rest)

/-- Every element `gegenbauerPolyElem ι` belongs to `harmonicSubmodule (Fin (k + 2)) ℝ s`. -/
theorem gegenbauerPolyElem_mem_harmonicSubmodule :
    {k s : ℕ} → (ι : GegenbauerIndex k s) →
      gegenbauerPolyElem ι ∈ harmonicSubmodule (Fin (k + 2)) ℝ s
  | 0, s, .zero _ μ => by
    change (if μ.1 = 0 then harm2Re s else harm2Im s) ∈ harmonicSubmodule (Fin 2) ℝ s
    split_ifs
    · exact harm2Re_mem_harmonicSubmodule s
    · exact harm2Im_mem_harmonicSubmodule s
  | k + 1, s, .succ m₁ rest => by
    change polyFactorG (k + 2) (s - m₁.1) ((m₁.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
        rename Fin.succ (gegenbauerPolyElem rest) ∈ harmonicSubmodule (Fin (k + 3)) ℝ s
    have hsub := polyFactorG_mul_rename_harmonic (k + 1) m₁.1 (s - m₁.1)
      (gegenbauerPolyElem_mem_harmonicSubmodule rest)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp m₁.2)] at hsub

private lemma card_gegenbauerIndex_zero (s : ℕ) :
    Fintype.card (GegenbauerIndex 0 s) = min 2 (s + 1) := by
  rw [Fintype.card_congr (gegenbauerIndexZeroEquiv s), Fintype.card_fin]

private lemma card_gegenbauerIndex_succ (k s : ℕ) :
    Fintype.card (GegenbauerIndex (k + 1) s) =
      ∑ m₁ : Fin (s + 1), Fintype.card (GegenbauerIndex k m₁.1) := by
  rw [Fintype.card_congr (gegenbauerIndexSuccEquiv k s), Fintype.card_sigma]

/-- Cardinality of $\Phi_s^{k + 2}$ in difference-of-binomials form ($n = k + 2 \ge 2$):
$|\Phi_s^n| = \binom{n+s-1}{n-1} - \binom{n+s-3}{n-1} = \dim \mathrm{Harm}_s(\mathbb{R}^n)$. -/
theorem card_gegenbauerIndex_eq_choose_sub (k s : ℕ) :
    Fintype.card (GegenbauerIndex k s) =
      Nat.choose (k + 2 + s - 1) (k + 1) - Nat.choose (k + 2 + s - 3) (k + 1) := by
  induction k generalizing s with
  | zero =>
    rw [card_gegenbauerIndex_zero]
    rcases s with _ | s'
    · simp
    · have hmin : min 2 (s' + 1 + 1) = 2 := Nat.min_eq_left (by omega)
      have h1 : Nat.choose (0 + 2 + (s' + 1) - 1) (0 + 1) = s' + 2 := by
        rw [show 0 + 2 + (s' + 1) - 1 = s' + 2 by omega, Nat.choose_one_right]
      have h2 : Nat.choose (0 + 2 + (s' + 1) - 3) (0 + 1) = s' := by
        rw [show 0 + 2 + (s' + 1) - 3 = s' by omega, Nat.choose_one_right]
      omega
  | succ k ih =>
    rw [card_gegenbauerIndex_succ,
      Fin.sum_univ_eq_sum_range (fun i ↦ Fintype.card (GegenbauerIndex k i))]
    simp_rw [ih]
    have h1 : ∑ i ∈ Finset.range (s + 1), Nat.choose (k + 2 + i - 1) (k + 1) =
        Nat.choose (k + 1 + 2 + s - 1) (k + 1 + 1) := by
      have hhs := Nat.sum_range_add_choose s (k + 1)
      have hrew : ∑ m ∈ Finset.range (s + 1), (m + (k + 1)).choose (k + 1) =
          ∑ i ∈ Finset.range (s + 1), Nat.choose (k + 2 + i - 1) (k + 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; omega
      rw [← hrew, hhs]
      congr 1; omega
    have h2 : ∑ i ∈ Finset.range (s + 1), Nat.choose (k + 2 + i - 3) (k + 1) =
        Nat.choose (k + 1 + 2 + s - 3) (k + 1 + 1) := by
      rcases s with _ | s'
      · have ha : k + 2 + 0 - 3 = k - 1 := by omega
        have hb : k + 1 + 2 + 0 - 3 = k := by omega
        rw [Finset.sum_range_one, ha, hb,
          Nat.choose_eq_zero_of_lt (by omega : k - 1 < k + 1),
          Nat.choose_eq_zero_of_lt (by omega : k < k + 1 + 1)]
      · have h0 : k + 2 + 0 - 3 = k - 1 := by omega
        rw [Finset.sum_range_succ', h0,
          Nat.choose_eq_zero_of_lt (by omega : k - 1 < k + 1), add_zero]
        rcases s' with _ | s''
        · have ha : k + 2 + (0 + 1) - 3 = k := by omega
          have hb : k + 1 + 2 + (0 + 1) - 3 = k + 1 := by omega
          rw [Finset.sum_range_one, ha, hb,
            Nat.choose_eq_zero_of_lt (by omega : k < k + 1),
            Nat.choose_eq_zero_of_lt (by omega : k + 1 < k + 1 + 1)]
        · have h0' : k + 2 + (0 + 1) - 3 = k := by omega
          have htop : k + 1 + 2 + (s'' + 1 + 1) - 3 = s'' + (k + 1) + 1 := by omega
          have hidx : ∀ i : ℕ, k + 2 + (i + 1 + 1) - 3 = i + (k + 1) := fun i ↦ by omega
          rw [Finset.sum_range_succ', h0', htop,
            Nat.choose_eq_zero_of_lt (by omega : k < k + 1), add_zero]
          have hhs := Nat.sum_range_add_choose s'' (k + 1)
          have hrew : ∑ m ∈ Finset.range (s'' + 1), (m + (k + 1)).choose (k + 1) =
              ∑ i ∈ Finset.range (s'' + 1), Nat.choose (k + 2 + (i + 1 + 1) - 3) (k + 1) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hidx i]
          rw [← hrew, hhs]
    have hle : ∀ i ∈ Finset.range (s + 1),
        Nat.choose (k + 2 + i - 3) (k + 1) ≤ Nat.choose (k + 2 + i - 1) (k + 1) :=
      fun i _ ↦ Nat.choose_le_choose _ (by omega)
    rw [Finset.sum_tsub_distrib _ hle, h1, h2]

/-- Cardinality of $\Phi_s^{m + 3}$ in the two-term binomial form
($n = m + 3 \ge 3$): $|\Phi_s^n| = 2 \binom{n+s-3}{n-2} + \binom{n+s-3}{n-3}$. -/
theorem card_gegenbauerIndex_eq_two_mul_choose_add (m s : ℕ) :
    Fintype.card (GegenbauerIndex (m + 1) s) =
      2 * Nat.choose (m + s) (m + 1) + Nat.choose (m + s) m := by
  rw [card_gegenbauerIndex_eq_choose_sub (m + 1) s]
  have h1 : m + 1 + 2 + s - 1 = (m + s + 1) + 1 := by omega
  have h2 : m + 1 + 2 + s - 3 = m + s := by omega
  rw [h1, h2, Nat.choose_succ_succ (m + s + 1) (m + 1), Nat.choose_succ_succ (m + s) m,
    Nat.choose_succ_succ (m + s) (m + 1)]
  simp only [Nat.succ_eq_add_one]
  omega

/-- Cardinality of $\Phi_s^{k + 2}$ equals $\dim \mathrm{Harm}_s(\mathbb{R}^{k + 2})$. -/
theorem card_gegenbauerIndex_eq_finrank (k s : ℕ) :
    Fintype.card (GegenbauerIndex k s) =
      Module.finrank ℝ (harmonicSubmodule (Fin (k + 2)) ℝ s) := by
  rw [card_gegenbauerIndex_eq_choose_sub k s]
  rcases s with _ | _ | s'
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]
    have h1 : k + 2 + 0 - 1 = k + 1 := by omega
    have h0 : k + 2 + 0 - 3 = k - 1 := by omega
    rw [h1, h0, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : k - 1 < k + 1),
      Nat.sub_zero, Nat.multichoose_eq, Nat.add_zero, Nat.choose_zero_right]
  · rw [finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin]
    have h1 : k + 2 + 1 - 1 = k + 2 := by omega
    have h0 : k + 2 + 1 - 3 = k := by omega
    rw [h1, h0, Nat.choose_succ_self_right, Nat.choose_eq_zero_of_lt (by omega : k < k + 1),
      Nat.sub_zero, Nat.multichoose_eq, Nat.add_sub_cancel, Nat.choose_one_right]
  · rw [finrank_harmonicSubmodule_add_two s', Fintype.card_fin, Nat.multichoose_eq,
      Nat.multichoose_eq]
    have h1 : k + 2 + (s' + 1 + 1) - 1 = k + 2 + (s' + 2) - 1 := by omega
    have h2 : k + 2 + (s' + 1 + 1) - 3 = k + 2 + s' - 1 := by omega
    rw [h1, h2, Nat.choose_symm_of_eq_add (by omega : k + 2 + (s' + 2) - 1 = (k + 1) + (s' + 2)),
      Nat.choose_symm_of_eq_add (by omega : k + 2 + s' - 1 = (k + 1) + s')]

private lemma finSuccEquiv_polyFactorG_mul_rename_coeff (k d m : ℕ)
    (q : MvPolynomial (Fin (k + 2)) ℝ) :
    (MvPolynomial.finSuccEquiv ℝ (k + 2)
      (polyFactorG (k + 2) d ((m : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
        rename Fin.succ q)).coeff d =
      ((Polynomial.ultrasphericalPoly ℝ ((m : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) d).eval 1) • q := by
  rw [map_mul, finSuccEquiv_rename_succ, Polynomial.coeff_mul_C,
    finSuccEquiv_polyFactorG_coeff_self (k + 2) d ((m : ℝ) + ((k + 1 : ℕ) : ℝ) / 2),
    smul_eq_C_mul]

private lemma finSuccEquiv_polyFactorG_mul_rename_coeff_of_lt (k d r m : ℕ) (hdr : d < r)
    (q : MvPolynomial (Fin (k + 2)) ℝ) :
    (MvPolynomial.finSuccEquiv ℝ (k + 2)
      (polyFactorG (k + 2) d ((m : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
        rename Fin.succ q)).coeff r = 0 := by
  rw [map_mul, finSuccEquiv_rename_succ, Polynomial.coeff_mul_C,
    Polynomial.coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (finSuccEquiv_polyFactorG_natDegree_le (k + 2) d
        ((m : ℝ) + ((k + 1 : ℕ) : ℝ) / 2)) hdr),
    zero_mul]

/-- Linear independence of the Gegenbauer harmonic polynomial family $\Phi_s^{k + 2}$. -/
theorem gegenbauerPolyElem_linearIndependent :
    {k s : ℕ} → LinearIndependent ℝ (fun ι : GegenbauerIndex k s ↦ gegenbauerPolyElem ι)
  | 0, s => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rcases s with _ | s'
    · intro ι
      rcases ι with ⟨_, ⟨_ | m_val, hm_lt⟩⟩
      · let ι₀ : GegenbauerIndex 0 0 := .zero 0 ⟨0, by decide⟩
        have hι : GegenbauerIndex.zero 0 ⟨0, hm_lt⟩ = ι₀ := rfl
        rw [hι]
        have huniv : (Finset.univ : Finset (GegenbauerIndex 0 0)) = {ι₀} := by
          ext x
          rcases x with ⟨_, ⟨_ | v, hv⟩⟩
          · simp [ι₀]
          · omega
        rw [huniv, Finset.sum_singleton] at hc
        have hc0 : c ι₀ • (1 : MvPolynomial (Fin 2) ℝ) = 0 := by
          simpa [ι₀, gegenbauerPolyElem, harm2Re, harm2Pair] using hc
        exact (smul_eq_zero.mp hc0).resolve_right one_ne_zero
      · omega
    · have hmin : min 2 (s' + 2) = 2 := Nat.min_eq_left (by omega)
      let μ₀ : Fin (min 2 (s' + 2)) := ⟨0, by omega⟩
      let μ₁ : Fin (min 2 (s' + 2)) := ⟨1, by omega⟩
      have huniv : (Finset.univ : Finset (GegenbauerIndex 0 (s' + 1))) =
          {GegenbauerIndex.zero (s' + 1) μ₀, GegenbauerIndex.zero (s' + 1) μ₁} := by
        ext ι
        rcases ι with ⟨_, μ⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        have hlt : μ.1 < 2 := lt_of_lt_of_le μ.2 (Nat.min_le_left _ _)
        by_cases h0 : μ.1 = 0
        · left; exact congrArg (GegenbauerIndex.zero (s' + 1)) (Fin.ext h0)
        · right
          have h1 : μ.1 = 1 := by omega
          exact congrArg (GegenbauerIndex.zero (s' + 1)) (Fin.ext h1)
      have hne : GegenbauerIndex.zero (s' + 1) μ₀ ≠ GegenbauerIndex.zero (s' + 1) μ₁ := by
        intro h; injection h with _ hμ
        have hval := congrArg Fin.val hμ
        dsimp [μ₀, μ₁] at hval
        omega
      rw [huniv, Finset.sum_pair hne] at hc
      have hμ₀ : μ₀.1 = 0 := rfl
      have hμ₁ : μ₁.1 ≠ 0 := by dsimp [μ₁]; omega
      simp only [gegenbauerPolyElem, hμ₀, hμ₁, ↓reduceIte] at hc
      have hli := Fintype.linearIndependent_iff.mp (harm2_linearIndependent (by omega : 1 ≤ s' + 1))
        ![c (.zero (s' + 1) μ₀), c (.zero (s' + 1) μ₁)]
        (by simpa [Fin.sum_univ_two] using hc)
      intro ι
      rcases ι with ⟨_, μ⟩
      have hlt : μ.1 < 2 := lt_of_lt_of_le μ.2 (Nat.min_le_left _ _)
      by_cases h0 : μ.1 = 0
      · have hμ : μ = μ₀ := Fin.ext h0; rw [hμ]; simpa using hli 0
      · have h1 : μ.1 = 1 := by omega
        have hμ : μ = μ₁ := Fin.ext h1; rw [hμ]; simpa using hli 1
  | k + 1, s => by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    obtain ⟨R₁, hR₁⟩ :
        ∃ R₁ : Fin (s + 1) → MvPolynomial (Fin (k + 2)) ℝ,
          ∀ m', R₁ m' =
            ∑ rest : GegenbauerIndex k m'.1, c (.succ m' rest) • gegenbauerPolyElem rest :=
      ⟨_, fun _ ↦ rfl⟩
    have hsplit : ∑ m₁ : Fin (s + 1),
        polyFactorG (k + 2) (s - m₁.1) ((m₁.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
          rename Fin.succ (R₁ m₁) = 0 := by
      have heq : (∑ ι : GegenbauerIndex (k + 1) s, c ι • gegenbauerPolyElem ι) =
          ∑ m₁ : Fin (s + 1), ∑ rest : GegenbauerIndex k m₁.1,
            c (.succ m₁ rest) • gegenbauerPolyElem (.succ m₁ rest) := by
        rw [← Equiv.sum_comp (gegenbauerIndexSuccEquiv k s).symm, Fintype.sum_sigma]
        rfl
      rw [heq] at hc
      convert hc using 2 with m₁
      rw [hR₁ m₁, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun rest _ ↦ ?_
      simp [gegenbauerPolyElem, Algebra.smul_def, mul_left_comm]
    have hli_k : ∀ s',
        LinearIndependent ℝ (fun ι : GegenbauerIndex k s' ↦ gegenbauerPolyElem ι) :=
      fun s' ↦ gegenbauerPolyElem_linearIndependent (k := k) (s := s')
    have hzero : ∀ d ≤ s, ∀ m₁ : Fin (s + 1), m₁.1 ≤ d → R₁ m₁ = 0 := by
      intro d
      induction d with
      | zero =>
        intro _ m₁ hm₁
        rcases m₁ with ⟨_ | m_val, hm_lt⟩
        · have happ := congrArg (fun p ↦ (MvPolynomial.finSuccEquiv ℝ (k + 2) p).coeff s) hsplit
          rw [map_sum, poly_sum_coeff, map_zero, Polynomial.coeff_zero] at happ
          have hsingle : ∑ x ∈ (Finset.univ : Finset (Fin (s + 1))),
              (MvPolynomial.finSuccEquiv ℝ (k + 2)
                (polyFactorG (k + 2) (s - x.1) ((x.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
                  rename Fin.succ (R₁ x))).coeff s =
              (MvPolynomial.finSuccEquiv ℝ (k + 2)
                (polyFactorG (k + 2) (s - (⟨0, hm_lt⟩ : Fin (s + 1)).1)
                  (((⟨0, hm_lt⟩ : Fin (s + 1)).1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
                  rename Fin.succ (R₁ ⟨0, hm_lt⟩))).coeff s := by
            refine @Finset.sum_eq_single _ _ _ Finset.univ
              (fun x : Fin (s + 1) ↦ (MvPolynomial.finSuccEquiv ℝ (k + 2)
                (polyFactorG (k + 2) (s - x.1) ((x.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
                  rename Fin.succ (R₁ x))).coeff s)
              ⟨0, hm_lt⟩ (fun x _ hxne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
            have hxpos : 0 < x.1 := Nat.pos_of_ne_zero (fun h0 ↦ hxne (Fin.ext h0))
            exact finSuccEquiv_polyFactorG_mul_rename_coeff_of_lt k (s - x.1) s x.1 (by omega) _
          rw [hsingle] at happ
          simp only [Nat.sub_zero] at happ
          rw [finSuccEquiv_polyFactorG_mul_rename_coeff k s 0] at happ
          have hlam : -1 / 2 < ((0 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / 2 := by
            have : 0 < ((0 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / 2 := by positivity
            linarith
          have hpos :
              (Polynomial.ultrasphericalPoly ℝ
                (((0 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) s).eval 1 ≠ 0 :=
            (Polynomial.eval_one_ultrasphericalPoly_pos hlam s).ne'
          exact (smul_eq_zero.mp happ).resolve_left hpos
        · dsimp only at hm₁; omega
      | succ d ih =>
        intro hds m₁ hm₁
        rcases Nat.lt_or_eq_of_le hm₁ with hlt | heq
        · exact ih (by omega) m₁ (by omega)
        · rcases m₁ with ⟨m_val, hm_lt⟩
          dsimp only at heq
          subst m_val
          have happ :=
            congrArg (fun p ↦ (MvPolynomial.finSuccEquiv ℝ (k + 2) p).coeff (s - (d + 1)))
              hsplit
          rw [map_sum, poly_sum_coeff, map_zero, Polynomial.coeff_zero] at happ
          have hsingle : ∑ x ∈ (Finset.univ : Finset (Fin (s + 1))),
              (MvPolynomial.finSuccEquiv ℝ (k + 2)
                (polyFactorG (k + 2) (s - x.1) ((x.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
                  rename Fin.succ (R₁ x))).coeff (s - (d + 1)) =
              (MvPolynomial.finSuccEquiv ℝ (k + 2)
                (polyFactorG (k + 2) (s - (⟨d + 1, hm_lt⟩ : Fin (s + 1)).1)
                  (((⟨d + 1, hm_lt⟩ : Fin (s + 1)).1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
                  rename Fin.succ (R₁ ⟨d + 1, hm_lt⟩))).coeff (s - (d + 1)) := by
            refine @Finset.sum_eq_single _ _ _ Finset.univ
              (fun x : Fin (s + 1) ↦ (MvPolynomial.finSuccEquiv ℝ (k + 2)
                (polyFactorG (k + 2) (s - x.1) ((x.1 : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) *
                  rename Fin.succ (R₁ x))).coeff (s - (d + 1)))
              ⟨d + 1, hm_lt⟩ (fun x _ hxne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
            by_cases hxd : x.1 ≤ d
            · rw [ih (by omega) x hxd]; simp
            · have hxgt : d + 1 < x.1 := by
                have : x.1 ≠ d + 1 := fun h ↦ hxne (Fin.ext h)
                omega
              exact finSuccEquiv_polyFactorG_mul_rename_coeff_of_lt k (s - x.1) (s - (d + 1)) x.1
                (by omega) _
          rw [hsingle, finSuccEquiv_polyFactorG_mul_rename_coeff] at happ
          dsimp only at happ
          have hlam : -1 / 2 < ((d + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / 2 := by
            have : 0 < ((d + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / 2 := by positivity
            linarith
          have hpos : (Polynomial.ultrasphericalPoly ℝ
              (((d + 1 : ℕ) : ℝ) + ((k + 1 : ℕ) : ℝ) / 2) (s - (d + 1))).eval 1 ≠ 0 :=
            (Polynomial.eval_one_ultrasphericalPoly_pos hlam _).ne'
          exact (smul_eq_zero.mp happ).resolve_left hpos
    intro ι
    rcases ι with _ | ⟨m₁, rest⟩
    have h0 : ∑ r : GegenbauerIndex k m₁.1, c (.succ m₁ r) • gegenbauerPolyElem r = 0 := by
      rw [← hR₁ m₁]
      exact hzero s le_rfl m₁ (Nat.lt_succ_iff.mp m₁.2)
    exact Fintype.linearIndependent_iff.mp (hli_k m₁.1) _ h0 rest

/-- For $n = k + 2 \ge 2$, the Gegenbauer harmonic polynomials
$\Phi_s^n = \{ f_{m_0,\dots,m_k,\mu} \}$ form a vector space basis of
$\mathrm{Harm}_s(\mathbb{R}^{k + 2})$. -/
noncomputable def gegenbauerBasis (k s : ℕ) :
    Module.Basis (GegenbauerIndex k s) ℝ (harmonicSubmodule (Fin (k + 2)) ℝ s) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun ι ↦ ⟨gegenbauerPolyElem ι, gegenbauerPolyElem_mem_harmonicSubmodule ι⟩)
    ((LinearIndependent.of_comp (harmonicSubmodule (Fin (k + 2)) ℝ s).subtype)
      (gegenbauerPolyElem_linearIndependent (k := k) (s := s)))
    (card_gegenbauerIndex_eq_finrank k s)

/-- Evaluation of `gegenbauerBasis k s` at index `ι` yields `gegenbauerPolyElem ι`. -/
@[simp]
theorem coe_gegenbauerBasis_apply (k s : ℕ) (ι : GegenbauerIndex k s) :
    (gegenbauerBasis k s ι : MvPolynomial (Fin (k + 2)) ℝ) = gegenbauerPolyElem ι := by
  simp [gegenbauerBasis]

/-- Statement form of the Gegenbauer basis theorem: $\Phi_s^{k + 2}$ is linearly independent and
spans $\mathrm{Harm}_s(\mathbb{R}^{k + 2})$ for all $k, s \in \mathbb{N}$. -/
theorem prop_AABB (k s : ℕ) :
    LinearIndependent ℝ (fun ι : GegenbauerIndex k s ↦ gegenbauerPolyElem ι) ∧
      Submodule.span ℝ (Set.range (fun ι : GegenbauerIndex k s ↦ gegenbauerPolyElem ι)) =
        harmonicSubmodule (Fin (k + 2)) ℝ s := by
  refine ⟨gegenbauerPolyElem_linearIndependent, ?_⟩
  have hspan := (gegenbauerBasis k s).span_eq
  have hmap := congrArg (Submodule.map (harmonicSubmodule (Fin (k + 2)) ℝ s).subtype) hspan
  rw [Submodule.map_span, ← Set.range_comp] at hmap
  simpa [Function.comp_def] using hmap

end Papers.arxiv_2406_04023
