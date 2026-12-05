module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Legendre
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Algebra.Polynomial.Derivative

/-!
# Legendre Derivative Expansions, Parity-Chain Weights, and Endpoint Lower-Bound Engines

Develops, in Lean with standard axioms, the algebraic and analytic machinery for high-order
derivatives of classical and $L^2([-1, 1])$-orthonormal Legendre polynomials together with
Müller's derivative expansion, iterated parity-chain weights, endpoint derivative evaluations, and
the uniform and $L^2([-1, 1]^2)$ lower-bound engines used in minimal-radius optimality theorems.

## Main declarations

* Orthonormal Legendre basis and $L^2([-1, 1])$ / uniform properties:
  `Papers.arxiv_2407_03327.orthonormalLegendrePoly`,
  `Papers.arxiv_2407_03327.abs_eval_map_legendre_le_one`,
  `Papers.arxiv_2407_03327.abs_eval_orthonormalLegendrePoly_le`,
  `Papers.arxiv_2407_03327.integral_map_legendre_mul`,
  `Papers.arxiv_2407_03327.integral_orthonormalLegendrePoly_mul`,
  `Papers.arxiv_2407_03327.integral_sum_orthonormalLegendrePoly_sq`.
* Müller's first-derivative expansion and $r$-fold parity-chain expansion:
  `Papers.arxiv_2407_03327.derivative_legendre_eq_sum`,
  `Papers.arxiv_2407_03327.derivative_map_legendre_eq_sum`,
  `Papers.arxiv_2407_03327.derivative_orthonormalLegendrePoly`,
  `Papers.arxiv_2407_03327.chainFactor`,
  `Papers.arxiv_2407_03327.chainFactor2D`,
  `Papers.arxiv_2407_03327.iterate_derivative_orthonormalLegendrePoly`,
  `Papers.arxiv_2407_03327.chainFactor_le_pow`,
  `Papers.arxiv_2407_03327.chainFactor2D_le_pow`.
* Exact endpoint derivative evaluations and minimal-radius lower-bound engines:
  `Papers.arxiv_2407_03327.iterate_derivative_legendre_eval_one`,
  `Papers.arxiv_2407_03327.iterate_derivative_map_legendre_eval_one`,
  `Papers.arxiv_2407_03327.iterate_derivative_orthonormalLegendrePoly_self`,
  `Papers.arxiv_2407_03327.abs_iterate_derivative_orthonormalLegendrePoly_eval_le_one`,
  `Papers.arxiv_2407_03327.chainFactor_lower`,
  `Papers.arxiv_2407_03327.exists_finset_card_eq_disjoint_of_card_le`,
  `Papers.arxiv_2407_03327.uniform_lower_bound_product`,
  `Papers.arxiv_2407_03327.l2_lower_bound_product`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`):
  - Section 1 (p. 2): orthonormal Legendre system $\varphi_k$ on $[-1, 1]$.
  - Section 2, eq. (2.6): `derivative_legendre_eq_sum`,
    `derivative_map_legendre_eq_sum`, `derivative_orthonormalLegendrePoly`.
  - Section 2, eqs. (2.7)–(2.9): `chainFactor`, `chainFactor2D`,
    `iterate_derivative_orthonormalLegendrePoly`, `chainFactor_le_pow`, `chainFactor2D_le_pow`.
  - Section 4, eqs. (4.2)–(4.3) & Theorems 4.1 and 4.3:
    `iterate_derivative_orthonormalLegendrePoly_self`, `chainFactor_lower`,
    `exists_finset_card_eq_disjoint_of_card_le`, `uniform_lower_bound_product`,
    `l2_lower_bound_product`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory PaperLib PaperLib.Polynomial Polynomial
open scoped Nat

namespace Papers.arxiv_2407_03327

private lemma eval_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  simpa only [coe_evalRingHom] using map_sum (evalRingHom x) f s

/-! ### Section 1: Orthonormal Legendre Polynomials on `[-1, 1]`, Uniform Bounds, and $L^2$ Norms -/

/-- The `k`-th $L^2([-1, 1])$-orthonormal Legendre polynomial
$\varphi_k(X) = \sqrt{k + 1 / 2}\, P_k(X) \in \mathbb{R}[X]$. -/
def orthonormalLegendrePoly (k : ℕ) : ℝ[X] :=
  C (Real.sqrt ((k : ℝ) + 1 / 2)) * (Polynomial.legendre k).map (algebraMap ℚ ℝ)

/-- Definitional equation for `orthonormalLegendrePoly`. -/
theorem orthonormalLegendrePoly_def (k : ℕ) :
    orthonormalLegendrePoly k =
      C (Real.sqrt ((k : ℝ) + 1 / 2)) * (Polynomial.legendre k).map (algebraMap ℚ ℝ) := rfl

/-- Pointwise evaluation of `orthonormalLegendrePoly k` at `t : ℝ`. -/
@[simp, grind =]
theorem orthonormalLegendrePoly_eval (k : ℕ) (t : ℝ) :
    (orthonormalLegendrePoly k).eval t =
      Real.sqrt ((k : ℝ) + 1 / 2) * ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t := by
  rw [orthonormalLegendrePoly_def, eval_mul, eval_C]

/-- Evaluating `(Polynomial.legendre k).map (algebraMap ℚ ℝ)` agrees with `aeval` on `ℚ[X]`. -/
theorem eval_map_legendre_eq_aeval (k : ℕ) (t : ℝ) :
    ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t =
      Polynomial.aeval t (Polynomial.legendre k) := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]

/-- Endpoint evaluation `((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval 1 = 1`. -/
theorem eval_one_map_legendre (k : ℕ) :
    ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval 1 = 1 := by
  rw [eval_map_legendre_eq_aeval, Polynomial.aeval_one_legendre]

/-- Endpoint evaluation `((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval (-1) = (-1) ^ k`. -/
theorem eval_neg_one_map_legendre (k : ℕ) :
    ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval (-1) = (-1 : ℝ) ^ k := by
  rw [eval_map_legendre_eq_aeval, Polynomial.aeval_neg_one_legendre]

/-- Reflection parity `P_k(-t) = (-1)^k P_k(t)` for real-mapped Legendre polynomials. -/
theorem eval_neg_map_legendre (k : ℕ) (t : ℝ) :
    ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval (-t) =
      (-1 : ℝ) ^ k * ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t := by
  rw [eval_map_legendre_eq_aeval, eval_map_legendre_eq_aeval, Polynomial.aeval_neg_legendre]

/-- Endpoint evaluation of `orthonormalLegendrePoly k` at `1`. -/
@[grind =]
theorem eval_one_orthonormalLegendrePoly (k : ℕ) :
    (orthonormalLegendrePoly k).eval 1 = Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [orthonormalLegendrePoly_eval, eval_one_map_legendre, mul_one]

/-- Degree-$0$ orthonormal Legendre polynomial: $\varphi_0(X) = \sqrt{1 / 2}$. -/
@[simp, grind =]
theorem orthonormalLegendrePoly_zero :
    orthonormalLegendrePoly 0 = C (Real.sqrt (1 / 2 : ℝ)) := by
  simp [orthonormalLegendrePoly_def]

/-- Degree-$1$ orthonormal Legendre polynomial: $\varphi_1(X) = \sqrt{3 / 2}\, X$. -/
theorem orthonormalLegendrePoly_one :
    orthonormalLegendrePoly 1 = C (Real.sqrt (3 / 2 : ℝ)) * X := by
  rw [orthonormalLegendrePoly_def, Polynomial.legendre_one, Polynomial.map_X]; norm_num

/-- Natural degree of `orthonormalLegendrePoly k`. -/
@[simp]
theorem natDegree_orthonormalLegendrePoly (k : ℕ) :
    (orthonormalLegendrePoly k).natDegree = k := by
  have hpos : Real.sqrt ((k : ℝ) + 1 / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [orthonormalLegendrePoly_def, natDegree_C_mul hpos, Polynomial.natDegree_map_legendre]

/-- Iterated real derivative of polynomial evaluation agrees with evaluating `derivative^[r]`. -/
theorem iteratedDeriv_eval_poly (r : ℕ) (p : ℝ[X]) (t : ℝ) :
    iteratedDeriv r (fun s ↦ p.eval s) t = (derivative^[r] p).eval t := by
  induction r generalizing p t with
  | zero => simp [iteratedDeriv_zero]
  | succ r ih =>
    rw [iteratedDeriv_succ', show deriv (fun s ↦ p.eval s) = fun s ↦ (derivative p).eval s from
      funext fun s ↦ p.deriv, ih (derivative p) t, Function.iterate_succ_apply]

/-- Iterated derivative of `(Polynomial.legendre k).map (algebraMap ℚ ℝ)` commutes with `map`. -/
theorem iterate_derivative_map_legendre (r k : ℕ) :
    derivative^[r] ((Polynomial.legendre k).map (algebraMap ℚ ℝ)) =
      (derivative^[r] (Polynomial.legendre k)).map (algebraMap ℚ ℝ) := by
  rw [Polynomial.iterate_derivative_map]

private theorem map_legendre_ode_expanded (k : ℕ) :
    (1 - X ^ 2) * derivative^[2] ((Polynomial.legendre k).map (algebraMap ℚ ℝ)) -
      C (2 : ℝ) * X * derivative ((Polynomial.legendre k).map (algebraMap ℚ ℝ)) +
      C ((k : ℝ) * (k + 1)) * (Polynomial.legendre k).map (algebraMap ℚ ℝ) = 0 := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ))
    (Polynomial.one_sub_X_sq_mul_iterate_derivative_legendre k)
  simpa [Polynomial.iterate_derivative_map, Polynomial.derivative_map, map_ofNat] using h

private theorem map_legendre_ode_self_adjoint (k : ℕ) :
    derivative ((1 - X ^ 2) * derivative ((Polynomial.legendre k).map (algebraMap ℚ ℝ))) +
      C ((k : ℝ) * (k + 1)) * (Polynomial.legendre k).map (algebraMap ℚ ℝ) = 0 := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (Polynomial.legendre_ode k)
  simpa [Polynomial.derivative_map] using h

/-- Uniform bound $|P_k(t)| \le 1$ for all $t \in [-1, 1]$ via monotonicity of the Sturm–Liouville
energy $(1 - t^2) P_k'(t)^2 + k(k + 1) P_k(t)^2$. -/
theorem abs_eval_map_legendre_le_one (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t| ≤ 1 := by
  suffices hnn : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval s| ≤ 1 by
    rcases le_total 0 t with ht0 | ht0
    · exact hnn t ⟨ht0, ht.2⟩
    · have hneg := hnn (-t) ⟨by linarith, by linarith [ht.1]⟩
      rwa [eval_neg_map_legendre, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at hneg
  intro s hs; rcases eq_or_ne k 0 with rfl | hk0; · simp
  let P : ℝ[X] := (Polynomial.legendre k).map (algebraMap ℚ ℝ)
  let P' : ℝ[X] := derivative P
  let E : ℝ → ℝ := fun x ↦ (1 - x ^ 2) * (P'.eval x) ^ 2 + (k : ℝ) * (k + 1) * (P.eval x) ^ 2
  have hderiv (x : ℝ) : HasDerivAt E (2 * x * (P'.eval x) ^ 2) x := by
    refine (((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_pow 2 x)).congr_deriv
      (show (0 : ℝ) - 2 * x ^ (2 - 1) = -2 * x by ring)).mul ((P'.hasDerivAt x).pow 2)).add
      (((P.hasDerivAt x).pow 2).const_mul ((k : ℝ) * (k + 1)))).congr_deriv ?_
    have hode := congrArg (eval x) (map_legendre_ode_expanded k)
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_X, eval_C, eval_zero,
      Function.iterate_succ_apply', Function.iterate_zero, id_eq] at hode
    dsimp only [P, P'] at *; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, Pi.pow_apply]
    linear_combination 2 * (derivative ((Polynomial.legendre k).map (algebraMap ℚ ℝ))).eval x * hode
  have hEs : E s ≤ E 1 := monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hderiv x).deriv, interior_Icc] at *; have := hx.1; positivity)
    hs ⟨zero_le_one, le_rfl⟩ hs.2
  have hE1 : E 1 = (k : ℝ) * (k + 1) := by dsimp [E, P]; rw [eval_one_map_legendre]; ring
  have hterm : 0 ≤ (1 - s ^ 2) * (P'.eval s) ^ 2 :=
    mul_nonneg (by nlinarith [hs.1, hs.2]) (sq_nonneg _)
  have hk_pos : (0 : ℝ) < (k : ℝ) * (k + 1) :=
    mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk0)) (by positivity)
  exact abs_le_one_iff_mul_self_le_one.mpr (by rw [← sq]; nlinarith [hEs, hE1, hterm, hk_pos])

/-- Pointwise uniform bound $|\varphi_k(t)| \le \sqrt{k + 1 / 2}$ on $[-1, 1]$. -/
theorem abs_eval_orthonormalLegendrePoly_le (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(orthonormalLegendrePoly k).eval t| ≤ Real.sqrt ((k : ℝ) + 1 / 2) := by
  rw [orthonormalLegendrePoly_eval, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (abs_eval_map_legendre_le_one k ht)
    (Real.sqrt_nonneg _)).trans_eq (mul_one _)

private theorem sl_ibp_identity (k l : ℕ) :
    (k : ℝ) * (k + 1) *
      (∫ t in (-1 : ℝ)..1,
        ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t *
          ((Polynomial.legendre l).map (algebraMap ℚ ℝ)).eval t) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) *
        (derivative ((Polynomial.legendre k).map (algebraMap ℚ ℝ))).eval t *
        (derivative ((Polynomial.legendre l).map (algebraMap ℚ ℝ))).eval t := by
  let Pk : ℝ[X] := (Polynomial.legendre k).map (algebraMap ℚ ℝ)
  let Pl : ℝ[X] := (Polynomial.legendre l).map (algebraMap ℚ ℝ)
  let Qk : ℝ[X] := (1 - X ^ 2) * derivative Pk
  have h1 : IntervalIntegrable (fun t ↦ (derivative Qk).eval t * Pl.eval t) volume (-1) 1 :=
    ((derivative Qk).continuous.mul Pl.continuous).intervalIntegrable (-1) 1
  have h2 : IntervalIntegrable (fun t ↦ Qk.eval t * (derivative Pl).eval t) volume (-1) 1 :=
    (Qk.continuous.mul (derivative Pl).continuous).intervalIntegrable (-1) 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (f := fun t ↦ Qk.eval t * Pl.eval t)
    (f' := fun t ↦ (derivative Qk).eval t * Pl.eval t + Qk.eval t * (derivative Pl).eval t)
    (fun t _ ↦ (Qk.hasDerivAt t).fun_mul (Pl.hasDerivAt t)) (h1.add h2)
  have hQ1 : Qk.eval 1 = 0 := by simp [Qk]
  have hQm1 : Qk.eval (-1) = 0 := by simp [Qk]
  rw [intervalIntegral.integral_add h1 h2, hQ1, hQm1, zero_mul, zero_mul, sub_self] at hftc
  have hode : derivative Qk = -C ((k : ℝ) * (k + 1)) * Pk := by
    have h0 := map_legendre_ode_self_adjoint k; dsimp [Qk, Pk]; linear_combination h0
  have hterm1 : (∫ t in (-1 : ℝ)..1, (derivative Qk).eval t * Pl.eval t) =
      -((k : ℝ) * (k + 1)) * ∫ t in (-1 : ℝ)..1, Pk.eval t * Pl.eval t := by
    rw [show (fun t ↦ (derivative Qk).eval t * Pl.eval t) =
        fun t ↦ (-((k : ℝ) * (k + 1))) * (Pk.eval t * Pl.eval t) by
      ext t; rw [hode]; simp only [eval_mul, eval_neg, eval_C]; ring,
      intervalIntegral.integral_const_mul]
  have hterm2 : (∫ t in (-1 : ℝ)..1, Qk.eval t * (derivative Pl).eval t) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) * (derivative Pk).eval t * (derivative Pl).eval t := by
    congr 1; ext t; simp only [Qk, eval_mul, eval_sub, eval_one, eval_pow, eval_X]
  rw [hterm1, hterm2] at hftc; linarith

private theorem integral_map_legendre_mul_of_ne {k l : ℕ} (hkl : k ≠ l) :
    ∫ t in (-1 : ℝ)..1,
      ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t *
        ((Polynomial.legendre l).map (algebraMap ℚ ℝ)).eval t = 0 := by
  have hk := sl_ibp_identity k l
  have hl := sl_ibp_identity l k
  have hsymL : (∫ t in (-1 : ℝ)..1,
      ((Polynomial.legendre l).map (algebraMap ℚ ℝ)).eval t *
        ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t) =
      ∫ t in (-1 : ℝ)..1,
        ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t *
          ((Polynomial.legendre l).map (algebraMap ℚ ℝ)).eval t := by congr 1; ext t; ring
  have hsymR : (∫ t in (-1 : ℝ)..1, (1 - t ^ 2) *
      (derivative ((Polynomial.legendre l).map (algebraMap ℚ ℝ))).eval t *
      (derivative ((Polynomial.legendre k).map (algebraMap ℚ ℝ))).eval t) =
      ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) *
        (derivative ((Polynomial.legendre k).map (algebraMap ℚ ℝ))).eval t *
        (derivative ((Polynomial.legendre l).map (algebraMap ℚ ℝ))).eval t := by
    congr 1; ext t; ring
  rw [hsymL, hsymR] at hl
  have hdiff : (((k : ℝ) - l) * ((k : ℝ) + l + 1)) *
      (∫ t in (-1 : ℝ)..1,
        ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t *
          ((Polynomial.legendre l).map (algebraMap ℚ ℝ)).eval t) = 0 := by
    linear_combination hk - hl
  have hne1 : (k : ℝ) - l ≠ 0 := sub_ne_zero.mpr (Nat.cast_injective.ne hkl)
  exact (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hne1 (by positivity))

private theorem integral_map_legendre_sq (k : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      (((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t) ^ 2 = 2 / (2 * (k : ℝ) + 1) := by
  suffices hmul : ∀ n : ℕ, (2 * (n : ℝ) + 1) *
      (∫ t in (-1 : ℝ)..1,
        (((Polynomial.legendre n).map (algebraMap ℚ ℝ)).eval t) ^ 2) = 2 by
    exact eq_div_of_mul_eq (by positivity) (by rw [mul_comm]; exact hmul k)
  intro n; induction n with
  | zero => simp; norm_num
  | succ n ih =>
    let Pn : ℝ[X] := (Polynomial.legendre n).map (algebraMap ℚ ℝ)
    let Pn1 : ℝ[X] := (Polynomial.legendre (n + 1)).map (algebraMap ℚ ℝ)
    let Pn2 : ℝ[X] := (Polynomial.legendre (n + 2)).map (algebraMap ℚ ℝ)
    have hbonnet := Polynomial.map_legendre_mul_add_two (R := ℝ) n
    have hint1 : ((n : ℝ) + 1) * (∫ t in (-1 : ℝ)..1, (Pn.eval t) ^ 2) =
        (2 * (n : ℝ) + 3) * ∫ t in (-1 : ℝ)..1, t * Pn1.eval t * Pn.eval t := by
      have hpt : (fun t : ℝ ↦ ((n : ℝ) + 2) * (Pn2.eval t * Pn.eval t)) =
          fun t ↦ (2 * (n : ℝ) + 3) * (t * Pn1.eval t * Pn.eval t) -
            ((n : ℝ) + 1) * (Pn.eval t) ^ 2 := by
        ext t; have hev := congrArg (eval t) hbonnet
        simp only [eval_mul, eval_sub, eval_C, eval_X] at hev
        change ((n : ℝ) + 2) * (Pn2.eval t * Pn.eval t) =
          (2 * (n : ℝ) + 3) * (t * Pn1.eval t * Pn.eval t) - ((n : ℝ) + 1) * (Pn.eval t) ^ 2
        linear_combination Pn.eval t * hev
      have hint := congrArg (fun f : ℝ → ℝ ↦ ∫ t in (-1 : ℝ)..1, f t) hpt
      have hiA : IntervalIntegrable (fun t ↦ (2 * (n : ℝ) + 3) * (t * Pn1.eval t * Pn.eval t))
          volume (-1) 1 :=
        (continuous_const.mul ((continuous_id.mul Pn1.continuous).mul Pn.continuous))
          |>.intervalIntegrable (-1) 1
      have hiB : IntervalIntegrable (fun t ↦ ((n : ℝ) + 1) * (Pn.eval t) ^ 2) volume (-1) 1 :=
        (continuous_const.mul (Pn.continuous.pow 2)).intervalIntegrable (-1) 1
      rw [intervalIntegral.integral_const_mul,
        integral_map_legendre_mul_of_ne (by omega : n + 2 ≠ n), mul_zero,
        intervalIntegral.integral_sub hiA hiB, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hint
      linarith
    have hint2 : ((n : ℝ) + 1) * (∫ t in (-1 : ℝ)..1, (Pn1.eval t) ^ 2) =
        (2 * (n : ℝ) + 1) * ∫ t in (-1 : ℝ)..1, t * Pn1.eval t * Pn.eval t := by
      rcases n with _ | m
      · simp only [Nat.cast_zero, zero_add, mul_zero, one_mul, Pn, Pn1, Polynomial.legendre_zero,
          Polynomial.legendre_one, Polynomial.map_one, Polynomial.map_X, eval_one, eval_X]
        congr 1; ext t; ring
      · have hbm := Polynomial.map_legendre_mul_add_two (R := ℝ) m
        let Pm : ℝ[X] := (Polynomial.legendre m).map (algebraMap ℚ ℝ)
        have hpt : (fun t : ℝ ↦ ((m : ℝ) + 2) * (Pn1.eval t) ^ 2) =
            fun t ↦ (2 * (m : ℝ) + 3) * (t * Pn1.eval t * Pn.eval t) -
              ((m : ℝ) + 1) * (Pm.eval t * Pn1.eval t) := by
          ext t; have hev := congrArg (eval t) hbm
          simp only [eval_mul, eval_sub, eval_C, eval_X] at hev
          change ((m : ℝ) + 2) * (Pn1.eval t) ^ 2 =
            (2 * (m : ℝ) + 3) * (t * Pn1.eval t * Pn.eval t) -
              ((m : ℝ) + 1) * (Pm.eval t * Pn1.eval t)
          linear_combination Pn1.eval t * hev
        have hint := congrArg (fun f : ℝ → ℝ ↦ ∫ t in (-1 : ℝ)..1, f t) hpt
        have hiA : IntervalIntegrable (fun t ↦ (2 * (m : ℝ) + 3) * (t * Pn1.eval t * Pn.eval t))
            volume (-1) 1 :=
          (continuous_const.mul ((continuous_id.mul Pn1.continuous).mul Pn.continuous))
            |>.intervalIntegrable (-1) 1
        have hiB : IntervalIntegrable (fun t ↦ ((m : ℝ) + 1) * (Pm.eval t * Pn1.eval t))
            volume (-1) 1 :=
          (continuous_const.mul (Pm.continuous.mul Pn1.continuous)).intervalIntegrable (-1) 1
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hiA hiB,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          integral_map_legendre_mul_of_ne (by omega : m ≠ m + 1 + 1), mul_zero, sub_zero] at hint
        push_cast; linarith
    have hstep : ((n : ℝ) + 1) *
        ((2 * ((n + 1 : ℕ) : ℝ) + 1) * ∫ t in (-1 : ℝ)..1, (Pn1.eval t) ^ 2) =
        ((n : ℝ) + 1) * 2 := by
      push_cast
      linear_combination (2 * (n : ℝ) + 3) * hint2 - (2 * (n : ℝ) + 1) * hint1 + ((n : ℝ) + 1) * ih
    exact mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0) hstep

/-- $L^2([-1, 1])$ orthogonality and normalization of classical Legendre polynomials:
$\int_{-1}^1 P_k(t) P_l(t)\, dt = \frac{2}{2k + 1} \delta_{k, l}$. -/
theorem integral_map_legendre_mul (k l : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      ((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t *
        ((Polynomial.legendre l).map (algebraMap ℚ ℝ)).eval t =
      if k = l then 2 / (2 * (k : ℝ) + 1) else 0 := by
  split_ifs with hkl
  · subst hkl; simpa only [sq] using integral_map_legendre_sq k
  · exact integral_map_legendre_mul_of_ne hkl

/-- $L^2([-1, 1])$ orthonormality of `orthonormalLegendrePoly`:
$\int_{-1}^1 \varphi_k(t) \varphi_l(t)\, dt = \delta_{k, l}$. -/
theorem integral_orthonormalLegendrePoly_mul (k l : ℕ) :
    ∫ t in (-1 : ℝ)..1,
      (orthonormalLegendrePoly k).eval t * (orthonormalLegendrePoly l).eval t =
      if k = l then 1 else 0 := by
  rw [show (fun t : ℝ ↦ (orthonormalLegendrePoly k).eval t * (orthonormalLegendrePoly l).eval t) =
      fun t ↦ (Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2)) *
        (((Polynomial.legendre k).map (algebraMap ℚ ℝ)).eval t *
          ((Polynomial.legendre l).map (algebraMap ℚ ℝ)).eval t) by
    ext t; rw [orthonormalLegendrePoly_eval, orthonormalLegendrePoly_eval]; ring,
    intervalIntegral.integral_const_mul, integral_map_legendre_mul]
  split_ifs with hkl
  · subst hkl
    have hpos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    rw [Real.mul_self_sqrt (by positivity)]; field_simp [hpos.ne']
  · simp

/-- Parseval identity on $[-1, 1]$ for finite linear combinations of `orthonormalLegendrePoly`. -/
theorem integral_sum_orthonormalLegendrePoly_sq (F : Finset ℕ) (c : ℕ → ℝ) :
    ∫ t in (-1 : ℝ)..1, (∑ l ∈ F, c l * (orthonormalLegendrePoly l).eval t) ^ 2 =
      ∑ l ∈ F, (c l) ^ 2 := by
  have hsq : ∀ t : ℝ, (∑ l ∈ F, c l * (orthonormalLegendrePoly l).eval t) ^ 2 =
      ∑ l ∈ F, c l * ∑ m ∈ F, c m * ((orthonormalLegendrePoly l).eval t *
        (orthonormalLegendrePoly m).eval t) := by
    intro t; rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hsq]
  rw [intervalIntegral.integral_finsetSum fun l _ ↦ by
    have hc : Continuous fun t ↦ c l * ∑ m ∈ F, c m * ((orthonormalLegendrePoly l).eval t *
        (orthonormalLegendrePoly m).eval t) :=
      continuous_const.mul (continuous_finsetSum F fun m _ ↦
        continuous_const.mul ((orthonormalLegendrePoly l).continuous.mul
          (orthonormalLegendrePoly m).continuous))
    exact hc.intervalIntegrable (-1) 1]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum fun m _ ↦ by
      have hc : Continuous fun t ↦ c m * ((orthonormalLegendrePoly l).eval t *
          (orthonormalLegendrePoly m).eval t) :=
        continuous_const.mul ((orthonormalLegendrePoly l).continuous.mul
          (orthonormalLegendrePoly m).continuous)
      exact hc.intervalIntegrable (-1) 1]
  simp_rw [intervalIntegral.integral_const_mul, integral_orthonormalLegendrePoly_mul]
  rw [Finset.sum_eq_single l (fun m _ hml ↦ by simp [Ne.symm hml])
    (fun hnot ↦ absurd hl hnot)]
  simp [sq]

/-! ### Section 2: Müller's First-Derivative Expansion -/

/-- Unnormalized Müller derivative expansion in $\mathbb{Q}[X]$:
$P_k'(X) = \sum_{l < k,\, k + l \text{ odd}} (2l + 1) P_l(X)$. -/
theorem derivative_legendre_eq_sum (k : ℕ) :
    derivative (Polynomial.legendre k) =
      ∑ l ∈ (Finset.range k).filter (fun l ↦ Odd (k + l)),
        C (2 * (l : ℚ) + 1) * Polynomial.legendre l := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [Polynomial.legendre_one, derivative_X]
    have hflt : (Finset.range 1).filter (fun l ↦ Odd (1 + l)) = {0} := by decide
    rw [hflt, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add, C_1,
      Polynomial.legendre_zero, one_mul]
  | more n ih0 _ =>
    have hstep := Polynomial.derivative_legendre_add_two_sub_derivative_legendre n
    have hder : derivative (Polynomial.legendre (n + 2)) =
        derivative (Polynomial.legendre n) + C (2 * (n : ℚ) + 3) * Polynomial.legendre (n + 1) := by
      linear_combination hstep
    rw [hder, ih0, show n + 2 = n + 1 + 1 by rfl, Finset.range_add_one, Finset.filter_insert]
    have hodd1 : Odd (n + 1 + 1 + (n + 1)) := ⟨n + 1, by ring⟩
    rw [ite_eq_left hodd1, Finset.sum_insert
      (by simp only [Finset.mem_filter, Finset.mem_range]; omega),
      Finset.range_add_one, Finset.filter_insert]
    have hnodd : ¬ Odd (n + 1 + 1 + n) := by
      rw [Nat.not_odd_iff_even]; exact ⟨n + 1, by ring⟩
    rw [ite_eq_right hnodd]
    have hfilt : (Finset.range n).filter (fun l ↦ Odd (n + 1 + 1 + l)) =
        (Finset.range n).filter (fun l ↦ Odd (n + l)) := by
      refine Finset.filter_congr fun l _ ↦ ?_
      constructor <;> rintro ⟨m, hm⟩ <;> [exact ⟨m - 1, by omega⟩; exact ⟨m + 1, by omega⟩]
    rw [hfilt, add_comm, show (2 * ((n + 1 : ℕ) : ℚ) + 1) = 2 * (n : ℚ) + 3 by push_cast; ring]

/-- Unnormalized Müller derivative expansion in $\mathbb{R}[X]$. -/
theorem derivative_map_legendre_eq_sum (k : ℕ) :
    derivative ((Polynomial.legendre k).map (algebraMap ℚ ℝ)) =
      ∑ l ∈ (Finset.range k).filter (fun l ↦ Odd (k + l)),
        C (2 * (l : ℝ) + 1) * (Polynomial.legendre l).map (algebraMap ℚ ℝ) := by
  have h := congrArg (Polynomial.map (algebraMap ℚ ℝ)) (derivative_legendre_eq_sum k)
  simpa [Polynomial.derivative_map, Polynomial.map_sum, map_ofNat] using h

/-- Müller's orthonormal first-derivative expansion in $\mathbb{R}[X]$:
$\varphi_k'(X) = 2\sqrt{k + 1 / 2}
\sum_{l < k,\, k + l \text{ odd}} \sqrt{l + 1 / 2}\, \varphi_l(X)$. -/
theorem derivative_orthonormalLegendrePoly (k : ℕ) :
    derivative (orthonormalLegendrePoly k) =
      C (2 * Real.sqrt ((k : ℝ) + 1 / 2)) *
        ∑ l ∈ (Finset.range k).filter (fun l ↦ Odd (k + l)),
          C (Real.sqrt ((l : ℝ) + 1 / 2)) * orthonormalLegendrePoly l := by
  rw [orthonormalLegendrePoly_def, derivative_C_mul, derivative_map_legendre_eq_sum,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [orthonormalLegendrePoly_def, ← mul_assoc, ← C_mul, ← mul_assoc, ← C_mul,
    ← mul_assoc, ← C_mul]
  congr 1
  have hsq : Real.sqrt ((l : ℝ) + 1 / 2) ^ 2 = (l : ℝ) + 1 / 2 := Real.sq_sqrt (by positivity)
  rw [show C (Real.sqrt ((k : ℝ) + 1 / 2) * (2 * (l : ℝ) + 1)) =
      C (2 * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2)) by
    congr 1; linear_combination -2 * Real.sqrt ((k : ℝ) + 1 / 2) * hsq]

/-- Pointwise form of Müller's orthonormal first-derivative expansion. -/
theorem deriv_orthonormalLegendrePoly_eval (k : ℕ) (t : ℝ) :
    (derivative (orthonormalLegendrePoly k)).eval t =
      2 * Real.sqrt ((k : ℝ) + 1 / 2) *
        ∑ l ∈ (Finset.range k).filter (fun l ↦ Odd (k + l)),
          Real.sqrt ((l : ℝ) + 1 / 2) * (orthonormalLegendrePoly l).eval t := by
  rw [derivative_orthonormalLegendrePoly, eval_mul, eval_C, eval_sum_eq]
  congr 1; exact Finset.sum_congr rfl fun l _ ↦ by rw [eval_mul, eval_C]

/-! ### Section 3: Iterated Derivative Expansion, `chainFactor`, and Polynomial Upper Bounds -/

/-- One-dimensional parity-chain weight $b_r(l, k)$ arising from $r$-fold iteration of Müller's
Legendre derivative formula. -/
def chainFactor : ℕ → ℕ → ℕ → ℝ
  | 0, l, k => if l = k then 1 else 0
  | 1, l, k => if l < k ∧ Odd (k + l) then 1 else 0
  | r + 2, l, k =>
      ∑ m ∈ (Finset.range k).filter (fun m ↦ Odd (k + m)),
        ((m : ℝ) + 1 / 2) * chainFactor (r + 1) l m

/-- Definitional base case `chainFactor 0 l k`. -/
@[simp, grind =]
theorem chainFactor_zero (l k : ℕ) : chainFactor 0 l k = if l = k then 1 else 0 := rfl

/-- Definitional base case `chainFactor 1 l k`. -/
@[simp, grind =]
theorem chainFactor_one (l k : ℕ) : chainFactor 1 l k = if l < k ∧ Odd (k + l) then 1 else 0 := rfl

/-- Recurrence relation for `chainFactor (r + 1) l k` for every `1 ≤ r`. -/
theorem chainFactor_succ_of_pos {r : ℕ} (hr : 1 ≤ r) (l k : ℕ) :
    chainFactor (r + 1) l k =
      ∑ m ∈ (Finset.range k).filter (fun m ↦ Odd (k + m)),
        ((m : ℝ) + 1 / 2) * chainFactor r l m := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr; rfl

/-- Nonnegativity of `chainFactor r l k` for all `r l k : ℕ`. -/
theorem chainFactor_nonneg (r l k : ℕ) : 0 ≤ chainFactor r l k := by
  induction r generalizing k with
  | zero => rw [chainFactor_zero]; split_ifs <;> positivity
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [chainFactor_one]; split_ifs <;> positivity
    · rw [chainFactor_succ_of_pos (Nat.pos_of_ne_zero hr0)]
      exact Finset.sum_nonneg fun m _ ↦ mul_nonneg (by positivity) (ih m)

/-- Vanishing of `chainFactor r l k` below the support threshold `k < l + r`. -/
theorem chainFactor_eq_zero_of_lt {r l k : ℕ} (h : k < l + r) :
    chainFactor r l k = 0 := by
  induction r generalizing k with
  | zero => rw [chainFactor_zero, ite_eq_right (by omega)]
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [chainFactor_one, ite_eq_right (fun ⟨hlk, _⟩ ↦ by omega)]
    · rw [chainFactor_succ_of_pos (Nat.pos_of_ne_zero hr0)]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : m < k := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      rw [ih (by omega : m < l + r), mul_zero]

/-- Vanishing of `chainFactor r l k` when `k - l - r` does not have even parity. -/
theorem chainFactor_eq_zero_of_not_even {r l k : ℕ} (hle : l + r ≤ k)
    (hpar : ¬ Even (k - l - r)) : chainFactor r l k = 0 := by
  induction r generalizing k with
  | zero => rw [chainFactor_zero, ite_eq_right]; rintro rfl; exact hpar (by simp)
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [chainFactor_one, ite_eq_right]; rintro ⟨_, ⟨d, hd⟩⟩; exact hpar ⟨d - l, by omega⟩
    · rw [chainFactor_succ_of_pos (Nat.pos_of_ne_zero hr0)]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      obtain ⟨hmk_mem, ⟨d, hd⟩⟩ := Finset.mem_filter.mp hm
      have hmk : m < k := Finset.mem_range.mp hmk_mem
      rcases lt_or_ge m (l + r) with hlt | hge
      · rw [chainFactor_eq_zero_of_lt hlt, mul_zero]
      · have hnot : ¬ Even (m - l - r) := by
          rintro ⟨e, he⟩; exact hpar ⟨d - m + e, by omega⟩
        rw [ih hge hnot, mul_zero]

/-- Exact finite sum $\sum_{m = 0}^{K - 1} (m + 1 / 2) = K^2 / 2$. -/
theorem sum_range_add_half (K : ℕ) :
    ∑ m ∈ Finset.range K, ((m : ℝ) + 1 / 2) = (K : ℝ) ^ 2 / 2 := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Polynomial upper bound $b_r(l, k) \le k^{2(r - 1)}$ for all $r \ge 1$. -/
theorem chainFactor_le_pow {r : ℕ} (hr : 1 ≤ r) (l k : ℕ) :
    chainFactor r l k ≤ (k : ℝ) ^ (2 * (r - 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction d generalizing k with
  | zero =>
    simp only [zero_add, Nat.sub_self, mul_zero, pow_zero, chainFactor_one]
    split_ifs <;> norm_num
  | succ d ih =>
    rw [chainFactor_succ_of_pos (by omega : 1 ≤ d + 1)]
    have hsub : ∑ m ∈ (Finset.range k).filter (fun m ↦ Odd (k + m)),
        ((m : ℝ) + 1 / 2) * chainFactor (d + 1) l m ≤
        ∑ m ∈ Finset.range k, ((m : ℝ) + 1 / 2) * (k : ℝ) ^ (2 * d) :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ ↦
        mul_nonneg (by positivity) (chainFactor_nonneg _ _ _)).trans <|
      Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left
        ((by simpa using ih m : chainFactor (d + 1) l m ≤ (m : ℝ) ^ (2 * d)).trans
          (pow_le_pow_left₀ (by positivity)
            (Nat.cast_le.mpr (Nat.le_of_lt (Finset.mem_range.mp hm))) (2 * d)))
        (by positivity)
    rw [← Finset.sum_mul, sum_range_add_half] at hsub
    have hsq : ((k : ℝ) ^ 2 / 2) * (k : ℝ) ^ (2 * d) ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ (2 * d) :=
      mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (k : ℝ)]) (by positivity)
    refine hsub.trans (hsq.trans_eq ?_)
    rw [← pow_add, show 2 + 2 * d = 2 * (d + 1 + 1 - 1) by omega]

/-- Two-dimensional parity-chain weight $B^r_{k, j}(l, m) = b_r(l, k)\, b_r(m, j)$. -/
def chainFactor2D (r l m k j : ℕ) : ℝ := chainFactor r l k * chainFactor r m j

/-- Definitional unfolding of `chainFactor2D`. -/
theorem chainFactor2D_def (r l m k j : ℕ) :
    chainFactor2D r l m k j = chainFactor r l k * chainFactor r m j := rfl

/-- Nonnegativity of `chainFactor2D`. -/
theorem chainFactor2D_nonneg (r l m k j : ℕ) : 0 ≤ chainFactor2D r l m k j :=
  mul_nonneg (chainFactor_nonneg r l k) (chainFactor_nonneg r m j)

/-- Sharp product bound $B^r_{k, j}(l, m) \le (k j)^{2(r - 1)}$ for all $r \ge 1$. -/
theorem chainFactor2D_le_pow {r : ℕ} (hr : 1 ≤ r) (l m k j : ℕ) :
    chainFactor2D r l m k j ≤ ((k * j : ℕ) : ℝ) ^ (2 * (r - 1)) := by
  rw [chainFactor2D_def, Nat.cast_mul, mul_pow]
  exact mul_le_mul (chainFactor_le_pow hr l k) (chainFactor_le_pow hr m j)
    (chainFactor_nonneg r m j) (by positivity)

private lemma iterate_derivative_finset_sum {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → ℝ[X]) :
    derivative^[r] (∑ i ∈ s, f i) = ∑ i ∈ s, derivative^[r] (f i) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (Function.iterate_succ_apply' derivative r (f i)).symm

/-- Iterated orthonormal Legendre derivative expansion over `Finset.range k`:
for $r \ge 1$, $\varphi_k^{(r)}(X) =
\sum_{l = 0}^{k - 1} 2^r \sqrt{k + 1/2}\sqrt{l + 1/2}\, b_r(l, k)\, \varphi_l(X)$. -/
theorem iterate_derivative_orthonormalLegendrePoly_range {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    derivative^[r] (orthonormalLegendrePoly k) =
      ∑ l ∈ Finset.range k,
        C ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
          chainFactor r l k) * orthonormalLegendrePoly l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction d generalizing k with
  | zero =>
    simp only [zero_add, Function.iterate_one, pow_one, chainFactor_one]
    rw [derivative_orthonormalLegendrePoly, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l < k := Finset.mem_range.mp hl
    by_cases hodd : Odd (k + l)
    · rw [ite_eq_left hodd, ite_eq_left ⟨hlk, hodd⟩, mul_one, ← mul_assoc, ← C_mul, mul_assoc]
    · rw [ite_eq_right hodd, ite_eq_right (fun h ↦ hodd h.2), mul_zero, C_0, zero_mul]
  | succ d ih =>
    rw [show d + 1 + 1 = (d + 1) + 1 by rfl, Function.iterate_succ_apply,
      derivative_orthonormalLegendrePoly, Finset.mul_sum, iterate_derivative_finset_sum]
    have hexp : ∑ m ∈ (Finset.range k).filter (fun m ↦ Odd (k + m)),
        derivative^[d + 1]
          (C (2 * Real.sqrt ((k : ℝ) + 1 / 2)) *
            (C (Real.sqrt ((m : ℝ) + 1 / 2)) * orthonormalLegendrePoly m)) =
        ∑ m ∈ (Finset.range k).filter (fun m ↦ Odd (k + m)),
          ∑ l ∈ Finset.range k,
            C ((2 : ℝ) ^ (d + 1 + 1) * Real.sqrt ((k : ℝ) + 1 / 2) *
              Real.sqrt ((l : ℝ) + 1 / 2) *
              (((m : ℝ) + 1 / 2) * chainFactor (d + 1) l m)) * orthonormalLegendrePoly l := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≤ k := Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      rw [← mul_assoc, ← C_mul, iterate_derivative_C_mul, ih m, Finset.mul_sum]
      have hpad : ∑ l ∈ Finset.range m,
          C (2 * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2)) *
            (C ((2 : ℝ) ^ (d + 1) * Real.sqrt ((m : ℝ) + 1 / 2) *
              Real.sqrt ((l : ℝ) + 1 / 2) * chainFactor (d + 1) l m) *
              orthonormalLegendrePoly l) =
          ∑ l ∈ Finset.range k,
            C (2 * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2)) *
              (C ((2 : ℝ) ^ (d + 1) * Real.sqrt ((m : ℝ) + 1 / 2) *
                Real.sqrt ((l : ℝ) + 1 / 2) * chainFactor (d + 1) l m) *
                orthonormalLegendrePoly l) := by
        refine Finset.sum_subset (Finset.range_mono hmk) fun l _ hlm ↦ ?_
        have hml : m ≤ l := Nat.not_lt.mp (mt Finset.mem_range.mpr hlm)
        rw [chainFactor_eq_zero_of_lt (by omega : m < l + (d + 1)), mul_zero, C_0, zero_mul,
          mul_zero]
      rw [hpad]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← mul_assoc, ← C_mul]; congr 2
      have hsq : Real.sqrt ((m : ℝ) + 1 / 2) * Real.sqrt ((m : ℝ) + 1 / 2) = (m : ℝ) + 1 / 2 :=
        Real.mul_self_sqrt (by positivity)
      rw [pow_succ]
      linear_combination (2 : ℝ) ^ (d + 1) * 2 * Real.sqrt ((k : ℝ) + 1 / 2) *
        Real.sqrt ((l : ℝ) + 1 / 2) * chainFactor (d + 1) l m * hsq
    rw [hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [chainFactor_succ_of_pos (by omega : 1 ≤ d + 1), Finset.mul_sum, ← Finset.sum_mul,
      ← map_sum]

/-- Iterated orthonormal Legendre derivative expansion truncated to `Finset.range (k + 1 - r)`. -/
theorem iterate_derivative_orthonormalLegendrePoly {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    derivative^[r] (orthonormalLegendrePoly k) =
      ∑ l ∈ Finset.range (k + 1 - r),
        C ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
          chainFactor r l k) * orthonormalLegendrePoly l := by
  rw [iterate_derivative_orthonormalLegendrePoly_range hr k]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnot ↦ ?_
  have hlt : k < l + r := by
    have := Nat.not_lt.mp (mt Finset.mem_range.mpr hnot)
    have := Finset.mem_range.mp hl; omega
  rw [chainFactor_eq_zero_of_lt hlt, mul_zero, C_0, zero_mul]

/-! ### Section 4: Endpoint Derivative Evaluations and Minimal-Radius Lower-Bound Engines -/

private theorem iterate_derivative_X_sub_one_pow_eval_one (n d : ℕ) :
    (derivative^[n] ((X - 1 : ℚ[X]) ^ d)).eval 1 =
      if d = n then (n.factorial : ℚ) else 0 := by
  induction n generalizing d with
  | zero => rcases d with _ | d <;> simp
  | succ n ih =>
    rcases d with _ | d
    · simp [Function.iterate_succ_apply]
    · have hder : derivative ((X - 1 : ℚ[X]) ^ (d + 1)) =
          C ((d + 1 : ℕ) : ℚ) * (X - 1) ^ d := by
        rw [derivative_pow_succ, derivative_sub, derivative_X, derivative_one, sub_zero, mul_one,
          C_eq_natCast, Nat.cast_add, Nat.cast_one]
        simp only [map_add, map_natCast, map_one]
      rw [Function.iterate_succ_apply, hder, iterate_derivative_C_mul, eval_mul, eval_C, ih d]
      split_ifs with h1 h2
      · subst h1; rw [Nat.factorial_succ]; push_cast; ring
      · omega
      · omega
      · simp

/-- Exact endpoint formula for the $r$-th derivative of $P_k \in \mathbb{Q}[X]$ at $1$:
for $r \le k$, $P_k^{(r)}(1) = \frac{(k + r)!}{2^r\, r!\, (k - r)!}$. -/
theorem iterate_derivative_legendre_eval_one {r k : ℕ} (hrk : r ≤ k) :
    (derivative^[r] (Polynomial.legendre k)).eval 1 =
      ((k + r).factorial : ℚ) / (2 ^ r * (r.factorial : ℚ) * ((k - r).factorial : ℚ)) := by
  have hrod := congrArg (derivative^[r]) (Polynomial.rodrigues_legendre k)
  rw [iterate_derivative_C_mul, ← Function.iterate_add_apply, add_comm r k] at hrod
  have hexp : (X ^ 2 - 1 : ℚ[X]) ^ k =
      ∑ m ∈ Finset.range (k + 1),
        C ((k.choose m : ℚ) * 2 ^ (k - m)) * (X - 1) ^ (k + m) := by
    have hfac : (X ^ 2 - 1 : ℚ[X]) ^ k = (X - 1) ^ k * ((X - 1) + C 2) ^ k := by
      rw [← mul_pow]; congr 1; rw [C_ofNat]; ring
    rw [hfac, (Commute.all (X - 1 : ℚ[X]) (C 2)).add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← C_pow, ← C_eq_natCast]
    calc
      (X - 1 : ℚ[X]) ^ k * ((X - 1) ^ m * C (2 ^ (k - m) : ℚ) * C (k.choose m : ℚ))
        = (C (k.choose m : ℚ) * C (2 ^ (k - m) : ℚ)) * ((X - 1) ^ k * (X - 1) ^ m) := by ring
      _ = C ((k.choose m : ℚ) * 2 ^ (k - m)) * (X - 1) ^ (k + m) := by rw [← C_mul, ← pow_add]
  have hsum_der : derivative^[k + r] ((X ^ 2 - 1 : ℚ[X]) ^ k) =
      ∑ m ∈ Finset.range (k + 1),
        C ((k.choose m : ℚ) * 2 ^ (k - m)) * derivative^[k + r] ((X - 1 : ℚ[X]) ^ (k + m)) := by
    rw [hexp]
    induction (k + r) with
    | zero => simp
    | succ n ihn =>
      rw [Function.iterate_succ_apply', ihn, map_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [derivative_C_mul, ← Function.iterate_succ_apply' derivative n]
  have hev := congrArg (eval 1) (hrod.trans hsum_der)
  rw [eval_mul, eval_C, eval_sum_eq] at hev
  have hsingle : (∑ m ∈ Finset.range (k + 1),
      (C ((k.choose m : ℚ) * 2 ^ (k - m)) *
        derivative^[k + r] ((X - 1 : ℚ[X]) ^ (k + m))).eval 1) =
      (k.choose r : ℚ) * 2 ^ (k - r) * ((k + r).factorial : ℚ) := by
    rw [Finset.sum_eq_single r]
    · rw [eval_mul, eval_C, iterate_derivative_X_sub_one_pow_eval_one, ite_eq_left rfl]
    · intro m _ hmr
      rw [eval_mul, eval_C, iterate_derivative_X_sub_one_pow_eval_one,
        ite_eq_right (by omega), mul_zero]
    · intro hr_not; exact absurd (Finset.mem_range.mpr (by omega)) hr_not
  rw [hsingle] at hev
  have hchoose : (k.choose r : ℚ) * (r.factorial : ℚ) * ((k - r).factorial : ℚ) =
      (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hrk
  have h2k : (2 : ℚ) ^ k = 2 ^ r * 2 ^ (k - r) := by rw [← pow_add, Nat.add_sub_of_le hrk]
  apply eq_div_of_mul_eq (by positivity)
  apply mul_left_cancel₀ (by positivity : (2 : ℚ) ^ k * (k.factorial : ℚ) ≠ 0)
  calc
    2 ^ k * (k.factorial : ℚ) *
        ((derivative^[r] (Polynomial.legendre k)).eval 1 *
          (2 ^ r * (r.factorial : ℚ) * ((k - r).factorial : ℚ)))
      = (2 ^ k * (k.factorial : ℚ) * (derivative^[r] (Polynomial.legendre k)).eval 1) *
          (2 ^ r * (r.factorial : ℚ) * ((k - r).factorial : ℚ)) := by ring
    _ = (k.choose r : ℚ) * 2 ^ (k - r) * ((k + r).factorial : ℚ) *
          (2 ^ r * (r.factorial : ℚ) * ((k - r).factorial : ℚ)) := by rw [hev]
    _ = (2 ^ r * 2 ^ (k - r)) *
          ((k.choose r : ℚ) * (r.factorial : ℚ) * ((k - r).factorial : ℚ)) *
          ((k + r).factorial : ℚ) := by ring
    _ = 2 ^ k * (k.factorial : ℚ) * ((k + r).factorial : ℚ) := by rw [← h2k, hchoose]

/-- Exact endpoint formula for the $r$-th derivative of real-mapped $P_k$ at $1$. -/
theorem iterate_derivative_map_legendre_eval_one {r k : ℕ} (hrk : r ≤ k) :
    (derivative^[r] ((Polynomial.legendre k).map (algebraMap ℚ ℝ))).eval 1 =
      ((k + r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
  rw [iterate_derivative_map_legendre, ← map_one (algebraMap ℚ ℝ), Polynomial.eval_map_algebraMap]
  have h := congrArg (algebraMap ℚ ℝ) (iterate_derivative_legendre_eval_one hrk)
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using h

/-- Exact endpoint formula for $\varphi_k^{(r)}(1)$ ($r \le k$):
$\varphi_k^{(r)}(1) = \sqrt{k + 1 / 2}\, \frac{(k + r)!}{2^r\, r!\, (k - r)!}$. -/
theorem iterate_derivative_orthonormalLegendrePoly_eval_one {r k : ℕ} (hrk : r ≤ k) :
    (derivative^[r] (orthonormalLegendrePoly k)).eval 1 =
      Real.sqrt ((k : ℝ) + 1 / 2) * (((k + r).factorial : ℝ) /
        ((2 : ℝ) ^ r * (r.factorial : ℝ) * ((k - r).factorial : ℝ))) := by
  rw [orthonormalLegendrePoly_def, iterate_derivative_C_mul, eval_mul, eval_C,
    iterate_derivative_map_legendre_eval_one hrk]

/-- Constant polynomial identity for $\varphi_r^{(r)}$:
$\varphi_r^{(r)}(X) = \frac{\sqrt{r + 1/2}\, (2r)!}{2^r\, r!}$. -/
theorem iterate_derivative_orthonormalLegendrePoly_self (r : ℕ) :
    derivative^[r] (orthonormalLegendrePoly r) =
      C (Real.sqrt ((r : ℝ) + 1 / 2) * (((2 * r).factorial : ℝ) /
        ((2 : ℝ) ^ r * (r.factorial : ℝ)))) := by
  have hdeg : (derivative^[r] (orthonormalLegendrePoly r)).natDegree = 0 := by
    have hle := natDegree_iterate_derivative (orthonormalLegendrePoly r) r
    rw [natDegree_orthonormalLegendrePoly, Nat.sub_self] at hle
    exact Nat.eq_zero_of_le_zero hle
  have hconst : derivative^[r] (orthonormalLegendrePoly r) =
      C ((derivative^[r] (orthonormalLegendrePoly r)).eval 1) := by
    have heq := eq_C_of_natDegree_eq_zero hdeg
    have hev : (derivative^[r] (orthonormalLegendrePoly r)).eval 1 =
        (derivative^[r] (orthonormalLegendrePoly r)).coeff 0 := by
      conv_lhs => rw [heq, eval_C]
    rw [hev]; exact heq
  rw [hconst, iterate_derivative_orthonormalLegendrePoly_eval_one le_rfl, two_mul, Nat.sub_self,
    Nat.factorial_zero, Nat.cast_one, mul_one]

/-- Representation of $\varphi_r^{(r)}$ as a scalar multiple of $\varphi_0$:
$\varphi_r^{(r)}(X) = \frac{\sqrt{r + 1/2}}{2^{r - 1/2}} \frac{(2r)!}{r!}\, \varphi_0(X)$. -/
theorem iterate_derivative_orthonormalLegendrePoly_self_eq_mul_zero (r : ℕ) :
    derivative^[r] (orthonormalLegendrePoly r) =
      C ((Real.sqrt ((r : ℝ) + 1 / 2) / (2 : ℝ) ^ ((r : ℝ) - 1 / 2)) *
        (((2 * r).factorial : ℝ) / (r.factorial : ℝ))) * orthonormalLegendrePoly 0 := by
  rw [iterate_derivative_orthonormalLegendrePoly_self, orthonormalLegendrePoly_zero, ← C_mul]
  congr 1
  have hpow : (2 : ℝ) ^ ((r : ℝ) - 1 / 2) * Real.sqrt 2 = (2 : ℝ) ^ r := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel,
      Real.rpow_natCast]
  have hsq : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [hsq]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ ((r : ℝ) - 1 / 2) := Real.rpow_pos_of_pos (by norm_num) _
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hr_ne : (r.factorial : ℝ) ≠ 0 := by positivity
  rw [← hpow]
  field_simp [h2pos.ne', hsqrt2, hr_ne]

/-- Exact $L^2([-1, 1])$ squared norm of $\varphi_r^{(r)}$:
$\int_{-1}^1 (\varphi_r^{(r)}(\tau))^2\, d\tau =
\frac{2(r + 1/2)}{4^r} \frac{((2r)!)^2}{(r!)^2}$. -/
theorem integral_iterate_derivative_orthonormalLegendrePoly_self_sq (r : ℕ) :
    ∫ τ in (-1 : ℝ)..1, ((derivative^[r] (orthonormalLegendrePoly r)).eval τ) ^ 2 =
      (2 * ((r : ℝ) + 1 / 2) / (4 : ℝ) ^ r) *
        ((((2 * r).factorial : ℝ) ^ 2) / ((r.factorial : ℝ) ^ 2)) := by
  rw [iterate_derivative_orthonormalLegendrePoly_self]
  simp only [eval_C, intervalIntegral.integral_const, smul_eq_mul,
    show (1 : ℝ) - (-1 : ℝ) = 2 by ring]
  rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, mul_pow,
    show ((2 : ℝ) ^ r) ^ 2 = (4 : ℝ) ^ r by rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num]
  ring

/-- Every derivative $\varphi_k^{(r)}$ ($r \ge 1$) attains its uniform maximum over $[-1, 1]$ at
the right endpoint $t = 1$: $|\varphi_k^{(r)}(t)| \le \varphi_k^{(r)}(1)$. -/
theorem abs_iterate_derivative_orthonormalLegendrePoly_eval_le_one {r : ℕ} (hr : 1 ≤ r) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |(derivative^[r] (orthonormalLegendrePoly k)).eval t| ≤
      (derivative^[r] (orthonormalLegendrePoly k)).eval 1 := by
  rw [iterate_derivative_orthonormalLegendrePoly_range hr k, eval_sum_eq, eval_sum_eq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  rw [eval_mul, eval_C, eval_mul, eval_C, eval_one_orthonormalLegendrePoly, abs_mul]
  have hc_nn : 0 ≤ (2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
      chainFactor r l k := mul_nonneg (by positivity) (chainFactor_nonneg r l k)
  rw [abs_of_nonneg hc_nn]
  exact mul_le_mul_of_nonneg_left (abs_eval_orthonormalLegendrePoly_le l ht) hc_nn

/-- Pointwise lower bound on $\varphi_k^{(r)}(1)$ for $k \ge N + r$:
$\varphi_k^{(r)}(1) \ge \frac{N^{2r} \sqrt{N}}{2^r\, r!}$. -/
theorem iterate_derivative_orthonormalLegendrePoly_eval_one_ge {r N k : ℕ}
    (hNk : N + r ≤ k) :
    ((N : ℝ) ^ (2 * r) * Real.sqrt (N : ℝ)) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤
      (derivative^[r] (orthonormalLegendrePoly k)).eval 1 := by
  have hrk : r ≤ k := by omega
  rw [iterate_derivative_orthonormalLegendrePoly_eval_one hrk]
  have hfac_ge : (N : ℝ) ^ (2 * r) * ((k - r).factorial : ℝ) ≤ ((k + r).factorial : ℝ) := by
    have hnat : ∀ M : ℕ, N ^ M * (k - r).factorial ≤ (k - r + M).factorial := by
      intro M; induction M with
      | zero => simp
      | succ M ihM =>
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ', mul_assoc]
        exact Nat.mul_le_mul (by omega : N ≤ k - r + M + 1) ihM
    have hM := hnat (2 * r)
    rw [show k - r + 2 * r = k + r by omega] at hM
    exact_mod_cast hM
  have hsqrt_ge : Real.sqrt (N : ℝ) ≤ Real.sqrt ((k : ℝ) + 1 / 2) :=
    Real.sqrt_le_sqrt (by have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (by omega); linarith)
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ r * (r.factorial : ℝ) := by positivity
  have hkmr_pos : (0 : ℝ) < ((k - r).factorial : ℝ) := by positivity
  have hdiv_ge : (N : ℝ) ^ (2 * r) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤
      ((k + r).factorial : ℝ) /
        ((2 : ℝ) ^ r * (r.factorial : ℝ) * ((k - r).factorial : ℝ)) := by
    rw [div_le_div_iff₀ hden_pos (mul_pos hden_pos hkmr_pos)]; nlinarith
  calc
    ((N : ℝ) ^ (2 * r) * Real.sqrt (N : ℝ)) / ((2 : ℝ) ^ r * (r.factorial : ℝ))
      = Real.sqrt (N : ℝ) * ((N : ℝ) ^ (2 * r) / ((2 : ℝ) ^ r * (r.factorial : ℝ))) := by ring
    _ ≤ Real.sqrt ((k : ℝ) + 1 / 2) *
          (((k + r).factorial : ℝ) /
            ((2 : ℝ) ^ r * (r.factorial : ℝ) * ((k - r).factorial : ℝ))) :=
        mul_le_mul hsqrt_ge hdiv_ge (by positivity) (by positivity)

/-- Pigeonhole selection lemma: for any index set $\Omega \subseteq \mathbb{N}^2$ with
$|\Omega| \le N$, the interval $[N + r, 3N + r]$ contains a subset $S$ of cardinality $N$ such
that $(k, r) \notin \Omega$ for every $k \in S$. -/
theorem exists_finset_card_eq_disjoint_of_card_le (r N : ℕ) (Ω : Finset (ℕ × ℕ))
    (hΩ : Ω.card ≤ N) :
    ∃ S ⊆ Finset.Icc (N + r) (3 * N + r), S.card = N ∧ ∀ k ∈ S, (k, r) ∉ Ω := by
  classical
  let I : Finset ℕ := Finset.Icc (N + r) (3 * N + r)
  let B : Finset ℕ := I.filter (fun k ↦ (k, r) ∈ Ω)
  let A : Finset ℕ := I.filter (fun k ↦ (k, r) ∉ Ω)
  have hI_card : I.card = 2 * N + 1 := by simp [I, Nat.card_Icc]; omega
  have hpart : B.card + A.card = I.card :=
    Finset.card_filter_add_card_filter_not (s := I) (p := fun k ↦ (k, r) ∈ Ω)
  have hB_le : B.card ≤ Ω.card := by
    have hinj : Set.InjOn (fun k : ℕ ↦ (k, r)) B := fun x _ y _ hxy ↦ (Prod.mk.inj hxy).1
    have hsub : B.image (fun k ↦ (k, r)) ⊆ Ω := by
      intro p hp; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hk).2
    rw [← Finset.card_image_of_injOn hinj]; exact Finset.card_le_card hsub
  obtain ⟨S, hSA, hScard⟩ := Finset.exists_subset_card_eq (n := N) (s := A) (by omega)
  exact ⟨S, hSA.trans (Finset.filter_subset _ _), hScard,
    fun k hk ↦ (Finset.mem_filter.mp (hSA hk)).2⟩

/-- Exact uniform-norm lower bound product at $(1, 1)$ for any $N$-element subset
$S \subseteq [N + r, \infty)$:
$\varphi_r^{(r)}(1) \sum_{k \in S} \varphi_k^{(r)}(1) \ge
  \frac{\sqrt{r + 1/2}}{4^r} \frac{(2r)!}{(r!)^2} N^{2r + 1} \sqrt{N}$. -/
theorem uniform_lower_bound_product (r N : ℕ) {S : Finset ℕ} (hcard : S.card = N)
    (hS : ∀ k ∈ S, N + r ≤ k) :
    (Real.sqrt ((r : ℝ) + 1 / 2) / (4 : ℝ) ^ r) *
        (((2 * r).factorial : ℝ) / ((r.factorial : ℝ) ^ 2)) *
        ((N : ℝ) ^ (2 * r + 1) * Real.sqrt (N : ℝ)) ≤
      (derivative^[r] (orthonormalLegendrePoly r)).eval 1 *
        ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 := by
  have hsum : ((N : ℝ) ^ (2 * r + 1) * Real.sqrt (N : ℝ)) / ((2 : ℝ) ^ r * (r.factorial : ℝ)) ≤
      ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 := by
    calc
      ((N : ℝ) ^ (2 * r + 1) * Real.sqrt (N : ℝ)) / ((2 : ℝ) ^ r * (r.factorial : ℝ))
        = ∑ _k ∈ S, (((N : ℝ) ^ (2 * r) * Real.sqrt (N : ℝ)) /
            ((2 : ℝ) ^ r * (r.factorial : ℝ))) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, pow_succ']; ring
      _ ≤ ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 :=
            Finset.sum_le_sum fun k hk ↦
              iterate_derivative_orthonormalLegendrePoly_eval_one_ge (hS k hk)
  have hself : (derivative^[r] (orthonormalLegendrePoly r)).eval 1 =
      Real.sqrt ((r : ℝ) + 1 / 2) *
        (((2 * r).factorial : ℝ) / ((2 : ℝ) ^ r * (r.factorial : ℝ))) := by
    rw [iterate_derivative_orthonormalLegendrePoly_self, eval_C]
  rw [hself]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
  apply le_of_eq
  have h4 : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by rw [← mul_pow]; norm_num
  have hr_ne : (r.factorial : ℝ) ≠ 0 := by positivity
  have h2_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ r ≠ 0 := by positivity
  field_simp [hr_ne, h2_ne, h4_ne]; rw [← h4]; ring

private theorem pow_two_mul_succ_sub_le {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    ((j + 1 : ℝ) ^ (2 * r) - (j : ℝ) ^ (2 * r)) ≤
      (r : ℝ) * ((j : ℝ) ^ (2 * r - 1) + (j + 1 : ℝ) ^ (2 * r - 1)) := by
  let x : ℝ := j; let y : ℝ := j + 1
  have hgeom : y ^ (2 * r) - x ^ (2 * r) =
      ∑ m ∈ Finset.range (2 * r), y ^ m * x ^ (2 * r - 1 - m) := by
    simpa [y, x, sub_self] using (geom_sum₂_mul y x (2 * r)).symm
  have hrev : ∑ m ∈ Finset.range (2 * r), y ^ m * x ^ (2 * r - 1 - m) =
      ∑ m ∈ Finset.range (2 * r), y ^ (2 * r - 1 - m) * x ^ m := by
    rw [← Finset.sum_range_reflect (fun m ↦ y ^ m * x ^ (2 * r - 1 - m)) (2 * r)]
    exact Finset.sum_congr rfl fun m hm ↦ by
      have hm_lt : m < 2 * r := Finset.mem_range.mp hm
      rw [show 2 * r - 1 - (2 * r - 1 - m) = m by omega]
  have hpair : ∀ m ∈ Finset.range (2 * r),
      y ^ m * x ^ (2 * r - 1 - m) + y ^ (2 * r - 1 - m) * x ^ m ≤
        x ^ (2 * r - 1) + y ^ (2 * r - 1) := by
    intro m hm
    have hm_lt : m < 2 * r := Finset.mem_range.mp hm
    have hxy : 0 ≤ x ∧ x ≤ y := ⟨by positivity, by dsimp [x, y]; linarith⟩
    have hprod_nn : 0 ≤ (y ^ m - x ^ m) * (y ^ (2 * r - 1 - m) - x ^ (2 * r - 1 - m)) :=
      mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hxy.1 hxy.2 m))
        (sub_nonneg.mpr (pow_le_pow_left₀ hxy.1 hxy.2 (2 * r - 1 - m)))
    have hexp : m + (2 * r - 1 - m) = 2 * r - 1 := by omega
    have hxpow : x ^ (2 * r - 1) = x ^ m * x ^ (2 * r - 1 - m) := by rw [← pow_add, hexp]
    have hypow : y ^ (2 * r - 1) = y ^ m * y ^ (2 * r - 1 - m) := by rw [← pow_add, hexp]
    have hid : (x ^ (2 * r - 1) + y ^ (2 * r - 1)) -
        (y ^ m * x ^ (2 * r - 1 - m) + y ^ (2 * r - 1 - m) * x ^ m) =
        (y ^ m - x ^ m) * (y ^ (2 * r - 1 - m) - x ^ (2 * r - 1 - m)) := by
      rw [hxpow, hypow]; ring
    linarith
  have h2sum : 2 * (y ^ (2 * r) - x ^ (2 * r)) ≤
      (2 * r : ℕ) * (x ^ (2 * r - 1) + y ^ (2 * r - 1)) := by
    calc
      2 * (y ^ (2 * r) - x ^ (2 * r))
        = (∑ m ∈ Finset.range (2 * r), y ^ m * x ^ (2 * r - 1 - m)) +
            ∑ m ∈ Finset.range (2 * r), y ^ (2 * r - 1 - m) * x ^ m := by
            rw [← hrev, ← hgeom]; ring
      _ = ∑ m ∈ Finset.range (2 * r),
            (y ^ m * x ^ (2 * r - 1 - m) + y ^ (2 * r - 1 - m) * x ^ m) := by
            rw [Finset.sum_add_distrib]
      _ ≤ ∑ _m ∈ Finset.range (2 * r), (x ^ (2 * r - 1) + y ^ (2 * r - 1)) :=
            Finset.sum_le_sum hpair
      _ = (2 * r : ℕ) * (x ^ (2 * r - 1) + y ^ (2 * r - 1)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast at h2sum; dsimp only [x, y] at h2sum; linarith

/-- Sharp lower bound on `chainFactor` along admissible parity steps $k = l + r + 2d$:
$b_r(l, l + r + 2d) \ge \frac{(d + 1)^{2r - 2}}{(r - 1)!}$ for $r \ge 1$. -/
theorem chainFactor_lower {r : ℕ} (hr : 1 ≤ r) (l d : ℕ) :
    ((d + 1 : ℝ) ^ (2 * r - 2)) / ((r - 1).factorial : ℝ) ≤
      chainFactor r l (l + r + 2 * d) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction r' generalizing d with
  | zero =>
    simp only [zero_add, Nat.sub_self, mul_one, Nat.factorial_zero, Nat.cast_one, pow_zero,
      div_one, chainFactor_one]
    exact (ite_eq_left ⟨by omega, ⟨l + d, by ring⟩⟩).symm.le
  | succ r' ih =>
    let r := r' + 1
    have hr1 : 1 ≤ r := by omega
    rw [show r' + 1 + 1 = r + 1 by rfl, chainFactor_succ_of_pos hr1]
    let f : ℕ → ℕ := fun j ↦ l + r + 2 * j
    have hf_inj : Set.InjOn f (Finset.range (d + 1)) := fun i _ j _ hij ↦ by
      dsimp [f] at hij; omega
    have hf_sub : (Finset.range (d + 1)).image f ⊆
        (Finset.range (l + (r + 1) + 2 * d)).filter
          (fun m ↦ Odd (l + (r + 1) + 2 * d + m)) := by
      intro m hm; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by dsimp [f]; omega), ⟨l + r + d + j, by dsimp [f]; ring⟩⟩
    have hsum_ge : ∑ j ∈ Finset.range (d + 1),
        (((f j : ℝ) + 1 / 2) * chainFactor r l (f j)) ≤
        ∑ m ∈ (Finset.range (l + (r + 1) + 2 * d)).filter
          (fun m ↦ Odd (l + (r + 1) + 2 * d + m)),
          ((m : ℝ) + 1 / 2) * chainFactor r l m := by
      rw [← Finset.sum_image (f := fun m : ℕ ↦ ((m : ℝ) + 1 / 2) * chainFactor r l m) hf_inj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hf_sub fun m _ _ ↦
        mul_nonneg (by positivity) (chainFactor_nonneg _ _ _)
    have hterm_ge : ∀ j ∈ Finset.range (d + 1),
        (((j + 1 : ℝ) ^ (2 * r) - (j : ℝ) ^ (2 * r)) / (r.factorial : ℝ)) ≤
          ((f j : ℝ) + 1 / 2) * chainFactor r l (f j) := by
      intro j _
      have hj_pow : (j : ℝ) ^ (2 * r - 1) + (j + 1 : ℝ) ^ (2 * r - 1) ≤
          (2 * (j : ℝ) + 1) * (j + 1 : ℝ) ^ (2 * r - 2) := by
        have h1 : (j : ℝ) ^ (2 * r - 2) ≤ (j + 1 : ℝ) ^ (2 * r - 2) :=
          pow_le_pow_left₀ (by positivity) (by linarith) (2 * r - 2)
        have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (j : ℝ))
        have hexp1 : (j : ℝ) * (j : ℝ) ^ (2 * r - 2) = (j : ℝ) ^ (2 * r - 1) := by
          rw [← pow_succ', show 2 * r - 2 + 1 = 2 * r - 1 by omega]
        have hexp2 : (j + 1 : ℝ) * (j + 1 : ℝ) ^ (2 * r - 2) = (j + 1 : ℝ) ^ (2 * r - 1) := by
          rw [← pow_succ', show 2 * r - 2 + 1 = 2 * r - 1 by omega]
        linarith
      have hfj : 2 * (j : ℝ) + 1 ≤ (f j : ℝ) + 1 / 2 := by
        dsimp [f]; push_cast
        have : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr1
        have : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
        linarith
      have hrfac : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
        exact_mod_cast (Nat.mul_factorial_pred (by omega : r ≠ 0)).symm
      have hnum : (j + 1 : ℝ) ^ (2 * r) - (j : ℝ) ^ (2 * r) ≤
          (r : ℝ) * (((f j : ℝ) + 1 / 2) * (j + 1 : ℝ) ^ (2 * r - 2)) :=
        (pow_two_mul_succ_sub_le hr1 j).trans <|
          (mul_le_mul_of_nonneg_left hj_pow (by positivity)).trans <|
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfj (by positivity))
              (by positivity)
      calc
        ((j + 1 : ℝ) ^ (2 * r) - (j : ℝ) ^ (2 * r)) / (r.factorial : ℝ)
          ≤ ((r : ℝ) * (((f j : ℝ) + 1 / 2) * (j + 1 : ℝ) ^ (2 * r - 2))) /
              ((r : ℝ) * ((r - 1).factorial : ℝ)) := by
              rw [hrfac]; exact div_le_div_of_nonneg_right hnum (by positivity)
        _ = ((f j : ℝ) + 1 / 2) * (((j + 1 : ℝ) ^ (2 * r - 2)) / ((r - 1).factorial : ℝ)) := by
              have hr_ne : (r : ℝ) ≠ 0 := by positivity
              field_simp [hr_ne]
        _ ≤ ((f j : ℝ) + 1 / 2) * chainFactor r l (f j) :=
              mul_le_mul_of_nonneg_left (ih j) (by positivity)
    have htel : ∑ j ∈ Finset.range (d + 1),
        (((j + 1 : ℝ) ^ (2 * r) - (j : ℝ) ^ (2 * r)) / (r.factorial : ℝ)) =
        ((d + 1 : ℝ) ^ (2 * r)) / (r.factorial : ℝ) := by
      rw [← Finset.sum_div]
      have hsum_sub : ∑ j ∈ Finset.range (d + 1),
          (((j + 1 : ℕ) : ℝ) ^ (2 * r) - (j : ℝ) ^ (2 * r)) = ((d + 1 : ℕ) : ℝ) ^ (2 * r) := by
        rw [Finset.sum_range_sub (fun j : ℕ ↦ (j : ℝ) ^ (2 * r)) (d + 1), Nat.cast_zero,
          zero_pow (by omega : 2 * r ≠ 0), sub_zero]
      simpa using congrArg (· / (r.factorial : ℝ)) hsum_sub
    rw [show 2 * (r + 1) - 2 = 2 * r by omega, show r + 1 - 1 = r by omega, ← htel]
    exact (Finset.sum_le_sum hterm_ge).trans hsum_ge

private theorem sum_parity_add_half_ge {N p : ℕ} (hN : 1 ≤ N) (hp : p = 0 ∨ p = 1) :
    (N : ℝ) ^ 2 / 4 ≤
      ∑ l ∈ (Finset.range (N + 1)).filter (fun l ↦ l % 2 = p), ((l : ℝ) + 1 / 2) := by
  rcases hp with rfl | rfl
  · let K : ℕ := N / 2 + 1
    have h2K : N + 1 ≤ 2 * K := by omega
    have himg : (Finset.range (N + 1)).filter (fun l ↦ l % 2 = 0) =
        (Finset.range K).image (fun j ↦ 2 * j) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨l / 2, by omega, by omega⟩, by rintro ⟨j, _, rfl⟩; omega⟩
    rw [himg, Finset.sum_image (fun i _ j _ hij ↦ by omega)]
    have hsum : ∑ j ∈ Finset.range K, (((2 * j : ℕ) : ℝ) + 1 / 2) =
        (K : ℝ) * ((K : ℝ) - 1 / 2) := by
      induction K with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
    rw [hsum]
    have hK_ge : ((N : ℝ) + 1) / 2 ≤ (K : ℝ) := by
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((2 * K : ℕ) : ℝ) := Nat.cast_le.mpr h2K
      push_cast at hcast; linarith
    have hprod := mul_le_mul (by linarith : (N : ℝ) / 2 ≤ (K : ℝ))
      (by linarith : (N : ℝ) / 2 ≤ (K : ℝ) - 1 / 2) (by positivity) (by positivity)
    linarith
  · let K : ℕ := (N + 1) / 2
    have h2K : N ≤ 2 * K := by omega
    have himg : (Finset.range (N + 1)).filter (fun l ↦ l % 2 = 1) =
        (Finset.range K).image (fun j ↦ 2 * j + 1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨l / 2, by omega, by omega⟩, by rintro ⟨j, _, rfl⟩; omega⟩
    rw [himg, Finset.sum_image (fun i _ j _ hij ↦ by omega)]
    have hsum : ∑ j ∈ Finset.range K, (((2 * j + 1 : ℕ) : ℝ) + 1 / 2) =
        (K : ℝ) ^ 2 + (K : ℝ) / 2 := by
      induction K with
      | zero => simp
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; push_cast; ring
    rw [hsum]
    have hK_ge : (N : ℝ) / 2 ≤ (K : ℝ) := by
      have hcast : (N : ℝ) ≤ ((2 * K : ℕ) : ℝ) := Nat.cast_le.mpr h2K
      push_cast at hcast; linarith
    have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (N : ℝ) / 2) hK_ge 2
    have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    linarith

private theorem two_mul_sub_one_le_four_pow {r : ℕ} (hr : 1 ≤ r) :
    (2 * (r : ℝ) - 1) ≤ (4 : ℝ) ^ (r - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hr; clear hr
  induction d with
  | zero => norm_num
  | succ d ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [pow_succ]; have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    push_cast at ih ⊢; linarith

private theorem sum_succ_pow_ge_div (m M : ℕ) (hm : 1 ≤ m) :
    ((M : ℝ) ^ m) / (m : ℝ) ≤ ∑ i ∈ Finset.range M, ((i + 1 : ℝ) ^ (m - 1)) := by
  have hterm : ∀ i ∈ Finset.range M,
      (((i + 1 : ℝ) ^ m - (i : ℝ) ^ m) / (m : ℝ)) ≤ (i + 1 : ℝ) ^ (m - 1) := by
    intro i _
    have hgeom : (i + 1 : ℝ) ^ m - (i : ℝ) ^ m =
        ∑ a ∈ Finset.range m, (i + 1 : ℝ) ^ a * (i : ℝ) ^ (m - 1 - a) := by
      simpa [sub_self] using (geom_sum₂_mul (i + 1 : ℝ) (i : ℝ) m).symm
    have hle : (i + 1 : ℝ) ^ m - (i : ℝ) ^ m ≤ (m : ℝ) * (i + 1 : ℝ) ^ (m - 1) := by
      rw [hgeom]
      calc
        ∑ a ∈ Finset.range m, (i + 1 : ℝ) ^ a * (i : ℝ) ^ (m - 1 - a)
          ≤ ∑ _a ∈ Finset.range m, (i + 1 : ℝ) ^ (m - 1) := by
            refine Finset.sum_le_sum fun a ha ↦ ?_
            have ha_lt : a < m := Finset.mem_range.mp ha
            have hi : (i : ℝ) ^ (m - 1 - a) ≤ (i + 1 : ℝ) ^ (m - 1 - a) :=
              pow_le_pow_left₀ (by positivity) (by linarith) (m - 1 - a)
            exact (mul_le_mul_of_nonneg_left hi (by positivity)).trans_eq
              (by rw [← pow_add]; congr 1; omega)
        _ = (m : ℝ) * (i + 1 : ℝ) ^ (m - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < m)).mpr (hle.trans_eq (mul_comm _ _))
  have htel : ∑ i ∈ Finset.range M, (((i + 1 : ℝ) ^ m - (i : ℝ) ^ m) / (m : ℝ)) =
      ((M : ℝ) ^ m) / (m : ℝ) := by
    rw [← Finset.sum_div]
    have hsub : ∑ i ∈ Finset.range M, (((i + 1 : ℕ) : ℝ) ^ m - (i : ℝ) ^ m) = (M : ℝ) ^ m := by
      rw [Finset.sum_range_sub (fun i : ℕ ↦ (i : ℝ) ^ m) M, Nat.cast_zero,
        zero_pow (by omega : m ≠ 0), sub_zero]
    simpa using congrArg (· / (m : ℝ)) hsub
  rw [← htel]; exact Finset.sum_le_sum hterm

/-- Sharp $L^2([-1, 1])$ lower bound for sums of $N$ distinct $r$-th derivatives
$\sum_{k \in S} \varphi_k^{(r)}$ with $S \subseteq [N + r, \infty)$:
$\int_{-1}^1 \bigl(\sum_{k \in S} \varphi_k^{(r)}(t)\bigr)^2 dt \ge
  \frac{4^r}{4^{4r - 2}\, ((r - 1)!)^2}\, N^{4r + 1}$. -/
theorem integral_sum_iterate_derivative_orthonormalLegendrePoly_sq_ge
    {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) {S : Finset ℕ} (hcard : S.card = N)
    (hS : ∀ k ∈ S, N + r ≤ k) :
    ((4 : ℝ) ^ r / ((4 : ℝ) ^ (4 * r - 2) * (((r - 1).factorial : ℝ) ^ 2))) *
        (N : ℝ) ^ (4 * r + 1) ≤
      ∫ t in (-1 : ℝ)..1, (∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t) ^ 2 := by
  classical
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  let Kmax : ℕ := S.max' hne + 1
  have hswap : ∀ t : ℝ, ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t =
      ∑ l ∈ Finset.range Kmax,
        ((2 : ℝ) ^ r * Real.sqrt ((l : ℝ) + 1 / 2) *
          ∑ k ∈ S, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k) *
          (orthonormalLegendrePoly l).eval t := by
    intro t
    have hterm : ∀ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t =
        ∑ l ∈ Finset.range Kmax,
          ((2 : ℝ) ^ r * Real.sqrt ((k : ℝ) + 1 / 2) * Real.sqrt ((l : ℝ) + 1 / 2) *
            chainFactor r l k) * (orthonormalLegendrePoly l).eval t := by
      intro k hk
      rw [iterate_derivative_orthonormalLegendrePoly_range hr k, eval_sum_eq]
      have hk_le : k ≤ Kmax := Nat.le_succ_of_le (Finset.le_max' S k hk)
      refine (Finset.sum_congr rfl fun l _ ↦ by rw [eval_mul, eval_C]).trans ?_
      refine Finset.sum_subset (Finset.range_mono hk_le) fun l _ hnot ↦ ?_
      have hkl : k ≤ l := Nat.not_lt.mp (mt Finset.mem_range.mpr hnot)
      rw [chainFactor_eq_zero_of_lt (by omega : k < l + r), mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hswap]
  rw [integral_sum_orthonormalLegendrePoly_sq]
  have hNK : N + 1 ≤ Kmax := by
    obtain ⟨k₀, hk₀⟩ := hne
    have := hS k₀ hk₀; have := Finset.le_max' S k₀ hk₀; omega
  let S0 : Finset ℕ := S.filter (fun k ↦ (k - r) % 2 = 0)
  let S1 : Finset ℕ := S.filter (fun k ↦ (k - r) % 2 = 1)
  have hpart : S0.card + S1.card = N := by
    have h := Finset.card_filter_add_card_filter_not (s := S) (p := fun k ↦ (k - r) % 2 = 0)
    have h1 : S.filter (fun k ↦ ¬ (k - r) % 2 = 0) = S1 :=
      Finset.filter_congr fun k _ ↦ by omega
    rw [h1, hcard] at h; exact h
  obtain ⟨p, hp, Sp, hSp_sub, hSp_mod, hSp_card⟩ :
      ∃ (p : ℕ), (p = 0 ∨ p = 1) ∧ ∃ Sp ⊆ S,
        (∀ k ∈ Sp, (k - r) % 2 = p) ∧ N ≤ 2 * Sp.card := by
    rcases le_total S1.card S0.card with hle | hle
    · exact ⟨0, Or.inl rfl, S0, Finset.filter_subset _ _,
        fun k hk ↦ (Finset.mem_filter.mp hk).2, by omega⟩
    · exact ⟨1, Or.inr rfl, S1, Finset.filter_subset _ _,
        fun k hk ↦ (Finset.mem_filter.mp hk).2, by omega⟩
  let emb := Sp.orderEmbOfFin rfl
  have hemb_step : ∀ i : Fin Sp.card, N + r + 2 * i.val ≤ emb i := by
    intro ⟨i, hi⟩
    induction i with
    | zero => simpa using hS (emb ⟨0, hi⟩) (hSp_sub (Sp.orderEmbOfFin_mem rfl ⟨0, hi⟩))
    | succ i ihi =>
      have hi' : i < Sp.card := Nat.lt_of_succ_lt hi
      let a : ℕ := emb ⟨i, hi'⟩
      let b : ℕ := emb ⟨i + 1, hi⟩
      have hprev : N + r + 2 * i ≤ a := ihi hi'
      have hlt : a < b := emb.strictMono (Nat.lt_succ_self i)
      have hm1 : (a - r) % 2 = p := hSp_mod a (Sp.orderEmbOfFin_mem rfl ⟨i, hi'⟩)
      have hm2 : (b - r) % 2 = p := hSp_mod b (Sp.orderEmbOfFin_mem rfl ⟨i + 1, hi⟩)
      change N + r + 2 * (i + 1) ≤ b; omega
  let L : Finset ℕ := (Finset.range (N + 1)).filter (fun l ↦ l % 2 = p)
  have hL_sub : L ⊆ Finset.range Kmax :=
    (Finset.filter_subset _ _).trans (Finset.range_mono hNK)
  have hinner_ge : ∀ l ∈ L,
      Real.sqrt (N : ℝ) *
          ((((N : ℝ) / 2) ^ (2 * r - 1)) / ((2 * (r : ℝ) - 1) * ((r - 1).factorial : ℝ))) ≤
        ∑ k ∈ S, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k := by
    intro l hl
    obtain ⟨hl_lt, hl_mod⟩ := Finset.mem_filter.mp hl
    have hl_le : l ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl_lt)
    have hsub_sum : ∑ i : Fin Sp.card,
        Real.sqrt (N : ℝ) * (((i.val + 1 : ℝ) ^ (2 * r - 2)) / ((r - 1).factorial : ℝ)) ≤
        ∑ k ∈ Sp, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k := by
      have himg : Sp = Finset.univ.map emb.toEmbedding := by ext x; simp [emb]
      conv_rhs => rw [himg, Finset.sum_map]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      let ki : ℕ := emb i
      have hk_ge : N + r + 2 * i.val ≤ ki := hemb_step i
      have hk_mod : (ki - r) % 2 = p := hSp_mod ki (Sp.orderEmbOfFin_mem rfl i)
      let d : ℕ := (ki - l - r) / 2
      have hk_eq : ki = l + r + 2 * d := by omega
      have hid : i.val ≤ d := by omega
      have hcf : ((i.val + 1 : ℝ) ^ (2 * r - 2)) / ((r - 1).factorial : ℝ) ≤
          chainFactor r l ki := by
        rw [hk_eq]
        exact (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hid) (2 * r - 2))
          (by positivity)).trans (chainFactor_lower hr l d)
      have hsq : Real.sqrt (N : ℝ) ≤ Real.sqrt ((ki : ℝ) + 1 / 2) :=
        Real.sqrt_le_sqrt (by have : (N : ℝ) ≤ (ki : ℝ) := Nat.cast_le.mpr (by omega); linarith)
      exact mul_le_mul hsq hcf (by positivity) (by positivity)
    have hSp_to_S : ∑ k ∈ Sp, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k ≤
        ∑ k ∈ S, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k :=
      Finset.sum_le_sum_of_subset_of_nonneg hSp_sub fun k _ _ ↦
        mul_nonneg (by positivity) (chainFactor_nonneg r l k)
    have hfin_eq : (∑ i : Fin Sp.card,
        Real.sqrt (N : ℝ) * (((i.val + 1 : ℝ) ^ (2 * r - 2)) / ((r - 1).factorial : ℝ))) =
        (Real.sqrt (N : ℝ) / ((r - 1).factorial : ℝ)) *
          ∑ i ∈ Finset.range Sp.card, ((i + 1 : ℝ) ^ (2 * r - 2)) := by
      rw [Fin.sum_univ_eq_sum_range
        (fun i : ℕ ↦ Real.sqrt (N : ℝ) * (((i + 1 : ℝ) ^ (2 * r - 2)) /
          ((r - 1).factorial : ℝ))) Sp.card, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hpow_sum := sum_succ_pow_ge_div (2 * r - 1) Sp.card (by omega)
    have hSp_half : (N : ℝ) / 2 ≤ (Sp.card : ℝ) := by
      have : (N : ℝ) ≤ ((2 * Sp.card : ℕ) : ℝ) := Nat.cast_le.mpr hSp_card
      push_cast at this; linarith
    have hm_cast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [show 2 * r - 1 - 1 = 2 * r - 2 by omega, hm_cast] at hpow_sum
    have hbase : ((((N : ℝ) / 2) ^ (2 * r - 1)) / (2 * (r : ℝ) - 1)) ≤
        ∑ i ∈ Finset.range Sp.card, ((i + 1 : ℝ) ^ (2 * r - 2)) :=
      (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hSp_half (2 * r - 1))
        (by have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith)).trans hpow_sum
    refine le_trans ?_ (hsub_sum.trans hSp_to_S)
    rw [hfin_eq]
    have hmul_eq : Real.sqrt (N : ℝ) *
        ((((N : ℝ) / 2) ^ (2 * r - 1)) / ((2 * (r : ℝ) - 1) * ((r - 1).factorial : ℝ))) =
        (Real.sqrt (N : ℝ) / ((r - 1).factorial : ℝ)) *
          ((((N : ℝ) / 2) ^ (2 * r - 1)) / (2 * (r : ℝ) - 1)) := by
      have hr1_ne : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
      have h2r_ne : 2 * (r : ℝ) - 1 ≠ 0 := by
        have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr; linarith
      field_simp [hr1_ne, h2r_ne]
    rw [hmul_eq]; exact mul_le_mul_of_nonneg_left hbase (by positivity)
  let B : ℝ := Real.sqrt (N : ℝ) *
    ((((N : ℝ) / 2) ^ (2 * r - 1)) / ((2 * (r : ℝ) - 1) * ((r - 1).factorial : ℝ)))
  have hB_nn : 0 ≤ B := by
    dsimp [B]; have : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    exact mul_nonneg (by positivity)
      (div_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity)))
  have hsum_L : ∑ l ∈ L, ((4 : ℝ) ^ r * ((l : ℝ) + 1 / 2) * B ^ 2) ≤
      ∑ l ∈ Finset.range Kmax,
        ((2 : ℝ) ^ r * Real.sqrt ((l : ℝ) + 1 / 2) *
          ∑ k ∈ S, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k) ^ 2 := by
    refine (Finset.sum_le_sum fun l hl ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hL_sub fun l _ _ ↦ sq_nonneg _)
    have hsq_in : B ^ 2 ≤ (∑ k ∈ S, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k) ^ 2 :=
      pow_le_pow_left₀ hB_nn (hinner_ge l hl) 2
    have hfac_eq : ((2 : ℝ) ^ r * Real.sqrt ((l : ℝ) + 1 / 2)) ^ 2 =
        (4 : ℝ) ^ r * ((l : ℝ) + 1 / 2) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm r 2, pow_mul]; norm_num
    calc
      (4 : ℝ) ^ r * ((l : ℝ) + 1 / 2) * B ^ 2
        ≤ (4 : ℝ) ^ r * ((l : ℝ) + 1 / 2) *
            (∑ k ∈ S, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_in (by positivity)
      _ = ((2 : ℝ) ^ r * Real.sqrt ((l : ℝ) + 1 / 2) *
            ∑ k ∈ S, Real.sqrt ((k : ℝ) + 1 / 2) * chainFactor r l k) ^ 2 := by
          rw [mul_pow, hfac_eq]
  have hL_sum_ge := sum_parity_add_half_ge hN hp
  have hr_cast : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hB2_ge : ((N : ℝ) ^ (4 * r - 1)) /
      ((4 : ℝ) ^ (4 * r - 3) * (((r - 1).factorial : ℝ) ^ 2)) ≤ B ^ 2 := by
    dsimp [B]
    have hden_le : (2 * (r : ℝ) - 1) ^ 2 ≤ (4 : ℝ) ^ (2 * r - 2) :=
      (pow_le_pow_left₀ (by linarith) (two_mul_sub_one_le_four_pow hr) 2).trans_eq
        (by rw [← pow_mul]; congr 1; omega)
    have h2pow : ((2 : ℝ) ^ (2 * r - 1)) ^ 2 = (4 : ℝ) ^ (2 * r - 1) := by
      rw [← pow_mul, mul_comm _ 2, pow_mul]; norm_num
    have hNpow : (N : ℝ) * ((N : ℝ) ^ (2 * r - 1)) ^ 2 = (N : ℝ) ^ (4 * r - 1) := by
      rw [← pow_mul, ← pow_succ']; congr 1; omega
    have h4prod : (4 : ℝ) ^ (2 * r - 1) * (4 : ℝ) ^ (2 * r - 2) = (4 : ℝ) ^ (4 * r - 3) := by
      rw [← pow_add]; congr 1; omega
    have hrhs_eq : (Real.sqrt (N : ℝ) *
        ((((N : ℝ) / 2) ^ (2 * r - 1)) / ((2 * (r : ℝ) - 1) * ((r - 1).factorial : ℝ)))) ^ 2 =
        ((N : ℝ) ^ (4 * r - 1)) /
          (((4 : ℝ) ^ (2 * r - 1) * (2 * (r : ℝ) - 1) ^ 2) * (((r - 1).factorial : ℝ) ^ 2)) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, div_pow, div_pow, mul_pow, h2pow]
      have h1 : (4 : ℝ) ^ (2 * r - 1) ≠ 0 := by positivity
      have h2 : (2 * (r : ℝ) - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith)
      have h3 : ((r - 1).factorial : ℝ) ^ 2 ≠ 0 := by positivity
      field_simp [h1, h2, h3]; rw [← hNpow]
    rw [hrhs_eq]
    refine div_le_div_of_nonneg_left (by positivity)
      (mul_pos (mul_pos (by positivity) (pow_pos (by linarith) 2)) (by positivity)) ?_
    rw [← h4prod]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hden_le (by positivity)) (by positivity)
  refine le_trans ?_ hsum_L
  rw [show ∑ l ∈ L, ((4 : ℝ) ^ r * ((l : ℝ) + 1 / 2) * B ^ 2) =
      (4 : ℝ) ^ r * (∑ l ∈ L, ((l : ℝ) + 1 / 2)) * B ^ 2 by rw [Finset.mul_sum, Finset.sum_mul]]
  calc
    ((4 : ℝ) ^ r / ((4 : ℝ) ^ (4 * r - 2) * (((r - 1).factorial : ℝ) ^ 2))) *
        (N : ℝ) ^ (4 * r + 1)
      = (4 : ℝ) ^ r * ((N : ℝ) ^ 2 / 4) *
          (((N : ℝ) ^ (4 * r - 1)) /
            ((4 : ℝ) ^ (4 * r - 3) * (((r - 1).factorial : ℝ) ^ 2))) := by
          have hexpN : (N : ℝ) ^ 2 * (N : ℝ) ^ (4 * r - 1) = (N : ℝ) ^ (4 * r + 1) := by
            rw [← pow_add]; congr 1; omega
          have hexp4 : (4 : ℝ) * (4 : ℝ) ^ (4 * r - 3) = (4 : ℝ) ^ (4 * r - 2) := by
            rw [← pow_succ']; congr 1; omega
          have h1 : (4 : ℝ) ^ (4 * r - 3) ≠ 0 := by positivity
          have h2 : (4 : ℝ) ^ (4 * r - 2) ≠ 0 := by positivity
          have h3 : ((r - 1).factorial : ℝ) ^ 2 ≠ 0 := by positivity
          field_simp [h1, h2, h3]; rw [← hexpN, ← hexp4]; ring
    _ ≤ (4 : ℝ) ^ r * (∑ l ∈ L, ((l : ℝ) + 1 / 2)) * B ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hL_sum_ge (by positivity))
          hB2_ge (by positivity)
          (mul_nonneg (by positivity) ((by positivity : (0 : ℝ) ≤ (N : ℝ) ^ 2 / 4).trans hL_sum_ge))

/-- Combined 2D $L^2([-1, 1]^2)$ lower bound product for any $N$-element subset
$S \subseteq [N + r, \infty)$:
$\|\varphi_r^{(r)}\|_{L^2}^2 \cdot \|\sum_{k \in S} \varphi_k^{(r)}\|_{L^2}^2 \ge
  \frac{2 (r + 1/2) ((2r)!)^2 / (r!)^2}{4^{4r - 2} ((r - 1)!)^2}\, N^{4r + 1}$. -/
theorem l2_lower_bound_product {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) {S : Finset ℕ}
    (hcard : S.card = N) (hS : ∀ k ∈ S, N + r ≤ k) :
    ((2 * ((r : ℝ) + 1 / 2) * ((((2 * r).factorial : ℝ) ^ 2) / ((r.factorial : ℝ) ^ 2))) /
        ((4 : ℝ) ^ (4 * r - 2) * (((r - 1).factorial : ℝ) ^ 2))) *
        (N : ℝ) ^ (4 * r + 1) ≤
      (∫ τ in (-1 : ℝ)..1, ((derivative^[r] (orthonormalLegendrePoly r)).eval τ) ^ 2) *
        (∫ t in (-1 : ℝ)..1,
          (∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t) ^ 2) := by
  rw [integral_iterate_derivative_orthonormalLegendrePoly_self_sq]
  have hg := integral_sum_iterate_derivative_orthonormalLegendrePoly_sq_ge hr hN hcard hS
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by positivity))
  apply le_of_eq
  have h4 : (4 : ℝ) ^ r ≠ 0 := by positivity
  have h4b : (4 : ℝ) ^ (4 * r - 2) ≠ 0 := by positivity
  have hrf : ((r.factorial : ℝ) ^ 2) ≠ 0 := by positivity
  have hr1f : (((r - 1).factorial : ℝ) ^ 2) ≠ 0 := by positivity
  field_simp [h4, h4b, hrf, hr1f]

end Papers.arxiv_2407_03327
