module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michela Mancini, John A. Christian, "On the
   Intersection of Two Conics", arXiv:2403.08953, https://arxiv.org/abs/2403.08953v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.QuarticResolvent
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Closed-Form Quartic Formula (Ferrari--Cardano)

Formalization of Appendix B ("Solution to a quartic equation") of Mancini and Christian,
*On the Intersection of Two Conics*, `arXiv:2403.08953`, under standard Lean axioms.

## Main declarations

- `quarticP`, `quarticS`, `quarticR`, `quarticQParam`, `quarticSParam`: Appendix B parameters,
  `quarticQParam_eq_quarticI`, `quarticSParam_eq_neg_quarticJ`, `quarticPoly_comp_X_sub_C_quarter`.
- `eval_ferrariResolventCubic_cardano_eq_zero`,
  `toPoly_ferrariResolventCubic_eq_prod_cardano`, `quarticPoly_eq_C_mul_prod_of_ferrari_roots`:
  field-level Cardano--Ferrari identities ($\mathrm{char} \neq 2, 3$).
- `omega3`, `cardanoDelta0`, `ferrariResolventBranch`,
  `toPoly_ferrariResolventCubic_eq_prod_branches`, `ferrariResolventBranch_pairwise_ne`,
  `exists_ferrariResolventBranch_ne_zero`: complex three-branch resolvent cubic analysis.
- `ferrariResolventZ`, `ferrariQ`, `ferrariX1`--`ferrariX4`, `ferrariRoots`,
  `ferrariRoots_factorization`, `eval_eq_zero_iff_mem_ferrariRoots`: repaired complex solver.
- `printedFerrariDelta0`, `printedFerrariDelta0Rot`, `printedFerrariQ`, `printedFerrariX1`,
  `erratum_appendixB_neg_s_zero_q`, `erratum_appendixB_quadruple_root`,
  `erratum_appendixB_triple_root`: literal Appendix B expressions and degeneracy counterexamples.

## Source correspondence & errata

Corresponds to `template.tex`, Appendix B
(`\label{app:quarticsolution}`, lines 748--773), for `arXiv:2403.08953v1`:
1. **$q = 0, s \neq 0$ (lines 759--764)**: When $s + \sqrt{s^2 - 4 q^3} = 0$ (e.g., $q = 0$,
   $s < 0$), line 759 gives $\Delta_0 = 0$, rotation preserves $0$, and `q / Δ₀` divides by $0$
   (`erratum_appendixB_neg_s_zero_q`). Repair: pick the nonzero sign in $(s \pm \sqrt{s^2-4q^3})/2$.
2. **$q = s = 0$ (lines 759--760)**: Triple/quadruple roots give $\Delta_0 = 0$ and $0/0$ in
   `q / Δ₀` (`erratum_appendixB_triple_root`). Repair: take $z = -2 p / 3$ directly.
3. **Quadruple root $p = S = R = 0$ (lines 764, 769--773)**: All branches give $Q = 0$,
   causing `S / Q` division by zero (`erratum_appendixB_quadruple_root`). Repair: return $-b/(4a)$.
-/

@[expose] public section

namespace Papers.arxiv_2403_08953

open Polynomial

section QuarticParameters

/-- The quadratic depressed coefficient $p = (8 a c - 3 b^2) / (8 a^2)$ over a field $K$. -/
def quarticP {K : Type*} [Field K] (a b c : K) : K := (8 * a * c - 3 * b ^ 2) / (8 * a ^ 2)
/-- Definitional unfolding of `quarticP`. -/
lemma quarticP_def {K : Type*} [Field K] (a b c : K) :
    quarticP a b c = (8 * a * c - 3 * b ^ 2) / (8 * a ^ 2) := rfl
/-- The linear depressed coefficient $S = (8 a^2 d - 4 a b c + b^3) / (8 a^3)$ over $K$. -/
def quarticS {K : Type*} [Field K] (a b c d : K) : K :=
  (8 * a ^ 2 * d - 4 * a * b * c + b ^ 3) / (8 * a ^ 3)
/-- Definitional unfolding of `quarticS`. -/
lemma quarticS_def {K : Type*} [Field K] (a b c d : K) :
    quarticS a b c d = (8 * a ^ 2 * d - 4 * a * b * c + b ^ 3) / (8 * a ^ 3) := rfl
/-- The constant depressed coefficient
$R = (256 a^3 e - 64 a^2 b d + 16 a b^2 c - 3 b^4) / (256 a^4)$ over $K$. -/
def quarticR {K : Type*} [Field K] (a b c d e : K) : K :=
  (256 * a ^ 3 * e - 64 * a ^ 2 * b * d + 16 * a * b ^ 2 * c - 3 * b ^ 4) / (256 * a ^ 4)
/-- Definitional unfolding of `quarticR`. -/
lemma quarticR_def {K : Type*} [Field K] (a b c d e : K) : quarticR a b c d e =
    (256 * a ^ 3 * e - 64 * a ^ 2 * b * d + 16 * a * b ^ 2 * c - 3 * b ^ 4) / (256 * a ^ 4) := rfl
/-- The quartic invariant parameter $q = 12 a e - 3 b d + c^2$ over a ring $R$. -/
def quarticQParam {R : Type*} [Ring R] (a b c d e : R) : R := 12 * a * e - 3 * b * d + c ^ 2
/-- Definitional unfolding of `quarticQParam`. -/
lemma quarticQParam_def {R : Type*} [Ring R] (a b c d e : R) :
    quarticQParam a b c d e = 12 * a * e - 3 * b * d + c ^ 2 := rfl
/-- The quartic invariant parameter
$s = 27 a d^2 - 72 a c e + 27 b^2 e - 9 b c d + 2 c^3$ over a ring $R$. -/
def quarticSParam {R : Type*} [Ring R] (a b c d e : R) : R :=
  27 * a * d ^ 2 - 72 * a * c * e + 27 * b ^ 2 * e - 9 * b * c * d + 2 * c ^ 3
/-- Definitional unfolding of `quarticSParam`. -/
lemma quarticSParam_def {R : Type*} [Ring R] (a b c d e : R) : quarticSParam a b c d e =
    27 * a * d ^ 2 - 72 * a * c * e + 27 * b ^ 2 * e - 9 * b * c * d + 2 * c ^ 3 := rfl
/-- Over any ring $R$, `quarticQParam` equals `Polynomial.quarticI`. -/
theorem quarticQParam_eq_quarticI {R : Type*} [Ring R] (a b c d e : R) :
    quarticQParam a b c d e = quarticI a b c d e := by rw [quarticQParam_def, quarticI_def]
/-- Over any commutative ring $R$, `quarticSParam` equals `-Polynomial.quarticJ`. -/
theorem quarticSParam_eq_neg_quarticJ {R : Type*} [CommRing R] (a b c d e : R) :
    quarticSParam a b c d e = -quarticJ a b c d e := by rw [quarticSParam_def, quarticJ_def]; ring1
/-- Over any commutative ring $R$, $27 \Delta = 4 q^3 - s^2$. -/
theorem twenty_seven_mul_quarticDisc_eq_param {R : Type*} [CommRing R] (a b c d e : R) :
    27 * quarticDisc a b c d e =
      4 * quarticQParam a b c d e ^ 3 - quarticSParam a b c d e ^ 2 := by
  rw [quarticQParam_eq_quarticI, quarticSParam_eq_neg_quarticJ, neg_sq]
  exact twenty_seven_mul_quarticDisc a b c d e

section FieldParams

variable {K : Type*} [Field K] [NeZero (2 : K)]

private lemma two_ne_zero' : (2 : K) ≠ 0 := NeZero.ne (2 : K)
private lemma two_pow_ne_zero' {n : ℕ} {m : K} (hm : (2 : K) ^ n = m) : m ≠ 0 :=
  hm ▸ pow_ne_zero n two_ne_zero'

/-- Expressing `quarticP` in terms of the monic coefficients $b_3 = b/a$ and $b_2 = c/a$. -/
theorem quarticP_eq_monic {a : K} (ha : a ≠ 0) (b c : K) :
    quarticP a b c = c / a - 3 * (b / a) ^ 2 / 8 := by
  rw [quarticP_def]; field_simp [ha, two_pow_ne_zero' (by norm_num : (2 : K) ^ 3 = 8)]
/-- Expressing `quarticS` in terms of $b_3 = b/a$, $b_2 = c/a$, and $b_1 = d/a$. -/
theorem quarticS_eq_monic {a : K} (ha : a ≠ 0) (b c d : K) :
    quarticS a b c d = d / a - (b / a) * (c / a) / 2 + (b / a) ^ 3 / 8 := by
  rw [quarticS_def]
  field_simp [ha, two_ne_zero' (K := K), two_pow_ne_zero' (by norm_num : (2 : K) ^ 3 = 8)]; ring1
/-- Expressing `quarticR` in terms of $b_3 = b/a$, $b_2 = c/a$, $b_1 = d/a$, and $b_0 = e/a$. -/
theorem quarticR_eq_monic {a : K} (ha : a ≠ 0) (b c d e : K) :
    quarticR a b c d e =
      e / a - (b / a) * (d / a) / 4 + (b / a) ^ 2 * (c / a) / 16 - 3 * (b / a) ^ 4 / 256 := by
  rw [quarticR_def]; field_simp [ha, two_pow_ne_zero' (by norm_num : (2 : K) ^ 2 = 4),
    two_pow_ne_zero' (by norm_num : (2 : K) ^ 4 = 16),
    two_pow_ne_zero' (by norm_num : (2 : K) ^ 8 = 256)]; ring1
/-- Tschirnhaus depression of `Polynomial.quarticPoly a b c d e` via $X \mapsto X - b/(4a)$. -/
theorem quarticPoly_comp_X_sub_C_quarter {a : K} (ha : a ≠ 0) (b c d e : K) :
    (quarticPoly a b c d e).comp (X - C (b / (4 * a))) = C a * (X ^ 4 +
      C (quarticP a b c) * X ^ 2 + C (quarticS a b c d) * X + C (quarticR a b c d e)) := by
  have hmonic : quarticPoly a b c d e =
      C a * (X ^ 4 + C (b / a) * X ^ 3 + C (c / a) * X ^ 2 + C (d / a) * X + C (e / a)) := by
    rw [quarticPoly_def]; simp only [mul_add, ← mul_assoc, ← C_mul, mul_div_cancel₀ _ ha]
  have hshift : b / (4 * a) = (b / a) / 4 := by
    field_simp [ha, two_pow_ne_zero' (by norm_num : (2 : K) ^ 2 = 4)]
  rw [hmonic, mul_comp, C_comp, hshift, monic_quartic_comp_X_sub_C_quarter,
    quarticP_eq_monic ha, quarticS_eq_monic ha, quarticR_eq_monic ha]
/-- Reconstructing `Polynomial.quarticPoly a b c d e` by shifting $X \mapsto X + b/(4a)$. -/
theorem quarticPoly_eq_C_mul_depressed_comp {a : K} (ha : a ≠ 0) (b c d e : K) :
    quarticPoly a b c d e = C a * (X ^ 4 + C (quarticP a b c) * X ^ 2 +
      C (quarticS a b c d) * X + C (quarticR a b c d e)).comp (X + C (b / (4 * a))) := by
  have hc := congrArg (·.comp (X + C (b / (4 * a)))) (quarticPoly_comp_X_sub_C_quarter ha b c d e)
  rwa [comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right, comp_X, mul_comp, C_comp] at hc
/-- Expressing `quarticQParam` in terms of `quarticP` and `quarticR`. -/
theorem quarticQParam_eq_depressed {a : K} (ha : a ≠ 0) (b c d e : K) :
    quarticQParam a b c d e = a ^ 2 * (12 * quarticR a b c d e + quarticP a b c ^ 2) := by
  rw [quarticQParam_def, quarticR_def, quarticP_def]; field_simp [ha,
    two_pow_ne_zero' (by norm_num : (2 : K) ^ 3 = 8),
    two_pow_ne_zero' (by norm_num : (2 : K) ^ 8 = 256)]; ring1
/-- Expressing `quarticSParam` in terms of `quarticP`, `quarticS`, and `quarticR`. -/
theorem quarticSParam_eq_depressed {a : K} (ha : a ≠ 0) (b c d e : K) :
    quarticSParam a b c d e = a ^ 3 * (2 * quarticP a b c ^ 3 -
      72 * quarticP a b c * quarticR a b c d e + 27 * quarticS a b c d ^ 2) := by
  rw [quarticSParam_def, quarticP_def, quarticS_def, quarticR_def]; field_simp [ha,
    two_pow_ne_zero' (by norm_num : (2 : K) ^ 3 = 8),
    two_pow_ne_zero' (by norm_num : (2 : K) ^ 8 = 256)]; ring1
/-- Expressing `quarticDisc` in terms of the depressed quartic discriminant. -/
theorem quarticDisc_eq_a_pow_six_mul_depressed {a : K} (ha : a ≠ 0) (b c d e : K) :
    quarticDisc a b c d e =
      a ^ 6 * quarticDisc 1 0 (quarticP a b c) (quarticS a b c d) (quarticR a b c d e) := by
  have hcomp : quarticPoly a b c d e = C a * (quarticPoly 1 0 (quarticP a b c) (quarticS a b c d)
      (quarticR a b c d e)).comp (X + C (b / (4 * a))) := by
    simpa [quarticPoly_def] using quarticPoly_eq_C_mul_depressed_comp ha b c d e
  have hdeg := natDegree_quarticPoly_le (1 : K) 0 (quarticP a b c) (quarticS a b c d)
    (quarticR a b c d e)
  rw [← quarticPolyDisc_quarticPoly, hcomp, quarticPolyDisc_C_mul,
    quarticPolyDisc_comp_X_add_C hdeg, quarticPolyDisc_quarticPoly]

end FieldParams

end QuarticParameters

section AlgebraicFerrari

variable {K : Type*} [Field K]

private lemma three_ne_zero' [NeZero (3 : K)] : (3 : K) ≠ 0 := NeZero.ne (3 : K)
private lemma twenty_seven_ne_zero' [NeZero (3 : K)] : (27 : K) ≠ 0 := by
  have h : (3 : K) ^ 3 ≠ 0 := pow_ne_zero 3 three_ne_zero'; norm_num at h; exact h
private lemma eq_zero_of_sq_eq_zero' {x : K} (h : x ^ 2 = 0) : x = 0 :=
  (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp h

/-- If $a \neq 0$, $\mathrm{char}(K) \neq 2, 3$, and $p = q = 0$, then $R = 0$. -/
theorem quarticR_eq_zero_of_quarticQParam_eq_zero [NeZero (2 : K)] [NeZero (3 : K)]
    {a : K} (ha : a ≠ 0) {b c d e : K} (hp : quarticP a b c = 0)
    (hq : quarticQParam a b c d e = 0) : quarticR a b c d e = 0 := by
  have hq' := quarticQParam_eq_depressed ha b c d e; rw [hq, hp] at hq'
  have h4 := two_pow_ne_zero' (by norm_num : (2 : K) ^ 2 = 4)
  have h12 : (12 : K) * a ^ 2 ≠ 0 := by
    rw [show (12 : K) = 4 * 3 by norm_num]
    exact mul_ne_zero (mul_ne_zero h4 (three_ne_zero' (K := K))) (pow_ne_zero 2 ha)
  apply mul_left_cancel₀ h12; linear_combination -hq'
/-- If $a \neq 0$, $\mathrm{char}(K) \neq 2, 3$, and $p = q = s = 0$, then $S = 0$ and $R = 0$. -/
theorem quarticS_eq_zero_of_params_eq_zero [NeZero (2 : K)] [NeZero (3 : K)]
    {a : K} (ha : a ≠ 0) {b c d e : K} (hp : quarticP a b c = 0)
    (hq : quarticQParam a b c d e = 0) (hs : quarticSParam a b c d e = 0) :
    quarticS a b c d = 0 ∧ quarticR a b c d e = 0 := by
  have hr := quarticR_eq_zero_of_quarticQParam_eq_zero ha hp hq
  have hs' := quarticSParam_eq_depressed ha b c d e; rw [hs, hp, hr] at hs'
  have h27 := mul_ne_zero (twenty_seven_ne_zero' (K := K)) (pow_ne_zero 3 ha)
  exact ⟨eq_zero_of_sq_eq_zero' (mul_left_cancel₀ h27 (by linear_combination -hs')), hr⟩
/-- Polynomial identity relating $W^3 - 3 q W - s$ under $W = 3 a X + 2 a p$ to $27 a^3$ times
`Polynomial.ferrariResolventCubic p S R`. -/
theorem comp_depressed_resolvent_eq_ferrariResolventCubic [NeZero (2 : K)]
    {a : K} (ha : a ≠ 0) (b c d e : K) :
    (X ^ 3 - C (3 * quarticQParam a b c d e) * X - C (quarticSParam a b c d e)).comp
        (C (3 * a) * X + C (2 * a * quarticP a b c)) =
      C (27 * a ^ 3) * (ferrariResolventCubic
        (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly := by
  rw [quarticQParam_eq_depressed ha, quarticSParam_eq_depressed ha, toPoly_ferrariResolventCubic]
  simp only [sub_comp, add_comp, mul_comp, pow_comp, ofNat_comp, C_comp, X_comp, C_mul, C_add,
    C_sub, C_pow, C_ofNat]; ring1
/-- Evaluation identity relating `Polynomial.ferrariResolventCubic` at $z$ to the $(q, s)$
depressed cubic at $3 a z + 2 a p$. -/
theorem eval_ferrariResolventCubic_eq [NeZero (2 : K)] {a : K} (ha : a ≠ 0) (b c d e z : K) :
    27 * a ^ 3 * (ferrariResolventCubic
      (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly.eval z =
      (3 * a * z + 2 * a * quarticP a b c) ^ 3 -
        3 * quarticQParam a b c d e * (3 * a * z + 2 * a * quarticP a b c) -
        quarticSParam a b c d e := by
  have hc := congrArg (·.eval z) (comp_depressed_resolvent_eq_ferrariResolventCubic ha b c d e)
  simp only [eval_comp, eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hc
  exact hc.symm
/-- Algebraic Cardano root identity over any field of characteristic $\neq 2, 3$. -/
theorem eval_ferrariResolventCubic_cardano_eq_zero [NeZero (2 : K)] [NeZero (3 : K)]
    {a : K} (ha : a ≠ 0) {b c d e Δ₀ u : K} (hΔ : Δ₀ ≠ 0) (hcard : Δ₀ ^ 3 = u)
    (hu : u ^ 2 - quarticSParam a b c d e * u + quarticQParam a b c d e ^ 3 = 0) :
    (ferrariResolventCubic (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly.eval
        (-(2 / 3 : K) * quarticP a b c + (1 / (3 * a)) * (Δ₀ + quarticQParam a b c d e / Δ₀)) =
      0 := by
  set p := quarticP a b c; set q := quarticQParam a b c d e; set s := quarticSParam a b c d e
  set z : K := -(2 / 3 : K) * p + (1 / (3 * a)) * (Δ₀ + q / Δ₀)
  have hw : 3 * a * z + 2 * a * p = Δ₀ + q / Δ₀ := by
    simp only [z]; field_simp [ha, three_ne_zero' (K := K)]; ring1
  have hcard_eval : (Δ₀ + q / Δ₀) ^ 3 - 3 * q * (Δ₀ + q / Δ₀) - s = 0 := by
    calc (Δ₀ + q / Δ₀) ^ 3 - 3 * q * (Δ₀ + q / Δ₀) - s
        = (Δ₀ ^ 6 - s * Δ₀ ^ 3 + q ^ 3) / Δ₀ ^ 3 := by field_simp [hΔ]; ring1
      _ = (u ^ 2 - s * u + q ^ 3) / u := by rw [← hcard]; ring1
      _ = 0 := by rw [hu, zero_div]
  apply mul_left_cancel₀ (mul_ne_zero (twenty_seven_ne_zero' (K := K)) (pow_ne_zero 3 ha))
  rw [mul_zero, eval_ferrariResolventCubic_eq ha, hw, hcard_eval]
/-- When $q = 0$ and $s = 0$, $z = -2 p / 3$ is a root of `Polynomial.ferrariResolventCubic`. -/
theorem eval_ferrariResolventCubic_neg_two_thirds_p_eq_zero [NeZero (2 : K)] [NeZero (3 : K)]
    {a : K} (ha : a ≠ 0) {b c d e : K} (hq : quarticQParam a b c d e = 0)
    (hs : quarticSParam a b c d e = 0) :
    (ferrariResolventCubic (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly.eval
        (-(2 / 3 : K) * quarticP a b c) = 0 := by
  have hw : 3 * a * (-(2 / 3 : K) * quarticP a b c) + 2 * a * quarticP a b c = 0 := by
    field_simp [three_ne_zero' (K := K)]; ring1
  apply mul_left_cancel₀ (mul_ne_zero (twenty_seven_ne_zero' (K := K)) (pow_ne_zero 3 ha))
  rw [mul_zero, eval_ferrariResolventCubic_eq ha, hw, hq, hs]; ring1
/-- Three-branch cube-root factorization of `Polynomial.ferrariResolventCubic` over any field of
characteristic $\neq 2, 3$ with $\omega^2 + \omega + 1 = 0$. -/
theorem toPoly_ferrariResolventCubic_eq_prod_cardano [NeZero (2 : K)] [NeZero (3 : K)]
    {a : K} (ha : a ≠ 0) {b c d e Δ₀ u ω : K} (hΔ : Δ₀ ≠ 0) (hcard : Δ₀ ^ 3 = u)
    (hu : u ^ 2 - quarticSParam a b c d e * u + quarticQParam a b c d e ^ 3 = 0)
    (hω : ω ^ 2 + ω + 1 = 0) :
    let p := quarticP a b c; let q := quarticQParam a b c d e
    let z (k : Fin 3) :=
      -(2 / 3 : K) * p + (1 / (3 * a)) * (Δ₀ * ω ^ (k : ℕ) + q / (Δ₀ * ω ^ (k : ℕ)))
    (ferrariResolventCubic p (quarticS a b c d) (quarticR a b c d e)).toPoly =
      (X - C (z 0)) * (X - C (z 1)) * (X - C (z 2)) := by
  intro p q z; set s := quarticSParam a b c d e
  have h3 := three_ne_zero' (K := K)
  have h27a := mul_ne_zero (twenty_seven_ne_zero' (K := K)) (pow_ne_zero 3 ha)
  have hω_ne : ω ≠ 0 := by rintro rfl; norm_num at hω
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  have hω4 : ω ^ 4 = ω := by linear_combination ω * hω3
  have hω5 : ω ^ 5 = ω ^ 2 := by linear_combination ω ^ 2 * hω3
  have hω6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * hω3
  have hΔ6 : Δ₀ ^ 6 - s * Δ₀ ^ 3 + q ^ 3 = 0 := by rw [← hcard] at hu; linear_combination hu
  set W : Fin 3 → K := fun k ↦ Δ₀ * ω ^ (k : ℕ) + q / (Δ₀ * ω ^ (k : ℕ))
  have hsum : W 0 + W 1 + W 2 = 0 := by
    simp only [W, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
    change Δ₀ + q / Δ₀ + (Δ₀ * ω + q / (Δ₀ * ω)) + (Δ₀ * ω ^ 2 + q / (Δ₀ * ω ^ 2)) = 0
    field_simp [hΔ, hω_ne]; ring_nf; rw [hω4, hω3]; linear_combination (Δ₀ ^ 2 + q) * hω
  have hpair : W 0 * W 1 + W 0 * W 2 + W 1 * W 2 = -(3 * q) := by
    simp only [W, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
    change (Δ₀ + q / Δ₀) * (Δ₀ * ω + q / (Δ₀ * ω)) + (Δ₀ + q / Δ₀) *
      (Δ₀ * ω ^ 2 + q / (Δ₀ * ω ^ 2)) + (Δ₀ * ω + q / (Δ₀ * ω)) *
        (Δ₀ * ω ^ 2 + q / (Δ₀ * ω ^ 2)) = -(3 * q)
    field_simp [hΔ, hω_ne]; ring_nf; rw [hω6, hω5, hω4, hω3]
    linear_combination (Δ₀ ^ 4 + 3 * Δ₀ ^ 2 * q + q ^ 2) * hω
  have hprod : W 0 * W 1 * W 2 = s := by
    simp only [W, Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one]
    change (Δ₀ + q / Δ₀) * (Δ₀ * ω + q / (Δ₀ * ω)) * (Δ₀ * ω ^ 2 + q / (Δ₀ * ω ^ 2)) = s
    field_simp [hΔ, hω_ne]; rw [hω4, hω3]
    linear_combination hΔ6 + (Δ₀ ^ 4 * q + Δ₀ ^ 2 * q ^ 2) * hω + (Δ₀ ^ 6 + Δ₀ ^ 4 * q) * hω3
  have hW_poly : (X - C (W 0)) * (X - C (W 1)) * (X - C (W 2)) = X ^ 3 - C (3 * q) * X - C s := by
    have hexp : (X - C (W 0)) * (X - C (W 1)) * (X - C (W 2)) = X ^ 3 - C (W 0 + W 1 + W 2) *
        X ^ 2 + C (W 0 * W 1 + W 0 * W 2 + W 1 * W 2) * X - C (W 0 * W 1 * W 2) := by
      simp only [C_add, C_mul]; ring1
    rw [hexp, hsum, hpair, hprod, C_0, zero_mul, sub_zero, C_neg]; ring1
  have hcomp_W :
      ((X - C (W 0)) * (X - C (W 1)) * (X - C (W 2))).comp (C (3 * a) * X + C (2 * a * p)) =
        C (27 * a ^ 3) * ((X - C (z 0)) * (X - C (z 1)) * (X - C (z 2))) := by
    have hlin (k : Fin 3) :
        (X - C (W k)).comp (C (3 * a) * X + C (2 * a * p)) = C (3 * a) * (X - C (z k)) := by
      have hzW : 3 * a * z k + 2 * a * p = W k := by simp only [z, W]; field_simp [ha, h3]; ring1
      rw [sub_comp, X_comp, C_comp, ← hzW]; simp only [C_add, C_mul]; ring1
    rw [mul_comp, mul_comp, hlin 0, hlin 1, hlin 2]; simp only [C_mul, C_pow, C_ofNat]; ring1
  have hleft := comp_depressed_resolvent_eq_ferrariResolventCubic ha b c d e
  rw [← hW_poly, hcomp_W] at hleft; exact mul_left_cancel₀ (C_ne_zero.mpr h27a) hleft.symm
/-- Full algebraic Ferrari factorization of `Polynomial.quarticPoly a b c d e` over any field of
characteristic $\neq 2$. -/
theorem quarticPoly_eq_C_mul_prod_of_ferrari_roots [NeZero (2 : K)] {a : K} (ha : a ≠ 0)
    {b c d e Q d₁ d₂ : K} (hQ : Q ≠ 0)
    (hres : (ferrariResolventCubic
      (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly.eval ((2 * Q) ^ 2) = 0)
    (hd₁ : d₁ ^ 2 = -4 * Q ^ 2 - 2 * quarticP a b c + quarticS a b c d / Q)
    (hd₂ : d₂ ^ 2 = -4 * Q ^ 2 - 2 * quarticP a b c - quarticS a b c d / Q) :
    let x₁ := -b / (4 * a) - Q + d₁ / 2; let x₂ := -b / (4 * a) - Q - d₁ / 2
    let x₃ := -b / (4 * a) + Q + d₂ / 2; let x₄ := -b / (4 * a) + Q - d₂ / 2
    C a * (X - C x₁) * (X - C x₂) * (X - C x₃) * (X - C x₄) = quarticPoly a b c d e := by
  intro x₁ x₂ x₃ x₄
  set p := quarticP a b c; set S := quarticS a b c d
  have h2 := two_ne_zero' (K := K)
  have hfac := depressed_quartic_eq_mul_quadratics_of_ferrari_root (mul_ne_zero h2 hQ) hres
  set y₁ := -Q + d₁ / 2; set y₂ := -Q - d₁ / 2; set y₃ := Q + d₂ / 2; set y₄ := Q - d₂ / 2
  have hd₁' : Q * d₁ ^ 2 = -4 * Q ^ 3 - 2 * p * Q + S := by rw [hd₁]; field_simp [hQ]
  have hd₂' : Q * d₂ ^ 2 = -4 * Q ^ 3 - 2 * p * Q - S := by rw [hd₂]; field_simp [hQ]
  have hq₁ : (X - C y₁) * (X - C y₂) =
      X ^ 2 + C (2 * Q) * X + C (((2 * Q) ^ 3 + p * (2 * Q) - S) / (2 * (2 * Q))) := by
    rw [← show y₁ * y₂ = ((2 * Q) ^ 3 + p * (2 * Q) - S) / (2 * (2 * Q)) by
      simp only [y₁, y₂]; field_simp [hQ, h2]; linear_combination -hd₁']
    simp only [y₁, y₂, C_add, C_sub, C_neg, C_mul, C_div, C_ofNat]; ring1
  have hq₂ : (X - C y₃) * (X - C y₄) =
      X ^ 2 - C (2 * Q) * X + C (((2 * Q) ^ 3 + p * (2 * Q) + S) / (2 * (2 * Q))) := by
    rw [← show y₃ * y₄ = ((2 * Q) ^ 3 + p * (2 * Q) + S) / (2 * (2 * Q)) by
      simp only [y₃, y₄]; field_simp [hQ, h2]; linear_combination -hd₂']
    simp only [y₃, y₄, C_add, C_sub, C_mul, C_div, C_ofNat]; ring1
  have hshift (y x : K) (hxy : x = y - b / (4 * a)) :
      (X - C y).comp (X + C (b / (4 * a))) = X - C x := by
    rw [sub_comp, X_comp, C_comp, hxy]; simp only [C_sub]; ring1
  rw [quarticPoly_eq_C_mul_depressed_comp ha b c d e, hfac, ← hq₁, ← hq₂, mul_comp, mul_comp,
    mul_comp, hshift y₁ x₁ (by simp only [x₁, y₁]; ring1),
    hshift y₂ x₂ (by simp only [x₂, y₂]; ring1), hshift y₃ x₃ (by simp only [x₃, y₃]; ring1),
    hshift y₄ x₄ (by simp only [x₄, y₄]; ring1)]; ring1
/-- Under the hypotheses of `quarticPoly_eq_C_mul_prod_of_ferrari_roots`, all four closed-form
expressions vanish on `Polynomial.quarticPoly a b c d e`. -/
theorem eval_quarticPoly_of_ferrari_roots [NeZero (2 : K)] {a : K} (ha : a ≠ 0)
    {b c d e Q d₁ d₂ : K} (hQ : Q ≠ 0)
    (hres : (ferrariResolventCubic
      (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly.eval ((2 * Q) ^ 2) = 0)
    (hd₁ : d₁ ^ 2 = -4 * Q ^ 2 - 2 * quarticP a b c + quarticS a b c d / Q)
    (hd₂ : d₂ ^ 2 = -4 * Q ^ 2 - 2 * quarticP a b c - quarticS a b c d / Q) :
    let x₁ := -b / (4 * a) - Q + d₁ / 2; let x₂ := -b / (4 * a) - Q - d₁ / 2
    let x₃ := -b / (4 * a) + Q + d₂ / 2; let x₄ := -b / (4 * a) + Q - d₂ / 2
    (quarticPoly a b c d e).eval x₁ = 0 ∧ (quarticPoly a b c d e).eval x₂ = 0 ∧
      (quarticPoly a b c d e).eval x₃ = 0 ∧ (quarticPoly a b c d e).eval x₄ = 0 := by
  intro x₁ x₂ x₃ x₄
  have hfac := quarticPoly_eq_C_mul_prod_of_ferrari_roots ha hQ hres hd₁ hd₂
  dsimp only at hfac; rw [← hfac]; simp [x₁, x₂, x₃, x₄]
/-- Quadruple-root factorization when the depressed coefficients $p, S, R$ all vanish. -/
theorem quarticPoly_eq_C_mul_pow_four_of_depressed_zero [NeZero (2 : K)] {a : K} (ha : a ≠ 0)
    {b c d e : K} (hp : quarticP a b c = 0) (hS : quarticS a b c d = 0)
    (hR : quarticR a b c d e = 0) :
    C a * (X - C (-b / (4 * a))) ^ 4 = quarticPoly a b c d e := by
  simp only [quarticPoly_eq_C_mul_depressed_comp ha b c d e, hp, hS, hR, C_0, zero_mul, add_zero]
  rw [pow_comp, X_comp, neg_div, C_neg, sub_neg_eq_add]

end AlgebraicFerrari

section ComplexFerrari

/-- The primitive complex cube root of unity $\omega = e^{2 \pi i / 3}$. -/
noncomputable def omega3 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
/-- Definitional unfolding of `omega3`. -/
lemma omega3_def : omega3 = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl
/-- `omega3 ^ 3 = 1`. -/
@[simp] theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3_def, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2; push_cast; ring1
/-- `omega3 ≠ 1`. -/
theorem omega3_ne_one : omega3 ≠ 1 := by
  rw [omega3_def]
  have h : Complex.exp (2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / ((3 : ℕ) : ℂ)) = 1 ↔ 3 ∣ 1 :=
    Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by decide : 3 ≠ 0)
  norm_num at h; exact h
/-- Cyclotomic relation `omega3 ^ 2 + omega3 + 1 = 0`. -/
@[simp] theorem omega3_sq_add_omega3_add_one : omega3 ^ 2 + omega3 + 1 = 0 := by
  have h : (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = 0 := by
    calc (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = omega3 ^ 3 - 1 := by ring1
      _ = 0 := by rw [omega3_cube, sub_self]
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr omega3_ne_one)
/-- Integer rotations $e^{2 \pi n i / 3}$ equal integer powers `omega3 ^ n`. -/
theorem exp_two_pi_mul_int_mul_I_div_three (n : ℤ) :
    Complex.exp (2 * Real.pi * n * Complex.I / 3) = omega3 ^ n := by
  rw [omega3_def, ← Complex.exp_int_mul]; congr 1; ring1

private lemma complex_sqrt_sq (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz; simp
  · rw [sqrt_eq_exp hz, ← Complex.exp_nat_mul]; push_cast
    rw [show (2 : ℂ) * (Complex.log z / 2) = Complex.log z by ring1, Complex.exp_log hz]

/-- Non-vanishing Cardano quadratic root $u = (s \pm \sqrt{s^2 - 4 q^3}) / 2$. -/
noncomputable def cardanoRadicand (a b c d e : ℂ) : ℂ :=
  if quarticSParam a b c d e + Complex.sqrt (quarticSParam a b c d e ^ 2 -
      4 * quarticQParam a b c d e ^ 3) ≠ 0 then
    (quarticSParam a b c d e + Complex.sqrt (quarticSParam a b c d e ^ 2 -
      4 * quarticQParam a b c d e ^ 3)) / 2
  else (quarticSParam a b c d e - Complex.sqrt (quarticSParam a b c d e ^ 2 -
      4 * quarticQParam a b c d e ^ 3)) / 2
/-- Definitional unfolding of `cardanoRadicand`. -/
lemma cardanoRadicand_def (a b c d e : ℂ) : cardanoRadicand a b c d e =
    if quarticSParam a b c d e + Complex.sqrt (quarticSParam a b c d e ^ 2 -
        4 * quarticQParam a b c d e ^ 3) ≠ 0 then
      (quarticSParam a b c d e + Complex.sqrt (quarticSParam a b c d e ^ 2 -
        4 * quarticQParam a b c d e ^ 3)) / 2
    else (quarticSParam a b c d e - Complex.sqrt (quarticSParam a b c d e ^ 2 -
        4 * quarticQParam a b c d e ^ 3)) / 2 := rfl
/-- `cardanoRadicand` solves $u^2 - s u + q^3 = 0$. -/
theorem cardanoRadicand_sq_sub (a b c d e : ℂ) :
    cardanoRadicand a b c d e ^ 2 - quarticSParam a b c d e * cardanoRadicand a b c d e +
        quarticQParam a b c d e ^ 3 = 0 := by
  rw [cardanoRadicand_def]
  have hw := complex_sqrt_sq (quarticSParam a b c d e ^ 2 - 4 * quarticQParam a b c d e ^ 3)
  split_ifs <;> linear_combination hw / 4
/-- When $q \neq 0$ or $s \neq 0$, `cardanoRadicand` is nonzero. -/
theorem cardanoRadicand_ne_zero {a b c d e : ℂ}
    (hqs : quarticQParam a b c d e ≠ 0 ∨ quarticSParam a b c d e ≠ 0) :
    cardanoRadicand a b c d e ≠ 0 := by
  rw [cardanoRadicand_def]
  set q := quarticQParam a b c d e; set s := quarticSParam a b c d e
  set w := Complex.sqrt (s ^ 2 - 4 * q ^ 3)
  have hw : w ^ 2 = s ^ 2 - 4 * q ^ 3 := complex_sqrt_sq _
  split_ifs with h
  · exact div_ne_zero h two_ne_zero
  · push Not at h; rw [show s - w = 2 * s by linear_combination -h]
    have hs : s ≠ 0 := by
      rcases hqs with hq | hs
      · exact absurd ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp
          (by linear_combination (hw - (w - s) * h) / 4 : q ^ 3 = 0)) hq
      · exact hs
    simp [hs]
/-- Repaired Cardano parameter $\Delta_0 = (\mathrm{cardanoRadicand})^{1/3}$ over $\mathbb{C}$. -/
noncomputable def cardanoDelta0 (a b c d e : ℂ) : ℂ := cardanoRadicand a b c d e ^ (3⁻¹ : ℂ)
/-- Definitional unfolding of `cardanoDelta0`. -/
lemma cardanoDelta0_def (a b c d e : ℂ) :
    cardanoDelta0 a b c d e = cardanoRadicand a b c d e ^ (3⁻¹ : ℂ) := rfl
/-- `cardanoDelta0 ^ 3 = cardanoRadicand`. -/
theorem cardanoDelta0_cube_eq (a b c d e : ℂ) :
    cardanoDelta0 a b c d e ^ 3 = cardanoRadicand a b c d e := by simp [cardanoDelta0_def]
/-- When $q \neq 0$ or $s \neq 0$, `cardanoDelta0` is nonzero. -/
theorem cardanoDelta0_ne_zero {a b c d e : ℂ}
    (hqs : quarticQParam a b c d e ≠ 0 ∨ quarticSParam a b c d e ≠ 0) :
    cardanoDelta0 a b c d e ≠ 0 := by
  intro h0; have h := cardanoDelta0_cube_eq a b c d e
  rw [h0, zero_pow (by decide : 3 ≠ 0)] at h; exact cardanoRadicand_ne_zero hqs h.symm
/-- The $k$-th cube-root branch ($k \in \mathrm{Fin}\, 3$) for `Polynomial.ferrariResolventCubic`.
-/
noncomputable def ferrariResolventBranch (a b c d e : ℂ) (k : Fin 3) : ℂ :=
  -(2 / 3 : ℂ) * quarticP a b c + (1 / (3 * a)) * (cardanoDelta0 a b c d e * omega3 ^ (k : ℕ) +
    quarticQParam a b c d e / (cardanoDelta0 a b c d e * omega3 ^ (k : ℕ)))
/-- Definitional unfolding of `ferrariResolventBranch`. -/
lemma ferrariResolventBranch_def (a b c d e : ℂ) (k : Fin 3) :
    ferrariResolventBranch a b c d e k = -(2 / 3 : ℂ) * quarticP a b c +
      (1 / (3 * a)) * (cardanoDelta0 a b c d e * omega3 ^ (k : ℕ) +
        quarticQParam a b c d e / (cardanoDelta0 a b c d e * omega3 ^ (k : ℕ))) := rfl
/-- Over $\mathbb{C}$, `ferrariResolventBranch` matches rotating $\Delta_0$ by
$e^{2 \pi k i / 3}$. -/
theorem ferrariResolventBranch_eq_exp (a b c d e : ℂ) (k : Fin 3) :
    ferrariResolventBranch a b c d e k = -(2 / 3 : ℂ) * quarticP a b c + (1 / (3 * a)) *
      (cardanoDelta0 a b c d e * Complex.exp (2 * Real.pi * (k : ℕ) * Complex.I / 3) +
        quarticQParam a b c d e / (cardanoDelta0 a b c d e *
          Complex.exp (2 * Real.pi * (k : ℕ) * Complex.I / 3))) := by
  rw [ferrariResolventBranch_def,
    show Complex.exp (2 * Real.pi * (k : ℕ) * Complex.I / 3) = omega3 ^ (k : ℕ) by
      simpa using exp_two_pi_mul_int_mul_I_div_three (k : ℤ)]
/-- Over $\mathbb{C}$, $s^2 - 4 q^3 \neq 0 \lor q \neq 0$ is equivalent to $q \neq 0 \lor s \neq 0$.
-/
theorem disc_or_q_ne_zero_iff (a b c d e : ℂ) :
    (quarticSParam a b c d e ^ 2 - 4 * quarticQParam a b c d e ^ 3 ≠ 0 ∨
        quarticQParam a b c d e ≠ 0) ↔
      (quarticQParam a b c d e ≠ 0 ∨ quarticSParam a b c d e ≠ 0) := by
  constructor
  · rintro (h | h)
    · by_cases hq : quarticQParam a b c d e = 0
      · exact Or.inr fun hs ↦ h (by rw [hq, hs]; norm_num)
      · exact Or.inl hq
    · exact Or.inl h
  · rintro (h | h)
    · exact Or.inr h
    · by_cases hq : quarticQParam a b c d e = 0
      · exact Or.inl (by rw [hq]; simpa using pow_ne_zero 2 h)
      · exact Or.inr hq
/-- Whenever $a \neq 0$ and $s^2 - 4 q^3 \neq 0 \lor q \neq 0$, the three cube-root branches
`ferrariResolventBranch` factor `Polynomial.ferrariResolventCubic`. -/
theorem toPoly_ferrariResolventCubic_eq_prod_branches {a : ℂ} (ha : a ≠ 0) {b c d e : ℂ}
    (hqs : quarticSParam a b c d e ^ 2 - 4 * quarticQParam a b c d e ^ 3 ≠ 0 ∨
        quarticQParam a b c d e ≠ 0) :
    (ferrariResolventCubic (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly =
      (X - C (ferrariResolventBranch a b c d e 0)) *
        (X - C (ferrariResolventBranch a b c d e 1)) *
        (X - C (ferrariResolventBranch a b c d e 2)) := by
  have hqs' := (disc_or_q_ne_zero_iff a b c d e).mp hqs
  simpa only [ferrariResolventBranch_def] using
    toPoly_ferrariResolventCubic_eq_prod_cardano ha (cardanoDelta0_ne_zero hqs')
      (cardanoDelta0_cube_eq a b c d e) (cardanoRadicand_sq_sub a b c d e)
      omega3_sq_add_omega3_add_one
/-- Each branch `ferrariResolventBranch a b c d e k` is a root of
`Polynomial.ferrariResolventCubic` when $a \neq 0$ and $q \neq 0 \lor s \neq 0$. -/
theorem eval_ferrariResolventBranch_eq_zero {a : ℂ} (ha : a ≠ 0) {b c d e : ℂ}
    (hqs : quarticQParam a b c d e ≠ 0 ∨ quarticSParam a b c d e ≠ 0) (k : Fin 3) :
    (ferrariResolventCubic (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly.eval
        (ferrariResolventBranch a b c d e k) = 0 := by
  rw [toPoly_ferrariResolventCubic_eq_prod_branches ha ((disc_or_q_ne_zero_iff a b c d e).mpr hqs)]
  fin_cases k <;> simp
/-- When $a \neq 0$ and $s^2 - 4 q^3 \neq 0$, the three branches `ferrariResolventBranch` are
pairwise distinct. -/
theorem ferrariResolventBranch_pairwise_ne {a : ℂ} (ha : a ≠ 0) {b c d e : ℂ}
    (hdisc : quarticSParam a b c d e ^ 2 - 4 * quarticQParam a b c d e ^ 3 ≠ 0) :
    ferrariResolventBranch a b c d e 0 ≠ ferrariResolventBranch a b c d e 1 ∧
      ferrariResolventBranch a b c d e 0 ≠ ferrariResolventBranch a b c d e 2 ∧
      ferrariResolventBranch a b c d e 1 ≠ ferrariResolventBranch a b c d e 2 := by
  set p := quarticP a b c; set S := quarticS a b c d; set R := quarticR a b c d e
  set P := ferrariResolventCubic p S R
  have hroots : (Cubic.map (RingHom.id ℂ) P).roots =
      {ferrariResolventBranch a b c d e 0, ferrariResolventBranch a b c d e 1,
        ferrariResolventBranch a b c d e 2} := by
    rw [Cubic.map_roots, Polynomial.map_id,
      toPoly_ferrariResolventCubic_eq_prod_branches ha (Or.inl hdisc)]
    rw [roots_mul (mul_ne_zero (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)), roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
      roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
    simp [Multiset.insert_eq_cons]
  have hdiscr_ne : P.discr ≠ 0 := by
    have h1 : P.discr = quarticDisc 1 0 p S R := discr_ferrariResolventCubic p S R
    have h2 := quarticDisc_eq_a_pow_six_mul_depressed ha b c d e
    have h3 := twenty_seven_mul_quarticDisc_eq_param a b c d e
    intro hd; rw [← h1, hd, mul_zero] at h2; rw [h2, mul_zero] at h3
    exact hdisc (by linear_combination h3)
  exact (Cubic.discr_ne_zero_iff_roots_ne (by simp [P, ferrariResolventCubic_def]) hroots).mp
    hdiscr_ne
/-- If $S \neq 0$, every root of `Polynomial.ferrariResolventCubic p S R` is nonzero. -/
theorem ferrariResolventCubic_root_ne_zero_of_S_ne_zero {K : Type*} [Field K]
    {p S R z : K} (hS : S ≠ 0) (hz : (ferrariResolventCubic p S R).toPoly.eval z = 0) :
    z ≠ 0 := by
  rintro rfl; rw [toPoly_ferrariResolventCubic] at hz
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C] at hz
  exact hS (eq_zero_of_sq_eq_zero' (by linear_combination -hz))
/-- When $a \neq 0$, $q \neq 0 \lor s \neq 0$, and $S \neq 0$, every cube-root branch
`ferrariResolventBranch` is nonzero. -/
theorem ferrariResolventBranch_ne_zero_of_S_ne_zero {a : ℂ} (ha : a ≠ 0) {b c d e : ℂ}
    (hqs : quarticQParam a b c d e ≠ 0 ∨ quarticSParam a b c d e ≠ 0)
    (hS : quarticS a b c d ≠ 0) (k : Fin 3) : ferrariResolventBranch a b c d e k ≠ 0 :=
  ferrariResolventCubic_root_ne_zero_of_S_ne_zero hS (eval_ferrariResolventBranch_eq_zero ha hqs k)
/-- When $S = 0$ over an algebraically closed field $K$, `Polynomial.ferrariResolventCubic p 0 R`
admits a nonzero root iff $(2 p, p^2 - 4 R) \neq (0, 0)$. -/
theorem exists_ferrariResolventCubic_root_ne_zero_of_S_eq_zero_iff {K : Type*} [Field K]
    [IsAlgClosed K] (p R : K) :
    (∃ z : K, (ferrariResolventCubic p 0 R).toPoly.eval z = 0 ∧ z ≠ 0) ↔
      (2 * p ≠ 0 ∨ p ^ 2 - 4 * R ≠ 0) := by
  have hfac : (ferrariResolventCubic p 0 R).toPoly =
      X * (X ^ 2 + C (2 * p) * X + C (p ^ 2 - 4 * R)) := by
    rw [toPoly_ferrariResolventCubic]
    simp only [zero_pow (by decide : 2 ≠ 0), C_0, sub_zero]; ring1
  constructor
  · rintro ⟨z, hz, hz_ne⟩; by_contra h; push Not at h
    rw [hfac, h.1, h.2, C_0, zero_mul, add_zero, add_zero, eval_mul, eval_X, eval_pow,
      eval_X] at hz
    exact hz_ne ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp (by linear_combination hz))
  · intro hne
    have hdeg : (C (1 : K) * X ^ 2 + C (2 * p) * X + C (p ^ 2 - 4 * R)).degree = 2 :=
      degree_quadratic one_ne_zero
    rw [C_1, one_mul] at hdeg
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root _ (by rw [hdeg]; decide)
    by_cases hz0 : z = 0
    · subst hz0; rw [IsRoot.def] at hz
      simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add] at hz
      refine ⟨-(2 * p), ?_, neg_ne_zero.mpr (hne.resolve_right (not_not.mpr hz))⟩
      simp only [hfac, eval_mul, eval_add, eval_pow, eval_X, eval_C, hz]; ring1
    · refine ⟨z, ?_, hz0⟩; rw [hfac, eval_mul, IsRoot.def.mp hz, mul_zero]
/-- Whenever $a \neq 0$ and $q \neq 0 \lor s \neq 0$, at least one of the three cube-root
branches `ferrariResolventBranch a b c d e k` ($k \in \mathrm{Fin}\, 3$) is nonzero. -/
theorem exists_ferrariResolventBranch_ne_zero {a : ℂ} (ha : a ≠ 0) {b c d e : ℂ}
    (hqs : quarticQParam a b c d e ≠ 0 ∨ quarticSParam a b c d e ≠ 0) :
    ∃ k : Fin 3, ferrariResolventBranch a b c d e k ≠ 0 := by
  by_contra h_all; push Not at h_all
  have hprod := toPoly_ferrariResolventCubic_eq_prod_branches ha
    ((disc_or_q_ne_zero_iff a b c d e).mpr hqs)
  rw [h_all 0, h_all 1, h_all 2, C_0, sub_zero] at hprod
  have hc2 := congr_arg (fun f : ℂ[X] ↦ f.coeff 2) hprod
  have hc1 := congr_arg (fun f : ℂ[X] ↦ f.coeff 1) hprod
  have hc0 := congr_arg (fun f : ℂ[X] ↦ f.coeff 0) hprod
  rw [toPoly_ferrariResolventCubic] at hc2 hc1 hc0
  simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] at hc2 hc1 hc0
  norm_num at hc2 hc1 hc0
  have hR0 : quarticR a b c d e = 0 := by
    have h1 : quarticP a b c ^ 2 - 4 * quarticR a b c d e = 0 := hc1
    rw [hc2] at h1; linear_combination -h1 / 4
  have hq0 := quarticQParam_eq_depressed ha b c d e
  have hs0 := quarticSParam_eq_depressed ha b c d e
  rw [hc2, hR0] at hq0; rw [hc2, hR0, hc0] at hs0
  rcases hqs with hq | hs
  · exact hq (by rw [hq0]; ring1)
  · exact hs (by rw [hs0]; ring1)
/-- Chosen nonzero root of `Polynomial.ferrariResolventCubic` (or $-2 p / 3$ when $q = s = 0$)
over $\mathbb{C}$. -/
noncomputable def ferrariResolventZ (a b c d e : ℂ) : ℂ :=
  if quarticQParam a b c d e = 0 ∧ quarticSParam a b c d e = 0 then -(2 / 3 : ℂ) * quarticP a b c
  else if ferrariResolventBranch a b c d e 0 ≠ 0 then ferrariResolventBranch a b c d e 0
  else if ferrariResolventBranch a b c d e 1 ≠ 0 then ferrariResolventBranch a b c d e 1
  else ferrariResolventBranch a b c d e 2
/-- Definitional unfolding of `ferrariResolventZ`. -/
lemma ferrariResolventZ_def (a b c d e : ℂ) : ferrariResolventZ a b c d e =
    if quarticQParam a b c d e = 0 ∧ quarticSParam a b c d e = 0 then
      -(2 / 3 : ℂ) * quarticP a b c
    else if ferrariResolventBranch a b c d e 0 ≠ 0 then ferrariResolventBranch a b c d e 0
    else if ferrariResolventBranch a b c d e 1 ≠ 0 then ferrariResolventBranch a b c d e 1
    else ferrariResolventBranch a b c d e 2 := rfl
/-- When $a \neq 0$, `ferrariResolventZ` is a root of `Polynomial.ferrariResolventCubic`. -/
theorem eval_ferrariResolventZ_eq_zero {a : ℂ} (ha : a ≠ 0) (b c d e : ℂ) :
    (ferrariResolventCubic (quarticP a b c) (quarticS a b c d) (quarticR a b c d e)).toPoly.eval
        (ferrariResolventZ a b c d e) = 0 := by
  rw [ferrariResolventZ_def]; split_ifs with hqs _ _
  · exact eval_ferrariResolventCubic_neg_two_thirds_p_eq_zero ha hqs.1 hqs.2
  · exact eval_ferrariResolventBranch_eq_zero ha (by tauto) 0
  · exact eval_ferrariResolventBranch_eq_zero ha (by tauto) 1
  · exact eval_ferrariResolventBranch_eq_zero ha (by tauto) 2
/-- When $a \neq 0$ and $S \neq 0$, `ferrariResolventZ` is nonzero. -/
theorem ferrariResolventZ_ne_zero_of_S_ne_zero {a : ℂ} (ha : a ≠ 0) {b c d : ℂ}
    (hS : quarticS a b c d ≠ 0) (e : ℂ) : ferrariResolventZ a b c d e ≠ 0 :=
  ferrariResolventCubic_root_ne_zero_of_S_ne_zero hS (eval_ferrariResolventZ_eq_zero ha b c d e)
/-- Repaired Ferrari auxiliary parameter $Q = \frac{1}{2} \sqrt{\mathrm{ferrariResolventZ}}$ over
$\mathbb{C}$. -/
noncomputable def ferrariQ (a b c d e : ℂ) : ℂ := Complex.sqrt (ferrariResolventZ a b c d e) / 2
/-- Definitional unfolding of `ferrariQ`. -/
lemma ferrariQ_def (a b c d e : ℂ) :
    ferrariQ a b c d e = Complex.sqrt (ferrariResolventZ a b c d e) / 2 := rfl
/-- `(2 * ferrariQ a b c d e) ^ 2 = ferrariResolventZ a b c d e`. -/
theorem two_mul_ferrariQ_sq (a b c d e : ℂ) :
    (2 * ferrariQ a b c d e) ^ 2 = ferrariResolventZ a b c d e := by
  rw [ferrariQ_def, mul_div_cancel₀ _ two_ne_zero, complex_sqrt_sq]
/-- When $a \neq 0$, `ferrariQ a b c d e = 0` holds iff $p = S = R = 0$. -/
theorem ferrariQ_eq_zero_iff {a : ℂ} (ha : a ≠ 0) (b c d e : ℂ) :
    ferrariQ a b c d e = 0 ↔
      quarticP a b c = 0 ∧ quarticS a b c d = 0 ∧ quarticR a b c d e = 0 := by
  constructor
  · intro hQ
    have hz : ferrariResolventZ a b c d e = 0 := by
      rw [← two_mul_ferrariQ_sq, hQ, mul_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [ferrariResolventZ_def] at hz
    split_ifs at hz with hqs h0 h1
    · have hp : quarticP a b c = 0 := by linear_combination -3 * hz / 2
      exact ⟨hp, quarticS_eq_zero_of_params_eq_zero ha hp hqs.1 hqs.2⟩
    · exact absurd hz h0
    · exact absurd hz h1
    · obtain ⟨k, hk⟩ := exists_ferrariResolventBranch_ne_zero ha (by tauto)
      fin_cases k
      · exact (h0 hk).elim
      · exact (h1 hk).elim
      · exact (hk hz).elim
  · rintro ⟨hp, hS, hR⟩
    have hq : quarticQParam a b c d e = 0 := by rw [quarticQParam_eq_depressed ha, hp, hR]; ring1
    have hs : quarticSParam a b c d e = 0 := by
      rw [quarticSParam_eq_depressed ha, hp, hS, hR]; ring1
    rw [ferrariQ_def, ferrariResolventZ_def, ite_eq_left ⟨hq, hs⟩, hp, mul_zero,
      Complex.sqrt_zero, zero_div]
/-- Repaired first complex quartic root $x_1$. -/
noncomputable def ferrariX1 (a b c d e : ℂ) : ℂ :=
  if ferrariQ a b c d e = 0 then -b / (4 * a)
  else -b / (4 * a) - ferrariQ a b c d e + Complex.sqrt (-4 * ferrariQ a b c d e ^ 2 -
    2 * quarticP a b c + quarticS a b c d / ferrariQ a b c d e) / 2
/-- Definitional unfolding of `ferrariX1`. -/
lemma ferrariX1_def (a b c d e : ℂ) : ferrariX1 a b c d e =
    if ferrariQ a b c d e = 0 then -b / (4 * a) else -b / (4 * a) - ferrariQ a b c d e +
      Complex.sqrt (-4 * ferrariQ a b c d e ^ 2 - 2 * quarticP a b c +
        quarticS a b c d / ferrariQ a b c d e) / 2 := rfl
/-- Repaired second complex quartic root $x_2$. -/
noncomputable def ferrariX2 (a b c d e : ℂ) : ℂ :=
  if ferrariQ a b c d e = 0 then -b / (4 * a)
  else -b / (4 * a) - ferrariQ a b c d e - Complex.sqrt (-4 * ferrariQ a b c d e ^ 2 -
    2 * quarticP a b c + quarticS a b c d / ferrariQ a b c d e) / 2
/-- Definitional unfolding of `ferrariX2`. -/
lemma ferrariX2_def (a b c d e : ℂ) : ferrariX2 a b c d e =
    if ferrariQ a b c d e = 0 then -b / (4 * a) else -b / (4 * a) - ferrariQ a b c d e -
      Complex.sqrt (-4 * ferrariQ a b c d e ^ 2 - 2 * quarticP a b c +
        quarticS a b c d / ferrariQ a b c d e) / 2 := rfl
/-- Repaired third complex quartic root $x_3$. -/
noncomputable def ferrariX3 (a b c d e : ℂ) : ℂ :=
  if ferrariQ a b c d e = 0 then -b / (4 * a)
  else -b / (4 * a) + ferrariQ a b c d e + Complex.sqrt (-4 * ferrariQ a b c d e ^ 2 -
    2 * quarticP a b c - quarticS a b c d / ferrariQ a b c d e) / 2
/-- Definitional unfolding of `ferrariX3`. -/
lemma ferrariX3_def (a b c d e : ℂ) : ferrariX3 a b c d e =
    if ferrariQ a b c d e = 0 then -b / (4 * a) else -b / (4 * a) + ferrariQ a b c d e +
      Complex.sqrt (-4 * ferrariQ a b c d e ^ 2 - 2 * quarticP a b c -
        quarticS a b c d / ferrariQ a b c d e) / 2 := rfl
/-- Repaired fourth complex quartic root $x_4$. -/
noncomputable def ferrariX4 (a b c d e : ℂ) : ℂ :=
  if ferrariQ a b c d e = 0 then -b / (4 * a)
  else -b / (4 * a) + ferrariQ a b c d e - Complex.sqrt (-4 * ferrariQ a b c d e ^ 2 -
    2 * quarticP a b c - quarticS a b c d / ferrariQ a b c d e) / 2
/-- Definitional unfolding of `ferrariX4`. -/
lemma ferrariX4_def (a b c d e : ℂ) : ferrariX4 a b c d e =
    if ferrariQ a b c d e = 0 then -b / (4 * a) else -b / (4 * a) + ferrariQ a b c d e -
      Complex.sqrt (-4 * ferrariQ a b c d e ^ 2 - 2 * quarticP a b c -
        quarticS a b c d / ferrariQ a b c d e) / 2 := rfl
/-- The four repaired complex Ferrari--Cardano roots indexed by `Fin 4`. -/
noncomputable def ferrariRoots (a b c d e : ℂ) : Fin 4 → ℂ :=
  ![ferrariX1 a b c d e, ferrariX2 a b c d e, ferrariX3 a b c d e, ferrariX4 a b c d e]
/-- Definitional unfolding of `ferrariRoots`. -/
lemma ferrariRoots_def (a b c d e : ℂ) : ferrariRoots a b c d e =
    ![ferrariX1 a b c d e, ferrariX2 a b c d e, ferrariX3 a b c d e, ferrariX4 a b c d e] := rfl
@[simp] theorem ferrariRoots_zero (a b c d e : ℂ) :
    ferrariRoots a b c d e 0 = ferrariX1 a b c d e := rfl
@[simp] theorem ferrariRoots_one (a b c d e : ℂ) :
    ferrariRoots a b c d e 1 = ferrariX2 a b c d e := rfl
@[simp] theorem ferrariRoots_two (a b c d e : ℂ) :
    ferrariRoots a b c d e 2 = ferrariX3 a b c d e := rfl
@[simp] theorem ferrariRoots_three (a b c d e : ℂ) :
    ferrariRoots a b c d e 3 = ferrariX4 a b c d e := rfl
/-- Full complex factorization theorem: for any $a \neq 0$ and $b, c, d, e \in \mathbb{C}$,
`ferrariRoots` recovers `Polynomial.quarticPoly a b c d e`. -/
theorem ferrariRoots_factorization {a : ℂ} (ha : a ≠ 0) (b c d e : ℂ) :
    C a * ∏ i : Fin 4, (X - C (ferrariRoots a b c d e i)) = quarticPoly a b c d e := by
  rw [Fin.prod_univ_four, ferrariRoots_zero, ferrariRoots_one, ferrariRoots_two,
    ferrariRoots_three]
  by_cases hQ : ferrariQ a b c d e = 0
  · obtain ⟨hp, hS, hR⟩ := (ferrariQ_eq_zero_iff ha b c d e).mp hQ
    simp only [ferrariX1_def, ferrariX2_def, ferrariX3_def, ferrariX4_def, ite_eq_left hQ]
    rw [← quarticPoly_eq_C_mul_pow_four_of_depressed_zero ha hp hS hR]; ring1
  · simp only [ferrariX1_def, ferrariX2_def, ferrariX3_def, ferrariX4_def, ite_eq_right hQ]
    have hres : (ferrariResolventCubic (quarticP a b c) (quarticS a b c d)
        (quarticR a b c d e)).toPoly.eval ((2 * ferrariQ a b c d e) ^ 2) = 0 := by
      rw [two_mul_ferrariQ_sq]; exact eval_ferrariResolventZ_eq_zero ha b c d e
    have hfac := quarticPoly_eq_C_mul_prod_of_ferrari_roots ha hQ hres
      (complex_sqrt_sq _) (complex_sqrt_sq _)
    simpa only [mul_assoc] using hfac
/-- Every `ferrariRoots a b c d e i` evaluates `Polynomial.quarticPoly a b c d e` to `0` when
$a \neq 0$. -/
theorem eval_quarticPoly_ferrariRoots {a : ℂ} (ha : a ≠ 0) (b c d e : ℂ) (i : Fin 4) :
    (quarticPoly a b c d e).eval (ferrariRoots a b c d e i) = 0 := by
  rw [← ferrariRoots_factorization ha b c d e, eval_mul, eval_prod]
  exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
/-- Every `ferrariRoots a b c d e i` solves $a x^4 + b x^3 + c x^2 + d x + e = 0$ when
$a \neq 0$. -/
theorem ferrariRoots_eq_zero {a : ℂ} (ha : a ≠ 0) (b c d e : ℂ) (i : Fin 4) :
    a * ferrariRoots a b c d e i ^ 4 + b * ferrariRoots a b c d e i ^ 3 +
        c * ferrariRoots a b c d e i ^ 2 + d * ferrariRoots a b c d e i + e = 0 := by
  simpa [quarticPoly_def] using eval_quarticPoly_ferrariRoots ha b c d e i
/-- Every complex solution of $a x^4 + b x^3 + c x^2 + d x + e = 0$ ($a \neq 0$) equals
`ferrariRoots a b c d e i` for some `i : Fin 4`. -/
theorem eq_ferrariRoots_of_eval_eq_zero {a : ℂ} (ha : a ≠ 0) {b c d e x : ℂ}
    (hx : a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e = 0) :
    ∃ i : Fin 4, x = ferrariRoots a b c d e i := by
  have hev : (quarticPoly a b c d e).eval x = 0 := by simpa [quarticPoly_def] using hx
  rw [← ferrariRoots_factorization ha b c d e, eval_mul, eval_prod, eval_C] at hev
  have hprod : ∏ i : Fin 4, (x - ferrariRoots a b c d e i) = 0 := by
    simpa [eval_sub, eval_X, eval_C] using (mul_eq_zero.mp hev).resolve_left ha
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hprod
  exact ⟨i, sub_eq_zero.mp hi⟩
/-- Complete characterization of complex quartic solutions via `ferrariRoots` when $a \neq 0$. -/
theorem eval_eq_zero_iff_mem_ferrariRoots {a : ℂ} (ha : a ≠ 0) (b c d e x : ℂ) :
    a * x ^ 4 + b * x ^ 3 + c * x ^ 2 + d * x + e = 0 ↔
      ∃ i : Fin 4, x = ferrariRoots a b c d e i :=
  ⟨eq_ferrariRoots_of_eval_eq_zero ha, fun ⟨i, hi⟩ ↦ hi ▸ ferrariRoots_eq_zero ha b c d e i⟩
/-- Exact root multiset of `Polynomial.quarticPoly a b c d e` over $\mathbb{C}$ when $a \neq 0$. -/
theorem roots_quarticPoly_eq_ferrariRoots {a : ℂ} (ha : a ≠ 0) (b c d e : ℂ) :
    (quarticPoly a b c d e).roots =
      {ferrariRoots a b c d e 0, ferrariRoots a b c d e 1,
        ferrariRoots a b c d e 2, ferrariRoots a b c d e 3} := by
  have hfac : quarticPoly a b c d e =
      C a * (X - C (ferrariRoots a b c d e 0)) * (X - C (ferrariRoots a b c d e 1)) *
        (X - C (ferrariRoots a b c d e 2)) * (X - C (ferrariRoots a b c d e 3)) := by
    rw [← ferrariRoots_factorization ha b c d e, Fin.prod_univ_four]; ring1
  rw [hfac, roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha)
    (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)),
    roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _)),
    roots_mul (mul_ne_zero (mul_ne_zero (C_ne_zero.mpr ha) (X_sub_C_ne_zero _))
      (X_sub_C_ne_zero _)),
    roots_C_mul _ ha, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C, roots_X_sub_C]
  simp [Multiset.insert_eq_cons]

end ComplexFerrari

section PrintedAppendixBAndErrata

/-- Literal printed expression for $\Delta_0$ using principal complex radicals. -/
noncomputable def printedFerrariDelta0 (a b c d e : ℂ) : ℂ :=
  ((quarticSParam a b c d e + Complex.sqrt (quarticSParam a b c d e ^ 2 -
    4 * quarticQParam a b c d e ^ 3)) / 2) ^ (1 / 3 : ℂ)
/-- Definitional unfolding of `printedFerrariDelta0`. -/
lemma printedFerrariDelta0_def (a b c d e : ℂ) : printedFerrariDelta0 a b c d e =
    ((quarticSParam a b c d e + Complex.sqrt (quarticSParam a b c d e ^ 2 -
      4 * quarticQParam a b c d e ^ 3)) / 2) ^ (1 / 3 : ℂ) := rfl
/-- Literal printed rotated cube-root branch $\Delta_0 e^{2 \pi n i / 3}$ for $n \in \mathbb{Z}$. -/
noncomputable def printedFerrariDelta0Rot (a b c d e : ℂ) (n : ℤ) : ℂ :=
  printedFerrariDelta0 a b c d e * Complex.exp (2 * Real.pi * n * Complex.I / 3)
/-- Definitional unfolding of `printedFerrariDelta0Rot`. -/
lemma printedFerrariDelta0Rot_def (a b c d e : ℂ) (n : ℤ) : printedFerrariDelta0Rot a b c d e n =
    printedFerrariDelta0 a b c d e * Complex.exp (2 * Real.pi * n * Complex.I / 3) := rfl
/-- Literal printed expression for $Q$ parameterized by a choice of $\Delta_0$. -/
noncomputable def printedFerrariQOf (a b c d e Δ₀ : ℂ) : ℂ := (1 / 2 : ℂ) * Complex.sqrt
  (-(2 / 3 : ℂ) * quarticP a b c + (1 / (3 * a)) * (Δ₀ + quarticQParam a b c d e / Δ₀))
/-- Definitional unfolding of `printedFerrariQOf`. -/
lemma printedFerrariQOf_def (a b c d e Δ₀ : ℂ) : printedFerrariQOf a b c d e Δ₀ =
    (1 / 2 : ℂ) * Complex.sqrt (-(2 / 3 : ℂ) * quarticP a b c +
      (1 / (3 * a)) * (Δ₀ + quarticQParam a b c d e / Δ₀)) := rfl
/-- Literal printed expression for $Q$ using `printedFerrariDelta0`. -/
noncomputable def printedFerrariQ (a b c d e : ℂ) : ℂ :=
  printedFerrariQOf a b c d e (printedFerrariDelta0 a b c d e)
/-- Definitional unfolding of `printedFerrariQ`. -/
lemma printedFerrariQ_def (a b c d e : ℂ) :
    printedFerrariQ a b c d e = printedFerrariQOf a b c d e (printedFerrariDelta0 a b c d e) := rfl
/-- Literal printed expression for $x_1$ parameterized by $Q$. -/
noncomputable def printedFerrariX1Of (a b c d Q : ℂ) : ℂ := -b / (4 * a) - Q +
  (1 / 2 : ℂ) * Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c + quarticS a b c d / Q)
/-- Definitional unfolding of `printedFerrariX1Of`. -/
lemma printedFerrariX1Of_def (a b c d Q : ℂ) : printedFerrariX1Of a b c d Q = -b / (4 * a) - Q +
    (1 / 2 : ℂ) * Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c + quarticS a b c d / Q) := rfl
/-- Literal printed expression for $x_2$ parameterized by $Q$. -/
noncomputable def printedFerrariX2Of (a b c d Q : ℂ) : ℂ := -b / (4 * a) - Q -
  (1 / 2 : ℂ) * Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c + quarticS a b c d / Q)
/-- Definitional unfolding of `printedFerrariX2Of`. -/
lemma printedFerrariX2Of_def (a b c d Q : ℂ) : printedFerrariX2Of a b c d Q = -b / (4 * a) - Q -
    (1 / 2 : ℂ) * Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c + quarticS a b c d / Q) := rfl
/-- Literal printed expression for $x_3$ parameterized by $Q$. -/
noncomputable def printedFerrariX3Of (a b c d Q : ℂ) : ℂ := -b / (4 * a) + Q +
  (1 / 2 : ℂ) * Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c - quarticS a b c d / Q)
/-- Definitional unfolding of `printedFerrariX3Of`. -/
lemma printedFerrariX3Of_def (a b c d Q : ℂ) : printedFerrariX3Of a b c d Q = -b / (4 * a) + Q +
    (1 / 2 : ℂ) * Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c - quarticS a b c d / Q) := rfl
/-- Literal printed expression for $x_4$ parameterized by $Q$. -/
noncomputable def printedFerrariX4Of (a b c d Q : ℂ) : ℂ := -b / (4 * a) + Q -
  (1 / 2 : ℂ) * Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c - quarticS a b c d / Q)
/-- Definitional unfolding of `printedFerrariX4Of`. -/
lemma printedFerrariX4Of_def (a b c d Q : ℂ) : printedFerrariX4Of a b c d Q = -b / (4 * a) + Q -
    (1 / 2 : ℂ) * Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c - quarticS a b c d / Q) := rfl
/-- Literal printed expression for $x_1$ using `printedFerrariQ`. -/
noncomputable def printedFerrariX1 (a b c d e : ℂ) : ℂ :=
  printedFerrariX1Of a b c d (printedFerrariQ a b c d e)
/-- Definitional unfolding of `printedFerrariX1`. -/
lemma printedFerrariX1_def (a b c d e : ℂ) :
    printedFerrariX1 a b c d e = printedFerrariX1Of a b c d (printedFerrariQ a b c d e) := rfl

private lemma complex_sqrt_real_sq {r : ℝ} (hr : 0 ≤ r) :
    Complex.sqrt (((r ^ 2 : ℝ) : ℂ)) = (r : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp only [Complex.ofReal_im, le_refl, ite_true, Complex.norm_real, Complex.ofReal_re,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
  rw [show (r ^ 2 + r ^ 2) / 2 = r ^ 2 by ring1, show (r ^ 2 - r ^ 2) / 2 = 0 by ring1,
    Real.sqrt_sq hr, Real.sqrt_zero]; simp

/-- Counterexample witnessing the $q = 0, s < 0$ degeneracy of the literal unguarded quartic
formulas on $X^4 - 3 X^2 + X - 3/4$: $q = 0$, $s = -189 < 0$, $\Delta_0 = 0$ on every rotated branch
(causing division by $0$ in $q / \Delta_0$), and none of the resulting totalized formulas
$x_1, x_2, x_3, x_4$ is a root of $X^4 - 3 X^2 + X - 3/4$. -/
theorem erratum_appendixB_neg_s_zero_q :
    let a : ℂ := 1; let b : ℂ := 0; let c : ℂ := -3; let d : ℂ := 1; let e : ℂ := -3 / 4
    a ≠ 0 ∧ quarticQParam a b c d e = 0 ∧ quarticSParam a b c d e = -189 ∧
      (∀ n : ℤ, printedFerrariDelta0Rot a b c d e n = 0) ∧
      (∀ n : ℤ,
        let Q := printedFerrariQOf a b c d e (printedFerrariDelta0Rot a b c d e n)
        (quarticPoly a b c d e).eval (printedFerrariX1Of a b c d Q) ≠ 0 ∧
        (quarticPoly a b c d e).eval (printedFerrariX2Of a b c d Q) ≠ 0 ∧
        (quarticPoly a b c d e).eval (printedFerrariX3Of a b c d Q) ≠ 0 ∧
        (quarticPoly a b c d e).eval (printedFerrariX4Of a b c d Q) ≠ 0) ∧
      (quarticPoly a b c d e).eval (printedFerrariX1 a b c d e) ≠ 0 := by
  intro a b c d e
  have hq : quarticQParam a b c d e = 0 := by rw [quarticQParam_def]; norm_num [a, b, c, d, e]
  have hs : quarticSParam a b c d e = -189 := by rw [quarticSParam_def]; norm_num [a, b, c, d, e]
  have hΔ : printedFerrariDelta0 a b c d e = 0 := by
    rw [printedFerrariDelta0_def, hq, hs,
      show (-189 : ℂ) ^ 2 - 4 * (0 : ℂ) ^ 3 = (((189 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; norm_num,
      complex_sqrt_real_sq (by norm_num : (0 : ℝ) ≤ 189)]; norm_num [Complex.zero_cpow]
  have hrot : ∀ n : ℤ, printedFerrariDelta0Rot a b c d e n = 0 := fun n ↦ by
    rw [printedFerrariDelta0Rot_def, hΔ, zero_mul]
  have hne : ∀ n : ℤ,
      let Q := printedFerrariQOf a b c d e (printedFerrariDelta0Rot a b c d e n)
      (quarticPoly a b c d e).eval (printedFerrariX1Of a b c d Q) ≠ 0 ∧
      (quarticPoly a b c d e).eval (printedFerrariX2Of a b c d Q) ≠ 0 ∧
      (quarticPoly a b c d e).eval (printedFerrariX3Of a b c d Q) ≠ 0 ∧
      (quarticPoly a b c d e).eval (printedFerrariX4Of a b c d Q) ≠ 0 := by
    intro n Q
    have hp : quarticP a b c = -3 := by rw [quarticP_def]; norm_num [a, b, c]
    have hS : quarticS a b c d = 1 := by rw [quarticS_def]; norm_num [a, b, c, d]
    have hQ2 : (2 * Q) ^ 2 = 2 := by
      rw [show Q = (1 / 2 : ℂ) * Complex.sqrt 2 by
        simp only [Q, printedFerrariQOf_def, hrot n, hq, hp, a]; norm_num,
        show (2 * ((1 / 2 : ℂ) * Complex.sqrt 2)) ^ 2 = Complex.sqrt 2 ^ 2 by ring1,
        complex_sqrt_sq]
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_pow (by decide : 2 ≠ 0)] at hQ2; norm_num at hQ2
    have hres_val : (ferrariResolventCubic (-3 : ℂ) 1 (-3 / 4)).toPoly.eval ((2 * Q) ^ 2) = 7 := by
      rw [hQ2, toPoly_ferrariResolventCubic]; simp; norm_num
    have hpoly_eq :
        quarticPoly a b c d e = X ^ 4 + C (-3 : ℂ) * X ^ 2 + C (1 : ℂ) * X + C (-3 / 4 : ℂ) := by
      simp only [quarticPoly_def, a, b, c, d, e, C_1, C_0, zero_mul, add_zero, one_mul]
    have hmul := mul_four_sq_depressed_quartic_eq (-3 : ℂ) 1 (-3 / 4) (2 * Q)
    rw [hres_val] at hmul
    set r₁ := Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c + quarticS a b c d / Q)
    set r₂ := Complex.sqrt (-4 * Q ^ 2 - 2 * quarticP a b c - quarticS a b c d / Q)
    have hQ_fac1 (x : ℂ) (hx : 2 * (2 * Q) * x ^ 2 + 2 * (2 * Q) ^ 2 * x +
        ((2 * Q) ^ 3 + (-3) * (2 * Q) - 1) = 0) : (quarticPoly a b c d e).eval x ≠ 0 := by
      intro hev; rw [hpoly_eq] at hev; have hm := congrArg (·.eval x) hmul
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, hev, mul_zero] at hm
      have h0 : 0 = -(7 : ℂ) := by linear_combination hm +
        (2 * (2 * Q) * x ^ 2 - 2 * (2 * Q) ^ 2 * x + ((2 * Q) ^ 3 - 3 * (2 * Q) + 1)) * hx
      norm_num at h0
    have hQ_fac2 (x : ℂ) (hx : 2 * (2 * Q) * x ^ 2 - 2 * (2 * Q) ^ 2 * x +
        ((2 * Q) ^ 3 + (-3) * (2 * Q) + 1) = 0) : (quarticPoly a b c d e).eval x ≠ 0 := by
      intro hev; rw [hpoly_eq] at hev; have hm := congrArg (·.eval x) hmul
      simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_C, hev, mul_zero] at hm
      have h0 : 0 = -(7 : ℂ) := by linear_combination hm +
        (2 * (2 * Q) * x ^ 2 + 2 * (2 * Q) ^ 2 * x + ((2 * Q) ^ 3 - 3 * (2 * Q) - 1)) * hx
      norm_num at h0
    have hr₁ : Q * r₁ ^ 2 = -4 * Q ^ 3 + 6 * Q + 1 := by
      rw [show r₁ ^ 2 = -4 * Q ^ 2 + 6 + 1 / Q by
        rw [complex_sqrt_sq, hp, hS]; ring1]; field_simp [hQ_ne]
    have hr₂ : Q * r₂ ^ 2 = -4 * Q ^ 3 + 6 * Q - 1 := by
      rw [show r₂ ^ 2 = -4 * Q ^ 2 + 6 - 1 / Q by
        rw [complex_sqrt_sq, hp, hS]; ring1]; field_simp [hQ_ne]
    refine ⟨hQ_fac1 _ ?_, hQ_fac1 _ ?_, hQ_fac2 _ ?_, hQ_fac2 _ ?_⟩
    · rw [show printedFerrariX1Of a b c d Q = -Q + (1 / 2 : ℂ) * r₁ by
        simp [printedFerrariX1Of_def, a, b, r₁]]; linear_combination hr₁
    · rw [show printedFerrariX2Of a b c d Q = -Q - (1 / 2 : ℂ) * r₁ by
        simp [printedFerrariX2Of_def, a, b, r₁]]; linear_combination hr₁
    · rw [show printedFerrariX3Of a b c d Q = Q + (1 / 2 : ℂ) * r₂ by
        simp [printedFerrariX3Of_def, a, b, r₂]]; linear_combination hr₂
    · rw [show printedFerrariX4Of a b c d Q = Q - (1 / 2 : ℂ) * r₂ by
        simp [printedFerrariX4Of_def, a, b, r₂]]; linear_combination hr₂
  refine ⟨one_ne_zero, hq, hs, hrot, hne, ?_⟩
  simpa only [printedFerrariX1_def, printedFerrariQ_def, printedFerrariDelta0Rot_def, Int.cast_zero,
    mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one] using (hne 0).1

/-- Counterexample witnessing the quadruple-root degeneracy on $X^4$: $p = S = q = s = 0$, every
rotated branch $\Delta_0 e^{2 \pi n i / 3} = 0$, and every branch produces $Q = 0$, causing
division by $Q = 0$ in $S / Q$. -/
theorem erratum_appendixB_quadruple_root :
    let a : ℂ := 1; let b : ℂ := 0; let c : ℂ := 0; let d : ℂ := 0; let e : ℂ := 0
    a ≠ 0 ∧ quarticP a b c = 0 ∧ quarticS a b c d = 0 ∧
      quarticQParam a b c d e = 0 ∧ quarticSParam a b c d e = 0 ∧
      (∀ n : ℤ, printedFerrariDelta0Rot a b c d e n = 0) ∧
      (∀ n : ℤ, printedFerrariQOf a b c d e (printedFerrariDelta0Rot a b c d e n) = 0) ∧
      (∀ i : Fin 4, ferrariRoots a b c d e i = 0) := by
  intro a b c d e
  have hp : quarticP a b c = 0 := by rw [quarticP_def]; norm_num [a, b, c]
  have hS : quarticS a b c d = 0 := by rw [quarticS_def]; norm_num [a, b, c, d]
  have hq : quarticQParam a b c d e = 0 := by rw [quarticQParam_def]; norm_num [a, b, c, d, e]
  have hs : quarticSParam a b c d e = 0 := by rw [quarticSParam_def]; norm_num [a, b, c, d, e]
  have hrot : ∀ n : ℤ, printedFerrariDelta0Rot a b c d e n = 0 := fun n ↦ by
    rw [printedFerrariDelta0Rot_def, printedFerrariDelta0_def, hq, hs]
    norm_num [Complex.zero_cpow]
  have hrep : ∀ i : Fin 4, ferrariRoots a b c d e i = 0 := by
    have hR : quarticR a b c d e = 0 := by rw [quarticR_def]; norm_num [a, b, c, d, e]
    have hQ0 : ferrariQ a b c d e = 0 := (ferrariQ_eq_zero_iff one_ne_zero b c d e).mpr ⟨hp, hS, hR⟩
    intro i
    fin_cases i <;> simp [ferrariX1_def, ferrariX2_def, ferrariX3_def, ferrariX4_def, hQ0, b]
  exact ⟨one_ne_zero, hp, hS, hq, hs, hrot,
    fun n ↦ by rw [printedFerrariQOf_def, hrot n, hq, hp]; norm_num, hrep⟩

/-- Counterexample for the triple-root $q = s = 0$ degeneracy on $(X - 1)^3 (X + 3)$:
every branch gives $\Delta_0 e^{2\pi n i/3} = 0$, whereas $z = -2 p / 3 = 4$ yields $Q = 1$
and exact roots $\{1, -3, 1, 1\}$. -/
theorem erratum_appendixB_triple_root :
    let a : ℂ := 1; let b : ℂ := 0; let c : ℂ := -6; let d : ℂ := 8; let e : ℂ := -3
    a ≠ 0 ∧ quarticPoly a b c d e = (X - C 1) ^ 3 * (X - C (-3)) ∧
      quarticQParam a b c d e = 0 ∧ quarticSParam a b c d e = 0 ∧
      (∀ n : ℤ, printedFerrariDelta0Rot a b c d e n = 0) ∧
      -(2 / 3 : ℂ) * quarticP a b c = 4 ∧
      (ferrariResolventCubic (quarticP a b c) (quarticS a b c d)
          (quarticR a b c d e)).toPoly.eval 4 = 0 ∧
      ferrariQ a b c d e = 1 ∧
      ferrariRoots a b c d e 0 = 1 ∧ ferrariRoots a b c d e 1 = -3 ∧
      ferrariRoots a b c d e 2 = 1 ∧ ferrariRoots a b c d e 3 = 1 := by
  intro a b c d e
  have hp : quarticP a b c = -6 := by rw [quarticP_def]; norm_num [a, b, c]
  have hS : quarticS a b c d = 8 := by rw [quarticS_def]; norm_num [a, b, c, d]
  have hq : quarticQParam a b c d e = 0 := by rw [quarticQParam_def]; norm_num [a, b, c, d, e]
  have hs : quarticSParam a b c d e = 0 := by rw [quarticSParam_def]; norm_num [a, b, c, d, e]
  have hrot : ∀ n : ℤ, printedFerrariDelta0Rot a b c d e n = 0 := fun n ↦ by
    rw [printedFerrariDelta0Rot_def, printedFerrariDelta0_def, hq, hs]
    norm_num [Complex.zero_cpow]
  have hp_val : -(2 / 3 : ℂ) * quarticP a b c = 4 := by rw [hp]; norm_num
  have hQ : ferrariQ a b c d e = 1 := by
    rw [ferrariQ_def, ferrariResolventZ_def, ite_eq_left ⟨hq, hs⟩, hp_val,
      show (4 : ℂ) = (((2 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; norm_num,
      complex_sqrt_real_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h16 : Complex.sqrt 16 = 4 := by
    rw [show (16 : ℂ) = (((4 : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; norm_num,
      complex_sqrt_real_sq (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  exact ⟨one_ne_zero,
    by simp only [quarticPoly_def, a, b, c, d, e, C_1, C_0, C_neg, C_ofNat]; ring1, hq, hs,
    hrot, hp_val,
    by rw [← hp_val]; exact eval_ferrariResolventCubic_neg_two_thirds_p_eq_zero one_ne_zero hq hs,
    hQ,
    by simp only [ferrariRoots_zero, ferrariX1_def, hQ, hp, hS, a, b]; norm_num [one_ne_zero, h16],
    by simp only [ferrariRoots_one, ferrariX2_def, hQ, hp, hS, a, b]; norm_num [one_ne_zero, h16],
    by simp only [ferrariRoots_two, ferrariX3_def, hQ, hp, hS, a, b]; norm_num [one_ne_zero],
    by simp only [ferrariRoots_three, ferrariX4_def, hQ, hp, hS, a, b]; norm_num [one_ne_zero]⟩

end PrintedAppendixBAndErrata

end Papers.arxiv_2403_08953
