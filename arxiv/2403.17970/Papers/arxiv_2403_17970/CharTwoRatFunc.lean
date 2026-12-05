module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Daniel Kawai and Bruno Leonardo Macedo Ferreira,
"Exploring Functional Identities: From Division Rings to Matrix Algebras",
arXiv:2403.17970 (v1), https://arxiv.org/abs/2403.17970v1.
Original paper copyright (c) 2024 Daniel Kawai and Bruno Leonardo Macedo Ferreira,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Algebra.DivisionRing.HuaIdentity
public import Mathlib.Algebra.Field.ZMod

/-!
# Characteristic-Two Inversion Identities on $\mathbb{Z}_2(t)$

This module formalizes the characteristic-$2$ division-ring reduction via Hua's identity, the
Frobenius-coordinate decomposition of rational functions over $\mathbb{Z}_2$, the two-parameter
classification of additive solutions to $x^{-1} f(x) + g(x^{-1}) = 0$ ($x \neq 0$) on
$\mathbb{Z}_2(t)$, and the non-perfection of $\mathbb{Z}_2(t)$, answering Question 1.2 in the
negative.

## Main declarations

- `DivisionRing.apply_mul_self_eq_mul_of_charP_two`,
  `DivisionRing.eq_of_inv_mul_add_inv_of_charP_two`,
  `DivisionRing.apply_mul_self_eq_mul_self_of_charP_two`: Hua's reduction on characteristic-$2$
  division rings showing $f(a b a) = a g(b)$, $f = g$, and $f(a b a) = a f(b)$.
- `RatFunc.comp_X_sq_zmod2`, `RatFunc.aeval_X_sq_zmod2`, `RatFunc.not_exists_sq_eq_X_zmod2`,
  `RatFunc.not_perfectField_zmod2`: polynomial squaring $P(t^2) = P(t)^2$, non-squareness of the
  indeterminate $t$, and non-perfection of $\mathbb{Z}_2(t)$.
- `RatFunc.existsUnique_sq_add_sq_mul_X`, `RatFunc.evenFrobCoord`, `RatFunc.oddFrobCoord`:
  unique Frobenius-basis representation $x = u^2 + v^2 t$ on $\mathbb{Z}_2(t)$ and its additive
  coordinate projections, together with fraction-compatibility identities.
- `RatFunc.charTwoInvAddHom`, `RatFunc.charTwoInvAddHom_div_aeval_X_sq`,
  `RatFunc.inv_mul_charTwoInvAddHom_add_inv`: explicit additive endomorphism parameterized by
  $(A, B) \in \mathbb{Z}_2(t)^2$ satisfying $x^{-1} f(x) + f(x^{-1}) = 0$ for $x \neq 0$.
- `RatFunc.apply_X_zpow_add_two`, `RatFunc.apply_aeval_X_sq_mul_X_even_zpow`,
  `RatFunc.apply_aeval_X_sq_mul_X_odd_zpow`: Laurent-monomial and polynomial recurrence formulas.
- `RatFunc.existsUnique_inv_mul_add_inv_zmod2`: existence and uniqueness of additive pairs
  $(f, g)$ on $\mathbb{Z}_2(t)$ with prescribed $(f(1), f(t)) = (A, B)$.
- `RatFunc.exists_charTwo_not_perfectField_inv_mul_add_inv`: existence of nonzero additive maps
  $f, g$ on the non-perfect characteristic-$2$ field $\mathbb{Z}_2(t)$ satisfying
  $x^{-1} f(x) + g(x^{-1}) = 0$ for all $x \neq 0$.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2403.17970v1`):
- Question 1.2 (`\label{q2}`): `RatFunc.not_perfectField_zmod2`,
  `RatFunc.exists_charTwo_not_perfectField_inv_mul_add_inv`
- Equation (`\label{14}`): `DivisionRing.apply_mul_self_eq_mul_of_charP_two`
- Equation (`\label{15}`): `DivisionRing.eq_of_inv_mul_add_inv_of_charP_two`,
  `DivisionRing.apply_mul_self_eq_mul_self_of_charP_two`
- Equation (`\label{16}`): `RatFunc.apply_X_zpow_add_two`
- Equation (`\label{18}`): `RatFunc.apply_aeval_X_sq_mul_X_even_zpow`,
  `RatFunc.apply_aeval_X_sq_mul_X_odd_zpow`
- Equation (`\label{17}`): `RatFunc.charTwoInvAddHom`, `RatFunc.charTwoInvAddHom_def`,
  `RatFunc.charTwoInvAddHom_apply`, `RatFunc.charTwoInvAddHom_one`, `RatFunc.charTwoInvAddHom_X`,
  `RatFunc.inv_mul_charTwoInvAddHom_add_inv`, `RatFunc.charTwoInvAddHom_div_aeval_X_sq`
- Equation (`\label{d3}`): `RatFunc.comp_X_sq_zmod2`, `RatFunc.aeval_X_sq_zmod2`
- Equations (`\label{d1}`, `\label{d2}`): `RatFunc.eq_of_div_aeval_X_sq_eq_even`,
  `RatFunc.eq_of_div_aeval_X_sq_eq_odd`
- Equations (`\label{ea1}`, `\label{ea2}`): `RatFunc.even_frob_div_eq_of_div_aeval_X_sq_eq`,
  `RatFunc.odd_frob_div_eq_of_div_aeval_X_sq_eq`, `RatFunc.existsUnique_sq_add_sq_mul_X`,
  `RatFunc.evenFrobCoord`, `RatFunc.oddFrobCoord`
- Theorem 2.3 (unlabelled theorem, lines 350–623): `RatFunc.existsUnique_inv_mul_add_inv_zmod2`
-/

@[expose] public section

namespace Papers.arxiv_2403_17970

section CharTwoDivisionRing

open _root_.DivisionRing

namespace DivisionRing

variable {D : Type*} [DivisionRing D] [CharP D 2]

/-- On a division ring $D$ of characteristic $2$, if additive maps $f, g : D \to+ D$ satisfy
$x^{-1} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in D$, then $f(a b a) = a g(b)$ holds for all
$a, b \in D$. -/
theorem apply_mul_self_eq_mul_of_charP_two {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → x⁻¹ * f x + g x⁻¹ = 0) (a b : D) :
    f (a * b * a) = a * g b := by
  have hf_eq : ∀ {x : D}, x ≠ 0 → f x = x * g x⁻¹ := fun {x} hx ↦ by
    have h0 := CharTwo.add_eq_zero.mp (hfg x hx)
    calc f x = x * (x⁻¹ * f x) := by rw [← mul_assoc, mul_inv_cancel₀ hx, one_mul]
      _ = x * g x⁻¹ := by rw [h0]
  have hg_eq : ∀ {x : D}, x ≠ 0 → g x⁻¹ = x⁻¹ * f x := fun {x} hx ↦
    (CharTwo.add_eq_zero.mp (hfg x hx)).symm
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hab : a * b = 1
  · have hba : b = a⁻¹ := by
      calc b = a⁻¹ * (a * b) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
        _ = a⁻¹ := by rw [hab, mul_one]
    rw [hab, one_mul, hba, hf_eq ha]
  · have hu : a + a * b * a ≠ 0 := by
      rw [← CharTwo.sub_eq_add]
      exact sub_mul_self_ne_zero ha hab
    have hv : b⁻¹ + a ≠ 0 := by
      rw [← CharTwo.sub_eq_add]
      exact inv_sub_ne_zero hb hab
    have hhua : (a + a * b * a)⁻¹ = a⁻¹ + (b⁻¹ + a)⁻¹ := by
      simpa only [CharTwo.sub_eq_add] using hua_identity ha hb hab
    have hinv_sum : (a⁻¹ + (b⁻¹ + a)⁻¹)⁻¹ = a + a * b * a := by
      rw [← hhua, inv_inv]
    have hstep : f (a * b * a) =
        f a + (a + a * b * a) * (g a⁻¹ + g (b⁻¹ + a)⁻¹) := by
      have hexpr : a * b * a = a + (a⁻¹ + (b⁻¹ + a)⁻¹)⁻¹ := by
        rw [hinv_sum, CharTwo.add_cancel_left]
      have hne_inv : (a⁻¹ + (b⁻¹ + a)⁻¹)⁻¹ ≠ 0 := by rw [hinv_sum]; exact hu
      rw [congrArg f hexpr, map_add, hf_eq hne_inv, inv_inv, hinv_sum, map_add]
    have ht1 : (a + a * b * a) * g a⁻¹ = f a + a * b * f a := by
      rw [hg_eq ha, add_mul, ← mul_assoc a a⁻¹, mul_inv_cancel₀ ha, one_mul,
        ← mul_assoc (a * b * a) a⁻¹, mul_assoc (a * b) a a⁻¹, mul_inv_cancel₀ ha, mul_one]
    have hfac : a + a * b * a = a * b * (b⁻¹ + a) := by
      simpa only [CharTwo.sub_eq_add] using sub_mul_self_eq_mul_inv_sub (a := a) hb
    have ht2 : (a + a * b * a) * g (b⁻¹ + a)⁻¹ = a * g b + a * b * f a := by
      rw [hg_eq hv, hfac, mul_assoc (a * b) (b⁻¹ + a), ← mul_assoc (b⁻¹ + a),
        mul_inv_cancel₀ hv, one_mul, map_add, mul_add, hf_eq (inv_ne_zero hb), inv_inv,
        mul_assoc a b, ← mul_assoc b b⁻¹, mul_inv_cancel₀ hb, one_mul]
    rw [hstep, mul_add, ht1, ht2]
    calc f a + (f a + a * b * f a + (a * g b + a * b * f a))
      _ = (f a + f a) + ((a * b * f a + a * b * f a) + a * g b) := by abel
      _ = a * g b := by
          rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_add, zero_add]

/-- On a division ring $D$ of characteristic $2$, any additive maps $f, g : D \to+ D$ satisfying
$x^{-1} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in D$ are equal. -/
theorem eq_of_inv_mul_add_inv_of_charP_two {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → x⁻¹ * f x + g x⁻¹ = 0) : f = g := by
  ext b
  simpa only [one_mul, mul_one] using apply_mul_self_eq_mul_of_charP_two hfg 1 b

/-- On a division ring $D$ of characteristic $2$, if additive maps $f, g : D \to+ D$ satisfy
$x^{-1} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in D$, then $f(a b a) = a f(b)$ holds for all
$a, b \in D$. -/
theorem apply_mul_self_eq_mul_self_of_charP_two {f g : D →+ D}
    (hfg : ∀ x : D, x ≠ 0 → x⁻¹ * f x + g x⁻¹ = 0) (a b : D) :
    f (a * b * a) = a * f b := by
  rw [apply_mul_self_eq_mul_of_charP_two hfg a b, eq_of_inv_mul_add_inv_of_charP_two hfg]

end DivisionRing

end CharTwoDivisionRing

section CharTwoRatFunc

open scoped Polynomial

namespace RatFunc

private lemma zmod2_sq_eq_self (a : ZMod 2) : a ^ 2 = a := by
  fin_cases a
  · exact zero_pow two_ne_zero
  · exact one_pow 2

/-- Over $\mathbb{Z}_2$, substituting $X^2$ into any polynomial $P \in \mathbb{Z}_2[X]$ equals the
square $P^2$. -/
theorem comp_X_sq_zmod2 (P : (ZMod 2)[X]) : P.comp (Polynomial.X ^ 2) = P ^ 2 := by
  change Polynomial.expand (ZMod 2) 2 P = P ^ 2
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, CharTwo.add_sq]
  | monomial n a =>
    rw [Polynomial.expand_monomial, ← Polynomial.C_mul_X_pow_eq_monomial,
      ← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
      ← map_pow, zmod2_sq_eq_self]

/-- Evaluating any polynomial $P \in \mathbb{Z}_2[X]$ at $t^2 \in \mathbb{Z}_2(t)$ equals the
square of its evaluation at $t \in \mathbb{Z}_2(t)$. -/
theorem aeval_X_sq_zmod2 (P : (ZMod 2)[X]) :
    Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P =
      (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P) ^ 2 := by
  rw [← Polynomial.expand_aeval 2 P (RatFunc.X : RatFunc (ZMod 2))]
  have hexp : Polynomial.expand (ZMod 2) 2 P = P ^ 2 := comp_X_sq_zmod2 P
  rw [hexp, map_pow]

/-- The indeterminate $t \in \mathbb{Z}_2(t)$ is not a square in $\mathbb{Z}_2(t)$. -/
theorem not_exists_sq_eq_X_zmod2 : ¬ ∃ u : RatFunc (ZMod 2), u ^ 2 = RatFunc.X := by
  rintro ⟨u, hu⟩
  have hnum : u.num ≠ 0 := fun h0 ↦ by
    have hu0 : u = 0 := by rw [← RatFunc.num_div_denom u, h0, map_zero, zero_div]
    rw [hu0, zero_pow two_ne_zero] at hu
    exact RatFunc.X_ne_zero hu.symm
  have hd : u.denom ≠ 0 := RatFunc.denom_ne_zero u
  have hd_map : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (u.denom ^ 2) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hd)
  have hdiv : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (u.num ^ 2) /
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) (u.denom ^ 2) =
      algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Polynomial.X := by
    rw [map_pow, map_pow, ← div_pow, RatFunc.num_div_denom, hu, RatFunc.algebraMap_X]
  have hpoly : u.num ^ 2 = Polynomial.X * u.denom ^ 2 :=
    RatFunc.algebraMap_injective (ZMod 2)
      (by rw [map_mul, ← (div_eq_iff hd_map).mp hdiv])
  have hdeg := congrArg Polynomial.natDegree hpoly
  rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul Polynomial.X_ne_zero (pow_ne_zero 2 hd),
    Polynomial.natDegree_X, Polynomial.natDegree_pow] at hdeg
  omega

/-- The rational function field $\mathbb{Z}_2(t)$ is not a perfect field. -/
theorem not_perfectField_zmod2 : ¬ PerfectField (RatFunc (ZMod 2)) := by
  intro hperf
  have : PerfectRing (RatFunc (ZMod 2)) 2 := PerfectField.toPerfectRing (p := 2)
  obtain ⟨u, hu⟩ := surjective_frobenius (RatFunc (ZMod 2)) 2 RatFunc.X
  exact not_exists_sq_eq_X_zmod2 ⟨u, hu⟩

private lemma poly_even_odd_decomp_zmod2 (U : (ZMod 2)[X]) :
    ∃ P Q : (ZMod 2)[X], U = P ^ 2 + Q ^ 2 * Polynomial.X := by
  induction U using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P₁, Q₁, rfl⟩ := hp
    obtain ⟨P₂, Q₂, rfl⟩ := hq
    refine ⟨P₁ + P₂, Q₁ + Q₂, ?_⟩
    rw [CharTwo.add_sq, CharTwo.add_sq]
    ring
  | monomial n a =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine ⟨Polynomial.monomial k a, 0, ?_⟩
      rw [zero_pow two_ne_zero, zero_mul, add_zero, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← pow_mul, mul_comm k 2, ← map_pow,
        zmod2_sq_eq_self]
    · refine ⟨0, Polynomial.monomial k a, ?_⟩
      rw [zero_pow two_ne_zero, zero_add, ← Polynomial.C_mul_X_pow_eq_monomial,
        ← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← pow_mul, mul_comm k 2, ← map_pow,
        zmod2_sq_eq_self, mul_assoc, ← pow_succ]

private lemma eq_zero_of_sq_add_sq_mul_X_eq_zero {u v : RatFunc (ZMod 2)}
    (h : u ^ 2 + v ^ 2 * RatFunc.X = 0) : u = 0 ∧ v = 0 := by
  have hv : v = 0 := by
    by_contra hv0
    apply not_exists_sq_eq_X_zmod2
    refine ⟨u / v, ?_⟩
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hv0), mul_comm]
    exact CharTwo.add_eq_zero.mp h
  rw [hv, zero_pow two_ne_zero, zero_mul, add_zero, sq_eq_zero_iff] at h
  exact ⟨h, hv⟩

private lemma eq_of_sq_add_sq_mul_X_eq {u₁ v₁ u₂ v₂ : RatFunc (ZMod 2)}
    (h : u₁ ^ 2 + v₁ ^ 2 * RatFunc.X = u₂ ^ 2 + v₂ ^ 2 * RatFunc.X) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have h0 : (u₁ + u₂) ^ 2 + (v₁ + v₂) ^ 2 * RatFunc.X = 0 := by
    rw [CharTwo.add_sq, CharTwo.add_sq, add_mul]
    have hsum := CharTwo.add_eq_zero.mpr h
    calc u₁ ^ 2 + u₂ ^ 2 + (v₁ ^ 2 * RatFunc.X + v₂ ^ 2 * RatFunc.X)
      _ = (u₁ ^ 2 + v₁ ^ 2 * RatFunc.X) + (u₂ ^ 2 + v₂ ^ 2 * RatFunc.X) := by abel
      _ = 0 := hsum
  obtain ⟨hu, hv⟩ := eq_zero_of_sq_add_sq_mul_X_eq_zero h0
  exact ⟨CharTwo.add_eq_zero.mp hu, CharTwo.add_eq_zero.mp hv⟩

private lemma frob_num_sq_add_sq_mul_X (p q r s : RatFunc (ZMod 2)) :
    (p * r + q * s * RatFunc.X) ^ 2 + (p * s + q * r) ^ 2 * RatFunc.X =
      (p ^ 2 + q ^ 2 * RatFunc.X) * (r ^ 2 + s ^ 2 * RatFunc.X) := by
  rw [CharTwo.add_sq, CharTwo.add_sq]
  ring

/-- Every rational function $x \in \mathbb{Z}_2(t)$ admits a unique representation
$x = u^2 + v^2 t$ with $u, v \in \mathbb{Z}_2(t)$. -/
theorem existsUnique_sq_add_sq_mul_X (x : RatFunc (ZMod 2)) :
    ∃! uv : RatFunc (ZMod 2) × RatFunc (ZMod 2),
      x = uv.1 ^ 2 + uv.2 ^ 2 * RatFunc.X := by
  obtain ⟨P, Q, hnum⟩ := poly_even_odd_decomp_zmod2 x.num
  obtain ⟨R, S, hden⟩ := poly_even_odd_decomp_zmod2 x.denom
  let p : RatFunc (ZMod 2) := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) P
  let q : RatFunc (ZMod 2) := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Q
  let r : RatFunc (ZMod 2) := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) R
  let s : RatFunc (ZMod 2) := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) S
  let d : RatFunc (ZMod 2) := r ^ 2 + s ^ 2 * RatFunc.X
  have hd_eq : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) x.denom = d := by
    rw [hden, map_add, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
  have hn_eq : algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) x.num =
      p ^ 2 + q ^ 2 * RatFunc.X := by
    rw [hnum, map_add, map_mul, map_pow, map_pow, RatFunc.algebraMap_X]
  have hd0 : d ≠ 0 := by
    rw [← hd_eq]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero x)
  let u : RatFunc (ZMod 2) := (p * r + q * s * RatFunc.X) / d
  let v : RatFunc (ZMod 2) := (p * s + q * r) / d
  have hcalc : (p * r + q * s * RatFunc.X) ^ 2 + (p * s + q * r) ^ 2 * RatFunc.X =
      (p ^ 2 + q ^ 2 * RatFunc.X) * d := frob_num_sq_add_sq_mul_X p q r s
  have hx_uv : x = u ^ 2 + v ^ 2 * RatFunc.X := by
    have hx_div : x = (p ^ 2 + q ^ 2 * RatFunc.X) / d := by
      rw [← RatFunc.num_div_denom x, hn_eq, hd_eq]
    dsimp only [u, v]
    rw [div_pow, div_pow, div_mul_eq_mul_div, ← add_div, hcalc, sq d,
      mul_div_mul_right _ _ hd0, ← hx_div]
  refine ⟨(u, v), hx_uv, fun ⟨u', v'⟩ huv' ↦ ?_⟩
  obtain ⟨hu, hv⟩ := eq_of_sq_add_sq_mul_X_eq (huv'.symm.trans hx_uv)
  exact Prod.ext hu hv

/-- The even Frobenius coordinate $u \in \mathbb{Z}_2(t)$ in the unique decomposition
$x = u^2 + v^2 t$ of $x \in \mathbb{Z}_2(t)$. -/
noncomputable def evenFrobCoord (x : RatFunc (ZMod 2)) : RatFunc (ZMod 2) :=
  (existsUnique_sq_add_sq_mul_X x).choose.1

/-- Definitional unfolding of `RatFunc.evenFrobCoord`. -/
lemma evenFrobCoord_def (x : RatFunc (ZMod 2)) :
    evenFrobCoord x = (existsUnique_sq_add_sq_mul_X x).choose.1 := rfl

/-- The odd Frobenius coordinate $v \in \mathbb{Z}_2(t)$ in the unique decomposition
$x = u^2 + v^2 t$ of $x \in \mathbb{Z}_2(t)$. -/
noncomputable def oddFrobCoord (x : RatFunc (ZMod 2)) : RatFunc (ZMod 2) :=
  (existsUnique_sq_add_sq_mul_X x).choose.2

/-- Definitional unfolding of `RatFunc.oddFrobCoord`. -/
lemma oddFrobCoord_def (x : RatFunc (ZMod 2)) :
    oddFrobCoord x = (existsUnique_sq_add_sq_mul_X x).choose.2 := rfl

/-- Every $x \in \mathbb{Z}_2(t)$ equals `(evenFrobCoord x) ^ 2 + (oddFrobCoord x) ^ 2 * X`. -/
theorem sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X (x : RatFunc (ZMod 2)) :
    evenFrobCoord x ^ 2 + oddFrobCoord x ^ 2 * RatFunc.X = x :=
  (existsUnique_sq_add_sq_mul_X x).choose_spec.1.symm

/-- Characterization of `RatFunc.evenFrobCoord` and `RatFunc.oddFrobCoord`: a pair $(u, v)$
satisfies $x = u^2 + v^2 t$ if and only if $u = \mathrm{evenFrobCoord}(x)$ and
$v = \mathrm{oddFrobCoord}(x)$. -/
theorem evenFrobCoord_and_oddFrobCoord_eq_iff {x u v : RatFunc (ZMod 2)} :
    evenFrobCoord x = u ∧ oddFrobCoord x = v ↔ x = u ^ 2 + v ^ 2 * RatFunc.X := by
  refine ⟨fun ⟨hu, hv⟩ ↦ by rw [← hu, ← hv, sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X],
    fun hx ↦ ?_⟩
  have heq := (existsUnique_sq_add_sq_mul_X x).choose_spec.2 (u, v) hx
  exact ⟨congrArg Prod.fst heq.symm, congrArg Prod.snd heq.symm⟩

@[simp, grind =] lemma evenFrobCoord_zero : evenFrobCoord 0 = 0 :=
  (evenFrobCoord_and_oddFrobCoord_eq_iff (v := 0).mpr (by simp)).1

@[simp, grind =] lemma oddFrobCoord_zero : oddFrobCoord 0 = 0 :=
  (evenFrobCoord_and_oddFrobCoord_eq_iff (u := 0).mpr (by simp)).2

@[simp, grind =] lemma evenFrobCoord_one : evenFrobCoord 1 = 1 :=
  (evenFrobCoord_and_oddFrobCoord_eq_iff (v := 0).mpr (by simp)).1

@[simp, grind =] lemma oddFrobCoord_one : oddFrobCoord 1 = 0 :=
  (evenFrobCoord_and_oddFrobCoord_eq_iff (u := 1).mpr (by simp)).2

@[simp, grind =] lemma evenFrobCoord_X : evenFrobCoord RatFunc.X = 0 :=
  (evenFrobCoord_and_oddFrobCoord_eq_iff (v := 1).mpr (by simp)).1

@[simp, grind =] lemma oddFrobCoord_X : oddFrobCoord RatFunc.X = 1 :=
  (evenFrobCoord_and_oddFrobCoord_eq_iff (u := 0).mpr (by simp)).2

@[simp, grind =] lemma evenFrobCoord_add (x y : RatFunc (ZMod 2)) :
    evenFrobCoord (x + y) = evenFrobCoord x + evenFrobCoord y := by
  refine (evenFrobCoord_and_oddFrobCoord_eq_iff
    (v := oddFrobCoord x + oddFrobCoord y).mpr ?_).1
  rw [CharTwo.add_sq, CharTwo.add_sq, add_mul]
  calc x + y
    _ = (evenFrobCoord x ^ 2 + oddFrobCoord x ^ 2 * RatFunc.X) +
        (evenFrobCoord y ^ 2 + oddFrobCoord y ^ 2 * RatFunc.X) := by
        rw [sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X,
          sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X]
    _ = evenFrobCoord x ^ 2 + evenFrobCoord y ^ 2 +
        (oddFrobCoord x ^ 2 * RatFunc.X + oddFrobCoord y ^ 2 * RatFunc.X) := by abel

@[simp, grind =] lemma oddFrobCoord_add (x y : RatFunc (ZMod 2)) :
    oddFrobCoord (x + y) = oddFrobCoord x + oddFrobCoord y := by
  refine (evenFrobCoord_and_oddFrobCoord_eq_iff
    (u := evenFrobCoord x + evenFrobCoord y).mpr ?_).2
  rw [CharTwo.add_sq, CharTwo.add_sq, add_mul]
  calc x + y
    _ = (evenFrobCoord x ^ 2 + oddFrobCoord x ^ 2 * RatFunc.X) +
        (evenFrobCoord y ^ 2 + oddFrobCoord y ^ 2 * RatFunc.X) := by
        rw [sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X,
          sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X]
    _ = evenFrobCoord x ^ 2 + evenFrobCoord y ^ 2 +
        (oddFrobCoord x ^ 2 * RatFunc.X + oddFrobCoord y ^ 2 * RatFunc.X) := by abel

/-- For every nonzero $x \in \mathbb{Z}_2(t)$, the even Frobenius coordinate of $x^{-1}$ equals
$x^{-1} \cdot \mathrm{evenFrobCoord}(x)$. -/
lemma evenFrobCoord_inv {x : RatFunc (ZMod 2)} (hx : x ≠ 0) :
    evenFrobCoord x⁻¹ = x⁻¹ * evenFrobCoord x := by
  refine (evenFrobCoord_and_oddFrobCoord_eq_iff
    (v := x⁻¹ * oddFrobCoord x).mpr ?_).1
  rw [mul_pow, mul_pow, mul_assoc (x⁻¹ ^ 2), ← mul_add,
    sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X, sq, mul_assoc x⁻¹, inv_mul_cancel₀ hx, mul_one]

/-- For every nonzero $x \in \mathbb{Z}_2(t)$, the odd Frobenius coordinate of $x^{-1}$ equals
$x^{-1} \cdot \mathrm{oddFrobCoord}(x)$. -/
lemma oddFrobCoord_inv {x : RatFunc (ZMod 2)} (hx : x ≠ 0) :
    oddFrobCoord x⁻¹ = x⁻¹ * oddFrobCoord x := by
  refine (evenFrobCoord_and_oddFrobCoord_eq_iff
    (u := x⁻¹ * evenFrobCoord x).mpr ?_).2
  rw [mul_pow, mul_pow, mul_assoc (x⁻¹ ^ 2), ← mul_add,
    sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X, sq, mul_assoc x⁻¹, inv_mul_cancel₀ hx, mul_one]

/-- Explicit formula for `RatFunc.evenFrobCoord` on a rational expression
$\frac{P(t^2) + Q(t^2) t}{R(t^2) + S(t^2) t}$ over $\mathbb{Z}_2$. -/
theorem evenFrobCoord_div_aeval_X_sq (P Q R S : (ZMod 2)[X]) :
    evenFrobCoord
        ((Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
            Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X) /
          (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
            Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X)) =
      (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R +
        Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X) := by
  let p := Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P
  let q := Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q
  let r := Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R
  let s := Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S
  let d := Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
      Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X
  by_cases hd : d = 0
  · simp [d, hd]
  · refine (evenFrobCoord_and_oddFrobCoord_eq_iff (v := (p * s + q * r) / d).mpr ?_).1
    have hd_sq : d = r ^ 2 + s ^ 2 * RatFunc.X := by
      dsimp only [d, r, s]
      rw [aeval_X_sq_zmod2, aeval_X_sq_zmod2]
    have hn_sq : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
        Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X =
        p ^ 2 + q ^ 2 * RatFunc.X := by
      dsimp only [p, q]
      rw [aeval_X_sq_zmod2, aeval_X_sq_zmod2]
    have hcalc : (p * r + q * s * RatFunc.X) ^ 2 + (p * s + q * r) ^ 2 * RatFunc.X =
        (p ^ 2 + q ^ 2 * RatFunc.X) * d := by
      rw [hd_sq]
      exact frob_num_sq_add_sq_mul_X p q r s
    change (Polynomial.aeval (RatFunc.X ^ 2) P + Polynomial.aeval (RatFunc.X ^ 2) Q * RatFunc.X) /
        d = ((p * r + q * s * RatFunc.X) / d) ^ 2 + ((p * s + q * r) / d) ^ 2 * RatFunc.X
    rw [hn_sq, div_pow, div_pow, div_mul_eq_mul_div, ← add_div, hcalc, sq d,
      mul_div_mul_right _ _ hd]

/-- Explicit formula for `RatFunc.oddFrobCoord` on a rational expression
$\frac{P(t^2) + Q(t^2) t}{R(t^2) + S(t^2) t}$ over $\mathbb{Z}_2$. -/
theorem oddFrobCoord_div_aeval_X_sq (P Q R S : (ZMod 2)[X]) :
    oddFrobCoord
        ((Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
            Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X) /
          (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
            Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X)) =
      (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S +
        Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X) := by
  let p := Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P
  let q := Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q
  let r := Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R
  let s := Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S
  let d := Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
      Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X
  by_cases hd : d = 0
  · simp [d, hd]
  · refine (evenFrobCoord_and_oddFrobCoord_eq_iff (u := (p * r + q * s * RatFunc.X) / d).mpr ?_).2
    have hd_sq : d = r ^ 2 + s ^ 2 * RatFunc.X := by
      dsimp only [d, r, s]
      rw [aeval_X_sq_zmod2, aeval_X_sq_zmod2]
    have hn_sq : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
        Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X =
        p ^ 2 + q ^ 2 * RatFunc.X := by
      dsimp only [p, q]
      rw [aeval_X_sq_zmod2, aeval_X_sq_zmod2]
    have hcalc : (p * r + q * s * RatFunc.X) ^ 2 + (p * s + q * r) ^ 2 * RatFunc.X =
        (p ^ 2 + q ^ 2 * RatFunc.X) * d := by
      rw [hd_sq]
      exact frob_num_sq_add_sq_mul_X p q r s
    change (Polynomial.aeval (RatFunc.X ^ 2) P + Polynomial.aeval (RatFunc.X ^ 2) Q * RatFunc.X) /
        d = ((p * r + q * s * RatFunc.X) / d) ^ 2 + ((p * s + q * r) / d) ^ 2 * RatFunc.X
    rw [hn_sq, div_pow, div_pow, div_mul_eq_mul_div, ← add_div, hcalc, sq d,
      mul_div_mul_right _ _ hd]

/-- Even-part polynomial compatibility over $\mathbb{Z}_2$: if two rational fractions
$\frac{P(t^2) + Q(t^2) t}{R(t^2) + S(t^2) t}$ and
$\frac{\hat{P}(t^2) + \hat{Q}(t^2) t}{\hat{R}(t^2) + \hat{S}(t^2) t}$ with nonzero denominators are
equal in $\mathbb{Z}_2(t)$, then $P \hat{R} + Q \hat{S} X = \hat{P} R + \hat{Q} S X$ in
$\mathbb{Z}_2[X]$. -/
theorem eq_of_div_aeval_X_sq_eq_even {P P' Q Q' R R' S S' : (ZMod 2)[X]}
    (hRS : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
      Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X ≠ 0)
    (hRS' : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R' +
      Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S' * RatFunc.X ≠ 0)
    (heq : (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X) =
      (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q' * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S' * RatFunc.X)) :
    P * R' + Q * S' * Polynomial.X = P' * R + Q' * S * Polynomial.X := by
  have hcross := (div_eq_div_iff hRS hRS').mp heq
  simp only [aeval_X_sq_zmod2, RatFunc.aeval_X_left_eq_algebraMap] at hcross
  let p := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) P
  let p' := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) P'
  let q := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Q
  let q' := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Q'
  let r := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) R
  let r' := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) R'
  let s := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) S
  let s' := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) S'
  have hsq : (p * r' + q * s' * RatFunc.X) ^ 2 + (p * s' + q * r') ^ 2 * RatFunc.X =
      (p' * r + q' * s * RatFunc.X) ^ 2 + (p' * s + q' * r) ^ 2 * RatFunc.X := by
    rw [frob_num_sq_add_sq_mul_X, frob_num_sq_add_sq_mul_X]
    exact hcross
  have heven := (eq_of_sq_add_sq_mul_X_eq hsq).1
  apply RatFunc.algebraMap_injective (ZMod 2)
  simpa only [map_add, map_mul, RatFunc.algebraMap_X, p, p', q, q', r, r', s, s'] using heven

/-- Odd-part polynomial compatibility over $\mathbb{Z}_2$: if two rational fractions
$\frac{P(t^2) + Q(t^2) t}{R(t^2) + S(t^2) t}$ and
$\frac{\hat{P}(t^2) + \hat{Q}(t^2) t}{\hat{R}(t^2) + \hat{S}(t^2) t}$ with nonzero denominators are
equal in $\mathbb{Z}_2(t)$, then $P \hat{S} + Q \hat{R} = \hat{P} S + \hat{Q} R$ in
$\mathbb{Z}_2[X]$. -/
theorem eq_of_div_aeval_X_sq_eq_odd {P P' Q Q' R R' S S' : (ZMod 2)[X]}
    (hRS : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
      Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X ≠ 0)
    (hRS' : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R' +
      Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S' * RatFunc.X ≠ 0)
    (heq : (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X) =
      (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q' * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S' * RatFunc.X)) :
    P * S' + Q * R' = P' * S + Q' * R := by
  have hcross := (div_eq_div_iff hRS hRS').mp heq
  simp only [aeval_X_sq_zmod2, RatFunc.aeval_X_left_eq_algebraMap] at hcross
  let p := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) P
  let p' := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) P'
  let q := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Q
  let q' := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) Q'
  let r := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) R
  let r' := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) R'
  let s := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) S
  let s' := algebraMap (ZMod 2)[X] (RatFunc (ZMod 2)) S'
  have hsq : (p * r' + q * s' * RatFunc.X) ^ 2 + (p * s' + q * r') ^ 2 * RatFunc.X =
      (p' * r + q' * s * RatFunc.X) ^ 2 + (p' * s + q' * r) ^ 2 * RatFunc.X := by
    rw [frob_num_sq_add_sq_mul_X, frob_num_sq_add_sq_mul_X]
    exact hcross
  have hodd := (eq_of_sq_add_sq_mul_X_eq hsq).2
  apply RatFunc.algebraMap_injective (ZMod 2)
  simpa only [map_add, map_mul, p, p', q, q', r, r', s, s'] using hodd

/-- Well-definedness of the even rational coordinate formula: whenever two representations
$\frac{P(t^2) + Q(t^2) t}{R(t^2) + S(t^2) t} = \frac{\hat{P}(t^2) + \hat{Q}(t^2) t}{\hat{R}(t^2) +
\hat{S}(t^2) t}$ agree in $\mathbb{Z}_2(t)$, their even Frobenius coordinate fractions
$\frac{P(t) R(t) + Q(t) S(t) t}{R(t^2) + S(t^2) t}$ and
$\frac{\hat{P}(t) \hat{R}(t) + \hat{Q}(t) \hat{S}(t) t}{\hat{R}(t^2) + \hat{S}(t^2) t}$ coincide. -/
theorem even_frob_div_eq_of_div_aeval_X_sq_eq {P P' Q Q' R R' S S' : (ZMod 2)[X]}
    (heq : (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X) =
      (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q' * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S' * RatFunc.X)) :
    (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R +
        Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X) =
      (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P' *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R' +
        Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q' *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S' * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S' * RatFunc.X) := by
  rw [← evenFrobCoord_div_aeval_X_sq, ← evenFrobCoord_div_aeval_X_sq, heq]

/-- Well-definedness of the odd rational coordinate formula: whenever two representations
$\frac{P(t^2) + Q(t^2) t}{R(t^2) + S(t^2) t} = \frac{\hat{P}(t^2) + \hat{Q}(t^2) t}{\hat{R}(t^2) +
\hat{S}(t^2) t}$ agree in $\mathbb{Z}_2(t)$, their odd Frobenius coordinate fractions
$\frac{P(t) S(t) + Q(t) R(t)}{R(t^2) + S(t^2) t}$ and
$\frac{\hat{P}(t) \hat{S}(t) + \hat{Q}(t) \hat{R}(t)}{\hat{R}(t^2) + \hat{S}(t^2) t}$ coincide. -/
theorem odd_frob_div_eq_of_div_aeval_X_sq_eq {P P' Q Q' R R' S S' : (ZMod 2)[X]}
    (heq : (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X) =
      (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q' * RatFunc.X) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S' * RatFunc.X)) :
    (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S +
        Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R) /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X) =
      (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P' *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S' +
        Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q' *
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R') /
        (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R' +
          Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S' * RatFunc.X) := by
  rw [← oddFrobCoord_div_aeval_X_sq, ← oddFrobCoord_div_aeval_X_sq, heq]

/-- The additive endomorphism on $\mathbb{Z}_2(t)$ parameterized by $A, B \in \mathbb{Z}_2(t)$,
sending $x = u^2 + v^2 t$ to $u A + v B$. -/
noncomputable def charTwoInvAddHom (A B : RatFunc (ZMod 2)) :
    RatFunc (ZMod 2) →+ RatFunc (ZMod 2) where
  toFun x := evenFrobCoord x * A + oddFrobCoord x * B
  map_zero' := by simp
  map_add' x y := by
    rw [evenFrobCoord_add, oddFrobCoord_add, add_mul, add_mul]
    abel

/-- Definitional unfolding of `RatFunc.charTwoInvAddHom`. -/
lemma charTwoInvAddHom_def (A B : RatFunc (ZMod 2)) :
    charTwoInvAddHom A B =
      { toFun := fun x ↦ evenFrobCoord x * A + oddFrobCoord x * B
        map_zero' := by simp
        map_add' := fun x y ↦ by
          rw [evenFrobCoord_add, oddFrobCoord_add, add_mul, add_mul]; abel } := rfl

@[simp, grind =] lemma charTwoInvAddHom_apply (A B x : RatFunc (ZMod 2)) :
    charTwoInvAddHom A B x = evenFrobCoord x * A + oddFrobCoord x * B := rfl

/-- Evaluating `RatFunc.charTwoInvAddHom A B` at $1$ recovers $A$. -/
@[grind =] lemma charTwoInvAddHom_one (A B : RatFunc (ZMod 2)) :
    charTwoInvAddHom A B 1 = A := by
  simp

/-- Evaluating `RatFunc.charTwoInvAddHom A B` at the indeterminate $t$ recovers $B$. -/
@[grind =] lemma charTwoInvAddHom_X (A B : RatFunc (ZMod 2)) :
    charTwoInvAddHom A B RatFunc.X = B := by
  simp

/-- For any $A, B \in \mathbb{Z}_2(t)$, the additive map `RatFunc.charTwoInvAddHom A B` satisfies
$x^{-1} f(x) + f(x^{-1}) = 0$ for every nonzero $x \in \mathbb{Z}_2(t)$. -/
theorem inv_mul_charTwoInvAddHom_add_inv (A B : RatFunc (ZMod 2)) {x : RatFunc (ZMod 2)}
    (hx : x ≠ 0) :
    x⁻¹ * charTwoInvAddHom A B x + charTwoInvAddHom A B x⁻¹ = 0 := by
  rw [charTwoInvAddHom_apply, charTwoInvAddHom_apply, evenFrobCoord_inv hx, oddFrobCoord_inv hx,
    mul_add, mul_assoc, mul_assoc, CharTwo.add_self_eq_zero]

/-- Explicit rational-fraction evaluation formula for `RatFunc.charTwoInvAddHom`: on
$\frac{P(t^2) + Q(t^2) t}{R(t^2) + S(t^2) t}$, the map evaluates to
$\frac{P(t) R(t) + Q(t) S(t) t}{R(t^2) + S(t^2) t} A +
\frac{P(t) S(t) + Q(t) R(t)}{R(t^2) + S(t^2) t} B$. -/
theorem charTwoInvAddHom_div_aeval_X_sq (A B : RatFunc (ZMod 2)) (P Q R S : (ZMod 2)[X]) :
    charTwoInvAddHom A B
        ((Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P +
            Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) Q * RatFunc.X) /
          (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
            Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X)) =
      ((Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P *
            Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R +
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q *
            Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S * RatFunc.X) /
          (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
            Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X)) * A +
        ((Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P *
            Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) S +
          Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) Q *
            Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) R) /
          (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) R +
            Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) S * RatFunc.X)) * B := by
  rw [charTwoInvAddHom_apply, evenFrobCoord_div_aeval_X_sq, oddFrobCoord_div_aeval_X_sq]

/-- On $\mathbb{Z}_2(t)$, if additive maps $f, g : \mathbb{Z}_2(t) \to+ \mathbb{Z}_2(t)$ satisfy
$x^{-1} f(x) + g(x^{-1}) = 0$ for every nonzero $x$, then $f(a^2 b) = a f(b)$ holds for all
$a, b \in \mathbb{Z}_2(t)$. -/
private lemma apply_sq_mul_zmod2 {f g : RatFunc (ZMod 2) →+ RatFunc (ZMod 2)}
    (hfg : ∀ x : RatFunc (ZMod 2), x ≠ 0 → x⁻¹ * f x + g x⁻¹ = 0)
    (a b : RatFunc (ZMod 2)) :
    f (a ^ 2 * b) = a * f b := by
  have heq : a ^ 2 * b = a * b * a := by ring
  rw [heq]
  exact DivisionRing.apply_mul_self_eq_mul_self_of_charP_two hfg a b

/-- On $\mathbb{Z}_2(t)$, if additive maps $f, g : \mathbb{Z}_2(t) \to+ \mathbb{Z}_2(t)$ satisfy
$x^{-1} f(x) + g(x^{-1}) = 0$ for all nonzero $x$, then $f(t^{n + 2}) = t f(t^n)$ for every
integer $n \in \mathbb{Z}$. -/
theorem apply_X_zpow_add_two {f g : RatFunc (ZMod 2) →+ RatFunc (ZMod 2)}
    (hfg : ∀ x : RatFunc (ZMod 2), x ≠ 0 → x⁻¹ * f x + g x⁻¹ = 0) (n : ℤ) :
    f ((RatFunc.X : RatFunc (ZMod 2)) ^ (n + 2)) =
      RatFunc.X * f ((RatFunc.X : RatFunc (ZMod 2)) ^ n) := by
  have hpow : (RatFunc.X : RatFunc (ZMod 2)) ^ (n + 2) =
      RatFunc.X ^ 2 * RatFunc.X ^ n := by
    rw [zpow_add₀ RatFunc.X_ne_zero, zpow_two, ← sq, mul_comm]
  rw [hpow, apply_sq_mul_zmod2 hfg]

/-- On $\mathbb{Z}_2(t)$, if additive maps $f, g : \mathbb{Z}_2(t) \to+ \mathbb{Z}_2(t)$ satisfy
$x^{-1} f(x) + g(x^{-1}) = 0$ for all nonzero $x$, then
$f(P(t^2) t^{2 p}) = P(t) t^p f(1)$ for every polynomial $P \in \mathbb{Z}_2[X]$ and integer
$p \in \mathbb{Z}$. -/
theorem apply_aeval_X_sq_mul_X_even_zpow {f g : RatFunc (ZMod 2) →+ RatFunc (ZMod 2)}
    (hfg : ∀ x : RatFunc (ZMod 2), x ≠ 0 → x⁻¹ * f x + g x⁻¹ = 0)
    (P : (ZMod 2)[X]) (p : ℤ) :
    f (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P * RatFunc.X ^ (2 * p)) =
      Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P * RatFunc.X ^ p * f 1 := by
  have hterm : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P * RatFunc.X ^ (2 * p) =
      (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P * RatFunc.X ^ p) ^ 2 * 1 := by
    rw [aeval_X_sq_zmod2, mul_pow, mul_comm (2 : ℤ) p, zpow_mul, zpow_two, ← sq, mul_one]
  rw [hterm, apply_sq_mul_zmod2 hfg]

/-- On $\mathbb{Z}_2(t)$, if additive maps $f, g : \mathbb{Z}_2(t) \to+ \mathbb{Z}_2(t)$ satisfy
$x^{-1} f(x) + g(x^{-1}) = 0$ for all nonzero $x$, then
$f(P(t^2) t^{2 p + 1}) = P(t) t^p f(t)$ for every polynomial $P \in \mathbb{Z}_2[X]$ and integer
$p \in \mathbb{Z}$. -/
theorem apply_aeval_X_sq_mul_X_odd_zpow {f g : RatFunc (ZMod 2) →+ RatFunc (ZMod 2)}
    (hfg : ∀ x : RatFunc (ZMod 2), x ≠ 0 → x⁻¹ * f x + g x⁻¹ = 0)
    (P : (ZMod 2)[X]) (p : ℤ) :
    f (Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P * RatFunc.X ^ (2 * p + 1)) =
      Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P * RatFunc.X ^ p * f RatFunc.X := by
  have hterm : Polynomial.aeval (RatFunc.X ^ 2 : RatFunc (ZMod 2)) P * RatFunc.X ^ (2 * p + 1) =
      (Polynomial.aeval (RatFunc.X : RatFunc (ZMod 2)) P * RatFunc.X ^ p) ^ 2 * RatFunc.X := by
    rw [aeval_X_sq_zmod2, mul_pow, zpow_add_one₀ RatFunc.X_ne_zero, mul_comm (2 : ℤ) p,
      zpow_mul, zpow_two, ← sq, mul_assoc]
  rw [hterm, apply_sq_mul_zmod2 hfg]

/-- Classification of additive solutions to $x^{-1} f(x) + g(x^{-1}) = 0$ on $\mathbb{Z}_2(t)$:
for any $A, B \in \mathbb{Z}_2(t)$, there exists a unique pair $(f, g)$ of additive maps
$\mathbb{Z}_2(t) \to+ \mathbb{Z}_2(t)$ satisfying $f(1) = A$, $f(t) = B$, and
$x^{-1} f(x) + g(x^{-1}) = 0$ for every nonzero $x \in \mathbb{Z}_2(t)$. -/
theorem existsUnique_inv_mul_add_inv_zmod2 (A B : RatFunc (ZMod 2)) :
    ∃! fg : (RatFunc (ZMod 2) →+ RatFunc (ZMod 2)) × (RatFunc (ZMod 2) →+ RatFunc (ZMod 2)),
      fg.1 1 = A ∧ fg.1 RatFunc.X = B ∧
        ∀ x : RatFunc (ZMod 2), x ≠ 0 → x⁻¹ * fg.1 x + fg.2 x⁻¹ = 0 := by
  refine ⟨(charTwoInvAddHom A B, charTwoInvAddHom A B),
    ⟨charTwoInvAddHom_one A B, charTwoInvAddHom_X A B,
      fun x hx ↦ inv_mul_charTwoInvAddHom_add_inv A B hx⟩, ?_⟩
  rintro ⟨f, g⟩ ⟨hf1, hfX, hfg⟩
  have hfg_eq : f = g := DivisionRing.eq_of_inv_mul_add_inv_of_charP_two hfg
  have hf_eq : f = charTwoInvAddHom A B := by
    ext x
    conv_lhs => rw [← sq_evenFrobCoord_add_sq_oddFrobCoord_mul_X x]
    rw [map_add, ← mul_one (evenFrobCoord x ^ 2), apply_sq_mul_zmod2 hfg,
      apply_sq_mul_zmod2 hfg, hf1, hfX, charTwoInvAddHom_apply]
  exact Prod.ext hf_eq (hfg_eq.symm.trans hf_eq)

/-- Negative answer to whether a characteristic-$2$ field admitting nonzero additive solutions to
$x^{-1} f(x) + g(x^{-1}) = 0$ ($x \neq 0$) must be perfect: on $\mathbb{Z}_2(t)$, there exist
nonzero additive maps $f, g : \mathbb{Z}_2(t) \to+ \mathbb{Z}_2(t)$ satisfying
$x^{-1} f(x) + g(x^{-1}) = 0$ for all nonzero $x$, whereas $\mathbb{Z}_2(t)$ is not perfect. -/
theorem exists_charTwo_not_perfectField_inv_mul_add_inv :
    ∃ (f g : RatFunc (ZMod 2) →+ RatFunc (ZMod 2)),
      f ≠ 0 ∧ g ≠ 0 ∧
        (∀ x : RatFunc (ZMod 2), x ≠ 0 → x⁻¹ * f x + g x⁻¹ = 0) ∧
        ¬ PerfectField (RatFunc (ZMod 2)) := by
  have hne : charTwoInvAddHom 1 0 ≠ 0 := by
    intro h0
    have h1 := DFunLike.congr_fun h0 1
    rw [charTwoInvAddHom_one, AddMonoidHom.zero_apply] at h1
    exact one_ne_zero h1
  exact ⟨charTwoInvAddHom 1 0, charTwoInvAddHom 1 0, hne, hne,
    fun x hx ↦ inv_mul_charTwoInvAddHom_add_inv 1 0 hx, not_perfectField_zmod2⟩

end RatFunc

end CharTwoRatFunc

end Papers.arxiv_2403_17970
