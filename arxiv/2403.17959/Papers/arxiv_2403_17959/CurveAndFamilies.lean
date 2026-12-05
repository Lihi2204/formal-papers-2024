module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrej Dujella, Matija Kazalicki, Vinko
   Petričević, "Rational Diophantine sextuples with strong pair", arXiv:2403.17959v1,
   https://arxiv.org/abs/2403.17959v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2403_17959.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Basic

import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.ShortNagellLutz
import TauCeti.AlgebraicGeometry.EllipticCurve.ShortWeierstrass

/-!
# The Curve $C$, the Elliptic Curve $E$, and the Three Parametric Families

This file proves the arithmetic properties of $E : y^2 + xy + y = x^3 - 33x + 68$, constructs an
explicit birational equivalence between $E$ and $C : p(u, v) = 0$ to prove infinitude of
$C(\mathbb{Q})$ and its valid $\mathcal{F}_1$ locus, proves the symmetry identities and errata
counterexamples for Remark 1 and Section 4, and proves that $\mathcal{F}_1, \mathcal{F}_2,
\mathcal{F}_3$ yield special rational Diophantine triples with $r_4(a, b, c, 0) \neq 0$ for every
valid $(u, v) \in C(\mathbb{Q})$. All theorems are proved under standard Lean axioms.

## Source correspondence
- Section 1 (`main.tex:126-164`) and Section 4 (`main.tex:239-308`) of `arXiv:2403.17959v1`.

## Formalization Notes
- Remark 1 (`main.tex:158`) claims $(u, v) \mapsto (-u, 1/v)$ is an automorphism of $C$; it maps
  $C$ onto $s_1 = 0$ (`curvePoly_neg_inv_eq_neg_S1`, `counterexample_remark1_not_automorphism`).
- Section 4 (`main.tex:274`) prints $p(u, v) + t(u, v) = (uv + 1)^2 (uv - u - v - 1)^2$, omitting
  the factor $4$ (`curvePoly_add_tPoly`, `counterexample_p_add_t_missing_four`).
-/

public section

namespace Papers.arxiv_2403_17959

open WeierstrassCurve

/-! ### Elementary rational root and elimination helpers -/

private lemma rat_sq_ne_of_not_sq {k : ℕ} (hk : ∀ m : ℕ, m * m ≠ k) (q : ℚ) :
    q ^ 2 ≠ (k : ℚ) := by
  intro hq
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum : (q.num : ℚ) ^ 2 = (k : ℚ) * (q.den : ℚ) ^ 2 := by
    rw [← Rat.num_div_den q, div_pow] at hq
    exact (div_eq_iff (pow_ne_zero 2 hden0)).mp hq
  have hint : q.num ^ 2 = (k : ℤ) * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hnat_sq : q.num.natAbs ^ 2 = k * q.den ^ 2 := by
    have h1 : (q.num.natAbs : ℤ) ^ 2 = (k : ℤ) * (q.den : ℤ) ^ 2 := by
      rw [Int.natAbs_sq]; exact hint
    exact_mod_cast h1
  have hdvd : q.den ∣ q.num.natAbs ^ 2 := ⟨k * q.den, by rw [hnat_sq]; ring⟩
  have hden1 : q.den = 1 :=
    Nat.eq_one_of_dvd_one ((q.reduced.symm.pow_right 2).dvd_of_dvd_mul_left (by simpa using hdvd))
  rw [hden1] at hnat_sq
  exact hk q.num.natAbs (by simpa [sq] using hnat_sq)

private lemma monic_cubic_rat_root_is_int {a b c : ℤ} {q : ℚ}
    (hq : q ^ 3 + (a : ℚ) * q ^ 2 + (b : ℚ) * q + (c : ℚ) = 0) :
    ∃ n : ℤ, (n : ℚ) = q ∧ n ^ 3 + a * n ^ 2 + b * n + c = 0 := by
  have hden0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hclear : (q.num : ℚ) ^ 3 + (a : ℚ) * (q.num : ℚ) ^ 2 * (q.den : ℚ) +
      (b : ℚ) * (q.num : ℚ) * (q.den : ℚ) ^ 2 + (c : ℚ) * (q.den : ℚ) ^ 3 = 0 := by
    rw [← Rat.num_div_den q] at hq; field_simp at hq; linarith
  have hint : q.num ^ 3 + a * q.num ^ 2 * (q.den : ℤ) +
      b * q.num * (q.den : ℤ) ^ 2 + c * (q.den : ℤ) ^ 3 = 0 := by exact_mod_cast hclear
  have hdvdZ : (q.den : ℤ) ∣ q.num ^ 3 :=
    ⟨-(a * q.num ^ 2 + b * q.num * q.den + c * (q.den : ℤ) ^ 2), by linarith⟩
  have hdvdN : q.den ∣ q.num.natAbs ^ 3 := by
    simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdvdZ
  have hden1 : q.den = 1 :=
    Nat.eq_one_of_dvd_one ((q.reduced.symm.pow_right 3).dvd_of_dvd_mul_left (by simpa using hdvdN))
  refine ⟨q.num, by rw [← Rat.num_div_den q, hden1]; simp, ?_⟩
  rw [hden1] at hint; push_cast at hint; linarith

private lemma rat_sq_ne_2 (q : ℚ) : q ^ 2 ≠ 2 := rat_sq_ne_of_not_sq
  (fun m hm => by have : m ≤ 2 := by nlinarith
                  interval_cases m <;> norm_num at hm) q
private lemma rat_sq_ne_5 (q : ℚ) : q ^ 2 ≠ 5 := rat_sq_ne_of_not_sq
  (fun m hm => by have : m ≤ 3 := by nlinarith
                  interval_cases m <;> norm_num at hm) q
private lemma rat_sq_ne_13 (q : ℚ) : q ^ 2 ≠ 13 := rat_sq_ne_of_not_sq
  (fun m hm => by have : m ≤ 4 := by nlinarith
                  interval_cases m <;> norm_num at hm) q
private lemma rat_sq_ne_33 (q : ℚ) : q ^ 2 ≠ 33 := rat_sq_ne_of_not_sq
  (fun m hm => by have : m ≤ 6 := by nlinarith
                  interval_cases m <;> norm_num at hm) q

private lemma poly_cubic1_ne_zero (u : ℚ) : u ^ 3 - 5 * u ^ 2 - 5 * u - 7 ≠ 0 := by
  intro h
  obtain ⟨n, -, hn⟩ := monic_cubic_rat_root_is_int (a := -5) (b := -5) (c := -7)
    (by push_cast; linarith)
  have hdvd : n ∣ 7 := ⟨n ^ 2 - 5 * n - 5, by linarith⟩
  have hle : n.natAbs ≤ 7 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hlo : -7 ≤ n := by omega
  have hhi : n ≤ 7 := by omega
  interval_cases n <;> norm_num at hn

private lemma poly_cubic2_ne_zero (u : ℚ) : u ^ 3 + 6 * u ^ 2 + 11 * u + 10 ≠ 0 := by
  intro h
  obtain ⟨n, -, hn⟩ := monic_cubic_rat_root_is_int (a := 6) (b := 11) (c := 10)
    (by push_cast; linarith)
  have hdvd : n ∣ 10 := ⟨-(n ^ 2 + 6 * n + 11), by linarith⟩
  have hle : n.natAbs ≤ 10 := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.mpr hdvd)
  have hlo : -10 ≤ n := by omega
  have hhi : n ≤ 10 := by omega
  interval_cases n <;> norm_num at hn

private lemma quad_elim_zero {c2 c1 c0 L1 L0 v : ℚ}
    (hQ : c2 * v ^ 2 + c1 * v + c0 = 0) (hlin : L1 * v + L0 = 0) :
    c2 * L0 ^ 2 - c1 * L0 * L1 + c0 * L1 ^ 2 = 0 := by
  linear_combination L1 ^ 2 * hQ - (c2 * L1 * v - c2 * L0 + c1 * L1) * hlin

private lemma mul_eq_zero_clear {x D : ℚ} (hD : D ≠ 0) (h : x * D = 0) : x = 0 :=
  (mul_eq_zero.mp h).resolve_right hD

private lemma isSquare_of_mul_sq {x r d : ℚ} (hd : d ≠ 0) (h : x * d ^ 2 = r ^ 2) :
    IsSquare x := by
  refine ⟨r / d, ?_⟩
  rw [← sq, div_pow, eq_div_iff (pow_ne_zero 2 hd)]; exact h

private lemma nsmul_cast_eq_zero {W₁ W₂ : WeierstrassCurve ℚ} (h : W₁ = W₂)
    {P : W₁.toAffine.Point} {k : ℕ} (hk : k • P = 0) :
    k • cast (congrArg (fun W : WeierstrassCurve ℚ => W.toAffine.Point) h) P = 0 := by
  subst h; exact hk

/-! ### The elliptic curve $E : y^2 + xy + y = x^3 - 33x + 68$ -/

private lemma baseEllipticCurve_equation_iff (x y : ℚ) :
    baseEllipticCurve.toAffine.Equation x y ↔ y ^ 2 + x * y + y = x ^ 3 - 33 * x + 68 := by
  rw [WeierstrassCurve.Affine.equation_iff]
  change y ^ 2 + baseEllipticCurve.a₁ * x * y + baseEllipticCurve.a₃ * y =
      x ^ 3 + baseEllipticCurve.a₂ * x ^ 2 + baseEllipticCurve.a₄ * x + baseEllipticCurve.a₆ ↔ _
  simp only [baseEllipticCurve_a₁, baseEllipticCurve_a₂, baseEllipticCurve_a₃,
    baseEllipticCurve_a₄, baseEllipticCurve_a₆]
  constructor <;> intro h <;> linarith

private lemma baseEllipticCurve_Δ_ne_zero : baseEllipticCurve.Δ ≠ 0 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, baseEllipticCurve_a₁, baseEllipticCurve_a₂,
    baseEllipticCurve_a₃, baseEllipticCurve_a₄, baseEllipticCurve_a₆]
  norm_num

/-- Nonsingularity criterion for rational points on `baseEllipticCurve`. -/
theorem baseEllipticCurve_nonsingular {x y : ℚ}
    (heq : y ^ 2 + x * y + y = x ^ 3 - 33 * x + 68) :
    baseEllipticCurve.toAffine.Nonsingular x y :=
  (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero
    baseEllipticCurve_Δ_ne_zero).mp ((baseEllipticCurve_equation_iff x y).mpr heq)

/-- The torsion point `[-1, 10]` on `baseEllipticCurve`. -/
def baseTorsionPoint : baseEllipticCurve.toAffine.Point :=
  .some (-1) 10 (baseEllipticCurve_nonsingular (by norm_num))

theorem baseTorsionPoint_def :
    baseTorsionPoint = .some (-1) 10 (baseEllipticCurve_nonsingular (by norm_num)) := by rfl

@[simp] theorem xCoord_baseTorsionPoint : baseTorsionPoint.xCoord = -1 := by
  simp only [baseTorsionPoint_def, WeierstrassCurve.Affine.Point.xCoord_some]
@[simp] theorem yCoord_baseTorsionPoint : baseTorsionPoint.yCoord = 10 := by
  simp only [baseTorsionPoint_def, WeierstrassCurve.Affine.Point.yCoord_some]
@[simp] theorem baseTorsionPoint_ne_zero : baseTorsionPoint ≠ 0 := by
  rw [baseTorsionPoint_def]; exact WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma baseEllipticCurve_add_some {x₁ y₁ x₂ y₂ x₃ y₃ : ℚ}
    (h₁ : baseEllipticCurve.toAffine.Nonsingular x₁ y₁)
    (h₂ : baseEllipticCurve.toAffine.Nonsingular x₂ y₂)
    (h₃ : baseEllipticCurve.toAffine.Nonsingular x₃ y₃)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = baseEllipticCurve.toAffine.negY x₂ y₂))
    (hx : baseEllipticCurve.toAffine.addX x₁ x₂
      (baseEllipticCurve.toAffine.slope x₁ x₂ y₁ y₂) = x₃)
    (hy : baseEllipticCurve.toAffine.addY x₁ x₂ y₁
      (baseEllipticCurve.toAffine.slope x₁ x₂ y₁ y₂) = y₃) :
    WeierstrassCurve.Affine.Point.some x₁ y₁ h₁ +
      WeierstrassCurve.Affine.Point.some x₂ y₂ h₂ =
      WeierstrassCurve.Affine.Point.some x₃ y₃ h₃ := by
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  exact WeierstrassCurve.Affine.Point.eq_of_coords
    (WeierstrassCurve.Affine.Point.some_ne_zero _) (WeierstrassCurve.Affine.Point.some_ne_zero _)
    (by simpa [WeierstrassCurve.Affine.Point.xCoord_some] using hx)
    (by simpa [WeierstrassCurve.Affine.Point.yCoord_some] using hy)

private lemma two_smul_baseTorsionPoint :
    2 • baseTorsionPoint = .some 4 (-5) (baseEllipticCurve_nonsingular (by norm_num)) := by
  rw [two_smul, baseTorsionPoint_def]
  apply baseEllipticCurve_add_some
  · simp [WeierstrassCurve.Affine.negY]; norm_num
  · simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY]; norm_num
  · simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY]; norm_num

private lemma three_smul_baseTorsionPoint :
    3 • baseTorsionPoint = .some 3 (-2) (baseEllipticCurve_nonsingular (by norm_num)) := by
  rw [show (3 : ℕ) • baseTorsionPoint = 2 • baseTorsionPoint + baseTorsionPoint by
    rw [succ_nsmul], two_smul_baseTorsionPoint, baseTorsionPoint_def]
  apply baseEllipticCurve_add_some
  · simp [WeierstrassCurve.Affine.negY]
  · simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY]; norm_num
  · simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY]; norm_num

/-- The point `[-1, 10]` on `baseEllipticCurve` has exact additive order `6`. -/
theorem addOrderOf_baseTorsionPoint : addOrderOf baseTorsionPoint = 6 := by
  have h6 : 6 • baseTorsionPoint = 0 := by
    rw [show (6 : ℕ) • baseTorsionPoint = 3 • baseTorsionPoint + 3 • baseTorsionPoint by
      rw [← add_nsmul], three_smul_baseTorsionPoint]
    have hneg : -WeierstrassCurve.Affine.Point.some 3 (-2)
        (baseEllipticCurve_nonsingular (by norm_num)) =
        WeierstrassCurve.Affine.Point.some 3 (-2)
          (baseEllipticCurve_nonsingular (by norm_num)) := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      exact WeierstrassCurve.Affine.Point.eq_of_coords
        (WeierstrassCurve.Affine.Point.some_ne_zero _)
        (WeierstrassCurve.Affine.Point.some_ne_zero _)
        (by simp [WeierstrassCurve.Affine.Point.xCoord_some])
        (by simp [WeierstrassCurve.Affine.Point.yCoord_some, WeierstrassCurve.Affine.negY]
            norm_num)
    nth_rw 1 [← hneg]; exact neg_add_cancel _
  have hdvd : addOrderOf baseTorsionPoint ∣ 6 := addOrderOf_dvd_of_nsmul_eq_zero h6
  have hpos : 0 < addOrderOf baseTorsionPoint :=
    Nat.pos_of_ne_zero (fun h0 => by
      rw [h0] at hdvd; exact absurd (zero_dvd_iff.mp hdvd) (by norm_num))
  have hle : addOrderOf baseTorsionPoint ≤ 6 := Nat.le_of_dvd (by norm_num) hdvd
  have h2ne : 2 • baseTorsionPoint ≠ 0 := by
    rw [two_smul_baseTorsionPoint]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  have h3ne : 3 • baseTorsionPoint ≠ 0 := by
    rw [three_smul_baseTorsionPoint]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
  interval_cases hord : addOrderOf baseTorsionPoint
  · exfalso; have h1 := addOrderOf_nsmul_eq_zero baseTorsionPoint
    rw [hord, one_nsmul] at h1; exact baseTorsionPoint_ne_zero h1
  · exfalso; have h2 := addOrderOf_nsmul_eq_zero baseTorsionPoint
    rw [hord] at h2; exact h2ne h2
  · exfalso; have h3' := addOrderOf_nsmul_eq_zero baseTorsionPoint
    rw [hord] at h3'; exact h3ne h3'
  · norm_num at hdvd
  · norm_num at hdvd
  · rfl

/-- The infinite-order rational point `[11/4, -25/8]` on `baseEllipticCurve`. -/
def baseFreePoint : baseEllipticCurve.toAffine.Point :=
  .some (11 / 4) (-25 / 8) (baseEllipticCurve_nonsingular (by norm_num))

theorem baseFreePoint_def :
    baseFreePoint = .some (11 / 4) (-25 / 8) (baseEllipticCurve_nonsingular (by norm_num)) := by
  rfl

@[simp] theorem xCoord_baseFreePoint : baseFreePoint.xCoord = 11 / 4 := by
  simp only [baseFreePoint_def, WeierstrassCurve.Affine.Point.xCoord_some]
@[simp] theorem yCoord_baseFreePoint : baseFreePoint.yCoord = -25 / 8 := by
  simp only [baseFreePoint_def, WeierstrassCurve.Affine.Point.yCoord_some]
@[simp] theorem baseFreePoint_ne_zero : baseFreePoint ≠ 0 := by
  rw [baseFreePoint_def]; exact WeierstrassCurve.Affine.Point.some_ne_zero _

private lemma two_smul_baseFreePoint :
    2 • baseFreePoint =
      .some (361 / 64) (-6055 / 512) (baseEllipticCurve_nonsingular (by norm_num)) := by
  rw [two_smul, baseFreePoint_def]
  apply baseEllipticCurve_add_some
  · simp [WeierstrassCurve.Affine.negY]; norm_num
  · simp [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.slope,
      WeierstrassCurve.Affine.negY]; norm_num
  · simp [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope, WeierstrassCurve.Affine.negY]; norm_num

/-- The point `[11/4, -25/8]` on `baseEllipticCurve` has infinite order. -/
theorem not_isOfFinAddOrder_baseFreePoint : ¬ IsOfFinAddOrder baseFreePoint := by
  intro hfin
  obtain ⟨k, hk, hkz⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hfin.nsmul (n := 2))
  let S : WeierstrassCurve ℤ := WeierstrassCurve.shortCurve (-42147) 3310686
  let C : WeierstrassCurve.VariableChange ℚ :=
    ⟨Units.mk0 (6 : ℚ) (by norm_num), 3, 3, 108⟩
  have hCS : C • S.baseChange ℚ = baseEllipticCurve := by
    ext <;>
      simp [C, S, WeierstrassCurve.variableChange_def, WeierstrassCurve.baseChange_shortCurve,
        WeierstrassCurve.shortCurve_a₄, WeierstrassCurve.shortCurve_a₆] <;>
      norm_num
  have hnsS : (S.baseChange ℚ).toAffine.Nonsingular (3297 / 16) (-117585 / 64) := by
    refine (WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero ?_).mp ?_
    · simp only [S, WeierstrassCurve.baseChange_shortCurve, WeierstrassCurve.Δ,
        WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈,
        WeierstrassCurve.shortCurve_a₁, WeierstrassCurve.shortCurve_a₂,
        WeierstrassCurve.shortCurve_a₃, WeierstrassCurve.shortCurve_a₄,
        WeierstrassCurve.shortCurve_a₆]
      norm_num
    · rw [WeierstrassCurve.baseChange_shortCurve, WeierstrassCurve.shortCurve_equation_iff]
      norm_num
  let Q : (S.baseChange ℚ).toAffine.Point := .some (3297 / 16) (-117585 / 64) hnsS
  let e := WeierstrassCurve.Affine.Point.addEquivVariableChange (S.baseChange ℚ) C
  have hcast : e.symm Q =
      cast (congrArg (fun W : WeierstrassCurve ℚ => W.toAffine.Point) hCS.symm)
        (2 • baseFreePoint) := by
    rw [WeierstrassCurve.Affine.Point.coe_addEquivVariableChange_symm,
      WeierstrassCurve.Affine.Point.equivVariableChange_symm_some, two_smul_baseFreePoint,
      WeierstrassCurve.Affine.Point.cast_some hCS.symm]
    exact WeierstrassCurve.Affine.Point.eq_of_coords
      (WeierstrassCurve.Affine.Point.some_ne_zero _) (WeierstrassCurve.Affine.Point.some_ne_zero _)
      (by simp [WeierstrassCurve.Affine.Point.xCoord_some, C,
            WeierstrassCurve.VariableChange.inv_def]; norm_num)
      (by simp [WeierstrassCurve.Affine.Point.yCoord_some, C,
            WeierstrassCurve.VariableChange.inv_def]; norm_num)
  have hQtor : IsOfFinAddOrder Q := by
    refine isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨k, hk, e.symm.injective ?_⟩
    rw [map_nsmul, map_zero, hcast]
    exact nsmul_cast_eq_zero hCS.symm hkz
  obtain ⟨x₀, -, hx₀, -, -⟩ := WeierstrassCurve.lutz_nagell (-42147) 3310686 hnsS hQtor
  have h16 : (16 * x₀ : ℤ) = 3297 := by
    have hq : ((16 * x₀ : ℤ) : ℚ) = (3297 : ℚ) := by push_cast; linarith
    exact_mod_cast hq
  omega

/-- The elliptic curve $E : y^2 + xy + y = x^3 - 33x + 68$ has infinitely many rational points. -/
theorem infinite_baseEllipticCurve_points :
    Set.Infinite (Set.univ : Set baseEllipticCurve.toAffine.Point) := by
  have hlt_ne : ∀ m n : ℕ, m < n → m • baseFreePoint ≠ n • baseFreePoint := by
    intro m n hlt hmn
    have h1 : (n - m) • baseFreePoint + m • baseFreePoint = m • baseFreePoint := by
      rw [← add_nsmul, Nat.sub_add_cancel (Nat.le_of_lt hlt), hmn]
    exact not_isOfFinAddOrder_baseFreePoint
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n - m, Nat.sub_pos_of_lt hlt,
        add_right_cancel (b := m • baseFreePoint) (by simpa using h1)⟩)
  have hinj : Function.Injective (fun n : ℕ => n • baseFreePoint) := by
    intro m n hmn; by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_ne m n hlt hmn
    · exact hlt_ne n m hlt hmn.symm
  have _ : Infinite baseEllipticCurve.toAffine.Point := Infinite.of_injective _ hinj
  exact Set.infinite_univ

/-! ### Explicit birational map $E \dashrightarrow C$ and infinitude of $C(\mathbb{Q})$ -/

/-- The explicit rational map $E \dashrightarrow C$ sending affine coordinates `(x, y)` on
$E : y^2 + xy + y = x^3 - 33x + 68$ to `(u, v)` on $C : p(u, v) = 0$. -/
def ellipticToCurve (x y : ℚ) : ℚ × ℚ :=
  let x₀ := -8 * x + 23
  let t := (-(40 * x₀ + 40) + 32 * (2 * y + x + 1)) / (2 * (x₀ ^ 2 - 1))
  let Y₁ := 1 + 20 * t + x₀ * t ^ 2
  let X := (1 + 6 * t - t ^ 2) / (1 + t ^ 2)
  let W := (3 - 2 * t - 3 * t ^ 2) / (1 + t ^ 2)
  let z := (4 * X + (X ^ 2 - 1) * W) / (5 - X ^ 2)
  let Y := Y₁ / (t ^ 2 + 4 * t - 1)
  ((X + Y) / (1 - z), (X - Y) / (1 - z))

theorem ellipticToCurve_def (x y : ℚ) :
    ellipticToCurve x y =
      let x₀ := -8 * x + 23
      let t := (-(40 * x₀ + 40) + 32 * (2 * y + x + 1)) / (2 * (x₀ ^ 2 - 1))
      let Y₁ := 1 + 20 * t + x₀ * t ^ 2
      let X := (1 + 6 * t - t ^ 2) / (1 + t ^ 2)
      let W := (3 - 2 * t - 3 * t ^ 2) / (1 + t ^ 2)
      let z := (4 * X + (X ^ 2 - 1) * W) / (5 - X ^ 2)
      let Y := Y₁ / (t ^ 2 + 4 * t - 1)
      ((X + Y) / (1 - z), (X - Y) / (1 - z)) := by rfl

/-- The explicit rational inverse map $C \dashrightarrow E$ sending `(u, v)` on $C$ back to
affine coordinates `(x, y)` on $E$. -/
def curveToElliptic (u v : ℚ) : ℚ × ℚ :=
  let X := (u + v) / (u * v + 1)
  let Y := (u - v) / (u * v + 1)
  let z := (u * v - 1) / (u * v + 1)
  let W := (z * (5 - X ^ 2) - 4 * X) / (X ^ 2 - 1)
  let t := (3 - W) / (X + 1)
  let Y₁ := Y * (t ^ 2 + 4 * t - 1)
  let x₀ := (Y₁ - 1 - 20 * t) / t ^ 2
  let x := (23 - x₀) / 8
  let y := (((x₀ ^ 2 - 1) * t + 20 * x₀ + 20) / 16 - x - 1) / 2
  (x, y)

theorem curveToElliptic_def (u v : ℚ) :
    curveToElliptic u v =
      let X := (u + v) / (u * v + 1)
      let Y := (u - v) / (u * v + 1)
      let z := (u * v - 1) / (u * v + 1)
      let W := (z * (5 - X ^ 2) - 4 * X) / (X ^ 2 - 1)
      let t := (3 - W) / (X + 1)
      let Y₁ := Y * (t ^ 2 + 4 * t - 1)
      let x₀ := (Y₁ - 1 - 20 * t) / t ^ 2
      let x := (23 - x₀) / 8
      let y := (((x₀ ^ 2 - 1) * t + 20 * x₀ + 20) / 16 - x - 1) / 2
      (x, y) := by rfl

private lemma curvePoly_of_sphere {X Y z W : ℚ}
    (h1z : 1 - z ≠ 0) (h5X : 5 - X ^ 2 ≠ 0) (hcirc : Y ^ 2 = X ^ 2 + z ^ 2 - 1)
    (hz : z = (4 * X + (X ^ 2 - 1) * W) / (5 - X ^ 2)) (hXW : W ^ 2 + X ^ 2 = 10) :
    curvePoly ((X + Y) / (1 - z)) ((X - Y) / (1 - z)) = 0 := by
  set u := (X + Y) / (1 - z); set v := (X - Y) / (1 - z)
  have hs : u + v = 2 * X / (1 - z) := by dsimp only [u, v]; field_simp [h1z]; ring
  have hm : u * v = (1 + z) / (1 - z) := by
    dsimp only [u, v]; field_simp [h1z]; linear_combination -hcirc
  have hsym : ∀ s m : ℚ, s = u + v → m = u * v → curvePoly u v =
      3 * m ^ 4 - 8 * m ^ 3 * s + 6 * m ^ 2 * (s ^ 2 - 2 * m) -
      (s ^ 4 - 4 * s ^ 2 * m + 2 * m ^ 2) + 4 * m ^ 3 - 8 * m ^ 2 * s +
      12 * m * (s ^ 2 - 2 * m) + 4 * m ^ 2 + 8 * m * s + 6 * (s ^ 2 - 2 * m) +
      4 * m + 8 * s + 3 := by rintro s m rfl rfl; rw [curvePoly_def]; ring
  rw [hsym _ _ hs.symm hm.symm]
  have h1 : ∀ a b : ℚ, a = 2 * X / (1 - z) → b = (1 + z) / (1 - z) →
      3 * b ^ 4 - 8 * b ^ 3 * a + 6 * b ^ 2 * (a ^ 2 - 2 * b) -
      (a ^ 4 - 4 * a ^ 2 * b + 2 * b ^ 2) + 4 * b ^ 3 - 8 * b ^ 2 * a +
      12 * b * (a ^ 2 - 2 * b) + 4 * b ^ 2 + 8 * b * a + 6 * (a ^ 2 - 2 * b) +
      4 * b + 8 * a + 3 =
      -16 * (X ^ 4 + X ^ 2 * z ^ 2 - 7 * X ^ 2 + 8 * X * z - 5 * z ^ 2 + 2) / (1 - z) ^ 4 := by
    rintro a b rfl rfl; field_simp [h1z]; ring
  rw [h1 _ _ rfl rfl, show X ^ 4 + X ^ 2 * z ^ 2 - 7 * X ^ 2 + 8 * X * z - 5 * z ^ 2 + 2 = 0 by
    rw [hz]; field_simp [h5X]; linear_combination (X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 - 5) * hXW,
    mul_zero, zero_div]

private lemma sphere_inv_coords {X Y z : ℚ} (h1z : 1 - z ≠ 0)
    (hcirc : Y ^ 2 = X ^ 2 + z ^ 2 - 1) :
    let u := (X + Y) / (1 - z); let v := (X - Y) / (1 - z)
    (u + v) / (u * v + 1) = X ∧ (u - v) / (u * v + 1) = Y ∧ (u * v - 1) / (u * v + 1) = z := by
  intro u v
  have huv1 : u * v + 1 = 2 / (1 - z) := by
    dsimp only [u, v]; field_simp [h1z]; linear_combination -hcirc
  have huv_sub : u * v - 1 = 2 * z / (1 - z) := by
    dsimp only [u, v]; field_simp [h1z]; linear_combination -hcirc
  exact ⟨by rw [huv1]; dsimp only [u, v]; field_simp [h1z]; ring,
    by rw [huv1]; dsimp only [u, v]; field_simp [h1z]; ring,
    by rw [huv_sub, huv1]; field_simp [h1z]⟩

private lemma elliptic_relation_t {x y : ℚ}
    (hE : y ^ 2 + x * y + y = x ^ 3 - 33 * x + 68) (hx₀ : (-8 * x + 23) ^ 2 - 1 ≠ 0) :
    let x₀ := -8 * x + 23
    let t := (-(40 * x₀ + 40) + 32 * (2 * y + x + 1)) / (2 * (x₀ ^ 2 - 1))
    t ^ 2 * x₀ ^ 2 - t ^ 2 + 40 * t * x₀ + 40 * t + 2 * x₀ + 258 = 0 := by
  intro x₀ t
  have hx₀' : x₀ ^ 2 - 1 ≠ 0 := hx₀
  have ht : 2 * (x₀ ^ 2 - 1) * t = -(40 * x₀ + 40) + 32 * (2 * y + x + 1) := by
    dsimp only [t]; field_simp [hx₀']
  have hkey : 4 * (x₀ ^ 2 - 1) *
      (t ^ 2 * x₀ ^ 2 - t ^ 2 + 40 * t * x₀ + 40 * t + 2 * x₀ + 258) = 0 := by
    linear_combination
      (2 * (x₀ ^ 2 - 1) * t + 40 * x₀ + 40 + 32 * (2 * y + x + 1)) * ht + 4096 * hE
  exact (mul_eq_zero.mp hkey).resolve_left (mul_ne_zero (by norm_num) hx₀')

private lemma elliptic_chain_facts {x₀ t : ℚ}
    (hEt : t ^ 2 * x₀ ^ 2 - t ^ 2 + 40 * t * x₀ + 40 * t + 2 * x₀ + 258 = 0)
    (ht0 : t ≠ 0) (ht3 : t ≠ 3) (ht1 : t ≠ -1) :
    let X := (1 + 6 * t - t ^ 2) / (1 + t ^ 2)
    let W := (3 - 2 * t - 3 * t ^ 2) / (1 + t ^ 2)
    let z := (4 * X + (X ^ 2 - 1) * W) / (5 - X ^ 2)
    let Y := (1 + 20 * t + x₀ * t ^ 2) / (t ^ 2 + 4 * t - 1)
    5 - X ^ 2 ≠ 0 ∧ 1 - z ≠ 0 ∧ W ^ 2 + X ^ 2 = 10 ∧ Y ^ 2 = X ^ 2 + z ^ 2 - 1 := by
  intro X W z Y
  have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
  have hq1 : t ^ 2 + 4 * t - 1 ≠ 0 := fun h => rat_sq_ne_5 (t + 2) (by linarith)
  have hq2 : t ^ 2 - t - 1 ≠ 0 := fun h =>
    rat_sq_ne_5 (2 * t - 1) (by
      have hid : (2 * t - 1) ^ 2 = 4 * (t ^ 2 - t - 1) + 5 := by ring
      linarith)
  have h5X_eq : 5 - X ^ 2 = 4 * (t ^ 2 - t - 1) * (t ^ 2 + 4 * t - 1) / (1 + t ^ 2) ^ 2 := by
    dsimp only [X]; rw [eq_div_iff (pow_ne_zero 2 h1t2), sub_mul, div_pow,
      div_mul_cancel₀ _ (pow_ne_zero 2 h1t2)]; ring
  have h5X : 5 - X ^ 2 ≠ 0 := by
    rw [h5X_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq2) hq1) (pow_ne_zero 2 h1t2)
  have hz_eq : z = -(t ^ 4 - 14 * t ^ 3 + 6 * t ^ 2 + 14 * t + 1) /
      ((1 + t ^ 2) * (t ^ 2 + 4 * t - 1)) := by
    dsimp only [z]; rw [div_eq_div_iff h5X (mul_ne_zero h1t2 hq1), h5X_eq]; dsimp only [X, W]
    exact mul_right_cancel₀ (pow_ne_zero 3 h1t2) (by field_simp [h1t2]; ring)
  have h1z : 1 - z ≠ 0 := by
    have heq : 1 - z = 2 * t * (t - 3) ^ 2 * (t + 1) / ((1 + t ^ 2) * (t ^ 2 + 4 * t - 1)) := by
      rw [hz_eq, eq_div_iff (mul_ne_zero h1t2 hq1), sub_mul, one_mul,
        div_mul_cancel₀ _ (mul_ne_zero h1t2 hq1)]; ring
    rw [heq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0)
      (pow_ne_zero 2 (sub_ne_zero.mpr ht3))) (fun h => ht1 (by linarith)))
      (mul_ne_zero h1t2 hq1)
  have hcirc : Y ^ 2 = X ^ 2 + z ^ 2 - 1 := by
    have hD : ((1 + t ^ 2) * (t ^ 2 + 4 * t - 1)) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero h1t2 hq1)
    apply mul_right_cancel₀ hD; rw [hz_eq]; dsimp only [Y, X]
    have hL : ((1 + 20 * t + x₀ * t ^ 2) / (t ^ 2 + 4 * t - 1)) ^ 2 *
        ((1 + t ^ 2) * (t ^ 2 + 4 * t - 1)) ^ 2 =
        (1 + 20 * t + x₀ * t ^ 2) ^ 2 * (1 + t ^ 2) ^ 2 := by
      rw [div_pow, mul_pow, mul_comm ((1 + t ^ 2) ^ 2), ← mul_assoc,
        div_mul_cancel₀ _ (pow_ne_zero 2 hq1)]
    have hR : (((1 + 6 * t - t ^ 2) / (1 + t ^ 2)) ^ 2 +
          (-(t ^ 4 - 14 * t ^ 3 + 6 * t ^ 2 + 14 * t + 1) /
            ((1 + t ^ 2) * (t ^ 2 + 4 * t - 1))) ^ 2 - 1) *
        ((1 + t ^ 2) * (t ^ 2 + 4 * t - 1)) ^ 2 =
        (1 + 6 * t - t ^ 2) ^ 2 * (t ^ 2 + 4 * t - 1) ^ 2 +
          (-(t ^ 4 - 14 * t ^ 3 + 6 * t ^ 2 + 14 * t + 1)) ^ 2 -
          ((1 + t ^ 2) * (t ^ 2 + 4 * t - 1)) ^ 2 := by
      rw [sub_mul, add_mul, one_mul, div_pow, div_pow, div_mul_cancel₀ _ hD, mul_pow,
        ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 h1t2)]
    rw [hL, hR]; linear_combination t ^ 2 * (1 + t ^ 2) ^ 2 * hEt
  exact ⟨h5X, h1z, by dsimp only [X, W]; field_simp [h1t2]; ring, hcirc⟩

/-- Whenever `(x, y)` lies on `baseEllipticCurve` and the birational denominators do not vanish,
`ellipticToCurve x y` lies on $C : p(u, v) = 0$. -/
theorem curvePoly_ellipticToCurve {x y : ℚ}
    (hE : baseEllipticCurve.toAffine.Equation x y)
    (hx₀ : (-8 * x + 23) ^ 2 - 1 ≠ 0)
    (ht0 : (-(40 * (-8 * x + 23) + 40) + 32 * (2 * y + x + 1)) /
      (2 * ((-8 * x + 23) ^ 2 - 1)) ≠ 0)
    (ht3 : (-(40 * (-8 * x + 23) + 40) + 32 * (2 * y + x + 1)) /
      (2 * ((-8 * x + 23) ^ 2 - 1)) ≠ 3)
    (ht1 : (-(40 * (-8 * x + 23) + 40) + 32 * (2 * y + x + 1)) /
      (2 * ((-8 * x + 23) ^ 2 - 1)) ≠ -1) :
    curvePoly (ellipticToCurve x y).1 (ellipticToCurve x y).2 = 0 := by
  rw [baseEllipticCurve_equation_iff] at hE; rw [ellipticToCurve_def]
  obtain ⟨h5X, h1z, hXW, hcirc⟩ := elliptic_chain_facts (elliptic_relation_t hE hx₀) ht0 ht3 ht1
  exact curvePoly_of_sphere h1z h5X hcirc rfl hXW

/-- On the good locus of `baseEllipticCurve`, `curveToElliptic` is a left inverse to
`ellipticToCurve`. -/
theorem curveToElliptic_ellipticToCurve {x y : ℚ}
    (hE : baseEllipticCurve.toAffine.Equation x y)
    (hx₀ : (-8 * x + 23) ^ 2 - 1 ≠ 0)
    (ht0 : (-(40 * (-8 * x + 23) + 40) + 32 * (2 * y + x + 1)) /
      (2 * ((-8 * x + 23) ^ 2 - 1)) ≠ 0)
    (ht3 : (-(40 * (-8 * x + 23) + 40) + 32 * (2 * y + x + 1)) /
      (2 * ((-8 * x + 23) ^ 2 - 1)) ≠ 3)
    (ht1 : (-(40 * (-8 * x + 23) + 40) + 32 * (2 * y + x + 1)) /
      (2 * ((-8 * x + 23) ^ 2 - 1)) ≠ -1)
    (ht31 : 3 * ((-(40 * (-8 * x + 23) + 40) + 32 * (2 * y + x + 1)) /
      (2 * ((-8 * x + 23) ^ 2 - 1))) + 1 ≠ 0) :
    curveToElliptic (ellipticToCurve x y).1 (ellipticToCurve x y).2 = (x, y) := by
  rw [baseEllipticCurve_equation_iff] at hE; rw [ellipticToCurve_def, curveToElliptic_def]
  set x₀ := -8 * x + 23
  set t := (-(40 * x₀ + 40) + 32 * (2 * y + x + 1)) / (2 * (x₀ ^ 2 - 1))
  set Y₁ := 1 + 20 * t + x₀ * t ^ 2
  set X := (1 + 6 * t - t ^ 2) / (1 + t ^ 2)
  set W := (3 - 2 * t - 3 * t ^ 2) / (1 + t ^ 2)
  set z := (4 * X + (X ^ 2 - 1) * W) / (5 - X ^ 2)
  set Y := Y₁ / (t ^ 2 + 4 * t - 1)
  obtain ⟨h5X, h1z, -, hcirc⟩ := elliptic_chain_facts (elliptic_relation_t hE hx₀) ht0 ht3 ht1
  obtain ⟨hX_rec, hY_rec, hz_rec⟩ := sphere_inv_coords h1z hcirc
  have h1t2 : 1 + t ^ 2 ≠ 0 := by positivity
  have hq1 : t ^ 2 + 4 * t - 1 ≠ 0 := fun h => rat_sq_ne_5 (t + 2) (by linarith)
  have hX2_ne : X ^ 2 - 1 ≠ 0 := by
    rw [show X ^ 2 - 1 = -4 * t * (t - 3) * (3 * t + 1) / (1 + t ^ 2) ^ 2 by
      dsimp only [X]; field_simp [h1t2]; ring]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0)
      (sub_ne_zero.mpr ht3)) ht31) (pow_ne_zero 2 h1t2)
  have hW_rec : (z * (5 - X ^ 2) - 4 * X) / (X ^ 2 - 1) = W := by
    dsimp only [z]; rw [div_mul_cancel₀ _ h5X, add_sub_cancel_left, mul_div_cancel_left₀ _ hX2_ne]
  have hX1_ne : X + 1 ≠ 0 := by
    rw [show X + 1 = 2 * (3 * t + 1) / (1 + t ^ 2) by dsimp only [X]; field_simp [h1t2]; ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) ht31) h1t2
  have ht_rec : (3 - W) / (X + 1) = t := by
    rw [div_eq_iff hX1_ne]; dsimp only [W, X]; field_simp [h1t2]; ring
  have hY1_rec : Y * (t ^ 2 + 4 * t - 1) = Y₁ := by dsimp only [Y]; exact div_mul_cancel₀ _ hq1
  have hx0_rec : (Y₁ - 1 - 20 * t) / t ^ 2 = x₀ := by
    dsimp only [Y₁]; rw [div_eq_iff (pow_ne_zero 2 ht0)]; ring
  have hy_rec : (((x₀ ^ 2 - 1) * t + 20 * x₀ + 20) / 16 - (23 - x₀) / 8 - 1) / 2 = y := by
    have hx₀' : x₀ ^ 2 - 1 ≠ 0 := hx₀
    have ht : 2 * (x₀ ^ 2 - 1) * t = -(40 * x₀ + 40) + 32 * (2 * y + x + 1) := by
      dsimp only [t]; field_simp [hx₀']
    dsimp only [x₀] at ht ⊢; linarith
  dsimp only []
  rw [hX_rec, hY_rec, hz_rec, hW_rec, ht_rec, hY1_rec, hx0_rec, hy_rec]
  exact Prod.ext (by dsimp only [x₀]; ring) rfl

/-- The finite set of $x$-coordinates on `baseEllipticCurve` where `ellipticToCurve` or
`curveToElliptic` can become singular. -/
def ellipticToCurveBadX : Finset ℚ := {11 / 4, 3, 19, 4, 248 / 72, -1, 2, -6}

theorem ellipticToCurveBadX_def :
    ellipticToCurveBadX = {11 / 4, 3, 19, 4, 248 / 72, -1, 2, -6} := by rfl

private lemma good_locus_of_xCoord_notMem {x y : ℚ}
    (hE : baseEllipticCurve.toAffine.Equation x y) (hx : x ∉ ellipticToCurveBadX) :
    let x₀ := -8 * x + 23
    let t := (-(40 * x₀ + 40) + 32 * (2 * y + x + 1)) / (2 * (x₀ ^ 2 - 1))
    x₀ ^ 2 - 1 ≠ 0 ∧ t ≠ 0 ∧ t ≠ 3 ∧ t ≠ -1 ∧ 3 * t + 1 ≠ 0 := by
  rw [baseEllipticCurve_equation_iff] at hE; intro x₀ t
  have hne : ∀ q ∈ ellipticToCurveBadX, x ≠ q := fun q hq hxq => hx (hxq ▸ hq)
  have hx₀ : x₀ ^ 2 - 1 ≠ 0 := by
    rw [show x₀ ^ 2 - 1 = (x₀ - 1) * (x₀ + 1) by ring]
    exact mul_ne_zero
      (fun h => hne (11 / 4) (by simp [ellipticToCurveBadX_def])
        (by dsimp only [x₀] at h; linarith))
      (fun h => hne 3 (by simp [ellipticToCurveBadX_def]) (by dsimp only [x₀] at h; linarith))
  have hEt : t ^ 2 * x₀ ^ 2 - t ^ 2 + 40 * t * x₀ + 40 * t + 2 * x₀ + 258 = 0 :=
    elliptic_relation_t hE hx₀
  refine ⟨hx₀, ?_, ?_, ?_, ?_⟩
  · intro ht0; rw [ht0] at hEt
    exact hne 19 (by simp [ellipticToCurveBadX_def]) (by dsimp only [x₀] at hEt; linarith)
  · intro ht3; rw [ht3] at hEt
    rcases mul_eq_zero.mp (show (x₀ + 9) * (9 * x₀ + 41) = 0 by linarith) with ha | hb
    · exact hne 4 (by simp [ellipticToCurveBadX_def]) (by dsimp only [x₀] at ha; linarith)
    · exact hne (248 / 72) (by simp [ellipticToCurveBadX_def])
        (by dsimp only [x₀] at hb; linarith)
  · intro ht1; rw [ht1] at hEt
    rcases mul_eq_zero.mp (show (x₀ - 31) * (x₀ - 7) = 0 by linarith) with ha | hb
    · exact hne (-1) (by simp [ellipticToCurveBadX_def]) (by dsimp only [x₀] at ha; linarith)
    · exact hne 2 (by simp [ellipticToCurveBadX_def]) (by dsimp only [x₀] at hb; linarith)
  · intro ht31; rw [show t = -1 / 3 by linarith] at hEt
    rcases mul_eq_zero.mp (show (x₀ - 71) * (x₀ - 31) = 0 by linarith) with ha | hb
    · exact hne (-6) (by simp [ellipticToCurveBadX_def]) (by dsimp only [x₀] at ha; linarith)
    · exact hne (-1) (by simp [ellipticToCurveBadX_def]) (by dsimp only [x₀] at hb; linarith)

/-- The rational map `ellipticToCurve` is injective on the good locus of affine points of
`baseEllipticCurve`. -/
theorem ellipticToCurve_injective :
    Set.InjOn
      (fun P : baseEllipticCurve.toAffine.Point => ellipticToCurve P.xCoord P.yCoord)
      {P : baseEllipticCurve.toAffine.Point | P ≠ 0 ∧ P.xCoord ∉ ellipticToCurveBadX} := by
  intro P hP Q hQ heq; dsimp only at heq
  have hPE := (WeierstrassCurve.Affine.Point.nonsingular_coords hP.1).left
  have hQE := (WeierstrassCurve.Affine.Point.nonsingular_coords hQ.1).left
  obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := good_locus_of_xCoord_notMem hPE hP.2
  obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := good_locus_of_xCoord_notMem hQE hQ.2
  have hxy : (P.xCoord, P.yCoord) = (Q.xCoord, Q.yCoord) := by
    rw [← curveToElliptic_ellipticToCurve hPE hp1 hp2 hp3 hp4 hp5,
      ← curveToElliptic_ellipticToCurve hQE hq1 hq2 hq3 hq4 hq5, heq]
  exact WeierstrassCurve.Affine.Point.eq_of_coords hP.1 hQ.1
    (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)

private lemma finite_points_with_xCoord (x₀ : ℚ) :
    {P : baseEllipticCurve.toAffine.Point | P ≠ 0 ∧ P.xCoord = x₀}.Finite := by
  by_cases hne : ∃ P : baseEllipticCurve.toAffine.Point, P ≠ 0 ∧ P.xCoord = x₀
  · obtain ⟨P₀, hP₀, hx₀⟩ := hne
    refine (Set.Finite.insert P₀ (Set.finite_singleton (-P₀))).subset fun P ⟨hP, hx⟩ => ?_
    rcases WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xCoord_eq hP hP₀
        (hx.trans hx₀.symm) with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
  · push Not at hne
    rw [show {P : baseEllipticCurve.toAffine.Point | P ≠ 0 ∧ P.xCoord = x₀} = ∅ by
      ext P
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      exact hne P]
    exact Set.finite_empty

/-- The affine curve $C : p(u, v) = 0$ has infinitely many rational points. -/
theorem infinite_curveC_points : {p : ℚ × ℚ | curvePoly p.1 p.2 = 0}.Infinite := by
  let S_good : Set baseEllipticCurve.toAffine.Point :=
    {P : baseEllipticCurve.toAffine.Point | P ≠ 0 ∧ P.xCoord ∉ ellipticToCurveBadX}
  have hbad_fin : S_goodᶜ.Finite := by
    refine ((Set.finite_singleton (0 : baseEllipticCurve.toAffine.Point)).union
      (ellipticToCurveBadX.finite_toSet.biUnion fun x₀ _ => finite_points_with_xCoord x₀)).subset ?_
    intro P hP
    simp only [S_good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not] at hP
    rcases hP with rfl | hmem
    · exact Or.inl rfl
    · by_cases h0 : P = 0
      · exact Or.inl h0
      · exact Or.inr (Set.mem_biUnion hmem ⟨h0, rfl⟩)
  have hgood_inf : S_good.Infinite := by
    rw [show S_good = (Set.univ : Set baseEllipticCurve.toAffine.Point) \ S_goodᶜ by ext P; simp]
    exact infinite_baseEllipticCurve_points.sdiff hbad_fin
  refine (hgood_inf.image ellipticToCurve_injective).mono ?_
  rintro q ⟨P, hP, rfl⟩
  have hPE := (WeierstrassCurve.Affine.Point.nonsingular_coords hP.1).left
  obtain ⟨hp1, hp2, hp3, hp4, -⟩ := good_locus_of_xCoord_notMem hPE hP.2
  exact curvePoly_ellipticToCurve hPE hp1 hp2 hp3 hp4

/-! ### Remark 1, curve symmetries, and erratum counterexamples -/

/-- The swap identity $\mathcal{F}_2(v, u) = -\mathcal{F}_3(u, v)$ from Remark 1. -/
theorem remark1_F2_swap (u v : ℚ) :
    familyF2 v u = (-(familyF3 u v).1, -(familyF3 u v).2.1, -(familyF3 u v).2.2) := by
  simp only [familyF2_def, familyF3_def, Prod.mk.injEq]
  refine ⟨by ring, ?_, ?_⟩
  · rw [neg_neg, ← neg_div, show -(2 * (v - u) * (v * u + 1)) = 2 * (u - v) * (u * v + 1) by ring,
      show (v * u + u + 1 - v) * (v * u - u + v + 1) =
        (u * v + v + 1 - u) * (u * v - v + u + 1) by ring]
  · rw [show 2 * (v * u - u + v + 1) * (v ^ 3 * u - v ^ 3 - u - 1) =
        2 * (u * v + v + 1 - u) * (v ^ 3 * u - v ^ 3 - u - 1) by ring,
      show (v - 1) * (v + 1) * (v * u + u + 1 - v) ^ 2 =
        (u * v - v + u + 1) ^ 2 * (v + 1) * (v - 1) by ring]

private lemma div_eq_of_scaled {n₁ d₁ n₂ d₂ s : ℚ} (hs : s ≠ 0)
    (hn : n₁ * s = n₂) (hd : d₁ * s = d₂) : n₁ / d₁ = n₂ / d₂ := by
  by_cases h : d₁ = 0
  · rw [h, show d₂ = 0 by rw [← hd, h, zero_mul], div_zero, div_zero]
  · rw [div_eq_div_iff h (by rw [← hd]; exact mul_ne_zero h hs)]
    linear_combination d₁ * hn - n₁ * hd

/-- The inversion identity $\mathcal{F}_3(-u, 1/v) = -\mathcal{F}_3(u, v)$ from Remark 1. -/
theorem remark1_F3_neg_inv {u v : ℚ} (hv : v ≠ 0) :
    familyF3 (-u) v⁻¹ = (-(familyF3 u v).1, -(familyF3 u v).2.1, -(familyF3 u v).2.2) := by
  simp only [familyF3_def, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_neg, ← neg_div]
    exact div_eq_of_scaled (s := -(v ^ 2)) (neg_ne_zero.mpr (pow_ne_zero 2 hv))
      (by field_simp [hv]) (by field_simp [hv]; ring)
  · rw [neg_neg, ← neg_div]
    exact div_eq_of_scaled (s := -(v ^ 2)) (neg_ne_zero.mpr (pow_ne_zero 2 hv))
      (by field_simp [hv]; ring) (by field_simp [hv]; ring)
  · rw [← neg_div]
    exact div_eq_of_scaled (s := -(v ^ 4)) (neg_ne_zero.mpr (pow_ne_zero 4 hv))
      (by field_simp [hv]; ring) (by field_simp [hv]; ring)

/-- The polynomial $p(u, v)$ is symmetric in `u` and `v`. -/
theorem curvePoly_swap (u v : ℚ) : curvePoly v u = curvePoly u v := by
  simp only [curvePoly_def]; ring

/-- The involution $(u, v) \mapsto (-1/u, -1/v)$ is an automorphism of $C : p(u, v) = 0$. -/
theorem curvePoly_neg_inv_both {u v : ℚ} (hu : u ≠ 0) (hv : v ≠ 0) :
    curvePoly (-u⁻¹) (-v⁻¹) * u ^ 4 * v ^ 4 = curvePoly u v := by
  simp only [curvePoly_def]; field_simp; ring

/-- The isomorphism $\sigma : (u, v) \mapsto (1/u, -v)$ maps $s_1(u, v) = 0$ to
$C : p(u, v) = 0$. -/
theorem curvePoly_sigma_eq_neg_S1 {u v : ℚ} (hu : u ≠ 0) :
    curvePoly u⁻¹ (-v) * u ^ 4 = -curvePolyS1 u v := by
  simp only [curvePoly_def, curvePolyS1_def]; field_simp; ring

/-- The map $(u, v) \mapsto (-u, 1/v)$ maps $s_1(u, v) = 0$ to $C : p(u, v) = 0$ rather than
preserving $C$. -/
theorem curvePoly_neg_inv_eq_neg_S1 {u v : ℚ} (hv : v ≠ 0) :
    curvePoly (-u) v⁻¹ * v ^ 4 = -curvePolyS1 u v := by
  simp only [curvePoly_def, curvePolyS1_def]; field_simp; ring

/-- Counterexample showing that $(u, v) \mapsto (-u, 1/v)$ does not preserve $C : p(u, v) = 0$. -/
theorem counterexample_remark1_not_automorphism :
    curvePoly (-128 / 119) (135 / 169) = 0 ∧ curvePoly (128 / 119) (169 / 135) ≠ 0 := by
  simp only [curvePoly_def]; norm_num

/-- Simpler counterexample on $C(\mathbb{Q})$ showing $(u, v) \mapsto (-u, 1/v)$ does not preserve
$C$. -/
theorem counterexample_remark1_not_automorphism_simple :
    curvePoly 0 3 = 0 ∧ curvePoly 0 (1 / 3) ≠ 0 := by
  simp only [curvePoly_def]; norm_num

/-! ### Section 4 regularity identities and square factorizations -/

/-- Factored form of the quintuple regularity polynomial $r_5(a, a, b, b, c)$. -/
theorem r5_aa_bb_c_eq (a b c : ℚ) :
    r5 a a b b c = (a * b + 1) ^ 2 *
      ((a * b * c) ^ 2 - 2 * a * c ^ 2 * b - 4 * a * c + c ^ 2 - 4 * c * b - 4) := by
  simp only [r5_def]; ring

/-- Every triple `(a, b, c) = familyF1 u v` satisfies `r5 a a b b c = 0`. -/
theorem r5_familyF1_eq_zero {u v : ℚ} (hdef : familyF1Defined u v) :
    let (a, b, c) := familyF1 u v
    r5 a a b b c = 0 := by
  obtain ⟨hu, hv, hden⟩ := (familyF1Defined_iff u v).mp hdef
  simp only [familyF1_def, r5_aa_bb_c_eq]
  refine mul_eq_zero.mpr (Or.inr ?_)
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set d3 := -v + u * v - u - 1
  have hclear : ∀ na nb nc : ℚ,
      ((na / d1) * (nb / d2) * (nc / d3 ^ 2)) ^ 2 - 2 * (na / d1) * (nc / d3 ^ 2) ^ 2 * (nb / d2) -
        4 * (na / d1) * (nc / d3 ^ 2) + (nc / d3 ^ 2) ^ 2 - 4 * (nc / d3 ^ 2) * (nb / d2) - 4 =
      ((na * nb * nc) ^ 2 - 2 * na * nb * nc ^ 2 * d1 * d2 - 4 * na * nc * d1 * d2 ^ 2 * d3 ^ 2 +
        nc ^ 2 * d1 ^ 2 * d2 ^ 2 - 4 * nb * nc * d1 ^ 2 * d2 * d3 ^ 2 -
        4 * d1 ^ 2 * d2 ^ 2 * d3 ^ 4) / (d1 ^ 2 * d2 ^ 2 * d3 ^ 4) := by
    intro na nb nc; field_simp [hu, hv, hden]
  rw [hclear, show ((2 * u) * (2 * v) * (2 * (v - 1) * (v + 1) * (u - 1) * (u + 1))) ^ 2 -
      2 * (2 * u) * (2 * v) * (2 * (v - 1) * (v + 1) * (u - 1) * (u + 1)) ^ 2 * d1 * d2 -
      4 * (2 * u) * (2 * (v - 1) * (v + 1) * (u - 1) * (u + 1)) * d1 * d2 ^ 2 * d3 ^ 2 +
      (2 * (v - 1) * (v + 1) * (u - 1) * (u + 1)) ^ 2 * d1 ^ 2 * d2 ^ 2 -
      4 * (2 * v) * (2 * (v - 1) * (v + 1) * (u - 1) * (u + 1)) * d1 ^ 2 * d2 * d3 ^ 2 -
      4 * d1 ^ 2 * d2 ^ 2 * d3 ^ 4 = 0 by dsimp only [d1, d2, d3]; ring, zero_div]

/-- Every triple `(a, b, c) = familyF2 u v` satisfies `r4 a b b c = 0`. -/
theorem r4_familyF2_eq_zero {u v : ℚ} (hdef : familyF2Defined u v) :
    let (a, b, c) := familyF2 u v
    r4 a b b c = 0 := by
  obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef
  simp only [familyF2_def, r4_def]
  set d0 := (u - 1) * (u + 1); set d1 := u * v + v + 1 - u; set d2 := u * v - v + u + 1
  rw [show 2 * (u * v - v + u + 1) * (u ^ 3 * v - u ^ 3 - v - 1) /
      ((u - 1) * (u + 1) * (u * v + v + 1 - u) ^ 2) =
      (2 * (u ^ 3 * v - u ^ 3 - v - 1)) * d2 / (d0 * d1 ^ 2) by dsimp only [d0, d1, d2]; ring]
  have hclear : ∀ na nb nc : ℚ,
      ((na / d0 + -(nb / (d1 * d2)) - -(nb / (d1 * d2)) - -(nc * d2 / (d0 * d1 ^ 2))) ^ 2 -
        4 * (na / d0 * -(nb / (d1 * d2)) + 1) *
          (-(nb / (d1 * d2)) * -(nc * d2 / (d0 * d1 ^ 2)) + 1)) * (d0 ^ 2 * d1 ^ 4 * d2) =
      (na * d1 ^ 2 + nc * d2) ^ 2 * d2 -
        4 * (d0 * d1 * d2 - na * nb) * (d0 * d1 ^ 3 + nb * nc) := by
    intro na nb nc; field_simp [hu, h1, h2]; ring
  refine mul_eq_zero_clear (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 4 h1)) h2) ?_
  rw [hclear]; dsimp only [d0, d1, d2]; ring

private lemma familyF2Defined_of_familyF3 {u v : ℚ} (hdef : familyF3Defined u v) :
    familyF2Defined v u := by
  rw [familyF3Defined_iff] at hdef; rw [familyF2Defined_iff]
  exact ⟨hdef.1, fun h => hdef.2.2 (by linarith), fun h => hdef.2.1 (by linarith)⟩

private lemma familyF2_dist_of_familyF3 {u v : ℚ}
    (hdist : TripleDistinctNonzero (familyF3 u v)) :
    TripleDistinctNonzero (familyF2 v u) := by
  have hF3 : familyF3 u v = ((familyF3 u v).1, (familyF3 u v).2.1, (familyF3 u v).2.2) := rfl
  rw [hF3, tripleDistinctNonzero_iff] at hdist
  rw [remark1_F2_swap u v, tripleDistinctNonzero_iff]
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := hdist
  exact ⟨neg_ne_zero.mpr ha, neg_ne_zero.mpr hb, neg_ne_zero.mpr hc,
    fun h => hab (neg_inj.mp h), fun h => hac (neg_inj.mp h), fun h => hbc (neg_inj.mp h)⟩

/-- Every triple `(a, b, c) = familyF3 u v` satisfies `r4 a b b c = 0`. -/
theorem r4_familyF3_eq_zero {u v : ℚ} (hdef : familyF3Defined u v) :
    let (a, b, c) := familyF3 u v
    r4 a b b c = 0 := by
  have h2eq := r4_familyF2_eq_zero (familyF2Defined_of_familyF3 hdef)
  rw [remark1_F2_swap u v] at h2eq
  have hr4neg : ∀ a b c d : ℚ, r4 (-a) (-b) (-c) (-d) = r4 a b c d := by
    intro a b c d; simp only [r4_def]; ring
  simpa [hr4neg] using h2eq

/-- The corrected Section 4 identity relating $p(u, v)$ and $t(u, v)$. -/
theorem curvePoly_add_tPoly (u v : ℚ) :
    curvePoly u v + tPoly u v = 4 * (u * v + 1) ^ 2 * (u * v - u - v - 1) ^ 2 := by
  simp only [curvePoly_def, tPoly_def]; ring

/-- Counterexample showing $p(u, v) + t(u, v)$ differs from $(uv + 1)^2 (uv - u - v - 1)^2$ by
the missing factor $4$. -/
theorem counterexample_p_add_t_missing_four :
    curvePoly 0 0 + tPoly 0 0 ≠ (0 * 0 + 1) ^ 2 * (0 * 0 - 0 - 0 - 1) ^ 2 := by
  simp only [curvePoly_def, tPoly_def]; norm_num

/-- The companion identity relating $s_1(u, v)$ and $t(u, v)$. -/
theorem curvePolyS1_sub_tPoly (u v : ℚ) :
    curvePolyS1 u v - tPoly u v = -4 * (u - v) ^ 2 * (u * v - u - v - 1) ^ 2 := by
  simp only [curvePolyS1_def, tPoly_def]; ring

/-! ### Special rational Diophantine triples for $\mathcal{F}_1, \mathcal{F}_2, \mathcal{F}_3$ -/

private lemma tPoly_eq_sq_of_curvePoly_eq_zero {u v : ℚ} (hC : curvePoly u v = 0) :
    tPoly u v = (2 * (u * v + 1) * (u * v - u - v - 1)) ^ 2 := by
  have h := curvePoly_add_tPoly u v; rw [hC, zero_add] at h; rw [h]; ring

private lemma orderThreePoly_f1_clear {d1 d2 d3 na nb nc : ℚ}
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) (hd3 : d3 ≠ 0) :
    orderThreePoly (na / d1) (nb / d2) (nc * d1 * d2 / d3 ^ 2) * (d1 ^ 2 * d2 ^ 2 * d3 ^ 8) =
      3 * d1 ^ 2 * d2 ^ 2 * d3 ^ 8 +
      4 * (na * nb * d1 * d2 * d3 ^ 8 + na * nc * d1 ^ 2 * d2 ^ 3 * d3 ^ 6 +
        nb * nc * d1 ^ 3 * d2 ^ 2 * d3 ^ 6) +
      6 * na * nb * nc * (na * d1 * d2 ^ 2 * d3 ^ 6 + nb * d1 ^ 2 * d2 * d3 ^ 6 +
        nc * d1 ^ 3 * d2 ^ 3 * d3 ^ 4) -
      (na * nb * nc) ^ 2 * (-12 * d1 ^ 2 * d2 ^ 2 * d3 ^ 4 + na ^ 2 * d2 ^ 2 * d3 ^ 4 +
        nb ^ 2 * d1 ^ 2 * d3 ^ 4 + nc ^ 2 * d1 ^ 4 * d2 ^ 4 - 2 * na * nb * d1 * d2 * d3 ^ 4 -
        2 * na * nc * d1 ^ 2 * d2 ^ 3 * d3 ^ 2 - 2 * nb * nc * d1 ^ 3 * d2 ^ 2 * d3 ^ 2) := by
  rw [orderThreePoly_def]; field_simp [hd1, hd2, hd3]

/-- Every well-defined, distinct, nonzero triple from $\mathcal{F}_1(u, v)$ with
$(u, v) \in C(\mathbb{Q})$ is a special rational Diophantine triple. -/
theorem familyF1_isSpecialTriple {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF1Defined u v) (hdist : TripleDistinctNonzero (familyF1 u v)) :
    let (a, b, c) := familyF1 u v
    IsSpecialTriple a b c := by
  obtain ⟨hu, hv, hden⟩ := (familyF1Defined_iff u v).mp hdef
  simp only [familyF1_def, tripleDistinctNonzero_iff] at hdist
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := hdist
  simp only [familyF1_def, isSpecialTriple_iff, isRatDiophantineTriple_iff, isStrongElement_iff]
  have ht := tPoly_eq_sq_of_curvePoly_eq_zero hC
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set d3 := -v + u * v - u - 1
  have hrew : 2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) / (-v + u * v - u - 1) ^ 2 =
      2 * d1 * d2 / d3 ^ 2 := by dsimp only [d1, d2, d3]; ring
  refine ⟨⟨ha, hb, hc, hab, hac, hbc, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine isSquare_of_mul_sq (d := d1 * d2) (mul_ne_zero hu hv)
      (r := 2 * (u * v + 1) * (u * v - u - v - 1)) ?_
    rw [show ((2 * u / d1) * (2 * v / d2) + 1) * (d1 * d2) ^ 2 =
      (4 * u * v + d1 * d2) * d1 * d2 by field_simp [hu, hv]; ring, ← ht, tPoly_def]
    dsimp only [d1, d2]; ring
  · rw [hrew]
    refine isSquare_of_mul_sq (d := d3) hden (r := u * v - u + v + 1) ?_
    rw [show ((2 * u / d1) * (2 * d1 * d2 / d3 ^ 2) + 1) * d3 ^ 2 =
      4 * u * d2 + d3 ^ 2 by field_simp [hu, hden]; ring]; dsimp only [d2, d3]; ring
  · rw [hrew]
    refine isSquare_of_mul_sq (d := d3) hden (r := u * v + u - v + 1) ?_
    rw [show ((2 * v / d2) * (2 * d1 * d2 / d3 ^ 2) + 1) * d3 ^ 2 =
      4 * v * d1 + d3 ^ 2 by field_simp [hv, hden]; ring]; dsimp only [d1, d3]; ring
  · refine isSquare_of_mul_sq (d := d1) hu (r := u ^ 2 + 1) ?_
    rw [show ((2 * u / d1) ^ 2 + 1) * d1 ^ 2 = 4 * u ^ 2 + d1 ^ 2 by field_simp [hu]; ring]
    dsimp only [d1]; ring
  · refine isSquare_of_mul_sq (d := d2) hv (r := v ^ 2 + 1) ?_
    rw [show ((2 * v / d2) ^ 2 + 1) * d2 ^ 2 = 4 * v ^ 2 + d2 ^ 2 by field_simp [hv]; ring]
    dsimp only [d2]; ring
  · rw [hrew]
    refine mul_eq_zero_clear (D := d1 ^ 2 * d2 ^ 2 * d3 ^ 8)
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)) (pow_ne_zero 8 hden)) ?_
    rw [orderThreePoly_f1_clear hu hv hden, show
        3 * d1 ^ 2 * d2 ^ 2 * d3 ^ 8 +
        4 * ((2 * u) * (2 * v) * d1 * d2 * d3 ^ 8 + (2 * u) * 2 * d1 ^ 2 * d2 ^ 3 * d3 ^ 6 +
          (2 * v) * 2 * d1 ^ 3 * d2 ^ 2 * d3 ^ 6) +
        6 * (2 * u) * (2 * v) * 2 * ((2 * u) * d1 * d2 ^ 2 * d3 ^ 6 +
          (2 * v) * d1 ^ 2 * d2 * d3 ^ 6 + 2 * d1 ^ 3 * d2 ^ 3 * d3 ^ 4) -
        ((2 * u) * (2 * v) * 2) ^ 2 * (-12 * d1 ^ 2 * d2 ^ 2 * d3 ^ 4 +
          (2 * u) ^ 2 * d2 ^ 2 * d3 ^ 4 + (2 * v) ^ 2 * d1 ^ 2 * d3 ^ 4 +
          2 ^ 2 * d1 ^ 4 * d2 ^ 4 - 2 * (2 * u) * (2 * v) * d1 * d2 * d3 ^ 4 -
          2 * (2 * u) * 2 * d1 ^ 2 * d2 ^ 3 * d3 ^ 2 -
          2 * (2 * v) * 2 * d1 ^ 3 * d2 ^ 2 * d3 ^ 2) =
        curvePoly u v * curvePolyS1 u v * (u * v - u + v + 1) ^ 2 * (u * v + u - v + 1) ^ 2 by
      rw [curvePoly_def, curvePolyS1_def]; dsimp only [d1, d2, d3]; ring, hC]
    simp

private lemma familyF2_aK_param {u v : ℚ} (hC : curvePoly u v = 0) (hdef : familyF2Defined u v) :
    let a := 2 * u / ((u - 1) * (u + 1))
    let K := -(u * v - v + u + 1) / (u * v + v + 1 - u)
    let b := (K ^ 2 - 1) / (2 * K)
    K ≠ 0 ∧ familyF2 u v = (a, b, a + 2 * K * (a * b + 1)) ∧
      2 * K ^ 4 * a ^ 2 - 4 * K ^ 3 * a ^ 2 + 3 * K ^ 3 * a + 2 * K ^ 2 * a ^ 2 -
        8 * K ^ 2 * a + 5 * K * a - 4 * K + 2 = 0 := by
  obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef
  set d0 := (u - 1) * (u + 1); set d1 := u * v + v + 1 - u; set d2 := u * v - v + u + 1
  intro a K b
  have hK : K ≠ 0 := div_ne_zero (neg_ne_zero.mpr h2) h1
  have hKeq : K = -d2 / d1 := rfl
  have hbeq : b = (d2 ^ 2 - d1 ^ 2) / (-2 * d1 * d2) := by
    dsimp only [b]; rw [hKeq]; field_simp [h1, h2]
  refine ⟨hK, ?_, ?_⟩
  · simp only [familyF2_def, Prod.mk.injEq]
    refine ⟨rfl, ?_, ?_⟩
    · rw [hbeq, ← neg_div]
      change -(2 * (u - v) * (u * v + 1)) / (d1 * d2) = _
      rw [div_eq_div_iff (mul_ne_zero h1 h2) (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2)]
      dsimp only [d1, d2]; ring
    · rw [hbeq, hKeq, ← neg_div]
      change -(2 * d2 * (u ^ 3 * v - u ^ 3 - v - 1)) / (d0 * d1 ^ 2) =
        2 * u / d0 + 2 * (-d2 / d1) * (2 * u / d0 * ((d2 ^ 2 - d1 ^ 2) / (-2 * d1 * d2)) + 1)
      field_simp [hu, h1, h2]; dsimp only [d0, d1, d2]; ring
  · have hmul : (2 * K ^ 4 * a ^ 2 - 4 * K ^ 3 * a ^ 2 + 3 * K ^ 3 * a + 2 * K ^ 2 * a ^ 2 -
        8 * K ^ 2 * a + 5 * K * a - 4 * K + 2) * (d0 ^ 2 * d1 ^ 4) =
        2 * (u ^ 2 + 1) ^ 2 * curvePoly u v := by
      have haeq : a = 2 * u / d0 := rfl
      rw [haeq, hKeq, curvePoly_def]; field_simp [hu, h1]; dsimp only [d0, d1, d2]; ring
    rw [hC, mul_zero] at hmul
    exact mul_eq_zero_clear (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 4 h1)) hmul

private lemma orderThreePoly_f2_aK {a K : ℚ} (hK : K ≠ 0) :
    let b := (K ^ 2 - 1) / (2 * K)
    orderThreePoly a b (a + 2 * K * (a * b + 1)) =
      -(K ^ 2 * a + 2 * K - a) ^ 2 *
        (2 * K ^ 4 * a ^ 2 - 4 * K ^ 3 * a ^ 2 + 3 * K ^ 3 * a + 2 * K ^ 2 * a ^ 2 -
          8 * K ^ 2 * a + 5 * K * a - 4 * K + 2) *
        (2 * K ^ 4 * a ^ 2 + 4 * K ^ 3 * a ^ 2 + 3 * K ^ 3 * a + 2 * K ^ 2 * a ^ 2 +
          8 * K ^ 2 * a + 5 * K * a + 4 * K + 2) / (16 * K ^ 2) := by
  intro b
  have hc : a + 2 * K * (a * b + 1) = K ^ 2 * a + 2 * K := by
    dsimp only [b]; field_simp [hK]; ring
  rw [hc, orderThreePoly_def]
  dsimp only [b]
  field_simp [hK]
  ring

/-- Every well-defined, distinct, nonzero triple from $\mathcal{F}_2(u, v)$ with
$(u, v) \in C(\mathbb{Q})$ is a special rational Diophantine triple. -/
theorem familyF2_isSpecialTriple {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF2Defined u v) (hdist : TripleDistinctNonzero (familyF2 u v)) :
    let (a, b, c) := familyF2 u v
    IsSpecialTriple a b c := by
  obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef
  simp only [familyF2_def, tripleDistinctNonzero_iff] at hdist
  obtain ⟨ha, hb, hc, hab, hac, hbc⟩ := hdist
  have ht := tPoly_eq_sq_of_curvePoly_eq_zero hC
  set d0 := (u - 1) * (u + 1); set d1 := u * v + v + 1 - u; set d2 := u * v - v + u + 1
  have hrew : 2 * (u * v - v + u + 1) * (u ^ 3 * v - u ^ 3 - v - 1) /
      ((u - 1) * (u + 1) * (u * v + v + 1 - u) ^ 2) =
      (2 * (u ^ 3 * v - u ^ 3 - v - 1)) * d2 / (d0 * d1 ^ 2) := by dsimp only [d0, d1, d2]; ring
  simp only [familyF2_def, isSpecialTriple_iff, isRatDiophantineTriple_iff, isStrongElement_iff]
  refine ⟨⟨ha, hb, hc, hab, hac, hbc, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine isSquare_of_mul_sq (d := d0 * d1 * d2) (mul_ne_zero (mul_ne_zero hu h1) h2)
      (r := (u ^ 2 + 1) * (2 * (u * v + 1) * (u * v - u - v - 1))) ?_
    rw [show (2 * u / d0 * -(2 * (u - v) * (u * v + 1) / (d1 * d2)) + 1) * (d0 * d1 * d2) ^ 2 =
      (d0 * d1 * d2 - 4 * u * (u - v) * (u * v + 1)) * (d0 * d1 * d2) by
      field_simp [hu, h1, h2]; ring, mul_pow, ← ht, tPoly_def]
    dsimp only [d0, d1, d2]; ring
  · rw [hrew]
    refine isSquare_of_mul_sq (d := d0 * d1) (mul_ne_zero hu h1)
      (r := (u ^ 2 + 1) * (u * v - u - v - 1)) ?_
    rw [show (2 * u / d0 * -((2 * (u ^ 3 * v - u ^ 3 - v - 1)) * d2 / (d0 * d1 ^ 2)) + 1) *
      (d0 * d1) ^ 2 = d0 ^ 2 * d1 ^ 2 - 4 * u * (u ^ 3 * v - u ^ 3 - v - 1) * d2 by
      field_simp [hu, h1]; ring]; dsimp only [d0, d1, d2]; ring
  · rw [hrew]
    refine isSquare_of_mul_sq (d := d0 * d1 ^ 2) (mul_ne_zero hu (pow_ne_zero 2 h1))
      (r := (u ^ 2 + 1) * (2 * (u * v + 1) * (u * v - u - v - 1))) ?_
    rw [show (-(2 * (u - v) * (u * v + 1) / (d1 * d2)) *
        -((2 * (u ^ 3 * v - u ^ 3 - v - 1)) * d2 / (d0 * d1 ^ 2)) + 1) * (d0 * d1 ^ 2) ^ 2 =
      (d0 * d1 ^ 3 + 4 * (u - v) * (u * v + 1) * (u ^ 3 * v - u ^ 3 - v - 1)) * (d0 * d1) by
      field_simp [hu, h1, h2]; ring, mul_pow, ← ht, tPoly_def]
    dsimp only [d0, d1, d2]; ring
  · refine isSquare_of_mul_sq (d := d0) hu (r := u ^ 2 + 1) ?_
    rw [show ((2 * u / d0) ^ 2 + 1) * d0 ^ 2 = 4 * u ^ 2 + d0 ^ 2 by field_simp [hu]; ring]
    dsimp only [d0]; ring
  · refine isSquare_of_mul_sq (d := d1 * d2) (mul_ne_zero h1 h2)
      (r := (u ^ 2 + 1) * (v ^ 2 + 1)) ?_
    rw [show ((-(2 * (u - v) * (u * v + 1) / (d1 * d2))) ^ 2 + 1) * (d1 * d2) ^ 2 =
      4 * (u - v) ^ 2 * (u * v + 1) ^ 2 + (d1 * d2) ^ 2 by field_simp [h1, h2]; ring]
    dsimp only [d1, d2]; ring
  · obtain ⟨hK, hF2, hf1⟩ := familyF2_aK_param hC hdef
    set a := 2 * u / ((u - 1) * (u + 1))
    set K := -(u * v - v + u + 1) / (u * v + v + 1 - u)
    set b := (K ^ 2 - 1) / (2 * K)
    rw [show -(2 * (u - v) * (u * v + 1) / (d1 * d2)) = b by
        simpa [familyF2_def, d1, d2] using congrArg (fun x => x.2.1) hF2,
      show -(2 * (u * v - v + u + 1) * (u ^ 3 * v - u ^ 3 - v - 1) / (d0 * d1 ^ 2)) =
        a + 2 * K * (a * b + 1) by
        simpa [familyF2_def, d0, d1] using congrArg (fun x => x.2.2) hF2,
      orderThreePoly_f2_aK hK, hf1]
    simp

/-- Every well-defined, distinct, nonzero triple from $\mathcal{F}_3(u, v)$ with
$(u, v) \in C(\mathbb{Q})$ is a special rational Diophantine triple. -/
theorem familyF3_isSpecialTriple {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF3Defined u v) (hdist : TripleDistinctNonzero (familyF3 u v)) :
    let (a, b, c) := familyF3 u v
    IsSpecialTriple a b c := by
  have hsp2 := familyF2_isSpecialTriple (by rw [curvePoly_swap]; exact hC)
    (familyF2Defined_of_familyF3 hdef) (familyF2_dist_of_familyF3 hdist)
  rw [remark1_F2_swap u v] at hsp2
  simp only [isSpecialTriple_iff, isRatDiophantineTriple_iff, isStrongElement_iff] at hsp2 ⊢
  obtain ⟨⟨ha, hb, hc, hab, hac, hbc, h1, h2, h3⟩, hsa, hsb, hS⟩ := hsp2
  exact ⟨⟨neg_ne_zero.mp ha, neg_ne_zero.mp hb, neg_ne_zero.mp hc,
    fun h => hab (by rw [h]), fun h => hac (by rw [h]), fun h => hbc (by rw [h]),
    by simpa [neg_mul_neg] using h1, by simpa [neg_mul_neg] using h2,
    by simpa [neg_mul_neg] using h3⟩,
    by simpa [neg_sq] using hsa, by simpa [neg_sq] using hsb,
    by simpa [orderThreePoly_neg] using hS⟩

/-! ### Infinitude of valid $\mathcal{F}_1$ points and triples on $C(\mathbb{Q})$ -/

private lemma familyF1_ne_ac_of_curvePoly {u v : ℚ} (hC : curvePoly u v = 0)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : u ≠ -1) (hden : -v + u * v - u - 1 ≠ 0) :
    2 * u / ((u - 1) * (u + 1)) ≠
      2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) / (-v + u * v - u - 1) ^ 2 := by
  intro heq
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hu2' : u + 1 ≠ 0 := fun h => hum1 (by linarith)
  have hnum : (u * v + u - v + 1) * (u ^ 3 * v - u ^ 3 - v - 1) = 0 := by
    rw [div_eq_div_iff (mul_ne_zero hu1' hu2') (pow_ne_zero 2 hden)] at heq
    linear_combination -heq / 2
  rcases mul_eq_zero.mp hnum with hf1 | hf2
  · rw [show v = -(u + 1) / (u - 1) by rw [eq_div_iff hu1']; linarith, curvePoly_def] at hC
    have hval : 16 * (u - 1) ^ 2 * (u + 1) ^ 2 * (u ^ 2 + 1) ^ 2 = 0 := by
      field_simp [hu1'] at hC; linear_combination hC
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu1'))
      (pow_ne_zero 2 hu2')) (by positivity) hval
  · have hu3 : u ^ 3 - 1 ≠ 0 := by
      rw [show u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) by ring]
      exact mul_ne_zero hu1' (by nlinarith [sq_nonneg (2 * u + 1)])
    rw [show v = (u ^ 3 + 1) / (u ^ 3 - 1) by rw [eq_div_iff hu3]; linarith, curvePoly_def] at hC
    have hval : 16 * u ^ 2 * (u - 1) ^ 3 * (u + 1) ^ 3 * (u ^ 2 + 1) ^ 2 *
        (u ^ 2 + 2 * u - 1) = 0 := by field_simp [hu3] at hC; linear_combination hC
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (pow_ne_zero 2 hu0)) (pow_ne_zero 3 hu1')) (pow_ne_zero 3 hu2')) (by positivity))
      (fun h => rat_sq_ne_2 (u + 1) (by linarith)) hval

private def badF1Points : Finset (ℚ × ℚ) :=
  {(1, -1), (-1, 0), (-1, 1), (0, 3), (0, -1), (3, 0), (-1, -1), (1, 1), (0, 0)}

private lemma curvePoly_fst_ne_bad {u v : ℚ} (hC : curvePoly u v = 0)
    (h1 : (1, -1) ≠ (u, v)) (h2 : (-1, 0) ≠ (u, v)) (h3 : (-1, 1) ≠ (u, v))
    (h4 : (0, 3) ≠ (u, v)) (h5 : (0, -1) ≠ (u, v)) : u ≠ 1 ∧ u ≠ -1 ∧ u ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; subst h; rw [curvePoly_def] at hC
    have hv : v = -1 := by have : (v + 1) ^ 2 = 0 := by linarith
                           nlinarith
    exact h1 (by simp [hv])
  · intro h; subst h; rw [curvePoly_def] at hC
    rcases mul_eq_zero.mp (show 16 * v ^ 2 * (v - 1) ^ 2 = 0 by linarith) with hv0 | hv1
    · exact h2 (by have : v = 0 := by nlinarith
                   simp [this])
    · exact h3 (by have : v = 1 := by nlinarith
                   simp [this])
  · intro h; subst h; rw [curvePoly_def] at hC
    rcases mul_eq_zero.mp (show (v - 3) * (v + 1) ^ 3 = 0 by linarith) with hv3 | hvm1
    · exact h4 (by have : v = 3 := by linarith
                   simp [this])
    · exact h5 (by have := eq_zero_of_pow_eq_zero hvm1
                   have : v = -1 := by linarith
                   simp [this])

private lemma familyF1_valid_of_notMem_bad {u v : ℚ} (hC : curvePoly u v = 0)
    (hbad : (u, v) ∉ badF1Points) :
    familyF1Defined u v ∧ TripleDistinctNonzero (familyF1 u v) := by
  have hne : ∀ p ∈ badF1Points, p ≠ (u, v) := fun p hp h => hbad (h ▸ hp)
  obtain ⟨hu1, hum1, hu0⟩ := curvePoly_fst_ne_bad hC
    (hne _ (by simp [badF1Points])) (hne _ (by simp [badF1Points]))
    (hne _ (by simp [badF1Points])) (hne _ (by simp [badF1Points]))
    (hne _ (by simp [badF1Points]))
  have hC' : curvePoly v u = 0 := by rw [curvePoly_swap]; exact hC
  obtain ⟨hv1, hvm1, hv0⟩ := curvePoly_fst_ne_bad hC'
    (fun h => hum1 (by simpa using (congrArg Prod.snd h).symm))
    (fun h => hu0 (by simpa using (congrArg Prod.snd h).symm))
    (fun h => hu1 (by simpa using (congrArg Prod.snd h).symm))
    (fun h => hne (3, 0) (by simp [badF1Points])
      (Prod.ext (by simpa using congrArg Prod.snd h) (by simpa using congrArg Prod.fst h)))
    (fun h => hum1 (by simpa using (congrArg Prod.snd h).symm))
  have hu1' : u - 1 ≠ 0 := sub_ne_zero.mpr hu1
  have hu2' : u + 1 ≠ 0 := fun h => hum1 (by linarith)
  have hu_fac : (u - 1) * (u + 1) ≠ 0 := mul_ne_zero hu1' hu2'
  have hv_fac : (v - 1) * (v + 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hv1) (fun h => hvm1 (by linarith))
  have hden : -v + u * v - u - 1 ≠ 0 := by
    intro h
    rw [show v = (u + 1) / (u - 1) by rw [eq_div_iff hu1']; linarith, curvePoly_def] at hC
    have hval : 32 * u ^ 2 * (u - 1) ^ 2 * (u + 1) ^ 2 = 0 := by
      field_simp [hu1'] at hC; linear_combination -hC
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hu0))
      (pow_ne_zero 2 hu1')) (pow_ne_zero 2 hu2') hval
  refine ⟨by rw [familyF1Defined_iff]; exact ⟨hu_fac, hv_fac, hden⟩, ?_⟩
  rw [familyF1_def, tripleDistinctNonzero_iff]
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) hu0) hu_fac,
    div_ne_zero (mul_ne_zero (by norm_num) hv0) hv_fac,
    div_ne_zero (by
      rw [show 2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) =
        2 * ((v - 1) * (v + 1)) * ((u - 1) * (u + 1)) by ring]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hv_fac) hu_fac) (pow_ne_zero 2 hden), ?_, ?_, ?_⟩
  · intro hab
    have hnum : (u - v) * (u * v + 1) = 0 := by
      rw [div_eq_div_iff hu_fac hv_fac] at hab; linear_combination -hab / 2
    rcases mul_eq_zero.mp hnum with huv | huv1
    · rw [show v = u by linarith, curvePoly_def] at hC
      have hq2 : 3 * u ^ 2 - 4 * u - 3 ≠ 0 := fun h =>
        rat_sq_ne_13 (3 * u - 2) (by
          have hid : (3 * u - 2) ^ 2 = 3 * (3 * u ^ 2 - 4 * u - 3) + 13 := by ring
          linarith)
      exact mul_ne_zero (mul_ne_zero (by positivity) (fun h => rat_sq_ne_5 (u - 2) (by linarith)))
        hq2 (show (u ^ 2 + 1) ^ 2 * (u ^ 2 - 4 * u - 1) * (3 * u ^ 2 - 4 * u - 3) = 0 by linarith)
    · rw [show v = -u⁻¹ by field_simp [hu0]; linarith, curvePoly_def] at hC
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu1') (pow_ne_zero 2 hu2')) (by positivity)
        (show (u - 1) ^ 2 * (u + 1) ^ 2 * (u ^ 2 + 1) ^ 2 = 0 by
          field_simp [hu0] at hC; linear_combination -hC)
  · exact familyF1_ne_ac_of_curvePoly hC hu0 hu1 hum1 hden
  · have hbc' := familyF1_ne_ac_of_curvePoly hC' hv0 hv1 hvm1 (fun h => hden (by linarith))
    intro hbc; apply hbc'
    rw [show 2 * (u - 1) * (u + 1) * (v - 1) * (v + 1) =
        2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) by ring,
      show (-u + v * u - v - 1) ^ 2 = (-v + u * v - u - 1) ^ 2 by ring]
    exact hbc

/-- There are infinitely many rational points `(u, v) ∈ C(ℚ)` at which `familyF1 u v` is defined
and has distinct nonzero entries. -/
theorem infinite_curveC_valid_F1 :
    {p : ℚ × ℚ | curvePoly p.1 p.2 = 0 ∧ familyF1Defined p.1 p.2 ∧
      TripleDistinctNonzero (familyF1 p.1 p.2)}.Infinite := by
  refine (infinite_curveC_points.sdiff badF1Points.finite_toSet).mono ?_
  rintro ⟨u, v⟩ ⟨hC, hnotbad⟩
  exact ⟨hC, familyF1_valid_of_notMem_bad hC hnotbad⟩

/-- The parametric family $\mathcal{F}_1$ produces infinitely many distinct valid triples as
`(u, v)` ranges over $C(\mathbb{Q})$. -/
theorem infinite_familyF1_triples :
    {T : ℚ × ℚ × ℚ | ∃ u v : ℚ, curvePoly u v = 0 ∧ familyF1Defined u v ∧
      TripleDistinctNonzero T ∧ T = familyF1 u v}.Infinite := by
  let S_valid : Set (ℚ × ℚ) :=
    {p : ℚ × ℚ | curvePoly p.1 p.2 = 0 ∧ familyF1Defined p.1 p.2 ∧
      TripleDistinctNonzero (familyF1 p.1 p.2)}
  let f : ℚ × ℚ → ℚ × ℚ × ℚ := fun p => familyF1 p.1 p.2
  have hfib_fin : ∀ T : ℚ × ℚ × ℚ, (S_valid ∩ f ⁻¹' {T}).Finite := by
    intro T
    by_cases hne : ∃ p ∈ S_valid, f p = T
    · obtain ⟨⟨u₀, v₀⟩, hp₀, rfl⟩ := hne
      have hd := hp₀.2.2; rw [familyF1_def, tripleDistinctNonzero_iff] at hd
      have hu₀ : u₀ ≠ 0 := fun h => by subst h; exact hd.1 (by simp)
      have hv₀ : v₀ ≠ 0 := fun h => by subst h; exact hd.2.1 (by simp)
      refine ((Set.Finite.insert u₀ (Set.finite_singleton (-u₀⁻¹))).prod
        (Set.Finite.insert v₀ (Set.finite_singleton (-v₀⁻¹)))).subset ?_
      rintro ⟨u, v⟩ ⟨hp, hfeq⟩
      have heq1 : 2 * u / ((u - 1) * (u + 1)) = 2 * u₀ / ((u₀ - 1) * (u₀ + 1)) := by
        simpa [f, familyF1_def] using congrArg Prod.fst hfeq
      have heq2 : 2 * v / ((v - 1) * (v + 1)) = 2 * v₀ / ((v₀ - 1) * (v₀ + 1)) := by
        simpa [f, familyF1_def] using congrArg (fun x => x.2.1) hfeq
      have hprod1 : (u - u₀) * (u * u₀ + 1) = 0 := by
        rw [div_eq_div_iff ((familyF1Defined_iff u v).mp hp.2.1).1
          ((familyF1Defined_iff u₀ v₀).mp hp₀.2.1).1] at heq1
        linear_combination -heq1 / 2
      have hprod2 : (v - v₀) * (v * v₀ + 1) = 0 := by
        rw [div_eq_div_iff ((familyF1Defined_iff u v).mp hp.2.1).2.1
          ((familyF1Defined_iff u₀ v₀).mp hp₀.2.1).2.1] at heq2
        linear_combination -heq2 / 2
      exact ⟨(mul_eq_zero.mp hprod1).imp (fun h => by linarith)
        (fun h => by simp only [Set.mem_singleton_iff]; field_simp [hu₀]; linarith),
        (mul_eq_zero.mp hprod2).imp (fun h => by linarith)
        (fun h => by simp only [Set.mem_singleton_iff]; field_simp [hv₀]; linarith)⟩
    · push Not at hne
      rw [show S_valid ∩ f ⁻¹' {T} = ∅ by
        ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]; exact hne p]
      exact Set.finite_empty
  have himg_inf : (f '' S_valid).Infinite := fun hfin =>
    infinite_curveC_valid_F1 ((hfin.biUnion fun T _ => hfib_fin T).subset fun p hp =>
      Set.mem_biUnion ⟨p, hp, rfl⟩ ⟨hp, rfl⟩)
  refine himg_inf.mono ?_
  rintro T ⟨⟨u, v⟩, ⟨hC, hdef, hdist⟩, rfl⟩; exact ⟨u, v, hC, hdef, hdist, rfl⟩

/-! ### Non-torsion resultant lemmas: $r_4(a, b, c, 0) \neq 0$ on $C(\mathbb{Q})$ -/

private lemma poly_f1_factor1_ne_zero {u v : ℚ} (hC : curvePoly u v = 0)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    u ^ 2 * v - u ^ 2 + u * v ^ 2 + u - v ^ 2 + v + 2 ≠ 0 := by
  intro hQ
  set Q := u ^ 2 * v - u ^ 2 + u * v ^ 2 + u - v ^ 2 + v + 2
  set L1 := -3 * u ^ 6 - 6 * u ^ 5 + 5 * u ^ 4 - 12 * u ^ 3 + 7 * u ^ 2 - 14 * u - 9
  set L0 := 3 * u ^ 6 - 11 * u ^ 4 + 4 * u ^ 3 + u ^ 2 - 20 * u - 9
  set quot := 3 * u ^ 6 - 3 * u ^ 5 * v + 9 * u ^ 5 + 3 * u ^ 4 * v ^ 2 - 3 * u ^ 4 * v +
    7 * u ^ 4 - 8 * u ^ 3 * v ^ 2 + 8 * u ^ 3 + 6 * u ^ 2 * v ^ 2 - 4 * u ^ 2 * v +
    19 * u ^ 2 + 11 * u * v + 15 * u - v ^ 2 - v + 3
  have hdiv : (u - 1) * curvePoly u v - quot * Q = (u + 1) ^ 2 * (L1 * v + L0) := by
    rw [curvePoly_def]; dsimp only [Q, L1, L0, quot]; ring
  rw [hC, hQ, mul_zero, mul_zero, sub_zero] at hdiv
  have hup : u + 1 ≠ 0 := fun h => hum1 (by linarith)
  have hzero := quad_elim_zero (c2 := u - 1) (c1 := u ^ 2 + 1) (c0 := -((u - 2) * (u + 1)))
    (by dsimp only [Q] at hQ; linarith)
    ((mul_eq_zero.mp hdiv.symm).resolve_left (pow_ne_zero 2 hup))
  rw [show (u - 1) * L0 ^ 2 - (u ^ 2 + 1) * L0 * L1 + -((u - 2) * (u + 1)) * L1 ^ 2 =
      64 * u ^ 3 * (u - 1) ^ 3 * (u + 1) * (3 * u ^ 2 - 3 * u - 2) by
    dsimp only [L1, L0]; ring] at hzero
  have hq : 3 * u ^ 2 - 3 * u - 2 ≠ 0 := fun h =>
    rat_sq_ne_33 (6 * u - 3) (by
      have hid : (6 * u - 3) ^ 2 = 12 * (3 * u ^ 2 - 3 * u - 2) + 33 := by ring
      linarith)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu0))
    (pow_ne_zero 3 (sub_ne_zero.mpr hu1))) hup) hq hzero

private lemma poly_f1_factor2_ne_zero {u v : ℚ} (hC : curvePoly u v = 0)
    (hu0 : u ≠ 0) (hum1 : u ≠ -1) :
    u ^ 2 * v ^ 2 - u ^ 2 * v + u * v ^ 2 + u - 2 * v ^ 2 - v + 1 ≠ 0 := by
  intro hQ
  by_cases hu2 : u + 2 = 0
  · have hu : u = -2 := by linarith
    subst hu; have hv : v = -1 / 5 := by linarith
    subst hv; rw [curvePoly_def] at hC; norm_num at hC
  set Q := u ^ 2 * v ^ 2 - u ^ 2 * v + u * v ^ 2 + u - 2 * v ^ 2 - v + 1
  set L1 := u ^ 7 + 9 * u ^ 6 + 79 * u ^ 5 + 195 * u ^ 4 + 263 * u ^ 3 +
    167 * u ^ 2 + 137 * u + 45
  set L0 := -u ^ 7 - 7 * u ^ 6 + u ^ 5 + 83 * u ^ 4 + 249 * u ^ 3 +
    295 * u ^ 2 + 167 * u + 45
  set quot := 3 * u ^ 8 * v ^ 2 - 5 * u ^ 8 * v + u ^ 8 + 25 * u ^ 7 * v ^ 2 - 62 * u ^ 7 * v -
    2 * u ^ 7 + 71 * u ^ 6 * v ^ 2 - 314 * u ^ 6 * v - 75 * u ^ 6 + 51 * u ^ 5 * v ^ 2 -
    858 * u ^ 5 * v - 409 * u ^ 5 - 110 * u ^ 4 * v ^ 2 - 1425 * u ^ 4 * v - 1100 * u ^ 4 -
    184 * u ^ 3 * v ^ 2 - 1560 * u ^ 3 * v - 1653 * u ^ 3 - 1144 * u ^ 2 * v - 1374 * u ^ 2 +
    112 * u * v ^ 2 - 448 * u * v - 620 * u + 32 * v ^ 2 - 16 * v - 168
  have hdiv : (u + 2) ^ 6 * curvePoly u v - quot * Q = (u + 2) ^ 3 * (L1 * v + L0) := by
    rw [curvePoly_def]; dsimp only [Q, L1, L0, quot]; ring
  rw [hC, hQ, mul_zero, mul_zero, sub_zero] at hdiv
  have hzero := quad_elim_zero (c2 := (u - 1) * (u + 2)) (c1 := -(u ^ 2 + 1)) (c0 := u + 1)
    (by dsimp only [Q] at hQ; linarith)
    ((mul_eq_zero.mp hdiv.symm).resolve_left (pow_ne_zero 3 hu2))
  rw [show (u - 1) * (u + 2) * L0 ^ 2 - -(u ^ 2 + 1) * L0 * L1 + (u + 1) * L1 ^ 2 =
      -64 * u ^ 3 * (u + 1) ^ 2 * (u + 2) ^ 3 *
        (u ^ 3 - 5 * u ^ 2 - 5 * u - 7) * (u ^ 3 + 6 * u ^ 2 + 11 * u + 10) by
    dsimp only [L1, L0]; ring] at hzero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 3 hu0)) (pow_ne_zero 2 (fun h => hum1 (by linarith)))) (pow_ne_zero 3 hu2))
    (poly_cubic1_ne_zero u)) (poly_cubic2_ne_zero u) hzero

/-- For every valid triple `(a, b, c) = familyF1 u v` with `(u, v) ∈ C(ℚ)`, `r4 a b c 0 ≠ 0`. -/
theorem familyF1_r4_zero_ne_zero {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF1Defined u v) (hdist : TripleDistinctNonzero (familyF1 u v)) :
    let (a, b, c) := familyF1 u v
    r4 a b c 0 ≠ 0 := by
  obtain ⟨hu, hv, hden⟩ := (familyF1Defined_iff u v).mp hdef
  simp only [familyF1_def, tripleDistinctNonzero_iff] at hdist
  have hu0 : u ≠ 0 := fun h => hdist.1 (by simp [h])
  have hv0 : v ≠ 0 := fun h => hdist.2.1 (by simp [h])
  have hu1 : u ≠ 1 := fun h => hu (by simp [h])
  have hum1 : u ≠ -1 := fun h => hu (by simp [h])
  have hvm1 : v ≠ -1 := fun h => hv (by simp [h])
  simp only [familyF1_def, r4_def]; intro h0
  set d1 := (u - 1) * (u + 1); set d2 := (v - 1) * (v + 1); set d3 := -v + u * v - u - 1
  rw [show 2 * (v - 1) * (v + 1) * (u - 1) * (u + 1) / (-v + u * v - u - 1) ^ 2 =
      2 * d1 * d2 / d3 ^ 2 by dsimp only [d1, d2, d3]; ring] at h0
  have hnum : (2 * u * d2 * d3 ^ 2 + 2 * v * d1 * d3 ^ 2 - 2 * d1 ^ 2 * d2 ^ 2) ^ 2 -
      4 * (4 * u * v + d1 * d2) * d1 * d2 * d3 ^ 4 = 0 := by
    rw [show (2 * u * d2 * d3 ^ 2 + 2 * v * d1 * d3 ^ 2 - 2 * d1 ^ 2 * d2 ^ 2) ^ 2 -
        4 * (4 * u * v + d1 * d2) * d1 * d2 * d3 ^ 4 =
        ((2 * u / d1 + 2 * v / d2 - 2 * d1 * d2 / d3 ^ 2 - 0) ^ 2 -
          4 * (2 * u / d1 * (2 * v / d2) + 1) * (2 * d1 * d2 / d3 ^ 2 * 0 + 1)) *
          (d1 ^ 2 * d2 ^ 2 * d3 ^ 4) by field_simp [hu, hv, hden]; ring, h0, zero_mul]
  have hfac : (u ^ 2 * v - u ^ 2 + u * v ^ 2 + u - v ^ 2 + v + 2) *
      (u ^ 2 * v ^ 2 - u ^ 2 * v + u * v ^ 2 + u - 2 * v ^ 2 - v + 1) *
      (u ^ 2 * v ^ 2 + u ^ 2 * v - 2 * u ^ 2 - u * v ^ 2 - u + v + 1) *
      (2 * u ^ 2 * v ^ 2 - u ^ 2 * v - u ^ 2 - u * v ^ 2 - u - v ^ 2 - v) = 0 := by
    have hid : (2 * u * d2 * d3 ^ 2 + 2 * v * d1 * d3 ^ 2 - 2 * d1 ^ 2 * d2 ^ 2) ^ 2 -
        4 * (4 * u * v + d1 * d2) * d1 * d2 * d3 ^ 4 =
        4 * (u ^ 2 * v - u ^ 2 + u * v ^ 2 + u - v ^ 2 + v + 2) *
          (u ^ 2 * v ^ 2 - u ^ 2 * v + u * v ^ 2 + u - 2 * v ^ 2 - v + 1) *
          (u ^ 2 * v ^ 2 + u ^ 2 * v - 2 * u ^ 2 - u * v ^ 2 - u + v + 1) *
          (2 * u ^ 2 * v ^ 2 - u ^ 2 * v - u ^ 2 - u * v ^ 2 - u - v ^ 2 - v) := by
      dsimp only [d1, d2, d3]; ring
    linarith
  rcases mul_eq_zero.mp hfac with h123 | hf4
  · rcases mul_eq_zero.mp h123 with h12 | hf3
    · rcases mul_eq_zero.mp h12 with hf1 | hf2
      · exact poly_f1_factor1_ne_zero hC hu0 hu1 hum1 hf1
      · exact poly_f1_factor2_ne_zero hC hu0 hum1 hf2
    · exact poly_f1_factor2_ne_zero (by rw [curvePoly_swap]; exact hC) hv0 hvm1 (by linarith)
  · have hC' : curvePoly (-u⁻¹) (-v⁻¹) = 0 := by
      have hsym := curvePoly_neg_inv_both hu0 hv0; rw [hC] at hsym
      exact mul_eq_zero_clear (pow_ne_zero 4 hu0) (mul_eq_zero_clear (pow_ne_zero 4 hv0) hsym)
    exact poly_f1_factor1_ne_zero hC' (neg_ne_zero.mpr (inv_ne_zero hu0))
      (fun h => hum1 (by field_simp [hu0] at h; linarith))
      (fun h => hu1 (by field_simp [hu0] at h; linarith)) (by field_simp [hu0, hv0]; linarith)

private def curvePolyD (u w : ℚ) : ℚ :=
  u ^ 4 * w ^ 4 - 6 * u ^ 4 * w ^ 2 + 8 * u ^ 4 * w - 3 * u ^ 4
    + 4 * u ^ 3 * w ^ 3 - 16 * u ^ 3 * w ^ 2 - 4 * u ^ 3 * w + 16 * u ^ 3
    - 2 * u ^ 2 * w ^ 4 - 4 * u ^ 2 * w ^ 2 - 48 * u ^ 2 * w - 10 * u ^ 2
    - 4 * u * w ^ 3 + 16 * u * w ^ 2 + 4 * u * w - 16 * u
    + w ^ 4 - 6 * w ^ 2 + 8 * w - 3

private lemma familyF2_w_param {u v : ℚ} (hC : curvePoly u v = 0) (hdef : familyF2Defined u v)
    (huv1 : u * v + 1 ≠ 0) :
    let w := (u - v) / (u * v + 1)
    w - 1 ≠ 0 ∧ w + 1 ≠ 0 ∧ curvePolyD u w = 0 ∧
      familyF2 u v =
        (2 * u / ((u - 1) * (u + 1)),
         2 * w / ((w - 1) * (w + 1)),
         2 * (w + 1) * (u ^ 2 * w - u ^ 2 + u * w + u - w + 1) /
           ((u - 1) * (u + 1) * (w - 1) ^ 2)) := by
  obtain ⟨hu, h1, h2⟩ := (familyF2Defined_iff u v).mp hdef
  intro w
  have hw1_eq : w - 1 = -(u * v + v + 1 - u) / (u * v + 1) := by
    dsimp only [w]; field_simp [huv1]; ring
  have hw2_eq : w + 1 = (u * v - v + u + 1) / (u * v + 1) := by
    dsimp only [w]; field_simp [huv1]; ring
  have hw1 : w - 1 ≠ 0 := by rw [hw1_eq]; exact div_ne_zero (neg_ne_zero.mpr h1) huv1
  have hw2 : w + 1 ≠ 0 := by rw [hw2_eq]; exact div_ne_zero h2 huv1
  refine ⟨hw1, hw2, ?_, ?_⟩
  · have hmul : curvePolyD u w * (u * v + 1) ^ 4 = -(u ^ 2 + 1) ^ 2 * curvePoly u v := by
      dsimp only [curvePolyD, w]; rw [curvePoly_def]; field_simp [huv1]; ring
    rw [hC, mul_zero] at hmul
    exact mul_eq_zero_clear (pow_ne_zero 4 huv1) hmul
  · simp only [familyF2_def, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_⟩
    · rw [hw1_eq, hw2_eq]; dsimp only [w]; field_simp [huv1, h1, h2]
    · rw [hw1_eq, hw2_eq]; dsimp only [w]; field_simp [hu, huv1, h1, h2]; ring

private lemma poly_f2w_factor2_ne_zero {u w : ℚ} (hD : curvePolyD u w = 0)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    u ^ 2 * w ^ 2 + u ^ 2 * w - 2 * u ^ 2 + 4 * u * w + 4 * u - w ^ 2 - w + 2 ≠ 0 := by
  intro hQ
  set Q := u ^ 2 * w ^ 2 + u ^ 2 * w - 2 * u ^ 2 + 4 * u * w + 4 * u - w ^ 2 - w + 2
  set L1 := 9 * u ^ 6 + 28 * u ^ 5 + 21 * u ^ 4 + 8 * u ^ 3 - 21 * u ^ 2 + 28 * u - 9
  set L0 := -9 * u ^ 6 - 4 * u ^ 5 + 43 * u ^ 4 + 72 * u ^ 3 - 43 * u ^ 2 - 4 * u + 9
  set quot := u ^ 4 * w ^ 2 - u ^ 4 * w - 3 * u ^ 4 - 16 * u ^ 3 - 2 * u ^ 2 * w ^ 2 +
    2 * u ^ 2 * w - 10 * u ^ 2 + 16 * u + w ^ 2 - w - 3
  have hdiv : (u - 1) * (u + 1) * curvePolyD u w - quot * Q = L1 * w + L0 := by
    dsimp only [curvePolyD, Q, L1, L0, quot]; ring
  rw [hD, hQ, mul_zero, mul_zero, sub_zero] at hdiv
  have hzero := quad_elim_zero (c2 := u ^ 2 - 1) (c1 := u ^ 2 + 4 * u - 1)
    (c0 := -2 * u ^ 2 + 4 * u + 2) (by dsimp only [Q] at hQ; linarith) hdiv.symm
  rw [show (u ^ 2 - 1) * L0 ^ 2 - (u ^ 2 + 4 * u - 1) * L0 * L1 +
      (-2 * u ^ 2 + 4 * u + 2) * L1 ^ 2 = -1024 * u ^ 3 * (u - 1) ^ 4 * (u + 1) ^ 4 by
    dsimp only [L1, L0]; ring] at hzero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hu0))
    (pow_ne_zero 4 (sub_ne_zero.mpr hu1))) (pow_ne_zero 4 (fun h => hum1 (by linarith))) hzero

private lemma poly_f2w_factor3_ne_zero {u w : ℚ} (hD : curvePolyD u w = 0)
    (hu0 : u ≠ 0) (hu1 : u ≠ 1) (hum1 : u ≠ -1) :
    2 * u ^ 2 * w ^ 2 - u ^ 2 * w - u ^ 2 + 4 * u * w ^ 2 + 4 * u * w - 2 * w ^ 2 + w + 1 ≠ 0 := by
  intro hQ
  set Q := 2 * u ^ 2 * w ^ 2 - u ^ 2 * w - u ^ 2 + 4 * u * w ^ 2 + 4 * u * w - 2 * w ^ 2 + w + 1
  set L1 := 45 * u ^ 10 + 292 * u ^ 9 + 351 * u ^ 8 - 1424 * u ^ 7 - 2558 * u ^ 6 +
    1240 * u ^ 5 + 2558 * u ^ 4 - 1424 * u ^ 3 - 351 * u ^ 2 + 292 * u - 45
  set L0 := -45 * u ^ 10 - 172 * u ^ 9 + 161 * u ^ 8 + 688 * u ^ 7 - 1026 * u ^ 6 -
    2056 * u ^ 5 + 1026 * u ^ 4 + 688 * u ^ 3 - 161 * u ^ 2 - 172 * u + 45
  set quot := 4 * u ^ 14 * w ^ 2 + 2 * u ^ 14 * w - 21 * u ^ 14 + 40 * u ^ 13 * w ^ 2 +
    24 * u ^ 13 * w - 282 * u ^ 13 + 132 * u ^ 12 * w ^ 2 + 130 * u ^ 12 * w - 1457 * u ^ 12 +
    80 * u ^ 11 * w ^ 2 + 368 * u ^ 11 * w - 3420 * u ^ 11 - 396 * u ^ 10 * w ^ 2 +
    378 * u ^ 10 * w - 2373 * u ^ 10 - 552 * u ^ 9 * w ^ 2 - 536 * u ^ 9 * w + 4442 * u ^ 9 +
    500 * u ^ 8 * w ^ 2 - 1286 * u ^ 8 * w + 6871 * u ^ 8 + 864 * u ^ 7 * w ^ 2 +
    288 * u ^ 7 * w - 3528 * u ^ 7 - 500 * u ^ 6 * w ^ 2 + 1286 * u ^ 6 * w - 6871 * u ^ 6 -
    552 * u ^ 5 * w ^ 2 - 536 * u ^ 5 * w + 4442 * u ^ 5 + 396 * u ^ 4 * w ^ 2 -
    378 * u ^ 4 * w + 2373 * u ^ 4 + 80 * u ^ 3 * w ^ 2 + 368 * u ^ 3 * w - 3420 * u ^ 3 -
    132 * u ^ 2 * w ^ 2 - 130 * u ^ 2 * w + 1457 * u ^ 2 + 40 * u * w ^ 2 + 24 * u * w -
    282 * u - 4 * w ^ 2 - 2 * w + 21
  have hdiv : 8 * (u ^ 2 + 2 * u - 1) ^ 6 * curvePolyD u w - quot * Q =
      (u ^ 2 + 2 * u - 1) ^ 3 * (L1 * w + L0) := by
    dsimp only [curvePolyD, Q, L1, L0, quot]; ring
  rw [hD, hQ, mul_zero, mul_zero, sub_zero] at hdiv
  have hq2 : u ^ 2 + 2 * u - 1 ≠ 0 := fun h => rat_sq_ne_2 (u + 1) (by linarith)
  have hzero := quad_elim_zero (c2 := 2 * u ^ 2 + 4 * u - 2) (c1 := -u ^ 2 + 4 * u + 1)
    (c0 := -u ^ 2 + 1) (by dsimp only [Q] at hQ; linarith)
    ((mul_eq_zero.mp hdiv.symm).resolve_left (pow_ne_zero 3 hq2))
  rw [show (2 * u ^ 2 + 4 * u - 2) * L0 ^ 2 - (-u ^ 2 + 4 * u + 1) * L0 * L1 +
      (-u ^ 2 + 1) * L1 ^ 2 =
      16384 * u ^ 3 * (u - 1) ^ 3 * (u + 1) ^ 3 * (u ^ 2 + 2 * u - 1) ^ 3 *
        (5 * u ^ 4 + 8 * u ^ 3 + 6 * u ^ 2 - 8 * u + 5) by dsimp only [L1, L0]; ring] at hzero
  have hquart : 5 * u ^ 4 + 8 * u ^ 3 + 6 * u ^ 2 - 8 * u + 5 ≠ 0 := by
    rw [show 5 * u ^ 4 + 8 * u ^ 3 + 6 * u ^ 2 - 8 * u + 5 =
      (2 * (u ^ 2 - 1) + 2 * u) ^ 2 + (u ^ 2 - 1) ^ 2 + 12 * u ^ 2 by ring]
    exact ne_of_gt (by
      nlinarith [sq_nonneg (2 * (u ^ 2 - 1) + 2 * u), sq_nonneg (u ^ 2 - 1), mul_self_pos.mpr hu0])
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero 3 hu0)) (pow_ne_zero 3 (sub_ne_zero.mpr hu1)))
    (pow_ne_zero 3 (fun h => hum1 (by linarith)))) (pow_ne_zero 3 hq2)) hquart hzero

/-- For every valid triple `(a, b, c) = familyF2 u v` with `(u, v) ∈ C(ℚ)`, `r4 a b c 0 ≠ 0`. -/
theorem familyF2_r4_zero_ne_zero {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF2Defined u v) (hdist : TripleDistinctNonzero (familyF2 u v)) :
    let (a, b, c) := familyF2 u v
    r4 a b c 0 ≠ 0 := by
  obtain ⟨hu, -, -⟩ := (familyF2Defined_iff u v).mp hdef
  simp only [familyF2_def, tripleDistinctNonzero_iff] at hdist
  have hu0 : u ≠ 0 := fun h => hdist.1 (by simp [h])
  have hu1 : u ≠ 1 := fun h => hu (by simp [h])
  have hum1 : u ≠ -1 := fun h => hu (by simp [h])
  have huv : u - v ≠ 0 := fun h => hdist.2.1 (by simp [h])
  have huv1 : u * v + 1 ≠ 0 := fun h => hdist.2.1 (by simp [h])
  obtain ⟨hw1, hw2, hD, hF2w⟩ := familyF2_w_param hC hdef huv1
  set w := (u - v) / (u * v + 1)
  simp only [hF2w, r4_def]; intro h0
  set d0 := (u - 1) * (u + 1)
  have hnum : (2 * u * (w - 1) ^ 2 * (w + 1) + 2 * w * d0 * (w - 1) -
        2 * (w + 1) ^ 2 * (u ^ 2 * w - u ^ 2 + u * w + u - w + 1)) ^ 2 -
      4 * (4 * u * w + d0 * (w - 1) * (w + 1)) * d0 * (w - 1) ^ 3 * (w + 1) = 0 := by
    rw [show (2 * u * (w - 1) ^ 2 * (w + 1) + 2 * w * d0 * (w - 1) -
          2 * (w + 1) ^ 2 * (u ^ 2 * w - u ^ 2 + u * w + u - w + 1)) ^ 2 -
        4 * (4 * u * w + d0 * (w - 1) * (w + 1)) * d0 * (w - 1) ^ 3 * (w + 1) =
        ((2 * u / d0 + 2 * w / ((w - 1) * (w + 1)) -
            2 * (w + 1) * (u ^ 2 * w - u ^ 2 + u * w + u - w + 1) / (d0 * (w - 1) ^ 2) - 0) ^ 2 -
          4 * (2 * u / d0 * (2 * w / ((w - 1) * (w + 1))) + 1) *
            (2 * (w + 1) * (u ^ 2 * w - u ^ 2 + u * w + u - w + 1) / (d0 * (w - 1) ^ 2) * 0 + 1)) *
          (d0 ^ 2 * (w - 1) ^ 4 * (w + 1) ^ 2) by field_simp [hu, hw1, hw2]; ring, h0, zero_mul]
  have hfac : w * (u ^ 2 * w ^ 2 + u ^ 2 * w - 2 * u ^ 2 + 4 * u * w + 4 * u - w ^ 2 - w + 2) *
      (2 * u ^ 2 * w ^ 2 - u ^ 2 * w - u ^ 2 + 4 * u * w ^ 2 + 4 * u * w -
        2 * w ^ 2 + w + 1) = 0 := by
    have hid : (2 * u * (w - 1) ^ 2 * (w + 1) + 2 * w * d0 * (w - 1) -
          2 * (w + 1) ^ 2 * (u ^ 2 * w - u ^ 2 + u * w + u - w + 1)) ^ 2 -
        4 * (4 * u * w + d0 * (w - 1) * (w + 1)) * d0 * (w - 1) ^ 3 * (w + 1) =
        4 * w * (u ^ 2 * w ^ 2 + u ^ 2 * w - 2 * u ^ 2 + 4 * u * w + 4 * u - w ^ 2 - w + 2) *
          (2 * u ^ 2 * w ^ 2 - u ^ 2 * w - u ^ 2 + 4 * u * w ^ 2 + 4 * u * w -
            2 * w ^ 2 + w + 1) := by dsimp only [d0]; ring
    linarith
  rcases mul_eq_zero.mp hfac with h12 | hf3
  · rcases mul_eq_zero.mp h12 with hwz | hf2
    · exact div_ne_zero huv huv1 hwz
    · exact poly_f2w_factor2_ne_zero hD hu0 hu1 hum1 hf2
  · exact poly_f2w_factor3_ne_zero hD hu0 hu1 hum1 hf3

/-- For every valid triple `(a, b, c) = familyF3 u v` with `(u, v) ∈ C(ℚ)`, `r4 a b c 0 ≠ 0`. -/
theorem familyF3_r4_zero_ne_zero {u v : ℚ} (hC : curvePoly u v = 0)
    (hdef : familyF3Defined u v) (hdist : TripleDistinctNonzero (familyF3 u v)) :
    let (a, b, c) := familyF3 u v
    r4 a b c 0 ≠ 0 := by
  have hr2 := familyF2_r4_zero_ne_zero (by rw [curvePoly_swap]; exact hC)
    (familyF2Defined_of_familyF3 hdef) (familyF2_dist_of_familyF3 hdist)
  rw [remark1_F2_swap u v] at hr2
  have hr4neg : ∀ a b c : ℚ, r4 (-a) (-b) (-c) 0 = r4 a b c 0 := by
    intro a b c; simp only [r4_def]; ring
  simpa [hr4neg] using hr2

end Papers.arxiv_2403_17959

end
