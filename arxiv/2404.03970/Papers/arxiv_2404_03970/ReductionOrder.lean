module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. G. Walsh, "A question of Erd\"{o}s on
   $3$-powerful numbers and an elliptic curve analogue of the Ankeny-Artin-Chowla conjecture",
   arXiv:2404.03970, https://arxiv.org/abs/2404.03970. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03970.PowerfulNumbers
public import Papers.arxiv_2404_03970.WeierstrassDenominators

import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Exact $p$-adic Reduction Order on $E_{m,2}$

This module formalizes the $p$-adic reduction-order analysis in Section 2 of P. G. Walsh,
*A question of Erd\H{o}s on $3$-powerful numbers and an elliptic curve analogue of the
Ankeny-Artin-Chowla conjecture* (`arXiv:2404.03970`):

1. **Cast identification (`walshCurve2_nat_eq`)**: identifies `walshCurve2 (m : ℚ)` with
   `shortWeierstrassCurve ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ)`.
2. **Exact $p$-adic reduction order (`inKernelOfReduction_three_mul_squarefree_smul`,
   `inKernelOfReduction_three_mul_prime_smul`)**: for any odd squarefree integer $m > 1$
   (and in particular for any odd prime $m = p$), every rational point $P$ on
   $E_{m,2} : Y^2 = X^3 - 432 m^2$ satisfies $(3p) P \in E_1(\mathbb{Q}, p)$ for every prime
   $p \mid m$.
3. **Glued squarefree denominator divisibility (`squarefree_dvd_pointDenom_three_mul_smul`)**:
   when $m$ is odd and squarefree and $Q = (3m) P \ne 0$, its lowest-terms denominator
   `pointDenom Q` is divisible by $m$.

## Main declarations

- `Papers.arxiv_2404_03970.walshCurve2_nat_eq`: identification of `walshCurve2 (m : ℚ)` with
  `shortWeierstrassCurve ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ)`.
- `Papers.arxiv_2404_03970.inKernelOfReduction_three_mul_squarefree_smul`: for odd squarefree
  `m`, every prime `p ∣ m`, and every `P` on `Y ^ 2 = X ^ 3 - 432 * m ^ 2`, `(3 * (p : ℤ)) • P`
  lies in `E₁(ℚ, p)`.
- `Papers.arxiv_2404_03970.inKernelOfReduction_three_mul_prime_smul`: specialization to prime
  `m = p` showing `(3 * (p : ℤ)) • P` lies in `E₁(ℚ, p)`.
- `Papers.arxiv_2404_03970.squarefree_dvd_pointDenom_three_mul_smul`: glued divisibility
  `m ∣ pointDenom ((3 * (m : ℤ)) • P)` for odd squarefree `m`.

## Source correspondence

- `main.tex` (`arXiv:2404.03970`, Section 2 lines 190–192):
  - Order of $P$ in $E(\mathbb{Q}_p)/E_0(\mathbb{Q}_p)$ dividing $3p$:
    `inKernelOfReduction_three_mul_prime_smul`.
  - Squarefree $m$ gluing: `inKernelOfReduction_three_mul_squarefree_smul`,
    `squarefree_dvd_pointDenom_three_mul_smul`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_03970

open WeierstrassCurve.Affine.Point

/-! ### Identification of `walshCurve2 (m : ℚ)` and Valuation Helpers -/

section Helpers

/-- Definitional cast identification between `walshCurve2 (m : ℚ)` and
`shortWeierstrassCurve ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ)`. -/
theorem walshCurve2_nat_eq (m : ℕ) :
    walshCurve2 (m : ℚ) = shortWeierstrassCurve ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ) := by
  rw [walshCurve2_def]
  push_cast
  rfl

private lemma padicValRat_int_nonneg (p : ℕ) (n : ℤ) : 0 ≤ padicValRat p (n : ℚ) := by
  rw [padicValRat.of_int]
  exact Nat.cast_nonneg _

private lemma padicValRat_nat_nonneg (p n : ℕ) : 0 ≤ padicValRat p (n : ℚ) := by
  rw [padicValRat.of_nat]
  exact Nat.cast_nonneg _

private lemma padicValRat_prime_self {p : ℕ} (hp : p.Prime) :
    padicValRat p (p : ℚ) = 1 := by
  have inst : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.of_nat, Nat.multiplicity_self hp.one_lt, Nat.cast_one]

private lemma padicValRat_eq_zero_of_not_dvd {p : ℕ} (hp : p.Prime) {n : ℕ}
    (hndvd : ¬ (p ∣ n)) :
    padicValRat p (n : ℚ) = 0 := by
  have inst : Fact p.Prime := ⟨hp⟩
  rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]

private lemma padicValRat_le_add {p : ℕ} (hp : p.Prime) {a b : ℚ} (hab : a + b ≠ 0)
    {k : ℤ} (ha : k ≤ padicValRat p a) (hb : k ≤ padicValRat p b) :
    k ≤ padicValRat p (a + b) := by
  have inst : Fact p.Prime := ⟨hp⟩
  exact le_trans (le_min ha hb) (padicValRat.min_le_padicValRat_add hab)

private lemma padicValRat_le_sub {p : ℕ} (hp : p.Prime) {a b : ℚ} (hab : a - b ≠ 0)
    {k : ℤ} (ha : k ≤ padicValRat p a) (hb : k ≤ padicValRat p b) :
    k ≤ padicValRat p (a - b) := by
  rw [sub_eq_add_neg] at hab ⊢
  rw [← padicValRat.neg b] at hb
  exact padicValRat_le_add hp hab ha hb

private lemma padicValRat_add_eq_min {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0)
    (hlt : padicValRat p a < padicValRat p b) :
    padicValRat p (a + b) = min (padicValRat p a) (padicValRat p b) := by
  have inst : Fact p.Prime := ⟨hp⟩
  have h1 := padicValRat.add_eq_of_lt hab ha hb hlt
  rw [min_eq_left (le_of_lt hlt), h1]

private lemma padicValRat_sub_eq_min {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a - b ≠ 0)
    (hlt : padicValRat p a < padicValRat p b) :
    padicValRat p (a - b) = min (padicValRat p a) (padicValRat p b) := by
  have hb' : -b ≠ 0 := neg_ne_zero.mpr hb
  have hab' : a + (-b) ≠ 0 := by rwa [← sub_eq_add_neg]
  have hlt' : padicValRat p a < padicValRat p (-b) := by rwa [padicValRat.neg]
  rw [sub_eq_add_neg, padicValRat_add_eq_min hp ha hb' hab' hlt', padicValRat.neg]

private lemma padicValRat_walshB_of_squarefree {m p : ℕ} (hm_odd : Odd m) (hm_sq : Squarefree m)
    (hp : p.Prime) (hpm : p ∣ m) :
    p ≠ 2 ∧ ((p = 3 ∧ padicValRat p ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ) = 5) ∨
      (p ≠ 3 ∧ padicValRat p ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ) = 2)) := by
  have inst : Fact p.Prime := ⟨hp⟩
  have hp_odd : p ≠ 2 := by
    intro h2
    subst h2
    exact Nat.not_even_iff_odd.mpr hm_odd (even_iff_two_dvd.mpr hpm)
  have hm_ne : m ≠ 0 := hm_sq.ne_zero
  have hm_val : padicValRat p (m : ℚ) = 1 := by
    rw [padicValRat.of_nat]
    have hndvd2 : ¬ (p ^ 2 ∣ m) := by
      intro h2
      have hsq_dvd : p * p ∣ m := by simpa [sq] using h2
      exact hp.not_isUnit (hm_sq p hsq_dvd)
    have hle : multiplicity p m ≤ 1 := by
      by_contra hgt
      have h2 : 2 ≤ multiplicity p m := by omega
      exact hndvd2 (dvd_trans (pow_dvd_pow p h2) (pow_multiplicity_dvd p m))
    have hge : 1 ≤ multiplicity p m :=
      one_le_multiplicity_of_dvd hm_ne hpm
    have heq1 : multiplicity p m = 1 := by omega
    rw [heq1, Nat.cast_one]
  have hBq_eq : ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ) = -((2 : ℚ) ^ 4 * (3 : ℚ) ^ 3 * (m : ℚ) ^ 2) := by
    push_cast
    ring
  have hp2_val : padicValRat p (2 : ℚ) = 0 :=
    padicValRat_eq_zero_of_not_dvd hp (fun h => by
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
      have hge : 2 ≤ p := hp.two_le
      have hne2 : p ≠ 2 := hp_odd
      omega)
  rw [hBq_eq, padicValRat.neg,
    padicValRat.mul (mul_ne_zero (pow_ne_zero 4 (by norm_num)) (pow_ne_zero 3 (by norm_num)))
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm_ne)),
    padicValRat.mul (pow_ne_zero 4 (by norm_num)) (pow_ne_zero 3 (by norm_num)),
    padicValRat.pow, padicValRat.pow, padicValRat.pow, hp2_val, hm_val]
  by_cases hp3 : p = 3
  · subst hp3
    have hp3_val : padicValRat 3 (3 : ℚ) = 1 := padicValRat_prime_self hp
    rw [hp3_val]
    refine ⟨hp_odd, Or.inl ⟨rfl, by norm_num⟩⟩
  · have hp3_val : padicValRat p (3 : ℚ) = 0 :=
      padicValRat_eq_zero_of_not_dvd hp
        (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    rw [hp3_val]
    refine ⟨hp_odd, Or.inr ⟨hp3, by norm_num⟩⟩

private lemma coords_ne_zero_of_val_five {B : ℤ} (hB3 : padicValRat 3 (B : ℚ) = 5)
    {R : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hR : R ≠ 0) :
    R.xCoord ≠ 0 ∧ R.yCoord ≠ 0 := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have inst : Fact (Nat.Prime 3) := ⟨hp⟩
  have heq := yCoord_sq_eq_xCoord_cube_add hR
  refine ⟨?_, ?_⟩
  · intro hx0
    rw [hx0, zero_pow (by decide), zero_add] at heq
    have hv := congrArg (padicValRat 3) heq
    rw [padicValRat.pow, hB3] at hv
    push_cast at hv
    omega
  · intro hy0
    rw [hy0, zero_pow (by decide)] at heq
    have hv := congrArg (padicValRat 3) (eq_neg_of_add_eq_zero_left heq.symm)
    rw [padicValRat.neg, padicValRat.pow, hB3] at hv
    push_cast at hv
    omega

private lemma yCoord_ne_zero_of_val_two {B : ℤ} {p : ℕ} (hp : p.Prime)
    (hBp : padicValRat p (B : ℚ) = 2)
    {R : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hR : R ≠ 0) :
    R.yCoord ≠ 0 := by
  have inst : Fact p.Prime := ⟨hp⟩
  have heq := yCoord_sq_eq_xCoord_cube_add hR
  intro hy0
  rw [hy0, zero_pow (by decide)] at heq
  have hv := congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left heq.symm)
  rw [padicValRat.neg, padicValRat.pow, hBp] at hv
  push_cast at hv
  omega

private lemma xCoord_ne_zero_of_val_two {B : ℤ} {p : ℕ} (hp : p.Prime)
    (hBp : padicValRat p (B : ℚ) = 2)
    {R : (shortWeierstrassCurve (B : ℚ)).toAffine.Point} (hR : R ≠ 0)
    (hy0 : padicValRat p R.yCoord = 0) :
    R.xCoord ≠ 0 := by
  have inst : Fact p.Prime := ⟨hp⟩
  have heq := yCoord_sq_eq_xCoord_cube_add hR
  intro hx0
  rw [hx0, zero_pow (by decide), zero_add] at heq
  have hv := congrArg (padicValRat p) heq
  rw [padicValRat.pow, hy0, hBp] at hv
  norm_num at hv

private lemma yCoord_add_formula_of_ne {B : ℚ}
    {Q₁ Q₂ : (shortWeierstrassCurve B).toAffine.Point}
    (hQ₁ : Q₁ ≠ 0) (hQ₂ : Q₂ ≠ 0) (hx_ne : Q₁.xCoord ≠ Q₂.xCoord) :
    (Q₁ + Q₂).yCoord =
      -(((Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord)) *
        ((Q₁ + Q₂).xCoord - Q₁.xCoord) + Q₁.yCoord) := by
  have hdiff' : Q₂.xCoord - Q₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have hneg_x : Q₁.xCoord - Q₂.xCoord = -(Q₂.xCoord - Q₁.xCoord) := by ring
  have hneg_y : Q₁.yCoord - Q₂.yCoord = -(Q₂.yCoord - Q₁.yCoord) := by ring
  have ha1 : (shortWeierstrassCurve B).toAffine.a₁ = 0 := rfl
  have ha2 : (shortWeierstrassCurve B).toAffine.a₂ = 0 := rfl
  have ha3 : (shortWeierstrassCurve B).toAffine.a₃ = 0 := rfl
  have ha4 : (shortWeierstrassCurve B).toAffine.a₄ = 0 := rfl
  have hx₃ : (Q₁ + Q₂).xCoord =
      ((Q₂.yCoord - Q₁.yCoord) / (Q₂.xCoord - Q₁.xCoord)) ^ 2 - Q₁.xCoord - Q₂.xCoord := by
    conv_lhs => rw [← some_coords hQ₁, ← some_coords hQ₂]
    rw [add_of_X_ne hx_ne, xCoord_some, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_X_ne hx_ne, hneg_x, hneg_y, ha1, ha2]
    field_simp [hdiff']
    ring
  rw [hx₃]
  conv_lhs => rw [← some_coords hQ₁, ← some_coords hQ₂]
  rw [add_of_X_ne hx_ne, yCoord_some, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.slope_of_X_ne hx_ne, shortWeierstrassCurve_negY, hneg_x, hneg_y]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negAddY,
    ha1, ha2]
  field_simp [hdiff']
  ring

private lemma yCoord_ne_negY_of_add_self_ne_zero {B : ℚ}
    {Q : (shortWeierstrassCurve B).toAffine.Point}
    (hQ : Q ≠ 0) (h2Q : Q + Q ≠ 0) :
    Q.yCoord ≠ (shortWeierstrassCurve B).toAffine.negY Q.xCoord Q.yCoord ∧ Q.yCoord ≠ 0 := by
  have hy_ne : Q.yCoord ≠ (shortWeierstrassCurve B).toAffine.negY Q.xCoord Q.yCoord := by
    intro hy
    apply h2Q
    rw [← some_coords hQ]
    exact add_self_of_Y_eq hy
  have hy0 : Q.yCoord ≠ 0 := by
    rw [shortWeierstrassCurve_negY] at hy_ne
    intro h0; apply hy_ne; simp [h0]
  exact ⟨hy_ne, hy0⟩

private lemma xCoord_add_self_formula {B : ℚ}
    {Q : (shortWeierstrassCurve B).toAffine.Point}
    (hQ : Q ≠ 0) (h2Q : Q + Q ≠ 0) :
    (Q + Q).xCoord = ((3 * Q.xCoord ^ 2) / (2 * Q.yCoord)) ^ 2 - 2 * Q.xCoord := by
  obtain ⟨hy_ne, hy0⟩ := yCoord_ne_negY_of_add_self_ne_zero hQ h2Q
  have ha1 : (shortWeierstrassCurve B).toAffine.a₁ = 0 := rfl
  have ha2 : (shortWeierstrassCurve B).toAffine.a₂ = 0 := rfl
  have ha4 : (shortWeierstrassCurve B).toAffine.a₄ = 0 := rfl
  conv_lhs => rw [← some_coords hQ]
  rw [add_self_of_Y_ne hy_ne, xCoord_some, WeierstrassCurve.Affine.addX,
    WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne, shortWeierstrassCurve_negY,
    ha1, ha2, ha4]
  field_simp [hy0]
  ring

private lemma yCoord_add_self_formula {B : ℚ}
    {Q : (shortWeierstrassCurve B).toAffine.Point}
    (hQ : Q ≠ 0) (h2Q : Q + Q ≠ 0) :
    (Q + Q).yCoord =
      -(((3 * Q.xCoord ^ 2) / (2 * Q.yCoord)) * ((Q + Q).xCoord - Q.xCoord) + Q.yCoord) := by
  obtain ⟨hy_ne, hy0⟩ := yCoord_ne_negY_of_add_self_ne_zero hQ h2Q
  have ha1 : (shortWeierstrassCurve B).toAffine.a₁ = 0 := rfl
  have ha2 : (shortWeierstrassCurve B).toAffine.a₂ = 0 := rfl
  have ha3 : (shortWeierstrassCurve B).toAffine.a₃ = 0 := rfl
  have ha4 : (shortWeierstrassCurve B).toAffine.a₄ = 0 := rfl
  rw [xCoord_add_self_formula hQ h2Q]
  conv_lhs => rw [← some_coords hQ]
  rw [add_self_of_Y_ne hy_ne, yCoord_some, WeierstrassCurve.Affine.addY,
    WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne, shortWeierstrassCurve_negY]
  simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY,
    WeierstrassCurve.Affine.negAddY, ha1, ha2, ha3, ha4]
  field_simp [hy0]
  ring

private lemma xCoord_add_self_sub_self {B : ℚ}
    {Q : (shortWeierstrassCurve B).toAffine.Point}
    (hQ : Q ≠ 0) (h2Q : Q + Q ≠ 0) :
    (Q + Q).xCoord - Q.xCoord =
      (-3 * Q.xCoord * (Q.xCoord ^ 3 + 4 * B)) / (4 * Q.yCoord ^ 2) := by
  obtain ⟨_, hy0⟩ := yCoord_ne_negY_of_add_self_ne_zero hQ h2Q
  have heq : Q.yCoord ^ 2 = Q.xCoord ^ 3 + B := yCoord_sq_eq_xCoord_cube_add hQ
  rw [xCoord_add_self_formula hQ h2Q]
  field_simp [hy0]
  linear_combination -48 * Q.xCoord * heq

private lemma cuspidal_phi_add_identity {B : ℚ}
    {R₁ R₂ : (shortWeierstrassCurve B).toAffine.Point}
    (hR₁ : R₁ ≠ 0) (hR₂ : R₂ ≠ 0) (hx_ne : R₁.xCoord ≠ R₂.xCoord)
    (hy₁ : R₁.yCoord ≠ 0) (hy₂ : R₂.yCoord ≠ 0)
    (hy₃ : (R₁ + R₂).yCoord ≠ 0) :
    R₁.xCoord / R₁.yCoord + R₂.xCoord / R₂.yCoord - (R₁ + R₂).xCoord / (R₁ + R₂).yCoord =
      (3 * B * ((R₂.yCoord - R₁.yCoord) / (R₂.xCoord - R₁.xCoord)) ^ 2) /
        (R₁.yCoord * R₂.yCoord * (R₁ + R₂).yCoord) := by
  have hdx : R₂.xCoord - R₁.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne.symm
  have heq₁ : R₁.yCoord ^ 2 = R₁.xCoord ^ 3 + B := yCoord_sq_eq_xCoord_cube_add hR₁
  have heq₂ : R₂.yCoord ^ 2 = R₂.xCoord ^ 3 + B := yCoord_sq_eq_xCoord_cube_add hR₂
  have hx₃ : (R₁ + R₂).xCoord =
      ((R₂.yCoord - R₁.yCoord) / (R₂.xCoord - R₁.xCoord)) ^ 2 - R₁.xCoord - R₂.xCoord := by
    have ha1 : (shortWeierstrassCurve B).toAffine.a₁ = 0 := rfl
    have ha2 : (shortWeierstrassCurve B).toAffine.a₂ = 0 := rfl
    conv_lhs => rw [← some_coords hR₁, ← some_coords hR₂]
    rw [add_of_X_ne hx_ne, xCoord_some, WeierstrassCurve.Affine.addX,
      WeierstrassCurve.Affine.slope_of_X_ne hx_ne, ha1, ha2]
    have hdiff : R₁.xCoord - R₂.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne
    field_simp [hdiff, hdx]
    ring
  have hy₃_eq := yCoord_add_formula_of_ne hR₁ hR₂ hx_ne
  set lam := (R₂.yCoord - R₁.yCoord) / (R₂.xCoord - R₁.xCoord)
  have hlam : lam * (R₂.xCoord - R₁.xCoord) = R₂.yCoord - R₁.yCoord :=
    div_mul_cancel₀ _ hdx
  field_simp [hy₁, hy₂, hy₃]
  rw [hy₃_eq, hx₃]
  have hpoly : (R₂.xCoord - R₁.xCoord) ^ 3 *
      ((R₁.xCoord * R₂.yCoord + R₂.xCoord * R₁.yCoord) *
          (-(lam * (lam ^ 2 - R₁.xCoord - R₂.xCoord - R₁.xCoord) + R₁.yCoord)) -
        (lam ^ 2 - R₁.xCoord - R₂.xCoord) * R₁.yCoord * R₂.yCoord - 3 * B * lam ^ 2) = 0 := by
    have hlam2 : lam ^ 2 * (R₂.xCoord - R₁.xCoord) ^ 2 = (R₂.yCoord - R₁.yCoord) ^ 2 := by
      linear_combination (lam * (R₂.xCoord - R₁.xCoord) + (R₂.yCoord - R₁.yCoord)) * hlam
    have hlam3 : lam ^ 3 * (R₂.xCoord - R₁.xCoord) ^ 3 = (R₂.yCoord - R₁.yCoord) ^ 3 := by
      linear_combination (lam ^ 2 * (R₂.xCoord - R₁.xCoord) ^ 2 +
        lam * (R₂.xCoord - R₁.xCoord) * (R₂.yCoord - R₁.yCoord) +
        (R₂.yCoord - R₁.yCoord) ^ 2) * hlam
    have hy1_3 : R₁.yCoord ^ 3 = R₁.yCoord * (R₁.xCoord ^ 3 + B) := by
      linear_combination R₁.yCoord * heq₁
    have hy1_4 : R₁.yCoord ^ 4 = (R₁.xCoord ^ 3 + B) ^ 2 := by
      linear_combination (R₁.yCoord ^ 2 + R₁.xCoord ^ 3 + B) * heq₁
    have hy2_3 : R₂.yCoord ^ 3 = R₂.yCoord * (R₂.xCoord ^ 3 + B) := by
      linear_combination R₂.yCoord * heq₂
    have hy2_4 : R₂.yCoord ^ 4 = (R₂.xCoord ^ 3 + B) ^ 2 := by
      linear_combination (R₂.yCoord ^ 2 + R₂.xCoord ^ 3 + B) * heq₂
    have hpoly_dy :
        -(R₁.xCoord * R₂.yCoord + R₂.xCoord * R₁.yCoord) * (R₂.yCoord - R₁.yCoord) ^ 3 +
          (R₁.xCoord * R₂.yCoord + R₂.xCoord * R₁.yCoord) * (2 * R₁.xCoord + R₂.xCoord) *
            (R₂.xCoord - R₁.xCoord) ^ 2 * (R₂.yCoord - R₁.yCoord) -
          (R₁.xCoord * R₂.yCoord + R₂.xCoord * R₁.yCoord) *
            R₁.yCoord * (R₂.xCoord - R₁.xCoord) ^ 3 -
          R₁.yCoord * R₂.yCoord * (R₂.xCoord - R₁.xCoord) * (R₂.yCoord - R₁.yCoord) ^ 2 +
          (R₁.xCoord + R₂.xCoord) * R₁.yCoord * R₂.yCoord * (R₂.xCoord - R₁.xCoord) ^ 3 -
          3 * B * (R₂.xCoord - R₁.xCoord) * (R₂.yCoord - R₁.yCoord) ^ 2 = 0 := by
      ring_nf
      rw [hy1_4, hy1_3, heq₁, hy2_4, hy2_3, heq₂]
      ring
    calc (R₂.xCoord - R₁.xCoord) ^ 3 *
          ((R₁.xCoord * R₂.yCoord + R₂.xCoord * R₁.yCoord) *
              (-(lam * (lam ^ 2 - R₁.xCoord - R₂.xCoord - R₁.xCoord) + R₁.yCoord)) -
            (lam ^ 2 - R₁.xCoord - R₂.xCoord) * R₁.yCoord * R₂.yCoord - 3 * B * lam ^ 2)
      _ = -(R₁.xCoord * R₂.yCoord + R₂.xCoord * R₁.yCoord) *
            (lam ^ 3 * (R₂.xCoord - R₁.xCoord) ^ 3) +
          (R₁.xCoord * R₂.yCoord + R₂.xCoord * R₁.yCoord) * (2 * R₁.xCoord + R₂.xCoord) *
            (R₂.xCoord - R₁.xCoord) ^ 2 * (lam * (R₂.xCoord - R₁.xCoord)) -
          (R₁.xCoord * R₂.yCoord + R₂.xCoord * R₁.yCoord) *
            R₁.yCoord * (R₂.xCoord - R₁.xCoord) ^ 3 -
          R₁.yCoord * R₂.yCoord * (R₂.xCoord - R₁.xCoord) *
            (lam ^ 2 * (R₂.xCoord - R₁.xCoord) ^ 2) +
          (R₁.xCoord + R₂.xCoord) * R₁.yCoord * R₂.yCoord * (R₂.xCoord - R₁.xCoord) ^ 3 -
          3 * B * (R₂.xCoord - R₁.xCoord) * (lam ^ 2 * (R₂.xCoord - R₁.xCoord) ^ 2) := by ring
      _ = 0 := by rw [hlam3, hlam2, hlam]; exact hpoly_dy
  have h0 := (mul_eq_zero.mp hpoly).resolve_left (pow_ne_zero 3 hdx)
  linear_combination h0

end Helpers

/-! ### Exact $p$-adic Reduction Order on $E_{m,2}$ -/

section ReductionOrder

private lemma three_smul_inKernel_of_p_eq_three {B : ℤ}
    (hB3 : padicValRat 3 (B : ℚ) = 5)
    {P : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hP_not_ker : ¬ inKernelOfReduction B 3 P) :
    inKernelOfReduction B 3 ((3 : ℤ) • P) := by
  have hp : Nat.Prime 3 := Nat.prime_three
  have inst : Fact (Nat.Prime 3) := ⟨hp⟩
  have hP0 : P ≠ 0 := fun h0 => hP_not_ker (Or.inl h0)
  obtain ⟨hx0, hy0⟩ := coords_ne_zero_of_val_five hB3 hP0
  have hx_nonneg : 0 ≤ padicValRat 3 P.xCoord := by
    have h1 : ¬ padicValRat 3 P.xCoord < 0 := fun hlt => hP_not_ker (Or.inr hlt)
    linarith
  have heq : P.yCoord ^ 2 = P.xCoord ^ 3 + (B : ℚ) := yCoord_sq_eq_xCoord_cube_add hP0
  have hB_ne : (B : ℚ) ≠ 0 := by
    intro h0; rw [h0, padicValRat.zero] at hB3; norm_num at hB3
  have hx_val0 : padicValRat 3 P.xCoord = 0 := by
    by_contra hx_ne0
    have hx_pos : 1 ≤ padicValRat 3 P.xCoord := by
      have hne : padicValRat 3 P.xCoord ≠ 0 := hx_ne0
      omega
    have hx3_val : padicValRat 3 (P.xCoord ^ 3) = 3 * padicValRat 3 P.xCoord := by
      rw [padicValRat.pow]; ring
    by_cases hlt : 3 * padicValRat 3 P.xCoord < 5
    · have hx1_eq : padicValRat 3 P.xCoord = 1 := by omega
      have hy2_ne : P.yCoord ^ 2 ≠ 0 := pow_ne_zero 2 hy0
      have hy2_val : padicValRat 3 (P.yCoord ^ 2) = 3 := by
        rw [heq, padicValRat_add_eq_min hp (pow_ne_zero 3 hx0) hB_ne (by rwa [← heq])
          (by linarith), hx3_val, hB3, min_eq_left (by linarith), hx1_eq]
        ring
      rw [padicValRat.pow] at hy2_val
      push_cast at hy2_val
      omega
    · have hgt : 5 < 3 * padicValRat 3 P.xCoord := by omega
      have hy2_ne : P.yCoord ^ 2 ≠ 0 := pow_ne_zero 2 hy0
      have hy2_val : padicValRat 3 (P.yCoord ^ 2) = 5 := by
        rw [heq, add_comm, padicValRat_add_eq_min hp hB_ne (pow_ne_zero 3 hx0)
          (by rwa [← add_comm, ← heq]) (by linarith), hx3_val, hB3, min_eq_left (by linarith)]
      rw [padicValRat.pow] at hy2_val
      push_cast at hy2_val
      omega
  have hx3_val : padicValRat 3 (P.xCoord ^ 3) = 0 := by
    rw [padicValRat.pow, hx_val0]; ring
  have hy2_ne : P.yCoord ^ 2 ≠ 0 := pow_ne_zero 2 hy0
  have hy_val0 : padicValRat 3 P.yCoord = 0 := by
    have h1 : padicValRat 3 (P.yCoord ^ 2) = 0 := by
      rw [heq, padicValRat_add_eq_min hp (pow_ne_zero 3 hx0) hB_ne (by rwa [← heq])
        (by linarith), hx3_val, hB3, min_eq_left (by linarith)]
    rw [padicValRat.pow] at h1
    push_cast at h1
    linarith
  have h2P : P + P ≠ 0 := by
    intro h0
    rw [← some_coords hP0] at h0
    have hy_eq : P.yCoord = (shortWeierstrassCurve (B : ℚ)).toAffine.negY P.xCoord P.yCoord := by
      by_contra hy_ne
      rw [add_self_of_Y_ne hy_ne] at h0
      nomatch h0
    rw [shortWeierstrassCurve_negY] at hy_eq
    apply hy0
    linarith
  have hp2 : padicValRat 3 (2 : ℚ) = 0 :=
    padicValRat_eq_zero_of_not_dvd hp (by decide)
  have hp3 : padicValRat 3 (3 : ℚ) = 1 := padicValRat_prime_self hp
  have h4B_val : padicValRat 3 (4 * (B : ℚ)) = 5 := by
    rw [padicValRat.mul (by norm_num) hB_ne, hB3]
    have h4 : (4 : ℚ) = 2 ^ 2 := by norm_num
    rw [h4, padicValRat.pow, hp2]; ring
  have hcub4B_ne : P.xCoord ^ 3 + 4 * (B : ℚ) ≠ 0 := by
    intro h0
    have h1 := congrArg (padicValRat 3) (eq_neg_of_add_eq_zero_left h0)
    rw [padicValRat.neg, hx3_val, h4B_val] at h1; norm_num at h1
  have hcub4B_val : padicValRat 3 (P.xCoord ^ 3 + 4 * (B : ℚ)) = 0 := by
    rw [padicValRat_add_eq_min hp (pow_ne_zero 3 hx0) (mul_ne_zero (by norm_num) hB_ne)
      hcub4B_ne (by linarith), hx3_val, h4B_val, min_eq_left (by linarith)]
  have hdx_eq := xCoord_add_self_sub_self hP0 h2P
  have hdx_ne : (P + P).xCoord - P.xCoord ≠ 0 := by
    rw [hdx_eq]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hx0) hcub4B_ne)
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0))
  have hdx_val : padicValRat 3 ((P + P).xCoord - P.xCoord) = 1 := by
    rw [hdx_eq,
      padicValRat.div (mul_ne_zero (mul_ne_zero (by norm_num) hx0) hcub4B_ne)
        (mul_ne_zero (by norm_num) (pow_ne_zero 2 hy0)),
      padicValRat.mul (mul_ne_zero (by norm_num) hx0) hcub4B_ne,
      padicValRat.mul (by norm_num) hx0,
      padicValRat.mul (by norm_num) (pow_ne_zero 2 hy0),
      padicValRat.neg, hp3, hx_val0, hcub4B_val, padicValRat.pow, hy_val0]
    have h4 : (4 : ℚ) = 2 ^ 2 := by norm_num
    rw [h4, padicValRat.pow, hp2]; ring
  have h2x_val : padicValRat 3 (P + P).xCoord = 0 := by
    have hsplit : (P + P).xCoord = P.xCoord + ((P + P).xCoord - P.xCoord) := by ring
    by_cases h2x0 : (P + P).xCoord = 0
    · have h1 : (P + P).xCoord - P.xCoord = -P.xCoord := by rw [h2x0, zero_sub]
      have hval := congrArg (padicValRat 3) h1
      rw [hdx_val, padicValRat.neg, hx_val0] at hval
      norm_num at hval
    · rw [hsplit, padicValRat_add_eq_min hp hx0 hdx_ne (by rwa [← hsplit]) (by linarith),
        hx_val0, hdx_val, min_eq_left (by norm_num)]
  have hdy_eq : (P + P).yCoord - P.yCoord =
      -((3 * P.xCoord ^ 2) / (2 * P.yCoord) * ((P + P).xCoord - P.xCoord)) - 2 * P.yCoord := by
    linarith [yCoord_add_self_formula hP0 h2P]
  have hterm1_ne : -((3 * P.xCoord ^ 2) / (2 * P.yCoord) * ((P + P).xCoord - P.xCoord)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))
      (mul_ne_zero (by norm_num) hy0)) hdx_ne)
  have hterm2_ne : 2 * P.yCoord ≠ 0 := mul_ne_zero (by norm_num) hy0
  have hterm1_val : padicValRat 3
      (-((3 * P.xCoord ^ 2) / (2 * P.yCoord) * ((P + P).xCoord - P.xCoord))) = 2 := by
    rw [padicValRat.neg,
      padicValRat.mul (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))
        (mul_ne_zero (by norm_num) hy0)) hdx_ne,
      padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))
        (mul_ne_zero (by norm_num) hy0),
      padicValRat.mul (by norm_num) (pow_ne_zero 2 hx0),
      padicValRat.mul (by norm_num) hy0,
      padicValRat.pow, hp3, hx_val0, hp2, hy_val0, hdx_val]
    ring
  have hterm2_val : padicValRat 3 (2 * P.yCoord) = 0 := by
    rw [padicValRat.mul (by norm_num) hy0, hp2, hy_val0]; ring
  have hdy_ne : (P + P).yCoord - P.yCoord ≠ 0 := by
    rw [hdy_eq]
    intro h0
    have h1 := congrArg (padicValRat 3) (sub_eq_zero.mp h0)
    rw [hterm1_val, hterm2_val] at h1; norm_num at h1
  have hdy_val : padicValRat 3 ((P + P).yCoord - P.yCoord) = 0 := by
    have hdy_eq' : (P + P).yCoord - P.yCoord =
        -(2 * P.yCoord) +
          -((3 * P.xCoord ^ 2) / (2 * P.yCoord) * ((P + P).xCoord - P.xCoord)) := by
      linarith [hdy_eq]
    rw [hdy_eq', padicValRat_add_eq_min hp (neg_ne_zero.mpr hterm2_ne) hterm1_ne
        (by rwa [← hdy_eq']) (by rw [padicValRat.neg]; linarith),
      padicValRat.neg, hterm2_val, hterm1_val, min_eq_left (by norm_num)]
  have hx_ne12 : P.xCoord ≠ (P + P).xCoord := Ne.symm (sub_ne_zero.mp hdx_ne)
  have h3P_eq : (3 : ℤ) • P = P + (P + P) := by
    change (3 : ℕ) • P = _
    rw [succ_nsmul, two_nsmul]
    abel
  by_cases h3P0 : (3 : ℤ) • P = 0
  · exact Or.inl h3P0
  · right
    rw [h3P_eq]
    have hx3_formula : (P + (P + P)).xCoord =
        (((P + P).yCoord - P.yCoord) / ((P + P).xCoord - P.xCoord)) ^ 2 -
          (P.xCoord + (P + P).xCoord) := by
      have hlhs : P + (P + P) =
          some P.xCoord P.yCoord (nonsingular_coords hP0) +
            some (P + P).xCoord (P + P).yCoord (nonsingular_coords h2P) := by
        rw [some_coords hP0, some_coords h2P]
      have ha1 : (shortWeierstrassCurve (B : ℚ)).toAffine.a₁ = 0 := rfl
      have ha2 : (shortWeierstrassCurve (B : ℚ)).toAffine.a₂ = 0 := rfl
      have hdiff' : (P + P).xCoord - P.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne12.symm
      have hneg_x : P.xCoord - (P + P).xCoord = -((P + P).xCoord - P.xCoord) := by ring
      have hneg_y : P.yCoord - (P + P).yCoord = -((P + P).yCoord - P.yCoord) := by ring
      rw [hlhs, add_of_X_ne hx_ne12, xCoord_some, WeierstrassCurve.Affine.addX,
        WeierstrassCurve.Affine.slope_of_X_ne hx_ne12, hneg_x, hneg_y, ha1, ha2]
      field_simp [hdiff']
      ring
    have hlam2_val : padicValRat 3
        ((((P + P).yCoord - P.yCoord) / ((P + P).xCoord - P.xCoord)) ^ 2) = -2 := by
      rw [padicValRat.pow, padicValRat.div hdy_ne hdx_ne, hdy_val, hdx_val]; ring
    rw [hx3_formula]
    by_cases hs0 : P.xCoord + (P + P).xCoord = 0
    · rw [hs0, sub_zero, hlam2_val]; norm_num
    · have hsv : 0 ≤ padicValRat 3 (P.xCoord + (P + P).xCoord) :=
        padicValRat_le_add hp hs0 (by linarith) (by linarith)
      have hsub_ne : (((P + P).yCoord - P.yCoord) / ((P + P).xCoord - P.xCoord)) ^ 2 -
          (P.xCoord + (P + P).xCoord) ≠ 0 := by
        intro h0
        have h1 := congrArg (padicValRat 3) (sub_eq_zero.mp h0)
        rw [hlam2_val] at h1; linarith
      rw [padicValRat_sub_eq_min hp
        (pow_ne_zero 2 (div_ne_zero hdy_ne hdx_ne)) hs0 hsub_ne (by linarith),
        hlam2_val, min_eq_left (by linarith)]
      norm_num

private lemma cuspidal_p_smul_inKernel {B : ℤ} {p : ℕ} (hp : p.Prime)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hBp : padicValRat p (B : ℚ) = 2)
    {Q : (shortWeierstrassCurve (B : ℚ)).toAffine.Point}
    (hxQ0 : Q.xCoord ≠ 0) (hxQ : padicValRat p Q.xCoord = 0) :
    inKernelOfReduction B p ((p : ℤ) • Q) := by
  by_cases hQ0 : Q = 0
  · subst hQ0; exact Or.inl (zsmul_zero _)
  have inst : Fact p.Prime := ⟨hp⟩
  have hp2_val : padicValRat p (2 : ℚ) = 0 :=
    padicValRat_eq_zero_of_not_dvd hp (fun h => by
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) h
      have hge : 2 ≤ p := hp.two_le
      have hne2 : p ≠ 2 := hp2
      omega)
  have hp3_val : padicValRat p (3 : ℚ) = 0 :=
    padicValRat_eq_zero_of_not_dvd hp
      (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
  have hB_ne : (B : ℚ) ≠ 0 := by
    intro h0; rw [h0, padicValRat.zero] at hBp; norm_num at hBp
  have hy_of_vx0 : ∀ {R : (shortWeierstrassCurve (B : ℚ)).toAffine.Point},
      R ≠ 0 → R.xCoord ≠ 0 → padicValRat p R.xCoord = 0 → padicValRat p R.yCoord = 0 := by
    intro R hR0 hxR_ne hxR
    have heqR := yCoord_sq_eq_xCoord_cube_add hR0
    have hx3_val : padicValRat p (R.xCoord ^ 3) = 0 := by
      rw [padicValRat.pow, hxR]; ring
    have hy2_ne : R.yCoord ^ 2 ≠ 0 := pow_ne_zero 2 (yCoord_ne_zero_of_val_two hp hBp hR0)
    have h1 : padicValRat p (R.yCoord ^ 2) = 0 := by
      rw [heqR, padicValRat_add_eq_min hp (pow_ne_zero 3 hxR_ne) hB_ne (by rwa [← heqR])
        (by linarith), hx3_val, hBp, min_eq_left (by linarith)]
    rw [padicValRat.pow] at h1
    push_cast at h1
    linarith
  have hy_of_vx_pos : ∀ {R : (shortWeierstrassCurve (B : ℚ)).toAffine.Point},
      R ≠ 0 → (R.xCoord = 0 ∨ 1 ≤ padicValRat p R.xCoord) → padicValRat p R.yCoord = 1 := by
    intro R hR0 hxR
    have heqR := yCoord_sq_eq_xCoord_cube_add hR0
    have hy2_ne : R.yCoord ^ 2 ≠ 0 := pow_ne_zero 2 (yCoord_ne_zero_of_val_two hp hBp hR0)
    have hy2_val : padicValRat p (R.yCoord ^ 2) = 2 := by
      rcases hxR with hx0 | hx1
      · rw [heqR, hx0]; simp [hBp]
      · have hxR_ne : R.xCoord ≠ 0 := by
          intro h0; rw [h0, padicValRat.zero] at hx1; norm_num at hx1
        have hx3_val : padicValRat p (R.xCoord ^ 3) = 3 * padicValRat p R.xCoord := by
          rw [padicValRat.pow]; ring
        rw [heqR, add_comm, padicValRat_add_eq_min hp hB_ne (pow_ne_zero 3 hxR_ne)
          (by rwa [← add_comm, ← heqR]) (by linarith), hx3_val, hBp, min_eq_left (by linarith)]
    rw [padicValRat.pow] at hy2_val
    push_cast at hy2_val
    linarith
  -- Step lemma: if R₁, R₂ ≠ 0 have x ≠ 0 and v_p(x) = 0 and R₃ = R₁ + R₂ ∉ E₁(ℚ, p),
  -- then (R₃).xCoord ≠ 0, v_p(x(R₃)) = 0, and 1 ≤ v_p(x₁/y₁ + x₂/y₂ - x₃/y₃).
  have hstep : ∀ {R₁ R₂ : (shortWeierstrassCurve (B : ℚ)).toAffine.Point},
      R₁ ≠ 0 → R₂ ≠ 0 →
      R₁.xCoord ≠ 0 → padicValRat p R₁.xCoord = 0 →
      R₂.xCoord ≠ 0 → padicValRat p R₂.xCoord = 0 →
      ¬ inKernelOfReduction B p (R₁ + R₂) →
      (R₁ + R₂).xCoord ≠ 0 ∧ padicValRat p (R₁ + R₂).xCoord = 0 ∧
        1 ≤ padicValRat p (R₁.xCoord / R₁.yCoord + R₂.xCoord / R₂.yCoord -
          (R₁ + R₂).xCoord / (R₁ + R₂).yCoord) := by
    intro R₁ R₂ hR₁0 hR₂0 hx₁_ne hx₁ hx₂_ne hx₂ hR₃_not_ker
    have hR₃0 : R₁ + R₂ ≠ 0 := fun h0 => hR₃_not_ker (Or.inl h0)
    have hy₁ : padicValRat p R₁.yCoord = 0 := hy_of_vx0 hR₁0 hx₁_ne hx₁
    have hy₂ : padicValRat p R₂.yCoord = 0 := hy_of_vx0 hR₂0 hx₂_ne hx₂
    have hy₁0 : R₁.yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp hR₁0
    have hy₂0 : R₂.yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp hR₂0
    have hy₃0 : (R₁ + R₂).yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp hR₃0
    have hx₃_nonneg : 0 ≤ padicValRat p (R₁ + R₂).xCoord := by
      have h1 : ¬ padicValRat p (R₁ + R₂).xCoord < 0 := fun hlt => hR₃_not_ker (Or.inr hlt)
      linarith
    have h_doub_or_ne : ∃ lam : ℚ,
        lam ≠ 0 ∧
        (R₁ + R₂).xCoord = lam ^ 2 - R₁.xCoord - R₂.xCoord ∧
        (R₁ + R₂).yCoord = -(lam * ((R₁ + R₂).xCoord - R₁.xCoord) + R₁.yCoord) ∧
        (R₁ + R₂).yCoord = -(lam * ((R₁ + R₂).xCoord - R₂.xCoord) + R₂.yCoord) ∧
        R₁.xCoord / R₁.yCoord + R₂.xCoord / R₂.yCoord -
          (R₁ + R₂).xCoord / (R₁ + R₂).yCoord =
          (3 * (B : ℚ) * lam ^ 2) / (R₁.yCoord * R₂.yCoord * (R₁ + R₂).yCoord) := by
      by_cases hx_eq : R₁.xCoord = R₂.xCoord
      · rcases eq_or_eq_neg_of_xCoord_eq hR₁0 hR₂0 hx_eq with rfl | hneg
        · refine ⟨(3 * R₁.xCoord ^ 2) / (2 * R₁.yCoord), ?_, ?_, ?_, ?_, ?_⟩
          · exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx₁_ne))
              (mul_ne_zero (by norm_num) hy₁0)
          · rw [xCoord_add_self_formula hR₁0 hR₃0]; ring
          · exact yCoord_add_self_formula hR₁0 hR₃0
          · exact yCoord_add_self_formula hR₁0 hR₃0
          · have hx₃_eq := xCoord_add_self_formula hR₁0 hR₃0
            have hy₃_eq := yCoord_add_self_formula hR₁0 hR₃0
            have heq₁ := yCoord_sq_eq_xCoord_cube_add hR₁0
            field_simp [hy₁0, hy₃0]
            rw [hy₃_eq, hx₃_eq]
            field_simp [hy₁0]
            linear_combination 54 * R₁.xCoord ^ 3 * heq₁
        · exfalso; apply hR₃0; rw [hneg]; exact neg_add_cancel R₂
      · have hlam_ne0 : (R₂.yCoord - R₁.yCoord) / (R₂.xCoord - R₁.xCoord) ≠ 0 := by
          apply div_ne_zero _ (sub_ne_zero.mpr (Ne.symm hx_eq))
          intro hy_eq0
          have hy_eq : R₂.yCoord = R₁.yCoord := sub_eq_zero.mp hy_eq0
          have heq₁ := yCoord_sq_eq_xCoord_cube_add hR₁0
          have heq₂ := yCoord_sq_eq_xCoord_cube_add hR₂0
          rw [hy_eq] at heq₂
          have hcube : R₁.xCoord ^ 3 = R₂.xCoord ^ 3 := by linear_combination heq₂ - heq₁
          exact hx_eq ((Odd.strictMono_pow (by decide : Odd 3)).injective hcube)
        refine ⟨(R₂.yCoord - R₁.yCoord) / (R₂.xCoord - R₁.xCoord), hlam_ne0, ?_, ?_, ?_, ?_⟩
        · have ha1 : (shortWeierstrassCurve (B : ℚ)).toAffine.a₁ = 0 := rfl
          have ha2 : (shortWeierstrassCurve (B : ℚ)).toAffine.a₂ = 0 := rfl
          conv_lhs => rw [← some_coords hR₁0, ← some_coords hR₂0]
          rw [add_of_X_ne hx_eq, xCoord_some, WeierstrassCurve.Affine.addX,
            WeierstrassCurve.Affine.slope_of_X_ne hx_eq, ha1, ha2]
          have hdiff : R₁.xCoord - R₂.xCoord ≠ 0 := sub_ne_zero.mpr hx_eq
          have hdiff' : R₂.xCoord - R₁.xCoord ≠ 0 := sub_ne_zero.mpr (Ne.symm hx_eq)
          field_simp [hdiff, hdiff']
          ring
        · exact yCoord_add_formula_of_ne hR₁0 hR₂0 hx_eq
        · rw [add_comm]
          have hlam_sym : (R₁.yCoord - R₂.yCoord) / (R₁.xCoord - R₂.xCoord) =
              (R₂.yCoord - R₁.yCoord) / (R₂.xCoord - R₁.xCoord) := by
            have hd1 : R₁.xCoord - R₂.xCoord ≠ 0 := sub_ne_zero.mpr hx_eq
            have hd2 : R₂.xCoord - R₁.xCoord ≠ 0 := sub_ne_zero.mpr (Ne.symm hx_eq)
            field_simp [hd1, hd2]
            ring
          have h := yCoord_add_formula_of_ne hR₂0 hR₁0 (Ne.symm hx_eq)
          rwa [hlam_sym] at h
        · exact cuspidal_phi_add_identity hR₁0 hR₂0 hx_eq hy₁0 hy₂0 hy₃0
    obtain ⟨lam, hlam_ne, hx₃_lam, hy₃_lam, hy₃_lam2, hphi_id⟩ := h_doub_or_ne
    have hlam_ge : 0 ≤ padicValRat p lam := by
      have hx12_ge : R₁.xCoord + R₂.xCoord = 0 ∨
          0 ≤ padicValRat p (R₁.xCoord + R₂.xCoord) := by
        by_cases h12 : R₁.xCoord + R₂.xCoord = 0
        · exact Or.inl h12
        · right; exact padicValRat_le_add hp h12 (by linarith) (by linarith)
      have hlam2_eq : lam ^ 2 = (R₁ + R₂).xCoord + (R₁.xCoord + R₂.xCoord) := by
        linarith [hx₃_lam]
      have hlam2_ge : 0 ≤ padicValRat p (lam ^ 2) := by
        rw [hlam2_eq]
        rcases hx12_ge with h12 | h12v
        · rw [h12, add_zero]; exact hx₃_nonneg
        · exact padicValRat_le_add hp (by rw [← hlam2_eq]; exact pow_ne_zero 2 hlam_ne)
            hx₃_nonneg h12v
      rw [padicValRat.pow] at hlam2_ge
      push_cast at hlam2_ge
      linarith
    have hnot_pos : ¬ ((R₁ + R₂).xCoord = 0 ∨ 1 ≤ padicValRat p (R₁ + R₂).xCoord) := by
      intro hx3_pos
      have hy₃_val1 : padicValRat p (R₁ + R₂).yCoord = 1 := hy_of_vx_pos hR₃0 hx3_pos
      have hdiff1 : R₁.yCoord - lam * R₁.xCoord = -(lam * (R₁ + R₂).xCoord + (R₁ + R₂).yCoord) := by
        linarith [hy₃_lam]
      have hdiff1_ge : R₁.yCoord - lam * R₁.xCoord = 0 ∨
          1 ≤ padicValRat p (R₁.yCoord - lam * R₁.xCoord) := by
        by_cases hd0 : R₁.yCoord - lam * R₁.xCoord = 0
        · exact Or.inl hd0
        · right
          rw [hdiff1, padicValRat.neg]
          have hlx3_ge : lam * (R₁ + R₂).xCoord = 0 ∨
              1 ≤ padicValRat p (lam * (R₁ + R₂).xCoord) := by
            rcases hx3_pos with hx0 | hx1
            · exact Or.inl (by simp [hx0])
            · right
              have hx3_ne : (R₁ + R₂).xCoord ≠ 0 := by
                intro h0; rw [h0, padicValRat.zero] at hx1; norm_num at hx1
              rw [padicValRat.mul hlam_ne hx3_ne]; linarith
          rcases hlx3_ge with hlx0 | hlxv
          · rw [hlx0, zero_add, hy₃_val1]
          · exact padicValRat_le_add hp (by rwa [← neg_ne_zero, ← hdiff1]) hlxv (by linarith)
      have hlam_val0 : padicValRat p lam = 0 := by
        by_contra hne0
        have hgt : 1 ≤ padicValRat p lam := by omega
        have hlx1_ge : 1 ≤ padicValRat p (lam * R₁.xCoord) := by
          rw [padicValRat.mul hlam_ne hx₁_ne, hx₁]; linarith
        rcases hdiff1_ge with hd0 | hdv
        · have heq := congrArg (padicValRat p) (sub_eq_zero.mp hd0)
          rw [hy₁] at heq; linarith
        · have heq_y : R₁.yCoord = (R₁.yCoord - lam * R₁.xCoord) + lam * R₁.xCoord := by ring
          have hsub_ge := padicValRat_le_add hp (by rwa [← heq_y]) hdv hlx1_ge
          rw [← heq_y, hy₁] at hsub_ge; norm_num at hsub_ge
      have hxlam1 : R₁.xCoord - lam ^ 2 = 0 ∨ 1 ≤ padicValRat p (R₁.xCoord - lam ^ 2) := by
        by_cases hd0 : R₁.xCoord - lam ^ 2 = 0
        · exact Or.inl hd0
        · right
          have hrel : R₁.xCoord ^ 2 * (R₁.xCoord - lam ^ 2) =
              (R₁.yCoord - lam * R₁.xCoord) * (R₁.yCoord + lam * R₁.xCoord) - (B : ℚ) := by
            linear_combination -yCoord_sq_eq_xCoord_cube_add hR₁0
          have hprod_ge : (R₁.yCoord - lam * R₁.xCoord) * (R₁.yCoord + lam * R₁.xCoord) = 0 ∨
              1 ≤ padicValRat p
                ((R₁.yCoord - lam * R₁.xCoord) * (R₁.yCoord + lam * R₁.xCoord)) := by
            by_cases hp0 : (R₁.yCoord - lam * R₁.xCoord) * (R₁.yCoord + lam * R₁.xCoord) = 0
            · exact Or.inl hp0
            · right
              have ha_ne : R₁.yCoord - lam * R₁.xCoord ≠ 0 := left_ne_zero_of_mul hp0
              have hb_ne : R₁.yCoord + lam * R₁.xCoord ≠ 0 := right_ne_zero_of_mul hp0
              have hav : 1 ≤ padicValRat p (R₁.yCoord - lam * R₁.xCoord) :=
                hdiff1_ge.resolve_left ha_ne
              have hbv : 0 ≤ padicValRat p (R₁.yCoord + lam * R₁.xCoord) := by
                have hlx_val : padicValRat p (lam * R₁.xCoord) = 0 := by
                  rw [padicValRat.mul hlam_ne hx₁_ne, hlam_val0, hx₁]; ring
                exact padicValRat_le_add hp hb_ne (by linarith) (by linarith)
              rw [padicValRat.mul ha_ne hb_ne]; linarith
          have hrhs_ge : 1 ≤ padicValRat p
              ((R₁.yCoord - lam * R₁.xCoord) * (R₁.yCoord + lam * R₁.xCoord) - (B : ℚ)) := by
            rcases hprod_ge with hp0 | hpv
            · rw [hp0, zero_sub, padicValRat.neg, hBp]; norm_num
            · exact padicValRat_le_sub hp
                (by rw [← hrel]; exact mul_ne_zero (pow_ne_zero 2 hx₁_ne) hd0) hpv (by linarith)
          rw [← hrel, padicValRat.mul (pow_ne_zero 2 hx₁_ne) hd0, padicValRat.pow, hx₁] at hrhs_ge
          push_cast at hrhs_ge
          linarith
      have hdiff2 : R₂.yCoord - lam * R₂.xCoord = -(lam * (R₁ + R₂).xCoord + (R₁ + R₂).yCoord) := by
        linarith [hy₃_lam2]
      have hdiff2_ge : R₂.yCoord - lam * R₂.xCoord = 0 ∨
          1 ≤ padicValRat p (R₂.yCoord - lam * R₂.xCoord) := by
        rw [hdiff2, ← hdiff1]
        exact hdiff1_ge
      have hxlam2 : R₂.xCoord - lam ^ 2 = 0 ∨ 1 ≤ padicValRat p (R₂.xCoord - lam ^ 2) := by
        by_cases hd0 : R₂.xCoord - lam ^ 2 = 0
        · exact Or.inl hd0
        · right
          have hrel : R₂.xCoord ^ 2 * (R₂.xCoord - lam ^ 2) =
              (R₂.yCoord - lam * R₂.xCoord) * (R₂.yCoord + lam * R₂.xCoord) - (B : ℚ) := by
            linear_combination -yCoord_sq_eq_xCoord_cube_add hR₂0
          have hprod_ge : (R₂.yCoord - lam * R₂.xCoord) * (R₂.yCoord + lam * R₂.xCoord) = 0 ∨
              1 ≤ padicValRat p
                ((R₂.yCoord - lam * R₂.xCoord) * (R₂.yCoord + lam * R₂.xCoord)) := by
            by_cases hp0 : (R₂.yCoord - lam * R₂.xCoord) * (R₂.yCoord + lam * R₂.xCoord) = 0
            · exact Or.inl hp0
            · right
              have ha_ne : R₂.yCoord - lam * R₂.xCoord ≠ 0 := left_ne_zero_of_mul hp0
              have hb_ne : R₂.yCoord + lam * R₂.xCoord ≠ 0 := right_ne_zero_of_mul hp0
              have hav : 1 ≤ padicValRat p (R₂.yCoord - lam * R₂.xCoord) :=
                hdiff2_ge.resolve_left ha_ne
              have hbv : 0 ≤ padicValRat p (R₂.yCoord + lam * R₂.xCoord) := by
                have hlx_val : padicValRat p (lam * R₂.xCoord) = 0 := by
                  rw [padicValRat.mul hlam_ne hx₂_ne, hlam_val0, hx₂]; ring
                exact padicValRat_le_add hp hb_ne (by linarith) (by linarith)
              rw [padicValRat.mul ha_ne hb_ne]; linarith
          have hrhs_ge : 1 ≤ padicValRat p
              ((R₂.yCoord - lam * R₂.xCoord) * (R₂.yCoord + lam * R₂.xCoord) - (B : ℚ)) := by
            rcases hprod_ge with hp0 | hpv
            · rw [hp0, zero_sub, padicValRat.neg, hBp]; norm_num
            · exact padicValRat_le_sub hp
                (by rw [← hrel]; exact mul_ne_zero (pow_ne_zero 2 hx₂_ne) hd0) hpv (by linarith)
          rw [← hrel, padicValRat.mul (pow_ne_zero 2 hx₂_ne) hd0, padicValRat.pow, hx₂] at hrhs_ge
          push_cast at hrhs_ge
          linarith
      have hx₃_decomp : (R₁ + R₂).xCoord =
          -(lam ^ 2) - ((R₁.xCoord - lam ^ 2) + (R₂.xCoord - lam ^ 2)) := by
        linarith [hx₃_lam]
      have herr_ge : (R₁.xCoord - lam ^ 2) + (R₂.xCoord - lam ^ 2) = 0 ∨
          1 ≤ padicValRat p ((R₁.xCoord - lam ^ 2) + (R₂.xCoord - lam ^ 2)) := by
        by_cases he0 : (R₁.xCoord - lam ^ 2) + (R₂.xCoord - lam ^ 2) = 0
        · exact Or.inl he0
        · right
          rcases hxlam1 with h1 | h1v
          · rw [h1, zero_add] at he0 ⊢
            exact hxlam2.resolve_left he0
          · rcases hxlam2 with h2 | h2v
            · rw [h2, add_zero]; exact h1v
            · exact padicValRat_le_add hp he0 h1v h2v
      have hlam2_val : padicValRat p (-(lam ^ 2)) = 0 := by
        rw [padicValRat.neg, padicValRat.pow, hlam_val0]; ring
      have hx₃_eq0 : padicValRat p (R₁ + R₂).xCoord = 0 := by
        rw [hx₃_decomp]
        rcases herr_ge with he0 | hev
        · rw [he0, sub_zero, hlam2_val]
        · have he_ne : (R₁.xCoord - lam ^ 2) + (R₂.xCoord - lam ^ 2) ≠ 0 := by
            intro h0; rw [h0, padicValRat.zero] at hev; norm_num at hev
          have hsub_ne : -(lam ^ 2) - ((R₁.xCoord - lam ^ 2) + (R₂.xCoord - lam ^ 2)) ≠ 0 := by
            intro h0
            have h1 := congrArg (padicValRat p) (sub_eq_zero.mp h0)
            rw [hlam2_val] at h1; linarith
          rw [padicValRat_sub_eq_min hp (neg_ne_zero.mpr (pow_ne_zero 2 hlam_ne))
            he_ne hsub_ne (by linarith), hlam2_val, min_eq_left (by linarith)]
      rcases hx3_pos with hx0 | hx1
      · rw [hx0] at hx₃_decomp
        have heq_neg : -(lam ^ 2) = (R₁.xCoord - lam ^ 2) + (R₂.xCoord - lam ^ 2) := by
          linarith [hx₃_decomp]
        have he_ne : (R₁.xCoord - lam ^ 2) + (R₂.xCoord - lam ^ 2) ≠ 0 := by
          rw [← heq_neg]
          exact neg_ne_zero.mpr (pow_ne_zero 2 hlam_ne)
        have hev := herr_ge.resolve_left he_ne
        have hval_eq := congrArg (padicValRat p) heq_neg
        rw [hlam2_val] at hval_eq
        linarith
      · omega
    have hx₃_ne : (R₁ + R₂).xCoord ≠ 0 := fun h0 => hnot_pos (Or.inl h0)
    have hx₃_val0 : padicValRat p (R₁ + R₂).xCoord = 0 := by
      have h1 : ¬ 1 ≤ padicValRat p (R₁ + R₂).xCoord := fun hle => hnot_pos (Or.inr hle)
      omega
    have hy₃ : padicValRat p (R₁ + R₂).yCoord = 0 := hy_of_vx0 hR₃0 hx₃_ne hx₃_val0
    refine ⟨hx₃_ne, hx₃_val0, ?_⟩
    rw [hphi_id,
      padicValRat.div
        (mul_ne_zero (mul_ne_zero (by norm_num) hB_ne) (pow_ne_zero 2 hlam_ne))
        (mul_ne_zero (mul_ne_zero hy₁0 hy₂0) hy₃0),
      padicValRat.mul (mul_ne_zero (by norm_num) hB_ne) (pow_ne_zero 2 hlam_ne),
      padicValRat.mul (by norm_num) hB_ne,
      padicValRat.mul (mul_ne_zero hy₁0 hy₂0) hy₃0,
      padicValRat.mul hy₁0 hy₂0,
      padicValRat.pow, hp3_val, hBp, hy₁, hy₂, hy₃]
    push_cast
    linarith
  have hyQ : padicValRat p Q.yCoord = 0 := hy_of_vx0 hQ0 hxQ0 hxQ
  have hyQ0 : Q.yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp hQ0
  have hphiQ_val : padicValRat p (Q.xCoord / Q.yCoord) = 0 := by
    rw [padicValRat.div hxQ0 hyQ0, hxQ, hyQ]; ring
  have hind : ∀ k : ℕ, 1 ≤ k → k < p →
      ¬ inKernelOfReduction B p (k • Q) ∧
      (k • Q).xCoord ≠ 0 ∧
      padicValRat p (k • Q).xCoord = 0 ∧
      ((k • Q).xCoord / (k • Q).yCoord - (k : ℚ) * (Q.xCoord / Q.yCoord) = 0 ∨
        1 ≤ padicValRat p ((k • Q).xCoord / (k • Q).yCoord - (k : ℚ) * (Q.xCoord / Q.yCoord))) := by
    intro k hk1 hkp
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le hk1 with hk_eq1 | hk2
      · have hk0 : k = 0 := by omega
        subst hk0
        refine ⟨?_, by simpa using hxQ0, by simpa using hxQ, Or.inl (by simp)⟩
        rintro (h0 | hlt)
        · exact hQ0 (by simpa using h0)
        · simp [hxQ] at hlt
      · have hk_ge1 : 1 ≤ k := by omega
        have hk_lt : k < p := by omega
        obtain ⟨hk_not_ker, hxk_ne, hxk_val, herr_k⟩ := ih hk_ge1 hk_lt
        have hk0 : k • Q ≠ 0 := fun h0 => hk_not_ker (Or.inl h0)
        have hk1_ndvd : ¬ (p ∣ k + 1) :=
          Nat.not_dvd_of_pos_of_lt (by omega) hkp
        have hk1_val : padicValRat p (((k + 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord)) = 0 := by
          rw [padicValRat.mul (Nat.cast_ne_zero.mpr (by omega))
              (div_ne_zero hxQ0 hyQ0),
            padicValRat_eq_zero_of_not_dvd hp hk1_ndvd, hphiQ_val]
          ring
        have hsum_phi_ne : (k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord ≠ 0 := by
          have hdecomp : (k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord =
              ((k + 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord) +
                ((k • Q).xCoord / (k • Q).yCoord - (k : ℚ) * (Q.xCoord / Q.yCoord)) := by
            push_cast; ring
          rw [hdecomp]
          have hmain_ne : ((k + 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (div_ne_zero hxQ0 hyQ0)
          rcases herr_k with he0 | hev
          · rwa [he0, add_zero]
          · intro h0
            have h1 := congrArg (padicValRat p) (eq_neg_of_add_eq_zero_left h0)
            rw [padicValRat.neg, hk1_val] at h1
            linarith
        have hsum_phi_val :
            padicValRat p ((k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord) = 0 := by
          have hdecomp : (k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord =
              ((k + 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord) +
                ((k • Q).xCoord / (k • Q).yCoord - (k : ℚ) * (Q.xCoord / Q.yCoord)) := by
            push_cast; ring
          rw [hdecomp]
          have hmain_ne : ((k + 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord) ≠ 0 :=
            mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (div_ne_zero hxQ0 hyQ0)
          rcases herr_k with he0 | hev
          · rw [he0, add_zero]; exact hk1_val
          · have he_ne : (k • Q).xCoord / (k • Q).yCoord - (k : ℚ) * (Q.xCoord / Q.yCoord) ≠ 0 := by
              intro h0; rw [h0, padicValRat.zero] at hev; norm_num at hev
            have hlt_val : padicValRat p (((k + 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord)) <
                padicValRat p
                  ((k • Q).xCoord / (k • Q).yCoord - (k : ℚ) * (Q.xCoord / Q.yCoord)) := by
              rw [hk1_val]
              exact lt_of_lt_of_le (by norm_num : (0 : ℤ) < 1) hev
            rw [padicValRat_add_eq_min hp hmain_ne he_ne (by rwa [← hdecomp]) hlt_val,
              min_eq_left (le_of_lt hlt_val), hk1_val]
        have hk1_not_ker : ¬ inKernelOfReduction B p ((k + 1) • Q) := by
          rw [succ_nsmul]
          rintro (h0 | hlt)
          · have hneg : k • Q = -Q := eq_neg_of_add_eq_zero_left h0
            have hx_neg : (k • Q).xCoord = Q.xCoord := by rw [hneg]; exact xCoord_neg Q
            have hy_neg : (k • Q).yCoord = -Q.yCoord := by
              rw [hneg, yCoord_neg hQ0, shortWeierstrassCurve_negY]
            have hphi0 : (k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord = 0 := by
              rw [hx_neg, hy_neg]; field_simp [hyQ0]; ring
            exact hsum_phi_ne hphi0
          · have hyk : padicValRat p (k • Q).yCoord = 0 := hy_of_vx0 hk0 hxk_ne hxk_val
            have hyk0 : (k • Q).yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp hk0
            have hR₃0 : k • Q + Q ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
            have hy₃0 : (k • Q + Q).yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp hR₃0
            obtain ⟨he_pos, hx₃_val, hy₃_val⟩ := padicValRat_coords_of_neg hp hR₃0 hlt
            obtain ⟨e, he_def⟩ :
                ∃ e : ℤ, (multiplicity p (pointDenom (k • Q + Q)) : ℤ) = e := ⟨_, rfl⟩
            rw [he_def] at he_pos hx₃_val hy₃_val
            have hx₃0 : (k • Q + Q).xCoord ≠ 0 := by
              intro h0; rw [h0, padicValRat.zero] at hx₃_val; linarith
            have hphi3_val : padicValRat p ((k • Q + Q).xCoord / (k • Q + Q).yCoord) = e := by
              rw [padicValRat.div hx₃0 hy₃0, hx₃_val, hy₃_val]; ring
            have hx_ne_kq : (k • Q).xCoord ≠ Q.xCoord := by
              intro hxeq
              rcases eq_or_eq_neg_of_xCoord_eq hk0 hQ0 hxeq with hsame | hneg
              · rw [hsame] at hlt
                have h2Q0 : Q + Q ≠ 0 := by intro h0; rw [h0] at hlt; simp at hlt
                rw [xCoord_add_self_formula hQ0 h2Q0] at hlt
                have hnum_ge : 0 ≤ padicValRat p ((3 * Q.xCoord ^ 2) / (2 * Q.yCoord)) := by
                  rw [padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero 2 hxQ0))
                      (mul_ne_zero (by norm_num) hyQ0),
                    padicValRat.mul (by norm_num) (pow_ne_zero 2 hxQ0),
                    padicValRat.mul (by norm_num) hyQ0,
                    padicValRat.pow, hp3_val, hxQ, hp2_val, hyQ]
                  norm_num
                have h2x_ne : ((3 * Q.xCoord ^ 2) / (2 * Q.yCoord)) ^ 2 - 2 * Q.xCoord ≠ 0 := by
                  intro h0; rw [h0, padicValRat.zero] at hlt; linarith
                have hsub_ge : 0 ≤ padicValRat p
                    (((3 * Q.xCoord ^ 2) / (2 * Q.yCoord)) ^ 2 - 2 * Q.xCoord) := by
                  have hsq_ge : 0 ≤ padicValRat p (((3 * Q.xCoord ^ 2) / (2 * Q.yCoord)) ^ 2) := by
                    rw [padicValRat.pow]; push_cast; linarith
                  have h2x_ge : 0 ≤ padicValRat p (2 * Q.xCoord) := by
                    rw [padicValRat.mul (by norm_num) hxQ0, hp2_val, hxQ]; norm_num
                  exact padicValRat_le_sub hp h2x_ne hsq_ge h2x_ge
                linarith
              · apply hR₃0; rw [hneg]; exact neg_add_cancel Q
            have hphi_id := cuspidal_phi_add_identity hk0 hQ0 hx_ne_kq hyk0 hyQ0 hy₃0
            have hx₃_formula : (k • Q + Q).xCoord =
                ((Q.yCoord - (k • Q).yCoord) / (Q.xCoord - (k • Q).xCoord)) ^ 2 -
                  ((k • Q).xCoord + Q.xCoord) := by
              have hlhs : k • Q + Q =
                  some (k • Q).xCoord (k • Q).yCoord (nonsingular_coords hk0) +
                    some Q.xCoord Q.yCoord (nonsingular_coords hQ0) := by
                rw [some_coords hk0, some_coords hQ0]
              have ha1 : (shortWeierstrassCurve (B : ℚ)).toAffine.a₁ = 0 := rfl
              have ha2 : (shortWeierstrassCurve (B : ℚ)).toAffine.a₂ = 0 := rfl
              have hdiff' : Q.xCoord - (k • Q).xCoord ≠ 0 := sub_ne_zero.mpr hx_ne_kq.symm
              have hneg_x : (k • Q).xCoord - Q.xCoord = -(Q.xCoord - (k • Q).xCoord) := by ring
              have hneg_y : (k • Q).yCoord - Q.yCoord = -(Q.yCoord - (k • Q).yCoord) := by ring
              rw [hlhs, add_of_X_ne hx_ne_kq, xCoord_some, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.slope_of_X_ne hx_ne_kq, hneg_x, hneg_y, ha1, ha2]
              field_simp [hdiff']
              ring
            set lam := (Q.yCoord - (k • Q).yCoord) / (Q.xCoord - (k • Q).xCoord)
            have hlam_ne : lam ≠ 0 := by
              intro hl0; rw [hl0, zero_pow (by decide), zero_sub] at hx₃_formula
              have h12_ge : (k • Q).xCoord + Q.xCoord = 0 ∨
                  0 ≤ padicValRat p ((k • Q).xCoord + Q.xCoord) := by
                by_cases h0 : (k • Q).xCoord + Q.xCoord = 0
                · exact Or.inl h0
                · right; exact padicValRat_le_add hp h0 (by linarith) (by linarith)
              rw [hx₃_formula] at hx₃_val
              rcases h12_ge with h0 | hv
              · rw [h0, _root_.neg_zero, padicValRat.zero] at hx₃_val; linarith
              · rw [padicValRat.neg] at hx₃_val; linarith
            have hlam2_val : padicValRat p (lam ^ 2) = -2 * e := by
              by_cases hs0 : (k • Q).xCoord + Q.xCoord = 0
              · rw [hx₃_formula, hs0, sub_zero] at hx₃_val
                exact hx₃_val
              · have hv : 0 ≤ padicValRat p ((k • Q).xCoord + Q.xCoord) :=
                  padicValRat_le_add hp hs0 (by linarith) (by linarith)
                have hlam2_lt :
                    padicValRat p (lam ^ 2) < padicValRat p ((k • Q).xCoord + Q.xCoord) := by
                  by_contra hge
                  have hsub_ge := padicValRat_le_sub hp (by rwa [← hx₃_formula]) (by linarith) hv
                  rw [← hx₃_formula, hx₃_val] at hsub_ge; linarith
                rw [hx₃_formula, padicValRat_sub_eq_min hp (pow_ne_zero 2 hlam_ne) hs0
                    (by rwa [← hx₃_formula]) hlam2_lt, min_eq_left (le_of_lt hlam2_lt)] at hx₃_val
                exact hx₃_val
            have herr3_val : padicValRat p
                ((k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord -
                  (k • Q + Q).xCoord / (k • Q + Q).yCoord) = e + 2 := by
              rw [hphi_id,
                padicValRat.div
                  (mul_ne_zero (mul_ne_zero (by norm_num) hB_ne) (pow_ne_zero 2 hlam_ne))
                  (mul_ne_zero (mul_ne_zero hyk0 hyQ0) hy₃0),
                padicValRat.mul (mul_ne_zero (by norm_num) hB_ne) (pow_ne_zero 2 hlam_ne),
                padicValRat.mul (by norm_num) hB_ne,
                padicValRat.mul (mul_ne_zero hyk0 hyQ0) hy₃0,
                padicValRat.mul hyk0 hyQ0,
                hp3_val, hBp, hlam2_val, hyk, hyQ, hy₃_val]
              ring
            have hdecomp3 : (k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord =
                (k • Q + Q).xCoord / (k • Q + Q).yCoord +
                  ((k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord -
                    (k • Q + Q).xCoord / (k • Q + Q).yCoord) := by ring
            have hsum_ne : (k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord ≠ 0 := by
              intro h0
              rw [hdecomp3] at h0
              have heq_neg := eq_neg_of_add_eq_zero_left h0
              have hval_eq := congrArg (padicValRat p) heq_neg
              rw [padicValRat.neg, hphi3_val, herr3_val] at hval_eq
              linarith
            have hsum_ge1 :
                1 ≤ padicValRat p ((k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord) := by
              rw [hdecomp3]
              exact padicValRat_le_add hp (by rwa [← hdecomp3]) (by linarith) (by linarith)
            linarith
        obtain ⟨hx_step_ne, hx_step_val, herr_step_ge⟩ :=
          hstep hk0 hQ0 hxk_ne hxk_val hxQ0 hxQ (by rwa [← succ_nsmul])
        refine ⟨hk1_not_ker, by rw [succ_nsmul]; exact hx_step_ne,
          by rw [succ_nsmul]; exact hx_step_val, ?_⟩
        rw [succ_nsmul]
        have hdiff_decomp : (k • Q + Q).xCoord / (k • Q + Q).yCoord -
            ((k + 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord) =
            ((k • Q).xCoord / (k • Q).yCoord - (k : ℚ) * (Q.xCoord / Q.yCoord)) -
              ((k • Q).xCoord / (k • Q).yCoord + Q.xCoord / Q.yCoord -
                (k • Q + Q).xCoord / (k • Q + Q).yCoord) := by
          push_cast; ring
        by_cases hd0 : (k • Q + Q).xCoord / (k • Q + Q).yCoord -
            ((k + 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord) = 0
        · exact Or.inl hd0
        · right
          rw [hdiff_decomp]
          rcases herr_k with he0 | hev
          · rw [he0, zero_sub, padicValRat.neg]; exact herr_step_ge
          · exact padicValRat_le_sub hp (by rwa [← hdiff_decomp]) hev herr_step_ge
  have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
  have hp_ge5 : 5 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨hpm1_not_ker, hxpm1_ne, hxpm1_val, herr_pm1⟩ := hind (p - 1) (by omega) (by omega)
  have hpm1_0 : (p - 1) • Q ≠ 0 := fun h0 => hpm1_not_ker (Or.inl h0)
  have hp_smul_eq : (p : ℤ) • Q = (p - 1) • Q + Q := by
    have hp_eq : (p : ℤ) = ((p - 1 : ℕ) : ℤ) + 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]; ring
    rw [hp_eq, add_zsmul, one_zsmul, natCast_zsmul]
  rw [hp_smul_eq]
  by_contra hp_not_ker
  obtain ⟨hx₃0, hx₃_val, herr_p_ge⟩ :=
    hstep hpm1_0 hQ0 hxpm1_ne hxpm1_val hxQ0 hxQ hp_not_ker
  have hp_sum_phi_ge : ((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord + Q.xCoord / Q.yCoord = 0 ∨
      1 ≤ padicValRat p (((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord + Q.xCoord / Q.yCoord) := by
    have hdecomp : ((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord + Q.xCoord / Q.yCoord =
        (p : ℚ) * (Q.xCoord / Q.yCoord) +
          (((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord -
            ((p - 1 : ℕ) : ℚ) * (Q.xCoord / Q.yCoord)) := by
      have hp1 : ((p - 1 : ℕ) : ℚ) = (p : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hp1]; ring
    by_cases hs0 : ((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord + Q.xCoord / Q.yCoord = 0
    · exact Or.inl hs0
    · right
      rw [hdecomp]
      have hp_phi_val : 1 ≤ padicValRat p ((p : ℚ) * (Q.xCoord / Q.yCoord)) := by
        rw [padicValRat.mul (Nat.cast_ne_zero.mpr hp.ne_zero) (div_ne_zero hxQ0 hyQ0),
          padicValRat_prime_self hp, hphiQ_val]; norm_num
      rcases herr_pm1 with he0 | hev
      · rw [he0, add_zero]; exact hp_phi_val
      · exact padicValRat_le_add hp (by rwa [← hdecomp]) hp_phi_val hev
  have hR₃0 : (p - 1) • Q + Q ≠ 0 := fun h0 => hp_not_ker (Or.inl h0)
  have hy₃ : padicValRat p ((p - 1) • Q + Q).yCoord = 0 := hy_of_vx0 hR₃0 hx₃0 hx₃_val
  have hy₃0 : ((p - 1) • Q + Q).yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp hR₃0
  have hphi_p_val : padicValRat p (((p - 1) • Q + Q).xCoord / ((p - 1) • Q + Q).yCoord) = 0 := by
    rw [padicValRat.div hx₃0 hy₃0, hx₃_val, hy₃]; ring
  have hphi_p_eq : ((p - 1) • Q + Q).xCoord / ((p - 1) • Q + Q).yCoord =
      (((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord + Q.xCoord / Q.yCoord) -
        (((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord + Q.xCoord / Q.yCoord -
          ((p - 1) • Q + Q).xCoord / ((p - 1) • Q + Q).yCoord) := by ring
  have hphi_p_ge : 1 ≤ padicValRat p (((p - 1) • Q + Q).xCoord / ((p - 1) • Q + Q).yCoord) := by
    rcases hp_sum_phi_ge with hs0 | hsv
    · rw [hphi_p_eq]
      nth_rw 1 [hs0]
      rw [zero_sub, padicValRat.neg]
      exact herr_p_ge
    · have hne_rhs : (((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord + Q.xCoord / Q.yCoord) -
          (((p - 1) • Q).xCoord / ((p - 1) • Q).yCoord + Q.xCoord / Q.yCoord -
            ((p - 1) • Q + Q).xCoord / ((p - 1) • Q + Q).yCoord) ≠ 0 := by
        rw [← hphi_p_eq]
        exact div_ne_zero hx₃0 hy₃0
      rw [hphi_p_eq]
      exact padicValRat_le_sub hp hne_rhs hsv herr_p_ge
  linarith

private lemma three_mul_prime_smul_inKernel_of_val {B : ℤ} {p : ℕ} (hp : p.Prime)
    (hp_odd : p ≠ 2)
    (hB : (p = 3 ∧ padicValRat p (B : ℚ) = 5) ∨ (p ≠ 3 ∧ padicValRat p (B : ℚ) = 2))
    (P : (shortWeierstrassCurve (B : ℚ)).toAffine.Point) :
    inKernelOfReduction B p ((3 * (p : ℤ)) • P) := by
  by_cases hP_ker : inKernelOfReduction B p P
  · exact inKernelOfReduction_zsmul hp hp_odd hP_ker (3 * (p : ℤ))
  · rcases hB with ⟨rfl, hB3⟩ | ⟨hp3, hBp⟩
    · have h3P : inKernelOfReduction B 3 ((3 : ℤ) • P) :=
        three_smul_inKernel_of_p_eq_three hB3 hP_ker
      have hcomm : (3 * ((3 : ℕ) : ℤ)) • P = (3 : ℤ) • ((3 : ℤ) • P) := by
        rw [Nat.cast_ofNat, mul_comm, mul_smul]
      rw [hcomm]
      exact inKernelOfReduction_zsmul hp hp_odd h3P 3
    · by_cases hx0 : P.xCoord ≠ 0 ∧ padicValRat p P.xCoord = 0
      · have hpP : inKernelOfReduction B p ((p : ℤ) • P) :=
          cuspidal_p_smul_inKernel hp hp_odd hp3 hBp hx0.1 hx0.2
        rw [mul_smul]
        exact inKernelOfReduction_zsmul hp hp_odd hpP 3
      · have inst : Fact p.Prime := ⟨hp⟩
        have hp2_val : padicValRat p (2 : ℚ) = 0 :=
          padicValRat_eq_zero_of_not_dvd hp
            (fun h => hp_odd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))
        have hp3_val : padicValRat p (3 : ℚ) = 0 :=
          padicValRat_eq_zero_of_not_dvd hp
            (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
        have hB_ne : (B : ℚ) ≠ 0 := by
          intro h0; rw [h0, padicValRat.zero] at hBp; norm_num at hBp
        have hP0 : P ≠ 0 := fun h0 => hP_ker (Or.inl h0)
        have hx_nonneg : 0 ≤ padicValRat p P.xCoord := by
          have h1 : ¬ padicValRat p P.xCoord < 0 := fun hlt => hP_ker (Or.inr hlt)
          linarith
        have hx_pos : P.xCoord = 0 ∨ 1 ≤ padicValRat p P.xCoord := by
          by_cases h0 : P.xCoord = 0
          · exact Or.inl h0
          · right
            have hv0 : padicValRat p P.xCoord ≠ 0 := fun hv => hx0 ⟨h0, hv⟩
            omega
        have hy_of_pos : ∀ {R : (shortWeierstrassCurve (B : ℚ)).toAffine.Point},
            R ≠ 0 → (R.xCoord = 0 ∨ 1 ≤ padicValRat p R.xCoord) →
            padicValRat p R.yCoord = 1 := by
          intro R hR0 hxR
          have heqR := yCoord_sq_eq_xCoord_cube_add hR0
          have hy2_ne : R.yCoord ^ 2 ≠ 0 := pow_ne_zero 2 (yCoord_ne_zero_of_val_two hp hBp hR0)
          have hy2_val : padicValRat p (R.yCoord ^ 2) = 2 := by
            rcases hxR with h0 | hx1
            · rw [heqR, h0]; simp [hBp]
            · have hxR_ne : R.xCoord ≠ 0 := by
                intro h0; rw [h0, padicValRat.zero] at hx1; norm_num at hx1
              have hx3_val : padicValRat p (R.xCoord ^ 3) =
                  3 * padicValRat p R.xCoord := by
                rw [padicValRat.pow]; ring
              rw [heqR, add_comm, padicValRat_add_eq_min hp hB_ne (pow_ne_zero 3 hxR_ne)
                (by rwa [← add_comm, ← heqR]) (by linarith), hx3_val, hBp,
                min_eq_left (by linarith)]
          rw [padicValRat.pow] at hy2_val
          push_cast at hy2_val
          linarith
        have hyP_val : padicValRat p P.yCoord = 1 := hy_of_pos hP0 hx_pos
        have hyP0 : P.yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp hP0
        have h2P0 : P + P ≠ 0 := by
          intro h0
          rw [← some_coords hP0] at h0
          have hy_eq :
              P.yCoord = (shortWeierstrassCurve (B : ℚ)).toAffine.negY P.xCoord P.yCoord := by
            by_contra hy_ne
            rw [add_self_of_Y_ne hy_ne] at h0
            nomatch h0
          rw [shortWeierstrassCurve_negY] at hy_eq
          apply hyP0; linarith
        have hx2P_pos : (P + P).xCoord = 0 ∨ 1 ≤ padicValRat p (P + P).xCoord := by
          rw [xCoord_add_self_short hP0 h2P0]
          rcases hx_pos with h0 | hx1
          · exact Or.inl (by simp [h0])
          · have hxP_ne : P.xCoord ≠ 0 := by
              intro h0; rw [h0, padicValRat.zero] at hx1; norm_num at hx1
            have hnum_ge : P.xCoord ^ 4 - 8 * (B : ℚ) * P.xCoord = 0 ∨
                3 ≤ padicValRat p (P.xCoord ^ 4 - 8 * (B : ℚ) * P.xCoord) := by
              by_cases hn0 : P.xCoord ^ 4 - 8 * (B : ℚ) * P.xCoord = 0
              · exact Or.inl hn0
              · right
                have hx4_ge : 4 ≤ padicValRat p (P.xCoord ^ 4) := by
                  rw [padicValRat.pow]; push_cast; linarith
                have h8Bx_ge : 3 ≤ padicValRat p (8 * (B : ℚ) * P.xCoord) := by
                  rw [padicValRat.mul (mul_ne_zero (by norm_num) hB_ne) hxP_ne,
                    padicValRat.mul (by norm_num) hB_ne, hBp]
                  have h8 : (8 : ℚ) = 2 ^ 3 := by norm_num
                  rw [h8, padicValRat.pow, hp2_val]; linarith
                exact padicValRat_le_sub hp hn0 (by linarith) h8Bx_ge
            rcases hnum_ge with hn0 | hnv
            · exact Or.inl (by rw [hn0, zero_div])
            · right
              have hn_ne : P.xCoord ^ 4 - 8 * (B : ℚ) * P.xCoord ≠ 0 := by
                intro h0; rw [h0, padicValRat.zero] at hnv; norm_num at hnv
              rw [padicValRat.div hn_ne (mul_ne_zero (by norm_num) (pow_ne_zero 2 hyP0)),
                padicValRat.mul (by norm_num) (pow_ne_zero 2 hyP0),
                padicValRat.pow, hyP_val]
              have h4 : (4 : ℚ) = 2 ^ 2 := by norm_num
              rw [h4, padicValRat.pow, hp2_val]
              push_cast
              linarith
        have hy2P_val : padicValRat p (P + P).yCoord = 1 := hy_of_pos h2P0 hx2P_pos
        have hy2P0 : (P + P).yCoord ≠ 0 := yCoord_ne_zero_of_val_two hp hBp h2P0
        have h3P_eq : (3 : ℤ) • P = P + (P + P) := by
          change (3 : ℕ) • P = _
          rw [succ_nsmul, two_nsmul]; abel
        have hcomm : (3 * (p : ℤ)) • P = (p : ℤ) • ((3 : ℤ) • P) := by
          rw [mul_comm, mul_smul]
        rw [hcomm]
        by_cases h3P0 : (3 : ℤ) • P = 0
        · rw [h3P0]; exact Or.inl (zsmul_zero _)
        · by_cases h3P_neg : padicValRat p ((3 : ℤ) • P).xCoord < 0
          · exact inKernelOfReduction_zsmul hp hp_odd (Or.inr h3P_neg) p
          · have hx_ne12 : P.xCoord ≠ (P + P).xCoord := by
              intro hxeq
              rcases eq_or_eq_neg_of_xCoord_eq hP0 h2P0 hxeq with hsame | hneg
              · apply hP0
                have : P + P = P + 0 := by rw [add_zero]; exact hsame.symm
                exact add_left_cancel this
              · apply h3P0
                have hneg' : P + P = -P := by
                  calc P + P = -(-(P + P)) := (neg_neg _).symm
                    _ = -P := by rw [← hneg]
                rw [h3P_eq, hneg', add_neg_cancel]
            have hdx_ne : (P + P).xCoord - P.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne12.symm
            have hdx_ge : 1 ≤ padicValRat p ((P + P).xCoord - P.xCoord) := by
              rcases hx_pos with h0 | hx1
              · rcases hx2P_pos with h20 | hx21
                · exfalso; apply hdx_ne; rw [h0, h20, sub_zero]
                · rw [h0, sub_zero]; exact hx21
              · rcases hx2P_pos with h20 | hx21
                · rw [h20, zero_sub, padicValRat.neg]; exact hx1
                · exact padicValRat_le_sub hp hdx_ne hx21 hx1
            have hsum_y_ge : (P + P).yCoord + P.yCoord = 0 ∨
                2 ≤ padicValRat p ((P + P).yCoord + P.yCoord) := by
              have hrel : (P + P).yCoord + P.yCoord =
                  -((3 * P.xCoord ^ 2) / (2 * P.yCoord) * ((P + P).xCoord - P.xCoord)) := by
                linarith [yCoord_add_self_formula hP0 h2P0]
              rw [hrel]
              rcases hx_pos with h0 | hx1
              · exact Or.inl (by simp [h0])
              · right
                have hxP_ne : P.xCoord ≠ 0 := by
                  intro h0; rw [h0, padicValRat.zero] at hx1; norm_num at hx1
                rw [padicValRat.neg,
                  padicValRat.mul (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hxP_ne))
                    (mul_ne_zero (by norm_num) hyP0)) hdx_ne,
                  padicValRat.div (mul_ne_zero (by norm_num) (pow_ne_zero 2 hxP_ne))
                    (mul_ne_zero (by norm_num) hyP0),
                  padicValRat.mul (by norm_num) (pow_ne_zero 2 hxP_ne),
                  padicValRat.mul (by norm_num) hyP0,
                  padicValRat.pow, hp3_val, hp2_val, hyP_val]
                push_cast
                linarith
            have hdy_ne : (P + P).yCoord - P.yCoord ≠ 0 := by
              intro h0
              have h1 : (P + P).yCoord = P.yCoord := sub_eq_zero.mp h0
              rcases hsum_y_ge with hs0 | hsv
              · rw [h1] at hs0; apply hyP0; linarith
              · rw [h1, ← two_mul, padicValRat.mul (by norm_num) hyP0, hp2_val, hyP_val] at hsv
                norm_num at hsv
            have hdy_val : padicValRat p ((P + P).yCoord - P.yCoord) = 1 := by
              have h2y_val : padicValRat p (2 * (P + P).yCoord) = 1 := by
                rw [padicValRat.mul (by norm_num) hy2P0, hp2_val, hy2P_val]; ring
              have hdecomp : (P + P).yCoord - P.yCoord =
                  2 * (P + P).yCoord - ((P + P).yCoord + P.yCoord) := by ring
              rw [hdecomp]
              rcases hsum_y_ge with hs0 | hsv
              · rw [hs0, sub_zero, h2y_val]
              · have hs_ne : (P + P).yCoord + P.yCoord ≠ 0 := by
                  intro h0; rw [h0, padicValRat.zero] at hsv; norm_num at hsv
                rw [padicValRat_sub_eq_min hp (mul_ne_zero (by norm_num) hy2P0) hs_ne
                    (by rwa [← hdecomp]) (by linarith),
                  h2y_val, min_eq_left (by linarith)]
            have hlam_le : padicValRat p
                (((P + P).yCoord - P.yCoord) / ((P + P).xCoord - P.xCoord)) ≤ 0 := by
              rw [padicValRat.div hdy_ne hdx_ne, hdy_val]; linarith
            have hlam2_le : padicValRat p
                ((((P + P).yCoord - P.yCoord) / ((P + P).xCoord - P.xCoord)) ^ 2) ≤ 0 := by
              rw [padicValRat.pow]; push_cast; linarith
            have hx3P_formula : ((3 : ℤ) • P).xCoord =
                (((P + P).yCoord - P.yCoord) / ((P + P).xCoord - P.xCoord)) ^ 2 -
                  (P.xCoord + (P + P).xCoord) := by
              have hlhs : (3 : ℤ) • P =
                  some P.xCoord P.yCoord (nonsingular_coords hP0) +
                    some (P + P).xCoord (P + P).yCoord (nonsingular_coords h2P0) := by
                rw [h3P_eq, some_coords hP0, some_coords h2P0]
              have ha1 : (shortWeierstrassCurve (B : ℚ)).toAffine.a₁ = 0 := rfl
              have ha2 : (shortWeierstrassCurve (B : ℚ)).toAffine.a₂ = 0 := rfl
              have hdiff' : (P + P).xCoord - P.xCoord ≠ 0 := sub_ne_zero.mpr hx_ne12.symm
              have hneg_x : P.xCoord - (P + P).xCoord = -((P + P).xCoord - P.xCoord) := by ring
              have hneg_y : P.yCoord - (P + P).yCoord = -((P + P).yCoord - P.yCoord) := by ring
              rw [hlhs, add_of_X_ne hx_ne12, xCoord_some, WeierstrassCurve.Affine.addX,
                WeierstrassCurve.Affine.slope_of_X_ne hx_ne12, hneg_x, hneg_y, ha1, ha2]
              field_simp [hdiff']
              ring
            have hsum_x_ge : P.xCoord + (P + P).xCoord = 0 ∨
                1 ≤ padicValRat p (P.xCoord + (P + P).xCoord) := by
              rcases hx_pos with h0 | hx1
              · rcases hx2P_pos with h20 | hx21
                · exact Or.inl (by simp [h0, h20])
                · rw [h0, zero_add]; exact Or.inr hx21
              · rcases hx2P_pos with h20 | hx21
                · rw [h20, add_zero]; exact Or.inr hx1
                · by_cases hs0 : P.xCoord + (P + P).xCoord = 0
                  · exact Or.inl hs0
                  · right; exact padicValRat_le_add hp hs0 hx1 hx21
            have hx3P_ne_and_le : ((3 : ℤ) • P).xCoord ≠ 0 ∧
                padicValRat p ((3 : ℤ) • P).xCoord ≤ 0 := by
              rw [hx3P_formula]
              rcases hsum_x_ge with hs0 | hsv
              · rw [hs0, sub_zero]
                exact ⟨pow_ne_zero 2 (div_ne_zero hdy_ne hdx_ne), hlam2_le⟩
              · have hs_ne : P.xCoord + (P + P).xCoord ≠ 0 := by
                  intro h0; rw [h0, padicValRat.zero] at hsv; norm_num at hsv
                have hsub_ne : (((P + P).yCoord - P.yCoord) / ((P + P).xCoord - P.xCoord)) ^ 2 -
                    (P.xCoord + (P + P).xCoord) ≠ 0 := by
                  intro h0
                  have h1 := congrArg (padicValRat p) (sub_eq_zero.mp h0)
                  linarith
                refine ⟨hsub_ne, ?_⟩
                rw [padicValRat_sub_eq_min hp
                    (pow_ne_zero 2 (div_ne_zero hdy_ne hdx_ne)) hs_ne hsub_ne (by linarith),
                  min_eq_left (by linarith)]
                exact hlam2_le
            have hx3P_eq0 : padicValRat p ((3 : ℤ) • P).xCoord = 0 := by linarith [hx3P_ne_and_le.2]
            exact cuspidal_p_smul_inKernel hp hp_odd hp3 hBp hx3P_ne_and_le.1 hx3P_eq0

/-- **Section 2 squarefree reduction-order theorem** (`arXiv:2404.03970`, Section 2):
for any odd squarefree positive integer `m`, every prime `p ∣ m`, and every rational point `P` on
`Y ^ 2 = X ^ 3 - 432 * m ^ 2`, the multiple `(3 * (p : ℤ)) • P` (and hence `(3 * (m : ℤ)) • P`)
lies in `E₁(ℚ, p)`. -/
theorem inKernelOfReduction_three_mul_squarefree_smul {m p : ℕ}
    (hm_odd : Odd m) (hm_sq : Squarefree m) (hp : p.Prime) (hpm : p ∣ m)
    (P : (shortWeierstrassCurve ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point) :
    inKernelOfReduction (-432 * (m : ℤ) ^ 2) p ((3 * (p : ℤ)) • P) := by
  obtain ⟨hp_odd, hB⟩ := padicValRat_walshB_of_squarefree hm_odd hm_sq hp hpm
  exact three_mul_prime_smul_inKernel_of_val hp hp_odd hB P

/-- **Section 2 prime reduction-order theorem** (`arXiv:2404.03970`, Section 2):
for every odd prime `p` and every rational point `P` on `Y ^ 2 = X ^ 3 - 432 * p ^ 2`,
the multiple `(3 * (p : ℤ)) • P` lies in `E₁(ℚ, p)`. -/
theorem inKernelOfReduction_three_mul_prime_smul {p : ℕ} (hp : p.Prime) (hp_odd : p ≠ 2)
    (P : (shortWeierstrassCurve ((-432 * (p : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point) :
    inKernelOfReduction (-432 * (p : ℤ) ^ 2) p ((3 * (p : ℤ)) • P) := by
  have hp_odd' : Odd p := hp.odd_of_ne_two hp_odd
  exact inKernelOfReduction_three_mul_squarefree_smul hp_odd' hp.squarefree hp dvd_rfl P

/-- Glued squarefree denominator divisibility (`arXiv:2404.03970`, Section 2):
if `m` is odd and squarefree and `Q = (3 * (m : ℤ)) • P ≠ 0` on `Y ^ 2 = X ^ 3 - 432 * m ^ 2`,
then `m ∣ pointDenom Q`. -/
theorem squarefree_dvd_pointDenom_three_mul_smul {m : ℕ}
    (hm_odd : Odd m) (hm_sq : Squarefree m)
    (P : (shortWeierstrassCurve ((-432 * (m : ℤ) ^ 2 : ℤ) : ℚ)).toAffine.Point)
    (hQ : (3 * (m : ℤ)) • P ≠ 0) :
    m ∣ pointDenom ((3 * (m : ℤ)) • P) := by
  conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hm_sq]
  refine Finset.prod_primes_dvd (pointDenom ((3 * (m : ℤ)) • P)) ?_ ?_
  · intro p hp_mem
    exact Nat.prime_iff.mp (Nat.prime_of_mem_primeFactors hp_mem)
  · intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpm : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
    obtain ⟨hp_odd, _⟩ := padicValRat_walshB_of_squarefree hm_odd hm_sq hp hpm
    have h3p : inKernelOfReduction (-432 * (m : ℤ) ^ 2) p ((3 * (p : ℤ)) • P) :=
      inKernelOfReduction_three_mul_squarefree_smul hm_odd hm_sq hp hpm P
    obtain ⟨r, hr⟩ := hpm
    have hcomm : (3 * (m : ℤ)) • P = (r : ℤ) • ((3 * (p : ℤ)) • P) := by
      have hm_eq : 3 * (m : ℤ) = (r : ℤ) * (3 * (p : ℤ)) := by
        have : (m : ℤ) = (p : ℤ) * (r : ℤ) := by exact_mod_cast hr
        linarith
      rw [hm_eq, mul_smul]
    have hker : inKernelOfReduction (-432 * (m : ℤ) ^ 2) p ((3 * (m : ℤ)) • P) := by
      rw [hcomm]
      exact inKernelOfReduction_zsmul hp hp_odd h3p (r : ℤ)
    exact ((inKernelOfReduction_iff_dvd_pointDenom hp ((3 * (m : ℤ)) • P)).mp hker).resolve_left hQ

end ReductionOrder

end Papers.arxiv_2404_03970
