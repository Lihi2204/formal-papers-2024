module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Aebi, Grant Cairns, "Equable
   Parallelograms on the Eisenstein Lattice", arXiv:2401.08827,
   https://arxiv.org/abs/2401.08827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08827.Defs

import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# Parametric Classification of ELEP Side-Length Pairs and Discriminant Formulas

This module formalizes Sections 3 and 4 (`\label{S:345}` and `\label{S:345com}`) of Christian
Aebi and Grant Cairns, *Equable Parallelograms on the Eisenstein Lattice* (`arXiv:2401.08827v1`):

1. **Classification of $\mathcal{T}$ (Theorem `\label{T:345}`)**:
   `mathcalT_eq_mathcalTParam : mathcalT = mathcalTParam`, proving via Vieta quadratic relations
   $2u^2 - 6stu + (s^2 + 3t^2) = 0$ in the forward direction and via $x^2 + 3y^2 = z^2$
   (Lemma `\label{L:trips}`, `Rosenberger.exists_param_of_sq_add_three_mul_sq_eq_sq`), square-free
   factorization $k = fg^2$, and Rosenberger's Theorem
   (`Rosenberger.hasPosRosenbergerSol_iff_isRosenbergerCase`) in the backward direction that
   $(a, b) \in \mathcal{T}$ if and only if $(a, b) = (2q, 2r)$ for unique odd coprime positive
   integers $(s, t)$ with $s^2 + 3t^2 + 2q^2 = 6stq$ and $q \le r = 3st - q$, together with
   $ab = 2(s^2 + 3t^2)$, $a + b = 6st$, $\gcd(q, r) = 1$, and $3 \nmid ab$.
2. **Non-divisibility of $s$ by $3$ (Remark `\label{R:sdiv3}`)**:
   `not_three_dvd_s_of_mem_mathcalT`, showing $3 \nmid s$ and $s^2 \equiv 1 \pmod{3}$.
3. **Explicit formulas and the sign invariant $\sigma(a, b)$ (Section 4, Lemma `\label{L:sigma}`)**:
   `discriminant`, `sqrtDisc`, `a_eq_of_st`, `b_eq_of_st` (`\eqref{E:ab}`), `sigma`,
   `twelve_mul_s_sq_eq` (`\eqref{E:s}`), `thirtySix_mul_t_sq_eq` (`\eqref{E:t}`), and
   `lemma_sigma`.
4. **Integer Cartesian coordinates of ELEP edge vectors (Remark `\label{R:integers}`)**:
   `exists_int_coords_of_eisensteinNorm_eq_three_mul_sq` and `exists_int_coords_edgeVec_of_isELEP`.

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Theorem `\label{T:345}`**: `mathcalT_eq_mathcalTParam`, `existsUnique_st_of_mem_mathcalT`,
  `ab_mul_eq_of_mem_mathcalT`, `ab_add_eq_of_mem_mathcalT`, `s_sq_ne_three_mul_t_sq`,
  `even_fst_and_snd_of_mem_mathcalT`, `not_three_dvd_mul_of_mem_mathcalT`.
- **Remark `\label{R:sdiv3}`**: `not_three_dvd_s_of_r2Eq`, `not_three_dvd_s_of_mem_mathcalT`.
- **Section 4 & Lemma `\label{L:sigma}`**: `discriminant`, `discriminant_def`, `sqrtDisc`,
  `sqrtDisc_def`, `sqrtDisc_sq_eq_of_isSquare`, `sqrtDisc_eq_of_mem_mathcalT`,
  `a_eq_of_st`, `b_eq_of_st`, `sigma`, `sigma_def`, `sigma_eq_one_or_neg_one`,
  `twelve_mul_s_sq_eq`, `thirtySix_mul_t_sq_eq`, `sigma_eq_one_iff_of_mem_mathcalT`,
  `sigma_modEq_neg_sqrtDisc_div_twelve`, `lemma_sigma`.
- **Remark `\label{R:integers}`**: `exists_int_coords_of_eisensteinNorm_eq_three_mul_sq`,
  `exists_sideLengths_mem_mathcalT_of_isELEP`, `even_sideLengths_of_isELEP`,
  `exists_int_coords_edgeVec_of_isELEP`.

## Source correspondence

- `arXiv:2401.08827v1`:
  - Section 3:
    - Theorem `\label{T:345}`: `mathcalT_eq_mathcalTParam`, `existsUnique_st_of_mem_mathcalT`,
      `ab_mul_eq_of_mem_mathcalT`, `ab_add_eq_of_mem_mathcalT`.
    - Remark `\label{R:sdiv3}`: `not_three_dvd_s_of_mem_mathcalT`.
  - Section 4:
    - Equations `\eqref{E:ab}`, `\eqref{E:s}`, `\eqref{E:t}`: `a_eq_of_st`, `b_eq_of_st`,
      `twelve_mul_s_sq_eq`, `thirtySix_mul_t_sq_eq`.
    - Lemma `\label{L:sigma}`: `sigma_modEq_neg_sqrtDisc_div_twelve`, `lemma_sigma`.
    - Remark `\label{R:integers}`: `exists_int_coords_of_eisensteinNorm_eq_three_mul_sq`,
      `exists_int_coords_edgeVec_of_isELEP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_08827

open PaperLib PaperLib.Polygon Polygon EuclideanGeometry
open scoped EuclideanGeometry Real RealInnerProductSpace

/-! ### Elementary Diophantine Helpers -/

section Helpers

/-- For positive natural numbers `t`, `s ^ 2 ≠ 3 * t ^ 2`. -/
theorem s_sq_ne_three_mul_t_sq (s : ℕ) {t : ℕ} (ht : 0 < t) : s ^ 2 ≠ 3 * t ^ 2 := by
  have hdesc : ∀ n s t : ℕ, t = n → 0 < t → s ^ 2 = 3 * t ^ 2 → False := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro s t htn ht0 hsq
      obtain ⟨s₁, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow (⟨t ^ 2, hsq⟩ : 3 ∣ s ^ 2)
      obtain ⟨t₁, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow (⟨s₁ ^ 2, by linarith⟩ : 3 ∣ t ^ 2)
      exact ih t₁ (by omega) s₁ t₁ rfl (by omega) (by linarith)
  exact fun h ↦ hdesc t s t rfl ht h

/-- Integer version of `s_sq_ne_three_mul_t_sq`: for `t ≠ 0`, `s ^ 2 ≠ 3 * t ^ 2`. -/
theorem s_sq_ne_three_mul_t_sq_int (s : ℤ) {t : ℤ} (ht : t ≠ 0) : s ^ 2 ≠ 3 * t ^ 2 := by
  intro h
  have hnat : s.natAbs ^ 2 = 3 * t.natAbs ^ 2 := by zify; simpa only [sq_abs] using h
  exact s_sq_ne_three_mul_t_sq s.natAbs (Int.natAbs_pos.mpr ht) hnat

private lemma exists_squarefree_mul_sq {k : ℕ} (hk : 0 < k) :
    ∃ f g : ℕ, 0 < f ∧ 0 < g ∧ Squarefree f ∧ k = f * g ^ 2 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hsf : Squarefree k
    · exact ⟨k, 1, hk, zero_lt_one, hsf, by ring⟩
    · rw [Squarefree] at hsf; push Not at hsf
      obtain ⟨d, hd_dvd, hd_nu⟩ := hsf
      have hd0 : d ≠ 0 := by rintro rfl; simp at hd_dvd; omega
      have hd1 : d ≠ 1 := fun h1 ↦ hd_nu (h1 ▸ isUnit_one)
      obtain ⟨k₁, hk₁_eq⟩ := hd_dvd
      have hk₁_pos : 0 < k₁ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk₁_eq; omega
      have hd2 : 4 ≤ d * d := by nlinarith [show 2 ≤ d by omega]
      have hk₁_lt : k₁ < k := by rw [hk₁_eq]; nlinarith
      obtain ⟨f, g₁, hf, hg₁, hsf_f, hk₁_fac⟩ := ih k₁ hk₁_lt hk₁_pos
      exact ⟨f, g₁ * d, hf, Nat.mul_pos hg₁ (by omega), hsf_f, by rw [hk₁_eq, hk₁_fac]; ring⟩

private lemma squarefree_dvd_of_dvd_sq {f a : ℕ} (hsf : Squarefree f) (h : f ∣ a ^ 2) : f ∣ a := by
  by_cases hf0 : f = 0
  · subst hf0; simp_all
  let d := f.gcd a
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hf0)
  obtain ⟨f₁, hf₁⟩ := Nat.gcd_dvd_left f a
  obtain ⟨a₁, ha₁⟩ := Nat.gcd_dvd_right f a
  have hcop : Nat.Coprime f₁ a₁ := Nat.coprime_iff_gcd_eq_one.mpr
    (Nat.eq_of_mul_eq_mul_left hd_pos (by rw [← Nat.gcd_mul_left, ← hf₁, ← ha₁, mul_one]))
  have hdvd1 : f₁ ∣ d * a₁ ^ 2 := (Nat.mul_dvd_mul_iff_left hd_pos).mp
    (by have : a ^ 2 = d * (d * a₁ ^ 2) := by rw [ha₁]; ring
        rwa [← hf₁, ← this])
  obtain ⟨m, hm_eq⟩ := (hcop.pow_right 2).dvd_of_dvd_mul_right hdvd1
  have hff : f₁ * f₁ ∣ f := ⟨m, by rw [hf₁]; calc d * f₁ = f₁ * m * f₁ := by rw [hm_eq]
    _ = f₁ * f₁ * m := by ring⟩
  rw [hf₁, Nat.isUnit_iff.mp (hsf f₁ hff), mul_one]; exact Nat.gcd_dvd_right f a

private lemma squarefree_dvd_of_sq_dvd_mul_sq {f g a : ℕ} (hsf : Squarefree f)
    (h : g ^ 2 ∣ f * a ^ 2) : g ∣ a := by
  by_cases hg0 : g = 0
  · subst hg0; rcases mul_eq_zero.mp (zero_dvd_iff.mp h) with rfl | ha2
    · exact absurd (hsf 0 (by simp)) (by simp)
    · exact ⟨0, by simpa using ha2⟩
  let d := g.gcd a
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a (Nat.pos_of_ne_zero hg0)
  obtain ⟨g₁, hg₁⟩ := Nat.gcd_dvd_left g a
  obtain ⟨a₁, ha₁⟩ := Nat.gcd_dvd_right g a
  have hcop : Nat.Coprime g₁ a₁ := Nat.coprime_iff_gcd_eq_one.mpr
    (Nat.eq_of_mul_eq_mul_left hd_pos (by rw [← Nat.gcd_mul_left, ← hg₁, ← ha₁, mul_one]))
  have hdvd1 : g₁ ^ 2 ∣ f * a₁ ^ 2 := (Nat.mul_dvd_mul_iff_left (pow_pos hd_pos 2)).mp
    (by have hg2 : g ^ 2 = d ^ 2 * g₁ ^ 2 := by rw [hg₁]; ring
        have hfa2 : f * a ^ 2 = d ^ 2 * (f * a₁ ^ 2) := by rw [ha₁]; ring
        rwa [← hg2, ← hfa2])
  rw [hg₁, Nat.isUnit_iff.mp (hsf g₁ (sq g₁ ▸ (hcop.pow 2 2).dvd_of_dvd_mul_right hdvd1)), mul_one]
  exact Nat.gcd_dvd_right g a

private lemma rosenberger_h13_contra : ∀ n : ℕ, ∀ d x y z : ℤ,
    x.natAbs = n → 0 < x → 0 < y → 0 < z →
    1 * x ^ 2 + 1 * y ^ 2 + 3 * z ^ 2 = (3 * d) * x * y * z → False := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro d x y z hxn hx hy hz hsol
    have hmod : (x ^ 2 + y ^ 2) % 3 = 0 := by
      have : x ^ 2 + y ^ 2 = 3 * (d * x * y * z - z ^ 2) := by linarith
      omega
    have hxm : (x % 3) ^ 2 + (y % 3) ^ 2 ≡ x ^ 2 + y ^ 2 [ZMOD 3] :=
      ((Int.mod_modEq x 3).pow 2).add ((Int.mod_modEq y 3).pow 2)
    have h0 : ((x % 3) ^ 2 + (y % 3) ^ 2) % 3 = 0 := by
      rw [Int.ModEq] at hxm; omega
    have hx0_lo : 0 ≤ x % 3 := Int.emod_nonneg x (by norm_num)
    have hx0_hi : x % 3 < 3 := Int.emod_lt_of_pos x (by norm_num)
    have hy0_lo : 0 ≤ y % 3 := Int.emod_nonneg y (by norm_num)
    have hy0_hi : y % 3 < 3 := Int.emod_lt_of_pos y (by norm_num)
    have hx3 : x % 3 = 0 := by
      interval_cases (x % 3) <;> interval_cases (y % 3) <;> omega
    have hy3 : y % 3 = 0 := by
      rw [hx3] at h0; interval_cases (y % 3) <;> omega
    obtain ⟨x₁, hx₁⟩ : (3 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx3
    obtain ⟨y₁, hy₁⟩ : (3 : ℤ) ∣ y := Int.dvd_of_emod_eq_zero hy3
    have hz_dvd : (3 : ℤ) ∣ z ^ 2 :=
      ⟨3 * d * x₁ * y₁ * z - x₁ ^ 2 - y₁ ^ 2, by rw [hx₁, hy₁] at hsol; linarith⟩
    obtain ⟨z₁, hz₁⟩ : (3 : ℤ) ∣ z := Int.prime_three.dvd_of_dvd_pow hz_dvd
    have hx₁_pos : 0 < x₁ := by linarith
    have hy₁_pos : 0 < y₁ := by linarith
    have hz₁_pos : 0 < z₁ := by linarith
    have hsol₁ : 1 * x₁ ^ 2 + 1 * y₁ ^ 2 + 3 * z₁ ^ 2 = (3 * (3 * d)) * x₁ * y₁ * z₁ := by
      have : 9 * (1 * x₁ ^ 2 + 1 * y₁ ^ 2 + 3 * z₁ ^ 2) =
          9 * ((3 * (3 * d)) * x₁ * y₁ * z₁) := by
        rw [hx₁, hy₁, hz₁] at hsol; linarith
      linarith
    exact ih x₁.natAbs (by omega) (3 * d) x₁ y₁ z₁ rfl hx₁_pos hy₁_pos hz₁_pos hsol₁

private lemma rosenberger_vieta_bound {b c k : ℤ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hex : ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 2 + b * y ^ 2 + c * z ^ 2 = k * b * c * x * y * z) :
    k ^ 2 * b ^ 2 * c ^ 2 ≤ 8 * (b + c) ∨
      k ^ 2 * b * c ^ 2 ≤ 8 * (1 + c) ∨
      k ^ 2 * b ^ 2 * c ≤ 8 * (1 + b) := by
  have hsum_ex : ∃ m : ℕ, ∃ x y z : ℤ, (x + y + z).toNat = m ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧
      x ^ 2 + b * y ^ 2 + c * z ^ 2 = k * b * c * x * y * z := by
    obtain ⟨x, y, z, hx, hy, hz, hsol⟩ := hex
    exact ⟨(x + y + z).toNat, x, y, z, rfl, hx, hy, hz, hsol⟩
  classical
  let m := Nat.find hsum_ex
  obtain ⟨x, y, z, hm, hx, hy, hz, hsol⟩ := Nat.find_spec hsum_ex
  have hmin : ∀ x' y' z' : ℤ, 0 < x' → 0 < y' → 0 < z' →
      x' ^ 2 + b * y' ^ 2 + c * z' ^ 2 = k * b * c * x' * y' * z' →
      x + y + z ≤ x' + y' + z' := by
    intro x' y' z' hx' hy' hz' hsol'
    have hle : m ≤ (x' + y' + z').toNat :=
      Nat.find_min' hsum_ex ⟨x', y', z', rfl, hx', hy', hz', hsol'⟩
    omega
  have hx_le : x ^ 2 ≤ b * y ^ 2 + c * z ^ 2 := by
    let x' := k * b * c * y * z - x
    have hmul : x' * x = b * y ^ 2 + c * z ^ 2 := by dsimp [x']; linear_combination -hsol
    have hx'pos : 0 < x' := by nlinarith
    have hsol' : x' ^ 2 + b * y ^ 2 + c * z ^ 2 = k * b * c * x' * y * z := by
      dsimp [x']; linear_combination hsol
    have hxx' : x ≤ x' := by linarith [hmin x' y z hx'pos hy hz hsol']
    nlinarith
  have hy_le : b * y ^ 2 ≤ x ^ 2 + c * z ^ 2 := by
    let y' := k * c * x * z - y
    have hmul : b * y' * y = x ^ 2 + c * z ^ 2 := by dsimp [y']; linear_combination -hsol
    have hy'pos : 0 < y' := by
      have hby : 0 < b * y := by positivity
      have hpos : 0 < x ^ 2 + c * z ^ 2 := by positivity
      nlinarith
    have hsol' : x ^ 2 + b * y' ^ 2 + c * z ^ 2 = k * b * c * x * y' * z := by
      dsimp [y']; linear_combination hsol
    have hyy' : y ≤ y' := by linarith [hmin x y' z hx hy'pos hz hsol']
    nlinarith
  have hz_le : c * z ^ 2 ≤ x ^ 2 + b * y ^ 2 := by
    let z' := k * b * x * y - z
    have hmul : c * z' * z = x ^ 2 + b * y ^ 2 := by dsimp [z']; linear_combination -hsol
    have hz'pos : 0 < z' := by
      have hcz : 0 < c * z := by positivity
      have hpos : 0 < x ^ 2 + b * y ^ 2 := by positivity
      nlinarith
    have hsol' : x ^ 2 + b * y ^ 2 + c * z' ^ 2 = k * b * c * x * y * z' := by
      dsimp [z']; linear_combination hsol
    have hzz' : z ≤ z' := by linarith [hmin x y z' hx hy hz'pos hsol']
    nlinarith
  have hxyz2_pos : 0 < x ^ 2 * y ^ 2 * z ^ 2 := by positivity
  have hx1 : 1 ≤ x ^ 2 := by nlinarith
  have hy1 : 1 ≤ y ^ 2 := by nlinarith
  have hz1 : 1 ≤ z ^ 2 := by nlinarith
  have hsq_le : ∀ (u v w : ℤ), 0 ≤ u → u ≤ 2 * (v + w) → u ^ 2 ≤ 8 * (v ^ 2 + w ^ 2) := by
    intro u v w h0 h
    nlinarith [sq_nonneg (v - w)]
  have hterm : ∀ {u v w r : ℤ}, u ≤ v → 1 ≤ w → 0 ≤ r → 0 ≤ v → r * u ≤ r * (v * w) :=
    fun h1 h2 hr hv ↦ mul_le_mul_of_nonneg_left (by simpa using mul_le_mul h1 h2 zero_le_one hv) hr
  by_cases h1 : b * y ^ 2 ≤ x ^ 2 ∧ c * z ^ 2 ≤ x ^ 2
  · left
    have hsq := hsq_le (k * b * c * x * y * z) (b * y ^ 2) (c * z ^ 2) (by positivity) (by linarith)
    have hby4 : (b * y ^ 2) ^ 2 ≤ b * (x ^ 2 * y ^ 2 * z ^ 2) := by
      have h := hterm h1.1 hz1 (by positivity : 0 ≤ b * y ^ 2) (by positivity)
      linarith [show b * y ^ 2 * (b * y ^ 2) = (b * y ^ 2) ^ 2 by ring,
        show b * y ^ 2 * (x ^ 2 * z ^ 2) = b * (x ^ 2 * y ^ 2 * z ^ 2) by ring]
    have hcz4 : (c * z ^ 2) ^ 2 ≤ c * (x ^ 2 * y ^ 2 * z ^ 2) := by
      have h := hterm h1.2 hy1 (by positivity : 0 ≤ c * z ^ 2) (by positivity)
      linarith [show c * z ^ 2 * (c * z ^ 2) = (c * z ^ 2) ^ 2 by ring,
        show c * z ^ 2 * (x ^ 2 * y ^ 2) = c * (x ^ 2 * y ^ 2 * z ^ 2) by ring]
    have hmul : k ^ 2 * b ^ 2 * c ^ 2 * (x ^ 2 * y ^ 2 * z ^ 2) ≤
        8 * (b + c) * (x ^ 2 * y ^ 2 * z ^ 2) := by
      calc k ^ 2 * b ^ 2 * c ^ 2 * (x ^ 2 * y ^ 2 * z ^ 2)
          = (k * b * c * x * y * z) ^ 2 := by ring
        _ ≤ 8 * ((b * y ^ 2) ^ 2 + (c * z ^ 2) ^ 2) := hsq
        _ ≤ 8 * (b * (x ^ 2 * y ^ 2 * z ^ 2) + c * (x ^ 2 * y ^ 2 * z ^ 2)) := by linarith
        _ = 8 * (b + c) * (x ^ 2 * y ^ 2 * z ^ 2) := by ring
    exact le_of_mul_le_mul_right hmul hxyz2_pos
  · by_cases h2 : x ^ 2 ≤ b * y ^ 2 ∧ c * z ^ 2 ≤ b * y ^ 2
    · right; left
      have hsq := hsq_le (k * b * c * x * y * z) (x ^ 2) (c * z ^ 2) (by positivity) (by linarith)
      have hx4 : (x ^ 2) ^ 2 ≤ b * (x ^ 2 * y ^ 2 * z ^ 2) := by
        have h := hterm h2.1 hz1 (by positivity : 0 ≤ x ^ 2) (by positivity)
        linarith [show x ^ 2 * x ^ 2 = (x ^ 2) ^ 2 by ring,
          show x ^ 2 * (b * y ^ 2 * z ^ 2) = b * (x ^ 2 * y ^ 2 * z ^ 2) by ring]
      have hcz4 : (c * z ^ 2) ^ 2 ≤ b * c * (x ^ 2 * y ^ 2 * z ^ 2) := by
        have h := hterm h2.2 hx1 (by positivity : 0 ≤ c * z ^ 2) (by positivity)
        linarith [show c * z ^ 2 * (c * z ^ 2) = (c * z ^ 2) ^ 2 by ring,
          show c * z ^ 2 * (b * y ^ 2 * x ^ 2) = b * c * (x ^ 2 * y ^ 2 * z ^ 2) by ring]
      have hmul : k ^ 2 * b * c ^ 2 * (b * (x ^ 2 * y ^ 2 * z ^ 2)) ≤
          8 * (1 + c) * (b * (x ^ 2 * y ^ 2 * z ^ 2)) := by
        calc k ^ 2 * b * c ^ 2 * (b * (x ^ 2 * y ^ 2 * z ^ 2))
            = (k * b * c * x * y * z) ^ 2 := by ring
          _ ≤ 8 * ((x ^ 2) ^ 2 + (c * z ^ 2) ^ 2) := hsq
          _ ≤ 8 * (b * (x ^ 2 * y ^ 2 * z ^ 2) + b * c * (x ^ 2 * y ^ 2 * z ^ 2)) := by linarith
          _ = 8 * (1 + c) * (b * (x ^ 2 * y ^ 2 * z ^ 2)) := by ring
      exact le_of_mul_le_mul_right hmul (by positivity)
    · right; right
      have h3 : x ^ 2 ≤ c * z ^ 2 ∧ b * y ^ 2 ≤ c * z ^ 2 := by omega
      have hsq := hsq_le (k * b * c * x * y * z) (x ^ 2) (b * y ^ 2) (by positivity) (by linarith)
      have hx4 : (x ^ 2) ^ 2 ≤ c * (x ^ 2 * y ^ 2 * z ^ 2) := by
        have h := hterm h3.1 hy1 (by positivity : 0 ≤ x ^ 2) (by positivity)
        linarith [show x ^ 2 * x ^ 2 = (x ^ 2) ^ 2 by ring,
          show x ^ 2 * (c * z ^ 2 * y ^ 2) = c * (x ^ 2 * y ^ 2 * z ^ 2) by ring]
      have hby4 : (b * y ^ 2) ^ 2 ≤ b * c * (x ^ 2 * y ^ 2 * z ^ 2) := by
        have h := hterm h3.2 hx1 (by positivity : 0 ≤ b * y ^ 2) (by positivity)
        linarith [show b * y ^ 2 * (b * y ^ 2) = (b * y ^ 2) ^ 2 by ring,
          show b * y ^ 2 * (c * z ^ 2 * x ^ 2) = b * c * (x ^ 2 * y ^ 2 * z ^ 2) by ring]
      have hmul : k ^ 2 * b ^ 2 * c * (c * (x ^ 2 * y ^ 2 * z ^ 2)) ≤
          8 * (1 + b) * (c * (x ^ 2 * y ^ 2 * z ^ 2)) := by
        calc k ^ 2 * b ^ 2 * c * (c * (x ^ 2 * y ^ 2 * z ^ 2))
            = (k * b * c * x * y * z) ^ 2 := by ring
          _ ≤ 8 * ((x ^ 2) ^ 2 + (b * y ^ 2) ^ 2) := hsq
          _ ≤ 8 * (c * (x ^ 2 * y ^ 2 * z ^ 2) + b * c * (x ^ 2 * y ^ 2 * z ^ 2)) := by linarith
          _ = 8 * (1 + b) * (c * (x ^ 2 * y ^ 2 * z ^ 2)) := by ring
      exact le_of_mul_le_mul_right hmul (by positivity)

/-- Elimination of all Rosenberger cases except `R2 = (1, 2, 3, 6)` for
`s ^ 2 + 3 * t ^ 2 + f * q ^ 2 = 3 * f * g * s * t * q` with `Squarefree f`. -/
private lemma rosenberger_elim_r2 {f g s t q : ℕ}
    (hf : 0 < f) (_hg : 0 < g) (hs : 0 < s) (ht : 0 < t) (hq : 0 < q)
    (hsf : Squarefree f)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + (f : ℤ) * (q : ℤ) ^ 2 =
      3 * (f : ℤ) * (g : ℤ) * (s : ℤ) * (t : ℤ) * (q : ℤ)) :
    f = 2 ∧ g = 1 := by
  have h13_contra : ∀ (d x y z : ℤ), 0 < x → 0 < y → 0 < z →
      1 * x ^ 2 + 1 * y ^ 2 + 3 * z ^ 2 = (3 * d) * x * y * z → False :=
    fun d x y z hx hy hz hsol ↦ rosenberger_h13_contra x.natAbs d x y z rfl hx hy hz hsol
  have h123_eq : ∀ (d x y z : ℤ), 0 < x → 0 < y → 0 < z →
      1 * x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 = (6 * d) * x * y * z → d = 1 := by
    intro d x y z hx hy hz hsol
    have hd_pos : 0 < d := by
      have hxyz : 0 < 6 * x * y * z := by positivity
      have hlhs : 0 < 1 * x ^ 2 + 2 * y ^ 2 + 3 * z ^ 2 := by positivity
      nlinarith
    by_contra hd1
    have hd2 : 2 ≤ d := by omega
    have hbd := rosenberger_vieta_bound (b := 2) (c := 3) (k := d) (by omega) (by omega)
      (by omega) ⟨x, y, z, hx, hy, hz, by linarith⟩
    rcases hbd with h | h | h <;> nlinarith
  have h13f_contra : ∀ (f₀ d x y z : ℤ), 3 ≤ f₀ → IsCoprime 3 f₀ → 0 < x → 0 < y → 0 < z →
      1 * x ^ 2 + 3 * y ^ 2 + f₀ * z ^ 2 = (3 * f₀ * d) * x * y * z → False := by
    intro f₀ d x y z hf₀ hcop3 hx hy hz hsol
    have hf₀_ne3 : f₀ ≠ 3 := by
      rintro rfl
      obtain ⟨u, v, huv⟩ := hcop3
      omega
    have hf₀4 : 4 ≤ f₀ := by omega
    have hd_pos : 0 < d := by
      have hxyz : 0 < 3 * f₀ * x * y * z := by positivity
      have hlhs : 0 < 1 * x ^ 2 + 3 * y ^ 2 + f₀ * z ^ 2 := by positivity
      nlinarith
    have hbd := rosenberger_vieta_bound (b := 3) (c := f₀) (k := d) (by omega) (by omega)
      (by omega) ⟨x, y, z, hx, hy, hz, by linear_combination hsol⟩
    have hd2 : 1 ≤ d ^ 2 := by nlinarith
    have h1 : f₀ ^ 2 ≤ d ^ 2 * f₀ ^ 2 := by nlinarith [sq_nonneg f₀]
    have h2 : f₀ ≤ d ^ 2 * f₀ := by nlinarith
    rcases hbd with h | h | h <;> nlinarith
  by_cases hf1 : f = 1
  · subst hf1; exact False.elim (h13_contra (g : ℤ) (s : ℤ) (q : ℤ) (t : ℤ)
      (by positivity) (by positivity) (by positivity) (by linear_combination heq))
  by_cases hf2 : f = 2
  · subst hf2
    have hg1 : (g : ℤ) = 1 := h123_eq (g : ℤ) (s : ℤ) (q : ℤ) (t : ℤ)
      (by positivity) (by positivity) (by positivity) (by linear_combination heq)
    exact ⟨rfl, by exact_mod_cast hg1⟩
  by_cases h3f : 3 ∣ f
  · obtain ⟨f₁, rfl⟩ := h3f
    have h3_not_f₁ : ¬ 3 ∣ f₁ := fun h3 ↦
      (by decide : ¬ IsUnit 3) (hsf 3 (Nat.mul_dvd_mul_left 3 h3))
    obtain ⟨s₁, hs₁⟩ := Int.prime_three.dvd_of_dvd_pow
      (⟨3 * (f₁ : ℤ) * (g : ℤ) * (s : ℤ) * (t : ℤ) * (q : ℤ) -
        (t : ℤ) ^ 2 - (f₁ : ℤ) * (q : ℤ) ^ 2, by push_cast at heq; linear_combination heq⟩ :
        (3 : ℤ) ∣ (s : ℤ) ^ 2)
    have hs₁_pos : 0 < s₁ := by nlinarith
    have heq₁ : 1 * (t : ℤ) ^ 2 + (f₁ : ℤ) * (q : ℤ) ^ 2 + 3 * s₁ ^ 2 =
        9 * (f₁ : ℤ) * (g : ℤ) * (t : ℤ) * (q : ℤ) * s₁ := by
      have h3eq : 3 * (1 * (t : ℤ) ^ 2 + (f₁ : ℤ) * (q : ℤ) ^ 2 + 3 * s₁ ^ 2) =
          3 * (9 * (f₁ : ℤ) * (g : ℤ) * (t : ℤ) * (q : ℤ) * s₁) := by
        push_cast at heq; rw [hs₁] at heq; linear_combination heq
      linarith
    exfalso
    by_cases hf₁1 : f₁ = 1
    · subst hf₁1; exact h13_contra (3 * (g : ℤ)) (t : ℤ) (q : ℤ) s₁
        (by positivity) (by positivity) hs₁_pos (by linear_combination heq₁)
    by_cases hf₁2 : f₁ = 2
    · subst hf₁2
      have hg3 : 3 * (g : ℤ) = 1 := h123_eq (3 * (g : ℤ)) (t : ℤ) (q : ℤ) s₁
        (by positivity) (by positivity) hs₁_pos (by linear_combination heq₁)
      omega
    have hcop3 : IsCoprime (3 : ℤ) (f₁ : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ((Nat.prime_three.coprime_iff_not_dvd).mpr h3_not_f₁)
    exact h13f_contra (f₁ : ℤ) (3 * (g : ℤ)) (t : ℤ) s₁ (q : ℤ) (by omega) hcop3
      (by positivity) hs₁_pos (by positivity) (by linear_combination heq₁)
  · exfalso
    have hcop3 : IsCoprime (3 : ℤ) (f : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr ((Nat.prime_three.coprime_iff_not_dvd).mpr h3f)
    exact h13f_contra (f : ℤ) (g : ℤ) (s : ℤ) (t : ℤ) (q : ℤ) (by omega) hcop3
      (by positivity) (by positivity) (by positivity) (by linear_combination heq)

private lemma coprime_mul_eq_sq {u v w : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hcop : Nat.Coprime u v) (huv : u * v = w ^ 2) :
    ∃ s t : ℕ, 0 < s ∧ 0 < t ∧ Nat.Coprime s t ∧ u = s ^ 2 ∧ v = t ^ 2 ∧ w = s * t := by
  let s := Nat.gcd u w
  let t := Nat.gcd v w
  have hst_cop : Nat.Coprime s t :=
    hcop.coprime_dvd_left (Nat.gcd_dvd_left u w) |>.coprime_dvd_right (Nat.gcd_dvd_left v w)
  have hst_eq : s * t = w := by
    apply Nat.dvd_antisymm
    · exact hst_cop.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_right u w) (Nat.gcd_dvd_right v w)
    · have hw_dvd : w ∣ u * v := ⟨w, by linarith⟩
      obtain ⟨g₁, g₂, hg₁, hg₂, hw_eq⟩ := Nat.dvd_mul.mp hw_dvd
      rw [← hw_eq]
      exact mul_dvd_mul (Nat.dvd_gcd hg₁ ⟨g₂, hw_eq.symm⟩)
        (Nat.dvd_gcd hg₂ ⟨g₁, by rw [← hw_eq, mul_comm]⟩)
  have hs2 : s ^ 2 ∣ u := by
    have h1 : s ^ 2 ∣ u * u := by simpa [sq] using pow_dvd_pow_of_dvd (Nat.gcd_dvd_left u w) 2
    have h2 : s ^ 2 ∣ u * v := by rw [huv]; exact pow_dvd_pow_of_dvd (Nat.gcd_dvd_right u w) 2
    have h3 : s ^ 2 ∣ Nat.gcd (u * u) (u * v) := Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at h3
  have ht2 : t ^ 2 ∣ v := by
    have h1 : t ^ 2 ∣ v * v := by simpa [sq] using pow_dvd_pow_of_dvd (Nat.gcd_dvd_left v w) 2
    have h2 : t ^ 2 ∣ v * u := by
      rw [mul_comm, huv]; exact pow_dvd_pow_of_dvd (Nat.gcd_dvd_right v w) 2
    have h3 : t ^ 2 ∣ Nat.gcd (v * v) (v * u) := Nat.dvd_gcd h1 h2
    rwa [Nat.gcd_mul_left, hcop.symm.gcd_eq_one, mul_one] at h3
  obtain ⟨a, ha⟩ := hs2
  obtain ⟨b, hb⟩ := ht2
  have hab : s ^ 2 * t ^ 2 * (a * b) = s ^ 2 * t ^ 2 * 1 := by
    calc s ^ 2 * t ^ 2 * (a * b) = (s ^ 2 * a) * (t ^ 2 * b) := by ring
      _ = u * v := by rw [← ha, ← hb]
      _ = w ^ 2 := huv
      _ = (s * t) ^ 2 := by rw [hst_eq]
      _ = s ^ 2 * t ^ 2 * 1 := by ring
  have hst_pos : 0 < s ^ 2 * t ^ 2 := by
    have : 0 < u * v := Nat.mul_pos hu hv
    rw [huv, ← hst_eq] at this
    nlinarith
  have hab1 : a * b = 1 := Nat.mul_left_cancel hst_pos hab
  obtain ⟨ha1, hb1⟩ := mul_eq_one.mp hab1
  rw [ha1, mul_one] at ha
  rw [hb1, mul_one] at hb
  have hs0 : 0 < s := by nlinarith
  have ht0 : 0 < t := by nlinarith
  exact ⟨s, t, hs0, ht0, hst_cop, ha, hb, hst_eq.symm⟩

private lemma exists_param_of_sq_add_three_mul_sq_eq_sq {x y z : ℕ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (heq : x ^ 2 + 3 * y ^ 2 = z ^ 2) :
    ∃ k' s t : ℕ, 0 < k' ∧ 0 < s ∧ 0 < t ∧ Nat.Coprime s t ∧
      y = k' * s * t ∧ 2 * z = k' * (s ^ 2 + 3 * t ^ 2) ∧
      (¬ (Even s ↔ Even t) → Even k') := by
  let d := Nat.gcd x y
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left y hx
  obtain ⟨x₀, hx₀⟩ : d ∣ x := Nat.gcd_dvd_left x y
  obtain ⟨y₀, hy₀⟩ : d ∣ y := Nat.gcd_dvd_right x y
  have hd_z : d ∣ z := by
    have hdz2 : d ^ 2 ∣ z ^ 2 := ⟨x₀ ^ 2 + 3 * y₀ ^ 2, by rw [← heq, hx₀, hy₀]; ring⟩
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp hdz2
  obtain ⟨z₀, hz₀⟩ := hd_z
  have hcop_xy : Nat.Coprime x₀ y₀ := by
    have h := Nat.gcd_mul_left d x₀ y₀
    rw [← hx₀, ← hy₀] at h
    exact Nat.mul_left_cancel hd_pos (by linarith : d * Nat.gcd x₀ y₀ = d * 1)
  have hx₀0 : 0 < x₀ := by nlinarith
  have hy₀0 : 0 < y₀ := by nlinarith
  have hz₀0 : 0 < z₀ := by nlinarith
  have heq₀ : x₀ ^ 2 + 3 * y₀ ^ 2 = z₀ ^ 2 := by
    apply Nat.mul_left_cancel (pow_pos hd_pos 2)
    have h : d ^ 2 * (x₀ ^ 2 + 3 * y₀ ^ 2) = d ^ 2 * z₀ ^ 2 := by
      calc d ^ 2 * (x₀ ^ 2 + 3 * y₀ ^ 2) = (d * x₀) ^ 2 + 3 * (d * y₀) ^ 2 := by ring
        _ = x ^ 2 + 3 * y ^ 2 := by rw [← hx₀, ← hy₀]
        _ = z ^ 2 := heq
        _ = (d * z₀) ^ 2 := by rw [hz₀]
        _ = d ^ 2 * z₀ ^ 2 := by ring
    exact h
  have hxz_lt : x₀ < z₀ := by nlinarith
  have hcop_xz : Nat.Coprime x₀ z₀ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpx : p ∣ x₀ := hpd.trans (Nat.gcd_dvd_left x₀ z₀)
    have hpz : p ∣ z₀ := hpd.trans (Nat.gcd_dvd_right x₀ z₀)
    obtain ⟨a, ha⟩ := hpx
    obtain ⟨b, hb⟩ := hpz
    have hab_lt : a < b := Nat.lt_of_mul_lt_mul_left (by omega : p * a < p * b)
    have hab_sq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab_lt.le 2
    have hp3y : p ∣ 3 * y₀ ^ 2 := by
      have : 3 * y₀ ^ 2 = p * (p * b ^ 2 - p * a ^ 2) := by
        zify [Nat.mul_le_mul_left p hab_sq]
        have : (x₀ : ℤ) ^ 2 + 3 * (y₀ : ℤ) ^ 2 = (z₀ : ℤ) ^ 2 := by exact_mod_cast heq₀
        have haZ : (x₀ : ℤ) = (p : ℤ) * (a : ℤ) := by exact_mod_cast ha
        have hbZ : (z₀ : ℤ) = (p : ℤ) * (b : ℤ) := by exact_mod_cast hb
        rw [haZ, hbZ] at this; linarith
      exact ⟨p * b ^ 2 - p * a ^ 2, this⟩
    rcases hp.dvd_mul.mp hp3y with hp3 | hpy2
    · have hp_eq3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hp3
      subst hp_eq3
      have h3y2 : 3 ∣ y₀ ^ 2 := by
        have h9 : 3 * y₀ ^ 2 = 9 * (b ^ 2 - a ^ 2) := by
          zify [hab_sq]
          have : (x₀ : ℤ) ^ 2 + 3 * (y₀ : ℤ) ^ 2 = (z₀ : ℤ) ^ 2 := by exact_mod_cast heq₀
          have haZ : (x₀ : ℤ) = 3 * (a : ℤ) := by exact_mod_cast ha
          have hbZ : (z₀ : ℤ) = 3 * (b : ℤ) := by exact_mod_cast hb
          rw [haZ, hbZ] at this; linarith
        exact ⟨b ^ 2 - a ^ 2, by linarith⟩
      exact hp.not_dvd_one
        (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd ⟨a, ha⟩ (Nat.prime_three.dvd_of_dvd_pow h3y2))
    · exact hp.not_dvd_one (hcop_xy.gcd_eq_one ▸ Nat.dvd_gcd ⟨a, ha⟩ (hp.dvd_of_dvd_pow hpy2))
  have hfac : (z₀ - x₀) * (z₀ + x₀) = 3 * y₀ ^ 2 := by
    have heq₀Z : (x₀ : ℤ) ^ 2 + 3 * (y₀ : ℤ) ^ 2 = (z₀ : ℤ) ^ 2 := by exact_mod_cast heq₀
    zify [hxz_lt.le]; linarith
  have hg_dvd2 : Nat.gcd (z₀ - x₀) (z₀ + x₀) ∣ 2 := by
    have h1 : Nat.gcd (z₀ - x₀) (z₀ + x₀) ∣ 2 * z₀ := by
      have hsum : (z₀ - x₀) + (z₀ + x₀) = 2 * z₀ := by omega
      rw [← hsum]; exact Nat.dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have h2 : Nat.gcd (z₀ - x₀) (z₀ + x₀) ∣ 2 * x₀ := by
      have hdiff : (z₀ + x₀) - (z₀ - x₀) = 2 * x₀ := by omega
      rw [← hdiff]; exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    have h3 := Nat.dvd_gcd h2 h1
    rwa [Nat.gcd_mul_left, hcop_xz.gcd_eq_one, mul_one] at h3
  have hg_cases : Nat.gcd (z₀ - x₀) (z₀ + x₀) = 1 ∨ Nat.gcd (z₀ - x₀) (z₀ + x₀) = 2 := by
    have hpos : 0 < Nat.gcd (z₀ - x₀) (z₀ + x₀) := Nat.gcd_pos_of_pos_left _ (by omega)
    have hle : Nat.gcd (z₀ - x₀) (z₀ + x₀) ≤ 2 := Nat.le_of_dvd (by norm_num) hg_dvd2
    omega
  rcases hg_cases with hg1 | hg2
  · have hcop_pm : Nat.Coprime (z₀ - x₀) (z₀ + x₀) := hg1
    have hodd_m : Odd (z₀ - x₀) := by
      rw [← Nat.not_even_iff_odd]; intro hev
      have hev2 : Even (z₀ + x₀) := by
        obtain ⟨k, hk⟩ := hev; exact ⟨k + x₀, by omega⟩
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
        (even_iff_two_dvd.mp hev) (even_iff_two_dvd.mp hev2) hcop_pm
    have hodd_p : Odd (z₀ + x₀) := by
      obtain ⟨k, hk⟩ := hodd_m; exact ⟨k + x₀, by omega⟩
    have h3dvd : 3 ∣ (z₀ - x₀) * (z₀ + x₀) := ⟨y₀ ^ 2, hfac⟩
    rcases Nat.prime_three.dvd_mul.mp h3dvd with h3m | h3p
    · obtain ⟨u, hu⟩ := h3m
      have huv : u * (z₀ + x₀) = y₀ ^ 2 := by rw [hu] at hfac; linarith
      have hcop_uv : Nat.Coprime u (z₀ + x₀) := hcop_pm.coprime_dvd_left ⟨3, by rw [hu, mul_comm]⟩
      obtain ⟨t, s, ht0, hs0, hts_cop, rfl, hs_eq, hy_eq⟩ :=
        coprime_mul_eq_sq (by omega) (by omega) hcop_uv huv
      refine ⟨d, s, t, hd_pos, hs0, ht0, hts_cop.symm, ?_, ?_, ?_⟩
      · rw [hy₀, hy_eq]; ring
      · have hz2 : 2 * z₀ = s ^ 2 + 3 * t ^ 2 := by omega
        calc 2 * z = d * (2 * z₀) := by rw [hz₀]; ring
          _ = d * (s ^ 2 + 3 * t ^ 2) := by rw [hz2]
      · intro hdiff; exfalso; apply hdiff
        have hs_odd : Odd s := by
          rw [← Nat.not_even_iff_odd]; intro hs_ev
          exact (Nat.not_even_iff_odd.mpr hodd_p) (hs_eq ▸ hs_ev.pow_of_ne_zero two_ne_zero)
        have ht_odd : Odd t := by
          rw [← Nat.not_even_iff_odd]; intro ht_ev
          have : Even (3 * t ^ 2) := (ht_ev.pow_of_ne_zero two_ne_zero).mul_left 3
          exact (Nat.not_even_iff_odd.mpr hodd_m) (hu ▸ this)
        simp [Nat.not_even_iff_odd.mpr hs_odd, Nat.not_even_iff_odd.mpr ht_odd]
    · obtain ⟨v, hv⟩ := h3p
      have huv : (z₀ - x₀) * v = y₀ ^ 2 := by rw [hv] at hfac; linarith
      have hcop_uv : Nat.Coprime (z₀ - x₀) v := hcop_pm.coprime_dvd_right ⟨3, by rw [hv, mul_comm]⟩
      obtain ⟨s, t, hs0, ht0, hst_cop, hs_eq, rfl, hy_eq⟩ :=
        coprime_mul_eq_sq (by omega) (by omega) hcop_uv huv
      refine ⟨d, s, t, hd_pos, hs0, ht0, hst_cop, ?_, ?_, ?_⟩
      · rw [hy₀, hy_eq]; ring
      · have hz2 : 2 * z₀ = s ^ 2 + 3 * t ^ 2 := by omega
        calc 2 * z = d * (2 * z₀) := by rw [hz₀]; ring
          _ = d * (s ^ 2 + 3 * t ^ 2) := by rw [hz2]
      · intro hdiff; exfalso; apply hdiff
        have hs_odd : Odd s := by
          rw [← Nat.not_even_iff_odd]; intro hs_ev
          exact (Nat.not_even_iff_odd.mpr hodd_m) (hs_eq ▸ hs_ev.pow_of_ne_zero two_ne_zero)
        have ht_odd : Odd t := by
          rw [← Nat.not_even_iff_odd]; intro ht_ev
          have : Even (3 * t ^ 2) := (ht_ev.pow_of_ne_zero two_ne_zero).mul_left 3
          exact (Nat.not_even_iff_odd.mpr hodd_p) (hv ▸ this)
        simp [Nat.not_even_iff_odd.mpr hs_odd, Nat.not_even_iff_odd.mpr ht_odd]
  · obtain ⟨a, ha⟩ : 2 ∣ z₀ - x₀ := hg2 ▸ Nat.gcd_dvd_left _ _
    obtain ⟨b, hb⟩ : 2 ∣ z₀ + x₀ := hg2 ▸ Nat.gcd_dvd_right _ _
    have hcop_ab : Nat.Coprime a b := by
      have h := Nat.gcd_mul_left 2 a b
      rw [← ha, ← hb, hg2] at h
      omega
    have h2y₀ : 2 ∣ y₀ := by
      have h4 : 2 ∣ 3 * y₀ ^ 2 := ⟨2 * a * b, by rw [← hfac, ha, hb]; ring⟩
      exact Nat.prime_two.dvd_of_dvd_pow ((Nat.prime_two.dvd_mul.mp h4).resolve_left (by decide))
    obtain ⟨y₁, hy₁⟩ := h2y₀
    have hab_eq : a * b = 3 * y₁ ^ 2 := by rw [ha, hb, hy₁] at hfac; linarith
    have h3dvd : 3 ∣ a * b := ⟨y₁ ^ 2, hab_eq⟩
    rcases Nat.prime_three.dvd_mul.mp h3dvd with h3a | h3b
    · obtain ⟨u, hu⟩ := h3a
      have huv : u * b = y₁ ^ 2 := by rw [hu] at hab_eq; linarith
      have hcop_uv : Nat.Coprime u b := hcop_ab.coprime_dvd_left ⟨3, by rw [hu, mul_comm]⟩
      obtain ⟨t, s, ht0, hs0, hts_cop, rfl, hs_eq, hy_eq⟩ :=
        coprime_mul_eq_sq (by omega) (by omega) hcop_uv huv
      refine ⟨2 * d, s, t, by omega, hs0, ht0, hts_cop.symm, ?_, ?_, fun _ ↦ ⟨d, by ring⟩⟩
      · rw [hy₀, hy₁, hy_eq]; ring
      · have hz2 : z₀ = s ^ 2 + 3 * t ^ 2 := by omega
        rw [hz₀, hz2]; ring
    · obtain ⟨v, hv⟩ := h3b
      have huv : a * v = y₁ ^ 2 := by rw [hv] at hab_eq; linarith
      have hcop_uv : Nat.Coprime a v := hcop_ab.coprime_dvd_right ⟨3, by rw [hv, mul_comm]⟩
      obtain ⟨s, t, hs0, ht0, hst_cop, hs_eq, rfl, hy_eq⟩ :=
        coprime_mul_eq_sq (by omega) (by omega) hcop_uv huv
      refine ⟨2 * d, s, t, by omega, hs0, ht0, hst_cop, ?_, ?_, fun _ ↦ ⟨d, by ring⟩⟩
      · rw [hy₀, hy₁, hy_eq]; ring
      · have hz2 : z₀ = s ^ 2 + 3 * t ^ 2 := by omega
        rw [hz₀, hz2]; ring

end Helpers

/-! ### Proof of Theorem `\label{T:345}` and Remark `\label{R:sdiv3}` -/

section ClassificationTheorem

/-- Vieta product relation `a * b = 2 * (s ^ 2 + 3 * t ^ 2)` for `(a, b) = (2 * q, 2 * r)`
generated by `(s, t)` via `s ^ 2 + 3 * t ^ 2 + 2 * q ^ 2 = 6 * s * t * q` and
`r = 3 * s * t - q`. -/
theorem ab_mul_eq_of_mem_mathcalT {a b q r s t : ℕ}
    (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    a * b = 2 * (s ^ 2 + 3 * t ^ 2) := by
  zify; rw [ha, hb]; push_cast; linear_combination -2 * heq + 4 * (q : ℤ) * hr

/-- Vieta sum relation `a + b = 6 * s * t` for `(a, b) = (2 * q, 2 * r)` with
`r = 3 * s * t - q`. -/
theorem ab_add_eq_of_mem_mathcalT {a b q r s t : ℕ}
    (ha : a = 2 * q) (hb : b = 2 * r)
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    a + b = 6 * s * t := by
  zify; rw [ha, hb]; push_cast; linear_combination 2 * hr

/-- Forward direction of Theorem `\label{T:345}` (`\eqref{E:added}`): every `(a, b) ∈ mathcalTParam`
belongs to `mathcalT`. -/
private theorem mem_mathcalT_of_mem_mathcalTParam {p : ℕ × ℕ} (hp : p ∈ mathcalTParam) :
    p ∈ mathcalT := by
  rw [mem_mathcalTParam_iff] at hp
  obtain ⟨q, r, rfl, ⟨s, t⟩, ⟨hs0, ht0, hsOdd, htOdd, _, heq_q, hqr_le, hr_eq⟩, _⟩ := hp
  dsimp only at hs0 ht0 hsOdd htOdd heq_q hr_eq
  have hq0 : 0 < q := by
    have hsZ : (0 : ℤ) < s := by exact_mod_cast hs0
    have htZ : (0 : ℤ) < t := by exact_mod_cast ht0
    have hqZ : (0 : ℤ) < q := by nlinarith
    exact_mod_cast hqZ
  have hqr_lt : q < r := Nat.lt_of_le_of_ne hqr_le fun h ↦ by
    subst h
    exact (Nat.not_even_iff_odd.mpr (((by decide : Odd 3).mul hsOdd).mul htOdd))
      ⟨q, by zify; linarith⟩
  rw [mem_mathcalT_iff]
  refine ⟨by omega, by omega, ⟨6 * ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2), ?_⟩⟩
  have hmul : (2 * (q : ℤ)) * (2 * (r : ℤ)) = 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) := by
    linear_combination -2 * heq_q + 4 * (q : ℤ) * hr_eq
  have hadd : (2 * (q : ℤ)) + (2 * (r : ℤ)) = 6 * (s : ℤ) * (t : ℤ) := by
    linear_combination 2 * hr_eq
  calc 9 * (2 * (q : ℤ)) ^ 2 * (2 * (r : ℤ)) ^ 2 - 12 * ((2 * (q : ℤ)) + (2 * (r : ℤ))) ^ 2
    _ = 9 * ((2 * (q : ℤ)) * (2 * (r : ℤ))) ^ 2 - 12 * ((2 * (q : ℤ)) + (2 * (r : ℤ))) ^ 2 := by
        ring
    _ = (6 * ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2)) * (6 * ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2)) := by
        rw [hmul, hadd]; ring

private lemma coprime_qr_of_r2_pair {q r s t : ℕ}
    (hsOdd : Odd s) (htOdd : Odd t) (hstCop : Nat.Coprime s t)
    (hmul : (2 * q) * (2 * r) = 2 * (s ^ 2 + 3 * t ^ 2))
    (hadd : 2 * q + 2 * r = 6 * s * t) :
    Nat.Coprime q r := by
  by_contra hnc
  obtain ⟨p, hp, hpq, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
  by_cases hp2 : p = 2
  · subst hp2
    obtain ⟨m₄, hm₄⟩ : 4 ∣ 2 * q + 2 * r := by omega
    have h3st : 3 * s * t = 2 * m₄ := by linarith
    exact (Nat.not_even_iff_odd.mpr (((by decide : Odd 3).mul hsOdd).mul htOdd)) ⟨m₄, by omega⟩
  have hp_not2 : ¬ p ∣ 2 := fun h ↦ hp2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp h).symm
  have hp2_sum : p ^ 2 ∣ s ^ 2 + 3 * t ^ 2 := by
    have hp2_mul : p ^ 2 ∣ 2 * (s ^ 2 + 3 * t ^ 2) := by
      rw [← hmul]; obtain ⟨q₁, rfl⟩ := hpq; obtain ⟨r₁, rfl⟩ := hpr; exact ⟨4 * q₁ * r₁, by ring⟩
    exact ((hp.coprime_iff_not_dvd.mpr hp_not2).pow_left 2).dvd_of_dvd_mul_left hp2_mul
  have hp_sum : p ∣ s ^ 2 + 3 * t ^ 2 := dvd_trans (dvd_pow_self p two_ne_zero) hp2_sum
  have hp_prod : p ∣ 3 * s * t := by
    have h6 : 2 * (3 * s * t) = 2 * (q + r) := by linear_combination -hadd
    exact (hp.dvd_mul.mp (h6 ▸ dvd_mul_of_dvd_right (dvd_add hpq hpr) 2)).resolve_left hp_not2
  have hnot_t : ¬ p ∣ t := fun hpt ↦ by
    have hp_s2 : p ∣ s ^ 2 := by
      have : s ^ 2 = (s ^ 2 + 3 * t ^ 2) - 3 * t ^ 2 := by omega
      rw [this]; exact Nat.dvd_sub hp_sum (dvd_mul_of_dvd_right (dvd_pow hpt two_ne_zero) 3)
    exact hp.not_dvd_one (hstCop ▸ Nat.dvd_gcd (hp.dvd_of_dvd_pow hp_s2) hpt)
  have hp_3s : p ∣ 3 * s := (hp.dvd_mul.mp hp_prod).resolve_right hnot_t
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_plus_sq : (p : ℤ) ∣ ((s : ℤ) + 3 * (t : ℤ)) ^ 2 := by
    have ⟨u, hu⟩ := hp_3s
    have huZ : (3 : ℤ) * (s : ℤ) = (p : ℤ) * (u : ℤ) := by exact_mod_cast hu
    have hid : ((s : ℤ) + 3 * (t : ℤ)) ^ 2 =
        ((s ^ 2 + 3 * t ^ 2 : ℕ) : ℤ) + 2 * (p : ℤ) * (u : ℤ) * (t : ℤ) + 6 * (t : ℤ) ^ 2 := by
      push_cast; linear_combination 2 * (t : ℤ) * huZ
    rcases hp.dvd_mul.mp hp_3s with hp3 | hps
    · have hp3_eq : p = 3 := ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hp3).symm
      subst hp3_eq; rw [hid]
      exact dvd_add (dvd_add (Int.natCast_dvd_natCast.mpr hp_sum)
        ⟨2 * (u : ℤ) * (t : ℤ), by ring⟩) ⟨2 * (t : ℤ) ^ 2, by ring⟩
    · exfalso
      have hp_3t2 : p ∣ 3 * t ^ 2 := by
        have : 3 * t ^ 2 = (s ^ 2 + 3 * t ^ 2) - s ^ 2 := by omega
        rw [this]; exact Nat.dvd_sub hp_sum (dvd_pow hps two_ne_zero)
      rcases hp.dvd_mul.mp hp_3t2 with hp3 | hpt2
      · have hp3_eq : p = 3 := ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp hp3).symm
        subst hp3_eq; have h9_s2 : 9 ∣ s ^ 2 := pow_dvd_pow_of_dvd hps 2
        exact hnot_t (Nat.prime_three.dvd_of_dvd_pow (by omega : 3 ∣ t ^ 2))
      · exact hnot_t (hp.dvd_of_dvd_pow hpt2)
  have hp_plus : (p : ℤ) ∣ (s : ℤ) + 3 * (t : ℤ) := hp_int.dvd_of_dvd_pow hp_plus_sq
  have hp_minus : (p : ℤ) ∣ (s : ℤ) - 3 * (t : ℤ) := hp_int.dvd_of_dvd_pow (by
    have hid : ((s : ℤ) - 3 * (t : ℤ)) ^ 2 =
        ((s : ℤ) + 3 * (t : ℤ)) ^ 2 - 4 * ((3 * s * t : ℕ) : ℤ) := by push_cast; ring
    rw [hid]
    exact dvd_sub hp_plus_sq (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_prod) 4))
  have hps : p ∣ s := (hp.dvd_mul.mp (by
    have hZ : (p : ℤ) ∣ 2 * (s : ℤ) := by
      have hid : 2 * (s : ℤ) = ((s : ℤ) + 3 * (t : ℤ)) + ((s : ℤ) - 3 * (t : ℤ)) := by ring
      rw [hid]; exact dvd_add hp_plus hp_minus
    exact_mod_cast hZ : p ∣ 2 * s)).resolve_left hp_not2
  have hp_3t : p ∣ 3 * t := (hp.dvd_mul.mp (by
    have hZ : (p : ℤ) ∣ 2 * (3 * (t : ℤ)) := by
      have hid : 2 * (3 * (t : ℤ)) = ((s : ℤ) + 3 * (t : ℤ)) - ((s : ℤ) - 3 * (t : ℤ)) := by ring
      rw [hid]; exact dvd_sub hp_plus hp_minus
    exact_mod_cast hZ : p ∣ 2 * (3 * t))).resolve_left hp_not2
  have hp3 : p = 3 := ((Nat.prime_three.dvd_iff_eq hp.ne_one).mp
    ((hp.dvd_mul.mp hp_3t).resolve_right hnot_t)).symm
  subst hp3; have h9_s2 : 9 ∣ s ^ 2 := pow_dvd_pow_of_dvd hps 2
  exact hnot_t (Nat.prime_three.dvd_of_dvd_pow (by omega : 3 ∣ t ^ 2))

private lemma unique_st_of_r2_pair {q r s t s' t' : ℕ}
    (hs0 : 0 < s) (hs'0 : 0 < s') (ht0 : 0 < t)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ))
    (heq' : (s' : ℤ) ^ 2 + 3 * (t' : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s' : ℤ) * (t' : ℤ) * (q : ℤ))
    (hr' : (r : ℤ) = 3 * (s' : ℤ) * (t' : ℤ) - (q : ℤ)) :
    (s', t') = (s, t) := by
  have hst_eq : (s' : ℤ) * (t' : ℤ) = (s : ℤ) * (t : ℤ) := by
    have h3 : 3 * ((s' : ℤ) * (t' : ℤ)) = 3 * ((s : ℤ) * (t : ℤ)) := by linear_combination -hr' + hr
    linarith
  have hsum_eq : (s' : ℤ) ^ 2 + 3 * (t' : ℤ) ^ 2 = (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 := by
    linear_combination heq' - heq + 6 * (q : ℤ) * hst_eq
  have hfac : ((s' : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((s' : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2) = 0 := by
    calc ((s' : ℤ) ^ 2 - (s : ℤ) ^ 2) * ((s' : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2)
      _ = (s' : ℤ) ^ 2 * ((s' : ℤ) ^ 2 + 3 * (t' : ℤ) ^ 2 - ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2)) -
            3 * ((s' : ℤ) * (t' : ℤ) - (s : ℤ) * (t : ℤ)) *
              ((s' : ℤ) * (t' : ℤ) + (s : ℤ) * (t : ℤ)) := by ring
      _ = 0 := by rw [hsum_eq, hst_eq]; ring
  rcases mul_eq_zero.mp hfac with hs_sq | h3t_sq
  · have hdiff : ((s' : ℤ) - (s : ℤ)) * ((s' : ℤ) + (s : ℤ)) = 0 := by linear_combination hs_sq
    rcases mul_eq_zero.mp hdiff with hsub | hadd
    · have hs_eq : s' = s := by exact_mod_cast sub_eq_zero.mp hsub
      subst hs_eq
      exact Prod.ext rfl (by exact_mod_cast mul_left_cancel₀ (by positivity : (s' : ℤ) ≠ 0) hst_eq)
    · exfalso; linarith [show (0 : ℤ) < s' by positivity, show (0 : ℤ) < s by positivity]
  · exact False.elim (s_sq_ne_three_mul_t_sq_int (s' : ℤ) (by positivity) (sub_eq_zero.mp h3t_sq))

/-- Backward direction of Theorem `\label{T:345}`: every `(a, b) ∈ mathcalT` belongs to
`mathcalTParam` with coprime `(q, r)` and `¬ 3 ∣ a * b`. -/
private theorem mem_mathcalTParam_and_coprime_of_mem_mathcalT {a b : ℕ}
    (h : (a, b) ∈ mathcalT) :
    (a, b) ∈ mathcalTParam ∧
      ∃ q r : ℕ, a = 2 * q ∧ b = 2 * r ∧ 0 < q ∧ q < r ∧ Nat.Coprime q r ∧ ¬ 3 ∣ a * b := by
  rw [mem_mathcalT_iff] at h
  obtain ⟨ha0, hab, w, hw_eq⟩ := h
  obtain ⟨w₁, rfl⟩ := Int.prime_three.dvd_of_dvd_pow
    (⟨3 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 4 * ((a : ℤ) + b) ^ 2, by linear_combination -hw_eq⟩ :
      (3 : ℤ) ∣ w ^ 2)
  have h3_ab : 3 ∣ a + b := by
    have h9 : 3 * (3 * ((a : ℤ) ^ 2 * (b : ℤ) ^ 2 - w₁ ^ 2)) = 3 * (4 * ((a : ℤ) + b) ^ 2) := by
      linear_combination hw_eq
    have h4 : (3 : ℤ) ∣ 4 * ((a : ℤ) + b) ^ 2 :=
      ⟨(a : ℤ) ^ 2 * (b : ℤ) ^ 2 - w₁ ^ 2, by linarith⟩
    exact_mod_cast Int.prime_three.dvd_of_dvd_pow
      ((Int.prime_three.dvd_mul.mp h4).resolve_left (by decide))
  obtain ⟨c, hc_eq⟩ := h3_ab
  have hc0 : 0 < c := by omega
  let x : ℕ := w₁.natAbs
  let y : ℕ := 2 * c
  let z : ℕ := a * b
  have hxyz : x ^ 2 + 3 * y ^ 2 = z ^ 2 := by
    zify; have hc_eqZ : (a : ℤ) + (b : ℤ) = 3 * (c : ℤ) := by exact_mod_cast hc_eq
    dsimp only [x, y, z]; push_cast; rw [sq_abs]; rw [hc_eqZ] at hw_eq; linarith
  have hx0 : 0 < x := by
    by_contra hx_zero; have : x = 0 := by omega
    rw [this, zero_pow two_ne_zero, zero_add] at hxyz
    exact s_sq_ne_three_mul_t_sq z (by omega) hxyz.symm
  obtain ⟨k', s, t, hk'0, hs0, ht0, hstCop, hy_eq, h2z_eq, hpar⟩ :=
    exists_param_of_sq_add_three_mul_sq_eq_sq hx0 (by omega)
      (Nat.mul_pos ha0 (by omega)) hxyz
  have hk'_even : Even k' := by
    by_cases hdiff : ¬ (Even s ↔ Even t)
    · exact hpar hdiff
    · push Not at hdiff
      have hs_odd : Odd s := by
        rw [← Nat.not_even_iff_odd]; intro hs_ev
        exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2)
          (even_iff_two_dvd.mp hs_ev) (even_iff_two_dvd.mp (hdiff.mp hs_ev)) hstCop
      have ht_odd : Odd t := by
        rw [← Nat.not_even_iff_odd]
        exact fun ht_ev ↦ (Nat.not_even_iff_odd.mpr hs_odd) (hdiff.mpr ht_ev)
      have hev_prod : Even (k' * (s * t)) := ⟨c, by dsimp [y] at hy_eq; linarith⟩
      exact (Nat.even_mul.mp hev_prod).resolve_right
        (Nat.not_even_iff_odd.mpr (hs_odd.mul ht_odd))
  obtain ⟨k, hk'_eq⟩ := hk'_even
  have hab_mul_k : a * b = k * (s ^ 2 + 3 * t ^ 2) := by
    dsimp [z] at h2z_eq; rw [hk'_eq] at h2z_eq; linarith
  have hab_add_k : a + b = 3 * k * s * t := by
    dsimp [y] at hy_eq; rw [hk'_eq] at hy_eq; linarith
  have hxb2 : k * s ^ 2 + 3 * k * t ^ 2 + a ^ 2 = 3 * k * a * s * t := by
    calc k * s ^ 2 + 3 * k * t ^ 2 + a ^ 2 = k * (s ^ 2 + 3 * t ^ 2) + a ^ 2 := by ring
      _ = a * (a + b) := by rw [← hab_mul_k]; ring
      _ = 3 * k * a * s * t := by rw [hab_add_k]; ring
  obtain ⟨f, g, hf0, hg0, hsf_f, hk_fac⟩ := exists_squarefree_mul_sq (by omega : 0 < k)
  obtain ⟨α, ha_fac⟩ : f ∣ a := squarefree_dvd_of_dvd_sq hsf_f
    ((Nat.dvd_add_right (dvd_mul_right f _)).mp (by
      have : f * (g ^ 2 * s ^ 2 + 3 * g ^ 2 * t ^ 2) + a ^ 2 = f * (3 * g ^ 2 * a * s * t) := by
        rw [hk_fac] at hxb2; linarith
      rw [this]; exact dvd_mul_right f _))
  have hxb3 : g ^ 2 * s ^ 2 + 3 * g ^ 2 * t ^ 2 + f * α ^ 2 = 3 * f * g ^ 2 * s * t * α := by
    apply Nat.mul_left_cancel hf0; rw [hk_fac, ha_fac] at hxb2; linarith
  obtain ⟨q, hα_fac⟩ : g ∣ α := squarefree_dvd_of_sq_dvd_mul_sq hsf_f
    ((Nat.dvd_add_right (dvd_mul_right (g ^ 2) _)).mp (by
      have : g ^ 2 * (s ^ 2 + 3 * t ^ 2) + f * α ^ 2 = g ^ 2 * (3 * f * s * t * α) := by linarith
      rw [this]; exact dvd_mul_right (g ^ 2) _))
  have hq0 : 0 < q := by
    by_contra h0; have hq_z : q = 0 := by omega
    rw [hq_z, mul_zero] at hα_fac; rw [hα_fac, mul_zero] at ha_fac; omega
  have hxb4Z : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + (f : ℤ) * (q : ℤ) ^ 2 =
      3 * (f : ℤ) * (g : ℤ) * (s : ℤ) * (t : ℤ) * (q : ℤ) := by
    have hxb4 : s ^ 2 + 3 * t ^ 2 + f * q ^ 2 = 3 * f * g * s * t * q := by
      apply Nat.mul_left_cancel (pow_pos hg0 2); rw [hα_fac] at hxb3; linarith
    exact_mod_cast hxb4
  obtain ⟨rfl, rfl⟩ := rosenberger_elim_r2 hf0 hg0 hs0 ht0 hq0 hsf_f hxb4Z
  have hk2 : k = 2 := by simpa using hk_fac
  have ha_eq : a = 2 * q := by simpa [ha_fac] using hα_fac
  have hab_add6 : 2 * q + b = 6 * s * t := by rw [← ha_eq, hab_add_k, hk2]
  have hq_le_3st : q ≤ 3 * s * t := by
    have : 2 * q ≤ 2 * (3 * s * t) := by linarith [show 6 * s * t = 2 * (3 * s * t) by ring]
    omega
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = 3 * s * t - q := ⟨3 * s * t - q, rfl⟩
  have hb_eq : b = 2 * r := by zify [hq_le_3st] at hr_def ⊢; linarith
  have hr_eqZ : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ) := by
    zify [hq_le_3st] at hr_def; linarith
  have heq_q : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ) := by linear_combination hxb4Z
  have hr2_mem : ((s : ℤ), (t : ℤ), (q : ℤ)) ∈ Rosenberger.r2Solutions := by
    rw [Rosenberger.mem_r2Solutions_iff, Rosenberger.mem_r2Surface_iff]
    exact ⟨by positivity, by positivity, by positivity,
      Int.isCoprime_iff_nat_coprime.mpr hstCop, heq_q⟩
  obtain ⟨⟨us, hus⟩, ⟨ut, hut⟩⟩ := Rosenberger.odd_fst_and_snd_of_mem_r2Solutions hr2_mem
  dsimp only at hus hut
  obtain ⟨us_n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ us)
  obtain ⟨ut_n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ ut)
  have hsOdd : Odd s := ⟨us_n, by exact_mod_cast hus⟩
  have htOdd : Odd t := ⟨ut_n, by exact_mod_cast hut⟩
  have hqr_lt : q < r := by omega
  have hqr_cop : Nat.Coprime q r :=
    coprime_qr_of_r2_pair hsOdd htOdd hstCop (by rw [← ha_eq, ← hb_eq, hab_mul_k, hk2])
      (by rw [← hb_eq]; exact hab_add6)
  have hnot3 : ¬ 3 ∣ a * b := by
    intro h3ab
    have h3sum : 3 ∣ a + b := ⟨2 * s * t, by linarith⟩
    have h3a : 3 ∣ a := (Nat.prime_three.dvd_mul.mp h3ab).elim id
      (fun h3b ↦ (Nat.dvd_add_left h3b).mp h3sum)
    have h3b : 3 ∣ b := (Nat.prime_three.dvd_mul.mp h3ab).elim
      (fun h3a' ↦ (Nat.dvd_add_right h3a').mp h3sum) id
    exact Nat.prime_three.not_dvd_one (hqr_cop ▸ Nat.dvd_gcd
      ((Nat.prime_three.dvd_mul.mp (ha_eq ▸ h3a)).resolve_left (by decide))
      ((Nat.prime_three.dvd_mul.mp (hb_eq ▸ h3b)).resolve_left (by decide)))
  refine ⟨?_, q, r, ha_eq, hb_eq, hq0, hqr_lt, hqr_cop, hnot3⟩
  rw [mem_mathcalTParam_iff]
  refine ⟨q, r, Prod.ext ha_eq hb_eq, (s, t),
    ⟨hs0, ht0, hsOdd, htOdd, hstCop, heq_q, hqr_lt.le, hr_eqZ⟩, ?_⟩
  rintro ⟨s', t'⟩ ⟨hs'0, _, _, _, _, heq', _, hr'⟩
  exact unique_st_of_r2_pair hs0 hs'0 ht0 heq_q hr_eqZ heq' hr'

/-- **Theorem `\label{T:345}`.** The set $\mathcal{T}$ of ordered pairs $(a, b)$ of positive
integers $a < b$ for which $9a^2b^2 - 12(a + b)^2$ is a square coincides with the parametric
set `mathcalTParam`. -/
theorem mathcalT_eq_mathcalTParam : mathcalT = mathcalTParam :=
  Set.Subset.antisymm (fun _ h ↦ (mem_mathcalTParam_and_coprime_of_mem_mathcalT h).1)
    (fun _ h ↦ mem_mathcalT_of_mem_mathcalTParam h)

/-- Full structural extraction of Theorem `\label{T:345}` for any `(a, b) ∈ mathcalT`. -/
theorem existsUnique_st_of_mem_mathcalT {a b : ℕ} (h : (a, b) ∈ mathcalT) :
    ∃ q r : ℕ, a = 2 * q ∧ b = 2 * r ∧ 0 < q ∧ q < r ∧ Nat.Coprime q r ∧ ¬ 3 ∣ a * b ∧
      ∃! st : ℕ × ℕ, 0 < st.1 ∧ 0 < st.2 ∧ Odd st.1 ∧ Odd st.2 ∧ Nat.Coprime st.1 st.2 ∧
        (st.1 : ℤ) ^ 2 + 3 * (st.2 : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
          6 * (st.1 : ℤ) * (st.2 : ℤ) * (q : ℤ) ∧
        q ≤ r ∧ (r : ℤ) = 3 * (st.1 : ℤ) * (st.2 : ℤ) - (q : ℤ) := by
  obtain ⟨hp, q, r, ha, hb, hq0, hqr, hcop, hnot3⟩ :=
    mem_mathcalTParam_and_coprime_of_mem_mathcalT h
  rw [mem_mathcalTParam_iff] at hp
  obtain ⟨q', r', hpair, huniq⟩ := hp
  simp only [Prod.mk.injEq] at hpair
  have hqq : q = q' := by omega
  have hrr : r = r' := by omega
  subst hqq hrr; exact ⟨q, r, ha, hb, hq0, hqr, hcop, hnot3, huniq⟩

/-- Every `(a, b) ∈ mathcalT` has both coordinates even. -/
theorem even_fst_and_snd_of_mem_mathcalT {a b : ℕ} (h : (a, b) ∈ mathcalT) :
    Even a ∧ Even b := by
  obtain ⟨q, r, ha, hb, _⟩ := existsUnique_st_of_mem_mathcalT h
  exact ⟨⟨q, by omega⟩, ⟨r, by omega⟩⟩

/-- For every `(a, b) ∈ mathcalT`, `3` does not divide `a * b`. -/
theorem not_three_dvd_mul_of_mem_mathcalT {a b : ℕ} (h : (a, b) ∈ mathcalT) : ¬ 3 ∣ a * b := by
  obtain ⟨_, _, _, _, _, _, _, hnot3, _⟩ := existsUnique_st_of_mem_mathcalT h
  exact hnot3

/-- **Remark `\label{R:sdiv3}` (direct `R2` form).** If `3 ∤ q` and
`s ^ 2 + 3 * t ^ 2 + 2 * q ^ 2 = 6 * s * t * q`, then `3 ∤ s` and `s ^ 2 % 3 = 1`. -/
theorem not_three_dvd_s_of_r2Eq {s t q : ℕ} (hq : ¬ 3 ∣ q)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ)) :
    ¬ 3 ∣ s ∧ s ^ 2 % 3 = 1 := by
  have hnot3s : ¬ 3 ∣ s := by
    rintro ⟨s₁, rfl⟩
    have h3q2 : (3 : ℤ) ∣ 2 * (q : ℤ) ^ 2 :=
      ⟨2 * (3 * (s₁ : ℤ)) * (t : ℤ) * (q : ℤ) - 3 * (s₁ : ℤ) ^ 2 - (t : ℤ) ^ 2, by
        push_cast at heq; linear_combination heq⟩
    have h3q2' : 3 ∣ 2 * q ^ 2 := by exact_mod_cast h3q2
    exact hq (Nat.prime_three.dvd_of_dvd_pow
      ((Nat.prime_three.dvd_mul.mp h3q2').resolve_left (by decide)))
  refine ⟨hnot3s, ?_⟩
  have hmod : s % 3 = 1 ∨ s % 3 = 2 := by omega
  rcases hmod with h1 | h2 <;> simp [sq, Nat.mul_mod, *]

/-- **Remark `\label{R:sdiv3}`.** For `(a, b) ∈ mathcalT` and its associated `(s, t)`, `3 ∤ s` and
`s ^ 2 % 3 = 1`. -/
theorem not_three_dvd_s_of_mem_mathcalT {a b q r s t : ℕ}
    (hab : (a, b) ∈ mathcalT) (ha : a = 2 * q)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (_hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    ¬ 3 ∣ s ∧ s ^ 2 % 3 = 1 :=
  not_three_dvd_s_of_r2Eq (fun h3q ↦ not_three_dvd_mul_of_mem_mathcalT hab
    (ha ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3q 2) b)) heq

end ClassificationTheorem

/-! ### Discriminant, Sign Invariant $\sigma(a, b)$, and Lemma `\label{L:sigma}` -/

section SignInvariant

/-- The ELEP discriminant $\Delta(a, b) = 9a^2b^2 - 12(a + b)^2$. -/
def discriminant (a b : ℕ) : ℤ :=
  9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + b) ^ 2

/-- Definitional unfolding of `discriminant`. -/
theorem discriminant_def (a b : ℕ) :
    discriminant a b = 9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + b) ^ 2 := rfl

/-- The non-negative integer square root $\sqrt{9a^2b^2 - 12(a + b)^2}$. -/
def sqrtDisc (a b : ℕ) : ℕ :=
  Int.natAbs (Int.sqrt (discriminant a b))

/-- Definitional unfolding of `sqrtDisc`. -/
theorem sqrtDisc_def (a b : ℕ) :
    sqrtDisc a b = Int.natAbs (Int.sqrt (discriminant a b)) := rfl

/-- When `discriminant a b` is a square integer, `(sqrtDisc a b : ℤ) ^ 2 = discriminant a b`. -/
theorem sqrtDisc_sq_eq_of_isSquare {a b : ℕ} (h : IsSquare (discriminant a b)) :
    (sqrtDisc a b : ℤ) ^ 2 = discriminant a b := by
  obtain ⟨w, hw⟩ := h
  rw [sqrtDisc_def, hw, Int.sqrt_eq, Int.natAbs_natCast, Int.natAbs_sq]; ring

/-- Exact formula `sqrtDisc a b = 6 * Int.natAbs ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2)` for
`(a, b) ∈ mathcalT`. -/
theorem sqrtDisc_eq_of_mem_mathcalT {a b q r s t : ℕ}
    (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    sqrtDisc a b = 6 * Int.natAbs ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2) := by
  have hmul : (a : ℤ) * (b : ℤ) = 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) := by
    exact_mod_cast ab_mul_eq_of_mem_mathcalT ha hb heq hr
  have hadd : (a : ℤ) + (b : ℤ) = 6 * (s : ℤ) * (t : ℤ) := by
    exact_mod_cast ab_add_eq_of_mem_mathcalT ha hb hr
  have hdisc : discriminant a b =
      (6 * ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2)) * (6 * ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2)) := by
    rw [discriminant_def]
    calc 9 * (a : ℤ) ^ 2 * (b : ℤ) ^ 2 - 12 * ((a : ℤ) + b) ^ 2
      _ = 9 * ((a : ℤ) * (b : ℤ)) ^ 2 - 12 * ((a : ℤ) + (b : ℤ)) ^ 2 := by ring
      _ = (6 * ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2)) * (6 * ((s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2)) := by
          rw [hmul, hadd]; ring
  rw [sqrtDisc_def, hdisc, Int.sqrt_eq, Int.natAbs_natCast, Int.natAbs_mul]; rfl

/-- For every `(a, b) ∈ mathcalT`, `12` divides `sqrtDisc a b`. -/
theorem twelve_dvd_sqrtDisc_of_mem_mathcalT {a b : ℕ} (h : (a, b) ∈ mathcalT) :
    12 ∣ sqrtDisc a b := by
  obtain ⟨q, r, ha, hb, _, _, _, _, ⟨s, t⟩, ⟨_, _, hsOdd, htOdd, _, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT h
  dsimp only at hsOdd htOdd heq hr
  rw [sqrtDisc_eq_of_mem_mathcalT ha hb heq hr]
  obtain ⟨u, hu⟩ := hsOdd; obtain ⟨v, hv⟩ := htOdd
  have hk : (s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2 =
      2 * (2 * (u : ℤ) ^ 2 + 2 * (u : ℤ) - 6 * (v : ℤ) ^ 2 - 6 * (v : ℤ) - 1) := by
    push_cast [hu, hv]; ring
  rw [hk, Int.natAbs_mul]
  exact ⟨(2 * (u : ℤ) ^ 2 + 2 * (u : ℤ) - 6 * (v : ℤ) ^ 2 - 6 * (v : ℤ) - 1).natAbs, by
    norm_num; ring⟩

/-- Equation `\eqref{E:ab}` (first component): $a = 3st - \sqrt{9s^2t^2 - 2(s^2 + 3t^2)}$ and
$9s^2t^2 - 2(s^2 + 3t^2) = (r - q)^2$. -/
theorem a_eq_of_st {a b q r s t : ℕ}
    (ha : a = 2 * q) (hb : b = 2 * r) (hqr : q ≤ r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    9 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 - 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) =
        ((r : ℤ) - (q : ℤ)) ^ 2 ∧
      a = 3 * s * t - Int.natAbs (Int.sqrt
        (9 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 - 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2))) := by
  have hmul : 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) = 4 * (q : ℤ) * (r : ℤ) := by
    have hZ : (a : ℤ) * (b : ℤ) = 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) := by
      exact_mod_cast ab_mul_eq_of_mem_mathcalT ha hb heq hr
    rw [ha, hb] at hZ; push_cast at hZ; linarith
  have hid : 9 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 - 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) =
      ((r : ℤ) - (q : ℤ)) * ((r : ℤ) - (q : ℤ)) := by
    rw [hmul]
    calc 9 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 - 4 * (q : ℤ) * (r : ℤ)
      _ = ((q : ℤ) + (r : ℤ)) ^ 2 - 4 * (q : ℤ) * (r : ℤ) := by
          have : 3 * (s : ℤ) * (t : ℤ) = (q : ℤ) + (r : ℤ) := by linear_combination -hr
          rw [show 9 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 = (3 * (s : ℤ) * (t : ℤ)) ^ 2 by ring, this]
      _ = ((r : ℤ) - (q : ℤ)) * ((r : ℤ) - (q : ℤ)) := by ring
  refine ⟨by linear_combination hid, ?_⟩
  rw [hid, Int.sqrt_eq, Int.natAbs_natCast]
  have habs : ((r : ℤ) - (q : ℤ)).natAbs = r - q := by omega
  have hle3 : r - q ≤ 3 * s * t := by zify [hqr]; linarith
  rw [habs]; zify [hqr, hle3]; linarith

/-- Equation `\eqref{E:ab}` (second component): $b = 3st + \sqrt{9s^2t^2 - 2(s^2 + 3t^2)}$. -/
theorem b_eq_of_st {a b q r s t : ℕ}
    (ha : a = 2 * q) (hb : b = 2 * r) (hqr : q ≤ r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    b = 3 * s * t + Int.natAbs (Int.sqrt
      (9 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 - 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2))) := by
  have hid : 9 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 - 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) =
      ((r : ℤ) - (q : ℤ)) * ((r : ℤ) - (q : ℤ)) := by
    linear_combination (a_eq_of_st ha hb hqr heq hr).1
  rw [hid, Int.sqrt_eq, Int.natAbs_natCast]
  have habs : ((r : ℤ) - (q : ℤ)).natAbs = r - q := by omega
  rw [habs]; zify [hqr]; linarith

/-- The sign invariant $\sigma(a, b) \in \{1, -1\}$ of Section 4 (`\eqref{E:s}`, `\eqref{E:t}`),
equal to `-1` when `36 ∣ 3 * a * b + sqrtDisc a b` (corresponding to $s^2 \le 3t^2$) and `1`
otherwise (corresponding to $s^2 > 3t^2$). -/
def sigma (a b : ℕ) : ℤ :=
  if (3 * (a : ℤ) * b + (sqrtDisc a b : ℤ)) % 36 = 0 then -1 else 1

/-- Definitional unfolding of `sigma`. -/
theorem sigma_def (a b : ℕ) :
    sigma a b = if (3 * (a : ℤ) * b + (sqrtDisc a b : ℤ)) % 36 = 0 then -1 else 1 := rfl

/-- For all `a, b : ℕ`, `sigma a b` takes values in `{1, -1}`. -/
theorem sigma_eq_one_or_neg_one (a b : ℕ) : sigma a b = 1 ∨ sigma a b = -1 := by
  rw [sigma_def]; split_ifs <;> simp

/-- For all `a, b : ℕ`, `sigma a b ^ 2 = 1`. -/
theorem sigma_sq_eq_one (a b : ℕ) : sigma a b ^ 2 = 1 := by
  rcases sigma_eq_one_or_neg_one a b with h | h <;> simp [h]

/-- Exact evaluation of `sigma a b` and Equations `\eqref{E:s}` and `\eqref{E:t}` for
`(a, b) ∈ mathcalT`. -/
theorem twelve_mul_s_sq_and_thirtySix_mul_t_sq_eq {a b q r s t : ℕ}
    (hab : (a, b) ∈ mathcalT) (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    (sigma a b = 1 ↔ 3 * t ^ 2 < s ^ 2) ∧
      12 * (s : ℤ) ^ 2 = 3 * (a : ℤ) * b + sigma a b * (sqrtDisc a b : ℤ) ∧
      36 * (t : ℤ) ^ 2 = 3 * (a : ℤ) * b - sigma a b * (sqrtDisc a b : ℤ) := by
  have hmul : 3 * (a : ℤ) * b = 6 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) := by
    have hZ : (a : ℤ) * (b : ℤ) = 2 * ((s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2) := by
      exact_mod_cast ab_mul_eq_of_mem_mathcalT ha hb heq hr
    linarith
  have hsd : (sqrtDisc a b : ℤ) = 6 * |(s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2| := by
    rw [sqrtDisc_eq_of_mem_mathcalT ha hb heq hr]; push_cast; rfl
  have hs_mod3 := (not_three_dvd_s_of_mem_mathcalT hab ha heq hr).2
  by_cases hgt : 3 * t ^ 2 < s ^ 2
  · have hpos : (0 : ℤ) < (s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2 := by
      have : 3 * (t : ℤ) ^ 2 < (s : ℤ) ^ 2 := by exact_mod_cast hgt
      linarith
    have hplus : 3 * (a : ℤ) * b + (sqrtDisc a b : ℤ) = 12 * (s : ℤ) ^ 2 := by
      rw [hmul, hsd, abs_of_pos hpos]; ring
    have hminus : 3 * (a : ℤ) * b - (sqrtDisc a b : ℤ) = 36 * (t : ℤ) ^ 2 := by
      rw [hmul, hsd, abs_of_pos hpos]; ring
    have hnot36 : (3 * (a : ℤ) * b + (sqrtDisc a b : ℤ)) % 36 ≠ 0 := by
      rw [hplus]; have hs2Z : ((s : ℤ) ^ 2) % 3 = 1 := by exact_mod_cast hs_mod3
      omega
    have hsig : sigma a b = 1 := by simp [sigma_def, hnot36]
    exact ⟨⟨fun _ ↦ hgt, fun _ ↦ hsig⟩, by rw [hsig, one_mul, hplus], by rw [hsig, one_mul, hminus]⟩
  · have hle : (s : ℤ) ^ 2 - 3 * (t : ℤ) ^ 2 ≤ 0 := by
      have : (s : ℤ) ^ 2 ≤ 3 * (t : ℤ) ^ 2 := by exact_mod_cast Nat.not_lt.mp hgt
      linarith
    have hplus : 3 * (a : ℤ) * b + (sqrtDisc a b : ℤ) = 36 * (t : ℤ) ^ 2 := by
      rw [hmul, hsd, abs_of_nonpos hle]; ring
    have hminus : 3 * (a : ℤ) * b - (sqrtDisc a b : ℤ) = 12 * (s : ℤ) ^ 2 := by
      rw [hmul, hsd, abs_of_nonpos hle]; ring
    have hdvd36 : (3 * (a : ℤ) * b + (sqrtDisc a b : ℤ)) % 36 = 0 := by rw [hplus]; omega
    have hsig : sigma a b = -1 := by simp [sigma_def, hdvd36]
    exact ⟨⟨fun h1 ↦ by omega, fun hlt ↦ absurd hlt hgt⟩,
      by rw [hsig, neg_one_mul, ← sub_eq_add_neg, hminus],
      by rw [hsig, neg_one_mul, sub_neg_eq_add, hplus]⟩

/-- Equation `\eqref{E:s}`: $12s^2 = 3ab + \sigma(a, b)\sqrt{9a^2b^2 - 12(a + b)^2}$. -/
theorem twelve_mul_s_sq_eq {a b q r s t : ℕ}
    (hab : (a, b) ∈ mathcalT) (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    12 * (s : ℤ) ^ 2 = 3 * (a : ℤ) * b + sigma a b * (sqrtDisc a b : ℤ) :=
  (twelve_mul_s_sq_and_thirtySix_mul_t_sq_eq hab ha hb heq hr).2.1

/-- Equation `\eqref{E:t}`: $36t^2 = 3ab - \sigma(a, b)\sqrt{9a^2b^2 - 12(a + b)^2}$. -/
theorem thirtySix_mul_t_sq_eq {a b q r s t : ℕ}
    (hab : (a, b) ∈ mathcalT) (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    36 * (t : ℤ) ^ 2 = 3 * (a : ℤ) * b - sigma a b * (sqrtDisc a b : ℤ) :=
  (twelve_mul_s_sq_and_thirtySix_mul_t_sq_eq hab ha hb heq hr).2.2

/-- Sign characterization `sigma a b = 1 ↔ 3 * t ^ 2 < s ^ 2` for `(a, b) ∈ mathcalT`. -/
theorem sigma_eq_one_iff_of_mem_mathcalT {a b q r s t : ℕ}
    (hab : (a, b) ∈ mathcalT) (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    sigma a b = 1 ↔ 3 * t ^ 2 < s ^ 2 :=
  (twelve_mul_s_sq_and_thirtySix_mul_t_sq_eq hab ha hb heq hr).1

/-- First part of Lemma `\label{L:sigma}`:
$$\sigma(a, b) \equiv -\sqrt{q^2 r^2 - \frac{(q + r)^2}{3}} \pmod{3},$$
where $\sqrt{q^2 r^2 - (q + r)^2 / 3} = \sqrt{9a^2b^2 - 12(a + b)^2} / 12$. -/
theorem sigma_modEq_neg_sqrtDisc_div_twelve {a b : ℕ} (hab : (a, b) ∈ mathcalT) :
    sigma a b ≡ -((sqrtDisc a b : ℤ) / 12) [ZMOD 3] := by
  obtain ⟨q, r, ha, hb, _, _, _, hnot3ab, ⟨s, t⟩, ⟨_, _, _, _, _, heq, _, hr⟩, _⟩ :=
    existsUnique_st_of_mem_mathcalT hab
  dsimp only at heq hr
  obtain ⟨m, hm⟩ := twelve_dvd_sqrtDisc_of_mem_mathcalT hab
  have hmZ : (sqrtDisc a b : ℤ) = 12 * (m : ℤ) := by exact_mod_cast hm
  have hd12 : (sqrtDisc a b : ℤ) / 12 = (m : ℤ) := by omega
  have hab_qr : 3 * (a : ℤ) * b = 12 * (q : ℤ) * (r : ℤ) := by rw [ha, hb]; push_cast; ring
  have hs_eq := twelve_mul_s_sq_eq hab ha hb heq hr
  have hs_qr : (s : ℤ) ^ 2 = (q : ℤ) * (r : ℤ) + sigma a b * ((sqrtDisc a b : ℤ) / 12) := by
    rw [hab_qr, hmZ] at hs_eq; rw [hd12]; linarith
  have hnot3q : ¬ 3 ∣ q := fun h3q ↦ hnot3ab
    (ha ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h3q 2) b)
  have hqr_mod3 : ((q : ℤ) * (r : ℤ)) % 3 = 2 := by
    have hq_mod : q % 3 = 1 ∨ q % 3 = 2 := by omega
    have h3_q2 : 3 ∣ q ^ 2 + 2 := by
      rw [Nat.dvd_iff_mod_eq_zero, sq]
      rcases hq_mod with h | h <;> simp [Nat.add_mod, Nat.mul_mod, h]
    obtain ⟨u, hu⟩ := h3_q2
    have huZ : (q : ℤ) ^ 2 + 2 = 3 * (u : ℤ) := by exact_mod_cast hu
    have hid : (q : ℤ) * (r : ℤ) - 2 = 3 * ((q : ℤ) * (s : ℤ) * (t : ℤ) - (u : ℤ)) := by
      linear_combination (q : ℤ) * hr - huZ
    omega
  have hs2_mod3 : ((s : ℤ) ^ 2) % 3 = 1 := by
    exact_mod_cast (not_three_dvd_s_of_mem_mathcalT hab ha heq hr).2
  rw [Int.modEq_iff_dvd]
  rcases sigma_eq_one_or_neg_one a b with hsig | hsig
  · rw [hsig, one_mul] at hs_qr; rw [hsig]; omega
  · rw [hsig, neg_one_mul, ← sub_eq_add_neg] at hs_qr; rw [hsig]; omega

/-- **Lemma `\label{L:sigma}`.** For `(a, b) ∈ mathcalT` with `a = 2 * q`, `b = 2 * r`, and
associated `(s, t)`, we have
`sigma a b ≡ -((sqrtDisc a b : ℤ) / 12) [ZMOD 3]` and the three conditions
`(a) sigma a b = 1`, `(b) 3 * t ^ 2 < s ^ 2`, and
`(c) (sqrtDisc a b : ℤ) / 12 ≡ -1 [ZMOD 3]` are pairwise equivalent. -/
theorem lemma_sigma {a b q r s t : ℕ}
    (hab : (a, b) ∈ mathcalT) (ha : a = 2 * q) (hb : b = 2 * r)
    (heq : (s : ℤ) ^ 2 + 3 * (t : ℤ) ^ 2 + 2 * (q : ℤ) ^ 2 =
      6 * (s : ℤ) * (t : ℤ) * (q : ℤ))
    (hr : (r : ℤ) = 3 * (s : ℤ) * (t : ℤ) - (q : ℤ)) :
    sigma a b ≡ -((sqrtDisc a b : ℤ) / 12) [ZMOD 3] ∧
      ((sigma a b = 1 ↔ 3 * t ^ 2 < s ^ 2) ∧
        (3 * t ^ 2 < s ^ 2 ↔ (sqrtDisc a b : ℤ) / 12 ≡ -1 [ZMOD 3])) := by
  have hmod := sigma_modEq_neg_sqrtDisc_div_twelve hab
  have hab_iff := sigma_eq_one_iff_of_mem_mathcalT hab ha hb heq hr
  have hac_iff : sigma a b = 1 ↔ (sqrtDisc a b : ℤ) / 12 ≡ -1 [ZMOD 3] := by
    rw [Int.modEq_iff_dvd] at hmod ⊢
    rcases sigma_eq_one_or_neg_one a b with hsig | hsig <;> rw [hsig] at hmod ⊢ <;> constructor <;>
      intro h <;> first | rfl | omega
  exact ⟨hmod, hab_iff, hab_iff.symm.trans hac_iff⟩

end SignInvariant

/-! ### Remark `\label{R:integers}` on Eisenstein Lattice Edge Vectors -/

section LatticeEdgeCoordinates

private lemma toComplex_sub_eisenstein (u v : EisensteinInt) :
    EisensteinInt.toComplex (u - v) = EisensteinInt.toComplex u - EisensteinInt.toComplex v := by
  apply Complex.ext <;> simp [EisensteinInt.toComplex_re, EisensteinInt.toComplex_im]

private lemma edgeVec_eq_toComplex {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    {v : Fin 4 → EisensteinInt}
    (hv : ∀ i, EisensteinInt.toComplex (v i) = planeToComplexL2 (poly.vertices i)) (i : Fin 4) :
    poly.edgeVec i = planeToComplexL2.symm (EisensteinInt.toComplex (v (finRotate 4 i) - v i)) := by
  rw [edgeVec_def, planeToComplexL2.eq_symm_apply.mpr (hv (finRotate 4 i)).symm,
    planeToComplexL2.eq_symm_apply.mpr (hv i).symm, vsub_eq_sub, ← map_sub,
    ← toComplex_sub_eisenstein]

/-- **Remark `\label{R:integers}` (norm form).** If an Eisenstein integer $z = x' + y'\omega$ has
algebraic norm $N_{\mathbb{Z}[\omega]}(z) = 3n^2$ with $n$ even, then $x'$ and $y'$ are both
even, and setting $x = x' - y'/2$ and $y = y'/2$ yields
$\mathrm{toComplex}(z) = x + y\sqrt{3}\,i$ with $3n^2 = x^2 + 3y^2$. -/
theorem exists_int_coords_of_eisensteinNorm_eq_three_mul_sq {z : EisensteinInt} {n : ℕ}
    (hn : Even n) (hnorm : EisensteinInt.eisensteinNorm z = 3 * (n : ℤ) ^ 2) :
    Even z.re ∧ Even z.im ∧
      ∃ x y : ℤ,
        EisensteinInt.toComplex z = (x : ℂ) + (y : ℂ) * Real.sqrt 3 * Complex.I ∧
          3 * (n : ℤ) ^ 2 = x ^ 2 + 3 * y ^ 2 := by
  obtain ⟨m, hm⟩ := hn
  have hmZ : (n : ℤ) = 2 * (m : ℤ) := by rw [hm]; push_cast; ring
  have hev_norm : Even (z.re ^ 2 - z.re * z.im + z.im ^ 2) :=
    ⟨6 * (m : ℤ) ^ 2, by rw [← EisensteinInt.eisensteinNorm_def, hnorm, hmZ]; ring⟩
  rw [Int.even_add, Int.even_sub, Int.even_pow' two_ne_zero, Int.even_pow' two_ne_zero,
    Int.even_mul] at hev_norm
  have hre_even : Even z.re := by tauto
  have him_even : Even z.im := by tauto
  obtain ⟨y, hy⟩ := him_even
  refine ⟨hre_even, ⟨y, hy⟩, z.re - y, y, ?_, ?_⟩
  · apply Complex.ext
    · simp [EisensteinInt.toComplex_re, hy]
    · simp [EisensteinInt.toComplex_im, hy]; ring
  · rw [← hnorm, EisensteinInt.eisensteinNorm_def, hy]; ring

/-- Every ELEP has adjacent side lengths $(a\sqrt{3}, b\sqrt{3})$ for some
$(a, b) \in \mathcal{T}$. -/
theorem exists_sideLengths_mem_mathcalT_of_isELEP
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hELEP : IsELEP poly) :
    ∃ a b : ℕ, (a, b) ∈ mathcalT ∧ HasSideLengths poly a b := by
  choose v hv using isEisensteinLatticePolygon_iff.mp hELEP.isEisensteinLatticePolygon
  let z₀ : EisensteinInt := v 1 - v 0
  let z₁ : EisensteinInt := v 2 - v 1
  have he0 : poly.edgeVec 0 = planeToComplexL2.symm (EisensteinInt.toComplex z₀) := by
    simpa [z₀] using edgeVec_eq_toComplex hv 0
  have he1 : poly.edgeVec 1 = planeToComplexL2.symm (EisensteinInt.toComplex z₁) := by
    simpa [z₁] using edgeVec_eq_toComplex hv 1
  let k₀ : ℕ := (EisensteinInt.eisensteinNorm z₀).natAbs
  let k₁ : ℕ := (EisensteinInt.eisensteinNorm z₁).natAbs
  have hk₀_sq : poly.edgeLength 0 ^ 2 = (k₀ : ℝ) := by
    rw [poly.edgeLength_eq_norm_edgeVec 0, he0, LinearIsometryEquiv.norm_map,
      EisensteinInt.norm_toComplex_sq]
    dsimp [k₀]; exact congrArg Int.cast
      (Int.natAbs_of_nonneg (EisensteinInt.eisensteinNorm_nonneg z₀)).symm
  have hk₁_sq : poly.edgeLength 1 ^ 2 = (k₁ : ℝ) := by
    rw [poly.edgeLength_eq_norm_edgeVec 1, he1, LinearIsometryEquiv.norm_map,
      EisensteinInt.norm_toComplex_sq]
    dsimp [k₁]; exact congrArg Int.cast
      (Int.natAbs_of_nonneg (EisensteinInt.eisensteinNorm_nonneg z₁)).symm
  have hk₀_pos : 0 < k₀ := by
    exact_mod_cast (hk₀_sq ▸ pow_pos (hELEP.isParallelogram.edgeLength_pos 0) 2 : (0 : ℝ) < k₀)
  have hk₁_pos : 0 < k₁ := by
    exact_mod_cast (hk₁_sq ▸ pow_pos (hELEP.isParallelogram.edgeLength_pos 1) 2 : (0 : ℝ) < k₁)
  have harea_eq : |stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1)| =
      2 * (poly.edgeLength 0 + poly.edgeLength 1) :=
    (hELEP.isParallelogram.isEquable_iff_areaForm.mp hELEP.isEquable).symm
  let D : ℤ := z₀.re * z₁.im - z₀.im * z₁.re
  have hdet : stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) =
      (D : ℝ) * Real.sqrt 3 / 2 := by
    rw [he0, he1, stdPlaneOrientation_areaForm_apply]
    change (EisensteinInt.toComplex z₀).re * (EisensteinInt.toComplex z₁).im -
      (EisensteinInt.toComplex z₀).im * (EisensteinInt.toComplex z₁).re = (D : ℝ) * Real.sqrt 3 / 2
    linear_combination EisensteinInt.det_toComplex z₀ z₁
  let m : ℕ := D.natAbs
  have hm_eq : 4 * (poly.edgeLength 0 + poly.edgeLength 1) = (m : ℝ) * Real.sqrt 3 := by
    have hmZ : |(D : ℝ)| = (m : ℝ) := by
      dsimp [m]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    calc 4 * (poly.edgeLength 0 + poly.edgeLength 1)
      _ = 2 * (2 * (poly.edgeLength 0 + poly.edgeLength 1)) := by ring
      _ = 2 * |(D : ℝ) * Real.sqrt 3 / 2| := by rw [← harea_eq, hdet]
      _ = (m : ℝ) * Real.sqrt 3 := by
          rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 3),
            abs_of_pos (by norm_num : (0 : ℝ) < 2), hmZ]; ring
  have hsq_lin : 16 * ((k₀ : ℝ) + (k₁ : ℝ)) + 32 * (poly.edgeLength 0 * poly.edgeLength 1) =
      3 * (m : ℝ) ^ 2 := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc 16 * ((k₀ : ℝ) + (k₁ : ℝ)) + 32 * (poly.edgeLength 0 * poly.edgeLength 1)
      _ = (4 * (poly.edgeLength 0 + poly.edgeLength 1)) ^ 2 := by rw [← hk₀_sq, ← hk₁_sq]; ring
      _ = 3 * (m : ℝ) ^ 2 := by rw [hm_eq, mul_pow, h3]; ring
  have hprod_sq : (3 * (m : ℤ) ^ 2 - 16 * ((k₀ : ℤ) + k₁)) ^ 2 = 1024 * ((k₀ : ℤ) * k₁) := by
    have hR : (3 * (m : ℝ) ^ 2 - 16 * ((k₀ : ℝ) + k₁)) ^ 2 = 1024 * ((k₀ : ℝ) * k₁) := by
      rw [(by linarith : 3 * (m : ℝ) ^ 2 - 16 * ((k₀ : ℝ) + k₁) =
        32 * (poly.edgeLength 0 * poly.edgeLength 1))]
      calc (32 * (poly.edgeLength 0 * poly.edgeLength 1)) ^ 2
        _ = 1024 * ((k₀ : ℝ) * k₁) := by rw [← hk₀_sq, ← hk₁_sq]; ring
    exact_mod_cast hR
  have h32_dvd : (32 : ℤ) ∣ 3 * (m : ℤ) ^ 2 - 16 * ((k₀ : ℤ) + k₁) :=
    (Int.pow_dvd_pow_iff two_ne_zero).mp ⟨(k₀ : ℤ) * k₁, by linarith⟩
  obtain ⟨c, hm_c⟩ : 4 ∣ m := by
    obtain ⟨q₁, hq₁⟩ := h32_dvd
    have h16_m2 : 16 ∣ m ^ 2 := Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime 16 3)
      (Int.natCast_dvd_natCast.mp
        (⟨2 * q₁ + ((k₀ : ℤ) + k₁), by linarith⟩ : (16 : ℤ) ∣ 3 * (m : ℤ) ^ 2))
    exact (Nat.pow_dvd_pow_iff two_ne_zero).mp (show 4 ^ 2 ∣ m ^ 2 by simpa using h16_m2)
  have hc_pos : 0 < c := by
    by_contra h0; have hc0 : c = 0 := by omega
    rw [hm_c, hc0] at hsq_lin; simp at hsq_lin
    have hk₀R : (0 : ℝ) < k₀ := by exact_mod_cast hk₀_pos
    nlinarith [poly.edgeLength_nonneg 0, poly.edgeLength_nonneg 1]
  have h2_dvd : (2 : ℤ) ∣ 3 * (c : ℤ) ^ 2 - ((k₀ : ℤ) + k₁) := by
    rw [hm_c] at h32_dvd; obtain ⟨q₁, hq₁⟩ := h32_dvd; push_cast at hq₁; exact ⟨q₁, by linarith⟩
  have hsum_le : k₀ + k₁ ≤ 3 * c ^ 2 := by
    have hprod_nn : 0 ≤ poly.edgeLength 0 * poly.edgeLength 1 :=
      mul_nonneg (poly.edgeLength_nonneg 0) (poly.edgeLength_nonneg 1)
    rw [hm_c] at hsq_lin; push_cast at hsq_lin
    exact_mod_cast (by linarith : (k₀ : ℝ) + (k₁ : ℝ) ≤ 3 * (c : ℝ) ^ 2)
  let d : ℕ := (3 * c ^ 2 - (k₀ + k₁)) / 2
  have hd_eq : k₀ + k₁ + 2 * d = 3 * c ^ 2 := by
    have : 2 ∣ 3 * c ^ 2 - (k₀ + k₁) := by zify [hsum_le]; exact h2_dvd
    dsimp [d]; omega
  have hd_sq : d ^ 2 = k₀ * k₁ := by
    zify [hsum_le] at hd_eq hprod_sq ⊢
    rw [hm_c] at hprod_sq; push_cast at hprod_sq
    rw [(by linarith : 3 * (4 * (c : ℤ)) ^ 2 - 16 * ((k₀ : ℤ) + k₁) = 32 * (d : ℤ))] at hprod_sq
    linarith
  have extract_three_mul_sq : ∀ u v : ℕ, 0 < u → u + v + 2 * d = 3 * c ^ 2 → u * v = d ^ 2 →
      ∃ a : ℕ, 0 < a ∧ u = 3 * a ^ 2 := by
    intro u v hu huv_sum huv_prod
    have hsq3 : (3 * u + 3 * d) ^ 2 = (3 * u) * (3 * c) ^ 2 := by
      calc (3 * u + 3 * d) ^ 2 = 9 * u ^ 2 + 18 * u * d + 9 * (u * v) := by rw [huv_prod]; ring
        _ = (3 * u) * (3 * c) ^ 2 := by have := huv_sum; nlinarith
    obtain ⟨w, hw⟩ := (Nat.pow_dvd_pow_iff two_ne_zero).mp
      (⟨3 * u, by linarith⟩ : (3 * c) ^ 2 ∣ (3 * u + 3 * d) ^ 2)
    have hw_sq : 3 * u = w ^ 2 := Nat.mul_left_cancel (pow_pos (show 0 < 3 * c by omega) 2)
      (by calc (3 * c) ^ 2 * (3 * u) = (3 * u + 3 * d) ^ 2 := by linarith
            _ = (3 * c) ^ 2 * w ^ 2 := by rw [hw]; ring)
    obtain ⟨a, rfl⟩ := Nat.prime_three.dvd_of_dvd_pow ⟨u, hw_sq.symm⟩
    refine ⟨a, ?_, by linarith⟩
    by_contra h0; have ha0 : a = 0 := by omega
    rw [ha0] at hw_sq; simp at hw_sq; omega
  obtain ⟨a, ha_pos, hk₀_eq⟩ := extract_three_mul_sq k₀ k₁ hk₀_pos hd_eq hd_sq.symm
  obtain ⟨b, hb_pos, hk₁_eq⟩ :=
    extract_three_mul_sq k₁ k₀ hk₁_pos (by linarith) (by linarith)
  have hlen0 : poly.edgeLength 0 = (a : ℝ) * Real.sqrt 3 := (sq_eq_sq₀
    (poly.edgeLength_nonneg 0) (by positivity)).mp (by
      rw [hk₀_sq, hk₀_eq]; push_cast; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring)
  have hlen1 : poly.edgeLength 1 = (b : ℝ) * Real.sqrt 3 := (sq_eq_sq₀
    (poly.edgeLength_nonneg 1) (by positivity)).mp (by
      rw [hk₁_sq, hk₁_eq]; push_cast; rw [mul_pow, Real.sq_sqrt (by norm_num)]; ring)
  let M : ℤ := EisensteinInt.eisensteinNorm (z₀ + z₁) -
    EisensteinInt.eisensteinNorm z₀ - EisensteinInt.eisensteinNorm z₁
  have hinner : 2 * ⟪poly.edgeVec 0, poly.edgeVec 1⟫ = (M : ℝ) := by
    have hsum : poly.edgeVec 0 + poly.edgeVec 1 =
        planeToComplexL2.symm (EisensteinInt.toComplex (z₀ + z₁)) := by
      rw [he0, he1, ← map_add, ← map_add]
    have hns : ‖poly.edgeVec 0 + poly.edgeVec 1‖ ^ 2 =
        (EisensteinInt.eisensteinNorm (z₀ + z₁) : ℝ) := by
      rw [hsum, LinearIsometryEquiv.norm_map, EisensteinInt.norm_toComplex_sq]
    have hn0 : ‖poly.edgeVec 0‖ ^ 2 = (EisensteinInt.eisensteinNorm z₀ : ℝ) := by
      rw [he0, LinearIsometryEquiv.norm_map, EisensteinInt.norm_toComplex_sq]
    have hn1 : ‖poly.edgeVec 1‖ ^ 2 = (EisensteinInt.eisensteinNorm z₁ : ℝ) := by
      rw [he1, LinearIsometryEquiv.norm_map, EisensteinInt.norm_toComplex_sq]
    have hpol := norm_add_sq_real (poly.edgeVec 0) (poly.edgeVec 1)
    dsimp [M]; push_cast; linarith
  have hlag := stdPlaneOrientation.inner_sq_add_areaForm_sq (poly.edgeVec 0) (poly.edgeVec 1)
  have harea_sq : stdPlaneOrientation.areaForm (poly.edgeVec 0) (poly.edgeVec 1) ^ 2 =
      12 * ((a : ℝ) + (b : ℝ)) ^ 2 := by
    rw [← sq_abs, harea_eq, hlen0, hlen1]
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc (2 * ((a : ℝ) * Real.sqrt 3 + (b : ℝ) * Real.sqrt 3)) ^ 2
      _ = 12 * ((a : ℝ) + (b : ℝ)) ^ 2 := by
          calc _ = 4 * ((a : ℝ) + (b : ℝ)) ^ 2 * Real.sqrt 3 ^ 2 := by ring
            _ = 12 * ((a : ℝ) + (b : ℝ)) ^ 2 := by rw [h3]; ring
  have hM_sq : M ^ 2 = 4 * discriminant a b := by
    have hR : (M : ℝ) ^ 2 = 4 * (9 * (a : ℝ) ^ 2 * (b : ℝ) ^ 2 - 12 * ((a : ℝ) + (b : ℝ)) ^ 2) := by
      have h0 : ‖poly.edgeVec 0‖ ^ 2 = 3 * (a : ℝ) ^ 2 := by
        rw [← poly.edgeLength_eq_norm_edgeVec 0, hk₀_sq, hk₀_eq]; push_cast; ring
      have h1 : ‖poly.edgeVec 1‖ ^ 2 = 3 * (b : ℝ) ^ 2 := by
        rw [← poly.edgeLength_eq_norm_edgeVec 1, hk₁_sq, hk₁_eq]; push_cast; ring
      have hinner_sq : (M : ℝ) ^ 2 = 4 * ⟪poly.edgeVec 0, poly.edgeVec 1⟫ ^ 2 := by
        rw [← hinner]; ring
      rw [h0, h1, harea_sq] at hlag; linarith
    rw [discriminant_def]; exact_mod_cast hR
  obtain ⟨w, hw⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp
    (⟨discriminant a b, by linarith⟩ : (2 : ℤ) ^ 2 ∣ M ^ 2)
  have hM_w : M ^ 2 = 4 * w ^ 2 := by rw [hw]; ring
  have hdisc_sq : IsSquare (discriminant a b) := ⟨w, by rw [← sq]; linarith⟩
  have hab_ne : a ≠ b := by
    rintro rfl
    have hw_rhomb : w ^ 2 = (a : ℤ) ^ 2 * (9 * (a : ℤ) ^ 2 - 48) := by
      rw [discriminant_def] at hM_sq; linarith
    obtain ⟨u, rfl⟩ := (Int.pow_dvd_pow_iff two_ne_zero).mp
      (⟨9 * (a : ℤ) ^ 2 - 48, hw_rhomb⟩ : (a : ℤ) ^ 2 ∣ w ^ 2)
    have hu_eq : u ^ 2 = 9 * (a : ℤ) ^ 2 - 48 :=
      mul_left_cancel₀ (pow_ne_zero 2 (by positivity : (a : ℤ) ≠ 0)) (by linarith)
    have hmod9 : (u ^ 2) % 9 = 6 := by omega
    set r9 : ℤ := u % 9
    have hr9_lo : 0 ≤ r9 := Int.emod_nonneg u (by decide)
    have hr9_hi : r9 < 9 := Int.emod_lt_of_pos u (by decide)
    have hsq9 : (u ^ 2) % 9 = (r9 ^ 2) % 9 := by simp [r9, sq, Int.mul_emod]
    rw [hsq9] at hmod9
    interval_cases r9 <;> omega
  rcases Nat.lt_or_gt_of_ne hab_ne with hlt | hgt
  · exact ⟨a, b, mem_mathcalT_iff.mpr ⟨ha_pos, hlt, hdisc_sq⟩, Or.inl ⟨hlen0, hlen1⟩⟩
  · refine ⟨b, a, mem_mathcalT_iff.mpr ⟨hb_pos, hgt, ?_⟩, Or.inr ⟨hlen0, hlen1⟩⟩
    have hsym : discriminant b a = discriminant a b := by
      rw [discriminant_def, discriminant_def]; ring
    rwa [← discriminant_def, hsym]

/-- If an ELEP has adjacent side lengths `(a√3, b√3)`, both `a` and `b` are even. -/
theorem even_sideLengths_of_isELEP {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4}
    (hELEP : IsELEP poly) {a b : ℕ} (hSides : HasSideLengths poly a b) :
    Even a ∧ Even b := by
  obtain ⟨a', b', hmem', hSides'⟩ := exists_sideLengths_mem_mathcalT_of_isELEP hELEP
  obtain ⟨ha', hb'⟩ := even_fst_and_snd_of_mem_mathcalT hmem'
  have eq_sqrt3 : ∀ {x y : ℕ}, (x : ℝ) * Real.sqrt 3 = (y : ℝ) * Real.sqrt 3 → x = y :=
    fun h ↦ by exact_mod_cast mul_right_cancel₀ (by positivity : Real.sqrt 3 ≠ 0) h
  rw [hasSideLengths_iff] at hSides hSides'
  rcases hSides with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hSides' with ⟨h0', h1'⟩ | ⟨h0', h1'⟩
  · obtain rfl := eq_sqrt3 (h0.symm.trans h0'); obtain rfl := eq_sqrt3 (h1.symm.trans h1')
    exact ⟨ha', hb'⟩
  · obtain rfl := eq_sqrt3 (h0.symm.trans h0'); obtain rfl := eq_sqrt3 (h1.symm.trans h1')
    exact ⟨hb', ha'⟩
  · obtain rfl := eq_sqrt3 (h0.symm.trans h0'); obtain rfl := eq_sqrt3 (h1.symm.trans h1')
    exact ⟨hb', ha'⟩
  · obtain rfl := eq_sqrt3 (h0.symm.trans h0'); obtain rfl := eq_sqrt3 (h1.symm.trans h1')
    exact ⟨ha', hb'⟩

/-- **Remark `\label{R:integers}` (ELEP edge specialization).** Every edge vector `poly.edgeVec i`
of an ELEP `poly` corresponds to an Eisenstein integer `z = x' + y'ω` with `x', y'` both even and
has Euclidean coordinates `(x, y√3)` for integers `x, y : ℤ`. -/
theorem exists_int_coords_edgeVec_of_isELEP
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) 4} (hELEP : IsELEP poly) (i : Fin 4) :
    ∃ z : EisensteinInt,
      poly.edgeVec i = planeToComplexL2.symm (EisensteinInt.toComplex z) ∧
        Even z.re ∧ Even z.im ∧
        ∃ x y : ℤ,
          poly.edgeVec i = !₂[(x : ℝ), (y : ℝ) * Real.sqrt 3] ∧
            ∃ n : ℕ, Even n ∧ EisensteinInt.eisensteinNorm z = 3 * (n : ℤ) ^ 2 := by
  choose v hv using isEisensteinLatticePolygon_iff.mp hELEP.isEisensteinLatticePolygon
  let z : EisensteinInt := v (finRotate 4 i) - v i
  have hev : poly.edgeVec i = planeToComplexL2.symm (EisensteinInt.toComplex z) :=
    edgeVec_eq_toComplex hv i
  obtain ⟨a, b, hmem, hSides⟩ := exists_sideLengths_mem_mathcalT_of_isELEP hELEP
  obtain ⟨ha_even, hb_even⟩ := even_fst_and_snd_of_mem_mathcalT hmem
  have hlen_i : poly.edgeLength i = poly.edgeLength 0 ∨ poly.edgeLength i = poly.edgeLength 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl hELEP.isParallelogram.edgeLength_zero_eq_two.symm
    · exact Or.inr hELEP.isParallelogram.edgeLength_one_eq_three.symm
  have hn_ex : ∃ n : ℕ, Even n ∧ EisensteinInt.eisensteinNorm z = 3 * (n : ℤ) ^ 2 := by
    have hnorm_eq : ∀ n : ℕ, poly.edgeLength i = (n : ℝ) * Real.sqrt 3 →
        EisensteinInt.eisensteinNorm z = 3 * (n : ℤ) ^ 2 := by
      intro n hlen
      have hR : ((EisensteinInt.eisensteinNorm z : ℤ) : ℝ) = ((3 * (n : ℤ) ^ 2 : ℤ) : ℝ) := by
        calc ((EisensteinInt.eisensteinNorm z : ℤ) : ℝ)
          _ = ‖EisensteinInt.toComplex z‖ ^ 2 := (EisensteinInt.norm_toComplex_sq z).symm
          _ = ‖planeToComplexL2.symm (EisensteinInt.toComplex z)‖ ^ 2 := by
              rw [LinearIsometryEquiv.norm_map]
          _ = poly.edgeLength i ^ 2 := by rw [← hev, ← poly.edgeLength_eq_norm_edgeVec]
          _ = ((n : ℝ) * Real.sqrt 3) ^ 2 := by rw [hlen]
          _ = ((3 * (n : ℤ) ^ 2 : ℤ) : ℝ) := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; push_cast; ring
      exact Int.cast_injective hR
    rw [hasSideLengths_iff] at hSides
    rcases hlen_i with h0 | h1 <;> rcases hSides with ⟨ha0, hb1⟩ | ⟨hb0, ha1⟩
    · exact ⟨a, ha_even, hnorm_eq a (h0.trans ha0)⟩
    · exact ⟨b, hb_even, hnorm_eq b (h0.trans hb0)⟩
    · exact ⟨b, hb_even, hnorm_eq b (h1.trans hb1)⟩
    · exact ⟨a, ha_even, hnorm_eq a (h1.trans ha1)⟩
  obtain ⟨n, hn_even, hnorm⟩ := hn_ex
  obtain ⟨hre, him, x, y, htoC, _⟩ :=
    exists_int_coords_of_eisensteinNorm_eq_three_mul_sq hn_even hnorm
  refine ⟨z, hev, hre, him, x, y, ?_, n, hn_even, hnorm⟩
  ext j; fin_cases j <;> simp [hev, htoC]

end LatticeEdgeCoordinates

end Papers.arxiv_2401_08827
