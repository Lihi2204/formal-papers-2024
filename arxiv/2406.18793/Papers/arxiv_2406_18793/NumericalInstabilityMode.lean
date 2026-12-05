module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Nina Mollisaca, Mauricio Sepúlveda
   Cortés, Rodfigo Véjar Asém, Octavio Vera Villagrán, "Higher order nonlinear Schrödinger
   equation in domains with moving boundaries", arXiv:2406.18793,
   https://arxiv.org/abs/2406.18793, DOI: https://doi.org/10.1002/mma.11000. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18793.NumericalInstabilitySetup

/-!
# Adjoint Test Mode Bounds for `\label{esq_num}` Moving-Mesh Instability (`arXiv:2406.18793`)

Pointwise interior (`O(M)`), boundary (`O(M²)`), and global `ℓ²` (`O(M⁴)`) bounds for the
adjoint action `(litA M χ γ)ᴴ *ᵥ testYReal M r` at `M = 2 K`, `r = -1 + (γ / χ) / M`
(`norm_litA_conjTranspose_testY_bd`), verified under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2406_18793
open scoped Matrix

section AdjointTestModeBounds

private lemma abs_a2_le (M : ℕ) {rM : ℝ} (h0 : 0 ≤ rM) (h1 : rM ≤ 1) :
    |-9 + 9 * rM - 4 * (M : ℝ) + 2 * (M : ℝ) * rM| ≤ 6 * (M : ℝ) + 18 := by
  have h1' : |2 * (M : ℝ) * rM - 4 * (M : ℝ)| ≤ 6 * (M : ℝ) :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h2' : |9 * rM - 9| ≤ 18 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |-9 + 9 * rM - 4 * (M : ℝ) + 2 * (M : ℝ) * rM|
      = |(9 * rM - 9) + (2 * (M : ℝ) * rM - 4 * (M : ℝ))| := by ring_nf
    _ ≤ |9 * rM - 9| + |2 * (M : ℝ) * rM - 4 * (M : ℝ)| := abs_add_le _ _
    _ ≤ 18 + 6 * (M : ℝ) := add_le_add h2' h1'
    _ = 6 * (M : ℝ) + 18 := by ring

private lemma abs_a3_le (M : ℕ) {rM : ℝ} (h0 : 0 ≤ rM) (h1 : rM ≤ 1) :
    |6 - 6 * rM + 2 * (M : ℝ) - 2 * (M : ℝ) * rM| ≤ 4 * (M : ℝ) + 12 := by
  have h1' : |2 * (M : ℝ) - 2 * (M : ℝ) * rM| ≤ 4 * (M : ℝ) :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h2' : |6 - 6 * rM| ≤ 12 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |6 - 6 * rM + 2 * (M : ℝ) - 2 * (M : ℝ) * rM|
      = |(6 - 6 * rM) + (2 * (M : ℝ) - 2 * (M : ℝ) * rM)| := by ring_nf
    _ ≤ |6 - 6 * rM| + |2 * (M : ℝ) - 2 * (M : ℝ) * rM| := abs_add_le _ _
    _ ≤ 12 + 4 * (M : ℝ) := add_le_add h2' h1'
    _ = 4 * (M : ℝ) + 12 := by ring

private lemma abs_b2_le (M : ℕ) {rM : ℝ} (h0 : 0 ≤ rM) (h1 : rM ≤ 1) :
    |9 - 9 * rM + 2 * (M : ℝ) - 4 * (M : ℝ) * rM| ≤ 6 * (M : ℝ) + 18 := by
  have h1' : |2 * (M : ℝ) - 4 * (M : ℝ) * rM| ≤ 6 * (M : ℝ) :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h2' : |9 - 9 * rM| ≤ 18 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |9 - 9 * rM + 2 * (M : ℝ) - 4 * (M : ℝ) * rM|
      = |(9 - 9 * rM) + (2 * (M : ℝ) - 4 * (M : ℝ) * rM)| := by ring_nf
    _ ≤ |9 - 9 * rM| + |2 * (M : ℝ) - 4 * (M : ℝ) * rM| := abs_add_le _ _
    _ ≤ 18 + 6 * (M : ℝ) := add_le_add h2' h1'
    _ = 6 * (M : ℝ) + 18 := by ring

private lemma abs_b3_le (M : ℕ) {rM : ℝ} (h0 : 0 ≤ rM) (h1 : rM ≤ 1) :
    |-6 + 6 * rM - 2 * (M : ℝ) + 2 * (M : ℝ) * rM| ≤ 4 * (M : ℝ) + 12 := by
  have h1' : |2 * (M : ℝ) * rM - 2 * (M : ℝ)| ≤ 4 * (M : ℝ) :=
    abs_le.2 ⟨by nlinarith, by nlinarith⟩
  have h2' : |6 * rM - 6| ≤ 12 := abs_le.2 ⟨by linarith, by linarith⟩
  calc |-6 + 6 * rM - 2 * (M : ℝ) + 2 * (M : ℝ) * rM|
      = |(6 * rM - 6) + (2 * (M : ℝ) * rM - 2 * (M : ℝ))| := by ring_nf
    _ ≤ |6 * rM - 6| + |2 * (M : ℝ) * rM - 2 * (M : ℝ)| := abs_add_le _ _
    _ ≤ 12 + 4 * (M : ℝ) := add_le_add h2' h1'
    _ = 4 * (M : ℝ) + 12 := by ring

private lemma testYReal_abs_le {M : ℕ} (hM : 1 ≤ M) {r : ℝ}
    (hr_abs : |r| ≤ 1) (hrM0 : 0 ≤ r ^ M) (hrM1 : r ^ M ≤ 1) (j : Fin (M + 1)) :
    |testYReal M r j| ≤ 4 * (M : ℝ) + 14 := by
  have hMpos : (0 : ℝ) < M := by positivity
  set x : ℝ := (j : ℝ) / (M : ℝ)
  have hjM : 0 ≤ x ∧ x ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.2) hMpos.le⟩
  have h1x : 0 ≤ 1 - x ∧ 1 - x ≤ 1 := ⟨by linarith [hjM.2], by linarith [hjM.1]⟩
  have hp1 : 0 ≤ (1 + 2 * x) * (1 - x) ^ 2 := by positivity
  have hp2 : 0 ≤ x ^ 2 * (3 - 2 * x) := by nlinarith [hjM.1, hjM.2]
  have hsum1 : (1 + 2 * x) * (1 - x) ^ 2 + x ^ 2 * (3 - 2 * x) = 1 := by ring
  have ht1 : |3 * ((1 + 2 * x) * (1 - x) ^ 2)| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [hp1, hp2, hsum1]
  have ht2 : |2 * (M : ℝ) * (x * (1 - x) ^ 2)| ≤ 2 * (M : ℝ) := by
    have h0 : 0 ≤ x * (1 - x) ^ 2 := by positivity
    have h1 : x * (1 - x) ^ 2 ≤ 1 * 1 ^ 2 := by nlinarith [hjM.1, hjM.2, h1x.1, h1x.2]
    rw [abs_of_nonneg (by positivity)]; nlinarith
  have ht3 : |3 * r ^ M * (x ^ 2 * (3 - 2 * x))| ≤ 3 := by
    have h1 : x ^ 2 * (3 - 2 * x) ≤ 1 := by linarith [hp1, hsum1]
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hp2]
    nlinarith [hrM0, hrM1, hp2]
  have ht4 : |2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1))| ≤ 2 * (M : ℝ) := by
    have h1 : |x ^ 2 * (x - 1)| ≤ 1 := abs_le.2
      ⟨by nlinarith [hjM.1, hjM.2, h1x.1, h1x.2], by nlinarith [hjM.1, hjM.2, h1x.1, h1x.2]⟩
    calc |2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1))|
        = 2 * (M : ℝ) * r ^ M * |x ^ 2 * (x - 1)| := by
          rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * (M : ℝ) * 1 * 1 := by gcongr
      _ = 2 * (M : ℝ) := by ring
  have hrj : |r ^ (j : ℕ)| ≤ 1 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg r) hr_abs _).trans_eq (one_pow _)
  have hH : |testH M (r ^ M) j| ≤ 4 * (M : ℝ) + 6 := by
    rw [testH_apply]
    change |3 * ((1 + 2 * x) * (1 - x) ^ 2) + 2 * (M : ℝ) * (x * (1 - x) ^ 2) +
        3 * r ^ M * (x ^ 2 * (3 - 2 * x)) - 2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1))| ≤ _
    have t1 := abs_sub (3 * ((1 + 2 * x) * (1 - x) ^ 2) +
        2 * (M : ℝ) * (x * (1 - x) ^ 2) + 3 * r ^ M * (x ^ 2 * (3 - 2 * x)))
      (2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1)))
    have t2 := abs_add_le (3 * ((1 + 2 * x) * (1 - x) ^ 2) +
        2 * (M : ℝ) * (x * (1 - x) ^ 2)) (3 * r ^ M * (x ^ 2 * (3 - 2 * x)))
    have t3 := abs_add_le (3 * ((1 + 2 * x) * (1 - x) ^ 2))
      (2 * (M : ℝ) * (x * (1 - x) ^ 2))
    linarith
  rw [testYReal_apply]
  exact ((abs_add_le _ _).trans (add_le_add hH hrj)).trans (by linarith)

private lemma testYReal_bndry_abs_le {M : ℕ} (hM : 4 ≤ M) {r : ℝ}
    (hr_abs : |r| ≤ 1) (hrM0 : 0 ≤ r ^ M) (hrM1 : r ^ M ≤ 1)
    (j : Fin (M + 1)) (hj : (j : ℕ) ≤ 2 ∨ M - 2 ≤ (j : ℕ)) :
    |testYReal M r j| ≤ 19 := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  set x : ℝ := (j : ℝ) / (M : ℝ)
  have hjM : 0 ≤ x ∧ x ≤ 1 :=
    ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.2) hMpos.le⟩
  have h1x : 0 ≤ 1 - x ∧ 1 - x ≤ 1 := ⟨by linarith [hjM.2], by linarith [hjM.1]⟩
  have hp1 : 0 ≤ (1 + 2 * x) * (1 - x) ^ 2 := by positivity
  have hp2 : 0 ≤ x ^ 2 * (3 - 2 * x) := by nlinarith [hjM.1, hjM.2]
  have hsum1 : (1 + 2 * x) * (1 - x) ^ 2 + x ^ 2 * (3 - 2 * x) = 1 := by ring
  have ht1 : |3 * ((1 + 2 * x) * (1 - x) ^ 2)| ≤ 3 := by
    rw [abs_of_nonneg (by positivity)]; nlinarith [hp1, hp2, hsum1]
  have ht3 : |3 * r ^ M * (x ^ 2 * (3 - 2 * x))| ≤ 3 := by
    have h1 : x ^ 2 * (3 - 2 * x) ≤ 1 := by linarith [hp1, hsum1]
    rw [abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg hp2]
    nlinarith [hrM0, hrM1, hp2]
  have hsmall : (M : ℝ) * x ≤ 2 ∨ (M : ℝ) * (1 - x) ≤ 2 := by
    rcases hj with hj2 | hjM2
    · left; rw [show (M : ℝ) * x = (j : ℝ) by dsimp [x]; field_simp [hMne]]
      exact_mod_cast hj2
    · right
      have hj_le : (j : ℕ) ≤ M := Nat.le_of_lt_succ j.2
      have hMx : (M : ℝ) * (1 - x) = ((M - (j : ℕ) : ℕ) : ℝ) := by
        dsimp [x]; rw [Nat.cast_sub hj_le]; field_simp [hMne]
      rw [hMx]; exact_mod_cast (by omega : M - (j : ℕ) ≤ 2)
  have ht2 : |2 * (M : ℝ) * (x * (1 - x) ^ 2)| ≤ 4 := by
    rw [abs_of_nonneg (by positivity)]
    rcases hsmall with hmx | hm1x
    · have hpow : (1 - x) ^ 2 ≤ 1 := by nlinarith [h1x.1, h1x.2]
      calc 2 * (M : ℝ) * (x * (1 - x) ^ 2) = 2 * ((M : ℝ) * x) * (1 - x) ^ 2 := by ring
        _ ≤ 2 * 2 * 1 := mul_le_mul (by linarith) hpow (sq_nonneg _) (by norm_num)
        _ = 4 := by norm_num
    · calc 2 * (M : ℝ) * (x * (1 - x) ^ 2) = 2 * ((M : ℝ) * (1 - x)) * (x * (1 - x)) := by ring
        _ ≤ 2 * 2 * (1 * 1) := mul_le_mul (by linarith)
            (mul_le_mul hjM.2 h1x.2 h1x.1 zero_le_one) (mul_nonneg hjM.1 h1x.1) (by norm_num)
        _ = 4 := by norm_num
  have ht4 : |2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1))| ≤ 4 := by
    have hpos_rhs : 0 ≤ 2 * (M : ℝ) * r ^ M * (x ^ 2 * (1 - x)) :=
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * M) hrM0)
        (mul_nonneg (sq_nonneg x) h1x.1)
    have habs : |2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1))| =
        2 * (M : ℝ) * r ^ M * (x ^ 2 * (1 - x)) := by
      rw [show 2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1)) =
          -(2 * (M : ℝ) * r ^ M * (x ^ 2 * (1 - x))) by ring,
        abs_neg, abs_of_nonneg hpos_rhs]
    rw [habs]
    rcases hsmall with hmx | hm1x
    · calc 2 * (M : ℝ) * r ^ M * (x ^ 2 * (1 - x)) =
            (2 * ((M : ℝ) * x)) * (r ^ M * (x * (1 - x))) := by ring
        _ ≤ (2 * 2) * (1 * (1 * 1)) := mul_le_mul (by linarith)
            (mul_le_mul hrM1 (mul_le_mul hjM.2 h1x.2 h1x.1 zero_le_one)
              (mul_nonneg hjM.1 h1x.1) zero_le_one)
            (mul_nonneg hrM0 (mul_nonneg hjM.1 h1x.1)) (by norm_num)
        _ = 4 := by norm_num
    · have hsq : x ^ 2 ≤ 1 := by nlinarith [hjM.1, hjM.2]
      calc 2 * (M : ℝ) * r ^ M * (x ^ 2 * (1 - x)) =
            (2 * ((M : ℝ) * (1 - x))) * (r ^ M * x ^ 2) := by ring
        _ ≤ (2 * 2) * (1 * 1) := mul_le_mul (by linarith)
            (mul_le_mul hrM1 hsq (sq_nonneg x) zero_le_one)
            (mul_nonneg hrM0 (sq_nonneg x)) (by norm_num)
        _ = 4 := by norm_num
  have hrj : |r ^ (j : ℕ)| ≤ 1 := by
    rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg r) hr_abs _).trans_eq (one_pow _)
  have hH : |testH M (r ^ M) j| ≤ 14 := by
    rw [testH_apply]
    change |3 * ((1 + 2 * x) * (1 - x) ^ 2) + 2 * (M : ℝ) * (x * (1 - x) ^ 2) +
        3 * r ^ M * (x ^ 2 * (3 - 2 * x)) - 2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1))| ≤ _
    have t1 := abs_sub (3 * ((1 + 2 * x) * (1 - x) ^ 2) +
        2 * (M : ℝ) * (x * (1 - x) ^ 2) + 3 * r ^ M * (x ^ 2 * (3 - 2 * x)))
      (2 * (M : ℝ) * r ^ M * (x ^ 2 * (x - 1)))
    have t2 := abs_add_le (3 * ((1 + 2 * x) * (1 - x) ^ 2) +
        2 * (M : ℝ) * (x * (1 - x) ^ 2)) (3 * r ^ M * (x ^ 2 * (3 - 2 * x)))
    have t3 := abs_add_le (3 * ((1 + 2 * x) * (1 - x) ^ 2))
      (2 * (M : ℝ) * (x * (1 - x) ^ 2))
    linarith
  rw [testYReal_apply]
  exact ((abs_add_le _ _).trans (add_le_add hH hrj)).trans (by norm_num)

private lemma d2Real_testYReal_bndry_abs_le {M : ℕ} (hM : 4 ≤ M) {r : ℝ}
    (hr_abs : |r| ≤ 1) (hrM0 : 0 ≤ r ^ M) (hrM1 : r ^ M ≤ 1)
    (i : Fin (M + 1)) (hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = M - 1 ∨ (i : ℕ) = M) :
    |d2Real M (testYReal M r) i| ≤ 76 * (M : ℝ) ^ 2 := by
  have hze : ∀ k : ℤ, k = (i : ℤ) + 1 ∨ k = (i : ℤ) - 1 →
      |zeroExtendReal M (testYReal M r) k| ≤ 19 := fun k hk ↦ by
    rw [zeroExtendReal_apply]; split_ifs with hmem
    · refine testYReal_bndry_abs_le hM hr_abs hrM0 hrM1 ⟨k.toNat, by omega⟩ ?_
      change k.toNat ≤ 2 ∨ M - 2 ≤ k.toNat; omega
    · norm_num
  have hi19 : |testYReal M r i| ≤ 19 := testYReal_bndry_abs_le hM hr_abs hrM0 hrM1 i (by omega)
  have h1 := hze ((i : ℤ) + 1) (Or.inl rfl)
  have h2 := hze ((i : ℤ) - 1) (Or.inr rfl)
  rw [d2Real_apply, abs_mul, abs_of_nonneg (sq_nonneg (M : ℝ))]
  have hnum : |zeroExtendReal M (testYReal M r) ((i : ℤ) + 1) - 2 * testYReal M r i +
      zeroExtendReal M (testYReal M r) ((i : ℤ) - 1)| ≤ 76 := by
    have t1 := abs_add_le (zeroExtendReal M (testYReal M r) ((i : ℤ) + 1) - 2 * testYReal M r i)
      (zeroExtendReal M (testYReal M r) ((i : ℤ) - 1))
    have t2 := abs_sub (zeroExtendReal M (testYReal M r) ((i : ℤ) + 1)) (2 * testYReal M r i)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
    linarith
  exact mul_le_mul_of_nonneg_right hnum (sq_nonneg _)

private lemma d3Real_testYReal_bndry_abs_le {M : ℕ} (hM6 : 6 ≤ M) {c r : ℝ} (hc0 : 0 < c)
    (hr_eq : r = -1 + c / (M : ℝ)) (hr_abs : |r| ≤ 1) (hrM0 : 0 ≤ r ^ M) (hrM1 : r ^ M ≤ 1)
    (i : Fin (M + 1)) (hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = M - 1 ∨ (i : ℕ) = M) :
    |d3Real M (testYReal M r) i| ≤ (1500 + 20 * c + 20 * c ^ 2 + 10 * c ^ 3) * (M : ℝ) ^ 2 := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hM_ge6 : (6 : ℝ) ≤ M := by exact_mod_cast hM6
  set a₂ : ℝ := -9 + 9 * r ^ M - 4 * (M : ℝ) + 2 * (M : ℝ) * r ^ M
  set a₃ : ℝ := 6 - 6 * r ^ M + 2 * (M : ℝ) - 2 * (M : ℝ) * r ^ M
  set b₂ : ℝ := 9 - 9 * r ^ M + 2 * (M : ℝ) - 4 * (M : ℝ) * r ^ M
  set b₃ : ℝ := -6 + 6 * r ^ M - 2 * (M : ℝ) + 2 * (M : ℝ) * r ^ M
  have ha2M2 : |a₂ * (M : ℝ)| ≤ 9 * (M : ℝ) ^ 2 := by
    have ha2 : |a₂| ≤ 6 * (M : ℝ) + 18 := abs_a2_le M hrM0 hrM1
    have : |a₂| ≤ 9 * (M : ℝ) := by linarith
    rw [abs_mul, abs_of_pos hMpos]; nlinarith
  have ha3M2 : |a₃| ≤ (M : ℝ) ^ 2 := by
    have ha3 : |a₃| ≤ 4 * (M : ℝ) + 12 := abs_a3_le M hrM0 hrM1
    have : |a₃| ≤ 6 * (M : ℝ) := by linarith
    nlinarith
  have hb2M2 : |b₂ * (M : ℝ)| ≤ 9 * (M : ℝ) ^ 2 := by
    have hb2 : |b₂| ≤ 6 * (M : ℝ) + 18 := abs_b2_le M hrM0 hrM1
    have : |b₂| ≤ 9 * (M : ℝ) := by linarith
    rw [abs_mul, abs_of_pos hMpos]; nlinarith
  have hb3M2 : |b₃| ≤ (M : ℝ) ^ 2 := by
    have hb3 : |b₃| ≤ 4 * (M : ℝ) + 12 := abs_b3_le M hrM0 hrM1
    have : |b₃| ≤ 6 * (M : ℝ) := by linarith
    nlinarith
  set t : ℝ := c / (M : ℝ)
  have hr_t : r = -1 + t := hr_eq
  have htcM : t * (M : ℝ) = c := div_mul_cancel₀ c hMne
  have htc_M2 : t * (M : ℝ) ^ 3 = c * (M : ℝ) ^ 2 := by
    calc t * (M : ℝ) ^ 3 = (t * (M : ℝ)) * (M : ℝ) ^ 2 := by ring
      _ = c * (M : ℝ) ^ 2 := by rw [htcM]
  have ht2_M2 : t ^ 2 * (M : ℝ) ^ 3 = c ^ 2 * (M : ℝ) := by
    calc t ^ 2 * (M : ℝ) ^ 3 = (t * (M : ℝ)) ^ 2 * (M : ℝ) := by ring
      _ = c ^ 2 * (M : ℝ) := by rw [htcM]
  have ht3_M2 : t ^ 3 * (M : ℝ) ^ 3 = c ^ 3 := by
    calc t ^ 3 * (M : ℝ) ^ 3 = (t * (M : ℝ)) ^ 3 := by ring
      _ = c ^ 3 := by rw [htcM]
  have hM_le_sq : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have h1_le_sq : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have hc2_M2 : c ^ 2 * (M : ℝ) ≤ c ^ 2 * (M : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left hM_le_sq (sq_nonneg c)
  have hc3_M2 : c ^ 3 ≤ c ^ 3 * (M : ℝ) ^ 2 :=
    le_mul_of_one_le_right (pow_nonneg hc0.le 3) h1_le_sq
  have hM2_nn : 0 ≤ (M : ℝ) ^ 2 := sq_nonneg _
  have hcM2_nn : 0 ≤ c * (M : ℝ) ^ 2 := mul_nonneg hc0.le hM2_nn
  have hc2M2_nn : 0 ≤ c ^ 2 * (M : ℝ) ^ 2 := mul_nonneg (sq_nonneg c) hM2_nn
  have hc3M2_nn : 0 ≤ c ^ 3 * (M : ℝ) ^ 2 := mul_nonneg (pow_nonneg hc0.le 3) hM2_nn
  have hrhs_eq : (1500 + 20 * c + 20 * c ^ 2 + 10 * c ^ 3) * (M : ℝ) ^ 2 =
      1500 * (M : ℝ) ^ 2 + 20 * (c * (M : ℝ) ^ 2) + 20 * (c ^ 2 * (M : ℝ) ^ 2) +
        10 * (c ^ 3 * (M : ℝ) ^ 2) := by ring
  rcases hi with h0 | h1 | hMm1 | hM_eq
  · have hp2 : zeroExtendReal M (testYReal M r) ((i : ℤ) + 2) = testYReal M r ⟨2, by omega⟩ := by
      rw [show (i : ℤ) + 2 = ((2 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hp1 : zeroExtendReal M (testYReal M r) ((i : ℤ) + 1) = testYReal M r ⟨1, by omega⟩ := by
      rw [show (i : ℤ) + 1 = ((1 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hm1 : zeroExtendReal M (testYReal M r) ((i : ℤ) - 1) = 0 :=
      zeroExtendReal_of_neg _ _ (by omega)
    have hm2 : zeroExtendReal M (testYReal M r) ((i : ℤ) - 2) = 0 :=
      zeroExtendReal_of_neg _ _ (by omega)
    have hid : d3Real M (testYReal M r) i = -2 * c * (M : ℝ) ^ 2 + c ^ 2 * (M : ℝ) / 2 +
        a₂ * (M : ℝ) + 3 * a₃ := by
      rw [d3Real_apply, hp2, hp1, hm1, hm2]
      simp only [testYReal_apply]
      have hpoly : (testH M (r ^ M) 2 / 2 - testH M (r ^ M) 1) * (M : ℝ) ^ 3 =
          -(3 / 2) * (M : ℝ) ^ 3 + a₂ * (M : ℝ) + 3 * a₃ := by
        dsimp only [a₂, a₃]; simp only [testH_eq_poly]; field_simp [hMne]; ring
      have hgeom : (r ^ 2 / 2 - r ^ 1) * (M : ℝ) ^ 3 =
          (3 / 2) * (M : ℝ) ^ 3 - 2 * (t * (M : ℝ) ^ 3) + (t ^ 2 * (M : ℝ) ^ 3) / 2 := by
        rw [hr_t]; ring
      calc ((testH M (r ^ M) 2 + r ^ 2) / 2 - (testH M (r ^ M) 1 + r ^ 1) + 0 - 0 / 2) *
            (M : ℝ) ^ 3
          = (testH M (r ^ M) 2 / 2 - testH M (r ^ M) 1) * (M : ℝ) ^ 3 +
              (r ^ 2 / 2 - r ^ 1) * (M : ℝ) ^ 3 := by ring
        _ = _ := by rw [hpoly, hgeom, htc_M2, ht2_M2]; ring
    rw [hid]
    calc |-2 * c * (M : ℝ) ^ 2 + c ^ 2 * (M : ℝ) / 2 + a₂ * (M : ℝ) + 3 * a₃|
        ≤ |-2 * c * (M : ℝ) ^ 2 + c ^ 2 * (M : ℝ) / 2 + a₂ * (M : ℝ)| + |3 * a₃| :=
          abs_add_le _ _
      _ ≤ |-2 * c * (M : ℝ) ^ 2 + c ^ 2 * (M : ℝ) / 2| + |a₂ * (M : ℝ)| + |3 * a₃| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |-2 * c * (M : ℝ) ^ 2| + |c ^ 2 * (M : ℝ) / 2| + |a₂ * (M : ℝ)| + |3 * a₃| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ = 2 * (c * (M : ℝ) ^ 2) + (1 / 2) * (c ^ 2 * (M : ℝ)) + |a₂ * (M : ℝ)| + 3 * |a₃| := by
          rw [show |-2 * c * (M : ℝ) ^ 2| = 2 * (c * (M : ℝ) ^ 2) by
              rw [show -2 * c * (M : ℝ) ^ 2 = -(2 * (c * (M : ℝ) ^ 2)) by ring,
                abs_neg, abs_of_nonneg (by positivity)],
            abs_of_nonneg (by positivity : 0 ≤ c ^ 2 * (M : ℝ) / 2),
            show |3 * a₃| = 3 * |a₃| by rw [abs_mul, abs_of_pos (by norm_num)]]; ring
      _ ≤ 2 * (c * (M : ℝ) ^ 2) + (1 / 2) * (c ^ 2 * (M : ℝ) ^ 2) + 9 * (M : ℝ) ^ 2 +
            3 * (M : ℝ) ^ 2 := by gcongr
      _ ≤ (1500 + 20 * c + 20 * c ^ 2 + 10 * c ^ 3) * (M : ℝ) ^ 2 := by
          rw [hrhs_eq]; linarith [hM2_nn, hcM2_nn, hc2M2_nn, hc3M2_nn]
  · have hp2 : zeroExtendReal M (testYReal M r) ((i : ℤ) + 2) = testYReal M r ⟨3, by omega⟩ := by
      rw [show (i : ℤ) + 2 = ((3 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hp1 : zeroExtendReal M (testYReal M r) ((i : ℤ) + 1) = testYReal M r ⟨2, by omega⟩ := by
      rw [show (i : ℤ) + 1 = ((2 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hm1 : zeroExtendReal M (testYReal M r) ((i : ℤ) - 1) = testYReal M r ⟨0, by omega⟩ := by
      rw [show (i : ℤ) - 1 = ((0 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hm2 : zeroExtendReal M (testYReal M r) ((i : ℤ) - 2) = 0 :=
      zeroExtendReal_of_neg _ _ (by omega)
    have hid : d3Real M (testYReal M r) i = (7 / 2) * c * (M : ℝ) ^ 2 - (5 / 2) * c ^ 2 * (M : ℝ) +
        (1 / 2) * c ^ 3 + a₂ * (M : ℝ) / 2 + (11 / 2) * a₃ := by
      rw [d3Real_apply, hp2, hp1, hm1, hm2]
      simp only [testYReal_apply]
      have hpoly : (testH M (r ^ M) 3 / 2 - testH M (r ^ M) 2 + testH M (r ^ M) 0) * (M : ℝ) ^ 3 =
          (M : ℝ) ^ 3 / 2 + a₂ * (M : ℝ) / 2 + (11 / 2) * a₃ := by
        dsimp only [a₂, a₃]; simp only [testH_eq_poly]; field_simp [hMne]; ring
      have hgeom : (r ^ 3 / 2 - r ^ 2 + r ^ 0) * (M : ℝ) ^ 3 =
          -(M : ℝ) ^ 3 / 2 + (7 / 2) * (t * (M : ℝ) ^ 3) - (5 / 2) * (t ^ 2 * (M : ℝ) ^ 3) +
            (1 / 2) * (t ^ 3 * (M : ℝ) ^ 3) := by rw [hr_t]; ring
      calc ((testH M (r ^ M) 3 + r ^ 3) / 2 - (testH M (r ^ M) 2 + r ^ 2) +
            (testH M (r ^ M) 0 + r ^ 0) - 0 / 2) * (M : ℝ) ^ 3
          = (testH M (r ^ M) 3 / 2 - testH M (r ^ M) 2 + testH M (r ^ M) 0) * (M : ℝ) ^ 3 +
              (r ^ 3 / 2 - r ^ 2 + r ^ 0) * (M : ℝ) ^ 3 := by ring
        _ = _ := by rw [hpoly, hgeom, htc_M2, ht2_M2, ht3_M2]; ring
    rw [hid]
    calc |(7 / 2) * c * (M : ℝ) ^ 2 - (5 / 2) * c ^ 2 * (M : ℝ) + (1 / 2) * c ^ 3 +
            a₂ * (M : ℝ) / 2 + (11 / 2) * a₃|
        ≤ |(7 / 2) * c * (M : ℝ) ^ 2 - (5 / 2) * c ^ 2 * (M : ℝ) + (1 / 2) * c ^ 3 +
            a₂ * (M : ℝ) / 2| + |(11 / 2) * a₃| := abs_add_le _ _
      _ ≤ |(7 / 2) * c * (M : ℝ) ^ 2 - (5 / 2) * c ^ 2 * (M : ℝ) + (1 / 2) * c ^ 3| +
            |a₂ * (M : ℝ) / 2| + |(11 / 2) * a₃| := add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |(7 / 2) * c * (M : ℝ) ^ 2 - (5 / 2) * c ^ 2 * (M : ℝ)| + |(1 / 2) * c ^ 3| +
            |a₂ * (M : ℝ) / 2| + |(11 / 2) * a₃| :=
          add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
      _ ≤ |(7 / 2) * c * (M : ℝ) ^ 2| + |(5 / 2) * c ^ 2 * (M : ℝ)| + |(1 / 2) * c ^ 3| +
            |a₂ * (M : ℝ) / 2| + |(11 / 2) * a₃| :=
          add_le_add (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) le_rfl
      _ = (7 / 2) * (c * (M : ℝ) ^ 2) + (5 / 2) * (c ^ 2 * (M : ℝ)) + (1 / 2) * c ^ 3 +
            |a₂ * (M : ℝ)| / 2 + (11 / 2) * |a₃| := by
          rw [abs_of_nonneg (by positivity : 0 ≤ (7 / 2) * c * (M : ℝ) ^ 2),
            abs_of_nonneg (by positivity : 0 ≤ (5 / 2) * c ^ 2 * (M : ℝ)),
            abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * c ^ 3),
            show |a₂ * (M : ℝ) / 2| = |a₂ * (M : ℝ)| / 2 by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
            show |(11 / 2) * a₃| = (11 / 2) * |a₃| by rw [abs_mul, abs_of_pos (by norm_num)]]
          ring
      _ ≤ (7 / 2) * (c * (M : ℝ) ^ 2) + (5 / 2) * (c ^ 2 * (M : ℝ) ^ 2) +
            (1 / 2) * (c ^ 3 * (M : ℝ) ^ 2) + (9 * (M : ℝ) ^ 2) / 2 + (11 / 2) * (M : ℝ) ^ 2 := by
          gcongr
      _ ≤ (1500 + 20 * c + 20 * c ^ 2 + 10 * c ^ 3) * (M : ℝ) ^ 2 := by
          rw [hrhs_eq]; linarith [hM2_nn, hcM2_nn, hc2M2_nn, hc3M2_nn]
  · set z : ℝ := r ^ (M - 3)
    have hz_abs : |z| ≤ 1 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg r) hr_abs _).trans_eq (one_pow _)
    have hzM : r ^ M = z * r ^ 3 := by rw [show M = (M - 3) + 3 by omega, pow_add]
    have hzMm2 : r ^ (M - 2) = z * r := by rw [show M - 2 = (M - 3) + 1 by omega, pow_succ]
    have hzMm3 : r ^ (M - 3) = z := rfl
    have hp2 : zeroExtendReal M (testYReal M r) ((i : ℤ) + 2) = 0 :=
      zeroExtendReal_of_gt _ _ (by omega)
    have hp1 : zeroExtendReal M (testYReal M r) ((i : ℤ) + 1) = testYReal M r ⟨M, by omega⟩ := by
      rw [show (i : ℤ) + 1 = (M : ℤ) by omega, zeroExtendReal_of_nat _ _ le_rfl]
    have hm1 : zeroExtendReal M (testYReal M r) ((i : ℤ) - 1) =
        testYReal M r ⟨M - 2, by omega⟩ := by
      rw [show (i : ℤ) - 1 = ((M - 2 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hm2 : zeroExtendReal M (testYReal M r) ((i : ℤ) - 2) =
        testYReal M r ⟨M - 3, by omega⟩ := by
      rw [show (i : ℤ) - 2 = ((M - 3 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hid : d3Real M (testYReal M r) i =
        z * (-(7 / 2) * c * (M : ℝ) ^ 2 + (9 / 2) * c ^ 2 * (M : ℝ) - (3 / 2) * c ^ 3) -
          b₂ * (M : ℝ) / 2 - (11 / 2) * b₃ := by
      rw [d3Real_apply, hp2, hp1, hm1, hm2]
      simp only [testYReal_apply]
      have hpoly : (-testH M (r ^ M) M + testH M (r ^ M) (M - 2) -
            testH M (r ^ M) (M - 3) / 2) * (M : ℝ) ^ 3 =
          -(1 / 2) * (r ^ M * (M : ℝ) ^ 3) - b₂ * (M : ℝ) / 2 - (11 / 2) * b₃ := by
        have hM0 := testH_rev_poly M (r ^ M) 0 (by omega) (by omega)
        have hM2 := testH_rev_poly M (r ^ M) 2 (by omega) (by omega)
        have hM3 := testH_rev_poly M (r ^ M) 3 (by omega) (by omega)
        simp only [Nat.sub_zero] at hM0
        rw [hM0, hM2, hM3]; dsimp only [b₂, b₃]; field_simp [hMne]; ring
      have hgeom : (-r ^ M + r ^ (M - 2) - r ^ (M - 3) / 2) * (M : ℝ) ^ 3 -
          (1 / 2) * (r ^ M * (M : ℝ) ^ 3) =
          z * (-(7 / 2) * (t * (M : ℝ) ^ 3) + (9 / 2) * (t ^ 2 * (M : ℝ) ^ 3) -
            (3 / 2) * (t ^ 3 * (M : ℝ) ^ 3)) := by rw [hzM, hzMm2, hzMm3, hr_t]; ring
      calc ((0 / 2 - (testH M (r ^ M) M + r ^ M) + (testH M (r ^ M) (M - 2) + r ^ (M - 2)) -
            (testH M (r ^ M) (M - 3) + r ^ (M - 3)) / 2) * (M : ℝ) ^ 3)
          = ((-testH M (r ^ M) M + testH M (r ^ M) (M - 2) -
              testH M (r ^ M) (M - 3) / 2) * (M : ℝ) ^ 3) +
              (-r ^ M + r ^ (M - 2) - r ^ (M - 3) / 2) * (M : ℝ) ^ 3 := by ring
        _ = ((-r ^ M + r ^ (M - 2) - r ^ (M - 3) / 2) * (M : ℝ) ^ 3 -
              (1 / 2) * (r ^ M * (M : ℝ) ^ 3)) - b₂ * (M : ℝ) / 2 - (11 / 2) * b₃ := by
            rw [hpoly]; ring
        _ = _ := by rw [hgeom, htc_M2, ht2_M2, ht3_M2]; ring
    rw [hid]
    have hz_abs_term :
        |z * (-(7 / 2) * c * (M : ℝ) ^ 2 + (9 / 2) * c ^ 2 * (M : ℝ) - (3 / 2) * c ^ 3)| ≤
          (7 / 2) * (c * (M : ℝ) ^ 2) + (9 / 2) * (c ^ 2 * (M : ℝ)) + (3 / 2) * c ^ 3 := by
      have hlin : |-(7 / 2) * c * (M : ℝ) ^ 2 + (9 / 2) * c ^ 2 * (M : ℝ) - (3 / 2) * c ^ 3| ≤
          (7 / 2) * (c * (M : ℝ) ^ 2) + (9 / 2) * (c ^ 2 * (M : ℝ)) + (3 / 2) * c ^ 3 := by
        calc |-(7 / 2) * c * (M : ℝ) ^ 2 + (9 / 2) * c ^ 2 * (M : ℝ) - (3 / 2) * c ^ 3|
            ≤ |-(7 / 2) * c * (M : ℝ) ^ 2 + (9 / 2) * c ^ 2 * (M : ℝ)| + |(3 / 2) * c ^ 3| :=
              abs_sub _ _
          _ ≤ |-(7 / 2) * c * (M : ℝ) ^ 2| + |(9 / 2) * c ^ 2 * (M : ℝ)| + |(3 / 2) * c ^ 3| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = _ := by
              rw [show -(7 / 2) * c * (M : ℝ) ^ 2 = -((7 / 2) * c * (M : ℝ) ^ 2) by ring, abs_neg,
                abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
                abs_of_nonneg (by positivity)]; ring
      rw [abs_mul]
      exact (mul_le_mul hz_abs hlin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc |z * (-(7 / 2) * c * (M : ℝ) ^ 2 + (9 / 2) * c ^ 2 * (M : ℝ) - (3 / 2) * c ^ 3) -
            b₂ * (M : ℝ) / 2 - (11 / 2) * b₃|
        ≤ |z * (-(7 / 2) * c * (M : ℝ) ^ 2 + (9 / 2) * c ^ 2 * (M : ℝ) - (3 / 2) * c ^ 3) -
            b₂ * (M : ℝ) / 2| + |(11 / 2) * b₃| := abs_sub _ _
      _ ≤ |z * (-(7 / 2) * c * (M : ℝ) ^ 2 + (9 / 2) * c ^ 2 * (M : ℝ) - (3 / 2) * c ^ 3)| +
            |b₂ * (M : ℝ) / 2| + |(11 / 2) * b₃| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ (7 / 2) * (c * (M : ℝ) ^ 2) + (9 / 2) * (c ^ 2 * (M : ℝ)) + (3 / 2) * c ^ 3 +
            |b₂ * (M : ℝ)| / 2 + (11 / 2) * |b₃| := by
          rw [show |b₂ * (M : ℝ) / 2| = |b₂ * (M : ℝ)| / 2 by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
            show |(11 / 2) * b₃| = (11 / 2) * |b₃| by rw [abs_mul, abs_of_pos (by norm_num)]]
          gcongr
      _ ≤ (7 / 2) * (c * (M : ℝ) ^ 2) + (9 / 2) * (c ^ 2 * (M : ℝ) ^ 2) +
            (3 / 2) * (c ^ 3 * (M : ℝ) ^ 2) + (9 * (M : ℝ) ^ 2) / 2 + (11 / 2) * (M : ℝ) ^ 2 := by
          gcongr
      _ ≤ (1500 + 20 * c + 20 * c ^ 2 + 10 * c ^ 3) * (M : ℝ) ^ 2 := by
          rw [hrhs_eq]; linarith [hM2_nn, hcM2_nn, hc2M2_nn, hc3M2_nn]
  · set z : ℝ := r ^ (M - 3)
    have hz_abs : |z| ≤ 1 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg r) hr_abs _).trans_eq (one_pow _)
    have hzM : r ^ M = z * r ^ 3 := by rw [show M = (M - 3) + 3 by omega, pow_add]
    have hzMm1 : r ^ (M - 1) = z * r ^ 2 := by rw [show M - 1 = (M - 3) + 2 by omega, pow_add]
    have hzMm2 : r ^ (M - 2) = z * r := by rw [show M - 2 = (M - 3) + 1 by omega, pow_succ]
    have hp2 : zeroExtendReal M (testYReal M r) ((i : ℤ) + 2) = 0 :=
      zeroExtendReal_of_gt _ _ (by omega)
    have hp1 : zeroExtendReal M (testYReal M r) ((i : ℤ) + 1) = 0 :=
      zeroExtendReal_of_gt _ _ (by omega)
    have hm1 : zeroExtendReal M (testYReal M r) ((i : ℤ) - 1) =
        testYReal M r ⟨M - 1, by omega⟩ := by
      rw [show (i : ℤ) - 1 = ((M - 1 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hm2 : zeroExtendReal M (testYReal M r) ((i : ℤ) - 2) =
        testYReal M r ⟨M - 2, by omega⟩ := by
      rw [show (i : ℤ) - 2 = ((M - 2 : ℕ) : ℤ) by omega, zeroExtendReal_of_nat _ _ (by omega)]
    have hid : d3Real M (testYReal M r) i =
        z * (2 * c * (M : ℝ) ^ 2 - (7 / 2) * c ^ 2 * (M : ℝ) + (3 / 2) * c ^ 3) -
          b₂ * (M : ℝ) - 3 * b₃ := by
      rw [d3Real_apply, hp2, hp1, hm1, hm2]
      simp only [testYReal_apply]
      have hpoly : (testH M (r ^ M) (M - 1) - testH M (r ^ M) (M - 2) / 2) * (M : ℝ) ^ 3 =
          (3 / 2) * (r ^ M * (M : ℝ) ^ 3) - b₂ * (M : ℝ) - 3 * b₃ := by
        rw [testH_rev_poly M (r ^ M) 1 (by omega) (by omega),
          testH_rev_poly M (r ^ M) 2 (by omega) (by omega)]
        dsimp only [b₂, b₃]; field_simp [hMne]; ring
      have hgeom : (r ^ (M - 1) - r ^ (M - 2) / 2) * (M : ℝ) ^ 3 +
          (3 / 2) * (r ^ M * (M : ℝ) ^ 3) =
          z * (2 * (t * (M : ℝ) ^ 3) - (7 / 2) * (t ^ 2 * (M : ℝ) ^ 3) +
            (3 / 2) * (t ^ 3 * (M : ℝ) ^ 3)) := by rw [hzM, hzMm1, hzMm2, hr_t]; ring
      calc ((0 / 2 - 0 + (testH M (r ^ M) (M - 1) + r ^ (M - 1)) -
            (testH M (r ^ M) (M - 2) + r ^ (M - 2)) / 2) * (M : ℝ) ^ 3)
          = ((testH M (r ^ M) (M - 1) - testH M (r ^ M) (M - 2) / 2) * (M : ℝ) ^ 3) +
              (r ^ (M - 1) - r ^ (M - 2) / 2) * (M : ℝ) ^ 3 := by ring
        _ = ((r ^ (M - 1) - r ^ (M - 2) / 2) * (M : ℝ) ^ 3 + (3 / 2) * (r ^ M * (M : ℝ) ^ 3)) -
              b₂ * (M : ℝ) - 3 * b₃ := by rw [hpoly]; ring
        _ = _ := by rw [hgeom, htc_M2, ht2_M2, ht3_M2]; ring
    rw [hid]
    have hz_abs_term :
        |z * (2 * c * (M : ℝ) ^ 2 - (7 / 2) * c ^ 2 * (M : ℝ) + (3 / 2) * c ^ 3)| ≤
          2 * (c * (M : ℝ) ^ 2) + (7 / 2) * (c ^ 2 * (M : ℝ)) + (3 / 2) * c ^ 3 := by
      have hlin : |2 * c * (M : ℝ) ^ 2 - (7 / 2) * c ^ 2 * (M : ℝ) + (3 / 2) * c ^ 3| ≤
          2 * (c * (M : ℝ) ^ 2) + (7 / 2) * (c ^ 2 * (M : ℝ)) + (3 / 2) * c ^ 3 := by
        calc |2 * c * (M : ℝ) ^ 2 - (7 / 2) * c ^ 2 * (M : ℝ) + (3 / 2) * c ^ 3|
            ≤ |2 * c * (M : ℝ) ^ 2 - (7 / 2) * c ^ 2 * (M : ℝ)| + |(3 / 2) * c ^ 3| :=
              abs_add_le _ _
          _ ≤ |2 * c * (M : ℝ) ^ 2| + |(7 / 2) * c ^ 2 * (M : ℝ)| + |(3 / 2) * c ^ 3| :=
              add_le_add (abs_sub _ _) le_rfl
          _ = _ := by
              rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
                abs_of_nonneg (by positivity)]; ring
      rw [abs_mul]
      exact (mul_le_mul hz_abs hlin (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    calc |z * (2 * c * (M : ℝ) ^ 2 - (7 / 2) * c ^ 2 * (M : ℝ) + (3 / 2) * c ^ 3) -
            b₂ * (M : ℝ) - 3 * b₃|
        ≤ |z * (2 * c * (M : ℝ) ^ 2 - (7 / 2) * c ^ 2 * (M : ℝ) + (3 / 2) * c ^ 3) -
            b₂ * (M : ℝ)| + |3 * b₃| := abs_sub _ _
      _ ≤ |z * (2 * c * (M : ℝ) ^ 2 - (7 / 2) * c ^ 2 * (M : ℝ) + (3 / 2) * c ^ 3)| +
            |b₂ * (M : ℝ)| + |3 * b₃| := add_le_add (abs_sub _ _) le_rfl
      _ ≤ 2 * (c * (M : ℝ) ^ 2) + (7 / 2) * (c ^ 2 * (M : ℝ)) + (3 / 2) * c ^ 3 +
            |b₂ * (M : ℝ)| + 3 * |b₃| := by
          rw [show |3 * b₃| = 3 * |b₃| by rw [abs_mul, abs_of_pos (by norm_num)]]; gcongr
      _ ≤ 2 * (c * (M : ℝ) ^ 2) + (7 / 2) * (c ^ 2 * (M : ℝ) ^ 2) +
            (3 / 2) * (c ^ 3 * (M : ℝ) ^ 2) + 9 * (M : ℝ) ^ 2 + 3 * (M : ℝ) ^ 2 := by gcongr
      _ ≤ (1500 + 20 * c + 20 * c ^ 2 + 10 * c ^ 3) * (M : ℝ) ^ 2 := by
          rw [hrhs_eq]; linarith [hM2_nn, hcM2_nn, hc2M2_nn, hc3M2_nn]

private lemma norm_litA_conjTranspose_testY_interior_le {M : ℕ} (hM6 : 6 ≤ M) {χ γ r : ℝ}
    (hχ : 0 < χ) (hγ : 0 < γ) (hr_eq : r = -1 + (γ / χ) / (M : ℝ))
    (hr_abs : |r| ≤ 1) (hr_sub : |r - 1| ≤ 2) (hrM0 : 0 ≤ r ^ M) (hrM1 : r ^ M ≤ 1)
    (j : Fin (M + 1)) (hj2 : 2 ≤ (j : ℕ)) (hjM : (j : ℕ) ≤ M - 2) :
    ‖((litA M χ γ)ᴴ *ᵥ (fun k ↦ (testYReal M r k : ℂ))) j‖ ≤ litCi γ χ * (M : ℝ) := by
  have hMpos : (0 : ℝ) < M := by positivity
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hj1 : 1 ≤ (j : ℕ) := by omega
  have hjMm1 : (j : ℕ) ≤ M - 1 := by omega
  set c := γ / χ
  set a₂ : ℝ := -9 + 9 * r ^ M - 4 * (M : ℝ) + 2 * (M : ℝ) * r ^ M
  set a₃ : ℝ := 6 - 6 * r ^ M + 2 * (M : ℝ) - 2 * (M : ℝ) * r ^ M
  have ha₂ : |a₂| ≤ 6 * (M : ℝ) + 18 := abs_a2_le M hrM0 hrM1
  have ha₃ : |a₃| ≤ 4 * (M : ℝ) + 12 := abs_a3_le M hrM0 hrM1
  have hy_sum :
      testYReal M r = fun k : Fin (M + 1) ↦ testH M (r ^ M) k + r ^ (k : ℕ) :=
    funext fun k ↦ testYReal_apply M r k
  have hd2_y : d2Real M (testYReal M r) j =
      (2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))) + d2Real M (fun k ↦ r ^ (k : ℕ)) j := by
    rw [hy_sum, d2Real_add, d2Real_testH_eq M (by omega) (r ^ M) j hj1 hjMm1]
  have hd3_y : d3Real M (testYReal M r) j = 6 * a₃ + d3Real M (fun k ↦ r ^ (k : ℕ)) j := by
    rw [hy_sum, d3Real_add, d3Real_testH_eq M (by omega) (r ^ M) j hj2 hjM]
  have hgeom_eq : γ * d2Real M (fun k ↦ r ^ (k : ℕ)) j - χ * d3Real M (fun k ↦ r ^ (k : ℕ)) j =
      r ^ ((j : ℕ) - 2) * χ * (r - 1) ^ 2 * c ^ 2 * (M : ℝ) / 2 := by
    rw [d2Real_geom_eq M r j hj1 hjMm1, d3Real_geom_eq M r j hj2 hjM]
    have hγc : γ = c * χ := (div_mul_cancel₀ γ hχ.ne').symm
    have hpow : r ^ ((j : ℕ) - 1) = r ^ ((j : ℕ) - 2) * r := by
      rw [show (j : ℕ) - 1 = ((j : ℕ) - 2) + 1 by omega, pow_succ]
    rw [hpow, hγc]
    have hsub : (M : ℝ) * (r + 1) = c := by rw [hr_eq]; field_simp [hMne]; ring
    calc c * χ * (r ^ ((j : ℕ) - 2) * r * (r - 1) ^ 2 * (M : ℝ) ^ 2) -
            χ * (r ^ ((j : ℕ) - 2) * ((r ^ 4 - 2 * r ^ 3 + 2 * r - 1) / 2) * (M : ℝ) ^ 3)
        = r ^ ((j : ℕ) - 2) * χ * (r - 1) ^ 2 * (M : ℝ) ^ 2 *
            (c * r - ((r - 1) * ((M : ℝ) * (r + 1))) / 2) := by ring
      _ = r ^ ((j : ℕ) - 2) * χ * (r - 1) ^ 2 * (M : ℝ) ^ 2 * (c * ((r + 1) / 2)) := by
          rw [hsub]; ring
      _ = r ^ ((j : ℕ) - 2) * χ * (r - 1) ^ 2 * c * ((M : ℝ) * (r + 1)) * (M : ℝ) / 2 := by ring
      _ = r ^ ((j : ℕ) - 2) * χ * (r - 1) ^ 2 * c ^ 2 * (M : ℝ) / 2 := by rw [hsub]; ring
  have hgeom_bd :
      |γ * d2Real M (fun k ↦ r ^ (k : ℕ)) j - χ * d3Real M (fun k ↦ r ^ (k : ℕ)) j| ≤
        2 * c ^ 2 * χ * (M : ℝ) := by
    rw [hgeom_eq]
    have hq : |r ^ ((j : ℕ) - 2)| ≤ 1 := by
      rw [abs_pow]; exact (pow_le_pow_left₀ (abs_nonneg r) hr_abs _).trans_eq (one_pow _)
    have hr2 : (r - 1) ^ 2 ≤ 4 := by nlinarith [abs_le.1 hr_sub]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos hχ, abs_of_nonneg (sq_nonneg (r - 1)), abs_of_nonneg (sq_nonneg c),
      abs_of_pos hMpos]
    calc |r ^ ((j : ℕ) - 2)| * χ * (r - 1) ^ 2 * c ^ 2 * (M : ℝ) / 2
        ≤ 1 * χ * 4 * c ^ 2 * (M : ℝ) / 2 := by gcongr
      _ = 2 * c ^ 2 * χ * (M : ℝ) := by ring
  have hd2H_bd : |2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))| ≤ 36 * (M : ℝ) + 108 := by
    have hjM_le : (j : ℝ) / (M : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (by exact_mod_cast Nat.le_of_lt_succ j.2) hMpos.le
    have hjM_nn : 0 ≤ (j : ℝ) / (M : ℝ) := by positivity
    have t1 := abs_add_le (2 * a₂) (6 * a₃ * ((j : ℝ) / (M : ℝ)))
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_nonneg hjM_nn] at t1
    nlinarith
  have hd3H_bd : |6 * a₃| ≤ 24 * (M : ℝ) + 72 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; linarith
  have hsplit : γ * d2Real M (testYReal M r) j - χ * d3Real M (testYReal M r) j =
      γ * (2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))) - χ * (6 * a₃) +
        (γ * d2Real M (fun k ↦ r ^ (k : ℕ)) j - χ * d3Real M (fun k ↦ r ^ (k : ℕ)) j) := by
    rw [hd2_y, hd3_y]; ring
  have hyj_M : |testYReal M r j| ≤ 20 * (M : ℝ) := by
    have hy := testYReal_abs_le (by omega : 1 ≤ M) hr_abs hrM0 hrM1 j
    linarith [show (14 : ℝ) ≤ 16 * (M : ℝ) by linarith]
  have hdiff_bd : |γ * d2Real M (testYReal M r) j - χ * d3Real M (testYReal M r) j| ≤
      (36 * γ + 24 * χ + 2 * c ^ 2 * χ + 108 * γ + 72 * χ) * (M : ℝ) := by
    rw [hsplit]
    have t1 := abs_add_le (γ * (2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ))) - χ * (6 * a₃))
      (γ * d2Real M (fun k ↦ r ^ (k : ℕ)) j - χ * d3Real M (fun k ↦ r ^ (k : ℕ)) j)
    have t2 := abs_sub (γ * (2 * a₂ + 6 * a₃ * ((j : ℝ) / (M : ℝ)))) (χ * (6 * a₃))
    rw [abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos hχ] at t2
    nlinarith
  refine (norm_litA_conjTranspose_ofReal_le M χ γ (testYReal M r) j).trans ?_
  rw [litCi_apply]
  change |testYReal M r j| + |γ * d2Real M (testYReal M r) j - χ * d3Real M (testYReal M r) j| ≤
    (36 * γ + 24 * χ + 2 * c ^ 2 * χ + 108 * γ + 72 * χ + 20) * (M : ℝ)
  linarith

/-- Global `O(M⁴)`, interior `O(M)`, and boundary `O(M²)` bounds for
`(litA (2 * K) χ γ)ᴴ *ᵥ testYReal (2 * K) (-1 + (γ / χ) / (2 * K))`. -/
theorem norm_litA_conjTranspose_testY_bd (K : ℕ) (hK : 3 ≤ K) {χ γ : ℝ}
    (hχ : 0 < χ) (hγ : 0 < γ) (hMc : 4 * (γ / χ) + 4 ≤ ((2 * K : ℕ) : ℝ)) :
    let M : ℕ := 2 * K
    let r : ℝ := -1 + (γ / χ) / (M : ℝ)
    discreteL2Sq ((litA M χ γ)ᴴ *ᵥ (fun j ↦ (testYReal M r j : ℂ))) ≤
      (4 * litCb γ χ ^ 2 + litCi γ χ ^ 2) * (M : ℝ) ^ 4 ∧
      (∀ j : Fin (M + 1), 2 ≤ (j : ℕ) → (j : ℕ) ≤ M - 2 →
        ‖((litA M χ γ)ᴴ *ᵥ (fun j ↦ (testYReal M r j : ℂ))) j‖ ≤ litCi γ χ * (M : ℝ)) ∧
      ‖((litA M χ γ)ᴴ *ᵥ (fun j ↦ (testYReal M r j : ℂ))) ⟨1, by omega⟩‖ ≤
        litCb γ χ * (M : ℝ) ^ 2 := by
  intro M r
  have hM6 : 6 ≤ M := by omega
  have hMpos : (0 : ℝ) < M := by positivity
  have hc0 : 0 < γ / χ := div_pos hγ hχ
  have hcm : (γ / χ) / (M : ℝ) ≤ 1 / 4 := by
    rw [div_le_iff₀ hMpos]; change 4 * (γ / χ) + 4 ≤ (M : ℝ) at hMc; linarith
  have hr_neg : r < 0 := by dsimp only [r]; linarith
  have hr_ge : -1 < r := by dsimp only [r]; linarith [show 0 < (γ / χ) / (M : ℝ) by positivity]
  have hr_abs : |r| ≤ 1 := abs_le.2 ⟨hr_ge.le, by linarith⟩
  have hr_sub : |r - 1| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
  have hrM0 : 0 ≤ r ^ M := by dsimp only [M]; rw [pow_mul]; positivity
  have hrM1 : r ^ M ≤ 1 := by
    calc r ^ M ≤ |r ^ M| := le_abs_self _
      _ = |r| ^ M := abs_pow r M
      _ ≤ 1 ^ M := pow_le_pow_left₀ (abs_nonneg r) hr_abs M
      _ = 1 := one_pow M
  let yC : Fin (M + 1) → ℂ := fun j ↦ (testYReal M r j : ℂ)
  have hint : ∀ j : Fin (M + 1), 2 ≤ (j : ℕ) → (j : ℕ) ≤ M - 2 →
      ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ≤ litCi γ χ * (M : ℝ) := fun j hj2 hjM ↦
    norm_litA_conjTranspose_testY_interior_le hM6 hχ hγ rfl hr_abs hr_sub hrM0 hrM1 j hj2 hjM
  have hbndry_norm : ∀ i : Fin (M + 1),
      (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = M - 1 ∨ (i : ℕ) = M →
        ‖((litA M χ γ)ᴴ *ᵥ yC) i‖ ≤ litCb γ χ * (M : ℝ) ^ 2 := fun i hi ↦ by
    have h1 := norm_litA_conjTranspose_ofReal_le M χ γ (testYReal M r) i
    have h2 : |γ * d2Real M (testYReal M r) i - χ * d3Real M (testYReal M r) i| ≤
        γ * |d2Real M (testYReal M r) i| + χ * |d3Real M (testYReal M r) i| := by
      have t := abs_sub (γ * d2Real M (testYReal M r) i) (χ * d3Real M (testYReal M r) i)
      rw [abs_mul, abs_mul, abs_of_pos hγ, abs_of_pos hχ] at t; exact t
    have hi19 : |testYReal M r i| ≤ 19 :=
      testYReal_bndry_abs_le (by omega) hr_abs hrM0 hrM1 i (by omega)
    have hd2 := d2Real_testYReal_bndry_abs_le (by omega) hr_abs hrM0 hrM1 i hi
    have hd3 := d3Real_testYReal_bndry_abs_le hM6 hc0 rfl hr_abs hrM0 hrM1 i hi
    have hM2_ge1 : (1 : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
      nlinarith
    calc ‖((litA M χ γ)ᴴ *ᵥ yC) i‖
        ≤ |testYReal M r i| + (γ * |d2Real M (testYReal M r) i| +
            χ * |d3Real M (testYReal M r) i|) :=
          h1.trans (add_le_add le_rfl h2)
      _ ≤ 19 * (M : ℝ) ^ 2 + (γ * (76 * (M : ℝ) ^ 2) +
            χ * ((1500 + 20 * (γ / χ) + 20 * (γ / χ) ^ 2 + 10 * (γ / χ) ^ 3) *
              (M : ℝ) ^ 2)) := by
          gcongr; exact (le_mul_of_one_le_right (by norm_num) hM2_ge1).trans' hi19
      _ = litCb γ χ * (M : ℝ) ^ 2 := by rw [litCb_apply]; ring
  refine ⟨?_, hint, hbndry_norm ⟨1, by omega⟩ (Or.inr (Or.inl rfl))⟩
  let B : Finset (Fin (M + 1)) := {0, ⟨1, by omega⟩, ⟨M - 1, by omega⟩, Fin.last M}
  have hB_card : (B.card : ℝ) ≤ 4 := by
    have hc4 : B.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (by simp)))))
    exact_mod_cast hc4
  have hB_sum : ∑ j ∈ B, ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ^ 2 ≤ 4 * litCb γ χ ^ 2 * (M : ℝ) ^ 4 := by
    have hterm : ∀ j ∈ B, ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ^ 2 ≤ litCb γ χ ^ 2 * (M : ℝ) ^ 4 :=
      fun j hj ↦ by
        have hj' : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = M - 1 ∨ (j : ℕ) = M := by
          simp only [B, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero,
            Fin.val_last] at hj; omega
        calc ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ^ 2 ≤ (litCb γ χ * (M : ℝ) ^ 2) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hbndry_norm j hj') 2
          _ = litCb γ χ ^ 2 * (M : ℝ) ^ 4 := by ring
    calc ∑ j ∈ B, ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ^ 2
        ≤ ∑ _ ∈ B, litCb γ χ ^ 2 * (M : ℝ) ^ 4 := Finset.sum_le_sum hterm
      _ = (B.card : ℝ) * (litCb γ χ ^ 2 * (M : ℝ) ^ 4) := by simp
      _ ≤ 4 * (litCb γ χ ^ 2 * (M : ℝ) ^ 4) := mul_le_mul_of_nonneg_right hB_card (by positivity)
      _ = 4 * litCb γ χ ^ 2 * (M : ℝ) ^ 4 := by ring
  have hBc_sum : ∑ j ∈ Bᶜ, ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ^ 2 ≤ litCi γ χ ^ 2 * (M : ℝ) ^ 4 := by
    have hterm : ∀ j ∈ Bᶜ, ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ^ 2 ≤ litCi γ χ ^ 2 * (M : ℝ) ^ 2 :=
      fun j hj ↦ by
        simp only [Finset.mem_compl, B, Finset.mem_insert, Finset.mem_singleton, not_or,
          Fin.ext_iff, Fin.val_zero, Fin.val_last] at hj
        have hj2 : 2 ≤ (j : ℕ) := by omega
        have hjM : (j : ℕ) ≤ M - 2 := by have := Nat.le_of_lt_succ j.2; omega
        calc ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ^ 2 ≤ (litCi γ χ * (M : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hint j hj2 hjM) 2
          _ = litCi γ χ ^ 2 * (M : ℝ) ^ 2 := by ring
    have hcard : (Bᶜ.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      have hc1 : Bᶜ.card ≤ M + 1 :=
        (Finset.card_le_univ Bᶜ).trans_eq (Fintype.card_fin (M + 1))
      have hc2 : M + 1 ≤ M ^ 2 := by rw [sq]; nlinarith
      exact_mod_cast hc1.trans hc2
    calc ∑ j ∈ Bᶜ, ‖((litA M χ γ)ᴴ *ᵥ yC) j‖ ^ 2
        ≤ ∑ _ ∈ Bᶜ, litCi γ χ ^ 2 * (M : ℝ) ^ 2 := Finset.sum_le_sum hterm
      _ = (Bᶜ.card : ℝ) * (litCi γ χ ^ 2 * (M : ℝ) ^ 2) := by simp
      _ ≤ (M : ℝ) ^ 2 * (litCi γ χ ^ 2 * (M : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = litCi γ χ ^ 2 * (M : ℝ) ^ 4 := by ring
  rw [discreteL2Sq_apply, ← Finset.sum_add_sum_compl B]; linarith

end AdjointTestModeBounds

end Papers.arxiv_2406_18793
