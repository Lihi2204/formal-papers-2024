module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Hilgart, Volker Ziegler, "On the
   unique solvability of the simultaneous Pell equations $x^2-ay^2 = 1$ and $z^2-bx^2 = 1$",
   arXiv:2406.06191 (v1), https://arxiv.org/abs/2406.06191v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2406_06191.CertLog
public import Papers.arxiv_2406_06191.CertPQA

/-!
# Binary Pell Exponentiation (`pellUkFast`) and Chebyshev Exponent Reduction (`chebT`)

This module proves:
1. `pellUkFast_lt_pow`, `pell_step_isPellPair`, and `pellPair_eq_two_mul_of_pell_one`: soundness of
   binary exponentiation and single-step recurrence in `ℤ[(M + N √b) / 2]`.
2. `exists_chebT_of_pellOneUnit_power` and `cheb_candidate_exponent_cases`: Chebyshev polynomial
   soundness reducing the exponent `m₁` of a candidate `x_n` to `{1}` or `{1, 2}`.
-/

public section

open Real

namespace Papers.arxiv_2406_06191

/-! ### Part 3: Binary Pell Exponentiation (`pellUkFast_sound`) and Chebyshev Reduction (`chebT`) -/

/-- Half-integer Pell norm-`±4` representation `((u + v √b) / 2) = α`. -/
@[expose] def IsPellPair (b u v : ℕ) (α : ℝ) : Prop :=
  ((u : ℝ) + (v : ℝ) * Real.sqrt b) / 2 = α ∧
    ((u : ℤ) ^ 2 - (b : ℤ) * (v : ℤ) ^ 2 = 4 ∨ (u : ℤ) ^ 2 - (b : ℤ) * (v : ℤ) ^ 2 = -4)

private lemma even_nat_of_sq_even {x : ℕ} (h : (x * x) % 2 = 0) : x % 2 = 0 := by
  have : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases this with h0 | h1
  · exact h0
  · rw [Nat.mul_mod, h1] at h; omega

private lemma pellPair_mul {b u1 v1 u2 v2 : ℕ} {α β : ℝ}
    (h1 : IsPellPair b u1 v1 α) (h2 : IsPellPair b u2 v2 β) :
    IsPellPair b ((u1 * u2 + b * v1 * v2) >>> 1) ((u1 * v2 + v1 * u2) >>> 1) (α * β) := by
  rcases h1 with ⟨heq1, hn1⟩
  rcases h2 with ⟨heq2, hn2⟩
  set A : ℕ := u1 * u2 + b * v1 * v2
  set B : ℕ := u1 * v2 + v1 * u2
  have hnormAB : (A : ℤ) ^ 2 - (b : ℤ) * (B : ℤ) ^ 2 = 16 ∨
      (A : ℤ) ^ 2 - (b : ℤ) * (B : ℤ) ^ 2 = -16 := by
    have hid : (A : ℤ) ^ 2 - (b : ℤ) * (B : ℤ) ^ 2 =
        ((u1 : ℤ) ^ 2 - (b : ℤ) * (v1 : ℤ) ^ 2) *
          ((u2 : ℤ) ^ 2 - (b : ℤ) * (v2 : ℤ) ^ 2) := by
      dsimp [A, B]; ring
    rw [hid]
    rcases hn1 with h1 | h1 <;> rcases hn2 with h2 | h2 <;>
      rw [h1, h2] <;> [left; right; right; left]
      <;> norm_num
  have hpar1 : u1 % 2 = (b * (v1 * v1)) % 2 := by
    have hZ : ((u1 * u1 : ℕ) : ℤ) % 2 = ((b * (v1 * v1) : ℕ) : ℤ) % 2 := by
      have h1 : ((u1 * u1 : ℕ) : ℤ) = (u1 : ℤ) ^ 2 := by push_cast; ring
      have h2 : ((b * (v1 * v1) : ℕ) : ℤ) = (b : ℤ) * (v1 : ℤ) ^ 2 := by push_cast; ring
      rw [h1, h2]; rcases hn1 with h | h <;> omega
    have hN : (u1 * u1) % 2 = (b * (v1 * v1)) % 2 := by exact_mod_cast hZ
    rcases (by omega : u1 % 2 = 0 ∨ u1 % 2 = 1) with hu | hu <;>
      rw [Nat.mul_mod u1 u1, hu] at hN <;> omega
  have hpar2 : u2 % 2 = (b * (v2 * v2)) % 2 := by
    have hZ : ((u2 * u2 : ℕ) : ℤ) % 2 = ((b * (v2 * v2) : ℕ) : ℤ) % 2 := by
      have h1 : ((u2 * u2 : ℕ) : ℤ) = (u2 : ℤ) ^ 2 := by push_cast; ring
      have h2 : ((b * (v2 * v2) : ℕ) : ℤ) = (b : ℤ) * (v2 : ℤ) ^ 2 := by push_cast; ring
      rw [h1, h2]; rcases hn2 with h | h <;> omega
    have hN : (u2 * u2) % 2 = (b * (v2 * v2)) % 2 := by exact_mod_cast hZ
    rcases (by omega : u2 % 2 = 0 ∨ u2 % 2 = 1) with hu | hu <;>
      rw [Nat.mul_mod u2 u2, hu] at hN <;> omega
  have hB_mod2 : B % 2 = 0 := by
    dsimp only [B]
    rw [Nat.add_mod, Nat.mul_mod u1 v2, Nat.mul_mod v1 u2, hpar1, hpar2,
      Nat.mul_mod b (v1 * v1), Nat.mul_mod v1 v1, Nat.mul_mod b (v2 * v2), Nat.mul_mod v2 v2]
    rcases (by omega : b % 2 = 0 ∨ b % 2 = 1) with hb' | hb' <;>
      rcases (by omega : v1 % 2 = 0 ∨ v1 % 2 = 1) with hv1' | hv1' <;>
      rcases (by omega : v2 % 2 = 0 ∨ v2 % 2 = 1) with hv2' | hv2' <;>
      rw [hb', hv1', hv2']
  have hA_mod2 : A % 2 = 0 := by
    apply even_nat_of_sq_even
    have hZ : ((A * A : ℕ) : ℤ) % 2 = 0 := by
      have hBZ : (B : ℤ) % 2 = 0 := by exact_mod_cast hB_mod2
      have hB2 : ((b : ℤ) * (B : ℤ) ^ 2) % 2 = 0 := by
        rw [show (B : ℤ) ^ 2 = (B : ℤ) * (B : ℤ) by ring, Int.mul_emod,
          Int.mul_emod (B : ℤ), hBZ]
        omega
      have hAA : ((A * A : ℕ) : ℤ) = (A : ℤ) ^ 2 := by push_cast; ring
      rw [hAA]
      rcases hnormAB with h | h <;> omega
    exact_mod_cast hZ
  set u' := A >>> 1
  set v' := B >>> 1
  have h2u : 2 * u' = A := by dsimp [u']; rw [Nat.shiftRight_eq_div_pow]; omega
  have h2v : 2 * v' = B := by dsimp [v']; rw [Nat.shiftRight_eq_div_pow]; omega
  refine ⟨?_, ?_⟩
  · rw [← heq1, ← heq2]
    have h2uR : 2 * (u' : ℝ) = (u1 : ℝ) * u2 + (b : ℝ) * v1 * v2 := by
      have : ((2 * u' : ℕ) : ℝ) = (A : ℝ) := by rw [h2u]
      dsimp [A] at this; push_cast at this; linarith
    have h2vR : 2 * (v' : ℝ) = (u1 : ℝ) * v2 + (v1 : ℝ) * u2 := by
      have : ((2 * v' : ℕ) : ℝ) = (B : ℝ) := by rw [h2v]
      dsimp [B] at this; push_cast at this; linarith
    have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
    linear_combination h2uR / 4 + h2vR * Real.sqrt b / 4 -
      (v1 : ℝ) * (v2 : ℝ) * hsqb / 4
  · have h4 : 4 * ((u' : ℤ) ^ 2 - (b : ℤ) * (v' : ℤ) ^ 2) =
        (A : ℤ) ^ 2 - (b : ℤ) * (B : ℤ) ^ 2 := by
      have huZ : 2 * (u' : ℤ) = (A : ℤ) := by exact_mod_cast h2u
      have hvZ : 2 * (v' : ℤ) = (B : ℤ) := by exact_mod_cast h2v
      calc 4 * ((u' : ℤ) ^ 2 - (b : ℤ) * (v' : ℤ) ^ 2)
          = (2 * (u' : ℤ)) ^ 2 - (b : ℤ) * (2 * (v' : ℤ)) ^ 2 := by ring
        _ = (A : ℤ) ^ 2 - (b : ℤ) * (B : ℤ) ^ 2 := by rw [huZ, hvZ]
    rcases hnormAB with h | h <;> [left; right] <;> omega

private lemma pellPair_sq {b u v : ℕ} {α : ℝ} (h : IsPellPair b u v α) :
    IsPellPair b ((u * u + b * v * v) >>> 1) (u * v) (α ^ 2) := by
  have hm := pellPair_mul h h
  have hv_eq : (u * v + v * u) >>> 1 = u * v := by
    rw [Nat.shiftRight_eq_div_pow, show u * v + v * u = 2 * (u * v) by ring]
    exact Nat.mul_div_right _ (by decide)
  rw [hv_eq, show α * α = α ^ 2 by ring] at hm
  exact hm

private lemma pellPowAux_sound (b : ℕ) :
    ∀ (d k bu bv ru rv : ℕ) (β ρ : ℝ),
      k < 2 ^ d → IsPellPair b bu bv β → IsPellPair b ru rv ρ →
      IsPellPair b (pellPowAux b d k bu bv ru rv).1 (pellPowAux b d k bu bv ru rv).2
        (ρ * β ^ k)
  | 0, k, bu, bv, ru, rv, β, ρ, hk, _, hρ => by
    have hk0 : k = 0 := by omega
    subst hk0; rw [pellPowAux_zero, pow_zero, mul_one]; exact hρ
  | d + 1, k, bu, bv, ru, rv, β, ρ, hk, hβ, hρ => by
    rw [pellPowAux_succ]; dsimp only []
    have hk_div : k >>> 1 < 2 ^ d := by
      rw [Nat.shiftRight_eq_div_pow]; rw [pow_succ'] at hk; omega
    have hβ2 := pellPair_sq hβ
    have hk_decomp : k = 2 * (k >>> 1) + (k &&& 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]; omega
    split_ifs with hodd
    · simp only [beq_iff_eq] at hodd
      have ih := pellPowAux_sound b d (k >>> 1) _ _ _ _ (β ^ 2) (ρ * β) hk_div hβ2
        (pellPair_mul hρ hβ)
      have hpow : ρ * β * (β ^ 2) ^ (k >>> 1) = ρ * β ^ k := by
        conv_rhs => rw [hk_decomp, hodd, pow_add, pow_one, pow_mul]
        ring
      rwa [hpow] at ih
    · have h0 : k &&& 1 = 0 := by
        simp only [beq_iff_eq, Nat.and_one_is_mod] at hodd
        rw [Nat.and_one_is_mod]; omega
      have ih := pellPowAux_sound b d (k >>> 1) _ _ ru rv (β ^ 2) ρ hk_div hβ2 hρ
      have hpow : ρ * (β ^ 2) ^ (k >>> 1) = ρ * β ^ k := by
        conv_rhs => rw [hk_decomp, h0, add_zero, pow_mul]
      rwa [hpow] at ih

/-- **Soundness of `pellUkFast`**:
when `(M, N) = (minPellFourM b, minPellFourN b)` for nonsquare `b ≥ 2` and `1 ≤ k < 128` with
`2 ≤ pellUkFast b M N k`, `((pellUkFast b M N k - 1 : ℕ) : ℝ) < (quadFieldUnit b) ^ k`. -/
theorem pellUkFast_lt_pow {b M N k : ℕ} (hb : 2 ≤ b) (hsq : ¬ IsSquare (b : ℤ))
    (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b)
    (hk1 : 1 ≤ k) (hk128 : k < 128) (huk2 : 2 ≤ pellUkFast b M N k) :
    ((pellUkFast b M N k - 1 : ℕ) : ℝ) < (quadFieldUnit b) ^ k := by
  have hsqN : ¬ IsSquare b := fun ⟨r, hr⟩ ↦ hsq ⟨(r : ℤ), by exact_mod_cast hr⟩
  have hsol0 := isPellFourSol_int_iff.mp (Pell.isPellFourSol_minPellFour_of_not_isSquare hsqN)
  have hbase : IsPellPair b M N (quadFieldUnit b) := by
    rw [hM, hN]
    exact ⟨by rw [quadFieldUnit_def, Pell.quadraticFundamentalUnit_def], hsol0.2.2⟩
  have hone : IsPellPair b 2 0 1 := ⟨by norm_num, Or.inl (by norm_num)⟩
  have hpow := pellPowAux_sound b 7 k M N 2 0 (quadFieldUnit b) 1
    (by omega : k < 2 ^ 7) hbase hone
  rw [one_mul] at hpow
  set uk := (pellPowAux b 7 k M N 2 0).1
  change 2 ≤ uk at huk2
  set vk := (pellPowAux b 7 k M N 2 0).2
  change ((uk - 1 : ℕ) : ℝ) < (quadFieldUnit b) ^ k
  rcases hpow with ⟨heq_pow, hnorm⟩
  have hε1 : 1 < quadFieldUnit b := one_lt_quadFieldUnit hb hsq
  have hpow_gt1 : 1 < (quadFieldUnit b) ^ k := one_lt_pow₀ hε1 (by omega)
  have hsqb : Real.sqrt b ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  have hprod : ((uk : ℝ) + (vk : ℝ) * Real.sqrt b) * ((uk : ℝ) - (vk : ℝ) * Real.sqrt b) ≤ 4 := by
    have hid : ((uk : ℝ) + (vk : ℝ) * Real.sqrt b) * ((uk : ℝ) - (vk : ℝ) * Real.sqrt b) =
        (uk : ℝ) ^ 2 - (b : ℝ) * (vk : ℝ) ^ 2 := by linear_combination -(vk : ℝ) ^ 2 * hsqb
    rw [hid]
    rcases hnorm with h | h
    · have hR : (uk : ℝ) ^ 2 - (b : ℝ) * (vk : ℝ) ^ 2 = 4 := by exact_mod_cast h
      linarith
    · have hR : (uk : ℝ) ^ 2 - (b : ℝ) * (vk : ℝ) ^ 2 = -4 := by exact_mod_cast h
      linarith
  have hsum_gt2 : 2 < (uk : ℝ) + (vk : ℝ) * Real.sqrt b := by linarith
  have hconj_lt2 : (uk : ℝ) - (vk : ℝ) * Real.sqrt b < 2 := by nlinarith
  rw [Nat.cast_sub (by omega : 1 ≤ uk), Nat.cast_one]
  linarith

/-- Soundness of the one-step Pell recurrence `(uk', vk')` used in `candOne` and `step2One`:
if `((uk : ℝ) + (vk : ℝ) * √b) / 2 = (quadFieldUnit b) ^ k` (`IsPellPair b uk vk`), then
`uk' = ((uk * M + b * vk * N) >>> 1)` and `vk' = ((uk * N + vk * M) >>> 1)` satisfy
`IsPellPair b uk' vk' ((quadFieldUnit b) ^ (k + 1))`. -/
lemma pell_step_isPellPair {b M N uk vk k : ℕ} (hsq : ¬ IsSquare (b : ℤ))
    (hM : M = Pell.minPellFourM b) (hN : N = Pell.minPellFourN b)
    (hcurr : IsPellPair b uk vk ((quadFieldUnit b) ^ k)) :
    IsPellPair b ((uk * M + b * vk * N) >>> 1) ((uk * N + vk * M) >>> 1)
      ((quadFieldUnit b) ^ (k + 1)) := by
  have hsqN : ¬ IsSquare b := fun ⟨r, hr⟩ ↦ hsq ⟨(r : ℤ), by exact_mod_cast hr⟩
  have hsol0 := isPellFourSol_int_iff.mp (Pell.isPellFourSol_minPellFour_of_not_isSquare hsqN)
  have hbase : IsPellPair b M N (quadFieldUnit b) := by
    rw [hM, hN]
    exact ⟨by rw [quadFieldUnit_def, Pell.quadraticFundamentalUnit_def], hsol0.2.2⟩
  rw [pow_succ]
  exact pellPair_mul hcurr hbase

/-- When `(z : ℝ) + (x : ℝ) * √b = (quadFieldUnit b) ^ k` and `IsPellPair b uk vk (ε ^ k)` for
nonsquare `b ≥ 2`, `uk = 2 * z` and `vk = 2 * x`. -/
lemma pellPair_eq_two_mul_of_pell_one {b uk vk z x k : ℕ} (hsq : ¬ IsSquare (b : ℤ))
    (hpair : IsPellPair b uk vk ((quadFieldUnit b) ^ k))
    (hpell : (z : ℝ) + (x : ℝ) * Real.sqrt b = (quadFieldUnit b) ^ k) :
    uk = 2 * z ∧ vk = 2 * x := by
  have hirr : Irrational (Real.sqrt b) := by
    simpa using (irrational_sqrt_intCast_iff_of_nonneg (by positivity : (0 : ℤ) ≤ b)).mpr hsq
  have hlin : ((uk : ℝ) - 2 * (z : ℝ)) + ((vk : ℝ) - 2 * (x : ℝ)) * Real.sqrt b = 0 := by
    linarith [hpair.1, hpell]
  have hvk : vk = 2 * x := by
    by_contra hne
    have hq_ne : ((vk : ℚ) - 2 * (x : ℚ)) ≠ 0 := by
      exact_mod_cast (by omega : (vk : ℤ) - 2 * (x : ℤ) ≠ 0)
    have hirr2 : Irrational ((((uk : ℚ) - 2 * (z : ℚ) : ℚ) : ℝ) +
        (((vk : ℚ) - 2 * (x : ℚ) : ℚ) : ℝ) * Real.sqrt b) :=
      (hirr.ratCast_mul hq_ne).ratCast_add ((uk : ℚ) - 2 * (z : ℚ))
    exact hirr2 ⟨0, by push_cast; exact hlin.symm⟩
  rw [hvk] at hlin
  have hukR : (uk : ℝ) = 2 * (z : ℝ) := by push_cast at hlin ⊢; linarith
  exact ⟨by exact_mod_cast hukR, hvk⟩

/-! ### Chebyshev Polynomial `chebT` Soundness -/

private def chebTR : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | n + 2, x => 2 * x * chebTR (n + 1) x - chebTR n x

private lemma chebTR_pow_eq {δ : ℝ} (hδ : δ ≠ 0) :
    ∀ n : ℕ, chebTR n ((δ + δ⁻¹) / 2) = (δ ^ n + (δ⁻¹) ^ n) / 2
  | 0 => by simp [chebTR]
  | 1 => by simp [chebTR]
  | n + 2 => by
    rw [chebTR, chebTR_pow_eq hδ (n + 1), chebTR_pow_eq hδ n]
    have hcancel : δ * δ⁻¹ = 1 := mul_inv_cancel₀ hδ
    calc 2 * ((δ + δ⁻¹) / 2) * ((δ ^ (n + 1) + (δ⁻¹) ^ (n + 1)) / 2) -
          (δ ^ n + (δ⁻¹) ^ n) / 2
        = (δ ^ (n + 2) + (δ⁻¹) ^ (n + 2) +
            (δ * δ⁻¹) * (δ ^ n + (δ⁻¹) ^ n)) / 2 - (δ ^ n + (δ⁻¹) ^ n) / 2 := by ring
      _ = (δ ^ (n + 2) + (δ⁻¹) ^ (n + 2)) / 2 := by rw [hcancel]; ring

private lemma chebTLoop_shift {u : ℕ} (hu : 1 ≤ u) :
    ∀ (k : ℕ) (t0 t1 : ℕ), 1 ≤ t0 → t0 ≤ t1 →
      ∀ j : ℕ, (t0 : ℝ) = chebTR j (u : ℝ) → (t1 : ℝ) = chebTR (j + 1) (u : ℝ) →
        (chebTLoop k u t0 t1 : ℝ) = chebTR (j + 1 + k) (u : ℝ)
  | 0, _, t1, _, _, j, _, ht1 => by rw [chebTLoop_zero]; simpa using ht1
  | k + 1, t0, t1, ht0, hle, j, hj0, hj1 => by
    rw [chebTLoop_succ]
    have h2 : t1 ≤ 2 * u * t1 - t0 := by
      have : 2 * t1 ≤ 2 * u * t1 := by nlinarith
      omega
    have hcast : ((2 * u * t1 - t0 : ℕ) : ℝ) = chebTR (j + 2) (u : ℝ) := by
      rw [Nat.cast_sub (by omega : t0 ≤ 2 * u * t1), chebTR, ← hj0, ← hj1]
      push_cast; ring
    have ih := chebTLoop_shift hu k t1 (2 * u * t1 - t0) (ht0.trans hle) h2 (j + 1) hj1 hcast
    rwa [show j + 1 + 1 + k = j + 1 + (k + 1) by omega] at ih

private lemma chebT_cast_eq {u : ℕ} (hu : 1 ≤ u) (l : ℕ) :
    (chebT l u : ℝ) = chebTR l (u : ℝ) := by
  cases l with
  | zero => simp [chebT_zero, chebTR]
  | succ k =>
    rw [chebT_succ]
    have h := chebTLoop_shift hu k 1 u le_rfl hu 0 (by simp [chebTR]) (by simp [chebTR])
    rwa [Nat.add_comm 1 k] at h

private lemma chebT_eq_pow_cosh {u : ℕ} (hu : 1 ≤ u) (l : ℕ) :
    let δ : ℝ := (u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)
    1 ≤ δ ∧ (δ + δ⁻¹) / 2 = (u : ℝ) ∧ (chebT l u : ℝ) = (δ ^ l + (δ⁻¹) ^ l) / 2 := by
  intro δ
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hsq_nn : 0 ≤ (u : ℝ) ^ 2 - 1 := by nlinarith
  have hs_nn : 0 ≤ Real.sqrt ((u : ℝ) ^ 2 - 1) := Real.sqrt_nonneg _
  have hδ1 : 1 ≤ δ := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := zero_lt_one.trans_le hδ1
  have hinv : δ⁻¹ = (u : ℝ) - Real.sqrt ((u : ℝ) ^ 2 - 1) := by
    symm; apply eq_inv_of_mul_eq_one_left
    dsimp [δ]
    linear_combination -Real.sq_sqrt hsq_nn
  have hhalf : (δ + δ⁻¹) / 2 = (u : ℝ) := by rw [hinv]; dsimp [δ]; ring
  refine ⟨hδ1, hhalf, ?_⟩
  rw [chebT_cast_eq hu l, ← hhalf, chebTR_pow_eq hδ_pos.ne']

lemma chebT_ge_one {u : ℕ} (hu : 1 ≤ u) (l : ℕ) : 1 ≤ chebT l u := by
  obtain ⟨hδ1, _, hpow⟩ := chebT_eq_pow_cosh hu l
  have hδ_pos : 0 < (u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1) := zero_lt_one.trans_le hδ1
  have hp_pos : 0 < ((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ l := pow_pos hδ_pos l
  have hge1 : (1 : ℝ) ≤ (chebT l u : ℝ) := by
    rw [hpow, inv_pow]
    have hsq : 0 ≤ (((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ l - 1) ^ 2 := sq_nonneg _
    have hid : (((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ l +
        (((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ l)⁻¹) / 2 - 1 =
        (((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ l - 1) ^ 2 /
          (2 * ((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ l) := by
      field_simp [hp_pos.ne']; ring
    have hnn : 0 ≤ (((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ l - 1) ^ 2 /
        (2 * ((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ l) :=
      div_nonneg hsq (by positivity)
    linarith only [hid, hnn]
  exact_mod_cast hge1

lemma chebT_mul {u : ℕ} (hu : 1 ≤ u) (p q : ℕ) :
    chebT (p * q) u = chebT p (chebT q u) := by
  obtain ⟨hδ1, _, hpq⟩ := chebT_eq_pow_cosh hu (p * q)
  obtain ⟨_, _, hq⟩ := chebT_eq_pow_cosh hu q
  have hδ_pos : 0 < (u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1) := zero_lt_one.trans_le hδ1
  have hδq_ne : ((u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)) ^ q ≠ 0 := (pow_pos hδ_pos q).ne'
  have hcast : (chebT (p * q) u : ℝ) = (chebT p (chebT q u) : ℝ) := by
    rw [chebT_cast_eq (chebT_ge_one hu q) p, hq, inv_pow, hpq,
      chebTR_pow_eq hδq_ne p, ← inv_pow, ← pow_mul, ← pow_mul, mul_comm q p]
  exact_mod_cast hcast

lemma chebT_strictMono_right {l u₁ u₂ : ℕ} (hl : 1 ≤ l) (hu₁ : 1 ≤ u₁) (hlt : u₁ < u₂) :
    chebT l u₁ < chebT l u₂ := by
  obtain ⟨hδ1, _, hp1⟩ := chebT_eq_pow_cosh hu₁ l
  obtain ⟨_, _, hp2⟩ := chebT_eq_pow_cosh (by omega : 1 ≤ u₂) l
  set δ₁ : ℝ := (u₁ : ℝ) + Real.sqrt ((u₁ : ℝ) ^ 2 - 1)
  set δ₂ : ℝ := (u₂ : ℝ) + Real.sqrt ((u₂ : ℝ) ^ 2 - 1)
  have hu_ltR : (u₁ : ℝ) < (u₂ : ℝ) := by exact_mod_cast hlt
  have hs_le : Real.sqrt ((u₁ : ℝ) ^ 2 - 1) ≤ Real.sqrt ((u₂ : ℝ) ^ 2 - 1) :=
    Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ u₁ by exact_mod_cast hu₁])
  have hδ_lt : δ₁ < δ₂ := by dsimp [δ₁, δ₂]; linarith
  have hpow_lt : δ₁ ^ l < δ₂ ^ l :=
    pow_lt_pow_left₀ hδ_lt (zero_le_one.trans hδ1) (by omega)
  have hp1_ge1 : 1 ≤ δ₁ ^ l := one_le_pow₀ hδ1
  have hp1_pos : 0 < δ₁ ^ l := zero_lt_one.trans_le hp1_ge1
  have hp2_pos : 0 < δ₂ ^ l := hp1_pos.trans hpow_lt
  have hprod_gt1 : 1 < δ₁ ^ l * δ₂ ^ l := by nlinarith
  have hdiff : (chebT l u₂ : ℝ) - (chebT l u₁ : ℝ) =
      (δ₂ ^ l - δ₁ ^ l) * (1 - (δ₁ ^ l * δ₂ ^ l)⁻¹) / 2 := by
    rw [hp1, hp2, inv_pow, inv_pow]
    field_simp [hp1_pos.ne', hp2_pos.ne']; ring
  have hpos : 0 < (chebT l u₂ : ℝ) - (chebT l u₁ : ℝ) := by
    rw [hdiff]
    exact div_pos
      (mul_pos (by linarith) (by linarith [inv_lt_one_of_one_lt₀ hprod_gt1])) zero_lt_two
  have hltR : (chebT l u₁ : ℝ) < (chebT l u₂ : ℝ) := by linarith only [hpos]
  exact_mod_cast hltR

lemma chebT_strictMono_left {u l₁ l₂ : ℕ} (hu : 2 ≤ u) (hlt : l₁ < l₂) :
    chebT l₁ u < chebT l₂ u := by
  obtain ⟨_, _, hp1⟩ := chebT_eq_pow_cosh (by omega : 1 ≤ u) l₁
  obtain ⟨_, _, hp2⟩ := chebT_eq_pow_cosh (by omega : 1 ≤ u) l₂
  set δ : ℝ := (u : ℝ) + Real.sqrt ((u : ℝ) ^ 2 - 1)
  have hδ_gt1 : 1 < δ := by
    dsimp [δ]
    have huR : (2 : ℝ) ≤ u := by exact_mod_cast hu
    have hs : 0 ≤ Real.sqrt ((u : ℝ) ^ 2 - 1) := Real.sqrt_nonneg _
    linarith
  have hδ_pos : 0 < δ := zero_lt_one.trans hδ_gt1
  have hpow_lt : δ ^ l₁ < δ ^ l₂ := pow_lt_pow_right₀ hδ_gt1 hlt
  have hp1_ge1 : 1 ≤ δ ^ l₁ := one_le_pow₀ hδ_gt1.le
  have hp1_pos : 0 < δ ^ l₁ := pow_pos hδ_pos l₁
  have hp2_pos : 0 < δ ^ l₂ := pow_pos hδ_pos l₂
  have hprod_gt1 : 1 < δ ^ l₁ * δ ^ l₂ := by nlinarith
  have hdiff : (chebT l₂ u : ℝ) - (chebT l₁ u : ℝ) =
      (δ ^ l₂ - δ ^ l₁) * (1 - (δ ^ l₁ * δ ^ l₂)⁻¹) / 2 := by
    rw [hp1, hp2, inv_pow, inv_pow]
    field_simp [hp1_pos.ne', hp2_pos.ne']; ring
  have hpos : 0 < (chebT l₂ u : ℝ) - (chebT l₁ u : ℝ) := by
    rw [hdiff]
    exact div_pos
      (mul_pos (by linarith) (by linarith [inv_lt_one_of_one_lt₀ hprod_gt1])) zero_lt_two
  have hltR : (chebT l₁ u : ℝ) < (chebT l₂ u : ℝ) := by linarith only [hpos]
  exact_mod_cast hltR

/-- For any positive Pell-1 solution `(x : ℝ) = ((pellOneUnit a)^m + (pellOneUnit a)^{-m}) / 2`
with `2 ≤ b < a`, `sB1^2 ≤ b + 1`, and `1 ≤ m`, there exists `u₀ ≥ sB1 + 1` such that
`x = chebT m u₀`. -/
theorem exists_chebT_of_pellOneUnit_power {a b sB1 x m : ℕ}
    (hb : 2 ≤ b) (hba : b < a) (hsq_a : ¬ IsSquare (a : ℤ))
    (hsB1 : sB1 * sB1 ≤ b + 1)
    (hx_eq : (x : ℝ) = ((pellOneUnit a) ^ m + (pellOneUnit a) ^ (-(m : ℤ))) / 2) :
    ∃ u₀ : ℕ, sB1 + 1 ≤ u₀ ∧ x = chebT m u₀ := by
  have ha2 : (2 : ℤ) ≤ (a : ℤ) := by exact_mod_cast (by omega : 2 ≤ a)
  -- Express pellOneUnit a = u₀ + v₀ √a for a positive Pell-1 solution (u₀, v₀):
  have hex_uv : ∃ u₀ v₀ : ℕ, 1 ≤ u₀ ∧ 1 ≤ v₀ ∧ u₀ ^ 2 = a * v₀ ^ 2 + 1 ∧
      pellOneUnit a = (u₀ : ℝ) + (v₀ : ℝ) * Real.sqrt a := by
    by_cases hs : Pell.fundSign (a : ℤ) = 1
    · set uZ := Pell.fundX (a : ℤ)
      set vZ := Pell.fundY (a : ℤ)
      have hu1 := Pell.one_le_fundX (a : ℤ)
      have hv1 := Pell.one_le_fundY ha2 hsq_a
      have hsol : uZ ^ 2 - (a : ℤ) * vZ ^ 2 = 1 := by rw [← Pell.fundSign_def, hs]
      refine ⟨uZ.toNat, vZ.toNat, by omega, by omega, ?_, ?_⟩
      · have : ((uZ.toNat ^ 2 : ℕ) : ℤ) = ((a * vZ.toNat ^ 2 + 1 : ℕ) : ℤ) := by
          push_cast
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          omega
        exact Nat.cast_injective this
      · rw [pellOneUnit_def]; simp only [hs, ↓reduceIte, Pell.fundUnit_def]
        have huR : ((uZ.toNat : ℕ) : ℝ) = (uZ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        have hvR : ((vZ.toNat : ℕ) : ℝ) = (vZ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [huR, hvR]; norm_cast
    · set uZ := Pell.pellX (a : ℤ) 2
      set vZ := Pell.pellY (a : ℤ) 2
      have hu1 := Pell.one_le_pellX (d := (a : ℤ)) (by omega) 2
      have hv1 := Pell.one_le_pellY ha2 hsq_a (by decide : 1 ≤ 2)
      have hsol : uZ ^ 2 - (a : ℤ) * vZ ^ 2 = 1 := by
        have h := Pell.pellX_sq_sub_mul_pellY_sq (a : ℤ) 2
        have hs_sq : Pell.fundSign (a : ℤ) ^ 2 = 1 := by
          rcases Pell.fundSign_eq_one_or_neg_one ha2 hsq_a with h1 | h1 <;> rw [h1] <;> norm_num
        rwa [hs_sq] at h
      refine ⟨uZ.toNat, vZ.toNat, by omega, by omega, ?_, ?_⟩
      · have : ((uZ.toNat ^ 2 : ℕ) : ℤ) = ((a * vZ.toNat ^ 2 + 1 : ℕ) : ℤ) := by
          push_cast
          rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]
          omega
        exact Nat.cast_injective this
      · rw [pellOneUnit_def]
        simp only [hs, ↓reduceIte, ← Pell.pellX_add_pellY_mul_sqrt (by omega : (0 : ℤ) ≤ a) 2]
        have huR : ((uZ.toNat : ℕ) : ℝ) = (uZ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        have hvR : ((vZ.toNat : ℕ) : ℝ) = (vZ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg (by omega)
        rw [huR, hvR]; norm_cast
  obtain ⟨u₀, v₀, hu₀1, hv₀1, huv_eq, hδ_eq⟩ := hex_uv
  have hu₀_gt : sB1 + 1 ≤ u₀ := by
    have hv_sq : 1 ≤ v₀ ^ 2 := by nlinarith
    have ha_mul : b + 1 ≤ a * v₀ ^ 2 := by
      calc b + 1 ≤ a := by omega
        _ ≤ a * v₀ ^ 2 := le_mul_of_one_le_right (Nat.zero_le a) hv_sq
    have hu_sq_gt : sB1 * sB1 < u₀ * u₀ := by nlinarith
    nlinarith
  refine ⟨u₀, hu₀_gt, ?_⟩
  have hδ_ne : pellOneUnit a ≠ 0 := (zero_lt_one.trans (one_lt_pellOneUnit ha2 hsq_a)).ne'
  have hinv_δ : (pellOneUnit a)⁻¹ = (u₀ : ℝ) - (v₀ : ℝ) * Real.sqrt a := by
    symm; apply eq_inv_of_mul_eq_one_left
    rw [hδ_eq]
    have hR : (u₀ : ℝ) ^ 2 = (a : ℝ) * (v₀ : ℝ) ^ 2 + 1 := by exact_mod_cast huv_eq
    have hsqa : Real.sqrt a ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
    linear_combination hR - (v₀ : ℝ) ^ 2 * hsqa
  have hhalf : (pellOneUnit a + (pellOneUnit a)⁻¹) / 2 = (u₀ : ℝ) := by
    rw [hinv_δ, hδ_eq]; ring
  have hcast : (x : ℝ) = (chebT m u₀ : ℝ) := by
    rw [chebT_cast_eq hu₀1 m, ← hhalf, chebTR_pow_eq hδ_ne m, hx_eq,
      zpow_neg, zpow_natCast, inv_pow]
  exact_mod_cast hcast


private lemma chebT_two (u : ℕ) : chebT 2 u = 2 * u * u - 1 := rfl

private def hasOddPrime37 (m : ℕ) : Bool :=
  m % 3 == 0 || m % 5 == 0 || m % 7 == 0 || m % 11 == 0 || m % 13 == 0 ||
  m % 17 == 0 || m % 19 == 0 || m % 23 == 0 || m % 29 == 0 || m % 31 == 0 || m % 37 == 0

private lemma pow_two_cases_of_no_odd_prime :
    ∀ m ∈ Finset.Icc 1 40, hasOddPrime37 m = false →
      m = 1 ∨ (2 ∣ m ∧ (m = 2 ∨ 4 ∣ m)) := by decide

private lemma checkOddPrime_not_dvd {x cl p bits stream m u₀ : ℕ}
    (hp : 1 ≤ p) (hu₀ : 1 ≤ u₀) (hm1 : 1 ≤ m) (hx : x = chebT m u₀) (hm_le : m ≤ cl)
    (hok : (checkOddPrime x cl p bits stream).2 = true) : ¬ (p ∣ m) := by
  rintro ⟨q, rfl⟩
  have hq1 : 1 ≤ q := by
    by_contra! hq0
    have hq_eq0 : q = 0 := by omega
    simp [hq_eq0] at hm1
  have hp_le : p ≤ cl := by
    calc p = p * 1 := (mul_one p).symm
      _ ≤ p * q := Nat.mul_le_mul_left p hq1
      _ ≤ cl := hm_le
  rw [checkOddPrime_def] at hok
  simp only [hp_le, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨hu1, hlt_x⟩, hx_lt⟩
  rw [chebT_mul hu₀ p q] at hx
  set v := chebT q u₀
  have hv1 : 1 ≤ v := chebT_ge_one hu₀ q
  rcases (by omega : v ≤ (popBits stream bits).1 ∨ (popBits stream bits).1 + 1 ≤ v) with hle | hge
  · rcases eq_or_lt_of_le hle with heq | hlt
    · rw [hx, heq] at hlt_x; exact Nat.lt_irrefl _ hlt_x
    · have := chebT_strictMono_right hp hv1 hlt
      omega
  · rcases eq_or_lt_of_le hge with heq | hlt
    · rw [hx, ← heq] at hx_lt; exact Nat.lt_irrefl _ hx_lt
    · have := chebT_strictMono_right hp (by omega) hlt
      omega

private lemma checkOddPrimesAll_sound {x cl stream m u₀ : ℕ}
    (hu₀ : 1 ≤ u₀) (hm1 : 1 ≤ m) (hx : x = chebT m u₀) (hm_le : m ≤ cl)
    (hok : (checkOddPrimesAll x cl stream).2 = true) :
    m = 1 ∨ (2 ∣ m ∧ (m = 2 ∨ 4 ∣ m)) := by
  rw [checkOddPrimesAll_def] at hok
  dsimp only [] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, hcl40⟩
  have nd3 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h1
  have nd5 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h2
  have nd7 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h3
  have nd11 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h4
  have nd13 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h5
  have nd17 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h6
  have nd19 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h7
  have nd23 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h8
  have nd29 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h9
  have nd31 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h10
  have nd37 := checkOddPrime_not_dvd (by decide) hu₀ hm1 hx hm_le h11
  have hmem : m ∈ Finset.Icc 1 40 := Finset.mem_Icc.mpr ⟨hm1, hm_le.trans hcl40⟩
  have hfalse : hasOddPrime37 m = false := by
    simp only [hasOddPrime37, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      intro hmod <;> exact absurd (Nat.dvd_of_mod_eq_zero hmod) ‹_›
  exact pow_two_cases_of_no_odd_prime m hmem hfalse

private lemma two_dvd_chebT_isqrt {x m u₀ w2 : ℕ}
    (hu₀ : 1 ≤ u₀) (hm1 : 1 ≤ m) (hdvd2 : 2 ∣ m) (hx : x = chebT m u₀)
    (hokW2 : (w2 * w2 <= ((x + 1) >>> 1) && ((x + 1) >>> 1) < (w2 + 1) * (w2 + 1)) = true) :
    ∃ k : ℕ, 1 ≤ k ∧ m = 2 * k ∧ w2 = chebT k u₀ ∧ 2 * w2 * w2 = x + 1 := by
  rcases hdvd2 with ⟨k, rfl⟩
  have hk1 : 1 ≤ k := by omega
  rw [chebT_mul hu₀ 2 k, chebT_two] at hx
  set v := chebT k u₀
  have hv1 : 1 ≤ v := chebT_ge_one hu₀ k
  have hx1 : x + 1 = 2 * v * v := by
    have : 1 ≤ 2 * v * v := by nlinarith
    omega
  have hshift : (x + 1) >>> 1 = v * v := by
    rw [hx1, Nat.shiftRight_eq_div_pow, mul_assoc]
    exact Nat.mul_div_right _ (by decide)
  simp only [Bool.and_eq_true, decide_eq_true_eq, hshift] at hokW2
  have hw2_eq : w2 = v := by nlinarith [hokW2.1, hokW2.2]
  exact ⟨k, hk1, rfl, hw2_eq, by rw [hw2_eq, hx1]⟩

/-- **Chebyshev candidate exponent reduction**:
Given `x = chebT m u₀` with `2 ≤ uMin ≤ u₀` and `1 ≤ m`, `okCl`, `okOdd`, and `okW2` force `m ≤ cl`
and restrict `m` to `1` when `(cl >= 2 && (2 * w2 * w2 == x + 1)) = false`, and to `m = 1 ∨ m = 2`
when `okNo4` holds. -/
theorem cheb_candidate_exponent_cases {x uMin cl stream m u₀ w2 : ℕ}
    (huMin2 : 2 ≤ uMin) (hu₀ : uMin ≤ u₀) (hm1 : 1 ≤ m) (hx : x = chebT m u₀)
    (hokCl : (cl >= 1 && chebT (cl + 1) uMin > x) = true)
    (hokOdd : (checkOddPrimesAll x cl stream).2 = true)
    (hokW2 : (w2 * w2 <= ((x + 1) >>> 1) && ((x + 1) >>> 1) < (w2 + 1) * (w2 + 1)) = true) :
    ((cl >= 2 && (2 * w2 * w2 == x + 1)) = false → m = 1) ∧
    (∀ w4 : ℕ,
      (w4 * w4 <= ((w2 + 1) >>> 1) && ((w2 + 1) >>> 1) < (w4 + 1) * (w4 + 1) &&
        !(2 * w4 * w4 == w2 + 1)) = true →
      m = 1 ∨ m = 2) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hokCl
  have hu₀1 : 1 ≤ u₀ := by omega
  have hu₀2 : 2 ≤ u₀ := by omega
  have hm_le : m ≤ cl := by
    by_contra! hgt
    have hle1 : chebT (cl + 1) uMin ≤ chebT (cl + 1) u₀ := by
      rcases eq_or_lt_of_le hu₀ with rfl | hlt
      · exact le_rfl
      · exact (chebT_strictMono_right (by omega) (by omega) hlt).le
    have hle2 : chebT (cl + 1) u₀ ≤ chebT m u₀ := by
      rcases eq_or_lt_of_le (by omega : cl + 1 ≤ m) with heq | hlt
      · rw [heq]
      · exact (chebT_strictMono_left hu₀2 hlt).le
    omega
  have hcases := checkOddPrimesAll_sound hu₀1 hm1 hx hm_le hokOdd
  refine ⟨?_, ?_⟩
  · intro hfalse
    rcases hcases with rfl | ⟨hdvd2, _⟩
    · rfl
    · obtain ⟨k, hk1, rfl, _, hw2_sq⟩ := two_dvd_chebT_isqrt hu₀1 hm1 hdvd2 hx hokW2
      have hcl2 : 2 ≤ cl := by omega
      have htrue : (cl >= 2 && (2 * w2 * w2 == x + 1)) = true := by
        simp [hcl2, hw2_sq]
      rw [htrue] at hfalse
      contradiction
  · intro w4 hokNo4
    rcases hcases with rfl | ⟨hdvd2, rfl | hdvd4⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · obtain ⟨k, hk1, hm_eq, hw2_eq, _⟩ := two_dvd_chebT_isqrt hu₀1 hm1 hdvd2 hx hokW2
      have hdvd2_k : 2 ∣ k := by omega
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, beq_eq_false_iff_ne]
        at hokNo4
      have hokW4 : (w4 * w4 <= ((w2 + 1) >>> 1) &&
          ((w2 + 1) >>> 1) < (w4 + 1) * (w4 + 1)) = true := by
        simp [hokNo4.1.1, hokNo4.1.2]
      obtain ⟨_, _, _, _, hw4_sq⟩ := two_dvd_chebT_isqrt hu₀1 hk1 hdvd2_k hw2_eq hokW4
      exact absurd hw4_sq hokNo4.2

end Papers.arxiv_2406_06191
