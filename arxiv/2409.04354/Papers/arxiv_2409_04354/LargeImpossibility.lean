module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elsa Frankel, John Urschel, "On the
   Frobenius norm of the inverse of a non-negative matrix", arXiv:2409.04354 (v1),
   https://arxiv.org/abs/2409.04354. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Impossibility of Balanced Binary Submatrices for Large Even Dimensions

Formalization under standard Lean axioms showing that for any even `n ≥ 1000`, there cannot exist
a binary `51 × n` matrix `C_hat` satisfying
`C_hat * C_hatᵀ = ⌈n / 4⌉ • 1 + ⌊n / 4⌋ • Matrix.vecMulVec 1 1`
together with a vector `y : Fin n → ℝ` of squared Euclidean `L²` norm at most `(4 * (n - 50))⁻¹`
whose image `C_hat *ᵥ y` approximates `1 / 4` on the first `50` coordinates and `0` on the last
coordinate within the error bounds of the main analytic estimate.

## Main declarations

- `not_exists_binary_submatrix_and_vec_of_even_ge`: non-existence of `(C_hat, y)` for
  even `n ≥ 1000`.

## Source correspondence

* `arXiv:2409.04354v1` (Lemma 3.3, lines 295–332):
  `not_exists_binary_submatrix_and_vec_of_even_ge`.
-/

public section

namespace Papers.arxiv_2409_04354

open Matrix

private lemma sqrt_sub_fifty_ge_thirty {n : ℕ} (hn : 1000 ≤ n) :
    (30 : ℝ) ≤ Real.sqrt ((n : ℝ) - 50) := by
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : (30 : ℝ) ^ 2 ≤ (n : ℝ) - 50 := by linarith
  exact Real.le_sqrt_of_sq_le hsq

private lemma err_castSucc_lt {n : ℕ} (hn : 1000 ≤ n) :
    (n - 1 : ℝ) / (4 * ((n : ℝ) - 2) * n) + 5 / (4 * ((n : ℝ) - 50)) +
      1 / ((8 * ((n : ℝ) - 50) - 4) * Real.sqrt ((n : ℝ) - 50)) < 1 / 500 := by
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : (30 : ℝ) ≤ Real.sqrt ((n : ℝ) - 50) := sqrt_sub_fifty_ge_thirty hn
  have h950 : (950 : ℝ) ≤ (n : ℝ) - 50 := by linarith
  have h8 : 0 ≤ 8 * ((n : ℝ) - 50) - 4 := by linarith
  have hden1 : 0 < 4 * ((n : ℝ) - 2) * n := by
    have h2 : 0 < (n : ℝ) - 2 := by linarith
    have hn0 : 0 < (n : ℝ) := by linarith
    positivity
  have h1 : (n - 1 : ℝ) / (4 * ((n : ℝ) - 2) * n) ≤ 1 / (4 * 998) := by
    rw [div_le_div_iff₀ hden1 (by norm_num)]
    nlinarith
  have h2 : 5 / (4 * ((n : ℝ) - 50)) ≤ 5 / (4 * 950) := by gcongr
  have h3 :
      1 / ((8 * ((n : ℝ) - 50) - 4) * Real.sqrt ((n : ℝ) - 50)) ≤
        1 / ((8 * 950 - 4) * 30) := by
    gcongr
  linarith

private lemma err_last_lt {n : ℕ} (hn : 1000 ≤ n) :
    (2 * (n : ℝ) ^ 2 - 4 * n + 1) / (4 * ((n : ℝ) - 2) * (n - 1) * n) +
      5 / (4 * ((n : ℝ) - 50)) +
      1 / ((8 * ((n : ℝ) - 50) - 4) * Real.sqrt ((n : ℝ) - 50)) < 1 / 500 := by
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : (30 : ℝ) ≤ Real.sqrt ((n : ℝ) - 50) := sqrt_sub_fifty_ge_thirty hn
  have h950 : (950 : ℝ) ≤ (n : ℝ) - 50 := by linarith
  have h8 : 0 ≤ 8 * ((n : ℝ) - 50) - 4 := by linarith
  have hden1 : 0 < 4 * ((n : ℝ) - 2) * (n - 1) * n := by
    have h2 : 0 < (n : ℝ) - 2 := by linarith
    have h1' : 0 < (n : ℝ) - 1 := by linarith
    have hn0 : 0 < (n : ℝ) := by linarith
    positivity
  have hnum : 2 * (n : ℝ) ^ 2 - 4 * n + 1 ≤ 2 * (n : ℝ) * (n - 1) := by linarith
  have h1 : (2 * (n : ℝ) ^ 2 - 4 * n + 1) / (4 * ((n : ℝ) - 2) * (n - 1) * n) ≤
      1 / (2 * 998) := by
    rw [div_le_div_iff₀ hden1 (by norm_num)]
    have hmul : 2 * (n : ℝ) * (n - 1) * (2 * 998) ≤ 4 * ((n : ℝ) - 2) * (n - 1) * n := by
      nlinarith
    nlinarith
  have h2 : 5 / (4 * ((n : ℝ) - 50)) ≤ 5 / (4 * 950) := by gcongr
  have h3 :
      1 / ((8 * ((n : ℝ) - 50) - 4) * Real.sqrt ((n : ℝ) - 50)) ≤
        1 / ((8 * 950 - 4) * 30) := by
    gcongr
  linarith

private lemma ceil_floor_of_even {n : ℕ} (hn_even : Even n) :
    (⌈(n : ℝ) / 4⌉ : ℝ) + (⌊(n : ℝ) / 4⌋ : ℝ) = (n : ℝ) / 2 ∧
      (n : ℝ) / 4 ≤ (⌈(n : ℝ) / 4⌉ : ℝ) ∧ (⌈(n : ℝ) / 4⌉ : ℝ) ≤ ((n : ℝ) + 2) / 4 := by
  obtain ⟨m, rfl⟩ := hn_even
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hdiv : ((k + k + (k + k) : ℕ) : ℝ) / 4 = (k : ℝ) := by push_cast; ring
    rw [hdiv]
    simp only [Int.ceil_natCast, Int.floor_natCast, Int.cast_natCast]
    refine ⟨?_, le_rfl, ?_⟩ <;> push_cast <;> linarith
  · have hdiv : ((2 * k + 1 + (2 * k + 1) : ℕ) : ℝ) / 4 = (k : ℝ) + 1 / 2 := by
      push_cast; ring
    rw [hdiv]
    have hcZ : ⌈(k : ℝ) + 1 / 2⌉ = (k : ℤ) + 1 := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    have hfZ : ⌊(k : ℝ) + 1 / 2⌋ = (k : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hc : (⌈(k : ℝ) + 1 / 2⌉ : ℝ) = (k : ℝ) + 1 := by exact_mod_cast hcZ
    have hf : (⌊(k : ℝ) + 1 / 2⌋ : ℝ) = (k : ℝ) := by exact_mod_cast hfZ
    rw [hc, hf]
    push_cast
    refine ⟨by ring, by linarith, by linarith⟩

private lemma div_four_div_ceil_bounds {n : ℕ} (hn_ge : 1000 ≤ n) (hn_even : Even n) :
    1 - 1 / 501 ≤ ((n : ℝ) / 4) / (⌈(n : ℝ) / 4⌉ : ℝ) ∧
      ((n : ℝ) / 4) / (⌈(n : ℝ) / 4⌉ : ℝ) ≤ 1 := by
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn_ge
  obtain ⟨_, hlo, hhi⟩ := ceil_floor_of_even hn_even
  have hqpos : 0 < (⌈(n : ℝ) / 4⌉ : ℝ) := by linarith
  refine ⟨?_, (div_le_one hqpos).mpr hlo⟩
  rw [le_div_iff₀ hqpos]
  linarith

private lemma row_sum_eq_half_of_binary {n : ℕ} (hn_even : Even n)
    (C_hat : Matrix (Fin 51) (Fin n) ℝ)
    (hbin : ∀ i j, C_hat i j = 0 ∨ C_hat i j = 1)
    (hCC : C_hat * C_hatᵀ = (⌈(n : ℝ) / 4⌉ : ℝ) • (1 : Matrix (Fin 51) (Fin 51) ℝ) +
      (⌊(n : ℝ) / 4⌋ : ℝ) • Matrix.vecMulVec (1 : Fin 51 → ℝ) 1)
    (i : Fin 51) : ∑ j : Fin n, C_hat i j = (n : ℝ) / 2 := by
  have hdiag := congrFun (congrFun hCC i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply_eq, Matrix.vecMulVec_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdiag
  have hsq : ∀ j : Fin n, C_hat i j * C_hat i j = C_hat i j := by
    intro j
    rcases hbin i j with h0 | h1
    · simp [h0]
    · simp [h1]
  simp_rw [hsq] at hdiag
  obtain ⟨hcf, _, _⟩ := ceil_floor_of_even hn_even
  linarith

private noncomputable def liftOrthonormalMat (n : ℕ)
    (C_hat : Matrix (Fin 51) (Fin n) ℝ) : Matrix (Fin 51) (Fin n) ℂ :=
  let q : ℝ := (⌈(n : ℝ) / 4⌉ : ℝ)
  let a : ℝ := (Real.sqrt q)⁻¹
  let b : ℝ := Real.sqrt (4 / (n : ℝ) - q⁻¹) / 2
  Matrix.of fun i j ↦ ((a * C_hat i j - a / 2 : ℝ) : ℂ) - (b : ℂ) * Complex.I

private lemma liftOrthonormalMat_mul_conjTranspose {n : ℕ} (hn_ge : 1000 ≤ n)
    (hn_even : Even n) (C_hat : Matrix (Fin 51) (Fin n) ℝ)
    (hbin : ∀ i j, C_hat i j = 0 ∨ C_hat i j = 1)
    (hCC : C_hat * C_hatᵀ = (⌈(n : ℝ) / 4⌉ : ℝ) • (1 : Matrix (Fin 51) (Fin 51) ℝ) +
      (⌊(n : ℝ) / 4⌋ : ℝ) • Matrix.vecMulVec (1 : Fin 51 → ℝ) 1) :
    liftOrthonormalMat n C_hat * (liftOrthonormalMat n C_hat)ᴴ = 1 := by
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn_ge
  obtain ⟨hcf, hq_lo, _⟩ := ceil_floor_of_even hn_even
  set q : ℝ := (⌈(n : ℝ) / 4⌉ : ℝ)
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  set a : ℝ := (Real.sqrt q)⁻¹
  have ha2 : a ^ 2 = q⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt hq_pos.le]
  set d : ℝ := 4 / (n : ℝ) - q⁻¹
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    have hinv : q⁻¹ ≤ ((n : ℝ) / 4)⁻¹ := inv_anti₀ (by linarith) hq_lo
    have h4 : ((n : ℝ) / 4)⁻¹ = 4 / (n : ℝ) := by ring
    linarith
  set b : ℝ := Real.sqrt d / 2
  have hb2 : b ^ 2 = d / 4 := by
    dsimp [b]
    rw [div_pow, Real.sq_sqrt hd_nonneg]
    norm_num
  have hYij : ∀ i j,
      liftOrthonormalMat n C_hat i j =
        ((a * C_hat i j - a / 2 : ℝ) : ℂ) - (b : ℂ) * Complex.I := fun _ _ ↦ rfl
  have hrow : ∀ i : Fin 51, ∑ j : Fin n, (a * C_hat i j - a / 2) = 0 := by
    intro i
    have hr := row_sum_eq_half_of_binary hn_even C_hat hbin hCC i
    calc
      ∑ j : Fin n, (a * C_hat i j - a / 2)
          = a * ∑ j : Fin n, C_hat i j - ∑ _j : Fin n, a / 2 := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = a * ((n : ℝ) / 2) - (n : ℝ) * (a / 2) := by
          rw [hr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 0 := by ring
  ext i k
  rw [Matrix.mul_apply]
  have hterm : ∀ j : Fin n,
      liftOrthonormalMat n C_hat i j * (liftOrthonormalMat n C_hat)ᴴ j k =
        (((a * C_hat i j - a / 2) * (a * C_hat k j - a / 2) + b ^ 2 : ℝ) : ℂ) +
          ((((a * C_hat i j - a / 2) - (a * C_hat k j - a / 2)) * b : ℝ) : ℂ) * Complex.I := by
    intro j
    rw [Matrix.conjTranspose_apply, hYij i j, hYij k j]
    apply Complex.ext <;> simp [sq]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum]
  have him :
      ∑ j : Fin n, ((a * C_hat i j - a / 2) - (a * C_hat k j - a / 2)) * b = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hrow i, hrow k, sub_self, zero_mul]
  rw [him, Complex.ofReal_zero, zero_mul, add_zero]
  have hCC_ik := congrFun (congrFun hCC i) k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.one_apply, smul_eq_mul, mul_one] at hCC_ik
  have hsum_x :
      ∑ j : Fin n, ((a * C_hat i j - a / 2) * (a * C_hat k j - a / 2) + b ^ 2) =
        q⁻¹ * ((∑ j : Fin n, C_hat i j * C_hat k j) - (n : ℝ) / 4) +
          (1 - (n : ℝ) * q⁻¹ / 4) := by
    have hr_i := row_sum_eq_half_of_binary hn_even C_hat hbin hCC i
    have hr_k := row_sum_eq_half_of_binary hn_even C_hat hbin hCC k
    have hexp : ∀ j : Fin n,
        (a * C_hat i j - a / 2) * (a * C_hat k j - a / 2) + b ^ 2 =
          a ^ 2 * (C_hat i j * C_hat k j) - (a ^ 2 / 2) * C_hat i j -
            (a ^ 2 / 2) * C_hat k j + (a ^ 2 / 4 + b ^ 2) := by
      intro j; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hr_i, hr_k, ha2, hb2]
    dsimp [d]
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    field_simp
    ring
  rw [hsum_x, hCC_ik]
  by_cases hik : i = k
  · subst hik
    simp only [Matrix.one_apply_eq]
    have hval : q⁻¹ * (q * 1 + (⌊(n : ℝ) / 4⌋ : ℝ) - (n : ℝ) / 4) + (1 - (n : ℝ) * q⁻¹ / 4) =
        1 := by
      have hfloor : (⌊(n : ℝ) / 4⌋ : ℝ) = (n : ℝ) / 2 - q := by linarith
      rw [hfloor]
      field_simp
      ring
    rw [hval, Complex.ofReal_one]
  · simp only [Matrix.one_apply_ne hik]
    have hval : q⁻¹ * (q * 0 + (⌊(n : ℝ) / 4⌋ : ℝ) - (n : ℝ) / 4) + (1 - (n : ℝ) * q⁻¹ / 4) =
        0 := by
      have hfloor : (⌊(n : ℝ) / 4⌋ : ℝ) = (n : ℝ) / 2 - q := by linarith
      rw [hfloor]
      field_simp
      ring
    rw [hval, Complex.ofReal_zero]

private lemma sum_normSq_mulVec_le {m n : ℕ} (Y : Matrix (Fin m) (Fin n) ℂ)
    (hYY : Y * Yᴴ = 1) (y : Fin n → ℝ) :
    ∑ i : Fin m, Complex.normSq ((Y *ᵥ fun j ↦ (y j : ℂ)) i) ≤ ∑ j : Fin n, y j ^ 2 := by
  let u : Fin n → ℂ := fun j ↦ (y j : ℂ)
  let w : Fin m → ℂ := Y *ᵥ u
  let v : Fin n → ℂ := Yᴴ *ᵥ w
  have huv : ∀ j : Fin n,
      (u j - v j) * star (u j - v j) =
        u j * star (u j) - u j * star (v j) - v j * star (u j) + v j * star (v j) := by
    intro j
    simp only [star_sub]
    ring
  have hsum_uu : ∑ j : Fin n, u j * star (u j) = ∑ j : Fin n, ((y j ^ 2 : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [u, RCLike.star_def, sq]
  have hsum_uv : ∑ j : Fin n, u j * star (v j) = ∑ i : Fin m, w i * star (w i) := by
    have hv : ∀ j : Fin n, star (v j) = ∑ i : Fin m, Y i j * star (w i) := by
      intro j
      simp [v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum]
    simp_rw [hv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hw : w i = ∑ j : Fin n, Y i j * u j := rfl
    rw [hw, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_vu : ∑ j : Fin n, v j * star (u j) = ∑ i : Fin m, w i * star (w i) := by
    have hv : ∀ j : Fin n, v j = ∑ i : Fin m, star (Y i j) * w i := by
      intro j
      simp [v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    simp_rw [hv, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hws : star (w i) = ∑ j : Fin n, star (Y i j) * star (u j) := by
      simp only [w, Matrix.mulVec, dotProduct, star_sum, star_mul']
    rw [hws, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hsum_vv : ∑ j : Fin n, v j * star (v j) = ∑ i : Fin m, w i * star (w i) := by
    have hv1 : ∀ j : Fin n, v j = ∑ i : Fin m, star (Y i j) * w i := by
      intro j
      simp [v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply]
    have hv2 : ∀ j : Fin n, star (v j) = ∑ k : Fin m, Y k j * star (w k) := by
      intro j
      simp [v, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum]
    calc
      ∑ j : Fin n, v j * star (v j)
          = ∑ j : Fin n, (∑ i : Fin m, star (Y i j) * w i) * ∑ k : Fin m, Y k j * star (w k) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hv2 j, hv1 j]
      _ = ∑ j : Fin n, ∑ i : Fin m, ∑ k : Fin m,
            w i * star (w k) * (Y k j * star (Y i j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = ∑ i : Fin m, ∑ k : Fin m,
            w i * star (w k) * ∑ j : Fin n, Y k j * star (Y i j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ i : Fin m, ∑ k : Fin m,
            w i * star (w k) * (1 : Matrix (Fin m) (Fin m) ℂ) k i := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hki := congrFun (congrFun hYY k) i
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at hki
          rw [hki]
      _ = ∑ i : Fin m, w i * star (w i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [Matrix.one_apply]
  have hid :
      ∑ j : Fin n, (u j - v j) * star (u j - v j) =
        (∑ j : Fin n, ((y j ^ 2 : ℝ) : ℂ)) - ∑ i : Fin m, w i * star (w i) := by
    simp_rw [huv, Finset.sum_add_distrib, Finset.sum_sub_distrib, hsum_uu, hsum_uv, hsum_vu,
      hsum_vv]
    ring
  have hre :
      ∑ j : Fin n, Complex.normSq (u j - v j) =
        (∑ j : Fin n, y j ^ 2) - ∑ i : Fin m, Complex.normSq (w i) := by
    have hre_eq := congrArg Complex.re hid
    simp only [Complex.re_sum, Complex.sub_re, Complex.ofReal_re] at hre_eq
    have hc1 : ∀ z : ℂ, (z * star z).re = Complex.normSq z := by
      intro z
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re]
    simp_rw [hc1] at hre_eq
    exact hre_eq
  have hnonneg : 0 ≤ ∑ j : Fin n, Complex.normSq (u j - v j) :=
    Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  rw [hre] at hnonneg
  exact sub_nonneg.mp hnonneg

private lemma sum_normSq_liftOrthonormalMat_mulVec {n : ℕ} (hn_ge : 1000 ≤ n)
    (hn_even : Even n) (C_hat : Matrix (Fin 51) (Fin n) ℝ) (y : Fin n → ℝ) :
    ∑ i : Fin 51,
        Complex.normSq ((liftOrthonormalMat n C_hat *ᵥ fun j ↦ (y j : ℂ)) i) =
      (51 / (n : ℝ)) * (∑ j : Fin n, y j) ^ 2 -
        (⌈(n : ℝ) / 4⌉ : ℝ)⁻¹ * (∑ i : Fin 51, (C_hat *ᵥ y) i) * (∑ j : Fin n, y j) +
        (⌈(n : ℝ) / 4⌉ : ℝ)⁻¹ * ∑ i : Fin 51, (C_hat *ᵥ y) i ^ 2 := by
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn_ge
  obtain ⟨_, hq_lo, _⟩ := ceil_floor_of_even hn_even
  set q : ℝ := (⌈(n : ℝ) / 4⌉ : ℝ)
  have hq_pos : 0 < q := by linarith
  set a : ℝ := (Real.sqrt q)⁻¹
  have ha2 : a ^ 2 = q⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt hq_pos.le]
  set d : ℝ := 4 / (n : ℝ) - q⁻¹
  have hd_nonneg : 0 ≤ d := by
    dsimp [d]
    have hinv : q⁻¹ ≤ ((n : ℝ) / 4)⁻¹ := inv_anti₀ (by linarith) hq_lo
    have h4 : ((n : ℝ) / 4)⁻¹ = 4 / (n : ℝ) := by ring
    linarith
  set b : ℝ := Real.sqrt d / 2
  have hb2 : b ^ 2 = d / 4 := by
    dsimp [b]
    rw [div_pow, Real.sq_sqrt hd_nonneg]
    norm_num
  have hYij : ∀ i j,
      liftOrthonormalMat n C_hat i j =
        ((a * C_hat i j - a / 2 : ℝ) : ℂ) - (b : ℂ) * Complex.I := fun _ _ ↦ rfl
  set α : ℝ := ∑ j : Fin n, y j
  have hentry : ∀ i : Fin 51,
      (liftOrthonormalMat n C_hat *ᵥ fun j ↦ (y j : ℂ)) i =
        ((a * (C_hat *ᵥ y) i - a * α / 2 : ℝ) : ℂ) - ((b * α : ℝ) : ℂ) * Complex.I := by
    intro i
    have h1 :
        ∑ j : Fin n, ((a * C_hat i j - a / 2 : ℝ) : ℂ) * (y j : ℂ) =
          ((a * (C_hat *ᵥ y) i - a * α / 2 : ℝ) : ℂ) := by
      have hr : ∑ j : Fin n, (a * C_hat i j - a / 2) * y j = a * (C_hat *ᵥ y) i - a * α / 2 := by
        simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc,
          ← Finset.mul_sum]
        dsimp [α]
        ring
      simp_rw [← Complex.ofReal_mul]
      rw [← Complex.ofReal_sum, hr]
    have h2 :
        ∑ j : Fin n, (b : ℂ) * Complex.I * (y j : ℂ) = ((b * α : ℝ) : ℂ) * Complex.I := by
      calc
        ∑ j : Fin n, (b : ℂ) * Complex.I * (y j : ℂ)
            = (b : ℂ) * Complex.I * ∑ j : Fin n, (y j : ℂ) := by rw [← Finset.mul_sum]
        _ = ((b * α : ℝ) : ℂ) * Complex.I := by
            rw [← Complex.ofReal_sum, Complex.ofReal_mul]
            ring
    calc
      (liftOrthonormalMat n C_hat *ᵥ fun j ↦ (y j : ℂ)) i
          = ∑ j : Fin n, (((a * C_hat i j - a / 2 : ℝ) : ℂ) - (b : ℂ) * Complex.I) *
              (y j : ℂ) := by
            simp only [Matrix.mulVec, dotProduct, hYij]
      _ = (∑ j : Fin n, ((a * C_hat i j - a / 2 : ℝ) : ℂ) * (y j : ℂ)) -
            ∑ j : Fin n, (b : ℂ) * Complex.I * (y j : ℂ) := by
            simp_rw [sub_mul, Finset.sum_sub_distrib]
      _ = ((a * (C_hat *ᵥ y) i - a * α / 2 : ℝ) : ℂ) - ((b * α : ℝ) : ℂ) * Complex.I := by
            rw [h1, h2]
  have hnsq : ∀ i : Fin 51,
      Complex.normSq ((liftOrthonormalMat n C_hat *ᵥ fun j ↦ (y j : ℂ)) i) =
        (1 / (n : ℝ)) * α ^ 2 - q⁻¹ * (C_hat *ᵥ y) i * α + q⁻¹ * (C_hat *ᵥ y) i ^ 2 := by
    intro i
    rw [hentry i, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, sub_zero, Complex.sub_im, Complex.mul_im,
      add_zero, zero_sub, mul_one]
    calc
      (a * (C_hat *ᵥ y) i - a * α / 2) * (a * (C_hat *ᵥ y) i - a * α / 2) +
          -(b * α) * -(b * α)
          = a ^ 2 * ((C_hat *ᵥ y) i - α / 2) ^ 2 + b ^ 2 * α ^ 2 := by ring
      _ = q⁻¹ * ((C_hat *ᵥ y) i - α / 2) ^ 2 + (d / 4) * α ^ 2 := by rw [ha2, hb2]
      _ = (1 / (n : ℝ)) * α ^ 2 - q⁻¹ * (C_hat *ᵥ y) i * α + q⁻¹ * (C_hat *ᵥ y) i ^ 2 := by
          dsimp [d]; ring
  simp_rw [hnsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
  ring

private lemma alpha_gt_of_bounds {n : ℕ} (hn_ge : 1000 ≤ n) (hn_even : Even n)
    (v : Fin 51 → ℝ) (α : ℝ)
    (hquad : (51 / (n : ℝ)) * α ^ 2 -
        (⌈(n : ℝ) / 4⌉ : ℝ)⁻¹ * (∑ i : Fin 51, v i) * α +
        (⌈(n : ℝ) / 4⌉ : ℝ)⁻¹ * ∑ i : Fin 51, v i ^ 2 ≤ (4 * ((n : ℝ) - 50))⁻¹)
    (hv_head : ∀ j : Fin 50, |v j.castSucc - 1 / 4| < 1 / 500)
    (hv_last : |v (Fin.last 50)| < 1 / 500) : (39 / 100 : ℝ) < α := by
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn_ge
  have hn_pos : (0 : ℝ) < n := by linarith
  obtain ⟨_, hq_lo, _⟩ := ceil_floor_of_even hn_even
  set q : ℝ := (⌈(n : ℝ) / 4⌉ : ℝ)
  have hq_pos : 0 < q := by linarith
  have hhead_b : ∀ j : Fin 50, 1 / 4 - 1 / 500 < v j.castSucc ∧ v j.castSucc < 1 / 4 + 1 / 500 :=
    fun j ↦ by
      have h := abs_sub_lt_iff.mp (hv_head j)
      constructor <;> linarith
  have hlast_b : -(1 / 500 : ℝ) < v (Fin.last 50) ∧ v (Fin.last 50) < 1 / 500 :=
    abs_lt.mp hv_last
  set S₁ : ℝ := (1 / 51 : ℝ) * ∑ i : Fin 51, v i
  set S₂ : ℝ := (1 / 51 : ℝ) * ∑ i : Fin 51, v i ^ 2
  have hS1_sum : ∑ i : Fin 51, v i = ∑ j : Fin 50, v j.castSucc + v (Fin.last 50) :=
    Fin.sum_univ_castSucc v
  have hS2_sum : ∑ i : Fin 51, v i ^ 2 = ∑ j : Fin 50, v j.castSucc ^ 2 + v (Fin.last 50) ^ 2 :=
    Fin.sum_univ_castSucc fun i ↦ v i ^ 2
  have hhead_sum_lo : 50 * (1 / 4 - 1 / 500 : ℝ) ≤ ∑ j : Fin 50, v j.castSucc := by
    calc
      50 * (1 / 4 - 1 / 500 : ℝ) = ∑ _j : Fin 50, (1 / 4 - 1 / 500 : ℝ) := by simp; ring
      _ ≤ ∑ j : Fin 50, v j.castSucc := Finset.sum_le_sum fun j _ ↦ (hhead_b j).1.le
  have hhead_sum_hi : ∑ j : Fin 50, v j.castSucc ≤ 50 * (1 / 4 + 1 / 500 : ℝ) := by
    calc
      ∑ j : Fin 50, v j.castSucc ≤ ∑ _j : Fin 50, (1 / 4 + 1 / 500 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (hhead_b j).2.le
      _ = 50 * (1 / 4 + 1 / 500 : ℝ) := by simp; ring
  have hS1_lo : 6199 / 25500 ≤ S₁ := by
    dsimp [S₁]
    rw [hS1_sum]
    linarith [hlast_b.1]
  have hS1_hi : S₁ ≤ 6301 / 25500 := by
    dsimp [S₁]
    rw [hS1_sum]
    linarith [hlast_b.2]
  have hS2_lo : 1922 / 31875 ≤ S₂ := by
    have hsq : ∀ j : Fin 50, (1 / 4 - 1 / 500 : ℝ) ^ 2 ≤ v j.castSucc ^ 2 := by
      intro j
      exact pow_le_pow_left₀ (by norm_num) (hhead_b j).1.le 2
    have hhead_sq : 50 * (1 / 4 - 1 / 500 : ℝ) ^ 2 ≤ ∑ j : Fin 50, v j.castSucc ^ 2 := by
      calc
        50 * (1 / 4 - 1 / 500 : ℝ) ^ 2 = ∑ _j : Fin 50, (1 / 4 - 1 / 500 : ℝ) ^ 2 := by simp
        _ ≤ ∑ j : Fin 50, v j.castSucc ^ 2 := Finset.sum_le_sum fun j _ ↦ hsq j
    have hlast_sq : 0 ≤ v (Fin.last 50) ^ 2 := sq_nonneg _
    dsimp [S₂]
    rw [hS2_sum]
    linarith
  have hscaled : α ^ 2 - ((n : ℝ) / q) * S₁ * α + ((n : ℝ) / q) * S₂ ≤
      (n : ℝ) / (204 * ((n : ℝ) - 50)) := by
    have hmul := mul_le_mul_of_nonneg_left hquad (by positivity : 0 ≤ (n : ℝ) / 51)
    have hlhs : (n : ℝ) / 51 *
        ((51 / (n : ℝ)) * α ^ 2 - q⁻¹ * (∑ i : Fin 51, v i) * α +
          q⁻¹ * ∑ i : Fin 51, v i ^ 2) =
        α ^ 2 - ((n : ℝ) / q) * S₁ * α + ((n : ℝ) / q) * S₂ := by
      dsimp [S₁, S₂]
      field_simp
    have hrhs : (n : ℝ) / 51 * (4 * ((n : ℝ) - 50))⁻¹ = (n : ℝ) / (204 * ((n : ℝ) - 50)) := by
      field_simp
      ring
    linarith
  have hcomp_eq : (α - ((n : ℝ) / (2 * q)) * S₁) ^ 2 =
      α ^ 2 - ((n : ℝ) / q) * S₁ * α + (((n : ℝ) / (2 * q)) * S₁) ^ 2 := by
    field_simp
    ring
  have hcomp : (α - ((n : ℝ) / (2 * q)) * S₁) ^ 2 ≤
      (n : ℝ) / (204 * ((n : ℝ) - 50)) - ((n : ℝ) / q) * S₂ + (((n : ℝ) / (2 * q)) * S₁) ^ 2 := by
    linarith
  obtain ⟨hrho_lo, hrho_hi⟩ := div_four_div_ceil_bounds hn_ge hn_even
  have hnq_lo : 4 * (1 - 1 / 501) ≤ (n : ℝ) / q := by
    have h1 : (n : ℝ) / q = 4 * (((n : ℝ) / 4) / q) := by ring
    linarith
  have hnq_hi : (n : ℝ) / q ≤ 4 := by
    have h1 : (n : ℝ) / q = 4 * (((n : ℝ) / 4) / q) := by ring
    linarith
  have hnq2_eq : (n : ℝ) / (2 * q) = ((n : ℝ) / q) / 2 := by ring
  have hn50_hi : (n : ℝ) / (204 * ((n : ℝ) - 50)) ≤ 1000 / (204 * 950) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hterm2 : 4 * (1 - 1 / 501) * (1922 / 31875) ≤ ((n : ℝ) / q) * S₂ := by
    gcongr
  have hterm3 : (((n : ℝ) / (2 * q)) * S₁) ^ 2 ≤ (2 * (6301 / 25500)) ^ 2 := by
    have h1 : (n : ℝ) / (2 * q) ≤ 2 := by linarith
    have h2 : 0 ≤ (n : ℝ) / (2 * q) := by positivity
    have h3 : 0 ≤ S₁ := by linarith
    have hmid : ((n : ℝ) / (2 * q)) * S₁ ≤ 2 * (6301 / 25500) := by gcongr
    have hnonneg : 0 ≤ ((n : ℝ) / (2 * q)) * S₁ := mul_nonneg h2 h3
    exact pow_le_pow_left₀ hnonneg hmid 2
  have hc_lo : 2 * (1 - 1 / 501) * (6199 / 25500) ≤ ((n : ℝ) / (2 * q)) * S₁ := by
    have h1 : 2 * (1 - 1 / 501) ≤ (n : ℝ) / (2 * q) := by linarith
    gcongr
  have hsq_hi : (α - ((n : ℝ) / (2 * q)) * S₁) ^ 2 ≤
      1000 / (204 * 950) - 4 * (1 - 1 / 501) * (1922 / 31875) + (2 * (6301 / 25500)) ^ 2 := by
    linarith
  by_contra hle
  push Not at hle
  set c_lo : ℝ := 2 * (1 - 1 / 501) * (6199 / 25500)
  have hdiff : c_lo - 39 / 100 ≤ ((n : ℝ) / (2 * q)) * S₁ - α := by linarith
  have hdiff_pos : 0 < c_lo - 39 / 100 := by
    dsimp [c_lo]
    norm_num
  have hsq_lo : (c_lo - 39 / 100) ^ 2 ≤ (α - ((n : ℝ) / (2 * q)) * S₁) ^ 2 := by
    have h1 : (c_lo - 39 / 100) ^ 2 ≤ (((n : ℝ) / (2 * q)) * S₁ - α) ^ 2 :=
      pow_le_pow_left₀ hdiff_pos.le hdiff 2
    have h2 : (((n : ℝ) / (2 * q)) * S₁ - α) ^ 2 = (α - ((n : ℝ) / (2 * q)) * S₁) ^ 2 := by ring
    linarith
  have hgap :
      (1000 / (204 * 950) - 4 * (1 - 1 / 501) * (1922 / 31875) + (2 * (6301 / 25500)) ^ 2 : ℝ) <
        (c_lo - 39 / 100) ^ 2 := by
    dsimp [c_lo]
    norm_num
  linarith

/-- For any even `n ≥ 1000`, there cannot exist a binary `51 × n` matrix `C_hat` and vector
`y : Fin n → ℝ` satisfying `C_hat * C_hatᵀ = ⌈n / 4⌉ • 1 + ⌊n / 4⌋ • vecMulVec 1 1`,
`‖WithLp.toLp 2 y‖ ^ 2 ≤ (4 * (n - 50))⁻¹`, `|(C_hat *ᵥ y) j.castSucc - 1 / 4|` bounded by
`(n - 1) / (4 * (n - 2) * n) + 5 / (4 * (n - 50)) + 1 / ((8 * (n - 50) - 4) * √(n - 50))`
for `j : Fin 50`, and `|(C_hat *ᵥ y) (Fin.last 50)|` bounded by
`(2 * n ^ 2 - 4 * n + 1) / (4 * (n - 2) * (n - 1) * n) + 5 / (4 * (n - 50)) +
1 / ((8 * (n - 50) - 4) * √(n - 50))`. -/
theorem not_exists_binary_submatrix_and_vec_of_even_ge
    (n : ℕ) (hn_ge : 1000 ≤ n) (hn_even : Even n) :
    ¬ ∃ (C_hat : Matrix (Fin 51) (Fin n) ℝ) (y : Fin n → ℝ),
      (∀ i j, C_hat i j = 0 ∨ C_hat i j = 1) ∧
      C_hat * C_hatᵀ = (⌈(n : ℝ) / 4⌉ : ℝ) • (1 : Matrix (Fin 51) (Fin 51) ℝ) +
        (⌊(n : ℝ) / 4⌋ : ℝ) • Matrix.vecMulVec (1 : Fin 51 → ℝ) 1 ∧
      ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2 ≤ (4 * ((n : ℝ) - 50))⁻¹ ∧
      (∀ j : Fin 50,
        |(C_hat *ᵥ y) j.castSucc - 1 / 4| <
          (n - 1 : ℝ) / (4 * ((n : ℝ) - 2) * n) + 5 / (4 * ((n : ℝ) - 50)) +
            1 / ((8 * ((n : ℝ) - 50) - 4) * Real.sqrt ((n : ℝ) - 50))) ∧
      |(C_hat *ᵥ y) (Fin.last 50)| <
        (2 * (n : ℝ) ^ 2 - 4 * n + 1) / (4 * ((n : ℝ) - 2) * (n - 1) * n) +
          5 / (4 * ((n : ℝ) - 50)) +
          1 / ((8 * ((n : ℝ) - 50) - 4) * Real.sqrt ((n : ℝ) - 50)) := by
  rintro ⟨C_hat, y, hbin, hCC, hy_norm, hhead, hlast⟩
  have hnR : (1000 : ℝ) ≤ n := by exact_mod_cast hn_ge
  have hhead_500 : ∀ j : Fin 50, |(C_hat *ᵥ y) j.castSucc - 1 / 4| < 1 / 500 :=
    fun j ↦ (hhead j).trans (err_castSucc_lt hn_ge)
  have hlast_500 : |(C_hat *ᵥ y) (Fin.last 50)| < 1 / 500 :=
    hlast.trans (err_last_lt hn_ge)
  have hYY : liftOrthonormalMat n C_hat * (liftOrthonormalMat n C_hat)ᴴ = 1 :=
    liftOrthonormalMat_mul_conjTranspose hn_ge hn_even C_hat hbin hCC
  have hy_sum_sq : ∑ j : Fin n, y j ^ 2 ≤ (4 * ((n : ℝ) - 50))⁻¹ := by
    have hnorm : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ∑ j : Fin n, y j ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    linarith
  have hquad_le :
      ∑ i : Fin 51,
          Complex.normSq ((liftOrthonormalMat n C_hat *ᵥ fun j ↦ (y j : ℂ)) i) ≤
        (4 * ((n : ℝ) - 50))⁻¹ :=
    (sum_normSq_mulVec_le (liftOrthonormalMat n C_hat) hYY y).trans hy_sum_sq
  rw [sum_normSq_liftOrthonormalMat_mulVec hn_ge hn_even C_hat y] at hquad_le
  have hα : (39 / 100 : ℝ) < ∑ j : Fin n, y j :=
    alpha_gt_of_bounds hn_ge hn_even (C_hat *ᵥ y) (∑ j : Fin n, y j) hquad_le hhead_500 hlast_500
  let s₀ : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ C_hat (Fin.last 50) j = 0
  have hrow50 : ∑ j : Fin n, C_hat (Fin.last 50) j = (n : ℝ) / 2 :=
    row_sum_eq_half_of_binary hn_even C_hat hbin hCC (Fin.last 50)
  have hcard_s0 : (s₀.card : ℝ) = (n : ℝ) / 2 := by
    have hcomp : ∀ j : Fin n, C_hat (Fin.last 50) j = 1 - if j ∈ s₀ then (1 : ℝ) else 0 := by
      intro j
      split_ifs with hj
      · have h0 : C_hat (Fin.last 50) j = 0 := (Finset.mem_filter.mp hj).2
        linarith
      · have hne : C_hat (Fin.last 50) j ≠ 0 := fun h0 ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
        have h1 : C_hat (Fin.last 50) j = 1 := (hbin (Fin.last 50) j).resolve_left hne
        linarith
    have hsum_c : ∑ j : Fin n, C_hat (Fin.last 50) j = (n : ℝ) - (s₀.card : ℝ) := by
      calc
        ∑ j : Fin n, C_hat (Fin.last 50) j
            = ∑ j : Fin n, (1 - if j ∈ s₀ then (1 : ℝ) else 0) := by simp_rw [hcomp]
        _ = (∑ _j : Fin n, (1 : ℝ)) - ∑ j : Fin n, if j ∈ s₀ then (1 : ℝ) else 0 := by
          rw [Finset.sum_sub_distrib]
        _ = (n : ℝ) - (s₀.card : ℝ) := by
          simp [Finset.sum_ite_mem]
    linarith
  have hsum_s0 : (∑ j : Fin n, y j) - (C_hat *ᵥ y) (Fin.last 50) = ∑ j ∈ s₀, y j := by
    have hterm : ∀ j : Fin n, (1 - C_hat (Fin.last 50) j) * y j = if j ∈ s₀ then y j else 0 := by
      intro j
      split_ifs with hj
      · have h0 : C_hat (Fin.last 50) j = 0 := (Finset.mem_filter.mp hj).2
        rw [h0]
        ring
      · have hne : C_hat (Fin.last 50) j ≠ 0 := fun h0 ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
        have h1 : C_hat (Fin.last 50) j = 1 := (hbin (Fin.last 50) j).resolve_left hne
        rw [h1]
        ring
    calc
      (∑ j : Fin n, y j) - (C_hat *ᵥ y) (Fin.last 50)
          = ∑ j : Fin n, (1 - C_hat (Fin.last 50) j) * y j := by
            simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin n, if j ∈ s₀ then y j else 0 := by simp_rw [hterm]
      _ = ∑ j ∈ s₀, y j := by simp [Finset.sum_ite_mem]
  have hdiff_gt : (388 / 1000 : ℝ) < ∑ j ∈ s₀, y j := by
    rw [← hsum_s0]
    linarith [(abs_lt.mp hlast_500).2]
  have hdiff_sq_gt : (388 / 1000 : ℝ) ^ 2 < (∑ j ∈ s₀, y j) ^ 2 := by nlinarith
  have hcs : (∑ j ∈ s₀, y j) ^ 2 ≤ (s₀.card : ℝ) * ∑ j ∈ s₀, y j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq s₀ (fun _ ↦ (1 : ℝ)) y
    simpa using h
  have hsum_sub : ∑ j ∈ s₀, y j ^ 2 ≤ ∑ j : Fin n, y j ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (y j)
  have hdiff_sq_le : (∑ j ∈ s₀, y j) ^ 2 ≤ (5 / 38 : ℝ) := by
    have h1 : (s₀.card : ℝ) * ∑ j ∈ s₀, y j ^ 2 ≤ ((n : ℝ) / 2) * (4 * ((n : ℝ) - 50))⁻¹ := by
      rw [hcard_s0]
      exact mul_le_mul_of_nonneg_left (hsum_sub.trans hy_sum_sq) (by positivity)
    have h2 : ((n : ℝ) / 2) * (4 * ((n : ℝ) - 50))⁻¹ ≤ (5 / 38 : ℝ) := by
      have hdiv : ((n : ℝ) / 2) * (4 * ((n : ℝ) - 50))⁻¹ = (n : ℝ) / (8 * ((n : ℝ) - 50)) := by
        field_simp
        ring
      rw [hdiv, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  norm_num at hdiff_sq_gt
  linarith

end Papers.arxiv_2409_04354
