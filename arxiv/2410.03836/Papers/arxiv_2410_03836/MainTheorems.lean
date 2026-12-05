module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2410_03836.CharacterSumBound
/-!
# Main Sufficient Conditions and Existence of Threshold $C_{d,r}$ (Section 3)

This module formalizes Theorem 3.2 and Corollary 3.3 of Takshak, Kapetanakis, and Sharma
(`arXiv:2410.03836v1`):

- **Theorem 3.2 (`sufficient_condition`)**: Sufficient condition
  $$q^{1/2} > r \, d \, W(q - 1) \, W\!\left(\frac{q - 1}{r}\right)$$
  guaranteeing $N_f(q - 1, (q - 1)/r) > 0$ and $q \in \mathfrak{B}_f$ for $f \in \Delta_q(d)$
  satisfying the non-monomial-power condition `NoPrimMonomialPowerFactor`.
- **Corollary 3.3 (`exists_threshold_C`)**: Existence of a threshold $C_{d, r} > 0$ such that
  every prime power $q > C_{d, r}$ with $r \mid q - 1$ belongs to $\mathfrak{B}_f$.

## Main declarations

- `Papers.«arxiv-2410.03836».NoPrimMonomialPowerFactor`
- `Papers.«arxiv-2410.03836».tripleCount_pos_of_bound`
- `Papers.«arxiv-2410.03836».sufficient_condition`
- `Papers.«arxiv-2410.03836».mem_mathfrakB_of_gt_threshold`
- `Papers.«arxiv-2410.03836».exists_threshold_C`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Section 3):
- Theorem 3.2 (`\label{sufficient_condition}`, lines 187–224): `tripleCount_pos_of_bound`,
  `sufficient_condition`.
- Corollary 3.3 (lines 227–229): `mem_mathfrakB_of_gt_threshold`, `exists_threshold_C`.

## Formalization notes

In `arXiv:2410.03836v1` (Section 3, proof of Theorem 3.2, lines 213–216), comparing multiplicities
of irreducible factors $f_j(y)$ in $y^{n_1} f(\alpha^k, y)^{n_2} = c G(y)^{q-1}$ omits the
factor $y^t$ (and the case $n = 0$ where $f(\alpha^k, y) = \omega y^t$), so $f \in \Delta_q(d)$
alone does not rule out representations $f(\alpha, y) = \omega y^t g(y)^s$ with $s > 1$ and
$t \not\equiv 0 \pmod s$ (for example $f(x, y) = 2 / y$ over $\mathbb{F}_{269}$ or
$f(x, y) = 2 y (y + 1)^2$ over $\mathbb{F}_{2309}$). The predicate
`NoPrimMonomialPowerFactor` captures the sharp non-monomial-power condition required for
Theorem 3.2 and Corollary 3.3; see `Papers/arxiv-2410.03836/README.md` (`## Formalization Notes`).
-/

@[expose] public section

open Polynomial Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

section MainSection3

variable {F : Type*} [Field F] [Fintype F]


/-! ### 2. Theorem 3.2 (`tripleCount_pos_of_bound` and `sufficient_condition`) -/

private lemma squarefreeDivisorCount_gt_one {n : ℕ} (hn_pos : 0 < n) (hn_ne1 : n ≠ 1) :
    2 ≤ squarefreeDivisorCount n := by
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hn_ne1
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hn_pos.ne'⟩
  have hcard_pos : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr ⟨p, hp_mem⟩
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by omega) hcard_pos

private lemma main_bound_arith_deg_ge_two {q r d Wℓ WR : ℕ}
    (hr_pos : 0 < r) (hd2 : 2 ≤ d) (hWℓ_pos : 1 ≤ Wℓ) (hWR_pos : 1 ≤ WR)
    (hW_ge2 : 2 ≤ Wℓ * WR)
    (hbound : (r : ℝ) * (d : ℝ) * (Wℓ : ℝ) * (WR : ℝ) < Real.sqrt (q : ℝ)) :
    0 < (q : ℝ) - (d : ℝ) -
      (d : ℝ) * ((r : ℝ) * (Wℓ : ℝ) * (WR : ℝ) - 1) * Real.sqrt (q : ℝ) -
      ((r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ)) := by
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
  have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
  have hWℓ1 : (1 : ℝ) ≤ (Wℓ : ℝ) := by exact_mod_cast hWℓ_pos
  have hWR1 : (1 : ℝ) ≤ (WR : ℝ) := by exact_mod_cast hWR_pos
  have hW2 : (2 : ℝ) ≤ (Wℓ : ℝ) * (WR : ℝ) := by exact_mod_cast hW_ge2
  let M : ℝ := (r : ℝ) * (d : ℝ) * (Wℓ : ℝ) * (WR : ℝ)
  have hrW : (2 : ℝ) ≤ (r : ℝ) * ((Wℓ : ℝ) * (WR : ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hW2)]
  have hM_ge2d : 2 * (d : ℝ) ≤ M := by
    have hmul := mul_le_mul_of_nonneg_right hrW (by linarith : (0 : ℝ) ≤ (d : ℝ))
    dsimp only [M]
    linarith [show (r : ℝ) * ((Wℓ : ℝ) * (WR : ℝ)) * (d : ℝ) =
      (r : ℝ) * (d : ℝ) * (Wℓ : ℝ) * (WR : ℝ) by ring]
  let xr : ℝ := (r : ℝ) * (WR : ℝ)
  let yr : ℝ := (d : ℝ) * (Wℓ : ℝ)
  have hX1 : 1 ≤ xr := by dsimp only [xr]; nlinarith
  have hY1 : 1 ≤ yr := by dsimp only [yr]; nlinarith
  have hXY : xr * yr = M := by dsimp only [xr, yr, M]; ring
  have hB_le : (r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ) ≤ M + 1 := by
    change xr + yr ≤ M + 1
    nlinarith [mul_nonneg (sub_nonneg.mpr hX1) (sub_nonneg.mpr hY1)]
  have hMd_ge : (d : ℝ) + ((r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ)) + 1 ≤ M * (d : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hd2_r) (by linarith : (0 : ℝ) ≤ M)]
  have hq_sq : (q : ℝ) = Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
  have hprod_pos : 0 < (Real.sqrt (q : ℝ) - M) * (Real.sqrt (q : ℝ) + (d : ℝ)) :=
    mul_pos (sub_pos.mpr hbound) (by linarith [Real.sqrt_nonneg (q : ℝ)])
  have hid : (q : ℝ) - (d : ℝ) * ((r : ℝ) * (Wℓ : ℝ) * (WR : ℝ) - 1) * Real.sqrt (q : ℝ) -
      M * (d : ℝ) = (Real.sqrt (q : ℝ) - M) * (Real.sqrt (q : ℝ) + (d : ℝ)) := by
    dsimp only [M]
    linear_combination hq_sq
  linarith

private lemma main_bound_arith_deg1 {q r Wℓ WR : ℕ}
    (hWℓ_pos : 1 ≤ Wℓ) (hrWR_ge2 : 2 ≤ r * WR) (hq5 : q ≠ 5)
    (hbound : (r : ℝ) * (Wℓ : ℝ) * (WR : ℝ) < Real.sqrt (q : ℝ)) :
    0 < (q : ℝ) - (r : ℝ) * (WR : ℝ) -
      ((Wℓ : ℝ) - 1) * ((r : ℝ) * (WR : ℝ)) * Real.sqrt (q : ℝ) -
      ((r : ℝ) * (WR : ℝ) + (Wℓ : ℝ)) := by
  let A : ℕ := r * WR
  let M : ℕ := Wℓ * A
  have hA_r : (A : ℝ) = (r : ℝ) * (WR : ℝ) := by dsimp only [A]; push_cast; ring
  have hM_r : (M : ℝ) = (Wℓ : ℝ) * (A : ℝ) := by dsimp only [M]; push_cast; ring
  have hM_lt : (M : ℝ) < Real.sqrt (q : ℝ) := by
    rw [hM_r, hA_r]
    linarith [show (Wℓ : ℝ) * ((r : ℝ) * (WR : ℝ)) = (r : ℝ) * (Wℓ : ℝ) * (WR : ℝ) by ring]
  have hq_gt_M2 : M ^ 2 < q := by
    have : ((M : ℝ)) ^ 2 < (q : ℝ) := by
      calc ((M : ℝ)) ^ 2 < (Real.sqrt (q : ℝ)) ^ 2 :=
            pow_lt_pow_left₀ hM_lt (Nat.cast_nonneg M) two_ne_zero
        _ = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
    exact_mod_cast this
  by_cases hWℓ1 : Wℓ = 1
  · have hWℓ_r1 : (Wℓ : ℝ) = 1 := by exact_mod_cast hWℓ1
    have hM_eq_A : M = A := by simp [M, hWℓ1]
    have hA2_lt : A ^ 2 < q := hM_eq_A ▸ hq_gt_M2
    have hq_gt_2A1 : 2 * A + 1 < q := by
      by_cases hA2 : A = 2
      · rw [hA2] at hA2_lt ⊢
        omega
      · have hA3 : 3 ≤ A := by change 2 ≤ A at hrWR_ge2; omega
        nlinarith
    have hq_gt_r : 2 * (A : ℝ) + 1 < (q : ℝ) := by exact_mod_cast hq_gt_2A1
    rw [← hA_r, hWℓ_r1]
    linarith
  · have hWℓ2_r : (2 : ℝ) ≤ (Wℓ : ℝ) := by exact_mod_cast (by omega : 2 ≤ Wℓ)
    have hA2_r : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hrWR_ge2
    have hq_sq : (q : ℝ) = Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ) :=
      (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
    have hprod_pos : 0 < (Real.sqrt (q : ℝ) - (M : ℝ)) * (Real.sqrt (q : ℝ) + (A : ℝ)) :=
      mul_pos (sub_pos.mpr hM_lt) (by linarith [Real.sqrt_nonneg (q : ℝ)])
    have hid : (q : ℝ) - ((Wℓ : ℝ) - 1) * (A : ℝ) * Real.sqrt (q : ℝ) - (M : ℝ) * (A : ℝ) =
        (Real.sqrt (q : ℝ) - (M : ℝ)) * (Real.sqrt (q : ℝ) + (A : ℝ)) := by
      linear_combination hq_sq + hM_r * Real.sqrt (q : ℝ)
    have hMA_ge : 2 * (A : ℝ) + (Wℓ : ℝ) + 2 ≤ (M : ℝ) * (A : ℝ) := by
      rw [hM_r]
      nlinarith [mul_nonneg (sub_nonneg.mpr hWℓ2_r)
        (by nlinarith : (0 : ℝ) ≤ (A : ℝ) ^ 2 - 1)]
    rw [← hA_r]
    linarith

/-- Character sum bound for a non-constant degree-$1$ rational function $P_1(y)/P_2(y)$ twisted
by a non-trivial multiplicative character $\chi$. -/
lemma mobius_ratFunc_sum_norm_le [DecidableEq F]
    {P₁ P₂ : Polynomial F} (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hdeg : P₁.natDegree + P₂.natDegree = 1)
    (hnonmon : ∀ (s : ℕ), s ∣ Fintype.card F - 1 → 1 < s →
      ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
        algebraMap F[X] (RatFunc F) P₁ / algebraMap F[X] (RatFunc F) P₂ ≠
          RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s)
    {χ : MulChar F ℂ} (hχ : χ ≠ 1) :
    ‖∑ β : F with Polynomial.eval β P₂ ≠ 0,
      extMulChar χ (Polynomial.eval β P₁ / Polynomial.eval β P₂)‖ ≤ 1 := by
  have hq1_gt1 : 1 < Fintype.card F - 1 := by
    by_contra hle1
    have hsub : Subsingleton Fˣ :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [Fintype.card_units]; omega)
    exact hχ (MulChar.ext fun u ↦ by rw [Subsingleton.elim u 1]; simp)
  have hdeg1 : P₁.natDegree ≤ 1 := by omega
  have hdeg2 : P₂.natDegree ≤ 1 := by omega
  obtain ⟨a₁, b₁, hP₁_eq⟩ : ∃ a₁ b₁ : F, P₁ = Polynomial.C a₁ * Polynomial.X + Polynomial.C b₁ :=
    ⟨P₁.coeff 1, P₁.coeff 0, Polynomial.eq_X_add_C_of_natDegree_le_one hdeg1⟩
  obtain ⟨a₂, b₂, hP₂_eq⟩ : ∃ a₂ b₂ : F, P₂ = Polynomial.C a₂ * Polynomial.X + Polynomial.C b₂ :=
    ⟨P₂.coeff 1, P₂.coeff 0, Polynomial.eq_X_add_C_of_natDegree_le_one hdeg2⟩
  have hdet : a₁ * b₂ ≠ a₂ * b₁ := by
    intro heq
    by_cases ha₂0 : a₂ = 0
    · have hb₂0 : b₂ ≠ 0 := fun hb2 ↦ hP₂ (by simp [hP₂_eq, ha₂0, hb2])
      have ha₁0 : a₁ = 0 := (mul_eq_zero.mp (by simpa [ha₂0] using heq)).resolve_right hb₂0
      have hb₁0 : b₁ ≠ 0 := fun hb1 ↦ hP₁ (by simp [hP₁_eq, ha₁0, hb1])
      let u : Fˣ := Units.mk0 (b₁ / b₂) (div_ne_zero hb₁0 hb₂0)
      apply hnonmon (Fintype.card F - 1) (dvd_refl _) hq1_gt1 u 0 1
      simp only [hP₁_eq, hP₂_eq, ha₁0, ha₂0, Polynomial.C_0, zero_mul, zero_add,
        RatFunc.algebraMap_C, pow_zero, one_pow, mul_one]
      exact (map_div₀ RatFunc.C b₁ b₂).symm
    · have hb₁_eq : b₁ = (a₁ / a₂) * b₂ := by
        field_simp [ha₂0]
        linear_combination -heq
      have ha₁0 : a₁ ≠ 0 := fun ha1 ↦ hP₁ (by simp [hP₁_eq, ha1, hb₁_eq])
      let u : Fˣ := Units.mk0 (a₁ / a₂) (div_ne_zero ha₁0 ha₂0)
      apply hnonmon (Fintype.card F - 1) (dvd_refl _) hq1_gt1 u 0 1
      have hP₁_fac : P₁ = Polynomial.C (a₁ / a₂) * P₂ := by
        rw [hP₁_eq, hP₂_eq, hb₁_eq, mul_add, ← mul_assoc, ← Polynomial.C_mul,
          ← Polynomial.C_mul, div_mul_cancel₀ _ ha₂0]
      rw [hP₁_fac, map_mul, RatFunc.algebraMap_C, pow_zero, one_pow, mul_one, mul_one,
        mul_div_cancel_right₀ _ (RatFunc.algebraMap_ne_zero hP₂)]
      rfl
  let S := Finset.univ.filter fun β : F ↦ Polynomial.eval β P₂ ≠ 0
  let g : F → F := fun β ↦ Polynomial.eval β P₁ / Polynomial.eval β P₂
  have hg_inj : ∀ β₁ ∈ S, ∀ β₂ ∈ S, g β₁ = g β₂ → β₁ = β₂ := by
    intro β₁ hβ₁ β₂ hβ₂ hgeq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hβ₁ hβ₂
    have hcross : Polynomial.eval β₁ P₁ * Polynomial.eval β₂ P₂ =
        Polynomial.eval β₂ P₁ * Polynomial.eval β₁ P₂ :=
      (div_eq_div_iff hβ₁ hβ₂).mp hgeq
    simp only [hP₁_eq, hP₂_eq, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X] at hcross
    have hdiff : (a₁ * b₂ - a₂ * b₁) * (β₁ - β₂) = 0 := by linear_combination hcross
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd (sub_eq_zero.mp h0) hdet
    · exact sub_eq_zero.mp h0
  have huniv_sum : (∑ y : F, extMulChar χ y) = 0 := by
    have hcongr : (∑ y : F, extMulChar χ y) = ∑ y : F, χ y :=
      Finset.sum_congr rfl fun y _ ↦ by
        by_cases hy : y = 0
        · rw [hy, extMulChar_zero_of_ne_one hχ, MulChar.map_zero]
        · exact extMulChar_apply_of_ne_zero χ hy
    rw [hcongr]
    exact χ.sum_eq_zero_of_ne_one hχ
  change ‖∑ β ∈ S, extMulChar χ (g β)‖ ≤ 1
  by_cases ha₂0 : a₂ = 0
  · have hb₂0 : b₂ ≠ 0 := fun hb2 ↦ hP₂ (by simp [hP₂_eq, ha₂0, hb2])
    have hS_univ : S = Finset.univ := by
      ext x; simp [S, hP₂_eq, ha₂0, hb₂0]
    have hS_img : S.image g = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hg_inj, hS_univ, Finset.card_univ]
    have hsum0 : (∑ β ∈ S, extMulChar χ (g β)) = ∑ y : F, extMulChar χ y := by
      rw [← Finset.sum_image hg_inj, hS_img]
    rw [hsum0, huniv_sum, norm_zero]
    exact zero_le_one
  · let v : F := a₁ / a₂
    have hg_ne_v : ∀ β ∈ S, g β ≠ v := by
      intro β hβ hgv
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      have hcross : Polynomial.eval β P₁ * a₂ = a₁ * Polynomial.eval β P₂ :=
        (div_eq_div_iff hβ ha₂0).mp hgv
      simp only [hP₁_eq, hP₂_eq, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X] at hcross
      exact hdet (by linear_combination -hcross)
    have hS_erase : S = Finset.univ.erase (-b₂ / a₂) := by
      ext x
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        hP₂_eq, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      refine ⟨fun hne ↦ ⟨fun hx ↦ hne ?_, trivial⟩, fun ⟨hx, _⟩ heq0 ↦ hx ?_⟩
      · rw [hx]; field_simp [ha₂0]; ring
      · field_simp [ha₂0]; linear_combination heq0
    have hS_image : S.image g = Finset.univ.erase v := by
      refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
      · obtain ⟨β, hβS, rfl⟩ := Finset.mem_image.mp hy
        exact Finset.mem_erase.mpr ⟨hg_ne_v β hβS, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injOn hg_inj, hS_erase,
          Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hsum_bij : (∑ β ∈ S, extMulChar χ (g β)) = ∑ y ∈ Finset.univ.erase v, extMulChar χ y := by
      rw [← hS_image, Finset.sum_image hg_inj]
    have herase_eq : (∑ y ∈ Finset.univ.erase v, extMulChar χ y) = -extMulChar χ v := by
      have h1 := Finset.add_sum_erase Finset.univ (fun y : F ↦ extMulChar χ y) (Finset.mem_univ v)
      rw [huniv_sum] at h1
      exact eq_neg_of_add_eq_zero_right h1
    rw [hsum_bij, herase_eq, norm_neg]
    by_cases hv0 : v = 0
    · rw [hv0, extMulChar_zero_of_ne_one hχ, norm_zero]
      exact zero_le_one
    · rw [extMulChar_apply_of_ne_zero χ hv0]
      have hpow : (χ v) ^ (Fintype.card F - 1) = 1 := by
        rw [← map_pow]
        have hcard : v ^ (Fintype.card F - 1) = 1 := by
          have hu := pow_card_eq_one (x := Units.mk0 v hv0)
          rw [Fintype.card_units] at hu
          exact congrArg Units.val hu
        rw [hcard, map_one]
      exact le_of_eq (Complex.norm_eq_one_of_pow_eq_one hpow (by omega))

/-- Sharpened lower bound on $\mathrm{Re}\,\text{charSumOnDenom}$ when $d = 1$, using
`mobius_ratFunc_sum_norm_le` on the $d_1 = 1, d_2 \neq 1$ character sums. -/
lemma charSumOnDenom_re_lower_bound_deg1
    (hq : 2 < Fintype.card F)
    {r ℓ R : ℕ} (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hR_pos : 0 < R) (hR_dvd : R ∣ (Fintype.card F - 1) / r)
    {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hdeg : f₁.totalDegree + f₂.totalDegree = 1)
    (hdenom_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0)
    (hnonmon : ∀ α : F, IsPrimitive α →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalFirstBivar α f₁) /
            algebraMap F[X] (RatFunc F) (evalFirstBivar α f₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s) :
    (((totientRatio ℓ : ℝ) * (totientRatio R : ℝ) / (r : ℝ)) *
      (Nat.totient (Fintype.card F - 1) : ℝ)) *
      ((Fintype.card F : ℝ) - (r : ℝ) * (squarefreeDivisorCount R : ℝ) -
        ((squarefreeDivisorCount ℓ : ℝ) - 1) *
          ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) * Real.sqrt (Fintype.card F)) ≤
    (charSumOnDenom r f₁ f₂ ℓ R).re := by
  classical
  set q := Fintype.card F
  set q1 := q - 1
  have hRr_dvd : R * r ∣ q1 :=
    (Nat.mul_dvd_mul_right hR_dvd r).trans (by rw [Nat.div_mul_cancel hr_dvd])
  obtain ⟨_, hP_props⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom_ne hnonmon
  let term := fun (d₁ d₂ : ℕ) ↦
    ((ArithmeticFunction.moebius d₁ : ℂ) / (Nat.totient d₁ : ℂ)) *
    ((ArithmeticFunction.moebius (partCoprime d₂ r) : ℂ) /
      (Nat.totient (partCoprime d₂ r) : ℂ)) *
    ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
      ∑ α ∈ primSet F, ∑ β ∈ denomNonZeroSet f₂ α,
        extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)
  have h1_mem_ℓ : (1 : ℕ) ∈ ℓ.divisors := Nat.one_mem_divisors.mpr hℓ_pos.ne'
  have h1_mem_R : (1 : ℕ) ∈ (R * r).divisors :=
    Nat.one_mem_divisors.mpr (Nat.mul_pos hR_pos hr_pos).ne'
  have hpart1 : partCoprime 1 r = 1 := (partCoprime_eq_one_iff_dvd one_pos).mpr (one_dvd r)
  have herr_d1_eq1 : ∀ d₂ ∈ (R * r).divisors, d₂ ≠ 1 →
      ‖term 1 d₂‖ ≤ (Nat.totient q1 : ℝ) *
        ((|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
          (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) := by
    intro d₂ hd₂ hd₂1
    dsimp only [term]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one, Nat.cast_one,
      div_one, one_mul, mulCharsOfOrder_one, Finset.sum_singleton, extMulChar_one]
    rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast]
    have hsum_χ : ‖∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∑ α ∈ primSet F,
        ∑ β ∈ denomNonZeroSet f₂ α,
          extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤
        (Nat.totient d₂ : ℝ) * (Nat.totient q1 : ℝ) := by
      calc ‖∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∑ α ∈ primSet F,
            ∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖
          ≤ ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∑ α ∈ primSet F,
              ‖∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ ≤ ∑ _ ∈ mulCharsOfOrder (F := F) d₂, ∑ _ ∈ primSet F, (1 : ℝ) := by
            refine Finset.sum_le_sum fun χ₂ hχ₂ ↦ Finset.sum_le_sum fun α hα ↦ ?_
            have hα_prim : IsPrimitive α := mem_primSet.mp hα
            obtain ⟨hP10, hP20, hdeg_le⟩ := hP_props α hα_prim
            have hχ₂_ne1 : χ₂ ≠ 1 := fun h1 ↦ by
              subst h1
              simp only [mem_mulCharsOfOrder, orderOf_one] at hχ₂
              exact hd₂1 hχ₂.symm
            have hdeg_eq1 : (evalFirstBivar α f₁).natDegree +
                (evalFirstBivar α f₂).natDegree = 1 := by
              have h0 : (evalFirstBivar α f₁).natDegree + (evalFirstBivar α f₂).natDegree ≠ 0 := by
                intro h0
                have hd10 : (evalFirstBivar α f₁).natDegree = 0 := by omega
                have hd20 : (evalFirstBivar α f₂).natDegree = 0 := by omega
                obtain ⟨c₁, hc₁⟩ := Polynomial.natDegree_eq_zero.mp hd10
                obtain ⟨c₂, hc₂⟩ := Polynomial.natDegree_eq_zero.mp hd20
                have hc₁0 : c₁ ≠ 0 := fun h ↦ hP10 (by rw [← hc₁, h, Polynomial.C_0])
                have hc₂0 : c₂ ≠ 0 := fun h ↦ hP20 (by rw [← hc₂, h, Polynomial.C_0])
                apply hnonmon α hα_prim q1 (dvd_refl q1) (by omega)
                  (Units.mk0 (c₁ / c₂) (div_ne_zero hc₁0 hc₂0)) 0 1
                rw [← hc₁, ← hc₂, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
                  pow_zero, one_pow, mul_one, mul_one]
                exact (map_div₀ RatFunc.C c₁ c₂).symm
              omega
            have hsum_rw : (∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) =
                ∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
                  extMulChar χ₂
                    (Polynomial.eval β (evalFirstBivar α f₁) /
                      Polynomial.eval β (evalFirstBivar α f₂)) := by
              rw [denomNonZeroSet_eq_filter]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              simp only [eval_evalFirstBivar]
            rw [hsum_rw]
            exact mobius_ratFunc_sum_norm_le hP10 hP20 hdeg_eq1 (hnonmon α hα_prim) hχ₂_ne1
        _ = (Nat.totient d₂ : ℝ) * (Nat.totient q1 : ℝ) := by
            have hd₂_dvd : d₂ ∣ Fintype.card F - 1 :=
              (Nat.dvd_of_mem_divisors hd₂).trans hRr_dvd
            simp only [Finset.sum_const, nsmul_eq_mul, card_primSet,
              card_mulCharsOfOrder_eq_totient hd₂_dvd, mul_one]
            rfl
    calc (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
            (Nat.totient (partCoprime d₂ r) : ℝ)) *
          ‖∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂, ∑ α ∈ primSet F,
            ∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖
        ≤ (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
            (Nat.totient (partCoprime d₂ r) : ℝ)) *
            ((Nat.totient d₂ : ℝ) * (Nat.totient q1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_χ (by positivity)
      _ = (Nat.totient q1 : ℝ) *
            ((|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) := by ring
  have herr_d1_ne1 : ∀ d₁ ∈ ℓ.divisors, d₁ ≠ 1 → ∀ d₂ ∈ (R * r).divisors,
      ‖term d₁ d₂‖ ≤
        (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) * (Nat.totient d₁ : ℝ) *
        ((|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
          (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) *
        ((Nat.totient q1 : ℝ) * Real.sqrt q) := by
    intro d₁ hd₁ hd₁1 d₂ hd₂
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_div, norm_div, Complex.norm_intCast, Complex.norm_intCast,
      Complex.norm_natCast, Complex.norm_natCast]
    have hsum_χ : ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
        ∑ α ∈ primSet F, ∑ β ∈ denomNonZeroSet f₂ α,
          extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ ≤
        (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) * ((Nat.totient q1 : ℝ) * Real.sqrt q) := by
      calc ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
            ∑ α ∈ primSet F, ∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖
          ≤ ∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
              ∑ α ∈ primSet F, ‖∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
        _ ≤ ∑ _ ∈ mulCharsOfOrder (F := F) d₁, ∑ _ ∈ mulCharsOfOrder (F := F) d₂,
              ∑ _ ∈ primSet F, ((1 : ℕ) * Real.sqrt (Fintype.card F)) := by
            refine Finset.sum_le_sum fun χ₁ hχ₁ ↦ Finset.sum_le_sum fun χ₂ _ ↦
              Finset.sum_le_sum fun α hα ↦ ?_
            have hα_prim : IsPrimitive α := mem_primSet.mp hα
            obtain ⟨hP10, hP20, hdeg_le⟩ := hP_props α hα_prim
            have hne1 : ¬ (χ₁ = 1 ∧ χ₂ = 1) := by
              rintro ⟨rfl, _⟩
              simp only [mem_mulCharsOfOrder, orderOf_one] at hχ₁
              exact hd₁1 hχ₁.symm
            have hsum_rw : (∑ β ∈ denomNonZeroSet f₂ α,
                extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)) =
                ∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
                  extMulChar χ₁ β *
                    extMulChar χ₂
                      (Polynomial.eval β (evalFirstBivar α f₁) /
                        Polynomial.eval β (evalFirstBivar α f₂)) := by
              rw [denomNonZeroSet_eq_filter]
              refine Finset.sum_congr rfl fun β _ ↦ ?_
              simp only [eval_evalFirstBivar]
            rw [hsum_rw]
            calc ‖∑ β : F with Polynomial.eval β (evalFirstBivar α f₂) ≠ 0,
                  extMulChar χ₁ β *
                    extMulChar χ₂
                      (Polynomial.eval β (evalFirstBivar α f₁) /
                        Polynomial.eval β (evalFirstBivar α f₂))‖
                ≤ (((evalFirstBivar α f₁).natDegree + (evalFirstBivar α f₂).natDegree : ℕ) : ℝ) *
                    Real.sqrt (Fintype.card F) :=
                  norm_sum_extMulChar_pair_le _ _ hP10 hP20 (hnonmon α hα_prim) χ₁ χ₂ hne1
              _ ≤ ((1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) :=
                  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg_le) (Real.sqrt_nonneg _)
        _ = (Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
              ((Nat.totient q1 : ℝ) * Real.sqrt q) := by
            have hd₁_dvd : d₁ ∣ Fintype.card F - 1 :=
              (Nat.dvd_of_mem_divisors hd₁).trans hℓ_dvd
            have hd₂_dvd : d₂ ∣ Fintype.card F - 1 :=
              (Nat.dvd_of_mem_divisors hd₂).trans hRr_dvd
            simp only [Finset.sum_const, nsmul_eq_mul, card_primSet,
              card_mulCharsOfOrder_eq_totient hd₁_dvd,
              card_mulCharsOfOrder_eq_totient hd₂_dvd]
            push_cast
            ring
    calc (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
          (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
            (Nat.totient (partCoprime d₂ r) : ℝ)) *
          ‖∑ χ₁ ∈ mulCharsOfOrder (F := F) d₁, ∑ χ₂ ∈ mulCharsOfOrder (F := F) d₂,
            ∑ α ∈ primSet F, ∑ β ∈ denomNonZeroSet f₂ α,
              extMulChar χ₁ β * extMulChar χ₂ (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)‖
        ≤ (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
            (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) *
            ((Nat.totient d₁ : ℝ) * (Nat.totient d₂ : ℝ) *
              ((Nat.totient q1 : ℝ) * Real.sqrt q)) :=
          mul_le_mul_of_nonneg_left hsum_χ (by positivity)
      _ = (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) * (Nat.totient d₁ : ℝ) *
            ((|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) *
            ((Nat.totient q1 : ℝ) * Real.sqrt q) := by ring
  have hmain_ge : (Nat.totient q1 : ℝ) * ((q : ℝ) - 1) ≤ (term 1 1).re := by
    dsimp only [term]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, Nat.totient_one, Nat.cast_one,
      div_one, one_mul, hpart1, mulCharsOfOrder_one, Finset.sum_singleton, extMulChar_one,
      mul_one, Finset.sum_const, nsmul_eq_mul, Complex.re_sum, Complex.natCast_re]
    have hcard_p : ((primSet F).card : ℝ) = (Nat.totient q1 : ℝ) := by exact_mod_cast card_primSet
    rw [← hcard_p, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hα_prim : IsPrimitive α := mem_primSet.mp hα
    obtain ⟨_, hP20, hdeg_le⟩ := hP_props α hα_prim
    have hcard_ge := denomNonZeroSet_card_ge f₂ α hP20
    have hcard_ge_r : (q : ℝ) ≤ ((denomNonZeroSet f₂ α).card : ℝ) +
        ((evalFirstBivar α f₂).natDegree : ℝ) := by exact_mod_cast hcard_ge
    have hdeg2_le_r : ((evalFirstBivar α f₂).natDegree : ℝ) ≤ 1 := by
      exact_mod_cast (le_trans (Nat.le_add_left _ _) hdeg_le)
    linarith
  have hsum_d1_eq1 :
      ‖∑ d₂ ∈ (R * r).divisors.erase 1, term 1 d₂‖ ≤
      (Nat.totient q1 : ℝ) * ((r : ℝ) * (squarefreeDivisorCount R : ℝ) - 1) := by
    calc ‖∑ d₂ ∈ (R * r).divisors.erase 1, term 1 d₂‖
        ≤ ∑ d₂ ∈ (R * r).divisors.erase 1, ‖term 1 d₂‖ := norm_sum_le _ _
      _ ≤ ∑ d₂ ∈ (R * r).divisors.erase 1, (Nat.totient q1 : ℝ) *
            ((|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) :=
          Finset.sum_le_sum fun d₂ hd₂ ↦
            herr_d1_eq1 d₂ (Finset.mem_of_mem_erase hd₂) (Finset.ne_of_mem_erase hd₂)
      _ = (Nat.totient q1 : ℝ) * ((∑ d₂ ∈ (R * r).divisors,
            (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) - 1) := by
          rw [← Finset.mul_sum, ← Finset.add_sum_erase _ _ h1_mem_R]
          simp only [hpart1, ArithmeticFunction.moebius_apply_one, Int.cast_one, abs_one,
            Nat.totient_one, Nat.cast_one, div_one, mul_one]
          ring
      _ = (Nat.totient q1 : ℝ) * ((r : ℝ) * (squarefreeDivisorCount R : ℝ) - 1) := by
          rw [sum_abs_moebius_div_totient_mul_totient_mul_eq R r hR_pos hr_pos]
  have hsum_d1_ne1 :
      ‖∑ d₁ ∈ ℓ.divisors.erase 1, ∑ d₂ ∈ (R * r).divisors, term d₁ d₂‖ ≤
      (Nat.totient q1 : ℝ) * (((squarefreeDivisorCount ℓ : ℝ) - 1) *
        ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) * Real.sqrt q) := by
    calc ‖∑ d₁ ∈ ℓ.divisors.erase 1, ∑ d₂ ∈ (R * r).divisors, term d₁ d₂‖
        ≤ ∑ d₁ ∈ ℓ.divisors.erase 1, ∑ d₂ ∈ (R * r).divisors, ‖term d₁ d₂‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ ≤ ∑ d₁ ∈ ℓ.divisors.erase 1, ∑ d₂ ∈ (R * r).divisors,
            (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) * (Nat.totient d₁ : ℝ) *
            ((|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) *
            ((Nat.totient q1 : ℝ) * Real.sqrt q) :=
          Finset.sum_le_sum fun d₁ hd₁ ↦ Finset.sum_le_sum fun d₂ hd₂ ↦
            herr_d1_ne1 d₁ (Finset.mem_of_mem_erase hd₁) (Finset.ne_of_mem_erase hd₁) d₂ hd₂
      _ = (∑ d₁ ∈ ℓ.divisors.erase 1,
            (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
              (Nat.totient d₁ : ℝ)) *
          (∑ d₂ ∈ (R * r).divisors,
            (|(ArithmeticFunction.moebius (partCoprime d₂ r) : ℝ)| /
              (Nat.totient (partCoprime d₂ r) : ℝ)) * (Nat.totient d₂ : ℝ)) *
          ((Nat.totient q1 : ℝ) * Real.sqrt q) := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (Nat.totient q1 : ℝ) * (((squarefreeDivisorCount ℓ : ℝ) - 1) *
            ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) * Real.sqrt q) := by
          have hℓ_er : (∑ d₁ ∈ ℓ.divisors.erase 1,
              (|(ArithmeticFunction.moebius d₁ : ℝ)| / (Nat.totient d₁ : ℝ)) *
                (Nat.totient d₁ : ℝ)) = (squarefreeDivisorCount ℓ : ℝ) - 1 := by
            have hfull := sum_abs_moebius_div_totient_mul_totient_eq ℓ hℓ_pos
            rw [← Finset.add_sum_erase _ _ h1_mem_ℓ] at hfull
            simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, abs_one,
              Nat.totient_one, Nat.cast_one, div_one, mul_one] at hfull
            linarith
          rw [hℓ_er, sum_abs_moebius_div_totient_mul_totient_mul_eq R r hR_pos hr_pos]
          ring
  set pref : ℝ := (totientRatio ℓ : ℝ) * (totientRatio R : ℝ) / (r : ℝ)
  have hpref_nn : 0 ≤ pref :=
    div_nonneg (mul_nonneg (by exact_mod_cast (totientRatio_pos hℓ_pos).le)
      (by exact_mod_cast (totientRatio_pos hR_pos).le)) (Nat.cast_nonneg r)
  rw [charSumOnDenom_def]
  have hpref_c : ((totientRatio ℓ : ℂ) * (totientRatio R : ℂ) / (r : ℂ)) = (pref : ℂ) := by
    dsimp only [pref]; push_cast; ring
  rw [hpref_c]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hsplit_all : (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors, term d₁ d₂) =
      (term 1 1 + (∑ d₂ ∈ (R * r).divisors.erase 1, term 1 d₂)) +
        (∑ d₁ ∈ ℓ.divisors.erase 1, ∑ d₂ ∈ (R * r).divisors, term d₁ d₂) := by
    rw [← Finset.add_sum_erase _ _ h1_mem_ℓ, ← Finset.add_sum_erase _ _ h1_mem_R]
  change pref * (∑ d₁ ∈ ℓ.divisors, ∑ d₂ ∈ (R * r).divisors, term d₁ d₂).re ≥ _
  rw [hsplit_all, Complex.add_re, Complex.add_re]
  have h1 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hsum_d1_eq1)
  have h2 := neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans hsum_d1_ne1)
  have hinner : (Nat.totient q1 : ℝ) *
      ((q : ℝ) - (r : ℝ) * (squarefreeDivisorCount R : ℝ) -
        ((squarefreeDivisorCount ℓ : ℝ) - 1) *
          ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) * Real.sqrt q) ≤
      (term 1 1).re + (∑ d₂ ∈ (R * r).divisors.erase 1, term 1 d₂).re +
        (∑ d₁ ∈ ℓ.divisors.erase 1, ∑ d₂ ∈ (R * r).divisors, term d₁ d₂).re := by linarith
  calc (pref * (Nat.totient q1 : ℝ)) *
        ((q : ℝ) - (r : ℝ) * (squarefreeDivisorCount R : ℝ) -
          ((squarefreeDivisorCount ℓ : ℝ) - 1) *
            ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) * Real.sqrt q)
      = pref * ((Nat.totient q1 : ℝ) *
          ((q : ℝ) - (r : ℝ) * (squarefreeDivisorCount R : ℝ) -
            ((squarefreeDivisorCount ℓ : ℝ) - 1) *
              ((r : ℝ) * (squarefreeDivisorCount R : ℝ)) * Real.sqrt q)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hinner hpref_nn

private lemma tripleCount_pos_of_ell1_R1
    (hq : 2 < Fintype.card F)
    {r d : ℕ}
    (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hdeg : f₁.totalDegree + f₂.totalDegree = d)
    (hdenom_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0)
    (hnonmon : ∀ α : F, IsPrimitive α →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalFirstBivar α f₁) /
            algebraMap F[X] (RatFunc F) (evalFirstBivar α f₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s)
    (hbound : (r : ℝ) * (d : ℝ) * (squarefreeDivisorCount 1 : ℝ) *
      (squarefreeDivisorCount 1 : ℝ) < Real.sqrt (Fintype.card F)) :
    0 < tripleCount r f₁ f₂ 1 1 := by
  classical
  set q := Fintype.card F
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  obtain ⟨hd_pos, hP_props⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom_ne hnonmon
  obtain ⟨α, hα⟩ := exists_primitive_in_field (F := F)
  obtain ⟨hP10, hP20, hdeg_le⟩ := hP_props α hα
  have hW1_eq : (squarefreeDivisorCount 1 : ℝ) = 1 := by simp [squarefreeDivisorCount_one]
  by_cases hr_eq1 : r = 1
  · have hq_gt_d1 : 1 + d < q := by
      by_cases hd1 : d = 1
      · omega
      · have hd2 : 2 ≤ d := by omega
        have hd_lt_sqrt : (d : ℝ) < Real.sqrt q := by
          have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
          have h1 : (d : ℝ) ≤ (r : ℝ) * (d : ℝ) * (squarefreeDivisorCount 1 : ℝ) *
              (squarefreeDivisorCount 1 : ℝ) := by
            rw [hW1_eq]
            calc (d : ℝ) = 1 * (d : ℝ) * 1 * 1 := by ring
              _ ≤ (r : ℝ) * (d : ℝ) * 1 * 1 := by gcongr
          linarith
        have hd_sq_lt : (d : ℝ) ^ 2 < (q : ℝ) := by
          calc (d : ℝ) ^ 2 < (Real.sqrt q) ^ 2 := by nlinarith
            _ = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
        have hd_sq_nat : d ^ 2 < q := by exact_mod_cast hd_sq_lt
        nlinarith
    let bad := insert (0 : F)
      ((evalFirstBivar α f₁).roots.toFinset ∪ (evalFirstBivar α f₂).roots.toFinset)
    have hbad_card : bad.card ≤ 1 + d := by
      have h1 : bad.card ≤
          ((evalFirstBivar α f₁).roots.toFinset ∪ (evalFirstBivar α f₂).roots.toFinset).card + 1 :=
        Finset.card_insert_le _ _
      have h2 : ((evalFirstBivar α f₁).roots.toFinset ∪ (evalFirstBivar α f₂).roots.toFinset).card ≤
          (evalFirstBivar α f₁).roots.toFinset.card + (evalFirstBivar α f₂).roots.toFinset.card :=
        Finset.card_union_le _ _
      have h3 : (evalFirstBivar α f₁).roots.toFinset.card ≤ (evalFirstBivar α f₁).natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (evalFirstBivar α f₁))
      have h4 : (evalFirstBivar α f₂).roots.toFinset.card ≤ (evalFirstBivar α f₂).natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (evalFirstBivar α f₂))
      omega
    have hexists_β : ∃ β : F, β ∉ bad := by
      by_contra hall
      push Not at hall
      have huniv_sub : (Finset.univ : Finset F) ⊆ bad := fun β _ ↦ hall β
      have : q ≤ bad.card := by simpa [q] using Finset.card_le_card huniv_sub
      omega
    obtain ⟨β, hβ_not_bad⟩ := hexists_β
    simp only [bad, Finset.mem_insert, Finset.mem_union, Multiset.mem_toFinset,
      Polynomial.mem_roots hP10, Polynomial.mem_roots hP20, Polynomial.IsRoot, not_or] at hβ_not_bad
    obtain ⟨hβ0, hP1β, hP2β⟩ := hβ_not_bad
    rw [eval_evalFirstBivar] at hP1β hP2β
    rw [tripleCount_eq_sum_card_nonZeroBivarSet]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨α, ?_, ?_⟩
    · exact mem_primSet.mpr hα
    · refine Finset.card_pos.mpr ⟨β, ?_⟩
      simp only [mem_nonZeroBivarSet, Finset.mem_filter, eval_evalFirstBivar]
      refine ⟨⟨hβ0, hP1β, hP2β⟩, ?_, ?_⟩
      · exact ⟨hβ0, one_dvd _, fun _ s hs1 _ ↦ by have := Nat.le_of_dvd one_pos hs1; omega⟩
      · exact ⟨hr_pos, hr_dvd, one_dvd _,
          ⟨evalBivarPoint α β f₁ / evalBivarPoint α β f₂, div_ne_zero hP1β hP2β,
            by simp [hr_eq1]⟩,
          fun _ s _ hs1 _ ↦ by have := Nat.le_of_dvd one_pos hs1; omega⟩
  · have hr2 : 2 ≤ r := by omega
    have hrd_lt_sqrt : (r : ℝ) * (d : ℝ) < Real.sqrt q := by
      rw [hW1_eq, mul_one, mul_one] at hbound
      exact hbound
    have hq_gt_rd2 : (r * d) ^ 2 < q := by
      have : (((r * d : ℕ) : ℝ)) ^ 2 < (q : ℝ) := by
        push_cast
        calc ((r : ℝ) * (d : ℝ)) ^ 2 < (Real.sqrt q) ^ 2 :=
              pow_lt_pow_left₀ hrd_lt_sqrt (by positivity) two_ne_zero
          _ = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
      exact_mod_cast this
    by_cases hd_eq1 : d = 1
    · obtain ⟨g, hg⟩ := exists_primitive_in_field (F := F)
      have hq1_ge_r2 : r ^ 2 ≤ q1 := by
        have : r ^ 2 < q := by simpa [hd_eq1] using hq_gt_rd2
        omega
      have hgr_ne1 : g ^ r ≠ 1 := by
        intro h1
        have hdvd := hg.dvd_of_pow_eq_one r h1
        have hle := Nat.le_of_dvd hr_pos hdvd
        nlinarith
      have hdeg_sum1 : (evalFirstBivar α f₁).natDegree + (evalFirstBivar α f₂).natDegree = 1 := by
        have hne0 : (evalFirstBivar α f₁).natDegree + (evalFirstBivar α f₂).natDegree ≠ 0 := by
          intro h0
          have hd10 : (evalFirstBivar α f₁).natDegree = 0 := by omega
          have hd20 : (evalFirstBivar α f₂).natDegree = 0 := by omega
          obtain ⟨c₁, hc₁⟩ := Polynomial.natDegree_eq_zero.mp hd10
          obtain ⟨c₂, hc₂⟩ := Polynomial.natDegree_eq_zero.mp hd20
          have hc₁_ne : c₁ ≠ 0 := fun h ↦ hP10 (by rw [← hc₁, h, Polynomial.C_0])
          have hc₂_ne : c₂ ≠ 0 := fun h ↦ hP20 (by rw [← hc₂, h, Polynomial.C_0])
          let u0 : Fˣ := Units.mk0 (c₁ / c₂) (div_ne_zero hc₁_ne hc₂_ne)
          apply hnonmon α hα q1 (dvd_refl q1) (by omega) u0 0 1
          rw [← hc₁, ← hc₂, RatFunc.algebraMap_C, RatFunc.algebraMap_C,
            pow_zero, one_pow, mul_one, mul_one]
          exact (map_div₀ RatFunc.C c₁ c₂).symm
        omega
      have hexists_sol : ∀ u : F, u ≠ 0 → ∃ β : F,
          Polynomial.eval β (evalFirstBivar α f₂) ≠ 0 ∧
          Polynomial.eval β (evalFirstBivar α f₁) /
            Polynomial.eval β (evalFirstBivar α f₂) = u := by
        intro u hu
        set P₁ := evalFirstBivar α f₁
        set P₂ := evalFirstBivar α f₂
        set L := P₁ - Polynomial.C u * P₂
        have hL_deg1 : L.natDegree = 1 := by
          by_cases h1 : P₁.natDegree = 1
          · have h2 : P₂.natDegree = 0 := by omega
            have hcu_deg : (Polynomial.C u * P₂).natDegree ≤ 0 := by
              calc (Polynomial.C u * P₂).natDegree ≤ (Polynomial.C u).natDegree + P₂.natDegree :=
                    Polynomial.natDegree_mul_le
                _ = 0 := by simp [h2]
            have hlt : (Polynomial.C u * P₂).natDegree < P₁.natDegree := by omega
            dsimp only [L]
            rw [sub_eq_add_neg,
              Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simpa using hlt)]
            exact h1
          · have h1' : P₁.natDegree = 0 := by omega
            have h2 : P₂.natDegree = 1 := by omega
            have hcu_deg : (Polynomial.C u * P₂).natDegree = 1 := by
              rw [Polynomial.natDegree_C_mul hu, h2]
            have hlt : P₁.natDegree < (Polynomial.C u * P₂).natDegree := by omega
            dsimp only [L]
            rw [sub_eq_add_neg,
              Polynomial.natDegree_add_eq_right_of_natDegree_lt (by simpa using hlt)]
            simpa using hcu_deg
        have hL_ne0 : L ≠ 0 := by intro h0; simp [h0] at hL_deg1
        let β := -L.coeff 0 / L.leadingCoeff
        have hL_eval : Polynomial.eval β L = 0 := by
          have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one hL_deg1.le
          have hlc : L.coeff 1 = L.leadingCoeff := by
            rw [Polynomial.leadingCoeff, hL_deg1]
          have hlc_ne : L.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hL_ne0
          calc Polynomial.eval β L
              = Polynomial.eval β
                  (Polynomial.C (L.coeff 1) * Polynomial.X + Polynomial.C (L.coeff 0)) := by
                rw [← hlin]
            _ = L.leadingCoeff * (-L.coeff 0 / L.leadingCoeff) + L.coeff 0 := by
                simp [hlc, β]
            _ = 0 := by rw [mul_div_cancel₀ _ hlc_ne]; ring
        have hP2_ne : Polynomial.eval β P₂ ≠ 0 := by
          intro hP2β
          have hP1β : Polynomial.eval β P₁ = 0 := by
            have hsub : Polynomial.eval β P₁ - u * Polynomial.eval β P₂ = 0 := by
              simpa [L] using hL_eval
            rw [hP2β, mul_zero, sub_zero] at hsub
            exact hsub
          by_cases h1 : P₁.natDegree = 0
          · obtain ⟨c₁, hc₁⟩ := Polynomial.natDegree_eq_zero.mp h1
            apply hP10
            rw [← hc₁, Polynomial.eval_C] at hP1β
            rw [← hc₁, hP1β, Polynomial.C_0]
          · have h2 : P₂.natDegree = 0 := by omega
            obtain ⟨c₂, hc₂⟩ := Polynomial.natDegree_eq_zero.mp h2
            apply hP20
            rw [← hc₂, Polynomial.eval_C] at hP2β
            rw [← hc₂, hP2β, Polynomial.C_0]
        refine ⟨β, hP2_ne, ?_⟩
        have hsub : Polynomial.eval β P₁ - u * Polynomial.eval β P₂ = 0 := by
          simpa [L] using hL_eval
        rw [div_eq_iff hP2_ne]
        exact sub_eq_zero.mp hsub
      obtain ⟨β₀, hP2_β₀, heval_β₀⟩ := hexists_sol 1 one_ne_zero
      obtain ⟨β₁, hP2_β₁, heval_β₁⟩ := hexists_sol (g ^ r) (pow_ne_zero r hg.ne_zero)
      have hβ_exists : ∃ (β γ : F), β ≠ 0 ∧ γ ≠ 0 ∧
          Polynomial.eval β (evalFirstBivar α f₂) ≠ 0 ∧
          Polynomial.eval β (evalFirstBivar α f₁) /
            Polynomial.eval β (evalFirstBivar α f₂) = γ ^ r := by
        by_cases hβ₀_0 : β₀ = 0
        · refine ⟨β₁, g, ?_, hg.ne_zero, hP2_β₁, heval_β₁⟩
          intro hβ₁_0
          apply hgr_ne1
          rw [← heval_β₁, ← heval_β₀, hβ₀_0, hβ₁_0]
        · exact ⟨β₀, 1, hβ₀_0, one_ne_zero, hP2_β₀, by simpa using heval_β₀⟩
      obtain ⟨β, γ, hβ0, hγ0, hP2β, heval_β⟩ := hβ_exists
      simp only [eval_evalFirstBivar] at hP2β heval_β
      have hP1β : evalBivarPoint α β f₁ ≠ 0 := by
        intro h0
        rw [h0, zero_div] at heval_β
        exact pow_ne_zero r hγ0 heval_β.symm
      rw [tripleCount_eq_sum_card_nonZeroBivarSet]
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨α, ?_, ?_⟩
      · exact mem_primSet.mpr hα
      · refine Finset.card_pos.mpr ⟨β, ?_⟩
        simp only [mem_nonZeroBivarSet, Finset.mem_filter, eval_evalFirstBivar]
        exact ⟨⟨hβ0, hP1β, hP2β⟩,
          ⟨hβ0, one_dvd _, fun _ s hs1 _ ↦ by have := Nat.le_of_dvd one_pos hs1; omega⟩,
          ⟨hr_pos, hr_dvd, one_dvd _, ⟨γ, hγ0, heval_β.symm⟩,
            fun _ s _ hs1 _ ↦ by have := Nat.le_of_dvd one_pos hs1; omega⟩⟩
    · have hd2 : 2 ≤ d := by omega
      have hlower := charSumOnDenom_re_lower_bound hq hr_pos hr_dvd one_pos (one_dvd _)
        one_pos (one_dvd _) hdeg hdenom_ne hnonmon
      have hchar_vs_triple :
          (charSumOnDenom r f₁ f₂ 1 1).re -
            (Nat.totient q1 : ℝ) * (1 + (d : ℝ) / (r : ℝ)) ≤
          (tripleCount r f₁ f₂ 1 1 : ℝ) := by
        rw [charSumOnDenom_eq_sum_indicator, tripleCount_eq_sum_card_nonZeroBivarSet,
          Nat.cast_sum, Complex.re_sum]
        have hcard_p : ((primSet F).card : ℝ) = (Nat.totient q1 : ℝ) := by
          exact_mod_cast card_primSet
        have hsum_bdry : (∑ _ ∈ primSet F, (1 + (d : ℝ) / (r : ℝ))) =
            (Nat.totient q1 : ℝ) * (1 + (d : ℝ) / (r : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard_p]
        rw [← hsum_bdry, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun α' hα' ↦ ?_
        have hα'_prim : IsPrimitive α' := mem_primSet.mp hα'
        obtain ⟨hP10', _, hdeg_le'⟩ := hP_props α' hα'_prim
        have hsub : nonZeroBivarSet f₁ f₂ α' ⊆ denomNonZeroSet f₂ α' := fun β hβ ↦
          mem_denomNonZeroSet.mpr (mem_nonZeroBivarSet.mp hβ).2.2
        rw [← Finset.sum_sdiff hsub, Complex.add_re]
        have hgood : (∑ β ∈ nonZeroBivarSet f₁ f₂ α',
            eFreeCharFun 1 β *
              rfFreeCharFun 1 r (evalBivarPoint α' β f₁ / evalBivarPoint α' β f₂)).re =
            (((nonZeroBivarSet f₁ f₂ α').filter fun β : F ↦
              IsEFree 1 β ∧ IsRFFree 1 r (evalBivarPoint α' β f₁ / evalBivarPoint α' β f₂)).card :
                ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum, Complex.re_sum]
          refine Finset.sum_congr rfl fun β hβ ↦ ?_
          obtain ⟨hβ0, hP1β, hP2β⟩ := mem_nonZeroBivarSet.mp hβ
          rw [eval_evalFirstBivar] at hP1β hP2β
          rw [eFreeCharFun_eq_indicator (one_dvd _) hβ0,
            rfFreeCharFun_eq_indicator hr_pos hr_dvd (one_dvd _) (div_ne_zero hP1β hP2β)]
          split_ifs <;> simp_all
        have hbdry_α := bdry_sum_le hr_pos hr_dvd one_pos (one_dvd _) one_pos (one_dvd _)
          f₁ f₂ α' hP10'
        rw [totientRatio_one] at hbdry_α
        push_cast at hbdry_α
        rw [one_div] at hbdry_α
        have hdeg1_le : ((evalFirstBivar α' f₁).natDegree : ℝ) ≤ (d : ℝ) := by
          exact_mod_cast (le_trans (Nat.le_add_right _ _) hdeg_le')
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        have hmul_le : ((evalFirstBivar α' f₁).natDegree : ℝ) * (r : ℝ)⁻¹ ≤
            (d : ℝ) / (r : ℝ) := by
          rw [← div_eq_mul_inv]
          exact div_le_div_of_nonneg_right hdeg1_le hr_nn
        linarith
      have hpref_eq : (totientRatio 1 : ℝ) * (totientRatio 1 : ℝ) / (r : ℝ) = 1 / (r : ℝ) := by
        rw [totientRatio_one]; push_cast; ring
      have hprim_pos : 0 < (Nat.totient q1 : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1_pos)
      have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
      have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hr2_r : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
      have hd2_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      have hq_ge_r2d2 : ((r : ℝ) * (d : ℝ)) ^ 2 + 1 ≤ (q : ℝ) := by
        have : (r * d) ^ 2 + 1 ≤ q := by omega
        exact_mod_cast this
      have hsqrt_lt_div : Real.sqrt q < (q : ℝ) / ((r : ℝ) * (d : ℝ)) := by
        rw [lt_div_iff₀ (mul_pos hr_pos_r hd_pos_r)]
        have hq_eq : (q : ℝ) = Real.sqrt q * Real.sqrt q :=
          (Real.mul_self_sqrt (Nat.cast_nonneg q)).symm
        nlinarith [Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < q))]
      have hmain_pos : 0 < (q : ℝ) - (d : ℝ) -
          (d : ℝ) * ((r : ℝ) * (squarefreeDivisorCount 1 : ℝ) *
            (squarefreeDivisorCount 1 : ℝ) - 1) * Real.sqrt q - ((r : ℝ) + (d : ℝ)) := by
        rw [hW1_eq]
        have hcoeff_nn : 0 ≤ (d : ℝ) * ((r : ℝ) * 1 * 1 - 1) := by nlinarith
        have h1 : (d : ℝ) * ((r : ℝ) * 1 * 1 - 1) * Real.sqrt q ≤
            (d : ℝ) * ((r : ℝ) * 1 * 1 - 1) * ((q : ℝ) / ((r : ℝ) * (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hsqrt_lt_div.le hcoeff_nn
        have h2 : (d : ℝ) * ((r : ℝ) * 1 * 1 - 1) * ((q : ℝ) / ((r : ℝ) * (d : ℝ))) =
            (q : ℝ) - (q : ℝ) / (r : ℝ) := by
          have := hr_pos_r.ne'; have := hd_pos_r.ne'
          field_simp
        have h3 : (r : ℝ) * (d : ℝ) ^ 2 + 1 / (r : ℝ) ≤ (q : ℝ) / (r : ℝ) := by
          rw [le_div_iff₀ hr_pos_r]
          calc ((r : ℝ) * (d : ℝ) ^ 2 + 1 / (r : ℝ)) * (r : ℝ)
              = ((r : ℝ) * (d : ℝ)) ^ 2 + 1 := by
                have := hr_pos_r.ne'
                field_simp
            _ ≤ (q : ℝ) := hq_ge_r2d2
        have h4 : 0 < 1 / (r : ℝ) := div_pos zero_lt_one hr_pos_r
        nlinarith [mul_nonneg (sub_nonneg.mpr hr2_r) (by nlinarith : (0 : ℝ) ≤ (d : ℝ) ^ 2 - 1),
          mul_nonneg (by linarith : (0 : ℝ) ≤ (d : ℝ) - 2) (by linarith : (0 : ℝ) ≤ (d : ℝ) - 1)]
      have htriple_pos_r : (0 : ℝ) < (tripleCount r f₁ f₂ 1 1 : ℝ) := by
        have : 0 < (Nat.totient q1 : ℝ) * (1 / (r : ℝ)) *
            ((q : ℝ) - (d : ℝ) -
              (d : ℝ) * ((r : ℝ) * (squarefreeDivisorCount 1 : ℝ) *
                (squarefreeDivisorCount 1 : ℝ) - 1) * Real.sqrt q - ((r : ℝ) + (d : ℝ))) :=
          mul_pos (mul_pos hprim_pos (div_pos zero_lt_one hr_pos_r)) hmain_pos
        have hid : (Nat.totient q1 : ℝ) * (1 / (r : ℝ)) * ((r : ℝ) + (d : ℝ)) =
            (Nat.totient q1 : ℝ) * (1 + (d : ℝ) / (r : ℝ)) := by
          rw [mul_assoc, one_div, inv_mul_eq_div, add_div, div_self hr_pos_r.ne']
        rw [hpref_eq] at hlower
        linarith
      exact_mod_cast htriple_pos_r

/-- Quantitative sufficient condition for arbitrary divisors $\ell \mid q - 1$ and
$R \mid (q - 1)/r$: if $q > 2$, $q \ne 5$, $f_1 / f_2$ satisfies the degree, non-pole, and
non-monomial-power hypotheses, and $\sqrt{q} > r \, d \, W(\ell) \, W(R)$, then
$N_f(\ell, R) > 0$. -/
theorem tripleCount_pos_of_bound
    (hq : 2 < Fintype.card F)
    {r d ℓ R : ℕ}
    (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (hℓ_pos : 0 < ℓ) (hℓ_dvd : ℓ ∣ Fintype.card F - 1)
    (hR_pos : 0 < R) (hR_dvd : R ∣ (Fintype.card F - 1) / r)
    {f₁ f₂ : MvPolynomial (Fin 2) F}
    (hdeg : f₁.totalDegree + f₂.totalDegree = d)
    (hdenom_ne : ∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0)
    (hnonmon : ∀ α : F, IsPrimitive α →
      ∀ s : ℕ, s ∣ Fintype.card F - 1 → 1 < s →
        ∀ (c : Fˣ) (t : ℕ) (G : RatFunc F),
          algebraMap F[X] (RatFunc F) (evalFirstBivar α f₁) /
            algebraMap F[X] (RatFunc F) (evalFirstBivar α f₂) ≠
            RatFunc.C (c : F) * RatFunc.X ^ t * G ^ s)
    (hq5 : Fintype.card F ≠ 5)
    (hbound : (r : ℝ) * (d : ℝ) * (squarefreeDivisorCount ℓ : ℝ) *
      (squarefreeDivisorCount R : ℝ) < Real.sqrt (Fintype.card F)) :
    0 < tripleCount r f₁ f₂ ℓ R := by
  classical
  set q := Fintype.card F
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  obtain ⟨hd_pos, hP_props⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom_ne hnonmon
  set Wℓ := squarefreeDivisorCount ℓ
  set WR := squarefreeDivisorCount R
  have hWℓ_pos : 1 ≤ Wℓ := Nat.one_le_pow _ _ (by omega)
  have hWR_pos : 1 ≤ WR := Nat.one_le_pow _ _ (by omega)
  by_cases hW1 : Wℓ * WR = 1
  · have hWℓ1 : Wℓ = 1 := by nlinarith
    have hWR1 : WR = 1 := by nlinarith
    have hℓ_eq1 : ℓ = 1 := by
      by_contra hℓ_ne1
      have := squarefreeDivisorCount_gt_one hℓ_pos hℓ_ne1
      omega
    have hR_eq1 : R = 1 := by
      by_contra hR_ne1
      have := squarefreeDivisorCount_gt_one hR_pos hR_ne1
      omega
    subst hℓ_eq1; subst hR_eq1
    exact tripleCount_pos_of_ell1_R1 hq hr_pos hr_dvd hdeg hdenom_ne hnonmon hbound
  have hW_ge2 : 2 ≤ Wℓ * WR := by
    have : 1 ≤ Wℓ * WR := Nat.mul_pos hWℓ_pos hWR_pos
    omega
  have hprimF_pos : 0 < (Nat.totient q1 : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1_pos)
  set pref : ℝ := (totientRatio ℓ : ℝ) * (totientRatio R : ℝ) / (r : ℝ)
  have hpref_pos : 0 < pref :=
    div_pos (mul_pos (by exact_mod_cast totientRatio_pos hℓ_pos)
      (by exact_mod_cast totientRatio_pos hR_pos)) (Nat.cast_pos.mpr hr_pos)
  set bdry : ℝ := (if ℓ = 1 then 1 else (totientRatio ℓ : ℝ)) +
    (d : ℝ) * ((totientRatio R : ℝ) / (r : ℝ))
  have hchar_vs_triple :
      (charSumOnDenom r f₁ f₂ ℓ R).re - (Nat.totient q1 : ℝ) * bdry ≤
        (tripleCount r f₁ f₂ ℓ R : ℝ) := by
    rw [charSumOnDenom_eq_sum_indicator, tripleCount_eq_sum_card_nonZeroBivarSet,
      Nat.cast_sum, Complex.re_sum]
    have hcard_p : ((primSet F).card : ℝ) = (Nat.totient q1 : ℝ) := by
      exact_mod_cast card_primSet
    have hsum_bdry : (∑ _ ∈ primSet F, bdry) = (Nat.totient q1 : ℝ) * bdry := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard_p]
    rw [← hsum_bdry, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    have hα_prim : IsPrimitive α := mem_primSet.mp hα
    obtain ⟨hP10, _, hdeg_le⟩ := hP_props α hα_prim
    have hsub : nonZeroBivarSet f₁ f₂ α ⊆ denomNonZeroSet f₂ α := fun β hβ ↦
      mem_denomNonZeroSet.mpr (mem_nonZeroBivarSet.mp hβ).2.2
    rw [← Finset.sum_sdiff hsub, Complex.add_re]
    have hgood : (∑ β ∈ nonZeroBivarSet f₁ f₂ α,
        eFreeCharFun ℓ β *
          rfFreeCharFun R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).re =
        (((nonZeroBivarSet f₁ f₂ α).filter fun β : F ↦
          IsEFree ℓ β ∧
            IsRFFree R r (evalBivarPoint α β f₁ / evalBivarPoint α β f₂)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun β hβ ↦ ?_
      obtain ⟨hβ0, hP1β, hP2β⟩ := mem_nonZeroBivarSet.mp hβ
      rw [eval_evalFirstBivar] at hP1β hP2β
      rw [eFreeCharFun_eq_indicator hℓ_dvd hβ0,
        rfFreeCharFun_eq_indicator hr_pos hr_dvd hR_dvd (div_ne_zero hP1β hP2β)]
      split_ifs <;> simp_all
    have hbdry_α := bdry_sum_le hr_pos hr_dvd hℓ_pos hℓ_dvd hR_pos hR_dvd f₁ f₂ α hP10
    have hdeg1_le : ((evalFirstBivar α f₁).natDegree : ℝ) ≤ (d : ℝ) := by
      exact_mod_cast (le_trans (Nat.le_add_right _ _) hdeg_le)
    have hbdry_le : (totientRatio ℓ : ℝ) +
        ((evalFirstBivar α f₁).natDegree : ℝ) * ((totientRatio R : ℝ) / (r : ℝ)) ≤ bdry := by
      dsimp only [bdry]
      have hrf_nn : 0 ≤ (totientRatio R : ℝ) / (r : ℝ) :=
        div_nonneg (by exact_mod_cast (totientRatio_pos hR_pos).le) (Nat.cast_nonneg r)
      have hmul_le : ((evalFirstBivar α f₁).natDegree : ℝ) * ((totientRatio R : ℝ) / (r : ℝ)) ≤
          (d : ℝ) * ((totientRatio R : ℝ) / (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hdeg1_le hrf_nn
      split_ifs with hℓ1
      · rw [hℓ1, totientRatio_one]
        norm_num
        linarith
      · linarith
    linarith
  have hinv_ℓ : (1 : ℝ) ≤ (Wℓ : ℝ) * (totientRatio ℓ : ℝ) := by
    have hpos : 0 < (totientRatio ℓ : ℝ) := by exact_mod_cast totientRatio_pos hℓ_pos
    have hinv : ((totientRatio ℓ : ℝ))⁻¹ ≤ (Wℓ : ℝ) := by
      exact_mod_cast inv_totientRatio_le_squarefreeDivisorCount hℓ_pos
    calc (1 : ℝ) = ((totientRatio ℓ : ℝ))⁻¹ * (totientRatio ℓ : ℝ) :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ (Wℓ : ℝ) * (totientRatio ℓ : ℝ) := mul_le_mul_of_nonneg_right hinv hpos.le
  have hinv_R : (1 : ℝ) ≤ (WR : ℝ) * (totientRatio R : ℝ) := by
    have hpos : 0 < (totientRatio R : ℝ) := by exact_mod_cast totientRatio_pos hR_pos
    have hinv : ((totientRatio R : ℝ))⁻¹ ≤ (WR : ℝ) := by
      exact_mod_cast inv_totientRatio_le_squarefreeDivisorCount hR_pos
    calc (1 : ℝ) = ((totientRatio R : ℝ))⁻¹ * (totientRatio R : ℝ) :=
          (inv_mul_cancel₀ hpos.ne').symm
      _ ≤ (WR : ℝ) * (totientRatio R : ℝ) := mul_le_mul_of_nonneg_right hinv hpos.le
  have hr_pos_r : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  by_cases hR1_r1_d1 : R = 1 ∧ r = 1 ∧ d = 1
  · obtain ⟨hR_eq1, hr_eq1, hd_eq1⟩ := hR1_r1_d1
    obtain ⟨α, hα⟩ := exists_primitive_in_field (F := F)
    obtain ⟨hP10, hP20, hdeg_le⟩ := hP_props α hα
    have hsqrt_gt2 : (2 : ℝ) < Real.sqrt q := by
      have hW2 : (2 : ℝ) ≤ (Wℓ : ℝ) * (WR : ℝ) := by exact_mod_cast hW_ge2
      rw [hr_eq1, hd_eq1] at hbound
      push_cast at hbound
      linarith
    have hq_gt4 : 4 < q := by
      have : (4 : ℝ) < (q : ℝ) := by
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ < (Real.sqrt q) ^ 2 := by nlinarith
          _ = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
      exact_mod_cast this
    have hq_ge5 : 5 ≤ q := by omega
    have hq1_ge4 : 4 ≤ q1 := by omega
    have htot_ge2 : 2 ≤ Nat.totient q1 := by
      have hne1 : Nat.totient q1 ≠ 1 := by
        intro h1
        rw [Nat.totient_eq_one_iff] at h1
        omega
      have hpos := Nat.totient_pos.mpr hq1_pos
      omega
    let bad := (evalFirstBivar α f₁).roots.toFinset ∪ (evalFirstBivar α f₂).roots.toFinset
    have hbad_card : bad.card ≤ 1 := by
      have h1 : bad.card ≤
          (evalFirstBivar α f₁).roots.toFinset.card + (evalFirstBivar α f₂).roots.toFinset.card :=
        Finset.card_union_le _ _
      have h2 : (evalFirstBivar α f₁).roots.toFinset.card ≤ (evalFirstBivar α f₁).natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (evalFirstBivar α f₁))
      have h3 : (evalFirstBivar α f₂).roots.toFinset.card ≤ (evalFirstBivar α f₂).natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (evalFirstBivar α f₂))
      omega
    have hexists_β : ∃ β ∈ primSet F, β ∉ bad := by
      by_contra hall
      push Not at hall
      have hsub : primSet F ⊆ bad := fun β hβ ↦ hall β hβ
      have hcard := Finset.card_le_card hsub
      rw [card_primSet] at hcard
      change q1.totient ≤ bad.card at hcard
      omega
    obtain ⟨β, hβ_mem, hβ_not_bad⟩ := hexists_β
    have hβ_prim : IsPrimitive β := mem_primSet.mp hβ_mem
    simp only [bad, Finset.mem_union, Multiset.mem_toFinset,
      Polynomial.mem_roots hP10, Polynomial.mem_roots hP20, Polynomial.IsRoot, not_or] at hβ_not_bad
    obtain ⟨hP1β, hP2β⟩ := hβ_not_bad
    rw [eval_evalFirstBivar] at hP1β hP2β
    have hβ_efree : IsEFree ℓ β := by
      have hq1_efree := (isPrimitive_iff_isEFree β).mp hβ_prim
      exact ⟨hβ_prim.ne_zero, hℓ_dvd, fun γ s hsl hs1 ↦ hq1_efree.2.2 γ s (hsl.trans hℓ_dvd) hs1⟩
    rw [tripleCount_eq_sum_card_nonZeroBivarSet]
    refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨α, ?_, ?_⟩
    · exact mem_primSet.mpr hα
    · refine Finset.card_pos.mpr ⟨β, ?_⟩
      simp only [mem_nonZeroBivarSet, Finset.mem_filter, hR_eq1, eval_evalFirstBivar]
      exact ⟨⟨hβ_prim.ne_zero, hP1β, hP2β⟩, hβ_efree,
        ⟨hr_pos, hr_dvd, one_dvd _,
          ⟨evalBivarPoint α β f₁ / evalBivarPoint α β f₂, div_ne_zero hP1β hP2β,
            by simp [hr_eq1]⟩,
          fun _ s _ hs1 _ ↦ by have := Nat.le_of_dvd one_pos hs1; omega⟩⟩
  set B_coeff : ℝ := (r : ℝ) * (WR : ℝ) + (d : ℝ) * (Wℓ : ℝ)
  have hbdry_pref : bdry ≤ pref * B_coeff := by
    dsimp only [bdry, pref, B_coeff]
    rw [mul_add]
    refine add_le_add ?_ ?_
    · split_ifs with hℓ1
      · rw [hℓ1, totientRatio_one]; push_cast; rw [one_mul]
        calc (1 : ℝ) ≤ (WR : ℝ) * (totientRatio R : ℝ) := hinv_R
          _ = ((totientRatio R : ℝ) / (r : ℝ)) * ((r : ℝ) * (WR : ℝ)) := by
              field_simp [hr_pos_r.ne']
      · calc (totientRatio ℓ : ℝ)
            = (totientRatio ℓ : ℝ) * 1 := (mul_one _).symm
          _ ≤ (totientRatio ℓ : ℝ) * ((WR : ℝ) * (totientRatio R : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_R (by exact_mod_cast (totientRatio_pos hℓ_pos).le)
          _ = ((totientRatio ℓ : ℝ) * (totientRatio R : ℝ) / (r : ℝ)) * ((r : ℝ) * (WR : ℝ)) := by
              field_simp [hr_pos_r.ne']
    · have hpos_term : 0 ≤ (d : ℝ) * ((totientRatio R : ℝ) / (r : ℝ)) :=
        mul_nonneg (Nat.cast_nonneg d)
          (div_nonneg (by exact_mod_cast (totientRatio_pos hR_pos).le) (Nat.cast_nonneg r))
      calc (d : ℝ) * ((totientRatio R : ℝ) / (r : ℝ))
          = 1 * ((d : ℝ) * ((totientRatio R : ℝ) / (r : ℝ))) := (one_mul _).symm
        _ ≤ ((Wℓ : ℝ) * (totientRatio ℓ : ℝ)) *
              ((d : ℝ) * ((totientRatio R : ℝ) / (r : ℝ))) :=
            mul_le_mul_of_nonneg_right hinv_ℓ hpos_term
        _ = ((totientRatio ℓ : ℝ) * (totientRatio R : ℝ) / (r : ℝ)) * ((d : ℝ) * (Wℓ : ℝ)) := by
            ring
  by_cases hd_eq1 : d = 1
  · have hrWR_ge2 : 2 ≤ r * WR := by
      by_cases hr1_eq : r = 1
      · have hR_ne1 : R ≠ 1 := fun hR1 ↦ hR1_r1_d1 ⟨hR1, hr1_eq, hd_eq1⟩
        have hWR2 := squarefreeDivisorCount_gt_one hR_pos hR_ne1
        rw [hr1_eq, one_mul]
        exact hWR2
      · have hr2 : 2 ≤ r := by omega
        calc 2 = 2 * 1 := by norm_num
          _ ≤ r * WR := Nat.mul_le_mul hr2 hWR_pos
    have hdeg1 : f₁.totalDegree + f₂.totalDegree = 1 := hd_eq1 ▸ hdeg
    have hlower1 := charSumOnDenom_re_lower_bound_deg1 hq hr_pos hr_dvd hℓ_pos hℓ_dvd
      hR_pos hR_dvd hdeg1 hdenom_ne hnonmon
    have hbound1 : (r : ℝ) * (Wℓ : ℝ) * (WR : ℝ) < Real.sqrt (q : ℝ) := by
      rw [hd_eq1, Nat.cast_one, mul_one] at hbound
      exact hbound
    have hmain1 := main_bound_arith_deg1 hWℓ_pos hrWR_ge2 hq5 hbound1
    have hB1 : B_coeff = (r : ℝ) * (WR : ℝ) + (Wℓ : ℝ) := by
      dsimp only [B_coeff]; rw [hd_eq1, Nat.cast_one, one_mul]
    have htriple_pos_r : (0 : ℝ) < (tripleCount r f₁ f₂ ℓ R : ℝ) := by
      have hpos_prod : 0 < (pref * (Nat.totient q1 : ℝ)) *
          ((q : ℝ) - (r : ℝ) * (WR : ℝ) -
            ((Wℓ : ℝ) - 1) * ((r : ℝ) * (WR : ℝ)) * Real.sqrt (q : ℝ) -
            ((r : ℝ) * (WR : ℝ) + (Wℓ : ℝ))) :=
        mul_pos (mul_pos hpref_pos hprimF_pos) hmain1
      rw [← hB1] at hpos_prod
      nlinarith [mul_le_mul_of_nonneg_left hbdry_pref hprimF_pos.le]
    exact_mod_cast htriple_pos_r
  · have hd2 : 2 ≤ d := by omega
    have hlower := charSumOnDenom_re_lower_bound hq hr_pos hr_dvd hℓ_pos hℓ_dvd hR_pos hR_dvd
      hdeg hdenom_ne hnonmon
    have hmain_pos : 0 < (q : ℝ) - (d : ℝ) -
        (d : ℝ) * ((r : ℝ) * (Wℓ : ℝ) * (WR : ℝ) - 1) * Real.sqrt q - B_coeff :=
      main_bound_arith_deg_ge_two hr_pos hd2 hWℓ_pos hWR_pos hW_ge2 hbound
    have htriple_pos_r : (0 : ℝ) < (tripleCount r f₁ f₂ ℓ R : ℝ) := by
      have : 0 < (Nat.totient q1 : ℝ) * pref *
          ((q : ℝ) - (d : ℝ) -
            (d : ℝ) * ((r : ℝ) * (Wℓ : ℝ) * (WR : ℝ) - 1) * Real.sqrt q - B_coeff) := by
        positivity
      nlinarith [mul_le_mul_of_nonneg_left hbdry_pref hprimF_pos.le]
    exact_mod_cast htriple_pos_r

/-- Sufficient condition for $\mathbb{F}_q$-primitive points on $z^r = f(x, y)$:
let $\mathbb{F}_q$ be a finite field with $q > 2$, $r \mid q - 1$ ($r > 0$), and
$f \in \Delta_q(d)$ satisfying `NoPrimMonomialPowerFactor f`. If
$$q^{1/2} > r \, d \, W(q - 1) \, W\!\left(\frac{q - 1}{r}\right),$$
then for any reduced representation $f = f_1 / f_2 \in \Delta_q(d)$ we have
$N_f(q - 1, (q - 1)/r) > 0$, and consequently $q \in \mathfrak{B}_f$. -/
theorem sufficient_condition
    (hq : 2 < Fintype.card F)
    {r d : ℕ} (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F d)
    (hnonmon : NoPrimMonomialPowerFactor f)
    (hbound : (r : ℝ) * (d : ℝ) *
      (squarefreeDivisorCount (Fintype.card F - 1) : ℝ) *
      (squarefreeDivisorCount ((Fintype.card F - 1) / r) : ℝ) <
      Real.sqrt (Fintype.card F)) :
    (∀ (f₁ f₂ : MvPolynomial (Fin 2) F),
      f₂ ≠ 0 → f = algebraMap _ _ f₁ / algebraMap _ _ f₂ →
      f₁.totalDegree + f₂.totalDegree = d →
      (∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0) →
      0 < tripleCount r f₁ f₂ (Fintype.card F - 1) ((Fintype.card F - 1) / r)) ∧
      Fintype.card F ∈ mathfrakB r f := by
  set q := Fintype.card F
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hR_pos : 0 < q1 / r := Nat.div_pos (Nat.le_of_dvd hq1_pos hr_dvd) hr_pos
  have hq_ne5 : q ≠ 5 := by
    intro hq5
    obtain ⟨f₁, f₂, _, _, _, hdeg, hdenom, _⟩ := hDelta
    obtain ⟨hd_pos, _⟩ := noPrimMonomialPowerFactor_props hq hdeg hdenom (hnonmon f₁ f₂ ‹_› hdenom)
    have hq1_4 : q1 = 4 := by omega
    have hpf2 : (2 : ℕ).primeFactors = {2} := Nat.Prime.primeFactors (by decide)
    have hpf4 : (4 : ℕ).primeFactors = {2} := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact Nat.primeFactors_prime_pow (by decide) (by decide)
    have hW4 : squarefreeDivisorCount q1 = 2 := by
      simp [squarefreeDivisorCount_def, hq1_4, hpf4]
    have hR_dvd4 : q1 / r ∣ 4 := hq1_4 ▸ Nat.div_dvd_of_dvd hr_dvd
    have hr_dvd4 : r ∣ 4 := hq1_4 ▸ hr_dvd
    have hr_cases : r = 1 ∨ r = 2 ∨ r = 4 := by
      have hle4 : r ≤ 4 := Nat.le_of_dvd (by omega) hr_dvd4
      interval_cases r <;> simp_all
    have hsqrt5 : Real.sqrt (q : ℝ) < 3 := by
      have : (Real.sqrt (q : ℝ)) ^ 2 < 3 ^ 2 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg q)]
        have : (q : ℝ) = 5 := by exact_mod_cast hq5
        linarith
      nlinarith [Real.sqrt_nonneg (q : ℝ)]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    rcases hr_cases with rfl | rfl | rfl
    · have hW4_1 : squarefreeDivisorCount (q1 / 1) = 2 := by simp [hW4]
      have : (4 : ℝ) ≤ (1 : ℕ) * (d : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
          (squarefreeDivisorCount (q1 / 1) : ℝ) := by
        rw [hW4, hW4_1]; push_cast; nlinarith
      linarith
    · have hW4_2 : squarefreeDivisorCount (q1 / 2) = 2 := by
        have hdiv2 : q1 / 2 = 2 := by omega
        simp [squarefreeDivisorCount_def, hdiv2, hpf2]
      have : (8 : ℝ) ≤ (2 : ℕ) * (d : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
          (squarefreeDivisorCount (q1 / 2) : ℝ) := by
        rw [hW4, hW4_2]; push_cast; nlinarith
      linarith
    · have hW4_4 : squarefreeDivisorCount (q1 / 4) = 1 := by
        have hdiv4 : q1 / 4 = 1 := by omega
        simp [squarefreeDivisorCount_def, hdiv4]
      have : (8 : ℝ) ≤ (4 : ℕ) * (d : ℝ) * (squarefreeDivisorCount q1 : ℝ) *
          (squarefreeDivisorCount (q1 / 4) : ℝ) := by
        rw [hW4, hW4_4]; push_cast; nlinarith
      linarith
  have hpos_of : ∀ (f₁ f₂ : MvPolynomial (Fin 2) F),
      f₂ ≠ 0 → f = algebraMap _ _ f₁ / algebraMap _ _ f₂ →
      f₁.totalDegree + f₂.totalDegree = d →
      (∀ α : F, IsPrimitive α → evalFirstBivar α f₂ ≠ 0) →
      0 < tripleCount r f₁ f₂ q1 (q1 / r) := fun f₁ f₂ _ hf_eq hdeg hdenom ↦
    tripleCount_pos_of_bound hq hr_pos hr_dvd hq1_pos (dvd_refl q1) hR_pos (dvd_refl (q1 / r))
      hdeg hdenom (hnonmon f₁ f₂ hf_eq hdenom) hq_ne5 hbound
  obtain ⟨f₁, f₂, hf₂, _, hf_eq, hdeg, hdenom, _⟩ := hDelta
  have hpos : 0 < tripleCount r f₁ f₂ q1 (q1 / r) := hpos_of f₁ f₂ hf₂ hf_eq hdeg hdenom
  have hmem : q ∈ mathfrakB r f := by
    rw [hf_eq]
    exact tripleCount_card_sub_one_pos_imp_mem_mathfrakB hr_pos hr_dvd hf₂ hpos
  exact ⟨hpos_of, hmem⟩

/-! ### 3. Corollary 3.3 (`exists_threshold_C`) -/

/-- Effective sixth-power threshold bound: for any $r, d \ge 1$ and any finite field
$\mathbb{F}_q$ with $r \mid q - 1$, $f \in \Delta_q(d)$ satisfying `NoPrimMonomialPowerFactor f`,
and $q > (K_{64}^2 \, r \, d)^6$, we have $q \in \mathfrak{B}_f$. -/
theorem mem_mathfrakB_of_gt_threshold
    {r d : ℕ} (hr_pos : 0 < r) (hd_pos : 0 < d) (hr_dvd : r ∣ Fintype.card F - 1)
    {f : FractionRing (MvPolynomial (Fin 2) F)}
    (hDelta : f ∈ DeltaSet F d)
    (hnonmon : NoPrimMonomialPowerFactor f)
    (hq_gt : (constK64 ^ 2 * (r : ℝ) * (d : ℝ)) ^ (6 : ℕ) < (Fintype.card F : ℝ)) :
    Fintype.card F ∈ mathfrakB r f := by
  set q := Fintype.card F
  have hq_pos : 0 < q := Fintype.card_pos
  have hK_ge2 : (2 : ℝ) ≤ constK64 := by
    have h6 := squarefreeDivisorCount_le_const_mul_rpow (show 0 < 6 by decide)
    have hW6_nat : squarefreeDivisorCount 6 = 4 := by
      rw [show (6 : ℕ) = 2 ^ 1 * 3 ^ 1 by norm_num,
        squarefreeDivisorCount_mul_of_coprime (by decide),
        squarefreeDivisorCount_primePow Nat.prime_two one_pos,
        squarefreeDivisorCount_primePow Nat.prime_three one_pos]
    have hW6 : (squarefreeDivisorCount 6 : ℝ) = 4 := by exact_mod_cast hW6_nat
    have hr6 : (6 : ℝ) ^ ((1 : ℝ) / 6) ≤ 2 := by
      calc (6 : ℝ) ^ ((1 : ℝ) / 6) ≤ (64 : ℝ) ^ ((1 : ℝ) / 6) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = 2 := by
            rw [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
    have hK_nn : 0 ≤ constK64 := by
      rw [constK64_def]
      exact div_nonneg (by positivity)
        (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _) _)
    nlinarith [mul_le_mul_of_nonneg_left hr6 hK_nn]
  have hq_gt2 : 2 < q := by
    by_contra hle2
    have hq_le2 : (Fintype.card F : ℝ) ≤ 2 := by exact_mod_cast (by omega : q ≤ 2)
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_pos
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hbase : (4 : ℝ) ≤ constK64 ^ 2 * (r : ℝ) * (d : ℝ) := by
      calc (4 : ℝ) = 2 ^ 2 * 1 * 1 := by norm_num
        _ ≤ constK64 ^ 2 * (r : ℝ) * (d : ℝ) := by gcongr
    have hpow : (4096 : ℝ) ≤ (constK64 ^ 2 * (r : ℝ) * (d : ℝ)) ^ (6 : ℕ) := by
      calc (4096 : ℝ) = (4 : ℝ) ^ (6 : ℕ) := by norm_num
        _ ≤ (constK64 ^ 2 * (r : ℝ) * (d : ℝ)) ^ (6 : ℕ) := by gcongr
    linarith
  set q1 := q - 1
  have hq1_pos : 0 < q1 := by omega
  have hR_pos : 0 < q1 / r := Nat.div_pos (Nat.le_of_dvd hq1_pos hr_dvd) hr_pos
  have hW1 : (squarefreeDivisorCount q1 : ℝ) ≤ constK64 * (q : ℝ) ^ ((1 : ℝ) / 6) :=
    (squarefreeDivisorCount_le_const_mul_rpow hq1_pos).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg q1) (by exact_mod_cast Nat.sub_le q 1) (by norm_num))
        (by linarith))
  have hW2 : (squarefreeDivisorCount (q1 / r) : ℝ) ≤ constK64 * (q : ℝ) ^ ((1 : ℝ) / 6) :=
    (squarefreeDivisorCount_le_const_mul_rpow hR_pos).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast (Nat.div_le_self q1 r).trans (Nat.sub_le q 1)) (by norm_num))
        (by linarith))
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
  have hq16_lt : constK64 ^ 2 * (r : ℝ) * (d : ℝ) < (q : ℝ) ^ ((1 : ℝ) / 6) := by
    refine lt_of_pow_lt_pow_left₀ 6 (Real.rpow_nonneg hq_pos_r.le _) ?_
    rw [← Real.rpow_natCast ((q : ℝ) ^ ((1 : ℝ) / 6)) 6, ← Real.rpow_mul hq_pos_r.le]
    norm_num
    exact hq_gt
  have hbound : (r : ℝ) * (d : ℝ) *
      (squarefreeDivisorCount q1 : ℝ) * (squarefreeDivisorCount (q1 / r) : ℝ) <
      Real.sqrt (q : ℝ) := by
    have hprod : (r : ℝ) * (d : ℝ) *
        (squarefreeDivisorCount q1 : ℝ) * (squarefreeDivisorCount (q1 / r) : ℝ) ≤
        (constK64 ^ 2 * (r : ℝ) * (d : ℝ)) * (q : ℝ) ^ ((1 : ℝ) / 3) := by
      calc (r : ℝ) * (d : ℝ) *
            (squarefreeDivisorCount q1 : ℝ) * (squarefreeDivisorCount (q1 / r) : ℝ)
          ≤ (r : ℝ) * (d : ℝ) *
              (constK64 * (q : ℝ) ^ ((1 : ℝ) / 6)) * (constK64 * (q : ℝ) ^ ((1 : ℝ) / 6)) := by
            gcongr
        _ = (constK64 ^ 2 * (r : ℝ) * (d : ℝ)) *
              ((q : ℝ) ^ ((1 : ℝ) / 6) * (q : ℝ) ^ ((1 : ℝ) / 6)) := by ring
        _ = (constK64 ^ 2 * (r : ℝ) * (d : ℝ)) * (q : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [← Real.rpow_add hq_pos_r]; norm_num
    have hlt : (constK64 ^ 2 * (r : ℝ) * (d : ℝ)) * (q : ℝ) ^ ((1 : ℝ) / 3) <
        (q : ℝ) ^ ((1 : ℝ) / 6) * (q : ℝ) ^ ((1 : ℝ) / 3) :=
      mul_lt_mul_of_pos_right hq16_lt (Real.rpow_pos_of_pos hq_pos_r _)
    have hsqrt : (q : ℝ) ^ ((1 : ℝ) / 6) * (q : ℝ) ^ ((1 : ℝ) / 3) = Real.sqrt (q : ℝ) := by
      rw [← Real.rpow_add hq_pos_r, Real.sqrt_eq_rpow]; norm_num
    linarith
  exact (sufficient_condition hq_gt2 hr_pos hr_dvd hDelta hnonmon hbound).2

/-- Existence of an asymptotic threshold $C_{d, r} > 0$: for any $d, r \in \mathbb{N}$,
there exists a constant $C_{d, r} > 0$ such that for every finite field $\mathbb{F}_q$ with
$q > C_{d, r}$, $r \mid q - 1$, and $f \in \Delta_q(d)$ satisfying `NoPrimMonomialPowerFactor f`,
we have $q \in \mathfrak{B}_f$. -/
theorem exists_threshold_C.{u} (r d : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F],
        C < (Fintype.card F : ℝ) →
        r ∣ Fintype.card F - 1 →
        ∀ {f : FractionRing (MvPolynomial (Fin 2) F)},
          f ∈ DeltaSet F d →
          NoPrimMonomialPowerFactor f →
          Fintype.card F ∈ mathfrakB r f := by
  refine ⟨max 2 ((constK64 ^ 2 * (r : ℝ) * (d : ℝ)) ^ (6 : ℕ)),
    lt_of_lt_of_le two_pos (le_max_left _ _), ?_⟩
  intro F _ _ hq_gt hr_dvd f hDelta hnonmon
  have hq_gt2 : 2 < Fintype.card F := by
    have : (2 : ℝ) < (Fintype.card F : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_gt
    exact_mod_cast this
  have hr_pos : 0 < r := Nat.pos_of_ne_zero fun hr0 ↦ by
    rw [hr0, zero_dvd_iff] at hr_dvd
    omega
  have ⟨f₁, f₂, _, _, hf_eq, hdeg, hdenom, _⟩ := hDelta
  obtain ⟨hd_pos, _⟩ :=
    noPrimMonomialPowerFactor_props hq_gt2 hdeg hdenom (hnonmon f₁ f₂ hf_eq hdenom)
  exact mem_mathfrakB_of_gt_threshold hr_pos hd_pos hr_dvd hDelta hnonmon
    (lt_of_le_of_lt (le_max_right _ _) hq_gt)

end MainSection3

end Papers.arxiv_2410_03836
