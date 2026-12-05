module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, Aritram Dhar, "New
   Borwein-type conjectures", arXiv:2407.13788, https://arxiv.org/abs/2407.13788, DOI:
   https://doi.org/10.1080/10586458.2025.2471935. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13788.Duality
public import Papers.arxiv_2407_13788.ModFiveDuality
public import Papers.arxiv_2407_13788.Conjectures

/-!
# Explicit Polynomial Computations, Duality Applications, and Counterexamples

Formalizes the direct applications of the modulo-3 and modulo-5 duality remarks to `Conjecture21`
and `Conjecture22`, the truncated list-arithmetic polynomial evaluator
(`truncProdOneSub`, `truncPowLinear`, `borweinExps`), concrete coefficient computations for
$X_{11,9}(q)$ and $B_{2,4}(q)$ (including sign-change failures), and the `n = 3` counterexample
for the unrestricted modulo-7 Borwein conjecture via $P_{3,7}(q)$.

## Main declarations

* `Papers.«arxiv-2407.13788».remark1_of_conjecture21`: reversed nonpositive-then-nonnegative sign
  pattern on degrees `3 * m + 1` of `(QSeries.borweinPoly ℤ n 3) ^ i` deduced from
  `Conjecture21`.
* `Papers.«arxiv-2407.13788».remark2_of_conjecture22`: dual nonpositive-then-nonnegative sign
  patterns on degrees `5 * m + 2` and `5 * m + 1` of `(QSeries.borweinPoly ℤ n 5) ^ i` deduced
  from `Conjecture22`.
* `Papers.«arxiv-2407.13788».borweinExps`, `Papers.«arxiv-2407.13788».truncMulOneSub`,
  `Papers.«arxiv-2407.13788».truncProdOneSub`, `Papers.«arxiv-2407.13788».truncAdd`,
  `Papers.«arxiv-2407.13788».truncScale`, `Papers.«arxiv-2407.13788».truncMul`,
  `Papers.«arxiv-2407.13788».truncPowLinear`,
  `Papers.«arxiv-2407.13788».coeff_borweinPoly_pow_linear_eq`: verified truncated coefficient
  evaluator for powers of `QSeries.borweinPoly ℤ n k`.
* `Papers.«arxiv-2407.13788».polyX_eleven_nine_low_coeffs`,
  `Papers.«arxiv-2407.13788».coeff_polyX_eleven_nine_one`,
  `Papers.«arxiv-2407.13788».polyX_eleven_nine_high_coeffs`,
  `Papers.«arxiv-2407.13788».not_hasNonnegCoeffs_polyX_eleven_nine`: low-degree (`0 ≤ m ≤ 13`) and
  high-degree (`1076 ≤ m ≤ 1089`, via palindromicity) coefficient computation of `polyX ℤ 11 9`
  and refutation of its coefficient nonnegativity.
* `Papers.«arxiv-2407.13788».polyB_two_four_eq`,
  `Papers.«arxiv-2407.13788».polyB_two_four_sign_changes`: exact `32`-term polynomial identity for
  `polyB ℤ 2 4` and sign-change witnesses ruling out single nonnegative-then-nonpositive
  thresholds for both `polyB ℤ 2 4` and `polyE ℤ 2 4`.
* `Papers.«arxiv-2407.13788».coeff_borweinPoly_three_seven_55`,
  `Papers.«arxiv-2407.13788».coeff_borweinPoly_three_seven_134`,
  `Papers.«arxiv-2407.13788».not_modSevenSignPatternAt_three`: explicit counterexample coefficients
  at degrees `55` and `134` refuting `QSeries.ModSevenSignPatternAt 3`.

## Source correspondence

* `main.tex` (`arXiv:2407.13788`):
  * Section 2 `\label{rmk1}` applied to `\label{conj21}`: `remark1_of_conjecture21`.
  * Section 2 `\label{rmk2}` applied to `\label{conj22}`: `remark2_of_conjecture22`.
  * Section 3 Item 2 (`X_{11,9}(q)`): `polyX_eleven_nine_low_coeffs`,
    `coeff_polyX_eleven_nine_one`, `polyX_eleven_nine_high_coeffs`,
    `not_hasNonnegCoeffs_polyX_eleven_nine`.
  * Section 3 Item 3 (`B_{2,4}(q)`): `polyB_two_four_eq`, `polyB_two_four_sign_changes`.
  * Section 1 `\label{conj15}` (`n = 3` counterexample): `coeff_borweinPoly_three_seven_55`,
    `coeff_borweinPoly_three_seven_134`, `not_modSevenSignPatternAt_three`.

## Formalization notes

Records the `n = 3` counterexample (`[X^55] P_{3,7} = [X^134] P_{3,7} = 1`) for the
unrestricted modulo-7 conjecture (Conjecture 1.5); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2407_13788

open scoped Polynomial

section DualityConsequences

/-- Application of the modulo-`3` reciprocal duality remark to `Conjecture21`: for every
`i ∈ {4, 5, 6, 7, 8}`, the convergent threshold sequence `α` for the `2 mod 3` coefficients
reverses to a nonpositive-then-nonnegative sign pattern on the `1 mod 3` coefficients of
`(QSeries.borweinPoly ℤ n 3) ^ i` at threshold `(i * n ^ 2 - 1 : ℕ) - α n * (n : ℝ) ^ 2` for all
`n ≥ 1`. -/
theorem remark1_of_conjecture21 (h : Conjecture21) {i : ℕ}
    (hi : i ∈ ({4, 5, 6, 7, 8} : Finset ℕ)) :
    ∃ α : ℕ → ℝ,
      HasLimitInIcc α (modThreeLimitLo i) (modThreeLimitLo i + 1 / 1000) ∧
        ∀ n : ℕ, 1 ≤ n →
          (∀ m : ℕ, (m : ℝ) < (i * n ^ 2 - 1 : ℕ) - α n * (n : ℝ) ^ 2 →
            ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 1) ≤ 0) ∧
          (∀ m : ℕ, (i * n ^ 2 - 1 : ℕ) - α n * (n : ℝ) ^ 2 ≤ (m : ℝ) →
            0 ≤ ((QSeries.borweinPoly ℤ n 3) ^ i).coeff (3 * m + 1)) := by
  obtain ⟨α, hα, hlim⟩ := (h.for_mem hi).exists_threshold_limit
  have hi0 : 0 < i := by
    fin_cases hi <;> decide
  exact ⟨α, hlim, fun n hn ↦ remark1_sign_pattern_of_threshold hn hi0 (hα n hn)⟩

/-- Application of the modulo-`5` reciprocal duality remark to `Conjecture22`: for every
`i ∈ {2, 3}`, the convergent threshold sequences `α` (for `3 mod 5`) and `β` (for `4 mod 5`)
reverse to nonpositive-then-nonnegative sign patterns on the `2 mod 5` and `1 mod 5` coefficients
of `(QSeries.borweinPoly ℤ n 5) ^ i` at thresholds `(2 * i * n ^ 2 - 1 : ℕ) - α n * (n : ℝ) ^ 2`
and `(2 * i * n ^ 2 - 1 : ℕ) - β n * (n : ℝ) ^ 2` for all `n ≥ 1`. -/
theorem remark2_of_conjecture22 (h : Conjecture22) {i : ℕ}
    (hi : i ∈ ({2, 3} : Finset ℕ)) :
    (∃ α : ℕ → ℝ,
      HasLimitInIcc α (modFiveAlphaLimitLo i) (modFiveAlphaLimitLo i + 1 / 1000) ∧
        ∀ n : ℕ, 1 ≤ n →
          (∀ m : ℕ, (m : ℝ) < (2 * i * n ^ 2 - 1 : ℕ) - α n * (n : ℝ) ^ 2 →
            ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 2) ≤ 0) ∧
          (∀ m : ℕ, (2 * i * n ^ 2 - 1 : ℕ) - α n * (n : ℝ) ^ 2 ≤ (m : ℝ) →
            0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 2))) ∧
    (∃ β : ℕ → ℝ,
      HasLimitInIcc β (modFiveBetaLimitLo i) (modFiveBetaLimitLo i + 1 / 1000) ∧
        ∀ n : ℕ, 1 ≤ n →
          (∀ m : ℕ, (m : ℝ) < (2 * i * n ^ 2 - 1 : ℕ) - β n * (n : ℝ) ^ 2 →
            ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 1) ≤ 0) ∧
          (∀ m : ℕ, (2 * i * n ^ 2 - 1 : ℕ) - β n * (n : ℝ) ^ 2 ≤ (m : ℝ) →
            0 ≤ ((QSeries.borweinPoly ℤ n 5) ^ i).coeff (5 * m + 1))) := by
  obtain ⟨_, ⟨α, hα, hlimα⟩, ⟨β, hβ, hlimβ⟩⟩ := (conjecture22For_iff.mp (h.for_mem hi))
  have hi0 : 0 < i := by
    fin_cases hi <;> decide
  exact ⟨⟨α, hlimα, fun n hn ↦ remark2_sign_pattern_two_of_threshold hn hi0 (hα n hn)⟩,
    ⟨β, hlimβ, fun n hn ↦ remark2_sign_pattern_one_of_threshold hn hi0 (hβ n hn)⟩⟩

end DualityConsequences

section TruncatedEvaluator

/-- Multiply a coefficient list truncated to length `lim` by `1 - X ^ d`. -/
@[expose] def truncMulOneSub (d lim : ℕ) (xs : List ℤ) : List ℤ :=
  let ys := (xs ++ List.replicate lim 0).take lim
  List.zipWith (· - ·) ys (List.replicate d 0 ++ ys)

/-- Multiply out `∏_{d ∈ ds} (1 - X ^ d)` truncated to length `lim`. -/
@[expose] def truncProdOneSub (lim : ℕ) : List ℕ → List ℤ
  | [] => [1].take lim
  | d :: ds => truncMulOneSub d lim (truncProdOneSub lim ds)

private noncomputable def prodOneSub : List ℕ → ℤ[X]
  | [] => 1
  | d :: ds => (1 - Polynomial.X ^ d) * prodOneSub ds

/-- Exponent list `[k * r + j | 0 ≤ r < n, 1 ≤ j < k]` for `QSeries.borweinPoly ℤ n k`. -/
@[expose] def borweinExps (n k : ℕ) : List ℕ :=
  (List.range n).flatMap fun r ↦ (List.range' 1 (k - 1)).map (k * r + ·)

/-- Pointwise addition of coefficient lists representing integer polynomials. -/
@[expose] def truncAdd : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: truncAdd xs ys

/-- Scale a coefficient list by `c : ℤ`, collapsing to `[]` when `c = 0`. -/
@[expose] def truncScale (c : ℤ) (xs : List ℤ) : List ℤ :=
  if c = 0 then [] else xs.map (c * ·)

/-- Multiply two coefficient lists truncated to length `lim`. -/
@[expose] def truncMul (lim : ℕ) (xs ys : List ℤ) : List ℤ :=
  match lim, xs with
  | 0, _ => []
  | _, [] => []
  | lim + 1, x :: xs =>
    truncAdd (truncScale x (ys.take (lim + 1))) (0 :: truncMul lim xs ys)

private def truncPowAux (lim : ℕ) (xs : List ℤ) : ℕ → ℕ → List ℤ
  | 0, _ => [1].take lim
  | fuel + 1, e =>
    if e = 0 then [1].take lim
    else if e = 1 then xs.take lim
    else
      let half := truncPowAux lim xs fuel (e / 2)
      let sq := truncMul lim half half
      if e % 2 = 0 then sq else truncMul lim xs sq

private def truncPow (lim : ℕ) (xs : List ℤ) (e : ℕ) : List ℤ :=
  truncPowAux lim xs e e

/-- Linear repeated multiplication computing `xs ^ e` truncated to length `lim`. -/
@[expose] def truncPowLinear (lim : ℕ) (xs : List ℤ) : ℕ → List ℤ
  | 0 => [1].take lim
  | 1 => xs.take lim
  | e + 2 => truncMul lim xs (truncPowLinear lim xs (e + 1))

private def takeStep (step : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | 0, x :: xs => x :: takeStep step (step - 1) xs
  | skip + 1, _ :: xs => takeStep step skip xs

private noncomputable def polyOfList : List ℤ → ℤ[X]
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * polyOfList as

private lemma getD_eq_zero_of_le (xs : List ℤ) {i : ℕ} (hi : xs.length ≤ i) :
    xs.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]
  rfl

private lemma coeff_polyOfList (xs : List ℤ) (m : ℕ) :
    (polyOfList xs).coeff m = xs.getD m 0 := by
  induction xs generalizing m with
  | nil => simp [polyOfList]
  | cons a as ih =>
    cases m with
    | zero => simp [polyOfList]
    | succ m =>
      rw [polyOfList, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
        Polynomial.coeff_X_mul, ih]
      rfl

private lemma getD_takeStep {step : ℕ} (hstep : 0 < step) (skip : ℕ) (xs : List ℤ) (m : ℕ) :
    (takeStep step skip xs).getD m 0 = xs.getD (step * m + skip) 0 := by
  induction xs generalizing skip m with
  | nil => simp [takeStep]
  | cons x xs ih =>
    cases skip with
    | zero =>
      cases m with
      | zero => simp [takeStep]
      | succ m =>
        have hmul : step * (m + 1) + 0 = (step * m + (step - 1)) + 1 := by
          rw [add_zero, mul_add, mul_one]
          omega
        rw [takeStep, List.getD_cons_succ, ih, hmul, List.getD_cons_succ]
    | succ skip =>
      have hadd : step * m + (skip + 1) = (step * m + skip) + 1 := by omega
      rw [takeStep, ih, hadd, List.getD_cons_succ]

private lemma length_truncMulOneSub_le (d lim : ℕ) (xs : List ℤ) :
    (truncMulOneSub d lim xs).length ≤ lim := by
  simp only [truncMulOneSub, List.length_zipWith, List.length_take, List.length_append,
    List.length_replicate]
  omega

private lemma length_truncProdOneSub_le (lim : ℕ) (ds : List ℕ) :
    (truncProdOneSub lim ds).length ≤ lim := by
  induction ds with
  | nil => simp [truncProdOneSub]
  | cons d ds _ => exact length_truncMulOneSub_le d lim _

private lemma length_truncAdd_le (xs ys : List ℤ) :
    (truncAdd xs ys).length ≤ max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [truncAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [truncAdd]
    | cons y ys =>
      simp only [truncAdd, List.length_cons]
      have := ih ys
      omega

private lemma length_truncScale_le (c : ℤ) (xs : List ℤ) :
    (truncScale c xs).length ≤ xs.length := by
  rw [truncScale]
  split_ifs <;> simp

private lemma length_truncMul_le (lim : ℕ) (xs ys : List ℤ) :
    (truncMul lim xs ys).length ≤ lim := by
  induction lim generalizing xs with
  | zero => simp [truncMul]
  | succ lim ih =>
    cases xs with
    | nil => simp [truncMul]
    | cons x xs =>
      simp only [truncMul]
      have h1 : (truncScale x (ys.take (lim + 1))).length ≤ lim + 1 :=
        (length_truncScale_le _ _).trans (List.length_take_le (lim + 1) ys)
      have h2 : (0 :: truncMul lim xs ys).length ≤ lim + 1 := by
        simp only [List.length_cons]
        have := ih xs
        omega
      exact (length_truncAdd_le _ _).trans (max_le h1 h2)

private lemma length_truncPowAux_le (lim : ℕ) (xs : List ℤ) (fuel e : ℕ) :
    (truncPowAux lim xs fuel e).length ≤ lim := by
  cases fuel with
  | zero => simp [truncPowAux]
  | succ fuel =>
    rw [truncPowAux]
    split_ifs
    · simp
    · simp only [List.length_take]; omega
    · exact length_truncMul_le lim _ _
    · exact length_truncMul_le lim _ _

private lemma length_truncPow_le (lim : ℕ) (xs : List ℤ) (e : ℕ) :
    (truncPow lim xs e).length ≤ lim :=
  length_truncPowAux_le lim xs e e

private lemma length_truncPowLinear_le (lim : ℕ) (xs : List ℤ) (e : ℕ) :
    (truncPowLinear lim xs e).length ≤ lim := by
  cases e with
  | zero => simp [truncPowLinear]
  | succ e =>
    cases e with
    | zero => rw [truncPowLinear]; simp only [List.length_take]; omega
    | succ e => rw [truncPowLinear]; exact length_truncMul_le lim _ _

private lemma getElem?_take_append_replicate (xs : List ℤ) (lim i : ℕ) (hi : i < lim) :
    ((xs ++ List.replicate lim 0).take lim)[i]? = some (xs.getD i 0) := by
  rw [List.getElem?_take, ite_eq_left hi, List.getElem?_append]
  split_ifs with hlen
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
    rfl
  · rw [List.getElem?_replicate, ite_eq_left (by omega), getD_eq_zero_of_le xs (not_lt.mp hlen)]

private lemma getD_truncMulOneSub (d lim : ℕ) (xs : List ℤ) {i : ℕ} (hi : i < lim) :
    (truncMulOneSub d lim xs).getD i 0 =
      xs.getD i 0 - if d ≤ i then xs.getD (i - d) 0 else 0 := by
  rw [truncMulOneSub, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
    getElem?_take_append_replicate xs lim i hi]
  by_cases hdi : d ≤ i
  · rw [ite_eq_left hdi, List.getElem?_append_right (by simp [hdi]), List.length_replicate,
      getElem?_take_append_replicate xs lim (i - d) (by omega)]
    rfl
  · rw [ite_eq_right hdi, List.getElem?_append_left (by simp [not_le.mp hdi]),
      List.getElem?_replicate, ite_eq_left (not_le.mp hdi)]
    rfl

private lemma coeff_prodOneSub_eq_truncProdOneSub (lim : ℕ) (ds : List ℕ) :
    ∀ i < lim, (prodOneSub ds).coeff i = (truncProdOneSub lim ds).getD i 0 := by
  induction ds with
  | nil =>
    intro i hi
    rcases lim with _ | lim
    · omega
    · rcases i with _ | i <;> simp [prodOneSub, truncProdOneSub, Polynomial.coeff_one]
  | cons d ds ih =>
    intro i hi
    rw [prodOneSub, truncProdOneSub, getD_truncMulOneSub d lim _ hi, sub_mul, one_mul,
      Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul']
    rw [ih i hi]
    split_ifs with hdi
    · rw [ih (i - d) (by omega)]
    · rfl

private lemma prodOneSub_append (l₁ l₂ : List ℕ) :
    prodOneSub (l₁ ++ l₂) = prodOneSub l₁ * prodOneSub l₂ := by
  induction l₁ with
  | nil => simp [prodOneSub]
  | cons d ds ih => simp [prodOneSub, ih, mul_assoc]

private lemma prod_Ico_one_eq_prodOneSub (m k : ℕ) :
    (∏ j ∈ Finset.Ico 1 k, (1 - Polynomial.X ^ (m + j) : ℤ[X])) =
      prodOneSub ((List.range' 1 (k - 1)).map (m + ·)) := by
  induction k with
  | zero => simp [prodOneSub]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [prodOneSub]
    · rw [Finset.prod_Ico_succ_top hk, ih, show k + 1 - 1 = (k - 1) + 1 by omega,
        List.range'_concat, List.map_append, prodOneSub_append, List.map_singleton,
        show 1 + 1 * (k - 1) = k by omega]
      simp [prodOneSub]

private lemma borweinPoly_eq_prodOneSub (n k : ℕ) :
    QSeries.borweinPoly ℤ n k = prodOneSub (borweinExps n k) := by
  induction n with
  | zero => simp [borweinExps, prodOneSub]
  | succ n ih =>
    rw [QSeries.borweinPoly_succ_left, ih]
    conv_rhs => rw [borweinExps, List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rw [prodOneSub_append, prod_Ico_one_eq_prodOneSub]
    rfl

private lemma getD_truncAdd (xs ys : List ℤ) (i : ℕ) :
    (truncAdd xs ys).getD i 0 = xs.getD i 0 + ys.getD i 0 := by
  induction xs generalizing ys i with
  | nil => cases ys <;> simp [truncAdd]
  | cons x xs ih =>
    cases ys with
    | nil => simp [truncAdd]
    | cons y ys =>
      cases i with
      | zero => simp [truncAdd]
      | succ i =>
        rw [truncAdd, List.getD_cons_succ, List.getD_cons_succ, List.getD_cons_succ, ih]

private lemma getD_truncScale (c : ℤ) (xs : List ℤ) (i : ℕ) :
    (truncScale c xs).getD i 0 = c * xs.getD i 0 := by
  rw [truncScale]
  split_ifs with hc
  · subst hc; simp
  · by_cases hi : i < xs.length
    · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi]
    · have hi' : xs.length ≤ i := not_lt.mp hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_none hi',
        getD_eq_zero_of_le xs hi']
      simp

private lemma getD_take_of_lt (xs : List ℤ) {lim i : ℕ} (hi : i < lim) :
    (xs.take lim).getD i 0 = xs.getD i 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left hi, List.getD_eq_getElem?_getD]

private lemma coeff_polyOfList_mul_eq_truncMul (lim : ℕ) (xs ys : List ℤ) {q : ℤ[X]}
    (hq : ∀ j < lim, q.coeff j = ys.getD j 0) :
    ∀ i < lim, (polyOfList xs * q).coeff i = (truncMul lim xs ys).getD i 0 := by
  induction lim generalizing xs with
  | zero => intro i hi; omega
  | succ lim ih =>
    intro i hi
    cases xs with
    | nil => simp [polyOfList, truncMul]
    | cons x xs =>
      rw [polyOfList, add_mul, mul_assoc, Polynomial.C_mul', Polynomial.coeff_add,
        AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, truncMul, getD_truncAdd, hq i hi,
        ← getD_take_of_lt ys hi, ← getD_truncScale]
      congr 1
      cases i with
      | zero => simp
      | succ i =>
        rw [Polynomial.coeff_X_mul, ih xs (fun j hj ↦ hq j (by omega)) i (by omega)]
        rfl

private lemma coeff_mul_congr_lt {p₁ p₂ q₁ q₂ : ℤ[X]} {lim : ℕ}
    (hp : ∀ j < lim, p₁.coeff j = p₂.coeff j)
    (hq : ∀ j < lim, q₁.coeff j = q₂.coeff j) :
    ∀ i < lim, (p₁ * q₁).coeff i = (p₂ * q₂).coeff i := by
  intro i hi
  rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_antidiagonal.mp hx
  rw [hp x.1 (by omega), hq x.2 (by omega)]

private lemma coeff_mul_eq_truncMul (lim : ℕ) {p q : ℤ[X]} {xs ys : List ℤ}
    (hp : ∀ j < lim, p.coeff j = xs.getD j 0)
    (hq : ∀ j < lim, q.coeff j = ys.getD j 0) :
    ∀ i < lim, (p * q).coeff i = (truncMul lim xs ys).getD i 0 := by
  intro i hi
  have h1 : ∀ j < lim, p.coeff j = (polyOfList xs).coeff j := fun j hj ↦ by
    rw [coeff_polyOfList, hp j hj]
  rw [coeff_mul_congr_lt h1 (fun j _ ↦ rfl) i hi]
  exact coeff_polyOfList_mul_eq_truncMul lim xs ys hq i hi

private lemma coeff_pow_eq_truncPowAux (lim : ℕ) {p : ℤ[X]} {xs : List ℤ}
    (hp : ∀ j < lim, p.coeff j = xs.getD j 0) :
    ∀ fuel e : ℕ, e ≤ fuel →
      ∀ i < lim, (p ^ e).coeff i = (truncPowAux lim xs fuel e).getD i 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he i hi
    obtain rfl : e = 0 := Nat.le_zero.mp he
    rcases lim with _ | lim
    · omega
    · rcases i with _ | i <;> simp [truncPowAux, Polynomial.coeff_one]
  | succ fuel ih =>
    intro e he i hi
    rw [truncPowAux]
    split_ifs with he0 he1 heven
    · subst he0
      rcases lim with _ | lim
      · omega
      · rcases i with _ | i <;> simp [Polynomial.coeff_one]
    · subst he1
      rw [pow_one, getD_take_of_lt xs hi]
      exact hp i hi
    · have hhalf : ∀ j < lim, (p ^ (e / 2)).coeff j =
          (truncPowAux lim xs fuel (e / 2)).getD j 0 :=
        ih (e / 2) (by omega)
      have hexp : e = e / 2 + e / 2 := by omega
      conv_lhs => rw [hexp, pow_add]
      exact coeff_mul_eq_truncMul lim hhalf hhalf i hi
    · have hhalf : ∀ j < lim, (p ^ (e / 2)).coeff j =
          (truncPowAux lim xs fuel (e / 2)).getD j 0 :=
        ih (e / 2) (by omega)
      have hsq := coeff_mul_eq_truncMul lim hhalf hhalf
      have hexp : e = 1 + (e / 2 + e / 2) := by omega
      conv_lhs => rw [hexp, pow_add, pow_one, pow_add]
      exact coeff_mul_eq_truncMul lim hp hsq i hi

private lemma coeff_pow_eq_truncPow (lim : ℕ) {p : ℤ[X]} {xs : List ℤ}
    (hp : ∀ j < lim, p.coeff j = xs.getD j 0) (e : ℕ) :
    ∀ i < lim, (p ^ e).coeff i = (truncPow lim xs e).getD i 0 :=
  coeff_pow_eq_truncPowAux lim hp e e le_rfl

private lemma coeff_pow_eq_truncPowLinear (lim : ℕ) {p : ℤ[X]} {xs : List ℤ}
    (hp : ∀ j < lim, p.coeff j = xs.getD j 0) (e : ℕ) :
    ∀ i < lim, (p ^ e).coeff i = (truncPowLinear lim xs e).getD i 0 := by
  induction e with
  | zero =>
    intro i hi
    rcases lim with _ | lim
    · omega
    · rcases i with _ | i <;> simp [truncPowLinear, Polynomial.coeff_one]
  | succ e ih =>
    rcases e with _ | e
    · intro i hi
      rw [pow_one, truncPowLinear, getD_take_of_lt xs hi]
      exact hp i hi
    · intro i hi
      rw [pow_succ', truncPowLinear]
      exact coeff_mul_eq_truncMul lim hp ih i hi

private lemma coeff_borweinPoly_pow_eq_lt {n k e lim i : ℕ} (hi : i < lim) :
    ((QSeries.borweinPoly ℤ n k) ^ e).coeff i =
      (truncPow lim (truncProdOneSub lim (borweinExps n k)) e).getD i 0 := by
  rw [borweinPoly_eq_prodOneSub]
  exact coeff_pow_eq_truncPow lim (coeff_prodOneSub_eq_truncProdOneSub lim _) e i hi

private lemma coeff_borweinPoly_pow_linear_eq_lt {n k e lim0 lim i : ℕ}
    (hlim0 : k * (k - 1) / 2 * n ^ 2 < lim0) (hi : i < lim) :
    ((QSeries.borweinPoly ℤ n k) ^ e).coeff i =
      (truncPowLinear lim (truncProdOneSub lim0 (borweinExps n k)) e).getD i 0 := by
  have hp : ∀ j < lim, (QSeries.borweinPoly ℤ n k).coeff j =
      (truncProdOneSub lim0 (borweinExps n k)).getD j 0 := by
    intro j _
    by_cases hj : j < lim0
    · rw [borweinPoly_eq_prodOneSub]
      exact coeff_prodOneSub_eq_truncProdOneSub lim0 _ j hj
    · have hdeg : (QSeries.borweinPoly ℤ n k).natDegree < j := by
        rw [QSeries.natDegree_borweinPoly]
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg,
        getD_eq_zero_of_le _ ((length_truncProdOneSub_le lim0 _).trans (not_lt.mp hj))]
  exact coeff_pow_eq_truncPowLinear lim hp e i hi

/-- Coefficient extraction formula equating `((QSeries.borweinPoly ℤ n k) ^ e).coeff i` with the
truncated list computation `truncPowLinear lim (truncProdOneSub lim0 (borweinExps n k)) e`. -/
theorem coeff_borweinPoly_pow_linear_eq {n k e lim0 lim : ℕ}
    (hlim0 : k * (k - 1) / 2 * n ^ 2 < lim0)
    (hlim : e * (k * (k - 1) / 2 * n ^ 2) < lim) (i : ℕ) :
    ((QSeries.borweinPoly ℤ n k) ^ e).coeff i =
      (truncPowLinear lim (truncProdOneSub lim0 (borweinExps n k)) e).getD i 0 := by
  by_cases hi : i < lim
  · exact coeff_borweinPoly_pow_linear_eq_lt hlim0 hi
  · have hdeg : ((QSeries.borweinPoly ℤ n k) ^ e).natDegree < i := by
      rw [QSeries.natDegree_borweinPoly_pow]
      omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg,
      getD_eq_zero_of_le _ ((length_truncPowLinear_le lim _ e).trans (not_lt.mp hi))]

end TruncatedEvaluator

section SectionThreeWitnesses

/-- Exact low-degree (`0 ≤ m ≤ 13`) coefficients of `polyX ℤ 11 9`. -/
theorem polyX_eleven_nine_low_coeffs :
    ∀ m : Fin 14,
      (polyX ℤ 11 9).coeff m =
        ([1, -3, 0, 8, -9, 0, 17, -27, 0, 46, -57, 0, 260, 1899] : List ℤ).getD m 0 := by
  have hxs :
      takeStep 3 0 (truncPow 40 (truncProdOneSub 40 (borweinExps 11 3)) 9) =
        [1, -3, 0, 8, -9, 0, 17, -27, 0, 46, -57, 0, 260, 1899] := rfl
  intro m
  rw [coeff_polyX, coeff_borweinPoly_pow_eq_lt (n := 11) (k := 3) (e := 9) (lim := 40)
    (by omega), ← add_zero (3 * m.1), ← getD_takeStep (by decide : 0 < 3) 0, hxs]

/-- Explicit negative coefficient `(polyX ℤ 11 9).coeff 1 = -3`. -/
theorem coeff_polyX_eleven_nine_one : (polyX ℤ 11 9).coeff 1 = -3 :=
  polyX_eleven_nine_low_coeffs ⟨1, by decide⟩

/-- Exact high-degree (`1076 + m` for `0 ≤ m ≤ 13`) coefficients of `polyX ℤ 11 9` deduced from
palindromicity around degree `1089`. -/
theorem polyX_eleven_nine_high_coeffs :
    ∀ m : Fin 14,
      (polyX ℤ 11 9).coeff (1076 + m) =
        ([1899, 260, 0, -57, 46, 0, -27, 17, 0, -9, 8, 0, -3, 1] : List ℤ).getD m 0 := by
  intro m
  rw [coeff_polyX_sub ℤ 11 9 (m := 1076 + m) (by omega),
    show 9 * 11 ^ 2 - (1076 + m.1) = 13 - m.1 by omega,
    polyX_eleven_nine_low_coeffs ⟨13 - m.1, by omega⟩]
  fin_cases m <;> rfl

/-- Counterexample showing `polyX ℤ 11 9` does not have all nonnegative coefficients. -/
theorem not_hasNonnegCoeffs_polyX_eleven_nine : ¬ (polyX ℤ 11 9).HasNonnegCoeffs := by
  intro h
  have hc := h.coeff_nonneg 1
  rw [coeff_polyX_eleven_nine_one] at hc
  omega

private lemma polyB_two_four_eq_polyOfList :
    polyB ℤ 2 4 =
      polyOfList [-4, -26, -108, -326, -748, -1536, -2644, -4352, -6200, -8418, -10544, -11369,
        -12772, -11134, -10072, -7762, -3696, -2348, 1420, 2281, 2924, 3422, 2300, 1983, 1044,
        522, 168, -15, -48, -42, -20, -5] := by
  have hxs :
      takeStep 5 1 (truncPowLinear 157 (truncProdOneSub 41 (borweinExps 2 5)) 4) =
        [-4, -26, -108, -326, -748, -1536, -2644, -4352, -6200, -8418, -10544, -11369, -12772,
          -11134, -10072, -7762, -3696, -2348, 1420, 2281, 2924, 3422, 2300, 1983, 1044, 522,
          168, -15, -48, -42, -20, -5] := rfl
  ext m
  rw [coeff_polyOfList]
  by_cases hm : m < 32
  · rw [coeff_polyB, coeff_borweinPoly_pow_linear_eq_lt (n := 2) (k := 5) (e := 4) (lim0 := 41)
      (lim := 157) (by decide) (by omega), ← getD_takeStep (by decide : 0 < 5) 1, hxs]
  · have hdeg : (polyB ℤ 2 4).natDegree < m :=
      (natDegree_polyB_le ℤ (by decide) (by decide)).trans_lt (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg,
      getD_eq_zero_of_le _ (by simp only [List.length_cons, List.length_nil]; omega)]

/-- Exact `32`-term expansion of `polyB ℤ 2 4` in `ℤ[X]`. -/
theorem polyB_two_four_eq :
    polyB ℤ 2 4 =
      -4 - 26 * Polynomial.X - 108 * Polynomial.X ^ 2 - 326 * Polynomial.X ^ 3 -
        748 * Polynomial.X ^ 4 - 1536 * Polynomial.X ^ 5 - 2644 * Polynomial.X ^ 6 -
        4352 * Polynomial.X ^ 7 - 6200 * Polynomial.X ^ 8 - 8418 * Polynomial.X ^ 9 -
        10544 * Polynomial.X ^ 10 - 11369 * Polynomial.X ^ 11 - 12772 * Polynomial.X ^ 12 -
        11134 * Polynomial.X ^ 13 - 10072 * Polynomial.X ^ 14 - 7762 * Polynomial.X ^ 15 -
        3696 * Polynomial.X ^ 16 - 2348 * Polynomial.X ^ 17 + 1420 * Polynomial.X ^ 18 +
        2281 * Polynomial.X ^ 19 + 2924 * Polynomial.X ^ 20 + 3422 * Polynomial.X ^ 21 +
        2300 * Polynomial.X ^ 22 + 1983 * Polynomial.X ^ 23 + 1044 * Polynomial.X ^ 24 +
        522 * Polynomial.X ^ 25 + 168 * Polynomial.X ^ 26 - 15 * Polynomial.X ^ 27 -
        48 * Polynomial.X ^ 28 - 42 * Polynomial.X ^ 29 - 20 * Polynomial.X ^ 30 -
        5 * Polynomial.X ^ 31 := by
  rw [polyB_two_four_eq_polyOfList]
  simp only [polyOfList, map_neg, map_ofNat]
  ring

private lemma not_hasThreshold_of_neg_pos {c : ℕ → ℤ} {a b : ℕ} (hab : a ≤ b)
    (ha : c a < 0) (hb : 0 < c b) :
    ¬ ∃ T : ℝ, QSeries.HasSingleNonnegNonposThreshold c T := by
  rintro ⟨T, hT⟩
  rw [QSeries.hasSingleNonnegNonposThreshold_iff] at hT
  by_cases haT : (a : ℝ) ≤ T
  · exact absurd (hT.1 a haT) (not_le.mpr ha)
  · have hTa : T < (a : ℝ) := not_le.mp haT
    have hTb : T < (b : ℝ) := hTa.trans_le (Nat.cast_le.mpr hab)
    exact absurd (hT.2 b hTb) (not_le.mpr hb)

/-- Explicit sign-change witnesses for `polyB ℤ 2 4` at degrees `0`, `18`, and `27`, ruling out
any single nonnegative-then-nonpositive threshold for both `polyB ℤ 2 4` and its dual
`polyE ℤ 2 4`. -/
theorem polyB_two_four_sign_changes :
    (polyB ℤ 2 4).coeff 0 = -4 ∧
      (polyB ℤ 2 4).coeff 18 = 1420 ∧
      (polyB ℤ 2 4).coeff 27 = -15 ∧
      (¬ ∃ T : ℝ, QSeries.HasSingleNonnegNonposThreshold (fun m ↦ (polyB ℤ 2 4).coeff m) T) ∧
      (¬ ∃ T : ℝ, QSeries.HasSingleNonnegNonposThreshold (fun m ↦ (polyE ℤ 2 4).coeff m) T) := by
  have hc0 : (polyB ℤ 2 4).coeff 0 = -4 := by
    rw [polyB_two_four_eq_polyOfList, coeff_polyOfList]
    rfl
  have hc18 : (polyB ℤ 2 4).coeff 18 = 1420 := by
    rw [polyB_two_four_eq_polyOfList, coeff_polyOfList]
    rfl
  have hc27 : (polyB ℤ 2 4).coeff 27 = -15 := by
    rw [polyB_two_four_eq_polyOfList, coeff_polyOfList]
    rfl
  have he4 : (polyE ℤ 2 4).coeff 4 = -15 := by
    rw [coeff_polyE_eq_coeff_polyB_sub ℤ (by decide) (by decide) (by decide),
      show 2 * 4 * 2 ^ 2 - 1 - 4 = 27 by decide, hc27]
  have he13 : (polyE ℤ 2 4).coeff 13 = 1420 := by
    rw [coeff_polyE_eq_coeff_polyB_sub ℤ (by decide) (by decide) (by decide),
      show 2 * 4 * 2 ^ 2 - 1 - 13 = 18 by decide, hc18]
  refine ⟨hc0, hc18, hc27,
    not_hasThreshold_of_neg_pos (by decide : 0 ≤ 18) (by omega) (by omega),
    not_hasThreshold_of_neg_pos (by decide : 4 ≤ 13) (by omega) (by omega)⟩

end SectionThreeWitnesses

section ModSevenErratumWitness

/-- Explicit counterexample coefficient `[X^55] borweinPoly ℤ 3 7 = 1` (`55 ≡ 6 mod 7`). -/
theorem coeff_borweinPoly_three_seven_55 : (QSeries.borweinPoly ℤ 3 7).coeff 55 = 1 := by
  have hpow : (QSeries.borweinPoly ℤ 3 7).coeff 55 =
      ((QSeries.borweinPoly ℤ 3 7) ^ 1).coeff 55 := by simp
  rw [hpow, coeff_borweinPoly_pow_eq_lt (n := 3) (k := 7) (e := 1) (lim := 56) (by decide)]
  rfl

/-- Explicit counterexample coefficient `[X^134] borweinPoly ℤ 3 7 = 1` (`134 ≡ 1 mod 7`), deduced
by palindromicity at degree `189`. -/
theorem coeff_borweinPoly_three_seven_134 : (QSeries.borweinPoly ℤ 3 7).coeff 134 = 1 := by
  have hrec : (QSeries.borweinPoly ℤ 3 7).IsReciprocalAt 189 := by
    simpa using QSeries.isReciprocalAt_borweinPoly_of_odd ℤ 3 ⟨3, rfl⟩
  rw [hrec.coeff_sub (k := 134) (by decide), show 189 - 134 = 55 by decide]
  exact coeff_borweinPoly_three_seven_55

/-- Failure of `QSeries.ModSevenSignPatternAt` at `n = 3` (since `55 = 7 * 7 + 6` has
coefficient `1 > 0`). -/
theorem not_modSevenSignPatternAt_three : ¬ QSeries.ModSevenSignPatternAt 3 := by
  rintro ⟨T, hT⟩
  have h6 := (PaperLib.QSeries.modSevenSignPatternAt_iff 3 T).mp hT |>.2.2.2.2.1 7
  rw [show 7 * 7 + 6 = 55 by decide, coeff_borweinPoly_three_seven_55] at h6
  omega

end ModSevenErratumWitness

end Papers.arxiv_2407_13788
