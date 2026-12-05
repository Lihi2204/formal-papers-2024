module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avital Boruchovsky, Tuvi Etzion, Ron M.
   Roth, "On Nearly Perfect Covering Codes", arXiv:2405.00258, https://arxiv.org/abs/2405.00258,
   DOI: https://doi.org/10.1109/tit.2025.3528303. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00258.WeightDist

/-!
# Weight Enumerators, Type A/B/C Distance Distributions, and Even-Parity Corollaries

Formalizes Section IV.B (`\label{thm:weightenumerator}` through `\label{cor:evenpairs}`) of
Boruchovsky, Etzion, and Roth, *On Nearly Perfect Covering Codes*
(`main.tex`, lines 1400–1551), plus non-trivial domain witnesses.
-/

public section

namespace Papers.arxiv_2405_00258

open InformationTheory TauCeti Finset Function Set Polynomial

section Helpers
private lemma zmod2_pi_add_self {ι : Type*} (x : ι → ZMod 2) : x + x = 0 := funext fun i ↦ by
  have h : ∀ a : ZMod 2, a + a = 0 := (by decide); exact h (x i)
private lemma zmod2_pi_add_cancel_left {ι : Type*} (x y : ι → ZMod 2) : x + (x + y) = y :=
  funext fun i ↦ by have h : ∀ a b : ZMod 2, a + (a + b) = b := (by decide); exact h (x i) (y i)
private lemma even_hammingDist_iff_even_hammingNorm {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    Even (hammingDist x y) ↔ (Even (hammingNorm x) ↔ Even (hammingNorm y)) := by
  have hxy : -x + y = x + y := funext fun i ↦ by
    have h : ∀ a : ZMod 2, -a = a := (by decide); rw [Pi.add_apply, Pi.neg_apply, h]; rfl
  have := hammingNorm_add_add_two_mul_card_support_inter x y
  rw [hammingDist_eq_hammingNorm, hxy, Nat.even_iff, Nat.even_iff, Nat.even_iff]; omega
private lemma neg_one_pow_hammingNorm_add {ι : Type*} [Fintype ι] (x y : ι → ZMod 2) :
    (-1 : ℤ) ^ hammingNorm (x + y) = (-1 : ℤ) ^ hammingNorm x * (-1 : ℤ) ^ hammingNorm y := by
  have hmod : ∀ m : ℕ, (-1 : ℤ) ^ m = (-1 : ℤ) ^ (m % 2) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have := hammingNorm_add_add_two_mul_card_support_inter x y
  rw [← pow_add, hmod, hmod (hammingNorm x + hammingNorm y),
    show hammingNorm (x + y) % 2 = (hammingNorm x + hammingNorm y) % 2 by omega]
private lemma one_add_X_mul_one_sub_X_pow (k : ℕ) :
    (1 + (X : Polynomial ℚ)) ^ k * (1 - X) ^ k = (1 - X ^ 2) ^ k := by
  rw [← mul_pow]; congr 1; ring
private lemma natCard_sep_eq_card_filter {α : Type*} (S : Set α) (hS : S.Finite) (q : α → Prop)
    [DecidablePred q] : Nat.card ↥{x ∈ S | q x} = (hS.toFinset.filter q).card := by
  rw [show {x ∈ S | q x} = ((hS.toFinset.filter q : Finset α) : Set α) from by ext; simp,
    Nat.card_coe_set_eq, Set.ncard_coe_finset]
end Helpers

/-! ### 1. Weight enumerator of NP1CC translates -/

section WeightEnumeratorTheorem
variable {ι : Type*} [Fintype ι]
private lemma aeval_weightTransformPoly_np1cc {T : Set (ι → ZMod 2)} (hT : IsNP1CC T) :
    MvPolynomial.aeval ![1 + (Polynomial.X : Polynomial ℚ), 1 - Polynomial.X]
        (weightTransformPoly T) =
      (1 + Polynomial.X) ^ Fintype.card ι +
        Polynomial.C (weightTransform T (Fintype.card ι / 2)) *
          (1 + Polynomial.X) ^ (Fintype.card ι / 2) * (1 - Polynomial.X) ^ (Fintype.card ι / 2) +
        Polynomial.C (weightTransform T (Fintype.card ι / 2 + 1)) *
          (1 + Polynomial.X) ^ (Fintype.card ι / 2 - 1) *
          (1 - Polynomial.X) ^ (Fintype.card ι / 2 + 1) := by
  let n := Fintype.card ι; obtain ⟨k, hk⟩ := hT.even_card
  have hn2 : 2 ≤ n := (hT.two_le_card); have hh_pos : 0 < n / 2 := (by omega)
  rw [weightTransformPoly_def, ← Finset.sum_subset (s₁ := ({0, n / 2, n / 2 + 1} : Finset ℕ))]
  · rw [Finset.sum_insert (by simp [hh_pos.ne]), Finset.sum_pair (by omega : n / 2 ≠ n / 2 + 1),
      weightTransform_zero hT.nonempty, show n - n / 2 = n / 2 by omega,
      show n - (n / 2 + 1) = n / 2 - 1 by omega]
    simp [map_add, map_mul, map_pow, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, algebraMap_eq]; ring
  · intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rw [Finset.mem_range]; rcases hw with rfl | rfl | rfl <;> omega
  · intro w _ hws; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hws
    rw [weightTransform_eq_zero_of_ne_np1cc hT hws.1 hws.2.1 hws.2.2, map_zero, zero_mul, zero_mul]

/-- **MacWilliams expansion of any NP1CC weight polynomial** in terms of `(A_0, A_1)`. -/
theorem weightPolynomial_np1cc_factored {T : Set (ι → ZMod 2)} (hT : IsNP1CC T) :
    let n := Fintype.card ι
    Polynomial.map (Int.castRingHom ℚ) T.weightPolynomial =
      Polynomial.C (n : ℚ)⁻¹ * (1 + Polynomial.X) ^ n +
        Polynomial.C ((T.weightDistribution 0 : ℚ) - (1 - (T.weightDistribution 1 : ℚ)) / 2 -
          (n : ℚ)⁻¹) * (1 + Polynomial.X) ^ (n / 2) * (1 - Polynomial.X) ^ (n / 2) +
        Polynomial.C ((1 - (T.weightDistribution 1 : ℚ)) / 2) *
          (1 + Polynomial.X) ^ (n / 2 - 1) * (1 - Polynomial.X) ^ (n / 2 + 1) := by
  intro n; have hn_ne : ((Fintype.card ι : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hT.card_pos.ne'
  have hcard : (Nat.card T : ℚ) / (2 : ℚ) ^ Fintype.card ι = (Fintype.card ι : ℚ)⁻¹ := by
    have hm := congrArg (Nat.cast : ℕ → ℚ) hT.card_mul_eq_two_pow; push_cast at hm
    rw [← hm, div_mul_eq_div_div, div_self (Nat.cast_ne_zero.mpr hT.natCard_pos.ne'), one_div]
  have hwt := weightPolynomial_eq_weightTransformPolynomial T
  rw [hcard, aeval_weightTransformPoly_np1cc hT, weightTransform_np1cc_half hT,
    weightTransform_np1cc_half_add_one hT, Algebra.smul_def, algebraMap_eq, mul_add, mul_add] at hwt
  change _ = _ at hwt ⊢; rw [hwt]; simp only [← mul_assoc, ← C_mul]
  congr 3 <;> [skip; congr 1] <;> [congr 1; skip]
  · dsimp [n]; field_simp [hn_ne]
  · field_simp [hn_ne]

/-- **Univariate weight enumerator of any NP1CC**. -/
theorem weightPolynomial_np1cc {T : Set (ι → ZMod 2)} (hT : IsNP1CC T) :
    let n := Fintype.card ι
    Polynomial.map (Int.castRingHom ℚ) T.weightPolynomial =
      Polynomial.C (n : ℚ)⁻¹ * (1 + Polynomial.X) ^ n +
        (Polynomial.C ((T.weightDistribution 0 : ℚ) - (n : ℚ)⁻¹) +
          Polynomial.C ((T.weightDistribution 0 : ℚ) + (T.weightDistribution 1 : ℚ) - 1 -
            (n : ℚ)⁻¹) * Polynomial.X) *
          (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) ^ (n / 2 - 1) := by
  intro n; have hn2 : 2 ≤ n := (hT.two_le_card); have hh_pos : 1 ≤ n / 2 := (by omega)
  have hp1 : (1 + X : Polynomial ℚ) ^ (n / 2) * (1 - X) ^ (n / 2) =
      (1 + X) * (1 - X) * (1 - X ^ 2) ^ (n / 2 - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh_pos, pow_succ', pow_succ']
    rw [mul_mul_mul_comm, one_add_X_mul_one_sub_X_pow]
  have hp2 : (1 + X : Polynomial ℚ) ^ (n / 2 - 1) * (1 - X) ^ (n / 2 + 1) =
      (1 - X) ^ 2 * (1 - X ^ 2) ^ (n / 2 - 1) := by
    rw [← one_add_X_mul_one_sub_X_pow (n / 2 - 1),
      show n / 2 + 1 = (n / 2 - 1) + 2 by omega, pow_add]; ring
  let c1 : ℚ := (1 - (T.weightDistribution 1 : ℚ)) / 2
  have hmid : C ((T.weightDistribution 0 : ℚ) - c1 - (n : ℚ)⁻¹) * (1 + X) + C c1 * (1 - X) =
      C ((T.weightDistribution 0 : ℚ) - (n : ℚ)⁻¹) +
        C ((T.weightDistribution 0 : ℚ) + (T.weightDistribution 1 : ℚ) - 1 - (n : ℚ)⁻¹) * X := by
    rw [show (T.weightDistribution 1 : ℚ) = 1 - 2 * c1 from by dsimp [c1]; ring]
    simp only [map_sub, map_add, map_mul, map_one, map_ofNat]; ring
  rw [weightPolynomial_np1cc_factored hT]; dsimp only [n] at hp1 hp2 hmid ⊢
  rw [mul_assoc (C _), hp1, mul_assoc (C _), hp2]
  linear_combination (1 - X) * (1 - X ^ 2) ^ (Fintype.card ι / 2 - 1) * hmid

/-- **Theorem `\label{thm:weightenumerator}`**: for a zeroed NP1CC `C` and any word `e`, the
weight enumerator of `T = translateCode e C` satisfies `\label{eq:weightenumerator}`. -/
theorem thm_weightenumerator {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C) (hC : IsNP1CC C)
    (e : ι → ZMod 2) :
    let T := translateCode e C; let n := Fintype.card ι
    (0 ∈ C ∧ (e ∈ C ↔ T.weightDistribution 0 = 1)) ∧
      Polynomial.map (Int.castRingHom ℚ) T.weightPolynomial =
        Polynomial.C (n : ℚ)⁻¹ * (1 + Polynomial.X) ^ n +
          (Polynomial.C ((T.weightDistribution 0 : ℚ) - (n : ℚ)⁻¹) +
            Polynomial.C ((T.weightDistribution 0 : ℚ) + (T.weightDistribution 1 : ℚ) - 1 -
              (n : ℚ)⁻¹) * Polynomial.X) *
            (1 - Polynomial.X) * (1 - Polynomial.X ^ 2) ^ (n / 2 - 1) := by
  classical
  refine ⟨⟨isZeroedCode_iff.mp h0, ?_⟩,
    weightPolynomial_np1cc ((isNP1CC_translateCode_iff e C).mpr hC)⟩
  have H := tableCases_A0_A1 hC e; rcases H.1 with h | h | h | h
  · exact ⟨fun _ ↦ (H.2.1 h).1, fun _ ↦ h.1⟩
  · exact ⟨fun _ ↦ (H.2.2.1 h).1, fun _ ↦ h.1⟩
  · exact ⟨fun heC ↦ absurd heC h.1, fun h1 ↦ by have := (H.2.2.2.1 h).1; omega⟩
  · exact ⟨fun heC ↦ absurd heC h.1, fun h1 ↦ by have := (H.2.2.2.2 h).1; omega⟩
end WeightEnumeratorTheorem

/-! ### 2. Explicit `Δ_i` formula and weight distribution entries -/

section DeltaCoeffAndWeightDistribution

/-- Coefficient `Δ_i = (-1)^⌈i/2⌉ * C(n/2 - 1, ⌊i/2⌋)` (zero for `i < 0`). -/
@[expose] def deltaCoeff (n : ℕ) (i : ℤ) : ℤ :=
  if i < 0 then 0 else (-1 : ℤ) ^ ((i.toNat + 1) / 2) * ((n / 2 - 1).choose (i.toNat / 2) : ℤ)

/-- Definitional expansion of `deltaCoeff`. -/
theorem deltaCoeff_def (n : ℕ) (i : ℤ) :
    deltaCoeff n i = if i < 0 then 0
      else (-1 : ℤ) ^ ((i.toNat + 1) / 2) * ((n / 2 - 1).choose (i.toNat / 2) : ℤ) := rfl

@[simp] theorem deltaCoeff_of_neg (n : ℕ) {i : ℤ} (hi : i < 0) : deltaCoeff n i = 0 := by
  rw [deltaCoeff_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h]

@[simp] theorem deltaCoeff_natCast (n i : ℕ) :
    deltaCoeff n (i : ℤ) = (-1 : ℤ) ^ ((i + 1) / 2) * ((n / 2 - 1).choose (i / 2) : ℤ) := by
  rw [deltaCoeff_def, ite_eq_right_iff.mpr (by omega), Int.toNat_natCast]

private lemma coeff_sum_C_mul_X_pow {n i : ℕ} (f : ℕ → ℚ) (hi : i ≤ n) :
    (∑ k ∈ Finset.range (n + 1), C (f k) * X ^ k).coeff i = f i := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun k _ hki ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hki)
    (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- Expansion of `(1 - X) * (1 - X ^ 2) ^ (n / 2 - 1)` via `deltaCoeff n i`. -/
theorem one_sub_X_mul_one_sub_X_sq_pow {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    (1 - (Polynomial.X : Polynomial ℚ)) * (1 - Polynomial.X ^ 2) ^ (n / 2 - 1) =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (deltaCoeff n i : ℚ) * Polynomial.X ^ i := by
  obtain ⟨m, rfl⟩ := heven; have hm : 1 ≤ m := (by omega); have h2m : (m + m) / 2 = m := by omega
  have hpow : (1 - (X : Polynomial ℚ) ^ 2) ^ (m - 1) = ∑ k ∈ Finset.range m,
      C ((-1 : ℚ) ^ k * ((m - 1).choose k : ℚ)) * X ^ (2 * k) := by
    rw [sub_eq_add_neg, add_comm 1 (-X ^ 2), add_pow, show m - 1 + 1 = m by omega]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 2 k, C_mul,
        C_pow, C_neg, map_one, C_eq_natCast]; ring
  have h2 : ∀ (f : ℕ → Polynomial ℚ) (k : ℕ),
      ∑ i ∈ Finset.range (2 * k), f i = ∑ j ∈ Finset.range k, (f (2 * j) + f (2 * j + 1)) := by
    intro f k; induction k with | zero => simp | succ k ih =>
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  rw [h2m, hpow, Finset.mul_sum, show m + m + 1 = 2 * m + 1 by omega, Finset.sum_range_succ,
    deltaCoeff_natCast, h2m, show (2 * m) / 2 = m by omega,
    Nat.choose_eq_zero_of_lt (by omega : m - 1 < m)]
  simp only [Nat.cast_zero, mul_zero, Int.cast_zero, map_zero, zero_mul, add_zero, h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [deltaCoeff_natCast, deltaCoeff_natCast, h2m, show (2 * k + 1) / 2 = k by omega,
    show (2 * k) / 2 = k by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  push_cast; simp only [pow_succ', C_neg, neg_mul, sub_mul, one_mul]; ring

/-- Explicit entry formula for `T.weightDistribution i` (`0 ≤ i ≤ n`) of any NP1CC `T`. -/
theorem weightDistribution_np1cc_eq {ι : Type*} [Fintype ι] {T : Set (ι → ZMod 2)}
    (hT : IsNP1CC T) {i : ℕ} (hi : i ≤ Fintype.card ι) :
    (T.weightDistribution i : ℚ) =
      (Fintype.card ι : ℚ)⁻¹ * ((Fintype.card ι).choose i : ℚ) +
        ((T.weightDistribution 0 : ℚ) - (Fintype.card ι : ℚ)⁻¹) *
          (deltaCoeff (Fintype.card ι) i : ℚ) +
        ((T.weightDistribution 0 : ℚ) + (T.weightDistribution 1 : ℚ) - 1 -
          (Fintype.card ι : ℚ)⁻¹) * (deltaCoeff (Fintype.card ι) ((i : ℤ) - 1) : ℚ) := by
  let n := Fintype.card ι
  have hpoly := congrArg (fun P : Polynomial ℚ ↦ P.coeff i) (weightPolynomial_np1cc hT)
  have hLHS : (Polynomial.map (Int.castRingHom ℚ) T.weightPolynomial).coeff i =
      (T.weightDistribution i : ℚ) := by rw [coeff_map, Set.coeff_weightPolynomial]; simp
  have hbin : ((C (n : ℚ)⁻¹ * (1 + X) ^ n).coeff i) = (n : ℚ)⁻¹ * (n.choose i : ℚ) := by
    rw [coeff_C_mul, add_comm 1 X, add_pow]
    simp only [one_pow, one_mul, ← C_eq_natCast, mul_comm (X ^ _)]
    exact congrArg ((n : ℚ)⁻¹ * ·) (coeff_sum_C_mul_X_pow (fun k ↦ (n.choose k : ℚ)) hi)
  have hΔ_X : (X * ∑ j ∈ Finset.range (n + 1), C (deltaCoeff n j : ℚ) * X ^ j).coeff i =
      (deltaCoeff n ((i : ℤ) - 1) : ℚ) := by
    rcases i with _ | i
    · simp
    · rw [coeff_X_mul, coeff_sum_C_mul_X_pow (fun j ↦ (deltaCoeff n j : ℚ)) (by omega),
        show ((i + 1 : ℕ) : ℤ) - 1 = i by omega]
  rw [hLHS, mul_assoc _ (1 - X), one_sub_X_mul_one_sub_X_sq_pow hT.two_le_card hT.even_card,
    coeff_add, hbin, add_mul, coeff_add, coeff_C_mul,
    coeff_sum_C_mul_X_pow (fun j ↦ (deltaCoeff n j : ℚ)) hi, mul_assoc (C _), coeff_C_mul,
    hΔ_X] at hpoly
  dsimp [n] at hpoly ⊢; linear_combination hpoly
end DeltaCoeffAndWeightDistribution

/-! ### 3. Table 1 specializations, Types A/B/C, distance invariance, and distance enumerator -/

section TypeSpecializationsAndDistEnum
variable {ι : Type*} [Fintype ι]

/-- Table 1, Row 1 (`(A_0, A_1) = (1, 1)`): weight polynomial equals `typeAWeightPoly n`. -/
theorem weightPolynomial_np1cc_of_one_one {T : Set (ι → ZMod 2)} (hT : IsNP1CC T)
    (h0 : T.weightDistribution 0 = 1) (h1 : T.weightDistribution 1 = 1) :
    Polynomial.map (Int.castRingHom ℚ) T.weightPolynomial = typeAWeightPoly (Fintype.card ι) := by
  rw [weightPolynomial_np1cc_factored hT, h0, h1, typeAWeightPoly_def]; push_cast
  rw [show (1 - (1 : ℚ)) / 2 = 0 by norm_num, sub_zero, map_zero, zero_mul, zero_mul, add_zero,
    mul_assoc (C _), one_add_X_mul_one_sub_X_pow]

/-- Table 1, Row 2 (`(A_0, A_1) = (1, 0)`): weight polynomial equals `typeBWeightPoly n`. -/
theorem weightPolynomial_np1cc_of_one_zero {T : Set (ι → ZMod 2)} (hT : IsNP1CC T)
    (h0 : T.weightDistribution 0 = 1) (h1 : T.weightDistribution 1 = 0) :
    Polynomial.map (Int.castRingHom ℚ) T.weightPolynomial = typeBWeightPoly (Fintype.card ι) := by
  rw [weightPolynomial_np1cc_factored hT, h0, h1, typeBWeightPoly_def]; push_cast; norm_num

/-- Table 1, Row 3 (`(A_0, A_1) = (0, 2)`): midword translate weight polynomial. -/
theorem weightPolynomial_np1cc_of_zero_two {T : Set (ι → ZMod 2)} (hT : IsNP1CC T)
    (h0 : T.weightDistribution 0 = 0) (h1 : T.weightDistribution 1 = 2) :
    let n := Fintype.card ι
    Polynomial.map (Int.castRingHom ℚ) T.weightPolynomial =
      Polynomial.C (n : ℚ)⁻¹ * (1 + Polynomial.X) ^ n +
        Polynomial.C (1 / 2 - (n : ℚ)⁻¹) * (1 - Polynomial.X ^ 2) ^ (n / 2) -
        Polynomial.C (1 / 2 : ℚ) * (1 + Polynomial.X) ^ (n / 2 - 1) *
          (1 - Polynomial.X) ^ (n / 2 + 1) := by
  intro n; rw [weightPolynomial_np1cc_factored hT, h0, h1]; push_cast
  rw [mul_assoc (C ((0 : ℚ) - (1 - 2) / 2 - (n : ℚ)⁻¹)), one_add_X_mul_one_sub_X_pow,
    show (0 : ℚ) - (1 - 2) / 2 - (n : ℚ)⁻¹ = 1 / 2 - (n : ℚ)⁻¹ by norm_num,
    show (1 - (2 : ℚ)) / 2 = -(1 / 2) by norm_num, C_neg, neg_mul]; ring

/-- Table 1, Row 4 (`(A_0, A_1) = (0, 1)`): non-codeword non-midword weight polynomial. -/
theorem weightPolynomial_np1cc_of_zero_one {T : Set (ι → ZMod 2)} (hT : IsNP1CC T)
    (h0 : T.weightDistribution 0 = 0) (h1 : T.weightDistribution 1 = 1) :
    let n := Fintype.card ι
    Polynomial.map (Int.castRingHom ℚ) T.weightPolynomial =
      Polynomial.C (n : ℚ)⁻¹ * ((1 + Polynomial.X) ^ n - (1 - Polynomial.X ^ 2) ^ (n / 2)) := by
  intro n; rw [weightPolynomial_np1cc_factored hT, h0, h1]; push_cast
  rw [show (1 - (1 : ℚ)) / 2 = 0 by norm_num, sub_zero, zero_sub, map_zero, zero_mul, zero_mul,
    add_zero, mul_assoc (C _), one_add_X_mul_one_sub_X_pow, C_neg, neg_mul, mul_sub]; ring

private lemma wd01_typeA {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C) (hA : IsTypeA C) :
    C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 1 := by
  have h0C : (0 : ι → ZMod 2) ∈ C := isZeroedCode_iff.mp h0
  have htab := (tableCases_A0_A1 hA.isNP1CC 0).2.1 ⟨h0C, (covered_twice_iff_isMidword_or_typeI
    hA.isNP1CC 0).mpr (Or.inr ⟨partner C 0, partner_mem hA.isNP1CC h0C,
    partner_spec hA.isNP1CC h0C, hA.hammingDist_eq_one (partner_spec hA.isNP1CC h0C)⟩)⟩
  rw [translateCode_zero] at htab; exact ⟨htab.1, htab.2.1⟩

private lemma wd01_typeB {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C) (hB : IsTypeB C) :
    C.weightDistribution 0 = 1 ∧ C.weightDistribution 1 = 0 := by
  have h0C : (0 : ι → ZMod 2) ∈ C := isZeroedCode_iff.mp h0
  rcases (tableCases_A0_A1 hB.isNP1CC 0).1 with ⟨_, hb2⟩ | ⟨_, hb1⟩ | ⟨hnot, _⟩ | ⟨hnot, _⟩
  · exfalso; rcases (covered_twice_iff_isMidword_or_typeI hB.isNP1CC 0).mp hb2 with hm | ⟨_, _, hI⟩
    · exact hm.notMem h0C
    · have := hB.hammingDist_eq_two hI.isPartner; have := hI.2; omega
  · have htab := (tableCases_A0_A1 hB.isNP1CC 0).2.2.1 ⟨h0C, hb1⟩
    rw [translateCode_zero] at htab; exact ⟨htab.1, htab.2.1⟩
  all_goals exact absurd h0C hnot

private lemma isDistanceInvariant_of_wp {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C)
    (P : Polynomial ℚ)
    (hP : ∀ e ∈ C, Polynomial.map (Int.castRingHom ℚ) (translateCode e C).weightPolynomial = P) :
    IsDistanceInvariant C := by
  rw [isDistanceInvariant_translateCode_iff]; intro e he i
  have hC0 := hP 0 (isZeroedCode_iff.mp h0); rw [translateCode_zero] at hC0
  have hci := congrArg (fun Q : Polynomial ℚ ↦ Q.coeff i) ((hP e he).trans hC0.symm)
  simp only [coeff_map, Set.coeff_weightPolynomial, eq_intCast, Int.cast_natCast] at hci
  exact Nat.cast_injective hci

private lemma extDist_np1cc_val {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) (c : ι → ZMod 2)
    (hinv : IsDistanceInvariant (translateCode c C)) :
    externalDist C =
      (if weightTransform (translateCode c C) (Fintype.card ι / 2) ≠ 0 then 1 else 0) +
      if weightTransform (translateCode c C) (Fintype.card ι / 2 + 1) ≠ 0 then 1 else 0 := by
  have hT := (isNP1CC_translateCode_iff c C).mpr hC; have hn2 := hT.two_le_card
  have hdt := distTransform_eq_weightTransform_of_isDistanceInvariant hinv
  rw [show externalDist C = externalDist (translateCode c C) from by
      rw [translateCode_def, externalDist_translate], externalDist_def,
    show ((Finset.range (Fintype.card ι + 1)).filter fun i ↦ i ≠ 0 ∧ distTransform
      (translateCode c C) i ≠ 0) = ({Fintype.card ι / 2, Fintype.card ι / 2 + 1} :
      Finset ℕ).filter fun i ↦ weightTransform (translateCode c C) i ≠ 0 from Finset.ext fun i ↦ by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨_, hi0, hnz⟩ ↦ by
        rcases (thm_externaldistance hT).1 i hnz with rfl | h1 | h2
        · exact absurd rfl hi0
        · exact ⟨Or.inl h1, hdt i ▸ hnz⟩
        · exact ⟨Or.inr h2, hdt i ▸ hnz⟩,
        fun ⟨hi, hnz⟩ ↦ by
          rcases hi with rfl | rfl <;> exact ⟨by omega, by omega, (hdt _).symm ▸ hnz⟩⟩,
    Finset.card_filter, Finset.sum_pair (by omega)]

/-- Any zeroed Type A NP1CC has weight polynomial `typeAWeightPoly (Fintype.card ι)`. -/
theorem weightPolynomial_of_isZeroed_isTypeA {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C)
    (hA : IsTypeA C) :
    Polynomial.map (Int.castRingHom ℚ) C.weightPolynomial = typeAWeightPoly (Fintype.card ι) :=
  let ⟨ha0, ha1⟩ := wd01_typeA h0 hA; weightPolynomial_np1cc_of_one_one hA.isNP1CC ha0 ha1

/-- Every zeroed Type A NP1CC is distance invariant. -/
theorem isDistanceInvariant_of_isTypeA {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C)
    (hA : IsTypeA C) : IsDistanceInvariant C :=
  isDistanceInvariant_of_wp h0 (typeAWeightPoly (Fintype.card ι)) fun e he ↦
    weightPolynomial_of_isZeroed_isTypeA (isZeroedCode_translateCode_iff.mpr he)
      ((isTypeA_translateCode_iff e C).mpr hA)

/-- Every Type A NP1CC has minimum Hamming distance `1` and external distance `1`. -/
theorem hammingMinDist_and_externalDist_of_isTypeA {C : Set (ι → ZMod 2)} (hA : IsTypeA C) :
    C.hammingMinDist = 1 ∧ externalDist C = 1 := by
  classical
  obtain ⟨c, _, hp⟩ := hA.isNP1CC.exists_isPartner; let C₀ := translateCode c C
  have h0C₀ : IsZeroedCode C₀ := isZeroedCode_translateCode_iff.mpr hp.1
  have hAC₀ : IsTypeA C₀ := (isTypeA_translateCode_iff c C).mpr hA
  have hwd := wd01_typeA h0C₀ hAC₀
  have hwt0 : weightTransform C₀ (Fintype.card ι / 2) ≠ 0 := by
    have : (2 : ℚ) ≤ (Fintype.card ι : ℚ) := by exact_mod_cast hA.isNP1CC.two_le_card
    rw [weightTransform_np1cc_half hAC₀.isNP1CC, hwd.1, hwd.2]; push_cast; linarith
  have hwt1 : weightTransform C₀ (Fintype.card ι / 2 + 1) = 0 := by
    rw [weightTransform_np1cc_half_add_one hAC₀.isNP1CC, hwd.2]; push_cast; ring
  refine ⟨by
    have := (Set.hammingMinDist_le hp.1 hp.2.1 hp.2.2.1).trans_eq (hA.hammingDist_eq_one hp)
    have := Set.hammingMinDist_pos_iff.mpr ⟨c, hp.1, _, hp.2.1, hp.2.2.1⟩; omega, ?_⟩
  rw [extDist_np1cc_val hA.isNP1CC c (isDistanceInvariant_of_isTypeA h0C₀ hAC₀),
    ite_eq_left_iff.mpr fun h ↦ absurd hwt0 h, ite_eq_right_iff.mpr fun h ↦ absurd hwt1 h]

/-- Every Type A NP1CC has minimum Hamming distance `1`. -/
theorem hammingMinDist_of_isTypeA {C : Set (ι → ZMod 2)} (hA : IsTypeA C) :
    C.hammingMinDist = 1 := (hammingMinDist_and_externalDist_of_isTypeA hA).1

/-- Every Type A NP1CC has external distance `1`. -/
theorem externalDist_of_isTypeA {C : Set (ι → ZMod 2)} (hA : IsTypeA C) :
    externalDist C = 1 := (hammingMinDist_and_externalDist_of_isTypeA hA).2

/-- For any zeroed Type A NP1CC `C`, `distTransform C i = weightTransform C i`. -/
theorem distTransform_eq_weightTransform_of_isTypeA {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C)
    (hA : IsTypeA C) (i : ℕ) : distTransform C i = weightTransform C i :=
  distTransform_eq_weightTransform_of_isDistanceInvariant (isDistanceInvariant_of_isTypeA h0 hA) i

/-- Any zeroed Type B NP1CC has weight polynomial `typeBWeightPoly (Fintype.card ι)`. -/
theorem weightPolynomial_of_isZeroed_isTypeB {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C)
    (hB : IsTypeB C) :
    Polynomial.map (Int.castRingHom ℚ) C.weightPolynomial = typeBWeightPoly (Fintype.card ι) :=
  let ⟨hb0, hb1⟩ := wd01_typeB h0 hB; weightPolynomial_np1cc_of_one_zero hB.isNP1CC hb0 hb1

/-- Every zeroed Type B NP1CC is distance invariant. -/
theorem isDistanceInvariant_of_isTypeB {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C)
    (hB : IsTypeB C) : IsDistanceInvariant C :=
  isDistanceInvariant_of_wp h0 (typeBWeightPoly (Fintype.card ι)) fun e he ↦
    weightPolynomial_of_isZeroed_isTypeB (isZeroedCode_translateCode_iff.mpr he)
      ((isTypeB_translateCode_iff e C).mpr hB)

/-- Every Type B NP1CC has minimum Hamming distance `2`, and external distance `2` if
`2 < Fintype.card ι` (and `1` if `Fintype.card ι = 2`). -/
theorem hammingMinDist_and_externalDist_of_isTypeB {C : Set (ι → ZMod 2)} (hB : IsTypeB C) :
    C.hammingMinDist = 2 ∧ externalDist C = if 2 < Fintype.card ι then 2 else 1 := by
  classical
  obtain ⟨c, _, hp⟩ := hB.isNP1CC.exists_isPartner; let C₀ := translateCode c C
  have h0C₀ : IsZeroedCode C₀ := isZeroedCode_translateCode_iff.mpr hp.1
  have hBC₀ : IsTypeB C₀ := (isTypeB_translateCode_iff c C).mpr hB
  have hwd := wd01_typeB h0C₀ hBC₀
  have hwt0 : weightTransform C₀ (Fintype.card ι / 2) = (Fintype.card ι : ℚ) / 2 - 1 := by
    rw [weightTransform_np1cc_half hBC₀.isNP1CC, hwd.1, hwd.2]; push_cast; ring
  have hwt1_ne : weightTransform C₀ (Fintype.card ι / 2 + 1) ≠ 0 := by
    have : (0 : ℚ) < (Fintype.card ι : ℚ) := by exact_mod_cast hB.isNP1CC.card_pos
    rw [weightTransform_np1cc_half_add_one hBC₀.isNP1CC, hwd.2]; push_cast; linarith
  refine ⟨by
    have := (Set.hammingMinDist_le hp.1 hp.2.1 hp.2.2.1).trans_eq (hB.hammingDist_eq_two hp)
    have : 2 ≤ C.hammingMinDist := (Set.le_hammingMinDist_iff
      ⟨c, hp.1, _, hp.2.1, hp.2.2.1⟩).mpr fun x hx y hy hne ↦ by
      by_contra hlt1; have := hammingDist_pos.mpr hne
      have := hB.hammingDist_eq_two ⟨hx, hy, hne, by omega⟩; omega
    omega, ?_⟩
  have hn2 := hB.isNP1CC.two_le_card; obtain ⟨k, hk⟩ := hB.isNP1CC.even_card
  rw [extDist_np1cc_val hB.isNP1CC c (isDistanceInvariant_of_isTypeB h0C₀ hBC₀),
    ite_eq_left_iff.mpr fun h ↦ absurd hwt1_ne h]
  by_cases hgt : 2 < Fintype.card ι
  · have hne : weightTransform C₀ (Fintype.card ι / 2) ≠ 0 := by
      have : (4 : ℚ) ≤ (Fintype.card ι : ℚ) := by exact_mod_cast (by omega : 4 ≤ Fintype.card ι)
      rw [hwt0]; linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, ite_eq_left_iff.mpr fun h ↦ absurd hne h]
  · have hz : weightTransform C₀ (Fintype.card ι / 2) = 0 := by
      rw [hwt0, show Fintype.card ι = 2 by omega]; norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, ite_eq_right_iff.mpr fun h ↦ absurd hz h]

/-- Every Type B NP1CC has minimum Hamming distance `2`. -/
theorem hammingMinDist_of_isTypeB {C : Set (ι → ZMod 2)} (hB : IsTypeB C) :
    C.hammingMinDist = 2 := (hammingMinDist_and_externalDist_of_isTypeB hB).1

/-- Every Type B NP1CC has external distance `2` if `2 < Fintype.card ι` (and `1` if `= 2`). -/
theorem externalDist_of_isTypeB {C : Set (ι → ZMod 2)} (hB : IsTypeB C) :
    externalDist C = if 2 < Fintype.card ι then 2 else 1 :=
  (hammingMinDist_and_externalDist_of_isTypeB hB).2

/-- For any zeroed Type B NP1CC `C`, `distTransform C i = weightTransform C i`. -/
theorem distTransform_eq_weightTransform_of_isTypeB {C : Set (ι → ZMod 2)} (h0 : IsZeroedCode C)
    (hB : IsTypeB C) (i : ℕ) : distTransform C i = weightTransform C i :=
  distTransform_eq_weightTransform_of_isDistanceInvariant (isDistanceInvariant_of_isTypeB h0 hB) i

private lemma tr_one_typeI {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) {c c' : ι → ZMod 2}
    (hI : IsTypeIPair C c c') : (translateCode c C).weightDistribution 1 = 1 :=
  ((tableCases_A0_A1 hC c).2.1 ⟨hI.1.1,
    (covered_twice_iff_isMidword_or_typeI hC c).mpr (Or.inr ⟨c', hI.1.2.1, hI⟩)⟩).2.1

private lemma tr_one_typeII {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) {c c' : ι → ZMod 2}
    (hII : IsTypeIIPair C c c') : (translateCode c C).weightDistribution 1 = 0 := by
  rcases (tableCases_A0_A1 hC c).1 with ⟨_, hb2⟩ | ⟨_, hb1⟩ | ⟨hnot, _⟩ | ⟨hnot, _⟩
  · exfalso; rcases (covered_twice_iff_isMidword_or_typeI hC c).mp hb2 with hm | ⟨d, _, hdI⟩
    · exact hm.notMem hII.1.1
    · have hdc : d = c' := ((isPartner_iff_eq_partner hC hII.1.1).mp hdI.isPartner).trans
        ((isPartner_iff_eq_partner hC hII.1.1).mp hII.isPartner).symm
      rw [hdc] at hdI; have := hdI.2; have := hII.2; omega
  · exact ((tableCases_A0_A1 hC c).2.2.1 ⟨hII.1.1, hb1⟩).2.1
  all_goals exact absurd hII.1.1 hnot

/-- No Type C NP1CC is distance invariant. -/
theorem not_isDistanceInvariant_of_isTypeC {C : Set (ι → ZMod 2)} (hC : IsTypeC C) :
    ¬ IsDistanceInvariant C := fun hinv ↦ by
  obtain ⟨c₁, _, hI⟩ := (isTypeC_iff_exists_typeI_and_typeII.mp hC).2.1
  obtain ⟨c₂, _, hII⟩ := (isTypeC_iff_exists_typeI_and_typeII.mp hC).2.2
  have := tr_one_typeI hC.isNP1CC hI; have := tr_one_typeII hC.isNP1CC hII
  have := (isDistanceInvariant_translateCode_iff.mp hinv c₁ hI.1.1 1).trans
    (isDistanceInvariant_translateCode_iff.mp hinv c₂ hII.1.1 1).symm; omega

/-- Fraction `B_1(C)` of codewords belonging to Type I pairs (equivalently `distDistrib C 1`). -/
noncomputable def typeIFraction (C : Set (ι → ZMod 2)) : ℚ :=
  ((Set.toFinite C).toFinset.filter fun c ↦
    (translateCode c C).weightDistribution 1 = 1).card / (Nat.card C : ℚ)

/-- Definitional expansion of `typeIFraction`. -/
theorem typeIFraction_def (C : Set (ι → ZMod 2)) :
    typeIFraction C = ((Set.toFinite C).toFinset.filter fun c ↦
      (translateCode c C).weightDistribution 1 = 1).card / (Nat.card C : ℚ) := by
  unfold typeIFraction; rfl

/-- `typeIFraction C` equals `distDistrib C 1` for every NP1CC `C`. -/
theorem typeIFraction_eq_distDistrib_one {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    typeIFraction C = distDistrib C 1 := by
  classical
  rw [typeIFraction_def, distDistrib_eq_avg_translateCode, Finset.card_filter, Nat.cast_sum]
  refine congrArg (· / (Nat.card C : ℚ)) (Finset.sum_congr rfl fun c hc ↦ ?_)
  have hcC : c ∈ C := (Set.toFinite C).mem_toFinset.mp hc
  rcases (tableCases_A0_A1 hC c).1 with ⟨_, hb2⟩ | ⟨_, hb1⟩ | ⟨hnot, _⟩ | ⟨hnot, _⟩
  · simp [((tableCases_A0_A1 hC c).2.1 ⟨hcC, hb2⟩).2.1]
  · simp [((tableCases_A0_A1 hC c).2.2.1 ⟨hcC, hb1⟩).2.1]
  all_goals exact absurd hcC hnot

/-- For any Type C NP1CC `C`, `0 < typeIFraction C` and `typeIFraction C < 1`. -/
theorem typeIFraction_mem_Ioo_of_isTypeC {C : Set (ι → ZMod 2)} (hC : IsTypeC C) :
    0 < typeIFraction C ∧ typeIFraction C < 1 := by
  classical
  obtain ⟨c₁, _, hI⟩ := (isTypeC_iff_exists_typeI_and_typeII.mp hC).2.1
  obtain ⟨c₂, _, hII⟩ := (isTypeC_iff_exists_typeI_and_typeII.mp hC).2.2
  let S := (Set.toFinite C).toFinset.filter fun c ↦ (translateCode c C).weightDistribution 1 = 1
  have hc₁ : c₁ ∈ S := Finset.mem_filter.mpr ⟨(Set.toFinite C).mem_toFinset.mpr hI.1.1,
    tr_one_typeI hC.isNP1CC hI⟩
  have hc₂ : c₂ ∉ S := fun h ↦ by
    have := (Finset.mem_filter.mp h).2; have := tr_one_typeII hC.isNP1CC hII; omega
  have hS_lt : S.card < Nat.card C := by
    rw [Nat.card_eq_card_finite_toFinset (Set.toFinite C)]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun h ↦ hc₂ (h ▸ (Set.toFinite C).mem_toFinset.mpr hII.1.1)⟩)
  have hM : (0 : ℚ) < (Nat.card C : ℚ) := by exact_mod_cast hC.isNP1CC.natCard_pos
  rw [typeIFraction_def]
  exact ⟨div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨c₁, hc₁⟩) hM,
    (div_lt_one hM).mpr (by exact_mod_cast hS_lt)⟩

/-- **Distance enumerator formula for any NP1CC `C`**:
`B(y) = B_1 * A_1(y) + (1 - B_1) * A_2(y)`. -/
theorem distEnumerator_of_np1cc {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) :
    MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℚ)] (distEnumerator C) =
      Polynomial.C (typeIFraction C) * typeAWeightPoly (Fintype.card ι) +
        Polynomial.C (1 - typeIFraction C) * typeBWeightPoly (Fintype.card ι) := by
  classical
  let n := Fintype.card ι
  have hM_ne : (Nat.card C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC.natCard_pos.ne'
  let p : (ι → ZMod 2) → Prop := fun c ↦ (translateCode c C).weightDistribution 1 = 1
  let CF := (Set.toFinite C).toFinset
  let S₁ := CF.filter p; let S₂ := CF.filter fun c ↦ ¬ p c
  have hsum_card : (S₁.card : ℚ) + (S₂.card : ℚ) = (Nat.card C : ℚ) := by
    have h := Finset.card_filter_add_card_filter_not (s := CF) (p := p)
    rw [← Nat.card_eq_card_finite_toFinset (Set.toFinite C)] at h; exact_mod_cast h
  have hLHS : MvPolynomial.aeval ![1, (X : Polynomial ℚ)] (distEnumerator C) =
      Polynomial.C (Nat.card C : ℚ)⁻¹ * ∑ c ∈ CF,
        Polynomial.map (Int.castRingHom ℚ) (translateCode c C).weightPolynomial := by
    rw [distEnumerator_def, map_sum, show (∑ c ∈ CF, Polynomial.map (Int.castRingHom ℚ)
        (translateCode c C).weightPolynomial) = ∑ d ∈ Finset.range (n + 1), Polynomial.C (∑ c ∈
        CF, ((translateCode c C).weightDistribution d : ℚ)) * X ^ d from by
      simp_rw [Set.weightPolynomial_def, Polynomial.map_sum, map_monomial, eq_intCast,
        ← C_mul_X_pow_eq_monomial]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [← Finset.sum_mul, map_sum]; rfl,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by
      simp only [map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
        Matrix.cons_val_zero, Matrix.cons_val_one, algebraMap_eq, one_pow, mul_one,
        distDistrib_eq_avg_translateCode, div_eq_inv_mul, ← mul_assoc]; rfl
  have hsum_split : (∑ c ∈ CF, Polynomial.map (Int.castRingHom ℚ)
      (translateCode c C).weightPolynomial) = Polynomial.C (S₁.card : ℚ) * typeAWeightPoly n +
        Polynomial.C (S₂.card : ℚ) * typeBWeightPoly n := by
    rw [← Finset.sum_filter_add_sum_filter_not CF p]; refine congrArg₂ (· + ·) ?_ ?_
    · rw [C_eq_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcC : c ∈ C := (Set.toFinite C).mem_toFinset.mp (Finset.mem_filter.mp hc).1
      exact weightPolynomial_np1cc_of_one_one ((isNP1CC_translateCode_iff c C).mpr hC)
        (Set.weightDistribution_zero (mem_translateCode.mpr (by simpa [zmod2_pi_add_self] using
          hcC))) (Finset.mem_filter.mp hc).2
    · rw [C_eq_natCast, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hcC : c ∈ C := (Set.toFinite C).mem_toFinset.mp (Finset.mem_filter.mp hc).1
      have hne1 : (translateCode c C).weightDistribution 1 ≠ 1 := (Finset.mem_filter.mp hc).2
      rcases (tableCases_A0_A1 hC c).1 with ⟨_, hb2⟩ | ⟨_, hb1⟩ | ⟨hnot, _⟩ | ⟨hnot, _⟩
      · exact absurd ((tableCases_A0_A1 hC c).2.1 ⟨hcC, hb2⟩).2.1 hne1
      · have htab := (tableCases_A0_A1 hC c).2.2.1 ⟨hcC, hb1⟩
        exact weightPolynomial_np1cc_of_one_zero ((isNP1CC_translateCode_iff c C).mpr hC)
          htab.1 htab.2.1
      all_goals exact absurd hcC hnot
  have hS1 : typeIFraction C = (S₁.card : ℚ) / (Nat.card C : ℚ) := typeIFraction_def C
  rw [hLHS, hsum_split, mul_add, ← mul_assoc, ← C_mul, show (Nat.card C : ℚ)⁻¹ * (S₁.card : ℚ) =
      typeIFraction C from by rw [hS1, div_eq_inv_mul], ← mul_assoc, ← C_mul,
    show (Nat.card C : ℚ)⁻¹ * (S₂.card : ℚ) = 1 - typeIFraction C from by
      rw [hS1]; field_simp [hM_ne]; linarith]
end TypeSpecializationsAndDistEnum

/-! ### 4. Even-weight & even-pairs -/

section EvenWeightAndEvenPairs
variable {ι : Type*} [Fintype ι]

private lemma eval_neg_one_wp (S : Set (ι → ZMod 2)) :
    S.weightPolynomial.eval (-1) = ∑ c ∈ (Set.toFinite S).toFinset, (-1 : ℤ) ^ hammingNorm c := by
  classical
  rw [Set.weightPolynomial_def, eval_finsetSum]; simp_rw [eval_monomial]
  rw [← Finset.sum_fiberwise_of_maps_to (g := hammingNorm) (t := Finset.range (Fintype.card ι + 1))
    (fun _ _ ↦ Finset.mem_range_succ_iff.mpr hammingNorm_le_card_fintype)]
  exact Finset.sum_congr rfl fun w _ ↦ by
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2], Finset.sum_const,
      nsmul_eq_mul, Set.weightDistribution_eq_card_filter (Set.toFinite S),
      Finset.filter_congr_decidable]

/-- **Corollary `\label{cor:evenweight}`**: in any NP1CC of length `n > 2`, exactly half of
the codewords have even weight and half have odd weight. -/
theorem cor_evenweight {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) (hn : 2 < Fintype.card ι) :
    Nat.card ↥{c ∈ C | Even (hammingNorm c)} = Nat.card C / 2 ∧
      Nat.card ↥{c ∈ C | Odd (hammingNorm c)} = Nat.card C / 2 := by
  classical
  obtain ⟨c₀, _⟩ := hC.nonempty; obtain ⟨k, hk⟩ := hC.even_card
  have hpoly := congrArg (Polynomial.eval (-1 : ℚ))
    (weightPolynomial_np1cc ((isNP1CC_translateCode_iff c₀ C).mpr hC))
  have hL : (Polynomial.map (Int.castRingHom ℚ) (translateCode c₀ C).weightPolynomial).eval (-1) =
      (((translateCode c₀ C).weightPolynomial.eval (-1) : ℤ) : ℚ) := by
    rw [Set.weightPolynomial_def, Polynomial.map_sum, eval_finsetSum, eval_finsetSum, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [map_monomial, eval_monomial]
  have h1 : ((1 + (X : Polynomial ℚ)) ^ Fintype.card ι).eval (-1) = 0 := by
    simp [zero_pow (by omega : Fintype.card ι ≠ 0)]
  have h2 : ((1 - (X : Polynomial ℚ) ^ 2) ^ (Fintype.card ι / 2 - 1)).eval (-1) = 0 := by
    simp [zero_pow (by omega : Fintype.card ι / 2 - 1 ≠ 0)]
  rw [hL, eval_add, eval_mul, eval_mul, eval_mul, h1, h2, mul_zero, mul_zero, add_zero] at hpoly
  have heval0 : ∑ c ∈ (Set.toFinite C).toFinset, (-1 : ℤ) ^ hammingNorm c = 0 := by
    have htr : (translateCode c₀ C).weightPolynomial.eval (-1) =
        (-1 : ℤ) ^ hammingNorm c₀ * C.weightPolynomial.eval (-1) := by
      rw [eval_neg_one_wp, eval_neg_one_wp, show (Set.toFinite (translateCode c₀ C)).toFinset =
          (Set.toFinite C).toFinset.image (c₀ + ·) from by
          ext x; simp only [Set.Finite.mem_toFinset, Finset.mem_image, mem_translateCode]
          exact ⟨fun h ↦ ⟨c₀ + x, h, zmod2_pi_add_cancel_left c₀ x⟩,
            fun ⟨y, hy, hyx⟩ ↦ hyx ▸ by simpa [zmod2_pi_add_cancel_left] using hy⟩,
        Finset.sum_image (fun _ _ _ _ h ↦ add_left_cancel h), Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ neg_one_pow_hammingNorm_add c₀ c
    rw [← eval_neg_one_wp]
    exact (mul_eq_zero.mp (htr.symm.trans (Int.cast_injective hpoly))).resolve_left
      (pow_ne_zero _ (by decide))
  let S := (Set.toFinite C).toFinset; let Se := S.filter fun c ↦ Even (hammingNorm c)
  let So := S.filter fun c ↦ ¬ Even (hammingNorm c)
  have hpart := Finset.sum_filter_add_sum_filter_not S (fun c ↦ Even (hammingNorm c))
    (fun c ↦ (-1 : ℤ) ^ hammingNorm c)
  rw [Finset.sum_congr (s₁ := Se) rfl (fun c hc ↦ Even.neg_one_pow (Finset.mem_filter.mp hc).2),
    Finset.sum_congr (s₁ := So) rfl (fun c hc ↦ Odd.neg_one_pow (Nat.not_even_iff_odd.mp
      (Finset.mem_filter.mp hc).2)), Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.sum_const, nsmul_eq_mul, mul_neg_one, heval0] at hpart
  have hcard_eq : Se.card = So.card := by exact_mod_cast (by linarith : (Se.card : ℤ) = So.card)
  have hsum : Se.card + So.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (p := fun c ↦ Even (hammingNorm c))
  have hS : S.card = Nat.card C := (Nat.card_eq_card_finite_toFinset (Set.toFinite C)).symm
  rw [natCard_sep_eq_card_filter C (Set.toFinite C), natCard_sep_eq_card_filter C (Set.toFinite C),
    show (S.filter fun c ↦ Odd (hammingNorm c)) = So from by ext c; simp [So, Nat.not_even_iff_odd],
    show (S.filter fun c ↦ Even (hammingNorm c)) = Se from by ext c; simp [Se]]; omega

private lemma eq_pair_hd {α : Type*} [DecidableEq α] {f : α → α → ℕ} (hf : ∀ u v, f u v = f v u)
    {c c' a b : α} (hcc' : c ≠ c') (heq : ({c, c'} : Finset α) = {a, b}) : f c c' = f a b := by
  have hc : c ∈ ({a, b} : Finset α) := heq ▸ by simp
  have hc' : c' ∈ ({a, b} : Finset α) := heq ▸ by simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc hc'
  rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
    first | exact absurd rfl hcc' | rfl | exact hf _ _

private lemma card_pair_filter_one {α : Type*} [DecidableEq α] (q : α → Prop) [DecidablePred q]
    {u v : α} (hu : q u) (hv : ¬ q v) : (({u, v} : Finset α).filter q).card = 1 := by
  rw [show ({u, v} : Finset α).filter q = {u} from by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h, hq⟩ ↦ h.elim id fun h' ↦ absurd (h' ▸ hq) hv, fun h ↦ ⟨Or.inl h, h ▸ hu⟩⟩,
    Finset.card_singleton]

/-- **Corollary `\label{cor:evenpairs}`**: in any NP1CC of length `n > 2`, the number of Type I
pairs is even, the number of Type II pairs is even, and half the Type II pairs have even-weight
codewords while half have odd-weight codewords. -/
theorem cor_evenpairs {C : Set (ι → ZMod 2)} (hC : IsNP1CC C) (hn : 2 < Fintype.card ι) :
    ∀ P : Finset (Finset (ι → ZMod 2)),
      (∀ p ∈ P, p.card = 2 ∧ ∃ c c', IsPartner C c c' ∧ p = {c, c'}) →
      (P : Set (Finset (ι → ZMod 2))).PairwiseDisjoint id →
      (P.biUnion id : Set (ι → ZMod 2)) = C →
      let P₁ : Set (Finset (ι → ZMod 2)) :=
        {p | p ∈ P ∧ ∃ c c', p = {c, c'} ∧ IsTypeIPair C c c'}
      let P₂ : Set (Finset (ι → ZMod 2)) :=
        {p | p ∈ P ∧ ∃ c c', p = {c, c'} ∧ IsTypeIIPair C c c'}
      Even (Nat.card P₁) ∧ Even (Nat.card P₂) ∧
        Nat.card ↥{p ∈ P₂ | ∀ c ∈ p, Even (hammingNorm c)} = Nat.card P₂ / 2 ∧
        Nat.card ↥{p ∈ P₂ | ∀ c ∈ p, Odd (hammingNorm c)} = Nat.card P₂ / 2 := by
  classical
  intro P hP_pairs hP_disj hP_union P₁ P₂
  let PF₁ := P.filter fun p ↦ ∃ c c', p = {c, c'} ∧ IsTypeIPair C c c'
  let PF₂ := P.filter fun p ↦ ∃ c c', p = {c, c'} ∧ IsTypeIIPair C c c'
  have hPF₂_eq : PF₂ = P.filter fun p ↦ ¬ (∃ c c', p = {c, c'} ∧ IsTypeIPair C c c') := by
    refine Finset.filter_congr fun p hp ↦ ?_; obtain ⟨_, c, c', hcc', rfl⟩ := hP_pairs p hp
    refine ⟨fun ⟨x, y, hxy, hII⟩ ⟨a, b, hab, hI⟩ ↦ ?_, fun hnot ↦ ?_⟩
    · have := (eq_pair_hd hammingDist_comm hcc'.2.2.1 hab).trans hI.2
      have := (eq_pair_hd hammingDist_comm hcc'.2.2.1 hxy).trans hII.2; omega
    · exact hcc'.isTypeIPair_or_isTypeIIPair.elim (fun hI ↦ absurd ⟨c, c', rfl, hI⟩ hnot)
        fun hII ↦ ⟨c, c', rfl, hII⟩
  have hP12_disj : Disjoint PF₁ PF₂ := hPF₂_eq ▸ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hP12_union : PF₁ ∪ PF₂ = P := hPF₂_eq ▸ Finset.filter_union_filter_not_eq _ P
  let PF₂e := PF₂.filter fun p ↦ ∀ c ∈ p, Even (hammingNorm c)
  let PF₂o := PF₂.filter fun p ↦ ∀ c ∈ p, Odd (hammingNorm c)
  have hPF₂o_eq : PF₂o = PF₂.filter fun p ↦ ¬ (∀ c ∈ p, Even (hammingNorm c)) := by
    refine Finset.filter_congr fun p hp2 ↦ ?_
    obtain ⟨_, a, b, rfl, hII⟩ := Finset.mem_filter.mp hp2
    have hpar := (even_hammingDist_iff_even_hammingNorm a b).mp (by rw [hII.2]; exact even_two)
    refine ⟨fun ho he ↦ Nat.not_even_iff_odd.mpr (ho a (by simp)) (he a (by simp)), fun hnot ↦ ?_⟩
    have ha : Odd (hammingNorm a) := Nat.not_even_iff_odd.mp fun hae ↦ hnot fun c hc ↦
      (Finset.mem_insert.mp hc).elim (· ▸ hae) fun h ↦ (Finset.mem_singleton.mp h) ▸ hpar.mp hae
    exact fun c hc ↦ (Finset.mem_insert.mp hc).elim (· ▸ ha) fun h ↦
      (Finset.mem_singleton.mp h) ▸ Nat.not_even_iff_odd.mp fun hb ↦
        (Nat.not_even_iff_odd.mpr ha) (hpar.mpr hb)
  have hP₂eo_disj : Disjoint PF₂e PF₂o :=
    hPF₂o_eq ▸ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
  have hP₂eo_union : PF₂e ∪ PF₂o = PF₂ := hPF₂o_eq ▸ Finset.filter_union_filter_not_eq _ PF₂
  have hC_eq : C.toFinset = P.biUnion id := by ext c; simp [← hP_union]
  have hcount : ∀ (q : (ι → ZMod 2) → Prop) [DecidablePred q]
      (T₂ : Finset (Finset (ι → ZMod 2))), T₂ ⊆ PF₂ → (∀ p ∈ PF₁, (p.filter q).card = 1) →
      (∀ p ∈ T₂, ∀ c ∈ p, q c) → (∀ p ∈ PF₂ \ T₂, ∀ c ∈ p, ¬ q c) →
      Nat.card ↥{c ∈ C | q c} = PF₁.card + 2 * T₂.card := by
    intro q _ T₂ hsub h1 h2t h2f
    have hbi := Finset.card_biUnion (s := P) (t := fun p ↦ p.filter q) fun p₁ hp₁ p₂ hp₂ hne ↦
      (hP_disj hp₁ hp₂ hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [natCard_sep_eq_card_filter C (Set.toFinite C),
      show (Set.toFinite C).toFinset = C.toFinset from by ext; simp, hC_eq,
      Finset.filter_biUnion]; dsimp only [id_eq]
    rw [hbi, ← hP12_union, Finset.sum_union hP12_disj, ← Finset.union_sdiff_of_subset hsub,
      Finset.sum_union disjoint_sdiff_self_right, Finset.sum_congr (s₁ := PF₁) rfl h1,
      Finset.sum_congr (s₁ := T₂) rfl fun p hp ↦ by
        rw [Finset.filter_true_of_mem (h2t p hp),
          (hP_pairs p (Finset.mem_filter.mp (hsub hp)).1).1],
      Finset.sum_eq_zero (s := PF₂ \ T₂) fun p hp ↦
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (h2f p hp)),
      Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_const, smul_eq_mul, mul_comm, add_zero]
  have hPF₁_ev : ∀ p ∈ PF₁, (p.filter fun c ↦ Even (hammingNorm c)).card = 1 ∧
      (p.filter fun c ↦ Odd (hammingNorm c)).card = 1 := fun p hp1 ↦ by
    obtain ⟨_, c, c', hcc', rfl⟩ := hP_pairs p (Finset.mem_filter.mp hp1).1
    obtain ⟨a, b, hab, hI⟩ := (Finset.mem_filter.mp hp1).2
    have hpar : ¬ (Even (hammingNorm c) ↔ Even (hammingNorm c')) := by
      rw [← even_hammingDist_iff_even_hammingNorm,
        (eq_pair_hd hammingDist_comm hcc'.2.2.1 hab).trans hI.2]; decide
    rcases Nat.even_or_odd (hammingNorm c) with hc | hc
    · have hc' : Odd (hammingNorm c') := Nat.not_even_iff_odd.mp fun h ↦ hpar (iff_of_true hc h)
      exact ⟨card_pair_filter_one _ hc (Nat.not_even_iff_odd.mpr hc'),
        Finset.pair_comm c c' ▸ card_pair_filter_one _ hc' (Nat.not_odd_iff_even.mpr hc)⟩
    · have hc' : Even (hammingNorm c') := by_contra fun h ↦
        hpar (iff_of_false (Nat.not_even_iff_odd.mpr hc) h)
      exact ⟨Finset.pair_comm c c' ▸ card_pair_filter_one _ hc' (Nat.not_even_iff_odd.mpr hc),
        card_pair_filter_one _ hc (Nat.not_odd_iff_even.mpr hc')⟩
  have hCe := hcount _ PF₂e (Finset.filter_subset _ _) (fun p hp ↦ (hPF₁_ev p hp).1)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2) fun p hp c hc ↦ by
      have hp' := Finset.mem_sdiff.mp hp
      have hm : p ∈ PF₂o := (Finset.mem_union.mp (hP₂eo_union.symm ▸ hp'.1)).resolve_left hp'.2
      exact Nat.not_even_iff_odd.mpr ((Finset.mem_filter.mp hm).2 c hc)
  have hCo := hcount _ PF₂o (Finset.filter_subset _ _) (fun p hp ↦ (hPF₁_ev p hp).2)
    (fun p hp ↦ (Finset.mem_filter.mp hp).2) fun p hp c hc ↦ by
      have hp' := Finset.mem_sdiff.mp hp
      have hm : p ∈ PF₂e := (Finset.mem_union.mp (hP₂eo_union.symm ▸ hp'.1)).resolve_right hp'.2
      exact Nat.not_odd_iff_even.mpr ((Finset.mem_filter.mp hm).2 c hc)
  have := (cor_evenweight hC hn).1; have := (cor_evenweight hC hn).2
  have := hP₂eo_union ▸ Finset.card_union_of_disjoint hP₂eo_disj
  have := hP12_union ▸ Finset.card_union_of_disjoint hP12_disj
  have hP₂_even : Even PF₂.card := ⟨PF₂e.card, by omega⟩
  have hP₁_even : Even PF₁.card := by
    obtain ⟨r, hr1, hn_eq, hcard_eq⟩ := hC.exists_params
    have hr2 : 2 ≤ r := by
      by_contra hlt2; have hr_eq : r = 1 := (by omega); rw [hr_eq, pow_one] at hn_eq; omega
    have hlt : ∀ m, 2 ≤ m → m + 2 ≤ 2 ^ m := fun m hm ↦
      Nat.le_induction (by decide : 2 + 2 ≤ 2 ^ 2) (fun k _ ih ↦ by rw [pow_succ']; omega) m hm
    have hC_card : Nat.card C = 2 * P.card := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hC_eq, Finset.card_biUnion hP_disj]
      simp_rw [id_eq]; rw [Finset.sum_congr rfl fun p hp ↦ (hP_pairs p hp).1,
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h4 : 4 ∣ Nat.card C := by
      rw [hcard_eq]
      exact (show (4 : ℕ) = 2 ^ 2 by decide) ▸ pow_dvd_pow 2 (by have := hlt r hr2; omega)
    obtain ⟨k, hk⟩ := h4; obtain ⟨b, hb⟩ := hP₂_even; exact ⟨k - b, by omega⟩
  have hP₁S : P₁ = (PF₁ : Set _) := by ext p; simp [P₁, PF₁]
  have hP₂S : P₂ = (PF₂ : Set _) := by ext p; simp [P₂, PF₂]
  rw [hP₁S, hP₂S]
  rw [show {p ∈ (PF₂ : Set (Finset (ι → ZMod 2))) | ∀ c ∈ p, Even (hammingNorm c)} =
      (PF₂e : Set _) from by ext p; simp [PF₂e],
    show {p ∈ (PF₂ : Set (Finset (ι → ZMod 2))) | ∀ c ∈ p, Odd (hammingNorm c)} =
      (PF₂o : Set _) from by ext p; simp [PF₂o]]
  simp only [Nat.card_coe_set_eq, Set.ncard_coe_finset]
  exact ⟨hP₁_even, hP₂_even, by omega, by omega⟩
end EvenWeightAndEvenPairs

/-! ### 5. Non-trivial intended-domain witnesses -/

section Witnesses

/-- Non-trivial witnesses at length `4` (`linearTypeACode 2`, `linearTypeBCode 2 v₀`) and length
`8` (Type C `conGeneralCode C₁ C₂`), verifying `weightPolynomial`, `IsDistanceInvariant`,
`hammingMinDist`, `externalDist`, `not_isDistanceInvariant_of_isTypeC`, `typeIFraction`, and
`distEnumerator_of_np1cc`. -/
theorem weightEnumerator_witnesses :
    (let C₁ : Set (Option (NonzeroBitVec 2) → ZMod 2) := (linearTypeACode 2 : Set _);
      Polynomial.map (Int.castRingHom ℚ) C₁.weightPolynomial = typeAWeightPoly 4 ∧
        IsDistanceInvariant C₁ ∧ C₁.hammingMinDist = 1 ∧ externalDist C₁ = 1) ∧
    (let v₀ : NonzeroBitVec 2 := ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0⟩;
      let C₂ : Set (Option (NonzeroBitVec 2) → ZMod 2) := (linearTypeBCode 2 v₀ : Set _);
      Polynomial.map (Int.castRingHom ℚ) C₂.weightPolynomial = typeBWeightPoly 4 ∧
        IsDistanceInvariant C₂ ∧ C₂.hammingMinDist = 2 ∧ externalDist C₂ = 2) ∧
    (∃ C₃ : Set (Option (Fin (2 ^ 3 - 1)) → ZMod 2),
      IsTypeC C₃ ∧ ¬ IsDistanceInvariant C₃ ∧ 0 < typeIFraction C₃ ∧ typeIFraction C₃ < 1 ∧
        MvPolynomial.aeval ![1, (Polynomial.X : Polynomial ℚ)] (distEnumerator C₃) =
          Polynomial.C (typeIFraction C₃) * typeAWeightPoly 8 +
            Polynomial.C (1 - typeIFraction C₃) * typeBWeightPoly 8) := by
  have hcard4 : Fintype.card (Option (NonzeroBitVec 2)) = 4 := by
    rw [Fintype.card_option, card_nonzeroBitVec]; decide
  refine ⟨?_, ?_, ?_⟩
  · have h0 := isZeroedCode_iff.mpr (linearTypeACode 2).zero_mem
    have hA := isTypeA_linearTypeACode (by decide : 1 ≤ 2)
    have hpoly := weightPolynomial_of_isZeroed_isTypeA h0 hA; rw [hcard4] at hpoly
    exact ⟨hpoly, isDistanceInvariant_of_isTypeA h0 hA,
      hammingMinDist_and_externalDist_of_isTypeA hA⟩
  · let v₀ : NonzeroBitVec 2 := ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0⟩
    have h0 := isZeroedCode_iff.mpr (linearTypeBCode 2 v₀).zero_mem
    have hB := isTypeB_linearTypeBCode (by decide : 1 ≤ 2) v₀
    have hpoly := weightPolynomial_of_isZeroed_isTypeB h0 hB; rw [hcard4] at hpoly
    have hme := hammingMinDist_and_externalDist_of_isTypeB hB; rw [hcard4] at hme
    exact ⟨hpoly, isDistanceInvariant_of_isTypeB h0 hB, hme.1, by simpa using hme.2⟩
  · obtain ⟨C₁, C₂, _, _, hC₁, _, hC₂, hne, hinter, -⟩ :=
      exists_two_zeroed_perfect_codes_diff_single_coord (by decide : 3 ≤ 3)
    have hC₃ := cor_con_three_types_three (by decide : 1 ≤ 3)
      (by simp : Fintype.card (Fin (2 ^ 3 - 1)) = 2 ^ 3 - 1) hC₁ hC₂ hne hinter
    have hde := distEnumerator_of_np1cc hC₃.isNP1CC
    rw [show Fintype.card (Option (Fin (2 ^ 3 - 1))) = 8 by simp] at hde
    have hfrac := typeIFraction_mem_Ioo_of_isTypeC hC₃
    exact ⟨conGeneralCode C₁ C₂, hC₃, not_isDistanceInvariant_of_isTypeC hC₃,
      hfrac.1, hfrac.2, hde⟩
end Witnesses
end Papers.arxiv_2405_00258
