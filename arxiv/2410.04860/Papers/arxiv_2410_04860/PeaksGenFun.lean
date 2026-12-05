module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Lazar, Svante Linusson,
   "Set-Valued Catalan Combinatorics", arXiv:2410.04860, https://arxiv.org/abs/2410.04860, DOI:
   https://doi.org/10.1137/24m1700533. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04860.PeaksEnumeration

/-!
# Generating Function for Inner Peaks of 321-Avoiding Permutations

This module formalizes Equation `\eqref{PeaksGenFun}` from Section 3 of `arXiv:2410.04860v2`
(originally proved by Bukata et al.), deriving it directly from the weighted Motzkin radical
solution `motz12PosGF_posSqrt_eq` (`GeneratingFunctions.lean`) and the bijection
`card_setValuedSYT_twoRowRect_eq_card_innerPeaks` (`PermBijection.lean`), under standard Lean
axioms:
1. `peaks321GF : (Polynomial ℚ)⟦X⟧`: bivariate generating power series
   $\sum_{n \ge 0} \sum_{k \ge 0} a_{n,k}^{\mathrm{pk}}(321) q^k z^n$, together with vanishing
   `innerPeakCount321_eq_zero_of_lt` showing that `range (n + 1)` captures all nonzero terms.
2. Bridge identity `C Polynomial.X * X * peaks321GF = C Polynomial.X * X + motz12PosGF Polynomial.X
   1 1 1`.
3. Rational-series form `peaks321GF_eq_one_add_X_mul_sq` and cleared-denominator form
   `peaksGenFun_eq`:
   $(2z(zq - z + 1))^2 \sum_{n,k} a_{n,k}^{\mathrm{pk}}(321) q^k z^n =
   (2z(zq - z + 1))^2 + z(-(-1 + \sqrt{-4z^2 q + 4z^2 - 4z + 1}))^2$.

## Source correspondence

Anchored to `Paper__Clean_for_ArXiv_.tex` (`arXiv:2410.04860v2`,
Section 3, eq. `\eqref{PeaksGenFun}`, lines 336–339).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_04860

open Finset Nat PowerSeries

/-- Vanishing of `innerPeakCount321 n k` when `(n = 0 ∧ 0 < k)` or `n + 1 < 2 * (k + 1)`
(and hence whenever `n < k`). -/
theorem innerPeakCount321_eq_zero_of_lt {n k : ℕ}
    (h : (n = 0 ∧ 0 < k) ∨ (1 ≤ n ∧ n + 1 < 2 * (k + 1))) :
    innerPeakCount321 n k = 0 := by
  rw [innerPeakCount321_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro π hπ
  rw [Finset.mem_filter] at hπ
  rcases h with ⟨rfl, hk⟩ | ⟨hn, hlt⟩
  · have hcard0 : (innerPeaks π.1).card ≤ (Finset.univ : Finset (Fin 0)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at hcard0
    omega
  · have hle := two_mul_card_innerPeaks_add_two_le hn π
    omega

/-- Bivariate generating power series $\sum_{n \ge 0} \sum_{k \ge 0}
a_{n,k}^{\mathrm{pk}}(321)\, q^k z^n \in (\mathbb{Q}[q])\llbracket z \rrbracket$. -/
noncomputable def peaks321GF : (Polynomial ℚ)⟦X⟧ :=
  PowerSeries.mk fun n ↦
    ∑ k ∈ Finset.range (n + 1), (innerPeakCount321 n k : Polynomial ℚ) * Polynomial.X ^ k

theorem peaks321GF_def :
    peaks321GF = PowerSeries.mk fun n ↦
      ∑ k ∈ Finset.range (n + 1), (innerPeakCount321 n k : Polynomial ℚ) * Polynomial.X ^ k := by
  rfl

@[simp] theorem coeff_peaks321GF (n : ℕ) :
    coeff n peaks321GF =
      ∑ k ∈ Finset.range (n + 1), (innerPeakCount321 n k : Polynomial ℚ) * Polynomial.X ^ k :=
  coeff_mk n _

/-- Any truncation `Finset.range M` with `n < M` equals `coeff n peaks321GF`. -/
theorem sum_range_innerPeakCount321_eq_coeff {n M : ℕ} (hM : n < M) :
    (∑ k ∈ Finset.range M, (innerPeakCount321 n k : Polynomial ℚ) * Polynomial.X ^ k) =
      coeff n peaks321GF := by
  rw [coeff_peaks321GF]
  have hsub : Finset.range (n + 1) ⊆ Finset.range M := Finset.range_mono hM
  rw [← Finset.sum_sdiff hsub]
  have hzero : ∑ k ∈ Finset.range M \ Finset.range (n + 1),
      (innerPeakCount321 n k : Polynomial ℚ) * Polynomial.X ^ k = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_sdiff.mp hk with ⟨_, hnot⟩
    rw [Finset.mem_range, not_lt] at hnot
    have h0 : innerPeakCount321 n k = 0 := innerPeakCount321_eq_zero_of_lt (by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨hn, by omega⟩)
    simp [h0]
  rw [hzero, zero_add]

/-- Degree-`k` coefficient of `coeff n peaks321GF` equals `innerPeakCount321 n k`. -/
theorem polynomial_coeff_coeff_peaks321GF (n k : ℕ) :
    (coeff n peaks321GF).coeff k = (innerPeakCount321 n k : ℚ) := by
  rw [coeff_peaks321GF, ← Polynomial.lcoeff_apply (R := ℚ) k, map_sum]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      Polynomial.lcoeff ℚ k ((innerPeakCount321 n j : Polynomial ℚ) * Polynomial.X ^ j) =
        if j = k then (innerPeakCount321 n j : ℚ) else 0 := fun j _ ↦ by
    rw [Polynomial.lcoeff_apply, ← map_natCast Polynomial.C, Polynomial.coeff_C_mul_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k < n + 1
  · rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hkn)]
  · have h0 : innerPeakCount321 n k = 0 := innerPeakCount321_eq_zero_of_lt (by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr ⟨hn, by omega⟩)
    rw [Finset.sum_ite_eq', ite_eq_right (fun hm ↦ hkn (Finset.mem_range.mp hm)), h0,
      Nat.cast_zero]

@[simp] theorem constantCoeff_peaks321GF : constantCoeff peaks321GF = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_peaks321GF, Finset.sum_range_one, pow_zero,
    mul_one, innerPeakCount321_def]
  have huniq : Unique {π : Equiv.Perm (Fin 0) // Is321Avoiding π} :=
    ⟨⟨⟨1, (is321Avoiding_def 1).mpr fun ⟨i, _, _, _⟩ ↦ Fin.elim0 i⟩⟩,
      fun ⟨π, _⟩ ↦ Subtype.ext (Equiv.ext fun i ↦ Fin.elim0 i)⟩
  have hfilt : (Finset.univ.filter fun π : {π : Equiv.Perm (Fin 0) // Is321Avoiding π} ↦
      (innerPeaks π.1).card = 0) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun π ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.card_eq_zero]
    exact Finset.eq_empty_iff_forall_notMem.mpr fun j _ ↦ Fin.elim0 j
  rw [hfilt, Finset.card_univ, Fintype.card_unique, Nat.cast_one]

private lemma polynomial_coeff_motz12PosGF_zero {n : ℕ} (hn : 1 ≤ n) :
    (coeff n (motz12PosGF (Polynomial.X : Polynomial ℚ) 1 1 1)).coeff 0 = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rw [coeff_motz12PosGF_succ, motz12GenPoly_def, ← Polynomial.lcoeff_apply (R := ℚ) 0, map_sum]
  refine Finset.sum_eq_zero fun P _ ↦ ?_
  simp only [Polynomial.lcoeff_apply, stepWordWeight_def, one_pow, mul_one, Polynomial.coeff_X_pow]
  have hup : 1 ≤ upCount P.toList := by
    by_contra! h0
    have hup0 : upCount P.toList = 0 := by omega
    have hdn0 : downCount P.toList = 0 := P.upCount_eq_downCount.symm.trans hup0
    have h0_lt : 0 < P.toList.length := by rw [P.length_eq]; omega
    cases hs : P.toList[0] with
    | U =>
      have hc := P.toList.count_pos_iff.mpr (hs ▸ List.getElem_mem h0_lt)
      rw [← upCount_def, hup0] at hc; omega
    | D =>
      have hc := P.toList.count_pos_iff.mpr (hs ▸ List.getElem_mem h0_lt)
      rw [← downCount_def, hdn0] at hc; omega
    | u =>
      have hpos := noUmberAtZero_iff.mp P.no_umber_zero ⟨0, h0_lt⟩ hs
      rw [prefixHeight_zero] at hpos; omega
    | d =>
      obtain ⟨j, hj, hjd⟩ := noDenimBeforeFirstDown_iff.mp P.no_denim_before_down ⟨0, h0_lt⟩ hs
      have hc := P.toList.count_pos_iff.mpr (hjd ▸ List.getElem_mem j.isLt)
      rw [← downCount_def, hdn0] at hc; omega
  rw [ite_eq_right_iff.mpr (by omega)]

private lemma polynomial_coeff_motz12PosGF_poly_X_all (n b : ℕ) :
    (coeff (n + 1) (motz12PosGF (Polynomial.X : Polynomial ℚ) 1 1 1)).coeff b =
      if 1 ≤ n ∧ 1 ≤ b then (innerPeakCount321 n (b - 1) : ℚ) else 0 := by
  by_cases hn : 1 ≤ n
  · by_cases hb : 1 ≤ b
    · rw [ite_eq_left ⟨hn, hb⟩]
      by_cases hk : 2 * b ≤ n + 1
      · let k := n + 1 - 2 * b
        have hbk : 2 * b + k = n + 1 := by omega
        rw [← hbk]
        have h1 : (coeff (2 * b + k) (motz12PosGF (Polynomial.X : Polynomial ℚ) 1 1 1)).coeff b =
            (svSYTCount b k : ℚ) := by
          have hpos : 2 * b + k ≠ 0 := by omega
          obtain ⟨m, hm⟩ := Nat.exists_eq_add_one_of_ne_zero hpos
          rw [hm, coeff_motz12PosGF_succ, ← hm, motz12GenPoly_def,
            ← Polynomial.lcoeff_apply (R := ℚ) b, map_sum]
          have hterm : ∀ P : Motz12Path (2 * b + k),
              Polynomial.lcoeff ℚ b (stepWordWeight (Polynomial.X : Polynomial ℚ) 1 1 1 P.toList) =
                if b = upCount P.toList then (1 : ℚ) else 0 := fun P ↦ by
            simp only [Polynomial.lcoeff_apply, stepWordWeight_def, one_pow, mul_one,
              Polynomial.coeff_X_pow]
          simp_rw [hterm, Finset.sum_boole]
          have hfilt : (Finset.univ.filter fun P : Motz12Path (2 * b + k) ↦
              b = upCount P.toList) =
              Finset.univ.filter fun P : Motz12Path (2 * b + k) ↦ horizCount P.toList = k := by
            ext P; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h1 := P.upCount_eq_downCount
            have h2 := upCount_add_downCount_add_horizCount P.toList
            rw [P.length_eq] at h2; omega
          rw [hfilt, svSYTCount_def, Fintype.card_congr (betaEquiv b k), Fintype.card_subtype]
        rw [h1, svSYTCount_def, card_setValuedSYT_twoRowRect_eq_card_innerPeaks hb hbk,
          innerPeakCount321_def]
        convert rfl; omega
      · have h0 : innerPeakCount321 n (b - 1) = 0 :=
          innerPeakCount321_eq_zero_of_lt (Or.inr ⟨hn, by omega⟩)
        rw [h0, Nat.cast_zero, coeff_motz12PosGF_succ, motz12GenPoly_def,
          ← Polynomial.lcoeff_apply (R := ℚ) b, map_sum]
        refine Finset.sum_eq_zero fun P _ ↦ ?_
        simp only [Polynomial.lcoeff_apply, stepWordWeight_def, one_pow, mul_one,
          Polynomial.coeff_X_pow]
        have hup : upCount P.toList ≠ b := by
          intro heq
          have h1 := P.upCount_eq_downCount
          have h2 := upCount_add_downCount_add_horizCount P.toList
          rw [P.length_eq] at h2; omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hup)]
    · rw [ite_eq_right (fun h ↦ hb h.2)]
      obtain rfl : b = 0 := by omega
      exact polynomial_coeff_motz12PosGF_zero (by omega)
  · rw [ite_eq_right (fun h ↦ hn h.1)]
    obtain rfl : n = 0 := by omega
    rw [Nat.zero_add, coeff_motz12PosGF_succ, motz12GenPoly_one, Polynomial.coeff_zero]

/-- Bridge between `peaks321GF` and the weighted Motzkin series `motz12PosGF Polynomial.X 1 1 1`:
`C Polynomial.X * X * peaks321GF = C Polynomial.X * X + motz12PosGF Polynomial.X 1 1 1`. -/
theorem C_X_mul_X_mul_peaks321GF_eq :
    C (Polynomial.X : Polynomial ℚ) * X * peaks321GF =
      C (Polynomial.X : Polynomial ℚ) * X + motz12PosGF Polynomial.X 1 1 1 := by
  refine PowerSeries.ext fun n ↦ ?_
  rcases n with _ | _ | m
  · simp [mul_assoc]
  · rw [mul_assoc, coeff_C_mul, ← pow_one (X : (Polynomial ℚ)⟦X⟧), coeff_X_pow_mul',
      ite_eq_left (by omega), Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_peaks321GF, mul_one, map_add, coeff_C_mul, coeff_X_pow,
      ite_eq_left (by omega), mul_one, coeff_motz12PosGF_succ, motz12GenPoly_one, add_zero]
  · have hm : 1 ≤ m + 1 := by omega
    rw [mul_assoc, map_add, coeff_C_mul, coeff_C_mul, ← pow_one (X : (Polynomial ℚ)⟦X⟧),
      coeff_X_pow_mul', ite_eq_left (by omega), show m + 1 + 1 - 1 = m + 1 by omega,
      coeff_X_pow, ite_eq_right (by omega), mul_zero, zero_add]
    ext b
    conv_lhs => rw [← pow_one (Polynomial.X : Polynomial ℚ)]
    rw [Polynomial.coeff_X_pow_mul']
    split_ifs with hb
    · rw [polynomial_coeff_motz12PosGF_poly_X_all (m + 1) b,
        ite_eq_left ⟨hm, by omega⟩, polynomial_coeff_coeff_peaks321GF]
    · obtain rfl : b = 0 := by omega
      rw [polynomial_coeff_motz12PosGF_zero (by omega)]

private lemma motzDiscriminant_poly_X :
    motzDiscriminant (Polynomial.X : Polynomial ℚ) 1 1 1 =
      -4 * C Polynomial.X * X ^ 2 + 4 * X ^ 2 - 4 * X + 1 := by
  simp only [motzDiscriminant_def, map_add, map_one, mul_one]; ring

/-- Multiplicative radical ratio identity (`(1 + √Δ) * W = 2` and `2z(zq - z + 1) * W = 1 - √Δ`)
yielding `peaks321GF = 1 + X * W ^ 2`. -/
theorem peaks321GF_eq_one_add_X_mul_sq :
    let _ : Invertible (2 : Polynomial ℚ) :=
      ⟨Polynomial.C (1 / 2),
        by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num,
        by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num⟩
    let Δ : (Polynomial ℚ)⟦X⟧ := motzDiscriminant Polynomial.X 1 1 1
    let u : ((Polynomial ℚ)⟦X⟧)ˣ :=
      (isUnit_iff_constantCoeff.mpr (show IsUnit (constantCoeff (1 + posSqrt Δ)) by
        rw [map_add, constantCoeff_one, constantCoeff_posSqrt, one_add_one_eq_two]
        exact isUnit_of_invertible (2 : Polynomial ℚ))).unit
    let W : (Polynomial ℚ)⟦X⟧ := 2 * ↑(u⁻¹)
    (1 + posSqrt Δ) * W = 2 ∧
      2 * X * (C (Polynomial.X - 1) * X + 1) * W = -(-1 + posSqrt Δ) ∧
      peaks321GF = 1 + X * W ^ 2 := by
  let _ : Invertible (2 : Polynomial ℚ) :=
    ⟨Polynomial.C (1 / 2),
      by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num,
      by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num⟩
  let q : Polynomial ℚ := Polynomial.X
  let Δ : (Polynomial ℚ)⟦X⟧ := motzDiscriminant q 1 1 1
  let S : (Polynomial ℚ)⟦X⟧ := posSqrt Δ
  have hunit : IsUnit (1 + S) := isUnit_iff_constantCoeff.mpr (by
    rw [map_add, constantCoeff_one, constantCoeff_posSqrt, one_add_one_eq_two]
    exact isUnit_of_invertible (2 : Polynomial ℚ))
  let u : ((Polynomial ℚ)⟦X⟧)ˣ := hunit.unit
  let W : (Polynomial ℚ)⟦X⟧ := 2 * ↑(u⁻¹)
  have hu : (1 + S) * ↑(u⁻¹) = 1 := Units.mul_inv u
  have h1S_W : (1 + S) * W = 2 := by
    calc (1 + S) * W = 2 * ((1 + S) * ↑(u⁻¹)) := by dsimp [W]; ring
      _ = 2 := by rw [hu, mul_one]
  have hS2 : S ^ 2 = Δ := posSqrt_sq (constantCoeff_motzDiscriminant q 1 1 1)
  have hΔ : Δ = 1 - 4 * X + 4 * C (1 - q) * X ^ 2 := by
    simp only [Δ, motzDiscriminant_def, mul_one, map_sub, map_add, map_one]; ring
  have hDW : 2 * X * (C (q - 1) * X + 1) * W = -(-1 + S) := by
    refine hunit.mul_left_cancel ?_
    calc (1 + S) * (2 * X * (C (q - 1) * X + 1) * W)
        = (2 * X * (C (q - 1) * X + 1)) * ((1 + S) * W) := by ring
      _ = 4 * X * (C (q - 1) * X + 1) := by rw [h1S_W]; ring
      _ = 1 - Δ := by rw [hΔ, map_sub, map_sub, map_one]; ring
      _ = 1 - S ^ 2 := by rw [hS2]
      _ = (1 + S) * (-(-1 + S)) := by ring
  have hA : 2 * (1 - C (1 + 1 : Polynomial ℚ) * X + 2 * C (1 * 1 - q * 1) * X ^ 2 + S) =
      (1 + S) ^ 2 := by
    have hΔ' : S ^ 2 = 1 - 4 * X + 4 * C (1 - q) * X ^ 2 := hS2.trans hΔ
    rw [map_sub, map_one] at hΔ'
    simp only [map_add, map_sub, map_one, mul_one]
    linear_combination -hΔ'
  have hF := motz12PosGF_posSqrt_eq q 1 1 1
  have h2F : (1 + S) ^ 2 * motz12PosGF q 1 1 1 = 4 * C q * X ^ 2 := by
    rw [← hA, mul_assoc, hF]; ring_nf
  have hprod : (1 + S) ^ 2 * C q * X * peaks321GF = (1 + S) ^ 2 * C q * X * (1 + X * W ^ 2) := by
    calc (1 + S) ^ 2 * C q * X * peaks321GF
        = (1 + S) ^ 2 * (C q * X * peaks321GF) := by ring
      _ = (1 + S) ^ 2 * (C q * X + motz12PosGF q 1 1 1) := by rw [C_X_mul_X_mul_peaks321GF_eq]
      _ = (1 + S) ^ 2 * C q * X + 4 * C q * X ^ 2 := by rw [mul_add, h2F]; ring
      _ = C q * X * ((1 + S) ^ 2 + X * ((1 + S) * W) ^ 2) := by rw [h1S_W]; ring
      _ = (1 + S) ^ 2 * C q * X * (1 + X * W ^ 2) := by ring
  have hq0 : (C q : (Polynomial ℚ)⟦X⟧) ≠ 0 := by
    rw [← map_zero C]; exact C_injective.ne Polynomial.X_ne_zero
  have hX0 : (X : (Polynomial ℚ)⟦X⟧) ≠ 0 := X_ne_zero
  have h1S0 : (1 + S : (Polynomial ℚ)⟦X⟧) ≠ 0 := hunit.ne_zero
  have hcoeff0 : (1 + S) ^ 2 * C q * X ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h1S0) hq0) hX0
  exact ⟨h1S_W, hDW, mul_left_cancel₀ hcoeff0 hprod⟩

/-- Equation `\eqref{PeaksGenFun}` of Section 3 (`arXiv:2410.04860v2`), cleared-denominator form:
$(2z(zq - z + 1))^2 \sum_{n,k \ge 0} a_{n,k}^{\mathrm{pk}}(321) q^k z^n =
(2z(zq - z + 1))^2 + z(-(-1 + \sqrt{-4z^2 q + 4z^2 - 4z + 1}))^2$. -/
theorem peaksGenFun_eq :
    let _ : Invertible (2 : Polynomial ℚ) :=
      ⟨Polynomial.C (1 / 2),
        by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num,
        by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num⟩
    let D : (Polynomial ℚ)⟦X⟧ := 2 * X * (C (Polynomial.X - 1) * X + 1)
    let R : (Polynomial ℚ)⟦X⟧ :=
      posSqrt (-4 * C (Polynomial.X : Polynomial ℚ) * X ^ 2 + 4 * X ^ 2 - 4 * X + 1)
    D ^ 2 * peaks321GF = D ^ 2 + X * (-(-1 + R)) ^ 2 := by
  let _ : Invertible (2 : Polynomial ℚ) :=
    ⟨Polynomial.C (1 / 2),
      by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num,
      by rw [← map_ofNat Polynomial.C 2, ← map_mul]; norm_num⟩
  rcases peaks321GF_eq_one_add_X_mul_sq with ⟨_, hDW, hGF⟩
  dsimp only
  rw [← motzDiscriminant_poly_X, hGF]
  set D₀ : (Polynomial ℚ)⟦X⟧ := 2 * X * (C (Polynomial.X - 1) * X + 1)
  have h1 : ∀ c : (Polynomial ℚ)⟦X⟧, D₀ ^ 2 * (1 + X * c ^ 2) = D₀ ^ 2 + X * (D₀ * c) ^ 2 :=
    fun c ↦ by ring
  rw [h1, hDW]

end Papers.arxiv_2410_04860
