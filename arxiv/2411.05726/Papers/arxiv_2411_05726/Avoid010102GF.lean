module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Testart, "Generating trees growing
   on the left for pattern-avoiding inversion sequences", arXiv:2411.05726,
   https://arxiv.org/abs/2411.05726, DOI: https://doi.org/10.46298/dmtcs.14716. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_05726.Avoid010102Recurrence
public import Papers.arxiv_2411_05726.SeriesKernel

import Mathlib.Tactic.Ring

/-!
# Algebraic Generating Function for `I(010, 102)` (Section 4.2, Theorem 11)

Formalization of the algebraic generating-function proof for $\mathcal{I}(010, 102)$ from
Section 4.2 of Benjamin Testart, *Generating trees growing on the left for pattern-avoiding
inversion sequences* (`arXiv:2411.05726`, DMTCS 27:1, 2025), proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Generating functions `F(t)`, `B(t, u, v)`, `B(t, u, 1)`, and `B(t, 1, 1)`**:
   We define `gfF010_102 : ℚ⟦X⟧`, `gfB010_102 : (Polynomial (Polynomial ℚ))⟦X⟧`,
   `gfBu1010_102 = evalPolySeries 1 gfB010_102`, and `gfB11010_102 = evalPolySeries 1 gfBu1010_102`,
   and prove `(1 - X) * gfB11010_102 = X * ((1 - X) * gfF010_102 - 1)` from `corolPushBijection`
   and `avoid010102NoOneFinset_card_eq_bCard_add_one`.
2. **Cleared functional equation (`gfB010_102_cleared_eq`)**:
   Decomposing `gfB010_102` into the five terms of `lem010_102_of_three_le_extended` and verifying
   each cleared term via telescoping `(n, z, s)` coefficient comparisons establishes the cleared
   kernel equation `\eqref{eqBKernel1}` in `(Polynomial (Polynomial ℚ))⟦X⟧`.
3. **Twice-applied kernel method and Theorem 11 (`thmGF010_102`)**:
   Evaluating `v ↦ kernelV010_102` (`kernelV010_102_eq_zero`) and then `u ↦ kernelU010_102`
   (`kernelV_eval_kernelU_mul`), cancelling the nonzero prefactor, and applying `elim_B010_102`,
   `elim_F010_102`, and `isAlgebraic_and_minpoly_of_polyF010_102` proves Theorem 11: `gfF010_102`
   is algebraic of degree `3` over `ℚ(t)` with minimal polynomial `polyF010_102`.

## Main declarations

- `Papers.arxiv_2411_05726.avoid010_102Finset`,
  `Papers.arxiv_2411_05726.gfF010_102`,
  `Papers.arxiv_2411_05726.gfB010_102`,
  `Papers.arxiv_2411_05726.gfBu1010_102`,
  `Papers.arxiv_2411_05726.gfB11010_102`,
  `Papers.arxiv_2411_05726.one_sub_X_mul_gfB11010_102`: generating functions and `push` identity.
- `Papers.arxiv_2411_05726.gfB010_102_cleared_eq`,
  `Papers.arxiv_2411_05726.gfB11010_102_kernel_eq`,
  `Papers.arxiv_2411_05726.thmGF010_102`: functional equation, kernel solution, and Theorem 11.

## Source correspondence

Corresponds to `main.tex` (Section 4.2, lines 453–533):
- `F(t)`, `B(t, u, v)`, and `F(t) = (B(t, 1, 1) + 1/(1 - t) - 1)/t`:
  `gfF010_102`, `gfB010_102`, `gfB11010_102`, `one_sub_X_mul_gfB11010_102`.
- Equations `\eqref{eqBKernel1}` and `\eqref{eqBKernel2}` (`main.tex` lines 508, 521):
  `gfB010_102_cleared_eq`, `gfB11010_102_kernel_eq`.
- Theorem `\ref{thmGF010_102}` (`main.tex` lines 454–459): `thmGF010_102`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_05726

open Finset
open scoped Polynomial PowerSeries LaurentSeries
open PowerSeries

private theorem poly_coeff_sum3 {S ι : Type*} [Semiring S] (s : Finset ι)
    (f : ι → S[X]) (k : ℕ) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  simp

/-! ### 1. Generating functions `F`, `B`, `B(t, u, 1)`, `B(t, 1, 1)` and `push` relation -/

section SeriesDefinitions

/-- The finset `I_n(010, 102)` of inversion sequences of size `n` avoiding `010` and `102`. -/
def avoid010_102Finset (n : ℕ) : Finset (InversionSeq n) :=
  avoidsFinset n {⟨3, pat010⟩, ⟨3, pat102⟩}

/-- Definitional unfolding of `avoid010_102Finset`. -/
theorem avoid010_102Finset_def (n : ℕ) :
    avoid010_102Finset n = avoidsFinset n {⟨3, pat010⟩, ⟨3, pat102⟩} := by rfl

/-- Membership characterization of `avoid010_102Finset`. -/
@[simp, grind =]
theorem mem_avoid010_102Finset {n : ℕ} {σ : InversionSeq n} :
    σ ∈ avoid010_102Finset n ↔ Avoids σ pat010 ∧ Avoids σ pat102 := by
  simp [avoid010_102Finset_def]

/-- Ordinary generating function `F(t) = ∑_{n ≥ 0} |I_n(010, 102)| t^n` in `ℚ⟦X⟧`. -/
noncomputable def gfF010_102 : ℚ⟦X⟧ :=
  mk fun n ↦ ((avoid010_102Finset n).card : ℚ)

/-- Definitional unfolding of `gfF010_102`. -/
theorem gfF010_102_def :
    gfF010_102 = mk fun n ↦ ((avoid010_102Finset n).card : ℚ) := by rfl

/-- Coefficient formula for `gfF010_102`. -/
@[simp]
theorem coeff_gfF010_102 (n : ℕ) :
    coeff n gfF010_102 = ((avoid010_102Finset n).card : ℚ) := by
  rw [gfF010_102_def, coeff_mk]

private noncomputable def mk3 (f : ℕ → ℕ → ℕ → ℚ) : (Polynomial (Polynomial ℚ))⟦X⟧ :=
  mk fun n ↦ ∑ s ∈ Finset.range (n + 2),
    Polynomial.C (∑ z ∈ Finset.range (n + 1), Polynomial.C (f n z s) * Polynomial.X ^ z) *
      Polynomial.X ^ s

private noncomputable def c3 (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) : ℚ :=
  ((coeff n A).coeff s).coeff z

private theorem c3_ext {A B : (Polynomial (Polynomial ℚ))⟦X⟧}
    (h : ∀ n z s : ℕ, c3 A n z s = c3 B n z s) : A = B := by
  ext n s z; exact h n z s

private theorem c3_mk3 {f : ℕ → ℕ → ℕ → ℚ}
    (hsupp : ∀ n z s : ℕ, n < z ∨ n + 1 < s → f n z s = 0) (n z s : ℕ) :
    c3 (mk3 f) n z s = f n z s := by
  rw [c3, mk3, coeff_mk, poly_coeff_sum3]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hs : s < n + 2
  · rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs'.symm])
        (fun hs_not ↦ absurd (Finset.mem_range.mpr hs) hs_not)]
    simp only [↓reduceIte, poly_coeff_sum3, Polynomial.coeff_C_mul_X_pow]
    by_cases hz : z < n + 1
    · rw [Finset.sum_eq_single z (fun z' _ hz' ↦ by simp [hz'.symm])
          (fun hz_not ↦ absurd (Finset.mem_range.mpr hz) hz_not)]
      simp
    · rw [Finset.sum_eq_zero (fun z' hz' ↦ by
          have hz'' := Finset.mem_range.mp hz'; simp [show z ≠ z' by omega]),
        hsupp n z s (Or.inl (by omega))]
  · rw [Finset.sum_eq_zero (fun s' hs' ↦ by
        have hs'' := Finset.mem_range.mp hs'; simp [show s ≠ s' by omega]),
      Polynomial.coeff_zero, hsupp n z s (Or.inr (by omega))]

/-- Trivariate generating function `B(t, u, v) = ∑_{n,z,s ≥ 0} \mathfrak b_{n,z,s} t^n u^z v^s`
in `(Polynomial (Polynomial ℚ))⟦X⟧`, where `t = X`, `u = C (Polynomial.C Polynomial.X)`, and
`v = C Polynomial.X`. -/
noncomputable def gfB010_102 : (Polynomial (Polynomial ℚ))⟦X⟧ :=
  mk3 fun n z s ↦ (bCardTriple n z s : ℚ)

/-- Definitional unfolding of `gfB010_102`. -/
theorem gfB010_102_def :
    gfB010_102 =
      mk fun n ↦ ∑ s ∈ Finset.range (n + 2),
        Polynomial.C (∑ z ∈ Finset.range (n + 1),
          Polynomial.C (bCardTriple n z s : ℚ) * Polynomial.X ^ z) * Polynomial.X ^ s := by
  rfl

private theorem bCardTriple_supp (n z s : ℕ) (h : n < z ∨ n + 1 < s) :
    bCardTriple n z s = 0 :=
  bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)

private theorem c3_gfB010_102 (n z s : ℕ) :
    c3 gfB010_102 n z s = (bCardTriple n z s : ℚ) := by
  refine c3_mk3 (fun n z s h ↦ ?_) n z s
  rw [bCardTriple_supp n z s h, Nat.cast_zero]

/-- Specialization `B(t, u, 1)` in `(Polynomial ℚ)⟦X⟧`. -/
noncomputable def gfBu1010_102 : (Polynomial ℚ)⟦X⟧ :=
  evalPolySeries (1 : (Polynomial ℚ)⟦X⟧) gfB010_102

/-- Definitional unfolding of `gfBu1010_102`. -/
theorem gfBu1010_102_def :
    gfBu1010_102 = evalPolySeries (1 : (Polynomial ℚ)⟦X⟧) gfB010_102 := by rfl

/-- Coefficient `(n, z)` of `gfBu1010_102` equals `(bZerosCard n z : ℚ)`. -/
@[simp]
theorem coeff_coeff_gfBu1010_102 (n z : ℕ) :
    (coeff n gfBu1010_102).coeff z = (bZerosCard n z : ℚ) := by
  rw [gfBu1010_102_def, show (1 : (Polynomial ℚ)⟦X⟧) = C 1 from (map_one _).symm,
    evalPolySeries_const, gfB010_102_def, coeff_mk, ← Polynomial.coe_evalRingHom 1, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, poly_coeff_sum3,
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_comm]
  have hrow : ∀ z' ∈ Finset.range (n + 1),
      (∑ s ∈ Finset.range (n + 2),
        if z = z' then (bCardTriple n z' s : ℚ) else 0) =
        if z = z' then (bZerosCard n z' : ℚ) else 0 := fun z' _ ↦ by
    by_cases hzz : z = z'
    · subst hzz
      simp only [↓reduceIte]
      norm_cast
      exact (bZerosCard_eq_sum_bCardTriple n z).symm
    · simp [hzz]
  rw [Finset.sum_congr rfl hrow]
  by_cases hz : z < n + 1
  · rw [Finset.sum_eq_single z (fun z' _ hz' ↦ by simp [hz'.symm])
        (fun hnot ↦ absurd (Finset.mem_range.mpr hz) hnot)]
    simp
  · rw [Finset.sum_eq_zero (fun z' hz' ↦ by
        have hz'' := Finset.mem_range.mp hz'; simp [show z ≠ z' by omega])]
    rw [bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]

/-- Specialization `B(t, 1, 1)` in `ℚ⟦X⟧`. -/
noncomputable def gfB11010_102 : ℚ⟦X⟧ :=
  evalPolySeries (1 : ℚ⟦X⟧) gfBu1010_102

/-- Definitional unfolding of `gfB11010_102`. -/
theorem gfB11010_102_def :
    gfB11010_102 = evalPolySeries (1 : ℚ⟦X⟧) gfBu1010_102 := by rfl

/-- Coefficient `n` of `gfB11010_102` equals `(bCard n : ℚ)`. -/
@[simp]
theorem coeff_gfB11010_102 (n : ℕ) : coeff n gfB11010_102 = (bCard n : ℚ) := by
  rw [gfB11010_102_def, show (1 : ℚ⟦X⟧) = C 1 from (map_one _).symm, evalPolySeries_const]
  rw [Polynomial.eval_eq_sum_range' (n := n + 1)]
  · simp only [one_pow, mul_one, coeff_coeff_gfBu1010_102]
    norm_cast
    exact (bCard_eq_sum_bZerosCard n).symm
  · by_cases h0 : coeff n gfBu1010_102 = 0
    · simp [h0]
    · rw [Polynomial.natDegree_lt_iff_degree_lt h0, Polynomial.degree_lt_iff_coeff_zero]
      intro z hz
      rw [coeff_coeff_gfBu1010_102, bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega),
        Nat.cast_zero]

/-- Identity `(1 - t) B(t, 1, 1) = t ((1 - t) F(t) - 1)` corresponding to `main.tex:462`. -/
theorem one_sub_X_mul_gfB11010_102 :
    (1 - X) * gfB11010_102 = X * ((1 - X) * gfF010_102 - 1) := by
  have hpush : ∀ n : ℕ, (avoid010_102Finset n).card = bCard (n + 1) + 1 := fun n ↦ by
    have heq : avoid010_102Finset n =
        Finset.univ.filter fun σ : InversionSeq n ↦ Avoids σ pat010 ∧ Avoids σ pat102 := by
      ext σ; simp
    rw [heq, corolPushBijection, avoid010102NoOneFinset_card_eq_bCard_add_one]
  have hB0 : bCard 0 = 0 := by
    rw [bCard_eq_sum_bZerosCard, Finset.range_one, Finset.sum_singleton,
      bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega)]
  ext n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff, map_mul, map_mul,
      constantCoeff_X, zero_mul, map_sub, constantCoeff_one, constantCoeff_X, sub_zero,
      one_mul, ← coeff_zero_eq_constantCoeff, coeff_gfB11010_102, hB0, Nat.cast_zero]
  | succ n =>
    rw [sub_mul, one_mul, LinearMap.map_sub, coeff_succ_X_mul, coeff_gfB11010_102,
      coeff_gfB11010_102, coeff_succ_X_mul, LinearMap.map_sub, sub_mul, one_mul,
      LinearMap.map_sub, coeff_one]
    cases n with
    | zero =>
      have h0x : coeff 0 (X * gfF010_102) = 0 := by
        rw [coeff_zero_eq_constantCoeff, map_mul, constantCoeff_X, zero_mul]
      rw [ite_eq_left rfl, h0x, coeff_gfF010_102, hpush 0, hB0]
      have hb1 : bCard 1 = 0 := by
        rw [bCard_eq_sum_bZerosCard]
        exact Finset.sum_eq_zero fun z _ ↦ bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega)
      rw [hb1]; norm_num
    | succ n =>
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), coeff_succ_X_mul,
        coeff_gfF010_102, coeff_gfF010_102, hpush (n + 1), hpush n]
      push_cast; ring

end SeriesDefinitions

/-! ### 2. Cleared functional equation, twice-applied kernel method, and Theorem 11 -/

section Theorem11

private theorem c3_add (A B : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 (A + B) n z s = c3 A n z s + c3 B n z s := by
  simp [c3]

private theorem c3_sub (A B : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 (A - B) n z s = c3 A n z s - c3 B n z s := by
  simp [c3]

private theorem c3_t_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 (X * A) n z s = if 0 < n then c3 A (n - 1) z s else 0 := by
  cases n with
  | zero => simp [c3]
  | succ n => simp [c3, coeff_succ_X_mul]

private theorem c3_u_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 (C (Polynomial.C Polynomial.X) * A) n z s =
      if 0 < z then c3 A n (z - 1) s else 0 := by
  rw [c3, coeff_C_mul, Polynomial.coeff_C_mul]
  cases z with
  | zero => simp
  | succ z => simp [Polynomial.coeff_X_mul, c3]

private theorem c3_v_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 (C Polynomial.X * A) n z s = if 0 < s then c3 A n z (s - 1) else 0 := by
  rw [c3, coeff_C_mul]
  cases s with
  | zero => simp
  | succ s => simp [Polynomial.coeff_X_mul, c3]

private theorem c3_t_pow_mul (k : ℕ) (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 (X ^ k * A) n z s = if k ≤ n then c3 A (n - k) z s else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, c3_t_mul, ih]
    split_ifs <;> first | omega | rfl | exact congrArg (fun m ↦ c3 A m z s) (by omega)

private theorem c3_u_pow_mul (k : ℕ) (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 (C (Polynomial.C Polynomial.X) ^ k * A) n z s =
      if k ≤ z then c3 A n (z - k) s else 0 := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, c3_u_mul, ih]
    split_ifs <;> first | omega | rfl | exact congrArg (fun m ↦ c3 A n m s) (by omega)

private theorem c3_v_pow_mul (k : ℕ) (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 (C Polynomial.X ^ k * A) n z s = if k ≤ s then c3 A n z (s - k) else 0 := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, c3_v_mul, ih]
    split_ifs <;> first | omega | rfl | exact congrArg (fun m ↦ c3 A n z m) (by omega)

private theorem c3_tu_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 ((X * C (Polynomial.C Polynomial.X)) * A) n z s =
      if 0 < n ∧ 0 < z then c3 A (n - 1) (z - 1) s else 0 := by
  rw [mul_assoc, c3_t_mul, c3_u_mul]
  split_ifs <;> simp_all

private theorem c3_tv_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 ((X * C Polynomial.X) * A) n z s =
      if 0 < n ∧ 0 < s then c3 A (n - 1) z (s - 1) else 0 := by
  rw [mul_assoc, c3_t_mul, c3_v_mul]
  split_ifs <;> simp_all

private theorem c3_one_sub_t_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 ((1 - X) * A) n z s = c3 A n z s - if 0 < n then c3 A (n - 1) z s else 0 := by
  rw [sub_mul, one_mul, c3_sub, c3_t_mul]

private theorem c3_one_sub_u_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 ((1 - C (Polynomial.C Polynomial.X)) * A) n z s =
      c3 A n z s - if 0 < z then c3 A n (z - 1) s else 0 := by
  rw [sub_mul, one_mul, c3_sub, c3_u_mul]

private theorem c3_one_sub_v_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 ((1 - C Polynomial.X) * A) n z s =
      c3 A n z s - if 0 < s then c3 A n z (s - 1) else 0 := by
  rw [sub_mul, one_mul, c3_sub, c3_v_mul]

private theorem c3_one_sub_tu_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 ((1 - X * C (Polynomial.C Polynomial.X)) * A) n z s =
      c3 A n z s - if 0 < n ∧ 0 < z then c3 A (n - 1) (z - 1) s else 0 := by
  rw [sub_mul, one_mul, c3_sub, c3_tu_mul]

private theorem c3_one_sub_tv_mul (A : (Polynomial (Polynomial ℚ))⟦X⟧) (n z s : ℕ) :
    c3 ((1 - X * C Polynomial.X) * A) n z s =
      c3 A n z s - if 0 < n ∧ 0 < s then c3 A (n - 1) z (s - 1) else 0 := by
  rw [sub_mul, one_mul, c3_sub, c3_tv_mul]

private theorem c3_map_C (g : (Polynomial ℚ)⟦X⟧) (n z s : ℕ) :
    c3 (PowerSeries.map Polynomial.C g) n z s =
      if s = 0 then (coeff n g).coeff z else 0 := by
  rw [c3, coeff_map, Polynomial.coeff_C]
  split_ifs <;> simp

private theorem c3_map_CC (h : ℚ⟦X⟧) (n z s : ℕ) :
    c3 (PowerSeries.map Polynomial.C (PowerSeries.map Polynomial.C h)) n z s =
      if s = 0 ∧ z = 0 then coeff n h else 0 := by
  rw [c3_map_C, coeff_map, Polynomial.coeff_C]
  split_ifs <;> simp_all

private noncomputable def term1Series : (Polynomial (Polynomial ℚ))⟦X⟧ :=
  mk3 fun n z s ↦ if 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s then (bCardTriple (n - 1) (z - 1) s : ℚ) else 0

private noncomputable def term2Series : (Polynomial (Polynomial ℚ))⟦X⟧ :=
  mk3 fun n z s ↦ if 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s ∧ z + s = n + 1 then 1 else 0

private noncomputable def term3Series : (Polynomial (Polynomial ℚ))⟦X⟧ :=
  mk3 fun n z s ↦
    if 3 ≤ n ∧ 2 ≤ z ∧ s = 2 then ∑ z' ∈ Finset.Icc z n, (bZerosCard (n - 1) z' : ℚ) else 0

private noncomputable def term4Series : (Polynomial (Polynomial ℚ))⟦X⟧ :=
  mk3 fun n z s ↦
    if 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s then
      ∑ k ∈ Finset.Icc 1 n, (bCardTriple (n - k - 1) (z - 1) (s - k) : ℚ)
    else 0

private noncomputable def term5Series : (Polynomial (Polynomial ℚ))⟦X⟧ :=
  mk3 fun n z s ↦
    if 3 ≤ n ∧ 2 ≤ z ∧ 3 ≤ s then
      ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n + 1),
        (bCardTriple n' (z - 1) s' : ℚ)
    else 0

private theorem c3_term1Series (n z s : ℕ) :
    c3 term1Series n z s =
      if 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s then (bCardTriple (n - 1) (z - 1) s : ℚ) else 0 := by
  refine c3_mk3 (fun n z s h ↦ ?_) n z s
  split_ifs with hb
  · rcases h with hnz | hns
    · rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
    · rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
  · rfl

private theorem c3_term2Series (n z s : ℕ) :
    c3 term2Series n z s = if 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s ∧ z + s = n + 1 then 1 else 0 := by
  refine c3_mk3 (fun n z s h ↦ ?_) n z s
  split_ifs with hb
  · exfalso; omega
  · rfl

private theorem c3_term3Series (n z s : ℕ) :
    c3 term3Series n z s =
      if 3 ≤ n ∧ 2 ≤ z ∧ s = 2 then ∑ z' ∈ Finset.Icc z n, (bZerosCard (n - 1) z' : ℚ) else 0 := by
  refine c3_mk3 (fun n z s h ↦ ?_) n z s
  split_ifs with hb
  · rcases h with hnz | hns
    · have hIcc : Finset.Icc z n = ∅ := Finset.Icc_eq_empty (by omega)
      simp [hIcc]
    · exfalso; omega
  · rfl

private theorem c3_term4Series (n z s : ℕ) :
    c3 term4Series n z s =
      if 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s then
        ∑ k ∈ Finset.Icc 1 n, (bCardTriple (n - k - 1) (z - 1) (s - k) : ℚ)
      else 0 := by
  refine c3_mk3 (fun n z s h ↦ ?_) n z s
  split_ifs with hb
  · refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
  · rfl

private theorem c3_term5Series (n z s : ℕ) :
    c3 term5Series n z s =
      if 3 ≤ n ∧ 2 ≤ z ∧ 3 ≤ s then
        ∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n + 1),
          (bCardTriple n' (z - 1) s' : ℚ)
      else 0 := by
  refine c3_mk3 (fun n z s h ↦ ?_) n z s
  split_ifs with hb
  · refine Finset.sum_eq_zero fun n' hn' ↦ Finset.sum_eq_zero fun s' hs' ↦ ?_
    rw [Finset.mem_Icc] at hn' hs'
    rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
  · rfl

private theorem gfB010_102_eq_sum_terms :
    gfB010_102 = term1Series + term2Series + term3Series + term4Series + term5Series := by
  apply c3_ext
  intro n z s
  simp only [c3_add, c3_gfB010_102, c3_term1Series, c3_term2Series, c3_term3Series,
    c3_term4Series, c3_term5Series]
  by_cases h : 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s
  · obtain ⟨hn, hz, hs⟩ := h
    have hrec := lem010_102_of_three_le_extended hn hz hs
    have hrecQ := congrArg (Nat.cast : ℕ → ℚ) hrec
    push_cast at hrecQ
    rw [hrecQ]
    simp only [hn, hz, hs, true_and]
    by_cases hzs : z + s = n + 1 <;> by_cases hs2 : s = 2 <;> by_cases hs3 : 3 ≤ s <;>
      simp [hzs, hs2, hs3]
  · rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ h ⟨hc.1, hc.2.1, hc.2.2.2.1⟩)]
    have hnzs : ¬ (3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s) := h
    have h2 : ¬ (3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s ∧ z + s = n + 1) :=
      fun hc ↦ h ⟨hc.1, hc.2.1, hc.2.2.1⟩
    have h3 : ¬ (3 ≤ n ∧ 2 ≤ z ∧ s = 2) := fun hc ↦ h ⟨hc.1, hc.2.1, by omega⟩
    have h5 : ¬ (3 ≤ n ∧ 2 ≤ z ∧ 3 ≤ s) := fun hc ↦ h ⟨hc.1, hc.2.1, by omega⟩
    simp [hnzs, h2, h3, h5]

private theorem term1Series_eq :
    term1Series = X * C (Polynomial.C Polynomial.X) * gfB010_102 := by
  apply c3_ext
  intro n z s
  rw [c3_term1Series, c3_tu_mul, c3_gfB010_102]
  by_cases h : 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s
  · simp [h, show 0 < n by omega, show 0 < z by omega]
  · rw [ite_eq_right h]
    split_ifs with hnz
    · rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ h ⟨by omega, by omega, by omega⟩),
        Nat.cast_zero]
    · rfl

private theorem term2Series_eq :
    (1 - X * C (Polynomial.C Polynomial.X)) * (1 - X * C Polynomial.X) * term2Series =
      X ^ 3 * (C (Polynomial.C Polynomial.X)) ^ 2 * (C Polynomial.X) ^ 2 := by
  set t : (Polynomial (Polynomial ℚ))⟦X⟧ := X
  set u : (Polynomial (Polynomial ℚ))⟦X⟧ := C (Polynomial.C Polynomial.X)
  set v : (Polynomial (Polynomial ℚ))⟦X⟧ := C Polynomial.X
  set S2 : (Polynomial (Polynomial ℚ))⟦X⟧ :=
    mk3 fun n z s ↦ if 3 ≤ n ∧ 2 ≤ z ∧ s = 2 ∧ z + 2 = n + 1 then 1 else 0
  have hS2 : (1 - t * v) * term2Series = S2 := by
    apply c3_ext
    intro n z s
    rw [c3_one_sub_tv_mul, c3_term2Series, c3_term2Series, c3_mk3 (fun n z s h ↦ by
      split_ifs with hc
      · exfalso; omega
      · rfl)]
    by_cases h1 : 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s ∧ z + s = n + 1
    · by_cases hs2 : s = 2
      · subst hs2; simp [h1]
      · have hs3 : 3 ≤ s := by omega
        have hn4 : 4 ≤ n := by omega
        simp [h1, hs2, show 0 < n by omega, show 0 < s by omega, show 3 ≤ n - 1 by omega,
          show 2 ≤ s - 1 by omega, show z + (s - 1) = n - 1 + 1 by omega]
    · have hprev : ¬ (0 < n ∧ 0 < s ∧ 3 ≤ n - 1 ∧ 2 ≤ z ∧ 2 ≤ s - 1 ∧
          z + (s - 1) = n - 1 + 1) := by
        intro hc; exact h1 ⟨by omega, hc.2.2.2.1, by omega, by omega⟩
      have hs2' : ¬ (3 ≤ n ∧ 2 ≤ z ∧ s = 2 ∧ z + 2 = n + 1) := by
        intro hc; exact h1 ⟨hc.1, hc.2.1, by omega, by omega⟩
      split_ifs with ha hb <;> simp_all
  have hS2_eq : (1 - t * u) * S2 = t ^ 3 * u ^ 2 * v ^ 2 := by
    apply c3_ext
    intro n z s
    rw [c3_one_sub_tu_mul]
    have hRHS : c3 (t ^ 3 * u ^ 2 * v ^ 2) n z s =
        if n = 3 ∧ z = 2 ∧ s = 2 then 1 else 0 := by
      have hexp : t ^ 3 * u ^ 2 * v ^ 2 = t ^ 3 * (u ^ 2 * (v ^ 2 * 1)) := by ring
      rw [hexp, c3_t_pow_mul, c3_u_pow_mul, c3_v_pow_mul]
      have h1 : ∀ a b c : ℕ, c3 (1 : (Polynomial (Polynomial ℚ))⟦X⟧) a b c =
          if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0 := fun a b c ↦ by
        rw [c3, coeff_one]
        by_cases ha : a = 0
        · subst ha
          rw [ite_eq_left rfl, Polynomial.coeff_one]
          by_cases hc : c = 0
          · subst hc
            rw [ite_eq_left rfl, Polynomial.coeff_one]
            by_cases hb : b = 0
            · subst hb; simp
            · simp [hb]
          · simp [hc]
        · simp [ha]
      rw [h1]
      by_cases h322 : n = 3 ∧ z = 2 ∧ s = 2
      · obtain ⟨rfl, rfl, rfl⟩ := h322; simp
      · rw [ite_eq_right h322]
        split_ifs <;> first | rfl | omega
    rw [hRHS]
    have hcS2 : ∀ a b c : ℕ,
        c3 S2 a b c = if 3 ≤ a ∧ 2 ≤ b ∧ c = 2 ∧ b + 2 = a + 1 then 1 else 0 := fun a b c ↦
      c3_mk3 (fun a b c h ↦ by split_ifs <;> first | omega | rfl) a b c
    rw [hcS2, hcS2]
    by_cases h322 : n = 3 ∧ z = 2 ∧ s = 2
    · obtain ⟨rfl, rfl, rfl⟩ := h322; simp
    · simp only [h322, ↓reduceIte]
      by_cases hnzs : 3 ≤ n ∧ 2 ≤ z ∧ s = 2 ∧ z + 2 = n + 1
      · have hn4 : 4 ≤ n := by omega
        have hz3 : 3 ≤ z := by omega
        simp [hnzs, show 0 < n by omega, show 0 < z by omega, show 3 ≤ n - 1 by omega,
          show 2 ≤ z - 1 by omega, show z - 1 + 2 = n - 1 + 1 by omega]
      · have hprev : ¬ (0 < n ∧ 0 < z ∧ 3 ≤ n - 1 ∧ 2 ≤ z - 1 ∧ s = 2 ∧
            z - 1 + 2 = n - 1 + 1) := by
          intro hc; exact hnzs ⟨by omega, by omega, hc.2.2.2.2.1, by omega⟩
        split_ifs with ha hb <;> simp_all
  rw [mul_assoc, hS2, hS2_eq]

private theorem term3Series_eq :
    (1 - C (Polynomial.C Polynomial.X)) * term3Series =
      X * (C Polynomial.X) ^ 2 *
        ((C (Polynomial.C Polynomial.X)) ^ 2 *
            PowerSeries.map Polynomial.C (PowerSeries.map Polynomial.C gfB11010_102) -
          C (Polynomial.C Polynomial.X) * PowerSeries.map Polynomial.C gfBu1010_102) := by
  set t : (Polynomial (Polynomial ℚ))⟦X⟧ := X
  set u : (Polynomial (Polynomial ℚ))⟦X⟧ := C (Polynomial.C Polynomial.X)
  set v : (Polynomial (Polynomial ℚ))⟦X⟧ := C Polynomial.X
  set B11_lift := PowerSeries.map Polynomial.C (PowerSeries.map Polynomial.C gfB11010_102)
  set Bu1_lift := PowerSeries.map Polynomial.C gfBu1010_102
  apply c3_ext
  intro n z s
  rw [c3_one_sub_u_mul, c3_term3Series, c3_term3Series]
  have hRHS : c3 (t * v ^ 2 * (u ^ 2 * B11_lift - u * Bu1_lift)) n z s =
      if 1 ≤ n ∧ s = 2 then
        (if z = 2 then (bCard (n - 1) : ℚ) else 0) -
          (if 1 ≤ z then (bZerosCard (n - 1) (z - 1) : ℚ) else 0)
      else 0 := by
    have hexp : t * v ^ 2 * (u ^ 2 * B11_lift - u * Bu1_lift) =
        t * (u ^ 2 * (v ^ 2 * B11_lift)) - t * (u * (v ^ 2 * Bu1_lift)) := by ring
    rw [hexp, c3_sub, c3_t_mul, c3_u_pow_mul, c3_v_pow_mul,
      c3_t_mul, c3_u_mul, c3_v_pow_mul, c3_map_CC, c3_map_C,
      coeff_gfB11010_102, coeff_coeff_gfBu1010_102]
    have hAz : (if 2 ≤ z then if z - 2 = 0 then (bCard (n - 1) : ℚ) else 0 else 0) =
        if z = 2 then (bCard (n - 1) : ℚ) else 0 := by
      by_cases hz2 : z = 2
      · subst hz2; simp
      · rw [ite_eq_right hz2]; split_ifs <;> first | rfl | omega
    by_cases hn1 : 1 ≤ n <;> by_cases hs2 : s = 2
    · subst hs2; simp [hn1, show 0 < n by omega, show 0 < z ↔ 1 ≤ z by omega, hAz]
    · by_cases hsge : 2 ≤ s
      · have hsne : s - 2 ≠ 0 := by omega
        simp [hn1, hs2, hsge, hsne]
      · simp [hn1, hs2, hsge]
    · simp [hn1, show ¬ (0 < n) by omega]
    · simp [hn1, hs2, show ¬ (0 < n) by omega]
  rw [hRHS]
  by_cases hs2 : s = 2
  · subst hs2
    by_cases hn3 : 3 ≤ n
    · by_cases hz2 : z = 2
      · subst hz2
        have hb : ∑ z' ∈ Finset.Icc 2 n, bZerosCard (n - 1) z' = bCard (n - 1) := by
          have h1 : ∑ z' ∈ Finset.Icc 2 n, bZerosCard (n - 1) z' =
              ∑ z' ∈ Finset.Icc 2 (n - 1), bZerosCard (n - 1) z' := by
            symm
            refine Finset.sum_subset (fun z' hz' ↦ by
              simp only [Finset.mem_Icc] at hz' ⊢; omega) (fun z' hz1 hz2' ↦ ?_)
            simp only [Finset.mem_Icc] at hz1 hz2'
            exact bZerosCard_eq_zero_of_not_mem (fun hc ↦ hz2' ⟨by omega, by omega⟩)
          have h2 : ∑ z' ∈ Finset.Icc 2 (n - 1), bZerosCard (n - 1) z' = bCard (n - 1) := by
            rw [bCard_eq_sum_bZerosCard]
            refine Finset.sum_subset (fun z' hz' ↦ by
              simp only [Finset.mem_Icc, Finset.mem_range] at hz' ⊢; omega) (fun z' hz1 hz2' ↦ ?_)
            simp only [Finset.mem_range, Finset.mem_Icc] at hz1 hz2'
            exact bZerosCard_eq_zero_of_not_mem (fun hc ↦ hz2' ⟨by omega, by omega⟩)
          exact h1.trans h2
        have hbQ : ∑ z' ∈ Finset.Icc 2 n, (bZerosCard (n - 1) z' : ℚ) = (bCard (n - 1) : ℚ) := by
          exact_mod_cast hb
        have h0 : bZerosCard (n - 1) 1 = 0 := bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega)
        simp [hn3, show 1 ≤ n by omega, hbQ, h0]
      · by_cases hzgt : 3 ≤ z
        · have hdiff : (∑ z' ∈ Finset.Icc z n, (bZerosCard (n - 1) z' : ℚ)) -
              ∑ z' ∈ Finset.Icc (z - 1) n, (bZerosCard (n - 1) z' : ℚ) =
              -(bZerosCard (n - 1) (z - 1) : ℚ) := by
            by_cases hzn : z - 1 ≤ n
            · have hIcc : Finset.Icc (z - 1) n = insert (z - 1) (Finset.Icc z n) := by
                ext z'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : z - 1 ∉ Finset.Icc z n := fun hc ↦ by
                rw [Finset.mem_Icc] at hc; omega
              rw [hIcc, Finset.sum_insert hnot]
              ring
            · have he1 : Finset.Icc z n = ∅ := Finset.Icc_eq_empty (by omega)
              have he2 : Finset.Icc (z - 1) n = ∅ := Finset.Icc_eq_empty (by omega)
              rw [he1, he2, Finset.sum_empty, sub_self,
                bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero, neg_zero]
          simp [hn3, hz2, show 2 ≤ z by omega, show 2 ≤ z - 1 by omega,
            show 0 < z by omega, show 1 ≤ n by omega, show 1 ≤ z by omega, hdiff]
        · have hlt : z < 2 := by omega
          have hbz : bZerosCard (n - 1) (z - 1) = 0 :=
            bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega)
          simp [hn3, hbz, show ¬ (2 ≤ z) by omega, show ¬ (2 ≤ z - 1) by omega,
            show z ≠ 2 by omega]
    · have hb0 : bCard (n - 1) = 0 := by
        rw [bCard_eq_sum_bZerosCard]
        exact Finset.sum_eq_zero fun z' _ ↦ bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega)
      have hbz0 : bZerosCard (n - 1) (z - 1) = 0 :=
        bZerosCard_eq_zero_of_not_mem (fun hc ↦ by omega)
      simp [hn3, hb0, hbz0]
  · simp [hs2]

private theorem term4Series_eq :
    (1 - X * C Polynomial.X) * term4Series =
      X ^ 2 * C (Polynomial.C Polynomial.X) * C Polynomial.X * gfB010_102 := by
  set t : (Polynomial (Polynomial ℚ))⟦X⟧ := X
  set u : (Polynomial (Polynomial ℚ))⟦X⟧ := C (Polynomial.C Polynomial.X)
  set v : (Polynomial (Polynomial ℚ))⟦X⟧ := C Polynomial.X
  apply c3_ext
  intro n z s
  rw [c3_one_sub_tv_mul, c3_term4Series, c3_term4Series]
  have hRHS : c3 (t ^ 2 * u * v * gfB010_102) n z s =
      if 2 ≤ n ∧ 1 ≤ z ∧ 1 ≤ s then (bCardTriple (n - 2) (z - 1) (s - 1) : ℚ) else 0 := by
    have hexp : t ^ 2 * u * v * gfB010_102 = t ^ 2 * (u * (v * gfB010_102)) := by ring
    rw [hexp, c3_t_pow_mul, c3_u_mul, c3_v_mul, c3_gfB010_102]
    by_cases hn2 : 2 ≤ n <;> by_cases hz1 : 1 ≤ z <;> by_cases hs1 : 1 ≤ s <;>
      simp [hn2, hz1, hs1, show 0 < z ↔ 1 ≤ z by omega, show 0 < s ↔ 1 ≤ s by omega]
  rw [hRHS]
  by_cases h : 3 ≤ n ∧ 2 ≤ z ∧ 2 ≤ s
  · obtain ⟨hn, hz, hs⟩ := h
    by_cases hn3 : n = 3
    · subst hn3
      have h0 : ∑ k ∈ Finset.Icc 1 3, (bCardTriple (3 - k - 1) (z - 1) (s - k) : ℚ) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
      have h1 : bCardTriple 1 (z - 1) (s - 1) = 0 :=
        bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)
      simp [hz, hs, h0, h1, show ¬ (3 ≤ (2 : ℕ)) by omega]
    · have hn4 : 4 ≤ n := by omega
      by_cases hs2 : s = 2
      · subst hs2
        have hs0 : ∑ k ∈ Finset.Icc 1 n, (bCardTriple (n - k - 1) (z - 1) (2 - k) : ℚ) = 0 :=
          Finset.sum_eq_zero fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
        have hs1 : bCardTriple (n - 2) (z - 1) 1 = 0 :=
          bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)
        simp [hn, hz, hs0, hs1, show ¬ (2 ≤ (1 : ℕ)) by omega]
      · have hs3 : 3 ≤ s := by omega
        have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hshift : ∑ k ∈ Finset.Icc 1 (n - 1),
              (bCardTriple (n - 1 - k - 1) (z - 1) (s - 1 - k) : ℚ) =
            ∑ j ∈ Finset.Icc 2 n, (bCardTriple (n - j - 1) (z - 1) (s - j) : ℚ) := by
          refine Finset.sum_bij (fun k _ ↦ k + 1)
            (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
            (fun _ _ _ _ h ↦ by omega)
            (fun j hj ↦ by rw [Finset.mem_Icc] at hj
                           exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun k hk ↦ by
              rw [Finset.mem_Icc] at hk
              rw [show n - 1 - k - 1 = n - (k + 1) - 1 by omega,
                show s - 1 - k = s - (k + 1) by omega])
        have hdiff : (∑ k ∈ Finset.Icc 1 n, (bCardTriple (n - k - 1) (z - 1) (s - k) : ℚ)) -
            ∑ k ∈ Finset.Icc 1 (n - 1),
              (bCardTriple (n - 1 - k - 1) (z - 1) (s - 1 - k) : ℚ) =
            (bCardTriple (n - 2) (z - 1) (s - 1) : ℚ) := by
          rw [hIcc, Finset.sum_insert (by simp), hshift, add_sub_cancel_right,
            show n - 1 - 1 = n - 2 by omega]
        simp [hn, hz, hs, show 0 < n by omega, show 0 < s by omega, show 3 ≤ n - 1 by omega,
          show 2 ≤ s - 1 by omega, show 2 ≤ n by omega, show 1 ≤ z by omega, show 1 ≤ s by omega,
          hdiff]
  · have hb0 : bCardTriple (n - 2) (z - 1) (s - 1) = 0 :=
      bCardTriple_eq_zero_of_not_mem (fun hc ↦ h ⟨by omega, by omega, by omega⟩)
    have hprev : ¬ (0 < n ∧ 0 < s ∧ 3 ≤ n - 1 ∧ 2 ≤ z ∧ 2 ≤ s - 1) := by
      intro hc; exact h ⟨by omega, hc.2.2.2.1, by omega⟩
    split_ifs <;> simp_all

private theorem term5Series_eq :
    (1 - X) * (1 - C Polynomial.X) * term5Series =
      X ^ 2 * C (Polynomial.C Polynomial.X) *
        ((C Polynomial.X) ^ 3 * PowerSeries.map Polynomial.C gfBu1010_102 -
          C Polynomial.X * gfB010_102) := by
  set t : (Polynomial (Polynomial ℚ))⟦X⟧ := X
  set u : (Polynomial (Polynomial ℚ))⟦X⟧ := C (Polynomial.C Polynomial.X)
  set v : (Polynomial (Polynomial ℚ))⟦X⟧ := C Polynomial.X
  set Bu1_lift := PowerSeries.map Polynomial.C gfBu1010_102
  set S5 : (Polynomial (Polynomial ℚ))⟦X⟧ :=
    mk3 fun n z s ↦
      if 3 ≤ n ∧ 2 ≤ z ∧ 3 ≤ s then
        ∑ s' ∈ Finset.Icc s (n + 1), (bCardTriple (n - 2) (z - 1) s' : ℚ)
      else 0
  have hS5_supp : ∀ n z s : ℕ, n < z ∨ n + 1 < s →
      (if 3 ≤ n ∧ 2 ≤ z ∧ 3 ≤ s then
        ∑ s' ∈ Finset.Icc s (n + 1), (bCardTriple (n - 2) (z - 1) s' : ℚ)
      else 0) = 0 := fun n z s h ↦ by
    split_ifs with hb
    · refine Finset.sum_eq_zero fun s' hs' ↦ ?_
      rw [Finset.mem_Icc] at hs'
      rcases h with hnz | hns
      · rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
      · omega
    · rfl
  have hS5 : (1 - t) * term5Series = S5 := by
    apply c3_ext
    intro n z s
    rw [c3_one_sub_t_mul, c3_term5Series, c3_term5Series, c3_mk3 hS5_supp]
    by_cases h : 3 ≤ n ∧ 2 ≤ z ∧ 3 ≤ s
    · obtain ⟨hn, hz, hs⟩ := h
      by_cases hn3 : n = 3
      · subst hn3
        have h0 : ∑ n' ∈ Finset.Icc 0 1, ∑ s' ∈ Finset.Icc s 4,
            (bCardTriple n' (z - 1) s' : ℚ) = 0 :=
          Finset.sum_eq_zero fun n' hn' ↦ Finset.sum_eq_zero fun s' _ ↦ by
            rw [Finset.mem_Icc] at hn'
            rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
        have h1 : ∑ s' ∈ Finset.Icc s 4, (bCardTriple 1 (z - 1) s' : ℚ) = 0 :=
          Finset.sum_eq_zero fun s' _ ↦ by
            rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
        simp [hz, hs, h0, h1, show ¬ (3 ≤ (2 : ℕ)) by omega]
      · have hn4 : 4 ≤ n := by omega
        have hIcc : Finset.Icc 0 (n - 2) = insert (n - 2) (Finset.Icc 0 (n - 3)) := by
          ext n'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hext : ∑ n' ∈ Finset.Icc 0 (n - 3), ∑ s' ∈ Finset.Icc s n,
              (bCardTriple n' (z - 1) s' : ℚ) =
            ∑ n' ∈ Finset.Icc 0 (n - 3), ∑ s' ∈ Finset.Icc s (n + 1),
              (bCardTriple n' (z - 1) s' : ℚ) := by
          refine Finset.sum_congr rfl fun n' hn' ↦ ?_
          rw [Finset.mem_Icc] at hn'
          refine Finset.sum_subset (fun s' hs' ↦ by
            simp only [Finset.mem_Icc] at hs' ⊢; omega) (fun s' hs1 hs2 ↦ ?_)
          simp only [Finset.mem_Icc, not_and, not_le] at hs1 hs2
          rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
        have hnot : n - 2 ∉ Finset.Icc 0 (n - 3) := fun hc ↦ by
          rw [Finset.mem_Icc] at hc; omega
        have hdiff : (∑ n' ∈ Finset.Icc 0 (n - 2), ∑ s' ∈ Finset.Icc s (n + 1),
              (bCardTriple n' (z - 1) s' : ℚ)) -
            (∑ n' ∈ Finset.Icc 0 (n - 1 - 2), ∑ s' ∈ Finset.Icc s (n - 1 + 1),
              (bCardTriple n' (z - 1) s' : ℚ)) =
            ∑ s' ∈ Finset.Icc s (n + 1), (bCardTriple (n - 2) (z - 1) s' : ℚ) := by
          rw [show n - 1 - 2 = n - 3 by omega, show n - 1 + 1 = n by omega, hext, hIcc,
            Finset.sum_insert hnot, add_sub_cancel_right]
        simp [hn, hz, hs, show 0 < n by omega, show 3 ≤ n - 1 by omega, hdiff]
    · have hprev : ¬ (0 < n ∧ 3 ≤ n - 1 ∧ 2 ≤ z ∧ 3 ≤ s) := fun hc ↦
        h ⟨by omega, hc.2.2.1, hc.2.2.2⟩
      split_ifs <;> simp_all
  have hS5_eq : (1 - v) * S5 = t ^ 2 * u * (v ^ 3 * Bu1_lift - v * gfB010_102) := by
    apply c3_ext
    intro n z s
    rw [c3_one_sub_v_mul, c3_mk3 hS5_supp, c3_mk3 hS5_supp]
    have hRHS : c3 (t ^ 2 * u * (v ^ 3 * Bu1_lift - v * gfB010_102)) n z s =
        if 2 ≤ n ∧ 1 ≤ z then
          (if s = 3 then (bZerosCard (n - 2) (z - 1) : ℚ) else 0) -
            (if 1 ≤ s then (bCardTriple (n - 2) (z - 1) (s - 1) : ℚ) else 0)
        else 0 := by
      have hexp : t ^ 2 * u * (v ^ 3 * Bu1_lift - v * gfB010_102) =
          t ^ 2 * (u * (v ^ 3 * Bu1_lift)) - t ^ 2 * (u * (v * gfB010_102)) := by
        ring
      rw [hexp, c3_sub, c3_t_pow_mul, c3_u_mul, c3_v_pow_mul,
        c3_t_pow_mul, c3_u_mul, c3_v_mul, c3_map_C, coeff_coeff_gfBu1010_102, c3_gfB010_102]
      have hA : (if 3 ≤ s then if s - 3 = 0 then (bZerosCard (n - 2) (z - 1) : ℚ) else 0 else 0) =
          if s = 3 then (bZerosCard (n - 2) (z - 1) : ℚ) else 0 := by
        by_cases hs3 : s = 3
        · subst hs3; simp
        · rw [ite_eq_right hs3]; split_ifs <;> first | rfl | omega
      by_cases hn2 : 2 ≤ n <;> by_cases hz1 : 1 ≤ z
      · simp [hn2, hz1, show 0 < z by omega, hA, show 0 < s ↔ 1 ≤ s by omega]
      · simp [hn2, hz1, show ¬ (0 < z) by omega]
      · simp [hn2]
      · simp [hn2]
    rw [hRHS]
    by_cases hnz : 3 ≤ n ∧ 2 ≤ z
    · obtain ⟨hn, hz⟩ := hnz
      by_cases hs3 : s = 3
      · subst hs3
        have hsum : (∑ s' ∈ Finset.Icc 3 (n + 1), (bCardTriple (n - 2) (z - 1) s' : ℚ)) =
            (bZerosCard (n - 2) (z - 1) : ℚ) - (bCardTriple (n - 2) (z - 1) 2 : ℚ) := by
          have hz_eq := congrArg (Nat.cast : ℕ → ℚ)
            (bZerosCard_eq_sum_bCardTriple_Icc (n - 2) (z - 1))
          push_cast at hz_eq
          have hIcc : Finset.Icc 0 (n - 2 + 1) =
              insert 0 (insert 1 (insert 2 (Finset.Icc 3 (n - 2 + 1)))) := by
            ext s'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have h0 : bCardTriple (n - 2) (z - 1) 0 = 0 :=
            bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)
          have h1 : bCardTriple (n - 2) (z - 1) 1 = 0 :=
            bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)
          have hext : ∑ s' ∈ Finset.Icc 3 (n - 2 + 1), (bCardTriple (n - 2) (z - 1) s' : ℚ) =
              ∑ s' ∈ Finset.Icc 3 (n + 1), (bCardTriple (n - 2) (z - 1) s' : ℚ) := by
            refine Finset.sum_subset (fun s' hs' ↦ by
              simp only [Finset.mem_Icc] at hs' ⊢; omega) (fun s' hs1 hs2 ↦ ?_)
            simp only [Finset.mem_Icc, not_and, not_le] at hs1 hs2
            rw [bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero]
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
            Finset.sum_insert (by simp), h0, h1, Nat.cast_zero, zero_add, zero_add, hext] at hz_eq
          linarith
        simp [hn, hz, show 2 ≤ n by omega, show 1 ≤ z by omega, hsum]
      · by_cases hs4 : 4 ≤ s
        · have hdiff : (∑ s' ∈ Finset.Icc s (n + 1), (bCardTriple (n - 2) (z - 1) s' : ℚ)) -
              ∑ s' ∈ Finset.Icc (s - 1) (n + 1), (bCardTriple (n - 2) (z - 1) s' : ℚ) =
              -(bCardTriple (n - 2) (z - 1) (s - 1) : ℚ) := by
            by_cases hsn : s - 1 ≤ n + 1
            · have hIcc : Finset.Icc (s - 1) (n + 1) =
                  insert (s - 1) (Finset.Icc s (n + 1)) := by
                ext s'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              have hnot : s - 1 ∉ Finset.Icc s (n + 1) := fun hc ↦ by
                rw [Finset.mem_Icc] at hc; omega
              rw [hIcc, Finset.sum_insert hnot]
              ring
            · have he1 : Finset.Icc s (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
              have he2 : Finset.Icc (s - 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
              rw [he1, he2, Finset.sum_empty, sub_self,
                bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega), Nat.cast_zero, neg_zero]
          simp [hn, hz, hs3, show 3 ≤ s by omega, show 3 ≤ s - 1 by omega,
            show 0 < s by omega, show 2 ≤ n by omega, show 1 ≤ z by omega, show 1 ≤ s by omega,
            hdiff]
        · have hslt : s < 3 := by omega
          have hb0 : bCardTriple (n - 2) (z - 1) (s - 1) = 0 :=
            bCardTriple_eq_zero_of_not_mem (fun hc ↦ by omega)
          simp [hn, hz, hs3, hb0, show ¬ (3 ≤ s) by omega, show ¬ (3 ≤ s - 1) by omega]
    · have hbz0 : bZerosCard (n - 2) (z - 1) = 0 :=
        bZerosCard_eq_zero_of_not_mem (fun hc ↦ hnz ⟨by omega, by omega⟩)
      have hb0 : bCardTriple (n - 2) (z - 1) (s - 1) = 0 :=
        bCardTriple_eq_zero_of_not_mem (fun hc ↦ hnz ⟨by omega, by omega⟩)
      have hnz' : ¬ (3 ≤ n ∧ 2 ≤ z ∧ 3 ≤ s) := fun hc ↦ hnz ⟨hc.1, hc.2.1⟩
      have hnz'' : ¬ (3 ≤ n ∧ 2 ≤ z ∧ 3 ≤ s - 1) := fun hc ↦ hnz ⟨hc.1, hc.2.1⟩
      simp [hnz', hnz'', hbz0, hb0]
  rw [mul_comm (1 - t) (1 - v), mul_assoc, hS5, hS5_eq]

/-- Cleared kernel functional equation `\eqref{eqBKernel1}` (`main.tex:508`) in
`(Polynomial (Polynomial ℚ))⟦X⟧`. -/
theorem gfB010_102_cleared_eq :
    let t : (Polynomial (Polynomial ℚ))⟦X⟧ := X
    let u : (Polynomial (Polynomial ℚ))⟦X⟧ := C (Polynomial.C Polynomial.X)
    let v : (Polynomial (Polynomial ℚ))⟦X⟧ := C Polynomial.X
    let K1Num := -(t ^ 3 * u * v ^ 2 + t ^ 2 * v ^ 2 - t ^ 2 * u - t ^ 2 * v -
      t * u * v - t * v ^ 2 + t * u + t + v - 1)
    let K2Num := t * u * v ^ 2 * (-t * u * v + t + v - 1)
    (1 - u) * (1 - t * u) * K1Num * gfB010_102 =
      (1 - t * v) * (1 - t * u) * K2Num * PowerSeries.map Polynomial.C gfBu1010_102 +
        (1 - t) * (1 - v) * (1 - t * v) * (1 - t * u) * t * u ^ 2 * v ^ 2 *
          PowerSeries.map Polynomial.C (PowerSeries.map Polynomial.C gfB11010_102) +
        (1 - t) * (1 - u) * (1 - v) * t ^ 3 * u ^ 2 * v ^ 2 := by
  intro t u v K1Num K2Num
  set B11_lift := PowerSeries.map Polynomial.C (PowerSeries.map Polynomial.C gfB11010_102)
  set Bu1_lift := PowerSeries.map Polynomial.C gfBu1010_102
  have hB := gfB010_102_eq_sum_terms
  have h1 : term1Series = t * u * gfB010_102 := term1Series_eq
  have h2 : (1 - t * u) * (1 - t * v) * term2Series = t ^ 3 * u ^ 2 * v ^ 2 := term2Series_eq
  have h3 : (1 - u) * term3Series = t * v ^ 2 * (u ^ 2 * B11_lift - u * Bu1_lift) :=
    term3Series_eq
  have h4 : (1 - t * v) * term4Series = t ^ 2 * u * v * gfB010_102 := term4Series_eq
  have h5 : (1 - t) * (1 - v) * term5Series = t ^ 2 * u * (v ^ 3 * Bu1_lift - v * gfB010_102) :=
    term5Series_eq
  have hcomb : (1 - t) * (1 - u) * (1 - v) * (1 - t * u) * (1 - t * v) * gfB010_102 =
      (1 - t) * (1 - u) * (1 - v) * (1 - t * u) * (1 - t * v) * (t * u * gfB010_102) +
        (1 - t) * (1 - u) * (1 - v) * (t ^ 3 * u ^ 2 * v ^ 2) +
        (1 - t) * (1 - v) * (1 - t * u) * (1 - t * v) *
          (t * v ^ 2 * (u ^ 2 * B11_lift - u * Bu1_lift)) +
        (1 - t) * (1 - u) * (1 - v) * (1 - t * u) * (t ^ 2 * u * v * gfB010_102) +
        (1 - u) * (1 - t * u) * (1 - t * v) *
          (t ^ 2 * u * (v ^ 3 * Bu1_lift - v * gfB010_102)) := by
    calc
      (1 - t) * (1 - u) * (1 - v) * (1 - t * u) * (1 - t * v) * gfB010_102
        = (1 - t) * (1 - u) * (1 - v) * (1 - t * u) * (1 - t * v) * term1Series +
            (1 - t) * (1 - u) * (1 - v) * ((1 - t * u) * (1 - t * v) * term2Series) +
            (1 - t) * (1 - v) * (1 - t * u) * (1 - t * v) * ((1 - u) * term3Series) +
            (1 - t) * (1 - u) * (1 - v) * (1 - t * u) * ((1 - t * v) * term4Series) +
            (1 - u) * (1 - t * u) * (1 - t * v) * ((1 - t) * (1 - v) * term5Series) := by
          rw [hB]; ring
      _ = _ := by rw [h1, h2, h3, h4, h5]
  calc
    (1 - u) * (1 - t * u) * K1Num * gfB010_102
      = (1 - t) * (1 - u) * (1 - v) * (1 - t * u) * (1 - t * v) * gfB010_102 -
          ((1 - t) * (1 - u) * (1 - v) * (1 - t * u) * (1 - t * v) * (t * u * gfB010_102) +
            (1 - t) * (1 - u) * (1 - v) * (1 - t * u) * (t ^ 2 * u * v * gfB010_102) -
            (1 - u) * (1 - t * u) * (1 - t * v) * (t ^ 2 * u * v * gfB010_102)) := by
        dsimp only [K1Num]; ring
    _ = (1 - t * v) * (1 - t * u) * K2Num * Bu1_lift +
          (1 - t) * (1 - v) * (1 - t * v) * (1 - t * u) * t * u ^ 2 * v ^ 2 * B11_lift +
          (1 - t) * (1 - u) * (1 - v) * t ^ 3 * u ^ 2 * v ^ 2 := by
        rw [hcomb]; dsimp only [K2Num]; ring

private theorem eval_v_C_C_X (V : (Polynomial ℚ)⟦X⟧) :
    evalPolySeries V (C (Polynomial.C (Polynomial.X : Polynomial ℚ))) = C Polynomial.X := by
  rw [← PowerSeries.map_C (f := Polynomial.C) (r := (Polynomial.X : Polynomial ℚ)),
    evalPolySeries_C_coeff_eq]

/-- Kernel-method elimination for `B(t, 1, 1)` (`main.tex:526`):
`(1 - t U(t))(1 - t V(t, U(t))) B(t, 1, 1) = -t^2 (1 - U(t))`. -/
theorem gfB11010_102_kernel_eq :
    (1 - X * kernelU010_102) * (1 - X * evalPolySeries kernelU010_102 kernelV010_102) *
      gfB11010_102 = -X ^ 2 * (1 - kernelU010_102) := by
  have hevV := congrArg (evalPolySeries kernelV010_102) gfB010_102_cleared_eq
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, evalPolySeries_X,
    evalPolySeries_C_coeff_eq] at hevV
  simp only [eval_v_C_C_X] at hevV
  simp only [evalPolySeries_C, Polynomial.aeval_X] at hevV
  set V := kernelV010_102
  set uP : (Polynomial ℚ)⟦X⟧ := C Polynomial.X
  have hK1 : -(X ^ 3 * uP * V ^ 2 + X ^ 2 * V ^ 2 - X ^ 2 * uP - X ^ 2 * V -
      X * uP * V - X * V ^ 2 + X * uP + X + V - 1) = 0 := by
    have hV0 := kernelV010_102_eq_zero
    change (X ^ 3 * uP + X ^ 2 - X) * V ^ 2 + (-X ^ 2 - X * uP + 1) * V +
      (-X ^ 2 * uP + X * uP + X - 1) = 0 at hV0
    linear_combination -hV0
  rw [hK1, mul_zero, zero_mul] at hevV
  have huP : evalPolySeries kernelU010_102 uP = kernelU010_102 := by
    dsimp [uP]; rw [evalPolySeries_C, Polynomial.aeval_X]
  have hevU := congrArg (evalPolySeries kernelU010_102) hevV.symm
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_one, map_zero, evalPolySeries_X,
    evalPolySeries_C_coeff_eq, huP] at hevU
  set U := kernelU010_102
  set V1 := evalPolySeries kernelU010_102 kernelV010_102
  have hK2 : -X * U * V1 + X + V1 - 1 = 0 := by
    have hUV := kernelV_eval_kernelU_mul
    change V1 * (1 - X * U) = 1 - X at hUV
    linear_combination hUV
  have hprod : ((1 - X) * (1 - V1) * X * U ^ 2 * V1 ^ 2) *
      ((1 - X * U) * (1 - X * V1) * gfB11010_102 + X ^ 2 * (1 - U)) = 0 := by
    calc
      ((1 - X) * (1 - V1) * X * U ^ 2 * V1 ^ 2) *
          ((1 - X * U) * (1 - X * V1) * gfB11010_102 + X ^ 2 * (1 - U))
          = (1 - X * V1) * (1 - X * U) * (X * U * V1 ^ 2 * (-X * U * V1 + X + V1 - 1)) *
              evalPolySeries U gfBu1010_102 +
            (1 - X) * (1 - V1) * (1 - X * V1) * (1 - X * U) * X * U ^ 2 * V1 ^ 2 *
              gfB11010_102 +
            (1 - X) * (1 - U) * (1 - V1) * X ^ 3 * U ^ 2 * V1 ^ 2 -
            (1 - X * V1) * (1 - X * U) * (X * U * V1 ^ 2 * (-X * U * V1 + X + V1 - 1)) *
              evalPolySeries U gfBu1010_102 := by ring
      _ = 0 := by
        rw [hevU]
        simp only [hK2, mul_zero, zero_mul, sub_zero]
  have h1X_ne : (1 - X : ℚ⟦X⟧) ≠ 0 := by
    intro h0; have hc := congrArg constantCoeff h0; simp at hc
  have hX_ne : (X : ℚ⟦X⟧) ≠ 0 := by
    intro h0; have hc := congrArg (coeff 1) h0; simp at hc
  have hU_ne : U ≠ 0 := by
    intro h0; have hc := congrArg constantCoeff h0
    simp [U, constantCoeff_kernelU010_102] at hc
  have hV1_ne : V1 ≠ 0 := by
    intro h0
    have hUV := kernelV_eval_kernelU_mul
    change V1 * (1 - X * U) = 1 - X at hUV
    rw [h0, zero_mul] at hUV
    exact h1X_ne hUV.symm
  have h1U_ne : (1 - U : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have h1 : U = 1 := (sub_eq_zero.mp h0).symm
    have hc := kernelU010_102_eq_zero
    change X ^ 2 * U ^ 3 - 2 * X * U ^ 2 + (-X ^ 3 + 2 * X ^ 2 + 1) * U - X ^ 2 + X - 1 = 0 at hc
    rw [h1, show X ^ 2 * (1 : ℚ⟦X⟧) ^ 3 - 2 * X * 1 ^ 2 +
        (-X ^ 3 + 2 * X ^ 2 + 1) * 1 - X ^ 2 + X - 1 = -X ^ 3 + 2 * X ^ 2 - X by ring] at hc
    have hc1 := congrArg (coeff 1) hc
    rw [LinearMap.map_sub, LinearMap.map_add, LinearMap.map_neg, show (2 : ℚ⟦X⟧) = C 2 from rfl,
      coeff_C_mul, coeff_X_pow, coeff_X_pow, coeff_X] at hc1
    norm_num at hc1
  have h1V1_ne : (1 - V1 : ℚ⟦X⟧) ≠ 0 := by
    intro h0
    have hmul : (1 - V1) * (1 - X * U) = X * (1 - U) := by
      have hUV := kernelV_eval_kernelU_mul
      change V1 * (1 - X * U) = 1 - X at hUV
      linear_combination -hUV
    rw [h0, zero_mul] at hmul
    rcases mul_eq_zero.mp hmul.symm with hX0 | h1U0
    · exact hX_ne hX0
    · exact h1U_ne h1U0
  have hfac_ne : (1 - X) * (1 - V1) * X * U ^ 2 * V1 ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1X_ne h1V1_ne) hX_ne)
      (pow_ne_zero 2 hU_ne)) (pow_ne_zero 2 hV1_ne)
  rw [neg_mul]
  exact eq_neg_iff_add_eq_zero.mpr ((mul_eq_zero.mp hprod).resolve_left hfac_ne)

/-- **Theorem 11 (`thmGF010_102`, `main.tex:454-459`)**: The generating function `F(t)` of
`I(010, 102)` is annihilated by `polyF010_102`, is algebraic over `ℚ(t)` inside `ℚ⸨t⸩`, and has
minimal polynomial equal to the monic normalization of `polyF010_102`:
`(t^5 - 3t^4 + 4t^3 - 3t^2 + t) F(t)^3 + (4t^4 - 8t^3 + 6t^2 - 2t) F(t)^2 +`
`(-t^4 + 8t^3 - 11t^2 + 6t - 1) F(t) - 2t^3 + 5t^2 - 4t + 1 = 0`. -/
theorem thmGF010_102 :
    Polynomial.aeval gfF010_102 polyF010_102 = 0 ∧
      IsAlgebraic (RatFunc ℚ) (gfF010_102 : ℚ⸨X⸩) ∧
      minpoly (RatFunc ℚ) (gfF010_102 : ℚ⸨X⸩) =
        polyF010_102.map (algebraMap ℚ[X] (RatFunc ℚ)) *
          Polynomial.C (polyF010_102.map (algebraMap ℚ[X] (RatFunc ℚ))).leadingCoeff⁻¹ := by
  have hB : Polynomial.aeval gfB11010_102 polyB010_102 = 0 :=
    elim_B010_102 gfB11010_102_kernel_eq
  have hF : Polynomial.aeval gfF010_102 polyF010_102 = 0 :=
    elim_F010_102 one_sub_X_mul_gfB11010_102 hB
  exact ⟨hF, isAlgebraic_and_minpoly_of_polyF010_102 hF⟩

end Theorem11

end Papers.arxiv_2411_05726
