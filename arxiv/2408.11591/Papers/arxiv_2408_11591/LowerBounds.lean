module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matt Bowen, "Exponential bounds for
   monochromatic sums equal to products", arXiv:2408.11591, https://arxiv.org/abs/2408.11591.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11591.Defs

import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Multiplicative Schur Numbers and Sum-Equals-Product Lower Bounds for `arXiv:2408.11591`

This module formalizes the multiplicative Schur threshold $S_\times(r)$, the prime-factorization
multiplicity lower bound $S_\times(r) \ge 2^{S_+(r) - 1} \ge 2^{2^r}$, the resulting lower bounds
for monochromatic sum-equals-product configurations, the $r = 2$ counterexample under unrestricted
unit factors $x, y \ge 1$, and the color-isolation lower bound for all $r \ge 5$ in Matt Bowen's
paper *Exponential bounds for monochromatic sums equal to products* (`arXiv:2408.11591v1`). All
results are proved unconditionally under standard Lean axioms.

1. **Finiteness, threshold characterization, and small values of $S_\times(r)$**:
   Pulling back colorings along $k \mapsto 2^k$ gives `isMulSchurRamsey_two_pow_schurNumber`,
   attainment and least-element APIs for `mulSchurNumber`, and `S_\times(0) = 2`, $S_\times(1) = 4$.
2. **Prime-factorization multiplicity lower bound**:
   Pulling back an additive Schur-free coloring of $\{1, \dots, S_+(r) - 1\}$ along
   `ArithmeticFunction.cardFactors` ($\Omega(n)$) proves $2^{S_+(r) - 1} < S_\times(r)$ for
   $r \ge 1$, $2^{S_+(r) - 1} \le S_\times(r)$ for all $r$, $2^{2^r} < S_\times(r)$ for $r \ge 2$,
   and $2^{2^r} \le S_\times(r)$ for all $r$.
3. **Sum-equals-product lower bounds, unrestricted $r = 2$ counterexample, and repair**:
   `IsSumEqProdRamsey.isMulSchurRamsey` yields $S_\times(r) \le N$ (`1 ≤ r`) and $2^{2^r} < N$
   (`2 ≤ r`); under unrestricted factors $x, y \ge 1$, `sumEqProdUnrestrictedRamsey 2 = 10` refutes
   $2^{2^2} < H_{\mathrm{unr}}(2)$, while isolating `1` in its own color restores $2^{2^r} < N$ for
   all $r \ge 5$ (`two_pow_two_pow_lt_of_isSumEqProdUnrestrictedRamsey`).

## Main declarations

- `Papers.arxiv_2408_11591.isMulSchurRamsey_two_pow_schurNumber`,
  `Papers.arxiv_2408_11591.isMulSchurRamsey_mulSchurNumber`,
  `Papers.arxiv_2408_11591.isLeast_mulSchurNumber`,
  `Papers.arxiv_2408_11591.mulSchurNumber_le_iff`,
  `Papers.arxiv_2408_11591.mulSchurNumber_zero`,
  `Papers.arxiv_2408_11591.mulSchurNumber_one`.
- `Papers.arxiv_2408_11591.two_pow_schurNumber_sub_one_lt_mulSchurNumber`,
  `Papers.arxiv_2408_11591.two_pow_schurNumber_sub_one_le_mulSchurNumber`,
  `Papers.arxiv_2408_11591.two_pow_two_pow_lt_mulSchurNumber`,
  `Papers.arxiv_2408_11591.two_pow_two_pow_le_mulSchurNumber`.
- `Papers.arxiv_2408_11591.IsSumEqProdRamsey.isMulSchurRamsey`,
  `Papers.arxiv_2408_11591.mulSchurNumber_le_of_isSumEqProdRamsey`,
  `Papers.arxiv_2408_11591.two_pow_two_pow_lt_of_isSumEqProdRamsey`,
  `Papers.arxiv_2408_11591.sumEqProdRamsey_zero`,
  `Papers.arxiv_2408_11591.sumEqProdRamsey_one`.
- `Papers.arxiv_2408_11591.isSumEqProdUnrestrictedRamsey_ten_two`,
  `Papers.arxiv_2408_11591.not_isSumEqProdUnrestrictedRamsey_nine_two`,
  `Papers.arxiv_2408_11591.sumEqProdUnrestrictedRamsey_two`,
  `Papers.arxiv_2408_11591.not_two_pow_two_pow_lt_sumEqProdUnrestrictedRamsey_two`,
  `Papers.arxiv_2408_11591.not_mulSchurNumber_two_le_sumEqProdUnrestrictedRamsey_two`,
  `Papers.arxiv_2408_11591.IsSumEqProdUnrestrictedRamsey.isMulSchurRamsey_sub_one`,
  `Papers.arxiv_2408_11591.two_pow_two_pow_lt_of_isSumEqProdUnrestrictedRamsey`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.11591v1`):
- `main.tex:109–111` (`\label{thm: m}`, lower bound) and `main.tex:156`:
  `IsSumEqProdRamsey.isMulSchurRamsey`, `mulSchurNumber_le_of_isSumEqProdRamsey`,
  `two_pow_two_pow_lt_of_isSumEqProdRamsey`, `sumEqProdUnrestrictedRamsey_two`,
  `two_pow_two_pow_lt_of_isSumEqProdUnrestrictedRamsey`.
- `main.tex:158–166` (Lemma 2.2): `two_pow_schurNumber_sub_one_lt_mulSchurNumber`,
  `two_pow_schurNumber_sub_one_le_mulSchurNumber`, `two_pow_two_pow_lt_mulSchurNumber`,
  `two_pow_two_pow_le_mulSchurNumber`.
-/

public section

namespace Papers.arxiv_2408_11591

/-! ### 1. Finiteness, Threshold API, and Small Values of $S_\times(r)$ -/

/-- Power-of-two pullback from the additive Schur number: every `r`-coloring of
`{2, ..., 2 ^ Nat.schurNumber r}` contains a monochromatic `{x, y, x * y}`. -/
theorem isMulSchurRamsey_two_pow_schurNumber (r : ℕ) :
    IsMulSchurRamsey (2 ^ Nat.schurNumber r) r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Nat.schurNumber_zero, pow_one, isMulSchurRamsey_iff]
    exact fun c ↦ Fin.elim0 (c ⟨2, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)
  · have hr : 0 < r := Nat.pos_of_ne_zero hr0
    obtain ⟨_, hs⟩ := Nat.isSchurRamsey_iff.mp (Nat.isSchurRamsey_schurNumber r)
    rw [isMulSchurRamsey_iff]
    intro c
    let cAdd : ℕ → Fin r := fun k ↦
      if hk : 2 ^ k ∈ Finset.Icc 2 (2 ^ Nat.schurNumber r) then c ⟨2 ^ k, hk⟩ else ⟨0, hr⟩
    obtain ⟨a, b, z, ha, hb, hz, habz, hca, hcb⟩ := hs cAdd
    have mem_pow : ∀ {k : ℕ}, k ∈ Finset.Icc 1 (Nat.schurNumber r) →
        2 ^ k ∈ Finset.Icc 2 (2 ^ Nat.schurNumber r) := fun {k} hk ↦ by
      obtain ⟨hk1, hks⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr
        ⟨le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk1),
         Nat.pow_le_pow_right (by decide) hks⟩
    have hx := mem_pow ha; have hy := mem_pow hb; have hz2 := mem_pow hz
    have hmul : 2 ^ a * 2 ^ b = 2 ^ z := by rw [← pow_add, habz]
    have hxy : 2 ^ a * 2 ^ b ∈ Finset.Icc 2 (2 ^ Nat.schurNumber r) := hmul.symm ▸ hz2
    simp only [cAdd, hx, hy, hz2, ↓reduceDIte] at hca hcb
    refine ⟨c ⟨2 ^ b, hy⟩, 2 ^ a, 2 ^ b, hx, hy, hxy, hca, rfl, ?_⟩
    rw [show (⟨2 ^ a * 2 ^ b, hxy⟩ : Finset.Icc 2 (2 ^ Nat.schurNumber r)) = ⟨2 ^ z, hz2⟩ from
      Subtype.ext hmul]
    exact hcb.symm

/-- For every `r : ℕ`, there exists `N` such that `IsMulSchurRamsey N r` holds. -/
theorem exists_isMulSchurRamsey (r : ℕ) : ∃ N : ℕ, IsMulSchurRamsey N r :=
  ⟨2 ^ Nat.schurNumber r, isMulSchurRamsey_two_pow_schurNumber r⟩

/-- The multiplicative Schur number `mulSchurNumber r` satisfies `IsMulSchurRamsey`. -/
theorem isMulSchurRamsey_mulSchurNumber (r : ℕ) : IsMulSchurRamsey (mulSchurNumber r) r := by
  rw [mulSchurNumber_def]
  exact @Nat.sInf_mem {N : ℕ | IsMulSchurRamsey N r}
    ⟨2 ^ Nat.schurNumber r, isMulSchurRamsey_two_pow_schurNumber r⟩

/-- `mulSchurNumber r` is the least natural number `N` satisfying `IsMulSchurRamsey N r`. -/
theorem isLeast_mulSchurNumber (r : ℕ) :
    IsLeast {N : ℕ | IsMulSchurRamsey N r} (mulSchurNumber r) := by
  refine ⟨isMulSchurRamsey_mulSchurNumber r, fun N hN ↦ ?_⟩
  rw [mulSchurNumber_def]; exact Nat.sInf_le hN

/-- Threshold equivalence `mulSchurNumber r ≤ N ↔ IsMulSchurRamsey N r`. -/
@[simp, grind =]
theorem mulSchurNumber_le_iff {r N : ℕ} : mulSchurNumber r ≤ N ↔ IsMulSchurRamsey N r := by
  refine ⟨(isMulSchurRamsey_mulSchurNumber r).mono, fun hN ↦ ?_⟩
  rw [mulSchurNumber_def]; exact Nat.sInf_le hN

/-- Strict inequality `N < mulSchurNumber r` holds if and only if `¬ IsMulSchurRamsey N r`. -/
theorem lt_mulSchurNumber_iff {r N : ℕ} : N < mulSchurNumber r ↔ ¬ IsMulSchurRamsey N r := by
  rw [← not_le, mulSchurNumber_le_iff]

/-- Upper bound `S_×(r) ≤ 2 ^ S_+(r)` relating multiplicative and additive Schur numbers. -/
theorem mulSchurNumber_le_two_pow_schurNumber (r : ℕ) :
    mulSchurNumber r ≤ 2 ^ Nat.schurNumber r :=
  mulSchurNumber_le_iff.mpr (isMulSchurRamsey_two_pow_schurNumber r)

/-- Every multiplicative Schur number is at least `2`. -/
theorem two_le_mulSchurNumber (r : ℕ) : 2 ≤ mulSchurNumber r :=
  (isMulSchurRamsey_iff_nat.mp (isMulSchurRamsey_mulSchurNumber r)).1

/-- Exact value `mulSchurNumber 0 = 2`. -/
@[simp, grind =]
theorem mulSchurNumber_zero : mulSchurNumber 0 = 2 := by
  apply le_antisymm
  · have h := mulSchurNumber_le_two_pow_schurNumber 0
    rw [Nat.schurNumber_zero, pow_one] at h; exact h
  · exact two_le_mulSchurNumber 0

private lemma not_isMulSchurRamsey_three_one : ¬ IsMulSchurRamsey 3 1 := by
  rw [isMulSchurRamsey_iff]; intro h
  obtain ⟨_, x, y, hx, hy, hxy, -, -, -⟩ := h (fun _ ↦ 0)
  have hge4 : 4 ≤ x * y := Nat.mul_le_mul (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hy).1
  have hxy3 : x * y ≤ 3 := (Finset.mem_Icc.mp hxy).2
  omega

/-- Exact value `mulSchurNumber 1 = 4`. -/
@[simp, grind =]
theorem mulSchurNumber_one : mulSchurNumber 1 = 4 := by
  have hle := mulSchurNumber_le_two_pow_schurNumber 1
  rw [Nat.schurNumber_one] at hle
  have hgt : 3 < mulSchurNumber 1 := lt_mulSchurNumber_iff.mpr not_isMulSchurRamsey_three_one
  omega

/-! ### 2. Prime-Factorization Multiplicity Lower Bound for $S_\times(r)$ -/

private lemma two_pow_length_le_prod {L : List ℕ} (hL : ∀ p ∈ L, 2 ≤ p) :
    2 ^ L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (hL p List.mem_cons_self)
      (ih fun q hq ↦ hL q (List.mem_cons_of_mem p hq))

private lemma one_le_cardFactors {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ ArithmeticFunction.cardFactors n :=
  ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)

private lemma two_pow_cardFactors_le {n : ℕ} (hn : 1 ≤ n) :
    2 ^ ArithmeticFunction.cardFactors n ≤ n := by
  rw [ArithmeticFunction.cardFactors_apply]
  conv_rhs => rw [← Nat.prod_primeFactorsList (by omega : n ≠ 0)]
  exact two_pow_length_le_prod fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).two_le

private lemma cardFactors_mem_Icc_of_mem_Icc_two_pow {n m : ℕ}
    (hn : n ∈ Finset.Icc 2 (2 ^ m)) :
    ArithmeticFunction.cardFactors n ∈ Finset.Icc 1 m := by
  obtain ⟨hn2, hnm⟩ := Finset.mem_Icc.mp hn
  refine Finset.mem_Icc.mpr ⟨one_le_cardFactors hn2, ?_⟩
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (le_trans (two_pow_cardFactors_le (by omega)) hnm)

/-- Strict prime-factorization multiplicity lower bound: for every `r ≥ 1`,
`2 ^ (Nat.schurNumber r - 1) < mulSchurNumber r`. -/
theorem two_pow_schurNumber_sub_one_lt_mulSchurNumber {r : ℕ} (hr : 1 ≤ r) :
    2 ^ (Nat.schurNumber r - 1) < mulSchurNumber r := by
  have h3 : 3 ≤ 3 ^ r := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hr)
  have hs_ge2 : 2 ≤ Nat.schurNumber r := by
    have hs := Nat.three_pow_add_one_div_two_le_schurNumber r
    omega
  set m := Nat.schurNumber r - 1
  have hm_pos : 0 < m := by omega
  have hm_lt : m < Nat.schurNumber r := by omega
  have hnot_add : ¬ Nat.IsSchurRamsey m r := Nat.lt_schurNumber_iff.mp hm_lt
  rw [Nat.isSchurRamsey_iff] at hnot_add
  push Not at hnot_add
  obtain ⟨cPlus, hcPlus⟩ := hnot_add hm_pos
  rw [lt_mulSchurNumber_iff, isMulSchurRamsey_iff]
  rintro hMul
  let cMul : Finset.Icc 2 (2 ^ m) → Fin r := fun u ↦ cPlus (ArithmeticFunction.cardFactors u.1)
  obtain ⟨col, x, y, hx, hy, hxy, hcx, hcy, hcxy⟩ := hMul cMul
  have hx2 : 2 ≤ x := (Finset.mem_Icc.mp hx).1
  have hy2 : 2 ≤ y := (Finset.mem_Icc.mp hy).1
  have ha : ArithmeticFunction.cardFactors x ∈ Finset.Icc 1 m :=
    cardFactors_mem_Icc_of_mem_Icc_two_pow hx
  have hb : ArithmeticFunction.cardFactors y ∈ Finset.Icc 1 m :=
    cardFactors_mem_Icc_of_mem_Icc_two_pow hy
  have hz : ArithmeticFunction.cardFactors (x * y) ∈ Finset.Icc 1 m :=
    cardFactors_mem_Icc_of_mem_Icc_two_pow hxy
  have hmul : ArithmeticFunction.cardFactors x + ArithmeticFunction.cardFactors y =
      ArithmeticFunction.cardFactors (x * y) :=
    (ArithmeticFunction.cardFactors_mul (by omega) (by omega)).symm
  exact hcPlus _ _ _ ha hb hz hmul (hcx.trans hcy.symm) (hcy.trans hcxy.symm)

/-- Unconditional prime-factorization multiplicity lower bound:
`2 ^ (Nat.schurNumber r - 1) ≤ mulSchurNumber r` for all `r : ℕ`. -/
theorem two_pow_schurNumber_sub_one_le_mulSchurNumber (r : ℕ) :
    2 ^ (Nat.schurNumber r - 1) ≤ mulSchurNumber r := by
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [Nat.schurNumber_zero, mulSchurNumber_zero]
    decide
  · exact le_of_lt (two_pow_schurNumber_sub_one_lt_mulSchurNumber (Nat.pos_of_ne_zero hr0))

private lemma two_mul_two_pow_add_one_le_three_pow {r : ℕ} (hr : 2 ≤ r) :
    2 * 2 ^ r + 1 ≤ 3 ^ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => decide
  | succ d ih =>
    have ih' := ih (by omega)
    calc 2 * 2 ^ (2 + d + 1) + 1
        = 2 * (2 * 2 ^ (2 + d)) + 1 := by rw [pow_succ']
      _ ≤ 3 * (2 * 2 ^ (2 + d) + 1) := by omega
      _ ≤ 3 * 3 ^ (2 + d) := Nat.mul_le_mul_left 3 ih'
      _ = 3 ^ (2 + d + 1) := by rw [pow_succ']

/-- Exponential comparison `2 ^ r ≤ Nat.schurNumber r - 1` for every `r ≥ 2`. -/
theorem two_pow_le_schurNumber_sub_one {r : ℕ} (hr : 2 ≤ r) :
    2 ^ r ≤ Nat.schurNumber r - 1 := by
  have h3 := two_mul_two_pow_add_one_le_three_pow hr
  have hs := Nat.three_pow_add_one_div_two_le_schurNumber r
  omega

/-- Strict double-exponential lower bound `2 ^ (2 ^ r) < mulSchurNumber r` for all `r ≥ 2`. -/
theorem two_pow_two_pow_lt_mulSchurNumber {r : ℕ} (hr : 2 ≤ r) :
    2 ^ (2 ^ r) < mulSchurNumber r :=
  calc 2 ^ (2 ^ r)
      ≤ 2 ^ (Nat.schurNumber r - 1) :=
        Nat.pow_le_pow_right (by decide) (two_pow_le_schurNumber_sub_one hr)
    _ < mulSchurNumber r :=
        two_pow_schurNumber_sub_one_lt_mulSchurNumber (by omega)

/-- Unconditional double-exponential lower bound `2 ^ (2 ^ r) ≤ mulSchurNumber r` for all `r`. -/
theorem two_pow_two_pow_le_mulSchurNumber (r : ℕ) :
    2 ^ (2 ^ r) ≤ mulSchurNumber r := by
  rcases r with _ | _ | r
  · rw [mulSchurNumber_zero]
    decide
  · rw [mulSchurNumber_one]
    decide
  · exact le_of_lt (two_pow_two_pow_lt_mulSchurNumber (by omega))

/-! ### 3. Lower Bounds on $H(r)$, Unrestricted $r = 2$ Counterexample, and Repair -/

/-- Any `N` satisfying `IsSumEqProdRamsey N r` (`1 ≤ r`) also satisfies `IsMulSchurRamsey N r`,
since every monochromatic `{a, b, a + b, x, y, x * y}` with `2 ≤ x, y` contains the monochromatic
multiplicative Schur triple `{x, y, x * y} ⊆ {2, ..., N}`. -/
theorem IsSumEqProdRamsey.isMulSchurRamsey {N r : ℕ} (hr : 1 ≤ r) (h : IsSumEqProdRamsey N r) :
    IsMulSchurRamsey N r := by
  rw [isMulSchurRamsey_iff]
  intro c
  let cExt : Finset.Icc 1 N → Fin r := fun u ↦
    if hu : 2 ≤ u.1 then
      c ⟨u.1, Finset.mem_Icc.mpr ⟨hu, (Finset.mem_Icc.mp u.2).2⟩⟩
    else
      ⟨0, hr⟩
  obtain ⟨col, a, b, x, y, hx2, hy2, _, hsub, hcol⟩ :=
    hasMonoSumEqProd_iff.mp (isSumEqProdRamsey_iff.mp h cExt)
  have hx_mem : x ∈ sumEqProdSet a b x y := by simp
  have hy_mem : y ∈ sumEqProdSet a b x y := by simp
  have hxy_mem : x * y ∈ sumEqProdSet a b x y := by simp
  have hxy2 : 2 ≤ x * y := le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul hx2 hy2)
  have hx : x ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hx2, (Finset.mem_Icc.mp (hsub hx_mem)).2⟩
  have hy : y ∈ Finset.Icc 2 N := Finset.mem_Icc.mpr ⟨hy2, (Finset.mem_Icc.mp (hsub hy_mem)).2⟩
  have hxy : x * y ∈ Finset.Icc 2 N :=
    Finset.mem_Icc.mpr ⟨hxy2, (Finset.mem_Icc.mp (hsub hxy_mem)).2⟩
  have hcx := hcol x hx_mem
  have hcy := hcol y hy_mem
  have hcxy := hcol (x * y) hxy_mem
  simp only [cExt, hx2, hy2, hxy2, ↓reduceDIte] at hcx hcy hcxy
  exact ⟨col, x, y, hx, hy, hxy, hcx, hcy, hcxy⟩

/-- Threshold lower bound `mulSchurNumber r ≤ N` for any `N` satisfying `IsSumEqProdRamsey N r`
when `1 ≤ r`. -/
theorem mulSchurNumber_le_of_isSumEqProdRamsey {N r : ℕ} (hr : 1 ≤ r)
    (h : IsSumEqProdRamsey N r) : mulSchurNumber r ≤ N :=
  mulSchurNumber_le_iff.mpr (h.isMulSchurRamsey hr)

/-- Strict lower bound `2 ^ (Nat.schurNumber r - 1) < N` whenever `1 ≤ r` and
`IsSumEqProdRamsey N r`. -/
theorem two_pow_schurNumber_sub_one_lt_of_isSumEqProdRamsey {N r : ℕ} (hr : 1 ≤ r)
    (h : IsSumEqProdRamsey N r) : 2 ^ (Nat.schurNumber r - 1) < N :=
  lt_of_lt_of_le (two_pow_schurNumber_sub_one_lt_mulSchurNumber hr)
    (mulSchurNumber_le_of_isSumEqProdRamsey hr h)

/-- Strict double-exponential lower bound `2 ^ (2 ^ r) < N` whenever `2 ≤ r` and
`IsSumEqProdRamsey N r`. -/
theorem two_pow_two_pow_lt_of_isSumEqProdRamsey {N r : ℕ} (hr : 2 ≤ r)
    (h : IsSumEqProdRamsey N r) : 2 ^ (2 ^ r) < N :=
  lt_of_lt_of_le (two_pow_two_pow_lt_mulSchurNumber hr)
    (mulSchurNumber_le_of_isSumEqProdRamsey (by omega) h)

private lemma not_isSumEqProdRamsey_zero (r : ℕ) : ¬ IsSumEqProdRamsey 0 r := by
  rw [isSumEqProdRamsey_iff]
  intro h
  let c0 : Finset.Icc 1 0 → Fin r := fun u ↦
    False.elim (by have := Finset.mem_Icc.mp u.2; omega)
  obtain ⟨_, a, b, x, y, _, _, _, hsub, _⟩ := hasMonoSumEqProd_iff.mp (h c0)
  have := Finset.mem_Icc.mp (hsub (by simp : x ∈ sumEqProdSet a b x y))
  omega

private lemma isSumEqProdRamsey_one_zero : IsSumEqProdRamsey 1 0 := by
  rw [isSumEqProdRamsey_iff]
  intro c
  exact Fin.elim0 (c ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩⟩)

/-- Exact value `sumEqProdRamsey 0 = 1`. -/
@[simp, grind =]
theorem sumEqProdRamsey_zero : sumEqProdRamsey 0 = 1 := by
  rw [sumEqProdRamsey_def]
  apply le_antisymm (Nat.sInf_le isSumEqProdRamsey_one_zero)
  refine le_csInf ⟨1, isSumEqProdRamsey_one_zero⟩ fun N hN ↦ ?_
  rcases eq_or_ne N 0 with rfl | hN0
  · exact (not_isSumEqProdRamsey_zero 0 hN).elim
  · omega

private lemma not_isSumEqProdRamsey_three_one : ¬ IsSumEqProdRamsey 3 1 := by
  intro h
  have hle : mulSchurNumber 1 ≤ 3 := mulSchurNumber_le_of_isSumEqProdRamsey le_rfl h
  rw [mulSchurNumber_one] at hle; omega

private lemma isSumEqProdRamsey_four_one : IsSumEqProdRamsey 4 1 := by
  rw [isSumEqProdRamsey_iff]; intro c; rw [hasMonoSumEqProd_iff]
  have hsub : sumEqProdSet 2 2 2 2 ⊆ Finset.Icc 1 4 := by
    intro z hz; rcases mem_sumEqProdSet_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact ⟨0, 2, 2, 2, 2, le_rfl, le_rfl, rfl, hsub, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Exact value `sumEqProdRamsey 1 = 4`. -/
@[simp, grind =]
theorem sumEqProdRamsey_one : sumEqProdRamsey 1 = 4 := by
  rw [sumEqProdRamsey_def]
  apply le_antisymm (Nat.sInf_le isSumEqProdRamsey_four_one)
  refine le_csInf ⟨4, isSumEqProdRamsey_four_one⟩ fun N hN ↦ ?_
  by_contra! hlt
  exact not_isSumEqProdRamsey_three_one (hN.mono (by omega))

private lemma fin2_dichotomy {u v : Fin 2} (huv : u ≠ v) (w : Fin 2) : w = u ∨ w = v := by
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all

private lemma hasMonoSumEqProdUnrestricted_of_witness {κ : Type*} {N : ℕ}
    {c : Finset.Icc 1 N → κ} (col : κ) (a b x y : ℕ) (heq : a + b = x * y)
    (ha : a ∈ Finset.Icc 1 N) (hb : b ∈ Finset.Icc 1 N) (hab : a + b ∈ Finset.Icc 1 N)
    (hx : x ∈ Finset.Icc 1 N) (hy : y ∈ Finset.Icc 1 N) (hxy : x * y ∈ Finset.Icc 1 N)
    (hca : c ⟨a, ha⟩ = col) (hcb : c ⟨b, hb⟩ = col) (hcab : c ⟨a + b, hab⟩ = col)
    (hcx : c ⟨x, hx⟩ = col) (hcy : c ⟨y, hy⟩ = col) (hcxy : c ⟨x * y, hxy⟩ = col) :
    HasMonoSumEqProdUnrestricted N c := by
  rw [hasMonoSumEqProdUnrestricted_iff]
  have hsub : sumEqProdSet a b x y ⊆ Finset.Icc 1 N := by
    intro z hz; rcases mem_sumEqProdSet_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;>
      assumption
  refine ⟨col, a, b, x, y, heq, hsub, fun z hz ↦ ?_⟩
  rcases mem_sumEqProdSet_iff.mp hz with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Every `2`-coloring of `{1, ..., 10}` contains a monochromatic `{a, b, a + b, x, y, x * y}`
with `a + b = x * y` when unit factors `x = 1` or `y = 1` are allowed. -/
theorem isSumEqProdUnrestrictedRamsey_ten_two : IsSumEqProdUnrestrictedRamsey 10 2 := by
  rw [isSumEqProdUnrestrictedRamsey_iff]; intro c
  have m1 : 1 ∈ Finset.Icc 1 10 := by decide
  have m2 : 2 ∈ Finset.Icc 1 10 := by decide
  have m3 : 3 ∈ Finset.Icc 1 10 := by decide
  have m4 : 4 ∈ Finset.Icc 1 10 := by decide
  have m5 : 5 ∈ Finset.Icc 1 10 := by decide
  have m6 : 6 ∈ Finset.Icc 1 10 := by decide
  have m10 : 10 ∈ Finset.Icc 1 10 := by decide
  let c1 := c ⟨1, m1⟩; let c2 := c ⟨2, m2⟩
  rcases eq_or_ne c2 c1 with hc2 | hc2_ne
  · exact hasMonoSumEqProdUnrestricted_of_witness c1 1 1 1 2 rfl m1 m1 m2 m1 m2 m2
      rfl rfl hc2 rfl hc2 hc2
  · have hne : c1 ≠ c2 := hc2_ne.symm
    rcases fin2_dichotomy hne (c ⟨4, m4⟩) with hc4 | hc4
    · rcases fin2_dichotomy hne (c ⟨5, m5⟩) with hc5 | hc5
      · exact hasMonoSumEqProdUnrestricted_of_witness c1 1 4 1 5 rfl m1 m4 m5 m1 m5 m5
          rfl hc4 hc5 rfl hc5 hc5
      · rcases fin2_dichotomy hne (c ⟨3, m3⟩) with hc3 | hc3
        · exact hasMonoSumEqProdUnrestricted_of_witness c1 1 3 1 4 rfl m1 m3 m4 m1 m4 m4
            rfl hc3 hc4 rfl hc4 hc4
        · rcases fin2_dichotomy hne (c ⟨6, m6⟩) with hc6 | hc6
          · rcases fin2_dichotomy hne (c ⟨10, m10⟩) with hc10 | hc10
            · exact hasMonoSumEqProdUnrestricted_of_witness c1 4 6 1 10 rfl m4 m6 m10 m1 m10 m10
                hc4 hc6 hc10 rfl hc10 hc10
            · exact hasMonoSumEqProdUnrestricted_of_witness c2 5 5 2 5 rfl m5 m5 m10 m2 m5 m10
                hc5 hc5 hc10 rfl hc5 hc10
          · exact hasMonoSumEqProdUnrestricted_of_witness c2 3 3 2 3 rfl m3 m3 m6 m2 m3 m6
              hc3 hc3 hc6 rfl hc3 hc6
    · exact hasMonoSumEqProdUnrestricted_of_witness c2 2 2 2 2 rfl m2 m2 m4 m2 m2 m4
        rfl rfl hc4 rfl rfl hc4

/-- The `2`-coloring of `{1, ..., 9}` partitioning `{1, ..., 9}` into the sum-free class
`{1, 4, 6, 9}` and the product-free class `{2, 3, 5, 7, 8}` avoids all monochromatic
`{a, b, a + b, x, y, x * y}` with `a + b = x * y`. -/
theorem not_isSumEqProdUnrestrictedRamsey_nine_two : ¬ IsSumEqProdUnrestrictedRamsey 9 2 := by
  rw [isSumEqProdUnrestrictedRamsey_iff]
  intro h
  let c₉ : Finset.Icc 1 9 → Fin 2 := fun u ↦
    if u.1 = 1 ∨ u.1 = 4 ∨ u.1 = 6 ∨ u.1 = 9 then 0 else 1
  obtain ⟨col, a, b, x, y, _, hsub, hcol⟩ := hasMonoSumEqProdUnrestricted_iff.mp (h c₉)
  fin_cases col
  · have col0 : ∀ z (hz : z ∈ sumEqProdSet a b x y), z = 1 ∨ z = 4 ∨ z = 6 ∨ z = 9 := by
      intro z hz
      have hcz := hcol z hz
      dsimp [c₉] at hcz
      split_ifs at hcz with hcond
      · exact hcond
      · exact absurd hcz (by decide)
    have ha := col0 a (by simp)
    have hb := col0 b (by simp)
    have hab := col0 (a + b) (by simp)
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;> omega
  · have col1 : ∀ z (hz : z ∈ sumEqProdSet a b x y),
        z = 2 ∨ z = 3 ∨ z = 5 ∨ z = 7 ∨ z = 8 := by
      intro z hz
      have hcz := hcol z hz
      have hz_bdd := Finset.mem_Icc.mp (hsub hz)
      dsimp [c₉] at hcz
      split_ifs at hcz with hcond
      · exact absurd hcz (by decide)
      · omega
    have hx := col1 x (by simp)
    have hy := col1 y (by simp)
    have hxy := col1 (x * y) (by simp)
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      rcases hy with rfl | rfl | rfl | rfl | rfl <;> omega

/-- Exact value `sumEqProdUnrestrictedRamsey 2 = 10` under unrestricted factors `1 ≤ x, y`. -/
@[simp, grind =]
theorem sumEqProdUnrestrictedRamsey_two : sumEqProdUnrestrictedRamsey 2 = 10 := by
  rw [sumEqProdUnrestrictedRamsey_def]
  apply le_antisymm
  · exact Nat.sInf_le isSumEqProdUnrestrictedRamsey_ten_two
  · refine le_csInf ⟨10, isSumEqProdUnrestrictedRamsey_ten_two⟩ fun N hN ↦ ?_
    by_contra! hlt
    exact not_isSumEqProdUnrestrictedRamsey_nine_two (hN.mono (by omega))

/-- At `r = 2`, the unrestricted Ramsey threshold satisfies `sumEqProdUnrestrictedRamsey 2 = 10`,
refuting `2 ^ (2 ^ 2) < sumEqProdUnrestrictedRamsey 2`. -/
theorem not_two_pow_two_pow_lt_sumEqProdUnrestrictedRamsey_two :
    ¬ 2 ^ (2 ^ 2) < sumEqProdUnrestrictedRamsey 2 := by
  rw [sumEqProdUnrestrictedRamsey_two]
  decide

/-- At `r = 2`, the unrestricted Ramsey threshold refutes
`mulSchurNumber 2 ≤ sumEqProdUnrestrictedRamsey 2`. -/
theorem not_mulSchurNumber_two_le_sumEqProdUnrestrictedRamsey_two :
    ¬ mulSchurNumber 2 ≤ sumEqProdUnrestrictedRamsey 2 := by
  intro hle
  have hlt : 2 ^ (2 ^ 2) < mulSchurNumber 2 := two_pow_two_pow_lt_mulSchurNumber (by decide)
  exact not_two_pow_two_pow_lt_sumEqProdUnrestrictedRamsey_two (lt_of_lt_of_le hlt hle)

/-- Color-isolation reduction for unrestricted factors: for `2 ≤ r`, assigning `1` its own isolated
color shows that `IsSumEqProdUnrestrictedRamsey N r` implies `IsMulSchurRamsey N (r - 1)`. -/
theorem IsSumEqProdUnrestrictedRamsey.isMulSchurRamsey_sub_one {N r : ℕ} (hr : 2 ≤ r)
    (h : IsSumEqProdUnrestrictedRamsey N r) : IsMulSchurRamsey N (r - 1) := by
  rw [isMulSchurRamsey_iff]
  intro c
  let c' : Finset.Icc 1 N → Fin r := fun u ↦
    if hu : 2 ≤ u.1 then
      let cu := c ⟨u.1, Finset.mem_Icc.mpr ⟨hu, (Finset.mem_Icc.mp u.2).2⟩⟩
      ⟨cu.val, by have := cu.isLt; omega⟩
    else
      ⟨r - 1, by omega⟩
  obtain ⟨col, a, b, x, y, _, hsub, hcol⟩ :=
    hasMonoSumEqProdUnrestricted_iff.mp (isSumEqProdUnrestrictedRamsey_iff.mp h c')
  have hcol_lt : col.val < r - 1 := by
    by_contra hge
    have hval_eq : ∀ z (hz : z ∈ sumEqProdSet a b x y), z = 1 := by
      intro z hz
      have hcz : (c' ⟨z, hsub hz⟩).val = col.val := congrArg Fin.val (hcol z hz)
      have hz1 : 1 ≤ z := (Finset.mem_Icc.mp (hsub hz)).1
      dsimp [c'] at hcz
      split_ifs at hcz with hz2
      · dsimp at hcz
        have hlt_c := (c ⟨z, Finset.mem_Icc.mpr ⟨hz2, (Finset.mem_Icc.mp (hsub hz)).2⟩⟩).isLt
        omega
      · dsimp at hcz
        omega
    have ha1 := hval_eq a (by simp)
    have hb1 := hval_eq b (by simp)
    have hab1 := hval_eq (a + b) (by simp)
    omega
  let col' : Fin (r - 1) := ⟨col.val, hcol_lt⟩
  have hmem_col : ∀ z (hz : z ∈ sumEqProdSet a b x y),
      ∃ hz2 : z ∈ Finset.Icc 2 N, c ⟨z, hz2⟩ = col' := by
    intro z hz
    have hcz : (c' ⟨z, hsub hz⟩).val = col.val := congrArg Fin.val (hcol z hz)
    dsimp [c'] at hcz
    split_ifs at hcz with hz2
    · dsimp at hcz
      exact ⟨Finset.mem_Icc.mpr ⟨hz2, (Finset.mem_Icc.mp (hsub hz)).2⟩, Fin.ext hcz⟩
    · dsimp at hcz
      omega
  obtain ⟨hx, hcx⟩ := hmem_col x (by simp)
  obtain ⟨hy, hcy⟩ := hmem_col y (by simp)
  obtain ⟨hxy, hcxy⟩ := hmem_col (x * y) (by simp)
  exact ⟨col', x, y, hx, hy, hxy, hcx, hcy, hcxy⟩

/-- Threshold comparison `mulSchurNumber (r - 1) ≤ N` whenever `2 ≤ r` and
`IsSumEqProdUnrestrictedRamsey N r`. -/
theorem mulSchurNumber_sub_one_le_of_isSumEqProdUnrestrictedRamsey {N r : ℕ} (hr : 2 ≤ r)
    (h : IsSumEqProdUnrestrictedRamsey N r) : mulSchurNumber (r - 1) ≤ N :=
  mulSchurNumber_le_iff.mpr (h.isMulSchurRamsey_sub_one hr)

private lemma two_mul_two_pow_add_three_le_three_pow_pred {r : ℕ} (hr : 5 ≤ r) :
    2 * 2 ^ r + 3 ≤ 3 ^ (r - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hr
  induction d with
  | zero => decide
  | succ d ih =>
    rw [← Nat.add_assoc]
    have ih' := ih (by omega)
    have hsub1 : 5 + d + 1 - 1 = (5 + d - 1) + 1 := by omega
    calc 2 * 2 ^ (5 + d + 1) + 3
        = 2 * (2 * 2 ^ (5 + d)) + 3 := by rw [pow_succ']
      _ ≤ 3 * (2 * 2 ^ (5 + d) + 3) := by omega
      _ ≤ 3 * 3 ^ (5 + d - 1) := Nat.mul_le_mul_left 3 ih'
      _ = 3 ^ (5 + d + 1 - 1) := by rw [hsub1, pow_succ']

/-- Shifted exponential comparison `2 ^ r < Nat.schurNumber (r - 1) - 1` for every `r ≥ 5`. -/
theorem two_pow_lt_schurNumber_sub_one_pred {r : ℕ} (hr : 5 ≤ r) :
    2 ^ r < Nat.schurNumber (r - 1) - 1 := by
  have h3 := two_mul_two_pow_add_three_le_three_pow_pred hr
  have hs := Nat.three_pow_add_one_div_two_le_schurNumber (r - 1)
  omega

/-- Weak shifted exponential comparison `2 ^ r ≤ Nat.schurNumber (r - 1) - 1` for every `r ≥ 5`. -/
theorem two_pow_le_schurNumber_sub_one_pred {r : ℕ} (hr : 5 ≤ r) :
    2 ^ r ≤ Nat.schurNumber (r - 1) - 1 :=
  le_of_lt (two_pow_lt_schurNumber_sub_one_pred hr)

/-- For every `r ≥ 5`, even with unrestricted factors `1 ≤ x, y`, any `N` satisfying
`IsSumEqProdUnrestrictedRamsey N r` satisfies the strict double-exponential lower bound
`2 ^ (2 ^ r) < N`. -/
theorem two_pow_two_pow_lt_of_isSumEqProdUnrestrictedRamsey {N r : ℕ} (hr : 5 ≤ r)
    (h : IsSumEqProdUnrestrictedRamsey N r) : 2 ^ (2 ^ r) < N :=
  calc 2 ^ (2 ^ r)
      ≤ 2 ^ (Nat.schurNumber (r - 1) - 1) :=
        Nat.pow_le_pow_right (by decide) (two_pow_le_schurNumber_sub_one_pred hr)
    _ < mulSchurNumber (r - 1) :=
        two_pow_schurNumber_sub_one_lt_mulSchurNumber (by omega)
    _ ≤ N :=
        mulSchurNumber_sub_one_le_of_isSumEqProdUnrestrictedRamsey (by omega) h

end Papers.arxiv_2408_11591
