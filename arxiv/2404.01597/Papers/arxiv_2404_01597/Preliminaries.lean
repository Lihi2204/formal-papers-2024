module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, Pengfei Guo, "On the
   permutations that strongly avoid the pattern 312 or 231", arXiv:2404.01597 (v1),
   https://arxiv.org/abs/2404.01597v1, DOI: https://doi.org/10.1007/s00373-024-02881-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PermutationPattern.ChainAvoidance
public import PaperLib.Combinatorics.PermutationPattern.StrongAvoidance
public import PaperLib.Combinatorics.PermutationPattern.Simple
public import PaperLib.Combinatorics.PermutationPattern.SchroderOrbit
public import PaperLib.Combinatorics.PermutationPattern.Fishburn

/-!
# Preliminaries for Strong 312- and 231-Avoidance with Additional Pattern Constraints

Foundational symmetry, Bóna–Smith strong-avoidance, ceiling-sum, and block-decomposition results
for permutations simultaneously avoiding `312` (or `231`) strongly and an auxiliary pattern `τ`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_01597`:
- **Reverse-complement symmetry**: `chainAvoidingCount_revComplement`,
  `chainAvoidingCount_eq_of_revComplement`, `chainAvoidingCount_pair_revComplement`,
  `chainAvoidingCount_231_eq_312`.
- **Bóna–Smith `StronglyAvoids` bridge and pattern avoidance**:
  `stronglyAvoids_perm312_last_eq_zero_iff`, `stronglyAvoids_perm312_fin_last_eq_zero_iff`,
  `chainAvoidingCountAt_last_strongly312`, `bonaSmithPerm_inv_imp_suffix`,
  `bonaSmithPerm_lt_imp_prefix`, `bonaSmithPerm_avoidsPattern_perm213`,
  `bonaSmithPerm_avoidsPattern_perm132`, `bonaSmithPerm_avoidsPattern_perm3214`,
  `bonaSmithPerm_avoidsPattern_perm2314`, `bonaSmithPerm_avoidsPattern_perm2134`,
  `bonaSmithPerm_avoidsPattern_perm2143`, `bonaSmithPerm_containsPattern_perm321`,
  `bonaSmithPerm_avoidsPattern_perm123_iff`.
- **Ceiling sum formulas**: `nat_ceil_div_two_eq'`, `sum_Icc_ceil_div_two_two_mul`,
  `sum_Icc_ceil_div_two_two_mul_add_one`, `sum_Icc_ceil_div_two`,
  `sum_Icc_sub_ceil_div_two_two_mul`, `sum_Icc_sub_ceil_div_two_two_mul_add_one`,
  `sum_Icc_sub_ceil_div_two_from_two`, `six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul`,
  `sum_sum_Icc_sub_ceil_div_two_two_mul`, `sum_sum_Icc_sub_ceil_div_two_two_mul_rat`,
  `six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul_add_one`,
  `sum_sum_Icc_sub_ceil_div_two_two_mul_add_one`,
  `sum_sum_Icc_sub_ceil_div_two_two_mul_add_one_rat`.
- **Monotonicity and block-decomposition helpers**: `avoidsPattern_perm21_iff_eq_one`,
  `avoidsPattern_perm12_iff_eq_revPerm`, `one_avoidsPattern_of_perm21_le`,
  `fin_revPerm_avoidsPattern_of_perm12_le`, `one_stronglyAvoids_perm312`,
  `fin_revPerm_stronglyAvoids_perm312`, `perm_fin2_eq_revPerm_of_last_eq_zero`,
  `avoidsPattern_of_directSum_left`, `avoidsPattern_of_directSum_right`,
  `directSum_fin_zero_right`, `avoidsPattern_directSum_fin_zero_right`,
  `perm_eq_fin_revPerm_of_avoidsPattern_perm231_of_last_eq_zero`,
  `not_stronglyAvoids_perm312_of_avoidsPattern_perm321_of_last_eq_zero`,
  `chainAvoidingCountAt_312_pair_eq_card`,
  `chainAvoidingCountAt_zero_312_pair_of_perm_zero_ne_zero`,
  `chainAvoidingCountAt_last_312_pair_eq_sub_ceil`, `chainAvoidingCount_zero`,
  `chainAvoidingCount_empty`, `chainAvoidingCount_one_pair`.

## Source correspondence

Corresponds to Section 2 of J. Pan and P. Guo, *On the permutations that strongly avoid the
pattern 312 or 231* (`arXiv:2404.01597v1`):
- `\label{pan2-1}`: `chainAvoidingCount_revComplement`,
  `chainAvoidingCount_eq_of_revComplement`, `chainAvoidingCount_pair_revComplement`,
  `chainAvoidingCount_231_eq_312`.
- `\label{pan2-2}`: `stronglyAvoids_perm312_last_eq_zero_iff`,
  `stronglyAvoids_perm312_fin_last_eq_zero_iff`, `chainAvoidingCountAt_last_strongly312`,
  `bonaSmithPerm_inv_imp_suffix`, `bonaSmithPerm_lt_imp_prefix`,
  `bonaSmithPerm_avoidsPattern_perm213`, `bonaSmithPerm_avoidsPattern_perm132`,
  `bonaSmithPerm_avoidsPattern_perm3214`, `bonaSmithPerm_avoidsPattern_perm2314`,
  `bonaSmithPerm_avoidsPattern_perm2134`, `bonaSmithPerm_avoidsPattern_perm2143`,
  `bonaSmithPerm_containsPattern_perm321`, `bonaSmithPerm_avoidsPattern_perm123_iff`.
- `\label{pan2-3}`: `nat_ceil_div_two_eq'`, `sum_Icc_ceil_div_two_two_mul`,
  `sum_Icc_ceil_div_two_two_mul_add_one`, `sum_Icc_ceil_div_two`,
  `sum_Icc_sub_ceil_div_two_two_mul`, `sum_Icc_sub_ceil_div_two_two_mul_add_one`,
  `six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul`,
  `six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul_add_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01597

open Equiv Equiv.Perm PatternPerm

/-! ### Reverse-complement symmetry for pattern chains -/

section ReverseComplementSymmetry

/-- Reverse-complement preserves the count of permutations chain-avoiding an arbitrary chain `S`
of pattern sets when each level is transformed entrywise by `PatternPerm.revComplement`. -/
theorem chainAvoidingCount_revComplement (n : ℕ) (S : List (Finset PatternPerm)) :
    chainAvoidingCount n S =
      chainAvoidingCount n (S.map (Finset.image PatternPerm.revComplement)) :=
  (chainAvoidingCount_map_revComplement n S).symm

/-- Reverse-complement preserves chain-avoiding permutation counts for any two chains `S` and `S'`
of equal length satisfying `S'[i] = S[i].image PatternPerm.revComplement` at every index. -/
theorem chainAvoidingCount_eq_of_revComplement (n : ℕ) {S S' : List (Finset PatternPerm)}
    (hlen : S.length = S'.length)
    (hrc : ∀ i : Fin S.length,
      S'[i.val]'(hlen ▸ i.isLt) = S[i].image PatternPerm.revComplement) :
    chainAvoidingCount n S = chainAvoidingCount n S' := by
  have hS' : S' = S.map (Finset.image PatternPerm.revComplement) := by
    refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 ↦ ?_
    have hi : i < S.length := by simpa [hlen] using hi1
    simpa [List.getElem_map] using hrc ⟨i, hi⟩
  rw [hS', chainAvoidingCount_map_revComplement]

/-- Reverse-complement preserves the count of permutations avoiding `{σ, τ}` while their squares
avoid `σ`. -/
theorem chainAvoidingCount_pair_revComplement (n : ℕ) (σ τ : PatternPerm) :
    chainAvoidingCount n [{σ, τ}, {σ}] =
      chainAvoidingCount n [{σ.revComplement, τ.revComplement}, {σ.revComplement}] := by
  have h := (chainAvoidingCount_map_revComplement n [{σ, τ}, {σ}]).symm
  simpa only [List.map_cons, List.map_nil, Finset.image_insert, Finset.image_singleton] using h

/-- Equinumerosity between permutations avoiding `{231, τ}` with `231`-avoiding squares and those
avoiding `{312, τʳᶜ}` with `312`-avoiding squares. -/
theorem chainAvoidingCount_231_eq_312 (n : ℕ) (τ : PatternPerm) :
    chainAvoidingCount n [{perm231, τ}, {perm231}] =
      chainAvoidingCount n [{perm312, τ.revComplement}, {perm312}] := by
  rw [chainAvoidingCount_pair_revComplement n perm231 τ, revComplement_perm231]

end ReverseComplementSymmetry

/-! ### Bóna–Smith `StronglyAvoids` bridge and pattern-avoidance lemmas -/

section BonaSmithBridge

/-- A permutation on `Fin n` ending in `0` strongly avoids `312` iff it is `bonaSmithPerm n k hk`
for some `k ≤ n` with `n ≤ 2 * k`. -/
theorem stronglyAvoids_perm312_last_eq_zero_iff {n : ℕ} (hn : 0 < n) {ω : Perm (Fin n)}
    (hlast : ω ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩) :
    ω.StronglyAvoids perm312 ↔
      ∃ (k : ℕ) (hk : k ≤ n), n ≤ 2 * k ∧ ω = bonaSmithPerm n k hk :=
  (stronglyAvoids_iff ω perm312).trans (avoidsPattern_perm312_and_sq_last_eq_zero_iff hn hlast)

/-- `Fin.last` variant of `stronglyAvoids_perm312_last_eq_zero_iff`. -/
theorem stronglyAvoids_perm312_fin_last_eq_zero_iff {m : ℕ} {ω : Perm (Fin (m + 1))}
    (hlast : ω (Fin.last m) = 0) :
    ω.StronglyAvoids perm312 ↔
      ∃ (k : ℕ) (hk : k ≤ m + 1), m + 1 ≤ 2 * k ∧ ω = bonaSmithPerm (m + 1) k hk :=
  (stronglyAvoids_iff ω perm312).trans
    (avoidsPattern_perm312_and_sq_fin_last_eq_zero_iff hlast)

/-- Enumeration of strongly `312`-avoiding permutations on `Fin n` ending in `0`, expressed via
`chainAvoidingCountAt`. -/
theorem chainAvoidingCountAt_last_strongly312 {n : ℕ} (hn : 0 < n) :
    chainAvoidingCountAt n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ [{perm312}, {perm312}] =
      if n = 1 then 1 else n - Nat.ceil ((n : ℚ) / 2) := by
  rw [chainAvoidingCountAt_def]
  have hset : chainAvoidingSetAt n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ [{perm312}, {perm312}] =
      Finset.univ.filter fun ω : Perm (Fin n) ↦
        ω ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩ ∧
        ω.AvoidsPattern perm312 ∧ (ω ^ 2).AvoidsPattern perm312 := by
    ext ω
    simp only [mem_chainAvoidingSetAt, ← stronglyAvoids_iff_chainAvoids, stronglyAvoids_iff,
      Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hset]
  exact card_filter_avoidsPattern_perm312_sq_last_eq_zero_eq_sub_ceil hn

/-- Any inversion `(a, b)` in `bonaSmithPerm n k hk` has its upper position `b` in the decreasing
suffix `n - k ≤ b.val`. -/
theorem bonaSmithPerm_inv_imp_suffix {n k : ℕ} {hk : k ≤ n} {a b : Fin n} (hab : a < b)
    (hval : bonaSmithPerm n k hk b < bonaSmithPerm n k hk a) : n - k ≤ b.val := by
  by_contra! hb
  have ha : a.val < n - k := lt_trans hab hb
  have hlt : (bonaSmithPerm n k hk a).val < (bonaSmithPerm n k hk b).val := by
    rw [bonaSmithPerm_apply_lt hk ha, bonaSmithPerm_apply_lt hk hb]
    exact Nat.add_lt_add_left hab k
  exact absurd hlt (not_lt_of_gt hval)

/-- Any non-inversion `(a, b)` in `bonaSmithPerm n k hk` has its upper position `b` in the
increasing prefix `b.val < n - k`. -/
theorem bonaSmithPerm_lt_imp_prefix {n k : ℕ} {hk : k ≤ n} {a b : Fin n} (hab : a < b)
    (hval : bonaSmithPerm n k hk a < bonaSmithPerm n k hk b) : b.val < n - k := by
  by_contra! hb
  have hbval : (bonaSmithPerm n k hk b).val = n - 1 - b.val := bonaSmithPerm_apply_ge hk hb
  have hlt : (bonaSmithPerm n k hk b).val < (bonaSmithPerm n k hk a).val := by
    by_cases ha : a.val < n - k
    · rw [hbval, bonaSmithPerm_apply_lt hk ha]
      have := b.isLt
      omega
    · rw [hbval, bonaSmithPerm_apply_ge hk (not_lt.mp ha)]
      have : a.val < b.val := hab
      have := b.isLt
      omega
  exact absurd hlt (not_lt_of_gt hval)

/-- Every Bóna–Smith permutation avoids `213`. -/
theorem bonaSmithPerm_avoidsPattern_perm213 {n k : ℕ} (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern perm213 := by
  rw [avoidsPattern_perm213_iff]
  rintro i j l hij hjl ⟨hjli, hil⟩
  have h1 := bonaSmithPerm_inv_imp_suffix hij hjli
  have h2 := bonaSmithPerm_lt_imp_prefix hjl (lt_trans hjli hil)
  have hjl' : j.val < l.val := hjl
  omega

/-- Every Bóna–Smith permutation avoids `132`. -/
theorem bonaSmithPerm_avoidsPattern_perm132 {n k : ℕ} (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern perm132 := by
  rw [avoidsPattern_perm132_iff]
  rintro i j l hij hjl ⟨hil, hlj⟩
  have h1 := bonaSmithPerm_lt_imp_prefix (lt_trans hij hjl) hil
  have h2 := bonaSmithPerm_inv_imp_suffix hjl hlj
  omega

/-- Every Bóna–Smith permutation avoids `3214`. -/
theorem bonaSmithPerm_avoidsPattern_perm3214 {n k : ℕ} (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern perm3214 :=
  (bonaSmithPerm_avoidsPattern_perm213 hk).mono_right (by decide)

/-- Every Bóna–Smith permutation avoids `2314`. -/
theorem bonaSmithPerm_avoidsPattern_perm2314 {n k : ℕ} (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern perm2314 :=
  (bonaSmithPerm_avoidsPattern_perm213 hk).mono_right (by decide)

/-- Every Bóna–Smith permutation avoids `2134`. -/
theorem bonaSmithPerm_avoidsPattern_perm2134 {n k : ℕ} (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern perm2134 :=
  (bonaSmithPerm_avoidsPattern_perm213 hk).mono_right (by decide)

/-- Every Bóna–Smith permutation avoids `2143`. -/
theorem bonaSmithPerm_avoidsPattern_perm2143 {n k : ℕ} (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern perm2143 :=
  (bonaSmithPerm_avoidsPattern_perm213 hk).mono_right (by decide)

/-- When `3 ≤ n` and `n ≤ 2 * k`, `bonaSmithPerm n k hk` contains `321`, witnessed at positions
`(n - 3, n - 2, n - 1)`. -/
theorem bonaSmithPerm_containsPattern_perm321 {n k : ℕ} (hn3 : 3 ≤ n) (hk : k ≤ n)
    (hn2k : n ≤ 2 * k) : ¬ (bonaSmithPerm n k hk).AvoidsPattern perm321 := by
  intro h
  let i : Fin n := ⟨n - 3, by omega⟩
  let j : Fin n := ⟨n - 2, by omega⟩
  let l : Fin n := ⟨n - 1, by omega⟩
  have hij : i < j := Fin.lt_def.mpr (by dsimp [i, j]; omega)
  have hjl : j < l := Fin.lt_def.mpr (by dsimp [j, l]; omega)
  have hkj : (bonaSmithPerm n k hk l).val < (bonaSmithPerm n k hk j).val := by
    rw [bonaSmithPerm_apply_ge hk (by dsimp [l]; omega),
      bonaSmithPerm_apply_ge hk (by dsimp [j]; omega)]
    dsimp [j, l]; omega
  have hji : (bonaSmithPerm n k hk j).val < (bonaSmithPerm n k hk i).val := by
    rw [bonaSmithPerm_apply_ge hk (by dsimp [j]; omega)]
    by_cases hi : i.val < n - k
    · rw [bonaSmithPerm_apply_lt hk hi]; dsimp [i, j] at hi ⊢; omega
    · rw [bonaSmithPerm_apply_ge hk (not_lt.mp hi)]; dsimp [i, j]; omega
  exact (avoidsPattern_perm321_iff (bonaSmithPerm n k hk)).mp h i j l hij hjl ⟨hkj, hji⟩

/-- `bonaSmithPerm n k hk` avoids `123` iff its increasing prefix has length at most `2`
(`n - k ≤ 2`). -/
theorem bonaSmithPerm_avoidsPattern_perm123_iff {n k : ℕ} (hk : k ≤ n) :
    (bonaSmithPerm n k hk).AvoidsPattern perm123 ↔ n - k ≤ 2 := by
  rw [avoidsPattern_perm123_iff]
  constructor
  · intro h
    by_contra! hgt
    let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    let l : Fin n := ⟨2, by omega⟩
    have hij : i < j := Fin.lt_def.mpr (by dsimp [i, j]; omega)
    have hjl : j < l := Fin.lt_def.mpr (by dsimp [j, l]; omega)
    have hi : (bonaSmithPerm n k hk i).val = k + 0 :=
      bonaSmithPerm_apply_lt hk (by dsimp [i]; omega)
    have hj : (bonaSmithPerm n k hk j).val = k + 1 :=
      bonaSmithPerm_apply_lt hk (by dsimp [j]; omega)
    have hl : (bonaSmithPerm n k hk l).val = k + 2 :=
      bonaSmithPerm_apply_lt hk (by dsimp [l]; omega)
    exact h i j l hij hjl ⟨Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  · intro hle i j l hij hjl ⟨_, hjlval⟩
    have h1 := bonaSmithPerm_lt_imp_prefix hjl hjlval
    have hij' : i.val < j.val := hij
    have hjl' : j.val < l.val := hjl
    omega

end BonaSmithBridge

/-! ### Ceiling sum formulas -/

section CeilingSums

/-- Ceiling of `n / 2 : ℚ` expressed in integer division as `(n + 1) / 2`. -/
theorem nat_ceil_div_two_eq' (n : ℕ) : Nat.ceil ((n : ℚ) / 2) = (n + 1) / 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : 0 < (n + 1) / 2 := by omega
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt hpos)]
    have hltq : ((2 * ((n + 1) / 2 - 1) : ℕ) : ℚ) < (n : ℚ) := Nat.cast_lt.mpr (by omega)
    have hleq : (n : ℚ) ≤ ((2 * ((n + 1) / 2) : ℕ) : ℚ) := Nat.cast_le.mpr (by omega)
    have h2pos : (0 : ℚ) < 2 := by norm_num
    exact ⟨(lt_div_iff₀ h2pos).mpr (by simpa [Nat.cast_mul, mul_comm] using hltq),
      (div_le_iff₀ h2pos).mpr (by simpa [Nat.cast_mul, mul_comm] using hleq)⟩

private lemma sub_nat_ceil_div_two_eq (n : ℕ) : n - Nat.ceil ((n : ℚ) / 2) = n / 2 := by
  rw [nat_ceil_div_two_eq']; omega

/-- Sum of `⌈i / 2⌉` for `i` from `1` to `2 * k`. -/
theorem sum_Icc_ceil_div_two_two_mul (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * k), Nat.ceil ((i : ℚ) / 2) = k ^ 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, nat_ceil_div_two_eq', nat_ceil_div_two_eq']
    have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : ((2 * k + 1 + 1) + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    ring

/-- Sum of `⌈i / 2⌉` for `i` from `1` to `2 * k + 1`. -/
theorem sum_Icc_ceil_div_two_two_mul_add_one (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * k + 1), Nat.ceil ((i : ℚ) / 2) = k ^ 2 + 2 * k + 1 := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_ceil_div_two_two_mul, nat_ceil_div_two_eq']
  have h1 : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
  rw [h1]
  ring

/-- Sum of `⌈i / 2⌉` for `i` from `1` to `n` (`n ≥ 1`), split by parity of `n`. -/
theorem sum_Icc_ceil_div_two {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, Nat.ceil ((i : ℚ) / 2) =
      if n % 2 = 0 then (n / 2) ^ 2 + n / 2 else (n / 2) ^ 2 + 2 * (n / 2) + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp [nat_ceil_div_two_eq']
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hm), ih, nat_ceil_div_two_eq']
    split_ifs with hm2 hms
    · omega
    · have hdiv1 : m / 2 = (m + 1) / 2 := by omega
      have hdiv2 : (m + 1 + 1) / 2 = (m + 1) / 2 + 1 := by omega
      rw [hdiv1, hdiv2]
      ring
    · have hdiv1 : (m + 1) / 2 = m / 2 + 1 := by omega
      have hdiv2 : (m + 1 + 1) / 2 = m / 2 + 1 := by omega
      rw [hdiv1, hdiv2]
      ring
    · omega

/-- Sum of `i - ⌈i / 2⌉` for `i` from `1` to `2 * k`. -/
theorem sum_Icc_sub_ceil_div_two_two_mul (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * k), (i - Nat.ceil ((i : ℚ) / 2)) = k ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega), ih, sub_nat_ceil_div_two_eq, sub_nat_ceil_div_two_eq]
    have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    ring

/-- Sum of `i - ⌈i / 2⌉` for `i` from `1` to `2 * k + 1`. -/
theorem sum_Icc_sub_ceil_div_two_two_mul_add_one (k : ℕ) :
    ∑ i ∈ Finset.Icc 1 (2 * k + 1), (i - Nat.ceil ((i : ℚ) / 2)) = k ^ 2 + k := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_sub_ceil_div_two_two_mul,
    sub_nat_ceil_div_two_eq]
  have h1 : (2 * k + 1) / 2 = k := by omega
  rw [h1]

/-- Starting the sum of `i - ⌈i / 2⌉` at `2` gives the same value as starting at `1`. -/
theorem sum_Icc_sub_ceil_div_two_from_two (n : ℕ) :
    ∑ i ∈ Finset.Icc 2 n, (i - Nat.ceil ((i : ℚ) / 2)) =
      ∑ i ∈ Finset.Icc 1 n, (i - Nat.ceil ((i : ℚ) / 2)) := by
  by_cases hn : 1 ≤ n
  · have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), sub_nat_ceil_div_two_eq 1]
    simp
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

private lemma le_four_mul_pow_three_add_three_mul_sq (k : ℕ) : k ≤ 4 * k ^ 3 + 3 * k ^ 2 := by
  rcases k with _ | k
  · simp
  · have h1 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow (by decide) (k + 1)
    omega

/-- Double-sum formula (scaled by `6`) for `∑_{j=1}^{2k} ∑_{i=1}^{j} (i - ⌈i / 2⌉)`. -/
theorem six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul (k : ℕ) :
    6 * (∑ j ∈ Finset.Icc 1 (2 * k), ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2))) =
      4 * k ^ 3 + 3 * k ^ 2 - k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_Icc_succ_top (by omega),
      Finset.sum_Icc_succ_top (by omega)]
    rw [sum_Icc_sub_ceil_div_two_two_mul_add_one,
      show (2 * k + 1) + 1 = 2 * (k + 1) by omega, sum_Icc_sub_ceil_div_two_two_mul]
    rw [mul_add, mul_add, ih]
    have hle := le_four_mul_pow_three_add_three_mul_sq k
    have hle' := le_four_mul_pow_three_add_three_mul_sq (k + 1)
    zify [hle, hle']
    ring

/-- Exact natural-number double sum `∑_{j=1}^{2k} ∑_{i=1}^{j} (i - ⌈i / 2⌉)`. -/
theorem sum_sum_Icc_sub_ceil_div_two_two_mul (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * k), ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2)) =
      (4 * k ^ 3 + 3 * k ^ 2 - k) / 6 := by
  rw [← six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul k, Nat.mul_div_right _ (by decide)]

/-- Rational double sum `∑_{j=1}^{2k} ∑_{i=1}^{j} (i - ⌈i / 2⌉)`. -/
theorem sum_sum_Icc_sub_ceil_div_two_two_mul_rat (k : ℕ) :
    ((∑ j ∈ Finset.Icc 1 (2 * k),
        ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2)) : ℕ) : ℚ) =
      (4 * (k : ℚ) ^ 3 + 3 * (k : ℚ) ^ 2 - k) / 6 := by
  have h := congrArg (Nat.cast (R := ℚ)) (six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul k)
  rw [Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub (le_four_mul_pow_three_add_three_mul_sq k)] at h
  rw [eq_div_iff (by norm_num : (6 : ℚ) ≠ 0), mul_comm, h]
  push_cast
  rfl

/-- Double-sum formula (scaled by `6`) for `∑_{j=1}^{2k+1} ∑_{i=1}^{j} (i - ⌈i / 2⌉)`. -/
theorem six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul_add_one (k : ℕ) :
    6 * (∑ j ∈ Finset.Icc 1 (2 * k + 1),
        ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2))) =
      4 * k ^ 3 + 9 * k ^ 2 + 5 * k := by
  rw [Finset.sum_Icc_succ_top (by omega), sum_Icc_sub_ceil_div_two_two_mul_add_one,
    mul_add, six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul]
  have hle := le_four_mul_pow_three_add_three_mul_sq k
  zify [hle]
  ring

/-- Exact natural-number double sum `∑_{j=1}^{2k+1} ∑_{i=1}^{j} (i - ⌈i / 2⌉)`. -/
theorem sum_sum_Icc_sub_ceil_div_two_two_mul_add_one (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (2 * k + 1), ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2)) =
      (4 * k ^ 3 + 9 * k ^ 2 + 5 * k) / 6 := by
  rw [← six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul_add_one k, Nat.mul_div_right _ (by decide)]

/-- Rational double sum `∑_{j=1}^{2k+1} ∑_{i=1}^{j} (i - ⌈i / 2⌉)`. -/
theorem sum_sum_Icc_sub_ceil_div_two_two_mul_add_one_rat (k : ℕ) :
    ((∑ j ∈ Finset.Icc 1 (2 * k + 1),
        ∑ i ∈ Finset.Icc 1 j, (i - Nat.ceil ((i : ℚ) / 2)) : ℕ) : ℚ) =
      (4 * (k : ℚ) ^ 3 + 9 * (k : ℚ) ^ 2 + 5 * k) / 6 := by
  have h := congrArg (Nat.cast (R := ℚ)) (six_mul_sum_sum_Icc_sub_ceil_div_two_two_mul_add_one k)
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  rw [eq_div_iff (by norm_num : (6 : ℚ) ≠ 0), mul_comm, h]
  push_cast
  rfl

end CeilingSums

/-! ### Monotonicity and block-decomposition helpers for `[{perm312, τ}, {perm312}]` -/

section BlockDecompositionHelpers

private lemma fin_revPerm_sq (n : ℕ) : (Fin.revPerm : Perm (Fin n)) ^ 2 = 1 := by
  ext i
  simp [pow_two, Fin.revPerm_apply]

/-- The identity permutation strongly avoids `312`. -/
theorem one_stronglyAvoids_perm312 (n : ℕ) : (1 : Perm (Fin n)).StronglyAvoids perm312 := by
  rw [stronglyAvoids_iff, one_pow]
  have h := bonaSmithPerm_avoidsPattern_perm312 (Nat.zero_le n)
  rw [bonaSmithPerm_zero_eq_one] at h
  exact ⟨h, h⟩

/-- The reverse permutation `Fin.revPerm` strongly avoids `312`. -/
theorem fin_revPerm_stronglyAvoids_perm312 (n : ℕ) :
    (Fin.revPerm : Perm (Fin n)).StronglyAvoids perm312 := by
  rw [stronglyAvoids_iff, fin_revPerm_sq]
  have h := bonaSmithPerm_avoidsPattern_perm312 (le_refl n)
  rw [bonaSmithPerm_n_eq_revPerm] at h
  exact ⟨h, (one_stronglyAvoids_perm312 n).1⟩

/-- A permutation on `Fin n` avoids `21` iff it is the identity permutation. -/
theorem avoidsPattern_perm21_iff_eq_one {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm21 ↔ ω = 1 := by
  constructor
  · intro h
    have hsm : StrictMono ω := by
      intro a b hab
      by_contra! hle
      have hba : ω b < ω a := lt_of_le_of_ne hle fun heq ↦ hab.ne (ω.injective heq.symm)
      apply h
      rw [containsPattern_iff_exists_orderEmbedding]
      refine ⟨OrderEmbedding.ofStrictMono
        (fun t : Fin perm21.size ↦ if t.val = 0 then a else b)
        (fun x y hxy ↦ by
          have hxv : x.val < 2 := x.isLt
          have hyv : y.val < 2 := y.isLt
          have hxyv : x.val < y.val := hxy
          have hx0 : x.val = 0 := by omega
          have hy1 : y.val = 1 := by omega
          simp [hx0, hy1, hab]),
        fun x y ↦ ?_⟩
      have hfin2 : ∀ z : Fin perm21.size, z = ⟨0, by decide⟩ ∨ z = ⟨1, by decide⟩ := fun z ↦ by
        have hz : z.val < 2 := z.isLt
        rcases (by omega : z.val = 0 ∨ z.val = 1) with h0 | h1
        · exact Or.inl (Fin.ext h0)
        · exact Or.inr (Fin.ext h1)
      rcases hfin2 x with rfl | rfl <;> rcases hfin2 y with rfl | rfl
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
      · exact iff_of_false (not_lt_of_gt hba) (by decide)
      · exact iff_of_true hba (by decide)
      · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    ext i
    exact congrArg Fin.val (congrFun hsm.eq_id i)
  · rintro rfl hc
    rw [containsPattern_iff_exists_orderEmbedding] at hc
    rcases hc with ⟨e, hiso⟩
    have hlt : e ⟨0, by decide⟩ < e ⟨1, by decide⟩ := e.strictMono (by decide)
    have hgt : (1 : Perm (Fin n)) (e ⟨1, by decide⟩) < (1 : Perm (Fin n)) (e ⟨0, by decide⟩) :=
      (hiso ⟨1, by decide⟩ ⟨0, by decide⟩).mpr (by decide)
    exact lt_asymm hlt hgt

/-- A permutation on `Fin n` avoids `12` iff it equals `Fin.revPerm`. -/
theorem avoidsPattern_perm12_iff_eq_revPerm {n : ℕ} (ω : Perm (Fin n)) :
    ω.AvoidsPattern perm12 ↔ ω = Fin.revPerm := by
  rw [← reverse_perm21, ← avoidsPattern_mul_revPerm_iff, avoidsPattern_perm21_iff_eq_one]
  constructor
  · intro h
    calc
      ω = ω * (Fin.revPerm * Fin.revPerm) := by
          rw [← pow_two, fin_revPerm_sq, mul_one]
      _ = (ω * Fin.revPerm) * Fin.revPerm := (mul_assoc _ _ _).symm
      _ = Fin.revPerm := by rw [h, one_mul]
  · rintro rfl
    rw [← pow_two, fin_revPerm_sq]

/-- Any pattern containing `21` is avoided by the identity permutation. -/
theorem one_avoidsPattern_of_perm21_le {n : ℕ} {τ : PatternPerm} (h : perm21 ≤ τ) :
    (1 : Perm (Fin n)).AvoidsPattern τ :=
  ((avoidsPattern_perm21_iff_eq_one (1 : Perm (Fin n))).mpr rfl).mono_right h

/-- Any pattern containing `12` is avoided by `Fin.revPerm`. -/
theorem fin_revPerm_avoidsPattern_of_perm12_le {n : ℕ} {τ : PatternPerm} (h : perm12 ≤ τ) :
    (Fin.revPerm : Perm (Fin n)).AvoidsPattern τ :=
  ((avoidsPattern_perm12_iff_eq_revPerm (Fin.revPerm : Perm (Fin n))).mpr rfl).mono_right h

/-- Any `231`-avoiding permutation on `Fin n` sending `n - 1` to `0` equals `Fin.revPerm`. -/
theorem perm_eq_fin_revPerm_of_avoidsPattern_perm231_of_last_eq_zero {n : ℕ} (hn : 0 < n)
    {ω : Perm (Fin n)} (hlast : ω ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = ⟨0, hn⟩)
    (h231 : ω.AvoidsPattern perm231) : ω = Fin.revPerm := by
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  have hanti : ∀ i j : Fin n, i < j → ω j < ω i := by
    intro i j hij
    by_cases hj : j = last
    · rw [hj, hlast]
      have hne : ω i ≠ ⟨0, hn⟩ := fun h ↦ (hij.trans_eq hj).ne (ω.injective (h.trans hlast.symm))
      exact Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv))
    · have hjlt : j < last := lt_of_le_of_ne (Nat.le_pred_of_lt j.isLt) hj
      have hne : ω j ≠ ω i := fun h ↦ hij.ne (ω.injective h.symm)
      by_contra! hle
      have hij_val : ω i < ω j := lt_of_le_of_ne hle hne.symm
      have hlast_lt : ω last < ω i := by
        rw [hlast]
        have hne' : ω i ≠ ⟨0, hn⟩ := fun h ↦
          (hij.trans hjlt).ne (ω.injective (h.trans hlast.symm))
        exact Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hne' (Fin.ext hv))
      exact (avoidsPattern_perm231_iff ω).mp h231 i j last hij hjlt ⟨hlast_lt, hij_val⟩
  rw [← avoidsPattern_perm12_iff_eq_revPerm]
  intro hc
  rw [containsPattern_iff_exists_orderEmbedding] at hc
  rcases hc with ⟨e, hiso⟩
  have h01 : (⟨0, by decide⟩ : Fin perm12.size) < ⟨1, by decide⟩ := by decide
  have he01 : e ⟨0, by decide⟩ < e ⟨1, by decide⟩ := e.strictMono h01
  have hlt : ω (e ⟨0, by decide⟩) < ω (e ⟨1, by decide⟩) :=
    (hiso ⟨0, by decide⟩ ⟨1, by decide⟩).mpr (by decide)
  exact not_lt_of_gt (hanti (e ⟨0, by decide⟩) (e ⟨1, by decide⟩) he01) hlt

/-- For `3 ≤ n`, no strongly `312`-avoiding permutation on `Fin n` ending in `0` can avoid `321`.
-/
theorem not_stronglyAvoids_perm312_of_avoidsPattern_perm321_of_last_eq_zero {n : ℕ} (hn3 : 3 ≤ n)
    {ω : Perm (Fin n)}
    (hlast : ω ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ = ⟨0, by omega⟩)
    (hs : ω.StronglyAvoids perm312) : ¬ ω.AvoidsPattern perm321 := by
  obtain ⟨k, hk, hn2k, rfl⟩ :=
    (stronglyAvoids_perm312_last_eq_zero_iff (by omega) hlast).mp hs
  exact bonaSmithPerm_containsPattern_perm321 hn3 hk hn2k

/-- Pattern avoidance of `σ.directSum μ` restricts to the left summand `σ`. -/
theorem avoidsPattern_of_directSum_left {l m : ℕ} {σ : Perm (Fin l)} {μ : Perm (Fin m)}
    {π : PatternPerm} (h : (σ.directSum μ).AvoidsPattern π) : σ.AvoidsPattern π := by
  intro hc
  apply h
  rw [containsPattern_iff_exists_orderEmbedding] at hc ⊢
  rcases hc with ⟨e, hiso⟩
  refine ⟨e.trans (Fin.castAddOrderEmb m), fun i j ↦ ?_⟩
  change (σ.directSum μ) (Fin.castAdd m (e i)) < (σ.directSum μ) (Fin.castAdd m (e j)) ↔
    π.perm i < π.perm j
  rw [directSum_apply_castAdd, directSum_apply_castAdd, (Fin.strictMono_castAdd m).lt_iff_lt]
  exact hiso i j

/-- Pattern avoidance of `σ.directSum μ` restricts to the right summand `μ`. -/
theorem avoidsPattern_of_directSum_right {l m : ℕ} {σ : Perm (Fin l)} {μ : Perm (Fin m)}
    {π : PatternPerm} (h : (σ.directSum μ).AvoidsPattern π) : μ.AvoidsPattern π := by
  intro hc
  apply h
  rw [containsPattern_iff_exists_orderEmbedding] at hc ⊢
  rcases hc with ⟨e, hiso⟩
  refine ⟨e.trans (Fin.natAddOrderEmb l), fun i j ↦ ?_⟩
  change (σ.directSum μ) (Fin.natAdd l (e i)) < (σ.directSum μ) (Fin.natAdd l (e j)) ↔
    π.perm i < π.perm j
  rw [directSum_apply_natAdd, directSum_apply_natAdd, Fin.natAdd_lt_natAdd_iff]
  exact hiso i j

/-- Direct sum with `Perm (Fin 0)` on the right identifies with `permCongrCast`. -/
theorem directSum_fin_zero_right {n : ℕ} (σ : Perm (Fin n)) (μ : Perm (Fin 0)) :
    σ.directSum μ = permCongrCast (Nat.add_zero n).symm σ := by
  ext x
  rw [directSum_apply_lt σ μ (by simp)]
  rfl

/-- Direct sum with `Perm (Fin 0)` on the right preserves pattern avoidance. -/
theorem avoidsPattern_directSum_fin_zero_right {n : ℕ} (σ : Perm (Fin n)) (μ : Perm (Fin 0))
    (π : PatternPerm) : (σ.directSum μ).AvoidsPattern π ↔ σ.AvoidsPattern π := by
  rw [directSum_fin_zero_right, avoidsPattern_permCongrCast_iff]

/-- Any permutation on `Fin 2` sending `Fin.last 1` to `0` equals `Fin.revPerm`. -/
theorem perm_fin2_eq_revPerm_of_last_eq_zero {σ : Perm (Fin 2)} (hlast : σ (Fin.last 1) = 0) :
    σ = Fin.revPerm := by
  ext i
  fin_cases i
  · have hne : σ 0 ≠ 0 := fun h ↦ absurd (σ.injective (h.trans hlast.symm)) (by decide)
    have hlt : (σ 0).val < 2 := (σ 0).isLt
    have hv : (σ 0).val ≠ 0 := fun h ↦ hne (Fin.ext h)
    change (σ 0).val = (Fin.revPerm 0).val
    simp [Fin.revPerm_apply]
    omega
  · simpa [Fin.revPerm_apply] using hlast

private lemma chainAvoidingCountAt_312_pair_mem_iff {n : ℕ} (p : Fin n) (τ : PatternPerm)
    (ω : Perm (Fin n)) :
    ω ∈ chainAvoidingSetAt n p [{perm312, τ}, {perm312}] ↔
      (ω.AvoidsPattern perm312 ∧ ω p = ⟨0, p.pos⟩) ∧
        ω.StronglyAvoids perm312 ∧ ω.AvoidsPattern τ := by
  rw [mem_chainAvoidingSetAt, chainAvoids_pair_iff, stronglyAvoids_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  tauto

/-- Block-decomposition count identity via `avoidsPerm312AtEquiv` for
`chainAvoidingCountAt n p [{perm312, τ}, {perm312}]`. -/
theorem chainAvoidingCountAt_312_pair_eq_card {n : ℕ} (p : Fin n) (τ : PatternPerm) :
    chainAvoidingCountAt n p [{perm312, τ}, {perm312}] =
      (Finset.univ.filter fun x :
          {σ : Perm (Fin (p.val + 1)) // σ.StronglyAvoids perm312 ∧ σ (Fin.last p.val) = 0} ×
            {μ : Perm (Fin (n - 1 - p.val)) // μ.StronglyAvoids perm312} ↦
        (x.1.1.directSum x.2.1).AvoidsPattern τ).card := by
  rw [chainAvoidingCountAt_def]
  have hn : (p.val + 1) + (n - 1 - p.val) = n := by have := p.isLt; omega
  refine Finset.card_bij
    (fun ω hω ↦
      let hmem := (chainAvoidingCountAt_312_pair_mem_iff p τ ω).mp hω
      let y := avoidsPerm312AtEquiv n p ⟨ω, hmem.1⟩
      have hback : permCongrCast hn (y.1.1.directSum y.2.1) = ω := by
        have hsymm :=
          congrArg Subtype.val ((avoidsPerm312AtEquiv n p).symm_apply_apply ⟨ω, hmem.1⟩)
        rwa [avoidsPerm312AtEquiv_symm_apply] at hsymm
      have hstrong : (y.1.1.directSum y.2.1).StronglyAvoids perm312 := by
        rw [← stronglyAvoids_permCongrCast_iff hn, hback]
        exact hmem.2.1
      have hboth := (stronglyAvoids_perm312_directSum_iff y.1.1 y.2.1).mp hstrong
      (⟨y.1.1, hboth.1, y.1.2.2⟩, ⟨y.2.1, hboth.2⟩)) ?_ ?_ ?_
  · intro ω hω
    have hmem := (chainAvoidingCountAt_312_pair_mem_iff p τ ω).mp hω
    let y := avoidsPerm312AtEquiv n p ⟨ω, hmem.1⟩
    have hback : permCongrCast hn (y.1.1.directSum y.2.1) = ω := by
      have hsymm :=
        congrArg Subtype.val ((avoidsPerm312AtEquiv n p).symm_apply_apply ⟨ω, hmem.1⟩)
      rwa [avoidsPerm312AtEquiv_symm_apply] at hsymm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← avoidsPattern_permCongrCast_iff hn, hback]
    exact hmem.2.2
  · intro ω₁ hω₁ ω₂ hω₂ heq
    have h1 := (chainAvoidingCountAt_312_pair_mem_iff p τ ω₁).mp hω₁
    have h2 := (chainAvoidingCountAt_312_pair_mem_iff p τ ω₂).mp hω₂
    have hy1 : (avoidsPerm312AtEquiv n p ⟨ω₁, h1.1⟩).1.1 =
        (avoidsPerm312AtEquiv n p ⟨ω₂, h2.1⟩).1.1 :=
      congrArg (fun z ↦ z.1.1) heq
    have hy2 : (avoidsPerm312AtEquiv n p ⟨ω₁, h1.1⟩).2.1 =
        (avoidsPerm312AtEquiv n p ⟨ω₂, h2.1⟩).2.1 :=
      congrArg (fun z ↦ z.2.1) heq
    have hp : avoidsPerm312AtEquiv n p ⟨ω₁, h1.1⟩ = avoidsPerm312AtEquiv n p ⟨ω₂, h2.1⟩ :=
      Prod.ext (Subtype.ext hy1) (Subtype.ext hy2)
    exact congrArg Subtype.val ((avoidsPerm312AtEquiv n p).injective hp)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    let y : {σ : Perm (Fin (p.val + 1)) // σ.AvoidsPattern perm312 ∧ σ (Fin.last p.val) = 0} ×
        {μ : Perm (Fin (n - 1 - p.val)) // μ.AvoidsPattern perm312} :=
      (⟨x.1.1, x.1.2.1.1, x.1.2.2⟩, ⟨x.2.1, x.2.2.1⟩)
    let ω := ((avoidsPerm312AtEquiv n p).symm y).1
    have hω_prop := ((avoidsPerm312AtEquiv n p).symm y).2
    have hω_eq : ω = permCongrCast hn (x.1.1.directSum x.2.1) := by
      simp [ω, y]
    have hstrong : ω.StronglyAvoids perm312 := by
      rw [hω_eq, stronglyAvoids_permCongrCast_iff, stronglyAvoids_perm312_directSum_iff]
      exact ⟨x.1.2.1, x.2.2⟩
    have hτ : ω.AvoidsPattern τ := by
      rwa [hω_eq, avoidsPattern_permCongrCast_iff]
    refine ⟨ω, (chainAvoidingCountAt_312_pair_mem_iff p τ ω).mpr ⟨hω_prop, hstrong, hτ⟩, ?_⟩
    have happ := (avoidsPerm312AtEquiv n p).apply_symm_apply y
    have h1 : (avoidsPerm312AtEquiv n p ⟨ω, hω_prop⟩).1.1 = x.1.1 :=
      congrArg (fun z ↦ z.1.1) happ
    have h2 : (avoidsPerm312AtEquiv n p ⟨ω, hω_prop⟩).2.1 = x.2.1 :=
      congrArg (fun z ↦ z.2.1) happ
    exact Prod.ext (Subtype.ext h1) (Subtype.ext h2)

private lemma avoidsPattern_one_directSum_iff {m : ℕ} (μ : Perm (Fin m)) {τ : PatternPerm}
    (hτ : τ.perm ⟨0, τ.size_pos⟩ ≠ ⟨0, τ.size_pos⟩) :
    ((1 : Perm (Fin 1)).directSum μ).AvoidsPattern τ ↔ μ.AvoidsPattern τ := by
  refine ⟨avoidsPattern_of_directSum_right, fun hμ hc ↦ ?_⟩
  rw [containsPattern_iff_exists_orderEmbedding] at hc
  rcases hc with ⟨e, hiso⟩
  by_cases h0 : (e ⟨0, τ.size_pos⟩).val = 0
  · let t₀ : Fin τ.size := ⟨0, τ.size_pos⟩
    have het₀ : e t₀ = Fin.castAdd m 0 := Fin.ext h0
    have hval0 : ((1 : Perm (Fin 1)).directSum μ) (e t₀) = 0 := by
      rw [het₀, directSum_apply_castAdd]
      rfl
    let j : Fin τ.size := τ.perm.symm ⟨0, τ.size_pos⟩
    have hjne : j ≠ t₀ := fun h ↦ hτ (by
      have hjv : τ.perm j = ⟨0, τ.size_pos⟩ := Equiv.apply_symm_apply τ.perm ⟨0, τ.size_pos⟩
      change τ.perm t₀ = ⟨0, τ.size_pos⟩
      rw [← h]; exact hjv)
    have hlt : t₀ < j := Fin.lt_def.mpr (Nat.pos_of_ne_zero fun hv ↦ hjne (Fin.ext hv))
    have hlt_img : ((1 : Perm (Fin 1)).directSum μ) (e t₀) <
        ((1 : Perm (Fin 1)).directSum μ) (e j) := by
      rw [hval0]
      exact Fin.pos_iff_ne_zero.mpr fun h ↦
        hlt.ne (e.injective (((1 : Perm (Fin 1)).directSum μ).injective (hval0.trans h.symm)))
    have hτlt : τ.perm t₀ < τ.perm j := (hiso t₀ j).mp hlt_img
    have hjv : τ.perm j = ⟨0, τ.size_pos⟩ := Equiv.apply_symm_apply τ.perm ⟨0, τ.size_pos⟩
    rw [hjv] at hτlt
    exact Nat.not_lt_zero _ hτlt
  · have hge : ∀ t : Fin τ.size, 1 ≤ (e t).val := fun t ↦ by
      have hle : (e ⟨0, τ.size_pos⟩).val ≤ (e t).val :=
        e.monotone (Fin.le_def.mpr (Nat.zero_le t.val))
      omega
    apply hμ
    rw [containsPattern_iff_exists_orderEmbedding]
    refine ⟨OrderEmbedding.ofStrictMono
      (fun t ↦ ⟨(e t).val - 1, by have := (e t).isLt; have := hge t; omega⟩)
      (fun a b hab ↦ Fin.lt_def.mpr (by
        have heab : (e a).val < (e b).val := e.strictMono hab
        have ha := hge a
        dsimp; omega)), fun a b ↦ ?_⟩
    have he := hiso a b
    change ((1 : Perm (Fin 1)).directSum μ) (e a) <
      ((1 : Perm (Fin 1)).directSum μ) (e b) ↔ τ.perm a < τ.perm b at he
    rw [directSum_apply_ge (1 : Perm (Fin 1)) μ (hge a),
      directSum_apply_ge (1 : Perm (Fin 1)) μ (hge b), Fin.natAdd_lt_natAdd_iff] at he
    exact he

/-- Whenever `0 < n` and `τ` does not fix `0` at index `0`, the count of
`[{perm312, τ}, {perm312}]`-chain-avoiding permutations on `Fin n` with `ω 0 = 0` equals
`chainAvoidingCount (n - 1)`. -/
theorem chainAvoidingCountAt_zero_312_pair_of_perm_zero_ne_zero {n : ℕ} (hn : 0 < n)
    {τ : PatternPerm} (hτ : τ.perm ⟨0, τ.size_pos⟩ ≠ ⟨0, τ.size_pos⟩) :
    chainAvoidingCountAt n ⟨0, hn⟩ [{perm312, τ}, {perm312}] =
      chainAvoidingCount (n - 1) [{perm312, τ}, {perm312}] := by
  rw [chainAvoidingCountAt_312_pair_eq_card ⟨0, hn⟩ τ, chainAvoidingCount_def]
  have hlen : n - 1 - (⟨0, hn⟩ : Fin n).val = n - 1 := by simp
  refine Finset.card_bij
    (fun x _ ↦ permCongrCast hlen x.2.1) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hx1 : x.1.1 = 1 := by
      ext i
      have hi : i.val < 1 := i.isLt
      have hvi : (x.1.1 i).val < 1 := (x.1.1 i).isLt
      omega
    have hμτ : x.2.1.AvoidsPattern τ := by
      rw [hx1] at hx
      exact (avoidsPattern_one_directSum_iff x.2.1 hτ).mp hx
    rw [mem_chainAvoidingSet, chainAvoids_permCongrCast_iff, chainAvoids_pair_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    exact ⟨⟨x.2.2.1, hμτ⟩, x.2.2.2⟩
  · intro x₁ _ x₂ _ heq
    have h1 : x₁.1 = x₂.1 := Subtype.ext (by
      ext i
      have hi : i.val < 1 := i.isLt
      have hv1 : (x₁.1.1 i).val < 1 := (x₁.1.1 i).isLt
      have hv2 : (x₂.1.1 i).val < 1 := (x₂.1.1 i).isLt
      omega)
    have h2 : x₁.2 = x₂.2 := Subtype.ext ((permCongrCast hlen).injective heq)
    exact Prod.ext h1 h2
  · intro μ hμ
    rw [mem_chainAvoidingSet, chainAvoids_pair_iff] at hμ
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hμ
    let μ' : Perm (Fin (n - 1 - (⟨0, hn⟩ : Fin n).val)) := permCongrCast hlen.symm μ
    have hμ's : μ'.StronglyAvoids perm312 :=
      (stronglyAvoids_permCongrCast_iff hlen.symm μ perm312).mpr ⟨hμ.1.1, hμ.2⟩
    have hμ'τ : μ'.AvoidsPattern τ :=
      (avoidsPattern_permCongrCast_iff hlen.symm μ τ).mpr hμ.1.2
    refine ⟨(⟨1, one_stronglyAvoids_perm312 _, Fin.ext rfl⟩, ⟨μ', hμ's⟩), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (avoidsPattern_one_directSum_iff μ' hτ).mpr hμ'τ
    · ext i
      simp [μ']

/-- Whenever every Bóna–Smith permutation `bonaSmithPerm n k hk` (`1 ≤ k`, `n ≤ 2 * k`) avoids `τ`,
the count of `[{perm312, τ}, {perm312}]`-chain-avoiding permutations ending in `0` equals
`if n = 1 then 1 else n - Nat.ceil ((n : ℚ) / 2)`. -/
theorem chainAvoidingCountAt_last_312_pair_eq_sub_ceil {n : ℕ} (hn : 0 < n) {τ : PatternPerm}
    (hτ : ∀ (k : ℕ) (hk : k ≤ n), 1 ≤ k → n ≤ 2 * k →
      (bonaSmithPerm n k hk).AvoidsPattern τ) :
    chainAvoidingCountAt n ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ [{perm312, τ}, {perm312}] =
      if n = 1 then 1 else n - Nat.ceil ((n : ℚ) / 2) := by
  rw [← chainAvoidingCountAt_last_strongly312 hn]
  rw [chainAvoidingCountAt_def, chainAvoidingCountAt_def]
  congr 1
  ext ω
  simp only [mem_chainAvoidingSetAt, chainAvoids_pair_iff,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq, ← stronglyAvoids_iff]
  constructor
  · rintro ⟨⟨⟨h312, _⟩, hsq312⟩, hlast⟩
    exact ⟨⟨h312, hsq312⟩, hlast⟩
  · rintro ⟨hs, hlast⟩
    obtain ⟨k, hk, hn2k, rfl⟩ := (stronglyAvoids_perm312_last_eq_zero_iff hn hlast).mp hs
    have hk1 : 1 ≤ k := by omega
    exact ⟨⟨⟨hs.1, hτ k hk hk1 hn2k⟩, hs.2⟩, hlast⟩

/-- There is a unique `S`-chain-avoiding permutation of length `0` for every chain list `S`. -/
theorem chainAvoidingCount_zero (S : List (Finset PatternPerm)) : chainAvoidingCount 0 S = 1 := by
  rw [chainAvoidingCount_def]
  have hset : chainAvoidingSet 0 S = Finset.univ := by
    ext ω
    simp only [mem_chainAvoidingSet, chainAvoids_def, Finset.mem_univ, iff_true]
    intro i π _
    exact avoidsPattern_zero _ π
  rw [hset, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_zero]

/-- On `Fin 0`, `chainAvoidingCount 0 [{perm312, τ}, {perm312}] = 1` for every pattern `τ`. -/
theorem chainAvoidingCount_empty (τ : PatternPerm) :
    chainAvoidingCount 0 [{perm312, τ}, {perm312}] = 1 :=
  chainAvoidingCount_zero _

/-- On `Fin 1`, `chainAvoidingCount 1 [{perm312, τ}, {perm312}] = 1` whenever `1 < τ.size`. -/
theorem chainAvoidingCount_one_pair {τ : PatternPerm} (hτ : 1 < τ.size) :
    chainAvoidingCount 1 [{perm312, τ}, {perm312}] = 1 := by
  rw [chainAvoidingCount_def]
  have hset : chainAvoidingSet 1 [{perm312, τ}, {perm312}] = Finset.univ := by
    ext ω
    simp only [mem_chainAvoidingSet, chainAvoids_pair_iff, Finset.mem_insert,
      Finset.mem_singleton, forall_eq_or_imp, forall_eq, Finset.mem_univ, iff_true]
    exact ⟨⟨avoidsPattern_of_lt ω (by decide), avoidsPattern_of_lt ω hτ⟩,
      avoidsPattern_of_lt _ (by decide)⟩
  rw [hset, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, Nat.factorial_one]

end BlockDecompositionHelpers

end Papers.arxiv_2404_01597
