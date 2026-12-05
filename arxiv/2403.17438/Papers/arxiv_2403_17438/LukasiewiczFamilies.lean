module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Selig, Haoyue Zhu, "Parking functions and {\L}ukasiewicz paths", arXiv:2403.17438,
   https://arxiv.org/abs/2403.17438, DOI: https://doi.org/10.47443/dml.2024.070. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2403_17438.LukasiewiczStats

/-!
# Prime Łukasiewicz Paths and `$1$-Motzkin` Paths

This module formalizes the specialised lattice-path families studied in Section 3 of Selig and
Zhu (`arXiv:2403.17438`):
1. **Prime Łukasiewicz paths**:
   Łukasiewicz paths staying strictly above the horizontal axis at all intermediate vertices
   `0 < k < n`, their explicit bijection `primeLukEquivPredLuk` with `LukasiewiczPath (n - 1)`
   obtained by decrementing the first step by `1` and deleting the final `-1` step, and Catalan
   enumeration `catalan (n - 1)`.
2. **`$1$-Motzkin` paths**: Motzkin paths of
   maximum height at most `1`, equivalence with height-bounded Łukasiewicz paths, the height-profile
   subset bijection `oneMotzkinEquivFinset` with `Finset (Fin (n - 1))`, and enumeration
   `2 ^ (n - 1)`.
3. **Benchmark examples**: non-primality of the Figure 3 path `fig3Example` and the Figure 7
   prime Łukasiewicz path `fig7PrimeExample` of length `8`.

## Main declarations

* **Prime Łukasiewicz paths**:
  `Papers.arxiv_2403_17438.IsPrimeLukasiewiczPath`,
  `Papers.arxiv_2403_17438.isPrimeLukasiewiczPath_def`,
  `Papers.arxiv_2403_17438.isPrimeLukasiewiczPath_iff`,
  `Papers.arxiv_2403_17438.instDecidableIsPrimeLukasiewiczPath`,
  `Papers.arxiv_2403_17438.isPrimeLukasiewiczPath_empty`,
  `Papers.arxiv_2403_17438.isPrimeLukasiewiczPath_horizOne`,
  `Papers.arxiv_2403_17438.isPrimeLukasiewiczPath_cast`,
  `Papers.arxiv_2403_17438.PrimeLukasiewiczPath`,
  `Papers.arxiv_2403_17438.PrimeLukasiewiczPath.ext`,
  `Papers.arxiv_2403_17438.one_le_steps_zero_prime`,
  `Papers.arxiv_2403_17438.prefixHeight_sub_one_prime`,
  `Papers.arxiv_2403_17438.steps_sub_one_prime`,
  `Papers.arxiv_2403_17438.primeLukEquivPredLuk`,
  `Papers.arxiv_2403_17438.steps_primeLukEquivPredLuk`,
  `Papers.arxiv_2403_17438.steps_primeLukEquivPredLuk_symm`,
  `Papers.arxiv_2403_17438.card_primeLukasiewiczPath`.
* **`$1$-Motzkin` paths**:
  `Papers.arxiv_2403_17438.steps_le_one_of_lukHeight_le_one`,
  `Papers.arxiv_2403_17438.OneMotzkinPath`,
  `Papers.arxiv_2403_17438.OneMotzkinPath.ext`,
  `Papers.arxiv_2403_17438.oneMotzkinEquivHeightLeOne`,
  `Papers.arxiv_2403_17438.coe_oneMotzkinEquivHeightLeOne`,
  `Papers.arxiv_2403_17438.coe_oneMotzkinEquivHeightLeOne_symm`,
  `Papers.arxiv_2403_17438.finsetHeightProfile`,
  `Papers.arxiv_2403_17438.finsetHeightProfile_def`,
  `Papers.arxiv_2403_17438.finsetHeightProfile_zero`,
  `Papers.arxiv_2403_17438.finsetHeightProfile_self`,
  `Papers.arxiv_2403_17438.oneMotzkinEquivFinset`,
  `Papers.arxiv_2403_17438.oneMotzkinEquivFinset_apply`,
  `Papers.arxiv_2403_17438.card_oneMotzkinPath`.
* **Benchmark examples**:
  `Papers.arxiv_2403_17438.not_isPrimeLukasiewiczPath_fig3Example`,
  `Papers.arxiv_2403_17438.fig7PrimeExample`,
  `Papers.arxiv_2403_17438.fig7PrimeExample_steps`,
  `Papers.arxiv_2403_17438.steps_primeLukEquivPredLuk_fig7PrimeExample`.

## Source correspondence

* , , ,
  : `IsPrimeLukasiewiczPath`, `PrimeLukasiewiczPath`,
  `one_le_steps_zero_prime`, `prefixHeight_sub_one_prime`, `steps_sub_one_prime`,
  `primeLukEquivPredLuk`, `card_primeLukasiewiczPath`, `fig7PrimeExample`,
  `steps_primeLukEquivPredLuk_fig7PrimeExample`.
* , : `steps_le_one_of_lukHeight_le_one`,
  `OneMotzkinPath`, `oneMotzkinEquivHeightLeOne`, `finsetHeightProfile`, `oneMotzkinEquivFinset`,
  `card_oneMotzkinPath`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_17438

open Finset

private theorem sum_ite_lt_succ {m k : ℕ} (hk : k < m) (f : Fin m → ℤ) :
    (∑ i : Fin m, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin m, if (i : ℕ) < k then f i else 0) + f ⟨k, hk⟩ := by
  rw [show (∑ i : Fin m, if (i : ℕ) < k + 1 then f i else 0) =
      (∑ i : Fin m, if (i : ℕ) < k then f i else 0) +
        ∑ i : Fin m, if i = ⟨k, hk⟩ then f i else 0 from by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases lt_trichotomy (i : ℕ) k with h1 | h2 | h3
    · simp [h1, Nat.lt_succ_of_lt h1, Fin.ext_iff, Nat.ne_of_lt h1]
    · simp [h2, Fin.ext_iff]
    · simp [show ¬ (i : ℕ) < k by omega, show ¬ (i : ℕ) < k + 1 by omega, Fin.ext_iff,
        Nat.ne_of_gt h3],
    Finset.sum_ite_eq']
  simp

private theorem sum_ite_lt_one {m : ℕ} (hm : 0 < m) (f : Fin m → ℤ) :
    (∑ i : Fin m, if (i : ℕ) < 1 then f i else 0) = f ⟨0, hm⟩ := by
  rw [Finset.sum_eq_single ⟨0, hm⟩]
  · simp
  · intro i _ hne
    have hval : (i : ℕ) ≠ 0 := fun hv ↦ hne (Fin.ext hv)
    simp [show ¬ (i : ℕ) < 1 by omega]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private theorem sum_ite_lt_last {m : ℕ} (hm : 0 < m) (f : Fin m → ℤ) :
    (∑ i : Fin m, f i) =
      (∑ i : Fin m, if (i : ℕ) < m - 1 then f i else 0) + f ⟨m - 1, by omega⟩ := by
  have htot : (∑ i : Fin m, f i) = ∑ i : Fin m, if (i : ℕ) < (m - 1) + 1 then f i else 0 :=
    Finset.sum_congr rfl fun i _ ↦
      (ite_eq_left_iff.mpr fun h ↦ absurd (by omega : (i : ℕ) < (m - 1) + 1) h).symm
  rw [htot, sum_ite_lt_succ (by omega)]

/-! ### 1. Prime Łukasiewicz Paths -/

/-- A Łukasiewicz path `ℓ` of length `n` is **prime** if it stays strictly above the horizontal
axis at every intermediate vertex `0 < k < n`. -/
def IsPrimeLukasiewiczPath {n : ℕ} (ℓ : LukasiewiczPath n) : Prop :=
  ∀ k : ℕ, 0 < k → k < n → 0 < ℓ.prefixHeight k

/-- Definitional unfolding of `IsPrimeLukasiewiczPath`. -/
theorem isPrimeLukasiewiczPath_def {n : ℕ} (ℓ : LukasiewiczPath n) :
    IsPrimeLukasiewiczPath ℓ = (∀ k : ℕ, 0 < k → k < n → 0 < ℓ.prefixHeight k) := by
  rfl

/-- Characterization of `IsPrimeLukasiewiczPath`. -/
theorem isPrimeLukasiewiczPath_iff {n : ℕ} {ℓ : LukasiewiczPath n} :
    IsPrimeLukasiewiczPath ℓ ↔ ∀ k : ℕ, 0 < k → k < n → 0 < ℓ.prefixHeight k := by
  rfl

/-- Decidability instance for `IsPrimeLukasiewiczPath`. -/
instance instDecidableIsPrimeLukasiewiczPath {n : ℕ} (ℓ : LukasiewiczPath n) :
    Decidable (IsPrimeLukasiewiczPath ℓ) :=
  decidable_of_iff (∀ k : Fin n, 0 < k.1 → 0 < ℓ.prefixHeight k.1)
    ⟨fun h ↦ isPrimeLukasiewiczPath_iff.mpr fun j hj0 hjn ↦ h ⟨j, hjn⟩ hj0,
     fun h k hk0 ↦ isPrimeLukasiewiczPath_iff.mp h k.1 hk0 k.isLt⟩

@[simp]
theorem isPrimeLukasiewiczPath_empty : IsPrimeLukasiewiczPath LukasiewiczPath.empty := by
  rw [isPrimeLukasiewiczPath_iff]
  intro k _ hk
  omega

@[simp]
theorem isPrimeLukasiewiczPath_horizOne : IsPrimeLukasiewiczPath LukasiewiczPath.horizOne := by
  rw [isPrimeLukasiewiczPath_iff]
  intro k hk0 hk1
  omega

@[simp, grind =]
theorem isPrimeLukasiewiczPath_cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (ℓ : LukasiewiczPath n₁) :
    IsPrimeLukasiewiczPath (ℓ.cast h) ↔ IsPrimeLukasiewiczPath ℓ := by
  subst h
  rw [LukasiewiczPath.cast_rfl]

/-- The type of prime Łukasiewicz paths of length `n`. -/
abbrev PrimeLukasiewiczPath (n : ℕ) : Type :=
  { ℓ : LukasiewiczPath n // IsPrimeLukasiewiczPath ℓ }

/-- Step-sequence extensionality for `PrimeLukasiewiczPath`. -/
@[ext]
theorem PrimeLukasiewiczPath.ext {n : ℕ} {ℓ₁ ℓ₂ : PrimeLukasiewiczPath n}
    (h : ℓ₁.1.steps = ℓ₂.1.steps) : ℓ₁ = ℓ₂ :=
  Subtype.ext (LukasiewiczPath.ext h)

/-- Every prime Łukasiewicz path of length `n ≥ 2` begins with an upward step of size at least
`1`. -/
theorem one_le_steps_zero_prime {n : ℕ} (hn : 2 ≤ n) (ℓ : PrimeLukasiewiczPath n) :
    1 ≤ ℓ.1.steps ⟨0, by omega⟩ := by
  have hpos : 0 < ℓ.1.prefixHeight 1 := (isPrimeLukasiewiczPath_iff.mp ℓ.2) 1 (by omega) (by omega)
  have hsucc := ℓ.1.intCast_prefixHeight_succ (k := 0) (by omega)
  simp only [LukasiewiczPath.prefixHeight_zero, Nat.cast_zero, zero_add] at hsucc
  omega

/-- Every prime Łukasiewicz path of length `n ≥ 2` stands at height `1` immediately before its
final step. -/
theorem prefixHeight_sub_one_prime {n : ℕ} (hn : 2 ≤ n) (ℓ : PrimeLukasiewiczPath n) :
    ℓ.1.prefixHeight (n - 1) = 1 := by
  have hpos : 0 < ℓ.1.prefixHeight (n - 1) :=
    (isPrimeLukasiewiczPath_iff.mp ℓ.2) (n - 1) (by omega) (by omega)
  have hsucc := ℓ.1.intCast_prefixHeight_succ (k := n - 1) (by omega)
  have hlast : (n - 1) + 1 = n := by omega
  rw [hlast, ℓ.1.prefixHeight_self, Nat.cast_zero] at hsucc
  have hge := ℓ.1.step_ge ⟨n - 1, by omega⟩
  omega

/-- The final step of every prime Łukasiewicz path of length `n ≥ 2` is a down step `-1`. -/
theorem steps_sub_one_prime {n : ℕ} (hn : 2 ≤ n) (ℓ : PrimeLukasiewiczPath n) :
    ℓ.1.steps ⟨n - 1, by omega⟩ = -1 := by
  have hh := prefixHeight_sub_one_prime hn ℓ
  have hsucc := ℓ.1.intCast_prefixHeight_succ (k := n - 1) (by omega)
  have hlast : (n - 1) + 1 = n := by omega
  rw [hlast, ℓ.1.prefixHeight_self, hh] at hsucc
  omega

private theorem sum_prefix_primeLukToPred {n : ℕ} (hn : 2 ≤ n) (ℓ : PrimeLukasiewiczPath n)
    {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n - 1) :
    (∑ i : Fin (n - 1),
      if (i : ℕ) < k then
        (if (i : ℕ) = 0 then ℓ.1.steps ⟨0, by omega⟩ - 1 else ℓ.1.steps ⟨i.1, by omega⟩)
      else 0) =
      (ℓ.1.prefixHeight k : ℤ) - 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [sum_ite_lt_one (by omega : 0 < n - 1)]
      have hsucc := ℓ.1.intCast_prefixHeight_succ (k := 0) (by omega)
      simp only [LukasiewiczPath.prefixHeight_zero, Nat.cast_zero, zero_add] at hsucc
      dsimp
      omega
    · rw [sum_ite_lt_succ (by omega : m < n - 1)]
      simp only [Nat.ne_of_gt hmpos, ↓reduceIte]
      rw [ih hmpos (by omega)]
      have hsucc := ℓ.1.intCast_prefixHeight_succ (k := m) (by omega)
      omega

private def primeLukToPred {n : ℕ} (hn : 2 ≤ n) (ℓ : PrimeLukasiewiczPath n) :
    LukasiewiczPath (n - 1) where
  steps i := if (i : ℕ) = 0 then ℓ.1.steps ⟨0, by omega⟩ - 1 else ℓ.1.steps ⟨i.1, by omega⟩
  step_ge i := by
    split_ifs with hi0
    · have h0 := one_le_steps_zero_prime hn ℓ
      omega
    · exact ℓ.1.step_ge ⟨i.1, by omega⟩
  prefix_nonneg k hk := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [sum_prefix_primeLukToPred hn ℓ hk0 hk]
      have hpos : 0 < ℓ.1.prefixHeight k := (isPrimeLukasiewiczPath_iff.mp ℓ.2) k hk0 (by omega)
      omega
  final_zero := by
    have htot :
        (∑ i : Fin (n - 1),
          if (i : ℕ) = 0 then ℓ.1.steps ⟨0, by omega⟩ - 1 else ℓ.1.steps ⟨i.1, by omega⟩) =
          ∑ i : Fin (n - 1),
            if (i : ℕ) < n - 1 then
              (if (i : ℕ) = 0 then ℓ.1.steps ⟨0, by omega⟩ - 1 else ℓ.1.steps ⟨i.1, by omega⟩)
            else 0 :=
      Finset.sum_congr rfl fun i _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h).symm
    rw [htot, sum_prefix_primeLukToPred hn ℓ (by omega) le_rfl, prefixHeight_sub_one_prime hn ℓ]
    simp

private def predLukToPrimeSteps {n : ℕ} (hn : 2 ≤ n) (q : LukasiewiczPath (n - 1))
    (i : Fin n) : ℤ :=
  if h0 : (i : ℕ) = 0 then q.steps ⟨0, by omega⟩ + 1
  else if hlt : (i : ℕ) < n - 1 then q.steps ⟨i.1, hlt⟩
  else -1

private theorem sum_prefix_predLukToPrimeSteps {n : ℕ} (hn : 2 ≤ n)
    (q : LukasiewiczPath (n - 1)) {k : ℕ} (hk0 : 0 < k) (hkn : k ≤ n - 1) :
    (∑ i : Fin n, if (i : ℕ) < k then predLukToPrimeSteps hn q i else 0) =
      (q.prefixHeight k : ℤ) + 1 := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · rw [sum_ite_lt_one (by omega : 0 < n)]
      have hsucc := q.intCast_prefixHeight_succ (k := 0) (by omega)
      simp only [LukasiewiczPath.prefixHeight_zero, Nat.cast_zero, zero_add] at hsucc
      simp only [predLukToPrimeSteps, ↓reduceDIte]
      dsimp
      omega
    · rw [sum_ite_lt_succ (by omega : m < n)]
      have hstep : predLukToPrimeSteps hn q ⟨m, by omega⟩ = q.steps ⟨m, by omega⟩ := by
        simp [predLukToPrimeSteps, Nat.ne_of_gt hmpos, show m < n - 1 by omega]
      rw [hstep, ih hmpos (by omega)]
      have hsucc := q.intCast_prefixHeight_succ (k := m) (by omega)
      omega

private theorem sum_total_predLukToPrimeSteps {n : ℕ} (hn : 2 ≤ n)
    (q : LukasiewiczPath (n - 1)) :
    (∑ i : Fin n, predLukToPrimeSteps hn q i) = 0 := by
  rw [sum_ite_lt_last (by omega : 0 < n)]
  have hlast : predLukToPrimeSteps hn q ⟨n - 1, by omega⟩ = -1 := by
    simp [predLukToPrimeSteps, show n - 1 ≠ 0 by omega]
  rw [hlast, sum_prefix_predLukToPrimeSteps hn q (by omega) le_rfl, q.prefixHeight_self]
  simp

private def predLukToPrimePath {n : ℕ} (hn : 2 ≤ n) (q : LukasiewiczPath (n - 1)) :
    LukasiewiczPath n where
  steps := predLukToPrimeSteps hn q
  step_ge i := by
    dsimp [predLukToPrimeSteps]
    split_ifs with h0 hlt
    · have := q.step_ge ⟨0, by omega⟩
      omega
    · exact q.step_ge ⟨i.1, hlt⟩
    · exact le_rfl
  prefix_nonneg k hk := by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · by_cases hkn : k ≤ n - 1
      · rw [sum_prefix_predLukToPrimeSteps hn q hk0 hkn]
        omega
      · have hkn_eq : k = n := by omega
        rw [hkn_eq]
        have htot :
            (∑ i : Fin n, if (i : ℕ) < n then predLukToPrimeSteps hn q i else 0) =
              ∑ i : Fin n, predLukToPrimeSteps hn q i :=
          Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h
        rw [htot, sum_total_predLukToPrimeSteps hn q]
  final_zero := sum_total_predLukToPrimeSteps hn q

private def predLukToPrime {n : ℕ} (hn : 2 ≤ n) (q : LukasiewiczPath (n - 1)) :
    PrimeLukasiewiczPath n :=
  ⟨predLukToPrimePath hn q, isPrimeLukasiewiczPath_iff.mpr fun k hk0 hkn ↦ by
    have hcast := (predLukToPrimePath hn q).intCast_prefixHeight k
    have hsum :
        (∑ i : Fin n, if (i : ℕ) < k then (predLukToPrimePath hn q).steps i else 0) =
          (q.prefixHeight k : ℤ) + 1 :=
      sum_prefix_predLukToPrimeSteps hn q hk0 (by omega)
    omega⟩

/-- Explicit bijection between prime Łukasiewicz paths of length `n ≥ 2` and Łukasiewicz paths of
length `n - 1`, decrementing the initial step by `1` and deleting the final `-1` step. -/
def primeLukEquivPredLuk {n : ℕ} (hn : 2 ≤ n) :
    PrimeLukasiewiczPath n ≃ LukasiewiczPath (n - 1) where
  toFun := primeLukToPred hn
  invFun := predLukToPrime hn
  left_inv ℓ := by
    ext i
    dsimp [primeLukToPred, predLukToPrime, predLukToPrimePath, predLukToPrimeSteps]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      simp
    · by_cases hlt : (i : ℕ) < n - 1
      · simp [Nat.ne_of_gt hipos, hlt]
      · have hilast : i = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hilast]
        simp [show n - 1 ≠ 0 by omega, steps_sub_one_prime hn ℓ]
  right_inv q := by
    ext i
    dsimp [primeLukToPred, predLukToPrime, predLukToPrimePath, predLukToPrimeSteps]
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hipos
    · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi_eq]
      simp
    · simp [Nat.ne_of_gt hipos, i.isLt]

@[simp, grind =]
theorem steps_primeLukEquivPredLuk {n : ℕ} (hn : 2 ≤ n) (ℓ : PrimeLukasiewiczPath n)
    (i : Fin (n - 1)) :
    (primeLukEquivPredLuk hn ℓ).steps i =
      if (i : ℕ) = 0 then ℓ.1.steps ⟨0, by omega⟩ - 1 else ℓ.1.steps ⟨i.1, by omega⟩ := by
  rfl

@[simp, grind =]
theorem steps_primeLukEquivPredLuk_symm {n : ℕ} (hn : 2 ≤ n) (q : LukasiewiczPath (n - 1))
    (i : Fin n) :
    ((primeLukEquivPredLuk hn).symm q).1.steps i =
      if h0 : (i : ℕ) = 0 then q.steps ⟨0, by omega⟩ + 1
      else if hlt : (i : ℕ) < n - 1 then q.steps ⟨i.1, hlt⟩
      else -1 := by
  rfl

/-- For `n > 0`, the number of prime Łukasiewicz paths of length `n` equals `catalan (n - 1)`. -/
theorem card_primeLukasiewiczPath {n : ℕ} (hn : 0 < n) :
    Fintype.card (PrimeLukasiewiczPath n) = catalan (n - 1) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · subst h1
    have hcard : Fintype.card (PrimeLukasiewiczPath 1) = 1 := by
      rw [Fintype.card_eq_one_iff]
      refine ⟨⟨LukasiewiczPath.horizOne, isPrimeLukasiewiczPath_horizOne⟩, fun ℓ ↦ ?_⟩
      exact Subtype.ext (Subsingleton.elim _ _)
    simpa using hcard
  · rw [Fintype.card_congr (primeLukEquivPredLuk hn2), card_lukasiewiczPath_eq_catalan (n - 1)]

/-! ### 2. `$1$-Motzkin` Paths -/

/-- Every step of a Łukasiewicz path of height at most `1` has size at most `1` (so the path is a
Motzkin path). -/
theorem steps_le_one_of_lukHeight_le_one {n : ℕ} {ℓ : LukasiewiczPath n} (hh : lukHeight ℓ ≤ 1)
    (i : Fin n) :
    ℓ.steps i ≤ 1 := by
  have h1 : ℓ.prefixHeight i.1 ≤ 1 := (prefixHeight_le_lukHeight ℓ i.1).trans hh
  have h2 : ℓ.prefixHeight (i.1 + 1) ≤ 1 := (prefixHeight_le_lukHeight ℓ (i.1 + 1)).trans hh
  have hs := ℓ.intCast_prefixHeight_succ i.isLt
  change (ℓ.prefixHeight (i.1 + 1) : ℤ) = (ℓ.prefixHeight i.1 : ℤ) + ℓ.steps i at hs
  omega

/-- The type of `$1$-Motzkin` paths of length `n` (Motzkin paths of height at most `1`). -/
abbrev OneMotzkinPath (n : ℕ) : Type :=
  { m : MotzkinPath n // lukHeight m.1 ≤ 1 }

/-- Step-sequence extensionality for `OneMotzkinPath`. -/
@[ext]
theorem OneMotzkinPath.ext {n : ℕ} {m₁ m₂ : OneMotzkinPath n}
    (h : m₁.1.1.steps = m₂.1.1.steps) : m₁ = m₂ :=
  Subtype.ext (Subtype.ext (LukasiewiczPath.ext h))

/-- Equivalence between `$1$-Motzkin` paths of length `n` and Łukasiewicz paths of length `n`
having height at most `1`. -/
def oneMotzkinEquivHeightLeOne (n : ℕ) :
    OneMotzkinPath n ≃ { ℓ : LukasiewiczPath n // lukHeight ℓ ≤ 1 } where
  toFun m := ⟨m.1.1, m.2⟩
  invFun ℓ := ⟨⟨ℓ.1, steps_le_one_of_lukHeight_le_one ℓ.2⟩, ℓ.2⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext rfl

@[simp, grind =]
theorem coe_oneMotzkinEquivHeightLeOne (n : ℕ) (m : OneMotzkinPath n) :
    ((oneMotzkinEquivHeightLeOne n m : { ℓ : LukasiewiczPath n // lukHeight ℓ ≤ 1 }) :
      LukasiewiczPath n) = m.1.1 := by
  rfl

@[simp, grind =]
theorem coe_oneMotzkinEquivHeightLeOne_symm (n : ℕ)
    (ℓ : { ℓ : LukasiewiczPath n // lukHeight ℓ ≤ 1 }) :
    ((oneMotzkinEquivHeightLeOne n).symm ℓ).1.1 = ℓ.1 := by
  rfl

/-- Height profile `k ↦ {0, 1}` associated to a subset `S : Finset (Fin (n - 1))`, taking value `1`
at intermediate indices `0 < k < n` with `⟨k - 1, _⟩ ∈ S` and `0` elsewhere. -/
def finsetHeightProfile {n : ℕ} (S : Finset (Fin (n - 1))) (k : ℕ) : ℕ :=
  if hk0 : 0 < k then
    if hkn : k < n then
      if (⟨k - 1, by omega⟩ : Fin (n - 1)) ∈ S then 1 else 0
    else 0
  else 0

/-- Definitional unfolding of `finsetHeightProfile`. -/
theorem finsetHeightProfile_def {n : ℕ} (S : Finset (Fin (n - 1))) (k : ℕ) :
    finsetHeightProfile S k =
      if hk0 : 0 < k then
        if hkn : k < n then
          if (⟨k - 1, by omega⟩ : Fin (n - 1)) ∈ S then 1 else 0
        else 0
      else 0 := by
  rfl

@[simp, grind =]
theorem finsetHeightProfile_zero {n : ℕ} (S : Finset (Fin (n - 1))) :
    finsetHeightProfile S 0 = 0 := by
  simp [finsetHeightProfile_def]

@[simp, grind =]
theorem finsetHeightProfile_self {n : ℕ} (S : Finset (Fin (n - 1))) :
    finsetHeightProfile S n = 0 := by
  simp [finsetHeightProfile_def]

private theorem finsetHeightProfile_le_one {n : ℕ} (S : Finset (Fin (n - 1))) (k : ℕ) :
    finsetHeightProfile S k ≤ 1 := by
  rw [finsetHeightProfile_def]
  split_ifs <;> omega

private theorem sum_prefix_finsetHeightProfile {n : ℕ} (S : Finset (Fin (n - 1)))
    {k : ℕ} (hk : k ≤ n) :
    (∑ i : Fin n, if (i : ℕ) < k then
      ((finsetHeightProfile S (i.1 + 1) : ℤ) - (finsetHeightProfile S i.1 : ℤ)) else 0) =
      (finsetHeightProfile S k : ℤ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sum_ite_lt_succ hk, ih (by omega)]
    dsimp
    omega

private def finsetToOneMotzkinPath (n : ℕ) (S : Finset (Fin (n - 1))) : LukasiewiczPath n where
  steps i := (finsetHeightProfile S (i.1 + 1) : ℤ) - (finsetHeightProfile S i.1 : ℤ)
  step_ge i := by
    have h1 := finsetHeightProfile_le_one S (i.1 + 1)
    have h2 := finsetHeightProfile_le_one S i.1
    omega
  prefix_nonneg k hk := by
    rw [sum_prefix_finsetHeightProfile S hk]
    omega
  final_zero := by
    have htot :
        (∑ i : Fin n,
          ((finsetHeightProfile S (i.1 + 1) : ℤ) - (finsetHeightProfile S i.1 : ℤ))) =
          ∑ i : Fin n, if (i : ℕ) < n then
            ((finsetHeightProfile S (i.1 + 1) : ℤ) - (finsetHeightProfile S i.1 : ℤ)) else 0 :=
      Finset.sum_congr rfl fun i _ ↦ (ite_eq_left_iff.mpr fun h ↦ absurd i.isLt h).symm
    rw [htot, sum_prefix_finsetHeightProfile S le_rfl, finsetHeightProfile_self]
    simp

private theorem prefixHeight_finsetToOneMotzkinPath (n : ℕ) (S : Finset (Fin (n - 1)))
    {k : ℕ} (hk : k ≤ n) :
    (finsetToOneMotzkinPath n S).prefixHeight k = finsetHeightProfile S k := by
  have hcast := (finsetToOneMotzkinPath n S).intCast_prefixHeight k
  have hsum :
      (∑ i : Fin n, if (i : ℕ) < k then (finsetToOneMotzkinPath n S).steps i else 0) =
        (finsetHeightProfile S k : ℤ) :=
    sum_prefix_finsetHeightProfile S hk
  omega

private def finsetToOneMotzkin (n : ℕ) (S : Finset (Fin (n - 1))) : OneMotzkinPath n :=
  have hp_height : lukHeight (finsetToOneMotzkinPath n S) ≤ 1 :=
    (lukHeight_le_iff (finsetToOneMotzkinPath n S) 1).mpr fun k hk ↦
      (prefixHeight_finsetToOneMotzkinPath n S hk).trans_le (finsetHeightProfile_le_one S k)
  ⟨⟨finsetToOneMotzkinPath n S, steps_le_one_of_lukHeight_le_one hp_height⟩, hp_height⟩

/-- Explicit bijection between `$1$-Motzkin` paths of length `n` and subsets of `Fin (n - 1)`
recording the intermediate vertices at height `1`. -/
def oneMotzkinEquivFinset (n : ℕ) :
    OneMotzkinPath n ≃ Finset (Fin (n - 1)) where
  toFun m := Finset.univ.filter fun j : Fin (n - 1) ↦ m.1.1.prefixHeight (j.1 + 1) = 1
  invFun := finsetToOneMotzkin n
  left_inv m := by
    have hprof : ∀ k : ℕ,
        finsetHeightProfile
          (Finset.univ.filter fun j : Fin (n - 1) ↦ m.1.1.prefixHeight (j.1 + 1) = 1) k =
          m.1.1.prefixHeight k := by
      intro k
      rw [finsetHeightProfile_def]
      split_ifs with hk0 hkn hmem
      · have hkeq : (⟨k - 1, by omega⟩ : Fin (n - 1)).1 + 1 = k := by dsimp; omega
        have heq := (Finset.mem_filter.mp hmem).2.symm
        rw [hkeq] at heq
        exact heq
      · have hle : m.1.1.prefixHeight k ≤ 1 := (prefixHeight_le_lukHeight m.1.1 k).trans m.2
        have hne : m.1.1.prefixHeight ((⟨k - 1, by omega⟩ : Fin (n - 1)).1 + 1) ≠ 1 :=
          fun heq ↦ hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
        have hkeq : (⟨k - 1, by omega⟩ : Fin (n - 1)).1 + 1 = k := by dsimp; omega
        rw [hkeq] at hne
        omega
      · exact (m.1.1.prefixHeight_eq_zero_of_le (by omega)).symm
      · obtain rfl : k = 0 := by omega
        simp
    ext i
    dsimp [finsetToOneMotzkin, finsetToOneMotzkinPath]
    rw [hprof (i.1 + 1), hprof i.1]
    have hs := m.1.1.intCast_prefixHeight_succ i.isLt
    change (m.1.1.prefixHeight (i.1 + 1) : ℤ) = (m.1.1.prefixHeight i.1 : ℤ) + m.1.1.steps i at hs
    omega
  right_inv S := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change (finsetToOneMotzkinPath n S).prefixHeight (j.1 + 1) = 1 ↔ j ∈ S
    rw [prefixHeight_finsetToOneMotzkinPath n S (by omega), finsetHeightProfile_def]
    simp only [Nat.succ_pos, ↓reduceDIte, show j.1 + 1 < n by omega, Nat.add_sub_cancel,
      Fin.eta]
    split_ifs with hj <;> simp [hj]

@[simp, grind =]
theorem oneMotzkinEquivFinset_apply (n : ℕ) (m : OneMotzkinPath n) :
    oneMotzkinEquivFinset n m =
      Finset.univ.filter fun j : Fin (n - 1) ↦ m.1.1.prefixHeight (j.1 + 1) = 1 := by
  rfl

/-- For `n > 0`, the number of `$1$-Motzkin` paths of length `n` equals `2 ^ (n - 1)`. -/
theorem card_oneMotzkinPath {n : ℕ} (hn : 0 < n) :
    Fintype.card (OneMotzkinPath n) = 2 ^ (n - 1) := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn) with ⟨m, rfl⟩
  rw [Fintype.card_congr (oneMotzkinEquivFinset (m + 1)), Fintype.card_finset, Fintype.card_fin,
    Nat.add_sub_cancel]

/-! ### 3. Benchmark Examples from Figures 3 and 7 -/

/-- The Figure 3 benchmark Łukasiewicz path `fig3Example` is not prime (its prefix height hits `0`
at step `6`). -/
theorem not_isPrimeLukasiewiczPath_fig3Example : ¬ IsPrimeLukasiewiczPath fig3Example := by
  decide

/-- Benchmark prime Łukasiewicz path of length `8` from Figure 7
with step word `(3, -1, -1, 1, 0, -1, 0, -1)`. -/
@[expose] def fig7PrimeExample : PrimeLukasiewiczPath 8 :=
  ⟨{ steps := ![3, -1, -1, 1, 0, -1, 0, -1]
     step_ge := by decide
     prefix_nonneg := fun k hk ↦ by
       revert hk
       revert k
       decide
     final_zero := by decide }, by decide⟩

@[simp]
theorem fig7PrimeExample_steps :
    fig7PrimeExample.1.steps = ![3, -1, -1, 1, 0, -1, 0, -1] :=
  rfl

/-- Under `primeLukEquivPredLuk`, the prime Łukasiewicz path `(3, -1, -1, 1, 0, -1, 0, -1)` maps
to the Łukasiewicz path `(2, -1, -1, 1, 0, -1, 0)` of length `7`. -/
theorem steps_primeLukEquivPredLuk_fig7PrimeExample :
    (primeLukEquivPredLuk (by decide : 2 ≤ 8) fig7PrimeExample).steps =
      ![2, -1, -1, 1, 0, -1, 0] := by
  ext i
  fin_cases i <;> decide

end Papers.arxiv_2403_17438
