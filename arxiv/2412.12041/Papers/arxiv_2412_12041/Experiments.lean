module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnaud Mayeux, "Conjecture: the set of
   prime numbers is supernatural", arXiv:2412.12041 (v1), https://arxiv.org/abs/2412.12041v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Prime
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2412_12041.NaturalFunctions

/-!
# Experimental Verifications of Natural Functions

This module formalizes all 89 non-polynomial natural functions tested in Section 4 of Arnaud
Mayeux, *Conjecture: the set of prime numbers is supernatural*
(`arXiv:2412.12041v1`), covering the 10 functions in `exp.png`, the 59 shifted Fermat functions
`2^(2^n) + 2k + 1` (`1 ≤ k ≤ 59`) in `Fermat.png`, and the 20 shifted Fermat functions
`2^(2^n) + c` (`c ∈ {2501, 2503, ..., 2539}`) in `Fermat2.png`, proving that each belongs to
`naturalFunctions` and takes a composite value at the exact input reported in the paper.

## Main declarations

- `Papers.arxiv_2412_12041.expTableFunctions`: the 10 experimental natural functions from
  the first table of Section 4 (`exp.png`).
- `Papers.arxiv_2412_12041.fermatShiftFun`: the family `n ↦ 2^(2^n) + (2k + 1)` for `k : ℕ`.
- `Papers.arxiv_2412_12041.fermatTableOneFunctions`: the 59 functions `fermatShiftFun k` for
  `1 ≤ k ≤ 59` (`Fermat.png`), including `fermatShiftFun 46` (`n ↦ 2^(2^n) + 93`).
- `Papers.arxiv_2412_12041.fermatTableTwoFunctions`: the 20 functions `fermatShiftFun (1250 + j)`
  for `0 ≤ j ≤ 19` (`Fermat2.png`), including `fermatShiftFun 1267` (`n ↦ 2^(2^n) + 2535`).
- `Papers.arxiv_2412_12041.ExperimentalFunctions`: the union of all 89 tested functions,
  together with `experimentalFunctions_subset_naturalFunctions` and
  `experimentalFunctions_range_not_subset_prime`.

## Source correspondence

- `Mayeux_Hard_Conjecture.tex`: Section 2, Proposition 2.2(4)
  (line 316), and Section 4 (`\label{secexp}`, lines 364–385, figures `exp.png`, `Fermat.png`,
  and `Fermat2.png`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_12041

private theorem not_prime_of_zmod_zero {m d : ℕ} (hd1 : 1 < d) (hdm : d < m)
    (hz : ((m : ℕ) : ZMod d) = 0) :
    ¬ m.Prime := by
  have hdvd : d ∣ m := (ZMod.natCast_eq_zero_iff m d).mp hz
  exact Nat.not_prime_of_dvd_of_lt hdvd hd1 hdm

private theorem not_prime_pow_add_of_zmod_zero {a e c d : ℕ}
    (hd1 : 1 < d) (hdm : d < a ^ e + c) (hz : ((a : ZMod d) ^ e + (c : ZMod d)) = 0) :
    ¬ (a ^ e + c).Prime := by
  have hdvd : d ∣ a ^ e + c := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    exact hz
  exact Nat.not_prime_of_dvd_of_lt hdvd hd1 hdm

section ExpTable

/-- First function in `exp.png`: `n ↦ 3^n + 2^(n+1)`. -/
def expFun1 (n : ℕ+) : ℕ+ :=
  pnatElev 3 n + pnatElev 2 (n + 1)

/-- Second function in `exp.png`: `n ↦ 2^(2^n) + 1`. -/
def expFun2 (n : ℕ+) : ℕ+ :=
  fermatNatFun n

theorem expFun2_eq_fermatNatFun : expFun2 = fermatNatFun := by
  unfold expFun2
  rfl

/-- Third function in `exp.png`: `n ↦ 2^(2^n) + 2^n + 47`. -/
def expFun3 (n : ℕ+) : ℕ+ :=
  pnatElev 2 (pnatElev 2 n) + pnatElev 2 n + 47

/-- Fourth function in `exp.png`: `n ↦ n^n + n + 11`. -/
def expFun4 (n : ℕ+) : ℕ+ :=
  pnatElev n n + n + 11

/-- Fifth function in `exp.png`: `n ↦ 5^n + 2^(n^2)`. -/
def expFun5 (n : ℕ+) : ℕ+ :=
  pnatElev 5 n + pnatElev 2 (n * n)

/-- Sixth function in `exp.png`: `n ↦ 2^(n+2) + 5^n`. -/
def expFun6 (n : ℕ+) : ℕ+ :=
  pnatElev 2 (n + 2) + pnatElev 5 n

/-- Seventh function in `exp.png`: `n ↦ 3^(3^n) + 16`. -/
def expFun7 (n : ℕ+) : ℕ+ :=
  pnatElev 3 (pnatElev 3 n) + 16

/-- Eighth function in `exp.png`: `n ↦ 3^(3^n) + 34`. -/
def expFun8 (n : ℕ+) : ℕ+ :=
  pnatElev 3 (pnatElev 3 n) + 34

/-- Ninth function in `exp.png`: `n ↦ 3^n + 2^(n+5)`. -/
def expFun9 (n : ℕ+) : ℕ+ :=
  pnatElev 3 n + pnatElev 2 (n + 5)

/-- Tenth function in `exp.png`: `n ↦ 3^n + 2^(n+3)`. -/
def expFun10 (n : ℕ+) : ℕ+ :=
  pnatElev 3 n + pnatElev 2 (n + 3)

private theorem const_pow_add_mem_naturalFunctions (a c : ℕ+) :
    (fun n : ℕ+ ↦ pnatElev a (n + c)) ∈ naturalFunctions :=
  elev_mem_naturalFunctions (const_mem_naturalFunctions a)
    (add_mem_naturalFunctions id_mem_naturalFunctions (const_mem_naturalFunctions c))

private theorem const_tower_add_mem_naturalFunctions (a c : ℕ+) :
    (fun n : ℕ+ ↦ pnatElev a (pnatElev a n) + c) ∈ naturalFunctions := by
  have han : (fun n : ℕ+ ↦ pnatElev a n) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions a) id_mem_naturalFunctions
  exact add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions a) han)
    (const_mem_naturalFunctions c)

theorem expFun1_mem_naturalFunctions : expFun1 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 3) id_mem_naturalFunctions)
    (const_pow_add_mem_naturalFunctions 2 1)

theorem expFun2_mem_naturalFunctions : expFun2 ∈ naturalFunctions :=
  fermatNatFun_mem_naturalFunctions

theorem expFun3_mem_naturalFunctions : expFun3 ∈ naturalFunctions := by
  have h2n : (fun n : ℕ+ ↦ pnatElev 2 n) ∈ naturalFunctions :=
    elev_mem_naturalFunctions (const_mem_naturalFunctions 2) id_mem_naturalFunctions
  exact add_mem_naturalFunctions
    (add_mem_naturalFunctions (elev_mem_naturalFunctions (const_mem_naturalFunctions 2) h2n) h2n)
    (const_mem_naturalFunctions 47)

theorem expFun4_mem_naturalFunctions : expFun4 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (add_mem_naturalFunctions
      (elev_mem_naturalFunctions id_mem_naturalFunctions id_mem_naturalFunctions)
      id_mem_naturalFunctions)
    (const_mem_naturalFunctions 11)

theorem expFun5_mem_naturalFunctions : expFun5 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 5) id_mem_naturalFunctions)
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 2)
      (mul_mem_naturalFunctions id_mem_naturalFunctions id_mem_naturalFunctions))

theorem expFun6_mem_naturalFunctions : expFun6 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (const_pow_add_mem_naturalFunctions 2 2)
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 5) id_mem_naturalFunctions)

theorem expFun7_mem_naturalFunctions : expFun7 ∈ naturalFunctions :=
  const_tower_add_mem_naturalFunctions 3 16

theorem expFun8_mem_naturalFunctions : expFun8 ∈ naturalFunctions :=
  const_tower_add_mem_naturalFunctions 3 34

theorem expFun9_mem_naturalFunctions : expFun9 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 3) id_mem_naturalFunctions)
    (const_pow_add_mem_naturalFunctions 2 5)

theorem expFun10_mem_naturalFunctions : expFun10 ∈ naturalFunctions :=
  add_mem_naturalFunctions
    (elev_mem_naturalFunctions (const_mem_naturalFunctions 3) id_mem_naturalFunctions)
    (const_pow_add_mem_naturalFunctions 2 3)

theorem expFun1_seven_not_prime : ¬ PNat.Prime (expFun1 7) := by
  apply not_prime_of_zmod_zero (d := 7) (by decide)
  · simp [expFun1]
  · simp only [expFun1, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun2_five_not_prime : ¬ PNat.Prime (expFun2 5) := by
  apply not_prime_of_zmod_zero (d := 641) (by decide)
  · simp [expFun2]
  · simp only [expFun2, fermatNatFun_apply, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun3_five_not_prime : ¬ PNat.Prime (expFun3 5) := by
  apply not_prime_of_zmod_zero (d := 5) (by decide)
  · simp [expFun3]
  · simp only [expFun3, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun4_five_not_prime : ¬ PNat.Prime (expFun4 5) := by
  apply not_prime_of_zmod_zero (d := 3) (by decide)
  · simp [expFun4]
  · simp only [expFun4, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun5_three_not_prime : ¬ PNat.Prime (expFun5 3) := by
  apply not_prime_of_zmod_zero (d := 7) (by decide)
  · simp [expFun5]
  · simp only [expFun5, PNat.add_coe, PNat.mul_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun6_four_not_prime : ¬ PNat.Prime (expFun6 4) := by
  apply not_prime_of_zmod_zero (d := 13) (by decide)
  · simp [expFun6]
  · simp only [expFun6, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun7_four_not_prime : ¬ PNat.Prime (expFun7 4) := by
  have heq : ((expFun7 4 : ℕ+) : ℕ) = 3 ^ 81 + 16 := by
    simp only [expFun7, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    rfl
  change ¬ ((expFun7 4 : ℕ+) : ℕ).Prime
  rw [heq]
  have hlt : 31 < 3 ^ 81 + 16 := by
    have hpow : 3 ^ 4 ≤ 3 ^ 81 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  exact not_prime_pow_add_of_zmod_zero (d := 31) (by decide) hlt (by decide)

theorem expFun8_four_not_prime : ¬ PNat.Prime (expFun8 4) := by
  have heq : ((expFun8 4 : ℕ+) : ℕ) = 3 ^ 81 + 34 := by
    simp only [expFun8, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    rfl
  change ¬ ((expFun8 4 : ℕ+) : ℕ).Prime
  rw [heq]
  have hlt : 23 < 3 ^ 81 + 34 := by
    have hpow : 3 ^ 4 ≤ 3 ^ 81 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  exact not_prime_pow_add_of_zmod_zero (d := 23) (by decide) hlt (by decide)

theorem expFun9_five_not_prime : ¬ PNat.Prime (expFun9 5) := by
  apply not_prime_of_zmod_zero (d := 7) (by decide)
  · simp [expFun9]
  · simp only [expFun9, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

theorem expFun10_three_not_prime : ¬ PNat.Prime (expFun10 3) := by
  apply not_prime_of_zmod_zero (d := 7) (by decide)
  · simp [expFun10]
  · simp only [expFun10, PNat.add_coe, coe_pnatElev, PNat.val_ofNat]
    push_cast
    decide

/-- The 10 experimental functions from the first table of Section 4 (`exp.png`). -/
def expTableFunctions : Set (ℕ+ → ℕ+) :=
  {expFun1, expFun2, expFun3, expFun4, expFun5,
   expFun6, expFun7, expFun8, expFun9, expFun10}

theorem expTableFunctions_subset_naturalFunctions :
    expTableFunctions ⊆ naturalFunctions := by
  intro f hf
  simp only [expTableFunctions, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact expFun1_mem_naturalFunctions
  · exact expFun2_mem_naturalFunctions
  · exact expFun3_mem_naturalFunctions
  · exact expFun4_mem_naturalFunctions
  · exact expFun5_mem_naturalFunctions
  · exact expFun6_mem_naturalFunctions
  · exact expFun7_mem_naturalFunctions
  · exact expFun8_mem_naturalFunctions
  · exact expFun9_mem_naturalFunctions
  · exact expFun10_mem_naturalFunctions

theorem expTableFunctions_range_not_subset_prime {f : ℕ+ → ℕ+} (hf : f ∈ expTableFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  intro hsub
  simp only [expTableFunctions, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact expFun1_seven_not_prime (hsub ⟨7, rfl⟩)
  · exact expFun2_five_not_prime (hsub ⟨5, rfl⟩)
  · exact expFun3_five_not_prime (hsub ⟨5, rfl⟩)
  · exact expFun4_five_not_prime (hsub ⟨5, rfl⟩)
  · exact expFun5_three_not_prime (hsub ⟨3, rfl⟩)
  · exact expFun6_four_not_prime (hsub ⟨4, rfl⟩)
  · exact expFun7_four_not_prime (hsub ⟨4, rfl⟩)
  · exact expFun8_four_not_prime (hsub ⟨4, rfl⟩)
  · exact expFun9_five_not_prime (hsub ⟨5, rfl⟩)
  · exact expFun10_three_not_prime (hsub ⟨3, rfl⟩)

end ExpTable

section FermatTables

/-- Shifted Fermat function `f_k(n) = 2^(2^n) + 2k + 1` for `k : ℕ`. -/
def fermatShiftFun (k : ℕ) (n : ℕ+) : ℕ+ :=
  pnatElev 2 (pnatElev 2 n) + (2 * k).succPNat

theorem fermatShiftFun_mem_naturalFunctions (k : ℕ) :
    fermatShiftFun k ∈ naturalFunctions :=
  const_tower_add_mem_naturalFunctions 2 (2 * k).succPNat

private def fermatTableOneWitnesses : List (ℕ × ℕ × ℕ) :=
  [(1, 3, 7), (2, 1, 3), (3, 5, 11), (4, 2, 5), (5, 1, 3),
   (6, 4, 11), (7, 6, 31), (8, 1, 3), (9, 2, 5), (10, 1, 5),
   (11, 1, 3), (12, 4, 53), (13, 5, 31), (14, 1, 3), (15, 1, 5),
   (16, 2, 7), (17, 1, 3), (18, 4, 23), (19, 2, 5), (20, 1, 3),
   (21, 3, 13), (22, 1, 7), (23, 1, 3), (24, 2, 5), (25, 1, 5),
   (26, 1, 3), (27, 4, 107), (28, 4, 11), (29, 1, 3), (30, 1, 5),
   (31, 3, 11), (32, 1, 3), (33, 3, 17), (34, 2, 5), (35, 1, 3),
   (36, 1, 7), (37, 2, 7), (38, 1, 3), (39, 2, 5), (40, 1, 5),
   (41, 1, 3), (42, 3, 11), (43, 1, 7), (44, 1, 3), (45, 1, 5),
   (46, 7, 53), (47, 1, 3), (48, 5, 113), (49, 2, 5), (50, 1, 3),
   (51, 2, 7), (52, 2, 11), (53, 1, 3), (54, 2, 5), (55, 1, 5),
   (56, 1, 3), (57, 1, 7), (58, 1, 11), (59, 1, 3)]

private def fermatTableTwoWitnesses : List (ℕ × ℕ × ℕ) :=
  [(1250, 1, 3), (1251, 1, 23), (1252, 1, 13), (1253, 1, 3), (1254, 1, 7),
   (1255, 1, 5), (1256, 1, 3), (1257, 1, 11), (1258, 2, 17), (1259, 1, 3),
   (1260, 1, 5), (1261, 1, 7), (1262, 1, 3), (1263, 3, 11), (1264, 1, 17),
   (1265, 1, 3), (1266, 1, 43), (1267, 7, 1069), (1268, 1, 3), (1269, 2, 5)]

private def validFermatWitness (w : ℕ × ℕ × ℕ) : Bool :=
  let (k, n, d) := w
  decide (1 ≤ n ∧ n ≤ 7 ∧ 1 < d ∧ d ≤ 2 ^ (2 ^ n) + (2 * k + 1) - 1 ∧
    (((2 : ZMod d) ^ (2 ^ n) + ((2 * k + 1 : ℕ) : ZMod d)) == 0))

private theorem fermatTableOne_all_valid :
    fermatTableOneWitnesses.all validFermatWitness = true := by
  decide

private theorem fermatTableTwo_all_valid :
    fermatTableTwoWitnesses.all validFermatWitness = true := by
  decide

private theorem not_prime_of_validFermatWitness {k n d : ℕ}
    (hv : validFermatWitness (k, n, d) = true) :
    ¬ PNat.Prime (fermatShiftFun k ⟨n, by
      simp only [validFermatWitness, decide_eq_true_eq] at hv
      omega⟩) := by
  have hn_pos : 0 < n := by
    simp only [validFermatWitness, decide_eq_true_eq] at hv
    omega
  let nPos : ℕ+ := ⟨n, hn_pos⟩
  change ¬ (((fermatShiftFun k nPos : ℕ+) : ℕ)).Prime
  simp only [validFermatWitness, decide_eq_true_eq, beq_iff_eq] at hv
  rcases hv with ⟨_, _, hd1, hdm, hz⟩
  have he : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hdm' : d < 2 ^ (2 ^ n) + (2 * k + 1) := by omega
  unfold fermatShiftFun
  rw [PNat.add_coe, coe_pnatElev, coe_pnatElev, PNat.val_ofNat, Nat.succPNat_coe]
  change ¬ (2 ^ (2 ^ n) + (2 * k + 1)).Prime
  apply not_prime_of_zmod_zero hd1 hdm'
  push_cast
  simpa using hz

/-- The 59 shifted Fermat functions `n ↦ 2^(2^n) + 2k + 1` (`1 ≤ k ≤ 59`) from `Fermat.png`. -/
def fermatTableOneFunctions : Set (ℕ+ → ℕ+) :=
  {f | ∃ k ∈ Finset.Icc 1 59, f = fermatShiftFun k}

/-- The 20 shifted Fermat functions `n ↦ 2^(2^n) + 2k + 1` (`1250 ≤ k ≤ 1269`, i.e., constants
`2501, 2503, ..., 2539`) from `Fermat2.png`. -/
def fermatTableTwoFunctions : Set (ℕ+ → ℕ+) :=
  {f | ∃ k ∈ Finset.Icc 1250 1269, f = fermatShiftFun k}

theorem fermatTableOneFunctions_range_not_subset_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ fermatTableOneFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  rcases hf with ⟨k, hk, rfl⟩
  have hmem : k ∈ fermatTableOneWitnesses.map Prod.fst := by
    revert k hk
    decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨k', n, d⟩, hw, rfl⟩
  have hv : validFermatWitness (k', n, d) = true :=
    List.all_eq_true.mp fermatTableOne_all_valid _ hw
  intro hsub
  exact not_prime_of_validFermatWitness hv (hsub ⟨⟨n, _⟩, rfl⟩)

theorem fermatTableTwoFunctions_range_not_subset_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ fermatTableTwoFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  rcases hf with ⟨k, hk, rfl⟩
  have hmem : k ∈ fermatTableTwoWitnesses.map Prod.fst := by
    revert k hk
    decide
  rw [List.mem_map] at hmem
  rcases hmem with ⟨⟨k', n, d⟩, hw, rfl⟩
  have hv : validFermatWitness (k', n, d) = true :=
    List.all_eq_true.mp fermatTableTwo_all_valid _ hw
  intro hsub
  exact not_prime_of_validFermatWitness hv (hsub ⟨⟨n, _⟩, rfl⟩)

/-- Specifically for `f_{46}(n) = 2^(2^n) + 93`, `f_{46}(7)` is composite (`53 ∣ f_{46}(7)`). -/
theorem fermatShiftFun_46_seven_not_prime :
    ¬ PNat.Prime (fermatShiftFun 46 7) := by
  have hv : validFermatWitness (46, 7, 53) = true := by decide
  exact not_prime_of_validFermatWitness hv

/-- Specifically for `n ↦ 2^(2^n) + 2535` (`k = 1267`), the value at `n = 7` is composite
(`1069 ∣ 2^(2^7) + 2535`). -/
theorem fermatShiftFun_1267_seven_not_prime :
    ¬ PNat.Prime (fermatShiftFun 1267 7) := by
  have hv : validFermatWitness (1267, 7, 1069) = true := by decide
  exact not_prime_of_validFermatWitness hv

end FermatTables

/-- The combined set of all 89 experimental natural functions from Section 4 (`exp.png`,
`Fermat.png`, and `Fermat2.png`). -/
def ExperimentalFunctions : Set (ℕ+ → ℕ+) :=
  expTableFunctions ∪ fermatTableOneFunctions ∪ fermatTableTwoFunctions

theorem experimentalFunctions_subset_naturalFunctions :
    ExperimentalFunctions ⊆ naturalFunctions := by
  rintro f ((hf | ⟨k, _, rfl⟩) | ⟨k, _, rfl⟩)
  · exact expTableFunctions_subset_naturalFunctions hf
  · exact fermatShiftFun_mem_naturalFunctions k
  · exact fermatShiftFun_mem_naturalFunctions k

theorem experimentalFunctions_range_not_subset_prime
    {f : ℕ+ → ℕ+} (hf : f ∈ ExperimentalFunctions) :
    ¬ (Set.range f ⊆ {p : ℕ+ | PNat.Prime p}) := by
  rcases hf with (hf | hf) | hf
  · exact expTableFunctions_range_not_subset_prime hf
  · exact fermatTableOneFunctions_range_not_subset_prime hf
  · exact fermatTableTwoFunctions_range_not_subset_prime hf

end Papers.arxiv_2412_12041
