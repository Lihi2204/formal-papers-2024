module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eteri Samsonadze,
"Sufficient conditions for solvability of linear Diophantine equations, and Frobenius numbers",
arXiv:2408.17266, https://arxiv.org/abs/2408.17266.
Original paper copyright (c) 2024 Eteri Samsonadze, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.Diophantine.FrobeniusThreshold
public import Papers.arxiv_2408_17266.Defs

import Mathlib.Data.Fin.Tuple.Reflection

/-!
# Coprime-Pair Bounds, Prefix Invariance, and Scaled Solvability

This module formalizes the two-variable Sylvester–Brauer Frobenius formula, coprime-pair
solvability and Frobenius upper bounds, prefix invariance under adjoining large coefficients, and
scaled solvability for coefficient pairs with arbitrary greatest common divisor.

## Main declarations

- `Papers.«arxiv-2408.17266».frobeniusNumber_pair`,
  `Papers.«arxiv-2408.17266».isSolvable_pair_of_gt`: the two-variable Sylvester–Brauer formula
  $g(a_1, a_2) = a_1 a_2 - (a_1 + a_2)$ and solvability above this threshold for positive coprime
  $a_1, a_2$.
- `Papers.«arxiv-2408.17266».isSolvable_of_exists_coprime_pair`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_le_of_coprime_pair`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_lt_tupleLcm_of_coprime_pair`: solvability and Frobenius
  number bounds in the presence of a coprime pair $(a_i, a_j)$ among positive coefficients.
- `Papers.«arxiv-2408.17266».frobeniusNumber_eq_prefix_of_gt`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_append_eq_left`,
  `Papers.«arxiv-2408.17266».frobeniusNumber_three_eq_pair`: invariance of the Frobenius number when
  adjoining positive coefficients strictly exceeding the Frobenius number of the initial tuple.
- `Papers.«arxiv-2408.17266».isSolvable_of_gcd_pair_mul`,
  `Papers.«arxiv-2408.17266».isSolvable_of_gcd_pair_ne_one_mul`,
  `Papers.«arxiv-2408.17266».isSolvable_of_gcd_pair_eq_two_even`: scaled solvability criteria when
  $\gcd(a_1, a_2) = d$, including the even-target specialization for $d = 2$.

## Source correspondence

All references are to `Sufficient_conditions_for_solvability.tex`
(`arXiv:2408.17266`, Section 2):

- Equations `(1.2)` (`\label{1..1}`) and two-variable Frobenius formula (Section 2):
  `frobeniusNumber_pair`, `isSolvable_pair_of_gt`.
- Proposition 2.5: `isSolvable_of_exists_coprime_pair`.
- Proposition 2.6: `frobeniusNumber_le_of_coprime_pair`.
- Proposition 2.7: `frobeniusNumber_lt_tupleLcm_of_coprime_pair`.
- Three-variable remark and Proposition 2.8: `frobeniusNumber_three_eq_pair`,
  `frobeniusNumber_append_eq_left`, `frobeniusNumber_eq_prefix_of_gt`.
- Theorem 2.18: `isSolvable_of_gcd_pair_mul`, `isSolvable_of_gcd_pair_ne_one_mul`,
  `isSolvable_of_gcd_pair_eq_two_even`.
-/

@[expose] public section

namespace Papers.arxiv_2408_17266

/-- **Two-variable Sylvester–Brauer Frobenius formula**: for positive coprime natural numbers `a₁`
and `a₂`, `frobeniusNumber ![a₁, a₂] = a₁ * a₂ - (a₁ + a₂)` (including when `a₁ = 1` or `a₂ = 1`,
where both sides equal `-1`). -/
theorem frobeniusNumber_pair {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcop : Nat.Coprime a₁ a₂) :
    frobeniusNumber ![a₁, a₂] = (a₁ : ℤ) * a₂ - (a₁ + a₂) := by
  have hrange : Set.range ![a₁, a₂] = ({a₁, a₂} : Finset ℕ) := by
    ext x
    simp [eq_comm, or_comm]
  have hgcd_tuple : tupleGcd ![a₁, a₂] = 1 := by
    rw [tupleGcd_pair]
    exact hcop.gcd_eq_one
  have hgcd_finset : ({a₁, a₂} : Finset ℕ).gcd id = 1 := by
    rw [← Nat.setGcd_coe_finset, ← hrange, ← tupleGcd_eq_setGcd_range]
    exact hgcd_tuple
  have hcond_eq : (AddSubmonoid.closure (Set.range ![a₁, a₂])).numericalConductor =
      Nat.frobeniusConductor ({a₁, a₂} : Finset ℕ) := by
    have hnum : (AddSubmonoid.closure (Set.range ![a₁, a₂])).IsNumericalSemigroup :=
      (isNumericalSemigroup_closure_range_iff ![a₁, a₂]).mpr hgcd_tuple
    apply le_antisymm
    · rw [AddSubmonoid.numericalConductor_le_iff hnum]
      intro m hm
      rw [hrange]
      exact Nat.mem_closure_of_ge_frobeniusConductor_of_gcd_eq_one hgcd_finset hm
    · rw [Nat.frobeniusConductor_le_iff]
      intro m hm _
      rw [← hrange]
      exact AddSubmonoid.mem_of_numericalConductor_le hnum hm
  have hadd := AddSubmonoid.numericalFrobenius_add_one (AddSubmonoid.closure (Set.range ![a₁, a₂]))
  rw [← frobeniusNumber_def, hcond_eq, Nat.frobeniusConductor_pair ha₁ ha₂ hcop] at hadd
  have ha₁' : 1 ≤ a₁ := ha₁
  have ha₂' : 1 ≤ a₂ := ha₂
  have hcast : (((a₁ - 1) * (a₂ - 1) : ℕ) : ℤ) = ((a₁ : ℤ) - 1) * ((a₂ : ℤ) - 1) := by
    zify [ha₁', ha₂']
  linarith

/-- For positive coprime `a₁` and `a₂`, every integer `b > a₁ * a₂ - (a₁ + a₂)` is solvable as a
non-negative integer linear combination `a₁ * x₁ + a₂ * x₂ = b`. -/
theorem isSolvable_pair_of_gt {a₁ a₂ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (hcop : Nat.Coprime a₁ a₂) {b : ℤ} (hb : (a₁ : ℤ) * a₂ - (a₁ + a₂) < b) :
    IsSolvable ![a₁, a₂] b := by
  have hgcd : tupleGcd ![a₁, a₂] = 1 := by
    rw [tupleGcd_pair]
    exact hcop.gcd_eq_one
  apply isSolvable_of_frobeniusNumber_lt hgcd
  rwa [frobeniusNumber_pair ha₁ ha₂ hcop]

/-- Sufficient condition from a coprime pair: if all coefficients `a k` are positive and there
exist indices `i, j` with `Nat.Coprime (a i) (a j)` and `b > a i * a j - (a i + a j)`, then the
equation `∑ k, a k * x k = b` is solvable in non-negative integers. -/
theorem isSolvable_of_exists_coprime_pair {n : ℕ} {a : Fin n → ℕ} (ha : ∀ k, 0 < a k)
    {i j : Fin n} (hcop : Nat.Coprime (a i) (a j)) {b : ℤ}
    (hb : (a i : ℤ) * a j - (a i + a j) < b) :
    IsSolvable a b := by
  have hpair : IsSolvable ![a i, a j] b :=
    isSolvable_pair_of_gt (ha i) (ha j) hcop hb
  refine hpair.mono_range ?_
  rintro _ ⟨k, rfl⟩
  fin_cases k
  · exact ⟨i, rfl⟩
  · exact ⟨j, rfl⟩

/-- Upper bound on the Frobenius number from a coprime pair: if all coefficients `a k` are
positive and `a i`, `a j` are coprime, then `frobeniusNumber a ≤ a i * a j - (a i + a j)`. -/
theorem frobeniusNumber_le_of_coprime_pair {n : ℕ} {a : Fin n → ℕ} (ha : ∀ k, 0 < a k)
    {i j : Fin n} (hcop : Nat.Coprime (a i) (a j)) :
    frobeniusNumber a ≤ (a i : ℤ) * a j - (a i + a j) := by
  have hsub : Set.range ![a i, a j] ⊆ Set.range a := by
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact ⟨i, rfl⟩
    · exact ⟨j, rfl⟩
  have hgcd_pair : tupleGcd ![a i, a j] = 1 := by
    rw [tupleGcd_pair]
    exact hcop.gcd_eq_one
  have hle := frobeniusNumber_anti_range hgcd_pair hsub
  rwa [frobeniusNumber_pair (ha i) (ha j) hcop] at hle

/-- Strict upper bound by the least common multiple: if all coefficients `a k` are positive and
there exist coprime coefficients `a i` and `a j`, then `frobeniusNumber a < tupleLcm a`. -/
theorem frobeniusNumber_lt_tupleLcm_of_coprime_pair {n : ℕ} {a : Fin n → ℕ} (ha : ∀ k, 0 < a k)
    {i j : Fin n} (hcop : Nat.Coprime (a i) (a j)) :
    frobeniusNumber a < tupleLcm a := by
  have hle_frob := frobeniusNumber_le_of_coprime_pair ha hcop
  have hlcm_dvd : a i * a j ∣ tupleLcm a :=
    hcop.mul_dvd_of_dvd_of_dvd (dvd_tupleLcm a i) (dvd_tupleLcm a j)
  have hmul_le_lcm : a i * a j ≤ tupleLcm a :=
    Nat.le_of_dvd (tupleLcm_pos ha) hlcm_dvd
  have hmul_le_int : (a i : ℤ) * a j ≤ tupleLcm a := by exact_mod_cast hmul_le_lcm
  have hai : (0 : ℤ) < a i := by exact_mod_cast ha i
  have haj : (0 : ℤ) < a j := by exact_mod_cast ha j
  linarith

/-- Appending positive coefficients strictly exceeding the Frobenius number of a coprime tuple
preserves the Frobenius number. -/
theorem frobeniusNumber_append_eq_left {k m : ℕ} {a : Fin k → ℕ} {c : Fin m → ℕ}
    (hc_pos : ∀ j, 0 < c j) (hcop : tupleGcd a = 1)
    (hgt : ∀ j, frobeniusNumber a < c j) :
    frobeniusNumber (Fin.append a c) = frobeniusNumber a := by
  have hsub : Set.range a ⊆ Set.range (Fin.append a c) := by
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castAdd m i, Fin.append_left a c i⟩
  have hcop_all : tupleGcd (Fin.append a c) = 1 :=
    tupleGcd_eq_one_of_range_subset hcop hsub
  rw [frobeniusNumber_eq_iff hcop_all]
  refine ⟨?_, fun b hb ↦ (isSolvable_of_frobeniusNumber_lt hcop hb).mono_range hsub⟩
  rw [isSolvable_iff]
  rintro ⟨x, hx⟩
  have hx_right : ∀ j : Fin m, x (Fin.natAdd k j) = 0 := by
    intro j
    by_contra hne
    have hxj_pos : 0 < x (Fin.natAdd k j) := Nat.pos_of_ne_zero hne
    have hterm_ge : (c j : ℤ) ≤
        ((Fin.append a c (Fin.natAdd k j) : ℕ) : ℤ) * (x (Fin.natAdd k j) : ℤ) := by
      rw [Fin.append_right]
      have hmul : c j ≤ c j * x (Fin.natAdd k j) := Nat.le_mul_of_pos_right (c j) hxj_pos
      exact_mod_cast hmul
    have hle_sum : ((Fin.append a c (Fin.natAdd k j) : ℕ) : ℤ) * (x (Fin.natAdd k j) : ℤ) ≤
        ∑ idx, ((Fin.append a c idx : ℕ) : ℤ) * (x idx : ℤ) :=
      Finset.single_le_sum (fun idx _ ↦ mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (Finset.mem_univ _)
    have hcj_gt : frobeniusNumber a < c j := hgt j
    have hcj_pos_int : (0 : ℤ) < c j := by exact_mod_cast hc_pos j
    have hsum_pos : 0 < ∑ idx, ((Fin.append a c idx : ℕ) : ℤ) * (x idx : ℤ) :=
      lt_of_lt_of_le (lt_of_lt_of_le hcj_pos_int hterm_ge) hle_sum
    linarith
  have hsolv_a : IsSolvable a (frobeniusNumber a) := by
    rw [isSolvable_iff]
    refine ⟨fun i ↦ x (Fin.castAdd m i), ?_⟩
    rw [← hx, Fin.sum_univ_add]
    have hzero_right : ∑ j : Fin m,
        ((Fin.append a c (Fin.natAdd k j) : ℕ) : ℤ) * (x (Fin.natAdd k j) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hx_right j, Nat.cast_zero, mul_zero]
    rw [hzero_right, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.append_left]
  exact not_isSolvable_frobeniusNumber hcop hsolv_a

/-- Prefix invariance of the Frobenius number: for `k < n`, if all coefficients `a i` are
positive, the first `k` coefficients are coprime (which implies `1 ≤ k`), and
`a j > frobeniusNumber (prefix)` for every `j ≥ k`, then `frobeniusNumber a` equals the Frobenius
number of the `k`-element prefix. -/
theorem frobeniusNumber_eq_prefix_of_gt {n k : ℕ} (hkn : k < n)
    {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    (hcop : tupleGcd (fun i : Fin k ↦ a (Fin.castLE hkn.le i)) = 1)
    (hgt : ∀ j : Fin n, k ≤ (j : ℕ) →
      frobeniusNumber (fun i : Fin k ↦ a (Fin.castLE hkn.le i)) < a j) :
    frobeniusNumber a = frobeniusNumber (fun i : Fin k ↦ a (Fin.castLE hkn.le i)) := by
  let pref : Fin k → ℕ := fun i ↦ a (Fin.castLE hkn.le i)
  let suff : Fin (n - k) → ℕ := fun j ↦ a ⟨k + j.1, by omega⟩
  have hrange : Set.range a = Set.range (Fin.append pref suff) := by
    ext m
    constructor
    · rintro ⟨idx, rfl⟩
      by_cases hlt : idx.1 < k
      · refine ⟨Fin.castAdd (n - k) ⟨idx.1, by omega⟩, ?_⟩
        rw [Fin.append_left]
        rfl
      · have hge : k ≤ idx.1 := Nat.le_of_not_lt hlt
        refine ⟨Fin.natAdd k ⟨idx.1 - k, by omega⟩, ?_⟩
        rw [Fin.append_right]
        dsimp [suff]
        congr 1
        ext
        dsimp
        omega
    · rintro ⟨idx, rfl⟩
      refine ⟨idx.addCases (fun i ↦ Fin.castLE (by omega) i) (fun j ↦ ⟨k + j.1, by omega⟩), ?_⟩
      exact Fin.addCases (m := k) (n := n - k)
        (motive := fun idx ↦
          a (idx.addCases (fun i ↦ Fin.castLE (by omega) i) (fun j ↦ ⟨k + j.1, by omega⟩)) =
            Fin.append pref suff idx)
        (fun i ↦ by simp [pref]) (fun j ↦ by simp [suff]) idx
  rw [frobeniusNumber_eq_of_range_eq hrange]
  refine frobeniusNumber_append_eq_left (fun j ↦ ha ⟨k + j.1, by omega⟩) hcop fun j ↦ ?_
  exact hgt ⟨k + j.1, by omega⟩ (by dsimp; omega)

/-- Three-variable specialization: for positive `a₁, a₂, a₃` with `Nat.Coprime a₁ a₂` and
`frobeniusNumber ![a₁, a₂] < a₃`, `frobeniusNumber ![a₁, a₂, a₃] = frobeniusNumber ![a₁, a₂]`. -/
theorem frobeniusNumber_three_eq_pair {a₁ a₂ a₃ : ℕ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (hcop : Nat.Coprime a₁ a₂) (hgt : frobeniusNumber ![a₁, a₂] < a₃) :
    frobeniusNumber ![a₁, a₂, a₃] = frobeniusNumber ![a₁, a₂] := by
  have ha_pos : ∀ i : Fin 3, 0 < (![a₁, a₂, a₃] : Fin 3 → ℕ) i := by
    intro i
    fin_cases i <;> assumption
  have hpref_eq : (fun i : Fin 2 ↦ (![a₁, a₂, a₃] : Fin 3 → ℕ) (Fin.castLE (by decide) i)) =
      ![a₁, a₂] := by
    ext i
    fin_cases i <;> rfl
  have hcop' : tupleGcd
      (fun i : Fin 2 ↦ (![a₁, a₂, a₃] : Fin 3 → ℕ) (Fin.castLE (by decide) i)) = 1 := by
    rw [hpref_eq, tupleGcd_pair]
    exact hcop.gcd_eq_one
  have h := frobeniusNumber_eq_prefix_of_gt (n := 3) (k := 2) (by decide) ha_pos hcop'
    (by
      intro j hj
      rw [hpref_eq]
      fin_cases j
      · simp at hj
      · simp at hj
      · simpa using hgt)
  rwa [hpref_eq] at h

/-- Scaled two-variable solvability for arbitrary `d = Nat.gcd a₁ a₂`: if `n ≥ 2` and all `a i`
are positive, then for every `k ≥ 1`, letting `d = Nat.gcd (a 0) (a 1)`, `a'₁ = a 0 / d`, and
`a'₂ = a 1 / d`, the equation `∑ i, a i * x i = ((a'₁ * a'₂ - (a'₁ + a'₂) + k) * d)` is solvable
in non-negative integers. -/
theorem isSolvable_of_gcd_pair_mul {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ} (ha : ∀ i, 0 < a i)
    {k : ℕ} (hk : 1 ≤ k) :
    let d := Nat.gcd (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)
    let a'₁ := a ⟨0, by omega⟩ / d
    let a'₂ := a ⟨1, by omega⟩ / d
    IsSolvable a (((a'₁ : ℤ) * a'₂ - (a'₁ + a'₂) + k) * d) := by
  intro d a'₁ a'₂
  have ha0 : 0 < a ⟨0, by omega⟩ := ha ⟨0, by omega⟩
  have ha1 : 0 < a ⟨1, by omega⟩ := ha ⟨1, by omega⟩
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ ha0
  have ha'₁_pos : 0 < a'₁ := Nat.div_pos (Nat.le_of_dvd ha0 (Nat.gcd_dvd_left _ _)) hd_pos
  have ha'₂_pos : 0 < a'₂ := Nat.div_pos (Nat.le_of_dvd ha1 (Nat.gcd_dvd_right _ _)) hd_pos
  have hcop' : Nat.Coprime a'₁ a'₂ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
  have hsolv_pair : IsSolvable ![a'₁, a'₂] ((a'₁ : ℤ) * a'₂ - (a'₁ + a'₂) + k) :=
    isSolvable_pair_of_gt ha'₁_pos ha'₂_pos hcop' (by linarith)
  rcases hsolv_pair with ⟨y, hy⟩
  have hy_pair : (a'₁ : ℤ) * (y 0 : ℤ) + (a'₂ : ℤ) * (y 1 : ℤ) =
      (a'₁ : ℤ) * a'₂ - (a'₁ + a'₂) + k := by
    rw [mem_solutionSet_iff, Fin.sum_univ_two] at hy
    simpa using hy
  have ha0_eq : a ⟨0, by omega⟩ = a'₁ * d := (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
  have ha1_eq : a ⟨1, by omega⟩ = a'₂ * d := (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
  rw [isSolvable_iff]
  refine ⟨fun idx ↦ if idx.1 = 0 then y 0 else if idx.1 = 1 then y 1 else 0, ?_⟩
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hne01 : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    simp [i₀, i₁] at hv
  have hsum_split :
      (∑ idx : Fin n, (a idx : ℤ) *
        ((if idx.1 = 0 then y 0 else if idx.1 = 1 then y 1 else 0 : ℕ) : ℤ)) =
      (a i₀ : ℤ) * (y 0 : ℤ) + (a i₁ : ℤ) * (y 1 : ℤ) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hne01.symm, Finset.mem_univ i₁⟩
    rw [← Finset.add_sum_erase _ _ hi₁_mem]
    have hrest : ∑ idx ∈ (Finset.univ.erase i₀).erase i₁,
        (a idx : ℤ) * ((if idx.1 = 0 then y 0 else if idx.1 = 1 then y 1 else 0 : ℕ) : ℤ) = 0 := by
      refine Finset.sum_eq_zero fun idx hidx ↦ ?_
      have hne1 : idx ≠ i₁ := (Finset.mem_erase.mp hidx).1
      have hne0 : idx ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hidx).2).1
      have hv0 : idx.1 ≠ 0 := fun h0 ↦ hne0 (Fin.ext h0)
      have hv1 : idx.1 ≠ 1 := fun h1 ↦ hne1 (Fin.ext h1)
      simp [hv0, hv1]
    rw [hrest, add_zero]
    simp [i₀, i₁]
  rw [hsum_split]
  have ha0_int : (a i₀ : ℤ) = (a'₁ : ℤ) * d := by exact_mod_cast ha0_eq
  have ha1_int : (a i₁ : ℤ) = (a'₂ : ℤ) * d := by exact_mod_cast ha1_eq
  rw [ha0_int, ha1_int]
  calc
    (a'₁ : ℤ) * d * (y 0 : ℤ) + (a'₂ : ℤ) * d * (y 1 : ℤ)
        = ((a'₁ : ℤ) * (y 0 : ℤ) + (a'₂ : ℤ) * (y 1 : ℤ)) * d := by ring
    _ = ((a'₁ : ℤ) * a'₂ - (a'₁ + a'₂) + k) * d := by rw [hy_pair]

/-- Exact 1-to-1 statement of scaled solvability when `Nat.gcd (a 0) (a 1) ≠ 1`: for `n ≥ 2`,
positive coefficients `a i`, and `k ≥ 1`, `((a'₁ * a'₂ - (a'₁ + a'₂) + k) * d)` is solvable in
non-negative integers. -/
theorem isSolvable_of_gcd_pair_ne_one_mul {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hd : Nat.gcd (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) ≠ 1)
    {k : ℕ} (hk : 1 ≤ k) :
    let d := Nat.gcd (a ⟨0, by omega⟩) (a ⟨1, by omega⟩)
    let a'₁ := a ⟨0, by omega⟩ / d
    let a'₂ := a ⟨1, by omega⟩ / d
    IsSolvable a (((a'₁ : ℤ) * a'₂ - (a'₁ + a'₂) + k) * d) := by
  intro d a'₁ a'₂
  have hd_gt_one : 1 < d :=
    Nat.lt_of_le_of_ne (Nat.gcd_pos_of_pos_left _ (ha ⟨0, by omega⟩)) (Ne.symm hd)
  have hd_pos : 0 < d := Nat.zero_lt_of_lt hd_gt_one
  have ha'₁_pos : 0 < a'₁ :=
    Nat.div_pos (Nat.le_of_dvd (ha ⟨0, by omega⟩) (Nat.gcd_dvd_left _ _)) hd_pos
  have ha'₂_pos : 0 < a'₂ :=
    Nat.div_pos (Nat.le_of_dvd (ha ⟨1, by omega⟩) (Nat.gcd_dvd_right _ _)) hd_pos
  have hcop' : Nat.Coprime a'₁ a'₂ := Nat.coprime_div_gcd_div_gcd hd_pos
  have hk_pos : (0 : ℤ) < k := by exact_mod_cast hk
  have hsolv_pair : IsSolvable ![a'₁, a'₂] ((a'₁ : ℤ) * a'₂ - (a'₁ + a'₂) + k) :=
    isSolvable_pair_of_gt ha'₁_pos ha'₂_pos hcop' (by linarith)
  have hscaled : IsSolvable (fun i : Fin 2 ↦ (![a'₁, a'₂] i) * d)
      (((a'₁ : ℤ) * a'₂ - (a'₁ + a'₂) + k) * d) := by
    rw [isSolvable_iff] at hsolv_pair ⊢
    rcases hsolv_pair with ⟨y, hy⟩
    refine ⟨y, ?_⟩
    rw [← hy, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    push_cast
    ring
  refine hscaled.mono_range ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨⟨0, by omega⟩, (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm⟩
  · exact ⟨⟨1, by omega⟩, (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm⟩

/-- Specialization of scaled two-variable solvability to `Nat.gcd (a 0) (a 1) = 2`: every even
integer `b > 2 * (a'₁ * a'₂ - (a'₁ + a'₂))` is solvable in non-negative integers. -/
theorem isSolvable_of_gcd_pair_eq_two_even {n : ℕ} (hn : 2 ≤ n) {a : Fin n → ℕ}
    (ha : ∀ i, 0 < a i) (hd : Nat.gcd (a ⟨0, by omega⟩) (a ⟨1, by omega⟩) = 2)
    {b : ℤ} (heven : Even b)
    (hb : 2 * (((a ⟨0, by omega⟩ / 2 : ℕ) : ℤ) * (a ⟨1, by omega⟩ / 2 : ℕ) -
      ((a ⟨0, by omega⟩ / 2 : ℕ) + (a ⟨1, by omega⟩ / 2 : ℕ))) < b) :
    IsSolvable a b := by
  rcases heven with ⟨m, rfl⟩
  let a'₁ : ℕ := a ⟨0, by omega⟩ / 2
  let a'₂ : ℕ := a ⟨1, by omega⟩ / 2
  let f : ℤ := (a'₁ : ℤ) * a'₂ - (a'₁ + a'₂)
  have hm_gt : f < m := by
    change 2 * f < m + m at hb
    linarith
  have hk_nonneg : 0 ≤ m - f := by linarith
  let k : ℕ := (m - f).toNat
  have hk_cast : (k : ℤ) = m - f := Int.toNat_of_nonneg hk_nonneg
  have hk_ge_one : 1 ≤ k := by omega
  have hsolv := isSolvable_of_gcd_pair_mul hn ha hk_ge_one
  dsimp only at hsolv
  rw [hd] at hsolv
  have htarget : ((a'₁ : ℤ) * a'₂ - (a'₁ + a'₂) + k) * (2 : ℕ) = m + m := by
    change (f + k) * 2 = m + m
    rw [hk_cast]
    ring
  simpa only [a'₁, a'₂, htarget] using hsolv

end Papers.arxiv_2408_17266
