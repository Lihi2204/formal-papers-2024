module

/- Source paper attribution (adapted work):
   Adapted and modified as an AI-generated Lean 4 formalization from:
   Bruce Fang, Pamela E. Harris, Brian M. Kamau, and David Wang,
   "Vacillating parking functions", arXiv:2402.02538 (v1),
   https://arxiv.org/abs/2402.02538v1.
   Copyright © 2024 Bruce Fang, Pamela E. Harris, Brian M. Kamau, David Wang.
   Source paper license: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranties; see Section 5 (Disclaimer of Warranties and
   Limitation of Liability) of CC BY 4.0. No endorsement by the original authors
   or licensor is implied. -/

public import Mathlib.Data.Rat.Floor
public import Papers.arxiv_2402_02538.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Generalization to `k`-Vacillating Parking Functions

This module proves the product enumeration formula for `k`-vacillating parking functions
`\mathrm{VPF}_n(k)` (`Papers.arxiv_2402_02538.kVacillatingParkingFunctions n k`) in terms of
`1`-vacillating parking functions `\mathrm{VPF}_m`
(`Papers.arxiv_2402_02538.vacillatingParkingFunctions m`).

For fixed `1 ≤ k`, partitioning the parking spots `Fin n` by residue class modulo `k` yields
`k` disjoint residue blocks of cardinalities `m_r = (n + k - 1 - r) / k` (so `m_r = a + 1` for
`r < b` and `m_r = a` for `b ≤ r` when `n = k * a + b` with `0 ≤ b < k`). Because every
candidate spot under the `k`-vacillating rule preserves residue modulo `k` and shifts quotient by
at most `1`, a preference tuple `x : Fin n → Fin n` belongs to `\mathrm{VPF}_n(k)` if and only if
each residue fiber has exact size `m_r` and its order-preserving subsequence of quotients belongs
to `\mathrm{VPF}_{m_r}`. Counting the resulting residue-assignment tuples via the multinomial
coefficient `n! / ∏_{t=0}^{k-1} ⌊(n + t) / k⌋!` yields the main product formula.

## Main declarations

* `Papers.arxiv_2402_02538.prod_floor_factorial_pos`,
  `Papers.arxiv_2402_02538.prod_floor_factorial_dvd_factorial`,
  `Papers.arxiv_2402_02538.prod_floor_factorial_eq`:
  positivity, exact factorial divisibility, and evaluation `(a!)^(k - b) * ((a + 1)!)^b` for
  `∏ t ∈ Finset.range k, ((n + t) / k).factorial`.
* `Papers.arxiv_2402_02538.card_kVacillatingParkingFunctions`,
  `Papers.arxiv_2402_02538.card_kVacillatingParkingFunctions_rat`:
  product enumeration formula for `|\mathrm{VPF}_n(k)|` when `1 ≤ k`, `n = k * a + b`, and
  `b ≤ k - 1`, in exact `ℕ` form and companion `ℚ`-cast form using `Nat.floor`.
* `Papers.arxiv_2402_02538.card_kVacillatingParkingFunctions_four_two`,
  `Papers.arxiv_2402_02538.card_kVacillatingParkingFunctions_five_two`,
  `Papers.arxiv_2402_02538.card_kVacillatingParkingFunctions_five_three`:
  explicit evaluations for `1 < k < n` (`(4, 2)`, `(5, 2)`, and `(5, 3)`).

## Source correspondence

* `arXiv:2402.02538v1`, Section 1 (`mythm` 4.1) and Section 4 (`\label{Generalization}`,
  Theorem 4.1 `\label{genearlgeneral}`):
  `Papers.arxiv_2402_02538.card_kVacillatingParkingFunctions`,
  `Papers.arxiv_2402_02538.card_kVacillatingParkingFunctions_rat`.
-/

public section

namespace Papers.arxiv_2402_02538

/-! ### Denominator product identities and divisibility -/

private theorem div_eq_ite_of_eq_mul_add {n k a b r : ℕ} (hk : 1 ≤ k)
    (hab : n = k * a + b) (hb : b < k) (hr : r < k) :
    (n + (k - 1 - r)) / k = if r < b then a + 1 else a := by
  have hkpos : 0 < k := hk
  split_ifs with hrb
  · have hsum : n + (k - 1 - r) = k * (a + 1) + (b - 1 - r) := by
      rw [hab, Nat.mul_add, mul_one]; omega
    rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), add_zero]
  · have hsum : n + (k - 1 - r) = k * a + (b + k - 1 - r) := by rw [hab]; omega
    rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), add_zero]

private theorem add_div_eq_ite_of_eq_mul_add {n k a b t : ℕ} (hk : 1 ≤ k)
    (hab : n = k * a + b) (hb : b < k) (ht : t < k) :
    (n + t) / k = if t < k - b then a else a + 1 := by
  have hkpos : 0 < k := hk
  split_ifs with htb
  · have hsum : n + t = k * a + (b + t) := by rw [hab, Nat.add_assoc]
    rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), add_zero]
  · have hsum : n + t = k * (a + 1) + (b + t - k) := by
      rw [hab, Nat.mul_add, mul_one]; omega
    rw [hsum, Nat.mul_add_div hkpos, Nat.div_eq_of_lt (by omega), add_zero]

private theorem sum_range_residue_spot_count (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r ∈ Finset.range k, (n + (k - 1 - r)) / k = n := by
  let a := n / k
  let b := n % k
  have hab : n = k * a + b := (Nat.div_add_mod n k).symm
  have hb : b < k := Nat.mod_lt n hk
  calc
    ∑ r ∈ Finset.range k, (n + (k - 1 - r)) / k
        = ∑ r ∈ Finset.range k, (if r < b then a + 1 else a) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          exact div_eq_ite_of_eq_mul_add hk hab hb (Finset.mem_range.mp hr)
    _ = ∑ r ∈ Finset.range k, (a + if r < b then 1 else 0) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_; split_ifs <;> ring
    _ = (∑ _ ∈ Finset.range k, a) + ∑ r ∈ Finset.range k, (if r < b then 1 else 0) :=
          Finset.sum_add_distrib
    _ = k * a + b := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_ite,
            Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
          congr 1
          have hflt : (Finset.range k).filter (· < b) = Finset.range b := by
            ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hflt, Finset.card_range]
    _ = n := hab.symm

private theorem prod_floor_factorial_eq_prod_residue (n k : ℕ) :
    (∏ t ∈ Finset.range k, ((n + t) / k).factorial) =
      ∏ r ∈ Finset.range k, ((n + (k - 1 - r)) / k).factorial := by
  refine Finset.prod_bij (fun t _ ↦ k - 1 - t)
    (fun t ht ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp ht; omega))
    (fun t₁ ht₁ t₂ ht₂ h ↦ by
      have h₁ := Finset.mem_range.mp ht₁
      have h₂ := Finset.mem_range.mp ht₂
      omega)
    (fun r hr ↦ ⟨k - 1 - r, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr; omega),
      by have := Finset.mem_range.mp hr; omega⟩)
    (fun t ht ↦ by
      have ht' := Finset.mem_range.mp ht
      have hsub : k - 1 - (k - 1 - t) = t := by omega
      rw [hsub])

/-- Positivity of the factorial product `∏_{t=0}^{k-1} ⌊(n + t) / k⌋!` for all `n, k : ℕ`. -/
theorem prod_floor_factorial_pos (n k : ℕ) :
    0 < ∏ t ∈ Finset.range k, ((n + t) / k).factorial :=
  Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _

/-- Exact divisibility of `n!` by `∏_{t=0}^{k-1} ⌊(n + t) / k⌋!` whenever `1 ≤ k`. -/
theorem prod_floor_factorial_dvd_factorial {n k : ℕ} (hk : 1 ≤ k) :
    (∏ t ∈ Finset.range k, ((n + t) / k).factorial) ∣ n.factorial := by
  rw [prod_floor_factorial_eq_prod_residue n k]
  conv_rhs => rw [← sum_range_residue_spot_count n hk]
  exact Nat.prod_factorial_dvd_factorial_sum (Finset.range k) fun r ↦ (n + (k - 1 - r)) / k

/-- Explicit evaluation of `∏_{t=0}^{k-1} ⌊(n + t) / k⌋!` when `n = k * a + b` with `0 ≤ b ≤ k - 1`
and `1 ≤ k`, equal to `(a!)^(k - b) * ((a + 1)!)^b`. -/
theorem prod_floor_factorial_eq {n k a b : ℕ} (hk : 1 ≤ k)
    (hab : n = k * a + b) (hb : b ≤ k - 1) :
    (∏ t ∈ Finset.range k, ((n + t) / k).factorial) =
      (a.factorial) ^ (k - b) * ((a + 1).factorial) ^ b := by
  have hb_lt : b < k := by omega
  have hprod :
      (∏ t ∈ Finset.range k, ((n + t) / k).factorial) =
        ∏ t ∈ Finset.range k, (if t < k - b then a.factorial else (a + 1).factorial) := by
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    rw [add_div_eq_ite_of_eq_mul_add hk hab hb_lt (Finset.mem_range.mp ht)]
    split_ifs <;> rfl
  rw [hprod, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have h1 : (Finset.range k).filter (· < k - b) = Finset.range (k - b) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have h2 : (Finset.range k).filter (fun t ↦ ¬ t < k - b) = Finset.Ico (k - b) k := by
    ext t; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, h2, Finset.card_range, Nat.card_Ico, show k - (k - b) = b by omega]

/-! ### Residue blocks and single-step operational projection -/

private def residueSpotCount (n k : ℕ) (r : Fin k) : ℕ :=
  (n + (k - 1 - r.1)) / k

private lemma lt_residueSpotCount_iff {n k : ℕ} (hk : 1 ≤ k) (r : Fin k) (q : ℕ) :
    k * q + r.1 < n ↔ q < residueSpotCount n k r := by
  dsimp [residueSpotCount]
  have hr : r.1 < k := r.2
  constructor
  · intro hlt
    have hle : k * (q + 1) ≤ n + (k - 1 - r.1) := by
      have : k * (q + 1) = k * q + k := Nat.mul_succ k q; omega
    exact Nat.lt_of_succ_le
      ((Nat.le_div_iff_mul_le hk).mpr (by simpa [Nat.mul_comm] using hle))
  · intro hq
    have hmul : (q + 1) * k ≤ n + (k - 1 - r.1) :=
      (Nat.le_div_iff_mul_le hk).mp (Nat.succ_le_of_lt hq)
    have : k * (q + 1) = k * q + k := Nat.mul_succ k q
    rw [Nat.mul_comm] at hmul; omega

private lemma div_lt_residueSpotCount {n k : ℕ} (hk : 1 ≤ k) {r : Fin k} {p : Fin n}
    (hp : p.1 % k = r.1) : p.1 / k < residueSpotCount n k r := by
  refine (lt_residueSpotCount_iff hk r (p.1 / k)).mp ?_
  rw [← hp, Nat.div_add_mod p.1 k]; exact p.2

private def embedSpot {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (q : Fin (residueSpotCount n k r)) : Fin n :=
  ⟨k * q.1 + r.1, (lt_residueSpotCount_iff hk r q.1).mpr q.2⟩

@[simp]
private lemma embedSpot_val {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (q : Fin (residueSpotCount n k r)) : (embedSpot hk r q).1 = k * q.1 + r.1 := rfl

private lemma embedSpot_mod {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (q : Fin (residueSpotCount n k r)) : (embedSpot hk r q).1 % k = r.1 := by
  rw [embedSpot_val, Nat.mul_add_mod, Nat.mod_eq_of_lt r.2]

private lemma embedSpot_div {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (q : Fin (residueSpotCount n k r)) : (embedSpot hk r q).1 / k = q.1 := by
  rw [embedSpot_val, Nat.mul_add_div hk, Nat.div_eq_of_lt r.2, add_zero]

private lemma embedSpot_injective {n k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    Function.Injective (embedSpot (n := n) hk r) := by
  intro q₁ q₂ h
  have hval := congrArg Fin.val h; simp only [embedSpot_val] at hval
  ext; have : k * q₁.1 = k * q₂.1 := by omega
  exact Nat.eq_of_mul_eq_mul_left hk this

private lemma embedSpot_div_eq {n k : ℕ} (hk : 1 ≤ k) {r : Fin k} {p : Fin n}
    (hp : p.1 % k = r.1) :
    embedSpot hk r ⟨p.1 / k, div_lt_residueSpotCount hk hp⟩ = p := by
  ext; simp [embedSpot_val, ← hp, Nat.div_add_mod]

private lemma embedSpot_add_one {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    {q : Fin (residueSpotCount n k r)} (hq : q.1 + 1 < residueSpotCount n k r) :
    (embedSpot hk r q).1 + k = (embedSpot hk r ⟨q.1 + 1, hq⟩).1 := by
  simp only [embedSpot_val]; ring

private lemma embedSpot_sub_one {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    {q : Fin (residueSpotCount n k r)} (hq : 1 ≤ q.1) :
    (embedSpot hk r q).1 - k =
      (embedSpot hk r ⟨q.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) q.2⟩).1 := by
  simp only [embedSpot_val]; rw [Nat.mul_sub_left_distrib, mul_one]
  have hk_le : k ≤ k * q.1 := Nat.le_mul_of_pos_right k hq; omega

private def projOcc {n k : ℕ} (hk : 1 ≤ k) (r : Fin k) (occ : Finset (Fin n)) :
    Finset (Fin (residueSpotCount n k r)) :=
  Finset.univ.filter fun q ↦ embedSpot hk r q ∈ occ

@[simp]
private lemma mem_projOcc {n k : ℕ} (hk : 1 ≤ k) (r : Fin k) (occ : Finset (Fin n))
    (q : Fin (residueSpotCount n k r)) : q ∈ projOcc hk r occ ↔ embedSpot hk r q ∈ occ := by
  simp [projOcc]

private lemma projOcc_empty {n k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    projOcc hk r (∅ : Finset (Fin n)) = ∅ := by ext q; simp

private lemma projOcc_insert_of_mod_ne {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (occ : Finset (Fin n)) {s : Fin n} (hs : s.1 % k ≠ r.1) :
    projOcc hk r (insert s occ) = projOcc hk r occ := by
  ext q; simp only [mem_projOcc, Finset.mem_insert]
  exact ⟨fun h ↦ h.elim (fun heq ↦ absurd (heq ▸ embedSpot_mod hk r q) hs) id, Or.inr⟩

private lemma projOcc_insert_embedSpot {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (occ : Finset (Fin n)) (q : Fin (residueSpotCount n k r)) :
    projOcc hk r (insert (embedSpot hk r q) occ) = insert q (projOcc hk r occ) := by
  ext u; simp only [mem_projOcc, Finset.mem_insert, (embedSpot_injective hk r).eq_iff]

private lemma vacillatingCandidates_embedSpot {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (q : Fin (residueSpotCount n k r)) :
    vacillatingCandidates k (embedSpot hk r q) =
      (vacillatingCandidates 1 q).map (embedSpot hk r) := by
  have hk_le_iff : k ≤ (embedSpot hk r q).1 ↔ 1 ≤ q.1 := by
    simp only [embedSpot_val]
    constructor
    · intro hle
      by_contra hlt
      have hq0 : q.1 = 0 := by omega
      have : r.1 < k := r.2
      rw [hq0, mul_zero, zero_add] at hle
      omega
    · intro hq1
      have : k ≤ k * q.1 := Nat.le_mul_of_pos_right k hq1
      omega
  have hadd_iff : (embedSpot hk r q).1 + k < n ↔ q.1 + 1 < residueSpotCount n k r := by
    rw [embedSpot_val, ← lt_residueSpotCount_iff hk r (q.1 + 1)]
    have hring : k * (q.1 + 1) + r.1 = k * q.1 + r.1 + k := by ring
    rw [hring]
  by_cases h1 : 1 ≤ q.1 <;> by_cases h2 : q.1 + 1 < residueSpotCount n k r
  · have h1' : k ≤ (embedSpot hk r q).1 := hk_le_iff.mpr h1
    have h2' : (embedSpot hk r q).1 + k < n := hadd_iff.mpr h2
    rw [vacillatingCandidates_of_le_of_lt h1' h2', vacillatingCandidates_of_le_of_lt h1 h2]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Fin.ext_iff, true_and, and_true]
    exact ⟨embedSpot_sub_one hk r h1, embedSpot_add_one hk r h2⟩
  · have h1' : k ≤ (embedSpot hk r q).1 := hk_le_iff.mpr h1
    have h2' : n ≤ (embedSpot hk r q).1 + k := Nat.not_lt.mp (fun h ↦ h2 (hadd_iff.mp h))
    rw [vacillatingCandidates_of_le_of_ge h1' h2',
      vacillatingCandidates_of_le_of_ge h1 (Nat.not_lt.mp h2)]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Fin.ext_iff, true_and, and_true]
    exact embedSpot_sub_one hk r h1
  · have h1' : (embedSpot hk r q).1 < k := Nat.not_le.mp (fun h ↦ h1 (hk_le_iff.mp h))
    have h2' : (embedSpot hk r q).1 + k < n := hadd_iff.mpr h2
    rw [vacillatingCandidates_of_lt_of_lt h1' h2',
      vacillatingCandidates_of_lt_of_lt (Nat.not_le.mp h1) h2]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, Fin.ext_iff, true_and, and_true]
    exact embedSpot_add_one hk r h2
  · have h1' : (embedSpot hk r q).1 < k := Nat.not_le.mp (fun h ↦ h1 (hk_le_iff.mp h))
    have h2' : n ≤ (embedSpot hk r q).1 + k := Nat.not_lt.mp (fun h ↦ h2 (hadd_iff.mp h))
    rw [vacillatingCandidates_of_lt_of_ge h1' h2',
      vacillatingCandidates_of_lt_of_ge (Nat.not_le.mp h1) (Nat.not_lt.mp h2)]
    rfl

private lemma vacillatingStep_embedSpot {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    (occ : Finset (Fin n)) (q : Fin (residueSpotCount n k r)) :
    vacillatingStep k occ (embedSpot hk r q) =
      (vacillatingStep 1 (projOcc hk r occ) q).map (embedSpot hk r) := by
  have hpred :
      ((fun s : Fin n ↦ decide (s ∉ occ)) ∘ embedSpot hk r) =
        fun u : Fin (residueSpotCount n k r) ↦ decide (u ∉ projOcc hk r occ) := by
    funext u
    simp [mem_projOcc]
  rw [vacillatingStep_def, vacillatingStep_def, vacillatingCandidates_embedSpot hk r q,
    List.find?_map, hpred]

/-! ### Multi-step residue projection of `vacillatingRun` -/

private def projPrefs {n k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    List (Fin n) → List (Fin (residueSpotCount n k r))
  | [] => []
  | p :: ps =>
    if hp : p.1 % k = r.1 then
      ⟨p.1 / k, div_lt_residueSpotCount hk hp⟩ :: projPrefs hk r ps
    else
      projPrefs hk r ps

@[simp]
private lemma projPrefs_nil {n k : ℕ} (hk : 1 ≤ k) (r : Fin k) :
    projPrefs hk r ([] : List (Fin n)) = [] := rfl

private lemma projPrefs_cons_eq {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    {p : Fin n} (hp : p.1 % k = r.1) (ps : List (Fin n)) :
    projPrefs hk r (p :: ps) =
      ⟨p.1 / k, div_lt_residueSpotCount hk hp⟩ :: projPrefs hk r ps := by
  change dite (p.1 % k = r.1)
    (fun hp' ↦ ⟨p.1 / k, div_lt_residueSpotCount hk hp'⟩ :: projPrefs hk r ps)
    (fun _ ↦ projPrefs hk r ps) = _
  split_ifs
  rfl

private lemma projPrefs_cons_ne {n k : ℕ} (hk : 1 ≤ k) (r : Fin k)
    {p : Fin n} (hp : p.1 % k ≠ r.1) (ps : List (Fin n)) :
    projPrefs hk r (p :: ps) = projPrefs hk r ps := by
  change dite (p.1 % k = r.1)
    (fun hp' ↦ ⟨p.1 / k, div_lt_residueSpotCount hk hp'⟩ :: projPrefs hk r ps)
    (fun _ ↦ projPrefs hk r ps) = _
  split_ifs
  · contradiction
  · rfl

private lemma isSome_vacillatingRun_iff_forall {n k : ℕ} (hk : 1 ≤ k)
    (occ : Finset (Fin n)) (ps : List (Fin n)) :
    (vacillatingRun k occ ps).isSome = true ↔
      ∀ r : Fin k, (vacillatingRun 1 (projOcc hk r occ) (projPrefs hk r ps)).isSome = true := by
  induction ps generalizing occ with
  | nil => simp
  | cons p ps ih =>
    let r₀ : Fin k := ⟨p.1 % k, Nat.mod_lt p.1 hk⟩
    have hr₀ : p.1 % k = r₀.1 := rfl
    let q₀ : Fin (residueSpotCount n k r₀) := ⟨p.1 / k, div_lt_residueSpotCount hk hr₀⟩
    have hp_eq : embedSpot hk r₀ q₀ = p := embedSpot_div_eq hk hr₀
    have hstep₀ : vacillatingStep k occ p =
        (vacillatingStep 1 (projOcc hk r₀ occ) q₀).map (embedSpot hk r₀) := by
      rw [← hp_eq, vacillatingStep_embedSpot hk r₀ occ q₀]
    rw [vacillatingRun_cons]
    cases h1 : vacillatingStep 1 (projOcc hk r₀ occ) q₀ with
    | none =>
      have hk_none : vacillatingStep k occ p = none := by rw [hstep₀, h1]; rfl
      simp only [hk_none, Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
      refine ⟨r₀, ?_⟩
      rw [projPrefs_cons_eq hk r₀ hr₀, vacillatingRun_cons]
      have hqeq : (⟨p.1 / k, div_lt_residueSpotCount hk hr₀⟩ :
          Fin (residueSpotCount n k r₀)) = q₀ := rfl
      rw [hqeq, h1]
      simp
    | some q' =>
      have hk_some : vacillatingStep k occ p = some (embedSpot hk r₀ q') := by
        rw [hstep₀, h1]; rfl
      simp only [hk_some, Option.isSome_map, ih (insert (embedSpot hk r₀ q') occ)]
      constructor
      · intro h r
        by_cases hr : r = r₀
        · subst hr
          rw [projPrefs_cons_eq hk r₀ hr₀, vacillatingRun_cons]
          have hqeq : (⟨p.1 / k, div_lt_residueSpotCount hk hr₀⟩ :
              Fin (residueSpotCount n k r₀)) = q₀ := rfl
          rw [hqeq, h1]
          simp only [Option.isSome_map]
          have hres := h r₀
          rwa [projOcc_insert_embedSpot] at hres
        · have hne : p.1 % k ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm)
          rw [projPrefs_cons_ne hk r hne]
          have hs_ne : (embedSpot hk r₀ q').1 % k ≠ r.1 := by
            rw [embedSpot_mod]; exact fun heq ↦ hr (Fin.ext heq.symm)
          have hres := h r
          rwa [projOcc_insert_of_mod_ne hk r occ hs_ne] at hres
      · intro h r
        by_cases hr : r = r₀
        · subst hr
          have hres := h r₀
          rw [projPrefs_cons_eq hk r₀ hr₀, vacillatingRun_cons] at hres
          have hqeq : (⟨p.1 / k, div_lt_residueSpotCount hk hr₀⟩ :
              Fin (residueSpotCount n k r₀)) = q₀ := rfl
          rw [hqeq, h1] at hres
          simp only [Option.isSome_map] at hres
          rwa [projOcc_insert_embedSpot]
        · have hne : p.1 % k ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm)
          have hs_ne : (embedSpot hk r₀ q').1 % k ≠ r.1 := by
            rw [embedSpot_mod]; exact fun heq ↦ hr (Fin.ext heq.symm)
          rw [projOcc_insert_of_mod_ne hk r occ hs_ne]
          have hres := h r
          rwa [projPrefs_cons_ne hk r hne] at hres

private lemma sum_length_projPrefs {n k : ℕ} (hk : 1 ≤ k) (ps : List (Fin n)) :
    ∑ r : Fin k, (projPrefs hk r ps).length = ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    let r₀ : Fin k := ⟨p.1 % k, Nat.mod_lt p.1 hk⟩
    have hsplit : ∀ r : Fin k,
        (projPrefs hk r (p :: ps)).length =
          (projPrefs hk r ps).length + (if r = r₀ then 1 else 0) := fun r ↦ by
      by_cases hr : r = r₀
      · subst hr; rw [projPrefs_cons_eq hk r₀ rfl]; simp
      · have hne : p.1 % k ≠ r.1 := fun heq ↦ hr (Fin.ext heq.symm)
        rw [projPrefs_cons_ne hk r hne]; simp [hr]
    rw [Finset.sum_congr rfl fun r _ ↦ hsplit r, Finset.sum_add_distrib, ih]
    simp [Finset.sum_ite_eq', Finset.mem_univ]

private lemma length_projPrefs_eq_card_filter {n k : ℕ} (hk : 1 ≤ k)
    (x : Fin n → Fin n) (r : Fin k) :
    (projPrefs hk r (List.ofFn x)).length =
      (Finset.univ.filter fun i : Fin n ↦ (x i).1 % k = r.1).card := by
  have hgen : ∀ (m : ℕ) (g : Fin m → Fin n),
      (projPrefs hk r (List.ofFn g)).length =
        (Finset.univ.filter fun i : Fin m ↦ (g i).1 % k = r.1).card := by
    intro m g
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ]
      have hcard :
          (Finset.univ.filter fun i : Fin (m + 1) ↦ (g i).1 % k = r.1).card =
            (if (g 0).1 % k = r.1 then 1 else 0) +
              (Finset.univ.filter fun i : Fin m ↦ (g i.succ).1 % k = r.1).card := by
        rw [Finset.card_filter, Fin.sum_univ_succ, ← Finset.card_filter]
      rw [hcard, ← ih (fun i ↦ g i.succ)]
      by_cases hp : (g 0).1 % k = r.1
      · rw [projPrefs_cons_eq hk r hp, List.length_cons, Nat.add_comm]
        simp [hp]
      · rw [projPrefs_cons_ne hk r hp]
        simp [hp]
  exact hgen n x

private lemma sum_residueSpotCount (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∑ r : Fin k, residueSpotCount n k r = n := by
  simp only [residueSpotCount]
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ (n + (k - 1 - r)) / k) k]
  exact sum_range_residue_spot_count n hk

private lemma length_projPrefs_le_residueSpotCount {n k : ℕ} (hk : 1 ≤ k)
    (r : Fin k) (ps : List (Fin n))
    (h : (vacillatingRun 1 ∅ (projPrefs hk r ps)).isSome = true) :
    (projPrefs hk r ps).length ≤ residueSpotCount n k r := by
  obtain ⟨ss, hss⟩ := Option.isSome_iff_exists.mp h
  have hlen := vacillatingRun_length hss
  have hnodup := vacillatingRun_nodup hss
  rw [← hlen, ← List.toFinset_card_of_nodup hnodup]
  simpa [Fintype.card_fin] using Finset.card_le_univ ss.toFinset

private lemma card_fiber_eq_of_isKVacillating {n k : ℕ} (hk : 1 ≤ k) {x : Fin n → Fin n}
    (hx : IsKVacillatingParkingFunction k x) (r : Fin k) :
    (Finset.univ.filter fun i : Fin n ↦ (x i).1 % k = r.1).card = residueSpotCount n k r := by
  have hrun : (vacillatingRun k ∅ (List.ofFn x)).isSome = true := by
    rwa [isKVacillatingParkingFunction_def, isSome_vacillatingOutcome] at hx
  have hall := (isSome_vacillatingRun_iff_forall hk ∅ (List.ofFn x)).mp hrun
  have hle : ∀ s : Fin k,
      (projPrefs hk s (List.ofFn x)).length ≤ residueSpotCount n k s := fun s ↦ by
    have hs := hall s
    rw [projOcc_empty] at hs
    exact length_projPrefs_le_residueSpotCount hk s (List.ofFn x) hs
  have hsum_eq :
      ∑ s : Fin k, (projPrefs hk s (List.ofFn x)).length =
        ∑ s : Fin k, residueSpotCount n k s := by
    rw [sum_length_projPrefs hk (List.ofFn x), sum_residueSpotCount n hk, List.length_ofFn]
  have heq := (Finset.sum_eq_sum_iff_of_le fun s _ ↦ hle s).mp hsum_eq r (Finset.mem_univ r)
  rw [← length_projPrefs_eq_card_filter hk x r]
  exact heq

/-! ### Decomposition bijection for `\mathrm{VPF}_n(k)` -/

private def residueColor {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → Fin n) (i : Fin n) : Fin k :=
  ⟨(x i).1 % k, Nat.mod_lt _ hk⟩

private lemma projPrefs_ofFn_eq_of_fiber {n k : ℕ} (hk : 1 ≤ k) (x : Fin n → Fin n)
    (r : Fin k) {m : ℕ}
    (hm : (Finset.univ.filter fun i : Fin n ↦ residueColor hk x i = r).card = m) :
    projPrefs hk r (List.ofFn x) =
      List.ofFn (fun j : Fin m ↦
        ⟨(x ((Finset.univ.filter fun i : Fin n ↦
            residueColor hk x i = r).orderEmbOfFin hm j)).1 / k,
          div_lt_residueSpotCount hk (congrArg Fin.val (Finset.mem_filter.mp
            (Finset.orderEmbOfFin_mem _ hm j)).2)⟩) := by
  let S := Finset.univ.filter fun i : Fin n ↦ residueColor hk x i = r
  have hsort : S.sort (· ≤ ·) =
      (List.finRange n).filter (fun i ↦ decide (residueColor hk x i = r)) := by
    have hpw1 : (S.sort (· ≤ ·)).Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hpw2 : ((List.finRange n).filter (fun i ↦ decide (residueColor hk x i = r))).Pairwise
        (· ≤ ·) := (List.sortedLT_finRange n).sortedLE.pairwise.filter _
    have hperm :
        List.Perm (S.sort (· ≤ ·))
          ((List.finRange n).filter (fun i ↦ decide (residueColor hk x i = r))) :=
      (List.perm_ext_iff_of_nodup (S.sort_nodup (· ≤ ·)) ((List.nodup_finRange n).filter _)).mpr
        fun i ↦ by simp [S]
    exact List.Perm.eq_of_pairwise' hpw1 hpw2 hperm
  have hmap_proj : ∀ (l : List (Fin n)),
      (projPrefs hk r (l.map x)).map Fin.val =
        ((l.filter (fun i ↦ decide (residueColor hk x i = r))).map fun i ↦ (x i).1 / k) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.filter_cons]
      by_cases hi : residueColor hk x i = r
      · have hp : (x i).1 % k = r.1 := congrArg Fin.val hi
        rw [projPrefs_cons_eq hk r hp, List.map_cons, ih]
        simp [hi]
      · have hp : (x i).1 % k ≠ r.1 := fun heq ↦ hi (Fin.ext heq)
        rw [projPrefs_cons_ne hk r hp, ih]
        simp [hi]
  have hval_eq :
      (projPrefs hk r (List.ofFn x)).map Fin.val =
        (List.ofFn (fun j : Fin m ↦
          (⟨(x (S.orderEmbOfFin hm j)).1 / k,
            div_lt_residueSpotCount hk (congrArg Fin.val (Finset.mem_filter.mp
              (Finset.orderEmbOfFin_mem S hm j)).2)⟩ : Fin (residueSpotCount n k r)))).map
            Fin.val := by
    rw [List.ofFn_eq_map, hmap_proj (List.finRange n), ← hsort,
      ← Finset.listMap_orderEmbOfFin_finRange S hm, List.map_map, List.ofFn_eq_map, List.map_map]
    rfl
  have hlen :
      (projPrefs hk r (List.ofFn x)).length =
        (List.ofFn (fun j : Fin m ↦
          (⟨(x (S.orderEmbOfFin hm j)).1 / k,
            div_lt_residueSpotCount hk (congrArg Fin.val (Finset.mem_filter.mp
              (Finset.orderEmbOfFin_mem S hm j)).2)⟩ : Fin (residueSpotCount n k r)))).length := by
    have := congrArg List.length hval_eq
    simpa using this
  refine List.ext_getElem hlen fun t ht₁ ht₂ ↦ ?_
  have ht_val := congrArg (fun l : List ℕ ↦ l[t]?) hval_eq
  rw [List.getElem?_eq_getElem (by simpa using ht₁),
    List.getElem?_eq_getElem (by simpa using ht₂)] at ht_val
  simp only [List.getElem_map, Option.some.injEq] at ht_val
  exact Fin.ext ht_val

private def residuePlacementDomain (n k : ℕ) : Finset (Fin n → Fin k) :=
  Finset.univ.filter fun c : Fin n → Fin k ↦
    ∀ r : Fin k, (Finset.univ.filter fun i : Fin n ↦ c i = r).card = residueSpotCount n k r

@[simp]
private lemma mem_residuePlacementDomain {n k : ℕ} (c : Fin n → Fin k) :
    c ∈ residuePlacementDomain n k ↔
      ∀ r : Fin k, (Finset.univ.filter fun i : Fin n ↦ c i = r).card = residueSpotCount n k r := by
  simp [residuePlacementDomain]

private def fiberTuple {n k : ℕ} (hk : 1 ≤ k) (c : Fin n → Fin k)
    (hc : c ∈ residuePlacementDomain n k)
    (y : ∀ r : Fin k, Fin (residueSpotCount n k r) → Fin (residueSpotCount n k r))
    (i : Fin n) : Fin n :=
  let r := c i
  let S := Finset.univ.filter fun j : Fin n ↦ c j = r
  let hS : S.card = residueSpotCount n k r := (mem_residuePlacementDomain c).mp hc r
  let idx : Fin (residueSpotCount n k r) :=
    (S.orderIsoOfFin hS).symm ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
  embedSpot hk r (y r idx)

private lemma residueColor_fiberTuple {n k : ℕ} (hk : 1 ≤ k) (c : Fin n → Fin k)
    (hc : c ∈ residuePlacementDomain n k)
    (y : ∀ r : Fin k, Fin (residueSpotCount n k r) → Fin (residueSpotCount n k r)) :
    residueColor hk (fiberTuple hk c hc y) = c := by
  funext i
  ext
  have hmod : (fiberTuple hk c hc y i).1 % k = (c i).1 := by
    dsimp only [fiberTuple]
    exact embedSpot_mod hk (c i) _
  exact hmod

private lemma fiberTuple_orderEmbOfFin {n k : ℕ} (hk : 1 ≤ k) (c : Fin n → Fin k)
    (hc : c ∈ residuePlacementDomain n k)
    (y : ∀ r : Fin k, Fin (residueSpotCount n k r) → Fin (residueSpotCount n k r))
    (r : Fin k) (j : Fin (residueSpotCount n k r)) :
    let S := Finset.univ.filter fun i : Fin n ↦ c i = r
    let hS : S.card = residueSpotCount n k r := (mem_residuePlacementDomain c).mp hc r
    fiberTuple hk c hc y (S.orderEmbOfFin hS j) = embedSpot hk r (y r j) := by
  dsimp only [fiberTuple]
  set S := Finset.univ.filter fun i : Fin n ↦ c i = r
  set hS : S.card = residueSpotCount n k r := (mem_residuePlacementDomain c).mp hc r
  have hidx_gen : ∀ (r' : Fin k) (hr' : c (S.orderEmbOfFin hS j) = r'),
      embedSpot hk r' (y r'
        (((Finset.univ.filter fun j_1 : Fin n ↦ c j_1 = r').orderIsoOfFin
          ((mem_residuePlacementDomain c).mp hc r')).symm
            ⟨S.orderEmbOfFin hS j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩⟩)) =
      embedSpot hk r (y r j) := by
    intro r' hr'
    have hrr : r' = r := hr'.symm.trans
      (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hS j)).2
    subst hrr
    have hidx_eq :
        ((Finset.univ.filter fun j_1 : Fin n ↦ c j_1 = r').orderIsoOfFin
          ((mem_residuePlacementDomain c).mp hc r')).symm
            ⟨S.orderEmbOfFin hS j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr'⟩⟩ = j := by
      apply ((Finset.univ.filter fun j_1 : Fin n ↦ c j_1 = r').orderIsoOfFin
        ((mem_residuePlacementDomain c).mp hc r')).injective
      ext
      simp [S]
    rw [hidx_eq]
  exact hidx_gen (c (S.orderEmbOfFin hS j)) rfl

private lemma card_kVacillating_eq_card_prod {n k : ℕ} (hk : 1 ≤ k) :
    (kVacillatingParkingFunctions n k).card =
      (residuePlacementDomain n k).card *
        ∏ r : Fin k, (vacillatingParkingFunctions (residueSpotCount n k r)).card := by
  let T := (residuePlacementDomain n k).sigma fun _ ↦
    Fintype.piFinset fun r : Fin k ↦ vacillatingParkingFunctions (residueSpotCount n k r)
  have hTcard : T.card =
      (residuePlacementDomain n k).card *
        ∏ r : Fin k, (vacillatingParkingFunctions (residueSpotCount n k r)).card := by
    simp [T, Finset.card_sigma, Fintype.card_piFinset]
  rw [← hTcard]
  symm
  let F : (p : (c : Fin n → Fin k) ×
      ((r : Fin k) → Fin (residueSpotCount n k r) → Fin (residueSpotCount n k r))) →
      p ∈ T → Fin n → Fin n :=
    fun p hp ↦ fiberTuple hk p.1 (Finset.mem_sigma.mp hp).1 p.2
  refine Finset.card_bij F
    (fun ⟨c, y⟩ hcy ↦ ?_)
    (fun ⟨c₁, y₁⟩ h₁ ⟨c₂, y₂⟩ h₂ heq ↦ ?_)
    (fun x hx ↦ ?_)
  · have hmem := Finset.mem_sigma.mp hcy
    have hc := hmem.1
    have hy : ∀ r : Fin k, y r ∈ vacillatingParkingFunctions (residueSpotCount n k r) :=
      Fintype.mem_piFinset.mp hmem.2
    let x := fiberTuple hk c hc y
    change x ∈ kVacillatingParkingFunctions n k
    rw [mem_kVacillatingParkingFunctions, isKVacillatingParkingFunction_def,
      isSome_vacillatingOutcome, isSome_vacillatingRun_iff_forall hk ∅ (List.ofFn x)]
    intro r
    rw [projOcc_empty]
    have hcol : residueColor hk x = c := residueColor_fiberTuple hk c hc y
    have hS : (Finset.univ.filter fun i : Fin n ↦ residueColor hk x i = r).card =
        residueSpotCount n k r := by
      simpa [hcol] using (mem_residuePlacementDomain c).mp hc r
    rw [projPrefs_ofFn_eq_of_fiber hk x r hS]
    have hyr := mem_vacillatingParkingFunctions.mp (hy r)
    rw [isVacillatingParkingFunction_def, isKVacillatingParkingFunction_def,
      isSome_vacillatingOutcome] at hyr
    have hfn :
        (fun j : Fin (residueSpotCount n k r) ↦
          (⟨(x ((Finset.univ.filter fun i : Fin n ↦
              residueColor hk x i = r).orderEmbOfFin hS j)).1 / k,
            div_lt_residueSpotCount hk (congrArg Fin.val (Finset.mem_filter.mp
              (Finset.orderEmbOfFin_mem _ hS j)).2)⟩ :
            Fin (residueSpotCount n k r))) = y r := by
      funext j
      ext
      have h_gen : ∀ (c' : Fin n → Fin k) (hc' : residueColor hk x = c')
          (hS' : (Finset.univ.filter fun i : Fin n ↦ c' i = r).card = residueSpotCount n k r),
          (x ((Finset.univ.filter fun i : Fin n ↦
            residueColor hk x i = r).orderEmbOfFin hS j)).1 =
          (x ((Finset.univ.filter fun i : Fin n ↦ c' i = r).orderEmbOfFin hS' j)).1 := by
        intro c' hc' hS'
        subst hc'
        rfl
      have hft := fiberTuple_orderEmbOfFin hk c hc y r j
      dsimp only at hft
      have hdiv :
          (x ((Finset.univ.filter fun i : Fin n ↦
            residueColor hk x i = r).orderEmbOfFin hS j)).1 / k = (y r j).1 := by
        rw [h_gen c hcol ((mem_residuePlacementDomain c).mp hc r)]
        change (fiberTuple hk c hc y
          ((Finset.univ.filter fun i : Fin n ↦ c i = r).orderEmbOfFin
            ((mem_residuePlacementDomain c).mp hc r) j)).1 / k = (y r j).1
        rw [hft, embedSpot_div]
      exact hdiv
    rwa [hfn]
  · change fiberTuple hk c₁ (Finset.mem_sigma.mp h₁).1 y₁ =
        fiberTuple hk c₂ (Finset.mem_sigma.mp h₂).1 y₂ at heq
    have hc_eq : c₁ = c₂ := by
      have h1' := residueColor_fiberTuple hk c₁ (Finset.mem_sigma.mp h₁).1 y₁
      have h2' := residueColor_fiberTuple hk c₂ (Finset.mem_sigma.mp h₂).1 y₂
      rw [← h1', ← h2', heq]
    subst hc_eq
    congr 1
    funext r j
    have hft1 := fiberTuple_orderEmbOfFin hk c₁ (Finset.mem_sigma.mp h₁).1 y₁ r j
    have hft2 := fiberTuple_orderEmbOfFin hk c₁ (Finset.mem_sigma.mp h₂).1 y₂ r j
    dsimp only at hft1 hft2
    have hpt := congrFun heq ((Finset.univ.filter fun i : Fin n ↦ c₁ i = r).orderEmbOfFin
      ((mem_residuePlacementDomain c₁).mp (Finset.mem_sigma.mp h₁).1 r) j)
    rw [hft1, hft2] at hpt
    exact embedSpot_injective hk r hpt
  · have hx' := mem_kVacillatingParkingFunctions.mp hx
    let c : Fin n → Fin k := residueColor hk x
    have hc : c ∈ residuePlacementDomain n k := by
      rw [mem_residuePlacementDomain]
      intro r
      simpa [c, residueColor, Fin.ext_iff] using card_fiber_eq_of_isKVacillating hk hx' r
    let y : ∀ r : Fin k, Fin (residueSpotCount n k r) → Fin (residueSpotCount n k r) :=
      fun r j ↦
        let S := Finset.univ.filter fun i : Fin n ↦ c i = r
        let hS : S.card = residueSpotCount n k r := (mem_residuePlacementDomain c).mp hc r
        ⟨(x (S.orderEmbOfFin hS j)).1 / k, div_lt_residueSpotCount hk
          (congrArg Fin.val (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S hS j)).2)⟩
    have hy : y ∈ Fintype.piFinset fun r : Fin k ↦
        vacillatingParkingFunctions (residueSpotCount n k r) := by
      rw [Fintype.mem_piFinset]
      intro r
      rw [mem_vacillatingParkingFunctions, isVacillatingParkingFunction_def,
        isKVacillatingParkingFunction_def, isSome_vacillatingOutcome]
      have hrun : (vacillatingRun k ∅ (List.ofFn x)).isSome = true := by
        rwa [isKVacillatingParkingFunction_def, isSome_vacillatingOutcome] at hx'
      have hall := (isSome_vacillatingRun_iff_forall hk ∅ (List.ofFn x)).mp hrun r
      rw [projOcc_empty] at hall
      have hS : (Finset.univ.filter fun i : Fin n ↦ residueColor hk x i = r).card =
          residueSpotCount n k r := (mem_residuePlacementDomain c).mp hc r
      rwa [projPrefs_ofFn_eq_of_fiber hk x r hS] at hall
    refine ⟨⟨c, y⟩, Finset.mem_sigma.mpr ⟨hc, hy⟩, ?_⟩
    change fiberTuple hk c hc y = x
    funext i
    dsimp only [fiberTuple, y]
    set r := c i
    set S := Finset.univ.filter fun j : Fin n ↦ c j = r
    set hS : S.card = residueSpotCount n k r := (mem_residuePlacementDomain c).mp hc r
    have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
    have hemb_eq : S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨i, hi_mem⟩) = i := by
      change ((S.orderIsoOfFin hS ((S.orderIsoOfFin hS).symm ⟨i, hi_mem⟩) : S) : Fin n) = i
      simp
    have hval_eq :
        (x (S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨i, hi_mem⟩))).1 / k = (x i).1 / k := by
      rw [hemb_eq]
    have hfin_eq :
        (⟨(x (S.orderEmbOfFin hS ((S.orderIsoOfFin hS).symm ⟨i, hi_mem⟩))).1 / k,
          div_lt_residueSpotCount hk (congrArg Fin.val (Finset.mem_filter.mp
            (Finset.orderEmbOfFin_mem S hS _)).2)⟩ : Fin (residueSpotCount n k r)) =
          ⟨(x i).1 / k, div_lt_residueSpotCount hk (show (x i).1 % k = r.1 from rfl)⟩ := by
      ext
      exact hval_eq
    rw [hfin_eq]
    exact embedSpot_div_eq hk (show (x i).1 % k = r.1 from rfl)

/-! ### Counting residue placement tuples via permutation stabilizers -/

private noncomputable def fiberPermEquiv {n k : ℕ} {c : Fin n → Fin k}
    (g : ∀ r : Fin k, Equiv.Perm {i : Fin n // c i = r}) : Equiv.Perm (Fin n) where
  toFun i := (g (c i) ⟨i, rfl⟩).1
  invFun i := ((g (c i)).symm ⟨i, rfl⟩).1
  left_inv i := by
    have hmem : c ((g (c i) ⟨i, rfl⟩).1) = c i := (g (c i) ⟨i, rfl⟩).2
    have hgen : ∀ (r : Fin k) (hr : c ((g (c i) ⟨i, rfl⟩).1) = r) (hr' : r = c i),
        ((g r).symm ⟨(g (c i) ⟨i, rfl⟩).1, hr⟩).1 = i := by
      intro r hr hr'; subst hr'
      exact congrArg Subtype.val ((g (c i)).left_inv ⟨i, rfl⟩)
    exact hgen _ rfl hmem
  right_inv i := by
    have hmem : c (((g (c i)).symm ⟨i, rfl⟩).1) = c i := ((g (c i)).symm ⟨i, rfl⟩).2
    have hgen : ∀ (r : Fin k) (hr : c (((g (c i)).symm ⟨i, rfl⟩).1) = r) (hr' : r = c i),
        (g r ⟨((g (c i)).symm ⟨i, rfl⟩).1, hr⟩).1 = i := by
      intro r hr hr'; subst hr'
      exact congrArg Subtype.val ((g (c i)).right_inv ⟨i, rfl⟩)
    exact hgen _ rfl hmem

private lemma card_perm_comp_eq_prod {n k : ℕ} (c : Fin n → Fin k) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ c ∘ σ = c).card =
      ∏ r : Fin k, (Finset.univ.filter fun i : Fin n ↦ c i = r).card.factorial := by
  classical
  let G := ∀ r : Fin k, Equiv.Perm {i : Fin n // c i = r}
  have hprod :
      (∏ r : Fin k, (Finset.univ.filter fun i : Fin n ↦ c i = r).card.factorial) =
        Fintype.card G := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fintype.card_perm, Fintype.card_subtype]
  rw [hprod]
  let heq : {σ : Equiv.Perm (Fin n) // c ∘ σ = c} ≃ G :=
    { toFun := fun ⟨σ, hσ⟩ r ↦
        { toFun := fun ⟨i, hi⟩ ↦ ⟨σ i, by simpa [hi] using congrFun hσ i⟩
          invFun := fun ⟨i, hi⟩ ↦ ⟨σ.symm i, by
            have h := congrFun hσ (σ.symm i); simpa [hi] using h.symm⟩
          left_inv := fun ⟨i, _⟩ ↦ by ext; simp
          right_inv := fun ⟨i, _⟩ ↦ by ext; simp }
      invFun := fun g ↦ ⟨fiberPermEquiv g, funext fun i ↦ (g (c i) ⟨i, rfl⟩).2⟩
      left_inv := fun ⟨σ, _⟩ ↦ by ext i; rfl
      right_inv := fun g ↦ by funext r; ext ⟨i, hi⟩; cases hi; rfl }
  rw [← Fintype.card_congr heq, Fintype.card_subtype]

private lemma exists_residueColor_eq {n k : ℕ} (f : Fin k → ℕ) (hf : ∑ r : Fin k, f r = n) :
    ∃ c : Fin n → Fin k,
      ∀ r : Fin k, (Finset.univ.filter fun i : Fin n ↦ c i = r).card = f r := by
  classical
  let l : List (Fin k) := (List.finRange k).flatMap fun r ↦ List.replicate (f r) r
  have hlen : l.length = n := by
    rw [List.length_flatMap, ← Fin.sum_univ_def]
    simpa [List.length_replicate] using hf
  let c : Fin n → Fin k := fun i ↦ l[i.1]'(hlen.symm ▸ i.2)
  refine ⟨c, fun r ↦ ?_⟩
  have hcount : l.count r = f r := by
    simp only [l, List.count_flatMap, Function.comp_def, List.count_replicate]
    have hsum : ((List.finRange k).map fun x ↦ if (x == r) = true then f x else 0).sum =
        ∑ a : Fin k, if a = r then f a else 0 := by
      rw [← Fin.sum_univ_def]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp [beq_iff_eq]
    rw [hsum, Finset.sum_ite_eq']
    simp
  have hofFn : List.ofFn c = l := List.ext_getElem (by simp [hlen]) fun i _ _ ↦ by simp [c]
  rw [← hcount, ← hofFn, List.ofFn_eq_map, List.count_eq_countP, List.countP_map,
    List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
  congr 1
  ext i
  simp [beq_iff_eq]

private lemma exists_perm_of_residue_fiber_eq {n k : ℕ} {c₁ c₂ : Fin n → Fin k}
    (h : ∀ r : Fin k,
      (Finset.univ.filter fun i : Fin n ↦ c₁ i = r).card =
        (Finset.univ.filter fun i : Fin n ↦ c₂ i = r).card) :
    ∃ σ : Equiv.Perm (Fin n), c₁ ∘ σ = c₂ := by
  classical
  let e : ∀ r : Fin k, {i : Fin n // c₂ i = r} ≃ {i : Fin n // c₁ i = r} := fun r ↦
    Fintype.equivOfCardEq (by simp only [Fintype.card_subtype]; exact (h r).symm)
  refine ⟨⟨fun i ↦ (e (c₂ i) ⟨i, rfl⟩).1, fun i ↦ ((e (c₁ i)).symm ⟨i, rfl⟩).1,
    fun i ↦ ?_, fun i ↦ ?_⟩, funext fun i ↦ (e (c₂ i) ⟨i, rfl⟩).2⟩
  · have hmem : c₁ (e (c₂ i) ⟨i, rfl⟩).1 = c₂ i := (e (c₂ i) ⟨i, rfl⟩).2
    have hgen : ∀ (r : Fin k) (hr : c₁ (e (c₂ i) ⟨i, rfl⟩).1 = r) (hr' : r = c₂ i),
        ((e r).symm ⟨(e (c₂ i) ⟨i, rfl⟩).1, hr⟩).1 = i := by
      intro r hr hr'; subst hr'; exact congrArg Subtype.val ((e (c₂ i)).left_inv ⟨i, rfl⟩)
    exact hgen _ rfl hmem
  · have hmem : c₂ ((e (c₁ i)).symm ⟨i, rfl⟩).1 = c₁ i := ((e (c₁ i)).symm ⟨i, rfl⟩).2
    have hgen : ∀ (r : Fin k) (hr : c₂ ((e (c₁ i)).symm ⟨i, rfl⟩).1 = r) (hr' : r = c₁ i),
        (e r ⟨((e (c₁ i)).symm ⟨i, rfl⟩).1, hr⟩).1 = i := by
      intro r hr hr'; subst hr'; exact congrArg Subtype.val ((e (c₁ i)).right_inv ⟨i, rfl⟩)
    exact hgen _ rfl hmem

private lemma card_residuePlacementDomain {n k : ℕ} (hk : 1 ≤ k) :
    (residuePlacementDomain n k).card =
      n.factorial / ∏ r : Fin k, (residueSpotCount n k r).factorial := by
  classical
  have hsum : ∑ r : Fin k, residueSpotCount n k r = n := sum_residueSpotCount n hk
  obtain ⟨c₀, hc₀⟩ := exists_residueColor_eq (residueSpotCount n k) hsum
  let S := residuePlacementDomain n k
  have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), c₀ ∘ σ ∈ S := fun σ _ ↦ by
    rw [mem_residuePlacementDomain]; intro r; rw [← hc₀ r]
    refine Finset.card_bij (fun i _ ↦ σ i)
      (fun _ hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hj).2⟩, by simp⟩)
  have hfiber : ∀ c ∈ S,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ σ = c).card =
        ∏ r : Fin k, (residueSpotCount n k r).factorial := fun c hc ↦ by
    obtain ⟨τ, hτ⟩ := exists_perm_of_residue_fiber_eq fun r ↦
      (hc₀ r).trans ((mem_residuePlacementDomain c).mp hc r).symm
    have hbi : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ σ = c).card =
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ σ = c₀).card := by
      refine Finset.card_bij (fun σ _ ↦ σ * τ⁻¹) (fun σ hσ ↦ ?_)
        (fun _ _ _ _ h ↦ mul_right_cancel h) (fun σ hσ ↦ ⟨σ * τ, ?_, by simp⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext i; have h1 := congrFun hσ (τ⁻¹ i); have h2 := congrFun hτ (τ⁻¹ i)
        simpa [Function.comp_apply, Equiv.Perm.coe_mul] using h1.trans h2.symm
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
        funext i; have h1 := congrFun hσ (τ i); have h2 := congrFun hτ i
        simpa [Function.comp_apply, Equiv.Perm.coe_mul] using h1.trans h2
    rw [hbi, card_perm_comp_eq_prod]
    exact Finset.prod_congr rfl fun r _ ↦ by rw [hc₀ r]
  have hsum_card := Finset.card_eq_sum_card_fiberwise
    (f := fun σ : Equiv.Perm (Fin n) ↦ c₀ ∘ σ) (s := Finset.univ) (t := S) hmaps
  have hmul : S.card * (∏ r : Fin k, (residueSpotCount n k r).factorial) = n.factorial := by
    have h1 : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
      rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    rw [h1] at hsum_card
    rw [hsum_card, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul]
  have hpos : 0 < ∏ r : Fin k, (residueSpotCount n k r).factorial :=
    Finset.prod_pos fun _ _ ↦ Nat.factorial_pos _
  exact Nat.eq_div_of_mul_eq_left hpos.ne' hmul

/-! ### Product enumeration formula for `k`-vacillating parking functions -/

/-- Product enumeration formula for `k`-vacillating parking functions: for all `1 ≤ k` and
`n = k * a + b` with `b ≤ k - 1`, `|\mathrm{VPF}_n(k)|` equals
`(n! / ∏_{t=0}^{k-1} ⌊(n + t) / k⌋!) * |\mathrm{VPF}_{a+1}|^b * |\mathrm{VPF}_a|^{k-b}`. -/
theorem card_kVacillatingParkingFunctions {n k a b : ℕ} (hk : 1 ≤ k)
    (hab : n = k * a + b) (hb : b ≤ k - 1) :
    (kVacillatingParkingFunctions n k).card =
      (n.factorial / ∏ t ∈ Finset.range k, ((n + t) / k).factorial) *
        (vacillatingParkingFunctions (a + 1)).card ^ b *
        (vacillatingParkingFunctions a).card ^ (k - b) := by
  have hb_lt : b < k := by omega
  have hprod_fact :
      (∏ r : Fin k, (residueSpotCount n k r).factorial) =
        ∏ t ∈ Finset.range k, ((n + t) / k).factorial := by
    simp only [residueSpotCount]
    rw [Fin.prod_univ_eq_prod_range (fun r ↦ ((n + (k - 1 - r)) / k).factorial) k]
    exact (prod_floor_factorial_eq_prod_residue n k).symm
  have hprod_vpf :
      (∏ r : Fin k, (vacillatingParkingFunctions (residueSpotCount n k r)).card) =
        (vacillatingParkingFunctions (a + 1)).card ^ b *
          (vacillatingParkingFunctions a).card ^ (k - b) := by
    have hstep :
        (∏ r : Fin k, (vacillatingParkingFunctions (residueSpotCount n k r)).card) =
          ∏ r ∈ Finset.range k,
            if r < b then (vacillatingParkingFunctions (a + 1)).card
            else (vacillatingParkingFunctions a).card := by
      simp only [residueSpotCount]
      rw [Fin.prod_univ_eq_prod_range
        (fun r ↦ (vacillatingParkingFunctions ((n + (k - 1 - r)) / k)).card) k]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [div_eq_ite_of_eq_mul_add hk hab hb_lt (Finset.mem_range.mp hr)]
      rw [apply_ite (fun m ↦ (vacillatingParkingFunctions m).card)]
    rw [hstep, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have h1 : (Finset.range k).filter (· < b) = Finset.range b := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
    have h2 : (Finset.range k).filter (fun r ↦ ¬ r < b) = Finset.Ico b k := by
      ext r; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [h1, h2, Finset.card_range, Nat.card_Ico]
  rw [card_kVacillating_eq_card_prod hk, card_residuePlacementDomain hk, hprod_fact, hprod_vpf,
    mul_assoc]

/-- Companion `ℚ`-cast product formula for `|\mathrm{VPF}_n(k)|` when `1 ≤ k` and `n = k * a + b`
with `b ≤ k - 1`, written with `Nat.floor` and exact field division in `ℚ`. -/
theorem card_kVacillatingParkingFunctions_rat {n k a b : ℕ} (hk : 1 ≤ k)
    (hab : n = k * a + b) (hb : b ≤ k - 1) :
    ((kVacillatingParkingFunctions n k).card : ℚ) =
      ((n.factorial : ℚ) /
          ∏ t ∈ Finset.range k,
            ((⌊((n : ℚ) + (t : ℚ)) / (k : ℚ)⌋₊).factorial : ℚ)) *
        ((vacillatingParkingFunctions (a + 1)).card : ℚ) ^ b *
        ((vacillatingParkingFunctions a).card : ℚ) ^ (k - b) := by
  have hfloor :
      (∏ t ∈ Finset.range k, ((⌊((n : ℚ) + (t : ℚ)) / (k : ℚ)⌋₊).factorial : ℚ)) =
        ((∏ t ∈ Finset.range k, ((n + t) / k).factorial : ℕ) : ℚ) := by
    rw [Nat.cast_prod]
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    congr 2
    rw [← Nat.cast_add, Nat.floor_div_eq_div]
  rw [card_kVacillatingParkingFunctions hk hab hb, hfloor]
  push_cast
  congr 2
  rw [Nat.cast_div (prod_floor_factorial_dvd_factorial hk)
    (Nat.cast_ne_zero.mpr (prod_floor_factorial_pos n k).ne'), Nat.cast_prod]

/-! ### Concrete evaluations for `1 < k < n` -/

/-- Explicit evaluation for `n = 4, k = 2` (`b = 0`): `|\mathrm{VPF}_4(2)| = 96`. -/
theorem card_kVacillatingParkingFunctions_four_two :
    (kVacillatingParkingFunctions 4 2).card = 96 := by
  rw [card_kVacillatingParkingFunctions (n := 4) (k := 2) (a := 2) (b := 0)
    (by omega) (by omega) (by omega),
    prod_floor_factorial_eq (n := 4) (k := 2) (a := 2) (b := 0) (by omega) (by omega) (by omega),
    card_vacillatingParkingFunctions_two]
  norm_num [Nat.factorial]

/-- Explicit evaluation for `n = 5, k = 2` (`b = 1`): `|\mathrm{VPF}_5(2)| = 800`. -/
theorem card_kVacillatingParkingFunctions_five_two :
    (kVacillatingParkingFunctions 5 2).card = 800 := by
  rw [card_kVacillatingParkingFunctions (n := 5) (k := 2) (a := 2) (b := 1)
    (by omega) (by omega) (by omega),
    prod_floor_factorial_eq (n := 5) (k := 2) (a := 2) (b := 1) (by omega) (by omega) (by omega),
    card_vacillatingParkingFunctions_three, card_vacillatingParkingFunctions_two]
  norm_num [Nat.factorial]

/-- Explicit evaluation for `n = 5, k = 3` (`b = 2`): `|\mathrm{VPF}_5(3)| = 480`. -/
theorem card_kVacillatingParkingFunctions_five_three :
    (kVacillatingParkingFunctions 5 3).card = 480 := by
  rw [card_kVacillatingParkingFunctions (n := 5) (k := 3) (a := 1) (b := 2)
    (by omega) (by omega) (by omega),
    prod_floor_factorial_eq (n := 5) (k := 3) (a := 1) (b := 2) (by omega) (by omega) (by omega),
    card_vacillatingParkingFunctions_two, card_vacillatingParkingFunctions_one]
  norm_num [Nat.factorial]

end Papers.arxiv_2402_02538
