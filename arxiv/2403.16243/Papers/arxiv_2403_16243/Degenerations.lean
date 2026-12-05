module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2403_16243.PathLimits

import all Papers.arxiv_2403_16243.PathLimits
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2403_16243.SumToOne

/-!
# `$q$`-Whittaker and Hall--Littlewood Degenerations of Local Probabilities

This module formalizes Section 6.1 of Frieden and Schreier-Aigner (`arXiv:2403.16243`):

- Exact telescoping formulas for `tauExpT` and `tauExpQ`, yielding sharp necessary and sufficient
  support conditions for the `t = 0` (`$q$`-Whittaker) and `q = 0` (Hall--Littlewood)
  degenerations together with their monomial exponents on the support.
- Exact evaluations (`zetaReducedIdx`, `fwdProbReducedIdx`) and real-analytic limits `t → 0⁺` and
  `q → 0⁺` of `zetaIdx` and `fwdProbIdx` (repaired Lemmas 6.1 and 6.3, eqs. (6.1)–(6.2)), together
  with sum-to-one identities on `(0, 1)`.
- Dual column insertion limits `t → ∞` (`$q$`-Whittaker dual column) and `q → ∞`
  (Hall--Littlewood dual column) via `fwdProb_inv_eq_transpose` (Remark 6.4).
- Explicit counterexamples on `λ = ρ = (2, 1)` demonstrating why the literal support conditions
  of Lemmas 6.1 and 6.3 in the source paper require sharpening.

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators Topology
open YoungDiagram Filter Set

/-- Local decidable equality on `YoungDiagram` derived from `decidableEqYD`. -/
local instance instDecidableEqYDDegenerations : DecidableEq YoungDiagram := decidableEqYD

private theorem ptBinom_eq {K : Type*} [Ring K] (q t : K) (p₁ p₂ : ℤ × ℤ) :
    ptBinom q t p₁ p₂ = 1 - q ^ (p₂.1 - p₁.1).toNat * t ^ (p₂.2 - p₁.2).toNat := rfl

private theorem zetaProd_eq {M : Type*} [CommMonoid M] [Div M] {d : ℕ} (f : ℤ × ℤ → ℤ × ℤ → M)
    (pS pO : Fin (d + 1) → ℤ × ℤ) (pR pI : Fin d → ℤ × ℤ)
    (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) :
    zetaProd f pS pO pR pI R S =
      ((∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1), f (pS s) (pI i)) *
       (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1), f (pI i) (pS s)) *
       (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1), f (pR r) (pO j)) *
       (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1), f (pO j) (pR r))) /
      ((∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => s.1 < j.1), f (pS s) (pO j)) *
       (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1), f (pO j) (pS s)) *
       (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1), f (pR r) (pI i)) *
       (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1), f (pI i) (pR r))) := rfl

private theorem zetaReducedIdx_eq {K : Type*} [Field K] (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) (q t : K) :
    zetaReducedIdx lam rho hcompat R S q t =
      zetaProd (ptBinom q t) (ptO lam rho hcompat) (ptO lam rho hcompat)
        (ptR lam rho) (ptI lam rho) R S := rfl

private theorem fwdProbReducedIdx_eq {K : Type*} [Field K] (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) (q t : K) :
    fwdProbReducedIdx lam rho hcompat R S q t =
      q ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S *
        zetaReducedIdx lam rho hcompat R S q t := rfl

/-! ### 1. Balance Differences, Shift Sets, `α`, and `β` -/

/-- Tail balance difference `|R ∩ [k + 1, d]| - |S ∩ [k + 1, d]|` in `0`-indexed coordinates. -/
def balDiff {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) (k : ℕ) : ℤ :=
  ((R.filter fun i => k ≤ i.1).card : ℤ) - ((S.filter fun j => k < j.1).card : ℤ)

/-- Defining formula for `balDiff`. -/
theorem balDiff_def {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) (k : ℕ) :
    balDiff R S k =
      ((R.filter fun i => k ≤ i.1).card : ℤ) - ((S.filter fun j => k < j.1).card : ℤ) :=
  (rfl)

/-- Shift index set `shift(R, S) = {i : |R ∩ [i + 1, d]| > |S ∩ [i + 1, d]|}`. -/
def shiftSet {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) : Finset (Fin d) :=
  Finset.univ.filter fun i => 0 < balDiff R S i.1

/-- Membership characterization for `shiftSet`. -/
@[simp]
theorem mem_shiftSet {d : ℕ} {R : Finset (Fin d)} {S : Finset (Fin (d + 1))} {i : Fin d} :
    i ∈ shiftSet R S ↔ 0 < balDiff R S i.1 := by simp [shiftSet]

/-- Set `α` of indices `i ∈ R` whose `i`-th addable corner lies in the same row as the `i`-th
removable corner (`0`-indexed). -/
def alphaSet (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) : Finset (Fin (remCount lam rho)) :=
  R.filter fun i => (addCorner lam rho hcompat i.castSucc).1 = (remCorner lam rho i).1

/-- Membership characterization for `alphaSet`. -/
@[simp]
theorem mem_alphaSet {lam rho : YoungDiagram} {hcompat : IsCompatiblePair lam rho}
    {R : Finset (Fin (remCount lam rho))} {i : Fin (remCount lam rho)} :
    i ∈ alphaSet lam rho hcompat R ↔
      i ∈ R ∧ (addCorner lam rho hcompat i.castSucc).1 = (remCorner lam rho i).1 := by
  simp [alphaSet]

/-- Set `β` of indices `i ∉ R` whose `i`-th addable corner lies in the column immediately right
of the `i`-th removable corner (`0`-indexed). -/
def betaSet (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) : Finset (Fin (remCount lam rho)) :=
  Rᶜ.filter fun i => (addCorner lam rho hcompat i.castSucc).2 = (remCorner lam rho i).2 + 1

/-- Membership characterization for `betaSet`. -/
@[simp]
theorem mem_betaSet {lam rho : YoungDiagram} {hcompat : IsCompatiblePair lam rho}
    {R : Finset (Fin (remCount lam rho))} {i : Fin (remCount lam rho)} :
    i ∈ betaSet lam rho hcompat R ↔
      i ∉ R ∧ (addCorner lam rho hcompat i.castSucc).2 = (remCorner lam rho i).2 + 1 := by
  simp [betaSet]

/-- Complementing both subsets negates `balDiff`. -/
theorem balDiff_compl {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) (k : ℕ) :
    balDiff Rᶜ Sᶜ k = -balDiff R S k := by
  rw [balDiff_def, balDiff_def]
  have h := card_compl_d R S k
  change ((S.filter fun j => k < j.1).card : ℤ) - ((R.filter fun i => k ≤ i.1).card : ℤ) =
    ((Rᶜ.filter fun i => k ≤ i.1).card : ℤ) - ((Sᶜ.filter fun j => k < j.1).card : ℤ) at h
  omega

private theorem balDiff_end {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) :
    balDiff R S d = 0 := by
  rw [balDiff_def, Finset.filter_eq_empty_iff.mpr fun i _ => by omega,
    Finset.filter_eq_empty_iff.mpr fun j _ => by omega]; simp

private theorem card_filter_split {α : Type*} [DecidableEq α] (A : Finset α) (x : α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ a ∈ A, P a ↔ a = x ∨ Q a) (hxQ : ¬ Q x) :
    (A.filter P).card = (if x ∈ A then 1 else 0) + (A.filter Q).card := by
  have hsub : A.filter P = (if x ∈ A then {x} else ∅) ∪ A.filter Q := by
    ext a; by_cases hx : x ∈ A <;>
      simp only [hx, ↓reduceIte, Finset.mem_union, Finset.mem_singleton, Finset.notMem_empty,
        false_or, Finset.mem_filter]
    · exact ⟨fun ⟨ha, hp⟩ => ((hPQ a ha).mp hp).elim Or.inl fun hq => Or.inr ⟨ha, hq⟩,
        fun h => h.elim (fun e => e ▸ ⟨hx, (hPQ x hx).mpr (Or.inl rfl)⟩)
          fun ⟨ha, hq⟩ => ⟨ha, (hPQ a ha).mpr (Or.inr hq)⟩⟩
    · exact ⟨fun ⟨ha, hp⟩ => ⟨ha, ((hPQ a ha).mp hp).resolve_left fun e => hx (e ▸ ha)⟩,
        fun ⟨ha, hq⟩ => ⟨ha, (hPQ a ha).mpr (Or.inr hq)⟩⟩
  rw [hsub, Finset.card_union_of_disjoint (by split_ifs <;> simp [hxQ])]; split_ifs <;> simp

private theorem balDiff_step {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) (i : Fin d) :
    balDiff R S i.1 =
      balDiff R S (i.1 + 1) + (if i ∈ R then (1 : ℤ) else 0) -
        (if i.succ ∈ S then (1 : ℤ) else 0) := by
  have hR := card_filter_split R i (fun r => i.1 ≤ r.1) (fun r => i.1 + 1 ≤ r.1)
    (fun r _ => by simp only [Fin.ext_iff]; omega) (by omega)
  have hS := card_filter_split S i.succ (fun s => i.1 < s.1) (fun s => i.1 + 1 < s.1)
    (fun s _ => by simp only [Fin.ext_iff, Fin.val_succ]; omega) (by simp)
  rw [balDiff_def, balDiff_def]
  by_cases hr : i ∈ R <;> by_cases hs : i.succ ∈ S <;>
    simp only [hr, hs, ↓reduceIte] at hR hS ⊢ <;> omega

private theorem balDiff_zero_eq {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) :
    balDiff R S 0 = (R.card : ℤ) - (S.card : ℤ) + (if (0 : Fin (d + 1)) ∈ S then 1 else 0) := by
  have hR : R.filter (fun i : Fin d => 0 ≤ i.1) = R :=
    Finset.filter_true_of_mem fun _ _ => by omega
  have hS := card_filter_split S (0 : Fin (d + 1)) (fun _ => True) (fun j => 0 < j.1)
    (fun j _ => by simp only [Fin.ext_iff, Fin.val_zero, true_iff]; omega) (by simp)
  simp only [Finset.filter_true] at hS
  rw [balDiff_def, hR]; by_cases h0 : (0 : Fin (d + 1)) ∈ S <;>
    simp only [h0, ↓reduceIte] at hS ⊢ <;> omega

/-! ### 2. Exact Telescoping Formulas for `tauExpT` and `tauExpQ` -/

private theorem abs_prod_ptVal_two_three {α : Type*} (A : Finset α) (f : α → ℤ × ℤ)
    (e : α → ℤ) (s : ℚ) (hs : |s| = 1) :
    |∏ x ∈ A, (s * ptVal (2 : ℚ) 3 (f x)) ^ e x| =
      (2 : ℚ) ^ (∑ x ∈ A, e x * (f x).1) * (3 : ℚ) ^ (∑ x ∈ A, e x * (f x).2) := by
  have habs_z : ∀ (x : ℚ) (n : ℤ), |x ^ n| = |x| ^ n := fun x n => by
    cases n <;> simp [abs_pow]
  rw [Finset.abs_prod, Finset.prod_congr rfl fun x _ => by
      rw [habs_z, abs_mul, hs, one_mul, ptVal_def, abs_mul,
        abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 2) _),
        abs_of_pos (zpow_pos (by norm_num : (0 : ℚ) < 3) _),
        mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (f x).1, mul_comm (f x).2],
    Finset.prod_mul_distrib]
  have hpow : ∀ (c : ℚ), c ≠ 0 → ∀ (g : α → ℤ), ∏ x ∈ A, c ^ g x = c ^ (∑ x ∈ A, g x) :=
    fun c hc g => by
      classical induction A using Finset.induction with
      | empty => simp
      | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]
  rw [hpow 2 (by norm_num), hpow 3 (by norm_num)]

private theorem two_zpow_mul_three_zpow_inj {a₁ b₁ a₂ b₂ : ℤ}
    (h : (2 : ℚ) ^ a₁ * (3 : ℚ) ^ b₁ = (2 : ℚ) ^ a₂ * (3 : ℚ) ^ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have h3ne : (3 : ℚ) ≠ 0 := by norm_num
  have hrat : (2 : ℚ) ^ (a₁ - a₂) = (3 : ℚ) ^ (b₂ - b₁) := by
    rw [zpow_sub₀ h2ne, zpow_sub₀ h3ne]
    have := zpow_ne_zero a₂ h2ne; have := zpow_ne_zero b₁ h3ne; field_simp at h ⊢; linarith
  have hnat : ∀ (m n : ℕ), (2 : ℚ) ^ m = (3 : ℚ) ^ n → m = 0 ∧ n = 0 := fun m n hmn => by
    have h' : (2 : ℕ) ^ m = 3 ^ n := by exact_mod_cast hmn
    by_cases hm : m = 0
    · subst hm; simp only [pow_zero] at h'
      exact ⟨rfl, by by_contra hn; have := Nat.one_lt_pow hn (by norm_num : 1 < 3); omega⟩
    · exact absurd (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right n (by decide))
        (h' ▸ dvd_pow_self 2 hm)) (by decide)
  have hmul : ∀ (m n : ℕ), (2 : ℚ) ^ m * (3 : ℚ) ^ n = 1 → m = 0 ∧ n = 0 := fun m n hmn => by
    have h' : (2 : ℕ) ^ m * 3 ^ n = 1 := by exact_mod_cast hmn
    have := Nat.eq_one_of_mul_eq_one_right h'; have := Nat.eq_one_of_mul_eq_one_left h'
    exact ⟨by by_contra hm; have := Nat.one_lt_pow hm (by norm_num : 1 < 2); omega,
      by by_contra hn; have := Nat.one_lt_pow hn (by norm_num : 1 < 3); omega⟩
  have hzero : ∀ (x y : ℤ), (2 : ℚ) ^ x = (3 : ℚ) ^ y → x = 0 ∧ y = 0 := fun x y hxy => by
    rcases le_or_gt (0 : ℤ) x with hx | hx <;> rcases le_or_gt (0 : ℤ) y with hy | hy
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx; obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      obtain ⟨rfl, rfl⟩ := hnat m n (by simpa using hxy); exact ⟨rfl, rfl⟩
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hx
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -y by omega)
      rw [show y = -(n : ℤ) by omega, zpow_natCast, zpow_neg, zpow_natCast] at hxy
      have := hmul m n (by have := pow_ne_zero n h3ne; field_simp at hxy ⊢; linarith); omega
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x by omega)
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hy
      rw [show x = -(m : ℤ) by omega, zpow_neg, zpow_natCast, zpow_natCast] at hxy
      have := hmul m n (by have := pow_ne_zero m h2ne; field_simp at hxy ⊢; linarith); omega
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -x by omega)
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -y by omega)
      rw [show x = -(m : ℤ) by omega, show y = -(n : ℤ) by omega, zpow_neg, zpow_neg,
        zpow_natCast, zpow_natCast, inv_inj] at hxy
      obtain ⟨rfl, rfl⟩ := hnat m n hxy; omega
  have ⟨hx, hy⟩ := hzero (a₁ - a₂) (b₂ - b₁) hrat; omega

private theorem sum_add_sum_compl_ite {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (f g : α → ℤ) :
    (∑ a ∈ A, f a) + (∑ a ∈ Aᶜ, g a) = ∑ a, if a ∈ A then f a else g a := by
  have h1 : ∑ a ∈ A, f a = ∑ a ∈ A, if a ∈ A then f a else g a :=
    Finset.sum_congr rfl fun a hmem => by simp [hmem]
  have h2 : ∑ a ∈ Aᶜ, g a = ∑ a ∈ Aᶜ, if a ∈ A then f a else g a :=
    Finset.sum_congr rfl fun a hmem => by simp [Finset.mem_compl.mp hmem]
  rw [h1, h2, ← Finset.sum_union disjoint_compl_right, Finset.union_compl]

private theorem dHeight_eq_balDiff {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1)))
    (j : Fin (d + 1)) :
    dHeight R S j = if j ∈ S then -balDiff R S j.1 else balDiff R S j.1 := by
  have hd : dHeight R S j =
      if j ∈ S then ((S.filter fun s => j.1 < s.1).card : ℤ) -
          ((R.filter fun r => j.1 ≤ r.1).card : ℤ)
      else ((Sᶜ.filter fun s => j.1 < s.1).card : ℤ) -
          ((Rᶜ.filter fun r => j.1 ≤ r.1).card : ℤ) := rfl
  rw [hd]; split_ifs
  · rw [balDiff_def]; ring
  · rw [← neg_neg (balDiff R S j.1), ← balDiff_compl, balDiff_def]; ring

private theorem neg_uHeight_eq_balDiff {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1)))
    (i : Fin d) :
    -uHeight R S i = if i ∈ R then balDiff R S i.1 else -balDiff R S i.1 := by
  have hcard : ∀ (X : Finset (Fin d)), i ∈ X →
      (X.filter fun r => i.1 ≤ r.1).card = (X.filter fun r => i.1 < r.1).card + 1 := fun X hi => by
    have := card_filter_split X i (fun r => i.1 ≤ r.1) (fun r => i.1 < r.1)
      (fun r _ => by simp only [Fin.ext_iff]; omega) (by omega)
    simp only [hi, ↓reduceIte] at this; omega
  have hu : uHeight R S i =
      if i ∈ R then ((S.filter fun s => i.1 < s.1).card : ℤ) -
          ((R.filter fun r => i.1 < r.1).card : ℤ) - 1
      else ((Sᶜ.filter fun s => i.1 < s.1).card : ℤ) -
          ((Rᶜ.filter fun r => i.1 < r.1).card : ℤ) - 1 := rfl
  rw [hu]; split_ifs with hi
  · have := hcard R hi; rw [balDiff_def]; omega
  · have := hcard Rᶜ (Finset.mem_compl.mpr hi)
    rw [← balDiff_compl, balDiff_def]; omega

private theorem tauExp_int_eq_pair (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    (tauExpQ lam rho hcompat R S : ℤ) =
      (∑ j : Fin (remCount lam rho + 1),
        (if j ∈ S then -balDiff R S j.1 else balDiff R S j.1) * (ptO lam rho hcompat j).1) +
      (∑ i : Fin (remCount lam rho),
        if i ∈ R then balDiff R S i.1 * (ptR lam rho i).1
        else -balDiff R S i.1 * (ptI lam rho i).1) ∧
    (tauExpT lam rho hcompat R S : ℤ) =
      (∑ j : Fin (remCount lam rho + 1),
        (if j ∈ S then -balDiff R S j.1 else balDiff R S j.1) * (ptO lam rho hcompat j).2) +
      (∑ i : Fin (remCount lam rho),
        if i ∈ R then balDiff R S i.1 * (ptR lam rho i).2
        else -balDiff R S i.1 * (ptI lam rho i).2) := by
  have h2ne : (2 : ℚ) ≠ 0 := by norm_num
  have h3ne : (3 : ℚ) ≠ 0 := by norm_num
  have htau_rw :
      (∏ s ∈ S, (ptVal (2 : ℚ) 3 (ptO lam rho hcompat s)) ^ (-balDiff R S s.1)) *
      (∏ r ∈ R, (ptVal (2 : ℚ) 3 (ptR lam rho r)) ^ (balDiff R S r.1)) *
      (∏ j ∈ Sᶜ, (-ptVal (2 : ℚ) 3 (ptO lam rho hcompat j)) ^ (balDiff R S j.1)) *
      (∏ i ∈ Rᶜ, (-ptVal (2 : ℚ) 3 (ptI lam rho i)) ^ (-balDiff R S i.1)) =
      (2 : ℚ) ^ tauExpQ lam rho hcompat R S * (3 : ℚ) ^ tauExpT lam rho hcompat R S := by
    rw [← tauIdx_eq_pow lam rho hcompat h2ne h3ne hcard, tauIdx_eq_path_prod]
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Finset.prod_congr rfl fun s hs => by simp only [dHeight_eq_balDiff, hs, ↓reduceIte])
      (Finset.prod_congr rfl fun r hr => by simp only [neg_uHeight_eq_balDiff, hr, ↓reduceIte]))
      (Finset.prod_congr rfl fun j hj => by
        simp only [dHeight_eq_balDiff, Finset.mem_compl.mp hj, ↓reduceIte]))
      (Finset.prod_congr rfl fun i hi => by
        simp only [neg_uHeight_eq_balDiff, Finset.mem_compl.mp hi, ↓reduceIte])
  have h1m := abs_prod_ptVal_two_three S (ptO lam rho hcompat) (fun s => -balDiff R S s.1) 1
    (by norm_num)
  have h2m := abs_prod_ptVal_two_three R (ptR lam rho) (fun r => balDiff R S r.1) 1 (by norm_num)
  have h3m := abs_prod_ptVal_two_three Sᶜ (ptO lam rho hcompat) (fun j => balDiff R S j.1) (-1)
    (by norm_num)
  have h4m := abs_prod_ptVal_two_three Rᶜ (ptI lam rho) (fun i => -balDiff R S i.1) (-1)
    (by norm_num)
  simp only [one_mul, neg_one_mul] at h1m h2m h3m h4m
  have habs := congrArg abs htau_rw
  rw [abs_mul, abs_mul, abs_mul, h1m, h2m, h3m, h4m,
    abs_mul, abs_of_pos (pow_pos (by norm_num : (0 : ℚ) < 2) _),
    abs_of_pos (pow_pos (by norm_num : (0 : ℚ) < 3) _), ← zpow_natCast, ← zpow_natCast] at habs
  have hcomb :
      (2 : ℚ) ^ ((∑ s ∈ S, -balDiff R S s.1 * (ptO lam rho hcompat s).1) +
          (∑ r ∈ R, balDiff R S r.1 * (ptR lam rho r).1) +
          (∑ j ∈ Sᶜ, balDiff R S j.1 * (ptO lam rho hcompat j).1) +
          (∑ i ∈ Rᶜ, -balDiff R S i.1 * (ptI lam rho i).1)) *
      (3 : ℚ) ^ ((∑ s ∈ S, -balDiff R S s.1 * (ptO lam rho hcompat s).2) +
          (∑ r ∈ R, balDiff R S r.1 * (ptR lam rho r).2) +
          (∑ j ∈ Sᶜ, balDiff R S j.1 * (ptO lam rho hcompat j).2) +
          (∑ i ∈ Rᶜ, -balDiff R S i.1 * (ptI lam rho i).2)) =
      (2 : ℚ) ^ (tauExpQ lam rho hcompat R S : ℤ) *
        (3 : ℚ) ^ (tauExpT lam rho hcompat R S : ℤ) := by
    rw [zpow_add₀ h2ne, zpow_add₀ h2ne, zpow_add₀ h2ne,
      zpow_add₀ h3ne, zpow_add₀ h3ne, zpow_add₀ h3ne]; linear_combination habs
  obtain ⟨hQ, hT⟩ := two_zpow_mul_three_zpow_inj hcomb
  have hmS1 := sum_add_sum_compl_ite S (fun s => -balDiff R S s.1 * (ptO lam rho hcompat s).1)
    (fun j => balDiff R S j.1 * (ptO lam rho hcompat j).1)
  have hmS2 := sum_add_sum_compl_ite S (fun s => -balDiff R S s.1 * (ptO lam rho hcompat s).2)
    (fun j => balDiff R S j.1 * (ptO lam rho hcompat j).2)
  have hmR1 := sum_add_sum_compl_ite R (fun r => balDiff R S r.1 * (ptR lam rho r).1)
    (fun i => -balDiff R S i.1 * (ptI lam rho i).1)
  have hmR2 := sum_add_sum_compl_ite R (fun r => balDiff R S r.1 * (ptR lam rho r).2)
    (fun i => -balDiff R S i.1 * (ptI lam rho i).2)
  have hite : ∀ (j : Fin (remCount lam rho + 1)) (c : ℤ),
      (if j ∈ S then -balDiff R S j.1 * c else balDiff R S j.1 * c) =
        (if j ∈ S then -balDiff R S j.1 else balDiff R S j.1) * c := fun j c => by split_ifs <;> rfl
  simp only [hite] at hmS1 hmS2
  exact ⟨by linarith, by linarith⟩

private theorem weighted_balDiff_sum_eq {d : ℕ} (A : Finset (Fin d)) (B : Finset (Fin (d + 1)))
    (hcard : B.card = A.card ∨ B.card = A.card + 1) (u : Fin (d + 1) → ℤ) (v : Fin d → ℤ) :
    (∑ j : Fin (d + 1), (if j ∈ B then -balDiff A B j.1 else balDiff A B j.1) * u j) +
      (∑ i : Fin d,
        if i ∈ A then balDiff A B i.1 * v i else -balDiff A B i.1 * (v i + 1)) =
      ∑ i : Fin d,
        (balDiff A B i.1 ^ 2 * (v i - u i.castSucc) +
          (if i ∈ A then balDiff A B i.1 * (balDiff A B i.1 - 1) else balDiff A B i.1 ^ 2) +
          (if i.succ ∈ B then balDiff A B (i.1 + 1) * (balDiff A B (i.1 + 1) - 1)
            else balDiff A B (i.1 + 1) * (balDiff A B (i.1 + 1) + 1)) *
            (u i.succ - (v i + 1))) := by
  let F : Fin (d + 1) → ℤ := fun j => balDiff A B j.1 ^ 2 * u j
  have htel : ∑ i : Fin d, (F i.succ - F i.castSucc) = F (Fin.last d) - F 0 := by
    rw [Finset.sum_sub_distrib]; have := Fin.sum_univ_succ F; have := Fin.sum_univ_castSucc F
    linarith
  have hF0 : (if (0 : Fin (d + 1)) ∈ B then -balDiff A B 0 else balDiff A B 0) * u 0 =
      F (Fin.last d) - F 0 := by
    have h0 := balDiff_zero_eq A B
    have hbd : (if (0 : Fin (d + 1)) ∈ B then -balDiff A B 0 else balDiff A B 0) +
        balDiff A B 0 ^ 2 = 0 := by
      by_cases hm : (0 : Fin (d + 1)) ∈ B <;> rcases hcard with hc | hc <;>
        simp only [hm, ↓reduceIte] at h0 ⊢
      · rw [show balDiff A B 0 = 1 by omega]; ring
      · rw [show balDiff A B 0 = 0 by omega]; ring
      · rw [show balDiff A B 0 = 0 by omega]; ring
      · rw [show balDiff A B 0 = -1 by omega]; ring
    rw [show F (Fin.last d) = 0 by simp [F, balDiff_end]]
    dsimp only [F]; simp only [Fin.val_zero]
    by_cases hm : (0 : Fin (d + 1)) ∈ B <;> simp only [hm, ↓reduceIte] at hbd ⊢ <;>
      linear_combination hbd * u 0
  rw [Fin.sum_univ_succ, Fin.val_zero, hF0, ← htel, add_assoc, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hst := balDiff_step A B i
  dsimp only [F]; simp only [Fin.val_succ, Fin.val_castSucc]
  by_cases hi : i ∈ A <;> by_cases hs : i.succ ∈ B <;>
    simp only [hi, hs, ↓reduceIte] at hst ⊢ <;> rw [hst] <;> ring

private theorem card_compl_or {d : ℕ} {R : Finset (Fin d)} {S : Finset (Fin (d + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    Sᶜ.card = Rᶜ.card ∨ Sᶜ.card = Rᶜ.card + 1 := by
  have : Sᶜ.card = d + 1 - S.card := by simp [Finset.card_compl]
  have : Rᶜ.card = d - R.card := by simp [Finset.card_compl]
  have : S.card ≤ d + 1 := by simpa using Finset.card_le_univ S
  have : R.card ≤ d := by simpa using Finset.card_le_univ R
  rcases hcard with h | h <;> [right; left] <;> omega

/-- Exact manifestly nonnegative sum formula for `tauExpT` in terms of `balDiff R S`. -/
theorem tauExpT_eq_sum (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    (tauExpT lam rho hcompat R S : ℤ) =
      ∑ i : Fin (remCount lam rho),
        (balDiff R S i.1 ^ 2 *
            (((remCorner lam rho i).1 : ℤ) - ((addCorner lam rho hcompat i.castSucc).1 : ℤ)) +
          (if i ∈ R then balDiff R S i.1 * (balDiff R S i.1 - 1) else balDiff R S i.1 ^ 2) +
          (if i.succ ∈ S then balDiff R S (i.1 + 1) * (balDiff R S (i.1 + 1) - 1)
            else balDiff R S (i.1 + 1) * (balDiff R S (i.1 + 1) + 1)) *
            (((addCorner lam rho hcompat i.succ).1 : ℤ) -
              (((remCorner lam rho i).1 : ℤ) + 1))) := by
  have h1 := (tauExp_int_eq_pair lam rho hcompat hcard).2
  have h2 := weighted_balDiff_sum_eq R S hcard
    (fun j => ((addCorner lam rho hcompat j).1 : ℤ))
    (fun i => ((remCorner lam rho i).1 : ℤ))
  simp only [ptO_def, ptR_def, ptI_def, ptLR_snd, ptUL_snd] at h1
  exact h1.trans h2

/-- Exact manifestly nonnegative sum formula for `tauExpQ` in terms of `balDiff Rᶜ Sᶜ`. -/
theorem tauExpQ_eq_sum (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    (tauExpQ lam rho hcompat R S : ℤ) =
      ∑ i : Fin (remCount lam rho),
        (balDiff Rᶜ Sᶜ i.1 ^ 2 *
            (((addCorner lam rho hcompat i.castSucc).2 : ℤ) -
              ((remCorner lam rho i).2 : ℤ) - 1) +
          (if i ∈ Rᶜ then balDiff Rᶜ Sᶜ i.1 * (balDiff Rᶜ Sᶜ i.1 - 1)
            else balDiff Rᶜ Sᶜ i.1 ^ 2) +
          (if i.succ ∈ Sᶜ then balDiff Rᶜ Sᶜ (i.1 + 1) * (balDiff Rᶜ Sᶜ (i.1 + 1) - 1)
            else balDiff Rᶜ Sᶜ (i.1 + 1) * (balDiff Rᶜ Sᶜ (i.1 + 1) + 1)) *
            (((remCorner lam rho i).2 : ℤ) - ((addCorner lam rho hcompat i.succ).2 : ℤ))) := by
  rw [(tauExp_int_eq_pair lam rho hcompat hcard).1]
  have htel := weighted_balDiff_sum_eq Rᶜ Sᶜ (card_compl_or hcard)
    (fun j => -((addCorner lam rho hcompat j).2 : ℤ))
    (fun i => -((remCorner lam rho i).2 : ℤ) - 1)
  have hL :
      (∑ j : Fin (remCount lam rho + 1),
        (if j ∈ S then -balDiff R S j.1 else balDiff R S j.1) * (ptO lam rho hcompat j).1) +
      (∑ i : Fin (remCount lam rho),
        if i ∈ R then balDiff R S i.1 * (ptR lam rho i).1
        else -balDiff R S i.1 * (ptI lam rho i).1) =
      (∑ j : Fin (remCount lam rho + 1),
        (if j ∈ Sᶜ then -balDiff Rᶜ Sᶜ j.1 else balDiff Rᶜ Sᶜ j.1) *
          (-((addCorner lam rho hcompat j).2 : ℤ))) +
      (∑ i : Fin (remCount lam rho),
        if i ∈ Rᶜ then balDiff Rᶜ Sᶜ i.1 * (-((remCorner lam rho i).2 : ℤ) - 1)
        else -balDiff Rᶜ Sᶜ i.1 * ((-((remCorner lam rho i).2 : ℤ) - 1) + 1)) := by
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [balDiff_compl, ptO_def, ptLR_fst]; by_cases hj : j ∈ S <;> simp [hj]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [balDiff_compl, ptR_def, ptI_def, ptLR_fst, ptUL_fst]
      by_cases hi : i ∈ R
      · simp [hi]
      · simp [hi]
  rw [hL, htel]; exact Finset.sum_congr rfl fun _ _ => by ring

private theorem balDiff_le_one_of_shift_subset {d : ℕ} {A : Finset (Fin d)}
    {B : Finset (Fin (d + 1))} (hcard : B.card = A.card ∨ B.card = A.card + 1)
    (hshift : ∀ i : Fin d, 0 < balDiff A B i.1 → i ∈ A) :
    ∀ i : Fin d, balDiff A B i.1 ≤ 1 := by
  intro ⟨k, hk⟩
  induction k with
  | zero =>
    change balDiff A B 0 ≤ 1
    have h0 := balDiff_zero_eq A B
    rcases hcard with hc | hc <;> by_cases hm : (0 : Fin (d + 1)) ∈ B <;>
      simp only [hm, ↓reduceIte] at h0 <;> omega
  | succ k ih =>
    change balDiff A B (k + 1) ≤ 1
    have hih : balDiff A B k ≤ 1 := ih (by omega)
    have hst := balDiff_step A B ⟨k, by omega⟩; dsimp only at hst
    by_contra hgt; push Not at hgt
    have hk_in : (⟨k, by omega⟩ : Fin d) ∉ A := fun hin => by
      by_cases hs : (⟨k, by omega⟩ : Fin d).succ ∈ B <;>
        simp only [hin, hs, ↓reduceIte] at hst <;> omega
    have hpos : 0 < balDiff A B k := by
      by_cases hs : (⟨k, by omega⟩ : Fin d).succ ∈ B <;>
        simp only [hk_in, hs, ↓reduceIte] at hst <;> omega
    exact hk_in (hshift ⟨k, by omega⟩ hpos)

private theorem zero_sum_char {d : ℕ} {A : Finset (Fin d)} {B : Finset (Fin (d + 1))}
    {u : Fin (d + 1) → ℤ} {v : Fin d → ℤ}
    (huv : ∀ i : Fin d, u i.castSucc ≤ v i) (hvu : ∀ i : Fin d, v i + 1 ≤ u i.succ) :
    (∑ i : Fin d,
      (balDiff A B i.1 ^ 2 * (v i - u i.castSucc) +
        (if i ∈ A then balDiff A B i.1 * (balDiff A B i.1 - 1) else balDiff A B i.1 ^ 2) +
        (if i.succ ∈ B then balDiff A B (i.1 + 1) * (balDiff A B (i.1 + 1) - 1)
          else balDiff A B (i.1 + 1) * (balDiff A B (i.1 + 1) + 1)) *
          (u i.succ - (v i + 1)))) = 0 ↔
    ∀ i : Fin d, balDiff A B i.1 = 0 ∨ (balDiff A B i.1 = 1 ∧ i ∈ A ∧ u i.castSucc = v i) := by
  have hnn1 : ∀ x : ℤ, 0 ≤ x * (x - 1) := fun x => by rcases le_or_gt x 0 with h | h <;> nlinarith
  have hnn2 : ∀ x : ℤ, 0 ≤ x * (x + 1) := fun x => by rcases le_or_gt 0 x with h | h <;> nlinarith
  have hterm_nn : ∀ i : Fin d,
      0 ≤ balDiff A B i.1 ^ 2 * (v i - u i.castSucc) ∧
      0 ≤ (if i ∈ A then balDiff A B i.1 * (balDiff A B i.1 - 1) else balDiff A B i.1 ^ 2) ∧
      0 ≤ (if i.succ ∈ B then balDiff A B (i.1 + 1) * (balDiff A B (i.1 + 1) - 1)
        else balDiff A B (i.1 + 1) * (balDiff A B (i.1 + 1) + 1)) *
          (u i.succ - (v i + 1)) := fun i =>
    ⟨mul_nonneg (sq_nonneg _) (by linarith [huv i]),
     by split_ifs <;> [exact hnn1 _; exact sq_nonneg _],
     mul_nonneg (by split_ifs <;> [exact hnn1 _; exact hnn2 _]) (by linarith [hvu i])⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ => by
    have := hterm_nn i; linarith [this.1, this.2.1, this.2.2]]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i); have hnn := hterm_nn i
    have h1 : balDiff A B i.1 ^ 2 * (v i - u i.castSucc) = 0 := by linarith
    have h2 : (if i ∈ A then balDiff A B i.1 * (balDiff A B i.1 - 1)
        else balDiff A B i.1 ^ 2) = 0 := by linarith
    by_cases hA : i ∈ A
    · simp only [hA, ↓reduceIte, mul_eq_zero] at h2
      rcases h2 with h0 | h1'
      · exact Or.inl h0
      · have hb1 : balDiff A B i.1 = 1 := by omega
        rw [hb1, one_pow, one_mul] at h1; exact Or.inr ⟨hb1, hA, by omega⟩
    · simp only [hA, ↓reduceIte, sq_eq_zero_iff] at h2; exact Or.inl h2
  · intro h i _
    have h1 : balDiff A B i.1 ^ 2 * (v i - u i.castSucc) = 0 := by
      rcases h i with h0 | ⟨_, _, heq⟩ <;> [simp [h0]; simp [heq]]
    have h2 : (if i ∈ A then balDiff A B i.1 * (balDiff A B i.1 - 1)
        else balDiff A B i.1 ^ 2) = 0 := by
      rcases h i with h0 | ⟨h1', hA, _⟩ <;> [simp [h0]; simp [h1', hA]]
    have h3 : (if i.succ ∈ B then balDiff A B (i.1 + 1) * (balDiff A B (i.1 + 1) - 1)
        else balDiff A B (i.1 + 1) * (balDiff A B (i.1 + 1) + 1)) = 0 := by
      by_cases hlt : i.1 + 1 < d
      · rcases h ⟨i.1 + 1, hlt⟩ with h0 | ⟨h1', _, _⟩
        · simp [h0]
        · have hs : i.succ ∈ B := by
            by_contra hns; have hst := balDiff_step A B i
            simp only [hns, ↓reduceIte, sub_zero, h1'] at hst
            rcases h i with hi0 | ⟨hi1, hiA, _⟩
            · by_cases hiA : i ∈ A <;> simp only [hiA, ↓reduceIte] at hst <;> omega
            · simp only [hiA, ↓reduceIte] at hst; omega
          simp [hs, h1']
      · rw [show i.1 + 1 = d by omega, balDiff_end]; simp
    rw [h1, h2, h3]; ring

/-- Pointwise necessary and sufficient condition for `tauExpT = 0` (Lemma 6.1 support). -/
theorem tauExpT_eq_zero_iff_pointwise (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauExpT lam rho hcompat R S = 0 ↔
      ∀ i : Fin (remCount lam rho),
        balDiff R S i.1 = 0 ∨ (balDiff R S i.1 = 1 ∧ i ∈ alphaSet lam rho hcompat R) := by
  rw [← Int.natCast_eq_zero, tauExpT_eq_sum lam rho hcompat hcard, zero_sum_char
    (u := fun j => ((addCorner lam rho hcompat j).1 : ℤ))
    (v := fun i => ((remCorner lam rho i).1 : ℤ))
    (fun i => by exact_mod_cast addCorner_fst_le_remCorner_fst lam rho hcompat i)
    (fun i => by have := remCorner_fst_lt_addCorner_fst lam rho hcompat i; omega)]
  exact forall_congr' fun i => by simp only [mem_alphaSet, Nat.cast_inj]

/-- Exact support condition for `tauExpT = 0` (`$q$`-Whittaker specialization):
`balDiff R S i ≥ 0` for all `i` and `shiftSet R S ⊆ alphaSet R`. -/
theorem tauExpT_eq_zero_iff (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauExpT lam rho hcompat R S = 0 ↔
      (∀ i : Fin (remCount lam rho), 0 ≤ balDiff R S i.1) ∧
        shiftSet R S ⊆ alphaSet lam rho hcompat R := by
  rw [tauExpT_eq_zero_iff_pointwise lam rho hcompat hcard]
  refine ⟨fun h => ⟨fun i => (h i).elim (fun h0 => by omega) (fun ⟨h1, _⟩ => by omega),
      fun i hi => (h i).elim (fun h0 => by have := mem_shiftSet.mp hi; omega) (·.2)⟩,
    fun ⟨hnn, hsub⟩ i => ?_⟩
  have hle := balDiff_le_one_of_shift_subset hcard (fun j hj =>
    (mem_alphaSet.mp (hsub (mem_shiftSet.mpr hj))).1) i
  rcases eq_or_lt_of_le (hnn i) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr ⟨by omega, hsub (mem_shiftSet.mpr hpos)⟩

/-- Pointwise necessary and sufficient condition for `tauExpQ = 0` (Lemma 6.3 support). -/
theorem tauExpQ_eq_zero_iff_pointwise (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauExpQ lam rho hcompat R S = 0 ↔
      ∀ i : Fin (remCount lam rho),
        balDiff Rᶜ Sᶜ i.1 = 0 ∨ (balDiff Rᶜ Sᶜ i.1 = 1 ∧ i ∈ betaSet lam rho hcompat R) := by
  rw [← Int.natCast_eq_zero, tauExpQ_eq_sum lam rho hcompat hcard]
  have hchar := zero_sum_char (A := Rᶜ) (B := Sᶜ)
    (u := fun j => -((addCorner lam rho hcompat j).2 : ℤ))
    (v := fun i => -((remCorner lam rho i).2 : ℤ) - 1)
    (fun i => by have := remCorner_snd_lt_addCorner_snd lam rho hcompat i; omega)
    (fun i => by have := addCorner_snd_le_remCorner_snd lam rho hcompat i; omega)
  rw [Finset.sum_congr rfl fun i _ => show _ =
      balDiff Rᶜ Sᶜ i.1 ^ 2 *
          (-((remCorner lam rho i).2 : ℤ) - 1 - -((addCorner lam rho hcompat i.castSucc).2 : ℤ)) +
        (if i ∈ Rᶜ then balDiff Rᶜ Sᶜ i.1 * (balDiff Rᶜ Sᶜ i.1 - 1) else balDiff Rᶜ Sᶜ i.1 ^ 2) +
        (if i.succ ∈ Sᶜ then balDiff Rᶜ Sᶜ (i.1 + 1) * (balDiff Rᶜ Sᶜ (i.1 + 1) - 1)
          else balDiff Rᶜ Sᶜ (i.1 + 1) * (balDiff Rᶜ Sᶜ (i.1 + 1) + 1)) *
          (-((addCorner lam rho hcompat i.succ).2 : ℤ) - (-((remCorner lam rho i).2 : ℤ) - 1 + 1))
      by ring, hchar]
  refine forall_congr' fun i => by
    simp only [mem_betaSet, Finset.mem_compl]
    exact ⟨fun h => h.imp id fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩,
      fun h => h.imp id fun ⟨a, b, c⟩ => ⟨a, b, by omega⟩⟩

/-- Exact support condition for `tauExpQ = 0` (Hall--Littlewood specialization):
`balDiff Rᶜ Sᶜ i ≥ 0` for all `i` and `shiftSet Rᶜ Sᶜ ⊆ betaSet R`. -/
theorem tauExpQ_eq_zero_iff (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauExpQ lam rho hcompat R S = 0 ↔
      (∀ i : Fin (remCount lam rho), 0 ≤ balDiff Rᶜ Sᶜ i.1) ∧
        shiftSet Rᶜ Sᶜ ⊆ betaSet lam rho hcompat R := by
  rw [tauExpQ_eq_zero_iff_pointwise lam rho hcompat hcard]
  refine ⟨fun h => ⟨fun i => (h i).elim (fun h0 => by omega) (fun ⟨h1, _⟩ => by omega),
      fun i hi => (h i).elim (fun h0 => by have := mem_shiftSet.mp hi; omega) (·.2)⟩,
    fun ⟨hnn, hsub⟩ i => ?_⟩
  have hle := balDiff_le_one_of_shift_subset (card_compl_or hcard) (fun j hj =>
    Finset.mem_compl.mpr (mem_betaSet.mp (hsub (mem_shiftSet.mpr hj))).1) i
  rcases eq_or_lt_of_le (hnn i) with h0 | hpos
  · exact Or.inl h0.symm
  · exact Or.inr ⟨by omega, hsub (mem_shiftSet.mpr hpos)⟩

private theorem balDiff_compl_tail_zero {d : ℕ} {A : Finset (Fin d)} {B : Finset (Fin (d + 1))}
    (hpt : ∀ i : Fin d, balDiff A B i.1 = 0 ∨ (balDiff A B i.1 = 1 ∧ i ∈ A)) (i : Fin d) :
    (if i.succ ∈ Bᶜ then balDiff Aᶜ Bᶜ (i.1 + 1) * (balDiff Aᶜ Bᶜ (i.1 + 1) - 1)
      else balDiff Aᶜ Bᶜ (i.1 + 1) * (balDiff Aᶜ Bᶜ (i.1 + 1) + 1)) = 0 := by
  rw [balDiff_compl]
  by_cases hlt : i.1 + 1 < d
  · rcases hpt ⟨i.1 + 1, hlt⟩ with h0 | ⟨h1, _⟩
    · simp [h0]
    · have hs : i.succ ∈ B := by
        by_contra hns; have hst := balDiff_step A B i
        simp only [hns, ↓reduceIte, sub_zero, h1] at hst
        rcases hpt i with hi0 | ⟨hi1, hiA⟩
        · by_cases hiA : i ∈ A <;> simp only [hiA, ↓reduceIte] at hst <;> omega
        · simp only [hiA, ↓reduceIte] at hst; omega
      simp [Finset.mem_compl, hs, h1]
  · rw [show i.1 + 1 = d by omega, balDiff_end]; simp

/-- On the `$q$`-Whittaker support `tauExpT = 0`, `tauExpQ` equals the sum of column gaps
`b_i - c_i` over `i ∈ shift(R, S)`. -/
theorem tauExpQ_of_tauExpT_eq_zero (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1)
    (ht0 : tauExpT lam rho hcompat R S = 0) :
    tauExpQ lam rho hcompat R S =
      ∑ i ∈ shiftSet R S,
        ((addCorner lam rho hcompat i.castSucc).2 - (remCorner lam rho i).2) := by
  have hpt := (tauExpT_eq_zero_iff_pointwise lam rho hcompat hcard).mp ht0
  have hint : (tauExpQ lam rho hcompat R S : ℤ) =
      ∑ i ∈ shiftSet R S,
        (((addCorner lam rho hcompat i.castSucc).2 - (remCorner lam rho i).2 : ℕ) : ℤ) := by
    rw [tauExpQ_eq_sum lam rho hcompat hcard, shiftSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := balDiff_compl_tail_zero (fun j => (hpt j).imp id fun ⟨h1, hα⟩ =>
      ⟨h1, (mem_alphaSet.mp hα).1⟩) i
    have hlt_col := remCorner_snd_lt_addCorner_snd lam rho hcompat i
    rw [h3, zero_mul, add_zero, balDiff_compl]
    rcases hpt i with h0 | ⟨h1, hα⟩
    · simp [h0]
    · simp only [h1, Finset.mem_compl, (mem_alphaSet.mp hα).1, not_true_eq_false, ↓reduceIte,
        neg_sq, one_pow, one_mul, show (0 : ℤ) < 1 by omega]; omega
  exact_mod_cast hint

/-- On the Hall--Littlewood support `tauExpQ = 0`, `tauExpT` equals the sum of row gaps
`r_i + 1 - a_i` over `i ∈ shift(Rᶜ, Sᶜ)`. -/
theorem tauExpT_of_tauExpQ_eq_zero (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1)
    (hq0 : tauExpQ lam rho hcompat R S = 0) :
    tauExpT lam rho hcompat R S =
      ∑ i ∈ shiftSet Rᶜ Sᶜ,
        ((remCorner lam rho i).1 + 1 - (addCorner lam rho hcompat i.castSucc).1) := by
  have hpt := (tauExpQ_eq_zero_iff_pointwise lam rho hcompat hcard).mp hq0
  have hint : (tauExpT lam rho hcompat R S : ℤ) =
      ∑ i ∈ shiftSet Rᶜ Sᶜ,
        (((remCorner lam rho i).1 + 1 - (addCorner lam rho hcompat i.castSucc).1 : ℕ) : ℤ) := by
    rw [tauExpT_eq_sum lam rho hcompat hcard, shiftSet, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := balDiff_compl_tail_zero (A := Rᶜ) (B := Sᶜ)
      (fun j => (hpt j).imp id fun ⟨h1, hβ⟩ => ⟨h1, Finset.mem_compl.mpr (mem_betaSet.mp hβ).1⟩) i
    simp only [compl_compl] at h3
    have hle_row := addCorner_fst_le_remCorner_fst lam rho hcompat i
    have hc : balDiff R S i.1 = -balDiff Rᶜ Sᶜ i.1 := by rw [balDiff_compl, neg_neg]
    rw [h3, zero_mul, add_zero, hc]
    rcases hpt i with h0 | ⟨h1, hβ⟩
    · simp [h0]
    · simp only [h1, (mem_betaSet.mp hβ).1, ↓reduceIte, neg_sq, one_pow, one_mul,
        show (0 : ℤ) < 1 by omega]; omega
  exact_mod_cast hint

/-! ### 3. Exact `t = 0` and `q = 0` Specializations of `ζ` and `p` (Lemmas 6.1 and 6.3) -/

/-- The `t = 0` binomial factor `1 - q ^ (p₂.1 - p₁.1).toNat` when `p₁.2 = p₂.2`, else `1`. -/
def ptBinomQ {K : Type*} [Ring K] (q : K) (p₁ p₂ : ℤ × ℤ) : K :=
  if p₁.2 < p₂.2 then 1 else 1 - q ^ (p₂.1 - p₁.1).toNat

/-- The `q = 0` binomial factor `1 - t ^ (p₂.2 - p₁.2).toNat` when `p₁.1 = p₂.1`, else `1`. -/
def ptBinomT {K : Type*} [Ring K] (t : K) (p₁ p₂ : ℤ × ℤ) : K :=
  if p₁.1 < p₂.1 then 1 else 1 - t ^ (p₂.2 - p₁.2).toNat

/-- Defining formula for `ptBinomQ`. -/
theorem ptBinomQ_def {K : Type*} [Ring K] (q : K) (p₁ p₂ : ℤ × ℤ) :
    ptBinomQ q p₁ p₂ = if p₁.2 < p₂.2 then 1 else 1 - q ^ (p₂.1 - p₁.1).toNat := (rfl)

/-- Defining formula for `ptBinomT`. -/
theorem ptBinomT_def {K : Type*} [Ring K] (t : K) (p₁ p₂ : ℤ × ℤ) :
    ptBinomT t p₁ p₂ = if p₁.1 < p₂.1 then 1 else 1 - t ^ (p₂.2 - p₁.2).toNat := (rfl)

/-- The `t = 0` rational factor in eq. (6.1) (`$q$`-Whittaker specialization). -/
def qWhittakerZeta {K : Type*} [Field K] (q : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) : K :=
  ((∏ i ∈ Rᶜ.filter (fun i => i.succ ∈ S),
      ptBinomQ q (ptI lam rho i) (ptO lam rho hcompat i.succ)) *
   (∏ i ∈ (alphaSet lam rho hcompat R).filter (fun i => i.castSucc ∉ S),
      ptBinomQ q (ptO lam rho hcompat i.castSucc) (ptR lam rho i))) /
  (∏ r ∈ alphaSet lam rho hcompat R,
    if h : 0 < r.1 then
      if (⟨r.1 - 1, by omega⟩ : Fin (remCount lam rho)) ∉ R then
        ptBinomQ q (ptI lam rho ⟨r.1 - 1, by omega⟩) (ptR lam rho r)
      else 1
    else 1)

/-- The `$q$`-Whittaker formula of eq. (6.1) (Lemma 6.1) on the support. -/
def qWhittakerFormula {K : Type*} [Field K] (q : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) : K :=
  qWhittakerZeta q lam rho hcompat R S *
    ∏ i ∈ shiftSet R S,
      q ^ ((addCorner lam rho hcompat i.castSucc).2 - (remCorner lam rho i).2)

/-- The `q = 0` rational factor in eq. (6.2) (Hall--Littlewood specialization). -/
def hallLittlewoodZeta {K : Type*} [Field K] (t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) : K :=
  ((∏ i ∈ (betaSet lam rho hcompat R).filter (fun i => i.castSucc ∈ S),
      ptBinomT t (ptO lam rho hcompat i.castSucc) (ptI lam rho i)) *
   (∏ r ∈ R.filter (fun r => r.succ ∉ S),
      ptBinomT t (ptR lam rho r) (ptO lam rho hcompat r.succ))) /
  (∏ i ∈ betaSet lam rho hcompat R,
    if h : 0 < i.1 then
      if (⟨i.1 - 1, by omega⟩ : Fin (remCount lam rho)) ∈ R then
        ptBinomT t (ptR lam rho ⟨i.1 - 1, by omega⟩) (ptI lam rho i)
      else 1
    else 1)

/-- The Hall--Littlewood formula of eq. (6.2) (Lemma 6.3) on the support. -/
def hallLittlewoodFormula {K : Type*} [Field K] (t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) : K :=
  hallLittlewoodZeta t lam rho hcompat R S *
    ∏ i ∈ shiftSet Rᶜ Sᶜ,
      t ^ ((remCorner lam rho i).1 + 1 - (addCorner lam rho hcompat i.castSucc).1)

/-- Defining formula for `qWhittakerZeta`. -/
theorem qWhittakerZeta_def {K : Type*} [Field K] (q : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    qWhittakerZeta q lam rho hcompat R S =
      ((∏ i ∈ Rᶜ.filter (fun i => i.succ ∈ S),
          ptBinomQ q (ptI lam rho i) (ptO lam rho hcompat i.succ)) *
       (∏ i ∈ (alphaSet lam rho hcompat R).filter (fun i => i.castSucc ∉ S),
          ptBinomQ q (ptO lam rho hcompat i.castSucc) (ptR lam rho i))) /
      (∏ r ∈ alphaSet lam rho hcompat R,
        if h : 0 < r.1 then
          if (⟨r.1 - 1, by omega⟩ : Fin (remCount lam rho)) ∉ R then
            ptBinomQ q (ptI lam rho ⟨r.1 - 1, by omega⟩) (ptR lam rho r)
          else 1
        else 1) := (rfl)

/-- Defining formula for `qWhittakerFormula`. -/
theorem qWhittakerFormula_def {K : Type*} [Field K] (q : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    qWhittakerFormula q lam rho hcompat R S =
      qWhittakerZeta q lam rho hcompat R S *
        ∏ i ∈ shiftSet R S,
          q ^ ((addCorner lam rho hcompat i.castSucc).2 - (remCorner lam rho i).2) := (rfl)

/-- Defining formula for `hallLittlewoodZeta`. -/
theorem hallLittlewoodZeta_def {K : Type*} [Field K] (t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    hallLittlewoodZeta t lam rho hcompat R S =
      ((∏ i ∈ (betaSet lam rho hcompat R).filter (fun i => i.castSucc ∈ S),
          ptBinomT t (ptO lam rho hcompat i.castSucc) (ptI lam rho i)) *
       (∏ r ∈ R.filter (fun r => r.succ ∉ S),
          ptBinomT t (ptR lam rho r) (ptO lam rho hcompat r.succ))) /
      (∏ i ∈ betaSet lam rho hcompat R,
        if h : 0 < i.1 then
          if (⟨i.1 - 1, by omega⟩ : Fin (remCount lam rho)) ∈ R then
            ptBinomT t (ptR lam rho ⟨i.1 - 1, by omega⟩) (ptI lam rho i)
          else 1
        else 1) := (rfl)

/-- Defining formula for `hallLittlewoodFormula`. -/
theorem hallLittlewoodFormula_def {K : Type*} [Field K] (t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    hallLittlewoodFormula t lam rho hcompat R S =
      hallLittlewoodZeta t lam rho hcompat R S *
        ∏ i ∈ shiftSet Rᶜ Sᶜ,
          t ^ ((remCorner lam rho i).1 + 1 - (addCorner lam rho hcompat i.castSucc).1) := (rfl)

private theorem ptBinom_zero_right {K : Type*} [Ring K] (q : K) {p₁ p₂ : ℤ × ℤ}
    (h : ptLt p₁ p₂) : ptBinom q 0 p₁ p₂ = ptBinomQ q p₁ p₂ := by
  have hlt := (ptLt_def p₁ p₂).mp h; rw [ptBinom_eq, ptBinomQ_def]; split_ifs with hy
  · rw [zero_pow (by omega : (p₂.2 - p₁.2).toNat ≠ 0), mul_zero, sub_zero]
  · rw [show (p₂.2 - p₁.2).toNat = 0 by omega, pow_zero, mul_one]

private theorem ptBinom_zero_left {K : Type*} [Ring K] (t : K) {p₁ p₂ : ℤ × ℤ}
    (h : ptLt p₁ p₂) : ptBinom 0 t p₁ p₂ = ptBinomT t p₁ p₂ := by
  have hlt := (ptLt_def p₁ p₂).mp h; rw [ptBinom_eq, ptBinomT_def]; split_ifs with hx
  · rw [zero_pow (by omega : (p₂.1 - p₁.1).toNat ≠ 0), zero_mul, sub_zero]
  · rw [show (p₂.1 - p₁.1).toNat = 0 by omega, pow_zero, one_mul]

private theorem ptBinomQ_eq_one_of_lt {K : Type*} [Ring K] (q : K) {p₁ p₂ : ℤ × ℤ}
    (h : p₁.2 < p₂.2) : ptBinomQ q p₁ p₂ = 1 := by
  rw [ptBinomQ_def, ite_eq_left_iff.mpr fun hn => absurd h hn]

private theorem ptBinomT_eq_one_of_lt {K : Type*} [Ring K] (t : K) {p₁ p₂ : ℤ × ℤ}
    (h : p₁.1 < p₂.1) : ptBinomT t p₁ p₂ = 1 := by
  rw [ptBinomT_def, ite_eq_left_iff.mpr fun hn => absurd h hn]

private theorem prod_filter_singleton_or_one {α M : Type*} [DecidableEq α] [CommMonoid M]
    (A : Finset α) (x : α) (f : α → M) (h1 : ∀ y ∈ A, y ≠ x → f y = 1) :
    ∏ y ∈ A, f y = if x ∈ A then f x else 1 := by
  by_cases hx : x ∈ A
  · rw [ite_eq_left_iff.mpr fun h => absurd hx h, ← Finset.mul_prod_erase A f hx,
      Finset.prod_eq_one fun y hy => h1 y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy),
      mul_one]
  · rw [ite_eq_right_iff.mpr fun h => absurd h hx]
    exact Finset.prod_eq_one fun y hy => h1 y hy fun h => hx (h ▸ hy)

/-- Exact evaluation `zetaReducedIdx ... q 0 = qWhittakerZeta q ...` over any field. -/
theorem zetaReducedIdx_q_zero {K : Type*} [Field K] (q : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    zetaReducedIdx lam rho hcompat R S q 0 = qWhittakerZeta q lam rho hcompat R S := by
  rw [zetaReducedIdx_eq, zetaProd_congr lam rho hcompat (ptO lam rho hcompat) (ptR lam rho) R S
    (isInterlacedPtPair_fwd lam rho hcompat) (ptBinom q 0) (ptBinomQ q) (ptBinom_zero_right q),
    zetaProd_eq]
  have hN1 : (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1),
      ptBinomQ q (ptO lam rho hcompat s) (ptI lam rho i)) = 1 :=
    Finset.prod_eq_one fun s _ => Finset.prod_eq_one fun i hi => ptBinomQ_eq_one_of_lt q (by
      simp only [ptO_def, ptI_def, ptLR_snd, ptUL_snd]
      have : (addCorner lam rho hcompat s).1 ≤ (addCorner lam rho hcompat i.castSucc).1 :=
        (addCorner_fst_strictMono lam rho hcompat).monotone (show s ≤ i.castSucc from
          (Finset.mem_filter.mp hi).2)
      have := addCorner_fst_le_remCorner_fst lam rho hcompat i; omega)
  have hN3 : (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1),
      ptBinomQ q (ptR lam rho r) (ptO lam rho hcompat j)) = 1 :=
    Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun j hj => ptBinomQ_eq_one_of_lt q (by
      simp only [ptR_def, ptO_def, ptLR_snd]
      have : (addCorner lam rho hcompat r.succ).1 ≤ (addCorner lam rho hcompat j).1 :=
        (addCorner_fst_strictMono lam rho hcompat).monotone (show r.succ ≤ j from
          (Finset.mem_filter.mp hj).2)
      have := remCorner_fst_lt_addCorner_fst lam rho hcompat r; omega)
  have hD1 : (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => s.1 < j.1),
      ptBinomQ q (ptO lam rho hcompat s) (ptO lam rho hcompat j)) = 1 :=
    Finset.prod_eq_one fun s _ => Finset.prod_eq_one fun j hj => ptBinomQ_eq_one_of_lt q (by
      simp only [ptO_def, ptLR_snd]
      have : (addCorner lam rho hcompat s).1 < (addCorner lam rho hcompat j).1 :=
        addCorner_fst_strictMono lam rho hcompat (show s < j from (Finset.mem_filter.mp hj).2)
      omega)
  have hD2 : (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1),
      ptBinomQ q (ptO lam rho hcompat j) (ptO lam rho hcompat s)) = 1 :=
    Finset.prod_eq_one fun s _ => Finset.prod_eq_one fun j hj => ptBinomQ_eq_one_of_lt q (by
      simp only [ptO_def, ptLR_snd]
      have : (addCorner lam rho hcompat j).1 < (addCorner lam rho hcompat s).1 :=
        addCorner_fst_strictMono lam rho hcompat (show j < s from (Finset.mem_filter.mp hj).2)
      omega)
  have hD3 : (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1),
      ptBinomQ q (ptR lam rho r) (ptI lam rho i)) = 1 :=
    Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun i hi => ptBinomQ_eq_one_of_lt q (by
      simp only [ptR_def, ptI_def, ptLR_snd, ptUL_snd]
      have : (remCorner lam rho r).1 < (remCorner lam rho i).1 :=
        remCorner_fst_strictMono lam rho (show r < i from (Finset.mem_filter.mp hi).2)
      omega)
  have hN2 : (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1),
      ptBinomQ q (ptI lam rho i) (ptO lam rho hcompat s)) =
      ∏ i ∈ Rᶜ.filter (fun i => i.succ ∈ S),
        ptBinomQ q (ptI lam rho i) (ptO lam rho hcompat i.succ) := by
    rw [show (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1),
          ptBinomQ q (ptI lam rho i) (ptO lam rho hcompat s)) =
        ∏ i ∈ Rᶜ, ∏ s ∈ S.filter (fun s => i.1 < s.1),
          ptBinomQ q (ptI lam rho i) (ptO lam rho hcompat s) by
      simp only [Finset.prod_filter]; exact Finset.prod_comm]
    have hinner : ∀ i ∈ Rᶜ, (∏ s ∈ S.filter (fun s => i.1 < s.1),
        ptBinomQ q (ptI lam rho i) (ptO lam rho hcompat s)) =
        if i.succ ∈ S then ptBinomQ q (ptI lam rho i) (ptO lam rho hcompat i.succ)
        else 1 := fun i _ =>
      (prod_filter_singleton_or_one _ i.succ _ fun s hs hne => ptBinomQ_eq_one_of_lt q (by
        simp only [ptI_def, ptO_def, ptUL_snd, ptLR_snd]
        have : (addCorner lam rho hcompat i.succ).1 < (addCorner lam rho hcompat s).1 :=
          addCorner_fst_strictMono lam rho hcompat
            (lt_of_le_of_ne (Finset.mem_filter.mp hs).2 (Ne.symm hne))
        have := remCorner_fst_lt_addCorner_fst lam rho hcompat i; omega)).trans
      (by by_cases hm : i.succ ∈ S <;> simp [hm])
    rw [Finset.prod_congr rfl hinner, ← Finset.prod_filter]
  have hN4 : (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1),
      ptBinomQ q (ptO lam rho hcompat j) (ptR lam rho r)) =
      ∏ i ∈ (alphaSet lam rho hcompat R).filter (fun i => i.castSucc ∉ S),
        ptBinomQ q (ptO lam rho hcompat i.castSucc) (ptR lam rho i) := by
    have hinner : ∀ r ∈ R, (∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1),
        ptBinomQ q (ptO lam rho hcompat j) (ptR lam rho r)) =
        if (addCorner lam rho hcompat r.castSucc).1 = (remCorner lam rho r).1 ∧
            r.castSucc ∉ S then
          ptBinomQ q (ptO lam rho hcompat r.castSucc) (ptR lam rho r)
        else 1 := fun r _ => by
      rw [prod_filter_singleton_or_one _ r.castSucc _ fun j hj hne => ptBinomQ_eq_one_of_lt q (by
        simp only [ptO_def, ptR_def, ptLR_snd]
        have : (addCorner lam rho hcompat j).1 < (addCorner lam rho hcompat r.castSucc).1 :=
          addCorner_fst_strictMono lam rho hcompat
            (lt_of_le_of_ne (Finset.mem_filter.mp hj).2 hne)
        have := addCorner_fst_le_remCorner_fst lam rho hcompat r; omega)]
      by_cases hrow : (addCorner lam rho hcompat r.castSucc).1 = (remCorner lam rho r).1
      · by_cases hs : r.castSucc ∉ S <;> simp [hrow, hs]
      · simp only [hrow, false_and, ↓reduceIte]; split_ifs
        · exact ptBinomQ_eq_one_of_lt q (by
            simp only [ptO_def, ptR_def, ptLR_snd]
            have := addCorner_fst_le_remCorner_fst lam rho hcompat r; omega)
        · rfl
    rw [Finset.prod_congr rfl hinner, ← Finset.prod_filter]
    congr 1; ext i; simp [alphaSet, and_assoc]
  have hD4 : (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1),
      ptBinomQ q (ptI lam rho i) (ptR lam rho r)) =
      ∏ r ∈ alphaSet lam rho hcompat R,
        if h : 0 < r.1 then
          if (⟨r.1 - 1, by omega⟩ : Fin (remCount lam rho)) ∉ R then
            ptBinomQ q (ptI lam rho ⟨r.1 - 1, by omega⟩) (ptR lam rho r)
          else 1
        else 1 := by
    have hinner : ∀ r ∈ R, (∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1),
        ptBinomQ q (ptI lam rho i) (ptR lam rho r)) =
        if (addCorner lam rho hcompat r.castSucc).1 = (remCorner lam rho r).1 then
          if h : 0 < r.1 then
            if (⟨r.1 - 1, by omega⟩ : Fin (remCount lam rho)) ∉ R then
              ptBinomQ q (ptI lam rho ⟨r.1 - 1, by omega⟩) (ptR lam rho r)
            else 1
          else 1
        else 1 := fun r _ => by
      by_cases hr0 : 0 < r.1
      · set p : Fin (remCount lam rho) := ⟨r.1 - 1, by omega⟩
        have hplt : p.1 < r.1 := by simp [p]; omega
        rw [prod_filter_singleton_or_one _ p _ fun i hi hne => ptBinomQ_eq_one_of_lt q (by
          simp only [ptI_def, ptR_def, ptUL_snd, ptLR_snd]
          have h1 : (remCorner lam rho i).1 < (remCorner lam rho p).1 :=
            remCorner_fst_strictMono lam rho (lt_of_le_of_ne (by
              have := (Finset.mem_filter.mp hi).2; change i.1 ≤ p.1; simp [p]; omega) hne)
          have h2 : (remCorner lam rho p).1 < (remCorner lam rho r).1 :=
            remCorner_fst_strictMono lam rho (show p < r from hplt)
          omega)]
        by_cases hrow : (addCorner lam rho hcompat r.castSucc).1 = (remCorner lam rho r).1
        · have hmem : p ∈ Rᶜ.filter (fun i => i.1 < r.1) ↔ p ∉ R := by
            rw [Finset.mem_filter, Finset.mem_compl]; exact ⟨(·.1), fun h => ⟨h, hplt⟩⟩
          rw [if_congr hmem rfl rfl]; simp only [hrow, hr0, ↓reduceIte, ↓reduceDIte]; rfl
        · simp only [hrow, ↓reduceIte]; split_ifs
          · exact ptBinomQ_eq_one_of_lt q (by
              simp only [ptI_def, ptR_def, ptUL_snd, ptLR_snd]
              have h1 := remCorner_fst_lt_addCorner_fst lam rho hcompat p
              have h2 := addCorner_fst_le_remCorner_fst lam rho hcompat r
              rw [show p.succ = r.castSucc from Fin.ext (by simp [p]; omega)] at h1; omega)
          · rfl
      · rw [Finset.filter_eq_empty_iff.mpr fun i _ => by omega, Finset.prod_empty]; simp [hr0]
    rw [Finset.prod_congr rfl hinner, ← Finset.prod_filter]; rfl
  rw [hN1, hN2, hN3, hN4, hD1, hD2, hD3, hD4, one_mul, mul_one, one_mul, one_mul, one_mul,
    qWhittakerZeta_def]

/-- Exact evaluation `zetaReducedIdx ... 0 t = hallLittlewoodZeta t ...` over any field. -/
theorem zetaReducedIdx_zero_t {K : Type*} [Field K] (t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    zetaReducedIdx lam rho hcompat R S 0 t = hallLittlewoodZeta t lam rho hcompat R S := by
  rw [zetaReducedIdx_eq, zetaProd_congr lam rho hcompat (ptO lam rho hcompat) (ptR lam rho) R S
    (isInterlacedPtPair_fwd lam rho hcompat) (ptBinom 0 t) (ptBinomT t) (ptBinom_zero_left t),
    zetaProd_eq]
  have hN2 : (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1),
      ptBinomT t (ptI lam rho i) (ptO lam rho hcompat s)) = 1 :=
    Finset.prod_eq_one fun s _ => Finset.prod_eq_one fun i hi => ptBinomT_eq_one_of_lt t (by
      simp only [ptI_def, ptO_def, ptUL_fst, ptLR_fst]
      have : (addCorner lam rho hcompat s).2 ≤ (addCorner lam rho hcompat i.succ).2 :=
        (addCorner_snd_strictAnti lam rho hcompat).antitone (show i.succ ≤ s from
          (Finset.mem_filter.mp hi).2)
      have := addCorner_snd_le_remCorner_snd lam rho hcompat i; omega)
  have hN4 : (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1),
      ptBinomT t (ptO lam rho hcompat j) (ptR lam rho r)) = 1 :=
    Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun j hj => ptBinomT_eq_one_of_lt t (by
      simp only [ptO_def, ptR_def, ptLR_fst]
      have : (addCorner lam rho hcompat r.castSucc).2 ≤ (addCorner lam rho hcompat j).2 :=
        (addCorner_snd_strictAnti lam rho hcompat).antitone (show j ≤ r.castSucc from
          (Finset.mem_filter.mp hj).2)
      have := remCorner_snd_lt_addCorner_snd lam rho hcompat r; omega)
  have hD1 : (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => s.1 < j.1),
      ptBinomT t (ptO lam rho hcompat s) (ptO lam rho hcompat j)) = 1 :=
    Finset.prod_eq_one fun s _ => Finset.prod_eq_one fun j hj => ptBinomT_eq_one_of_lt t (by
      simp only [ptO_def, ptLR_fst]
      have : (addCorner lam rho hcompat j).2 < (addCorner lam rho hcompat s).2 :=
        addCorner_snd_strictAnti lam rho hcompat (show s < j from (Finset.mem_filter.mp hj).2)
      omega)
  have hD2 : (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1),
      ptBinomT t (ptO lam rho hcompat j) (ptO lam rho hcompat s)) = 1 :=
    Finset.prod_eq_one fun s _ => Finset.prod_eq_one fun j hj => ptBinomT_eq_one_of_lt t (by
      simp only [ptO_def, ptLR_fst]
      have : (addCorner lam rho hcompat s).2 < (addCorner lam rho hcompat j).2 :=
        addCorner_snd_strictAnti lam rho hcompat (show j < s from (Finset.mem_filter.mp hj).2)
      omega)
  have hD4 : (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1),
      ptBinomT t (ptI lam rho i) (ptR lam rho r)) = 1 :=
    Finset.prod_eq_one fun r _ => Finset.prod_eq_one fun i hi => ptBinomT_eq_one_of_lt t (by
      simp only [ptI_def, ptR_def, ptUL_fst, ptLR_fst]
      have : (remCorner lam rho r).2 < (remCorner lam rho i).2 :=
        remCorner_snd_strictAnti lam rho (show i < r from (Finset.mem_filter.mp hi).2)
      omega)
  have hN1 : (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1),
      ptBinomT t (ptO lam rho hcompat s) (ptI lam rho i)) =
      ∏ i ∈ (betaSet lam rho hcompat R).filter (fun i => i.castSucc ∈ S),
        ptBinomT t (ptO lam rho hcompat i.castSucc) (ptI lam rho i) := by
    rw [show (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1),
          ptBinomT t (ptO lam rho hcompat s) (ptI lam rho i)) =
        ∏ i ∈ Rᶜ, ∏ s ∈ S.filter (fun s => s.1 ≤ i.1),
          ptBinomT t (ptO lam rho hcompat s) (ptI lam rho i) by
      simp only [Finset.prod_filter]; exact Finset.prod_comm]
    have hinner : ∀ i ∈ Rᶜ, (∏ s ∈ S.filter (fun s => s.1 ≤ i.1),
        ptBinomT t (ptO lam rho hcompat s) (ptI lam rho i)) =
        if (addCorner lam rho hcompat i.castSucc).2 = (remCorner lam rho i).2 + 1 ∧
            i.castSucc ∈ S then
          ptBinomT t (ptO lam rho hcompat i.castSucc) (ptI lam rho i)
        else 1 := fun i _ => by
      rw [prod_filter_singleton_or_one _ i.castSucc _ fun s hs hne => ptBinomT_eq_one_of_lt t (by
        simp only [ptO_def, ptI_def, ptLR_fst, ptUL_fst]
        have : (addCorner lam rho hcompat i.castSucc).2 < (addCorner lam rho hcompat s).2 :=
          addCorner_snd_strictAnti lam rho hcompat
            (lt_of_le_of_ne (Finset.mem_filter.mp hs).2 hne)
        have := remCorner_snd_lt_addCorner_snd lam rho hcompat i; omega)]
      by_cases hcol : (addCorner lam rho hcompat i.castSucc).2 = (remCorner lam rho i).2 + 1
      · by_cases hs : i.castSucc ∈ S <;> simp [hcol, hs]
      · simp only [hcol, false_and, ↓reduceIte]; split_ifs
        · exact ptBinomT_eq_one_of_lt t (by
            simp only [ptO_def, ptI_def, ptLR_fst, ptUL_fst]
            have := remCorner_snd_lt_addCorner_snd lam rho hcompat i; omega)
        · rfl
    rw [Finset.prod_congr rfl hinner, ← Finset.prod_filter]
    congr 1; ext i; simp [betaSet, and_assoc]
  have hN3 : (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1),
      ptBinomT t (ptR lam rho r) (ptO lam rho hcompat j)) =
      ∏ r ∈ R.filter (fun r => r.succ ∉ S),
        ptBinomT t (ptR lam rho r) (ptO lam rho hcompat r.succ) := by
    have hinner : ∀ r ∈ R, (∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1),
        ptBinomT t (ptR lam rho r) (ptO lam rho hcompat j)) =
        if r.succ ∉ S then ptBinomT t (ptR lam rho r) (ptO lam rho hcompat r.succ)
        else 1 := fun r _ =>
      (prod_filter_singleton_or_one _ r.succ _ fun j hj hne => ptBinomT_eq_one_of_lt t (by
        simp only [ptR_def, ptO_def, ptLR_fst]
        have : (addCorner lam rho hcompat j).2 < (addCorner lam rho hcompat r.succ).2 :=
          addCorner_snd_strictAnti lam rho hcompat
            (lt_of_le_of_ne (Finset.mem_filter.mp hj).2 (Ne.symm hne))
        have := addCorner_snd_le_remCorner_snd lam rho hcompat r; omega)).trans
      (by by_cases hs : r.succ ∉ S <;> simp [hs])
    rw [Finset.prod_congr rfl hinner, ← Finset.prod_filter]
  have hD3 : (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1),
      ptBinomT t (ptR lam rho r) (ptI lam rho i)) =
      ∏ i ∈ betaSet lam rho hcompat R,
        if h : 0 < i.1 then
          if (⟨i.1 - 1, by omega⟩ : Fin (remCount lam rho)) ∈ R then
            ptBinomT t (ptR lam rho ⟨i.1 - 1, by omega⟩) (ptI lam rho i)
          else 1
        else 1 := by
    rw [show (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1),
          ptBinomT t (ptR lam rho r) (ptI lam rho i)) =
        ∏ i ∈ Rᶜ, ∏ r ∈ R.filter (fun r => r.1 < i.1),
          ptBinomT t (ptR lam rho r) (ptI lam rho i) by
      simp only [Finset.prod_filter]; exact Finset.prod_comm]
    have hinner : ∀ i ∈ Rᶜ, (∏ r ∈ R.filter (fun r => r.1 < i.1),
        ptBinomT t (ptR lam rho r) (ptI lam rho i)) =
        if (addCorner lam rho hcompat i.castSucc).2 = (remCorner lam rho i).2 + 1 then
          if h : 0 < i.1 then
            if (⟨i.1 - 1, by omega⟩ : Fin (remCount lam rho)) ∈ R then
              ptBinomT t (ptR lam rho ⟨i.1 - 1, by omega⟩) (ptI lam rho i)
            else 1
          else 1
        else 1 := fun i _ => by
      by_cases hi0 : 0 < i.1
      · set p : Fin (remCount lam rho) := ⟨i.1 - 1, by omega⟩
        have hplt : p.1 < i.1 := by simp [p]; omega
        rw [prod_filter_singleton_or_one _ p _ fun r hr hne => ptBinomT_eq_one_of_lt t (by
          simp only [ptR_def, ptI_def, ptLR_fst, ptUL_fst]
          have h1 : (remCorner lam rho p).2 < (remCorner lam rho r).2 :=
            remCorner_snd_strictAnti lam rho (lt_of_le_of_ne (by
              have := (Finset.mem_filter.mp hr).2; change r.1 ≤ p.1; simp [p]; omega) hne)
          have h2 : (remCorner lam rho i).2 < (remCorner lam rho p).2 :=
            remCorner_snd_strictAnti lam rho (show p < i from hplt)
          omega)]
        by_cases hcol : (addCorner lam rho hcompat i.castSucc).2 = (remCorner lam rho i).2 + 1
        · have hmem : p ∈ R.filter (fun r => r.1 < i.1) ↔ p ∈ R := by
            rw [Finset.mem_filter]; exact ⟨(·.1), fun h => ⟨h, hplt⟩⟩
          rw [if_congr hmem rfl rfl]; simp only [hcol, hi0, ↓reduceIte, ↓reduceDIte]; rfl
        · simp only [hcol, ↓reduceIte]; split_ifs
          · exact ptBinomT_eq_one_of_lt t (by
              simp only [ptR_def, ptI_def, ptLR_fst, ptUL_fst]
              have h1 := addCorner_snd_le_remCorner_snd lam rho hcompat p
              have h2 := remCorner_snd_lt_addCorner_snd lam rho hcompat i
              rw [show p.succ = i.castSucc from Fin.ext (by simp [p]; omega)] at h1; omega)
          · rfl
      · rw [Finset.filter_eq_empty_iff.mpr fun r _ => by omega, Finset.prod_empty]; simp [hi0]
    rw [Finset.prod_congr rfl hinner, ← Finset.prod_filter]; rfl
  rw [hN1, hN2, hN3, hN4, hD1, hD2, hD3, hD4, mul_one, mul_one, one_mul, one_mul, mul_one,
    hallLittlewoodZeta_def]

/-- Exact algebraic evaluation of `fwdProbReducedIdx ... q 0` (repaired Lemma 6.1, eq. (6.1)). -/
theorem fwdProbReducedIdx_q_zero {K : Type*} [Field K] (q : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) {R : Finset (Fin (remCount lam rho))}
    {S : Finset (Fin (remCount lam rho + 1))} (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    fwdProbReducedIdx lam rho hcompat R S q 0 =
      if (∀ i : Fin (remCount lam rho), 0 ≤ balDiff R S i.1) ∧
          shiftSet R S ⊆ alphaSet lam rho hcompat R then
        qWhittakerFormula q lam rho hcompat R S
      else 0 := by
  rw [fwdProbReducedIdx_eq, zetaReducedIdx_q_zero,
    if_congr (tauExpT_eq_zero_iff lam rho hcompat hcard).symm rfl rfl]
  split_ifs with ht0
  · rw [ht0, pow_zero, mul_one, tauExpQ_of_tauExpT_eq_zero lam rho hcompat hcard ht0,
      ← Finset.prod_pow_eq_pow_sum, qWhittakerFormula_def, mul_comm]
  · rw [zero_pow ht0, mul_zero, zero_mul]

/-- Exact algebraic evaluation of `fwdProbReducedIdx ... 0 t` (repaired Lemma 6.3, eq. (6.2)). -/
theorem fwdProbReducedIdx_zero_t {K : Type*} [Field K] (t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) {R : Finset (Fin (remCount lam rho))}
    {S : Finset (Fin (remCount lam rho + 1))} (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    fwdProbReducedIdx lam rho hcompat R S 0 t =
      if (∀ i : Fin (remCount lam rho), 0 ≤ balDiff Rᶜ Sᶜ i.1) ∧
          shiftSet Rᶜ Sᶜ ⊆ betaSet lam rho hcompat R then
        hallLittlewoodFormula t lam rho hcompat R S
      else 0 := by
  rw [fwdProbReducedIdx_eq, zetaReducedIdx_zero_t,
    if_congr (tauExpQ_eq_zero_iff lam rho hcompat hcard).symm rfl rfl]
  split_ifs with hq0
  · rw [hq0, pow_zero, one_mul, tauExpT_of_tauExpQ_eq_zero lam rho hcompat hcard hq0,
      ← Finset.prod_pow_eq_pow_sum, hallLittlewoodFormula_def, mul_comm]
  · rw [zero_pow hq0, zero_mul, zero_mul]

private theorem continuousAt_zetaReducedIdx_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    ContinuousAt (fun p : ℝ × ℝ => zetaReducedIdx lam rho hcompat R S p.1 p.2) (q, t) := by
  have h := zetaProd_prop lam rho hcompat (M := ℝ × ℝ → ℝ)
    (fun F => ContinuousAt F (q, t) ∧ 0 < F (q, t))
    ⟨continuousAt_const, zero_lt_one⟩
    (fun _ _ ha hb => ⟨ha.1.mul hb.1, mul_pos ha.2 hb.2⟩)
    (fun _ _ ha hb => ⟨ha.1.div hb.1 (ne_of_gt hb.2), div_pos ha.2 hb.2⟩)
    (ptO lam rho hcompat) (ptR lam rho) R S (isInterlacedPtPair_fwd lam rho hcompat)
    (fun p₁ p₂ p => ptBinom p.1 p.2 p₁ p₂) fun hpt =>
      ⟨(continuous_const.sub ((continuous_fst.pow _).mul (continuous_snd.pow _))).continuousAt,
        ptBinom_pos_of_Ico hq ht hpt⟩
  have heq : zetaProd (fun p₁ p₂ (p : ℝ × ℝ) => ptBinom p.1 p.2 p₁ p₂) (ptO lam rho hcompat)
      (ptO lam rho hcompat) (ptR lam rho) (ptI lam rho) R S =
      fun p => zetaReducedIdx lam rho hcompat R S p.1 p.2 := by
    funext p; rw [zetaReducedIdx_eq, zetaProd_eq, zetaProd_eq]
    simp only [Pi.div_apply, Pi.mul_apply, Finset.prod_apply]
  exact heq ▸ h.1

/-- Exact limit of `ζ_{R, S}[q, t]` as `t → 0⁺` for fixed `q ∈ (0, 1)`. -/
theorem tendsto_zetaIdx_qWhittaker {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    Tendsto (fun t : ℝ => zetaIdx q t lam rho hcompat R S) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (qWhittakerZeta q lam rho hcompat R S)) := by
  have hc : ContinuousAt (fun t : ℝ => zetaReducedIdx lam rho hcompat R S q t) 0 :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => zetaReducedIdx lam rho hcompat R S p.1 p.2)
      (f := fun t : ℝ => (q, t))
      (continuousAt_zetaReducedIdx_of_Ico ⟨hq.1.le, hq.2⟩ ⟨le_rfl, zero_lt_one⟩
        lam rho hcompat R S)
      (continuous_const.prodMk continuous_id).continuousAt
  have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
  rw [zetaReducedIdx_q_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (zetaIdx_eq_zetaReducedIdx lam rho hcompat R S (ne_of_gt hq.1) (ne_of_gt ht.1)).symm

/-- Exact limit of `ζ_{R, S}[q, t]` as `q → 0⁺` for fixed `t ∈ (0, 1)`. -/
theorem tendsto_zetaIdx_hallLittlewood {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    Tendsto (fun q : ℝ => zetaIdx q t lam rho hcompat R S) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (hallLittlewoodZeta t lam rho hcompat R S)) := by
  have hc : ContinuousAt (fun q : ℝ => zetaReducedIdx lam rho hcompat R S q t) 0 :=
    ContinuousAt.comp (g := fun p : ℝ × ℝ => zetaReducedIdx lam rho hcompat R S p.1 p.2)
      (f := fun q : ℝ => (q, t))
      (continuousAt_zetaReducedIdx_of_Ico ⟨le_rfl, zero_lt_one⟩ ⟨ht.1.le, ht.2⟩
        lam rho hcompat R S)
      (continuous_id.prodMk continuous_const).continuousAt
  have hq := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioo (0 : ℝ) 1))
  rw [zetaReducedIdx_zero_t] at hq
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  exact (zetaIdx_eq_zetaReducedIdx lam rho hcompat R S (ne_of_gt hq.1) (ne_of_gt ht.1)).symm

/-- Repaired Lemma 6.1 (`$q$`-Whittaker specialization `t → 0⁺`, eq. (6.1)): for fixed `q ∈ (0, 1)`,
`lim_{t → 0⁺} p_{R, S}[q, t]` vanishes outside `(∀ i, 0 ≤ balDiff R S i) ∧ shift(R, S) ⊆ α` and
equals `qWhittakerFormula` on that exact support. -/
theorem tendsto_fwdProbIdx_qWhittaker {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) {R : Finset (Fin (remCount lam rho))}
    {S : Finset (Fin (remCount lam rho + 1))} (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    Tendsto (fun t : ℝ => fwdProbIdx q t lam rho hcompat R S) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (if (∀ i : Fin (remCount lam rho), 0 ≤ balDiff R S i.1) ∧
            shiftSet R S ⊆ alphaSet lam rho hcompat R then
          qWhittakerFormula q lam rho hcompat R S
        else 0)) := by
  have htau :
      Tendsto (fun t : ℝ => q ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S)
        (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 (q ^ tauExpQ lam rho hcompat R S * (0 : ℝ) ^ tauExpT lam rho hcompat R S)) :=
    ((continuous_const.mul (continuous_pow _)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul := htau.mul (tendsto_zetaIdx_qWhittaker hq lam rho hcompat R S)
  rw [← zetaReducedIdx_q_zero, ← fwdProbReducedIdx_eq,
    fwdProbReducedIdx_q_zero q lam rho hcompat hcard] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [fwdProbIdx_eq_tauIdx_mul_zetaIdx (ne_of_gt hq.1) (ne_of_gt ht.1),
    tauIdx_eq_pow lam rho hcompat (ne_of_gt hq.1) (ne_of_gt ht.1) hcard]

/-- Repaired Lemma 6.3 (Hall--Littlewood specialization `q → 0⁺`, eq. (6.2)): for fixed
`t ∈ (0, 1)`, `lim_{q → 0⁺} p_{R, S}[q, t]` vanishes outside
`(∀ i, 0 ≤ balDiff Rᶜ Sᶜ i) ∧ shift(Rᶜ, Sᶜ) ⊆ β` and equals `hallLittlewoodFormula` on that exact
support. -/
theorem tendsto_fwdProbIdx_hallLittlewood {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) {R : Finset (Fin (remCount lam rho))}
    {S : Finset (Fin (remCount lam rho + 1))} (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    Tendsto (fun q : ℝ => fwdProbIdx q t lam rho hcompat R S) (𝓝[Ioo (0 : ℝ) 1] 0)
      (𝓝 (if (∀ i : Fin (remCount lam rho), 0 ≤ balDiff Rᶜ Sᶜ i.1) ∧
            shiftSet Rᶜ Sᶜ ⊆ betaSet lam rho hcompat R then
          hallLittlewoodFormula t lam rho hcompat R S
        else 0)) := by
  have htau :
      Tendsto (fun q : ℝ => q ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S)
        (𝓝[Ioo (0 : ℝ) 1] 0)
        (𝓝 ((0 : ℝ) ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S)) :=
    (((continuous_pow _).mul continuous_const).tendsto 0).mono_left nhdsWithin_le_nhds
  have hmul := htau.mul (tendsto_zetaIdx_hallLittlewood ht lam rho hcompat R S)
  rw [← zetaReducedIdx_zero_t, ← fwdProbReducedIdx_eq,
    fwdProbReducedIdx_zero_t t lam rho hcompat hcard] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [fwdProbIdx_eq_tauIdx_mul_zetaIdx (ne_of_gt hq.1) (ne_of_gt ht.1),
    tauIdx_eq_pow lam rho hcompat (ne_of_gt hq.1) (ne_of_gt ht.1) hcard]

private theorem tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical induction s using Finset.induction with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem nhdsWithin_Ioo_zero_neBot : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot :=
  mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo (zero_ne_one' ℝ)]; exact ⟨le_rfl, zero_le_one⟩)

/-- The `$q$`-Whittaker transition weights sum to `1` over `k`-subsets `S` for `q ∈ (0, 1)`. -/
theorem sum_qWhittaker_eq_one {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) {k : ℕ} {R : Finset (Fin (remCount lam rho))}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    ∑ S ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
      (if (∀ i : Fin (remCount lam rho), 0 ≤ balDiff R S i.1) ∧
          shiftSet R S ⊆ alphaSet lam rho hcompat R then
        qWhittakerFormula q lam rho hcompat R S
      else 0) = 1 := by
  have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := nhdsWithin_Ioo_zero_neBot
  have h1 := tendsto_sum_finset
    ((Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k) fun S hS => by
      have hcard : S.card = R.card ∨ S.card = R.card + 1 := by
        have hSc := (Finset.mem_powersetCard.mp hS).2
        rcases hR with h | ⟨hk, h⟩ <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      exact tendsto_fwdProbIdx_qWhittaker hq lam rho hcompat hcard
  have h2 : Tendsto (fun t : ℝ =>
      ∑ S ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
        fwdProbIdx q t lam rho hcompat R S) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (sum_fwdProbIdx_eq_one (isGenericQT_real_Ioo hq.1 hq.2 ht.1 ht.2)
        lam rho hcompat hR).symm
  exact tendsto_nhds_unique h1 h2

/-- The Hall--Littlewood transition weights sum to `1` over `k`-subsets `S` for `t ∈ (0, 1)`. -/
theorem sum_hallLittlewood_eq_one {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) {k : ℕ} {R : Finset (Fin (remCount lam rho))}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    ∑ S ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
      (if (∀ i : Fin (remCount lam rho), 0 ≤ balDiff Rᶜ Sᶜ i.1) ∧
          shiftSet Rᶜ Sᶜ ⊆ betaSet lam rho hcompat R then
        hallLittlewoodFormula t lam rho hcompat R S
      else 0) = 1 := by
  have : (𝓝[Ioo (0 : ℝ) 1] (0 : ℝ)).NeBot := nhdsWithin_Ioo_zero_neBot
  have h1 := tendsto_sum_finset
    ((Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k) fun S hS => by
      have hcard : S.card = R.card ∨ S.card = R.card + 1 := by
        have hSc := (Finset.mem_powersetCard.mp hS).2
        rcases hR with h | ⟨hk, h⟩ <;> [exact Or.inl (by omega); exact Or.inr (by omega)]
      exact tendsto_fwdProbIdx_hallLittlewood ht lam rho hcompat hcard
  have h2 : Tendsto (fun q : ℝ =>
      ∑ S ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
        fwdProbIdx q t lam rho hcompat R S) (𝓝[Ioo (0 : ℝ) 1] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with q hq
      exact (sum_fwdProbIdx_eq_one (isGenericQT_real_Ioo hq.1 hq.2 ht.1 ht.2)
        lam rho hcompat hR).symm
  exact tendsto_nhds_unique h1 h2

/-! ### 4. Dual Column Insertion Limits (`t → ∞` and `q → ∞`, Remark 6.4) -/

private theorem tendsto_inv_atTop_nhdsWithin_Ioo :
    Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[Ioo (0 : ℝ) 1] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero, by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact ⟨inv_pos.mpr (lt_trans zero_lt_one hx), inv_lt_one_of_one_lt₀ hx⟩⟩

private theorem transpose_quad_valid {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    have hcompat := isCompatiblePair_transpose (isCompatiblePair_of_mem_DSetUnion hmu)
    IsValidLocalQuad rho.transpose lam.transpose mu.transpose nu.transpose ∧
      ((addIdxOf rho.transpose lam.transpose nu.transpose hcompat).card =
          (remIdxOf rho.transpose lam.transpose mu.transpose).card ∨
        (addIdxOf rho.transpose lam.transpose nu.transpose hcompat).card =
          (remIdxOf rho.transpose lam.transpose mu.transpose).card + 1) := by
  have hm := mem_DSetUnion.mp (mem_DSetUnion_transpose.mpr hmu)
  have hn := mem_USet.mp (mem_USet_transpose.mpr hnu)
  have hstrips : rho.transpose.InterlacedBy mu.transpose ∧
      lam.transpose.IsVerticalStrip mu.transpose ∧
      ((remIdxOf rho.transpose lam.transpose mu.transpose).card = k ∨
        (k ≠ 0 ∧ (remIdxOf rho.transpose lam.transpose mu.transpose).card = k - 1)) := by
    rcases hm with h1 | ⟨hk, h2⟩
    · rcases mem_DSet.mp h1 with ⟨a, b, c⟩
      exact ⟨a, b, Or.inl (by rw [card_remIdxOf a b, c])⟩
    · rcases mem_DSet.mp h2 with ⟨a, b, c⟩
      exact ⟨a, b, Or.inr ⟨hk, by rw [card_remIdxOf a b, c]⟩⟩
  have hSc : (addIdxOf rho.transpose lam.transpose nu.transpose
      (isCompatiblePair_transpose (isCompatiblePair_of_mem_DSetUnion hmu))).card = k := by
    rw [card_addIdxOf hn.1 hn.2.1, hn.2.2]
  exact ⟨(isValidLocalQuad_iff _ _ _ _).mpr ⟨hstrips.1, hstrips.2.1, hn.1, hn.2.1⟩, by
    rcases hstrips.2.2 with h1 | ⟨_, h2⟩ <;> omega⟩

/-- Remark 6.4 (`$q$`-Whittaker dual column limit `t → ∞`, fixed `q > 1`):
`lim_{t → ∞} 𝒫_{λ, ρ}(μ → ν)[q, t]` equals the Hall--Littlewood specialization of the transposed
quadruple `(ρ', λ', μ', ν')` at parameter `q⁻¹`. -/
theorem tendsto_fwdProb_qWhittaker_dualCol {q : ℝ} (hq : q ∈ Ioi (1 : ℝ))
    {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    have hcompat := isCompatiblePair_transpose (isCompatiblePair_of_mem_DSetUnion hmu)
    let R' := remIdxOf rho.transpose lam.transpose mu.transpose
    let S' := addIdxOf rho.transpose lam.transpose nu.transpose hcompat
    Tendsto (fun t : ℝ => fwdProb q t lam rho mu nu) atTop
      (𝓝 (if (∀ i : Fin (remCount rho.transpose lam.transpose), 0 ≤ balDiff R'ᶜ S'ᶜ i.1) ∧
            shiftSet R'ᶜ S'ᶜ ⊆ betaSet rho.transpose lam.transpose hcompat R' then
          hallLittlewoodFormula q⁻¹ rho.transpose lam.transpose hcompat R' S'
        else 0)) := by
  obtain ⟨hv, hcard⟩ := transpose_quad_valid hmu hnu
  have hqinv : q⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (lt_trans zero_lt_one hq), inv_lt_one_of_one_lt₀ hq⟩
  refine ((tendsto_fwdProbIdx_hallLittlewood hqinv rho.transpose lam.transpose _ hcard).comp
    tendsto_inv_atTop_nhdsWithin_Ioo).congr fun t => ?_
  have htr : fwdProb q t lam rho mu nu =
      fwdProb t⁻¹ q⁻¹ rho.transpose lam.transpose mu.transpose nu.transpose := by
    simpa [inv_inv] using fwdProb_inv_eq_transpose q⁻¹ t⁻¹ lam rho mu nu
  rw [htr, fwdProb_def]; simp only [Function.comp_def, hv, ↓reduceDIte]

/-- Remark 6.4 (Hall--Littlewood dual column limit `q → ∞`, fixed `t > 1`):
`lim_{q → ∞} 𝒫_{λ, ρ}(μ → ν)[q, t]` equals the `$q$`-Whittaker specialization of the transposed
quadruple `(ρ', λ', μ', ν')` at parameter `t⁻¹`. -/
theorem tendsto_fwdProb_hallLittlewood_dualCol {t : ℝ} (ht : t ∈ Ioi (1 : ℝ))
    {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    have hcompat := isCompatiblePair_transpose (isCompatiblePair_of_mem_DSetUnion hmu)
    let R' := remIdxOf rho.transpose lam.transpose mu.transpose
    let S' := addIdxOf rho.transpose lam.transpose nu.transpose hcompat
    Tendsto (fun q : ℝ => fwdProb q t lam rho mu nu) atTop
      (𝓝 (if (∀ i : Fin (remCount rho.transpose lam.transpose), 0 ≤ balDiff R' S' i.1) ∧
            shiftSet R' S' ⊆ alphaSet rho.transpose lam.transpose hcompat R' then
          qWhittakerFormula t⁻¹ rho.transpose lam.transpose hcompat R' S'
        else 0)) := by
  obtain ⟨hv, hcard⟩ := transpose_quad_valid hmu hnu
  have htinv : t⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (lt_trans zero_lt_one ht), inv_lt_one_of_one_lt₀ ht⟩
  refine ((tendsto_fwdProbIdx_qWhittaker htinv rho.transpose lam.transpose _ hcard).comp
    tendsto_inv_atTop_nhdsWithin_Ioo).congr fun q => ?_
  have htr : fwdProb q t lam rho mu nu =
      fwdProb t⁻¹ q⁻¹ rho.transpose lam.transpose mu.transpose nu.transpose := by
    simpa [inv_inv] using fwdProb_inv_eq_transpose q⁻¹ t⁻¹ lam rho mu nu
  rw [htr, fwdProb_def]; simp only [Function.comp_def, hv, ↓reduceDIte]

end Papers.arxiv_2403_16243
