module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Hridesh Kumar, "Local
   permutation polynomials and their companions", arXiv:2408.03382,
   https://arxiv.org/abs/2408.03382, DOI: https://doi.org/10.1016/j.ffa.2025.102717. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03382.BivariateLPP
public import Papers.arxiv_2408_03382.CycleLemma
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.Fin

/-!
# Family 1 of Permutation Group Polynomials and Their Companions (Theorems 3.1 and 4.8)

This module formalizes the first family of permutation group polynomials constructed in
Hasan–Kumar (`arXiv:2408.03382`) over finite fields of order `q = 4 * 2 ^ ℓ` with `ℓ ≥ 2`:
- `family1CycleEquiv`: the exact cycle indexing bijection for the two disjoint `2k`-cycles of `b`
  (`k = 2 ^ ℓ`),
- `family1AFin`, `family1BFin`, `family1A`, `family1B`, `family1Group`: the generators and
  subgroup `G₁ = ⟨a, b⟩ ≤ S_q`,
- `family1Group_spec`: Theorem 3.1 proving `G₁ = {b^j * a^i}`, `|G₁| = q`, and
  that every non-identity element of `G₁` is fixed-point-free,
- `family1Group_not_abelian` and `family1Group_card_orderTwo`: non-abelianness and exact count
  (`3`) of order-`2` elements in `G₁` (used in Remark 3.4 and Theorem 3.5),
- `IsFamily1Poly` and `exists_family1Poly`: predicate and existence of Family 1 LPPs,
- `hasCompanion_family1`: Theorem 4.8, proving that every Family 1 permutation
  group polynomial admits a companion via the explicit piecewise permutation `h`.
-/

namespace Papers.arxiv_2408_03382

public section

section ArithmeticHelpers

private lemma fin2_cases (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma four_le_two_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 4 ≤ 2 ^ ℓ :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by norm_num) hℓ

private lemma four_dvd_two_pow {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 4 ∣ 2 ^ ℓ := by
  refine ⟨2 ^ (ℓ - 2), ?_⟩
  have h : ℓ = (ℓ - 2) + 2 := by omega
  conv_lhs => rw [h, pow_add]
  ring

private lemma two_pow_mod_four {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 2 ^ ℓ % 4 = 0 :=
  Nat.mod_eq_zero_of_dvd (four_dvd_two_pow hℓ)

private lemma mul_succ_mod_two_mul {k p : ℕ} (hk : 0 < k) (hp : p < 2 * k) :
    ((k + 1) * p) % (2 * k) = if p % 2 = 0 then p else if p < k then p + k else p - k := by
  split_ifs with hev hlt
  · have h1 : (k + 1) * p = p + (2 * k) * (p / 2) := by
      have hp2 : p = 2 * (p / 2) := by omega
      nlinarith
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  · have h1 : (k + 1) * p = (p + k) + (2 * k) * (p / 2) := by
      have hp2 : p = 2 * (p / 2) + 1 := by omega
      nlinarith
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have h1 : (k + 1) * p = (p - k) + (2 * k) * (p / 2 + 1) := by
      have hp2 : p = 2 * (p / 2) + 1 := by omega
      have hsub : p - k + k = p := by omega
      nlinarith
    rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end ArithmeticHelpers

section CycleBijection

private def family1CycleToVal (k : ℕ) (r : Fin 2) (p : ℕ) : ℕ :=
  if r = 0 then
    if p < k then
      if p % 2 = 0 then p else 2 * p + 2 * k - 4
    else if p < 2 * k - 2 then
      if p % 2 = 0 then p else 2 * p - 2
    else if p = 2 * k - 2 then
      4 * k - 1
    else
      4 * k - 4
  else
    if p < k then
      if p % 2 = 0 then p + 1 else 2 * p + 2 * k - 1
    else if p < 2 * k - 2 then
      if p % 2 = 0 then p + 1 else 2 * p - 3
    else if p = 2 * k - 2 then
      4 * k - 2
    else
      4 * k - 5

private def family1CycleInv (k x : ℕ) : Fin 2 × ℕ :=
  if x < 2 * k - 2 then
    if x % 2 = 0 then (0, x) else (1, x - 1)
  else if x = 4 * k - 5 then (1, 2 * k - 1)
  else if x = 4 * k - 4 then (0, 2 * k - 1)
  else if x = 4 * k - 3 then (1, k - 1)
  else if x = 4 * k - 2 then (1, 2 * k - 2)
  else if x = 4 * k - 1 then (0, 2 * k - 2)
  else if x % 4 = 0 then (0, x / 2 + 1)
  else if x % 4 = 1 then (1, (x + 1 - 2 * k) / 2)
  else if x % 4 = 2 then (0, (x + 4 - 2 * k) / 2)
  else (1, (x + 3) / 2)

private lemma family1CycleToVal_lt {k : ℕ} (hk : 4 ≤ k) (r : Fin 2) {p : ℕ} (hp : p < 2 * k) :
    family1CycleToVal k r p < 2 * (2 * k) := by
  unfold family1CycleToVal
  split_ifs <;> omega

private lemma family1CycleInv_snd_lt {k : ℕ} (hk : 4 ≤ k) {x : ℕ} (hx : x < 2 * (2 * k)) :
    (family1CycleInv k x).2 < 2 * k := by
  unfold family1CycleInv
  split_ifs <;> dsimp only <;> omega

private lemma family1CycleInv_left_zero {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    {p : ℕ} (hp : p < 2 * k) :
    family1CycleInv k (family1CycleToVal k 0 p) = (0, p) := by
  by_cases h1 : p < k
  · by_cases h2 : p % 2 = 0
    · have hv : family1CycleToVal k 0 p = p := by
        unfold family1CycleToVal; simp only [↓reduceIte, h1, h2]
      rw [hv]; unfold family1CycleInv
      simp only [show p < 2 * k - 2 by omega, h2, ↓reduceIte]
    · have hv : family1CycleToVal k 0 p = 2 * p + 2 * k - 4 := by
        unfold family1CycleToVal; simp only [↓reduceIte, h1, h2]
      rw [hv]; unfold family1CycleInv
      have hm2 : (2 * p + 2 * k - 4) % 4 = 2 := by omega
      simp only [show ¬(2 * p + 2 * k - 4 < 2 * k - 2) by omega,
        show 2 * p + 2 * k - 4 ≠ 4 * k - 5 by omega,
        show 2 * p + 2 * k - 4 ≠ 4 * k - 4 by omega,
        show 2 * p + 2 * k - 4 ≠ 4 * k - 3 by omega,
        show 2 * p + 2 * k - 4 ≠ 4 * k - 2 by omega,
        show 2 * p + 2 * k - 4 ≠ 4 * k - 1 by omega,
        hm2, ↓reduceIte]
      norm_num
      omega
  · by_cases h2 : p < 2 * k - 2
    · by_cases h3 : p % 2 = 0
      · have hv : family1CycleToVal k 0 p = p := by
          unfold family1CycleToVal; simp only [↓reduceIte, h1, h2, h3]
        rw [hv]; unfold family1CycleInv
        simp only [h2, h3, ↓reduceIte]
      · have hv : family1CycleToVal k 0 p = 2 * p - 2 := by
          unfold family1CycleToVal; simp only [↓reduceIte, h1, h2, h3]
        rw [hv]; unfold family1CycleInv
        simp only [show ¬(2 * p - 2 < 2 * k - 2) by omega,
          show 2 * p - 2 ≠ 4 * k - 5 by omega,
          show 2 * p - 2 ≠ 4 * k - 4 by omega,
          show 2 * p - 2 ≠ 4 * k - 3 by omega,
          show 2 * p - 2 ≠ 4 * k - 2 by omega,
          show 2 * p - 2 ≠ 4 * k - 1 by omega,
          show (2 * p - 2) % 4 = 0 by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega)
    · by_cases h3 : p = 2 * k - 2
      · have hv : family1CycleToVal k 0 p = 4 * k - 1 := by
          unfold family1CycleToVal
          rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
        rw [hv]; unfold family1CycleInv
        simp only [show ¬(4 * k - 1 < 2 * k - 2) by omega,
          show 4 * k - 1 ≠ 4 * k - 5 by omega,
          show 4 * k - 1 ≠ 4 * k - 4 by omega,
          show 4 * k - 1 ≠ 4 * k - 3 by omega,
          show 4 * k - 1 ≠ 4 * k - 2 by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega)
      · have hv : family1CycleToVal k 0 p = 4 * k - 4 := by
          unfold family1CycleToVal; simp only [↓reduceIte, h1, h2, h3]
        rw [hv]; unfold family1CycleInv
        simp only [show ¬(4 * k - 4 < 2 * k - 2) by omega,
          show 4 * k - 4 ≠ 4 * k - 5 by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega)

private lemma family1CycleInv_left_one {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    {p : ℕ} (hp : p < 2 * k) :
    family1CycleInv k (family1CycleToVal k 1 p) = (1, p) := by
  by_cases h1 : p < k
  · by_cases h2 : p % 2 = 0
    · have hv : family1CycleToVal k 1 p = p + 1 := by
        unfold family1CycleToVal; simp only [Fin.reduceEq, ↓reduceIte, h1, h2]
      rw [hv]; unfold family1CycleInv
      simp only [show p + 1 < 2 * k - 2 by omega, show (p + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      exact Prod.ext rfl (by omega)
    · have hv : family1CycleToVal k 1 p = 2 * p + 2 * k - 1 := by
        unfold family1CycleToVal; simp only [Fin.reduceEq, ↓reduceIte, h1, h2]
      rw [hv]; unfold family1CycleInv
      by_cases hpk : p = k - 1
      · have hval : 2 * p + 2 * k - 1 = 4 * k - 3 := by omega
        rw [hval]
        simp only [show ¬(4 * k - 3 < 2 * k - 2) by omega,
          show 4 * k - 3 ≠ 4 * k - 5 by omega,
          show 4 * k - 3 ≠ 4 * k - 4 by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega)
      · have hm1 : (2 * p + 2 * k - 1) % 4 = 1 := by omega
        simp only [show ¬(2 * p + 2 * k - 1 < 2 * k - 2) by omega,
          show 2 * p + 2 * k - 1 ≠ 4 * k - 5 by omega,
          show 2 * p + 2 * k - 1 ≠ 4 * k - 4 by omega,
          show 2 * p + 2 * k - 1 ≠ 4 * k - 3 by omega,
          show 2 * p + 2 * k - 1 ≠ 4 * k - 2 by omega,
          show 2 * p + 2 * k - 1 ≠ 4 * k - 1 by omega,
          hm1, ↓reduceIte]
        norm_num
        omega
  · by_cases h2 : p < 2 * k - 2
    · by_cases h3 : p % 2 = 0
      · have hv : family1CycleToVal k 1 p = p + 1 := by
          unfold family1CycleToVal; simp only [Fin.reduceEq, ↓reduceIte, h1, h2, h3]
        rw [hv]; unfold family1CycleInv
        simp only [show p + 1 < 2 * k - 2 by omega, show (p + 1) % 2 ≠ 0 by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega)
      · have hv : family1CycleToVal k 1 p = 2 * p - 3 := by
          unfold family1CycleToVal; simp only [Fin.reduceEq, ↓reduceIte, h1, h2, h3]
        rw [hv]; unfold family1CycleInv
        simp only [show ¬(2 * p - 3 < 2 * k - 2) by omega,
          show 2 * p - 3 ≠ 4 * k - 5 by omega,
          show 2 * p - 3 ≠ 4 * k - 4 by omega,
          show 2 * p - 3 ≠ 4 * k - 3 by omega,
          show 2 * p - 3 ≠ 4 * k - 2 by omega,
          show 2 * p - 3 ≠ 4 * k - 1 by omega,
          show (2 * p - 3) % 4 ≠ 0 by omega,
          show (2 * p - 3) % 4 ≠ 1 by omega,
          show (2 * p - 3) % 4 ≠ 2 by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega)
    · by_cases h3 : p = 2 * k - 2
      · have hv : family1CycleToVal k 1 p = 4 * k - 2 := by
          unfold family1CycleToVal
          rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right h1,
            ite_eq_right h2, ite_eq_left h3]
        rw [hv]; unfold family1CycleInv
        simp only [show ¬(4 * k - 2 < 2 * k - 2) by omega,
          show 4 * k - 2 ≠ 4 * k - 5 by omega,
          show 4 * k - 2 ≠ 4 * k - 4 by omega,
          show 4 * k - 2 ≠ 4 * k - 3 by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega)
      · have hv : family1CycleToVal k 1 p = 4 * k - 5 := by
          unfold family1CycleToVal; simp only [Fin.reduceEq, ↓reduceIte, h1, h2, h3]
        rw [hv]; unfold family1CycleInv
        simp only [show ¬(4 * k - 5 < 2 * k - 2) by omega, ↓reduceIte]
        exact Prod.ext rfl (by omega)

private lemma family1CycleInv_right {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    {x : ℕ} (hx : x < 2 * (2 * k)) :
    family1CycleToVal k (family1CycleInv k x).1 (family1CycleInv k x).2 = x := by
  unfold family1CycleInv
  split_ifs <;>
    (dsimp only; unfold family1CycleToVal; simp only [↓reduceIte, Fin.reduceEq];
      split_ifs <;> omega)

/-- Exact cycle bijection `Fin 2 × Fin (2 * 2 ^ ℓ) ≃ Fin (2 * (2 * 2 ^ ℓ))` indexing the two
disjoint `2k`-cycles of the generator `b` in Theorem 3.1. -/
def family1CycleEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Fin 2 × Fin (2 * 2 ^ ℓ) ≃ Fin (2 * (2 * 2 ^ ℓ)) where
  toFun rp := ⟨family1CycleToVal (2 ^ ℓ) rp.1 rp.2.val,
    family1CycleToVal_lt (four_le_two_pow hℓ) rp.1 rp.2.isLt⟩
  invFun x := ((family1CycleInv (2 ^ ℓ) x.val).1,
    ⟨(family1CycleInv (2 ^ ℓ) x.val).2, family1CycleInv_snd_lt (four_le_two_pow hℓ) x.isLt⟩)
  left_inv rp := by
    rcases rp with ⟨r, p⟩
    have hinv : family1CycleInv (2 ^ ℓ) (family1CycleToVal (2 ^ ℓ) r p.val) = (r, p.val) := by
      rcases fin2_cases r with rfl | rfl
      · exact family1CycleInv_left_zero (four_le_two_pow hℓ) (two_pow_mod_four hℓ) p.isLt
      · exact family1CycleInv_left_one (four_le_two_pow hℓ) (two_pow_mod_four hℓ) p.isLt
    have h1 : (family1CycleInv (2 ^ ℓ) (family1CycleToVal (2 ^ ℓ) r p.val)).1 = r :=
      congrArg Prod.fst hinv
    have h2 : (family1CycleInv (2 ^ ℓ) (family1CycleToVal (2 ^ ℓ) r p.val)).2 = p.val :=
      congrArg Prod.snd hinv
    exact Prod.ext h1 (Fin.ext h2)
  right_inv x :=
    Fin.ext (family1CycleInv_right (four_le_two_pow hℓ) (two_pow_mod_four hℓ) x.isLt)

end CycleBijection

section FinGenerators

/-- The involution `a = (0, 1)(2, 3)⋯(4k - 2, 4k - 1)` on `Fin (2 * (2 * 2 ^ ℓ))` for Family 1. -/
def family1AFin {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))) :=
  pairSwapPerm (2 * 2 ^ ℓ)

/-- The two-cycle permutation `b` on `Fin (2 * (2 * 2 ^ ℓ))` from Theorem 3.1. -/
def family1BFin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))) :=
  twoCyclePerm (by positivity) (family1CycleEquiv hℓ)

/-- `family1BFin` equals the product of its two disjoint `2k`-cycles via `List.formPerm`. -/
theorem family1BFin_eq_formPerm_mul {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    family1BFin hℓ =
      (List.ofFn (fun p : Fin (2 * 2 ^ ℓ) ↦ family1CycleEquiv hℓ (0, p))).formPerm *
        (List.ofFn (fun p : Fin (2 * 2 ^ ℓ) ↦ family1CycleEquiv hℓ (1, p))).formPerm :=
  twoCyclePerm_eq_formPerm_mul (by positivity) (family1CycleEquiv hℓ)

private lemma family1AFin_apply_val {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    (r : Fin 2) {p : ℕ} (hp : p < 2 * k) :
    (if family1CycleToVal k r p % 2 = 0 then family1CycleToVal k r p + 1
      else family1CycleToVal k r p - 1) =
    family1CycleToVal k (r + 1) (if p % 2 = 0 then p else if p < k then p + k else p - k) := by
  rcases fin2_cases r with rfl | rfl
  · change (if family1CycleToVal k 0 p % 2 = 0 then family1CycleToVal k 0 p + 1
      else family1CycleToVal k 0 p - 1) =
      family1CycleToVal k 1 (if p % 2 = 0 then p else if p < k then p + k else p - k)
    unfold family1CycleToVal
    simp only [↓reduceIte, Fin.reduceEq]
    split_ifs <;> omega
  · change (if family1CycleToVal k 1 p % 2 = 0 then family1CycleToVal k 1 p + 1
      else family1CycleToVal k 1 p - 1) =
      family1CycleToVal k 0 (if p % 2 = 0 then p else if p < k then p + k else p - k)
    unfold family1CycleToVal
    simp only [↓reduceIte, Fin.reduceEq]
    split_ifs <;> omega

/-- Action of `family1AFin` in cycle coordinates: `a` swaps the two cycles of `b` and multiplies
the cycle index by `k + 1` modulo `2k`. -/
theorem family1AFin_apply_cycle {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : Fin 2) (p : Fin (2 * 2 ^ ℓ)) :
    family1AFin hℓ (family1CycleEquiv hℓ (r, p)) =
      family1CycleEquiv hℓ
        (r + 1, ⟨((2 ^ ℓ + 1) * p.val) % (2 * 2 ^ ℓ), Nat.mod_lt _ (by positivity)⟩) := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hk4 : 2 ^ ℓ % 4 = 0 := two_pow_mod_four hℓ
  have hp := p.isLt
  have hmod := mul_succ_mod_two_mul (k := 2 ^ ℓ) (p := p.val) (by omega) hp
  apply Fin.ext
  change (pairSwapPerm (2 * 2 ^ ℓ) (family1CycleEquiv hℓ (r, p))).val =
    family1CycleToVal (2 ^ ℓ) (r + 1) (((2 ^ ℓ + 1) * p.val) % (2 * 2 ^ ℓ))
  rw [hmod, ← family1AFin_apply_val hk hk4 r hp]
  by_cases hev : (family1CycleEquiv hℓ (r, p)).val % 2 = 0
  · rw [pairSwapPerm_apply_even _ hev]
    change family1CycleToVal (2 ^ ℓ) r p.val + 1 = _
    change family1CycleToVal (2 ^ ℓ) r p.val % 2 = 0 at hev
    simp only [hev, ↓reduceIte]
  · have hodd : (family1CycleEquiv hℓ (r, p)).val % 2 = 1 := by omega
    rw [pairSwapPerm_apply_odd _ hodd]
    change family1CycleToVal (2 ^ ℓ) r p.val - 1 = _
    change family1CycleToVal (2 ^ ℓ) r p.val % 2 ≠ 0 at hev
    simp only [hev, ↓reduceIte]

/-- `family1AFin` maps every element of either cycle of `family1BFin` into the opposite cycle. -/
theorem family1AFin_swap {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : Fin 2) (p : Fin (2 * 2 ^ ℓ)) :
    ((family1CycleEquiv hℓ).symm (family1AFin hℓ (family1CycleEquiv hℓ (r, p)))).1 ≠ r := by
  rw [family1AFin_apply_cycle hℓ r p, Equiv.symm_apply_apply]
  dsimp only
  rcases fin2_cases r with rfl | rfl <;> decide

/-- Commutation relation `a * b = b ^ (k + 1) * a` of Theorem 3.1. -/
theorem family1_comm_rel {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    family1AFin hℓ * family1BFin hℓ = family1BFin hℓ ^ (2 ^ ℓ + 1) * family1AFin hℓ := by
  ext x
  obtain ⟨⟨r, p⟩, rfl⟩ := (family1CycleEquiv hℓ).surjective x
  simp only [Equiv.Perm.mul_apply, family1BFin]
  rw [twoCyclePerm_apply, family1AFin_apply_cycle, family1AFin_apply_cycle, twoCyclePerm_pow_apply]
  apply congrArg (fun z ↦ (family1CycleEquiv hℓ z).val)
  refine Prod.ext rfl (Fin.ext ?_)
  dsimp only
  have h1 : ((2 ^ ℓ + 1) * ((p.val + 1) % (2 * 2 ^ ℓ))) % (2 * 2 ^ ℓ) =
      ((2 ^ ℓ + 1) * (p.val + 1)) % (2 * 2 ^ ℓ) := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  have h2 : (((2 ^ ℓ + 1) * p.val) % (2 * 2 ^ ℓ) + (2 ^ ℓ + 1)) % (2 * 2 ^ ℓ) =
      ((2 ^ ℓ + 1) * p.val + (2 ^ ℓ + 1)) % (2 * 2 ^ ℓ) :=
    Nat.mod_add_mod _ _ _
  rw [h1, h2, mul_add, mul_one]

private def family1GroupFin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Subgroup (Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ)))) :=
  Subgroup.closure ({family1AFin hℓ, family1BFin hℓ} : Set (Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ)))))

private lemma family1GroupFin_spec {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ g : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))),
      g ∈ family1GroupFin hℓ ↔
        ∃ (j : Fin (2 * 2 ^ ℓ)) (i : Fin 2), g = family1BFin hℓ ^ j.val * family1AFin hℓ ^ i.val) ∧
    (∀ (j₁ j₂ : Fin (2 * 2 ^ ℓ)) (i₁ i₂ : Fin 2),
      family1BFin hℓ ^ j₁.val * family1AFin hℓ ^ i₁.val =
        family1BFin hℓ ^ j₂.val * family1AFin hℓ ^ i₂.val → j₁ = j₂ ∧ i₁ = i₂) ∧
    Nat.card (family1GroupFin hℓ) = 2 * (2 * 2 ^ ℓ) ∧
    HasNoNonIdFixedPoints (family1GroupFin hℓ) :=
  twoCycleSubgroup_spec (by positivity) (family1CycleEquiv hℓ) (family1AFin hℓ) (2 ^ ℓ + 1)
    (pairSwapPerm_sq (2 * 2 ^ ℓ)) (family1AFin_swap hℓ) (family1_comm_rel hℓ)

private lemma family1GroupFin_not_comm {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    family1AFin hℓ * family1BFin hℓ ≠ family1BFin hℓ * family1AFin hℓ := by
  intro hcomm
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hpow : family1BFin hℓ ^ (2 ^ ℓ + 1) = family1BFin hℓ ^ 1 := by
    apply mul_right_cancel (b := family1AFin hℓ)
    rw [← family1_comm_rel hℓ, pow_one, hcomm]
  have h0 := Equiv.Perm.congr_fun hpow
    (family1CycleEquiv hℓ (0, ⟨0, by positivity⟩))
  simp only [family1BFin, twoCyclePerm_pow_apply] at h0
  have hval := congrArg (fun z : Fin 2 × Fin (2 * 2 ^ ℓ) ↦ z.2.val)
    ((family1CycleEquiv hℓ).injective h0)
  dsimp only at hval
  rw [zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma coprime_two_pow_half_succ {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Nat.Coprime (2 ^ ℓ) (2 ^ (ℓ - 1) + 1) := by
  refine Nat.Coprime.pow_left ℓ ?_
  rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
  intro hdvd
  have h2dvd : 2 ∣ 2 ^ (ℓ - 1) := dvd_pow_self 2 (by omega : ℓ - 1 ≠ 0)
  have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2dvd).mp hdvd
  omega

private lemma orderOf_family1Fin_eq_two_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (j : Fin (2 * 2 ^ ℓ)) (i : Fin 2) :
    orderOf (family1BFin hℓ ^ j.val * family1AFin hℓ ^ i.val) = 2 ↔
      (i = 0 ∧ j.val = 2 ^ ℓ) ∨ (i = 1 ∧ (j.val = 0 ∨ j.val = 2 ^ ℓ)) := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hkpos : 0 < 2 * 2 ^ ℓ := by positivity
  have hordB : orderOf (family1BFin hℓ) = 2 * 2 ^ ℓ :=
    orderOf_twoCyclePerm hkpos (family1CycleEquiv hℓ)
  have hunique := (family1GroupFin_spec hℓ).2.1
  have hhalf : 2 ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ ℓ), pow_succ']
  have hord2 : ∀ g : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))),
      orderOf g = 2 ↔ g * g = 1 ∧ g ≠ 1 := by
    intro g
    constructor
    · intro hg
      refine ⟨?_, ?_⟩
      · have hpow : g ^ orderOf g = 1 := pow_orderOf_eq_one g
        rw [hg, sq] at hpow
        exact hpow
      · intro h1; rw [h1, orderOf_one] at hg; omega
    · rintro ⟨hsq, hne⟩
      exact orderOf_eq_prime (by rwa [sq]) hne
  rw [hord2]
  rcases fin2_cases i with rfl | rfl
  · simp only [Fin.val_zero, pow_zero, mul_one, true_and,
      show (0 : Fin 2) ≠ 1 by decide, false_and, or_false]
    have hsq : family1BFin hℓ ^ j.val * family1BFin hℓ ^ j.val = 1 ↔
        2 * 2 ^ ℓ ∣ 2 * j.val := by
      rw [← pow_add, ← two_mul, orderOf_dvd_iff_pow_eq_one.symm, hordB]
    have hne : family1BFin hℓ ^ j.val ≠ 1 ↔ j.val ≠ 0 := by
      constructor
      · intro h hj; exact h (by simp [hj])
      · intro hj h1
        have h0 : family1BFin hℓ ^ j.val * family1AFin hℓ ^ (0 : Fin 2).val =
            family1BFin hℓ ^ (⟨0, hkpos⟩ : Fin (2 * 2 ^ ℓ)).val *
              family1AFin hℓ ^ (0 : Fin 2).val := by
          simpa using h1
        exact hj (congrArg Fin.val (hunique j ⟨0, hkpos⟩ 0 0 h0).1)
    rw [hsq, hne]
    constructor
    · rintro ⟨hdvd, hj0⟩
      have hd : 2 ^ ℓ ∣ j.val := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hdvd
      rcases hd with ⟨m, hm⟩
      have hjlt := j.isLt
      have hm0 : 0 < m := by
        by_contra h0
        have hm' : m = 0 := by omega
        rw [hm', mul_zero] at hm
        exact hj0 hm
      have hm1 : m = 1 := by nlinarith
      rw [hm, hm1, mul_one]
    · intro hj
      exact ⟨⟨1, by omega⟩, by omega⟩
  · simp only [Fin.val_one, pow_one, show (1 : Fin 2) ≠ 0 by decide,
      false_and, true_and, false_or]
    have hne : family1BFin hℓ ^ j.val * family1AFin hℓ ≠ 1 := by
      intro h1
      have h0 : family1BFin hℓ ^ j.val * family1AFin hℓ ^ (1 : Fin 2).val =
          family1BFin hℓ ^ (⟨0, hkpos⟩ : Fin (2 * 2 ^ ℓ)).val *
            family1AFin hℓ ^ (0 : Fin 2).val := by
        simpa using h1
      exact absurd (hunique j ⟨0, hkpos⟩ 1 0 h0).2 (by decide)
    have ha2 : family1AFin hℓ * family1AFin hℓ = 1 := pairSwapPerm_sq (2 * 2 ^ ℓ)
    rw [and_iff_left hne,
      pow_mul_sq_of_comm_rel ha2 (family1_comm_rel hℓ) j.val,
      ← orderOf_dvd_iff_pow_eq_one, hordB]
    have hfactor : j.val * (1 + (2 ^ ℓ + 1)) = 2 * (j.val * (2 ^ (ℓ - 1) + 1)) := by
      nlinarith [hhalf]
    rw [hfactor, Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)]
    rw [(coprime_two_pow_half_succ hℓ).dvd_mul_right]
    constructor
    · rintro ⟨m, hm⟩
      have hjlt := j.isLt
      have : m = 0 ∨ m = 1 := by
        by_contra h
        have : 2 ≤ m := by omega
        nlinarith
      rcases this with rfl | rfl <;> omega
    · rintro (hj | hj)
      · exact ⟨0, by omega⟩
      · exact ⟨1, by omega⟩

private lemma family1GroupFin_card_orderTwo {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Nat.card {g : family1GroupFin hℓ // orderOf g.1 = 2} = 3 := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hspec := family1GroupFin_spec hℓ
  have hmem := hspec.1
  have hunique := hspec.2.1
  let j0 : Fin (2 * 2 ^ ℓ) := ⟨0, by positivity⟩
  let jk : Fin (2 * 2 ^ ℓ) := ⟨2 ^ ℓ, by omega⟩
  let e0 : {g : family1GroupFin hℓ // orderOf g.1 = 2} :=
    ⟨⟨family1BFin hℓ ^ jk.val * family1AFin hℓ ^ (0 : Fin 2).val,
      (hmem _).mpr ⟨jk, 0, rfl⟩⟩,
      (orderOf_family1Fin_eq_two_iff hℓ jk 0).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let e1 : {g : family1GroupFin hℓ // orderOf g.1 = 2} :=
    ⟨⟨family1BFin hℓ ^ j0.val * family1AFin hℓ ^ (1 : Fin 2).val,
      (hmem _).mpr ⟨j0, 1, rfl⟩⟩,
      (orderOf_family1Fin_eq_two_iff hℓ j0 1).mpr (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
  let e2 : {g : family1GroupFin hℓ // orderOf g.1 = 2} :=
    ⟨⟨family1BFin hℓ ^ jk.val * family1AFin hℓ ^ (1 : Fin 2).val,
      (hmem _).mpr ⟨jk, 1, rfl⟩⟩,
      (orderOf_family1Fin_eq_two_iff hℓ jk 1).mpr (Or.inr ⟨rfl, Or.inr rfl⟩)⟩
  let f : Fin 3 → {g : family1GroupFin hℓ // orderOf g.1 = 2}
    | ⟨0, _⟩ => e0
    | ⟨1, _⟩ => e1
    | ⟨2, _⟩ => e2
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      have hval : (f x).1.1 = (f y).1.1 := congrArg (fun z ↦ z.1.1) hxy
      fin_cases x <;> fin_cases y
      · rfl
      · exact absurd (hunique jk j0 0 1 hval).2 (by decide)
      · exact absurd (hunique jk jk 0 1 hval).2 (by decide)
      · exact absurd (hunique j0 jk 1 0 hval).2 (by decide)
      · rfl
      · have := congrArg Fin.val (hunique j0 jk 1 1 hval).1
        dsimp only [j0, jk] at this; omega
      · exact absurd (hunique jk jk 1 0 hval).2 (by decide)
      · have := congrArg Fin.val (hunique jk j0 1 1 hval).1
        dsimp only [j0, jk] at this; omega
      · rfl
    · rintro ⟨⟨g, hg⟩, hord⟩
      rcases (hmem g).mp hg with ⟨j, i, rfl⟩
      rcases (orderOf_family1Fin_eq_two_iff hℓ j i).mp hord with ⟨rfl, hj⟩ | ⟨rfl, hj | hj⟩
      · exact ⟨0, Subtype.ext (Subtype.ext (by simp [f, e0, jk, hj]))⟩
      · exact ⟨1, Subtype.ext (Subtype.ext (by simp [f, e1, j0, hj]))⟩
      · exact ⟨2, Subtype.ext (Subtype.ext (by simp [f, e2, jk, hj]))⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

end FinGenerators

section Family1Group

private def family1Equiv {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    Fin (2 * (2 * 2 ^ ℓ)) ≃ F :=
  (finCongr (by omega : 2 * (2 * 2 ^ ℓ) = Fintype.card F)).trans c

private def family1PermMulEquiv {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))) ≃* Equiv.Perm F where
  toEquiv := (family1Equiv c hq).permCongr
  map_mul' σ τ := (family1Equiv c hq).permCongr_mul σ τ

/-- Generator `a` of the Family 1 subgroup `G₁ ≤ Equiv.Perm F` in Theorem 3.1. -/
def family1A {F : Type*} [Fintype F] {ℓ : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) : Equiv.Perm F :=
  family1PermMulEquiv c hq (family1AFin hℓ)

/-- Generator `b` of the Family 1 subgroup `G₁ ≤ Equiv.Perm F` in Theorem 3.1. -/
def family1B {F : Type*} [Fintype F] {ℓ : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) : Equiv.Perm F :=
  family1PermMulEquiv c hq (family1BFin hℓ)

/-- The Family 1 subgroup `G₁ = ⟨a, b⟩ ≤ Equiv.Perm F` of Theorem 3.1. -/
def family1Group {F : Type*} [Fintype F] {ℓ : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) : Subgroup (Equiv.Perm F) :=
  Subgroup.closure ({family1A c hℓ hq, family1B c hℓ hq} : Set (Equiv.Perm F))

private lemma family1Group_eq_map {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    family1Group c hℓ hq =
      (family1GroupFin hℓ).map (family1PermMulEquiv c hq).toMonoidHom := by
  unfold family1Group family1GroupFin family1A family1B
  rw [MonoidHom.map_closure, Set.image_pair]
  rfl

/-- Theorem 3.1: the subgroup `G₁ = ⟨a, b⟩ ≤ Equiv.Perm F` consists of all
elements `b^j * a^i` (`0 ≤ j < 2 * 2^ℓ`, `0 ≤ i ≤ 1`), has order `|F| = 4 * 2^ℓ`, and has no
non-identity fixed points. -/
theorem family1Group_spec {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    (∀ g : Equiv.Perm F, g ∈ family1Group c hℓ hq ↔
      ∃ (j : Fin (2 * 2 ^ ℓ)) (i : Fin 2),
        g = family1B c hℓ hq ^ j.val * family1A c hℓ hq ^ i.val) ∧
    Nat.card (family1Group c hℓ hq) = Fintype.card F ∧
    HasNoNonIdFixedPoints (family1Group c hℓ hq) := by
  let Φ := family1PermMulEquiv c hq
  have hmap := family1Group_eq_map c hℓ hq
  have hspec := family1GroupFin_spec hℓ
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rw [hmap, Subgroup.mem_map]
    constructor
    · rintro ⟨g₀, hg₀, rfl⟩
      rcases (hspec.1 g₀).mp hg₀ with ⟨j, i, rfl⟩
      exact ⟨j, i, by simp [family1A, family1B]⟩
    · rintro ⟨j, i, rfl⟩
      refine ⟨family1BFin hℓ ^ j.val * family1AFin hℓ ^ i.val,
        (hspec.1 _).mpr ⟨j, i, rfl⟩, ?_⟩
      simp [family1A, family1B]
  · rw [hmap]
    have heq : family1GroupFin hℓ ≃ (family1GroupFin hℓ).map Φ.toMonoidHom :=
      (Φ.subgroupMap (family1GroupFin hℓ)).toEquiv
    rw [← Nat.card_congr heq, hspec.2.2.1]
    omega
  · rw [hasNoNonIdFixedPoints_iff, hmap]
    intro g hg hne x
    rcases Subgroup.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    have hg₀ne : g₀ ≠ 1 := by
      intro h1
      exact hne (by simp [h1])
    let e := family1Equiv c hq
    intro hfix
    have hfix₀ : g₀ (e.symm x) = e.symm x := by
      apply e.injective
      simpa [Φ, family1PermMulEquiv, Equiv.permCongr_apply, e] using hfix
    exact (hasNoNonIdFixedPoints_iff.mp hspec.2.2.2) g₀ hg₀ hg₀ne (e.symm x) hfix₀

/-- `family1Group` is non-abelian (used in Remark 3.4 and Theorem 3.5). -/
theorem family1Group_not_abelian {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    ∃ g₁ ∈ family1Group c hℓ hq, ∃ g₂ ∈ family1Group c hℓ hq, g₁ * g₂ ≠ g₂ * g₁ := by
  have ha : family1A c hℓ hq ∈ family1Group c hℓ hq :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hb : family1B c hℓ hq ∈ family1Group c hℓ hq :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨family1A c hℓ hq, ha, family1B c hℓ hq, hb, ?_⟩
  intro hcomm
  have hcommFin : family1AFin hℓ * family1BFin hℓ = family1BFin hℓ * family1AFin hℓ := by
    apply (family1PermMulEquiv c hq).injective
    simpa [family1A, family1B, map_mul] using hcomm
  exact family1GroupFin_not_comm hℓ hcommFin

/-- `family1Group` has exactly `3` elements of order `2` (used in Remark 3.4 and Theorem 3.5). -/
theorem family1Group_card_orderTwo {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    Nat.card {g : family1Group c hℓ hq // orderOf g.1 = 2} = 3 := by
  let Φ := family1PermMulEquiv c hq
  have hmap := family1Group_eq_map c hℓ hq
  let eSub : family1GroupFin hℓ ≃* family1Group c hℓ hq :=
    (Φ.subgroupMap (family1GroupFin hℓ)).trans (MulEquiv.subgroupCongr hmap.symm)
  have heSub_val : ∀ g : family1GroupFin hℓ, (eSub g).1 = Φ g.1 := fun _ ↦ rfl
  let eOrd : {g : family1GroupFin hℓ // orderOf g.1 = 2} ≃
      {g : family1Group c hℓ hq // orderOf g.1 = 2} :=
    { toFun := fun g ↦ ⟨eSub g.1, by rw [heSub_val, Φ.orderOf_eq, g.2]⟩
      invFun := fun g ↦ ⟨eSub.symm g.1, by
        have h1 : Φ (eSub.symm g.1).1 = g.1.1 := by
          rw [← heSub_val, MulEquiv.apply_symm_apply]
        rw [← Φ.orderOf_eq, h1, g.2]⟩
      left_inv := fun g ↦ Subtype.ext (eSub.symm_apply_apply g.1)
      right_inv := fun g ↦ Subtype.ext (eSub.apply_symm_apply g.1) }
  rw [← Nat.card_congr eOrd, family1GroupFin_card_orderTwo hℓ]

/-- A bivariate polynomial `f ∈ F[X, Y]` is a Family 1 permutation group polynomial if it is a
permutation group polynomial for `family1Group c hℓ hq`. -/
def IsFamily1Poly {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ)
    (f : MvPolynomial (Fin 2) F) : Prop :=
  IsPermGroupPolyFor c (family1Group c hℓ hq) f

lemma isFamily1Poly_iff {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hℓ : 2 ≤ ℓ} {hq : Fintype.card F = 4 * 2 ^ ℓ}
    {f : MvPolynomial (Fin 2) F} :
    IsFamily1Poly c hℓ hq f ↔ IsPermGroupPolyFor c (family1Group c hℓ hq) f := Iff.rfl

/-- Existence of a Family 1 permutation group polynomial over any finite field of cardinality
`4 * 2 ^ ℓ` (`ℓ ≥ 2`). -/
theorem exists_family1Poly {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    ∃ f : MvPolynomial (Fin 2) F, IsFamily1Poly c hℓ hq f := by
  have hspec := family1Group_spec c hℓ hq
  exact exists_permGroupPolyFor c (family1Group c hℓ hq) hspec.2.1 hspec.2.2

end Family1Group

section Companion

private def family1CompVal (k x : ℕ) : ℕ × Fin 2 :=
  if x < k then
    if x % 2 = 0 then (2 * x, 0) else (2 * x - 1, 0)
  else if x < 2 * k - 2 then
    if x % 2 = 0 then (2 * x - (2 * k - 1), 1) else (2 * x - 2 - 2 * k, 1)
  else if x < 4 * k - 2 then
    if x % 4 = 2 then (x - (2 * k - 4), 0)
    else if x % 4 = 3 then (x - (2 * k - 4), 0)
    else if x % 4 = 0 then (x - (2 * k - 3), 1)
    else (x - (2 * k - 1), 1)
  else if x = 4 * k - 2 then
    (2 * k - 4, 1)
  else
    (2 * k - 3, 1)

private def family1CompUVal (k x : ℕ) : Fin 2 :=
  if x < k then 0
  else if x < 2 * k - 2 then 1
  else if x < 4 * k - 2 then
    if x % 4 = 2 ∨ x % 4 = 3 then 0 else 1
  else 1

private lemma family1CompVal_snd (k x : ℕ) : (family1CompVal k x).2 = family1CompUVal k x := by
  unfold family1CompVal family1CompUVal
  split_ifs <;> first | rfl | omega

private def family1CompInvVal (k e : ℕ) (u : Fin 2) : ℕ :=
  if u = 0 then
    if e % 4 = 0 then e / 2
    else if e % 4 = 1 then (e + 1) / 2
    else e + 2 * k - 4
  else
    if e = 2 * k - 4 then 4 * k - 2
    else if e = 2 * k - 3 then 4 * k - 1
    else if e % 4 = 0 then (e + 2 * k + 2) / 2
    else if e % 4 = 1 then (e + 2 * k - 1) / 2
    else if e % 4 = 2 then e + 2 * k - 1
    else e + 2 * k - 3

private lemma family1CompVal_fst_lt {k : ℕ} (hk : 4 ≤ k) {x : ℕ} (hx : x < 2 * (2 * k)) :
    (family1CompVal k x).1 < 2 * k := by
  unfold family1CompVal
  split_ifs <;> dsimp only <;> omega

private lemma family1CompInvVal_left {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    {x : ℕ} (hx : x < 2 * (2 * k)) :
    family1CompInvVal k (family1CompVal k x).1 (family1CompVal k x).2 = x := by
  unfold family1CompVal
  split_ifs <;>
    (dsimp only; unfold family1CompInvVal; simp only [↓reduceIte, Fin.reduceEq];
      try split_ifs) <;>
    omega

/-- Exponent function `e : Fin (4k) → Fin (2k)` in the piecewise definition of `h` in
Theorem 4.8. -/
def family1CompExp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) : Fin (2 * 2 ^ ℓ) :=
  ⟨(family1CompVal (2 ^ ℓ) x.val).1, family1CompVal_fst_lt (four_le_two_pow hℓ) x.isLt⟩

/-- Indicator `u : Fin (4k) → Fin 2` of whether `a` is applied in the piecewise definition of `h`
in Theorem 4.8. -/
def family1CompU {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) : Fin 2 :=
  family1CompUVal (2 ^ ℓ) x.val

private lemma family1CompPair_bijective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Bijective (fun x : Fin (2 * (2 * 2 ^ ℓ)) ↦
      (family1CompExp hℓ x, family1CompU hℓ x)) := by
  have hinj : Function.Injective (fun x : Fin (2 * (2 * 2 ^ ℓ)) ↦
      (family1CompExp hℓ x, family1CompU hℓ x)) := by
    intro x₁ x₂ hEq
    have hE : (family1CompVal (2 ^ ℓ) x₁.val).1 = (family1CompVal (2 ^ ℓ) x₂.val).1 :=
      congrArg (fun z ↦ z.1.val) hEq
    have hU : (family1CompVal (2 ^ ℓ) x₁.val).2 = (family1CompVal (2 ^ ℓ) x₂.val).2 := by
      rw [family1CompVal_snd, family1CompVal_snd]
      exact congrArg (fun z ↦ z.2) hEq
    apply Fin.ext
    have h1 := family1CompInvVal_left (four_le_two_pow hℓ) (two_pow_mod_four hℓ) x₁.isLt
    have h2 := family1CompInvVal_left (four_le_two_pow hℓ) (two_pow_mod_four hℓ) x₂.isLt
    rw [← h1, ← h2, hE, hU]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  simp [Fintype.card_prod, mul_comm]

private lemma family1CompU_apply_a {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) :
    family1CompU hℓ (family1AFin hℓ x) = family1CompU hℓ x := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hk4 : 2 ^ ℓ % 4 = 0 := two_pow_mod_four hℓ
  have hx := x.isLt
  by_cases hev : x.val % 2 = 0
  · have ha : (family1AFin hℓ x).val = x.val + 1 := pairSwapPerm_apply_even x hev
    change family1CompUVal (2 ^ ℓ) (family1AFin hℓ x).val = family1CompUVal (2 ^ ℓ) x.val
    rw [ha]
    unfold family1CompUVal
    split_ifs <;> first | rfl | omega
  · have hodd : x.val % 2 = 1 := by omega
    have ha : (family1AFin hℓ x).val = x.val - 1 := pairSwapPerm_apply_odd x hodd
    change family1CompUVal (2 ^ ℓ) (family1AFin hℓ x).val = family1CompUVal (2 ^ ℓ) x.val
    rw [ha]
    unfold family1CompUVal
    split_ifs <;> first | rfl | omega

private def family1CompY {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) :
    Fin (2 * (2 * 2 ^ ℓ)) :=
  (family1AFin hℓ ^ (family1CompU hℓ x).val) x

private lemma family1CompY_involutive {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Involutive (family1CompY hℓ) := by
  intro x
  dsimp only [family1CompY]
  have hu : family1CompU hℓ ((family1AFin hℓ ^ (family1CompU hℓ x).val) x) = family1CompU hℓ x := by
    rcases fin2_cases (family1CompU hℓ x) with h | h
    · rw [h]; simp [h]
    · rw [h, Fin.val_one, pow_one, family1CompU_apply_a hℓ x, h]
  rw [hu]
  rcases fin2_cases (family1CompU hℓ x) with h | h
  · rw [h]; simp
  · rw [h, Fin.val_one, pow_one, ← Equiv.Perm.mul_apply, family1AFin, pairSwapPerm_sq,
      Equiv.Perm.one_apply]

private def family1CycleExpB (k p : ℕ) : ℕ :=
  if p < k then 2 * p else 2 * (p - k)

private lemma family1CompExpVal_eq_cycleExpB_lo {k x : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    (hx : x < 2 * k - 2) :
    let y := if (family1CompVal k x).2 = 0 then x else if x % 2 = 0 then x + 1 else x - 1
    (family1CompVal k x).1 =
      family1CycleExpB k (family1CycleInv k y).2 + (family1CycleInv k y).1.val := by
  dsimp only
  by_cases h1 : x < k
  · by_cases h2 : x % 2 = 0
    · have hv : family1CompVal k x = (2 * x, 0) := by
        unfold family1CompVal; simp only [h1, h2, ↓reduceIte]
      rw [hv]; dsimp only; simp only [↓reduceIte]
      unfold family1CycleInv; simp only [hx, h2, ↓reduceIte]
      unfold family1CycleExpB; simp only [h1, ↓reduceIte, Fin.val_zero]; omega
    · have hv : family1CompVal k x = (2 * x - 1, 0) := by
        unfold family1CompVal; simp only [h1, h2, ↓reduceIte]
      rw [hv]; dsimp only; simp only [↓reduceIte]
      unfold family1CycleInv; simp only [hx, h2, ↓reduceIte]
      unfold family1CycleExpB
      simp only [show x - 1 < k by omega, ↓reduceIte, Fin.val_one]; omega
  · by_cases h2 : x % 2 = 0
    · have hv : family1CompVal k x = (2 * x - (2 * k - 1), 1) := by
        unfold family1CompVal; simp only [h1, hx, h2, ↓reduceIte]
      rw [hv]; dsimp only; simp only [Fin.reduceEq, ↓reduceIte, h2]
      unfold family1CycleInv
      simp only [show x + 1 < 2 * k - 2 by omega, show (x + 1) % 2 ≠ 0 by omega, ↓reduceIte]
      unfold family1CycleExpB
      simp only [show ¬(x + 1 - 1 < k) by omega, ↓reduceIte, Fin.val_one]; omega
    · have hv : family1CompVal k x = (2 * x - 2 - 2 * k, 1) := by
        unfold family1CompVal; simp only [h1, hx, h2, ↓reduceIte]
      rw [hv]; dsimp only; simp only [Fin.reduceEq, ↓reduceIte, h2]
      unfold family1CycleInv
      simp only [show x - 1 < 2 * k - 2 by omega, show (x - 1) % 2 = 0 by omega, ↓reduceIte]
      unfold family1CycleExpB
      simp only [show ¬(x - 1 < k) by omega, ↓reduceIte, Fin.val_zero]; omega

private lemma family1CompExpVal_eq_cycleExpB_mid {k x : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    (hxlo : 2 * k - 2 ≤ x) (hxhi : x < 4 * k - 2) :
    let y := if (family1CompVal k x).2 = 0 then x else if x % 2 = 0 then x + 1 else x - 1
    (family1CompVal k x).1 =
      family1CycleExpB k (family1CycleInv k y).2 + (family1CycleInv k y).1.val := by
  dsimp only
  have h1 : ¬(x < k) := by omega
  have h2 : ¬(x < 2 * k - 2) := by omega
  by_cases hm2 : x % 4 = 2
  · have hv : family1CompVal k x = (x - (2 * k - 4), 0) := by
      unfold family1CompVal
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hxhi, ite_eq_left hm2]
    rw [hv]; dsimp only; rw [ite_eq_left rfl]
    unfold family1CycleInv
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hm2]
    dsimp only; unfold family1CycleExpB
    rw [ite_eq_left (by omega)]; simp only [Fin.val_zero]; omega
  · by_cases hm3 : x % 4 = 3
    · have hv : family1CompVal k x = (x - (2 * k - 4), 0) := by
        unfold family1CompVal
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hxhi,
          ite_eq_right hm2, ite_eq_left hm3]
      rw [hv]; dsimp only; rw [ite_eq_left rfl]
      unfold family1CycleInv
      by_cases htop : x = 4 * k - 5
      · rw [ite_eq_right (by omega), ite_eq_left htop]; dsimp only; unfold family1CycleExpB
        rw [ite_eq_right (by omega)]; simp only [Fin.val_one]; omega
      · rw [ite_eq_right (by omega), ite_eq_right htop, ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hm2]
        dsimp only; unfold family1CycleExpB
        rw [ite_eq_right (by omega)]; simp only [Fin.val_one]; omega
    · by_cases hm0 : x % 4 = 0
      · have hv : family1CompVal k x = (x - (2 * k - 3), 1) := by
          unfold family1CompVal
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hxhi,
            ite_eq_right hm2, ite_eq_right hm3, ite_eq_left hm0]
        rw [hv]; dsimp only
        rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left (by omega)]
        unfold family1CycleInv
        by_cases htop : x = 4 * k - 4
        · rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
          dsimp only; unfold family1CycleExpB
          rw [ite_eq_left (by omega)]; simp only [Fin.val_one]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_left (by omega)]
          dsimp only; unfold family1CycleExpB
          rw [ite_eq_left (by omega)]; simp only [Fin.val_one]; omega
      · have hv : family1CompVal k x = (x - (2 * k - 1), 1) := by
          unfold family1CompVal
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hxhi,
            ite_eq_right hm2, ite_eq_right hm3, ite_eq_right hm0]
        rw [hv]; dsimp only
        rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by omega)]
        unfold family1CycleInv
        by_cases htop : x = 4 * k - 3
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          dsimp only; unfold family1CycleExpB
          rw [ite_eq_right (by omega)]; simp only [Fin.val_zero]; omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          dsimp only; unfold family1CycleExpB
          rw [ite_eq_right (by omega)]; simp only [Fin.val_zero]; omega

private lemma family1CompExpVal_eq_cycleExpB_top {k x : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    (hxlo : 4 * k - 2 ≤ x) (hxhi : x < 2 * (2 * k)) :
    let y := if (family1CompVal k x).2 = 0 then x else if x % 2 = 0 then x + 1 else x - 1
    (family1CompVal k x).1 =
      family1CycleExpB k (family1CycleInv k y).2 + (family1CycleInv k y).1.val := by
  dsimp only
  have h1 : ¬(x < k) := by omega
  have h2 : ¬(x < 2 * k - 2) := by omega
  have h3 : ¬(x < 4 * k - 2) := by omega
  by_cases h4 : x = 4 * k - 2
  · have hv : family1CompVal k x = (2 * k - 4, 1) := by
      unfold family1CompVal
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]
    rw [hv]; dsimp only
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_left (by omega)]
    unfold family1CycleInv
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only; unfold family1CycleExpB
    rw [ite_eq_right (by omega)]; simp only [Fin.val_zero]; omega
  · have hv : family1CompVal k x = (2 * k - 3, 1) := by
      unfold family1CompVal
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    rw [hv]; dsimp only
    rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0), ite_eq_right (by omega)]
    unfold family1CycleInv
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]
    dsimp only; unfold family1CycleExpB
    rw [ite_eq_right (by omega)]; simp only [Fin.val_one]; omega

private lemma family1CompExp_eq_cycleExpB {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (x : Fin (2 * (2 * 2 ^ ℓ))) :
    let rp := (family1CycleEquiv hℓ).symm (family1CompY hℓ x)
    (family1CompExp hℓ x).val =
      family1CycleExpB (2 ^ ℓ) rp.2.val + rp.1.val := by
  have hy_val : (family1CompY hℓ x).val =
      if (family1CompVal (2 ^ ℓ) x.val).2 = 0 then x.val
      else if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
    dsimp only [family1CompY, family1CompU]
    rw [family1CompVal_snd]
    rcases fin2_cases (family1CompUVal (2 ^ ℓ) x.val) with hu | hu
    · rw [hu]; simp
    · rw [hu]; simp only [Fin.reduceEq, ↓reduceIte, Fin.val_one, pow_one]
      by_cases hev : x.val % 2 = 0
      · simp only [hev, ↓reduceIte]; exact pairSwapPerm_apply_even x hev
      · simp only [hev, ↓reduceIte]; exact pairSwapPerm_apply_odd x (by omega)
  dsimp only
  change (family1CompVal (2 ^ ℓ) x.val).1 =
    family1CycleExpB (2 ^ ℓ) (family1CycleInv (2 ^ ℓ) (family1CompY hℓ x).val).2 +
      (family1CycleInv (2 ^ ℓ) (family1CompY hℓ x).val).1.val
  rw [hy_val]
  by_cases hlo : x.val < 2 * 2 ^ ℓ - 2
  · exact family1CompExpVal_eq_cycleExpB_lo (four_le_two_pow hℓ) (two_pow_mod_four hℓ) hlo
  · by_cases hmid : x.val < 4 * 2 ^ ℓ - 2
    · exact family1CompExpVal_eq_cycleExpB_mid (four_le_two_pow hℓ) (two_pow_mod_four hℓ)
        (by omega) hmid
    · exact family1CompExpVal_eq_cycleExpB_top (four_le_two_pow hℓ) (two_pow_mod_four hℓ)
        (by omega) x.isLt

private lemma family1CycleExpB_map_injective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : Fin 2) :
    Function.Injective (fun p : Fin (2 * 2 ^ ℓ) ↦
      (family1BFin hℓ ^ family1CycleExpB (2 ^ ℓ) p.val) (family1CycleEquiv hℓ (r, p))) := by
  have hkpos : 0 < 2 * 2 ^ ℓ := by positivity
  have hsimp : ∀ p : Fin (2 * 2 ^ ℓ),
      (p.val + family1CycleExpB (2 ^ ℓ) p.val) % (2 * 2 ^ ℓ) = (3 * p.val) % (2 * 2 ^ ℓ) := by
    intro p
    unfold family1CycleExpB
    have hp := p.isLt
    split_ifs with h
    · congr 1; omega
    · have h1 : p.val + 2 * (p.val - 2 ^ ℓ) + 2 * 2 ^ ℓ = 3 * p.val := by omega
      rw [← Nat.add_mod_right (p.val + 2 * (p.val - 2 ^ ℓ)) (2 * 2 ^ ℓ), h1]
  have hcop : Nat.Coprime 3 (2 * 2 ^ ℓ) := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    intro hdvd
    have hpow : 2 * 2 ^ ℓ = 2 ^ (ℓ + 1) := by rw [pow_succ']
    rw [hpow] at hdvd
    have h3dvd2 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three hdvd
    omega
  intro p₁ p₂ hEq
  dsimp only at hEq
  simp only [family1BFin, twoCyclePerm_pow_apply] at hEq
  have hmod : (3 * p₁.val) % (2 * 2 ^ ℓ) = (3 * p₂.val) % (2 * 2 ^ ℓ) := by
    have h := congrArg (fun z : Fin 2 × Fin (2 * 2 ^ ℓ) ↦ z.2.val)
      ((family1CycleEquiv hℓ).injective hEq)
    dsimp only at h
    rwa [hsimp p₁, hsimp p₂] at h
  have hmeq : (3 * p₁.val : ℕ) ≡ (3 * p₂.val : ℕ) [MOD (2 * 2 ^ ℓ)] := hmod
  have hp_mod : p₁.val ≡ p₂.val [MOD (2 * 2 ^ ℓ)] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hmeq
  have hlt₁ : p₁.val % (2 * 2 ^ ℓ) = p₁.val := Nat.mod_eq_of_lt p₁.isLt
  have hlt₂ : p₂.val % (2 * 2 ^ ℓ) = p₂.val := Nat.mod_eq_of_lt p₂.isLt
  exact Fin.ext (by rw [← hlt₁, ← hlt₂]; exact hp_mod)

private def family1CompFun {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) :
    Fin (2 * (2 * 2 ^ ℓ)) :=
  (family1BFin hℓ ^ (family1CompExp hℓ x).val * family1AFin hℓ ^ (family1CompU hℓ x).val) x

private lemma family1CompFun_bijective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Bijective (family1CompFun hℓ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro x₁ x₂ hEq
  rcases hrp₁ : (family1CycleEquiv hℓ).symm (family1CompY hℓ x₁) with ⟨r₁, p₁⟩
  rcases hrp₂ : (family1CycleEquiv hℓ).symm (family1CompY hℓ x₂) with ⟨r₂, p₂⟩
  have hy₁ : family1CompY hℓ x₁ = family1CycleEquiv hℓ (r₁, p₁) := by
    rw [← hrp₁, Equiv.apply_symm_apply]
  have hy₂ : family1CompY hℓ x₂ = family1CycleEquiv hℓ (r₂, p₂) := by
    rw [← hrp₂, Equiv.apply_symm_apply]
  have he₁ : (family1CompExp hℓ x₁).val = family1CycleExpB (2 ^ ℓ) p₁.val + r₁.val := by
    have h := family1CompExp_eq_cycleExpB hℓ x₁
    simpa [hrp₁] using h
  have he₂ : (family1CompExp hℓ x₂).val = family1CycleExpB (2 ^ ℓ) p₂.val + r₂.val := by
    have h := family1CompExp_eq_cycleExpB hℓ x₂
    simpa [hrp₂] using h
  have h1 : family1CompFun hℓ x₁ =
      (family1BFin hℓ ^ (family1CycleExpB (2 ^ ℓ) p₁.val + r₁.val))
        (family1CycleEquiv hℓ (r₁, p₁)) := by
    dsimp only [family1CompFun]
    rw [Equiv.Perm.mul_apply, ← he₁]
    exact congrArg (family1BFin hℓ ^ (family1CompExp hℓ x₁).val) hy₁
  have h2 : family1CompFun hℓ x₂ =
      (family1BFin hℓ ^ (family1CycleExpB (2 ^ ℓ) p₂.val + r₂.val))
        (family1CycleEquiv hℓ (r₂, p₂)) := by
    dsimp only [family1CompFun]
    rw [Equiv.Perm.mul_apply, ← he₂]
    exact congrArg (family1BFin hℓ ^ (family1CompExp hℓ x₂).val) hy₂
  rw [h1, h2] at hEq
  have hr : r₁ = r₂ := by
    have hfst := congrArg (fun z ↦ ((family1CycleEquiv hℓ).symm z).1) hEq
    simp only [family1BFin, twoCyclePerm_pow_apply, Equiv.symm_apply_apply] at hfst
    exact hfst
  subst hr
  have hp : p₁ = p₂ := by
    rcases fin2_cases r₁ with rfl | rfl
    · simp only [Fin.val_zero, add_zero] at hEq
      exact family1CycleExpB_map_injective hℓ 0 hEq
    · simp only [Fin.val_one, pow_succ', Equiv.Perm.mul_apply] at hEq
      exact family1CycleExpB_map_injective hℓ 1 ((family1BFin hℓ).injective hEq)
  subst hp
  exact (family1CompY_involutive hℓ).injective (hy₁.trans hy₂.symm)

/-- Theorem 4.8: every Family 1 permutation group polynomial over a finite field
of cardinality `4 * 2 ^ ℓ` (`ℓ ≥ 2`) admits a companion. -/
theorem hasCompanion_family1 {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ)
    {f : MvPolynomial (Fin 2) F} (hf : IsFamily1Poly c hℓ hq f) :
    HasCompanion f := by
  let hFin : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))) :=
    Equiv.ofBijective (family1CompFun hℓ) (family1CompFun_bijective hℓ)
  have hinterFin : ∀ g ∈ family1GroupFin hℓ, IntersectsSimply hFin g :=
    intersectsSimply_of_piecewise_twoCycle (by positivity) (family1CycleEquiv hℓ)
      (family1AFin hℓ) (2 ^ ℓ + 1) (pairSwapPerm_sq (2 * 2 ^ ℓ)) (family1AFin_swap hℓ)
      (family1_comm_rel hℓ) hFin (family1CompExp hℓ) (family1CompU hℓ)
      (fun _ ↦ rfl) (family1CompPair_bijective hℓ)
  let h : Equiv.Perm F := family1PermMulEquiv c hq hFin
  have hinter : ∀ g ∈ family1Group c hℓ hq, IntersectsSimply h g := by
    intro g hg
    rw [family1Group_eq_map c hℓ hq, Subgroup.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact (intersectsSimply_permCongr_iff (family1Equiv c hq) hFin g₀).mpr (hinterFin g₀ hg₀)
  exact hasCompanion_of_perm_intersectsSimply (isFamily1Poly_iff.mp hf) h hinter

end Companion

end

end Papers.arxiv_2408_03382
