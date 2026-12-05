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
# Family 3 of Permutation Group Polynomials and Their Companions (Theorems 3.3 and 4.10)

This module formalizes the third family of permutation group polynomials constructed in
Hasan–Kumar (`arXiv:2408.03382`) over finite fields of order `q = 4 * 2 ^ ℓ` with `ℓ ≥ 2`
(writing `k = 2 ^ ℓ` and `t = 2 * k`):
- `family3CycleEquiv`: the exact cycle indexing bijection for the two disjoint `2k`-cycles of `b`,
- `family3AFin`, `family3BFin`, `family3A`, `family3B`, `family3Group`: the generators and
  subgroup `G₃ = ⟨a, b⟩ ≤ S_q`,
- `family3Group_spec`: Theorem 3.3 proving `G₃ = {b^j * a^i}`, `|G₃| = q`, and
  that every non-identity element of `G₃` is fixed-point-free,
- `family3Group_not_abelian` and `family3Group_card_orderTwo`: non-abelianness and exact count
  (`2 ^ ℓ + 1`) of order-`2` elements in `G₃` (used in Remark 3.4 and Theorem 3.5),
- `IsFamily3Poly` and `exists_family3Poly`: predicate and existence of Family 3 LPPs,
- `hasCompanion_family3`: Theorem 4.10, proving that every Family 3 permutation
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

private lemma two_pow_mod_two {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 2 ^ ℓ % 2 = 0 := by
  have := two_pow_mod_four hℓ
  omega

private lemma mod_mul_sub_one_r0 {k p : ℕ} (hk : 4 ≤ k) (hp : p < 2 * k) :
    ((k - 1) * p + 2 * k - 1) % (2 * k) =
      if p % 2 = 0 then 2 * k - 1 - p
      else if p < k then k - 1 - p
      else 3 * k - 1 - p := by
  split_ifs with hev hlt
  · have hEq : (k - 1) * p + 2 * k - 1 = (2 * k - 1 - p) + (2 * k) * (p / 2) := by
      have h1 : p = 2 * (p / 2) := by omega
      have h2 : (k - 1) * p + p = k * p := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ k)
        calc (k - 1) * p + p = (k - 1 + 1) * p := by ring
          _ = k * p := by rw [this]
      have h3 : k * p = (2 * k) * (p / 2) := by
        calc k * p = k * (2 * (p / 2)) := by rw [← h1]
          _ = (2 * k) * (p / 2) := by ring
      omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have hEq : (k - 1) * p + 2 * k - 1 = (k - 1 - p) + (2 * k) * (p / 2 + 1) := by
      have h1 : p = 2 * (p / 2) + 1 := by omega
      have h2 : (k - 1) * p + p = k * p := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ k)
        calc (k - 1) * p + p = (k - 1 + 1) * p := by ring
          _ = k * p := by rw [this]
      have h3 : k * p = (2 * k) * (p / 2) + k := by
        calc k * p = k * (2 * (p / 2) + 1) := by rw [← h1]
          _ = (2 * k) * (p / 2) + k := by ring
      have h4 : (2 * k) * (p / 2 + 1) = (2 * k) * (p / 2) + 2 * k := by ring
      omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have hEq : (k - 1) * p + 2 * k - 1 = (3 * k - 1 - p) + (2 * k) * (p / 2) := by
      have h1 : p = 2 * (p / 2) + 1 := by omega
      have h2 : (k - 1) * p + p = k * p := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ k)
        calc (k - 1) * p + p = (k - 1 + 1) * p := by ring
          _ = k * p := by rw [this]
      have h3 : k * p = (2 * k) * (p / 2) + k := by
        calc k * p = k * (2 * (p / 2) + 1) := by rw [← h1]
          _ = (2 * k) * (p / 2) + k := by ring
      omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

private lemma mod_mul_sub_one_r1 {k p : ℕ} (hk : 4 ≤ k) (hp : p < 2 * k) :
    ((k - 1) * p + k - 1) % (2 * k) =
      if p % 2 = 0 then
        if p < k then k - 1 - p else 3 * k - 1 - p
      else 2 * k - 1 - p := by
  split_ifs with hev hlt
  · have hEq : (k - 1) * p + k - 1 = (k - 1 - p) + (2 * k) * (p / 2) := by
      have h1 : p = 2 * (p / 2) := by omega
      have h2 : (k - 1) * p + p = k * p := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ k)
        calc (k - 1) * p + p = (k - 1 + 1) * p := by ring
          _ = k * p := by rw [this]
      have h3 : k * p = (2 * k) * (p / 2) := by
        calc k * p = k * (2 * (p / 2)) := by rw [← h1]
          _ = (2 * k) * (p / 2) := by ring
      omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have hEq : (k - 1) * p + k - 1 = (3 * k - 1 - p) + (2 * k) * (p / 2 - 1) := by
      have h1 : p = 2 * (p / 2) := by omega
      have hdiv : 1 ≤ p / 2 := by omega
      have h2 : (k - 1) * p + p = k * p := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ k)
        calc (k - 1) * p + p = (k - 1 + 1) * p := by ring
          _ = k * p := by rw [this]
      have h3 : k * p = (2 * k) * (p / 2) := by
        calc k * p = k * (2 * (p / 2)) := by rw [← h1]
          _ = (2 * k) * (p / 2) := by ring
      have h4 : (2 * k) * (p / 2 - 1) + 2 * k = (2 * k) * (p / 2) := by
        have := Nat.sub_add_cancel hdiv
        calc (2 * k) * (p / 2 - 1) + 2 * k = (2 * k) * (p / 2 - 1 + 1) := by ring
          _ = (2 * k) * (p / 2) := by rw [this]
      omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have hEq : (k - 1) * p + k - 1 = (2 * k - 1 - p) + (2 * k) * (p / 2) := by
      have h1 : p = 2 * (p / 2) + 1 := by omega
      have h2 : (k - 1) * p + p = k * p := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ k)
        calc (k - 1) * p + p = (k - 1 + 1) * p := by ring
          _ = k * p := by rw [this]
      have h3 : k * p = (2 * k) * (p / 2) + k := by
        calc k * p = k * (2 * (p / 2) + 1) := by rw [← h1]
          _ = (2 * k) * (p / 2) + k := by ring
      omega
    rw [hEq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

end ArithmeticHelpers

section CycleBijection

private def family3CycleToVal (k : ℕ) (r : Fin 2) (p : ℕ) : ℕ :=
  if r = 0 then
    if p < k then
      if p % 2 = 0 then p else p + 2 * k
    else if p = k then k + 1
    else if p = k + 1 then 3 * k
    else
      if p % 2 = 0 then p else p + 2 * k - 1
  else
    if p < k - 2 then
      if p % 2 = 0 then 3 * k - 2 - p else 2 * k - p
    else if p = k - 2 then 2 * k
    else if p = k - 1 then k
    else
      if p % 2 = 0 then 5 * k - 1 - p else 2 * k - p

private def family3CycleInv (k x : ℕ) : Fin 2 × ℕ :=
  if x < k then
    if x % 2 = 0 then (0, x) else (1, 2 * k - x)
  else if x = k then (1, k - 1)
  else if x = k + 1 then (0, k)
  else if x < 2 * k then
    if x % 2 = 0 then (0, x) else (1, 2 * k - x)
  else if x = 2 * k then (1, k - 2)
  else if x < 3 * k then
    if x % 2 = 0 then (1, 3 * k - 2 - x) else (0, x - 2 * k)
  else if x = 3 * k then (0, k + 1)
  else
    if x % 2 = 0 then (0, x + 1 - 2 * k) else (1, 5 * k - 1 - x)

private lemma family3CycleToVal_lt {k : ℕ} (hk : 4 ≤ k) (r : Fin 2) {p : ℕ} (hp : p < 2 * k) :
    family3CycleToVal k r p < 2 * (2 * k) := by
  unfold family3CycleToVal
  split_ifs <;> omega

private lemma family3CycleInv_snd_lt {k : ℕ} (hk : 4 ≤ k) {x : ℕ} (hx : x < 2 * (2 * k)) :
    (family3CycleInv k x).2 < 2 * k := by
  unfold family3CycleInv
  split_ifs <;> dsimp only <;> omega

private lemma family3CycleInv_left {k : ℕ} (hk : 4 ≤ k) (hk2 : k % 2 = 0)
    (r : Fin 2) {p : ℕ} (hp : p < 2 * k) :
    family3CycleInv k (family3CycleToVal k r p) = (r, p) := by
  rcases fin2_cases r with rfl | rfl
  · unfold family3CycleToVal
    simp only [↓reduceIte]
    by_cases h1 : p < k
    · simp only [h1, ↓reduceIte]
      by_cases hev : p % 2 = 0
      · simp only [hev, ↓reduceIte, family3CycleInv, h1]
      · simp only [hev, ↓reduceIte, family3CycleInv]
        split_ifs <;> first | exact Prod.ext rfl (by omega) | omega
    · by_cases h2 : p = k
      · subst h2
        simp only [lt_irrefl, ↓reduceIte, family3CycleInv]
        split_ifs <;> first | exact Prod.ext rfl (by omega) | omega
      · by_cases h3 : p = k + 1
        · subst h3
          simp only [h1, h2, ↓reduceIte, family3CycleInv]
          split_ifs <;> first | exact Prod.ext rfl (by omega) | omega
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases hev : p % 2 = 0
          · simp only [hev, ↓reduceIte, family3CycleInv, h1, h2, h3, hp]
          · simp only [hev, ↓reduceIte, family3CycleInv]
            split_ifs <;> first | exact Prod.ext rfl (by omega) | omega
  · unfold family3CycleToVal
    simp only [Fin.reduceEq, ↓reduceIte]
    by_cases h1 : p < k - 2
    · simp only [h1, ↓reduceIte]
      by_cases hev : p % 2 = 0
      · simp only [hev, ↓reduceIte, family3CycleInv]
        split_ifs <;> first | exact Prod.ext rfl (by omega) | omega
      · simp only [hev, ↓reduceIte, family3CycleInv]
        split_ifs <;> first | exact Prod.ext rfl (by omega) | omega
    · by_cases h2 : p = k - 2
      · subst h2
        simp only [lt_irrefl, ↓reduceIte, family3CycleInv]
        split_ifs <;> first | exact Prod.ext rfl (by omega) | omega
      · by_cases h3 : p = k - 1
        · subst h3
          simp only [h1, h2, ↓reduceIte, family3CycleInv]
          split_ifs <;> first | exact Prod.ext rfl (by omega) | omega
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases hev : p % 2 = 0
          · simp only [hev, ↓reduceIte, family3CycleInv,
              show ¬(5 * k - 1 - p < k) by omega,
              show 5 * k - 1 - p ≠ k by omega,
              show 5 * k - 1 - p ≠ k + 1 by omega,
              show ¬(5 * k - 1 - p < 2 * k) by omega,
              show 5 * k - 1 - p ≠ 2 * k by omega,
              show ¬(5 * k - 1 - p < 3 * k) by omega,
              show 5 * k - 1 - p ≠ 3 * k by omega,
              show (5 * k - 1 - p) % 2 ≠ 0 by omega]
            exact Prod.ext rfl (by omega)
          · simp only [hev, ↓reduceIte, family3CycleInv,
              show 2 * k - p < k by omega,
              show (2 * k - p) % 2 ≠ 0 by omega]
            exact Prod.ext rfl (by omega)

private lemma family3CycleInv_right {k : ℕ} (hk : 4 ≤ k) (hk2 : k % 2 = 0)
    {x : ℕ} (hx : x < 2 * (2 * k)) :
    family3CycleToVal k (family3CycleInv k x).1 (family3CycleInv k x).2 = x := by
  unfold family3CycleInv
  by_cases h1 : x < k
  · simp only [h1, ↓reduceIte]
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte, family3CycleToVal, h1]
    · simp only [hev, ↓reduceIte, family3CycleToVal, Fin.reduceEq]
      split_ifs <;> omega
  · by_cases h2 : x = k
    · subst h2
      simp only [lt_irrefl, ↓reduceIte, family3CycleToVal, Fin.reduceEq]
      split_ifs <;> omega
    · by_cases h3 : x = k + 1
      · subst h3
        simp only [h1, h2, ↓reduceIte, family3CycleToVal]
        split_ifs <;> omega
      · by_cases h4 : x < 2 * k
        · simp only [h1, h2, h3, h4, ↓reduceIte]
          by_cases hev : x % 2 = 0
          · simp only [hev, ↓reduceIte, family3CycleToVal, h1, h2, h3]
          · simp only [hev, ↓reduceIte, family3CycleToVal, Fin.reduceEq]
            split_ifs <;> omega
        · by_cases h5 : x = 2 * k
          · subst h5
            simp only [h1, h2, h3, h4, ↓reduceIte, family3CycleToVal, Fin.reduceEq]
            split_ifs <;> omega
          · by_cases h6 : x < 3 * k
            · simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
              by_cases hev : x % 2 = 0
              · simp only [hev, ↓reduceIte, family3CycleToVal, Fin.reduceEq]
                split_ifs <;> omega
              · simp only [hev, ↓reduceIte, family3CycleToVal]
                split_ifs <;> omega
            · by_cases h7 : x = 3 * k
              · subst h7
                simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte, family3CycleToVal]
                split_ifs <;> omega
              · simp only [h1, h2, h3, h4, h5, h6, h7, ↓reduceIte]
                by_cases hev : x % 2 = 0
                · simp only [hev, ↓reduceIte, family3CycleToVal]
                  split_ifs <;> omega
                · simp only [hev, ↓reduceIte, family3CycleToVal, Fin.reduceEq]
                  split_ifs <;> omega

/-- Exact cycle bijection `Fin 2 × Fin (2 * 2 ^ ℓ) ≃ Fin (2 * (2 * 2 ^ ℓ))` indexing the two
disjoint `2 * 2 ^ ℓ`-cycles of the generator `b` in Theorem 3.3. -/
def family3CycleEquiv {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Fin 2 × Fin (2 * 2 ^ ℓ) ≃ Fin (2 * (2 * 2 ^ ℓ)) where
  toFun rp := ⟨family3CycleToVal (2 ^ ℓ) rp.1 rp.2.val,
    family3CycleToVal_lt (four_le_two_pow hℓ) rp.1 rp.2.isLt⟩
  invFun x :=
    ((family3CycleInv (2 ^ ℓ) x.val).1,
      ⟨(family3CycleInv (2 ^ ℓ) x.val).2,
        family3CycleInv_snd_lt (four_le_two_pow hℓ) x.isLt⟩)
  left_inv rp := by
    rcases rp with ⟨r, p⟩
    have h := family3CycleInv_left (four_le_two_pow hℓ) (two_pow_mod_two hℓ) r p.isLt
    have h1 : (family3CycleInv (2 ^ ℓ) (family3CycleToVal (2 ^ ℓ) r p.val)).1 = r :=
      congrArg Prod.fst h
    have h2 : (family3CycleInv (2 ^ ℓ) (family3CycleToVal (2 ^ ℓ) r p.val)).2 = p.val :=
      congrArg Prod.snd h
    exact Prod.ext h1 (Fin.ext h2)
  right_inv x :=
    Fin.ext (family3CycleInv_right (four_le_two_pow hℓ) (two_pow_mod_two hℓ) x.isLt)

end CycleBijection

section FinGenerators

/-- The involution `a = (0, 1)(2, 3)⋯(q - 2, q - 1)` on `Fin (2 * (2 * 2 ^ ℓ))` for Family 3. -/
def family3AFin {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))) :=
  pairSwapPerm (2 * 2 ^ ℓ)

/-- The two-cycle permutation `b` on `Fin (2 * (2 * 2 ^ ℓ))` from Theorem 3.3. -/
def family3BFin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))) :=
  twoCyclePerm (by positivity) (family3CycleEquiv hℓ)

/-- `family3BFin` equals the product of its two explicit disjoint `2 * 2 ^ ℓ`-cycles via
`List.formPerm`. -/
theorem family3BFin_eq_formPerm_mul {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    family3BFin hℓ =
      (List.ofFn (fun p : Fin (2 * 2 ^ ℓ) ↦ family3CycleEquiv hℓ (0, p))).formPerm *
        (List.ofFn (fun p : Fin (2 * 2 ^ ℓ) ↦ family3CycleEquiv hℓ (1, p))).formPerm :=
  twoCyclePerm_eq_formPerm_mul (by positivity) (family3CycleEquiv hℓ)

private lemma family3AFin_apply_val_r0 {k p : ℕ} (hk : 4 ≤ k) (hk2 : k % 2 = 0)
    (hp : p < 2 * k) :
    (let x := family3CycleToVal k 0 p
     if x % 2 = 0 then x + 1 else x - 1) =
      family3CycleToVal k 1
        (if p % 2 = 0 then 2 * k - 1 - p
         else if p < k then k - 1 - p
         else 3 * k - 1 - p) := by
  dsimp only
  unfold family3CycleToVal
  simp only [↓reduceIte, Fin.reduceEq]
  by_cases h1 : p < k
  · simp only [h1, ↓reduceIte]
    by_cases hev : p % 2 = 0
    · simp only [hev, ↓reduceIte]; split_ifs <;> omega
    · simp only [hev, ↓reduceIte]; split_ifs <;> omega
  · by_cases h2 : p = k
    · subst h2; simp only [lt_irrefl, ↓reduceIte]; split_ifs <;> omega
    · by_cases h3 : p = k + 1
      · subst h3; simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, h2, h3, ↓reduceIte]
        by_cases hev : p % 2 = 0
        · simp only [hev, ↓reduceIte]; split_ifs <;> omega
        · simp only [hev, ↓reduceIte]; split_ifs <;> omega

private lemma family3AFin_apply_val_r1 {k p : ℕ} (hk : 4 ≤ k) (hk2 : k % 2 = 0)
    (hp : p < 2 * k) :
    (let x := family3CycleToVal k 1 p
     if x % 2 = 0 then x + 1 else x - 1) =
      family3CycleToVal k 0
        (if p % 2 = 0 then
          if p < k then k - 1 - p else 3 * k - 1 - p
         else 2 * k - 1 - p) := by
  dsimp only
  unfold family3CycleToVal
  simp only [↓reduceIte, Fin.reduceEq]
  by_cases h1 : p < k - 2
  · simp only [h1, ↓reduceIte]
    by_cases hev : p % 2 = 0
    · simp only [hev, ↓reduceIte]; split_ifs <;> omega
    · simp only [hev, ↓reduceIte]; split_ifs <;> omega
  · by_cases h2 : p = k - 2
    · subst h2; simp only [lt_irrefl, ↓reduceIte]; split_ifs <;> omega
    · by_cases h3 : p = k - 1
      · subst h3; simp only [h1, h2, ↓reduceIte]; split_ifs <;> omega
      · simp only [h1, h2, h3, ↓reduceIte]
        by_cases hev : p % 2 = 0
        · simp only [hev, ↓reduceIte]; split_ifs <;> omega
        · simp only [hev, ↓reduceIte]; split_ifs <;> omega

/-- Action of `family3AFin` in cycle coordinates: `a` swaps the two cycles of `b`, acting on
indices via `p ↦ ((k - 1) * p + 2k - 1) mod 2k` on cycle `0` and
`p ↦ ((k - 1) * p + k - 1) mod 2k` on cycle `1` (where `k = 2 ^ ℓ`). -/
theorem family3AFin_apply_cycle {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : Fin 2) (p : Fin (2 * 2 ^ ℓ)) :
    family3AFin hℓ (family3CycleEquiv hℓ (r, p)) =
      family3CycleEquiv hℓ
        (r + 1,
          ⟨(if r = 0 then (2 ^ ℓ - 1) * p.val + 2 * 2 ^ ℓ - 1
            else (2 ^ ℓ - 1) * p.val + 2 ^ ℓ - 1) % (2 * 2 ^ ℓ),
            Nat.mod_lt _ (by positivity)⟩) := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hk2 : 2 ^ ℓ % 2 = 0 := two_pow_mod_two hℓ
  have hp := p.isLt
  have hpair : (family3AFin hℓ (family3CycleEquiv hℓ (r, p))).val =
      let x := family3CycleToVal (2 ^ ℓ) r p.val
      if x % 2 = 0 then x + 1 else x - 1 := by
    by_cases hev : (family3CycleEquiv hℓ (r, p)).val % 2 = 0
    · rw [family3AFin, pairSwapPerm_apply_even _ hev]
      change family3CycleToVal (2 ^ ℓ) r p.val + 1 = _
      change family3CycleToVal (2 ^ ℓ) r p.val % 2 = 0 at hev
      simp [hev]
    · have hodd : (family3CycleEquiv hℓ (r, p)).val % 2 = 1 := by omega
      rw [family3AFin, pairSwapPerm_apply_odd _ hodd]
      change family3CycleToVal (2 ^ ℓ) r p.val - 1 = _
      change family3CycleToVal (2 ^ ℓ) r p.val % 2 = 1 at hodd
      have hne : family3CycleToVal (2 ^ ℓ) r p.val % 2 ≠ 0 := by omega
      simp [hne]
  apply Fin.ext
  rw [hpair]
  rcases fin2_cases r with rfl | rfl
  · change (let x := family3CycleToVal (2 ^ ℓ) 0 p.val
      if x % 2 = 0 then x + 1 else x - 1) =
      family3CycleToVal (2 ^ ℓ) 1 (((2 ^ ℓ - 1) * p.val + 2 * 2 ^ ℓ - 1) % (2 * 2 ^ ℓ))
    rw [mod_mul_sub_one_r0 hk hp]
    exact family3AFin_apply_val_r0 hk hk2 hp
  · change (let x := family3CycleToVal (2 ^ ℓ) 1 p.val
      if x % 2 = 0 then x + 1 else x - 1) =
      family3CycleToVal (2 ^ ℓ) (1 + 1)
        ((if (1 : Fin 2) = 0 then (2 ^ ℓ - 1) * p.val + 2 * 2 ^ ℓ - 1
          else (2 ^ ℓ - 1) * p.val + 2 ^ ℓ - 1) % (2 * 2 ^ ℓ))
    simp only [Fin.reduceEq, ↓reduceIte, show (1 : Fin 2) + 1 = 0 by decide]
    rw [mod_mul_sub_one_r1 hk hp]
    exact family3AFin_apply_val_r1 hk hk2 hp

/-- `family3AFin` maps every element of either cycle of `family3BFin` into the opposite cycle. -/
theorem family3AFin_swap {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (r : Fin 2) (p : Fin (2 * 2 ^ ℓ)) :
    ((family3CycleEquiv hℓ).symm (family3AFin hℓ (family3CycleEquiv hℓ (r, p)))).1 ≠ r := by
  rw [family3AFin_apply_cycle hℓ r p, Equiv.symm_apply_apply]
  dsimp only
  fin_cases r <;> decide

/-- Commutation relation `a * b = b ^ (2 ^ ℓ - 1) * a` of Theorem 3.3. -/
theorem family3_comm_rel {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    family3AFin hℓ * family3BFin hℓ = family3BFin hℓ ^ (2 ^ ℓ - 1) * family3AFin hℓ := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  ext x
  obtain ⟨⟨r, p⟩, rfl⟩ := (family3CycleEquiv hℓ).surjective x
  simp only [Equiv.Perm.mul_apply, family3BFin]
  rw [twoCyclePerm_apply, family3AFin_apply_cycle, family3AFin_apply_cycle, twoCyclePerm_pow_apply]
  apply congrArg (fun z ↦ (family3CycleEquiv hℓ z).val)
  refine Prod.ext rfl (Fin.ext ?_)
  dsimp only
  rw [Nat.mod_add_mod]
  have hsub : ∀ c : ℕ, 1 ≤ c →
      ((2 ^ ℓ - 1) * ((p.val + 1) % (2 * 2 ^ ℓ)) + c - 1) % (2 * 2 ^ ℓ) =
        ((2 ^ ℓ - 1) * p.val + c - 1 + (2 ^ ℓ - 1)) % (2 * 2 ^ ℓ) := by
    intro c hc
    have h1 : (2 ^ ℓ - 1) * ((p.val + 1) % (2 * 2 ^ ℓ)) + c - 1 =
        (2 ^ ℓ - 1) * ((p.val + 1) % (2 * 2 ^ ℓ)) + (c - 1) := by omega
    have h2 : (2 ^ ℓ - 1) * p.val + c - 1 + (2 ^ ℓ - 1) =
        (2 ^ ℓ - 1) * (p.val + 1) + (c - 1) := by
      have hmul : (2 ^ ℓ - 1) * (p.val + 1) = (2 ^ ℓ - 1) * p.val + (2 ^ ℓ - 1) := by ring
      omega
    rw [h1, h2]
    change (2 ^ ℓ - 1) * ((p.val + 1) % (2 * 2 ^ ℓ)) + (c - 1) ≡
      (2 ^ ℓ - 1) * (p.val + 1) + (c - 1) [MOD (2 * 2 ^ ℓ)]
    exact ((Nat.mod_modEq (p.val + 1) (2 * 2 ^ ℓ)).mul_left (2 ^ ℓ - 1)).add_right (c - 1)
  split_ifs
  · exact hsub (2 * 2 ^ ℓ) (by omega)
  · exact hsub (2 ^ ℓ) (by omega)

private def family3GroupFin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Subgroup (Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ)))) :=
  Subgroup.closure
    ({family3AFin hℓ, family3BFin hℓ} : Set (Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ)))))

private lemma family3GroupFin_spec {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (∀ g : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))),
      g ∈ family3GroupFin hℓ ↔
        ∃ (j : Fin (2 * 2 ^ ℓ)) (i : Fin 2),
          g = family3BFin hℓ ^ j.val * family3AFin hℓ ^ i.val) ∧
    (∀ (j₁ j₂ : Fin (2 * 2 ^ ℓ)) (i₁ i₂ : Fin 2),
      family3BFin hℓ ^ j₁.val * family3AFin hℓ ^ i₁.val =
        family3BFin hℓ ^ j₂.val * family3AFin hℓ ^ i₂.val → j₁ = j₂ ∧ i₁ = i₂) ∧
    Nat.card (family3GroupFin hℓ) = 2 * (2 * 2 ^ ℓ) ∧
    HasNoNonIdFixedPoints (family3GroupFin hℓ) :=
  twoCycleSubgroup_spec (by positivity) (family3CycleEquiv hℓ) (family3AFin hℓ)
    (2 ^ ℓ - 1) (pairSwapPerm_sq (2 * 2 ^ ℓ)) (family3AFin_swap hℓ) (family3_comm_rel hℓ)

private lemma family3GroupFin_not_comm {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    family3AFin hℓ * family3BFin hℓ ≠ family3BFin hℓ * family3AFin hℓ := by
  intro hcomm
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hpow : family3BFin hℓ ^ (2 ^ ℓ - 1) = family3BFin hℓ ^ 1 := by
    apply mul_right_cancel (b := family3AFin hℓ)
    rw [← family3_comm_rel hℓ, pow_one, hcomm]
  have h0 := Equiv.Perm.congr_fun hpow
    (family3CycleEquiv hℓ (0, ⟨0, by positivity⟩))
  simp only [family3BFin, twoCyclePerm_pow_apply] at h0
  have hval := congrArg (fun z : Fin 2 × Fin (2 * 2 ^ ℓ) ↦ z.2.val)
    ((family3CycleEquiv hℓ).injective h0)
  dsimp only at hval
  rw [zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma orderOf_family3Fin_eq_two_iff {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (j : Fin (2 * 2 ^ ℓ)) (i : Fin 2) :
    orderOf (family3BFin hℓ ^ j.val * family3AFin hℓ ^ i.val) = 2 ↔
      (i = 0 ∧ j.val = 2 ^ ℓ) ∨ (i = 1 ∧ j.val % 2 = 0) := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hkpos : 0 < 2 * 2 ^ ℓ := by positivity
  have hordB : orderOf (family3BFin hℓ) = 2 * 2 ^ ℓ :=
    orderOf_twoCyclePerm hkpos (family3CycleEquiv hℓ)
  have hunique := (family3GroupFin_spec hℓ).2.1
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
    have hsq : family3BFin hℓ ^ j.val * family3BFin hℓ ^ j.val = 1 ↔
        2 * 2 ^ ℓ ∣ 2 * j.val := by
      rw [← pow_add, ← two_mul, orderOf_dvd_iff_pow_eq_one.symm, hordB]
    have hne : family3BFin hℓ ^ j.val ≠ 1 ↔ j.val ≠ 0 := by
      constructor
      · intro h hj; exact h (by simp [hj])
      · intro hj h1
        have h0 : family3BFin hℓ ^ j.val * family3AFin hℓ ^ (0 : Fin 2).val =
            family3BFin hℓ ^ (⟨0, hkpos⟩ : Fin (2 * 2 ^ ℓ)).val *
              family3AFin hℓ ^ (0 : Fin 2).val := by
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
    have hne : family3BFin hℓ ^ j.val * family3AFin hℓ ≠ 1 := by
      intro h1
      have h0 : family3BFin hℓ ^ j.val * family3AFin hℓ ^ (1 : Fin 2).val =
          family3BFin hℓ ^ (⟨0, hkpos⟩ : Fin (2 * 2 ^ ℓ)).val *
            family3AFin hℓ ^ (0 : Fin 2).val := by
        simpa using h1
      exact absurd (hunique j ⟨0, hkpos⟩ 1 0 h0).2 (by decide)
    have ha2 : family3AFin hℓ * family3AFin hℓ = 1 := pairSwapPerm_sq (2 * 2 ^ ℓ)
    rw [and_iff_left hne,
      pow_mul_sq_of_comm_rel ha2 (family3_comm_rel hℓ) j.val,
      ← orderOf_dvd_iff_pow_eq_one, hordB]
    have h1 : 1 + (2 ^ ℓ - 1) = 2 ^ ℓ := by omega
    rw [h1, Nat.mul_dvd_mul_iff_right (by omega : 0 < 2 ^ ℓ), Nat.dvd_iff_mod_eq_zero]

private lemma family3GroupFin_card_orderTwo {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Nat.card {g : family3GroupFin hℓ // orderOf g.1 = 2} = 2 ^ ℓ + 1 := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hspec := family3GroupFin_spec hℓ
  have hmem := hspec.1
  have hunique := hspec.2.1
  let jk : Fin (2 * 2 ^ ℓ) := ⟨2 ^ ℓ, by omega⟩
  let eHalf : {g : family3GroupFin hℓ // orderOf g.1 = 2} :=
    ⟨⟨family3BFin hℓ ^ jk.val * family3AFin hℓ ^ (0 : Fin 2).val,
      (hmem _).mpr ⟨jk, 0, rfl⟩⟩,
      (orderOf_family3Fin_eq_two_iff hℓ jk 0).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let f : Fin (2 ^ ℓ + 1) → {g : family3GroupFin hℓ // orderOf g.1 = 2} := fun m ↦
    if hm : m.val < 2 ^ ℓ then
      ⟨⟨family3BFin hℓ ^ (2 * m.val) * family3AFin hℓ ^ (1 : Fin 2).val,
        (hmem _).mpr ⟨⟨2 * m.val, by omega⟩, 1, rfl⟩⟩,
        (orderOf_family3Fin_eq_two_iff hℓ ⟨2 * m.val, by omega⟩ 1).mpr
          (Or.inr ⟨rfl, by dsimp; omega⟩)⟩
    else eHalf
  have hbij : Function.Bijective f := by
    constructor
    · intro m₁ m₂ hEq
      have hval : (f m₁).1.1 = (f m₂).1.1 := congrArg (fun z ↦ z.1.1) hEq
      dsimp only [f] at hval
      split_ifs at hval with h₁ h₂ h₂
      · have hfin := (hunique ⟨2 * m₁.val, by omega⟩ ⟨2 * m₂.val, by omega⟩ 1 1 hval).1
        have h2 := congrArg (fun z : Fin (2 * 2 ^ ℓ) ↦ z.val) hfin
        dsimp only at h2
        exact Fin.ext (by omega)
      · exact absurd (hunique ⟨2 * m₁.val, by omega⟩ jk 1 0 hval).2 (by decide)
      · exact absurd (hunique jk ⟨2 * m₂.val, by omega⟩ 0 1 hval).2 (by decide)
      · exact Fin.ext (by omega)
    · rintro ⟨⟨g, hg⟩, hord⟩
      rcases (hmem g).mp hg with ⟨j, i, rfl⟩
      rcases (orderOf_family3Fin_eq_two_iff hℓ j i).mp hord with ⟨rfl, hj⟩ | ⟨rfl, hev⟩
      · refine ⟨⟨2 ^ ℓ, by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
        simp [f, eHalf, jk, hj]
      · have hm : j.val / 2 < 2 ^ ℓ := by omega
        refine ⟨⟨j.val / 2, by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
        have h2 : 2 * (j.val / 2) = j.val := by omega
        simp [f, hm, h2]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

end FinGenerators

section Family3Group

private def family3Equiv {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    Fin (2 * (2 * 2 ^ ℓ)) ≃ F :=
  (finCongr (by omega : 2 * (2 * 2 ^ ℓ) = Fintype.card F)).trans c

private def family3PermMulEquiv {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))) ≃* Equiv.Perm F where
  toEquiv := (family3Equiv c hq).permCongr
  map_mul' σ τ := (family3Equiv c hq).permCongr_mul σ τ

/-- Generator `a` of the Family 3 subgroup `G₃ ≤ Equiv.Perm F` in Theorem 3.3. -/
def family3A {F : Type*} [Fintype F] {ℓ : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) : Equiv.Perm F :=
  family3PermMulEquiv c hq (family3AFin hℓ)

/-- Generator `b` of the Family 3 subgroup `G₃ ≤ Equiv.Perm F` in Theorem 3.3. -/
def family3B {F : Type*} [Fintype F] {ℓ : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) : Equiv.Perm F :=
  family3PermMulEquiv c hq (family3BFin hℓ)

/-- The Family 3 subgroup `G₃ = ⟨a, b⟩ ≤ Equiv.Perm F` of Theorem 3.3. -/
def family3Group {F : Type*} [Fintype F] {ℓ : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) : Subgroup (Equiv.Perm F) :=
  Subgroup.closure ({family3A c hℓ hq, family3B c hℓ hq} : Set (Equiv.Perm F))

private lemma family3Group_eq_map {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    family3Group c hℓ hq =
      (family3GroupFin hℓ).map (family3PermMulEquiv c hq).toMonoidHom := by
  unfold family3Group family3GroupFin family3A family3B
  rw [MonoidHom.map_closure, Set.image_pair]
  rfl

/-- Theorem 3.3: the subgroup `G₃ = ⟨a, b⟩ ≤ Equiv.Perm F` consists of all
elements `b^j * a^i` (`0 ≤ j < 2 * 2^ℓ`, `0 ≤ i ≤ 1`), has order `|F| = 4 * 2^ℓ`, and has no
non-identity fixed points. -/
theorem family3Group_spec {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    (∀ g : Equiv.Perm F, g ∈ family3Group c hℓ hq ↔
      ∃ (j : Fin (2 * 2 ^ ℓ)) (i : Fin 2),
        g = family3B c hℓ hq ^ j.val * family3A c hℓ hq ^ i.val) ∧
    Nat.card (family3Group c hℓ hq) = Fintype.card F ∧
    HasNoNonIdFixedPoints (family3Group c hℓ hq) := by
  let Φ := family3PermMulEquiv c hq
  have hmap := family3Group_eq_map c hℓ hq
  have hspec := family3GroupFin_spec hℓ
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rw [hmap, Subgroup.mem_map]
    constructor
    · rintro ⟨g₀, hg₀, rfl⟩
      rcases (hspec.1 g₀).mp hg₀ with ⟨j, i, rfl⟩
      exact ⟨j, i, by simp [family3A, family3B]⟩
    · rintro ⟨j, i, rfl⟩
      refine ⟨family3BFin hℓ ^ j.val * family3AFin hℓ ^ i.val,
        (hspec.1 _).mpr ⟨j, i, rfl⟩, ?_⟩
      simp [family3A, family3B]
  · rw [hmap]
    have heq : family3GroupFin hℓ ≃ (family3GroupFin hℓ).map Φ.toMonoidHom :=
      (Φ.subgroupMap (family3GroupFin hℓ)).toEquiv
    rw [← Nat.card_congr heq, hspec.2.2.1, hq]
    omega
  · rw [hasNoNonIdFixedPoints_iff, hmap]
    intro g hg hne x
    rcases Subgroup.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    have hg₀ne : g₀ ≠ 1 := by
      intro h1
      exact hne (by simp [h1])
    let e := family3Equiv c hq
    intro hfix
    have hfix₀ : g₀ (e.symm x) = e.symm x := by
      apply e.injective
      simpa [Φ, family3PermMulEquiv, Equiv.permCongr_apply, e] using hfix
    exact (hasNoNonIdFixedPoints_iff.mp hspec.2.2.2) g₀ hg₀ hg₀ne (e.symm x) hfix₀

/-- `family3Group` is non-abelian (used in Remark 3.4 and Theorem 3.5). -/
theorem family3Group_not_abelian {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    ∃ g₁ ∈ family3Group c hℓ hq, ∃ g₂ ∈ family3Group c hℓ hq, g₁ * g₂ ≠ g₂ * g₁ := by
  have ha : family3A c hℓ hq ∈ family3Group c hℓ hq :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hb : family3B c hℓ hq ∈ family3Group c hℓ hq :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨family3A c hℓ hq, ha, family3B c hℓ hq, hb, ?_⟩
  intro hcomm
  have hcommFin : family3AFin hℓ * family3BFin hℓ = family3BFin hℓ * family3AFin hℓ := by
    apply (family3PermMulEquiv c hq).injective
    simpa [family3A, family3B, map_mul] using hcomm
  exact family3GroupFin_not_comm hℓ hcommFin

/-- `family3Group` has exactly `2 ^ ℓ + 1` elements of order `2` (used in Remark 3.4 and
Theorem 3.5). -/
theorem family3Group_card_orderTwo {F : Type*} [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    Nat.card {g : family3Group c hℓ hq // orderOf g.1 = 2} = 2 ^ ℓ + 1 := by
  let Φ := family3PermMulEquiv c hq
  have hmap := family3Group_eq_map c hℓ hq
  let eSub : family3GroupFin hℓ ≃* family3Group c hℓ hq :=
    (Φ.subgroupMap (family3GroupFin hℓ)).trans (MulEquiv.subgroupCongr hmap.symm)
  have heSub_val : ∀ g : family3GroupFin hℓ, (eSub g).1 = Φ g.1 := fun _ ↦ rfl
  let eOrd : {g : family3GroupFin hℓ // orderOf g.1 = 2} ≃
      {g : family3Group c hℓ hq // orderOf g.1 = 2} :=
    { toFun := fun g ↦ ⟨eSub g.1, by rw [heSub_val, Φ.orderOf_eq, g.2]⟩
      invFun := fun g ↦ ⟨eSub.symm g.1, by
        have h1 : Φ (eSub.symm g.1).1 = g.1.1 := by
          rw [← heSub_val, MulEquiv.apply_symm_apply]
        rw [← Φ.orderOf_eq, h1, g.2]⟩
      left_inv := fun g ↦ Subtype.ext (eSub.symm_apply_apply g.1)
      right_inv := fun g ↦ Subtype.ext (eSub.apply_symm_apply g.1) }
  rw [← Nat.card_congr eOrd, family3GroupFin_card_orderTwo hℓ]

/-- A bivariate polynomial `f ∈ F[X, Y]` is a Family 3 permutation group polynomial if it is a
permutation group polynomial for `family3Group c hℓ hq`. -/
def IsFamily3Poly {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ)
    (f : MvPolynomial (Fin 2) F) : Prop :=
  IsPermGroupPolyFor c (family3Group c hℓ hq) f

lemma isFamily3Poly_iff {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hℓ : 2 ≤ ℓ} {hq : Fintype.card F = 4 * 2 ^ ℓ}
    {f : MvPolynomial (Fin 2) F} :
    IsFamily3Poly c hℓ hq f ↔ IsPermGroupPolyFor c (family3Group c hℓ hq) f := Iff.rfl

/-- Existence of a Family 3 permutation group polynomial over any finite field of cardinality
`4 * 2 ^ ℓ` (`ℓ ≥ 2`). -/
theorem exists_family3Poly {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ) :
    ∃ f : MvPolynomial (Fin 2) F, IsFamily3Poly c hℓ hq f := by
  have hspec := family3Group_spec c hℓ hq
  exact exists_permGroupPolyFor c (family3Group c hℓ hq) hspec.2.1 hspec.2.2

end Family3Group

section Companion

private def family3CompExpVal (k x : ℕ) : ℕ :=
  if x < k then
    if x % 2 = 0 then 2 * x else 2 * x - 1
  else if x = k then 0
  else if x = k + 1 then 1
  else if x < 2 * k then
    if x % 2 = 0 then 2 * x - (2 * k - 1) else 2 * x - 2 - 2 * k
  else if x < 3 * k then
    if x % 2 = 0 then 2 * (x - 2 * k) + 3 else 2 * (x - 2 * k)
  else
    if x % 2 = 0 then 2 * (x - 3 * k) + 3 else 2 * (x - 3 * k)

private def family3CompUVal (k x : ℕ) : Fin 2 :=
  if x < k then 0
  else if x < 2 * k then 1
  else if x < 3 * k then 0
  else 1

private lemma family3CompExpVal_lt {k : ℕ} (hk : 4 ≤ k) (hk2 : k % 2 = 0)
    {x : ℕ} (hx : x < 2 * (2 * k)) :
    family3CompExpVal k x < 2 * k := by
  unfold family3CompExpVal
  split_ifs <;> omega

/-- Exponent function `e : Fin (4k) → Fin (2k)` in the piecewise definition of `h` in Theorem
4.10. -/
def family3CompExp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) : Fin (2 * 2 ^ ℓ) :=
  ⟨family3CompExpVal (2 ^ ℓ) x.val,
    family3CompExpVal_lt (four_le_two_pow hℓ) (two_pow_mod_two hℓ) x.isLt⟩

/-- Indicator `u : Fin (4k) → Fin 2` of whether `a` is applied in the piecewise definition of `h`
in Theorem 4.10. -/
def family3CompU {ℓ : ℕ} (_hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) : Fin 2 :=
  family3CompUVal (2 ^ ℓ) x.val

private def family3CompInvVal (k e : ℕ) (u : Fin 2) : ℕ :=
  if u = 0 then
    if e % 4 = 0 then e / 2
    else if e % 4 = 1 then (e + 1) / 2
    else if e % 4 = 2 then 2 * k + e / 2
    else 2 * k + (e - 3) / 2
  else
    if e = 0 then k
    else if e = 1 then k + 1
    else if e % 4 = 0 then k + e / 2 + 1
    else if e % 4 = 1 then k + (e - 1) / 2
    else if e % 4 = 2 then 3 * k + e / 2
    else 3 * k + (e - 3) / 2

private lemma family3CompInv_left {k : ℕ} (hk : 4 ≤ k) (hk4 : k % 4 = 0)
    {x : ℕ} (hx : x < 2 * (2 * k)) :
    family3CompInvVal k (family3CompExpVal k x) (family3CompUVal k x) = x := by
  unfold family3CompExpVal family3CompUVal
  by_cases h1 : x < k
  · simp only [h1, ↓reduceIte, family3CompInvVal]
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte]; split_ifs <;> omega
    · simp only [hev, ↓reduceIte]; split_ifs <;> omega
  · by_cases h2 : x = k
    · subst h2
      have hlt : x < 2 * x := by omega
      simp only [lt_irrefl, hlt, ↓reduceIte, family3CompInvVal, Fin.reduceEq]
    · by_cases h3 : x = k + 1
      · subst h3
        have hlt : k + 1 < 2 * k := by omega
        simp only [h1, h2, hlt, ↓reduceIte, family3CompInvVal, Fin.reduceEq, Nat.one_ne_zero]
      · by_cases h4 : x < 2 * k
        · simp only [h1, h2, h3, h4, ↓reduceIte, family3CompInvVal, Fin.reduceEq]
          by_cases hev : x % 2 = 0
          · simp only [hev, ↓reduceIte]; split_ifs <;> omega
          · simp only [hev, ↓reduceIte]; split_ifs <;> omega
        · by_cases h5 : x < 3 * k
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, family3CompInvVal]
            by_cases hev : x % 2 = 0
            · simp only [hev, ↓reduceIte]; split_ifs <;> omega
            · simp only [hev, ↓reduceIte]; split_ifs <;> omega
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, family3CompInvVal, Fin.reduceEq]
            by_cases hev : x % 2 = 0
            · simp only [hev, ↓reduceIte,
                show 2 * (x - 3 * k) + 3 ≠ 0 by omega,
                show 2 * (x - 3 * k) + 3 ≠ 1 by omega,
                show (2 * (x - 3 * k) + 3) % 4 ≠ 0 by omega,
                show (2 * (x - 3 * k) + 3) % 4 ≠ 1 by omega,
                show (2 * (x - 3 * k) + 3) % 4 ≠ 2 by omega]
              omega
            · simp only [hev, ↓reduceIte,
                show 2 * (x - 3 * k) ≠ 0 by omega,
                show 2 * (x - 3 * k) ≠ 1 by omega,
                show (2 * (x - 3 * k)) % 4 = 2 by omega,
                show (2 : ℕ) ≠ 0 by omega,
                show (2 : ℕ) ≠ 1 by omega]
              omega

private lemma family3CompPair_bijective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Bijective (fun x : Fin (2 * (2 * 2 ^ ℓ)) ↦
      (family3CompExp hℓ x, family3CompU hℓ x)) := by
  have hinj : Function.Injective (fun x : Fin (2 * (2 * 2 ^ ℓ)) ↦
      (family3CompExp hℓ x, family3CompU hℓ x)) := by
    intro x₁ x₂ hEq
    have hE : family3CompExpVal (2 ^ ℓ) x₁.val = family3CompExpVal (2 ^ ℓ) x₂.val :=
      congrArg (fun z ↦ z.1.val) hEq
    have hU : family3CompUVal (2 ^ ℓ) x₁.val = family3CompUVal (2 ^ ℓ) x₂.val :=
      congrArg Prod.snd hEq
    have h1 := family3CompInv_left (four_le_two_pow hℓ) (two_pow_mod_four hℓ) x₁.isLt
    have h2 := family3CompInv_left (four_le_two_pow hℓ) (two_pow_mod_four hℓ) x₂.isLt
    rw [hE, hU] at h1
    exact Fin.ext (h1.symm.trans h2)
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  simp [Fintype.card_prod, mul_comm]

private lemma family3CompU_apply_a {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) :
    family3CompU hℓ (family3AFin hℓ x) = family3CompU hℓ x := by
  have hk2 : 2 ^ ℓ % 2 = 0 := two_pow_mod_two hℓ
  have hx := x.isLt
  unfold family3CompU family3CompUVal
  by_cases hev : x.val % 2 = 0
  · have ha : (family3AFin hℓ x).val = x.val + 1 := pairSwapPerm_apply_even x hev
    rw [ha]
    split_ifs <;> first | rfl | omega
  · have hodd : x.val % 2 = 1 := by omega
    have ha : (family3AFin hℓ x).val = x.val - 1 := pairSwapPerm_apply_odd x hodd
    rw [ha]
    split_ifs <;> first | rfl | omega

private def family3CompY {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) :
    Fin (2 * (2 * 2 ^ ℓ)) :=
  (family3AFin hℓ ^ (family3CompU hℓ x).val) x

private lemma family3CompY_involutive {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Involutive (family3CompY hℓ) := by
  intro x
  dsimp only [family3CompY]
  rcases fin2_cases (family3CompU hℓ x) with hu0 | hu1
  · rw [hu0, Fin.val_zero, pow_zero, Equiv.Perm.one_apply, hu0, Fin.val_zero, pow_zero,
      Equiv.Perm.one_apply]
  · rw [hu1, Fin.val_one, pow_one, family3CompU_apply_a hℓ x, hu1, Fin.val_one, pow_one,
      ← Equiv.Perm.mul_apply, family3AFin, pairSwapPerm_sq, Equiv.Perm.one_apply]

/-- Local copy of `cycleExpA (2 * k)` from Lemma 4.7. -/
private def family3CycleExpA (k p : ℕ) : ℕ :=
  if p < k then 2 * k - 2 - 2 * p else 2 * k - 2 - 2 * (p - k)

/-- Local copy of `cycleExpB (2 * k)` from Lemma 4.7. -/
private def family3CycleExpB (k p : ℕ) : ℕ :=
  if p < k then 2 * p else 2 * (p - k)

private lemma family3CompExp_eq_cycleExp_val {k : ℕ} (hk : 4 ≤ k) (hk2 : k % 2 = 0)
    {x : ℕ} (hx : x < 2 * (2 * k)) :
    let y := if family3CompUVal k x = 0 then x else if x % 2 = 0 then x + 1 else x - 1
    let rp := family3CycleInv k y
    family3CompExpVal k x =
      if rp.1 = 0 then family3CycleExpB k rp.2 else family3CycleExpA k rp.2 + 1 := by
  dsimp only
  unfold family3CompExpVal family3CompUVal
  by_cases h1 : x < k
  · simp only [h1, ↓reduceIte]
    by_cases hev : x % 2 = 0
    · simp only [hev, ↓reduceIte, family3CycleInv, h1, family3CycleExpB]
    · simp only [hev, ↓reduceIte, family3CycleInv, h1, Fin.reduceEq, family3CycleExpA,
        show ¬(2 * k - x < k) by omega]
      omega
  · by_cases h2 : x = k
    · subst h2
      have hlt : x < 2 * x := by omega
      simp only [lt_irrefl, hlt, hk2, ↓reduceIte, Fin.reduceEq, family3CycleInv,
        show ¬(x + 1 < x) by omega, show x + 1 ≠ x by omega, family3CycleExpB]
      omega
    · by_cases h3 : x = k + 1
      · subst h3
        have hlt : k + 1 < 2 * k := by omega
        have hodd : (k + 1) % 2 ≠ 0 := by omega
        have hsub : k + 1 - 1 = k := by omega
        simp only [h1, h2, hlt, hodd, hsub, ↓reduceIte, Fin.reduceEq, family3CycleInv,
          lt_irrefl, family3CycleExpA, show k - 1 < k by omega]
        omega
      · by_cases h4 : x < 2 * k
        · simp only [h1, h2, h3, h4, ↓reduceIte, Fin.reduceEq]
          by_cases hev : x % 2 = 0
          · simp only [hev, ↓reduceIte, family3CycleInv,
              show ¬(x + 1 < k) by omega, show x + 1 ≠ k by omega,
              show x + 1 ≠ k + 1 by omega, show x + 1 < 2 * k by omega,
              show (x + 1) % 2 ≠ 0 by omega, Fin.reduceEq, family3CycleExpA,
              show 2 * k - (x + 1) < k by omega]
            omega
          · simp only [hev, ↓reduceIte, family3CycleInv,
              show ¬(x - 1 < k) by omega, show x - 1 ≠ k by omega,
              show x - 1 ≠ k + 1 by omega, show x - 1 < 2 * k by omega,
              show (x - 1) % 2 = 0 by omega, family3CycleExpB]
            omega
        · by_cases h5 : x < 3 * k
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]
            by_cases h2k : x = 2 * k
            · subst h2k
              simp only [show 2 * k % 2 = 0 by omega, ↓reduceIte, family3CycleInv,
                show ¬(2 * k < k) by omega, show 2 * k ≠ k by omega,
                show 2 * k ≠ k + 1 by omega, lt_irrefl, Fin.reduceEq, family3CycleExpA,
                show k - 2 < k by omega]
              omega
            · by_cases hev : x % 2 = 0
              · simp only [hev, ↓reduceIte, family3CycleInv, h1, h2, h3, h4, h2k, h5,
                  Fin.reduceEq, family3CycleExpA, show 3 * k - 2 - x < k by omega]
                omega
              · simp only [hev, ↓reduceIte, family3CycleInv, h1, h2, h3, h4, h2k, h5,
                  family3CycleExpB, show x - 2 * k < k by omega]
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte, Fin.reduceEq]
            by_cases hev : x % 2 = 0
            · simp only [hev, ↓reduceIte, family3CycleInv,
                show ¬(x + 1 < k) by omega, show x + 1 ≠ k by omega,
                show x + 1 ≠ k + 1 by omega, show ¬(x + 1 < 2 * k) by omega,
                show x + 1 ≠ 2 * k by omega, show ¬(x + 1 < 3 * k) by omega,
                show x + 1 ≠ 3 * k by omega, show (x + 1) % 2 ≠ 0 by omega,
                Fin.reduceEq, family3CycleExpA, show ¬(5 * k - 1 - (x + 1) < k) by omega]
              omega
            · by_cases h3k : x = 3 * k + 1
              · subst h3k
                have hsub : 3 * k + 1 - 1 = 3 * k := by omega
                simp only [show (3 * k + 1) % 2 ≠ 0 by omega, hsub, ↓reduceIte,
                  family3CycleInv, show ¬(3 * k < k) by omega, show 3 * k ≠ k by omega,
                  show 3 * k ≠ k + 1 by omega, show ¬(3 * k < 2 * k) by omega,
                  show 3 * k ≠ 2 * k by omega, lt_irrefl, family3CycleExpB,
                  show ¬(k + 1 < k) by omega]
                omega
              · simp only [hev, ↓reduceIte, family3CycleInv,
                  show ¬(x - 1 < k) by omega, show x - 1 ≠ k by omega,
                  show x - 1 ≠ k + 1 by omega, show ¬(x - 1 < 2 * k) by omega,
                  show x - 1 ≠ 2 * k by omega, show ¬(x - 1 < 3 * k) by omega,
                  show x - 1 ≠ 3 * k by omega, show (x - 1) % 2 = 0 by omega,
                  family3CycleExpB, show ¬(x - 1 + 1 - 2 * k < k) by omega]
                omega

/-- In cycle coordinates `y(x) = ψ(r, p)`, the exponent `e(x)` in Theorem 4.10
equals `cycleExpB (2k) p` on cycle `0` and `cycleExpA (2k) p + 1` on cycle `1`. -/
private lemma family3CompExp_eq_cycleExp {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) :
    let rp := (family3CycleEquiv hℓ).symm (family3CompY hℓ x)
    (family3CompExp hℓ x).val =
      if rp.1 = 0 then family3CycleExpB (2 ^ ℓ) rp.2.val
      else family3CycleExpA (2 ^ ℓ) rp.2.val + 1 := by
  have hy_val : (family3CompY hℓ x).val =
      if family3CompUVal (2 ^ ℓ) x.val = 0 then x.val
      else if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
    dsimp only [family3CompY, family3CompU]
    split_ifs with hu0 hev
    · rw [hu0]; simp
    · have hu1 : family3CompUVal (2 ^ ℓ) x.val = 1 := by
        rcases fin2_cases (family3CompUVal (2 ^ ℓ) x.val) with h | h
        · exact absurd h hu0
        · exact h
      rw [hu1, Fin.val_one, pow_one]
      exact pairSwapPerm_apply_even x hev
    · have hu1 : family3CompUVal (2 ^ ℓ) x.val = 1 := by
        rcases fin2_cases (family3CompUVal (2 ^ ℓ) x.val) with h | h
        · exact absurd h hu0
        · exact h
      rw [hu1, Fin.val_one, pow_one]
      exact pairSwapPerm_apply_odd x (by omega)
  dsimp only
  change family3CompExpVal (2 ^ ℓ) x.val =
    if (family3CycleInv (2 ^ ℓ) (family3CompY hℓ x).val).1 = 0 then
      family3CycleExpB (2 ^ ℓ) (family3CycleInv (2 ^ ℓ) (family3CompY hℓ x).val).2
    else
      family3CycleExpA (2 ^ ℓ) (family3CycleInv (2 ^ ℓ) (family3CompY hℓ x).val).2 + 1
  rw [hy_val]
  exact family3CompExp_eq_cycleExp_val (four_le_two_pow hℓ) (two_pow_mod_two hℓ) x.isLt

private def family3CompFun {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (x : Fin (2 * (2 * 2 ^ ℓ))) :
    Fin (2 * (2 * 2 ^ ℓ)) :=
  (family3BFin hℓ ^ (family3CompExp hℓ x).val * family3AFin hℓ ^ (family3CompU hℓ x).val) x

private lemma family3_cycle0_inj {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Injective (fun p : Fin (2 * 2 ^ ℓ) ↦
      (family3BFin hℓ ^ family3CycleExpB (2 ^ ℓ) p.val) (family3CycleEquiv hℓ (0, p))) := by
  have hshift : ∀ p : Fin (2 * 2 ^ ℓ),
      (p.val + family3CycleExpB (2 ^ ℓ) p.val) % (2 * 2 ^ ℓ) = (3 * p.val) % (2 * 2 ^ ℓ) := by
    intro p
    have hp := p.isLt
    unfold family3CycleExpB
    split_ifs with hlt
    · congr 1; omega
    · have h1 : p.val + 2 * (p.val - 2 ^ ℓ) + 2 * 2 ^ ℓ = 3 * p.val := by omega
      rw [← Nat.add_mod_right _ (2 * 2 ^ ℓ), h1]
  intro p₁ p₂ hEq
  dsimp only at hEq
  simp only [family3BFin, twoCyclePerm_pow_apply] at hEq
  have hmod : (3 * p₁.val) % (2 * 2 ^ ℓ) = (3 * p₂.val) % (2 * 2 ^ ℓ) := by
    have h := congrArg (fun z : Fin 2 × Fin (2 * 2 ^ ℓ) ↦ z.2.val)
      ((family3CycleEquiv hℓ).injective hEq)
    dsimp only at h
    rwa [hshift p₁, hshift p₂] at h
  have h2pow : 2 * 2 ^ ℓ = 2 ^ (ℓ + 1) := by rw [pow_succ']
  have hcop : Nat.Coprime 3 (2 * 2 ^ ℓ) := by
    rw [h2pow]
    exact Nat.Coprime.pow_right (ℓ + 1) (by decide)
  have hmod3 : (3 * p₁.val) ≡ (3 * p₂.val) [MOD (2 * 2 ^ ℓ)] := hmod
  have hmodp : p₁.val ≡ p₂.val [MOD (2 * 2 ^ ℓ)] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hmod3
  have hlt₁ : p₁.val % (2 * 2 ^ ℓ) = p₁.val := Nat.mod_eq_of_lt p₁.isLt
  have hlt₂ : p₂.val % (2 * 2 ^ ℓ) = p₂.val := Nat.mod_eq_of_lt p₂.isLt
  exact Fin.ext (by rw [← hlt₁, ← hlt₂]; exact hmodp)

private lemma family3_cycle1_inj {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Injective (fun p : Fin (2 * 2 ^ ℓ) ↦
      (family3BFin hℓ ^ (family3CycleExpA (2 ^ ℓ) p.val + 1)) (family3CycleEquiv hℓ (1, p))) := by
  have hk : 4 ≤ 2 ^ ℓ := four_le_two_pow hℓ
  have hshift : ∀ p : Fin (2 * 2 ^ ℓ),
      (p.val + (family3CycleExpA (2 ^ ℓ) p.val + 1)) % (2 * 2 ^ ℓ) = 2 * 2 ^ ℓ - 1 - p.val := by
    intro p
    have hp := p.isLt
    unfold family3CycleExpA
    split_ifs with hlt
    · have h1 : p.val + (2 * 2 ^ ℓ - 2 - 2 * p.val + 1) = 2 * 2 ^ ℓ - 1 - p.val := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
    · have h1 : p.val + (2 * 2 ^ ℓ - 2 - 2 * (p.val - 2 ^ ℓ) + 1) =
          (2 * 2 ^ ℓ - 1 - p.val) + 2 * 2 ^ ℓ := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  intro p₁ p₂ hEq
  dsimp only at hEq
  simp only [family3BFin, twoCyclePerm_pow_apply] at hEq
  have h := congrArg (fun z : Fin 2 × Fin (2 * 2 ^ ℓ) ↦ z.2.val)
    ((family3CycleEquiv hℓ).injective hEq)
  dsimp only at h
  rw [hshift p₁, hshift p₂] at h
  have hp₁ := p₁.isLt
  have hp₂ := p₂.isLt
  exact Fin.ext (by omega)

private lemma family3CompFun_bijective {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    Function.Bijective (family3CompFun hℓ) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro x₁ x₂ hEq
  rcases hrp₁ : (family3CycleEquiv hℓ).symm (family3CompY hℓ x₁) with ⟨r₁, p₁⟩
  rcases hrp₂ : (family3CycleEquiv hℓ).symm (family3CompY hℓ x₂) with ⟨r₂, p₂⟩
  have hy₁ : family3CompY hℓ x₁ = family3CycleEquiv hℓ (r₁, p₁) := by
    rw [← hrp₁, Equiv.apply_symm_apply]
  have hy₂ : family3CompY hℓ x₂ = family3CycleEquiv hℓ (r₂, p₂) := by
    rw [← hrp₂, Equiv.apply_symm_apply]
  have he₁ : (family3CompExp hℓ x₁).val =
      if r₁ = 0 then family3CycleExpB (2 ^ ℓ) p₁.val
      else family3CycleExpA (2 ^ ℓ) p₁.val + 1 := by
    have h := family3CompExp_eq_cycleExp hℓ x₁
    simpa [hrp₁] using h
  have he₂ : (family3CompExp hℓ x₂).val =
      if r₂ = 0 then family3CycleExpB (2 ^ ℓ) p₂.val
      else family3CycleExpA (2 ^ ℓ) p₂.val + 1 := by
    have h := family3CompExp_eq_cycleExp hℓ x₂
    simpa [hrp₂] using h
  have h1 : family3CompFun hℓ x₁ =
      (family3BFin hℓ ^ (family3CompExp hℓ x₁).val) (family3CycleEquiv hℓ (r₁, p₁)) := by
    dsimp only [family3CompFun]
    rw [Equiv.Perm.mul_apply]
    exact congrArg (family3BFin hℓ ^ (family3CompExp hℓ x₁).val) hy₁
  have h2 : family3CompFun hℓ x₂ =
      (family3BFin hℓ ^ (family3CompExp hℓ x₂).val) (family3CycleEquiv hℓ (r₂, p₂)) := by
    dsimp only [family3CompFun]
    rw [Equiv.Perm.mul_apply]
    exact congrArg (family3BFin hℓ ^ (family3CompExp hℓ x₂).val) hy₂
  rw [h1, h2] at hEq
  have hr : r₁ = r₂ := by
    have hfst := congrArg (fun z ↦ ((family3CycleEquiv hℓ).symm z).1) hEq
    simp only [family3BFin, twoCyclePerm_pow_apply, Equiv.symm_apply_apply] at hfst
    exact hfst
  subst hr
  rw [he₁, he₂] at hEq
  have hp : p₁ = p₂ := by
    rcases fin2_cases r₁ with rfl | rfl
    · simp only [↓reduceIte] at hEq
      exact family3_cycle0_inj hℓ hEq
    · simp only [Fin.reduceEq, ↓reduceIte] at hEq
      exact family3_cycle1_inj hℓ hEq
  subst hp
  exact (family3CompY_involutive hℓ).injective (hy₁.trans hy₂.symm)

/-- Theorem 4.10: every Family 3 permutation group polynomial over a finite field
of cardinality `4 * 2 ^ ℓ` (`ℓ ≥ 2`) admits a companion. -/
theorem hasCompanion_family3 {F : Type*} [Field F] [Fintype F] {ℓ : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hℓ : 2 ≤ ℓ) (hq : Fintype.card F = 4 * 2 ^ ℓ)
    {f : MvPolynomial (Fin 2) F} (hf : IsFamily3Poly c hℓ hq f) :
    HasCompanion f := by
  let hFin : Equiv.Perm (Fin (2 * (2 * 2 ^ ℓ))) :=
    Equiv.ofBijective (family3CompFun hℓ) (family3CompFun_bijective hℓ)
  have hinterFin : ∀ g ∈ family3GroupFin hℓ, IntersectsSimply hFin g :=
    intersectsSimply_of_piecewise_twoCycle (by positivity) (family3CycleEquiv hℓ)
      (family3AFin hℓ) (2 ^ ℓ - 1) (pairSwapPerm_sq (2 * 2 ^ ℓ)) (family3AFin_swap hℓ)
      (family3_comm_rel hℓ) hFin (family3CompExp hℓ) (family3CompU hℓ)
      (fun _ ↦ rfl) (family3CompPair_bijective hℓ)
  let h : Equiv.Perm F := family3PermMulEquiv c hq hFin
  have hinter : ∀ g ∈ family3Group c hℓ hq, IntersectsSimply h g := by
    intro g hg
    rw [family3Group_eq_map c hℓ hq, Subgroup.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact (intersectsSimply_permCongr_iff (family3Equiv c hq) hFin g₀).mpr (hinterFin g₀ hg₀)
  exact hasCompanion_of_perm_intersectsSimply (isFamily3Poly_iff.mp hf) h hinter

end Companion

end

end Papers.arxiv_2408_03382
