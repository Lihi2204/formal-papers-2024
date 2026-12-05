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
# Family 2 of Permutation Group Polynomials and Their Companions (Theorems 3.2 and 4.9)

This module formalizes the second family of permutation group polynomials constructed in
Hasan–Kumar (`arXiv:2408.03382`) over finite fields of order `q = 2 ^ m` with `m ≥ 3`
(equivalently `q = 2 * t` with `t = 2 ^ (m - 1)` and `t ≥ 4`):
- `family2CycleEquiv`: the exact cycle indexing bijection for the two disjoint `t`-cycles of `b`,
- `family2AFin`, `family2BFin`, `family2A`, `family2B`, `family2Group`: the generators and
  dihedral subgroup `G₂ = ⟨a, b⟩ ≤ S_q`,
- `family2Group_spec`: Theorem 3.2 proving `G₂ = {b^j * a^i}`, `|G₂| = q`, and
  that every non-identity element of `G₂` is fixed-point-free,
- `family2Group_not_abelian` and `family2Group_card_orderTwo`: non-abelianness and exact count
  (`2 ^ (m - 1) + 1`) of order-`2` elements in `G₂` (used in Remark 3.4 and Theorem 3.5),
- `IsFamily2Poly` and `exists_family2Poly`: predicate and existence of Family 2 LPPs,
- `hasCompanion_family2`: Theorem 4.9, proving that every Family 2 permutation
  group polynomial admits a companion via the explicit piecewise permutation `h`.
-/

namespace Papers.arxiv_2408_03382

public section

section ArithmeticHelpers

private lemma four_le_half_two_pow {m : ℕ} (hm : 3 ≤ m) : 4 ≤ 2 ^ (m - 1) :=
  calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

private lemma two_mul_half_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 * 2 ^ (m - 1) = 2 ^ m := by
  conv_rhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_succ']

private lemma two_dvd_half_two_pow {m : ℕ} (hm : 3 ≤ m) : 2 ∣ 2 ^ (m - 1) :=
  dvd_pow_self 2 (by omega : m - 1 ≠ 0)

private lemma half_two_pow_mod_two {m : ℕ} (hm : 3 ≤ m) : 2 ^ (m - 1) % 2 = 0 :=
  Nat.mod_eq_zero_of_dvd (two_dvd_half_two_pow hm)

end ArithmeticHelpers

section CycleBijection

private def family2CycleToVal (t : ℕ) (r : Fin 2) (p : ℕ) : ℕ :=
  if r = 0 then
    if p < t / 2 then t - 2 * (p + 1) else 2 * p
  else
    if p < t / 2 then 2 * p + 1 else 3 * t - 2 * p - 1

private def family2CycleInvR (x : ℕ) : Fin 2 :=
  if x % 2 = 0 then 0 else 1

private def family2CycleInvP (t x : ℕ) : ℕ :=
  if x % 2 = 0 then
    if x < t then (t - 2 - x) / 2 else x / 2
  else
    if x < t then x / 2 else (3 * t - 1 - x) / 2

private lemma family2CycleToVal_lt {t : ℕ} (ht : 4 ≤ t) (ht2 : t % 2 = 0)
    (r : Fin 2) {p : ℕ} (hp : p < t) :
    family2CycleToVal t r p < 2 * t := by
  unfold family2CycleToVal
  split_ifs <;> omega

private lemma family2CycleInvP_lt {t : ℕ} (ht : 4 ≤ t) (ht2 : t % 2 = 0)
    {x : ℕ} (hx : x < 2 * t) :
    family2CycleInvP t x < t := by
  unfold family2CycleInvP
  split_ifs <;> omega

private lemma fin2_eq_zero_or_one (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

private lemma family2CycleInv_left {t : ℕ} (ht : 4 ≤ t) (ht2 : t % 2 = 0)
    (r : Fin 2) {p : ℕ} (hp : p < t) :
    family2CycleInvR (family2CycleToVal t r p) = r ∧
      family2CycleInvP t (family2CycleToVal t r p) = p := by
  rcases fin2_eq_zero_or_one r with rfl | rfl
  · unfold family2CycleToVal family2CycleInvR family2CycleInvP
    simp only [↓reduceIte]
    split_ifs <;> first | exact ⟨rfl, by omega⟩ | omega
  · unfold family2CycleToVal family2CycleInvR family2CycleInvP
    simp only [Fin.reduceEq, ↓reduceIte]
    split_ifs <;> first | exact ⟨rfl, by omega⟩ | omega

private lemma family2CycleInv_right {t : ℕ} (ht2 : t % 2 = 0)
    {x : ℕ} (hx : x < 2 * t) :
    family2CycleToVal t (family2CycleInvR x) (family2CycleInvP t x) = x := by
  unfold family2CycleToVal family2CycleInvR family2CycleInvP
  split_ifs <;> omega

/-- Exact cycle bijection `Fin 2 × Fin (2 ^ (m - 1)) ≃ Fin (2 * 2 ^ (m - 1))` indexing the two
disjoint `2 ^ (m - 1)`-cycles of the generator `b` in Theorem 3.2. -/
def family2CycleEquiv {m : ℕ} (hm : 3 ≤ m) :
    Fin 2 × Fin (2 ^ (m - 1)) ≃ Fin (2 * 2 ^ (m - 1)) where
  toFun rp := ⟨family2CycleToVal (2 ^ (m - 1)) rp.1 rp.2.val,
    family2CycleToVal_lt (four_le_half_two_pow hm) (half_two_pow_mod_two hm) rp.1 rp.2.isLt⟩
  invFun x := (family2CycleInvR x.val,
    ⟨family2CycleInvP (2 ^ (m - 1)) x.val,
      family2CycleInvP_lt (four_le_half_two_pow hm) (half_two_pow_mod_two hm) x.isLt⟩)
  left_inv rp := by
    have h := family2CycleInv_left (four_le_half_two_pow hm) (half_two_pow_mod_two hm)
      rp.1 rp.2.isLt
    exact Prod.ext h.1 (Fin.ext h.2)
  right_inv x :=
    Fin.ext (family2CycleInv_right (half_two_pow_mod_two hm) x.isLt)

end CycleBijection

section FinGenerators

/-- The involution `a = (0, 1)(2, 3)⋯(q - 2, q - 1)` on `Fin (2 * 2 ^ (m - 1))` for Family 2. -/
def family2AFin {m : ℕ} (_hm : 3 ≤ m) : Equiv.Perm (Fin (2 * 2 ^ (m - 1))) :=
  pairSwapPerm (2 ^ (m - 1))

/-- The two-cycle permutation `b` on `Fin (2 * 2 ^ (m - 1))` from Theorem 3.2. -/
def family2BFin {m : ℕ} (hm : 3 ≤ m) : Equiv.Perm (Fin (2 * 2 ^ (m - 1))) :=
  twoCyclePerm (by positivity) (family2CycleEquiv hm)

/-- `family2BFin` equals the product of its two explicit disjoint `2 ^ (m - 1)`-cycles via
`List.formPerm`. -/
theorem family2BFin_eq_formPerm_mul {m : ℕ} (hm : 3 ≤ m) :
    family2BFin hm =
      (List.ofFn (fun p : Fin (2 ^ (m - 1)) ↦ family2CycleEquiv hm (0, p))).formPerm *
        (List.ofFn (fun p : Fin (2 ^ (m - 1)) ↦ family2CycleEquiv hm (1, p))).formPerm :=
  twoCyclePerm_eq_formPerm_mul (by positivity) (family2CycleEquiv hm)

/-- Action of `family2AFin` in cycle coordinates: `a` swaps the two cycles of `b` and reflects
the cycle index via `p ↦ (t + t / 2 - 1 - p) mod t` where `t = 2 ^ (m - 1)`. -/
theorem family2AFin_apply_cycle {m : ℕ} (hm : 3 ≤ m) (r : Fin 2) (p : Fin (2 ^ (m - 1))) :
    family2AFin hm (family2CycleEquiv hm (r, p)) =
      family2CycleEquiv hm
        (r + 1, ⟨(2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 - p.val) % (2 ^ (m - 1)),
          Nat.mod_lt _ (by positivity)⟩) := by
  have ht : 4 ≤ 2 ^ (m - 1) := four_le_half_two_pow hm
  have ht2 : 2 ^ (m - 1) % 2 = 0 := half_two_pow_mod_two hm
  have hp := p.isLt
  have hmod : (2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 - p.val) % (2 ^ (m - 1)) =
      if p.val < 2 ^ (m - 1) / 2 then 2 ^ (m - 1) / 2 - 1 - p.val
      else 2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 - p.val := by
    split_ifs with hlt
    · have h1 : 2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 - p.val =
          (2 ^ (m - 1) / 2 - 1 - p.val) + 2 ^ (m - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  apply Fin.ext
  change (pairSwapPerm (2 ^ (m - 1)) (family2CycleEquiv hm (r, p))).val =
    family2CycleToVal (2 ^ (m - 1)) (r + 1)
      ((2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 - p.val) % (2 ^ (m - 1)))
  rw [hmod]
  by_cases hev : (family2CycleEquiv hm (r, p)).val % 2 = 0
  · rw [pairSwapPerm_apply_even _ hev]
    change family2CycleToVal (2 ^ (m - 1)) r p.val + 1 = _
    change family2CycleToVal (2 ^ (m - 1)) r p.val % 2 = 0 at hev
    rcases fin2_eq_zero_or_one r with rfl | rfl
    · unfold family2CycleToVal at hev ⊢
      simp only [↓reduceIte, zero_add, Fin.reduceEq] at hev ⊢
      split_ifs at hev ⊢ <;> omega
    · unfold family2CycleToVal at hev ⊢
      simp only [Fin.reduceEq, ↓reduceIte, show (1 : Fin 2) + 1 = 0 by decide] at hev ⊢
      split_ifs at hev ⊢ <;> omega
  · have hodd : (family2CycleEquiv hm (r, p)).val % 2 = 1 := by omega
    rw [pairSwapPerm_apply_odd _ hodd]
    change family2CycleToVal (2 ^ (m - 1)) r p.val - 1 = _
    change family2CycleToVal (2 ^ (m - 1)) r p.val % 2 = 1 at hodd
    rcases fin2_eq_zero_or_one r with rfl | rfl
    · unfold family2CycleToVal at hodd ⊢
      simp only [↓reduceIte, zero_add, Fin.reduceEq] at hodd ⊢
      split_ifs at hodd ⊢ <;> omega
    · unfold family2CycleToVal at hodd ⊢
      simp only [Fin.reduceEq, ↓reduceIte, show (1 : Fin 2) + 1 = 0 by decide] at hodd ⊢
      split_ifs at hodd ⊢ <;> omega

/-- `family2AFin` maps every element of either cycle of `family2BFin` into the opposite cycle. -/
theorem family2AFin_swap {m : ℕ} (hm : 3 ≤ m) (r : Fin 2) (p : Fin (2 ^ (m - 1))) :
    ((family2CycleEquiv hm).symm (family2AFin hm (family2CycleEquiv hm (r, p)))).1 ≠ r := by
  rw [family2AFin_apply_cycle hm r p, Equiv.symm_apply_apply]
  dsimp only
  fin_cases r <;> decide

/-- Dihedral commutation relation `a * b = b ^ (t - 1) * a` of Theorem 3.2. -/
theorem family2_comm_rel {m : ℕ} (hm : 3 ≤ m) :
    family2AFin hm * family2BFin hm = family2BFin hm ^ (2 ^ (m - 1) - 1) * family2AFin hm := by
  have ht : 4 ≤ 2 ^ (m - 1) := four_le_half_two_pow hm
  ext x
  obtain ⟨⟨r, p⟩, rfl⟩ := (family2CycleEquiv hm).surjective x
  simp only [Equiv.Perm.mul_apply, family2BFin]
  rw [twoCyclePerm_apply, family2AFin_apply_cycle, family2AFin_apply_cycle, twoCyclePerm_pow_apply]
  apply congrArg (fun z ↦ (family2CycleEquiv hm z).val)
  refine Prod.ext rfl (Fin.ext ?_)
  dsimp only
  have hp := p.isLt
  rw [Nat.mod_add_mod]
  by_cases hlt : p.val + 1 < 2 ^ (m - 1)
  · rw [Nat.mod_eq_of_lt hlt]
    have h1 : 2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 - p.val + (2 ^ (m - 1) - 1) =
        (2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 - (p.val + 1)) + 2 ^ (m - 1) := by omega
    rw [h1, Nat.add_mod_right]
  · have hp1 : p.val + 1 = 2 ^ (m - 1) := by omega
    rw [hp1, Nat.mod_self, Nat.sub_zero]
    have h1 : 2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 - p.val + (2 ^ (m - 1) - 1) =
        2 ^ (m - 1) + 2 ^ (m - 1) / 2 - 1 := by omega
    rw [h1]

/-- Inverse form `a * b = b⁻¹ * a` of the dihedral commutation relation in Theorem 3.2. -/
theorem family2_comm_rel_inv {m : ℕ} (hm : 3 ≤ m) :
    family2AFin hm * family2BFin hm = (family2BFin hm)⁻¹ * family2AFin hm := by
  have hbt : family2BFin hm ^ (2 ^ (m - 1)) = 1 :=
    twoCyclePerm_pow_eq_one (by positivity) (family2CycleEquiv hm)
  have hinv : family2BFin hm ^ (2 ^ (m - 1) - 1) = (family2BFin hm)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← pow_succ,
      Nat.sub_add_cancel (by have := four_le_half_two_pow hm; omega), hbt]
  rw [family2_comm_rel hm, hinv]

private def family2GroupFin {m : ℕ} (hm : 3 ≤ m) :
    Subgroup (Equiv.Perm (Fin (2 * 2 ^ (m - 1)))) :=
  Subgroup.closure ({family2AFin hm, family2BFin hm} : Set (Equiv.Perm (Fin (2 * 2 ^ (m - 1)))))

private lemma family2GroupFin_spec {m : ℕ} (hm : 3 ≤ m) :
    (∀ g : Equiv.Perm (Fin (2 * 2 ^ (m - 1))),
      g ∈ family2GroupFin hm ↔
        ∃ (j : Fin (2 ^ (m - 1))) (i : Fin 2),
          g = family2BFin hm ^ j.val * family2AFin hm ^ i.val) ∧
    (∀ (j₁ j₂ : Fin (2 ^ (m - 1))) (i₁ i₂ : Fin 2),
      family2BFin hm ^ j₁.val * family2AFin hm ^ i₁.val =
        family2BFin hm ^ j₂.val * family2AFin hm ^ i₂.val → j₁ = j₂ ∧ i₁ = i₂) ∧
    Nat.card (family2GroupFin hm) = 2 * 2 ^ (m - 1) ∧
    HasNoNonIdFixedPoints (family2GroupFin hm) :=
  twoCycleSubgroup_spec (by positivity) (family2CycleEquiv hm) (family2AFin hm)
    (2 ^ (m - 1) - 1) (pairSwapPerm_sq (2 ^ (m - 1))) (family2AFin_swap hm) (family2_comm_rel hm)

private lemma family2GroupFin_not_comm {m : ℕ} (hm : 3 ≤ m) :
    family2AFin hm * family2BFin hm ≠ family2BFin hm * family2AFin hm := by
  intro hcomm
  have ht : 4 ≤ 2 ^ (m - 1) := four_le_half_two_pow hm
  have hpow : family2BFin hm ^ (2 ^ (m - 1) - 1) = family2BFin hm ^ 1 := by
    apply mul_right_cancel (b := family2AFin hm)
    rw [← family2_comm_rel hm, pow_one, hcomm]
  have h0 := Equiv.Perm.congr_fun hpow
    (family2CycleEquiv hm (0, ⟨0, by positivity⟩))
  simp only [family2BFin, twoCyclePerm_pow_apply] at h0
  have hval := congrArg (fun z : Fin 2 × Fin (2 ^ (m - 1)) ↦ z.2.val)
    ((family2CycleEquiv hm).injective h0)
  dsimp only at hval
  rw [zero_add, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma orderOf_family2Fin_eq_two_iff {m : ℕ} (hm : 3 ≤ m)
    (j : Fin (2 ^ (m - 1))) (i : Fin 2) :
    orderOf (family2BFin hm ^ j.val * family2AFin hm ^ i.val) = 2 ↔
      (i = 0 ∧ j.val = 2 ^ (m - 1) / 2) ∨ i = 1 := by
  have ht : 4 ≤ 2 ^ (m - 1) := four_le_half_two_pow hm
  have ht2 : 2 ^ (m - 1) % 2 = 0 := half_two_pow_mod_two hm
  have htpos : 0 < 2 ^ (m - 1) := by omega
  have hordB : orderOf (family2BFin hm) = 2 ^ (m - 1) :=
    orderOf_twoCyclePerm htpos (family2CycleEquiv hm)
  have hunique := (family2GroupFin_spec hm).2.1
  have hord2 : ∀ g : Equiv.Perm (Fin (2 * 2 ^ (m - 1))),
      orderOf g = 2 ↔ g * g = 1 ∧ g ≠ 1 := by
    intro g
    constructor
    · intro hg
      refine ⟨?_, ?_⟩
      · have h := pow_orderOf_eq_one g
        rw [hg, sq] at h
        exact h
      · intro h1; rw [h1, orderOf_one] at hg; omega
    · rintro ⟨hsq, hne⟩
      exact orderOf_eq_prime (by rwa [sq]) hne
  rw [hord2]
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, pow_zero, mul_one, true_and,
      show (0 : Fin 2) ≠ 1 by decide, or_false]
    have hsq : family2BFin hm ^ j.val * family2BFin hm ^ j.val = 1 ↔ 2 ^ (m - 1) ∣ 2 * j.val := by
      rw [← pow_add, ← two_mul, orderOf_dvd_iff_pow_eq_one.symm, hordB]
    have hne : family2BFin hm ^ j.val ≠ 1 ↔ j.val ≠ 0 := by
      constructor
      · intro h hj; exact h (by simp [hj])
      · intro hj h1
        have h0 : family2BFin hm ^ j.val * family2AFin hm ^ (0 : Fin 2).val =
            family2BFin hm ^ (⟨0, htpos⟩ : Fin (2 ^ (m - 1))).val *
              family2AFin hm ^ (0 : Fin 2).val := by
          simpa using h1
        exact hj (congrArg Fin.val (hunique j ⟨0, htpos⟩ 0 0 h0).1)
    rw [hsq, hne]
    constructor
    · rintro ⟨⟨k, hk⟩, hj0⟩
      have hjlt := j.isLt
      have hjpos : 0 < j.val := by omega
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      omega
    · intro hj
      exact ⟨⟨1, by omega⟩, by omega⟩
  · simp only [Fin.mk_one, Fin.isValue, pow_one, show (1 : Fin 2) ≠ 0 by decide,
      false_and, false_or, iff_true]
    refine ⟨?_, ?_⟩
    · have ha2 : family2AFin hm * family2AFin hm = 1 := pairSwapPerm_sq (2 ^ (m - 1))
      rw [pow_mul_sq_of_comm_rel ha2 (family2_comm_rel hm) j.val]
      have h1 : 1 + (2 ^ (m - 1) - 1) = 2 ^ (m - 1) := by omega
      rw [h1, pow_mul', family2BFin,
        twoCyclePerm_pow_eq_one htpos (family2CycleEquiv hm), one_pow]
    · intro h1
      have h0 : family2BFin hm ^ j.val * family2AFin hm ^ (1 : Fin 2).val =
          family2BFin hm ^ (⟨0, htpos⟩ : Fin (2 ^ (m - 1))).val *
            family2AFin hm ^ (0 : Fin 2).val := by
        simpa using h1
      exact absurd (hunique j ⟨0, htpos⟩ 1 0 h0).2 (by decide)

private lemma family2GroupFin_card_orderTwo {m : ℕ} (hm : 3 ≤ m) :
    Nat.card {g : family2GroupFin hm // orderOf g.1 = 2} = 2 ^ (m - 1) + 1 := by
  have ht : 4 ≤ 2 ^ (m - 1) := four_le_half_two_pow hm
  have hspec := family2GroupFin_spec hm
  have hmem := hspec.1
  have hunique := hspec.2.1
  let jHalf : Fin (2 ^ (m - 1)) := ⟨2 ^ (m - 1) / 2, by omega⟩
  let eHalf : {g : family2GroupFin hm // orderOf g.1 = 2} :=
    ⟨⟨family2BFin hm ^ jHalf.val * family2AFin hm ^ (0 : Fin 2).val,
      (hmem _).mpr ⟨jHalf, 0, rfl⟩⟩,
      (orderOf_family2Fin_eq_two_iff hm jHalf 0).mpr (Or.inl ⟨rfl, rfl⟩)⟩
  let f : Fin (2 ^ (m - 1) + 1) → {g : family2GroupFin hm // orderOf g.1 = 2} := fun k ↦
    if hk : k.val < 2 ^ (m - 1) then
      ⟨⟨family2BFin hm ^ k.val * family2AFin hm ^ (1 : Fin 2).val,
        (hmem _).mpr ⟨⟨k.val, hk⟩, 1, rfl⟩⟩,
        (orderOf_family2Fin_eq_two_iff hm ⟨k.val, hk⟩ 1).mpr (Or.inr rfl)⟩
    else eHalf
  have hbij : Function.Bijective f := by
    constructor
    · intro k₁ k₂ hEq
      have hval : (f k₁).1.1 = (f k₂).1.1 := congrArg (fun z ↦ z.1.1) hEq
      dsimp only [f] at hval
      split_ifs at hval with h₁ h₂ h₂
      · have hfin := (hunique ⟨k₁.val, h₁⟩ ⟨k₂.val, h₂⟩ 1 1 hval).1
        exact Fin.ext (congrArg (fun z : Fin (2 ^ (m - 1)) ↦ z.val) hfin)
      · exact absurd (hunique ⟨k₁.val, h₁⟩ jHalf 1 0 hval).2 (by decide)
      · exact absurd (hunique jHalf ⟨k₂.val, h₂⟩ 0 1 hval).2 (by decide)
      · exact Fin.ext (by omega)
    · rintro ⟨⟨g, hg⟩, hord⟩
      rcases (hmem g).mp hg with ⟨j, i, rfl⟩
      rcases (orderOf_family2Fin_eq_two_iff hm j i).mp hord with ⟨rfl, hj⟩ | rfl
      · refine ⟨⟨2 ^ (m - 1), by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
        simp [f, eHalf, jHalf, hj]
      · refine ⟨⟨j.val, by omega⟩, Subtype.ext (Subtype.ext ?_)⟩
        simp [f, j.isLt]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_eq_fintype_card, Fintype.card_fin]

end FinGenerators

section Family2Group

private def family2Equiv {F : Type*} [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) :
    Fin (2 * 2 ^ (m - 1)) ≃ F :=
  (finCongr (by rw [two_mul_half_two_pow hm, hq])).trans c

private def family2PermMulEquiv {F : Type*} [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) :
    Equiv.Perm (Fin (2 * 2 ^ (m - 1))) ≃* Equiv.Perm F where
  toEquiv := (family2Equiv c hm hq).permCongr
  map_mul' σ τ := (family2Equiv c hm hq).permCongr_mul σ τ

/-- Generator `a` of the Family 2 subgroup `G₂ ≤ Equiv.Perm F` in Theorem 3.2. -/
def family2A {F : Type*} [Fintype F] {m : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) : Equiv.Perm F :=
  family2PermMulEquiv c hm hq (family2AFin hm)

/-- Generator `b` of the Family 2 subgroup `G₂ ≤ Equiv.Perm F` in Theorem 3.2. -/
def family2B {F : Type*} [Fintype F] {m : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) : Equiv.Perm F :=
  family2PermMulEquiv c hm hq (family2BFin hm)

/-- The Family 2 dihedral subgroup `G₂ = ⟨a, b⟩ ≤ Equiv.Perm F` of Theorem 3.2. -/
def family2Group {F : Type*} [Fintype F] {m : ℕ} (c : Fin (Fintype.card F) ≃ F)
    (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) : Subgroup (Equiv.Perm F) :=
  Subgroup.closure ({family2A c hm hq, family2B c hm hq} : Set (Equiv.Perm F))

private lemma family2Group_eq_map {F : Type*} [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) :
    family2Group c hm hq =
      (family2GroupFin hm).map (family2PermMulEquiv c hm hq).toMonoidHom := by
  unfold family2Group family2GroupFin family2A family2B
  rw [MonoidHom.map_closure, Set.image_pair]
  rfl

/-- Theorem 3.2: the subgroup `G₂ = ⟨a, b⟩ ≤ Equiv.Perm F` consists of all
elements `b^j * a^i` (`0 ≤ j < 2 ^ (m - 1)`, `0 ≤ i ≤ 1`), has order `|F| = 2 ^ m`, and has no
non-identity fixed points. -/
theorem family2Group_spec {F : Type*} [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) :
    (∀ g : Equiv.Perm F, g ∈ family2Group c hm hq ↔
      ∃ (j : Fin (2 ^ (m - 1))) (i : Fin 2),
        g = family2B c hm hq ^ j.val * family2A c hm hq ^ i.val) ∧
    Nat.card (family2Group c hm hq) = Fintype.card F ∧
    HasNoNonIdFixedPoints (family2Group c hm hq) := by
  let Φ := family2PermMulEquiv c hm hq
  have hmap := family2Group_eq_map c hm hq
  have hspec := family2GroupFin_spec hm
  refine ⟨?_, ?_, ?_⟩
  · intro g
    rw [hmap, Subgroup.mem_map]
    constructor
    · rintro ⟨g₀, hg₀, rfl⟩
      rcases hspec.1 g₀ |>.mp hg₀ with ⟨j, i, rfl⟩
      exact ⟨j, i, by simp [family2A, family2B]⟩
    · rintro ⟨j, i, rfl⟩
      refine ⟨family2BFin hm ^ j.val * family2AFin hm ^ i.val,
        (hspec.1 _).mpr ⟨j, i, rfl⟩, ?_⟩
      simp [family2A, family2B]
  · rw [hmap]
    have heq : family2GroupFin hm ≃ (family2GroupFin hm).map Φ.toMonoidHom :=
      (Φ.subgroupMap (family2GroupFin hm)).toEquiv
    rw [← Nat.card_congr heq, hspec.2.2.1, two_mul_half_two_pow hm, hq]
  · rw [hasNoNonIdFixedPoints_iff, hmap]
    intro g hg hne x
    rcases Subgroup.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
    have hg₀ne : g₀ ≠ 1 := by
      intro h1
      exact hne (by simp [h1])
    let e := family2Equiv c hm hq
    intro hfix
    have hfix₀ : g₀ (e.symm x) = e.symm x := by
      apply e.injective
      simpa [Φ, family2PermMulEquiv, Equiv.permCongr_apply, e] using hfix
    exact (hasNoNonIdFixedPoints_iff.mp hspec.2.2.2) g₀ hg₀ hg₀ne (e.symm x) hfix₀

/-- `family2Group` is non-abelian (used in Remark 3.4 and Theorem 3.5). -/
theorem family2Group_not_abelian {F : Type*} [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) :
    ∃ g₁ ∈ family2Group c hm hq, ∃ g₂ ∈ family2Group c hm hq, g₁ * g₂ ≠ g₂ * g₁ := by
  have ha : family2A c hm hq ∈ family2Group c hm hq :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hb : family2B c hm hq ∈ family2Group c hm hq :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  refine ⟨family2A c hm hq, ha, family2B c hm hq, hb, ?_⟩
  intro hcomm
  have hcommFin : family2AFin hm * family2BFin hm = family2BFin hm * family2AFin hm := by
    apply (family2PermMulEquiv c hm hq).injective
    simpa [family2A, family2B, map_mul] using hcomm
  exact family2GroupFin_not_comm hm hcommFin

/-- `family2Group` has exactly `2 ^ (m - 1) + 1` elements of order `2` (used in Remark 3.4 and
Theorem 3.5). -/
theorem family2Group_card_orderTwo {F : Type*} [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) :
    Nat.card {g : family2Group c hm hq // orderOf g.1 = 2} = 2 ^ (m - 1) + 1 := by
  let Φ := family2PermMulEquiv c hm hq
  have hmap := family2Group_eq_map c hm hq
  let eSub : family2GroupFin hm ≃* family2Group c hm hq :=
    (Φ.subgroupMap (family2GroupFin hm)).trans (MulEquiv.subgroupCongr hmap.symm)
  have heSub_val : ∀ g : family2GroupFin hm, (eSub g).1 = Φ g.1 := fun _ ↦ rfl
  let eOrd : {g : family2GroupFin hm // orderOf g.1 = 2} ≃
      {g : family2Group c hm hq // orderOf g.1 = 2} :=
    { toFun := fun g ↦ ⟨eSub g.1, by rw [heSub_val, Φ.orderOf_eq, g.2]⟩
      invFun := fun g ↦ ⟨eSub.symm g.1, by
        have h1 : Φ (eSub.symm g.1).1 = g.1.1 := by
          rw [← heSub_val, MulEquiv.apply_symm_apply]
        rw [← Φ.orderOf_eq, h1, g.2]⟩
      left_inv := fun g ↦ Subtype.ext (eSub.symm_apply_apply g.1)
      right_inv := fun g ↦ Subtype.ext (eSub.apply_symm_apply g.1) }
  rw [← Nat.card_congr eOrd, family2GroupFin_card_orderTwo hm]

/-- A bivariate polynomial `f ∈ F[X, Y]` is a Family 2 permutation group polynomial if it is a
permutation group polynomial for `family2Group c hm hq`. -/
def IsFamily2Poly {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m)
    (f : MvPolynomial (Fin 2) F) : Prop :=
  IsPermGroupPolyFor c (family2Group c hm hq) f

lemma isFamily2Poly_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {c : Fin (Fintype.card F) ≃ F} {hm : 3 ≤ m} {hq : Fintype.card F = 2 ^ m}
    {f : MvPolynomial (Fin 2) F} :
    IsFamily2Poly c hm hq f ↔ IsPermGroupPolyFor c (family2Group c hm hq) f := Iff.rfl

/-- Existence of a Family 2 permutation group polynomial over any finite field of cardinality
`2 ^ m` (`m ≥ 3`). -/
theorem exists_family2Poly {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m) :
    ∃ f : MvPolynomial (Fin 2) F, IsFamily2Poly c hm hq f := by
  have hspec := family2Group_spec c hm hq
  exact exists_permGroupPolyFor c (family2Group c hm hq) hspec.2.1 hspec.2.2

end Family2Group

section Companion

/-- Exponent function `e : Fin (2 * t) → Fin t` (`e(x) = x` if `x < t`, else `2t - x - 1`) in
the piecewise definition of `h` in Theorem 4.9. -/
def family2CompExp {m : ℕ} (_hm : 3 ≤ m) (x : Fin (2 * 2 ^ (m - 1))) : Fin (2 ^ (m - 1)) :=
  if h : x.val < 2 ^ (m - 1) then ⟨x.val, h⟩
  else ⟨2 * 2 ^ (m - 1) - x.val - 1, by omega⟩

/-- Indicator `u : Fin (2 * t) → Fin 2` (`u(x) = 0` if `x < t`, else `1`) of whether `a` is
applied in the piecewise definition of `h` in Theorem 4.9. -/
def family2CompU {m : ℕ} (_hm : 3 ≤ m) (x : Fin (2 * 2 ^ (m - 1))) : Fin 2 :=
  if x.val < 2 ^ (m - 1) then 0 else 1

private lemma family2CompPair_bijective {m : ℕ} (hm : 3 ≤ m) :
    Function.Bijective (fun x : Fin (2 * 2 ^ (m - 1)) ↦
      (family2CompExp hm x, family2CompU hm x)) := by
  have hinj : Function.Injective (fun x : Fin (2 * 2 ^ (m - 1)) ↦
      (family2CompExp hm x, family2CompU hm x)) := by
    intro x₁ x₂ hEq
    have hE : (family2CompExp hm x₁).val = (family2CompExp hm x₂).val :=
      congrArg (fun z ↦ z.1.val) hEq
    have hU : family2CompU hm x₁ = family2CompU hm x₂ := congrArg Prod.snd hEq
    unfold family2CompExp at hE
    unfold family2CompU at hU
    apply Fin.ext
    by_cases h₁ : x₁.val < 2 ^ (m - 1) <;> by_cases h₂ : x₂.val < 2 ^ (m - 1)
    · simp only [h₁, h₂, ↓reduceDIte] at hE; exact hE
    · simp only [h₁, h₂, ↓reduceIte] at hU; exact absurd hU (by decide)
    · simp only [h₁, h₂, ↓reduceIte] at hU; exact absurd hU (by decide)
    · simp only [h₁, h₂, ↓reduceDIte] at hE; omega
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  simp [Fintype.card_prod, mul_comm]

private lemma family2CompU_apply_a {m : ℕ} (hm : 3 ≤ m) (x : Fin (2 * 2 ^ (m - 1))) :
    family2CompU hm (family2AFin hm x) = family2CompU hm x := by
  have ht2 : 2 ^ (m - 1) % 2 = 0 := half_two_pow_mod_two hm
  have hx := x.isLt
  unfold family2CompU
  by_cases hev : x.val % 2 = 0
  · have ha : (family2AFin hm x).val = x.val + 1 := pairSwapPerm_apply_even x hev
    rw [ha]
    split_ifs <;> first | rfl | omega
  · have hodd : x.val % 2 = 1 := by omega
    have ha : (family2AFin hm x).val = x.val - 1 := pairSwapPerm_apply_odd x hodd
    rw [ha]
    split_ifs <;> first | rfl | omega

private def family2CompY {m : ℕ} (hm : 3 ≤ m) (x : Fin (2 * 2 ^ (m - 1))) :
    Fin (2 * 2 ^ (m - 1)) :=
  (family2AFin hm ^ (family2CompU hm x).val) x

private lemma family2CompY_involutive {m : ℕ} (hm : 3 ≤ m) :
    Function.Involutive (family2CompY hm) := by
  intro x
  dsimp only [family2CompY]
  have hu : family2CompU hm ((family2AFin hm ^ (family2CompU hm x).val) x) =
      family2CompU hm x := by
    by_cases h : x.val < 2 ^ (m - 1)
    · have hu0 : family2CompU hm x = 0 := by simp [family2CompU, h]
      rw [hu0]
      simp [hu0]
    · have hu1 : family2CompU hm x = 1 := by simp [family2CompU, h]
      rw [hu1, Fin.val_one, pow_one, family2CompU_apply_a hm x, hu1]
  rw [hu]
  by_cases h : x.val < 2 ^ (m - 1)
  · have hu0 : family2CompU hm x = 0 := by simp [family2CompU, h]
    rw [hu0]
    simp
  · have hu1 : family2CompU hm x = 1 := by simp [family2CompU, h]
    rw [hu1, Fin.val_one, pow_one, ← Equiv.Perm.mul_apply, family2AFin, pairSwapPerm_sq,
      Equiv.Perm.one_apply]

/-- Cycle-index shift of `family2CompFun`: on cycle `0` (`C₁ ∪ D₂`), `p ↦ (2t - 2 - p) mod t`
(matching `cycleExpA` of Lemma 4.7); on cycle `1` (`C₂ ∪ D₁`), `p ↦ (3p + 1) mod t`
(matching `cycleExpB + 1` of Lemma 4.7). -/
private lemma family2Comp_cycle_shift {m : ℕ} (hm : 3 ≤ m) (x : Fin (2 * 2 ^ (m - 1)))
    {r : Fin 2} {p : Fin (2 ^ (m - 1))}
    (hy : family2CompY hm x = family2CycleEquiv hm (r, p)) :
    (p.val + (family2CompExp hm x).val) % (2 ^ (m - 1)) =
      if r = 0 then (2 * 2 ^ (m - 1) - 2 - p.val) % (2 ^ (m - 1))
      else (3 * p.val + 1) % (2 ^ (m - 1)) := by
  have ht : 4 ≤ 2 ^ (m - 1) := four_le_half_two_pow hm
  have ht2 : 2 ^ (m - 1) % 2 = 0 := half_two_pow_mod_two hm
  have hx := x.isLt
  have hp := p.isLt
  have hy_val : (family2CompY hm x).val =
      if x.val < 2 ^ (m - 1) then x.val
      else if x.val % 2 = 0 then x.val + 1 else x.val - 1 := by
    dsimp only [family2CompY, family2CompU]
    split_ifs with hlt hev
    · simp
    · simp only [Fin.val_one, pow_one]
      exact pairSwapPerm_apply_even x hev
    · simp only [Fin.val_one, pow_one]
      exact pairSwapPerm_apply_odd x (by omega)
  have hinv : (r, p) = (family2CycleEquiv hm).symm (family2CompY hm x) := by
    rw [hy, Equiv.symm_apply_apply]
  have hr : r = family2CycleInvR (family2CompY hm x).val := congrArg Prod.fst hinv
  have hpv : p.val = family2CycleInvP (2 ^ (m - 1)) (family2CompY hm x).val :=
    congrArg (fun z ↦ z.2.val) hinv
  have hexp_val : (family2CompExp hm x).val =
      if x.val < 2 ^ (m - 1) then x.val else 2 * 2 ^ (m - 1) - x.val - 1 := by
    unfold family2CompExp
    split_ifs <;> rfl
  have hexp : (family2CompExp hm x).val =
      if r = 0 then
        if p.val < 2 ^ (m - 1) / 2 then 2 ^ (m - 1) - 2 - 2 * p.val
        else 2 * 2 ^ (m - 1) - 2 - 2 * p.val
      else
        if p.val < 2 ^ (m - 1) / 2 then 2 * p.val + 1
        else 2 * p.val - 2 ^ (m - 1) + 1 := by
    rw [hexp_val, hr, hpv, hy_val]
    unfold family2CycleInvR family2CycleInvP
    split_ifs <;> omega
  rw [hexp]
  split_ifs with hr0 hlt
  · have h1 : p.val + (2 ^ (m - 1) - 2 - 2 * p.val) + 2 ^ (m - 1) =
        2 * 2 ^ (m - 1) - 2 - p.val := by omega
    rw [← Nat.add_mod_right _ (2 ^ (m - 1)), h1]
  · congr 1; omega
  · congr 1; omega
  · have h1 : p.val + (2 * p.val - 2 ^ (m - 1) + 1) + 2 ^ (m - 1) = 3 * p.val + 1 := by omega
    rw [← Nat.add_mod_right _ (2 ^ (m - 1)), h1]

private lemma family2_cycle0_shift_inj {m : ℕ} (hm : 3 ≤ m)
    {p₁ p₂ : Fin (2 ^ (m - 1))}
    (hEq : (2 * 2 ^ (m - 1) - 2 - p₁.val) % (2 ^ (m - 1)) =
      (2 * 2 ^ (m - 1) - 2 - p₂.val) % (2 ^ (m - 1))) : p₁ = p₂ := by
  have ht : 4 ≤ 2 ^ (m - 1) := four_le_half_two_pow hm
  have hmod : ∀ p : Fin (2 ^ (m - 1)),
      (2 * 2 ^ (m - 1) - 2 - p.val) % (2 ^ (m - 1)) =
        if p.val ≤ 2 ^ (m - 1) - 2 then 2 ^ (m - 1) - 2 - p.val else 2 ^ (m - 1) - 1 := by
    intro p
    have hp := p.isLt
    split_ifs with hle
    · have h1 : 2 * 2 ^ (m - 1) - 2 - p.val = (2 ^ (m - 1) - 2 - p.val) + 2 ^ (m - 1) := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · have h1 : 2 * 2 ^ (m - 1) - 2 - p.val = 2 ^ (m - 1) - 1 := by omega
      rw [h1, Nat.mod_eq_of_lt (by omega)]
  rw [hmod p₁, hmod p₂] at hEq
  have hp₁ := p₁.isLt
  have hp₂ := p₂.isLt
  apply Fin.ext
  split_ifs at hEq <;> omega

private lemma family2_cycle1_shift_inj {m : ℕ}
    {p₁ p₂ : Fin (2 ^ (m - 1))}
    (hEq : (3 * p₁.val + 1) % (2 ^ (m - 1)) = (3 * p₂.val + 1) % (2 ^ (m - 1))) : p₁ = p₂ := by
  have hmod1 : (3 * p₁.val + 1) ≡ (3 * p₂.val + 1) [MOD (2 ^ (m - 1))] := hEq
  have hmod3 : (3 * p₁.val) ≡ (3 * p₂.val) [MOD (2 ^ (m - 1))] :=
    Nat.ModEq.add_right_cancel' 1 hmod1
  have hcop : Nat.Coprime 3 (2 ^ (m - 1)) := Nat.Coprime.pow_right (m - 1) (by decide)
  have hmod : p₁.val ≡ p₂.val [MOD (2 ^ (m - 1))] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hmod3
  have hlt₁ : p₁.val % (2 ^ (m - 1)) = p₁.val := Nat.mod_eq_of_lt p₁.isLt
  have hlt₂ : p₂.val % (2 ^ (m - 1)) = p₂.val := Nat.mod_eq_of_lt p₂.isLt
  exact Fin.ext (by rw [← hlt₁, ← hlt₂]; exact hmod)

private def family2CompFun {m : ℕ} (hm : 3 ≤ m) (x : Fin (2 * 2 ^ (m - 1))) :
    Fin (2 * 2 ^ (m - 1)) :=
  (family2BFin hm ^ (family2CompExp hm x).val * family2AFin hm ^ (family2CompU hm x).val) x

private lemma family2CompFun_bijective {m : ℕ} (hm : 3 ≤ m) :
    Function.Bijective (family2CompFun hm) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
  intro x₁ x₂ hEq
  obtain ⟨⟨r₁, p₁⟩, hy₁⟩ := (family2CycleEquiv hm).surjective (family2CompY hm x₁)
  obtain ⟨⟨r₂, p₂⟩, hy₂⟩ := (family2CycleEquiv hm).surjective (family2CompY hm x₂)
  have h1 : family2CompFun hm x₁ =
      family2CycleEquiv hm (r₁,
        ⟨(p₁.val + (family2CompExp hm x₁).val) % (2 ^ (m - 1)), Nat.mod_lt _ (by positivity)⟩) := by
    dsimp only [family2CompFun]
    rw [Equiv.Perm.mul_apply]
    change (family2BFin hm ^ (family2CompExp hm x₁).val) (family2CompY hm x₁) = _
    rw [← hy₁, family2BFin, twoCyclePerm_pow_apply]
  have h2 : family2CompFun hm x₂ =
      family2CycleEquiv hm (r₂,
        ⟨(p₂.val + (family2CompExp hm x₂).val) % (2 ^ (m - 1)), Nat.mod_lt _ (by positivity)⟩) := by
    dsimp only [family2CompFun]
    rw [Equiv.Perm.mul_apply]
    change (family2BFin hm ^ (family2CompExp hm x₂).val) (family2CompY hm x₂) = _
    rw [← hy₂, family2BFin, twoCyclePerm_pow_apply]
  rw [h1, h2] at hEq
  have hpair := (family2CycleEquiv hm).injective hEq
  have hr : r₁ = r₂ := congrArg Prod.fst hpair
  subst hr
  have hshift : (p₁.val + (family2CompExp hm x₁).val) % (2 ^ (m - 1)) =
      (p₂.val + (family2CompExp hm x₂).val) % (2 ^ (m - 1)) :=
    congrArg (fun z ↦ z.2.val) hpair
  rw [family2Comp_cycle_shift hm x₁ hy₁.symm, family2Comp_cycle_shift hm x₂ hy₂.symm] at hshift
  have hp : p₁ = p₂ := by
    by_cases hr0 : r₁ = 0
    · simp only [hr0, ↓reduceIte] at hshift
      exact family2_cycle0_shift_inj hm hshift
    · simp only [hr0, ↓reduceIte] at hshift
      exact family2_cycle1_shift_inj hshift
  subst hp
  exact (family2CompY_involutive hm).injective (hy₁.symm.trans hy₂)

/-- Theorem 4.9: every Family 2 permutation group polynomial over a finite field
of cardinality `2 ^ m` (`m ≥ 3`, equivalently `q = 2 * t` with `t = 2 ^ n`, `n ≥ 2`) admits a
companion. -/
theorem hasCompanion_family2 {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hm : 3 ≤ m) (hq : Fintype.card F = 2 ^ m)
    {f : MvPolynomial (Fin 2) F} (hf : IsFamily2Poly c hm hq f) :
    HasCompanion f := by
  let hFin : Equiv.Perm (Fin (2 * 2 ^ (m - 1))) :=
    Equiv.ofBijective (family2CompFun hm) (family2CompFun_bijective hm)
  have hinterFin : ∀ g ∈ family2GroupFin hm, IntersectsSimply hFin g :=
    intersectsSimply_of_piecewise_twoCycle (by positivity) (family2CycleEquiv hm)
      (family2AFin hm) (2 ^ (m - 1) - 1) (pairSwapPerm_sq (2 ^ (m - 1))) (family2AFin_swap hm)
      (family2_comm_rel hm) hFin (family2CompExp hm) (family2CompU hm)
      (fun _ ↦ rfl) (family2CompPair_bijective hm)
  let h : Equiv.Perm F := family2PermMulEquiv c hm hq hFin
  have hinter : ∀ g ∈ family2Group c hm hq, IntersectsSimply h g := by
    intro g hg
    rw [family2Group_eq_map c hm hq, Subgroup.mem_map] at hg
    rcases hg with ⟨g₀, hg₀, rfl⟩
    exact (intersectsSimply_permCongr_iff (family2Equiv c hm hq) hFin g₀).mpr (hinterFin g₀ hg₀)
  exact hasCompanion_of_perm_intersectsSimply (isFamily2Poly_iff.mp hf) h hinter

/-- Theorem 4.9 in the paper's `q = 2 * 2 ^ n` (`n ≥ 2`) parameterization. -/
theorem hasCompanion_family2_two_mul {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (c : Fin (Fintype.card F) ≃ F) (hn : 2 ≤ n) (hq : Fintype.card F = 2 * 2 ^ n)
    {f : MvPolynomial (Fin 2) F}
    (hf : IsFamily2Poly c (by omega : 3 ≤ n + 1) (by rw [hq, pow_succ']) f) :
    HasCompanion f :=
  hasCompanion_family2 c (by omega : 3 ≤ n + 1) (by rw [hq, pow_succ']) hf

end Companion

end

end Papers.arxiv_2408_03382
