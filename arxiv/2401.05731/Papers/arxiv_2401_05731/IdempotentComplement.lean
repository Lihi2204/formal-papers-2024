module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaohui Niu, Wenxi Li, Zhongzhi Wang, "On
   Grobner-Shirshov bases for Markov semirings", arXiv:2401.05731,
   https://arxiv.org/abs/2401.05731. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Congruence.Defs
public import Papers.arxiv_2401_05731.CompositionDiamond
public import Papers.arxiv_2401_05731.MonomialOrder

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.RingTheory.Congruence.Basic
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.Tactic.Linarith

/-!
# Free Idempotent Complement Semirings and their Gröbner-Shirshov Bases

This module formalizes Section 3 (Definitions 2.1 and 3.1, Proposition 3.1, Theorem 3.1,
Remarks 3.1–3.5, and Corollaries 3.1–3.2) of Xiaohui Niu, Wenxi Li, and Zhongzhi Wang,
*On Gröbner-Shirshov bases for Markov semirings* (`arXiv:2401.05731`).

## Main definitions

- `IsIdempotentComplementSemiring`: Definition 3.1 (commutative nontrivial semiring in which
  every element admits a complement satisfying (1)–(4)).
- `bitSetA`, `bitSetAc`, `atomProdX`, `atomProdXY`: binary index sets `Aᵢ`, `Aᵢᶜ` (3.2)–(3.3)
  and atomic products `yₖ = x₁^{k₁} ⋯ xₙ^{kₙ}` (3.1).
- `rhoCon`, `rho1Con`, `rho2Con`, `ScSemiring`: congruences `≡_ρ`, `≡_{ρ₁}`, `≡_{ρ₂}` and
  `S_c[X] := Rig[X̃] / ≡_ρ` (Remark 3.2).
- `BoolSetSemiring`, `evalBoolSetOn`: canonical Boolean set semiring model `𝒫(S)` with `∪`, `∩`.
- `r1Polys`, `r1CompPolys`: relation sets `R₁` (Theorem 3.1) and `R₁^comp` (Remark 3.1).

## Main results

- `proposition3_1_rho1Con_eq_rho2Con`: Proposition 3.1 (`≡_{ρ₁} = ≡_{ρ₂}` for `n ≥ 1`).
- `theorem3_1_ideal_eq`, `theorem3_1_isGroebnerShirshovBasis`: Theorem 3.1.
- `remark3_1_ideal_eq`, `remark3_1_isReducedGroebnerShirshovBasis`: Remark 3.1.
- `corollary3_1_normalForm`, `corollary3_1_normalForm_bijective`: Corollary 3.1.
- `corollary3_2_existsUnique_complement`: Corollary 3.2.
- `remark3_3_unique_complement`, `remark3_4_scSemiring_isIdempotentComplement`,
  `remark3_5_eta_injective`, `remark3_5_universal`: Remarks 3.3–3.5.
-/

public section

namespace Papers.arxiv_2401_05731

universe u v

/-! ### Definition 3.1 and Remark 3.3: Idempotent complement semirings -/

/-- **Definition 3.1**: A commutative (nontrivial, per Definition 2.1) semiring `S` is an
idempotent complement semiring if every `s ∈ S` has a complement `t ∈ S` satisfying
(1) `s · t = 0`, (2) `s + t = 1`, (3) `s · s = s`, and (4) `s + s = s`. -/
class IsIdempotentComplementSemiring (S : Type u) [CommSemiring S] : Prop where
  /-- Nontriviality `1 ≠ 0` from Definition 2.1(5). -/
  one_ne_zero : (1 : S) ≠ 0
  /-- Existence of a complement and idempotence (Definition 3.1(1)–(4)). -/
  exists_complement : ∀ s : S, ∃ t : S, s * t = 0 ∧ s + t = 1 ∧ s * s = s ∧ s + s = s

/-- **Remark 3.3**: In any commutative semiring, a complement `t` satisfying `s * t = 0` and
`s + t = 1` is unique. -/
theorem remark3_3_unique_complement {S : Type u} [CommSemiring S] {s t₁ t₂ : S}
    (hm₁ : s * t₁ = 0) (ha₁ : s + t₁ = 1) (hm₂ : s * t₂ = 0) (ha₂ : s + t₂ = 1) :
    t₁ = t₂ := by
  have h1 : t₁ = t₂ * t₁ := by
    calc
      t₁ = 1 * t₁ := (one_mul t₁).symm
      _ = (s + t₂) * t₁ := by rw [ha₂]
      _ = s * t₁ + t₂ * t₁ := add_mul s t₂ t₁
      _ = t₂ * t₁ := by rw [hm₁, zero_add]
  have h2 : t₂ = t₁ * t₂ := by
    calc
      t₂ = 1 * t₂ := (one_mul t₂).symm
      _ = (s + t₁) * t₂ := by rw [ha₁]
      _ = s * t₂ + t₁ * t₂ := add_mul s t₁ t₂
      _ = t₁ * t₂ := by rw [hm₂, zero_add]
  calc
    t₁ = t₂ * t₁ := h1
    _ = t₁ * t₂ := mul_comm t₂ t₁
    _ = t₂ := h2.symm

/-- The unique complement `sᶜ` of an element `s` in an idempotent complement semiring. -/
noncomputable def semiringCompl {S : Type u} [CommSemiring S] [IsIdempotentComplementSemiring S]
    (s : S) : S :=
  Classical.choose (IsIdempotentComplementSemiring.exists_complement s)

theorem mul_semiringCompl {S : Type u} [CommSemiring S] [IsIdempotentComplementSemiring S]
    (s : S) : s * semiringCompl s = 0 :=
  (Classical.choose_spec (IsIdempotentComplementSemiring.exists_complement s)).1

theorem add_semiringCompl {S : Type u} [CommSemiring S] [IsIdempotentComplementSemiring S]
    (s : S) : s + semiringCompl s = 1 :=
  (Classical.choose_spec (IsIdempotentComplementSemiring.exists_complement s)).2.1

theorem mul_self_eq_of_ic {S : Type u} [CommSemiring S] [IsIdempotentComplementSemiring S]
    (s : S) : s * s = s :=
  (Classical.choose_spec (IsIdempotentComplementSemiring.exists_complement s)).2.2.1

theorem add_self_eq_of_ic {S : Type u} [CommSemiring S] [IsIdempotentComplementSemiring S]
    (s : S) : s + s = s :=
  (Classical.choose_spec (IsIdempotentComplementSemiring.exists_complement s)).2.2.2

theorem semiringCompl_eq_of {S : Type u} [CommSemiring S] [IsIdempotentComplementSemiring S]
    {s t : S} (hm : s * t = 0) (ha : s + t = 1) : t = semiringCompl s :=
  remark3_3_unique_complement hm ha (mul_semiringCompl s) (add_semiringCompl s)

/-! ### Boolean set semiring `𝒫(α)` under union and intersection -/

/-- The Boolean set semiring on subsets of `α`, with semiring addition `∪` (identity `∅`) and
multiplication `∩` (identity `Set.univ`). -/
@[ext]
structure BoolSetSemiring (α : Type u) where
  /-- Underlying subset of `α`. -/
  toSet : Set α

namespace BoolSetSemiring

instance (α : Type u) : CommSemiring (BoolSetSemiring α) where
  zero := ⟨∅⟩
  one := ⟨Set.univ⟩
  add a b := ⟨a.toSet ∪ b.toSet⟩
  mul a b := ⟨a.toSet ∩ b.toSet⟩
  nsmul n a := if n = 0 then ⟨∅⟩ else a
  npow n a := if n = 0 then ⟨Set.univ⟩ else a
  add_assoc a b c := BoolSetSemiring.ext (Set.union_assoc _ _ _)
  zero_add a := BoolSetSemiring.ext (Set.empty_union _)
  add_zero a := BoolSetSemiring.ext (Set.union_empty _)
  add_comm a b := BoolSetSemiring.ext (Set.union_comm _ _)
  nsmul_zero _ := rfl
  nsmul_succ n a := by
    cases n with
    | zero => exact BoolSetSemiring.ext (Set.empty_union _).symm
    | succ n => exact BoolSetSemiring.ext (Set.union_self _).symm
  left_distrib a b c := BoolSetSemiring.ext (Set.inter_union_distrib_left _ _ _)
  right_distrib a b c := BoolSetSemiring.ext (Set.union_inter_distrib_right _ _ _)
  zero_mul a := BoolSetSemiring.ext (Set.empty_inter _)
  mul_zero a := BoolSetSemiring.ext (Set.inter_empty _)
  mul_assoc a b c := BoolSetSemiring.ext (Set.inter_assoc _ _ _)
  one_mul a := BoolSetSemiring.ext (Set.univ_inter _)
  mul_one a := BoolSetSemiring.ext (Set.inter_univ _)
  mul_comm a b := BoolSetSemiring.ext (Set.inter_comm _ _)
  npow_zero _ := rfl
  npow_succ n a := by
    cases n with
    | zero => exact BoolSetSemiring.ext (Set.univ_inter _).symm
    | succ n => exact BoolSetSemiring.ext (Set.inter_self _).symm

theorem toSet_zero {α : Type u} : (0 : BoolSetSemiring α).toSet = ∅ := rfl
theorem toSet_one {α : Type u} : (1 : BoolSetSemiring α).toSet = Set.univ := rfl
theorem toSet_add {α : Type u} (a b : BoolSetSemiring α) :
    (a + b).toSet = a.toSet ∪ b.toSet := rfl
theorem toSet_mul {α : Type u} (a b : BoolSetSemiring α) :
    (a * b).toSet = a.toSet ∩ b.toSet := rfl

theorem toSet_finset_sum {α ι : Type*} (s : Finset ι) (f : ι → BoolSetSemiring α) :
    (∑ i ∈ s, f i).toSet = ⋃ i ∈ s, (f i).toSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toSet_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, toSet_add, ih, Finset.set_biUnion_insert]

theorem toSet_finset_prod {α ι : Type*} (s : Finset ι) (f : ι → BoolSetSemiring α) :
    (∏ i ∈ s, f i).toSet = ⋂ i ∈ s, (f i).toSet := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [toSet_one]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, toSet_mul, ih, Finset.set_biInter_insert]

instance instIsIdempotentComplementSemiring {α : Type u} [Nonempty α] :
    IsIdempotentComplementSemiring (BoolSetSemiring α) where
  one_ne_zero h := by
    obtain ⟨x⟩ := ‹Nonempty α›
    have hx : x ∈ (1 : BoolSetSemiring α).toSet := Set.mem_univ x
    rw [h] at hx
    exact hx
  exists_complement a := by
    refine ⟨⟨a.toSetᶜ⟩, ?_, ?_, ?_, ?_⟩
    · exact BoolSetSemiring.ext (Set.inter_compl_self _)
    · exact BoolSetSemiring.ext (Set.union_compl_self _)
    · exact BoolSetSemiring.ext (Set.inter_self _)
    · exact BoolSetSemiring.ext (Set.union_self _)

end BoolSetSemiring

/-! ### Binary index sets `Aᵢ`, `Aᵢᶜ` and atomic products `yₖ` -/

/-- The index set `Aᵢ = {k < 2ⁿ | bit i of k is 1}` from (3.2). -/
def bitSetA (n : ℕ) (i : Fin n) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun k ↦ k.val.testBit i.val

/-- The index set `Aᵢᶜ = {k < 2ⁿ | bit i of k is 0}` from (3.3). -/
def bitSetAc (n : ℕ) (i : Fin n) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun k ↦ !k.val.testBit i.val

theorem mem_bitSetA_iff {n : ℕ} {i : Fin n} {k : Fin (2 ^ n)} :
    k ∈ bitSetA n i ↔ k.val.testBit i.val = true := by
  simp [bitSetA]

theorem mem_bitSetAc_iff {n : ℕ} {i : Fin n} {k : Fin (2 ^ n)} :
    k ∈ bitSetAc n i ↔ k.val.testBit i.val = false := by
  simp [bitSetAc]

theorem disjoint_bitSetA_bitSetAc (n : ℕ) (i : Fin n) :
    Disjoint (bitSetA n i) (bitSetAc n i) := by
  rw [Finset.disjoint_left]
  intro k h1 h2
  rw [mem_bitSetA_iff] at h1
  rw [mem_bitSetAc_iff] at h2
  rw [h1] at h2
  cases h2

theorem bitSetA_union_bitSetAc (n : ℕ) (i : Fin n) :
    bitSetA n i ∪ bitSetAc n i = Finset.univ := by
  ext k
  simp only [Finset.mem_union, mem_bitSetA_iff, mem_bitSetAc_iff, Finset.mem_univ, iff_true]
  cases k.val.testBit i.val <;> simp

/-- Explicit binary expansion equivalence for `Aᵢ` (eq. 3.2): `k ∈ Aᵢ` iff `k = ∑ j, kⱼ 2ʲ`
with `kᵢ = 1`. -/
theorem mem_bitSetA_iff_binary {n : ℕ} {i : Fin n} {k : Fin (2 ^ n)} :
    k ∈ bitSetA n i ↔
      ∃ b : Fin n → Bool, b i = true ∧ k.val = ∑ j : Fin n, if b j then 2 ^ j.val else 0 := by
  have hsum_bits : ∀ m : ℕ, ∀ x : ℕ, x < 2 ^ m →
      x = ∑ j : Fin m, if x.testBit j.val then 2 ^ j.val else 0 := by
    intro m
    induction m with
    | zero => intro x hx; simp at hx; simp [hx]
    | succ m ih =>
      intro x hx
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have hmod_lt : x % 2 ^ m < 2 ^ m := Nat.mod_lt x (Nat.two_pow_pos m)
      have hdiv_le : x / 2 ^ m < 2 := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos m), mul_comm, ← Nat.pow_succ]
        exact hx
      have hdiv_cases : x / 2 ^ m = 0 ∨ x / 2 ^ m = 1 := by
        cases hq : x / 2 ^ m with
        | zero => exact Or.inl rfl
        | succ q =>
          rw [hq] at hdiv_le
          have hq0 : q = 0 := by omega
          exact Or.inr (by rw [hq0])
      have htest_hi : x.testBit m = decide (x / 2 ^ m = 1) := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        rcases hdiv_cases with h0 | h1
        · simp [h0]
        · simp [h1]
      have htest_lo : ∀ j : Fin m, x.testBit j.val = (x % 2 ^ m).testBit j.val := by
        intro j
        rw [Nat.testBit_mod_two_pow]
        simp [j.isLt]
      have hsum_lo : (∑ j : Fin m, if x.testBit j.val then 2 ^ j.val else 0) = x % 2 ^ m := by
        have hih := ih (x % 2 ^ m) hmod_lt
        calc
          (∑ j : Fin m, if x.testBit j.val then 2 ^ j.val else 0)
              = ∑ j : Fin m, if (x % 2 ^ m).testBit j.val then 2 ^ j.val else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [htest_lo j]
          _ = x % 2 ^ m := hih.symm
      rw [hsum_lo, htest_hi]
      have hdm := Nat.mod_add_div x (2 ^ m)
      rcases hdiv_cases with h0 | h1
      · simp [h0] at hdm ⊢; omega
      · simp [h1] at hdm ⊢; omega
  have htest_sum : ∀ (m : ℕ) (b : Fin m → Bool) (r : Fin m),
      (∑ j : Fin m, if b j then 2 ^ j.val else 0).testBit r.val = b r := by
    intro m
    induction m with
    | zero => intro _ r; exact Fin.elim0 r
    | succ m ih =>
      intro b r
      rw [Fin.sum_univ_castSucc]
      set lo := ∑ j : Fin m, if b j.castSucc then 2 ^ j.val else 0
      have hlo_lt : lo < 2 ^ m := by
        have hle : lo ≤ ∑ j : Fin m, 2 ^ j.val :=
          Finset.sum_le_sum fun j _ ↦ by cases b j.castSucc <;> simp
        have hgeom : ∀ t : ℕ, (∑ j : Fin t, 2 ^ j.val) + 1 = 2 ^ t := by
          intro t
          induction t with
          | zero => simp
          | succ t iht =>
            rw [Fin.sum_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [Nat.pow_succ]
            omega
        have := hgeom m
        omega
      refine Fin.lastCases ?_ ?_ r
      · simp only [Fin.val_last]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        cases hbl : b (Fin.last m) with
        | false =>
          have hlo0 : (∑ x : Fin m, if b x.castSucc = true then 2 ^ x.castSucc.val else 0) = lo :=
            rfl
          simp only [Bool.false_eq_true, ↓reduceIte, add_zero, hlo0]
          rw [Nat.div_eq_of_lt hlo_lt]
          rfl
        | true =>
          have hlo0 : (∑ x : Fin m, if b x.castSucc = true then 2 ^ x.castSucc.val else 0) = lo :=
            rfl
          simp only [↓reduceIte, hlo0]
          have hdiv : (lo + 2 ^ m) / 2 ^ m = 1 := by
            rw [Nat.add_div_right _ (Nat.two_pow_pos m), Nat.div_eq_of_lt hlo_lt]
          rw [hdiv]
          rfl
      · intro r'
        simp only [Fin.val_castSucc, Fin.val_last]
        have hmod : (lo + if b (Fin.last m) then 2 ^ m else 0) % 2 ^ m = lo := by
          cases b (Fin.last m) with
          | false => simp [Nat.mod_eq_of_lt hlo_lt]
          | true => simp [Nat.mod_eq_of_lt hlo_lt]
        have htb : (lo + if b (Fin.last m) then 2 ^ m else 0).testBit r'.val =
            lo.testBit r'.val := by
          conv_rhs => rw [← hmod]
          rw [Nat.testBit_mod_two_pow]
          simp [r'.isLt]
        rw [htb]
        exact ih (fun j ↦ b j.castSucc) r'
  constructor
  · intro hk
    rw [mem_bitSetA_iff] at hk
    exact ⟨fun j ↦ k.val.testBit j.val, hk, hsum_bits n k.val k.isLt⟩
  · rintro ⟨b, hbi, hkval⟩
    rw [mem_bitSetA_iff, hkval, htest_sum n b i, hbi]

/-- Two indices `j, k < 2ⁿ` are equal iff they agree on all `n` bits (eq. 3.4). -/
theorem eq_iff_forall_testBit {n : ℕ} {j k : Fin (2 ^ n)} :
    j = k ↔ ∀ i : Fin n, j.val.testBit i.val = k.val.testBit i.val := by
  constructor
  · rintro rfl _; rfl
  · intro h
    ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · exact h ⟨i, hi⟩
    · have hj : j.val < 2 ^ i := lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      have hk : k.val < 2 ^ i := lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_lt_two_pow hj, Nat.testBit_lt_two_pow hk]

/-- General binary-expansion product identity:
`∏ i : Fin n, (f i false + f i true) =
  ∑ k : Fin (2 ^ n), ∏ i : Fin n, f i (k.val.testBit i.val)`. -/
theorem prod_add_eq_sum_bitProd {R : Type*} [CommSemiring R] :
    ∀ (n : ℕ) (f : Fin n → Bool → R),
      ∏ i : Fin n, (f i false + f i true) =
        ∑ k : Fin (2 ^ n), ∏ i : Fin n, f i (k.val.testBit i.val)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.prod_univ_castSucc, prod_add_eq_sum_bitProd n (fun i ↦ f i.castSucc)]
    rw [Finset.sum_mul]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    let e : Fin (2 ^ n) ⊕ Fin (2 ^ n) ≃ Fin (2 ^ (n + 1)) :=
      { toFun := fun s ↦ match s with
          | Sum.inl k => ⟨k.val, lt_trans k.isLt (by rw [Nat.pow_succ]; omega)⟩
          | Sum.inr k => ⟨k.val + 2 ^ n, by rw [Nat.pow_succ]; omega⟩
        invFun := fun k ↦
          if h : k.val < 2 ^ n then Sum.inl ⟨k.val, h⟩
          else Sum.inr ⟨k.val - 2 ^ n, by rw [Nat.pow_succ] at k; omega⟩
        left_inv := fun s ↦ by
          cases s with
          | inl k => simp [k.isLt]
          | inr k =>
            have hnot : ¬k.val + 2 ^ n < 2 ^ n := by omega
            simp [hnot]
        right_inv := fun k ↦ by
          by_cases h : k.val < 2 ^ n
          · simp [h]
          · simp only [h, ↓reduceDIte]
            ext; dsimp; omega }
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      congr 1
      simp only [e, Equiv.coe_fn_mk, Fin.val_last]
      rw [Nat.testBit_lt_two_pow k.isLt]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun i _ ↦ ?_
        simp only [e, Equiv.coe_fn_mk, Fin.val_castSucc]
        have hmod : (k.val + 2 ^ n) % 2 ^ n = k.val := by simp [Nat.mod_eq_of_lt k.isLt]
        have htb : (k.val + 2 ^ n).testBit i.val = k.val.testBit i.val := by
          conv_rhs => rw [← hmod]
          rw [Nat.testBit_mod_two_pow]
          simp [i.isLt]
        rw [htb]
      · simp only [e, Equiv.coe_fn_mk, Fin.val_last]
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (Nat.two_pow_pos n),
          Nat.div_eq_of_lt k.isLt]
        rfl

/-- The monomial `x₁^{k₁} ⋯ xₙ^{kₙ}` in `Rig[X̃]` (eq. 3.1). -/
noncomputable def atomProdX (n : ℕ) (k : Fin (2 ^ n)) : MvPolynomial (GenX n) ℕ :=
  ∏ i : Fin n, if k.val.testBit i.val then MvPolynomial.X (GenX.pos i)
    else MvPolynomial.X (GenX.comp i)

/-- The monomial `x₁^{k₁} ⋯ xₙ^{kₙ}` in `Rig[X̃ ∪ Y]` (eq. 3.1). -/
noncomputable def atomProdXY (n : ℕ) (k : Fin (2 ^ n)) : MvPolynomial (GenXY n) ℕ :=
  ∏ i : Fin n, if k.val.testBit i.val then MvPolynomial.X (GenXY.pos i)
    else MvPolynomial.X (GenXY.comp i)

/-! ### Congruences `≡_ρ`, `≡_{ρ₁}`, `≡_{ρ₂}` and Proposition 3.1 -/

/-- Generating relations for `≡_ρ` on `Rig[X̃]` (Section 3, line 86). -/
inductive RhoRel (n : ℕ) : MvPolynomial (GenX n) ℕ → MvPolynomial (GenX n) ℕ → Prop
  | mul_compl (i : Fin n) :
      RhoRel n (MvPolynomial.X (GenX.pos i) * MvPolynomial.X (GenX.comp i)) 0
  | add_compl (i : Fin n) :
      RhoRel n (MvPolynomial.X (GenX.pos i) + MvPolynomial.X (GenX.comp i)) 1
  | add_self_pos (i : Fin n) :
      RhoRel n (MvPolynomial.X (GenX.pos i) + MvPolynomial.X (GenX.pos i))
        (MvPolynomial.X (GenX.pos i))
  | add_self_comp (i : Fin n) :
      RhoRel n (MvPolynomial.X (GenX.comp i) + MvPolynomial.X (GenX.comp i))
        (MvPolynomial.X (GenX.comp i))

/-- The congruence `≡_ρ` on `Rig[X̃]`. -/
noncomputable def rhoCon (n : ℕ) : RingCon (MvPolynomial (GenX n) ℕ) :=
  ringConGen (RhoRel n)

theorem rhoCon_of {n : ℕ} {u v : MvPolynomial (GenX n) ℕ} (h : RhoRel n u v) :
    rhoCon n u v :=
  RingConGen.Rel.of u v h

theorem rhoCon_le {n : ℕ} {c : RingCon (MvPolynomial (GenX n) ℕ)} :
    rhoCon n ≤ c ↔ ∀ u v, RhoRel n u v → c u v :=
  RingCon.ringConGen_le

theorem rhoCon_eq_ringConGen (n : ℕ) : rhoCon n = ringConGen (RhoRel n) := by
  rfl

/-- **Remark 3.2**: The semiring `S_c[X] := Rig[X̃] / ≡_ρ`. -/
public abbrev ScSemiring (n : ℕ) := (rhoCon n).Quotient

/-- Generating relations for `≡_{ρ₁}` on `Rig[X̃ ∪ Y]` (Section 3, line 93). -/
inductive Rho1Rel (n : ℕ) : MvPolynomial (GenXY n) ℕ → MvPolynomial (GenXY n) ℕ → Prop
  | mul_compl (i : Fin n) :
      Rho1Rel n (MvPolynomial.X (GenXY.pos i) * MvPolynomial.X (GenXY.comp i)) 0
  | add_compl (i : Fin n) :
      Rho1Rel n (MvPolynomial.X (GenXY.pos i) + MvPolynomial.X (GenXY.comp i)) 1
  | add_self_pos (i : Fin n) :
      Rho1Rel n (MvPolynomial.X (GenXY.pos i) + MvPolynomial.X (GenXY.pos i))
        (MvPolynomial.X (GenXY.pos i))
  | add_self_comp (i : Fin n) :
      Rho1Rel n (MvPolynomial.X (GenXY.comp i) + MvPolynomial.X (GenXY.comp i))
        (MvPolynomial.X (GenXY.comp i))
  | atom_def (k : Fin (2 ^ n)) :
      Rho1Rel n (MvPolynomial.X (GenXY.atom k)) (atomProdXY n k)

/-- The congruence `≡_{ρ₁}` on `Rig[X̃ ∪ Y]`. -/
noncomputable def rho1Con (n : ℕ) : RingCon (MvPolynomial (GenXY n) ℕ) :=
  ringConGen (Rho1Rel n)

theorem rho1Con_of {n : ℕ} {u v : MvPolynomial (GenXY n) ℕ} (h : Rho1Rel n u v) :
    rho1Con n u v :=
  RingConGen.Rel.of u v h

theorem rho1Con_le {n : ℕ} {c : RingCon (MvPolynomial (GenXY n) ℕ)} :
    rho1Con n ≤ c ↔ ∀ u v, Rho1Rel n u v → c u v :=
  RingCon.ringConGen_le

theorem rho1Con_eq_ringConGen (n : ℕ) : rho1Con n = ringConGen (Rho1Rel n) := by
  rfl

/-- Generating relations `R₁` for `≡_{ρ₂}` on `Rig[X̃ ∪ Y]` (Section 3, line 95 & Theorem 3.1). -/
inductive Rho2Rel (n : ℕ) : MvPolynomial (GenXY n) ℕ → MvPolynomial (GenXY n) ℕ → Prop
  | r1_mul_self (k : Fin (2 ^ n)) :
      Rho2Rel n (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k))
        (MvPolynomial.X (GenXY.atom k))
  | r2_mul_ne (k j : Fin (2 ^ n)) (h : k ≠ j) :
      Rho2Rel n (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j)) 0
  | r3_add_self (k : Fin (2 ^ n)) :
      Rho2Rel n (MvPolynomial.X (GenXY.atom k) + MvPolynomial.X (GenXY.atom k))
        (MvPolynomial.X (GenXY.atom k))
  | r4_pos (i : Fin n) :
      Rho2Rel n (MvPolynomial.X (GenXY.pos i))
        (∑ j ∈ bitSetA n i, MvPolynomial.X (GenXY.atom j))
  | r5_comp (i : Fin n) :
      Rho2Rel n (MvPolynomial.X (GenXY.comp i))
        (∑ j ∈ bitSetAc n i, MvPolynomial.X (GenXY.atom j))
  | r6_sum_all :
      Rho2Rel n (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j)) 1
  | r7_one_add_atom (k : Fin (2 ^ n)) :
      Rho2Rel n (1 + MvPolynomial.X (GenXY.atom k)) 1
  | r8_one_add_one :
      Rho2Rel n (1 + 1) 1

/-- The congruence `≡_{ρ₂}` on `Rig[X̃ ∪ Y]`. -/
noncomputable def rho2Con (n : ℕ) : RingCon (MvPolynomial (GenXY n) ℕ) :=
  ringConGen (Rho2Rel n)

theorem rho2Con_of {n : ℕ} {u v : MvPolynomial (GenXY n) ℕ} (h : Rho2Rel n u v) :
    rho2Con n u v :=
  RingConGen.Rel.of u v h

theorem rho2Con_le {n : ℕ} {c : RingCon (MvPolynomial (GenXY n) ℕ)} :
    rho2Con n ≤ c ↔ ∀ u v, Rho2Rel n u v → c u v :=
  RingCon.ringConGen_le

theorem rho2Con_eq_ringConGen (n : ℕ) : rho2Con n = ringConGen (Rho2Rel n) := by
  rfl

/-- Canonical inclusion `Rig[X̃] →+* Rig[X̃ ∪ Y]`. -/
noncomputable def inclXToXY (n : ℕ) : MvPolynomial (GenX n) ℕ →+* MvPolynomial (GenXY n) ℕ :=
  MvPolynomial.eval₂Hom (Nat.castRingHom _) fun g ↦ match g with
    | GenX.pos i => MvPolynomial.X (GenXY.pos i)
    | GenX.comp i => MvPolynomial.X (GenXY.comp i)

/-- Canonical retraction `Rig[X̃ ∪ Y] →+* Rig[X̃]` sending `yₖ ↦ x₁^{k₁} ⋯ xₙ^{kₙ}`. -/
noncomputable def projXYToX (n : ℕ) : MvPolynomial (GenXY n) ℕ →+* MvPolynomial (GenX n) ℕ :=
  MvPolynomial.eval₂Hom (Nat.castRingHom _) fun g ↦ match g with
    | GenXY.pos i => MvPolynomial.X (GenX.pos i)
    | GenXY.comp i => MvPolynomial.X (GenX.comp i)
    | GenXY.atom k => atomProdX n k

theorem inclXToXY_pos_apply {n : ℕ} (i : Fin n) :
    inclXToXY n (MvPolynomial.X (GenX.pos i)) = MvPolynomial.X (GenXY.pos i) := by
  simp [inclXToXY]

theorem inclXToXY_comp_apply {n : ℕ} (i : Fin n) :
    inclXToXY n (MvPolynomial.X (GenX.comp i)) = MvPolynomial.X (GenXY.comp i) := by
  simp [inclXToXY]

theorem projXYToX_pos_apply {n : ℕ} (i : Fin n) :
    projXYToX n (MvPolynomial.X (GenXY.pos i)) = MvPolynomial.X (GenX.pos i) := by
  simp [projXYToX]

theorem projXYToX_comp_apply {n : ℕ} (i : Fin n) :
    projXYToX n (MvPolynomial.X (GenXY.comp i)) = MvPolynomial.X (GenX.comp i) := by
  simp [projXYToX]

theorem projXYToX_atom_apply {n : ℕ} (k : Fin (2 ^ n)) :
    projXYToX n (MvPolynomial.X (GenXY.atom k)) = atomProdX n k := by
  simp [projXYToX]

theorem projXYToX_comp_inclXToXY (n : ℕ) :
    (projXYToX n).comp (inclXToXY n) = RingHom.id _ := by
  apply MvPolynomial.ringHom_ext
  · intro m; simp [projXYToX, inclXToXY]
  · intro g; cases g <;> simp [projXYToX, inclXToXY]

theorem inclXToXY_atomProdX (n : ℕ) (k : Fin (2 ^ n)) :
    inclXToXY n (atomProdX n k) = atomProdXY n k := by
  unfold atomProdX atomProdXY
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases k.val.testBit i.val <;> simp [inclXToXY]

theorem projXYToX_atomProdXY (n : ℕ) (k : Fin (2 ^ n)) :
    projXYToX n (atomProdXY n k) = atomProdX n k := by
  unfold atomProdX atomProdXY
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases k.val.testBit i.val <;> simp [projXYToX]

/-- Canonical semiring isomorphism `S_c[X] = Rig[X̃]/≡_ρ ≃+* Rig[X̃ ∪ Y]/≡_{ρ₁}` (Section 3,
line 93). -/
noncomputable def scEquivRho1 (n : ℕ) : ScSemiring n ≃+* (rho1Con n).Quotient := by
  let toFun : ScSemiring n →+* (rho1Con n).Quotient :=
    (rhoCon n).lift ((rho1Con n).mk'.comp (inclXToXY n)) (by
      rw [rhoCon, RingCon.ringConGen_le]
      intro u v huv
      rw [RingCon.ker_apply, RingHom.comp_apply]
      have hrel : rho1Con n (inclXToXY n u) (inclXToXY n v) := by
        cases huv with
        | mul_compl i =>
          simp only [map_mul, map_zero, inclXToXY, MvPolynomial.eval₂Hom_X']
          exact RingConGen.Rel.of _ _ (Rho1Rel.mul_compl i)
        | add_compl i =>
          simp only [map_add, map_one, inclXToXY, MvPolynomial.eval₂Hom_X']
          exact RingConGen.Rel.of _ _ (Rho1Rel.add_compl i)
        | add_self_pos i =>
          simp only [map_add, inclXToXY, MvPolynomial.eval₂Hom_X']
          exact RingConGen.Rel.of _ _ (Rho1Rel.add_self_pos i)
        | add_self_comp i =>
          simp only [map_add, inclXToXY, MvPolynomial.eval₂Hom_X']
          exact RingConGen.Rel.of _ _ (Rho1Rel.add_self_comp i)
      simpa [RingCon.coe_mk'] using (rho1Con n).eq.2 hrel)
  let invFun : (rho1Con n).Quotient →+* ScSemiring n :=
    (rho1Con n).lift ((rhoCon n).mk'.comp (projXYToX n)) (by
      rw [rho1Con, RingCon.ringConGen_le]
      intro u v huv
      rw [RingCon.ker_apply, RingHom.comp_apply]
      have hrel : rhoCon n (projXYToX n u) (projXYToX n v) := by
        cases huv with
        | mul_compl i =>
          simp only [map_mul, map_zero, projXYToX, MvPolynomial.eval₂Hom_X']
          exact RingConGen.Rel.of _ _ (RhoRel.mul_compl i)
        | add_compl i =>
          simp only [map_add, map_one, projXYToX, MvPolynomial.eval₂Hom_X']
          exact RingConGen.Rel.of _ _ (RhoRel.add_compl i)
        | add_self_pos i =>
          simp only [map_add, projXYToX, MvPolynomial.eval₂Hom_X']
          exact RingConGen.Rel.of _ _ (RhoRel.add_self_pos i)
        | add_self_comp i =>
          simp only [map_add, projXYToX, MvPolynomial.eval₂Hom_X']
          exact RingConGen.Rel.of _ _ (RhoRel.add_self_comp i)
        | atom_def k =>
          rw [projXYToX_atomProdXY]
          simp only [projXYToX, MvPolynomial.eval₂Hom_X']
          exact (rhoCon n).refl _
      simpa [RingCon.coe_mk'] using (rhoCon n).eq.2 hrel)
  have hleft : invFun.comp toFun = RingHom.id _ := by
    apply RingCon.Quotient.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro m; simp [toFun, invFun, inclXToXY, projXYToX]
    · intro g; cases g <;> simp [toFun, invFun, inclXToXY, projXYToX]
  have hright : toFun.comp invFun = RingHom.id _ := by
    apply RingCon.Quotient.hom_ext
    apply MvPolynomial.ringHom_ext
    · intro m; simp [toFun, invFun, inclXToXY, projXYToX]
    · intro g
      cases g with
      | pos i => simp [toFun, invFun, inclXToXY, projXYToX]
      | comp i => simp [toFun, invFun, inclXToXY, projXYToX]
      | atom k =>
        simp only [RingHom.comp_apply, RingHom.id_apply, invFun, toFun, RingCon.lift_mk',
          projXYToX, MvPolynomial.eval₂Hom_X', inclXToXY_atomProdX]
        have hrel : rho1Con n (atomProdXY n k) (MvPolynomial.X (GenXY.atom k)) :=
          (rho1Con n).symm (RingConGen.Rel.of _ _ (Rho1Rel.atom_def k))
        simpa [RingCon.coe_mk'] using (rho1Con n).eq.2 hrel
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun x ↦ RingHom.congr_fun hleft x
      right_inv := fun x ↦ RingHom.congr_fun hright x
      map_mul' := toFun.map_mul
      map_add' := toFun.map_add }

theorem scEquivRho1_mk' {n : ℕ} (p : MvPolynomial (GenX n) ℕ) :
    scEquivRho1 n ((rhoCon n).mk' p) = (rho1Con n).mk' (inclXToXY n p) := by
  rfl

theorem scEquivRho1_symm_mk' {n : ℕ} (p : MvPolynomial (GenXY n) ℕ) :
    (scEquivRho1 n).symm ((rho1Con n).mk' p) = (rhoCon n).mk' (projXYToX n p) := by
  rfl

/-- **Proposition 3.1**: For `n ≥ 1`, the congruences `≡_{ρ₁}` and `≡_{ρ₂}` on `Rig[X̃ ∪ Y]`
are equal. -/
theorem proposition3_1_rho1Con_eq_rho2Con {n : ℕ} (hn : 0 < n) :
    rho1Con n = rho2Con n := by
  classical
  apply le_antisymm
  · -- Direction `≡_{ρ₁} ≤ ≡_{ρ₂}` (5 steps in the paper).
    rw [rho1Con, RingCon.ringConGen_le]
    intro u v huv
    let q := (rho2Con n).mk'
    have hq_iff : ∀ a b, rho2Con n a b ↔ q a = q b := fun a b ↦ by
      simp [q, RingCon.coe_mk', RingCon.eq]
    have hy_mul_self : ∀ k, q (MvPolynomial.X (GenXY.atom k)) * q (MvPolynomial.X (GenXY.atom k)) =
        q (MvPolynomial.X (GenXY.atom k)) := fun k ↦ by
      rw [← map_mul, ← hq_iff]
      exact RingConGen.Rel.of _ _ (Rho2Rel.r1_mul_self k)
    have hy_mul_ne : ∀ k j, k ≠ j →
        q (MvPolynomial.X (GenXY.atom k)) * q (MvPolynomial.X (GenXY.atom j)) = 0 := fun k j h ↦ by
      rw [← map_mul, ← map_zero q, ← hq_iff]
      exact RingConGen.Rel.of _ _ (Rho2Rel.r2_mul_ne k j h)
    have hy_add_self : ∀ k, q (MvPolynomial.X (GenXY.atom k)) + q (MvPolynomial.X (GenXY.atom k)) =
        q (MvPolynomial.X (GenXY.atom k)) := fun k ↦ by
      rw [← map_add, ← hq_iff]
      exact RingConGen.Rel.of _ _ (Rho2Rel.r3_add_self k)
    have hx_pos : ∀ i, q (MvPolynomial.X (GenXY.pos i)) =
        ∑ j ∈ bitSetA n i, q (MvPolynomial.X (GenXY.atom j)) := fun i ↦ by
      rw [← map_sum, ← hq_iff]
      exact RingConGen.Rel.of _ _ (Rho2Rel.r4_pos i)
    have hx_comp : ∀ i, q (MvPolynomial.X (GenXY.comp i)) =
        ∑ j ∈ bitSetAc n i, q (MvPolynomial.X (GenXY.atom j)) := fun i ↦ by
      rw [← map_sum, ← hq_iff]
      exact RingConGen.Rel.of _ _ (Rho2Rel.r5_comp i)
    have hsum_all : ∑ j : Fin (2 ^ n), q (MvPolynomial.X (GenXY.atom j)) = 1 := by
      rw [← map_sum, ← map_one q, ← hq_iff]
      exact RingConGen.Rel.of _ _ Rho2Rel.r6_sum_all
    rw [hq_iff]
    cases huv with
    | mul_compl i =>
      rw [map_mul, map_zero, hx_pos, hx_comp, Finset.sum_mul_sum]
      refine Finset.sum_eq_zero fun j hj ↦ Finset.sum_eq_zero fun l hl ↦ ?_
      have hne : j ≠ l := fun heq ↦
        Finset.disjoint_left.1 (disjoint_bitSetA_bitSetAc n i) hj (heq ▸ hl)
      exact hy_mul_ne j l hne
    | add_compl i =>
      rw [map_add, map_one, hx_pos, hx_comp,
        ← Finset.sum_union (disjoint_bitSetA_bitSetAc n i), bitSetA_union_bitSetAc, hsum_all]
    | add_self_pos i =>
      rw [map_add, hx_pos, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hy_add_self j
    | add_self_comp i =>
      rw [map_add, hx_comp, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hy_add_self j
    | atom_def k =>
      unfold atomProdXY
      rw [map_prod]
      have hfac : ∀ i : Fin n,
          q (if k.val.testBit i.val then MvPolynomial.X (GenXY.pos i)
            else MvPolynomial.X (GenXY.comp i)) =
          ∑ j ∈ (if k.val.testBit i.val then bitSetA n i else bitSetAc n i),
            q (MvPolynomial.X (GenXY.atom j)) := fun i ↦ by
        cases k.val.testBit i.val <;> simp [hx_pos, hx_comp]
      simp_rw [hfac]
      -- Expand the product of sums via `Finset.prod_univ_sum` (or induction on a `Finset (Fin n)`).
      have hprod_sum : ∀ s : Finset (Fin n), s.Nonempty →
          (∏ i ∈ s, ∑ j ∈ (if k.val.testBit i.val then bitSetA n i else bitSetAc n i),
              q (MvPolynomial.X (GenXY.atom j))) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin (2 ^ n) ↦
                ∀ i ∈ s, j.val.testBit i.val = k.val.testBit i.val),
              q (MvPolynomial.X (GenXY.atom j)) := by
        intro s
        induction s using Finset.induction_on with
        | empty => rintro ⟨_, h⟩; exact (Finset.notMem_empty _ h).elim
        | @insert i s hi ih =>
          intro _
          rw [Finset.prod_insert hi]
          by_cases hs : s.Nonempty
          · rw [ih hs, Finset.sum_mul_sum]
            set S₁ := if k.val.testBit i.val then bitSetA n i else bitSetAc n i
            set S₂ := Finset.univ.filter (fun j : Fin (2 ^ n) ↦
              ∀ a ∈ s, j.val.testBit a.val = k.val.testBit a.val)
            have hmem1 : ∀ j, j ∈ S₁ ↔ j.val.testBit i.val = k.val.testBit i.val := by
              intro j
              cases hk : k.val.testBit i.val <;> simp [S₁, hk, mem_bitSetA_iff, mem_bitSetAc_iff]
            have hdiag : (∑ a ∈ S₁, ∑ b ∈ S₂,
                q (MvPolynomial.X (GenXY.atom a)) * q (MvPolynomial.X (GenXY.atom b))) =
                ∑ a ∈ S₁ ∩ S₂, q (MvPolynomial.X (GenXY.atom a)) := by
              have hinner : ∀ a ∈ S₁, (∑ b ∈ S₂,
                  q (MvPolynomial.X (GenXY.atom a)) * q (MvPolynomial.X (GenXY.atom b))) =
                  if a ∈ S₂ then q (MvPolynomial.X (GenXY.atom a)) else 0 := by
                intro a _
                by_cases ha : a ∈ S₂
                · simp only [ha, ↓reduceIte]
                  rw [Finset.sum_eq_single a]
                  · exact hy_mul_self a
                  · intro b _ hba; exact hy_mul_ne a b (Ne.symm hba)
                  · intro hnot; exact (hnot ha).elim
                · simp only [ha, ↓reduceIte]
                  refine Finset.sum_eq_zero fun b hb ↦ hy_mul_ne a b (fun h ↦ ha (h ▸ hb))
              rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
              refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
              ext a; simp
            rw [hdiag]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext a
            simp only [Finset.mem_inter, hmem1, S₂, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_insert, forall_eq_or_imp]
          · rw [Finset.not_nonempty_iff_eq_empty] at hs
            subst hs
            rw [Finset.prod_empty, mul_one]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext j
            cases hk : k.val.testBit i.val <;> simp [hk, mem_bitSetA_iff, mem_bitSetAc_iff]
      have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      rw [hprod_sum Finset.univ huniv_ne]
      have hfilt : (Finset.univ.filter fun j : Fin (2 ^ n) ↦
          ∀ i ∈ (Finset.univ : Finset (Fin n)), j.val.testBit i.val = k.val.testBit i.val) =
          {k} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, forall_const, Finset.mem_singleton]
        exact eq_iff_forall_testBit.symm
      rw [hfilt, Finset.sum_singleton]
  · -- Direction `≡_{ρ₂} ≤ ≡_{ρ₁}` (8 parts in the paper).
    rw [rho2Con, RingCon.ringConGen_le]
    intro u v huv
    let q := (rho1Con n).mk'
    have hq_iff : ∀ a b, rho1Con n a b ↔ q a = q b := fun a b ↦ by
      simp [q, RingCon.coe_mk', RingCon.eq]
    have hmul_c : ∀ i, q (MvPolynomial.X (GenXY.pos i)) * q (MvPolynomial.X (GenXY.comp i)) = 0 :=
      fun i ↦ by
        rw [← map_mul, ← map_zero q, ← hq_iff]
        exact RingConGen.Rel.of _ _ (Rho1Rel.mul_compl i)
    have hadd_c : ∀ i, q (MvPolynomial.X (GenXY.pos i)) + q (MvPolynomial.X (GenXY.comp i)) = 1 :=
      fun i ↦ by
        rw [← map_add, ← map_one q, ← hq_iff]
        exact RingConGen.Rel.of _ _ (Rho1Rel.add_compl i)
    have hadd_pos : ∀ i,
        q (MvPolynomial.X (GenXY.pos i)) + q (MvPolynomial.X (GenXY.pos i)) =
          q (MvPolynomial.X (GenXY.pos i)) := fun i ↦ by
      rw [← map_add, ← hq_iff]
      exact RingConGen.Rel.of _ _ (Rho1Rel.add_self_pos i)
    have hadd_comp : ∀ i,
        q (MvPolynomial.X (GenXY.comp i)) + q (MvPolynomial.X (GenXY.comp i)) =
          q (MvPolynomial.X (GenXY.comp i)) := fun i ↦ by
      rw [← map_add, ← hq_iff]
      exact RingConGen.Rel.of _ _ (Rho1Rel.add_self_comp i)
    have hatom : ∀ k, q (MvPolynomial.X (GenXY.atom k)) =
        ∏ i : Fin n, if k.val.testBit i.val then q (MvPolynomial.X (GenXY.pos i))
          else q (MvPolynomial.X (GenXY.comp i)) := fun k ↦ by
      have h1 : q (MvPolynomial.X (GenXY.atom k)) = q (atomProdXY n k) :=
        (hq_iff _ _).1 (RingConGen.Rel.of _ _ (Rho1Rel.atom_def k))
      rw [h1, atomProdXY, map_prod]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases k.val.testBit i.val <;> rfl
    have hmul_pos : ∀ i,
        q (MvPolynomial.X (GenXY.pos i)) * q (MvPolynomial.X (GenXY.pos i)) =
          q (MvPolynomial.X (GenXY.pos i)) := fun i ↦ by
      calc
        q (MvPolynomial.X (GenXY.pos i)) * q (MvPolynomial.X (GenXY.pos i))
            = q (MvPolynomial.X (GenXY.pos i)) * q (MvPolynomial.X (GenXY.pos i)) +
                q (MvPolynomial.X (GenXY.pos i)) * q (MvPolynomial.X (GenXY.comp i)) := by
              rw [hmul_c i, add_zero]
        _ = q (MvPolynomial.X (GenXY.pos i)) *
              (q (MvPolynomial.X (GenXY.pos i)) + q (MvPolynomial.X (GenXY.comp i))) :=
              (mul_add _ _ _).symm
        _ = q (MvPolynomial.X (GenXY.pos i)) := by rw [hadd_c i, mul_one]
    have hmul_comp : ∀ i,
        q (MvPolynomial.X (GenXY.comp i)) * q (MvPolynomial.X (GenXY.comp i)) =
          q (MvPolynomial.X (GenXY.comp i)) := fun i ↦ by
      calc
        q (MvPolynomial.X (GenXY.comp i)) * q (MvPolynomial.X (GenXY.comp i))
            = q (MvPolynomial.X (GenXY.pos i)) * q (MvPolynomial.X (GenXY.comp i)) +
                q (MvPolynomial.X (GenXY.comp i)) * q (MvPolynomial.X (GenXY.comp i)) := by
              rw [hmul_c i, zero_add]
        _ = (q (MvPolynomial.X (GenXY.pos i)) + q (MvPolynomial.X (GenXY.comp i))) *
              q (MvPolynomial.X (GenXY.comp i)) := (add_mul _ _ _).symm
        _ = q (MvPolynomial.X (GenXY.comp i)) := by rw [hadd_c i, one_mul]
    have hsum_all : ∑ j : Fin (2 ^ n), q (MvPolynomial.X (GenXY.atom j)) = 1 := by
      simp_rw [hatom]
      rw [← prod_add_eq_sum_bitProd n (fun i b ↦ if b then q (MvPolynomial.X (GenXY.pos i))
        else q (MvPolynomial.X (GenXY.comp i)))]
      refine Finset.prod_eq_one fun i _ ↦ ?_
      simpa [add_comm] using hadd_c i
    have hy_add_self : ∀ k,
        q (MvPolynomial.X (GenXY.atom k)) + q (MvPolynomial.X (GenXY.atom k)) =
          q (MvPolynomial.X (GenXY.atom k)) := fun k ↦ by
      let i₀ : Fin n := ⟨0, hn⟩
      rw [hatom k]
      have hsplit := Finset.mul_prod_erase Finset.univ
        (fun i : Fin n ↦ if k.val.testBit i.val then q (MvPolynomial.X (GenXY.pos i))
          else q (MvPolynomial.X (GenXY.comp i))) (Finset.mem_univ i₀)
      rw [← hsplit, ← add_mul]
      congr 1
      cases k.val.testBit i₀.val
      · exact hadd_comp i₀
      · exact hadd_pos i₀
    have hone_add_y : ∀ k, 1 + q (MvPolynomial.X (GenXY.atom k)) = 1 := fun k ↦ by
      rw [add_comm 1, ← hsum_all, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
        ← add_assoc, hy_add_self k]
    rw [hq_iff]
    cases huv with
    | r1_mul_self k =>
      rw [map_mul, hatom k, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases k.val.testBit i.val
      · exact hmul_comp i
      · exact hmul_pos i
    | r2_mul_ne k j hkj =>
      rw [map_mul, map_zero, hatom k, hatom j, ← Finset.prod_mul_distrib]
      have hdiff : ∃ i : Fin n, k.val.testBit i.val ≠ j.val.testBit i.val := by
        by_contra hall
        push Not at hall
        exact hkj (eq_iff_forall_testBit.2 hall)
      obtain ⟨i, hi⟩ := hdiff
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      cases hk : k.val.testBit i.val <;> cases hj : j.val.testBit i.val
      · exact (hi (hk.trans hj.symm)).elim
      · simpa [mul_comm] using hmul_c i
      · exact hmul_c i
      · exact (hi (hk.trans hj.symm)).elim
    | r3_add_self k =>
      rw [map_add]
      exact hy_add_self k
    | r4_pos i =>
      rw [map_sum]
      calc
        q (MvPolynomial.X (GenXY.pos i))
            = q (MvPolynomial.X (GenXY.pos i)) * 1 := (mul_one _).symm
        _ = q (MvPolynomial.X (GenXY.pos i)) *
              ∑ j : Fin (2 ^ n), q (MvPolynomial.X (GenXY.atom j)) := by rw [hsum_all]
        _ = ∑ j : Fin (2 ^ n),
              q (MvPolynomial.X (GenXY.pos i)) * q (MvPolynomial.X (GenXY.atom j)) :=
            Finset.mul_sum _ _ _
        _ = ∑ j ∈ bitSetA n i, q (MvPolynomial.X (GenXY.atom j)) := by
            rw [bitSetA, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hatom j, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            cases hj : j.val.testBit i.val
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [← mul_assoc, hmul_c i, zero_mul]
            · simp only [↓reduceIte]
              rw [← mul_assoc, hmul_pos i]
    | r5_comp i =>
      rw [map_sum]
      calc
        q (MvPolynomial.X (GenXY.comp i))
            = q (MvPolynomial.X (GenXY.comp i)) * 1 := (mul_one _).symm
        _ = q (MvPolynomial.X (GenXY.comp i)) *
              ∑ j : Fin (2 ^ n), q (MvPolynomial.X (GenXY.atom j)) := by rw [hsum_all]
        _ = ∑ j : Fin (2 ^ n),
              q (MvPolynomial.X (GenXY.comp i)) * q (MvPolynomial.X (GenXY.atom j)) :=
            Finset.mul_sum _ _ _
        _ = ∑ j ∈ bitSetAc n i, q (MvPolynomial.X (GenXY.atom j)) := by
            rw [bitSetAc, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hatom j, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            cases hj : j.val.testBit i.val
            · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
              rw [← mul_assoc, hmul_comp i]
            · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
              rw [← mul_assoc, mul_comm (q (MvPolynomial.X (GenXY.comp i))), hmul_c i, zero_mul]
    | r6_sum_all =>
      rw [map_sum, map_one]
      exact hsum_all
    | r7_one_add_atom k =>
      rw [map_add, map_one]
      exact hone_add_y k
    | r8_one_add_one =>
      rw [map_add, map_one]
      have hfold : ∀ s : Finset (Fin (2 ^ n)),
          1 + ∑ j ∈ s, q (MvPolynomial.X (GenXY.atom j)) = 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert j s hj ih =>
          rw [Finset.sum_insert hj, ← add_assoc, hone_add_y j, ih]
      calc
        (1 : (rho1Con n).Quotient) + 1
            = 1 + ∑ j : Fin (2 ^ n), q (MvPolynomial.X (GenXY.atom j)) := by rw [hsum_all]
        _ = 1 := hfold Finset.univ

/-! ### Boolean set evaluation and Theorems 3.1, Remark 3.1, Corollaries 3.1–3.2, Remarks 3.4–3.5 -/

/-- Canonical evaluation homomorphism `Rig[X̃ ∪ Y] →+* BoolSetSemiring S` on any subset
`S ⊆ Fin (2^n)`, sending `xᵢ ↦ Aᵢ ∩ S`, `xᵢᶜ ↦ Aᵢᶜ ∩ S`, `yₖ ↦ {k} ∩ S`. -/
noncomputable def evalBoolSetOn {n : ℕ} (S : Set (Fin (2 ^ n))) :
    MvPolynomial (GenXY n) ℕ →+* BoolSetSemiring S :=
  MvPolynomial.eval₂Hom (Nat.castRingHom _) fun g ↦ match g with
    | GenXY.pos i => ⟨{ k : S | k.1.val.testBit i.val = true }⟩
    | GenXY.comp i => ⟨{ k : S | k.1.val.testBit i.val = false }⟩
    | GenXY.atom j => ⟨{ k : S | k.1 = j }⟩

theorem evalBoolSetOn_X_pos {n : ℕ} (S : Set (Fin (2 ^ n))) (i : Fin n) :
    evalBoolSetOn S (MvPolynomial.X (GenXY.pos i)) =
      ⟨{ k : S | k.1.val.testBit i.val = true }⟩ := by
  simp [evalBoolSetOn]

theorem evalBoolSetOn_X_comp {n : ℕ} (S : Set (Fin (2 ^ n))) (i : Fin n) :
    evalBoolSetOn S (MvPolynomial.X (GenXY.comp i)) =
      ⟨{ k : S | k.1.val.testBit i.val = false }⟩ := by
  simp [evalBoolSetOn]

theorem evalBoolSetOn_X_atom {n : ℕ} (S : Set (Fin (2 ^ n))) (j : Fin (2 ^ n)) :
    evalBoolSetOn S (MvPolynomial.X (GenXY.atom j)) = ⟨{ k : S | k.1 = j }⟩ := by
  simp [evalBoolSetOn]

theorem evalBoolSetOn_sum_atoms {n : ℕ} (S : Set (Fin (2 ^ n))) (B : Finset (Fin (2 ^ n))) :
    evalBoolSetOn S (∑ k ∈ B, MvPolynomial.X (GenXY.atom k)) = ⟨{ x : S | x.1 ∈ B }⟩ := by
  rw [map_sum]
  ext x
  simp only [BoolSetSemiring.toSet_finset_sum, evalBoolSetOn, MvPolynomial.eval₂Hom_X',
    Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, exists_eq_right']

theorem evalBoolSetOn_respects_rho2Rel {n : ℕ} (S : Set (Fin (2 ^ n)))
    {u v : MvPolynomial (GenXY n) ℕ} (h : Rho2Rel n u v) :
    evalBoolSetOn S u = evalBoolSetOn S v := by
  cases h with
  | r1_mul_self k =>
    ext x
    simp [evalBoolSetOn, BoolSetSemiring.toSet_mul]
  | r2_mul_ne k j hkj =>
    ext x
    simp only [evalBoolSetOn, map_mul, map_zero, MvPolynomial.eval₂Hom_X',
      BoolSetSemiring.toSet_mul, BoolSetSemiring.toSet_zero, Set.mem_inter_iff,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro h1 h2
    exact hkj (h1.symm.trans h2)
  | r3_add_self k =>
    ext x
    simp [evalBoolSetOn, BoolSetSemiring.toSet_add]
  | r4_pos i =>
    rw [evalBoolSetOn_sum_atoms]
    ext x
    simp [evalBoolSetOn, mem_bitSetA_iff]
  | r5_comp i =>
    rw [evalBoolSetOn_sum_atoms]
    ext x
    simp [evalBoolSetOn, mem_bitSetAc_iff]
  | r6_sum_all =>
    rw [evalBoolSetOn_sum_atoms]
    ext x
    simp [BoolSetSemiring.toSet_one]
  | r7_one_add_atom k =>
    ext x
    simp [evalBoolSetOn, BoolSetSemiring.toSet_add, BoolSetSemiring.toSet_one]
  | r8_one_add_one =>
    ext x
    simp [BoolSetSemiring.toSet_add, BoolSetSemiring.toSet_one]

/-- Relation set `R₁` of Theorem 3.1 as monic polynomials in `k Rig[X̃ ∪ Y]`. -/
def r1Polys (k : Type v) [Ring k] (n : ℕ) : Set (SemiringAlgebra k (GenXY n)) :=
  relPolys k (Rho2Rel n)

/-- Relation set `R₁^comp` of Remark 3.1 (omitting `r₃: yₖ ∘ yₖ = yₖ`, which is divisible by
`1 ∘ 1 = 1`). -/
inductive R1CompRel (n : ℕ) : MvPolynomial (GenXY n) ℕ → MvPolynomial (GenXY n) ℕ → Prop
  | r1_mul_self (k : Fin (2 ^ n)) :
      R1CompRel n (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom k))
        (MvPolynomial.X (GenXY.atom k))
  | r2_mul_ne (k j : Fin (2 ^ n)) (h : k ≠ j) :
      R1CompRel n (MvPolynomial.X (GenXY.atom k) * MvPolynomial.X (GenXY.atom j)) 0
  | r3_pos (i : Fin n) :
      R1CompRel n (MvPolynomial.X (GenXY.pos i))
        (∑ j ∈ bitSetA n i, MvPolynomial.X (GenXY.atom j))
  | r4_comp (i : Fin n) :
      R1CompRel n (MvPolynomial.X (GenXY.comp i))
        (∑ j ∈ bitSetAc n i, MvPolynomial.X (GenXY.atom j))
  | r5_sum_all :
      R1CompRel n (∑ j : Fin (2 ^ n), MvPolynomial.X (GenXY.atom j)) 1
  | r6_one_add_atom (k : Fin (2 ^ n)) :
      R1CompRel n (1 + MvPolynomial.X (GenXY.atom k)) 1
  | r7_one_add_one :
      R1CompRel n (1 + 1) 1

/-- Relation set `R₁^comp` of Remark 3.1 as monic polynomials in `k Rig[X̃ ∪ Y]`. -/
def r1CompPolys (k : Type v) [Ring k] (n : ℕ) : Set (SemiringAlgebra k (GenXY n)) :=
  relPolys k (R1CompRel n)

theorem rho2Rel_lt {n : ℕ} {u v : MvPolynomial (GenXY n) ℕ} (h : Rho2Rel n u v) :
    (paperMonomialOrder n).lt v u := by
  cases h with
  | r1_mul_self k => exact paperOrder_lt_mul_self n k
  | r2_mul_ne k j _ => exact paperOrder_zero_lt_mul n k j
  | r3_add_self k => exact paperOrder_lt_add_self n k
  | r4_pos i => exact paperOrder_sum_atoms_lt_pos n i _
  | r5_comp i => exact paperOrder_sum_atoms_lt_comp n i _
  | r6_sum_all =>
    exact paperOrder_one_lt_sum_atoms n Finset.univ ⟨⟨0, Nat.two_pow_pos n⟩, Finset.mem_univ _⟩
  | r7_one_add_atom k => exact paperOrder_one_lt_one_add_atom n k
  | r8_one_add_one => exact paperOrder_one_lt_one_add_one n

theorem r1CompRel_lt {n : ℕ} {u v : MvPolynomial (GenXY n) ℕ} (h : R1CompRel n u v) :
    (paperMonomialOrder n).lt v u := by
  cases h with
  | r1_mul_self k => exact paperOrder_lt_mul_self n k
  | r2_mul_ne k j _ => exact paperOrder_zero_lt_mul n k j
  | r3_pos i => exact paperOrder_sum_atoms_lt_pos n i _
  | r4_comp i => exact paperOrder_sum_atoms_lt_comp n i _
  | r5_sum_all =>
    exact paperOrder_one_lt_sum_atoms n Finset.univ ⟨⟨0, Nat.two_pow_pos n⟩, Finset.mem_univ _⟩
  | r6_one_add_atom k => exact paperOrder_one_lt_one_add_atom n k
  | r7_one_add_one => exact paperOrder_one_lt_one_add_one n

theorem mem_r1Polys_iff {k : Type v} [Ring k] {n : ℕ} {f : SemiringAlgebra k (GenXY n)} :
    f ∈ r1Polys k n ↔ ∃ u v, Rho2Rel n u v ∧ f = Finsupp.single u 1 - Finsupp.single v 1 :=
  mem_relPolys_iff

theorem mem_r1CompPolys_iff {k : Type v} [Ring k] {n : ℕ} {f : SemiringAlgebra k (GenXY n)} :
    f ∈ r1CompPolys k n ↔ ∃ u v, R1CompRel n u v ∧ f = Finsupp.single u 1 - Finsupp.single v 1 :=
  mem_relPolys_iff

theorem r1Polys_eq (k : Type v) [Ring k] (n : ℕ) : r1Polys k n = relPolys k (Rho2Rel n) := by
  rfl

theorem r1CompPolys_eq (k : Type v) [Ring k] (n : ℕ) :
    r1CompPolys k n = relPolys k (R1CompRel n) := by
  rfl

theorem r1Polys_monic {k : Type v} [Ring k] [Nontrivial k] (n : ℕ) :
    ∀ r ∈ r1Polys k n, (paperMonomialOrder n).IsMonic r := by
  intro r hr
  rcases mem_r1Polys_iff.1 hr with ⟨u, v, huv, rfl⟩
  exact (paperMonomialOrder n).isMonic_sub_single (rho2Rel_lt huv)

theorem r1CompPolys_monic {k : Type v} [Ring k] [Nontrivial k] (n : ℕ) :
    ∀ r ∈ r1CompPolys k n, (paperMonomialOrder n).IsMonic r := by
  intro r hr
  rcases mem_r1CompPolys_iff.1 hr with ⟨u, v, huv, rfl⟩
  exact (paperMonomialOrder n).isMonic_sub_single (r1CompRel_lt huv)


end Papers.arxiv_2401_05731
