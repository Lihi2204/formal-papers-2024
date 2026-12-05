module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "Weak multiset
   sequenceability and weak BHR conjecture", arXiv:2403.06781, https://arxiv.org/abs/2403.06781.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_06781.Defs
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Coset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Two-Element Multiset Weak Realizations for Weak BHR

Formalization of the two-element building blocks for Section 3 of Simone Costa, *Weak multiset
sequenceability and weak BHR conjecture* (`arXiv:2403.06781`), under standard Lean axioms:

1. `lem_walk1`: in `ZMod v`, if `a₁` is invertible and `d ∣ v` satisfies
   `d * t * (2 * t + 1) ≤ v`, then `(0, a₁, 2 • a₁, ..., t • a₁)` avoids either
   `{1, ..., d * t}` or `{-1, ..., -(d * t)}`.
2. `prop_walk2` and `prop_walk2_zero`: in any finite group `G` (not necessarily abelian) whose
   prime divisors all exceed `t * (2 * t + 1)`, every two-element multiset
   `replicate l₁ a₁ + replicate l₂ a₂` of nonzero elements with `2 * t ≤ l₁` admits a $t$-weak
   multiset realization starting and ending with `t` steps equal to `a₁` (with `w 0 = 0` in
   `prop_walk2_zero`).

## Main declarations

- `Papers.arxiv_2403_06781.lem_walk1`
- `Papers.arxiv_2403_06781.prop_walk2_zero`
- `Papers.arxiv_2403_06781.prop_walk2`

## Source correspondence

- `main.tex`: Section 3, Lemma `\label{walk1}` (`lem_walk1`) and
  Proposition `\label{walk2}` (`prop_walk2`, `prop_walk2_zero`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_06781

/-! ### 1. Cyclic Walk Gap Lemma -/

section WalkOne

private lemma sum_sub_telescope {n : ℕ} (f : Fin (n + 1) → ℕ)
    (hmono : ∀ i : Fin n, f i.castSucc ≤ f i.succ) :
    (∑ i : Fin n, (f i.succ - f i.castSucc)) + f 0 = f (Fin.last n) := by
  induction n with
  | zero => simp [Fin.last]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hmono' : ∀ i : Fin n, f i.castSucc.castSucc ≤ f i.succ.castSucc :=
      fun i ↦ hmono i.castSucc
    have hrec := ih (fun i : Fin (n + 1) ↦ f i.castSucc) hmono'
    have hlast : f (Fin.last n).castSucc ≤ f (Fin.last (n + 1)) := hmono (Fin.last n)
    have hcast0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    have hlast_succ : (Fin.last n).succ = Fin.last (n + 1) := rfl
    rw [← hcast0] at hrec
    change (∑ i : Fin n, (f i.succ.castSucc - f i.castSucc.castSucc)) +
      (f (Fin.last n).succ - f (Fin.last n).castSucc) + f 0 = f (Fin.last (n + 1))
    rw [hlast_succ]
    omega

/-- For an invertible element `a₁ : ZMod v` and a divisor `d ∣ v` with
`d * t * (2 * t + 1) ≤ v`, the walk `(0, a₁, 2 • a₁, ..., t • a₁)` misses either
`{1, ..., d * t}` or `{-1, ..., -(d * t)}` in `ZMod v`. -/
theorem lem_walk1 {v d t : ℕ} {a₁ : ZMod v} (ha₁ : IsUnit a₁) (hd : d ∣ v)
    (hv : d * t * (2 * t + 1) ≤ v) :
    (∀ (i : Fin (t + 1)) (k : ℕ), 1 ≤ k → k ≤ d * t →
      (i.1 : ℕ) • a₁ ≠ (k : ZMod v)) ∨
    (∀ (i : Fin (t + 1)) (k : ℕ), 1 ≤ k → k ≤ d * t →
      (i.1 : ℕ) • a₁ ≠ -(k : ZMod v)) := by
  by_cases hdt : d * t = 0
  · exact Or.inl fun _ k hk1 hkle ↦ by omega
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ hdt (by simp [h0])
  have ht_pos : 1 ≤ t := Nat.pos_of_ne_zero fun h0 ↦ hdt (by simp [h0])
  have hdt_pos : 1 ≤ d * t := Nat.mul_pos hd_pos ht_pos
  have hv_ge : 3 ≤ v := by
    have h1 : 1 * (2 * 1 + 1) ≤ d * t * (2 * t + 1) :=
      Nat.mul_le_mul hdt_pos (by omega)
    omega
  have hv_pos : 0 < v := by omega
  have : NeZero v := ⟨by omega⟩
  have h2t1_le_v : 2 * t + 1 ≤ v := by
    have h1 : 1 * (2 * t + 1) ≤ d * t * (2 * t + 1) := Nat.mul_le_mul_right _ hdt_pos
    omega
  let w' : Fin (2 * t + 1) → ZMod v := fun j ↦ (j.1 : ℕ) • a₁
  have hw'_inj : Function.Injective fun j : Fin (2 * t + 1) ↦ (w' j).val := by
    intro j₁ j₂ hval
    have hw_eq : w' j₁ = w' j₂ := ZMod.val_injective v hval
    have hmul : (j₁.1 : ZMod v) * a₁ = (j₂.1 : ZMod v) * a₁ := by
      simpa only [w', nsmul_eq_mul] using hw_eq
    rcases ha₁ with ⟨u, rfl⟩
    have hcast : (j₁.1 : ZMod v) = (j₂.1 : ZMod v) := by
      have := congrArg (· * ((u⁻¹ : (ZMod v)ˣ) : ZMod v)) hmul
      simpa [mul_assoc] using this
    have hj1 : (j₁.1 : ZMod v).val = j₁.1 := ZMod.val_natCast_of_lt (by omega)
    have hj2 : (j₂.1 : ZMod v).val = j₂.1 := ZMod.val_natCast_of_lt (by omega)
    exact Fin.ext (by rw [← hj1, ← hj2, hcast])
  let S : Finset ℕ := Finset.univ.image fun j : Fin (2 * t + 1) ↦ (w' j).val
  have hScard : S.card = 2 * t + 1 := by
    rw [Finset.card_image_of_injective _ hw'_inj, Finset.card_fin]
  let xs : Fin (2 * t + 1) ↪o ℕ := S.orderEmbOfFin hScard
  have hxs_mem : ∀ m : Fin (2 * t + 1), xs m ∈ S := Finset.orderEmbOfFin_mem S hScard
  have hxs_img : Finset.univ.image xs = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, -, rfl⟩
      exact hxs_mem m
    · rw [Finset.card_image_of_injective _ xs.injective, Finset.card_fin, hScard]
  have hxs_lt : ∀ m : Fin (2 * t + 1), xs m < v := by
    intro m
    have hm : xs m ∈ S := hxs_mem m
    rcases Finset.mem_image.mp hm with ⟨j, -, hj⟩
    rw [← hj]
    exact ZMod.val_lt (w' j)
  have hxs0 : xs 0 = 0 := by
    have h0S : 0 ∈ S := by
      refine Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ?_⟩
      simp [w']
    rw [← hxs_img] at h0S
    rcases Finset.mem_image.mp h0S with ⟨r, -, hr⟩
    have hle : xs 0 ≤ xs r := xs.monotone (Fin.zero_le r)
    omega
  let gap : Fin (2 * t + 1) → ℕ := fun m ↦
    if hm : m.1 < 2 * t then xs ⟨m.1 + 1, by omega⟩ - xs m
    else v - xs (Fin.last (2 * t))
  have hgap_sum : ∑ m : Fin (2 * t + 1), gap m = v := by
    rw [Fin.sum_univ_castSucc]
    have hleft : ∀ m : Fin (2 * t), gap m.castSucc = xs m.succ - xs m.castSucc := by
      intro m
      simp [gap, Fin.succ]
    have hright : gap (Fin.last (2 * t)) = v - xs (Fin.last (2 * t)) := by
      simp [gap, Fin.last]
    simp_rw [hleft, hright]
    have hmono : ∀ i : Fin (2 * t), xs i.castSucc ≤ xs i.succ :=
      fun i ↦ xs.monotone (Nat.le_succ i.1)
    have htel := sum_sub_telescope xs hmono
    rw [hxs0, add_zero] at htel
    have hlast_lt : xs (Fin.last (2 * t)) < v := hxs_lt (Fin.last (2 * t))
    omega
  by_cases hbig : ∃ m : Fin (2 * t + 1), d * t + 1 ≤ gap m
  · rcases hbig with ⟨m, hm⟩
    have hxm : xs m ∈ S := hxs_mem m
    rcases Finset.mem_image.mp hxm with ⟨i_bar, -, hi_bar⟩
    have hmiss : ∀ (j : Fin (2 * t + 1)) (k : ℕ), 1 ≤ k → k ≤ d * t →
        w' j - w' i_bar ≠ (k : ZMod v) := by
      intro j k hk1 hk2 hEq
      have hsum : w' j = w' i_bar + (k : ZMod v) := by
        rw [← hEq, add_sub_cancel]
      have hval_lt : (w' i_bar).val + k < v := by
        rw [hi_bar]
        by_cases hm2 : m.1 < 2 * t
        · simp only [gap, hm2, ↓reduceDIte] at hm
          have hnxt : xs ⟨m.1 + 1, by omega⟩ < v := hxs_lt ⟨m.1 + 1, by omega⟩
          have hle : xs m ≤ xs ⟨m.1 + 1, by omega⟩ := xs.monotone (Nat.le_succ m.1)
          omega
        · simp only [gap, hm2, ↓reduceDIte] at hm
          have hm_last : m = Fin.last (2 * t) := Fin.ext (by simp [Fin.last]; omega)
          rw [hm_last]
          have hlt := hxs_lt (Fin.last (2 * t))
          omega
      have hwj_val : (w' j).val = xs m + k := by
        have hcast : w' i_bar + (k : ZMod v) = (((w' i_bar).val + k : ℕ) : ZMod v) := by
          rw [Nat.cast_add, ZMod.natCast_zmod_val]
        rw [hsum, hcast, ZMod.val_natCast_of_lt hval_lt, hi_bar]
      have hjS : (w' j).val ∈ S := Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
      rw [← hxs_img] at hjS
      rcases Finset.mem_image.mp hjS with ⟨r, -, hr⟩
      have hlt_xr : xs m < xs r := by omega
      have hmr : m < r := xs.strictMono.lt_iff_lt.mp hlt_xr
      by_cases hm2 : m.1 < 2 * t
      · simp only [gap, hm2, ↓reduceDIte] at hm
        have hle_r : (⟨m.1 + 1, by omega⟩ : Fin (2 * t + 1)) ≤ r := hmr
        have hxs_le : xs ⟨m.1 + 1, by omega⟩ ≤ xs r := xs.monotone hle_r
        omega
      · have hmlast : m.1 = 2 * t := by omega
        have hr_lt : r.1 < 2 * t + 1 := r.2
        have hm_lt_r : m.1 < r.1 := hmr
        omega
    by_cases hi_le : i_bar.1 ≤ t
    · refine Or.inl fun i k hk1 hk2 heq ↦ ?_
      let j : Fin (2 * t + 1) := ⟨i_bar.1 + i.1, by omega⟩
      have hdiff : w' j - w' i_bar = i.1 • a₁ := by
        simp only [w', j, add_nsmul, add_sub_cancel_left]
      exact hmiss j k hk1 hk2 (hdiff.trans heq)
    · refine Or.inr fun i k hk1 hk2 heq ↦ ?_
      let j : Fin (2 * t + 1) := ⟨i_bar.1 - i.1, by omega⟩
      have hsum : w' j + i.1 • a₁ = w' i_bar := by
        simp only [w', j, ← add_nsmul]
        congr 1
        omega
      have hdiff : w' j - w' i_bar = -(i.1 • a₁) := by
        rw [← hsum, sub_add_eq_sub_sub, sub_self, zero_sub]
      have hEq' : w' j - w' i_bar = (k : ZMod v) := by
        rw [hdiff, heq, neg_neg]
      exact hmiss j k hk1 hk2 hEq'
  · push Not at hbig
    have hle_sum : ∑ m : Fin (2 * t + 1), gap m ≤ ∑ _m : Fin (2 * t + 1), (d * t) :=
      Finset.sum_le_sum fun m _ ↦ Nat.le_of_lt_succ (hbig m)
    have hconst_sum : ∑ _m : Fin (2 * t + 1), (d * t) = (2 * t + 1) * (d * t) := by
      simp [Finset.sum_const, smul_eq_mul]
    rw [hgap_sum, hconst_sum] at hle_sum
    have hv_eq : v = (2 * t + 1) * (d * t) := by
      have : d * t * (2 * t + 1) = (2 * t + 1) * (d * t) := mul_comm _ _
      omega
    have hsum_eq : ∑ m : Fin (2 * t + 1), gap m = ∑ _m : Fin (2 * t + 1), (d * t) := by
      rw [hgap_sum, hconst_sum, hv_eq]
    have hgap_eq : ∀ m : Fin (2 * t + 1), gap m = d * t := fun m ↦
      (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ Nat.le_of_lt_succ (hbig i))).mp
        hsum_eq m (Finset.mem_univ m)
    have hxs_mul : ∀ (k : ℕ) (hk : k < 2 * t + 1), xs ⟨k, hk⟩ = k * (d * t) := by
      intro k
      induction k with
      | zero =>
        intro hk
        simpa using hxs0
      | succ k ih =>
        intro hk
        have hk' : k < 2 * t := by omega
        have hgapk := hgap_eq ⟨k, Nat.lt_of_succ_lt hk⟩
        simp only [gap, hk', ↓reduceDIte] at hgapk
        have hmono : xs ⟨k, Nat.lt_of_succ_lt hk⟩ ≤ xs ⟨k + 1, hk⟩ :=
          xs.monotone (Nat.le_succ k)
        have hprev := ih (Nat.lt_of_succ_lt hk)
        calc xs ⟨k + 1, hk⟩ = xs ⟨k, Nat.lt_of_succ_lt hk⟩ + d * t := by omega
          _ = k * (d * t) + d * t := by rw [hprev]
          _ = (k + 1) * (d * t) := by ring
    have hdvd_a1 : d * t ∣ a₁.val := by
      have ha1_mem : a₁.val ∈ S := by
        refine Finset.mem_image.mpr ⟨⟨1, by omega⟩, Finset.mem_univ _, ?_⟩
        simp [w']
      rw [← hxs_img] at ha1_mem
      rcases Finset.mem_image.mp ha1_mem with ⟨⟨m, hm⟩, -, hm_eq⟩
      rw [← hm_eq, hxs_mul m hm]
      exact dvd_mul_left (d * t) m
    have hdvd_v : d * t ∣ v := ⟨2 * t + 1, by rw [hv_eq, mul_comm]⟩
    have hcop : Nat.Coprime a₁.val v := by
      rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
      exact ha₁
    have hdt_dvd_one : d * t ∣ 1 := by
      rw [← hcop]
      exact Nat.dvd_gcd hdvd_a1 hdvd_v
    have hdt_one : d * t = 1 := Nat.dvd_one.mp hdt_dvd_one
    have hd_one : d = 1 := Nat.dvd_one.mp ⟨t, hdt_one.symm⟩
    have ht_one : t = 1 := Nat.dvd_one.mp ⟨d, by rw [← hdt_one, mul_comm]⟩
    have hv_three : v = 3 := by rw [hv_eq, hdt_one, ht_one]
    subst hd_one ht_one hv_three
    have ha1_lt : a₁.val < 3 := ZMod.val_lt a₁
    have ha1_ne0 : a₁ ≠ 0 := ha₁.ne_zero
    have ha1_val_ne0 : a₁.val ≠ 0 := fun h0 ↦
      ha1_ne0 (by rw [← ZMod.natCast_zmod_val a₁, h0]; rfl)
    have ha1_cases : a₁ = 1 ∨ a₁ = 2 := by
      rcases (by omega : a₁.val = 1 ∨ a₁.val = 2) with h1 | h2
      · left; rw [← ZMod.natCast_zmod_val a₁, h1]; rfl
      · right; rw [← ZMod.natCast_zmod_val a₁, h2]; rfl
    rcases ha1_cases with rfl | rfl
    · refine Or.inr fun i k hk1 hk2 ↦ ?_
      have hk_eq : k = 1 := by omega
      subst hk_eq
      fin_cases i <;> decide
    · refine Or.inl fun i k hk1 hk2 ↦ ?_
      have hk_eq : k = 1 := by omega
      subst hk_eq
      fin_cases i <;> decide

end WalkOne

/-! ### 2. Two-Element Realizations -/

section WalkTwo

private noncomputable def zmodHomZmultiples {G : Type*} [AddGroup G] (a : G) :
    ZMod (addOrderOf a) →+ AddSubgroup.zmultiples a :=
  ZMod.lift (addOrderOf a)
    ⟨{ toFun := fun n ↦ ⟨n • a, AddSubgroup.zsmul_mem_zmultiples a n⟩
       map_zero' := Subtype.ext (zero_zsmul a)
       map_add' := fun m n ↦ Subtype.ext (add_zsmul a m n) },
     Subtype.ext (by
       change ((addOrderOf a : ℕ) : ℤ) • a = 0
       rw [natCast_zsmul, addOrderOf_nsmul_eq_zero])⟩

private lemma zmodHomZmultiples_intCast {G : Type*} [AddGroup G] (a : G) (n : ℤ) :
    ((zmodHomZmultiples a (n : ZMod (addOrderOf a)) : AddSubgroup.zmultiples a) : G) =
      n • a := by
  have h : zmodHomZmultiples a (n : ZMod (addOrderOf a)) =
      ⟨n • a, AddSubgroup.zsmul_mem_zmultiples a n⟩ := by
    dsimp only [zmodHomZmultiples]
    rw [ZMod.lift_coe]
    rfl
  exact congrArg Subtype.val h

private noncomputable def zmodEquivZmultiples {G : Type*} [AddGroup G] [Finite G] (a : G) :
    ZMod (addOrderOf a) ≃+ AddSubgroup.zmultiples a := by
  have hpos : 0 < addOrderOf a := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a)
  have : NeZero (addOrderOf a) := ⟨Nat.ne_of_gt hpos⟩
  have hψ_inj : Function.Injective (zmodHomZmultiples a) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hzx : ((x.val : ℤ) : ZMod (addOrderOf a)) = x := by simp
    have hcast : (x.val : ℤ) • a = 0 := by
      have hx' : zmodHomZmultiples a ((x.val : ℤ) : ZMod (addOrderOf a)) = 0 := by
        rw [hzx]; exact hx
      have hsub := congrArg (fun z : AddSubgroup.zmultiples a ↦ (z : G)) hx'
      rw [zmodHomZmultiples_intCast] at hsub
      exact hsub
    have hns : x.val • a = 0 := by rwa [← natCast_zsmul]
    have hdvd : addOrderOf a ∣ x.val := addOrderOf_dvd_of_nsmul_eq_zero hns
    have hlt : x.val < addOrderOf a := ZMod.val_lt x
    have hz : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact (ZMod.val_eq_zero x).mp hz
  have hψ_surj : Function.Surjective (zmodHomZmultiples a) := by
    rintro ⟨y, hy⟩
    rcases AddSubgroup.mem_zmultiples_iff.mp hy with ⟨n, rfl⟩
    refine ⟨(n : ZMod (addOrderOf a)), Subtype.ext ?_⟩
    exact zmodHomZmultiples_intCast a n
  exact AddEquiv.ofBijective (zmodHomZmultiples a) ⟨hψ_inj, hψ_surj⟩

private lemma zmodEquivZmultiples_natCast {G : Type*} [AddGroup G] [Finite G] (a : G)
    (k : ℕ) :
    ((zmodEquivZmultiples a (k : ZMod (addOrderOf a)) : AddSubgroup.zmultiples a) : G) =
      k • a := by
  have hk : (k : ZMod (addOrderOf a)) = ((k : ℤ) : ZMod (addOrderOf a)) := by simp
  change ((zmodHomZmultiples a (k : ZMod (addOrderOf a)) : AddSubgroup.zmultiples a) : G) =
    k • a
  rw [hk, zmodHomZmultiples_intCast, natCast_zsmul]

private lemma zmodEquivZmultiples_symm_nsmul {G : Type*} [AddGroup G] [Finite G] (a : G)
    (k : ℕ) :
    (zmodEquivZmultiples a).symm ⟨k • a, AddSubgroup.nsmul_mem_zmultiples a k⟩ =
      (k : ZMod (addOrderOf a)) := by
  apply (zmodEquivZmultiples a).injective
  rw [(zmodEquivZmultiples a).apply_symm_apply]
  exact Subtype.ext (zmodEquivZmultiples_natCast a k).symm

private lemma natCard_zmultiples {G : Type*} [AddGroup G] [Finite G] (a : G) :
    Nat.card (AddSubgroup.zmultiples a) = addOrderOf a := by
  rw [← Nat.card_congr (zmodEquivZmultiples a).toEquiv, Nat.card_zmod]

private lemma zmod_addSubgroup_eq_zmultiples {N M k : ℕ} (hN : 0 < N) (hM : 0 < M)
    (hkM : k * M = N) (H : AddSubgroup (ZMod N)) (hcard : Nat.card H = M) :
    H = AddSubgroup.zmultiples (k : ZMod N) := by
  have : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hkM; omega
  have hsub : H ≤ AddSubgroup.zmultiples (k : ZMod N) := by
    intro x hx
    have hord : M • (⟨x, hx⟩ : H) = 0 := by
      rw [← hcard]
      exact addOrderOf_dvd_iff_nsmul_eq_zero.mp (addOrderOf_dvd_natCard _)
    have hMx : M • x = 0 := congrArg Subtype.val hord
    have hcast : ((M * x.val : ℕ) : ZMod N) = 0 := by
      simpa [nsmul_eq_mul, Nat.cast_mul] using hMx
    have hdvdN : N ∣ M * x.val := (ZMod.natCast_eq_zero_iff (M * x.val) N).mp hcast
    have hdvd_k : k ∣ x.val := by
      have : M * k ∣ M * x.val := by rwa [mul_comm M k, hkM]
      exact Nat.dvd_of_mul_dvd_mul_left hM this
    rcases hdvd_k with ⟨r, hr⟩
    have hx_eq : x = (r : ℤ) • (k : ZMod N) := by
      rw [← ZMod.natCast_zmod_val x, hr, Nat.cast_mul, zsmul_eq_mul, Int.cast_natCast, mul_comm]
    exact hx_eq ▸ AddSubgroup.zsmul_mem_zmultiples (k : ZMod N) (r : ℤ)
  have hcardK : Nat.card (AddSubgroup.zmultiples (k : ZMod N)) = M := by
    rw [natCard_zmultiples (k : ZMod N), ZMod.addOrderOf_coe k hN.ne']
    have hdvd : k ∣ N := ⟨M, hkM.symm⟩
    rw [Nat.gcd_eq_right hdvd, ← hkM, Nat.mul_div_cancel_left M hk_pos]
  have hset : (H : Set (ZMod N)) = (AddSubgroup.zmultiples (k : ZMod N) : Set (ZMod N)) := by
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card (AddSubgroup.zmultiples (k : ZMod N)) ≤ Nat.card H
    rw [hcard, hcardK]
  exact SetLike.coe_set_eq.mp hset

private lemma exists_unit_mul_eq_of_zmultiples_eq {v d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (hdm : d * m = v) {g : ZMod v}
    (hg : AddSubgroup.zmultiples g = AddSubgroup.zmultiples (d : ZMod v)) :
    ∃ u : (ZMod v)ˣ, (u : ZMod v) * g = (d : ZMod v) := by
  have hv_pos : 0 < v := by rw [← hdm]; exact Nat.mul_pos hd hm
  have : NeZero v := ⟨Nat.ne_of_gt hv_pos⟩
  have hg_mem : g ∈ AddSubgroup.zmultiples (d : ZMod v) := by
    rw [← hg]
    exact AddSubgroup.mem_zmultiples g
  have hd_mem : (d : ZMod v) ∈ AddSubgroup.zmultiples g := by
    rw [hg]
    exact AddSubgroup.mem_zmultiples (d : ZMod v)
  rcases AddSubgroup.mem_zmultiples_iff.mp hg_mem with ⟨k, hk⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp hd_mem with ⟨l, hl⟩
  have hgk : g = (k : ZMod v) * (d : ZMod v) := by rw [← hk, zsmul_eq_mul]
  have hdl : (d : ZMod v) = (l : ZMod v) * g := by rw [← hl, zsmul_eq_mul]
  have hzero : (((l * k - 1) * (d : ℤ) : ℤ) : ZMod v) = 0 := by
    push_cast
    calc ((l : ZMod v) * (k : ZMod v) - 1) * (d : ZMod v)
        = (l : ZMod v) * ((k : ZMod v) * (d : ZMod v)) - (d : ZMod v) := by ring
      _ = (l : ZMod v) * g - (d : ZMod v) := by rw [hgk]
      _ = 0 := sub_eq_zero.mpr hdl.symm
  have hdvd_v : (v : ℤ) ∣ (l * k - 1) * (d : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ((l * k - 1) * (d : ℤ)) v).mp hzero
  have hdvd_m : (m : ℤ) ∣ l * k - 1 := by
    have h1 : (d : ℤ) * (m : ℤ) ∣ (d : ℤ) * (l * k - 1) := by
      rw [mul_comm (d : ℤ) (l * k - 1)]
      have hvz : (v : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast hdm.symm
      rwa [← hvz]
    exact Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hd.ne') h1
  have hmul_m : (l : ZMod m) * (k : ZMod m) = 1 := by
    have hzero_m : ((l * k - 1 : ℤ) : ZMod m) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (l * k - 1) m).mpr hdvd_m
    push_cast at hzero_m
    exact sub_eq_zero.mp hzero_m
  let um : (ZMod m)ˣ := ⟨(l : ZMod m), (k : ZMod m), hmul_m, mul_comm (k : ZMod m) _ ▸ hmul_m⟩
  have hmv : m ∣ v := ⟨d, mul_comm d m ▸ hdm.symm⟩
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hmv um
  have hucast : ((u : ZMod v).val : ZMod m) = (l : ZMod m) := by
    have hval := ZMod.unitsMap_val hmv u
    rw [hu] at hval
    have hcast_eq : (ZMod.cast (u : ZMod v) : ZMod m) = ((u : ZMod v).val : ZMod m) := by
      have h1 := ZMod.cast_natCast (R := ZMod m) hmv (u : ZMod v).val
      rwa [ZMod.natCast_zmod_val] at h1
    change (um : ZMod m) = (ZMod.cast (u : ZMod v) : ZMod m) at hval
    rw [← hcast_eq, ← hval]
  have hdvd_u : (m : ℤ) ∣ ((u : ZMod v).val : ℤ) * k - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hucast, hmul_m, sub_self]
  have hdvd_uv : (v : ℤ) ∣ (((u : ZMod v).val : ℤ) * k - 1) * (d : ℤ) := by
    have hvz : (v : ℤ) = (m : ℤ) * (d : ℤ) := by
      rw [mul_comm]
      exact_mod_cast hdm.symm
    rw [hvz]
    exact mul_dvd_mul_right hdvd_u (d : ℤ)
  have hzero_v : (((((u : ZMod v).val : ℤ) * k - 1) * (d : ℤ) : ℤ) : ZMod v) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ v).mpr hdvd_uv
  push_cast at hzero_v
  rw [ZMod.natCast_zmod_val] at hzero_v
  refine ⟨u, ?_⟩
  calc (u : ZMod v) * g = (u : ZMod v) * ((k : ZMod v) * (d : ZMod v)) := by rw [hgk]
    _ = ((u : ZMod v) * (k : ZMod v)) * (d : ZMod v) := by ring
    _ = (d : ZMod v) := sub_eq_zero.mp (by simpa [sub_mul] using hzero_v)

private def twoElemSteps {G : Type*} (t l₁ l₂ : ℕ) (a₁ s : G) : Fin (l₁ + l₂) → G :=
  fun k ↦ if k.1 < t then a₁ else if k.1 < t + l₂ then s else a₁

private lemma twoElemSteps_first {G : Type*} {t l₁ l₂ : ℕ} {a₁ s : G}
    {k : Fin (l₁ + l₂)} (hk : k.1 < t) : twoElemSteps t l₁ l₂ a₁ s k = a₁ := by
  simp [twoElemSteps, hk]

private lemma twoElemSteps_mid {G : Type*} {t l₁ l₂ : ℕ} {a₁ s : G}
    {k : Fin (l₁ + l₂)} (hk1 : t ≤ k.1) (hk2 : k.1 < t + l₂) :
    twoElemSteps t l₁ l₂ a₁ s k = s := by
  have hk1' : ¬ k.1 < t := by omega
  simp [twoElemSteps, hk1', hk2]

private lemma twoElemSteps_last {G : Type*} {t l₁ l₂ : ℕ} {a₁ s : G}
    (hlam₁ : 2 * t ≤ l₁) {k : Fin (l₁ + l₂)} (hk : l₁ + l₂ - t ≤ k.1) :
    twoElemSteps t l₁ l₂ a₁ s k = a₁ := by
  have hk1 : ¬ k.1 < t := by omega
  have hk2 : ¬ k.1 < t + l₂ := by omega
  simp [twoElemSteps, hk1, hk2]

private lemma twoElemSteps_multiset {G : Type*} {t l₁ l₂ : ℕ} (hlam₁ : 2 * t ≤ l₁)
    (a₁ a₂ : G) :
    Multiset.ofList (List.ofFn (twoElemSteps t l₁ l₂ a₁ a₂)) =
      Multiset.replicate l₁ a₁ + Multiset.replicate l₂ a₂ := by
  have hlist : List.ofFn (twoElemSteps t l₁ l₂ a₁ a₂) =
      List.replicate t a₁ ++ List.replicate l₂ a₂ ++ List.replicate (l₁ - t) a₁ := by
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      simp only [List.length_ofFn] at hk1
      rw [List.getElem_ofFn]
      by_cases h1 : k < t
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
        exact twoElemSteps_first h1
      · by_cases h2 : k < t + l₂
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp [twoElemSteps, h1, h2]
        · rw [List.getElem_append_right (by simp; omega)]
          simp [twoElemSteps, h1, h2]
  change (List.ofFn (twoElemSteps t l₁ l₂ a₁ a₂) : Multiset G) =
    Multiset.replicate l₁ a₁ + Multiset.replicate l₂ a₂
  rw [hlist, ← Multiset.coe_add, ← Multiset.coe_add, Multiset.coe_replicate,
    Multiset.coe_replicate, Multiset.coe_replicate, add_right_comm, ← Multiset.replicate_add]
  congr 2
  omega

private lemma isMultisetRealization_twoElemSteps {G : Type*} [AddGroup G]
    {t l₁ l₂ : ℕ} (hlam₁ : 2 * t ≤ l₁) (a₁ a₂ s : G) (hs : s = a₂ ∨ s = -a₂) :
    IsMultisetRealization (Multiset.replicate l₁ a₁ + Multiset.replicate l₂ a₂)
      (Sequenceable.prefixSum (twoElemSteps t l₁ l₂ a₁ s)) := by
  rw [isMultisetRealization_iff]
  refine ⟨twoElemSteps t l₁ l₂ a₁ a₂, twoElemSteps_multiset hlam₁ a₁ a₂, fun i ↦ ?_⟩
  rw [Sequenceable.prefixSum_succ, neg_add_cancel_left]
  by_cases h1 : i.1 < t
  · left; simp [twoElemSteps, h1]
  · by_cases h2 : i.1 < t + l₂
    · rcases hs with rfl | rfl
      · left; simp [twoElemSteps, h1, h2]
      · right; simp [twoElemSteps, h1, h2]
    · left; simp [twoElemSteps, h1, h2]

private lemma prefixSum_twoElemSteps_first {G : Type*} [AddGroup G]
    {t l₁ l₂ : ℕ} (a₁ s : G) {k : ℕ} (hk : k ≤ l₁ + l₂) (hkt : k ≤ t) :
    Sequenceable.prefixSum (twoElemSteps t l₁ l₂ a₁ s) ⟨k, Nat.lt_succ_of_le hk⟩ =
      k • a₁ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsucc : (⟨k + 1, Nat.lt_succ_of_le hk⟩ : Fin (l₁ + l₂ + 1)) =
        (⟨k, by omega⟩ : Fin (l₁ + l₂)).succ := rfl
    rw [hsucc, Sequenceable.prefixSum_succ]
    change Sequenceable.prefixSum (twoElemSteps t l₁ l₂ a₁ s) ⟨k, by omega⟩ +
      twoElemSteps t l₁ l₂ a₁ s ⟨k, by omega⟩ = (k + 1) • a₁
    rw [ih (by omega) (by omega), twoElemSteps_first (by dsimp; omega), succ_nsmul]

private lemma prefixSum_twoElemSteps_mid {G : Type*} [AddGroup G]
    {t l₁ l₂ : ℕ} (hlam₁ : 2 * t ≤ l₁) (a₁ s : G) {k : ℕ} (hk1 : t ≤ k) (hk2 : k ≤ t + l₂) :
    Sequenceable.prefixSum (twoElemSteps t l₁ l₂ a₁ s) ⟨k, by omega⟩ =
      t • a₁ + (k - t) • s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction d with
  | zero =>
    simp only [add_zero, Nat.sub_self, zero_smul]
    exact prefixSum_twoElemSteps_first a₁ s (by omega) le_rfl
  | succ d ih =>
    have hsucc : (⟨t + (d + 1), by omega⟩ : Fin (l₁ + l₂ + 1)) =
        (⟨t + d, by omega⟩ : Fin (l₁ + l₂)).succ := rfl
    rw [hsucc, Sequenceable.prefixSum_succ]
    change Sequenceable.prefixSum (twoElemSteps t l₁ l₂ a₁ s) ⟨t + d, by omega⟩ +
      twoElemSteps t l₁ l₂ a₁ s ⟨t + d, by omega⟩ = t • a₁ + (t + (d + 1) - t) • s
    rw [ih (by omega) (by omega), twoElemSteps_mid (by dsimp; omega) (by dsimp; omega)]
    have hsub1 : t + d - t = d := Nat.add_sub_cancel_left t d
    have hsub2 : t + (d + 1) - t = d + 1 := Nat.add_sub_cancel_left t (d + 1)
    rw [hsub1, hsub2, succ_nsmul, add_assoc]

private lemma prefixSum_twoElemSteps_last {G : Type*} [AddGroup G]
    {t l₁ l₂ : ℕ} (hlam₁ : 2 * t ≤ l₁) (a₁ s : G) {k : ℕ}
    (hk1 : t + l₂ ≤ k) (hk2 : k ≤ l₁ + l₂) :
    Sequenceable.prefixSum (twoElemSteps t l₁ l₂ a₁ s) ⟨k, by omega⟩ =
      t • a₁ + l₂ • s + (k - t - l₂) • a₁ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction d with
  | zero =>
    simp only [add_zero]
    have h0 : (t + l₂ - t - l₂) • a₁ = 0 := by
      have : t + l₂ - t - l₂ = 0 := by omega
      rw [this, zero_smul]
    rw [h0, add_zero (t • a₁ + l₂ • s)]
    simpa using prefixSum_twoElemSteps_mid hlam₁ a₁ s (by omega) le_rfl
  | succ d ih =>
    have hsucc : (⟨t + l₂ + (d + 1), by omega⟩ : Fin (l₁ + l₂ + 1)) =
        (⟨t + l₂ + d, by omega⟩ : Fin (l₁ + l₂)).succ := rfl
    rw [hsucc, Sequenceable.prefixSum_succ]
    change Sequenceable.prefixSum (twoElemSteps t l₁ l₂ a₁ s) ⟨t + l₂ + d, by omega⟩ +
      twoElemSteps t l₁ l₂ a₁ s ⟨t + l₂ + d, by omega⟩ =
      t • a₁ + l₂ • s + (t + l₂ + (d + 1) - t - l₂) • a₁
    have hlast_step : twoElemSteps t l₁ l₂ a₁ s ⟨t + l₂ + d, by omega⟩ = a₁ := by
      have h1 : ¬ t + l₂ + d < t := by omega
      have h2 : ¬ t + l₂ + d < t + l₂ := by omega
      simp [twoElemSteps, h1, h2]
    rw [ih (by omega) (by omega), hlast_step]
    have hsub1 : t + l₂ + d - t - l₂ = d := by omega
    have hsub2 : t + l₂ + (d + 1) - t - l₂ = d + 1 := by omega
    rw [hsub1, hsub2, succ_nsmul, add_assoc]

private lemma hasTWeakWalk_twoElemSteps {G : Type*} [AddGroup G]
    {t l₁ l₂ : ℕ} (hlam₁ : 2 * t ≤ l₁) (hlam₂ : 1 ≤ l₂)
    {a₁ s : G}
    (hord₁ : ∀ k : ℕ, 1 ≤ k → k ≤ t → k • a₁ ≠ 0)
    (hords : ∀ k : ℕ, 1 ≤ k → k ≤ t → k • s ≠ 0)
    (hcross : ∀ r c : ℕ, r ≤ t → 1 ≤ c → c ≤ t → r • a₁ + c • s ≠ 0) :
    HasTWeakWalk t (Sequenceable.prefixSum (twoElemSteps t l₁ l₂ a₁ s)) := by
  let a := twoElemSteps t l₁ l₂ a₁ s
  let w := Sequenceable.prefixSum a
  have hw_first : ∀ (k : Fin (l₁ + l₂ + 1)), k.1 ≤ t → w k = k.1 • a₁ := fun k hk ↦ by
    have h := prefixSum_twoElemSteps_first (t := t) (l₁ := l₁) (l₂ := l₂) a₁ s
      (Nat.le_of_lt_succ k.2) hk
    simpa [w, a] using h
  have hw_mid : ∀ (k : Fin (l₁ + l₂ + 1)), t ≤ k.1 → k.1 ≤ t + l₂ →
      w k = t • a₁ + (k.1 - t) • s := fun k hk1 hk2 ↦ by
    have h := prefixSum_twoElemSteps_mid (t := t) (l₁ := l₁) (l₂ := l₂) hlam₁ a₁ s hk1 hk2
    simpa [w, a] using h
  have hw_last : ∀ (k : Fin (l₁ + l₂ + 1)), t + l₂ ≤ k.1 →
      w k = t • a₁ + l₂ • s + (k.1 - t - l₂) • a₁ := fun k hk1 ↦ by
    have h := prefixSum_twoElemSteps_last (t := t) (l₁ := l₁) (l₂ := l₂) hlam₁ a₁ s hk1
      (Nat.le_of_lt_succ k.2)
    simpa [w, a] using h
  have h12 : ∀ (i j : Fin (l₁ + l₂ + 1)), i < j → j.1 - i.1 ≤ t →
      i.1 ≤ t → j.1 ≤ t + l₂ → w i ≠ w j := by
    intro i j hij hle hi hj heq
    by_cases hj' : j.1 ≤ t
    · rw [hw_first i hi, hw_first j hj'] at heq
      have hsplit : j.1 = i.1 + (j.1 - i.1) := by have : i.1 < j.1 := hij; omega
      have hsum : i.1 • a₁ + 0 = i.1 • a₁ + (j.1 - i.1) • a₁ := by
        rw [add_zero, ← add_nsmul, ← hsplit, heq]
      exact hord₁ (j.1 - i.1) (by have : i.1 < j.1 := hij; omega) hle
        (add_left_cancel hsum).symm
    · have hj_gt : t < j.1 := Nat.lt_of_not_le hj'
      rw [hw_first i hi, hw_mid j (by omega) hj] at heq
      have hsplit : t = i.1 + (t - i.1) := by omega
      have hsum : i.1 • a₁ + 0 = i.1 • a₁ + ((t - i.1) • a₁ + (j.1 - t) • s) := by
        rw [add_zero, ← add_assoc, ← add_nsmul, ← hsplit, heq]
      exact hcross (t - i.1) (j.1 - t) (by omega) (by omega) (by omega)
        (add_left_cancel hsum).symm
  have h23 : ∀ (i j : Fin (l₁ + l₂ + 1)), i < j → j.1 - i.1 ≤ t →
      t < i.1 → w i ≠ w j := by
    intro i j hij hle hi heq
    by_cases hj' : j.1 ≤ t + l₂
    · rw [hw_mid i (by omega) (by omega), hw_mid j (by omega) hj'] at heq
      have hsub := add_left_cancel heq
      have hsplit : j.1 - t = (i.1 - t) + (j.1 - i.1) := by
        have : i.1 < j.1 := hij; omega
      have hsum : (i.1 - t) • s + 0 = (i.1 - t) • s + (j.1 - i.1) • s := by
        rw [add_zero, ← add_nsmul, ← hsplit, hsub]
      exact hords (j.1 - i.1) (by have : i.1 < j.1 := hij; omega) hle
        (add_left_cancel hsum).symm
    · have hj_gt : t + l₂ < j.1 := Nat.lt_of_not_le hj'
      by_cases hi' : i.1 ≤ t + l₂
      · rw [hw_mid i (by omega) hi', hw_last j (by omega)] at heq
        rw [add_assoc (t • a₁)] at heq
        have hsub := add_left_cancel heq
        by_cases hitl : i.1 = t + l₂
        · have h0 : (j.1 - t - l₂) • a₁ = 0 := by simpa [hitl] using hsub.symm
          exact hord₁ (j.1 - t - l₂) (by omega) (by omega) h0
        · have hsplit : l₂ = (i.1 - t) + (t + l₂ - i.1) := by omega
          have hsum : (i.1 - t) • s + 0 =
              (i.1 - t) • s + ((t + l₂ - i.1) • s + (j.1 - t - l₂) • a₁) := by
            rw [add_zero, ← add_assoc, ← add_nsmul, ← hsplit, hsub]
          have hzero : (t + l₂ - i.1) • s + (j.1 - t - l₂) • a₁ = 0 :=
            (add_left_cancel hsum).symm
          have hzero' : (j.1 - t - l₂) • a₁ + (t + l₂ - i.1) • s = 0 := by
            have hneg : (j.1 - t - l₂) • a₁ = -((t + l₂ - i.1) • s) :=
              eq_neg_of_add_eq_zero_right hzero
            rw [hneg, neg_add_cancel]
          exact hcross (j.1 - t - l₂) (t + l₂ - i.1) (by omega) (by omega) (by omega) hzero'
      · rw [hw_last i (by omega), hw_last j (by omega)] at heq
        have hsub := add_left_cancel heq
        have hsplit : j.1 - t - l₂ = (i.1 - t - l₂) + (j.1 - i.1) := by
          have : i.1 < j.1 := hij; omega
        have hsum : (i.1 - t - l₂) • a₁ + 0 = (i.1 - t - l₂) • a₁ + (j.1 - i.1) • a₁ := by
          rw [add_zero, ← add_nsmul, ← hsplit, hsub]
        exact hord₁ (j.1 - i.1) (by have : i.1 < j.1 := hij; omega) hle
          (add_left_cancel hsum).symm
  have hstep_back : ∀ (i j : Fin (l₁ + l₂ + 1)), i < j → j.1 - i.1 ≤ t →
      i.1 ≤ t → t + l₂ < j.1 → w i = w j →
      ∃ (i' j' : Fin (l₁ + l₂ + 1)), i' < j' ∧ j'.1 - i'.1 ≤ t ∧ i'.1 ≤ t ∧
        j'.1 = j.1 - 1 ∧ w i' = w j' := by
    intro i j hij hle hi hj heq
    have hi_pos : 1 ≤ i.1 := by omega
    let i' : Fin (l₁ + l₂) := ⟨i.1 - 1, by omega⟩
    let j' : Fin (l₁ + l₂) := ⟨j.1 - 1, by omega⟩
    have hi_succ : i'.succ = i := Fin.ext (by dsimp [i']; omega)
    have hj_succ : j'.succ = j := Fin.ext (by dsimp [j']; omega)
    have ha_i : a i' = a₁ := twoElemSteps_first (by dsimp [i']; omega)
    have ha_j : a j' = a₁ := by
      have h1 : ¬ j'.1 < t := by dsimp [j']; omega
      have h2 : ¬ j'.1 < t + l₂ := by dsimp [j']; omega
      simp [a, twoElemSteps, h1, h2]
    have heq' : w i'.castSucc = w j'.castSucc := by
      dsimp only [w] at heq ⊢
      rw [← hi_succ, ← hj_succ, Sequenceable.prefixSum_succ, Sequenceable.prefixSum_succ,
        ha_i, ha_j] at heq
      exact add_right_cancel heq
    exact ⟨i'.castSucc, j'.castSucc, show i'.1 < j'.1 by dsimp [i', j']; omega,
      by dsimp [i', j']; omega, by dsimp [i']; omega, by dsimp [j'], heq'⟩
  have h13 : ∀ k : ℕ, ∀ (i j : Fin (l₁ + l₂ + 1)), i < j → j.1 - i.1 ≤ t →
      i.1 ≤ t → t + l₂ < j.1 → j.1 - (t + l₂ + 1) = k → w i ≠ w j := by
    intro k
    induction k with
    | zero =>
      intro i j hij hle hi hj hdiff heq
      obtain ⟨i', j', hij', hle', hi', hj', heq'⟩ := hstep_back i j hij hle hi hj heq
      exact h12 i' j' hij' hle' hi' (by omega) heq'
    | succ k ih =>
      intro i j hij hle hi hj hdiff heq
      obtain ⟨i', j', hij', hle', hi', hj', heq'⟩ := hstep_back i j hij hle hi hj heq
      exact ih i' j' hij' hle' hi' (by omega) (by omega) heq'
  rw [hasTWeakWalk_iff]
  intro i j hij hle
  by_cases hi : i.1 ≤ t
  · by_cases hj : j.1 ≤ t + l₂
    · exact h12 i j hij hle hi hj
    · exact h13 (j.1 - (t + l₂ + 1)) i j hij hle hi (Nat.lt_of_not_le hj) rfl
  · exact h23 i j hij hle (Nat.lt_of_not_le hi)

private lemma nsmul_neg_eq {G : Type*} [AddGroup G] (k : ℕ) (a : G) :
    k • (-a) = -(k • a) := by
  induction k with
  | zero => simp
  | succ k ih => rw [succ_nsmul, ih, succ_nsmul', neg_add_rev]

/-- Variant of `prop_walk2` additionally recording `w 0 = 0` for walk gluing. -/
theorem prop_walk2_zero {G : Type*} [AddGroup G] [Finite G] {t l₁ l₂ : ℕ} {a₁ a₂ : G}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hlam₁ : 2 * t ≤ l₁)
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → t * (2 * t + 1) < p) :
    ∃ w : Fin (l₁ + l₂ + 1) → G,
      IsTWeakMultisetRealization t
        (Multiset.replicate l₁ a₁ + Multiset.replicate l₂ a₂) w ∧
      (∀ i : Fin (l₁ + l₂), i.1 < t → -(w i.castSucc) + w i.succ = a₁) ∧
      (∀ i : Fin (l₁ + l₂), l₁ + l₂ - t ≤ i.1 → -(w i.castSucc) + w i.succ = a₁) ∧
      w 0 = 0 := by
  by_cases ht : t = 0
  · subst ht
    let a : Fin (l₁ + l₂) → G := twoElemSteps 0 l₁ l₂ a₁ a₂
    refine ⟨Sequenceable.prefixSum a,
      (isTWeakMultisetRealization_iff 0 _ _).mpr
        ⟨isMultisetRealization_twoElemSteps hlam₁ a₁ a₂ a₂ (Or.inl rfl),
         hasTWeakWalk_zero (Sequenceable.prefixSum a)⟩,
      ?_, ?_, Sequenceable.prefixSum_zero a⟩
    · intro i hi; omega
    · intro i hi; omega
  have hord₁ : ∀ k : ℕ, 1 ≤ k → k ≤ t → k • a₁ ≠ 0 :=
    fun k hk1 hk2 ↦ nsmul_ne_zero_of_prime_dvd_gt hp ha₁ hk1 (by nlinarith)
  have hord₂ : ∀ k : ℕ, 1 ≤ k → k ≤ t → k • a₂ ≠ 0 :=
    fun k hk1 hk2 ↦ nsmul_ne_zero_of_prime_dvd_gt hp ha₂ hk1 (by nlinarith)
  have hord₂_neg : ∀ k : ℕ, 1 ≤ k → k ≤ t → k • (-a₂) ≠ 0 := by
    intro k hk1 hk2 h0
    rw [nsmul_neg_eq, neg_eq_zero] at h0
    exact hord₂ k hk1 hk2 h0
  by_cases hlam₂ : l₂ = 0
  · subst hlam₂
    let a : Fin (l₁ + 0) → G := twoElemSteps t l₁ 0 a₁ a₂
    let w := Sequenceable.prefixSum a
    have hw_val : ∀ k : Fin (l₁ + 0 + 1), w k = k.1 • a₁ := by
      intro k
      rcases k with ⟨k, hk⟩
      induction k with
      | zero => simp [w]
      | succ k ih =>
        have hsucc : (⟨k + 1, hk⟩ : Fin (l₁ + 0 + 1)) = (⟨k, by omega⟩ : Fin (l₁ + 0)).succ := rfl
        dsimp only [w]
        rw [hsucc, Sequenceable.prefixSum_succ]
        change w ⟨k, by omega⟩ + a ⟨k, by omega⟩ = (k + 1) • a₁
        have ha_eq : a ⟨k, by omega⟩ = a₁ := by
          by_cases hkt : k < t
          · exact twoElemSteps_first hkt
          · simp [a, twoElemSteps, hkt]
        rw [ih (by omega), ha_eq, succ_nsmul]
    refine ⟨w,
      (isTWeakMultisetRealization_iff t _ _).mpr
        ⟨isMultisetRealization_twoElemSteps hlam₁ a₁ a₂ a₂ (Or.inl rfl), ?_⟩,
      ?_, ?_, Sequenceable.prefixSum_zero a⟩
    · rw [hasTWeakWalk_iff]
      intro i j hij hle heq
      rw [hw_val i, hw_val j] at heq
      have hsplit : j.1 = i.1 + (j.1 - i.1) := by have : i.1 < j.1 := hij; omega
      have hsum : i.1 • a₁ + 0 = i.1 • a₁ + (j.1 - i.1) • a₁ := by
        rw [add_zero, ← add_nsmul, ← hsplit, heq]
      exact hord₁ (j.1 - i.1) (by have : i.1 < j.1 := hij; omega) hle
        (add_left_cancel hsum).symm
    · intro i hi
      dsimp only [w]
      rw [Sequenceable.prefixSum_succ, neg_add_cancel_left]
      exact twoElemSteps_first hi
    · intro i hi
      dsimp only [w]
      rw [Sequenceable.prefixSum_succ, neg_add_cancel_left]
      exact twoElemSteps_last hlam₁ hi
  have hlam₂_pos : 1 ≤ l₂ := Nat.pos_of_ne_zero hlam₂
  have hfinish : ∀ (s : G), (s = a₂ ∨ s = -a₂) →
      (∀ k : ℕ, 1 ≤ k → k ≤ t → k • s ≠ 0) →
      (∀ r c : ℕ, r ≤ t → 1 ≤ c → c ≤ t → r • a₁ + c • s ≠ 0) →
      ∃ w : Fin (l₁ + l₂ + 1) → G,
        IsTWeakMultisetRealization t
          (Multiset.replicate l₁ a₁ + Multiset.replicate l₂ a₂) w ∧
        (∀ i : Fin (l₁ + l₂), i.1 < t → -(w i.castSucc) + w i.succ = a₁) ∧
        (∀ i : Fin (l₁ + l₂), l₁ + l₂ - t ≤ i.1 → -(w i.castSucc) + w i.succ = a₁) ∧
        w 0 = 0 := by
    intro s hs hords hcross
    let a := twoElemSteps t l₁ l₂ a₁ s
    refine ⟨Sequenceable.prefixSum a,
      (isTWeakMultisetRealization_iff t _ _).mpr
        ⟨isMultisetRealization_twoElemSteps hlam₁ a₁ a₂ s hs,
         hasTWeakWalk_twoElemSteps hlam₁ hlam₂_pos hord₁ hords hcross⟩,
      fun i hi ↦ by
        rw [Sequenceable.prefixSum_succ, neg_add_cancel_left]
        exact twoElemSteps_first hi,
      fun i hi ↦ by
        rw [Sequenceable.prefixSum_succ, neg_add_cancel_left]
        exact twoElemSteps_last hlam₁ hi,
      Sequenceable.prefixSum_zero a⟩
  let G₁ : AddSubgroup G := AddSubgroup.zmultiples a₁
  let G₂ : AddSubgroup G := AddSubgroup.zmultiples a₂
  let G₃ : AddSubgroup G := G₁ ⊓ G₂
  by_cases hdisj : G₃ = ⊥
  · refine hfinish a₂ (Or.inl rfl) hord₂ fun r c _ hc1 hc2 hsum ↦ ?_
    have hc_eq : c • a₂ = -(r • a₁) := eq_neg_of_add_eq_zero_right hsum
    have hmem1 : c • a₂ ∈ G₁ := by
      rw [hc_eq]
      exact AddSubgroup.neg_mem G₁ (AddSubgroup.nsmul_mem_zmultiples a₁ r)
    have hmem2 : c • a₂ ∈ G₂ := AddSubgroup.nsmul_mem_zmultiples a₂ c
    have hmem3 : c • a₂ ∈ G₃ := ⟨hmem1, hmem2⟩
    rw [hdisj] at hmem3
    exact hord₂ c hc1 hc2 hmem3
  · have hG₃_ne1 : Nat.card G₃ ≠ 1 := by
      intro h1
      have hsub : Subsingleton G₃ := Finite.card_le_one_iff_subsingleton.mp h1.le
      apply hdisj
      rw [eq_bot_iff]
      intro x hx
      have : (⟨x, hx⟩ : G₃) = 0 := Subsingleton.elim _ _
      exact congrArg Subtype.val this
    let m := Nat.card G₃
    have hm_pos : 0 < m := Nat.card_pos
    have hm_gt : t * (2 * t + 1) < m := by
      have hp_prime : m.minFac.Prime := Nat.minFac_prime hG₃_ne1
      have hp_dvd_m : m.minFac ∣ m := Nat.minFac_dvd m
      have hm_dvd_G : m ∣ Nat.card G := AddSubgroup.card_addSubgroup_dvd_card G₃
      have hp_lt := hp m.minFac hp_prime (hp_dvd_m.trans hm_dvd_G)
      exact lt_of_lt_of_le hp_lt (Nat.minFac_le hm_pos)
    let v₁ := addOrderOf a₁
    let v₂ := addOrderOf a₂
    have hv₁_pos : 0 < v₁ := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a₁)
    have hv₂_pos : 0 < v₂ := addOrderOf_pos_iff.mpr (isOfFinAddOrder_of_finite a₂)
    have : NeZero v₁ := ⟨Nat.ne_of_gt hv₁_pos⟩
    have : NeZero v₂ := ⟨Nat.ne_of_gt hv₂_pos⟩
    have hm_dvd_v₁ : m ∣ v₁ := by
      dsimp only [v₁]
      rw [← natCard_zmultiples a₁]
      exact AddSubgroup.card_dvd_of_le inf_le_left
    have hm_dvd_v₂ : m ∣ v₂ := by
      dsimp only [v₂]
      rw [← natCard_zmultiples a₂]
      exact AddSubgroup.card_dvd_of_le inf_le_right
    let d := v₁ / m
    let e := v₂ / m
    have hdm : d * m = v₁ := Nat.div_mul_cancel hm_dvd_v₁
    have hem : e * m = v₂ := Nat.div_mul_cancel hm_dvd_v₂
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hdm; omega
    have he_pos : 0 < e := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hem; omega
    have hd_dvd : d ∣ v₁ := ⟨m, hdm.symm⟩
    have hbound : d * t * (2 * t + 1) ≤ v₁ := by
      calc d * t * (2 * t + 1) = d * (t * (2 * t + 1)) := by ring
        _ ≤ d * m := Nat.mul_le_mul_left d hm_gt.le
        _ = v₁ := hdm
    let e₁ : ZMod v₁ ≃+ G₁ := zmodEquivZmultiples a₁
    let e₂ : ZMod v₂ ≃+ G₂ := zmodEquivZmultiples a₂
    let H₁ : AddSubgroup (ZMod v₁) := G₃.comap (G₁.subtype.comp e₁.toAddMonoidHom)
    let H₂ : AddSubgroup (ZMod v₂) := G₃.comap (G₂.subtype.comp e₂.toAddMonoidHom)
    have hequiv₁ : H₁ ≃ G₃ :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e₁ x, hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e₁.symm ⟨y, hy.1⟩, by simpa [H₁] using hy⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by simp) }
    have hequiv₂ : H₂ ≃ G₃ :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨e₂ x, hx⟩
        invFun := fun ⟨y, hy⟩ ↦ ⟨e₂.symm ⟨y, hy.2⟩, by simpa [H₂] using hy⟩
        left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by simp)
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (by simp) }
    have hH₁_eq : H₁ = AddSubgroup.zmultiples (d : ZMod v₁) :=
      zmod_addSubgroup_eq_zmultiples hv₁_pos hm_pos hdm H₁ (Nat.card_congr hequiv₁)
    have hH₂_eq : H₂ = AddSubgroup.zmultiples (e : ZMod v₂) :=
      zmod_addSubgroup_eq_zmultiples hv₂_pos hm_pos hem H₂ (Nat.card_congr hequiv₂)
    have hea₂_mem_G₃ : e • a₂ ∈ G₃ := by
      have heH₂ : (e : ZMod v₂) ∈ H₂ := by
        rw [hH₂_eq]
        exact AddSubgroup.mem_zmultiples (e : ZMod v₂)
      change (e₂ (e : ZMod v₂) : G) ∈ G₃ at heH₂
      rwa [zmodEquivZmultiples_natCast a₂ e] at heH₂
    have hea₂_mem_G₁ : e • a₂ ∈ G₁ := hea₂_mem_G₃.1
    let g : ZMod v₁ := e₁.symm ⟨e • a₂, hea₂_mem_G₁⟩
    have hg_zmult : AddSubgroup.zmultiples g = AddSubgroup.zmultiples (d : ZMod v₁) := by
      rw [← hH₁_eq]
      apply le_antisymm
      · rw [AddSubgroup.zmultiples_le]
        change (e₁ g : G) ∈ G₃
        have : (e₁ g : G) = e • a₂ := by simp [g]
        rwa [this]
      · intro x hx
        have hxG₃ : (e₁ x : G) ∈ G₃ := hx
        have hxG₂ : (e₁ x : G) ∈ G₂ := hxG₃.2
        have hxH₂ : e₂.symm ⟨(e₁ x : G), hxG₂⟩ ∈ H₂ := by
          change (e₂ (e₂.symm ⟨(e₁ x : G), hxG₂⟩) : G) ∈ G₃
          simpa using hxG₃
        rw [hH₂_eq] at hxH₂
        rcases AddSubgroup.mem_zmultiples_iff.mp hxH₂ with ⟨r, hr⟩
        have hval : (e₁ x : G) = r • (e • a₂) := by
          have hr' := congrArg (fun z : ZMod v₂ ↦ (e₂ z : G)) hr
          simp only [AddEquiv.apply_symm_apply] at hr'
          have hmap : (e₂ (r • (e : ZMod v₂)) : G) = r • (e • a₂) := by
            rw [map_zsmul]
            change r • (e₂ (e : ZMod v₂) : G) = r • (e • a₂)
            rw [zmodEquivZmultiples_natCast a₂ e]
          exact hr'.symm.trans hmap
        have hx_eq : x = r • g := by
          apply e₁.injective
          apply Subtype.ext
          rw [map_zsmul]
          change (e₁ x : G) = r • (e₁ g : G)
          rw [hval]
          simp [g]
        exact hx_eq ▸ AddSubgroup.zsmul_mem_zmultiples g r
    obtain ⟨u, hu⟩ := exists_unit_mul_eq_of_zmultiples_eq hd_pos hm_pos hdm hg_zmult
    have hdiv_e : ∀ (c r : ℕ), 1 ≤ c → c ≤ t → (c • a₂ = r • a₁ ∨ c • a₂ = -(r • a₁)) →
        e ∣ c := by
      intro c r _ _ hcr
      have hcG₁ : c • a₂ ∈ G₁ := by
        rcases hcr with hpos | hneg
        · rw [hpos]; exact AddSubgroup.nsmul_mem_zmultiples a₁ r
        · rw [hneg]; exact AddSubgroup.neg_mem G₁ (AddSubgroup.nsmul_mem_zmultiples a₁ r)
      have hcG₃ : c • a₂ ∈ G₃ := ⟨hcG₁, AddSubgroup.nsmul_mem_zmultiples a₂ c⟩
      have hcH₂ : (c : ZMod v₂) ∈ H₂ := by
        change (e₂ (c : ZMod v₂) : G) ∈ G₃
        rw [zmodEquivZmultiples_natCast a₂ c]
        exact hcG₃
      rw [hH₂_eq] at hcH₂
      rcases AddSubgroup.mem_zmultiples_iff.mp hcH₂ with ⟨z, hz⟩
      have hzero : (((c : ℤ) - z * (e : ℤ) : ℤ) : ZMod v₂) = 0 := by
        push_cast
        rw [← zsmul_eq_mul, hz, sub_self]
      have hdvd_v₂ : (v₂ : ℤ) ∣ (c : ℤ) - z * (e : ℤ) :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ v₂).mp hzero
      have hdvd_ez : (e : ℤ) ∣ (c : ℤ) := by
        have hev : (e : ℤ) ∣ (v₂ : ℤ) := ⟨m, by exact_mod_cast hem.symm⟩
        have hesub := hev.trans hdvd_v₂
        have hadd : (e : ℤ) ∣ (c : ℤ) - z * (e : ℤ) + z * (e : ℤ) :=
          dvd_add hesub (dvd_mul_left (e : ℤ) z)
        simpa [sub_add_cancel] using hadd
      exact Int.ofNat_dvd.mp hdvd_ez
    have hphi_nsmul : ∀ k : ℕ,
        (u : ZMod v₁) * (e₁.symm ⟨k • a₁, AddSubgroup.nsmul_mem_zmultiples a₁ k⟩) =
          k • (u : ZMod v₁) := by
      intro k
      rw [zmodEquivZmultiples_symm_nsmul, nsmul_eq_mul, mul_comm]
    rcases lem_walk1 u.isUnit hd_dvd hbound with hmiss_pos | hmiss_neg
    · refine hfinish (-a₂) (Or.inr rfl) hord₂_neg fun r c hr hc1 hc2 hsum ↦ ?_
      have hc_eq : c • a₂ = r • a₁ := by
        rw [nsmul_neg_eq] at hsum
        exact neg_inj.mp (eq_neg_of_add_eq_zero_right hsum)
      obtain ⟨q, hq⟩ := hdiv_e c r hc1 hc2 (Or.inl hc_eq)
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq; omega
      have hq2 : q ≤ t := by nlinarith
      have hq_eq : q • (e • a₂) = r • a₁ := by
        rw [← mul_nsmul', mul_comm q e, ← hq, hc_eq]
      have hqg : q • g = e₁.symm ⟨r • a₁, AddSubgroup.nsmul_mem_zmultiples a₁ r⟩ := by
        apply e₁.injective
        apply Subtype.ext
        rw [map_nsmul]
        simpa [g] using hq_eq
      have hmul_eq : r • (u : ZMod v₁) = ((q * d : ℕ) : ZMod v₁) := by
        rw [← hphi_nsmul r, ← hqg, nsmul_eq_mul, mul_left_comm, hu, ← nsmul_eq_mul,
          nsmul_eq_mul, Nat.cast_mul, mul_comm]
      exact hmiss_pos ⟨r, by omega⟩ (q * d) (Nat.mul_pos hq1 hd_pos) (by nlinarith) hmul_eq
    · refine hfinish a₂ (Or.inl rfl) hord₂ fun r c hr hc1 hc2 hsum ↦ ?_
      have hc_eq : c • a₂ = -(r • a₁) := eq_neg_of_add_eq_zero_right hsum
      obtain ⟨q, hq⟩ := hdiv_e c r hc1 hc2 (Or.inr hc_eq)
      have hq1 : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hq; omega
      have hq2 : q ≤ t := by nlinarith
      have hq_eq : q • (e • a₂) = -(r • a₁) := by
        rw [← mul_nsmul', mul_comm q e, ← hq, hc_eq]
      have hqg : q • g = -(e₁.symm ⟨r • a₁, AddSubgroup.nsmul_mem_zmultiples a₁ r⟩) := by
        apply e₁.injective
        apply Subtype.ext
        simp only [g, map_nsmul, map_neg, AddSubgroup.coe_neg, AddEquiv.apply_symm_apply]
        exact hq_eq
      have hmul_eq : r • (u : ZMod v₁) = -((q * d : ℕ) : ZMod v₁) := by
        have h1 : (u : ZMod v₁) * (q • g) = ((q * d : ℕ) : ZMod v₁) := by
          rw [nsmul_eq_mul, mul_left_comm, hu, ← nsmul_eq_mul, nsmul_eq_mul,
            Nat.cast_mul, mul_comm]
        rw [hqg, mul_neg, hphi_nsmul r] at h1
        exact neg_eq_iff_eq_neg.mp h1
      exact hmiss_neg ⟨r, by omega⟩ (q * d) (Nat.mul_pos hq1 hd_pos) (by nlinarith) hmul_eq

/-- Let `M = replicate l₁ a₁ + replicate l₂ a₂` be a multiset of nonzero elements of a finite
group `G` (not necessarily abelian) with `2 * t ≤ l₁` and every prime divisor of `Nat.card G`
greater than `t * (2 * t + 1)`. Then `M` admits a $t$-weak multiset realization `w` whose first
`t` steps and last `t` steps are all equal to `a₁`. -/
theorem prop_walk2 {G : Type*} [AddGroup G] [Finite G] {t l₁ l₂ : ℕ} {a₁ a₂ : G}
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hlam₁ : 2 * t ≤ l₁)
    (hp : ∀ p : ℕ, p.Prime → p ∣ Nat.card G → t * (2 * t + 1) < p) :
    ∃ w : Fin (l₁ + l₂ + 1) → G,
      IsTWeakMultisetRealization t
        (Multiset.replicate l₁ a₁ + Multiset.replicate l₂ a₂) w ∧
      (∀ i : Fin (l₁ + l₂), i.1 < t → -(w i.castSucc) + w i.succ = a₁) ∧
      (∀ i : Fin (l₁ + l₂), l₁ + l₂ - t ≤ i.1 → -(w i.castSucc) + w i.succ = a₁) :=
  let ⟨w, hreal, hfirst, hlast, _⟩ := prop_walk2_zero ha₁ ha₂ hlam₁ hp
  ⟨w, hreal, hfirst, hlast⟩

end WalkTwo

end Papers.arxiv_2403_06781
