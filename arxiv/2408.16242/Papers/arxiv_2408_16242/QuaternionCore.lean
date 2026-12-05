module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshiyuki Abe, "Harada's conjecture II and
   Gramian determinants", arXiv:2408.16242 (v1), https://arxiv.org/abs/2408.16242. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2408_16242.CentralBasis
public import Papers.arxiv_2408_16242.CentralInvariance
public import Papers.arxiv_2408_16242.GramianCriterion

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Generalized Quaternion Groups: Center, Stabilizers, and Faithful Gramian Invariants

This module formalizes the core Section 4.3 calculations for the generalized quaternion groups
$Q_{4n} = \mathrm{QuaternionGroup}\; n$ ($n \ge 2$) of order $4n$: center and commutator orders
$|Z(Q_{4n})| = 2$ and $|[Q_{4n}, Q_{4n}]| = n$, orbit stabilizer counts $|I(Q_{4n} : Z)_Z|$ and
scaling factors $\kappa_Z(Q_{4n})$, and exact evaluations of $\gamma_\phi(Q_{4n})$,
$c_\phi(Q_{4n})$, and $\mu_\phi(Q_{4n})$ for the nontrivial central character $\phi \ne 1$ in both
the odd-$n$ and even-$n$ cases (using only standard Lean axioms).

## Main declarations

* `natCard_center_quaternionGroup`, `natCard_commutator_quaternionGroup`: orders of $Z(Q_{4n})$
  and $[Q_{4n}, Q_{4n}]$.
* `orbitIndexCard_center_quaternionGroup_of_odd`, `kappa_center_quaternionGroup_of_odd`,
  `cPhi_quaternionGroup_of_odd`, `gammaPhi_quaternionGroup_of_odd`, `muPhi_quaternionGroup_of_odd`.
* `orbitIndexCard_center_quaternionGroup_of_even`, `kappa_center_quaternionGroup_of_even`,
  `cPhi_quaternionGroup_of_even`, `gammaPhi_quaternionGroup_of_even`,
  `muPhi_quaternionGroup_of_even`.

## Source correspondence

* `main.tex` (`arXiv:2408.16242v1`):
  Section 4.3 (lines 1550–1639), core calculations for Proposition `\label{prop4-34}`.
-/

public section

namespace Papers.arxiv_2408_16242

open scoped BigOperators Matrix

/-! ### 1. Center and commutator cardinalities of `QuaternionGroup n` -/

section CenterAndCommutator

/-- The center of `QuaternionGroup n` ($n \ge 2$) has order `2`. -/
theorem natCard_center_quaternionGroup {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (Subgroup.center (QuaternionGroup n)) = 2 :=
  QuaternionGroup.natCard_center hn

/-- The commutator subgroup of `QuaternionGroup n` ($n \ge 2$) has order `n`. -/
theorem natCard_commutator_quaternionGroup {n : ℕ} (hn : 2 ≤ n) :
    Nat.card (commutator (QuaternionGroup n)) = n := by
  have : NeZero n := ⟨by omega⟩
  have : NeZero (2 * n) := ⟨by omega⟩
  rw [QuaternionGroup.commutator_eq_zpowers_a_two, Nat.card_zpowers, QuaternionGroup.orderOf_a]
  have hval : ((2 : ZMod (2 * n))).val = 2 := by
    simpa using ZMod.val_natCast_of_lt (by omega : 2 < 2 * n)
  rw [hval, Nat.gcd_eq_right (dvd_mul_right 2 n), Nat.mul_div_cancel_left n (by omega)]

end CenterAndCommutator

/-! ### 2. Shared helpers for `QuaternionGroup n` and `e_φ [K]` -/

section QuaternionHelpers

private abbrev qSubZ (n : ℕ) := Subgroup.center (QuaternionGroup n)
private abbrev qLeZ (n : ℕ) : qSubZ n ≤ Subgroup.center (QuaternionGroup n) := le_refl _
private abbrev qMap (n : ℕ) := ConjClasses.map (QuotientGroup.mk' (qSubZ n))
private noncomputable abbrev qCenter (n : ℕ) :=
  Subalgebra.center ℂ (MonoidAlgebra ℂ (QuaternionGroup n))
private noncomputable def qTr {n : ℕ} (x : qCenter n) : ℂ :=
  LinearMap.trace ℂ (qCenter n) (Algebra.lmul ℂ (qCenter n) x)
private theorem qCenter_mul_comm {n : ℕ} (x y : qCenter n) : x * y = y * x := mul_comm x y
private theorem qTr_eq_traceForm {n : ℕ} (u v : qCenter n) :
    traceForm (centerConj (QuaternionGroup n)) u v =
      qTr (centerConj (QuaternionGroup n) u * v) := traceForm_def _ u v
private theorem qTr_zero {n : ℕ} : qTr (0 : qCenter n) = 0 := by rw [qTr, map_zero, map_zero]
private theorem qTr_add {n : ℕ} (x y : qCenter n) : qTr (x + y) = qTr x + qTr y := by
  rw [qTr, qTr, qTr, map_add, map_add]
private theorem qTr_neg {n : ℕ} (x : qCenter n) : qTr (-x) = -qTr x := by
  rw [qTr, qTr, map_neg, map_neg]
private theorem qTr_neg_mul {n : ℕ} (x y : qCenter n) : qTr (-x * y) = -qTr (x * y) := by
  rw [show -x * y = -(x * y) from neg_mul x y, qTr_neg]
private theorem qTr_smul {n : ℕ} (c : ℂ) (x : qCenter n) : qTr (c • x) = c * qTr x := by
  rw [qTr, qTr, map_smul, map_smul, smul_eq_mul]
private theorem qTr_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → qCenter n) :
    qTr (∑ i ∈ s, f i) = ∑ i ∈ s, qTr (f i) := by rw [qTr, map_sum, map_sum]; rfl
private theorem fin_sum_const_of_ne {k : ℕ} {α : Type*} [AddCommMonoid α] (z : Fin k)
    (f : Fin k → α) (c : α) (hf : ∀ i : Fin k, i ≠ z → f i = c) :
    ∑ i : Fin k, f i = f z + (k - 1) • c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
    Finset.sum_congr rfl fun i hi ↦ hf i (Finset.mem_erase.mp hi).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
private theorem fin_prod_const_of_ne {k : ℕ} {α : Type*} [CommMonoid α] (z : Fin k)
    (f : Fin k → α) (c : α) (hf : ∀ i : Fin k, i ≠ z → f i = c) :
    ∏ i : Fin k, f i = f z * c ^ (k - 1) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ z),
    Finset.prod_congr rfl fun i hi ↦ hf i (Finset.mem_erase.mp hi).1, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ, Fintype.card_fin]
private theorem zmod_natCast_eq_imp {M u v : ℕ} (hu : u < M) (hv : v < M)
    (h : (u : ZMod M) = v) : u = v := by
  have : NeZero M := ⟨by omega⟩
  have hval := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at hval
private theorem zmod_natCast_eq_neg_imp {M u v : ℕ} (huv : u + v < M)
    (h : (u : ZMod M) = -(v : ZMod M)) : u = 0 ∧ v = 0 := by
  have : NeZero M := ⟨by omega⟩
  have hv := congrArg ZMod.val (show ((u + v : ℕ) : ZMod M) = 0 by
    rw [Nat.cast_add]; linear_combination h)
  rw [ZMod.val_natCast_of_lt huv, ZMod.val_zero] at hv; omega
private theorem zmod_eq_neg_of_add {M u : ℕ} [NeZero M] {x : ZMod M} (h : u + x.val = M) :
    x = -(u : ZMod M) := eq_neg_of_add_eq_zero_right <| by
  conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [← Nat.cast_add, h, ZMod.natCast_self]
private theorem zmod_natCast_eq_neg_of_add {M u v : ℕ} (h : u + v = M) :
    (u : ZMod M) = -(v : ZMod M) :=
  eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, h, ZMod.natCast_self])
private theorem natCast_n_add_self (n : ℕ) : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
private theorem neg_natCast_n (n : ℕ) : -(n : ZMod (2 * n)) = (n : ZMod (2 * n)) :=
  neg_eq_iff_add_eq_zero.mpr (natCast_n_add_self n)
private def parityZMod (n : ℕ) : ZMod (2 * n) →+* ZMod 2 :=
  ZMod.castHom (dvd_mul_right 2 n) (ZMod 2)
private theorem parityZMod_natCast (n k : ℕ) :
    parityZMod n (k : ZMod (2 * n)) = (k : ZMod 2) := map_natCast (parityZMod n) k
private theorem parityZMod_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (x : ZMod (2 * n)) :
    parityZMod n x = 0 ↔ 2 ∣ x.val := by
  have : NeZero (2 * n) := ⟨by omega⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]; rw [parityZMod_natCast, ZMod.natCast_eq_zero_iff]
private theorem zmod2_neg_self (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
private theorem zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl
private theorem zmod2_natCast_odd {n : ℕ} (hodd : Odd n) : (n : ZMod 2) = 1 := by
  obtain ⟨k, rfl⟩ := hodd; push_cast; simp [zmod2_two_eq_zero]
private theorem zmod2_natCast_even {n : ℕ} (heven : Even n) : (n : ZMod 2) = 0 := by
  obtain ⟨k, rfl⟩ := heven; rw [← two_mul]; push_cast; simp [zmod2_two_eq_zero]
private theorem parityZMod_two_mul (n t : ℕ) :
    parityZMod n ((2 * t : ℕ) : ZMod (2 * n)) = 0 := by
  rw [parityZMod_natCast, Nat.cast_mul, Nat.cast_ofNat, zmod2_two_eq_zero, zero_mul]
private def doubleZMod (n : ℕ) (hn : 2 ≤ n) : ZMod n →+ ZMod (2 * n) where
  toFun k := ((2 * k.val : ℕ) : ZMod (2 * n))
  map_zero' := by have : NeZero n := ⟨by omega⟩; simp
  map_add' k l := by
    have : NeZero n := ⟨by omega⟩
    rw [ZMod.val_add, ← Nat.mul_mod_mul_left, ZMod.natCast_mod, mul_add, Nat.cast_add]
private theorem doubleZMod_natCast {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    doubleZMod n hn (k : ZMod n) = ((2 * k : ℕ) : ZMod (2 * n)) := by
  have : NeZero n := ⟨by omega⟩
  change ((2 * (k : ZMod n).val : ℕ) : ZMod (2 * n)) = _
  rw [ZMod.val_natCast, ← Nat.mul_mod_mul_left, ZMod.natCast_mod]
private theorem doubleZMod_injective {n : ℕ} (hn : 2 ≤ n) :
    Function.Injective (doubleZMod n hn) := fun k l h ↦ by
  have : NeZero n := ⟨by omega⟩
  exact ZMod.val_injective n (by
    have := zmod_natCast_eq_imp (by have := k.val_lt; omega) (by have := l.val_lt; omega) h; omega)
private theorem parityZMod_doubleZMod {n : ℕ} (hn : 2 ≤ n) (k : ZMod n) :
    parityZMod n (doubleZMod n hn k) = 0 := parityZMod_two_mul n k.val
private theorem exists_doubleZMod_of_parity_eq_zero {n : ℕ} (hn : 2 ≤ n) {x : ZMod (2 * n)}
    (hx : parityZMod n x = 0) : ∃ k : ZMod n, doubleZMod n hn k = x := by
  have : NeZero (2 * n) := ⟨by omega⟩
  obtain ⟨t, ht⟩ := (parityZMod_eq_zero_iff hn x).mp hx
  exact ⟨(t : ZMod n), by rw [doubleZMod_natCast, ← ht, ZMod.natCast_zmod_val]⟩
private theorem a_eq_neg_iff {n : ℕ} (hn : 2 ≤ n) (i : ZMod (2 * n)) :
    i = -i ↔ i = 0 ∨ i = (n : ZMod (2 * n)) := by
  have : NeZero (2 * n) := ⟨by omega⟩
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (by rintro rfl; simp)
    (by rintro rfl; exact (neg_natCast_n n).symm)⟩
  obtain ⟨q, hq⟩ := (Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp (show ((2 * i.val : ℕ) : ZMod (2 * n)) = 0 by
      have : i + i = 0 := by linear_combination h
      simpa [Nat.cast_mul, two_mul, ZMod.natCast_zmod_val] using this))
  have hqlt : q < 2 := by have := i.val_lt; nlinarith
  rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> [left; right] <;>
    · rw [← ZMod.natCast_zmod_val i, hq]; simp
private theorem zmod_natCast_ne_zero_and_n {n k : ℕ} (hn : 2 ≤ n) (hk0 : 0 < k) (hkn : k < 2 * n)
    (hne : k ≠ n) : (k : ZMod (2 * n)) ≠ 0 ∧ (k : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) :=
  ⟨fun h ↦ by have := zmod_natCast_eq_imp hkn (by omega : 0 < 2 * n) (by simpa using h); omega,
   fun h ↦ by have := zmod_natCast_eq_imp hkn (by omega : n < 2 * n) h; omega⟩
private theorem zmod_sub_natCast {M u v : ℕ} (h : v ≤ u) :
    (u : ZMod M) - (v : ZMod M) = ((u - v : ℕ) : ZMod M) := (Nat.cast_sub h).symm
private theorem zmod_sub_ne_zero_and_n {n u v : ℕ} (hn : 2 ≤ n) (hu : u < n) (hv : v < n)
    (huv : u ≠ v) :
    (u : ZMod (2 * n)) - (v : ZMod (2 * n)) ≠ 0 ∧
      (u : ZMod (2 * n)) - (v : ZMod (2 * n)) ≠ (n : ZMod (2 * n)) := by
  by_cases hlt : u < v
  · have ⟨h0, hnn⟩ := zmod_natCast_ne_zero_and_n hn (k := v - u) (by omega) (by omega) (by omega)
    rw [show (u : ZMod (2 * n)) - (v : _) = -((v - u : ℕ) : _) by
      rw [← zmod_sub_natCast (by omega)]; ring]
    exact ⟨neg_ne_zero.mpr h0, fun h ↦ hnn (by rw [← neg_natCast_n n, neg_inj] at h; exact h)⟩
  · rw [zmod_sub_natCast (by omega)]
    exact zmod_natCast_ne_zero_and_n hn (k := u - v) (by omega) (by omega) (by omega)

open QuaternionGroup (a xa a_mul_a a_mul_xa xa_mul_a xa_mul_xa a_zero)

private theorem inv_a (n : ℕ) (i : ZMod (2 * n)) : (a i)⁻¹ = a (-i) :=
  inv_eq_of_mul_eq_one_right <| by rw [a_mul_a, add_neg_cancel, a_zero]
private theorem inv_xa (n : ℕ) (i : ZMod (2 * n)) : (xa i)⁻¹ = xa (i + (n : ZMod (2 * n))) :=
  inv_eq_of_mul_eq_one_right <| by
    rw [xa_mul_xa, show (n : ZMod (2 * n)) + (i + (n : ZMod (2 * n))) - i = 0 by
      linear_combination natCast_n_add_self n, a_zero]
private def zGen (n : ℕ) (hn : 2 ≤ n) : qSubZ n :=
  ⟨a (n : ZMod (2 * n)), by
    rw [qSubZ, QuaternionGroup.center_eq_zpowers_a hn]; exact Subgroup.mem_zpowers _⟩
private theorem zGen_sq {n : ℕ} (hn : 2 ≤ n) : zGen n hn ^ 2 = 1 := Subtype.ext <| by
  change a (n : ZMod (2 * n)) ^ 2 = 1; rw [sq, a_mul_a, natCast_n_add_self, a_zero]
private theorem center_ne_bot {n : ℕ} (hn : 2 ≤ n) : qSubZ n ≠ ⊥ := fun h ↦ by
  have hcard := congrArg (fun S : Subgroup (QuaternionGroup n) ↦ Nat.card S) h
  rw [natCard_center_quaternionGroup hn, Subgroup.card_bot] at hcard; omega
private theorem mem_center_quaternionGroup_iff {n : ℕ} (hn : 2 ≤ n) {g : QuaternionGroup n} :
    g ∈ qSubZ n ↔ g = 1 ∨ g = a (n : ZMod (2 * n)) := by
  dsimp only [qSubZ]; rw [QuaternionGroup.center_eq_zpowers_a hn, Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (by rintro rfl; exact ⟨0, zpow_zero _⟩)
    (by rintro rfl; exact ⟨1, zpow_one _⟩)⟩
  subst hk
  have ha2 : (a (n : ZMod (2 * n))) ^ (2 : ℤ) = 1 := by
    rw [zpow_two, a_mul_a, natCast_n_add_self, a_zero]
  rw [show (a (n : ZMod (2 * n))) ^ k = (a (n : ZMod (2 * n))) ^ (k % 2) by
    conv_lhs => rw [← Int.mul_ediv_add_emod k 2]
    rw [zpow_add, zpow_mul, ha2, one_zpow, one_mul]]
  rcases Int.emod_two_eq_zero_or_one k with h | h <;> [left; right] <;> simp [h]
private theorem phi_zGen_eq_neg_one {n : ℕ} (hn : 2 ≤ n) (φ : qSubZ n →* ℂˣ) (hφ : φ ≠ 1) :
    (φ (zGen n hn) : ℂ) = -1 := by
  have hsq : (φ (zGen n hn) : ℂ) ^ 2 = 1 := by
    simpa [map_pow, Units.val_pow_eq_pow_val] using
      congrArg (fun x : ℂˣ ↦ (x : ℂ)) (congrArg φ (zGen_sq hn))
  refine (sq_eq_one_iff.mp hsq).resolve_left fun h1 ↦ hφ ?_
  ext z; rcases (mem_center_quaternionGroup_iff hn).mp z.2 with hz | hz
  · rw [show z = 1 from Subtype.ext hz, map_one, MonoidHom.one_apply]
  · rw [show z = zGen n hn from Subtype.ext hz, MonoidHom.one_apply]; simpa using h1
private theorem centralKer_quaternionGroup_eq_bot {n : ℕ} (hn : 2 ≤ n) (φ : qSubZ n →* ℂˣ)
    (hφ : φ ≠ 1) : centralKer (qLeZ n) φ = ⊥ := by
  ext g; rw [mem_centralKer_iff, Subgroup.mem_bot]
  refine ⟨fun ⟨hg, h1⟩ ↦ (mem_center_quaternionGroup_iff hn).mp hg |>.elim id fun h ↦ by
    subst h; have hval : (φ (zGen n hn) : ℂ) = 1 := congrArg Units.val h1
    rw [phi_zGen_eq_neg_one hn φ hφ] at hval; norm_num at hval,
    fun h ↦ by subst h; exact ⟨(qSubZ n).one_mem, map_one φ⟩⟩
private theorem isConj_a_iff {n : ℕ} (i : ZMod (2 * n)) (g : QuaternionGroup n) :
    IsConj (a i) g ↔ g = a i ∨ g = a (-i) := by
  rw [isConj_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨1, by simp [h]⟩) fun h ↦ ⟨xa 0, by
    rw [h, inv_xa, xa_mul_a, xa_mul_xa]; congr 1; linear_combination natCast_n_add_self n⟩⟩
  subst hu; cases u with
  | a k => left; rw [inv_a, a_mul_a, a_mul_a]; congr 1; ring
  | xa k =>
    right; rw [inv_xa, xa_mul_a, xa_mul_xa]; congr 1; linear_combination natCast_n_add_self n
private theorem isConj_xa_iff {n : ℕ} (hn : 2 ≤ n) (i : ZMod (2 * n)) (g : QuaternionGroup n) :
    IsConj (xa i) g ↔
      ∃ j : ZMod (2 * n), g = xa j ∧ parityZMod n i = parityZMod n j := by
  rw [isConj_iff]; constructor
  · rintro ⟨u, rfl⟩; cases u with
    | a k =>
      refine ⟨i - 2 * k, by rw [inv_a, a_mul_xa, xa_mul_a]; congr 1; ring,
        by rw [map_sub, map_mul, map_ofNat, zmod2_two_eq_zero, zero_mul, sub_zero]⟩
    | xa k =>
      refine ⟨2 * k - i, by rw [inv_xa, xa_mul_xa, a_mul_xa]; congr 1; ring,
        by rw [map_sub, map_mul, map_ofNat, zmod2_two_eq_zero, zero_mul, zero_sub, zmod2_neg_self]⟩
  · rintro ⟨j, rfl, hp⟩
    obtain ⟨k, hk⟩ := exists_doubleZMod_of_parity_eq_zero hn
      (show parityZMod n (i - j) = 0 by rw [map_sub, hp, sub_self])
    refine ⟨a (k.val : ZMod (2 * n)), ?_⟩
    rw [inv_a, a_mul_xa, xa_mul_a]; congr 1
    change ((2 * k.val : ℕ) : ZMod (2 * n)) = i - j at hk
    rw [Nat.cast_mul, Nat.cast_ofNat] at hk; linear_combination -hk
private theorem quot_mk_eq_iff {n : ℕ} (hn : 2 ≤ n) (g₁ g₂ : QuaternionGroup n) :
    qMap n (ConjClasses.mk g₁) = qMap n (ConjClasses.mk g₂) ↔
      IsConj g₁ g₂ ∨ IsConj (a (n : ZMod (2 * n)) * g₁) g₂ := by
  rw [map_mk_eq_iff_exists_zMulClass (qLeZ n)]
  refine ⟨fun ⟨z, hz⟩ ↦ ?_, fun h ↦ h.elim
    (fun h ↦ ⟨1, by rw [zMulClass_one, ConjClasses.mk_eq_mk_iff_isConj]; exact h⟩)
    (fun h ↦ ⟨zGen n hn, by rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]; exact h⟩)⟩
  rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj] at hz
  rcases (mem_center_quaternionGroup_iff hn).mp z.2 with h | h <;> [left; right] <;>
    simpa [h] using hz
private theorem quot_mk_a_eq_a_iff {n : ℕ} (hn : 2 ≤ n) (i j : ZMod (2 * n)) :
    qMap n (ConjClasses.mk (a i)) = qMap n (ConjClasses.mk (a j)) ↔
      j = i ∨ j = -i ∨ j = (n : ZMod (2 * n)) + i ∨ j = -((n : ZMod (2 * n)) + i) := by
  rw [quot_mk_eq_iff hn, QuaternionGroup.a_mul_a, isConj_a_iff, isConj_a_iff]
  simp only [QuaternionGroup.a.injEq]; tauto
private theorem quot_mk_a_ne_xa {n : ℕ} (hn : 2 ≤ n) (i j : ZMod (2 * n)) :
    qMap n (ConjClasses.mk (a i)) ≠ qMap n (ConjClasses.mk (xa j)) := fun h ↦ by
  rw [quot_mk_eq_iff hn, QuaternionGroup.a_mul_a, isConj_a_iff, isConj_a_iff] at h
  rcases h with (h | h) | (h | h) <;> cases h
private theorem quot_mk_xa_eq_xa_iff {n : ℕ} (hn : 2 ≤ n) (i j : ZMod (2 * n)) :
    qMap n (ConjClasses.mk (xa i)) = qMap n (ConjClasses.mk (xa j)) ↔
      parityZMod n i = parityZMod n j ∨
        parityZMod n (i - (n : ZMod (2 * n))) = parityZMod n j := by
  rw [quot_mk_eq_iff hn, QuaternionGroup.a_mul_xa, isConj_xa_iff hn, isConj_xa_iff hn]
  simp only [QuaternionGroup.xa.injEq, exists_eq_left']
private theorem mk_a_inv (n : ℕ) (i : ZMod (2 * n)) :
    (ConjClasses.mk (a i))⁻¹ = ConjClasses.mk (a i) := by
  rw [ConjClasses.inv_mk, inv_a, ConjClasses.mk_eq_mk_iff_isConj, isConj_a_iff]; right; simp
private theorem mk_a_neg (n : ℕ) (i : ZMod (2 * n)) :
    ConjClasses.mk (a (-i)) = ConjClasses.mk (a i) := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_a_iff]; right; simp
private theorem cPhi_factor_bot {n : ℕ} (hn : 2 ≤ n)
    {q : ConjClasses (QuaternionGroup n ⧸ qSubZ n)} (hq : orbitAnnZ (qLeZ n) q = ⊥) :
    orbitCentralizerCard (qLeZ n) q / (Nat.card (qSubZ n) / Nat.card (orbitAnnZ (qLeZ n) q)) =
      orbitCentralizerCard (qLeZ n) q / 2 := by
  rw [hq, Subgroup.card_bot, natCard_center_quaternionGroup hn, Nat.div_one]
private theorem orbitCentralizerCard_a_zero (n : ℕ) :
    orbitCentralizerCard (qLeZ n) (qMap n (ConjClasses.mk (a (0 : ZMod (2 * n))))) = 4 * n := by
  rw [orbitCentralizerCard_map_mk, QuaternionGroup.nat_card,
    show (ConjClasses.mk (a (0 : ZMod (2 * n)))).carrier = {a 0} by
      ext g; rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_a_iff, neg_zero, or_self, Set.mem_singleton_iff],
    Nat.card_coe_set_eq, Set.ncard_singleton, Nat.div_one]
private theorem orbitCentralizerCard_a_of_ne {n : ℕ} (hn : 2 ≤ n) {i : ZMod (2 * n)}
    (hi0 : i ≠ 0) (hin : i ≠ (n : ZMod (2 * n))) :
    orbitCentralizerCard (qLeZ n) (qMap n (ConjClasses.mk (a i))) = 2 * n := by
  have hne : a i ≠ a (-i) := fun h ↦
    ((a_eq_neg_iff hn i).mp (QuaternionGroup.a.inj h)).elim hi0 hin
  rw [orbitCentralizerCard_map_mk, QuaternionGroup.nat_card,
    show (ConjClasses.mk (a i)).carrier = {a i, a (-i)} by
      ext g; rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_a_iff, Set.mem_insert_iff, Set.mem_singleton_iff],
    Nat.card_coe_set_eq, Set.ncard_pair hne]; omega
private theorem orbitCentralizerCard_xa_zero {n : ℕ} (hn : 2 ≤ n) :
    orbitCentralizerCard (qLeZ n) (qMap n (ConjClasses.mk (xa (0 : ZMod (2 * n))))) = 4 := by
  have : NeZero n := ⟨by omega⟩
  rw [orbitCentralizerCard_map_mk, QuaternionGroup.nat_card,
    show (ConjClasses.mk (xa (0 : ZMod (2 * n)))).carrier =
        Set.range (fun k : ZMod n ↦ xa (doubleZMod n hn k)) by
      ext g; rw [ConjClasses.mem_carrier_iff_mk_eq, eq_comm, ConjClasses.mk_eq_mk_iff_isConj,
        isConj_xa_iff hn, Set.mem_range]
      exact ⟨fun ⟨j, hj, hp⟩ ↦ by
        obtain ⟨k, hk⟩ := exists_doubleZMod_of_parity_eq_zero hn (by rw [← hp, map_zero])
        exact ⟨k, by rw [hk, hj]⟩,
        fun ⟨k, hk⟩ ↦ ⟨doubleZMod n hn k, hk.symm, by rw [map_zero, parityZMod_doubleZMod]⟩⟩,
    Nat.card_coe_set_eq,
    Set.ncard_range_of_injective (fun _ _ h ↦ doubleZMod_injective hn (QuaternionGroup.xa.inj h)),
    Nat.card_eq_fintype_card, ZMod.card, Nat.mul_div_cancel 4 (by omega)]
private theorem classSum_a_eq_add {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i : ZMod (2 * n)}
    (hi0 : i ≠ 0) (hin : i ≠ (n : ZMod (2 * n))) :
    TauCeti.classSum ℂ (ConjClasses.mk (a i)) =
      MonoidAlgebra.of ℂ _ (a i) + MonoidAlgebra.of ℂ _ (a (-i)) := by
  have hne : a i ≠ a (-i) := fun h ↦
    ((a_eq_neg_iff hn i).mp (QuaternionGroup.a.inj h)).elim hi0 hin
  ext g
  rw [TauCeti.classSum_coeff, MonoidAlgebra.coeff_add, Finsupp.add_apply, MonoidAlgebra.of_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single,
    Finsupp.single_apply, Finsupp.single_apply]
  have hiff : ConjClasses.mk g = ConjClasses.mk (a i) ↔ g = a i ∨ g = a (-i) := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_a_iff]
  by_cases h1 : g = a i
  · subst h1; simp [hne.symm]
  · by_cases h2 : g = a (-i)
    · subst h2; simp [hiff.mpr (Or.inr rfl), hne]
    · simp [show ConjClasses.mk g ≠ ConjClasses.mk (a i) from fun h ↦ (hiff.mp h).elim h1 h2,
        Ne.symm h1, Ne.symm h2]
private theorem classSum_xa_zero_eq_sum {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    TauCeti.classSum ℂ (ConjClasses.mk (xa (0 : ZMod (2 * n)))) =
      ∑ k : ZMod n, MonoidAlgebra.of ℂ _ (xa (doubleZMod n hn k)) := by
  ext g
  rw [TauCeti.classSum_coeff, MonoidAlgebra.coeff_sum, Finset.sum_apply']
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  have hiff : ConjClasses.mk g = ConjClasses.mk (xa (0 : ZMod (2 * n))) ↔
      ∃ j : ZMod (2 * n), g = xa j ∧ parityZMod n 0 = parityZMod n j := by
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_xa_iff hn]
  by_cases hg : ConjClasses.mk g = ConjClasses.mk (xa (0 : ZMod (2 * n)))
  · simp only [hg, ↓reduceIte]; obtain ⟨j, rfl, hp⟩ := hiff.mp hg
    obtain ⟨k0, hk0⟩ := exists_doubleZMod_of_parity_eq_zero hn (by rw [← hp, map_zero])
    rw [Finset.sum_eq_single k0 (fun k _ hk ↦ ite_eq_right_iff.mpr fun h ↦
      (hk (doubleZMod_injective hn ((QuaternionGroup.xa.inj h).trans hk0.symm))).elim) (by simp)]
    simp [hk0]
  · simp only [hg, ↓reduceIte]; symm
    refine Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim <|
      hg (hiff.mpr ⟨doubleZMod n hn k, h.symm, by rw [map_zero, parityZMod_doubleZMod]⟩)
private noncomputable abbrev qCS {n : ℕ} [NeZero n] (C : ConjClasses (QuaternionGroup n)) :=
  TauCeti.classSumCenter (k := ℂ) C
private theorem classSumCenter_a_mul_xa_zero {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {j : ZMod n} (hj0 : doubleZMod n hn j ≠ 0) (hjn : doubleZMod n hn j ≠ (n : ZMod (2 * n))) :
    qCS (ConjClasses.mk (a (doubleZMod n hn j))) * qCS (ConjClasses.mk (xa 0)) =
      (2 : ℂ) • qCS (ConjClasses.mk (xa (0 : ZMod (2 * n)))) := by
  apply Subtype.ext
  rw [MulMemClass.coe_mul, SetLike.val_smul, TauCeti.classSumCenter_coe,
    TauCeti.classSumCenter_coe, classSum_a_eq_add hn hj0 hjn, classSum_xa_zero_eq_sum hn,
    add_mul, Finset.mul_sum, Finset.mul_sum]
  have hshift : ∀ t : ZMod n,
      ∑ k : ZMod n, MonoidAlgebra.of ℂ (QuaternionGroup n) (a (doubleZMod n hn t)) *
          MonoidAlgebra.of ℂ _ (xa (doubleZMod n hn k)) =
        ∑ k : ZMod n, MonoidAlgebra.of ℂ _ (xa (doubleZMod n hn k)) := fun t ↦ by
    simp only [← map_mul, a_mul_xa, ← map_sub]
    exact Fintype.sum_equiv (Equiv.subRight t) _ _ fun _ ↦ rfl
  rw [← map_neg (doubleZMod n hn) j, hshift j, hshift (-j), two_smul]
private theorem ephi_mul_ephi_cs {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ)
    (C₁ C₂ : ConjClasses (QuaternionGroup n)) :
    (centralIdempotent (qLeZ n) φ * qCS C₁) * (centralIdempotent (qLeZ n) φ * qCS C₂) =
      centralIdempotent (qLeZ n) φ * (qCS C₁ * qCS C₂) := by
  rw [mul_mul_mul_comm, centralIdempotent_mul_self]
private noncomputable def eClass {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ) (i : ZMod (2 * n)) :
    qCenter n := centralIdempotent (qLeZ n) φ * qCS (ConjClasses.mk (a i))
private noncomputable def eXa {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ) : qCenter n :=
  centralIdempotent (qLeZ n) φ * qCS (ConjClasses.mk (xa (0 : ZMod (2 * n))))
private theorem eClass_zero {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ) :
    eClass φ 0 = centralIdempotent (qLeZ n) φ := by
  simp [eClass, qCS, a_zero, TauCeti.classSumCenter_mk_one]
private theorem eClass_zero_mul {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ)
    {x : qCenter n} (hx : x ∈ phiIdeal (qLeZ n) φ) : eClass φ 0 * x = x := by
  rw [eClass_zero, (mem_phiIdeal_iff (qLeZ n) φ).mp hx]
private theorem eClass_neg {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ) (i : ZMod (2 * n)) :
    eClass φ (-i) = eClass φ i := by simp only [eClass, mk_a_neg]
private theorem eClass_sub_nat {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ) (u v : ℕ) :
    eClass φ ((u : ZMod (2 * n)) - (v : ZMod (2 * n))) =
      eClass φ ((if u < v then v - u else u - v : ℕ) : ZMod (2 * n)) := by
  split_ifs with hlt
  · rw [← eClass_neg, ← zmod_sub_natCast (by omega)]; congr 1; ring
  · rw [zmod_sub_natCast (by omega)]
private theorem eClass_n_sub {n : ℕ} [NeZero n] (hn : 2 ≤ n) (φ : qSubZ n →* ℂˣ) (hφ : φ ≠ 1)
    (k : ZMod (2 * n)) : eClass φ ((n : ZMod (2 * n)) - k) = -eClass φ k := by
  have hz : ConjClasses.mk (a ((n : ZMod (2 * n)) - k)) =
      zMulClass (qLeZ n) (zGen n hn) (ConjClasses.mk (a (-k))) := by
    rw [zMulClass_mk]; change ConjClasses.mk _ = ConjClasses.mk (a _ * _)
    rw [a_mul_a, sub_eq_add_neg]
  simp only [eClass, qCS, hz, centralIdempotent_mul_classSumCenter_zMulClass,
    phi_zGen_eq_neg_one hn φ hφ, neg_one_smul, mk_a_neg]
private theorem centerConj_eClass {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ) (i : ZMod (2 * n)) :
    centerConj (QuaternionGroup n) (eClass φ i) = eClass φ i := by
  simp only [eClass, qCS, centerConj_mul, centerConj_centralIdempotent, centerConj_classSumCenter,
    mk_a_inv]
private theorem eClass_mul_eClass_coe {n : ℕ} [NeZero n] (hn : 2 ≤ n) {i j : ZMod (2 * n)}
    (hi0 : i ≠ 0) (hin : i ≠ (n : ZMod (2 * n)))
    (hj0 : j ≠ 0) (hjn : j ≠ (n : ZMod (2 * n))) :
    ((qCS (ConjClasses.mk (a i)) * qCS (ConjClasses.mk (a j)) : qCenter n) :
        MonoidAlgebra ℂ (QuaternionGroup n)) =
      (MonoidAlgebra.of ℂ _ (a (i + j)) + MonoidAlgebra.of ℂ _ (a (-(i + j)))) +
        (MonoidAlgebra.of ℂ _ (a (i - j)) + MonoidAlgebra.of ℂ _ (a (-(i - j)))) := by
  rw [MulMemClass.coe_mul, TauCeti.classSumCenter_coe, TauCeti.classSumCenter_coe,
    classSum_a_eq_add hn hi0 hin, classSum_a_eq_add hn hj0 hjn]
  simp only [add_mul, mul_add, ← map_mul, a_mul_a]
  rw [show -i + -j = -(i + j) by ring, show i + -j = i - j by ring,
    show -i + j = -(i - j) by ring]; abel
private theorem eClass_mul_self {n : ℕ} [NeZero n] (hn : 2 ≤ n) (φ : qSubZ n →* ℂˣ)
    {i : ZMod (2 * n)} (hi0 : i ≠ 0) (hin : i ≠ (n : ZMod (2 * n)))
    (hs0 : i + i ≠ 0) (hsn : i + i ≠ (n : ZMod (2 * n))) :
    eClass φ i * eClass φ i = eClass φ (i + i) + (2 : ℂ) • eClass φ 0 := by
  rw [eClass, eClass, ephi_mul_ephi_cs,
    show qCS (ConjClasses.mk (a i)) * qCS (ConjClasses.mk (a i)) =
        qCS (ConjClasses.mk (a (i + i))) + (2 : ℂ) • (1 : qCenter n) from Subtype.ext <| by
      rw [eClass_mul_eClass_coe hn hi0 hin hi0 hin, AddMemClass.coe_add, SetLike.val_smul,
        TauCeti.classSumCenter_coe, classSum_a_eq_add hn hs0 hsn, sub_self, neg_zero, a_zero,
        OneMemClass.coe_one, map_one, two_smul],
    mul_add, Algebra.mul_smul_comm, mul_one, eClass_zero]
private theorem eClass_mul_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) (φ : qSubZ n →* ℂˣ)
    {i j : ZMod (2 * n)} (hi0 : i ≠ 0) (hin : i ≠ (n : ZMod (2 * n)))
    (hj0 : j ≠ 0) (hjn : j ≠ (n : ZMod (2 * n)))
    (hs0 : i + j ≠ 0) (hsn : i + j ≠ (n : ZMod (2 * n)))
    (hd0 : i - j ≠ 0) (hdn : i - j ≠ (n : ZMod (2 * n))) :
    eClass φ i * eClass φ j = eClass φ (i + j) + eClass φ (i - j) := by
  rw [eClass, eClass, ephi_mul_ephi_cs,
    show qCS (ConjClasses.mk (a i)) * qCS (ConjClasses.mk (a j)) =
        qCS (ConjClasses.mk (a (i + j))) + qCS (ConjClasses.mk (a (i - j))) from Subtype.ext <| by
      rw [eClass_mul_eClass_coe hn hi0 hin hj0 hjn, AddMemClass.coe_add,
        TauCeti.classSumCenter_coe, TauCeti.classSumCenter_coe,
        classSum_a_eq_add hn hs0 hsn, classSum_a_eq_add hn hd0 hdn], mul_add]; rfl
private noncomputable def phiBasisOfReps {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ) {ι : Type*}
    (e : ι ≃ {q : ConjClasses (QuaternionGroup n ⧸ qSubZ n) //
      orbitAnnZ (qLeZ n) q ≤ centralKer (qLeZ n) φ})
    (rep : ConjClasses (QuaternionGroup n ⧸ qSubZ n) → ConjClasses (QuaternionGroup n))
    (hrep : ∀ q, qMap n (rep q) = q) : Module.Basis ι ℂ (phiIdeal (qLeZ n) φ) :=
  let hrep_z : ∀ q, ∃ z : qSubZ n, zMulClass (qLeZ n) z (orbitRep (qLeZ n) q) = rep q :=
    fun q ↦ (map_mk_eq_iff_exists_zMulClass (qLeZ n) (orbitRep (qLeZ n) q) (rep q)).mp
      ((map_mk_orbitRep (qLeZ n) q).trans (hrep q).symm)
  ((phiBasis (qLeZ n) φ).unitsSMul (fun q ↦ φ (hrep_z q.1).choose)).reindex e.symm
private theorem phiBasisOfReps_coe {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ) {ι : Type*}
    (e : ι ≃ {q : ConjClasses (QuaternionGroup n ⧸ qSubZ n) //
      orbitAnnZ (qLeZ n) q ≤ centralKer (qLeZ n) φ})
    (rep : ConjClasses (QuaternionGroup n ⧸ qSubZ n) → ConjClasses (QuaternionGroup n))
    (hrep : ∀ q, qMap n (rep q) = q) (i : ι) :
    (phiBasisOfReps φ e rep hrep i : qCenter n) = phiBasisVec (qLeZ n) φ rep (e i) := by
  dsimp only [phiBasisOfReps]
  rw [Module.Basis.reindex_apply, Equiv.symm_symm, Module.Basis.unitsSMul_apply,
    Units.smul_def, SetLike.val_smul, phiBasis_apply, phiBasisVec_apply, phiBasisVec_apply]
  have hspec :=
    ((map_mk_eq_iff_exists_zMulClass (qLeZ n) (orbitRep (qLeZ n) (e i).1) (rep (e i).1)).mp
      ((map_mk_orbitRep (qLeZ n) (e i).1).trans (hrep (e i).1).symm)).choose_spec
  conv_rhs => rw [← hspec]
  rw [centralIdempotent_mul_classSumCenter_zMulClass]
private theorem basis_repr_of_coe_eq_single {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℂ S)
    {x : S} {j : ι} {c : ℂ} (h : (x : V) = c • (b j : V)) (i : ι) :
    b.repr x i = if j = i then c else 0 := by
  rw [show x = c • b j from Subtype.ext h, b.repr.map_smul, b.repr_self, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
private theorem basis_repr_of_coe_eq_add {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S : Submodule ℂ V} {ι : Type*} [DecidableEq ι] (b : Module.Basis ι ℂ S)
    {x : S} {j k : ι} {c d : ℂ} (h : (x : V) = c • (b j : V) + d • (b k : V)) (i : ι) :
    b.repr x i = (if j = i then c else 0) + (if k = i then d else 0) := by
  rw [show x = c • b j + d • b k from Subtype.ext h, b.repr.map_add, Finsupp.add_apply,
    b.repr.map_smul, b.repr.map_smul, b.repr_self, b.repr_self, Finsupp.smul_apply,
    Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply, smul_eq_mul, smul_eq_mul,
    mul_ite, mul_ite, mul_one, mul_one, mul_zero, mul_zero]
private theorem qTr_centralIdempotent {n : ℕ} [NeZero n] (φ : qSubZ n →* ℂˣ)
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ (phiIdeal (qLeZ n) φ)) :
    qTr (centralIdempotent (qLeZ n) φ) = (Fintype.card ι : ℂ) := by
  classical
  rw [qTr, trace_lmul_of_basis_phiIdeal (qLeZ n) φ b (centralIdempotent_mem_phiIdeal (qLeZ n) φ)]
  have h1 : ∀ x : ι, b.repr ⟨centralIdempotent (qLeZ n) φ * (b x).1,
      mul_mem_phiIdeal_left (qLeZ n) φ (centralIdempotent_mem_phiIdeal (qLeZ n) φ) (b x).1⟩ x =
      1 := fun x ↦ by
    rw [basis_repr_of_coe_eq_single b (j := x) (c := 1)
      (by change centralIdempotent (qLeZ n) φ * (b x).1 = (1 : ℂ) • (b x).1
          rw [one_smul, (mem_phiIdeal_iff (qLeZ n) φ).mp (b x).2]) x]; simp
  simp_rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
private theorem gammaPhi_eq_gramDet_of_phiBasisOfReps {n : ℕ} [NeZero n]
    [Finite (QuaternionGroup n)] (φ : qSubZ n →* ℂˣ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι ≃ {q : ConjClasses (QuaternionGroup n ⧸ qSubZ n) //
      orbitAnnZ (qLeZ n) q ≤ centralKer (qLeZ n) φ})
    (rep : ConjClasses (QuaternionGroup n ⧸ qSubZ n) → ConjClasses (QuaternionGroup n))
    (hrep : ∀ q, qMap n (rep q) = q) :
    gammaPhi (qLeZ n) φ =
      ‖(gramMatrix (centerConj (QuaternionGroup n))
        (fun i ↦ (phiBasisOfReps φ e rep hrep i : qCenter n))).det‖ := by
  classical
  let _ : Fintype {q : ConjClasses (QuaternionGroup n ⧸ qSubZ n) //
      orbitAnnZ (qLeZ n) q ≤ centralKer (qLeZ n) φ} := Fintype.ofFinite _
  rw [gammaPhi_eq_gramDet_of_reps (qLeZ n) φ rep hrep,
    ← gramDet_reindex (centerConj (QuaternionGroup n)) (phiBasisVec (qLeZ n) φ rep) e, gramDet_def,
    show (phiBasisVec (qLeZ n) φ rep ∘ e) = fun i ↦ (phiBasisOfReps φ e rep hrep i : qCenter n)
      from funext fun i ↦ (phiBasisOfReps_coe φ e rep hrep i).symm]

end QuaternionHelpers

/-! ### 3. Case 1: `n` odd (`n ≥ 2`, `Odd n`) -/

section OddCase

open QuaternionGroup (a xa)

private theorem annZ_quaternionGroup_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (C : ConjClasses (QuaternionGroup n)) : annZ (qLeZ n) C = ⊥ := by
  have h2n : (n : ZMod 2) = 1 := zmod2_natCast_odd hodd
  obtain ⟨g, rfl⟩ := ConjClasses.exists_rep C
  ext x; rw [mem_annZ_iff, Subgroup.mem_bot]
  refine ⟨fun ⟨hx, hxC⟩ ↦ (mem_center_quaternionGroup_iff hn).mp hx |>.elim id fun h ↦ by
    subst h; exfalso; rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj] at hxC
    cases g with
    | a i =>
      rw [QuaternionGroup.a_mul_a, isConj_comm, isConj_a_iff] at hxC
      rcases hxC with h1 | h2
      · have := zmod_natCast_eq_imp (by omega : n < 2 * n) (by omega : 0 < 2 * n)
          (by simpa using (show (n : ZMod (2 * n)) = 0 by
            linear_combination QuaternionGroup.a.inj h1))
        omega
      · have hp := congrArg (parityZMod n) (QuaternionGroup.a.inj h2)
        rw [map_add, map_neg, parityZMod_natCast, h2n, zmod2_neg_self] at hp
        exact one_ne_zero (show (1 : ZMod 2) = 0 by linear_combination hp)
    | xa i =>
      rw [QuaternionGroup.a_mul_xa, isConj_xa_iff hn] at hxC
      rcases hxC with ⟨j, hj, hp⟩; cases QuaternionGroup.xa.inj hj
      rw [map_sub, parityZMod_natCast, h2n] at hp
      exact one_ne_zero (show (1 : ZMod 2) = 0 by linear_combination -hp),
    fun h ↦ by subst h; exact ⟨(qSubZ n).one_mem, zMulClass_one _ _⟩⟩
private theorem orbitAnnZ_quaternionGroup_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (q : ConjClasses (QuaternionGroup n ⧸ qSubZ n)) : orbitAnnZ (qLeZ n) q = ⊥ := by
  rw [orbitAnnZ_def]; exact annZ_quaternionGroup_of_odd hn hodd _

/-- For odd `n ≥ 2`, every conjugacy class of `QuaternionGroup n` has trivial `Z`-stabilizer, so
`|I(Q_{4n} : Z)_Z| = 0`. -/
theorem orbitIndexCard_center_quaternionGroup_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    orbitIndexCard (le_refl (Subgroup.center (QuaternionGroup n)))
      (Subgroup.center (QuaternionGroup n)) = 0 := by
  rw [orbitIndexCard_def]
  have : IsEmpty {q : ConjClasses (QuaternionGroup n ⧸ qSubZ n) //
      orbitAnnZ (qLeZ n) q = qSubZ n} := ⟨fun ⟨q, hq⟩ ↦
    center_ne_bot hn ((orbitAnnZ_quaternionGroup_of_odd hn hodd q).symm.trans hq).symm⟩
  simp

/-- For odd `n ≥ 2`, `κ_Z(Q_{4n}) = 1`. -/
theorem kappa_center_quaternionGroup_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    kappa (le_refl (Subgroup.center (QuaternionGroup n)))
      (Subgroup.center (QuaternionGroup n)) = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [kappa_of_prime_card (qLeZ n) Nat.prime_two (natCard_center_quaternionGroup hn),
    orbitIndexCard_center_quaternionGroup_of_odd hn hodd, pow_zero]
private noncomputable def oddOrbitMap (m : ℕ) :
    Fin (m + 1) ⊕ Unit → ConjClasses (QuaternionGroup (2 * m + 1) ⧸ qSubZ (2 * m + 1))
  | Sum.inl i => qMap (2 * m + 1) (ConjClasses.mk (a ((2 * i.val : ℕ) : _)))
  | Sum.inr () => qMap (2 * m + 1) (ConjClasses.mk (xa (0 : ZMod (2 * (2 * m + 1)))))
private theorem oddOrbitMap_bijective {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (oddOrbitMap m) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have : NeZero (2 * (2 * m + 1)) := ⟨by omega⟩
  have h2n : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := zmod2_natCast_odd ⟨m, rfl⟩
  constructor
  · rintro (i | ⟨⟩) (j | ⟨⟩) hxy
    · congr 1; apply Fin.ext
      rcases (quot_mk_a_eq_a_iff hn _ _).mp hxy with h | h | h | h
      · have := zmod_natCast_eq_imp (by omega) (by omega) h; omega
      · have := zmod_natCast_eq_neg_imp (by omega) h; omega
      · have hp := congrArg (parityZMod (2 * m + 1)) h
        rw [map_add, parityZMod_two_mul, parityZMod_two_mul, parityZMod_natCast, h2n,
          add_zero] at hp; exact (zero_ne_one hp).elim
      · have hp := congrArg (parityZMod (2 * m + 1)) h
        rw [map_neg, map_add, parityZMod_two_mul, parityZMod_two_mul, parityZMod_natCast, h2n,
          add_zero, zmod2_neg_self] at hp; exact (zero_ne_one hp).elim
    · exact (quot_mk_a_ne_xa hn _ _ hxy).elim
    · exact (quot_mk_a_ne_xa hn _ _ hxy.symm).elim
    · rfl
  · intro q
    obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ u
    rw [← ConjClasses.map_mk]
    cases g with
    | xa k =>
      refine ⟨Sum.inr (), (quot_mk_xa_eq_xa_iff hn 0 k).mpr ?_⟩
      rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (parityZMod (2 * m + 1) k) with hp | hp
      · left; rw [map_zero, hp]
      · right; rw [zero_sub, map_neg, parityZMod_natCast, h2n, zmod2_neg_self, hp]
    | a k =>
      have hklt : k.val < 2 * (2 * m + 1) := k.val_lt
      by_cases hp : 2 ∣ k.val
      · obtain ⟨t, ht⟩ := hp
        by_cases htm : t ≤ m
        · exact ⟨Sum.inl ⟨t, by omega⟩, by
            simp [oddOrbitMap, show ((2 * t : ℕ) : ZMod (2 * (2 * m + 1))) = k by
              rw [← ht, ZMod.natCast_zmod_val]]⟩
        · exact ⟨Sum.inl ⟨2 * m + 1 - t, by omega⟩, (quot_mk_a_eq_a_iff hn _ _).mpr (Or.inr
            (Or.inl (zmod_eq_neg_of_add (by dsimp only; omega))))⟩
      · have hmod : k.val % 2 = 1 := Nat.mod_two_ne_zero.mp fun h ↦ hp (Nat.dvd_of_mod_eq_zero h)
        by_cases hkn : k.val ≤ 2 * m + 1
        · exact ⟨Sum.inl ⟨(2 * m + 1 - k.val) / 2, by omega⟩, (quot_mk_a_eq_a_iff hn _ _).mpr
            (Or.inr (Or.inr (Or.inr <| by
              rw [← Nat.cast_add]; exact zmod_eq_neg_of_add (by dsimp only; omega))))⟩
        · exact ⟨Sum.inl ⟨(k.val - (2 * m + 1)) / 2, by omega⟩, (quot_mk_a_eq_a_iff hn _ _).mpr
            (Or.inr (Or.inr (Or.inl <| by
              rw [← Nat.cast_add, show 2 * m + 1 + 2 * ((k.val - (2 * m + 1)) / 2) = k.val by
                omega, ZMod.natCast_zmod_val])))⟩
private noncomputable def oddOrbitEquiv {m : ℕ} (hm : 1 ≤ m) (φ : qSubZ (2 * m + 1) →* ℂˣ)
    (hφ : φ ≠ 1) :
    Fin (m + 1) ⊕ Unit ≃
      {q : ConjClasses (QuaternionGroup (2 * m + 1) ⧸ qSubZ (2 * m + 1)) //
        orbitAnnZ (qLeZ (2 * m + 1)) q ≤ centralKer (qLeZ (2 * m + 1)) φ} :=
  (Equiv.ofBijective (oddOrbitMap m) (oddOrbitMap_bijective hm)).trans
    { toFun := fun q ↦ ⟨q, by
        rw [orbitAnnZ_quaternionGroup_of_odd (by omega) ⟨m, rfl⟩ q,
          centralKer_quaternionGroup_eq_bot (by omega) φ hφ]⟩
      invFun := fun q ↦ q.1, left_inv := fun _ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- For odd `n ≥ 2` and the nontrivial character `φ : Z(Q_{4n}) →* ℂˣ`,
`c_φ(Q_{4n}) = 4 * n ^ ((n + 1) / 2)`. -/
theorem cPhi_quaternionGroup_of_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n)
    (φ : Subgroup.center (QuaternionGroup n) →* ℂˣ) (hφ : φ ≠ 1) :
    cPhi (le_refl (Subgroup.center (QuaternionGroup n))) φ = 4 * n ^ ((n + 1) / 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  let _ : Fintype {q : ConjClasses (QuaternionGroup (2 * m + 1) ⧸ qSubZ (2 * m + 1)) //
      orbitAnnZ (qLeZ _) q ≤ centralKer (qLeZ _) φ} := Fintype.ofFinite _
  rw [cPhi_eq_prod, ← Fintype.prod_equiv (oddOrbitEquiv hm φ hφ)
    (fun x ↦ orbitCentralizerCard (qLeZ _) (oddOrbitEquiv hm φ hφ x).1 /
      (Nat.card (qSubZ (2 * m + 1)) /
        Nat.card (orbitAnnZ (qLeZ _) (oddOrbitEquiv hm φ hφ x).1))) _ (fun _ ↦ rfl)]
  simp_rw [cPhi_factor_bot hn (orbitAnnZ_quaternionGroup_of_odd hn ⟨m, rfl⟩ _)]
  rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), show (default : Unit) = () from rfl,
    show orbitCentralizerCard (qLeZ _) (oddOrbitEquiv hm φ hφ (Sum.inr ())).1 / 2 = 2 from
      congrArg (· / 2) (orbitCentralizerCard_xa_zero hn),
    fin_prod_const_of_ne (0 : Fin (m + 1)) _ (2 * m + 1) fun i hi ↦ by
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      have ⟨ha0, han⟩ :=
        zmod_natCast_ne_zero_and_n hn (k := 2 * i.val) (by omega) (by omega) (by omega)
      change orbitCentralizerCard (qLeZ _) (qMap (2 * m + 1) (ConjClasses.mk (a _))) / 2 = _
      rw [orbitCentralizerCard_a_of_ne hn ha0 han]; omega,
    show orbitCentralizerCard (qLeZ _) (oddOrbitEquiv hm φ hφ (Sum.inl 0)).1 / 2 =
        2 * (2 * m + 1) by
      change orbitCentralizerCard (qLeZ _) (qMap (2 * m + 1)
        (ConjClasses.mk (a ((2 * 0 : ℕ) : ZMod (2 * (2 * m + 1)))))) / 2 = _
      simp only [mul_zero, Nat.cast_zero, orbitCentralizerCard_a_zero]; omega,
    show (2 * m + 1 + 1) / 2 = m + 1 by omega]
  simp only [Nat.add_sub_cancel]; ring

private theorem det_unit_lower (m : ℕ) (c : ℂ) :
    (Matrix.of fun i j : Fin (m + 1) ↦ if i = j then (1 : ℂ) else if j = 0 then c else 0).det =
      1 := by
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij ↦ by
    simp [show i ≠ j from fun h ↦ lt_irrefl _ (h ▸ hij),
      show j ≠ 0 from fun h ↦ Fin.not_lt_zero i (h ▸ hij)]]
  exact Finset.prod_eq_one fun i _ ↦ by simp
private theorem odd_block_det (m : ℕ) :
    let n : ℕ := 2 * m + 1
    let A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then ((m + 2 : ℕ) : ℂ) else if i = 0 ∨ j = 0 then (3 : ℂ)
      else if i = j then ((n + 6 : ℕ) : ℂ) else (6 : ℂ)
    A.det = 2 * (n : ℂ) ^ (m + 1) := by
  intro n A
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦
    if i = j then 1 else if j = 0 then -2 else 0
  let R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Matrix.of fun i j ↦
    if i = j then 1 else if j = 0 then 1 else 0
  have hsum0i : ∀ (i : Fin (m + 1)), i ≠ 0 → ∀ (f : Fin (m + 1) → ℂ),
      (∀ t, t ≠ 0 → t ≠ i → f t = 0) → ∑ t, f t = f 0 + f i := fun i hi f hf ↦ by
    rw [← Finset.sum_subset (s₁ := {0, i}) (Finset.subset_univ _) fun t _ ht ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht; exact hf t ht.1 ht.2,
      Finset.sum_pair (Ne.symm hi)]
  have hLA : ∀ i k : Fin (m + 1), (L * A) i k =
      if i = 0 then A 0 k else if k = 0 then -(n : ℂ) else if i = k then (n : ℂ) else 0 :=
    fun i k ↦ by
      rw [Matrix.mul_apply]
      by_cases hi : i = 0
      · subst hi; rw [Finset.sum_eq_single (0 : Fin (m + 1))
          (fun t _ ht ↦ by simp [L, ht.symm, ht]) (by simp)]; simp [L]
      · rw [hsum0i i hi _ (fun t h0 hti ↦ by simp [L, Ne.symm hti, h0]),
          show L i 0 = -2 by simp [L, hi], show L i i = 1 by simp [L], one_mul]
        by_cases hk : k = 0
        · subst hk; simp [A, hi, n]; ring
        · by_cases hik : i = k
          · subst hik; simp [A, hi, n]; ring
          · simp [A, hi, hk, hik, n]; ring
  have hC : ∀ i j : Fin (m + 1), (L * A * R) i j =
      if j = 0 then (if i = 0 then 2 * (n : ℂ) else 0)
      else if i = 0 then 3 else if i = j then (n : ℂ) else 0 := fun i j ↦ by
    rw [Matrix.mul_apply]
    by_cases hj : j = 0
    · subst hj; simp only [↓reduceIte]
      have hR1 : ∀ k : Fin (m + 1), R k 0 = 1 := fun k ↦ by by_cases hk : k = 0 <;> simp [R, hk]
      simp_rw [hR1, mul_one, hLA]
      by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte]
        rw [fin_sum_const_of_ne (0 : Fin (m + 1)) _ (3 : ℂ) fun k hk ↦ by simp [A, hk]]
        simp only [A, Matrix.of_apply, and_self, ↓reduceIte, Nat.add_sub_cancel, nsmul_eq_mul, n]
        push_cast; ring
      · simp only [hi, ↓reduceIte]
        rw [hsum0i i hi _ fun k h0 hki ↦ by simp [h0, Ne.symm hki]]; simp [hi]
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [R, hkj, hj]) (by simp)]
      simp only [R, Matrix.of_apply, ↓reduceIte, mul_one, hLA, hj]
      by_cases hi : i = 0 <;> simp [A, hi, hj]
  have hC_det : (L * A * R).det = 2 * (n : ℂ) ^ (m + 1) := by
    rw [Matrix.det_of_isUpperTriangular (fun i j hij ↦ by
      rw [hC i j]; by_cases hj : j = 0 <;>
        simp [show i ≠ j from fun h ↦ lt_irrefl _ (h ▸ hij),
          show i ≠ 0 from fun h ↦ Fin.not_lt_zero j (h ▸ hij), hj]),
      fin_prod_const_of_ne (0 : Fin (m + 1)) _ (n : ℂ) fun i hi ↦ by rw [hC i i]; simp [hi],
      hC 0 0]
    simp only [↓reduceIte, Nat.add_sub_cancel]; ring
  rwa [Matrix.det_mul, Matrix.det_mul, det_unit_lower m (-2), det_unit_lower m 1,
    one_mul, mul_one] at hC_det
private theorem odd_w_mul_w {m : ℕ} [NeZero (2 * m + 1)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m + 1) →* ℂˣ) (hφ : φ ≠ 1) :
    eXa φ * eXa φ = (-(2 * m + 1 : ℂ)) • ∑ i : Fin (m + 1),
      eClass φ ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1))) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have : NeZero (2 * (2 * m + 1)) := ⟨by omega⟩
  have hsum_even : ∑ d : ZMod (2 * m + 1),
      MonoidAlgebra.of ℂ (QuaternionGroup (2 * m + 1)) (a (doubleZMod (2 * m + 1) hn d)) =
      ∑ i : Fin (m + 1), TauCeti.classSum ℂ
        (ConjClasses.mk (a ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1))))) := by
    ext g
    rw [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_sum, Finset.sum_apply', Finset.sum_apply']
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.coeff_single, Finsupp.single_apply,
      TauCeti.classSum_coeff]
    cases g with
    | xa k =>
      rw [Finset.sum_eq_zero (fun _ _ ↦ by simp), Finset.sum_eq_zero fun i _ ↦
        ite_eq_right_iff.mpr fun h ↦ by
          rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_a_iff] at h
          rcases h with h | h <;> cases h]
    | a k =>
      by_cases hp : parityZMod (2 * m + 1) k = 0
      · obtain ⟨d0, rfl⟩ := exists_doubleZMod_of_parity_eq_zero hn hp
        let i0 : Fin (m + 1) := ⟨if d0.val ≤ m then d0.val else 2 * m + 1 - d0.val, by
          have := d0.val_lt; split_ifs <;> omega⟩
        have hi0 : ConjClasses.mk (a (doubleZMod (2 * m + 1) hn d0)) =
            ConjClasses.mk (a ((2 * i0.val : ℕ) : ZMod (2 * (2 * m + 1)))) := by
          rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_a_iff]
          dsimp only [i0]; split_ifs with hle
          · left; rfl
          · right; congr 1
            change ((2 * d0.val : ℕ) : ZMod (2 * (2 * m + 1))) = -_
            exact zmod_natCast_eq_neg_of_add (by have := d0.val_lt; omega)
        rw [Finset.sum_eq_single d0 (fun d _ hd ↦ ite_eq_right_iff.mpr fun h ↦
            (hd (doubleZMod_injective hn (QuaternionGroup.a.inj h))).elim) (by simp),
          Finset.sum_eq_single i0 (fun i _ hi ↦ ite_eq_right_iff.mpr fun h ↦ False.elim <| hi <| by
            have heq := hi0.symm.trans h
            rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_a_iff] at heq
            apply Fin.ext; rcases heq with heq | heq
            · have := zmod_natCast_eq_imp (by omega) (by omega) (QuaternionGroup.a.inj heq); omega
            · have := zmod_natCast_eq_neg_imp (by omega) (QuaternionGroup.a.inj heq); omega)
            (by simp)]; simp [hi0]
      · rw [Finset.sum_eq_zero (fun d _ ↦ ite_eq_right_iff.mpr fun h ↦
          (hp (by rw [← QuaternionGroup.a.inj h, parityZMod_doubleZMod])).elim),
          Finset.sum_eq_zero (fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim <| by
            rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_a_iff] at h
            rcases h with h | h
            · exact hp (by rw [QuaternionGroup.a.inj h, parityZMod_two_mul])
            · exact hp (by rw [QuaternionGroup.a.inj h, map_neg, parityZMod_two_mul, neg_zero]))]
  have hsq_alg : (TauCeti.classSum ℂ (ConjClasses.mk (xa (0 : ZMod (2 * (2 * m + 1)))))) *
      (TauCeti.classSum ℂ (ConjClasses.mk (xa (0 : ZMod (2 * (2 * m + 1)))))) =
      ((2 * m + 1 : ℕ) : ℂ) • (MonoidAlgebra.of ℂ _
          (a ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1)))) *
        ∑ i : Fin (m + 1), TauCeti.classSum ℂ
          (ConjClasses.mk (a ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1)))))) := by
    rw [classSum_xa_zero_eq_sum hn, Finset.sum_mul]
    simp_rw [Finset.mul_sum, ← map_mul, QuaternionGroup.xa_mul_xa]
    have hreidx (k : ZMod (2 * m + 1)) :
        ∑ l : ZMod (2 * m + 1), MonoidAlgebra.of ℂ (QuaternionGroup (2 * m + 1))
          (a (((2 * m + 1 : ℕ) : _) + doubleZMod (2 * m + 1) hn l - doubleZMod (2 * m + 1) hn k)) =
        ∑ d : ZMod (2 * m + 1), MonoidAlgebra.of ℂ (QuaternionGroup (2 * m + 1))
          (a (((2 * m + 1 : ℕ) : _) + doubleZMod (2 * m + 1) hn d)) :=
      (Fintype.sum_equiv (Equiv.addRight k) _ _ fun d ↦ by
        congr 2; change _ = _ + doubleZMod (2 * m + 1) hn (d + k) - _; rw [map_add]; ring).symm
    simp_rw [hreidx]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
    congr 1; rw [← Finset.mul_sum, ← hsum_even, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [← map_mul, QuaternionGroup.a_mul_a]
  apply Subtype.ext
  rw [eXa, ephi_mul_ephi_cs, MulMemClass.coe_mul, MulMemClass.coe_mul, TauCeti.classSumCenter_coe,
    hsq_alg, Algebra.mul_smul_comm, ← mul_assoc]
  have hz_mul := centralIdempotent_mul_of_mem (qLeZ (2 * m + 1)) φ (zGen (2 * m + 1) hn)
  rw [phi_zGen_eq_neg_one hn φ hφ] at hz_mul
  rw [show (centralIdempotent (qLeZ (2 * m + 1)) φ : MonoidAlgebra ℂ _) *
      MonoidAlgebra.of ℂ _ (a ((2 * m + 1 : ℕ) : ZMod (2 * (2 * m + 1)))) = _ from hz_mul,
    Algebra.smul_mul_assoc, smul_smul, SetLike.val_smul, AddSubmonoidClass.coe_finsetSum,
    Finset.mul_sum]
  refine congrArg₂ (· • ·) (by push_cast; ring) (Finset.sum_congr rfl fun i _ ↦ by
    rw [eClass, MulMemClass.coe_mul, TauCeti.classSumCenter_coe])
private def oddSumIdx {m : ℕ} (i j : Fin (m + 1)) : Fin (m + 1) :=
  ⟨if i.val + j.val ≤ m then i.val + j.val else 2 * m + 1 - (i.val + j.val), by split_ifs <;> omega⟩
private def oddDiffIdx {m : ℕ} (i j : Fin (m + 1)) : Fin (m + 1) :=
  ⟨if i.val < j.val then j.val - i.val else i.val - j.val, by split_ifs <;> omega⟩
private theorem oddSumIdx_ne_zero {m : ℕ} {i j : Fin (m + 1)} (hi : i ≠ 0) (hj : j ≠ 0) :
    oddSumIdx i j ≠ 0 := fun h ↦ by
  have := Fin.val_ne_of_ne hi; have := Fin.val_ne_of_ne hj; have h0 := congrArg Fin.val h
  simp only [oddSumIdx, Fin.val_zero] at *; split_ifs at h0 <;> omega
private theorem oddDiffIdx_ne_zero {m : ℕ} {i j : Fin (m + 1)} (hij : i ≠ j) :
    oddDiffIdx i j ≠ 0 := fun h ↦ by
  have := Fin.val_ne_of_ne hij; have h0 := congrArg Fin.val h
  simp only [oddDiffIdx, Fin.val_zero] at h0; split_ifs at h0 <;> omega

private theorem odd_eClass_mul {m : ℕ} [NeZero (2 * m + 1)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m + 1) →* ℂˣ) {i j : Fin (m + 1)} (hi : i ≠ 0) (hj : j ≠ 0) :
    eClass φ ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1))) *
        eClass φ ((2 * j.val : ℕ) : ZMod (2 * (2 * m + 1))) =
      eClass φ ((2 * (oddSumIdx i j).val : ℕ) : ZMod (2 * (2 * m + 1))) +
        if i = j then (2 : ℂ) • eClass φ 0
        else eClass φ ((2 * (oddDiffIdx i j).val : ℕ) : ZMod (2 * (2 * m + 1))) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have hiv : i.val ≠ 0 := Fin.val_ne_of_ne hi; have hjv : j.val ≠ 0 := Fin.val_ne_of_ne hj
  have ⟨hi0, hin⟩ := zmod_natCast_ne_zero_and_n hn (k := 2 * i.val) (by omega) (by omega) (by omega)
  have ⟨hj0, hjn⟩ := zmod_natCast_ne_zero_and_n hn (k := 2 * j.val) (by omega) (by omega) (by omega)
  have ⟨hs0, hsn⟩ :=
    zmod_natCast_ne_zero_and_n hn (k := 2 * i.val + 2 * j.val) (by omega) (by omega) (by omega)
  rw [Nat.cast_add] at hs0 hsn
  have hsum : eClass φ (((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1))) + ((2 * j.val : ℕ) : _)) =
      eClass φ ((2 * (oddSumIdx i j).val : ℕ) : ZMod (2 * (2 * m + 1))) := by
    by_cases hle : i.val + j.val ≤ m
    · rw [show (oddSumIdx i j).val = i.val + j.val by simp only [oddSumIdx, hle, ↓reduceIte]]
      congr 1; rw [← Nat.cast_add]; congr 1; omega
    · rw [show (oddSumIdx i j).val = 2 * m + 1 - (i.val + j.val) by
        simp only [oddSumIdx, hle, ↓reduceIte]]
      conv_rhs => rw [← eClass_neg]
      congr 1; rw [← Nat.cast_add]; exact zmod_natCast_eq_neg_of_add (by omega)
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [eClass_mul_self hn φ hi0 hin hs0 hsn, hsum]
  · have hijv : i.val ≠ j.val := Fin.val_ne_of_ne hij
    have ⟨hd0, hdn⟩ :=
      zmod_sub_ne_zero_and_n hn (u := 2 * i.val) (v := 2 * j.val) (by omega) (by omega) (by omega)
    simp only [hij, ↓reduceIte]
    rw [eClass_mul_ne hn φ hi0 hin hj0 hjn hs0 hsn hd0 hdn, hsum, eClass_sub_nat]
    congr 3; dsimp only [oddDiffIdx]; split_ifs <;> omega
private theorem odd_eClass_mul_w {m : ℕ} [NeZero (2 * m + 1)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m + 1) →* ℂˣ) {j : Fin (m + 1)} (hj : j ≠ 0) :
    eClass φ ((2 * j.val : ℕ) : ZMod (2 * (2 * m + 1))) * eXa φ = (2 : ℂ) • eXa φ := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have hjv : j.val ≠ 0 := Fin.val_ne_of_ne hj
  have ⟨hj0, hjn⟩ := zmod_natCast_ne_zero_and_n hn (k := 2 * j.val) (by omega) (by omega) (by omega)
  have hdj : doubleZMod (2 * m + 1) hn (j.val : ZMod (2 * m + 1)) =
      ((2 * j.val : ℕ) : ZMod (2 * (2 * m + 1))) := doubleZMod_natCast hn j.val
  rw [eClass, eXa, ephi_mul_ephi_cs, ← hdj,
    classSumCenter_a_mul_xa_zero hn (hdj.symm ▸ hj0) (hdj.symm ▸ hjn), Algebra.mul_smul_comm]
private theorem odd_trace_vi {m : ℕ} [NeZero (2 * m + 1)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m + 1) →* ℂˣ)
    (b : Module.Basis (Fin (m + 1) ⊕ Unit) ℂ (phiIdeal (qLeZ (2 * m + 1)) φ))
    (hv : ∀ i : Fin (m + 1),
      (b (Sum.inl i)).1 = eClass φ ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1))))
    (hw : (b (Sum.inr ())).1 = eXa φ) {i : Fin (m + 1)} (hi : i ≠ 0) :
    qTr (b (Sum.inl i)).1 = 3 := by
  have hiv : i.val ≠ 0 := Fin.val_ne_of_ne hi
  rw [qTr, trace_lmul_of_basis_phiIdeal (qLeZ _) φ b (b (Sum.inl i)).2, Fintype.sum_sum_type,
    Fintype.sum_unique (ι := Unit), show (default : Unit) = () from rfl,
    show b.repr ⟨(b (Sum.inl i)).1 * (b (Sum.inr ())).1,
      mul_mem_phiIdeal_left (qLeZ _) φ (b (Sum.inl i)).2 (b (Sum.inr ())).1⟩ (Sum.inr ()) = 2 by
      rw [basis_repr_of_coe_eq_single b (j := Sum.inr ()) (c := 2) (by
        change (b (Sum.inl i)).1 * (b (Sum.inr ())).1 = (2 : ℂ) • (b (Sum.inr ())).1
        rw [hv i, hw]; exact odd_eClass_mul_w hm φ hi) (Sum.inr ())]; simp]
  let j0 : Fin (m + 1) :=
    ⟨if i.val % 2 = 0 then i.val / 2 else (2 * m + 1 - i.val) / 2, by split_ifs <;> omega⟩
  have hj0_val : j0.val = if i.val % 2 = 0 then i.val / 2 else (2 * m + 1 - i.val) / 2 := rfl
  have hdiag : ∀ j : Fin (m + 1),
      b.repr ⟨(b (Sum.inl i)).1 * (b (Sum.inl j)).1,
        mul_mem_phiIdeal_left (qLeZ _) φ (b (Sum.inl i)).2 (b (Sum.inl j)).1⟩ (Sum.inl j) =
        if j = j0 then 1 else 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; rw [basis_repr_of_coe_eq_single b (j := Sum.inl i) (c := 1) (by
        change (b (Sum.inl i)).1 * (b (Sum.inl 0)).1 = (1 : ℂ) • (b (Sum.inl i)).1
        rw [one_smul, qCenter_mul_comm, hv 0]; simpa using eClass_zero_mul φ (b (Sum.inl i)).2)
        (Sum.inl 0)]
      simp [hi, show (0 : Fin (m + 1)) ≠ j0 from fun h ↦ by
        have := congrArg Fin.val h; rw [Fin.val_zero, hj0_val] at this; split_ifs at this <;> omega]
    · by_cases hij : i = j
      · subst hij
        rw [basis_repr_of_coe_eq_add b (j := Sum.inl (oddSumIdx i i)) (k := Sum.inl 0) (c := 1)
          (d := 2) (by
            change (b (Sum.inl i)).1 * (b (Sum.inl i)).1 =
              (1 : ℂ) • (b (Sum.inl (oddSumIdx i i))).1 + (2 : ℂ) • (b (Sum.inl 0)).1
            rw [one_smul, hv i, hv (oddSumIdx i i), hv 0]
            simpa using odd_eClass_mul hm φ hi hi) (Sum.inl i)]
        simp [Ne.symm hi, show (Sum.inl (oddSumIdx i i) : Fin (m + 1) ⊕ Unit) = Sum.inl i ↔
          i = j0 by rw [Sum.inl.injEq, Fin.ext_iff, Fin.ext_iff, hj0_val]; dsimp only [oddSumIdx]
                    split_ifs <;> omega]
      · rw [basis_repr_of_coe_eq_add b (j := Sum.inl (oddSumIdx i j))
          (k := Sum.inl (oddDiffIdx i j)) (c := 1) (d := 1) (by
            change (b (Sum.inl i)).1 * (b (Sum.inl j)).1 =
              (1 : ℂ) • (b (Sum.inl (oddSumIdx i j))).1 + (1 : ℂ) • (b (Sum.inl (oddDiffIdx i j))).1
            rw [one_smul, one_smul, hv i, hv j, hv (oddSumIdx i j), hv (oddDiffIdx i j)]
            simpa [hij] using odd_eClass_mul hm φ hi hj) (Sum.inl j)]
        have h1 : (Sum.inl (oddSumIdx i j) : Fin (m + 1) ⊕ Unit) = Sum.inl j ↔
            i.val % 2 ≠ 0 ∧ j = j0 := by
          rw [Sum.inl.injEq, Fin.ext_iff, Fin.ext_iff, hj0_val]; dsimp only [oddSumIdx]
          split_ifs <;> omega
        have h2 : (Sum.inl (oddDiffIdx i j) : Fin (m + 1) ⊕ Unit) = Sum.inl j ↔
            i.val % 2 = 0 ∧ j = j0 := by
          rw [Sum.inl.injEq, Fin.ext_iff, Fin.ext_iff, hj0_val]; dsimp only [oddDiffIdx]
          split_ifs <;> omega
        by_cases hev : i.val % 2 = 0 <;> simp [h1, h2, hev]
  simp_rw [hdiag]; rw [Finset.sum_ite_eq' Finset.univ j0]; simp; norm_num

private theorem odd_traces_and_gram {m : ℕ} [NeZero (2 * m + 1)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m + 1) →* ℂˣ) (hφ : φ ≠ 1)
    (b : Module.Basis (Fin (m + 1) ⊕ Unit) ℂ (phiIdeal (qLeZ (2 * m + 1)) φ))
    (hv : ∀ i : Fin (m + 1),
      (b (Sum.inl i)).1 = eClass φ ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1))))
    (hw : (b (Sum.inr ())).1 = eXa φ) :
    gramMatrix (centerConj (QuaternionGroup (2 * m + 1))) (fun x ↦ (b x).1) =
      Matrix.fromBlocks
        (Matrix.of fun i j : Fin (m + 1) ↦
          if i = 0 ∧ j = 0 then ((m + 2 : ℕ) : ℂ) else if i = 0 ∨ j = 0 then (3 : ℂ)
          else if i = j then (((2 * m + 1) + 6 : ℕ) : ℂ) else (6 : ℂ))
        0 0 (Matrix.of fun _ _ : Unit ↦ 2 * ((2 * m + 1 : ℕ) : ℂ) ^ 2) := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  have hv0 : (b (Sum.inl 0)).1 = eClass φ 0 := by simpa using hv 0
  have htr_v0 : qTr (b (Sum.inl 0)).1 = ((m + 2 : ℕ) : ℂ) := by
    rw [hv0, eClass_zero, qTr_centralIdempotent φ b, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_unique]
  have htr_w : qTr (b (Sum.inr ())).1 = 0 := by
    rw [qTr, trace_lmul_of_basis_phiIdeal (qLeZ _) φ b (b (Sum.inr ())).2, Fintype.sum_sum_type,
      Fintype.sum_unique (ι := Unit), show (default : Unit) = () from rfl]
    have hunit : b.repr ⟨(b (Sum.inr ())).1 * (b (Sum.inr ())).1,
        mul_mem_phiIdeal_left (qLeZ _) φ (b (Sum.inr ())).2 (b (Sum.inr ())).1⟩ (Sum.inr ()) =
        0 := by
      have hsum : ∀ s : Finset (Fin (m + 1)),
          b.repr (∑ i ∈ s, b (Sum.inl i)) (Sum.inr ()) = 0 := by
        intro s; induction s using Finset.cons_induction with
        | empty => rw [Finset.sum_empty, b.repr.map_zero, Finsupp.zero_apply]
        | cons x s hx ih =>
          rw [Finset.sum_cons, b.repr.map_add, Finsupp.add_apply, b.repr_self, ih, add_zero]
          simp
      rw [show (⟨(b (Sum.inr ())).1 * (b (Sum.inr ())).1,
            mul_mem_phiIdeal_left (qLeZ _) φ (b (Sum.inr ())).2 (b (Sum.inr ())).1⟩ :
            phiIdeal (qLeZ _) φ) = (-(2 * m + 1 : ℂ)) • ∑ i : Fin (m + 1), b (Sum.inl i) from
          Subtype.ext (by
            change (b (Sum.inr ())).1 * (b (Sum.inr ())).1 = _
            rw [SetLike.val_smul, AddSubmonoidClass.coe_finsetSum, hw]
            simpa only [hv] using odd_w_mul_w hm φ hφ),
        b.repr.map_smul, Finsupp.smul_apply, hsum, smul_zero]
    have hfin : ∀ j : Fin (m + 1),
        b.repr ⟨(b (Sum.inr ())).1 * (b (Sum.inl j)).1,
          mul_mem_phiIdeal_left (qLeZ _) φ (b (Sum.inr ())).2 (b (Sum.inl j)).1⟩ (Sum.inl j) =
          0 := fun j ↦ by
      by_cases hj : j = 0
      · subst hj; rw [basis_repr_of_coe_eq_single b (j := Sum.inr ()) (c := 1) (by
          change (b (Sum.inr ())).1 * (b (Sum.inl 0)).1 = (1 : ℂ) • (b (Sum.inr ())).1
          rw [one_smul, qCenter_mul_comm, hv0, eClass_zero_mul φ (b (Sum.inr ())).2]) (Sum.inl 0)]
        simp
      · rw [basis_repr_of_coe_eq_single b (j := Sum.inr ()) (c := 2) (by
          change (b (Sum.inr ())).1 * (b (Sum.inl j)).1 = (2 : ℂ) • (b (Sum.inr ())).1
          rw [qCenter_mul_comm, hv j, hw]; exact odd_eClass_mul_w hm φ hj) (Sum.inl j)]; simp
    simp [hunit, hfin]
  have htr_vi : ∀ i : Fin (m + 1), i ≠ 0 → qTr (b (Sum.inl i)).1 = 3 :=
    fun i hi ↦ odd_trace_vi hm φ b hv hw hi
  have hvw : ∀ i : Fin (m + 1), qTr ((b (Sum.inl i)).1 * (b (Sum.inr ())).1) = 0 := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; rw [hv0, eClass_zero_mul φ (b (Sum.inr ())).2, htr_w]
    · rw [hv i, hw, odd_eClass_mul_w hm φ hi, ← hw, qTr_smul, htr_w, mul_zero]
  have hconj_v : ∀ i : Fin (m + 1),
      centerConj (QuaternionGroup (2 * m + 1)) (b (Sum.inl i)).1 = (b (Sum.inl i)).1 :=
    fun i ↦ by rw [hv i, centerConj_eClass]
  have hconj_w : centerConj (QuaternionGroup (2 * m + 1)) (b (Sum.inr ())).1 =
      -(b (Sum.inr ())).1 := by
    rw [hw, eXa, centerConj_mul, centerConj_centralIdempotent, centerConj_classSumCenter,
      show (ConjClasses.mk (xa (0 : ZMod (2 * (2 * m + 1)))))⁻¹ =
          zMulClass (qLeZ _) (zGen (2 * m + 1) hn) (ConjClasses.mk (xa 0)) by
        rw [ConjClasses.inv_mk, inv_xa, zero_add, zMulClass_mk]
        change ConjClasses.mk (xa _) = ConjClasses.mk (a ((2 * m + 1 : ℕ) : _) * xa 0)
        rw [QuaternionGroup.a_mul_xa, zero_sub, neg_natCast_n],
      centralIdempotent_mul_classSumCenter_zMulClass, phi_zGen_eq_neg_one hn φ hφ, neg_one_smul]
  ext (i | u) (j | v)
  · simp only [gramMatrix_apply, Matrix.fromBlocks_apply₁₁, qTr_eq_traceForm, hconj_v]
    by_cases hi : i = 0 <;> by_cases hj : j = 0
    · subst hi hj
      rw [hv0, eClass_zero, centralIdempotent_mul_self, ← eClass_zero, ← hv0, htr_v0]; simp
    · subst hi; rw [hv0, eClass_zero_mul φ (b (Sum.inl j)).2, htr_vi j hj]; simp [hj]
    · subst hj; rw [qCenter_mul_comm, hv0, eClass_zero_mul φ (b (Sum.inl i)).2, htr_vi i hi]
      simp [hi]
    · by_cases hij : i = j
      · subst hij
        rw [show (b (Sum.inl i)).1 * (b (Sum.inl i)).1 =
            (b (Sum.inl (oddSumIdx i i))).1 + (2 : ℂ) • (b (Sum.inl 0)).1 by
            rw [hv i, hv (oddSumIdx i i), hv0]; simpa using odd_eClass_mul hm φ hi hi,
          qTr_add, qTr_smul, htr_vi _ (oddSumIdx_ne_zero hi hi), htr_v0]
        simp only [Matrix.of_apply, hi, and_false, or_self, ↓reduceIte]; push_cast; ring
      · rw [show (b (Sum.inl i)).1 * (b (Sum.inl j)).1 =
            (b (Sum.inl (oddSumIdx i j))).1 + (b (Sum.inl (oddDiffIdx i j))).1 by
            rw [hv i, hv j, hv (oddSumIdx i j), hv (oddDiffIdx i j)]
            simpa [hij] using odd_eClass_mul hm φ hi hj,
          qTr_add, htr_vi _ (oddSumIdx_ne_zero hi hj), htr_vi _ (oddDiffIdx_ne_zero hij)]
        simp only [Matrix.of_apply, hi, hj, and_false, or_self, hij, ↓reduceIte]; norm_num
  · cases v; simp only [gramMatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply,
      qTr_eq_traceForm, hconj_v, hvw]
  · cases u; simp only [gramMatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply,
      qTr_eq_traceForm, hconj_w, qTr_neg_mul]
    rw [qCenter_mul_comm, hvw, neg_zero]
  · cases u; cases v
    simp only [gramMatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.of_apply, qTr_eq_traceForm,
      hconj_w, qTr_neg_mul]
    rw [hw, odd_w_mul_w hm φ hφ, qTr_smul, qTr_sum]; simp_rw [← hv]
    rw [fin_sum_const_of_ne (0 : Fin (m + 1)) _ (3 : ℂ) htr_vi, htr_v0]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul]; push_cast; ring

/-- For odd `n ≥ 2` and the nontrivial character `φ : Z(Q_{4n}) →* ℂˣ`,
`γ_φ(Q_{4n}) = 4 * n ^ ((n + 5) / 2)`. -/
theorem gammaPhi_quaternionGroup_of_odd {n : ℕ} [Finite (QuaternionGroup n)]
    (hn : 2 ≤ n) (hodd : Odd n)
    (φ : Subgroup.center (QuaternionGroup n) →* ℂˣ) (hφ : φ ≠ 1) :
    gammaPhi (le_refl (Subgroup.center (QuaternionGroup n))) φ =
      4 * (n : ℝ) ^ ((n + 5) / 2) := by
  obtain ⟨m, rfl⟩ := hodd
  have hm : 1 ≤ m := by omega
  have : NeZero (2 * m + 1) := ⟨by omega⟩
  let e0 := Equiv.ofBijective (oddOrbitMap m) (oddOrbitMap_bijective hm)
  let rep : ConjClasses (QuaternionGroup (2 * m + 1) ⧸ qSubZ (2 * m + 1)) →
      ConjClasses (QuaternionGroup (2 * m + 1)) := fun q ↦
    match e0.symm q with
    | Sum.inl i => ConjClasses.mk (a ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1))))
    | Sum.inr () => ConjClasses.mk (xa (0 : ZMod (2 * (2 * m + 1))))
  have hrep : ∀ q, qMap (2 * m + 1) (rep q) = q := fun q ↦ by
    rw [show qMap (2 * m + 1) (rep q) = oddOrbitMap m (e0.symm q) by
      dsimp only [rep]; rcases e0.symm q with i | ⟨⟩ <;> rfl]; exact e0.apply_symm_apply q
  have hrep_apply : ∀ x : Fin (m + 1) ⊕ Unit, rep (oddOrbitEquiv hm φ hφ x).1 = match x with
      | Sum.inl i => ConjClasses.mk (a ((2 * i.val : ℕ) : ZMod (2 * (2 * m + 1))))
      | Sum.inr () => ConjClasses.mk (xa (0 : ZMod (2 * (2 * m + 1)))) := fun x ↦ by
    dsimp only [rep]; rw [show e0.symm (oddOrbitEquiv hm φ hφ x).1 = x from e0.symm_apply_apply x]
  rw [gammaPhi_eq_gramDet_of_phiBasisOfReps φ (oddOrbitEquiv hm φ hφ) rep hrep,
    odd_traces_and_gram hm φ hφ (phiBasisOfReps φ (oddOrbitEquiv hm φ hφ) rep hrep)
      (fun i ↦ by rw [phiBasisOfReps_coe, phiBasisVec_apply, hrep_apply]; rfl)
      (by rw [phiBasisOfReps_coe, phiBasisVec_apply, hrep_apply]; rfl),
    Matrix.det_fromBlocks_zero₂₁, odd_block_det m, Matrix.det_unique]
  simp only [Matrix.of_apply, norm_mul, norm_pow, Complex.norm_natCast,
    show ‖(2 : ℂ)‖ = 2 by norm_num, show (2 * m + 1 + 5) / 2 = m + 3 by omega]
  ring

/-- For odd `n ≥ 2` and the nontrivial character `φ : Z(Q_{4n}) →* ℂˣ`,
`μ_φ(Q_{4n}) = n ^ 2`. -/
theorem muPhi_quaternionGroup_of_odd {n : ℕ} [Finite (QuaternionGroup n)]
    (hn : 2 ≤ n) (hodd : Odd n)
    (φ : Subgroup.center (QuaternionGroup n) →* ℂˣ) (hφ : φ ≠ 1) :
    muPhi (le_refl (Subgroup.center (QuaternionGroup n))) φ = (n : ℝ) ^ 2 := by
  rw [muPhi_def, gammaPhi_quaternionGroup_of_odd hn hodd φ hφ,
    cPhi_quaternionGroup_of_odd hn hodd φ hφ]
  push_cast
  have hne : (4 : ℝ) * (n : ℝ) ^ ((n + 1) / 2) ≠ 0 := by positivity
  rw [show (n + 5) / 2 = (n + 1) / 2 + 2 by obtain ⟨m, rfl⟩ := hodd; omega, pow_add]
  field_simp [hne]

end OddCase

/-! ### 4. Case 2: `n` even (`n ≥ 2`, `Even n`) -/

section EvenCase

open QuaternionGroup (a xa)

private theorem annZ_a_of_even {m : ℕ} (hm : 1 ≤ m) (i : ZMod (2 * (2 * m))) :
    annZ (qLeZ (2 * m)) (ConjClasses.mk (a i)) =
      if i = (m : ZMod (2 * (2 * m))) ∨ i = -(m : ZMod (2 * (2 * m)))
      then qSubZ (2 * m) else ⊥ := by
  have hn : 2 ≤ 2 * m := by omega
  have : NeZero (2 * (2 * m)) := ⟨by omega⟩
  have hiff : IsConj (a ((2 * m : ℕ) : ZMod (2 * (2 * m))) * a i) (a i) ↔
      i = (m : ZMod (2 * (2 * m))) ∨ i = -(m : ZMod (2 * (2 * m))) := by
    rw [QuaternionGroup.a_mul_a, isConj_comm, isConj_a_iff]
    constructor
    · rintro (h | h)
      · have := zmod_natCast_eq_imp (by omega : 2 * m < 2 * (2 * m)) (by omega : 0 < 2 * (2 * m))
          (by simpa using (show ((2 * m : ℕ) : ZMod (2 * (2 * m))) = 0 by
            linear_combination QuaternionGroup.a.inj h))
        omega
      · have h2 : ((2 * i.val + 2 * m : ℕ) : ZMod (2 * (2 * m))) = 0 := by
          have : ((2 * m : ℕ) : ZMod (2 * (2 * m))) + i + i = 0 := by
            linear_combination QuaternionGroup.a.inj h
          simpa [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, two_mul, add_assoc, add_comm,
            add_left_comm] using this
        obtain ⟨q, hq⟩ := (ZMod.natCast_eq_zero_iff _ _).mp h2
        have hqlt : 1 ≤ q ∧ q ≤ 2 := by have := i.val_lt; constructor <;> nlinarith
        rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
        · left; rw [← ZMod.natCast_zmod_val i, show i.val = m by omega]
        · right; exact zmod_eq_neg_of_add (by omega)
    · rintro (rfl | rfl)
      · right; congr 1; rw [← Nat.cast_add]; exact zmod_natCast_eq_neg_of_add (by omega)
      · right; congr 1
        have h2m : ((2 * m : ℕ) : ZMod (2 * (2 * m))) = (m : _) + (m : _) := by
          rw [← Nat.cast_add]; congr 1; omega
        linear_combination h2m
  split_ifs with h
  · refine le_antisymm (annZ_le _ _) fun g hg ↦ (mem_center_quaternionGroup_iff hn).mp hg |>.elim
      (by rintro rfl; exact Subgroup.one_mem _) (by rintro rfl; exact (mem_annZ_iff _ _).mpr ⟨hg, by
        rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj]; exact hiff.mpr h⟩)
  · ext g; rw [mem_annZ_iff, Subgroup.mem_bot]
    refine ⟨fun ⟨hg, hgC⟩ ↦ (mem_center_quaternionGroup_iff hn).mp hg |>.elim id fun h' ↦ by
      subst h'; exfalso; rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj] at hgC
      exact h (hiff.mp hgC),
      fun h' ↦ by subst h'; exact ⟨(qSubZ (2 * m)).one_mem, zMulClass_one _ _⟩⟩
private theorem annZ_xa_of_even {m : ℕ} (hm : 1 ≤ m) (i : ZMod (2 * (2 * m))) :
    annZ (qLeZ (2 * m)) (ConjClasses.mk (xa i)) = qSubZ (2 * m) := by
  have hn : 2 ≤ 2 * m := by omega
  refine le_antisymm (annZ_le _ _) fun g hg ↦ (mem_center_quaternionGroup_iff hn).mp hg |>.elim
    (by rintro rfl; exact Subgroup.one_mem _) fun h ↦ by
      subst h; refine (mem_annZ_iff _ _).mpr ⟨hg, ?_⟩
      rw [zMulClass_mk, ConjClasses.mk_eq_mk_iff_isConj, QuaternionGroup.a_mul_xa, isConj_xa_iff hn]
      exact ⟨i, rfl, by
        rw [map_sub, parityZMod_natCast, zmod2_natCast_even ⟨m, by omega⟩, sub_zero]⟩

/-- For even `n ≥ 2`, exactly `3` conjugacy-class `Z`-orbits (`K_{n/2}`, `K_{n+1}`, `K_{n+2}`)
have stabilizer `Z`, so `|I(Q_{4n} : Z)_Z| = 3`. -/
theorem orbitIndexCard_center_quaternionGroup_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    orbitIndexCard (le_refl (Subgroup.center (QuaternionGroup n)))
      (Subgroup.center (QuaternionGroup n)) = 3 := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  have hm : 1 ≤ m := by omega
  let f : Fin 3 → {q : ConjClasses (QuaternionGroup (2 * m) ⧸ qSubZ (2 * m)) //
      orbitAnnZ (qLeZ (2 * m)) q = qSubZ (2 * m)} := fun k ↦
    match k with
    | ⟨0, _⟩ => ⟨qMap (2 * m) (ConjClasses.mk (a (m : ZMod (2 * (2 * m))))), by
        rw [orbitAnnZ_map_mk, annZ_a_of_even hm]; simp⟩
    | ⟨1, _⟩ => ⟨qMap (2 * m) (ConjClasses.mk (xa (0 : ZMod (2 * (2 * m))))), by
        rw [orbitAnnZ_map_mk, annZ_xa_of_even hm]⟩
    | ⟨2, _⟩ => ⟨qMap (2 * m) (ConjClasses.mk (xa (1 : ZMod (2 * (2 * m))))), by
        rw [orbitAnnZ_map_mk, annZ_xa_of_even hm]⟩
  have hbij : Function.Bijective f := by
    have hpar_m : parityZMod (2 * m) ((2 * m : ℕ) : ZMod (2 * (2 * m))) = 0 := by
      rw [parityZMod_natCast, zmod2_natCast_even ⟨m, by omega⟩]
    have h01 : qMap (2 * m) (ConjClasses.mk (xa (0 : ZMod (2 * (2 * m))))) ≠
        qMap (2 * m) (ConjClasses.mk (xa 1)) := fun h ↦
      ((quot_mk_xa_eq_xa_iff hn 0 1).mp h).elim
        (fun h ↦ by rw [map_zero, map_one] at h; exact zero_ne_one h)
        (fun h ↦ by rw [map_sub, map_zero, hpar_m, sub_zero, map_one] at h; exact zero_ne_one h)
    constructor
    · intro x y hxy
      have hval := congrArg Subtype.val hxy
      fin_cases x <;> fin_cases y <;> first
        | rfl | exact (quot_mk_a_ne_xa hn _ _ hval).elim
        | exact (quot_mk_a_ne_xa hn _ _ hval.symm).elim
        | exact (h01 hval).elim | exact (h01 hval.symm).elim
    · rintro ⟨q, hq⟩
      obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ u
      have hq' : orbitAnnZ (qLeZ (2 * m)) (qMap (2 * m) (ConjClasses.mk g)) = qSubZ (2 * m) := by
        dsimp only [qMap]; rw [ConjClasses.map_mk]; exact hq
      suffices ∃ t : Fin 3, (f t).1 = qMap (2 * m) (ConjClasses.mk g) by
        obtain ⟨t, ht⟩ := this; exact ⟨t, Subtype.ext (ht.trans (ConjClasses.map_mk _ g))⟩
      cases g with
      | a k =>
        rw [orbitAnnZ_map_mk, annZ_a_of_even hm] at hq'
        have hk : k = (m : ZMod (2 * (2 * m))) ∨ k = -(m : ZMod (2 * (2 * m))) := by
          by_contra hnot; simp only [hnot, ↓reduceIte] at hq'; exact center_ne_bot hn hq'.symm
        refine ⟨0, (quot_mk_a_eq_a_iff hn _ _).mpr ?_⟩
        rcases hk with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      | xa k =>
        rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) (parityZMod (2 * m) k) with hp | hp
        · exact ⟨1, (quot_mk_xa_eq_xa_iff hn 0 k).mpr (Or.inl (by rw [map_zero, hp]))⟩
        · exact ⟨2, (quot_mk_xa_eq_xa_iff hn 1 k).mpr (Or.inl (by rw [map_one, hp]))⟩
  rw [orbitIndexCard_def, ← Nat.card_congr (Equiv.ofBijective f hbij),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For even `n ≥ 2`, `κ_Z(Q_{4n}) = 8`. -/
theorem kappa_center_quaternionGroup_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n) :
    kappa (le_refl (Subgroup.center (QuaternionGroup n)))
      (Subgroup.center (QuaternionGroup n)) = 8 := by
  have : NeZero n := ⟨by omega⟩
  rw [kappa_of_prime_card (qLeZ n) Nat.prime_two (natCard_center_quaternionGroup hn),
    orbitIndexCard_center_quaternionGroup_of_even hn heven]; norm_num
private noncomputable def evenOrbitMap {m : ℕ} (hm : 1 ≤ m) (φ : qSubZ (2 * m) →* ℂˣ) :
    Fin m → {q : ConjClasses (QuaternionGroup (2 * m) ⧸ qSubZ (2 * m)) //
      orbitAnnZ (qLeZ (2 * m)) q ≤ centralKer (qLeZ (2 * m)) φ} :=
  fun i ↦ ⟨qMap (2 * m) (ConjClasses.mk (a (i.val : ZMod (2 * (2 * m))))), by
    rw [orbitAnnZ_map_mk, annZ_a_of_even hm, ite_eq_right_iff.mpr fun h ↦ False.elim <| h.elim
      (fun h ↦ by have := zmod_natCast_eq_imp (by omega) (by omega) h; omega)
      (fun h ↦ by have := zmod_natCast_eq_neg_imp (by omega) h; omega)]
    exact bot_le⟩
private theorem evenOrbitMap_bijective {m : ℕ} (hm : 1 ≤ m) (φ : qSubZ (2 * m) →* ℂˣ)
    (hφ : φ ≠ 1) : Function.Bijective (evenOrbitMap hm φ) := by
  have hn : 2 ≤ 2 * m := by omega
  have : NeZero (2 * (2 * m)) := ⟨by omega⟩
  constructor
  · intro i j hij; apply Fin.ext
    rcases (quot_mk_a_eq_a_iff hn _ _).mp (congrArg Subtype.val hij) with h | h | h | h
    · exact (zmod_natCast_eq_imp (by omega) (by omega) h).symm
    · have := zmod_natCast_eq_neg_imp (by omega) h; omega
    · rw [← Nat.cast_add] at h; have := zmod_natCast_eq_imp (by omega) (by omega) h; omega
    · rw [← Nat.cast_add] at h; have := zmod_natCast_eq_neg_imp (by omega) h; omega
  · rintro ⟨q, hq⟩
    obtain ⟨u, rfl⟩ := ConjClasses.exists_rep q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ u
    have hq' : orbitAnnZ (qLeZ (2 * m)) (qMap (2 * m) (ConjClasses.mk g)) = ⊥ := by
      dsimp only [qMap]; rw [ConjClasses.map_mk]
      exact le_bot_iff.mp (hq.trans (centralKer_quaternionGroup_eq_bot hn φ hφ).le)
    suffices ∃ i : Fin m, (evenOrbitMap hm φ i).1 = qMap (2 * m) (ConjClasses.mk g) by
      obtain ⟨i, hi⟩ := this; exact ⟨i, Subtype.ext (hi.trans (ConjClasses.map_mk _ g))⟩
    cases g with
    | xa k => rw [orbitAnnZ_map_mk, annZ_xa_of_even hm] at hq'; exact (center_ne_bot hn hq').elim
    | a k =>
      rw [orbitAnnZ_map_mk, annZ_a_of_even hm] at hq'
      have hnot : ¬ (k = (m : ZMod (2 * (2 * m))) ∨ k = -(m : ZMod (2 * (2 * m)))) := fun h ↦ by
        simp only [h, ↓reduceIte] at hq'; exact center_ne_bot hn hq'
      have hklt : k.val < 2 * (2 * m) := k.val_lt
      have hk_ne_m : k.val ≠ m := fun h ↦ hnot (Or.inl (by rw [← ZMod.natCast_zmod_val k, h]))
      have hk_ne_3m : k.val ≠ 3 * m := fun h ↦ hnot (Or.inr (zmod_eq_neg_of_add (by omega)))
      by_cases h1 : k.val < m
      · exact ⟨⟨k.val, h1⟩, by
          change qMap (2 * m) (ConjClasses.mk (a _)) = _; rw [ZMod.natCast_zmod_val]⟩
      · by_cases h2 : k.val < 2 * m
        · exact ⟨⟨2 * m - k.val, by omega⟩, (quot_mk_a_eq_a_iff hn _ _).mpr (Or.inr (Or.inr
            (Or.inr <| by rw [← Nat.cast_add]; exact zmod_eq_neg_of_add (by dsimp only; omega))))⟩
        · by_cases h3 : k.val < 3 * m
          · exact ⟨⟨k.val - 2 * m, by omega⟩, (quot_mk_a_eq_a_iff hn _ _).mpr (Or.inr (Or.inr
              (Or.inl <| by
                rw [← Nat.cast_add, show 2 * m + (k.val - 2 * m) = k.val by omega,
                  ZMod.natCast_zmod_val])))⟩
          · exact ⟨⟨4 * m - k.val, by omega⟩, (quot_mk_a_eq_a_iff hn _ _).mpr
              (Or.inr (Or.inl (zmod_eq_neg_of_add (by dsimp only; omega))))⟩

/-- For even `n ≥ 2` and the nontrivial character `φ : Z(Q_{4n}) →* ℂˣ`,
`c_φ(Q_{4n}) = 2 ^ (n / 2 + 1) * (n / 2) ^ (n / 2)`. -/
theorem cPhi_quaternionGroup_of_even {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (φ : Subgroup.center (QuaternionGroup n) →* ℂˣ) (hφ : φ ≠ 1) :
    cPhi (le_refl (Subgroup.center (QuaternionGroup n))) φ =
      2 ^ (n / 2 + 1) * (n / 2) ^ (n / 2) := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  have hm : 1 ≤ m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  let _ : Fintype {q : ConjClasses (QuaternionGroup (2 * m) ⧸ qSubZ (2 * m)) //
      orbitAnnZ (qLeZ _) q ≤ centralKer (qLeZ _) φ} := Fintype.ofFinite _
  let e := Equiv.ofBijective (evenOrbitMap hm φ) (evenOrbitMap_bijective hm φ hφ)
  have hann : ∀ i : Fin m, orbitAnnZ (qLeZ (2 * m)) (e i).1 = ⊥ := fun i ↦
    le_bot_iff.mp ((e i).2.trans (centralKer_quaternionGroup_eq_bot hn φ hφ).le)
  rw [cPhi_eq_prod, ← Fintype.prod_equiv e
    (fun i ↦ orbitCentralizerCard (qLeZ _) (e i).1 /
      (Nat.card (qSubZ (2 * m)) / Nat.card (orbitAnnZ (qLeZ _) (e i).1))) _ (fun _ ↦ rfl)]
  simp_rw [cPhi_factor_bot hn (hann _)]
  rw [fin_prod_const_of_ne (⟨0, hm⟩ : Fin m) _ (2 * m) fun i hi ↦ by
      have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
      have ⟨ha0, han⟩ := zmod_natCast_ne_zero_and_n hn (k := i.val) (by omega) (by omega) (by omega)
      change orbitCentralizerCard (qLeZ _) (qMap (2 * m) (ConjClasses.mk (a _))) / 2 = 2 * m
      rw [orbitCentralizerCard_a_of_ne hn ha0 han]; omega,
    show orbitCentralizerCard (qLeZ _) (e ⟨0, hm⟩).1 / 2 = 4 * m by
      change orbitCentralizerCard (qLeZ _) (qMap (2 * m) (ConjClasses.mk (a _))) / 2 = 4 * m
      rw [Nat.cast_zero, orbitCentralizerCard_a_zero]; omega,
    Nat.mul_div_cancel_left m (by omega : 0 < 2), mul_pow]
  rw [show 4 * m * (2 ^ (m - 1) * m ^ (m - 1)) = 2 ^ (m - 1 + 2) * m ^ (m - 1 + 1) by
      rw [pow_add, pow_succ]; ring,
    show m - 1 + 2 = m + 1 by omega, show m - 1 + 1 = m by omega]
private theorem even_eClass_m_eq_zero {m : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m) →* ℂˣ) (hφ : φ ≠ 1) : eClass φ (m : ZMod (2 * (2 * m))) = 0 := by
  have hneg := eClass_n_sub (by omega : 2 ≤ 2 * m) φ hφ (m : ZMod (2 * (2 * m)))
  rw [zmod_sub_natCast (by omega : m ≤ 2 * m), show 2 * m - m = m by omega] at hneg
  exact (smul_eq_zero.mp (show (2 : ℂ) • eClass φ (m : ZMod (2 * (2 * m))) = 0 by
    rw [two_smul]; conv_lhs => rhs; rw [hneg]
    exact add_neg_cancel _)).resolve_left two_ne_zero
private theorem even_eClass_mul {m : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m) →* ℂˣ) {i j : Fin m} (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    eClass φ (i.val : ZMod (2 * (2 * m))) * eClass φ (j.val : ZMod (2 * (2 * m))) =
      eClass φ ((i.val + j.val : ℕ) : ZMod (2 * (2 * m))) +
        if i = j then (2 : ℂ) • eClass φ 0
        else eClass φ ((if i.val < j.val then j.val - i.val else i.val - j.val : ℕ) :
          ZMod (2 * (2 * m))) := by
  have hn : 2 ≤ 2 * m := by omega
  have ⟨hi0, hin⟩ := zmod_natCast_ne_zero_and_n hn (k := i.val) (by omega) (by omega) (by omega)
  have ⟨hj0, hjn⟩ := zmod_natCast_ne_zero_and_n hn (k := j.val) (by omega) (by omega) (by omega)
  have ⟨hs0, hsn⟩ :=
    zmod_natCast_ne_zero_and_n hn (k := i.val + j.val) (by omega) (by omega) (by omega)
  rw [Nat.cast_add] at hs0 hsn
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]; rw [eClass_mul_self hn φ hi0 hin hs0 hsn, Nat.cast_add]
  · have ⟨hd0, hdn⟩ := zmod_sub_ne_zero_and_n hn (u := i.val) (v := j.val) (by omega) (by omega)
      (fun h ↦ hij (Fin.ext h))
    simp only [hij, ↓reduceIte]
    rw [eClass_mul_ne hn φ hi0 hin hj0 hjn hs0 hsn hd0 hdn, Nat.cast_add, eClass_sub_nat]
private theorem even_repr_eClass {m : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m) →* ℂˣ) (hφ : φ ≠ 1)
    (b : Module.Basis (Fin m) ℂ (phiIdeal (qLeZ (2 * m)) φ))
    (hv : ∀ i : Fin m, (b i).1 = eClass φ (i.val : ZMod (2 * (2 * m))))
    (k : ℕ) (hk : k < 2 * m) (j : Fin m) :
    b.repr ⟨eClass φ (k : ZMod (2 * (2 * m))),
        centralIdempotent_mul_mem_phiIdeal (qLeZ _) φ _⟩ j =
      if k < m then (if k = j.val then 1 else 0)
      else if k = m then 0 else if 2 * m - k = j.val then -1 else 0 := by
  have hn : 2 ≤ 2 * m := by omega
  by_cases h1 : k < m
  · rw [basis_repr_of_coe_eq_single b (j := ⟨k, h1⟩) (c := 1)
      (by change eClass φ _ = (1 : ℂ) • (b ⟨k, h1⟩).1; rw [one_smul, hv]) j]
    simp [h1, Fin.ext_iff]
  · by_cases h2 : k = m
    · rw [show (⟨eClass φ (k : ZMod (2 * (2 * m))),
          centralIdempotent_mul_mem_phiIdeal (qLeZ _) φ _⟩ : phiIdeal (qLeZ _) φ) = 0 from
          Subtype.ext (by subst h2; exact even_eClass_m_eq_zero hm φ hφ),
        b.repr.map_zero, Finsupp.zero_apply]; simp [h2]
    · rw [basis_repr_of_coe_eq_single b (j := ⟨2 * m - k, by omega⟩) (c := -1)
        (by change eClass φ _ = (-1 : ℂ) • (b ⟨2 * m - k, by omega⟩).1
            rw [show (k : ZMod (2 * (2 * m))) = ((2 * m : ℕ) : _) - ((2 * m - k : ℕ) : _) by
                rw [zmod_sub_natCast (by omega), show 2 * m - (2 * m - k) = k by omega],
              eClass_n_sub hn φ hφ, neg_one_smul, hv]) j]; simp [h1, h2, Fin.ext_iff]
private theorem even_trace_vi {m : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m) →* ℂˣ) (hφ : φ ≠ 1)
    (b : Module.Basis (Fin m) ℂ (phiIdeal (qLeZ (2 * m)) φ))
    (hv : ∀ i : Fin m, (b i).1 = eClass φ (i.val : ZMod (2 * (2 * m))))
    {i : Fin m} (hi : i.val ≠ 0) : qTr (b i).1 = 0 := by
  let z0 : Fin m := ⟨0, hm⟩
  have hv0 : (b z0).1 = eClass φ 0 := by simpa [z0] using hv z0
  have hmem : ∀ k : ℕ, eClass φ (k : ZMod (2 * (2 * m))) ∈ phiIdeal (qLeZ (2 * m)) φ :=
    fun k ↦ centralIdempotent_mul_mem_phiIdeal (qLeZ _) φ _
  rw [qTr, trace_lmul_of_basis_phiIdeal (qLeZ _) φ b (b i).2]
  have hdiag : ∀ j : Fin m,
      b.repr ⟨(b i).1 * (b j).1, mul_mem_phiIdeal_left (qLeZ _) φ (b i).2 (b j).1⟩ j =
        (if 2 * j.val + i.val = 2 * m then (-1 : ℂ) else 0) +
        (if 2 * j.val = i.val then (1 : ℂ) else 0) := fun j ↦ by
    by_cases hj : j.val = 0
    · obtain rfl : j = z0 := Fin.ext hj
      rw [basis_repr_of_coe_eq_single b (j := i) (c := 1) (by
        change (b i).1 * (b z0).1 = (1 : ℂ) • (b i).1
        rw [one_smul, qCenter_mul_comm, hv0, eClass_zero_mul φ (b i).2]) z0]
      simp [show i ≠ z0 from fun h ↦ hi (congrArg Fin.val h),
        show 2 * z0.val + i.val ≠ 2 * m by dsimp only [z0]; omega,
        show 2 * z0.val ≠ i.val by dsimp only [z0]; omega]
    · by_cases hij : i = j
      · subst hij
        rw [show (⟨(b i).1 * (b i).1, mul_mem_phiIdeal_left (qLeZ _) φ (b i).2 (b i).1⟩ :
            phiIdeal (qLeZ _) φ) = ⟨eClass φ ((i.val + i.val : ℕ) : _), hmem _⟩ + (2 : ℂ) • b z0
          from Subtype.ext (by
            change (b i).1 * (b i).1 = eClass φ ((i.val + i.val : ℕ) : _) + (2 : ℂ) • (b z0).1
            rw [hv i, hv0]; simpa using even_eClass_mul hm φ hi hi),
          b.repr.map_add, Finsupp.add_apply, b.repr.map_smul, b.repr_self, Finsupp.smul_apply,
          Finsupp.single_apply, smul_eq_mul,
          even_repr_eClass hm φ hφ b hv (i.val + i.val) (by omega) i]
        simp only [show z0 ≠ i from fun h ↦ hi (congrArg Fin.val h).symm,
          show 2 * i.val ≠ i.val by omega, ↓reduceIte, mul_zero]
        congr 1; split_ifs <;> first | rfl | omega
      · let d : ℕ := if i.val < j.val then j.val - i.val else i.val - j.val
        rw [show (⟨(b i).1 * (b j).1, mul_mem_phiIdeal_left (qLeZ _) φ (b i).2 (b j).1⟩ :
            phiIdeal (qLeZ _) φ) = ⟨eClass φ ((i.val + j.val : ℕ) : _), hmem _⟩ +
              ⟨eClass φ (d : _), hmem d⟩ from Subtype.ext (by
            change (b i).1 * (b j).1 = eClass φ ((i.val + j.val : ℕ) : _) + eClass φ (d : _)
            rw [hv i, hv j]; simpa [hij, d] using even_eClass_mul hm φ hi hj),
          b.repr.map_add, Finsupp.add_apply,
          even_repr_eClass hm φ hφ b hv (i.val + j.val) (by omega) j,
          even_repr_eClass hm φ hφ b hv d (by dsimp only [d]; split_ifs <;> omega) j]
        congr 1
        · split_ifs <;> first | rfl | omega
        · simp [show d < m by dsimp only [d]; split_ifs <;> omega,
            show d = j.val ↔ 2 * j.val = i.val by dsimp only [d]; split_ifs <;> omega]
  simp_rw [hdiag]; rw [Finset.sum_add_distrib]
  by_cases hev : i.val % 2 = 0
  · let j1 : Fin m := ⟨m - i.val / 2, by omega⟩; let j2 : Fin m := ⟨i.val / 2, by omega⟩
    have h1 : ∀ j : Fin m, (2 * j.val + i.val = 2 * m) ↔ j = j1 := fun j ↦ by
      rw [Fin.ext_iff]; dsimp only [j1]; omega
    have h2 : ∀ j : Fin m, (2 * j.val = i.val) ↔ j = j2 := fun j ↦ by
      rw [Fin.ext_iff]; dsimp only [j2]; omega
    simp [h1, h2]
  · rw [Finset.sum_eq_zero (fun j _ ↦ by simp [show 2 * j.val + i.val ≠ 2 * m by omega]),
      Finset.sum_eq_zero (fun j _ ↦ by simp [show 2 * j.val ≠ i.val by omega]), add_zero]
private theorem even_traces_and_gram {m : ℕ} [NeZero (2 * m)] (hm : 1 ≤ m)
    (φ : qSubZ (2 * m) →* ℂˣ) (hφ : φ ≠ 1)
    (b : Module.Basis (Fin m) ℂ (phiIdeal (qLeZ (2 * m)) φ))
    (hv : ∀ i : Fin m, (b i).1 = eClass φ (i.val : ZMod (2 * (2 * m)))) :
    gramMatrix (centerConj (QuaternionGroup (2 * m))) (fun i ↦ (b i).1) =
      Matrix.diagonal (fun i : Fin m ↦ if i.val = 0 then (m : ℂ) else (2 * m : ℂ)) := by
  have hn : 2 ≤ 2 * m := by omega
  let z0 : Fin m := ⟨0, hm⟩
  have hv0 : (b z0).1 = eClass φ 0 := by simpa [z0] using hv z0
  have htr_v0 : qTr (b z0).1 = (m : ℂ) := by
    rw [hv0, eClass_zero, qTr_centralIdempotent φ b, Fintype.card_fin]
  have htr_vi : ∀ i : Fin m, i.val ≠ 0 → qTr (b i).1 = 0 := fun i hi ↦ even_trace_vi hm φ hφ b hv hi
  have htr_eClass : ∀ k : ℕ, 0 < k → k < 2 * m →
      qTr (eClass φ (k : ZMod (2 * (2 * m)))) = 0 := fun k hk1 hk2 ↦ by
    by_cases h1 : k < m
    · rw [← hv ⟨k, h1⟩]; exact htr_vi ⟨k, h1⟩ (by dsimp only; omega)
    · by_cases h2 : k = m
      · subst h2; rw [even_eClass_m_eq_zero hm φ hφ, qTr_zero]
      · rw [show (k : ZMod (2 * (2 * m))) = ((2 * m : ℕ) : _) - ((2 * m - k : ℕ) : _) by
          rw [zmod_sub_natCast (by omega), show 2 * m - (2 * m - k) = k by omega],
          eClass_n_sub hn φ hφ, ← hv ⟨2 * m - k, by omega⟩, qTr_neg,
          htr_vi ⟨2 * m - k, by omega⟩ (by dsimp only; omega), neg_zero]
  ext i j
  simp only [gramMatrix_apply, qTr_eq_traceForm, Matrix.diagonal_apply]
  rw [show centerConj (QuaternionGroup (2 * m)) (b i).1 = (b i).1 by rw [hv i, centerConj_eClass]]
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · obtain rfl : i = z0 := Fin.ext hi; obtain rfl : j = z0 := Fin.ext hj
    rw [hv0, eClass_zero, centralIdempotent_mul_self, ← eClass_zero, ← hv0, htr_v0]; simp [z0]
  · obtain rfl : i = z0 := Fin.ext hi; rw [hv0, eClass_zero_mul φ (b j).2, htr_vi j hj]
    simp [show z0 ≠ j from fun h ↦ hj (congrArg Fin.val h).symm]
  · obtain rfl : j = z0 := Fin.ext hj
    rw [qCenter_mul_comm, hv0, eClass_zero_mul φ (b i).2, htr_vi i hi]
    simp [show i ≠ z0 from fun h ↦ hi (congrArg Fin.val h)]
  · rw [hv i, hv j, even_eClass_mul hm φ hi hj, qTr_add,
      htr_eClass (i.val + j.val) (by omega) (by omega), zero_add]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [qTr_smul, ← hv0, htr_v0]; simp [hi]
    · have hijv : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      simp only [hij, ↓reduceIte]
      exact htr_eClass _ (by split_ifs <;> omega) (by split_ifs <;> omega)

/-- For even `n ≥ 2` and the nontrivial character `φ : Z(Q_{4n}) →* ℂˣ`,
`γ_φ(Q_{4n}) = 2 ^ (n / 2 - 1) * (n / 2) ^ (n / 2)`. -/
theorem gammaPhi_quaternionGroup_of_even {n : ℕ} [Finite (QuaternionGroup n)]
    (hn : 2 ≤ n) (heven : Even n)
    (φ : Subgroup.center (QuaternionGroup n) →* ℂˣ) (hφ : φ ≠ 1) :
    gammaPhi (le_refl (Subgroup.center (QuaternionGroup n))) φ =
      (2 : ℝ) ^ (n / 2 - 1) * ((n / 2 : ℕ) : ℝ) ^ (n / 2) := by
  classical
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  have hm : 1 ≤ m := by omega
  have : NeZero (2 * m) := ⟨by omega⟩
  let e := Equiv.ofBijective (evenOrbitMap hm φ) (evenOrbitMap_bijective hm φ hφ)
  let rep : ConjClasses (QuaternionGroup (2 * m) ⧸ qSubZ (2 * m)) →
      ConjClasses (QuaternionGroup (2 * m)) := fun q ↦
    if hq : orbitAnnZ (qLeZ (2 * m)) q ≤ centralKer (qLeZ (2 * m)) φ then
      ConjClasses.mk (a ((e.symm ⟨q, hq⟩).val : ZMod (2 * (2 * m))))
    else orbitRep (qLeZ (2 * m)) q
  have hrep : ∀ q, qMap (2 * m) (rep q) = q := fun q ↦ by
    dsimp only [rep]; split_ifs with hq
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨q, hq⟩)
    · exact map_mk_orbitRep (qLeZ _) q
  have hv : ∀ i : Fin m,
      (phiBasisOfReps φ e rep hrep i).1 = eClass φ (i.val : ZMod (2 * (2 * m))) := fun i ↦ by
    rw [phiBasisOfReps_coe, phiBasisVec_apply]; dsimp only [rep]
    simp only [(e i).2, ↓reduceDIte, show e.symm ⟨(e i).1, (e i).2⟩ = i from e.symm_apply_apply i]
    rfl
  rw [gammaPhi_eq_gramDet_of_phiBasisOfReps φ e rep hrep,
    even_traces_and_gram hm φ hφ (phiBasisOfReps φ e rep hrep) hv, Matrix.det_diagonal,
    fin_prod_const_of_ne (⟨0, hm⟩ : Fin m) _ (2 * m : ℂ) fun i hi ↦ by
      simp [show i.val ≠ 0 from fun h ↦ hi (Fin.ext h)]]
  simp only [↓reduceIte, Nat.mul_div_cancel_left m (by omega : 0 < 2), norm_mul, norm_pow,
    Complex.norm_natCast, show ‖(2 : ℂ)‖ = 2 by norm_num]
  rw [mul_pow, show (m : ℝ) * ((2 : ℝ) ^ (m - 1) * (m : ℝ) ^ (m - 1)) =
    (2 : ℝ) ^ (m - 1) * (m : ℝ) ^ (m - 1 + 1) by rw [pow_succ]; ring,
    show m - 1 + 1 = m by omega]

/-- For even `n ≥ 2` and the nontrivial character `φ : Z(Q_{4n}) →* ℂˣ`,
`μ_φ(Q_{4n}) = 1 / 4`. -/
theorem muPhi_quaternionGroup_of_even {n : ℕ} [Finite (QuaternionGroup n)]
    (hn : 2 ≤ n) (heven : Even n)
    (φ : Subgroup.center (QuaternionGroup n) →* ℂˣ) (hφ : φ ≠ 1) :
    muPhi (le_refl (Subgroup.center (QuaternionGroup n))) φ = 1 / 4 := by
  rw [muPhi_def, gammaPhi_quaternionGroup_of_even hn heven φ hφ,
    cPhi_quaternionGroup_of_even hn heven φ hφ]
  push_cast; have hm : 1 ≤ n / 2 := by omega
  have h1 : ((n / 2 : ℕ) : ℝ) ^ (n / 2) ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ (n / 2 - 1) ≠ 0 := by positivity
  rw [show n / 2 + 1 = (n / 2 - 1) + 2 by omega, pow_add]; field_simp [h1, h2]; norm_num

end EvenCase

end Papers.arxiv_2408_16242
