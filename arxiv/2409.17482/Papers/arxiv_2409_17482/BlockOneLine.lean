module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junyao Pan, "On a conjecture about pattern
   avoidance of cycle permutations", arXiv:2409.17482, https://arxiv.org/abs/2409.17482v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17482.BlockWords

/-!
# One-Line `2431`-Avoidance Preservation under Block Expansion (Lemma 2.2)

Proves `expandCycleWord_oneLine_avoids_perm2431`, showing that the block-expansion map
`expandCycleWord` from `Papers.arxiv_2409_17482.BlockWords` preserves `2431`-avoidance in
one-line notation whenever `u` avoids `2431` in one-line notation and `1324` across all cyclic
shifts.

## Main declarations

- `Papers.arxiv_2409_17482.expandCycleWord_oneLine_avoids_perm2431`: one-line `2431`-avoidance
  for `expandCycleWord`.

## Source correspondence

`main.tex` (`arXiv:2409.17482v1`):
- Section 2 (Lemma 2.2 `\label{pan2-1}`, inverse direction preserving one-line `2431`-avoidance).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17482

open Equiv Equiv.Perm

private lemma finRotate_mk_lt_b {n k : ℕ} (hk : k + 1 < n) :
    finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  ext
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_of_lt (n := m) (k := k) (by omega))

private lemma finRotate_mk_last_b {n : ℕ} (hn : 0 < n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, hn⟩ := by
  ext
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_last (n := m))

section ExpandConjugateValues

private lemma expandCycleWord_conj_zero {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    ((expandCycleWord hj hjn u hu0 * finRotate n *
      (expandCycleWord hj hjn u hu0)⁻¹) ⟨0, by omega⟩).val =
      ((u * finRotate (j - 1) * u⁻¹) ⟨0, by omega⟩).val + (n - j + 1) := by
  let w := expandCycleWord hj hjn u hu0
  let m : ℕ := n - j + 1
  let τ : Perm (Fin (j - 1)) := u * finRotate (j - 1) * u⁻¹
  let σ : Perm (Fin n) := w * finRotate n * w⁻¹
  have h0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ := expandCycleWord_zero hj hjn u hu0
  have h1 : w ⟨1, by omega⟩ = ⟨(u ⟨1, by omega⟩).val + m, by
      have := (u ⟨1, by omega⟩).isLt; omega⟩ :=
    expandCycleWord_lt hj hjn u hu0 ⟨1, by omega⟩ (by dsimp; omega)
  have ht0 : τ ⟨0, by omega⟩ = u ⟨1, by omega⟩ := by
    have hk : τ (u ⟨0, by omega⟩) = u (finRotate (j - 1) ⟨0, by omega⟩) := by
      simp only [τ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
    rw [hu0, finRotate_mk_lt_b (by omega)] at hk
    exact hk
  have hkw : σ (w ⟨0, by omega⟩) = w (finRotate n ⟨0, by omega⟩) := by
    simp only [σ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  rw [h0, finRotate_mk_lt_b (by omega), h1] at hkw
  have hval := congrArg Fin.val hkw
  dsimp at hval
  rw [ht0]
  exact hval

private lemma expandCycleWord_conj_mid {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (x : Fin n) (hx1 : 1 ≤ x.val) (hxm : x.val < n - j + 1) :
    ((expandCycleWord hj hjn u hu0 * finRotate n *
      (expandCycleWord hj hjn u hu0)⁻¹) x).val = x.val + 1 := by
  let w := expandCycleWord hj hjn u hu0
  let σ : Perm (Fin n) := w * finRotate n * w⁻¹
  have hx_lt := x.isLt
  let k : Fin n := ⟨j - 1 + (x.val - 1), by omega⟩
  have hwk : w k = x := by
    rcases eq_or_lt_of_le hx1 with h1 | hgt
    · have hk_eq : k = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [hk_eq, expandCycleWord_pred hj hjn u hu0]
      exact Fin.ext h1
    · have hkt : j ≤ k.val := by dsimp [k]; omega
      rw [expandCycleWord_tail hj hjn u hu0 k hkt]
      exact Fin.ext (by dsimp [k]; omega)
  have hrot : finRotate n k = ⟨j - 1 + x.val, by omega⟩ := by
    change finRotate n ⟨j - 1 + (x.val - 1), by omega⟩ = ⟨j - 1 + x.val, by omega⟩
    rw [finRotate_mk_lt_b (by omega)]
    exact Fin.ext (by dsimp; omega)
  have hkw : σ (w k) = w (finRotate n k) := by
    simp only [σ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  rw [hwk, hrot, expandCycleWord_tail hj hjn u hu0 _ (by dsimp; omega)] at hkw
  change (σ x).val = x.val + 1
  have := congrArg Fin.val hkw
  dsimp at this; omega

private lemma expandCycleWord_conj_end {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    (expandCycleWord hj hjn u hu0 * finRotate n *
      (expandCycleWord hj hjn u hu0)⁻¹) ⟨n - j + 1, by omega⟩ = ⟨0, by omega⟩ := by
  let w := expandCycleWord hj hjn u hu0
  let σ : Perm (Fin n) := w * finRotate n * w⁻¹
  have hwm : w ⟨n - 1, by omega⟩ = ⟨n - j + 1, by omega⟩ := by
    rcases eq_or_lt_of_le hjn with heq | hlt
    · have hidx : (⟨n - 1, by omega⟩ : Fin n) = ⟨j - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hidx, expandCycleWord_pred hj hjn u hu0]
      exact Fin.ext (by dsimp; omega)
    · rw [expandCycleWord_tail hj hjn u hu0 _ (by dsimp; omega)]
      exact Fin.ext (by dsimp; omega)
  have hkw : σ (w ⟨n - 1, by omega⟩) = w (finRotate n ⟨n - 1, by omega⟩) := by
    simp only [σ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  rw [hwm, finRotate_mk_last_b (by omega), expandCycleWord_zero hj hjn u hu0] at hkw
  exact hkw

private lemma expandCycleWord_conj_hi {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (x : Fin n) (hxm : n - j + 1 < x.val) :
    ((u * finRotate (j - 1) * u⁻¹) ⟨x.val - (n - j + 1), by have := x.isLt; omega⟩ =
        ⟨0, by omega⟩ →
      (expandCycleWord hj hjn u hu0 * finRotate n *
        (expandCycleWord hj hjn u hu0)⁻¹) x = ⟨1, by omega⟩) ∧
    ((u * finRotate (j - 1) * u⁻¹) ⟨x.val - (n - j + 1), by have := x.isLt; omega⟩ ≠
        ⟨0, by omega⟩ →
      ((expandCycleWord hj hjn u hu0 * finRotate n *
        (expandCycleWord hj hjn u hu0)⁻¹) x).val =
      ((u * finRotate (j - 1) * u⁻¹) ⟨x.val - (n - j + 1), by have := x.isLt; omega⟩).val +
        (n - j + 1)) := by
  let w := expandCycleWord hj hjn u hu0
  let m : ℕ := n - j + 1
  let τ : Perm (Fin (j - 1)) := u * finRotate (j - 1) * u⁻¹
  let σ : Perm (Fin n) := w * finRotate n * w⁻¹
  let x' : Fin (j - 1) := ⟨x.val - m, by have := x.isLt; omega⟩
  have hx_lt := x.isLt
  have hw_conj : ∀ k : Fin n, σ (w k) = w (finRotate n k) := fun k ↦ by
    simp only [σ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  have hu_conj : ∀ k : Fin (j - 1), τ (u k) = u (finRotate (j - 1) k) := fun k ↦ by
    simp only [τ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  let k' : Fin (j - 1) := u.symm x'
  have hk'_pos : 0 < k'.val := by
    by_contra h0
    have hk0 : k' = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hxeq : x' = ⟨0, by omega⟩ := by
      rw [← u.apply_symm_apply x']; change u k' = _; rw [hk0, hu0]
    have : x'.val = 0 := congrArg Fin.val hxeq
    dsimp [x'] at this; omega
  let k : Fin n := ⟨k'.val, by have := k'.isLt; omega⟩
  have hwk : w k = x := by
    have hk_eq : k = ⟨k'.val, by have := k'.isLt; omega⟩ := rfl
    rw [hk_eq, expandCycleWord_lt hj hjn u hu0 k' hk'_pos]
    have hu_val : (u k').val = x.val - m := congrArg Fin.val (u.apply_symm_apply x')
    exact Fin.ext (by dsimp; omega)
  have hkw := hw_conj k
  rw [hwk] at hkw
  have hku := hu_conj k'
  rw [u.apply_symm_apply x'] at hku
  by_cases hlast : k'.val + 1 = j - 1
  · have hk'_last : finRotate (j - 1) k' = ⟨0, by omega⟩ := by
      have hk'_eq : k' = ⟨(j - 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk'_eq, finRotate_mk_last_b (by omega)]
    have htx0 : τ x' = ⟨0, by omega⟩ := by rw [hku, hk'_last, hu0]
    have hk_rot : finRotate n k = ⟨j - 1, by omega⟩ := by
      change finRotate n ⟨k'.val, by omega⟩ = ⟨j - 1, by omega⟩
      rw [finRotate_mk_lt_b (by omega)]
      exact Fin.ext (by dsimp; omega)
    have hσx : σ x = ⟨1, by omega⟩ := by
      rw [hk_rot, expandCycleWord_pred hj hjn u hu0] at hkw; exact hkw
    exact ⟨fun _ ↦ hσx, fun hne ↦ absurd htx0 hne⟩
  · have hk'_lt : k'.val + 1 < j - 1 := by have := k'.isLt; omega
    have hrot_u : finRotate (j - 1) k' = ⟨k'.val + 1, hk'_lt⟩ := by
      change finRotate (j - 1) ⟨k'.val, k'.isLt⟩ = ⟨k'.val + 1, hk'_lt⟩
      exact finRotate_mk_lt_b hk'_lt
    have htx_ne : τ x' ≠ ⟨0, by omega⟩ := by
      intro h0
      have heq : u (finRotate (j - 1) k') = u ⟨0, by omega⟩ :=
        (hku.symm.trans h0).trans hu0.symm
      have hval := congrArg Fin.val (u.injective heq)
      rw [hrot_u] at hval; dsimp at hval; omega
    have hk_rot : finRotate n k = ⟨k'.val + 1, by omega⟩ := by
      change finRotate n ⟨k'.val, by omega⟩ = ⟨k'.val + 1, by omega⟩
      exact finRotate_mk_lt_b (by omega)
    have htx_val : (τ x').val = (u ⟨k'.val + 1, hk'_lt⟩).val := by rw [hku, hrot_u]
    rw [hk_rot, expandCycleWord_lt hj hjn u hu0 ⟨k'.val + 1, hk'_lt⟩ (by dsimp; omega)] at hkw
    have hσ_val : (σ x).val = (τ x').val + m := by
      have := congrArg Fin.val hkw; dsimp at this; omega
    exact ⟨fun h0 ↦ absurd h0 htx_ne, fun _ ↦ hσ_val⟩

end ExpandConjugateValues

section NoDipBeforeZero

private lemma tau_preimage_lt_of_dip {j : ℕ} (hj : 3 ≤ j) (u : Perm (Fin (j - 1)))
    (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu_avoid : ∀ s : Fin (j - 1),
      (u * finRotate (j - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324)
    (a b c : Fin (j - 1)) (ha0 : 0 < a.val) (hab : a < b) (hbc : b < c)
    (huc_last : u ⟨(j - 1) - 1, by omega⟩ = c) :
    (u.symm a).val < (u.symm b).val := by
  let r : Fin (j - 1) := u.symm a
  let q : Fin (j - 1) := u.symm b
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
  have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
  have hq_pos : 0 < q.val := by
    by_contra h0
    have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hbq := u.apply_symm_apply b
    dsimp only [q] at hq0; rw [hq0, hu0] at hbq
    have : b.val = 0 := congrArg Fin.val hbq.symm; omega
  have hr_ne_q : r.val ≠ q.val := fun heq ↦ by
    have ha_eq_b : a = b := by
      rw [← u.apply_symm_apply a, ← u.apply_symm_apply b]
      exact congrArg u (Fin.ext heq)
    exact hab.ne ha_eq_b
  have hr_lt_last : r.val < (j - 1) - 1 := by
    have hr_lt_j : r.val < j - 1 := r.isLt
    by_contra hge
    have hrlast : r = ⟨(j - 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have ha_eq : a = c := by
      have haq := u.apply_symm_apply a
      dsimp only [r] at hrlast; rw [hrlast, huc_last] at haq; exact haq.symm
    have : a.val = c.val := congrArg Fin.val ha_eq; omega
  have hu0_avoid := (avoidsPattern_perm1324_iff u).mp (by simpa using hu_avoid ⟨0, by omega⟩)
  by_contra hge
  have hqr : q.val < r.val := by omega
  apply hu0_avoid ⟨0, by omega⟩ q r ⟨(j - 1) - 1, by omega⟩
    (Fin.mk_lt_mk.mpr hq_pos) (Fin.mk_lt_mk.mpr hqr) (Fin.mk_lt_mk.mpr (by dsimp; omega))
  dsimp only [r, q]
  rw [hu0, huc_last, u.apply_symm_apply a, u.apply_symm_apply b]
  exact ⟨Fin.lt_def.mpr (by dsimp; exact ha0), hab, hbc⟩

private lemma tau_no_dip_before_zero {j : ℕ} (hj : 3 ≤ j) (u : Perm (Fin (j - 1)))
    (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu_avoid : ∀ s : Fin (j - 1),
      (u * finRotate (j - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324) :
    ∀ a b c : Fin (j - 1),
      (0 : ℕ) < a.val → a < b → b < c →
      (u * finRotate (j - 1) * u⁻¹) c = ⟨0, by omega⟩ →
      ¬ ((u * finRotate (j - 1) * u⁻¹) b < (u * finRotate (j - 1) * u⁻¹) a ∧
         (u * finRotate (j - 1) * u⁻¹) b < (u * finRotate (j - 1) * u⁻¹) ⟨0, by omega⟩) := by
  intro a b c ha0 hab hbc htc ⟨htba, htb0⟩
  let τ : Perm (Fin (j - 1)) := u * finRotate (j - 1) * u⁻¹
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt
  have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
  have hu_conj : ∀ k : Fin (j - 1), τ (u k) = u (finRotate (j - 1) k) := fun k ↦ by
    simp only [τ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  have huc_last : u ⟨(j - 1) - 1, by omega⟩ = c := by
    have hk := hu_conj ⟨(j - 1) - 1, by omega⟩
    rw [finRotate_mk_last_b (by omega), hu0] at hk
    exact τ.injective (hk.trans htc.symm)
  let r : Fin (j - 1) := u.symm a
  let q : Fin (j - 1) := u.symm b
  have hq_pos : 0 < q.val := by
    by_contra h0
    have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    have hbq := u.apply_symm_apply b; dsimp only [q] at hq0; rw [hq0, hu0] at hbq
    have : b.val = 0 := congrArg Fin.val hbq.symm; omega
  have hr_lt : r.val + 1 < j - 1 := by
    have hr_lt_j : r.val < j - 1 := r.isLt; by_contra hge
    have hrlast : r = ⟨(j - 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have haq := u.apply_symm_apply a; dsimp only [r] at hrlast; rw [hrlast, huc_last] at haq
    have : a.val = c.val := congrArg Fin.val haq.symm; omega
  have hq_lt : q.val + 1 < j - 1 := by
    have hq_lt_j : q.val < j - 1 := q.isLt; by_contra hge
    have hqlast : q = ⟨(j - 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
    have hbq := u.apply_symm_apply b; dsimp only [q] at hqlast; rw [hqlast, huc_last] at hbq
    have : b.val = c.val := congrArg Fin.val hbq.symm; omega
  have hu0_avoid := (avoidsPattern_perm1324_iff u).mp (by simpa using hu_avoid ⟨0, by omega⟩)
  have hr_lt_q : r.val < q.val :=
    tau_preimage_lt_of_dip hj u hu0 hu_avoid a b c ha0 hab hbc huc_last
  have hj0 : 0 < j - 1 := Nat.sub_pos_of_lt (by omega : 1 < j)
  have hu_1 : u ⟨1, by omega⟩ = τ ⟨0, hj0⟩ := by
    have hk := hu_conj ⟨0, hj0⟩
    rw [hu0, finRotate_mk_lt_b (by omega)] at hk; exact hk.symm
  have hu_r1 : u ⟨r.val + 1, hr_lt⟩ = τ a := by
    have hk := hu_conj r
    have hrot : finRotate (j - 1) r = ⟨r.val + 1, hr_lt⟩ := by
      change finRotate (j - 1) ⟨r.val, r.isLt⟩ = ⟨r.val + 1, hr_lt⟩; exact finRotate_mk_lt_b hr_lt
    rw [u.apply_symm_apply a, hrot] at hk; exact hk.symm
  have hu_q1 : u ⟨q.val + 1, hq_lt⟩ = τ b := by
    have hk := hu_conj q
    have hrot : finRotate (j - 1) q = ⟨q.val + 1, hq_lt⟩ := by
      change finRotate (j - 1) ⟨q.val, q.isLt⟩ = ⟨q.val + 1, hq_lt⟩; exact finRotate_mk_lt_b hq_lt
    rw [u.apply_symm_apply b, hrot] at hk; exact hk.symm
  have hτb_lt_a : (τ b).val < (τ a).val := htba
  have hτb_lt_0 : (τ b).val < (τ ⟨0, hj0⟩).val := htb0
  have hb_lt_τb : b.val < (τ b).val := by
    by_contra hle
    have hne : (τ b).val ≠ b.val := fun heq ↦ by
      have : u ⟨q.val + 1, hq_lt⟩ = u q := by
        rw [hu_q1, u.apply_symm_apply b]; exact Fin.ext heq
      have := congrArg Fin.val (u.injective this); dsimp at this; omega
    have hlt : (τ b).val < b.val := by omega
    have hτb_pos : 0 < (τ b).val := by
      by_contra h0
      have : u ⟨q.val + 1, hq_lt⟩ = u ⟨0, hj0⟩ := by
        rw [hu_q1, hu0]; exact Fin.ext (by dsimp; omega)
      have := congrArg Fin.val (u.injective this); dsimp at this; omega
    have hq1_lt_last : q.val + 1 < (j - 1) - 1 := by
      by_contra hge
      have hq1_eq : (⟨q.val + 1, hq_lt⟩ : Fin (j - 1)) = ⟨(j - 1) - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have : τ b = c := by rw [← hu_q1, hq1_eq, huc_last]
      have := congrArg Fin.val this; omega
    apply hu0_avoid ⟨0, hj0⟩ q ⟨q.val + 1, hq_lt⟩ ⟨(j - 1) - 1, by omega⟩
      (Fin.mk_lt_mk.mpr hq_pos) (Fin.mk_lt_mk.mpr (by dsimp; omega))
      (Fin.mk_lt_mk.mpr hq1_lt_last)
    dsimp only [q]; rw [hu0, huc_last, hu_q1, u.apply_symm_apply b]
    exact ⟨Fin.lt_def.mpr (by dsimp; exact hτb_pos), Fin.lt_def.mpr hlt, hbc⟩
  have hr_gt1 : 1 < r.val := by
    by_contra hle
    have hr_pos : 0 < r.val := by
      by_contra h0
      have hr0 : r = ⟨0, hj0⟩ := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le h0))
      have haq := u.apply_symm_apply a; dsimp only [r] at hr0; rw [hr0, hu0] at haq
      have : a.val = 0 := congrArg Fin.val haq.symm; omega
    have hr1_val : r.val = 1 := Nat.le_antisymm (Nat.le_of_not_lt hle) hr_pos
    have hr1 : r = ⟨1, by omega⟩ := Fin.ext hr1_val
    have ha_eq : a = τ ⟨0, hj0⟩ := (u.apply_symm_apply a).symm.trans ((congrArg u hr1).trans hu_1)
    have := congrArg Fin.val ha_eq; omega
  have hτa_lt_τ0 : (τ a).val < (τ ⟨0, hj0⟩).val := by
    by_contra hle
    have hne : (τ ⟨0, hj0⟩).val ≠ (τ a).val := fun heq ↦ by
      have : u ⟨1, by omega⟩ = u ⟨r.val + 1, hr_lt⟩ := by
        rw [hu_1, hu_r1]; exact Fin.ext heq
      have := congrArg Fin.val (u.injective this); dsimp at this; omega
    have hlt : (τ ⟨0, hj0⟩).val < (τ a).val := by omega
    apply hu0_avoid ⟨0, hj0⟩ ⟨1, by omega⟩ r ⟨r.val + 1, hr_lt⟩
      (Fin.mk_lt_mk.mpr Nat.zero_lt_one) (Fin.mk_lt_mk.mpr (by dsimp; exact hr_gt1))
      (Fin.mk_lt_mk.mpr (by dsimp; omega))
    rw [hu0, hu_1, u.apply_symm_apply a, hu_r1]
    refine ⟨Fin.lt_def.mpr (by dsimp; exact ha0), Fin.lt_def.mpr (by omega), Fin.lt_def.mpr hlt⟩
  have hr1_lt_q : r.val + 1 < q.val := by
    by_contra hge
    have heq : (⟨r.val + 1, hr_lt⟩ : Fin (j - 1)) = q := Fin.ext (by dsimp; omega)
    have : τ a = b := by rw [← hu_r1, heq, u.apply_symm_apply b]
    have := congrArg Fin.val this; omega
  have hur_avoid := (avoidsPattern_perm1324_iff (u * finRotate (j - 1) ^ (r : ℕ))).mp (hu_avoid r)
  let i0 : Fin (j - 1) := ⟨0, hj0⟩
  let i1 : Fin (j - 1) := ⟨1, by omega⟩
  let i2 : Fin (j - 1) := ⟨q.val - r.val, by omega⟩
  let i3 : Fin (j - 1) := ⟨(j - 1) - r.val + 1, by omega⟩
  apply hur_avoid i0 i1 i2 i3
    (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
    (Fin.mk_lt_mk.mpr (by omega))
    (Fin.mk_lt_mk.mpr (by omega))
  have h0' : (u * finRotate (j - 1) ^ (r : ℕ)) i0 = a := by
    rw [mul_finRotate_pow_apply]
    have harg : i0 + r = r := by ext; simp [i0, Fin.val_add, Nat.mod_eq_of_lt r.isLt]
    rw [harg, u.apply_symm_apply a]
  have h1' : (u * finRotate (j - 1) ^ (r : ℕ)) i1 = τ a := by
    rw [mul_finRotate_pow_apply]
    have harg : i1 + r = ⟨r.val + 1, hr_lt⟩ := by
      ext; simp [i1, Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 + r.val < j - 1)]; omega
    rw [harg, hu_r1]
  have h2' : (u * finRotate (j - 1) ^ (r : ℕ)) i2 = b := by
    rw [mul_finRotate_pow_apply]
    have harg : i2 + r = q := by
      ext; simp [i2, Fin.val_add, Nat.mod_eq_of_lt (by omega : q.val - r.val + r.val < j - 1)]
      omega
    rw [harg, u.apply_symm_apply b]
  have h3' : (u * finRotate (j - 1) ^ (r : ℕ)) i3 = τ ⟨0, hj0⟩ := by
    rw [mul_finRotate_pow_apply]
    have harg : i3 + r = ⟨1, by omega⟩ := by
      ext; simp only [i3, Fin.val_add]
      rw [show ((j - 1) - r.val + 1) + r.val = (j - 1) + 1 by omega, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega : 1 < j - 1)]
    rw [harg, hu_1]
  rw [h0', h1', h2', h3']
  exact ⟨hab, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr hτa_lt_τ0⟩

end NoDipBeforeZero

section MainTheorem

private lemma avoids_perm2431_of_block_rules {n j m : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j)
    (hjn : j ≤ n) (hm : m = n - j + 1) (σ : Perm (Fin n)) (τ : Perm (Fin (j - 1)))
    (hτ0_pos : 1 ≤ (τ ⟨0, by omega⟩).val)
    (hσ0_val : (σ ⟨0, by omega⟩).val = (τ ⟨0, by omega⟩).val + m)
    (hσ_mid : ∀ x : Fin n, 1 ≤ x.val → x.val < m → (σ x).val = x.val + 1)
    (hσ_end : σ ⟨m, by omega⟩ = ⟨0, by omega⟩)
    (hσ_hi : ∀ x : Fin n, m < x.val →
      (τ ⟨x.val - m, by have := x.isLt; omega⟩ = ⟨0, by omega⟩ → σ x = ⟨1, by omega⟩) ∧
      (τ ⟨x.val - m, by have := x.isLt; omega⟩ ≠ ⟨0, by omega⟩ →
        (σ x).val = (τ ⟨x.val - m, by have := x.isLt; omega⟩).val + m))
    (hτ_no_dip : ∀ a b c : Fin (j - 1),
      (0 : ℕ) < a.val → a < b → b < c → τ c = ⟨0, by omega⟩ →
      ¬ (τ b < τ a ∧ τ b < τ ⟨0, by omega⟩))
    (hτ_avoid : τ.AvoidsPattern PatternPerm.perm2431) :
    σ.AvoidsPattern PatternPerm.perm2431 := by
  rw [avoidsPattern_perm2431_iff]
  intro i₁ i₂ i₃ i₄ hi₁₂ hi₂₃ hi₃₄ ⟨h1, h2, h3⟩
  have h1' : (σ i₄).val < (σ i₁).val := h1
  have h2' : (σ i₁).val < (σ i₃).val := h2
  have h3' : (σ i₃).val < (σ i₂).val := h3
  have hi₁_lt := i₁.isLt; have hi₂_lt := i₂.isLt; have hi₃_lt := i₃.isLt; have hi₄_lt := i₄.isLt
  have h12_v : i₁.val < i₂.val := hi₁₂
  have h23_v : i₂.val < i₃.val := hi₂₃
  have h34_v : i₃.val < i₄.val := hi₃₄
  have hi₂_gt : m < i₂.val := by
    by_contra hle
    rcases eq_or_lt_of_le (by omega : i₂.val ≤ m) with hm | hltm
    · have hi₂_eq : i₂ = ⟨m, by omega⟩ := Fin.ext hm
      rw [hi₂_eq, hσ_end] at h3'; dsimp at h3'; omega
    · by_cases hi₁0 : i₁.val = 0
      · have hi₁_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi₁0
        have hσi₂ := hσ_mid i₂ (by omega) hltm
        rw [hi₁_eq] at h2'; omega
      · have hσi₁ := hσ_mid i₁ (Nat.pos_of_ne_zero hi₁0) (by omega)
        have hσi₂ := hσ_mid i₂ (by omega) hltm
        by_cases hi₃_tail : i₃.val ≤ m
        · rcases eq_or_lt_of_le hi₃_tail with hi₃m | hi₃lt
          · have hi₃_eq : i₃ = ⟨m, by omega⟩ := Fin.ext hi₃m
            rw [hi₃_eq, hσ_end] at h2'; dsimp at h2'; omega
          · have hσi₃ := hσ_mid i₃ (by omega) hi₃lt; omega
        · have hhi := hσ_hi i₃ (by omega)
          by_cases htx : τ ⟨i₃.val - m, by omega⟩ = ⟨0, by omega⟩
          · have := congrArg Fin.val (hhi.1 htx); dsimp at this; omega
          · have := hhi.2 htx; omega
  have hi₃_gt : m < i₃.val := by omega
  have hi₄_gt : m < i₄.val := by omega
  have hi₃_ne_zero : τ ⟨i₃.val - m, by omega⟩ ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have := congrArg Fin.val ((hσ_hi i₃ hi₃_gt).1 h0); dsimp at this; omega
  have hσi₃_val : (σ i₃).val = (τ ⟨i₃.val - m, by omega⟩).val + m :=
    (hσ_hi i₃ hi₃_gt).2 hi₃_ne_zero
  have hi₂_ne_zero : τ ⟨i₂.val - m, by omega⟩ ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have := congrArg Fin.val ((hσ_hi i₂ hi₂_gt).1 h0); dsimp at this; omega
  have hσi₂_val : (σ i₂).val = (τ ⟨i₂.val - m, by omega⟩).val + m :=
    (hσ_hi i₂ hi₂_gt).2 hi₂_ne_zero
  have hτ_32 : (τ ⟨i₃.val - m, by omega⟩).val < (τ ⟨i₂.val - m, by omega⟩).val := by omega
  have h2431_τ := (avoidsPattern_perm2431_iff τ).mp hτ_avoid
  by_cases hi₁0 : i₁.val = 0
  · have hi₁_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi₁0
    have hhi₄ := hσ_hi i₄ hi₄_gt
    by_cases htx₄ : τ ⟨i₄.val - m, by omega⟩ = ⟨0, by omega⟩
    · apply h2431_τ ⟨0, by omega⟩ ⟨i₂.val - m, by omega⟩ ⟨i₃.val - m, by omega⟩
        ⟨i₄.val - m, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      rw [htx₄]
      have hσ03 : (σ ⟨0, by omega⟩).val < (σ i₃).val := hi₁_eq ▸ h2'
      refine ⟨Fin.lt_def.mpr hτ0_pos,
        Fin.lt_def.mpr (by omega), Fin.lt_def.mpr hτ_32⟩
    · have hσi₄_val := hhi₄.2 htx₄
      apply h2431_τ ⟨0, by omega⟩ ⟨i₂.val - m, by omega⟩ ⟨i₃.val - m, by omega⟩
        ⟨i₄.val - m, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      have hσ40 : (σ i₄).val < (σ ⟨0, by omega⟩).val := hi₁_eq ▸ h1'
      have hσ03 : (σ ⟨0, by omega⟩).val < (σ i₃).val := hi₁_eq ▸ h2'
      refine ⟨Fin.lt_def.mpr (by omega),
        Fin.lt_def.mpr (by omega), Fin.lt_def.mpr hτ_32⟩
  · by_cases hi₁_gt : m < i₁.val
    · have hi₁_ne_zero : τ ⟨i₁.val - m, by omega⟩ ≠ ⟨0, by omega⟩ := fun h0 ↦ by
        have h1v := congrArg Fin.val ((hσ_hi i₁ hi₁_gt).1 h0); dsimp at h1v
        have h40 : σ i₄ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
        have h4m := congrArg Fin.val (σ.injective (h40.trans hσ_end.symm))
        dsimp at h4m; omega
      have hσi₁_val := (hσ_hi i₁ hi₁_gt).2 hi₁_ne_zero
      have hτ_13 : (τ ⟨i₁.val - m, by omega⟩).val < (τ ⟨i₃.val - m, by omega⟩).val := by omega
      have hhi₄ := hσ_hi i₄ hi₄_gt
      by_cases htx₄ : τ ⟨i₄.val - m, by omega⟩ = ⟨0, by omega⟩
      · apply h2431_τ ⟨i₁.val - m, by omega⟩ ⟨i₂.val - m, by omega⟩ ⟨i₃.val - m, by omega⟩
          ⟨i₄.val - m, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        rw [htx₄]
        have hτ1_pos : 0 < (τ ⟨i₁.val - m, by omega⟩).val := by
          by_contra h0; exact hi₁_ne_zero (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)))
        exact ⟨Fin.lt_def.mpr hτ1_pos,
          Fin.lt_def.mpr hτ_13, Fin.lt_def.mpr hτ_32⟩
      · have hσi₄_val := hhi₄.2 htx₄
        have hτ_41 : (τ ⟨i₄.val - m, by omega⟩).val < (τ ⟨i₁.val - m, by omega⟩).val := by omega
        apply h2431_τ ⟨i₁.val - m, by omega⟩ ⟨i₂.val - m, by omega⟩ ⟨i₃.val - m, by omega⟩
          ⟨i₄.val - m, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        exact ⟨Fin.lt_def.mpr hτ_41, Fin.lt_def.mpr hτ_13, Fin.lt_def.mpr hτ_32⟩
    · have hi₁_lt_m : i₁.val < m := by
        by_contra hge
        have hi₁_eq : i₁ = ⟨m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi₁_eq, hσ_end] at h1'; dsimp at h1'; omega
      have hσi₁ := hσ_mid i₁ (Nat.pos_of_ne_zero hi₁0) hi₁_lt_m
      have htx₄ : τ ⟨i₄.val - m, by omega⟩ = ⟨0, by omega⟩ := by
        by_contra hne
        have hσi₄_val := (hσ_hi i₄ hi₄_gt).2 hne; omega
      by_cases hlt0 : τ ⟨i₃.val - m, by omega⟩ < τ ⟨0, by omega⟩
      · exact hτ_no_dip ⟨i₂.val - m, by omega⟩ ⟨i₃.val - m, by omega⟩
          ⟨i₄.val - m, by omega⟩ (by dsimp; omega) (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega)) htx₄ ⟨Fin.lt_def.mpr hτ_32, hlt0⟩
      · have hne0 : τ ⟨0, by omega⟩ ≠ τ ⟨i₃.val - m, by omega⟩ := fun heq ↦ by
          have := congrArg Fin.val (τ.injective heq); dsimp at this; omega
        have h0_lt_i₃ := lt_of_le_of_ne (not_lt.mp hlt0) hne0
        apply h2431_τ ⟨0, by omega⟩ ⟨i₂.val - m, by omega⟩ ⟨i₃.val - m, by omega⟩
          ⟨i₄.val - m, by omega⟩ (Fin.mk_lt_mk.mpr (by omega))
          (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        rw [htx₄]
        exact ⟨Fin.lt_def.mpr hτ0_pos, h0_lt_i₃, Fin.lt_def.mpr hτ_32⟩

/-- Helper showing that `w = expandCycleWord hj hjn u hu0` avoids `2431` in one-line notation
when `u` avoids `2431` in one-line notation and `1324` across all cyclic shifts. -/
theorem expandCycleWord_oneLine_avoids_perm2431 {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j)
    (hjn : j ≤ n) (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu_oneLine : (u * finRotate (j - 1) * u⁻¹).AvoidsPattern PatternPerm.perm2431)
    (hu_avoid : ∀ s : Fin (j - 1),
      (u * finRotate (j - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324) :
    let w := expandCycleWord hj hjn u hu0
    (w * finRotate n * w⁻¹).AvoidsPattern PatternPerm.perm2431 := by
  dsimp only
  have hτ0_pos : 1 ≤ ((u * finRotate (j - 1) * u⁻¹) ⟨0, by omega⟩).val := by
    by_contra h0
    have ht0 : (u * finRotate (j - 1) * u⁻¹) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le h0))
    have hcu : (u * finRotate (j - 1) * u⁻¹) (u ⟨0, by omega⟩) =
        u (finRotate (j - 1) ⟨0, by omega⟩) := by
      simp only [Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
    rw [hu0, finRotate_mk_lt_b (by omega), ht0] at hcu
    have := congrArg Fin.val (u.injective (hcu.symm.trans hu0.symm))
    dsimp at this; omega
  exact avoids_perm2431_of_block_rules hn hj hjn (m := n - j + 1) rfl
    _ (u * finRotate (j - 1) * u⁻¹) hτ0_pos
    (expandCycleWord_conj_zero hj hjn u hu0) (expandCycleWord_conj_mid hj hjn u hu0)
    (expandCycleWord_conj_end hj hjn u hu0) (expandCycleWord_conj_hi hj hjn u hu0)
    (tau_no_dip_before_zero hj u hu0 hu_avoid) hu_oneLine

end MainTheorem

end Papers.arxiv_2409_17482
