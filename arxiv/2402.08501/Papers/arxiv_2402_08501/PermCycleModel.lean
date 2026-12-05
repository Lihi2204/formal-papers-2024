module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Costantino Delizia, Mikel E. Garciarena,
   Marialaura Noce, "On verbal subgroups of the group of automorphisms of regular rooted trees",
   arXiv:2402.08501, https://arxiv.org/abs/2402.08501. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.Tactic.WLOG

/-!
# Cycle Merging and Sum-Model Factorizations for Finite Permutations

This module provides constructive cycle-manipulation lemmas (`isCycle_permCongr`,
`fullCycle_exists`, `isCycle_mul_swap_of_notMem`, `isCycle_swap_mul_of_notMem`,
`isCycle_mul_swap_disjoint`, `isCycle_swap_mul_disjoint`, `isCycle_ofSubtype`,
`cycleEquivOfSupport`) and the explicit two-even-cycle sum-model factorization
`two_even_cycles_sum_model` used in the formalization of Delizia, Garciarena, and Noce
(*On verbal subgroups of the group of automorphisms of regular rooted trees*, `arXiv:2402.08501`).
All results hold under standard Lean axioms.

## Source correspondence

- `survey.tex`, Section 3 (Theorem 5): auxiliary cycle-merging and two-even-cycle decomposition
  tools.
-/

public section

namespace Papers.arxiv_2402_08501

/-- Conjugating a cycle along an equivalence preserves `Equiv.Perm.IsCycle`. -/
theorem isCycle_permCongr {α β : Type*} (e : α ≃ β) {f : Equiv.Perm α} (hf : f.IsCycle) :
    (e.permCongr f).IsCycle := by
  obtain ⟨x, hx, hcyc⟩ := hf
  refine ⟨e x, by simp [hx], fun y hy ↦ ?_⟩
  have hy' : f (e.symm y) ≠ e.symm y := fun heq ↦ hy (by simp [Equiv.permCongr_apply, heq])
  obtain ⟨k, hk⟩ := hcyc hy'
  refine ⟨k, ?_⟩
  have hpow : ∀ n : ℤ, ((e.permCongr f) ^ n) (e x) = e ((f ^ n) x) := fun n ↦ by
    have hm : e.permCongr (f ^ n) = (e.permCongr f) ^ n := by
      rw [← Equiv.permCongrHom_coe]; exact map_zpow e.permCongrHom f n
    rw [← hm, Equiv.permCongr_apply, e.symm_apply_apply]
  rw [hpow, hk, e.apply_symm_apply]

/-- On any finite type of cardinality at least `2`, there exists a full cycle. -/
theorem fullCycle_exists {α : Type*} [Fintype α] [DecidableEq α]
    (hcard : 2 ≤ Fintype.card α) :
    ∃ γ : Equiv.Perm α, γ.IsCycle ∧ γ.support = Finset.univ := by
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  let c : Equiv.Perm (Fin (Fintype.card α)) := finRotate (Fintype.card α)
  have hc : c.IsCycle := isCycle_finRotate_of_le hcard
  have hcsupp : c.support = Finset.univ := support_finRotate_of_le hcard
  refine ⟨e.permCongr c, isCycle_permCongr e hc, ?_⟩
  ext x
  simp only [Equiv.Perm.mem_support, Equiv.permCongr_apply, Finset.mem_univ, iff_true]
  intro hx
  have hmem : e.symm x ∈ c.support := hcsupp ▸ Finset.mem_univ (e.symm x)
  exact (Equiv.Perm.mem_support.mp hmem) (e.injective (hx.trans (e.apply_symm_apply x).symm))

/-- Multiplying a cycle `c` on the right by `Equiv.swap x u` (with `x ∉ c.support`,
`u ∈ c.support`) yields a cycle on `insert x c.support`. -/
theorem isCycle_mul_swap_of_notMem {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) {x u : α} (hx : x ∉ c.support) (hu : u ∈ c.support) :
    (c * Equiv.swap x u).IsCycle ∧ (c * Equiv.swap x u).support = insert x c.support := by
  let π := c * Equiv.swap x u
  have hxu : x ≠ u := fun h ↦ hx (h ▸ hu)
  have hcx : c x = x := Equiv.Perm.notMem_support.mp hx
  have hcu : c u ≠ u := Equiv.Perm.mem_support.mp hu
  have hsupp : π.support = insert x c.support := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_insert, π, Equiv.Perm.mul_apply]
    by_cases hyx : y = x
    · subst hyx
      simp only [Equiv.swap_apply_left, true_or, iff_true]
      intro h
      exact hxu (c.injective (h.trans hcx.symm)).symm
    · by_cases hyu : y = u
      · subst hyu
        simp only [Equiv.swap_apply_right, hcx, hxu, hcu, ne_eq, not_false_eq_true, or_true]
      · rw [Equiv.swap_apply_of_ne_of_ne hyx hyu]
        simp [hyx]
  have hpow : ∀ k : ℕ, 1 ≤ k → k ≤ c.support.card → (π ^ k) x = (c ^ k) u := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hk1) with hk0 | hkpos
      · subst hk0
        simp [π]
      · have ih' := ih (by omega) (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, ih']
        have hck_mem : (c ^ k) u ∈ c.support := Equiv.Perm.pow_apply_mem_support.mpr hu
        have hck_ne_x : (c ^ k) u ≠ x := fun h ↦ hx (h ▸ hck_mem)
        have hck_ne_u : (c ^ k) u ≠ u := by
          intro h
          have hpow1 : c ^ k = 1 := (hc.pow_eq_one_iff' hcu).mpr h
          have hdvd : orderOf c ∣ k := orderOf_dvd_of_pow_eq_one hpow1
          rw [hc.orderOf] at hdvd
          exact Nat.not_dvd_of_pos_of_lt hkpos (by omega) hdvd
        change π ((c ^ k) u) = (c ^ (k + 1)) u
        rw [show π ((c ^ k) u) = c (Equiv.swap x u ((c ^ k) u)) from rfl,
          Equiv.swap_apply_of_ne_of_ne hck_ne_x hck_ne_u, ← Equiv.Perm.mul_apply, ← pow_succ']
  refine ⟨⟨x, ?_, fun y hy ↦ ?_⟩, hsupp⟩
  · exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_insert_self x c.support)
  · have hy' : y ∈ insert x c.support := hsupp ▸ Equiv.Perm.mem_support.mpr hy
    rcases Finset.mem_insert.mp hy' with rfl | hyc
    · exact ⟨0, rfl⟩
    · have hsc : c.SameCycle u y := hc.sameCycle hcu (Equiv.Perm.mem_support.mp hyc)
      obtain ⟨k, hklt, rfl⟩ := hsc.exists_pow_eq_of_mem_support hu
      have hcard_c : (c.cycleOf u).support.card = c.support.card := by
        rw [hc.cycleOf_eq hcu]
      rw [hcard_c] at hklt
      rcases eq_or_ne k 0 with rfl | hk0
      · refine ⟨c.support.card, ?_⟩
        rw [zpow_natCast,
          hpow c.support.card (by have := hc.two_le_card_support; omega) le_rfl,
          ← hc.orderOf, pow_orderOf_eq_one, Equiv.Perm.one_apply, pow_zero,
          Equiv.Perm.one_apply]
      · exact ⟨k, by rw [zpow_natCast, hpow k (by omega) (by omega)]⟩

/-- Multiplying a cycle `c` on the left by `Equiv.swap x u` (with `x ∉ c.support`,
`u ∈ c.support`) yields a cycle on `insert x c.support`. -/
theorem isCycle_swap_mul_of_notMem {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) {x u : α} (hx : x ∉ c.support) (hu : u ∈ c.support) :
    (Equiv.swap x u * c).IsCycle ∧ (Equiv.swap x u * c).support = insert x c.support := by
  have h := isCycle_mul_swap_of_notMem hc.inv (x := x) (u := u) (by simpa using hx)
    (by simpa using hu)
  have hinv : (c⁻¹ * Equiv.swap x u)⁻¹ = Equiv.swap x u * c := by
    simp [mul_inv_rev, Equiv.swap_inv]
  rw [← hinv, Equiv.Perm.isCycle_inv, Equiv.Perm.support_inv]
  simpa using h

/-- Multiplying the product of two disjoint cycles `c₁ * c₂` on the right by `Equiv.swap u v`
(with `u ∈ c₁.support`, `v ∈ c₂.support`) merges them into a cycle on
`c₁.support ∪ c₂.support`. -/
theorem isCycle_mul_swap_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {c₁ c₂ : Equiv.Perm α} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hdisj : c₁.Disjoint c₂)
    {u v : α} (hu : u ∈ c₁.support) (hv : v ∈ c₂.support) :
    ((c₁ * c₂) * Equiv.swap u v).IsCycle ∧
      ((c₁ * c₂) * Equiv.swap u v).support = c₁.support ∪ c₂.support := by
  let π := (c₁ * c₂) * Equiv.swap u v
  have huv : u ≠ v := fun h ↦ hdisj.mem_imp hu (h ▸ hv)
  have hc₁u : c₁ u ≠ u := Equiv.Perm.mem_support.mp hu
  have hc₂v : c₂ v ≠ v := Equiv.Perm.mem_support.mp hv
  have hdisj_supp : Disjoint c₁.support c₂.support := hdisj.disjoint_support
  have hsupp : π.support = c₁.support ∪ c₂.support := by
    ext y
    simp only [Equiv.Perm.mem_support, Finset.mem_union, π, Equiv.Perm.mul_apply]
    by_cases hyu : y = u
    · subst hyu
      have hc₂v_mem : c₂ v ∈ c₂.support := Equiv.Perm.apply_mem_support.mpr hv
      have hc₂v_fix : c₁ (c₂ v) = c₂ v :=
        Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj_supp hc₂v_mem)
      simp only [Equiv.swap_apply_left, hc₂v_fix, hc₁u, ne_eq, not_false_eq_true, true_or,
        iff_true]
      intro h
      exact Finset.disjoint_left.mp hdisj_supp hu (h ▸ hc₂v_mem)
    · by_cases hyv : y = v
      · subst hyv
        have hc₁u_mem : c₁ u ∈ c₁.support := Equiv.Perm.apply_mem_support.mpr hu
        have hc₂u_fix : c₂ u = u :=
          Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hdisj_supp hu)
        simp only [Equiv.swap_apply_right, hc₂u_fix, hc₂v, ne_eq, not_false_eq_true, or_true,
          iff_true]
        intro h
        exact Finset.disjoint_left.mp hdisj_supp (h ▸ hc₁u_mem) hv
      · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]
        by_cases hy₁ : y ∈ c₁.support
        · have hy₂ : c₂ y = y :=
            Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hdisj_supp hy₁)
          rw [hy₂]
          simp [Equiv.Perm.mem_support.mp hy₁]
        · have hy₁' : c₁ y = y := Equiv.Perm.notMem_support.mp hy₁
          by_cases hy₂ : y ∈ c₂.support
          · have hc₂y_mem : c₂ y ∈ c₂.support := Equiv.Perm.apply_mem_support.mpr hy₂
            have hc₂y_fix : c₁ (c₂ y) = c₂ y :=
              Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj_supp hc₂y_mem)
            rw [hc₂y_fix]
            simp [Equiv.Perm.mem_support.mp hy₂]
          · have hc₂y_fix : c₂ y = y := Equiv.Perm.notMem_support.mp hy₂
            simp [hc₂y_fix, hy₁']
  have hpow₁ : ∀ k : ℕ, 1 ≤ k → k ≤ c₁.support.card → (π ^ k) v = (c₁ ^ k) u := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hk1) with hk0 | hkpos
      · subst hk0
        have hc₂u : c₂ u = u :=
          Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hdisj_supp hu)
        change π v = c₁ u
        simp [π, hc₂u]
      · have ih' := ih (by omega) (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, ih']
        have hck_mem : (c₁ ^ k) u ∈ c₁.support := Equiv.Perm.pow_apply_mem_support.mpr hu
        have hck_ne_v : (c₁ ^ k) u ≠ v :=
          fun h ↦ Finset.disjoint_left.mp hdisj_supp hck_mem (h ▸ hv)
        have hck_ne_u : (c₁ ^ k) u ≠ u := by
          intro h
          have hdvd : orderOf c₁ ∣ k :=
            orderOf_dvd_of_pow_eq_one ((hc₁.pow_eq_one_iff' hc₁u).mpr h)
          rw [hc₁.orderOf] at hdvd
          exact Nat.not_dvd_of_pos_of_lt hkpos (by omega) hdvd
        have hc₂_fix : c₂ ((c₁ ^ k) u) = (c₁ ^ k) u :=
          Equiv.Perm.notMem_support.mp (Finset.disjoint_left.mp hdisj_supp hck_mem)
        change π ((c₁ ^ k) u) = (c₁ ^ (k + 1)) u
        rw [show π ((c₁ ^ k) u) = c₁ (c₂ (Equiv.swap u v ((c₁ ^ k) u))) from rfl,
          Equiv.swap_apply_of_ne_of_ne hck_ne_u hck_ne_v, hc₂_fix,
          ← Equiv.Perm.mul_apply, ← pow_succ']
  have hpow₂ : ∀ k : ℕ, 1 ≤ k → k ≤ c₂.support.card → (π ^ k) u = (c₂ ^ k) v := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_succ_iff.mp hk1) with hk0 | hkpos
      · subst hk0
        have hc₂v_mem : c₂ v ∈ c₂.support := Equiv.Perm.apply_mem_support.mpr hv
        have hc₁_fix : c₁ (c₂ v) = c₂ v :=
          Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj_supp hc₂v_mem)
        change π u = c₂ v
        simp [π, hc₁_fix]
      · have ih' := ih (by omega) (by omega)
        rw [pow_succ', Equiv.Perm.mul_apply, ih']
        have hck_mem : (c₂ ^ k) v ∈ c₂.support := Equiv.Perm.pow_apply_mem_support.mpr hv
        have hck_ne_u : (c₂ ^ k) v ≠ u :=
          fun h ↦ Finset.disjoint_right.mp hdisj_supp hck_mem (h ▸ hu)
        have hck_ne_v : (c₂ ^ k) v ≠ v := by
          intro h
          have hdvd : orderOf c₂ ∣ k :=
            orderOf_dvd_of_pow_eq_one ((hc₂.pow_eq_one_iff' hc₂v).mpr h)
          rw [hc₂.orderOf] at hdvd
          exact Nat.not_dvd_of_pos_of_lt hkpos (by omega) hdvd
        have hck1_mem : (c₂ ^ (k + 1)) v ∈ c₂.support := Equiv.Perm.pow_apply_mem_support.mpr hv
        have hc₁_fix : c₁ ((c₂ ^ (k + 1)) v) = (c₂ ^ (k + 1)) v :=
          Equiv.Perm.notMem_support.mp (Finset.disjoint_right.mp hdisj_supp hck1_mem)
        change π ((c₂ ^ k) v) = (c₂ ^ (k + 1)) v
        rw [show π ((c₂ ^ k) v) = c₁ (c₂ (Equiv.swap u v ((c₂ ^ k) v))) from rfl,
          Equiv.swap_apply_of_ne_of_ne hck_ne_u hck_ne_v, ← Equiv.Perm.mul_apply c₂,
          ← pow_succ', hc₁_fix]
  have hsc_vu : π.SameCycle v u := by
    refine ⟨c₁.support.card, ?_⟩
    rw [zpow_natCast,
      hpow₁ c₁.support.card (by have := hc₁.two_le_card_support; omega) le_rfl,
      ← hc₁.orderOf, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  refine ⟨⟨u, ?_, fun y hy ↦ ?_⟩, hsupp⟩
  · exact Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_union_left _ hu)
  · have hy' : y ∈ c₁.support ∪ c₂.support := hsupp ▸ Equiv.Perm.mem_support.mpr hy
    rcases Finset.mem_union.mp hy' with hy₁ | hy₂
    · have hsc : c₁.SameCycle u y := hc₁.sameCycle hc₁u (Equiv.Perm.mem_support.mp hy₁)
      obtain ⟨k, hklt, rfl⟩ := hsc.exists_pow_eq_of_mem_support hu
      have hcard_c₁ : (c₁.cycleOf u).support.card = c₁.support.card := by
        rw [hc₁.cycleOf_eq hc₁u]
      rw [hcard_c₁] at hklt
      rcases eq_or_ne k 0 with rfl | hk0
      · exact Equiv.Perm.SameCycle.rfl
      · exact hsc_vu.symm.trans ⟨k, by rw [zpow_natCast, hpow₁ k (by omega) (by omega)]⟩
    · have hsc : c₂.SameCycle v y := hc₂.sameCycle hc₂v (Equiv.Perm.mem_support.mp hy₂)
      obtain ⟨k, hklt, rfl⟩ := hsc.exists_pow_eq_of_mem_support hv
      have hcard_c₂ : (c₂.cycleOf v).support.card = c₂.support.card := by
        rw [hc₂.cycleOf_eq hc₂v]
      rw [hcard_c₂] at hklt
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hsc_vu.symm
      · exact ⟨k, by rw [zpow_natCast, hpow₂ k (by omega) (by omega)]⟩

/-- Multiplying the product of two disjoint cycles `c₁ * c₂` on the left by `Equiv.swap u v`
(with `u ∈ c₁.support`, `v ∈ c₂.support`) merges them into a cycle on
`c₁.support ∪ c₂.support`. -/
theorem isCycle_swap_mul_disjoint {α : Type*} [Fintype α] [DecidableEq α]
    {c₁ c₂ : Equiv.Perm α} (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle) (hdisj : c₁.Disjoint c₂)
    {u v : α} (hu : u ∈ c₁.support) (hv : v ∈ c₂.support) :
    (Equiv.swap u v * (c₁ * c₂)).IsCycle ∧
      (Equiv.swap u v * (c₁ * c₂)).support = c₁.support ∪ c₂.support := by
  have h := isCycle_mul_swap_disjoint hc₁.inv hc₂.inv hdisj.inv_left.inv_right
    (by simpa using hu) (by simpa using hv)
  have hinv : ((c₁⁻¹ * c₂⁻¹) * Equiv.swap u v)⁻¹ = Equiv.swap u v * (c₁ * c₂) := by
    rw [mul_inv_rev, Equiv.swap_inv, mul_inv_rev, inv_inv, inv_inv, hdisj.commute.eq]
  rw [← hinv, Equiv.Perm.isCycle_inv, Equiv.Perm.support_inv]
  simpa using h

/-- Embedding a cycle on `Subtype p` via `Equiv.Perm.ofSubtype` produces a cycle on `α`. -/
theorem isCycle_ofSubtype {α : Type*} {p : α → Prop}
    [DecidablePred p] {σ : Equiv.Perm (Subtype p)} (hσ : σ.IsCycle) :
    (Equiv.Perm.ofSubtype σ).IsCycle := by
  classical
  obtain ⟨⟨x, hx⟩, hfx, hcyc⟩ := hσ
  refine ⟨x, ?_, fun y hy ↦ ?_⟩
  · simpa [Equiv.Perm.ofSubtype_apply_of_mem _ hx, Subtype.ext_iff] using hfx
  · have hy_p : p y := by
      by_contra hnp
      exact hy (Equiv.Perm.ofSubtype_apply_of_not_mem _ hnp)
    have hy_ne : σ ⟨y, hy_p⟩ ≠ ⟨y, hy_p⟩ := by
      intro h
      apply hy
      rw [Equiv.Perm.ofSubtype_apply_of_mem _ hy_p]
      exact congrArg Subtype.val h
    obtain ⟨i, hi⟩ := hcyc hy_ne
    refine ⟨i, ?_⟩
    have hz : ∀ n : ℤ, ((Equiv.Perm.ofSubtype σ) ^ n) x = ↑((σ ^ n) ⟨x, hx⟩) := by
      intro n
      have hhom := (Equiv.Perm.ofSubtype (p := p)).map_zpow σ n
      rw [← hhom, Equiv.Perm.ofSubtype_apply_of_mem _ hx]
    rw [hz i, hi]

/-- A cycle `c` on a finite type restricts to an equivalence `Fin c.support.card ≃ c.support`
intertwining `c` with `finRotate c.support.card`. -/
theorem cycleEquivOfSupport {α : Type*} [Fintype α] [DecidableEq α]
    {c : Equiv.Perm α} (hc : c.IsCycle) (u₀ : α) (hu₀ : u₀ ∈ c.support) :
    ∃ e : Fin c.support.card ≃ c.support,
      ∀ i : Fin c.support.card, c (e i).1 = (e (finRotate c.support.card i)).1 := by
  let m := c.support.card
  have hm : 2 ≤ m := hc.two_le_card_support
  let f : Fin m → c.support := fun i ↦ ⟨(c ^ i.1) u₀, Equiv.Perm.pow_apply_mem_support.mpr hu₀⟩
  have hfinj : Function.Injective f := by
    intro ⟨i, hi⟩ ⟨j, hj⟩ hij
    wlog hle : i ≤ j generalizing i j
    · exact (this j hj i hi hij.symm (le_of_not_ge hle)).symm
    have hij' : (c ^ i) u₀ = (c ^ j) u₀ := congrArg Subtype.val hij
    have hdiff : (c ^ (j - i)) u₀ = u₀ := by
      apply (c ^ i).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, hij']
    have hpow1 : c ^ (j - i) = 1 :=
      (hc.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hu₀)).mpr hdiff
    have hdvd : m ∣ j - i := by
      change c.support.card ∣ j - i
      rw [← hc.orderOf]
      exact orderOf_dvd_of_pow_eq_one hpow1
    have hzero : j - i = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    ext
    dsimp only
    omega
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by rw [Fintype.card_fin, Fintype.card_coe]⟩
  refine ⟨Equiv.ofBijective f hfbij, fun i ↦ ?_⟩
  simp only [Equiv.ofBijective_apply, f]
  rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have : NeZero m := ⟨by omega⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt i.isLt) with hlast | hlt
  · have hi1 : i.1 + 1 = m := hlast
    have hrot : finRotate m i = ⟨0, by omega⟩ := by
      rw [finRotate_apply]
      ext
      simp only [Fin.val_add, Fin.val_one']
      have h1 : 1 % m = 1 := Nat.mod_eq_of_lt hm
      rw [h1, hi1, Nat.mod_self]
    rw [hrot]
    change (c ^ (i.1 + 1)) u₀ = (c ^ 0) u₀
    rw [hi1, show (c ^ m) u₀ = (c ^ c.support.card) u₀ from rfl, ← hc.orderOf,
      pow_orderOf_eq_one, pow_zero]
  · have hrot : finRotate m i = ⟨i.1 + 1, hlt⟩ := by
      rw [finRotate_apply]
      ext
      simp only [Fin.val_add, Fin.val_one']
      have h1 : 1 % m = 1 := Nat.mod_eq_of_lt hm
      rw [h1, Nat.mod_eq_of_lt hlt]
    rw [hrot]

private lemma val_finRotate {m : ℕ} (hm : 0 < m) (r : Fin m) :
    (finRotate m r).1 = if r.1 + 1 = m then 0 else r.1 + 1 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [coe_finRotate]
  split_ifs with h <;> simp [Fin.ext_iff] at h ⊢ <;> omega

private lemma val_finRotate_of_lt {m : ℕ} {r : Fin m} (hr : r.1 + 1 < m) :
    (finRotate m r).1 = r.1 + 1 := by
  rw [val_finRotate (by omega)]
  split_ifs with h
  · omega
  · rfl

private lemma val_finRotate_last {m : ℕ} (hm : 0 < m) {r : Fin m} (hr : r.1 + 1 = m) :
    (finRotate m r).1 = 0 := by
  rw [val_finRotate hm]; split_ifs; rfl

/-- Explicit sum-model factorization: the disjoint sum of two even cycles `finRotate (2 * a)`
and `finRotate (2 * b)` (`1 ≤ a, 1 ≤ b`) is a product of two full cycles on
`Fin (2 * a) ⊕ Fin (2 * b)`. -/
theorem two_even_cycles_sum_model {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ∃ α₁ α₂ : Equiv.Perm (Fin (2 * a) ⊕ Fin (2 * b)),
      (α₁.IsCycle ∧ α₁.support = Finset.univ) ∧
      (α₂.IsCycle ∧ α₂.support = Finset.univ) ∧
      α₁ * α₂ = Equiv.Perm.sumCongrHom (Fin (2 * a)) (Fin (2 * b))
        (finRotate (2 * a), finRotate (2 * b)) := by
  let n := 2 * a + 2 * b
  have hn2 : 2 ≤ n := by omega
  let ψ₁ : Fin (2 * a) ⊕ Fin (2 * b) → Fin n := fun x ↦
    match x with
    | Sum.inl i =>
      if hi0 : i.1 = 0 then ⟨0, by omega⟩
      else if hi1 : i.1 = 1 then ⟨n - 2, by omega⟩
      else ⟨2 * a - i.1, by omega⟩
    | Sum.inr j =>
      if hj0 : j.1 = 0 then ⟨2 * a - 1, by omega⟩
      else if hj1 : j.1 = 1 then ⟨n - 1, by omega⟩
      else ⟨n - 1 - j.1, by omega⟩
  let ψ₁_inv : Fin n → Fin (2 * a) ⊕ Fin (2 * b) := fun p ↦
    if hp0 : p.1 = 0 then Sum.inl ⟨0, by omega⟩
    else if hp1 : p.1 < 2 * a - 1 then Sum.inl ⟨2 * a - p.1, by omega⟩
    else if hp2 : p.1 = 2 * a - 1 then Sum.inr ⟨0, by omega⟩
    else if hp3 : p.1 < n - 2 then Sum.inr ⟨n - 1 - p.1, by omega⟩
    else if hp4 : p.1 = n - 2 then Sum.inl ⟨1, by omega⟩
    else Sum.inr ⟨1, by omega⟩
  have hψ₁_inl0 : ∀ i : Fin (2 * a), i.1 = 0 → (ψ₁ (Sum.inl i)).1 = 0 := fun i hi ↦ by
    dsimp only [ψ₁]; split_ifs; rfl
  have hψ₁_inl1 : ∀ i : Fin (2 * a), i.1 = 1 → (ψ₁ (Sum.inl i)).1 = n - 2 := fun i hi ↦ by
    dsimp only [ψ₁]; split_ifs <;> dsimp only; omega
  have hψ₁_inl2 : ∀ i : Fin (2 * a), 2 ≤ i.1 → (ψ₁ (Sum.inl i)).1 = 2 * a - i.1 := fun i hi ↦ by
    dsimp only [ψ₁]; split_ifs <;> dsimp only <;> omega
  have hψ₁_inr0 : ∀ j : Fin (2 * b), j.1 = 0 → (ψ₁ (Sum.inr j)).1 = 2 * a - 1 := fun j hj ↦ by
    dsimp only [ψ₁]; split_ifs; rfl
  have hψ₁_inr1 : ∀ j : Fin (2 * b), j.1 = 1 → (ψ₁ (Sum.inr j)).1 = n - 1 := fun j hj ↦ by
    dsimp only [ψ₁]; split_ifs <;> dsimp only; omega
  have hψ₁_inr2 : ∀ j : Fin (2 * b), 2 ≤ j.1 → (ψ₁ (Sum.inr j)).1 = n - 1 - j.1 :=
    fun j hj ↦ by dsimp only [ψ₁]; split_ifs <;> dsimp only <;> omega
  have hψ₁_inv_0 : ∀ p : Fin n, p.1 = 0 → ψ₁_inv p = Sum.inl ⟨0, by omega⟩ := fun p hp ↦ by
    dsimp only [ψ₁_inv]; split_ifs; rfl
  have hψ₁_inv_1 : ∀ (p : Fin n) (hp1 : 0 < p.1) (hp2 : p.1 < 2 * a - 1),
      ψ₁_inv p = Sum.inl ⟨2 * a - p.1, by omega⟩ := fun p hp1 hp2 ↦ by
    dsimp only [ψ₁_inv]; split_ifs <;> first | rfl | omega
  have hψ₁_inv_2 : ∀ p : Fin n, p.1 = 2 * a - 1 →
      ψ₁_inv p = Sum.inr ⟨0, by omega⟩ := fun p hp ↦ by
    dsimp only [ψ₁_inv]; split_ifs <;> first | rfl | omega
  have hψ₁_inv_3 : ∀ (p : Fin n) (hp1 : 2 * a - 1 < p.1) (hp2 : p.1 < n - 2),
      ψ₁_inv p = Sum.inr ⟨n - 1 - p.1, by omega⟩ := fun p hp1 hp2 ↦ by
    dsimp only [ψ₁_inv]; split_ifs <;> first | rfl | omega
  have hψ₁_inv_4 : ∀ p : Fin n, p.1 = n - 2 → ψ₁_inv p = Sum.inl ⟨1, by omega⟩ := fun p hp ↦ by
    dsimp only [ψ₁_inv]; split_ifs <;> first | rfl | omega
  have hψ₁_inv_5 : ∀ p : Fin n, p.1 = n - 1 → ψ₁_inv p = Sum.inr ⟨1, by omega⟩ := fun p hp ↦ by
    dsimp only [ψ₁_inv]; split_ifs <;> first | rfl | omega
  have hψ₁_inv_left : ∀ p : Fin n, ψ₁ (ψ₁_inv p) = p := fun p ↦ by
    by_cases hp0 : p.1 = 0
    · rw [hψ₁_inv_0 p hp0]; apply Fin.ext; rw [hψ₁_inl0 _ rfl]; omega
    · by_cases hp1 : p.1 < 2 * a - 1
      · rw [hψ₁_inv_1 p (by omega) hp1]; apply Fin.ext
        rw [hψ₁_inl2 _ (by dsimp; omega)]; dsimp; omega
      · by_cases hp2 : p.1 = 2 * a - 1
        · rw [hψ₁_inv_2 p hp2]; apply Fin.ext; rw [hψ₁_inr0 _ rfl]; omega
        · by_cases hp3 : p.1 < n - 2
          · rw [hψ₁_inv_3 p (by omega) hp3]; apply Fin.ext
            rw [hψ₁_inr2 _ (by dsimp; omega)]; dsimp; omega
          · by_cases hp4 : p.1 = n - 2
            · rw [hψ₁_inv_4 p hp4]; apply Fin.ext; rw [hψ₁_inl1 _ rfl]; omega
            · rw [hψ₁_inv_5 p (by omega)]; apply Fin.ext; rw [hψ₁_inr1 _ rfl]; omega
  have hψ₁_inv_right : ∀ x : Fin (2 * a) ⊕ Fin (2 * b), ψ₁_inv (ψ₁ x) = x := fun x ↦ by
    rcases x with i | j
    · by_cases hi0 : i.1 = 0
      · rw [hψ₁_inv_0 _ (hψ₁_inl0 i hi0)]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · by_cases hi1 : i.1 = 1
        · rw [hψ₁_inv_4 _ (hψ₁_inl1 i hi1)]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · have hv := hψ₁_inl2 i (by omega)
          rw [hψ₁_inv_1 _ (by omega) (by omega)]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · by_cases hj0 : j.1 = 0
      · rw [hψ₁_inv_2 _ (hψ₁_inr0 j hj0)]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · by_cases hj1 : j.1 = 1
        · rw [hψ₁_inv_5 _ (hψ₁_inr1 j hj1)]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        · have hv := hψ₁_inr2 j (by omega)
          rw [hψ₁_inv_3 _ (by omega) (by omega)]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  let e₁ : Fin n ≃ Fin (2 * a) ⊕ Fin (2 * b) :=
    { toFun := ψ₁_inv
      invFun := ψ₁
      left_inv := hψ₁_inv_left
      right_inv := hψ₁_inv_right }
  let φ₂ : Fin n → Fin (2 * a) ⊕ Fin (2 * b) := fun p ↦
    if hp1 : p.1 < a then Sum.inl ⟨2 * p.1 + 1, by omega⟩
    else if hp2 : p.1 < a + b then Sum.inr ⟨2 * (p.1 - a) + 1, by omega⟩
    else if hp3 : p.1 < 2 * a + b - 1 then Sum.inl ⟨2 * (p.1 - a - b) + 2, by omega⟩
    else if hp4 : p.1 = 2 * a + b - 1 then Sum.inl ⟨0, by omega⟩
    else if hp5 : p.1 < n - 1 then Sum.inr ⟨2 * (p.1 - (2 * a + b)) + 2, by omega⟩
    else Sum.inr ⟨0, by omega⟩
  let φ₂_inv : Fin (2 * a) ⊕ Fin (2 * b) → Fin n := fun x ↦
    match x with
    | Sum.inl i =>
      if hi0 : i.1 = 0 then ⟨2 * a + b - 1, by omega⟩
      else if hi1 : i.1 % 2 = 1 then ⟨(i.1 - 1) / 2, by omega⟩
      else ⟨a + b + (i.1 - 2) / 2, by omega⟩
    | Sum.inr j =>
      if hj0 : j.1 = 0 then ⟨n - 1, by omega⟩
      else if hj1 : j.1 % 2 = 1 then ⟨a + (j.1 - 1) / 2, by omega⟩
      else ⟨2 * a + b + (j.1 - 2) / 2, by omega⟩
  have hφ₂_1 : ∀ (p : Fin n) (hp : p.1 < a), φ₂ p = Sum.inl ⟨2 * p.1 + 1, by omega⟩ :=
    fun p hp ↦ by dsimp only [φ₂]; split_ifs; rfl
  have hφ₂_2 : ∀ (p : Fin n) (hp1 : a ≤ p.1) (hp2 : p.1 < a + b),
      φ₂ p = Sum.inr ⟨2 * (p.1 - a) + 1, by omega⟩ := fun p hp1 hp2 ↦ by
    dsimp only [φ₂]; split_ifs <;> first | rfl | omega
  have hφ₂_3 : ∀ (p : Fin n) (hp1 : a + b ≤ p.1) (hp2 : p.1 < 2 * a + b - 1),
      φ₂ p = Sum.inl ⟨2 * (p.1 - a - b) + 2, by omega⟩ := fun p hp1 hp2 ↦ by
    dsimp only [φ₂]; split_ifs <;> first | rfl | omega
  have hφ₂_4 : ∀ p : Fin n, p.1 = 2 * a + b - 1 →
      φ₂ p = Sum.inl ⟨0, by omega⟩ := fun p hp ↦ by
    dsimp only [φ₂]; split_ifs <;> first | rfl | omega
  have hφ₂_5 : ∀ (p : Fin n) (hp1 : 2 * a + b ≤ p.1) (hp2 : p.1 < n - 1),
      φ₂ p = Sum.inr ⟨2 * (p.1 - (2 * a + b)) + 2, by omega⟩ := fun p hp1 hp2 ↦ by
    dsimp only [φ₂]; split_ifs <;> first | rfl | omega
  have hφ₂_6 : ∀ p : Fin n, p.1 = n - 1 → φ₂ p = Sum.inr ⟨0, by omega⟩ := fun p hp ↦ by
    dsimp only [φ₂]; split_ifs <;> first | rfl | omega
  have hφ₂_inv_left : ∀ p : Fin n, φ₂_inv (φ₂ p) = p := fun p ↦ by
    by_cases hp1 : p.1 < a
    · rw [hφ₂_1 p hp1]; apply Fin.ext
      dsimp only [φ₂_inv]; split_ifs <;> dsimp at * <;> omega
    · by_cases hp2 : p.1 < a + b
      · rw [hφ₂_2 p (by omega) hp2]; apply Fin.ext
        dsimp only [φ₂_inv]; split_ifs <;> dsimp at * <;> omega
      · by_cases hp3 : p.1 < 2 * a + b - 1
        · rw [hφ₂_3 p (by omega) hp3]; apply Fin.ext
          dsimp only [φ₂_inv]; split_ifs <;> dsimp at * <;> omega
        · by_cases hp4 : p.1 = 2 * a + b - 1
          · rw [hφ₂_4 p hp4]; apply Fin.ext
            dsimp only [φ₂_inv]; split_ifs <;> dsimp at * <;> omega
          · by_cases hp5 : p.1 < n - 1
            · rw [hφ₂_5 p (by omega) hp5]; apply Fin.ext
              dsimp only [φ₂_inv]; split_ifs <;> dsimp at * <;> omega
            · rw [hφ₂_6 p (by omega)]; apply Fin.ext
              dsimp only [φ₂_inv]; split_ifs <;> dsimp at * <;> omega
  have hφ₂_inv_right : ∀ x : Fin (2 * a) ⊕ Fin (2 * b), φ₂ (φ₂_inv x) = x := fun x ↦ by
    rcases x with i | j
    · by_cases hi0 : i.1 = 0
      · have hi : φ₂_inv (Sum.inl i) = ⟨2 * a + b - 1, by omega⟩ :=
          Fin.ext (by dsimp only [φ₂_inv]; split_ifs; rfl)
        rw [hi, hφ₂_4 _ rfl]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
      · by_cases hi1 : i.1 % 2 = 1
        · have hi : φ₂_inv (Sum.inl i) = ⟨(i.1 - 1) / 2, by omega⟩ :=
            Fin.ext (by dsimp only [φ₂_inv]; split_ifs; rfl)
          rw [hi, hφ₂_1 _ (by dsimp; omega)]; exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
        · have hi : φ₂_inv (Sum.inl i) = ⟨a + b + (i.1 - 2) / 2, by omega⟩ :=
            Fin.ext (by dsimp only [φ₂_inv]; split_ifs; rfl)
          rw [hi, hφ₂_3 _ (by dsimp; omega) (by dsimp; omega)]
          exact congrArg Sum.inl (Fin.ext (by dsimp; omega))
    · by_cases hj0 : j.1 = 0
      · have hj : φ₂_inv (Sum.inr j) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp only [φ₂_inv]; split_ifs; rfl)
        rw [hj, hφ₂_6 _ rfl]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
      · by_cases hj1 : j.1 % 2 = 1
        · have hj : φ₂_inv (Sum.inr j) = ⟨a + (j.1 - 1) / 2, by omega⟩ :=
            Fin.ext (by dsimp only [φ₂_inv]; split_ifs; rfl)
          rw [hj, hφ₂_2 _ (by dsimp; omega) (by dsimp; omega)]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
        · have hj : φ₂_inv (Sum.inr j) = ⟨2 * a + b + (j.1 - 2) / 2, by omega⟩ :=
            Fin.ext (by dsimp only [φ₂_inv]; split_ifs; rfl)
          rw [hj, hφ₂_5 _ (by dsimp; omega) (by dsimp; omega)]
          exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  let e₂ : Fin n ≃ Fin (2 * a) ⊕ Fin (2 * b) :=
    { toFun := φ₂
      invFun := φ₂_inv
      left_inv := hφ₂_inv_left
      right_inv := hφ₂_inv_right }
  let σ₀ : Equiv.Perm (Fin (2 * a) ⊕ Fin (2 * b)) :=
    Equiv.Perm.sumCongrHom (Fin (2 * a)) (Fin (2 * b)) (finRotate (2 * a), finRotate (2 * b))
  let α₁ : Equiv.Perm (Fin (2 * a) ⊕ Fin (2 * b)) := e₁.permCongr (finRotate n)
  let α₂ : Equiv.Perm (Fin (2 * a) ⊕ Fin (2 * b)) := e₂.permCongr (finRotate n)
  have hfull : ∀ (e : Fin n ≃ Fin (2 * a) ⊕ Fin (2 * b)),
      (e.permCongr (finRotate n)).IsCycle ∧
        (e.permCongr (finRotate n)).support = Finset.univ := by
    intro e
    refine ⟨isCycle_permCongr e (isCycle_finRotate_of_le hn2), ?_⟩
    ext x
    simp only [Equiv.Perm.mem_support, Equiv.permCongr_apply, Finset.mem_univ, iff_true]
    intro hx
    have hmem : e.symm x ∈ (finRotate n).support :=
      support_finRotate_of_le hn2 ▸ Finset.mem_univ _
    exact (Equiv.Perm.mem_support.mp hmem) (e.injective (hx.trans (e.apply_symm_apply x).symm))
  refine ⟨α₁, α₂, hfull e₁, hfull e₂, ?_⟩
  ext x
  obtain ⟨k, rfl⟩ := e₂.surjective x
  change α₁ (α₂ (e₂ k)) = σ₀ (e₂ k)
  have hα₂ : α₂ (e₂ k) = e₂ (finRotate n k) := by simp [α₂]
  rw [hα₂]
  apply e₁.symm.injective
  have he₁_symm : ∀ z, e₁.symm z = ψ₁ z := fun _ ↦ rfl
  have he₂_apply : ∀ p, e₂ p = φ₂ p := fun _ ↦ rfl
  rw [show α₁ (e₂ (finRotate n k)) =
      e₁ (finRotate n (e₁.symm (e₂ (finRotate n k)))) from rfl,
    e₁.symm_apply_apply, he₁_symm, he₁_symm, he₂_apply, he₂_apply]
  have hσ₀_inl : ∀ i : Fin (2 * a),
      σ₀ (Sum.inl i) = Sum.inl (finRotate (2 * a) i) := fun _ ↦ rfl
  have hσ₀_inr : ∀ j : Fin (2 * b),
      σ₀ (Sum.inr j) = Sum.inr (finRotate (2 * b) j) := fun _ ↦ rfl
  apply Fin.ext
  by_cases hk1 : k.1 < a
  · rw [hφ₂_1 k hk1, hσ₀_inl]
    have hrot_k : (finRotate n k).1 = k.1 + 1 := val_finRotate_of_lt (by omega)
    by_cases hk1' : k.1 + 1 < a
    · rw [hφ₂_1 _ (by omega)]
      have hLHS : (ψ₁ (Sum.inl ⟨2 * (finRotate n k).1 + 1, by omega⟩)).1 =
          2 * a - (2 * k.1 + 3) := by rw [hψ₁_inl2 _ (by dsimp; omega)]; dsimp; omega
      rw [val_finRotate_of_lt (by omega), hLHS]
      have hrot_a : (finRotate (2 * a) ⟨2 * k.1 + 1, by omega⟩).1 = 2 * k.1 + 2 :=
        val_finRotate_of_lt (by dsimp; omega)
      rw [hψ₁_inl2 _ (by rw [hrot_a]; omega), hrot_a]; omega
    · rw [hφ₂_2 _ (by omega) (by omega)]
      have hLHS : (ψ₁ (Sum.inr ⟨2 * ((finRotate n k).1 - a) + 1, by omega⟩)).1 = n - 1 :=
        hψ₁_inr1 _ (by dsimp; omega)
      rw [val_finRotate_last (by omega) (by omega)]
      have hrot_a : (finRotate (2 * a) ⟨2 * k.1 + 1, by omega⟩).1 = 0 :=
        val_finRotate_last (by omega) (by dsimp; omega)
      rw [hψ₁_inl0 _ hrot_a]
  · by_cases hk2 : k.1 < a + b
    · rw [hφ₂_2 k (by omega) hk2, hσ₀_inr]
      have hrot_k : (finRotate n k).1 = k.1 + 1 := val_finRotate_of_lt (by omega)
      by_cases hk2' : k.1 + 1 < a + b
      · rw [hφ₂_2 _ (by omega) (by omega)]
        have hLHS : (ψ₁ (Sum.inr ⟨2 * ((finRotate n k).1 - a) + 1, by omega⟩)).1 =
            n - 1 - (2 * (k.1 - a) + 3) := by rw [hψ₁_inr2 _ (by dsimp; omega)]; dsimp; omega
        rw [val_finRotate_of_lt (by omega), hLHS]
        have hrot_b : (finRotate (2 * b) ⟨2 * (k.1 - a) + 1, by omega⟩).1 =
            2 * (k.1 - a) + 2 := val_finRotate_of_lt (by dsimp; omega)
        rw [hψ₁_inr2 _ (by rw [hrot_b]; omega), hrot_b]; omega
      · have hrot_b : (finRotate (2 * b) ⟨2 * (k.1 - a) + 1, by omega⟩).1 = 0 :=
          val_finRotate_last (by omega) (by dsimp; omega)
        rw [hψ₁_inr0 _ hrot_b]
        by_cases ha1 : a = 1
        · rw [hφ₂_4 _ (by omega)]
          have hLHS : (ψ₁ (Sum.inl ⟨0, by omega⟩)).1 = 0 := hψ₁_inl0 _ rfl
          rw [val_finRotate_of_lt (by omega), hLHS]; omega
        · rw [hφ₂_3 _ (by omega) (by omega)]
          have hLHS :
              (ψ₁ (Sum.inl ⟨2 * ((finRotate n k).1 - a - b) + 2, by omega⟩)).1 =
                2 * a - 2 := by
            rw [hψ₁_inl2 _ (by dsimp; omega)]; dsimp; omega
          rw [val_finRotate_of_lt (by omega), hLHS]; omega
    · by_cases hk3 : k.1 < 2 * a + b - 1
      · rw [hφ₂_3 k (by omega) hk3, hσ₀_inl]
        have hrot_k : (finRotate n k).1 = k.1 + 1 := val_finRotate_of_lt (by omega)
        have hrot_a : (finRotate (2 * a) ⟨2 * (k.1 - a - b) + 2, by omega⟩).1 =
            2 * (k.1 - a - b) + 3 := val_finRotate_of_lt (by dsimp; omega)
        rw [hψ₁_inl2 _ (by rw [hrot_a]; omega), hrot_a]
        by_cases hk3' : k.1 + 1 < 2 * a + b - 1
        · rw [hφ₂_3 _ (by omega) (by omega)]
          have hLHS :
              (ψ₁ (Sum.inl ⟨2 * ((finRotate n k).1 - a - b) + 2, by omega⟩)).1 =
                2 * a - (2 * (k.1 - a - b) + 4) := by
            rw [hψ₁_inl2 _ (by dsimp; omega)]; dsimp; omega
          rw [val_finRotate_of_lt (by omega), hLHS]; omega
        · rw [hφ₂_4 _ (by omega)]
          have hLHS : (ψ₁ (Sum.inl ⟨0, by omega⟩)).1 = 0 := hψ₁_inl0 _ rfl
          rw [val_finRotate_of_lt (by omega), hLHS]; omega
      · by_cases hk4 : k.1 = 2 * a + b - 1
        · rw [hφ₂_4 k hk4, hσ₀_inl]
          have hrot_k : (finRotate n k).1 = 2 * a + b := by
            rw [val_finRotate_of_lt (by omega)]; omega
          have hrot_a : (finRotate (2 * a) ⟨0, by omega⟩).1 = 1 :=
            val_finRotate_of_lt (by dsimp; omega)
          rw [hψ₁_inl1 _ hrot_a]
          by_cases hb1 : b = 1
          · rw [hφ₂_6 _ (by omega)]
            have hLHS : (ψ₁ (Sum.inr ⟨0, by omega⟩)).1 = 2 * a - 1 := hψ₁_inr0 _ rfl
            rw [val_finRotate_of_lt (by omega), hLHS]; omega
          · rw [hφ₂_5 _ (by omega) (by omega)]
            have hLHS :
                (ψ₁ (Sum.inr ⟨2 * ((finRotate n k).1 - (2 * a + b)) + 2, by omega⟩)).1 =
                  n - 3 := by
              rw [hψ₁_inr2 _ (by dsimp; omega)]; dsimp; omega
            rw [val_finRotate_of_lt (by omega), hLHS]; omega
        · by_cases hk5 : k.1 < n - 1
          · rw [hφ₂_5 k (by omega) hk5, hσ₀_inr]
            have hrot_k : (finRotate n k).1 = k.1 + 1 := val_finRotate_of_lt (by omega)
            have hrot_b : (finRotate (2 * b) ⟨2 * (k.1 - (2 * a + b)) + 2, by omega⟩).1 =
                2 * (k.1 - (2 * a + b)) + 3 := val_finRotate_of_lt (by dsimp; omega)
            rw [hψ₁_inr2 _ (by rw [hrot_b]; omega), hrot_b]
            by_cases hk5' : k.1 + 1 < n - 1
            · rw [hφ₂_5 _ (by omega) (by omega)]
              have hLHS :
                  (ψ₁ (Sum.inr ⟨2 * ((finRotate n k).1 - (2 * a + b)) + 2, by omega⟩)).1 =
                    n - 1 - (2 * (k.1 - (2 * a + b)) + 4) := by
                rw [hψ₁_inr2 _ (by dsimp; omega)]; dsimp; omega
              rw [val_finRotate_of_lt (by omega), hLHS]; omega
            · rw [hφ₂_6 _ (by omega)]
              have hLHS : (ψ₁ (Sum.inr ⟨0, by omega⟩)).1 = 2 * a - 1 := hψ₁_inr0 _ rfl
              rw [val_finRotate_of_lt (by omega), hLHS]; omega
          · have hkn : k.1 = n - 1 := by omega
            rw [hφ₂_6 k hkn, hσ₀_inr]
            have hrot_k : (finRotate n k).1 = 0 := val_finRotate_last (by omega) (by omega)
            rw [hφ₂_1 _ (by omega)]
            have hLHS : (ψ₁ (Sum.inl ⟨2 * (finRotate n k).1 + 1, by omega⟩)).1 = n - 2 :=
              hψ₁_inl1 _ (by dsimp; omega)
            rw [val_finRotate_of_lt (by rw [hLHS]; omega), hLHS]
            have hrot_b : (finRotate (2 * b) ⟨0, by omega⟩).1 = 1 :=
              val_finRotate_of_lt (by dsimp; omega)
            rw [hψ₁_inr1 _ hrot_b]; omega

end Papers.arxiv_2402_08501
