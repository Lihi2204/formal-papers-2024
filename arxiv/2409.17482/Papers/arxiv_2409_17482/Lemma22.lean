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

public import Papers.arxiv_2409_17482.BlockOneLine

/-!
# Cycle-Position Bijection for `A°_n(2431; 1324)|_2^j` (Lemma 2.2)

Constructs the explicit bijection between $\mathcal{A}^\circ_n(2431; 1324)|_2^j$ and
$\mathcal{A}^\circ_{j-1}(2431; 1324)$ for `n ≥ 4` and `3 ≤ j ≤ n` (`Lemma 2.2` /
`\label{pan2-1}` of Pan `arXiv:2409.17482v1`), building on `shrinkCycleWord`, `expandCycleWord`,
`expandCycleWord_avoids_perm1324` (`Papers.arxiv_2409_17482.BlockWords`), and
`expandCycleWord_oneLine_avoids_perm2431` (`Papers.arxiv_2409_17482.BlockOneLine`).

## Main declarations

- `Papers.arxiv_2409_17482.cyclicAvoidsAtTwoEquiv`: explicit equivalence proving Lemma 2.2,
  `cyclicAvoidsAtTwo n perm2431 perm1324 j ≃ cyclicAvoidsFinset (j - 1) perm2431 perm1324`.
- `Papers.arxiv_2409_17482.card_cyclicAvoidsAtTwo_eq`: cardinality identity
  `|(cyclicAvoidsAtTwo n perm2431 perm1324 j)| = |(cyclicAvoidsFinset (j - 1) perm2431 perm1324)|`.

## Source correspondence

`main.tex` (`arXiv:2409.17482v1`):
- Lemma 2.2: `cyclicAvoidsAtTwoEquiv`, `card_cyclicAvoidsAtTwo_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17482

open Equiv Equiv.Perm

private lemma finRotate_mk_lt_l {n k : ℕ} (hk : k + 1 < n) :
    finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  ext
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_of_lt (n := m) (k := k) (by omega))

private lemma finRotate_mk_last_l {n : ℕ} (hn : 0 < n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, hn⟩ := by
  ext
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_last (n := m))

private lemma fin_val_add_eq_l {n : ℕ} (a s : Fin n) (h : a.val + s.val < n) :
    (a + s).val = a.val + s.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt h]

private lemma fin_val_add_wrap_l {n : ℕ} (a s : Fin n) (h : n ≤ a.val + s.val) :
    (a + s).val = a.val + s.val - n := by
  have := a.isLt; have := s.isLt
  rw [Fin.val_add, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

private lemma standardCycleForm_apply_finRotate' {n : ℕ} (hn : 0 < n) (π : Perm (Fin n))
    (hπ : π.IsFullCycle) (t : Fin n) :
    π (π.standardCycleForm hπ hn t) = π.standardCycleForm hπ hn (finRotate n t) := by
  have h := congrFun (congrArg DFunLike.coe (cycleFormPerm_mul_finRotate π hπ ⟨0, hn⟩)) t
  simpa only [Perm.mul_apply, standardCycleForm_def] using h.symm

section ShrinkHelpers

private lemma shrinkCycleWord_avoids_perm1324 {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n)
    (w : Perm (Fin n)) (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hge : ∀ t : Fin n, 1 ≤ t.val → t.val < j - 1 → n - j + 2 ≤ (w t).val)
    (hw_avoid : ∀ s : Fin n, (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324) :
    let u := shrinkCycleWord hj hjn w hw0 hge
    ∀ s : Fin (j - 1), (u * finRotate (j - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := by
  intro u s
  have hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩ := shrinkCycleWord_zero hj hjn w hw0 hge
  rw [avoidsPattern_perm1324_iff]
  intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
  simp only [mul_finRotate_pow_apply] at h1 h2 h3
  have hw_lt_iff : ∀ p q : Fin (j - 1), u p < u q →
      w ⟨p.val, by have := p.isLt; omega⟩ < w ⟨q.val, by have := q.isLt; omega⟩ := by
    intro p q hpq
    rw [Fin.lt_def]
    rcases Nat.eq_zero_or_pos p.val with hp0 | hppos <;>
    rcases Nat.eq_zero_or_pos q.val with hq0 | hqpos
    · have : p = q := Fin.ext (hp0.trans hq0.symm)
      rw [this] at hpq; exact absurd hpq (lt_irrefl _)
    · have hwp0 : (w ⟨p.val, by have := p.isLt; omega⟩).val = 0 := by
        have hp_eq : (⟨p.val, by have := p.isLt; omega⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hp0
        rw [hp_eq, hw0]
      have := hge ⟨q.val, by have := q.isLt; omega⟩ (by dsimp; omega) (by dsimp; exact q.isLt)
      omega
    · have hq_eq : q = ⟨0, by omega⟩ := Fin.ext hq0
      rw [hq_eq, hu0] at hpq
      exact absurd hpq (Nat.not_lt_zero _)
    · have h1' : (u p).val = (w ⟨p.val, by have := p.isLt; omega⟩).val - (n - j + 1) :=
        shrinkCycleWord_pos hj hjn w hw0 hge p hppos
      have h2' : (u q).val = (w ⟨q.val, by have := q.isLt; omega⟩).val - (n - j + 1) :=
        shrinkCycleWord_pos hj hjn w hw0 hge q hqpos
      have hpge :=
        hge ⟨p.val, by have := p.isLt; omega⟩ (by dsimp; omega) (by dsimp; exact p.isLt)
      have hqge :=
        hge ⟨q.val, by have := q.isLt; omega⟩ (by dsimp; omega) (by dsimp; exact q.isLt)
      have hlt_v : (u p).val < (u q).val := hpq
      omega
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt; have hd_lt := d.isLt
  have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
  have hcd_v : c.val < d.val := hcd
  by_cases hsame : (d.val + s.val < j - 1) ∨ (j - 1 ≤ a.val + s.val)
  · have hxyzt : (a + s).val < (b + s).val ∧ (b + s).val < (c + s).val ∧
        (c + s).val < (d + s).val := by
      rcases hsame with hlt | hge'
      · have hx_e := fin_val_add_eq_l a s (by omega)
        have hy_e := fin_val_add_eq_l b s (by omega)
        have hz_e := fin_val_add_eq_l c s (by omega)
        have ht_e := fin_val_add_eq_l d s (by omega)
        omega
      · have hx_e := fin_val_add_wrap_l a s hge'
        have hy_e := fin_val_add_wrap_l b s (by omega)
        have hz_e := fin_val_add_wrap_l c s (by omega)
        have ht_e := fin_val_add_wrap_l d s (by omega)
        omega
    have hw0_avoid := (avoidsPattern_perm1324_iff (w * finRotate n ^ 0)).mp (hw_avoid ⟨0, by omega⟩)
    apply hw0_avoid ⟨(a + s).val, by have := (a + s).isLt; omega⟩
      ⟨(b + s).val, by have := (b + s).isLt; omega⟩
      ⟨(c + s).val, by have := (c + s).isLt; omega⟩
      ⟨(d + s).val, by have := (d + s).isLt; omega⟩
      (Fin.mk_lt_mk.mpr hxyzt.1) (Fin.mk_lt_mk.mpr hxyzt.2.1) (Fin.mk_lt_mk.mpr hxyzt.2.2)
    simp only [pow_zero, mul_one]
    exact ⟨hw_lt_iff (a + s) (c + s) h1, hw_lt_iff (c + s) (b + s) h2,
      hw_lt_iff (b + s) (d + s) h3⟩
  · have ha_now : a.val + s.val < j - 1 := by omega
    have hd_wrap : j - 1 ≤ d.val + s.val := by omega
    have hs_lt : s.val < n := by have := s.isLt; omega
    let s' : Fin n := ⟨s.val, hs_lt⟩
    let liftIdx : Fin (j - 1) → Fin n := fun q ↦
      if hq : q.val + s.val < j - 1 then ⟨q.val, by have := q.isLt; omega⟩
      else ⟨n - s.val + (q + s).val, by
        have := (q + s).isLt
        have hqsv := fin_val_add_wrap_l q s (by omega)
        omega⟩
    have hlift_add : ∀ q : Fin (j - 1),
        liftIdx q + s' = ⟨(q + s).val, by have := (q + s).isLt; omega⟩ := by
      intro q
      dsimp only [liftIdx]
      split_ifs with hnow
      · ext; simp [s', Fin.val_add, Nat.mod_eq_of_lt (by omega : q.val + s.val < n),
          Nat.mod_eq_of_lt hnow]
      · have hqsv := fin_val_add_wrap_l q s (by omega)
        ext; simp only [s', Fin.val_add]
        rw [Fin.val_add] at hqsv
        have hs_pos : 0 < s.val := by have := q.isLt; omega
        have heq : (n - s.val + (q.val + s.val) % (j - 1)) + s.val =
            n + (q.val + s.val) % (j - 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hlift_lt : ∀ q₁ q₂ : Fin (j - 1), q₁.val < q₂.val → liftIdx q₁ < liftIdx q₂ := by
      intro q₁ q₂ hq12
      have hq1_lt := q₁.isLt; have hq2_lt := q₂.isLt
      dsimp only [liftIdx]
      split_ifs with h1' h2' h2' <;> apply Fin.mk_lt_mk.mpr
      · exact hq12
      · have hq2s := fin_val_add_wrap_l q₂ s (by omega); omega
      · omega
      · have hq1s := fin_val_add_wrap_l q₁ s (by omega)
        have hq2s := fin_val_add_wrap_l q₂ s (by omega); omega
    have hws' := (avoidsPattern_perm1324_iff (w * finRotate n ^ (s' : ℕ))).mp (hw_avoid s')
    apply hws' (liftIdx a) (liftIdx b) (liftIdx c) (liftIdx d)
      (hlift_lt a b hab_v) (hlift_lt b c hbc_v) (hlift_lt c d hcd_v)
    simp only [mul_finRotate_pow_apply, hlift_add]
    exact ⟨hw_lt_iff (a + s) (c + s) h1, hw_lt_iff (c + s) (b + s) h2,
      hw_lt_iff (b + s) (d + s) h3⟩

private def shrinkLiftVal {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n) (x : Fin (j - 1)) : Fin n :=
  if x.val = 0 then ⟨0, by omega⟩ else ⟨x.val + (n - j + 1), by have := x.isLt; omega⟩

private lemma shrinkLiftVal_strictMono {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n) :
    StrictMono (shrinkLiftVal hj hjn : Fin (j - 1) → Fin n) := by
  intro x y hxy
  have hxy_v : x.val < y.val := hxy
  dsimp only [shrinkLiftVal]
  split_ifs with hx hy hy <;> apply Fin.mk_lt_mk.mpr <;> omega

private lemma shrinkCycleWord_pi_lift {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n)
    (π : Perm (Fin n)) (hcyc : π.IsFullCycle)
    (hpos2 : π.standardCycleForm hcyc (by omega) ⟨j - 1, by omega⟩ = ⟨1, by omega⟩)
    (hge : ∀ t : Fin n, 1 ≤ t.val → t.val < j - 1 →
      n - j + 2 ≤ (π.standardCycleForm hcyc (by omega) t).val) (x : Fin (j - 1)) :
    let w := π.standardCycleForm hcyc (by omega)
    let u := shrinkCycleWord hj hjn w (standardCycleForm_mk_zero π hcyc (by omega)) hge
    let τ := u * finRotate (j - 1) * u⁻¹
    (τ x = ⟨0, by omega⟩ → π (shrinkLiftVal hj hjn x) = ⟨1, by omega⟩) ∧
      (τ x ≠ ⟨0, by omega⟩ → (π (shrinkLiftVal hj hjn x)).val = (τ x).val + (n - j + 1)) := by
  intro w u τ
  let m : ℕ := n - j + 1
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ := standardCycleForm_mk_zero π hcyc (by omega)
  have hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩ := shrinkCycleWord_zero hj hjn w hw0 hge
  have hpi_w : ∀ t : Fin n, π (w t) = w (finRotate n t) :=
    standardCycleForm_apply_finRotate' (by omega) π hcyc
  have hτ_u : ∀ t : Fin (j - 1), τ (u t) = u (finRotate (j - 1) t) := fun t ↦ by
    simp only [τ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  have hx_lt := x.isLt
  by_cases hx0 : x.val = 0
  · have hx_eq : x = ⟨0, by omega⟩ := Fin.ext hx0
    have hτ0_ne : τ x ≠ ⟨0, by omega⟩ := fun h0 ↦ by
      have hk := hτ_u ⟨0, by omega⟩
      rw [hu0, finRotate_mk_lt_l (by omega), ← hx_eq, h0] at hk
      have := congrArg Fin.val (u.injective (hk.symm.trans hu0.symm))
      dsimp at this; omega
    refine ⟨fun h0 ↦ absurd h0 hτ0_ne, fun _ ↦ ?_⟩
    have hlift0 : shrinkLiftVal hj hjn x = ⟨0, by omega⟩ := by simp [shrinkLiftVal, hx0]
    have hkw := hpi_w ⟨0, by omega⟩
    rw [hw0, finRotate_mk_lt_l (by omega)] at hkw
    have hkt := hτ_u ⟨0, by omega⟩
    rw [hu0, finRotate_mk_lt_l (by omega), ← hx_eq] at hkt
    have hw1_ge : n - j + 2 ≤ (w ⟨1, by omega⟩).val :=
      hge ⟨1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have h1_u : (u ⟨1, by omega⟩).val = (w ⟨1, by omega⟩).val - (n - j + 1) :=
      shrinkCycleWord_pos hj hjn w hw0 hge ⟨1, by omega⟩ Nat.zero_lt_one
    have hu01 : (⟨0 + 1, by omega⟩ : Fin (j - 1)) = ⟨1, by omega⟩ := rfl
    have hw01 : (⟨0 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
    rw [hlift0, hkw, hkt, hu01, hw01]
    omega
  · have hlift_x : shrinkLiftVal hj hjn x = ⟨x.val + m, by omega⟩ := by
      simp [shrinkLiftVal, hx0, m]
    let k' : Fin (j - 1) := u.symm x
    have hk'_pos : 0 < k'.val := by
      by_contra h0
      have hk0 : k' = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le h0))
      have hxe : u k' = ⟨0, by omega⟩ := by rw [hk0, hu0]
      rw [u.apply_symm_apply x] at hxe
      have := congrArg Fin.val hxe; dsimp at this; omega
    have hk'_lt := k'.isLt
    let k : Fin n := ⟨k'.val, by omega⟩
    have hwk : w k = shrinkLiftVal hj hjn x := by
      have h1 : (u k').val = (w k).val - (n - j + 1) :=
        shrinkCycleWord_pos hj hjn w hw0 hge k' hk'_pos
      have hk_ge : n - j + 2 ≤ (w k).val := hge k (by dsimp [k]; omega) (by dsimp [k]; omega)
      rw [show u k' = x from u.apply_symm_apply x] at h1
      rw [hlift_x]; exact Fin.ext (by dsimp [m]; omega)
    have hkw := hpi_w k; rw [hwk] at hkw
    have hkt := hτ_u k'; rw [u.apply_symm_apply x] at hkt
    by_cases hlast : k'.val + 1 = j - 1
    · have hk'_last : finRotate (j - 1) k' = ⟨0, by omega⟩ := by
        have heq : k' = ⟨(j - 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [heq, finRotate_mk_last_l (by omega)]
      have hτx0 : τ x = ⟨0, by omega⟩ := by rw [hkt, hk'_last, hu0]
      have hrot_n : finRotate n k = ⟨j - 1, by omega⟩ := by
        change finRotate n ⟨k'.val, by omega⟩ = ⟨j - 1, by omega⟩
        rw [finRotate_mk_lt_l (by omega)]; exact Fin.ext (by dsimp; omega)
      rw [hrot_n, hpos2] at hkw
      exact ⟨fun _ ↦ hkw, fun hne ↦ absurd hτx0 hne⟩
    · have hk'_lt1 : k'.val + 1 < j - 1 := by omega
      have hrot_u : finRotate (j - 1) k' = ⟨k'.val + 1, hk'_lt1⟩ := by
        change finRotate (j - 1) ⟨k'.val, k'.isLt⟩ = ⟨k'.val + 1, hk'_lt1⟩
        exact finRotate_mk_lt_l hk'_lt1
      have hτx_ne : τ x ≠ ⟨0, by omega⟩ := fun h0 ↦ by
        rw [h0, hrot_u] at hkt
        have := congrArg Fin.val (u.injective (hkt.symm.trans hu0.symm))
        dsimp at this; omega
      have hrot_n : finRotate n k = ⟨k'.val + 1, by omega⟩ := by
        change finRotate n ⟨k'.val, by omega⟩ = ⟨k'.val + 1, by omega⟩
        exact finRotate_mk_lt_l (by omega)
      have h1 : (u ⟨k'.val + 1, hk'_lt1⟩).val =
          (w ⟨k'.val + 1, by omega⟩).val - (n - j + 1) :=
        shrinkCycleWord_pos hj hjn w hw0 hge ⟨k'.val + 1, hk'_lt1⟩ (by dsimp; omega)
      have hge1 : n - j + 2 ≤ (w ⟨k'.val + 1, by omega⟩).val :=
        hge ⟨k'.val + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      rw [hrot_u] at hkt
      rw [← hkt] at h1
      rw [hrot_n] at hkw
      refine ⟨fun h0 ↦ absurd h0 hτx_ne, fun _ ↦ ?_⟩
      rw [hkw]
      omega

private lemma shrinkCycleWord_oneLine_avoids_perm2431 {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j)
    (hjn : j ≤ n) {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle
    let w := π.standardCycleForm hcyc (by omega)
    let hge := (val_tail_eq_of_mem_atTwo hn hj hjn hπ).1
    let u := shrinkCycleWord hj hjn w (standardCycleForm_mk_zero π hcyc (by omega)) hge
    (u * finRotate (j - 1) * u⁻¹).AvoidsPattern PatternPerm.perm2431 := by
  intro hcyc w hge u
  let τ : Perm (Fin (j - 1)) := u * finRotate (j - 1) * u⁻¹
  have hall := mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)
  have hpos2 : w ⟨j - 1, by omega⟩ = ⟨1, by omega⟩ := (mem_cyclicAvoidsAtTwo.mp hπ).2.2
  have hpi_lift : ∀ x : Fin (j - 1),
      (τ x = ⟨0, by omega⟩ → π (shrinkLiftVal hj hjn x) = ⟨1, by omega⟩) ∧
        (τ x ≠ ⟨0, by omega⟩ → (π (shrinkLiftVal hj hjn x)).val = (τ x).val + (n - j + 1)) :=
    shrinkCycleWord_pi_lift hn hj hjn π hcyc hpos2 hge
  have hpi_lt : ∀ x y : Fin (j - 1), τ x < τ y →
      π (shrinkLiftVal hj hjn x) < π (shrinkLiftVal hj hjn y) := by
    intro x y hxy
    rw [Fin.lt_def]
    have hxy_v : (τ x).val < (τ y).val := hxy
    have hy_ne : τ y ≠ ⟨0, by omega⟩ := fun h0 ↦ by
      rw [h0] at hxy_v; dsimp at hxy_v; omega
    have hpiy := (hpi_lift y).2 hy_ne
    by_cases hx0 : τ x = ⟨0, by omega⟩
    · have hpix := (hpi_lift x).1 hx0
      have hpiv : (π (shrinkLiftVal hj hjn x)).val = 1 := congrArg Fin.val hpix
      have hy_pos : 0 < (τ y).val := by rw [hx0] at hxy_v; exact hxy_v
      omega
    · have hpix := (hpi_lift x).2 hx0
      rw [hpix, hpiy]
      exact Nat.add_lt_add_right hxy_v (n - j + 1)
  rw [avoidsPattern_perm2431_iff]
  intro i₁ i₂ i₃ i₄ hi₁₂ hi₂₃ hi₃₄ ⟨h1, h2, h3⟩
  have h2431_π := (avoidsPattern_perm2431_iff π).mp hall.avoidsPattern
  apply h2431_π (shrinkLiftVal hj hjn i₁) (shrinkLiftVal hj hjn i₂)
    (shrinkLiftVal hj hjn i₃) (shrinkLiftVal hj hjn i₄)
    (shrinkLiftVal_strictMono hj hjn hi₁₂) (shrinkLiftVal_strictMono hj hjn hi₂₃)
    (shrinkLiftVal_strictMono hj hjn hi₃₄)
  exact ⟨hpi_lt i₄ i₁ h1, hpi_lt i₁ i₃ h2, hpi_lt i₃ i₂ h3⟩

private lemma shrinkCycleWord_mem_cyclicAvoids {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n)
    {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 j) :
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle
    let w := π.standardCycleForm hcyc (by omega)
    let hge := (val_tail_eq_of_mem_atTwo hn hj hjn hπ).1
    let u := shrinkCycleWord hj hjn w (standardCycleForm_mk_zero π hcyc (by omega)) hge
    u * finRotate (j - 1) * u⁻¹ ∈
      cyclicAvoidsFinset (j - 1) PatternPerm.perm2431 PatternPerm.perm1324 := by
  intro hcyc w hge u
  have hw0 := standardCycleForm_mk_zero π hcyc (by omega)
  have hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩ := shrinkCycleWord_zero hj hjn w hw0 hge
  have hu_cyc : (u * finRotate (j - 1) * u⁻¹).IsFullCycle :=
    (isFullCycle_conj_iff u (finRotate (j - 1))).mpr (isFullCycle_finRotate (j - 1))
  have hu_std : (u * finRotate (j - 1) * u⁻¹).standardCycleForm hu_cyc (by omega) = u :=
    standardCycleForm_conj_finRotate_self (by omega) u hu0
  have hall := mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)
  have hw_avoid : ∀ s : Fin n,
      (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := fun s ↦ by
    rcases (isCycleAvoidingAll_iff_forall_shift π _ _).mp hall with ⟨_, _, _, hsh⟩
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s
  have hu_avoid := shrinkCycleWord_avoids_perm1324 hn hj hjn w hw0 hge hw_avoid
  have hu_oneLine := shrinkCycleWord_oneLine_avoids_perm2431 hn hj hjn hπ
  rw [mem_cyclicAvoidsFinset, isCycleAvoidingAll_iff_forall_shift]
  refine ⟨by omega, hu_cyc, hu_oneLine, fun s ↦ ?_⟩
  rw [hu_std]
  exact hu_avoid s

end ShrinkHelpers

section InverseHelpers

private lemma expandCycleWord_mem_cyclicAvoidsAtTwo {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j)
    (hjn : j ≤ n) {σ : Perm (Fin (j - 1))}
    (hσ : σ ∈ cyclicAvoidsFinset (j - 1) PatternPerm.perm2431 PatternPerm.perm1324) :
    let hcyc := (mem_cyclicAvoidsFinset.mp hσ).isFullCycle
    let u := σ.standardCycleForm hcyc (by omega)
    let w := expandCycleWord hj hjn u (standardCycleForm_mk_zero σ hcyc (by omega))
    w * finRotate n * w⁻¹ ∈ cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 j := by
  intro hcyc u w
  have hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
    expandCycleWord_zero hj hjn u (standardCycleForm_mk_zero σ hcyc (by omega))
  have hcyc_w : (w * finRotate n * w⁻¹).IsFullCycle :=
    (isFullCycle_conj_iff w (finRotate n)).mpr (isFullCycle_finRotate n)
  have hw_std : (w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega) = w :=
    standardCycleForm_conj_finRotate_self (by omega) w hw0
  have hall := mem_cyclicAvoidsFinset.mp hσ
  have hu_avoid : ∀ s : Fin (j - 1),
      (u * finRotate (j - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := fun s ↦ by
    rcases (isCycleAvoidingAll_iff_forall_shift σ _ _).mp hall with ⟨_, _, _, hsh⟩
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s
  have hu_oneLine : (u * finRotate (j - 1) * u⁻¹).AvoidsPattern PatternPerm.perm2431 := by
    rw [standardCycleForm_conj_finRotate]
    exact hall.avoidsPattern
  have hmem : w * finRotate n * w⁻¹ ∈
      cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324 := by
    rw [mem_cyclicAvoidsFinset, isCycleAvoidingAll_iff_forall_shift]
    refine ⟨by omega, hcyc_w,
      expandCycleWord_oneLine_avoids_perm2431 hn hj hjn u _ hu_oneLine hu_avoid, fun s ↦ ?_⟩
    rw [hw_std]
    exact expandCycleWord_avoids_perm1324 hn hj hjn u _ hu_avoid s
  refine mem_cyclicAvoidsAtTwo_of_mem (by omega) hjn hmem ?_
  rw [hw_std]
  exact expandCycleWord_pred hj hjn u (standardCycleForm_mk_zero σ hcyc (by omega))

private lemma expandCycleWord_shrinkCycleWord {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n)
    {π : Perm (Fin n)} (hπ : π ∈ cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 j)
    (u' : Perm (Fin (j - 1))) (hu'0 : u' ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu'_eq : ∀ t : Fin (j - 1), u' t =
      shrinkCycleWord hj hjn
        (π.standardCycleForm (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle
          (by omega))
        (standardCycleForm_mk_zero π _ (by omega))
        (val_tail_eq_of_mem_atTwo hn hj hjn hπ).1 t) :
    expandCycleWord hj hjn u' hu'0 =
      π.standardCycleForm (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle
        (by omega) := by
  have hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hπ)).isFullCycle
  let w := π.standardCycleForm hcyc (by omega)
  have hw0 := standardCycleForm_mk_zero π hcyc (by omega)
  have htail := val_tail_eq_of_mem_atTwo hn hj hjn hπ
  ext k
  have hk_lt := k.isLt
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hkeq, expandCycleWord_zero, hw0]
  · rcases lt_trichotomy k.val (j - 1) with hlt | heq | hgt
    · have h1 : (expandCycleWord hj hjn u' hu'0 k).val =
          (u' ⟨k.val, hlt⟩).val + (n - j + 1) := by
        have := congrArg Fin.val (expandCycleWord_lt hj hjn u' hu'0 ⟨k.val, hlt⟩ hkpos)
        exact this
      have h2 : (u' ⟨k.val, hlt⟩).val =
          (shrinkCycleWord hj hjn w hw0 htail.1 ⟨k.val, hlt⟩).val :=
        congrArg Fin.val (hu'_eq ⟨k.val, hlt⟩)
      have h3 : (shrinkCycleWord hj hjn w hw0 htail.1 ⟨k.val, hlt⟩).val =
          (w k).val - (n - j + 1) :=
        shrinkCycleWord_pos hj hjn w hw0 htail.1 ⟨k.val, hlt⟩ hkpos
      have hkge : n - j + 2 ≤ (w k).val := htail.1 k hkpos hlt
      change (expandCycleWord hj hjn u' hu'0 k).val = (w k).val
      omega
    · have hkeq : k = ⟨j - 1, by omega⟩ := Fin.ext heq
      have hpos2 : w ⟨j - 1, by omega⟩ = ⟨1, by omega⟩ := (mem_cyclicAvoidsAtTwo.mp hπ).2.2
      rw [hkeq, expandCycleWord_pred, hpos2]
    · have htail2 : (w k).val = k.val - (j - 1) + 1 := htail.2 k (by omega)
      rw [expandCycleWord_tail hj hjn _ _ k (by omega)]
      dsimp; exact htail2.symm

private lemma shrinkCycleWord_expandCycleWord {n j : ℕ} (hj : 3 ≤ j) (hjn : j ≤ n)
    (u : Perm (Fin (j - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (w' : Perm (Fin n)) (hw'0 : w' ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hge' : ∀ t : Fin n, 1 ≤ t.val → t.val < j - 1 → n - j + 2 ≤ (w' t).val)
    (hw'_eq : ∀ k : Fin n, w' k = expandCycleWord hj hjn u hu0 k) :
    shrinkCycleWord hj hjn w' hw'0 hge' = u := by
  ext k
  have hk_lt := k.isLt
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hkeq, shrinkCycleWord_zero, hu0]
  · have h1 := shrinkCycleWord_pos hj hjn w' hw'0 hge' k hkpos
    have h2 := congrArg Fin.val (hw'_eq ⟨k.val, by omega⟩)
    have h3 := congrArg Fin.val (expandCycleWord_lt hj hjn u hu0 k hkpos)
    dsimp at h1 h2 h3; omega

end InverseHelpers

section Lemma22

/-- **Lemma 2.2**: For `n ≥ 4` and `3 ≤ j ≤ n`, construct an explicit
equivalence `cyclicAvoidsAtTwo n perm2431 perm1324 j ≃ cyclicAvoidsFinset (j - 1) perm2431 perm1324`
mapping `w = (0, c_2, ..., c_{j-1}, 1, 2, ..., n - j + 1)` to `(0, c_2 - m, ..., c_{j-1} - m)`
where `m = n - j + 1`. -/
noncomputable def cyclicAvoidsAtTwoEquiv {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n) :
    {π // π ∈ cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 j} ≃
      {σ // σ ∈ cyclicAvoidsFinset (j - 1) PatternPerm.perm2431 PatternPerm.perm1324} where
  toFun π :=
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset π.2)).isFullCycle
    let w := π.1.standardCycleForm hcyc (by omega)
    let hge := (val_tail_eq_of_mem_atTwo hn hj hjn π.2).1
    let u := shrinkCycleWord hj hjn w (standardCycleForm_mk_zero π.1 hcyc (by omega)) hge
    ⟨u * finRotate (j - 1) * u⁻¹, shrinkCycleWord_mem_cyclicAvoids hn hj hjn π.2⟩
  invFun σ :=
    let hcyc := (mem_cyclicAvoidsFinset.mp σ.2).isFullCycle
    let u := σ.1.standardCycleForm hcyc (by omega)
    let w := expandCycleWord hj hjn u (standardCycleForm_mk_zero σ.1 hcyc (by omega))
    ⟨w * finRotate n * w⁻¹, expandCycleWord_mem_cyclicAvoidsAtTwo hn hj hjn σ.2⟩
  left_inv π := by
    apply Subtype.ext
    have hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset π.2)).isFullCycle
    let w := π.1.standardCycleForm hcyc (by omega)
    have hw0 := standardCycleForm_mk_zero π.1 hcyc (by omega)
    have hge := (val_tail_eq_of_mem_atTwo hn hj hjn π.2).1
    let u := shrinkCycleWord hj hjn w hw0 hge
    have hu0 := shrinkCycleWord_zero hj hjn w hw0 hge
    have hcyc_u : (u * finRotate (j - 1) * u⁻¹).IsFullCycle :=
      (isFullCycle_conj_iff u (finRotate (j - 1))).mpr (isFullCycle_finRotate (j - 1))
    have hu_std : (u * finRotate (j - 1) * u⁻¹).standardCycleForm hcyc_u (by omega) = u :=
      standardCycleForm_conj_finRotate_self (by omega) u hu0
    have hexp := expandCycleWord_shrinkCycleWord hn hj hjn π.2
      ((u * finRotate (j - 1) * u⁻¹).standardCycleForm hcyc_u (by omega))
      (standardCycleForm_mk_zero _ hcyc_u (by omega))
      (fun t ↦ congrFun (congrArg DFunLike.coe hu_std) t)
    dsimp only
    rw [hexp, standardCycleForm_conj_finRotate]
  right_inv σ := by
    apply Subtype.ext
    have hcyc := (mem_cyclicAvoidsFinset.mp σ.2).isFullCycle
    let u := σ.1.standardCycleForm hcyc (by omega)
    have hu0 := standardCycleForm_mk_zero σ.1 hcyc (by omega)
    let w := expandCycleWord hj hjn u hu0
    have hw0 := expandCycleWord_zero hj hjn u hu0
    have hcyc_w : (w * finRotate n * w⁻¹).IsFullCycle :=
      (isFullCycle_conj_iff w (finRotate n)).mpr (isFullCycle_finRotate n)
    have hw_std : (w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega) = w :=
      standardCycleForm_conj_finRotate_self (by omega) w hw0
    have hshr := shrinkCycleWord_expandCycleWord hj hjn u hu0
      ((w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega))
      (standardCycleForm_mk_zero _ hcyc_w (by omega))
      (val_tail_eq_of_mem_atTwo hn hj hjn (expandCycleWord_mem_cyclicAvoidsAtTwo hn hj hjn σ.2)).1
      (fun k ↦ congrFun (congrArg DFunLike.coe hw_std) k)
    dsimp only
    rw [hshr, standardCycleForm_conj_finRotate]

/-- **Lemma 2.2**: For `n ≥ 4` and `3 ≤ j ≤ n`,
`|(cyclicAvoidsAtTwo n perm2431 perm1324 j)| = |(cyclicAvoidsFinset (j - 1) perm2431 perm1324)|`. -/
theorem card_cyclicAvoidsAtTwo_eq {n j : ℕ} (hn : 4 ≤ n) (hj : 3 ≤ j) (hjn : j ≤ n) :
    (cyclicAvoidsAtTwo n PatternPerm.perm2431 PatternPerm.perm1324 j).card =
      (cyclicAvoidsFinset (j - 1) PatternPerm.perm2431 PatternPerm.perm1324).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (cyclicAvoidsAtTwoEquiv hn hj hjn)

end Lemma22

end Papers.arxiv_2409_17482
