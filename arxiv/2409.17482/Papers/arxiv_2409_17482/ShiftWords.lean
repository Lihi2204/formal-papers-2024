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

public import Papers.arxiv_2409_17482.CycleStructure

/-!
# Single-Letter Cycle-Word Shifts for Lemmas 2.3 and 2.5

Defines the single-letter standard-cycle-form contraction `shiftDownCycleWord` and extension
`shiftUpCycleWord`, proves their mutual inverse properties, proves `1324`-avoidance preservation
across all cyclic shifts (`shiftCycleWord_avoids_perm1324_iff`), and proves the shared one-line
conjugate relation (`shiftCycleWord_oneLine_rel`) used by Lemmas 2.3 and 2.5 of Pan
(`arXiv:2409.17482v1`).

## Main declarations

- `Papers.arxiv_2409_17482.shiftDownCycleWord`: maps `(0, 1, c_3, ..., c_n)` to
  `(0, c_3 - 1, ..., c_n - 1)`.
- `Papers.arxiv_2409_17482.shiftUpCycleWord`: maps `(0, u_2, ..., u_{n-1})` to
  `(0, 1, u_2 + 1, ..., u_{n-1} + 1)`.
- `Papers.arxiv_2409_17482.shiftUpCycleWord_shiftDownCycleWord`,
  `Papers.arxiv_2409_17482.shiftDownCycleWord_shiftUpCycleWord`: inverse laws.
- `Papers.arxiv_2409_17482.shiftCycleWord_avoids_perm1324_iff`: preservation of `1324`-avoidance
  across all cyclic shifts.
- `Papers.arxiv_2409_17482.shiftCycleWord_oneLine_rel`: shared conjugate relation for one-line
  `2431`-avoidance.

## Source correspondence

`main.tex` (`arXiv:2409.17482v1`):
- Section 2 (Lemmas 2.3 `\label{pan2-2}` and 2.5 `\label{pan2-4}` shared shift infrastructure).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17482

open Equiv Equiv.Perm

private lemma finRotate_mk_lt_s {n k : ℕ} (hk : k + 1 < n) :
    finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  ext
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_of_lt (n := m) (k := k) (by omega))

private lemma finRotate_mk_last_s {n : ℕ} (hn : 0 < n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, hn⟩ := by
  ext
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_last (n := m))

private lemma fin_val_add_eq_s {n : ℕ} (a s : Fin n) (h : a.val + s.val < n) :
    (a + s).val = a.val + s.val := by
  rw [Fin.val_add, Nat.mod_eq_of_lt h]

private lemma fin_val_add_wrap_s {n : ℕ} (a s : Fin n) (h : n ≤ a.val + s.val) :
    (a + s).val = a.val + s.val - n := by
  have := a.isLt; have := s.isLt
  rw [Fin.val_add, Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]

section ShiftWordDefs

/-- Standard cycle form contraction `(0, 1, c_3, ..., c_n) ↦ (0, c_3 - 1, ..., c_n - 1)` for
`n ≥ 5`: maps `w : Perm (Fin n)` with `w 0 = 0` and `w 1 = 1` to `u : Perm (Fin (n - 1))` given
by `u 0 = 0` and `u t = w (t + 1) - 1` for `0 < t`. -/
noncomputable def shiftDownCycleWord {n : ℕ} (hn : 5 ≤ n) (w : Perm (Fin n))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (hw1 : w ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    Perm (Fin (n - 1)) :=
  have hw_ge2 : ∀ t : Fin (n - 1), 0 < t.val →
      2 ≤ (w ⟨t.val + 1, by have := t.isLt; omega⟩).val := fun t ht ↦ by
    have ht_lt := t.isLt
    have hne0 : (⟨t.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨t.val + 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hw_ne0 : w ⟨t.val + 1, by omega⟩ ≠ ⟨0, by omega⟩ :=
      fun h ↦ hne0 (w.injective (h.trans hw0.symm))
    have hw_ne1 : w ⟨t.val + 1, by omega⟩ ≠ ⟨1, by omega⟩ :=
      fun h ↦ hne1 (w.injective (h.trans hw1.symm))
    by_contra hlt2
    have h01 : (w ⟨t.val + 1, by omega⟩).val = 0 ∨ (w ⟨t.val + 1, by omega⟩).val = 1 := by omega
    rcases h01 with h0 | h1
    · exact hw_ne0 (Fin.ext h0)
    · exact hw_ne1 (Fin.ext h1)
  have hlt : ∀ t : Fin (n - 1),
      (if t.val = 0 then 0 else (w ⟨t.val + 1, by have := t.isLt; omega⟩).val - 1) < n - 1 := by
    intro t
    have ht_lt := t.isLt
    split_ifs with h0
    · omega
    · have hw_lt := (w ⟨t.val + 1, by omega⟩).isLt
      have hw2 := hw_ge2 t (by omega)
      omega
  have hbij : Function.Bijective (fun t : Fin (n - 1) ↦
      (⟨if t.val = 0 then 0 else (w ⟨t.val + 1, by have := t.isLt; omega⟩).val - 1,
        hlt t⟩ : Fin (n - 1))) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun t₁ t₂ heq ↦ ?_, rfl⟩
    have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
    have hval := congrArg Fin.val heq
    dsimp only at hval
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · have hw2 := hw_ge2 t₂ (by omega)
      simp only [h1, ↓reduceIte, h2] at hval; omega
    · have hw1 := hw_ge2 t₁ (by omega)
      simp only [h1, ↓reduceIte, h2] at hval; omega
    · simp only [h1, ↓reduceIte, h2] at hval
      have hw1 := hw_ge2 t₁ (by omega); have hw2 := hw_ge2 t₂ (by omega)
      have hweq : w ⟨t₁.val + 1, by omega⟩ = w ⟨t₂.val + 1, by omega⟩ := Fin.ext (by omega)
      have hinj := congrArg Fin.val (w.injective hweq)
      dsimp at hinj; exact Fin.ext (by omega)
  Equiv.ofBijective _ hbij

/-- `shiftDownCycleWord` fixes `0`. -/
theorem shiftDownCycleWord_zero {n : ℕ} (hn : 5 ≤ n) (w : Perm (Fin n))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (hw1 : w ⟨1, by omega⟩ = ⟨1, by omega⟩) :
    shiftDownCycleWord hn w hw0 hw1 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [shiftDownCycleWord]

/-- Relation `(w (p + 1)).val = (shiftDownCycleWord hn w hw0 hw1 p).val + 1`. -/
theorem shiftDownCycleWord_rel {n : ℕ} (hn : 5 ≤ n) (w : Perm (Fin n))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (hw1 : w ⟨1, by omega⟩ = ⟨1, by omega⟩)
    (p : Fin (n - 1)) :
    (w ⟨p.val + 1, by have := p.isLt; omega⟩).val =
      (shiftDownCycleWord hn w hw0 hw1 p).val + 1 := by
  have hp_lt := p.isLt
  rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
  · have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
    rw [hp_eq, shiftDownCycleWord_zero]
    have h1 : (⟨0 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
    rw [h1, hw1]
  · have hne0 : p.val ≠ 0 := by omega
    have hne0' : (⟨p.val + 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne1' : (⟨p.val + 1, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    have hw_ne0 : w ⟨p.val + 1, by omega⟩ ≠ ⟨0, by omega⟩ :=
      fun h ↦ hne0' (w.injective (h.trans hw0.symm))
    have hw_ne1 : w ⟨p.val + 1, by omega⟩ ≠ ⟨1, by omega⟩ :=
      fun h ↦ hne1' (w.injective (h.trans hw1.symm))
    have hw_ge2 : 2 ≤ (w ⟨p.val + 1, by omega⟩).val := by
      by_contra hlt2
      have h01 : (w ⟨p.val + 1, by omega⟩).val = 0 ∨ (w ⟨p.val + 1, by omega⟩).val = 1 := by omega
      rcases h01 with h0 | h1
      · exact hw_ne0 (Fin.ext h0)
      · exact hw_ne1 (Fin.ext h1)
    simp only [shiftDownCycleWord, Equiv.ofBijective_apply, hne0, ↓reduceIte]
    omega

/-- Inverse standard cycle form extension
`(0, u_2, ..., u_{n-1}) ↦ (0, 1, u_2 + 1, ..., u_{n-1} + 1)`
for `n ≥ 5`: maps `u : Perm (Fin (n - 1))` with `u 0 = 0` to `w : Perm (Fin n)` with `w 0 = 0`,
`w 1 = 1`, and `w t = u (t - 1) + 1` for `2 ≤ t`. -/
noncomputable def shiftUpCycleWord {n : ℕ} (hn : 5 ≤ n) (u : Perm (Fin (n - 1)))
    (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) : Perm (Fin n) :=
  have hu_pos : ∀ x : Fin (n - 1), 0 < x.val → 1 ≤ (u x).val := fun x hx ↦ by
    by_contra h0
    have hx0 : u x = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le h0))
    have := congrArg Fin.val (u.injective (hx0.trans hu0.symm))
    dsimp at this; omega
  let f : Fin n → ℕ := fun t ↦
    if t.val = 0 then 0
    else if t.val = 1 then 1
    else (u ⟨t.val - 1, by have := t.isLt; omega⟩).val + 1
  have hf_lt : ∀ t : Fin n, f t < n := by
    intro t
    have ht := t.isLt
    dsimp only [f]
    split_ifs with h0 h1
    · omega
    · omega
    · have hu_lt := (u ⟨t.val - 1, by omega⟩).isLt; omega
  have hbij : Function.Bijective (fun t : Fin n ↦ (⟨f t, hf_lt t⟩ : Fin n)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun t₁ t₂ heq ↦ ?_, rfl⟩
    have ht₁ := t₁.isLt; have ht₂ := t₂.isLt
    have hval := congrArg Fin.val heq
    dsimp only [f] at hval
    by_cases h10 : t₁.val = 0 <;> by_cases h20 : t₂.val = 0
    · exact Fin.ext (h10.trans h20.symm)
    · rw [ite_eq_left h10, ite_eq_right h20] at hval
      split_ifs at hval
    · rw [ite_eq_right h10, ite_eq_left h20] at hval
      split_ifs at hval
    · rw [ite_eq_right h10, ite_eq_right h20] at hval
      by_cases h11 : t₁.val = 1 <;> by_cases h21 : t₂.val = 1
      · exact Fin.ext (h11.trans h21.symm)
      · rw [ite_eq_left h11, ite_eq_right h21] at hval
        have := hu_pos ⟨t₂.val - 1, by omega⟩ (by dsimp; omega); omega
      · rw [ite_eq_right h11, ite_eq_left h21] at hval
        have := hu_pos ⟨t₁.val - 1, by omega⟩ (by dsimp; omega); omega
      · rw [ite_eq_right h11, ite_eq_right h21] at hval
        have hueq : u ⟨t₁.val - 1, by omega⟩ = u ⟨t₂.val - 1, by omega⟩ := Fin.ext (by omega)
        have := congrArg Fin.val (u.injective hueq)
        dsimp at this; exact Fin.ext (by omega)
  Equiv.ofBijective _ hbij

/-- `shiftUpCycleWord` fixes `0`. -/
theorem shiftUpCycleWord_zero {n : ℕ} (hn : 5 ≤ n) (u : Perm (Fin (n - 1)))
    (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    shiftUpCycleWord hn u hu0 ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  ext; simp [shiftUpCycleWord]

/-- `shiftUpCycleWord` fixes `1`. -/
theorem shiftUpCycleWord_one {n : ℕ} (hn : 5 ≤ n) (u : Perm (Fin (n - 1)))
    (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) :
    shiftUpCycleWord hn u hu0 ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
  ext; simp [shiftUpCycleWord]

/-- Relation `(shiftUpCycleWord hn u hu0 (p + 1)).val = (u p).val + 1`. -/
theorem shiftUpCycleWord_rel {n : ℕ} (hn : 5 ≤ n) (u : Perm (Fin (n - 1)))
    (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) (p : Fin (n - 1)) :
    (shiftUpCycleWord hn u hu0 ⟨p.val + 1, by have := p.isLt; omega⟩).val = (u p).val + 1 := by
  have hp_lt := p.isLt
  rcases Nat.eq_zero_or_pos p.val with hp0 | hppos
  · have hp_eq : p = ⟨0, by omega⟩ := Fin.ext hp0
    rw [hp_eq, hu0]
    have h1 : (⟨0 + 1, by omega⟩ : Fin n) = ⟨1, by omega⟩ := rfl
    rw [h1, shiftUpCycleWord_one]
  · have hne0 : p.val + 1 ≠ 0 := by omega
    have hne1 : p.val + 1 ≠ 1 := by omega
    have hpeq : (⟨(p.val + 1) - 1, by omega⟩ : Fin (n - 1)) = p := Fin.ext (by simp)
    simp only [shiftUpCycleWord, Equiv.ofBijective_apply, hne0, ↓reduceIte, hne1, hpeq]

/-- Left-inverse helper: `shiftUpCycleWord` recovers `w` from any permutation pointwise equal to
`shiftDownCycleWord hn w hw0 hw1`. -/
theorem shiftUpCycleWord_shiftDownCycleWord {n : ℕ} (hn : 5 ≤ n) (w : Perm (Fin n))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (hw1 : w ⟨1, by omega⟩ = ⟨1, by omega⟩)
    (u : Perm (Fin (n - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu_eq : ∀ k : Fin (n - 1), u k = shiftDownCycleWord hn w hw0 hw1 k) :
    shiftUpCycleWord hn u hu0 = w := by
  ext k
  have hk_lt := k.isLt
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · have hkeq : k = ⟨0, by omega⟩ := Fin.ext hk0
    rw [hkeq, shiftUpCycleWord_zero, hw0]
  · have hrel_up := shiftUpCycleWord_rel hn u hu0 ⟨k.val - 1, by omega⟩
    have hrel_dn := shiftDownCycleWord_rel hn w hw0 hw1 ⟨k.val - 1, by omega⟩
    have hkeq : (⟨(k.val - 1) + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
    have huk := congrArg Fin.val (hu_eq ⟨k.val - 1, by omega⟩)
    rw [hkeq] at hrel_up hrel_dn
    omega

/-- Right-inverse helper: `shiftDownCycleWord` recovers `u` from any permutation pointwise equal to
`shiftUpCycleWord hn u hu0`. -/
theorem shiftDownCycleWord_shiftUpCycleWord {n : ℕ} (hn : 5 ≤ n) (u : Perm (Fin (n - 1)))
    (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩) (w : Perm (Fin n))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (hw1 : w ⟨1, by omega⟩ = ⟨1, by omega⟩)
    (hw_eq : ∀ k : Fin n, w k = shiftUpCycleWord hn u hu0 k) :
    shiftDownCycleWord hn w hw0 hw1 = u := by
  ext k
  have hk_lt := k.isLt
  have hrel_dn := shiftDownCycleWord_rel hn w hw0 hw1 k
  have hrel_up := shiftUpCycleWord_rel hn u hu0 k
  have hwk := congrArg Fin.val (hw_eq ⟨k.val + 1, by omega⟩)
  omega

end ShiftWordDefs

section ShiftAvoids1324

private lemma shiftCycleWord_avoids_1324_fwd {n : ℕ} (hn : 5 ≤ n)
    (w : Perm (Fin n)) (u : Perm (Fin (n - 1)))
    (hrel : ∀ p : Fin (n - 1), (w ⟨p.val + 1, by have := p.isLt; omega⟩).val = (u p).val + 1)
    (hw_avoid : ∀ s : Fin n, (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324) :
    ∀ s : Fin (n - 1), (u * finRotate (n - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := by
  intro s
  rw [avoidsPattern_perm1324_iff]
  intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
  simp only [mul_finRotate_pow_apply] at h1 h2 h3
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt; have hd_lt := d.isLt
  have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
  have hcd_v : c.val < d.val := hcd
  have hw_lt : ∀ p q : Fin (n - 1), u p < u q →
      w ⟨p.val + 1, by have := p.isLt; omega⟩ < w ⟨q.val + 1, by have := q.isLt; omega⟩ := by
    intro p q hpq
    rw [Fin.lt_def]
    have h1' := hrel p; have h2' := hrel q; have hv : (u p).val < (u q).val := hpq
    omega
  by_cases hsame : (d.val + s.val < n - 1) ∨ (n - 1 ≤ a.val + s.val)
  · have hxyzt : (a + s).val < (b + s).val ∧ (b + s).val < (c + s).val ∧
        (c + s).val < (d + s).val := by
      rcases hsame with hlt | hge
      · have hx_e := fin_val_add_eq_s a s (by omega)
        have hy_e := fin_val_add_eq_s b s (by omega)
        have hz_e := fin_val_add_eq_s c s (by omega)
        have ht_e := fin_val_add_eq_s d s (by omega)
        omega
      · have hx_e := fin_val_add_wrap_s a s hge
        have hy_e := fin_val_add_wrap_s b s (by omega)
        have hz_e := fin_val_add_wrap_s c s (by omega)
        have ht_e := fin_val_add_wrap_s d s (by omega)
        omega
    have hw0_avoid := (avoidsPattern_perm1324_iff (w * finRotate n ^ 0)).mp (hw_avoid ⟨0, by omega⟩)
    apply hw0_avoid ⟨(a + s).val + 1, by have := (a + s).isLt; omega⟩
      ⟨(b + s).val + 1, by have := (b + s).isLt; omega⟩
      ⟨(c + s).val + 1, by have := (c + s).isLt; omega⟩
      ⟨(d + s).val + 1, by have := (d + s).isLt; omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
    simp only [pow_zero, mul_one]
    exact ⟨hw_lt (a + s) (c + s) h1, hw_lt (c + s) (b + s) h2, hw_lt (b + s) (d + s) h3⟩
  · have ha_now : a.val + s.val < n - 1 := by omega
    have hd_wrap : n - 1 ≤ d.val + s.val := by omega
    have hs_lt : s.val + 1 < n := by have := s.isLt; omega
    let s' : Fin n := ⟨s.val + 1, hs_lt⟩
    let liftIdx : Fin (n - 1) → Fin n := fun q ↦
      if hq : q.val + s.val < n - 1 then ⟨q.val, by have := q.isLt; omega⟩
      else ⟨n - s.val + (q + s).val, by
        have := (q + s).isLt
        have hqsv := fin_val_add_wrap_s q s (by omega)
        omega⟩
    have hlift_add : ∀ q : Fin (n - 1),
        liftIdx q + s' = ⟨(q + s).val + 1, by have := (q + s).isLt; omega⟩ := by
      intro q
      dsimp only [liftIdx]
      split_ifs with hnow
      · ext; simp only [s', Fin.val_add]
        rw [Nat.mod_eq_of_lt (by omega : q.val + (s.val + 1) < n), Nat.mod_eq_of_lt hnow]
        omega
      · have hqsv := fin_val_add_wrap_s q s (by omega)
        ext; simp only [s', Fin.val_add]
        rw [Fin.val_add] at hqsv
        have hs_pos : 0 < s.val := by have := q.isLt; omega
        have heq : (n - s.val + (q.val + s.val) % (n - 1)) + (s.val + 1) =
            n + ((q.val + s.val) % (n - 1) + 1) := by omega
        rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hlift_lt : ∀ q₁ q₂ : Fin (n - 1), q₁.val < q₂.val → liftIdx q₁ < liftIdx q₂ := by
      intro q₁ q₂ hq12
      have hq1_lt := q₁.isLt; have hq2_lt := q₂.isLt
      dsimp only [liftIdx]
      split_ifs with h1' h2' h2' <;> apply Fin.mk_lt_mk.mpr
      · exact hq12
      · have hq2s := fin_val_add_wrap_s q₂ s (by omega); omega
      · omega
      · have hq1s := fin_val_add_wrap_s q₁ s (by omega)
        have hq2s := fin_val_add_wrap_s q₂ s (by omega); omega
    have hws' := (avoidsPattern_perm1324_iff (w * finRotate n ^ (s' : ℕ))).mp (hw_avoid s')
    apply hws' (liftIdx a) (liftIdx b) (liftIdx c) (liftIdx d)
      (hlift_lt a b hab_v) (hlift_lt b c hbc_v) (hlift_lt c d hcd_v)
    simp only [mul_finRotate_pow_apply, hlift_add]
    exact ⟨hw_lt (a + s) (c + s) h1, hw_lt (c + s) (b + s) h2, hw_lt (b + s) (d + s) h3⟩

private lemma shiftCycleWord_avoids_1324_bwd {n : ℕ} (hn : 5 ≤ n)
    (w : Perm (Fin n)) (u : Perm (Fin (n - 1)))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hrel : ∀ p : Fin (n - 1), (w ⟨p.val + 1, by have := p.isLt; omega⟩).val = (u p).val + 1)
    (hu_avoid : ∀ s : Fin (n - 1),
      (u * finRotate (n - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324) :
    ∀ s : Fin n, (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := by
  intro s
  rw [avoidsPattern_perm1324_iff]
  intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
  simp only [mul_finRotate_pow_apply] at h1 h2 h3
  have ha_lt := a.isLt; have hb_lt := b.isLt; have hc_lt := c.isLt; have hd_lt := d.isLt
  have hab_v : a.val < b.val := hab; have hbc_v : b.val < c.val := hbc
  have hcd_v : c.val < d.val := hcd
  have hw0_val : (w ⟨0, by omega⟩).val = 0 := congrArg Fin.val hw0
  have hy_ne0 : (b + s).val ≠ 0 := fun h0 ↦ by
    have : b + s = ⟨0, by omega⟩ := Fin.ext h0
    rw [this] at h2; have : (w (c + s)).val < (w ⟨0, by omega⟩).val := h2; omega
  have hz_ne0 : (c + s).val ≠ 0 := fun h0 ↦ by
    have : c + s = ⟨0, by omega⟩ := Fin.ext h0
    rw [this] at h1; have : (w (a + s)).val < (w ⟨0, by omega⟩).val := h1; omega
  have ht_ne0 : (d + s).val ≠ 0 := fun h0 ↦ by
    have : d + s = ⟨0, by omega⟩ := Fin.ext h0
    rw [this] at h3; have : (w (b + s)).val < (w ⟨0, by omega⟩).val := h3; omega
  have hu_lt : ∀ p q : Fin n, 0 < p.val → 0 < q.val →
      w p < w q → u ⟨p.val - 1, by have := p.isLt; omega⟩ <
        u ⟨q.val - 1, by have := q.isLt; omega⟩ := by
    intro p q hp hq hpq
    rw [Fin.lt_def]
    have hpeq : (⟨(p.val - 1) + 1, by have := p.isLt; omega⟩ : Fin n) = p :=
      Fin.ext (by dsimp; omega)
    have hqeq : (⟨(q.val - 1) + 1, by have := q.isLt; omega⟩ : Fin n) = q :=
      Fin.ext (by dsimp; omega)
    have h1' := hrel ⟨p.val - 1, by have := p.isLt; omega⟩
    have h2' := hrel ⟨q.val - 1, by have := q.isLt; omega⟩
    rw [hpeq] at h1'; rw [hqeq] at h2'
    have hv : (w p).val < (w q).val := hpq
    omega
  by_cases hx0 : (a + s).val = 0
  · have hyzt : (b + s).val < (c + s).val ∧ (c + s).val < (d + s).val := by
      by_cases hs0 : s.val = 0
      · have hx_e := fin_val_add_eq_s a s (by omega)
        have hy_e := fin_val_add_eq_s b s (by omega)
        have hz_e := fin_val_add_eq_s c s (by omega)
        have ht_e := fin_val_add_eq_s d s (by omega)
        omega
      · have ha_wrap : n ≤ a.val + s.val := by
          by_contra hnow
          have := fin_val_add_eq_s a s (by omega); omega
        have hy_e := fin_val_add_wrap_s b s (by omega)
        have hz_e := fin_val_add_wrap_s c s (by omega)
        have ht_e := fin_val_add_wrap_s d s (by omega)
        omega
    have hy_ge2 : 2 ≤ (b + s).val := by
      by_contra hlt2
      have hy_val : (b + s).val = 1 :=
        Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hlt2)) (Nat.pos_of_ne_zero hy_ne0)
      have hy_eq1 : b + s = ⟨1, by omega⟩ := Fin.ext hy_val
      have hw_bs : (w (b + s)).val = 1 := by
        rw [hy_eq1]
        have h0' := hrel ⟨0, by omega⟩
        have hu0v : (u ⟨0, by omega⟩).val = 0 := congrArg Fin.val hu0
        have heq1 : (⟨(⟨0, by omega⟩ : Fin (n - 1)).val + 1, by omega⟩ : Fin n) =
            ⟨1, by omega⟩ := rfl
        rw [heq1] at h0'; omega
      have hax : a + s = ⟨0, by omega⟩ := Fin.ext hx0
      have hwa : (w (a + s)).val = 0 := by rw [hax, hw0]
      have h1v : (w (a + s)).val < (w (c + s)).val := h1
      have h2v : (w (c + s)).val < (w (b + s)).val := h2
      omega
    have hu0_avoid := (avoidsPattern_perm1324_iff (u * finRotate (n - 1) ^ 0)).mp
      (hu_avoid ⟨0, by omega⟩)
    apply hu0_avoid ⟨0, by omega⟩ ⟨(b + s).val - 1, by have := (b + s).isLt; omega⟩
      ⟨(c + s).val - 1, by have := (c + s).isLt; omega⟩
      ⟨(d + s).val - 1, by have := (d + s).isLt; omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by omega))
    simp only [pow_zero, mul_one]
    refine ⟨Fin.lt_def.mpr ?_, hu_lt (c + s) (b + s) (Nat.pos_of_ne_zero hz_ne0)
      (Nat.pos_of_ne_zero hy_ne0) h2,
      hu_lt (b + s) (d + s) (Nat.pos_of_ne_zero hy_ne0) (Nat.pos_of_ne_zero ht_ne0) h3⟩
    rw [hu0]
    have hz_ne0' : (⟨(c + s).val - 1, by have := (c + s).isLt; omega⟩ : Fin (n - 1)) ≠
        ⟨0, by omega⟩ := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    by_contra h0
    have : u ⟨(c + s).val - 1, by have := (c + s).isLt; omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by dsimp at h0 ⊢; omega)
    exact hz_ne0' (u.injective (this.trans hu0.symm))
  · have hx_pos : 0 < (a + s).val := Nat.pos_of_ne_zero hx0
    by_cases hsame : (d.val + s.val < n) ∨ (n ≤ a.val + s.val)
    · have hxyzt : (a + s).val < (b + s).val ∧ (b + s).val < (c + s).val ∧
          (c + s).val < (d + s).val := by
        rcases hsame with hlt | hge
        · have hx_e := fin_val_add_eq_s a s (by omega)
          have hy_e := fin_val_add_eq_s b s (by omega)
          have hz_e := fin_val_add_eq_s c s (by omega)
          have ht_e := fin_val_add_eq_s d s (by omega)
          omega
        · have hx_e := fin_val_add_wrap_s a s hge
          have hy_e := fin_val_add_wrap_s b s (by omega)
          have hz_e := fin_val_add_wrap_s c s (by omega)
          have ht_e := fin_val_add_wrap_s d s (by omega)
          omega
      have hu0_avoid := (avoidsPattern_perm1324_iff (u * finRotate (n - 1) ^ 0)).mp
        (hu_avoid ⟨0, by omega⟩)
      apply hu0_avoid ⟨(a + s).val - 1, by have := (a + s).isLt; omega⟩
        ⟨(b + s).val - 1, by have := (b + s).isLt; omega⟩
        ⟨(c + s).val - 1, by have := (c + s).isLt; omega⟩
        ⟨(d + s).val - 1, by have := (d + s).isLt; omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega))
      simp only [pow_zero, mul_one]
      exact ⟨hu_lt (a + s) (c + s) hx_pos (Nat.pos_of_ne_zero hz_ne0) h1,
        hu_lt (c + s) (b + s) (Nat.pos_of_ne_zero hz_ne0) (Nat.pos_of_ne_zero hy_ne0) h2,
        hu_lt (b + s) (d + s) (Nat.pos_of_ne_zero hy_ne0) (Nat.pos_of_ne_zero ht_ne0) h3⟩
    · have ha_now : a.val + s.val < n := by omega
      have hd_wrap : n ≤ d.val + s.val := by omega
      have ht_e := fin_val_add_wrap_s d s hd_wrap
      have hs_ge2 : 2 ≤ s.val := by omega
      let s' : Fin (n - 1) := ⟨s.val - 1, by have := s.isLt; omega⟩
      let proj : Fin n → Fin (n - 1) := fun q ↦
        if hq : q.val + s.val < n then ⟨q.val, by have := s.isLt; omega⟩
        else ⟨q.val - 1, by have := q.isLt; omega⟩
      have hproj_add : ∀ q : Fin n, (q + s).val ≠ 0 →
          (proj q + s').val = (q + s).val - 1 := by
        intro q hq0
        dsimp only [proj, s']
        split_ifs with hq
        · have hqs := fin_val_add_eq_s q s hq
          rw [Fin.val_add, Nat.mod_eq_of_lt (by omega : q.val + (s.val - 1) < n - 1)]; omega
        · have hqs := fin_val_add_wrap_s q s (by omega)
          have hne : q.val + s.val ≠ n := fun heq ↦ by
            have : (q + s).val = 0 := by rw [Fin.val_add, heq, Nat.mod_self]
            exact hq0 this
          rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega : n - 1 ≤ (q.val - 1) + (s.val - 1)),
            Nat.mod_eq_of_lt (by have := q.isLt; have := s.isLt; omega)]
          omega
      have hproj_lt : ∀ q₁ q₂ : Fin n, (q₁ + s).val ≠ 0 → (q₂ + s).val ≠ 0 →
          q₁.val < q₂.val → proj q₁ < proj q₂ := by
        intro q₁ q₂ hq1 hq2 hq12
        dsimp only [proj]
        split_ifs with h1' h2' h2' <;> apply Fin.mk_lt_mk.mpr
        · exact hq12
        · have hne2 : q₂.val + s.val ≠ n := fun heq ↦ by
            have : (q₂ + s).val = 0 := by rw [Fin.val_add, heq, Nat.mod_self]
            exact hq2 this
          omega
        · omega
        · omega
      have hus' := (avoidsPattern_perm1324_iff (u * finRotate (n - 1) ^ (s' : ℕ))).mp (hu_avoid s')
      apply hus' (proj a) (proj b) (proj c) (proj d)
        (hproj_lt a b hx0 hy_ne0 hab_v) (hproj_lt b c hy_ne0 hz_ne0 hbc_v)
        (hproj_lt c d hz_ne0 ht_ne0 hcd_v)
      simp only [mul_finRotate_pow_apply]
      have hfix : ∀ q : Fin n, (q + s).val ≠ 0 →
          proj q + s' = ⟨(q + s).val - 1, by have := (q + s).isLt; omega⟩ := fun q hq0 ↦
        Fin.ext (hproj_add q hq0)
      rw [hfix a hx0, hfix b hy_ne0, hfix c hz_ne0, hfix d ht_ne0]
      exact ⟨hu_lt (a + s) (c + s) hx_pos (Nat.pos_of_ne_zero hz_ne0) h1,
        hu_lt (c + s) (b + s) (Nat.pos_of_ne_zero hz_ne0) (Nat.pos_of_ne_zero hy_ne0) h2,
        hu_lt (b + s) (d + s) (Nat.pos_of_ne_zero hy_ne0) (Nat.pos_of_ne_zero ht_ne0) h3⟩

/-- Shared characterization: when `w 0 = 0`, `u 0 = 0`, and `w (p + 1) = u p + 1` for all
`p : Fin (n - 1)`, `w` avoids `1324` across all cyclic shifts iff `u` does. -/
theorem shiftCycleWord_avoids_perm1324_iff {n : ℕ} (hn : 5 ≤ n)
    (w : Perm (Fin n)) (u : Perm (Fin (n - 1)))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hrel : ∀ p : Fin (n - 1), (w ⟨p.val + 1, by have := p.isLt; omega⟩).val = (u p).val + 1) :
    (∀ s : Fin n, (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324) ↔
      (∀ s : Fin (n - 1),
        (u * finRotate (n - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324) :=
  ⟨shiftCycleWord_avoids_1324_fwd hn w u hrel, shiftCycleWord_avoids_1324_bwd hn w u hw0 hu0 hrel⟩

end ShiftAvoids1324

section ShiftOneLineRel

/-- Shared conjugate step relating `π = w * finRotate n * w⁻¹` and
`τ = u * finRotate (n - 1) * u⁻¹` whenever `w 0 = 0`, `u 0 = 0`, and
`(w (p + 1)).val = (u p).val + 1`. -/
theorem shiftCycleWord_oneLine_rel {n : ℕ} (hn : 5 ≤ n)
    (w : Perm (Fin n)) (u : Perm (Fin (n - 1)))
    (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hrel : ∀ p : Fin (n - 1), (w ⟨p.val + 1, by have := p.isLt; omega⟩).val = (u p).val + 1)
    (y : Fin (n - 1)) :
    ((u * finRotate (n - 1) * u⁻¹) y = ⟨0, by omega⟩ →
      (w * finRotate n * w⁻¹) ⟨y.val + 1, by have := y.isLt; omega⟩ = ⟨0, by omega⟩) ∧
    ((u * finRotate (n - 1) * u⁻¹) y ≠ ⟨0, by omega⟩ →
      ((w * finRotate n * w⁻¹) ⟨y.val + 1, by have := y.isLt; omega⟩).val =
        ((u * finRotate (n - 1) * u⁻¹) y).val + 1) := by
  let π : Perm (Fin n) := w * finRotate n * w⁻¹
  let τ : Perm (Fin (n - 1)) := u * finRotate (n - 1) * u⁻¹
  have hy_lt := y.isLt
  let k' : Fin (n - 1) := u.symm y
  let k : Fin n := ⟨k'.val + 1, by omega⟩
  have hwk : w k = ⟨y.val + 1, by omega⟩ := by
    apply Fin.ext
    have h1 := hrel k'
    rw [u.apply_symm_apply y] at h1
    exact h1
  have hkw : π ⟨y.val + 1, by omega⟩ = w (finRotate n k) := by
    rw [← hwk]
    simp only [π, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
  have hku : τ y = u (finRotate (n - 1) k') := by
    conv_lhs => rw [← u.apply_symm_apply y]
    simp only [τ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
    rfl
  by_cases hlast : k'.val + 1 = n - 1
  · have hk'_last : finRotate (n - 1) k' = ⟨0, by omega⟩ := by
      have heq : k' = ⟨(n - 1) - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [heq, finRotate_mk_last_s (by omega)]
    have hτy0 : τ y = ⟨0, by omega⟩ := by rw [hku, hk'_last, hu0]
    have hk_last : finRotate n k = ⟨0, by omega⟩ := by
      have heq : k = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp [k]; omega)
      rw [heq, finRotate_mk_last_s (by omega)]
    have hπy0 : π ⟨y.val + 1, by omega⟩ = ⟨0, by omega⟩ := by rw [hkw, hk_last, hw0]
    exact ⟨fun _ ↦ hπy0, fun hne ↦ absurd hτy0 hne⟩
  · have hk'_lt : k'.val + 1 < n - 1 := by have := k'.isLt; omega
    have hrot_u : finRotate (n - 1) k' = ⟨k'.val + 1, hk'_lt⟩ := by
      change finRotate (n - 1) ⟨k'.val, k'.isLt⟩ = ⟨k'.val + 1, hk'_lt⟩
      exact finRotate_mk_lt_s hk'_lt
    have hτy_ne : τ y ≠ ⟨0, by omega⟩ := fun h0 ↦ by
      rw [h0, hrot_u] at hku
      have := congrArg Fin.val (u.injective (hku.symm.trans hu0.symm))
      dsimp at this; omega
    have hrot_n : finRotate n k = ⟨(⟨k'.val + 1, hk'_lt⟩ : Fin (n - 1)).val + 1, by omega⟩ := by
      change finRotate n ⟨k'.val + 1, by omega⟩ = ⟨(k'.val + 1) + 1, by omega⟩
      exact finRotate_mk_lt_s (by omega)
    have hrel_next := hrel ⟨k'.val + 1, hk'_lt⟩
    rw [hrot_n] at hkw
    rw [hrot_u] at hku
    refine ⟨fun h0 ↦ absurd h0 hτy_ne, fun _ ↦ ?_⟩
    rw [hkw, hrel_next, ← hku]

end ShiftOneLineRel

end Papers.arxiv_2409_17482
