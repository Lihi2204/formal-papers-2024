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

public import Papers.arxiv_2409_17482.Lemma22
public import Papers.arxiv_2409_17482.ShiftWords

/-!
# Endpoint Cycle-Position Bijections for `A°_n(2431; 1324)|_2^2|_3^j` (Lemmas 2.3 and 2.5)

Constructs the two endpoint bijections for $\mathcal{A}^\circ_n(2431; 1324)|_2^2|_3^j$ at `j = n`
and `j = 3` (`n ≥ 5`) from Pan `arXiv:2409.17482v1`, built on `shiftDownCycleWord`,
`shiftUpCycleWord`, `shiftCycleWord_avoids_perm1324_iff`, and `shiftCycleWord_oneLine_rel`
(`Papers.arxiv_2409_17482.ShiftWords`):
- **Lemma 2.3**:
  $\mathcal{A}^\circ_n(2431; 1324)|_2^2|_3^n \simeq \mathcal{A}^\circ_{n-1}(2431; 1324)|_2^{n-1}$,
  hence $|\mathcal{A}^\circ_n(2431; 1324)|_2^2|_3^n| = |\mathcal{A}^\circ_{n-2}(2431; 1324)|$
  by Lemma 2.2;
- **Lemma 2.5**:
  $\mathcal{A}^\circ_n(2431; 1324)|_2^2|_3^3 \simeq \mathcal{A}^\circ_{n-1}(2431; 1324)|_2^2$.

## Main declarations

- `Papers.arxiv_2409_17482.cyclicAvoidsAtTwoAtThreeEndEquiv`,
  `Papers.arxiv_2409_17482.card_cyclicAvoidsAtTwoAtThree_end`: Lemma 2.3.
- `Papers.arxiv_2409_17482.cyclicAvoidsAtTwoAtThreeStartEquiv`,
  `Papers.arxiv_2409_17482.card_cyclicAvoidsAtTwoAtThree_start`: Lemma 2.5.

## Source correspondence

`main.tex` (`arXiv:2409.17482v1`):
- Lemma 2.3: `cyclicAvoidsAtTwoAtThreeEndEquiv`,
  `card_cyclicAvoidsAtTwoAtThree_end`.
- Lemma 2.5: `cyclicAvoidsAtTwoAtThreeStartEquiv`,
  `card_cyclicAvoidsAtTwoAtThree_start`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17482

open Equiv Equiv.Perm

private lemma finRotate_mk_lt'' {n k : ℕ} (hk : k + 1 < n) :
    finRotate n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
  ext
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_of_lt (n := m) (k := k) (by omega))

private lemma finRotate_mk_last'' {n : ℕ} (hn : 0 < n) :
    finRotate n ⟨n - 1, by omega⟩ = ⟨0, hn⟩ := by
  ext
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact congrArg Fin.val (finRotate_last (n := m))

section ShiftOneLineHelpers

private lemma shiftDownCycleWord_oneLine_avoids_perm2431 {n : ℕ} (hn : 5 ≤ n)
    (w : Perm (Fin n)) (hw0 : w ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hw1 : w ⟨1, by omega⟩ = ⟨1, by omega⟩)
    (hπ_avoid : (w * finRotate n * w⁻¹).AvoidsPattern PatternPerm.perm2431) :
    let u := shiftDownCycleWord hn w hw0 hw1
    (u * finRotate (n - 1) * u⁻¹).AvoidsPattern PatternPerm.perm2431 := by
  intro u
  let π : Perm (Fin n) := w * finRotate n * w⁻¹
  let τ : Perm (Fin (n - 1)) := u * finRotate (n - 1) * u⁻¹
  have hu0 := shiftDownCycleWord_zero hn w hw0 hw1
  have hsucc : ∀ y : Fin (n - 1),
      (τ y = ⟨0, by omega⟩ → π ⟨y.val + 1, by have := y.isLt; omega⟩ = ⟨0, by omega⟩) ∧
      (τ y ≠ ⟨0, by omega⟩ →
        (π ⟨y.val + 1, by have := y.isLt; omega⟩).val = (τ y).val + 1) :=
    shiftCycleWord_oneLine_rel hn w u hw0 hu0 (shiftDownCycleWord_rel hn w hw0 hw1)
  rw [avoidsPattern_perm2431_iff]
  intro a b c d hab hbc hcd ⟨h1, h2, h3⟩
  have h2431_π := (avoidsPattern_perm2431_iff π).mp hπ_avoid
  have ha_ne0 : τ a ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have : (τ a).val = 0 := congrArg Fin.val h0
    have : (τ d).val < (τ a).val := h1; omega
  have hb_ne0 : τ b ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have : (τ b).val = 0 := congrArg Fin.val h0
    have : (τ c).val < (τ b).val := h3; omega
  have hc_ne0 : τ c ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have : (τ c).val = 0 := congrArg Fin.val h0
    have : (τ a).val < (τ c).val := h2; omega
  apply h2431_π ⟨a.val + 1, by have := a.isLt; omega⟩ ⟨b.val + 1, by have := b.isLt; omega⟩
    ⟨c.val + 1, by have := c.isLt; omega⟩ ⟨d.val + 1, by have := d.isLt; omega⟩
    (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hab 1))
    (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hbc 1))
    (Fin.mk_lt_mk.mpr (Nat.add_lt_add_right hcd 1))
  have ha' := (hsucc a).2 ha_ne0
  have hb' := (hsucc b).2 hb_ne0
  have hc' := (hsucc c).2 hc_ne0
  have h2' : π ⟨a.val + 1, by have := a.isLt; omega⟩ < π ⟨c.val + 1, by have := c.isLt; omega⟩ :=
    Fin.lt_def.mpr (by have : (τ a).val < (τ c).val := h2; omega)
  have h3' : π ⟨c.val + 1, by have := c.isLt; omega⟩ < π ⟨b.val + 1, by have := b.isLt; omega⟩ :=
    Fin.lt_def.mpr (by have : (τ c).val < (τ b).val := h3; omega)
  refine ⟨Fin.lt_def.mpr ?_, h2', h3'⟩
  by_cases hd0 : τ d = ⟨0, by omega⟩
  · rw [(hsucc d).1 hd0]; dsimp; omega
  · have hd' := (hsucc d).2 hd0
    have : (τ d).val < (τ a).val := h1; omega

private lemma shiftUpCycleWord_end_oneLine_avoids_perm2431 {n : ℕ} (hn : 5 ≤ n)
    (u : Perm (Fin (n - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu_last : u ⟨(n - 1) - 1, by omega⟩ = ⟨1, by omega⟩)
    (hτ_avoid : (u * finRotate (n - 1) * u⁻¹).AvoidsPattern PatternPerm.perm2431) :
    let w := shiftUpCycleWord hn u hu0
    (w * finRotate n * w⁻¹).AvoidsPattern PatternPerm.perm2431 := by
  intro w
  let π : Perm (Fin n) := w * finRotate n * w⁻¹
  let τ : Perm (Fin (n - 1)) := u * finRotate (n - 1) * u⁻¹
  have hw0 := shiftUpCycleWord_zero hn u hu0
  have hw1 := shiftUpCycleWord_one hn u hu0
  have hsucc : ∀ y : Fin (n - 1),
      (τ y = ⟨0, by omega⟩ → π ⟨y.val + 1, by have := y.isLt; omega⟩ = ⟨0, by omega⟩) ∧
      (τ y ≠ ⟨0, by omega⟩ →
        (π ⟨y.val + 1, by have := y.isLt; omega⟩).val = (τ y).val + 1) :=
    shiftCycleWord_oneLine_rel hn w u hw0 hu0 (shiftUpCycleWord_rel hn u hu0)
  have hw_last : w ⟨n - 1, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext
    have h1 := shiftUpCycleWord_rel hn u hu0 ⟨(n - 1) - 1, by omega⟩
    have hidx : (⟨((n - 1) - 1) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hu_last] at h1
    dsimp at h1 ⊢; omega
  have hπ0 : π ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    have hk : π (w ⟨0, by omega⟩) = w (finRotate n ⟨0, by omega⟩) := by
      simp only [π, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
    rw [hw0, finRotate_mk_lt'' (by omega), hw1] at hk; exact hk
  have hπ2 : π ⟨2, by omega⟩ = ⟨0, by omega⟩ := by
    have hk : π (w ⟨n - 1, by omega⟩) = w (finRotate n ⟨n - 1, by omega⟩) := by
      simp only [π, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
    rw [hw_last, finRotate_mk_last'' (by omega), hw0] at hk; exact hk
  rw [avoidsPattern_perm2431_iff]
  intro i₁ i₂ i₃ i₄ hi₁₂ hi₂₃ hi₃₄ ⟨h1, h2, h3⟩
  have h1' : (π i₄).val < (π i₁).val := h1
  have h2' : (π i₁).val < (π i₃).val := h2
  have h3' : (π i₃).val < (π i₂).val := h3
  have hi₁_pos : 0 < i₁.val := by
    by_contra h0
    have hi₁0 : i₁ = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le h0))
    rw [hi₁0, hπ0] at h1'
    have hi₄_eq : i₄ = ⟨2, by omega⟩ := by
      have : π i₄ = ⟨0, by omega⟩ := Fin.ext (by dsimp at h1'; omega)
      exact π.injective (this.trans hπ2.symm)
    have h12 : i₁.val < i₂.val := hi₁₂; have h23 : i₂.val < i₃.val := hi₂₃
    have h34 : i₃.val < i₄.val := hi₃₄
    have : i₄.val = 2 := congrArg Fin.val hi₄_eq; omega
  have hi₂_pos : 0 < i₂.val := by have : i₁.val < i₂.val := hi₁₂; omega
  have hi₃_pos : 0 < i₃.val := by have : i₂.val < i₃.val := hi₂₃; omega
  have hi₄_pos : 0 < i₄.val := by have : i₃.val < i₄.val := hi₃₄; omega
  let a : Fin (n - 1) := ⟨i₁.val - 1, by have := i₁.isLt; omega⟩
  let b : Fin (n - 1) := ⟨i₂.val - 1, by have := i₂.isLt; omega⟩
  let c : Fin (n - 1) := ⟨i₃.val - 1, by have := i₃.isLt; omega⟩
  let d : Fin (n - 1) := ⟨i₄.val - 1, by have := i₄.isLt; omega⟩
  have ha_eq : (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin n) = i₁ := Fin.ext (by dsimp [a]; omega)
  have hb_eq : (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin n) = i₂ := Fin.ext (by dsimp [b]; omega)
  have hc_eq : (⟨c.val + 1, by have := c.isLt; omega⟩ : Fin n) = i₃ := Fin.ext (by dsimp [c]; omega)
  have hd_eq : (⟨d.val + 1, by have := d.isLt; omega⟩ : Fin n) = i₄ := Fin.ext (by dsimp [d]; omega)
  have ha_ne0 : τ a ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have hπa := (hsucc a).1 h0; rw [ha_eq] at hπa; rw [hπa] at h1'; dsimp at h1'; omega
  have hb_ne0 : τ b ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have hπb := (hsucc b).1 h0; rw [hb_eq] at hπb; rw [hπb] at h3'; dsimp at h3'; omega
  have hc_ne0 : τ c ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have hπc := (hsucc c).1 h0; rw [hc_eq] at hπc; rw [hπc] at h2'; dsimp at h2'; omega
  have ha' := (hsucc a).2 ha_ne0; rw [ha_eq] at ha'
  have hb' := (hsucc b).2 hb_ne0; rw [hb_eq] at hb'
  have hc' := (hsucc c).2 hc_ne0; rw [hc_eq] at hc'
  have h2431_τ := (avoidsPattern_perm2431_iff τ).mp hτ_avoid
  apply h2431_τ a b c d
    (Fin.mk_lt_mk.mpr (by have : i₁.val < i₂.val := hi₁₂; omega))
    (Fin.mk_lt_mk.mpr (by have : i₂.val < i₃.val := hi₂₃; omega))
    (Fin.mk_lt_mk.mpr (by have : i₃.val < i₄.val := hi₃₄; omega))
  refine ⟨Fin.lt_def.mpr ?_, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
  by_cases hd0 : τ d = ⟨0, by omega⟩
  · rw [hd0]
    by_contra h0
    exact ha_ne0 (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)))
  · have hd' := (hsucc d).2 hd0; rw [hd_eq] at hd'; omega

private lemma shiftUpCycleWord_start_oneLine_avoids_perm2431 {n : ℕ} (hn : 5 ≤ n)
    (u : Perm (Fin (n - 1))) (hu0 : u ⟨0, by omega⟩ = ⟨0, by omega⟩)
    (hu1 : u ⟨1, by omega⟩ = ⟨1, by omega⟩)
    (hτ_avoid : (u * finRotate (n - 1) * u⁻¹).AvoidsPattern PatternPerm.perm2431) :
    let w := shiftUpCycleWord hn u hu0
    (w * finRotate n * w⁻¹).AvoidsPattern PatternPerm.perm2431 := by
  intro w
  let π : Perm (Fin n) := w * finRotate n * w⁻¹
  let τ : Perm (Fin (n - 1)) := u * finRotate (n - 1) * u⁻¹
  have hw0 := shiftUpCycleWord_zero hn u hu0
  have hw1 := shiftUpCycleWord_one hn u hu0
  have hsucc : ∀ y : Fin (n - 1),
      (τ y = ⟨0, by omega⟩ → π ⟨y.val + 1, by have := y.isLt; omega⟩ = ⟨0, by omega⟩) ∧
      (τ y ≠ ⟨0, by omega⟩ →
        (π ⟨y.val + 1, by have := y.isLt; omega⟩).val = (τ y).val + 1) :=
    shiftCycleWord_oneLine_rel hn w u hw0 hu0 (shiftUpCycleWord_rel hn u hu0)
  have hw2 : w ⟨2, by omega⟩ = ⟨2, by omega⟩ := by
    apply Fin.ext
    have h1 := shiftUpCycleWord_rel hn u hu0 ⟨1, by omega⟩
    have hidx : (⟨1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
    rw [hidx, hu1] at h1
    dsimp at h1 ⊢; omega
  have hπ1 : π ⟨1, by omega⟩ = ⟨2, by omega⟩ := by
    have hk : π (w ⟨1, by omega⟩) = w (finRotate n ⟨1, by omega⟩) := by
      simp only [π, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
    rw [hw1, finRotate_mk_lt'' (by omega), hw2] at hk; exact hk
  have hπ0 : π ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    have hk : π (w ⟨0, by omega⟩) = w (finRotate n ⟨0, by omega⟩) := by
      simp only [π, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
    rw [hw0, finRotate_mk_lt'' (by omega), hw1] at hk; exact hk
  have hτ0 : τ ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
    have hk : τ (u ⟨0, by omega⟩) = u (finRotate (n - 1) ⟨0, by omega⟩) := by
      simp only [τ, Perm.mul_apply, Perm.coe_inv, Equiv.symm_apply_apply]
    rw [hu0, finRotate_mk_lt'' (by omega), hu1] at hk; exact hk
  rw [avoidsPattern_perm2431_iff]
  intro i₁ i₂ i₃ i₄ hi₁₂ hi₂₃ hi₃₄ ⟨h1, h2, h3⟩
  have h1' : (π i₄).val < (π i₁).val := h1
  have h2' : (π i₁).val < (π i₃).val := h2
  have h3' : (π i₃).val < (π i₂).val := h3
  have hi₂_pos : 0 < i₂.val := by have : i₁.val < i₂.val := hi₁₂; omega
  have hi₃_pos : 0 < i₃.val := by have : i₂.val < i₃.val := hi₂₃; omega
  have hi₄_pos : 0 < i₄.val := by have : i₃.val < i₄.val := hi₃₄; omega
  let b : Fin (n - 1) := ⟨i₂.val - 1, by have := i₂.isLt; omega⟩
  let c : Fin (n - 1) := ⟨i₃.val - 1, by have := i₃.isLt; omega⟩
  let d : Fin (n - 1) := ⟨i₄.val - 1, by have := i₄.isLt; omega⟩
  have hb_eq : (⟨b.val + 1, by have := b.isLt; omega⟩ : Fin n) = i₂ := Fin.ext (by dsimp [b]; omega)
  have hc_eq : (⟨c.val + 1, by have := c.isLt; omega⟩ : Fin n) = i₃ := Fin.ext (by dsimp [c]; omega)
  have hd_eq : (⟨d.val + 1, by have := d.isLt; omega⟩ : Fin n) = i₄ := Fin.ext (by dsimp [d]; omega)
  have hb_ne0 : τ b ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have hπb := (hsucc b).1 h0; rw [hb_eq] at hπb; rw [hπb] at h3'; dsimp at h3'; omega
  have hc_ne0 : τ c ≠ ⟨0, by omega⟩ := fun h0 ↦ by
    have hπc := (hsucc c).1 h0; rw [hc_eq] at hπc; rw [hπc] at h2'; dsimp at h2'; omega
  have hb' := (hsucc b).2 hb_ne0; rw [hb_eq] at hb'
  have hc' := (hsucc c).2 hc_ne0; rw [hc_eq] at hc'
  have h2431_τ := (avoidsPattern_perm2431_iff τ).mp hτ_avoid
  by_cases hi₁0 : i₁.val = 0
  · have hi₁_eq : i₁ = ⟨0, by omega⟩ := Fin.ext hi₁0
    rw [hi₁_eq, hπ0] at h1' h2'
    have hi₂_ge2 : 2 ≤ i₂.val := by
      by_contra hlt2
      have hi₂_eq : i₂ = ⟨1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hi₂_eq, hπ1] at h3'
      dsimp at h2' h3'; omega
    have hd0 : τ d = ⟨0, by omega⟩ := by
      by_contra hne
      have hd' := (hsucc d).2 hne; rw [hd_eq] at hd'; dsimp at h1'; omega
    apply h2431_τ ⟨0, by omega⟩ b c d
      (Fin.mk_lt_mk.mpr (by omega))
      (Fin.mk_lt_mk.mpr (by have : i₂.val < i₃.val := hi₂₃; omega))
      (Fin.mk_lt_mk.mpr (by have : i₃.val < i₄.val := hi₃₄; omega))
    rw [hd0, hτ0]
    refine ⟨Fin.lt_def.mpr (by dsimp; omega), Fin.lt_def.mpr ?_, Fin.lt_def.mpr (by omega)⟩
    have hc_ne1 : c ≠ ⟨0, by omega⟩ := fun hc0 ↦ by
      have : i₃.val = 1 := by have := congrArg Fin.val hc0; dsimp [c] at this; omega
      omega
    have hτc_ne1 : τ c ≠ ⟨1, by omega⟩ := fun h ↦ hc_ne1 (τ.injective (h.trans hτ0.symm))
    by_contra hle1
    have hc_val1 : (τ c).val = 1 := by dsimp at h2' hle1; omega
    exact hτc_ne1 (Fin.ext hc_val1)
  · have hi₁_pos : 0 < i₁.val := Nat.pos_of_ne_zero hi₁0
    let a : Fin (n - 1) := ⟨i₁.val - 1, by have := i₁.isLt; omega⟩
    have ha_eq : (⟨a.val + 1, by have := a.isLt; omega⟩ : Fin n) = i₁ :=
      Fin.ext (by dsimp [a]; omega)
    have ha_ne0 : τ a ≠ ⟨0, by omega⟩ := fun h0 ↦ by
      have hπa := (hsucc a).1 h0; rw [ha_eq] at hπa; rw [hπa] at h1'; dsimp at h1'; omega
    have ha' := (hsucc a).2 ha_ne0; rw [ha_eq] at ha'
    apply h2431_τ a b c d
      (Fin.mk_lt_mk.mpr (by have : i₁.val < i₂.val := hi₁₂; omega))
      (Fin.mk_lt_mk.mpr (by have : i₂.val < i₃.val := hi₂₃; omega))
      (Fin.mk_lt_mk.mpr (by have : i₃.val < i₄.val := hi₃₄; omega))
    refine ⟨Fin.lt_def.mpr ?_, Fin.lt_def.mpr (by omega), Fin.lt_def.mpr (by omega)⟩
    by_cases hd0 : τ d = ⟨0, by omega⟩
    · rw [hd0]
      by_contra h0
      exact ha_ne0 (Fin.ext (Nat.lt_one_iff.mp (Nat.lt_of_not_le h0)))
    · have hd' := (hsucc d).2 hd0; rw [hd_eq] at hd'; omega

end ShiftOneLineHelpers

section Lemma23

private lemma shiftDownCycleWord_mem_end {n : ℕ} (hn : 5 ≤ n) {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 n) :
    let hmem2 := cyclicAvoidsAtTwoAtThree_subset hπ
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)).isFullCycle
    let w := π.standardCycleForm hcyc (by omega)
    let hw0 := standardCycleForm_mk_zero π hcyc (by omega)
    let hw1 := (mem_cyclicAvoidsAtTwo.mp hmem2).2.2
    let u := shiftDownCycleWord hn w hw0 hw1
    u * finRotate (n - 1) * u⁻¹ ∈
      cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 (n - 1) := by
  intro hmem2 hcyc w hw0 hw1 u
  have hu0 := shiftDownCycleWord_zero hn w hw0 hw1
  have hcyc_u : (u * finRotate (n - 1) * u⁻¹).IsFullCycle :=
    (isFullCycle_conj_iff u (finRotate (n - 1))).mpr (isFullCycle_finRotate (n - 1))
  have hu_std : (u * finRotate (n - 1) * u⁻¹).standardCycleForm hcyc_u (by omega) = u :=
    standardCycleForm_conj_finRotate_self (by omega) u hu0
  have hall := mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)
  have hw_avoid : ∀ s : Fin n,
      (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := fun s ↦ by
    rcases (isCycleAvoidingAll_iff_forall_shift π _ _).mp hall with ⟨_, _, _, hsh⟩
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s
  have hπ_avoid : (w * finRotate n * w⁻¹).AvoidsPattern PatternPerm.perm2431 := by
    rw [standardCycleForm_conj_finRotate]; exact hall.avoidsPattern
  have hw_last : w ⟨n - 1, by omega⟩ = ⟨2, by omega⟩ :=
    (mem_cyclicAvoidsAtTwoAtThree.mp hπ).2.2
  have hmem : u * finRotate (n - 1) * u⁻¹ ∈
      cyclicAvoidsFinset (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 := by
    rw [mem_cyclicAvoidsFinset, isCycleAvoidingAll_iff_forall_shift]
    refine ⟨by omega, hcyc_u, shiftDownCycleWord_oneLine_avoids_perm2431 hn w hw0 hw1 hπ_avoid,
      fun s ↦ ?_⟩
    rw [hu_std]
    exact (shiftCycleWord_avoids_perm1324_iff hn w u hw0 hu0
      (shiftDownCycleWord_rel hn w hw0 hw1)).mp hw_avoid s
  refine mem_cyclicAvoidsAtTwo_of_mem (by omega) le_rfl hmem ?_
  rw [hu_std]
  apply Fin.ext
  have h1 : (w ⟨((n - 1) - 1) + 1, by omega⟩).val = (u ⟨(n - 1) - 1, by omega⟩).val + 1 :=
    shiftDownCycleWord_rel hn w hw0 hw1 ⟨(n - 1) - 1, by omega⟩
  have hidx : (⟨((n - 1) - 1) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx, hw_last] at h1
  dsimp at h1 ⊢; omega

private lemma shiftUpCycleWord_mem_end {n : ℕ} (hn : 5 ≤ n) {σ : Perm (Fin (n - 1))}
    (hσ : σ ∈ cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 (n - 1)) :
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hσ)).isFullCycle
    let u := σ.standardCycleForm hcyc (by omega)
    let hu0 := standardCycleForm_mk_zero σ hcyc (by omega)
    let w := shiftUpCycleWord hn u hu0
    w * finRotate n * w⁻¹ ∈
      cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 n := by
  intro hcyc u hu0 w
  have hw0 := shiftUpCycleWord_zero hn u hu0
  have hw1 := shiftUpCycleWord_one hn u hu0
  have hcyc_w : (w * finRotate n * w⁻¹).IsFullCycle :=
    (isFullCycle_conj_iff w (finRotate n)).mpr (isFullCycle_finRotate n)
  have hw_std : (w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega) = w :=
    standardCycleForm_conj_finRotate_self (by omega) w hw0
  have hall := mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hσ)
  have hu_avoid : ∀ s : Fin (n - 1),
      (u * finRotate (n - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := fun s ↦ by
    rcases (isCycleAvoidingAll_iff_forall_shift σ _ _).mp hall with ⟨_, _, _, hsh⟩
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s
  have hτ_avoid : (u * finRotate (n - 1) * u⁻¹).AvoidsPattern PatternPerm.perm2431 := by
    rw [standardCycleForm_conj_finRotate]; exact hall.avoidsPattern
  have hu_last : u ⟨(n - 1) - 1, by omega⟩ = ⟨1, by omega⟩ := (mem_cyclicAvoidsAtTwo.mp hσ).2.2
  have hmem : w * finRotate n * w⁻¹ ∈
      cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324 := by
    rw [mem_cyclicAvoidsFinset, isCycleAvoidingAll_iff_forall_shift]
    refine ⟨by omega, hcyc_w,
      shiftUpCycleWord_end_oneLine_avoids_perm2431 hn u hu0 hu_last hτ_avoid, fun s ↦ ?_⟩
    rw [hw_std]
    exact (shiftCycleWord_avoids_perm1324_iff hn w u hw0 hu0
      (shiftUpCycleWord_rel hn u hu0)).mpr hu_avoid s
  have hmem2 := mem_cyclicAvoidsAtTwo_of_mem (j := 2) le_rfl (by omega) hmem
    (by rw [hw_std]; exact hw1)
  refine mem_cyclicAvoidsAtTwoAtThree_of_mem (by omega) le_rfl hmem2 ?_
  rw [hw_std]
  apply Fin.ext
  have h1 := shiftUpCycleWord_rel hn u hu0 ⟨(n - 1) - 1, by omega⟩
  have hidx : (⟨((n - 1) - 1) + 1, by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hidx, hu_last] at h1
  dsimp at h1 ⊢; omega

/-- **Lemma 2.3**: For `n ≥ 5`, construct an explicit equivalence
`cyclicAvoidsAtTwoAtThree n perm2431 perm1324 n ≃
  cyclicAvoidsAtTwo (n - 1) perm2431 perm1324 (n - 1)`
mapping `w = (0, 1, c_3, ..., c_{n-1}, 2)` to `(0, c_3 - 1, ..., c_{n-1} - 1, 1)`. -/
noncomputable def cyclicAvoidsAtTwoAtThreeEndEquiv {n : ℕ} (hn : 5 ≤ n) :
    {π // π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 n} ≃
      {σ // σ ∈ cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 (n - 1)} where
  toFun π :=
    let hmem2 := cyclicAvoidsAtTwoAtThree_subset π.2
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)).isFullCycle
    let w := π.1.standardCycleForm hcyc (by omega)
    let hw0 := standardCycleForm_mk_zero π.1 hcyc (by omega)
    let hw1 := (mem_cyclicAvoidsAtTwo.mp hmem2).2.2
    let u := shiftDownCycleWord hn w hw0 hw1
    ⟨u * finRotate (n - 1) * u⁻¹, shiftDownCycleWord_mem_end hn π.2⟩
  invFun σ :=
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset σ.2)).isFullCycle
    let u := σ.1.standardCycleForm hcyc (by omega)
    let hu0 := standardCycleForm_mk_zero σ.1 hcyc (by omega)
    let w := shiftUpCycleWord hn u hu0
    ⟨w * finRotate n * w⁻¹, shiftUpCycleWord_mem_end hn σ.2⟩
  left_inv π := by
    apply Subtype.ext
    have hmem2 := cyclicAvoidsAtTwoAtThree_subset π.2
    have hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)).isFullCycle
    let w := π.1.standardCycleForm hcyc (by omega)
    have hw0 := standardCycleForm_mk_zero π.1 hcyc (by omega)
    have hw1 := (mem_cyclicAvoidsAtTwo.mp hmem2).2.2
    let u := shiftDownCycleWord hn w hw0 hw1
    have hu0 := shiftDownCycleWord_zero hn w hw0 hw1
    have hcyc_u : (u * finRotate (n - 1) * u⁻¹).IsFullCycle :=
      (isFullCycle_conj_iff u (finRotate (n - 1))).mpr (isFullCycle_finRotate (n - 1))
    have hu_std : (u * finRotate (n - 1) * u⁻¹).standardCycleForm hcyc_u (by omega) = u :=
      standardCycleForm_conj_finRotate_self (by omega) u hu0
    have hup := shiftUpCycleWord_shiftDownCycleWord hn w hw0 hw1
      ((u * finRotate (n - 1) * u⁻¹).standardCycleForm hcyc_u (by omega))
      (standardCycleForm_mk_zero _ hcyc_u (by omega))
      (fun k ↦ congrFun (congrArg DFunLike.coe hu_std) k)
    dsimp only
    rw [hup, standardCycleForm_conj_finRotate]
  right_inv σ := by
    apply Subtype.ext
    have hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset σ.2)).isFullCycle
    let u := σ.1.standardCycleForm hcyc (by omega)
    have hu0 := standardCycleForm_mk_zero σ.1 hcyc (by omega)
    let w := shiftUpCycleWord hn u hu0
    have hw0 := shiftUpCycleWord_zero hn u hu0
    have hw1 := shiftUpCycleWord_one hn u hu0
    have hcyc_w : (w * finRotate n * w⁻¹).IsFullCycle :=
      (isFullCycle_conj_iff w (finRotate n)).mpr (isFullCycle_finRotate n)
    have hw_std : (w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega) = w :=
      standardCycleForm_conj_finRotate_self (by omega) w hw0
    have hdn := shiftDownCycleWord_shiftUpCycleWord hn u hu0
      ((w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega))
      (standardCycleForm_mk_zero _ hcyc_w (by omega))
      (by rw [hw_std]; exact hw1)
      (fun k ↦ congrFun (congrArg DFunLike.coe hw_std) k)
    dsimp only
    rw [hdn, standardCycleForm_conj_finRotate]

/-- **Lemma 2.3**: For `n ≥ 5`,
`|(cyclicAvoidsAtTwoAtThree n perm2431 perm1324 n)| =
  |(cyclicAvoidsFinset (n - 2) perm2431 perm1324)|`. -/
theorem card_cyclicAvoidsAtTwoAtThree_end {n : ℕ} (hn : 5 ≤ n) :
    (cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 n).card =
      (cyclicAvoidsFinset (n - 2) PatternPerm.perm2431 PatternPerm.perm1324).card := by
  have h1 : (cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 n).card =
      (cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 (n - 1)).card := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr (cyclicAvoidsAtTwoAtThreeEndEquiv hn)
  have h2 := card_cyclicAvoidsAtTwo_eq (n := n - 1) (j := n - 1) (by omega) (by omega) le_rfl
  rw [show (n - 1) - 1 = n - 2 by omega] at h2
  exact h1.trans h2

end Lemma23

section Lemma25

private lemma shiftDownCycleWord_mem_start {n : ℕ} (hn : 5 ≤ n) {π : Perm (Fin n)}
    (hπ : π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 3) :
    let hmem2 := cyclicAvoidsAtTwoAtThree_subset hπ
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)).isFullCycle
    let w := π.standardCycleForm hcyc (by omega)
    let hw0 := standardCycleForm_mk_zero π hcyc (by omega)
    let hw1 := (mem_cyclicAvoidsAtTwo.mp hmem2).2.2
    let u := shiftDownCycleWord hn w hw0 hw1
    u * finRotate (n - 1) * u⁻¹ ∈
      cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 2 := by
  intro hmem2 hcyc w hw0 hw1 u
  have hu0 := shiftDownCycleWord_zero hn w hw0 hw1
  have hcyc_u : (u * finRotate (n - 1) * u⁻¹).IsFullCycle :=
    (isFullCycle_conj_iff u (finRotate (n - 1))).mpr (isFullCycle_finRotate (n - 1))
  have hu_std : (u * finRotate (n - 1) * u⁻¹).standardCycleForm hcyc_u (by omega) = u :=
    standardCycleForm_conj_finRotate_self (by omega) u hu0
  have hall := mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)
  have hw_avoid : ∀ s : Fin n,
      (w * finRotate n ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := fun s ↦ by
    rcases (isCycleAvoidingAll_iff_forall_shift π _ _).mp hall with ⟨_, _, _, hsh⟩
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s
  have hπ_avoid : (w * finRotate n * w⁻¹).AvoidsPattern PatternPerm.perm2431 := by
    rw [standardCycleForm_conj_finRotate]; exact hall.avoidsPattern
  have hw2 : w ⟨2, by omega⟩ = ⟨2, by omega⟩ := (mem_cyclicAvoidsAtTwoAtThree.mp hπ).2.2
  have hmem : u * finRotate (n - 1) * u⁻¹ ∈
      cyclicAvoidsFinset (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 := by
    rw [mem_cyclicAvoidsFinset, isCycleAvoidingAll_iff_forall_shift]
    refine ⟨by omega, hcyc_u, shiftDownCycleWord_oneLine_avoids_perm2431 hn w hw0 hw1 hπ_avoid,
      fun s ↦ ?_⟩
    rw [hu_std]
    exact (shiftCycleWord_avoids_perm1324_iff hn w u hw0 hu0
      (shiftDownCycleWord_rel hn w hw0 hw1)).mp hw_avoid s
  refine mem_cyclicAvoidsAtTwo_of_mem le_rfl (by omega) hmem ?_
  rw [hu_std]
  apply Fin.ext
  have h1 : (w ⟨1 + 1, by omega⟩).val = (u ⟨1, by omega⟩).val + 1 :=
    shiftDownCycleWord_rel hn w hw0 hw1 ⟨1, by omega⟩
  have hidx : (⟨1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
  rw [hidx, hw2] at h1
  dsimp at h1 ⊢; omega

private lemma shiftUpCycleWord_mem_start {n : ℕ} (hn : 5 ≤ n) {σ : Perm (Fin (n - 1))}
    (hσ : σ ∈ cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 2) :
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hσ)).isFullCycle
    let u := σ.standardCycleForm hcyc (by omega)
    let hu0 := standardCycleForm_mk_zero σ hcyc (by omega)
    let w := shiftUpCycleWord hn u hu0
    w * finRotate n * w⁻¹ ∈
      cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 3 := by
  intro hcyc u hu0 w
  have hw0 := shiftUpCycleWord_zero hn u hu0
  have hw1 := shiftUpCycleWord_one hn u hu0
  have hcyc_w : (w * finRotate n * w⁻¹).IsFullCycle :=
    (isFullCycle_conj_iff w (finRotate n)).mpr (isFullCycle_finRotate n)
  have hw_std : (w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega) = w :=
    standardCycleForm_conj_finRotate_self (by omega) w hw0
  have hall := mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hσ)
  have hu_avoid : ∀ s : Fin (n - 1),
      (u * finRotate (n - 1) ^ (s : ℕ)).AvoidsPattern PatternPerm.perm1324 := fun s ↦ by
    rcases (isCycleAvoidingAll_iff_forall_shift σ _ _).mp hall with ⟨_, _, _, hsh⟩
    simpa only [cycleFormPerm_apply_standardCycleForm] using hsh s
  have hτ_avoid : (u * finRotate (n - 1) * u⁻¹).AvoidsPattern PatternPerm.perm2431 := by
    rw [standardCycleForm_conj_finRotate]; exact hall.avoidsPattern
  have hu1 : u ⟨1, by omega⟩ = ⟨1, by omega⟩ := (mem_cyclicAvoidsAtTwo.mp hσ).2.2
  have hmem : w * finRotate n * w⁻¹ ∈
      cyclicAvoidsFinset n PatternPerm.perm2431 PatternPerm.perm1324 := by
    rw [mem_cyclicAvoidsFinset, isCycleAvoidingAll_iff_forall_shift]
    refine ⟨by omega, hcyc_w,
      shiftUpCycleWord_start_oneLine_avoids_perm2431 hn u hu0 hu1 hτ_avoid, fun s ↦ ?_⟩
    rw [hw_std]
    exact (shiftCycleWord_avoids_perm1324_iff hn w u hw0 hu0
      (shiftUpCycleWord_rel hn u hu0)).mpr hu_avoid s
  have hmem2 := mem_cyclicAvoidsAtTwo_of_mem (j := 2) le_rfl (by omega) hmem
    (by rw [hw_std]; exact hw1)
  refine mem_cyclicAvoidsAtTwoAtThree_of_mem le_rfl (by omega) hmem2 ?_
  rw [hw_std]
  apply Fin.ext
  have h1 := shiftUpCycleWord_rel hn u hu0 ⟨1, by omega⟩
  have hidx : (⟨1 + 1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := rfl
  rw [hidx, hu1] at h1
  dsimp at h1 ⊢; omega

/-- **Lemma 2.5**: For `n ≥ 5`, construct an explicit equivalence
`cyclicAvoidsAtTwoAtThree n perm2431 perm1324 3 ≃
  cyclicAvoidsAtTwo (n - 1) perm2431 perm1324 2`
mapping `w = (0, 1, 2, c_4, ..., c_n)` to `(0, 1, c_4 - 1, ..., c_n - 1)`. -/
noncomputable def cyclicAvoidsAtTwoAtThreeStartEquiv {n : ℕ} (hn : 5 ≤ n) :
    {π // π ∈ cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 3} ≃
      {σ // σ ∈ cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 2} where
  toFun π :=
    let hmem2 := cyclicAvoidsAtTwoAtThree_subset π.2
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)).isFullCycle
    let w := π.1.standardCycleForm hcyc (by omega)
    let hw0 := standardCycleForm_mk_zero π.1 hcyc (by omega)
    let hw1 := (mem_cyclicAvoidsAtTwo.mp hmem2).2.2
    let u := shiftDownCycleWord hn w hw0 hw1
    ⟨u * finRotate (n - 1) * u⁻¹, shiftDownCycleWord_mem_start hn π.2⟩
  invFun σ :=
    let hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset σ.2)).isFullCycle
    let u := σ.1.standardCycleForm hcyc (by omega)
    let hu0 := standardCycleForm_mk_zero σ.1 hcyc (by omega)
    let w := shiftUpCycleWord hn u hu0
    ⟨w * finRotate n * w⁻¹, shiftUpCycleWord_mem_start hn σ.2⟩
  left_inv π := by
    apply Subtype.ext
    have hmem2 := cyclicAvoidsAtTwoAtThree_subset π.2
    have hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset hmem2)).isFullCycle
    let w := π.1.standardCycleForm hcyc (by omega)
    have hw0 := standardCycleForm_mk_zero π.1 hcyc (by omega)
    have hw1 := (mem_cyclicAvoidsAtTwo.mp hmem2).2.2
    let u := shiftDownCycleWord hn w hw0 hw1
    have hu0 := shiftDownCycleWord_zero hn w hw0 hw1
    have hcyc_u : (u * finRotate (n - 1) * u⁻¹).IsFullCycle :=
      (isFullCycle_conj_iff u (finRotate (n - 1))).mpr (isFullCycle_finRotate (n - 1))
    have hu_std : (u * finRotate (n - 1) * u⁻¹).standardCycleForm hcyc_u (by omega) = u :=
      standardCycleForm_conj_finRotate_self (by omega) u hu0
    have hup := shiftUpCycleWord_shiftDownCycleWord hn w hw0 hw1
      ((u * finRotate (n - 1) * u⁻¹).standardCycleForm hcyc_u (by omega))
      (standardCycleForm_mk_zero _ hcyc_u (by omega))
      (fun k ↦ congrFun (congrArg DFunLike.coe hu_std) k)
    dsimp only
    rw [hup, standardCycleForm_conj_finRotate]
  right_inv σ := by
    apply Subtype.ext
    have hcyc := (mem_cyclicAvoidsFinset.mp (cyclicAvoidsAtTwo_subset σ.2)).isFullCycle
    let u := σ.1.standardCycleForm hcyc (by omega)
    have hu0 := standardCycleForm_mk_zero σ.1 hcyc (by omega)
    let w := shiftUpCycleWord hn u hu0
    have hw0 := shiftUpCycleWord_zero hn u hu0
    have hw1 := shiftUpCycleWord_one hn u hu0
    have hcyc_w : (w * finRotate n * w⁻¹).IsFullCycle :=
      (isFullCycle_conj_iff w (finRotate n)).mpr (isFullCycle_finRotate n)
    have hw_std : (w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega) = w :=
      standardCycleForm_conj_finRotate_self (by omega) w hw0
    have hdn := shiftDownCycleWord_shiftUpCycleWord hn u hu0
      ((w * finRotate n * w⁻¹).standardCycleForm hcyc_w (by omega))
      (standardCycleForm_mk_zero _ hcyc_w (by omega))
      (by rw [hw_std]; exact hw1)
      (fun k ↦ congrFun (congrArg DFunLike.coe hw_std) k)
    dsimp only
    rw [hdn, standardCycleForm_conj_finRotate]

/-- **Lemma 2.5**: For `n ≥ 5`,
`|(cyclicAvoidsAtTwoAtThree n perm2431 perm1324 3)| =
  |(cyclicAvoidsAtTwo (n - 1) perm2431 perm1324 2)|`. -/
theorem card_cyclicAvoidsAtTwoAtThree_start {n : ℕ} (hn : 5 ≤ n) :
    (cyclicAvoidsAtTwoAtThree n PatternPerm.perm2431 PatternPerm.perm1324 3).card =
      (cyclicAvoidsAtTwo (n - 1) PatternPerm.perm2431 PatternPerm.perm1324 2).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (cyclicAvoidsAtTwoAtThreeStartEquiv hn)

end Lemma25

end Papers.arxiv_2409_17482
