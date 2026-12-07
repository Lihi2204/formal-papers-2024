module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Beck, W. W. L. Chen, Y. Yang,
   "Irreversible and dissipative systems", arXiv:2404.00078, https://arxiv.org/abs/2404.00078.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Concentration Rigidity for Two-Interval Skew Products

This module establishes the elementary Pigeonhole/Chebyshev rigidity theorem
`twoIntervalSkew_not_concentrated` for two-interval skew products `twoIntervalStep L r` with
cocycle `twoIntervalPerm L r h₀ h₁` on `[0, L)`:

- If `E : ℝ → Finset Sq` satisfies `E (twoIntervalStep L r y) = (E y).image (twoIntervalPerm ...)`
  almost everywhere on `[0, L)` and equals a constant `C₀ : Finset Sq` outside a subset of
  Lebesgue measure `< L / 100`, then both `h₀` and `h₁` stabilize `C₀`.
-/

public section

namespace Papers.arxiv_2404_00078

open Set MeasureTheory Filter
open scoped ENNReal

section TwoIntervalSkew

/-- Two-interval interval-exchange rotation `R_{L, r}` on `[0, L)`: translates by `+r` on
`[0, L - r)` and by `+(r - L)` on `[L - r, L)`. -/
@[expose]
noncomputable def twoIntervalStep (L r y : ℝ) : ℝ :=
  if y < L - r then y + r else y + r - L

/-- Piecewise permutation cocycle `h₀` on `[0, L - r)` and `h₁` on `[L - r, L)`. -/
@[expose]
noncomputable def twoIntervalPerm {Sq : Type*} (L r : ℝ) (h₀ h₁ : Equiv.Perm Sq) (y : ℝ) :
    Equiv.Perm Sq :=
  if y < L - r then h₀ else h₁

@[simp]
lemma twoIntervalStep_of_lt {L r y : ℝ} (hy : y < L - r) :
    twoIntervalStep L r y = y + r := by
  simp [twoIntervalStep, hy]

@[simp]
lemma twoIntervalStep_of_le {L r y : ℝ} (hy : L - r ≤ y) :
    twoIntervalStep L r y = y + r - L := by
  simp [twoIntervalStep, not_lt.mpr hy]

@[simp]
lemma twoIntervalPerm_of_lt {Sq : Type*} {L r : ℝ} (h₀ h₁ : Equiv.Perm Sq) {y : ℝ}
    (hy : y < L - r) : twoIntervalPerm L r h₀ h₁ y = h₀ := by
  simp [twoIntervalPerm, hy]

@[simp]
lemma twoIntervalPerm_of_le {Sq : Type*} {L r : ℝ} (h₀ h₁ : Equiv.Perm Sq) {y : ℝ}
    (hy : L - r ≤ y) : twoIntervalPerm L r h₀ h₁ y = h₁ := by
  simp [twoIntervalPerm, not_lt.mpr hy]

lemma twoIntervalStep_mem_Ico {L r y : ℝ} (hr0 : 0 < r) (hrL : r < L) (hy : y ∈ Ico 0 L) :
    twoIntervalStep L r y ∈ Ico 0 L := by
  by_cases hlt : y < L - r
  · rw [twoIntervalStep_of_lt hlt]
    exact ⟨by linarith [hy.1, hr0], by linarith⟩
  · push Not at hlt
    rw [twoIntervalStep_of_le hlt]
    exact ⟨by linarith, by linarith [hy.2]⟩

lemma finset_image_perm_eq_iff {Sq : Type*} [DecidableEq Sq] (σ : Equiv.Perm Sq)
    (C D : Finset Sq) (hC : C.image σ = C) : D.image σ = C ↔ D = C := by
  refine ⟨fun hD ↦ ?_, fun h ↦ h ▸ hC⟩
  ext x
  have hx : σ x ∈ C ↔ x ∈ C := by
    have h1 : σ x ∈ C.image σ ↔ x ∈ C := Finset.mem_image.trans
      ⟨fun ⟨y, hy, hxy⟩ ↦ σ.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    rwa [hC] at h1
  have h2 : σ x ∈ D.image σ ↔ x ∈ D := Finset.mem_image.trans
    ⟨fun ⟨y, hy, hxy⟩ ↦ σ.injective hxy ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
  rw [hD] at h2
  exact h2.symm.trans hx

lemma finset_image_perm_mul {Sq : Type*} [DecidableEq Sq] (σ₂ σ₁ : Equiv.Perm Sq)
    (D : Finset Sq) : (D.image σ₁).image σ₂ = D.image (σ₂ * σ₁) := by
  rw [Finset.image_image]
  rfl

lemma finset_image_perm_inv_eq {Sq : Type*} [DecidableEq Sq] (σ : Equiv.Perm Sq)
    (C D : Finset Sq) (h : C.image σ = D) : D.image (σ⁻¹ : Equiv.Perm Sq) = C := by
  rw [← h, finset_image_perm_mul, inv_mul_cancel]
  ext x
  simp

lemma image_add_Ico (a b c : ℝ) : (fun y ↦ y + c) '' Ico a b = Ico (a + c) (b + c) := by
  ext z
  simp only [mem_image, mem_Ico]
  exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyz⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨hz1, hz2⟩ ↦ ⟨z - c, ⟨by linarith, by linarith⟩, by ring⟩⟩

lemma null_of_ae_restrict {S : Set ℝ} (hSm : MeasurableSet S) {P : ℝ → Prop}
    (h : ∀ᵐ x ∂(volume.restrict S), P x) : volume { x ∈ S | ¬ P x } = 0 := by
  rw [ae_restrict_iff' hSm, ae_iff] at h
  simpa [not_imp] using h

lemma volume_shift_preimage_eq (c : ℝ) (S A : Set ℝ) :
    volume { y ∈ S | y + c ∈ A } = volume ((fun y ↦ y + c) '' S ∩ A) := by
  have heq : { y ∈ S | y + c ∈ A } = (fun y ↦ y + c) ⁻¹' ((fun y ↦ y + c) '' S ∩ A) := by
    ext y
    simp only [mem_sep_iff, mem_preimage, mem_inter_iff, mem_image]
    exact ⟨fun ⟨hyS, hyA⟩ ↦ ⟨⟨y, hyS, rfl⟩, hyA⟩,
      fun ⟨⟨z, hzS, hzy⟩, hyA⟩ ↦ ⟨(add_left_injective c hzy) ▸ hzS, hyA⟩⟩
  rw [heq, measure_preimage_add_right]

lemma ae_restrict_shift_pullback {S T : Set ℝ} {c : ℝ} (hSm : MeasurableSet S)
    (hTm : MeasurableSet T) (hsub : (fun y ↦ y + c) '' T ⊆ S) {P : ℝ → Prop}
    (hP : ∀ᵐ x ∂(volume.restrict S), P x) :
    ∀ᵐ y ∂(volume.restrict T), P (y + c) := by
  rw [ae_restrict_iff' hTm]
  have hzero := null_of_ae_restrict hSm hP
  have hle := volume_shift_preimage_eq c T { x | ¬ P x }
  have hsub0 : (fun y ↦ y + c) '' T ∩ { x | ¬ P x } ⊆ { x ∈ S | ¬ P x } :=
    fun x ⟨hxT, hxN⟩ ↦ ⟨hsub hxT, hxN⟩
  have h0 : volume { y ∈ T | ¬ P (y + c) } = 0 :=
    le_antisymm (hle ▸ (measure_mono hsub0).trans hzero.le) zero_le
  rw [ae_iff]
  simpa [not_imp] using h0

lemma volume_shift_subset_le (c : ℝ) {S T A : Set ℝ}
    (hsub : (fun y ↦ y + c) '' S ⊆ T) :
    volume { y ∈ S | y + c ∈ A } ≤ volume { x ∈ T | x ∈ A } := by
  rw [volume_shift_preimage_eq]
  exact measure_mono fun x ⟨hx1, hx2⟩ ↦ ⟨hsub hx1, hx2⟩

private lemma measure_shift_disjoint_sum_le {s : Finset ℕ} {f : ℕ → ℝ} {T Bad : Set ℝ}
    (hTm : MeasurableSet T) (hBm : MeasurableSet Bad)
    (hdisj : (s : Set ℕ).PairwiseDisjoint fun j ↦ (fun y ↦ y + f j) '' T) :
    ∑ j ∈ s, volume { y ∈ T | y + f j ∈ Bad } ≤
      volume (⋃ j ∈ s, (fun y ↦ y + f j) '' { y ∈ T | y + f j ∈ Bad }) := by
  let g : ℕ → Set ℝ := fun j ↦ (fun y ↦ y + f j) '' { y ∈ T | y + f j ∈ Bad }
  have hmeas : ∀ j ∈ s, MeasurableSet (g j) := fun j _ ↦ by
    have hset : { y ∈ T | y + f j ∈ Bad } = T ∩ (fun y ↦ y + f j) ⁻¹' Bad := by
      ext y; simp
    have hm : MeasurableSet { y ∈ T | y + f j ∈ Bad } :=
      hset ▸ hTm.inter (hBm.preimage (measurable_id.add_const _))
    have him : g j = (fun x ↦ x + (-f j)) ⁻¹' { y ∈ T | y + f j ∈ Bad } := by
      ext x
      simp only [g, mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
        fun hx ↦ ⟨x + (-f j), hx, by ring⟩⟩
    exact him ▸ hm.preimage (measurable_id.add_const _)
  have hvol : ∀ j ∈ s, volume { y ∈ T | y + f j ∈ Bad } = volume (g j) := fun j _ ↦ by
    have him : g j = (fun x ↦ x + (-f j)) ⁻¹' { y ∈ T | y + f j ∈ Bad } := by
      ext x
      simp only [g, mem_image, mem_preimage]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ by simpa [← hyx] using hy,
        fun hx ↦ ⟨x + (-f j), hx, by ring⟩⟩
    rw [him, measure_preimage_add_right]
  have hdisj_g : (s : Set ℕ).PairwiseDisjoint g := fun i hi j hj hij ↦
    (hdisj hi hj hij).mono (image_mono fun _ hy ↦ hy.1) (image_mono fun _ hy ↦ hy.1)
  calc ∑ j ∈ s, volume { y ∈ T | y + f j ∈ Bad }
      = ∑ j ∈ s, volume (g j) := Finset.sum_congr rfl hvol
    _ = volume (⋃ j ∈ s, g j) := (measure_biUnion_finset hdisj_g hmeas).symm
    _ ≤ volume (⋃ j ∈ s, (fun y ↦ y + f j) '' { y ∈ T | y + f j ∈ Bad }) := le_rfl

private lemma twoIntervalSkew_not_concentrated_of_middle {Sq : Type*} [DecidableEq Sq]
    {L r : ℝ} (hr1 : L / 4 < r) (hr2 : r < 3 * L / 4) (h₀ h₁ : Equiv.Perm Sq)
    {E : ℝ → Finset Sq} {C₀ : Finset Sq}
    (heq : ∀ᵐ y ∂(volume.restrict (Ico 0 L)),
      E (twoIntervalStep L r y) = (E y).image (twoIntervalPerm L r h₀ h₁ y))
    (hconc : volume { y ∈ Ico 0 L | E y ≠ C₀ } < ENNReal.ofReal (L / 100)) :
    C₀.image h₀ = C₀ ∧ C₀.image h₁ = C₀ := by
  have hL : 0 < L := by linarith
  let Bad := { y ∈ Ico 0 L | E y ≠ C₀ }
  let NullEq := { y ∈ Ico 0 L |
    E (twoIntervalStep L r y) ≠ (E y).image (twoIntervalPerm L r h₀ h₁ y) }
  have heq_m : volume NullEq = 0 := null_of_ae_restrict measurableSet_Ico heq
  have hstep1 : C₀.image h₀ = C₀ := by
    let U₁ := Ico 0 (L - r)
    have hU₁_sub : U₁ ⊆ Ico 0 L := fun y ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩
    have hsh₁ : (fun y ↦ y + r) '' U₁ ⊆ Ico 0 L := by
      rw [image_add_Ico]
      exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    let Bad₁ := (U₁ ∩ Bad) ∪ (U₁ ∩ NullEq) ∪ { y ∈ U₁ | y + r ∈ Bad }
    have hB₁_lt : volume Bad₁ < volume U₁ := by
      have h1 : volume (U₁ ∩ Bad) ≤ volume Bad := measure_mono inter_subset_right
      have h2 : volume (U₁ ∩ NullEq) = 0 := measure_mono_null inter_subset_right heq_m
      have h3 : volume { y ∈ U₁ | y + r ∈ Bad } ≤ volume Bad := by
        refine (volume_shift_subset_le r hsh₁).trans (measure_mono ?_)
        intro x ⟨_, hx⟩; exact hx
      have hsum : volume Bad₁ ≤ volume Bad + 0 + volume Bad :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add h1 h2.le)) h3)
      rw [add_zero] at hsum
      have htwo : volume Bad + volume Bad < ENNReal.ofReal (L / 50) := by
        have hlt2 := ENNReal.add_lt_add hconc hconc
        rwa [← ENNReal.ofReal_add (by positivity) (by positivity),
          show L / 100 + L / 100 = L / 50 by ring] at hlt2
      have hU₁_vol : volume U₁ = ENNReal.ofReal (L - r) := by simp [U₁, Real.volume_Ico]
      have hle_U : ENNReal.ofReal (L / 50) ≤ volume U₁ := by
        rw [hU₁_vol]; exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (hsum.trans_lt htwo).trans_le hle_U
    have hne : (U₁ \ Bad₁).Nonempty := by
      by_contra! hemp
      rw [sdiff_eq_empty] at hemp
      exact hB₁_lt.not_ge (measure_mono hemp)
    obtain ⟨y, hyU, hyNB⟩ := hne
    have hynB : y ∉ Bad := fun h ↦ hyNB (Or.inl (Or.inl ⟨hyU, h⟩))
    have hynN : y ∉ NullEq := fun h ↦ hyNB (Or.inl (Or.inr ⟨hyU, h⟩))
    have hynR : y + r ∉ Bad := fun h ↦ hyNB (Or.inr ⟨hyU, h⟩)
    have hEy : E y = C₀ := by by_contra hneC; exact hynB ⟨hU₁_sub hyU, hneC⟩
    have hEyr : E (y + r) = C₀ := by
      by_contra hneC
      exact hynR ⟨⟨by linarith [hyU.1, hr1], by linarith [hyU.2]⟩, hneC⟩
    have heq_y : E (twoIntervalStep L r y) = (E y).image (twoIntervalPerm L r h₀ h₁ y) := by
      by_contra hne_eq; exact hynN ⟨hU₁_sub hyU, hne_eq⟩
    rw [twoIntervalStep_of_lt hyU.2, twoIntervalPerm_of_lt h₀ h₁ hyU.2, hEy, hEyr] at heq_y
    exact heq_y.symm
  have hstep2 : C₀.image h₁ = C₀ := by
    let U₂ := Ico (L - r) L
    have hU₂_sub : U₂ ⊆ Ico 0 L := fun y ⟨h1, h2⟩ ↦ ⟨by linarith, h2⟩
    have hsh₂ : (fun y ↦ y + (r - L)) '' U₂ ⊆ Ico 0 L := by
      rw [image_add_Ico]
      exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    let Bad₂ := (U₂ ∩ Bad) ∪ (U₂ ∩ NullEq) ∪ { y ∈ U₂ | y + (r - L) ∈ Bad }
    have hB₂_lt : volume Bad₂ < volume U₂ := by
      have h1 : volume (U₂ ∩ Bad) ≤ volume Bad := measure_mono inter_subset_right
      have h2 : volume (U₂ ∩ NullEq) = 0 := measure_mono_null inter_subset_right heq_m
      have h3 : volume { y ∈ U₂ | y + (r - L) ∈ Bad } ≤ volume Bad := by
        refine (volume_shift_subset_le (r - L) hsh₂).trans (measure_mono ?_)
        intro x ⟨_, hx⟩; exact hx
      have hsum : volume Bad₂ ≤ volume Bad + 0 + volume Bad :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add h1 h2.le)) h3)
      rw [add_zero] at hsum
      have htwo : volume Bad + volume Bad < ENNReal.ofReal (L / 50) := by
        have hlt2 := ENNReal.add_lt_add hconc hconc
        rwa [← ENNReal.ofReal_add (by positivity) (by positivity),
          show L / 100 + L / 100 = L / 50 by ring] at hlt2
      have hU₂_vol : volume U₂ = ENNReal.ofReal r := by
        simp only [U₂, Real.volume_Ico]; ring_nf
      have hle_U : ENNReal.ofReal (L / 50) ≤ volume U₂ := by
        rw [hU₂_vol]; exact ENNReal.ofReal_le_ofReal (by linarith)
      exact (hsum.trans_lt htwo).trans_le hle_U
    have hne : (U₂ \ Bad₂).Nonempty := by
      by_contra! hemp
      rw [sdiff_eq_empty] at hemp
      exact hB₂_lt.not_ge (measure_mono hemp)
    obtain ⟨y, hyU, hyNB⟩ := hne
    have hynB : y ∉ Bad := fun h ↦ hyNB (Or.inl (Or.inl ⟨hyU, h⟩))
    have hynN : y ∉ NullEq := fun h ↦ hyNB (Or.inl (Or.inr ⟨hyU, h⟩))
    have hynR : y + (r - L) ∉ Bad := fun h ↦ hyNB (Or.inr ⟨hyU, h⟩)
    have hEy : E y = C₀ := by by_contra hneC; exact hynB ⟨hU₂_sub hyU, hneC⟩
    have hEyr : E (y + (r - L)) = C₀ := by
      by_contra hneC
      exact hynR ⟨⟨by linarith [hyU.1], by linarith [hyU.2, hr2]⟩, hneC⟩
    have heq_y : E (twoIntervalStep L r y) = (E y).image (twoIntervalPerm L r h₀ h₁ y) := by
      by_contra hne_eq; exact hynN ⟨hU₂_sub hyU, hne_eq⟩
    rw [twoIntervalStep_of_le hyU.1, twoIntervalPerm_of_le h₀ h₁ hyU.1, hEy,
      show y + r - L = y + (r - L) by ring, hEyr] at heq_y
    exact heq_y.symm
  exact ⟨hstep1, hstep2⟩

private lemma twoIntervalSkew_not_concentrated_of_le_quarter {Sq : Type*} [DecidableEq Sq]
    {L r : ℝ} (hr0 : 0 < r) (hr4 : r ≤ L / 4) (h₀ h₁ : Equiv.Perm Sq)
    {E : ℝ → Finset Sq} {C₀ : Finset Sq}
    (hEm : MeasurableSet { y | E y = C₀ })
    (heq : ∀ᵐ y ∂(volume.restrict (Ico 0 L)),
      E (twoIntervalStep L r y) = (E y).image (twoIntervalPerm L r h₀ h₁ y))
    (hconc : volume { y ∈ Ico 0 L | E y ≠ C₀ } < ENNReal.ofReal (L / 100)) :
    C₀.image h₀ = C₀ ∧ C₀.image h₁ = C₀ := by
  have hL : 0 < L := by linarith
  have hLr : 4 ≤ L / r := (le_div_iff₀ hr0).mpr (by linarith)
  let b : ℕ := Nat.floor (L / r)
  have hb4 : 4 ≤ b := Nat.le_floor (by exact_mod_cast hLr)
  have hbr_le : (b : ℝ) * r ≤ L := (le_div_iff₀ hr0).mp (Nat.floor_le (by positivity))
  have hL_lt : L < ((b : ℝ) + 1) * r := (div_lt_iff₀ hr0).mp (Nat.lt_floor_add_one (L / r))
  have hL_le54 : L ≤ (5 / 4 : ℝ) * ((b : ℝ) * r) := by
    have hb_real : (4 : ℝ) ≤ b := by exact_mod_cast hb4
    calc L ≤ ((b : ℝ) + 1) * r := hL_lt.le
      _ ≤ (5 / 4 : ℝ) * (b : ℝ) * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
      _ = (5 / 4 : ℝ) * ((b : ℝ) * r) := by ring
  let Bad := { y ∈ Ico 0 L | E y ≠ C₀ }
  have hBad_m : MeasurableSet Bad := by
    have : Bad = Ico 0 L ∩ ({ y | E y = C₀ })ᶜ := by ext y; simp [Bad]
    exact this ▸ measurableSet_Ico.inter hEm.compl
  let NullEq := { y ∈ Ico 0 L |
    E (twoIntervalStep L r y) ≠ (E y).image (twoIntervalPerm L r h₀ h₁ y) }
  have hNullEq_0 : volume NullEq = 0 := null_of_ae_restrict measurableSet_Ico heq
  let BadShift (j : ℕ) : Set ℝ := { y ∈ Ico 0 r | y + (j : ℝ) * r ∈ Bad }
  let NullShift (j : ℕ) : Set ℝ := { y ∈ Ico 0 r | y + (j : ℝ) * r ∈ NullEq }
  have hImg_sub : ∀ j < b, (fun y ↦ y + (j : ℝ) * r) '' Ico 0 r ⊆ Ico 0 L := by
    intro j hj
    rw [image_add_Ico]
    have hj1 : (j : ℝ) + 1 ≤ b := by exact_mod_cast hj
    have hjr0 : 0 ≤ (j : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr0.le
    intro x ⟨hx1, hx2⟩
    refine ⟨by linarith, ?_⟩
    calc x < r + (j : ℝ) * r := hx2
      _ = ((j : ℝ) + 1) * r := by ring
      _ ≤ (b : ℝ) * r := mul_le_mul_of_nonneg_right hj1 hr0.le
      _ ≤ L := hbr_le
  have hNS_0 : ∀ j < b, volume (NullShift j) = 0 := fun j hj ↦ by
    have hle := volume_shift_subset_le ((j : ℝ) * r) (A := NullEq) (hImg_sub j hj)
    have h0 : volume { x ∈ Ico 0 L | x ∈ NullEq } = 0 :=
      measure_mono_null (fun _ ⟨_, hx⟩ ↦ hx) hNullEq_0
    exact le_antisymm (hle.trans_eq h0) zero_le
  have hBS_sum : ∑ j ∈ Finset.range b, volume (BadShift j) ≤ volume Bad := by
    have hdisj : (Finset.range b : Set ℕ).PairwiseDisjoint
        (fun j ↦ (fun y ↦ y + (j : ℝ) * r) '' Ico 0 r) := by
      intro i _ j _ hij
      rw [Function.onFun, image_add_Ico, image_add_Ico, disjoint_left]
      intro x ⟨h1, h2⟩ ⟨h3, h4⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        nlinarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        nlinarith
    have hsum := measure_shift_disjoint_sum_le measurableSet_Ico hBad_m hdisj
    refine hsum.trans (measure_mono ?_)
    intro x hx
    obtain ⟨j, _, y, ⟨_, hyB⟩, rfl⟩ := mem_iUnion₂.mp hx
    exact hyB
  have hstep1 : C₀.image h₀ = C₀ := by
    have hsum_adj : ∑ j ∈ Finset.range (b - 1), (volume (BadShift j) + volume (BadShift (j + 1))) <
        ((b - 1 : ℕ) : ℝ≥0∞) * volume (Ico 0 r) := by
      have hle_shift : ∑ j ∈ Finset.range (b - 1), volume (BadShift (j + 1)) ≤
          ∑ j ∈ Finset.range b, volume (BadShift j) := by
        calc ∑ j ∈ Finset.range (b - 1), volume (BadShift (j + 1))
            ≤ ∑ j ∈ Finset.range (b - 1), volume (BadShift (j + 1)) + volume (BadShift 0) :=
              le_self_add
          _ = ∑ j ∈ Finset.range (b - 1 + 1), volume (BadShift j) :=
              (Finset.sum_range_succ' (fun j ↦ volume (BadShift j)) (b - 1)).symm
          _ = ∑ j ∈ Finset.range b, volume (BadShift j) := by
              rw [Nat.sub_add_cancel (by omega)]
      have hle2 : ∑ j ∈ Finset.range (b - 1), (volume (BadShift j) + volume (BadShift (j + 1))) ≤
          2 * ∑ j ∈ Finset.range b, volume (BadShift j) := by
        rw [Finset.sum_add_distrib, two_mul]
        exact add_le_add (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))) hle_shift
      have h2Bad : 2 * volume Bad < ENNReal.ofReal ((b : ℝ) * r / 40) := by
        have hlt2 := ENNReal.add_lt_add hconc hconc
        rw [← two_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)] at hlt2
        exact hlt2.trans_le (ENNReal.ofReal_le_ofReal (by linarith))
      have hr_vol : ((b - 1 : ℕ) : ℝ≥0∞) * volume (Ico 0 r) =
          ENNReal.ofReal (((b - 1 : ℕ) : ℝ) * r) := by
        rw [Real.volume_Ico, sub_zero, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
      have hcmp :
          ENNReal.ofReal ((b : ℝ) * r / 40) ≤ ENNReal.ofReal (((b - 1 : ℕ) : ℝ) * r) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hb_real : (4 : ℝ) ≤ b := by exact_mod_cast hb4
        have hm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        rw [hm1]; nlinarith
      exact ((hle2.trans (mul_le_mul_of_nonneg_left hBS_sum zero_le_two)).trans_lt h2Bad).trans_le
        (hcmp.trans_eq hr_vol.symm)
    have hex : ∃ j ∈ Finset.range (b - 1),
        volume (BadShift j) + volume (BadShift (j + 1)) < volume (Ico 0 r) := by
      by_contra! hge
      have hbad : ((b - 1 : ℕ) : ℝ≥0∞) * volume (Ico 0 r) ≤
          ∑ j ∈ Finset.range (b - 1), (volume (BadShift j) + volume (BadShift (j + 1))) := by
        calc ((b - 1 : ℕ) : ℝ≥0∞) * volume (Ico 0 r)
            = ∑ _j ∈ Finset.range (b - 1), volume (Ico 0 r) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ j ∈ Finset.range (b - 1), (volume (BadShift j) + volume (BadShift (j + 1))) :=
              Finset.sum_le_sum hge
      exact hsum_adj.not_ge hbad
    obtain ⟨j, hj_mem, hj_lt⟩ := hex
    rw [Finset.mem_range] at hj_mem
    have hlt_tot : volume (BadShift j ∪ BadShift (j + 1) ∪ NullShift j) < volume (Ico 0 r) := by
      have h0 := hNS_0 j (by omega)
      calc volume (BadShift j ∪ BadShift (j + 1) ∪ NullShift j)
          ≤ volume (BadShift j ∪ BadShift (j + 1)) + volume (NullShift j) :=
            measure_union_le _ _
        _ ≤ volume (BadShift j) + volume (BadShift (j + 1)) + volume (NullShift j) :=
            add_le_add (measure_union_le _ _) le_rfl
        _ < volume (Ico 0 r) := by rwa [h0, add_zero]
    have hne : (Ico 0 r \ (BadShift j ∪ BadShift (j + 1) ∪ NullShift j)).Nonempty := by
      by_contra! hemp
      rw [sdiff_eq_empty] at hemp
      exact hlt_tot.not_ge (measure_mono hemp)
    obtain ⟨y, hyI, hyN⟩ := hne
    have hjr0 : 0 ≤ (j : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr0.le
    have hyj1 : y + (j : ℝ) * r ∈ Ico 0 (L - r) := by
      refine ⟨add_nonneg hyI.1 hjr0, ?_⟩
      have hj2 : (j : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : j + 2 ≤ b)
      calc y + (j : ℝ) * r < r + (j : ℝ) * r := by linarith [hyI.2]
        _ = ((j : ℝ) + 2) * r - r := by ring
        _ ≤ (b : ℝ) * r - r := by linarith [mul_le_mul_of_nonneg_right hj2 hr0.le]
        _ ≤ L - r := by linarith
    have hyj1_in : y + (j : ℝ) * r ∈ Ico 0 L := ⟨hyj1.1, by linarith [hyj1.2]⟩
    have hyj2_in : y + ((j + 1 : ℕ) : ℝ) * r ∈ Ico 0 L := by
      have h0 : 0 ≤ ((j + 1 : ℕ) : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr0.le
      refine ⟨add_nonneg hyI.1 h0, ?_⟩
      have hj2 : (j : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : j + 2 ≤ b)
      push_cast; nlinarith [hyI.2]
    have hEy1 : E (y + (j : ℝ) * r) = C₀ := by
      by_contra hneC; exact hyN (Or.inl (Or.inl ⟨hyI, hyj1_in, hneC⟩))
    have hEy2 : E (y + ((j + 1 : ℕ) : ℝ) * r) = C₀ := by
      by_contra hneC; exact hyN (Or.inl (Or.inr ⟨hyI, hyj2_in, hneC⟩))
    have heq_y : E (twoIntervalStep L r (y + (j : ℝ) * r)) =
        (E (y + (j : ℝ) * r)).image (twoIntervalPerm L r h₀ h₁ (y + (j : ℝ) * r)) := by
      by_contra hne_eq; exact hyN (Or.inr ⟨hyI, hyj1_in, hne_eq⟩)
    rw [twoIntervalStep_of_lt hyj1.2, twoIntervalPerm_of_lt h₀ h₁ hyj1.2, hEy1] at heq_y
    have hadd_eq : y + (j : ℝ) * r + r = y + ((j + 1 : ℕ) : ℝ) * r := by push_cast; ring
    rw [hadd_eq, hEy2] at heq_y
    exact heq_y.symm
  let NullAll : Set ℝ := ⋃ j ∈ Finset.range (b - 1), NullShift j
  have hNA_0 : volume NullAll = 0 := by
    refine (measure_biUnion_null_iff (Finset.finite_toSet _).countable).mpr fun j hj ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range] at hj
    exact hNS_0 j (by omega)
  have hBS0_sub : BadShift 0 \ NullAll ⊆ ⋂ j ∈ Finset.range b, BadShift j := by
    intro y ⟨hy0, hyNA⟩
    rw [mem_iInter₂]
    intro j hj
    rw [Finset.mem_range] at hj
    suffices h : y ∈ BadShift j from h
    induction j with
    | zero => exact hy0
    | succ k ih =>
      have hk : k < b - 1 := by omega
      have hyk := ih (by omega)
      have hynN : y ∉ NullShift k := fun h ↦ hyNA (mem_biUnion (Finset.mem_range.mpr hk) h)
      have hkr0 : 0 ≤ (k : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr0.le
      have hyk1 : y + (k : ℝ) * r ∈ Ico 0 (L - r) := by
        have hk2 : (k : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : k + 2 ≤ b)
        refine ⟨add_nonneg hy0.1.1 hkr0, ?_⟩
        nlinarith [hy0.1.2]
      have hyk_in : y + (k : ℝ) * r ∈ Ico 0 L := ⟨hyk1.1, by linarith [hyk1.2]⟩
      have heq_k : E (twoIntervalStep L r (y + (k : ℝ) * r)) =
          (E (y + (k : ℝ) * r)).image (twoIntervalPerm L r h₀ h₁ (y + (k : ℝ) * r)) := by
        by_contra hne_eq; exact hynN ⟨hy0.1, hyk_in, hne_eq⟩
      rw [twoIntervalStep_of_lt hyk1.2, twoIntervalPerm_of_lt h₀ h₁ hyk1.2,
        show y + (k : ℝ) * r + r = y + ((k + 1 : ℕ) : ℝ) * r by push_cast; ring] at heq_k
      have h0 : 0 ≤ ((k + 1 : ℕ) : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr0.le
      refine ⟨hy0.1, ⟨add_nonneg hy0.1.1 h0, ?_⟩, fun hEq ↦ ?_⟩
      · have hk2 : (k : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : k + 2 ≤ b)
        push_cast; nlinarith [hy0.1.2]
      · rw [heq_k, finset_image_perm_eq_iff h₀ C₀ (E (y + (k : ℝ) * r)) hstep1] at hEq
        exact hyk.2.2 hEq
  have hb_BS0 : (b : ℝ≥0∞) * volume (BadShift 0) ≤ volume Bad := by
    have heq0 : volume (BadShift 0) = volume (BadShift 0 \ NullAll) := by
      have h1 : BadShift 0 ⊆ (BadShift 0 \ NullAll) ∪ NullAll := fun y hy ↦
        (em (y ∈ NullAll)).elim Or.inr fun hyN ↦ Or.inl ⟨hy, hyN⟩
      exact le_antisymm ((measure_mono h1).trans ((measure_union_le _ _).trans
        (by rw [hNA_0, add_zero]))) (measure_mono sdiff_subset)
    have hle_j : ∀ j ∈ Finset.range b, volume (BadShift 0 \ NullAll) ≤ volume (BadShift j) :=
      fun j hj ↦ measure_mono fun y hy ↦ (mem_iInter₂.mp (hBS0_sub hy)) j hj
    calc (b : ℝ≥0∞) * volume (BadShift 0)
        = ∑ _j ∈ Finset.range b, volume (BadShift 0 \ NullAll) := by
          simp [heq0, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range b, volume (BadShift j) := Finset.sum_le_sum hle_j
      _ ≤ volume Bad := hBS_sum
  have hBS0_lt : volume (BadShift 0) < ENNReal.ofReal (r / 80) := by
    have hmul : (b : ℝ≥0∞) * volume (BadShift 0) < (b : ℝ≥0∞) * ENNReal.ofReal (r / 80) := by
      refine hb_BS0.trans_lt (hconc.trans_le ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    by_contra! hge
    exact hmul.not_ge (mul_le_mul_of_nonneg_left hge zero_le)
  let U₂ := Ico (L - r) L
  let BackBad (m : ℕ) : Set ℝ := { z ∈ U₂ | z - (m : ℝ) * r ∈ Bad }
  let BackNull (m : ℕ) : Set ℝ := { z ∈ U₂ | z - (m : ℝ) * r ∈ NullEq }
  have hU₂_back_sub : ∀ m < b, (fun z ↦ z + (-(m : ℝ) * r)) '' U₂ ⊆ Ico 0 L := by
    intro m hm
    rw [image_add_Ico]
    have hm1 : (m : ℝ) + 1 ≤ b := by exact_mod_cast hm
    intro x ⟨hx1, hx2⟩
    refine ⟨by nlinarith [mul_le_mul_of_nonneg_right hm1 hr0.le], ?_⟩
    have : 0 ≤ (m : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr0.le
    linarith
  have hBN_0 : ∀ m < b, volume (BackNull m) = 0 := fun m hm ↦ by
    have hle := volume_shift_subset_le (-(m : ℝ) * r) (A := NullEq) (hU₂_back_sub m hm)
    have h0 : volume { x ∈ Ico 0 L | x ∈ NullEq } = 0 :=
      measure_mono_null (fun _ ⟨_, hx⟩ ↦ hx) hNullEq_0
    have heq_set : BackNull m = { z ∈ U₂ | z + (-(m : ℝ) * r) ∈ NullEq } := by
      ext z; simp [BackNull, sub_eq_add_neg]
    rw [heq_set]
    exact le_antisymm (hle.trans_eq h0) zero_le
  have hBB_sum : ∑ m ∈ Finset.range b, volume (BackBad m) ≤ volume Bad := by
    have hdisj : (Finset.range b : Set ℕ).PairwiseDisjoint
        (fun m ↦ (fun z ↦ z + (-(m : ℝ) * r)) '' U₂) := by
      intro i _ j _ hij
      rw [Function.onFun, image_add_Ico, image_add_Ico, disjoint_left]
      intro x ⟨h1, h2⟩ ⟨h3, h4⟩
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        nlinarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
        nlinarith
    have hEq_BB : ∀ m, BackBad m = { z ∈ U₂ | z + (-(m : ℝ) * r) ∈ Bad } := fun m ↦ by
      ext z; simp [BackBad, sub_eq_add_neg]
    simp_rw [hEq_BB]
    have hsum := measure_shift_disjoint_sum_le measurableSet_Ico hBad_m hdisj
    refine hsum.trans (measure_mono ?_)
    intro x hx
    obtain ⟨m, _, z, ⟨_, hzB⟩, rfl⟩ := mem_iUnion₂.mp hx
    exact hzB
  let BackNullAll : Set ℝ := ⋃ m ∈ Finset.range b, BackNull m
  have hBNA_0 : volume BackNullAll = 0 := by
    refine (measure_biUnion_null_iff (Finset.finite_toSet _).countable).mpr fun m hm ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range] at hm
    exact hBN_0 m hm
  have hBB0_sub : BackBad 0 \ BackNullAll ⊆ ⋂ m ∈ Finset.range b, BackBad m := by
    intro z ⟨hz0, hzNA⟩
    rw [mem_iInter₂]
    intro m hm
    rw [Finset.mem_range] at hm
    induction m with
    | zero => exact hz0
    | succ k ih =>
      have hk : k < b := by omega
      have hzk := ih hk
      have hznN : z ∉ BackNull (k + 1) := fun h ↦ hzNA (mem_biUnion (Finset.mem_range.mpr hm) h)
      have hzk1 : z - ((k + 1 : ℕ) : ℝ) * r ∈ Ico 0 (L - r) := by
        have hk2 : (k : ℝ) + 2 ≤ b := by exact_mod_cast (by omega : k + 2 ≤ b)
        push_cast
        have hkr0 : 0 ≤ (k : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr0.le
        exact ⟨by nlinarith [hz0.1.1, mul_le_mul_of_nonneg_right hk2 hr0.le],
          by linarith [hz0.1.2]⟩
      have hzk_in : z - ((k + 1 : ℕ) : ℝ) * r ∈ Ico 0 L := ⟨hzk1.1, by linarith [hzk1.2]⟩
      have heq_k : E (twoIntervalStep L r (z - ((k + 1 : ℕ) : ℝ) * r)) =
          (E (z - ((k + 1 : ℕ) : ℝ) * r)).image
            (twoIntervalPerm L r h₀ h₁ (z - ((k + 1 : ℕ) : ℝ) * r)) := by
        by_contra hne_eq; exact hznN ⟨hz0.1, hzk_in, hne_eq⟩
      rw [twoIntervalStep_of_lt hzk1.2, twoIntervalPerm_of_lt h₀ h₁ hzk1.2,
        show z - ((k + 1 : ℕ) : ℝ) * r + r = z - (k : ℝ) * r by push_cast; ring] at heq_k
      refine ⟨hz0.1, hzk_in, fun hEq ↦ ?_⟩
      have heq_k' : C₀.image h₀ = C₀ := hstep1
      have hEq2 : E (z - (k : ℝ) * r) = C₀ := by rw [heq_k, hEq, hstep1]
      exact hzk.2.2 hEq2
  have hBB0_lt : volume (BackBad 0) < ENNReal.ofReal (r / 80) := by
    have heq0 : volume (BackBad 0) = volume (BackBad 0 \ BackNullAll) := by
      have h1 : BackBad 0 ⊆ (BackBad 0 \ BackNullAll) ∪ BackNullAll := fun z hz ↦
        (em (z ∈ BackNullAll)).elim Or.inr fun hzN ↦ Or.inl ⟨hz, hzN⟩
      exact le_antisymm ((measure_mono h1).trans ((measure_union_le _ _).trans
        (by rw [hBNA_0, add_zero]))) (measure_mono sdiff_subset)
    have hle_m : ∀ m ∈ Finset.range b, volume (BackBad 0 \ BackNullAll) ≤ volume (BackBad m) :=
      fun m hm ↦ measure_mono fun z hz ↦ (mem_iInter₂.mp (hBB0_sub hz)) m hm
    have hb_BB0 : (b : ℝ≥0∞) * volume (BackBad 0) ≤ volume Bad :=
      calc (b : ℝ≥0∞) * volume (BackBad 0)
          = ∑ _m ∈ Finset.range b, volume (BackBad 0 \ BackNullAll) := by
            simp [heq0, Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ m ∈ Finset.range b, volume (BackBad m) := Finset.sum_le_sum hle_m
        _ ≤ volume Bad := hBB_sum
    have hmul : (b : ℝ≥0∞) * volume (BackBad 0) < (b : ℝ≥0∞) * ENNReal.ofReal (r / 80) := by
      refine hb_BB0.trans_lt (hconc.trans_le ?_)
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    by_contra! hge
    exact hmul.not_ge (mul_le_mul_of_nonneg_left hge zero_le)
  have hsh₂ : (fun z ↦ z + (r - L)) '' U₂ ⊆ Ico 0 r := by
    rw [image_add_Ico]
    exact fun x ⟨hx1, hx2⟩ ↦ ⟨by linarith, by linarith⟩
  have hPushBad_lt : volume { z ∈ U₂ | z + (r - L) ∈ BadShift 0 } < ENNReal.ofReal (r / 80) := by
    have hle : volume { z ∈ U₂ | z + (r - L) ∈ BadShift 0 } ≤
        volume { x ∈ Ico 0 r | x ∈ BadShift 0 } := volume_shift_subset_le (r - L) hsh₂
    have heq_set : { x ∈ Ico 0 r | x ∈ BadShift 0 } = BadShift 0 := by ext x; simp [BadShift]
    rw [heq_set] at hle
    exact hle.trans_lt hBS0_lt
  have hNullU₂ : volume (U₂ ∩ NullEq) = 0 := measure_mono_null inter_subset_right hNullEq_0
  let FinalBad := BackBad 0 ∪ (U₂ ∩ NullEq) ∪ { z ∈ U₂ | z + (r - L) ∈ BadShift 0 }
  have hFB_lt : volume FinalBad < volume U₂ := by
    have hsum : volume FinalBad < ENNReal.ofReal (r / 80) + 0 + ENNReal.ofReal (r / 80) := by
      refine (measure_union_le _ _).trans_lt ?_
      refine ENNReal.add_lt_add ((measure_union_le _ _).trans_lt ?_) hPushBad_lt
      rw [hNullU₂, add_zero, add_zero]
      exact hBB0_lt
    have hU₂_vol : volume U₂ = ENNReal.ofReal r := by simp only [U₂, Real.volume_Ico]; ring_nf
    have hr80 : ENNReal.ofReal (r / 80) + 0 + ENNReal.ofReal (r / 80) ≤ ENNReal.ofReal r := by
      rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hsum.trans_le (hr80.trans_eq hU₂_vol.symm)
  have hne : (U₂ \ FinalBad).Nonempty := by
    by_contra! hemp
    rw [sdiff_eq_empty] at hemp
    exact hFB_lt.not_ge (measure_mono hemp)
  obtain ⟨z, hzU, hzNF⟩ := hne
  have hz_in : z ∈ Ico 0 L := ⟨by linarith [hzU.1], hzU.2⟩
  have hEz : E z = C₀ := by
    by_contra hneC
    exact hzNF (Or.inl (Or.inl ⟨hzU, by simpa [Bad] using And.intro hz_in hneC⟩))
  have hEz_sh : E (z + (r - L)) = C₀ := by
    by_contra hneC
    refine hzNF (Or.inr ⟨hzU, ?_⟩)
    refine ⟨⟨by linarith [hzU.1], by linarith [hzU.2]⟩, ?_⟩
    simp only [Bad, Nat.cast_zero, zero_mul, add_zero, mem_sep_iff]
    exact ⟨⟨by linarith [hzU.1], by linarith [hzU.2, hL, hr0]⟩, hneC⟩
  have heq_z : E (twoIntervalStep L r z) = (E z).image (twoIntervalPerm L r h₀ h₁ z) := by
    by_contra hne_eq
    exact hzNF (Or.inl (Or.inr ⟨hzU, hz_in, hne_eq⟩))
  rw [twoIntervalStep_of_le hzU.1, twoIntervalPerm_of_le h₀ h₁ hzU.1, hEz,
    show z + r - L = z + (r - L) by ring, hEz_sh] at heq_z
  exact ⟨hstep1, heq_z.symm⟩

/-- **Rigidity under concentration**: if `E : ℝ → Finset Sq` is equivariant under
`twoIntervalStep L r` and takes a single value `C₀` on all of `[0, L)` outside a set of measure
`< L / 100`, then both `h₀` and `h₁` fix `C₀`. -/
theorem twoIntervalSkew_not_concentrated {Sq : Type*} [DecidableEq Sq]
    {L r : ℝ} (hr0 : 0 < r) (hrL : r < L) (h₀ h₁ : Equiv.Perm Sq)
    {E : ℝ → Finset Sq} {C₀ : Finset Sq}
    (hEm : MeasurableSet { y | E y = C₀ })
    (heq : ∀ᵐ y ∂(volume.restrict (Ico 0 L)),
      E (twoIntervalStep L r y) = (E y).image (twoIntervalPerm L r h₀ h₁ y))
    (hconc : volume { y ∈ Ico 0 L | E y ≠ C₀ } < ENNReal.ofReal (L / 100)) :
    C₀.image h₀ = C₀ ∧ C₀.image h₁ = C₀ := by
  rcases le_or_gt r (L / 4) with hr4 | hr4
  · exact twoIntervalSkew_not_concentrated_of_le_quarter hr0 hr4 h₀ h₁ hEm heq hconc
  · rcases lt_or_ge r (3 * L / 4) with hr34 | hr34
    · exact twoIntervalSkew_not_concentrated_of_middle hr4 hr34 h₀ h₁ heq hconc
    · let r' := L - r
      have hr'0 : 0 < r' := by linarith
      have hr'4 : r' ≤ L / 4 := by linarith
      have heq' : ∀ᵐ z ∂(volume.restrict (Ico 0 L)),
          E (twoIntervalStep L r' z) = (E z).image (twoIntervalPerm L r' h₁⁻¹ h₀⁻¹ z) := by
        have h1 : ∀ᵐ z ∂(volume.restrict (Ico 0 r)),
            E (twoIntervalStep L r' z) = (E z).image (twoIntervalPerm L r' h₁⁻¹ h₀⁻¹ z) := by
          have hp := ae_restrict_shift_pullback (S := Ico 0 L) (T := Ico 0 r) (c := L - r)
            measurableSet_Ico measurableSet_Ico
            (by rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩) heq
          filter_upwards [ae_restrict_mem measurableSet_Ico, hp] with z hz hzp
          have hz_lt : z < L - r' := by dsimp [r']; linarith [hz.2]
          have hge : L - r ≤ z + (L - r) := by linarith [hz.1]
          rw [twoIntervalStep_of_le hge, twoIntervalPerm_of_le h₀ h₁ hge,
            show z + (L - r) + r - L = z by ring] at hzp
          rw [twoIntervalStep_of_lt hz_lt, twoIntervalPerm_of_lt h₁⁻¹ h₀⁻¹ hz_lt]
          exact (finset_image_perm_inv_eq h₁ _ _ hzp.symm).symm
        have h2 : ∀ᵐ z ∂(volume.restrict (Ico r L)),
            E (twoIntervalStep L r' z) = (E z).image (twoIntervalPerm L r' h₁⁻¹ h₀⁻¹ z) := by
          have hp := ae_restrict_shift_pullback (S := Ico 0 L) (T := Ico r L) (c := -r)
            measurableSet_Ico measurableSet_Ico
            (by rw [image_add_Ico]; exact fun x ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩) heq
          filter_upwards [ae_restrict_mem measurableSet_Ico, hp] with z hz hzp
          have hz_ge : L - r' ≤ z := by dsimp [r']; linarith [hz.1]
          have hlt : z + -r < L - r := by linarith [hz.2]
          rw [twoIntervalStep_of_lt hlt, twoIntervalPerm_of_lt h₀ h₁ hlt,
            show z + -r + r = z by ring] at hzp
          rw [twoIntervalStep_of_le hz_ge, twoIntervalPerm_of_le h₁⁻¹ h₀⁻¹ hz_ge,
            show z + r' - L = z + -r by dsimp [r']; ring]
          exact (finset_image_perm_inv_eq h₀ _ _ hzp.symm).symm
        have hsplit : Ico 0 L = Ico 0 r ∪ Ico r L := (Ico_union_Ico_eq_Ico hr0.le hrL.le).symm
        rw [hsplit, ae_restrict_union_iff]
        exact ⟨h1, h2⟩
      have hres := twoIntervalSkew_not_concentrated_of_le_quarter hr'0 hr'4 h₁⁻¹ h₀⁻¹ hEm heq'
        hconc
      have hinv0 := finset_image_perm_inv_eq h₀⁻¹ C₀ C₀ hres.2
      have hinv1 := finset_image_perm_inv_eq h₁⁻¹ C₀ C₀ hres.1
      rw [inv_inv] at hinv0 hinv1
      exact ⟨hinv0, hinv1⟩

end TwoIntervalSkew

end Papers.arxiv_2404_00078
