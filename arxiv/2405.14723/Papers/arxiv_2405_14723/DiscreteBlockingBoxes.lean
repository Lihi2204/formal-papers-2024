module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janko Gravner, David Sivakoff, "Competing
   deterministic growth models in two dimensions", arXiv:2405.14723,
   https://arxiv.org/abs/2405.14723v1, DOI: https://doi.org/10.1214/25-ejp1424. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2405_14723.CausalLocality

/-!
# Discrete Rescaled Blocking Boxes and Success Predicates

Defines the lattice rescaling `rescale`, discrete blocking and activation rectangles, and success
predicates (for both `SiteColor` and `Bool` configurations) translating the continuous comparison
construction in `Papers.arxiv-2405.14723.ContinuousComparison` for `B = leftwardNbhd`,
`R = ballL1 ρ` (`1 ≤ ρ`).

## Main declarations

- **Rescaled geometry (`RescaledBoxes`)**: `rescale`, `layerBoxHeight`, `layerBaseY`, `boxYLo`,
  `boxYHi`, `boxXLo`, `boxXHi`, `actWidth`, `actXLo`, `actXHi`, `boxSpanTime`, `blockingBox`,
  `activationBox`, `transBlockingBox`, `transActivationBox`, `sigmaConst`,
  `layerBaseY_sub_one_lt_sigmaConst`, `affineConeDown`, `affineConeUp`.
- **Success predicates (`SuccessPredicates`)**: `IsSuccessfulBox`, `IsSuccessfulLayer`,
  `IsSuccessfulBlockingUpTo`, `IsSuccessfulBlocking`, `IsSuccessfulTrans*`, `IsSuccessful*Bool`,
  measurability/translation/reflection bridges, and `exists_isSuccessfulBox_and_not`.

## Source correspondence

Corresponds to `main.tex` (Section 3.2, lines 687-750, 784-785,
and Section 4, lines 1052-1054).

## Formalization Notes

Line 700 (`S_{ℓ+1} = S_ℓ - h_ℓ` for `ℓ ≥ 1`) is an off-by-one typo for `ℓ ≥ 0`, fixed in
`blockingS` (`Papers.arxiv-2405.14723.ContinuousComparison`).
-/

@[expose] public section

namespace Papers.arxiv_2405_14723

section RescaledBoxes
/-- Lattice rescaling `⌈L * u⌉` of a real coordinate or length `u` by scale `L`. -/
noncomputable def rescale (L u : ℝ) : ℤ := ⌈L * u⌉
lemma rescale_def (L u : ℝ) : rescale L u = ⌈L * u⌉ := rfl
@[simp] lemma rescale_zero (L : ℝ) : rescale L 0 = 0 := by simp [rescale_def]
lemma le_rescale (L u : ℝ) : L * u ≤ (rescale L u : ℝ) := Int.le_ceil (L * u)
lemma rescale_lt_add_one (L u : ℝ) : (rescale L u : ℝ) < L * u + 1 := Int.ceil_lt_add_one (L * u)
lemma one_le_rescale {L u : ℝ} (hL : 0 < L) (hu : 0 < u) : 1 ≤ rescale L u :=
  Int.ceil_pos.mpr (mul_pos hL hu)
lemma abs_sub_rescale_lt_one (L u : ℝ) : |L * u - (rescale L u : ℝ)| < 1 :=
  abs_lt.mpr ⟨by linarith [rescale_lt_add_one L u], by linarith [le_rescale L u]⟩
/-- Vertical height `⌈L / λ ^ (ℓ / 2)⌉` of each box in layer `ℓ`. -/
noncomputable def layerBoxHeight (L α : ℝ) (m ℓ : ℕ) : ℤ := ⌈L / (compLambda α m) ^ ((ℓ : ℝ) / 2)⌉
lemma layerBoxHeight_def (L α : ℝ) (m ℓ : ℕ) :
    layerBoxHeight L α m ℓ = ⌈L / (compLambda α m) ^ ((ℓ : ℝ) / 2)⌉ := rfl
lemma one_le_layerBoxHeight {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m) (ℓ : ℕ) :
    1 ≤ layerBoxHeight L α m ℓ := Int.ceil_pos.mpr (div_pos hL (Real.rpow_pos_of_pos hlam _))
lemma layerBoxHeight_lt (L α : ℝ) (m ℓ : ℕ) :
    (layerBoxHeight L α m ℓ : ℝ) < L / (compLambda α m) ^ ((ℓ : ℝ) / 2) + 1 := Int.ceil_lt_add_one _
/-- Base vertical `y`-coordinate of layer `ℓ` stacked above `y = 0` (`layerBaseY ... 0 = 1`). -/
noncomputable def layerBaseY (L α : ℝ) (m : ℕ) : ℕ → ℤ
  | 0 => 1
  | ℓ + 1 => layerBaseY L α m ℓ + (m : ℤ) * layerBoxHeight L α m ℓ
lemma layerBaseY_def (L α : ℝ) (m : ℕ) : layerBaseY L α m 0 = 1 ∧
    ∀ ℓ : ℕ, layerBaseY L α m (ℓ + 1) = layerBaseY L α m ℓ + (m : ℤ) * layerBoxHeight L α m ℓ :=
  ⟨rfl, fun _ ↦ rfl⟩
@[simp] lemma layerBaseY_zero (L α : ℝ) (m : ℕ) : layerBaseY L α m 0 = 1 := rfl
@[simp] lemma layerBaseY_succ (L α : ℝ) (m ℓ : ℕ) :
    layerBaseY L α m (ℓ + 1) = layerBaseY L α m ℓ + (m : ℤ) * layerBoxHeight L α m ℓ := rfl
lemma one_le_layerBaseY {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m) :
    ∀ ℓ : ℕ, 1 ≤ layerBaseY L α m ℓ
  | 0 => le_rfl
  | ℓ + 1 => by
    have := one_le_layerBaseY hL hlam ℓ; have := one_le_layerBoxHeight hL hlam ℓ
    have := mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (by omega : 0 ≤ layerBoxHeight L α m ℓ)
    rw [layerBaseY_succ]; omega
lemma layerBaseY_le_of_le {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m)
    {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≤ ℓ₂) : layerBaseY L α m ℓ₁ ≤ layerBaseY L α m ℓ₂ := by induction h with
  | refl => exact le_rfl
  | @step b _ ih =>
    have := one_le_layerBoxHeight hL hlam b
    have := mul_nonneg (Nat.cast_nonneg (α := ℤ) m) (by omega : 0 ≤ layerBoxHeight L α m b)
    rw [layerBaseY_succ]; omega
/-- Lower `y`-coordinate of the `k`-th box in layer `ℓ` (centered at `(0, 0)`). -/
noncomputable def boxYLo (L α : ℝ) (m ℓ k : ℕ) : ℤ :=
  layerBaseY L α m ℓ + (k : ℤ) * layerBoxHeight L α m ℓ
/-- Upper `y`-coordinate of the `k`-th box in layer `ℓ` (centered at `(0, 0)`). -/
noncomputable def boxYHi (L α : ℝ) (m ℓ k : ℕ) : ℤ := boxYLo L α m ℓ k + layerBoxHeight L α m ℓ - 1
lemma boxYLo_def (L α : ℝ) (m ℓ k : ℕ) :
    boxYLo L α m ℓ k = layerBaseY L α m ℓ + (k : ℤ) * layerBoxHeight L α m ℓ := rfl
lemma boxYHi_def (L α : ℝ) (m ℓ k : ℕ) :
    boxYHi L α m ℓ k = boxYLo L α m ℓ k + layerBoxHeight L α m ℓ - 1 := rfl
@[simp] lemma boxYLo_zero (L α : ℝ) (m ℓ : ℕ) : boxYLo L α m ℓ 0 = layerBaseY L α m ℓ := by
  simp [boxYLo_def]
lemma boxYLo_le_boxYHi {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m) (ℓ k : ℕ) :
    boxYLo L α m ℓ k ≤ boxYHi L α m ℓ k := by
  have := one_le_layerBoxHeight hL hlam ℓ; rw [boxYHi_def]; omega
@[simp] lemma boxYHi_add_one (L α : ℝ) (m ℓ k : ℕ) :
    boxYHi L α m ℓ k + 1 = boxYLo L α m ℓ (k + 1) := by
  rw [boxYHi_def, boxYLo_def, boxYLo_def]; push_cast; ring
lemma boxYHi_last_add_one (L α : ℝ) {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) :
    boxYHi L α m ℓ (m - 1) + 1 = layerBaseY L α m (ℓ + 1) := by
  rw [boxYHi_add_one, boxYLo_def, Nat.sub_add_cancel hm, layerBaseY_succ]
lemma layerBaseY_le_boxYLo {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m) (ℓ k : ℕ) :
    layerBaseY L α m ℓ ≤ boxYLo L α m ℓ k := by
  have := one_le_layerBoxHeight hL hlam ℓ
  have := mul_nonneg (Nat.cast_nonneg (α := ℤ) k) (by omega : 0 ≤ layerBoxHeight L α m ℓ)
  rw [boxYLo_def]; omega
lemma boxYHi_lt_layerBaseY_succ {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m)
    (ℓ : ℕ) {k : ℕ} (hk : k < m) : boxYHi L α m ℓ k < layerBaseY L α m (ℓ + 1) := by
  have := one_le_layerBoxHeight hL hlam ℓ; have : (k + 1 : ℤ) ≤ m := (by exact_mod_cast hk)
  rw [boxYHi_def, boxYLo_def, layerBaseY_succ]; nlinarith
lemma boxY_disjoint_of_ne {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m)
    {ℓ₁ k₁ ℓ₂ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hne : (ℓ₁, k₁) ≠ (ℓ₂, k₂)) :
    Disjoint (Finset.Icc (boxYLo L α m ℓ₁ k₁) (boxYHi L α m ℓ₁ k₁))
      (Finset.Icc (boxYLo L α m ℓ₂ k₂) (boxYHi L α m ℓ₂ k₂)) := by
  rw [Finset.disjoint_left]; intro y hy₁ hy₂; rw [Finset.mem_Icc] at hy₁ hy₂
  rcases lt_trichotomy ℓ₁ ℓ₂ with hlt | rfl | hgt
  · have := boxYHi_lt_layerBaseY_succ hL hlam ℓ₁ hk₁; have := layerBaseY_le_boxYLo hL hlam ℓ₂ k₂
    have := layerBaseY_le_of_le hL hlam (by omega : ℓ₁ + 1 ≤ ℓ₂); omega
  · have := one_le_layerBoxHeight hL hlam ℓ₁
    rcases lt_or_gt_of_ne (fun h ↦ hne (congrArg (ℓ₁, ·) h)) with hklt | hkgt
    · have := hy₁.2; have := hy₂.1; rw [boxYHi_def, boxYLo_def] at *; have : (k₁ + 1 : ℤ) ≤ k₂ :=
        (by exact_mod_cast hklt); nlinarith
    · have := hy₂.2; have := hy₁.1; rw [boxYHi_def, boxYLo_def] at *; have : (k₂ + 1 : ℤ) ≤ k₁ :=
        (by exact_mod_cast hkgt); nlinarith
  · have := boxYHi_lt_layerBaseY_succ hL hlam ℓ₂ hk₂; have := layerBaseY_le_boxYLo hL hlam ℓ₁ k₁
    have := layerBaseY_le_of_le hL hlam (by omega : ℓ₂ + 1 ≤ ℓ₁); omega
/-- Left `x`-coordinate of the `k`-th box in layer `ℓ` (centered at `(0, 0)`). -/
noncomputable def boxXLo (L α : ℝ) (m ℓ k : ℕ) : ℤ :=
  rescale L ((k : ℝ) * blockingG α m ℓ - ((k : ℝ) + 1) * blockingH α m ℓ + blockingS α m ℓ)
/-- Right `x`-coordinate of the `k`-th box in layer `ℓ` (centered at `(0, 0)`). -/
noncomputable def boxXHi (L α : ℝ) (m ℓ k : ℕ) : ℤ :=
  boxXLo L α m ℓ k + rescale L (blockingG α m ℓ) - 1
lemma boxXLo_def (L α : ℝ) (m ℓ k : ℕ) : boxXLo L α m ℓ k = rescale L
    ((k : ℝ) * blockingG α m ℓ - ((k : ℝ) + 1) * blockingH α m ℓ + blockingS α m ℓ) := rfl
lemma boxXHi_def (L α : ℝ) (m ℓ k : ℕ) :
    boxXHi L α m ℓ k = boxXLo L α m ℓ k + rescale L (blockingG α m ℓ) - 1 := rfl
lemma boxXLo_le_boxXHi {L α : ℝ} {m : ℕ} (hL : 0 < L) (hm : 2 < α * (m : ℝ)) (ℓ k : ℕ) :
    boxXLo L α m ℓ k ≤ boxXHi L α m ℓ k := by
  have := one_le_rescale hL (blockingG_pos hm ℓ); rw [boxXHi_def]; omega
/-- Continuous width of an activation region in layer `ℓ`. -/
noncomputable def actWidth (α αBar : ℝ) (m ℓ : ℕ) : ℝ :=
  if ℓ = 0 then (αBar - α) / 2 else (αBar - α) * blockingH α m (ℓ - 1)
lemma actWidth_def (α αBar : ℝ) (m ℓ : ℕ) : actWidth α αBar m ℓ =
    if ℓ = 0 then (αBar - α) / 2 else (αBar - α) * blockingH α m (ℓ - 1) := rfl
@[simp] lemma actWidth_zero (α αBar : ℝ) (m : ℕ) : actWidth α αBar m 0 = (αBar - α) / 2 := rfl
@[simp] lemma actWidth_succ (α αBar : ℝ) (m ℓ : ℕ) :
    actWidth α αBar m (ℓ + 1) = (αBar - α) * blockingH α m ℓ := by simp [actWidth_def]
lemma actWidth_pos {α αBar : ℝ} {m : ℕ} (hαBar : α < αBar) (hm : 2 < α * (m : ℝ)) :
    ∀ ℓ : ℕ, 0 < actWidth α αBar m ℓ
  | 0 => by rw [actWidth_zero]; linarith
  | j + 1 => by rw [actWidth_succ]; exact mul_pos (sub_pos.mpr hαBar) (blockingH_pos hm j)
/-- Left `x`-coordinate of the `k`-th activation region in layer `ℓ` (centered at `(0, 0)`). -/
noncomputable def actXLo (L α : ℝ) (m ℓ k : ℕ) : ℤ := boxXHi L α m ℓ k + 1
/-- Right `x`-coordinate of the `k`-th activation region in layer `ℓ` (centered at `(0, 0)`). -/
noncomputable def actXHi (L α αBar : ℝ) (m ℓ k : ℕ) : ℤ :=
  actXLo L α m ℓ k + rescale L (actWidth α αBar m ℓ) - 1
lemma actXLo_def (L α : ℝ) (m ℓ k : ℕ) : actXLo L α m ℓ k = boxXHi L α m ℓ k + 1 := rfl
lemma actXHi_def (L α αBar : ℝ) (m ℓ k : ℕ) :
    actXHi L α αBar m ℓ k = actXLo L α m ℓ k + rescale L (actWidth α αBar m ℓ) - 1 := rfl
lemma actXLo_le_actXHi {L α αBar : ℝ} {m : ℕ} (hL : 0 < L) (hαBar : α < αBar)
    (hm : 2 < α * (m : ℝ)) (ℓ k : ℕ) : actXLo L α m ℓ k ≤ actXHi L α αBar m ℓ k := by
  have := one_le_rescale hL (actWidth_pos hαBar hm ℓ); rw [actXHi_def]; omega
/-- Time needed for blue to cross from `actXHi` across `blockingBox` to `boxXLo` in layer `ℓ`. -/
noncomputable def boxSpanTime (L α αBar : ℝ) (m ℓ : ℕ) : ℝ :=
  ((rescale L (blockingG α m ℓ) + rescale L (actWidth α αBar m ℓ) - 1 : ℤ) : ℝ)
lemma boxSpanTime_def (L α αBar : ℝ) (m ℓ : ℕ) : boxSpanTime L α αBar m ℓ =
    ((rescale L (blockingG α m ℓ) + rescale L (actWidth α αBar m ℓ) - 1 : ℤ) : ℝ) := rfl
lemma actXHi_sub_boxXLo_eq (L α αBar : ℝ) (m ℓ k : ℕ) :
    ((actXHi L α αBar m ℓ k - boxXLo L α m ℓ k : ℤ) : ℝ) = boxSpanTime L α αBar m ℓ := by
  rw [actXHi_def, actXLo_def, boxXHi_def, boxSpanTime_def]; congr 1; ring
lemma boxSpanTime_lt (L α αBar : ℝ) (m ℓ : ℕ) :
    boxSpanTime L α αBar m ℓ < L * (blockingG α m ℓ + actWidth α αBar m ℓ) + 1 := by
  rw [boxSpanTime_def]; push_cast
  linarith [rescale_lt_add_one L (blockingG α m ℓ), rescale_lt_add_one L (actWidth α αBar m ℓ)]
/-- Blocking rectangle `(ℓ, k)` centered at `c : ℤ × ℤ`. -/
noncomputable def blockingBox (L α : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectBox (c.1 + boxXLo L α m ℓ k) (c.1 + boxXHi L α m ℓ k)
    (c.2 + boxYLo L α m ℓ k) (c.2 + boxYHi L α m ℓ k)
/-- Activation rectangle `(ℓ, k)` immediately to the right of `blockingBox`, centered at `c`. -/
noncomputable def activationBox (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectBox (c.1 + actXLo L α m ℓ k) (c.1 + actXHi L α αBar m ℓ k)
    (c.2 + boxYLo L α m ℓ k) (c.2 + boxYHi L α m ℓ k)
/-- `reflectY`-transposed blocking rectangle `(ℓ, k)` centered at `c : ℤ × ℤ`. -/
noncomputable def transBlockingBox (L α : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectBox (c.1 + boxXLo L α m ℓ k) (c.1 + boxXHi L α m ℓ k)
    (c.2 - boxYHi L α m ℓ k) (c.2 - boxYLo L α m ℓ k)
/-- `reflectY`-transposed activation rectangle `(ℓ, k)` centered at `c : ℤ × ℤ`. -/
noncomputable def transActivationBox (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  rectBox (c.1 + actXLo L α m ℓ k) (c.1 + actXHi L α αBar m ℓ k)
    (c.2 - boxYHi L α m ℓ k) (c.2 - boxYLo L α m ℓ k)
lemma blockingBox_def (L α : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) : blockingBox L α m ℓ k c =
    rectBox (c.1 + boxXLo L α m ℓ k) (c.1 + boxXHi L α m ℓ k) (c.2 + boxYLo L α m ℓ k)
      (c.2 + boxYHi L α m ℓ k) := rfl
lemma activationBox_def (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) : activationBox L α αBar m ℓ k c =
    rectBox (c.1 + actXLo L α m ℓ k) (c.1 + actXHi L α αBar m ℓ k) (c.2 + boxYLo L α m ℓ k)
      (c.2 + boxYHi L α m ℓ k) := rfl
lemma transBlockingBox_def (L α : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) : transBlockingBox L α m ℓ k c =
    rectBox (c.1 + boxXLo L α m ℓ k) (c.1 + boxXHi L α m ℓ k) (c.2 - boxYHi L α m ℓ k)
      (c.2 - boxYLo L α m ℓ k) := rfl
lemma transActivationBox_def (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) :
    transActivationBox L α αBar m ℓ k c = rectBox (c.1 + actXLo L α m ℓ k)
      (c.1 + actXHi L α αBar m ℓ k) (c.2 - boxYHi L α m ℓ k) (c.2 - boxYLo L α m ℓ k) := rfl
@[simp, grind =] lemma mem_blockingBox_iff {L α : ℝ} {m ℓ k : ℕ} {c z : ℤ × ℤ} :
    z ∈ blockingBox L α m ℓ k c ↔ c.1 + boxXLo L α m ℓ k ≤ z.1 ∧
      z.1 ≤ c.1 + boxXHi L α m ℓ k ∧ c.2 + boxYLo L α m ℓ k ≤ z.2 ∧
      z.2 ≤ c.2 + boxYHi L α m ℓ k := by rw [blockingBox_def, mem_rectBox_iff]
@[simp, grind =] lemma mem_activationBox_iff {L α αBar : ℝ} {m ℓ k : ℕ} {c z : ℤ × ℤ} :
    z ∈ activationBox L α αBar m ℓ k c ↔ c.1 + actXLo L α m ℓ k ≤ z.1 ∧
      z.1 ≤ c.1 + actXHi L α αBar m ℓ k ∧ c.2 + boxYLo L α m ℓ k ≤ z.2 ∧
      z.2 ≤ c.2 + boxYHi L α m ℓ k := by rw [activationBox_def, mem_rectBox_iff]
@[simp, grind =] lemma mem_transBlockingBox_iff {L α : ℝ} {m ℓ k : ℕ} {c z : ℤ × ℤ} :
    z ∈ transBlockingBox L α m ℓ k c ↔ c.1 + boxXLo L α m ℓ k ≤ z.1 ∧
      z.1 ≤ c.1 + boxXHi L α m ℓ k ∧ c.2 - boxYHi L α m ℓ k ≤ z.2 ∧
      z.2 ≤ c.2 - boxYLo L α m ℓ k := by rw [transBlockingBox_def, mem_rectBox_iff]
@[simp, grind =] lemma mem_transActivationBox_iff {L α αBar : ℝ} {m ℓ k : ℕ} {c z : ℤ × ℤ} :
    z ∈ transActivationBox L α αBar m ℓ k c ↔ c.1 + actXLo L α m ℓ k ≤ z.1 ∧
      z.1 ≤ c.1 + actXHi L α αBar m ℓ k ∧ c.2 - boxYHi L α m ℓ k ≤ z.2 ∧
      z.2 ≤ c.2 - boxYLo L α m ℓ k := by rw [transActivationBox_def, mem_rectBox_iff]
@[simp] lemma image_reflectY_blockingBox (L α : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) :
    (blockingBox L α m ℓ k (reflectY c)).image reflectY = transBlockingBox L α m ℓ k c := by
  rw [blockingBox_def, transBlockingBox_def, image_reflectY_rectBox, reflectY_def]; congr 1 <;> ring
@[simp] lemma image_reflectY_activationBox (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) :
    (activationBox L α αBar m ℓ k (reflectY c)).image reflectY =
      transActivationBox L α αBar m ℓ k c := by
  rw [activationBox_def, transActivationBox_def, image_reflectY_rectBox, reflectY_def]
  congr 1 <;> ring
@[simp] lemma image_reflectY_transBlockingBox (L α : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) :
    (transBlockingBox L α m ℓ k (reflectY c)).image reflectY = blockingBox L α m ℓ k c := by
  rw [transBlockingBox_def, blockingBox_def, image_reflectY_rectBox, reflectY_def]; congr 1 <;> ring
@[simp] lemma image_reflectY_transActivationBox (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) :
    (transActivationBox L α αBar m ℓ k (reflectY c)).image reflectY =
      activationBox L α αBar m ℓ k c := by
  rw [transActivationBox_def, activationBox_def, image_reflectY_rectBox, reflectY_def]
  congr 1 <;> ring
private lemma rectBox_disjoint_of_y {x₁ x₁' y₁ y₁' x₂ x₂' y₂ y₂' : ℤ}
    (h : Disjoint (Finset.Icc y₁ y₁') (Finset.Icc y₂ y₂')) :
    Disjoint (rectBox x₁ x₁' y₁ y₁') (rectBox x₂ x₂' y₂ y₂') := by
  rw [Finset.disjoint_left]; intro z h1 h2; rw [mem_rectBox_iff] at h1 h2
  exact Finset.disjoint_left.mp h (Finset.mem_Icc.mpr h1.2.2) (Finset.mem_Icc.mpr h2.2.2)
private lemma boxY_shift_disjoint {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m)
    {ℓ₁ k₁ ℓ₂ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hne : (ℓ₁, k₁) ≠ (ℓ₂, k₂)) (cy : ℤ) :
    Disjoint (Finset.Icc (cy + boxYLo L α m ℓ₁ k₁) (cy + boxYHi L α m ℓ₁ k₁))
      (Finset.Icc (cy + boxYLo L α m ℓ₂ k₂) (cy + boxYHi L α m ℓ₂ k₂)) := by
  rw [Finset.disjoint_left]; intro y h1 h2; rw [Finset.mem_Icc] at h1 h2
  have hy1 : y - cy ∈ Finset.Icc (boxYLo L α m ℓ₁ k₁) (boxYHi L α m ℓ₁ k₁) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hy2 : y - cy ∈ Finset.Icc (boxYLo L α m ℓ₂ k₂) (boxYHi L α m ℓ₂ k₂) :=
    Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact Finset.disjoint_left.mp (boxY_disjoint_of_ne hL hlam hk₁ hk₂ hne) hy1 hy2
lemma disjoint_blockingBox_of_ne {L α : ℝ} {m : ℕ} (hL : 0 < L) (hlam : 0 < compLambda α m)
    {ℓ₁ k₁ ℓ₂ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m) (hne : (ℓ₁, k₁) ≠ (ℓ₂, k₂)) (c : ℤ × ℤ) :
    Disjoint (blockingBox L α m ℓ₁ k₁ c) (blockingBox L α m ℓ₂ k₂ c) :=
  rectBox_disjoint_of_y (boxY_shift_disjoint hL hlam hk₁ hk₂ hne c.2)
lemma disjoint_activationBox_of_ne {L α αBar : ℝ} {m : ℕ} (hL : 0 < L)
    (hlam : 0 < compLambda α m) {ℓ₁ k₁ ℓ₂ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m)
    (hne : (ℓ₁, k₁) ≠ (ℓ₂, k₂)) (c : ℤ × ℤ) : Disjoint (activationBox L α αBar m ℓ₁ k₁ c)
      (activationBox L α αBar m ℓ₂ k₂ c) :=
  rectBox_disjoint_of_y (boxY_shift_disjoint hL hlam hk₁ hk₂ hne c.2)
lemma disjoint_blockingBox_activationBox {L α αBar : ℝ} {m : ℕ} (hL : 0 < L)
    (hlam : 0 < compLambda α m) {ℓ₁ k₁ ℓ₂ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m) (c : ℤ × ℤ) :
    Disjoint (blockingBox L α m ℓ₁ k₁ c) (activationBox L α αBar m ℓ₂ k₂ c) := by
  by_cases hne : (ℓ₁, k₁) = (ℓ₂, k₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hne; rw [Finset.disjoint_left]; intro z h1 h2
    rw [mem_blockingBox_iff] at h1; rw [mem_activationBox_iff, actXLo_def] at h2; omega
  · exact rectBox_disjoint_of_y (boxY_shift_disjoint hL hlam hk₁ hk₂ hne c.2)
lemma disjoint_transActivationBox_of_ne {L α αBar : ℝ} {m : ℕ} (hL : 0 < L)
    (hlam : 0 < compLambda α m) {ℓ₁ k₁ ℓ₂ k₂ : ℕ} (hk₁ : k₁ < m) (hk₂ : k₂ < m)
    (hne : (ℓ₁, k₁) ≠ (ℓ₂, k₂)) (c : ℤ × ℤ) : Disjoint (transActivationBox L α αBar m ℓ₁ k₁ c)
      (transActivationBox L α αBar m ℓ₂ k₂ c) := by
  rw [transActivationBox_def, transActivationBox_def, Finset.disjoint_left]
  intro z h1 h2; rw [mem_rectBox_iff] at h1 h2
  exact Finset.disjoint_left.mp (boxY_disjoint_of_ne hL hlam hk₁ hk₂ hne)
    (Finset.mem_Icc.mpr (show boxYLo L α m ℓ₁ k₁ ≤ c.2 - z.2 ∧
      c.2 - z.2 ≤ boxYHi L α m ℓ₁ k₁ by omega))
    (Finset.mem_Icc.mpr (show boxYLo L α m ℓ₂ k₂ ≤ c.2 - z.2 ∧
      c.2 - z.2 ≤ boxYHi L α m ℓ₂ k₂ by omega))
lemma card_activationBox (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ) :
    (activationBox L α αBar m ℓ k c).card =
      (rescale L (actWidth α αBar m ℓ)).toNat * (layerBoxHeight L α m ℓ).toNat := by
  rw [activationBox_def, rectBox_def, Finset.card_product, Int.card_Icc, Int.card_Icc,
    show c.1 + actXHi L α αBar m ℓ k + 1 - (c.1 + actXLo L α m ℓ k) =
      rescale L (actWidth α αBar m ℓ) from by rw [actXHi_def]; ring,
    show c.2 + boxYHi L α m ℓ k + 1 - (c.2 + boxYLo L α m ℓ k) =
      layerBoxHeight L α m ℓ from by rw [boxYHi_def]; ring]
private lemma one_lt_sqrt_of_one_lt {x : ℝ} (h : 1 < x) :
    1 < Real.sqrt x := by nlinarith [Real.sq_sqrt (zero_lt_one.trans h).le, Real.sqrt_nonneg x]
/-- Vertical offset constant `σ = 2 * m * √λ / (√λ - 1)` from `main.tex` line 801. -/
noncomputable def sigmaConst (α : ℝ) (m : ℕ) : ℝ :=
  2 * (m : ℝ) * Real.sqrt (compLambda α m) / (Real.sqrt (compLambda α m) - 1)
lemma sigmaConst_def (α : ℝ) (m : ℕ) : sigmaConst α m =
    2 * (m : ℝ) * Real.sqrt (compLambda α m) / (Real.sqrt (compLambda α m) - 1) := rfl
lemma sigmaConst_pos {α : ℝ} {m : ℕ} (hm : 2 < α * (m : ℝ)) (hα : 0 < α) : 0 < sigmaConst α m := by
  have := one_lt_sqrt_of_one_lt ((one_lt_compLambda_iff α m).mpr hm); have : (0 : ℝ) < m :=
    (by nlinarith); rw [sigmaConst_def]; exact div_pos (by positivity) (by linarith)
lemma layerBaseY_sub_one_eq_sum (L α : ℝ) (m : ℕ) : ∀ ℓ : ℕ, (layerBaseY L α m ℓ - 1 : ℤ) =
    (m : ℤ) * ∑ j ∈ Finset.range ℓ, layerBoxHeight L α m j
  | 0 => by simp
  | ℓ + 1 => by
    rw [layerBaseY_succ, Finset.sum_range_succ, mul_add]
    linarith [layerBaseY_sub_one_eq_sum L α m ℓ]
/-- Vertical height bound (`main.tex` line 810):
`layerBaseY L α m (ℓ + 1) - 1 < m * (ℓ + 1) + L * (sigmaConst α m / 2)`. -/
theorem layerBaseY_sub_one_lt_sigmaConst {L α : ℝ} {m : ℕ} (hL : 0 < L)
    (hm : 2 < α * (m : ℝ)) (hα : 0 < α) (ℓ : ℕ) : ((layerBaseY L α m (ℓ + 1) - 1 : ℤ) : ℝ) <
      (m : ℝ) * ((ℓ : ℝ) + 1) + L * (sigmaConst α m / 2) := by
  have hlam := (one_lt_compLambda_iff α m).mpr hm; have hlam_pos := zero_lt_one.trans hlam
  have hm_pos : (0 : ℝ) < m := (by nlinarith); have hsq_gt := one_lt_sqrt_of_one_lt hlam
  have hsq_pos := zero_lt_one.trans hsq_gt; let q := (Real.sqrt (compLambda α m))⁻¹
  have hq_lt := inv_lt_one_of_one_lt₀ hsq_gt
  have hsum_lt : (∑ j ∈ Finset.range (ℓ + 1), (layerBoxHeight L α m j : ℝ)) <
      ((ℓ : ℝ) + 1) + L * ∑ j ∈ Finset.range (ℓ + 1), q ^ j := calc
    _ < ∑ j ∈ Finset.range (ℓ + 1), (L / (compLambda α m) ^ ((j : ℝ) / 2) + 1) :=
        Finset.sum_lt_sum (fun j _ ↦ (layerBoxHeight_lt L α m j).le)
          ⟨0, Finset.mem_range.mpr (Nat.succ_pos ℓ), layerBoxHeight_lt L α m 0⟩
    _ = ∑ j ∈ Finset.range (ℓ + 1), (1 + L * q ^ j) := Finset.sum_congr rfl fun j _ ↦ by
        rw [show (compLambda α m) ^ ((j : ℝ) / 2) = (Real.sqrt (compLambda α m)) ^ j from by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlam_pos.le]; congr 1; ring,
          div_eq_mul_inv, ← inv_pow]; dsimp only [q]; ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, Finset.mul_sum]; push_cast; rfl
  have hgeom : ∑ j ∈ Finset.range (ℓ + 1), q ^ j <
      Real.sqrt (compLambda α m) / (Real.sqrt (compLambda α m) - 1) := by
    rw [geom_sum_eq hq_lt.ne, ← neg_div_neg_eq, neg_sub, neg_sub]
    have : 1 / (1 - q) = Real.sqrt (compLambda α m) / (Real.sqrt (compLambda α m) - 1) := by
      dsimp only [q]; field_simp [hsq_pos.ne', (sub_pos.mpr hsq_gt).ne']
    rw [← this]; exact div_lt_div_of_pos_right
      (sub_lt_self 1 (pow_pos (inv_pos.mpr hsq_pos) (ℓ + 1))) (sub_pos.mpr hq_lt)
  rw [show ((layerBaseY L α m (ℓ + 1) - 1 : ℤ) : ℝ) = (m : ℝ) *
      ∑ j ∈ Finset.range (ℓ + 1), (layerBoxHeight L α m j : ℝ) from by
    exact_mod_cast layerBaseY_sub_one_eq_sum L α m (ℓ + 1), sigmaConst_def]
  have := mul_lt_mul_of_pos_left hgeom hL; have := mul_lt_mul_of_pos_left (by linarith :
    ∑ j ∈ Finset.range (ℓ + 1), (layerBoxHeight L α m j : ℝ) < ((ℓ : ℝ) + 1) +
      L * (Real.sqrt (compLambda α m) / (Real.sqrt (compLambda α m) - 1))) hm_pos
  linarith [show (m : ℝ) * (((ℓ : ℝ) + 1) + L * (Real.sqrt (compLambda α m) /
    (Real.sqrt (compLambda α m) - 1))) = (m : ℝ) * ((ℓ : ℝ) + 1) + L * (2 * (m : ℝ) *
      Real.sqrt (compLambda α m) / (Real.sqrt (compLambda α m) - 1) / 2) from by ring]
/-- Downward affine cone `(x₀, y₀) + {(x, y) | y ≤ -|x|}` (`main.tex` line 746). -/
def affineConeDown (x₀ y₀ : ℝ) : Set (ℝ × ℝ) := {z | z.2 ≤ y₀ - |z.1 - x₀|}
/-- Upward affine cone `(x₀, y₀) + {(x, y) | y ≥ |x|}` (`main.tex` line 747). -/
def affineConeUp (x₀ y₀ : ℝ) : Set (ℝ × ℝ) := {z | y₀ + |z.1 - x₀| ≤ z.2}
lemma affineConeDown_def (x₀ y₀ : ℝ) : affineConeDown x₀ y₀ = {z | z.2 ≤ y₀ - |z.1 - x₀|} := rfl
lemma affineConeUp_def (x₀ y₀ : ℝ) : affineConeUp x₀ y₀ = {z | y₀ + |z.1 - x₀| ≤ z.2} := rfl
@[simp, grind =] lemma mem_affineConeDown_iff {x₀ y₀ : ℝ} {z : ℝ × ℝ} :
    z ∈ affineConeDown x₀ y₀ ↔ z.2 ≤ y₀ - |z.1 - x₀| := Iff.rfl
@[simp, grind =] lemma mem_affineConeUp_iff {x₀ y₀ : ℝ} {z : ℝ × ℝ} :
    z ∈ affineConeUp x₀ y₀ ↔ y₀ + |z.1 - x₀| ≤ z.2 := Iff.rfl
lemma reflectY_mem_affineConeDown_iff (x₀ y₀ : ℝ) (z : ℤ × ℤ) :
    (((reflectY z).1 : ℝ), ((reflectY z).2 : ℝ)) ∈ affineConeDown x₀ (-y₀) ↔
      ((z.1 : ℝ), (z.2 : ℝ)) ∈ affineConeUp x₀ y₀ := by
  simp only [reflectY_def, mem_affineConeDown_iff, mem_affineConeUp_iff, Int.cast_neg]
  constructor <;> intro h <;> linarith
end RescaledBoxes
section SuccessPredicates
/-- Box `(ℓ, k)` centered at `c` is successful in `ω` (`main.tex` lines 739, 1052) when its
activation region contains `ρ` consecutive rows each with at least one initially `.blue` site. -/
def IsSuccessfulBox (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ) (ω : ℤ × ℤ → SiteColor) : Prop :=
  ∃ y₀ : ℤ, c.2 + boxYLo L α m ℓ k ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ c.2 + boxYHi L α m ℓ k ∧
    ∀ y : ℤ, y₀ ≤ y → y ≤ y₀ + (ρ : ℤ) - 1 →
      ∃ x : ℤ, c.1 + actXLo L α m ℓ k ≤ x ∧ x ≤ c.1 + actXHi L α αBar m ℓ k ∧ ω (x, y) = .blue
/-- Layer `ℓ` centered at `c` is successful in `ω` when every box `k < m` is successful. -/
def IsSuccessfulLayer (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ) (ω : ℤ × ℤ → SiteColor) : Prop :=
  ∀ k : ℕ, k < m → IsSuccessfulBox L α αBar m ρ ℓ k c ω
/-- Blocking configuration centered at `c` is successful through layer `ℓ` (`∀ j ≤ ℓ`). -/
def IsSuccessfulBlockingUpTo (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : Prop := ∀ j : ℕ, j ≤ ℓ → IsSuccessfulLayer L α αBar m ρ j c ω
/-- Entire blocking configuration centered at `c` is successful (`∀ ℓ : ℕ`). -/
def IsSuccessfulBlocking (L α αBar : ℝ) (m ρ : ℕ) (c : ℤ × ℤ) (ω : ℤ × ℤ → SiteColor) : Prop :=
  ∀ ℓ : ℕ, IsSuccessfulLayer L α αBar m ρ ℓ c ω
/-- `reflectY`-transposed box `(ℓ, k)` centered at `c` is successful in `ω`. -/
def IsSuccessfulTransBox (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : Prop :=
  ∃ y₀ : ℤ, c.2 - boxYHi L α m ℓ k ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ c.2 - boxYLo L α m ℓ k ∧
    ∀ y : ℤ, y₀ ≤ y → y ≤ y₀ + (ρ : ℤ) - 1 →
      ∃ x : ℤ, c.1 + actXLo L α m ℓ k ≤ x ∧ x ≤ c.1 + actXHi L α αBar m ℓ k ∧ ω (x, y) = .blue
/-- `reflectY`-transposed layer `ℓ` centered at `c` is successful in `ω`. -/
def IsSuccessfulTransLayer (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : Prop := ∀ k : ℕ, k < m → IsSuccessfulTransBox L α αBar m ρ ℓ k c ω
/-- `reflectY`-transposed blocking configuration centered at `c` is successful through layer `ℓ`. -/
def IsSuccessfulTransBlockingUpTo (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : Prop := ∀ j : ℕ, j ≤ ℓ → IsSuccessfulTransLayer L α αBar m ρ j c ω
/-- Entire `reflectY`-transposed blocking configuration centered at `c` is successful. -/
def IsSuccessfulTransBlocking (L α αBar : ℝ) (m ρ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : Prop := ∀ ℓ : ℕ, IsSuccessfulTransLayer L α αBar m ρ ℓ c ω
/-- Pure-`Bool` field variant of `IsSuccessfulBox` for measuring under `bernoulliHomMeasure`. -/
def IsSuccessfulBoxBool (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ) (β : ℤ × ℤ → Bool) : Prop :=
  ∃ y₀ : ℤ, c.2 + boxYLo L α m ℓ k ≤ y₀ ∧ y₀ + (ρ : ℤ) - 1 ≤ c.2 + boxYHi L α m ℓ k ∧
    ∀ y : ℤ, y₀ ≤ y → y ≤ y₀ + (ρ : ℤ) - 1 →
      ∃ x : ℤ, c.1 + actXLo L α m ℓ k ≤ x ∧ x ≤ c.1 + actXHi L α αBar m ℓ k ∧ β (x, y) = true
/-- Pure-`Bool` field variant of `IsSuccessfulLayer`. -/
def IsSuccessfulLayerBool (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ) (β : ℤ × ℤ → Bool) : Prop :=
  ∀ k : ℕ, k < m → IsSuccessfulBoxBool L α αBar m ρ ℓ k c β
/-- Pure-`Bool` field variant of `IsSuccessfulBlockingUpTo`. -/
def IsSuccessfulBlockingUpToBool (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (β : ℤ × ℤ → Bool) : Prop := ∀ j : ℕ, j ≤ ℓ → IsSuccessfulLayerBool L α αBar m ρ j c β
/-- Pure-`Bool` field variant of `IsSuccessfulBlocking`. -/
def IsSuccessfulBlockingBool (L α αBar : ℝ) (m ρ : ℕ) (c : ℤ × ℤ) (β : ℤ × ℤ → Bool) : Prop :=
  ∀ ℓ : ℕ, IsSuccessfulLayerBool L α αBar m ρ ℓ c β
lemma isSuccessfulBox_def (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ) (ω : ℤ × ℤ → SiteColor) :
    IsSuccessfulBox L α αBar m ρ ℓ k c ω ↔ ∃ y₀ : ℤ, c.2 + boxYLo L α m ℓ k ≤ y₀ ∧
      y₀ + (ρ : ℤ) - 1 ≤ c.2 + boxYHi L α m ℓ k ∧ ∀ y : ℤ, y₀ ≤ y → y ≤ y₀ + (ρ : ℤ) - 1 →
        ∃ x : ℤ, c.1 + actXLo L α m ℓ k ≤ x ∧ x ≤ c.1 + actXHi L α αBar m ℓ k ∧ ω (x, y) = .blue :=
  Iff.rfl
lemma isSuccessfulLayer_def (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ) (ω : ℤ × ℤ → SiteColor) :
    IsSuccessfulLayer L α αBar m ρ ℓ c ω ↔
      ∀ k : ℕ, k < m → IsSuccessfulBox L α αBar m ρ ℓ k c ω := Iff.rfl
lemma isSuccessfulBlockingUpTo_def (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulBlockingUpTo L α αBar m ρ ℓ c ω ↔
      ∀ j : ℕ, j ≤ ℓ → IsSuccessfulLayer L α αBar m ρ j c ω := Iff.rfl
lemma isSuccessfulBlocking_def (L α αBar : ℝ) (m ρ : ℕ) (c : ℤ × ℤ) (ω : ℤ × ℤ → SiteColor) :
    IsSuccessfulBlocking L α αBar m ρ c ω ↔ ∀ ℓ : ℕ, IsSuccessfulLayer L α αBar m ρ ℓ c ω := Iff.rfl
lemma isSuccessfulTransBox_def (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ) (ω : ℤ × ℤ → SiteColor) :
    IsSuccessfulTransBox L α αBar m ρ ℓ k c ω ↔ ∃ y₀ : ℤ, c.2 - boxYHi L α m ℓ k ≤ y₀ ∧
      y₀ + (ρ : ℤ) - 1 ≤ c.2 - boxYLo L α m ℓ k ∧ ∀ y : ℤ, y₀ ≤ y → y ≤ y₀ + (ρ : ℤ) - 1 →
        ∃ x : ℤ, c.1 + actXLo L α m ℓ k ≤ x ∧ x ≤ c.1 + actXHi L α αBar m ℓ k ∧
          ω (x, y) = .blue := Iff.rfl
lemma isSuccessfulTransLayer_def (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulTransLayer L α αBar m ρ ℓ c ω ↔
      ∀ k : ℕ, k < m → IsSuccessfulTransBox L α αBar m ρ ℓ k c ω := Iff.rfl
lemma isSuccessfulTransBlockingUpTo_def (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulTransBlockingUpTo L α αBar m ρ ℓ c ω ↔
      ∀ j : ℕ, j ≤ ℓ → IsSuccessfulTransLayer L α αBar m ρ j c ω := Iff.rfl
lemma isSuccessfulTransBlocking_def (L α αBar : ℝ) (m ρ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulTransBlocking L α αBar m ρ c ω ↔
      ∀ ℓ : ℕ, IsSuccessfulTransLayer L α αBar m ρ ℓ c ω := Iff.rfl
lemma isSuccessfulBoxBool_def (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ) (β : ℤ × ℤ → Bool) :
    IsSuccessfulBoxBool L α αBar m ρ ℓ k c β ↔ ∃ y₀ : ℤ, c.2 + boxYLo L α m ℓ k ≤ y₀ ∧
      y₀ + (ρ : ℤ) - 1 ≤ c.2 + boxYHi L α m ℓ k ∧ ∀ y : ℤ, y₀ ≤ y → y ≤ y₀ + (ρ : ℤ) - 1 →
        ∃ x : ℤ, c.1 + actXLo L α m ℓ k ≤ x ∧ x ≤ c.1 + actXHi L α αBar m ℓ k ∧
          β (x, y) = true := Iff.rfl
lemma isSuccessfulLayerBool_def (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ) (β : ℤ × ℤ → Bool) :
    IsSuccessfulLayerBool L α αBar m ρ ℓ c β ↔
      ∀ k : ℕ, k < m → IsSuccessfulBoxBool L α αBar m ρ ℓ k c β := Iff.rfl
lemma isSuccessfulBlockingUpToBool_def (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (β : ℤ × ℤ → Bool) : IsSuccessfulBlockingUpToBool L α αBar m ρ ℓ c β ↔
      ∀ j : ℕ, j ≤ ℓ → IsSuccessfulLayerBool L α αBar m ρ j c β := Iff.rfl
lemma isSuccessfulBlockingBool_def (L α αBar : ℝ) (m ρ : ℕ) (c : ℤ × ℤ) (β : ℤ × ℤ → Bool) :
    IsSuccessfulBlockingBool L α αBar m ρ c β ↔
      ∀ ℓ : ℕ, IsSuccessfulLayerBool L α αBar m ρ ℓ c β := Iff.rfl
private lemma hasConsecRows_one_iff (P : ℤ × ℤ → Prop) (xLo xHi yLo yHi : ℤ) :
    (∃ y₀ : ℤ, yLo ≤ y₀ ∧ y₀ + ((1 : ℕ) : ℤ) - 1 ≤ yHi ∧ ∀ y : ℤ,
      y₀ ≤ y → y ≤ y₀ + ((1 : ℕ) : ℤ) - 1 → ∃ x : ℤ, xLo ≤ x ∧ x ≤ xHi ∧ P (x, y)) ↔
      ∃ z ∈ rectBox xLo xHi yLo yHi, P z := by
  constructor
  · rintro ⟨y₀, hy1, hy2, h⟩; simp only [Nat.cast_one] at hy2
    obtain ⟨x, hx1, hx2, hxP⟩ := h y₀ le_rfl (by simp only [Nat.cast_one]; omega)
    exact ⟨(x, y₀), mem_rectBox_iff.mpr ⟨hx1, hx2, hy1, by omega⟩, hxP⟩
  · rintro ⟨⟨x, y⟩, hz, hzP⟩; rw [mem_rectBox_iff] at hz
    refine ⟨y, hz.2.2.1, by simp only [Nat.cast_one]; omega, fun y' hy1 hy2 ↦ ?_⟩
    simp only [Nat.cast_one] at hy2; obtain rfl : y' = y := (by omega); exact ⟨x, hz.1, hz.2.1, hzP⟩
@[simp] lemma isSuccessfulBox_one_iff (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulBox L α αBar m 1 ℓ k c ω ↔
      ∃ z ∈ activationBox L α αBar m ℓ k c, ω z = .blue := by
  rw [isSuccessfulBox_def, activationBox_def]
  exact hasConsecRows_one_iff (fun z ↦ ω z = .blue) _ _ _ _
@[simp] lemma isSuccessfulBoxBool_one_iff (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ)
    (β : ℤ × ℤ → Bool) : IsSuccessfulBoxBool L α αBar m 1 ℓ k c β ↔
      ∃ z ∈ activationBox L α αBar m ℓ k c, β z = true := by
  rw [isSuccessfulBoxBool_def, activationBox_def]
  exact hasConsecRows_one_iff (fun z ↦ β z = true) _ _ _ _
@[simp] lemma isSuccessfulTransBox_one_iff (L α αBar : ℝ) (m ℓ k : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulTransBox L α αBar m 1 ℓ k c ω ↔
      ∃ z ∈ transActivationBox L α αBar m ℓ k c, ω z = .blue := by
  rw [isSuccessfulTransBox_def, transActivationBox_def]
  exact hasConsecRows_one_iff (fun z ↦ ω z = .blue) _ _ _ _
lemma isSuccessfulBox_iff_bool (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulBox L α αBar m ρ ℓ k c ω ↔
      IsSuccessfulBoxBool L α αBar m ρ ℓ k c (fun z ↦ decide (ω z = .blue)) := by
  simp only [isSuccessfulBox_def, isSuccessfulBoxBool_def, decide_eq_true_eq]
lemma isSuccessfulBox_of_bool_le {L α αBar : ℝ} {m ρ ℓ k : ℕ} {c : ℤ × ℤ} {β : ℤ × ℤ → Bool}
    {ω : ℤ × ℤ → SiteColor} (hsub : ∀ z ∈ activationBox L α αBar m ℓ k c, β z = true → ω z = .blue)
    (hβ : IsSuccessfulBoxBool L α αBar m ρ ℓ k c β) : IsSuccessfulBox L α αBar m ρ ℓ k c ω := by
  rcases hβ with ⟨y₀, hy1, hy2, h⟩; refine ⟨y₀, hy1, hy2, fun y hly huy ↦ ?_⟩
  obtain ⟨x, hx1, hx2, hxβ⟩ := h y hly huy
  exact ⟨x, hx1, hx2, hsub (x, y) (mem_activationBox_iff.mpr ⟨hx1, hx2, by omega, by omega⟩) hxβ⟩
lemma isSuccessfulLayer_of_bool_le {L α αBar : ℝ} {m ρ ℓ : ℕ} {c : ℤ × ℤ}
    {β : ℤ × ℤ → Bool} {ω : ℤ × ℤ → SiteColor} (hsub : ∀ z : ℤ × ℤ, β z = true → ω z = .blue)
    (hβ : IsSuccessfulLayerBool L α αBar m ρ ℓ c β) : IsSuccessfulLayer L α αBar m ρ ℓ c ω :=
  fun k hk ↦ isSuccessfulBox_of_bool_le (fun z _ hz ↦ hsub z hz) (hβ k hk)
lemma isSuccessfulBlockingUpTo_of_bool_le {L α αBar : ℝ} {m ρ ℓ : ℕ} {c : ℤ × ℤ}
    {β : ℤ × ℤ → Bool} {ω : ℤ × ℤ → SiteColor} (hsub : ∀ z : ℤ × ℤ, β z = true → ω z = .blue)
    (hβ : IsSuccessfulBlockingUpToBool L α αBar m ρ ℓ c β) :
    IsSuccessfulBlockingUpTo L α αBar m ρ ℓ c ω :=
  fun j hj ↦ isSuccessfulLayer_of_bool_le hsub (hβ j hj)
lemma isSuccessfulBoxBool_eq_iUnion (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ) :
    {β : ℤ × ℤ → Bool | IsSuccessfulBoxBool L α αBar m ρ ℓ k c β} =
      ⋃ y₀ ∈ Finset.Icc (c.2 + boxYLo L α m ℓ k) (c.2 + boxYHi L α m ℓ k - (ρ : ℤ) + 1),
        ⋂ y ∈ Finset.Icc y₀ (y₀ + (ρ : ℤ) - 1),
          ⋃ x ∈ Finset.Icc (c.1 + actXLo L α m ℓ k) (c.1 + actXHi L α αBar m ℓ k),
            (fun β : ℤ × ℤ → Bool ↦ β (x, y)) ⁻¹' {true} := by
  ext β; simp only [Set.mem_ofPred_eq, isSuccessfulBoxBool_def, Set.mem_iUnion₂, Set.mem_iInter₂,
    Finset.mem_Icc, Set.mem_preimage, Set.mem_singleton_iff]; constructor
  · rintro ⟨y₀, hy1, hy2, h⟩; exact ⟨y₀, ⟨hy1, by omega⟩, fun y hy ↦
      let ⟨x, hx1, hx2, hxb⟩ := h y hy.1 hy.2; ⟨x, ⟨hx1, hx2⟩, hxb⟩⟩
  · rintro ⟨y₀, ⟨hy1l, hy1r⟩, h⟩; exact ⟨y₀, hy1l, by omega, fun y hly huy ↦
      let ⟨x, ⟨hx1, hx2⟩, hxb⟩ := h y ⟨hly, huy⟩; ⟨x, hx1, hx2, hxb⟩⟩
lemma isSuccessfulBoxBool_eq_of_agree {L α αBar : ℝ} {m ρ ℓ k : ℕ} {c : ℤ × ℤ}
    {β₁ β₂ : ℤ × ℤ → Bool} (h : ∀ z ∈ activationBox L α αBar m ℓ k c, β₁ z = β₂ z) :
    IsSuccessfulBoxBool L α αBar m ρ ℓ k c β₁ ↔ IsSuccessfulBoxBool L α αBar m ρ ℓ k c β₂ := by
  simp only [isSuccessfulBoxBool_def]
  refine exists_congr fun y₀ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun y _ ↦ forall_congr' fun _ ↦ exists_congr fun x ↦
      and_congr_right fun hx1 ↦ and_congr_right fun hx2 ↦ ?_
  rw [h (x, y) (mem_activationBox_iff.mpr ⟨hx1, hx2, by omega, by omega⟩)]
lemma measurableSet_isSuccessfulBoxBool (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ) :
    MeasurableSet {β : ℤ × ℤ → Bool | IsSuccessfulBoxBool L α αBar m ρ ℓ k c β} := by
  rw [isSuccessfulBoxBool_eq_iUnion]
  exact MeasurableSet.biUnion (Finset.countable_toSet
      (Finset.Icc (c.2 + boxYLo L α m ℓ k) (c.2 + boxYHi L α m ℓ k - (ρ : ℤ) + 1))) fun y₀ _ ↦
    MeasurableSet.biInter (Finset.countable_toSet (Finset.Icc y₀ (y₀ + (ρ : ℤ) - 1))) fun y _ ↦
      MeasurableSet.biUnion (Finset.countable_toSet
        (Finset.Icc (c.1 + actXLo L α m ℓ k) (c.1 + actXHi L α αBar m ℓ k))) fun x _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply (x, y))
lemma measurableSet_isSuccessfulLayerBool (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ) :
    MeasurableSet {β : ℤ × ℤ → Bool | IsSuccessfulLayerBool L α αBar m ρ ℓ c β} := by
  rw [show {β : ℤ × ℤ → Bool | IsSuccessfulLayerBool L α αBar m ρ ℓ c β} =
      ⋂ k ∈ Finset.range m, {β | IsSuccessfulBoxBool L α αBar m ρ ℓ k c β} by
    ext; simp [isSuccessfulLayerBool_def]]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range m)) fun k _ ↦
    measurableSet_isSuccessfulBoxBool L α αBar m ρ ℓ k c
lemma measurableSet_isSuccessfulBlockingUpToBool (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ) :
    MeasurableSet {β : ℤ × ℤ → Bool | IsSuccessfulBlockingUpToBool L α αBar m ρ ℓ c β} := by
  rw [show {β : ℤ × ℤ → Bool | IsSuccessfulBlockingUpToBool L α αBar m ρ ℓ c β} =
      ⋂ j ∈ Finset.range (ℓ + 1), {β | IsSuccessfulLayerBool L α αBar m ρ j c β} by
    ext; simp [isSuccessfulBlockingUpToBool_def]]
  exact MeasurableSet.biInter (Finset.countable_toSet (Finset.range (ℓ + 1))) fun j _ ↦
    measurableSet_isSuccessfulLayerBool L α αBar m ρ j c
lemma measurableSet_isSuccessfulBlockingBool (L α αBar : ℝ) (m ρ : ℕ) (c : ℤ × ℤ) :
    MeasurableSet {β : ℤ × ℤ → Bool | IsSuccessfulBlockingBool L α αBar m ρ c β} := by
  rw [show {β : ℤ × ℤ → Bool | IsSuccessfulBlockingBool L α αBar m ρ c β} =
      ⋂ ℓ : ℕ, {β | IsSuccessfulLayerBool L α αBar m ρ ℓ c β} by
    ext; simp [isSuccessfulBlockingBool_def]]
  exact MeasurableSet.iInter fun ℓ ↦ measurableSet_isSuccessfulLayerBool L α αBar m ρ ℓ c
lemma isSuccessfulBox_translate_iff (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c v : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulBox L α αBar m ρ ℓ k c (fun z ↦ ω (z + v)) ↔
      IsSuccessfulBox L α αBar m ρ ℓ k (c + v) ω := by
  rw [isSuccessfulBox_def, isSuccessfulBox_def]; constructor <;> rintro ⟨y₀, hy1, hy2, h⟩
  · exact ⟨y₀ + v.2, by simp; omega, by simp; omega, fun y hly huy ↦
      let ⟨x, hx1, hx2, hx⟩ := h (y - v.2) (by omega) (by omega); ⟨x + v.1, by simp; omega,
        by simp; omega,
        by rwa [show (x, y - v.2) + v = (x + v.1, y) from Prod.ext rfl (by simp)] at hx⟩⟩
  · refine ⟨y₀ - v.2, by simp only [Prod.snd_add] at hy1; omega,
      by simp only [Prod.snd_add] at hy2; omega, fun y hly huy ↦ ?_⟩
    obtain ⟨x, hx1, hx2, hx⟩ := h (y + v.2) (by omega) (by omega)
    exact ⟨x - v.1, by simp only [Prod.fst_add] at hx1; omega,
      by simp only [Prod.fst_add] at hx2; omega,
      by rwa [show (x - v.1, y) + v = (x, y + v.2) from Prod.ext (by simp) (by simp)]⟩
lemma isSuccessfulTransBox_iff_reflectY (L α αBar : ℝ) (m ρ ℓ k : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulTransBox L α αBar m ρ ℓ k c ω ↔
      IsSuccessfulBox L α αBar m ρ ℓ k (reflectY c) (fun z ↦ ω (reflectY z)) := by
  rw [isSuccessfulTransBox_def, isSuccessfulBox_def, reflectY_def]
  constructor <;> rintro ⟨y₀, hy1, hy2, h⟩
  · exact ⟨-(y₀ + (ρ : ℤ) - 1), by dsimp only; omega, by dsimp only; omega, fun y hly huy ↦
      let ⟨x, hx1, hx2, hx⟩ := h (-y) (by omega) (by omega)
      ⟨x, hx1, hx2, by simpa [reflectY_def] using hx⟩⟩
  · exact ⟨-(y₀ + (ρ : ℤ) - 1), by dsimp only at hy1; omega, by dsimp only at hy2; omega,
      fun y hly huy ↦ let ⟨x, hx1, hx2, hx⟩ := h (-y) (by omega) (by omega)
        ⟨x, hx1, hx2, by simpa [reflectY_def] using hx⟩⟩
lemma isSuccessfulTransBlockingUpTo_iff_reflectY (L α αBar : ℝ) (m ρ ℓ : ℕ) (c : ℤ × ℤ)
    (ω : ℤ × ℤ → SiteColor) : IsSuccessfulTransBlockingUpTo L α αBar m ρ ℓ c ω ↔
      IsSuccessfulBlockingUpTo L α αBar m ρ ℓ (reflectY c) (fun z ↦ ω (reflectY z)) := by
  simp only [isSuccessfulTransBlockingUpTo_def, isSuccessfulTransLayer_def,
    isSuccessfulBlockingUpTo_def, isSuccessfulLayer_def, isSuccessfulTransBox_iff_reflectY]
/-- Non-vacuity witness on `(ℤ × ℤ → SiteColor)` showing both success and non-success of
`IsSuccessfulBox` (`ρ ≥ 1`), as well as membership and non-membership in `blockingBox`. -/
theorem exists_isSuccessfulBox_and_not {ρ : ℕ} (hρ : 1 ≤ ρ) :
    ∃ (ω₁ ω₂ : ℤ × ℤ → SiteColor) (z₁ z₂ : ℤ × ℤ),
      IsSuccessfulBox (ρ : ℝ) 1 2 3 ρ 0 0 (0, 0) ω₁ ∧
      ¬ IsSuccessfulBox (ρ : ℝ) 1 2 3 ρ 0 0 (0, 0) ω₂ ∧
      z₁ ∈ blockingBox (ρ : ℝ) 1 3 0 0 (0, 0) ∧ z₂ ∉ blockingBox (ρ : ℝ) 1 3 0 0 (0, 0) := by
  have hL : (0 : ℝ) < (ρ : ℝ) := (by exact_mod_cast hρ); have hm : (2 : ℝ) < 1 * 3 := by norm_num
  have hlam := zero_lt_one.trans (one_lt_compLambda zero_lt_one (by norm_num : 2 / 1 < (3 : ℝ)))
  have : (ρ : ℤ) ≤ layerBoxHeight (ρ : ℝ) 1 3 0 := by
    rw [layerBoxHeight_def, Nat.cast_zero, zero_div, Real.rpow_zero, div_one]
    exact_mod_cast Int.le_ceil (ρ : ℝ)
  have hy_le : boxYLo (ρ : ℝ) 1 3 0 0 + (ρ : ℤ) - 1 ≤ boxYHi (ρ : ℝ) 1 3 0 0 :=
    (by rw [boxYHi_def]; omega)
  refine ⟨fun _ ↦ .blue, fun _ ↦ .empty, (boxXLo (ρ : ℝ) 1 3 0 0, boxYLo (ρ : ℝ) 1 3 0 0),
    (boxXLo (ρ : ℝ) 1 3 0 0 - 1, 0), ?_, ?_, ?_, ?_⟩
  · rw [isSuccessfulBox_def]; exact ⟨boxYLo (ρ : ℝ) 1 3 0 0, by simp, by simpa using hy_le,
      fun y _ _ ↦ ⟨actXLo (ρ : ℝ) 1 3 0 0, by simp,
        by simpa using actXLo_le_actXHi hL (by norm_num : (1 : ℝ) < 2) hm 0 0, rfl⟩⟩
  · rw [isSuccessfulBox_def]; rintro ⟨y₀, _, _, h⟩; obtain ⟨_, _, _, hb⟩ := h y₀ le_rfl (by omega)
    exact absurd hb (by decide)
  · rw [mem_blockingBox_iff]; simp only [zero_add]; exact ⟨le_rfl, boxXLo_le_boxXHi hL hm 0 0,
      le_rfl, boxYLo_le_boxYHi hL hlam 0 0⟩
  · rw [mem_blockingBox_iff]; simp
end SuccessPredicates

end Papers.arxiv_2405_14723
