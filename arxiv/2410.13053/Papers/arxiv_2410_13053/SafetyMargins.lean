module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toghrul Karimov, "Verification of Linear
   Dynamical Systems via O-Minimality of the Real Numbers", arXiv:2410.13053,
   https://arxiv.org/abs/2410.13053. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_13053.EffectiveRotation
public import Papers.arxiv_2410_13053.ScalingLimitShape

import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Safety Margins, Claim `μ₂ = μ₃`, and Section 4 `L_or` Formulas

This module establishes the geometric and logical backbone for Section 4 (Proof of Theorem 1)
of Karimov (`arXiv:2410.13053`):

1. **Counterexamples**:
   * `mu3_literal_ne_mu2_counterexample`: refutes the literal expression on line 819 of `main.tex`
     (`mu3Literal`, which omitted `"does not"`), witnessed by `d = 1`, `M = C = D = 1`,
     `S = {0}`, `T = {1}` (`mu2 = 1`, `mu3Literal = ⊤`).
   * `thm_main_mu1_infinite_of_empty_target`: shows `T.Nonempty` is required for `μ₁ ∈ ℝ ∩ ℚ̄`
     in Theorem 1 (line 236), witnessed by `d = 1`, `M = 1`, `S = {0}`, `T = ∅` (`mu1 = ⊤`).
2. **Claim (`μ₂ = μ₃`, Section 4, lines 856–873)**: `claim_mu2_eq_mu3` proves `mu2 M S T =
   mu3 D S L` using Lemma 6 (`rotation_with_open_sets_subset`, `rotation_with_open_sets_ball`) and
   Lemma 8(c) (`limitShape_compact_disjoint`, `limitShape_open_eventually_nonempty`).
3. **Order and finiteness characterizations**: `mu1_eq_iInf_stepMargin`, `mu1_le_mu2`,
   `mu1_eq_top_iff`, `stepMargin_zero_eq_top_iff`, `mu3_eq_top_iff`, and antitonicity helpers.
4. **Computable `langOR` formulas**: `stepMarginFormula`, `mu3Formula`, `isEmptySetSentence`, and
   `intersectsRotPreimageFormula` for Theorem 1's decision and approximation algorithms.

## Main results

* `Papers.arxiv_2410_13053.mu3_literal_ne_mu2_counterexample`: counterexample to `mu3Literal`.
* `Papers.arxiv_2410_13053.thm_main_mu1_infinite_of_empty_target`: counterexample for `T = ∅`.
* `Papers.arxiv_2410_13053.claim_mu2_eq_mu3`: Claim `μ₂ = μ₃` (Section 4).
* `Papers.arxiv_2410_13053.mu1_eq_iInf_stepMargin`: `μ₁ = ⨅ n, ε_n`.
-/

namespace Papers.arxiv_2410_13053

open Filter FirstOrder FirstOrder.Language Set
open scoped Topology ENNReal Matrix

public section

/-! ### General `sSup` helper for antitone avoidance radii -/

private theorem antitone_sSup_spec {P : ℝ → Prop}
    (hanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → P b → P a) :
    let μ : ℝ≥0∞ := sSup { ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧ P r }
    (∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r < μ → P r) ∧
    (∀ r : ℝ, 0 ≤ r → μ < ENNReal.ofReal r → ¬ P r) := by
  intro μ
  constructor
  · intro r hr hlt
    rw [lt_sSup_iff] at hlt
    obtain ⟨_, ⟨r', hr', rfl, hPr'⟩, hrr'⟩ := hlt
    have hlt' : r < r' := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt hr (by
      by_contra hle; push Not at hle
      exact hrr'.not_ge (ENNReal.ofReal_le_ofReal hle)))).mp hrr'
    exact hanti hr hlt'.le hPr'
  · intro r hr hgt hPr
    have hle : ENNReal.ofReal r ≤ μ := le_sSup ⟨r, hr, rfl, hPr⟩
    exact hgt.not_ge hle

/-- Every nonnegative radius strictly below `stepMargin M S T n` is avoiding at step `n`. -/
theorem disjoint_of_lt_stepMargin {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {S T : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < stepMargin M S T n) :
    Disjoint (matImage (M ^ n) (Metric.thickening r S)) T := by
  have hanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      Disjoint (matImage (M ^ n) (Metric.thickening b S)) T →
      Disjoint (matImage (M ^ n) (Metric.thickening a S)) T := fun a b _ hab hd ↦
    hd.mono_left fun y hy ↦ by
      rw [mem_matImage] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, Metric.thickening_mono hab S hx, rfl⟩
  exact (antitone_sSup_spec hanti).1 r hr hlt

/-- Every nonnegative radius strictly above `stepMargin M S T n` is non-avoiding at step `n`. -/
theorem not_disjoint_of_stepMargin_lt {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    {S T : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (hgt : stepMargin M S T n < ENNReal.ofReal r) :
    ¬ Disjoint (matImage (M ^ n) (Metric.thickening r S)) T := by
  have hanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      Disjoint (matImage (M ^ n) (Metric.thickening b S)) T →
      Disjoint (matImage (M ^ n) (Metric.thickening a S)) T := fun a b _ hab hd ↦
    hd.mono_left fun y hy ↦ by
      rw [mem_matImage] at hy ⊢
      obtain ⟨x, hx, rfl⟩ := hy
      exact ⟨x, Metric.thickening_mono hab S hx, rfl⟩
  exact (antitone_sSup_spec hanti).2 r hr hgt

/-- Every nonnegative radius strictly below `mu3 D S L` satisfies `Disjoint (𝒟 · B(S, r)) L`. -/
theorem disjoint_of_lt_mu3 {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    {S L : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < mu3 D S L) :
    Disjoint (matSetImage (rotClosure D) (Metric.thickening r S)) L := by
  have hanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      Disjoint (matSetImage (rotClosure D) (Metric.thickening b S)) L →
      Disjoint (matSetImage (rotClosure D) (Metric.thickening a S)) L := fun a b _ hab hd ↦
    hd.mono_left fun y hy ↦ by
      rw [mem_matSetImage] at hy ⊢
      obtain ⟨A, hA, x, hx, rfl⟩ := hy
      exact ⟨A, hA, x, Metric.thickening_mono hab S hx, rfl⟩
  exact (antitone_sSup_spec hanti).1 r hr hlt

/-- Every nonnegative radius strictly above `mu3 D S L` meets `L`. -/
theorem not_disjoint_of_mu3_lt {d : ℕ} {D : Matrix (Fin d) (Fin d) ℝ}
    {S L : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} (hr : 0 ≤ r)
    (hgt : mu3 D S L < ENNReal.ofReal r) :
    ¬ Disjoint (matSetImage (rotClosure D) (Metric.thickening r S)) L := by
  have hanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b →
      Disjoint (matSetImage (rotClosure D) (Metric.thickening b S)) L →
      Disjoint (matSetImage (rotClosure D) (Metric.thickening a S)) L := fun a b _ hab hd ↦
    hd.mono_left fun y hy ↦ by
      rw [mem_matSetImage] at hy ⊢
      obtain ⟨A, hA, x, hx, rfl⟩ := hy
      exact ⟨A, hA, x, Metric.thickening_mono hab S hx, rfl⟩
  exact (antitone_sSup_spec hanti).2 r hr hgt

/-- `μ₁ = ⨅ n : ℕ, ε_n` (Section 4, line 893). -/
theorem mu1_eq_iInf_stepMargin {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (S T : Set (EuclideanSpace ℝ (Fin d))) :
    mu1 M S T = ⨅ n : ℕ, stepMargin M S T n := by
  apply le_antisymm
  · refine le_iInf fun n ↦ sSup_le ?_
    rintro ε ⟨r, hr, rfl, hall⟩
    exact le_sSup ⟨r, hr, rfl, hall n⟩
  · refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    obtain ⟨r, hr, hcr, hrlt⟩ : ∃ r : ℝ, 0 ≤ r ∧ c < ENNReal.ofReal r ∧
        ENNReal.ofReal r < ⨅ n : ℕ, stepMargin M S T n := by
      rcases eq_or_ne (⨅ n : ℕ, stepMargin M S T n) ⊤ with htop | hntop
      · refine ⟨c.toReal + 1, by positivity, ?_, by simp [htop]⟩
        have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal (c.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        rwa [ENNReal.ofReal_toReal hc_ne] at h1
      · have hlt_real : c.toReal < (⨅ n : ℕ, stepMargin M S T n).toReal :=
          (ENNReal.toReal_lt_toReal hc_ne hntop).mpr hc
        set r : ℝ := (c.toReal + (⨅ n : ℕ, stepMargin M S T n).toReal) / 2 with hr_def
        have hr_pos : 0 < r := by
          have : 0 ≤ c.toReal := ENNReal.toReal_nonneg
          linarith [hr_def]
        refine ⟨r, hr_pos.le, ?_, ?_⟩
        · have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal r :=
            (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr (by linarith [hr_def])
          rwa [ENNReal.ofReal_toReal hc_ne] at h1
        · have h2 : ENNReal.ofReal r < ENNReal.ofReal (⨅ n : ℕ, stepMargin M S T n).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith [hr_def])).mpr (by linarith [hr_def])
          rwa [ENNReal.ofReal_toReal hntop] at h2
    have hall : ∀ n : ℕ, Disjoint (matImage (M ^ n) (Metric.thickening r S)) T := fun n ↦
      disjoint_of_lt_stepMargin hr (lt_of_lt_of_le hrlt (iInf_le _ n))
    have hle : ENNReal.ofReal r ≤ mu1 M S T := le_sSup ⟨r, hr, rfl, hall⟩
    exact lt_of_lt_of_le hcr hle

/-- `μ₁ ≤ μ₂`. -/
theorem mu1_le_mu2 {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (S T : Set (EuclideanSpace ℝ (Fin d))) : mu1 M S T ≤ mu2 M S T := by
  refine sSup_le ?_
  rintro ε ⟨r, hr, rfl, hall⟩
  exact le_sSup ⟨r, hr, rfl, Filter.Eventually.of_forall hall⟩

/-- When `S` is nonempty, `stepMargin M S T 0 = ⊤ ↔ T = ∅`. -/
theorem stepMargin_zero_eq_top_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty) :
    stepMargin M S T 0 = ⊤ ↔ T = ∅ := by
  constructor
  · intro htop
    by_contra hne
    obtain ⟨t, ht⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨s, hs⟩ := hS
    let r : ℝ := dist t s + 1
    have hr : 0 ≤ r := by positivity
    have hdisj := disjoint_of_lt_stepMargin (M := M) (S := S) (T := T) (n := 0) hr (by
      rw [htop]; exact ENNReal.ofReal_lt_top)
    have ht_img : t ∈ matImage (M ^ 0) (Metric.thickening r S) := by
      rw [mem_matImage]
      refine ⟨t, Metric.mem_thickening_iff.mpr ⟨s, hs, by simp [r]⟩, ?_⟩
      simp [pow_zero]
    exact Set.disjoint_left.mp hdisj ht_img ht
  · intro hT
    subst hT
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    have hle : ENNReal.ofReal (c.toReal + 1) ≤ stepMargin M S ∅ 0 :=
      le_sSup ⟨c.toReal + 1, by positivity, rfl, Set.disjoint_empty _⟩
    have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal (c.toReal + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rw [ENNReal.ofReal_toReal hc_ne] at h1
    exact lt_of_lt_of_le h1 hle

/-- When `S` is nonempty, `mu1 M S T = ⊤ ↔ T = ∅`. -/
theorem mu1_eq_top_iff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty) :
    mu1 M S T = ⊤ ↔ T = ∅ := by
  constructor
  · intro htop
    rw [← stepMargin_zero_eq_top_iff M hS, eq_top_iff, ← htop, mu1_eq_iInf_stepMargin]
    exact iInf_le _ 0
  · intro hT
    subst hT
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    have hle : ENNReal.ofReal (c.toReal + 1) ≤ mu1 M S ∅ :=
      le_sSup ⟨c.toReal + 1, by positivity, rfl, fun _ ↦ Set.disjoint_empty _⟩
    have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal (c.toReal + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rw [ENNReal.ofReal_toReal hc_ne] at h1
    exact lt_of_lt_of_le h1 hle

/-- When `S` is nonempty, `mu3 D S L = ⊤ ↔ L = ∅`. -/
theorem mu3_eq_top_iff {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    {S L : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty) :
    mu3 D S L = ⊤ ↔ L = ∅ := by
  constructor
  · intro htop
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨s, hs⟩ := hS
    let r : ℝ := dist y s + 1
    have hr : 0 ≤ r := by positivity
    have hdisj := disjoint_of_lt_mu3 (D := D) (S := S) (L := L) hr (by
      rw [htop]; exact ENNReal.ofReal_lt_top)
    have hy_img : y ∈ matSetImage (rotClosure D) (Metric.thickening r S) := by
      rw [mem_matSetImage]
      refine ⟨1, by simpa using pow_mem_rotClosure D 0, y,
        Metric.mem_thickening_iff.mpr ⟨s, hs, by simp [r]⟩, ?_⟩
      ext i; simp
    exact Set.disjoint_left.mp hdisj hy_img hy
  · intro hL
    subst hL
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    have hle : ENNReal.ofReal (c.toReal + 1) ≤ mu3 D S ∅ :=
      le_sSup ⟨c.toReal + 1, by positivity, rfl, Set.disjoint_empty _⟩
    have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal (c.toReal + 1) :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    rw [ENNReal.ofReal_toReal hc_ne] at h1
    exact lt_of_lt_of_le h1 hle

/-! ### Claim `μ₂ = μ₃` (Section 4, lines 856–873) -/

/-- For `ε < r`, `closure (Metric.thickening ε S) ⊆ Metric.thickening r S`. -/
theorem closure_thickening_subset_thickening {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {ε r : ℝ} (hεr : ε < r) :
    closure (Metric.thickening ε S) ⊆ Metric.thickening r S := by
  intro y hy
  rw [Metric.mem_closure_iff] at hy
  obtain ⟨z, hz, hyz⟩ := hy ((r - ε) / 2) (by linarith)
  obtain ⟨s, hs, hzs⟩ := Metric.mem_thickening_iff.mp hz
  refine Metric.mem_thickening_iff.mpr ⟨s, hs, ?_⟩
  calc dist y s ≤ dist y z + dist z s := dist_triangle y z s
    _ < (r - ε) / 2 + ε := add_lt_add hyz hzs
    _ < r := by linarith

/-- Continuity of the matrix-vector action `(A, x) ↦ toEuclideanLin A x`. -/
theorem continuous_matAction (d : ℕ) :
    Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      Matrix.toEuclideanLin p.1 p.2) := by
  have h1 : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
      (p.1 *ᵥ p.2.ofLp : Fin d → ℝ)) := by
    rw [continuous_pi_iff]
    intro i
    simp only [Matrix.mulVec, dotProduct]
    have hterm : ∀ j : Fin d, Continuous (fun p : Matrix (Fin d) (Fin d) ℝ ×
        EuclideanSpace ℝ (Fin d) ↦ p.1 i j * p.2.ofLp j) := fun j ↦
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_fst)).mul
        ((continuous_apply j).comp
          ((EuclideanSpace.equiv (Fin d) ℝ).continuous.comp continuous_snd))
    have hsum : ∀ s : Finset (Fin d), Continuous (fun p : Matrix (Fin d) (Fin d) ℝ ×
        EuclideanSpace ℝ (Fin d) ↦ ∑ j ∈ s, p.1 i j * p.2.ofLp j) := fun s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        have heq : (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
            ∑ j ∈ insert a s, p.1 i j * p.2.ofLp j) =
            fun p ↦ p.1 i a * p.2.ofLp a + ∑ j ∈ s, p.1 i j * p.2.ofLp j :=
          funext fun p ↦ Finset.sum_insert ha
        rw [heq]
        exact (hterm a).add ih
    exact hsum Finset.univ
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp h1

/-- Compactness of `𝒟 · Cl(B(S, ε))` for a rotation matrix `D` and bounded `S`. -/
theorem isCompact_matSetImage_rotClosure_closure_thickening {d : ℕ}
    {D : Matrix (Fin d) (Fin d) ℝ} (hD : IsRotationMatrix D)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Bornology.IsBounded S) (ε : ℝ) :
    IsCompact (matSetImage (rotClosure D) (closure (Metric.thickening ε S))) := by
  have hcomp_cl : IsCompact (closure (Metric.thickening ε S)) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (hS.thickening).closure
  have himg : matSetImage (rotClosure D) (closure (Metric.thickening ε S)) =
      (fun p : Matrix (Fin d) (Fin d) ℝ × EuclideanSpace ℝ (Fin d) ↦
        Matrix.toEuclideanLin p.1 p.2) ''
        (rotClosure D ×ˢ closure (Metric.thickening ε S)) := by
    ext y
    simp only [mem_matSetImage, Set.mem_image, Set.mem_prod, Prod.exists]
    constructor
    · rintro ⟨A, hA, x, hx, rfl⟩; exact ⟨A, x, ⟨hA, hx⟩, rfl⟩
    · rintro ⟨A, x, ⟨hA, hx⟩, rfl⟩; exact ⟨A, hA, x, hx, rfl⟩
  rw [himg]
  exact ((rotClosure_isCompact hD).prod hcomp_cl).image (continuous_matAction d)

/-- **Section 4 Claim (`μ₂ = μ₃`)**: For any decomposition `(C, D)` of `M`, bounded `S`, and
Kuratowski limit shape `L` of `(C^{-n} · T)_{n ∈ ℕ}`, `mu2 M S T = mu3 D S L`. -/
theorem claim_mu2_eq_mu3 {d : ℕ} {M C D : Matrix (Fin d) (Fin d) ℝ}
    (hCD : IsDecomposition M C D) {S T L : Set (EuclideanSpace ℝ (Fin d))}
    (hS_bdd : Bornology.IsBounded S)
    (hL : IsLimitShape (fun n ↦ matPreimage (C ^ n) T) L) :
    mu2 M S T = mu3 D S L := by
  apply le_antisymm
  · -- `μ₂ ≤ μ₃`: if `r > μ₃`, then `D^n · B(S, r)` hits `C^{-n} · T` for infinitely many `n`.
    refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hev⟩
    by_contra hgt
    push Not at hgt
    have hnot_disj := not_disjoint_of_mu3_lt hr hgt
    rw [Set.not_disjoint_iff] at hnot_disj
    obtain ⟨y, hy_img, hyL⟩ := hnot_disj
    obtain ⟨ε', hε', hinf⟩ :=
      rotation_with_open_sets_ball hCD.2.1 Metric.isOpen_thickening hy_img
    obtain ⟨N₁, hN₁⟩ :=
      limitShape_open_eventually_nonempty hL Metric.isOpen_ball ⟨y, Metric.mem_ball_self hε', hyL⟩
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₂, hN₂⟩ := hev
    obtain ⟨n, hn_ball, hn_ge⟩ := hinf.exists_gt (max N₁ N₂)
    have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn_ge.le
    have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn_ge.le
    obtain ⟨w, hw_ball, hw_pre⟩ := hN₁ n hn1
    have hw_Dn : w ∈ matImage (D ^ n) (Metric.thickening r S) := hn_ball hw_ball
    have hdisj_D : Disjoint (matImage (D ^ n) (Metric.thickening r S)) (matPreimage (C ^ n) T) :=
      (disjoint_matImage_pow_iff hCD.2.2.1 hCD.2.2.2 _ T n).mp (hN₂ n hn2)
    exact Set.disjoint_left.mp hdisj_D hw_Dn hw_pre
  · -- `μ₃ ≤ μ₂`: every `0 ≤ ε < μ₃` is eventually avoided by `𝒟 · Cl(B(S, ε))`, hence by `M^n`.
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    obtain ⟨ε, r, hε, hεr, hcε, hrlt⟩ :
        ∃ ε r : ℝ, 0 ≤ ε ∧ ε < r ∧ c < ENNReal.ofReal ε ∧ ENNReal.ofReal r < mu3 D S L := by
      rcases eq_or_ne (mu3 D S L) ⊤ with htop | hntop
      · refine ⟨c.toReal + 1, c.toReal + 2, by positivity, by linarith, ?_, by simp [htop]⟩
        have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal (c.toReal + 1) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
        rwa [ENNReal.ofReal_toReal hc_ne] at h1
      · have hlt_real : c.toReal < (mu3 D S L).toReal :=
          (ENNReal.toReal_lt_toReal hc_ne hntop).mpr hc
        set ε : ℝ := (2 * c.toReal + (mu3 D S L).toReal) / 3 with hε_def
        set r : ℝ := (c.toReal + 2 * (mu3 D S L).toReal) / 3 with hr_def
        have hε_pos : 0 < ε := by
          have : 0 ≤ c.toReal := ENNReal.toReal_nonneg; linarith [hε_def]
        refine ⟨ε, r, hε_pos.le, by linarith [hε_def, hr_def], ?_, ?_⟩
        · have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal ε :=
            (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (by linarith [hε_def])
          rwa [ENNReal.ofReal_toReal hc_ne] at h1
        · have h2 : ENNReal.ofReal r < ENNReal.ofReal (mu3 D S L).toReal :=
            (ENNReal.ofReal_lt_ofReal_iff (by linarith [hr_def])).mpr (by linarith [hr_def])
          rwa [ENNReal.ofReal_toReal hntop] at h2
    have hdisj_r := disjoint_of_lt_mu3 (le_trans hε hεr.le) hrlt
    let X : Set (EuclideanSpace ℝ (Fin d)) :=
      matSetImage (rotClosure D) (closure (Metric.thickening ε S))
    have hX_comp : IsCompact X :=
      isCompact_matSetImage_rotClosure_closure_thickening hCD.2.1 hS_bdd ε
    have hX_sub : X ⊆ matSetImage (rotClosure D) (Metric.thickening r S) := by
      intro y hy
      rw [mem_matSetImage] at hy ⊢
      obtain ⟨A, hA, x, hx, rfl⟩ := hy
      exact ⟨A, hA, x, closure_thickening_subset_thickening hεr hx, rfl⟩
    have hX_disj : Disjoint L X := (hdisj_r.mono_left hX_sub).symm
    obtain ⟨N, hN⟩ := limitShape_compact_disjoint hL hX_comp hX_disj
    have hev : ∀ᶠ n : ℕ in Filter.atTop,
        Disjoint (matImage (M ^ n) (Metric.thickening ε S)) T := by
      rw [Filter.eventually_atTop]
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [disjoint_matImage_pow_iff hCD.2.2.1 hCD.2.2.2]
      have hDn_sub : matImage (D ^ n) (Metric.thickening ε S) ⊆ X := by
        intro y hy
        have h1 := rotation_with_open_sets_subset D (Metric.thickening ε S) n hy
        rw [mem_matSetImage] at h1 ⊢
        obtain ⟨A, hA, x, hx, rfl⟩ := h1
        exact ⟨A, hA, x, subset_closure hx, rfl⟩
      exact ((hN n hn).symm).mono_left hDn_sub
    have hle : ENNReal.ofReal ε ≤ mu2 M S T := le_sSup ⟨ε, hε, rfl, hev⟩
    exact lt_of_lt_of_le hcε hle

/-- For any `0 ≤ ε` with `ENNReal.ofReal ε < mu3 D S L` and bounded `S`, `𝒟 · B(S, ε)` is
eventually disjoint from `C^{-n} · T`. -/
theorem eventually_disjoint_rotClosure_thickening {d : ℕ} {C D : Matrix (Fin d) (Fin d) ℝ}
    (hD : IsRotationMatrix D) {S T L : Set (EuclideanSpace ℝ (Fin d))}
    (hS_bdd : Bornology.IsBounded S)
    (hL : IsLimitShape (fun n ↦ matPreimage (C ^ n) T) L)
    {ε : ℝ} (hε : 0 ≤ ε) (hlt : ENNReal.ofReal ε < mu3 D S L) :
    ∃ N : ℕ, ∀ n ≥ N,
      Disjoint (matSetImage (rotClosure D) (Metric.thickening ε S)) (matPreimage (C ^ n) T) := by
  obtain ⟨r, hεr, hrlt⟩ : ∃ r : ℝ, ε < r ∧ ENNReal.ofReal r < mu3 D S L := by
    rcases eq_or_ne (mu3 D S L) ⊤ with htop | hntop
    · exact ⟨ε + 1, by linarith, by simp [htop]⟩
    · have hlt_real : ε < (mu3 D S L).toReal := by
        have h1 : (ENNReal.ofReal ε).toReal < (mu3 D S L).toReal :=
          (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hntop).mpr hlt
        rwa [ENNReal.toReal_ofReal hε] at h1
      refine ⟨(ε + (mu3 D S L).toReal) / 2, by linarith, ?_⟩
      have h2 : ENNReal.ofReal ((ε + (mu3 D S L).toReal) / 2) <
          ENNReal.ofReal (mu3 D S L).toReal :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      rwa [ENNReal.ofReal_toReal hntop] at h2
  have hdisj_r := disjoint_of_lt_mu3 (le_trans hε hεr.le) hrlt
  let X : Set (EuclideanSpace ℝ (Fin d)) :=
    matSetImage (rotClosure D) (closure (Metric.thickening ε S))
  have hX_comp : IsCompact X :=
    isCompact_matSetImage_rotClosure_closure_thickening hD hS_bdd ε
  have hX_sub : X ⊆ matSetImage (rotClosure D) (Metric.thickening r S) := by
    intro y hy
    rw [mem_matSetImage] at hy ⊢
    obtain ⟨A, hA, x, hx, rfl⟩ := hy
    exact ⟨A, hA, x, closure_thickening_subset_thickening hεr hx, rfl⟩
  obtain ⟨N, hN⟩ := limitShape_compact_disjoint hL hX_comp (hdisj_r.mono_left hX_sub).symm
  refine ⟨N, fun n hn ↦ ((hN n hn).symm).mono_left ?_⟩
  intro y hy
  rw [mem_matSetImage] at hy ⊢
  obtain ⟨A, hA, x, hx, rfl⟩ := hy
  exact ⟨A, hA, x, subset_closure hx, rfl⟩

/-! ### Counterexamples for Section 4 line 819 (`mu3Literal`) and Theorem 1 (`T = ∅`) -/

/-- **Counterexample to `main.tex:819` (`mu3Literal`)**: For `d = 1`, `M = C = D = 1`,
`S = {0}`, `T = {1}`, `(C, D)` is a decomposition of `M`, `L = {1}` is the limit shape of
`(C^{-n} · T)`, `μ₂ = 1`, yet `mu3Literal D S L = ⊤ ≠ 1`. -/
theorem mu3_literal_ne_mu2_counterexample :
    ∃ (d : ℕ) (M C D : Matrix (Fin d) (Fin d) ℝ) (S T : Set (EuclideanSpace ℝ (Fin d))),
      IsDecomposition M C D ∧ IsRealAlgMatrix M ∧ IsRealAlgMatrix C ∧ IsRealAlgMatrix D ∧
      S.Nonempty ∧ Bornology.IsBounded S ∧
      IsSemialgebraicZero S ∧ IsSemialgebraicZero T ∧
      IsLimitShape (fun n ↦ matPreimage (C ^ n) T)
        (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) ∧
      mu2 M S T ≠ mu3Literal D S (kuratowskiLimsup (fun n ↦ matPreimage (C ^ n) T)) := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
  let t₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {s₀}
  let T : Set (EuclideanSpace ℝ (Fin 1)) := {t₁}
  have hspec1 : ∀ μ ∈ spectrum ℂ (M.map Complex.ofReal), μ = 1 := by
    intro μ hμ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hμ
    have hdet : (algebraMap ℂ (Matrix (Fin 1) (Fin 1) ℂ) μ - M.map Complex.ofReal).det =
        μ - 1 := by
      simp [M, Algebra.algebraMap_eq_smul_one]
    rw [hdet] at hμ
    exact sub_eq_zero.mp hμ
  have hsc : IsScalingMatrix M := fun μ hμ ↦ by rw [hspec1 μ hμ]; simp
  have hrot : IsRotationMatrix M := by
    refine ⟨?_, fun μ hμ ↦ by rw [hspec1 μ hμ]; simp⟩
    rw [Matrix.isComplexificationDiagonalizable_iff]
    refine ⟨1, fun _ ↦ (1 : ℂ), ?_⟩
    ext i j; fin_cases i; fin_cases j; simp [M]
  have hCD : IsDecomposition M M M := ⟨hsc, hrot, by simp [M], by simp [M]⟩
  have hS_semi : IsSemialgebraicZero S := by
    refine ⟨orEq (orFreeVar 0) orZero, fun x ↦ ?_⟩
    simp only [realizeOR_orEq, realizeTermOR_orFreeVar, realizeTermOR_orZero, S,
      Set.mem_singleton_iff]
    constructor
    · intro h0; ext i; fin_cases i; exact h0
    · intro hx; rw [hx]
  have hT_semi : IsSemialgebraicZero T := by
    refine ⟨orEq (orFreeVar 0) orOne, fun x ↦ ?_⟩
    simp only [realizeOR_orEq, realizeTermOR_orFreeVar, realizeTermOR_orOne, T,
      Set.mem_singleton_iff]
    constructor
    · intro h1; ext i; fin_cases i; exact h1
    · intro hx; rw [hx]
  have hpre : ∀ n : ℕ, matPreimage (M ^ n) T = T := fun n ↦ by
    ext x
    simp only [mem_matPreimage, M, one_pow]
    have h1 : Matrix.toEuclideanLin (1 : Matrix (Fin 1) (Fin 1) ℝ) x = x := by
      ext i; simp
    rw [h1]
  have hlim_eq : kuratowskiLimsup (fun n ↦ matPreimage (M ^ n) T) = T := by
    ext x
    rw [mem_kuratowskiLimsup_iff]
    simp only [hpre, T, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · intro h
      by_contra hne
      obtain ⟨_, _, hlt⟩ := h (dist x t₁) (dist_pos.mpr hne) 0
      exact lt_irrefl _ hlt
    · rintro rfl ε hε N
      exact ⟨N, le_rfl, by simpa using hε⟩
  have hL : IsLimitShape (fun n ↦ matPreimage (M ^ n) T)
      (kuratowskiLimsup (fun n ↦ matPreimage (M ^ n) T)) := by
    refine ⟨?_, rfl⟩
    ext x
    rw [hlim_eq]
    change x ∈ T ↔ Filter.Tendsto (fun n ↦ Metric.infEDist x (matPreimage (M ^ n) T))
      Filter.atTop (𝓝 0)
    rw [tendsto_infEDist_zero_iff]
    simp only [hpre, T, Set.mem_singleton_iff, exists_eq_left]
    constructor
    · rintro rfl ε hε; exact ⟨0, fun _ _ ↦ by simpa using hε⟩
    · intro h
      by_contra hne
      obtain ⟨N, hN⟩ := h (dist x t₁) (dist_pos.mpr hne)
      exact lt_irrefl _ (hN N le_rfl)
  have hmu2_le : mu2 M S T ≤ ENNReal.ofReal 2 := by
    refine sSup_le ?_
    rintro _ ⟨r, hr, rfl, hev⟩
    by_contra hgt
    push Not at hgt
    have hr2 : (2 : ℝ) < r := (ENNReal.ofReal_lt_ofReal_iff (by
      by_contra hle; push Not at hle
      exact hgt.not_ge (ENNReal.ofReal_le_ofReal (by linarith)))).mp hgt
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    have ht_in : t₁ ∈ matImage (M ^ N) (Metric.thickening r S) := by
      rw [mem_matImage]
      refine ⟨t₁, Metric.mem_thickening_iff.mpr ⟨s₀, Set.mem_singleton _, ?_⟩, ?_⟩
      · have hd : dist t₁ s₀ = 1 := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [t₁, s₀]
        linarith
      · ext i; simp [M, one_pow]
    exact Set.disjoint_left.mp (hN N le_rfl) ht_in (Set.mem_singleton _)
  have hlit_top : mu3Literal M S T = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun c hc ↦ ?_
    have hc_ne : c ≠ ⊤ := ne_top_of_lt hc
    let r : ℝ := max 2 (c.toReal + 1)
    have hr : 0 ≤ r := le_trans (by norm_num) (le_max_left _ _)
    have hmem : (matSetImage (rotClosure M) (Metric.thickening r S) ∩ T).Nonempty := by
      refine ⟨t₁, ?_, Set.mem_singleton _⟩
      rw [mem_matSetImage]
      refine ⟨1, by simpa [M] using pow_mem_rotClosure M 0, t₁,
        Metric.mem_thickening_iff.mpr ⟨s₀, Set.mem_singleton _, ?_⟩, ?_⟩
      · have hd : dist t₁ s₀ = 1 := by
          rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [t₁, s₀]
        have : (2 : ℝ) ≤ r := le_max_left _ _
        linarith
      · ext i; simp
    have hle : ENNReal.ofReal r ≤ mu3Literal M S T := le_sSup ⟨r, hr, rfl, hmem⟩
    have h1 : ENNReal.ofReal c.toReal < ENNReal.ofReal r :=
      (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).mpr
        (lt_of_lt_of_le (by linarith) (le_max_right _ _))
    rw [ENNReal.ofReal_toReal hc_ne] at h1
    exact lt_of_lt_of_le h1 hle
  have hM_alg : IsRealAlgMatrix M := fun i j ↦ by
    fin_cases i; fin_cases j
    change IsAlgebraic ℚ (1 : ℝ)
    exact isAlgebraic_one
  refine ⟨1, M, M, M, S, T, hCD, hM_alg, hM_alg, hM_alg, ⟨s₀, Set.mem_singleton _⟩,
    Bornology.isBounded_singleton, hS_semi, hT_semi, hL, ?_⟩
  rw [hlim_eq, hlit_top]
  intro heq
  rw [heq] at hmu2_le
  exact (ENNReal.ofReal_lt_top (r := 2)).not_ge hmu2_le

/-- **Counterexample to `main.tex:236` (`μ₁ ∈ ℝ ∩ ℚ̄` without `T.Nonempty`)**: For `d = 1`,
`M = 1`, `S = {0}`, `T = ∅`, all hypotheses of Theorem 1 hold, yet `mu1 M S T = ⊤`. -/
theorem thm_main_mu1_infinite_of_empty_target :
    ∃ (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) (S T : Set (EuclideanSpace ℝ (Fin d))),
      IsRealAlgMatrix M ∧ S.Nonempty ∧ Bornology.IsBounded S ∧
      IsSemialgebraicZero S ∧ IsSemialgebraicZero T ∧ mu1 M S T = ⊤ := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let s₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 0)
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {s₀}
  refine ⟨1, M, S, ∅, fun i j ↦ ?_, ⟨s₀, Set.mem_singleton _⟩, Bornology.isBounded_singleton,
    ⟨orEq (orFreeVar 0) orZero, fun x ↦ ?_⟩, ⟨orBot, fun x ↦ by simp⟩,
    (mu1_eq_top_iff M ⟨s₀, Set.mem_singleton _⟩).mpr rfl⟩
  · fin_cases i; fin_cases j
    change IsAlgebraic ℚ (1 : ℝ)
    exact isAlgebraic_one
  · simp only [realizeOR_orEq, realizeTermOR_orFreeVar, realizeTermOR_orZero, S,
      Set.mem_singleton_iff]
    constructor
    · intro h0; ext i; fin_cases i; exact h0
    · intro hx; rw [hx]

/-! ### Computable `langOR` formulas for Section 4 -/

/-- Computable `langOR` sentence testing whether the set represented by `φ` is empty. -/
def isEmptySetSentence {d : ℕ} (φ : langOR.Formula (Fin d)) : langOR.Sentence :=
  formula0ToSentence (orNot (orExistsMany d φ))

/-- `isEmptySetSentence φ` holds iff the set represented by `φ` is empty. -/
theorem realizeORSentence_isEmptySetSentence {d : ℕ} {φ : langOR.Formula (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : RepresentsSet φ S) :
    RealizeORSentence (isEmptySetSentence φ) ↔ S = ∅ := by
  simp only [isEmptySetSentence, realizeORSentence_formula0ToSentence, realizeOR_orNot,
    realizeOR_orExistsMany]
  have hadd : ∀ w : Fin d → ℝ,
      Fin.addCases (m := d) (n := 0) (motive := fun _ ↦ ℝ) w Fin.elim0 = w := fun w ↦ by
    ext i
    change Fin.addCases (motive := fun _ ↦ ℝ) w Fin.elim0 (Fin.castAdd 0 i) = w i
    exact Fin.addCases_left (m := d) (n := 0) (motive := fun _ ↦ ℝ) i
  simp only [hadd]
  constructor
  · intro hnot
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hnot ⟨x.ofLp, (hS x).mpr hx⟩
  · rintro rfl ⟨w, hw⟩
    exact (hS (WithLp.toLp 2 w)).mp hw

/-- `langOR` formula on `Fin (d + 1)` encoding `x ∈ Metric.thickening r S` (with `r = v 0`). -/
def thickeningFormula {d : ℕ} (φS : langOR.Formula (Fin d)) : langOR.Formula (Fin (d + 1)) :=
  let N := d + (d + 1)
  let sVar : Fin d → langOR.Term (Fin N ⊕ Fin 0) := fun i ↦ orFreeVar ⟨i.val, by omega⟩
  let rVar : langOR.Term (Fin N ⊕ Fin 0) := orFreeVar ⟨d, by omega⟩
  let xVar : Fin d → langOR.Term (Fin N ⊕ Fin 0) := fun i ↦ orFreeVar ⟨d + 1 + i.val, by omega⟩
  let embS : Fin d → Fin N := fun i ↦ ⟨i.val, by omega⟩
  let sqDist := orFinSumTerm d fun i ↦ orPow (orSub (xVar i) (sVar i)) 2
  orExistsMany d (orAnd (orLt orZero rVar)
    (orAnd (orRelabel embS φS) (orLt sqDist (orPow rVar 2))))

/-- Realization of `thickeningFormula φS` on `Fin.cons r x.ofLp`. -/
theorem realizeOR_thickeningFormula {d : ℕ} {φS : langOR.Formula (Fin d)}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : RepresentsSet φS S)
    (r : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    RealizeOR (thickeningFormula φS) (Fin.cons r x.ofLp) ↔ x ∈ Metric.thickening r S := by
  simp only [thickeningFormula, realizeOR_orExistsMany, realizeOR_orAnd, realizeOR_orLt,
    realizeTermOR_orZero, realizeTermOR_orFreeVar, realizeOR_orRelabel,
    realizeTermOR_orFinSumTerm, realizeTermOR_orPow, realizeTermOR_orSub]
  have hleft : ∀ (w : Fin d → ℝ) (i : Fin d),
      Fin.addCases (m := d) (n := d + 1) (motive := fun _ ↦ ℝ) w (Fin.cons r x.ofLp)
        ⟨i.val, by omega⟩ = w i := fun w i ↦ by
    have hidx : (⟨i.val, by omega⟩ : Fin (d + (d + 1))) = Fin.castAdd (d + 1) i := rfl
    rw [hidx, Fin.addCases_left]
  have hr : ∀ (w : Fin d → ℝ),
      Fin.addCases (m := d) (n := d + 1) (motive := fun _ ↦ ℝ) w (Fin.cons r x.ofLp)
        ⟨d, by omega⟩ = r := fun w ↦ by
    have hidx : (⟨d, by omega⟩ : Fin (d + (d + 1))) = Fin.natAdd d (0 : Fin (d + 1)) := by
      apply Fin.ext; dsimp
    rw [hidx, Fin.addCases_right, Fin.cons_zero]
  have hx : ∀ (w : Fin d → ℝ) (i : Fin d),
      Fin.addCases (m := d) (n := d + 1) (motive := fun _ ↦ ℝ) w (Fin.cons r x.ofLp)
        ⟨d + 1 + i.val, by omega⟩ = x.ofLp i := fun w i ↦ by
    have hidx : (⟨d + 1 + i.val, by omega⟩ : Fin (d + (d + 1))) =
        Fin.natAdd d (i.succ) := by apply Fin.ext; dsimp; omega
    rw [hidx, Fin.addCases_right, Fin.cons_succ]
  have hcomp : ∀ w : Fin d → ℝ,
      (Fin.addCases (m := d) (n := d + 1) (motive := fun _ ↦ ℝ) w (Fin.cons r x.ofLp) ∘
        fun i : Fin d ↦ (⟨i.val, by omega⟩ : Fin (d + (d + 1)))) = w := fun w ↦ by
    ext i; exact hleft w i
  simp only [hleft, hr, hx, hcomp]
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨w, hr0, hwS, hsq⟩
    refine ⟨WithLp.toLp 2 w, (hS _).mp hwS, ?_⟩
    have heucl : dist x (WithLp.toLp 2 w) ^ 2 = ∑ i : Fin d, (x.ofLp i - w i) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    have hnn : 0 ≤ dist x (WithLp.toLp 2 w) := dist_nonneg
    nlinarith
  · rintro ⟨s, hsS, hdist⟩
    have hr0 : 0 < r := lt_of_le_of_lt dist_nonneg hdist
    refine ⟨s.ofLp, hr0, (hS s).mpr hsS, ?_⟩
    have heucl : ∑ i : Fin d, (x.ofLp i - s.ofLp i) ^ 2 = dist x s ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
    have hnn : 0 ≤ dist x s := dist_nonneg
    nlinarith

/-- `langOR` formula on `Fin 1` asserting `Disjoint (matImage (M ^ n) (Metric.thickening r S)) T`.
-/
def stepAvoidFormula {d : ℕ} (φM : Fin d → Fin d → langOR.Formula (Fin 1))
    (φS φT : langOR.Formula (Fin d)) (n : ℕ) : langOR.Formula (Fin 1) :=
  -- Existential witness of intersection `∃ M, x, y, M ∈ φM ∧ x ∈ B(S, r) ∧ y = M^n x ∧ y ∈ T`.
  let K := d * d + d + d
  let N := K + 1
  let Mmat := orMatVar (n := N) d 0 (by omega)
  let xVec := orVecVar (n := N) d (d * d) (by omega)
  let yVec := orVecVar (n := N) d (d * d + d) (by omega)
  let embM : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let embTh : Fin (d + 1) → Fin N := fun i ↦
    if i.val = 0 then ⟨K, by omega⟩ else ⟨d * d + (i.val - 1), by omega⟩
  let embT : Fin d → Fin N := fun i ↦ ⟨d * d + d + i.val, by omega⟩
  orNot (orExistsMany K (orAnd (orRelabel embM (bundleMatrixFormula φM))
    (orAnd (orRelabel embTh (thickeningFormula φS))
      (orAnd (orVecEq yVec (orMatMulVec (orMatPow Mmat n) xVec)) (orRelabel embT φT)))))

private theorem realizeMatTerm_packMatPrefix {d M : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (w : Fin (d * d + d + d) → ℝ) (v : Fin M → ℝ)
    (hw : ∀ k : Fin (d * d), w ⟨k.val, by omega⟩ = flattenMatrix A k) :
    realizeMatTerm (orMatVar (n := (d * d + d + d) + M) d 0 (by omega))
      (Fin.addCases w v) = A := by
  ext a b
  rw [realizeMatTerm_orMatVar]
  have hlt := (finProdFinEquiv (a, b)).isLt
  have hidx : (⟨0 + (finProdFinEquiv (a, b)).val, by omega⟩ : Fin ((d * d + d + d) + M)) =
      Fin.castAdd M ⟨(finProdFinEquiv (a, b)).val, by omega⟩ := by
    apply Fin.ext; dsimp; omega
  rw [hidx, Fin.addCases_left, hw (finProdFinEquiv (a, b)), flattenMatrix_finProdFinEquiv]

private theorem realizeVecTerm_packVecPrefix {d M off : ℕ} (hoff : off + d ≤ d * d + d + d)
    (u : Fin d → ℝ) (w : Fin (d * d + d + d) → ℝ) (v : Fin M → ℝ)
    (hw : ∀ i : Fin d, w ⟨off + i.val, by omega⟩ = u i) :
    realizeVecTerm (orVecVar (n := (d * d + d + d) + M) d off (by omega))
      (Fin.addCases w v) = u := by
  ext i
  rw [realizeVecTerm_orVecVar]
  have hidx : (⟨off + i.val, by omega⟩ : Fin ((d * d + d + d) + M)) =
      Fin.castAdd M ⟨off + i.val, by omega⟩ := rfl
  rw [hidx, Fin.addCases_left, hw i]

/-- Realization of `stepAvoidFormula`. -/
theorem realizeOR_stepAvoidFormula {d : ℕ} {φM : Fin d → Fin d → langOR.Formula (Fin 1)}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : RepresentsMatrix φM M)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : RepresentsSet φS S)
    {φT : langOR.Formula (Fin d)} {T : Set (EuclideanSpace ℝ (Fin d))} (hT : RepresentsSet φT T)
    (n : ℕ) (v : Fin 1 → ℝ) :
    RealizeOR (stepAvoidFormula φM φS φT n) v ↔
      Disjoint (matImage (M ^ n) (Metric.thickening (v 0) S)) T := by
  set K := d * d + d + d
  set N := K + 1
  simp only [stepAvoidFormula, realizeOR_orNot, realizeOR_orExistsMany, realizeOR_orAnd,
    realizeOR_orRelabel, realizeOR_bundleMatrixFormula hM, realizeOR_orVecEq,
    realizeVecTerm_orMatMulVec, realizeMatTerm_orMatPow]
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  refine not_congr ?_
  constructor
  · rintro ⟨w, hMw_flat, hx_th, hy_eq, hyT⟩
    have hMw : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) (Fin.addCases w v) = M := by
      ext a b
      rw [realizeMatTerm_orMatVar]
      have := congrFun hMw_flat (finProdFinEquiv (a, b))
      rw [Function.comp_apply, flattenMatrix_finProdFinEquiv] at this
      simpa using this
    let x : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d) (by omega)) (Fin.addCases w v))
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega)) (Fin.addCases w v))
    have hth_arg : (Fin.addCases w v ∘ fun i : Fin (d + 1) ↦
        if i.val = 0 then (⟨K, by omega⟩ : Fin N) else ⟨d * d + (i.val - 1), by omega⟩) =
        Fin.cons (v 0) x.ofLp := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
        have hidx : (⟨K, by omega⟩ : Fin N) = Fin.natAdd K (0 : Fin 1) := rfl
        rw [hidx, Fin.addCases_right]
      · simp only [Function.comp_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel, Fin.cons_succ]
        change _ = realizeVecTerm (orVecVar (n := N) d (d * d) (by omega)) (Fin.addCases w v) j
        rw [realizeVecTerm_orVecVar]
    rw [hth_arg, realizeOR_thickeningFormula hS] at hx_th
    have hT_arg : (Fin.addCases w v ∘ fun i : Fin d ↦ (⟨d * d + d + i.val, by omega⟩ : Fin N)) =
        y.ofLp := by
      ext i
      change _ = realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega)) (Fin.addCases w v) i
      rw [realizeVecTerm_orVecVar]
      rfl
    rw [hT_arg] at hyT
    have hy_memT : y ∈ T := (hT y).mp hyT
    rw [hMw] at hy_eq
    have hy_img : y ∈ matImage (M ^ n) (Metric.thickening (v 0) S) := by
      rw [mem_matImage]
      refine ⟨x, hx_th, ?_⟩
      ext i; exact (congrFun hy_eq i).symm
    exact ⟨y, hy_img, hy_memT⟩
  · rintro ⟨y, hy_img, hyT⟩
    rw [mem_matImage] at hy_img
    obtain ⟨x, hx_th, hy_eq⟩ := hy_img
    let w : Fin K → ℝ := fun idx ↦
      if h1 : idx.val < d * d then flattenMatrix M ⟨idx.val, h1⟩
      else if h2 : idx.val < d * d + d then x.ofLp ⟨idx.val - d * d, by omega⟩
      else y.ofLp ⟨idx.val - (d * d + d), by omega⟩
    have hleft : ∀ (t : ℕ) (ht : t < K), Fin.addCases w v ⟨t, by omega⟩ = w ⟨t, ht⟩ :=
      fun t ht ↦ by
        have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd 1 ⟨t, ht⟩ := rfl
        rw [hidx, Fin.addCases_left]
    have hwM : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) (Fin.addCases w v) = M :=
      realizeMatTerm_packMatPrefix M w v fun k ↦ by simp only [w, k.isLt, ↓reduceDIte]
    have hwX : realizeVecTerm (orVecVar (n := N) d (d * d) (by omega)) (Fin.addCases w v) =
        x.ofLp :=
      realizeVecTerm_packVecPrefix (by omega) x.ofLp w v fun i ↦ by
        have h1 : ¬(d * d + i.val < d * d) := by omega
        have h2 : d * d + i.val < d * d + d := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hwY : realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega)) (Fin.addCases w v) =
        y.ofLp :=
      realizeVecTerm_packVecPrefix (by omega) y.ofLp w v fun i ↦ by
        have h1 : ¬(d * d + d + i.val < d * d) := by omega
        have h2 : ¬(d * d + d + i.val < d * d + d) := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · ext k
      rw [Function.comp_apply, hleft _ (by omega)]
      simp only [w, k.isLt, ↓reduceDIte]
    · have hth_arg : (Fin.addCases w v ∘ fun i : Fin (d + 1) ↦
          if i.val = 0 then (⟨K, by omega⟩ : Fin N) else ⟨d * d + (i.val - 1), by omega⟩) =
          Fin.cons (v 0) x.ofLp := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
          have hidx : (⟨K, by omega⟩ : Fin N) = Fin.natAdd K (0 : Fin 1) := rfl
          rw [hidx, Fin.addCases_right]
        · simp only [Function.comp_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Nat.add_sub_cancel, Fin.cons_succ]
          have := congrFun hwX j
          rw [realizeVecTerm_orVecVar] at this
          exact this
      rw [hth_arg, realizeOR_thickeningFormula hS]
      exact hx_th
    · rw [hwM, hwX, hwY, ← hy_eq]; rfl
    · have hT_arg : (Fin.addCases w v ∘ fun i : Fin d ↦ (⟨d * d + d + i.val, by omega⟩ : Fin N)) =
          y.ofLp := by
        ext i
        have := congrFun hwY i
        rw [realizeVecTerm_orVecVar] at this
        exact this
      rw [hT_arg]
      exact (hT y).mpr hyT

/-- `langOR` formula on `Fin 1` asserting `Disjoint (matSetImage 𝒟 (Metric.thickening r S)) L`. -/
def rotClosureAvoidFormula {d : ℕ} (φ𝒟 : langOR.Formula (Fin (d * d)))
    (φS φL : langOR.Formula (Fin d)) : langOR.Formula (Fin 1) :=
  let K := d * d + d + d
  let N := K + 1
  let Amat := orMatVar (n := N) d 0 (by omega)
  let xVec := orVecVar (n := N) d (d * d) (by omega)
  let yVec := orVecVar (n := N) d (d * d + d) (by omega)
  let embA : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let embTh : Fin (d + 1) → Fin N := fun i ↦
    if i.val = 0 then ⟨K, by omega⟩ else ⟨d * d + (i.val - 1), by omega⟩
  let embL : Fin d → Fin N := fun i ↦ ⟨d * d + d + i.val, by omega⟩
  orNot (orExistsMany K (orAnd (orRelabel embA φ𝒟)
    (orAnd (orRelabel embTh (thickeningFormula φS))
      (orAnd (orVecEq yVec (orMatMulVec Amat xVec)) (orRelabel embL φL)))))

/-- Realization of `rotClosureAvoidFormula`. -/
theorem realizeOR_rotClosureAvoidFormula {d : ℕ} {φ𝒟 : langOR.Formula (Fin (d * d))}
    {𝒟 : Set (Matrix (Fin d) (Fin d) ℝ)} (h𝒟 : RepresentsMatrixSet φ𝒟 𝒟)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : RepresentsSet φS S)
    {φL : langOR.Formula (Fin d)} {L : Set (EuclideanSpace ℝ (Fin d))} (hL : RepresentsSet φL L)
    (v : Fin 1 → ℝ) :
    RealizeOR (rotClosureAvoidFormula φ𝒟 φS φL) v ↔
      Disjoint (matSetImage 𝒟 (Metric.thickening (v 0) S)) L := by
  set K := d * d + d + d
  set N := K + 1
  simp only [rotClosureAvoidFormula, realizeOR_orNot, realizeOR_orExistsMany, realizeOR_orAnd,
    realizeOR_orRelabel, realizeOR_orVecEq, realizeVecTerm_orMatMulVec]
  rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
  refine not_congr ?_
  constructor
  · rintro ⟨w, hAw, hx_th, hy_eq, hyL⟩
    let A : Matrix (Fin d) (Fin d) ℝ :=
      realizeMatTerm (orMatVar (n := N) d 0 (by omega)) (Fin.addCases w v)
    have hA_flat : (Fin.addCases w v ∘ fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) =
        flattenMatrix A := by
      ext k
      simp only [Function.comp_apply, flattenMatrix_apply, A]
      rw [realizeMatTerm_orMatVar]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.zero_add, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hA_flat] at hAw
    have hA_mem : A ∈ 𝒟 := (h𝒟 A).mp hAw
    let x : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d) (by omega)) (Fin.addCases w v))
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega)) (Fin.addCases w v))
    have hth_arg : (Fin.addCases w v ∘ fun i : Fin (d + 1) ↦
        if i.val = 0 then (⟨K, by omega⟩ : Fin N) else ⟨d * d + (i.val - 1), by omega⟩) =
        Fin.cons (v 0) x.ofLp := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
        have hidx : (⟨K, by omega⟩ : Fin N) = Fin.natAdd K (0 : Fin 1) := rfl
        rw [hidx, Fin.addCases_right]
      · simp only [Function.comp_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel, Fin.cons_succ]
        change _ = realizeVecTerm (orVecVar (n := N) d (d * d) (by omega)) (Fin.addCases w v) j
        rw [realizeVecTerm_orVecVar]
    rw [hth_arg, realizeOR_thickeningFormula hS] at hx_th
    have hL_arg : (Fin.addCases w v ∘ fun i : Fin d ↦ (⟨d * d + d + i.val, by omega⟩ : Fin N)) =
        y.ofLp := by
      ext i
      change _ = realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega)) (Fin.addCases w v) i
      rw [realizeVecTerm_orVecVar]
      rfl
    rw [hL_arg] at hyL
    refine ⟨y, mem_matSetImage.mpr ⟨A, hA_mem, x, hx_th, ?_⟩, (hL y).mp hyL⟩
    ext i; exact (congrFun hy_eq i).symm
  · rintro ⟨y, hy_img, hyL⟩
    rw [mem_matSetImage] at hy_img
    obtain ⟨A, hA_mem, x, hx_th, hy_eq⟩ := hy_img
    let w : Fin K → ℝ := fun idx ↦
      if h1 : idx.val < d * d then flattenMatrix A ⟨idx.val, h1⟩
      else if h2 : idx.val < d * d + d then x.ofLp ⟨idx.val - d * d, by omega⟩
      else y.ofLp ⟨idx.val - (d * d + d), by omega⟩
    have hleft : ∀ (t : ℕ) (ht : t < K), Fin.addCases w v ⟨t, by omega⟩ = w ⟨t, ht⟩ :=
      fun t ht ↦ by
        have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd 1 ⟨t, ht⟩ := rfl
        rw [hidx, Fin.addCases_left]
    have hwA : realizeMatTerm (orMatVar (n := N) d 0 (by omega)) (Fin.addCases w v) = A :=
      realizeMatTerm_packMatPrefix A w v fun k ↦ by simp only [w, k.isLt, ↓reduceDIte]
    have hwX : realizeVecTerm (orVecVar (n := N) d (d * d) (by omega)) (Fin.addCases w v) =
        x.ofLp :=
      realizeVecTerm_packVecPrefix (by omega) x.ofLp w v fun i ↦ by
        have h1 : ¬(d * d + i.val < d * d) := by omega
        have h2 : d * d + i.val < d * d + d := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hwY : realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega)) (Fin.addCases w v) =
        y.ofLp :=
      realizeVecTerm_packVecPrefix (by omega) y.ofLp w v fun i ↦ by
        have h1 : ¬(d * d + d + i.val < d * d) := by omega
        have h2 : ¬(d * d + d + i.val < d * d + d) := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · have hA_flat : (Fin.addCases w v ∘ fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) =
          flattenMatrix A := by
        ext k; rw [Function.comp_apply, hleft _ (by omega)]; simp only [w, k.isLt, ↓reduceDIte]
      rw [hA_flat]
      exact (h𝒟 A).mpr hA_mem
    · have hth_arg : (Fin.addCases w v ∘ fun i : Fin (d + 1) ↦
          if i.val = 0 then (⟨K, by omega⟩ : Fin N) else ⟨d * d + (i.val - 1), by omega⟩) =
          Fin.cons (v 0) x.ofLp := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
          have hidx : (⟨K, by omega⟩ : Fin N) = Fin.natAdd K (0 : Fin 1) := rfl
          rw [hidx, Fin.addCases_right]
        · simp only [Function.comp_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Nat.add_sub_cancel, Fin.cons_succ]
          have := congrFun hwX j
          rw [realizeVecTerm_orVecVar] at this
          exact this
      rw [hth_arg, realizeOR_thickeningFormula hS]
      exact hx_th
    · rw [hwA, hwX, hwY, ← hy_eq]; rfl
    · have hL_arg : (Fin.addCases w v ∘ fun i : Fin d ↦ (⟨d * d + d + i.val, by omega⟩ : Fin N)) =
          y.ofLp := by
        ext i
        have := congrFun hwY i
        rw [realizeVecTerm_orVecVar] at this
        exact this
      rw [hL_arg]
      exact (hL y).mpr hyL

/-- Given a 1-variable `langOR` formula `ψ` encoding an antitone avoidance predicate `P : ℝ → Prop`
with `P 0`, build the 1-variable `langOR` formula encoding `r = (sSup { ε ≥ 0 | P ε }).toReal`. -/
def supAvoidFormula (ψ : langOR.Formula (Fin 1)) : langOR.Formula (Fin 1) :=
  -- `0 ≤ r ∧ (∀ ε, 0 ≤ ε → ε < r → ψ(ε)) ∧ (∀ ε, r < ε → ¬ ψ(ε))`
  let rVar : langOR.Term (Fin 1 ⊕ Fin 0) := orFreeVar 0
  let εVar2 : langOR.Term (Fin 2 ⊕ Fin 0) := orFreeVar 0
  let rVar2 : langOR.Term (Fin 2 ⊕ Fin 0) := orFreeVar 1
  let ψε : langOR.Formula (Fin 2) := orRelabel (fun _ : Fin 1 ↦ (0 : Fin 2)) ψ
  let hbelow := orForall0 (orImp (orAnd (orLe orZero εVar2) (orLt εVar2 rVar2)) ψε)
  let habove := orForall0 (orImp (orLt rVar2 εVar2) (orNot ψε))
  orAnd (orLe orZero rVar) (orAnd hbelow habove)

/-- Soundness of `supAvoidFormula`: when `μ = sSup { ofReal r | 0 ≤ r ∧ P r }` is finite,
`supAvoidFormula ψ` represents `μ.toReal`. -/
theorem representsRealAlg_supAvoidFormula {ψ : langOR.Formula (Fin 1)} {P : ℝ → Prop}
    (hψ : ∀ v : Fin 1 → ℝ, RealizeOR ψ v ↔ P (v 0))
    (hanti : ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → P b → P a)
    (hfin : sSup { ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧ P r } ≠ ⊤) :
    RepresentsRealAlg (supAvoidFormula ψ)
      (sSup { ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧ P r }).toReal := by
  set μ := sSup { ε : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ ε = ENNReal.ofReal r ∧ P r }
  have hsp := antitone_sSup_spec hanti
  intro v
  simp only [supAvoidFormula, realizeOR_orAnd, realizeOR_orLe, realizeTermOR_orZero,
    realizeTermOR_orFreeVar, realizeOR_orForall0, realizeOR_orImp, realizeOR_orLt,
    realizeOR_orNot, realizeOR_orRelabel, Fin.cons_zero, Fin.cons_one, hψ]
  have hcomp : ∀ a : ℝ, (Fin.cons a v ∘ fun _ : Fin 1 ↦ (0 : Fin 2)) 0 = a := fun a ↦ rfl
  simp only [hcomp]
  constructor
  · rintro ⟨hv0, hbelow, habove⟩
    refine le_antisymm ?_ ?_
    · by_contra hgt
      push Not at hgt
      set mid : ℝ := (μ.toReal + v 0) / 2 with hmid_def
      have hμnn : 0 ≤ μ.toReal := ENNReal.toReal_nonneg
      have hmid0 : 0 ≤ mid := by linarith [hmid_def]
      have hmid_lt : mid < v 0 := by linarith [hmid_def]
      have hPmid : P mid := hbelow mid ⟨hmid0, hmid_lt⟩
      have hμ_lt : μ < ENNReal.ofReal mid := by
        have h1 : ENNReal.ofReal μ.toReal < ENNReal.ofReal mid :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith [hmid_def])).mpr (by linarith [hmid_def])
        rwa [ENNReal.ofReal_toReal hfin] at h1
      exact hsp.2 mid hmid0 hμ_lt hPmid
    · by_contra hlt
      push Not at hlt
      set mid : ℝ := (v 0 + μ.toReal) / 2 with hmid_def
      have hmid0 : 0 ≤ mid := by linarith [hmid_def]
      have hv_lt : v 0 < mid := by linarith [hmid_def]
      have hnotP : ¬ P mid := habove mid hv_lt
      have hmid_lt : ENNReal.ofReal mid < μ := by
        have h1 : ENNReal.ofReal mid < ENNReal.ofReal μ.toReal :=
          (ENNReal.ofReal_lt_ofReal_iff (by linarith [hmid_def])).mpr (by linarith [hmid_def])
        rwa [ENNReal.ofReal_toReal hfin] at h1
      exact hnotP (hsp.1 mid hmid0 hmid_lt)
  · intro hv_eq
    rw [hv_eq]
    refine ⟨ENNReal.toReal_nonneg, fun ε ⟨hε0, hεlt⟩ ↦ ?_, fun ε hεgt ↦ ?_⟩
    · refine hsp.1 ε hε0 ?_
      change ENNReal.ofReal ε < μ
      have h1 : ENNReal.ofReal ε < ENNReal.ofReal μ.toReal :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hεlt
      rwa [ENNReal.ofReal_toReal hfin] at h1
    · refine hsp.2 ε (le_trans ENNReal.toReal_nonneg hεgt.le) ?_
      change μ < ENNReal.ofReal ε
      have h1 : ENNReal.ofReal μ.toReal < ENNReal.ofReal ε :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hεgt)).mpr hεgt
      rwa [ENNReal.ofReal_toReal hfin] at h1

/-- Computable `langOR` formula on `Fin (1 + 1 + m)` encoding
`(𝒟 · B(S, ε)) ∩ Z_n ≠ ∅` where `Z_n` is defined by `φZn(y, n, ρ^{-n})`. -/
def intersectsRotPreimageFormula {d m : ℕ} (φ𝒟 : langOR.Formula (Fin (d * d)))
    (φS : langOR.Formula (Fin d)) (φZn : langOR.Formula (Fin (d + 1 + m))) :
    langOR.Formula (Fin (1 + 1 + m)) :=
  -- Existentials `K = d*d + d + d`: `A` (0..d*d), `x` (d*d..d*d+d), `y` (d*d+d..K).
  -- Free `(1 + 1 + m)`: `ε` (K), `n` (K+1), `y_0..y_{m-1}` (K+2..K+1+m).
  let K := d * d + d + d
  let N := K + (1 + 1 + m)
  let Amat := orMatVar (n := N) d 0 (by omega)
  let xVec := orVecVar (n := N) d (d * d) (by omega)
  let yVec := orVecVar (n := N) d (d * d + d) (by omega)
  let embA : Fin (d * d) → Fin N := fun k ↦ ⟨k.val, by omega⟩
  let embTh : Fin (d + 1) → Fin N := fun i ↦
    if i.val = 0 then ⟨K, by omega⟩ else ⟨d * d + (i.val - 1), by omega⟩
  let embZn : Fin (d + 1 + m) → Fin N := fun idx ↦
    if idx.val < d then ⟨d * d + d + idx.val, by omega⟩
    else ⟨K + 1 + (idx.val - d), by omega⟩
  orExistsMany K (orAnd (orRelabel embA φ𝒟)
    (orAnd (orRelabel embTh (thickeningFormula φS))
      (orAnd (orVecEq yVec (orMatMulVec Amat xVec)) (orRelabel embZn φZn))))

/-- Realization of `intersectsRotPreimageFormula`. -/
theorem realizeOR_intersectsRotPreimageFormula {d m : ℕ}
    {φ𝒟 : langOR.Formula (Fin (d * d))} {𝒟 : Set (Matrix (Fin d) (Fin d) ℝ)}
    (h𝒟 : RepresentsMatrixSet φ𝒟 𝒟)
    {φS : langOR.Formula (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : RepresentsSet φS S)
    {φZn : langOR.Formula (Fin (d + 1 + m))} {ρ : Fin m → ℝ}
    {Z : ℕ → Set (EuclideanSpace ℝ (Fin d))}
    (hZ : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ Z n ↔ RealizeOR φZn (evalExpArg x.ofLp n ρ))
    (ε : ℝ) (n : ℕ) :
    RealizeOR (intersectsRotPreimageFormula φ𝒟 φS φZn) (evalExpArg ![ε] n ρ) ↔
      (matSetImage 𝒟 (Metric.thickening ε S) ∩ Z n).Nonempty := by
  set K := d * d + d + d
  set N := K + (1 + 1 + m)
  simp only [intersectsRotPreimageFormula, realizeOR_orExistsMany, realizeOR_orAnd,
    realizeOR_orRelabel, realizeOR_orVecEq, realizeVecTerm_orMatMulVec]
  constructor
  · rintro ⟨w, hAw, hx_th, hy_eq, hyZ⟩
    let A : Matrix (Fin d) (Fin d) ℝ :=
      realizeMatTerm (orMatVar (n := N) d 0 (by omega)) (Fin.addCases w (evalExpArg ![ε] n ρ))
    have hA_flat : (Fin.addCases w (evalExpArg ![ε] n ρ) ∘
        fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) = flattenMatrix A := by
      ext k
      simp only [Function.comp_apply, flattenMatrix_apply, A]
      rw [realizeMatTerm_orMatVar]
      congr 1
      apply Fin.ext
      dsimp only
      rw [Nat.zero_add, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hA_flat] at hAw
    have hA_mem : A ∈ 𝒟 := (h𝒟 A).mp hAw
    let x : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d) (by omega))
        (Fin.addCases w (evalExpArg ![ε] n ρ)))
    let y : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 (realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega))
        (Fin.addCases w (evalExpArg ![ε] n ρ)))
    have hth_arg : (Fin.addCases w (evalExpArg ![ε] n ρ) ∘ fun i : Fin (d + 1) ↦
        if i.val = 0 then (⟨K, by omega⟩ : Fin N) else ⟨d * d + (i.val - 1), by omega⟩) =
        Fin.cons ε x.ofLp := by
      ext i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
        have hidx : (⟨K, by omega⟩ : Fin N) = Fin.natAdd K (⟨0, by omega⟩ : Fin (1 + 1 + m)) :=
          by apply Fin.ext; dsimp
        rw [hidx, Fin.addCases_right, evalExpArg_lt _ _ _ Nat.zero_lt_one]
        rfl
      · simp only [Function.comp_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false,
          ↓reduceIte, Nat.add_sub_cancel, Fin.cons_succ]
        change _ = realizeVecTerm (orVecVar (n := N) d (d * d) (by omega))
          (Fin.addCases w (evalExpArg ![ε] n ρ)) j
        rw [realizeVecTerm_orVecVar]
    rw [hth_arg, realizeOR_thickeningFormula hS] at hx_th
    have hZn_arg : (Fin.addCases w (evalExpArg ![ε] n ρ) ∘ fun idx : Fin (d + 1 + m) ↦
        if idx.val < d then (⟨d * d + d + idx.val, by omega⟩ : Fin N)
        else ⟨K + 1 + (idx.val - d), by omega⟩) = evalExpArg y.ofLp n ρ := by
      ext idx
      simp only [Function.comp_apply]
      split_ifs with h1
      · rw [evalExpArg_lt _ _ _ h1]
        change _ = realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega))
          (Fin.addCases w (evalExpArg ![ε] n ρ)) ⟨idx.val, h1⟩
        rw [realizeVecTerm_orVecVar]
      · have hidx : (⟨K + 1 + (idx.val - d), by omega⟩ : Fin N) =
            Fin.natAdd K (⟨1 + (idx.val - d), by omega⟩ : Fin (1 + 1 + m)) := by
          apply Fin.ext; dsimp; omega
        rw [hidx, Fin.addCases_right]
        by_cases hEq : idx.val = d
        · rw [evalExpArg_eq _ _ _ (by dsimp; omega), evalExpArg_eq _ _ _ hEq]
        · rw [evalExpArg_gt _ _ _ (by dsimp; omega), evalExpArg_gt _ _ _ (by omega)]
          congr 2; apply Fin.ext; dsimp; omega
    rw [hZn_arg] at hyZ
    refine ⟨y, mem_matSetImage.mpr ⟨A, hA_mem, x, hx_th, ?_⟩, (hZ n y).mpr hyZ⟩
    ext i; exact (congrFun hy_eq i).symm
  · rintro ⟨y, hy_img, hyZn⟩
    rw [mem_matSetImage] at hy_img
    obtain ⟨A, hA_mem, x, hx_th, hy_eq⟩ := hy_img
    let w : Fin K → ℝ := fun idx ↦
      if h1 : idx.val < d * d then flattenMatrix A ⟨idx.val, h1⟩
      else if h2 : idx.val < d * d + d then x.ofLp ⟨idx.val - d * d, by omega⟩
      else y.ofLp ⟨idx.val - (d * d + d), by omega⟩
    have hleft : ∀ (t : ℕ) (ht : t < K),
        Fin.addCases w (evalExpArg ![ε] n ρ) ⟨t, by omega⟩ = w ⟨t, ht⟩ := fun t ht ↦ by
      have hidx : (⟨t, by omega⟩ : Fin N) = Fin.castAdd (1 + 1 + m) ⟨t, ht⟩ := rfl
      rw [hidx, Fin.addCases_left]
    have hwA : realizeMatTerm (orMatVar (n := N) d 0 (by omega))
        (Fin.addCases w (evalExpArg ![ε] n ρ)) = A :=
      realizeMatTerm_packMatPrefix A w (evalExpArg ![ε] n ρ) fun k ↦ by
        simp only [w, k.isLt, ↓reduceDIte]
    have hwX : realizeVecTerm (orVecVar (n := N) d (d * d) (by omega))
        (Fin.addCases w (evalExpArg ![ε] n ρ)) = x.ofLp :=
      realizeVecTerm_packVecPrefix (by omega) x.ofLp w (evalExpArg ![ε] n ρ) fun i ↦ by
        have h1 : ¬(d * d + i.val < d * d) := by omega
        have h2 : d * d + i.val < d * d + d := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    have hwY : realizeVecTerm (orVecVar (n := N) d (d * d + d) (by omega))
        (Fin.addCases w (evalExpArg ![ε] n ρ)) = y.ofLp :=
      realizeVecTerm_packVecPrefix (by omega) y.ofLp w (evalExpArg ![ε] n ρ) fun i ↦ by
        have h1 : ¬(d * d + d + i.val < d * d) := by omega
        have h2 : ¬(d * d + d + i.val < d * d + d) := by omega
        simp only [w, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
    refine ⟨w, ?_, ?_, ?_, ?_⟩
    · have hA_flat : (Fin.addCases w (evalExpArg ![ε] n ρ) ∘
          fun k : Fin (d * d) ↦ (⟨k.val, by omega⟩ : Fin N)) = flattenMatrix A := by
        ext k; rw [Function.comp_apply, hleft _ (by omega)]; simp only [w, k.isLt, ↓reduceDIte]
      rw [hA_flat]; exact (h𝒟 A).mpr hA_mem
    · have hth_arg : (Fin.addCases w (evalExpArg ![ε] n ρ) ∘ fun i : Fin (d + 1) ↦
          if i.val = 0 then (⟨K, by omega⟩ : Fin N) else ⟨d * d + (i.val - 1), by omega⟩) =
          Fin.cons ε x.ofLp := by
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simp only [Function.comp_apply, Fin.val_zero, ↓reduceIte, Fin.cons_zero]
          have hidx : (⟨K, by omega⟩ : Fin N) =
              Fin.natAdd K (⟨0, by omega⟩ : Fin (1 + 1 + m)) := by apply Fin.ext; dsimp
          rw [hidx, Fin.addCases_right, evalExpArg_lt _ _ _ Nat.zero_lt_one]
          rfl
        · simp only [Function.comp_apply, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero,
            and_false, ↓reduceIte, Nat.add_sub_cancel, Fin.cons_succ]
          have := congrFun hwX j
          rw [realizeVecTerm_orVecVar] at this
          exact this
      rw [hth_arg, realizeOR_thickeningFormula hS]
      exact hx_th
    · rw [hwA, hwX, hwY, ← hy_eq]; rfl
    · have hZn_arg : (Fin.addCases w (evalExpArg ![ε] n ρ) ∘ fun idx : Fin (d + 1 + m) ↦
          if idx.val < d then (⟨d * d + d + idx.val, by omega⟩ : Fin N)
          else ⟨K + 1 + (idx.val - d), by omega⟩) = evalExpArg y.ofLp n ρ := by
        ext idx
        simp only [Function.comp_apply]
        split_ifs with h1
        · rw [evalExpArg_lt _ _ _ h1]
          have := congrFun hwY ⟨idx.val, h1⟩
          rw [realizeVecTerm_orVecVar] at this
          exact this
        · have hidx : (⟨K + 1 + (idx.val - d), by omega⟩ : Fin N) =
              Fin.natAdd K (⟨1 + (idx.val - d), by omega⟩ : Fin (1 + 1 + m)) := by
            apply Fin.ext; dsimp; omega
          rw [hidx, Fin.addCases_right]
          by_cases hEq : idx.val = d
          · rw [evalExpArg_eq _ _ _ (by dsimp; omega), evalExpArg_eq _ _ _ hEq]
          · rw [evalExpArg_gt _ _ _ (by dsimp; omega), evalExpArg_gt _ _ _ (by omega)]
            congr 2; apply Fin.ext; dsimp; omega
      rw [hZn_arg]
      exact (hZ n y).mp hyZn

end

end Papers.arxiv_2410_13053
