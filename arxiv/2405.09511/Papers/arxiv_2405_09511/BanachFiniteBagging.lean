module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake A. Soloff, Rina Foygel Barber, Rebecca
   Willett, "Stability via resampling: statistical problems beyond the real line",
   arXiv:2405.09511v2, https://arxiv.org/abs/2405.09511v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09511.BanachStability

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Finite-`B` Bagging Stability in Separable Banach Spaces (Appendix B.3)

This module formalizes the finite-`B` bagging stability corollary from Appendix B.3 of Soloff,
Barber, and Willett (`arXiv:2405.09511`, `src/appendix.tex:228-292`):

1. **Symmetrization & Rademacher finite-linear approximation bound**:
   `baggedEstimate_banach_l2_error_le` bounds `𝔼[‖ŵ - w̃‖²] ≤ 2 K R² / B + 2 ρ²` via an
   independent copy `ŵ'`, Hahn–Banach norming functionals with Jensen's inequality, Rademacher
   coordinate-swap symmetrization, and `HasFiniteLinearApprox W K R ρ`.
2. **Finite-`B` Banach-space bagging stability (`cor_banach_finite_B`)**:
   `cor_banach_finite_B` establishes mean-square stability of `B`-bagged estimators with parameter
   `inf_{ε > 0} ((1 + ε) β_Banach² + (1 + ε⁻¹) (8 K R² / B + 8 ρ²))`.

## Main declarations

* `Papers.«arxiv-2405.09511».cor_banach_finite_B`

## Source correspondence

* `src/appendix.tex`:
  * Finite-`B` Banach stability corollary (`src/appendix.tex:228-292`): `cor_banach_finite_B`.
-/

@[expose] public section

open MeasureTheory Finset Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2405_09511

section BanachFiniteBagging

private lemma measurable_run_bagSeed_banach {𝒵 B : Type*} [MeasurableSpace B]
    (A : RandomizedAlgorithm 𝒵 B) {m : ℕ} (D : Fin m → 𝒵) :
    Measurable fun p : Bag m × ℝ ↦ A.run p.1.length (subsampleDataset D p.1) p.2 := by
  intro s hs
  have heq :
      (fun p : Bag m × ℝ ↦ A.run p.1.length (subsampleDataset D p.1) p.2) ⁻¹' s =
        ⋃ r : Bag m, ({r} : Set (Bag m)) ×ˢ
          ((fun ξ : ℝ ↦ A.run r.length (subsampleDataset D r) ξ) ⁻¹' s) := by
    ext ⟨r, ξ⟩
    simp
  rw [heq]
  exact MeasurableSet.iUnion fun r ↦
    (measurableSet_singleton r).prod (A.measurable_run r.length (subsampleDataset D r) hs)

private def swapSigns {α : Type*} {B : ℕ} (s : Fin B → Bool) :
    (Fin B → α) × (Fin B → α) → (Fin B → α) × (Fin B → α) :=
  fun p ↦ (fun b ↦ if s b then p.1 b else p.2 b, fun b ↦ if s b then p.2 b else p.1 b)

private lemma measurable_swapSigns {α : Type*} [MeasurableSpace α] {B : ℕ} (s : Fin B → Bool) :
    Measurable (swapSigns (α := α) s) := by
  refine Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun b ↦ ?_
    by_cases hsb : s b
    · simp only [hsb, ↓reduceIte]
      exact (measurable_pi_apply b).comp measurable_fst
    · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
      exact (measurable_pi_apply b).comp measurable_snd
  · refine measurable_pi_iff.mpr fun b ↦ ?_
    by_cases hsb : s b
    · simp only [hsb, ↓reduceIte]
      exact (measurable_pi_apply b).comp measurable_snd
    · simp only [hsb, Bool.false_eq_true, ↓reduceIte]
      exact (measurable_pi_apply b).comp measurable_fst

private lemma measurePreserving_swapSigns {α : Type*} [MeasurableSpace α]
    {P0 : Measure α} [IsProbabilityMeasure P0] {B : ℕ} (s : Fin B → Bool) :
    let PB : Measure (Fin B → α) := Measure.pi fun _ : Fin B ↦ P0
    MeasurePreserving (swapSigns (α := α) s) (PB.prod PB) (PB.prod PB) := by
  intro PB
  refine ⟨measurable_swapSigns s, ?_⟩
  have hrect : ∀ (E₁ E₂ : Fin B → Set α),
      (∀ b, MeasurableSet (E₁ b)) → (∀ b, MeasurableSet (E₂ b)) →
      ((PB.prod PB).map (swapSigns s)) ((Set.univ.pi E₁) ×ˢ (Set.univ.pi E₂)) =
        PB (Set.univ.pi E₁) * PB (Set.univ.pi E₂) := by
    intro E₁ E₂ hE₁ hE₂
    have hpre :
        (swapSigns s) ⁻¹' ((Set.univ.pi E₁) ×ˢ (Set.univ.pi E₂)) =
          (Set.univ.pi fun b : Fin B ↦ if s b then E₁ b else E₂ b) ×ˢ
            (Set.univ.pi fun b : Fin B ↦ if s b then E₂ b else E₁ b) := by
      ext p
      simp only [swapSigns, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
        · by_cases hsb : s b
          · have h1b := h1 b; simp only [hsb, ↓reduceIte] at h1b ⊢; exact h1b
          · have h2b := h2 b; simp only [hsb, Bool.false_eq_true, ↓reduceIte] at h2b ⊢; exact h2b
        · by_cases hsb : s b
          · have h2b := h2 b; simp only [hsb, ↓reduceIte] at h2b ⊢; exact h2b
          · have h1b := h1 b; simp only [hsb, Bool.false_eq_true, ↓reduceIte] at h1b ⊢; exact h1b
      · rintro ⟨h1, h2⟩
        refine ⟨fun b ↦ ?_, fun b ↦ ?_⟩
        · by_cases hsb : s b
          · have h1b := h1 b; simp only [hsb, ↓reduceIte] at h1b ⊢; exact h1b
          · have h2b := h2 b; simp only [hsb, Bool.false_eq_true, ↓reduceIte] at h2b ⊢; exact h2b
        · by_cases hsb : s b
          · have h2b := h2 b; simp only [hsb, ↓reduceIte] at h2b ⊢; exact h2b
          · have h1b := h1 b; simp only [hsb, Bool.false_eq_true, ↓reduceIte] at h1b ⊢; exact h1b
    rw [Measure.map_apply (measurable_swapSigns s)
        ((MeasurableSet.univ_pi hE₁).prod (MeasurableSet.univ_pi hE₂)),
      hpre, Measure.prod_prod]
    change (Measure.pi fun _ : Fin B ↦ P0) _ * (Measure.pi fun _ : Fin B ↦ P0) _ =
      (Measure.pi fun _ : Fin B ↦ P0) _ * (Measure.pi fun _ : Fin B ↦ P0) _
    rw [Measure.pi_pi, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
      ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    by_cases hsb : s b <;> simp [hsb, mul_comm]
  have hcoord_zero : ∀ (b₀ : Fin B) (S : Set α), MeasurableSet S → P0 S = 0 →
      PB {x : Fin B → α | x b₀ ∈ S} = 0 := by
    intro b₀ S hS hS0
    have hev := measurePreserving_eval (fun _ : Fin B ↦ P0) b₀
    have hpre : (Function.eval b₀) ⁻¹' S = {x : Fin B → α | x b₀ ∈ S} := rfl
    have hval : (Measure.pi fun _ : Fin B ↦ P0) ((Function.eval b₀) ⁻¹' S) = P0 S := by
      rw [← Measure.map_apply hev.measurable hS, hev.map_eq]
    exact hpre ▸ hval.trans hS0
  let μSwap : Measure ((Fin B → α) × (Fin B → α)) := (PB.prod PB).map (swapSigns s)
  have hleft_pi : ∀ (A₁ : Set (Fin B → α)) (E₂ : Fin B → Set α),
      MeasurableSet A₁ → (∀ b, MeasurableSet (E₂ b)) →
      μSwap (A₁ ×ˢ Set.univ.pi E₂) = PB A₁ * PB (Set.univ.pi E₂) := by
    intro A₁ E₂ hA₁ hE₂
    by_cases h0 : PB (Set.univ.pi E₂) = 0
    · rw [h0, mul_zero]
      have hprod0 : ∏ b : Fin B, P0 (E₂ b) = 0 := by
        simpa [PB, Measure.pi_pi] using h0
      obtain ⟨b₀, _, hb₀⟩ := Finset.prod_eq_zero_iff.mp hprod0
      rw [Measure.map_apply (measurable_swapSigns s) (hA₁.prod (MeasurableSet.univ_pi hE₂))]
      refine measure_mono_null
        (t := {p : (Fin B → α) × (Fin B → α) | (if s b₀ then p.2 b₀ else p.1 b₀) ∈ E₂ b₀})
        (fun p hp ↦ ?_) ?_
      · simp only [swapSigns, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi] at hp
        exact hp.2 b₀
      · by_cases hsb : s b₀
        · have hsub :
              {p : (Fin B → α) × (Fin B → α) | (if s b₀ then p.2 b₀ else p.1 b₀) ∈ E₂ b₀} ⊆
                Set.univ ×ˢ {y : Fin B → α | y b₀ ∈ E₂ b₀} := fun p hp ↦ by
            simp only [hsb, ↓reduceIte] at hp; exact ⟨trivial, hp⟩
          refine measure_mono_null hsub ?_
          rw [Measure.prod_prod, hcoord_zero b₀ (E₂ b₀) (hE₂ b₀) hb₀, mul_zero]
        · have hsub :
              {p : (Fin B → α) × (Fin B → α) | (if s b₀ then p.2 b₀ else p.1 b₀) ∈ E₂ b₀} ⊆
                {x : Fin B → α | x b₀ ∈ E₂ b₀} ×ˢ Set.univ := fun p hp ↦ by
            simp only [hsb, Bool.false_eq_true, ↓reduceIte] at hp; exact ⟨hp, trivial⟩
          refine measure_mono_null hsub ?_
          rw [Measure.prod_prod, hcoord_zero b₀ (E₂ b₀) (hE₂ b₀) hb₀, zero_mul]
    · set c : ℝ≥0∞ := PB (Set.univ.pi E₂)
      have hc_top : c ≠ ⊤ := measure_ne_top PB _
      let ν₁ : Measure (Fin B → α) :=
        c⁻¹ • (μSwap.restrict (Set.univ ×ˢ Set.univ.pi E₂)).map Prod.fst
      have hν₁_apply : ∀ {S : Set (Fin B → α)}, MeasurableSet S →
          ν₁ S = c⁻¹ * μSwap (S ×ˢ Set.univ.pi E₂) := by
        intro S hS
        dsimp [ν₁]
        rw [smul_apply, Measure.map_apply measurable_fst hS,
          Measure.restrict_apply (measurable_fst hS), smul_eq_mul]
        congr 2
        ext p
        simp [Set.mem_prod]
      have hν_eq : (Measure.pi fun _ : Fin B ↦ P0) = ν₁ := by
        refine Measure.pi_eq fun E₁ hE₁ ↦ ?_
        rw [hν₁_apply (MeasurableSet.univ_pi hE₁), hrect E₁ E₂ hE₁ hE₂,
          mul_comm (PB (Set.univ.pi E₁)) c, ← mul_assoc,
          ENNReal.inv_mul_cancel h0 hc_top, one_mul]
        exact Measure.pi_pi (fun _ : Fin B ↦ P0) E₁
      have hA₁_val : PB A₁ = ν₁ A₁ := congrArg (fun m : Measure (Fin B → α) ↦ m A₁) hν_eq
      rw [hν₁_apply hA₁] at hA₁_val
      calc μSwap (A₁ ×ˢ Set.univ.pi E₂)
          = c * (c⁻¹ * μSwap (A₁ ×ˢ Set.univ.pi E₂)) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hc_top, one_mul]
        _ = PB A₁ * c := by rw [← hA₁_val, mul_comm]
  refine (Measure.prod_eq fun A₁ A₂ hA₁ hA₂ ↦ ?_).symm
  change μSwap (A₁ ×ˢ A₂) = PB A₁ * PB A₂
  by_cases h0 : PB A₁ = 0
  · rw [h0, zero_mul]
    have huniv : μSwap (A₁ ×ˢ Set.univ) = 0 := by
      have heq : (Set.univ : Set (Fin B → α)) = Set.univ.pi (fun _ : Fin B ↦ Set.univ) := by
        ext; simp
      rw [heq, hleft_pi A₁ (fun _ ↦ Set.univ) hA₁ (fun _ ↦ MeasurableSet.univ), h0, zero_mul]
    exact measure_mono_null (Set.prod_mono_right (Set.subset_univ A₂)) huniv
  · set c : ℝ≥0∞ := PB A₁
    have hc_top : c ≠ ⊤ := measure_ne_top PB _
    let μ₁ : Measure (Fin B → α) :=
      c⁻¹ • (μSwap.restrict (A₁ ×ˢ Set.univ)).map Prod.snd
    have hμ₁_apply : ∀ {S : Set (Fin B → α)}, MeasurableSet S →
        μ₁ S = c⁻¹ * μSwap (A₁ ×ˢ S) := by
      intro S hS
      dsimp [μ₁]
      rw [smul_apply, Measure.map_apply measurable_snd hS,
        Measure.restrict_apply (measurable_snd hS), smul_eq_mul]
      congr 2
      ext p
      simp [Set.mem_prod, and_comm]
    have hμ_eq : (Measure.pi fun _ : Fin B ↦ P0) = μ₁ := by
      refine Measure.pi_eq fun E₂ hE₂ ↦ ?_
      rw [hμ₁_apply (MeasurableSet.univ_pi hE₂), hleft_pi A₁ E₂ hA₁ hE₂,
        ← mul_assoc, ENNReal.inv_mul_cancel h0 hc_top, one_mul]
      exact Measure.pi_pi (fun _ : Fin B ↦ P0) E₂
    have hA₂_val : PB A₂ = μ₁ A₂ := congrArg (fun m : Measure (Fin B → α) ↦ m A₂) hμ_eq
    rw [hμ₁_apply hA₂] at hA₂_val
    calc μSwap (A₁ ×ˢ A₂)
        = c * (c⁻¹ * μSwap (A₁ ×ˢ A₂)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 hc_top, one_mul]
      _ = PB A₁ * PB A₂ := by rw [← hA₂_val]

private lemma sum_rademacher_pair {B : ℕ} (b₁ b₂ : Fin B) :
    (∑ s : Fin B → Bool,
        (if s b₁ then (1 : ℝ) else -1) * (if s b₂ then (1 : ℝ) else -1)) =
      if b₁ = b₂ then ((2 : ℝ) ^ B) else 0 := by
  classical
  by_cases h12 : b₁ = b₂
  · subst h12
    have h1 : ∀ s : Fin B → Bool,
        (if s b₁ then (1 : ℝ) else -1) * (if s b₁ then (1 : ℝ) else -1) = 1 := fun s ↦ by
      by_cases hs : s b₁ <;> simp [hs]
    simp [h1]
  · rw [ite_eq_right h12]
    let flip : (Fin B → Bool) ≃ (Fin B → Bool) :=
      { toFun := fun s ↦ Function.update s b₁ (!s b₁)
        invFun := fun s ↦ Function.update s b₁ (!s b₁)
        left_inv := fun s ↦ by
          ext b
          by_cases hb : b = b₁ <;> simp [hb]
        right_inv := fun s ↦ by
          ext b
          by_cases hb : b = b₁ <;> simp [hb] }
    have hneg : ∀ s : Fin B → Bool,
        (if (flip s) b₁ then (1 : ℝ) else -1) * (if (flip s) b₂ then (1 : ℝ) else -1) =
          -((if s b₁ then (1 : ℝ) else -1) * (if s b₂ then (1 : ℝ) else -1)) := fun s ↦ by
      have hb2 : (flip s) b₂ = s b₂ := Function.update_of_ne (Ne.symm h12) _ s
      have hb1 : (flip s) b₁ = !s b₁ := Function.update_self b₁ _ s
      rw [hb1, hb2]
      by_cases hs1 : s b₁ <;> by_cases hs2 : s b₂ <;> simp [hs1, hs2]
    have hsum_flip :
        (∑ s : Fin B → Bool,
            (if (flip s) b₁ then (1 : ℝ) else -1) * (if (flip s) b₂ then (1 : ℝ) else -1)) =
          ∑ s : Fin B → Bool,
            (if s b₁ then (1 : ℝ) else -1) * (if s b₂ then (1 : ℝ) else -1) :=
      Equiv.sum_comp flip
        (fun s : Fin B → Bool ↦ (if s b₁ then (1 : ℝ) else -1) * (if s b₂ then (1 : ℝ) else -1))
    simp_rw [hneg, Finset.sum_neg_distrib] at hsum_flip
    linarith

private lemma rademacher_banach_approx_l2_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {W : Set E} {K : ℕ} (hK : 1 ≤ K) {R ρ : ℝ}
    (happrox : HasFiniteLinearApprox W K R ρ) {B : ℕ} (hB : 1 ≤ B)
    (w w' : Fin B → E) (hw : ∀ b, w b ∈ W) (hw' : ∀ b, w' b ∈ W) :
    ((2 : ℝ) ^ B)⁻¹ *
      ∑ s : Fin B → Bool,
        ‖(B : ℝ)⁻¹ •
          ∑ b : Fin B, (if s b then (1 : ℝ) else -1) • (w b - w' b)‖ ^ 2 ≤
      2 * (K : ℝ) * R ^ 2 / (B : ℝ) + 2 * ρ ^ 2 := by
  obtain ⟨hR_pos, hρ_nonneg, _, v, hv_norm, hv_approx⟩ := happrox
  choose t ht_l1 ht_err using fun b : Fin B ↦ hv_approx (w b) (hw b) (w' b) (hw' b)
  let ζ : (Fin B → Bool) → Fin B → ℝ := fun s b ↦ if s b then 1 else -1
  have hζ_abs : ∀ s b, |ζ s b| = 1 := fun s b ↦ by dsimp [ζ]; split_ifs <;> norm_num
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hB_ne : (B : ℝ) ≠ 0 := hB_pos.ne'
  have hpt_s : ∀ s : Fin B → Bool,
      ‖(B : ℝ)⁻¹ • ∑ b : Fin B, ζ s b • (w b - w' b)‖ ^ 2 ≤
        2 * (K : ℝ) * ∑ j : Fin K, ((B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j) ^ 2 + 2 * ρ ^ 2 := by
    intro s
    have hdecomp :
        (B : ℝ)⁻¹ • ∑ b : Fin B, ζ s b • (w b - w' b) =
          (∑ j : Fin K, ((B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j) • v j) +
            (B : ℝ)⁻¹ • ∑ b : Fin B, ζ s b • ((w b - w' b) - ∑ j : Fin K, t b j • v j) := by
      have h1 : ∀ b : Fin B,
          ζ s b • (w b - w' b) =
            (∑ j : Fin K, (ζ s b * t b j) • v j) +
              ζ s b • ((w b - w' b) - ∑ j : Fin K, t b j • v j) := fun b ↦ by
        have hsum : (∑ j : Fin K, (ζ s b * t b j) • v j) = ζ s b • ∑ j : Fin K, t b j • v j := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
        rw [hsum, ← smul_add, add_sub_cancel]
      simp_rw [h1, Finset.sum_add_distrib, smul_add]
      congr 1
      rw [Finset.sum_comm, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.smul_sum, smul_smul]
      rw [← Finset.sum_smul, ← Finset.mul_sum]
    have hnorm_le :
        ‖(B : ℝ)⁻¹ • ∑ b : Fin B, ζ s b • (w b - w' b)‖ ≤
          (∑ j : Fin K, |(B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j|) + ρ := by
      rw [hdecomp]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [norm_smul, hv_norm j, mul_one, Real.norm_eq_abs]
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        calc (B : ℝ)⁻¹ * ‖∑ b : Fin B, ζ s b • ((w b - w' b) - ∑ j : Fin K, t b j • v j)‖
            ≤ (B : ℝ)⁻¹ *
                ∑ b : Fin B, ‖ζ s b • ((w b - w' b) - ∑ j : Fin K, t b j • v j)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ ≤ (B : ℝ)⁻¹ * ∑ _ : Fin B, ρ := by
              gcongr with b _
              rw [norm_smul, Real.norm_eq_abs, hζ_abs, one_mul]
              exact ht_err b
          _ = ρ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hB_ne]
    have hcs_K :
        (∑ j : Fin K, |(B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j|) ^ 2 ≤
          (K : ℝ) * ∑ j : Fin K, ((B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j) ^ 2 := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin K ↦ (1 : ℝ)) (fun j ↦ |(B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j|)
      simp only [one_mul, one_pow, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, sq_abs] at hcs
      exact hcs
    have hsq1 :
        ‖(B : ℝ)⁻¹ • ∑ b : Fin B, ζ s b • (w b - w' b)‖ ^ 2 ≤
          ((∑ j : Fin K, |(B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j|) + ρ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have hsq2 :
        ((∑ j : Fin K, |(B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j|) + ρ) ^ 2 ≤
          2 * (∑ j : Fin K, |(B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j|) ^ 2 + 2 * ρ ^ 2 := by
      nlinarith [sq_nonneg ((∑ j : Fin K, |(B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j|) - ρ)]
    nlinarith [show (0 : ℝ) ≤ (K : ℝ) by positivity]
  have hortho_j : ∀ j : Fin K,
      ((2 : ℝ) ^ B)⁻¹ *
        ∑ s : Fin B → Bool, ((B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j) ^ 2 =
      ((B : ℝ)⁻¹) ^ 2 * ∑ b : Fin B, t b j ^ 2 := by
    intro j
    have hexp : ∀ s : Fin B → Bool,
        ((B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j) ^ 2 =
          ((B : ℝ)⁻¹) ^ 2 *
            ∑ b₁ : Fin B, ∑ b₂ : Fin B, (t b₁ j * t b₂ j) * (ζ s b₁ * ζ s b₂) := fun s ↦ by
      rw [mul_pow, sq, sq, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₂ _ ↦ by ring
    simp_rw [hexp, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ b₁ : Fin B,
        (∑ s : Fin B → Bool, ∑ b₂ : Fin B, (t b₁ j * t b₂ j) * (ζ s b₁ * ζ s b₂)) =
          ((2 : ℝ) ^ B) * t b₁ j ^ 2 := by
      intro b₁
      rw [Finset.sum_comm]
      have hinner2 : ∀ b₂ : Fin B,
          (∑ s : Fin B → Bool, (t b₁ j * t b₂ j) * (ζ s b₁ * ζ s b₂)) =
            if b₁ = b₂ then ((2 : ℝ) ^ B) * t b₁ j ^ 2 else 0 := fun b₂ ↦ by
        rw [← Finset.mul_sum]
        have hp := sum_rademacher_pair b₁ b₂
        change (t b₁ j * t b₂ j) *
            ∑ s : Fin B → Bool, ζ s b₁ * ζ s b₂ = _
        rw [hp]
        by_cases h12 : b₁ = b₂
        · subst h12; simp [sq]; ring
        · simp [h12]
      simp_rw [hinner2, Finset.sum_ite_eq, Finset.mem_univ]
      simp
    simp_rw [hinner, ← Finset.mul_sum]
    have h2B_ne : (2 : ℝ) ^ B ≠ 0 := by positivity
    field_simp [h2B_ne, hB_ne]
  have hsum_j_le : ∑ j : Fin K, ∑ b : Fin B, t b j ^ 2 ≤ (B : ℝ) * R ^ 2 := by
    rw [Finset.sum_comm]
    calc ∑ b : Fin B, ∑ j : Fin K, t b j ^ 2
        ≤ ∑ b : Fin B, (∑ j : Fin K, |t b j|) ^ 2 := by
          gcongr with b _
          have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin K)), 0 ≤ |t b j| :=
            fun _ _ ↦ abs_nonneg _
          simpa [sq_abs] using Finset.sum_sq_le_sq_sum_of_nonneg hnonneg
      _ ≤ ∑ _ : Fin B, R ^ 2 := by
          gcongr with b _
          · exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          · exact ht_l1 b
      _ = (B : ℝ) * R ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ((2 : ℝ) ^ B)⁻¹ *
        ∑ s : Fin B → Bool,
          ‖(B : ℝ)⁻¹ • ∑ b : Fin B, ζ s b • (w b - w' b)‖ ^ 2
      ≤ ((2 : ℝ) ^ B)⁻¹ *
          ∑ s : Fin B → Bool,
            (2 * (K : ℝ) * ∑ j : Fin K, ((B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j) ^ 2 +
              2 * ρ ^ 2) := by
        gcongr with s _
        exact hpt_s s
    _ = 2 * (K : ℝ) *
          ∑ j : Fin K,
            (((2 : ℝ) ^ B)⁻¹ *
              ∑ s : Fin B → Bool, ((B : ℝ)⁻¹ * ∑ b : Fin B, ζ s b * t b j) ^ 2) +
          2 * ρ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_add]
        have h2B_ne : (2 : ℝ) ^ B ≠ 0 := by positivity
        congr 1
        · rw [← Finset.mul_sum, Finset.sum_comm]
          simp_rw [← Finset.mul_sum]
          ring
        · simp only [Nat.cast_pow, Nat.cast_ofNat]
          field_simp [h2B_ne]
    _ = 2 * (K : ℝ) * (((B : ℝ)⁻¹) ^ 2 * ∑ j : Fin K, ∑ b : Fin B, t b j ^ 2) + 2 * ρ ^ 2 := by
        simp_rw [hortho_j, ← Finset.mul_sum]
    _ ≤ 2 * (K : ℝ) * (((B : ℝ)⁻¹) ^ 2 * ((B : ℝ) * R ^ 2)) + 2 * ρ ^ 2 := by
        have hK_nonneg : 0 ≤ (K : ℝ) := by positivity
        gcongr
    _ = 2 * (K : ℝ) * R ^ 2 / (B : ℝ) + 2 * ρ ^ 2 := by
        field_simp [hB_ne]

private lemma integrable_finset_sum_banach {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) (f : ι → α → E)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_banach {α ι E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (f : ι → α → E) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_banach s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma baggedEstimate_banach_l2_error_le {𝒵 B : Type*} [NormedAddCommGroup B]
    [NormedSpace ℝ B] [CompleteSpace B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] {W : Set B} (hW_ne : W.Nonempty) (hW_closed : IsClosed W)
    (hW_conv : Convex ℝ W) {A : RandomizedAlgorithm 𝒵 B}
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {K : ℕ} (hK : 1 ≤ K) {R ρ : ℝ} (happrox : HasFiniteLinearApprox W K R ρ)
    {m : ℕ} {Q₀ : Measure (Bag m)} [IsProbabilityMeasure Q₀]
    (D' : Fin m → 𝒵) {B_bags : ℕ} (hB : 1 ≤ B_bags) :
    let P0 : Measure (Bag m × ℝ) := Q₀.prod seedMeasure
    let PB : Measure (Fin B_bags → Bag m × ℝ) := Measure.pi fun _ : Fin B_bags ↦ P0
    ∫ ω : Fin B_bags → Bag m × ℝ,
        ‖baggedEstimate A D' B_bags ω - derandomizedBaggedEstimate A Q₀ D'‖ ^ 2 ∂PB ≤
      2 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 2 * ρ ^ 2 := by
  intro P0 PB
  have hB_pos : 0 < B_bags := lt_of_lt_of_le Nat.zero_lt_one hB
  have hB_ne : (B_bags : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have ⟨hR_pos, hρ_nonneg, hdiam, _, _, _⟩ := happrox
  obtain ⟨w₀, hw₀⟩ := hW_ne
  let w0 : Bag m × ℝ → B := fun p ↦ A.run p.1.length (subsampleDataset D' p.1) p.2
  have hw0_meas : Measurable w0 := measurable_run_bagSeed_banach A D'
  have hw0_mem : ∀ p : Bag m × ℝ, w0 p ∈ W := fun p ↦ hAW p.1.length (subsampleDataset D' p.1) p.2
  have hw0_norm_le : ∀ p : Bag m × ℝ, ‖w0 p‖ ≤ R + ‖w₀‖ := fun p ↦ by
    calc ‖w0 p‖ = ‖(w0 p - w₀) + w₀‖ := by abel_nf
      _ ≤ ‖w0 p - w₀‖ + ‖w₀‖ := norm_add_le _ _
      _ ≤ R + ‖w₀‖ := by linarith [hdiam _ (hw0_mem p) w₀ hw₀]
  have hw0_int : Integrable w0 P0 :=
    Integrable.of_bound hw0_meas.aestronglyMeasurable (R + ‖w₀‖)
      (Filter.Eventually.of_forall hw0_norm_le)
  set wTilde : B := derandomizedBaggedEstimate A Q₀ D'
  have hmean0 : ∫ p : Bag m × ℝ, w0 p ∂P0 = wTilde := by
    rw [integral_prod w0 hw0_int]; rfl
  have hwTilde_mem : wTilde ∈ W := by
    rw [← hmean0]
    exact hW_conv.integral_mem hW_closed (Filter.Eventually.of_forall hw0_mem) hw0_int
  have hbag_mem : ∀ ω : Fin B_bags → Bag m × ℝ, baggedEstimate A D' B_bags ω ∈ W := by
    intro ω
    rw [baggedEstimate_def, Finset.smul_sum]
    exact hW_conv.sum_mem (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB_ne])
      fun b _ ↦ hw0_mem (ω b)
  have hbag_meas : Measurable (baggedEstimate A D' B_bags) := by
    have h_eq : baggedEstimate A D' B_bags =
        fun ω : Fin B_bags → Bag m × ℝ ↦
          (B_bags : ℝ)⁻¹ •
            ∑ b : Fin B_bags, A.run (ω b).1.length (subsampleDataset D' (ω b).1) (ω b).2 :=
      funext fun ω ↦ baggedEstimate_def A D' B_bags ω
    rw [h_eq]
    exact (Finset.measurable_sum Finset.univ fun b _ ↦
      hw0_meas.comp (measurable_pi_apply b)).const_smul _
  have hbag_mean : ∫ ω : Fin B_bags → Bag m × ℝ, baggedEstimate A D' B_bags ω ∂PB = wTilde := by
    have h_term_b : ∀ b : Fin B_bags,
        ∫ ω : Fin B_bags → Bag m × ℝ, w0 (ω b) ∂PB = wTilde := fun b ↦ by
      have hev := measurePreserving_eval (fun _ : Fin B_bags ↦ P0) b
      change ∫ ω : Fin B_bags → Bag m × ℝ, w0 (ω b) ∂(Measure.pi fun _ : Fin B_bags ↦ P0) = wTilde
      rw [← integral_map hev.measurable.aemeasurable hw0_meas.aestronglyMeasurable, hev.map_eq]
      exact hmean0
    have h_bag_eq : (fun ω : Fin B_bags → Bag m × ℝ ↦ baggedEstimate A D' B_bags ω) =
        fun ω ↦ (B_bags : ℝ)⁻¹ • ∑ b : Fin B_bags, w0 (ω b) := rfl
    rw [h_bag_eq, integral_smul, integral_finset_sum_banach Finset.univ
      (fun b (ω : Fin B_bags → Bag m × ℝ) ↦ w0 (ω b))
      (fun b _ ↦ Integrable.of_bound
        (hw0_meas.comp (measurable_pi_apply b)).aestronglyMeasurable (R + ‖w₀‖)
        (Filter.Eventually.of_forall fun ω ↦ hw0_norm_le (ω b)))]
    rw [Finset.sum_congr rfl fun b _ ↦ h_term_b b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hB_ne, one_smul]
  have hbag_int : Integrable (baggedEstimate A D' B_bags) PB :=
    Integrable.of_bound hbag_meas.aestronglyMeasurable (R + ‖w₀‖)
      (Filter.Eventually.of_forall fun ω ↦ by
        calc ‖baggedEstimate A D' B_bags ω‖
            = ‖(baggedEstimate A D' B_bags ω - w₀) + w₀‖ := by abel_nf
          _ ≤ ‖baggedEstimate A D' B_bags ω - w₀‖ + ‖w₀‖ := norm_add_le _ _
          _ ≤ R + ‖w₀‖ := by linarith [hdiam _ (hbag_mem ω) w₀ hw₀])
  -- Step 1: Bound `‖ŵ(ω₁) - w̃‖² ≤ ∫ ω₂, ‖ŵ(ω₁) - ŵ(ω₂)‖² ∂PB` via Hahn-Banach + Jensen
  have hcopy_pt : ∀ ω₁ : Fin B_bags → Bag m × ℝ,
      ‖baggedEstimate A D' B_bags ω₁ - wTilde‖ ^ 2 ≤
        ∫ ω₂ : Fin B_bags → Bag m × ℝ,
          ‖baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂‖ ^ 2 ∂PB := by
    intro ω₁
    obtain ⟨f, hf_norm, hf_val⟩ :=
      exists_dual_vector'' (𝕜 := ℝ) (baggedEstimate A D' B_bags ω₁ - wTilde)
    let g : (Fin B_bags → Bag m × ℝ) → ℝ :=
      fun ω₂ ↦ f (baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂)
    have hg_int : Integrable g PB :=
      f.integrable_comp ((integrable_const (baggedEstimate A D' B_bags ω₁)).sub hbag_int)
    have hg_mean : ∫ ω₂, g ω₂ ∂PB = ‖baggedEstimate A D' B_bags ω₁ - wTilde‖ := by
      have hcomm := f.integral_comp_comm
        ((integrable_const (baggedEstimate A D' B_bags ω₁)).sub hbag_int)
      have hint_sub :
          ∫ ω₂, (((fun _ : Fin B_bags → Bag m × ℝ ↦ baggedEstimate A D' B_bags ω₁) -
            baggedEstimate A D' B_bags) ω₂) ∂PB =
            baggedEstimate A D' B_bags ω₁ - wTilde := by
        simp only [Pi.sub_apply]
        rw [integral_sub (integrable_const _) hbag_int, integral_const, probReal_univ, one_smul,
          hbag_mean]
      change ∫ ω₂,
          f (((fun _ : Fin B_bags → Bag m × ℝ ↦ baggedEstimate A D' B_bags ω₁) -
            baggedEstimate A D' B_bags) ω₂) ∂PB = _
      rw [hcomm, hint_sub, hf_val, RCLike.ofReal_real_eq_id, id_eq]
    have hg_bnd : ∀ ω₂, |g ω₂| ≤ R := fun ω₂ ↦ by
      dsimp [g]; rw [← Real.norm_eq_abs]
      have h1 := f.le_opNorm (baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂)
      have h2 := hdiam _ (hbag_mem ω₁) _ (hbag_mem ω₂)
      have h3 := norm_nonneg (baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂)
      nlinarith
    have hg2_int : Integrable (fun ω₂ ↦ g ω₂ ^ 2) PB :=
      Integrable.of_bound (hg_int.aestronglyMeasurable.pow 2) (R ^ 2)
        (Filter.Eventually.of_forall fun ω₂ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg_bnd ω₂) 2)
    have hvar_nonneg : 0 ≤ ∫ ω₂, (g ω₂ - ‖baggedEstimate A D' B_bags ω₁ - wTilde‖) ^ 2 ∂PB :=
      integral_nonneg fun _ ↦ sq_nonneg _
    set μ₁ : ℝ := ‖baggedEstimate A D' B_bags ω₁ - wTilde‖
    have hexp_μ :
        ∫ ω₂, (g ω₂ - μ₁) ^ 2 ∂PB = (∫ ω₂, g ω₂ ^ 2 ∂PB) - μ₁ ^ 2 := by
      have hid : (fun ω₂ ↦ (g ω₂ - μ₁) ^ 2) =
          fun ω₂ ↦ (g ω₂ ^ 2 - 2 * μ₁ * g ω₂) + μ₁ ^ 2 := by
        funext ω₂; ring
      have hadd := integral_add (hg2_int.sub (hg_int.const_mul (2 * μ₁)))
        (integrable_const (μ₁ ^ 2))
      have hsub := integral_sub hg2_int (hg_int.const_mul (2 * μ₁))
      simp only [Pi.sub_apply] at hadd hsub
      rw [hid, hadd, hsub, integral_const_mul, hg_mean,
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      ring
    have hnorm_sq_int :
        Integrable (fun ω₂ ↦
          ‖baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂‖ ^ 2) PB :=
      Integrable.of_bound
        ((measurable_const.sub hbag_meas).norm.pow_const 2).aestronglyMeasurable (R ^ 2)
        (Filter.Eventually.of_forall fun ω₂ ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hdiam _ (hbag_mem ω₁) _ (hbag_mem ω₂)) 2)
    have hg2_le : ∫ ω₂, g ω₂ ^ 2 ∂PB ≤
        ∫ ω₂, ‖baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂‖ ^ 2 ∂PB := by
      refine integral_mono hg2_int hnorm_sq_int fun ω₂ ↦ ?_
      have hle1 : |g ω₂| ≤ ‖baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂‖ := by
        dsimp [g]; rw [← Real.norm_eq_abs]
        have h1 := f.le_opNorm (baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂)
        have h3 := norm_nonneg (baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂)
        nlinarith
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hle1 2
    linarith
  set PB2 : Measure ((Fin B_bags → Bag m × ℝ) × (Fin B_bags → Bag m × ℝ)) := PB.prod PB
  have hpair_meas :
      Measurable (fun p : (Fin B_bags → Bag m × ℝ) × (Fin B_bags → Bag m × ℝ) ↦
        ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2) :=
    (((hbag_meas.comp measurable_fst).sub (hbag_meas.comp measurable_snd)).norm.pow_const 2)
  have hpair_int :
      Integrable (fun p : (Fin B_bags → Bag m × ℝ) × (Fin B_bags → Bag m × ℝ) ↦
        ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2) PB2 :=
    Integrable.of_bound hpair_meas.aestronglyMeasurable (R ^ 2)
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdiam _ (hbag_mem p.1) _ (hbag_mem p.2)) 2)
  have h1_int :
      Integrable (fun ω₁ : Fin B_bags → Bag m × ℝ ↦
        ‖baggedEstimate A D' B_bags ω₁ - wTilde‖ ^ 2) PB :=
    Integrable.of_bound ((hbag_meas.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
      (R ^ 2) (Filter.Eventually.of_forall fun ω₁ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hdiam _ (hbag_mem ω₁) _ hwTilde_mem) 2)
  have hcopy_int :
      ∫ ω₁ : Fin B_bags → Bag m × ℝ,
          ‖baggedEstimate A D' B_bags ω₁ - wTilde‖ ^ 2 ∂PB ≤
        ∫ p : (Fin B_bags → Bag m × ℝ) × (Fin B_bags → Bag m × ℝ),
          ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2 ∂PB2 := by
    calc ∫ ω₁, ‖baggedEstimate A D' B_bags ω₁ - wTilde‖ ^ 2 ∂PB
        ≤ ∫ ω₁, ∫ ω₂,
            ‖baggedEstimate A D' B_bags ω₁ - baggedEstimate A D' B_bags ω₂‖ ^ 2 ∂PB ∂PB :=
          integral_mono h1_int hpair_int.integral_prod_left hcopy_pt
      _ = ∫ p, ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2 ∂PB2 :=
          (integral_prod _ hpair_int).symm
  -- Step 2: Symmetrize over `s : Fin B_bags → Bool`
  let radTerm : (Fin B_bags → Bool) →
      (Fin B_bags → Bag m × ℝ) × (Fin B_bags → Bag m × ℝ) → ℝ :=
    fun s p ↦
      ‖(B_bags : ℝ)⁻¹ •
        ∑ b : Fin B_bags, (if s b then (1 : ℝ) else -1) • (w0 (p.1 b) - w0 (p.2 b))‖ ^ 2
  have hswap_eq : ∀ (s : Fin B_bags → Bool)
      (p : (Fin B_bags → Bag m × ℝ) × (Fin B_bags → Bag m × ℝ)),
      ‖baggedEstimate A D' B_bags (swapSigns s p).1 -
        baggedEstimate A D' B_bags (swapSigns s p).2‖ ^ 2 = radTerm s p := by
    intro s p
    congr 2
    rw [baggedEstimate_def, baggedEstimate_def, ← smul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    change w0 ((swapSigns s p).1 b) - w0 ((swapSigns s p).2 b) =
      (if s b then (1 : ℝ) else -1) • (w0 (p.1 b) - w0 (p.2 b))
    by_cases hsb : s b
    · have h1 : (swapSigns s p).1 b = p.1 b := by simp [swapSigns, hsb]
      have h2 : (swapSigns s p).2 b = p.2 b := by simp [swapSigns, hsb]
      rw [h1, h2]
      simp [hsb]
    · have h1 : (swapSigns s p).1 b = p.2 b := by simp [swapSigns, hsb]
      have h2 : (swapSigns s p).2 b = p.1 b := by simp [swapSigns, hsb]
      rw [h1, h2]
      simp [hsb]
  have hsymm_s : ∀ s : Fin B_bags → Bool,
      ∫ p, ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2 ∂PB2 =
        ∫ p, radTerm s p ∂PB2 := by
    intro s
    have hmp : MeasurePreserving (swapSigns s) PB2 PB2 :=
      measurePreserving_swapSigns (P0 := P0) (B := B_bags) s
    conv_lhs => rw [← hmp.map_eq]
    rw [integral_map hmp.measurable.aemeasurable hpair_meas.aestronglyMeasurable]
    simp_rw [hswap_eq s]
  have hrad_int : ∀ s : Fin B_bags → Bool, Integrable (radTerm s) PB2 := by
    intro s
    have hmeas_s : Measurable (radTerm s) := by
      have heq : radTerm s =
          (fun p ↦ ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2) ∘
            swapSigns s :=
        funext fun p ↦ (hswap_eq s p).symm
      rw [heq]
      exact hpair_meas.comp (measurable_swapSigns s)
    refine Integrable.of_bound hmeas_s.aestronglyMeasurable (R ^ 2)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hbnd_p : radTerm s p ≤ R ^ 2 := by
      rw [← hswap_eq s p]
      exact pow_le_pow_left₀ (norm_nonneg _)
        (hdiam _ (hbag_mem (swapSigns s p).1) _ (hbag_mem (swapSigns s p).2)) 2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hbnd_p
  have hsymm_avg :
      ∫ p, ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2 ∂PB2 =
        ∫ p, (((2 : ℝ) ^ B_bags)⁻¹ * ∑ s : Fin B_bags → Bool, radTerm s p) ∂PB2 := by
    have hsum_eq :
        ∑ s : Fin B_bags → Bool,
            ∫ p, ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2 ∂PB2 =
          ∫ p, ∑ s : Fin B_bags → Bool, radTerm s p ∂PB2 := by
      rw [integral_finset_sum_banach Finset.univ radTerm (fun s _ ↦ hrad_int s)]
      exact Finset.sum_congr rfl fun s _ ↦ hsymm_s s
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul] at hsum_eq
    have h2B_ne : (2 : ℝ) ^ B_bags ≠ 0 := by positivity
    calc ∫ p, ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2 ∂PB2
        = ((2 : ℝ) ^ B_bags)⁻¹ *
            (((2 : ℝ) ^ B_bags) *
              ∫ p, ‖baggedEstimate A D' B_bags p.1 - baggedEstimate A D' B_bags p.2‖ ^ 2 ∂PB2) := by
          field_simp [h2B_ne]
      _ = ((2 : ℝ) ^ B_bags)⁻¹ * ∫ p, ∑ s : Fin B_bags → Bool, radTerm s p ∂PB2 := by
          simp only [Nat.cast_pow, Nat.cast_ofNat] at hsum_eq
          rw [hsum_eq]
      _ = ∫ p, (((2 : ℝ) ^ B_bags)⁻¹ * ∑ s : Fin B_bags → Bool, radTerm s p) ∂PB2 := by
          rw [← integral_const_mul]
  -- Step 3: Apply deterministic Rademacher bound pointwise and integrate
  have hpt_bound : ∀ p : (Fin B_bags → Bag m × ℝ) × (Fin B_bags → Bag m × ℝ),
      ((2 : ℝ) ^ B_bags)⁻¹ * ∑ s : Fin B_bags → Bool, radTerm s p ≤
        2 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 2 * ρ ^ 2 := fun p ↦
    rademacher_banach_approx_l2_le hK happrox hB
      (fun b ↦ w0 (p.1 b)) (fun b ↦ w0 (p.2 b)) (fun b ↦ hw0_mem (p.1 b)) (fun b ↦ hw0_mem (p.2 b))
  have hint_avg :
      Integrable (fun p : (Fin B_bags → Bag m × ℝ) × (Fin B_bags → Bag m × ℝ) ↦
        ((2 : ℝ) ^ B_bags)⁻¹ * ∑ s : Fin B_bags → Bool, radTerm s p) PB2 :=
    (integrable_finset_sum_banach Finset.univ radTerm (fun s _ ↦ hrad_int s)).const_mul _
  refine hcopy_int.trans ?_
  rw [hsymm_avg]
  exact (integral_mono hint_avg (integrable_const _) hpt_bound).trans_eq
    (by simp [probReal_univ])

/-- **Corollary `cor:banach_finite_B`** (`src/appendix.tex:228-292`): under the assumptions of
Theorem `thm:banach`, for any fixed `B ≥ 1`, finite-`B` bagging on independent draws
`(r_b, ξ_b)_{b=1}^B` from `𝒬_{n+2} × [0, 1]` and `(r'_b, ξ'_b)_{b=1}^B` from `𝒬_{n+1} × [0, 1]`
satisfies mean-square stability with parameter
`inf_{ε > 0} ((1 + ε) β_Banach² + (1 + ε⁻¹) (8 K R² / B + 8 ρ²))`. -/
theorem cor_banach_finite_B (hBarber : BarberExchangeableBernsteinBound)
    {𝒵 B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [MeasurableSpace B] [BorelSpace B] [SecondCountableTopology B]
    (A : RandomizedAlgorithm 𝒵 B) {W : Set B}
    (hW_ne : W.Nonempty) (hW_closed : IsClosed W) (hW_conv : Convex ℝ W)
    (hAW : ∀ (m : ℕ) (D : Fin m → 𝒵) (ξ : ℝ), A.run m D ξ ∈ W)
    {K : ℕ} (hK : 1 ≤ K) {R ρ : ℝ} (happrox : HasFiniteLinearApprox W K R ρ)
    {Q : ∀ k : ℕ, Measure (Bag (k + 1))} (n : ℕ)
    (hQ : IsValidResamplingPair (Q (n + 1)) (Q n))
    {B_bags : ℕ} (hB : 1 ≤ B_bags) (D : Fin (n + 2) → 𝒵) :
    let _ := hQ.isProb_loo
    let _ := hQ.isProb_full
    let p : ℝ := inclusionProb (Q (n + 1))
    let betaDerandSq : ℝ :=
      (1.6 : ℝ) *
        (R * Real.sqrt
            ((2 * (1 + etaParam (n + 2)) * Real.log (2 * K) / ((n + 2 : ℕ) : ℝ)) *
              (p / (1 - p) + 4 * etaParam (n + 2) / (1 - p) ^ 2)) +
          R * Real.sqrt ((1 / ((n + 2 : ℕ) : ℝ)) * (p / (1 - p))) +
          2 * ρ * p) ^ 2
    let P_full : Measure (Fin B_bags → Bag (n + 2) × ℝ) :=
      Measure.pi fun _ : Fin B_bags ↦ (Q (n + 1)).prod seedMeasure
    let P_loo : Measure (Fin B_bags → Bag (n + 1) × ℝ) :=
      Measure.pi fun _ : Fin B_bags ↦ (Q n).prod seedMeasure
    ((n + 2 : ℕ) : ℝ)⁻¹ *
      ∑ i : Fin (n + 2),
        ∫ ω : (Fin B_bags → Bag (n + 2) × ℝ) × (Fin B_bags → Bag (n + 1) × ℝ),
          ‖baggedEstimate A D B_bags ω.1 -
            baggedEstimate A (leaveOneOut D i) B_bags ω.2‖ ^ 2 ∂(P_full.prod P_loo) ≤
      sInf {val : ℝ | ∃ ε : ℝ, 0 < ε ∧
        val = (1 + ε) * betaDerandSq +
          (1 + ε⁻¹) * (8 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 8 * ρ ^ 2)} := by
  let _ := hQ.isProb_loo
  let _ := hQ.isProb_full
  dsimp only
  set p : ℝ := inclusionProb (Q (n + 1))
  set betaDerandSq : ℝ :=
    (1.6 : ℝ) *
      (R * Real.sqrt
          ((2 * (1 + etaParam (n + 2)) * Real.log (2 * K) / ((n + 2 : ℕ) : ℝ)) *
            (p / (1 - p) + 4 * etaParam (n + 2) / (1 - p) ^ 2)) +
        R * Real.sqrt ((1 / ((n + 2 : ℕ) : ℝ)) * (p / (1 - p))) +
        2 * ρ * p) ^ 2
  set P_full : Measure (Fin B_bags → Bag (n + 2) × ℝ) :=
    Measure.pi fun _ : Fin B_bags ↦ (Q (n + 1)).prod seedMeasure
  set P_loo : Measure (Fin B_bags → Bag (n + 1) × ℝ) :=
    Measure.pi fun _ : Fin B_bags ↦ (Q n).prod seedMeasure
  set P_pair : Measure ((Fin B_bags → Bag (n + 2) × ℝ) × (Fin B_bags → Bag (n + 1) × ℝ)) :=
    P_full.prod P_loo
  have ⟨hR_pos, hρ_nonneg, hdiam, _, _, _⟩ := happrox
  have hB_pos : 0 < B_bags := lt_of_lt_of_le Nat.zero_lt_one hB
  have hB_ne : (B_bags : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hne_set :
      {val : ℝ | ∃ ε : ℝ, 0 < ε ∧
        val = (1 + ε) * betaDerandSq +
          (1 + ε⁻¹) * (8 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 8 * ρ ^ 2)}.Nonempty :=
    ⟨_, 1, zero_lt_one, rfl⟩
  refine le_csInf hne_set ?_
  rintro _ ⟨ε, hε, rfl⟩
  set wTilde : B := derandomizedBaggedEstimate A (Q (n + 1)) D
  let wTildeLoo : Fin (n + 2) → B := fun i ↦ derandomizedBaggedEstimate A (Q n) (leaveOneOut D i)
  have h_bag_mem : ∀ {m : ℕ} (D' : Fin m → 𝒵) (ω : Fin B_bags → Bag m × ℝ),
      baggedEstimate A D' B_bags ω ∈ W := by
    intro m D' ω
    rw [baggedEstimate_def, Finset.smul_sum]
    exact hW_conv.sum_mem (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hB_ne])
      fun b _ ↦ hAW (ω b).1.length (subsampleDataset D' (ω b).1) (ω b).2
  have h_bag_meas : ∀ {m : ℕ} (D' : Fin m → 𝒵), Measurable (baggedEstimate A D' B_bags) := by
    intro m D'
    have h_eq : baggedEstimate A D' B_bags =
        fun ω : Fin B_bags → Bag m × ℝ ↦
          (B_bags : ℝ)⁻¹ •
            ∑ b : Fin B_bags, A.run (ω b).1.length (subsampleDataset D' (ω b).1) (ω b).2 :=
      funext fun ω ↦ baggedEstimate_def A D' B_bags ω
    rw [h_eq]
    exact (Finset.measurable_sum Finset.univ fun b _ ↦
      (measurable_run_bagSeed_banach A D').comp (measurable_pi_apply b)).const_smul _
  have hwTilde_mem : wTilde ∈ W := by
    let w0 : Bag (n + 2) × ℝ → B := fun q ↦ A.run q.1.length (subsampleDataset D q.1) q.2
    have hm0 : Measurable w0 := measurable_run_bagSeed_banach A D
    have hmem0 : ∀ q, w0 q ∈ W := fun q ↦ hAW q.1.length (subsampleDataset D q.1) q.2
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have hint0 : Integrable w0 ((Q (n + 1)).prod seedMeasure) :=
      Integrable.of_bound hm0.aestronglyMeasurable (R + ‖w₀‖)
        (Filter.Eventually.of_forall fun q ↦ by
          calc ‖w0 q‖ = ‖(w0 q - w₀) + w₀‖ := by abel_nf
            _ ≤ ‖w0 q - w₀‖ + ‖w₀‖ := norm_add_le _ _
            _ ≤ R + ‖w₀‖ := by linarith [hdiam _ (hmem0 q) w₀ hw₀])
    have heq : wTilde = ∫ q, w0 q ∂((Q (n + 1)).prod seedMeasure) := (integral_prod w0 hint0).symm
    rw [heq]
    exact hW_conv.integral_mem hW_closed (Filter.Eventually.of_forall hmem0) hint0
  have hwTildeLoo_mem : ∀ i : Fin (n + 2), wTildeLoo i ∈ W := by
    intro i
    let w0 : Bag (n + 1) × ℝ → B :=
      fun q ↦ A.run q.1.length (subsampleDataset (leaveOneOut D i) q.1) q.2
    have hm0 : Measurable w0 := measurable_run_bagSeed_banach A (leaveOneOut D i)
    have hmem0 : ∀ q, w0 q ∈ W :=
      fun q ↦ hAW q.1.length (subsampleDataset (leaveOneOut D i) q.1) q.2
    obtain ⟨w₀, hw₀⟩ := hW_ne
    have hint0 : Integrable w0 ((Q n).prod seedMeasure) :=
      Integrable.of_bound hm0.aestronglyMeasurable (R + ‖w₀‖)
        (Filter.Eventually.of_forall fun q ↦ by
          calc ‖w0 q‖ = ‖(w0 q - w₀) + w₀‖ := by abel_nf
            _ ≤ ‖w0 q - w₀‖ + ‖w₀‖ := norm_add_le _ _
            _ ≤ R + ‖w₀‖ := by linarith [hdiam _ (hmem0 q) w₀ hw₀])
    have heq : wTildeLoo i = ∫ q, w0 q ∂((Q n).prod seedMeasure) := (integral_prod w0 hint0).symm
    rw [heq]
    exact hW_conv.integral_mem hW_closed (Filter.Eventually.of_forall hmem0) hint0
  have h_err_full :
      ∫ ω₁ : Fin B_bags → Bag (n + 2) × ℝ, ‖baggedEstimate A D B_bags ω₁ - wTilde‖ ^ 2 ∂P_full ≤
        2 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 2 * ρ ^ 2 :=
    baggedEstimate_banach_l2_error_le hW_ne hW_closed hW_conv hAW hK happrox D hB
  have h_err_loo : ∀ i : Fin (n + 2),
      ∫ ω₂ : Fin B_bags → Bag (n + 1) × ℝ,
          ‖baggedEstimate A (leaveOneOut D i) B_bags ω₂ - wTildeLoo i‖ ^ 2 ∂P_loo ≤
        2 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 2 * ρ ^ 2 := fun i ↦
    baggedEstimate_banach_l2_error_le hW_ne hW_closed hW_conv hAW hK happrox (leaveOneOut D i) hB
  have h_term_i : ∀ i : Fin (n + 2),
      ∫ ω : (Fin B_bags → Bag (n + 2) × ℝ) × (Fin B_bags → Bag (n + 1) × ℝ),
          ‖baggedEstimate A D B_bags ω.1 -
            baggedEstimate A (leaveOneOut D i) B_bags ω.2‖ ^ 2 ∂P_pair ≤
        (1 + ε) * ‖wTilde - wTildeLoo i‖ ^ 2 +
          (1 + ε⁻¹) * (8 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 8 * ρ ^ 2) := by
    intro i
    let U : (Fin B_bags → Bag (n + 2) × ℝ) × (Fin B_bags → Bag (n + 1) × ℝ) → B :=
      fun ω ↦ baggedEstimate A D B_bags ω.1 - wTilde
    let V : (Fin B_bags → Bag (n + 2) × ℝ) × (Fin B_bags → Bag (n + 1) × ℝ) → B :=
      fun ω ↦ baggedEstimate A (leaveOneOut D i) B_bags ω.2 - wTildeLoo i
    let c : B := wTilde - wTildeLoo i
    have hU_bnd : ∀ ω, ‖U ω‖ ≤ R := fun ω ↦ hdiam _ (h_bag_mem D ω.1) _ hwTilde_mem
    have hV_bnd : ∀ ω, ‖V ω‖ ≤ R := fun ω ↦
      hdiam _ (h_bag_mem (leaveOneOut D i) ω.2) _ (hwTildeLoo_mem i)
    have hU_meas : Measurable U := ((h_bag_meas D).comp measurable_fst).sub measurable_const
    have hV_meas : Measurable V :=
      ((h_bag_meas (leaveOneOut D i)).comp measurable_snd).sub measurable_const
    have hLHS_int :
        Integrable (fun ω : (Fin B_bags → Bag (n + 2) × ℝ) × (Fin B_bags → Bag (n + 1) × ℝ) ↦
          ‖baggedEstimate A D B_bags ω.1 -
            baggedEstimate A (leaveOneOut D i) B_bags ω.2‖ ^ 2) P_pair :=
      Integrable.of_bound
        ((((h_bag_meas D).comp measurable_fst).sub
          ((h_bag_meas (leaveOneOut D i)).comp measurable_snd)).norm.pow_const
            2).aestronglyMeasurable
        (R ^ 2) (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hdiam _ (h_bag_mem D ω.1) _ (h_bag_mem (leaveOneOut D i) ω.2)) 2)
    have hU2_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P_pair :=
      Integrable.of_bound (hU_meas.norm.pow_const 2).aestronglyMeasurable (R ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hU_bnd ω) 2)
    have hV2_int : Integrable (fun ω ↦ ‖V ω‖ ^ 2) P_pair :=
      Integrable.of_bound (hV_meas.norm.pow_const 2).aestronglyMeasurable (R ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hV_bnd ω) 2)
    have h_pt_amgm :
        ∀ ω : (Fin B_bags → Bag (n + 2) × ℝ) × (Fin B_bags → Bag (n + 1) × ℝ),
          ‖baggedEstimate A D B_bags ω.1 -
              baggedEstimate A (leaveOneOut D i) B_bags ω.2‖ ^ 2 ≤
            (1 + ε) * ‖c‖ ^ 2 +
              (2 * (1 + ε⁻¹) * ‖U ω‖ ^ 2 + 2 * (1 + ε⁻¹) * ‖V ω‖ ^ 2) := by
      intro ω
      have hdecomp :
          baggedEstimate A D B_bags ω.1 -
              baggedEstimate A (leaveOneOut D i) B_bags ω.2 = c + (U ω - V ω) := by
        dsimp [U, V, c]; abel
      have htri1 :
          ‖baggedEstimate A D B_bags ω.1 -
              baggedEstimate A (leaveOneOut D i) B_bags ω.2‖ ≤
            ‖c‖ + ‖U ω - V ω‖ := by
        rw [hdecomp]; exact norm_add_le _ _
      have hsq1 :
          ‖baggedEstimate A D B_bags ω.1 -
              baggedEstimate A (leaveOneOut D i) B_bags ω.2‖ ^ 2 ≤
            (‖c‖ + ‖U ω - V ω‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri1 2
      have h_young :
          2 * ‖c‖ * ‖U ω - V ω‖ ≤ ε * ‖c‖ ^ 2 + ε⁻¹ * ‖U ω - V ω‖ ^ 2 := by
        have hsq_y : 0 ≤ (Real.sqrt ε * ‖c‖ - (Real.sqrt ε)⁻¹ * ‖U ω - V ω‖) ^ 2 := sq_nonneg _
        have hsqrt_ne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        have hid :
            (Real.sqrt ε * ‖c‖ - (Real.sqrt ε)⁻¹ * ‖U ω - V ω‖) ^ 2 =
              ε * ‖c‖ ^ 2 + ε⁻¹ * ‖U ω - V ω‖ ^ 2 - 2 * ‖c‖ * ‖U ω - V ω‖ := by
          have hs1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
          have hs2 : ((Real.sqrt ε)⁻¹) ^ 2 = ε⁻¹ := by rw [inv_pow, hs1]
          calc (Real.sqrt ε * ‖c‖ - (Real.sqrt ε)⁻¹ * ‖U ω - V ω‖) ^ 2
              = (Real.sqrt ε ^ 2) * ‖c‖ ^ 2 + (((Real.sqrt ε)⁻¹) ^ 2) * ‖U ω - V ω‖ ^ 2 -
                  2 * (Real.sqrt ε * (Real.sqrt ε)⁻¹) * ‖c‖ * ‖U ω - V ω‖ := by ring
            _ = ε * ‖c‖ ^ 2 + ε⁻¹ * ‖U ω - V ω‖ ^ 2 - 2 * ‖c‖ * ‖U ω - V ω‖ := by
                rw [hs1, hs2, mul_inv_cancel₀ hsqrt_ne, mul_one]
        linarith
      have htri2 : ‖U ω - V ω‖ ^ 2 ≤ 2 * ‖U ω‖ ^ 2 + 2 * ‖V ω‖ ^ 2 := by
        have htr := norm_sub_le (U ω) (V ω)
        nlinarith [norm_nonneg (U ω - V ω), norm_nonneg (U ω), norm_nonneg (V ω),
          sq_nonneg (‖U ω‖ - ‖V ω‖)]
      have h1eps_pos : 0 < 1 + ε⁻¹ := by positivity
      nlinarith
    have hRHS_int :
        Integrable (fun ω ↦
          (1 + ε) * ‖c‖ ^ 2 + (2 * (1 + ε⁻¹) * ‖U ω‖ ^ 2 + 2 * (1 + ε⁻¹) * ‖V ω‖ ^ 2)) P_pair :=
      (integrable_const _).add ((hU2_int.const_mul _).add (hV2_int.const_mul _))
    have hU2_pair : ∫ ω, ‖U ω‖ ^ 2 ∂P_pair =
        ∫ ω₁, ‖baggedEstimate A D B_bags ω₁ - wTilde‖ ^ 2 ∂P_full := by
      rw [integral_prod _ hU2_int]
      simp [U, integral_const, probReal_univ]
    have hV2_pair : ∫ ω, ‖V ω‖ ^ 2 ∂P_pair =
        ∫ ω₂, ‖baggedEstimate A (leaveOneOut D i) B_bags ω₂ - wTildeLoo i‖ ^ 2 ∂P_loo := by
      rw [integral_prod _ hV2_int]
      simp [V, integral_const, probReal_univ]
    refine (integral_mono hLHS_int hRHS_int h_pt_amgm).trans ?_
    have hadd1 := integral_add (integrable_const ((1 + ε) * ‖c‖ ^ 2))
      ((hU2_int.const_mul (2 * (1 + ε⁻¹))).add (hV2_int.const_mul (2 * (1 + ε⁻¹))))
    have hadd2 := integral_add (hU2_int.const_mul (2 * (1 + ε⁻¹)))
      (hV2_int.const_mul (2 * (1 + ε⁻¹)))
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hadd1, hadd2, integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_const_mul, integral_const_mul, hU2_pair, hV2_pair]
    have h1eps_nonneg : 0 ≤ 1 + ε⁻¹ := by positivity
    have hsum_errs :
        2 * (1 + ε⁻¹) * ∫ ω₁, ‖baggedEstimate A D B_bags ω₁ - wTilde‖ ^ 2 ∂P_full +
          2 * (1 + ε⁻¹) *
            ∫ ω₂, ‖baggedEstimate A (leaveOneOut D i) B_bags ω₂ - wTildeLoo i‖ ^ 2 ∂P_loo ≤
        (1 + ε⁻¹) * (8 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 8 * ρ ^ 2) := by
      have h_alg :
          2 * (1 + ε⁻¹) * (2 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 2 * ρ ^ 2) +
            2 * (1 + ε⁻¹) * (2 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 2 * ρ ^ 2) =
          (1 + ε⁻¹) * (8 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 8 * ρ ^ 2) := by ring
      nlinarith [h_err_full, h_err_loo i]
    dsimp [c]
    linarith
  have h_ban := thm_banach hBarber A hW_ne hW_closed hW_conv hAW hK happrox n hQ
    (D : Fin (n + 1 + 1) → 𝒵)
  have h_ban_rew :
      ((n + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 2), ‖wTilde - wTildeLoo i‖ ^ 2 ≤ betaDerandSq := by
    have hn_cast : ((n + 1 + 1 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) := by norm_cast
    simpa [derandomizedBaggedAlgorithm_run_succ, dist_eq_norm,
      probReal_univ, wTilde, wTildeLoo, hn_cast, betaDerandSq, p] using h_ban
  have hn2_ne : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  calc ((n + 2 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 2),
            ∫ ω : (Fin B_bags → Bag (n + 2) × ℝ) × (Fin B_bags → Bag (n + 1) × ℝ),
              ‖baggedEstimate A D B_bags ω.1 -
                baggedEstimate A (leaveOneOut D i) B_bags ω.2‖ ^ 2 ∂P_pair
      ≤ ((n + 2 : ℕ) : ℝ)⁻¹ *
          ∑ i : Fin (n + 2),
            ((1 + ε) * ‖wTilde - wTildeLoo i‖ ^ 2 +
              (1 + ε⁻¹) * (8 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 8 * ρ ^ 2)) := by
        gcongr with i _
        exact h_term_i i
    _ = (1 + ε) * (((n + 2 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 2), ‖wTilde - wTildeLoo i‖ ^ 2) +
          (1 + ε⁻¹) * (8 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 8 * ρ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, mul_add]
        congr 1
        · ring
        · field_simp [hn2_ne]
    _ ≤ (1 + ε) * betaDerandSq +
          (1 + ε⁻¹) * (8 * (K : ℝ) * R ^ 2 / (B_bags : ℝ) + 8 * ρ ^ 2) := by
        have h1e_nonneg : 0 ≤ 1 + ε := by positivity
        gcongr

end BanachFiniteBagging

end Papers.arxiv_2405_09511
