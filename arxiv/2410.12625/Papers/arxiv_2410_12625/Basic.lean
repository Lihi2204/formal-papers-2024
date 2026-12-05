module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio López-Ureña, "Activation functions
   enabling the addition of neurons and layers without altering outcomes", arXiv:2410.12625,
   https://arxiv.org/abs/2410.12625, DOI: https://doi.org/10.1016/j.cam.2025.116730. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.Constructions
public import TauCeti.Geometry.Neuromanifold.Activation
public import TauCeti.Geometry.Neuromanifold.Dense

/-!
# Refinable Activation Functions, Summing the Identity, and MLP Layer Operators

This module formalizes the foundational definitions and examples of
*Activation functions enabling the addition of neurons and layers without altering outcomes*
(`arXiv:2410.12625`):
1. Refinable scalar activation functions (`IsRefinableWith`, `IsRefinable`), the linear identity
   benchmark (`isRefinableWith_id`), and non-refinability of `t ↦ |t| + t ^ 2`
   (`not_isRefinable_abs_add_sq`).
2. Activation functions that sum the identity on an interval containing `0` in its interior
   (`SumsIdentityWith`, `SumsIdentityOn`), linear identity benchmarks (`sumsIdentityWith_id`,
   `sumsIdentityWith_id_Icc`), and non-identity-summing of ReLU (`not_sumsIdentityOn_relu`).
3. The activation function `associatedActivation d φ` associated to a compactly supported refinable
   generator `φ : ℝ → ℝ`.
4. The single-layer multilayer perceptron operator `layerOp` realized over
   `TauCeti.Neuromanifold.dense` and `TauCeti.Neuromanifold.activation`.

## Main declarations

- **Refinable activation functions**:
  `Papers.arxiv_2410_12625.IsRefinableWith`, `Papers.arxiv_2410_12625.IsRefinable`,
  `Papers.arxiv_2410_12625.isRefinableWith_id`, `Papers.arxiv_2410_12625.isRefinable_id`,
  `Papers.arxiv_2410_12625.not_isRefinable_abs_add_sq`.
- **Summing the identity and associated activations**:
  `Papers.arxiv_2410_12625.SumsIdentityWith`, `Papers.arxiv_2410_12625.SumsIdentityOn`,
  `Papers.arxiv_2410_12625.sumsIdentityWith_id`, `Papers.arxiv_2410_12625.sumsIdentityOn_id`,
  `Papers.arxiv_2410_12625.sumsIdentityWith_id_Icc`,
  `Papers.arxiv_2410_12625.sumsIdentityOn_id_Icc`,
  `Papers.arxiv_2410_12625.not_sumsIdentityOn_relu`,
  `Papers.arxiv_2410_12625.associatedActivation`.
- **Single-layer MLP operator**:
  `Papers.arxiv_2410_12625.layerOp`, `Papers.arxiv_2410_12625.layerOp_apply`,
  `Papers.arxiv_2410_12625.layerOp_apply_sum`, `Papers.arxiv_2410_12625.layerOp_id_eq_dense`,
  `Papers.arxiv_2410_12625.layerOp_eq_compose`.

## Source correspondence

From `refinable_NN.tex` (`arXiv:2410.12625`):
- Section 1 (`\label{def_refinable}`, linear identity example):
  `IsRefinableWith`, `IsRefinable`, `isRefinableWith_id`, `isRefinable_id`,
  `not_isRefinable_abs_add_sq`.
- Section 1:
  `SumsIdentityWith`, `SumsIdentityOn`, `sumsIdentityWith_id`, `sumsIdentityWith_id_Icc`,
  `not_sumsIdentityOn_relu`.
- Section 1 (MLP layer equation): `layerOp`, `layerOp_apply`, `layerOp_apply_sum`,
  `layerOp_id_eq_dense`, `layerOp_eq_compose`.
- Section 3.1:
  `associatedActivation`, `associatedActivation_def`, `associatedActivation_apply`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12625

open Matrix TauCeti.Neuromanifold

/-! ### Refinable Activation Functions -/

section Refinable

/-- A scalar function `σ : ℝ → ℝ` is refinable with positive mask length `A`, shift `τ : ℝ`, and
coefficients `a : Fin A → ℝ` if `1 ≤ A` and `σ t = ∑ l : Fin A, a l * σ (2 * t + τ - l)` holds
for every `t : ℝ`. -/
def IsRefinableWith (σ : ℝ → ℝ) (A : ℕ) (τ : ℝ) (a : Fin A → ℝ) : Prop :=
  1 ≤ A ∧ ∀ t : ℝ, σ t = ∑ l : Fin A, a l * σ (2 * t + τ - (l : ℕ))

theorem isRefinableWith_def (σ : ℝ → ℝ) (A : ℕ) (τ : ℝ) (a : Fin A → ℝ) :
    IsRefinableWith σ A τ a =
      (1 ≤ A ∧ ∀ t : ℝ, σ t = ∑ l : Fin A, a l * σ (2 * t + τ - (l : ℕ))) := rfl

@[simp, grind =]
theorem isRefinableWith_iff {σ : ℝ → ℝ} {A : ℕ} {τ : ℝ} {a : Fin A → ℝ} :
    IsRefinableWith σ A τ a ↔
      1 ≤ A ∧ ∀ t : ℝ, σ t = ∑ l : Fin A, a l * σ (2 * t + τ - (l : ℕ)) := Iff.rfl

/-- Extract the positivity bound `1 ≤ A` from `IsRefinableWith σ A τ a`. -/
theorem IsRefinableWith.one_le {σ : ℝ → ℝ} {A : ℕ} {τ : ℝ} {a : Fin A → ℝ}
    (h : IsRefinableWith σ A τ a) : 1 ≤ A := h.1

/-- Evaluate the two-scale refinement identity at `t : ℝ`. -/
theorem IsRefinableWith.eq_sum {σ : ℝ → ℝ} {A : ℕ} {τ : ℝ} {a : Fin A → ℝ}
    (h : IsRefinableWith σ A τ a) (t : ℝ) :
    σ t = ∑ l : Fin A, a l * σ (2 * t + τ - (l : ℕ)) := h.2 t

/-- A scalar function `σ : ℝ → ℝ` is refinable if it satisfies `IsRefinableWith σ A τ a` for some
positive mask length `A`, shift `τ : ℝ`, and coefficient tuple `a : Fin A → ℝ`. -/
def IsRefinable (σ : ℝ → ℝ) : Prop :=
  ∃ (A : ℕ) (τ : ℝ) (a : Fin A → ℝ), IsRefinableWith σ A τ a

theorem isRefinable_def (σ : ℝ → ℝ) :
    IsRefinable σ = ∃ (A : ℕ) (τ : ℝ) (a : Fin A → ℝ), IsRefinableWith σ A τ a := rfl

@[simp, grind =]
theorem isRefinable_iff {σ : ℝ → ℝ} :
    IsRefinable σ ↔ ∃ (A : ℕ) (τ : ℝ) (a : Fin A → ℝ), IsRefinableWith σ A τ a := Iff.rfl

/-- An explicit refinement witness implies `IsRefinable`. -/
theorem IsRefinableWith.isRefinable {σ : ℝ → ℝ} {A : ℕ} {τ : ℝ} {a : Fin A → ℝ}
    (h : IsRefinableWith σ A τ a) : IsRefinable σ := ⟨A, τ, a, h⟩

private lemma two_mul_sum_fin_natCast (A : ℕ) :
    2 * (∑ l : Fin A, ((l : ℕ) : ℝ)) = (A : ℝ) * ((A : ℝ) - 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) A]
  induction A with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- For every `A ≥ 1`, the linear identity activation `id : ℝ → ℝ` is refinable with shift
`(A - 1) / 2` and uniform coefficients `1 / (2 * A)`. -/
theorem isRefinableWith_id {A : ℕ} (hA : 1 ≤ A) :
    IsRefinableWith id A (((A : ℝ) - 1) / 2) (fun _ ↦ 1 / (2 * (A : ℝ))) := by
  refine ⟨hA, fun t ↦ ?_⟩
  have hA_ne : (A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum := two_mul_sum_fin_natCast A
  change t = ∑ l : Fin A, (1 / (2 * (A : ℝ))) * (2 * t + ((A : ℝ) - 1) / 2 - (l : ℕ))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  linarith

/-- The linear identity function `id : ℝ → ℝ` is refinable. -/
theorem isRefinable_id : IsRefinable id := (isRefinableWith_id le_rfl).isRefinable

private def absAddSq (t : ℝ) : ℝ := |t| + t ^ 2

private def secondDiff (g : ℝ → ℝ) (x ε : ℝ) : ℝ := g (x + ε) + g (x - ε) - 2 * g x

private lemma secondDiff_absAddSq_zero {ε : ℝ} (hε : 0 ≤ ε) :
    secondDiff absAddSq 0 ε = 2 * ε + 2 * ε ^ 2 := by
  simp only [secondDiff, absAddSq, zero_add, zero_sub, abs_zero, abs_neg, abs_of_nonneg hε]; ring

private lemma secondDiff_absAddSq_of_le_abs {x ε : ℝ} (hε : 0 ≤ ε) (hx : ε ≤ |x|) :
    secondDiff absAddSq x ε = 2 * ε ^ 2 := by
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [abs_of_nonneg hx0] at hx
    simp only [secondDiff, absAddSq, abs_of_nonneg hx0,
      abs_of_nonneg (show 0 ≤ x + ε by linarith), abs_of_nonneg (show 0 ≤ x - ε by linarith)]
    ring
  · rw [abs_of_neg hx0] at hx
    simp only [secondDiff, absAddSq, abs_of_neg hx0,
      abs_of_nonpos (show x + ε ≤ 0 by linarith), abs_of_nonpos (show x - ε ≤ 0 by linarith)]
    ring

private lemma secondDiff_refinable {σ : ℝ → ℝ} {A : ℕ} {τ : ℝ} {a : Fin A → ℝ}
    (h : IsRefinableWith σ A τ a) (x ε : ℝ) :
    secondDiff σ x ε = ∑ l : Fin A, a l * secondDiff σ (2 * x + τ - (l : ℕ)) (2 * ε) := by
  simp only [secondDiff]
  rw [h.eq_sum (x + ε), h.eq_sum (x - ε), h.eq_sum x,
    ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h1 : 2 * (x + ε) + τ - (l : ℕ) = 2 * x + τ - (l : ℕ) + 2 * ε := by ring
  have h2 : 2 * (x - ε) + τ - (l : ℕ) = 2 * x + τ - (l : ℕ) - 2 * ε := by ring
  rw [h1, h2]; ring

/-- The function `t ↦ |t| + t ^ 2` is not refinable: its unique corner at `0` forces every active
refinement shift to satisfy `l = τ`, while the inhomogeneous sum `|t| + t ^ 2` cannot be a scalar
multiple of `|2 * t| + (2 * t) ^ 2`. -/
theorem not_isRefinable_abs_add_sq : ¬ IsRefinable (fun t : ℝ ↦ |t| + t ^ 2) := by
  rintro ⟨A, τ, a, h⟩
  change IsRefinableWith absAddSq A τ a at h
  have ha_zero : ∀ l₁ : Fin A, ((l₁ : ℕ) : ℝ) ≠ τ → a l₁ = 0 := by
    intro l₁ hl₁
    set x₁ : ℝ := (((l₁ : ℕ) : ℝ) - τ) / 2
    have hx₁_abs : 0 < |x₁| := abs_pos.mpr (by
      simp only [x₁, ne_eq, div_eq_zero_iff, sub_eq_zero, OfNat.ofNat_ne_zero, or_false]
      exact hl₁)
    set δ : ℝ := min (1 / 2) |x₁|
    have hδ_pos : 0 < δ := lt_min (by norm_num) hx₁_abs
    have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_x₁ : δ ≤ |x₁| := min_le_right _ _
    have hquad : ∀ ε : ℝ, 0 ≤ ε → ε ≤ δ →
        2 * ε ^ 2 = 4 * a l₁ * ε + (∑ l : Fin A, 8 * a l) * ε ^ 2 := by
      intro ε hε0 hεδ
      have hlhs := secondDiff_absAddSq_of_le_abs hε0 (hεδ.trans hδ_x₁)
      have hrhs := secondDiff_refinable h x₁ ε
      rw [hlhs] at hrhs
      calc
        2 * ε ^ 2 = ∑ l : Fin A,
            ((if l = l₁ then 4 * a l * ε else 0) + 8 * a l * ε ^ 2) := by
          rw [hrhs]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          have hshift : 2 * x₁ + τ - (l : ℕ) = ((l₁ : ℕ) : ℝ) - (l : ℕ) := by simp only [x₁]; ring
          rw [hshift]
          by_cases hll : l = l₁
          · subst hll
            simp only [sub_self, secondDiff_absAddSq_zero (by linarith : 0 ≤ 2 * ε), ↓reduceIte]
            ring
          · have hge1 : (1 : ℝ) ≤ |((l₁ : ℕ) : ℝ) - (l : ℕ)| := by
              rcases lt_trichotomy (l₁ : ℕ) (l : ℕ) with hlt | heq | hgt
              · have hc : ((l₁ : ℕ) : ℝ) + 1 ≤ (l : ℕ) := by exact_mod_cast hlt
                rw [abs_of_nonpos (by linarith)]; linarith
              · exact absurd (Fin.ext heq.symm) hll
              · have hc : ((l : ℕ) : ℝ) + 1 ≤ (l₁ : ℕ) := by exact_mod_cast hgt
                rw [abs_of_nonneg (by linarith)]; linarith
            simp only [secondDiff_absAddSq_of_le_abs (by linarith) (by linarith : 2 * ε ≤ _), hll,
              ↓reduceIte]
            ring
        _ = 4 * a l₁ * ε + (∑ l : Fin A, 8 * a l) * ε ^ 2 := by
          rw [Finset.sum_add_distrib]; simp [Finset.sum_mul]
    have h1 := hquad δ hδ_pos.le le_rfl
    have h2 := hquad (δ / 2) (by linarith) (by linarith)
    nlinarith
  have hscale : ∀ t : ℝ, absAddSq t = (∑ l : Fin A, a l) * absAddSq (2 * t) := by
    intro t
    rw [h.eq_sum t, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : ((l : ℕ) : ℝ) = τ
    · rw [hl]; ring_nf
    · simp [ha_zero l hl]
  have h_one := hscale 1
  have h_two := hscale 2
  simp only [absAddSq] at h_one h_two
  norm_num at h_one h_two
  linarith

end Refinable

/-! ### Activation Functions that Sum the Identity and Associated Activations -/

section SumsIdentity

/-- A scalar function `σ : ℝ → ℝ` sums the identity on `I : Set ℝ` with `B : ℕ` shifts and offset
`μ : ℝ` if `I` is an order-connected interval containing `0` in its interior, `1 ≤ B`, and
`t = ∑ l : Fin B, σ (t + μ - l)` holds for every `t ∈ I`. -/
def SumsIdentityWith (σ : ℝ → ℝ) (I : Set ℝ) (B : ℕ) (μ : ℝ) : Prop :=
  Set.OrdConnected I ∧ (0 : ℝ) ∈ interior I ∧ 1 ≤ B ∧
    ∀ t ∈ I, t = ∑ l : Fin B, σ (t + μ - (l : ℕ))

theorem sumsIdentityWith_def (σ : ℝ → ℝ) (I : Set ℝ) (B : ℕ) (μ : ℝ) :
    SumsIdentityWith σ I B μ =
      (Set.OrdConnected I ∧ (0 : ℝ) ∈ interior I ∧ 1 ≤ B ∧
        ∀ t ∈ I, t = ∑ l : Fin B, σ (t + μ - (l : ℕ))) := rfl

@[simp, grind =]
theorem sumsIdentityWith_iff {σ : ℝ → ℝ} {I : Set ℝ} {B : ℕ} {μ : ℝ} :
    SumsIdentityWith σ I B μ ↔
      Set.OrdConnected I ∧ (0 : ℝ) ∈ interior I ∧ 1 ≤ B ∧
        ∀ t ∈ I, t = ∑ l : Fin B, σ (t + μ - (l : ℕ)) := Iff.rfl

/-- Extract order-connectedness of `I` from `SumsIdentityWith σ I B μ`. -/
theorem SumsIdentityWith.ordConnected {σ : ℝ → ℝ} {I : Set ℝ} {B : ℕ} {μ : ℝ}
    (h : SumsIdentityWith σ I B μ) : Set.OrdConnected I := h.1

/-- Extract `(0 : ℝ) ∈ interior I` from `SumsIdentityWith σ I B μ`. -/
theorem SumsIdentityWith.zero_mem_interior {σ : ℝ → ℝ} {I : Set ℝ} {B : ℕ} {μ : ℝ}
    (h : SumsIdentityWith σ I B μ) : (0 : ℝ) ∈ interior I := h.2.1

/-- Extract `1 ≤ B` from `SumsIdentityWith σ I B μ`. -/
theorem SumsIdentityWith.one_le {σ : ℝ → ℝ} {I : Set ℝ} {B : ℕ} {μ : ℝ}
    (h : SumsIdentityWith σ I B μ) : 1 ≤ B := h.2.2.1

/-- Evaluate the identity-summing equation at `t ∈ I`. -/
theorem SumsIdentityWith.eq_sum {σ : ℝ → ℝ} {I : Set ℝ} {B : ℕ} {μ : ℝ}
    (h : SumsIdentityWith σ I B μ) {t : ℝ} (ht : t ∈ I) :
    t = ∑ l : Fin B, σ (t + μ - (l : ℕ)) := h.2.2.2 t ht

/-- Because `0 ∈ interior I`, there exists `δ > 0` such that `(-δ, δ) ⊆ I`. -/
theorem SumsIdentityWith.exists_Ioo_subset {σ : ℝ → ℝ} {I : Set ℝ} {B : ℕ} {μ : ℝ}
    (h : SumsIdentityWith σ I B μ) : ∃ δ > 0, Set.Ioo (-δ) δ ⊆ I := by
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h.zero_mem_interior)
  refine ⟨δ, hδ, fun x hx ↦ hball ?_⟩
  rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]

/-- A scalar function `σ : ℝ → ℝ` sums the identity on `I : Set ℝ` if `SumsIdentityWith σ I B μ`
holds for some `B : ℕ` and `μ : ℝ`. -/
def SumsIdentityOn (σ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ (B : ℕ) (μ : ℝ), SumsIdentityWith σ I B μ

theorem sumsIdentityOn_def (σ : ℝ → ℝ) (I : Set ℝ) :
    SumsIdentityOn σ I = ∃ (B : ℕ) (μ : ℝ), SumsIdentityWith σ I B μ := rfl

@[simp, grind =]
theorem sumsIdentityOn_iff {σ : ℝ → ℝ} {I : Set ℝ} :
    SumsIdentityOn σ I ↔ ∃ (B : ℕ) (μ : ℝ), SumsIdentityWith σ I B μ := Iff.rfl

/-- An explicit witness `SumsIdentityWith σ I B μ` implies `SumsIdentityOn σ I`. -/
theorem SumsIdentityWith.sumsIdentityOn {σ : ℝ → ℝ} {I : Set ℝ} {B : ℕ} {μ : ℝ}
    (h : SumsIdentityWith σ I B μ) : SumsIdentityOn σ I := ⟨B, μ, h⟩

/-- The identity activation `id : ℝ → ℝ` sums the identity on `Set.univ` with `B = 1` and
`μ = 0`. -/
theorem sumsIdentityWith_id : SumsIdentityWith id Set.univ 1 0 :=
  ⟨Set.ordConnected_univ, by simp, le_rfl, fun _ _ ↦ by simp⟩

/-- The identity activation `id : ℝ → ℝ` sums the identity on `Set.univ`. -/
theorem sumsIdentityOn_id : SumsIdentityOn id Set.univ := sumsIdentityWith_id.sumsIdentityOn

/-- For every `δ > 0`, the identity activation `id : ℝ → ℝ` sums the identity on `[-δ, δ]` with
`B = 1` and `μ = 0`. -/
theorem sumsIdentityWith_id_Icc {δ : ℝ} (hδ : 0 < δ) :
    SumsIdentityWith id (Set.Icc (-δ) δ) 1 0 :=
  ⟨Set.ordConnected_Icc, by rw [interior_Icc]; exact ⟨by linarith, hδ⟩, le_rfl, fun _ _ ↦ by simp⟩

/-- For every `δ > 0`, the identity activation `id : ℝ → ℝ` sums the identity on `[-δ, δ]`. -/
theorem sumsIdentityOn_id_Icc {δ : ℝ} (hδ : 0 < δ) :
    SumsIdentityOn id (Set.Icc (-δ) δ) := (sumsIdentityWith_id_Icc hδ).sumsIdentityOn

/-- The rectified linear unit `t ↦ max 0 t` does not sum the identity on any subset `I ⊆ ℝ`:
every finite sum of shifted copies of `max 0 ·` is nonnegative, whereas `0 ∈ interior I` forces `I`
to contain strictly negative numbers. -/
theorem not_sumsIdentityOn_relu (I : Set ℝ) : ¬ SumsIdentityOn (fun t : ℝ ↦ max 0 t) I := by
  rintro ⟨B, μ, h⟩
  obtain ⟨δ, hδ, hsub⟩ := h.exists_Ioo_subset
  have heq := h.eq_sum (hsub (show -δ / 2 ∈ Set.Ioo (-δ) δ from ⟨by linarith, by linarith⟩))
  have hnonneg : 0 ≤ ∑ l : Fin B, max (0 : ℝ) (-δ / 2 + μ - (l : ℕ)) :=
    Finset.sum_nonneg fun _ _ ↦ le_max_left 0 _
  linarith

/-- Activation function associated to a generator `φ : ℝ → ℝ` of degree parameter `d : ℕ`, given
by `t ↦ -(1 / 2) + ∑' m : ℕ, φ (t + d / 2 - m)`. -/
noncomputable def associatedActivation (d : ℕ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / 2 : ℝ) + ∑' m : ℕ, φ (t + (d : ℝ) / 2 - (m : ℕ))

theorem associatedActivation_def (d : ℕ) (φ : ℝ → ℝ) :
    associatedActivation d φ =
      fun t ↦ -(1 / 2 : ℝ) + ∑' m : ℕ, φ (t + (d : ℝ) / 2 - (m : ℕ)) := rfl

@[simp, grind =]
theorem associatedActivation_apply (d : ℕ) (φ : ℝ → ℝ) (t : ℝ) :
    associatedActivation d φ t = -(1 / 2 : ℝ) + ∑' m : ℕ, φ (t + (d : ℝ) / 2 - (m : ℕ)) := rfl

end SumsIdentity

/-! ### Multilayer Perceptron Single-Layer Operator -/

section LayerOp

/-- Single-layer multilayer perceptron operator `x ↦ σ(W x + b)` from `ℝ^{n₀}` to `ℝ^{n₁}`,
realized via `TauCeti.Neuromanifold.dense` followed by `TauCeti.Neuromanifold.activation`. -/
def layerOp {n₀ n₁ : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (x : Fin n₀ → ℝ) : Fin n₁ → ℝ :=
  TauCeti.Neuromanifold.activation σ () (TauCeti.Neuromanifold.dense (W, b) x)

theorem layerOp_def {n₀ n₁ : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (x : Fin n₀ → ℝ) :
    layerOp σ W b x =
      TauCeti.Neuromanifold.activation σ () (TauCeti.Neuromanifold.dense (W, b) x) := rfl

/-- Realization of `layerOp σ W b` as an instance of `TauCeti.Neuromanifold.compose`. -/
theorem layerOp_eq_compose {n₀ n₁ : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) :
    layerOp σ W b =
      TauCeti.Neuromanifold.compose TauCeti.Neuromanifold.dense
        (TauCeti.Neuromanifold.activation σ) ((W, b), ()) := by
  funext x; rw [compose_apply_apply, layerOp_def]

@[simp, grind =]
theorem layerOp_apply {n₀ n₁ : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (x : Fin n₀ → ℝ) (i : Fin n₁) :
    layerOp σ W b x i = σ ((W *ᵥ x) i + b i) := by
  rw [layerOp_def, activation_apply, dense_apply, Pi.add_apply]

/-- Coordinatewise expansion `layerOp σ W b x i = σ (∑ j, W i j * x j + b i)`. -/
theorem layerOp_apply_sum {n₀ n₁ : ℕ} (σ : ℝ → ℝ) (W : Matrix (Fin n₁) (Fin n₀) ℝ)
    (b : Fin n₁ → ℝ) (x : Fin n₀ → ℝ) (i : Fin n₁) :
    layerOp σ W b x i = σ (∑ j : Fin n₀, W i j * x j + b i) := by
  rw [layerOp_def, activation_apply, dense_apply_apply]

/-- With the identity activation `id`, `layerOp` reduces to the affine layer `dense (W, b)`. -/
@[simp, grind =]
theorem layerOp_id_eq_dense {n₀ n₁ : ℕ} (W : Matrix (Fin n₁) (Fin n₀) ℝ) (b : Fin n₁ → ℝ) :
    layerOp id W b = TauCeti.Neuromanifold.dense (W, b) := by
  funext x; rw [layerOp_def, activation_id]; rfl

end LayerOp

end Papers.arxiv_2410_12625
