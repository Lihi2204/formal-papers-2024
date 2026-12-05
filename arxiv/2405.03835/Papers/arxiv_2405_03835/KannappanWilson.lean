module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Aserrar, Elhoucien Elqorachi,
   "Kannappan-Wilson and Van Vleck-Wilson functional equations on semigroups",
   arXiv:2405.03835 (v1), https://arxiv.org/abs/2405.03835,
   DOI: https://doi.org/10.1007/s10474-024-01433-y. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_03835.Defs
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Kannappan–Wilson Functional Equations on Semigroups

Formalizes Section 3 (*Kannappan-Wilson functional equations*) of Youssef Aserrar and Elhoucien
Elqorachi, *Kannappan-Wilson and Van Vleck-Wilson functional equations on semigroups*
(`arXiv:2405.03835v1`, `revised1.tex` lines 203–444, DOI `10.1007/s10474-024-01433-y`), verified
under standard Lean axioms.

## Main declarations

- `KannappanVanVleck.kannappanWilson_integral_factorization`,
  `KannappanVanVleck.kannappanWilson_leftIntegral_ne_zero`,
  `KannappanVanVleck.kannappanWilson_normalized_wilson`,
  `KannappanVanVleck.kannappanWilson_leftIntegral_eq_smul`: structural identities and reduction to
  `FunctionalEquation.IsSemigroupWilson` for `IsKannappanWilsonEq`.
- `KannappanVanVleck.kannappanWilson_classification`, `KannappanVanVleck.kannappanWilson_abelian`:
  four-family classification and abelianity for `IsKannappanWilsonEq`.
- `KannappanVanVleck.kannappanWilsonPoint_classification`,
  `KannappanVanVleck.kannappanWilsonPoint_abelian`: central-shift equation
  `IsKannappanWilsonPointEq`.
- `KannappanVanVleck.kannappanWilsonPoint_zero_rhs_vanishes_on_right_ideal`,
  `KannappanVanVleck.kannappanWilsonPoint_zero_rhs_vanishes_on_center_mul_of_regular`,
  `KannappanVanVleck.kannappanWilsonPoint_zero_rhs_nonvanishing_counterexample`: `g = 0` behavior.
- `KannappanVanVleck.jensen_classification`, `KannappanVanVleck.jensen_abelian`,
  `KannappanVanVleck.jensen_nonzero_additive_counterexample`: Jensen variant `IsJensenEq`.
- `KannappanVanVleck.symmetrized_classification`, `KannappanVanVleck.symmetrized_abelian`:
  symmetrized equation `IsSymmetrizedEq`.
- `KannappanVanVleck.kannappanWilson_witnesses_on_testSemigroup`: nonzero witnesses on
  `TestSemigroup` for families (2), (3), and (4) with a two-point central Dirac complex measure.

## Source correspondence

- Lemma 3.1: `kannappanWilson_integral_factorization`,
  `kannappanWilson_leftIntegral_ne_zero`, `kannappanWilson_normalized_wilson`,
  `kannappanWilson_leftIntegral_eq_smul`.
- Theorem 3.2: `kannappanWilson_classification`, `kannappanWilson_abelian`.
- Theorem 3.3: `kannappanWilsonPoint_classification`,
  `kannappanWilsonPoint_abelian`.
- Remark 3.4: `kannappanWilsonPoint_zero_rhs_vanishes_on_right_ideal`,
  `kannappanWilsonPoint_zero_rhs_vanishes_on_center_mul_of_regular`,
  `kannappanWilsonPoint_zero_rhs_nonvanishing_counterexample`.
- Corollary 3.5: `jensen_classification`, `jensen_abelian`,
  `jensen_nonzero_additive_counterexample`.
- Corollary 3.6: `symmetrized_classification`, `symmetrized_abelian`.

## Formalization Notes

- Corollary 3.5 (`\label{co1}`, `revised1.tex` lines 421–431, `arXiv:2405.03835v1`) states that
  every solution `f` of `\eqref{jen}` has the form `f = γ₁ + A` with `A` a *non-zero* additive
  function satisfying `A ∘ σ = -A` and `A(z₀) = 0`, overlooking family (1) (`f = 0`) and family (2)
  (`f = γ₁ ≠ 0` with `m = 1`) of Theorem 3.3 when setting `g = 1`. Constant solutions `f = γ₁`
  (including `f = 0`) satisfy `IsJensenEq σ z₀ f` and require allowing `A = 0` in
  `jensen_classification`, as confirmed by `jensen_nonzero_additive_counterexample`.
-/

public section

namespace Papers.arxiv_2405_03835.KannappanVanVleck

open _root_.MeasureTheory ContinuousLinearMap

private theorem center_comm {S : Type*} [Semigroup S] {z : S} (hz : z ∈ Set.center S) (x : S) :
    z * x = x * z := (Semigroup.mem_center_iff.mp hz x).symm

private theorem map_mem_center_of_involutive {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {z : S} (hz : z ∈ Set.center S) : σ z ∈ Set.center S := by
  rw [Semigroup.mem_center_iff] at hz ⊢
  intro x
  calc
    x * σ z = σ (σ x) * σ z := by rw [hσ x]
    _ = σ (σ x * z) := (map_mul σ _ _).symm
    _ = σ z * x := by rw [hz (σ x), map_mul, hσ x]

/-- For any solution `(f, g)` of `IsKannappanWilsonEq σ μ f g` with an involutive automorphism `σ`
and a central Dirac complex measure `μ`, the left-translated `μ`-integral of `f` times the
`σ`-symmetrized left-translated `μ`-integral of `g` factors as
`2 * f x * g y * ∫ᵛ s, g s ∂[mul ℝ ℂ; μ]`. -/
theorem kannappanWilson_integral_factorization {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hkw : IsKannappanWilsonEq σ μ f g) (x y : S) :
    (∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) *
        ((∫ᵛ s, g (y * s) ∂[mul ℝ ℂ; μ]) + (∫ᵛ s, g (y * σ s) ∂[mul ℝ ℂ; μ])) =
      2 * f x * g y * (∫ᵛ s, g s ∂[mul ℝ ℂ; μ]) := by
  have hpt : ∀ t ∈ Set.center S, ∀ s ∈ Set.center S,
      f (x * t) * (g (y * s) + g (y * σ s)) = (f (x * y * t) + f (σ y * x * t)) * g s := by
    intro t ht s hs
    have hsσ : σ s ∈ Set.center S := map_mem_center_of_involutive hσ hs
    have hi1 := hkw (x * y * t) s; have hi2 := hkw (σ y * x * t) s
    have hm2 := hkw (x * t) (y * s); have hm3 := hkw (x * t) (y * σ s)
    have hw1 : (x * t) * (y * s) = x * y * t * s := by
      rw [mul_assoc x t, ← mul_assoc t y s, center_comm ht y]; simp only [mul_assoc]
    have hw2 : σ (y * s) * (x * t) = σ s * (σ y * x * t) := by
      rw [map_mul, ← center_comm hsσ (σ y)]; simp only [mul_assoc]
    have hw3 : (x * t) * (y * σ s) = σ s * (x * y * t) := by
      rw [mul_assoc x t, ← mul_assoc t y, center_comm ht y, ← mul_assoc x (y * t),
        ← mul_assoc x y t, ← center_comm hsσ (x * y * t)]
    have hw4 : σ (y * σ s) * (x * t) = σ y * x * t * s := by
      rw [map_mul, hσ s, mul_assoc (σ y) s, center_comm hs (x * t)]; simp only [mul_assoc]
    rw [hw1, hw2] at hm2; rw [hw3, hw4] at hm3
    exact mul_left_cancel₀ two_ne_zero (by linear_combination hi1 + hi2 - hm2 - hm3)
  have hs_eq : ∀ s ∈ Set.center S,
      (∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) * (g (y * s) + g (y * σ s)) =
        (2 * f x * g y) * g s := fun s hs ↦ by
    rw [← MeasureTheory.ComplexMeasure.integral_mul_const,
      hμ.integral_congr_center (fun t ht ↦ hpt t ht s hs),
      MeasureTheory.ComplexMeasure.integral_mul_const, hμ.integral_add, hkw x y]
  rw [← hμ.integral_add, ← VectorMeasure.integral_const_mul, hμ.integral_congr_center hs_eq,
    VectorMeasure.integral_const_mul]

/-- For any solution `(f, g)` of `IsKannappanWilsonEq σ μ f g` with `f ≠ 0` and `g ≠ 0`, the
left-translated `μ`-integral `x ↦ ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]` does not vanish identically. -/
theorem kannappanWilson_leftIntegral_ne_zero {S : Type*} [Mul S] [MeasurableSpace S]
    {σ : S → S} {μ : ComplexMeasure S} {f g : S → ℂ}
    (hkw : IsKannappanWilsonEq σ μ f g) (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) :
    (fun x ↦ ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) ≠ 0 := by
  intro hh0
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf_ne
  obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hg_ne
  have hxy := hkw x₀ y₀
  have h1 : ∫ᵛ t, f (x₀ * y₀ * t) ∂[mul ℝ ℂ; μ] = 0 := congrFun hh0 (x₀ * y₀)
  have h2 : ∫ᵛ t, f (σ y₀ * x₀ * t) ∂[mul ℝ ℂ; μ] = 0 := congrFun hh0 (σ y₀ * x₀)
  rw [h1, h2, add_zero] at hxy
  exact mul_ne_zero (mul_ne_zero two_ne_zero hx₀) hy₀ hxy.symm

/-- When `(f, g)` solves `IsKannappanWilsonEq σ μ f g` with `f ≠ 0` and
`∫ᵛ s, g s ∂[mul ℝ ℂ; μ] ≠ 0`, the normalized functions `F` and `G` satisfy `G ≠ 0` and
`FunctionalEquation.IsSemigroupWilson σ F G`. -/
theorem kannappanWilson_normalized_wilson {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hkw : IsKannappanWilsonEq σ μ f g) (hf_ne : f ≠ 0)
    (hg_int : ∫ᵛ s, g s ∂[mul ℝ ℂ; μ] ≠ 0) :
    (fun x ↦ ((∫ᵛ t, g (x * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, g (x * σ t) ∂[mul ℝ ℂ; μ])) /
        (2 * ∫ᵛ s, g s ∂[mul ℝ ℂ; μ])) ≠ 0 ∧
      FunctionalEquation.IsSemigroupWilson σ
        (fun x ↦ (∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) / (∫ᵛ s, g s ∂[mul ℝ ℂ; μ]))
        (fun x ↦ ((∫ᵛ t, g (x * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, g (x * σ t) ∂[mul ℝ ℂ; μ])) /
          (2 * ∫ᵛ s, g s ∂[mul ℝ ℂ; μ])) := by
  have hg_ne : g ≠ 0 := fun hg0 ↦ hg_int (by simp [hg0])
  refine ⟨fun hG0 ↦ ?_, fun x y ↦ ?_⟩
  · obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf_ne
    obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hg_ne
    have hsum : (∫ᵛ t, g (y₀ * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, g (y₀ * σ t) ∂[mul ℝ ℂ; μ]) = 0 :=
      (div_eq_zero_iff.mp (congrFun hG0 y₀)).resolve_right (mul_ne_zero two_ne_zero hg_int)
    have hfac := kannappanWilson_integral_factorization hσ hμ hkw x₀ y₀
    rw [hsum, mul_zero] at hfac
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hx₀) hy₀) hg_int hfac.symm
  · have hfac := kannappanWilson_integral_factorization hσ hμ hkw x y
    have hxy := hkw x y
    field_simp [hg_int]; linear_combination hxy * (∫ᵛ s, g s ∂[mul ℝ ℂ; μ]) - hfac

/-- When `(f, g)` solves `IsKannappanWilsonEq σ μ f g` with `f ≠ 0`, `g ≠ 0`, and
`∫ᵛ s, g s ∂[mul ℝ ℂ; μ] = 0`, there exists a nonzero scalar `c₁ : ℂ` such that
`∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = c₁ * f x` for all `x : S`. -/
theorem kannappanWilson_leftIntegral_eq_smul {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hkw : IsKannappanWilsonEq σ μ f g) (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hg_int : ∫ᵛ s, g s ∂[mul ℝ ℂ; μ] = 0) :
    ∃ c₁ : ℂ, c₁ ≠ 0 ∧ ∀ x : S, ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ] = c₁ * f x := by
  let h : S → ℂ := fun x ↦ ∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]
  let H : S → ℂ := fun x ↦ ∫ᵛ s, h (x * s) ∂[mul ℝ ℂ; μ]
  let G₀ : S → ℂ := fun y ↦ ∫ᵛ s, g (y * s) ∂[mul ℝ ℂ; μ]
  have hh_ne : h ≠ 0 := kannappanWilson_leftIntegral_ne_zero hkw hf_ne hg_ne
  have hh_kw : ∀ x y : S, h (x * y) + h (σ y * x) = 2 * f x * g y := hkw
  have hm4 : ∀ u : S, ∫ᵛ s, h (σ s * u) ∂[mul ℝ ℂ; μ] = -H u := fun u ↦ by
    have hsum : (∫ᵛ s, h (u * s) ∂[mul ℝ ℂ; μ]) + (∫ᵛ s, h (σ s * u) ∂[mul ℝ ℂ; μ]) = 0 := by
      rw [← hμ.integral_add]; simp_rw [hh_kw u]; rw [VectorMeasure.integral_const_mul, hg_int,
        mul_zero]
    dsimp only [H]; linear_combination hsum
  have hm5 : ∀ x y : S, H (x * y) - H (σ y * x) = 2 * f x * G₀ y := fun x y ↦ by
    have hcongr : ∫ᵛ s, h (σ (y * s) * x) ∂[mul ℝ ℂ; μ] =
        ∫ᵛ s, h (σ s * (σ y * x)) ∂[mul ℝ ℂ; μ] := hμ.integral_congr_center fun s hs ↦ by
      rw [map_mul, ← center_comm (map_mem_center_of_involutive hσ hs) (σ y), mul_assoc]
    have hint : (∫ᵛ s, h (x * (y * s)) ∂[mul ℝ ℂ; μ]) +
        (∫ᵛ s, h (σ (y * s) * x) ∂[mul ℝ ℂ; μ]) = 2 * f x * G₀ y := by
      rw [← hμ.integral_add]; simp_rw [hh_kw x (y * _)]; rw [VectorMeasure.integral_const_mul]
    simp_rw [← mul_assoc x y] at hint
    rw [hcongr, hm4 (σ y * x)] at hint; dsimp only [H]; linear_combination hint
  have hm6 : ∀ x y : S, H (x * y) + H (σ y * x) = 2 * h x * g y := fun x y ↦ by
    have hc1 : ∫ᵛ s, h (x * s * y) ∂[mul ℝ ℂ; μ] = H (x * y) :=
      hμ.integral_congr_center fun s hs ↦ by rw [mul_assoc, center_comm hs y, ← mul_assoc]
    have hc2 : ∫ᵛ s, h (σ y * (x * s)) ∂[mul ℝ ℂ; μ] = H (σ y * x) :=
      hμ.integral_congr_center fun _ _ ↦ by rw [← mul_assoc]
    have hint : (∫ᵛ s, h (x * s * y) ∂[mul ℝ ℂ; μ]) +
        (∫ᵛ s, h (σ y * (x * s)) ∂[mul ℝ ℂ; μ]) = 2 * h x * g y := by
      rw [← hμ.integral_add]; simp_rw [hh_kw (x * _) y]
      have hmul : ∀ s, 2 * f (x * s) * g y = f (x * s) * (2 * g y) := fun _ ↦ by ring
      simp_rw [hmul]; rw [MeasureTheory.ComplexMeasure.integral_mul_const μ]; dsimp only [h]; ring
    rwa [hc1, hc2] at hint
  have hm7 : ∀ x y : S, H (x * y) = f x * G₀ y + g y * h x := fun x y ↦
    mul_left_cancel₀ two_ne_zero (by linear_combination hm5 x y + hm6 x y)
  have hbilin : ∀ x y : S, f x * (∫ᵛ k, G₀ (y * k) ∂[mul ℝ ℂ; μ]) = g y * H x := fun x y ↦ by
    have hL : ∫ᵛ k, H (x * y * k) ∂[mul ℝ ℂ; μ] = h x * G₀ y + g y * H x := by
      have hc : ∫ᵛ k, H (x * y * k) ∂[mul ℝ ℂ; μ] = ∫ᵛ k, H (x * k * y) ∂[mul ℝ ℂ; μ] :=
        hμ.integral_congr_center fun k hk ↦ by rw [mul_assoc x k y, center_comm hk y, ← mul_assoc]
      rw [hc]; simp_rw [hm7 _ y]
      rw [hμ.integral_add, MeasureTheory.ComplexMeasure.integral_mul_const,
        VectorMeasure.integral_const_mul]
    have hR : ∫ᵛ k, H (x * y * k) ∂[mul ℝ ℂ; μ] =
        f x * (∫ᵛ k, G₀ (y * k) ∂[mul ℝ ℂ; μ]) + G₀ y * h x := by
      simp_rw [mul_assoc x y, hm7 x _]
      rw [hμ.integral_add, VectorMeasure.integral_const_mul,
        MeasureTheory.ComplexMeasure.integral_mul_const]
    linear_combination hR.symm.trans hL
  obtain ⟨α, hα⟩ := FunctionalEquation.exists_fun_eq_smul_of_bilinear_mul_eq hg_ne hbilin
  have hm8 : ∀ x y : S, α * f (x * y) = f x * G₀ y + g y * h x := fun x y ↦
    (hα (x * y)).symm.trans (hm7 x y)
  have hα_ne : α ≠ 0 := fun hα0 ↦ by
    obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hh_ne; obtain ⟨y₀, hy₀⟩ := Function.ne_iff.mp hg_ne
    have hG₀_zero : ∀ y : S, G₀ y = 0 := fun y ↦ by
      have hint : ∫ᵛ k, α * f (x₀ * k * y) ∂[mul ℝ ℂ; μ] =
          ∫ᵛ k, f (x₀ * k) * G₀ y + g y * h (x₀ * k) ∂[mul ℝ ℂ; μ] := by simp_rw [hm8 _ y]
      rw [hα0] at hint; simp only [zero_mul, VectorMeasure.integral_zero] at hint
      rw [hμ.integral_add, MeasureTheory.ComplexMeasure.integral_mul_const,
        VectorMeasure.integral_const_mul] at hint
      have hHx₀ : H x₀ = 0 := by rw [hα x₀, hα0, zero_mul]
      dsimp only [h, H] at hx₀ hHx₀ hint; rw [hHx₀, mul_zero, add_zero] at hint
      exact (mul_eq_zero.mp hint.symm).resolve_left hx₀
    have heq := hm8 x₀ y₀; rw [hα0, zero_mul, hG₀_zero y₀, mul_zero, zero_add] at heq
    exact mul_ne_zero hy₀ hx₀ heq.symm
  have hrel : ∀ x : S, α * h x = (∫ᵛ k, G₀ k ∂[mul ℝ ℂ; μ]) * f x := fun x ↦ by
    have hint : ∫ᵛ k, α * f (x * k) ∂[mul ℝ ℂ; μ] =
        ∫ᵛ k, f x * G₀ k + g k * h x ∂[mul ℝ ℂ; μ] := by simp_rw [hm8 x _]
    rw [VectorMeasure.integral_const_mul, hμ.integral_add, VectorMeasure.integral_const_mul,
      MeasureTheory.ComplexMeasure.integral_mul_const, hg_int, zero_mul, add_zero] at hint
    dsimp only [h]; linear_combination hint
  let c₁ : ℂ := α⁻¹ * ∫ᵛ k, G₀ k ∂[mul ℝ ℂ; μ]
  have hc₁_eq : ∀ x : S, h x = c₁ * f x := fun x ↦ by
    dsimp only [c₁]; field_simp [hα_ne]; linear_combination hrel x
  exact ⟨c₁, fun h0 ↦ hh_ne (funext fun x ↦ by simp [hc₁_eq x, h0]), hc₁_eq⟩

private theorem integral_char_comb {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} {μ : ComplexMeasure S}
    (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ) {f : S → ℂ} {χ : S →ₙ* ℂ}
    {α β : ℂ} (hf_form : ∀ x, f x = α * χ x + β * χ (σ x)) (u : S) :
    ∫ᵛ t, f (u * t) ∂[mul ℝ ℂ; μ] =
      α * (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) * χ u + β * (∫ᵛ s, χ (σ s) ∂[mul ℝ ℂ; μ]) * χ (σ u) := by
  simp_rw [hf_form (u * _)]
  rw [hμ.integral_add, VectorMeasure.integral_const_mul, VectorMeasure.integral_const_mul,
    MeasureTheory.ComplexMeasure.integral_mulHom_mul_right]
  have hcomp := MeasureTheory.ComplexMeasure.integral_mulHom_mul_right μ (χ.comp σ) u
  simp only [MulHom.coe_comp, Function.comp_apply] at hcomp; rw [hcomp]; ring

private theorem integral_sine_comb {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {μ : ComplexMeasure S}
    (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ) {f φ : S → ℂ} {χ : S →ₙ* ℂ}
    {c γ₁ : ℂ} (hsp : FunctionalEquation.IsSpecialSineAddition φ χ)
    (hf_form : ∀ x, f x = c * (γ₁ * χ x + φ x)) (u : S) :
    ∫ᵛ t, f (u * t) ∂[mul ℝ ℂ; μ] =
      c * ((γ₁ * (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) + (∫ᵛ s, φ s ∂[mul ℝ ℂ; μ])) * χ u +
        (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) * φ u) := by
  have hmul : ∀ t : S, f (u * t) = c * (γ₁ * χ (u * t)) + c * φ (u * t) := fun t ↦ by
    rw [hf_form (u * t)]; ring
  simp_rw [hmul]
  rw [hμ.integral_add, VectorMeasure.integral_const_mul, VectorMeasure.integral_const_mul,
    VectorMeasure.integral_const_mul, MeasureTheory.ComplexMeasure.integral_mulHom_mul_right,
    hμ.integral_specialSineAddition_mul_right hsp u]; ring

/-- Complete classification of solutions `f, g : S → ℂ` with `g ≠ 0` of the integral
Kannappan–Wilson functional equation `IsKannappanWilsonEq σ μ f g` on any semigroup `S` with an
involutive automorphism `σ : S →ₙ* S` and a central Dirac complex measure `μ` into four families. -/
theorem kannappanWilson_classification {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hg_ne : g ≠ 0) :
    IsKannappanWilsonEq σ μ f g ↔
      f = 0 ∨
      (∃ (m : S →ₙ* ℂ) (c₂ : ℂ), c₂ ≠ 0 ∧ (∫ᵛ s, m s ∂[mul ℝ ℂ; μ]) ≠ 0 ∧
        (∀ x, f x = c₂ * m x) ∧
        ∀ x, g x = (∫ᵛ s, m s ∂[mul ℝ ℂ; μ]) * ((m x + m (σ x)) / 2)) ∨
      (∃ (χ : S →ₙ* ℂ) (α₁ β₁ : ℂ), (α₁ ≠ 0 ∨ β₁ ≠ 0) ∧ χ ≠ χ.comp σ ∧
        (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) = (∫ᵛ s, χ (σ s) ∂[mul ℝ ℂ; μ]) ∧
        (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) ≠ 0 ∧ (∀ x, f x = α₁ * χ x + β₁ * χ (σ x)) ∧
        ∀ x, g x = (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) * ((χ x + χ (σ x)) / 2)) ∨
      (∃ (χ : S →ₙ* ℂ) (φ : S → ℂ) (c γ₁ : ℂ), (∃ x, χ x ≠ 0) ∧ φ ≠ 0 ∧
        FunctionalEquation.IsSpecialSineAddition φ χ ∧ c ≠ 0 ∧ χ.comp σ = χ ∧
        (∀ x, φ (σ x) = -φ x) ∧ (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) ≠ 0 ∧
        (∫ᵛ s, φ s ∂[mul ℝ ℂ; μ]) = 0 ∧ (∀ x, f x = c * (γ₁ * χ x + φ x)) ∧
        ∀ x, g x = (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) * χ x) := by
  constructor
  · intro hkw
    by_cases hf_ne : f = 0
    · exact Or.inl hf_ne
    have hFG : ∃ (F G : S → ℂ) (c γ : ℂ), c ≠ 0 ∧ γ ≠ 0 ∧ G ≠ 0 ∧
        FunctionalEquation.IsSemigroupWilson σ F G ∧ (∀ x, f x = c * F x) ∧ ∀ y, g y = γ * G y := by
      by_cases hg_int : ∫ᵛ s, g s ∂[mul ℝ ℂ; μ] = 0
      · obtain ⟨c₁, hc₁_ne, hh_eq⟩ :=
          kannappanWilson_leftIntegral_eq_smul hσ hμ hkw hf_ne hg_ne hg_int
        refine ⟨f, fun y ↦ g y / c₁, 1, c₁, one_ne_zero, hc₁_ne, ?_, fun x y ↦ ?_,
          fun x ↦ (one_mul _).symm, fun y ↦ (mul_div_cancel₀ _ hc₁_ne).symm⟩
        · exact fun h0 ↦ hg_ne <| funext fun y ↦
            (div_eq_zero_iff.mp (congrFun h0 y)).resolve_right hc₁_ne
        · have hxy := hkw x y
          rw [hh_eq (x * y), hh_eq (σ y * x)] at hxy; field_simp [hc₁_ne]; linear_combination hxy
      · let I_g : ℂ := ∫ᵛ s, g s ∂[mul ℝ ℂ; μ]
        let F : S → ℂ := fun x ↦ (∫ᵛ t, f (x * t) ∂[mul ℝ ℂ; μ]) / I_g
        let G : S → ℂ := fun x ↦
          ((∫ᵛ t, g (x * t) ∂[mul ℝ ℂ; μ]) + (∫ᵛ t, g (x * σ t) ∂[mul ℝ ℂ; μ])) / (2 * I_g)
        obtain ⟨hG_ne, hw⟩ : G ≠ 0 ∧ FunctionalEquation.IsSemigroupWilson σ F G :=
          kannappanWilson_normalized_wilson hσ hμ hkw hf_ne hg_int
        have hp3 : ∀ x y : S, f x * g y = I_g * F x * G y := fun x y ↦ by
          have hfac := kannappanWilson_integral_factorization hσ hμ hkw x y
          dsimp only [F, G, I_g]; field_simp [hg_int]; linear_combination -hfac
        let c : ℂ := ∫ᵛ s, G s ∂[mul ℝ ℂ; μ]
        have hfF : ∀ x : S, f x = c * F x := fun x ↦ by
          have hint : ∫ᵛ s, f x * g s ∂[mul ℝ ℂ; μ] = ∫ᵛ s, (I_g * F x) * G s ∂[mul ℝ ℂ; μ] := by
            simp_rw [hp3 x]
          rw [VectorMeasure.integral_const_mul, VectorMeasure.integral_const_mul] at hint
          exact mul_left_cancel₀ hg_int (by dsimp only [I_g, c] at hint ⊢; linear_combination hint)
        have hc_ne : c ≠ 0 := fun hc0 ↦ hf_ne (funext fun x ↦ by simp [hfF x, hc0])
        refine ⟨F, G, c, I_g / c, hc_ne, div_ne_zero hg_int hc_ne, hG_ne, hw, hfF, ?_⟩
        obtain ⟨x₀, hx₀⟩ := Function.ne_iff.mp hf_ne
        intro y; have hxy := hp3 x₀ y; rw [hfF x₀] at hxy hx₀
        have hFx₀ : F x₀ ≠ 0 := right_ne_zero_of_mul hx₀
        field_simp [hc_ne, hFx₀] at hxy ⊢; exact hxy
    obtain ⟨F, G, c, γ, hc_ne, hγ_ne, hG_ne, hw, hfF, hgG⟩ := hFG
    rcases (FunctionalEquation.wilsonVariant_classification two_ne_zero hσ hG_ne).mp hw with
        hF0 | ⟨χ, α, β, hχ_ne, hαβ, hF_form, hG_form⟩ |
        ⟨χ, φ, γ₁, hχ_ne, hφ_ne, hsp, hχσ, hφσ, hF_form, hG_form⟩
    · exact absurd (funext fun x ↦ by simp [hfF x, hF0]) hf_ne
    · let α' : ℂ := c * α; let β' : ℂ := c * β
      have hf_form : ∀ x, f x = α' * χ x + β' * χ (σ x) := fun x ↦ by rw [hfF x, hF_form x]; ring
      have hg_form : ∀ y, g y = γ * ((χ y + χ (σ y)) / 2) := fun y ↦ by rw [hgG y, hG_form y]
      have hαβ' : α' ≠ 0 ∨ β' ≠ 0 := hαβ.imp (mul_ne_zero hc_ne) (mul_ne_zero hc_ne)
      let I₁ : ℂ := ∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]; let I₂ : ℂ := ∫ᵛ s, χ (σ s) ∂[mul ℝ ℂ; μ]
      obtain ⟨y₀, hy₀⟩ := MulHom.add_comp_involutive_ne_zero two_ne_zero (σ := σ) hχ_ne
      have hlin : ∀ x : S, α' * (I₁ - γ) * χ x + β' * (I₂ - γ) * (χ.comp σ) x = 0 := fun x ↦ by
        have hxy := hkw x y₀
        rw [integral_char_comb hμ hf_form (x * y₀), integral_char_comb hμ hf_form (σ y₀ * x),
          hf_form x, hg_form y₀] at hxy; simp only [map_mul, hσ y₀] at hxy
        have hprod : (α' * (I₁ - γ) * χ x + β' * (I₂ - γ) * χ (σ x)) * (χ y₀ + χ (σ y₀)) = 0 := by
          dsimp only [I₁, I₂]; linear_combination hxy
        simpa [MulHom.coe_comp, Function.comp_apply] using (mul_eq_zero.mp hprod).resolve_right hy₀
      by_cases hχ_eq : χ = χ.comp σ
      · have hχ_symm : ∀ z : S, χ (σ z) = χ z := fun z ↦ (DFunLike.congr_fun hχ_eq z).symm
        have hI_eq : I₂ = I₁ := by simp only [I₁, I₂, hχ_symm]
        have hsum_ne : α' + β' ≠ 0 := fun h0 ↦ hf_ne <| funext fun x ↦ by
          dsimp only [Pi.zero_apply]; rw [hf_form x, hχ_symm x]; linear_combination χ x * h0
        obtain ⟨x₀, hx₀⟩ := hχ_ne
        have hI₁_eq : I₁ = γ := by
          have hlx := hlin x₀
          simp only [MulHom.coe_comp, Function.comp_apply, hχ_symm x₀, hI_eq] at hlx
          have hprod : (α' + β') * (I₁ - γ) * χ x₀ = 0 := by linear_combination hlx
          exact sub_eq_zero.mp
            (((mul_eq_zero.mp hprod).resolve_right hx₀ |> mul_eq_zero.mp).resolve_left hsum_ne)
        exact Or.inr (Or.inl ⟨χ, α' + β', hsum_ne, by change I₁ ≠ 0; rwa [hI₁_eq],
          fun x ↦ by rw [hf_form x, hχ_symm x]; ring, fun x ↦ by rw [hg_form x, ← hI₁_eq]⟩)
      · have hχσ_ne : ∃ z : S, (χ.comp σ) z ≠ 0 := by
          obtain ⟨x₀, hx₀⟩ := hχ_ne; exact ⟨σ x₀, by simpa [hσ x₀] using hx₀⟩
        obtain ⟨h1, h2⟩ := (MulHom.smul_add_smul_eq_zero_iff hχ_eq hχ_ne hχσ_ne).mp hlin
        by_cases hα0 : α' = 0
        · have hβ_ne : β' ≠ 0 := hαβ'.resolve_left (not_not.mpr hα0)
          have hI₂_eq : I₂ = γ := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hβ_ne)
          refine Or.inr (Or.inl ⟨χ.comp σ, β', hβ_ne, by change I₂ ≠ 0; rwa [hI₂_eq],
            fun x ↦ by simp [hf_form x, hα0], fun x ↦ ?_⟩)
          simp only [MulHom.coe_comp, Function.comp_apply, hσ x]
          rw [hg_form x, ← hI₂_eq, add_comm (χ (σ x)) (χ x)]
        · by_cases hβ0 : β' = 0
          · have hI₁_eq : I₁ = γ := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα0)
            exact Or.inr (Or.inl ⟨χ, α', hα0, by change I₁ ≠ 0; rwa [hI₁_eq],
              fun x ↦ by simp [hf_form x, hβ0], fun x ↦ by rw [hg_form x, ← hI₁_eq]⟩)
          · have hI₁_eq : I₁ = γ := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hα0)
            have hI₂_eq : I₂ = γ := sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hβ0)
            exact Or.inr (Or.inr (Or.inl ⟨χ, α', β', Or.inl hα0, hχ_eq, hI₁_eq.trans hI₂_eq.symm,
              by change I₁ ≠ 0; rwa [hI₁_eq], hf_form, fun x ↦ by rw [hg_form x, ← hI₁_eq]⟩))
    · have hf_form : ∀ x, f x = c * (γ₁ * χ x + φ x) := fun x ↦ by rw [hfF x, hF_form x]
      have hg_form : ∀ y, g y = γ * χ y := fun y ↦ by rw [hgG y, hG_form y]
      let I_χ : ℂ := ∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]; let I_φ : ℂ := ∫ᵛ s, φ s ∂[mul ℝ ℂ; μ]
      have hχ_even : ∀ z : S, χ (σ z) = χ z := fun z ↦ DFunLike.congr_fun hχσ z
      obtain ⟨y₀, hy₀⟩ := hχ_ne
      have heven_odd : ∀ x : S, (γ₁ * (I_χ - γ) + I_φ) * χ x = (γ - I_χ) * φ x := fun x ↦ by
        have hxy := hkw x y₀
        rw [integral_sine_comb hμ hsp hf_form (x * y₀),
          integral_sine_comb hμ hsp hf_form (σ y₀ * x), hf_form x, hg_form y₀, map_mul χ x y₀,
          map_mul χ (σ y₀) x, hsp x y₀, hsp (σ y₀) x, hχ_even y₀, hφσ y₀] at hxy
        have hprod : (2 * c * χ y₀) * ((γ₁ * (I_χ - γ) + I_φ) * χ x - (γ - I_χ) * φ x) = 0 := by
          dsimp only [I_χ, I_φ]; linear_combination hxy
        exact sub_eq_zero.mp
          ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hc_ne) hy₀))
      obtain ⟨hL0, hR0⟩ := FunctionalEquation.eq_zero_of_even_eq_odd two_ne_zero (σ := σ)
        (fun x ↦ by simp [hχ_even x]) (fun x ↦ by simp [hφσ x]) heven_odd
      obtain ⟨z₀, hz₀⟩ := Function.ne_iff.mp hφ_ne
      have hIχ_eq : I_χ = γ := by
        have hz : (γ - I_χ) * φ z₀ = 0 := congrFun hR0 z₀
        linear_combination -((mul_eq_zero.mp hz).resolve_right hz₀)
      have hIφ_zero : I_φ = 0 := by
        have hy : (γ₁ * (I_χ - γ) + I_φ) * χ y₀ = 0 := congrFun hL0 y₀
        rw [hIχ_eq, sub_self, mul_zero, zero_add] at hy
        exact (mul_eq_zero.mp hy).resolve_right hy₀
      exact Or.inr (Or.inr (Or.inr ⟨χ, φ, c, γ₁, ⟨y₀, hy₀⟩, hφ_ne, hsp, hc_ne, hχσ, hφσ,
        by change I_χ ≠ 0; rwa [hIχ_eq], hIφ_zero, hf_form, fun x ↦ by rw [hg_form x, ← hIχ_eq]⟩))
  · rintro (rfl | ⟨m, c₂, _, _, hf_form, hg_form⟩ |
        ⟨χ, α₁, β₁, _, _, hI_eq, _, hf_form, hg_form⟩ |
        ⟨χ, φ, c, γ₁, _, _, hsp, _, hχσ, hφσ, _, hIφ, hf_form, hg_form⟩)
    · intro _ _; simp
    · intro x y
      have hf' : ∀ z, f z = c₂ * m z + 0 * m (σ z) := fun z ↦ by simp [hf_form z]
      rw [integral_char_comb hμ hf' (x * y), integral_char_comb hμ hf' (σ y * x),
        hf_form x, hg_form y]
      simp only [map_mul]; ring
    · intro x y
      rw [integral_char_comb hμ hf_form (x * y), integral_char_comb hμ hf_form (σ y * x),
        ← hI_eq, hf_form x, hg_form y]; simp only [map_mul, hσ y]; ring
    · intro x y
      have hχ_even : ∀ z : S, χ (σ z) = χ z := fun z ↦ DFunLike.congr_fun hχσ z
      rw [integral_sine_comb hμ hsp hf_form (x * y), integral_sine_comb hμ hsp hf_form (σ y * x),
        hIφ, hf_form x, hg_form y, map_mul χ x y, map_mul χ (σ y) x, hsp x y, hsp (σ y) x,
        hχ_even y, hφσ y]; ring

/-- Every solution `(f, g)` of `IsKannappanWilsonEq σ μ f g` with `f ≠ 0` and `g ≠ 0` consists of
abelian functions (`FunctionalEquation.IsAbelian f ∧ FunctionalEquation.IsAbelian g`). -/
theorem kannappanWilson_abelian {S : Type*} [Semigroup S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {μ : ComplexMeasure S} (hμ : MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ)
    {f g : S → ℂ} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hkw : IsKannappanWilsonEq σ μ f g) :
    FunctionalEquation.IsAbelian f ∧ FunctionalEquation.IsAbelian g := by
  rcases (kannappanWilson_classification hσ hμ hg_ne).mp hkw with
      hf0 | ⟨m, c₂, _, _, hf_form, hg_form⟩ |
      ⟨χ, α₁, β₁, _, _, _, _, hf_form, hg_form⟩ |
      ⟨χ, φ, c, γ₁, _, _, hsp, _, _, _, _, _, hf_form, hg_form⟩
  · exact absurd hf0 hf_ne
  · have hm : FunctionalEquation.IsAbelian m :=
      .of_isMultiplicative (FunctionalEquation.isMultiplicative_mulHom m)
    refine ⟨by convert hm.smul c₂ using 1; ext x; exact hf_form x, ?_⟩
    convert (hm.add (hm.comp_mulHom σ)).smul ((∫ᵛ s, m s ∂[mul ℝ ℂ; μ]) / 2) using 1
    ext x; rw [hg_form x]; dsimp; ring
  · have hχ : FunctionalEquation.IsAbelian χ :=
      .of_isMultiplicative (FunctionalEquation.isMultiplicative_mulHom χ)
    refine ⟨?_, ?_⟩
    · convert (hχ.smul α₁).add ((hχ.comp_mulHom σ).smul β₁) using 1; ext x; exact hf_form x
    · convert (hχ.add (hχ.comp_mulHom σ)).smul ((∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) / 2) using 1
      ext x; rw [hg_form x]; dsimp; ring
  · have hχ : FunctionalEquation.IsAbelian χ :=
      .of_isMultiplicative (FunctionalEquation.isMultiplicative_mulHom χ)
    have hφ : FunctionalEquation.IsAbelian φ :=
      hsp.isAbelian (FunctionalEquation.isMultiplicative_mulHom χ)
    exact ⟨by convert ((hχ.smul γ₁).add hφ).smul c using 1; ext x; exact hf_form x,
      by convert hχ.smul (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) using 1; ext x; exact hg_form x⟩

/-- Complete classification of solutions `f, g : S → ℂ` with `g ≠ 0` of the central-point
Kannappan–Wilson equation `IsKannappanWilsonPointEq σ z₀ f g` (`z₀ ∈ Set.center S`) into four
families. -/
theorem kannappanWilsonPoint_classification {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {z₀ : S} (hz₀ : z₀ ∈ Set.center S) {f g : S → ℂ}
    (hg_ne : g ≠ 0) :
    IsKannappanWilsonPointEq σ z₀ f g ↔
      f = 0 ∨
      (∃ (m : S →ₙ* ℂ) (c₂ : ℂ), c₂ ≠ 0 ∧ m z₀ ≠ 0 ∧ (∀ x, f x = c₂ * m x) ∧
        ∀ x, g x = (m z₀ / 2) * (m x + m (σ x))) ∨
      (∃ (χ : S →ₙ* ℂ) (α₁ β₁ : ℂ), (α₁ ≠ 0 ∨ β₁ ≠ 0) ∧ χ ≠ χ.comp σ ∧
        χ z₀ = χ (σ z₀) ∧ χ z₀ ≠ 0 ∧ (∀ x, f x = α₁ * χ x + β₁ * χ (σ x)) ∧
        ∀ x, g x = (χ z₀ / 2) * (χ x + χ (σ x))) ∨
      (∃ (χ : S →ₙ* ℂ) (φ : S → ℂ) (c γ₁ : ℂ), (∃ x, χ x ≠ 0) ∧ φ ≠ 0 ∧
        FunctionalEquation.IsSpecialSineAddition φ χ ∧ c ≠ 0 ∧ χ.comp σ = χ ∧
        (∀ x, φ (σ x) = -φ x) ∧ χ z₀ ≠ 0 ∧ φ z₀ = 0 ∧
        (∀ x, f x = c * (γ₁ * χ x + φ x)) ∧ ∀ x, g x = χ z₀ * χ x) := by
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let μ : ComplexMeasure S := VectorMeasure.dirac z₀ (1 : ℂ)
  have hμ := MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac hz₀
  have hiff : IsKannappanWilsonPointEq σ z₀ f g ↔ IsKannappanWilsonEq σ μ f g := by
    simp only [isKannappanWilsonPointEq_iff, isKannappanWilsonEq_iff, μ,
      MeasureTheory.ComplexMeasure.integral_dirac_one]
  rw [hiff, kannappanWilson_classification hσ hμ hg_ne]
  simp only [MeasureTheory.ComplexMeasure.integral_dirac_one]
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ Iff.rfl))
  · refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
    constructor <;> intro hx <;> (rw [hx]; ring)
  · refine exists_congr fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun _ ↦ ?_
    constructor <;> intro hx <;> (rw [hx]; ring)

/-- Every solution `(f, g)` of `IsKannappanWilsonPointEq σ z₀ f g` (`z₀ ∈ Set.center S`) with
`f ≠ 0` and `g ≠ 0` consists of abelian functions. -/
theorem kannappanWilsonPoint_abelian {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {z₀ : S} (hz₀ : z₀ ∈ Set.center S) {f g : S → ℂ}
    (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hkw : IsKannappanWilsonPointEq σ z₀ f g) :
    FunctionalEquation.IsAbelian f ∧ FunctionalEquation.IsAbelian g := by
  let _ : MeasurableSpace S := ⊤; have : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let μ : ComplexMeasure S := VectorMeasure.dirac z₀ (1 : ℂ)
  have hkw_μ : IsKannappanWilsonEq σ μ f g := by
    simpa only [isKannappanWilsonEq_iff, isKannappanWilsonPointEq_iff, μ,
      MeasureTheory.ComplexMeasure.integral_dirac_one] using hkw
  exact kannappanWilson_abelian hσ (MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac hz₀)
    hf_ne hg_ne hkw_μ

/-- When `g = 0`, any solution `f` of `IsKannappanWilsonPointEq σ z₀ f 0` vanishes on every
four-fold product `x * y * z * z₀`. -/
theorem kannappanWilsonPoint_zero_rhs_vanishes_on_right_ideal {S : Type*} [Semigroup S]
    {σ : S →ₙ* S} {z₀ : S} {f : S → ℂ} (hkw : IsKannappanWilsonPointEq σ z₀ f 0)
    (x y z : S) : f (x * y * z * z₀) = 0 := by
  have h0 : ∀ u v : S, f (u * v * z₀) = -f (σ v * u * z₀) := fun u v ↦ by
    have huv := hkw u v; simp only [Pi.zero_apply, mul_zero] at huv; linear_combination huv
  have h1 : f (x * y * z * z₀) = -f (σ (y * z) * x * z₀) := by
    simpa only [mul_assoc] using h0 x (y * z)
  have h2 : -f (σ (y * z) * x * z₀) = f (σ z * (x * y) * z₀) := by
    have hstep := h0 (σ z * x) y
    rw [map_mul]; simp only [mul_assoc] at hstep ⊢; linear_combination -hstep
  have h3 : f (σ z * (x * y) * z₀) = -f (x * y * z * z₀) := by linear_combination h0 (x * y) z
  have htwice : (2 : ℂ) * f (x * y * z * z₀) = 0 := by linear_combination h1 + h2 + h3
  exact (mul_eq_zero.mp htwice).resolve_left two_ne_zero

/-- On a von Neumann regular semigroup (`∀ x, ∃ a, x * a * x = x`), any solution `f` of
`IsKannappanWilsonPointEq σ z₀ f 0` vanishes on the right ideal `S * z₀`. -/
theorem kannappanWilsonPoint_zero_rhs_vanishes_on_center_mul_of_regular {S : Type*} [Semigroup S]
    {σ : S →ₙ* S} {z₀ : S} {f : S → ℂ} (hreg : ∀ x : S, ∃ a : S, x * a * x = x)
    (hkw : IsKannappanWilsonPointEq σ z₀ f 0) (x : S) : f (x * z₀) = 0 := by
  obtain ⟨a, ha⟩ := hreg x
  rw [← ha]; exact kannappanWilsonPoint_zero_rhs_vanishes_on_right_ideal hkw x a x

/-- On the regular semigroup `ZMod 2` under multiplication with `σ = MulHom.id (ZMod 2)` and
central element `z₀ = 0`, the nonzero indicator `f = fun x ↦ if x = 0 then 0 else 1` satisfies
`IsKannappanWilsonPointEq σ z₀ f 0` and vanishes on `S * z₀`, showing that `f` need not vanish on
all of `S` when `g = 0`. -/
theorem kannappanWilsonPoint_zero_rhs_nonvanishing_counterexample :
    ∃ (σ : ZMod 2 →ₙ* ZMod 2) (z₀ : ZMod 2) (f : ZMod 2 → ℂ),
      Function.Involutive σ ∧ z₀ ∈ Set.center (ZMod 2) ∧
      (∀ x : ZMod 2, ∃ a : ZMod 2, x * a * x = x) ∧ IsKannappanWilsonPointEq σ z₀ f 0 ∧
      (∀ x : ZMod 2, f (x * z₀) = 0) ∧ f ≠ 0 := by
  refine ⟨MulHom.id (ZMod 2), 0, fun x ↦ if x = 0 then 0 else 1, fun _ ↦ rfl, by simp,
    fun x ↦ ⟨x, by fin_cases x <;> rfl⟩, fun _ _ ↦ by simp, fun _ ↦ by simp, fun h0 ↦ ?_⟩
  have h1 := congrFun h0 1; norm_num at h1

private theorem not_const_one_of_ne_comp {S : Type*} [Semigroup S] {σ : S →ₙ* S} {z₀ : S}
    {χ : S →ₙ* ℂ} (hχ_ne_σ : χ ≠ χ.comp σ) (hχz₀ : χ z₀ ≠ 0)
    (h1 : ∀ x : S, (χ z₀ / 2) * (χ x + χ (σ x)) = 1) : False := by
  have hχ_ne : ∃ x : S, χ x ≠ 0 := ⟨z₀, hχz₀⟩
  have hχσ_ne : ∃ x : S, (χ.comp σ) x ≠ 0 := by
    by_contra! h0
    have hz := h1 z₀; have hσz₀ : χ (σ z₀) = 0 := h0 z₀; rw [hσz₀, add_zero] at hz
    have hsq : (χ z₀) ^ 2 = 2 := by field_simp at hz; linear_combination hz
    have hz2 := h1 (z₀ * z₀); have hσz2 : χ (σ (z₀ * z₀)) = 0 := h0 (z₀ * z₀)
    rw [map_mul, hσz2, add_zero, ← sq, hsq] at hz2
    have hc : χ z₀ = 1 := by field_simp at hz2; linear_combination hz2
    rw [hc] at hsq; norm_num at hsq
  have hex : ∃ a : S, χ a ≠ χ (σ a) := by by_contra! hall; exact hχ_ne_σ (MulHom.ext hall)
  obtain ⟨a, ha⟩ := hex
  have hlin : ∀ x : S,
      (χ z₀ / 2) * (χ a - 1) * χ x + (χ z₀ / 2) * (χ (σ a) - 1) * (χ.comp σ) x = 0 := fun x ↦ by
    have hax := h1 (a * x); have hx := h1 x
    simp only [map_mul] at hax; dsimp only [MulHom.coe_comp, Function.comp_apply]
    linear_combination hax - hx
  obtain ⟨hc1, hc2⟩ := (MulHom.smul_add_smul_eq_zero_iff hχ_ne_σ hχ_ne hχσ_ne).mp hlin
  have hc_ne : χ z₀ / 2 ≠ 0 := div_ne_zero hχz₀ two_ne_zero
  exact ha ((sub_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hc_ne)).trans
    (sub_eq_zero.mp ((mul_eq_zero.mp hc2).resolve_left hc_ne)).symm)

/-- Complete characterization of solutions `f : S → ℂ` of the semigroup Jensen variant
`IsJensenEq σ z₀ f` (`z₀ ∈ Set.center S`): `f` is a solution if and only if `f = γ₁ + A` for some
constant `γ₁ : ℂ` and additive map `A : S → ℂ` (`FunctionalEquation.IsAdditive A`, allowing `A = 0`
for constant solutions) satisfying `A ∘ σ = -A` and `A z₀ = 0`. -/
theorem jensen_classification {S : Type*} [Semigroup S] {σ : S →ₙ* S}
    (hσ : Function.Involutive σ) {z₀ : S} (hz₀ : z₀ ∈ Set.center S) (f : S → ℂ) :
    IsJensenEq σ z₀ f ↔
      ∃ (A : S → ℂ) (γ₁ : ℂ), FunctionalEquation.IsAdditive A ∧ (∀ x : S, A (σ x) = -A x) ∧
        A z₀ = 0 ∧ ∀ x : S, f x = γ₁ + A x := by
  constructor
  · intro hjen
    have hg_ne : (fun _ : S ↦ (1 : ℂ)) ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 z₀)
    have hkw : IsKannappanWilsonPointEq σ z₀ f (fun _ ↦ 1) := fun x y ↦ by
      simpa only [mul_one] using hjen x y
    rcases (kannappanWilsonPoint_classification hσ hz₀ hg_ne).mp hkw with
        rfl | ⟨m, c₂, _, hmz₀, hf_form, hg_form⟩ |
        ⟨χ, _, _, _, hχ_ne_σ, _, hχz₀, _, hg_form⟩ |
        ⟨χ, φ, c, γ₁, _, _, hsp, _, _, hφσ, _, hφz₀, hf_form, hg_form⟩
    · exact ⟨0, 0, FunctionalEquation.isAdditive_zero, fun _ ↦ by simp, rfl, fun _ ↦ by simp⟩
    · by_cases hm_eq : m = m.comp σ
      · have hm_symm : ∀ x : S, m (σ x) = m x := fun x ↦ (DFunLike.congr_fun hm_eq x).symm
        have hm_mul : ∀ x : S, m z₀ * m x = 1 := fun x ↦ by
          have hx := (hg_form x).symm; rw [hm_symm x] at hx; linear_combination hx
        have hmz₀_one : m z₀ = 1 := by
          have hzz := hm_mul (z₀ * z₀); rwa [map_mul, hm_mul z₀, mul_one] at hzz
        have hm_one : ∀ x : S, m x = 1 := fun x ↦ by simpa [hmz₀_one] using hm_mul x
        exact ⟨0, c₂, FunctionalEquation.isAdditive_zero, fun _ ↦ by simp, rfl,
          fun x ↦ by simp [hf_form x, hm_one x]⟩
      · exact False.elim (not_const_one_of_ne_comp hm_eq hmz₀ fun x ↦ (hg_form x).symm)
    · exact False.elim (not_const_one_of_ne_comp hχ_ne_σ hχz₀ fun x ↦ (hg_form x).symm)
    · have hχz₀_one : χ z₀ = 1 := by
        have hzz := (hg_form (z₀ * z₀)).symm; rwa [map_mul, ← hg_form z₀, mul_one] at hzz
      have hχ_one : (χ : S → ℂ) = fun _ ↦ 1 := funext fun x ↦ by
        simpa [hχz₀_one] using (hg_form x).symm
      have hφ_add : FunctionalEquation.IsAdditive φ := by
        rw [← FunctionalEquation.isSpecialSineAddition_const_one_iff_isAdditive]; rwa [← hχ_one]
      refine ⟨fun x ↦ c * φ x, c * γ₁, hφ_add.smul c, fun x ↦ by simp [hφσ x],
        by simp [hφz₀], fun x ↦ ?_⟩
      rw [hf_form x, congrFun hχ_one x]; ring
  · rintro ⟨A, γ₁, hA, hAσ, hAz₀, hf_form⟩ x y
    rw [hf_form (x * y * z₀), hf_form (σ y * x * z₀), hf_form x,
      hA (x * y) z₀, hA x y, hA (σ y * x) z₀, hA (σ y) x, hAσ y, hAz₀]; ring

/-- Every solution `f : S → ℂ` of `IsJensenEq σ z₀ f` (`z₀ ∈ Set.center S`) is abelian. -/
theorem jensen_abelian {S : Type*} [Semigroup S] {σ : S →ₙ* S} (hσ : Function.Involutive σ)
    {z₀ : S} (hz₀ : z₀ ∈ Set.center S) {f : S → ℂ} (hjen : IsJensenEq σ z₀ f) :
    FunctionalEquation.IsAbelian f := by
  obtain ⟨A, γ₁, hA, _, _, hf_form⟩ := (jensen_classification hσ hz₀ f).mp hjen
  convert (FunctionalEquation.isAbelian_const γ₁).add (.of_isAdditive hA) using 1
  ext x; exact hf_form x

/-- Counterexample on `TestSemigroup` confirming that constant solutions (`0` and `fun _ ↦ 1`)
satisfy `IsJensenEq testInvolution z₀` for `z₀ = (1, Multiplicative.ofAdd (1, 1)) ∈ Set.center`
while admitting no decomposition `γ₁ + A` with a *nonzero* additive map `A`. -/
theorem jensen_nonzero_additive_counterexample :
    ((1 : Equiv.Perm (Fin 3)), Multiplicative.ofAdd (1, 1)) ∈ Set.center TestSemigroup ∧
      IsJensenEq testInvolution (1, Multiplicative.ofAdd (1, 1)) 0 ∧
      IsJensenEq testInvolution (1, Multiplicative.ofAdd (1, 1)) (fun _ ↦ 1) ∧
      (∀ c : ℂ, ¬ ∃ (A : TestSemigroup → ℂ) (γ₁ : ℂ),
        A ≠ 0 ∧ FunctionalEquation.IsAdditive A ∧ ∀ x : TestSemigroup, c = γ₁ + A x) := by
  refine ⟨mem_center_testSemigroup 1 1, fun _ _ ↦ by simp, fun _ _ ↦ by norm_num, ?_⟩
  rintro c ⟨A, γ₁, hA_ne, hA_add, hform⟩; apply hA_ne; funext x
  let z₀ : TestSemigroup := (1, Multiplicative.ofAdd (1, 1))
  have hx : A x = c - γ₁ := by linear_combination -(hform x)
  have hz : A z₀ = c - γ₁ := by linear_combination -(hform z₀)
  have hzz : A (z₀ * z₀) = c - γ₁ := by linear_combination -(hform (z₀ * z₀))
  have hadd := hA_add z₀ z₀
  rw [hzz, hz] at hadd; dsimp only [Pi.zero_apply]; linear_combination hx - hadd

/-- Complete classification of solutions `f, g : S → ℂ` with `g ≠ 0` of the symmetrized
Kannappan–Cauchy–Wilson equation `IsSymmetrizedEq z₀ f g` (`z₀ ∈ Set.center S`). -/
theorem symmetrized_classification {S : Type*} [Semigroup S] {z₀ : S} (hz₀ : z₀ ∈ Set.center S)
    {f g : S → ℂ} (hg_ne : g ≠ 0) :
    IsSymmetrizedEq z₀ f g ↔
      f = 0 ∨
      ∃ (χ : S →ₙ* ℂ) (c₂ : ℂ), c₂ ≠ 0 ∧ χ z₀ ≠ 0 ∧ (∀ x, f x = c₂ * χ x) ∧
        ∀ x, g x = χ z₀ * χ x := by
  have hiff : IsSymmetrizedEq z₀ f g ↔ IsKannappanWilsonPointEq (MulHom.id S) z₀ f g := Iff.rfl
  rw [hiff, kannappanWilsonPoint_classification (fun _ ↦ rfl) hz₀ hg_ne]
  constructor
  · rintro (rfl | ⟨m, c₂, hc₂, hmz₀, hf_form, hg_form⟩ |
        ⟨χ, _, _, _, hχ_ne, _, _, _, _⟩ | ⟨_, φ, _, _, _, hφ_ne, _, _, _, hφ_odd, _, _, _, _⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨m, c₂, hc₂, hmz₀, hf_form, fun x ↦ by rw [hg_form x, MulHom.id_apply]; ring⟩
    · exact absurd rfl hχ_ne
    · refine absurd (funext fun x ↦ ?_) hφ_ne
      have hodd := hφ_odd x; rw [MulHom.id_apply] at hodd
      have h2 : (2 : ℂ) * φ x = 0 := by linear_combination hodd
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · rintro (rfl | ⟨χ, c₂, hc₂, hχz₀, hf_form, hg_form⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨χ, c₂, hc₂, hχz₀, hf_form,
        fun x ↦ by rw [hg_form x, MulHom.id_apply]; ring⟩)

/-- Every solution `(f, g)` of `IsSymmetrizedEq z₀ f g` (`z₀ ∈ Set.center S`) with `f ≠ 0` and
`g ≠ 0` consists of abelian functions. -/
theorem symmetrized_abelian {S : Type*} [Semigroup S] {z₀ : S} (hz₀ : z₀ ∈ Set.center S)
    {f g : S → ℂ} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0) (hsym : IsSymmetrizedEq z₀ f g) :
    FunctionalEquation.IsAbelian f ∧ FunctionalEquation.IsAbelian g :=
  kannappanWilsonPoint_abelian (σ := MulHom.id S) (fun _ ↦ rfl) hz₀ hf_ne hg_ne hsym

/-- On the non-abelian, non-monoidal semigroup `TestSemigroup` equipped with the discrete
measurable space and the two-point central Dirac complex measure
`μ = δ_{(1, (1, 2))} + δ_{(1, (2, 1))}`, all three nontrivial solution families (2), (3), and (4)
of `IsKannappanWilsonEq testInvolution μ` are simultaneously inhabited by nonzero function pairs. -/
theorem kannappanWilson_witnesses_on_testSemigroup :
    let _ : MeasurableSpace TestSemigroup := ⊤
    let z₁ : TestSemigroup := (1, Multiplicative.ofAdd (1, 2))
    let z₂ : TestSemigroup := (1, Multiplicative.ofAdd (2, 1))
    let μ : ComplexMeasure TestSemigroup :=
      VectorMeasure.dirac z₁ (1 : ℂ) + VectorMeasure.dirac z₂ (1 : ℂ)
    MeasureTheory.ComplexMeasure.IsCentralDiracSpan μ ∧
      (∃ f₂ g₂ : TestSemigroup → ℂ, f₂ ≠ 0 ∧ g₂ ≠ 0 ∧ IsKannappanWilsonEq testInvolution μ f₂ g₂ ∧
        ∃ (m : TestSemigroup →ₙ* ℂ) (c₂ : ℂ), c₂ ≠ 0 ∧ (∫ᵛ s, m s ∂[mul ℝ ℂ; μ]) ≠ 0 ∧
          (∀ x, f₂ x = c₂ * m x) ∧
          ∀ x, g₂ x = (∫ᵛ s, m s ∂[mul ℝ ℂ; μ]) * ((m x + m (testInvolution x)) / 2)) ∧
      (∃ f₃ g₃ : TestSemigroup → ℂ, f₃ ≠ 0 ∧ g₃ ≠ 0 ∧ IsKannappanWilsonEq testInvolution μ f₃ g₃ ∧
        ∃ (χ : TestSemigroup →ₙ* ℂ) (α₁ β₁ : ℂ), (α₁ ≠ 0 ∨ β₁ ≠ 0) ∧
          χ ≠ χ.comp testInvolution ∧
          (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) = (∫ᵛ s, χ (testInvolution s) ∂[mul ℝ ℂ; μ]) ∧
          (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) ≠ 0 ∧ (∀ x, f₃ x = α₁ * χ x + β₁ * χ (testInvolution x)) ∧
          ∀ x, g₃ x = (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) * ((χ x + χ (testInvolution x)) / 2)) ∧
      (∃ f₄ g₄ : TestSemigroup → ℂ, f₄ ≠ 0 ∧ g₄ ≠ 0 ∧ IsKannappanWilsonEq testInvolution μ f₄ g₄ ∧
        ∃ (χ : TestSemigroup →ₙ* ℂ) (φ : TestSemigroup → ℂ) (c γ₁ : ℂ),
          (∃ x, χ x ≠ 0) ∧ φ ≠ 0 ∧ FunctionalEquation.IsSpecialSineAddition φ χ ∧ c ≠ 0 ∧
          χ.comp testInvolution = χ ∧ (∀ x, φ (testInvolution x) = -φ x) ∧
          (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) ≠ 0 ∧ (∫ᵛ s, φ s ∂[mul ℝ ℂ; μ]) = 0 ∧
          (∀ x, f₄ x = c * (γ₁ * χ x + φ x)) ∧
          ∀ x, g₄ x = (∫ᵛ s, χ s ∂[mul ℝ ℂ; μ]) * χ x) := by
  let _ : MeasurableSpace TestSemigroup := ⊤
  have : MeasurableSingletonClass TestSemigroup := ⟨fun _ ↦ trivial⟩
  let z₁ : TestSemigroup := (1, Multiplicative.ofAdd (1, 2))
  let z₂ : TestSemigroup := (1, Multiplicative.ofAdd (2, 1))
  let μ : ComplexMeasure TestSemigroup :=
    VectorMeasure.dirac z₁ (1 : ℂ) + VectorMeasure.dirac z₂ (1 : ℂ)
  have hμ := (MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac
    (mem_center_testSemigroup 1 2)).add
    (MeasureTheory.ComplexMeasure.isCentralDiracSpan_dirac (mem_center_testSemigroup 2 1))
  have hint : ∀ k : TestSemigroup → ℂ, ∫ᵛ s, k s ∂[mul ℝ ℂ; μ] = k z₁ + k z₂ := fun k ↦ by
    dsimp only [μ]; rw [VectorMeasure.integral_add_vectorMeasure
      (MeasureTheory.ComplexMeasure.integrable_dirac_complex z₁ 1 k)
      (MeasureTheory.ComplexMeasure.integrable_dirac_complex z₂ 1 k),
      MeasureTheory.ComplexMeasure.integral_dirac_one,
      MeasureTheory.ComplexMeasure.integral_dirac_one]
  have hσz₁ : testInvolution z₁ = z₂ := Prod.ext (by decide) rfl
  have hσz₂ : testInvolution z₂ = z₁ := Prod.ext (by decide) rfl
  have hcz₁ : testChar z₁ = 2 := by change (2 : ℂ) ^ (1 : ℕ) = 2; norm_num
  have hcz₂ : testChar z₂ = 4 := by change (2 : ℂ) ^ (2 : ℕ) = 4; norm_num
  have hsz₁ : testCharSymm z₁ = 8 := by change (2 : ℂ) ^ (1 + 2) = 8; norm_num
  have hsz₂ : testCharSymm z₂ = 8 := by change (2 : ℂ) ^ (2 + 1) = 8; norm_num
  have hsin₁ : testSine z₁ = -8 := by
    change (((1 : ℕ) : ℂ) - ((2 : ℕ) : ℂ)) * testCharSymm z₁ = -8; rw [hsz₁]; norm_num
  have hsin₂ : testSine z₂ = 8 := by
    change (((2 : ℕ) : ℂ) - ((1 : ℕ) : ℂ)) * testCharSymm z₂ = 8; rw [hsz₂]; norm_num
  have hIch : ∫ᵛ s, testChar s ∂[mul ℝ ℂ; μ] = 6 := by rw [hint, hcz₁, hcz₂]; norm_num
  have hIchσ : ∫ᵛ s, testChar (testInvolution s) ∂[mul ℝ ℂ; μ] = 6 := by
    rw [hint, hσz₁, hσz₂, hcz₂, hcz₁]; norm_num
  have hIsym : ∫ᵛ s, testCharSymm s ∂[mul ℝ ℂ; μ] = 16 := by rw [hint, hsz₁, hsz₂]; norm_num
  have hIsine : ∫ᵛ s, testSine s ∂[mul ℝ ℂ; μ] = 0 := by rw [hint, hsin₁, hsin₂]; norm_num
  refine ⟨hμ, ?_, ?_, ?_⟩
  · let f₂ : TestSemigroup → ℂ := fun x ↦ 1 * testCharSymm x
    let g₂ : TestSemigroup → ℂ := fun x ↦
      (∫ᵛ s, testCharSymm s ∂[mul ℝ ℂ; μ]) *
        ((testCharSymm x + testCharSymm (testInvolution x)) / 2)
    have hf₂ : f₂ ≠ 0 := fun h0 ↦ by
      have hz : 1 * testCharSymm z₁ = 0 := congrFun h0 z₁; rw [hsz₁] at hz; norm_num at hz
    have hg₂ : g₂ ≠ 0 := fun h0 ↦ by
      have hz := congrFun h0 z₁; dsimp only [g₂, Pi.zero_apply] at hz
      rw [hIsym, hσz₁, hsz₁, hsz₂] at hz; norm_num at hz
    exact ⟨f₂, g₂, hf₂, hg₂, (kannappanWilson_classification testInvolution_involutive hμ hg₂).mpr
      (Or.inr (Or.inl ⟨testCharSymm, 1, one_ne_zero, by rw [hIsym]; norm_num, fun _ ↦ rfl,
        fun _ ↦ rfl⟩)), testCharSymm, 1, one_ne_zero, by rw [hIsym]; norm_num, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  · let f₃ : TestSemigroup → ℂ := fun x ↦ 1 * testChar x + 2 * testChar (testInvolution x)
    let g₃ : TestSemigroup → ℂ := fun x ↦
      (∫ᵛ s, testChar s ∂[mul ℝ ℂ; μ]) * ((testChar x + testChar (testInvolution x)) / 2)
    have hf₃ : f₃ ≠ 0 := fun h0 ↦ by
      have hz : 1 * testChar z₁ + 2 * testChar (testInvolution z₁) = 0 := congrFun h0 z₁
      rw [hσz₁, hcz₁, hcz₂] at hz; norm_num at hz
    have hg₃ : g₃ ≠ 0 := fun h0 ↦ by
      have hz := congrFun h0 z₁; dsimp only [g₃, Pi.zero_apply] at hz
      rw [hIch, hσz₁, hcz₁, hcz₂] at hz; norm_num at hz
    exact ⟨f₃, g₃, hf₃, hg₃, (kannappanWilson_classification testInvolution_involutive hμ hg₃).mpr
      (Or.inr (Or.inr (Or.inl ⟨testChar, 1, 2, Or.inl one_ne_zero,
        testChar_ne_comp_testInvolution, hIch.trans hIchσ.symm, by rw [hIch]; norm_num,
        fun _ ↦ rfl, fun _ ↦ rfl⟩))), testChar, 1, 2, Or.inl one_ne_zero,
      testChar_ne_comp_testInvolution, hIch.trans hIchσ.symm, by rw [hIch]; norm_num, fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  · let f₄ : TestSemigroup → ℂ := fun x ↦ 1 * (1 * testCharSymm x + testSine x)
    let g₄ : TestSemigroup → ℂ := fun x ↦ (∫ᵛ s, testCharSymm s ∂[mul ℝ ℂ; μ]) * testCharSymm x
    have hf₄ : f₄ ≠ 0 := fun h0 ↦ by
      have hz : 1 * (1 * testCharSymm z₂ + testSine z₂) = 0 := congrFun h0 z₂
      rw [hsz₂, hsin₂] at hz; norm_num at hz
    have hg₄ : g₄ ≠ 0 := fun h0 ↦ by
      have hz := congrFun h0 z₁; dsimp only [g₄, Pi.zero_apply] at hz
      rw [hIsym, hsz₁] at hz; norm_num at hz
    have hχ_ne : ∃ x : TestSemigroup, testCharSymm x ≠ 0 := ⟨z₁, by rw [hsz₁]; norm_num⟩
    exact ⟨f₄, g₄, hf₄, hg₄, (kannappanWilson_classification testInvolution_involutive hμ hg₄).mpr
      (Or.inr (Or.inr (Or.inr ⟨testCharSymm, testSine, 1, 1, hχ_ne, testSine_ne_zero,
        testSine_isSpecialSineAddition, one_ne_zero, testCharSymm_comp_testInvolution,
        testSine_odd, by rw [hIsym]; norm_num, hIsine, fun _ ↦ rfl, fun _ ↦ rfl⟩))),
      testCharSymm, testSine, 1, 1, hχ_ne, testSine_ne_zero, testSine_isSpecialSineAddition,
      one_ne_zero, testCharSymm_comp_testInvolution, testSine_odd, by rw [hIsym]; norm_num, hIsine,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

end Papers.arxiv_2405_03835.KannappanVanVleck
