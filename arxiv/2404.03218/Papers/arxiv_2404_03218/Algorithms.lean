/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinian Jin, Qin Huang, "An adaptive heavy
   ball method for ill-posed inverse problems", arXiv:2404.03218,
   https://arxiv.org/abs/2404.03218. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03218.Defs
public import Papers.arxiv_2404_03218.Solution

/-!
# Adaptive Heavy Ball Algorithms (Noisy and Exact Data)

Definitions and basic step-size and momentum coefficient bounds for Algorithm 1
(noisy data $y^\delta$) and Algorithm 2 (exact data $y$).

## Main declarations

- `StepSizeRule`, `AHBParams`, `AHBState`
- `ahbAlpha`, `ahbBeta`, `ahbStep`, `ahbSeq`
- `ahb0Alpha`, `ahb0Step`, `ahb0Seq`
- `ahbBeta_nonneg`, `ahbBeta_le_toReal`, `ahbBeta_quad_le`, `ahbBeta_quad_nonpos`
- `inner_adjoint_residual_ge`, `ahbAlpha_bounds`, `ahb0Alpha_bounds`.

## Source correspondence

- `main_2024.tex` (`arXiv:2404.03218`):
  - Step-size rules: `StepSizeRule`, `ahbAlpha`, `ahb0Alpha`.
  - Surrogate sequence: `ahbStep`, `ahb0Step`.
  - Noisy adaptive heavy ball method: `ahbSeq`.
  - Exact adaptive heavy ball method: `ahb0Seq`.

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2404_03218

section AlgorithmsDefs

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Step-size selection strategy: constant $\alpha_n = \mu_0 / L_{\max}^2$ or adaptive
$\alpha_n = \min\{\mu_0 \|r_n\|^2 / \|g_n\|^2, \mu_1\}$. -/
inductive StepSizeRule where
  | constant
  | adaptive
  deriving DecidableEq, Repr

/-- Hyperparameters $(\tau, \beta, \mu_0, \mu_1)$ for the adaptive heavy ball methods. -/
@[ext] structure AHBParams where
  /-- Step-size selection rule (`constant` or `adaptive`). -/
  rule : StepSizeRule
  /-- Discrepancy principle threshold parameter $\tau > 1$. -/
  τ : ℝ
  /-- Upper bound $\beta \in [0, \infty]$ on the momentum coefficient $\beta_n$. -/
  β : ℝ≥0∞
  /-- Adaptive step-size numerator weight $\mu_0 > 0$. -/
  μ₀ : ℝ
  /-- Step-size cap (and constant step-size value) $\mu_1 > 0$. -/
  μ₁ : ℝ

/-- Iteration state $(\xi_{n-1}, \xi_n, x_n, \tilde{\gamma}_n)$ at step $n \ge 0$. -/
@[ext] structure AHBState (X : Type*) where
  /-- Previous dual iterate $\xi_{n-1}$ (equal to $\xi_0$ at $n = 0$). -/
  xiPrev : X
  /-- Current dual iterate $\xi_n$. -/
  xi : X
  /-- Current primal iterate $x_n = \nabla \mathcal{R}^*(\xi_n)$. -/
  x : X
  /-- Recursive quadratic damping/curvature tracker $\tilde{\gamma}_n$. -/
  gammaTilde : ℝ

/-- Momentum coefficient $\beta_n^\delta$ in Algorithm 1 (step (iv)). -/
@[expose] noncomputable def ahbBeta (p : AHBParams) (σ : ℝ) (g m : X) (α gammaTilde : ℝ) : ℝ :=
  if _hm : ‖m‖ = 0 then 0
  else
    let raw := (α * ⟪g, m⟫_ℝ - 2 * σ * gammaTilde) / ‖m‖ ^ 2
    if p.β = ⊤ then max 0 raw else min (max 0 raw) p.β.toReal

/-- Definitional unfolding of `ahbBeta`. -/
theorem ahbBeta_def (p : AHBParams) (σ : ℝ) (g m : X) (α gammaTilde : ℝ) :
    ahbBeta p σ g m α gammaTilde =
      if ‖m‖ = 0 then 0
      else
        let raw := (α * ⟪g, m⟫_ℝ - 2 * σ * gammaTilde) / ‖m‖ ^ 2
        if p.β = ⊤ then max 0 raw else min (max 0 raw) p.β.toReal := rfl

/-- Nonnegativity of `ahbBeta` for any `p : AHBParams`. -/
theorem ahbBeta_nonneg (p : AHBParams) (σ : ℝ) (g m : X) (α gammaTilde : ℝ) :
    0 ≤ ahbBeta p σ g m α gammaTilde := by
  rw [ahbBeta_def]
  split_ifs with hm htop
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_min (le_max_left _ _) ENNReal.toReal_nonneg

/-- Upper bound `ahbBeta ≤ p.β.toReal` whenever `p.β ≠ ⊤`. -/
theorem ahbBeta_le_toReal {p : AHBParams} (hβ : p.β ≠ ⊤) (σ : ℝ) (g m : X) (α gammaTilde : ℝ) :
    ahbBeta p σ g m α gammaTilde ≤ p.β.toReal := by
  rw [ahbBeta_def]
  split_ifs with hm
  · exact ENNReal.toReal_nonneg
  · exact min_le_right _ _

/-- Quadratic optimality of `ahbBeta` when $m \ne 0$: for any $t \in [0, \beta]$,
$\frac{1}{4\sigma} \beta_n^2 \|m\|^2 + \beta_n \tilde{\gamma} -
\frac{1}{2\sigma} \alpha \beta_n \langle g, m \rangle \le
\frac{1}{4\sigma} t^2 \|m\|^2 + t \tilde{\gamma} -
\frac{1}{2\sigma} \alpha t \langle g, m \rangle$. -/
theorem ahbBeta_quad_le {p : AHBParams} {σ : ℝ} (hσ : 0 < σ) (g : X) {m : X} (hm : m ≠ 0)
    (α gammaTilde : ℝ) {t : ℝ} (ht0 : 0 ≤ t) (htβ : (ENNReal.ofReal t) ≤ p.β) :
    (1 / (4 * σ)) * (ahbBeta p σ g m α gammaTilde) ^ 2 * ‖m‖ ^ 2 +
        ahbBeta p σ g m α gammaTilde * gammaTilde -
        (1 / (2 * σ)) * α * ahbBeta p σ g m α gammaTilde * ⟪g, m⟫_ℝ ≤
      (1 / (4 * σ)) * t ^ 2 * ‖m‖ ^ 2 + t * gammaTilde -
        (1 / (2 * σ)) * α * t * ⟪g, m⟫_ℝ := by
  have hm_norm : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
  rw [ahbBeta_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm_norm]
  have hm_pos : 0 < ‖m‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hm)
  set raw : ℝ := (α * ⟪g, m⟫_ℝ - 2 * σ * gammaTilde) / ‖m‖ ^ 2
  have hquad_eq : ∀ s : ℝ,
      (1 / (4 * σ)) * s ^ 2 * ‖m‖ ^ 2 + s * gammaTilde - (1 / (2 * σ)) * α * s * ⟪g, m⟫_ℝ =
        (‖m‖ ^ 2 / (4 * σ)) * (s - raw) ^ 2 - (‖m‖ ^ 2 / (4 * σ)) * raw ^ 2 := by
    intro s
    have hraw : raw * ‖m‖ ^ 2 = α * ⟪g, m⟫_ℝ - 2 * σ * gammaTilde :=
      div_mul_cancel₀ _ hm_pos.ne'
    have h1 : 1 / (4 * σ) * s ^ 2 * ‖m‖ ^ 2 + s * gammaTilde - 1 / (2 * σ) * α * s * ⟪g, m⟫_ℝ =
        (s ^ 2 * ‖m‖ ^ 2 - 2 * s * (α * ⟪g, m⟫_ℝ - 2 * σ * gammaTilde)) / (4 * σ) := by
      field_simp [hσ.ne']
      ring
    have h2 : ‖m‖ ^ 2 / (4 * σ) * (s - raw) ^ 2 - ‖m‖ ^ 2 / (4 * σ) * raw ^ 2 =
        (s ^ 2 * ‖m‖ ^ 2 - 2 * s * (raw * ‖m‖ ^ 2)) / (4 * σ) := by
      field_simp [hσ.ne']
      ring
    rw [h1, h2, hraw]
  dsimp only
  split_ifs with htop
  · rw [hquad_eq, hquad_eq]
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    by_cases hraw0 : raw ≤ 0
    · rw [max_eq_left hraw0]; nlinarith
    · push Not at hraw0; rw [max_eq_right hraw0.le]; nlinarith
  · rw [hquad_eq, hquad_eq]
    refine sub_le_sub_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
    have ht_toReal : t ≤ p.β.toReal := by
      simpa [ENNReal.toReal_ofReal ht0] using ENNReal.toReal_mono htop htβ
    set b : ℝ := min (max 0 raw) p.β.toReal
    by_cases hraw0 : raw ≤ 0
    · have hb0 : b = 0 := by
        dsimp only [b]; rw [max_eq_left hraw0, min_eq_left ENNReal.toReal_nonneg]
      rw [hb0]; nlinarith
    · push Not at hraw0
      by_cases hrawβ : raw ≤ p.β.toReal
      · have hbr : b = raw := by
          dsimp only [b]; rw [max_eq_right hraw0.le, min_eq_left hrawβ]
        rw [hbr, sub_self, sq, zero_mul]; exact sq_nonneg _
      · push Not at hrawβ
        have hbβ : b = p.β.toReal := by
          dsimp only [b]; rw [max_eq_right hraw0.le, min_eq_right hrawβ.le]
        rw [hbβ]; nlinarith

/-- Nonpositivity of the momentum quadratic term in `ahbBeta`, holding for all $m \in X$. -/
theorem ahbBeta_quad_nonpos (p : AHBParams) {σ : ℝ} (hσ : 0 < σ) (g m : X) (α gammaTilde : ℝ) :
    (1 / (4 * σ)) * (ahbBeta p σ g m α gammaTilde) ^ 2 * ‖m‖ ^ 2 +
        ahbBeta p σ g m α gammaTilde * gammaTilde -
        (1 / (2 * σ)) * α * ahbBeta p σ g m α gammaTilde * ⟪g, m⟫_ℝ ≤ 0 := by
  by_cases hm : m = 0
  · simp [ahbBeta_def, hm]
  · have h := ahbBeta_quad_le (p := p) hσ g hm α gammaTilde le_rfl (by simp)
    simpa using h

end AlgorithmsDefs

section AlgorithmsAlpha

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {R : X → EReal} {σ : ℝ} {F : X → Y} {D : Set X} {y : Y}
  {x₀ ξ₀ : X} {ρ : ℝ} {L : X → (X →L[ℝ] Y)} {η Lmax : ℝ}

/-- Step-size $\alpha_n^\delta$ in Algorithm 1. -/
@[expose] noncomputable def ahbAlpha (p : AHBParams) (F : X → Y) (L : X → (X →L[ℝ] Y))
    (Lmax : ℝ) (yδ : Y) (δ : ℝ) (x : X) : ℝ :=
  match p.rule with
  | .constant => p.μ₀ / Lmax ^ 2
  | .adaptive =>
    let r := F x - yδ
    let g := (L x).adjoint r
    if p.τ * δ < ‖r‖ then min (p.μ₀ * ‖r‖ ^ 2 / ‖g‖ ^ 2) p.μ₁ else 0

/-- Definitional unfolding of `ahbAlpha`. -/
theorem ahbAlpha_def (p : AHBParams) (F : X → Y) (L : X → (X →L[ℝ] Y)) (Lmax : ℝ)
    (yδ : Y) (δ : ℝ) (x : X) :
    ahbAlpha p F L Lmax yδ δ x =
      match p.rule with
      | .constant => p.μ₀ / Lmax ^ 2
      | .adaptive =>
        let r := F x - yδ
        let g := (L x).adjoint r
        if p.τ * δ < ‖r‖ then min (p.μ₀ * ‖r‖ ^ 2 / ‖g‖ ^ 2) p.μ₁ else 0 := rfl

/-- Step-size $\alpha_n$ in Algorithm 2 (step (ii)) for exact data $y$. -/
@[expose] noncomputable def ahb0Alpha (p : AHBParams) (F : X → Y) (L : X → (X →L[ℝ] Y))
    (Lmax : ℝ) (y : Y) (x : X) : ℝ :=
  match p.rule with
  | .constant => p.μ₀ / Lmax ^ 2
  | .adaptive =>
    let r := F x - y
    let g := (L x).adjoint r
    if 0 < ‖r‖ then min (p.μ₀ * ‖r‖ ^ 2 / ‖g‖ ^ 2) p.μ₁ else 0

/-- Definitional unfolding of `ahb0Alpha`. -/
theorem ahb0Alpha_def (p : AHBParams) (F : X → Y) (L : X → (X →L[ℝ] Y)) (Lmax : ℝ)
    (y : Y) (x : X) :
    ahb0Alpha p F L Lmax y x =
      match p.rule with
      | .constant => p.μ₀ / Lmax ^ 2
      | .adaptive =>
        let r := F x - y
        let g := (L x).adjoint r
        if 0 < ‖r‖ then min (p.μ₀ * ‖r‖ ^ 2 / ‖g‖ ^ 2) p.μ₁ else 0 := rfl

/-- Nonnegativity of `ahbAlpha` when `0 ≤ p.μ₀` and `0 ≤ p.μ₁`. -/
theorem ahbAlpha_nonneg {p : AHBParams} (hμ₀ : 0 ≤ p.μ₀) (hμ₁ : 0 ≤ p.μ₁)
    (F : X → Y) (L : X → (X →L[ℝ] Y)) (Lmax : ℝ) (yδ : Y) (δ : ℝ) (x : X) :
    0 ≤ ahbAlpha p F L Lmax yδ δ x := by
  rw [ahbAlpha_def]
  cases p.rule
  · positivity
  · dsimp only
    split_ifs
    · exact le_min (by positivity) hμ₁
    · exact le_rfl

/-- Upper bound `ahbAlpha ≤ max (p.μ₀ / Lmax ^ 2) p.μ₁` when `0 ≤ p.μ₀` and `0 ≤ p.μ₁`. -/
theorem ahbAlpha_le_max {p : AHBParams} (_hμ₀ : 0 ≤ p.μ₀) (_hμ₁ : 0 ≤ p.μ₁)
    (F : X → Y) (L : X → (X →L[ℝ] Y)) (Lmax : ℝ) (yδ : Y) (δ : ℝ) (x : X) :
    ahbAlpha p F L Lmax yδ δ x ≤ max (p.μ₀ / Lmax ^ 2) p.μ₁ := by
  rw [ahbAlpha_def]
  cases p.rule
  · exact le_max_left _ _
  · dsimp only
    split_ifs
    · exact (min_le_right _ _).trans (le_max_right _ _)
    · exact le_trans (by positivity) (le_max_right _ _)

/-- Nonnegativity of `ahb0Alpha` when `0 ≤ p.μ₀` and `0 ≤ p.μ₁`. -/
theorem ahb0Alpha_nonneg {p : AHBParams} (hμ₀ : 0 ≤ p.μ₀) (hμ₁ : 0 ≤ p.μ₁)
    (F : X → Y) (L : X → (X →L[ℝ] Y)) (Lmax : ℝ) (y : Y) (x : X) :
    0 ≤ ahb0Alpha p F L Lmax y x := by
  rw [ahb0Alpha_def]
  cases p.rule
  · positivity
  · dsimp only
    split_ifs
    · exact le_min (by positivity) hμ₁
    · exact le_rfl

/-- Upper bound `ahb0Alpha ≤ max (p.μ₀ / Lmax ^ 2) p.μ₁` when `0 ≤ p.μ₀` and `0 ≤ p.μ₁`. -/
theorem ahb0Alpha_le_max {p : AHBParams} (_hμ₀ : 0 ≤ p.μ₀) (_hμ₁ : 0 ≤ p.μ₁)
    (F : X → Y) (L : X → (X →L[ℝ] Y)) (Lmax : ℝ) (y : Y) (x : X) :
    ahb0Alpha p F L Lmax y x ≤ max (p.μ₀ / Lmax ^ 2) p.μ₁ := by
  rw [ahb0Alpha_def]
  cases p.rule
  · exact le_max_left _ _
  · dsimp only
    split_ifs
    · exact (min_le_right _ _).trans (le_max_right _ _)
    · exact le_trans (by positivity) (le_max_right _ _)

/-- One step of the noisy adaptive heavy ball method (Algorithm 1). -/
@[expose] noncomputable def ahbStep (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (yδ : Y) (δ : ℝ) (s : AHBState X) : AHBState X :=
  let r := F s.x - yδ
  let g := (L s.x).adjoint r
  let α := ahbAlpha p F L Lmax yδ δ s.x
  let m := s.xi - s.xiPrev
  let βn := ahbBeta p σ g m α s.gammaTilde
  let xiNext := s.xi - α • g + βn • m
  let xNext := conjGrad R xiNext
  let mNext := xiNext - s.xi
  let gammaNext := ⟪mNext, xNext - s.x⟫_ℝ - (1 - η) * α * ‖r‖ ^ 2 +
    (1 + η) * α * δ * ‖r‖ + βn * s.gammaTilde
  { xiPrev := s.xi, xi := xiNext, x := xNext, gammaTilde := gammaNext }

/-- Sequence of states generated by Algorithm 1 starting from $\xi_0$. -/
@[expose] noncomputable def ahbSeq (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (yδ : Y) (δ : ℝ) (ξ₀ : X) : ℕ → AHBState X
  | 0 => { xiPrev := ξ₀, xi := ξ₀, x := conjGrad R ξ₀, gammaTilde := 0 }
  | n + 1 => ahbStep p R σ F L η Lmax yδ δ (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n)

/-- One step of the exact-data adaptive heavy ball method (Algorithm 2). -/
@[expose] noncomputable def ahb0Step (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (s : AHBState X) : AHBState X :=
  let r := F s.x - y
  let g := (L s.x).adjoint r
  let α := ahb0Alpha p F L Lmax y s.x
  let m := s.xi - s.xiPrev
  let βn := ahbBeta p σ g m α s.gammaTilde
  let xiNext := s.xi - α • g + βn • m
  let xNext := conjGrad R xiNext
  let mNext := xiNext - s.xi
  let gammaNext := ⟪mNext, xNext - s.x⟫_ℝ - (1 - η) * α * ‖r‖ ^ 2 + βn * s.gammaTilde
  { xiPrev := s.xi, xi := xiNext, x := xNext, gammaTilde := gammaNext }

/-- Sequence of states generated by Algorithm 2 starting from $\xi_0$. -/
@[expose] noncomputable def ahb0Seq (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) : ℕ → AHBState X
  | 0 => { xiPrev := ξ₀, xi := ξ₀, x := conjGrad R ξ₀, gammaTilde := 0 }
  | n + 1 => ahb0Step p R σ F L η Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n)

/-- Base case of `ahbSeq` at `n = 0`. -/
@[simp] theorem ahbSeq_zero (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (yδ : Y) (δ : ℝ) (ξ₀ : X) :
    ahbSeq p R σ F L η Lmax yδ δ ξ₀ 0 =
      { xiPrev := ξ₀, xi := ξ₀, x := conjGrad R ξ₀, gammaTilde := 0 } := rfl

/-- Inductive step of `ahbSeq` at `n + 1`. -/
@[simp] theorem ahbSeq_succ (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (yδ : Y) (δ : ℝ) (ξ₀ : X) (n : ℕ) :
    ahbSeq p R σ F L η Lmax yδ δ ξ₀ (n + 1) =
      ahbStep p R σ F L η Lmax yδ δ (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n) := rfl

/-- Base case of `ahb0Seq` at `n = 0`. -/
@[simp] theorem ahb0Seq_zero (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) :
    ahb0Seq p R σ F L η Lmax y ξ₀ 0 =
      { xiPrev := ξ₀, xi := ξ₀, x := conjGrad R ξ₀, gammaTilde := 0 } := rfl

/-- Inductive step of `ahb0Seq` at `n + 1`. -/
@[simp] theorem ahb0Seq_succ (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) (n : ℕ) :
    ahb0Seq p R σ F L η Lmax y ξ₀ (n + 1) =
      ahb0Step p R σ F L η Lmax y (ahb0Seq p R σ F L η Lmax y ξ₀ n) := rfl

/-- Definitional unfolding of `ahbStep`. -/
theorem ahbStep_def (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (yδ : Y) (δ : ℝ) (s : AHBState X) :
    ahbStep p R σ F L η Lmax yδ δ s =
      let r := F s.x - yδ
      let g := (L s.x).adjoint r
      let α := ahbAlpha p F L Lmax yδ δ s.x
      let m := s.xi - s.xiPrev
      let βn := ahbBeta p σ g m α s.gammaTilde
      let xiNext := s.xi - α • g + βn • m
      let xNext := conjGrad R xiNext
      let mNext := xiNext - s.xi
      let gammaNext := ⟪mNext, xNext - s.x⟫_ℝ - (1 - η) * α * ‖r‖ ^ 2 +
        (1 + η) * α * δ * ‖r‖ + βn * s.gammaTilde
      { xiPrev := s.xi, xi := xiNext, x := xNext, gammaTilde := gammaNext } := rfl

/-- Definitional unfolding of `ahb0Step`. -/
theorem ahb0Step_def (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (s : AHBState X) :
    ahb0Step p R σ F L η Lmax y s =
      let r := F s.x - y
      let g := (L s.x).adjoint r
      let α := ahb0Alpha p F L Lmax y s.x
      let m := s.xi - s.xiPrev
      let βn := ahbBeta p σ g m α s.gammaTilde
      let xiNext := s.xi - α • g + βn • m
      let xNext := conjGrad R xiNext
      let mNext := xiNext - s.xi
      let gammaNext := ⟪mNext, xNext - s.x⟫_ℝ - (1 - η) * α * ‖r‖ ^ 2 + βn * s.gammaTilde
      { xiPrev := s.xi, xi := xiNext, x := xNext, gammaTilde := gammaNext } := rfl

/-- In `ahbSeq`, `x` at step `n` equals `conjGrad R (xi n)`. -/
theorem ahbSeq_x_eq_conjGrad (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (yδ : Y) (δ : ℝ) (ξ₀ : X) (n : ℕ) :
    (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).x =
      conjGrad R (ahbSeq p R σ F L η Lmax yδ δ ξ₀ n).xi := by
  cases n <;> rfl

/-- In `ahb0Seq`, `x` at step `n` equals `conjGrad R (xi n)`. -/
theorem ahb0Seq_x_eq_conjGrad (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) (n : ℕ) :
    (ahb0Seq p R σ F L η Lmax y ξ₀ n).x =
      conjGrad R (ahb0Seq p R σ F L η Lmax y ξ₀ n).xi := by
  cases n <;> rfl

/-- At `n = 0`, `xi - xiPrev = 0` in `ahbSeq`. -/
theorem ahbSeq_zero_m (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (yδ : Y) (δ : ℝ) (ξ₀ : X) :
    (ahbSeq p R σ F L η Lmax yδ δ ξ₀ 0).xi - (ahbSeq p R σ F L η Lmax yδ δ ξ₀ 0).xiPrev = 0 := by
  simp

/-- At `n = 0`, `xi - xiPrev = 0` in `ahb0Seq`. -/
theorem ahb0Seq_zero_m (p : AHBParams) (R : X → EReal) (σ : ℝ) (F : X → Y)
    (L : X → (X →L[ℝ] Y)) (η Lmax : ℝ) (y : Y) (ξ₀ : X) :
    (ahb0Seq p R σ F L η Lmax y ξ₀ 0).xi - (ahb0Seq p R σ F L η Lmax y ξ₀ 0).xiPrev = 0 := by
  simp

/-- Coercivity lower bound on `(L x).adjoint (F x - y)` for $x \in B_{2\rho}(x_0)$:
$\langle (L x)^*(F x - y), x - x^\dagger \rangle \ge (1 - \eta) \|F x - y\|^2$. -/
theorem inner_adjoint_residual_ge (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {x : X} (hxB : x ∈ Metric.closedBall x₀ (2 * ρ)) :
    (1 - η) * ‖F x - y‖ ^ 2 ≤
      ⟪(L x).adjoint (F x - y), x - rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax⟫_ℝ := by
  set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
  have hxDagB := rMinimizer_mem_closedBall_two_rho hA
  have hxDagF := rMinimizer_apply_eq hA
  have hadj : ⟪(L x).adjoint (F x - y), x - xDag⟫_ℝ = ⟪F x - y, L x (x - xDag)⟫_ℝ :=
    ContinuousLinearMap.adjoint_inner_left (L x) (x - xDag) (F x - y)
  have hdecomp : L x (x - xDag) = (F x - y) + (F xDag - F x - L x (xDag - x)) := by
    rw [hxDagF, show xDag - x = -(x - xDag) by abel, map_neg]; abel
  rw [hadj, hdecomp, inner_add_right, real_inner_self_eq_norm_sq]
  have hcone : ‖F xDag - F x - L x (xDag - x)‖ ≤ η * ‖F x - y‖ := by
    have hc := hA.tangentialConeOn.2.2.2.2.2 xDag hxDagB x hxB
    change ‖F xDag - F x - L x (xDag - x)‖ ≤ η * ‖F xDag - F x‖ at hc
    calc ‖F xDag - F x - L x (xDag - x)‖ ≤ η * ‖F xDag - F x‖ := hc
      _ = η * ‖y - F x‖ := by rw [hxDagF]
      _ = η * ‖F x - y‖ := by rw [norm_sub_rev]
  have hinner_ge : -(‖F x - y‖ * (η * ‖F x - y‖)) ≤
      ⟪F x - y, F xDag - F x - L x (xDag - x)⟫_ℝ := by
    have h1 := neg_abs_le ⟪F x - y, F xDag - F x - L x (xDag - x)⟫_ℝ
    have h2 : |⟪F x - y, F xDag - F x - L x (xDag - x)⟫_ℝ| ≤
        ‖F x - y‖ * ‖F xDag - F x - L x (xDag - x)‖ := abs_real_inner_le_norm _ _
    have h3 : ‖F x - y‖ * ‖F xDag - F x - L x (xDag - x)‖ ≤ ‖F x - y‖ * (η * ‖F x - y‖) :=
      mul_le_mul_of_nonneg_left hcone (norm_nonneg _)
    linarith
  linarith

/-- Uniform positive lower bound and quadratic upper bound on `ahbAlpha` when `x ∈ B_{2ρ}(x₀)`
and `p.τ * δ < ‖F x - yδ‖` with `1 < p.τ` and `1 - (1 + η) / p.τ - η > 0`. -/
theorem ahbAlpha_bounds (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hτ : 1 < p.τ) (hμ₀ : 0 < p.μ₀) (_hμ₁ : 0 < p.μ₁)
    (hc_pos : 0 < 1 - (1 + η) / p.τ - η)
    {yδ : Y} {δ : ℝ} (hδ : 0 ≤ δ) (hyδ : ‖yδ - y‖ ≤ δ)
    {x : X} (hxB : x ∈ Metric.closedBall x₀ (2 * ρ))
    (hres : p.τ * δ < ‖F x - yδ‖) :
    min (p.μ₀ / Lmax ^ 2) p.μ₁ ≤ ahbAlpha p F L Lmax yδ δ x ∧
      ahbAlpha p F L Lmax yδ δ x * ‖(L x).adjoint (F x - yδ)‖ ^ 2 ≤ p.μ₀ * ‖F x - yδ‖ ^ 2 := by
  set r : Y := F x - yδ
  set g : X := (L x).adjoint r
  have hτ_pos : 0 < p.τ := by linarith
  have hr_pos : 0 < ‖r‖ := lt_of_le_of_lt (mul_nonneg hτ_pos.le hδ) hres
  have hLmax : 0 < Lmax := hA.tangentialConeOn.2.2.1
  have hLx_le : ‖L x‖ ≤ Lmax := hA.tangentialConeOn.2.2.2.2.1 x hxB
  have hg_le : ‖g‖ ≤ Lmax * ‖r‖ := by
    calc ‖(L x).adjoint r‖ ≤ ‖(L x).adjoint‖ * ‖r‖ := (L x).adjoint.le_opNorm r
      _ = ‖L x‖ * ‖r‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ Lmax * ‖r‖ := mul_le_mul_of_nonneg_right hLx_le (norm_nonneg r)
  have hg_sq_le : ‖g‖ ^ 2 ≤ Lmax ^ 2 * ‖r‖ ^ 2 := by
    calc ‖g‖ ^ 2 ≤ (Lmax * ‖r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg_le 2
      _ = Lmax ^ 2 * ‖r‖ ^ 2 := by ring
  rw [ahbAlpha_def]
  cases hrule : p.rule
  · refine ⟨min_le_left _ _, ?_⟩
    have hdiv : p.μ₀ / Lmax ^ 2 * ‖g‖ ^ 2 ≤ p.μ₀ / Lmax ^ 2 * (Lmax ^ 2 * ‖r‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hg_sq_le (by positivity)
    have heq : p.μ₀ / Lmax ^ 2 * (Lmax ^ 2 * ‖r‖ ^ 2) = p.μ₀ * ‖r‖ ^ 2 := by
      field_simp [hLmax.ne']
    linarith
  · dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hres h]
    have hg_ne : g ≠ 0 := by
      intro hg0
      set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
      have hxDagB := rMinimizer_mem_closedBall_two_rho hA
      have hxDagF : F xDag = y := rMinimizer_apply_eq hA
      have hadj0 : ⟪r, L x (x - xDag)⟫_ℝ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left]
        change ⟪g, x - xDag⟫_ℝ = 0
        rw [hg0, inner_zero_left]
      have hdecomp : L x (x - xDag) = r + (yδ - y) + (F xDag - F x - L x (xDag - x)) := by
        dsimp only [r]; rw [hxDagF, show xDag - x = -(x - xDag) by abel, map_neg]; abel
      have hid : ‖r‖ ^ 2 + ⟪r, yδ - y⟫_ℝ + ⟪r, F xDag - F x - L x (xDag - x)⟫_ℝ = 0 := by
        have h1 : ⟪r, L x (x - xDag)⟫_ℝ =
            ‖r‖ ^ 2 + ⟪r, yδ - y⟫_ℝ + ⟪r, F xDag - F x - L x (xDag - x)⟫_ℝ := by
          rw [hdecomp, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq]
        linarith
      have hcs1 : |⟪r, yδ - y⟫_ℝ| ≤ ‖r‖ * δ :=
        (abs_real_inner_le_norm r (yδ - y)).trans (mul_le_mul_of_nonneg_left hyδ (norm_nonneg r))
      have hcone : ‖F xDag - F x - L x (xDag - x)‖ ≤ η * ‖y - F x‖ := by
        have hc := hA.tangentialConeOn.2.2.2.2.2 xDag hxDagB x hxB
        change ‖F xDag - F x - L x (xDag - x)‖ ≤ η * ‖F xDag - F x‖ at hc
        calc ‖F xDag - F x - L x (xDag - x)‖ ≤ η * ‖F xDag - F x‖ := hc
          _ = η * ‖y - F x‖ := by rw [hxDagF]
      have hyFx : ‖y - F x‖ ≤ ‖r‖ + δ := by
        have : y - F x = (y - yδ) - r := by dsimp only [r]; abel
        calc ‖y - F x‖ = ‖(y - yδ) - r‖ := congrArg norm this
          _ ≤ ‖y - yδ‖ + ‖r‖ := norm_sub_le _ _
          _ = ‖yδ - y‖ + ‖r‖ := by rw [norm_sub_rev]
          _ ≤ δ + ‖r‖ := add_le_add hyδ le_rfl
          _ = ‖r‖ + δ := add_comm _ _
      have hcs2 : |⟪r, F xDag - F x - L x (xDag - x)⟫_ℝ| ≤ ‖r‖ * (η * (‖r‖ + δ)) := by
        refine (abs_real_inner_le_norm _ _).trans ?_
        refine mul_le_mul_of_nonneg_left (hcone.trans ?_) (norm_nonneg r)
        exact mul_le_mul_of_nonneg_left hyFx hA.tangentialConeOn.1
      have hδ_lt : δ < ‖r‖ / p.τ := (lt_div_iff₀' hτ_pos).mpr hres
      have hpos_rhs : 0 < (1 - (1 + η) / p.τ - η) * ‖r‖ ^ 2 :=
        mul_pos hc_pos (sq_pos_of_pos hr_pos)
      have h1 := neg_abs_le ⟪r, yδ - y⟫_ℝ
      have h2 := neg_abs_le ⟪r, F xDag - F x - L x (xDag - x)⟫_ℝ
      have h3 : (1 + η) * δ < (1 + η) * (‖r‖ / p.τ) :=
        mul_lt_mul_of_pos_left hδ_lt (by linarith [hA.tangentialConeOn.1])
      have h4 : (1 + η) * (‖r‖ / p.τ) * ‖r‖ = ((1 + η) / p.τ) * ‖r‖ ^ 2 := by ring
      have h5 : ‖r‖ * (δ + η * (‖r‖ + δ)) < ‖r‖ ^ 2 := by
        have hsum : ‖r‖ * (δ + η * (‖r‖ + δ)) =
            ‖r‖ * ((1 + η) * δ) + η * ‖r‖ ^ 2 := by ring
        have hlt : ‖r‖ * ((1 + η) * δ) < ‖r‖ * ((1 + η) * (‖r‖ / p.τ)) :=
          mul_lt_mul_of_pos_left h3 hr_pos
        nlinarith
      linarith
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    refine ⟨min_le_min ?_ le_rfl, ?_⟩
    · rw [le_div_iff₀ hg_pos, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hLmax)]
      nlinarith
    · calc min (p.μ₀ * ‖r‖ ^ 2 / ‖g‖ ^ 2) p.μ₁ * ‖g‖ ^ 2 ≤
            (p.μ₀ * ‖r‖ ^ 2 / ‖g‖ ^ 2) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ = p.μ₀ * ‖r‖ ^ 2 := div_mul_cancel₀ _ hg_pos.ne'

/-- Uniform positive lower bound and quadratic upper bound on `ahb0Alpha` when `x ∈ B_{2ρ}(x₀)`
and `F x ≠ y`. -/
theorem ahb0Alpha_bounds (hA : InverseProblemAssumptions R σ F D y x₀ ξ₀ ρ L η Lmax)
    {p : AHBParams} (hμ₀ : 0 < p.μ₀) (_hμ₁ : 0 < p.μ₁)
    {x : X} (hxB : x ∈ Metric.closedBall x₀ (2 * ρ)) (hres : F x ≠ y) :
    min (p.μ₀ / Lmax ^ 2) p.μ₁ ≤ ahb0Alpha p F L Lmax y x ∧
      ahb0Alpha p F L Lmax y x * ‖(L x).adjoint (F x - y)‖ ^ 2 ≤ p.μ₀ * ‖F x - y‖ ^ 2 := by
  set r : Y := F x - y
  set g : X := (L x).adjoint r
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr hres
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
  have hLmax : 0 < Lmax := hA.tangentialConeOn.2.2.1
  have hLx_le : ‖L x‖ ≤ Lmax := hA.tangentialConeOn.2.2.2.2.1 x hxB
  have hg_le : ‖g‖ ≤ Lmax * ‖r‖ := by
    calc ‖(L x).adjoint r‖ ≤ ‖(L x).adjoint‖ * ‖r‖ := (L x).adjoint.le_opNorm r
      _ = ‖L x‖ * ‖r‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ Lmax * ‖r‖ := mul_le_mul_of_nonneg_right hLx_le (norm_nonneg r)
  have hg_sq_le : ‖g‖ ^ 2 ≤ Lmax ^ 2 * ‖r‖ ^ 2 := by
    calc ‖g‖ ^ 2 ≤ (Lmax * ‖r‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg_le 2
      _ = Lmax ^ 2 * ‖r‖ ^ 2 := by ring
  rw [ahb0Alpha_def]
  cases hrule : p.rule
  · refine ⟨min_le_left _ _, ?_⟩
    have hdiv : p.μ₀ / Lmax ^ 2 * ‖g‖ ^ 2 ≤ p.μ₀ / Lmax ^ 2 * (Lmax ^ 2 * ‖r‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hg_sq_le (by positivity)
    have heq : p.μ₀ / Lmax ^ 2 * (Lmax ^ 2 * ‖r‖ ^ 2) = p.μ₀ * ‖r‖ ^ 2 := by
      field_simp [hLmax.ne']
    linarith
  · dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hr_pos h]
    have hg_ne : g ≠ 0 := by
      intro hg0
      set xDag := rMinimizer R σ F D y x₀ ξ₀ ρ L η Lmax
      have hcoerc := inner_adjoint_residual_ge hA hxB
      change (1 - η) * ‖r‖ ^ 2 ≤ ⟪g, x - xDag⟫_ℝ at hcoerc
      rw [hg0, inner_zero_left] at hcoerc
      have hpos : 0 < (1 - η) * ‖r‖ ^ 2 :=
        mul_pos (sub_pos.mpr hA.tangentialConeOn.2.1) (sq_pos_of_pos hr_pos)
      linarith
    have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg_ne)
    refine ⟨min_le_min ?_ le_rfl, ?_⟩
    · rw [le_div_iff₀ hg_pos, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hLmax)]
      nlinarith
    · calc min (p.μ₀ * ‖r‖ ^ 2 / ‖g‖ ^ 2) p.μ₁ * ‖g‖ ^ 2 ≤
            (p.μ₀ * ‖r‖ ^ 2 / ‖g‖ ^ 2) * ‖g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ = p.μ₀ * ‖r‖ ^ 2 := div_mul_cancel₀ _ hg_pos.ne'

end AlgorithmsAlpha

attribute [nolint defsWithUnderscore]
  instDecidableEqStepSizeRule instReprStepSizeRule instReprStepSizeRule.repr
  AHBParams.rule AHBParams.τ AHBParams.β AHBParams.μ₀ AHBParams.μ₁
  AHBState.xiPrev AHBState.xi AHBState.x AHBState.gammaTilde
  ahbBeta ahbAlpha ahb0Alpha ahbStep ahbSeq ahb0Step ahb0Seq

end Papers.arxiv_2404_03218
