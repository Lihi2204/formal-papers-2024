module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Ivanov, Emanuele Viola, "Resilient
   functions: Optimized, simplified, and generalized", arXiv:2406.19467,
   https://arxiv.org/abs/2406.19467. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.Expander.Walk
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2406_19467.Defs
import CslibFrontier.Foundations.Combinatorics.Expander.Hitting
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.BigOperators.Balance
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expander-Walk Samplers, `ℓ`-Wise Uniformity, and Reed–Solomon Designs

Formalizes Theorem 12 (`thm:sampler-walk`, Rao–Regev [RR17]), Proposition 18
(`prop:c-wise-sampler`), and Fact 14 (`fact:rs-design` — boundary counterexample and
zero-constant-term repair) of `AL_june26.tex` (`arXiv:2406.19467`).
-/

public section

namespace Papers.arxiv_2406_19467

open Finset
open Cslib.RotationMap
open scoped BigOperators

/-! ### Section 1: Time-Varying Expander-Walk MGF (`thm:sampler-walk`, Theorem 12) -/

/-- Exact `2 × 2` symmetric matrix Euclidean-norm step bound used for time-varying expander walks:
for `1 ≤ A`, `0 ≤ B`, `0 ≤ C ≤ 1 / 2`, `ρ = A + 2 B^2`, and `a, Z ≥ 0`,
`(A a + B Z)^2 + (B a + C Z)^2 ≤ ρ^2 (a^2 + Z^2)`. -/
private theorem two_by_two_step_sq {A B C ρ a Z : ℝ}
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hC0 : 0 ≤ C) (hC1 : C ≤ 1 / 2)
    (hρ : ρ = A + 2 * B ^ 2) :
    (A * a + B * Z) ^ 2 + (B * a + C * Z) ^ 2 ≤ ρ ^ 2 * (a ^ 2 + Z ^ 2) := by
  rcases hB.eq_or_lt with rfl | hBpos
  · subst hρ
    have : A ^ 2 - C ^ 2 ≥ 0 := by nlinarith
    nlinarith [sq_nonneg Z]
  set q₁ : ℝ := ρ ^ 2 - A ^ 2 - B ^ 2
  set q₂ : ℝ := ρ ^ 2 - B ^ 2 - C ^ 2
  set q₁₂ : ℝ := B * (A + C)
  have hq₁_pos : 0 < q₁ := by
    have : q₁ = B ^ 2 * (4 * A + 4 * B ^ 2 - 1) := by simp only [q₁, hρ]; ring
    rw [this]
    have h1 : 0 < B ^ 2 := sq_pos_of_pos hBpos
    have h2 : 0 < 4 * A + 4 * B ^ 2 - 1 := by nlinarith
    exact mul_pos h1 h2
  have hdet : 0 ≤ q₁ * q₂ - q₁₂ ^ 2 := by
    have hid : q₁ * q₂ - q₁₂ ^ 2 =
        ((ρ - A) * (ρ - C) - B ^ 2) * ((ρ + A) * (ρ + C) - B ^ 2) := by
      simp only [q₁, q₂, q₁₂]; ring
    rw [hid]
    have hρ1 : 1 ≤ ρ := by nlinarith [sq_nonneg B]
    have hf1 : 0 ≤ (ρ - A) * (ρ - C) - B ^ 2 := by nlinarith
    have hf2 : 0 ≤ (ρ + A) * (ρ + C) - B ^ 2 := by nlinarith
    exact mul_nonneg hf1 hf2
  have hkey : q₁ * (ρ ^ 2 * (a ^ 2 + Z ^ 2) - (A * a + B * Z) ^ 2 - (B * a + C * Z) ^ 2) =
      (q₁ * a - q₁₂ * Z) ^ 2 + (q₁ * q₂ - q₁₂ ^ 2) * Z ^ 2 := by
    simp only [q₁, q₂, q₁₂]; ring
  have hnn : 0 ≤ q₁ * (ρ ^ 2 * (a ^ 2 + Z ^ 2) - (A * a + B * Z) ^ 2 - (B * a + C * Z) ^ 2) := by
    rw [hkey]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
  nlinarith

/-- Variance is bounded by the second moment about any constant `c`. -/
private theorem expect_sub_expect_sq_le_const {V : Type*} [Fintype V] [Nonempty V]
    (g : V → ℝ) (c : ℝ) :
    𝔼 v, (g v - 𝔼 u, g u) ^ 2 ≤ 𝔼 v, (g v - c) ^ 2 := by
  set m := 𝔼 u, g u
  have hb : 𝔼 v, (g v - m) = 0 := Fintype.expect_balance g
  have hpt : ∀ v, (g v - c) ^ 2 = (g v - m) ^ 2 + 2 * (m - c) * (g v - m) + (m - c) ^ 2 :=
    fun _ => by ring
  simp only [hpt, expect_add_distrib, ← mul_expect, hb, mul_zero, add_zero, Fintype.expect_const]
  linarith [sq_nonneg (m - c)]

/-- One weighted-walk step `x' = P · G.walk x` for a binary indicator weight
`P v = 1 + (α - 1) * (f v).toNat` multiplies the scaled Euclidean norm squared
`(𝔼 x)^2 + λ(G) * Var(x)` by at most `ρ^2`, where `ρ = 1 + ((α - 1) + 2 (α - 1)^2 λ(G)) μ`. -/
private theorem walk_step_norm_sq {V D : Type*} [Fintype V] [Fintype D] [Nonempty V] [Nonempty D]
    (G : Cslib.RotationMap V D) (f : V → Bool) {α : ℝ} (hα : 1 ≤ α)
    (hαℓ : α * G.spectralExpansion ≤ 1 / 2)
    {x : V → ℝ} (hx : ∀ v, 0 ≤ x v) :
    let P : V → ℝ := fun v => 1 + (α - 1) * ((f v).toNat : ℝ)
    let μ : ℝ := 𝔼 v, ((f v).toNat : ℝ)
    let ℓ : ℝ := G.spectralExpansion
    let ρ : ℝ := 1 + ((α - 1) + 2 * (α - 1) ^ 2 * ℓ) * μ
    let x' : V → ℝ := fun v => P v * G.walk x v
    (𝔼 v, x' v) ^ 2 + ℓ * 𝔼 v, (x' v - 𝔼 u, x' u) ^ 2 ≤
      ρ ^ 2 * ((𝔼 v, x v) ^ 2 + ℓ * 𝔼 v, (x v - 𝔼 u, x u) ^ 2) := by
  intro P μ ℓ ρ x'
  set δ : ℝ := α - 1
  have hδ : 0 ≤ δ := sub_nonneg.mpr hα
  have hℓ : 0 ≤ ℓ := G.spectralExpansion_nonneg
  have hμ : 0 ≤ μ := expect_nonneg fun _ _ => Nat.cast_nonneg _
  set a : ℝ := 𝔼 u, x u
  have ha : 0 ≤ a := expect_nonneg fun v _ => hx v
  set Y : ℝ := √(𝔼 v, (x v - a) ^ 2)
  have hY : 0 ≤ Y := Real.sqrt_nonneg _
  set Z : ℝ := √ℓ * Y
  have hZ : 0 ≤ Z := mul_nonneg (Real.sqrt_nonneg _) hY
  set w : V → ℝ := G.walk fun v => x v - a
  have hy0 : 𝔼 v, (x v - a) = 0 := Fintype.expect_balance x
  have hw0 : 𝔼 v, w v = 0 := G.expect_walk_eq_zero hy0
  have hwx : ∀ v, G.walk x v = a + w v := fun v => by
    have hsplit : x = (fun _ => a) + fun u => x u - a := funext fun _ => by simp
    rw [hsplit, map_add, G.walk_const]; rfl
  have hw_sq : 𝔼 v, w v ^ 2 ≤ (ℓ * Y) ^ 2 := by
    have h := G.expect_walk_sq_le_spectralExpansion_sq_mul hy0
    rw [mul_pow, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
    exact h
  have hw_rms : √(𝔼 v, w v ^ 2) ≤ ℓ * Y := by
    rw [← Real.sqrt_sq (mul_nonneg hℓ hY)]
    exact Real.sqrt_le_sqrt hw_sq
  have hP_nn : ∀ v, 0 ≤ P v := fun v => by
    dsimp only [P]; positivity
  have hP_le : ∀ v, P v ≤ α := fun v => by
    cases hfv : f v
    · simp [P, hfv, hα]
    · simp [P, hfv]
  have hP_mean : 𝔼 v, P v = 1 + δ * μ := by
    simp only [P, δ, μ, expect_add_distrib, Fintype.expect_const, ← mul_expect]
  have hP1_sq : 𝔼 v, (P v - 1) ^ 2 = δ ^ 2 * μ := by
    have hpt : ∀ v, (P v - 1) ^ 2 = δ ^ 2 * ((f v).toNat : ℝ) := fun v => by
      dsimp only [P, δ]; cases f v <;> simp
    simp only [hpt, ← mul_expect, μ]
  have hP1_rms : √(𝔼 v, (P v - 1) ^ 2) = δ * √μ := by
    rw [hP1_sq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hδ]
  have hx'_nn : ∀ v, 0 ≤ x' v := fun v =>
    mul_nonneg (hP_nn v) (expect_nonneg fun _ _ => hx _)
  set a' : ℝ := 𝔼 v, x' v
  have ha' : 0 ≤ a' := expect_nonneg fun v _ => hx'_nn v
  have ha'_le : a' ≤ (1 + δ * μ) * a + (δ * √(ℓ * μ)) * Z := by
    have hsplit : a' = (𝔼 v, P v) * a + 𝔼 v, (P v - 1) * w v := by
      simp only [a', x', hwx, mul_add, sub_mul, one_mul, expect_add_distrib, expect_sub_distrib,
        hw0, ← expect_mul]
      ring
    rw [hsplit, hP_mean]
    have hcs : 𝔼 v, (P v - 1) * w v ≤ (δ * √(ℓ * μ)) * Z := by
      have h1 := Real.expect_mul_le_sqrt_mul_sqrt univ (fun v => P v - 1) w
      have h2 : √(𝔼 v, (P v - 1) ^ 2) * √(𝔼 v, w v ^ 2) ≤ (δ * √μ) * (ℓ * Y) := by
        rw [hP1_rms]
        exact mul_le_mul_of_nonneg_left hw_rms (by positivity)
      have h3 : (δ * √μ) * (ℓ * Y) = (δ * √(ℓ * μ)) * Z := by
        dsimp only [Z]
        rw [Real.sqrt_mul hℓ]
        have hsq : √ℓ * √ℓ = ℓ := Real.mul_self_sqrt hℓ
        calc (δ * √μ) * (ℓ * Y) = (δ * √μ) * ((√ℓ * √ℓ) * Y) := by rw [hsq]
          _ = (δ * (√ℓ * √μ)) * (√ℓ * Y) := by ring
      exact (h1.trans h2).trans_eq h3
    linarith
  set Y' : ℝ := √(𝔼 v, (x' v - a') ^ 2)
  have hY' : 0 ≤ Y' := Real.sqrt_nonneg _
  have hY'_le : Y' ≤ (δ * √μ) * a + (α * ℓ) * Y := by
    have hsq : 𝔼 v, (x' v - a) ^ 2 ≤ (1 * (δ * √μ * a) + 1 * (α * (ℓ * Y))) ^ 2 * 1 := by
      have hpt : ∀ v, x' v - a = 1 * (a * (P v - 1)) + 1 * (P v * w v) := fun v => by
        dsimp only [x']; rw [hwx]; ring
      simp only [hpt]
      refine Fintype.expect_add_sq_le zero_le_one zero_le_one (by positivity) (by positivity)
        zero_le_one ?_ ?_
      · apply le_of_eq
        calc 𝔼 v, (a * (P v - 1)) ^ 2 = a ^ 2 * 𝔼 v, (P v - 1) ^ 2 := by
              simp only [mul_pow, ← mul_expect]
          _ = a ^ 2 * (δ ^ 2 * μ) := by rw [hP1_sq]
          _ = (δ * √μ * a) ^ 2 * 1 := by rw [mul_pow, mul_pow, Real.sq_sqrt hμ]; ring
      · calc 𝔼 v, (P v * w v) ^ 2 ≤ 𝔼 v, (α ^ 2 * w v ^ 2) := by
              refine expect_le_expect fun v _ => ?_
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (hP_nn v) (hP_le v) 2) (sq_nonneg _)
          _ = α ^ 2 * 𝔼 v, w v ^ 2 := by rw [← mul_expect]
          _ ≤ α ^ 2 * (ℓ * Y) ^ 2 := mul_le_mul_of_nonneg_left hw_sq (sq_nonneg _)
          _ = (α * (ℓ * Y)) ^ 2 * 1 := by ring
    calc Y' ≤ √(𝔼 v, (x' v - a) ^ 2) := Real.sqrt_le_sqrt (expect_sub_expect_sq_le_const x' a)
      _ ≤ √((1 * (δ * √μ * a) + 1 * (α * (ℓ * Y))) ^ 2 * 1) := Real.sqrt_le_sqrt hsq
      _ = (δ * √μ) * a + (α * ℓ) * Y := by rw [mul_one, Real.sqrt_sq (by positivity)]; ring
  set Z' : ℝ := √ℓ * Y'
  have hZ' : 0 ≤ Z' := mul_nonneg (Real.sqrt_nonneg _) hY'
  have hZ'_le : Z' ≤ (δ * √(ℓ * μ)) * a + (α * ℓ) * Z := by
    have hmul := mul_le_mul_of_nonneg_left hY'_le (Real.sqrt_nonneg ℓ)
    refine hmul.trans_eq ?_
    dsimp only [Z]
    rw [Real.sqrt_mul hℓ]; ring
  have hstep := two_by_two_step_sq (A := 1 + δ * μ) (B := δ * √(ℓ * μ)) (C := α * ℓ) (ρ := ρ)
    (a := a) (Z := Z) (by nlinarith) (by positivity) (by positivity) hαℓ
    (by simp only [ρ, δ]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hℓ hμ)]; ring)
  have hZ'_sq : Z' ^ 2 = ℓ * 𝔼 v, (x' v - a') ^ 2 := by
    dsimp only [Z', Y']
    rw [mul_pow, Real.sq_sqrt hℓ, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  have hZ_sq : Z ^ 2 = ℓ * 𝔼 v, (x v - a) ^ 2 := by
    dsimp only [Z, Y]
    rw [mul_pow, Real.sq_sqrt hℓ, Real.sq_sqrt (expect_nonneg fun _ _ => sq_nonneg _)]
  have hsum_le : a' ^ 2 + Z' ^ 2 ≤
      ((1 + δ * μ) * a + (δ * √(ℓ * μ)) * Z) ^ 2 + ((δ * √(ℓ * μ)) * a + (α * ℓ) * Z) ^ 2 :=
    add_le_add (pow_le_pow_left₀ ha' ha'_le 2) (pow_le_pow_left₀ hZ' hZ'_le 2)
  calc a' ^ 2 + ℓ * 𝔼 v, (x' v - a') ^ 2 = a' ^ 2 + Z' ^ 2 := by rw [hZ'_sq]
    _ ≤ ρ ^ 2 * (a ^ 2 + Z ^ 2) := hsum_le.trans hstep
    _ = ρ ^ 2 * (a ^ 2 + ℓ * 𝔼 v, (x v - a) ^ 2) := by rw [hZ_sq]

/-- Nonnegativity of a weighted walk with nonnegative weights. -/
private theorem weightedWalk_nonneg {V D : Type*} [Fintype D] (G : Cslib.RotationMap V D)
    (t : ℕ) {P : ℕ → V → ℝ} (hP : ∀ k v, 0 ≤ P k v) (v : V) :
    0 ≤ G.weightedWalk t P v := by
  induction t generalizing P v with
  | zero => exact hP 0 v
  | succ t ih =>
    rw [weightedWalk_succ, Pi.mul_apply, walk_apply]
    exact mul_nonneg (hP 0 v) (expect_nonneg fun _ _ => ih (fun k => hP (k + 1)) _)

/-- **Time-varying expander-walk exponential moment bound** (elementary proof of Rao–Regev [RR17],
Theorem 12 `thm:sampler-walk`): on any regular multigraph `G` with spectral expansion `λ = λ(G)`,
for any `α ≥ 1` with `α · λ ≤ 1 / 2` and any time-varying Boolean functions `f : ℕ → V → Bool`,
`𝔼[α^(∑_{k ≤ t} f_k(X_k))] ≤ exp (2 (α - 1) ∑_{k ≤ t} 𝔼[f_k])`. -/
theorem expect_pow_sum_walkAt_le {V D : Type*} [Fintype V] [Fintype D] [Nonempty V] [Nonempty D]
    (G : Cslib.RotationMap V D) (f : ℕ → V → Bool) {α : ℝ} (hα : 1 ≤ α)
    (hαℓ : α * G.spectralExpansion ≤ 1 / 2) (t : ℕ) :
    𝔼 p : V × (Fin t → D),
        α ^ (∑ k ∈ Finset.range (t + 1), (f k (G.walkAt p k)).toNat) ≤
      Real.exp (2 * (α - 1) * ∑ k ∈ Finset.range (t + 1), 𝔼 v : V, ((f k v).toNat : ℝ)) := by
  set ℓ : ℝ := G.spectralExpansion
  have hℓ : 0 ≤ ℓ := G.spectralExpansion_nonneg
  set δ : ℝ := α - 1
  have hδ : 0 ≤ δ := sub_nonneg.mpr hα
  let P : (ℕ → V → Bool) → ℕ → V → ℝ := fun g k v => 1 + δ * ((g k v).toNat : ℝ)
  let ρ : (ℕ → V → Bool) → ℕ → ℝ :=
    fun g k => 1 + (δ + 2 * δ ^ 2 * ℓ) * 𝔼 v : V, ((g k v).toNat : ℝ)
  have hP_nn : ∀ g k v, 0 ≤ P g k v := fun g k v => by
    dsimp only [P]; positivity
  have hρ_nn : ∀ g k, 0 ≤ ρ g k := fun g k => by
    dsimp only [ρ]
    have : 0 ≤ 𝔼 v : V, ((g k v).toNat : ℝ) := expect_nonneg fun _ _ => Nat.cast_nonneg _
    positivity
  have hnorm_ind : ∀ (m : ℕ) (g : ℕ → V → Bool),
      (𝔼 v, G.weightedWalk m (P g) v) ^ 2 +
          ℓ * 𝔼 v, (G.weightedWalk m (P g) v - 𝔼 u, G.weightedWalk m (P g) u) ^ 2 ≤
        (∏ k ∈ Finset.range (m + 1), ρ g k) ^ 2 := by
    intro m
    induction m with
    | zero =>
      intro g
      simp only [weightedWalk_zero, Nat.zero_add, Finset.range_one, Finset.prod_singleton]
      set μ0 : ℝ := 𝔼 v : V, ((g 0 v).toNat : ℝ)
      have hμ0 : 0 ≤ μ0 := expect_nonneg fun _ _ => Nat.cast_nonneg _
      have hmean : 𝔼 v, P g 0 v = 1 + δ * μ0 := by
        simp only [P, μ0, expect_add_distrib, Fintype.expect_const, ← mul_expect]
      have hvar : 𝔼 v, (P g 0 v - 𝔼 u, P g 0 u) ^ 2 ≤ δ ^ 2 * μ0 := by
        refine (expect_sub_expect_sq_le_const (P g 0) 1).trans_eq ?_
        have hpt : ∀ v, (P g 0 v - 1) ^ 2 = δ ^ 2 * ((g 0 v).toNat : ℝ) := fun v => by
          dsimp only [P]; cases g 0 v <;> simp
        simp only [hpt, ← mul_expect, μ0]
      rw [hmean]
      have h1 : (1 + δ * μ0) ^ 2 + ℓ * 𝔼 v, (P g 0 v - (1 + δ * μ0)) ^ 2 ≤
          (1 + δ * μ0) ^ 2 + δ ^ 2 * ℓ * μ0 := by
        have := mul_le_mul_of_nonneg_left hvar hℓ
        rw [hmean] at this
        linarith
      refine h1.trans ?_
      dsimp only [ρ]
      change (1 + δ * μ0) ^ 2 + δ ^ 2 * ℓ * μ0 ≤ (1 + (δ + 2 * δ ^ 2 * ℓ) * μ0) ^ 2
      have hdiff : (1 + (δ + 2 * δ ^ 2 * ℓ) * μ0) ^ 2 - ((1 + δ * μ0) ^ 2 + δ ^ 2 * ℓ * μ0) =
          3 * (δ ^ 2 * ℓ * μ0) + 4 * (δ * μ0 * (δ ^ 2 * ℓ * μ0)) + 4 * (δ ^ 2 * ℓ * μ0) ^ 2 := by
        ring
      have hnn : 0 ≤ 3 * (δ ^ 2 * ℓ * μ0) + 4 * (δ * μ0 * (δ ^ 2 * ℓ * μ0)) +
          4 * (δ ^ 2 * ℓ * μ0) ^ 2 := by positivity
      linarith
    | succ m ih =>
      intro g
      have hshift : P (fun i => g (i + 1)) = fun i => P g (i + 1) := rfl
      have hstep := walk_step_norm_sq G (g 0) hα hαℓ
        (weightedWalk_nonneg G m (fun k v => hP_nn g (k + 1) v))
      have hih := ih (fun i => g (i + 1))
      rw [hshift] at hih
      rw [weightedWalk_succ]
      refine hstep.trans ?_
      calc (ρ g 0) ^ 2 *
            ((𝔼 v, G.weightedWalk m (fun i => P g (i + 1)) v) ^ 2 +
              ℓ * 𝔼 v, (G.weightedWalk m (fun i => P g (i + 1)) v -
                𝔼 u, G.weightedWalk m (fun i => P g (i + 1)) u) ^ 2)
          ≤ (ρ g 0) ^ 2 * (∏ k ∈ Finset.range (m + 1), ρ g (k + 1)) ^ 2 :=
            mul_le_mul_of_nonneg_left hih (sq_nonneg _)
        _ = (ρ g 0 * ∏ k ∈ Finset.range (m + 1), ρ g (k + 1)) ^ 2 := by rw [mul_pow]
        _ = (∏ k ∈ Finset.range (m + 2), ρ g k) ^ 2 := by
            rw [mul_comm, ← Finset.prod_range_succ']
  have hmgf_eq :
      𝔼 p : V × (Fin t → D),
          α ^ (∑ k ∈ Finset.range (t + 1), (f k (G.walkAt p k)).toNat) =
        𝔼 v : V, G.weightedWalk t (P f) v := by
    rw [G.expect_weightedWalk]
    refine expect_congr rfl fun p _ => ?_
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ => ?_
    dsimp only [P, δ]
    cases f k (G.walkAt p k) <;> simp
  rw [hmgf_eq]
  have hmean_nn : 0 ≤ 𝔼 v, G.weightedWalk t (P f) v :=
    expect_nonneg fun v _ => weightedWalk_nonneg G t (hP_nn f) v
  have hvar_nn : 0 ≤ ℓ * 𝔼 v, (G.weightedWalk t (P f) v - 𝔼 u, G.weightedWalk t (P f) u) ^ 2 :=
    mul_nonneg hℓ (expect_nonneg fun _ _ => sq_nonneg _)
  have hsq_le : (𝔼 v, G.weightedWalk t (P f) v) ^ 2 ≤
      (∏ k ∈ Finset.range (t + 1), ρ f k) ^ 2 :=
    le_trans (le_add_of_nonneg_right hvar_nn) (hnorm_ind t f)
  have hprod_nn : 0 ≤ ∏ k ∈ Finset.range (t + 1), ρ f k :=
    Finset.prod_nonneg fun k _ => hρ_nn f k
  have hmean_le : 𝔼 v, G.weightedWalk t (P f) v ≤ ∏ k ∈ Finset.range (t + 1), ρ f k := by
    nlinarith
  have hρ_le_exp : ∀ k, ρ f k ≤ Real.exp (2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ)) := by
    intro k
    have hμk : 0 ≤ 𝔼 v : V, ((f k v).toNat : ℝ) := expect_nonneg fun _ _ => Nat.cast_nonneg _
    have h2δℓ : 2 * δ ^ 2 * ℓ ≤ δ := by
      have hδℓ : δ * ℓ ≤ 1 / 2 := by nlinarith
      nlinarith
    have hlin : ρ f k ≤ 1 + 2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ) := by
      dsimp only [ρ]; nlinarith
    exact hlin.trans (by linarith [Real.add_one_le_exp (2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ))])
  calc 𝔼 v, G.weightedWalk t (P f) v
      ≤ ∏ k ∈ Finset.range (t + 1), ρ f k := hmean_le
    _ ≤ ∏ k ∈ Finset.range (t + 1), Real.exp (2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ)) := by
        gcongr with k _
        exact hρ_le_exp k
    _ = Real.exp (∑ k ∈ Finset.range (t + 1), 2 * δ * 𝔼 v : V, ((f k v).toNat : ℝ)) := by
        rw [Real.exp_sum]
    _ = Real.exp (2 * δ * ∑ k ∈ Finset.range (t + 1), 𝔼 v : V, ((f k v).toNat : ℝ)) := by
        rw [← Finset.mul_sum]

/-- The walk generator `W : Fin u → Fin w → Fin v` induced by an equivalence
`e : Fin u ≃ Fin v × (Fin (w - 1) → D)` on a rotation map `G : RotationMap (Fin v) D`. -/
@[expose] def walkGen {u v w : ℕ} {D : Type*} (G : Cslib.RotationMap (Fin v) D)
    (e : Fin u ≃ Fin v × (Fin (w - 1) → D)) (i : Fin u) (k : Fin w) : Fin v :=
  G.walkAt (e i) k.val

/-- Pointwise evaluation of the walk generator `walkGen G e i k`. -/
theorem walkGen_apply {u v w : ℕ} {D : Type*} (G : Cslib.RotationMap (Fin v) D)
    (e : Fin u ≃ Fin v × (Fin (w - 1) → D)) (i : Fin u) (k : Fin w) :
    walkGen G e i k = G.walkAt (e i) k.val := rfl

/-- Unrestricted exponential moment bound for `walkGen`: for every `f : Fin w → Fin v → Bool`,
`𝔼 i, α ^ coordSum f (walkGen G e i) ≤ exp (2 * α * coordMean f)` when `α ≥ 1` and
`α * G.spectralExpansion ≤ 1 / 2`. -/
theorem walkGen_mgf_le {u v w : ℕ} {D : Type*} [NeZero v] [Fintype D] [Nonempty D]
    (hw : 1 ≤ w) (G : Cslib.RotationMap (Fin v) D)
    (e : Fin u ≃ Fin v × (Fin (w - 1) → D))
    {α : ℝ} (hα : 1 ≤ α) (hαℓ : α * G.spectralExpansion ≤ 1 / 2)
    (f : Fin w → Fin v → Bool) :
    𝔼 i : Fin u, α ^ coordSum f (walkGen G e i) ≤ Real.exp (2 * α * coordMean f) := by
  have : Nonempty (Fin v) := ⟨⟨0, NeZero.pos v⟩⟩
  let fNat : ℕ → Fin v → Bool := fun k r => if hk : k < w then f ⟨k, hk⟩ r else false
  have heq : 𝔼 i : Fin u, α ^ coordSum f (walkGen G e i) =
      𝔼 p : Fin v × (Fin (w - 1) → D),
        α ^ (∑ k ∈ Finset.range ((w - 1) + 1), (fNat k (G.walkAt p k)).toNat) := by
    rw [Fintype.expect_equiv e _
      (fun p => α ^ (∑ k ∈ Finset.range ((w - 1) + 1), (fNat k (G.walkAt p k)).toNat))
      (fun i => by
        congr 1
        rw [coordSum_eq_sum, Nat.sub_add_cancel hw]
        rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => (fNat k (G.walkAt (e i) k)).toNat) w]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp [walkGen_apply, fNat, k.isLt])]
  rw [heq]
  have hbound := expect_pow_sum_walkAt_le G fNat hα hαℓ (w - 1)
  have hsum_mean :
      ∑ k ∈ Finset.range ((w - 1) + 1), 𝔼 r : Fin v, ((fNat k r).toNat : ℝ) = coordMean f := by
    rw [Nat.sub_add_cancel hw,
      ← Fin.sum_univ_eq_sum_range (fun k : ℕ => 𝔼 r : Fin v, ((fNat k r).toNat : ℝ)) w,
      coordMean_eq_sum_expect]
    refine Finset.sum_congr rfl fun k _ => expect_congr rfl fun r _ => ?_
    simp [fNat, k.isLt]
  rw [hsum_mean] at hbound
  refine hbound.trans (Real.exp_le_exp.mpr ?_)
  have hμ := coordMean_nonneg f
  nlinarith

/-- **Theorem 12 (`thm:sampler-walk`, `AL_june26.tex:403-407`, Rao–Regev [RR17])**: random walks of
length `w - 1` (visiting `w` vertices) on a regular graph `G` with `α · λ(G) ≤ 1 / 2` form an
`(α, 1)`-sampler with constant `2` for every `α ≥ 1` (and for ALL binary functions `f`, without
even restricting `μ`). -/
theorem thm_sampler_walk {u v w : ℕ} {D : Type*} [NeZero v] [Fintype D] [Nonempty D]
    (hw : 1 ≤ w) (G : Cslib.RotationMap (Fin v) D)
    (e : Fin u ≃ Fin v × (Fin (w - 1) → D))
    {α : ℝ} (hα : 1 ≤ α) (hαℓ : α * G.spectralExpansion ≤ 1 / 2) :
    IsSampler (walkGen G e) α 1 2 := fun f _ => by
  simpa only [mul_one] using walkGen_mgf_le hw G e hα hαℓ f

/-! ### Section 2: `ℓ`-wise Uniformity, Prop 18 (`prop:c-wise-sampler`), and Fact 14 -/

/-- `G : [u] → [v]^w` is `ℓ`-wise uniform if every marginal on at most `ℓ` coordinates is uniform
on `[v]^|S|`. -/
@[expose] def IsKWiseUniform {u v w : ℕ} (G : Fin u → Fin w → Fin v) (ℓ : ℕ) : Prop :=
  ∀ (S : Finset (Fin w)), #S ≤ ℓ → ∀ (y : Fin w → Fin v),
    (#(Finset.univ.filter fun i : Fin u => ∀ k ∈ S, G i k = y k) : ℝ) / u =
      (1 / (v : ℝ)) ^ #S

/-- Under an `ℓ`-wise uniform generator, the expectation of a product of at most `ℓ` coordinate
indicators equals the product of the single-coordinate expectations. -/
theorem expect_prod_of_isKWiseUniform {u v w ℓ : ℕ} [NeZero u] [NeZero v]
    {G : Fin u → Fin w → Fin v} (hG : IsKWiseUniform G ℓ)
    (f : Fin w → Fin v → Bool) {S : Finset (Fin w)} (hS : #S ≤ ℓ) :
    𝔼 i : Fin u, (∏ k ∈ S, ((f k (G i k)).toNat : ℝ)) =
      ∏ k ∈ S, 𝔼 r : Fin v, ((f k r).toNat : ℝ) := by
  have hu : (u : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne u)
  have hv : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
  let A : Fin w → Finset (Fin v) := fun k => Finset.univ.filter fun r => f k r = true
  have hpt : ∀ i : Fin u,
      (∏ k ∈ S, ((f k (G i k)).toNat : ℝ)) =
        ∑ y ∈ Fintype.piFinset (fun k : Fin w => if k ∈ S then A k else {⟨0, NeZero.pos v⟩}),
          if ∀ k ∈ S, G i k = y k then (1 : ℝ) else 0 := by
    intro i
    by_cases hall : ∀ k ∈ S, f k (G i k) = true
    · have hlhs : (∏ k ∈ S, ((f k (G i k)).toNat : ℝ)) = 1 :=
        Finset.prod_eq_one fun k hk => by rw [hall k hk]; simp
      rw [hlhs]
      let y0 : Fin w → Fin v := fun k => if k ∈ S then G i k else ⟨0, NeZero.pos v⟩
      have hy0_mem : y0 ∈ Fintype.piFinset
          (fun k : Fin w => if k ∈ S then A k else {⟨0, NeZero.pos v⟩}) := by
        rw [Fintype.mem_piFinset]
        intro k
        by_cases hk : k ∈ S
        · simp [y0, A, hk, hall k hk]
        · simp [y0, hk]
      symm
      rw [Finset.sum_eq_single y0]
      · exact ite_eq_left fun k hk => by simp [y0, hk]
      · intro y hy hne
        refine ite_eq_right fun hmatch => hne ?_
        funext k
        rw [Fintype.mem_piFinset] at hy
        by_cases hk : k ∈ S
        · simp only [y0, hk, ↓reduceIte]; exact (hmatch k hk).symm
        · have hyk := hy k; simp only [hk, ↓reduceIte, mem_singleton] at hyk
          simp [y0, hk, hyk]
      · intro hnot; exact absurd hy0_mem hnot
    · push Not at hall
      obtain ⟨k0, hk0S, hk0f⟩ := hall
      have hk0_false : f k0 (G i k0) = false := by cases h : f k0 (G i k0) <;> simp_all
      have hlhs : (∏ k ∈ S, ((f k (G i k)).toNat : ℝ)) = 0 :=
        Finset.prod_eq_zero hk0S (by rw [hk0_false]; simp)
      rw [hlhs]
      symm
      refine Finset.sum_eq_zero fun y hy => ite_eq_right fun hmatch => ?_
      rw [Fintype.mem_piFinset] at hy
      have hyk := hy k0
      simp only [hk0S, ↓reduceIte, A, mem_filter, mem_univ, true_and] at hyk
      rw [← hmatch k0 hk0S] at hyk
      exact hk0f hyk
  simp_rw [hpt]
  rw [Finset.expect_sum_comm]
  have hterm : ∀ y : Fin w → Fin v,
      (𝔼 i : Fin u, if ∀ k ∈ S, G i k = y k then (1 : ℝ) else 0) = (1 / (v : ℝ)) ^ #S := by
    intro y
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, Finset.sum_boole]
    exact hG S hS y
  simp_rw [hterm]
  rw [Finset.sum_const, nsmul_eq_mul, Fintype.card_piFinset]
  have hcard_prod :
      (∏ k : Fin w, #(if k ∈ S then A k else ({⟨0, NeZero.pos v⟩} : Finset (Fin v)))) =
        ∏ k ∈ S, #(A k) := by
    rw [← Finset.prod_subset (Finset.subset_univ S)]
    · refine Finset.prod_congr rfl fun k hk => by simp [hk]
    · intro k _ hk; simp [hk]
  rw [hcard_prod, Nat.cast_prod, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, one_div, div_eq_mul_inv]
  congr 1
  simp only [A, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ => by cases f k r <;> simp

/-- Elementary Maclaurin bound: `k! · ∑_{|T|=k} ∏_{m ∈ T} a_m ≤ (∑ m, a_m)^k` for `a_m ≥ 0`. -/
private theorem factorial_mul_sum_powersetCard_prod_le {w : ℕ} {a : Fin w → ℝ}
    (ha : ∀ m, 0 ≤ a m) (k : ℕ) :
    (Nat.factorial k : ℝ) *
        ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k, ∏ m ∈ T, a m ≤
      (∑ m : Fin w, a m) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        ((k + 1 : ℕ) : ℝ) *
          ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard (k + 1), ∏ m ∈ T, a m =
          ∑ S ∈ (Finset.univ : Finset (Fin w)).powersetCard k,
            ∑ m ∈ Finset.univ.filter (fun m => m ∉ S), a m * ∏ r ∈ S, a r := by
      have h1 :
          ((k + 1 : ℕ) : ℝ) *
            ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard (k + 1), ∏ m ∈ T, a m =
            ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard (k + 1),
              ∑ m ∈ T, a m * ∏ r ∈ T.erase m, a r := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT => ?_
        have hcard : #T = k + 1 := (Finset.mem_powersetCard.mp hT).2
        have hinner : ∀ m ∈ T, a m * ∏ r ∈ T.erase m, a r = ∏ r ∈ T, a r := fun m hm =>
          Finset.mul_prod_erase T a hm
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, hcard]
      rw [h1]
      rw [← Finset.sum_sigma (s := (Finset.univ : Finset (Fin w)).powersetCard (k + 1))
        (t := fun T => T) (f := fun p => a p.2 * ∏ r ∈ p.1.erase p.2, a r),
        ← Finset.sum_sigma (s := (Finset.univ : Finset (Fin w)).powersetCard k)
        (t := fun S => Finset.univ.filter (fun m : Fin w => m ∉ S))
        (f := fun q => a q.2 * ∏ r ∈ q.1, a r)]
      refine Finset.sum_nbij' (fun p => ⟨p.1.erase p.2, p.2⟩) (fun q => ⟨insert q.2 q.1, q.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.subset_univ, Finset.mem_erase] at hp ⊢
        refine ⟨?_, fun h => h.1 rfl⟩
        rw [Finset.card_erase_of_mem hp.2, hp.1]; omega
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_filter, Finset.mem_univ,
          true_and, Finset.subset_univ] at hq ⊢
        refine ⟨?_, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hq.2, hq.1]
      · intro p hp
        simp only [Finset.mem_sigma] at hp
        ext1
        · exact Finset.insert_erase hp.2
        · rfl
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        ext1
        · exact Finset.erase_insert hq.2
        · rfl
      · intro p hp
        simp only [Finset.mem_sigma] at hp
        rfl
    have hstep :
        ∑ S ∈ (Finset.univ : Finset (Fin w)).powersetCard k,
            ∑ m ∈ Finset.univ.filter (fun m => m ∉ S), a m * ∏ r ∈ S, a r ≤
          (∑ S ∈ (Finset.univ : Finset (Fin w)).powersetCard k, ∏ r ∈ S, a r) *
            ∑ m : Fin w, a m := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun S _ => ?_
      rw [← Finset.sum_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun r _ => ha r)
      exact Finset.sum_le_univ_sum_of_nonneg ha
    have hfac : (Nat.factorial (k + 1) : ℝ) = (Nat.factorial k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    calc (Nat.factorial (k + 1) : ℝ) *
            ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard (k + 1), ∏ m ∈ T, a m
        = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) *
            ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard (k + 1), ∏ m ∈ T, a m) := by
          rw [hfac, mul_assoc]
      _ ≤ (Nat.factorial k : ℝ) *
            ((∑ S ∈ (Finset.univ : Finset (Fin w)).powersetCard k, ∏ r ∈ S, a r) *
              ∑ m : Fin w, a m) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = ((Nat.factorial k : ℝ) *
            ∑ S ∈ (Finset.univ : Finset (Fin w)).powersetCard k, ∏ r ∈ S, a r) *
            ∑ m : Fin w, a m := by ring
      _ ≤ (∑ m : Fin w, a m) ^ k * ∑ m : Fin w, a m :=
          mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg fun m _ => ha m)
      _ = (∑ m : Fin w, a m) ^ (k + 1) := by rw [pow_succ]

/-- **Proposition 18 (`prop:c-wise-sampler`, `AL_june26.tex:686-712`)**: for any `ℓ`-wise uniform
generator `H : [u] → [v]^w` (`1 ≤ ℓ`), `α ≥ 1`, and any binary functions `f`,
`𝔼[α ^ F(H)] ≤ exp ((α - 1) μ) + α^w μ^ℓ ≤ exp (α μ) + α^w μ^ℓ`. -/
theorem prop_cwise_sampler {u v w ℓ : ℕ} [NeZero u] [NeZero v]
    {H : Fin u → Fin w → Fin v} (hH : IsKWiseUniform H ℓ)
    (f : Fin w → Fin v → Bool) {α : ℝ} (hα : 1 ≤ α) :
    𝔼 i : Fin u, α ^ coordSum f (H i) ≤
      Real.exp (α * coordMean f) + α ^ w * (coordMean f) ^ ℓ := by
  have hα0 : 0 ≤ α := by linarith
  have hδ : 0 ≤ α - 1 := sub_nonneg.mpr hα
  have hpt : ∀ i : Fin u,
      α ^ coordSum f (H i) ≤
        (∑ k ∈ Finset.range ℓ, (α - 1) ^ k *
          ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k,
            ∏ m ∈ T, ((f m (H i m)).toNat : ℝ)) +
        α ^ w * ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard ℓ,
          ∏ m ∈ T, ((f m (H i m)).toNat : ℝ) := by
    intro i
    set S : Finset (Fin w) := Finset.univ.filter fun m => f m (H i m) = true
    have hcard_eq : coordSum f (H i) = #S := coordSum_eq_card_filter f (H i)
    have hchoose_eq : ∀ k : ℕ,
        (∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k,
            ∏ m ∈ T, ((f m (H i m)).toNat : ℝ)) = (Nat.choose #S k : ℝ) := by
      intro k
      have hterm : ∀ T : Finset (Fin w),
          (∏ m ∈ T, ((f m (H i m)).toNat : ℝ)) = if T ⊆ S then 1 else 0 := by
        intro T
        by_cases hTS : T ⊆ S
        · rw [ite_eq_left hTS]
          exact Finset.prod_eq_one fun m hm => by
            have := (Finset.mem_filter.mp (hTS hm)).2; simp [this]
        · rw [ite_eq_right hTS]
          rw [Finset.not_subset] at hTS
          obtain ⟨m, hmT, hmS⟩ := hTS
          have hmf : f m (H i m) = false := by
            simp only [S, mem_filter, mem_univ, true_and] at hmS
            cases h : f m (H i m) <;> simp_all
          exact Finset.prod_eq_zero hmT (by simp [hmf])
      simp_rw [hterm, Finset.sum_boole]
      have hfilt : ((Finset.univ : Finset (Fin w)).powersetCard k).filter (fun T => T ⊆ S) =
          S.powersetCard k := by
        ext T; simp only [mem_filter, mem_powersetCard, subset_univ, true_and]; tauto
      rw [hfilt, Finset.card_powersetCard]
    simp_rw [hchoose_eq, hcard_eq]
    by_cases hlt : #S < ℓ
    · have hbinom : α ^ #S =
          ∑ k ∈ Finset.range ℓ, (α - 1) ^ k * (Nat.choose #S k : ℝ) := by
        have h1 : α ^ #S = ((α - 1) + 1) ^ #S := by ring
        rw [h1, add_pow]
        simp only [one_pow, mul_one]
        have hsub : Finset.range (#S + 1) ⊆ Finset.range ℓ :=
          Finset.range_mono (by omega : #S + 1 ≤ ℓ)
        rw [← Finset.sum_subset hsub]
        intro k hk hnot
        have hkgt : #S < k := by simp only [mem_range] at hk hnot; omega
        rw [Nat.choose_eq_zero_of_lt hkgt, Nat.cast_zero, mul_zero]
      rw [hbinom]
      have hnn : 0 ≤ α ^ w * (Nat.choose #S ℓ : ℝ) := by positivity
      linarith
    · have hge : ℓ ≤ #S := Nat.le_of_not_lt hlt
      have hS_le : #S ≤ w := by
        simpa using Finset.card_le_univ S
      have hpow_le : α ^ #S ≤ α ^ w := pow_le_pow_right₀ hα hS_le
      have hchoose_ge : (1 : ℝ) ≤ (Nat.choose #S ℓ : ℝ) := by
        exact_mod_cast Nat.choose_pos hge
      have hαw_nn : 0 ≤ α ^ w := by positivity
      have h1 : α ^ #S ≤ α ^ w * (Nat.choose #S ℓ : ℝ) := by nlinarith
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range ℓ, (α - 1) ^ k * (Nat.choose #S k : ℝ) :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
  have hexp_le := Finset.expect_le_expect (s := Finset.univ) fun i _ => hpt i
  rw [Finset.expect_add_distrib, Finset.expect_sum_comm, ← Finset.mul_expect,
    Finset.expect_sum_comm] at hexp_le
  set a : Fin w → ℝ := fun m => 𝔼 r : Fin v, ((f m r).toNat : ℝ)
  have ha : ∀ m, 0 ≤ a m := fun m => expect_nonneg fun _ _ => Nat.cast_nonneg _
  have hsum_a : ∑ m : Fin w, a m = coordMean f := (coordMean_eq_sum_expect f).symm
  have hfirst :
      (∑ k ∈ Finset.range ℓ,
          𝔼 i : Fin u, (α - 1) ^ k *
            ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k,
              ∏ m ∈ T, ((f m (H i m)).toNat : ℝ)) ≤
        Real.exp ((α - 1) * coordMean f) := by
    have hterm : ∀ k ∈ Finset.range ℓ,
        (𝔼 i : Fin u, (α - 1) ^ k *
            ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k,
              ∏ m ∈ T, ((f m (H i m)).toNat : ℝ)) ≤
          ((α - 1) * coordMean f) ^ k / (Nat.factorial k : ℝ) := by
      intro k hk
      have hkl : k ≤ ℓ := le_of_lt (Finset.mem_range.mp hk)
      rw [← Finset.mul_expect, Finset.expect_sum_comm]
      have heq :
          (∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k,
              𝔼 i : Fin u, ∏ m ∈ T, ((f m (H i m)).toNat : ℝ)) =
            ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k, ∏ m ∈ T, a m :=
        Finset.sum_congr rfl fun T hT =>
          expect_prod_of_isKWiseUniform hH f
            ((Finset.mem_powersetCard.mp hT).2.le.trans hkl)
      rw [heq, mul_pow]
      have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hmac := factorial_mul_sum_powersetCard_prod_le ha k
      rw [hsum_a] at hmac
      have hdiv : (∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k, ∏ m ∈ T, a m) ≤
          (coordMean f) ^ k / (Nat.factorial k : ℝ) := by
        rw [le_div_iff₀ hfac_pos, mul_comm]; exact hmac
      calc (α - 1) ^ k * ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard k, ∏ m ∈ T, a m
          ≤ (α - 1) ^ k * ((coordMean f) ^ k / (Nat.factorial k : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (pow_nonneg hδ k)
        _ = (α - 1) ^ k * (coordMean f) ^ k / (Nat.factorial k : ℝ) := by ring
    exact (Finset.sum_le_sum hterm).trans
      (Real.sum_le_exp_of_nonneg (mul_nonneg hδ (coordMean_nonneg f)) ℓ)
  have hsecond :
      (∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard ℓ,
          𝔼 i : Fin u, ∏ m ∈ T, ((f m (H i m)).toNat : ℝ)) ≤ (coordMean f) ^ ℓ := by
    have heq :
        (∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard ℓ,
            𝔼 i : Fin u, ∏ m ∈ T, ((f m (H i m)).toNat : ℝ)) =
          ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard ℓ, ∏ m ∈ T, a m :=
      Finset.sum_congr rfl fun T hT =>
        expect_prod_of_isKWiseUniform hH f (Finset.mem_powersetCard.mp hT).2.le
    rw [heq]
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial ℓ : ℝ) := by exact_mod_cast Nat.factorial_pos ℓ
    have hmac := factorial_mul_sum_powersetCard_prod_le ha ℓ
    rw [hsum_a] at hmac
    have hsum_nn : 0 ≤ ∑ T ∈ (Finset.univ : Finset (Fin w)).powersetCard ℓ, ∏ m ∈ T, a m :=
      Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun m _ => ha m
    nlinarith
  have hexp_mono : Real.exp ((α - 1) * coordMean f) ≤ Real.exp (α * coordMean f) :=
    Real.exp_le_exp.mpr (by nlinarith [coordMean_nonneg f])
  calc 𝔼 i : Fin u, α ^ coordSum f (H i)
      ≤ _ := hexp_le
    _ ≤ Real.exp ((α - 1) * coordMean f) + α ^ w * (coordMean f) ^ ℓ :=
        add_le_add hfirst (mul_le_mul_of_nonneg_left hsecond (pow_nonneg hα0 w))
    _ ≤ Real.exp (α * coordMean f) + α ^ w * (coordMean f) ^ ℓ :=
        add_le_add_left hexp_mono _

/-- **Counterexample to Fact 14 (`fact:rs-design`, `AL_june26.tex:420-424`) at `w = v`**:
for `v = 2, ℓ = 1, w = 2`, there is NO generator `G : Fin 2 → Fin 2 → Fin 2` that is both
`1`-wise uniform and a `(w - ℓ) = 1`-design (because any two complementary columns in `Fin 2` are
cyclic shifts of one another by `1 mod 2`). -/
theorem fact_rs_design_boundary_counterexample :
    ¬∃ G : Fin 2 → Fin 2 → Fin 2, IsKWiseUniform G 1 ∧ IsDesign G 1 := by
  rintro ⟨G, hunif, hdes⟩
  have hcol : ∀ k : Fin 2, G 0 k ≠ G 1 k := by
    intro k hEq
    have h := hunif {k} (by simp) (fun _ => G 0 k)
    simp only [Finset.card_singleton, pow_one, Nat.cast_ofNat] at h
    have hfilt : (Finset.univ.filter fun i : Fin 2 => ∀ m ∈ ({k} : Finset (Fin 2)), G i m = G 0 k) =
        Finset.univ := by
      ext i
      simp only [mem_filter, mem_univ, mem_singleton, forall_eq, true_and, iff_true]
      fin_cases i
      · rfl
      · exact hEq.symm
    rw [hfilt, Finset.card_univ, Fintype.card_fin] at h
    norm_num at h
  have hshift : ∀ k : Fin 2, shiftedRow (G 0 k) 1 = shiftedRow (G 1 k) 0 := by
    have h01 : ∀ a b : Fin 2, a ≠ b → shiftedRow a 1 = shiftedRow b 0 := by decide
    intro k
    exact h01 (G 0 k) (G 1 k) (hcol k)
  have hbound := hdes 0 1 1 0 (by decide)
  rw [card_inter_shiftedSet_shiftedSet] at hbound
  have hsum : (∑ k : Fin 2, if shiftedRow (G 0 k) 1 = shiftedRow (G 1 k) 0 then 1 else 0) = 2 := by
    simp [hshift]
  rw [hsum] at hbound
  norm_num at hbound

/-- Computable equivalence `Fin (v ^ ℓ) ≃ (Fin ℓ → Fin v)` representing base-`v` tuples. -/
@[expose] def finPiEquiv (v : ℕ) : (ℓ : ℕ) → Fin (v ^ ℓ) ≃ (Fin ℓ → Fin v)
  | 0 =>
    { toFun := fun _ i => i.elim0
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun a => by
        dsimp only
        have h := a.isLt
        simp only [pow_zero] at h
        exact Fin.ext (by change 0 = a.val; omega)
      right_inv := fun f => by funext i; exact i.elim0 }
  | ℓ + 1 =>
    (finCongr (pow_succ v ℓ)).trans <|
      finProdFinEquiv.symm.trans <|
        ((finPiEquiv v ℓ).prodCongr (Equiv.refl (Fin v))).trans <|
          (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin v)

/-- Zero-constant-term degree-`ℓ` Reed–Solomon evaluation over `ZMod v` at nonzero points
`1, 2, ..., w ∈ ZMod v` (computable on `Fin (v ^ ℓ)`). -/
@[expose] def rsCode (v w ℓ : ℕ) [NeZero v] (i : Fin (v ^ ℓ)) (k : Fin w) : Fin v :=
  let a : Fin ℓ → Fin v := finPiEquiv v ℓ i
  let val : ZMod v := ∑ s : Fin ℓ, (a s : ZMod v) * ((k.val + 1 : ℕ) : ZMod v) ^ (s.val + 1)
  ⟨val.val, val.val_lt⟩

/-- Evaluation of a polynomial with coefficients `c : Fin (d + 1) → ZMod v`. -/
@[expose] noncomputable def coeffPoly {v d : ℕ} (c : Fin (d + 1) → ZMod v) : Polynomial (ZMod v) :=
  ∑ s : Fin (d + 1), Polynomial.C (c s) * Polynomial.X ^ s.val

private theorem coeffPoly_coeff {v d : ℕ} (c : Fin (d + 1) → ZMod v) (s : Fin (d + 1)) :
    (coeffPoly c).coeff s.val = c s := by
  have hsum : (coeffPoly c).coeff s.val =
      ∑ t : Fin (d + 1), (Polynomial.C (c t) * Polynomial.X ^ t.val).coeff s.val := by
    have h := map_sum (Polynomial.lcoeff (ZMod v) s.val)
      (fun t : Fin (d + 1) => Polynomial.C (c t) * Polynomial.X ^ t.val) Finset.univ
    exact h
  rw [hsum]
  rw [Finset.sum_eq_single s]
  · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  · intro t _ hne
    have hval : s.val ≠ t.val := fun h => hne (Fin.ext h).symm
    simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hval]
  · intro h; exact absurd (Finset.mem_univ s) h

private theorem coeffPoly_natDegree_le {v d : ℕ} (c : Fin (d + 1) → ZMod v) :
    (coeffPoly c).natDegree ≤ d := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le d, fun s _ => ?_⟩
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_X_pow_le s.val).trans (Nat.lt_succ_iff.mp s.isLt))

/-- Evaluation formula for `coeffPoly`. -/
theorem coeffPoly_eval {v d : ℕ} (c : Fin (d + 1) → ZMod v) (x : ZMod v) :
    (coeffPoly c).eval x = ∑ s : Fin (d + 1), c s * x ^ s.val := by
  have h := map_sum (Polynomial.evalRingHom x)
    (fun s : Fin (d + 1) => Polynomial.C (c s) * Polynomial.X ^ s.val) Finset.univ
  simpa only [coeffPoly, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X] using h

/-- A nonzero polynomial of degree `≤ d` over a prime field `ZMod v` vanishes at most `d` times on
any set of distinct points `{x_k | k ∈ Fin w}`. -/
theorem card_filter_coeffPoly_eq_zero_le {v w d : ℕ} [Fact (Nat.Prime v)]
    (c : Fin (d + 1) → ZMod v) (hc : ∃ s, c s ≠ 0)
    (pts : Fin w → ZMod v) (hpts : Function.Injective pts) :
    #(Finset.univ.filter fun k : Fin w => (coeffPoly c).eval (pts k) = 0) ≤ d := by
  have hne : coeffPoly c ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ := hc
    have := coeffPoly_coeff c s
    rw [h0, Polynomial.coeff_zero] at this
    exact hs this.symm
  let S := Finset.univ.filter fun k : Fin w => (coeffPoly c).eval (pts k) = 0
  have hcard_img : #(S.image pts) = #S := Finset.card_image_of_injective S hpts
  rw [← hcard_img]
  have hsub : (S.image pts).val ⊆ (coeffPoly c).roots := by
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact (Finset.mem_filter.mp hk).2
  have hle : #(S.image pts) ≤ (coeffPoly c).roots.card := by
    exact Multiset.card_le_card (Multiset.le_iff_subset (S.image pts).nodup |>.mpr hsub)
  exact hle.trans ((Polynomial.card_roots' (coeffPoly c)).trans (coeffPoly_natDegree_le c))

/-- **Repaired Fact 14 (`fact:rs-design`, `AL_june26.tex:420-424`)**: for prime `v` and
`ℓ ≤ w < v`, the zero-constant-term degree-`ℓ` Reed–Solomon code `rsCode v w ℓ` over `ZMod v`
is simultaneously `ℓ`-wise uniform and a `(w - ℓ)`-design. -/
theorem fact_rs_design_repaired {v w ℓ : ℕ} [Fact (Nat.Prime v)]
    (hℓw : ℓ ≤ w) (hwv : w < v) :
    IsKWiseUniform (rsCode v w ℓ) ℓ ∧ IsDesign (rsCode v w ℓ) ((w : ℝ) - (ℓ : ℝ)) := by
  have hv_pos : 0 < v := (Fact.out : Nat.Prime v).pos
  have : NeZero v := ⟨hv_pos.ne'⟩
  have hpts_inj : Function.Injective (fun k : Fin w => ((k.val + 1 : ℕ) : ZMod v)) := by
    intro k1 k2 h
    ext
    have h1 : k1.val + 1 < v := by omega
    have h2 : k2.val + 1 < v := by omega
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    omega
  have hpts_ne0 : ∀ k : Fin w, ((k.val + 1 : ℕ) : ZMod v) ≠ 0 := by
    intro k h0
    have hlt : k.val + 1 < v := by omega
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
    omega
  constructor
  · -- `ℓ`-wise uniformity
    intro S hS y
    obtain ⟨T, hST, hTcard⟩ := Finset.exists_superset_card_eq hS (by simpa using hℓw)
    let evalT : (Fin ℓ → ZMod v) → (T → ZMod v) := fun a k =>
      ∑ s : Fin ℓ, a s * ((k.1.val + 1 : ℕ) : ZMod v) ^ (s.val + 1)
    have hinj : Function.Injective evalT := by
      intro a1 a2 hEq
      by_contra hne
      have hdiff : ∃ s : Fin ℓ, a1 s - a2 s ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext fun s => sub_eq_zero.mp (hall s))
      let c : Fin (ℓ + 1) → ZMod v := Fin.cases 0 (fun s => a1 s - a2 s)
      have hc : ∃ s, c s ≠ 0 := by
        obtain ⟨s, hs⟩ := hdiff; exact ⟨s.succ, by simpa [c] using hs⟩
      let pts' : Fin (ℓ + 1) → ZMod v :=
        Fin.cases 0 (fun j => (((T.equivFinOfCardEq hTcard).symm j).1.val + 1 : ℕ))
      have hpts'_inj : Function.Injective pts' := by
        intro j1 j2 h
        cases j1 using Fin.cases with
        | zero =>
          cases j2 using Fin.cases with
          | zero => rfl
          | succ j2' => exact absurd h.symm (hpts_ne0 _)
        | succ j1' =>
          cases j2 using Fin.cases with
          | zero => exact absurd h (hpts_ne0 _)
          | succ j2' =>
            simp only [pts', Fin.cases_succ] at h
            have hk := hpts_inj h
            have : (T.equivFinOfCardEq hTcard).symm j1' = (T.equivFinOfCardEq hTcard).symm j2' :=
              Subtype.ext hk
            exact congrArg Fin.succ ((T.equivFinOfCardEq hTcard).symm.injective this)
      have hall0 : ∀ j : Fin (ℓ + 1), (coeffPoly c).eval (pts' j) = 0 := by
        intro j
        rw [coeffPoly_eval, Fin.sum_univ_succ]
        simp only [c, Fin.cases_zero, Fin.val_zero, pow_zero, mul_one, zero_add,
          Fin.cases_succ, Fin.val_succ]
        refine Fin.cases ?_ (fun j' => ?_) j
        · simp [pts']
        · simp only [pts', Fin.cases_succ]
          have hjk := congrFun hEq ((T.equivFinOfCardEq hTcard).symm j')
          simp only [evalT] at hjk
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr hjk
      have hcnt := card_filter_coeffPoly_eq_zero_le c hc pts' hpts'_inj
      have hfull : (Finset.univ.filter fun j : Fin (ℓ + 1) =>
          (coeffPoly c).eval (pts' j) = 0) = Finset.univ := by
        ext j; simp [hall0 j]
      rw [hfull, Finset.card_univ, Fintype.card_fin] at hcnt
      omega
    have hbij : Function.Bijective evalT := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hinj, ?_⟩
      simp [hTcard]
    let eEval : (Fin ℓ → ZMod v) ≃ (T → ZMod v) := Equiv.ofBijective evalT hbij
    let finZModEquiv : Fin v ≃ ZMod v :=
      { toFun := fun x => (x.val : ZMod v)
        invFun := fun z => ⟨z.val, z.val_lt⟩
        left_inv := fun x => Fin.ext (ZMod.val_natCast_of_lt x.isLt)
        right_inv := fun z => ZMod.natCast_zmod_val z }
    let eIdx : Fin (v ^ ℓ) ≃ (Fin ℓ → ZMod v) :=
      (finPiEquiv v ℓ).trans (Equiv.piCongrRight fun _ => finZModEquiv)
    have hrs_eq : ∀ (i : Fin (v ^ ℓ)) (k : T),
        (rsCode v w ℓ i k.1 : ZMod v) = eEval (eIdx i) k := by
      intro i k
      simp only [rsCode, ZMod.natCast_zmod_val, eEval, Equiv.ofBijective_apply, evalT, eIdx,
        Equiv.trans_apply, Equiv.piCongrRight_apply, Pi.map_apply, finZModEquiv, Equiv.coe_fn_mk]
    let goodT : Finset (T → ZMod v) :=
      Finset.univ.filter fun z => ∀ k : T, k.1 ∈ S → z k = (y k.1 : ZMod v)
    have hcard_filt :
        #(Finset.univ.filter fun i : Fin (v ^ ℓ) => ∀ k ∈ S, rsCode v w ℓ i k = y k) = #goodT := by
      refine Finset.card_bij (fun i _ => eEval (eIdx i)) ?_ ?_ ?_
      · intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi
        simp only [goodT, mem_filter, mem_univ, true_and]
        intro k hkS
        rw [← hrs_eq i k, hi k.1 hkS]
      · intro i1 _ i2 _ hEq
        exact eIdx.injective (eEval.injective hEq)
      · intro z hz
        refine ⟨eIdx.symm (eEval.symm z), ?_, by simp⟩
        simp only [goodT, mem_filter, mem_univ, true_and] at hz
        simp only [mem_filter, mem_univ, true_and]
        intro k hkS
        have hzk := hrs_eq (eIdx.symm (eEval.symm z)) ⟨k, hST hkS⟩
        simp only [Equiv.apply_symm_apply] at hzk
        rw [hz ⟨k, hST hkS⟩ hkS] at hzk
        ext
        have h1 : (rsCode v w ℓ (eIdx.symm (eEval.symm z)) k).val < v := (rsCode _ _ _ _ _).isLt
        have h2 : (y k).val < v := (y k).isLt
        have hv := congrArg ZMod.val hzk
        rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
    have hcard_goodT : #goodT = v ^ (ℓ - #S) := by
      let A : T → Finset (ZMod v) := fun k => if k.1 ∈ S then {(y k.1 : ZMod v)} else Finset.univ
      have heq : goodT = Fintype.piFinset A := by
        ext z
        simp only [goodT, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, A]
        refine forall_congr' fun k => ?_
        by_cases hk : k.1 ∈ S <;> simp [hk]
      rw [heq, Fintype.card_piFinset]
      have hcard_prod : (∏ k : T, #(A k)) =
          ∏ k ∈ (Finset.univ : Finset T).filter (fun k : T => k.1 ∉ S), v := by
        rw [← Finset.prod_subset (Finset.filter_subset (fun k : T => k.1 ∉ S) Finset.univ)]
        · refine Finset.prod_congr rfl fun k hk => ?_
          have hnot : k.1 ∉ S := (Finset.mem_filter.mp hk).2
          simp [A, hnot, ZMod.card]
        · intro k _ hk
          have hmem : k.1 ∈ S := by
            simp only [mem_filter, mem_univ, true_and, not_not] at hk; exact hk
          simp [A, hmem]
      rw [hcard_prod, Finset.prod_const]
      congr 1
      have hbijS : #((Finset.univ : Finset T).filter fun k : T => k.1 ∈ S) = #S := by
        refine Finset.card_bij (fun k _ => k.1)
          (fun k hk => (Finset.mem_filter.mp hk).2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, hST hk⟩, by simp [hk], rfl⟩)
      have hadd := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset T))
        (p := fun k : T => k.1 ∈ S)
      rw [hbijS, Finset.card_univ, Fintype.card_coe, hTcard] at hadd
      omega
    rw [hcard_filt, hcard_goodT]
    push_cast
    have hv_ne : (v : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
    rw [one_div, inv_pow, div_eq_iff (pow_ne_zero _ hv_ne)]
    calc (v : ℝ) ^ (ℓ - #S) = (v : ℝ) ^ #S * (v : ℝ) ^ (ℓ - #S) * ((v : ℝ) ^ #S)⁻¹ := by
          field_simp [pow_ne_zero _ hv_ne]
      _ = ((v : ℝ) ^ #S)⁻¹ * (v : ℝ) ^ ℓ := by
          rw [← pow_add, Nat.add_sub_of_le hS]; ring
  · -- `(w - ℓ)`-design
    intro i1 i2 j1 j2 hne
    rw [card_inter_shiftedSet_shiftedSet]
    let a1 := finPiEquiv v ℓ i1
    let a2 := finPiEquiv v ℓ i2
    let c : Fin (ℓ + 1) → ZMod v :=
      Fin.cases ((j1 : ZMod v) - (j2 : ZMod v)) (fun s => (a1 s : ZMod v) - (a2 s : ZMod v))
    have hc : ∃ s, c s ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hne
      have hj0 : ((j1.val : ℕ) : ZMod v) = ((j2.val : ℕ) : ZMod v) :=
        sub_eq_zero.mp (hall 0)
      have hj : j1 = j2 := by
        ext
        have := congrArg ZMod.val hj0
        rwa [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at this
      have ha : a1 = a2 := by
        funext s
        have hs : ((a1 s).val : ZMod v) = ((a2 s).val : ZMod v) :=
          sub_eq_zero.mp (hall s.succ)
        ext
        have := congrArg ZMod.val hs
        rwa [ZMod.val_natCast_of_lt (a1 s).isLt, ZMod.val_natCast_of_lt (a2 s).isLt] at this
      have hi : i1 = i2 := (finPiEquiv v ℓ).injective ha
      exact Prod.ext hi hj
    have hmatch_root : ∀ k : Fin w,
        shiftedRow (rsCode v w ℓ i1 k) j1 = shiftedRow (rsCode v w ℓ i2 k) j2 →
          (coeffPoly c).eval (((k.val + 1 : ℕ) : ZMod v)) = 0 := by
      intro k hk
      have hcast : (((shiftedRow (rsCode v w ℓ i1 k) j1).val : ℕ) : ZMod v) =
          (((shiftedRow (rsCode v w ℓ i2 k) j2).val : ℕ) : ZMod v) := by
        rw [hk]
      have hrow : ∀ (r j : Fin v),
          (((shiftedRow r j).val : ℕ) : ZMod v) = (r : ZMod v) + (j : ZMod v) := fun r j => by
        simp only [shiftedRow_val, ZMod.natCast_mod, Nat.cast_add]
      rw [hrow, hrow] at hcast
      simp only [rsCode, ZMod.natCast_zmod_val] at hcast
      rw [coeffPoly_eval, Fin.sum_univ_succ]
      simp only [c, Fin.cases_zero, Fin.val_zero, pow_zero, mul_one,
        Fin.cases_succ, Fin.val_succ, sub_mul, Finset.sum_sub_distrib]
      linear_combination hcast
    have hcard :
        (∑ k : Fin w,
            if shiftedRow (rsCode v w ℓ i1 k) j1 = shiftedRow (rsCode v w ℓ i2 k) j2
              then 1 else 0) ≤ ℓ := by
      rw [Finset.sum_boole, Nat.cast_id]
      refine (Finset.card_le_card
        (Finset.monotone_filter_right _ fun k _ => hmatch_root k)).trans ?_
      exact card_filter_coeffPoly_eq_zero_le c hc _ hpts_inj
    have hcast_le : ((∑ k : Fin w,
        if shiftedRow (rsCode v w ℓ i1 k) j1 = shiftedRow (rsCode v w ℓ i2 k) j2
          then 1 else 0 : ℕ) : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hcard
    have hw_sub : (w : ℝ) - ((w : ℝ) - (ℓ : ℝ)) = (ℓ : ℝ) := by ring
    linarith


end Papers.arxiv_2406_19467
