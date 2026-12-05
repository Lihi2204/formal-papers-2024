/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, Julien M.
   Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions",
   arXiv:2403.05467, https://arxiv.org/abs/2403.05467. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05467.TwoNonsmooth
public import Papers.arxiv_2403_05467.TwoSmooth

/-!
# Section 3: Concrete 2D Benchmark Instantiations (Figures 1–3)

Formalization under standard Lean axioms of the planar benchmark parameter choices in Figures 1–3
of Zamani, Glineur, and Hendrickx, "On the Set of Possible Minimizers of a Sum of Convex Functions"
(`arXiv:2403.05467`), evaluating membership, interiority, non-membership, and determinant-active
feasibility on `EuclideanSpace ℝ (Fin 2)` with `x₁Star = !₂[-1, 0]` and `x₂Star = !₂[1, 0]`.

## Main declarations

- `Papers.arxiv_2403_05467.benchmark_fig1_two_smooth`: Figure 1 two-smooth planar benchmarks.
- `Papers.arxiv_2403_05467.benchmark_fig2_one_smooth`: Figure 2 one-smooth planar benchmarks.
- `Papers.arxiv_2403_05467.benchmark_fig3_two_nonsmooth`: Figure 3 two-nonsmooth
  determinant-active and focal-distance planar benchmarks.

## Source correspondence

Anchored to `main.tex` (`arXiv:2403.05467`), Section 3
(`\label{fig.P1}`, and `\label{fig.P3}`, lines 329–527).

## Formalization Notes

None (uses the repaired two-nonsmooth characterization and focal distance bound from
`Papers.arxiv_2403_05467.TwoNonsmooth`).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped BigOperators NNReal InnerProductSpace RealInnerProductSpace Matrix
open PaperLib.Optimization

namespace Papers.arxiv_2403_05467

section Helpers

private lemma fin2_ne_of_zero {x y : EuclideanSpace ℝ (Fin 2)} (h : x 0 ≠ y 0) : x ≠ y :=
  fun hxy ↦ h (congr_fun (congrArg WithLp.ofLp hxy) 0)

private lemma euclid2_sub_norm_sq (a b c d : ℝ) :
    ‖(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d]‖ ^ 2 =
      (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp

private lemma euclid2_sub_inner (a b c d e f : ℝ) :
    ⟪(!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[c, d],
      (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) - !₂[e, f]⟫_ℝ =
      (a - c) * (a - e) + (b - d) * (b - f) := by
  rw [PiLp.inner_apply]
  simp
  ring

end Helpers

/-! ### Section 3: Concrete 2D Benchmark Instantiations -/

section Benchmarks

/-- Benchmark instantiation on `EuclideanSpace ℝ (Fin 2)` with `x₁Star = !₂[-1, 0]` and
`x₂Star = !₂[1, 0]` for two smooth strongly convex functions (`Figure \ref{fig.P1}`):
1. For `(μ₁, L₁, μ₂, L₂) = (1, 5, 1, 15)`, `!₂[0, 1]` is a potential minimizer, `!₂[5 / 11, 0]`
   lies in `interior`, and `!₂[0, 2]` is not a potential minimizer.
2. For `(μ₁, L₁, μ₂, L₂) = (1, 5, 4, 5)`, `!₂[0, 1]` is not a potential minimizer, while
   `!₂[1 / 5, 0]` lies in `interior`. -/
theorem benchmark_fig1_two_smooth :
    let x₁Star : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let x₂Star : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ((∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
        IsSmoothStronglyConvexMin 1 (5 : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin 1 (15 : WithTop ℝ) x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1]) ∧
      (!₂[5 / 11, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        interior {xStar : EuclideanSpace ℝ (Fin 2) |
          ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
            IsSmoothStronglyConvexMin 1 (5 : WithTop ℝ) x₁Star f₁ ∧
            IsSmoothStronglyConvexMin 1 (15 : WithTop ℝ) x₂Star f₂ ∧
            IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar} ∧
      ¬ ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
        IsSmoothStronglyConvexMin 1 (5 : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin 1 (15 : WithTop ℝ) x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 2]) ∧
    ((¬ ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
        IsSmoothStronglyConvexMin 1 (5 : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin 4 (5 : WithTop ℝ) x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1]) ∧
      (!₂[1 / 5, 0] : EuclideanSpace ℝ (Fin 2)) ∈
        interior {xStar : EuclideanSpace ℝ (Fin 2) |
          ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
            IsSmoothStronglyConvexMin 1 (5 : WithTop ℝ) x₁Star f₁ ∧
            IsSmoothStronglyConvexMin 4 (5 : WithTop ℝ) x₂Star f₂ ∧
            IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xStar}) := by
  intro x₁Star x₂Star
  have hx_ne : x₁Star ≠ x₂Star := fin2_ne_of_zero (by simp [x₁Star, x₂Star]; norm_num)
  have hd₁_01 : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₁Star‖ = √2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    dsimp only [x₁Star]; rw [euclid2_sub_norm_sq]; norm_num
  have hd₂_01 : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₂Star‖ = √2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
    dsimp only [x₂Star]; rw [euclid2_sub_norm_sq]; norm_num
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · change ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
      IsSmoothStronglyConvexMin 1 ((5 : ℝ) : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin 1 ((15 : ℝ) : WithTop ℝ) x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1]
    rw [prop_3_1_two_smooth (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hlhs : ‖((5 : ℝ) + 1) • ((!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₁Star) +
        ((15 : ℝ) + 1) • ((!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₂Star)‖ = √584 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
        norm_sq_lin_comb]
      dsimp only [x₁Star, x₂Star]
      rw [euclid2_sub_norm_sq, euclid2_sub_norm_sq, euclid2_sub_inner]
      norm_num
    rw [hlhs, hd₁_01, hd₂_01, ← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
      Real.sq_sqrt (by norm_num)]
    calc (584 : ℝ) ≤ 324 * 2 := by norm_num
      _ = 324 * (√2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = ((5 - 1) * √2 + (15 - 1) * √2) ^ 2 := by ring
  · have hfoc := (prop_3_1_focal_strict_and_nonempty_interior
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 15) hx_ne).2
    have heq : (((5 : ℝ) + 1) / (5 + 1 + 15 + 1)) • x₁Star +
        (((15 : ℝ) + 1) / (5 + 1 + 15 + 1)) • x₂Star = !₂[5 / 11, 0] := by
      ext i; fin_cases i <;> simp [x₁Star, x₂Star]; norm_num
    rwa [heq] at hfoc
  · change ¬ ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
      IsSmoothStronglyConvexMin 1 ((5 : ℝ) : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin 1 ((15 : ℝ) : WithTop ℝ) x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 2]
    rw [prop_3_1_two_smooth (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hlhs : ‖((5 : ℝ) + 1) • ((!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) - x₁Star) +
        ((15 : ℝ) + 1) • ((!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) - x₂Star)‖ = √2036 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
        norm_sq_lin_comb]
      dsimp only [x₁Star, x₂Star]
      rw [euclid2_sub_norm_sq, euclid2_sub_norm_sq, euclid2_sub_inner]
      norm_num
    have hd₁ : ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) - x₁Star‖ = √5 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      dsimp only [x₁Star]; rw [euclid2_sub_norm_sq]; norm_num
    have hd₂ : ‖(!₂[0, 2] : EuclideanSpace ℝ (Fin 2)) - x₂Star‖ = √5 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      dsimp only [x₂Star]; rw [euclid2_sub_norm_sq]; norm_num
    rw [hlhs, hd₁, hd₂, ← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
      Real.sq_sqrt (by norm_num)]
    have hsq : ((5 - 1) * √5 + (15 - 1) * √5) ^ 2 = 1620 := by
      calc ((5 - 1) * √5 + (15 - 1) * √5) ^ 2 = 324 * (√5) ^ 2 := by ring
        _ = 324 * 5 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 1620 := by norm_num
    linarith
  · change ¬ ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
      IsSmoothStronglyConvexMin 1 ((5 : ℝ) : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin 4 ((5 : ℝ) : WithTop ℝ) x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1]
    rw [prop_3_1_two_smooth (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    have hlhs : ‖((5 : ℝ) + 1) • ((!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₁Star) +
        ((5 : ℝ) + 4) • ((!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₂Star)‖ = √234 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
        norm_sq_lin_comb]
      dsimp only [x₁Star, x₂Star]
      rw [euclid2_sub_norm_sq, euclid2_sub_norm_sq, euclid2_sub_inner]
      norm_num
    rw [hlhs, hd₁_01, hd₂_01, ← sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity),
      Real.sq_sqrt (by norm_num)]
    have hsq : ((5 - 1) * √2 + (5 - 4) * √2) ^ 2 = 50 := by
      calc ((5 - 1) * √2 + (5 - 4) * √2) ^ 2 = 25 * (√2) ^ 2 := by ring
        _ = 25 * 2 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 50 := by norm_num
    linarith
  · have hfoc := (prop_3_1_focal_strict_and_nonempty_interior
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
      (by norm_num : (0 : ℝ) ≤ 4) (by norm_num : (4 : ℝ) < 5) hx_ne).2
    have heq : (((5 : ℝ) + 1) / (5 + 1 + 5 + 4)) • x₁Star +
        (((5 : ℝ) + 4) / (5 + 1 + 5 + 4)) • x₂Star = !₂[1 / 5, 0] := by
      ext i; fin_cases i <;> simp [x₁Star, x₂Star]; norm_num
    rwa [heq] at hfoc

/-- Benchmark instantiation on `EuclideanSpace ℝ (Fin 2)` with `x₁Star = !₂[-1, 0]` and
`x₂Star = !₂[1, 0]` for one smooth and one nonsmooth strongly convex summand
(`Figure \ref{fig.P2}`):
1. For `(μ₁, L₁, μ₂) = (1, 4, 3)`, `!₂[0, 1 / 2]` is a potential minimizer while `!₂[0, 1]` is not.
2. For `(μ₁, L₁, μ₂) = (1, 3 / 2, 0)`, `!₂[0, 1]` is a potential minimizer. -/
theorem benchmark_fig2_one_smooth :
    let x₁Star : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let x₂Star : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    ((∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
        IsSmoothStronglyConvexMin 1 (4 : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin 3 ⊤ x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1 / 2]) ∧
      ¬ ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
        IsSmoothStronglyConvexMin 1 (4 : WithTop ℝ) x₁Star f₁ ∧
        IsSmoothStronglyConvexMin 3 ⊤ x₂Star f₂ ∧
        IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1]) ∧
    (∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
      IsSmoothStronglyConvexMin 1 ((3 / 2 : ℝ) : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin 0 ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1]) := by
  intro x₁Star x₂Star
  have hd_01_sq₁ : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₁Star‖ ^ 2 = 2 := by
    dsimp only [x₁Star]; rw [euclid2_sub_norm_sq]; norm_num
  have hd_01_sq₂ : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₂Star‖ ^ 2 = 2 := by
    dsimp only [x₂Star]; rw [euclid2_sub_norm_sq]; norm_num
  have hd_01_rt₁ : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₁Star‖ = √2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num), hd_01_sq₁]
  have hd_01_rt₂ : ‖(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₂Star‖ = √2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num), hd_01_sq₂]
  have hin_01 : ⟪(!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₁Star,
      (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) - x₂Star⟫_ℝ = 0 := by
    dsimp only [x₁Star, x₂Star]; rw [euclid2_sub_inner]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
      IsSmoothStronglyConvexMin 1 ((4 : ℝ) : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin 3 ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1 / 2]
    rw [prop_3_2_one_smooth (by norm_num) (by norm_num) (by norm_num)]
    have hd1 : ‖(!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) - x₁Star‖ = √(5 / 4) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      dsimp only [x₁Star]; rw [euclid2_sub_norm_sq]; norm_num
    have hd2 : ‖(!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) - x₂Star‖ = √(5 / 4) := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
      dsimp only [x₂Star]; rw [euclid2_sub_norm_sq]; norm_num
    have hin : ⟪(!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) - x₁Star,
        (!₂[0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) - x₂Star⟫_ℝ = -3 / 4 := by
      dsimp only [x₁Star, x₂Star]; rw [euclid2_sub_inner]; norm_num
    rw [hd1, hd2, hin, mul_assoc (((4 : ℝ) - 1) / 2), ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  · change ¬ ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal,
      IsSmoothStronglyConvexMin 1 ((4 : ℝ) : WithTop ℝ) x₁Star f₁ ∧
      IsSmoothStronglyConvexMin 3 ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ !₂[0, 1]
    rw [prop_3_2_one_smooth (by norm_num) (by norm_num) (by norm_num), hd_01_sq₂, hd_01_rt₁,
      hd_01_rt₂, hin_01, mul_assoc (((4 : ℝ) - 1) / 2), ← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  · rw [prop_3_2_one_smooth (by norm_num) (by norm_num) (by norm_num), hd_01_sq₂, hd_01_rt₁,
      hd_01_rt₂, hin_01, mul_assoc (((3 / 2 : ℝ) - 1) / 2), ← sq, Real.sq_sqrt (by norm_num)]
    norm_num

/-- Benchmark instantiation on `EuclideanSpace ℝ (Fin 2)` with `x₁Star = !₂[-1, 0]` and
`x₂Star = !₂[1, 0]` for two nonsmooth strongly convex summands (`Figure \ref{fig.P3}`):
1. For `(μ₁, μ₂, B) = (7 / 4, 2, 3)`, `xMid = !₂[0, 1 / 2]` fails both halfspace inequalities yet
   satisfies `0 ≤ (prop3Matrix (7 / 4) 2 xMid x₁Star x₂Star (3 ^ 2)).det`, hence is a potential
   minimizer and satisfies the focal distance bound; meanwhile `xTop = !₂[0, 1]` is not.
2. For `(μ₁, μ₂, B) = (7 / 4, 0, 3)`, `xTop = !₂[0, 1]` is a potential minimizer. -/
theorem benchmark_fig3_two_nonsmooth :
    let x₁Star : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let x₂Star : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let xMid : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 2]
    let xTop : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    ((¬ (2 * ‖xMid - x₂Star‖ ^ 2 ≤ (7 / 4 : ℝ) * ⟪x₁Star - xMid, xMid - x₂Star⟫_ℝ) ∧
        ¬ ((7 / 4 : ℝ) * ‖xMid - x₁Star‖ ^ 2 ≤ 2 * ⟪x₂Star - xMid, xMid - x₁Star⟫_ℝ) ∧
        0 ≤ (prop3Matrix (7 / 4) 2 xMid x₁Star x₂Star (3 ^ 2)).det ∧
        (∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal, ∃ g : EuclideanSpace ℝ (Fin 2),
          IsSmoothStronglyConvexMin (7 / 4) ⊤ x₁Star f₁ ∧
          IsSmoothStronglyConvexMin 2 ⊤ x₂Star f₂ ∧
          IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xMid ∧
          g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f₁ xMid ∧
          -g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f₂ xMid ∧
          ‖g‖ ≤ 3) ∧
        (let x_f := ((7 / 4 : ℝ) / (7 / 4 + 2)) • x₁Star + ((2 : ℝ) / (7 / 4 + 2)) • x₂Star
         ‖xMid - x_f‖ ^ 2 ≤
           min ((3 / (7 / 4 + 2)) * ‖x₁Star - x₂Star‖ -
               ((7 / 4) * 2 / (7 / 4 + 2) ^ 2) * ‖x₁Star - x₂Star‖ ^ 2)
             (3 ^ 2 / (7 / 4 + 2) ^ 2))) ∧
      ¬ (∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal, ∃ g : EuclideanSpace ℝ (Fin 2),
          IsSmoothStronglyConvexMin (7 / 4) ⊤ x₁Star f₁ ∧
          IsSmoothStronglyConvexMin 2 ⊤ x₂Star f₂ ∧
          IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xTop ∧
          g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f₁ xTop ∧
          -g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f₂ xTop ∧
          ‖g‖ ≤ 3)) ∧
    (∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal, ∃ g : EuclideanSpace ℝ (Fin 2),
      IsSmoothStronglyConvexMin (7 / 4) ⊤ x₁Star f₁ ∧
      IsSmoothStronglyConvexMin 0 ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xTop ∧
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f₁ xTop ∧
      -g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f₂ xTop ∧
      ‖g‖ ≤ 3) := by
  intro x₁Star x₂Star xMid xTop
  have hx_ne : x₁Star ≠ x₂Star := fin2_ne_of_zero (by simp [x₁Star, x₂Star]; norm_num)
  have hx₁₂ : ‖x₁Star - x₂Star‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num)]
    dsimp only [x₁Star, x₂Star]; rw [euclid2_sub_norm_sq]; norm_num
  have hB₁ : ((7 / 4 : ℝ) * 2 / (7 / 4 + 2)) * ‖x₁Star - x₂Star‖ ≤ 3 := by rw [hx₁₂]; norm_num
  have hB₂ : ((7 / 4 : ℝ) * 0 / (7 / 4 + 0)) * ‖x₁Star - x₂Star‖ ≤ 3 := by rw [hx₁₂]; norm_num
  have hm₁_sq : ‖xMid - x₁Star‖ ^ 2 = 5 / 4 := by
    dsimp only [xMid, x₁Star]; rw [euclid2_sub_norm_sq]; norm_num
  have hm₂_sq : ‖xMid - x₂Star‖ ^ 2 = 5 / 4 := by
    dsimp only [xMid, x₂Star]; rw [euclid2_sub_norm_sq]; norm_num
  have hmin_mid : ⟪xMid - x₁Star, xMid - x₂Star⟫_ℝ = -3 / 4 := by
    dsimp only [xMid, x₁Star, x₂Star]; rw [euclid2_sub_inner]; norm_num
  have hmin_mid₁ : ⟪x₁Star - xMid, xMid - x₂Star⟫_ℝ = 3 / 4 := by
    rw [show x₁Star - xMid = -(xMid - x₁Star) by abel, inner_neg_left, hmin_mid]; norm_num
  have hmin_mid₂ : ⟪x₂Star - xMid, xMid - x₁Star⟫_ℝ = 3 / 4 := by
    rw [show x₂Star - xMid = -(xMid - x₂Star) by abel, inner_neg_left, real_inner_comm, hmin_mid]
    norm_num
  have hdet_mid : 0 ≤ (prop3Matrix (7 / 4) 2 xMid x₁Star x₂Star (3 ^ 2)).det := by
    have hxm₁ : xMid ≠ x₁Star := fin2_ne_of_zero (by simp [xMid, x₁Star])
    have hxm₂ : xMid ≠ x₂Star := fin2_ne_of_zero (by simp [xMid, x₂Star])
    have hmul := mul_sq_det_prop3Matrix (7 / 4) 2 xMid x₁Star x₂Star (3 ^ 2) hxm₁ hxm₂
    rw [norm_sq_lin_comb, real_inner_comm (xMid - x₁Star) (xMid - x₂Star),
      hm₁_sq, hm₂_sq, hmin_mid] at hmul
    have hmul_pos : 0 ≤ ‖xMid - x₁Star‖ ^ 2 * ‖xMid - x₂Star‖ ^ 2 *
        (prop3Matrix (7 / 4) 2 xMid x₁Star x₂Star (3 ^ 2)).det := by
      rw [hm₁_sq, hm₂_sq]; linarith
    exact nonneg_of_mul_nonneg_right hmul_pos (by rw [hm₁_sq, hm₂_sq]; norm_num)
  have hex_mid : ∃ f₁ f₂ : EuclideanSpace ℝ (Fin 2) → EReal, ∃ g : EuclideanSpace ℝ (Fin 2),
      IsSmoothStronglyConvexMin (7 / 4) ⊤ x₁Star f₁ ∧
      IsSmoothStronglyConvexMin 2 ⊤ x₂Star f₂ ∧
      IsMinOn (fun x ↦ f₁ x + f₂ x) Set.univ xMid ∧
      g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f₁ xMid ∧
      -g ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) f₂ xMid ∧
      ‖g‖ ≤ 3 := by
    rw [prop_3_3_two_nonsmooth_repaired (by norm_num) (by norm_num) (by norm_num) hx_ne hB₁]
    have hb1 : (7 / 4 : ℝ) * ‖xMid - x₁Star‖ ≤ 3 := by
      rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, hm₁_sq]; norm_num
    have hb2 : (2 : ℝ) * ‖xMid - x₂Star‖ ≤ 3 := by
      rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, hm₂_sq]; norm_num
    exact ⟨hb1, hb2, Or.inr (Or.inr hdet_mid)⟩
  have ht₁_sq : ‖xTop - x₁Star‖ ^ 2 = 2 := by
    dsimp only [xTop, x₁Star]; rw [euclid2_sub_norm_sq]; norm_num
  have ht₂_sq : ‖xTop - x₂Star‖ ^ 2 = 2 := by
    dsimp only [xTop, x₂Star]; rw [euclid2_sub_norm_sq]; norm_num
  have hmin_top : ⟪xTop - x₁Star, xTop - x₂Star⟫_ℝ = 0 := by
    dsimp only [xTop, x₁Star, x₂Star]; rw [euclid2_sub_inner]; norm_num
  have hmin_top₁ : ⟪x₁Star - xTop, xTop - x₂Star⟫_ℝ = 0 := by
    rw [show x₁Star - xTop = -(xTop - x₁Star) by abel, inner_neg_left, hmin_top, neg_zero]
  have hmin_top₂ : ⟪x₂Star - xTop, xTop - x₁Star⟫_ℝ = 0 := by
    rw [show x₂Star - xTop = -(xTop - x₂Star) by abel, inner_neg_left, real_inner_comm, hmin_top,
      neg_zero]
  refine ⟨⟨⟨?_, ?_, hdet_mid, hex_mid, ?_⟩, ?_⟩, ?_⟩
  · rw [hm₂_sq, hmin_mid₁]; norm_num
  · rw [hm₁_sq, hmin_mid₂]; norm_num
  · obtain ⟨f₁, f₂, g, hf₁, hf₂, _, hg₁, hg₂, hgB⟩ := hex_mid
    exact thm_3_4_focal_distance_bound_repaired (by norm_num) (by norm_num) (by norm_num)
      hB₁ hf₁ hf₂ hg₁ hg₂ hgB
  · rw [prop_3_3_two_nonsmooth_repaired (by norm_num) (by norm_num) (by norm_num) hx_ne hB₁]
    rintro ⟨_, _, hi | hii | hdet⟩
    · rw [ht₂_sq, hmin_top₁] at hi; norm_num at hi
    · rw [ht₁_sq, hmin_top₂] at hii; norm_num at hii
    · have hxt₁ : xTop ≠ x₁Star := fin2_ne_of_zero (by simp [xTop, x₁Star])
      have hxt₂ : xTop ≠ x₂Star := fin2_ne_of_zero (by simp [xTop, x₂Star])
      have hmul := mul_sq_det_prop3Matrix (7 / 4) 2 xTop x₁Star x₂Star (3 ^ 2) hxt₁ hxt₂
      rw [norm_sq_lin_comb, real_inner_comm (xTop - x₁Star) (xTop - x₂Star),
        ht₁_sq, ht₂_sq, hmin_top] at hmul
      have hmul_nn : 0 ≤ ‖xTop - x₁Star‖ ^ 2 * ‖xTop - x₂Star‖ ^ 2 *
          (prop3Matrix (7 / 4) 2 xTop x₁Star x₂Star (3 ^ 2)).det := mul_nonneg (by positivity) hdet
      linarith
  · rw [prop_3_3_two_nonsmooth_repaired (by norm_num) le_rfl (by norm_num) hx_ne hB₂]
    have hb1 : (7 / 4 : ℝ) * ‖xTop - x₁Star‖ ≤ 3 := by
      rw [← sq_le_sq₀ (by positivity) (by norm_num), mul_pow, ht₁_sq]; norm_num
    refine ⟨hb1, by simp, Or.inl ?_⟩
    rw [hmin_top₁]; norm_num

end Benchmarks

end Papers.arxiv_2403_05467

end
