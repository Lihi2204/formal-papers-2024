/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ion Grama, Michael Nussbaum, "A functional
   Hungarian construction for sums of independent random variables", arXiv:2412.15043,
   https://arxiv.org/abs/2412.15043. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_15043/README.md.
-/

public import PaperLib.Probability.SakhanenkoQuantile.Defs

/-!
# Design Points and Half-Hölder Ball for Functional Hungarian Constructions

This module defines the uniform grid points `Papers.arxiv_2412_15043.designPoint`
($t_i = i / n$) and the $1/2$-Hölder ball `Papers.arxiv_2412_15043.holderHalfBall`
($\mathcal{H}(1/2, L)$) on $[0, 1]$, together with continuity, interval integrability, composition
with bounded Lipschitz maps on $[0, 1]$, and concrete non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2412_15043.designPoint`: uniform grid point `i / n` on `[0, 1]`, with
  `Papers.arxiv_2412_15043.designPoint_def`, `Papers.arxiv_2412_15043.designPoint_zero`,
  `Papers.arxiv_2412_15043.designPoint_self`, `Papers.arxiv_2412_15043.designPoint_nonneg`,
  `Papers.arxiv_2412_15043.designPoint_le_one`,
  `Papers.arxiv_2412_15043.designPoint_mem_Icc`, and
  `Papers.arxiv_2412_15043.designPoint_mono`.
* `Papers.arxiv_2412_15043.holderHalfBall`: set of functions `f : ℝ → ℝ` satisfying
  `|f x - f y| ≤ L * √|x - y|` and `|f x| ≤ L / 2` on `[0, 1]`, with
  `Papers.arxiv_2412_15043.holderHalfBall_def`,
  `Papers.arxiv_2412_15043.mem_holderHalfBall_iff`,
  `Papers.arxiv_2412_15043.holderHalfBall_continuousOn`,
  `Papers.arxiv_2412_15043.holderHalfBall_intervalIntegrable`,
  `Papers.arxiv_2412_15043.holderHalfBall_comp_lipschitzOn`, and positive inhabitation witnesses
  `Papers.arxiv_2412_15043.const_mem_holderHalfBall`,
  `Papers.arxiv_2412_15043.zero_mem_holderHalfBall`,
  `Papers.arxiv_2412_15043.half_mem_holderHalfBall`,
  `Papers.arxiv_2412_15043.affine_mem_holderHalfBall`, and
  `Papers.arxiv_2412_15043.sqrtSubHalf_mem_holderHalfBall`.

## Source correspondence

* `main.tex`: Section 2 (`\label{sec:NR}`, lines 365–374),
  defining $\mathcal{H}(1/2, L)$ and the uniform grid $t_i = i/n$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_15043

open ProbabilityTheory MeasureTheory Set

/-! ### Uniform Design Grid on `[0, 1]` -/

section DesignPoint

/-- Uniform grid point `i / n` on the unit interval `[0, 1]`. -/
noncomputable def designPoint (n i : ℕ) : ℝ := (i : ℝ) / (n : ℝ)

lemma designPoint_def (n i : ℕ) : designPoint n i = (i : ℝ) / (n : ℝ) := rfl

@[simp]
lemma designPoint_zero (n : ℕ) : designPoint n 0 = 0 := by
  rw [designPoint_def]
  simp

@[simp]
lemma designPoint_self {n : ℕ} (hn : n ≠ 0) : designPoint n n = 1 := by
  rw [designPoint_def]
  exact div_self (Nat.cast_ne_zero.mpr hn)

/-- Every uniform grid point is nonnegative. -/
lemma designPoint_nonneg (n i : ℕ) : 0 ≤ designPoint n i := by
  rw [designPoint_def]
  positivity

/-- Every uniform grid point with `i ≤ n` lies at most `1`. -/
lemma designPoint_le_one {n i : ℕ} (hi : i ≤ n) : designPoint n i ≤ 1 := by
  rw [designPoint_def]
  by_cases hn : n = 0
  · subst hn
    have hi0 : i = 0 := Nat.le_zero.mp hi
    subst hi0
    simp
  · exact (div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))).mpr (Nat.cast_le.mpr hi)

/-- Every uniform grid point with `i ≤ n` belongs to `[0, 1]`. -/
lemma designPoint_mem_Icc {n i : ℕ} (hi : i ≤ n) : designPoint n i ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨designPoint_nonneg n i, designPoint_le_one hi⟩

/-- Monotonicity of uniform grid points in the index `i`. -/
lemma designPoint_mono {n i j : ℕ} (hij : i ≤ j) : designPoint n i ≤ designPoint n j := by
  rw [designPoint_def, designPoint_def]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg n)

end DesignPoint

/-! ### The Half-Hölder Ball on `[0, 1]` -/

section HolderHalfBall

/-- The `1/2`-Hölder ball of radius `L` on `[0, 1]`: functions `f : ℝ → ℝ` satisfying
`|f x - f y| ≤ L * √|x - y|` and `|f x| ≤ L / 2` for all `x, y ∈ [0, 1]`. -/
def holderHalfBall (L : ℝ) : Set (ℝ → ℝ) :=
  {f | (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |f x - f y| ≤ L * Real.sqrt |x - y|) ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ L / 2)}

lemma holderHalfBall_def (L : ℝ) :
    holderHalfBall L =
      {f | (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
          |f x - f y| ≤ L * Real.sqrt |x - y|) ∧
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ L / 2)} := rfl

@[simp]
lemma mem_holderHalfBall_iff {L : ℝ} {f : ℝ → ℝ} :
    f ∈ holderHalfBall L ↔
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        |f x - f y| ≤ L * Real.sqrt |x - y|) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ L / 2) := Iff.rfl

/-- Every function in `holderHalfBall L` (with `0 ≤ L`) is continuous on `[0, 1]`. -/
theorem holderHalfBall_continuousOn {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : f ∈ holderHalfBall L) : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  have hf_hold := (mem_holderHalfBall_iff.mp hf).1
  refine ⟨(ε / (L + 1)) ^ 2, sq_pos_of_pos (div_pos hε (by linarith)), fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  have hsqrt : Real.sqrt |y - x| ≤ ε / (L + 1) := by
    have h1 : Real.sqrt |y - x| ≤ Real.sqrt ((ε / (L + 1)) ^ 2) := Real.sqrt_le_sqrt hxy.le
    rwa [Real.sqrt_sq (div_pos hε (by linarith)).le] at h1
  have hmul : L * Real.sqrt |y - x| ≤ L * (ε / (L + 1)) :=
    mul_le_mul_of_nonneg_left hsqrt hL
  have hlt : L * (ε / (L + 1)) < ε := by
    have hdiv : 0 < ε / (L + 1) := div_pos hε (by linarith)
    calc L * (ε / (L + 1)) < (L + 1) * (ε / (L + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) hdiv
      _ = ε := mul_div_cancel₀ ε (by linarith : L + 1 ≠ 0)
  exact ((hf_hold y hy x hx).trans hmul).trans_lt hlt

/-- Every function in `holderHalfBall L` (with `0 ≤ L`) is interval integrable on `[0, 1]`. -/
theorem holderHalfBall_intervalIntegrable {L : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : f ∈ holderHalfBall L) : IntervalIntegrable f volume 0 1 :=
  (holderHalfBall_continuousOn hL hf).intervalIntegrable_of_Icc zero_le_one

/-- Precomposing `f ∈ holderHalfBall L` (with `0 ≤ L`) with an `Lmax`-Lipschitz self-map `a`
of `[0, 1]` (with `1 ≤ Lmax`) yields a member of `holderHalfBall (L * √Lmax)`. -/
theorem holderHalfBall_comp_lipschitzOn {L Lmax : ℝ} (hL : 0 ≤ L) {f : ℝ → ℝ}
    (hf : f ∈ holderHalfBall L) (hLmax : 1 ≤ Lmax) {a : ℝ → ℝ}
    (ha_maps : Set.MapsTo a (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1))
    (ha_lip : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |a x - a y| ≤ Lmax * |x - y|) :
    (f ∘ a) ∈ holderHalfBall (L * Real.sqrt Lmax) := by
  obtain ⟨hf_hold, hf_bd⟩ := mem_holderHalfBall_iff.mp hf
  have hLmax_nn : 0 ≤ Lmax := by linarith
  refine mem_holderHalfBall_iff.mpr ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hsqrt : Real.sqrt |a x - a y| ≤ Real.sqrt Lmax * Real.sqrt |x - y| := by
      calc Real.sqrt |a x - a y|
          ≤ Real.sqrt (Lmax * |x - y|) := Real.sqrt_le_sqrt (ha_lip x hx y hy)
        _ = Real.sqrt Lmax * Real.sqrt |x - y| := Real.sqrt_mul hLmax_nn _
    calc |(f ∘ a) x - (f ∘ a) y|
        = |f (a x) - f (a y)| := rfl
      _ ≤ L * Real.sqrt |a x - a y| := hf_hold (a x) (ha_maps hx) (a y) (ha_maps hy)
      _ ≤ L * (Real.sqrt Lmax * Real.sqrt |x - y|) :=
          mul_le_mul_of_nonneg_left hsqrt hL
      _ = (L * Real.sqrt Lmax) * Real.sqrt |x - y| := by ring
  · have h1 : 1 ≤ Real.sqrt Lmax := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hLmax
    calc |(f ∘ a) x| = |f (a x)| := rfl
      _ ≤ L / 2 := hf_bd (a x) (ha_maps hx)
      _ = (L * 1) / 2 := by ring
      _ ≤ (L * Real.sqrt Lmax) / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hL) (by norm_num)

/-- Any constant function bounded in magnitude by `L / 2` belongs to `holderHalfBall L`. -/
lemma const_mem_holderHalfBall {L c : ℝ} (hc : |c| ≤ L / 2) :
    (fun _ : ℝ ↦ c) ∈ holderHalfBall L := by
  have hL : 0 ≤ L := by linarith [abs_nonneg c]
  refine mem_holderHalfBall_iff.mpr ⟨fun x _ y _ ↦ ?_, fun _ _ ↦ hc⟩
  rw [sub_self, abs_zero]
  exact mul_nonneg hL (Real.sqrt_nonneg _)

/-- The zero function belongs to `holderHalfBall L` for any `0 ≤ L`. -/
lemma zero_mem_holderHalfBall {L : ℝ} (hL : 0 ≤ L) :
    (fun _ : ℝ ↦ (0 : ℝ)) ∈ holderHalfBall L :=
  const_mem_holderHalfBall (by simpa using div_nonneg hL (by norm_num))

/-- The constant function `L / 2` belongs to `holderHalfBall L` for any `0 ≤ L`. -/
lemma half_mem_holderHalfBall {L : ℝ} (hL : 0 ≤ L) :
    (fun _ : ℝ ↦ L / 2) ∈ holderHalfBall L :=
  const_mem_holderHalfBall (by rw [abs_of_nonneg (div_nonneg hL (by norm_num))])

/-- Non-constant affine witness `(L / 2) * (2 * x - 1)` belonging to `holderHalfBall L`. -/
lemma affine_mem_holderHalfBall {L : ℝ} (hL : 0 ≤ L) :
    (fun x : ℝ ↦ (L / 2) * (2 * x - 1)) ∈ holderHalfBall L := by
  refine mem_holderHalfBall_iff.mpr ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hdiff : (L / 2) * (2 * x - 1) - (L / 2) * (2 * y - 1) = L * (x - y) := by ring
    have hxy_le : |x - y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith [hx.2, hy.1],
      by linarith [hx.1, hy.2]⟩
    have hsq : |x - y| ^ 2 ≤ |x - y| := by nlinarith [abs_nonneg (x - y)]
    have hsqrt : |x - y| ≤ Real.sqrt |x - y| := Real.le_sqrt_of_sq_le hsq
    rw [hdiff, abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left hsqrt hL
  · have habs : |2 * x - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [abs_mul, abs_of_nonneg (div_nonneg hL (by norm_num))]
    nlinarith [div_nonneg hL (by norm_num : (0 : ℝ) ≤ 2)]

/-- Genuine non-Lipschitz witness `L * √x - L / 2` belonging to `holderHalfBall L`. -/
lemma sqrtSubHalf_mem_holderHalfBall {L : ℝ} (hL : 0 ≤ L) :
    (fun x : ℝ ↦ L * Real.sqrt x - L / 2) ∈ holderHalfBall L := by
  refine mem_holderHalfBall_iff.mpr ⟨fun x hx y hy ↦ ?_, fun x hx ↦ ?_⟩
  · have hdiff : (L * Real.sqrt x - L / 2) - (L * Real.sqrt y - L / 2) =
        L * (Real.sqrt x - Real.sqrt y) := by ring
    have hsqrt_le : |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [sq_abs]
      rcases le_total y x with hyx | hxy
      · have hle : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
        have hsum_nn : 0 ≤ Real.sqrt x - Real.sqrt y := sub_nonneg.mpr hle
        calc (Real.sqrt x - Real.sqrt y) ^ 2
            = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x - Real.sqrt y) := sq _
          _ ≤ (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
              gcongr; linarith [Real.sqrt_nonneg y]
          _ = Real.sqrt x ^ 2 - Real.sqrt y ^ 2 := by ring
          _ = x - y := by rw [Real.sq_sqrt hx.1, Real.sq_sqrt hy.1]
          _ ≤ |x - y| := le_abs_self _
      · have hle : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
        have hsum_nn : 0 ≤ Real.sqrt y - Real.sqrt x := sub_nonneg.mpr hle
        calc (Real.sqrt x - Real.sqrt y) ^ 2
            = (Real.sqrt y - Real.sqrt x) * (Real.sqrt y - Real.sqrt x) := by ring
          _ ≤ (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
              gcongr; linarith [Real.sqrt_nonneg x]
          _ = Real.sqrt y ^ 2 - Real.sqrt x ^ 2 := by ring
          _ = y - x := by rw [Real.sq_sqrt hy.1, Real.sq_sqrt hx.1]
          _ ≤ |x - y| := by rw [← abs_neg, neg_sub]; exact le_abs_self _
    rw [hdiff, abs_mul, abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left hsqrt_le hL
  · have hsqrt0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hsqrt1 : Real.sqrt x ≤ 1 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hx.2
    have heq : L * Real.sqrt x - L / 2 = L * (Real.sqrt x - 1 / 2) := by ring
    have habs : |Real.sqrt x - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [heq, abs_mul, abs_of_nonneg hL]
    nlinarith

end HolderHalfBall

end Papers.arxiv_2412_15043
