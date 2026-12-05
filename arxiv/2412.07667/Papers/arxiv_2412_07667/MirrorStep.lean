module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, "A symbolic computational
   approach to the generalized gambler's ruin problem in one and two dimensions",
   arXiv:2412.07667, https://arxiv.org/abs/2412.07667, DOI:
   https://doi.org/10.1080/10236198.2025.2603390. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed

import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat

/-!
# Symmetric Mirror-Step Variant of One-Dimensional Gambler's Ruin

This module formalizes Section 4, the asymptotic probability guesses from Section 1 and Section 4,
and the Appendix A mirror-step verification examples of Lucy Martinez's paper
*A symbolic computational approach to the generalized gambler's ruin problem in one and two
dimensions* (`arXiv:2412.07667`).

In the symmetric mirror-step gambler's ruin walk on `{0, 1, ..., N}` with parameter `p ∈ [0, 1)`, a
particle at an interior site `0 < x < N` steps to `x - 1` with probability `(1 - p) / 2`, to
`x + 1` with probability `(1 - p) / 2`, or reflects to the mirror site `N - x` with probability
`p`, stopping upon reaching `0` or `N`.

## Main declarations

* `Papers.arxiv_2412_07667.IsMirrorProbRecurrence`: boundary-value recurrence for the probability
  of reaching `N` before `0` in the symmetric mirror-step walk.
* `Papers.arxiv_2412_07667.mirror_prob_unique`: discrete maximum principle proving uniqueness of
  solutions to `IsMirrorProbRecurrence` on `{0, ..., N}` for `0 < N` and `0 ≤ p < 1`.
* `Papers.arxiv_2412_07667.mirror_prob_add_symm`: reflection symmetry `f x + f (N - x) = 1`.
* `Papers.arxiv_2412_07667.mirror_prob_iff_inhomogeneous`: equivalence between the mirror-step
  recurrence and the reduced inhomogeneous three-term recurrence.
* `Papers.arxiv_2412_07667.mirrorProbFormula`,
  `Papers.arxiv_2412_07667.mirrorProbFormula_satisfies`,
  `Papers.arxiv_2412_07667.mirror_prob_eq_formula`: closed-form winning probability formula in
  terms of the characteristic roots `(1 ± √p) / (1 ∓ √p)` for `0 < p < 1`.
* `Papers.arxiv_2412_07667.tendsto_mirrorProbFormula_atTop`,
  `Papers.arxiv_2412_07667.tendsto_mirrorProbFormula_one`,
  `Papers.arxiv_2412_07667.tendsto_mirrorProbFormula_two`,
  `Papers.arxiv_2412_07667.tendsto_mirrorProbFormula_sub_two`: large-`N` asymptotic limits for
  fixed `x`, `x = 1`, `x = 2`, and `x = N - 2`.
* `Papers.arxiv_2412_07667.IsMirrorExpRecurrence`,
  `Papers.arxiv_2412_07667.mirrorExpFormula_satisfies`,
  `Papers.arxiv_2412_07667.mirror_exp_eq`,
  `Papers.arxiv_2412_07667.mirror_exp_zero_eq`: closed-form expected duration `(1 - p)⁻¹ x(N - x)`
  and its specialization at `p = 0`.
* `Papers.arxiv_2412_07667.appendix_probN2_five_third`,
  `Papers.arxiv_2412_07667.appendix_expN2_five_third`: exact rational values for `N = 5` and
  `p = 1 / 3` matching the Maple procedures `ProbN2` and `ExpN2`.

## Source correspondence

`main.tex` (`arXiv:2412.07667`):
* `\label{sec:mirror step}`, `\label{eq:prob recurrence mirror}`:
  `IsMirrorProbRecurrence`, `mirror_prob_unique`.
* `\label{lem:mirror probability equal to 1}`: `mirror_prob_add_symm`.
* `\label{eq:inhomogeneous eq}`: `mirror_prob_iff_inhomogeneous`.
* `\label{thm:probability mirror}`: `mirrorRootPlus_eq_quadratic`,
  `mirrorRootMinus_eq_quadratic`, `mirrorProbFormula`, `mirrorProbFormula_satisfies`,
  `mirror_prob_eq_formula`.
* `\label{cor:probability at infinity}`,
  `\label{guess:x=N-2}`: `tendsto_mirrorProbFormula_atTop`, `tendsto_mirrorProbFormula_one`,
  `tendsto_mirrorProbFormula_two`, `tendsto_mirrorProbFormula_sub_two`.
* `\label{eq:mirror exp}`, `\label{thm:expected duration mirror}`:
  `IsMirrorExpRecurrence`, `mirror_exp_unique`, `mirrorExpFormula_satisfies`, `mirror_exp_eq`,
  `mirror_exp_zero_eq`.
* `\label{appendix:mirror}` (`GGR1dMirror.txt`):
  `appendix_probN2_five_third`, `appendix_expN2_five_third`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_07667

/-! ### Symmetric mirror-step probability recurrence and discrete maximum principle -/

/-- Boundary-value recurrence satisfied by the winning probability `f x` of reaching `N` before
`0` in the symmetric mirror-step gambler's ruin walk on `{0, 1, ..., N}` with mirror-step
probability `p`. -/
def IsMirrorProbRecurrence (N : ℕ) (p : ℝ) (f : ℕ → ℝ) : Prop :=
  f 0 = 0 ∧ f N = 1 ∧
    ∀ x, 0 < x → x < N →
      f x = ((1 - p) / 2) * f (x - 1) + ((1 - p) / 2) * f (x + 1) + p * f (N - x)

/-- Unfolding equation for `IsMirrorProbRecurrence`. -/
theorem isMirrorProbRecurrence_def (N : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    IsMirrorProbRecurrence N p f ↔
      f 0 = 0 ∧ f N = 1 ∧
        ∀ x, 0 < x → x < N →
          f x = ((1 - p) / 2) * f (x - 1) + ((1 - p) / 2) * f (x + 1) + p * f (N - x) :=
  Iff.rfl

/-- Characterization of `IsMirrorProbRecurrence` by its boundary conditions and interior step
equation. -/
@[simp, grind =]
theorem isMirrorProbRecurrence_iff (N : ℕ) (p : ℝ) (f : ℕ → ℝ) :
    IsMirrorProbRecurrence N p f ↔
      f 0 = 0 ∧ f N = 1 ∧
        ∀ x, 0 < x → x < N →
          f x = ((1 - p) / 2) * f (x - 1) + ((1 - p) / 2) * f (x + 1) + p * f (N - x) :=
  Iff.rfl

/-- Discrete maximum principle for a three-term subharmonic operator on `{0, ..., N}`: any
subsolution with nonnegative weights `a > 0`, `b ≥ 0`, `c ≥ 0` summing to at most `1` that is
nonpositive at `0` and `N` is nonpositive throughout `{0, ..., N}`. -/
private lemma three_term_hom_nonpos {N : ℕ} {a b c : ℝ} {u : ℕ → ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c ≤ 1)
    (hu0 : u 0 ≤ 0) (huN : u N ≤ 0)
    (hstep : ∀ x, 0 < x → x < N → u x ≤ a * u (x - 1) + b * u (x + 1) + c * u (N - x)) :
    ∀ x ≤ N, u x ≤ 0 := by
  classical
  let S : Finset ℕ := Finset.Icc 0 N
  have hS : S.Nonempty := ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le N)⟩
  obtain ⟨x₀, hx₀S, hx₀max⟩ := Finset.exists_max_image S u hS
  set M : ℝ := u x₀
  suffices hM : M ≤ 0 by
    intro x hx
    exact (hx₀max x (Finset.mem_Icc.mpr ⟨Nat.zero_le x, hx⟩)).trans hM
  by_contra! hMpos
  let T : Finset ℕ := S.filter (fun y ↦ u y = M)
  have hT : T.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨hx₀S, rfl⟩⟩
  set x : ℕ := T.min' hT
  have hxT : x ∈ T := Finset.min'_mem T hT
  obtain ⟨hxS, hux⟩ := Finset.mem_filter.mp hxT
  have hx_le_N : x ≤ N := (Finset.mem_Icc.mp hxS).2
  have hx_ne_zero : x ≠ 0 := by
    intro hx0
    rw [hx0] at hux
    linarith
  have hx_ne_N : x ≠ N := by
    intro hxN
    rw [hxN] at hux
    linarith
  have hx_pos : 0 < x := Nat.pos_of_ne_zero hx_ne_zero
  have hx_lt_N : x < N := lt_of_le_of_ne hx_le_N hx_ne_N
  have hxm1_lt : u (x - 1) < M := by
    have hxm1S : x - 1 ∈ S := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have hle : u (x - 1) ≤ M := hx₀max (x - 1) hxm1S
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hmem : x - 1 ∈ T := Finset.mem_filter.mpr ⟨hxm1S, heq⟩
    have hmin : x ≤ x - 1 := Finset.min'_le T (x - 1) hmem
    omega
  have hxp1_le : u (x + 1) ≤ M :=
    hx₀max (x + 1) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have hNx_le : u (N - x) ≤ M :=
    hx₀max (N - x) (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
  have h1 : a * u (x - 1) < a * M := mul_lt_mul_of_pos_left hxm1_lt ha
  have h2 : b * u (x + 1) ≤ b * M := mul_le_mul_of_nonneg_left hxp1_le hb
  have h3 : c * u (N - x) ≤ c * M := mul_le_mul_of_nonneg_left hNx_le hc
  have hsumM : a * M + b * M + c * M ≤ M := by
    have hmul : (a + b + c) * M ≤ 1 * M := mul_le_mul_of_nonneg_right habc hMpos.le
    linarith
  have hrec := hstep x hx_pos hx_lt_N
  linarith

/-- Uniqueness of solutions to the symmetric mirror-step probability recurrence on `{0, ..., N}`
when `0 ≤ p < 1`. -/
theorem mirror_prob_unique {N : ℕ} {p : ℝ} {f₁ f₂ : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hf₁ : IsMirrorProbRecurrence N p f₁) (hf₂ : IsMirrorProbRecurrence N p f₂) :
    ∀ x ≤ N, f₁ x = f₂ x := by
  have hsub : ∀ {g₁ g₂ : ℕ → ℝ}, IsMirrorProbRecurrence N p g₁ → IsMirrorProbRecurrence N p g₂ →
      ∀ x ≤ N, g₁ x - g₂ x ≤ 0 := by
    intro g₁ g₂ hg₁ hg₂
    refine three_term_hom_nonpos (a := (1 - p) / 2) (b := (1 - p) / 2) (c := p)
      (by linarith) (by linarith) hp0 (by linarith) ?_ ?_ ?_
    · rw [hg₁.1, hg₂.1, sub_self]
    · rw [hg₁.2.1, hg₂.2.1, sub_self]
    · intro x hx0 hxN
      rw [hg₁.2.2 x hx0 hxN, hg₂.2.2 x hx0 hxN]
      exact le_of_eq (by ring)
  intro x hx
  have h1 := hsub hf₁ hf₂ x hx
  have h2 := hsub hf₂ hf₁ x hx
  linarith

/-! ### Reflection symmetry and inhomogeneous reduction -/

/-- Reflection symmetry for the symmetric mirror-step probability recurrence: the winning
probabilities starting from `x` and `N - x` sum to `1` for every `x ≤ N`. -/
theorem mirror_prob_add_symm {N : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hf : IsMirrorProbRecurrence N p f) :
    ∀ x ≤ N, f x + f (N - x) = 1 := by
  let g : ℕ → ℝ := fun x ↦ 1 - f (N - x)
  have hg : IsMirrorProbRecurrence N p g := by
    refine ⟨?_, ?_, ?_⟩
    · dsimp [g]
      rw [hf.2.1, sub_self]
    · dsimp [g]
      rw [Nat.sub_self, hf.1, sub_zero]
    · intro x hx0 hxN
      dsimp [g]
      have hy0 : 0 < N - x := by omega
      have hyN : N - x < N := by omega
      have hsub1 : N - x - 1 = N - (x + 1) := by omega
      have hadd1 : N - x + 1 = N - (x - 1) := by omega
      have hsub2 : N - (N - x) = x := by omega
      have hfy := hf.2.2 (N - x) hy0 hyN
      rw [hsub1, hadd1, hsub2] at hfy
      rw [hsub2]
      linarith
  intro x hx
  have hgx := mirror_prob_unique hp0 hp1 hg hf x hx
  dsimp [g] at hgx
  linarith

/-- Equivalence between the symmetric mirror-step probability recurrence and the reduced
inhomogeneous three-term recurrence without the reflection term `f (N - x)`. -/
theorem mirror_prob_iff_inhomogeneous {N : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) :
    IsMirrorProbRecurrence N p f ↔
      f 0 = 0 ∧ f N = 1 ∧
        ∀ x, 0 < x → x < N →
          f x = p / (1 + p) + (1 / 2) * ((1 - p) / (1 + p)) * f (x - 1) +
            (1 / 2) * ((1 - p) / (1 + p)) * f (x + 1) := by
  have hp1_pos : 0 < 1 + p := by linarith
  have hp1_ne : 1 + p ≠ 0 := hp1_pos.ne'
  constructor
  · intro hf
    refine ⟨hf.1, hf.2.1, ?_⟩
    intro x hx0 hxN
    have hsymm : f x + f (N - x) = 1 := mirror_prob_add_symm hp0 hp1 hf x hxN.le
    have hrec := hf.2.2 x hx0 hxN
    have hfx : f (N - x) = 1 - f x := by linarith
    rw [hfx] at hrec
    field_simp [hp1_ne]
    linarith
  · rintro ⟨hf0, hfN, hinh⟩
    let g : ℕ → ℝ := fun x ↦ 1 - f (N - x)
    have hg_inh : ∀ x, 0 < x → x < N →
        g x = p / (1 + p) + (1 / 2) * ((1 - p) / (1 + p)) * g (x - 1) +
          (1 / 2) * ((1 - p) / (1 + p)) * g (x + 1) := by
      intro x hx0 hxN
      dsimp [g]
      have hy0 : 0 < N - x := by omega
      have hyN : N - x < N := by omega
      have hsub1 : N - x - 1 = N - (x + 1) := by omega
      have hadd1 : N - x + 1 = N - (x - 1) := by omega
      have hfy := hinh (N - x) hy0 hyN
      rw [hsub1, hadd1] at hfy
      field_simp [hp1_ne] at hfy ⊢
      linarith
    have hsymm : ∀ x ≤ N, f x + f (N - x) = 1 := by
      have hc_pos : 0 < (1 / 2) * ((1 - p) / (1 + p)) := by positivity
      have hc_sum :
          (1 / 2) * ((1 - p) / (1 + p)) + (1 / 2) * ((1 - p) / (1 + p)) + 0 ≤ 1 := by
        have hle : (1 - p) / (1 + p) ≤ 1 := by
          rw [div_le_one hp1_pos]
          linarith
        linarith
      have hle : ∀ {u₁ u₂ : ℕ → ℝ},
          u₁ 0 = 0 → u₁ N = 1 →
          (∀ x, 0 < x → x < N →
            u₁ x = p / (1 + p) + (1 / 2) * ((1 - p) / (1 + p)) * u₁ (x - 1) +
              (1 / 2) * ((1 - p) / (1 + p)) * u₁ (x + 1)) →
          u₂ 0 = 0 → u₂ N = 1 →
          (∀ x, 0 < x → x < N →
            u₂ x = p / (1 + p) + (1 / 2) * ((1 - p) / (1 + p)) * u₂ (x - 1) +
              (1 / 2) * ((1 - p) / (1 + p)) * u₂ (x + 1)) →
          ∀ x ≤ N, u₁ x - u₂ x ≤ 0 := by
        intro u₁ u₂ hu₁0 hu₁N hu₁ hu₂0 hu₂N hu₂
        refine three_term_hom_nonpos hc_pos hc_pos.le le_rfl hc_sum ?_ ?_ ?_
        · rw [hu₁0, hu₂0, sub_self]
        · rw [hu₁N, hu₂N, sub_self]
        · intro x hx0 hxN
          rw [hu₁ x hx0 hxN, hu₂ x hx0 hxN]
          simp only [zero_mul, add_zero]
          exact le_of_eq (by ring)
      have hg0 : g 0 = 0 := by dsimp [g]; rw [hfN, sub_self]
      have hgN : g N = 1 := by dsimp [g]; rw [Nat.sub_self, hf0, sub_zero]
      intro x hx
      have h1 := hle hg0 hgN hg_inh hf0 hfN hinh x hx
      have h2 := hle hf0 hfN hinh hg0 hgN hg_inh x hx
      dsimp [g] at h1 h2
      linarith
    refine ⟨hf0, hfN, ?_⟩
    intro x hx0 hxN
    have hfx : f (N - x) = 1 - f x := by
      have := hsymm x hxN.le
      linarith
    have hrec := hinh x hx0 hxN
    rw [hfx]
    field_simp [hp1_ne] at hrec ⊢
    linarith

/-! ### Closed-form winning probability formula -/

/-- Algebraic simplification of the positive characteristic root `(1 + p + 2√p) / (1 - p)` to
`(1 + √p) / (1 - √p)` for `0 ≤ p < 1`. -/
theorem mirrorRootPlus_eq_quadratic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (1 + Real.sqrt p) / (1 - Real.sqrt p) = (1 + p + 2 * Real.sqrt p) / (1 - p) := by
  have hs_lt : Real.sqrt p < 1 := by
    rw [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff_of_pos zero_lt_one]
    exact hp1
  have h1s : 1 - Real.sqrt p ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  rw [div_eq_div_iff h1s h1p]
  calc
    (1 + Real.sqrt p) * (1 - p) = (1 + Real.sqrt p) * (1 - Real.sqrt p ^ 2) := by rw [hsq]
    _ = (1 + Real.sqrt p ^ 2 + 2 * Real.sqrt p) * (1 - Real.sqrt p) := by ring
    _ = (1 + p + 2 * Real.sqrt p) * (1 - Real.sqrt p) := by rw [hsq]

/-- Algebraic simplification of the reciprocal characteristic root `(1 + p - 2√p) / (1 - p)` to
`(1 - √p) / (1 + √p)` for `0 ≤ p < 1`. -/
theorem mirrorRootMinus_eq_quadratic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (1 - Real.sqrt p) / (1 + Real.sqrt p) = (1 + p - 2 * Real.sqrt p) / (1 - p) := by
  have hs_nonneg : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have h1s : 1 + Real.sqrt p ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0
  rw [div_eq_div_iff h1s h1p]
  calc
    (1 - Real.sqrt p) * (1 - p) = (1 - Real.sqrt p) * (1 - Real.sqrt p ^ 2) := by rw [hsq]
    _ = (1 + Real.sqrt p ^ 2 - 2 * Real.sqrt p) * (1 + Real.sqrt p) := by ring
    _ = (1 + p - 2 * Real.sqrt p) * (1 + Real.sqrt p) := by rw [hsq]

/-- Closed-form expression for the winning probability `f_N^{(p)}(x)` of reaching `N` before `0`
starting from `x` in the symmetric mirror-step gambler's ruin walk with parameter `p`. -/
noncomputable def mirrorProbFormula (p : ℝ) (N x : ℕ) : ℝ :=
  let rPlus := (1 + Real.sqrt p) / (1 - Real.sqrt p)
  let rMinus := (1 - Real.sqrt p) / (1 + Real.sqrt p)
  (1 / 2) * ((rMinus ^ N + 1) / (rPlus ^ N - rMinus ^ N)) * rPlus ^ x +
    (1 / 2) * ((rPlus ^ N + 1) / (rMinus ^ N - rPlus ^ N)) * rMinus ^ x + (1 / 2)

/-- Unfolding equation for `mirrorProbFormula`. -/
theorem mirrorProbFormula_def (p : ℝ) (N x : ℕ) :
    mirrorProbFormula p N x =
      let rPlus := (1 + Real.sqrt p) / (1 - Real.sqrt p)
      let rMinus := (1 - Real.sqrt p) / (1 + Real.sqrt p)
      (1 / 2) * ((rMinus ^ N + 1) / (rPlus ^ N - rMinus ^ N)) * rPlus ^ x +
        (1 / 2) * ((rPlus ^ N + 1) / (rMinus ^ N - rPlus ^ N)) * rMinus ^ x + (1 / 2) :=
  rfl

private lemma mirror_roots_props {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let rPlus := (1 + Real.sqrt p) / (1 - Real.sqrt p)
    let rMinus := (1 - Real.sqrt p) / (1 + Real.sqrt p)
    0 < rMinus ∧ rMinus < 1 ∧ 1 < rPlus ∧ rPlus * rMinus = 1 ∧
      ((1 - p) / (2 * (1 + p))) * (rPlus + rMinus) = 1 := by
  dsimp only
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp0
  have hs_lt : Real.sqrt p < 1 := by
    rw [← Real.sqrt_one, Real.sqrt_lt_sqrt_iff_of_pos zero_lt_one]
    exact hp1
  have h1ms : 0 < 1 - Real.sqrt p := by linarith
  have h1ps : 0 < 1 + Real.sqrt p := by linarith
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  refine ⟨div_pos h1ms h1ps, ?_, ?_, ?_, ?_⟩
  · rw [div_lt_one h1ps]
    linarith
  · rw [one_lt_div h1ms]
    linarith
  · field_simp [h1ms.ne', h1ps.ne']
  · have h1p : 1 + p ≠ 0 := by linarith
    have h1mp : 1 - p ≠ 0 := by linarith
    have hsum :
        (1 + Real.sqrt p) / (1 - Real.sqrt p) + (1 - Real.sqrt p) / (1 + Real.sqrt p) =
          2 * (1 + p) / (1 - p) := by
      rw [div_add_div _ _ h1ms.ne' h1ps.ne', div_eq_div_iff (mul_ne_zero h1ms.ne' h1ps.ne') h1mp]
      calc
        ((1 + Real.sqrt p) * (1 + Real.sqrt p) + (1 - Real.sqrt p) * (1 - Real.sqrt p)) *
            (1 - p) =
            (2 + 2 * Real.sqrt p ^ 2) * (1 - p) := by ring
        _ = (2 + 2 * p) * (1 - Real.sqrt p ^ 2) := by rw [hsq]
        _ = 2 * (1 + p) * ((1 - Real.sqrt p) * (1 + Real.sqrt p)) := by ring
    rw [hsum]
    field_simp [h1p, h1mp]

private lemma mirror_root_pow_step {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hr : ((1 - p) / (2 * (1 + p))) * (r + r⁻¹) = 1) (hr0 : r ≠ 0) {x : ℕ} (hx : 0 < x) :
    r ^ x = (1 / 2) * ((1 - p) / (1 + p)) * r ^ (x - 1) +
      (1 / 2) * ((1 - p) / (1 + p)) * r ^ (x + 1) := by
  have h1p : 1 + p ≠ 0 := by linarith
  have hquad : r = (1 / 2) * ((1 - p) / (1 + p)) * (1 + r ^ 2) := by
    have hmul := congrArg (fun t ↦ (2 * (1 + p)) * r * t) hr
    have h1 : 2 * (1 + p) * r * (((1 - p) / (2 * (1 + p))) * (r + r⁻¹)) =
        (1 - p) * (r ^ 2 + 1) := by
      field_simp [h1p, hr0]
    have h2 : 2 * (1 + p) * r * 1 = 2 * (1 + p) * r := by ring
    have h3 : (1 - p) * (r ^ 2 + 1) = 2 * (1 + p) * r := by linarith
    field_simp [h1p]
    linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  calc
    r ^ (k + 1) = r ^ k * r := pow_succ r k
    _ = r ^ k * ((1 / 2) * ((1 - p) / (1 + p)) * (1 + r ^ 2)) := by nth_rw 2 [hquad]
    _ = (1 / 2) * ((1 - p) / (1 + p)) * r ^ k +
          (1 / 2) * ((1 - p) / (1 + p)) * r ^ (k + 1 + 1) := by
      rw [pow_succ, pow_succ]
      ring

private lemma mirror_linear_comb_zero {N : ℕ} {rP rM : ℝ} (hdiff : rP ^ N - rM ^ N ≠ 0) :
    (1 / 2) * ((rM ^ N + 1) / (rP ^ N - rM ^ N)) * rP ^ 0 +
      (1 / 2) * ((rP ^ N + 1) / (rM ^ N - rP ^ N)) * rM ^ 0 + (1 / 2) = 0 := by
  simp only [pow_zero, mul_one]
  have hneg : rM ^ N - rP ^ N = -(rP ^ N - rM ^ N) := by ring
  rw [hneg]
  field_simp [hdiff]
  ring

private lemma mirror_linear_comb_self {N : ℕ} {rP rM : ℝ} (hdiff : rP ^ N - rM ^ N ≠ 0) :
    (1 / 2) * ((rM ^ N + 1) / (rP ^ N - rM ^ N)) * rP ^ N +
      (1 / 2) * ((rP ^ N + 1) / (rM ^ N - rP ^ N)) * rM ^ N + (1 / 2) = 1 := by
  have hneg : rM ^ N - rP ^ N = -(rP ^ N - rM ^ N) := by ring
  rw [hneg]
  field_simp [hdiff]
  ring

/-- Verification that `mirrorProbFormula p N` satisfies the symmetric mirror-step probability
recurrence and boundary conditions for `0 < N` and `0 < p < 1`. -/
theorem mirrorProbFormula_satisfies {N : ℕ} {p : ℝ} (hN : 0 < N) (hp0 : 0 < p) (hp1 : p < 1) :
    IsMirrorProbRecurrence N p (mirrorProbFormula p N) := by
  obtain ⟨hrM_pos, hrM_lt, hrP_gt, hr_mul, hr_sum⟩ := mirror_roots_props hp0 hp1
  set rPlus : ℝ := (1 + Real.sqrt p) / (1 - Real.sqrt p)
  set rMinus : ℝ := (1 - Real.sqrt p) / (1 + Real.sqrt p)
  have hrP_pos : 0 < rPlus := zero_lt_one.trans hrP_gt
  have hrMN_lt : rMinus ^ N < 1 := pow_lt_one₀ hrM_pos.le hrM_lt hN.ne'
  have hrPN_gt : 1 < rPlus ^ N := one_lt_pow₀ hrP_gt hN.ne'
  have hdiff1 : rPlus ^ N - rMinus ^ N ≠ 0 := by linarith
  rw [mirror_prob_iff_inhomogeneous hp0.le hp1]
  refine ⟨mirror_linear_comb_zero hdiff1, mirror_linear_comb_self hdiff1, ?_⟩
  intro x hx0 _
  have hrM_inv : rMinus = rPlus⁻¹ := eq_inv_of_mul_eq_one_right hr_mul
  have hrP_inv : rPlus = rMinus⁻¹ := eq_inv_of_mul_eq_one_left hr_mul
  have hrP_sum : ((1 - p) / (2 * (1 + p))) * (rPlus + rPlus⁻¹) = 1 := by
    rwa [← hrM_inv]
  have hrM_sum : ((1 - p) / (2 * (1 + p))) * (rMinus + rMinus⁻¹) = 1 := by
    rw [← hrP_inv, add_comm rMinus rPlus]
    exact hr_sum
  have hstepP := mirror_root_pow_step hp0.le hp1 hrP_sum hrP_pos.ne' hx0
  have hstepM := mirror_root_pow_step hp0.le hp1 hrM_sum hrM_pos.ne' hx0
  have h1p : 1 + p ≠ 0 := by linarith
  have hconst : (1 / 2 : ℝ) = p / (1 + p) + (1 / 2) * ((1 - p) / (1 + p)) * (1 / 2) +
      (1 / 2) * ((1 - p) / (1 + p)) * (1 / 2) := by
    field_simp [h1p]
    ring
  rw [mirrorProbFormula_def, mirrorProbFormula_def, mirrorProbFormula_def]
  dsimp only
  set A : ℝ := (1 / 2) * ((rMinus ^ N + 1) / (rPlus ^ N - rMinus ^ N))
  set B : ℝ := (1 / 2) * ((rPlus ^ N + 1) / (rMinus ^ N - rPlus ^ N))
  calc
    A * rPlus ^ x + B * rMinus ^ x + 1 / 2 =
        A * ((1 / 2) * ((1 - p) / (1 + p)) * rPlus ^ (x - 1) +
          (1 / 2) * ((1 - p) / (1 + p)) * rPlus ^ (x + 1)) +
        B * ((1 / 2) * ((1 - p) / (1 + p)) * rMinus ^ (x - 1) +
          (1 / 2) * ((1 - p) / (1 + p)) * rMinus ^ (x + 1)) +
        (p / (1 + p) + (1 / 2) * ((1 - p) / (1 + p)) * (1 / 2) +
          (1 / 2) * ((1 - p) / (1 + p)) * (1 / 2)) := by
      rw [← hstepP, ← hstepM, ← hconst]
    _ = p / (1 + p) +
        (1 / 2) * ((1 - p) / (1 + p)) * (A * rPlus ^ (x - 1) + B * rMinus ^ (x - 1) + 1 / 2) +
        (1 / 2) * ((1 - p) / (1 + p)) * (A * rPlus ^ (x + 1) + B * rMinus ^ (x + 1) + 1 / 2) := by
      ring

/-- Closed-form solution for the winning probability in the symmetric mirror-step gambler's ruin
problem for `0 < N` and `0 < p < 1`. -/
theorem mirror_prob_eq_formula {N : ℕ} {p : ℝ} {f : ℕ → ℝ}
    (hN : 0 < N) (hp0 : 0 < p) (hp1 : p < 1) (hf : IsMirrorProbRecurrence N p f) :
    ∀ x ≤ N, f x = mirrorProbFormula p N x :=
  mirror_prob_unique hp0.le hp1 hf (mirrorProbFormula_satisfies hN hp0 hp1)

/-! ### Large-`N` asymptotic limits and explicit specializations -/

/-- Large-`N` limit of the symmetric mirror-step winning probability for a fixed starting position
`x` and `0 < p < 1`. -/
theorem tendsto_mirrorProbFormula_atTop {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ mirrorProbFormula p N x) Filter.atTop
      (nhds (1 / 2 - (1 / 2) * ((1 - Real.sqrt p) / (1 + Real.sqrt p)) ^ x)) := by
  obtain ⟨hrM_pos, hrM_lt, hrP_gt, hr_mul, _⟩ := mirror_roots_props hp0 hp1
  set rPlus : ℝ := (1 + Real.sqrt p) / (1 - Real.sqrt p)
  set rMinus : ℝ := (1 - Real.sqrt p) / (1 + Real.sqrt p)
  have hnorm : ‖rMinus‖ < 1 := by
    rw [Real.norm_of_nonneg hrM_pos.le]
    exact hrM_lt
  have hlim1 : Filter.Tendsto (fun N : ℕ ↦ rMinus ^ N) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm
  have hlim2 : Filter.Tendsto (fun N : ℕ ↦ rMinus ^ (2 * N)) Filter.atTop (nhds 0) := by
    have hnorm2 : ‖rMinus ^ 2‖ < 1 := by
      rw [norm_pow, Real.norm_of_nonneg hrM_pos.le]
      nlinarith
    have hpow := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hnorm2
    simpa only [← pow_mul] using hpow
  have hev : ∀ᶠ N in Filter.atTop,
      mirrorProbFormula p N x =
        (1 / 2) * ((rMinus ^ N * (rMinus ^ N + 1)) / (1 - rMinus ^ (2 * N))) * rPlus ^ x +
          (1 / 2) * (-(1 + rMinus ^ N) / (1 - rMinus ^ (2 * N))) * rMinus ^ x + (1 / 2) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
    have hN : 0 < N := hN1
    have hrMN_lt : rMinus ^ N < 1 := pow_lt_one₀ hrM_pos.le hrM_lt hN.ne'
    have hrPN_gt : 1 < rPlus ^ N := one_lt_pow₀ hrP_gt hN.ne'
    have hdiff1 : rPlus ^ N - rMinus ^ N ≠ 0 := by linarith
    have hdiff2 : rMinus ^ N - rPlus ^ N ≠ 0 := by linarith
    have hdenom : 1 - rMinus ^ (2 * N) ≠ 0 := by
      have : rMinus ^ (2 * N) < 1 := pow_lt_one₀ hrM_pos.le hrM_lt (by omega)
      linarith
    have hprodN : rPlus ^ N * rMinus ^ N = 1 := by
      rw [← mul_pow, hr_mul, one_pow]
    have hsqN : rMinus ^ N * rMinus ^ N = rMinus ^ (2 * N) := by
      rw [← pow_add, two_mul]
    have hc1 : (rMinus ^ N + 1) / (rPlus ^ N - rMinus ^ N) =
        (rMinus ^ N * (rMinus ^ N + 1)) / (1 - rMinus ^ (2 * N)) := by
      rw [div_eq_div_iff hdiff1 hdenom]
      calc
        (rMinus ^ N + 1) * (1 - rMinus ^ (2 * N)) =
            (rMinus ^ N + 1) * (rPlus ^ N * rMinus ^ N - rMinus ^ N * rMinus ^ N) := by
          rw [hprodN, hsqN]
        _ = rMinus ^ N * (rMinus ^ N + 1) * (rPlus ^ N - rMinus ^ N) := by ring
    have hc2 : (rPlus ^ N + 1) / (rMinus ^ N - rPlus ^ N) =
        -(1 + rMinus ^ N) / (1 - rMinus ^ (2 * N)) := by
      rw [div_eq_div_iff hdiff2 hdenom]
      calc
        (rPlus ^ N + 1) * (1 - rMinus ^ (2 * N)) =
            (rPlus ^ N + 1) * (rPlus ^ N * rMinus ^ N - rMinus ^ N * rMinus ^ N) := by
          rw [hprodN, hsqN]
        _ = -(rPlus ^ N * rMinus ^ N + rMinus ^ N) * (rMinus ^ N - rPlus ^ N) := by ring
        _ = -(1 + rMinus ^ N) * (rMinus ^ N - rPlus ^ N) := by rw [hprodN]
    rw [mirrorProbFormula_def]
    dsimp only
    rw [hc1, hc2]
  rw [Filter.tendsto_congr' hev]
  have hden_lim : Filter.Tendsto (fun N : ℕ ↦ 1 - rMinus ^ (2 * N)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim2
  have hc1_lim :
      Filter.Tendsto (fun N : ℕ ↦ (rMinus ^ N * (rMinus ^ N + 1)) / (1 - rMinus ^ (2 * N)))
        Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto (fun N : ℕ ↦ rMinus ^ N * (rMinus ^ N + 1))
        Filter.atTop (nhds (0 * (0 + 1))) :=
      hlim1.mul (hlim1.add (tendsto_const_nhds (x := (1 : ℝ))))
    convert hnum.div hden_lim one_ne_zero using 2
    ring
  have hc2_lim :
      Filter.Tendsto (fun N : ℕ ↦ -(1 + rMinus ^ N) / (1 - rMinus ^ (2 * N)))
        Filter.atTop (nhds (-1)) := by
    have hnum : Filter.Tendsto (fun N : ℕ ↦ -(1 + rMinus ^ N))
        Filter.atTop (nhds (-(1 + 0))) :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add hlim1).neg
    convert hnum.div hden_lim one_ne_zero using 2
    ring
  have htot :
      Filter.Tendsto
        (fun N : ℕ ↦
          (1 / 2) * ((rMinus ^ N * (rMinus ^ N + 1)) / (1 - rMinus ^ (2 * N))) * rPlus ^ x +
            (1 / 2) * (-(1 + rMinus ^ N) / (1 - rMinus ^ (2 * N))) * rMinus ^ x + (1 / 2))
        Filter.atTop
        (nhds ((1 / 2) * 0 * rPlus ^ x + (1 / 2) * (-1) * rMinus ^ x + (1 / 2))) :=
    (((tendsto_const_nhds.mul hc1_lim).mul tendsto_const_nhds).add
      ((tendsto_const_nhds.mul hc2_lim).mul tendsto_const_nhds)).add tendsto_const_nhds
  convert htot using 2
  ring

/-- Large-`N` limit of the winning probability when starting at `x = 1`. -/
theorem tendsto_mirrorProbFormula_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun N : ℕ ↦ mirrorProbFormula p N 1) Filter.atTop
      (nhds ((Real.sqrt p - p) / (1 - p))) := by
  have hs_nonneg : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have h1ps : 1 + Real.sqrt p ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hid :
      1 / 2 - (1 / 2) * ((1 - Real.sqrt p) / (1 + Real.sqrt p)) ^ 1 =
        (Real.sqrt p - p) / (1 - p) := by
    field_simp [h1ps, h1p]
    calc
      (1 + Real.sqrt p - (1 - Real.sqrt p)) * (1 - p) =
          2 * Real.sqrt p * (1 - Real.sqrt p ^ 2) := by
        rw [hsq]
        ring
      _ = (Real.sqrt p - Real.sqrt p ^ 2) * (2 * (1 + Real.sqrt p)) := by ring
      _ = (Real.sqrt p - p) * (2 * (1 + Real.sqrt p)) := by rw [hsq]
      _ = 2 * (1 + Real.sqrt p) * (Real.sqrt p - p) := by ring
  rw [← hid]
  exact tendsto_mirrorProbFormula_atTop hp0 hp1 1

/-- Large-`N` limit of the winning probability when starting at `x = 2`. -/
theorem tendsto_mirrorProbFormula_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun N : ℕ ↦ mirrorProbFormula p N 2) Filter.atTop
      (nhds ((2 * Real.sqrt p * (1 + p - 2 * Real.sqrt p)) / (1 - p) ^ 2)) := by
  have hs_nonneg : 0 ≤ Real.sqrt p := Real.sqrt_nonneg p
  have h1ps : 1 + Real.sqrt p ≠ 0 := by linarith
  have h1p : 1 - p ≠ 0 := by linarith
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hid :
      1 / 2 - (1 / 2) * ((1 - Real.sqrt p) / (1 + Real.sqrt p)) ^ 2 =
        (2 * Real.sqrt p * (1 + p - 2 * Real.sqrt p)) / (1 - p) ^ 2 := by
    field_simp [h1ps, h1p]
    calc
      ((1 + Real.sqrt p) ^ 2 - (1 - Real.sqrt p) ^ 2) * (1 - p) ^ 2 =
          4 * Real.sqrt p * (1 - Real.sqrt p ^ 2) ^ 2 := by
        rw [hsq]
        ring
      _ = 2 * Real.sqrt p * (1 + Real.sqrt p ^ 2 - 2 * Real.sqrt p) *
            (2 * (1 + Real.sqrt p) ^ 2) := by ring
      _ = 2 * Real.sqrt p * (1 + p - 2 * Real.sqrt p) * (2 * (1 + Real.sqrt p) ^ 2) := by
        rw [hsq]
      _ = 2 ^ 2 * Real.sqrt p * (1 + Real.sqrt p) ^ 2 * (1 + p - 2 * Real.sqrt p) := by ring
  rw [← hid]
  exact tendsto_mirrorProbFormula_atTop hp0 hp1 2

/-- Large-`N` limit of the winning probability when starting at `x = N - 2`. -/
theorem tendsto_mirrorProbFormula_sub_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Filter.Tendsto (fun N : ℕ ↦ mirrorProbFormula p N (N - 2)) Filter.atTop
      (nhds (((1 + p) * (1 + p - 2 * Real.sqrt p)) / (1 - p) ^ 2)) := by
  have hev : ∀ᶠ N in Filter.atTop,
      mirrorProbFormula p N (N - 2) = 1 - mirrorProbFormula p N 2 := by
    filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
    have hN : 0 < N := by omega
    have hsat := mirrorProbFormula_satisfies hN hp0 hp1
    have hsymm := mirror_prob_add_symm hp0.le hp1 hsat 2 hN2
    linarith
  rw [Filter.tendsto_congr' hev]
  have h1p : 1 - p ≠ 0 := by linarith
  have hsq : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp0.le
  have hid :
      1 - (2 * Real.sqrt p * (1 + p - 2 * Real.sqrt p)) / (1 - p) ^ 2 =
        ((1 + p) * (1 + p - 2 * Real.sqrt p)) / (1 - p) ^ 2 := by
    field_simp [h1p]
    calc
      (1 - p) ^ 2 - 2 * Real.sqrt p * (1 + p - 2 * Real.sqrt p) =
          (1 - Real.sqrt p ^ 2) ^ 2 -
            2 * Real.sqrt p * (1 + Real.sqrt p ^ 2 - 2 * Real.sqrt p) := by
        rw [hsq]
      _ = (1 + Real.sqrt p ^ 2) * (1 + Real.sqrt p ^ 2 - 2 * Real.sqrt p) := by ring
      _ = (1 + p) * (1 + p - 2 * Real.sqrt p) := by rw [hsq]
  rw [← hid]
  exact tendsto_const_nhds.sub (tendsto_mirrorProbFormula_two hp0 hp1)

/-! ### Expected duration in the symmetric mirror-step walk -/

/-- Boundary-value recurrence satisfied by the expected absorption time `g x` starting from `x`
in the symmetric mirror-step gambler's ruin walk on `{0, 1, ..., N}` with mirror-step probability
`p`. -/
def IsMirrorExpRecurrence (N : ℕ) (p : ℝ) (g : ℕ → ℝ) : Prop :=
  g 0 = 0 ∧ g N = 0 ∧
    ∀ x, 0 < x → x < N →
      g x = ((1 - p) / 2) * g (x - 1) + ((1 - p) / 2) * g (x + 1) + p * g (N - x) + 1

/-- Unfolding equation for `IsMirrorExpRecurrence`. -/
theorem isMirrorExpRecurrence_def (N : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    IsMirrorExpRecurrence N p g ↔
      g 0 = 0 ∧ g N = 0 ∧
        ∀ x, 0 < x → x < N →
          g x = ((1 - p) / 2) * g (x - 1) + ((1 - p) / 2) * g (x + 1) + p * g (N - x) + 1 :=
  Iff.rfl

/-- Characterization of `IsMirrorExpRecurrence` by its zero boundary conditions and inhomogeneous
interior step equation. -/
@[simp, grind =]
theorem isMirrorExpRecurrence_iff (N : ℕ) (p : ℝ) (g : ℕ → ℝ) :
    IsMirrorExpRecurrence N p g ↔
      g 0 = 0 ∧ g N = 0 ∧
        ∀ x, 0 < x → x < N →
          g x = ((1 - p) / 2) * g (x - 1) + ((1 - p) / 2) * g (x + 1) + p * g (N - x) + 1 :=
  Iff.rfl

/-- Uniqueness of solutions to the symmetric mirror-step expected-duration recurrence on
`{0, ..., N}` when `0 ≤ p < 1`. -/
theorem mirror_exp_unique {N : ℕ} {p : ℝ} {g₁ g₂ : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1)
    (hg₁ : IsMirrorExpRecurrence N p g₁) (hg₂ : IsMirrorExpRecurrence N p g₂) :
    ∀ x ≤ N, g₁ x = g₂ x := by
  have hsub : ∀ {u₁ u₂ : ℕ → ℝ}, IsMirrorExpRecurrence N p u₁ → IsMirrorExpRecurrence N p u₂ →
      ∀ x ≤ N, u₁ x - u₂ x ≤ 0 := by
    intro u₁ u₂ hu₁ hu₂
    refine three_term_hom_nonpos (a := (1 - p) / 2) (b := (1 - p) / 2) (c := p)
      (by linarith) (by linarith) hp0 (by linarith) ?_ ?_ ?_
    · rw [hu₁.1, hu₂.1, sub_self]
    · rw [hu₁.2.1, hu₂.2.1, sub_self]
    · intro x hx0 hxN
      rw [hu₁.2.2 x hx0 hxN, hu₂.2.2 x hx0 hxN]
      exact le_of_eq (by ring)
  intro x hx
  have h1 := hsub hg₁ hg₂ x hx
  have h2 := hsub hg₂ hg₁ x hx
  linarith

/-- Verification that `(1 - p)⁻¹ * x * (N - x)` satisfies the symmetric mirror-step expected
duration recurrence for `0 ≤ p < 1`. -/
theorem mirrorExpFormula_satisfies (N : ℕ) {p : ℝ} (hp1 : p < 1) :
    IsMirrorExpRecurrence N p (fun x ↦ (1 / (1 - p)) * (x : ℝ) * ((N : ℝ) - (x : ℝ))) := by
  have h1p : 1 - p ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · simp
  · simp
  · intro x hx0 hxN
    have hx1 : 1 ≤ x := hx0
    have hcast_sub1 : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by
      rw [Nat.cast_sub hx1, Nat.cast_one]
    have hcast_add1 : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := Nat.cast_add_one x
    have hcast_Nsub : ((N - x : ℕ) : ℝ) = (N : ℝ) - (x : ℝ) := Nat.cast_sub hxN.le
    dsimp only
    rw [hcast_sub1, hcast_add1, hcast_Nsub]
    field_simp [h1p]
    ring

/-- Closed-form solution `g x = (1 - p)⁻¹ * x * (N - x)` for the expected duration in the
symmetric mirror-step gambler's ruin problem when `0 ≤ p < 1`. -/
theorem mirror_exp_eq {N : ℕ} {p : ℝ} {g : ℕ → ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hg : IsMirrorExpRecurrence N p g) :
    ∀ x ≤ N, g x = (1 / (1 - p)) * (x : ℝ) * ((N : ℝ) - (x : ℝ)) :=
  mirror_exp_unique hp0 hp1 hg (mirrorExpFormula_satisfies N hp1)

/-- Classical gambler's ruin expected duration `x * (N - x)` recovered at `p = 0`. -/
theorem mirror_exp_zero_eq {N : ℕ} {g : ℕ → ℝ} (hg : IsMirrorExpRecurrence N 0 g) :
    ∀ x ≤ N, g x = (x : ℝ) * ((N : ℝ) - (x : ℝ)) := by
  intro x hx
  rw [mirror_exp_eq le_rfl zero_lt_one hg x hx]
  ring

/-! ### Appendix A verification examples (`GGR1dMirror.txt`) -/

/-- Exact winning probability values `[7/19, 9/19, 10/19, 12/19, 1]` for `N = 5` and
`p₁ = p₂ = p₃ = 1 / 3` (`ProbN2(5, [1/3, 1/3, 1/3])`). -/
theorem appendix_probN2_five_third {f : ℕ → ℝ} (hf : IsMirrorProbRecurrence 5 (1 / 3) f) :
    f 1 = 7 / 19 ∧ f 2 = 9 / 19 ∧ f 3 = 10 / 19 ∧ f 4 = 12 / 19 ∧ f 5 = 1 := by
  have hf0 : f 0 = 0 := hf.1
  have hf5 : f 5 = 1 := hf.2.1
  have hf1 := hf.2.2 1 (by omega) (by omega)
  have hf2 := hf.2.2 2 (by omega) (by omega)
  have hf3 := hf.2.2 3 (by omega) (by omega)
  have hf4 := hf.2.2 4 (by omega) (by omega)
  norm_num [hf0, hf5] at hf1 hf2 hf3 hf4
  refine ⟨?_, ?_, ?_, ?_, hf5⟩ <;> linarith

/-- Exact expected duration values `[6, 9, 9, 6, 0]` for `N = 5` and `p₁ = p₂ = p₃ = 1 / 3`
(`ExpN2(5, [1/3, 1/3, 1/3])`). -/
theorem appendix_expN2_five_third {g : ℕ → ℝ} (hg : IsMirrorExpRecurrence 5 (1 / 3) g) :
    g 1 = 6 ∧ g 2 = 9 ∧ g 3 = 9 ∧ g 4 = 6 ∧ g 5 = 0 := by
  have heq := mirror_exp_eq (by norm_num) (by norm_num) hg
  refine ⟨?_, ?_, ?_, ?_, hg.2.1⟩
  · rw [heq 1 (by omega)]
    norm_num
  · rw [heq 2 (by omega)]
    norm_num
  · rw [heq 3 (by omega)]
    norm_num
  · rw [heq 4 (by omega)]
    norm_num

end Papers.arxiv_2412_07667
