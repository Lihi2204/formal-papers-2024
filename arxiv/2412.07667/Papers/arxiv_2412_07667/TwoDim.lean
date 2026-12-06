module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucy Martinez, "A symbolic computational
   approach to the generalized gambler's ruin problem in one and two dimensions",
   arXiv:2412.07667v1, https://arxiv.org/abs/2412.07667, DOI:
   https://doi.org/10.1080/10236198.2025.2603390. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_07667.PGFShift

/-!
# Two-Dimensional Gambler's Ruin

Formalization of Section 1.3, Section 3 (Theorem 3.1 Kmet–Petkovšek formula, Example 5,
generating-function variance analysis), and Appendix A from Lucy Martinez, *A symbolic
computational approach to the generalized gambler's ruin problem in one and two dimensions*
(`arXiv:2412.07667v1`, *J. Difference Equ. Appl.*, 2025), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- `TwoDimStepProbs`, `uniformTwoDimProbs`, `IsTwoDimWeightedProbRec`, `twoDim_dirichlet_unique`,
  `twoDim_exit_prob_partition_of_unity`: directional probabilities, boundary exit recurrence,
  discrete maximum principle, and partition of unity.
- `IsTwoDimExpRec`, `IsTwoDimSymExpRec`, `IsTwoDimShiftedExpRec`, `twoDimExpRec_iff_shifted`,
  `twoDimExpPropagate`, `twoDimExp_iff_reduced_system`: direct/shifted expected-duration
  recurrences, column propagation, and `(N - 1) × (N - 1)` boundary reduction.
- `kmetPetkovsekFormula`, `kmetPetkovsekFormula_satisfies`, `twoDim_sym_exp_eq_kmetPetkovsek`:
  Theorem 3.1 Kmet–Petkovšek double-sum formula and uniqueness.
- `IsTwoDimSymPGFRec`, `twoDimSymExitAtProb`, `twoDimSymPGF`, `twoDimSymPGF_satisfies`,
  `twoDimSymPGF_unique`, `IsTwoDimSymShiftedPGFRec`, `twoDimSymShiftedPGF`,
  `twoDimSymShiftedPGF_satisfies`, `twoDimSymShiftedPGF_unique`,
  `shiftedTwoDimPGF_coeff_zero_eq_one`, `shiftedTwoDimPGF_coeff_one_rec`,
  `IsTwoDimSecondFactorialMomentRec`, `shiftedTwoDimPGF_coeff_two_rec`,
  `twoDimSymPGF_shifted_coeff_eq`, `twoDimSymPGF_subst_add_one`, `twoDimSymPGF_hasDerivAt_one`,
  `twoDimSymPGF_hasSecondDerivAt_one`, `twoDimVariance`: formal duration PGF, shifted PGF under
  `t ↦ z + 1`, derivative bridges, second factorial moment recurrence, and variance.
- `example32_propagate_equations`, `example32_sym_exp_three_by_three`,
  `appendixA_gr2dp_three_by_three`: Example 5 (`3 × 3`) and Appendix A (`GR2dP(3,3)`, `GR2dL(3,3)`).

## Formalization Notes

- Section 3.1/3.2: `f_D`/`D` and compass `p_W, p_N, p_E, p_S` align with `p_L, p_U, p_R, p_B`
  and `f(x, 0) = B`. Theorem 3.1 (Kmet–Petkovšek, Eq. 11) uses `(x, y)` for `(i, j)`.
- Section 3.4: `F(0, 0, t) = F(M, N, t) = 1` abbreviates `F = 1` on `x ∈ {0, M}` and
  `y ∈ {0, N}`. Appendix A `1 ≤ b ≤ M - 1` is a typo for `1 ≤ b ≤ N - 1`.
-/

public section

namespace Papers.arxiv_2412_07667

/-! ### 1. Directional Step Probabilities & Boundary Exit Recurrences -/

/-- Directional step probabilities `(pL, pU, pR, pB)` for a nearest-neighbor random walk on a
two-dimensional rectangular grid, nonnegative and summing to `1` with nonzero rightward
probability `pR ≠ 0`. -/
@[ext]
structure TwoDimStepProbs where
  /-- Probability of stepping left `(x, y) ↦ (x - 1, y)`. -/
  pL : ℝ
  /-- Probability of stepping up `(x, y) ↦ (x, y + 1)`. -/
  pU : ℝ
  /-- Probability of stepping right `(x, y) ↦ (x + 1, y)`. -/
  pR : ℝ
  /-- Probability of stepping down `(x, y) ↦ (x, y - 1)`. -/
  pB : ℝ
  /-- Nonnegativity of leftward probability. -/
  pL_nonneg : 0 ≤ pL
  /-- Nonnegativity of upward probability. -/
  pU_nonneg : 0 ≤ pU
  /-- Nonnegativity of rightward probability. -/
  pR_nonneg : 0 ≤ pR
  /-- Nonnegativity of downward probability. -/
  pB_nonneg : 0 ≤ pB
  /-- Total probability equals `1`. -/
  sum_eq_one : pL + pU + pR + pB = 1
  /-- Rightward probability is nonzero, enabling column-by-column forward propagation. -/
  pR_ne_zero : pR ≠ 0

/-- Symmetric two-dimensional step probabilities `(1/4, 1/4, 1/4, 1/4)`. -/
@[expose] noncomputable def uniformTwoDimProbs : TwoDimStepProbs where
  pL := 1 / 4; pU := 1 / 4; pR := 1 / 4; pB := 1 / 4
  pL_nonneg := by norm_num
  pU_nonneg := by norm_num
  pR_nonneg := by norm_num
  pB_nonneg := by norm_num
  sum_eq_one := by norm_num
  pR_ne_zero := by norm_num

/-- Boundary-weighted exit probability recurrence on an `M × N` rectangle with edge weights
`wL, wR, wU, wB` along `x = 0`, `x = M`, `y = N`, `y = 0`. -/
def IsTwoDimWeightedProbRec (P : TwoDimStepProbs) (M N : ℕ) (wL wR wU wB : ℝ)
    (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ y, 0 < y → y < N → f 0 y = wL ∧ f M y = wR) ∧
  (∀ x, 0 < x → x < M → f x N = wU ∧ f x 0 = wB) ∧
  ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
    f x y = P.pL * f (x - 1) y + P.pU * f x (y + 1) +
      P.pR * f (x + 1) y + P.pB * f x (y - 1)

/-- Definitional unfolding of `IsTwoDimWeightedProbRec`. -/
theorem isTwoDimWeightedProbRec_def (P : TwoDimStepProbs) (M N : ℕ) (wL wR wU wB : ℝ)
    (f : ℕ → ℕ → ℝ) :
    IsTwoDimWeightedProbRec P M N wL wR wU wB f ↔
      (∀ y, 0 < y → y < N → f 0 y = wL ∧ f M y = wR) ∧
      (∀ x, 0 < x → x < M → f x N = wU ∧ f x 0 = wB) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        f x y = P.pL * f (x - 1) y + P.pU * f x (y + 1) +
          P.pR * f (x + 1) y + P.pB * f x (y - 1) := by rfl

/-- Characterization of `IsTwoDimWeightedProbRec` by its edge values and interior recurrence. -/
theorem isTwoDimWeightedProbRec_iff (P : TwoDimStepProbs) (M N : ℕ) (wL wR wU wB : ℝ)
    (f : ℕ → ℕ → ℝ) :
    IsTwoDimWeightedProbRec P M N wL wR wU wB f ↔
      (∀ y, 0 < y → y < N → f 0 y = wL ∧ f M y = wR) ∧
      (∀ x, 0 < x → x < M → f x N = wU ∧ f x 0 = wB) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        f x y = P.pL * f (x - 1) y + P.pU * f x (y + 1) +
          P.pR * f (x + 1) y + P.pB * f x (y - 1) := by rfl

private lemma convex_comb_eq_max {pL pU pR pB a b c d m : ℝ}
    (hpL : 0 < pL) (hpU : 0 < pU) (hpR : 0 < pR) (hpB : 0 < pB)
    (hsum : pL + pU + pR + pB = 1) (ha : a ≤ m) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (heq : m = pL * a + pU * b + pR * c + pB * d) : a = m ∧ b = m ∧ c = m ∧ d = m := by
  have h1 : 0 ≤ pL * (m - a) := mul_nonneg hpL.le (sub_nonneg.mpr ha)
  have h2 : 0 ≤ pU * (m - b) := mul_nonneg hpU.le (sub_nonneg.mpr hb)
  have h3 : 0 ≤ pR * (m - c) := mul_nonneg hpR.le (sub_nonneg.mpr hc)
  have h4 : 0 ≤ pB * (m - d) := mul_nonneg hpB.le (sub_nonneg.mpr hd)
  have hzero : pL * (m - a) + pU * (m - b) + pR * (m - c) + pB * (m - d) = 0 := by
    calc pL * (m - a) + pU * (m - b) + pR * (m - c) + pB * (m - d)
        = (pL + pU + pR + pB) * m - (pL * a + pU * b + pR * c + pB * d) := by ring
      _ = 0 := by rw [hsum, one_mul, ← heq, sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : m - a = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hpL.ne'; linarith
  · have : m - b = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hpU.ne'; linarith
  · have : m - c = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hpR.ne'; linarith
  · have : m - d = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hpB.ne'; linarith

private lemma twoDim_harmonic_nonpos {P : TwoDimStepProbs} {M N : ℕ}
    (hpL : 0 < P.pL) (hpU : 0 < P.pU) (hpR : 0 < P.pR) (hpB : 0 < P.pB) {h : ℕ → ℕ → ℝ}
    (hLR : ∀ y, 0 < y → y < N → h 0 y = 0 ∧ h M y = 0)
    (hUB : ∀ x, 0 < x → x < M → h x N = 0 ∧ h x 0 = 0)
    (hrec : ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
      h x y = P.pL * h (x - 1) y + P.pU * h x (y + 1) + P.pR * h (x + 1) y + P.pB * h x (y - 1)) :
    ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N → h x y ≤ 0 := by
  let S := Finset.Ioo 0 M ×ˢ Finset.Ioo 0 N
  by_cases hS : S.Nonempty
  · obtain ⟨⟨x₀, y₀⟩, hp₀S, hp₀max⟩ := Finset.exists_max_image S (fun p => h p.1 p.2) hS
    have hx₀ : 0 < x₀ ∧ x₀ < M := Finset.mem_Ioo.mp (Finset.mem_product.mp hp₀S).1
    have hy₀ : 0 < y₀ ∧ y₀ < N := Finset.mem_Ioo.mp (Finset.mem_product.mp hp₀S).2
    set m := h x₀ y₀
    have hm_nonpos : m ≤ 0 := by
      by_contra hm_pos; push Not at hm_pos
      have h_le_m : ∀ x ≤ M, ∀ y ≤ N, ¬(x = 0 ∧ y = 0) → ¬(x = 0 ∧ y = N) →
          ¬(x = M ∧ y = 0) → ¬(x = M ∧ y = N) → h x y ≤ m := by
        intro x hxM y hyN h00 h0N hM0 hMN
        by_cases hx0 : x = 0
        · subst hx0; rw [(hLR y (Nat.pos_of_ne_zero fun hy => h00 ⟨rfl, hy⟩)
            (lt_of_le_of_ne hyN fun hy => h0N ⟨rfl, hy⟩)).1]; exact hm_pos.le
        · by_cases hxM' : x = M
          · subst hxM'; rw [(hLR y (Nat.pos_of_ne_zero fun hy => hM0 ⟨rfl, hy⟩)
              (lt_of_le_of_ne hyN fun hy => hMN ⟨rfl, hy⟩)).2]; exact hm_pos.le
          · have hx1 := Nat.pos_of_ne_zero hx0; have hx2 := lt_of_le_of_ne hxM hxM'
            by_cases hy0 : y = 0
            · subst hy0; rw [(hUB x hx1 hx2).2]; exact hm_pos.le
            · by_cases hyN' : y = N
              · subst hyN'; rw [(hUB x hx1 hx2).1]; exact hm_pos.le
              · exact hp₀max (x, y) (Finset.mem_product.mpr ⟨Finset.mem_Ioo.mpr ⟨hx1, hx2⟩,
                  Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hy0, lt_of_le_of_ne hyN hyN'⟩⟩)
      have hleft : ∀ k ≤ x₀, h (x₀ - k) y₀ = m := by
        intro k; induction k with
        | zero => intro _; exact Nat.sub_zero x₀ ▸ rfl
        | succ k ih =>
          intro hk
          have heq := (ih (by omega)).symm.trans
            (hrec (x₀ - k) (by omega) (by omega) y₀ hy₀.1 hy₀.2)
          have hres := (convex_comb_eq_max hpL hpU hpR hpB P.sum_eq_one
            (h_le_m (x₀ - k - 1) (by omega) y₀ (by omega)
              (by omega) (by omega) (by omega) (by omega))
            (h_le_m (x₀ - k) (by omega) (y₀ + 1) (by omega)
              (by omega) (by omega) (by omega) (by omega))
            (h_le_m (x₀ - k + 1) (by omega) y₀ (by omega)
              (by omega) (by omega) (by omega) (by omega))
            (h_le_m (x₀ - k) (by omega) (y₀ - 1) (by omega)
              (by omega) (by omega) (by omega) (by omega))
            heq).1
          simpa [Nat.sub_sub] using hres
      have h0 := hleft x₀ le_rfl
      rw [Nat.sub_self, (hLR y₀ hy₀.1 hy₀.2).1] at h0; linarith
    intro x hx1 hx2 y hy1 hy2
    exact le_trans (hp₀max (x, y) (Finset.mem_product.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hx1, hx2⟩, Finset.mem_Ioo.mpr ⟨hy1, hy2⟩⟩)) hm_nonpos
  · intro x hx1 hx2 y hy1 hy2
    exact False.elim (hS ⟨(x, y), Finset.mem_product.mpr
      ⟨Finset.mem_Ioo.mpr ⟨hx1, hx2⟩, Finset.mem_Ioo.mpr ⟨hy1, hy2⟩⟩⟩)

private lemma twoDim_harmonic_unique_of_eq_boundary {P : TwoDimStepProbs} {M N : ℕ}
    (hpL : 0 < P.pL) (hpU : 0 < P.pU) (hpR : 0 < P.pR) (hpB : 0 < P.pB) {f₁ f₂ : ℕ → ℕ → ℝ}
    (hLR : ∀ y, 0 < y → y < N → f₁ 0 y = f₂ 0 y ∧ f₁ M y = f₂ M y)
    (hUB : ∀ x, 0 < x → x < M → f₁ x N = f₂ x N ∧ f₁ x 0 = f₂ x 0)
    (hrec : ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
      f₁ x y - f₂ x y =
        P.pL * (f₁ (x - 1) y - f₂ (x - 1) y) + P.pU * (f₁ x (y + 1) - f₂ x (y + 1)) +
        P.pR * (f₁ (x + 1) y - f₂ (x + 1) y) + P.pB * (f₁ x (y - 1) - f₂ x (y - 1))) :
    ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N → f₁ x y = f₂ x y := by
  have hpos := twoDim_harmonic_nonpos hpL hpU hpR hpB (h := fun x y => f₁ x y - f₂ x y)
    (fun y hy1 hy2 => ⟨sub_eq_zero.mpr (hLR y hy1 hy2).1, sub_eq_zero.mpr (hLR y hy1 hy2).2⟩)
    (fun x hx1 hx2 => ⟨sub_eq_zero.mpr (hUB x hx1 hx2).1, sub_eq_zero.mpr (hUB x hx1 hx2).2⟩) hrec
  have hneg := twoDim_harmonic_nonpos hpL hpU hpR hpB (h := fun x y => f₂ x y - f₁ x y)
    (fun y hy1 hy2 =>
      ⟨sub_eq_zero.mpr (hLR y hy1 hy2).1.symm, sub_eq_zero.mpr (hLR y hy1 hy2).2.symm⟩)
    (fun x hx1 hx2 =>
      ⟨sub_eq_zero.mpr (hUB x hx1 hx2).1.symm, sub_eq_zero.mpr (hUB x hx1 hx2).2.symm⟩)
    (fun x hx1 hx2 y hy1 hy2 => by have := hrec x hx1 hx2 y hy1 hy2; linarith)
  intro x hx1 hx2 y hy1 hy2; linarith [hpos x hx1 hx2 y hy1 hy2, hneg x hx1 hx2 y hy1 hy2]

/-- Discrete Dirichlet uniqueness on `{0, …, M} × {0, …, N}`: two solutions to
`IsTwoDimWeightedProbRec` with strictly positive step probabilities agree on `0 < x < M`,
`0 < y < N`. -/
theorem twoDim_dirichlet_unique {P : TwoDimStepProbs} {M N : ℕ}
    (hpL : 0 < P.pL) (hpU : 0 < P.pU) (hpR : 0 < P.pR) (hpB : 0 < P.pB)
    {wL wR wU wB : ℝ} {f₁ f₂ : ℕ → ℕ → ℝ}
    (hf₁ : IsTwoDimWeightedProbRec P M N wL wR wU wB f₁)
    (hf₂ : IsTwoDimWeightedProbRec P M N wL wR wU wB f₂) :
    ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N → f₁ x y = f₂ x y := by
  refine twoDim_harmonic_unique_of_eq_boundary hpL hpU hpR hpB
    (fun y hy1 hy2 => ⟨(hf₁.1 y hy1 hy2).1.trans (hf₂.1 y hy1 hy2).1.symm,
      (hf₁.1 y hy1 hy2).2.trans (hf₂.1 y hy1 hy2).2.symm⟩)
    (fun x hx1 hx2 => ⟨(hf₁.2.1 x hx1 hx2).1.trans (hf₂.2.1 x hx1 hx2).1.symm,
      (hf₁.2.1 x hx1 hx2).2.trans (hf₂.2.1 x hx1 hx2).2.symm⟩) ?_
  intro x hx1 hx2 y hy1 hy2
  rw [hf₁.2.2 x hx1 hx2 y hy1 hy2, hf₂.2.2 x hx1 hx2 y hy1 hy2]; ring

/-- Partition of unity for the four boundary exit probabilities: `fL + fR + fU + fB = 1` on
`0 < x < M`, `0 < y < N`. -/
theorem twoDim_exit_prob_partition_of_unity {P : TwoDimStepProbs} {M N : ℕ}
    (hpL : 0 < P.pL) (hpU : 0 < P.pU) (hpR : 0 < P.pR) (hpB : 0 < P.pB)
    {fL fR fU fB : ℕ → ℕ → ℝ}
    (hfL : IsTwoDimWeightedProbRec P M N 1 0 0 0 fL)
    (hfR : IsTwoDimWeightedProbRec P M N 0 1 0 0 fR)
    (hfU : IsTwoDimWeightedProbRec P M N 0 0 1 0 fU)
    (hfB : IsTwoDimWeightedProbRec P M N 0 0 0 1 fB) :
    ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N → fL x y + fR x y + fU x y + fB x y = 1 := by
  have hsum : IsTwoDimWeightedProbRec P M N 1 1 1 1
      (fun x y => fL x y + fR x y + fU x y + fB x y) := by
    refine ⟨fun y hy1 hy2 => ?_, fun x hx1 hx2 => ?_, fun x hx1 hx2 y hy1 hy2 => ?_⟩
    · simp [(hfL.1 y hy1 hy2).1, (hfR.1 y hy1 hy2).1, (hfU.1 y hy1 hy2).1, (hfB.1 y hy1 hy2).1,
        (hfL.1 y hy1 hy2).2, (hfR.1 y hy1 hy2).2, (hfU.1 y hy1 hy2).2, (hfB.1 y hy1 hy2).2]
    · simp [(hfL.2.1 x hx1 hx2).1, (hfR.2.1 x hx1 hx2).1, (hfU.2.1 x hx1 hx2).1,
        (hfB.2.1 x hx1 hx2).1, (hfL.2.1 x hx1 hx2).2, (hfR.2.1 x hx1 hx2).2,
        (hfU.2.1 x hx1 hx2).2, (hfB.2.1 x hx1 hx2).2]
    · dsimp only; rw [hfL.2.2 x hx1 hx2 y hy1 hy2, hfR.2.2 x hx1 hx2 y hy1 hy2,
        hfU.2.2 x hx1 hx2 y hy1 hy2, hfB.2.2 x hx1 hx2 y hy1 hy2]; ring
  exact twoDim_dirichlet_unique hpL hpU hpR hpB hsum
    ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ _ _ _ => by have := P.sum_eq_one; linarith⟩

/-! ### 2. Expected Duration & Symbolic Column Reduction -/

/-- Direct recurrence and zero boundary conditions for the 2D expected duration `g(x, y)`. -/
def IsTwoDimExpRec (P : TwoDimStepProbs) (M N : ℕ) (g : ℕ → ℕ → ℝ) : Prop :=
  (∀ y ≤ N, g 0 y = 0 ∧ g M y = 0) ∧ (∀ x ≤ M, g x 0 = 0 ∧ g x N = 0) ∧
  ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
    g x y = P.pL * g (x - 1) y + P.pU * g x (y + 1) +
      P.pR * g (x + 1) y + P.pB * g x (y - 1) + 1

/-- Definitional unfolding of `IsTwoDimExpRec`. -/
theorem isTwoDimExpRec_def (P : TwoDimStepProbs) (M N : ℕ) (g : ℕ → ℕ → ℝ) :
    IsTwoDimExpRec P M N g ↔
      (∀ y ≤ N, g 0 y = 0 ∧ g M y = 0) ∧ (∀ x ≤ M, g x 0 = 0 ∧ g x N = 0) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        g x y = P.pL * g (x - 1) y + P.pU * g x (y + 1) +
          P.pR * g (x + 1) y + P.pB * g x (y - 1) + 1 := by rfl

/-- Characterization of `IsTwoDimExpRec` by its zero boundary edges and interior recurrence. -/
theorem isTwoDimExpRec_iff (P : TwoDimStepProbs) (M N : ℕ) (g : ℕ → ℕ → ℝ) :
    IsTwoDimExpRec P M N g ↔
      (∀ y ≤ N, g 0 y = 0 ∧ g M y = 0) ∧ (∀ x ≤ M, g x 0 = 0 ∧ g x N = 0) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        g x y = P.pL * g (x - 1) y + P.pU * g x (y + 1) +
          P.pR * g (x + 1) y + P.pB * g x (y - 1) + 1 := by rfl

/-- Expected duration recurrence for the symmetric walk `pL = pU = pR = pB = 1/4`. -/
abbrev IsTwoDimSymExpRec (M N : ℕ) (g : ℕ → ℕ → ℝ) : Prop :=
  IsTwoDimExpRec uniformTwoDimProbs M N g

/-- Column-shifted recurrence (`x ↦ x - 1`) expressing column `x` (`2 ≤ x ≤ M`) via columns
`x - 1` and `x - 2`. -/
def IsTwoDimShiftedExpRec (P : TwoDimStepProbs) (M N : ℕ) (g : ℕ → ℕ → ℝ) : Prop :=
  (∀ y ≤ N, g 0 y = 0 ∧ g M y = 0) ∧ (∀ x ≤ M, g x 0 = 0 ∧ g x N = 0) ∧
  ∀ x, 2 ≤ x → x ≤ M → ∀ y, 0 < y → y < N →
    g x y = (1 / P.pR) * g (x - 1) y - (P.pU / P.pR) * g (x - 1) (y + 1) -
      (P.pB / P.pR) * g (x - 1) (y - 1) - (P.pL / P.pR) * g (x - 2) y - (1 / P.pR)

/-- Definitional unfolding of `IsTwoDimShiftedExpRec`. -/
theorem isTwoDimShiftedExpRec_def (P : TwoDimStepProbs) (M N : ℕ) (g : ℕ → ℕ → ℝ) :
    IsTwoDimShiftedExpRec P M N g ↔
      (∀ y ≤ N, g 0 y = 0 ∧ g M y = 0) ∧ (∀ x ≤ M, g x 0 = 0 ∧ g x N = 0) ∧
      ∀ x, 2 ≤ x → x ≤ M → ∀ y, 0 < y → y < N →
        g x y = (1 / P.pR) * g (x - 1) y - (P.pU / P.pR) * g (x - 1) (y + 1) -
          (P.pB / P.pR) * g (x - 1) (y - 1) - (P.pL / P.pR) * g (x - 2) y - (1 / P.pR) := by rfl

/-- Characterization of `IsTwoDimShiftedExpRec` by its boundary and shifted recurrence. -/
theorem isTwoDimShiftedExpRec_iff (P : TwoDimStepProbs) (M N : ℕ) (g : ℕ → ℕ → ℝ) :
    IsTwoDimShiftedExpRec P M N g ↔
      (∀ y ≤ N, g 0 y = 0 ∧ g M y = 0) ∧ (∀ x ≤ M, g x 0 = 0 ∧ g x N = 0) ∧
      ∀ x, 2 ≤ x → x ≤ M → ∀ y, 0 < y → y < N →
        g x y = (1 / P.pR) * g (x - 1) y - (P.pU / P.pR) * g (x - 1) (y + 1) -
          (P.pB / P.pR) * g (x - 1) (y - 1) - (P.pL / P.pR) * g (x - 2) y - (1 / P.pR) := by rfl

/-- Equivalence between `IsTwoDimExpRec` and `IsTwoDimShiftedExpRec`. -/
theorem twoDimExpRec_iff_shifted (P : TwoDimStepProbs) (M N : ℕ) (g : ℕ → ℕ → ℝ) :
    IsTwoDimExpRec P M N g ↔ IsTwoDimShiftedExpRec P M N g := by
  have hpR := P.pR_ne_zero
  constructor
  · rintro ⟨hLR, hUB, hrec⟩
    refine ⟨hLR, hUB, fun x hx2 hxM y hy1 hy2 => ?_⟩
    have h1 := hrec (x - 1) (by omega) (by omega) y hy1 hy2
    have hsub1 : x - 1 - 1 = x - 2 := by omega
    have hadd1 : x - 1 + 1 = x := by omega
    rw [hsub1, hadd1] at h1; field_simp; linarith
  · rintro ⟨hLR, hUB, hshift⟩
    refine ⟨hLR, hUB, fun x hx1 hxM y hy1 hy2 => ?_⟩
    have h1 := hshift (x + 1) (by omega) (by omega) y hy1 hy2
    have hsub1 : x + 1 - 1 = x := by omega
    have hsub2 : x + 1 - 2 = x - 1 := by omega
    rw [hsub1, hsub2] at h1
    have h2 : P.pR * g (x + 1) y = P.pR * ((1 / P.pR) * g x y - (P.pU / P.pR) * g x (y + 1) -
        (P.pB / P.pR) * g x (y - 1) - (P.pL / P.pR) * g (x - 1) y - (1 / P.pR)) := by rw [h1]
    have h3 : P.pR * g (x + 1) y =
        g x y - P.pU * g x (y + 1) - P.pB * g x (y - 1) - P.pL * g (x - 1) y - 1 := by
      calc P.pR * g (x + 1) y
          = (P.pR * (1 / P.pR)) * g x y - (P.pR * (P.pU / P.pR)) * g x (y + 1) -
              (P.pR * (P.pB / P.pR)) * g x (y - 1) - (P.pR * (P.pL / P.pR)) * g (x - 1) y -
              P.pR * (1 / P.pR) := by rw [h2]; ring
        _ = g x y - P.pU * g x (y + 1) - P.pB * g x (y - 1) - P.pL * g (x - 1) y - 1 := by
              field_simp
    linarith

/-- Symmetric specialization of the column-shifted expected-duration recurrence. -/
theorem twoDimSymShiftedExpRec_apply {M N : ℕ} {g : ℕ → ℕ → ℝ}
    (hg : IsTwoDimSymExpRec M N g) {x y : ℕ} (hx2 : 2 ≤ x) (hxM : x ≤ M)
    (hy1 : 0 < y) (hy2 : y < N) :
    g x y = 4 * g (x - 1) y - g (x - 1) (y - 1) - g (x - 1) (y + 1) - g (x - 2) y - 4 := by
  have h := ((twoDimExpRec_iff_shifted uniformTwoDimProbs M N g).mp hg).2.2 x hx2 hxM y hy1 hy2
  simp only [uniformTwoDimProbs] at h; linarith

/-- Explicit symbolic column propagation parameterized by `d : Fin (N - 1) → ℝ`
(`d j = g 1 (j + 1)`). -/
@[expose] noncomputable def twoDimExpPropagate (P : TwoDimStepProbs) (N : ℕ) (d : Fin (N - 1) → ℝ) :
    ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, y => if h : 0 < y ∧ y < N then d ⟨y - 1, by omega⟩ else 0
  | x + 2, y =>
      if 0 < y ∧ y < N then
        (1 / P.pR) * twoDimExpPropagate P N d (x + 1) y -
          (P.pU / P.pR) * twoDimExpPropagate P N d (x + 1) (y + 1) -
          (P.pB / P.pR) * twoDimExpPropagate P N d (x + 1) (y - 1) -
          (P.pL / P.pR) * twoDimExpPropagate P N d x y - (1 / P.pR)
      else 0

@[simp]
theorem twoDimExpPropagate_zero (P : TwoDimStepProbs) (N : ℕ) (d : Fin (N - 1) → ℝ) (y : ℕ) :
    twoDimExpPropagate P N d 0 y = 0 := rfl

@[simp]
theorem twoDimExpPropagate_one_of_mem (P : TwoDimStepProbs) (N : ℕ) (d : Fin (N - 1) → ℝ)
    {y : ℕ} (hy1 : 0 < y) (hy2 : y < N) :
    twoDimExpPropagate P N d 1 y = d ⟨y - 1, by omega⟩ := by
  rw [twoDimExpPropagate.eq_2 P N d y]; simp [hy1, hy2]

@[simp]
theorem twoDimExpPropagate_succ_succ_of_mem (P : TwoDimStepProbs) (N : ℕ) (d : Fin (N - 1) → ℝ)
    (x : ℕ) {y : ℕ} (hy1 : 0 < y) (hy2 : y < N) :
    twoDimExpPropagate P N d (x + 2) y =
      (1 / P.pR) * twoDimExpPropagate P N d (x + 1) y -
        (P.pU / P.pR) * twoDimExpPropagate P N d (x + 1) (y + 1) -
        (P.pB / P.pR) * twoDimExpPropagate P N d (x + 1) (y - 1) -
        (P.pL / P.pR) * twoDimExpPropagate P N d x y - (1 / P.pR) := by
  rw [twoDimExpPropagate.eq_3 P N d y x]; simp [hy1, hy2]

private lemma twoDimExpPropagate_y_zero (P : TwoDimStepProbs) (N : ℕ) (d : Fin (N - 1) → ℝ)
    (x : ℕ) : twoDimExpPropagate P N d x 0 = 0 := by
  cases x with | zero => rfl | succ x => cases x <;> simp [twoDimExpPropagate]

private lemma twoDimExpPropagate_y_top (P : TwoDimStepProbs) (N : ℕ) (d : Fin (N - 1) → ℝ)
    (x : ℕ) : twoDimExpPropagate P N d x N = 0 := by
  cases x with | zero => rfl | succ x => cases x <;> simp [twoDimExpPropagate]

/-- Main 2D symbolic reduction theorem: `g` satisfies `IsTwoDimExpRec P M N g` (`1 ≤ M, N`) iff `g`
agrees with `twoDimExpPropagate P N d` (`d j = g 1 (j + 1)`) and `d` solves the `(N - 1) × (N - 1)`
right-boundary system `twoDimExpPropagate P N d M (j + 1) = 0`. -/
theorem twoDimExp_iff_reduced_system (P : TwoDimStepProbs) {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (g : ℕ → ℕ → ℝ) :
    IsTwoDimExpRec P M N g ↔
      (∀ x ≤ M, ∀ y ≤ N, g x y = twoDimExpPropagate P N (fun j => g 1 (j.1 + 1)) x y) ∧
      (∀ j : Fin (N - 1),
        twoDimExpPropagate P N (fun j => g 1 (j.1 + 1)) M (j.1 + 1) = 0) := by
  let d : Fin (N - 1) → ℝ := fun j => g 1 (j.1 + 1)
  rw [twoDimExpRec_iff_shifted]
  constructor
  · rintro ⟨hLR, hUB, hshift⟩
    have hagree : ∀ x ≤ M, ∀ y ≤ N, g x y = twoDimExpPropagate P N d x y := by
      intro x; induction x using Nat.strong_induction_on with
      | ind x ih =>
        intro hxM y hyN
        rcases x with _ | _ | k
        · rw [(hLR y hyN).1, twoDimExpPropagate_zero]
        · by_cases hy0 : y = 0
          · subst hy0; rw [(hUB 1 hM).1, twoDimExpPropagate_y_zero]
          · by_cases hyN' : y = N
            · rw [hyN', (hUB 1 hM).2, twoDimExpPropagate_y_top]
            · rw [twoDimExpPropagate_one_of_mem P N d (by omega) (by omega)]
              dsimp [d]; rw [show y - 1 + 1 = y by omega]
        · by_cases hy0 : y = 0
          · subst hy0; rw [(hUB (k + 2) hxM).1, twoDimExpPropagate_y_zero]
          · by_cases hyN' : y = N
            · rw [hyN', (hUB (k + 2) hxM).2, twoDimExpPropagate_y_top]
            · rw [hshift (k + 2) (by omega) hxM y (by omega) (by omega),
                twoDimExpPropagate_succ_succ_of_mem P N d k (by omega) (by omega),
                show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
                ih (k + 1) (by omega) (by omega) y hyN,
                ih (k + 1) (by omega) (by omega) (y + 1) (by omega),
                ih (k + 1) (by omega) (by omega) (y - 1) (by omega),
                ih k (by omega) (by omega) y hyN]
    exact ⟨hagree, fun j => by
      have hj : j.1 + 1 ≤ N := by omega
      rw [← hagree M le_rfl (j.1 + 1) hj, (hLR (j.1 + 1) hj).2]⟩
  · rintro ⟨hagree, hright⟩
    refine ⟨fun y hyN => ⟨by rw [hagree 0 (Nat.zero_le M) y hyN, twoDimExpPropagate_zero], ?_⟩,
      fun x hxM => ⟨by rw [hagree x hxM 0 (Nat.zero_le N), twoDimExpPropagate_y_zero],
        by rw [hagree x hxM N le_rfl, twoDimExpPropagate_y_top]⟩, ?_⟩
    · rw [hagree M le_rfl y hyN]
      by_cases hy0 : y = 0
      · subst hy0; exact twoDimExpPropagate_y_zero P N d M
      · by_cases hyN' : y = N
        · rw [hyN']; exact twoDimExpPropagate_y_top P N d M
        · simpa [show y - 1 + 1 = y by omega] using hright ⟨y - 1, by omega⟩
    · intro x hx2 hxM y hy1 hy2
      obtain ⟨k, rfl⟩ : ∃ k, x = k + 2 := ⟨x - 2, by omega⟩
      rw [show k + 2 - 1 = k + 1 by omega, show k + 2 - 2 = k by omega,
        hagree (k + 2) hxM y hy2.le, hagree (k + 1) (by omega) y hy2.le,
        hagree (k + 1) (by omega) (y + 1) (by omega), hagree (k + 1) (by omega) (y - 1) (by omega),
        hagree k (by omega) y hy2.le, twoDimExpPropagate_succ_succ_of_mem P N d k hy1 hy2]

/-! ### 3. Theorem 3.1: Kmet–Petkovšek Double-Sum Formula -/

private noncomputable def kmetMode (M z m : ℕ) : ℝ :=
  Real.sin ((z * m : ℝ) * Real.pi / M) *
    (Real.cos (m * Real.pi / (2 * M)) / Real.sin (m * Real.pi / (2 * M)))

/-- Kmet–Petkovšek closed-form double sum for the symmetric 2D gambler's ruin expected duration on
an `M × M` square grid starting at `(x, y)` (Eq. (11)). -/
@[expose] noncomputable def kmetPetkovsekFormula (M x y : ℕ) : ℝ :=
  (4 / (M : ℝ) ^ 2) *
    ∑ k ∈ Finset.Icc 1 (M - 1) with Odd k,
      (Real.sin ((y * k : ℝ) * Real.pi / M) *
          (Real.cos (k * Real.pi / (2 * M)) / Real.sin (k * Real.pi / (2 * M))) *
        ∑ l ∈ Finset.Icc 1 (M - 1) with Odd l,
          (Real.sin ((x * l : ℝ) * Real.pi / M) *
              (Real.cos (l * Real.pi / (2 * M)) / Real.sin (l * Real.pi / (2 * M)))) /
            (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2))

/-- Definitional unfolding of `kmetPetkovsekFormula`. -/
theorem kmetPetkovsekFormula_def (M x y : ℕ) :
    kmetPetkovsekFormula M x y =
      (4 / (M : ℝ) ^ 2) *
        ∑ k ∈ Finset.Icc 1 (M - 1) with Odd k,
          (Real.sin ((y * k : ℝ) * Real.pi / M) *
              (Real.cos (k * Real.pi / (2 * M)) / Real.sin (k * Real.pi / (2 * M))) *
            ∑ l ∈ Finset.Icc 1 (M - 1) with Odd l,
              (Real.sin ((x * l : ℝ) * Real.pi / M) *
                  (Real.cos (l * Real.pi / (2 * M)) / Real.sin (l * Real.pi / (2 * M)))) /
                (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2)) :=
  rfl

private lemma sin_half_step_pos {M k : ℕ} (hM : 0 < M) (hk1 : 1 ≤ k) (hk2 : k ≤ M - 1) :
    0 < Real.sin ((k : ℝ) * Real.pi / (2 * M)) := by
  apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
  have hkM : (k : ℝ) < (M : ℝ) := Nat.cast_lt.mpr (by omega)
  have hM' : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]

private lemma sin_discrete_laplacian_1d {x : ℕ} (hx : 1 ≤ x) (θ : ℝ) :
    Real.sin (((x - 1 : ℕ) : ℝ) * θ) + Real.sin (((x + 1 : ℕ) : ℝ) * θ) -
      2 * Real.sin ((x : ℝ) * θ) = -4 * Real.sin (θ / 2) ^ 2 * Real.sin ((x : ℝ) * θ) := by
  have hx' : ((x - 1 : ℕ) : ℝ) = (x : ℝ) - 1 := by simpa using Nat.cast_sub hx
  have hxp : ((x + 1 : ℕ) : ℝ) = (x : ℝ) + 1 := Nat.cast_add_one x
  have hsub : ((x : ℝ) - 1) * θ = (x : ℝ) * θ - θ := by ring
  have hadd : ((x : ℝ) + 1) * θ = (x : ℝ) * θ + θ := by ring
  rw [hx', hxp, hsub, hadd, Real.sin_sub, Real.sin_add]
  have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    have := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at this; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  rw [hcos]; ring

private lemma kmetMode_laplacian {M z m : ℕ} (_hM : 0 < M) (hz : 1 ≤ z) :
    kmetMode M (z - 1) m + kmetMode M (z + 1) m - 2 * kmetMode M z m =
      -4 * Real.sin ((m : ℝ) * Real.pi / (2 * M)) ^ 2 * kmetMode M z m := by
  dsimp [kmetMode]
  set c : ℝ := Real.cos (m * Real.pi / (2 * M)) / Real.sin (m * Real.pi / (2 * M))
  have h := sin_discrete_laplacian_1d hz ((m : ℝ) * Real.pi / M)
  have h1 : ((z - 1 : ℕ) * m : ℝ) * Real.pi / M =
      ((z - 1 : ℕ) : ℝ) * ((m : ℝ) * Real.pi / M) := by ring
  have h2 : ((z + 1 : ℕ) * m : ℝ) * Real.pi / M =
      ((z + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.pi / M) := by ring
  have h3 : (z * m : ℝ) * Real.pi / M = (z : ℝ) * ((m : ℝ) * Real.pi / M) := by ring
  have h4 : ((m : ℝ) * Real.pi / M) / 2 = (m : ℝ) * Real.pi / (2 * M) := by ring
  calc Real.sin (((z - 1 : ℕ) * m : ℝ) * Real.pi / M) * c +
        Real.sin (((z + 1 : ℕ) * m : ℝ) * Real.pi / M) * c -
        2 * (Real.sin ((z * m : ℝ) * Real.pi / M) * c)
      = (Real.sin (((z - 1 : ℕ) : ℝ) * ((m : ℝ) * Real.pi / M)) +
          Real.sin (((z + 1 : ℕ) : ℝ) * ((m : ℝ) * Real.pi / M)) -
          2 * Real.sin ((z : ℝ) * ((m : ℝ) * Real.pi / M))) * c := by rw [h1, h2, h3]; ring
    _ = -4 * Real.sin ((m : ℝ) * Real.pi / (2 * M)) ^ 2 *
          (Real.sin ((z * m : ℝ) * Real.pi / M) * c) := by rw [h, h4, ← h3]; ring

private lemma sum_sin_Icc_eq {M l : ℕ} (hM : 0 < M) (hl1 : 1 ≤ l) (hl2 : l ≤ M - 1) :
    ∑ m ∈ Finset.Icc 1 (M - 1), Real.sin ((m * l : ℝ) * Real.pi / M) =
      if Odd l then Real.cos (l * Real.pi / (2 * M)) / Real.sin (l * Real.pi / (2 * M)) else 0 := by
  have hsin_pos := sin_half_step_pos hM hl1 hl2
  have hsin_ne : Real.sin ((l : ℝ) * Real.pi / (2 * M)) ≠ 0 := hsin_pos.ne'
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  set α : ℝ := (l : ℝ) * Real.pi / (2 * M)
  have hterm : ∀ m : ℕ, 2 * Real.sin α * Real.sin ((m * l : ℝ) * Real.pi / M) =
      Real.cos ((2 * (m : ℝ) - 1) * α) - Real.cos ((2 * (m : ℝ) + 1) * α) := by
    intro m
    have ha : (2 * (m : ℝ) - 1) * α = (m * l : ℝ) * Real.pi / M - α := by dsimp [α]; field_simp
    have hb : (2 * (m : ℝ) + 1) * α = (m * l : ℝ) * Real.pi / M + α := by dsimp [α]; field_simp
    rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
  have htelescope : ∀ n : ℕ,
      2 * Real.sin α * ∑ m ∈ Finset.Icc 1 n, Real.sin ((m * l : ℝ) * Real.pi / M) =
        Real.cos α - Real.cos ((2 * (n : ℝ) + 1) * α) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have harg1 : (2 * ((n + 1 : ℕ) : ℝ) - 1) * α = (2 * (n : ℝ) + 1) * α := by push_cast; ring
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih, hterm (n + 1), harg1]; ring
  have htop : (2 * ((M - 1 : ℕ) : ℝ) + 1) * α = (l : ℝ) * Real.pi - α := by
    have hM1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub hM
    rw [hM1]; dsimp [α]
    calc (2 * ((M : ℝ) - 1) + 1) * ((l : ℝ) * Real.pi / (2 * M))
        = (2 * (M : ℝ) - 1) * ((l : ℝ) * Real.pi) / (2 * M) := by ring
      _ = (l : ℝ) * Real.pi - (l : ℝ) * Real.pi / (2 * M) := by field_simp
  have htot := htelescope (M - 1); rw [htop] at htot
  rcases Nat.even_or_odd l with heven | hodd
  · rw [ite_eq_right_iff.mpr fun h => absurd h (Nat.not_odd_iff_even.mpr heven)]
    obtain ⟨k, rfl⟩ := heven
    have hcos_eq : Real.cos (((k + k : ℕ) : ℝ) * Real.pi - α) = Real.cos α := by
      have harg : ((k + k : ℕ) : ℝ) * Real.pi - α = (-α) + (k : ℝ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]
    rw [hcos_eq, sub_self] at htot
    exact (mul_eq_zero.mp htot).resolve_left (by positivity)
  · rw [ite_eq_left_iff.mpr fun h => absurd hodd h]
    have hcos_eq : Real.cos ((l : ℝ) * Real.pi - α) = -Real.cos α := by
      obtain ⟨k, rfl⟩ := hodd
      have harg : ((2 * k + 1 : ℕ) : ℝ) * Real.pi - α =
          (Real.pi - α) + (k : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi_sub]
    rw [hcos_eq] at htot; rw [eq_div_iff hsin_ne]
    calc (∑ m ∈ Finset.Icc 1 (M - 1), Real.sin ((m * l : ℝ) * Real.pi / M)) * Real.sin α
        = (2 * Real.sin α * ∑ m ∈ Finset.Icc 1 (M - 1),
            Real.sin ((m * l : ℝ) * Real.pi / M)) / 2 := by ring
      _ = (Real.cos α - -Real.cos α) / 2 := by rw [htot]
      _ = Real.cos α := by ring

private lemma exp_I_mul_pi_div_ne_one {M : ℕ} (hM : 0 < M) {d : ℤ} (hd0 : d ≠ 0)
    (hdlo : -(2 * (M : ℤ)) < d) (hdhi : d < 2 * (M : ℤ)) :
    Complex.exp (Complex.I * (d : ℂ) * Real.pi / M) ≠ 1 := by
  intro h
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  set θ : ℝ := (d : ℝ) * Real.pi / M
  have hθ : Complex.I * (d : ℂ) * Real.pi / M = (θ : ℂ) * Complex.I := by
    dsimp [θ]; push_cast; ring
  rw [hθ] at h
  have hcos : Real.cos θ = 1 := by simpa [Complex.exp_ofReal_mul_I_re] using congr_arg Complex.re h
  have hsin_zero : Real.sin θ = 0 :=
    sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq θ])
  have hpos_case : ∀ k : ℤ, 0 < k → k < 2 * (M : ℤ) →
      Real.cos ((k : ℝ) * Real.pi / M) = 1 → Real.sin ((k : ℝ) * Real.pi / M) = 0 → False := by
    intro k hk1 hk2 hc hs
    have hk_real : (0 : ℝ) < k := Int.cast_pos.mpr hk1
    have hM_real : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    rcases lt_trichotomy k (M : ℤ) with hlt | rfl | hgt
    · have hkM : (k : ℝ) < M := by exact_mod_cast hlt
      have hlt_pi : (k : ℝ) * Real.pi / M < Real.pi := by
        rw [div_lt_iff₀ hM_real]; linarith [mul_lt_mul_of_pos_right hkM Real.pi_pos]
      linarith [Real.sin_pos_of_pos_of_lt_pi (by positivity) hlt_pi]
    · have harg : ((M : ℤ) : ℝ) * Real.pi / M = Real.pi := by push_cast; field_simp
      rw [harg, Real.cos_pi] at hc; linarith
    · have hkM1 : (M : ℝ) < k := by exact_mod_cast hgt
      have hkM2 : (k : ℝ) < 2 * M := by exact_mod_cast hk2
      have harg : 2 * Real.pi - (k : ℝ) * Real.pi / M = (2 * M - (k : ℝ)) * Real.pi / M := by
        field_simp
      have hlt_pi : (2 * M - (k : ℝ)) * Real.pi / M < Real.pi := by
        rw [div_lt_iff₀ hM_real]
        have hsub : 2 * (M : ℝ) - (k : ℝ) < M := by linarith
        linarith [mul_lt_mul_of_pos_right hsub Real.pi_pos]
      have hpos := Real.sin_pos_of_pos_of_lt_pi
        (div_pos (mul_pos (by linarith) Real.pi_pos) hM_real) hlt_pi
      rw [← harg, Real.sin_two_pi_sub] at hpos; linarith
  rcases lt_trichotomy d 0 with hd_neg | rfl | hd_pos
  · refine hpos_case (-d) (by omega) (by omega) ?_ ?_
    · have : ((-d : ℤ) : ℝ) * Real.pi / M = -θ := by dsimp [θ]; push_cast; ring
      rw [this, Real.cos_neg, hcos]
    · have : ((-d : ℤ) : ℝ) * Real.pi / M = -θ := by dsimp [θ]; push_cast; ring
      rw [this, Real.sin_neg, hsin_zero, neg_zero]
  · exact hd0 rfl
  · exact hpos_case d hd_pos hdhi hcos hsin_zero

private lemma sum_cos_range_eq {M : ℕ} (hM : 0 < M) {d : ℤ}
    (hdlo : -(2 * (M : ℤ)) < d) (hdhi : d < 2 * (M : ℤ)) :
    ∑ m ∈ Finset.range M, Real.cos ((m : ℝ) * (d : ℝ) * Real.pi / M) =
      if d = 0 then (M : ℝ) else if Odd d then 1 else 0 := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [ite_eq_right_iff.mpr fun h => absurd h hd0]
    have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
    let ζ : ℂ := Complex.exp (Complex.I * (d : ℂ) * Real.pi / M)
    have hζ_ne : ζ ≠ 1 := exp_I_mul_pi_div_ne_one hM hd0 hdlo hdhi
    have hre : ∑ m ∈ Finset.range M, Real.cos ((m : ℝ) * (d : ℝ) * Real.pi / M) =
        (∑ m ∈ Finset.range M, ζ ^ m).re := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun m _ => ?_
      have hpow : ζ ^ m = Complex.exp (((m : ℝ) * (d : ℝ) * Real.pi / M : ℝ) * Complex.I) := by
        dsimp [ζ]; rw [← Complex.exp_nat_mul]; push_cast; ring_nf
      rw [hpow, Complex.exp_ofReal_mul_I_re]
    rw [hre, geom_sum_eq hζ_ne]
    have hζM : ζ ^ M = (-1 : ℂ) ^ d := by
      dsimp [ζ]; rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (Complex.I * (d : ℂ) * Real.pi / M) =
          (d : ℂ) * (Real.pi * Complex.I) := by
        have hMc : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; field_simp
      rw [harg, Complex.exp_int_mul, Complex.exp_pi_mul_I]
    rw [hζM]
    rcases Int.even_or_odd d with heven | hodd
    · rw [ite_eq_right_iff.mpr fun h => absurd h (Int.not_odd_iff_even.mpr heven),
        heven.neg_one_zpow]; simp
    · rw [ite_eq_left_iff.mpr fun h => absurd hodd h, hodd.neg_one_zpow]
      set θ : ℝ := (d : ℝ) * Real.pi / M
      have hθ : ζ = Complex.exp ((θ : ℂ) * Complex.I) := by dsimp [ζ, θ]; push_cast; ring_nf
      have hζ_re : ζ.re = Real.cos θ := by rw [hθ, Complex.exp_ofReal_mul_I_re]
      have hζ_im : ζ.im = Real.sin θ := by rw [hθ, Complex.exp_ofReal_mul_I_im]
      have hnorm : Complex.normSq (ζ - 1) = 2 * (1 - Real.cos θ) := by
        rw [Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero,
          hζ_re, hζ_im]
        nlinarith [Real.sin_sq_add_cos_sq θ]
      have hcos_ne : 1 - Real.cos θ ≠ 0 := fun hc =>
        (Complex.normSq_pos.mpr (sub_ne_zero.mpr hζ_ne)).ne' (by rw [hnorm, hc, mul_zero])
      have hnum : (-1 - (1 : ℂ)) / (ζ - 1) = ((-2 : ℝ) : ℂ) * (ζ - 1)⁻¹ := by push_cast; ring
      rw [hnum, Complex.inv_def, ← mul_assoc]
      simp only [Complex.re_ofReal_mul, Complex.re_mul_ofReal, Complex.conj_re, Complex.sub_re,
        Complex.one_re, hζ_re, hnorm]
      field_simp; ring

private lemma sum_sin_mul_sin_Icc {M l₁ l₂ : ℕ} (hM : 0 < M)
    (hl₁1 : 1 ≤ l₁) (hl₁2 : l₁ ≤ M - 1) (hl₂1 : 1 ≤ l₂) (hl₂2 : l₂ ≤ M - 1) :
    ∑ m ∈ Finset.Icc 1 (M - 1),
        Real.sin ((m * l₁ : ℝ) * Real.pi / M) * Real.sin ((m * l₂ : ℝ) * Real.pi / M) =
      if l₁ = l₂ then (M : ℝ) / 2 else 0 := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have hrange : ∑ m ∈ Finset.range M,
      Real.sin ((m * l₁ : ℝ) * Real.pi / M) * Real.sin ((m * l₂ : ℝ) * Real.pi / M) =
      ∑ m ∈ Finset.Icc 1 (M - 1),
        Real.sin ((m * l₁ : ℝ) * Real.pi / M) * Real.sin ((m * l₂ : ℝ) * Real.pi / M) := by
    have hsplit : Finset.range M = insert 0 (Finset.Icc 1 (M - 1)) := by
      ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]; simp
  rw [← hrange]
  set d₁ : ℤ := (l₁ : ℤ) - (l₂ : ℤ); set d₂ : ℤ := (l₁ : ℤ) + (l₂ : ℤ)
  have hsum2 : 2 * ∑ m ∈ Finset.range M,
      Real.sin ((m * l₁ : ℝ) * Real.pi / M) * Real.sin ((m * l₂ : ℝ) * Real.pi / M) =
      (∑ m ∈ Finset.range M, Real.cos ((m : ℝ) * (d₁ : ℝ) * Real.pi / M)) -
        (∑ m ∈ Finset.range M, Real.cos ((m : ℝ) * (d₂ : ℝ) * Real.pi / M)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have ha : (m : ℝ) * (d₁ : ℝ) * Real.pi / M =
        (m * l₁ : ℝ) * Real.pi / M - (m * l₂ : ℝ) * Real.pi / M := by
      dsimp [d₁]; push_cast; field_simp
    have hb : (m : ℝ) * (d₂ : ℝ) * Real.pi / M =
        (m * l₁ : ℝ) * Real.pi / M + (m * l₂ : ℝ) * Real.pi / M := by
      dsimp [d₂]; push_cast; field_simp
    rw [ha, hb, Real.cos_sub, Real.cos_add]; ring
  rw [sum_cos_range_eq hM (by omega) (by omega), sum_cos_range_eq hM (by omega) (by omega)] at hsum2
  have hd₂_ne : d₂ ≠ 0 := by omega
  have hparity : Odd d₁ ↔ Odd d₂ := by dsimp [d₁, d₂]; rw [Int.odd_iff, Int.odd_iff]; omega
  rw [ite_eq_right_iff.mpr fun h => absurd h hd₂_ne] at hsum2
  by_cases hleq : l₁ = l₂
  · have hd₁0 : d₁ = 0 := by omega
    have hd₂_even : Even d₂ := ⟨(l₂ : ℤ), by omega⟩
    rw [ite_eq_left_iff.mpr fun h => absurd hd₁0 h,
      ite_eq_right_iff.mpr fun h => absurd h (Int.not_odd_iff_even.mpr hd₂_even)] at hsum2
    rw [ite_eq_left_iff.mpr fun h => absurd hleq h]; linarith
  · have hd₁_ne : d₁ ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h => absurd h hd₁_ne] at hsum2
    rw [ite_eq_right_iff.mpr fun h => absurd h hleq]
    by_cases hodd : Odd d₁
    · rw [ite_eq_left_iff.mpr fun h => absurd hodd h,
        ite_eq_left_iff.mpr fun h => absurd (hparity.mp hodd) h] at hsum2; linarith
    · rw [ite_eq_right_iff.mpr fun h => absurd h hodd,
        ite_eq_right_iff.mpr fun h => absurd h (mt hparity.mpr hodd)] at hsum2; linarith

private lemma discrete_sine_one_expansion {M x : ℕ} (hM : 0 < M) (hx1 : 1 ≤ x) (hx2 : x ≤ M - 1) :
    (2 / (M : ℝ)) * ∑ l ∈ Finset.Icc 1 (M - 1) with Odd l, kmetMode M x l = 1 := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  have h1 : ∑ l ∈ Finset.Icc 1 (M - 1) with Odd l, kmetMode M x l =
      ∑ l ∈ Finset.Icc 1 (M - 1),
        (∑ m ∈ Finset.Icc 1 (M - 1), Real.sin ((m * l : ℝ) * Real.pi / M)) *
          Real.sin ((x * l : ℝ) * Real.pi / M) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun l hl => ?_
    have hl_mem := Finset.mem_Icc.mp hl
    dsimp [kmetMode]; rw [sum_sin_Icc_eq hM hl_mem.1 hl_mem.2]; split_ifs <;> ring
  have h2 : ∑ l ∈ Finset.Icc 1 (M - 1),
      (∑ m ∈ Finset.Icc 1 (M - 1), Real.sin ((m * l : ℝ) * Real.pi / M)) *
        Real.sin ((x * l : ℝ) * Real.pi / M) = (M : ℝ) / 2 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    calc ∑ m ∈ Finset.Icc 1 (M - 1), ∑ l ∈ Finset.Icc 1 (M - 1),
            Real.sin ((m * l : ℝ) * Real.pi / M) * Real.sin ((x * l : ℝ) * Real.pi / M)
        = ∑ m ∈ Finset.Icc 1 (M - 1), (if m = x then (M : ℝ) / 2 else 0) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have hm_mem := Finset.mem_Icc.mp hm
            have hcomm : ∀ l : ℕ,
                Real.sin ((m * l : ℝ) * Real.pi / M) * Real.sin ((x * l : ℝ) * Real.pi / M) =
                  Real.sin ((l * m : ℝ) * Real.pi / M) * Real.sin ((l * x : ℝ) * Real.pi / M) :=
              fun l => by congr 2 <;> ring
            simp_rw [hcomm]; exact sum_sin_mul_sin_Icc hM hm_mem.1 hm_mem.2 hx1 hx2
      _ = (M : ℝ) / 2 := by simp [Finset.mem_Icc.mpr ⟨hx1, hx2⟩]
  rw [h1, h2]; field_simp

/-- Theorem 3.1 (Kmet–Petkovšek, Eq. (11)): the double-sum formula satisfies the
symmetric two-dimensional expected-duration boundary-value problem `IsTwoDimSymExpRec M M`. -/
theorem kmetPetkovsekFormula_satisfies {M : ℕ} (hM : 0 < M) :
    IsTwoDimSymExpRec M M (kmetPetkovsekFormula M) := by
  have hM_ne : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  let S : Finset ℕ := {m ∈ Finset.Icc 1 (M - 1) | Odd m}
  have hformula : ∀ x y : ℕ, kmetPetkovsekFormula M x y =
      (4 / (M : ℝ) ^ 2) * ∑ k ∈ S, kmetMode M y k * ∑ l ∈ S, kmetMode M x l /
        (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2) :=
    fun _ _ => rfl
  refine ⟨fun y _ => ⟨by simp [hformula, kmetMode], ?_⟩,
    fun x _ => ⟨by simp [hformula, kmetMode], ?_⟩, ?_⟩
  · simp only [hformula, kmetMode]
    have hzero : ∀ l : ℕ, Real.sin (((M : ℕ) * l : ℝ) * Real.pi / M) = 0 := fun l => by
      rw [show ((M : ℕ) * l : ℝ) * Real.pi / M = (l : ℝ) * Real.pi by field_simp,
        Real.sin_nat_mul_pi]
    simp [hzero]
  · simp only [hformula, kmetMode]
    have hzero : ∀ k : ℕ, Real.sin (((M : ℕ) * k : ℝ) * Real.pi / M) = 0 := fun k => by
      rw [show ((M : ℕ) * k : ℝ) * Real.pi / M = (k : ℝ) * Real.pi by field_simp,
        Real.sin_nat_mul_pi]
    simp [hzero]
  · intro x hx1 hx2 y hy1 hy2
    set g := kmetPetkovsekFormula M
    have hcomb : g (x - 1) y + g (x + 1) y + g x (y - 1) + g x (y + 1) - 4 * g x y = -4 := by
      have hrearr : g (x - 1) y + g (x + 1) y + g x (y - 1) + g x (y + 1) - 4 * g x y =
          (g x (y - 1) + g x (y + 1)) + (g (x - 1) y + g (x + 1) y) - 4 * g x y := by ring
      rw [hrearr]; simp only [g, hformula]
      have hcomb_sum :
          (4 / (M : ℝ) ^ 2) * ∑ k ∈ S, kmetMode M (y - 1) k * ∑ l ∈ S, kmetMode M x l /
              (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2) +
          (4 / (M : ℝ) ^ 2) * ∑ k ∈ S, kmetMode M (y + 1) k * ∑ l ∈ S, kmetMode M x l /
              (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2) +
          ((4 / (M : ℝ) ^ 2) * ∑ k ∈ S, kmetMode M y k * ∑ l ∈ S, kmetMode M (x - 1) l /
              (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2) +
          (4 / (M : ℝ) ^ 2) * ∑ k ∈ S, kmetMode M y k * ∑ l ∈ S, kmetMode M (x + 1) l /
              (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2)) -
          4 * ((4 / (M : ℝ) ^ 2) * ∑ k ∈ S, kmetMode M y k * ∑ l ∈ S, kmetMode M x l /
              (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2)) =
          (4 / (M : ℝ) ^ 2) * ∑ k ∈ S, ∑ l ∈ S,
            ((kmetMode M (y - 1) k + kmetMode M (y + 1) k - 2 * kmetMode M y k) *
              kmetMode M x l + kmetMode M y k *
                (kmetMode M (x - 1) l + kmetMode M (x + 1) l - 2 * kmetMode M x l)) /
              (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2) := by
        simp only [← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_; ring
      rw [hcomb_sum]
      have hinner : ∑ k ∈ S, ∑ l ∈ S,
            ((kmetMode M (y - 1) k + kmetMode M (y + 1) k - 2 * kmetMode M y k) *
              kmetMode M x l + kmetMode M y k *
                (kmetMode M (x - 1) l + kmetMode M (x + 1) l - 2 * kmetMode M x l)) /
              (Real.sin (k * Real.pi / (2 * M)) ^ 2 + Real.sin (l * Real.pi / (2 * M)) ^ 2) =
          -4 * (∑ k ∈ S, kmetMode M y k) * (∑ l ∈ S, kmetMode M x l) := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun l hl => ?_
        rw [kmetMode_laplacian hM (Nat.succ_le_of_lt hy1),
          kmetMode_laplacian hM (Nat.succ_le_of_lt hx1)]
        have hk_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
        have hl_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp hl).1
        have hsk := sin_half_step_pos hM hk_mem.1 hk_mem.2
        have hsl := sin_half_step_pos hM hl_mem.1 hl_mem.2
        have hden : Real.sin ((k : ℝ) * Real.pi / (2 * M)) ^ 2 +
            Real.sin ((l : ℝ) * Real.pi / (2 * M)) ^ 2 ≠ 0 := by positivity
        field_simp; ring
      rw [hinner]
      have hexp_x := discrete_sine_one_expansion hM (Nat.succ_le_of_lt hx1) (by omega)
      have hexp_y := discrete_sine_one_expansion hM (Nat.succ_le_of_lt hy1) (by omega)
      calc (4 / (M : ℝ) ^ 2) * (-4 * (∑ k ∈ S, kmetMode M y k) * (∑ l ∈ S, kmetMode M x l))
          = -4 * ((2 / (M : ℝ)) * ∑ k ∈ S, kmetMode M y k) *
              ((2 / (M : ℝ)) * ∑ l ∈ S, kmetMode M x l) := by ring
        _ = -4 := by rw [hexp_y, hexp_x]; ring
    simp only [uniformTwoDimProbs]; linarith

/-- Uniqueness corollary for Theorem 3.1: every solution `g` to `IsTwoDimSymExpRec M M g` equals
`kmetPetkovsekFormula M x y` on `0 ≤ x, y ≤ M`. -/
theorem twoDim_sym_exp_eq_kmetPetkovsek {M : ℕ} (hM : 0 < M) {g : ℕ → ℕ → ℝ}
    (hg : IsTwoDimSymExpRec M M g) {x y : ℕ} (hx : x ≤ M) (hy : y ≤ M) :
    g x y = kmetPetkovsekFormula M x y := by
  have hkmet := kmetPetkovsekFormula_satisfies hM
  by_cases hx0 : x = 0
  · subst hx0; rw [(hg.1 y hy).1, (hkmet.1 y hy).1]
  · by_cases hxM : x = M
    · subst hxM; rw [(hg.1 y hy).2, (hkmet.1 y hy).2]
    · by_cases hy0 : y = 0
      · subst hy0; rw [(hg.2.1 x hx).1, (hkmet.2.1 x hx).1]
      · by_cases hyM : y = M
        · subst hyM; rw [(hg.2.1 x hx).2, (hkmet.2.1 x hx).2]
        · refine twoDim_harmonic_unique_of_eq_boundary (P := uniformTwoDimProbs)
            (by norm_num [uniformTwoDimProbs]) (by norm_num [uniformTwoDimProbs])
            (by norm_num [uniformTwoDimProbs]) (by norm_num [uniformTwoDimProbs])
            (fun y' _ hy' => ⟨(hg.1 y' hy'.le).1.trans (hkmet.1 y' hy'.le).1.symm,
              (hg.1 y' hy'.le).2.trans (hkmet.1 y' hy'.le).2.symm⟩)
            (fun x' _ hx' => ⟨(hg.2.1 x' hx'.le).2.trans (hkmet.2.1 x' hx'.le).2.symm,
              (hg.2.1 x' hx'.le).1.trans (hkmet.2.1 x' hx'.le).1.symm⟩)
            ?_ x (Nat.pos_of_ne_zero hx0) (lt_of_le_of_ne hx hxM)
            y (Nat.pos_of_ne_zero hy0) (lt_of_le_of_ne hy hyM)
          intro x' hx'1 hx'2 y' hy'1 hy'2
          rw [hg.2.2 x' hx'1 hx'2 y' hy'1 hy'2, hkmet.2.2 x' hx'1 hx'2 y' hy'1 hy'2]; ring

/-! ### 4. Section 3.4: Generating Function & Variance -/

/-- Recurrence `F(x, y, t) = (t / 4)(F(x - 1, y, t) + F(x + 1, y, t) + F(x, y - 1, t) +
F(x, y + 1, t))` for the formal power series duration PGF of the symmetric 2D walk, with `F = 1`
on the four boundary edges. -/
def IsTwoDimSymPGFRec (M N : ℕ) (F : ℕ → ℕ → PowerSeries ℝ) : Prop :=
  (∀ y ≤ N, F 0 y = 1 ∧ F M y = 1) ∧ (∀ x ≤ M, F x 0 = 1 ∧ F x N = 1) ∧
  ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
    F x y = PowerSeries.X *
      ((1 / 4 : ℝ) • (F (x - 1) y + F (x + 1) y + F x (y - 1) + F x (y + 1)))

/-- Definitional unfolding of `IsTwoDimSymPGFRec`. -/
theorem isTwoDimSymPGFRec_def (M N : ℕ) (F : ℕ → ℕ → PowerSeries ℝ) :
    IsTwoDimSymPGFRec M N F ↔
      (∀ y ≤ N, F 0 y = 1 ∧ F M y = 1) ∧ (∀ x ≤ M, F x 0 = 1 ∧ F x N = 1) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        F x y = PowerSeries.X *
          ((1 / 4 : ℝ) • (F (x - 1) y + F (x + 1) y + F x (y - 1) + F x (y + 1))) := by rfl

/-- Characterization of `IsTwoDimSymPGFRec` by its unit boundary edges and interior recurrence. -/
theorem isTwoDimSymPGFRec_iff (M N : ℕ) (F : ℕ → ℕ → PowerSeries ℝ) :
    IsTwoDimSymPGFRec M N F ↔
      (∀ y ≤ N, F 0 y = 1 ∧ F M y = 1) ∧ (∀ x ≤ M, F x 0 = 1 ∧ F x N = 1) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        F x y = PowerSeries.X *
          ((1 / 4 : ℝ) • (F (x - 1) y + F (x + 1) y + F x (y - 1) + F x (y + 1))) := by rfl

/-- Probability that the symmetric 2D walk starting at `(x, y)` hits the boundary of
`{0, …, M} × {0, …, N}` in exact duration `k` steps. -/
noncomputable def twoDimSymExitAtProb (M N : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, x, y => if x = 0 ∨ x = M ∨ y = 0 ∨ y = N then 1 else 0
  | k + 1, x, y =>
      if x = 0 ∨ x = M ∨ y = 0 ∨ y = N then 0
      else (1 / 4) *
        (twoDimSymExitAtProb M N k (x - 1) y + twoDimSymExitAtProb M N k (x + 1) y +
          twoDimSymExitAtProb M N k x (y - 1) + twoDimSymExitAtProb M N k x (y + 1))

/-- Explicit formal power series duration PGF `F(x, y, t) = ∑_{k ≥ 0} P(τ_{x, y} = k) t^k` for
the symmetric 2D gambler's ruin game on `{0, …, M} × {0, …, N}`. -/
noncomputable def twoDimSymPGF (M N x y : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => twoDimSymExitAtProb M N k x y

private lemma twoDimSymPGF_of_boundary {M N x y : ℕ}
    (hb : x = 0 ∨ x = M ∨ y = 0 ∨ y = N) : twoDimSymPGF M N x y = 1 := by
  ext k; cases k <;> simp [twoDimSymPGF, twoDimSymExitAtProb, hb]

/-- Non-vacuity witness: `twoDimSymPGF M N` satisfies `IsTwoDimSymPGFRec M N` for all `M, N`. -/
theorem twoDimSymPGF_satisfies (M N : ℕ) :
    IsTwoDimSymPGFRec M N (twoDimSymPGF M N) := by
  refine ⟨fun _ _ => ⟨twoDimSymPGF_of_boundary (Or.inl rfl),
      twoDimSymPGF_of_boundary (Or.inr (Or.inl rfl))⟩,
    fun _ _ => ⟨twoDimSymPGF_of_boundary (Or.inr (Or.inr (Or.inl rfl))),
      twoDimSymPGF_of_boundary (Or.inr (Or.inr (Or.inr rfl)))⟩,
    fun x hx1 hx2 y hy1 hy2 => ?_⟩
  have hnb : ¬(x = 0 ∨ x = M ∨ y = 0 ∨ y = N) := by omega
  ext k; cases k with
  | zero => simp [twoDimSymPGF, twoDimSymExitAtProb, hnb]
  | succ k => simp [twoDimSymPGF, twoDimSymExitAtProb, hnb, smul_eq_mul]; ring

/-- Recurrence `G(x, y, z) = ((1 + z) / 4)(G(x - 1, y, z) + G(x + 1, y, z) + G(x, y - 1, z) +
G(x, y + 1, z))` (`main.tex:511`) obtained from `IsTwoDimSymPGFRec` under `t ↦ z + 1`, with
`G = 1` on the four boundary edges. -/
def IsTwoDimSymShiftedPGFRec (M N : ℕ) (G : ℕ → ℕ → PowerSeries ℝ) : Prop :=
  (∀ y ≤ N, G 0 y = 1 ∧ G M y = 1) ∧ (∀ x ≤ M, G x 0 = 1 ∧ G x N = 1) ∧
  ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
    G x y = (1 + PowerSeries.X) *
      ((1 / 4 : ℝ) • (G (x - 1) y + G (x + 1) y + G x (y - 1) + G x (y + 1)))

/-- Definitional unfolding of `IsTwoDimSymShiftedPGFRec`. -/
theorem isTwoDimSymShiftedPGFRec_def (M N : ℕ) (G : ℕ → ℕ → PowerSeries ℝ) :
    IsTwoDimSymShiftedPGFRec M N G ↔
      (∀ y ≤ N, G 0 y = 1 ∧ G M y = 1) ∧ (∀ x ≤ M, G x 0 = 1 ∧ G x N = 1) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        G x y = (1 + PowerSeries.X) *
          ((1 / 4 : ℝ) • (G (x - 1) y + G (x + 1) y + G x (y - 1) + G x (y + 1))) := by rfl

/-- Characterization of `IsTwoDimSymShiftedPGFRec` by its unit boundary edges and interior
recurrence. -/
theorem isTwoDimSymShiftedPGFRec_iff (M N : ℕ) (G : ℕ → ℕ → PowerSeries ℝ) :
    IsTwoDimSymShiftedPGFRec M N G ↔
      (∀ y ≤ N, G 0 y = 1 ∧ G M y = 1) ∧ (∀ x ≤ M, G x 0 = 1 ∧ G x N = 1) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        G x y = (1 + PowerSeries.X) *
          ((1 / 4 : ℝ) • (G (x - 1) y + G (x + 1) y + G x (y - 1) + G x (y + 1))) := by rfl

private lemma shiftedTwoDimPGF_boundary_coeff_pos {M N : ℕ} {G : ℕ → ℕ → PowerSeries ℝ}
    (hG : IsTwoDimSymShiftedPGFRec M N G) {k : ℕ} (hk : 1 ≤ k) :
    (∀ y ≤ N, PowerSeries.coeff k (G 0 y) = 0 ∧ PowerSeries.coeff k (G M y) = 0) ∧
    (∀ x ≤ M, PowerSeries.coeff k (G x 0) = 0 ∧ PowerSeries.coeff k (G x N) = 0) := by
  have hk0 : k ≠ 0 := by omega
  refine ⟨fun y hy => ⟨by rw [(hG.1 y hy).1, PowerSeries.coeff_one]; simp [hk0],
      by rw [(hG.1 y hy).2, PowerSeries.coeff_one]; simp [hk0]⟩,
    fun x hx => ⟨by rw [(hG.2.1 x hx).1, PowerSeries.coeff_one]; simp [hk0],
      by rw [(hG.2.1 x hx).2, PowerSeries.coeff_one]; simp [hk0]⟩⟩

/-- Under `t ↦ z + 1`, the constant coefficient `PowerSeries.coeff 0 (G x y)` equals `1` on
`{0, …, M} × {0, …, N}`. -/
theorem shiftedTwoDimPGF_coeff_zero_eq_one {M N : ℕ} {G : ℕ → ℕ → PowerSeries ℝ}
    (hG : IsTwoDimSymShiftedPGFRec M N G) {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) :
    PowerSeries.coeff 0 (G x y) = 1 := by
  let u : ℕ → ℕ → ℝ := fun a b => PowerSeries.coeff 0 (G a b)
  have hu_prob : IsTwoDimWeightedProbRec uniformTwoDimProbs M N 1 1 1 1 u := by
    refine ⟨fun b _ hb2 => ⟨by dsimp [u]; rw [(hG.1 b hb2.le).1]; simp,
        by dsimp [u]; rw [(hG.1 b hb2.le).2]; simp⟩,
      fun a _ ha2 => ⟨by dsimp [u]; rw [(hG.2.1 a ha2.le).2]; simp,
        by dsimp [u]; rw [(hG.2.1 a ha2.le).1]; simp⟩,
      fun a ha1 ha2 b hb1 hb2 => ?_⟩
    dsimp [u]
    rw [hG.2.2 a ha1 ha2 b hb1 hb2, add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul,
      add_zero, PowerSeries.coeff_smul, map_add, map_add, map_add, smul_eq_mul]
    simp only [uniformTwoDimProbs]; ring
  have hone : IsTwoDimWeightedProbRec uniformTwoDimProbs M N 1 1 1 1 (fun _ _ => 1) :=
    ⟨fun _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩,
      fun _ _ _ _ _ _ => by simp only [uniformTwoDimProbs]; norm_num⟩
  by_cases hbd : x = 0 ∨ x = M ∨ y = 0 ∨ y = N
  · rcases hbd with rfl | rfl | rfl | rfl
    · rw [(hG.1 y hy).1]; simp
    · rw [(hG.1 y hy).2]; simp
    · rw [(hG.2.1 x hx).1]; simp
    · rw [(hG.2.1 x hx).2]; simp
  · exact twoDim_dirichlet_unique
      (by norm_num [uniformTwoDimProbs]) (by norm_num [uniformTwoDimProbs])
      (by norm_num [uniformTwoDimProbs]) (by norm_num [uniformTwoDimProbs])
      hu_prob hone x (by omega) (by omega) y (by omega) (by omega)

/-- The linear coefficient `g(x, y) = PowerSeries.coeff 1 (G x y)` satisfies
`IsTwoDimSymExpRec`. -/
theorem shiftedTwoDimPGF_coeff_one_rec {M N : ℕ} {G : ℕ → ℕ → PowerSeries ℝ}
    (hG : IsTwoDimSymShiftedPGFRec M N G) :
    IsTwoDimSymExpRec M N (fun x y => PowerSeries.coeff 1 (G x y)) := by
  obtain ⟨hLR, hUB⟩ := shiftedTwoDimPGF_boundary_coeff_pos hG le_rfl
  refine ⟨hLR, hUB, fun x hx1 hx2 y hy1 hy2 => ?_⟩
  dsimp only
  rw [hG.2.2 x hx1 hx2 y hy1 hy2, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul, map_add, map_add, map_add, map_add, map_add,
    map_add, smul_eq_mul, smul_eq_mul,
    shiftedTwoDimPGF_coeff_zero_eq_one hG (by omega) (by omega),
    shiftedTwoDimPGF_coeff_zero_eq_one hG (by omega) (by omega),
    shiftedTwoDimPGF_coeff_zero_eq_one hG (by omega) (by omega),
    shiftedTwoDimPGF_coeff_zero_eq_one hG (by omega) (by omega)]
  simp only [uniformTwoDimProbs]; ring

/-- Recurrence relation for the second factorial moment `h(x, y)` of the symmetric 2D walk
duration (`main.tex:523`). -/
def IsTwoDimSecondFactorialMomentRec (M N : ℕ) (g h : ℕ → ℕ → ℝ) : Prop :=
  (∀ y ≤ N, h 0 y = 0 ∧ h M y = 0) ∧ (∀ x ≤ M, h x 0 = 0 ∧ h x N = 0) ∧
  ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
    4 * h x y - h (x - 1) y - h (x + 1) y - h x (y - 1) - h x (y + 1) =
      2 * (g (x - 1) y + g (x + 1) y + g x (y - 1) + g x (y + 1))

/-- Characterization of `IsTwoDimSecondFactorialMomentRec` by its zero edges and interior
equation. -/
theorem isTwoDimSecondFactorialMomentRec_iff (M N : ℕ) (g h : ℕ → ℕ → ℝ) :
    IsTwoDimSecondFactorialMomentRec M N g h ↔
      (∀ y ≤ N, h 0 y = 0 ∧ h M y = 0) ∧ (∀ x ≤ M, h x 0 = 0 ∧ h x N = 0) ∧
      ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
        4 * h x y - h (x - 1) y - h (x + 1) y - h x (y - 1) - h x (y + 1) =
          2 * (g (x - 1) y + g (x + 1) y + g x (y - 1) + g x (y + 1)) := by rfl

/-- Extracting `2 * PowerSeries.coeff 2 (G x y)` from a shifted duration PGF `G` yields a
solution `h` to `IsTwoDimSecondFactorialMomentRec M N g h` where
`g(x, y) = PowerSeries.coeff 1 (G x y)`. -/
theorem shiftedTwoDimPGF_coeff_two_rec {M N : ℕ} {G : ℕ → ℕ → PowerSeries ℝ}
    (hG : IsTwoDimSymShiftedPGFRec M N G) :
    IsTwoDimSecondFactorialMomentRec M N
      (fun x y => PowerSeries.coeff 1 (G x y))
      (fun x y => 2 * PowerSeries.coeff 2 (G x y)) := by
  obtain ⟨hLR, hUB⟩ := shiftedTwoDimPGF_boundary_coeff_pos hG (by omega : 1 ≤ 2)
  refine ⟨fun y hy => ⟨by simp [(hLR y hy).1], by simp [(hLR y hy).2]⟩,
    fun x hx => ⟨by simp [(hUB x hx).1], by simp [(hUB x hx).2]⟩,
    fun x hx1 hx2 y hy1 hy2 => ?_⟩
  dsimp only
  rw [hG.2.2 x hx1 hx2 y hy1 hy2, add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul, map_add, map_add, map_add, map_add, map_add,
    map_add, smul_eq_mul, smul_eq_mul]; ring

/-- Variance `V(x, y) = g(x, y) + h(x, y) - g(x, y)^2` of the 2D gambler's ruin duration. -/
@[expose] def twoDimVariance (g h : ℕ → ℕ → ℝ) (x y : ℕ) : ℝ :=
  g x y + h x y - (g x y) ^ 2

/-- Definitional unfolding of `twoDimVariance`. -/
theorem twoDimVariance_def (g h : ℕ → ℕ → ℝ) (x y : ℕ) :
    twoDimVariance g h x y = g x y + h x y - (g x y) ^ 2 := rfl

private lemma twoDimSymExitAtProb_nonneg (M N : ℕ) :
    ∀ k x y, 0 ≤ twoDimSymExitAtProb M N k x y
  | 0, _, _ => by dsimp [twoDimSymExitAtProb]; split_ifs <;> norm_num
  | k + 1, x, y => by
    dsimp [twoDimSymExitAtProb]; split_ifs
    · exact le_rfl
    · linarith [twoDimSymExitAtProb_nonneg M N k (x - 1) y,
        twoDimSymExitAtProb_nonneg M N k (x + 1) y,
        twoDimSymExitAtProb_nonneg M N k x (y - 1),
        twoDimSymExitAtProb_nonneg M N k x (y + 1)]

private noncomputable def twoDimSymSurviveProb (M N : ℕ) : ℕ → ℕ → ℕ → ℝ
  | 0, x, y => if 0 < x ∧ x < M ∧ 0 < y ∧ y < N then 1 else 0
  | k + 1, x, y =>
    if 0 < x ∧ x < M ∧ 0 < y ∧ y < N then
      (1 / 4 : ℝ) *
        (twoDimSymSurviveProb M N k (x - 1) y + twoDimSymSurviveProb M N k (x + 1) y +
          twoDimSymSurviveProb M N k x (y - 1) + twoDimSymSurviveProb M N k x (y + 1))
    else 0

private lemma twoDimSymSurviveProb_succ (M N k x y : ℕ) :
    twoDimSymSurviveProb M N (k + 1) x y =
      if 0 < x ∧ x < M ∧ 0 < y ∧ y < N then
        (1 / 4 : ℝ) *
          (twoDimSymSurviveProb M N k (x - 1) y + twoDimSymSurviveProb M N k (x + 1) y +
            twoDimSymSurviveProb M N k x (y - 1) + twoDimSymSurviveProb M N k x (y + 1))
      else 0 := rfl

private lemma twoDimSymExitAtProb_succ (M N k x y : ℕ) :
    twoDimSymExitAtProb M N (k + 1) x y =
      if x = 0 ∨ x = M ∨ y = 0 ∨ y = N then 0
      else (1 / 4 : ℝ) *
        (twoDimSymExitAtProb M N k (x - 1) y + twoDimSymExitAtProb M N k (x + 1) y +
          twoDimSymExitAtProb M N k x (y - 1) + twoDimSymExitAtProb M N k x (y + 1)) := rfl

private lemma twoDimSymSurviveProb_le_bound (M N : ℕ) {k : ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a b, twoDimSymSurviveProb M N k a b ≤ L) :
    ∀ m x y, twoDimSymSurviveProb M N (k + m) x y ≤ L
  | 0, x, y => hL x y
  | m + 1, x, y => by
    rw [← Nat.add_assoc, twoDimSymSurviveProb_succ]; split_ifs
    · linarith [twoDimSymSurviveProb_le_bound M N hL0 hL m (x - 1) y,
        twoDimSymSurviveProb_le_bound M N hL0 hL m (x + 1) y,
        twoDimSymSurviveProb_le_bound M N hL0 hL m x (y - 1),
        twoDimSymSurviveProb_le_bound M N hL0 hL m x (y + 1)]
    · exact hL0

private lemma twoDimSymSurviveProb_antitone (M N : ℕ) :
    ∀ k x y, twoDimSymSurviveProb M N (k + 1) x y ≤ twoDimSymSurviveProb M N k x y
  | 0, x, y => by
    rw [twoDimSymSurviveProb_succ]; dsimp [twoDimSymSurviveProb]
    have h1 : ∀ a b, (if 0 < a ∧ a < M ∧ 0 < b ∧ b < N then (1 : ℝ) else 0) ≤ 1 := fun _ _ => by
      split_ifs <;> norm_num
    by_cases h : 0 < x ∧ x < M ∧ 0 < y ∧ y < N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h)]
      linarith [h1 (x - 1) y, h1 (x + 1) y, h1 x (y - 1), h1 x (y + 1)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h)]
  | k + 1, x, y => by
    rw [twoDimSymSurviveProb_succ M N (k + 1) x y, twoDimSymSurviveProb_succ M N k x y]; split_ifs
    · linarith [twoDimSymSurviveProb_antitone M N k (x - 1) y,
        twoDimSymSurviveProb_antitone M N k (x + 1) y,
        twoDimSymSurviveProb_antitone M N k x (y - 1),
        twoDimSymSurviveProb_antitone M N k x (y + 1)]
    · exact le_rfl

private lemma twoDimSymExitAtProb_succ_le_survive (M N : ℕ) :
    ∀ k x y, x ≤ M → y ≤ N →
      twoDimSymExitAtProb M N (k + 1) x y ≤ twoDimSymSurviveProb M N k x y
  | 0, x, y, hx, hy => by
    rw [twoDimSymExitAtProb_succ]; dsimp [twoDimSymSurviveProb]
    by_cases hbd : x = 0 ∨ x = M ∨ y = 0 ∨ y = N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbd),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬(0 < x ∧ x < M ∧ 0 < y ∧ y < N)))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbd),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega : 0 < x ∧ x < M ∧ 0 < y ∧ y < N))]
      have hle : ∀ a b, twoDimSymExitAtProb M N 0 a b ≤ 1 := fun a b => by
        dsimp [twoDimSymExitAtProb]; split_ifs <;> norm_num
      linarith [hle (x - 1) y, hle (x + 1) y, hle x (y - 1), hle x (y + 1)]
  | k + 1, x, y, hx, hy => by
    rw [twoDimSymExitAtProb_succ M N (k + 1) x y, twoDimSymSurviveProb_succ M N k x y]
    by_cases hbd : x = 0 ∨ x = M ∨ y = 0 ∨ y = N
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hbd),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬(0 < x ∧ x < M ∧ 0 < y ∧ y < N)))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hbd),
        ite_eq_left_of_eq_true _ _ (eq_true (by omega : 0 < x ∧ x < M ∧ 0 < y ∧ y < N))]
      linarith [twoDimSymExitAtProb_succ_le_survive M N k (x - 1) y (by omega) hy,
        twoDimSymExitAtProb_succ_le_survive M N k (x + 1) y (by omega) hy,
        twoDimSymExitAtProb_succ_le_survive M N k x (y - 1) hx (by omega),
        twoDimSymExitAtProb_succ_le_survive M N k x (y + 1) hx (by omega)]

private lemma twoDimSymSurviveProb_step_decay (M N : ℕ) {k : ℕ} {L : ℝ} (hL0 : 0 ≤ L)
    (hL : ∀ a b, twoDimSymSurviveProb M N k a b ≤ L) :
    ∀ m x y : ℕ, M - m ≤ x → x ≤ M → y ≤ N →
      twoDimSymSurviveProb M N (k + m) x y ≤ (1 - (1 / 4 : ℝ) ^ m) * L
  | 0, x, y, hx1, hx2, hy => by
    have hnot : ¬(0 < x ∧ x < M ∧ 0 < y ∧ y < N) := by omega
    cases k with
    | zero => simp only [twoDimSymSurviveProb, hnot, ↓reduceIte]; exact mul_nonneg (by norm_num) hL0
    | succ k => simp only [twoDimSymSurviveProb_succ, hnot, ↓reduceIte]; norm_num
  | m + 1, x, y, hx1, hx2, hy => by
    rw [← Nat.add_assoc, twoDimSymSurviveProb_succ]; split_ifs
    · have h1 := twoDimSymSurviveProb_le_bound M N hL0 hL m (x - 1) y
      have h2 := twoDimSymSurviveProb_step_decay M N hL0 hL m (x + 1) y (by omega) (by omega) hy
      have h3 := twoDimSymSurviveProb_le_bound M N hL0 hL m x (y - 1)
      have h4 := twoDimSymSurviveProb_le_bound M N hL0 hL m x (y + 1)
      have hpow : (1 / 4 : ℝ) * (L + (1 - (1 / 4 : ℝ) ^ m) * L + L + L) =
          (1 - (1 / 4 : ℝ) ^ (m + 1)) * L := by rw [pow_succ']; ring
      linarith
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) hL0

private lemma twoDimSymExitAtProb_radius (M N x y : ℕ) (hx : x ≤ M) (hy : y ≤ N) :
    ∃ δ > 0, Summable (fun k => twoDimSymExitAtProb M N k x y * (1 + δ) ^ k) := by
  let K := max M 1
  let ρ := 1 - (1 / 4 : ℝ) ^ K
  have hρ0 : 0 ≤ ρ := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hρ1 : ρ < 1 := sub_lt_self 1 (by positivity)
  have hblock : ∀ q a b, a ≤ M → b ≤ N → twoDimSymSurviveProb M N (q * K) a b ≤ ρ ^ q := by
    intro q; induction q with
    | zero =>
      intro a b _ _
      simpa using twoDimSymSurviveProb_le_bound M N (k := 0) (L := 1) (by norm_num)
        (fun u v => by dsimp [twoDimSymSurviveProb]; split_ifs <;> norm_num) 0 a b
    | succ q ih =>
      intro a b ha hb; rw [Nat.succ_mul]
      by_cases hint : 0 < a ∧ a < M ∧ 0 < b ∧ b < N
      · refine (twoDimSymSurviveProb_step_decay M N (pow_nonneg hρ0 q)
          (fun u v => if huv : u ≤ M ∧ v ≤ N then ih u v huv.1 huv.2 else by
            have hnot : ¬(0 < u ∧ u < M ∧ 0 < v ∧ v < N) := by omega
            cases hqk : q * K with
            | zero => simp only [twoDimSymSurviveProb, hnot, ↓reduceIte]; exact pow_nonneg hρ0 q
            | succ m =>
              simp only [twoDimSymSurviveProb_succ, hnot, ↓reduceIte]; exact pow_nonneg hρ0 q)
          K a b (by dsimp [K]; omega) ha hb).trans (by rw [pow_succ'])
      · obtain ⟨K', hK'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
        rw [show q * K + K = (q * K + K') + 1 by omega, twoDimSymSurviveProb_succ,
          ite_eq_right_of_eq_false _ _ (eq_false hint)]
        exact pow_nonneg hρ0 (q + 1)
  have hmono : ∀ n m, n ≤ m →
      twoDimSymSurviveProb M N m x y ≤ twoDimSymSurviveProb M N n x y := by
    intro n m hnm; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm; clear hnm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]; exact (twoDimSymSurviveProb_antitone M N (n + d) x y).trans ih
  obtain ⟨hδ0, _, _, hsum⟩ := summable_exp_decay_radius
    (twoDimSymExitAtProb_nonneg M N · x y) hρ0 hρ1 (le_max_right M 1) fun k =>
      (twoDimSymExitAtProb_succ_le_survive M N k x y hx hy).trans
        ((hmono ((k / K) * K) k (Nat.div_mul_le_self k K)).trans (hblock (k / K) x y hx hy))
  exact ⟨_, hδ0, hsum⟩

private lemma twoDimSymExitAtProb_summable_choose (M N x y m : ℕ) (hx : x ≤ M) (hy : y ≤ N) :
    Summable (fun k => (Nat.choose k m : ℝ) * twoDimSymExitAtProb M N k x y) := by
  obtain ⟨δ, hδ0, hsum⟩ := twoDimSymExitAtProb_radius M N x y hx hy
  exact summable_choose_mul_of_radius (twoDimSymExitAtProb_nonneg M N · x y) hδ0 hsum m

/-- Canonical shifted duration PGF `G(x, y, z) = F(x, y, 1 + z)` via binomial moments. -/
noncomputable def twoDimSymShiftedPGF (M N x y : ℕ) : PowerSeries ℝ :=
  if x ≤ M ∧ y ≤ N then
    PowerSeries.mk fun m => ∑' k, (Nat.choose k m : ℝ) * twoDimSymExitAtProb M N k x y
  else 1

private lemma twoDimSymShiftedPGF_of_boundary {M N x y : ℕ}
    (hx : x ≤ M) (hy : y ≤ N) (hb : x = 0 ∨ x = M ∨ y = 0 ∨ y = N) :
    twoDimSymShiftedPGF M N x y = 1 := by
  ext m; rcases m with _ | m
  · simp only [twoDimSymShiftedPGF, hx, hy, and_self, ↓reduceIte, PowerSeries.coeff_mk,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one, Nat.choose_zero_right, Nat.cast_one,
      one_mul]
    rw [tsum_eq_single 0]
    · simp [twoDimSymExitAtProb, hb]
    · intro n hn; obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      simp [twoDimSymExitAtProb, hb]
  · simp only [twoDimSymShiftedPGF, hx, hy, and_self, ↓reduceIte, PowerSeries.coeff_mk,
      PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    have hz : ∀ n, (Nat.choose n (m + 1) : ℝ) * twoDimSymExitAtProb M N n x y = 0 := fun n => by
      rcases n with _ | n <;> simp [Nat.choose_zero_succ, twoDimSymExitAtProb, hb]
    simp_rw [hz]; exact tsum_zero

/-- Witness: `twoDimSymShiftedPGF M N` satisfies `IsTwoDimSymShiftedPGFRec M N`. -/
theorem twoDimSymShiftedPGF_satisfies (M N : ℕ) :
    IsTwoDimSymShiftedPGFRec M N (twoDimSymShiftedPGF M N) := by
  refine ⟨fun y hy => ⟨twoDimSymShiftedPGF_of_boundary (Nat.zero_le M) hy (Or.inl rfl),
      twoDimSymShiftedPGF_of_boundary le_rfl hy (Or.inr (Or.inl rfl))⟩,
    fun x hx => ⟨twoDimSymShiftedPGF_of_boundary hx (Nat.zero_le N) (Or.inr (Or.inr (Or.inl rfl))),
      twoDimSymShiftedPGF_of_boundary hx le_rfl (Or.inr (Or.inr (Or.inr rfl)))⟩,
    fun x hx1 hx2 y hy1 hy2 => ?_⟩
  have hnb : ¬(x = 0 ∨ x = M ∨ y = 0 ∨ y = N) := by omega
  ext m
  have hcoeff_rhs : ∀ n : ℕ, PowerSeries.coeff n ((1 / 4 : ℝ) •
      (twoDimSymShiftedPGF M N (x - 1) y + twoDimSymShiftedPGF M N (x + 1) y +
        twoDimSymShiftedPGF M N x (y - 1) + twoDimSymShiftedPGF M N x (y + 1))) = (1 / 4 : ℝ) *
      ((∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N k (x - 1) y) +
        (∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N k (x + 1) y) +
        (∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N k x (y - 1)) +
        (∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N k x (y + 1))) := fun n => by
    simp only [twoDimSymShiftedPGF, show x - 1 ≤ M by omega, show x + 1 ≤ M by omega,
      show y - 1 ≤ N by omega, show y + 1 ≤ N by omega, hx2.le, hy2.le, and_self, ↓reduceIte,
      PowerSeries.coeff_smul, map_add, PowerSeries.coeff_mk, smul_eq_mul]
  have hshift : (∑' k, (Nat.choose k m : ℝ) * twoDimSymExitAtProb M N k x y) =
      ∑' k, (Nat.choose (k + 1) m : ℝ) * twoDimSymExitAtProb M N (k + 1) x y := by
    rw [(twoDimSymExitAtProb_summable_choose M N x y m hx2.le hy2.le).tsum_eq_zero_add]
    simp [twoDimSymExitAtProb, hnb]
  have hstep : ∀ n : ℕ, (∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N (k + 1) x y) =
      (1 / 4 : ℝ) * ((∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N k (x - 1) y) +
        (∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N k (x + 1) y) +
        (∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N k x (y - 1)) +
        (∑' k, (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N k x (y + 1))) := by
    intro n
    have hs1 := twoDimSymExitAtProb_summable_choose M N (x - 1) y n (by omega) hy2.le
    have hs2 := twoDimSymExitAtProb_summable_choose M N (x + 1) y n (by omega) hy2.le
    have hs3 := twoDimSymExitAtProb_summable_choose M N x (y - 1) n hx2.le (by omega)
    have hs4 := twoDimSymExitAtProb_summable_choose M N x (y + 1) n hx2.le (by omega)
    rw [← hs1.tsum_add hs2, ← (hs1.add hs2).tsum_add hs3, ← ((hs1.add hs2).add hs3).tsum_add hs4,
      ← tsum_mul_left]
    exact tsum_congr fun k => by simp only [twoDimSymExitAtProb, hnb, ↓reduceIte]; ring
  rcases m with _ | m
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero, hcoeff_rhs 0]
    simp only [twoDimSymShiftedPGF, hx2.le, hy2.le, and_self, ↓reduceIte, PowerSeries.coeff_mk]
    rw [hshift]; simpa using hstep 0
  · rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, hcoeff_rhs (m + 1), hcoeff_rhs m]
    simp only [twoDimSymShiftedPGF, hx2.le, hy2.le, and_self, ↓reduceIte, PowerSeries.coeff_mk]
    rw [hshift]
    have hpascal : ∀ k, (Nat.choose (k + 1) (m + 1) : ℝ) * twoDimSymExitAtProb M N (k + 1) x y =
        (Nat.choose k (m + 1) : ℝ) * twoDimSymExitAtProb M N (k + 1) x y +
          (Nat.choose k m : ℝ) * twoDimSymExitAtProb M N (k + 1) x y := fun k => by
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul, add_comm]
    have hsum_sub : ∀ n,
        Summable (fun k => (Nat.choose k n : ℝ) * twoDimSymExitAtProb M N (k + 1) x y) :=
      fun n => Summable.of_nonneg_of_le
        (fun k => mul_nonneg (Nat.cast_nonneg _) (twoDimSymExitAtProb_nonneg M N (k + 1) x y))
        (fun k => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_succ k n))
          (twoDimSymExitAtProb_nonneg M N (k + 1) x y))
        ((twoDimSymExitAtProb_summable_choose M N x y n hx2.le hy2.le).comp_injective
          Nat.succ_injective)
    simp_rw [hpascal]
    rw [(hsum_sub (m + 1)).tsum_add (hsum_sub m), hstep (m + 1), hstep m]

/-- Uniqueness of solutions to `IsTwoDimSymPGFRec M N` on `{0, …, M} × {0, …, N}`. -/
theorem twoDimSymPGF_unique {M N : ℕ} {F : ℕ → ℕ → PowerSeries ℝ}
    (hF : IsTwoDimSymPGFRec M N F) {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) :
    F x y = twoDimSymPGF M N x y := by
  have hbd_eq : ∀ a b, a ≤ M → b ≤ N → a = 0 ∨ a = M ∨ b = 0 ∨ b = N → F a b = 1 := by
    rintro a b ha hb (rfl | rfl | rfl | rfl) <;>
      [exact (hF.1 b hb).1; exact (hF.1 b hb).2; exact (hF.2.1 a ha).1; exact (hF.2.1 a ha).2]
  have hcoeff : ∀ k a b, a ≤ M → b ≤ N →
      PowerSeries.coeff k (F a b) = twoDimSymExitAtProb M N k a b := by
    intro k; induction k with
    | zero =>
      intro a b ha hb
      by_cases hbd : a = 0 ∨ a = M ∨ b = 0 ∨ b = N
      · rw [hbd_eq a b ha hb hbd]; simp [twoDimSymExitAtProb, hbd]
      · rw [hF.2.2 a (by omega) (by omega) b (by omega) (by omega), PowerSeries.coeff_zero_X_mul]
        simp [twoDimSymExitAtProb, hbd]
    | succ k ih =>
      intro a b ha hb
      by_cases hbd : a = 0 ∨ a = M ∨ b = 0 ∨ b = N
      · rw [hbd_eq a b ha hb hbd]; simp [twoDimSymExitAtProb, hbd]
      · rw [hF.2.2 a (by omega) (by omega) b (by omega) (by omega), PowerSeries.coeff_succ_X_mul,
          PowerSeries.coeff_smul, map_add, map_add, map_add, smul_eq_mul,
          ih (a - 1) b (by omega) hb, ih (a + 1) b (by omega) hb,
          ih a (b - 1) ha (by omega), ih a (b + 1) ha (by omega)]
        simp [twoDimSymExitAtProb, hbd]
  ext k; simpa [twoDimSymPGF] using hcoeff k x y hx hy

private lemma twoDim_sym_harmonic_eq_zero {M N : ℕ} {h : ℕ → ℕ → ℝ}
    (hLR : ∀ y, 0 < y → y < N → h 0 y = 0 ∧ h M y = 0)
    (hUB : ∀ x, 0 < x → x < M → h x N = 0 ∧ h x 0 = 0)
    (hrec : ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N →
      h x y = uniformTwoDimProbs.pL * h (x - 1) y + uniformTwoDimProbs.pU * h x (y + 1) +
        uniformTwoDimProbs.pR * h (x + 1) y + uniformTwoDimProbs.pB * h x (y - 1)) :
    ∀ x, 0 < x → x < M → ∀ y, 0 < y → y < N → h x y = 0 := by
  have hp : (0 : ℝ) < uniformTwoDimProbs.pL ∧ 0 < uniformTwoDimProbs.pU ∧
      0 < uniformTwoDimProbs.pR ∧ 0 < uniformTwoDimProbs.pB := by
    simp only [uniformTwoDimProbs]; norm_num
  have hle := twoDim_harmonic_nonpos (M := M) (N := N) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hLR hUB hrec
  have hge := twoDim_harmonic_nonpos (M := M) (N := N) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    (h := fun a b => -h a b)
    (fun y hy1 hy2 => ⟨by rw [(hLR y hy1 hy2).1, neg_zero], by rw [(hLR y hy1 hy2).2, neg_zero]⟩)
    (fun x hx1 hx2 => ⟨by rw [(hUB x hx1 hx2).1, neg_zero], by rw [(hUB x hx1 hx2).2, neg_zero]⟩)
    (fun x hx1 hx2 y hy1 hy2 => by have := hrec x hx1 hx2 y hy1 hy2; linarith)
  intro x hx1 hx2 y hy1 hy2; linarith [hle x hx1 hx2 y hy1 hy2, hge x hx1 hx2 y hy1 hy2]

/-- Uniqueness of solutions to `IsTwoDimSymShiftedPGFRec M N` on `{0, …, M} × {0, …, N}`. -/
theorem twoDimSymShiftedPGF_unique {M N : ℕ} {G₁ G₂ : ℕ → ℕ → PowerSeries ℝ}
    (hG₁ : IsTwoDimSymShiftedPGFRec M N G₁) (hG₂ : IsTwoDimSymShiftedPGFRec M N G₂)
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) :
    G₁ x y = G₂ x y := by
  have hbd_eq : ∀ a b, a ≤ M → b ≤ N → a = 0 ∨ a = M ∨ b = 0 ∨ b = N → G₁ a b = G₂ a b := by
    rintro a b ha hb (rfl | rfl | rfl | rfl)
    · rw [(hG₁.1 b hb).1, (hG₂.1 b hb).1]
    · rw [(hG₁.1 b hb).2, (hG₂.1 b hb).2]
    · rw [(hG₁.2.1 a ha).1, (hG₂.2.1 a ha).1]
    · rw [(hG₁.2.1 a ha).2, (hG₂.2.1 a ha).2]
  have hcoeff : ∀ m a b, a ≤ M → b ≤ N →
      PowerSeries.coeff m (G₁ a b) = PowerSeries.coeff m (G₂ a b) := by
    intro m; induction m with
    | zero =>
      intro a b ha hb
      rw [shiftedTwoDimPGF_coeff_zero_eq_one hG₁ ha hb,
        shiftedTwoDimPGF_coeff_zero_eq_one hG₂ ha hb]
    | succ m ih =>
      intro a b ha hb
      by_cases hbd : a = 0 ∨ a = M ∨ b = 0 ∨ b = N
      · rw [hbd_eq a b ha hb hbd]
      · exact sub_eq_zero.mp (twoDim_sym_harmonic_eq_zero
          (h := fun u v => PowerSeries.coeff (m + 1) (G₁ u v) - PowerSeries.coeff (m + 1) (G₂ u v))
          (fun v _ hv2 => ⟨by rw [(hG₁.1 v hv2.le).1, (hG₂.1 v hv2.le).1, sub_self],
            by rw [(hG₁.1 v hv2.le).2, (hG₂.1 v hv2.le).2, sub_self]⟩)
          (fun u _ hu2 => ⟨by rw [(hG₁.2.1 u hu2.le).2, (hG₂.2.1 u hu2.le).2, sub_self],
            by rw [(hG₁.2.1 u hu2.le).1, (hG₂.2.1 u hu2.le).1, sub_self]⟩)
          (fun u hu1 hu2 v hv1 hv2 => by
            have h1 := congrArg (PowerSeries.coeff (m + 1)) (hG₁.2.2 u hu1 hu2 v hv1 hv2)
            have h2 := congrArg (PowerSeries.coeff (m + 1)) (hG₂.2.2 u hu1 hu2 v hv1 hv2)
            rw [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_smul,
              PowerSeries.coeff_smul, map_add, map_add, map_add, map_add, map_add, map_add,
              smul_eq_mul, smul_eq_mul] at h1 h2
            rw [ih (u - 1) v (by omega) hv2.le, ih (u + 1) v (by omega) hv2.le,
              ih u (v - 1) hu2.le (by omega), ih u (v + 1) hu2.le (by omega)] at h1
            simp only [uniformTwoDimProbs]; linarith)
          a (by omega) (by omega) b (by omega) (by omega))
  ext m; exact hcoeff m x y hx hy

private lemma twoDimSymPGF_bridge_setup {M N : ℕ} {F G : ℕ → ℕ → PowerSeries ℝ}
    (hF : IsTwoDimSymPGFRec M N F) (hG : IsTwoDimSymShiftedPGFRec M N G)
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) :
    F x y = twoDimSymPGF M N x y ∧ G x y = twoDimSymShiftedPGF M N x y ∧
      ∃ δ > 0, Summable (fun k => twoDimSymExitAtProb M N k x y * (1 + δ) ^ k) :=
  ⟨twoDimSymPGF_unique hF hx hy,
    twoDimSymShiftedPGF_unique hG (twoDimSymShiftedPGF_satisfies M N) hx hy,
    twoDimSymExitAtProb_radius M N x y hx hy⟩

/-- Taylor-shift coefficient identity under `t ↦ z + 1` in 2D on `{0, …, M} × {0, …, N}`. -/
theorem twoDimSymPGF_shifted_coeff_eq {M N : ℕ} {F G : ℕ → ℕ → PowerSeries ℝ}
    (hF : IsTwoDimSymPGFRec M N F) (hG : IsTwoDimSymShiftedPGFRec M N G)
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) (m : ℕ) :
    Summable (fun k => (Nat.choose k m : ℝ) * PowerSeries.coeff k (F x y)) ∧
      PowerSeries.coeff m (G x y) = ∑' k, (Nat.choose k m : ℝ) * PowerSeries.coeff k (F x y) := by
  obtain ⟨hFeq, hGeq, _⟩ := twoDimSymPGF_bridge_setup hF hG hx hy
  rw [hFeq, hGeq]
  simpa [twoDimSymPGF, twoDimSymShiftedPGF, hx, hy] using
    twoDimSymExitAtProb_summable_choose M N x y m hx hy

/-- Analytic substitution bridge `t = 1 + z` in 2D on `{0, …, M} × {0, …, N}`. -/
theorem twoDimSymPGF_subst_add_one {M N : ℕ} {F G : ℕ → ℕ → PowerSeries ℝ}
    (hF : IsTwoDimSymPGFRec M N F) (hG : IsTwoDimSymShiftedPGFRec M N G)
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) :
    ∃ δ > 0, ∀ z : ℝ, |z| ≤ δ →
      Summable (fun k => PowerSeries.coeff k (F x y) * (1 + z) ^ k) ∧
      Summable (fun m => PowerSeries.coeff m (G x y) * z ^ m) ∧
      ∑' m, PowerSeries.coeff m (G x y) * z ^ m =
        ∑' k, PowerSeries.coeff k (F x y) * (1 + z) ^ k := by
  obtain ⟨hFeq, hGeq, δ, hδ0, hsum⟩ := twoDimSymPGF_bridge_setup hF hG hx hy
  refine ⟨δ, hδ0, fun z hz => ?_⟩; rw [hFeq, hGeq]
  simpa [twoDimSymPGF, twoDimSymShiftedPGF, hx, hy] using
    binom_tsum_eq_subst_add_one (twoDimSymExitAtProb_nonneg M N · x y) hδ0 hsum hz

/-- First-derivative bridge at `t = 1` in 2D: `F'(x, y, 1) = coeff 1 (G x y)`. -/
theorem twoDimSymPGF_hasDerivAt_one {M N : ℕ} {F G : ℕ → ℕ → PowerSeries ℝ}
    (hF : IsTwoDimSymPGFRec M N F) (hG : IsTwoDimSymShiftedPGFRec M N G)
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) :
    HasDerivAt (fun t : ℝ => ∑' k, PowerSeries.coeff k (F x y) * t ^ k)
      (PowerSeries.coeff 1 (G x y)) 1 := by
  obtain ⟨hFeq, hGeq, δ, hδ0, hsum⟩ := twoDimSymPGF_bridge_setup hF hG hx hy
  have hd := (binom_hasDerivAt_of_radius (twoDimSymExitAtProb_nonneg M N · x y) hδ0 hsum).1
  rw [hFeq, hGeq]; simpa [twoDimSymPGF, twoDimSymShiftedPGF, hx, hy] using hd

/-- Second-derivative bridge at `t = 1` in 2D: `F''(x, y, 1) = 2 * coeff 2 (G x y)`. -/
theorem twoDimSymPGF_hasSecondDerivAt_one {M N : ℕ} {F G : ℕ → ℕ → PowerSeries ℝ}
    (hF : IsTwoDimSymPGFRec M N F) (hG : IsTwoDimSymShiftedPGFRec M N G)
    {x y : ℕ} (hx : x ≤ M) (hy : y ≤ N) :
    HasDerivAt (deriv (fun t : ℝ => ∑' k, PowerSeries.coeff k (F x y) * t ^ k))
      (2 * PowerSeries.coeff 2 (G x y)) 1 := by
  obtain ⟨hFeq, hGeq, δ, hδ0, hsum⟩ := twoDimSymPGF_bridge_setup hF hG hx hy
  have hd := (binom_hasDerivAt_of_radius (twoDimSymExitAtProb_nonneg M N · x y) hδ0 hsum).2
  rw [hFeq, hGeq]; simpa [twoDimSymPGF, twoDimSymShiftedPGF, hx, hy] using hd

/-! ### 5. Concrete Example 5 & Appendix A (`GR2dP(3,3)` and `GR2dL(3,3)`) -/

/-- Example 5 (`main.tex:462`): symbolic column propagation on a `3 × 3` symmetric
grid from `d₁ = d 0 = g(1, 1)` and `d₂ = d 1 = g(1, 2)`. -/
theorem example32_propagate_equations (d : Fin 2 → ℝ) :
    twoDimExpPropagate uniformTwoDimProbs 3 d 2 1 = 4 * d 0 - d 1 - 4 ∧
    twoDimExpPropagate uniformTwoDimProbs 3 d 2 2 = 4 * d 1 - d 0 - 4 ∧
    twoDimExpPropagate uniformTwoDimProbs 3 d 3 1 = 16 * d 0 - 8 * d 1 - 16 ∧
    twoDimExpPropagate uniformTwoDimProbs 3 d 3 2 = 16 * d 1 - 8 * d 0 - 16 := by
  have h21 : twoDimExpPropagate uniformTwoDimProbs 3 d 2 1 = 4 * d 0 - d 1 - 4 := by
    simp [twoDimExpPropagate, uniformTwoDimProbs]
  have h22 : twoDimExpPropagate uniformTwoDimProbs 3 d 2 2 = 4 * d 1 - d 0 - 4 := by
    simp [twoDimExpPropagate, uniformTwoDimProbs]
  have h31 : twoDimExpPropagate uniformTwoDimProbs 3 d 3 1 = 16 * d 0 - 8 * d 1 - 16 := by
    rw [twoDimExpPropagate_succ_succ_of_mem uniformTwoDimProbs 3 d 1 (by omega) (by omega),
      h21, h22, twoDimExpPropagate_y_zero,
      twoDimExpPropagate_one_of_mem _ _ _ (by omega) (by omega)]
    have hfin0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [hfin0]; simp only [uniformTwoDimProbs]; ring
  have h32 : twoDimExpPropagate uniformTwoDimProbs 3 d 3 2 = 16 * d 1 - 8 * d 0 - 16 := by
    rw [twoDimExpPropagate_succ_succ_of_mem uniformTwoDimProbs 3 d 1 (by omega) (by omega),
      h22, h21, twoDimExpPropagate_y_top,
      twoDimExpPropagate_one_of_mem _ _ _ (by omega) (by omega)]
    have hfin1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
    rw [hfin1]; simp only [uniformTwoDimProbs]; ring
  exact ⟨h21, h22, h31, h32⟩

/-- Example 5 & Appendix A (`GR2dL(3, 3)`): on a `3 × 3` symmetric grid, `d₁ = d₂ = 2` and
expected duration `g(1, 1) = g(1, 2) = g(2, 1) = g(2, 2) = 2`. -/
theorem example32_sym_exp_three_by_three {g : ℕ → ℕ → ℝ} (hg : IsTwoDimSymExpRec 3 3 g) :
    g 1 1 = 2 ∧ g 1 2 = 2 ∧ g 2 1 = 2 ∧ g 2 2 = 2 := by
  obtain ⟨hagree, hright⟩ := (twoDimExp_iff_reduced_system uniformTwoDimProbs
    (by omega : 1 ≤ 3) (by omega : 1 ≤ 3) g).mp hg
  let d : Fin 2 → ℝ := fun j => g 1 (j.1 + 1)
  obtain ⟨h21, h22, h31, h32⟩ := example32_propagate_equations d
  have hb1 : twoDimExpPropagate uniformTwoDimProbs 3 d 3 1 = 0 := hright ⟨0, by omega⟩
  have hb2 : twoDimExpPropagate uniformTwoDimProbs 3 d 3 2 = 0 := hright ⟨1, by omega⟩
  have hd0 : d 0 = 2 := by linarith
  have hd1 : d 1 = 2 := by linarith
  exact ⟨hd0, hd1, by rw [hagree 2 (by omega) 1 (by omega), h21, hd0, hd1]; norm_num,
    by rw [hagree 2 (by omega) 2 (by omega), h22, hd0, hd1]; norm_num⟩

private lemma solve_three_by_three_exit_probs {f : ℕ → ℕ → ℝ} {wL wR wU wB : ℝ}
    (hf : IsTwoDimWeightedProbRec uniformTwoDimProbs 3 3 wL wR wU wB f) :
    f 1 1 = (3 * wL + 3 * wB + wU + wR) / 8 ∧ f 1 2 = (3 * wL + wB + 3 * wU + wR) / 8 ∧
    f 2 1 = (wL + 3 * wB + wU + 3 * wR) / 8 ∧ f 2 2 = (wL + wB + 3 * wU + 3 * wR) / 8 := by
  have h11 := hf.2.2 1 (by omega) (by omega) 1 (by omega) (by omega)
  have h12 := hf.2.2 1 (by omega) (by omega) 2 (by omega) (by omega)
  have h21 := hf.2.2 2 (by omega) (by omega) 1 (by omega) (by omega)
  have h22 := hf.2.2 2 (by omega) (by omega) 2 (by omega) (by omega)
  rw [(hf.1 1 (by omega) (by omega)).1, (hf.2.1 1 (by omega) (by omega)).2] at h11
  rw [(hf.1 2 (by omega) (by omega)).1, (hf.2.1 1 (by omega) (by omega)).1] at h12
  rw [(hf.1 1 (by omega) (by omega)).2, (hf.2.1 2 (by omega) (by omega)).2] at h21
  rw [(hf.1 2 (by omega) (by omega)).2, (hf.2.1 2 (by omega) (by omega)).1] at h22
  simp only [uniformTwoDimProbs] at h11 h12 h21 h22
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Appendix A (`GR2dP(3, 3, L, U, R, B)`): exact boundary exit probabilities at all four interior
vertices `(1, 1)`, `(1, 2)`, `(2, 1)`, `(2, 2)` of the `3 × 3` uniform grid. -/
theorem appendixA_gr2dp_three_by_three {fL fR fU fB : ℕ → ℕ → ℝ}
    (hfL : IsTwoDimWeightedProbRec uniformTwoDimProbs 3 3 1 0 0 0 fL)
    (hfR : IsTwoDimWeightedProbRec uniformTwoDimProbs 3 3 0 1 0 0 fR)
    (hfU : IsTwoDimWeightedProbRec uniformTwoDimProbs 3 3 0 0 1 0 fU)
    (hfB : IsTwoDimWeightedProbRec uniformTwoDimProbs 3 3 0 0 0 1 fB) :
    (fL 1 1, fR 1 1, fU 1 1, fB 1 1) = (3 / 8, 1 / 8, 1 / 8, 3 / 8) ∧
    (fL 1 2, fR 1 2, fU 1 2, fB 1 2) = (3 / 8, 1 / 8, 3 / 8, 1 / 8) ∧
    (fL 2 1, fR 2 1, fU 2 1, fB 2 1) = (1 / 8, 3 / 8, 1 / 8, 3 / 8) ∧
    (fL 2 2, fR 2 2, fU 2 2, fB 2 2) = (1 / 8, 3 / 8, 3 / 8, 1 / 8) := by
  obtain ⟨hL11, hL12, hL21, hL22⟩ := solve_three_by_three_exit_probs hfL
  obtain ⟨hR11, hR12, hR21, hR22⟩ := solve_three_by_three_exit_probs hfR
  obtain ⟨hU11, hU12, hU21, hU22⟩ := solve_three_by_three_exit_probs hfU
  obtain ⟨hB11, hB12, hB21, hB22⟩ := solve_three_by_three_exit_probs hfB
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext <;> dsimp <;> linarith

end Papers.arxiv_2412_07667
