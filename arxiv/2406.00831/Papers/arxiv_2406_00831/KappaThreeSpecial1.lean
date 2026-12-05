module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayar Karmakar, Moumanti Podder, Souvik
   Roy, Soumyarup Sadhukhan, "Percolation games on rooted, edge-weighted random trees",
   arXiv:2406.00831, https://arxiv.org/abs/2406.00831v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00831.KappaThreeContraction

/-!
# Special $\kappa = 3$ Regime on the $2$-Regular Tree (`Theorem~\ref{thm:kappa=3_special}` Part 1)

This module formalizes part `(1)` of `Theorem~\ref{thm:kappa=3_special}` of `arXiv:2406.00831v1`:
when $\kappa = 3$, $\chi = \delta_2$ (the rooted $2$-regular tree), and
$(p_{-1}, p_0, p_1) = (1, \alpha, \alpha^2) / (\alpha^2 + \alpha + 1)$ for
$\alpha \in [0, 0.242915) \cup (2.57162, \infty)$, the two-step fixed-point operator admits a
unique fixed point in $\mathcal{S}$ and `drawProb = 0` for all $i, j \in \{1, 2\}$.

For $\alpha > 2.57162$, the printed crude bound on $B$ in `\eqref{Lipschitz_ineq}` gives
coefficient $1.0000007 > 1$ at $\alpha = 2.57162$; retaining $y_2^2 + z_2^2 \ge (y_2 + z_2)^2 / 2$
in `\eqref{intermediate_1}`–`\eqref{intermediate_2}` makes the contraction coefficient strictly
below $1$ on the entire interval $(2.57162, \infty)$.

## Main declarations

- `Papers.arxiv_2406_00831.thm_kappa3_special_part1`

## Source correspondence

- `arXiv:2406.00831v1` §4 (`Theorem~\ref{thm:kappa=3_special}` part 1) and §6.7.3.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Filter Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2406_00831

/-! ### 1. Reduced two-variable system for `(y₁, y₂) = (√x_{1,1}, √x_{1,2})` -/

section ReducedSystem

private def k3sF1 (α y1 y2 : ℝ) : ℝ :=
  let S := α ^ 2 + α + 1
  1 - (α ^ 2 / S) * (1 - (y2 - 1 / S) ^ 2 / S - (y1 - 1 / S) ^ 2 / (α * S)) ^ 2 -
    (α / S) * (1 - α ^ 2 * y2 ^ 2 / S - α * y1 ^ 2 / S) ^ 2

private def k3sF2 (α y1 y2 : ℝ) : ℝ :=
  let S := α ^ 2 + α + 1
  1 - (α ^ 2 / S) * (1 - α ^ 2 / S - (y2 - 1 / S) ^ 2 / (α * S) -
      (y1 - 1 / S) ^ 2 / (α ^ 2 * S)) ^ 2 -
    (α / S) * (1 - α ^ 2 / S - α * y2 ^ 2 / S - y1 ^ 2 / S) ^ 2

private lemma k3s_sqrt_eq_and_fixed {α : ℝ} (hα : 0 < α) {X : Matrix (Fin 2) (Fin 2) ℝ}
    (hXS : X ∈ matS 3)
    (hXfix : matH (Measure.dirac 2) (1 / (α ^ 2 + α + 1)) (α / (α ^ 2 + α + 1))
      (α ^ 2 / (α ^ 2 + α + 1)) (κ := 3) X = X) :
    let S := α ^ 2 + α + 1
    let y1 := Real.sqrt (X 0 0)
    let y2 := Real.sqrt (X 0 1)
    y1 ∈ Icc (1 / S) 1 ∧ y2 ∈ Icc (1 / S) 1 ∧
      X 0 0 = y1 ^ 2 ∧ X 0 1 = y2 ^ 2 ∧
      X 1 0 = ((y1 - 1 / S) / α) ^ 2 ∧ X 1 1 = ((y2 - 1 / S) / α) ^ 2 ∧
      y1 = k3sF1 α y1 y2 ∧ y2 = k3sF2 α y1 y2 := by
  intro S y1 y2
  let pm1 : ℝ := 1 / S; let p0 : ℝ := α / S; let p1 : ℝ := α ^ 2 / S
  have hS : 0 < S := by dsimp [S]; positivity
  have hS_ne : S ≠ 0 := hS.ne'; have hα_ne : α ≠ 0 := hα.ne'
  have hpm1 : 0 ≤ pm1 := by dsimp [pm1]; positivity
  have hp0 : 0 ≤ p0 := by dsimp [p0]; positivity
  have hp1 : 0 ≤ p1 := by dsimp [p1]; positivity
  have hsum : pm1 + p0 + p1 = 1 := by dsimp [pm1, p0, p1, S]; field_simp; ring
  have hGp : ∀ t : ℝ, TauCeti.Probability.pgf id (Measure.dirac 2) t = t ^ 2 := fun t ↦ by
    simp [TauCeti.Probability.pgf_def]
  let Y : Matrix (Fin 2) (Fin 2) ℝ := matG (Measure.dirac 2) pm1 p0 p1 (κ := 3) X
  have hYS : Y ∈ matS 3 := matG_mapsTo (Measure.dirac 2) hpm1 hp0 hp1 hsum 3 hXS
  have hX_eq_GY : X = matG (Measure.dirac 2) pm1 p0 p1 (κ := 3) Y := by
    rw [← hXfix]; dsimp only [Y, pm1, p0, p1, S]; rfl
  let u0 : ℝ := 1 - p1 * Y 0 1 - p0 * Y 0 0
  let v0 : ℝ := p0 + pm1 - p0 * Y 0 1 - pm1 * Y 0 0
  let u1 : ℝ := 1 - p1 * Y 1 1 - p0 * Y 1 0
  let v1 : ℝ := p0 + pm1 - p0 * Y 1 1 - pm1 * Y 1 0
  have hu0_nonneg : 0 ≤ u0 := by
    have h00 := (hYS 0 0).2; have h01 := (hYS 0 1).2; dsimp [u0]; nlinarith
  have hv0_nonneg : 0 ≤ v0 := by
    have h00 := (hYS 0 0).2; have h01 := (hYS 0 1).2; dsimp [v0]; nlinarith
  have hu1_nonneg : 0 ≤ u1 := by
    have h10 := (hYS 1 0).2; have h11 := (hYS 1 1).2; dsimp [u1]; nlinarith
  have hv1_nonneg : 0 ≤ v1 := by
    have h10 := (hYS 1 0).2; have h11 := (hYS 1 1).2; dsimp [v1]; nlinarith
  have hX00 : X 0 0 = u0 ^ 2 := by
    simpa [matG_entry_eq_kappa3f _ hsum, kappa3f1_def, hGp, u0] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hX_eq_GY
  have hX01 : X 0 1 = u1 ^ 2 := by
    simpa [matG_entry_eq_kappa3f _ hsum, kappa3f1_def, hGp, u1] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hX_eq_GY
  have hX10 : X 1 0 = v0 ^ 2 := by
    simpa [matG_entry_eq_kappa3f _ hsum, kappa3f2_def, hGp, v0] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hX_eq_GY
  have hX11 : X 1 1 = v1 ^ 2 := by
    simpa [matG_entry_eq_kappa3f _ hsum, kappa3f2_def, hGp, v1] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hX_eq_GY
  have hy1_eq : y1 = u0 := by dsimp [y1]; rw [hX00, Real.sqrt_sq hu0_nonneg]
  have hy2_eq : y2 = u1 := by dsimp [y2]; rw [hX01, Real.sqrt_sq hu1_nonneg]
  have hv0_eq : v0 = (y1 - pm1) / α := by
    rw [hy1_eq]; dsimp [u0, v0, pm1, p0, p1]; field_simp; ring
  have hv1_eq : v1 = (y2 - pm1) / α := by
    rw [hy2_eq]; dsimp [u1, v1, pm1, p0, p1]; field_simp; ring
  have hy1_mem : y1 ∈ Icc pm1 1 := by
    have h00 := (hYS 0 0).1; have h01 := (hYS 0 1).1
    refine ⟨?_, by rw [hy1_eq]; dsimp [u0]; nlinarith⟩
    have heq : α * v0 = y1 - pm1 := by rw [hv0_eq]; field_simp
    linarith [mul_nonneg hα.le hv0_nonneg, heq]
  have hy2_mem : y2 ∈ Icc pm1 1 := by
    have h10 := (hYS 1 0).1; have h11 := (hYS 1 1).1
    refine ⟨?_, by rw [hy2_eq]; dsimp [u1]; nlinarith⟩
    have heq : α * v1 = y2 - pm1 := by rw [hv1_eq]; field_simp
    linarith [mul_nonneg hα.le hv1_nonneg, heq]
  have hX00_sq : X 0 0 = y1 ^ 2 := by rw [hX00, hy1_eq]
  have hX01_sq : X 0 1 = y2 ^ 2 := by rw [hX01, hy2_eq]
  have hX10_sq : X 1 0 = ((y1 - pm1) / α) ^ 2 := by rw [hX10, hv0_eq]
  have hX11_sq : X 1 1 = ((y2 - pm1) / α) ^ 2 := by rw [hX11, hv1_eq]
  have hY00 : Y 0 0 = (1 - α ^ 2 * y2 ^ 2 / S - α * y1 ^ 2 / S) ^ 2 := by
    simp only [Y, matG_entry_eq_kappa3f _ hsum, Fin.isValue, ↓reduceIte, kappa3f1_def, hGp,
      hX00_sq, hX01_sq]; congr 1; dsimp [p0, p1]; ring
  have hY01 : Y 0 1 = (1 - (y2 - 1 / S) ^ 2 / S - (y1 - 1 / S) ^ 2 / (α * S)) ^ 2 := by
    simp only [Y, matG_entry_eq_kappa3f _ hsum, Fin.isValue, ↓reduceIte, kappa3f1_def, hGp,
      hX10_sq, hX11_sq]; congr 1; dsimp [pm1, p0, p1]; field_simp
  have hY10 : Y 1 0 = (1 - α ^ 2 / S - α * y2 ^ 2 / S - y1 ^ 2 / S) ^ 2 := by
    simp only [Y, matG_entry_eq_kappa3f _ hsum, Fin.isValue, one_ne_zero, ↓reduceIte, kappa3f2_def,
      hGp, hX00_sq, hX01_sq]; congr 1; dsimp [pm1, p0, S]; field_simp; ring
  have hY11 : Y 1 1 = (1 - α ^ 2 / S - (y2 - 1 / S) ^ 2 / (α * S) -
      (y1 - 1 / S) ^ 2 / (α ^ 2 * S)) ^ 2 := by
    simp only [Y, matG_entry_eq_kappa3f _ hsum, Fin.isValue, one_ne_zero, ↓reduceIte, kappa3f2_def,
      hGp, hX10_sq, hX11_sq]; congr 1; dsimp [pm1, p0, S]; field_simp; ring
  have hy1_fix : y1 = k3sF1 α y1 y2 := by
    conv_lhs => rw [hy1_eq]; dsimp only [u0, p0, p1]; rw [hY00, hY01]
    rfl
  have hy2_fix : y2 = k3sF2 α y1 y2 := by
    conv_lhs => rw [hy2_eq]; dsimp only [u1, p0, p1]; rw [hY10, hY11]
    rfl
  exact ⟨hy1_mem, hy2_mem, hX00_sq, hX01_sq, hX10_sq, hX11_sq, hy1_fix, hy2_fix⟩
end ReducedSystem

/-! ### 2. Component Lipschitz estimates (`\eqref{intermediate_1}`–`\eqref{intermediate_2}`) -/

section ContractionEstimates

private lemma abs_sq_sub_sq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ 2 - b ^ 2| = (a + b) * |a - b| := by
  rw [show a ^ 2 - b ^ 2 = (a + b) * (a - b) by ring, abs_mul, abs_of_nonneg (add_nonneg ha hb)]

private lemma k3sF_diff_le {α y1 y2 z1 z2 : ℝ} (hα : 0 < α)
    (hy1 : y1 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) (hy2 : y2 ∈ Icc (1 / (α ^ 2 + α + 1)) 1)
    (hz1 : z1 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) (hz2 : z2 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) :
    let S := α ^ 2 + α + 1
    let A := (y2 - 1 / S) ^ 2 / S + (z2 - 1 / S) ^ 2 / S +
      (y1 - 1 / S) ^ 2 / (α * S) + (z1 - 1 / S) ^ 2 / (α * S)
    let B := α ^ 2 * y2 ^ 2 / S + α ^ 2 * z2 ^ 2 / S + α * y1 ^ 2 / S + α * z1 ^ 2 / S
    |k3sF1 α y1 y2 - k3sF1 α z1 z2| ≤
      |y2 - z2| * (α ^ 2 / S ^ 2 * (y2 + z2 - 2 / S) * (2 - A) +
          α ^ 3 / S ^ 2 * (y2 + z2) * (2 - B)) +
        |y1 - z1| * (α / S ^ 2 * (y1 + z1 - 2 / S) * (2 - A) +
          α ^ 2 / S ^ 2 * (y1 + z1) * (2 - B)) ∧
    |k3sF2 α y1 y2 - k3sF2 α z1 z2| ≤
      |y2 - z2| * (α / S ^ 2 * (y2 + z2 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
          α ^ 2 / S ^ 2 * (y2 + z2) * (2 - 2 * α ^ 2 / S - B / α)) +
        |y1 - z1| * (1 / S ^ 2 * (y1 + z1 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
          α / S ^ 2 * (y1 + z1) * (2 - 2 * α ^ 2 / S - B / α)) := by
  intro S A B
  have hS : 0 < S := by dsimp [S]; positivity
  have hS_ne : S ≠ 0 := hS.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  have hS_ge1 : 1 ≤ S := by dsimp [S]; nlinarith
  have hw_le : ∀ w ∈ Icc (1 / S) 1, 0 ≤ (w - 1 / S) / α ∧ (w - 1 / S) / α ≤ 1 := fun w hw ↦ by
    have h0 : 0 ≤ w - 1 / S := sub_nonneg.mpr hw.1
    have h1 : w - 1 / S ≤ α := by
      have hm : 1 - 1 / S = α * ((α + 1) / S) := by dsimp [S]; field_simp; ring
      have hdiv : (α + 1) / S ≤ 1 := by rw [div_le_one hS]; dsimp [S]; nlinarith
      calc w - 1 / S ≤ 1 - 1 / S := by linarith [hw.2]
        _ = α * ((α + 1) / S) := hm
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hdiv hα.le
        _ = α := mul_one α
    exact ⟨div_nonneg h0 hα.le, (div_le_one hα).mpr h1⟩
  have hw_sq : ∀ w ∈ Icc (1 / S) 1, 0 ≤ w - 1 / S ∧ (w - 1 / S) ^ 2 ≤ α ^ 2 := fun w hw ↦ by
    obtain ⟨h0, h1⟩ := hw_le w hw
    have hsq : ((w - 1 / S) / α) ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    rw [div_pow, div_le_one (sq_pos_of_pos hα)] at hsq
    exact ⟨sub_nonneg.mpr hw.1, hsq⟩
  have hy1_sq := hw_sq y1 hy1; have hy2_sq := hw_sq y2 hy2
  have hz1_sq := hw_sq z1 hz1; have hz2_sq := hw_sq z2 hz2
  have hw01 : ∀ w ∈ Icc (1 / S) 1, 0 ≤ w ∧ w ^ 2 ≤ 1 := fun w hw ↦
    ⟨le_trans (by positivity) hw.1, pow_le_one₀ (le_trans (by positivity) hw.1) hw.2⟩
  have hy1_01 := hw01 y1 hy1; have hy2_01 := hw01 y2 hy2
  have hz1_01 := hw01 z1 hz1; have hz2_01 := hw01 z2 hz2
  let u1 : ℝ → ℝ → ℝ := fun w1 w2 ↦ 1 - (w2 - 1 / S) ^ 2 / S - (w1 - 1 / S) ^ 2 / (α * S)
  let v1 : ℝ → ℝ → ℝ := fun w1 w2 ↦ 1 - α ^ 2 * w2 ^ 2 / S - α * w1 ^ 2 / S
  let u2 : ℝ → ℝ → ℝ := fun w1 w2 ↦
    1 - α ^ 2 / S - (w2 - 1 / S) ^ 2 / (α * S) - (w1 - 1 / S) ^ 2 / (α ^ 2 * S)
  let v2 : ℝ → ℝ → ℝ := fun w1 w2 ↦ 1 - α ^ 2 / S - α * w2 ^ 2 / S - w1 ^ 2 / S
  have hu1_0 : ∀ {w1 w2}, (w1 - 1 / S) ^ 2 ≤ α ^ 2 → (w2 - 1 / S) ^ 2 ≤ α ^ 2 → 0 ≤ u1 w1 w2 := by
    intro w1 w2 hw1 hw2
    dsimp [u1]
    have h1 : (w2 - 1 / S) ^ 2 / S ≤ α ^ 2 / S := div_le_div_of_nonneg_right hw2 hS.le
    have h2 : (w1 - 1 / S) ^ 2 / (α * S) ≤ α ^ 2 / (α * S) :=
      div_le_div_of_nonneg_right hw1 (by positivity)
    have hsum_le : α ^ 2 / S + α ^ 2 / (α * S) ≤ 1 := by
      have heq : α ^ 2 / S + α ^ 2 / (α * S) = (α ^ 2 + α) / S := by field_simp
      rw [heq, div_le_one hS]; dsimp [S]; linarith
    linarith
  have hv1_0 : ∀ {w1 w2}, w1 ^ 2 ≤ 1 → w2 ^ 2 ≤ 1 → 0 ≤ v1 w1 w2 := by
    intro w1 w2 hw1 hw2
    dsimp [v1]
    have h1 : α ^ 2 * w2 ^ 2 / S ≤ α ^ 2 / S :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg α) hw2) hS.le
    have h2 : α * w1 ^ 2 / S ≤ α / S :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hα.le hw1) hS.le
    have hsum_le : α ^ 2 / S + α / S ≤ 1 := by
      rw [← add_div, div_le_one hS]; dsimp [S]; linarith
    linarith
  have hu2_0 : ∀ {w1 w2}, (w1 - 1 / S) ^ 2 ≤ α ^ 2 → (w2 - 1 / S) ^ 2 ≤ α ^ 2 → 0 ≤ u2 w1 w2 := by
    intro w1 w2 hw1 hw2
    dsimp [u2]
    have h1 : (w2 - 1 / S) ^ 2 / (α * S) ≤ α / S := by
      rw [div_le_div_iff₀ (by positivity) hS]
      nlinarith [mul_le_mul_of_nonneg_right hw2 hS.le]
    have h2 : (w1 - 1 / S) ^ 2 / (α ^ 2 * S) ≤ 1 / S := by
      rw [div_le_div_iff₀ (by positivity) hS]
      nlinarith [mul_le_mul_of_nonneg_right hw1 hS.le]
    have hsum_eq : α ^ 2 / S + α / S + 1 / S = 1 := by dsimp [S]; field_simp
    linarith
  have hv2_0 : ∀ {w1 w2}, w1 ^ 2 ≤ 1 → w2 ^ 2 ≤ 1 → 0 ≤ v2 w1 w2 := by
    intro w1 w2 hw1 hw2
    dsimp [v2]
    have h1 : α * w2 ^ 2 / S ≤ α / S :=
      div_le_div_of_nonneg_right (mul_le_of_le_one_right hα.le hw2) hS.le
    have h2 : w1 ^ 2 / S ≤ 1 / S := div_le_div_of_nonneg_right hw1 hS.le
    have hsum_eq : α ^ 2 / S + α / S + 1 / S = 1 := by dsimp [S]; field_simp
    linarith
  have hu1y := hu1_0 hy1_sq.2 hy2_sq.2; have hu1z := hu1_0 hz1_sq.2 hz2_sq.2
  have hv1y := hv1_0 hy1_01.2 hy2_01.2; have hv1z := hv1_0 hz1_01.2 hz2_01.2
  have hu2y := hu2_0 hy1_sq.2 hy2_sq.2; have hu2z := hu2_0 hz1_sq.2 hz2_sq.2
  have hv2y := hv2_0 hy1_01.2 hy2_01.2; have hv2z := hv2_0 hz1_01.2 hz2_01.2
  have hu1_sum : u1 y1 y2 + u1 z1 z2 = 2 - A := by dsimp [u1, A]; ring
  have hv1_sum : v1 y1 y2 + v1 z1 z2 = 2 - B := by dsimp [v1, B]; ring
  have hu2_sum : u2 y1 y2 + u2 z1 z2 = 2 - 2 * α ^ 2 / S - A / α := by
    dsimp [u2, A]; field_simp; ring
  have hv2_sum : v2 y1 y2 + v2 z1 z2 = 2 - 2 * α ^ 2 / S - B / α := by
    dsimp [v2, B]; field_simp; ring
  have hy2z2_s : 0 ≤ y2 + z2 - 2 / S := by
    rw [show (2 : ℝ) / S = 1 / S + 1 / S by ring]; linarith [hy2.1, hz2.1]
  have hy1z1_s : 0 ≤ y1 + z1 - 2 / S := by
    rw [show (2 : ℝ) / S = 1 / S + 1 / S by ring]; linarith [hy1.1, hz1.1]
  have hy2z2_0 : 0 ≤ y2 + z2 := add_nonneg hy2_01.1 hz2_01.1
  have hy1z1_0 : 0 ≤ y1 + z1 := add_nonneg hy1_01.1 hz1_01.1
  have hdu1 : |u1 y1 y2 - u1 z1 z2| ≤
      (y2 + z2 - 2 / S) / S * |y2 - z2| + (y1 + z1 - 2 / S) / (α * S) * |y1 - z1| := by
    have heq : u1 y1 y2 - u1 z1 z2 =
        -((y2 + z2 - 2 / S) / S * (y2 - z2)) + -((y1 + z1 - 2 / S) / (α * S) * (y1 - z1)) := by
      dsimp [u1]; ring
    rw [heq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hy2z2_s hS.le),
      abs_of_nonneg (div_nonneg hy1z1_s (by positivity))]
  have hdv1 : |v1 y1 y2 - v1 z1 z2| ≤
      α ^ 2 * (y2 + z2) / S * |y2 - z2| + α * (y1 + z1) / S * |y1 - z1| := by
    have heq : v1 y1 y2 - v1 z1 z2 =
        -(α ^ 2 * (y2 + z2) / S * (y2 - z2)) + -(α * (y1 + z1) / S * (y1 - z1)) := by
      dsimp [v1]; ring
    rw [heq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg α) hy2z2_0) hS.le),
      abs_of_nonneg (div_nonneg (mul_nonneg hα.le hy1z1_0) hS.le)]
  have hdu2 : |u2 y1 y2 - u2 z1 z2| ≤
      (y2 + z2 - 2 / S) / (α * S) * |y2 - z2| + (y1 + z1 - 2 / S) / (α ^ 2 * S) * |y1 - z1| := by
    have heq : u2 y1 y2 - u2 z1 z2 =
        -((y2 + z2 - 2 / S) / (α * S) * (y2 - z2)) +
          -((y1 + z1 - 2 / S) / (α ^ 2 * S) * (y1 - z1)) := by
      dsimp [u2]; ring
    rw [heq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_nonneg (div_nonneg hy2z2_s (by positivity)),
      abs_of_nonneg (div_nonneg hy1z1_s (by positivity))]
  have hdv2 : |v2 y1 y2 - v2 z1 z2| ≤
      α * (y2 + z2) / S * |y2 - z2| + (y1 + z1) / S * |y1 - z1| := by
    have heq : v2 y1 y2 - v2 z1 z2 =
        -(α * (y2 + z2) / S * (y2 - z2)) + -((y1 + z1) / S * (y1 - z1)) := by
      dsimp [v2]; ring
    rw [heq]
    refine (abs_add_le _ _).trans_eq ?_
    rw [abs_neg, abs_neg, abs_mul, abs_mul,
      abs_of_nonneg (div_nonneg (mul_nonneg hα.le hy2z2_0) hS.le),
      abs_of_nonneg (div_nonneg hy1z1_0 hS.le)]
  constructor
  · have hdiff1 : k3sF1 α y1 y2 - k3sF1 α z1 z2 =
        -(α ^ 2 / S * (u1 y1 y2 ^ 2 - u1 z1 z2 ^ 2)) +
          -(α / S * (v1 y1 y2 ^ 2 - v1 z1 z2 ^ 2)) := by
      dsimp [k3sF1, u1, v1]; ring
    rw [hdiff1]
    have htri : |-(α ^ 2 / S * (u1 y1 y2 ^ 2 - u1 z1 z2 ^ 2)) +
          -(α / S * (v1 y1 y2 ^ 2 - v1 z1 z2 ^ 2))| ≤
        (α ^ 2 / S) * ((2 - A) * |u1 y1 y2 - u1 z1 z2|) +
          (α / S) * ((2 - B) * |v1 y1 y2 - v1 z1 z2|) := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (sq_nonneg α) hS.le),
        abs_of_nonneg (div_nonneg hα.le hS.le),
        abs_sq_sub_sq_of_nonneg hu1y hu1z, abs_sq_sub_sq_of_nonneg hv1y hv1z, hu1_sum, hv1_sum]
    have hu1_sum0 : 0 ≤ 2 - A := hu1_sum ▸ add_nonneg hu1y hu1z
    have hv1_sum0 : 0 ≤ 2 - B := hv1_sum ▸ add_nonneg hv1y hv1z
    have hmul := add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu1 hu1_sum0)
        (div_nonneg (sq_nonneg α) hS.le))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdv1 hv1_sum0)
        (div_nonneg hα.le hS.le))
    refine (htri.trans hmul).trans_eq ?_
    field_simp; ring
  · have hdiff2 : k3sF2 α y1 y2 - k3sF2 α z1 z2 =
        -(α ^ 2 / S * (u2 y1 y2 ^ 2 - u2 z1 z2 ^ 2)) +
          -(α / S * (v2 y1 y2 ^ 2 - v2 z1 z2 ^ 2)) := by
      dsimp [k3sF2, u2, v2]; ring
    rw [hdiff2]
    have htri : |-(α ^ 2 / S * (u2 y1 y2 ^ 2 - u2 z1 z2 ^ 2)) +
          -(α / S * (v2 y1 y2 ^ 2 - v2 z1 z2 ^ 2))| ≤
        (α ^ 2 / S) * ((2 - 2 * α ^ 2 / S - A / α) * |u2 y1 y2 - u2 z1 z2|) +
          (α / S) * ((2 - 2 * α ^ 2 / S - B / α) * |v2 y1 y2 - v2 z1 z2|) := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_neg, abs_neg, abs_mul, abs_mul,
        abs_of_nonneg (div_nonneg (sq_nonneg α) hS.le),
        abs_of_nonneg (div_nonneg hα.le hS.le),
        abs_sq_sub_sq_of_nonneg hu2y hu2z, abs_sq_sub_sq_of_nonneg hv2y hv2z, hu2_sum, hv2_sum]
    have hu2_sum0 : 0 ≤ 2 - 2 * α ^ 2 / S - A / α := hu2_sum ▸ add_nonneg hu2y hu2z
    have hv2_sum0 : 0 ≤ 2 - 2 * α ^ 2 / S - B / α := hv2_sum ▸ add_nonneg hv2y hv2z
    have hmul := add_le_add
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu2 hu2_sum0)
        (div_nonneg (sq_nonneg α) hS.le))
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdv2 hv2_sum0)
        (div_nonneg hα.le hS.le))
    refine (htri.trans hmul).trans_eq ?_
    field_simp; ring

end ContractionEstimates

/-! ### 3. Polynomial positivity on `[0, 0.242915)` and `(2.57162, ∞)` -/

section PolynomialPositivity

private def k3sP1 (α : ℝ) : ℝ :=
  1 + α - 13 * α ^ 2 - 26 * α ^ 3 - 27 * α ^ 4 - 13 * α ^ 5 +
    5 * α ^ 6 + 14 * α ^ 7 + 11 * α ^ 8 + 5 * α ^ 9 + α ^ 10

private def k3sQ0 (α : ℝ) : ℝ :=
  1 + 9 * α + 27 * α ^ 2 + (341 / 8) * α ^ 3 + (217 / 4) * α ^ 4 +
    (91 / 2) * α ^ 5 + (71 / 2) * α ^ 6 + (33 / 2) * α ^ 7 +
    (33 / 4) * α ^ 8 + (13 / 8) * α ^ 9 + α ^ 10

private def k3sQ2 (α : ℝ) : ℝ :=
  1 + 5 * α + 11 * α ^ 2 + (11 / 8) * α ^ 3 - (17 / 4) * α ^ 4 -
    (23 / 2) * α ^ 5 - (11 / 2) * α ^ 6 + (7 / 2) * α ^ 7 +
    (23 / 4) * α ^ 8 + (35 / 8) * α ^ 9 + α ^ 10

private lemma k3sP1_pos_of_lt_r1 {α : ℝ} (hα : 0 ≤ α) (hlt : α < 242915 / 1000000) :
    0 < k3sP1 α := by
  by_cases hsmall : α ≤ 1 / 20
  · have hp : ∀ k : ℕ, α ^ k ≤ (1 / 20 : ℝ) ^ k := fun k ↦ pow_le_pow_left₀ hα hsmall k
    have ha2 := hp 2; have ha3 := hp 3; have ha4 := hp 4; have ha5 := hp 5
    have htail : 0 ≤ 5 * α ^ 6 + 14 * α ^ 7 + 11 * α ^ 8 + 5 * α ^ 9 + α ^ 10 := by positivity
    dsimp [k3sP1]; linarith
  · push Not at hsmall
    let dp : ℝ → ℝ := fun x ↦
      1 - 26 * x - 78 * x ^ 2 - 108 * x ^ 3 - 65 * x ^ 4 +
        30 * x ^ 5 + 98 * x ^ 6 + 88 * x ^ 7 + 45 * x ^ 8 + 10 * x ^ 9
    have hderiv : ∀ x : ℝ, HasDerivAt k3sP1 (dp x) x := fun x ↦ by
      have hp := (((((((((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).sub
        ((hasDerivAt_pow 2 x).const_mul 13)).sub
        ((hasDerivAt_pow 3 x).const_mul 26)).sub
        ((hasDerivAt_pow 4 x).const_mul 27)).sub
        ((hasDerivAt_pow 5 x).const_mul 13)).add
        ((hasDerivAt_pow 6 x).const_mul 5)).add
        ((hasDerivAt_pow 7 x).const_mul 14)).add
        ((hasDerivAt_pow 8 x).const_mul 11)).add
        ((hasDerivAt_pow 9 x).const_mul 5)).add
        (hasDerivAt_pow 10 x))
      refine hp.congr_deriv ?_
      dsimp [dp]; ring
    have hdp_nonpos : ∀ x ∈ Ioo (1 / 20 : ℝ) (242915 / 1000000), deriv k3sP1 x ≤ 0 := by
      intro x hx; rw [(hderiv x).deriv]
      have hx0 : 0 ≤ x := by linarith [hx.1]
      have hx_up : x ≤ 1 / 4 := by linarith [hx.2]
      have h2 : (1 / 20 : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) hx.1.le 2
      have hpow : ∀ k : ℕ, x ^ k ≤ (1 / 4 : ℝ) ^ k := fun k ↦ pow_le_pow_left₀ hx0 hx_up k
      have h5 := hpow 5; have h6 := hpow 6; have h7 := hpow 7; have h8 := hpow 8; have h9 := hpow 9
      have hneg : 0 ≤ 108 * x ^ 3 + 65 * x ^ 4 := by positivity
      dsimp [dp]; linarith [hx.1]
    have hanti : AntitoneOn k3sP1 (Icc (1 / 20 : ℝ) (242915 / 1000000)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun x _ ↦ (hderiv x).differentiableAt.continuousAt.continuousWithinAt)
        (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
        (by rw [interior_Icc]; exact hdp_nonpos)
    have hval : (0 : ℝ) < k3sP1 (242915 / 1000000) := by dsimp [k3sP1]; norm_num
    have hle := hanti ⟨hsmall.le, hlt.le⟩ ⟨by norm_num, le_rfl⟩ hlt.le
    linarith

private lemma k3s_high_polys_pos {α : ℝ} (hgt : 257162 / 100000 < α) :
    0 < k3sP1 α ∧ 0 < k3sQ0 α ∧ 0 < k3sQ2 α := by
  have hα : 0 < α := by linarith
  let u : ℝ := α - 5 / 2
  have hu : 0 < u := by dsimp [u]; linarith
  have hP1_id : k3sP1 α =
      53608759 / 1024 + (23372783 / 128) * u + (72220677 / 256) * u ^ 2 +
        (2044257 / 8) * u ^ 3 + (4825811 / 32) * u ^ 4 + (242973 / 4) * u ^ 5 +
        (135525 / 8) * u ^ 6 + 3234 * u ^ 7 + (1619 / 4) * u ^ 8 + 30 * u ^ 9 + u ^ 10 := by
    dsimp [k3sP1, u]; ring
  have hQ2_id : k3sQ2 α =
      141754271 / 4096 + (259353555 / 2048) * u + (13191789 / 64) * u ^ 2 +
        (25179611 / 128) * u ^ 3 + (15625681 / 128) * u ^ 4 + (3298509 / 64) * u ^ 5 +
        (240117 / 16) * u ^ 6 + (23823 / 8) * u ^ 7 + (6167 / 16) * u ^ 8 +
        (235 / 8) * u ^ 9 + u ^ 10 := by
    dsimp [k3sQ2, u]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hP1_id]; positivity
  · dsimp [k3sQ0]; positivity
  · rw [hQ2_id]; positivity

end PolynomialPositivity

/-! ### 4. `Theorem~\ref{thm:kappa=3_special}` part `(1)` -/

section MainTheorem

private lemma k3s_C1_eq {α : ℝ} (hα : α ≠ 0) :
    let S := α ^ 2 + α + 1
    let B_min := 2 * (α ^ 2 + α) / S ^ 3
    let C1 := α / S ^ 2 * (2 - 2 / S) * 2 +
      α ^ 2 / S ^ 2 * 2 * (2 - B_min) +
      1 / S ^ 2 * (2 - 2 / S) * (2 - 2 * α ^ 2 / S) +
      α / S ^ 2 * 2 * (2 - 2 * α ^ 2 / S - B_min / α)
    1 - C1 = k3sP1 α / S ^ 5 := by
  intro S B_min C1
  have hS_pos : 0 < S := by
    have : (α + 1 / 2) ^ 2 + 3 / 4 = α ^ 2 + α + 1 := by ring
    dsimp [S]; linarith [sq_nonneg (α + 1 / 2)]
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have h1 : 1 - C1 =
      (S ^ 5 - (α * (2 * S - 2) * 2 * S ^ 2 + α ^ 2 * 2 * (2 * S ^ 3 - 2 * (α ^ 2 + α)) +
        (2 * S - 2) * (2 * S - 2 * α ^ 2) * S +
        α * 2 * (2 * S ^ 3 - 2 * α ^ 2 * S ^ 2 - 2 * (α + 1)))) / S ^ 5 := by
    dsimp only [C1, B_min]; field_simp
  rw [h1]; congr 1; dsimp only [S, k3sP1]; ring

private lemma k3s_C2_raw_le {α u2 : ℝ} (hα : 0 < α) (hu2_0 : 0 ≤ u2) (hu2_2 : u2 ≤ 2) :
    let S := α ^ 2 + α + 1
    let B_lb := α ^ 2 * u2 ^ 2 / (2 * S) + 2 * α / S ^ 3
    let C2 := α ^ 2 / S ^ 2 * (u2 - 2 / S) * 2 +
      α ^ 3 / S ^ 2 * u2 * (2 - B_lb) +
      α / S ^ 2 * (u2 - 2 / S) * (2 - 2 * α ^ 2 / S) +
      α ^ 2 / S ^ 2 * u2 * (2 - 2 * α ^ 2 / S - B_lb / α)
    S ^ 5 * (1 - C2) ≥ min (k3sQ0 α) (k3sQ2 α) := by
  intro S B_lb C2
  have hS : 0 < S := by dsimp [S]; positivity
  have hS_ne : S ≠ 0 := hS.ne'
  have hα_ne : α ≠ 0 := hα.ne'
  let k0 : ℝ := -4 * α ^ 2 * S ^ 2 - 4 * α * (α + 1) * S
  let k1 : ℝ := 2 * α ^ 2 * S ^ 3 + 2 * α ^ 3 * (S ^ 3 - α) +
    2 * α * (α + 1) * S ^ 2 + 2 * α ^ 2 * ((α + 1) * S ^ 2 - 1)
  let k3 : ℝ := (1 / 2) * (α ^ 5 + α ^ 3) * S ^ 2
  have hk3 : 0 ≤ k3 := by dsimp [k3]; positivity
  have hC2_id : S ^ 5 * C2 = k0 + k1 * u2 - k3 * u2 ^ 3 := by
    dsimp [C2, B_lb, k0, k1, k3, S]; field_simp; ring
  have hcubic : (27 / 4 : ℝ) * u2 - 27 / 4 ≤ u2 ^ 3 := by
    have hsq : 0 ≤ (u2 - 3 / 2) ^ 2 * (u2 + 3) := by positivity
    linarith
  let A : ℝ := k0 + 27 / 4 * k3
  let B : ℝ := k1 - 27 / 4 * k3
  have hlin : S ^ 5 * C2 ≤ A + B * u2 := by
    have hmul := mul_le_mul_of_nonneg_left hcubic hk3
    have hlin' : k0 + k1 * u2 - k3 * u2 ^ 3 ≤ A + B * u2 := by
      dsimp [A, B]; linarith [hmul]
    rwa [hC2_id]
  have hQ0_id : S ^ 5 - A = k3sQ0 α := by dsimp [A, k0, k3, k3sQ0, S]; ring
  have hQ2_id : S ^ 5 - (A + B * 2) = k3sQ2 α := by
    dsimp [A, B, k0, k1, k3, k3sQ2, S]; ring
  have hmax : A + B * u2 ≤ max A (A + B * 2) := by
    rcases le_total B 0 with hneg | hpos
    · calc A + B * u2 ≤ A + 0 := add_le_add_right (mul_nonpos_of_nonpos_of_nonneg hneg hu2_0) A
        _ = A := add_zero A
        _ ≤ max A (A + B * 2) := le_max_left A (A + B * 2)
    · calc A + B * u2 ≤ A + B * 2 := add_le_add_right (mul_le_mul_of_nonneg_left hu2_2 hpos) A
        _ ≤ max A (A + B * 2) := le_max_right A (A + B * 2)
  rw [ge_iff_le, min_le_iff]
  rcases max_cases A (A + B * 2) with ⟨h, _⟩ | ⟨h, _⟩
  · left; rw [h] at hmax; rw [← hQ0_id]; linarith
  · right; rw [h] at hmax; rw [← hQ2_id]; linarith

private lemma k3s_AB_bounds {α y1 y2 z1 z2 : ℝ} (hα : 0 < α)
    (hy1 : y1 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) (hy2 : y2 ∈ Icc (1 / (α ^ 2 + α + 1)) 1)
    (hz1 : z1 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) (hz2 : z2 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) :
    let S := α ^ 2 + α + 1
    let A := (y2 - 1 / S) ^ 2 / S + (z2 - 1 / S) ^ 2 / S +
      (y1 - 1 / S) ^ 2 / (α * S) + (z1 - 1 / S) ^ 2 / (α * S)
    let B := α ^ 2 * y2 ^ 2 / S + α ^ 2 * z2 ^ 2 / S + α * y1 ^ 2 / S + α * z1 ^ 2 / S
    0 ≤ A ∧ A ≤ 2 ∧ 2 * (α ^ 2 + α) / S ^ 3 ≤ B ∧ B ≤ 2 ∧
      0 ≤ 2 - 2 * α ^ 2 / S - A / α ∧ 0 ≤ 2 - 2 * α ^ 2 / S - B / α := by
  intro S A B
  have hS : 0 < S := by dsimp [S]; positivity
  have hS_ne : S ≠ 0 := hS.ne'; have hα_ne : α ≠ 0 := hα.ne'
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hB1_ge : 2 * (α ^ 2 + α) / S ^ 3 ≤ B := by
    have hy1s : 1 / S ^ 2 ≤ y1 ^ 2 := by simpa using pow_le_pow_left₀ (by positivity) hy1.1 2
    have hz1s : 1 / S ^ 2 ≤ z1 ^ 2 := by simpa using pow_le_pow_left₀ (by positivity) hz1.1 2
    have hy2s : 1 / S ^ 2 ≤ y2 ^ 2 := by simpa using pow_le_pow_left₀ (by positivity) hy2.1 2
    have hz2s : 1 / S ^ 2 ≤ z2 ^ 2 := by simpa using pow_le_pow_left₀ (by positivity) hz2.1 2
    have h1 := mul_le_mul_of_nonneg_left (add_le_add hy2s hz2s) (div_nonneg (sq_nonneg α) hS.le)
    have h2 := mul_le_mul_of_nonneg_left (add_le_add hy1s hz1s) (div_nonneg hα.le hS.le)
    have heq1 : 2 * (α ^ 2 + α) / S ^ 3 =
        α ^ 2 / S * (1 / S ^ 2 + 1 / S ^ 2) + α / S * (1 / S ^ 2 + 1 / S ^ 2) := by
      field_simp; ring
    have heq2 : α ^ 2 / S * (y2 ^ 2 + z2 ^ 2) + α / S * (y1 ^ 2 + z1 ^ 2) =
        α ^ 2 * y2 ^ 2 / S + α ^ 2 * z2 ^ 2 / S + α * y1 ^ 2 / S + α * z1 ^ 2 / S := by ring
    dsimp [B]; linarith [add_le_add h1 h2, heq1, heq2]
  have hsq : ∀ w ∈ Icc (1 / S) 1, (w - 1 / S) ^ 2 ≤ α ^ 2 := fun w hw ↦ by
    have hm : 1 - 1 / S = α * ((α + 1) / S) := by dsimp [S]; field_simp; ring
    have hdiv : (α + 1) / S ≤ 1 := by rw [div_le_one hS]; dsimp [S]; linarith [sq_nonneg α]
    exact pow_le_pow_left₀ (sub_nonneg.mpr hw.1)
      (by linarith [hw.2, hm, mul_le_of_le_one_right hα.le hdiv]) 2
  have hA_sum : A ≤ 2 * (α ^ 2 + α) / S := by
    have hb1 := div_le_div_of_nonneg_right (hsq y2 hy2) hS.le
    have hb2 := div_le_div_of_nonneg_right (hsq z2 hz2) hS.le
    have hb3 := div_le_div_of_nonneg_right (hsq y1 hy1) (mul_nonneg hα.le hS.le)
    have hb4 := div_le_div_of_nonneg_right (hsq z1 hz1) (mul_nonneg hα.le hS.le)
    have heq : 2 * (α ^ 2 / S + α ^ 2 / (α * S)) = 2 * (α ^ 2 + α) / S := by field_simp
    dsimp [A]; linarith
  have h2_le : 2 * (α ^ 2 + α) / S ≤ 2 := by rw [div_le_iff₀ hS]; dsimp [S]; linarith
  have hB_top : B ≤ 2 * (α ^ 2 + α) / S := by
    have hw : ∀ w ∈ Icc (1 / S) 1, w ^ 2 ≤ 1 := fun w hw ↦
      pow_le_one₀ (le_trans (by positivity) hw.1) hw.2
    have h1 := div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg α) (hw y2 hy2)) hS.le
    have h2 := div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg α) (hw z2 hz2)) hS.le
    have h3 := div_le_div_of_nonneg_right (mul_le_of_le_one_right hα.le (hw y1 hy1)) hS.le
    have h4 := div_le_div_of_nonneg_right (mul_le_of_le_one_right hα.le (hw z1 hz1)) hS.le
    have heqB : α ^ 2 / S + α ^ 2 / S + α / S + α / S = 2 * (α ^ 2 + α) / S := by ring
    dsimp [B]; linarith
  have heq2 : 2 - 2 * α ^ 2 / S = 2 * (α + 1) / S := by dsimp [S]; field_simp; ring
  have heq_mul : 2 * (α + 1) / S * α = 2 * (α ^ 2 + α) / S := by ring
  have h2Aa_0 : 0 ≤ 2 - 2 * α ^ 2 / S - A / α := by
    have hle : A / α ≤ 2 * (α + 1) / S := by rw [div_le_iff₀ hα, heq_mul]; exact hA_sum
    linarith
  have h2Ba_0 : 0 ≤ 2 - 2 * α ^ 2 / S - B / α := by
    have hle : B / α ≤ 2 * (α + 1) / S := by rw [div_le_iff₀ hα, heq_mul]; exact hB_top
    linarith
  exact ⟨hA0, hA_sum.trans h2_le, hB1_ge, hB_top.trans h2_le, h2Aa_0, h2Ba_0⟩

private lemma k3s_C1_C2_lt_one {α y1 y2 z1 z2 : ℝ} (hα : 0 < α)
    (hdom : α < 242915 / 1000000 ∨ 257162 / 100000 < α)
    (hy1 : y1 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) (hy2 : y2 ∈ Icc (1 / (α ^ 2 + α + 1)) 1)
    (hz1 : z1 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) (hz2 : z2 ∈ Icc (1 / (α ^ 2 + α + 1)) 1) :
    let S := α ^ 2 + α + 1
    let A := (y2 - 1 / S) ^ 2 / S + (z2 - 1 / S) ^ 2 / S +
      (y1 - 1 / S) ^ 2 / (α * S) + (z1 - 1 / S) ^ 2 / (α * S)
    let B := α ^ 2 * y2 ^ 2 / S + α ^ 2 * z2 ^ 2 / S + α * y1 ^ 2 / S + α * z1 ^ 2 / S
    (α / S ^ 2 * (y1 + z1 - 2 / S) * (2 - A) + α ^ 2 / S ^ 2 * (y1 + z1) * (2 - B)) +
      (1 / S ^ 2 * (y1 + z1 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
        α / S ^ 2 * (y1 + z1) * (2 - 2 * α ^ 2 / S - B / α)) < 1 ∧
    (α ^ 2 / S ^ 2 * (y2 + z2 - 2 / S) * (2 - A) + α ^ 3 / S ^ 2 * (y2 + z2) * (2 - B)) +
      (α / S ^ 2 * (y2 + z2 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
        α ^ 2 / S ^ 2 * (y2 + z2) * (2 - 2 * α ^ 2 / S - B / α)) < 1 := by
  intro S A B
  have hS : 0 < S := by dsimp [S]; positivity
  have hα_ne : α ≠ 0 := hα.ne'
  obtain ⟨hA_nonneg, hA_top, hB1_ge, hB_2, h2Aa_0, h2Ba_0⟩ :=
    k3s_AB_bounds hα hy1 hy2 hz1 hz2
  change 0 ≤ A at hA_nonneg; change A ≤ 2 at hA_top
  change 2 * (α ^ 2 + α) / S ^ 3 ≤ B at hB1_ge; change B ≤ 2 at hB_2
  change 0 ≤ 2 - 2 * α ^ 2 / S - A / α at h2Aa_0
  change 0 ≤ 2 - 2 * α ^ 2 / S - B / α at h2Ba_0
  have hy1z1_le2 : y1 + z1 ≤ 2 := by linarith [hy1.2, hz1.2]
  have hy2z2_le2 : y2 + z2 ≤ 2 := by linarith [hy2.2, hz2.2]
  have hy1z1_ge : 0 ≤ y1 + z1 - 2 / S := by
    rw [show (2 : ℝ) / S = 1 / S + 1 / S by ring]; linarith [hy1.1, hz1.1]
  have hy2z2_ge : 0 ≤ y2 + z2 - 2 / S := by
    rw [show (2 : ℝ) / S = 1 / S + 1 / S by ring]; linarith [hy2.1, hz2.1]
  have hy2z2_0 : 0 ≤ y2 + z2 := by linarith [hy2.1, hz2.1, show (0 : ℝ) ≤ 1 / S by positivity]
  have h2mA : 2 - A ≤ 2 := by linarith
  have h2mB : 2 - B ≤ 2 - 2 * (α ^ 2 + α) / S ^ 3 := by linarith
  have h2mAa : 2 - 2 * α ^ 2 / S - A / α ≤ 2 - 2 * α ^ 2 / S := by
    have : 0 ≤ A / α := div_nonneg hA_nonneg hα.le; linarith
  have h2mBa : 2 - 2 * α ^ 2 / S - B / α ≤
      2 - 2 * α ^ 2 / S - (2 * (α ^ 2 + α) / S ^ 3) / α := by
    have : (2 * (α ^ 2 + α) / S ^ 3) / α ≤ B / α := div_le_div_of_nonneg_right hB1_ge hα.le
    linarith
  have hC1_gen : ∀ u : ℝ, 0 ≤ u - 2 / S → u ≤ 2 →
      0 ≤ (α / S ^ 2 * (u - 2 / S) * (2 - A) + α ^ 2 / S ^ 2 * u * (2 - B)) +
          (1 / S ^ 2 * (u - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
            α / S ^ 2 * u * (2 - 2 * α ^ 2 / S - B / α)) ∧
        (α / S ^ 2 * (u - 2 / S) * (2 - A) + α ^ 2 / S ^ 2 * u * (2 - B)) +
          (1 / S ^ 2 * (u - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
            α / S ^ 2 * u * (2 - 2 * α ^ 2 / S - B / α)) ≤
          α / S ^ 2 * (2 - 2 / S) * 2 +
            α ^ 2 / S ^ 2 * 2 * (2 - 2 * (α ^ 2 + α) / S ^ 3) +
            1 / S ^ 2 * (2 - 2 / S) * (2 - 2 * α ^ 2 / S) +
            α / S ^ 2 * 2 * (2 - 2 * α ^ 2 / S - (2 * (α ^ 2 + α) / S ^ 3) / α) := by
    intro u hu_ge hu_le2
    have hu0 : 0 ≤ u := by linarith [show (0 : ℝ) ≤ 2 / S by positivity]
    have hu_sub : u - 2 / S ≤ 2 - 2 / S := by linarith
    have hu_pos2 : 0 ≤ 2 - 2 / S := le_trans hu_ge hu_sub
    have m1 : 0 ≤ α / S ^ 2 * (u - 2 / S) * (2 - A) :=
      mul_nonneg (mul_nonneg (by positivity) hu_ge) (by linarith)
    have m2 : 0 ≤ α ^ 2 / S ^ 2 * u * (2 - B) :=
      mul_nonneg (mul_nonneg (by positivity) hu0) (by linarith)
    have m3 : 0 ≤ 1 / S ^ 2 * (u - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) :=
      mul_nonneg (mul_nonneg (by positivity) hu_ge) h2Aa_0
    have m4 : 0 ≤ α / S ^ 2 * u * (2 - 2 * α ^ 2 / S - B / α) :=
      mul_nonneg (mul_nonneg (by positivity) hu0) h2Ba_0
    have t1 : α / S ^ 2 * (u - 2 / S) * (2 - A) ≤ α / S ^ 2 * (2 - 2 / S) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu_sub (by positivity)) h2mA
        (by linarith) (mul_nonneg (by positivity) hu_pos2)
    have t2 : α ^ 2 / S ^ 2 * u * (2 - B) ≤
        α ^ 2 / S ^ 2 * 2 * (2 - 2 * (α ^ 2 + α) / S ^ 3) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu_le2 (by positivity)) h2mB
        (by linarith) (by positivity)
    have t3 : 1 / S ^ 2 * (u - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) ≤
        1 / S ^ 2 * (2 - 2 / S) * (2 - 2 * α ^ 2 / S) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu_sub (by positivity)) h2mAa h2Aa_0
        (mul_nonneg (by positivity) hu_pos2)
    have t4 : α / S ^ 2 * u * (2 - 2 * α ^ 2 / S - B / α) ≤
        α / S ^ 2 * 2 * (2 - 2 * α ^ 2 / S - (2 * (α ^ 2 + α) / S ^ 3) / α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hu_le2 (by positivity)) h2mBa h2Ba_0 (by positivity)
    exact ⟨by linarith, by linarith⟩
  have hP1_pos : 0 < k3sP1 α :=
    hdom.elim (k3sP1_pos_of_lt_r1 hα.le) (fun h ↦ (k3s_high_polys_pos h).1)
  have hC1_lt1 :
      (α / S ^ 2 * (2 - 2 / S) * 2 +
        α ^ 2 / S ^ 2 * 2 * (2 - 2 * (α ^ 2 + α) / S ^ 3) +
        1 / S ^ 2 * (2 - 2 / S) * (2 - 2 * α ^ 2 / S) +
        α / S ^ 2 * 2 * (2 - 2 * α ^ 2 / S - (2 * (α ^ 2 + α) / S ^ 3) / α)) < 1 := by
    have hdiff := k3s_C1_eq hα_ne
    dsimp only at hdiff
    change 1 - _ = k3sP1 α / S ^ 5 at hdiff
    have hpos : 0 < k3sP1 α / S ^ 5 := div_pos hP1_pos (pow_pos hS 5)
    linarith
  refine ⟨(hC1_gen (y1 + z1) hy1z1_ge hy1z1_le2).2.trans_lt hC1_lt1, ?_⟩
  rcases hdom with hlt | hgt
  · have hrel :
        (α ^ 2 / S ^ 2 * (y2 + z2 - 2 / S) * (2 - A) + α ^ 3 / S ^ 2 * (y2 + z2) * (2 - B)) +
        (α / S ^ 2 * (y2 + z2 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
          α ^ 2 / S ^ 2 * (y2 + z2) * (2 - 2 * α ^ 2 / S - B / α)) =
        α * ((α / S ^ 2 * (y2 + z2 - 2 / S) * (2 - A) + α ^ 2 / S ^ 2 * (y2 + z2) * (2 - B)) +
        (1 / S ^ 2 * (y2 + z2 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
          α / S ^ 2 * (y2 + z2) * (2 - 2 * α ^ 2 / S - B / α))) := by ring
    obtain ⟨hnonneg_expr, hbd2⟩ := hC1_gen (y2 + z2) hy2z2_ge hy2z2_le2
    rw [hrel]
    exact (mul_le_of_le_one_left hnonneg_expr (by linarith : α < 1).le).trans_lt
      (hbd2.trans_lt hC1_lt1)
  · have hBlb : α ^ 2 * (y2 + z2) ^ 2 / (2 * S) + 2 * α / S ^ 3 ≤ B := by
      have hsq2 : (y2 + z2) ^ 2 / 2 ≤ y2 ^ 2 + z2 ^ 2 := by linarith [sq_nonneg (y2 - z2)]
      change y1 ∈ Icc (1 / S) 1 at hy1; change z1 ∈ Icc (1 / S) 1 at hz1
      have hy1s : 1 / S ^ 2 ≤ y1 ^ 2 := by simpa using pow_le_pow_left₀ (by positivity) hy1.1 2
      have hz1s : 1 / S ^ 2 ≤ z1 ^ 2 := by simpa using pow_le_pow_left₀ (by positivity) hz1.1 2
      have h12 : 2 / S ^ 2 ≤ y1 ^ 2 + z1 ^ 2 := by
        rw [show (2 : ℝ) / S ^ 2 = 1 / S ^ 2 + 1 / S ^ 2 by ring]; linarith
      have hm1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq2 (sq_nonneg α)) hS.le
      have hm2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hα.le) hS.le
      have hS_ne : S ≠ 0 := hS.ne'
      have e1 : α ^ 2 * ((y2 + z2) ^ 2 / 2) / S = α ^ 2 * (y2 + z2) ^ 2 / (2 * S) := by
        rw [mul_div_assoc, div_div, ← mul_div_assoc]
      have e2 : α ^ 2 * (y2 ^ 2 + z2 ^ 2) / S = α ^ 2 * y2 ^ 2 / S + α ^ 2 * z2 ^ 2 / S := by ring
      have e3 : α * (2 / S ^ 2) / S = 2 * α / S ^ 3 := by field_simp
      have e4 : α * (y1 ^ 2 + z1 ^ 2) / S = α * y1 ^ 2 / S + α * z1 ^ 2 / S := by ring
      rw [e1, e2] at hm1; rw [e3, e4] at hm2
      dsimp only [B]; linarith
    have hA0_1 : 0 ≤ α ^ 2 / S ^ 2 * (y2 + z2 - 2 / S) := mul_nonneg (by positivity) hy2z2_ge
    have hA0_2 : 0 ≤ α / S ^ 2 * (y2 + z2 - 2 / S) := mul_nonneg (by positivity) hy2z2_ge
    have hB0_1 : 0 ≤ α ^ 3 / S ^ 2 * (y2 + z2) := mul_nonneg (by positivity) hy2z2_0
    have hB0_2 : 0 ≤ α ^ 2 / S ^ 2 * (y2 + z2) := mul_nonneg (by positivity) hy2z2_0
    have hBlba := div_le_div_of_nonneg_right hBlb hα.le
    have t1 := mul_le_mul_of_nonneg_left (sub_le_self 2 hA_nonneg) hA0_1
    have t2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hBlb 2) hB0_1
    have t3 := mul_le_mul_of_nonneg_left
      (sub_le_self (2 - 2 * α ^ 2 / S) (div_nonneg hA_nonneg hα.le)) hA0_2
    have t4 := mul_le_mul_of_nonneg_left
      (sub_le_sub_left hBlba (2 - 2 * α ^ 2 / S)) hB0_2
    have hraw := k3s_C2_raw_le hα hy2z2_0 hy2z2_le2
    obtain ⟨_, hQ0_pos, hQ2_pos⟩ := k3s_high_polys_pos hgt
    have h1m := (mul_pos_iff_of_pos_left (pow_pos hS 5)).mp
      ((lt_min hQ0_pos hQ2_pos).trans_le hraw)
    exact (add_le_add (add_le_add t1 t2) (add_le_add t3 t4)).trans_lt (by linarith [h1m])

private lemma k3s_unique_of_alpha_pos {α : ℝ} (hα : 0 < α)
    (hdom : α < 242915 / 1000000 ∨ 257162 / 100000 < α)
    {X Z : Matrix (Fin 2) (Fin 2) ℝ} (hXS : X ∈ matS 3) (hZS : Z ∈ matS 3)
    (hX : matH (Measure.dirac 2) (1 / (α ^ 2 + α + 1)) (α / (α ^ 2 + α + 1))
      (α ^ 2 / (α ^ 2 + α + 1)) (κ := 3) X = X)
    (hZ : matH (Measure.dirac 2) (1 / (α ^ 2 + α + 1)) (α / (α ^ 2 + α + 1))
      (α ^ 2 / (α ^ 2 + α + 1)) (κ := 3) Z = Z) :
    X = Z := by
  obtain ⟨hy1_mem, hy2_mem, hX00, hX01, hX10, hX11, hy1_fix, hy2_fix⟩ :=
    k3s_sqrt_eq_and_fixed hα hXS hX
  obtain ⟨hz1_mem, hz2_mem, hZ00, hZ01, hZ10, hZ11, hz1_fix, hz2_fix⟩ :=
    k3s_sqrt_eq_and_fixed hα hZS hZ
  obtain ⟨hd1, hd2⟩ := k3sF_diff_le hα hy1_mem hy2_mem hz1_mem hz2_mem
  obtain ⟨hc1_lt, hC2_lt1⟩ := k3s_C1_C2_lt_one hα hdom hy1_mem hy2_mem hz1_mem hz2_mem
  set S := α ^ 2 + α + 1
  set y1 := Real.sqrt (X 0 0); set y2 := Real.sqrt (X 0 1)
  set z1 := Real.sqrt (Z 0 0); set z2 := Real.sqrt (Z 0 1)
  set A := (y2 - 1 / S) ^ 2 / S + (z2 - 1 / S) ^ 2 / S +
    (y1 - 1 / S) ^ 2 / (α * S) + (z1 - 1 / S) ^ 2 / (α * S)
  set B := α ^ 2 * y2 ^ 2 / S + α ^ 2 * z2 ^ 2 / S + α * y1 ^ 2 / S + α * z1 ^ 2 / S
  by_contra hne
  have hy_ne : |y1 - z1| + |y2 - z2| ≠ 0 := by
    intro h0
    have hy1_z1 : y1 = z1 := sub_eq_zero.mp (abs_eq_zero.mp (by
      linarith [abs_nonneg (y1 - z1), abs_nonneg (y2 - z2)]))
    have hy2_z2 : y2 = z2 := sub_eq_zero.mp (abs_eq_zero.mp (by
      linarith [abs_nonneg (y1 - z1), abs_nonneg (y2 - z2)]))
    apply hne
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · rw [hX00, hZ00, hy1_z1]
    · rw [hX01, hZ01, hy2_z2]
    · rw [hX10, hZ10, hy1_z1]
    · rw [hX11, hZ11, hy2_z2]
  have hsum_eq : |y1 - z1| + |y2 - z2| =
      |k3sF1 α y1 y2 - k3sF1 α z1 z2| + |k3sF2 α y1 y2 - k3sF2 α z1 z2| :=
    congrArg₂ Add.add (congrArg abs (congrArg₂ Sub.sub hy1_fix hz1_fix))
      (congrArg abs (congrArg₂ Sub.sub hy2_fix hz2_fix))
  have hadd := add_le_add hd1 hd2
  have hring :
      (|y2 - z2| * (α ^ 2 / S ^ 2 * (y2 + z2 - 2 / S) * (2 - A) +
          α ^ 3 / S ^ 2 * (y2 + z2) * (2 - B)) +
        |y1 - z1| * (α / S ^ 2 * (y1 + z1 - 2 / S) * (2 - A) +
          α ^ 2 / S ^ 2 * (y1 + z1) * (2 - B))) +
      (|y2 - z2| * (α / S ^ 2 * (y2 + z2 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
          α ^ 2 / S ^ 2 * (y2 + z2) * (2 - 2 * α ^ 2 / S - B / α)) +
        |y1 - z1| * (1 / S ^ 2 * (y1 + z1 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
          α / S ^ 2 * (y1 + z1) * (2 - 2 * α ^ 2 / S - B / α))) =
      (|y1 - z1| * ((α / S ^ 2 * (y1 + z1 - 2 / S) * (2 - A) +
          α ^ 2 / S ^ 2 * (y1 + z1) * (2 - B)) +
          (1 / S ^ 2 * (y1 + z1 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
            α / S ^ 2 * (y1 + z1) * (2 - 2 * α ^ 2 / S - B / α))) +
      |y2 - z2| * ((α ^ 2 / S ^ 2 * (y2 + z2 - 2 / S) * (2 - A) +
          α ^ 3 / S ^ 2 * (y2 + z2) * (2 - B)) +
          (α / S ^ 2 * (y2 + z2 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
            α ^ 2 / S ^ 2 * (y2 + z2) * (2 - 2 * α ^ 2 / S - B / α)))) := by ring
  rcases eq_or_lt_of_le (abs_nonneg (y1 - z1)) with h1_0 | h1_pos
  · have hm1 : |y1 - z1| = 0 := h1_0.symm
    have h2_pos : 0 < |y2 - z2| := lt_of_le_of_ne (abs_nonneg _) fun h2 ↦
      hy_ne (by linarith [hm1, h2.symm])
    have hm0 : |y1 - z1| * ((α / S ^ 2 * (y1 + z1 - 2 / S) * (2 - A) +
        α ^ 2 / S ^ 2 * (y1 + z1) * (2 - B)) +
        (1 / S ^ 2 * (y1 + z1 - 2 / S) * (2 - 2 * α ^ 2 / S - A / α) +
          α / S ^ 2 * (y1 + z1) * (2 - 2 * α ^ 2 / S - B / α))) = 0 := by rw [hm1, zero_mul]
    have hlt2 := mul_lt_of_lt_one_right h2_pos hC2_lt1
    linarith [hsum_eq, hadd, hring, hm1, hm0, hlt2]
  · have hlt1 := mul_lt_of_lt_one_right h1_pos hc1_lt
    have hle2 := mul_le_of_le_one_right (abs_nonneg (y2 - z2)) hC2_lt1.le
    linarith [hsum_eq, hadd, hring, hlt1, hle2]

/-- **`Theorem~\ref{thm:kappa=3_special}` part (1)** of `arXiv:2406.00831v1`: when $\kappa = 3$,
$\chi = \delta_2$, and $(p_{-1}, p_0, p_1) = (1, \alpha, \alpha^2) / (\alpha^2 + \alpha + 1)$ for
$\alpha \in [0, 0.242915) \cup (2.57162, \infty)$, `drawProb = 0` for all $i, j \in \{1, 2\}$. -/
theorem thm_kappa3_special_part1 {α : ℝ} (hα : 0 ≤ α)
    (hdom : α < 242915 / 1000000 ∨ 257162 / 100000 < α) :
    ∀ i j, 1 ≤ i → i < 3 → 1 ≤ j → j < 3 →
      drawProb (Measure.dirac 2) (1 / (α ^ 2 + α + 1)) (α / (α ^ 2 + α + 1))
        (α ^ 2 / (α ^ 2 + α + 1)) 3 i j = 0 := by
  let S : ℝ := α ^ 2 + α + 1
  have hS : 0 < S := by dsimp [S]; positivity
  have hS_ne : S ≠ 0 := hS.ne'
  let pm1 : ℝ := 1 / S; let p0 : ℝ := α / S; let p1 : ℝ := α ^ 2 / S
  have hpm1 : 0 ≤ pm1 := by dsimp [pm1]; positivity
  have hp0 : 0 ≤ p0 := by dsimp [p0]; positivity
  have hp1 : 0 ≤ p1 := by dsimp [p1]; positivity
  have hsum : pm1 + p0 + p1 = 1 := by dsimp [pm1, p0, p1, S]; field_simp; ring
  have ht1 := thm_1 (Measure.dirac 2) hpm1 hp0 hp1 hsum 3
  obtain ⟨hLS, hLfix, hJWS, hJWfix⟩ := ht1.1
  have hL_eq_JW :
      matL (Measure.dirac 2) pm1 p0 p1 3 = matJ 3 - matW (Measure.dirac 2) pm1 p0 p1 3 := by
    rcases hα.eq_or_lt with rfl | hα_pos
    · have hGp : ∀ t : ℝ, TauCeti.Probability.pgf id (Measure.dirac 2) t = t ^ 2 := fun t ↦ by
        simp [TauCeti.Probability.pgf_def]
      have hchar : ∀ X : Matrix (Fin 2) (Fin 2) ℝ,
          matH (Measure.dirac 2) pm1 p0 p1 (κ := 3) X = X → X = !![1, 1; 0, 1] := fun X hXfix ↦ by
        have hpm1_0 : pm1 = 1 := by dsimp [pm1, S]; norm_num
        have hp0_0 : p0 = 0 := by dsimp [p0, S]; norm_num
        have hp1_0 : p1 = 0 := by dsimp [p1, S]; norm_num
        rw [hpm1_0, hp0_0, hp1_0] at hXfix
        let Y := matG (Measure.dirac 2) 1 0 0 (κ := 3) X
        have hsum0 : (1 : ℝ) + 0 + 0 = 1 := by norm_num
        have hY00 : Y 0 0 = 1 := by simp [Y, matG_entry_eq_kappa3f _ hsum0, kappa3f1_def, hGp]
        have hY10 : Y 1 0 = (1 - X 0 0) ^ 2 := by
          simp [Y, matG_entry_eq_kappa3f _ hsum0, kappa3f2_def, hGp]
        have hXY : X = matG (Measure.dirac 2) 1 0 0 (κ := 3) Y := by rw [← hXfix]; rfl
        have h00 : X 0 0 = 1 := by
          simpa [matG_entry_eq_kappa3f _ hsum0, kappa3f1_def, hGp] using
            congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hXY
        have h01 : X 0 1 = 1 := by
          simpa [matG_entry_eq_kappa3f _ hsum0, kappa3f1_def, hGp] using
            congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hXY
        have h10 : X 1 0 = 0 := by
          have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hXY
          rw [matG_entry_eq_kappa3f _ hsum0] at h; simpa [kappa3f2_def, hGp, hY00] using h
        have h11 : X 1 1 = 1 := by
          have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) hXY
          rw [matG_entry_eq_kappa3f _ hsum0] at h; simpa [kappa3f2_def, hGp, hY10, h00] using h
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
      exact (hchar _ hLfix).trans (hchar _ hJWfix).symm
    · exact k3s_unique_of_alpha_pos hα_pos hdom hLS hJWS hLfix hJWfix
  exact ht1.2.2.1.mpr ⟨matL (Measure.dirac 2) pm1 p0 p1 3, ⟨hLS, hLfix⟩, fun X ⟨hXS, hXfix⟩ ↦ by
    have hbd := ht1.2.1 X hXS hXfix
    exact matLE_antisymm (hL_eq_JW ▸ hbd.2) hbd.1⟩

end MainTheorem

end Papers.arxiv_2406_00831
