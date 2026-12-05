module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.BlaschkePetkantschin.RadialAffineMeasures
public import PaperLib.Geometry.BlaschkePetkantschin.SubspaceIntersection

/-! # Shared Definitions and Constants for `arXiv:2404.14253` -/

public section
noncomputable section

namespace Papers.arxiv_2404_14253

open MeasureTheory EuclideanSpace ProbabilityTheory
open scoped ENNReal

private lemma sphereArea_succ_pos (k : ℕ) : 0 < sphereArea (k + 1) :=
    sphereArea_pos (Nat.succ_pos k)
private lemma sphereArea_sub_pos {a b : ℕ} (h : a < b) : 0 < sphereArea (b - a) :=
  sphereArea_pos (Nat.sub_pos_of_lt h)
private lemma sphereArea_ratio_nonneg (a b c : ℕ) : 0 ≤
    sphereArea a / (sphereArea b * sphereArea c) :=
  div_nonneg (sphereArea_nonneg _) (mul_nonneg (sphereArea_nonneg _) (sphereArea_nonneg _))

/-- Extended-nonnegative radial integral transform $J_H(r)$ (`\eqref{eq:defJ}`). -/
def jhWeightENNReal (n q : ℕ) (H_I : ℝ → ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ z in Set.Ioo (0 : ℝ) 1,
    H_I (r * z) * ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1))
/-- Definitional unfolding of `jhWeightENNReal`. -/
theorem jhWeightENNReal_def (n q : ℕ) (H_I : ℝ → ℝ≥0∞) : jhWeightENNReal n q H_I = fun r ↦
    ∫⁻ z in Set.Ioo (0 : ℝ) 1, H_I (r * z) *
      ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := by rfl

/-- Pointwise evaluation of `jhWeightENNReal`. -/
@[simp, grind =]
theorem jhWeightENNReal_apply (n q : ℕ) (H_I : ℝ → ℝ≥0∞) (r : ℝ) : jhWeightENNReal n q H_I r =
    ∫⁻ z in Set.Ioo (0 : ℝ) 1, H_I (r * z) *
      ENNReal.ofReal (z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)) := by rfl

/-- Real-valued radial integral transform $J_H(r)$ (`\eqref{eq:defJ}`). -/
def jhWeight (n q : ℕ) (H_I : ℝ → ℝ) (r : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1)
/-- Definitional unfolding of `jhWeight`. -/
theorem jhWeight_def (n q : ℕ) (H_I : ℝ → ℝ) : jhWeight n q H_I = fun r ↦ ∫ z in (0 : ℝ)..1,
    H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1) := by rfl

/-- Pointwise evaluation of `jhWeight`. -/
@[simp, grind =]
theorem jhWeight_apply (n q : ℕ) (H_I : ℝ → ℝ) (r : ℝ) : jhWeight n q H_I r = ∫ z in (0 : ℝ)..1,
    H_I (r * z) * z ^ q * (1 - z ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1) := by rfl

/-- Leading spherical constant in Theorems 4.5, 5.1, and 6.2. -/
def fixedSubspaceConst (n q γ : ℕ) : ℝ :=
  (sphereArea (γ + 1) * sphereArea (n - q)) / sphereArea (n - (q - γ) + 1)
/-- Definitional unfolding of `fixedSubspaceConst`. -/
theorem fixedSubspaceConst_def (n q γ : ℕ) : fixedSubspaceConst n q γ =
    (sphereArea (γ + 1) * sphereArea (n - q)) / sphereArea (n - (q - γ) + 1) := by rfl

/-- Nonnegativity of `fixedSubspaceConst n q γ`. -/
theorem fixedSubspaceConst_nonneg (n q γ : ℕ) : 0 ≤ fixedSubspaceConst n q γ :=
  div_nonneg (mul_nonneg (sphereArea_nonneg _) (sphereArea_nonneg _)) (sphereArea_nonneg _)

/-- Strict positivity of `fixedSubspaceConst n q γ` when `q < n`. -/
theorem fixedSubspaceConst_pos {n q γ : ℕ} (hqn : q < n) : 0 < fixedSubspaceConst n q γ :=
  div_pos (mul_pos (sphereArea_succ_pos γ) (sphereArea_sub_pos hqn)) (sphereArea_succ_pos _)

/-- Mixed linear-affine Blaschke–Petkantschin constant $D(n, q, \gamma)$ (`\eqref{eq:Ddef}`). -/
def bpConst (n q γ : ℕ) : ℝ :=
  (sphereArea (γ + 1) * sphereArea (q - γ) * sphereArea (n - q)) /
    (sphereArea (n - (q - γ) + 1) * sphereArea (n - γ))
/-- Definitional unfolding of `bpConst`. -/
theorem bpConst_def (n q γ : ℕ) : bpConst n q γ =
    (sphereArea (γ + 1) * sphereArea (q - γ) * sphereArea (n - q)) /
      (sphereArea (n - (q - γ) + 1) * sphereArea (n - γ)) := by rfl

/-- Strict positivity of `bpConst n q γ` for `q < n` and `γ < q`. -/
theorem bpConst_pos {n q γ : ℕ} (hqn : q < n) (hγq : γ < q) : 0 < bpConst n q γ :=
  div_pos (mul_pos (mul_pos (sphereArea_succ_pos γ) (sphereArea_sub_pos hγq))
      (sphereArea_sub_pos hqn))
    (mul_pos (sphereArea_succ_pos _) (sphereArea_sub_pos (hγq.trans hqn)))

/-- Normalized mixed Blaschke–Petkantschin constant $\tilde D(n, q, \gamma)$ (`Corollary 4.3`). -/
def bpTildeConst (n q γ : ℕ) : ℝ :=
  (sphereArea (n + 1) * sphereArea (γ + 1) * sphereArea (q - γ)) /
    (sphereArea (n - (q - γ) + 1) * sphereArea (n - γ) * sphereArea (q + 1))

/-- Definitional unfolding of `bpTildeConst`. -/
theorem bpTildeConst_def (n q γ : ℕ) : bpTildeConst n q γ =
    (sphereArea (n + 1) * sphereArea (γ + 1) * sphereArea (q - γ)) /
      (sphereArea (n - (q - γ) + 1) * sphereArea (n - γ) * sphereArea (q + 1)) := by rfl

/-- Strict positivity of `bpTildeConst n q γ` for `q ≤ n` and `γ < q`. -/
theorem bpTildeConst_pos {n q γ : ℕ} (hqn : q ≤ n) (hγq : γ < q) : 0 < bpTildeConst n q γ :=
  div_pos (mul_pos (mul_pos (sphereArea_succ_pos n) (sphereArea_succ_pos γ))
      (sphereArea_sub_pos hγq))
    (mul_pos (mul_pos (sphereArea_succ_pos _) (sphereArea_sub_pos (lt_of_lt_of_le hγq hqn)))
      (sphereArea_succ_pos q))

/-- Ball-hitting radial weight $J_{H_h}(r)$ (`\eqref{eq:JHr}`). -/
def jhBallWeight (n q : ℕ) (h r : ℝ) : ℝ :=
  if r ≤ h then sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q))
  else (1 / 2 : ℝ) * incompleteBeta ((h / r) ^ 2) (((q + 1 : ℕ) : ℝ) / 2)
    (((n - q : ℕ) : ℝ) / 2)

/-- Definitional unfolding of `jhBallWeight`. -/
theorem jhBallWeight_def (n q : ℕ) (h : ℝ) : jhBallWeight n q h = fun r ↦
    if r ≤ h then sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q))
    else (1 / 2 : ℝ) * incompleteBeta ((h / r) ^ 2) (((q + 1 : ℕ) : ℝ) / 2)
      (((n - q : ℕ) : ℝ) / 2) := by rfl

/-- Pointwise evaluation of `jhBallWeight`. -/
@[simp, grind =]
theorem jhBallWeight_apply (n q : ℕ) (h r : ℝ) : jhBallWeight n q h r =
    if r ≤ h then sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q))
    else (1 / 2 : ℝ) * incompleteBeta ((h / r) ^ 2) (((q + 1 : ℕ) : ℝ) / 2)
      (((n - q : ℕ) : ℝ) / 2) := by rfl

/-- Nonnegativity of `jhBallWeight n q h r` for `q < n`. -/
theorem jhBallWeight_nonneg {n q : ℕ} (hqn : q < n) (h r : ℝ) : 0 ≤ jhBallWeight n q h r := by
  rw [jhBallWeight_apply]; split_ifs
  · exact sphereArea_ratio_nonneg _ _ _
  · exact mul_nonneg (by norm_num) (incompleteBeta_nonneg (by positivity)
      (div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos))

/-- Unit-ball intersection distance density $f_{n,q,\gamma}(\delta)$ (`Theorem 5.1`). -/
def unitBallInterDensity (n q γ : ℕ) (δ : ℝ) : ℝ :=
  if δ < 0 then 0 else ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ *
    (if δ ≤ 1 then sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q)) *
      δ ^ (q - γ - 1)
     else (1 / 2 : ℝ) * δ ^ (q - γ - 1) * incompleteBeta (1 / δ ^ 2)
      (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2))

/-- Definitional unfolding of `unitBallInterDensity`. -/
theorem unitBallInterDensity_def (n q γ : ℕ) : unitBallInterDensity n q γ = fun δ ↦
    if δ < 0 then 0 else ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ *
      (if δ ≤ 1 then sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q)) *
        δ ^ (q - γ - 1)
       else (1 / 2 : ℝ) * δ ^ (q - γ - 1) * incompleteBeta (1 / δ ^ 2)
        (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2)) := by rfl

/-- Pointwise evaluation of `unitBallInterDensity`. -/
@[simp, grind =]
theorem unitBallInterDensity_apply (n q γ : ℕ) (δ : ℝ) : unitBallInterDensity n q γ δ =
    if δ < 0 then 0 else ((q - γ : ℕ) : ℝ) * fixedSubspaceConst n q γ *
      (if δ ≤ 1 then sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q)) *
        δ ^ (q - γ - 1)
       else (1 / 2 : ℝ) * δ ^ (q - γ - 1) * incompleteBeta (1 / δ ^ 2)
        (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2)) := by rfl

/-- Nonnegativity of `unitBallInterDensity n q γ δ` for `q < n`. -/
theorem unitBallInterDensity_nonneg {n q : ℕ} (hqn : q < n) (γ : ℕ) (δ : ℝ) :
    0 ≤ unitBallInterDensity n q γ δ := by
  rw [unitBallInterDensity_apply]; split_ifs with h0 h1
  · exact le_rfl
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (fixedSubspaceConst_nonneg n q γ))
      (mul_nonneg (sphereArea_ratio_nonneg _ _ _) (pow_nonneg (not_lt.mp h0) _))
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (fixedSubspaceConst_nonneg n q γ))
      (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg (not_lt.mp h0) _))
        (incompleteBeta_nonneg (by positivity)
          (div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos)))

private lemma measurable_incompleteBeta_inv_sq {q n : ℕ} (hqn : q < n) :
    Measurable fun δ : ℝ ↦
      incompleteBeta (1 / δ ^ 2) (((q + 1 : ℕ) : ℝ) / 2) (((n - q : ℕ) : ℝ) / 2) :=
  (continuous_incompleteBeta (by positivity)
    (div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos)).measurable.comp
    (measurable_const.div (measurable_id.pow_const 2))

/-- Borel measurability of `unitBallInterDensity n q γ` for `q < n`. -/
theorem measurable_unitBallInterDensity {n q : ℕ} (hqn : q < n) (γ : ℕ) :
    Measurable (unitBallInterDensity n q γ) := by
  rw [unitBallInterDensity_def]
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (measurable_const.mul (Measurable.ite (measurableSet_le measurable_id measurable_const)
      (measurable_const.mul (measurable_id.pow_const _))
      ((measurable_const.mul (measurable_id.pow_const _)).mul
        (measurable_incompleteBeta_inv_sq hqn))))

/-- Unit-ball intersection probability $p_{n,q,\gamma}$ (`Corollary 5.3`). -/
def unitBallInterProb (n q γ : ℕ) : ℝ :=
  (sphereArea (γ + 1) * sphereArea (n + 1)) /
    (sphereArea (q + 1) * sphereArea (n - (q - γ) + 1))

/-- Definitional unfolding of `unitBallInterProb`. -/
theorem unitBallInterProb_def (n q γ : ℕ) : unitBallInterProb n q γ =
    (sphereArea (γ + 1) * sphereArea (n + 1)) /
      (sphereArea (q + 1) * sphereArea (n - (q - γ) + 1)) := by rfl

/-- Strict positivity of `unitBallInterProb n q γ`. -/
theorem unitBallInterProb_pos (n q γ : ℕ) : 0 < unitBallInterProb n q γ :=
  div_pos (mul_pos (sphereArea_succ_pos γ) (sphereArea_succ_pos n))
    (mul_pos (sphereArea_succ_pos q) (sphereArea_succ_pos _))

/-- Tangent-sphere intersection distance density $g_{n,q,\gamma}(r)$ (`Theorem 6.2`). -/
def tangentSphereInterDensity (n q γ : ℕ) (r : ℝ) : ℝ :=
  if 1 < r then fixedSubspaceConst n q γ * r ^ (-((γ + 2 : ℕ) : ℝ)) *
    (1 - 1 / r ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1) else 0

/-- Definitional unfolding of `tangentSphereInterDensity`. -/
theorem tangentSphereInterDensity_def (n q γ : ℕ) : tangentSphereInterDensity n q γ = fun r ↦
    if 1 < r then fixedSubspaceConst n q γ * r ^ (-((γ + 2 : ℕ) : ℝ)) *
      (1 - 1 / r ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1) else 0 := by rfl

/-- Pointwise evaluation of `tangentSphereInterDensity`. -/
@[simp, grind =]
theorem tangentSphereInterDensity_apply (n q γ : ℕ) (r : ℝ) : tangentSphereInterDensity n q γ r =
    if 1 < r then fixedSubspaceConst n q γ * r ^ (-((γ + 2 : ℕ) : ℝ)) *
      (1 - 1 / r ^ 2) ^ (((n - q : ℕ) : ℝ) / 2 - 1) else 0 := by rfl

/-- Nonnegativity of `tangentSphereInterDensity n q γ r`. -/
theorem tangentSphereInterDensity_nonneg (n q γ : ℕ) (r : ℝ) :
    0 ≤ tangentSphereInterDensity n q γ r := by
  rw [tangentSphereInterDensity_apply]; split_ifs with hr
  · exact mul_nonneg (mul_nonneg (fixedSubspaceConst_nonneg n q γ)
        (Real.rpow_nonneg (by linarith) _))
      (Real.rpow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ (by nlinarith) (by positivity))) _)
  · exact le_rfl

/-- Borel measurability of `tangentSphereInterDensity n q γ`. -/
theorem measurable_tangentSphereInterDensity (n q γ : ℕ) :
    Measurable (tangentSphereInterDensity n q γ) := by
  have heq : tangentSphereInterDensity n q γ = fun r : ℝ ↦
      if 1 < r then fixedSubspaceConst n q γ * Real.exp (Real.log r * (-((γ + 2 : ℕ) : ℝ))) *
        Real.exp (Real.log (1 - 1 / r ^ 2) * (((n - q : ℕ) : ℝ) / 2 - 1)) else 0 := by
    funext r; rw [tangentSphereInterDensity_apply]; split_ifs with hr
    · rw [Real.rpow_def_of_pos (by linarith),
        Real.rpow_def_of_pos (sub_pos.mpr ((div_lt_one (by positivity)).mpr (by nlinarith)))]
    · rfl
  rw [heq]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_id)
    ((measurable_const.mul (Real.measurable_exp.comp (Real.measurable_log.mul_const _))).mul
      (Real.measurable_exp.comp ((Real.measurable_log.comp
        (measurable_const.sub (measurable_const.div (measurable_id.pow_const 2)))).mul_const _)))
    measurable_const

end Papers.arxiv_2404_14253
end
end
