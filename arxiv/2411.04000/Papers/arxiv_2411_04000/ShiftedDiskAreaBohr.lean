module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sabir Ahammed, Molla Basir Ahamed, "The
   Bohr radius for operator valued functions on simply connected domain", arXiv:2411.04000 (v1),
   https://arxiv.org/abs/2411.04000v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04000.Foundations
public import Papers.arxiv_2411_04000.OperatorCoefficientBounds

import PaperLib.Analysis.Complex.BohrPhenomenon.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Shifted-Disk Subdisk-Area Polynomial Bohr Inequalities

Formalization under standard Lean axioms of the subdisk-area polynomial Bohr inequalities on open
unit disks centered at `γ ∈ B(0, 1)` (Lemma 3.1) and on shifted disks `Ω_γ` (Theorem 3.2) from
Section 3 of Ahammed and Ahamed, *The Bohr radius for operator valued functions on simply connected
domain* (`arXiv:2411.04000v1`, `arXiv:2411.04000`).

1. **Area weight and polynomial**: `areaWeightD`, `shiftedAreaPoly`, `shiftedAreaPolyCoeffCond`.
2. **Lemma 3.1**: `norm_maclaurinCoeffAt_mul_one_sub_norm_le`, `lemma31_ball_area_bohr`, and
   `exists_counterexample_lem31_nonscalar_a0_finTwo`.
3. **Theorem 3.2 & sharpness**: `thm32_shiftedDisk_area_bohr`, `exists_thm32_radius_gt`,
   `exists_counterexample_thm32_gamma_zero_m_one_gt_eight_ninths`,
   `thm32_strictly_larger_c1_when_gamma_pos`, `thm32_strictly_larger_c1_when_m_two`.

## Source correspondence

Corresponds to Section 3 (`main.tex` lines 929–968, 1058–1170) of `arXiv:2411.04000v1`:
`\label{e-1.8}`, Theorem 3.2, and Lemma 3.1.

## Formalization Notes

* **Lemma 3.1 (`\label{lem-3.6}`, `main.tex` lines 950–968)**: the printed statement omits the
  scalar initial hypothesis `A₀ = α₀ I` used in the proof (`main.tex` line 1064);
  `exists_counterexample_lem31_nonscalar_a0_finTwo` exhibits a `ℂ²` holomorphic contraction
  violating the inequality at `γ = 0` for `0 < ρ ≤ 1 / 3`.
* **Theorem 3.2 (`\label{th-3.6}`, `main.tex` lines 935–948)**: the claim that `c₁, ..., c_m`
  cannot be improved holds for `γ = 0, m = 1`
  (`exists_counterexample_thm32_gamma_zero_m_one_gt_eight_ninths`), but fails for `γ > 0`
  (`thm32_strictly_larger_c1_when_gamma_pos`: `c₁ = 5 / 4` at `γ = 1 / 2`) and `γ = 0, m = 2`
  (`thm32_strictly_larger_c1_when_m_two`: `c₁ = 1 / 2 > 4 / 9` with the same `c₂`).
-/

public section

namespace Papers.arxiv_2411_04000

open Filter Finset Metric Set Topology
open scoped BigOperators ComplexConjugate InnerProductSpace Real

/-! ### Section 1: Area Weights and Shifted Area Polynomial -/

section AreaWeightAndPoly

private lemma areaWeightFun_mem_Icc {s : ℕ} {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    a * (1 + a) ^ 2 * (1 - a ^ 2) ^ (2 * s - 2) ∈ Set.Icc (0 : ℝ) 4 := by
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith [ha.1, ha.2]
  have hpow : (1 - a ^ 2) ^ (2 * s - 2) ≤ 1 := pow_le_one₀ h1a2 (by nlinarith [ha.1])
  exact ⟨mul_nonneg (mul_nonneg ha.1 (sq_nonneg _)) (pow_nonneg h1a2 _), by
    nlinarith [mul_nonneg ha.1 (sq_nonneg (1 + a)),
      show a * (1 + a) ^ 2 ≤ 4 by nlinarith [ha.1, ha.2]]⟩

/-- Extremal polynomial weight `d_s = sup_{a ∈ [0, 1]} a (1 + a)^2 (1 - a^2)^{2s - 2}`. -/
noncomputable def areaWeightD (s : ℕ) : ℝ :=
  sSup ((fun a : ℝ ↦ a * (1 + a) ^ 2 * (1 - a ^ 2) ^ (2 * s - 2)) '' Set.Icc 0 1)

theorem areaWeightD_def (s : ℕ) :
    areaWeightD s =
      sSup ((fun a : ℝ ↦ a * (1 + a) ^ 2 * (1 - a ^ 2) ^ (2 * s - 2)) '' Set.Icc 0 1) := by rfl

/-- Non-negativity of `areaWeightD s`. -/
theorem areaWeightD_nonneg (s : ℕ) : 0 ≤ areaWeightD s :=
  Real.sSup_nonneg fun _ ⟨_, ha, hx⟩ ↦ hx ▸ (areaWeightFun_mem_Icc ha).1

/-- Pointwise upper bound `a (1 + a)^2 (1 - a^2)^{2s - 2} ≤ areaWeightD s` on `[0, 1]`. -/
theorem mul_one_add_sq_mul_one_sub_sq_pow_le_areaWeightD {s : ℕ} (_hs : 1 ≤ s) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    a * (1 + a) ^ 2 * (1 - a ^ 2) ^ (2 * s - 2) ≤ areaWeightD s :=
  le_csSup ⟨4, fun _ ⟨_, ha', hx⟩ ↦ hx ▸ (areaWeightFun_mem_Icc ha').2⟩ ⟨a, ha, rfl⟩

/-- Exact value `areaWeightD 1 = 4`. -/
@[simp]
theorem areaWeightD_one : areaWeightD 1 = 4 := by
  have h := mul_one_add_sq_mul_one_sub_sq_pow_le_areaWeightD (s := 1) le_rfl (a := 1)
    ⟨by norm_num, le_rfl⟩
  norm_num at h
  exact le_antisymm
    (Real.sSup_le (fun _ ⟨_, ha, hx⟩ ↦ hx ▸ (areaWeightFun_mem_Icc ha).2) (by norm_num)) h

/-- Strict positivity `0 < areaWeightD s` for `1 ≤ s`. -/
theorem areaWeightD_pos {s : ℕ} (hs : 1 ≤ s) : 0 < areaWeightD s :=
  lt_of_lt_of_le (by positivity)
    (mul_one_add_sq_mul_one_sub_sq_pow_le_areaWeightD hs (a := 1 / 2) ⟨by norm_num, by norm_num⟩)

/-- The degree-`m` subdisk-area polynomial `Q(w) = ∑_{j=1}^m c_j w^j`. -/
noncomputable def shiftedAreaPoly (c : ℕ → ℝ) (m : ℕ) (w : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 m, c j * w ^ j

theorem shiftedAreaPoly_def (c : ℕ → ℝ) (m : ℕ) (w : ℝ) :
    shiftedAreaPoly c m w = ∑ j ∈ Finset.Icc 1 m, c j * w ^ j := by rfl

@[simp, grind =]
theorem shiftedAreaPoly_zero_right (c : ℕ → ℝ) (m : ℕ) : shiftedAreaPoly c m 0 = 0 := by
  rw [shiftedAreaPoly_def]
  exact Finset.sum_eq_zero fun j hj ↦ by
    rw [zero_pow (by have := (Finset.mem_Icc.mp hj).1; omega), mul_zero]

@[simp, grind =]
theorem shiftedAreaPoly_zero_deg (c : ℕ → ℝ) (w : ℝ) : shiftedAreaPoly c 0 w = 0 := by
  simp [shiftedAreaPoly_def]

/-- Non-negativity of `shiftedAreaPoly c m w` when `c_j ≥ 0` and `w ≥ 0`. -/
theorem shiftedAreaPoly_nonneg {c : ℕ → ℝ} {m : ℕ} (hc : ∀ j ∈ Finset.Icc 1 m, 0 ≤ c j)
    {w : ℝ} (hw : 0 ≤ w) : 0 ≤ shiftedAreaPoly c m w :=
  Finset.sum_nonneg fun j hj ↦ mul_nonneg (hc j hj) (pow_nonneg hw j)

/-- Monotonicity of `shiftedAreaPoly c m` on `[0, ∞)` when `c_j ≥ 0`. -/
theorem shiftedAreaPoly_mono {c : ℕ → ℝ} {m : ℕ} (hc : ∀ j ∈ Finset.Icc 1 m, 0 ≤ c j)
    {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw : w₁ ≤ w₂) :
    shiftedAreaPoly c m w₁ ≤ shiftedAreaPoly c m w₂ :=
  Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw₁ hw j) (hc j hj)

/-- The coefficient normalization `c_j ≥ 0` and
`∑_{j=1}^m 2 (2j - 1) c_j d_j (3 / 8)^{2j} = 1` of Theorem 3.2 and Lemma 3.1. -/
def shiftedAreaPolyCoeffCond (c : ℕ → ℝ) (m : ℕ) : Prop :=
  (∀ j ∈ Finset.Icc 1 m, 0 ≤ c j) ∧
    ∑ j ∈ Finset.Icc 1 m,
      (2 * (2 * (j : ℝ) - 1)) * c j * areaWeightD j * (3 / 8 : ℝ) ^ (2 * j) = 1

theorem shiftedAreaPolyCoeffCond_def (c : ℕ → ℝ) (m : ℕ) :
    shiftedAreaPolyCoeffCond c m ↔
      (∀ j ∈ Finset.Icc 1 m, 0 ≤ c j) ∧
        ∑ j ∈ Finset.Icc 1 m,
          (2 * (2 * (j : ℝ) - 1)) * c j * areaWeightD j * (3 / 8 : ℝ) ^ (2 * j) = 1 := by rfl

@[simp, grind =]
theorem shiftedAreaPolyCoeffCond_iff {c : ℕ → ℝ} {m : ℕ} :
    shiftedAreaPolyCoeffCond c m ↔
      (∀ j ∈ Finset.Icc 1 m, 0 ≤ c j) ∧
        ∑ j ∈ Finset.Icc 1 m,
          (2 * (2 * (j : ℝ) - 1)) * c j * areaWeightD j * (3 / 8 : ℝ) ^ (2 * j) = 1 := by rfl

end AreaWeightAndPoly

/-! ### Section 2: Shifted-Center Unit-Ball Area Bohr Inequality (Lemma 3.1) -/

section Lemma31

private lemma norm_smul_one_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [Nontrivial H] (c : ℂ) : ‖c • (1 : H →L[ℂ] H)‖ = ‖c‖ := by
  rw [norm_smul, show (1 : H →L[ℂ] H) = ContinuousLinearMap.id ℂ H from rfl,
    ContinuousLinearMap.norm_id, mul_one]

private lemma ball_sub_norm_subset_ball_one (γ : ℂ) :
    ball γ (1 - ‖γ‖) ⊆ ball (0 : ℂ) 1 := fun z hz ↦ by
  rw [mem_ball_zero_iff]
  have hz' : ‖z - γ‖ < 1 - ‖γ‖ := mem_ball_iff_norm.mp hz
  linarith [show ‖z‖ ≤ ‖z - γ‖ + ‖γ‖ by simpa [sub_add_cancel] using norm_add_le (z - γ) γ]

private lemma subdiskArea_factor_le_three_eighths {t ρ : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 - t ^ 2) / (3 + t)) : ρ / (1 - ρ ^ 2) ≤ 3 / 8 := by
  set ρ₀ := (1 - t ^ 2) / (3 + t)
  have h3t : 0 < 3 + t := by linarith
  have hρ₀0 : 0 ≤ ρ₀ := div_nonneg (by nlinarith) h3t.le
  have hρ₀1 : ρ₀ < 1 := by rw [div_lt_one h3t]; nlinarith
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.trans_lt hρ₀1]
  have h1ρ₀ : 0 < 1 - ρ₀ ^ 2 := by nlinarith [hρ₀0, hρ₀1]
  have hle₁ : ρ / (1 - ρ ^ 2) ≤ ρ₀ / (1 - ρ₀ ^ 2) := by
    rw [div_le_div_iff₀ h1ρ h1ρ₀]
    nlinarith [mul_nonneg (sub_nonneg.mpr hρ) (by nlinarith [hρ0, hρ₀0] : 0 ≤ 1 + ρ * ρ₀)]
  have h1t2_sq : (1 - t ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  have hden : 0 < (3 + t) ^ 2 - (1 - t ^ 2) ^ 2 := by nlinarith [h1t2_sq]
  refine hle₁.trans ?_
  rw [show ρ₀ / (1 - ρ₀ ^ 2) = (3 + t) * (1 - t ^ 2) / ((3 + t) ^ 2 - (1 - t ^ 2) ^ 2) by
      dsimp only [ρ₀]; field_simp [h3t.ne', hden.ne'], div_le_div_iff₀ hden (by norm_num)]
  have hpoly : 3 * ((3 + t) ^ 2 - (1 - t ^ 2) ^ 2) - 8 * ((3 + t) * (1 - t ^ 2)) =
      t * (10 + 33 * t + 5 * t ^ 2 + 3 * t ^ 2 * (1 - t)) := by ring
  nlinarith [mul_nonneg ht0 (by nlinarith [sub_nonneg.mpr ht1.le] :
    0 ≤ 10 + 33 * t + 5 * t ^ 2 + 3 * t ^ 2 * (1 - t))]

private noncomputable def diagProjOp {N : ℕ} (ψ : Fin N → ℂ → ℂ) (z : ℂ) :
    EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N) :=
  ∑ k : Fin N, ψ k z • ((innerSL ℂ (EuclideanSpace.single k (1 : ℂ))).smulRight
    (EuclideanSpace.single k (1 : ℂ)))

private lemma diagProjOp_coord {N : ℕ} (ψ : Fin N → ℂ → ℂ) (z : ℂ)
    (x : EuclideanSpace ℂ (Fin N)) (j : Fin N) :
    (diagProjOp ψ z x).ofLp j = ψ j z * x.ofLp j := by
  have horth := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin N)
  have hin : ∀ (y : EuclideanSpace ℂ (Fin N)) (k : Fin N),
      ⟪EuclideanSpace.single k (1 : ℂ), y⟫_ℂ = y.ofLp k := fun y k ↦ by
    rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [← hin (diagProjOp ψ z x) j, ← hin x j]
  dsimp only [diagProjOp]
  rw [sum_apply, inner_sum, Finset.sum_eq_single j]
  · rw [smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, horth.1 j]
    simp
  · intro k _ hkj
    rw [smul_apply, ContinuousLinearMap.smulRight_apply, inner_smul_right, inner_smul_right,
      horth.2 hkj.symm, mul_zero, mul_zero]
  · simp

private lemma diagProjOp_isUnitBallHolomorphicOn {N : ℕ} {ψ : Fin N → ℂ → ℂ}
    (hdiff : ∀ k : Fin N, DifferentiableOn ℂ (ψ k) (ball 0 1))
    (hle : ∀ k : Fin N, ∀ z ∈ ball (0 : ℂ) 1, ‖ψ k z‖ ≤ 1) :
    IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) (diagProjOp ψ) := by
  refine ⟨DifferentiableOn.fun_sum (u := Finset.univ) fun k _ ↦
    (hdiff k).smul_const _, fun z hz ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_⟩
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [diagProjOp_coord, norm_mul, mul_pow]
  exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hle j z hz))

private lemma norm_maclaurinCoeff_diagProjOp_ge {N : ℕ} {ψ : Fin N → ℂ → ℂ}
    (hdiff : DifferentiableOn ℂ (diagProjOp ψ) (ball 0 1)) (k : Fin N) (m : ℕ) :
    ‖maclaurinCoeff (ψ k) m‖ ≤ ‖maclaurinCoeff (diagProjOp ψ) m‖ := by
  let H := EuclideanSpace ℂ (Fin N)
  let ek : H := EuclideanSpace.single k (1 : ℂ)
  have hek : ‖ek‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin N)).1 k
  let L : (H →L[ℂ] H) →L[ℂ] ℂ := (innerSL ℂ ek).comp (ContinuousLinearMap.apply ℂ H ek)
  have hLf : L ∘ diagProjOp ψ = ψ k := by
    ext z; change ⟪ek, diagProjOp ψ z ek⟫_ℂ = ψ k z
    have hin : ∀ x : H, ⟪ek, x⟫_ℂ = x.ofLp k := fun x ↦ by
      dsimp [ek]; rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    have hek_k : ek.ofLp k = 1 := by rw [← hin ek, inner_self_eq_norm_sq_to_K, hek]; simp
    rw [hin, diagProjOp_coord, hek_k, mul_one]
  rw [← hLf, ← map_maclaurinCoeff L hdiff m]
  calc ‖L (maclaurinCoeff (diagProjOp ψ) m)‖
      = ‖⟪ek, maclaurinCoeff (diagProjOp ψ) m ek⟫_ℂ‖ := rfl
    _ ≤ ‖ek‖ * ‖maclaurinCoeff (diagProjOp ψ) m ek‖ :=
        norm_inner_le_norm (𝕜 := ℂ) ek (maclaurinCoeff (diagProjOp ψ) m ek)
    _ ≤ ‖ek‖ * (‖maclaurinCoeff (diagProjOp ψ) m‖ * ‖ek‖) :=
        mul_le_mul_of_nonneg_left ((maclaurinCoeff (diagProjOp ψ) m).le_opNorm ek) (norm_nonneg _)
    _ = ‖maclaurinCoeff (diagProjOp ψ) m‖ := by rw [hek]; ring

/-- Shifted-center coefficient estimate: for `γ ∈ B(0, 1)`, unit-ball holomorphic `g` on
`B(0, 1)` with `maclaurinCoeffAt g γ 0 = α₀ • 1`, and `n ≥ 1`, we have
`‖maclaurinCoeffAt g γ n‖ * (1 - ‖γ‖) ^ n ≤ (1 - ‖α₀‖ ^ 2) / (1 + ‖γ‖)`. -/
theorem norm_maclaurinCoeffAt_mul_one_sub_norm_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {γ : ℂ} (hγ : γ ∈ ball (0 : ℂ) 1)
    {g : ℂ → H →L[ℂ] H} (hg : IsUnitBallHolomorphicOn (ball 0 1) g)
    {α₀ : ℂ} (hα₀ : maclaurinCoeffAt g γ 0 = α₀ • (1 : H →L[ℂ] H))
    {n : ℕ} (hn : 1 ≤ n) :
    ‖maclaurinCoeffAt g γ n‖ * (1 - ‖γ‖) ^ n ≤ (1 - ‖α₀‖ ^ 2) / (1 + ‖γ‖) := by
  have hγ0 : 0 ≤ ‖γ‖ := norm_nonneg γ
  have hγ1 : ‖γ‖ < 1 := mem_ball_zero_iff.mp hγ
  let u : ℂ := if γ = 0 then 1 else γ / (‖γ‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by by_cases h0 : γ = 0 <;> simp [u, h0]
  have hu_mul : u * (‖γ‖ : ℂ) = γ := by
    by_cases h0 : γ = 0
    · simp [u, h0]
    · simp [u, h0, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
  let c : ℂ := u * ((1 - ‖γ‖ : ℝ) : ℂ)
  let φ : ℂ → ℂ := fun w ↦ u * (((1 - ‖γ‖ : ℝ) : ℂ) * w + (‖γ‖ : ℂ))
  have hφ_eq : ∀ w : ℂ, φ w = γ + c * w := fun w ↦ by
    dsimp only [φ, c]; rw [mul_add, hu_mul, add_comm]; ring
  have hφ_maps : MapsTo φ (shiftedDisk ‖γ‖) (ball 0 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, show φ w = u * (((1 - ‖γ‖ : ℝ) : ℂ) * w + (‖γ‖ : ℂ)) from rfl,
      norm_mul, hu_norm, one_mul]
    exact (mem_shiftedDisk_iff_norm_affine_lt_one hγ1).mp hw
  let h : ℂ → H →L[ℂ] H := g ∘ φ
  have hh_ub : IsUnitBallHolomorphicOn (shiftedDisk ‖γ‖) h :=
    hg.comp_mapsTo (((differentiableOn_id.const_mul _).add_const _).const_mul _) hφ_maps
  have hh0 : maclaurinCoeff h 0 = α₀ • (1 : H →L[ℂ] H) := by
    rw [maclaurinCoeff_zero]; simpa [h, φ, hu_mul] using hα₀
  have hcoeff_h : maclaurinCoeff h n = c ^ n • maclaurinCoeffAt g γ n := by
    refine maclaurinCoeff_eq_of_hasSum_ball (f := h)
      (c := fun k ↦ c ^ k • maclaurinCoeffAt g γ k) (fun w hw ↦ ?_) n
    have hmem : γ + c * w ∈ ball γ (1 - ‖γ‖) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, norm_mul, hu_norm, one_mul,
        Complex.norm_of_nonneg (sub_nonneg.mpr hγ1.le)]
      exact mul_lt_of_lt_one_right (sub_pos.mpr hγ1) (mem_ball_zero_iff.mp hw)
    have hts := Complex.hasSum_taylorSeries_on_ball (hg.1.mono (ball_sub_norm_subset_ball_one γ))
      hmem
    rw [← hφ_eq w] at hts
    exact hts.congr_fun fun k ↦ by
      rw [hφ_eq w, add_sub_cancel_left, maclaurinCoeffAt_def, mul_pow, smul_smul, smul_smul,
        smul_smul]
      congr 1; ring
  have hbd := norm_maclaurinCoeff_le_lambdaH_mul
    (ball_zero_one_subset_shiftedDisk hγ0 hγ1) hh_ub hh0 hn
  have hc_norm : ‖c‖ = 1 - ‖γ‖ := by
    dsimp only [c]; rw [norm_mul, hu_norm, one_mul, Complex.norm_of_nonneg (sub_nonneg.mpr hγ1.le)]
  rw [lambdaH_shiftedDisk H hγ0 hγ1, one_div, inv_mul_eq_div, hcoeff_h, norm_smul, norm_pow,
    hc_norm, mul_comm ((1 - ‖γ‖) ^ n)] at hbd
  exact hbd

private lemma lemma31_ball_area_bohr_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ : ℂ} (hγ : γ ∈ ball (0 : ℂ) 1)
    {g : ℂ → H →L[ℂ] H} (hg : IsUnitBallHolomorphicOn (ball 0 1) g)
    {α₀ : ℂ} (hα₀ : maclaurinCoeffAt g γ 0 = α₀ • (1 : H →L[ℂ] H))
    {c : ℕ → ℝ} {m : ℕ} (hc_nn : ∀ j ∈ Finset.Icc 1 m, 0 ≤ c j)
    {ρ A : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 - ‖γ‖ ^ 2) / (3 + ‖γ‖))
    (hA0 : 0 ≤ A) (hρA : ρ / (1 - ρ ^ 2) ≤ A)
    (hc_sum : ∑ j ∈ Finset.Icc 1 m,
      (2 * (2 * (j : ℝ) - 1)) * c j * areaWeightD j * A ^ (2 * j) ≤ 1) :
    ‖maclaurinCoeffAt g γ 0‖ +
      (∑' n : ℕ, ‖maclaurinCoeffAt g γ (n + 1)‖ * ρ ^ (n + 1)) +
      shiftedAreaPoly c m
        (opSubdiskArea (fun w ↦ g (γ + ((1 - ‖γ‖ : ℝ) : ℂ) * w)) ρ) ≤ 1 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · have hS0 : opSubdiskArea (fun w ↦ g (γ + ((1 - ‖γ‖ : ℝ) : ℂ) * w)) ρ = 0 := by
      rw [opSubdiskArea_def]; simp [Subsingleton.elim _ (0 : H →L[ℂ] H)]
    rw [hS0, shiftedAreaPoly_zero_right]; simp [Subsingleton.elim _ (0 : H →L[ℂ] H)]
  · set t := ‖γ‖
    have h1t : 0 < 1 - t := sub_pos.mpr (mem_ball_zero_iff.mp hγ)
    have h1pt : 0 < 1 + t := by linarith [norm_nonneg γ]
    have h3t : 0 < 3 + t := by linarith [norm_nonneg γ]
    have hρ_lt : ρ < 1 - t := hρ.trans_lt (by rw [div_lt_iff₀ h3t]; nlinarith [norm_nonneg γ])
    have hρ1 : ρ < 1 := hρ_lt.trans_le (by linarith [norm_nonneg γ])
    have h1tρ : 0 < 1 - t - ρ := by linarith
    have hq0 : 0 ≤ ρ / (1 - t) := div_nonneg hρ0 h1t.le
    have hq1 : ρ / (1 - t) < 1 := (div_lt_one h1t).mpr hρ_lt
    have hx_le : ‖α₀‖ ≤ 1 := by
      have hg0 := hg.norm_le_one hγ
      rwa [show g γ = α₀ • (1 : H →L[ℂ] H) by simpa using hα₀, norm_smul_one_eq] at hg0
    set x := ‖α₀‖
    have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith [norm_nonneg α₀]
    have hcoeff_g : ∀ n : ℕ, ‖maclaurinCoeffAt g γ (n + 1)‖ * ρ ^ (n + 1) ≤
        (((1 - x ^ 2) / (1 + t)) * (ρ / (1 - t))) * (ρ / (1 - t)) ^ n := fun n ↦ by
      have hle := norm_maclaurinCoeffAt_mul_one_sub_norm_le hγ hg hα₀ (Nat.succ_pos n)
      calc ‖maclaurinCoeffAt g γ (n + 1)‖ * ρ ^ (n + 1)
          = (‖maclaurinCoeffAt g γ (n + 1)‖ * (1 - ‖γ‖) ^ (n + 1)) * (ρ / (1 - t)) ^ (n + 1) := by
            dsimp only [t] at h1t ⊢; rw [div_pow]; field_simp [h1t.ne']
        _ ≤ ((1 - x ^ 2) / (1 + t)) * (ρ / (1 - t)) ^ (n + 1) :=
            mul_le_mul_of_nonneg_right hle (pow_nonneg hq0 (n + 1))
        _ = (((1 - x ^ 2) / (1 + t)) * (ρ / (1 - t))) * (ρ / (1 - t)) ^ n := by rw [pow_succ']; ring
    have hs_rhs : Summable fun n : ℕ ↦
        (((1 - x ^ 2) / (1 + t)) * (ρ / (1 - t))) * (ρ / (1 - t)) ^ n :=
      (summable_geometric_of_lt_one hq0 hq1).mul_left _
    have hs_lhs : Summable fun n : ℕ ↦ ‖maclaurinCoeffAt g γ (n + 1)‖ * ρ ^ (n + 1) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hcoeff_g hs_rhs
    have hlin_tsum : ∑' n : ℕ, ‖maclaurinCoeffAt g γ (n + 1)‖ * ρ ^ (n + 1) ≤
        (1 - x ^ 2) * (ρ / ((1 + t) * (1 - t - ρ))) := by
      refine (hs_lhs.tsum_le_tsum hcoeff_g hs_rhs).trans_eq ?_
      rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
      field_simp [h1t.ne', h1pt.ne', h1tρ.ne', (by linarith : 1 - ρ / (1 - t) ≠ 0)]
    have hlin_bd : ‖maclaurinCoeffAt g γ 0‖ +
        (∑' n : ℕ, ‖maclaurinCoeffAt g γ (n + 1)‖ * ρ ^ (n + 1)) ≤ x + (1 - x ^ 2) / 2 := by
      have hg0 : ‖maclaurinCoeffAt g γ 0‖ = x := by rw [hα₀, norm_smul_one_eq]
      have hρ_half : ρ / ((1 + t) * (1 - t - ρ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos h1pt h1tρ) two_pos]; linarith [(le_div_iff₀ h3t).mp hρ]
      linarith [mul_le_mul_of_nonneg_left hρ_half h1x2]
    let G : ℂ → H →L[ℂ] H := fun w ↦ g (γ + ((1 - t : ℝ) : ℂ) * w)
    have hG_maps : MapsTo (fun w : ℂ ↦ γ + ((1 - t : ℝ) : ℂ) * w) (ball 0 1) (ball 0 1) :=
      fun w hw ↦ by
        rw [mem_ball_zero_iff] at hw ⊢
        calc ‖γ + ((1 - t : ℝ) : ℂ) * w‖ ≤ ‖γ‖ + ‖((1 - t : ℝ) : ℂ) * w‖ := norm_add_le _ _
          _ = t + (1 - t) * ‖w‖ := by rw [norm_mul, Complex.norm_of_nonneg h1t.le]
          _ < 1 := by nlinarith
    have hG_ub : IsUnitBallHolomorphicOn (ball 0 1) G :=
      hg.comp_mapsTo ((differentiableOn_id.const_mul _).const_add _) hG_maps
    have hG0 : maclaurinCoeff G 0 = α₀ • (1 : H →L[ℂ] H) := by
      rw [maclaurinCoeff_zero]; simpa [G] using hα₀
    have hS_le : opSubdiskArea G ρ ≤ ((1 - x ^ 2) * A) ^ 2 := by
      have hcoeffG : ∀ n : ℕ, ‖maclaurinCoeff G (n + 1)‖ ≤ 1 - x ^ 2 := fun n ↦ by
        have h := norm_maclaurinCoeff_le_lambdaH_mul Subset.rfl hG_ub hG0 (Nat.succ_pos n)
        rwa [lambdaH_ball_zero_one H, one_mul] at h
      have h1 := opSubdiskArea_le_of_coeff_bound hG_ub.1 hcoeffG hρ0 hρ1
      rw [show (1 - x ^ 2) ^ 2 * ρ ^ 2 / (1 - ρ ^ 2) ^ 2 =
          ((1 - x ^ 2) * (ρ / (1 - ρ ^ 2))) ^ 2 by rw [mul_pow, div_pow]; ring] at h1
      exact h1.trans (pow_le_pow_left₀ (mul_nonneg h1x2 (div_nonneg hρ0 (by nlinarith)))
        (mul_le_mul_of_nonneg_left hρA h1x2) 2)
    have hpoly_le : shiftedAreaPoly c m (opSubdiskArea G ρ) ≤
        ∑ j ∈ Finset.Icc 1 m, c j * (1 - x ^ 2) ^ (2 * j) * A ^ (2 * j) := by
      refine (shiftedAreaPoly_mono hc_nn (opSubdiskArea_nonneg G ρ) hS_le).trans_eq ?_
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
    let J : ℝ → ℝ := fun y ↦ 1 - 2 / (1 + y) +
      2 * ∑ j ∈ Finset.Icc 1 m, c j * (1 - y ^ 2) ^ (2 * j - 1) * A ^ (2 * j)
    have hJ_deriv : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasDerivAt J
        ((2 / (1 + y) ^ 2) * (1 - ∑ j ∈ Finset.Icc 1 m, (2 * (2 * (j : ℝ) - 1)) * c j *
          (y * (1 + y) ^ 2 * (1 - y ^ 2) ^ (2 * j - 2)) * A ^ (2 * j))) y := fun y hy ↦ by
      have h1py_ne : 1 + y ≠ 0 := by linarith [hy.1]
      have hd_rat : HasDerivAt (fun z : ℝ ↦ 1 - 2 / (1 + z)) (2 / (1 + y) ^ 2) y :=
        (((((hasDerivAt_id' y).const_add 1).fun_inv h1py_ne).const_mul (-2) |>.const_add 1
          ).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by ring)).congr_deriv
          (by field_simp [h1py_ne])
      have hd_term : ∀ j ∈ Finset.Icc 1 m,
          HasDerivAt (fun z : ℝ ↦ c j * (1 - z ^ 2) ^ (2 * j - 1) * A ^ (2 * j))
            (-((2 * (j : ℝ) - 1) * c j * (2 * y * (1 - y ^ 2) ^ (2 * j - 2)) * A ^ (2 * j)))
            y := fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hd_base : HasDerivAt (fun z : ℝ ↦ 1 - z ^ 2) (-2 * y) y := by
          simpa using ((hasDerivAt_id' y).pow 2).const_sub 1
        refine (((hd_base.fun_pow (2 * j - 1)).const_mul (c j)).mul_const _).congr_deriv ?_
        have hcast : ((2 * j - 1 : ℕ) : ℝ) = 2 * (j : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        rw [show (2 * j - 1) - 1 = 2 * j - 2 by omega, hcast]; ring
      refine (hd_rat.add ((HasDerivAt.fun_sum hd_term).const_mul 2)).congr_deriv ?_
      rw [show 2 * ∑ j ∈ Finset.Icc 1 m,
          -((2 * (j : ℝ) - 1) * c j * (2 * y * (1 - y ^ 2) ^ (2 * j - 2)) * A ^ (2 * j)) =
          -(2 / (1 + y) ^ 2) * ∑ j ∈ Finset.Icc 1 m, (2 * (2 * (j : ℝ) - 1)) * c j *
            (y * (1 + y) ^ 2 * (1 - y ^ 2) ^ (2 * j - 2)) * A ^ (2 * j) by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [h1py_ne]]
      ring
    have hJ_mono : MonotoneOn J (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun y hy ↦ (hJ_deriv y hy).continuousAt.continuousWithinAt)
        (fun y hy ↦ (hJ_deriv y (interior_subset hy)).differentiableAt.differentiableWithinAt)
        fun y hy ↦ ?_
      have hy' : y ∈ Set.Icc (0 : ℝ) 1 := interior_subset hy
      rw [(hJ_deriv y hy').deriv]
      have hsum_le := (Finset.sum_le_sum fun j hj ↦ by
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hj_real : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_one_add_sq_mul_one_sub_sq_pow_le_areaWeightD hj1 hy')
          (mul_nonneg (by linarith) (hc_nn j hj))) (pow_nonneg hA0 (2 * j))).trans hc_sum
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hsum_le)
    have hJ1 : J 1 = 0 := by
      have hz : ∑ j ∈ Finset.Icc 1 m, c j * (1 - (1 : ℝ) ^ 2) ^ (2 * j - 1) * A ^ (2 * j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          have hj1 := (Finset.mem_Icc.mp hj).1
          rw [one_pow, sub_self, zero_pow (by omega), mul_zero, zero_mul]
      dsimp only [J]; rw [hz]; norm_num
    have hJx : J x ≤ 0 := hJ1 ▸ hJ_mono ⟨norm_nonneg α₀, hx_le⟩ ⟨zero_le_one, le_rfl⟩ hx_le
    have hid : x + (1 - x ^ 2) / 2 +
        ∑ j ∈ Finset.Icc 1 m, c j * (1 - x ^ 2) ^ (2 * j) * A ^ (2 * j) - 1 =
        ((1 - x ^ 2) / 2) * J x := by
      dsimp only [J]
      have hrat : ((1 - x ^ 2) / 2) * (1 - 2 / (1 + x)) = x + (1 - x ^ 2) / 2 - 1 := by
        field_simp [(by linarith [norm_nonneg α₀] : 1 + x ≠ 0)]; ring
      have hpow_sum : ((1 - x ^ 2) / 2) * (2 * ∑ j ∈ Finset.Icc 1 m,
          c j * (1 - x ^ 2) ^ (2 * j - 1) * A ^ (2 * j)) =
          ∑ j ∈ Finset.Icc 1 m, c j * (1 - x ^ 2) ^ (2 * j) * A ^ (2 * j) := by
        rw [← mul_assoc, show ((1 - x ^ 2) / 2) * 2 = 1 - x ^ 2 by ring, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj1 := (Finset.mem_Icc.mp hj).1
        rw [show c j * (1 - x ^ 2) ^ (2 * j - 1) * A ^ (2 * j) =
            (c j * A ^ (2 * j)) * (1 - x ^ 2) ^ (2 * j - 1) by ring,
          mul_left_comm (1 - x ^ 2), ← pow_succ' (1 - x ^ 2) (2 * j - 1),
          show 2 * j - 1 + 1 = 2 * j by omega]; ring
      rw [mul_add, hrat, hpow_sum]; ring
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (1 - x ^ 2) / 2) hJx]

/-- **Shifted-center unit-ball area Bohr inequality (Lemma 3.1)**: for `γ ∈ B(0, 1)`, unit-ball
holomorphic `g` on `B(0, 1)` with scalar initial value `maclaurinCoeffAt g γ 0 = α₀ • 1`,
`shiftedAreaPolyCoeffCond c m`, and `0 ≤ ρ ≤ (1 - ‖γ‖ ^ 2) / (3 + ‖γ‖)`, the Bohr–area sum
at `γ` is at most `1`. -/
theorem lemma31_ball_area_bohr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {γ : ℂ} (hγ : γ ∈ ball (0 : ℂ) 1)
    {g : ℂ → H →L[ℂ] H} (hg : IsUnitBallHolomorphicOn (ball 0 1) g)
    {α₀ : ℂ} (hα₀ : maclaurinCoeffAt g γ 0 = α₀ • (1 : H →L[ℂ] H))
    {c : ℕ → ℝ} {m : ℕ} (hc : shiftedAreaPolyCoeffCond c m)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ (1 - ‖γ‖ ^ 2) / (3 + ‖γ‖)) :
    ‖maclaurinCoeffAt g γ 0‖ +
      (∑' n : ℕ, ‖maclaurinCoeffAt g γ (n + 1)‖ * ρ ^ (n + 1)) +
      shiftedAreaPoly c m
        (opSubdiskArea (fun w ↦ g (γ + ((1 - ‖γ‖ : ℝ) : ℂ) * w)) ρ) ≤ 1 :=
  lemma31_ball_area_bohr_of_le hγ hg hα₀ hc.1 hρ0 hρ (by norm_num)
    (subdiskArea_factor_le_three_eighths (norm_nonneg γ) (mem_ball_zero_iff.mp hγ) hρ0 hρ) hc.2.le

/-- **Necessity of scalar `g γ` in Lemma 3.1**: on `ℂ²` at `γ = 0`, without requiring
`maclaurinCoeffAt g 0 0 = α₀ • 1`, `g z = P₀ + z • P₁` violates the Lemma 3.1 inequality for
every `0 < ρ ≤ 1 / 3`. -/
theorem exists_counterexample_lem31_nonscalar_a0_finTwo :
    ∃ g : ℂ → EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) g ∧
      (¬ ∃ α₀ : ℂ, maclaurinCoeffAt g 0 0 =
        α₀ • (1 : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ∧
      ∀ (c : ℕ → ℝ) (m : ℕ), (∀ j ∈ Finset.Icc 1 m, 0 ≤ c j) →
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 / 3 →
        1 < ‖maclaurinCoeffAt g 0 0‖ +
          (∑' n : ℕ, ‖maclaurinCoeffAt g 0 (n + 1)‖ * ρ ^ (n + 1)) +
          shiftedAreaPoly c m
            (opSubdiskArea (fun w ↦ g (0 + ((1 - ‖(0 : ℂ)‖ : ℝ) : ℂ) * w)) ρ) := by
  let H := EuclideanSpace ℂ (Fin 2)
  let ψ : Fin 2 → ℂ → ℂ := fun k z ↦ if k = 0 then 1 else z
  let g : ℂ → H →L[ℂ] H := diagProjOp ψ
  have hg : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) g := diagProjOp_isUnitBallHolomorphicOn
    (fun k ↦ by
      fin_cases k
      · exact differentiableOn_const _
      · exact differentiable_id.differentiableOn)
    (fun k z hz ↦ by fin_cases k <;> simp [ψ, (mem_ball_zero_iff.mp hz).le])
  have hnonscalar : ¬ ∃ α₀ : ℂ, maclaurinCoeffAt g 0 0 = α₀ • (1 : H →L[ℂ] H) := by
    rintro ⟨α₀, hα⟩
    have hg0 : g 0 = α₀ • (1 : H →L[ℂ] H) := by simpa using hα
    let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
    let e₁ : H := EuclideanSpace.single 1 (1 : ℂ)
    have h00 : (diagProjOp ψ 0 e₀).ofLp 0 = (α₀ • e₀).ofLp 0 :=
      congrArg (fun v : H ↦ v.ofLp 0) (congrArg (· e₀) hg0)
    have h11 : (diagProjOp ψ 0 e₁).ofLp 1 = (α₀ • e₁).ofLp 1 :=
      congrArg (fun v : H ↦ v.ofLp 1) (congrArg (· e₁) hg0)
    rw [diagProjOp_coord] at h00 h11
    simp only [ψ, ↓reduceIte, Fin.isValue, Fin.reduceEq, show e₀.ofLp 0 = 1 by simp [e₀],
      show e₁.ofLp 1 = 1 by simp [e₁], mul_one] at h00 h11
    exact absurd (h00.trans h11.symm) one_ne_zero
  have hg0_norm : ‖maclaurinCoeffAt g 0 0‖ = 1 := by
    rw [maclaurinCoeffAt_zero]
    refine le_antisymm (hg.norm_le_one (mem_ball_self zero_lt_one)) ?_
    let e₀ : H := EuclideanSpace.single 0 (1 : ℂ)
    have he₀ : ‖e₀‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)).1 0
    have h1 : (1 : ℝ) ≤ ‖g 0 e₀‖ := by
      have h0 : ‖(diagProjOp ψ 0 e₀).ofLp 0‖ = 1 := by rw [diagProjOp_coord]; simp [ψ, e₀]
      exact h0.symm.trans_le (PiLp.norm_apply_le _ _)
    linarith [(g 0).le_opNorm e₀, show ‖g 0‖ * ‖e₀‖ = ‖g 0‖ by rw [he₀, mul_one]]
  have hg1_norm : (1 : ℝ) ≤ ‖maclaurinCoeffAt g 0 1‖ := by
    have hcoeff : maclaurinCoeff (ψ 1) 1 = 1 := by
      rw [show ψ 1 = fun z : ℂ ↦ z ^ 1 • (1 : ℂ) from funext fun _ ↦ by simp [ψ],
        maclaurinCoeff_pow_smul (differentiableOn_const (1 : ℂ)) 1 1]; simp
    have h := norm_maclaurinCoeff_diagProjOp_ge hg.1 1 1
    rwa [hcoeff, norm_one] at h
  refine ⟨g, hg, hnonscalar, fun c m hc ρ hρ0 hρ1 ↦ ?_⟩
  have hs : Summable fun n : ℕ ↦ ‖maclaurinCoeffAt g 0 (n + 1)‖ * ρ ^ (n + 1) := by
    simpa only [maclaurinCoeff_def, maclaurinCoeffAt_def] using (summable_nat_add_iff 1).mpr
      (summable_norm_maclaurinCoeff_mul_pow hg.1 hρ0.le (hρ1.trans_lt (by norm_num)))
  have hρ_le : ρ ≤ ∑' n : ℕ, ‖maclaurinCoeffAt g 0 (n + 1)‖ * ρ ^ (n + 1) :=
    (by nlinarith : ρ ≤ ‖maclaurinCoeffAt g 0 1‖ * ρ ^ 1).trans
      (hs.le_tsum 0 fun _ _ ↦ by positivity)
  linarith [shiftedAreaPoly_nonneg hc
    (opSubdiskArea_nonneg (fun w ↦ g (0 + ((1 - ‖(0 : ℂ)‖ : ℝ) : ℂ) * w)) ρ)]

end Lemma31

/-! ### Section 3: Shifted-Disk Area Bohr Inequality (Theorem 3.2) and Sharpness -/

section Theorem32

private lemma shiftedDisk_area_bohr_of_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {c : ℕ → ℝ} {m : ℕ} (hc_nn : ∀ j ∈ Finset.Icc 1 m, 0 ≤ c j)
    {r A : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1 + γ) / (3 + γ))
    (hA0 : 0 ≤ A) (hrA : (r * (1 - γ)) / (1 - (r * (1 - γ)) ^ 2) ≤ A)
    (hc_sum : ∑ j ∈ Finset.Icc 1 m,
      (2 * (2 * (j : ℝ) - 1)) * c j * areaWeightD j * A ^ (2 * j) ≤ 1) :
    opBohrMajorant f r + shiftedAreaPoly c m (opSubdiskArea f (r * (γ - 1))) ≤ 1 := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h1γc : ((1 - γ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1γ.ne'
  let g : ℂ → H →L[ℂ] H := fun z ↦ f ((z - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ))
  have hg_maps : MapsTo (fun z : ℂ ↦ (z - (γ : ℂ)) / ((1 - γ : ℝ) : ℂ))
      (ball 0 1) (shiftedDisk γ) := fun z hz ↦ by
    rw [mem_shiftedDisk_iff_norm_affine_lt_one hγ1, mul_div_cancel₀ _ h1γc, sub_add_cancel]
    exact mem_ball_zero_iff.mp hz
  have hg : IsUnitBallHolomorphicOn (ball 0 1) g :=
    hf.comp_mapsTo ((differentiableOn_id.sub_const _).div_const _) hg_maps
  have hγ_ball : (γ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hγ0]; exact hγ1
  have hγ_norm : ‖(γ : ℂ)‖ = γ := Complex.norm_of_nonneg hγ0
  have hG_eq : ∀ w : ℂ, g ((γ : ℂ) + ((1 - ‖(γ : ℂ)‖ : ℝ) : ℂ) * w) = f w := fun w ↦ by
    dsimp [g]; rw [hγ_norm, add_sub_cancel_left, mul_div_cancel_left₀ _ h1γc]
  have hcoeff_f : ∀ n : ℕ,
      maclaurinCoeff f n = ((1 - γ : ℝ) : ℂ) ^ n • maclaurinCoeffAt g (γ : ℂ) n := fun n ↦ by
    refine maclaurinCoeff_eq_of_hasSum_ball (f := f)
      (c := fun k ↦ ((1 - γ : ℝ) : ℂ) ^ k • maclaurinCoeffAt g (γ : ℂ) k) (fun w hw ↦ ?_) n
    have hmem : (γ : ℂ) + ((1 - γ : ℝ) : ℂ) * w ∈ ball (γ : ℂ) (1 - ‖(γ : ℂ)‖) := by
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg h1γ.le, hγ_norm]
      exact mul_lt_of_lt_one_right h1γ (mem_ball_zero_iff.mp hw)
    have hts := Complex.hasSum_taylorSeries_on_ball
      (hg.1.mono (ball_sub_norm_subset_ball_one (γ : ℂ))) hmem
    rw [show g ((γ : ℂ) + ((1 - γ : ℝ) : ℂ) * w) = f w by
      have h := hG_eq w; rwa [hγ_norm] at h] at hts
    exact hts.congr_fun fun k ↦ by
      rw [add_sub_cancel_left, maclaurinCoeffAt_def, mul_pow, smul_smul, smul_smul, smul_smul]
      congr 1; ring
  set ρ := r * (1 - γ)
  have hρ_le : ρ ≤ (1 - ‖(γ : ℂ)‖ ^ 2) / (3 + ‖(γ : ℂ)‖) := by
    have h3 : 0 < 3 + γ := by linarith
    rw [hγ_norm, le_div_iff₀ h3]; nlinarith [(le_div_iff₀ h3).mp hr]
  have hg0 : maclaurinCoeffAt g (γ : ℂ) 0 = a₀ • (1 : H →L[ℂ] H) := by
    simpa using (hcoeff_f 0).symm.trans ha₀
  have hlem := lemma31_ball_area_bohr_of_le hγ_ball hg hg0 hc_nn (mul_nonneg hr0 h1γ.le) hρ_le hA0
    hrA hc_sum
  have hr1 : r < 1 := hr.trans_lt (by rw [div_lt_one (by linarith)]; linarith)
  have hf_diff := (hf.mono (ball_zero_one_subset_shiftedDisk hγ0 hγ1)).differentiableOn
  have hmaj_eq : opBohrMajorant f r = ‖maclaurinCoeffAt g (γ : ℂ) 0‖ +
      ∑' n : ℕ, ‖maclaurinCoeffAt g (γ : ℂ) (n + 1)‖ * ρ ^ (n + 1) := by
    rw [opBohrMajorant_eq_norm_zero_add_tsum hf_diff hr0 hr1, ← maclaurinCoeff_zero f, hcoeff_f 0,
      pow_zero, one_smul]
    congr 1; refine tsum_congr fun n ↦ ?_
    rw [hcoeff_f (n + 1), norm_smul, norm_pow, Complex.norm_of_nonneg h1γ.le, mul_pow]; ring
  have harea_eq : opSubdiskArea (fun w ↦ g ((γ : ℂ) + ((1 - ‖(γ : ℂ)‖ : ℝ) : ℂ) * w)) ρ =
      opSubdiskArea f (r * (γ - 1)) := by
    rw [show (fun w ↦ g ((γ : ℂ) + ((1 - ‖(γ : ℂ)‖ : ℝ) : ℂ) * w)) = f from funext hG_eq,
      show r * (γ - 1) = -ρ by dsimp [ρ]; ring, opSubdiskArea_neg]
  rw [← hmaj_eq, harea_eq] at hlem; exact hlem

/-- **Shifted-disk subdisk-area polynomial Bohr inequality (Theorem 3.2)**: for `0 ≤ γ < 1`,
unit-ball holomorphic `f` on `shiftedDisk γ` with scalar initial value
`maclaurinCoeff f 0 = a₀ • 1`, `shiftedAreaPolyCoeffCond c m`, and `0 ≤ r ≤ (1 + γ) / (3 + γ)`,
we have `opBohrMajorant f r + shiftedAreaPoly c m (opSubdiskArea f (r * (γ - 1))) ≤ 1`. -/
theorem thm32_shiftedDisk_area_bohr {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {f : ℂ → H →L[ℂ] H} (hf : IsUnitBallHolomorphicOn (shiftedDisk γ) f)
    {a₀ : ℂ} (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H))
    {c : ℕ → ℝ} {m : ℕ} (hc : shiftedAreaPolyCoeffCond c m)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ (1 + γ) / (3 + γ)) :
    opBohrMajorant f r + shiftedAreaPoly c m (opSubdiskArea f (r * (γ - 1))) ≤ 1 := by
  have hρ_le : r * (1 - γ) ≤ (1 - γ ^ 2) / (3 + γ) := by
    have h3 : 0 < 3 + γ := by linarith
    rw [le_div_iff₀ h3]; nlinarith [(le_div_iff₀ h3).mp hr]
  exact shiftedDisk_area_bohr_of_le hγ0 hγ1 hf ha₀ hc.1 hr0 hr (by norm_num)
    (subdiskArea_factor_le_three_eighths hγ0 hγ1 (mul_nonneg hr0 (sub_nonneg.mpr hγ1.le)) hρ_le)
    hc.2.le

/-- **Sharpness of the Bohr radius `(1 + γ) / (3 + γ)` in Theorem 3.2**: for `0 ≤ γ < 1`,
`shiftedAreaPolyCoeffCond c m`, and `(1 + γ) / (3 + γ) < r < 1` on any nontrivial Hilbert space
`H`, `shiftedMoebiusOp γ a` (with `‖a₀‖ < 1`) violates the Theorem 3.2 inequality. -/
theorem exists_thm32_radius_gt {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Nontrivial H] {γ r : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hr1 : (1 + γ) / (3 + γ) < r) (hr2 : r < 1)
    {c : ℕ → ℝ} {m : ℕ} (hc : shiftedAreaPolyCoeffCond c m) :
    ∃ (f : ℂ → H →L[ℂ] H) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk γ) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H) ∧
      1 < opBohrMajorant f r + shiftedAreaPoly c m (opSubdiskArea f (r * (γ - 1))) := by
  obtain ⟨f, a₀, hf, ha₀_lt, ha₀_eq, hmaj⟩ := theoremC_sharpness (H := H) hγ0 hγ1 hr1 hr2
  exact ⟨f, a₀, hf, ha₀_lt, ha₀_eq,
    by linarith [shiftedAreaPoly_nonneg hc.1 (opSubdiskArea_nonneg f (r * (γ - 1)))]⟩

/-- **Sharpness of `c₁ = 8 / 9` when `γ = 0, m = 1`**: for every `c₁ > 8 / 9`, there exist `N ≥ 1`
and a diagonal Möbius-block operator map `f` on `shiftedDisk 0 = B(0, 1)` into `B(ℂ^N)` with
scalar initial value `a • 1` (`‖a‖ < 1`) such that
`1 < opBohrMajorant f (1 / 3) + c₁ * opSubdiskArea f ((1 / 3) * (0 - 1))`. -/
theorem exists_counterexample_thm32_gamma_zero_m_one_gt_eight_ninths {c₁ : ℝ}
    (hc₁ : (8 / 9 : ℝ) < c₁) :
    ∃ (N : ℕ) (f : ℂ → EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) (a₀ : ℂ),
      IsUnitBallHolomorphicOn (shiftedDisk 0) f ∧ ‖a₀‖ < 1 ∧
      maclaurinCoeff f 0 = a₀ • (1 : EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin N)) ∧
      1 < opBohrMajorant f (1 / 3) + c₁ * opSubdiskArea f ((1 / 3 : ℝ) * (0 - 1)) := by
  have h16 : (0 : ℝ) < c₁ * (9 / 64) * (1 + 1) ^ 2 - 1 / 2 := by linarith
  have hcont : ContinuousAt (fun x : ℝ ↦ c₁ * (9 / 64) * (1 + x) ^ 2 - 1 / 2) 1 := by fun_prop
  obtain ⟨a, ⟨ha0, ha1⟩, hga⟩ := (nhdsLT_neBot (1 : ℝ)).nonempty_of_mem <|
    Filter.inter_mem (Ioo_mem_nhdsLT zero_lt_one)
      ((hcont.tendsto.mono_left nhdsWithin_le_nhds) (Ioi_mem_nhds h16))
  have hlim : 1 < a + (1 - a ^ 2) * (1 / 2) + c₁ * (1 - a ^ 2) ^ 2 * (9 / 64) := by
    have hid : a + (1 - a ^ 2) * (1 / 2) + c₁ * (1 - a ^ 2) ^ 2 * (9 / 64) - 1 =
        (1 - a) ^ 2 * (c₁ * (9 / 64) * (1 + a) ^ 2 - 1 / 2) := by ring
    linarith [mul_pos (pow_pos (sub_pos.mpr ha1) 2) hga]
  have hs_lin : HasSum (fun n : ℕ ↦ (1 / 3 : ℝ) ^ (n + 1)) (1 / 2) :=
    (((hasSum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1)).mul_left
      (1 / 3)).congr_fun fun n ↦ pow_succ' (1 / 3 : ℝ) n).trans_eq (by norm_num)
  have hs_area : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 / 9 : ℝ) ^ (n + 1)) (9 / 64) := by
    have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1 / 9 : ℝ)‖ < 1)).mul_left (1 / 9 : ℝ)
    refine (h.congr_fun fun n ↦ ?_).trans_eq (by norm_num)
    simp only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]; rw [pow_succ']; ring
  have htend : Tendsto (fun N : ℕ ↦
      a + (1 - a ^ 2) * ∑ n ∈ Finset.range N, (1 / 3 : ℝ) ^ (n + 1) +
        c₁ * (1 - a ^ 2) ^ 2 * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * (1 / 9 : ℝ) ^ (n + 1))
      atTop (𝓝 (a + (1 - a ^ 2) * (1 / 2) + c₁ * (1 - a ^ 2) ^ 2 * (9 / 64))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hs_lin.tendsto_sum_nat)).add
      (tendsto_const_nhds.mul hs_area.tendsto_sum_nat)
  obtain ⟨N, hN1, hN_gt⟩ := ((Filter.eventually_ge_atTop 1).and (htend (Ioi_mem_nhds hlim))).exists
  rw [Set.mem_Ioi] at hN_gt
  let H := EuclideanSpace ℂ (Fin N)
  let ψ : Fin N → ℂ → ℂ := fun k z ↦ Complex.diskMoebiusAdd a (z ^ (k.val + 1))
  let f : ℂ → H →L[ℂ] H := diagProjOp ψ
  have hsc_m : Complex.IsDiskSchur (Complex.diskMoebiusAdd a) :=
    Complex.isDiskSchur_diskMoebiusAdd ⟨by linarith, ha1.le⟩
  have hpow_maps : ∀ k : Fin N, MapsTo (fun z : ℂ ↦ z ^ (k.val + 1)) (ball 0 1) (ball 0 1) :=
    fun _ z hz ↦ by
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (Nat.succ_ne_zero _)
  have hf_ball : IsUnitBallHolomorphicOn (ball (0 : ℂ) 1) f :=
    diagProjOp_isUnitBallHolomorphicOn
      (fun k ↦ hsc_m.differentiableOn.comp (differentiable_pow (k.val + 1)).differentiableOn
        (hpow_maps k))
      (fun k _ hz ↦ hsc_m.norm_le_one (hpow_maps k hz))
  have hf : IsUnitBallHolomorphicOn (shiftedDisk 0) f := by rwa [shiftedDisk_zero]
  have hf0 : maclaurinCoeff f 0 = (a : ℂ) • (1 : H →L[ℂ] H) := by
    rw [maclaurinCoeff_zero]; ext x
    have hdiff0 : ‖f 0 x - (a : ℂ) • x‖ ^ 2 ≤ 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine (Finset.sum_eq_zero fun j _ ↦ ?_).le
      have hψ0 : ψ j 0 = (a : ℂ) := by
        simp [ψ, Complex.diskMoebiusAdd_apply, zero_pow (Nat.succ_ne_zero _)]
      have hsub : (f 0 x - (a : ℂ) • x).ofLp j = 0 := by
        change (f 0 x).ofLp j - (a : ℂ) * x.ofLp j = 0
        rw [diagProjOp_coord, hψ0, sub_self]
      rw [hsub, norm_zero, sq, mul_zero]
    have hz : f 0 x = (a : ℂ) • x :=
      sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith [norm_nonneg (f 0 x - (a : ℂ) • x)]))
    rw [hz]; rfl
  have hcoeff_ge : ∀ k : Fin N, 1 - a ^ 2 ≤ ‖maclaurinCoeff f (k.val + 1)‖ := by
    intro k
    set m := k.val + 1
    let g : ℂ → ℂ := fun z ↦ ((1 - a ^ 2 : ℝ) : ℂ) * (1 + (a : ℂ) * z ^ m)⁻¹
    have hden_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 + (a : ℂ) * z ^ m ≠ 0 := fun z hz h0 ↦ by
      have hlt : ‖(a : ℂ) * z ^ m‖ < 1 := by
        rw [norm_mul, norm_pow, Complex.norm_of_nonneg ha0.le]
        have hzm : ‖z‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
        nlinarith [mul_le_of_le_one_right ha0.le hzm]
      have h1 : ‖(a : ℂ) * z ^ m‖ = 1 := by
        rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one]
      linarith
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) := fun z hz ↦
      (((differentiableWithinAt_const (1 : ℂ)).add
        ((differentiableWithinAt_const _).mul (differentiableWithinAt_id.pow m))).inv
        (hden_ne z hz)).const_mul _
    have hψ_decomp : EqOn (ψ k) (fun z ↦ (a : ℂ) + z ^ m • g z) (ball 0 1) := fun z hz ↦ by
      have hne := hden_ne z hz; dsimp only [ψ, g, m] at hne ⊢
      rw [Complex.diskMoebiusAdd_apply, smul_eq_mul]; field_simp [hne]; push_cast; ring
    have hψ_coeff : maclaurinCoeff (ψ k) m = ((1 - a ^ 2 : ℝ) : ℂ) := by
      rw [maclaurinCoeff_congr hψ_decomp m]
      have hcd1 : ContDiffAt ℂ m (fun _ : ℂ ↦ (a : ℂ)) 0 := contDiffAt_const
      have hcd2 : ContDiffAt ℂ m (fun z : ℂ ↦ z ^ m • g z) 0 :=
        (((differentiable_pow m).differentiableOn.smul hg_diff).contDiffOn isOpen_ball
          |>.contDiffAt (ball_mem_nhds 0 one_pos)).of_le (le_top : (m : WithTop ℕ∞) ≤ ⊤)
      rw [maclaurinCoeff_def, iteratedDeriv_fun_add hcd1 hcd2, smul_add,
        ← maclaurinCoeff_def, ← maclaurinCoeff_def, maclaurinCoeff_const,
        ite_eq_right_iff.mpr (fun hm0 ↦ absurd hm0 (Nat.succ_ne_zero _)), zero_add,
        maclaurinCoeff_pow_smul hg_diff m m, ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h),
        Nat.sub_self, maclaurinCoeff_zero]
      simp [g]
    have hge := norm_maclaurinCoeff_diagProjOp_ge hf_ball.1 k m
    rwa [hψ_coeff, Complex.norm_of_nonneg (by nlinarith : 0 ≤ 1 - a ^ 2)] at hge
  have hH_nt : Nontrivial H := ⟨⟨EuclideanSpace.single ⟨0, hN1⟩ (1 : ℂ), 0, fun h ↦ by
    have := congrArg norm h
    rw [(EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin N)).1 ⟨0, hN1⟩, norm_zero] at this
    norm_num at this⟩⟩
  have hf0_norm : ‖f 0‖ = a := by
    have : ‖maclaurinCoeff f 0‖ = a := by
      rw [hf0, norm_smul_one_eq, Complex.norm_of_nonneg ha0.le]
    simpa using this
  have hlin_ge : (1 - a ^ 2) * ∑ n ∈ Finset.range N, (1 / 3 : ℝ) ^ (n + 1) ≤
      ∑' n : ℕ, ‖maclaurinCoeff f (n + 1)‖ * (1 / 3 : ℝ) ^ (n + 1) := by
    have hs1 := (summable_nat_add_iff 1).mpr
      (summable_norm_maclaurinCoeff_mul_pow hf_ball.1 (by norm_num) (by norm_num : (1 / 3 : ℝ) < 1))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (hs1.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
    exact mul_le_mul_of_nonneg_right (hcoeff_ge ⟨n, Finset.mem_range.mp hn⟩) (by positivity)
  have harea_ge : (1 - a ^ 2) ^ 2 * ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * (1 / 9 : ℝ) ^ (n + 1) ≤
      opSubdiskArea f ((1 / 3 : ℝ) * (0 - 1)) := by
    rw [show (1 / 3 : ℝ) * (0 - 1) = -(1 / 3 : ℝ) by ring, opSubdiskArea_neg,
      opSubdiskArea_eq_tsum_succ hf_ball.1 (by norm_num) (by norm_num)]
    have hs2 := (summable_nat_add_iff 1).mpr
      (summable_mul_norm_maclaurinCoeff_sq_mul_pow (r := (1 / 3 : ℝ)) hf_ball.1 (by norm_num)
        (by norm_num))
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun n hn ↦ ?_).trans
      (hs2.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)
    have hc_sq : (1 - a ^ 2) ^ 2 ≤ ‖maclaurinCoeff f (n + 1)‖ ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) (hcoeff_ge ⟨n, Finset.mem_range.mp hn⟩) 2
    rw [show (1 / 3 : ℝ) ^ (2 * (n + 1)) = (1 / 9 : ℝ) ^ (n + 1) by rw [pow_mul]; norm_num,
      Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right hc_sq
      (by positivity : 0 ≤ ((n : ℝ) + 1) * (1 / 9 : ℝ) ^ (n + 1))
    linarith
  have hmaj_eq := opBohrMajorant_eq_norm_zero_add_tsum hf_ball.1
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num : (1 / 3 : ℝ) < 1)
  have hmul_area := mul_le_mul_of_nonneg_left harea_ge (by linarith : 0 ≤ c₁)
  rw [← mul_assoc] at hmul_area
  exact ⟨N, f, (a : ℂ), hf, by rwa [Complex.norm_of_nonneg ha0.le], hf0, by linarith⟩

/-- **Non-sharpness of the coefficient condition in Theorem 3.2 when `γ > 0`**: at `γ = 1 / 2`
and `m = 1` (where `shiftedAreaPolyCoeffCond c 1` forces `c 1 = 8 / 9`), the strictly larger
coefficient `c₁ = 5 / 4 > 8 / 9` satisfies the Theorem 3.2 area-Bohr inequality for every
unit-ball holomorphic map `f` on `shiftedDisk (1 / 2)` with scalar initial value and every
`0 ≤ r ≤ (1 + 1 / 2) / (3 + 1 / 2) = 3 / 7`. -/
theorem thm32_strictly_larger_c1_when_gamma_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk (1 / 2)) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ (1 + (1 / 2 : ℝ)) / (3 + 1 / 2)) :
    (∀ c : ℕ → ℝ, shiftedAreaPolyCoeffCond c 1 → c 1 < 5 / 4) ∧
      opBohrMajorant f r + (5 / 4 : ℝ) * opSubdiskArea f (r * ((1 / 2 : ℝ) - 1)) ≤ 1 := by
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · have hsum := hc.2
    rw [show (Finset.Icc (1 : ℕ) 1) = {1} by decide, Finset.sum_singleton,
      Nat.cast_one, areaWeightD_one] at hsum
    linarith
  · have hρ14 : r * (1 - 1 / 2) ≤ 3 / 14 := by linarith
    have hrA : (r * (1 - 1 / 2)) / (1 - (r * (1 - 1 / 2)) ^ 2) ≤ 42 / 187 := by
      rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
      have hdiff : 42 * (1 - (r * (1 - 1 / 2)) ^ 2) - 187 * (r * (1 - 1 / 2)) =
          (3 / 14 - r * (1 - 1 / 2)) * (42 * (r * (1 - 1 / 2)) + 196) := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hρ14)
        (by positivity : 0 ≤ 42 * (r * (1 - 1 / 2)) + 196)]
    have hsum : ∑ j ∈ Finset.Icc (1 : ℕ) 1, (2 * (2 * (j : ℝ) - 1)) * (5 / 4 : ℝ) *
        areaWeightD j * (42 / 187 : ℝ) ^ (2 * j) ≤ 1 := by
      rw [show (Finset.Icc (1 : ℕ) 1) = {1} by decide, Finset.sum_singleton,
        Nat.cast_one, areaWeightD_one]
      norm_num
    have hbd := shiftedDisk_area_bohr_of_le (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1) hf ha₀
      (fun _ _ ↦ by norm_num) hr0 hr (by norm_num) hrA hsum
    simpa [shiftedAreaPoly_def] using hbd

/-- **Non-sharpness of the coefficient condition in Theorem 3.2 when `m = 2` and `γ = 0`**:
for `c 1 = 4 / 9` and `c 2 = (1 / 2) / (6 * areaWeightD 2 * (3 / 8) ^ 4)`, we have
`shiftedAreaPolyCoeffCond c 2` and `4 / 9 < 1 / 2`, yet replacing `c 1` by `1 / 2` alongside the
same `c 2` still satisfies the Theorem 3.2 area-Bohr inequality for every unit-ball holomorphic
map `f` on `shiftedDisk 0` with scalar initial value and every `0 ≤ r ≤ 1 / 3`. -/
theorem thm32_strictly_larger_c1_when_m_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {f : ℂ → H →L[ℂ] H}
    (hf : IsUnitBallHolomorphicOn (shiftedDisk 0) f) {a₀ : ℂ}
    (ha₀ : maclaurinCoeff f 0 = a₀ • (1 : H →L[ℂ] H)) {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 1 / 3) :
    shiftedAreaPolyCoeffCond
        (fun j ↦ if j = 1 then 4 / 9 else (1 / 2 : ℝ) / (6 * areaWeightD 2 * (3 / 8 : ℝ) ^ 4))
        2 ∧
      (4 / 9 : ℝ) < 1 / 2 ∧
      opBohrMajorant f r +
        ((1 / 2 : ℝ) * opSubdiskArea f (r * ((0 : ℝ) - 1)) +
          ((1 / 2 : ℝ) / (6 * areaWeightD 2 * (3 / 8 : ℝ) ^ 4)) *
            opSubdiskArea f (r * ((0 : ℝ) - 1)) ^ 2) ≤ 1 := by
  let c₂ : ℝ := (1 / 2 : ℝ) / (6 * areaWeightD 2 * (3 / 8 : ℝ) ^ 4)
  have hd2_pos : 0 < areaWeightD 2 := areaWeightD_pos (by decide)
  have hc_cond : shiftedAreaPolyCoeffCond (fun j ↦ if j = 1 then 4 / 9 else c₂) 2 := by
    refine ⟨fun j _ ↦ by dsimp [c₂]; split_ifs <;> positivity, ?_⟩
    rw [show (Finset.Icc (1 : ℕ) 2) = {1, 2} by decide, Finset.sum_pair (by decide)]
    simp only [↓reduceIte, OfNat.ofNat_ne_one, Nat.cast_one, Nat.cast_ofNat, areaWeightD_one, c₂]
    field_simp [hd2_pos.ne']; norm_num
  refine ⟨hc_cond, by norm_num, ?_⟩
  rcases subsingleton_or_nontrivial H with _ | _
  · simp [Subsingleton.elim _ (0 : H →L[ℂ] H), opBohrMajorant_def, opSubdiskArea_def]
  · set x := ‖a₀‖
    have hx1 : x ≤ 1 := by
      have h0 : f 0 = a₀ • (1 : H →L[ℂ] H) := by simpa using ha₀
      have hg0 := hf.norm_le_one (zero_mem_shiftedDisk le_rfl zero_lt_one)
      rwa [h0, norm_smul_one_eq] at hg0
    have hr1 : r < 1 := hr.trans_lt (by norm_num)
    have h1x2 : 0 ≤ 1 - x ^ 2 := by nlinarith [norm_nonneg a₀]
    have hf_diff := (hf.mono (ball_zero_one_subset_shiftedDisk le_rfl zero_lt_one)).differentiableOn
    have hcoeff : ∀ n : ℕ, ‖maclaurinCoeff f (n + 1)‖ ≤ 1 - x ^ 2 := fun n ↦ by
      have h := norm_maclaurinCoeff_le_lambdaH_mul
        (ball_zero_one_subset_shiftedDisk le_rfl zero_lt_one) hf ha₀ (Nat.succ_pos n)
      rw [lambdaH_shiftedDisk H le_rfl zero_lt_one] at h; norm_num at h; exact h
    have hmaj_le : opBohrMajorant f r ≤ x + (1 - x ^ 2) / 2 := by
      have hf0 : ‖f 0‖ = x := by
        have h0 : f 0 = a₀ • (1 : H →L[ℂ] H) := by simpa using ha₀
        rw [h0, norm_smul_one_eq]
      have hs_rhs : Summable fun n : ℕ ↦ ((1 - x ^ 2) * r) * r ^ n :=
        (summable_geometric_of_lt_one hr0 hr1).mul_left _
      have hs_lhs : Summable fun n : ℕ ↦ ‖maclaurinCoeff f (n + 1)‖ * r ^ (n + 1) :=
        (summable_nat_add_iff 1).mpr (summable_norm_maclaurinCoeff_mul_pow hf_diff hr0 hr1)
      have hts := hs_lhs.tsum_le_tsum (fun n ↦ by
        rw [show ((1 - x ^ 2) * r) * r ^ n = (1 - x ^ 2) * r ^ (n + 1) by ring]
        exact mul_le_mul_of_nonneg_right (hcoeff n) (pow_nonneg hr0 _)) hs_rhs
      rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr1] at hts
      have hrr : r * (1 - r)⁻¹ ≤ 1 / 2 := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ (sub_pos.mpr hr1) two_pos]; linarith
      rw [opBohrMajorant_eq_norm_zero_add_tsum hf_diff hr0 hr1, hf0]
      nlinarith [mul_le_mul_of_nonneg_left hrr h1x2]
    have hS_le : opSubdiskArea f (r * ((0 : ℝ) - 1)) ≤ (9 / 64 : ℝ) * (1 - x ^ 2) ^ 2 := by
      rw [show r * ((0 : ℝ) - 1) = -r by ring, opSubdiskArea_neg]
      have hr38 : r / (1 - r ^ 2) ≤ 3 / 8 := by
        rw [div_le_div_iff₀ (by nlinarith) (by norm_num)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hr) (by positivity : 0 ≤ 3 * r + 9)]
      have h1 := opSubdiskArea_le_of_coeff_bound hf_diff hcoeff hr0 hr1
      rw [show (1 - x ^ 2) ^ 2 * r ^ 2 / (1 - r ^ 2) ^ 2 =
          (r / (1 - r ^ 2)) ^ 2 * (1 - x ^ 2) ^ 2 by rw [div_pow]; ring] at h1
      have hsq : (r / (1 - r ^ 2)) ^ 2 ≤ (3 / 8) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg hr0 (by nlinarith)) hr38 2
      exact h1.trans ((mul_le_mul_of_nonneg_right hsq (sq_nonneg _)).trans_eq (by ring))
    have hc2_S2_le : c₂ * opSubdiskArea f (r * ((0 : ℝ) - 1)) ^ 2 ≤
        (32 / 243 : ℝ) * (1 - x ^ 2) ^ 4 := by
      have hd2_ge : (81 / 128 : ℝ) ≤ areaWeightD 2 := by
        have h := mul_one_add_sq_mul_one_sub_sq_pow_le_areaWeightD (s := 2) (by decide)
          (a := 1 / 2) ⟨by norm_num, by norm_num⟩
        norm_num at h; exact h
      have hc2_le : c₂ * (3 / 8 : ℝ) ^ 4 ≤ 32 / 243 := by
        rw [show c₂ * (3 / 8 : ℝ) ^ 4 = 1 / (12 * areaWeightD 2) by
          dsimp only [c₂]; field_simp [hd2_pos.ne']; ring,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc c₂ * opSubdiskArea f (r * ((0 : ℝ) - 1)) ^ 2
          ≤ c₂ * ((9 / 64 : ℝ) * (1 - x ^ 2) ^ 2) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (opSubdiskArea_nonneg _ _) hS_le 2)
              (by dsimp [c₂]; positivity)
        _ = (c₂ * (3 / 8 : ℝ) ^ 4) * (1 - x ^ 2) ^ 4 := by ring
        _ ≤ (32 / 243 : ℝ) * (1 - x ^ 2) ^ 4 := mul_le_mul_of_nonneg_right hc2_le (by positivity)
    have hcub : ((1 + x) ^ 2 * (1 - x)) ^ 2 ≤ (32 / 27 : ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx1)) ?_ 2
      have hdiff : 32 / 27 - (1 + x) ^ 2 * (1 - x) = (3 * x - 1) ^ 2 * (3 * x + 5) / 27 := by ring
      nlinarith [mul_nonneg (sq_nonneg (3 * x - 1)) (by linarith [norm_nonneg a₀] : 0 ≤ 3 * x + 5)]
    have hquad_le : (9 / 64 : ℝ) * (1 + x) ^ 2 + (64 / 243 : ℝ) * ((1 + x) ^ 2 * (1 - x)) ^ 2 ≤
        1 := by
      have h1 : (1 + x) ^ 2 ≤ 4 := by nlinarith [norm_nonneg a₀]
      linarith
    have hid : (x + (1 - x ^ 2) / 2) + ((1 / 2 : ℝ) * ((9 / 64 : ℝ) * (1 - x ^ 2) ^ 2) +
          (32 / 243 : ℝ) * (1 - x ^ 2) ^ 4) - 1 =
        ((1 - x) ^ 2 / 2) *
          ((9 / 64 : ℝ) * (1 + x) ^ 2 + (64 / 243 : ℝ) * ((1 + x) ^ 2 * (1 - x)) ^ 2 - 1) := by
      ring
    have hcomb : (x + (1 - x ^ 2) / 2) + ((1 / 2 : ℝ) * ((9 / 64 : ℝ) * (1 - x ^ 2) ^ 2) +
        (32 / 243 : ℝ) * (1 - x ^ 2) ^ 4) ≤ 1 := by
      linarith [mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (1 - x) ^ 2 / 2)
        (sub_nonpos.mpr hquad_le)]
    change opBohrMajorant f r + ((1 / 2 : ℝ) * opSubdiskArea f (r * ((0 : ℝ) - 1)) +
      c₂ * opSubdiskArea f (r * ((0 : ℝ) - 1)) ^ 2) ≤ 1
    linarith

end Theorem32

end Papers.arxiv_2411_04000
