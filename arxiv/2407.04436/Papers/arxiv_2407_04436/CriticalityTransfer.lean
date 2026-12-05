module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bikram Adhikary and Md Abu Talhamainuddin Ansary, "A Tunneling Method for Nonlinear Multi-objective
Optimization Problems", arXiv:2407.04436 (2025-10-03 revision; formatted for Annals of Mathematical
Sciences and Applications, 2026), https://arxiv.org/abs/2407.04436. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_04436.Tunneling

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

/-!
# Criticality Transfer from the Tunneling Problem to `(MOP_BC)`

This module formalizes Theorem 3.1 (Section 3, lines 227–311) of Bikram Adhikary and
Md Abu Talhamainuddin Ansary, *A Tunneling Method for Nonlinear Multi-objective Optimization
Problems* (`arXiv:2407.04436`, `2025-10-03` revision `tunnel_amsa_final.tex`, formatted for
*Annals of Mathematical Sciences and Applications*, 2026), including both the statement-discrepancy
counterexamples and the repaired criticality transfer theorems:

- **Discrepancy counterexamples**:
  1. `Papers.arxiv_2407_04436.not_forall_dir_closer_to_anchor`: in `ℝⁿ` (`n ≥ 1`), the literal
     unconstrained quantifier "for every direction `d` and step size `α ∈ (0, αBar]`,
     `‖zBar + α • d - z^*‖ ≤ ‖zBar - z^*‖`" is unsatisfiable.
  2. `Papers.arxiv_2407_04436.exists_tunneling_critical_not_mop_critical`: when tunneling from a
     strict local Pareto-efficient and critical point `z^*` of a smooth non-convex `(MOP_BC)`, a
     critical and globally Pareto-efficient point `zBar` of `(TP)` with `ψ_k(zBar) < ψ_k(z^*)` need
     not be a critical point of `(MOP_BC)` without a closer-to-anchor condition.
- **Sharp repaired criticality transfer and intended-domain witnesses**:
  1. `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_feasible_closer`:
     restricting the geometric closer-to-anchor hypothesis from unconstrained `d ∈ ℝⁿ` to feasible
     box chords `d = z - zBar` (`z ∈ boxSet lb ub`) yields criticality of `zBar` for `(MOP_BC)`,
     verified jointly non-vacuous on a smooth non-convex bi-objective problem in
     `Papers.arxiv_2407_04436.exists_nontrivial_feasible_closer_theorem31_witness`.
  2. `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_descent_inward`,
     `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_step_closer`, and
     `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_obj_eq`: directional and
     equal-level criticality transfer theorems matching the proof of Theorem 3.1, verified on an
     interior-coordinate example in
     `Papers.arxiv_2407_04436.exists_nontrivial_repaired_theorem31_witness`.

## Main declarations

- `Papers.arxiv_2407_04436.not_forall_dir_closer_to_anchor`,
  `Papers.arxiv_2407_04436.exists_tunneling_critical_not_mop_critical`.
- `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_descent_inward`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_step_closer`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_feasible_closer`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_obj_eq`.
- `Papers.arxiv_2407_04436.exists_nontrivial_feasible_closer_theorem31_witness`,
  `Papers.arxiv_2407_04436.exists_nontrivial_repaired_theorem31_witness`.

## Source correspondence

Anchored to `tunnel_amsa_final.tex` (Section 3, Theorem 3.1, lines 227–311):

- Discrepancy counterexamples: `Papers.arxiv_2407_04436.not_forall_dir_closer_to_anchor`,
  `Papers.arxiv_2407_04436.exists_tunneling_critical_not_mop_critical`.
- Repaired Theorem 3.1 and non-vacuity witnesses:
  `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_feasible_closer`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_descent_inward`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_step_closer`,
  `Papers.arxiv_2407_04436.isCriticalPoint_of_tunneling_critical_of_obj_eq`,
  `Papers.arxiv_2407_04436.exists_nontrivial_feasible_closer_theorem31_witness`,
  `Papers.arxiv_2407_04436.exists_nontrivial_repaired_theorem31_witness`.

See `README.md#formalization-notes` for details on the directional hypothesis of Theorem 3.1.
-/

@[expose] public section

open Set
open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2407_04436

section Helpers

private lemma norm_sub_rpow_pos_aux {n : ℕ} {z zStar : EuclideanSpace ℝ (Fin n)} (hne : z ≠ zStar)
    (η : ℝ) : 0 < ‖z - zStar‖ ^ (2 * η) :=
  Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (2 * η)

private lemma hasFDerivAt_euclid_proj {n : ℕ} (i : Fin n) (z : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y i)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace.single i (1 : ℝ))) z := by
  refine ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt (x := z)).congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]

private lemma differentiable_euclid_proj {n : ℕ} (i : Fin n) :
    Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z i) :=
  fun z ↦ (hasFDerivAt_euclid_proj i z).differentiableAt

private lemma norm_euclid_single_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_left]
    simp
  exact le_antisymm (le_of_sq_le_sq hsq.le zero_le_one)
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma inner_self_euclid_two (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v v = (v 0) ^ 2 + (v 1) ^ 2 := by
  have hv : v = (v 0) • EuclideanSpace.single 0 1 + (v 1) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hv]
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one]
  ring

/-- Local Pareto efficiency at the origin `0 ∈ boxSet lb ub` whenever each objective `ψ z k` is
nonnegative on `boxSet lb ub ∩ Metric.ball 0 1` and vanishes at `0`. -/
private lemma isLocallyEfficient_origin_of_nonneg_on_unit_ball
    {lb ub : EuclideanSpace ℝ (Fin 2)} {ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ}
    (h0_box : (0 : EuclideanSpace ℝ (Fin 2)) ∈ boxSet lb ub)
    (hψ0 : ∀ k : Fin 2, ψ 0 k = 0)
    (hnn : ∀ z ∈ boxSet lb ub, ‖z‖ < 1 → ∀ k : Fin 2, 0 ≤ ψ z k) :
    Multiobjective.IsLocallyEfficient (boxSet lb ub) ψ 0 := by
  rw [Multiobjective.isLocallyEfficient_iff_exists_ball_pos]
  refine ⟨h0_box, 1, zero_lt_one, ⟨h0_box, Metric.mem_ball_self zero_lt_one⟩, ?_⟩
  intro z ⟨hzbox, hzball⟩ hle
  have hdist : ‖z‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hzball
  have hge0 := hnn z hzbox hdist 0
  have hge1 := hnn z hzbox hdist 1
  have hle0 : ψ z 0 ≤ 0 := (hψ0 0) ▸ hle.le 0
  have hle1 : ψ z 1 ≤ 0 := (hψ0 1) ▸ hle.le 1
  have heq : ψ z = ψ 0 := by
    ext k
    fin_cases k
    · change ψ z 0 = ψ 0 0; rw [hψ0 0]; linarith
    · change ψ z 1 = ψ 0 1; rw [hψ0 1]; linarith
  exact ne_of_lt hle heq

end Helpers

/-! ### Discrepancy counterexamples for unconstrained or unconditional criticality transfer -/

section Counterexamples

/-- In `ℝⁿ` with `n ≥ 1`, no pair `(zBar, zStar)` and positive step bound `αBar > 0` can satisfy
`‖zBar + α • d - zStar‖ ≤ ‖zBar - zStar‖` for all unconstrained directions `d ∈ ℝⁿ` and step sizes
`α ∈ (0, αBar]`: taking `d = zBar - zStar` when `zBar ≠ zStar` (or `d = e_0` when `zBar = zStar`)
strictly increases the distance to `zStar`. -/
theorem not_forall_dir_closer_to_anchor {n : ℕ} [NeZero n]
    (zBar zStar : EuclideanSpace ℝ (Fin n)) {αBar : ℝ} (hαBar : 0 < αBar) :
    ¬ ∀ (d : EuclideanSpace ℝ (Fin n)) (α : ℝ), 0 < α → α ≤ αBar →
        ‖zBar + α • d - zStar‖ ≤ ‖zBar - zStar‖ := by
  intro hall
  by_cases hne : zBar = zStar
  · subst hne
    have h := hall (EuclideanSpace.single (0 : Fin n) (1 : ℝ)) αBar hαBar le_rfl
    have hnorm : ‖zBar + αBar • EuclideanSpace.single (0 : Fin n) (1 : ℝ) - zBar‖ = αBar := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hαBar.le, norm_euclid_single_one,
        mul_one]
    rw [hnorm, sub_self, norm_zero] at h
    linarith
  · have h := hall (zBar - zStar) αBar hαBar le_rfl
    have hsub : zBar + αBar • (zBar - zStar) - zStar = (1 + αBar) • (zBar - zStar) := by
      rw [add_smul, one_smul]; abel
    have hpos : 0 < ‖zBar - zStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith)] at h
    nlinarith

/-- Without a directional closer-to-anchor hypothesis, tunneling from a strict local
Pareto-efficient and critical point `zStar` of a smooth non-convex box-constrained problem
`(MOP_BC)` can produce a point `zBar` that is simultaneously a critical point and a global
Pareto-efficient solution of `(TP)` with `ψ zBar k < ψ zStar k` for all `k`, yet fails to be a
critical point of `(MOP_BC)`.

Explicit smooth witness on `[0, 4]²` with `η = 1`, `f(x) = x⁴ - 4 x³ + 3 x²`,
`ψ₀(x, y) = f(x) + y²`, `ψ₁(x, y) = f(x) + 2 y²`, anchor `zStar = (0, 0)`, and tunneling optimum
`zBar = (2, 0)`. -/
theorem exists_tunneling_critical_not_mop_critical :
    ∃ (lb ub zStar zBar : EuclideanSpace ℝ (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (η : ℝ),
      0 < η ∧
      (∀ i, lb i < ub i) ∧
      (∀ k, Differentiable ℝ (fun z ↦ ψ z k)) ∧
      Multiobjective.IsLocallyEfficient (boxSet lb ub) ψ zStar ∧
      IsCriticalPoint lb ub ψ zStar ∧
      Multiobjective.IsEfficient (tunnelingFeasibleSet lb ub ψ zStar η)
        (tunnelingFun ψ zStar η) zBar ∧
      IsTunnelingCriticalPoint lb ub ψ zStar η zBar ∧
      ¬ IsCriticalPoint lb ub ψ zBar := by
  let lb : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let ub : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![4, 4]
  let zStar : EuclideanSpace ℝ (Fin 2) := 0
  let zBar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
  let f : ℝ → ℝ := fun x ↦ x ^ 4 - 4 * x ^ 3 + 3 * x ^ 2
  let ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z k ↦
    if k = 0 then f (z 0) + (z 1) ^ 2 else f (z 0) + 2 * (z 1) ^ 2
  have hbounds : ∀ i : Fin 2, lb i < ub i := fun i ↦ by fin_cases i <;> simp [lb, ub]
  have hproj_diff : ∀ i : Fin 2, Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) :=
    differentiable_euclid_proj
  have hf_diff : Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0)) := by
    have h0 := hproj_diff 0
    exact ((h0.pow 4).sub ((h0.pow 3).const_mul 4)).add ((h0.pow 2).const_mul 3)
  have hdiff : ∀ k : Fin 2, Differentiable ℝ (fun z ↦ ψ z k) := fun k ↦ by
    fin_cases k
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0) + (z 1) ^ 2)
      exact hf_diff.add ((hproj_diff 1).pow 2)
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0) + 2 * (z 1) ^ 2)
      exact hf_diff.add (((hproj_diff 1).pow 2).const_mul 2)
  have hzStar_box : zStar ∈ boxSet lb ub := fun i ↦ by fin_cases i <;> simp [lb, ub, zStar]
  have hzBar_box : zBar ∈ boxSet lb ub := fun i ↦ by
    fin_cases i <;> simp [lb, ub, zBar]; norm_num
  have hzBar_ne : zBar ≠ zStar := by
    intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [zBar, zStar] at this
  have hψ_zStar : ∀ k : Fin 2, ψ zStar k = 0 := fun k ↦ by fin_cases k <;> simp [ψ, f, zStar]
  have hloc_eff : Multiobjective.IsLocallyEfficient (boxSet lb ub) ψ zStar := by
    refine isLocallyEfficient_origin_of_nonneg_on_unit_ball hzStar_box hψ_zStar
      fun z _ hdist k ↦ ?_
    have hcoord : |z 0| ≤ ‖z‖ := PiLp.norm_apply_le z 0
    have hx_le : z 0 ≤ 1 := by linarith [le_abs_self (z 0)]
    have hf_nn : 0 ≤ f (z 0) := by
      have hfac : f (z 0) = (z 0) ^ 2 * ((z 0 - 1) * (z 0 - 3)) := by dsimp [f]; ring
      rw [hfac]
      have h1 : 0 ≤ (z 0 - 1) * (z 0 - 3) := by nlinarith
      positivity
    fin_cases k
    · change 0 ≤ f (z 0) + (z 1) ^ 2; nlinarith [sq_nonneg (z 1)]
    · change 0 ≤ f (z 0) + 2 * (z 1) ^ 2; nlinarith [sq_nonneg (z 1)]
  have hcrit_star : IsCriticalPoint lb ub ψ zStar :=
    isCriticalPoint_of_isLocallyWeaklyEfficient hloc_eff.isLocallyWeaklyEfficient
      (fun k ↦ hdiff k zStar)
  have hf_deriv : HasDerivAt f (-4) (zBar 0) := by
    have hzb0 : zBar 0 = 2 := by simp [zBar]
    rw [hzb0]
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 4) (4 * (2 : ℝ) ^ 3) 2 := by
      simpa using hasDerivAt_pow 4 (2 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 4 * x ^ 3) (4 * (3 * (2 : ℝ) ^ 2)) 2 := by
      simpa using (hasDerivAt_pow 3 (2 : ℝ)).const_mul 4
    have h3 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * (2 : ℝ) ^ 1)) 2 := by
      simpa using (hasDerivAt_pow 2 (2 : ℝ)).const_mul 3
    exact ((h1.sub h2).add h3).congr_deriv (by norm_num)
  have hgrad_ψ : ∀ k : Fin 2,
      ∇ (fun z ↦ ψ z k) zBar = (-4 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := fun k ↦ by
    have hzb1 : zBar 1 = 0 := by simp [zBar]
    fin_cases k
    · have hsq1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 (zBar 1) := by
        rw [hzb1]; simpa using hasDerivAt_pow 2 (0 : ℝ)
      refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
      change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0) + (z 1) ^ 2) _ zBar
      refine ((hf_deriv.hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 0 zBar)).add
        (hsq1.hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 1 zBar))).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; ring
    · have hsq1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) 0 (zBar 1) := by
        rw [hzb1]; simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul 2
      refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
      change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ f (z 0) + 2 * (z 1) ^ 2) _ zBar
      refine ((hf_deriv.hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 0 zBar)).add
        (hsq1.hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 1 zBar))).congr_fderiv ?_
      ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; ring
  have hnorm_sq : ‖zBar - zStar‖ ^ 2 = 4 := by
    have hsub_eq : zBar - zStar = (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 := by
      ext i; fin_cases i <;> simp [zBar, zStar]
    rw [hsub_eq, norm_smul, norm_euclid_single_one, mul_one]; norm_num
  have hψ_zBar : ∀ k : Fin 2, ψ zBar k = -4 := fun k ↦ by
    fin_cases k <;> simp [ψ, f, zBar] <;> norm_num
  have hzBar_tp_mem : zBar ∈ tunnelingFeasibleSet lb ub ψ zStar 1 :=
    mem_tunnelingFeasibleSet_iff.mpr ⟨hzBar_box, hzBar_ne,
      fun k ↦ by rw [hψ_zBar k, hψ_zStar k]; norm_num⟩
  have hT_zBar : ∀ k : Fin 2, tunnelingFun ψ zStar 1 zBar k = -1 := fun k ↦ by
    rw [tunnelingFun_def, hψ_zBar k, hψ_zStar k, real_inner_self_eq_norm_sq, hnorm_sq]; norm_num
  have htun_eff : Multiobjective.IsEfficient (tunnelingFeasibleSet lb ub ψ zStar 1)
      (tunnelingFun ψ zStar 1) zBar := by
    refine Multiobjective.isEfficient_of_forall_isMinOn hzBar_tp_mem fun k z hzm ↦ ?_
    obtain ⟨_, hzne, _⟩ := mem_tunnelingFeasibleSet_iff.mp hzm
    change tunnelingFun ψ zStar 1 zBar k ≤ tunnelingFun ψ zStar 1 z k
    rw [hT_zBar k, tunnelingFun_def, hψ_zStar k, sub_zero, Real.rpow_one]
    have hden_pos : 0 < inner ℝ (z - zStar) (z - zStar) :=
      real_inner_self_pos.mpr (sub_ne_zero.mpr hzne)
    rw [le_div_iff₀ hden_pos, sub_zero, inner_self_euclid_two]
    fin_cases k
    · change (-1 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) ≤ f (z 0) + (z 1) ^ 2
      have hid : f (z 0) + (z 1) ^ 2 - (-1) * ((z 0) ^ 2 + (z 1) ^ 2) =
          (z 0) ^ 2 * (z 0 - 2) ^ 2 + 2 * (z 1) ^ 2 := by dsimp [f]; ring
      nlinarith [sq_nonneg (z 0 * (z 0 - 2)), sq_nonneg (z 1)]
    · change (-1 : ℝ) * ((z 0) ^ 2 + (z 1) ^ 2) ≤ f (z 0) + 2 * (z 1) ^ 2
      have hid : f (z 0) + 2 * (z 1) ^ 2 - (-1) * ((z 0) ^ 2 + (z 1) ^ 2) =
          (z 0) ^ 2 * (z 0 - 2) ^ 2 + 3 * (z 1) ^ 2 := by dsimp [f]; ring
      nlinarith [sq_nonneg (z 0 * (z 0 - 2)), sq_nonneg (z 1)]
  have htun_crit : IsTunnelingCriticalPoint lb ub ψ zStar 1 zBar :=
    isTunnelingCriticalPoint_of_isLocallyWeaklyEfficient
      htun_eff.isWeaklyEfficient.isLocallyWeaklyEfficient (fun k ↦ hdiff k zBar)
  have hnot_crit : ¬ IsCriticalPoint lb ub ψ zBar := by
    rintro ⟨lam, μU, μL, hlam_ne, hFJ⟩
    have hμU0 : μU 0 = 0 :=
      (mul_eq_zero.mp (hFJ.compl_upper 0)).resolve_right (by simp [zBar, ub]; norm_num)
    have hμL0 : μL 0 = 0 :=
      (mul_eq_zero.mp (hFJ.compl_lower 0)).resolve_right (by simp [lb, zBar])
    have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦
      inner ℝ v (EuclideanSpace.single (0 : Fin 2) 1)) hFJ.stationarity
    rw [inner_zero_left, inner_sub_left, inner_add_left, sum_inner, sum_inner, sum_inner] at hcoord
    simp only [inner_smul_left, RCLike.conj_to_real, Fin.sum_univ_two, hgrad_ψ 0, hgrad_ψ 1,
      EuclideanSpace.inner_single_left, PiLp.single_apply, Fin.isValue,
      one_ne_zero, ↓reduceIte, hμU0, hμL0, mul_zero, mul_one, add_zero, sub_zero] at hcoord
    apply hlam_ne
    ext k
    fin_cases k
    · change lam 0 = 0; linarith [hFJ.lam_nonneg 0, hFJ.lam_nonneg 1]
    · change lam 1 = 0; linarith [hFJ.lam_nonneg 0, hFJ.lam_nonneg 1]
  exact ⟨lb, ub, zStar, zBar, ψ, 1, zero_lt_one, hbounds, hdiff, hloc_eff, hcrit_star,
    htun_eff, htun_crit, hnot_crit⟩

end Counterexamples

/-! ### Repaired criticality transfer from `(TP)` to `(MOP_BC)` -/

section RepairedTransfer

variable {n m : ℕ}

/-- Directional criticality transfer from `(TP)` to `(MOP_BC)`: let `zBar` be a critical point of
`(TP)` with `η > 0`, `m ≥ 1`, and differentiable objectives `ψ · k` at `zBar`. If every feasible
first-order descent chord `z - zBar` (`z ∈ boxSet lb ub`) of `ψ` at `zBar` satisfies
`inner ℝ (zBar - zStar) (z - zBar) ≤ 0`, then `zBar` is a critical point of `(MOP_BC)`. -/
theorem isCriticalPoint_of_tunneling_critical_of_descent_inward [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ} (hη : 0 < η)
    (htun : IsTunnelingCriticalPoint lb ub ψ zStar η zBar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zBar)
    (hinward : ∀ z ∈ boxSet lb ub,
      (∀ k : Fin m, inner ℝ (∇ (fun y ↦ ψ y k) zBar) (z - zBar) < 0) →
      inner ℝ (zBar - zStar) (z - zBar) ≤ 0) :
    IsCriticalPoint lb ub ψ zBar := by
  have hbox : zBar ∈ boxSet lb ub := htun.1
  have hne : zBar ≠ zStar := htun.2.1
  have hψle : ∀ k : Fin m, ψ zBar k ≤ ψ zStar k := htun.2.2.1
  rw [isCriticalPoint_iff_not_exists_feasible_descent hbox]
  rintro ⟨z, hzm, hdesc⟩
  apply htun.not_exists_feasible_descent
  refine ⟨z, hzm, fun k ↦ ?_⟩
  rw [inner_gradient_tunnelingFun hne k (hdiff k)]
  have hinv_pos : 0 < (‖zBar - zStar‖ ^ (2 * η))⁻¹ := inv_pos.mpr (norm_sub_rpow_pos_aux hne η)
  have hsq_pos : 0 < ‖zBar - zStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hcoef_np : (2 * η * (ψ zBar k - ψ zStar k)) / ‖zBar - zStar‖ ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (hψle k))) hsq_pos.le
  have hrad_nn : 0 ≤ ((2 * η * (ψ zBar k - ψ zStar k)) / ‖zBar - zStar‖ ^ 2) *
      inner ℝ (zBar - zStar) (z - zBar) :=
    mul_nonneg_of_nonpos_of_nonpos hcoef_np (hinward z hzm hdesc)
  have hinner_neg :
      inner ℝ (∇ (fun y ↦ ψ y k) zBar) (z - zBar) -
        ((2 * η * (ψ zBar k - ψ zStar k)) / ‖zBar - zStar‖ ^ 2) *
          inner ℝ (zBar - zStar) (z - zBar) < 0 := by
    linarith [hdesc k]
  exact mul_neg_of_pos_of_neg hinv_pos hinner_neg

/-- Finite-step descent criticality transfer from `(TP)` to `(MOP_BC)`: if at a critical point
`zBar` of `(TP)` (`η > 0`, `αBar > 0`, `m ≥ 1`) every feasible first-order descent chord
`d = z - zBar` (`z ∈ boxSet lb ub`) of `ψ` satisfies `‖zBar + α • d - zStar‖ ≤ ‖zBar - zStar‖`
for all `α ∈ (0, αBar]`, then `zBar` is a critical point of `(MOP_BC)`. -/
theorem isCriticalPoint_of_tunneling_critical_of_step_closer [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η αBar : ℝ} (hη : 0 < η) (hαBar : 0 < αBar)
    (htun : IsTunnelingCriticalPoint lb ub ψ zStar η zBar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zBar)
    (hcloser : ∀ z ∈ boxSet lb ub,
      (∀ k : Fin m, inner ℝ (∇ (fun y ↦ ψ y k) zBar) (z - zBar) < 0) →
      ∀ α : ℝ, 0 < α → α ≤ αBar → ‖zBar + α • (z - zBar) - zStar‖ ≤ ‖zBar - zStar‖) :
    IsCriticalPoint lb ub ψ zBar := by
  refine isCriticalPoint_of_tunneling_critical_of_descent_inward hη htun hdiff
    fun z hzm hdesc ↦ ?_
  by_contra hpos
  push Not at hpos
  let d : EuclideanSpace ℝ (Fin n) := z - zBar
  have hnorm_sq_expand : ∀ α : ℝ,
      ‖zBar + α • d - zStar‖ ^ 2 =
        ‖zBar - zStar‖ ^ 2 + 2 * α * inner ℝ (zBar - zStar) d + α ^ 2 * ‖d‖ ^ 2 := fun α ↦ by
    have hre : zBar + α • d - zStar = (zBar - zStar) + α • d := by abel
    rw [hre, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inner_smul_right]
    ring
  have hcl := hcloser z hzm hdesc αBar hαBar le_rfl
  have hsq_le : ‖zBar + αBar • d - zStar‖ ^ 2 ≤ ‖zBar - zStar‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcl 2
  rw [hnorm_sq_expand αBar] at hsq_le
  have hterm1 : 0 < 2 * αBar * inner ℝ (zBar - zStar) d := by nlinarith
  have hterm2 : 0 ≤ αBar ^ 2 * ‖d‖ ^ 2 := by positivity
  linarith

/-- Purely geometric feasible-chord criticality transfer from `(TP)` to `(MOP_BC)`: if `zBar` is a
critical point of `(TP)` (`η > 0`, `αBar > 0`, `m ≥ 1`) and every feasible chord `d = z - zBar`
(`z ∈ boxSet lb ub`) satisfies `‖zBar + α • (z - zBar) - zStar‖ ≤ ‖zBar - zStar‖` for all
`α ∈ (0, αBar]`, then `zBar` is a critical point of `(MOP_BC)`. -/
theorem isCriticalPoint_of_tunneling_critical_of_feasible_closer [NeZero m]
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η αBar : ℝ} (hη : 0 < η) (hαBar : 0 < αBar)
    (htun : IsTunnelingCriticalPoint lb ub ψ zStar η zBar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zBar)
    (hcloser : ∀ z ∈ boxSet lb ub,
      ∀ α : ℝ, 0 < α → α ≤ αBar → ‖zBar + α • (z - zBar) - zStar‖ ≤ ‖zBar - zStar‖) :
    IsCriticalPoint lb ub ψ zBar :=
  isCriticalPoint_of_tunneling_critical_of_step_closer hη hαBar htun hdiff
    (fun z hzm _ ↦ hcloser z hzm)

/-- Equal-level criticality transfer: if `zBar` is a critical point of `(TP)` where all objectives
match the anchor level (`∀ k, ψ zBar k = ψ zStar k`), then `zBar` is automatically a critical
point of `(MOP_BC)` with no directional restriction. -/
theorem isCriticalPoint_of_tunneling_critical_of_obj_eq
    {lb ub zStar zBar : EuclideanSpace ℝ (Fin n)}
    {ψ : EuclideanSpace ℝ (Fin n) → Fin m → ℝ} {η : ℝ}
    (htun : IsTunnelingCriticalPoint lb ub ψ zStar η zBar)
    (hdiff : ∀ k : Fin m, DifferentiableAt ℝ (fun y ↦ ψ y k) zBar)
    (heq : ∀ k : Fin m, ψ zBar k = ψ zStar k) :
    IsCriticalPoint lb ub ψ zBar := by
  obtain ⟨hbox, hne, -, lam, ν, μU, μL, hlam_ne, hlam_nn, hν_nn, hU_nn, hL_nn, -, hU_cs, hL_cs,
    hstat⟩ := htun
  have hc_pos : 0 < ‖zBar - zStar‖ ^ (2 * η) := norm_sub_rpow_pos_aux hne η
  have hgrad_eq : ∀ k : Fin m,
      ∇ (fun y ↦ tunnelingFun ψ zStar η y k) zBar =
        (‖zBar - zStar‖ ^ (2 * η))⁻¹ • ∇ (fun y ↦ ψ y k) zBar := fun k ↦ by
    rw [gradient_tunnelingFun hne k (hdiff k), heq k, sub_self, mul_zero, zero_div, zero_smul,
      sub_zero]
  simp only [hgrad_eq, smul_smul] at hstat
  let lam' : Fin m → ℝ := fun k ↦ (lam k + ν k) * (‖zBar - zStar‖ ^ (2 * η))⁻¹
  refine ⟨lam', μU, μL, ?_, hbox,
    fun k ↦ mul_nonneg (add_nonneg (hlam_nn k) (hν_nn k)) (inv_nonneg.mpr hc_pos.le),
    hU_nn, hL_nn, hstat, hU_cs, hL_cs⟩
  intro h0
  apply hlam_ne
  ext k
  change lam k = 0
  have hk := congr_fun h0 k
  dsimp only [lam', Pi.zero_apply] at hk
  have hsum0 : lam k + ν k = 0 := (mul_eq_zero.mp hk).resolve_right (inv_ne_zero hc_pos.ne')
  linarith [hlam_nn k, hν_nn k]

/-- Non-degenerate smooth non-convex bi-objective witness on `[0, 3]²` verifying joint
satisfiability of `isCriticalPoint_of_tunneling_critical_of_feasible_closer`:
with `g(t) = 2 t² - t³`, `ψ₀(x, y) = g(x) + (1/2) g(y)`, and `ψ₁(x, y) = (1/2) g(x) + g(y)`, the
anchor `zStar = (0, 0)` is strictly locally Pareto-efficient and critical for `(MOP_BC)`, the
opposite corner `zBar = (3, 3)` is a critical point of `(TP)` (`η = 1`) with strict improvement
`ψ zBar k < ψ zStar k` for all `k`, every feasible step `α ∈ (0, 1]` along `z - zBar`
(`z ∈ [0, 3]²`) satisfies `‖zBar + α • (z - zBar) - zStar‖ ≤ ‖zBar - zStar‖`, and `zBar` is a
critical point of `(MOP_BC)`. -/
theorem exists_nontrivial_feasible_closer_theorem31_witness :
    ∃ (lb ub zStar zBar : EuclideanSpace ℝ (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (η αBar : ℝ),
      0 < η ∧ 0 < αBar ∧
      (∀ i, lb i < ub i) ∧
      ψ ≠ (fun z _ ↦ ψ z 0) ∧
      (∀ k, Differentiable ℝ (fun z ↦ ψ z k)) ∧
      Multiobjective.IsLocallyEfficient (boxSet lb ub) ψ zStar ∧
      IsCriticalPoint lb ub ψ zStar ∧
      zBar ≠ zStar ∧
      (∀ k, ψ zBar k < ψ zStar k) ∧
      IsTunnelingCriticalPoint lb ub ψ zStar η zBar ∧
      (∀ z ∈ boxSet lb ub, ∀ α : ℝ, 0 < α → α ≤ αBar →
        ‖zBar + α • (z - zBar) - zStar‖ ≤ ‖zBar - zStar‖) ∧
      IsCriticalPoint lb ub ψ zBar := by
  let lb : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let ub : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 3]
  let zStar : EuclideanSpace ℝ (Fin 2) := 0
  let zBar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![3, 3]
  let g : ℝ → ℝ := fun t ↦ 2 * t ^ 2 - t ^ 3
  let ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z k ↦
    if k = 0 then g (z 0) + (1 / 2) * g (z 1) else (1 / 2) * g (z 0) + g (z 1)
  have hbounds : ∀ i : Fin 2, lb i < ub i := fun i ↦ by fin_cases i <;> simp [lb, ub]
  have hdistinct : ψ ≠ (fun z _ ↦ ψ z 0) := by
    intro h
    let p : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    have hp := congr_fun (congr_fun h p) 1
    simp [ψ, g, p] at hp; norm_num at hp
  have hproj_diff : ∀ i : Fin 2, Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) :=
    differentiable_euclid_proj
  have hg_diff : ∀ i : Fin 2, Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z i)) :=
    fun i ↦ (((hproj_diff i).pow 2).const_mul 2).sub ((hproj_diff i).pow 3)
  have hdiff : ∀ k : Fin 2, Differentiable ℝ (fun z ↦ ψ z k) := fun k ↦ by
    fin_cases k
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 0) + (1 / 2) * g (z 1))
      exact (hg_diff 0).add ((hg_diff 1).const_mul (1 / 2))
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * g (z 0) + g (z 1))
      exact ((hg_diff 0).const_mul (1 / 2)).add (hg_diff 1)
  have hzStar_box : zStar ∈ boxSet lb ub := fun i ↦ by fin_cases i <;> simp [lb, ub, zStar]
  have hzBar_box : zBar ∈ boxSet lb ub := fun i ↦ by fin_cases i <;> simp [lb, ub, zBar]
  have hzBar_ne : zBar ≠ zStar := by
    intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [zBar, zStar] at this
  have hψ_star : ∀ k : Fin 2, ψ zStar k = 0 := fun k ↦ by fin_cases k <;> simp [ψ, g, zStar]
  have hloc_eff : Multiobjective.IsLocallyEfficient (boxSet lb ub) ψ zStar := by
    refine isLocallyEfficient_origin_of_nonneg_on_unit_ball hzStar_box hψ_star
      fun z _ hdist k ↦ ?_
    have hg_nn : ∀ i : Fin 2, 0 ≤ g (z i) := fun i ↦ by
      have hcoord : |z i| ≤ ‖z‖ := PiLp.norm_apply_le z i
      have hzi_le : z i ≤ 1 := by linarith [le_abs_self (z i)]
      have hfac : g (z i) = (z i) ^ 2 * (2 - z i) := by dsimp [g]; ring
      rw [hfac]
      exact mul_nonneg (sq_nonneg _) (by linarith)
    fin_cases k
    · change 0 ≤ g (z 0) + (1 / 2) * g (z 1); linarith [hg_nn 0, hg_nn 1]
    · change 0 ≤ (1 / 2) * g (z 0) + g (z 1); linarith [hg_nn 0, hg_nn 1]
  have hcrit_star : IsCriticalPoint lb ub ψ zStar :=
    isCriticalPoint_of_isLocallyWeaklyEfficient hloc_eff.isLocallyWeaklyEfficient
      (fun k ↦ hdiff k zStar)
  have hg_deriv : ∀ i : Fin 2, HasDerivAt g (-15) (zBar i) := fun i ↦ by
    have hbi : zBar i = 3 := by fin_cases i <;> simp [zBar]
    rw [hbi]
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * (3 : ℝ) ^ 1)) 3 := by
      simpa using (hasDerivAt_pow 2 (3 : ℝ)).const_mul 2
    have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * (3 : ℝ) ^ 2) 3 := by
      simpa using hasDerivAt_pow 3 (3 : ℝ)
    exact (h1.sub h2).congr_deriv (by norm_num)
  have hgrad0 : ∇ (fun z ↦ ψ z 0) zBar =
      (-15 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (-15 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (z 0) + (1 / 2) * g (z 1)) _ zBar
    refine (((hg_deriv 0).hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 0 zBar)).add
      (((hg_deriv 1).const_mul (1 / 2)).hasFDerivAt.comp zBar
        (hasFDerivAt_euclid_proj 1 zBar))).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; ring
  have hgrad1 : ∇ (fun z ↦ ψ z 1) zBar =
      (-15 / 2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (-15 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    refine (hasGradientAt_iff_hasFDerivAt.mpr ?_).gradient
    change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2) * g (z 0) + g (z 1)) _ zBar
    refine ((((hg_deriv 0).const_mul (1 / 2)).hasFDerivAt.comp zBar
      (hasFDerivAt_euclid_proj 0 zBar)).add
        ((hg_deriv 1).hasFDerivAt.comp zBar
          (hasFDerivAt_euclid_proj 1 zBar))).congr_fderiv ?_
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]; ring
  have hsub : zBar - zStar =
      (3 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (3 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [zBar, zStar]
  have hnorm_sq : ‖zBar - zStar‖ ^ 2 = 18 := by
    rw [← real_inner_self_eq_norm_sq, inner_self_euclid_two]; simp [zBar, zStar]; norm_num
  have hnorm_rpow : ‖zBar - zStar‖ ^ (2 * (1 : ℝ)) = 18 := by
    rw [mul_one, Real.rpow_ofNat, hnorm_sq]
  have hψ_bar : ∀ k : Fin 2, ψ zBar k = -27 / 2 := fun k ↦ by
    fin_cases k <;> simp [ψ, g, zBar] <;> norm_num
  have hgradT0 : ∇ (fun y ↦ tunnelingFun ψ zStar 1 y 0) zBar =
      (-7 / 12 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (-1 / 6 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [gradient_tunnelingFun hzBar_ne 0 (hdiff 0 zBar), hnorm_rpow, hnorm_sq, hgrad0,
      hψ_bar 0, hψ_star 0, hsub]
    ext i; fin_cases i <;> simp <;> norm_num
  have hgradT1 : ∇ (fun y ↦ tunnelingFun ψ zStar 1 y 1) zBar =
      (-1 / 6 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (-7 / 12 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [gradient_tunnelingFun hzBar_ne 1 (hdiff 1 zBar), hnorm_rpow, hnorm_sq, hgrad1,
      hψ_bar 1, hψ_star 1, hsub]
    ext i; fin_cases i <;> simp <;> norm_num
  have htun : IsTunnelingCriticalPoint lb ub ψ zStar 1 zBar := by
    refine ⟨hzBar_box, hzBar_ne, fun k ↦ by rw [hψ_bar k, hψ_star k]; norm_num,
      ![1 / 2, 1 / 2], 0, ![3 / 8, 3 / 8], 0, ?_, fun k ↦ by fin_cases k <;> norm_num,
      fun _ ↦ le_rfl, fun i ↦ by fin_cases i <;> norm_num, fun _ ↦ le_rfl,
      fun _ ↦ by simp, fun i ↦ by fin_cases i <;> simp [ub, zBar], fun _ ↦ by simp, ?_⟩
    · intro h0; have := congr_fun h0 0; norm_num at this
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, add_zero, zero_smul, Finset.sum_const_zero, sub_zero, hgradT0, hgradT1]
      ext i; fin_cases i <;> simp <;> norm_num
  have hcloser : ∀ z ∈ boxSet lb ub, ∀ α : ℝ, 0 < α → α ≤ 1 →
      ‖zBar + α • (z - zBar) - zStar‖ ≤ ‖zBar - zStar‖ := fun z hzm α hα0 hα1 ↦ by
    let w : EuclideanSpace ℝ (Fin 2) := zBar + α • (z - zBar)
    have hw_box : w ∈ boxSet lb ub := by
      have heq : w = (1 - α) • zBar + α • z := by
        dsimp [w]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]; exact convex_boxSet lb ub hzBar_box hzm (by linarith) hα0.le (by ring)
    have hw0 : 0 ≤ w 0 ∧ w 0 ≤ 3 := by simpa [lb, ub] using hw_box 0
    have hw1 : 0 ≤ w 1 ∧ w 1 ≤ 3 := by simpa [lb, ub] using hw_box 1
    have hsq_le : ‖w - zStar‖ ^ 2 ≤ ‖zBar - zStar‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sub_zero, inner_self_euclid_two, hnorm_sq]
      nlinarith [hw0.1, hw0.2, hw1.1, hw1.2]
    exact le_of_sq_le_sq hsq_le (norm_nonneg _)
  have hcrit_bar : IsCriticalPoint lb ub ψ zBar :=
    isCriticalPoint_of_tunneling_critical_of_feasible_closer zero_lt_one zero_lt_one htun
      (fun k ↦ hdiff k zBar) hcloser
  exact ⟨lb, ub, zStar, zBar, ψ, 1, 1, zero_lt_one, zero_lt_one, hbounds, hdistinct, hdiff,
    hloc_eff, hcrit_star, hzBar_ne,
    fun k ↦ by rw [hψ_bar k, hψ_star k]; norm_num,
    htun, hcloser, hcrit_bar⟩

/-- Smooth bi-objective witness on `[0, 4] × [0, 2]` (`ψ₀(x, y) = (x - 1)² + 4 y`,
`ψ₁(x, y) = (x - 3)² + 4 y`, `zStar = (2, 1)`, `zBar = (2, 0)`, `η = 1 / 4`) where `zBar` lies in
the interior of the `x`-coordinate (`0 < 2 < 4`), strictly improves both objectives
(`ψ zBar k = 1 < 5 = ψ zStar k`), and satisfies
`isCriticalPoint_of_tunneling_critical_of_descent_inward`. -/
theorem exists_nontrivial_repaired_theorem31_witness :
    ∃ (lb ub zStar zBar : EuclideanSpace ℝ (Fin 2))
      (ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) (η : ℝ),
      0 < η ∧
      (∀ i, lb i < ub i) ∧
      zStar ∈ boxSet lb ub ∧
      zBar ∈ boxSet lb ub ∧
      zBar ≠ zStar ∧
      (∀ k, ψ zBar k < ψ zStar k) ∧
      (∀ k, Differentiable ℝ (fun z ↦ ψ z k)) ∧
      IsTunnelingCriticalPoint lb ub ψ zStar η zBar ∧
      (∀ z ∈ boxSet lb ub,
        (∀ k : Fin 2, inner ℝ (∇ (fun y ↦ ψ y k) zBar) (z - zBar) < 0) →
        inner ℝ (zBar - zStar) (z - zBar) ≤ 0) ∧
      IsCriticalPoint lb ub ψ zBar := by
  let lb : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let ub : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![4, 2]
  let zStar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 1]
  let zBar : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![2, 0]
  let ψ : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun z k ↦
    if k = 0 then (z 0 - 1) ^ 2 + 4 * z 1 else (z 0 - 3) ^ 2 + 4 * z 1
  have hproj_diff : ∀ i : Fin 2, Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) :=
    differentiable_euclid_proj
  have hdiff : ∀ k : Fin 2, Differentiable ℝ (fun z ↦ ψ z k) := fun k ↦ by
    fin_cases k
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - 1) ^ 2 + 4 * z 1)
      exact (((hproj_diff 0).sub (differentiable_const 1)).pow 2).add ((hproj_diff 1).const_mul 4)
    · change Differentiable ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - 3) ^ 2 + 4 * z 1)
      exact (((hproj_diff 0).sub (differentiable_const 3)).pow 2).add ((hproj_diff 1).const_mul 4)
  have hgrad0 : ∇ (fun z ↦ ψ z 0) zBar =
      (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - 1) ^ 2) 2 (zBar 0) := by
      have h0 : zBar 0 = 2 := by simp [zBar]
      rw [h0]
      have hd : HasDerivAt (fun x : ℝ ↦ x - 1) 1 2 :=
        (hasDerivAt_id (2 : ℝ)).sub_const (1 : ℝ)
      exact (hd.pow 2).congr_deriv (by norm_num)
    have hlin : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 (zBar 1) := by
      simpa using (hasDerivAt_id (zBar 1)).const_mul 4
    have hhas : HasGradientAt (fun z ↦ ψ z 0)
        ((2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
         (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1) zBar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - 1) ^ 2 + 4 * z 1) _ zBar
      refine ((hsq.hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 0 zBar)).add
        (hlin.hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 1 zBar))).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      ring
    exact hhas.gradient
  have hgrad1 : ∇ (fun z ↦ ψ z 1) zBar =
      (-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    have hsq : HasDerivAt (fun x : ℝ ↦ (x - 3) ^ 2) (-2) (zBar 0) := by
      have h0 : zBar 0 = 2 := by simp [zBar]
      rw [h0]
      have hd : HasDerivAt (fun x : ℝ ↦ x - 3) 1 2 :=
        (hasDerivAt_id (2 : ℝ)).sub_const (3 : ℝ)
      exact (hd.pow 2).congr_deriv (by norm_num)
    have hlin : HasDerivAt (fun y : ℝ ↦ 4 * y) 4 (zBar 1) := by
      simpa using (hasDerivAt_id (zBar 1)).const_mul 4
    have hhas : HasGradientAt (fun z ↦ ψ z 1)
        ((-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
         (4 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1) zBar := by
      rw [hasGradientAt_iff_hasFDerivAt]
      change HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0 - 3) ^ 2 + 4 * z 1) _ zBar
      refine ((hsq.hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 0 zBar)).add
        (hlin.hasFDerivAt.comp zBar (hasFDerivAt_euclid_proj 1 zBar))).congr_fderiv ?_
      ext v
      simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
      ring
    exact hhas.gradient
  have hbox_star : zStar ∈ boxSet lb ub := fun i ↦ by
    fin_cases i
    · simp [lb, ub, zStar]; norm_num
    · simp [lb, ub, zStar]
  have hbox_bar : zBar ∈ boxSet lb ub := fun i ↦ by
    fin_cases i
    · simp [lb, ub, zBar]; norm_num
    · simp [lb, ub, zBar]
  have hne : zBar ≠ zStar := by
    intro h
    have := congr_fun (congr_arg WithLp.ofLp h) 1
    simp [zBar, zStar] at this
  have hsub : zBar - zStar = (-1 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    ext i; fin_cases i <;> simp [zBar, zStar]
  have hnorm : ‖zBar - zStar‖ = 1 := by
    rw [hsub, norm_smul, norm_euclid_single_one, mul_one]; norm_num
  have hψ_bar : ∀ k : Fin 2, ψ zBar k = 1 := fun k ↦ by
    fin_cases k <;> simp [ψ, zBar] <;> norm_num
  have hψ_star : ∀ k : Fin 2, ψ zStar k = 5 := fun k ↦ by
    fin_cases k <;> simp [ψ, zStar] <;> norm_num
  have hgradT0 : ∇ (fun y ↦ tunnelingFun ψ zStar (1 / 4) y 0) zBar =
      (2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [gradient_tunnelingFun hne 0 (hdiff 0 zBar), hnorm, Real.one_rpow, inv_one, one_smul,
      hgrad0, hψ_bar 0, hψ_star 0, hsub]
    ext i; fin_cases i <;> simp; norm_num
  have hgradT1 : ∇ (fun y ↦ tunnelingFun ψ zStar (1 / 4) y 1) zBar =
      (-2 : ℝ) • EuclideanSpace.single (0 : Fin 2) 1 +
      (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) 1 := by
    rw [gradient_tunnelingFun hne 1 (hdiff 1 zBar), hnorm, Real.one_rpow, inv_one, one_smul,
      hgrad1, hψ_bar 1, hψ_star 1, hsub]
    ext i; fin_cases i <;> simp; norm_num
  have htun : IsTunnelingCriticalPoint lb ub ψ zStar (1 / 4) zBar := by
    refine ⟨hbox_bar, hne, fun k ↦ by rw [hψ_bar k, hψ_star k]; norm_num,
      ![1 / 2, 1 / 2], 0, 0, ![0, 2], ?_, fun k ↦ by fin_cases k <;> norm_num,
      fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun i ↦ by fin_cases i <;> norm_num,
      fun _ ↦ by simp, fun _ ↦ by simp, fun i ↦ by fin_cases i <;> simp [lb, zBar], ?_⟩
    · intro h0
      have := congr_fun h0 0
      norm_num at this
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.zero_apply, add_zero, zero_smul, Finset.sum_const_zero, hgradT0, hgradT1]
      ext i; fin_cases i <;> simp; norm_num
  have hinward : ∀ z ∈ boxSet lb ub,
      (∀ k : Fin 2, inner ℝ (∇ (fun y ↦ ψ y k) zBar) (z - zBar) < 0) →
      inner ℝ (zBar - zStar) (z - zBar) ≤ 0 := fun z hzm hdesc ↦ by
    have h0 := hdesc 0
    have h1 := hdesc 1
    simp only [hgrad0, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.inner_single_left, one_mul, PiLp.sub_apply] at h0
    simp only [hgrad1, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      EuclideanSpace.inner_single_left, one_mul, PiLp.sub_apply] at h1
    have hy_nn : 0 ≤ z 1 - zBar 1 := by
      have hlb1 : lb 1 = 0 := by simp [lb]
      have hzb1 : zBar 1 = 0 := by simp [zBar]
      linarith [(hzm 1).1]
    linarith
  have hcrit : IsCriticalPoint lb ub ψ zBar :=
    isCriticalPoint_of_tunneling_critical_of_descent_inward (by norm_num) htun
      (fun k ↦ hdiff k zBar) hinward
  exact ⟨lb, ub, zStar, zBar, ψ, 1 / 4, by norm_num,
    fun i ↦ by fin_cases i <;> simp [lb, ub],
    hbox_star, hbox_bar, hne,
    fun k ↦ by rw [hψ_bar k, hψ_star k]; norm_num,
    hdiff, htun, hinward, hcrit⟩

end RepairedTransfer

end Papers.arxiv_2407_04436
