module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuo Xie, Zhiyuan Li, "Implicit Bias of
   AdamW: $\ell_\infty$ Norm Constrained Optimization", arXiv:2404.04454 (v1),
   https://arxiv.org/abs/2404.04454v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_04454.Preliminaries
public import Papers.arxiv_2404_04454.AmortizedBound
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Tactic

/-!
# AdamW Recurrence Definitions and Coordinate-Gradient Bridge

This module establishes the coordinatewise Fréchet derivative and $\ell_1$/$\ell_\infty$ dual-norm
bridge on `PiLp ⊤ (fun _ : ι ↦ ℝ)` together with the recurrence predicates and deterministic
rollouts for AdamW, $\ell_2$-regularized Adam, and $\epsilon$-stabilized AdamW from Xie and Li
(`arXiv:2404.04454v1`), using only standard Lean axioms.

## Main declarations

* `coordGrad`, `coordGrad_def`, `coordGrad_apply_eq_fderiv_single`,
  `continuous_coordGrad_of_contDiff`: coordinatewise partial derivative of `L` on
  `PiLp ⊤ (fun _ : ι ↦ ℝ)` and its continuity for `ContDiff ℝ 1` functions.
* `piLp_top_eq_sum_smul_single`, `fderiv_apply_eq_sum_coordGrad`,
  `opNorm_fderiv_eq_sum_abs_coordGrad`, `opNorm_fderiv_eq_l1_norm`, `norm_piLp_top_le_iff`,
  `norm_piLp_top_le_inv_iff`: basis expansion, dual operator-norm identity
  `‖fderiv ℝ L x‖ = ∑ j, |coordGrad L x j|`, and $\ell_\infty$-ball characterizations.
* `IsAdamWRecurrence`, `IsAdamWRecurrence.isAdamScalarSeq_coord`,
  `IsAdamWRecurrence.eq_sub_succ`, `IsAdamWTraj`, `adamWTraj`, `adamWTraj_isAdamWTraj`:
  Algorithm 1 recurrence for Adam with decoupled weight decay (`AdamW`) and its rollout.
* `IsAdamL2RegTraj`, `IsAdamL2RegTraj.isAdamScalarSeq_coord`, `adamL2RegTraj`,
  `adamL2RegTraj_isAdamL2RegTraj`: Algorithm 1 trajectory for $\ell_2$-regularized Adam and its
  rollout.
* `IsEpsilonAdamWRecurrence`, `isAdamScalarSeq_eps_stabilized`, `epsilonAdamWTraj`,
  `epsilonAdamWTraj_isEpsilonAdamWRecurrence`: $\epsilon$-stabilized AdamW recurrence and
  reduction of its denominator `(Real.sqrt (v t j) + eps) ^ 2` to `IsAdamScalarSeq`.

## Source correspondence

* `IsAdamWRecurrence`, `IsAdamWTraj`, `IsAdamL2RegTraj`: `sections/intro.tex`, Algorithm 1
  (`\label{alg:adamw}`, lines 4–18).
* `IsEpsilonAdamWRecurrence`, `isAdamScalarSeq_eps_stabilized`: `sections/adamw.tex`, lines 27–34
  and `\label{lem:amortized_update_bound}` (lines 18–26).
-/

namespace Papers.arxiv_2404_04454

public section

noncomputable section

section PiLpTopBridge

variable {ι : Type*}

/-- Coordinatewise derivative of `L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ` at `x` along coordinate `j`,
defined via the Fréchet derivative evaluated on the `j`-th standard basis vector. -/
def coordGrad (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (x : PiLp ⊤ (fun _ : ι ↦ ℝ)) (j : ι) : ℝ :=
  let _ := Classical.decEq ι
  fderiv ℝ L x (PiLp.single ⊤ j (1 : ℝ))

/-- Defining formula for `coordGrad`. -/
theorem coordGrad_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (x : PiLp ⊤ (fun _ : ι ↦ ℝ))
    (j : ι) :
    coordGrad L x j =
      let _ := Classical.decEq ι
      fderiv ℝ L x (PiLp.single ⊤ j (1 : ℝ)) := by
  rfl

/-- Evaluation of `coordGrad` against any `[DecidableEq ι]` instance on `PiLp.single ⊤ j 1`. -/
@[simp, grind =]
theorem coordGrad_apply_eq_fderiv_single [DecidableEq ι]
    (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (x : PiLp ⊤ (fun _ : ι ↦ ℝ)) (j : ι) :
    coordGrad L x j = fderiv ℝ L x (PiLp.single ⊤ j (1 : ℝ)) := by
  rw [coordGrad_def]
  dsimp only
  refine congrArg (fderiv ℝ L x) ?_
  ext k
  by_cases hk : k = j <;> simp [hk]

/-- For a continuously differentiable objective `L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ`, every
coordinate derivative `x ↦ coordGrad L x j` is continuous. -/
theorem continuous_coordGrad_of_contDiff [Fintype ι] {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    (hL : ContDiff ℝ 1 L) (j : ι) :
    Continuous (fun x ↦ coordGrad L x j) := by
  classical
  have hrew : (fun x ↦ coordGrad L x j) = fun x ↦ fderiv ℝ L x (PiLp.single ⊤ j (1 : ℝ)) := by
    ext x
    exact coordGrad_apply_eq_fderiv_single L x j
  rw [hrew]
  exact (hL.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- Coordinate basis expansion in `PiLp ⊤ (fun _ : ι ↦ ℝ)`. -/
theorem piLp_top_eq_sum_smul_single [Fintype ι] [DecidableEq ι]
    (v : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    v = ∑ j : ι, v j • PiLp.single ⊤ j (1 : ℝ) := by
  ext k
  rw [WithLp.ofLp_sum]
  change v k = (∑ j : ι, (v j • PiLp.single ⊤ j (1 : ℝ)).ofLp) k
  rw [Finset.sum_apply]
  symm
  refine (Finset.sum_eq_single k (fun j _ hj ↦ ?_)
    (fun hk ↦ (hk (Finset.mem_univ k)).elim)).trans ?_
  · simp [hj.symm]
  · simp

/-- Expansion of `fderiv ℝ L x v` in coordinates via `coordGrad`. -/
theorem fderiv_apply_eq_sum_coordGrad [Fintype ι] (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (x v : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    fderiv ℝ L x v = ∑ j : ι, coordGrad L x j * v j := by
  classical
  nth_rw 1 [piLp_top_eq_sum_smul_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, coordGrad_apply_eq_fderiv_single, mul_comm]

/-- The operator norm of `fderiv ℝ L x` on `PiLp ⊤ (fun _ : ι ↦ ℝ)` equals the $\ell_1$-norm
`∑ j, |coordGrad L x j|`. -/
theorem opNorm_fderiv_eq_sum_abs_coordGrad [Fintype ι] (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (x : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    ‖fderiv ℝ L x‖ = ∑ j : ι, |coordGrad L x j| := by
  have hle : ‖fderiv ℝ L x‖ ≤ ∑ j : ι, |coordGrad L x j| := by
    refine ContinuousLinearMap.opNorm_le_bound (fderiv ℝ L x)
      (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) fun v ↦ ?_
    rw [Real.norm_eq_abs, fderiv_apply_eq_sum_coordGrad]
    calc
      |∑ j : ι, coordGrad L x j * v j|
          ≤ ∑ j : ι, |coordGrad L x j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |coordGrad L x j| * |v j| := by
        refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
      _ ≤ ∑ j : ι, |coordGrad L x j| * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hj : |v j| ≤ ‖v‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
        exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
      _ = (∑ j : ι, |coordGrad L x j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
  have hge : ∑ j : ι, |coordGrad L x j| ≤ ‖fderiv ℝ L x‖ := by
    cases isEmpty_or_nonempty ι with
    | inl hEmpty =>
      simp
    | inr hNonempty =>
      let u : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
        WithLp.toLp ⊤ fun j ↦ if 0 ≤ coordGrad L x j then (1 : ℝ) else -1
      have hu_norm : ‖u‖ = 1 := by
        rw [PiLp.norm_eq_ciSup]
        have hcoord : ∀ j : ι, ‖u j‖ = 1 := fun j ↦ by
          change ‖if 0 ≤ coordGrad L x j then (1 : ℝ) else -1‖ = 1
          split_ifs <;> norm_num
        simp only [hcoord, ciSup_const]
      have hu_val : fderiv ℝ L x u = ∑ j : ι, |coordGrad L x j| := by
        rw [fderiv_apply_eq_sum_coordGrad]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change coordGrad L x j * (if 0 ≤ coordGrad L x j then (1 : ℝ) else -1) = |coordGrad L x j|
        split_ifs with h0
        · rw [mul_one, abs_of_nonneg h0]
        · push Not at h0
          rw [mul_neg_one, abs_of_neg h0]
      calc
        ∑ j : ι, |coordGrad L x j| = fderiv ℝ L x u := hu_val.symm
        _ ≤ |fderiv ℝ L x u| := le_abs_self _
        _ = ‖fderiv ℝ L x u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖fderiv ℝ L x‖ * ‖u‖ := (fderiv ℝ L x).le_opNorm u
        _ = ‖fderiv ℝ L x‖ := by rw [hu_norm, mul_one]
  exact le_antisymm hle hge

/-- Identification of the dual operator norm `‖fderiv ℝ L x‖` on `PiLp ⊤` with the `PiLp 1`
norm of `coordGrad L x`. -/
theorem opNorm_fderiv_eq_l1_norm [Fintype ι] (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (x : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    ‖fderiv ℝ L x‖ = ‖WithLp.toLp 1 (coordGrad L x)‖ := by
  rw [opNorm_fderiv_eq_sum_abs_coordGrad, PiLp.norm_eq_of_nat 1 (by simp)]
  simp [Real.norm_eq_abs]

/-- Coordinatewise characterization of the closed ball `‖x‖ ≤ R` in `PiLp ⊤ (fun _ : ι ↦ ℝ)` for
nonnegative radii `0 ≤ R`. -/
theorem norm_piLp_top_le_iff [Fintype ι] {x : PiLp ⊤ (fun _ : ι ↦ ℝ)} {R : ℝ} (hR : 0 ≤ R) :
    ‖x‖ ≤ R ↔ ∀ j : ι, |x j| ≤ R := by
  constructor
  · intro hx j
    have hj : |x j| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    exact hj.trans hx
  · intro hcoord
    rw [PiLp.norm_eq_ciSup]
    refine Real.iSup_le (fun j ↦ ?_) hR
    simpa [Real.norm_eq_abs] using hcoord j

/-- Coordinatewise characterization of the closed ball `‖x‖ ≤ lam⁻¹` in `PiLp ⊤ (fun _ : ι ↦ ℝ)`
for `0 < lam`. -/
theorem norm_piLp_top_le_inv_iff [Fintype ι] {x : PiLp ⊤ (fun _ : ι ↦ ℝ)} {lam : ℝ}
    (hlam : 0 < lam) :
    ‖x‖ ≤ lam⁻¹ ↔ ∀ j : ι, |x j| ≤ lam⁻¹ :=
  norm_piLp_top_le_iff (inv_nonneg.mpr hlam.le)

end PiLpTopBridge

section AdamWDefinitions

variable {ι : Type*}

/-- Recurrence predicate for `AdamW` with parameters `(β₁, β₂, lam)`, step-size schedule `η`, and
initial moments satisfying `0 ≤ v 0 j` and `|m 0 j| ≤ Real.sqrt (v 0 j)` at every coordinate. -/
def IsAdamWRecurrence (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) : Prop :=
  (∀ j : ι, 0 ≤ v 0 j ∧ |m 0 j| ≤ Real.sqrt (v 0 j)) ∧
    (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
    (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
    (∀ t : ℕ, ∀ j : ι,
      x (t + 1) j =
        (1 - lam * η (t + 1)) * x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j))

/-- Defining equivalence for `IsAdamWRecurrence`. -/
theorem isAdamWRecurrence_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    IsAdamWRecurrence L β₁ β₂ lam η x m v ↔
      (∀ j : ι, 0 ≤ v 0 j ∧ |m 0 j| ≤ Real.sqrt (v 0 j)) ∧
        (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
        (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j =
            (1 - lam * η (t + 1)) * x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j)) :=
  Iff.rfl

/-- Characterization of `IsAdamWRecurrence`. -/
@[simp, grind =]
theorem isAdamWRecurrence_iff {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    IsAdamWRecurrence L β₁ β₂ lam η x m v ↔
      (∀ j : ι, 0 ≤ v 0 j ∧ |m 0 j| ≤ Real.sqrt (v 0 j)) ∧
        (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
        (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j =
            (1 - lam * η (t + 1)) * x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j)) :=
  Iff.rfl

/-- Initial second-moment nonnegativity extracted from `IsAdamWRecurrence`. -/
theorem IsAdamWRecurrence.v0_nonneg {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWRecurrence L β₁ β₂ lam η x m v) (j : ι) :
    0 ≤ v 0 j :=
  ((isAdamWRecurrence_iff.mp h).1 j).1

/-- Initial momentum bound `|m 0 j| ≤ √(v 0 j)` extracted from `IsAdamWRecurrence`. -/
theorem IsAdamWRecurrence.abs_m0_le_sqrt {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWRecurrence L β₁ β₂ lam η x m v) (j : ι) :
    |m 0 j| ≤ Real.sqrt (v 0 j) :=
  ((isAdamWRecurrence_iff.mp h).1 j).2

/-- First-moment recurrence at coordinate `j` extracted from `IsAdamWRecurrence`. -/
theorem IsAdamWRecurrence.m_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWRecurrence L β₁ β₂ lam η x m v) (t : ℕ) (j : ι) :
    m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j :=
  (isAdamWRecurrence_iff.mp h).2.1 t j

/-- Second-moment recurrence at coordinate `j` extracted from `IsAdamWRecurrence`. -/
theorem IsAdamWRecurrence.v_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWRecurrence L β₁ β₂ lam η x m v) (t : ℕ) (j : ι) :
    v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2 :=
  (isAdamWRecurrence_iff.mp h).2.2.1 t j

/-- Coordinatewise parameter update extracted from `IsAdamWRecurrence`. -/
theorem IsAdamWRecurrence.x_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWRecurrence L β₁ β₂ lam η x m v) (t : ℕ) (j : ι) :
    x (t + 1) j =
      (1 - lam * η (t + 1)) * x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j) :=
  (isAdamWRecurrence_iff.mp h).2.2.2 t j

/-- Each coordinate of an `AdamW` recurrence defines a scalar Adam sequence in the sense of
`IsAdamScalarSeq`. -/
theorem IsAdamWRecurrence.isAdamScalarSeq_coord {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWRecurrence L β₁ β₂ lam η x m v) (j : ι) :
    IsAdamScalarSeq β₁ β₂ (fun t ↦ v t j)
      (fun t ↦ coordGrad L (x (t - 1)) j) (fun t ↦ m t j) := by
  rw [isAdamScalarSeq_iff]
  refine ⟨h.v0_nonneg j, ?_, h.abs_m0_le_sqrt j, ?_⟩
  · intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    linarith [h.v_succ k j]
  · intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact h.m_succ k j

/-- Vector-valued weight-decay step identity for `IsAdamWRecurrence`. -/
theorem IsAdamWRecurrence.eq_sub_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWRecurrence L β₁ β₂ lam η x m v) (t : ℕ) :
    x (t + 1) =
      (1 - lam * η (t + 1)) • x t -
        η (t + 1) • WithLp.toLp ⊤ (fun j ↦ adamRatio (m (t + 1) j) (v (t + 1) j)) := by
  ext j
  simp [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h.x_succ t j]

/-- Trajectory predicate for `AdamW` initialized with zero first and second moments
(`m 0 = 0` and `v 0 = 0`). -/
def IsAdamWTraj (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) : Prop :=
  IsAdamWRecurrence L β₁ β₂ lam η x m v ∧ m 0 = 0 ∧ v 0 = 0

/-- Defining equivalence for `IsAdamWTraj`. -/
theorem isAdamWTraj_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    IsAdamWTraj L β₁ β₂ lam η x m v ↔
      IsAdamWRecurrence L β₁ β₂ lam η x m v ∧ m 0 = 0 ∧ v 0 = 0 :=
  Iff.rfl

/-- Expanded characterization of `IsAdamWTraj`. -/
@[simp, grind =]
theorem isAdamWTraj_iff {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    IsAdamWTraj L β₁ β₂ lam η x m v ↔
      ((∀ j : ι, 0 ≤ v 0 j ∧ |m 0 j| ≤ Real.sqrt (v 0 j)) ∧
        (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
        (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j =
            (1 - lam * η (t + 1)) * x t j -
              η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j))) ∧
        m 0 = 0 ∧ v 0 = 0 := by
  simp only [isAdamWTraj_def, isAdamWRecurrence_iff]

/-- Underlying `IsAdamWRecurrence` extracted from `IsAdamWTraj`. -/
theorem IsAdamWTraj.recurrence {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWTraj L β₁ β₂ lam η x m v) :
    IsAdamWRecurrence L β₁ β₂ lam η x m v :=
  (isAdamWTraj_def L β₁ β₂ lam η x m v |>.mp h).1

/-- Zero-initial momentum `m 0 = 0` extracted from `IsAdamWTraj`. -/
theorem IsAdamWTraj.m_zero {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWTraj L β₁ β₂ lam η x m v) :
    m 0 = 0 :=
  (isAdamWTraj_def L β₁ β₂ lam η x m v |>.mp h).2.1

/-- Zero-initial second moment `v 0 = 0` extracted from `IsAdamWTraj`. -/
theorem IsAdamWTraj.v_zero {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamWTraj L β₁ β₂ lam η x m v) :
    v 0 = 0 :=
  (isAdamWTraj_def L β₁ β₂ lam η x m v |>.mp h).2.2

/-- Single transition step `(x, m, v) ↦ (xNext, mNext, vNext)` of `AdamW` at step `t + 1`. -/
def adamWStep (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam ηt : ℝ)
    (prev : PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) :=
  let mNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦ β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j
  let vNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦ β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2
  let xNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦
      (1 - lam * ηt) * prev.1 j - ηt * adamRatio (mNext j) (vNext j)
  (xNext, mNext, vNext)

/-- Defining formula for `adamWStep`. -/
theorem adamWStep_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam ηt : ℝ) :
    adamWStep L β₁ β₂ lam ηt = fun prev ↦
      (WithLp.toLp ⊤ fun j ↦
          (1 - lam * ηt) * prev.1 j -
            ηt * adamRatio (β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j)
              (β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2),
        WithLp.toLp ⊤ fun j ↦ β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j,
        WithLp.toLp ⊤ fun j ↦ β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2) := by
  rfl

/-- Evaluation formula for `adamWStep`. -/
@[simp, grind =]
theorem adamWStep_apply (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam ηt : ℝ)
    (prev : PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    adamWStep L β₁ β₂ lam ηt prev =
      (WithLp.toLp ⊤ fun j ↦
          (1 - lam * ηt) * prev.1 j -
            ηt * adamRatio (β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j)
              (β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2),
        WithLp.toLp ⊤ fun j ↦ β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j,
        WithLp.toLp ⊤ fun j ↦ β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2) := by
  rfl

/-- Deterministic rollout of `AdamW` from initialization `x₀` with `m 0 = 0` and `v 0 = 0`,
returning `(x t, m t, v t)` at step `t`. -/
def adamWTraj (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) :=
  Nat.rec (x₀, 0, 0) fun t prev ↦ adamWStep L β₁ β₂ lam (η (t + 1)) prev

/-- Defining formula for `adamWTraj`. -/
theorem adamWTraj_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    adamWTraj L β₁ β₂ lam η x₀ =
      Nat.rec (x₀, 0, 0) fun t prev ↦ adamWStep L β₁ β₂ lam (η (t + 1)) prev := by
  rfl

/-- Initial state of `adamWTraj` at `t = 0`. -/
@[simp, grind =]
theorem adamWTraj_zero (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    adamWTraj L β₁ β₂ lam η x₀ 0 = (x₀, 0, 0) := by
  rfl

/-- Recursive step formula for `adamWTraj` at `t + 1`. -/
theorem adamWTraj_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) :
    adamWTraj L β₁ β₂ lam η x₀ (t + 1) =
      adamWStep L β₁ β₂ lam (η (t + 1)) (adamWTraj L β₁ β₂ lam η x₀ t) := by
  rfl

/-- Initial iterate component of `adamWTraj`. -/
theorem adamWTraj_x_zero (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    (adamWTraj L β₁ β₂ lam η x₀ 0).1 = x₀ := by
  rfl

/-- Coordinatewise momentum recurrence of `adamWTraj`. -/
@[simp, grind =]
theorem adamWTraj_m_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (adamWTraj L β₁ β₂ lam η x₀ (t + 1)).2.1 j =
      β₁ * (adamWTraj L β₁ β₂ lam η x₀ t).2.1 j +
        (1 - β₁) * coordGrad L (adamWTraj L β₁ β₂ lam η x₀ t).1 j := by
  rw [adamWTraj_succ, adamWStep_apply]

/-- Coordinatewise second-moment recurrence of `adamWTraj`. -/
@[simp, grind =]
theorem adamWTraj_v_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (adamWTraj L β₁ β₂ lam η x₀ (t + 1)).2.2 j =
      β₂ * (adamWTraj L β₁ β₂ lam η x₀ t).2.2 j +
        (1 - β₂) * coordGrad L (adamWTraj L β₁ β₂ lam η x₀ t).1 j ^ 2 := by
  rw [adamWTraj_succ, adamWStep_apply]

/-- Coordinatewise parameter update of `adamWTraj`. -/
theorem adamWTraj_x_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (adamWTraj L β₁ β₂ lam η x₀ (t + 1)).1 j =
      (1 - lam * η (t + 1)) * (adamWTraj L β₁ β₂ lam η x₀ t).1 j -
        η (t + 1) *
          adamRatio ((adamWTraj L β₁ β₂ lam η x₀ (t + 1)).2.1 j)
            ((adamWTraj L β₁ β₂ lam η x₀ (t + 1)).2.2 j) := by
  rw [adamWTraj_succ, adamWStep_apply]

/-- The deterministic rollout `adamWTraj` satisfies `IsAdamWTraj` for any hyperparameters, step
schedule, objective `L`, and starting point `x₀`. -/
theorem adamWTraj_isAdamWTraj (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    IsAdamWTraj L β₁ β₂ lam η (fun t ↦ (adamWTraj L β₁ β₂ lam η x₀ t).1)
      (fun t ↦ (adamWTraj L β₁ β₂ lam η x₀ t).2.1)
      (fun t ↦ (adamWTraj L β₁ β₂ lam η x₀ t).2.2) := by
  rw [isAdamWTraj_iff]
  refine ⟨⟨fun j ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_⟩, ?_, ?_⟩
  · simp [PiLp.zero_apply]
  · exact adamWTraj_m_succ L β₁ β₂ lam η x₀ t j
  · exact adamWTraj_v_succ L β₁ β₂ lam η x₀ t j
  · exact adamWTraj_x_succ L β₁ β₂ lam η x₀ t j
  · simp
  · simp

/-- Trajectory predicate for Adam with $\ell_2$ regularization (`g = ∇ L (x t) + lam • x t`),
initialized with `m 0 = 0` and `v 0 = 0`. -/
def IsAdamL2RegTraj (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) : Prop :=
  m 0 = 0 ∧ v 0 = 0 ∧
    (∀ t : ℕ, ∀ j : ι,
      m (t + 1) j = β₁ * m t j + (1 - β₁) * (coordGrad L (x t) j + lam * x t j)) ∧
    (∀ t : ℕ, ∀ j : ι,
      v (t + 1) j = β₂ * v t j + (1 - β₂) * (coordGrad L (x t) j + lam * x t j) ^ 2) ∧
    (∀ t : ℕ, ∀ j : ι,
      x (t + 1) j = x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j))

/-- Defining equivalence for `IsAdamL2RegTraj`. -/
theorem isAdamL2RegTraj_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    IsAdamL2RegTraj L β₁ β₂ lam η x m v ↔
      m 0 = 0 ∧ v 0 = 0 ∧
        (∀ t : ℕ, ∀ j : ι,
          m (t + 1) j = β₁ * m t j + (1 - β₁) * (coordGrad L (x t) j + lam * x t j)) ∧
        (∀ t : ℕ, ∀ j : ι,
          v (t + 1) j = β₂ * v t j + (1 - β₂) * (coordGrad L (x t) j + lam * x t j) ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j = x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j)) :=
  Iff.rfl

/-- Characterization of `IsAdamL2RegTraj`. -/
@[simp, grind =]
theorem isAdamL2RegTraj_iff {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    IsAdamL2RegTraj L β₁ β₂ lam η x m v ↔
      m 0 = 0 ∧ v 0 = 0 ∧
        (∀ t : ℕ, ∀ j : ι,
          m (t + 1) j = β₁ * m t j + (1 - β₁) * (coordGrad L (x t) j + lam * x t j)) ∧
        (∀ t : ℕ, ∀ j : ι,
          v (t + 1) j = β₂ * v t j + (1 - β₂) * (coordGrad L (x t) j + lam * x t j) ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j = x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j)) :=
  Iff.rfl

/-- Zero-initial momentum `m 0 = 0` extracted from `IsAdamL2RegTraj`. -/
theorem IsAdamL2RegTraj.m_zero {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamL2RegTraj L β₁ β₂ lam η x m v) :
    m 0 = 0 :=
  (isAdamL2RegTraj_iff.mp h).1

/-- Zero-initial second moment `v 0 = 0` extracted from `IsAdamL2RegTraj`. -/
theorem IsAdamL2RegTraj.v_zero {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamL2RegTraj L β₁ β₂ lam η x m v) :
    v 0 = 0 :=
  (isAdamL2RegTraj_iff.mp h).2.1

/-- First-moment recurrence extracted from `IsAdamL2RegTraj`. -/
theorem IsAdamL2RegTraj.m_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamL2RegTraj L β₁ β₂ lam η x m v) (t : ℕ) (j : ι) :
    m (t + 1) j = β₁ * m t j + (1 - β₁) * (coordGrad L (x t) j + lam * x t j) :=
  (isAdamL2RegTraj_iff.mp h).2.2.1 t j

/-- Second-moment recurrence extracted from `IsAdamL2RegTraj`. -/
theorem IsAdamL2RegTraj.v_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamL2RegTraj L β₁ β₂ lam η x m v) (t : ℕ) (j : ι) :
    v (t + 1) j = β₂ * v t j + (1 - β₂) * (coordGrad L (x t) j + lam * x t j) ^ 2 :=
  (isAdamL2RegTraj_iff.mp h).2.2.2.1 t j

/-- Coordinatewise parameter update extracted from `IsAdamL2RegTraj`. -/
theorem IsAdamL2RegTraj.x_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamL2RegTraj L β₁ β₂ lam η x m v) (t : ℕ) (j : ι) :
    x (t + 1) j = x t j - η (t + 1) * adamRatio (m (t + 1) j) (v (t + 1) j) :=
  (isAdamL2RegTraj_iff.mp h).2.2.2.2 t j

/-- Each coordinate of an $\ell_2$-regularized Adam trajectory satisfies `IsAdamScalarSeq`. -/
theorem IsAdamL2RegTraj.isAdamScalarSeq_coord {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsAdamL2RegTraj L β₁ β₂ lam η x m v) (j : ι) :
    IsAdamScalarSeq β₁ β₂ (fun t ↦ v t j)
      (fun t ↦ coordGrad L (x (t - 1)) j + lam * x (t - 1) j) (fun t ↦ m t j) := by
  rw [isAdamScalarSeq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h.v_zero, PiLp.zero_apply]
  · intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    linarith [h.v_succ k j]
  · simp [h.m_zero, h.v_zero, PiLp.zero_apply]
  · intro t ht
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    exact h.m_succ k j

/-- Single transition step `(x, m, v) ↦ (xNext, mNext, vNext)` of $\ell_2$-regularized Adam. -/
def adamL2RegStep (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam ηt : ℝ)
    (prev : PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) :=
  let gNext : ι → ℝ := fun j ↦ coordGrad L prev.1 j + lam * prev.1 j
  let mNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦ β₁ * prev.2.1 j + (1 - β₁) * gNext j
  let vNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦ β₂ * prev.2.2 j + (1 - β₂) * gNext j ^ 2
  let xNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦ prev.1 j - ηt * adamRatio (mNext j) (vNext j)
  (xNext, mNext, vNext)

/-- Defining formula for `adamL2RegStep`. -/
theorem adamL2RegStep_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam ηt : ℝ) :
    adamL2RegStep L β₁ β₂ lam ηt = fun prev ↦
      (WithLp.toLp ⊤ fun j ↦
          prev.1 j -
            ηt *
              adamRatio
                (β₁ * prev.2.1 j + (1 - β₁) * (coordGrad L prev.1 j + lam * prev.1 j))
                (β₂ * prev.2.2 j + (1 - β₂) * (coordGrad L prev.1 j + lam * prev.1 j) ^ 2),
        WithLp.toLp ⊤ fun j ↦
          β₁ * prev.2.1 j + (1 - β₁) * (coordGrad L prev.1 j + lam * prev.1 j),
        WithLp.toLp ⊤ fun j ↦
          β₂ * prev.2.2 j + (1 - β₂) * (coordGrad L prev.1 j + lam * prev.1 j) ^ 2) := by
  rfl

/-- Evaluation formula for `adamL2RegStep`. -/
@[simp, grind =]
theorem adamL2RegStep_apply (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam ηt : ℝ)
    (prev : PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    adamL2RegStep L β₁ β₂ lam ηt prev =
      (WithLp.toLp ⊤ fun j ↦
          prev.1 j -
            ηt *
              adamRatio
                (β₁ * prev.2.1 j + (1 - β₁) * (coordGrad L prev.1 j + lam * prev.1 j))
                (β₂ * prev.2.2 j + (1 - β₂) * (coordGrad L prev.1 j + lam * prev.1 j) ^ 2),
        WithLp.toLp ⊤ fun j ↦
          β₁ * prev.2.1 j + (1 - β₁) * (coordGrad L prev.1 j + lam * prev.1 j),
        WithLp.toLp ⊤ fun j ↦
          β₂ * prev.2.2 j + (1 - β₂) * (coordGrad L prev.1 j + lam * prev.1 j) ^ 2) := by
  rfl

/-- Deterministic rollout of $\ell_2$-regularized Adam from initialization `x₀` with `m 0 = 0`
and `v 0 = 0`, returning `(x t, m t, v t)` at step `t`. -/
def adamL2RegTraj (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) :=
  Nat.rec (x₀, 0, 0) fun t prev ↦ adamL2RegStep L β₁ β₂ lam (η (t + 1)) prev

/-- Defining formula for `adamL2RegTraj`. -/
theorem adamL2RegTraj_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    adamL2RegTraj L β₁ β₂ lam η x₀ =
      Nat.rec (x₀, 0, 0) fun t prev ↦ adamL2RegStep L β₁ β₂ lam (η (t + 1)) prev := by
  rfl

/-- Initial state of `adamL2RegTraj` at `t = 0`. -/
@[simp, grind =]
theorem adamL2RegTraj_zero (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    adamL2RegTraj L β₁ β₂ lam η x₀ 0 = (x₀, 0, 0) := by
  rfl

/-- Recursive step formula for `adamL2RegTraj` at `t + 1`. -/
theorem adamL2RegTraj_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) :
    adamL2RegTraj L β₁ β₂ lam η x₀ (t + 1) =
      adamL2RegStep L β₁ β₂ lam (η (t + 1)) (adamL2RegTraj L β₁ β₂ lam η x₀ t) := by
  rfl

/-- Initial iterate component of `adamL2RegTraj`. -/
theorem adamL2RegTraj_x_zero (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    (adamL2RegTraj L β₁ β₂ lam η x₀ 0).1 = x₀ := by
  rfl

/-- Coordinatewise momentum recurrence of `adamL2RegTraj`. -/
@[simp, grind =]
theorem adamL2RegTraj_m_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (adamL2RegTraj L β₁ β₂ lam η x₀ (t + 1)).2.1 j =
      β₁ * (adamL2RegTraj L β₁ β₂ lam η x₀ t).2.1 j +
        (1 - β₁) *
          (coordGrad L (adamL2RegTraj L β₁ β₂ lam η x₀ t).1 j +
            lam * (adamL2RegTraj L β₁ β₂ lam η x₀ t).1 j) := by
  rw [adamL2RegTraj_succ, adamL2RegStep_apply]

/-- Coordinatewise second-moment recurrence of `adamL2RegTraj`. -/
@[simp, grind =]
theorem adamL2RegTraj_v_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (adamL2RegTraj L β₁ β₂ lam η x₀ (t + 1)).2.2 j =
      β₂ * (adamL2RegTraj L β₁ β₂ lam η x₀ t).2.2 j +
        (1 - β₂) *
          (coordGrad L (adamL2RegTraj L β₁ β₂ lam η x₀ t).1 j +
            lam * (adamL2RegTraj L β₁ β₂ lam η x₀ t).1 j) ^ 2 := by
  rw [adamL2RegTraj_succ, adamL2RegStep_apply]

/-- Coordinatewise parameter update of `adamL2RegTraj`. -/
theorem adamL2RegTraj_x_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (adamL2RegTraj L β₁ β₂ lam η x₀ (t + 1)).1 j =
      (adamL2RegTraj L β₁ β₂ lam η x₀ t).1 j -
        η (t + 1) *
          adamRatio ((adamL2RegTraj L β₁ β₂ lam η x₀ (t + 1)).2.1 j)
            ((adamL2RegTraj L β₁ β₂ lam η x₀ (t + 1)).2.2 j) := by
  rw [adamL2RegTraj_succ, adamL2RegStep_apply]

/-- The deterministic rollout `adamL2RegTraj` satisfies `IsAdamL2RegTraj`. -/
theorem adamL2RegTraj_isAdamL2RegTraj (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    IsAdamL2RegTraj L β₁ β₂ lam η (fun t ↦ (adamL2RegTraj L β₁ β₂ lam η x₀ t).1)
      (fun t ↦ (adamL2RegTraj L β₁ β₂ lam η x₀ t).2.1)
      (fun t ↦ (adamL2RegTraj L β₁ β₂ lam η x₀ t).2.2) := by
  rw [isAdamL2RegTraj_iff]
  refine ⟨by simp, by simp, fun t j ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_⟩
  · exact adamL2RegTraj_m_succ L β₁ β₂ lam η x₀ t j
  · exact adamL2RegTraj_v_succ L β₁ β₂ lam η x₀ t j
  · exact adamL2RegTraj_x_succ L β₁ β₂ lam η x₀ t j

/-- Recurrence predicate for the $\epsilon$-stabilized `AdamW` variant with update denominator
`Real.sqrt (v (t + 1) j) + eps`. -/
def IsEpsilonAdamWRecurrence (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) : Prop :=
  (∀ j : ι, 0 ≤ v 0 j ∧ |m 0 j| ≤ Real.sqrt (v 0 j)) ∧
    (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
    (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
    (∀ t : ℕ, ∀ j : ι,
      x (t + 1) j =
        (1 - lam * η (t + 1)) * x t j -
          η (t + 1) * (m (t + 1) j / (Real.sqrt (v (t + 1) j) + eps)))

/-- Defining equivalence for `IsEpsilonAdamWRecurrence`. -/
theorem isEpsilonAdamWRecurrence_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v ↔
      (∀ j : ι, 0 ≤ v 0 j ∧ |m 0 j| ≤ Real.sqrt (v 0 j)) ∧
        (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
        (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j =
            (1 - lam * η (t + 1)) * x t j -
              η (t + 1) * (m (t + 1) j / (Real.sqrt (v (t + 1) j) + eps))) :=
  Iff.rfl

/-- Characterization of `IsEpsilonAdamWRecurrence`. -/
@[simp, grind =]
theorem isEpsilonAdamWRecurrence_iff {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam eps : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v ↔
      (∀ j : ι, 0 ≤ v 0 j ∧ |m 0 j| ≤ Real.sqrt (v 0 j)) ∧
        (∀ t : ℕ, ∀ j : ι, m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j) ∧
        (∀ t : ℕ, ∀ j : ι, v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2) ∧
        (∀ t : ℕ, ∀ j : ι,
          x (t + 1) j =
            (1 - lam * η (t + 1)) * x t j -
              η (t + 1) * (m (t + 1) j / (Real.sqrt (v (t + 1) j) + eps))) :=
  Iff.rfl

/-- Initial second-moment nonnegativity extracted from `IsEpsilonAdamWRecurrence`. -/
theorem IsEpsilonAdamWRecurrence.v0_nonneg {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam eps : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v) (j : ι) :
    0 ≤ v 0 j :=
  ((isEpsilonAdamWRecurrence_iff.mp h).1 j).1

/-- Initial momentum bound extracted from `IsEpsilonAdamWRecurrence`. -/
theorem IsEpsilonAdamWRecurrence.abs_m0_le_sqrt {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam eps : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v) (j : ι) :
    |m 0 j| ≤ Real.sqrt (v 0 j) :=
  ((isEpsilonAdamWRecurrence_iff.mp h).1 j).2

/-- First-moment recurrence extracted from `IsEpsilonAdamWRecurrence`. -/
theorem IsEpsilonAdamWRecurrence.m_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam eps : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v) (t : ℕ) (j : ι) :
    m (t + 1) j = β₁ * m t j + (1 - β₁) * coordGrad L (x t) j :=
  (isEpsilonAdamWRecurrence_iff.mp h).2.1 t j

/-- Second-moment recurrence extracted from `IsEpsilonAdamWRecurrence`. -/
theorem IsEpsilonAdamWRecurrence.v_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam eps : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v) (t : ℕ) (j : ι) :
    v (t + 1) j = β₂ * v t j + (1 - β₂) * coordGrad L (x t) j ^ 2 :=
  (isEpsilonAdamWRecurrence_iff.mp h).2.2.1 t j

/-- Coordinatewise parameter update extracted from `IsEpsilonAdamWRecurrence`. -/
theorem IsEpsilonAdamWRecurrence.x_succ {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam eps : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v) (t : ℕ) (j : ι) :
    x (t + 1) j =
      (1 - lam * η (t + 1)) * x t j -
        η (t + 1) * (m (t + 1) j / (Real.sqrt (v (t + 1) j) + eps)) :=
  (isEpsilonAdamWRecurrence_iff.mp h).2.2.2 t j

/-- When `0 ≤ β₂ ≤ 1`, the second-moment sequence `v t j` in `IsEpsilonAdamWRecurrence` remains
nonnegative for all `t`. -/
theorem IsEpsilonAdamWRecurrence.v_nonneg {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam eps : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v)
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ 1) (t : ℕ) (j : ι) :
    0 ≤ v t j := by
  induction t with
  | zero => exact h.v0_nonneg j
  | succ t ih =>
    rw [h.v_succ t j]
    nlinarith [sq_nonneg (coordGrad L (x t) j)]

/-- When `eps = 0`, `IsEpsilonAdamWRecurrence` reduces to `IsAdamWRecurrence`. -/
theorem isEpsilonAdamWRecurrence_zero_eps_iff {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)} :
    IsEpsilonAdamWRecurrence L β₁ β₂ lam 0 η x m v ↔ IsAdamWRecurrence L β₁ β₂ lam η x m v := by
  simp only [isEpsilonAdamWRecurrence_iff, isAdamWRecurrence_iff, add_zero, adamRatio_def]

/-- Single transition step `(x, m, v) ↦ (xNext, mNext, vNext)` of $\epsilon$-stabilized
`AdamW`. -/
def epsilonAdamWStep (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam eps ηt : ℝ)
    (prev : PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) :=
  let mNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦ β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j
  let vNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦ β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2
  let xNext : PiLp ⊤ (fun _ : ι ↦ ℝ) :=
    WithLp.toLp ⊤ fun j ↦
      (1 - lam * ηt) * prev.1 j - ηt * (mNext j / (Real.sqrt (vNext j) + eps))
  (xNext, mNext, vNext)

/-- Defining formula for `epsilonAdamWStep`. -/
theorem epsilonAdamWStep_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam eps ηt : ℝ) :
    epsilonAdamWStep L β₁ β₂ lam eps ηt = fun prev ↦
      (WithLp.toLp ⊤ fun j ↦
          (1 - lam * ηt) * prev.1 j -
            ηt *
              ((β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j) /
                (Real.sqrt (β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2) + eps)),
        WithLp.toLp ⊤ fun j ↦ β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j,
        WithLp.toLp ⊤ fun j ↦ β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2) := by
  rfl

/-- Evaluation formula for `epsilonAdamWStep`. -/
@[simp, grind =]
theorem epsilonAdamWStep_apply (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ) (β₁ β₂ lam eps ηt : ℝ)
    (prev : PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    epsilonAdamWStep L β₁ β₂ lam eps ηt prev =
      (WithLp.toLp ⊤ fun j ↦
          (1 - lam * ηt) * prev.1 j -
            ηt *
              ((β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j) /
                (Real.sqrt (β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2) + eps)),
        WithLp.toLp ⊤ fun j ↦ β₁ * prev.2.1 j + (1 - β₁) * coordGrad L prev.1 j,
        WithLp.toLp ⊤ fun j ↦ β₂ * prev.2.2 j + (1 - β₂) * coordGrad L prev.1 j ^ 2) := by
  rfl

/-- Deterministic rollout of $\epsilon$-stabilized `AdamW` from initialization `x₀` with
`m 0 = 0` and `v 0 = 0`, returning `(x t, m t, v t)` at step `t`. -/
def epsilonAdamWTraj (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) × PiLp ⊤ (fun _ : ι ↦ ℝ) :=
  Nat.rec (x₀, 0, 0) fun t prev ↦ epsilonAdamWStep L β₁ β₂ lam eps (η (t + 1)) prev

/-- Defining formula for `epsilonAdamWTraj`. -/
theorem epsilonAdamWTraj_def (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    epsilonAdamWTraj L β₁ β₂ lam eps η x₀ =
      Nat.rec (x₀, 0, 0) fun t prev ↦ epsilonAdamWStep L β₁ β₂ lam eps (η (t + 1)) prev := by
  rfl

/-- Initial state of `epsilonAdamWTraj` at `t = 0`. -/
@[simp, grind =]
theorem epsilonAdamWTraj_zero (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    epsilonAdamWTraj L β₁ β₂ lam eps η x₀ 0 = (x₀, 0, 0) := by
  rfl

/-- Recursive step formula for `epsilonAdamWTraj` at `t + 1`. -/
theorem epsilonAdamWTraj_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) :
    epsilonAdamWTraj L β₁ β₂ lam eps η x₀ (t + 1) =
      epsilonAdamWStep L β₁ β₂ lam eps (η (t + 1)) (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t) := by
  rfl

/-- Coordinatewise momentum recurrence of `epsilonAdamWTraj`. -/
@[simp, grind =]
theorem epsilonAdamWTraj_m_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ (t + 1)).2.1 j =
      β₁ * (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t).2.1 j +
        (1 - β₁) * coordGrad L (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t).1 j := by
  rw [epsilonAdamWTraj_succ, epsilonAdamWStep_apply]

/-- Coordinatewise second-moment recurrence of `epsilonAdamWTraj`. -/
@[simp, grind =]
theorem epsilonAdamWTraj_v_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ (t + 1)).2.2 j =
      β₂ * (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t).2.2 j +
        (1 - β₂) * coordGrad L (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t).1 j ^ 2 := by
  rw [epsilonAdamWTraj_succ, epsilonAdamWStep_apply]

/-- Coordinatewise parameter update of `epsilonAdamWTraj`. -/
theorem epsilonAdamWTraj_x_succ (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) (t : ℕ) (j : ι) :
    (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ (t + 1)).1 j =
      (1 - lam * η (t + 1)) * (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t).1 j -
        η (t + 1) *
          ((epsilonAdamWTraj L β₁ β₂ lam eps η x₀ (t + 1)).2.1 j /
            (Real.sqrt ((epsilonAdamWTraj L β₁ β₂ lam eps η x₀ (t + 1)).2.2 j) + eps)) := by
  rw [epsilonAdamWTraj_succ, epsilonAdamWStep_apply]

/-- The deterministic rollout `epsilonAdamWTraj` satisfies `IsEpsilonAdamWRecurrence`. -/
theorem epsilonAdamWTraj_isEpsilonAdamWRecurrence (L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ)
    (β₁ β₂ lam eps : ℝ) (η : ℕ → ℝ) (x₀ : PiLp ⊤ (fun _ : ι ↦ ℝ)) :
    IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η
      (fun t ↦ (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t).1)
      (fun t ↦ (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t).2.1)
      (fun t ↦ (epsilonAdamWTraj L β₁ β₂ lam eps η x₀ t).2.2) := by
  rw [isEpsilonAdamWRecurrence_iff]
  refine ⟨fun j ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_⟩
  · simp [PiLp.zero_apply]
  · exact epsilonAdamWTraj_m_succ L β₁ β₂ lam eps η x₀ t j
  · exact epsilonAdamWTraj_v_succ L β₁ β₂ lam eps η x₀ t j
  · exact epsilonAdamWTraj_x_succ L β₁ β₂ lam eps η x₀ t j

/-- For any `0 ≤ β₂ ≤ 1` and `0 ≤ eps`, the stabilized denominator sequence
`ṽ t j = (Real.sqrt (v t j) + eps) ^ 2` of an $\epsilon$-stabilized `AdamW` recurrence satisfies
`IsAdamScalarSeq`, and the stabilized update ratio coincides with
`adamRatio (m (t + 1) j) (ṽ (t + 1) j)`. -/
theorem isAdamScalarSeq_eps_stabilized {L : PiLp ⊤ (fun _ : ι ↦ ℝ) → ℝ}
    {β₁ β₂ lam eps : ℝ} {η : ℕ → ℝ} {x m v : ℕ → PiLp ⊤ (fun _ : ι ↦ ℝ)}
    (h : IsEpsilonAdamWRecurrence L β₁ β₂ lam eps η x m v)
    (hβ₂₀ : 0 ≤ β₂) (hβ₂₁ : β₂ ≤ 1) (heps : 0 ≤ eps) (j : ι) :
    IsAdamScalarSeq β₁ β₂ (fun t ↦ (Real.sqrt (v t j) + eps) ^ 2)
      (fun t ↦ coordGrad L (x (t - 1)) j) (fun t ↦ m t j) ∧
    ∀ t : ℕ,
      m (t + 1) j / (Real.sqrt (v (t + 1) j) + eps) =
        adamRatio (m (t + 1) j) ((Real.sqrt (v (t + 1) j) + eps) ^ 2) := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [isAdamScalarSeq_iff]
    refine ⟨sq_nonneg _, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact eps_stabilized_v_bound hβ₂₀ hβ₂₁ (h.v_nonneg hβ₂₀ hβ₂₁ k j) heps (h.v_succ k j)
    · have hnn : 0 ≤ Real.sqrt (v 0 j) + eps := add_nonneg (Real.sqrt_nonneg _) heps
      rw [Real.sqrt_sq hnn]
      linarith [h.abs_m0_le_sqrt j]
    · intro t ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      exact h.m_succ k j
  · have hnn : 0 ≤ Real.sqrt (v (t + 1) j) + eps := add_nonneg (Real.sqrt_nonneg _) heps
    rw [adamRatio_def, Real.sqrt_sq hnn]

/-- Strict positivity of the $\epsilon$-stabilized second-moment denominator `(√v + eps) ^ 2`
whenever `0 < eps`. -/
theorem eps_stabilized_sq_pos (vVal : ℝ) {eps : ℝ} (heps : 0 < eps) :
    0 < (Real.sqrt vVal + eps) ^ 2 :=
  sq_pos_of_pos (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) heps)

end AdamWDefinitions

end

end

end Papers.arxiv_2404_04454
