module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatih Selim Aktas, Mustafa Celebi Pinar,
   "Separable Bregman Framework for Sparsity Constrained Nonlinear Optimization",
   arXiv:2409.12343, https://arxiv.org/abs/2409.12343. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2409_12343.RatesAndAlgorithms

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Accelerated Algorithms for Sparsity-Constrained Optimization

This module formalizes Section 6.1 (Algorithms 5–8) and a concrete `Fin 3` (`s = 2`) joint
non-vacuity witness for Fatih Selim Aktas and Mustafa Celebi Pinar, "Separable Bregman Framework
for Sparsity Constrained Nonlinear Optimization" (`arXiv:2409.12343`).

## Main declarations

- **Algorithm 5 (Line Search Strategy)**:
  `Papers.arxiv_2409_12343.lineSearchLoop`, `Papers.arxiv_2409_12343.lineSearchStep`,
  `Papers.arxiv_2409_12343.lineSearchStep_def`,
  `Papers.arxiv_2409_12343.lineSearchStep_mem_sparseSet`,
  `Papers.arxiv_2409_12343.lineSearchStep_descent`.
- **Algorithm 6 (Gradient-Based Restart)**:
  `Papers.arxiv_2409_12343.restartStep`, `Papers.arxiv_2409_12343.restartStep_def`,
  `Papers.arxiv_2409_12343.restartStep_mem_sparseSet`,
  `Papers.arxiv_2409_12343.restartStep_sufficient_decrease`,
  `Papers.arxiv_2409_12343.restartStep_descent`.
- **Algorithm 7 (Restricted Newton Step on `I₁(x)`)**:
  `Papers.arxiv_2409_12343.IsRestrictedNewtonCandidate`,
  `Papers.arxiv_2409_12343.isRestrictedNewtonCandidate_def`,
  `Papers.arxiv_2409_12343.isRestrictedNewtonCandidate_iff`,
  `Papers.arxiv_2409_12343.existsUnique_isRestrictedNewtonCandidate_of_posDef`,
  `Papers.arxiv_2409_12343.existsUnique_isRestrictedNewtonCandidate`,
  `Papers.arxiv_2409_12343.restrictedNewtonCand`,
  `Papers.arxiv_2409_12343.newtonStep`, `Papers.arxiv_2409_12343.newtonStep_def`,
  `Papers.arxiv_2409_12343.newtonStep_mem_sparseSet`,
  `Papers.arxiv_2409_12343.newtonStep_descent`,
  `Papers.arxiv_2409_12343.newtonStep_eq_self_of_isDStationary`.
- **Algorithm 8 (Monotone FISTA)**:
  `Papers.arxiv_2409_12343.mfistaState`, `Papers.arxiv_2409_12343.mfistaX`,
  `Papers.arxiv_2409_12343.mfistaY`, `Papers.arxiv_2409_12343.mfistaT`,
  `Papers.arxiv_2409_12343.mfistaZ`,
  `Papers.arxiv_2409_12343.mfistaX_mem_sparseSet`,
  `Papers.arxiv_2409_12343.mfistaX_antitone`,
  `Papers.arxiv_2409_12343.antitone_mfistaX`,
  `Papers.arxiv_2409_12343.one_le_mfistaT`,
  `Papers.arxiv_2409_12343.mfistaT_sq_sub`.
- **Concrete `Fin 3` (`s = 2`) joint witness**:
  `Papers.arxiv_2409_12343.fin3_joint_sparse_optimization_witness`.

## Source correspondence

- Section 6.1:
  - Algorithm 5: `lineSearchLoop`, `lineSearchStep`,
    `lineSearchStep_mem_sparseSet`, `lineSearchStep_descent`.
  - Algorithm 6: `restartStep`, `restartStep_mem_sparseSet`,
    `restartStep_sufficient_decrease`, `restartStep_descent`.
  - Algorithm 7: `IsRestrictedNewtonCandidate`,
    `existsUnique_isRestrictedNewtonCandidate`, `restrictedNewtonCand`, `newtonStep`,
    `newtonStep_mem_sparseSet`, `newtonStep_descent`, `newtonStep_eq_self_of_isDStationary`.
  - Algorithm 8: `mfistaState`, `mfistaX`, `mfistaY`, `mfistaT`, `mfistaZ`,
    `mfistaX_mem_sparseSet`, `mfistaX_antitone`, `one_le_mfistaT`, `mfistaT_sq_sub`.
-/

@[expose] public section

open Filter Set Topology PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_12343

/-! ### Private Helpers -/
private noncomputable def coordCLM'' {ι : Type*} [Fintype ι] (i : ι) :
    EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z : EuclideanSpace ℝ ι ↦ z i
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun z ↦ by
      have h := PiLp.norm_apply_le z i
      rw [Real.norm_eq_abs] at h
      exact h.trans_eq (one_mul _).symm)

@[simp]
private lemma coordCLM''_apply {ι : Type*} [Fintype ι] (i : ι) (z : EuclideanSpace ℝ ι) :
    coordCLM'' i z = z i :=
  rfl

/-! ### 1. Section 6.1 Algorithms (Line Search, Restart, Restricted Newton, and MFISTA) -/

section Algorithms

/-! #### Line Search Strategy -/

/-- Recursive line-search loop: tests step sizes `D_r = α ^ (J - (r + 1)) * d` for
`r = 0, ..., J - 1` and returns the first candidate satisfying the quadratic descent condition
`f(x_r) ≤ f(x) - β ‖x_r - x‖²`, or `x_{J-1}` at the end. -/
noncomputable def lineSearchLoop {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) (α : ℝ) (J : ℕ) (β : ℝ) (r : ℕ) :
    EuclideanSpace ℝ ι :=
  let xr := iwhtStep f (fun i ↦ α ^ (J - (r + 1)) * d i) s x
  if f xr ≤ f x - β * ‖xr - x‖ ^ 2 ∨ J ≤ r + 1 then xr
  else lineSearchLoop f d s x α J β (r + 1)
termination_by J - r

/-- Backtracking line-search step starting from `r = 0`. -/
noncomputable def lineSearchStep {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) (α : ℝ) (J : ℕ) (β : ℝ) :
    EuclideanSpace ℝ ι :=
  lineSearchLoop f d s x α J β 0

theorem lineSearchStep_def {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ)
    (x : EuclideanSpace ℝ ι) (α : ℝ) (J : ℕ) (β : ℝ) :
    lineSearchStep f d s x α J β = lineSearchLoop f d s x α J β 0 :=
  rfl

private lemma lineSearchLoop_mem_sparseSet {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) {d : ι → ℝ} (s : ℕ)
    (x : EuclideanSpace ℝ ι) {α : ℝ} (hα : 0 < α) (hd : ∀ i : ι, 0 < d i)
    (J : ℕ) (β : ℝ) (r : ℕ) :
    lineSearchLoop f d s x α J β r ∈ sparseSet ι s := by
  suffices h : ∀ m r : ℕ, J - r = m → lineSearchLoop f d s x α J β r ∈ sparseSet ι s from
    h (J - r) r rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hm
    rw [lineSearchLoop]
    split_ifs with hcond
    · exact (isIwhtStep_iwhtStep f (fun i ↦ α ^ (J - (r + 1)) * d i) s x).mem_sparseSet
        (fun i ↦ mul_pos (pow_pos hα _) (hd i))
    · push Not at hcond
      exact ih (J - (r + 1)) (by omega) (r + 1) rfl

/-- Sparsity feasibility of `lineSearchStep`: when `0 < α` and `0 < d`, every iterate returned by
`lineSearchStep` lies in `sparseSet ι s`. -/
theorem lineSearchStep_mem_sparseSet {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) {d : ι → ℝ} (s : ℕ)
    (x : EuclideanSpace ℝ ι) {α : ℝ} (hα : 0 < α) (hd : ∀ i : ι, 0 < d i)
    (J : ℕ) (β : ℝ) :
    lineSearchStep f d s x α J β ∈ sparseSet ι s :=
  lineSearchLoop_mem_sparseSet f s x hα hd J β 0

private lemma lineSearchLoop_descent {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {α β : ℝ} {J : ℕ}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i)
    (hx : x ∈ sparseSet ι s) (hhd : ∀ i : ι, h i + 2 * β ≤ d i)
    (r : ℕ) (hr : r < J) :
    let y := lineSearchLoop f d s x α J β r
    f y ≤ f x - β * ‖y - x‖ ^ 2 := by
  suffices h : ∀ m r : ℕ, r < J → J - r = m →
      f (lineSearchLoop f d s x α J β r) ≤ f x - β * ‖lineSearchLoop f d s x α J β r - x‖ ^ 2 from
    h (J - r) r hr rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro r hr hm
    rw [lineSearchLoop]
    split_ifs with hcond
    · rcases hcond with hdec | hge
      · exact hdec
      · have hsub0 : J - (r + 1) = 0 := by omega
        have hd_eq : (fun i : ι ↦ α ^ (J - (r + 1)) * d i) = d := by
          funext i
          simp [hsub0]
        rw [hd_eq]
        have hdec := iwhtStep_sufficient_decrease hf hd hx (isIwhtStep_iwhtStep f d s x)
        have hquad : 2 * β * ‖iwhtStep f d s x - x‖ ^ 2 ≤
            diagQuad (fun i ↦ d i - h i) (iwhtStep f d s x - x) :=
          mul_norm_sq_le_diagQuad (fun i ↦ by linarith [hhd i]) _
        linarith
    · push Not at hcond
      exact ih (J - (r + 1)) (by omega) (r + 1) hcond.2 rfl

/-- Descent guarantee for `lineSearchStep`: for `x ∈ C_s`, `0 < d`, `0 < J`, and
`h_i + 2β ≤ d_i`, `f(y) ≤ f(x) - β ‖y - x‖²` where `y = lineSearchStep f d s x α J β`. -/
theorem lineSearchStep_descent {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {α β : ℝ} {J : ℕ}
    (hf : IsDiagSmooth h f) (hd : ∀ i : ι, 0 < d i) (hJ : 0 < J)
    (hx : x ∈ sparseSet ι s) (hhd : ∀ i : ι, h i + 2 * β ≤ d i) :
    let y := lineSearchStep f d s x α J β
    f y ≤ f x - β * ‖y - x‖ ^ 2 :=
  lineSearchLoop_descent hf hd hx hhd 0 hJ

/-! #### Gradient-Based Restart -/

/-- Gradient-based restart step using scaled diagonal majorant `γ * d`. -/
noncomputable def restartStep {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ) (γ : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  iwhtStep f (fun i ↦ γ * d i) s x

theorem restartStep_def {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (d : ι → ℝ) (s : ℕ) (γ : ℝ)
    (x : EuclideanSpace ℝ ι) :
    restartStep f d s γ x = iwhtStep f (fun i ↦ γ * d i) s x :=
  rfl

/-- Sparsity feasibility of `restartStep`: for `0 < γ` and `0 < d`, `restartStep f d s γ x`
lies in `sparseSet ι s`. -/
theorem restartStep_mem_sparseSet {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) {d : ι → ℝ} (s : ℕ) {γ : ℝ}
    (hγ : 0 < γ) (hd : ∀ i : ι, 0 < d i) (x : EuclideanSpace ℝ ι) :
    restartStep f d s γ x ∈ sparseSet ι s :=
  (isIwhtStep_iwhtStep f (fun i ↦ γ * d i) s x).mem_sparseSet (fun i ↦ mul_pos hγ (hd i))

/-- Quadratic decrease bound for `restartStep`: for `x ∈ C_s`, `0 < γ`, and `0 < d`,
`f(restartStep f d s γ x) ≤ f(x) - (1 / 2) diagQuad (γ d - h) (restartStep f d s γ x - x)`. -/
theorem restartStep_sufficient_decrease {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {γ : ℝ} {x : EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hγ : 0 < γ) (hd : ∀ i : ι, 0 < d i)
    (hx : x ∈ sparseSet ι s) :
    f (restartStep f d s γ x) ≤
      f x - (1 / 2) * diagQuad (fun i ↦ γ * d i - h i) (restartStep f d s γ x - x) :=
  iwhtStep_sufficient_decrease hf (fun i ↦ mul_pos hγ (hd i)) hx
    (isIwhtStep_iwhtStep f (fun i ↦ γ * d i) s x)

/-- Objective monotonicity for `restartStep`: when `h_i ≤ γ * d_i` and `x ∈ C_s`,
`f(restartStep f d s γ x) ≤ f(x)`. -/
theorem restartStep_descent {ι : Type*} [Fintype ι]
    {h d : ι → ℝ} {s : ℕ} {f : EuclideanSpace ℝ ι → ℝ} {γ : ℝ} {x : EuclideanSpace ℝ ι}
    (hf : IsDiagSmooth h f) (hγ : 0 < γ) (hd : ∀ i : ι, 0 < d i)
    (hhd : ∀ i : ι, h i ≤ γ * d i) (hx : x ∈ sparseSet ι s) :
    f (restartStep f d s γ x) ≤ f x := by
  have hdec := restartStep_sufficient_decrease hf hγ hd hx
  have hnn : 0 ≤ diagQuad (fun i ↦ γ * d i - h i) (restartStep f d s γ x - x) :=
    diagQuad_nonneg (fun i ↦ sub_nonneg.mpr (hhd i)) _
  linarith

/-! #### Restricted Newton Step on `I₁(x)` -/

/-- Restricted Newton system on `I₁(x)`: `v` vanishes on `zeroSupport x` and solves
`(∇²f(x) (v - x))_i = -∇_i f(x)` for all `i ∈ activeSupport x`. -/
def IsRestrictedNewtonCandidate {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) : Prop :=
  (∀ i ∈ zeroSupport x, v i = 0) ∧
    ∀ i ∈ activeSupport x,
      by classical
         exact ⟪fderiv ℝ (gradient f) x (v - x), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
           -gradient f x i

theorem isRestrictedNewtonCandidate_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    IsRestrictedNewtonCandidate f x v ↔
      (∀ i ∈ zeroSupport x, v i = 0) ∧
        ∀ i ∈ activeSupport x,
          ⟪fderiv ℝ (gradient f) x (v - x), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
            -gradient f x i := by
  unfold IsRestrictedNewtonCandidate
  convert Iff.rfl

@[simp, grind =]
theorem isRestrictedNewtonCandidate_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    IsRestrictedNewtonCandidate f x v ↔
      (∀ i ∈ zeroSupport x, v i = 0) ∧
        ∀ i ∈ activeSupport x,
          ⟪fderiv ℝ (gradient f) x (v - x), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
            -gradient f x i :=
  isRestrictedNewtonCandidate_def f x v

lemma IsRestrictedNewtonCandidate.mem_sparseSet {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x v : EuclideanSpace ℝ ι} {s : ℕ}
    (hx : x ∈ sparseSet ι s) (hv : IsRestrictedNewtonCandidate f x v) :
    v ∈ sparseSet ι s := by
  rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
  have hsub : activeSupport v ⊆ activeSupport x := fun i hi ↦ by
    by_contra hi_not
    exact (mem_activeSupport_iff.mp hi) (hv.1 i (notMem_activeSupport_iff.mp hi_not))
  exact (Finset.card_le_card hsub).trans
    (by rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hx)

/-- Existence and uniqueness of the restricted Newton candidate whenever `fderiv ℝ (gradient f) x`
is positive definite on `{u | ∀ i ∈ zeroSupport x, u i = 0}`. -/
theorem existsUnique_isRestrictedNewtonCandidate_of_posDef {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (hpd : ∀ u : EuclideanSpace ℝ ι,
      (∀ i ∈ zeroSupport x, u i = 0) → u ≠ 0 →
        0 < ⟪fderiv ℝ (gradient f) x u, u⟫_ℝ) :
    ∃! v : EuclideanSpace ℝ ι, IsRestrictedNewtonCandidate f x v := by
  classical
  let V : Submodule ℝ (EuclideanSpace ℝ ι) :=
    { carrier := {u : EuclideanSpace ℝ ι | ∀ i ∈ zeroSupport x, u i = 0}
      add_mem' := fun hu hv i hi ↦ by simp [hu i hi, hv i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun c _ hu i hi ↦ by simp [hu i hi] }
  let Φ : V →ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
    { toFun := fun u ↦
        { toFun := fun w ↦ ⟪fderiv ℝ (gradient f) x u.1, w.1⟫_ℝ
          map_add' := fun w₁ w₂ ↦ by simp [inner_add_right]
          map_smul' := fun c w ↦ by simp [inner_smul_right] }
      map_add' := fun u₁ u₂ ↦ by ext w; simp [inner_add_left]
      map_smul' := fun c u ↦ by ext w; simp [inner_smul_left] }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    by_contra hu0
    have hu1 : u.1 ≠ 0 := fun h ↦ hu0 (Subtype.ext h)
    have hpos := hpd u.1 u.2 hu1
    have hzero : (Φ u) u = 0 := by rw [hu]; rfl
    change ⟪fderiv ℝ (gradient f) x u.1, u.1⟫_ℝ = 0 at hzero
    linarith
  have hΦ_bij : Function.Bijective Φ :=
    ⟨hΦ_inj,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).mp hΦ_inj⟩
  let ℓ : V →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ -⟪gradient f x, w.1⟫_ℝ
      map_add' := fun w₁ w₂ ↦ by simp [inner_add_right]; ring
      map_smul' := fun c w ↦ by simp [inner_smul_right] }
  obtain ⟨u, hu⟩ := hΦ_bij.2 ℓ
  refine ⟨x + u.1, ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun v' hv' ↦ ?_⟩
  · have hxi : x i = 0 := mem_zeroSupport_iff.mp hi
    have hui : u.1 i = 0 := u.2 i hi
    simp [hxi, hui]
  · let eᵢ : EuclideanSpace ℝ ι := EuclideanSpace.single i (1 : ℝ)
    have heᵢ : eᵢ ∈ V := fun j hj ↦ by
      have hne : j ≠ i := fun h ↦
        (Finset.disjoint_left.mp (disjoint_activeSupport_zeroSupport x)) hi (h ▸ hj)
      simp [eᵢ, hne]
    have heq : (Φ u) ⟨eᵢ, heᵢ⟩ = ℓ ⟨eᵢ, heᵢ⟩ := by rw [hu]
    change ⟪fderiv ℝ (gradient f) x u.1, eᵢ⟫_ℝ = -⟪gradient f x, eᵢ⟫_ℝ at heq
    have hinner_e : ⟪gradient f x, eᵢ⟫_ℝ = gradient f x i := by
      rw [PiLp.inner_apply]
      simp [eᵢ, EuclideanSpace.single]
    simpa [add_sub_cancel_left, eᵢ, hinner_e] using heq
  · have hv'1 : ∀ i ∈ zeroSupport x, v' i = 0 := hv'.1
    have hv'2 : ∀ i ∈ activeSupport x,
        ⟪fderiv ℝ (gradient f) x (v' - x), EuclideanSpace.single i (1 : ℝ)⟫_ℝ =
          -gradient f x i :=
      hv'.2
    have hu'_mem : v' - x ∈ V := fun i hi ↦ by
      have hxi : x i = 0 := mem_zeroSupport_iff.mp hi
      simp [hv'1 i hi, hxi]
    have hΦ_eq : Φ ⟨v' - x, hu'_mem⟩ = ℓ := by
      ext w
      have hw_sum : w.1 = ∑ i ∈ activeSupport x, (w.1 i) • EuclideanSpace.single i (1 : ℝ) := by
        ext j
        let eval : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
          { toFun := fun v ↦ v j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        change eval w.1 = eval (∑ i ∈ activeSupport x, (w.1 i) • EuclideanSpace.single i (1 : ℝ))
        rw [map_sum]
        change w.1 j = ∑ i ∈ activeSupport x, ((w.1 i) • EuclideanSpace.single i (1 : ℝ)) j
        simp only [PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single, PiLp.single_apply,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, mem_activeSupport_iff]
        split_ifs with hj
        · rfl
        · exact w.2 j (mem_zeroSupport_iff.mpr (not_ne_iff.mp hj))
      change ⟪fderiv ℝ (gradient f) x (v' - x), w.1⟫_ℝ = -⟪gradient f x, w.1⟫_ℝ
      rw [hw_sum, inner_sum, inner_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hinner_e : ⟪gradient f x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = gradient f x i := by
        rw [PiLp.inner_apply]
        simp [EuclideanSpace.single]
      rw [inner_smul_right, inner_smul_right, hv'2 i hi, hinner_e]
      ring
    have hu_eq : (⟨v' - x, hu'_mem⟩ : V) = u := hΦ_inj (hΦ_eq.trans hu.symm)
    have hv_eq : v' - x = u.1 := congrArg Subtype.val hu_eq
    exact eq_add_of_sub_eq' hv_eq

/-- Existence and uniqueness of the restricted Newton candidate when `f` is `C²` and
`s`-restricted strongly convex (`IsRestrictedStronglyConvex s σ f`) at `x ∈ C_s`. -/
theorem existsUnique_isRestrictedNewtonCandidate {ι : Type*} [Fintype ι]
    {s : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf2 : ContDiff ℝ 2 f) (hrsc : IsRestrictedStronglyConvex s σ f)
    (hx : x ∈ sparseSet ι s) :
    ∃! v : EuclideanSpace ℝ ι, IsRestrictedNewtonCandidate f x v := by
  refine existsUnique_isRestrictedNewtonCandidate_of_posDef f x fun u hu hu0 ↦ ?_
  have hu_supp : activeSupport u ⊆ activeSupport x := fun i hi ↦ by
    by_contra hi_not
    exact (mem_activeSupport_iff.mp hi) (hu i (notMem_activeSupport_iff.mp hi_not))
  have hu_l0 : EuclideanSpace.l0Norm u ≤ s := by
    rw [← card_activeSupport_eq_l0Norm]
    exact (Finset.card_le_card hu_supp).trans
      (by rw [card_activeSupport_eq_l0Norm]; exact mem_sparseSet_iff.mp hx)
  have hgrad_diff : Differentiable ℝ (gradient f) := by
    have hfderiv_diff : Differentiable ℝ (fderiv ℝ f) :=
      (hf2.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).differentiable one_ne_zero
    have hgrad_eq : gradient f =
        fun z ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm (fderiv ℝ f z) :=
      rfl
    rw [hgrad_eq]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv.toContinuousLinearMap.differentiable).comp
      hfderiv_diff
  let g : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • u), u⟫_ℝ
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hgrad_line : HasDerivAt (fun t : ℝ ↦ gradient f (x + t • u))
      (fderiv ℝ (gradient f) x u) 0 := by
    convert (hgrad_diff (x + (0 : ℝ) • u)).hasFDerivAt.comp_hasDerivAt 0 hγ using 2 <;> simp
  have hg_deriv : HasDerivAt g (⟪fderiv ℝ (gradient f) x u, u⟫_ℝ) 0 := by
    have h1 := hgrad_line.inner ℝ (hasDerivAt_const (0 : ℝ) u)
    simpa [g] using h1
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) (𝓝[>] (0 : ℝ))
      (𝓝 ⟪fderiv ℝ (gradient f) x u, u⟫_ℝ) := by
    rw [show (fun t : ℝ ↦ t⁻¹ * (g t - g 0)) = slope g 0 from by
      ext t; simp [slope_def_field, div_eq_inv_mul]]
    exact (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt ht)
  have hsmul_l0 : ∀ t : ℝ, EuclideanSpace.l0Norm (t • u) ≤ s := fun t ↦ by
    rw [← card_activeSupport_eq_l0Norm]
    have hsub : activeSupport (t • u) ⊆ activeSupport u := fun i hi ↦ by
      by_contra hnot
      exact (mem_activeSupport_iff.mp hi)
        (by simp [mem_zeroSupport_iff.mp (notMem_activeSupport_iff.mp hnot)])
    exact (Finset.card_le_card hsub).trans
      (by rw [card_activeSupport_eq_l0Norm]; exact hu_l0)
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), σ * ‖u‖ ^ 2 ≤ t⁻¹ * (g t - g 0) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Set.mem_Ioi] at ht
    have hl0_tu : EuclideanSpace.l0Norm (x - (x + t • u)) ≤ s := by
      rw [sub_add_cancel_left, EuclideanSpace.l0Norm_neg]
      exact hsmul_l0 t
    have h1 := hrsc.2 x (x + t • u) hl0_tu
    have hl0_ut : EuclideanSpace.l0Norm ((x + t • u) - x) ≤ s := by
      rw [add_sub_cancel_left]
      exact hsmul_l0 t
    have h2 := hrsc.2 (x + t • u) x hl0_ut
    have hnorm_tu : ‖x - (x + t • u)‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by
      rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_ut : ‖(x + t • u) - x‖ ^ 2 = t ^ 2 * ‖u‖ ^ 2 := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hin1 : ⟪gradient f x, (x + t • u) - x⟫_ℝ = t * g 0 := by
      rw [add_sub_cancel_left, inner_smul_right]
      simp [g]
    have hin2 : ⟪gradient f (x + t • u), x - (x + t • u)⟫_ℝ = -t * g t := by
      rw [sub_add_cancel_left, inner_neg_right, inner_smul_right]
      simp [g]
    rw [hnorm_tu, hin1] at h1
    rw [hnorm_ut, hin2] at h2
    have hmul : t ^ 2 * (σ * ‖u‖ ^ 2) ≤ t ^ 2 * (t⁻¹ * (g t - g 0)) := by
      have hsub : σ * t ^ 2 * ‖u‖ ^ 2 ≤ t * (g t - g 0) := by linarith
      have hrhs : t ^ 2 * (t⁻¹ * (g t - g 0)) = t * (g t - g 0) := by
        rw [sq, mul_assoc, mul_inv_cancel_left₀ ht.ne']
      linarith
    exact le_of_mul_le_mul_left hmul (sq_pos_of_pos ht)
  have hle_deriv : σ * ‖u‖ ^ 2 ≤ ⟪fderiv ℝ (gradient f) x u, u⟫_ℝ :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend hbound
  have hpos_lhs : 0 < σ * ‖u‖ ^ 2 := mul_pos hrsc.pos (sq_pos_of_pos (norm_pos_iff.mpr hu0))
  exact hpos_lhs.trans_le hle_deriv

/-- Restricted Newton candidate `v` solving the active-support Newton system at `x` when one
exists, and defaulting to `x` otherwise. -/
noncomputable def restrictedNewtonCand {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := by
  classical
  exact if h : ∃ v, IsRestrictedNewtonCandidate f x v then Classical.choose h else x

lemma restrictedNewtonCand_mem_sparseSet {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) {x : EuclideanSpace ℝ ι} {s : ℕ}
    (hx : x ∈ sparseSet ι s) :
    restrictedNewtonCand f x ∈ sparseSet ι s := by
  classical
  unfold restrictedNewtonCand
  split_ifs with h
  · exact (Classical.choose_spec h).mem_sparseSet hx
  · exact hx

lemma restrictedNewtonCand_eq_of_unique {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x v : EuclideanSpace ℝ ι}
    (huniq : ∃! w, IsRestrictedNewtonCandidate f x w)
    (hv : IsRestrictedNewtonCandidate f x v) :
    restrictedNewtonCand f x = v := by
  classical
  unfold restrictedNewtonCand
  have hex : ∃ w, IsRestrictedNewtonCandidate f x w := ⟨v, hv⟩
  rw [dite_eq_left]
  · exact huniq.unique (Classical.choose_spec hex) hv
  · exact hex

/-- Restricted Newton step on `I₁(x)` with quadratic descent acceptance test
`f(v) ≤ f(x) - β ‖v - x‖²`. -/
noncomputable def newtonStep {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (β : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let v := restrictedNewtonCand f x
  if f v ≤ f x - β * ‖v - x‖ ^ 2 then v else x

theorem newtonStep_def {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (β : ℝ) (x : EuclideanSpace ℝ ι) :
    newtonStep f β x =
      let v := restrictedNewtonCand f x
      if f v ≤ f x - β * ‖v - x‖ ^ 2 then v else x :=
  rfl

/-- Sparsity feasibility of `newtonStep`: if `x ∈ sparseSet ι s`, then
`newtonStep f β x ∈ sparseSet ι s`. -/
theorem newtonStep_mem_sparseSet {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (β : ℝ) {x : EuclideanSpace ℝ ι} {s : ℕ}
    (hx : x ∈ sparseSet ι s) :
    newtonStep f β x ∈ sparseSet ι s := by
  rw [newtonStep_def]
  dsimp only
  split_ifs
  · exact restrictedNewtonCand_mem_sparseSet f hx
  · exact hx

/-- Descent guarantee for `newtonStep`:
`f(newtonStep f β x) ≤ f(x) - β ‖newtonStep f β x - x‖²`. -/
theorem newtonStep_descent {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (β : ℝ) (x : EuclideanSpace ℝ ι) :
    f (newtonStep f β x) ≤ f x - β * ‖newtonStep f β x - x‖ ^ 2 := by
  rw [newtonStep_def]
  dsimp only
  split_ifs with h
  · exact h
  · simp

/-- Fixed-point property of `newtonStep`: if `s ≥ 1`, `f` is `C²` and `s`-restricted strongly
convex, and `x` is `D`-stationary (`IsDStationary f d s x`), then `newtonStep f β x = x`. -/
theorem newtonStep_eq_self_of_isDStationary {ι : Type*} [Fintype ι]
    {d : ι → ℝ} {s : ℕ} {σ : ℝ} {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hs : 0 < s) (hd : ∀ i : ι, 0 < d i) (hf2 : ContDiff ℝ 2 f)
    (hrsc : IsRestrictedStronglyConvex s σ f) (hx : IsDStationary f d s x) (β : ℝ) :
    newtonStep f β x = x := by
  classical
  have huniq := existsUnique_isRestrictedNewtonCandidate hf2 hrsc hx.mem_sparseSet
  have hself : IsRestrictedNewtonCandidate f x x := by
    rw [isRestrictedNewtonCandidate_iff]
    refine ⟨fun i hi ↦ mem_zeroSupport_iff.mp hi, fun i hi ↦ ?_⟩
    have hgi : gradient f x i = 0 :=
      ((isDStationary_iff_gradient hs hd hx.mem_sparseSet).mp hx).1 i hi
    simp [hgi]
  have hcand : restrictedNewtonCand f x = x := restrictedNewtonCand_eq_of_unique huniq hself
  rw [newtonStep_def]
  dsimp only
  rw [hcand]
  split_ifs <;> rfl

/-! #### Monotone FISTA (MFISTA) -/

/-- State sequence `(x_k, y_k, t_k)` of Monotone FISTA (MFISTA) on `C_s`. -/
noncomputable def mfistaState {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    ℕ → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι × ℝ
  | 0 => (x₀, x₀, 1)
  | k + 1 =>
    let st := mfistaState f αSeq dSeq s x₀ k
    let xk := st.1
    let yk := st.2.1
    let tk := st.2.2
    let zk := iwhtStep f (fun i ↦ αSeq k * dSeq k i) s yk
    let xk1 := if f zk ≤ f xk then zk else xk
    if activeSupport zk = activeSupport xk then
      let tk1 := (1 + Real.sqrt (1 + 4 * tk ^ 2)) / 2
      let yk1 := xk1 + (tk / tk1) • (zk - xk1) + ((tk - 1) / tk1) • (xk1 - xk)
      (xk1, yk1, tk1)
    else
      (xk1, xk1, 1)

/-- Primary iterate `x_k` of MFISTA. -/
noncomputable def mfistaX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  (mfistaState f αSeq dSeq s x₀ k).1

/-- Extrapolated iterate `y_k` of MFISTA. -/
noncomputable def mfistaY {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  (mfistaState f αSeq dSeq s x₀ k).2.1

/-- Momentum parameter `t_k` of MFISTA. -/
noncomputable def mfistaT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  (mfistaState f αSeq dSeq s x₀ k).2.2

/-- Auxiliary IWHT step `z_k` of MFISTA. -/
noncomputable def mfistaZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  iwhtStep f (fun i ↦ αSeq k * dSeq k i) s (mfistaY f αSeq dSeq s x₀ k)

@[simp]
theorem mfistaX_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    mfistaX f αSeq dSeq s x₀ 0 = x₀ :=
  rfl

@[simp]
theorem mfistaY_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    mfistaY f αSeq dSeq s x₀ 0 = x₀ :=
  rfl

@[simp]
theorem mfistaT_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    mfistaT f αSeq dSeq s x₀ 0 = 1 :=
  rfl

private lemma mfistaX_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mfistaX f αSeq dSeq s x₀ (k + 1) =
      let zk := mfistaZ f αSeq dSeq s x₀ k
      let xk := mfistaX f αSeq dSeq s x₀ k
      if f zk ≤ f xk then zk else xk := by
  dsimp only [mfistaX, mfistaY, mfistaZ, mfistaState]
  split_ifs <;> rfl

/-- Sparsity feasibility of MFISTA: if `x₀ ∈ C_s`, `0 < α_k`, and `0 < d_k`, then
`mfistaX f αSeq dSeq s x₀ k ∈ sparseSet ι s` for every `k : ℕ`. -/
theorem mfistaX_mem_sparseSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ sparseSet ι s)
    (hα : ∀ k : ℕ, 0 < αSeq k) (hd : ∀ (k : ℕ) (i : ι), 0 < dSeq k i) :
    ∀ k : ℕ, mfistaX f αSeq dSeq s x₀ k ∈ sparseSet ι s := fun k ↦ by
  induction k with
  | zero => simpa using hx₀
  | succ k ih =>
    rw [mfistaX_succ]
    dsimp only
    split_ifs
    · exact (isIwhtStep_iwhtStep f (fun i ↦ αSeq k * dSeq k i) s
        (mfistaY f αSeq dSeq s x₀ k)).mem_sparseSet (fun i ↦ mul_pos (hα k) (hd k i))
    · exact ih

/-- Monotone descent of MFISTA: `f(x_{k+1}) ≤ f(x_k)` for every `k : ℕ`. -/
theorem mfistaX_antitone {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    ∀ k : ℕ, f (mfistaX f αSeq dSeq s x₀ (k + 1)) ≤ f (mfistaX f αSeq dSeq s x₀ k) := fun k ↦ by
  rw [mfistaX_succ]
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

/-- `Antitone` formulation of MFISTA objective monotonicity. -/
theorem antitone_mfistaX {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    Antitone (f ∘ mfistaX f αSeq dSeq s x₀) :=
  antitone_nat_of_succ_le (mfistaX_antitone f αSeq dSeq s x₀)

private lemma mfistaT_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mfistaT f αSeq dSeq s x₀ (k + 1) =
      if activeSupport (mfistaZ f αSeq dSeq s x₀ k) = activeSupport (mfistaX f αSeq dSeq s x₀ k)
      then (1 + Real.sqrt (1 + 4 * mfistaT f αSeq dSeq s x₀ k ^ 2)) / 2
      else 1 := by
  dsimp only [mfistaT, mfistaZ, mfistaX, mfistaY, mfistaState]
  by_cases h :
      activeSupport
          (iwhtStep f (fun i ↦ αSeq k * dSeq k i) s (mfistaState f αSeq dSeq s x₀ k).2.1) =
        activeSupport (mfistaState f αSeq dSeq s x₀ k).1
  · simp [h]
  · simp [h]

/-- Momentum lower bound for MFISTA: `1 ≤ mfistaT f αSeq dSeq s x₀ k` for all `k`. -/
theorem one_le_mfistaT {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    ∀ k : ℕ, 1 ≤ mfistaT f αSeq dSeq s x₀ k := fun k ↦ by
  induction k with
  | zero => simp
  | succ k _ =>
    rw [mfistaT_succ]
    split_ifs
    · set tk : ℝ := mfistaT f αSeq dSeq s x₀ k
      have h1 : (1 : ℝ) ≤ Real.sqrt (1 + 4 * tk ^ 2) := by
        simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg tk] : (1 : ℝ) ≤ 1 + 4 * tk ^ 2)
      linarith
    · exact le_rfl

/-- Momentum recurrence identity for MFISTA:
`t_{k+1}² - t_{k+1} = t_k²` when `I₁(z_k) = I₁(x_k)`, and `0` when restarted
(`I₁(z_k) ≠ I₁(x_k)`). -/
theorem mfistaT_sq_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (αSeq : ℕ → ℝ) (dSeq : ℕ → ι → ℝ) (s : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    mfistaT f αSeq dSeq s x₀ (k + 1) ^ 2 - mfistaT f αSeq dSeq s x₀ (k + 1) =
      if activeSupport (mfistaZ f αSeq dSeq s x₀ k) = activeSupport (mfistaX f αSeq dSeq s x₀ k)
      then mfistaT f αSeq dSeq s x₀ k ^ 2 else 0 := by
  rw [mfistaT_succ]
  split_ifs
  · set tk : ℝ := mfistaT f αSeq dSeq s x₀ k
    have hsq : Real.sqrt (1 + 4 * tk ^ 2) ^ 2 = 1 + 4 * tk ^ 2 := Real.sq_sqrt (by positivity)
    calc ((1 + Real.sqrt (1 + 4 * tk ^ 2)) / 2) ^ 2 - (1 + Real.sqrt (1 + 4 * tk ^ 2)) / 2
        = (Real.sqrt (1 + 4 * tk ^ 2) ^ 2 - 1) / 4 := by ring
      _ = tk ^ 2 := by rw [hsq]; ring
  · ring

end Algorithms

/-! ### 2. Intended-Domain Non-Vacuity Witness on `Fin 3` -/

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness (`Fin 3`, `s = 2`)**: the anisotropic quadratic
`f(x) = (1 / 2) * (x₀² + 2 x₁² + 3 x₂²)` with `h = ![1, 2, 3]`, `d = ![2, 4, 6]`, `σ = 1 / 2`,
and `x₀ = !₂[1, 2, 0] ∈ sparseSet (Fin 3) 2` simultaneously satisfies global convexity, `C²`
smoothness, `h`-diagonal smoothness, `0 < d`, `h < d`, diagonal `2`-RSC with parameter `1 / 2`,
Euclidean `2`-RSC, unique restricted Newton system solvability at `x₀`, MFISTA sparsity
feasibility, and geometric IWHT convergence. -/
theorem fin3_joint_sparse_optimization_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (h d : Fin 3 → ℝ) (σ : ℝ)
      (x₀ : EuclideanSpace ℝ (Fin 3)),
      ConvexOn ℝ Set.univ f ∧
      ContDiff ℝ 2 f ∧
      IsDiagSmooth h f ∧
      (∀ i : Fin 3, 0 < d i) ∧
      (∀ i : Fin 3, h i < d i) ∧
      IsDiagRestrictedStronglyConvex 2 σ d f ∧
      IsRestrictedStronglyConvex 2 (σ * Finset.univ.inf' Finset.univ_nonempty d) f ∧
      x₀ ∈ sparseSet (Fin 3) 2 ∧
      (∃! v : EuclideanSpace ℝ (Fin 3), IsRestrictedNewtonCandidate f x₀ v) ∧
      (∀ k : ℕ, mfistaX f (fun _ ↦ 1) (fun _ ↦ d) 2 x₀ k ∈ sparseSet (Fin 3) 2) ∧
      (∃ (xbar : EuclideanSpace ℝ (Fin 3)) (K : ℕ),
        IsDStationary f d 2 xbar ∧
        Tendsto (iwhtSeq f d 2 x₀) atTop (𝓝 xbar) ∧
        0 ≤ 1 - σ ∧
        1 - σ < 1 ∧
        (∀ k : ℕ, K ≤ k → f (iwhtSeq f d 2 x₀ (k + 1)) - f xbar ≤
          (1 - σ) * (f (iwhtSeq f d 2 x₀ k) - f xbar))) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun z ↦ (1 / 2 : ℝ) * (z 0 ^ 2 + 2 * z 1 ^ 2 + 3 * z 2 ^ 2)
  let h : Fin 3 → ℝ := ![1, 2, 3]
  let d : Fin 3 → ℝ := ![2, 4, 6]
  let σ : ℝ := 1 / 2
  let x₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 2, 0]
  have hd : ∀ i : Fin 3, 0 < d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hh : ∀ i : Fin 3, 0 ≤ h i := fun i ↦ by fin_cases i <;> norm_num [h]
  have hhd : ∀ i : Fin 3, h i < d i := fun i ↦ by fin_cases i <;> norm_num [h, d]
  have hf2 : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 fun z : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * ((coordCLM'' 0 z) ^ 2 + 2 * (coordCLM'' 1 z) ^ 2 + 3 * (coordCLM'' 2 z) ^ 2)
    fun_prop
  let gMap : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun z ↦ WithLp.toLp 2 ![z 0, 2 * z 1, 3 * z 2]
  have hf_grad_at : ∀ z : EuclideanSpace ℝ (Fin 3), HasGradientAt f (gMap z) z := by
    intro z
    rw [hasGradientAt_iff_hasFDerivAt_innerSL]
    have h0 := (hasDerivAt_pow 2 (z 0)).hasFDerivAt.comp z (coordCLM'' 0).hasFDerivAt
    have h1 := (hasDerivAt_pow 2 (z 1)).hasFDerivAt.comp z (coordCLM'' 1).hasFDerivAt
    have h2 := (hasDerivAt_pow 2 (z 2)).hasFDerivAt.comp z (coordCLM'' 2).hasFDerivAt
    have hsum :=
      ((h0.add (h1.const_smul (2 : ℝ))).add (h2.const_smul (3 : ℝ))).const_smul (1 / 2 : ℝ)
    refine hsum.congr_fderiv ?_
    ext v
    simp [PiLp.inner_apply, Fin.sum_univ_three, gMap]
    ring
  have hf_grad : ∀ z : EuclideanSpace ℝ (Fin 3), gradient f z = gMap z :=
    fun z ↦ (hf_grad_at z).gradient
  have hquad_id : ∀ u v : EuclideanSpace ℝ (Fin 3),
      f v = f u + ⟪gMap u, v - u⟫_ℝ + (1 / 2 : ℝ) * diagQuad h (v - u) := by
    intro u v
    simp only [f, gMap, PiLp.inner_apply, diagQuad_def, Fin.sum_univ_three, PiLp.sub_apply, h]
    norm_num
    ring
  have hf_conv : ConvexOn ℝ Set.univ f := by
    rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ fun z _ ↦ hf_grad_at z]
    intro u _ v _
    have hnn : 0 ≤ (1 / 2 : ℝ) * diagQuad h (v - u) :=
      mul_nonneg (by norm_num) (diagQuad_nonneg hh (v - u))
    linarith [hquad_id u v]
  have hf_smooth : IsDiagSmooth h f :=
    ⟨hf2.of_le (by norm_num), fun u v ↦ by rw [hf_grad u, hquad_id u v]⟩
  have hrsc : IsDiagRestrictedStronglyConvex 2 σ d f := by
    refine ⟨by norm_num [σ], fun u v _ ↦ ?_⟩
    have hd_eq : (σ / 2) * diagQuad d (u - v) = (1 / 2 : ℝ) * diagQuad h (v - u) := by
      simp only [σ, diagQuad_def, Fin.sum_univ_three, PiLp.sub_apply, d, h]
      norm_num
      ring
    rw [hf_grad u, hd_eq, hquad_id u v]
  have hrsc_eucl := isRestrictedStronglyConvex_of_isDiagRestrictedStronglyConvex hd hrsc
  have hx₀ : x₀ ∈ sparseSet (Fin 3) 2 := by
    rw [mem_sparseSet_iff, ← card_activeSupport_eq_l0Norm]
    have hsub : activeSupport x₀ ⊆ ({0, 1} : Finset (Fin 3)) := fun i hi ↦ by
      fin_cases i
      · simp
      · simp
      · exfalso
        exact (mem_activeSupport_iff.mp hi) (by simp [x₀])
    exact (Finset.card_le_card hsub).trans (by decide)
  refine ⟨f, h, d, σ, x₀, hf_conv, hf2, hf_smooth, hd, hhd, hrsc, hrsc_eucl, hx₀,
    existsUnique_isRestrictedNewtonCandidate hf2 hrsc_eucl hx₀,
    mfistaX_mem_sparseSet f (fun _ ↦ 1) (fun _ ↦ d) 2 hx₀ (fun _ ↦ by norm_num) (fun _ ↦ hd),
    ?_⟩
  obtain ⟨xbar, K, hxbar_stat, hx_lim, h1mσ_nn, h1mσ_lt, hlin⟩ :=
    iwht_linear_convergence (by norm_num : 0 < 2) hf_smooth hd hhd hrsc
      (isIwhtSeq_iwhtSeq f d 2 hx₀)
  exact ⟨xbar, K, hxbar_stat, hx_lim, h1mσ_nn, h1mσ_lt, fun k hk ↦ (hlin k hk).2.1⟩

end NonVacuityWitness

end Papers.arxiv_2409_12343
