module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Gao, Dun Zhou, "Dynamics of a
   class of time-period strongly 2-cooperative system: Integer-valued Lyapunov function and
   embedding property of limit sets", arXiv:2401.08137, https://arxiv.org/abs/2401.08137, DOI:
   https://doi.org/10.1016/j.jde.2025.01.004. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08137.CyclicVectorFields
public import Papers.arxiv_2401_08137.GaugeTransform
public import Papers.arxiv_2401_08137.NonautPeriodicFlow

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Dissipative Condition, Box Invariance, and Finite-Time Entry

This module formalizes the dissipative hypothesis **(H)** for time-periodic cyclic feedback
systems, its invariance under the diagonal sign-gauge transformation, global forward existence,
`L^∞`-box trapping, compactness of the forward-orbit closure, and finite-time entry into the
canonical absorbing cube `Metric.closedBall (0 : Fin n → ℝ) C = {x | ∀ i, |x i| ≤ C}` under
standard Lean axioms:

1. **Canonical `L^∞` box and gauge `L^∞`-isometry**:
   `mem_closedBall_zero_iff_abs_le`, `gaugeLinearEquiv_norm_eq`,
   `gaugeLinearEquiv_mem_closedBall_zero`, and `gaugeLinearEquiv_image_closedBall_zero`.
2. **Dissipative condition `(H)`**:
   `IsDissipativeCyclic`, `IsDissipativeCyclic.apply_all_time`, and gauge equivalence
   `isDissipativeCyclic_gaugeTransformField_iff`.
3. **Uniform negativity margin, box trapping, and finite-time entry**:
   `exists_neg_margin_of_isDissipativeCyclic`, `forward_sol_eq_on_Icc`, `forward_sol_eq_on_Ici`,
   `exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic`, its `Set.univ` specialization
   `exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic_univ`, and concrete positive
   and negative witnesses on `Fin 3 → ℝ`.

## Source correspondence

Corresponds to `main.tex` Section 5.2 (L1434–1444, adapting `[WZ, Lemma 4.3]`).
See `README.md#formalization-notes` and `Counterexamples.lean` for the balanced-box domain
containment hypothesis `closedBall 0 (max ‖x₀‖ C) ⊆ Ω` and the `Ω = Set.univ` specialization.
-/

public section

namespace Papers.arxiv_2401_08137

open Filter Function Metric Set Topology
open scoped NNReal

/-! ### Canonical `L^∞` cube characterization and diagonal sign-gauge `L^∞`-isometry -/

section BoxAndGauge

/-- For `0 ≤ C`, the closed `L^∞` ball `Metric.closedBall (0 : Fin n → ℝ) C` coincides with the
coordinate cube `{x | ∀ i, |x i| ≤ C}`. -/
theorem mem_closedBall_zero_iff_abs_le {n : ℕ} {C : ℝ} (hC : 0 ≤ C) (x : Fin n → ℝ) :
    x ∈ Metric.closedBall (0 : Fin n → ℝ) C ↔ ∀ i : Fin n, |x i| ≤ C := by
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hC]
  simp_rw [Real.norm_eq_abs]

private lemma exists_abs_eq_norm {n : ℕ} [NeZero n] (x : Fin n → ℝ) :
    ∃ i : Fin n, |x i| = ‖x‖ := by
  obtain ⟨i, _, hi⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin n ↦ |x j|) Finset.univ_nonempty
  refine ⟨i, le_antisymm ?_ ?_⟩
  · rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm x i
  · rw [pi_norm_le_iff_of_nonneg (abs_nonneg (x i))]
    intro j
    rw [Real.norm_eq_abs]
    exact hi j (Finset.mem_univ j)

/-- Every cumulative sign-gauge weight has unit absolute value. -/
theorem abs_gaugeWeight {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (i : Fin n) :
    |gaugeWeight δ i| = 1 := by
  rcases gaugeWeight_eq_one_or_neg_one hδ i with h | h <;> simp [h]

/-- Coordinatewise absolute values are preserved by `gaugeLinearEquiv`. -/
@[grind =]
theorem abs_gaugeLinearEquiv_apply {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (x : Fin n → ℝ) (i : Fin n) :
    |gaugeLinearEquiv δ hδ x i| = |x i| := by
  rw [gaugeLinearEquiv_apply, abs_mul, abs_gaugeWeight hδ, one_mul]

/-- The diagonal sign-gauge equivalence `gaugeLinearEquiv` is an `L^∞` norm isometry. -/
@[simp, grind =]
theorem gaugeLinearEquiv_norm_eq {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (x : Fin n → ℝ) :
    ‖gaugeLinearEquiv δ hδ x‖ = ‖x‖ := by
  have hle : ∀ z : Fin n → ℝ, ‖gaugeLinearEquiv δ hδ z‖ ≤ ‖z‖ := fun z ↦ by
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg z)]
    intro i
    rw [Real.norm_eq_abs, abs_gaugeLinearEquiv_apply, ← Real.norm_eq_abs]
    exact norm_le_pi_norm z i
  exact le_antisymm (hle x) (by simpa using hle (gaugeLinearEquiv δ hδ x))

/-- Membership in a closed ball centered at `0` is preserved by `gaugeLinearEquiv`. -/
@[grind =]
theorem gaugeLinearEquiv_mem_closedBall_zero {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (x : Fin n → ℝ) (r : ℝ) :
    gaugeLinearEquiv δ hδ x ∈ Metric.closedBall (0 : Fin n → ℝ) r ↔
      x ∈ Metric.closedBall (0 : Fin n → ℝ) r := by
  simp [Metric.mem_closedBall, dist_zero_right]

/-- `gaugeLinearEquiv` maps any closed ball centered at `0` onto itself. -/
@[simp]
theorem gaugeLinearEquiv_image_closedBall_zero {n : ℕ} (δ : Fin n → ℝ)
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) (r : ℝ) :
    gaugeLinearEquiv δ hδ '' Metric.closedBall (0 : Fin n → ℝ) r =
      Metric.closedBall (0 : Fin n → ℝ) r := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (gaugeLinearEquiv_mem_closedBall_zero δ hδ x r).mpr hx
  · intro hy
    exact ⟨gaugeLinearEquiv δ hδ y,
      (gaugeLinearEquiv_mem_closedBall_zero δ hδ y r).mpr hy,
      gaugeLinearEquiv_self_apply δ hδ y⟩

/-- If `Metric.closedBall 0 (max ‖x₀‖ C) ⊆ Ω`, then the corresponding closed ball around the
gauge-transformed initial state is contained in `gaugeLinearEquiv δ hδ '' Ω`. -/
theorem closedBall_max_norm_subset_gaugeImage {n : ℕ} {Ω : Set (Fin n → ℝ)} {C : ℝ}
    {δ : Fin n → ℝ} (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1) {x₀ : Fin n → ℝ}
    (hbox : Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C) ⊆ Ω) :
    Metric.closedBall (0 : Fin n → ℝ) (max ‖gaugeLinearEquiv δ hδ x₀‖ C) ⊆
      gaugeLinearEquiv δ hδ '' Ω := by
  rw [gaugeLinearEquiv_norm_eq, ← gaugeLinearEquiv_image_closedBall_zero δ hδ (max ‖x₀‖ C)]
  exact Set.image_mono hbox

end BoxAndGauge

/-! ### Dissipative cyclic hypothesis, time-periodic extension, and gauge invariance -/

section DissipativeCondition

/-- Dissipative condition for a nonautonomous cyclic vector field `f` on `Ω`: `0 < C` and for all
`t ∈ [0, T]`, `x ∈ Ω`, and `i : Fin n`, whenever `|x i| ≥ C` and `|x (cyclicPrev i)| ≤ |x i|`,
`|x (cyclicNext i)| ≤ |x i|`, the radial product `f t x i * x i` is strictly negative. -/
def IsDissipativeCyclic {n : ℕ} [NeZero n] (Ω : Set (Fin n → ℝ)) (C T : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  0 < C ∧
  ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ∀ i : Fin n,
    C ≤ |x i| → |x (ODE.cyclicPrev i)| ≤ |x i| → |x (ODE.cyclicNext i)| ≤ |x i| →
      f t x i * x i < 0

/-- Defining equality for `IsDissipativeCyclic`. -/
theorem isDissipativeCyclic_def {n : ℕ} [NeZero n] (Ω : Set (Fin n → ℝ)) (C T : ℝ)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) :
    IsDissipativeCyclic Ω C T f =
      (0 < C ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ∀ i : Fin n,
        C ≤ |x i| → |x (ODE.cyclicPrev i)| ≤ |x i| → |x (ODE.cyclicNext i)| ≤ |x i| →
          f t x i * x i < 0) := (rfl)

/-- Unfolding characterization of `IsDissipativeCyclic`. -/
@[simp, grind =]
theorem isDissipativeCyclic_iff {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {C T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} :
    IsDissipativeCyclic Ω C T f ↔
      0 < C ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x ∈ Ω, ∀ i : Fin n,
        C ≤ |x i| → |x (ODE.cyclicPrev i)| ≤ |x i| → |x (ODE.cyclicNext i)| ≤ |x i| →
          f t x i * x i < 0 := Iff.rfl

/-- Positivity `0 < C` of the dissipative threshold. -/
theorem IsDissipativeCyclic.pos {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {C T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hdiss : IsDissipativeCyclic Ω C T f) :
    0 < C := hdiss.1

/-- For a `T`-periodic vector field (`0 < T`), `IsDissipativeCyclic` extends from `t ∈ [0, T]`
to all `t : ℝ`. -/
theorem IsDissipativeCyclic.apply_all_time {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)} {C T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hdiss : IsDissipativeCyclic Ω C T f)
    (hT : 0 < T) (hf_per : ∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x)
    (t : ℝ) {x : Fin n → ℝ} (hx : x ∈ Ω) (i : Fin n)
    (hC : C ≤ |x i|) (hprev : |x (ODE.cyclicPrev i)| ≤ |x i|)
    (hnext : |x (ODE.cyclicNext i)| ≤ |x i|) :
    f t x i * x i < 0 := by
  let k : ℤ := ⌊t / T⌋
  let τ : ℝ := t - (k : ℝ) * T
  have hfl := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hlt := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  have hper : f t x = f τ x := by
    simpa only [τ, sub_add_cancel] using
      Function.Periodic.int_mul (f := fun s ↦ f s x) (fun s ↦ hf_per s x hx) k τ
  rw [hper]
  exact hdiss.2 τ ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩ x hx i hC hprev hnext

/-- Coordinatewise product `gaugeTransformField δ f t y i * y i` equals the untransformed product
evaluated at `gaugeLinearEquiv δ hδ y`. -/
theorem gaugeTransformField_mul_coord {n : ℕ} {δ : Fin n → ℝ}
    (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    (f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)) (t : ℝ) (y : Fin n → ℝ) (i : Fin n) :
    gaugeTransformField δ f t y i * y i =
      f t (gaugeLinearEquiv δ hδ y) i * (gaugeLinearEquiv δ hδ y i) := by
  have harg : (fun j ↦ gaugeWeight δ j * y j) = gaugeLinearEquiv δ hδ y := by
    ext j
    exact (gaugeLinearEquiv_apply δ hδ y j).symm
  rw [gaugeTransformField_def, harg, gaugeLinearEquiv_apply]
  ring

/-- `IsDissipativeCyclic` is preserved under the diagonal sign-gauge transformation. -/
@[grind =]
theorem isDissipativeCyclic_gaugeTransformField_iff {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)}
    {C T : ℝ} {δ : Fin n → ℝ} (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} :
    IsDissipativeCyclic (gaugeLinearEquiv δ hδ '' Ω) C T (gaugeTransformField δ f) ↔
      IsDissipativeCyclic Ω C T f := by
  let G := gaugeLinearEquiv δ hδ
  constructor
  · rintro ⟨hC, hd⟩
    refine ⟨hC, fun t ht x hx i hCi hprev hnext ↦ ?_⟩
    have hy : G x ∈ G '' Ω := ⟨x, hx, rfl⟩
    have hprod := hd t ht (G x) hy i
      (by simpa only [G, abs_gaugeLinearEquiv_apply] using hCi)
      (by simpa only [G, abs_gaugeLinearEquiv_apply] using hprev)
      (by simpa only [G, abs_gaugeLinearEquiv_apply] using hnext)
    rwa [gaugeTransformField_mul_coord hδ, gaugeLinearEquiv_self_apply] at hprod
  · rintro ⟨hC, hd⟩
    refine ⟨hC, fun t ht y hy i hCi hprev hnext ↦ ?_⟩
    rcases hy with ⟨x, hx, rfl⟩
    rw [gaugeTransformField_mul_coord hδ, gaugeLinearEquiv_self_apply]
    exact hd t ht x hx i
      (by simpa only [G, abs_gaugeLinearEquiv_apply] using hCi)
      (by simpa only [G, abs_gaugeLinearEquiv_apply] using hprev)
      (by simpa only [G, abs_gaugeLinearEquiv_apply] using hnext)

/-- Forward gauge-invariance corollary for `IsDissipativeCyclic`. -/
theorem IsDissipativeCyclic.gaugeTransformField {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)}
    {C T : ℝ} {δ : Fin n → ℝ} (hδ : ∀ i : Fin n, δ i = 1 ∨ δ i = -1)
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} (hdiss : IsDissipativeCyclic Ω C T f) :
    IsDissipativeCyclic (gaugeLinearEquiv δ hδ '' Ω) C T
      (Papers.arxiv_2401_08137.gaugeTransformField δ f) :=
  (isDissipativeCyclic_gaugeTransformField_iff hδ).mpr hdiss

end DissipativeCondition

/-! ### Forward uniqueness, uniform negativity margin, box trapping, and finite-time entry -/

section TrappingAndFiniteTimeEntry

/-- Forward uniqueness on `[0, b]` inside an open domain `Ω` for a `C¹` `T`-periodic ODE. -/
theorem forward_sol_eq_on_Icc {n : ℕ} {Ω : Set (Fin n → ℝ)} {T b : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {ψ₁ ψ₂ : ℝ → Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hT : 0 < T) (hb : 0 ≤ b)
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    (hf_per : ∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x)
    (hψ₁_init : ψ₁ 0 = x₀) (hψ₁_cont : ContinuousOn ψ₁ (Set.Icc 0 b))
    (hψ₁_mem : ∀ t ∈ Set.Icc 0 b, ψ₁ t ∈ Ω)
    (hψ₁_deriv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt ψ₁ (f t (ψ₁ t)) t)
    (hψ₂_init : ψ₂ 0 = x₀) (hψ₂_cont : ContinuousOn ψ₂ (Set.Icc 0 b))
    (hψ₂_mem : ∀ t ∈ Set.Icc 0 b, ψ₂ t ∈ Ω)
    (hψ₂_deriv : ∀ t ∈ Set.Ioo 0 b, HasDerivAt ψ₂ (f t (ψ₂ t)) t) :
    ∀ t ∈ Set.Icc 0 b, ψ₁ t = ψ₂ t := by
  let K : Set (Fin n → ℝ) := (ψ₁ '' Set.Icc 0 b) ∪ (ψ₂ '' Set.Icc 0 b)
  have hK_comp : IsCompact K :=
    (isCompact_Icc.image_of_continuousOn hψ₁_cont).union
      (isCompact_Icc.image_of_continuousOn hψ₂_cont)
  have hK_ne : K.Nonempty := ⟨ψ₁ 0, Or.inl ⟨0, ⟨le_rfl, hb⟩, rfl⟩⟩
  have hK_sub : K ⊆ Ω := by
    rintro _ (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact hψ₁_mem s hs
    · exact hψ₂_mem s hs
  obtain ⟨ε, hε, _, hcthick⟩ := exists_cthickening_compact_subset_open hΩ_open hK_comp hK_sub
  obtain ⟨L, hg_lip⟩ := exists_lipschitzWith_cutoffField hΩ_open hK_comp hK_ne hε hcthick
    hT hf_per hf_c1
  have hg_cont : ∀ x, Continuous (fun t ↦ cutoffField Ω K ε f t x) :=
    continuous_cutoffField_time ε hf_c1.continuousOn
  have h1 : ∀ t ∈ Set.Icc 0 b, ψ₁ t = nonautFlow (cutoffField Ω K ε f) 0 t x₀ :=
    nonautFlow_eq_of_hasDerivAt hg_cont hg_lip ⟨le_rfl, hb⟩ hψ₁_cont hψ₁_init fun s hs ↦ by
      rw [cutoffField_eq_of_mem hε hcthick f s (Or.inl ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩)]
      exact hψ₁_deriv s hs
  have h2 : ∀ t ∈ Set.Icc 0 b, ψ₂ t = nonautFlow (cutoffField Ω K ε f) 0 t x₀ :=
    nonautFlow_eq_of_hasDerivAt hg_cont hg_lip ⟨le_rfl, hb⟩ hψ₂_cont hψ₂_init fun s hs ↦ by
      rw [cutoffField_eq_of_mem hε hcthick f s (Or.inr ⟨s, Set.Ioo_subset_Icc_self hs, rfl⟩)]
      exact hψ₂_deriv s hs
  exact fun t ht ↦ (h1 t ht).trans (h2 t ht).symm

/-- Forward uniqueness on `[0, ∞)` inside an open domain `Ω` for a `C¹` `T`-periodic ODE. -/
theorem forward_sol_eq_on_Ici {n : ℕ} {Ω : Set (Fin n → ℝ)} {T : ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {ψ₁ ψ₂ : ℝ → Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hT : 0 < T)
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    (hf_per : ∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x)
    (hψ₁_init : ψ₁ 0 = x₀) (hψ₁_cont : ContinuousOn ψ₁ (Set.Ici 0))
    (hψ₁_mem : ∀ t ≥ 0, ψ₁ t ∈ Ω) (hψ₁_deriv : ∀ t > 0, HasDerivAt ψ₁ (f t (ψ₁ t)) t)
    (hψ₂_init : ψ₂ 0 = x₀) (hψ₂_cont : ContinuousOn ψ₂ (Set.Ici 0))
    (hψ₂_mem : ∀ t ≥ 0, ψ₂ t ∈ Ω) (hψ₂_deriv : ∀ t > 0, HasDerivAt ψ₂ (f t (ψ₂ t)) t) :
    ∀ t ≥ 0, ψ₁ t = ψ₂ t := fun t ht ↦
  forward_sol_eq_on_Icc hΩ_open hT ht hf_c1 hf_per
    hψ₁_init (hψ₁_cont.mono Set.Icc_subset_Ici_self) (fun s hs ↦ hψ₁_mem s hs.1)
    (fun s hs ↦ hψ₁_deriv s hs.1)
    hψ₂_init (hψ₂_cont.mono Set.Icc_subset_Ici_self) (fun s hs ↦ hψ₂_mem s hs.1)
    (fun s hs ↦ hψ₂_deriv s hs.1) t ⟨ht, le_rfl⟩

/-- Uniform strict negativity margin `-μ < 0` for `f t x i * x i` across all `t : ℝ`, `i : Fin n`,
and `x ∈ Metric.closedBall 0 R` (`C ≤ R`, `closedBall 0 R ⊆ Ω`) satisfying `C ≤ |x i|` and
`|x (cyclicPrev i)| ≤ |x i|`, `|x (cyclicNext i)| ≤ |x i|`. -/
theorem exists_neg_margin_of_isDissipativeCyclic {n : ℕ} [NeZero n] {Ω : Set (Fin n → ℝ)}
    {C R T : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : 0 < T) (hf_cont : ContinuousOn (Function.uncurry f) (Set.univ ×ˢ Ω))
    (hf_per : ∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x) (hdiss : IsDissipativeCyclic Ω C T f)
    (hCR : C ≤ R) (hbox : Metric.closedBall (0 : Fin n → ℝ) R ⊆ Ω) :
    ∃ μ > 0, ∀ (t : ℝ) {x : Fin n → ℝ}, x ∈ Metric.closedBall (0 : Fin n → ℝ) R →
      ∀ i : Fin n, C ≤ |x i| → |x (ODE.cyclicPrev i)| ≤ |x i| →
        |x (ODE.cyclicNext i)| ≤ |x i| → f t x i * x i ≤ -μ := by
  have hC : 0 < C := hdiss.pos
  have hR : 0 ≤ R := hC.le.trans hCR
  have hex_i : ∀ i : Fin n, ∃ μi > 0, ∀ t ∈ Set.Icc 0 T,
      ∀ x ∈ Metric.closedBall (0 : Fin n → ℝ) R,
        C ≤ |x i| → |x (ODE.cyclicPrev i)| ≤ |x i| → |x (ODE.cyclicNext i)| ≤ |x i| →
          f t x i * x i ≤ -μi := fun i ↦ by
    let Ai : Set (Fin n → ℝ) := Metric.closedBall (0 : Fin n → ℝ) R ∩
      {x : Fin n → ℝ | C ≤ |x i| ∧ |x (ODE.cyclicPrev i)| ≤ |x i| ∧
        |x (ODE.cyclicNext i)| ≤ |x i|}
    have hAi_closed : IsClosed Ai :=
      (isClosed_closedBall (x := (0 : Fin n → ℝ)) (ε := R)).inter <|
        (isClosed_le continuous_const ((continuous_apply i).abs)).inter <|
          (isClosed_le ((continuous_apply (ODE.cyclicPrev i)).abs)
            ((continuous_apply i).abs)).inter
            (isClosed_le ((continuous_apply (ODE.cyclicNext i)).abs) ((continuous_apply i).abs))
    have hAi_comp : IsCompact Ai :=
      (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset hAi_closed inter_subset_left
    let Si : Set (ℝ × (Fin n → ℝ)) := Set.Icc 0 T ×ˢ Ai
    have hSi_comp : IsCompact Si := isCompact_Icc.prod hAi_comp
    have hSi_ne : Si.Nonempty := by
      refine ⟨(0, fun _ ↦ C), ⟨le_rfl, hT.le⟩, ?_, ?_, ?_, ?_⟩
      · rw [mem_closedBall_zero_iff_abs_le hR]
        intro _; rw [abs_of_pos hC]; exact hCR
      · rw [abs_of_pos hC]
      · rw [abs_of_pos hC]
      · rw [abs_of_pos hC]
    have hSi_sub : Si ⊆ Set.univ ×ˢ Ω :=
      Set.prod_mono (Set.subset_univ _) (inter_subset_left.trans hbox)
    let Φ : ℝ × (Fin n → ℝ) → ℝ := fun p ↦ Function.uncurry f p i * p.2 i
    have hΦ_cont : ContinuousOn Φ Si :=
      ((continuous_apply i).comp_continuousOn (hf_cont.mono hSi_sub)).mul
        (((continuous_apply i).comp continuous_snd).continuousOn)
    obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := hSi_comp.exists_isMaxOn hSi_ne hΦ_cont
    have hp₀_neg : Φ p₀ < 0 :=
      hdiss.2 p₀.1 hp₀_mem.1 p₀.2 (hbox hp₀_mem.2.1) i
        hp₀_mem.2.2.1 hp₀_mem.2.2.2.1 hp₀_mem.2.2.2.2
    refine ⟨-Φ p₀, neg_pos.mpr hp₀_neg, fun t ht x hx hCi hprev hnext ↦ ?_⟩
    have hp₀_le : Φ (t, x) ≤ Φ p₀ :=
      isMaxOn_iff.mp hp₀_max (t, x) ⟨ht, hx, hCi, hprev, hnext⟩
    dsimp only [Φ, Function.uncurry] at hp₀_le ⊢
    linarith
  choose μf hμf_pos hμf_le using hex_i
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty μf
  have hμ_pos : 0 < μ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hμf_pos i
  refine ⟨μ, hμ_pos, fun t {x} hx i hCi hprev hnext ↦ ?_⟩
  let k : ℤ := ⌊t / T⌋
  let τ : ℝ := t - (k : ℝ) * T
  have hfl := (le_div_iff₀ hT).mp (Int.floor_le (t / T))
  have hlt := (div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))
  have hper : f t x = f τ x := by
    simpa only [τ, sub_add_cancel] using
      Function.Periodic.int_mul (f := fun s ↦ f s x) (fun s ↦ hf_per s x (hbox hx)) k τ
  rw [hper]
  have hle_i : -μf i ≤ -μ := neg_le_neg (Finset.inf'_le μf (Finset.mem_univ i))
  exact (hμf_le i τ ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
    x hx hCi hprev hnext).trans hle_i

private lemma mem_thickening_closedBall_zero_of_norm_lt {n : ℕ} {R δ : ℝ}
    (hR : 0 ≤ R) (hδ : 0 < δ) {x : Fin n → ℝ} (hx : ‖x‖ < R + δ) :
    x ∈ Metric.thickening δ (Metric.closedBall (0 : Fin n → ℝ) R) := by
  rw [Metric.mem_thickening_iff]
  rcases le_or_gt ‖x‖ R with hle | hgt
  · exact ⟨x, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, by simpa using hδ⟩
  · have hx_pos : 0 < ‖x‖ := hR.trans_lt hgt
    let z : Fin n → ℝ := (R / ‖x‖) • x
    have hz_mem : z ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hR hx_pos.le), div_mul_cancel₀ R hx_pos.ne']
    have hdist : dist x z < δ := by
      have h1 : x - z = (1 - R / ‖x‖) • x := by simp [z, sub_smul]
      have hnonneg : 0 ≤ 1 - R / ‖x‖ := sub_nonneg.mpr ((div_le_one hx_pos).mpr hgt.le)
      rw [dist_eq_norm, h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg,
        sub_mul, one_mul, div_mul_cancel₀ R hx_pos.ne']
      linarith
    exact ⟨z, hz_mem, hdist⟩

private lemma false_of_hasDerivAt_neg_of_le_on_Ico {ψ : ℝ → ℝ} {t₁ tstar d : ℝ}
    (hlt : t₁ < tstar) (hderiv : HasDerivAt ψ d tstar) (hd : d < 0)
    (hle : ∀ s ∈ Set.Ico t₁ tstar, ψ s ≤ ψ tstar) : False := by
  obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhds_nhds.mp
    (hasDerivAt_iff_tendsto.mp hderiv) (-d / 2) (by linarith)
  let s : ℝ := max t₁ (tstar - δ / 2)
  have hs_lt : s < tstar := max_lt hlt (by linarith)
  have hs_dist : dist s tstar < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
    have : tstar - δ / 2 ≤ s := le_max_right _ _
    linarith
  have hest := hball hs_dist
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _)), Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hs_lt), smul_eq_mul] at hest
  have hsub_eq : -(s - tstar) = tstar - s := by ring
  rw [hsub_eq] at hest
  have hpos : 0 < tstar - s := sub_pos.mpr hs_lt
  have hmul : |ψ s - ψ tstar - (s - tstar) * d| < (-d / 2) * (tstar - s) := by
    have := mul_lt_mul_of_pos_left hest hpos
    rwa [mul_inv_cancel_left₀ hpos.ne', mul_comm (tstar - s)] at this
  have hlow := (neg_lt_of_abs_lt hmul)
  have hψ_le : ψ s ≤ ψ tstar := hle s ⟨le_max_left _ _, hs_lt⟩
  nlinarith

/-- **Global forward existence, `L^∞`-box invariance, and finite-time entry**:
if `f` is `C¹` on `ℝ × Ω`, `T`-periodic (`0 < T`), and satisfies `IsDissipativeCyclic Ω C T f`,
then for every `x₀ : Fin n → ℝ` with `Metric.closedBall 0 (max ‖x₀‖ C) ⊆ Ω`, there exists a
unique forward trajectory `φ₀` on `[0, ∞)` inside `Ω` starting at `x₀`, trapped in
`Metric.closedBall 0 (max ‖x₀‖ C)` with compact forward-orbit closure in `Ω`, and entering the
absorbing cube `Metric.closedBall 0 C = {x | ∀ i, |x i| ≤ C}` in finite time and remaining
there for all subsequent times. -/
theorem exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic {n : ℕ} [NeZero n]
    {Ω : Set (Fin n → ℝ)} {C T : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω) (hT : 0 < T)
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Ω))
    (hf_per : ∀ t : ℝ, ∀ x ∈ Ω, f (t + T) x = f t x)
    (hdiss : IsDissipativeCyclic Ω C T f)
    (x₀ : Fin n → ℝ) (hbox : Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C) ⊆ Ω) :
    ∃ φ₀ : ℝ → Fin n → ℝ,
      φ₀ 0 = x₀ ∧
      Continuous φ₀ ∧
      (∀ t ≥ 0, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C)) ∧
      (∀ t ≥ 0, φ₀ t ∈ Ω) ∧
      (∀ t ≥ 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      IsCompact (closure (φ₀ '' Set.Ici 0)) ∧
      closure (φ₀ '' Set.Ici 0) ⊆ Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C) ∧
      closure (φ₀ '' Set.Ici 0) ⊆ Ω ∧
      (∀ t₁ ≥ 0, φ₀ t₁ ∈ Metric.closedBall (0 : Fin n → ℝ) C →
        ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) ∧
      (∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) ∧
      (∀ ψ : ℝ → Fin n → ℝ, ψ 0 = x₀ → ContinuousOn ψ (Set.Ici 0) →
        (∀ t ≥ 0, ψ t ∈ Ω) → (∀ t > 0, HasDerivAt ψ (f t (ψ t)) t) →
        ∀ t ≥ 0, ψ t = φ₀ t) := by
  let R : ℝ := max ‖x₀‖ C
  have hC : 0 < C := hdiss.pos
  have hCR : C ≤ R := le_max_right ‖x₀‖ C
  have hR_pos : 0 < R := hC.trans_le hCR
  let K_R : Set (Fin n → ℝ) := Metric.closedBall (0 : Fin n → ℝ) R
  have hKR_comp : IsCompact K_R := isCompact_closedBall (0 : Fin n → ℝ) R
  have hKR_ne : K_R.Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨ε, hε, _, hcthick⟩ := exists_cthickening_compact_subset_open hΩ_open hKR_comp hbox
  obtain ⟨L, hg_lip⟩ := exists_lipschitzWith_cutoffField hΩ_open hKR_comp hKR_ne hε hcthick
    hT hf_per hf_c1
  let g := cutoffField Ω K_R ε f
  have hg_cont : ∀ x, Continuous (fun t ↦ g t x) :=
    continuous_cutoffField_time ε hf_c1.continuousOn
  let φ₀ : ℝ → Fin n → ℝ := fun t ↦ nonautFlow g 0 t x₀
  have hφ₀_init : φ₀ 0 = x₀ := nonautFlow_self g 0 x₀
  have hφ₀_deriv_g : ∀ t : ℝ, HasDerivAt φ₀ (g t (φ₀ t)) t :=
    fun t ↦ hasDerivAt_nonautFlow hg_cont hg_lip 0 t x₀
  have hφ₀_cont : Continuous φ₀ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ₀_deriv_g t).continuousAt
  -- Step A: Trapping of `Metric.closedBall 0 r` for every `r ∈ [C, R]`.
  have htrap : ∀ {r : ℝ}, C ≤ r → r ≤ R → ∀ {t₁ : ℝ}, 0 ≤ t₁ → ‖φ₀ t₁‖ ≤ r →
      ∀ {t : ℝ}, t₁ ≤ t → ‖φ₀ t‖ ≤ r := by
    intro r hCr hrR t₁ _ ht₁_le t ht
    rcases ht.eq_or_lt with rfl | ht_gt
    · exact ht₁_le
    by_contra! hgt_end
    let δ₀ : ℝ := ‖φ₀ t‖ - r
    have hδ₀ : 0 < δ₀ := sub_pos.mpr hgt_end
    let D : ℝ := t - t₁ + 1
    have hD : 1 < D := by dsimp [D]; linarith
    let η : ℝ := min (δ₀ / (2 * D)) (ε / (8 * D))
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    let S : Set ℝ := Set.Icc t₁ t ∩ {s : ℝ | r + η * (s - t₁ + 1) ≤ ‖φ₀ s‖}
    have hS_closed : IsClosed S := isClosed_Icc.inter <|
      isClosed_le (continuous_const.add (continuous_const.mul
        ((continuous_id.sub continuous_const).add continuous_const))) hφ₀_cont.norm
    have hS_ne : S.Nonempty := by
      refine ⟨t, ⟨ht_gt.le, le_rfl⟩, ?_⟩
      have hηD : η * D ≤ δ₀ / 2 := calc
        η * D ≤ (δ₀ / (2 * D)) * D := mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith)
        _ = δ₀ / 2 := by field_simp [show D ≠ 0 by linarith]
      dsimp [D, δ₀] at hηD ⊢
      linarith
    have hS_bdd : BddBelow S := ⟨t₁, fun s hs ↦ hs.1.1⟩
    let tstar : ℝ := sInf S
    have htstar_mem : tstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have htstar_gt : t₁ < tstar := by
      refine lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ ?_
      have hmem1 := htstar_mem.2
      rw [← heq] at hmem1
      simp only [Set.mem_ofPred_eq, sub_self, zero_add, mul_one] at hmem1
      linarith
    have hlt_before : ∀ s ∈ Set.Ico t₁ tstar, ‖φ₀ s‖ < r + η * (s - t₁ + 1) := fun s hs ↦ by
      by_contra! hge
      have hs_mem : s ∈ S := ⟨⟨hs.1, hs.2.le.trans htstar_mem.1.2⟩, hge⟩
      linarith [csInf_le hS_bdd hs_mem, hs.2]
    have htstar_eq : ‖φ₀ tstar‖ = r + η * (tstar - t₁ + 1) := by
      refine le_antisymm ?_ htstar_mem.2
      by_contra! hstrict
      have hcont_diff : ContinuousAt (fun s ↦ ‖φ₀ s‖ - (r + η * (s - t₁ + 1))) tstar :=
        hφ₀_cont.norm.continuousAt.sub
          (continuous_const.add (continuous_const.mul
            ((continuous_id.sub continuous_const).add continuous_const))).continuousAt
      obtain ⟨δ₁, hδ₁, hball⟩ := Metric.continuousAt_iff.mp hcont_diff
        ((‖φ₀ tstar‖ - (r + η * (tstar - t₁ + 1))) / 2) (by linarith)
      let s₀ : ℝ := max t₁ (tstar - δ₁ / 2)
      have hs₀_lt : s₀ < tstar := max_lt htstar_gt (by linarith)
      have hs₀_dist : dist s₀ tstar < δ₁ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs₀_lt)]
        have : tstar - δ₁ / 2 ≤ s₀ := le_max_right _ _
        linarith
      have hnear := hball hs₀_dist
      rw [Real.dist_eq] at hnear
      have h1 := neg_lt_of_abs_lt hnear
      have h2 := hlt_before s₀ ⟨le_max_left _ _, hs₀_lt⟩
      linarith
    have hη_bound : η * (tstar - t₁ + 1) < ε / 4 := by
      have hleD : tstar - t₁ + 1 ≤ D := by dsimp [D]; linarith [htstar_mem.1.2]
      calc η * (tstar - t₁ + 1)
          ≤ η * D := mul_le_mul_of_nonneg_left hleD hη_pos.le
        _ ≤ (ε / (8 * D)) * D := mul_le_mul_of_nonneg_right (min_le_right _ _) (by linarith)
        _ = ε / 8 := by field_simp [show D ≠ 0 by linarith]
        _ < ε / 4 := by linarith
    have hthick : φ₀ tstar ∈ Metric.thickening (ε / 4) K_R :=
      mem_thickening_closedBall_zero_of_norm_lt hR_pos.le (by positivity)
        (by rw [htstar_eq]; linarith)
    have hmem_Ω : φ₀ tstar ∈ Ω :=
      hcthick (Metric.thickening_subset_cthickening_of_le (by linarith) K_R hthick)
    have hg_eq_f : g tstar (φ₀ tstar) = f tstar (φ₀ tstar) :=
      cutoffField_eq_of_mem_thickening hε hcthick f tstar hthick
    obtain ⟨i, hi_max⟩ := exists_abs_eq_norm (φ₀ tstar)
    have hi_ge_C : C ≤ |φ₀ tstar i| := by
      rw [hi_max, htstar_eq]
      have : 0 ≤ η * (tstar - t₁ + 1) := mul_nonneg hη_pos.le (by linarith)
      linarith
    have hi_prev : |φ₀ tstar (ODE.cyclicPrev i)| ≤ |φ₀ tstar i| := by
      rw [hi_max, ← Real.norm_eq_abs]; exact norm_le_pi_norm (φ₀ tstar) _
    have hi_next : |φ₀ tstar (ODE.cyclicNext i)| ≤ |φ₀ tstar i| := by
      rw [hi_max, ← Real.norm_eq_abs]; exact norm_le_pi_norm (φ₀ tstar) _
    have hf_neg : f tstar (φ₀ tstar) i * φ₀ tstar i < 0 :=
      hdiss.apply_all_time hT hf_per tstar hmem_Ω i hi_ge_C hi_prev hi_next
    have hderiv_coord : HasDerivAt (fun s ↦ φ₀ s i) (f tstar (φ₀ tstar) i) tstar := by
      have hd :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
          (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt tstar (hφ₀_deriv_g tstar)
      simpa only [Function.comp_def, ContinuousLinearMap.proj_apply, hg_eq_f] using hd
    let ψ : ℝ → ℝ := fun s ↦ (φ₀ s i) ^ 2 - (r + η * (s - t₁ + 1)) ^ 2
    have hψ_deriv : HasDerivAt ψ
        (2 * (f tstar (φ₀ tstar) i * φ₀ tstar i) - 2 * (r + η * (tstar - t₁ + 1)) * η) tstar := by
      have hlin : HasDerivAt (fun s ↦ r + η * (s - t₁ + 1)) η tstar := by
        simpa using
          ((((hasDerivAt_id tstar).sub_const t₁).add_const (1 : ℝ)).const_mul η).const_add r
      refine ((hderiv_coord.fun_pow 2).fun_sub (hlin.fun_pow 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      ring
    have hd_neg :
        2 * (f tstar (φ₀ tstar) i * φ₀ tstar i) - 2 * (r + η * (tstar - t₁ + 1)) * η < 0 := by
      have hpos_term : 0 < 2 * (r + η * (tstar - t₁ + 1)) * η :=
        mul_pos (mul_pos zero_lt_two (by linarith)) hη_pos
      linarith
    have hψ_tstar : ψ tstar = 0 := by
      dsimp [ψ]
      rw [← sq_abs, hi_max, htstar_eq, sub_self]
    have hψ_le : ∀ s ∈ Set.Ico t₁ tstar, ψ s ≤ ψ tstar := fun s hs ↦ by
      rw [hψ_tstar]
      dsimp [ψ]
      rw [sub_nonpos, ← sq_abs]
      have hle_s : |φ₀ s i| ≤ r + η * (s - t₁ + 1) := by
        calc |φ₀ s i|
            ≤ ‖φ₀ s‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (φ₀ s) i
          _ ≤ r + η * (s - t₁ + 1) := (hlt_before s hs).le
      exact pow_le_pow_left₀ (abs_nonneg _) hle_s 2
    exact false_of_hasDerivAt_neg_of_le_on_Ico htstar_gt hψ_deriv hd_neg hψ_le
  -- Consequences of Step A at `r = R, t₁ = 0`.
  have hmem_R : ∀ t ≥ 0, φ₀ t ∈ K_R := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact htrap hCR le_rfl le_rfl (by rw [hφ₀_init]; exact le_max_left ‖x₀‖ C) ht
  have hmem_Ω : ∀ t ≥ 0, φ₀ t ∈ Ω := fun t ht ↦ hbox (hmem_R t ht)
  have hderiv_f : ∀ t ≥ 0, HasDerivAt φ₀ (f t (φ₀ t)) t := fun t ht ↦ by
    have hd := hφ₀_deriv_g t
    dsimp only [g] at hd
    rwa [cutoffField_eq_of_mem hε hcthick f t (hmem_R t ht)] at hd
  have hcl_sub_R : closure (φ₀ '' Set.Ici 0) ⊆ K_R :=
    closure_minimal (by rintro _ ⟨t, ht, rfl⟩; exact hmem_R t ht) isClosed_closedBall
  have hcl_comp : IsCompact (closure (φ₀ '' Set.Ici 0)) :=
    hKR_comp.of_isClosed_subset isClosed_closure hcl_sub_R
  have hcl_sub_Ω : closure (φ₀ '' Set.Ici 0) ⊆ Ω := hcl_sub_R.trans hbox
  have htrap_C : ∀ t₁ ≥ 0, φ₀ t₁ ∈ Metric.closedBall (0 : Fin n → ℝ) C →
      ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C := fun t₁ ht₁ hmem1 t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hmem1 ⊢
    exact htrap le_rfl hCR ht₁ hmem1 ht
  -- Step B & Step C: Uniform negativity margin and finite-time entry into `closedBall 0 C`.
  obtain ⟨μ, hμ_pos, hμ_le⟩ :=
    exists_neg_margin_of_isDissipativeCyclic hT hf_c1.continuousOn hf_per hdiss hCR hbox
  have hentry : ∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C := by
    let τ : ℝ := (R ^ 2 - C ^ 2) / μ + 1
    have hCR_sq : C ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hC.le hCR 2
    have hτ_pos : 0 < τ := by
      have : 0 ≤ (R ^ 2 - C ^ 2) / μ := div_nonneg (sub_nonneg.mpr hCR_sq) hμ_pos.le
      dsimp [τ]; linarith
    have hex_t1 : ∃ t₁ ∈ Set.Icc 0 τ, ‖φ₀ t₁‖ ≤ C := by
      by_contra! hgt_all
      let Ψ : ℝ → ℝ := fun s ↦ ‖φ₀ s‖ ^ 2 + μ * s
      have hΨ_cont : ContinuousOn Ψ (Set.Icc 0 τ) :=
        ((hφ₀_cont.norm.pow 2).add (continuous_const.mul continuous_id)).continuousOn
      obtain ⟨tstar, htstar_mem, htstar_max⟩ :=
        isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, hτ_pos.le⟩ hΨ_cont
      rcases htstar_mem.1.eq_or_lt with heq0 | htstar_pos
      · have hΨ_le : Ψ τ ≤ Ψ 0 := by
          rw [heq0]; exact htstar_max ⟨hτ_pos.le, le_rfl⟩
        have hΨ0 : Ψ 0 ≤ R ^ 2 := by
          dsimp [Ψ]; rw [mul_zero, add_zero, hφ₀_init]
          exact pow_le_pow_left₀ (norm_nonneg x₀) (le_max_left ‖x₀‖ C) 2
        have hC_lt_τ : C ^ 2 < ‖φ₀ τ‖ ^ 2 :=
          pow_lt_pow_left₀ (hgt_all τ ⟨hτ_pos.le, le_rfl⟩) hC.le two_ne_zero
        have hμτ : μ * τ = R ^ 2 - C ^ 2 + μ := by
          dsimp [τ]; field_simp [hμ_pos.ne']
        dsimp [Ψ] at hΨ_le
        linarith
      · obtain ⟨i, hi_max⟩ := exists_abs_eq_norm (φ₀ tstar)
        have hi_ge_C : C ≤ |φ₀ tstar i| := by
          rw [hi_max]; exact (hgt_all tstar htstar_mem).le
        have hi_prev : |φ₀ tstar (ODE.cyclicPrev i)| ≤ |φ₀ tstar i| := by
          rw [hi_max, ← Real.norm_eq_abs]; exact norm_le_pi_norm (φ₀ tstar) _
        have hi_next : |φ₀ tstar (ODE.cyclicNext i)| ≤ |φ₀ tstar i| := by
          rw [hi_max, ← Real.norm_eq_abs]; exact norm_le_pi_norm (φ₀ tstar) _
        have hf_margin : f tstar (φ₀ tstar) i * φ₀ tstar i ≤ -μ :=
          hμ_le tstar (hmem_R tstar htstar_pos.le) i hi_ge_C hi_prev hi_next
        have hderiv_coord : HasDerivAt (fun s ↦ φ₀ s i) (f tstar (φ₀ tstar) i) tstar := by
          have hd :=
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n)
              (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt tstar (hderiv_f tstar htstar_pos.le)
          simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using hd
        let ψi : ℝ → ℝ := fun s ↦ (φ₀ s i) ^ 2 + μ * s
        have hψi_deriv : HasDerivAt ψi (2 * (f tstar (φ₀ tstar) i * φ₀ tstar i) + μ) tstar := by
          have h2 : HasDerivAt (fun s ↦ μ * s) μ tstar := by
            simpa using (hasDerivAt_id tstar).const_mul μ
          refine ((hderiv_coord.fun_pow 2).fun_add h2).congr_deriv ?_
          simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
          ring
        have hd_neg : 2 * (f tstar (φ₀ tstar) i * φ₀ tstar i) + μ < 0 := by linarith
        have hψi_tstar : ψi tstar = Ψ tstar := by
          dsimp [ψi, Ψ]; rw [← sq_abs, hi_max]
        have hψi_le : ∀ s ∈ Set.Ico 0 tstar, ψi s ≤ ψi tstar := fun s hs ↦ by
          rw [hψi_tstar]
          have hle1 : ψi s ≤ Ψ s := by
            dsimp [ψi, Ψ]
            rw [← sq_abs]
            have : |φ₀ s i| ≤ ‖φ₀ s‖ := by
              rw [← Real.norm_eq_abs]; exact norm_le_pi_norm (φ₀ s) i
            linarith [pow_le_pow_left₀ (abs_nonneg _) this 2]
          exact hle1.trans (htstar_max ⟨hs.1, hs.2.le.trans htstar_mem.2⟩)
        exact false_of_hasDerivAt_neg_of_le_on_Ico htstar_pos hψi_deriv hd_neg hψi_le
    obtain ⟨t₁, ht₁_mem, ht₁_norm⟩ := hex_t1
    refine ⟨t₁, ht₁_mem.1, htrap_C t₁ ht₁_mem.1 ?_⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using ht₁_norm
  refine ⟨φ₀, hφ₀_init, hφ₀_cont, hmem_R, hmem_Ω, hderiv_f, hcl_comp, hcl_sub_R, hcl_sub_Ω,
    htrap_C, hentry, fun ψ hψ_init hψ_cont hψ_mem hψ_deriv t ht ↦ ?_⟩
  exact forward_sol_eq_on_Ici hΩ_open hT hf_c1 hf_per
    hψ_init hψ_cont hψ_mem hψ_deriv
    hφ₀_init hφ₀_cont.continuousOn hmem_Ω (fun s hs ↦ hderiv_f s hs.le) t ht

/-- Global specialization of `exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic` to
`Ω = Set.univ`, requiring no domain-containment hypothesis on `x₀` or `C`. -/
theorem exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic_univ {n : ℕ} [NeZero n]
    {C T : ℝ} {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hT : 0 < T)
    (hf_c1 : ContDiffOn ℝ 1 (Function.uncurry f) (Set.univ ×ˢ Set.univ))
    (hf_per : ∀ t x, f (t + T) x = f t x)
    (hdiss : IsDissipativeCyclic (Set.univ : Set (Fin n → ℝ)) C T f)
    (x₀ : Fin n → ℝ) :
    ∃ φ₀ : ℝ → Fin n → ℝ,
      φ₀ 0 = x₀ ∧
      Continuous φ₀ ∧
      (∀ t ≥ 0, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C)) ∧
      (∀ t ≥ 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      IsCompact (closure (φ₀ '' Set.Ici 0)) ∧
      closure (φ₀ '' Set.Ici 0) ⊆ Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C) ∧
      (∀ t₁ ≥ 0, φ₀ t₁ ∈ Metric.closedBall (0 : Fin n → ℝ) C →
        ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) ∧
      (∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) ∧
      (∀ ψ : ℝ → Fin n → ℝ, ψ 0 = x₀ → ContinuousOn ψ (Set.Ici 0) →
        (∀ t > 0, HasDerivAt ψ (f t (ψ t)) t) → ∀ t ≥ 0, ψ t = φ₀ t) := by
  obtain ⟨φ₀, hinit, hcont, hmem_R, -, hderiv, hcomp, hcl_R, -, htrap_C, hentry, huniq⟩ :=
    exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic
      isOpen_univ hT hf_c1 (fun t x _ ↦ hf_per t x) hdiss x₀ (Set.subset_univ _)
  exact ⟨φ₀, hinit, hcont, hmem_R, hderiv, hcomp, hcl_R, htrap_C, hentry,
    fun ψ hψ0 hψc hψd ↦ huniq ψ hψ0 hψc (fun _ _ ↦ Set.mem_univ _) hψd⟩

/-- Direct instantiation of `exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic` from
`IsCyclicFeedbackField Ω T δ f` and `IsDissipativeCyclic Ω C T f`. -/
theorem IsCyclicFeedbackField.exists_global_sol_and_finite_time_entry {n : ℕ} [NeZero n]
    {Ω : Set (Fin n → ℝ)} {C T : ℝ} {δ : Fin n → ℝ}
    {f : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : IsCyclicFeedbackField Ω T δ f) (hdiss : IsDissipativeCyclic Ω C T f)
    (x₀ : Fin n → ℝ) (hbox : Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C) ⊆ Ω) :
    ∃ φ₀ : ℝ → Fin n → ℝ,
      φ₀ 0 = x₀ ∧
      Continuous φ₀ ∧
      (∀ t ≥ 0, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C)) ∧
      (∀ t ≥ 0, φ₀ t ∈ Ω) ∧
      (∀ t ≥ 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      IsCompact (closure (φ₀ '' Set.Ici 0)) ∧
      closure (φ₀ '' Set.Ici 0) ⊆ Metric.closedBall (0 : Fin n → ℝ) (max ‖x₀‖ C) ∧
      closure (φ₀ '' Set.Ici 0) ⊆ Ω ∧
      (∀ t₁ ≥ 0, φ₀ t₁ ∈ Metric.closedBall (0 : Fin n → ℝ) C →
        ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) ∧
      (∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin n → ℝ) C) ∧
      (∀ ψ : ℝ → Fin n → ℝ, ψ 0 = x₀ → ContinuousOn ψ (Set.Ici 0) →
        (∀ t ≥ 0, ψ t ∈ Ω) → (∀ t > 0, HasDerivAt ψ (f t (ψ t)) t) →
        ∀ t ≥ 0, ψ t = φ₀ t) := by
  rcases isCyclicFeedbackField_iff.mp hf with
    ⟨hT, hΩ_open, -, -, -, hf_c1, hf_per, -, -, -⟩
  exact exists_global_sol_and_finite_time_entry_of_isDissipativeCyclic
    hΩ_open hT hf_c1 hf_per hdiss x₀ hbox

end TrappingAndFiniteTimeEntry

/-! ### Positive and negative witnesses -/

section Witnesses

private noncomputable def dissipativeCyclicWitnessField :
    ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  fun t x i ↦ -(3 + Real.cos (2 * Real.pi * t)) * x i +
    simpleSign (-1) i * x (ODE.cyclicPrev i)

private lemma partialDeriv_dissipativeCyclicWitnessField
    (t : ℝ) (x : Fin 3 → ℝ) (i j : Fin 3) :
    partialDeriv dissipativeCyclicWitnessField t x i j =
      -(3 + Real.cos (2 * Real.pi * t)) * (if j = i then 1 else 0) +
        simpleSign (-1) i * (if j = ODE.cyclicPrev i then 1 else 0) := by
  let pi := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i
  let pp := ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) (ODE.cyclicPrev i)
  have hfd : HasFDerivAt (fun y : Fin 3 → ℝ ↦ dissipativeCyclicWitnessField t y i)
      ((-(3 + Real.cos (2 * Real.pi * t))) • pi + simpleSign (-1) i • pp) x :=
    (pi.hasFDerivAt.const_mul (-(3 + Real.cos (2 * Real.pi * t)))).add
      (pp.hasFDerivAt.const_mul (simpleSign (-1) i))
  rw [partialDeriv_eq_of_hasFDerivAt_coord hfd j]
  simp only [add_apply, smul_apply, smul_eq_mul, pi, pp, ContinuousLinearMap.proj_apply]
  simp only [Pi.single_apply]
  congr 2 <;> simp [@eq_comm (Fin 3)]

/-- Non-vacuity witness on `Fin 3 → ℝ`: a genuinely nonautonomous `1`-periodic negative cyclic
feedback vector field satisfying both `IsSimpleCyclicFeedbackField` and `IsDissipativeCyclic` with
`C = 1`, together with an initial state outside `Metric.closedBall 0 1` whose global trajectory
enters `Metric.closedBall 0 1` in finite time and remains there. -/
theorem exists_isDissipativeCyclic_three_witness :
    ∃ (f : ℝ → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (x₀ : Fin 3 → ℝ) (φ₀ : ℝ → Fin 3 → ℝ),
      IsSimpleCyclicFeedbackField (Set.univ : Set (Fin 3 → ℝ)) 1 (-1) f ∧
      IsDissipativeCyclic (Set.univ : Set (Fin 3 → ℝ)) 1 1 f ∧
      x₀ ∉ Metric.closedBall (0 : Fin 3 → ℝ) 1 ∧
      φ₀ 0 = x₀ ∧
      Continuous φ₀ ∧
      (∀ t ≥ 0, HasDerivAt φ₀ (f t (φ₀ t)) t) ∧
      (∃ t₁ ≥ 0, ∀ t ≥ t₁, φ₀ t ∈ Metric.closedBall (0 : Fin 3 → ℝ) 1) := by
  let f := dissipativeCyclicWitnessField
  let x₀ : Fin 3 → ℝ := fun _ ↦ 2
  have hcyc : IsCyclicFeedbackField (Set.univ : Set (Fin 3 → ℝ)) 1 (simpleSign (-1)) f := by
    refine isCyclicFeedbackField_iff.mpr
      ⟨one_pos, isOpen_univ, convex_univ, Set.univ_nonempty, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [simpleSign_def]
    · refine ContDiff.contDiffOn ?_
      rw [contDiff_pi]; intro i
      have hcos : ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦
          -(3 + Real.cos (2 * Real.pi * p.1))) :=
        (contDiff_const.add (Real.contDiff_cos.comp
          (contDiff_const.mul contDiff_fst))).neg
      have hxi : ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 i) :=
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_snd
      have hxp : ContDiff ℝ 1 (fun p : ℝ × (Fin 3 → ℝ) ↦ p.2 (ODE.cyclicPrev i)) :=
        (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (ODE.cyclicPrev i)).comp contDiff_snd
      exact (hcos.mul hxi).add (contDiff_const.mul hxp)
    · intro t x _; ext i
      dsimp [f, dissipativeCyclicWitnessField]
      rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring,
        Real.cos_add_two_pi]
    · intro t x _ i j hji hjp _
      rw [partialDeriv_dissipativeCyclicWitnessField]; simp [hji, hjp]
    · intro t x _ i
      have hp_ne : ODE.cyclicPrev i ≠ i := cyclicPrev_ne_self (by decide) i
      rw [partialDeriv_dissipativeCyclicWitnessField]
      simp only [hp_ne, ↓reduceIte, mul_zero, zero_add, mul_one]
      fin_cases i <;> simp [simpleSign_def]
    · intro t x _ i
      have hn_ne_i : ODE.cyclicNext i ≠ i := cyclicNext_ne_self (by decide) i
      have hn_ne_p : ODE.cyclicNext i ≠ ODE.cyclicPrev i :=
        cyclicNext_ne_cyclicPrev (by decide) i
      rw [partialDeriv_dissipativeCyclicWitnessField]
      simp [hn_ne_i, hn_ne_p]
  have hdiss : IsDissipativeCyclic (Set.univ : Set (Fin 3 → ℝ)) 1 1 f := by
    refine ⟨one_pos, fun t _ x _ i hCi hprev _ ↦ ?_⟩
    dsimp [f, dissipativeCyclicWitnessField]
    have hcos : -1 ≤ Real.cos (2 * Real.pi * t) := Real.neg_one_le_cos _
    have hxi_sq : 1 ≤ (x i) ^ 2 := by
      rw [← sq_abs]
      nlinarith
    have hsign_abs : |simpleSign (-1) i| = 1 := by
      rw [simpleSign_neg_one_eq_feedbackSign, abs_feedbackSign]
    have hcross : simpleSign (-1) i * x (ODE.cyclicPrev i) * x i ≤ (x i) ^ 2 := by
      calc simpleSign (-1) i * x (ODE.cyclicPrev i) * x i
          ≤ |simpleSign (-1) i * x (ODE.cyclicPrev i) * x i| := le_abs_self _
        _ = |simpleSign (-1) i| * |x (ODE.cyclicPrev i)| * |x i| := by
            rw [abs_mul, abs_mul]
        _ = |x (ODE.cyclicPrev i)| * |x i| := by rw [hsign_abs, one_mul]
        _ ≤ |x i| * |x i| := mul_le_mul_of_nonneg_right hprev (abs_nonneg _)
        _ = (x i) ^ 2 := by rw [← sq_abs, pow_two]
    nlinarith
  have hx₀_out : x₀ ∉ Metric.closedBall (0 : Fin 3 → ℝ) 1 := by
    rw [mem_closedBall_zero_iff_abs_le zero_le_one]
    push Not
    exact ⟨0, by norm_num [x₀]⟩
  obtain ⟨φ₀, hinit, hcont, -, -, hderiv, -, -, -, -, hentry, -⟩ :=
    hcyc.exists_global_sol_and_finite_time_entry hdiss x₀ (Set.subset_univ _)
  exact ⟨f, x₀, φ₀, isSimpleCyclicFeedbackField_iff.mpr ⟨Or.inr rfl, hcyc⟩,
    hdiss, hx₀_out, hinit, hcont, hderiv, hentry⟩

/-- Negative witness on `Fin 3 → ℝ`: the expanding vector field `(t, x) ↦ x` fails
`IsDissipativeCyclic Set.univ C T` for every `C : ℝ` and `0 ≤ T`. -/
theorem not_isDissipativeCyclic_id_witness {C T : ℝ} (hT : 0 ≤ T) :
    ¬ IsDissipativeCyclic (Set.univ : Set (Fin 3 → ℝ)) C T (fun _ x ↦ x) := by
  rintro ⟨hC, hd⟩
  have h := hd 0 ⟨le_rfl, hT⟩ (fun _ ↦ C) (Set.mem_univ _) 0
    (by rw [abs_of_pos hC]) (by rw [abs_of_pos hC]) (by rw [abs_of_pos hC])
  nlinarith

end Witnesses

end Papers.arxiv_2401_08137
