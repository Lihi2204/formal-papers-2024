module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kayyunnapara Divya Joseph, P. A Dinesh,
   "Initial Boundary Value Problem For A Non-conservative System In Elastodynamics",
   arXiv:2408.08748, https://arxiv.org/abs/2408.08748, DOI:
   https://doi.org/10.1016/S0252-9602(18)30800-2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_08748.Section2LinearizedIBVP
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Order.Compact

/-!
# Section 3 (Part I): Level-Set Reduction, Path Action, and Boundary Minimization

This module formalizes the first half of Section 3 (`main.tex`, lines 467–633) of
K. D. Joseph and P. A. Dinesh (`arXiv:2408.08748`):

1. **Parabolic regularization and level-set reduction (Eqs. (3.1)–(3.4),
   lines 490–550, 691–733, 776–783)**: Parabolic system (3.1), level set
   `σ + (-1)^j k u = c` (`σ = (-1)^{j+1} k u + c`), and exact reduction to shifted and unshifted
   inviscid/viscous Burgers equations via `v = u - (-1)^{j+1} k`.
2. **Quarter-plane path action (Eqs. (3.5)–(3.10), lines 551–633)**: Explicit path
   functional `J(β)`, interior action `A(x, y, t) = (x - y)^2 / (2 t)`, three-piece boundary path
   action `J(x, y, t, τ_1, τ_2)`, guarded infima `B(x, y, t)`, `Q(x, y, t)`, initial potential
   `U_0(y)`, and value function `U(x, t)` with explicit `Set.Nonempty`, `BddBelow`, and
   `IntervalIntegrable` guards.
3. **Strict vs. closed boundary times and attainment of `B(x, y, t)`**:
   - Equality between `sInf` over strict boundary times `0 ≤ τ_1 < τ_2 < t` and `B(x, y, t)` on
     closed admissible boundary times `0 ≤ τ_1 ≤ τ_2 < t`.
   - Public counterexample refuting attainment on strict `0 ≤ τ_1 < τ_2 < t` when
     `u_b(s) + (-1)^j k ≤ 0`.
   - Unconditional attainment of `(τ_1, τ_2)` in `B(x, y, t)` for every `x > 0, y ≥ 0, t > 0`.
   - Proof that whenever `B(x, y, t) < A(x, y, t)`, every minimizer satisfies strict `τ_1 < τ_2`
     and the exit optimality relation `x / (t - τ_2) = (u_b(τ_2) + (-1)^j k)^+`.
-/

public section

noncomputable section

namespace Papers.arxiv_2408_08748

open Set Filter Topology MeasureTheory

/-! ### 3.1 Parabolic regularization and level-set reduction (Eqs. (3.1)–(3.4)) -/

/-- Classical solution of the parabolic regularization (3.1) (`main.tex`,
lines 490–496):
`u_t + u u_x - σ_x = ε u_{xx}` and `σ_t + u σ_x - k^2 u_x = ε σ_{xx}` on `Ω`. -/
@[expose]
def IsParabolicElastodynamicsSolution (ε k : ℝ) (Ω : Set (ℝ × ℝ)) (u σ : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun s ↦ u x s) t ∧
    DifferentiableAt ℝ (fun z ↦ u z t) x ∧
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ u w t) z) x ∧
    DifferentiableAt ℝ (fun s ↦ σ x s) t ∧
    DifferentiableAt ℝ (fun z ↦ σ z t) x ∧
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ σ w t) z) x ∧
    deriv (fun s ↦ u x s) t + u x t * deriv (fun z ↦ u z t) x -
      deriv (fun z ↦ σ z t) x = ε * deriv (fun z ↦ deriv (fun w ↦ u w t) z) x ∧
    deriv (fun s ↦ σ x s) t + u x t * deriv (fun z ↦ σ z t) x -
      k ^ 2 * deriv (fun z ↦ u z t) x = ε * deriv (fun z ↦ deriv (fun w ↦ σ w t) z) x

/-- Classical solution of viscous Burgers `v_t + v v_x = ε v_{xx}` (`main.tex`, line 729). -/
@[expose] def IsViscousBurgersSolution (ε : ℝ) (Ω : Set (ℝ × ℝ)) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    DifferentiableAt ℝ (fun z ↦ v z t) x ∧
    DifferentiableAt ℝ (fun z ↦ deriv (fun w ↦ v w t) z) x ∧
    deriv (fun s ↦ v x s) t + v x t * deriv (fun z ↦ v z t) x =
      ε * deriv (fun z ↦ deriv (fun w ↦ v w t) z) x

/-- Classical solution of the inviscid Burgers PDE `v_t + v v_x = 0` (Eq. (3.4),
`main.tex`, line 536). -/
@[expose] def IsInviscidBurgersSolution (Ω : Set (ℝ × ℝ)) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧
    DifferentiableAt ℝ (fun z ↦ v z t) x ∧
    deriv (fun s ↦ v x s) t + v x t * deriv (fun z ↦ v z t) x = 0

/-- The `j`-th Riemann invariant expression `σ + (-1)^j k u` (Eq. (3.3), `main.tex`,
lines 517–521); equals `w_1(u, σ) = σ - k u` for `j = 1` and `w_2(u, σ) = σ + k u` for `j = 2`. -/
@[expose] def riemannInvariantJ (k : ℝ) (j : ℕ) (u σ : ℝ) : ℝ :=
  σ + (-1 : ℝ) ^ j * k * u

theorem riemannInvariantJ_def (k : ℝ) (j : ℕ) (u σ : ℝ) :
    riemannInvariantJ k j u σ = σ + (-1 : ℝ) ^ j * k * u :=
  rfl

/-- Stress `σ = (-1)^{j+1} k u + c = -(-1)^j k u + c` on the `c`-level set of the `j`-th Riemann
invariant (`main.tex`, lines 523, 681, 691). -/
@[expose] def levelSetStress (k c : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  (-1 : ℝ) ^ (j + 1) * k * u + c

theorem levelSetStress_def (k c : ℝ) (j : ℕ) (u : ℝ) :
    levelSetStress k c j u = (-1 : ℝ) ^ (j + 1) * k * u + c :=
  rfl

theorem continuous_levelSetStress (k c : ℝ) (j : ℕ) :
    Continuous (levelSetStress k c j) :=
  (continuous_const.mul continuous_id).add continuous_const

/-- Shifted Burgers velocity `v = u - (-1)^{j+1} k = u + (-1)^j k` (Eq. (3.4),
`main.tex`, lines 533, 727). -/
@[expose] def shiftedBurgersVel (k : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  u - (-1 : ℝ) ^ (j + 1) * k

theorem shiftedBurgersVel_def (k : ℝ) (j : ℕ) (u : ℝ) :
    shiftedBurgersVel k j u = u - (-1 : ℝ) ^ (j + 1) * k :=
  rfl

theorem sign_pow_succ_eq_neg (j : ℕ) : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by
  rw [pow_succ]
  ring

theorem sign_pow_sq_eq_one (j : ℕ) : ((-1 : ℝ) ^ j) ^ 2 = 1 := by
  rw [← pow_mul, mul_comm]
  simp [pow_mul]

theorem sign_pow_succ_sq_eq_one (j : ℕ) : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 :=
  sign_pow_sq_eq_one (j + 1)

@[simp]
theorem riemannInvariantJ_one (k u σ : ℝ) :
    riemannInvariantJ k 1 u σ = riemannInvariantOne k (u, σ) := by
  simp only [riemannInvariantJ, riemannInvariantOne_apply, pow_one]
  ring

@[simp]
theorem riemannInvariantJ_two (k u σ : ℝ) :
    riemannInvariantJ k 2 u σ = riemannInvariantTwo k (u, σ) := by
  simp only [riemannInvariantJ, riemannInvariantTwo_apply]
  ring

/-- A pair `(u, σ)` lies on the level set `riemannInvariantJ k j u σ = c` if and only if
`σ = levelSetStress k c j u` (Eq. (3.3), `main.tex`, lines 518–523). -/
theorem riemannInvariantJ_eq_iff_levelSetStress (k c : ℝ) (j : ℕ) (u σ : ℝ) :
    riemannInvariantJ k j u σ = c ↔ σ = levelSetStress k c j u := by
  rw [riemannInvariantJ, levelSetStress, sign_pow_succ_eq_neg]
  constructor <;> intro h <;> linarith

@[simp]
theorem shiftedBurgersVel_eq_add_sign (k : ℝ) (j : ℕ) (u : ℝ) :
    shiftedBurgersVel k j u = u + (-1 : ℝ) ^ j * k := by
  rw [shiftedBurgersVel, sign_pow_succ_eq_neg]
  ring

/-- Exact algebraic reduction of the two equations of (1.1) on the `j`-Riemann invariant level set
`σ = (-1)^{j+1} k u + c` (`main.tex`, lines 525–532, 779–782). -/
theorem levelSet_algebraic_reduction (k : ℝ) (j : ℕ) (u ut ux : ℝ) :
    let s := (-1 : ℝ) ^ (j + 1)
    let σt := s * k * ut
    let σx := s * k * ux
    ut + u * ux - σx = ut + (u - s * k) * ux ∧
    σt + u * σx - k ^ 2 * ux = s * k * (ut + (u - s * k) * ux) := by
  dsimp only
  have hsq : ((-1 : ℝ) ^ (j + 1)) ^ 2 = 1 := sign_pow_succ_sq_eq_one j
  refine ⟨by ring, ?_⟩
  calc
    (-1 : ℝ) ^ (j + 1) * k * ut + u * ((-1 : ℝ) ^ (j + 1) * k * ux) - k ^ 2 * ux
        = (-1 : ℝ) ^ (j + 1) * k * (ut + u * ux) -
          ((-1 : ℝ) ^ (j + 1)) ^ 2 * k ^ 2 * ux := by rw [hsq]; ring
    _ = (-1 : ℝ) ^ (j + 1) * k * (ut + (u - (-1 : ℝ) ^ (j + 1) * k) * ux) := by ring

/-- **Inviscid Burgers reduction on a Riemann-invariant level set (Eq. (3.4), `main.tex`,
lines 523–540, 773–783)**: for `σ(x, t) = (-1)^{j+1} k u(x, t) + c`, `(u, σ)` is a classical
solution of system (1.1) on `Ω` if and only if `v(x, t) = u(x, t) - (-1)^{j+1} k` is a classical
solution of `v_t + v v_x = 0` on `Ω`. -/
theorem isClassicalElastodynamicsSolution_levelSet_iff (k c : ℝ) (j : ℕ) {Ω : Set (ℝ × ℝ)}
    {u : ℝ → ℝ → ℝ} :
    IsClassicalElastodynamicsSolution k Ω u (fun x t ↦ levelSetStress k c j (u x t)) ↔
      IsInviscidBurgersSolution Ω (fun x t ↦ shiftedBurgersVel k j (u x t)) := by
  set s := (-1 : ℝ) ^ (j + 1)
  constructor
  · intro hsol x t hxt
    obtain ⟨hut, hux, _, _, heq1, _⟩ := hsol x t hxt
    have hvt : HasDerivAt (fun r ↦ shiftedBurgersVel k j (u x r))
        (deriv (fun r ↦ u x r) t) t :=
      hut.hasDerivAt.sub_const (s * k)
    have hvx : HasDerivAt (fun z ↦ shiftedBurgersVel k j (u z t))
        (deriv (fun z ↦ u z t) x) x :=
      hux.hasDerivAt.sub_const (s * k)
    have hσx : HasDerivAt (fun z ↦ levelSetStress k c j (u z t))
        (s * k * deriv (fun z ↦ u z t) x) x :=
      (hux.hasDerivAt.const_mul (s * k)).add_const c
    refine ⟨hvt.differentiableAt, hvx.differentiableAt, ?_⟩
    rw [hvt.deriv, hvx.deriv]
    rw [hσx.deriv] at heq1
    dsimp [shiftedBurgersVel]
    linarith
  · intro hv x t hxt
    obtain ⟨hvt, hvx, hveq⟩ := hv x t hxt
    have hut : HasDerivAt (fun r ↦ u x r)
        (deriv (fun r ↦ shiftedBurgersVel k j (u x r)) t) t := by
      have h1 := hvt.hasDerivAt.add_const (s * k)
      simpa [shiftedBurgersVel, s] using h1
    have hux : HasDerivAt (fun z ↦ u z t)
        (deriv (fun z ↦ shiftedBurgersVel k j (u z t)) x) x := by
      have h1 := hvx.hasDerivAt.add_const (s * k)
      simpa [shiftedBurgersVel, s] using h1
    have hσt : HasDerivAt (fun r ↦ levelSetStress k c j (u x r))
        (s * k * deriv (fun r ↦ u x r) t) t :=
      (hut.differentiableAt.hasDerivAt.const_mul (s * k)).add_const c
    have hσx : HasDerivAt (fun z ↦ levelSetStress k c j (u z t))
        (s * k * deriv (fun z ↦ u z t) x) x :=
      (hux.differentiableAt.hasDerivAt.const_mul (s * k)).add_const c
    refine ⟨hut.differentiableAt, hux.differentiableAt, hσt.differentiableAt, hσx.differentiableAt,
      ?_, ?_⟩
    · rw [hσx.deriv, hut.deriv, hux.deriv]
      dsimp only [shiftedBurgersVel, s] at hut hux hveq ⊢
      linear_combination hveq
    · rw [hσt.deriv, hσx.deriv]
      have hred := (levelSet_algebraic_reduction k j (u x t)
        (deriv (fun r ↦ u x r) t) (deriv (fun z ↦ u z t) x)).2
      rw [hred, hut.deriv, hux.deriv]
      dsimp only [shiftedBurgersVel, s] at hut hux hveq ⊢
      linear_combination s * k * hveq

/-- **Parabolic Burgers reduction on a Riemann-invariant level set (`main.tex`, lines 691–733)**:
for `σ(x, t) = (-1)^{j+1} k u(x, t) + c`, `(u, σ)` is a classical solution of the parabolic
elastodynamics system (3.1) on an open set `Ω` if and only if `v(x, t) = u(x, t) - (-1)^{j+1} k`
is a classical solution of the viscous Burgers equation `v_t + v v_x = ε v_{xx}` on `Ω`. -/
theorem isParabolicElastodynamicsSolution_levelSet_iff (ε k c : ℝ) (j : ℕ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u : ℝ → ℝ → ℝ} :
    IsParabolicElastodynamicsSolution ε k Ω u (fun x t ↦ levelSetStress k c j (u x t)) ↔
      IsViscousBurgersSolution ε Ω (fun x t ↦ shiftedBurgersVel k j (u x t)) := by
  set s := (-1 : ℝ) ^ (j + 1)
  have hslice_open : ∀ t, IsOpen {z : ℝ | (z, t) ∈ Ω} :=
    fun t ↦ hΩ.preimage (continuous_id.prodMk continuous_const)
  constructor
  · intro hsol x t hxt
    obtain ⟨hut, hux, huxx, _, _, _, heq1, _⟩ := hsol x t hxt
    have hvt : HasDerivAt (fun r ↦ shiftedBurgersVel k j (u x r))
        (deriv (fun r ↦ u x r) t) t :=
      hut.hasDerivAt.sub_const (s * k)
    have hvx_all : ∀ z, (z, t) ∈ Ω →
        deriv (fun w ↦ shiftedBurgersVel k j (u w t)) z = deriv (fun w ↦ u w t) z := by
      intro z hzt
      exact ((hsol z t hzt).2.1.hasDerivAt.sub_const (s * k)).deriv
    have hvx : HasDerivAt (fun z ↦ shiftedBurgersVel k j (u z t))
        (deriv (fun z ↦ u z t) x) x :=
      hux.hasDerivAt.sub_const (s * k)
    have hvxx_eq : (fun z ↦ deriv (fun w ↦ shiftedBurgersVel k j (u w t)) z) =ᶠ[𝓝 x]
        (fun z ↦ deriv (fun w ↦ u w t) z) := by
      filter_upwards [(hslice_open t).mem_nhds hxt] with z hzt
      exact hvx_all z hzt
    have hvxx : HasDerivAt (fun z ↦ deriv (fun w ↦ shiftedBurgersVel k j (u w t)) z)
        (deriv (fun z ↦ deriv (fun w ↦ u w t) z) x) x :=
      huxx.hasDerivAt.congr_of_eventuallyEq hvxx_eq
    have hσx : HasDerivAt (fun z ↦ levelSetStress k c j (u z t))
        (s * k * deriv (fun z ↦ u z t) x) x :=
      (hux.hasDerivAt.const_mul (s * k)).add_const c
    refine ⟨hvt.differentiableAt, hvx.differentiableAt, hvxx.differentiableAt, ?_⟩
    rw [hvt.deriv, hvx.deriv, hvxx.deriv]
    rw [hσx.deriv] at heq1
    dsimp [shiftedBurgersVel]
    linarith
  · intro hv x t hxt
    obtain ⟨hvt, hvx, hvxx, hveq⟩ := hv x t hxt
    have hut : HasDerivAt (fun r ↦ u x r)
        (deriv (fun r ↦ shiftedBurgersVel k j (u x r)) t) t := by
      simpa [shiftedBurgersVel, s] using hvt.hasDerivAt.add_const (s * k)
    have hux_all : ∀ z, (z, t) ∈ Ω →
        deriv (fun w ↦ u w t) z = deriv (fun w ↦ shiftedBurgersVel k j (u w t)) z := by
      intro z hzt
      have hz : HasDerivAt (fun w ↦ u w t)
          (deriv (fun w ↦ shiftedBurgersVel k j (u w t)) z) z := by
        simpa [shiftedBurgersVel, s] using (hv z t hzt).2.1.hasDerivAt.add_const (s * k)
      exact hz.deriv
    have hux : HasDerivAt (fun z ↦ u z t)
        (deriv (fun z ↦ shiftedBurgersVel k j (u z t)) x) x := by
      simpa [shiftedBurgersVel, s] using hvx.hasDerivAt.add_const (s * k)
    have huxx_eq : (fun z ↦ deriv (fun w ↦ u w t) z) =ᶠ[𝓝 x]
        (fun z ↦ deriv (fun w ↦ shiftedBurgersVel k j (u w t)) z) := by
      filter_upwards [(hslice_open t).mem_nhds hxt] with z hzt
      exact hux_all z hzt
    have huxx : HasDerivAt (fun z ↦ deriv (fun w ↦ u w t) z)
        (deriv (fun z ↦ deriv (fun w ↦ shiftedBurgersVel k j (u w t)) z) x) x :=
      hvxx.hasDerivAt.congr_of_eventuallyEq huxx_eq
    have hσt : HasDerivAt (fun r ↦ levelSetStress k c j (u x r))
        (s * k * deriv (fun r ↦ u x r) t) t :=
      (hut.differentiableAt.hasDerivAt.const_mul (s * k)).add_const c
    have hσx_all : ∀ z, (z, t) ∈ Ω →
        deriv (fun w ↦ levelSetStress k c j (u w t)) z = s * k * deriv (fun w ↦ u w t) z := by
      intro z hzt
      have hz : DifferentiableAt ℝ (fun w ↦ u w t) z := by
        have hzv : HasDerivAt (fun w ↦ u w t)
            (deriv (fun w ↦ shiftedBurgersVel k j (u w t)) z) z := by
          simpa [shiftedBurgersVel, s] using (hv z t hzt).2.1.hasDerivAt.add_const (s * k)
        exact hzv.differentiableAt
      exact ((hz.hasDerivAt.const_mul (s * k)).add_const c).deriv
    have hσx : HasDerivAt (fun z ↦ levelSetStress k c j (u z t))
        (s * k * deriv (fun z ↦ u z t) x) x :=
      (hux.differentiableAt.hasDerivAt.const_mul (s * k)).add_const c
    have hσxx_eq : (fun z ↦ deriv (fun w ↦ levelSetStress k c j (u w t)) z) =ᶠ[𝓝 x]
        (fun z ↦ s * k * deriv (fun w ↦ u w t) z) := by
      filter_upwards [(hslice_open t).mem_nhds hxt] with z hzt
      exact hσx_all z hzt
    have hσxx : HasDerivAt (fun z ↦ deriv (fun w ↦ levelSetStress k c j (u w t)) z)
        (s * k * deriv (fun z ↦ deriv (fun w ↦ u w t) z) x) x :=
      (huxx.differentiableAt.hasDerivAt.const_mul (s * k)).congr_of_eventuallyEq hσxx_eq
    refine ⟨hut.differentiableAt, hux.differentiableAt, huxx.differentiableAt,
      hσt.differentiableAt, hσx.differentiableAt, hσxx.differentiableAt, ?_, ?_⟩
    · rw [hσx.deriv, hut.deriv, hux.deriv, huxx.deriv]
      dsimp only [shiftedBurgersVel, s] at hut hux huxx hveq ⊢
      linear_combination hveq
    · rw [hσt.deriv, hσx.deriv, hσxx.deriv]
      have hred := (levelSet_algebraic_reduction k j (u x t)
        (deriv (fun r ↦ u x r) t) (deriv (fun z ↦ u z t) x)).2
      rw [hred, hut.deriv, hux.deriv, huxx.deriv]
      dsimp only [shiftedBurgersVel, s] at hut hux huxx hveq ⊢
      linear_combination s * k * hveq

/-- Concrete non-degenerate rational wave witness for `IsViscousBurgersSolution` and
`IsParabolicElastodynamicsSolution`. -/
theorem isParabolicElastodynamicsSolution_rationalWave (ε k c : ℝ) (j : ℕ) :
    let u : ℝ → ℝ → ℝ := fun x _t ↦ -2 * ε / (x + 1) + (-1 : ℝ) ^ (j + 1) * k
    IsParabolicElastodynamicsSolution ε k quarterPlane u
      (fun x t ↦ levelSetStress k c j (u x t)) := by
  have hopen : IsOpen quarterPlane :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)
  rw [isParabolicElastodynamicsSolution_levelSet_iff ε k c j hopen]
  have hshift :
      (fun x t : ℝ ↦ shiftedBurgersVel k j (-2 * ε / (x + 1) + (-1 : ℝ) ^ (j + 1) * k)) =
      fun x _t : ℝ ↦ -2 * ε / (x + 1) := by
    ext x t
    simp [shiftedBurgersVel]
  rw [hshift]
  intro x t ⟨hx, _⟩
  have hx1_pos : 0 < x + 1 := by linarith
  have hvt : HasDerivAt (fun _s : ℝ ↦ -2 * ε / (x + 1)) 0 t := hasDerivAt_const t _
  have hvx_at : ∀ z > (-1 : ℝ),
      HasDerivAt (fun w : ℝ ↦ -2 * ε / (w + 1)) (2 * ε / (z + 1) ^ 2) z := by
    intro z hz
    have hne : z + 1 ≠ 0 := by linarith
    have h1 : HasDerivAt (fun w : ℝ ↦ (w + 1)⁻¹) (-(1 / (z + 1) ^ 2)) z := by
      have hc := (hasDerivAt_inv hne).comp z ((hasDerivAt_id' z).add_const 1)
      simpa [Function.comp_def] using hc
    have hm := h1.const_mul (-2 * ε)
    have hfun : (fun w : ℝ ↦ -2 * ε * (w + 1)⁻¹) = fun w : ℝ ↦ -2 * ε / (w + 1) := by
      ext w; ring
    rw [hfun] at hm
    convert hm using 1
    ring
  have hvx := hvx_at x (by linarith)
  have hvxx_eq : (fun z ↦ deriv (fun w : ℝ ↦ -2 * ε / (w + 1)) z) =ᶠ[𝓝 x]
      (fun z ↦ 2 * ε / (z + 1) ^ 2) := by
    filter_upwards [Ioi_mem_nhds (by linarith : (-1 : ℝ) < x)] with z hz
    exact (hvx_at z hz).deriv
  have hvxx_raw : HasDerivAt (fun z : ℝ ↦ 2 * ε / (z + 1) ^ 2)
      (-4 * ε / (x + 1) ^ 3) x := by
    have hne : (x + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hx1_pos.ne'
    have hpow : HasDerivAt (fun z : ℝ ↦ (z + 1) ^ 2) (2 * (x + 1)) x := by
      have hc := (hasDerivAt_pow 2 (x + 1)).comp x ((hasDerivAt_id' x).add_const 1)
      simpa [Function.comp_def] using hc
    have hinv : HasDerivAt (fun z : ℝ ↦ ((z + 1) ^ 2)⁻¹)
        (-(2 * (x + 1)) / ((x + 1) ^ 2) ^ 2) x := by
      have hc := (hasDerivAt_inv hne).comp x hpow
      convert (by simpa [Function.comp_def] using hc : HasDerivAt _ _ x) using 1
      ring
    have hm := hinv.const_mul (2 * ε)
    have hfun : (fun z : ℝ ↦ 2 * ε * ((z + 1) ^ 2)⁻¹) = fun z : ℝ ↦ 2 * ε / (z + 1) ^ 2 := by
      ext z; ring
    rw [hfun] at hm
    convert hm using 1
    have hxne : x + 1 ≠ 0 := hx1_pos.ne'
    field_simp [hxne]
    ring
  have hvxx := hvxx_raw.congr_of_eventuallyEq hvxx_eq
  refine ⟨hvt.differentiableAt, hvx.differentiableAt, hvxx.differentiableAt, ?_⟩
  rw [hvt.deriv, hvx.deriv, hvxx.deriv]
  have hxne : x + 1 ≠ 0 := hx1_pos.ne'
  field_simp [hxne]
  ring

/-! ### 3.2 Path functional `J` and actions `A`, `B` (Eqs. (3.5)–(3.10)) -/

/-- Positive part `r^+ = max(r, 0)` (`main.tex`, line 834). -/
@[expose] def posPart (r : ℝ) : ℝ :=
  max r 0

theorem posPart_def (r : ℝ) : posPart r = max r 0 :=
  rfl

@[simp]
theorem posPart_nonneg (r : ℝ) : 0 ≤ posPart r :=
  le_max_right r 0

@[simp]
theorem posPart_of_nonpos {r : ℝ} (hr : r ≤ 0) : posPart r = 0 :=
  max_eq_right hr

@[simp]
theorem posPart_of_nonneg {r : ℝ} (hr : 0 ≤ r) : posPart r = r :=
  max_eq_left hr

theorem posPart_lipschitz : LipschitzWith 1 posPart := by
  unfold posPart
  simpa using LipschitzWith.id.max (LipschitzWith.const 0)

/-- Boundary energy density `((u_b(s) + (-1)^j k)^+)^2 / 2` appearing in `J(β)` (Eq. (3.5),
`main.tex`, lines 566–567, 596). -/
@[expose] def boundaryEnergyDensity (k : ℝ) (j : ℕ) (u_b : ℝ → ℝ) (s : ℝ) : ℝ :=
  (posPart (u_b s + (-1 : ℝ) ^ j * k)) ^ 2 / 2

theorem boundaryEnergyDensity_def (k : ℝ) (j : ℕ) (u_b : ℝ → ℝ) (s : ℝ) :
    boundaryEnergyDensity k j u_b s = (posPart (u_b s + (-1 : ℝ) ^ j * k)) ^ 2 / 2 :=
  rfl

theorem boundaryEnergyDensity_nonneg (k : ℝ) (j : ℕ) (u_b : ℝ → ℝ) (s : ℝ) :
    0 ≤ boundaryEnergyDensity k j u_b s := by
  unfold boundaryEnergyDensity
  positivity

theorem continuous_boundaryEnergyDensity {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ} (hub : Continuous u_b) :
    Continuous (boundaryEnergyDensity k j u_b) := by
  unfold boundaryEnergyDensity
  exact ((posPart_lipschitz.continuous.comp (hub.add continuous_const)).pow 2).div_const 2

theorem intervalIntegrable_boundaryEnergyDensity {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) (a b : ℝ) :
    IntervalIntegrable (boundaryEnergyDensity k j u_b) volume a b :=
  (continuous_boundaryEnergyDensity hub).intervalIntegrable a b

/-- Straight-line path `β_0(s) = y + (x - y) (s / t)` connecting `(y, 0)` to `(x, t)`
(`main.tex`, lines 575–582). -/
@[expose] def straightPath (x y t s : ℝ) : ℝ :=
  y + (x - y) * (s / t)

/-- Interior quadratic action `A(x, y, t) = (x - y)^2 / (2 t)` (Eq. (3.6), `main.tex`,
line 581). -/
@[expose] def interiorAction (x y t : ℝ) : ℝ :=
  (x - y) ^ 2 / (2 * t)

theorem interiorAction_def (x y t : ℝ) :
    interiorAction x y t = (x - y) ^ 2 / (2 * t) :=
  rfl

/-- Evaluation of the path functional `J(β_0)` (Eqs. (3.5)–(3.6), `main.tex`,
lines 565–583): for `x > 0, y > 0, t > 0`, `straightPath x y t` stays strictly in `{z > 0}` on
`[0, t]` and its kinetic integral `(1/2) ∫_0^t (β_0'(s))^2 ds` equals `interiorAction x y t`. -/
theorem straightPath_kinetic_integral_eq_interiorAction {x y t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (ht : 0 < t) :
    straightPath x y t 0 = y ∧
    straightPath x y t t = x ∧
    (∀ s ∈ Icc 0 t, 0 < straightPath x y t s) ∧
    (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, (deriv (straightPath x y t) s) ^ 2) =
      interiorAction x y t := by
  have ht_ne : t ≠ 0 := ht.ne'
  refine ⟨by simp [straightPath], ?_, ?_, ?_⟩
  · simp [straightPath, div_self ht_ne]
  · intro s ⟨hs0, hst⟩
    have hθ0 : 0 ≤ s / t := div_nonneg hs0 ht.le
    have hθ1 : s / t ≤ 1 := (div_le_one ht).mpr hst
    have hcomb : straightPath x y t s = (1 - s / t) * y + (s / t) * x := by
      unfold straightPath; ring
    rw [hcomb]
    rcases eq_or_lt_of_le hθ0 with h0 | hpos
    · rw [← h0]; linarith
    · have h1 : 0 ≤ (1 - s / t) * y := mul_nonneg (by linarith) hy.le
      have h2 : 0 < (s / t) * x := mul_pos hpos hx
      linarith
  · have hder : ∀ s : ℝ, deriv (straightPath x y t) s = (x - y) / t := by
      intro s
      have h1 : HasDerivAt (fun r : ℝ ↦ y + (x - y) * (r / t)) ((x - y) * (1 / t)) s :=
        (((hasDerivAt_id' s).div_const t).const_mul (x - y)).const_add y
      have h2 : (x - y) * (1 / t) = (x - y) / t := by ring
      rw [h2] at h1
      exact h1.deriv
    simp_rw [hder]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, interiorAction]
    field_simp [ht_ne]

/-- Three-segment piecewise linear boundary-visiting path `β ∈ C^*(x, y, t)` connecting
`(y, 0) → (0, τ_1) → (0, τ_2) → (x, t)` (`main.tex`, lines 584–599). -/
@[expose] def threePieceBoundaryPath (x y t τ₁ τ₂ s : ℝ) : ℝ :=
  if s ≤ τ₁ then y * (1 - s / τ₁)
  else if s ≤ τ₂ then 0
  else x * ((s - τ₂) / (t - τ₂))

/-- Three-piece boundary path action `J(x, y, t, τ_1, τ_2)` (Eq. (3.7) and lines 601–604 of
`main.tex`). When `y = 0` and `τ_1 = 0`, `0^2 / (2 * 0) = 0`, matching lines 601–604, while
`admissibleBoundaryTimes` requires `0 < τ_1` whenever `0 < y`. -/
@[expose] def boundaryPathAction (k : ℝ) (j : ℕ) (u_b : ℝ → ℝ) (x y t τ₁ τ₂ : ℝ) : ℝ :=
  -(∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) +
    y ^ 2 / (2 * τ₁) + x ^ 2 / (2 * (t - τ₂))

theorem boundaryPathAction_def (k : ℝ) (j : ℕ) (u_b : ℝ → ℝ) (x y t τ₁ τ₂ : ℝ) :
    boundaryPathAction k j u_b x y t τ₁ τ₂ =
      -(∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) +
        y ^ 2 / (2 * τ₁) + x ^ 2 / (2 * (t - τ₂)) :=
  rfl

/-- Verification of equation (3.7) (`main.tex`, lines 584–599) from equation
(3.5): for `0 < τ_1 ≤ τ_2 < t`, the sum of the boundary integral on `[τ_1, τ_2]` and the
two interior kinetic integrals on `[0, τ_1]` and `[τ_2, t]` of `threePieceBoundaryPath` equals
`boundaryPathAction k j u_b x y t τ_1 τ_2`. -/
theorem threePieceBoundaryPath_action_eq {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) {x y t τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ₁₂ : τ₁ ≤ τ₂) (hτ₂ : τ₂ < t) :
    threePieceBoundaryPath x y t τ₁ τ₂ 0 = y ∧
    threePieceBoundaryPath x y t τ₁ τ₂ t = x ∧
    (∀ s ∈ Icc τ₁ τ₂, threePieceBoundaryPath x y t τ₁ τ₂ s = 0) ∧
    (-(∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) +
      (1 / 2 : ℝ) * (∫ _s in (0 : ℝ)..τ₁, (-y / τ₁) ^ 2) +
      (1 / 2 : ℝ) * (∫ _s in τ₂..t, (x / (t - τ₂)) ^ 2) =
      boundaryPathAction k j u_b x y t τ₁ τ₂ ∧
      IntervalIntegrable (boundaryEnergyDensity k j u_b) volume τ₁ τ₂) := by
  have hτ₁_ne : τ₁ ≠ 0 := hτ₁.ne'
  have htτ₂_pos : 0 < t - τ₂ := sub_pos.mpr hτ₂
  have htτ₂_ne : t - τ₂ ≠ 0 := htτ₂_pos.ne'
  refine ⟨?_, ?_, ?_, ?_, intervalIntegrable_boundaryEnergyDensity hub τ₁ τ₂⟩
  · simp [threePieceBoundaryPath, hτ₁.le]
  · have hn1 : ¬ t ≤ τ₁ := not_le.mpr (lt_of_le_of_lt hτ₁₂ hτ₂)
    have hn2 : ¬ t ≤ τ₂ := not_le.mpr hτ₂
    simp [threePieceBoundaryPath, hn1, hn2, div_self htτ₂_ne]
  · intro s ⟨hs1, hs2⟩
    rcases eq_or_lt_of_le hs1 with rfl | hlt1
    · simp [threePieceBoundaryPath, div_self hτ₁_ne]
    · simp [threePieceBoundaryPath, not_le.mpr hlt1, hs2]
  · rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
      smul_eq_mul, smul_eq_mul, sub_zero, boundaryPathAction]
    field_simp [hτ₁_ne, htτ₂_ne]

/-- Closed-at-diagonal admissible boundary-time set `C^*(x, y, t)` (`main.tex`, lines 584–605, 915):
`0 ≤ τ_1 ≤ τ_2 < t`, with `0 < τ_1` required whenever `y > 0`. -/
@[expose] def admissibleBoundaryTimes (y t : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < t ∧ (0 < y → 0 < p.1)}

theorem admissibleBoundaryTimes_def (y t : ℝ) :
    admissibleBoundaryTimes y t =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < t ∧ (0 < y → 0 < p.1)} :=
  rfl

/-- Strict open simplex of boundary times `{0 ≤ τ_1 < τ_2 < t}` printed literally in equation (3.8)
(Eq. (3.8), `main.tex`, line 611) together with `0 < y → 0 < τ_1`. -/
@[expose] def strictBoundaryTimes (y t : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 < t ∧ (0 < y → 0 < p.1)}

theorem strictBoundaryTimes_subset_admissible (y t : ℝ) :
    strictBoundaryTimes y t ⊆ admissibleBoundaryTimes y t :=
  fun _ ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2.le, h3, h4⟩

/-- Explicit `#4821` nonemptiness guard for `strictBoundaryTimes y t` (`t > 0`). -/
theorem strictBoundaryTimes_nonempty (y : ℝ) {t : ℝ} (ht : 0 < t) :
    (strictBoundaryTimes y t).Nonempty :=
  ⟨(t / 3, 2 * t / 3), by positivity, by linarith, by linarith, fun _ ↦ by positivity⟩

/-- Explicit `#4821` nonemptiness guard for `admissibleBoundaryTimes y t` (`t > 0`). -/
theorem admissibleBoundaryTimes_nonempty (y : ℝ) {t : ℝ} (ht : 0 < t) :
    (admissibleBoundaryTimes y t).Nonempty :=
  (strictBoundaryTimes_nonempty y ht).mono (strictBoundaryTimes_subset_admissible y t)

/-- Explicit lower bound for `boundaryPathAction` on `admissibleBoundaryTimes y t`. -/
theorem boundaryPathAction_ge_of_bound {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ} (hub : Continuous u_b)
    {x y t C_b : ℝ} (hy : 0 ≤ y) (ht : 0 < t)
    (hCb : ∀ s ∈ Icc 0 t, boundaryEnergyDensity k j u_b s ≤ C_b)
    {τ₁ τ₂ : ℝ} (hp : (τ₁, τ₂) ∈ admissibleBoundaryTimes y t) :
    -C_b * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t) ≤
      boundaryPathAction k j u_b x y t τ₁ τ₂ := by
  obtain ⟨hτ₁0, hτ₁₂, hτ₂t, hypos⟩ := hp
  have hCb0 : 0 ≤ C_b := le_trans (boundaryEnergyDensity_nonneg k j u_b 0)
    (hCb 0 ⟨le_refl 0, ht.le⟩)
  have hint_le : (∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) ≤ C_b * t := by
    have h1 : (∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) ≤ ∫ _ in τ₁..τ₂, C_b := by
      refine intervalIntegral.integral_mono_on hτ₁₂
        (intervalIntegrable_boundaryEnergyDensity hub τ₁ τ₂) intervalIntegrable_const ?_
      intro s ⟨hs1, hs2⟩
      exact hCb s ⟨by linarith, by linarith⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    nlinarith
  have hy_term : y ^ 2 / (2 * t) ≤ y ^ 2 / (2 * τ₁) := by
    rcases eq_or_lt_of_le hy with rfl | hygt
    · simp
    · have hτ₁_pos : 0 < τ₁ := hypos hygt
      exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by linarith)
  have hx_term : x ^ 2 / (2 * t) ≤ x ^ 2 / (2 * (t - τ₂)) := by
    have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  unfold boundaryPathAction
  linarith

/-- Explicit `#4821` `BddBelow` guard for `boundaryPathAction` on `admissibleBoundaryTimes y t`. -/
theorem bddBelow_boundaryPathAction_admissible {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) (x : ℝ) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    BddBelow ((fun p : ℝ × ℝ ↦ boundaryPathAction k j u_b x y t p.1 p.2) ''
      admissibleBoundaryTimes y t) := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (continuous_boundaryEnergyDensity hub).continuousOn
  refine ⟨-boundaryEnergyDensity k j u_b s₀ * t + y ^ 2 / (2 * t) + x ^ 2 / (2 * t), ?_⟩
  rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
  exact boundaryPathAction_ge_of_bound hub hy ht (fun s hs ↦ hs₀ hs) hp

/-- Explicit `#4821` `BddBelow` guard for `boundaryPathAction` on `strictBoundaryTimes y t`. -/
theorem bddBelow_boundaryPathAction_strict {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) (x : ℝ) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    BddBelow ((fun p : ℝ × ℝ ↦ boundaryPathAction k j u_b x y t p.1 p.2) ''
      strictBoundaryTimes y t) :=
  (bddBelow_boundaryPathAction_admissible hub x hy ht).mono
    (image_mono (strictBoundaryTimes_subset_admissible y t))

/-- Minimum boundary action `B(x, y, t)` (Eq. (3.8), `main.tex`, lines 609–614). -/
@[expose] def boundaryMinAction (k : ℝ) (j : ℕ) (u_b : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ ↦ boundaryPathAction k j u_b x y t p.1 p.2) ''
    admissibleBoundaryTimes y t)

/-- Combined minimum path action `Q(x, y, t) = min(A(x, y, t), B(x, y, t))` (Eq. (3.9),
`main.tex`, lines 618–622). -/
@[expose] def combinedAction (k : ℝ) (j : ℕ) (u_b : ℝ → ℝ) (x y t : ℝ) : ℝ :=
  min (interiorAction x y t) (boundaryMinAction k j u_b x y t)

theorem combinedAction_def (k : ℝ) (j : ℕ) (u_b : ℝ → ℝ) (x y t : ℝ) :
    combinedAction k j u_b x y t =
      min (interiorAction x y t) (boundaryMinAction k j u_b x y t) :=
  rfl

/-- Initial antiderivative potential `U_0(y) = ∫_0^y u_0(z) dz + (-1)^j k y` (`main.tex`,
line 632). -/
@[expose] def initialPotential (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (y : ℝ) : ℝ :=
  (∫ z in (0 : ℝ)..y, u₀ z) + (-1 : ℝ) ^ j * k * y

theorem initialPotential_def (k : ℝ) (j : ℕ) (u₀ : ℝ → ℝ) (y : ℝ) :
    initialPotential k j u₀ y = (∫ z in (0 : ℝ)..y, u₀ z) + (-1 : ℝ) ^ j * k * y :=
  rfl

/-- Value function `U(x, t) = inf_{y ≥ 0} (Q(x, y, t) + U_0(y))` (Eq. (3.10), `main.tex`,
lines 626–628). -/
@[expose] def variationalPotential (k : ℝ) (j : ℕ) (u₀ u_b : ℝ → ℝ) (x t : ℝ) : ℝ :=
  sInf ((fun y : ℝ ↦ combinedAction k j u_b x y t + initialPotential k j u₀ y) '' Ici 0)

/-! ### 3.3 Strict vs. closed boundary times and attainment of `B(x, y, t)` -/

/-- Equivalence of `sInf` over strict boundary times `0 ≤ τ_1 < τ_2 < t` and closed admissible
boundary times `0 ≤ τ_1 ≤ τ_2 < t`. -/
theorem sInf_strictBoundaryTimes_eq_boundaryMinAction {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) (x : ℝ) {y t : ℝ} (hy : 0 ≤ y) (ht : 0 < t) :
    sInf ((fun p : ℝ × ℝ ↦ boundaryPathAction k j u_b x y t p.1 p.2) ''
      strictBoundaryTimes y t) = boundaryMinAction k j u_b x y t := by
  apply le_antisymm
  · refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
    rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
    obtain ⟨hτ₁0, hτ₁₂, hτ₂t, hypos⟩ := hp
    dsimp only at hτ₁0 hτ₁₂ hτ₂t hypos
    rcases lt_or_eq_of_le hτ₁₂ with hlt | rfl
    · exact csInf_le (bddBelow_boundaryPathAction_strict hub x hy ht)
        ⟨(τ₁, τ₂), ⟨hτ₁0, hlt, hτ₂t, hypos⟩, rfl⟩
    · have hcont : ContinuousWithinAt
          (fun s : ℝ ↦ boundaryPathAction k j u_b x y t τ₁ s) (Ioo τ₁ t) τ₁ := by
        unfold boundaryPathAction
        have hF : Continuous (fun s : ℝ ↦ ∫ r in τ₁..s, boundaryEnergyDensity k j u_b r) :=
          continuous_iff_continuousAt.mpr fun s ↦
            ((continuous_boundaryEnergyDensity (k := k) (j := j)
              hub).integral_hasStrictDerivAt τ₁ s).hasDerivAt.continuousAt
        have hden : ContinuousAt (fun s : ℝ ↦ x ^ 2 / (2 * (t - s))) τ₁ := by
          refine ContinuousAt.div continuousAt_const
            (continuousAt_const.mul (continuousAt_const.sub continuousAt_id)) ?_
          linarith
        exact ((hF.continuousAt.neg.add continuousAt_const).add hden).continuousWithinAt
      have hlim : Tendsto (fun s : ℝ ↦ boundaryPathAction k j u_b x y t τ₁ s)
          (𝓝[>] τ₁) (𝓝 (boundaryPathAction k j u_b x y t τ₁ τ₁)) := by
        have hnhds : 𝓝[Ioo τ₁ t] τ₁ = 𝓝[>] τ₁ := nhdsWithin_Ioo_eq_nhdsGT hτ₂t
        rwa [← hnhds]
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT hτ₂t] with s ⟨hs1, hs2⟩
      exact csInf_le (bddBelow_boundaryPathAction_strict hub x hy ht)
        ⟨(τ₁, s), ⟨hτ₁0, hs1, hs2, hypos⟩, rfl⟩
  · exact csInf_le_csInf (bddBelow_boundaryPathAction_admissible hub x hy ht)
      ((strictBoundaryTimes_nonempty y ht).image _)
      (image_mono (strictBoundaryTimes_subset_admissible y t))

/-- **Counterexample to attainment on the strict open simplex `0 ≤ τ_1 < τ_2 < t` printed in
equation (3.8) (`main.tex`, line 611)**: for `k = 1, j = 1, u_b ≡ 0` (so `u_b(s) - k = -1 ≤ 0`)
and `x = 1, y = 0, t = 1`, no point in `strictBoundaryTimes 0 1` achieves the minimum. -/
theorem not_exists_isMinOn_strictBoundaryTimes :
    let u_b : ℝ → ℝ := fun _ ↦ 0
    ¬ ∃ p ∈ strictBoundaryTimes 0 1,
      IsMinOn (fun q : ℝ × ℝ ↦ boundaryPathAction 1 1 u_b 1 0 1 q.1 q.2)
        (strictBoundaryTimes 0 1) p := by
  intro u_b ⟨⟨τ₁, τ₂⟩, hp_mem, hmin⟩
  obtain ⟨hτ₁0, hτ₁₂, hτ₂1, _⟩ := hp_mem
  dsimp only at hτ₁0 hτ₁₂ hτ₂1
  have hd0 : ∀ s : ℝ, boundaryEnergyDensity 1 1 u_b s = 0 := by
    intro s
    have hle : u_b s + (-1 : ℝ) ^ 1 * 1 ≤ 0 := by dsimp [u_b]; norm_num
    unfold boundaryEnergyDensity
    rw [posPart_of_nonpos hle]
    norm_num
  set τ₂' := τ₂ / 2
  have hp' : (0, τ₂') ∈ strictBoundaryTimes 0 1 := by
    refine ⟨le_refl 0, ?_, ?_, fun h ↦ (lt_irrefl 0 h).elim⟩
    · dsimp [τ₂']; linarith
    · dsimp [τ₂']; linarith
  have hle : boundaryPathAction 1 1 u_b 1 0 1 τ₁ τ₂ ≤
      boundaryPathAction 1 1 u_b 1 0 1 0 τ₂' := hmin hp'
  simp only [boundaryPathAction, hd0, intervalIntegral.integral_zero, neg_zero,
    zero_pow two_ne_zero, zero_div, add_zero, zero_add] at hle
  have h1 : 0 < 2 * (1 - τ₂) := by linarith
  have hlt : (1 : ℝ) ^ 2 / (2 * (1 - τ₂')) < 1 ^ 2 / (2 * (1 - τ₂)) := by
    refine div_lt_div_of_pos_left (by norm_num) h1 ?_
    dsimp [τ₂']
    linarith
  linarith

/-- **Attainment of `B(x, y, t)` on `admissibleBoundaryTimes y t` (Eq. (3.8), `main.tex`,
lines 606–615)**: for every `x > 0`, `y ≥ 0`, `t > 0`, and continuous `u_b`, there exists
`(τ_1, τ_2) ∈ admissibleBoundaryTimes y t` achieving `boundaryMinAction k j u_b x y t`. Moreover,
when `y = 0`, one may take `τ_1 = 0`. -/
theorem exists_minimizer_boundaryMinAction {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) {x y t : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 < t) :
    ∃ τ₁ τ₂ : ℝ, (τ₁, τ₂) ∈ admissibleBoundaryTimes y t ∧
      (y = 0 → τ₁ = 0) ∧
      boundaryPathAction k j u_b x y t τ₁ τ₂ = boundaryMinAction k j u_b x y t := by
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ht.le)
    (continuous_boundaryEnergyDensity hub).continuousOn
  set C_b := boundaryEnergyDensity k j u_b s₀
  have hCb0 : 0 ≤ C_b := le_trans (boundaryEnergyDensity_nonneg k j u_b 0)
    (hs₀ ⟨le_refl 0, ht.le⟩)
  have hF_cont : Continuous (fun p : ℝ × ℝ ↦
      ∫ s in p.1..p.2, boundaryEnergyDensity k j u_b s) := by
    have hprim : Continuous (fun z : ℝ ↦ ∫ s in (0 : ℝ)..z, boundaryEnergyDensity k j u_b s) :=
      continuous_iff_continuousAt.mpr fun z ↦
        ((continuous_boundaryEnergyDensity (k := k) (j := j)
          hub).integral_hasStrictDerivAt 0 z).hasDerivAt.continuousAt
    have heq : (fun p : ℝ × ℝ ↦ ∫ s in p.1..p.2, boundaryEnergyDensity k j u_b s) =
        fun p : ℝ × ℝ ↦ (∫ s in (0 : ℝ)..p.2, boundaryEnergyDensity k j u_b s) -
          (∫ s in (0 : ℝ)..p.1, boundaryEnergyDensity k j u_b s) := by
      ext ⟨a, b⟩
      rw [eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_boundaryEnergyDensity hub 0 a)
        (intervalIntegrable_boundaryEnergyDensity hub a b)]
    rw [heq]
    exact (hprim.comp continuous_snd).sub (hprim.comp continuous_fst)
  rcases eq_or_lt_of_le hy with rfl | hypos
  · set V₀ := boundaryPathAction k j u_b x 0 t 0 0
    set δ := min (t / 2) (x ^ 2 / (2 * (|V₀| + C_b * t + 1)))
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hδ_lt : t - δ < t := by linarith
    have h0_le : 0 ≤ t - δ := by
      have h1 : δ ≤ t / 2 := min_le_left _ _
      linarith
    have hcont0 : ContinuousOn (fun τ₂ ↦ boundaryPathAction k j u_b x 0 t 0 τ₂)
        (Icc 0 (t - δ)) := by
      unfold boundaryPathAction
      have h1 : ContinuousOn
          (fun τ₂ : ℝ ↦ -(∫ s in (0 : ℝ)..τ₂, boundaryEnergyDensity k j u_b s))
          (Icc 0 (t - δ)) :=
        (hF_cont.comp (continuous_const.prodMk continuous_id)).neg.continuousOn
      have h2 : ContinuousOn
          (fun τ₂ : ℝ ↦ (0 : ℝ) ^ 2 / (2 * 0) + x ^ 2 / (2 * (t - τ₂))) (Icc 0 (t - δ)) := by
        refine continuousOn_const.add (continuousOn_const.div
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)) ?_)
        intro τ₂ ⟨_, h2⟩
        linarith
      simpa [add_assoc] using h1.fun_add h2
    obtain ⟨τ₂_star, hτ₂_mem, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr h0_le) hcont0
    have hmem_adm : (0, τ₂_star) ∈ admissibleBoundaryTimes 0 t :=
      ⟨le_refl 0, hτ₂_mem.1, lt_of_le_of_lt hτ₂_mem.2 hδ_lt, fun h ↦ (lt_irrefl 0 h).elim⟩
    refine ⟨0, τ₂_star, hmem_adm, fun _ ↦ rfl, le_antisymm ?_ ?_⟩
    · refine le_csInf ((admissibleBoundaryTimes_nonempty 0 ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, hp_0, rfl⟩
      obtain ⟨hτ₁0, hτ₁₂, hτ₂t, _⟩ := hp_0
      dsimp only at hτ₁0 hτ₁₂ hτ₂t ⊢
      have hdom0 : boundaryPathAction k j u_b x 0 t 0 τ₂ ≤
          boundaryPathAction k j u_b x 0 t τ₁ τ₂ := by
        unfold boundaryPathAction
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub 0 τ₁)
          (intervalIntegrable_boundaryEnergyDensity (k := k) (j := j) hub τ₁ τ₂)
        have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..τ₁, boundaryEnergyDensity k j u_b s :=
          intervalIntegral.integral_nonneg hτ₁0
            (fun s _ ↦ boundaryEnergyDensity_nonneg k j u_b s)
        simp only [zero_pow two_ne_zero, zero_div]
        linarith
      by_cases hle : τ₂ ≤ t - δ
      · exact le_trans (hmin ⟨by linarith, hle⟩) hdom0
      · have hgt : t - δ < τ₂ := not_le.mp hle
        have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
        have hδ_le2 : δ ≤ x ^ 2 / (2 * (|V₀| + C_b * t + 1)) := min_le_right _ _
        have hx_big : |V₀| + C_b * t + 1 < x ^ 2 / (2 * (t - τ₂)) := by
          have h2 : 2 * δ * (|V₀| + C_b * t + 1) ≤ x ^ 2 := by
            have hpos_den : 0 < 2 * (|V₀| + C_b * t + 1) := by positivity
            have := (le_div_iff₀ hpos_den).mp hδ_le2
            linarith
          have hpos_den2 : 0 < 2 * (t - τ₂) := by positivity
          rw [lt_div_iff₀ hpos_den2]
          have hpos_f : 0 < |V₀| + C_b * t + 1 := by positivity
          nlinarith
        have hint_le : (∫ s in (0 : ℝ)..τ₂, boundaryEnergyDensity k j u_b s) ≤ C_b * t := by
          have h1 : (∫ s in (0 : ℝ)..τ₂, boundaryEnergyDensity k j u_b s) ≤
              ∫ _ in (0 : ℝ)..τ₂, C_b :=
            intervalIntegral.integral_mono_on (by linarith)
              (intervalIntegrable_boundaryEnergyDensity hub 0 τ₂) intervalIntegrable_const
              (fun s ⟨hs1, hs2⟩ ↦ hs₀ ⟨hs1, by linarith⟩)
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
          nlinarith
        have hstar_le_V0 : boundaryPathAction k j u_b x 0 t 0 τ₂_star ≤ V₀ :=
          hmin ⟨le_refl 0, h0_le⟩
        have hV0_le_abs : V₀ ≤ |V₀| := le_abs_self V₀
        have hlow : V₀ < boundaryPathAction k j u_b x 0 t 0 τ₂ := by
          unfold boundaryPathAction
          simp only [zero_pow two_ne_zero, zero_div, add_zero]
          linarith
        linarith
    · exact csInf_le (bddBelow_boundaryPathAction_admissible hub x hy ht)
        ⟨(0, τ₂_star), hmem_adm, rfl⟩
  · set p₀ : ℝ × ℝ := (t / 3, 2 * t / 3)
    set V₀ := boundaryPathAction k j u_b x y t p₀.1 p₀.2
    set M_top := |V₀| + C_b * t + 1
    have hM_pos : 0 < M_top := by dsimp [M_top]; positivity
    set δ₁ := min (t / 3) (y ^ 2 / (2 * M_top))
    set δ₂ := min (t / 3) (x ^ 2 / (2 * M_top))
    have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
    have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
    set K : Set (ℝ × ℝ) := {p : ℝ × ℝ | δ₁ ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ t - δ₂}
    have hK_sub : K ⊆ (Icc δ₁ (t - δ₂)) ×ˢ (Icc δ₁ (t - δ₂)) := by
      rintro ⟨a, b⟩ ⟨ha, hab, hb⟩
      exact ⟨⟨ha, by linarith⟩, ⟨by linarith, hb⟩⟩
    have hK_closed : IsClosed K := by
      have h1 : IsClosed {p : ℝ × ℝ | δ₁ ≤ p.1} := isClosed_le continuous_const continuous_fst
      have h2 : IsClosed {p : ℝ × ℝ | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd
      have h3 : IsClosed {p : ℝ × ℝ | p.2 ≤ t - δ₂} :=
        isClosed_le continuous_snd continuous_const
      exact h1.inter (h2.inter h3)
    have hK_comp : IsCompact K :=
      (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
    have hp₀_K : p₀ ∈ K := by
      refine ⟨min_le_left _ _, by dsimp [p₀]; linarith, ?_⟩
      dsimp [p₀]
      have : δ₂ ≤ t / 3 := min_le_left _ _
      linarith
    have hcontK : ContinuousOn
        (fun p : ℝ × ℝ ↦ boundaryPathAction k j u_b x y t p.1 p.2) K := by
      unfold boundaryPathAction
      have h1 : ContinuousOn
          (fun p : ℝ × ℝ ↦ -(∫ s in p.1..p.2, boundaryEnergyDensity k j u_b s)) K :=
        hF_cont.neg.continuousOn
      have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ y ^ 2 / (2 * p.1)) K := by
        refine continuousOn_const.div (continuousOn_const.mul continuousOn_fst) ?_
        rintro ⟨a, b⟩ ⟨ha, _, _⟩
        linarith
      have h3 : ContinuousOn (fun p : ℝ × ℝ ↦ x ^ 2 / (2 * (t - p.2))) K := by
        refine continuousOn_const.div
          (continuousOn_const.mul (continuousOn_const.sub continuousOn_snd)) ?_
        rintro ⟨a, b⟩ ⟨_, _, hb⟩
        linarith
      exact (h1.fun_add h2).fun_add h3
    obtain ⟨⟨τ₁_s, τ₂_s⟩, hp_K, hmin⟩ := hK_comp.exists_isMinOn ⟨p₀, hp₀_K⟩ hcontK
    have hp_adm : (τ₁_s, τ₂_s) ∈ admissibleBoundaryTimes y t := by
      obtain ⟨h1, h2, h3⟩ := hp_K
      exact ⟨by linarith, h2, by linarith, fun _ ↦ by linarith⟩
    refine ⟨τ₁_s, τ₂_s, hp_adm, fun hy0 ↦ (hypos.ne' hy0).elim, le_antisymm ?_ ?_⟩
    · refine le_csInf ((admissibleBoundaryTimes_nonempty y ht).image _) ?_
      rintro _ ⟨⟨τ₁, τ₂⟩, hp, rfl⟩
      by_cases hmemK : (τ₁, τ₂) ∈ K
      · exact hmin hmemK
      · obtain ⟨hτ₁0, hτ₁₂, hτ₂t, hy_imp⟩ := hp
        dsimp only at hτ₁0 hτ₁₂ hτ₂t hy_imp ⊢
        have hτ₁_pos : 0 < τ₁ := hy_imp hypos
        have htτ₂_pos : 0 < t - τ₂ := sub_pos.mpr hτ₂t
        have hint_le : (∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) ≤ C_b * t := by
          have h1 : (∫ s in τ₁..τ₂, boundaryEnergyDensity k j u_b s) ≤ ∫ _ in τ₁..τ₂, C_b :=
            intervalIntegral.integral_mono_on hτ₁₂
              (intervalIntegrable_boundaryEnergyDensity hub τ₁ τ₂) intervalIntegrable_const
              (fun s ⟨hs1, hs2⟩ ↦ hs₀ ⟨by linarith, by linarith⟩)
          rw [intervalIntegral.integral_const, smul_eq_mul] at h1
          nlinarith
        have hstar_le_V0 : boundaryPathAction k j u_b x y t τ₁_s τ₂_s ≤ V₀ := hmin hp₀_K
        have hV0_le : V₀ ≤ |V₀| := le_abs_self V₀
        have hout : τ₁ < δ₁ ∨ t - δ₂ < τ₂ := by
          by_contra hboth
          push Not at hboth
          exact hmemK ⟨hboth.1, hτ₁₂, hboth.2⟩
        rcases hout with hsmall1 | hbig2
        · have hy_big : M_top < y ^ 2 / (2 * τ₁) := by
            have hδ₁_le : δ₁ ≤ y ^ 2 / (2 * M_top) := min_le_right _ _
            have h2M : 2 * δ₁ * M_top ≤ y ^ 2 := by
              have hden : 0 < 2 * M_top := by positivity
              have := (le_div_iff₀ hden).mp hδ₁_le
              linarith
            rw [lt_div_iff₀ (by positivity : 0 < 2 * τ₁)]
            nlinarith
          have hx_nonneg : 0 ≤ x ^ 2 / (2 * (t - τ₂)) := by positivity
          unfold boundaryPathAction at hstar_le_V0 ⊢
          dsimp [M_top] at hy_big
          linarith
        · have hx_big : M_top < x ^ 2 / (2 * (t - τ₂)) := by
            have hδ₂_le : δ₂ ≤ x ^ 2 / (2 * M_top) := min_le_right _ _
            have h2M : 2 * δ₂ * M_top ≤ x ^ 2 := by
              have hden : 0 < 2 * M_top := by positivity
              have := (le_div_iff₀ hden).mp hδ₂_le
              linarith
            rw [lt_div_iff₀ (by positivity : 0 < 2 * (t - τ₂))]
            nlinarith
          have hy_nonneg : 0 ≤ y ^ 2 / (2 * τ₁) := by positivity
          unfold boundaryPathAction at hstar_le_V0 ⊢
          dsimp [M_top] at hx_big
          linarith
    · exact csInf_le (bddBelow_boundaryPathAction_admissible hub x hy ht)
        ⟨(τ₁_s, τ₂_s), hp_adm, rfl⟩

/-- Diagonal bound: whenever `τ_1 = τ_2` in `admissibleBoundaryTimes y t`, the boundary integral
vanishes and `boundaryPathAction k j u_b x y t τ τ ≥ interiorAction x y t`. -/
theorem interiorAction_le_boundaryPathAction_diag {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    {x y t τ : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 < t)
    (hp : (τ, τ) ∈ admissibleBoundaryTimes y t) :
    interiorAction x y t ≤ boundaryPathAction k j u_b x y t τ τ := by
  obtain ⟨_, _, hτt, hy_imp⟩ := hp
  have htτ : 0 < t - τ := sub_pos.mpr hτt
  unfold boundaryPathAction interiorAction
  rw [intervalIntegral.integral_same, neg_zero, zero_add]
  rcases eq_or_lt_of_le hy with rfl | hypos
  · simp only [sub_zero, zero_pow two_ne_zero, zero_div, zero_add]
    exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity) (by linarith)
  · have hτ_pos : 0 < τ := hy_imp hypos
    have hcs : (x + y) ^ 2 / (2 * t) ≤ y ^ 2 / (2 * τ) + x ^ 2 / (2 * (t - τ)) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hnonneg : 0 ≤ 2 * (x * τ - y * (t - τ)) ^ 2 := by positivity
      nlinarith
    have hxy : (x - y) ^ 2 ≤ (x + y) ^ 2 := by nlinarith
    have hxy_div : (x - y) ^ 2 / (2 * t) ≤ (x + y) ^ 2 / (2 * t) :=
      div_le_div_of_nonneg_right hxy (by positivity)
    linarith

/-- **Strictness and first-order exit optimality when `B(x, y, t) < A(x, y, t)`**: if
`boundaryMinAction k j u_b x y t < interiorAction x y t` (`x > 0, y ≥ 0, t > 0`), then ANY
minimizer `(τ_1, τ_2) ∈ admissibleBoundaryTimes y t` satisfies strict `τ_1 < τ_2` AND
`x / (t - τ_2) = posPart (u_b τ_2 + (-1)^j k)`. -/
theorem boundaryMinimizer_strict_and_exitSlope {k : ℝ} {j : ℕ} {u_b : ℝ → ℝ}
    (hub : Continuous u_b) {x y t τ₁ τ₂ : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (ht : 0 < t)
    (hp : (τ₁, τ₂) ∈ admissibleBoundaryTimes y t)
    (hmin : boundaryPathAction k j u_b x y t τ₁ τ₂ = boundaryMinAction k j u_b x y t)
    (hlt : boundaryMinAction k j u_b x y t < interiorAction x y t) :
    τ₁ < τ₂ ∧ x / (t - τ₂) = posPart (u_b τ₂ + (-1 : ℝ) ^ j * k) := by
  have ⟨hτ₁0, hτ₁₂, hτ₂t, hy_imp⟩ := hp
  dsimp only at hτ₁0 hτ₁₂ hτ₂t hy_imp
  have hstrict : τ₁ < τ₂ := by
    rcases lt_or_eq_of_le hτ₁₂ with h | rfl
    · exact h
    · have hge := interiorAction_le_boundaryPathAction_diag (k := k) (j := j) (u_b := u_b)
        hx.le hy ht hp
      linarith
  refine ⟨hstrict, ?_⟩
  let φ : ℝ → ℝ := fun s ↦ boundaryPathAction k j u_b x y t τ₁ s
  have hloc : IsLocalMin φ τ₂ := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [Ioo_mem_nhds hstrict hτ₂t] with s ⟨hs1, hs2⟩
    have hs_adm : (τ₁, s) ∈ admissibleBoundaryTimes y t := ⟨hτ₁0, hs1.le, hs2, hy_imp⟩
    dsimp [φ]
    rw [hmin]
    exact csInf_le (bddBelow_boundaryPathAction_admissible hub x hy ht) ⟨(τ₁, s), hs_adm, rfl⟩
  have htτ₂ : 0 < t - τ₂ := sub_pos.mpr hτ₂t
  have htτ₂_ne : t - τ₂ ≠ 0 := htτ₂.ne'
  have hd_int : HasDerivAt (fun s ↦ -(∫ r in τ₁..s, boundaryEnergyDensity k j u_b r))
      (-boundaryEnergyDensity k j u_b τ₂) τ₂ :=
    ((continuous_boundaryEnergyDensity (k := k) (j := j)
      hub).integral_hasStrictDerivAt τ₁ τ₂).hasDerivAt.neg
  have hd_out : HasDerivAt (fun s : ℝ ↦ x ^ 2 / (2 * (t - s)))
      (x ^ 2 / (2 * (t - τ₂) ^ 2)) τ₂ := by
    have hsub : HasDerivAt (fun s : ℝ ↦ t - s) (-1) τ₂ :=
      (hasDerivAt_id' τ₂).const_sub t
    have hinv : HasDerivAt (fun s : ℝ ↦ (t - s)⁻¹) (1 / (t - τ₂) ^ 2) τ₂ := by
      have hc := (hasDerivAt_inv htτ₂_ne).comp τ₂ hsub
      convert (by simpa [Function.comp_def] using hc : HasDerivAt _ _ τ₂) using 1
      ring
    have hm := hinv.const_mul (x ^ 2 / 2)
    have hfun : (fun s : ℝ ↦ x ^ 2 / 2 * (t - s)⁻¹) = fun s : ℝ ↦ x ^ 2 / (2 * (t - s)) := by
      ext s
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    rw [hfun] at hm
    convert hm using 1
    field_simp [htτ₂_ne]
  have hdφ : HasDerivAt φ
      (-boundaryEnergyDensity k j u_b τ₂ + x ^ 2 / (2 * (t - τ₂) ^ 2)) τ₂ := by
    unfold φ boundaryPathAction
    simpa [add_assoc] using (hd_int.add_const (y ^ 2 / (2 * τ₁))).fun_add hd_out
  have hzero : -boundaryEnergyDensity k j u_b τ₂ + x ^ 2 / (2 * (t - τ₂) ^ 2) = 0 :=
    hloc.hasDerivAt_eq_zero hdφ
  unfold boundaryEnergyDensity at hzero
  have hsq_eq : (x / (t - τ₂)) ^ 2 = (posPart (u_b τ₂ + (-1 : ℝ) ^ j * k)) ^ 2 := by
    have h1 : x ^ 2 / (t - τ₂) ^ 2 = (posPart (u_b τ₂ + (-1 : ℝ) ^ j * k)) ^ 2 := by
      field_simp [htτ₂_ne] at hzero ⊢
      linarith
    rwa [div_pow]
  have hnonneg1 : 0 ≤ x / (t - τ₂) := by positivity
  have hnonneg2 : 0 ≤ posPart (u_b τ₂ + (-1 : ℝ) ^ j * k) := posPart_nonneg _
  nlinarith [(sq_eq_sq₀ hnonneg1 hnonneg2).mp hsq_eq]

end Papers.arxiv_2408_08748
