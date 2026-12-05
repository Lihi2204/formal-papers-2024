module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Dahinden, Liang Jin, "On the causal
   discontinuity of Morse spacetimes", arXiv:2402.16571, https://arxiv.org/abs/2402.16571v1, DOI:
   https://doi.org/10.4310/ATMP.250611221012. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Papers.arxiv_2402_16571.ChartProjection

import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Controllable Regions `Ω±`, Boundary Quartic `eq:RhoOnCone`, and Axis Apices

Formalizes the controllable and non-timelike regions `Ω⁺`, `Ω⁻`, `∂Ω`, and `Ccal`
(ll. 594--605), the boundary quartic `eq:RhoOnCone` (`subsec:DefineOmega`, ll. 608--667,
`Perturb0.png`, `Perturb2.png`, `Unfold.png`, `Unfold_Cone.png`), the topological decomposition
(ll. 660--665: bounded contractible `Ω⁺`, four unbounded contractible branches of `Ω⁻` for
`b ≥ 8`, and path-connected unbounded non-simply-connected `Ccal`), the `x₁`-axis apices
`±(√2 ± 1)` (ll. 669--673, with `erratum_vertical_not_lightlike_at_x1_apices` refuting the
`"and lightlike"` claim at l. 672), and the `x₂`-axis apices `underlineBeta` and `overlineBeta`
together with their `b → ∞` asymptotics and `b = 8` enclosures (ll. 676--694, 1037--1039) of
`main.tex` (`arXiv:2402.16571v1`).
-/

@[expose] public section

noncomputable section

open Filter Manifold Metric Module Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2402_16571

open Lorentzian TauCeti TauCeti.Manifold

section RegionsAndApices

private theorem norm_sq_e3 (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]; ring

/-- Polynomial defining `∂Ω` (`eq:RhoOnCone`): `‖∇f‖² ‖ρ‖² - 2 ⟨∇f, ρ⟩²`. -/
def rhoOnConePoly (b x₁ x₂ : ℝ) : ℝ :=
  (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2 + 1) - 2 * (-x₁ ^ 2 - b * x₂ ^ 2 + 1) ^ 2

theorem rhoOnConePoly_def (b x₁ x₂ : ℝ) :
    rhoOnConePoly b x₁ x₂ =
      (x₁ ^ 2 + b ^ 2 * x₂ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2 + 1) - 2 * (-x₁ ^ 2 - b * x₂ ^ 2 + 1) ^ 2 :=
  rfl

/-- Future-controllable region `Ω⁺ = { x | ρ(x, 1) ∈ C⁺_ϱ }` (`ζ = 2`). -/
def omegaPlusSet (b : ℝ) : Set (ℝ × ℝ) :=
  {x | IsQuotientFutureTimelike b 2 (rhoVec x.1 x.2) (rhoVec x.1 x.2)}

/-- Past-controllable region `Ω⁻ = { x | ρ(x, 1) ∈ C⁻_ϱ }` (`ζ = 2`). -/
def omegaMinusSet (b : ℝ) : Set (ℝ × ℝ) :=
  {x | IsQuotientPastTimelike b 2 (rhoVec x.1 x.2) (rhoVec x.1 x.2)}

/-- Boundary `∂Ω = { x | ρ(x, 1) ∈ ∂C^±_ϱ }` (`ζ = 2`). -/
def omegaBoundarySet (b : ℝ) : Set (ℝ × ℝ) :=
  {x | IsQuotientLightlike b 2 (rhoVec x.1 x.2) (rhoVec x.1 x.2)}

/-- Complement `Ccal = { x | ±ρ(x, 1) ∉ \overline{C^±_ϱ} }` (`ζ = 2`). -/
def calCSet (b : ℝ) : Set (ℝ × ℝ) :=
  {x | IsQuotientSpacelike b 2 (rhoVec x.1 x.2) (rhoVec x.1 x.2)}

private theorem rhoVec_vals (b x₁ x₂ : ℝ) :
    ‖grad3D b (rhoVec x₁ x₂)‖ ^ 2 * ‖rhoVec x₁ x₂‖ ^ 2 -
        2 * inner ℝ (grad3D b (rhoVec x₁ x₂)) (rhoVec x₁ x₂) ^ 2 = rhoOnConePoly b x₁ x₂ ∧
      inner ℝ (grad3D b (rhoVec x₁ x₂)) (rhoVec x₁ x₂) = -x₁ ^ 2 - b * x₂ ^ 2 + 1 := by
  rw [norm_sq_grad3D, norm_sq_e3, inner_grad3D]
  simp only [rhoVec_def, rhoOnConePoly, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  constructor <;> ring

theorem mem_omegaPlusSet_iff (b x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ omegaPlusSet b ↔ rhoOnConePoly b x₁ x₂ < 0 ∧ 0 < -x₁ ^ 2 - b * x₂ ^ 2 + 1 := by
  have ⟨h1, h2⟩ := rhoVec_vals b x₁ x₂
  simp only [omegaPlusSet, mem_ofPred_eq, isQuotientFutureTimelike_iff, isQuotientTimelike_iff]
  rw [← sub_lt_zero, h1, h2]

theorem mem_omegaMinusSet_iff (b x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ omegaMinusSet b ↔ rhoOnConePoly b x₁ x₂ < 0 ∧ -x₁ ^ 2 - b * x₂ ^ 2 + 1 < 0 := by
  have ⟨h1, h2⟩ := rhoVec_vals b x₁ x₂
  simp only [omegaMinusSet, mem_ofPred_eq, isQuotientPastTimelike_iff, isQuotientTimelike_iff]
  rw [← sub_lt_zero, h1, h2]

theorem mem_omegaBoundarySet_iff (b x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ omegaBoundarySet b ↔ rhoOnConePoly b x₁ x₂ = 0 := by
  have ⟨h1, _⟩ := rhoVec_vals b x₁ x₂
  have hr : rhoVec x₁ x₂ ≠ 0 := fun h ↦ by
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) h; simp [rhoVec_def] at this
  simp only [omegaBoundarySet, mem_ofPred_eq, isQuotientLightlike_iff]
  rw [← sub_eq_zero, h1]
  exact ⟨fun ⟨_, _, heq⟩ ↦ heq, fun heq ↦ ⟨hr, grad3DOne_ne_zero b x₁ x₂, heq⟩⟩

theorem mem_calCSet_iff (b x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ calCSet b ↔ 0 < rhoOnConePoly b x₁ x₂ := by
  have ⟨h1, _⟩ := rhoVec_vals b x₁ x₂
  simp only [calCSet, mem_ofPred_eq, isQuotientSpacelike_iff]; rw [← sub_pos, h1]

private theorem continuous_rhoOnConePoly (b : ℝ) :
    Continuous (fun x : ℝ × ℝ ↦ rhoOnConePoly b x.1 x.2) := by unfold rhoOnConePoly; fun_prop

theorem isOpen_omegaPlusSet (b : ℝ) : IsOpen (omegaPlusSet b) := by
  have h1 : omegaPlusSet b = {x : ℝ × ℝ | rhoOnConePoly b x.1 x.2 < 0} ∩
      {x : ℝ × ℝ | 0 < -x.1 ^ 2 - b * x.2 ^ 2 + 1} := by ext ⟨x₁, x₂⟩; simp [mem_omegaPlusSet_iff]
  rw [h1]; exact (isOpen_lt (continuous_rhoOnConePoly b) continuous_const).inter
    (isOpen_lt continuous_const (by fun_prop))

theorem isOpen_omegaMinusSet (b : ℝ) : IsOpen (omegaMinusSet b) := by
  have h1 : omegaMinusSet b = {x : ℝ × ℝ | rhoOnConePoly b x.1 x.2 < 0} ∩
      {x : ℝ × ℝ | -x.1 ^ 2 - b * x.2 ^ 2 + 1 < 0} := by ext ⟨x₁, x₂⟩; simp [mem_omegaMinusSet_iff]
  rw [h1]; exact (isOpen_lt (continuous_rhoOnConePoly b) continuous_const).inter
    (isOpen_lt (by fun_prop) continuous_const)

theorem isOpen_calCSet (b : ℝ) : IsOpen (calCSet b) := by
  rw [show calCSet b = {x : ℝ × ℝ | 0 < rhoOnConePoly b x.1 x.2} by
    ext ⟨x₁, x₂⟩; simp [mem_calCSet_iff]]
  exact isOpen_lt continuous_const (continuous_rhoOnConePoly b)

theorem isClosed_omegaBoundarySet (b : ℝ) : IsClosed (omegaBoundarySet b) := by
  rw [show omegaBoundarySet b = (fun x : ℝ × ℝ ↦ rhoOnConePoly b x.1 x.2) ⁻¹' {0} by
    ext ⟨x₁, x₂⟩; simp [mem_omegaBoundarySet_iff]]
  exact isClosed_singleton.preimage (continuous_rhoOnConePoly b)

theorem omega_sets_univ (b : ℝ) :
    omegaPlusSet b ∪ omegaMinusSet b ∪ omegaBoundarySet b ∪ calCSet b = Set.univ := by
  ext ⟨x₁, x₂⟩; simp only [mem_union, mem_omegaPlusSet_iff, mem_omegaMinusSet_iff,
    mem_omegaBoundarySet_iff, mem_calCSet_iff, mem_univ, iff_true]
  rcases lt_trichotomy (rhoOnConePoly b x₁ x₂) 0 with hlt | heq | hgt
  · rcases lt_trichotomy (-x₁ ^ 2 - b * x₂ ^ 2 + 1) 0 with hi | hi | hi
    · exact Or.inl (Or.inl (Or.inr ⟨hlt, hi⟩))
    · exfalso; simp only [rhoOnConePoly] at hlt
      rw [hi] at hlt; nlinarith [sq_nonneg x₁, sq_nonneg (b * x₂), sq_nonneg x₂]
    · exact Or.inl (Or.inl (Or.inl ⟨hlt, hi⟩))
  exacts [Or.inl (Or.inr heq), Or.inr hgt]

theorem omega_sets_disjoint (b : ℝ) :
    Disjoint (omegaPlusSet b) (omegaMinusSet b) ∧
      Disjoint (omegaPlusSet b ∪ omegaMinusSet b) (omegaBoundarySet b) ∧
      Disjoint (omegaPlusSet b ∪ omegaMinusSet b ∪ omegaBoundarySet b) (calCSet b) := by
  refine ⟨Set.disjoint_left.2 fun ⟨x₁, x₂⟩ h1 h2 ↦ ?_,
    Set.disjoint_left.2 fun ⟨x₁, x₂⟩ h1 h2 ↦ ?_, Set.disjoint_left.2 fun ⟨x₁, x₂⟩ h1 h2 ↦ ?_⟩ <;>
    simp only [mem_union, mem_omegaPlusSet_iff, mem_omegaMinusSet_iff,
      mem_omegaBoundarySet_iff, mem_calCSet_iff] at h1 h2
  · linarith
  · rcases h1 with h1 | h1 <;> linarith
  · rcases h1 with (h1 | h1) | h1 <;> linarith

/-! ### 4. Shape of Controllable Regions, `eq:RhoOnCone`, and Axis Apices (`subsec:DefineOmega`) -/

theorem rhoOnConePoly_eq (b x₁ x₂ : ℝ) :
    rhoOnConePoly b x₁ x₂ =
      b ^ 2 * (x₂ ^ 2 * (x₁ ^ 2 - x₂ ^ 2 + 1)) + b * (4 * x₂ ^ 2 * (1 - x₁ ^ 2)) +
        ((x₁ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2 + 1) - 2 * (-x₁ ^ 2 + 1) ^ 2) := by
  simp only [rhoOnConePoly]; ring

theorem mem_omegaBoundarySet_iff_eq_rhoOnCone_div {b : ℝ} (hb : b ≠ 0) (x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ omegaBoundarySet b ↔
      x₂ ^ 2 * (x₁ ^ 2 - x₂ ^ 2 + 1) + (1 / b) * (4 * x₂ ^ 2 * (1 - x₁ ^ 2)) +
        (1 / b ^ 2) * ((x₁ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2 + 1) - 2 * (-x₁ ^ 2 + 1) ^ 2) = 0 := by
  rw [mem_omegaBoundarySet_iff, rhoOnConePoly_eq, show x₂ ^ 2 * (x₁ ^ 2 - x₂ ^ 2 + 1) +
      (1 / b) * (4 * x₂ ^ 2 * (1 - x₁ ^ 2)) +
      (1 / b ^ 2) * ((x₁ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2 + 1) - 2 * (-x₁ ^ 2 + 1) ^ 2) =
      (b ^ 2 * (x₂ ^ 2 * (x₁ ^ 2 - x₂ ^ 2 + 1)) + b * (4 * x₂ ^ 2 * (1 - x₁ ^ 2)) +
        ((x₁ ^ 2 + 1) * (x₁ ^ 2 + x₂ ^ 2 + 1) - 2 * (-x₁ ^ 2 + 1) ^ 2)) / b ^ 2 by
      field_simp [hb]]
  exact (div_eq_zero_iff.trans (or_iff_left (pow_ne_zero 2 hb))).symm

private theorem rhoOnConePoly_zero_right (b x₁ : ℝ) :
    rhoOnConePoly b x₁ 0 =
      -((x₁ ^ 2 - (Real.sqrt 2 - 1) ^ 2) * (x₁ ^ 2 - (Real.sqrt 2 + 1) ^ 2)) := by
  have h := Real.sq_sqrt zero_le_two; simp only [rhoOnConePoly]
  calc (x₁ ^ 2 + b ^ 2 * 0 ^ 2 + 1) * (x₁ ^ 2 + 0 ^ 2 + 1) - 2 * (-x₁ ^ 2 - b * 0 ^ 2 + 1) ^ 2
      = -(x₁ ^ 4 - (2 * Real.sqrt 2 ^ 2 + 2) * x₁ ^ 2 + (Real.sqrt 2 ^ 2 - 1) ^ 2) := by
        rw [h]; ring
    _ = -((x₁ ^ 2 - (Real.sqrt 2 - 1) ^ 2) * (x₁ ^ 2 - (Real.sqrt 2 + 1) ^ 2)) := by ring

theorem x1_apices_mem_omegaBoundarySet (b : ℝ) :
    (Real.sqrt 2 + 1, 0) ∈ omegaBoundarySet b ∧ (-(Real.sqrt 2 + 1), 0) ∈ omegaBoundarySet b ∧
      (Real.sqrt 2 - 1, 0) ∈ omegaBoundarySet b ∧ (-(Real.sqrt 2 - 1), 0) ∈ omegaBoundarySet b := by
  simp only [mem_omegaBoundarySet_iff, rhoOnConePoly_zero_right, neg_sq, sub_self, mul_zero,
    zero_mul, neg_zero, and_self]

private theorem frontier_x1_axis_helper {b x₀ : ℝ} (hbd : (x₀, 0) ∈ omegaBoundarySet b)
    {s : Set (ℝ × ℝ)} (hs_open : IsOpen s) (hs_disj : Disjoint s (omegaBoundarySet b))
    {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 1) (hs_near : ∀ᶠ t in l, (t * x₀, 0) ∈ s) :
    (x₀, 0) ∈ frontier s := by
  refine ⟨mem_closure_iff_nhds.2 fun U hU ↦ ?_,
    fun hint ↦ hs_disj.notMem_of_mem_left (hs_open.interior_eq ▸ hint) hbd⟩
  have hcont : ContinuousAt (fun t : ℝ ↦ (t * x₀, (0 : ℝ))) 1 := by fun_prop
  have htend : Tendsto (fun t : ℝ ↦ (t * x₀, (0 : ℝ))) l (𝓝 (x₀, 0)) :=
    (one_mul x₀ ▸ hcont.tendsto).mono_left hl
  obtain ⟨t, htU, hts⟩ := ((htend.eventually_mem hU).and hs_near).exists; exact ⟨_, htU, hts⟩

theorem q_proj_mem_frontier_omegaMinusSet (b : ℝ) :
    (Real.sqrt 2 + 1, 0) ∈ frontier (omegaMinusSet b) := by
  refine frontier_x1_axis_helper (x1_apices_mem_omegaBoundarySet b).1 (isOpen_omegaMinusSet b)
    (Set.disjoint_left.2 fun _ h1 h2 ↦
      (omega_sets_disjoint b).2.1.notMem_of_mem_left (Or.inr h1) h2)
    (nhdsWithin_le_nhds (s := Ioi 1)) ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (1 : ℝ))] with t ht
  have hs1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hgt : Real.sqrt 2 + 1 < t * (Real.sqrt 2 + 1) := by nlinarith [show (1 : ℝ) < t from ht]
  rw [mem_omegaMinusSet_iff, rhoOnConePoly_zero_right]
  exact ⟨by nlinarith [show (Real.sqrt 2 - 1) ^ 2 < (t * (Real.sqrt 2 + 1)) ^ 2 by nlinarith,
    show (Real.sqrt 2 + 1) ^ 2 < (t * (Real.sqrt 2 + 1)) ^ 2 by nlinarith], by nlinarith⟩

theorem p_proj_mem_frontier_omegaPlusSet (b : ℝ) :
    (-(Real.sqrt 2 - 1), 0) ∈ frontier (omegaPlusSet b) := by
  refine frontier_x1_axis_helper (x1_apices_mem_omegaBoundarySet b).2.2.2 (isOpen_omegaPlusSet b)
    (Set.disjoint_left.2 fun _ h1 h2 ↦
      (omega_sets_disjoint b).2.1.notMem_of_mem_left (Or.inl h1) h2)
    (nhdsWithin_le_nhds (s := Iio 1)) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hs1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt : t * (Real.sqrt 2 - 1) < Real.sqrt 2 - 1 := by nlinarith [ht.2, ht.1]
  have hsq_lt : (t * -(Real.sqrt 2 - 1)) ^ 2 < (Real.sqrt 2 - 1) ^ 2 := by
    rw [show (t * -(Real.sqrt 2 - 1)) ^ 2 = (t * (Real.sqrt 2 - 1)) ^ 2 by ring]
    exact pow_lt_pow_left₀ hlt (by nlinarith [ht.1]) two_ne_zero
  rw [mem_omegaPlusSet_iff, rhoOnConePoly_zero_right]
  have hlt2 : (Real.sqrt 2 - 1) ^ 2 < (Real.sqrt 2 + 1) ^ 2 := by nlinarith
  exact ⟨by nlinarith, by nlinarith [Real.sq_sqrt zero_le_two]⟩

private theorem vertical_x1_axis_diff (b x₁ : ℝ) :
    2 * (-2 * (1 : ℝ) * x₁ + (b + 1) * 0 * 0) ^ 2 -
        (0 ^ 2 + 1 ^ 2 + (0 * 0 - 1 * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * 0 ^ 2 + 1) =
      rhoOnConePoly b x₁ 0 := by simp only [rhoOnConePoly]; ring

/-- At the `x₁`-axis apices `(±(√2 ± 1), 0)` of `∂Ω`, the vertical vector `(0, 1)` is
non-timelike and satisfies the `lem:CriterionC2` algebraic equality (though it is `C₁`-spacelike
rather than lightlike; see `erratum_vertical_not_lightlike_at_x1_apices`). -/
theorem vertical_nonTimelike_at_x1_apices (b : ℝ) {x₁ : ℝ}
    (hx : x₁ = Real.sqrt 2 + 1 ∨ x₁ = -(Real.sqrt 2 + 1) ∨
      x₁ = Real.sqrt 2 - 1 ∨ x₁ = -(Real.sqrt 2 - 1)) :
    ¬ IsProjTimelike b 2 x₁ 0 0 1 ∧
      2 * (-2 * (1 : ℝ) * x₁ + (b + 1) * 0 * 0) ^ 2 =
        (0 ^ 2 + 1 ^ 2 + (0 * 0 - 1 * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * 0 ^ 2 + 1) := by
  have hbd : rhoOnConePoly b x₁ 0 = 0 := by
    have ha := x1_apices_mem_omegaBoundarySet b
    simp only [mem_omegaBoundarySet_iff] at ha; rcases hx with rfl | rfl | rfl | rfl <;> tauto
  have heq : 2 * (-2 * (1 : ℝ) * x₁ + (b + 1) * 0 * 0) ^ 2 =
      (0 ^ 2 + 1 ^ 2 + (0 * 0 - 1 * x₁) ^ 2) * (x₁ ^ 2 + b ^ 2 * 0 ^ 2 + 1) := by
    linarith [vertical_x1_axis_diff b x₁]
  exact ⟨(criterionC2_nonTimelike_iff (Or.inr one_ne_zero)).2 heq.ge, heq⟩

/-- Refutes `main.tex:672` ("and lightlike"): at each `x₁`-axis apex `(±(√2 ± 1), 0)` of `∂Ω`,
the vertical tangent vector `(0, 1)` is `C₁`-spacelike and not `C₁`-lightlike. -/
theorem erratum_vertical_not_lightlike_at_x1_apices (b : ℝ) {x₁ : ℝ}
    (hx : x₁ = Real.sqrt 2 + 1 ∨ x₁ = -(Real.sqrt 2 + 1) ∨
      x₁ = Real.sqrt 2 - 1 ∨ x₁ = -(Real.sqrt 2 - 1)) :
    IsProjSpacelike b 2 x₁ 0 0 1 ∧ ¬ IsProjLightlike b 2 x₁ 0 0 1 :=
  (erratum_criterionC1_C2_lightlike_false b hx).2.2.2

theorem isPosBarrierVec_vertical_on_Icc (b : ℝ) {x₁ : ℝ}
    (hx : x₁ ∈ Icc (Real.sqrt 2 - 1) (Real.sqrt 2 + 1)) : IsPosBarrierVec b x₁ 0 0 1 := by
  have h1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hxpos : 0 < x₁ := by linarith [hx.1]
  have hpoly : 0 ≤ rhoOnConePoly b x₁ 0 := by
    rw [rhoOnConePoly_zero_right]
    nlinarith [show 0 ≤ x₁ ^ 2 - (Real.sqrt 2 - 1) ^ 2 by nlinarith [hx.1],
      show x₁ ^ 2 - (Real.sqrt 2 + 1) ^ 2 ≤ 0 by nlinarith [hx.2]]
  rw [isPosBarrierVec_iff]; exact ⟨by linarith, by linarith [vertical_x1_axis_diff b x₁]⟩

theorem isNegBarrierVec_vertical_on_Icc (b : ℝ) {x₁ : ℝ}
    (hx : x₁ ∈ Icc (-(Real.sqrt 2 + 1)) (-(Real.sqrt 2 - 1))) : IsNegBarrierVec b x₁ 0 0 1 := by
  have h1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hxneg : x₁ < 0 := by linarith [hx.2]
  have hpoly : 0 ≤ rhoOnConePoly b x₁ 0 := by
    rw [rhoOnConePoly_zero_right]
    nlinarith [show 0 ≤ x₁ ^ 2 - (Real.sqrt 2 - 1) ^ 2 by nlinarith [hx.2],
      show x₁ ^ 2 - (Real.sqrt 2 + 1) ^ 2 ≤ 0 by nlinarith [hx.1]]
  rw [isNegBarrierVec_iff]; exact ⟨by linarith, by linarith [vertical_x1_axis_diff b x₁]⟩

/-- Lower positive `x₂`-axis apex `underlineBeta b` of `∂Ω` (`subsec:DefineOmega`). -/
def underlineBeta (b : ℝ) : ℝ :=
  Real.sqrt (b ^ 2 + 4 * b + 1 - Real.sqrt ((b ^ 2 + 4 * b + 1) ^ 2 - 4 * b ^ 2)) /
    (Real.sqrt 2 * b)

/-- Upper positive `x₂`-axis apex `overlineBeta b` of `∂Ω` (`subsec:DefineOmega`). -/
def overlineBeta (b : ℝ) : ℝ :=
  Real.sqrt (b ^ 2 + 4 * b + 1 + Real.sqrt ((b ^ 2 + 4 * b + 1) ^ 2 - 4 * b ^ 2)) /
    (Real.sqrt 2 * b)

private theorem beta_radicand_props {b : ℝ} (hb : 0 < b) :
    let P := b ^ 2 + 4 * b + 1
    let R := Real.sqrt (P ^ 2 - 4 * b ^ 2)
    0 < P ∧ 0 < P ^ 2 - 4 * b ^ 2 ∧ 0 < R ∧ R < P ∧ R ^ 2 = P ^ 2 - 4 * b ^ 2 ∧
      0 < P - R ∧ 0 < P + R ∧ underlineBeta b ^ 2 = 2 / (P + R) ∧
      overlineBeta b ^ 2 = (P + R) / (2 * b ^ 2) := by
  set P := b ^ 2 + 4 * b + 1; set R := Real.sqrt (P ^ 2 - 4 * b ^ 2)
  have hP : 0 < P := by dsimp [P]; positivity
  have hrad : 0 < P ^ 2 - 4 * b ^ 2 := by dsimp [P]; nlinarith
  have hR0 : 0 < R := Real.sqrt_pos.mpr hrad
  have hR2 : R ^ 2 = P ^ 2 - 4 * b ^ 2 := Real.sq_sqrt hrad.le
  have hRP : R < P := by nlinarith [sq_pos_of_pos hb]
  have hdiff : 0 < P - R := sub_pos.mpr hRP; have hsum : 0 < P + R := add_pos hP hR0
  have hu2 : underlineBeta b ^ 2 = 2 / (P + R) := by
    rw [underlineBeta, div_pow, mul_pow, Real.sq_sqrt hdiff.le, Real.sq_sqrt zero_le_two]
    have hprod : (P - R) * (P + R) = 4 * b ^ 2 := by nlinarith
    field_simp [hb.ne', hsum.ne']; linarith
  have ho2 : overlineBeta b ^ 2 = (P + R) / (2 * b ^ 2) := by
    rw [overlineBeta, div_pow, mul_pow, Real.sq_sqrt hsum.le, Real.sq_sqrt zero_le_two]
  exact ⟨hP, hrad, hR0, hRP, hR2, hdiff, hsum, hu2, ho2⟩

theorem underlineBeta_pos {b : ℝ} (hb : 0 < b) : 0 < underlineBeta b := by
  obtain ⟨_, _, _, _, _, hdiff, _, _⟩ := beta_radicand_props hb
  exact div_pos (Real.sqrt_pos.mpr hdiff) (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hb)

theorem overlineBeta_pos {b : ℝ} (hb : 0 < b) : 0 < overlineBeta b := by
  obtain ⟨_, _, _, _, _, _, hsum, _⟩ := beta_radicand_props hb
  exact div_pos (Real.sqrt_pos.mpr hsum) (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hb)

theorem underlineBeta_lt_overlineBeta {b : ℝ} (hb : 0 < b) :
    underlineBeta b < overlineBeta b := by
  obtain ⟨_, _, hR0, _, _, _, _⟩ := beta_radicand_props hb
  exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by linarith) (by linarith))
    (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hb)

theorem underlineBeta_mul_overlineBeta {b : ℝ} (hb : 0 < b) :
    underlineBeta b * overlineBeta b = 1 / b := by
  obtain ⟨_, _, _, _, _, _, hsum, hu2, ho2⟩ := beta_radicand_props hb
  refine (sq_eq_sq₀ (mul_pos (underlineBeta_pos hb) (overlineBeta_pos hb)).le
    (div_pos one_pos hb).le).1 ?_
  rw [mul_pow, hu2, ho2, div_pow, one_pow]; field_simp [hb.ne', hsum.ne']

theorem rhoOnConePoly_zero_left_eq (b x₂ : ℝ) :
    rhoOnConePoly b 0 x₂ = -(b ^ 2 * x₂ ^ 4 - (b ^ 2 + 4 * b + 1) * x₂ ^ 2 + 1) := by
  simp only [rhoOnConePoly]; ring

theorem underlineBeta_mem_omegaBoundarySet {b : ℝ} (hb : 0 < b) :
    (0, underlineBeta b) ∈ omegaBoundarySet b := by
  obtain ⟨_, _, _, _, hR2, _, hsum, hu2, _⟩ := beta_radicand_props hb
  set R := Real.sqrt ((b ^ 2 + 4 * b + 1) ^ 2 - 4 * b ^ 2)
  have hR2' : R ^ 2 = (b ^ 2 + 4 * b + 1) ^ 2 - 4 * b ^ 2 := hR2
  rw [mem_omegaBoundarySet_iff, rhoOnConePoly_zero_left_eq, neg_eq_zero,
    show underlineBeta b ^ 4 = (underlineBeta b ^ 2) ^ 2 by ring, hu2]
  change b ^ 2 * (2 / (b ^ 2 + 4 * b + 1 + R)) ^ 2 -
    (b ^ 2 + 4 * b + 1) * (2 / (b ^ 2 + 4 * b + 1 + R)) + 1 = 0
  field_simp [hsum.ne']; linear_combination hR2'

theorem overlineBeta_mem_omegaBoundarySet {b : ℝ} (hb : 0 < b) :
    (0, overlineBeta b) ∈ omegaBoundarySet b := by
  obtain ⟨_, _, _, _, hR2, _, _, _, ho2⟩ := beta_radicand_props hb
  set R := Real.sqrt ((b ^ 2 + 4 * b + 1) ^ 2 - 4 * b ^ 2)
  have hR2' : R ^ 2 = (b ^ 2 + 4 * b + 1) ^ 2 - 4 * b ^ 2 := hR2
  rw [mem_omegaBoundarySet_iff, rhoOnConePoly_zero_left_eq, neg_eq_zero,
    show overlineBeta b ^ 4 = (overlineBeta b ^ 2) ^ 2 by ring, ho2]
  change b ^ 2 * ((b ^ 2 + 4 * b + 1 + R) / (2 * b ^ 2)) ^ 2 -
    (b ^ 2 + 4 * b + 1) * ((b ^ 2 + 4 * b + 1 + R) / (2 * b ^ 2)) + 1 = 0
  field_simp [hb.ne']; linear_combination hR2'

theorem inv_add_three_lt_underlineBeta {b : ℝ} (hb : 0 < b) :
    1 / (b + 3) < underlineBeta b := by
  obtain ⟨_, _, _, hRP, _, _, hsum, hu2, _⟩ := beta_radicand_props hb
  refine lt_of_pow_lt_pow_left₀ 2 (underlineBeta_pos hb).le ?_
  rw [hu2, div_pow, one_pow, div_lt_div_iff₀ (sq_pos_of_pos (by linarith)) hsum]; nlinarith

theorem tendsto_mul_underlineBeta :
    Tendsto (fun b : ℝ ↦ b * underlineBeta b) atTop (𝓝 1) := by
  have hsq_tend : Tendsto (fun b : ℝ ↦ (b * underlineBeta b) ^ 2) atTop (𝓝 1) := by
    have hlo : Tendsto (fun b : ℝ ↦ b ^ 2 / (b ^ 2 + 4 * b + 1)) atTop (𝓝 1) := by
      have hev : ∀ᶠ b : ℝ in atTop,
          1 / (1 + 4 * b⁻¹ + (b⁻¹) ^ 2) = b ^ 2 / (b ^ 2 + 4 * b + 1) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb; field_simp [hb.ne']
      have hden : Tendsto (fun b : ℝ ↦ 1 + 4 * b⁻¹ + (b⁻¹) ^ 2) atTop (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
          (tendsto_inv_atTop_zero.const_mul 4)).add (tendsto_inv_atTop_zero.pow 2)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero).congr' hev
    have hhi : Tendsto (fun b : ℝ ↦ b ^ 2 / (b ^ 2 + 4 * b)) atTop (𝓝 1) := by
      have hev : ∀ᶠ b : ℝ in atTop, 1 / (1 + 4 * b⁻¹) = b ^ 2 / (b ^ 2 + 4 * b) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb; field_simp [hb.ne']
      have hden : Tendsto (fun b : ℝ ↦ 1 + 4 * b⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.const_mul 4)
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div hden one_ne_zero).congr' hev
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
      obtain ⟨_, _, _, hRP, _, _, hsum, hu2, _⟩ := beta_radicand_props (by linarith : 0 < b)
      rw [mul_pow, hu2, mul_div_assoc', div_le_div_iff₀ (by positivity) hsum]; nlinarith
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with b hb
      obtain ⟨_, _, hR0, _, hR2, _, hsum, hu2, _⟩ := beta_radicand_props (by linarith : 0 < b)
      have hRlo : b ^ 2 + 4 * b - 1 ≤ Real.sqrt ((b ^ 2 + 4 * b + 1) ^ 2 - 4 * b ^ 2) :=
        le_of_pow_le_pow_left₀ two_ne_zero hR0.le (by rw [hR2]; nlinarith)
      rw [mul_pow, hu2, mul_div_assoc', div_le_div_iff₀ hsum (by positivity)]; nlinarith
  have hev_nonneg : ∀ᶠ b : ℝ in atTop, Real.sqrt ((b * underlineBeta b) ^ 2) =
      b * underlineBeta b := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    exact Real.sqrt_sq (mul_pos hb (underlineBeta_pos hb)).le
  rw [← Real.sqrt_one]; exact (hsq_tend.sqrt).congr' hev_nonneg

theorem tendsto_overlineBeta : Tendsto overlineBeta atTop (𝓝 1) := by
  have hev : ∀ᶠ b : ℝ in atTop, 1 / (b * underlineBeta b) = overlineBeta b := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hmul := underlineBeta_mul_overlineBeta hb
    field_simp [hb.ne', (underlineBeta_pos hb).ne'] at hmul ⊢; linarith
  rw [show (1 : ℝ) = 1 / 1 by norm_num]
  exact (tendsto_const_nhds.div tendsto_mul_underlineBeta one_ne_zero).congr' hev

private theorem r8_bounds :
    (9567 : ℝ) / 100 < Real.sqrt ((8 ^ 2 + 4 * 8 + 1) ^ 2 - 4 * 8 ^ 2) ∧
      Real.sqrt ((8 ^ 2 + 4 * 8 + 1) ^ 2 - 4 * 8 ^ 2) < (9568 : ℝ) / 100 := by
  obtain ⟨_, _, _, _, hR2, _, _, _⟩ := beta_radicand_props (by norm_num : (0 : ℝ) < 8)
  exact ⟨lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by rw [hR2]; norm_num),
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) (by rw [hR2]; norm_num)⟩

theorem underlineBeta_eight_bounds :
    101 / 1000 < underlineBeta 8 ∧ underlineBeta 8 < 102 / 1000 := by
  obtain ⟨_, _, _, _, _, _, hsum, hu2, _⟩ := beta_radicand_props (by norm_num : (0 : ℝ) < 8)
  obtain ⟨hlo, hhi⟩ := r8_bounds
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (underlineBeta_pos (by norm_num)).le ?_,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_⟩
  · rw [hu2, lt_div_iff₀ hsum]; norm_num at hhi ⊢; linarith
  · rw [hu2, div_lt_iff₀ hsum]; norm_num at hlo ⊢; linarith

theorem overlineBeta_eight_bounds :
    1226 / 1000 < overlineBeta 8 ∧ overlineBeta 8 < 1228 / 1000 := by
  obtain ⟨_, _, _, _, _, _, _, _, ho2⟩ := beta_radicand_props (by norm_num : (0 : ℝ) < 8)
  obtain ⟨hlo, hhi⟩ := r8_bounds
  refine ⟨lt_of_pow_lt_pow_left₀ 2 (overlineBeta_pos (by norm_num)).le ?_,
    lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_⟩
  · rw [ho2]; norm_num at hlo ⊢; linarith
  · rw [ho2]; norm_num at hhi ⊢; linarith

end RegionsAndApices

/-! ### 5. Boundedness, Connected Components, and Simple Connectivity (`main.tex:660--664`) -/

section RegionTopology

private theorem connectedComponentIn_compl_omegaBoundarySet_eq {U V : Set (ℝ × ℝ)} {b : ℝ}
    {w : ℝ × ℝ} (hU_open : IsOpen U) (hV_open : IsOpen V) (hUV : Disjoint U V)
    (hU_conn : IsPreconnected U) (hw : w ∈ U) (hU_sub : U ⊆ (omegaBoundarySet b)ᶜ)
    (hcover : (omegaBoundarySet b)ᶜ ⊆ U ∪ V) :
    connectedComponentIn (omegaBoundarySet b)ᶜ w = U := by
  refine Subset.antisymm ?_ (hU_conn.subset_connectedComponentIn hw hU_sub)
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hU_open hV_open hUV
    ((connectedComponentIn_subset _ _).trans hcover) ?_
  exact ⟨w, mem_connectedComponentIn (hU_sub hw), hw⟩

private theorem omega_compl_subset_three (b : ℝ) :
    (omegaBoundarySet b)ᶜ ⊆ omegaPlusSet b ∪ omegaMinusSet b ∪ calCSet b := by
  intro p hp
  rcases (omega_sets_univ b ▸ Set.mem_univ p :
      p ∈ omegaPlusSet b ∪ omegaMinusSet b ∪ omegaBoundarySet b ∪ calCSet b) with
    ((h | h) | h) | h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), absurd h hp, Or.inr h]

private theorem not_isBounded_of_seq {S : Set (ℝ × ℝ)}
    (hseq : ∀ R : ℝ, ∃ p ∈ S, R ≤ max |p.1| |p.2|) : ¬ Bornology.IsBounded S := by
  intro hbdd; obtain ⟨R, hR⟩ := hbdd.subset_ball (0 : ℝ × ℝ); obtain ⟨p, hp, hle⟩ := hseq R
  have hb := hR hp; rw [Metric.mem_ball, dist_zero_right, Prod.norm_def] at hb
  simp only [Real.norm_eq_abs] at hb; linarith

/-! #### `Ω⁺`: bounded, star-convex, contractible, simply connected component of `(0, 0)` -/

/-- The origin `(0, 0)` belongs to `Ω⁺` for every `b : ℝ`. -/
theorem zero_mem_omegaPlusSet (b : ℝ) : (0, 0) ∈ omegaPlusSet b := by
  rw [mem_omegaPlusSet_iff, rhoOnConePoly_def]; norm_num

/-- For `1 ≤ b`, `Ω⁺` lies inside the Euclidean open unit disk `{p | p.1² + p.2² < 1}`. -/
theorem omegaPlusSet_subset_ball_one {b : ℝ} (hb : 1 ≤ b) :
    omegaPlusSet b ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < 1} := by
  rintro ⟨x₁, x₂⟩ hp; rw [mem_omegaPlusSet_iff] at hp
  have h : x₂ ^ 2 ≤ b * x₂ ^ 2 := by nlinarith [sq_nonneg x₂]
  change x₁ ^ 2 + x₂ ^ 2 < 1; linarith [hp.2]

/-- For `0 < b`, `Ω⁺` is bounded (`main.tex:663`). -/
theorem isBounded_omegaPlusSet {b : ℝ} (hb : 0 < b) : Bornology.IsBounded (omegaPlusSet b) := by
  refine (Metric.isBounded_ball (x := (0 : ℝ × ℝ)) (r := 1 + 1 / b)).subset ?_
  rintro ⟨x₁, x₂⟩ hp; rw [mem_omegaPlusSet_iff] at hp
  have hx1_sq : x₁ ^ 2 < 1 := by nlinarith [sq_nonneg x₂]
  have hx2_sq : x₂ ^ 2 < 1 / b := (lt_div_iff₀ hb).2 (by nlinarith [sq_nonneg x₁])
  have hx1_abs : |x₁| < 1 := abs_lt.2 ⟨by nlinarith, by nlinarith⟩
  have hx2_abs : |x₂| < 1 + 1 / b := by
    nlinarith [sq_nonneg (|x₂| - 1), sq_abs x₂, one_div_pos.mpr hb]
  simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_lt_iff]
  exact ⟨by linarith [one_div_pos.mpr hb], hx2_abs⟩

/-- For `0 ≤ b`, `Ω⁺` is star-convex with center `(0, 0)`. -/
theorem starConvex_omegaPlusSet {b : ℝ} (hb : 0 ≤ b) :
    StarConvex ℝ (0 : ℝ × ℝ) (omegaPlusSet b) := by
  rintro ⟨x₁, x₂⟩ hx a t ha ht hat; have hx' := (mem_omegaPlusSet_iff b x₁ x₂).1 hx
  rw [show a • (0 : ℝ × ℝ) + t • (x₁, x₂) = (t * x₁, t * x₂) by ext <;> simp [smul_zero],
    mem_omegaPlusSet_iff]
  set s := t ^ 2; have hs0 : 0 ≤ s := sq_nonneg t; have ht1 : t ≤ 1 := by linarith
  have hs1 : s ≤ 1 := by nlinarith
  set A := x₁ ^ 2 + b ^ 2 * x₂ ^ 2; set B := x₁ ^ 2 + x₂ ^ 2; set C := x₁ ^ 2 + b * x₂ ^ 2
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hC1 : C < 1 := by dsimp [C]; linarith [hx'.2]
  have hCsq : s * C ^ 2 < 1 := by nlinarith
  have hAB : 0 ≤ A * B - C ^ 2 := by
    rw [show A * B - C ^ 2 = (b - 1) ^ 2 * x₁ ^ 2 * x₂ ^ 2 by dsimp [A, B, C]; ring]; positivity
  have hpoly : rhoOnConePoly b (t * x₁) (t * x₂) = -(1 - s) * (1 - s * C ^ 2) -
      (A * B - C ^ 2) * s * (1 - s) + s * rhoOnConePoly b x₁ x₂ := by
    dsimp [s, A, B, C, rhoOnConePoly]; ring
  have hlin : -(t * x₁) ^ 2 - b * (t * x₂) ^ 2 + 1 =
      (1 - s) + s * (-x₁ ^ 2 - b * x₂ ^ 2 + 1) := by dsimp [s]; ring
  rw [hpoly, hlin]; rcases eq_or_lt_of_le hs1 with hs_eq | hs_lt
  · rw [hs_eq]; exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  · have h1 : 0 < (1 - s) * (1 - s * C ^ 2) := mul_pos (by linarith) (by linarith)
    have h2 : 0 ≤ (A * B - C ^ 2) * s * (1 - s) := by positivity
    exact ⟨by linarith [mul_nonpos_of_nonneg_of_nonpos hs0 hx'.1.le], by nlinarith [hx'.2]⟩

/-- For `0 ≤ b`, `Ω⁺` is contractible. -/
theorem contractibleSpace_omegaPlusSet {b : ℝ} (hb : 0 ≤ b) :
    ContractibleSpace (omegaPlusSet b) :=
  (starConvex_omegaPlusSet hb).contractibleSpace ⟨(0, 0), zero_mem_omegaPlusSet b⟩

/-- For `0 ≤ b`, `Ω⁺` is simply connected (`main.tex:663`). -/
theorem simplyConnectedSpace_omegaPlusSet {b : ℝ} (hb : 0 ≤ b) :
    SimplyConnectedSpace (omegaPlusSet b) :=
  @SimplyConnectedSpace.ofContractible _ _ (contractibleSpace_omegaPlusSet hb)

/-- For `0 ≤ b`, `Ω⁺` is path-connected. -/
theorem isPathConnected_omegaPlusSet {b : ℝ} (hb : 0 ≤ b) :
    IsPathConnected (omegaPlusSet b) :=
  let _ := contractibleSpace_omegaPlusSet hb
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- For `0 ≤ b`, `Ω⁺` is the connected component of `(0, 0)` in `(∂Ω)ᶜ` (`main.tex:663`). -/
theorem connectedComponentIn_omegaBoundarySet_compl_zero {b : ℝ} (hb : 0 ≤ b) :
    connectedComponentIn (omegaBoundarySet b)ᶜ (0, 0) = omegaPlusSet b := by
  refine connectedComponentIn_compl_omegaBoundarySet_eq (isOpen_omegaPlusSet b)
    ((isOpen_omegaMinusSet b).union (isOpen_calCSet b))
    (Set.disjoint_left.2 fun p hp hvm ↦ hvm.elim
      (fun hm ↦ (omega_sets_disjoint b).1.notMem_of_mem_left hp hm)
      (fun hc ↦ (omega_sets_disjoint b).2.2.notMem_of_mem_left (Or.inl (Or.inl hp)) hc))
    (isPathConnected_omegaPlusSet hb).isConnected.isPreconnected (zero_mem_omegaPlusSet b)
    (fun _ hp hbd ↦ (omega_sets_disjoint b).2.1.notMem_of_mem_left (Or.inl hp) hbd) ?_
  intro p hp; rcases omega_compl_subset_three b hp with (hp' | hm) | hc
  exacts [Or.inl hp', Or.inr (Or.inl hm), Or.inr (Or.inr hc)]

/-! #### `Ω⁻`: four unbounded contractible components for `8 ≤ b` (`main.tex:662`) -/

/-- Eastern branch `Ω⁻_E` (`x₁ > 0`, `b x₂² < x₁²`) of `Ω⁻`. -/
def omegaMinusEast (b : ℝ) : Set (ℝ × ℝ) :=
  omegaMinusSet b ∩ {p | 0 < p.1 ∧ b * p.2 ^ 2 < p.1 ^ 2}
theorem omegaMinusEast_def (b : ℝ) :
    omegaMinusEast b = omegaMinusSet b ∩ {p | 0 < p.1 ∧ b * p.2 ^ 2 < p.1 ^ 2} := rfl

/-- Western branch `Ω⁻_W` (`x₁ < 0`, `b x₂² < x₁²`) of `Ω⁻`. -/
def omegaMinusWest (b : ℝ) : Set (ℝ × ℝ) :=
  omegaMinusSet b ∩ {p | p.1 < 0 ∧ b * p.2 ^ 2 < p.1 ^ 2}
theorem omegaMinusWest_def (b : ℝ) :
    omegaMinusWest b = omegaMinusSet b ∩ {p | p.1 < 0 ∧ b * p.2 ^ 2 < p.1 ^ 2} := rfl

/-- Northern branch `Ω⁻_N` (`x₂ > 0`, `x₁² < b x₂²`) of `Ω⁻`. -/
def omegaMinusNorth (b : ℝ) : Set (ℝ × ℝ) :=
  omegaMinusSet b ∩ {p | 0 < p.2 ∧ p.1 ^ 2 < b * p.2 ^ 2}
theorem omegaMinusNorth_def (b : ℝ) :
    omegaMinusNorth b = omegaMinusSet b ∩ {p | 0 < p.2 ∧ p.1 ^ 2 < b * p.2 ^ 2} := rfl

/-- Southern branch `Ω⁻_S` (`x₂ < 0`, `x₁² < b x₂²`) of `Ω⁻`. -/
def omegaMinusSouth (b : ℝ) : Set (ℝ × ℝ) :=
  omegaMinusSet b ∩ {p | p.2 < 0 ∧ p.1 ^ 2 < b * p.2 ^ 2}
theorem omegaMinusSouth_def (b : ℝ) :
    omegaMinusSouth b = omegaMinusSet b ∩ {p | p.2 < 0 ∧ p.1 ^ 2 < b * p.2 ^ 2} := rfl

@[simp] theorem mem_omegaMinusEast_iff (b x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ omegaMinusEast b ↔ rhoOnConePoly b x₁ x₂ < 0 ∧
      -x₁ ^ 2 - b * x₂ ^ 2 + 1 < 0 ∧ 0 < x₁ ∧ b * x₂ ^ 2 < x₁ ^ 2 := by
  simp only [omegaMinusEast, mem_inter_iff, mem_omegaMinusSet_iff, mem_ofPred_eq, and_assoc]

@[simp] theorem mem_omegaMinusWest_iff (b x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ omegaMinusWest b ↔ rhoOnConePoly b x₁ x₂ < 0 ∧
      -x₁ ^ 2 - b * x₂ ^ 2 + 1 < 0 ∧ x₁ < 0 ∧ b * x₂ ^ 2 < x₁ ^ 2 := by
  simp only [omegaMinusWest, mem_inter_iff, mem_omegaMinusSet_iff, mem_ofPred_eq, and_assoc]

@[simp] theorem mem_omegaMinusNorth_iff (b x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ omegaMinusNorth b ↔ rhoOnConePoly b x₁ x₂ < 0 ∧
      -x₁ ^ 2 - b * x₂ ^ 2 + 1 < 0 ∧ 0 < x₂ ∧ x₁ ^ 2 < b * x₂ ^ 2 := by
  simp only [omegaMinusNorth, mem_inter_iff, mem_omegaMinusSet_iff, mem_ofPred_eq, and_assoc]

@[simp] theorem mem_omegaMinusSouth_iff (b x₁ x₂ : ℝ) :
    (x₁, x₂) ∈ omegaMinusSouth b ↔ rhoOnConePoly b x₁ x₂ < 0 ∧
      -x₁ ^ 2 - b * x₂ ^ 2 + 1 < 0 ∧ x₂ < 0 ∧ x₁ ^ 2 < b * x₂ ^ 2 := by
  simp only [omegaMinusSouth, mem_inter_iff, mem_omegaMinusSet_iff, mem_ofPred_eq, and_assoc]

private theorem mul_rhoOnConePoly_diag_pos {b x₁ x₂ : ℝ} (hb : 8 ≤ b)
    (hdiag : x₁ ^ 2 = b * x₂ ^ 2) (hbig : 1 ≤ x₁ ^ 2 + b * x₂ ^ 2) :
    0 < b * rhoOnConePoly b x₁ x₂ := by
  have hx2 : b * x₂ ^ 2 = x₁ ^ 2 := hdiag.symm
  rw [show b * rhoOnConePoly b x₁ x₂ = (x₁ ^ 2 + b * (b * x₂ ^ 2) + 1) *
      (b * x₁ ^ 2 + b * x₂ ^ 2 + b) - 2 * b * (-x₁ ^ 2 - b * x₂ ^ 2 + 1) ^ 2 by
    simp only [rhoOnConePoly]; ring, hx2]
  have h12 : 1 / 2 ≤ x₁ ^ 2 := by linarith
  have h14 : 1 / 4 ≤ x₁ ^ 4 := by nlinarith
  have hc2 : 17 ≤ b ^ 2 - 6 * b + 1 := by nlinarith
  have hc1 : 0 < b ^ 2 + 10 * b + 1 := by nlinarith
  nlinarith [show (x₁ ^ 2 + b * x₁ ^ 2 + 1) * (b * x₁ ^ 2 + x₁ ^ 2 + b) -
    2 * b * (-x₁ ^ 2 - x₁ ^ 2 + 1) ^ 2 =
    (b ^ 2 - 6 * b + 1) * x₁ ^ 4 + (b ^ 2 + 10 * b + 1) * x₁ ^ 2 - b by ring]

/-- For `8 ≤ b`, `Ω⁻` splits into the four directional branches `Ω⁻_E`, `Ω⁻_W`, `Ω⁻_N`,
`Ω⁻_S` (`main.tex:662`). -/
theorem omegaMinusSet_eq_four_regions {b : ℝ} (hb : 8 ≤ b) :
    omegaMinusSet b =
      omegaMinusEast b ∪ omegaMinusWest b ∪ omegaMinusNorth b ∪ omegaMinusSouth b := by
  ext ⟨x₁, x₂⟩; refine ⟨fun hp ↦ ?_, fun h ↦ by rcases h with ((h | h) | h) | h <;> exact h.1⟩
  rw [mem_omegaMinusSet_iff] at hp
  rcases lt_trichotomy (b * x₂ ^ 2) (x₁ ^ 2) with hlt | heq | hgt
  · have hx1_sq : 1 / 2 < x₁ ^ 2 := by linarith
    rcases lt_or_gt_of_ne (fun (h0 : x₁ = 0) ↦ by rw [h0] at hx1_sq; norm_num at hx1_sq) with h | h
    · exact Or.inl (Or.inl (Or.inr ((mem_omegaMinusWest_iff b x₁ x₂).2 ⟨hp.1, hp.2, h, hlt⟩)))
    · exact Or.inl (Or.inl (Or.inl ((mem_omegaMinusEast_iff b x₁ x₂).2 ⟨hp.1, hp.2, h, hlt⟩)))
  · exfalso; have hpos := mul_rhoOnConePoly_diag_pos hb heq.symm (by linarith)
    linarith [mul_neg_of_pos_of_neg (by linarith : 0 < b) hp.1]
  · have hx2_sq : 1 / 2 < b * x₂ ^ 2 := by linarith
    rcases lt_or_gt_of_ne (fun (h0 : x₂ = 0) ↦ by rw [h0] at hx2_sq; norm_num at hx2_sq) with h | h
    · exact Or.inr ((mem_omegaMinusSouth_iff b x₁ x₂).2 ⟨hp.1, hp.2, h, hgt⟩)
    · exact Or.inl (Or.inr ((mem_omegaMinusNorth_iff b x₁ x₂).2 ⟨hp.1, hp.2, h, hgt⟩))

/-- The four directional branches of `Ω⁻` are pairwise disjoint. -/
theorem omegaMinus_regions_disjoint (b : ℝ) :
    Disjoint (omegaMinusEast b) (omegaMinusWest b) ∧
      Disjoint (omegaMinusEast b) (omegaMinusNorth b) ∧
      Disjoint (omegaMinusEast b) (omegaMinusSouth b) ∧
      Disjoint (omegaMinusWest b) (omegaMinusNorth b) ∧
      Disjoint (omegaMinusWest b) (omegaMinusSouth b) ∧
      Disjoint (omegaMinusNorth b) (omegaMinusSouth b) := by
  refine ⟨Set.disjoint_left.2 ?_, Set.disjoint_left.2 ?_, Set.disjoint_left.2 ?_,
    Set.disjoint_left.2 ?_, Set.disjoint_left.2 ?_, Set.disjoint_left.2 ?_⟩ <;>
    rintro ⟨x₁, x₂⟩ h1 h2 <;> simp only [mem_omegaMinusEast_iff, mem_omegaMinusWest_iff,
      mem_omegaMinusNorth_iff, mem_omegaMinusSouth_iff] at h1 h2 <;> linarith

/-- `Ω⁻_E` is open. -/
theorem isOpen_omegaMinusEast (b : ℝ) : IsOpen (omegaMinusEast b) :=
  (isOpen_omegaMinusSet b).inter ((isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt (continuous_const.mul (continuous_snd.pow 2)) (continuous_fst.pow 2)))

/-- `Ω⁻_W` is open. -/
theorem isOpen_omegaMinusWest (b : ℝ) : IsOpen (omegaMinusWest b) :=
  (isOpen_omegaMinusSet b).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_const.mul (continuous_snd.pow 2)) (continuous_fst.pow 2)))

/-- `Ω⁻_N` is open. -/
theorem isOpen_omegaMinusNorth (b : ℝ) : IsOpen (omegaMinusNorth b) :=
  (isOpen_omegaMinusSet b).inter ((isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (continuous_fst.pow 2) (continuous_const.mul (continuous_snd.pow 2))))

/-- `Ω⁻_S` is open. -/
theorem isOpen_omegaMinusSouth (b : ℝ) : IsOpen (omegaMinusSouth b) :=
  (isOpen_omegaMinusSet b).inter ((isOpen_lt continuous_snd continuous_const).inter
    (isOpen_lt (continuous_fst.pow 2) (continuous_const.mul (continuous_snd.pow 2))))

private def westEquivEast (b : ℝ) : omegaMinusWest b ≃ₜ omegaMinusEast b where
  toFun p := ⟨(-p.1.1, p.1.2), by
    have := (mem_omegaMinusWest_iff b p.1.1 p.1.2).1 p.2
    rw [mem_omegaMinusEast_iff]; simpa only [rhoOnConePoly, neg_sq, neg_pos]⟩
  invFun p := ⟨(-p.1.1, p.1.2), by
    have := (mem_omegaMinusEast_iff b p.1.1 p.1.2).1 p.2
    rw [mem_omegaMinusWest_iff]; simpa only [rhoOnConePoly, neg_sq, neg_lt_zero]⟩
  left_inv p := Subtype.ext (Prod.ext (neg_neg _) rfl)
  right_inv p := Subtype.ext (Prod.ext (neg_neg _) rfl)
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

private def southEquivNorth (b : ℝ) : omegaMinusSouth b ≃ₜ omegaMinusNorth b where
  toFun p := ⟨(p.1.1, -p.1.2), by
    have := (mem_omegaMinusSouth_iff b p.1.1 p.1.2).1 p.2
    rw [mem_omegaMinusNorth_iff]; simpa only [rhoOnConePoly, neg_sq, neg_pos]⟩
  invFun p := ⟨(p.1.1, -p.1.2), by
    have := (mem_omegaMinusNorth_iff b p.1.1 p.1.2).1 p.2
    rw [mem_omegaMinusSouth_iff]; simpa only [rhoOnConePoly, neg_sq, neg_lt_zero]⟩
  left_inv p := Subtype.ext (Prod.ext rfl (neg_neg _))
  right_inv p := Subtype.ext (Prod.ext rfl (neg_neg _))
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  continuous_invFun := Continuous.subtype_mk (by fun_prop) _

/-- For `0 < b`, the upper `x₂`-apex satisfies `1 < overlineBeta b`. -/
theorem one_lt_overlineBeta {b : ℝ} (hb : 0 < b) : 1 < overlineBeta b := by
  obtain ⟨_, _, hR0, _, hR2, _, _, _, ho2⟩ := beta_radicand_props hb
  set P := b ^ 2 + 4 * b + 1; set R := Real.sqrt (P ^ 2 - 4 * b ^ 2)
  have hgt : 2 * b ^ 2 - P < R := by
    by_cases hsign : 2 * b ^ 2 - P ≤ 0
    · linarith
    · push Not at hsign; refine lt_of_pow_lt_pow_left₀ 2 hR0.le ?_; rw [hR2]; dsimp [P]; nlinarith
  have ho_sq : 1 < overlineBeta b ^ 2 := by
    rw [ho2, one_lt_div (by positivity)]; change 2 * b ^ 2 < P + R; linarith
  exact lt_of_pow_lt_pow_left₀ 2 (overlineBeta_pos hb).le (by linarith)

private theorem rhoOnConePoly_zero_left_factored {b : ℝ} (hb : 0 < b) (y : ℝ) :
    rhoOnConePoly b 0 y =
      -(b ^ 2 * (y ^ 2 - underlineBeta b ^ 2) * (y ^ 2 - overlineBeta b ^ 2)) := by
  obtain ⟨_, _, _, _, hR2, _, hsum, hu2, ho2⟩ := beta_radicand_props hb
  set P := b ^ 2 + 4 * b + 1; set R := Real.sqrt (P ^ 2 - 4 * b ^ 2)
  have hprod : b ^ 2 * (underlineBeta b ^ 2 * overlineBeta b ^ 2) = 1 := by
    rw [hu2, ho2]; field_simp [hb.ne', hsum.ne']
  have hadd : b ^ 2 * (underlineBeta b ^ 2 + overlineBeta b ^ 2) = P := by
    rw [hu2, ho2]; field_simp [hb.ne', hsum.ne']; dsimp only [P] at hR2 ⊢; linear_combination hR2
  rw [rhoOnConePoly_zero_left_eq]; dsimp only [P] at hadd; linear_combination -y ^ 2 * hadd + hprod

/-- Every point `(x, 0)` with `√2 + 1 < x` belongs to `Ω⁻_E`. -/
theorem mem_omegaMinusEast_of_gt (b : ℝ) {x : ℝ} (hx : Real.sqrt 2 + 1 < x) :
    (x, 0) ∈ omegaMinusEast b := by
  have hs1 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  rw [mem_omegaMinusEast_iff, rhoOnConePoly_zero_right]
  exact ⟨by nlinarith [show (Real.sqrt 2 - 1) ^ 2 < x ^ 2 by nlinarith,
    show (Real.sqrt 2 + 1) ^ 2 < x ^ 2 by nlinarith], by nlinarith, by linarith, by nlinarith⟩

/-- Every point `(x, 0)` with `x < -(√2 + 1)` belongs to `Ω⁻_W`. -/
theorem mem_omegaMinusWest_of_lt (b : ℝ) {x : ℝ} (hx : x < -(Real.sqrt 2 + 1)) :
    (x, 0) ∈ omegaMinusWest b := by
  have hmem := mem_omegaMinusEast_of_gt b (by linarith : Real.sqrt 2 + 1 < -x)
  rw [mem_omegaMinusEast_iff] at hmem; rw [mem_omegaMinusWest_iff]
  simpa only [rhoOnConePoly, neg_sq, neg_pos, neg_lt_zero] using hmem

/-- For `1 ≤ b`, every point `(0, y)` with `overlineBeta b < y` belongs to `Ω⁻_N`. -/
theorem mem_omegaMinusNorth_of_gt {b y : ℝ} (hb : 1 ≤ b) (hy : overlineBeta b < y) :
    (0, y) ∈ omegaMinusNorth b := by
  have hb0 : 0 < b := by linarith
  have ho1 := one_lt_overlineBeta hb0; have hu_lt := underlineBeta_lt_overlineBeta hb0
  have hu0 := underlineBeta_pos hb0
  have hpos : 0 < b ^ 2 * (y ^ 2 - underlineBeta b ^ 2) * (y ^ 2 - overlineBeta b ^ 2) :=
    mul_pos (mul_pos (sq_pos_of_pos hb0) (sub_pos.mpr (by nlinarith)))
      (sub_pos.mpr (by nlinarith))
  rw [mem_omegaMinusNorth_iff, rhoOnConePoly_zero_left_factored hb0]
  exact ⟨by linarith, by nlinarith, by linarith, by nlinarith⟩

/-- For `1 ≤ b`, every point `(0, y)` with `y < -overlineBeta b` belongs to `Ω⁻_S`. -/
theorem mem_omegaMinusSouth_of_lt {b y : ℝ} (hb : 1 ≤ b) (hy : y < -overlineBeta b) :
    (0, y) ∈ omegaMinusSouth b := by
  have hmem := mem_omegaMinusNorth_of_gt hb (by linarith : overlineBeta b < -y)
  rw [mem_omegaMinusNorth_iff] at hmem; rw [mem_omegaMinusSouth_iff]
  simpa only [rhoOnConePoly, neg_sq, neg_pos, neg_lt_zero] using hmem

/-- `Ω⁻_E` is unbounded for every `b : ℝ`. -/
theorem not_isBounded_omegaMinusEast (b : ℝ) : ¬ Bornology.IsBounded (omegaMinusEast b) :=
  not_isBounded_of_seq fun R ↦ ⟨(max R 3 + 1, 0), mem_omegaMinusEast_of_gt b
    (by nlinarith [le_max_right R 3, Real.sq_sqrt zero_le_two]),
    le_trans (le_max_left R 3) (le_trans (by linarith) (le_max_of_le_left (le_abs_self _)))⟩

/-- `Ω⁻_W` is unbounded for every `b : ℝ`. -/
theorem not_isBounded_omegaMinusWest (b : ℝ) : ¬ Bornology.IsBounded (omegaMinusWest b) :=
  not_isBounded_of_seq fun R ↦ ⟨(-(max R 3 + 1), 0), mem_omegaMinusWest_of_lt b
    (by nlinarith [le_max_right R 3, Real.sq_sqrt zero_le_two]),
    le_trans (le_max_left R 3) (le_trans (by linarith) (le_max_of_le_left (neg_le_abs _)))⟩

/-- For `1 ≤ b`, `Ω⁻_N` is unbounded. -/
theorem not_isBounded_omegaMinusNorth {b : ℝ} (hb : 1 ≤ b) :
    ¬ Bornology.IsBounded (omegaMinusNorth b) :=
  not_isBounded_of_seq fun R ↦ ⟨(0, max R (overlineBeta b + 1) + 1),
    mem_omegaMinusNorth_of_gt hb (by linarith [le_max_right R (overlineBeta b + 1)]),
    le_trans (le_max_left R (overlineBeta b + 1))
      (le_trans (by linarith) (le_max_of_le_right (le_abs_self _)))⟩

/-- For `1 ≤ b`, `Ω⁻_S` is unbounded. -/
theorem not_isBounded_omegaMinusSouth {b : ℝ} (hb : 1 ≤ b) :
    ¬ Bornology.IsBounded (omegaMinusSouth b) :=
  not_isBounded_of_seq fun R ↦ ⟨(0, -(max R (overlineBeta b + 1) + 1)),
    mem_omegaMinusSouth_of_lt hb (by linarith [le_max_right R (overlineBeta b + 1)]),
    le_trans (le_max_left R (overlineBeta b + 1))
      (le_trans (by linarith) (le_max_of_le_right (neg_le_abs _)))⟩

private theorem rhoOnConePoly_sub_y_nonneg {b x₁ x₂ s : ℝ} (hb : 8 ≤ b)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hcone : b * x₂ ^ 2 ≤ x₁ ^ 2) :
    rhoOnConePoly b x₁ (s * x₂) ≤ rhoOnConePoly b x₁ x₂ := by
  have hdiff : rhoOnConePoly b x₁ x₂ - rhoOnConePoly b x₁ (s * x₂) =
      (1 - s ^ 2) * x₂ ^ 2 * ((b ^ 2 - 4 * b + 1) * x₁ ^ 2 -
        b ^ 2 * (1 + s ^ 2) * x₂ ^ 2 + (b ^ 2 + 4 * b + 1)) := by simp only [rhoOnConePoly]; ring
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h1 : b ^ 2 * (1 + s ^ 2) * x₂ ^ 2 ≤ 2 * (b * x₁ ^ 2) := by nlinarith [sq_nonneg (b * x₂)]
  have h2 : 0 ≤ (b ^ 2 - 6 * b + 1) * x₁ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg x₁)
  nlinarith [show 0 ≤ (1 - s ^ 2) * x₂ ^ 2 by positivity]

private theorem rhoOnConePoly_sub_x_nonneg {b x₁ x₂ s : ℝ} (hb : 8 ≤ b)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hcone : x₁ ^ 2 ≤ b * x₂ ^ 2) :
    rhoOnConePoly b (s * x₁) x₂ ≤ rhoOnConePoly b x₁ x₂ := by
  have hdiff : rhoOnConePoly b x₁ x₂ - rhoOnConePoly b (s * x₁) x₂ =
      (1 - s ^ 2) * x₁ ^ 2 * (-(1 + s ^ 2) * x₁ ^ 2 + (b ^ 2 - 4 * b + 1) * x₂ ^ 2 + 6) := by
    simp only [rhoOnConePoly]; ring
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h1 : (1 + s ^ 2) * x₁ ^ 2 ≤ 2 * (b * x₂ ^ 2) := by nlinarith [sq_nonneg x₁]
  have h2 : 0 ≤ (b ^ 2 - 6 * b + 1) * x₂ ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg x₂)
  nlinarith [show 0 ≤ (1 - s ^ 2) * x₁ ^ 2 by positivity]

private theorem mem_omegaMinusEast_scale_y {b x₁ x₂ s : ℝ} (hb : 8 ≤ b)
    (hp : (x₁, x₂) ∈ omegaMinusEast b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.sqrt 2 + 1 < x₁ ∧ (x₁, s * x₂) ∈ omegaMinusEast b := by
  rw [mem_omegaMinusEast_iff] at hp ⊢; rcases hp with ⟨hrho, hlin, hx1, hcone⟩
  have hfac : rhoOnConePoly b x₁ 0 < 0 := lt_of_le_of_lt
    (by simpa using rhoOnConePoly_sub_y_nonneg hb le_rfl zero_le_one hcone.le) hrho
  have h12 : 1 / 2 < x₁ ^ 2 := by linarith
  have h5 : 5 < 4 * Real.sqrt 2 :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) (by nlinarith [Real.sq_sqrt zero_le_two])
  have hm : (Real.sqrt 2 - 1) ^ 2 < 1 / 2 := by nlinarith [Real.sq_sqrt zero_le_two]
  rw [rhoOnConePoly_zero_right] at hfac
  have hgt : Real.sqrt 2 + 1 < x₁ := lt_of_pow_lt_pow_left₀ 2 hx1.le (by nlinarith)
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hcone_s : b * (s * x₂) ^ 2 < x₁ ^ 2 := by
    rw [show b * (s * x₂) ^ 2 = s ^ 2 * (b * x₂ ^ 2) by ring]
    nlinarith [show 0 ≤ b * x₂ ^ 2 by positivity]
  exact ⟨hgt, (rhoOnConePoly_sub_y_nonneg hb hs0 hs1 hcone.le).trans_lt hrho,
    by nlinarith [Real.sqrt_nonneg 2], hx1, hcone_s⟩

private theorem mem_omegaMinusNorth_scale_x {b x₁ x₂ s : ℝ} (hb : 8 ≤ b)
    (hp : (x₁, x₂) ∈ omegaMinusNorth b) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    overlineBeta b < x₂ ∧ (s * x₁, x₂) ∈ omegaMinusNorth b := by
  rw [mem_omegaMinusNorth_iff] at hp ⊢; rcases hp with ⟨hrho, hlin, hx2, hcone⟩
  have hb0 : 0 < b := by linarith
  have hfac : rhoOnConePoly b 0 x₂ < 0 := lt_of_le_of_lt
    (by simpa using rhoOnConePoly_sub_x_nonneg hb le_rfl zero_le_one hcone.le) hrho
  rw [rhoOnConePoly_zero_left_factored hb0] at hfac
  obtain ⟨_, _, _, _, _, _, hsum, hu2, _⟩ := beta_radicand_props hb0
  have hu_lt : underlineBeta b ^ 2 < 1 / (2 * b) := by
    rw [hu2, div_lt_div_iff₀ hsum (by positivity)]
    change 2 * (2 * b) < 1 * (b ^ 2 + 4 * b + 1 + Real.sqrt _); nlinarith
  have hx2_gt : 1 / (2 * b) < x₂ ^ 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
  have hpref : 0 < b ^ 2 * (x₂ ^ 2 - underlineBeta b ^ 2) :=
    mul_pos (sq_pos_of_pos hb0) (sub_pos.mpr (hu_lt.trans hx2_gt))
  have hgt : overlineBeta b < x₂ := lt_of_pow_lt_pow_left₀ 2 hx2.le <| by
    linarith [pos_of_mul_pos_right (by linarith : 0 < _ * (x₂ ^ 2 - overlineBeta b ^ 2)) hpref.le]
  have ho1 := one_lt_overlineBeta hb0; have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hx2_sq : 1 < x₂ ^ 2 := by nlinarith
  have hcone_s : (s * x₁) ^ 2 < b * x₂ ^ 2 := by
    rw [show (s * x₁) ^ 2 = s ^ 2 * x₁ ^ 2 by ring]; nlinarith [sq_nonneg x₁]
  exact ⟨hgt, (rhoOnConePoly_sub_x_nonneg hb hs0 hs1 hcone.le).trans_lt hrho,
    by nlinarith [sq_nonneg (s * x₁)], hx2, hcone_s⟩

private theorem contractibleSpace_of_two_stage {S : Set (ℝ × ℝ)} {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ S)
    (G : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ)
    (hcont : Continuous fun x : ℝ × ℝ × (ℝ × ℝ) ↦ G x.1 x.2.1 x.2.2)
    (hzero : ∀ p ∈ S, G 1 0 p = p) (hone : ∀ p ∈ S, G 0 1 p = p₀)
    (hmem1 : ∀ p ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, G s 0 p ∈ S)
    (hmem2 : ∀ p ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, G 0 s p ∈ S) : ContractibleSpace S := by
  rw [contractible_iff_id_nullhomotopic]
  let g : unitInterval × S → ℝ × ℝ :=
    fun x ↦ G (max 0 (1 - 2 * (x.1 : ℝ))) (max 0 (2 * (x.1 : ℝ) - 1)) x.2.1
  have hg_mem : ∀ x, g x ∈ S := fun x ↦ by
    have ht0 : (0 : ℝ) ≤ x.1 := x.1.2.1; have ht1 : (x.1 : ℝ) ≤ 1 := x.1.2.2
    rcases le_total (x.1 : ℝ) (1 / 2) with h | h
    · dsimp [g]; rw [max_eq_left (by linarith : 2 * (x.1 : ℝ) - 1 ≤ 0)]
      exact hmem1 _ x.2.2 _ ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
    · dsimp [g]; rw [max_eq_left (by linarith : 1 - 2 * (x.1 : ℝ) ≤ 0)]
      exact hmem2 _ x.2.2 _ ⟨le_max_left _ _, max_le (by norm_num) (by linarith)⟩
  have hg_cont : Continuous g := hcont.comp <|
    (Continuous.max continuous_const (by fun_prop)).prodMk
      ((Continuous.max continuous_const (by fun_prop)).prodMk
        (continuous_subtype_val.comp continuous_snd))
  refine ⟨⟨p₀, hp₀⟩, ⟨{
    toFun := fun x ↦ ⟨g x, hg_mem x⟩, continuous_toFun := hg_cont.subtype_mk hg_mem
    map_zero_left := fun p ↦ Subtype.ext <| by
      change G (max 0 (1 - 2 * 0)) (max 0 (2 * 0 - 1)) p.1 = p.1; norm_num; exact hzero p.1 p.2
    map_one_left := fun p ↦ Subtype.ext <| by
      change G (max 0 (1 - 2 * 1)) (max 0 (2 * 1 - 1)) p.1 = p₀; norm_num; exact hone p.1 p.2 }⟩⟩

/-- For `8 ≤ b`, `Ω⁻_E` is contractible onto `(3, 0)`. -/
theorem contractibleSpace_omegaMinusEast {b : ℝ} (hb : 8 ≤ b) :
    ContractibleSpace (omegaMinusEast b) := by
  have hs2 : Real.sqrt 2 < 2 := Real.sqrt_lt' (by norm_num) |>.2 (by norm_num)
  exact contractibleSpace_of_two_stage
    (mem_omegaMinusEast_of_gt b (by linarith : Real.sqrt 2 + 1 < 3))
    (fun s₁ s₂ p ↦ ((1 - s₂) * p.1 + s₂ * 3, s₁ * p.2)) (by fun_prop)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    (fun p hp s hs ↦ by simpa using (mem_omegaMinusEast_scale_y hb hp hs.1 hs.2).2)
    (fun ⟨_, _⟩ hp s hs ↦ by
      have hx1 := (mem_omegaMinusEast_scale_y hb hp le_rfl zero_le_one).1
      simpa only [zero_mul] using mem_omegaMinusEast_of_gt b <| by
        rcases eq_or_lt_of_le hs.1 with rfl | _; exacts [by simpa using hx1, by nlinarith [hs.2]])

/-- For `8 ≤ b`, `Ω⁻_W` is contractible onto `(-3, 0)`. -/
theorem contractibleSpace_omegaMinusWest {b : ℝ} (hb : 8 ≤ b) :
    ContractibleSpace (omegaMinusWest b) :=
  let _ := contractibleSpace_omegaMinusEast hb; (westEquivEast b).contractibleSpace

/-- For `8 ≤ b`, `Ω⁻_N` is contractible onto `(0, overlineBeta b + 1)`. -/
theorem contractibleSpace_omegaMinusNorth {b : ℝ} (hb : 8 ≤ b) :
    ContractibleSpace (omegaMinusNorth b) :=
  contractibleSpace_of_two_stage
    (mem_omegaMinusNorth_of_gt (by linarith) (by linarith : overlineBeta b < overlineBeta b + 1))
    (fun s₁ s₂ p ↦ (s₁ * p.1, (1 - s₂) * p.2 + s₂ * (overlineBeta b + 1))) (by fun_prop)
    (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
    (fun p hp s hs ↦ by simpa using (mem_omegaMinusNorth_scale_x hb hp hs.1 hs.2).2)
    (fun ⟨_, _⟩ hp s hs ↦ by
      have hx2 := (mem_omegaMinusNorth_scale_x hb hp le_rfl zero_le_one).1
      simpa only [zero_mul] using mem_omegaMinusNorth_of_gt (by linarith) <| by
        rcases eq_or_lt_of_le hs.1 with rfl | _; exacts [by simpa using hx2, by nlinarith [hs.2]])

/-- For `8 ≤ b`, `Ω⁻_S` is contractible onto `(0, -(overlineBeta b + 1))`. -/
theorem contractibleSpace_omegaMinusSouth {b : ℝ} (hb : 8 ≤ b) :
    ContractibleSpace (omegaMinusSouth b) :=
  let _ := contractibleSpace_omegaMinusNorth hb; (southEquivNorth b).contractibleSpace

/-- For `8 ≤ b`, `Ω⁻_E` is simply connected (`main.tex:662`). -/
theorem simplyConnectedSpace_omegaMinusEast {b : ℝ} (hb : 8 ≤ b) :
    SimplyConnectedSpace (omegaMinusEast b) :=
  @SimplyConnectedSpace.ofContractible _ _ (contractibleSpace_omegaMinusEast hb)

/-- For `8 ≤ b`, `Ω⁻_W` is simply connected (`main.tex:662`). -/
theorem simplyConnectedSpace_omegaMinusWest {b : ℝ} (hb : 8 ≤ b) :
    SimplyConnectedSpace (omegaMinusWest b) :=
  @SimplyConnectedSpace.ofContractible _ _ (contractibleSpace_omegaMinusWest hb)

/-- For `8 ≤ b`, `Ω⁻_N` is simply connected (`main.tex:662`). -/
theorem simplyConnectedSpace_omegaMinusNorth {b : ℝ} (hb : 8 ≤ b) :
    SimplyConnectedSpace (omegaMinusNorth b) :=
  @SimplyConnectedSpace.ofContractible _ _ (contractibleSpace_omegaMinusNorth hb)

/-- For `8 ≤ b`, `Ω⁻_S` is simply connected (`main.tex:662`). -/
theorem simplyConnectedSpace_omegaMinusSouth {b : ℝ} (hb : 8 ≤ b) :
    SimplyConnectedSpace (omegaMinusSouth b) :=
  @SimplyConnectedSpace.ofContractible _ _ (contractibleSpace_omegaMinusSouth hb)

/-- For `8 ≤ b`, `Ω⁻_E` is path-connected. -/
theorem isPathConnected_omegaMinusEast {b : ℝ} (hb : 8 ≤ b) :
    IsPathConnected (omegaMinusEast b) :=
  let _ := contractibleSpace_omegaMinusEast hb
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- For `8 ≤ b`, `Ω⁻_W` is path-connected. -/
theorem isPathConnected_omegaMinusWest {b : ℝ} (hb : 8 ≤ b) :
    IsPathConnected (omegaMinusWest b) :=
  let _ := contractibleSpace_omegaMinusWest hb
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- For `8 ≤ b`, `Ω⁻_N` is path-connected. -/
theorem isPathConnected_omegaMinusNorth {b : ℝ} (hb : 8 ≤ b) :
    IsPathConnected (omegaMinusNorth b) :=
  let _ := contractibleSpace_omegaMinusNorth hb
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance

/-- For `8 ≤ b`, `Ω⁻_S` is path-connected. -/
theorem isPathConnected_omegaMinusSouth {b : ℝ} (hb : 8 ≤ b) :
    IsPathConnected (omegaMinusSouth b) :=
  let _ := contractibleSpace_omegaMinusSouth hb
  isPathConnected_iff_pathConnectedSpace.mpr inferInstance

private theorem connectedComponentIn_omegaMinus_helper {b : ℝ} {U V : Set (ℝ × ℝ)} {w : ℝ × ℝ}
    (hU_open : IsOpen U) (hV_open : IsOpen V) (hUV : Disjoint U V) (hU_conn : IsPreconnected U)
    (hw : w ∈ U) (hU_sub : U ⊆ omegaMinusSet b) (hpart : omegaMinusSet b ⊆ U ∪ V) :
    connectedComponentIn (omegaBoundarySet b)ᶜ w = U := by
  refine connectedComponentIn_compl_omegaBoundarySet_eq hU_open
    (((isOpen_omegaPlusSet b).union (isOpen_calCSet b)).union hV_open) ?_ hU_conn hw
    (fun _ hp hbd ↦ (omega_sets_disjoint b).2.1.notMem_of_mem_left (Or.inr (hU_sub hp)) hbd) ?_
  · refine Set.disjoint_left.2 fun _ hp hv ↦ ?_
    rcases hv with (hp' | hc) | hv
    exacts [(omega_sets_disjoint b).1.notMem_of_mem_left hp' (hU_sub hp),
      (omega_sets_disjoint b).2.2.notMem_of_mem_left (Or.inl (Or.inr (hU_sub hp))) hc,
      hUV.notMem_of_mem_left hp hv]
  · intro p hp; rcases omega_compl_subset_three b hp with (hp' | hm) | hc
    exacts [Or.inr (Or.inl (Or.inl hp')), (hpart hm).elim Or.inl (fun hV ↦ Or.inr (Or.inr hV)),
      Or.inr (Or.inl (Or.inr hc))]

/-- For `8 ≤ b`, `Ω⁻_E` is the connected component of `(3, 0)` in `(∂Ω)ᶜ`. -/
theorem connectedComponentIn_omegaBoundarySet_compl_east {b : ℝ} (hb : 8 ≤ b) :
    connectedComponentIn (omegaBoundarySet b)ᶜ (3, 0) = omegaMinusEast b := by
  have hd := omegaMinus_regions_disjoint b
  refine connectedComponentIn_omegaMinus_helper (isOpen_omegaMinusEast b)
    ((isOpen_omegaMinusWest b).union ((isOpen_omegaMinusNorth b).union (isOpen_omegaMinusSouth b)))
    (hd.1.union_right (hd.2.1.union_right hd.2.2.1))
    (isPathConnected_omegaMinusEast hb).isConnected.isPreconnected
    (mem_omegaMinusEast_of_gt b (by nlinarith [Real.sq_sqrt zero_le_two])) (fun _ h ↦ h.1) ?_
  intro p hp; rw [omegaMinusSet_eq_four_regions hb] at hp; simp only [mem_union] at hp ⊢; tauto

/-- For `8 ≤ b`, `Ω⁻_W` is the connected component of `(-3, 0)` in `(∂Ω)ᶜ`. -/
theorem connectedComponentIn_omegaBoundarySet_compl_west {b : ℝ} (hb : 8 ≤ b) :
    connectedComponentIn (omegaBoundarySet b)ᶜ (-3, 0) = omegaMinusWest b := by
  have hd := omegaMinus_regions_disjoint b
  refine connectedComponentIn_omegaMinus_helper (isOpen_omegaMinusWest b)
    ((isOpen_omegaMinusEast b).union ((isOpen_omegaMinusNorth b).union (isOpen_omegaMinusSouth b)))
    (hd.1.symm.union_right (hd.2.2.2.1.union_right hd.2.2.2.2.1))
    (isPathConnected_omegaMinusWest hb).isConnected.isPreconnected
    (mem_omegaMinusWest_of_lt b (by nlinarith [Real.sq_sqrt zero_le_two])) (fun _ h ↦ h.1) ?_
  intro p hp; rw [omegaMinusSet_eq_four_regions hb] at hp; simp only [mem_union] at hp ⊢; tauto

/-- For `8 ≤ b`, `Ω⁻_N` is the connected component of `(0, overlineBeta b + 1)` in `(∂Ω)ᶜ`. -/
theorem connectedComponentIn_omegaBoundarySet_compl_north {b : ℝ} (hb : 8 ≤ b) :
    connectedComponentIn (omegaBoundarySet b)ᶜ (0, overlineBeta b + 1) = omegaMinusNorth b := by
  have hd := omegaMinus_regions_disjoint b
  refine connectedComponentIn_omegaMinus_helper (isOpen_omegaMinusNorth b)
    ((isOpen_omegaMinusEast b).union ((isOpen_omegaMinusWest b).union (isOpen_omegaMinusSouth b)))
    (hd.2.1.symm.union_right (hd.2.2.2.1.symm.union_right hd.2.2.2.2.2))
    (isPathConnected_omegaMinusNorth hb).isConnected.isPreconnected
    (mem_omegaMinusNorth_of_gt (by linarith) (by linarith)) (fun _ h ↦ h.1) ?_
  intro p hp; rw [omegaMinusSet_eq_four_regions hb] at hp; simp only [mem_union] at hp ⊢; tauto

/-- For `8 ≤ b`, `Ω⁻_S` is the connected component of `(0, -(overlineBeta b + 1))` in `(∂Ω)ᶜ`. -/
theorem connectedComponentIn_omegaBoundarySet_compl_south {b : ℝ} (hb : 8 ≤ b) :
    connectedComponentIn (omegaBoundarySet b)ᶜ (0, -(overlineBeta b + 1)) =
      omegaMinusSouth b := by
  have hd := omegaMinus_regions_disjoint b
  refine connectedComponentIn_omegaMinus_helper (isOpen_omegaMinusSouth b)
    ((isOpen_omegaMinusEast b).union ((isOpen_omegaMinusWest b).union (isOpen_omegaMinusNorth b)))
    (hd.2.2.1.symm.union_right (hd.2.2.2.2.1.symm.union_right hd.2.2.2.2.2.symm))
    (isPathConnected_omegaMinusSouth hb).isConnected.isPreconnected
    (mem_omegaMinusSouth_of_lt (by linarith) (by linarith)) (fun _ h ↦ h.1) ?_
  intro p hp; rw [omegaMinusSet_eq_four_regions hb] at hp; simp only [mem_union] at hp ⊢; tauto

/-! #### `Ccal`: unbounded, path-connected, not simply connected component (`main.tex:664`) -/

/-- `(1, 0)` belongs to `Ccal` for every `b : ℝ`. -/
theorem one_zero_mem_calCSet (b : ℝ) : (1, 0) ∈ calCSet b := by
  rw [mem_calCSet_iff, rhoOnConePoly_def]; norm_num

/-- For `8 ≤ b`, `Ccal` is unbounded via `(r, r / √b)` (`main.tex:664`). -/
theorem calCSet_unbounded {b : ℝ} (hb : 8 ≤ b) : ¬ Bornology.IsBounded (calCSet b) :=
  not_isBounded_of_seq fun R ↦ by
    have hb0 : 0 < b := by linarith
    set r := max R 1 + 1; have hr1 : 1 ≤ r := by dsimp [r]; linarith [le_max_right R 1]
    have hdiag : r ^ 2 = b * (r / Real.sqrt b) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hb0.le]; field_simp [hb0.ne']
    exact ⟨(r, r / Real.sqrt b), (mem_calCSet_iff b _ _).2 <|
      pos_of_mul_pos_right (mul_rhoOnConePoly_diag_pos hb hdiag (by nlinarith)) hb0.le,
      le_trans (le_max_left R 1) (le_trans (by linarith) (le_max_of_le_left (le_abs_self r)))⟩

private theorem ellipse_subset_calCSet (b : ℝ) :
    {p : ℝ × ℝ | p.1 ^ 2 + b * p.2 ^ 2 = 1} ⊆ calCSet b := by
  rintro ⟨x₁, x₂⟩ hx; rw [mem_calCSet_iff, rhoOnConePoly]
  rw [show -x₁ ^ 2 - b * x₂ ^ 2 + 1 = 0 by linarith [Set.mem_ofPred_eq ▸ hx]]; norm_num; positivity

private theorem rhoOnConePoly_radial_pos {b u₁ u₂ r c : ℝ} (hr0 : 0 < r) (hc0 : 0 < c)
    (hu : u₁ ^ 2 + b * u₂ ^ 2 = 1) (hr_pos : 0 < rhoOnConePoly b (r * u₁) (r * u₂))
    (hc_lo : min 1 r ≤ c) (hc_hi : c ≤ max 1 r) : 0 < rhoOnConePoly b (c * u₁) (c * u₂) := by
  set A := u₁ ^ 2 + b ^ 2 * u₂ ^ 2; set B := u₁ ^ 2 + u₂ ^ 2
  have hP_eq : ∀ k : ℝ, rhoOnConePoly b (k * u₁) (k * u₂) =
      (A * B - 2) * (k ^ 2) ^ 2 + (A + B + 4) * k ^ 2 - 1 := fun k ↦ by
    calc rhoOnConePoly b (k * u₁) (k * u₂)
        = (1 + k ^ 2 * A) * (1 + k ^ 2 * B) - 2 * (1 - k ^ 2 * (u₁ ^ 2 + b * u₂ ^ 2)) ^ 2 := by
          simp only [rhoOnConePoly, A, B]; ring
      _ = (A * B - 2) * (k ^ 2) ^ 2 + (A + B + 4) * k ^ 2 - 1 := by rw [hu]; ring
  have hP1 : 0 < (A * B - 2) * 1 ^ 2 + (A + B + 4) * 1 - 1 := by
    have h1 := ellipse_subset_calCSet b (show (u₁, u₂) ∈ _ from hu)
    rw [mem_calCSet_iff, ← one_mul u₁, ← one_mul u₂, hP_eq 1] at h1; simpa only [one_pow] using h1
  have hPr : 0 < (A * B - 2) * (r ^ 2) ^ 2 + (A + B + 4) * r ^ 2 - 1 := by rwa [← hP_eq r]
  set s := c ^ 2; set s₁ := min 1 (r ^ 2); set s₂ := max 1 (r ^ 2)
  have hs₁0 : 0 < s₁ := lt_min zero_lt_one (sq_pos_of_pos hr0)
  have hs_lo : s₁ ≤ s :=
    min_le_iff.2 ((min_le_iff.1 hc_lo).imp (fun h ↦ by nlinarith) (fun h ↦ by nlinarith))
  have hs_hi : s ≤ s₂ :=
    le_max_iff.2 ((le_max_iff.1 hc_hi).imp (fun h ↦ by nlinarith) (fun h ↦ by nlinarith))
  have hPs₁ : 0 < (A * B - 2) * s₁ ^ 2 + (A + B + 4) * s₁ - 1 := by
    rcases min_choice 1 (r ^ 2) with h | h <;> dsimp [s₁] <;> rw [h] <;> assumption
  have hPs₂ : 0 < (A * B - 2) * s₂ ^ 2 + (A + B + 4) * s₂ - 1 := by
    rcases max_choice 1 (r ^ 2) with h | h <;> dsimp [s₂] <;> rw [h] <;> assumption
  rw [hP_eq c]; change 0 < (A * B - 2) * s ^ 2 + (A + B + 4) * s - 1
  by_cases ha : A * B - 2 ≤ 0
  · rcases eq_or_lt_of_le (hs_lo.trans hs_hi) with h_eq | h_lt
    · rw [show s = s₁ from le_antisymm (hs_hi.trans h_eq.symm.le) hs_lo]; exact hPs₁
    · have hid : (s₂ - s₁) * ((A * B - 2) * s ^ 2 + (A + B + 4) * s - 1) =
          (s₂ - s) * ((A * B - 2) * s₁ ^ 2 + (A + B + 4) * s₁ - 1) +
          (s - s₁) * ((A * B - 2) * s₂ ^ 2 + (A + B + 4) * s₂ - 1) -
          (A * B - 2) * (s₂ - s) * (s - s₁) * (s₂ - s₁) := by ring
      have hpos_sum : 0 < (s₂ - s) * ((A * B - 2) * s₁ ^ 2 + (A + B + 4) * s₁ - 1) +
          (s - s₁) * ((A * B - 2) * s₂ ^ 2 + (A + B + 4) * s₂ - 1) := by
        rcases eq_or_lt_of_le hs_lo with h1 | h1
        · rw [← h1, sub_self, zero_mul, add_zero]; exact mul_pos (sub_pos.mpr h_lt) hPs₁
        · linarith [mul_pos (sub_pos.mpr h1) hPs₂, mul_nonneg (sub_nonneg.mpr hs_hi) hPs₁.le]
      have hconc : 0 ≤ -(A * B - 2) * (s₂ - s) * (s - s₁) * (s₂ - s₁) :=
        mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hs_hi))
          (sub_nonneg.mpr hs_lo)) (sub_nonneg.mpr h_lt.le)
      exact pos_of_mul_pos_right (by linarith) (sub_pos.mpr h_lt).le
  · push Not at ha
    have hid : s₁ * ((A * B - 2) * s ^ 2 + (A + B + 4) * s - 1) =
        s * ((A * B - 2) * s₁ ^ 2 + (A + B + 4) * s₁ - 1) +
        (s - s₁) + (A * B - 2) * (s - s₁) * s₁ * s := by ring
    have hs0 : 0 < s := sq_pos_of_pos hc0
    have hrem : 0 ≤ (A * B - 2) * (s - s₁) * s₁ * s :=
      mul_nonneg (mul_nonneg (mul_nonneg ha.le (sub_nonneg.mpr hs_lo)) hs₁0.le) hs0.le
    exact pos_of_mul_pos_right (by linarith [mul_pos hs0 hPs₁, sub_nonneg.mpr hs_lo]) hs₁0.le

/-- For `0 < b`, `Ccal` is path-connected (`main.tex:664`). -/
theorem isPathConnected_calCSet {b : ℝ} (hb : 0 < b) : IsPathConnected (calCSet b) := by
  refine ⟨(1, 0), one_zero_mem_calCSet b, ?_⟩
  have h_ellipse : ∀ u₁ u₂ : ℝ, u₁ ^ 2 + b * u₂ ^ 2 = 1 → JoinedIn (calCSet b) (1, 0) (u₁, u₂) := by
    intro u₁ u₂ hu; set z : ℂ := ⟨u₁, Real.sqrt b * u₂⟩
    have hnorm : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := Complex.normSq_eq_norm_sq z ▸ by
        simp only [z, Complex.normSq_mk]; nlinarith [Real.sq_sqrt hb.le]
      nlinarith [norm_nonneg z]
    have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
    set θ := Complex.arg z
    have hcos : Real.cos θ = u₁ := by simpa [hnorm] using Complex.cos_arg hz
    have hsin : Real.sin θ = Real.sqrt b * u₂ := by simpa [hnorm] using Complex.sin_arg z
    refine ⟨{
      toFun := fun t ↦ (Real.cos ((t : ℝ) * θ), Real.sin ((t : ℝ) * θ) / Real.sqrt b)
      source' := by simp
      target' := Prod.ext (by simp [hcos]) (by simp [hsin, (Real.sqrt_pos.mpr hb).ne'])
      continuous_toFun := by fun_prop }, fun t ↦ ellipse_subset_calCSet b ?_⟩
    change Real.cos ((t : ℝ) * θ) ^ 2 + b * (Real.sin ((t : ℝ) * θ) / Real.sqrt b) ^ 2 = 1
    rw [div_pow, Real.sq_sqrt hb.le, mul_div_cancel₀ _ hb.ne', Real.cos_sq_add_sin_sq]
  intro ⟨x₁, x₂⟩ hx
  have hx_pos := (mem_calCSet_iff b x₁ x₂).1 hx
  have hne : (x₁, x₂) ≠ (0, 0) := fun h0 ↦ (omega_sets_disjoint b).2.2.notMem_of_mem_right hx
    (Or.inl (Or.inl (h0 ▸ zero_mem_omegaPlusSet b)))
  have hrad_pos : 0 < x₁ ^ 2 + b * x₂ ^ 2 := by
    by_contra hle; push Not at hle; exact hne (Prod.ext
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x₁, sq_nonneg x₂]))
      (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x₁, sq_nonneg x₂])))
  set r := Real.sqrt (x₁ ^ 2 + b * x₂ ^ 2); have hr0 : 0 < r := Real.sqrt_pos.mpr hrad_pos
  set u₁ := x₁ / r; set u₂ := x₂ / r
  have hu : u₁ ^ 2 + b * u₂ ^ 2 = 1 := by
    dsimp [u₁, u₂]; rw [div_pow, div_pow]; field_simp [hr0.ne']
    exact (Real.sq_sqrt hrad_pos.le).symm
  have h_radial : JoinedIn (calCSet b) (u₁, u₂) (x₁, x₂) := by
    refine ⟨{
      toFun := fun t ↦ (((1 - (t : ℝ)) + (t : ℝ) * r) * u₁, ((1 - (t : ℝ)) + (t : ℝ) * r) * u₂)
      source' := by simp
      target' := Prod.ext (by simp [u₁, mul_div_cancel₀ _ hr0.ne'])
        (by simp [u₂, mul_div_cancel₀ _ hr0.ne'])
      continuous_toFun := by fun_prop }, fun t ↦ ?_⟩
    rw [mem_calCSet_iff]; set c : ℝ := (1 - (t : ℝ)) + (t : ℝ) * r
    have hc0 : 0 < c := by
      rcases eq_or_lt_of_le t.2.1 with h0 | h0
      · dsimp [c]; rw [← h0]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos h0 hr0)
    refine rhoOnConePoly_radial_pos hr0 hc0 hu
      (by rwa [mul_div_cancel₀ _ hr0.ne', mul_div_cancel₀ _ hr0.ne']) ?_ ?_
    · rcases le_total 1 r with h | h <;>
        simp only [min_eq_left, min_eq_right, h] <;> nlinarith [t.2.1, t.2.2]
    · rcases le_total 1 r with h | h <;>
        simp only [max_eq_left, max_eq_right, h] <;> nlinarith [t.2.1, t.2.2]
  exact (h_ellipse u₁ u₂ hu).trans h_radial

/-- For `0 < b`, `Ccal` is the connected component of `(1, 0)` in `(∂Ω)ᶜ` (`main.tex:664`). -/
theorem connectedComponentIn_omegaBoundarySet_compl_calC {b : ℝ} (hb : 0 < b) :
    connectedComponentIn (omegaBoundarySet b)ᶜ (1, 0) = calCSet b := by
  refine connectedComponentIn_compl_omegaBoundarySet_eq (isOpen_calCSet b)
    ((isOpen_omegaPlusSet b).union (isOpen_omegaMinusSet b))
    ((omega_sets_disjoint b).2.2.symm.mono_right (fun _ hp ↦ Or.inl hp))
    (isPathConnected_calCSet hb).isConnected.isPreconnected (one_zero_mem_calCSet b)
    (fun _ hc hbd ↦ (omega_sets_disjoint b).2.2.notMem_of_mem_left (Or.inr hbd) hc) ?_
  intro p hp; rcases omega_compl_subset_three b hp with (hp' | hm) | hc
  exacts [Or.inr (Or.inl hp'), Or.inr (Or.inr hm), Or.inl hc]

/-- For `0 < b`, `Ccal` is not simply connected (`main.tex:664`). -/
theorem not_simplyConnectedSpace_calCSet {b : ℝ} (hb : 0 < b) :
    ¬ SimplyConnectedSpace (calCSet b) := by
  intro hsc; have hsqrt_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  let e := AddCircle.homeomorphCircle'
  let ellipsePt (θ : AddCircle (2 * Real.pi)) : calCSet b :=
    ⟨((e θ : ℂ).re, (e θ : ℂ).im / Real.sqrt b), by
      refine ellipse_subset_calCSet b ?_
      change ((e θ : ℂ).re) ^ 2 + b * ((e θ : ℂ).im / Real.sqrt b) ^ 2 = 1
      rw [div_pow, Real.sq_sqrt hb.le, mul_div_cancel₀ _ hb.ne']
      have hns := (e θ).normSq_coe; rwa [Complex.normSq_apply, ← sq, ← sq] at hns⟩
  let ellipseMap : C(AddCircle (2 * Real.pi), calCSet b) :=
    ⟨ellipsePt, continuous_induced_rng.2 <|
      (Complex.continuous_re.comp (continuous_subtype_val.comp e.continuous)).prodMk
      ((Complex.continuous_im.comp (continuous_subtype_val.comp e.continuous)).div_const _)⟩
  let toW : calCSet b → ℂ := fun p ↦ (p.1.1 : ℂ) + ((Real.sqrt b * p.1.2 : ℝ) : ℂ) * Complex.I
  have hw_cont : Continuous toW := by dsimp [toW]; fun_prop
  have hw_ne : ∀ p : calCSet b, toW p ≠ 0 := fun p h0 ↦ by
    have hre : p.1.1 = 0 := by simpa [toW] using congrArg Complex.re h0
    have him : p.1.2 = 0 := by simpa [toW, hsqrt_pos.ne'] using congrArg Complex.im h0
    exact (omega_sets_disjoint b).2.2.notMem_of_mem_right p.2
      (Or.inl (Or.inl ((Prod.ext hre him : p.1 = (0, 0)) ▸ zero_mem_omegaPlusSet b)))
  let toCircle (p : calCSet b) : Circle :=
    ⟨toW p / (‖toW p‖ : ℂ), mem_sphere_zero_iff_norm.2 <| by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr (hw_ne p))]⟩
  let retractMap : C(calCSet b, AddCircle (2 * Real.pi)) :=
    (ContinuousMap.mk e.symm e.symm.continuous).comp ⟨toCircle, continuous_induced_rng.2 <|
      hw_cont.div (Complex.continuous_ofReal.comp hw_cont.norm)
        fun p ↦ Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.mpr (hw_ne p))⟩
  have hretract : ∀ θ : AddCircle (2 * Real.pi), retractMap (ellipseMap θ) = θ := fun θ ↦ by
    set z := e θ
    have hwz : toW (ellipseMap θ) = (z : ℂ) := Complex.ext
      (by simp [toW, ellipseMap, ellipsePt, z])
      (by simp [toW, ellipseMap, ellipsePt, z, mul_div_cancel₀ _ hsqrt_pos.ne'])
    have hcirc : toCircle (ellipseMap θ) = z := Circle.ext <| by
      change toW (ellipseMap θ) / (‖toW (ellipseMap θ)‖ : ℂ) = (z : ℂ)
      rw [hwz, z.norm_coe, Complex.ofReal_one, div_one]
    exact (congrArg e.symm hcirc).trans (e.left_inv θ)
  let γ : Path (ellipseMap 0) (ellipseMap 0) :=
    (AddCircle.zsmulLoop (2 * Real.pi) 0 1).map ellipseMap.continuous
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic γ (Path.refl (ellipseMap 0))
  have h0 : ((0 : ℝ) : AddCircle (2 * Real.pi)) = retractMap (ellipseMap 0) := (hretract 0).symm
  have hhom : Path.Homotopic (AddCircle.zsmulLoop (2 * Real.pi) 0 1)
      (AddCircle.zsmulLoop (2 * Real.pi) 0 0) :=
    ⟨((F.map retractMap).pathCast h0 h0).cast
      (by ext t; exact hretract (AddCircle.zsmulLoop (2 * Real.pi) 0 1 t))
      (by ext t; simp only [Path.cast_coe, Path.map_coe, Path.refl_apply, Function.comp_apply,
        AddCircle.zsmulLoop_apply, zero_smul, zero_add]; exact h0.symm)⟩
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hw := congrArg (AddCircle.windingNumber (p := 2 * Real.pi) (x := (0 : ℝ)))
    (congrArg CategoryTheory.End.of (Quotient.sound hhom) :
      (.of (.mk (AddCircle.zsmulLoop (2 * Real.pi) 0 1)) :
        FundamentalGroup (AddCircle (2 * Real.pi)) (0 : ℝ)) =
      .of (.mk (AddCircle.zsmulLoop (2 * Real.pi) 0 0)))
  rw [AddCircle.windingNumber_zsmulLoop, AddCircle.windingNumber_zsmulLoop] at hw
  exact one_ne_zero hw

end RegionTopology

end Papers.arxiv_2402_16571

end
