module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Kwang Hak Kim, Mamadou Diagne, and Miroslav Krstić,
"Robust Control Barrier Function Design for High Relative Degree Systems:
Application to Unknown Moving Obstacle Collision Avoidance", arXiv:2412.03678
(2024-12-04), https://arxiv.org/abs/2412.03678. Original paper copyright (c)
2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2412_03678.Backstepping
public import Papers.arxiv_2412_03678.UnicycleKinematics

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Source Statement Discrepancies and Machine-Checked Witnesses (`arXiv:2412.03678`)

Machine-checked counterexamples and formalization notes on genuine canonical state, control, and
disturbance spaces for four statement discrepancies in `root.tex`
(`arXiv:2412.03678`):

1. **Unsquared operator norm in `\eqref{Lph}` (line 423)**: links the true Euclidean operator-norm
   identity `‖L_p h₁(z)‖² = 4(x - x_d)² + 4(y - y_d)²` with a safe-interior counterexample to the
   unsquared equality.
2. **Nominal vs. disturbed-chain relative degree in Section 5 / Theorem 1 (`\label{thrm_1}`,
   lines 247, 303–305)**: constructs a smooth `EuclideanSpace ℝ (Fin 2)` system with uniform
   nominal relative degree two everywhere, satisfying `ODE.IsBarrierCandidate`,
   `ODE.HasNonzeroSafeGradient`, `ODE.IsRobustInitialGain`, and `‖d t‖ ≤ M`, where the
   disturbance-regularized term `-M δ₁(x)` cancels the control channel along `x₂ = 1`, leaving
   `L_g h₂(x t) = 0`, `ODE.robustQPFeasibleSet = ∅`, and the closed-loop trajectory exiting the
   safe set.
3. **Simplified bicycle singular locus in Section 6 (lines 350, 440–443)**: constructs an
   initially safe (`h₁ > 0`, `h₂ > 0`) rest configuration `z₀ = (0, 3, 0, 0, 0, 0)` on the
   6-state `ODE.BicycleState` system where `L_g h₂(z₀) = 0`, `ODE.etaTerm < 0`,
   `ODE.robustQPFeasibleSet = ∅`, and the closed-loop trajectory collides (`h₁(z(2)) = -3 < 0`).
4. **Strict inequality in the backstepping chain derivative (proof of Theorem 1, line 318)**:
   shows that for `0 < M` and `0 < ε`, `-c * h x + robustBackstepStep f p M c ε h x` is strictly
   less than the disturbed Lie derivative `L_{f + g u + p d} h(x)` whenever `L_g h(x) = 0` and
   `‖d‖ ≤ M`, so exact equality cannot hold.

## Main declarations

* `ODE.errata_bicycle_Lph_discrepancy`
* `ODE.errata_nominal_relDeg_insufficient_for_robust_chain`
* `ODE.errata_bicycle_singular_locus_infeasible`
* `ODE.strict_chain_ineq_of_pos_eps_pos_distBound`

## Source correspondence

* Specification file: `root.tex` (`arXiv:2412.03678`).
* `\eqref{Lph}` (line 423): `ODE.errata_bicycle_Lph_discrepancy`.
* Section 5 and Theorem 1 (`\label{thrm_1}`, lines 247, 303–305):
  `ODE.errata_nominal_relDeg_insufficient_for_robust_chain`.
* Section 6 (`\label{application}`, lines 350, 440–443):
  `ODE.errata_bicycle_singular_locus_infeasible`.
* Proof of Theorem 1 (`\label{thrm_1}`, line 318):
  `ODE.strict_chain_ineq_of_pos_eps_pos_distBound`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology ODE
open scoped RealInnerProductSpace

namespace Papers.arxiv_2412_03678

/-! ## 1. Unsquared Disturbance Norm Discrepancy (`\eqref{Lph}`) -/

/-- Formalization note on the disturbance Lie-derivative norm for the 6-state simplified bicycle
model: `‖L_p h₁(z)‖^2 = 4(x - x_d)^2 + 4(y - y_d)^2` holds identically, while the unsquared
equality `‖L_p h₁(z)‖ = 4(x - x_d)^2 + 4(y - y_d)^2` fails at the safe interior state
`(1, 0, 0, 0, 0, 0)` with `r = 1 / 2`, where `ODE.IsBarrierCandidate` and
`ODE.HasNonzeroSafeGradient` both hold. -/
theorem errata_bicycle_Lph_discrepancy :
    (∀ (r : ℝ) (z : BicycleState),
      ‖lieDerivMap bicycleP (bicycleH1 r) z‖ ^ 2 =
        4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2) ∧
    (∃ (r : ℝ) (z : BicycleState),
      0 < r ∧ IsBarrierCandidate (bicycleH1 r) ∧ HasNonzeroSafeGradient (bicycleH1 r) ∧
      0 < bicycleH1 r z ∧
      ‖lieDerivMap bicycleP (bicycleH1 r) z‖ = 2 ∧
      4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2 = 4 ∧
      ‖lieDerivMap bicycleP (bicycleH1 r) z‖ ≠
        4 * (z 0 - z 4) ^ 2 + 4 * (z 1 - z 5) ^ 2) := by
  refine ⟨norm_sq_lieDerivMap_bicycleP_bicycleH1, ?_⟩
  rcases not_norm_lieDerivMap_bicycleP_bicycleH1_eq_sq with ⟨hr, hpos, hnorm, hsq, hne⟩
  exact ⟨1 / 2, WithLp.toLp 2 ![1, 0, 0, 0, 0, 0], hr,
    isBarrierCandidate_bicycleH1 hr.ne', hasNonzeroSafeGradient_bicycleH1 hr.ne',
    hpos, hnorm, hsq, hne⟩

/-! ## 2. Nominal vs. Disturbed-Chain Relative Degree Counterexample -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable def e0Vec : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
private noncomputable def e1Vec : E2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
private noncomputable def proj0Map : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
private noncomputable def proj1Map : E2 →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

private lemma proj0Map_e0Vec : proj0Map e0Vec = 1 := by simp [proj0Map, e0Vec]
private lemma proj0Map_e1Vec : proj0Map e1Vec = 0 := by simp [proj0Map, e1Vec]
private lemma proj1Map_e0Vec : proj1Map e0Vec = 0 := by simp [proj1Map, e0Vec]
private lemma proj1Map_e1Vec : proj1Map e1Vec = 1 := by simp [proj1Map, e1Vec]

private lemma norm_e0Vec : ‖e0Vec‖ = 1 := by simp [e0Vec, PiLp.norm_single]

private lemma norm_proj0Map : ‖proj0Map‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change |v.ofLp 0| ≤ 1 * ‖v‖
    simpa only [one_mul, Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
  · have hle := proj0Map.le_opNorm e0Vec
    rw [proj0Map_e0Vec, norm_one, norm_e0Vec, mul_one] at hle
    exact hle

/-- Counterexample showing that uniform nominal relative degree two together with smoothness,
`ODE.IsBarrierCandidate`, `ODE.HasNonzeroSafeGradient`, `ODE.IsRobustInitialGain`, and bounded
disturbance `‖d t‖ ≤ M` does not prevent control-channel cancellation in the robust backstepping
chain: on `EuclideanSpace ℝ (Fin 2)` with `f z = (z 1 - 10) • e₀`, `g z u = (u 1) • e₁`,
`p z d = (z 1 * d 0) • e₀`, `h₁ z = z 0`, `M = 2`, `c = (1, 1 / 100)`, `ε = (3, 1)`, and
`x₀ = 100 • e₀ + e₁`, the robust backstepping barrier satisfies `L_g h₂(x t) = 0`,
`ODE.etaTerm < 0`, and `ODE.robustQPFeasibleSet = ∅` along the entire closed-loop trajectory
`x t = (100 - 11 * t) • e₀ + e₁`, which exits the safe set with `h₁ (x 10) = -10 < 0`. -/
theorem errata_nominal_relDeg_insufficient_for_robust_chain :
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z ↦ (z 1 - 10) • e0
    let g : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).smulRight e1
    let p : EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun z ↦ (z 1) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight e0
    let h₁ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z 0
    let M : ℝ := 2
    let c : ℕ → ℝ := fun | 0 => 1 | _ => 1 / 100
    let ε : ℕ → ℝ := fun | 0 => 3 | _ => 1
    let x₀ : EuclideanSpace ℝ (Fin 2) := (100 : ℝ) • e0 + e1
    let u₀ : EuclideanSpace ℝ (Fin 2) := 0
    let d : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ (-2 : ℝ) • e0
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (100 - 11 * t) • e0 + e1
    (IsBarrierCandidate h₁ ∧ HasNonzeroSafeGradient h₁ ∧
        ContDiff ℝ 2 h₁ ∧ ContDiff ℝ 1 f ∧ ContDiff ℝ 1 p) ∧
      ((∀ z, lieDerivMap g h₁ z = 0) ∧ (∀ z, lieDerivMap g (lieDeriv f h₁) z ≠ 0)) ∧
      (IsRobustInitialGain f p M c ε h₁ 2 x₀ ∧ 0 < c 1 ∧ 0 < M) ∧
      (∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ M) ∧
      (∀ t ∈ Ici (0 : ℝ),
        let h₂ := robustBackstepChain f p M c ε h₁ 1
        lieDerivMap g h₂ (x t) = 0 ∧
        etaTerm f g p M (c 1) (ε 1) h₂ (x t) u₀ < 0 ∧
        robustQPFeasibleSet f g p M (c 1) (ε 1) h₂ (x t) = ∅) ∧
      (x 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt x
            (disturbedControlAffineRHS f g p
              (sRCBFControlLaw f g p M (c 1) (ε 1)
                (robustBackstepChain f p M c ε h₁ 1) (x t) u₀)
              (d t) (x t))
            (Ici 0) t) ∧
      (h₁ (x 10) = -10 ∧ h₁ (x 10) < 0) := by
  intro e0 e1 f g p h₁ M c ε x₀ u₀ d x
  have he0_eq : e0 = e0Vec := rfl
  have he1_eq : e1 = e1Vec := rfl
  have hfderiv₁ : ∀ z : E2, fderiv ℝ h₁ z = proj0Map := fun _ ↦ proj0Map.hasFDerivAt.fderiv
  have hcand : IsBarrierCandidate h₁ := by
    rw [isBarrierCandidate_iff_exists]
    refine ⟨proj0Map.differentiable, ⟨(-1 : ℝ) • e0Vec, ?_⟩, ⟨e0Vec, ?_⟩⟩
    · simp [h₁, e0Vec]
    · simp [h₁, e0Vec]
  have hgrad : HasNonzeroSafeGradient h₁ := fun z _ hzero ↦ by
    have hev : fderiv ℝ h₁ z e0Vec = 0 := by rw [hzero]; rfl
    rw [hfderiv₁] at hev
    simp [proj0Map_e0Vec] at hev
  have hh₁_cd : ContDiff ℝ 2 h₁ := proj0Map.contDiff.of_le le_top
  have hf_cd : ContDiff ℝ 1 f :=
    ((proj1Map.contDiff.sub contDiff_const).smul contDiff_const).of_le le_top
  have hp_cd : ContDiff ℝ 1 p := (proj1Map.contDiff.smul contDiff_const).of_le le_top
  have hlie_g1 : ∀ z : E2, lieDerivMap g h₁ z = 0 := fun z ↦ by
    ext u
    rw [lieDerivMap_apply, hfderiv₁]
    simp [g, he1_eq, e1Vec, proj0Map]
  have hlie_f1 : ∀ z : E2, lieDeriv f h₁ z = proj1Map z - 10 := fun z ↦ by
    rw [lieDeriv_apply, hfderiv₁]
    simp [f, he0_eq, e0Vec, proj0Map, proj1Map]
  have hfderiv_lf1 : ∀ z : E2, fderiv ℝ (lieDeriv f h₁) z = proj1Map := fun z ↦ by
    have hfun : lieDeriv f h₁ = fun w : E2 ↦ proj1Map w - 10 := funext hlie_f1
    rw [hfun]
    exact (proj1Map.hasFDerivAt.sub_const (10 : ℝ)).fderiv
  have hlie_g2_nom : ∀ z : E2, lieDerivMap g (lieDeriv f h₁) z ≠ 0 := fun z hzero ↦ by
    have hev : lieDerivMap g (lieDeriv f h₁) z e1Vec = 0 := by rw [hzero]; rfl
    rw [lieDerivMap_apply, hfderiv_lf1] at hev
    simp [g, he1_eq, e1Vec, proj1Map] at hev
  have hlie_p1 : ∀ z : E2, lieDerivMap p h₁ z = proj1Map z • proj0Map := fun z ↦ by
    ext v
    rw [lieDerivMap_apply, hfderiv₁]
    change proj0Map (z 1 • (proj0Map v • e0)) = z 1 * proj0Map v
    rw [he0_eq, map_smul, map_smul, proj0Map_e0Vec]
    simp
  have hnorm_p1 : ∀ z : E2, ‖lieDerivMap p h₁ z‖ ^ 2 = (z 1) ^ 2 := fun z ↦ by
    rw [hlie_p1, norm_smul, norm_proj0Map, mul_one, Real.norm_eq_abs, sq_abs]
    rfl
  have hreg1 : ∀ z : E2, smoothRegNorm p h₁ (ε 0) z = Real.sqrt (3 + z 1 ^ 2) := fun z ↦ by
    rw [smoothRegNorm_apply, hnorm_p1]
    norm_num [ε]
  have hx0_coord : x₀ 0 = 100 ∧ x₀ 1 = 1 := by
    constructor
    · change proj0Map ((100 : ℝ) • e0 + e1) = 100
      simp [he0_eq, he1_eq, proj0Map_e0Vec, proj0Map_e1Vec]
    · change proj1Map ((100 : ℝ) • e0 + e1) = 1
      simp [he0_eq, he1_eq, proj1Map_e0Vec, proj1Map_e1Vec]
  have hreg1_x0 : smoothRegNorm p h₁ (ε 0) x₀ = 2 := by
    rw [hreg1, hx0_coord.2]
    have h4 : (3 : ℝ) + 1 ^ 2 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hgain : IsRobustInitialGain f p M c ε h₁ 2 x₀ := by
    rw [isRobustInitialGain_iff]
    refine ⟨by simp [h₁, hx0_coord.1], fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [robustBackstepChain_zero, hlie_f1, hreg1_x0]
    have hp1 : proj1Map x₀ = 1 := hx0_coord.2
    have hhx0 : h₁ x₀ = 100 := hx0_coord.1
    rw [hp1, hhx0]
    norm_num [M, c]
  have hd_bound : ∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ M := fun t _ ↦ by
    change ‖(-2 : ℝ) • e0‖ ≤ 2
    rw [he0_eq, norm_smul, Real.norm_of_nonpos (by norm_num), norm_e0Vec]
    norm_num
  have hh₂_eq : ∀ z : E2,
      robustBackstepChain f p M c ε h₁ 1 z =
        proj0Map z + (proj1Map z - 10) - 2 * Real.sqrt (3 + proj1Map z ^ 2) := fun z ↦ by
    rw [robustBackstepChain_succ, robustBackstepChain_zero, robustBackstepStep_apply,
      hlie_f1, hreg1]
    simp [c, M, h₁, proj0Map, proj1Map]
  have hx_coord : ∀ t : ℝ, x t 0 = 100 - 11 * t ∧ x t 1 = 1 := fun t ↦ by
    constructor
    · change proj0Map ((100 - 11 * t) • e0 + e1) = 100 - 11 * t
      simp [he0_eq, he1_eq, proj0Map_e0Vec, proj0Map_e1Vec]
    · change proj1Map ((100 - 11 * t) • e0 + e1) = 1
      simp [he0_eq, he1_eq, proj1Map_e0Vec, proj1Map_e1Vec]
  have hfderiv₂ : ∀ t : ℝ,
      fderiv ℝ (robustBackstepChain f p M c ε h₁ 1) (x t) = proj0Map := fun t ↦ by
    have hfun : robustBackstepChain f p M c ε h₁ 1 =
        fun z ↦ proj0Map z + (proj1Map z - 10) - 2 * Real.sqrt (3 + proj1Map z ^ 2) :=
      funext hh₂_eq
    have hlin : HasFDerivAt (fun z : E2 ↦ proj0Map z + (proj1Map z - 10))
        (proj0Map + proj1Map) (x t) :=
      proj0Map.hasFDerivAt.add (proj1Map.hasFDerivAt.sub_const (10 : ℝ))
    have hrad : HasFDerivAt (fun z : E2 ↦ 3 + proj1Map z ^ 2)
        ((2 * proj1Map (x t)) • proj1Map) (x t) := by
      have hsq : HasFDerivAt (fun z : E2 ↦ proj1Map z ^ 2)
          ((2 * proj1Map (x t)) • proj1Map) (x t) := by
        convert proj1Map.hasFDerivAt.pow 2 using 2
        simp [nsmul_eq_mul]
      exact hsq.const_add 3
    have hrad_ne : 3 + proj1Map (x t) ^ 2 ≠ 0 := by positivity
    have hsqrt : HasFDerivAt (fun z : E2 ↦ Real.sqrt (3 + proj1Map z ^ 2))
        ((1 / (2 * Real.sqrt (3 + proj1Map (x t) ^ 2))) • ((2 * proj1Map (x t)) • proj1Map))
        (x t) :=
      hrad.sqrt hrad_ne
    have hcomb := hlin.sub (hsqrt.const_mul (2 : ℝ))
    have hsqrt_val : Real.sqrt (3 + proj1Map (x t) ^ 2) = 2 := by
      have hx1 : proj1Map (x t) = 1 := (hx_coord t).2
      rw [hx1]
      have h4 : (3 : ℝ) + 1 ^ 2 = 2 ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by norm_num)]
    have hder_eq : (proj0Map + proj1Map) -
        (2 : ℝ) • ((1 / (2 * Real.sqrt (3 + proj1Map (x t) ^ 2))) •
          ((2 * proj1Map (x t)) • proj1Map)) = proj0Map := by
      ext v
      have hx1 : proj1Map (x t) = 1 := (hx_coord t).2
      rw [hsqrt_val, hx1]
      simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hfun]
    exact (hder_eq ▸ hcomb).fderiv
  have hlie_g2 : ∀ t : ℝ,
      lieDerivMap g (robustBackstepChain f p M c ε h₁ 1) (x t) = 0 := fun t ↦ by
    ext u
    rw [lieDerivMap_apply, hfderiv₂ t]
    simp [g, he1_eq, e1Vec, proj0Map]
  have hlie_f2 : ∀ t : ℝ,
      lieDeriv f (robustBackstepChain f p M c ε h₁ 1) (x t) = -9 := fun t ↦ by
    rw [lieDeriv_apply, hfderiv₂ t]
    change proj0Map (((x t) 1 - 10) • e0) = -9
    rw [he0_eq, map_smul, smul_eq_mul, proj0Map_e0Vec, (hx_coord t).2]
    norm_num
  have hnorm_p2 : ∀ t : ℝ,
      ‖lieDerivMap p (robustBackstepChain f p M c ε h₁ 1) (x t)‖ = 1 := fun t ↦ by
    have heq : lieDerivMap p (robustBackstepChain f p M c ε h₁ 1) (x t) = proj0Map := by
      ext v
      rw [lieDerivMap_apply, hfderiv₂ t]
      change proj0Map ((x t 1) • (proj0Map v • e0)) = proj0Map v
      rw [he0_eq, map_smul, map_smul, proj0Map_e0Vec, (hx_coord t).2]
      simp
    rw [heq, norm_proj0Map]
  have hreg2 : ∀ t : ℝ,
      smoothRegNorm p (robustBackstepChain f p M c ε h₁ 1) (ε 1) (x t) = Real.sqrt 2 :=
    fun t ↦ by
      rw [smoothRegNorm_apply, hnorm_p2 t]
      norm_num [ε]
  have hh₂_xt : ∀ t : ℝ, robustBackstepChain f p M c ε h₁ 1 (x t) = 87 - 11 * t := fun t ↦ by
    rw [hh₂_eq]
    have hx0' : proj0Map (x t) = 100 - 11 * t := (hx_coord t).1
    have hx1' : proj1Map (x t) = 1 := (hx_coord t).2
    rw [hx0', hx1']
    have h4 : (3 : ℝ) + 1 ^ 2 = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
    ring
  have heta : ∀ t ∈ Ici (0 : ℝ),
      etaTerm f g p M (c 1) (ε 1) (robustBackstepChain f p M c ε h₁ 1) (x t) u₀ < 0 :=
    fun t ht ↦ by
      rw [etaTerm_apply, hlie_f2 t, hlie_g2 t, zero_apply, hreg2 t, hh₂_xt t]
      have ht0 : 0 ≤ t := mem_Ici.mp ht
      have hc1 : c 1 = 1 / 100 := rfl
      rw [hc1]
      nlinarith [Real.sqrt_nonneg 2]
  have hfeas_empty : ∀ t ∈ Ici (0 : ℝ),
      robustQPFeasibleSet f g p M (c 1) (ε 1) (robustBackstepChain f p M c ε h₁ 1) (x t) = ∅ :=
    fun t ht ↦
      robustQPFeasibleSet_eq_empty_of_lieDerivMap_eq_zero (hlie_g2 t) (heta t ht)
  have hx0_eq : x 0 = x₀ := by
    simp [x, x₀]
  have hode : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt x
        (disturbedControlAffineRHS f g p
          (sRCBFControlLaw f g p M (c 1) (ε 1)
            (robustBackstepChain f p M c ε h₁ 1) (x t) u₀)
          (d t) (x t))
        (Ici 0) t := fun t ht ↦ by
    have hlaw :
        sRCBFControlLaw f g p M (c 1) (ε 1)
          (robustBackstepChain f p M c ε h₁ 1) (x t) u₀ = 0 := by
      rw [sRCBFControlLaw_of_neg (heta t ht)]
      have hdual :
          lieDerivDual g (robustBackstepChain f p M c ε h₁ 1) (x t) = 0 :=
        (lieDerivDual_eq_zero_iff _ _ _).mpr (hlie_g2 t)
      rw [hdual, smul_zero, sub_zero]
    have hrhs :
        disturbedControlAffineRHS f g p 0 (d t) (x t) = (-11 : ℝ) • e0Vec := by
      rw [disturbedControlAffineRHS_apply]
      have hg0 : g (x t) 0 = 0 := (g (x t)).map_zero
      have hf_val : f (x t) = (-9 : ℝ) • e0Vec := by
        change ((x t) 1 - 10) • e0 = (-9 : ℝ) • e0Vec
        rw [he0_eq, (hx_coord t).2]
        norm_num
      have hp_val : p (x t) (d t) = (-2 : ℝ) • e0Vec := by
        change (x t 1) • (proj0Map (d t) • e0) = (-2 : ℝ) • e0Vec
        have hd0 : proj0Map (d t) = -2 := by
          change proj0Map ((-2 : ℝ) • e0) = -2
          rw [he0_eq, map_smul, smul_eq_mul, proj0Map_e0Vec]
          norm_num
        rw [he0_eq, (hx_coord t).2, hd0, one_smul]
      rw [hf_val, hg0, hp_val, add_zero, ← add_smul]
      norm_num
    rw [hlaw, hrhs]
    have hcoeff : HasDerivAt (fun s : ℝ ↦ 100 - 11 * s) (-11) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 100 + -(11 * s)) (-11) t := by
        simpa using ((hasDerivAt_id t).const_mul 11).neg.const_add (100 : ℝ)
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by ring)
    have hx_deriv : HasDerivAt x ((-11 : ℝ) • e0Vec) t :=
      (hcoeff.smul_const e0Vec).add_const e1Vec
    exact hx_deriv.hasDerivWithinAt
  refine ⟨⟨hcand, hgrad, hh₁_cd, hf_cd, hp_cd⟩, ⟨hlie_g1, hlie_g2_nom⟩,
    ⟨hgain, by norm_num [c], by norm_num [M]⟩, hd_bound,
    fun t ht ↦ ⟨hlie_g2 t, heta t ht, hfeas_empty t ht⟩, ⟨hx0_eq, hode⟩, ?_⟩
  have h10 : h₁ (x 10) = -10 := by
    change (x 10) 0 = -10
    rw [(hx_coord 10).1]
    norm_num
  exact ⟨h10, by linarith⟩

/-! ## 3. Simplified Bicycle Singular Locus Counterexample -/

/-- Counterexample on the 6-state `ODE.BicycleState` system (`r = 2`, `M = 1`, `c₁ = 2`, `c₂ = 1`,
`ε₁ = ε₂ = 1 / 100`): starting at the safe rest state `z₀ = (0, 3, 0, 0, 0, 0)` where
`h₁(z₀) = 5 > 0`, `ODE.IsRobustInitialGain` holds, and `h₂(z₀) > 0`, the control authority
`L_g h₂` vanishes along the entire trajectory `z t = (0, 3, 0, 0, 0, t)` under constant obstacle
velocity `d _ = (0, 1)`. At `z₀`, `ODE.etaTerm < 0` and `ODE.robustQPFeasibleSet = ∅`, and the
closed-loop trajectory leaves the safe set with `h₁ (z 2) = -3 < 0`. -/
theorem errata_bicycle_singular_locus_infeasible :
    let r : ℝ := 2
    let M : ℝ := 1
    let c : ℕ → ℝ := fun | 0 => 2 | _ => 1
    let ε : ℕ → ℝ := fun _ => 1 / 100
    let z₀ : BicycleState := WithLp.toLp 2 ![0, 3, 0, 0, 0, 0]
    let u₀ : PlanarCtrl := 0
    let d : ℝ → PlanarDist := fun _ ↦ WithLp.toLp 2 ![0, 1]
    let z : ℝ → BicycleState := fun t ↦ WithLp.toLp 2 ![0, 3, 0, 0, 0, t]
    let h₂ : BicycleState → ℝ := bicycleH2 r M (c 0) (ε 0)
    (IsBarrierCandidate (bicycleH1 r) ∧ HasNonzeroSafeGradient (bicycleH1 r) ∧
        0 < bicycleH1 r z₀ ∧
        IsRobustInitialGain bicycleF bicycleP M c ε (bicycleH1 r) 2 z₀ ∧
        0 < c 1 ∧ 0 < h₂ z₀ ∧
        robustBackstepChain bicycleF bicycleP M c ε (bicycleH1 r) 1 = h₂) ∧
      (∀ t ∈ Ici (0 : ℝ), ‖d t‖ ≤ M) ∧
      (lieDerivMap bicycleG h₂ z₀ = 0 ∧
        etaTerm bicycleF bicycleG bicycleP M (c 1) (ε 1) h₂ z₀ u₀ < 0 ∧
        robustQPFeasibleSet bicycleF bicycleG bicycleP M (c 1) (ε 1) h₂ z₀ = ∅) ∧
      (z 0 = z₀ ∧
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt z
            (disturbedControlAffineRHS bicycleF bicycleG bicycleP
              (sRCBFControlLaw bicycleF bicycleG bicycleP M (c 1) (ε 1) h₂ (z t) u₀)
              (d t) (z t))
            (Ici 0) t) ∧
        bicycleH1 r (z 2) = -3 ∧ bicycleH1 r (z 2) < 0) := by
  intro r M c ε z₀ u₀ d z h₂
  have hz₀_coords :
      z₀ 0 = 0 ∧ z₀ 1 = 3 ∧ z₀ 2 = 0 ∧ z₀ 3 = 0 ∧ z₀ 4 = 0 ∧ z₀ 5 = 0 := by
    simp [z₀]
  have hh₁_z₀ : bicycleH1 r z₀ = 5 := by
    rw [bicycleH1_apply, hz₀_coords.1, hz₀_coords.2.1, hz₀_coords.2.2.2.2.1,
      hz₀_coords.2.2.2.2.2]
    norm_num [r]
  have hδ₁_eq : bicycleDelta1 (ε 0) z₀ = Real.sqrt (3601 / 100) := by
    rw [bicycleDelta1_apply, hz₀_coords.1, hz₀_coords.2.1, hz₀_coords.2.2.2.2.1,
      hz₀_coords.2.2.2.2.2]
    norm_num [ε]
  have hδ₁_gt6 : 6 < bicycleDelta1 (ε 0) z₀ := by
    rw [hδ₁_eq]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hδ₁_lt7 : bicycleDelta1 (ε 0) z₀ < 7 := by
    rw [hδ₁_eq]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgain : IsRobustInitialGain bicycleF bicycleP M c ε (bicycleH1 r) 2 z₀ := by
    rw [isRobustInitialGain_iff]
    refine ⟨by linarith, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := by omega
    subst hk0
    rw [robustBackstepChain_zero, lieDeriv_bicycleF_bicycleH1,
      smoothRegNorm_bicycleP_bicycleH1, hh₁_z₀, hz₀_coords.2.2.1]
    have hc0 : c 0 = 2 := rfl
    have hM : M = 1 := rfl
    have hε0_val : ε 0 = 1 / 100 := rfl
    rw [hc0, hM, hε0_val]
    refine max_lt (by norm_num) ?_
    simp only [mul_zero, zero_mul, add_zero, neg_zero, zero_add, one_mul]
    linarith [hδ₁_lt7]
  have hh₂_val : h₂ z₀ = 10 - bicycleDelta1 (ε 0) z₀ := by
    rw [show h₂ = bicycleH2 r M (c 0) (ε 0) from rfl, bicycleH2_apply, hh₁_z₀,
      hz₀_coords.2.2.1]
    norm_num [M, c]
  have hh₂_pos : 0 < h₂ z₀ := by linarith [hδ₁_lt7]
  have hh₂_lt4 : h₂ z₀ < 4 := by linarith [hδ₁_gt6]
  have hh₂_chain : robustBackstepChain bicycleF bicycleP M c ε (bicycleH1 r) 1 = h₂ := by
    ext w
    rw [robustBackstepChain_succ, robustBackstepChain_zero, robustBackstepStep_apply,
      ← bicycleH2_eq]
  have hd_norm : ∀ t : ℝ, ‖d t‖ = 1 := fun t ↦ by
    have hsq : ‖d t‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [d]
    nlinarith [norm_nonneg (d t)]
  have hlie_g_zt : ∀ t : ℝ, lieDerivMap bicycleG h₂ (z t) = 0 := fun t ↦ by
    rw [show h₂ = bicycleH2 r M (c 0) (ε 0) from rfl,
      lieDerivMap_bicycleG_bicycleH2_eq_zero_iff r M (c 0) (by norm_num [ε]) (z t)]
    right
    refine ⟨by simp [z], ?_⟩
    have hz04 : z t 0 - z t 4 = 0 := by simp [z]
    have hz3 : z t 3 = 0 := by simp [z]
    rw [hz04, hz3, zero_mul, Real.sin_zero, mul_zero, add_zero]
  have hlie_g_z₀ : lieDerivMap bicycleG h₂ z₀ = 0 := by
    simpa [z, z₀] using hlie_g_zt 0
  have heta_z₀ : etaTerm bicycleF bicycleG bicycleP M (c 1) (ε 1) h₂ z₀ u₀ < 0 := by
    have hε0 : 0 < ε 0 := by norm_num [ε]
    have hlf : lieDeriv bicycleF h₂ z₀ = 0 := by
      rw [show h₂ = bicycleH2 r M (c 0) (ε 0) from rfl,
        lieDeriv_bicycleF_bicycleH2 r M (c 0) hε0 z₀, hz₀_coords.2.2.1]
      ring
    have hlg : lieDerivMap bicycleG h₂ z₀ u₀ = 0 := by
      rw [hlie_g_z₀, zero_apply]
    let d₁ : PlanarDist := WithLp.toLp 2 ![0, 1]
    have hd₁_norm : ‖d₁‖ = 1 := hd_norm 0
    have hlp_d₁ :
        lieDerivMap bicycleP h₂ z₀ d₁ = (4 / bicycleDelta1 (ε 0) z₀ - 4) * 3 := by
      rw [show h₂ = bicycleH2 r M (c 0) (ε 0) from rfl,
        lieDerivMap_bicycleP_bicycleH2_apply r M (c 0) hε0 z₀ d₁]
      rw [hz₀_coords.1, hz₀_coords.2.1, hz₀_coords.2.2.1, hz₀_coords.2.2.2.2.1,
        hz₀_coords.2.2.2.2.2]
      have hd10 : d₁ 0 = 0 := by simp [d₁]
      have hd11 : d₁ 1 = 1 := by simp [d₁]
      rw [hd10, hd11]
      norm_num [M, c]
    have hdiv_lt : 4 / bicycleDelta1 (ε 0) z₀ < 2 / 3 := by
      have h4 := div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) < 6)
        hδ₁_gt6
      linarith
    have hlp_lt : lieDerivMap bicycleP h₂ z₀ d₁ < -10 := by
      rw [hlp_d₁]
      linarith
    have hnorm_lp_gt : 10 < ‖lieDerivMap bicycleP h₂ z₀‖ := by
      have habs := abs_lieDerivMap_le bicycleP h₂ z₀ d₁
      rw [hd₁_norm, mul_one] at habs
      have hneg_abs : -lieDerivMap bicycleP h₂ z₀ d₁ ≤ |lieDerivMap bicycleP h₂ z₀ d₁| :=
        neg_le_abs _
      linarith
    have hreg_gt : 10 < smoothRegNorm bicycleP h₂ (ε 1) z₀ :=
      hnorm_lp_gt.trans_le (norm_lieDerivMap_le_smoothRegNorm bicycleP h₂ (by norm_num [ε]) z₀)
    rw [etaTerm_apply, hlf, hlg]
    have hc1 : c 1 = 1 := rfl
    rw [hc1]
    linarith [hh₂_lt4, hreg_gt]
  have hfeas_empty :
      robustQPFeasibleSet bicycleF bicycleG bicycleP M (c 1) (ε 1) h₂ z₀ = ∅ :=
    robustQPFeasibleSet_eq_empty_of_lieDerivMap_eq_zero hlie_g_z₀ heta_z₀
  have hode : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt z
        (disturbedControlAffineRHS bicycleF bicycleG bicycleP
          (sRCBFControlLaw bicycleF bicycleG bicycleP M (c 1) (ε 1) h₂ (z t) u₀)
          (d t) (z t))
        (Ici 0) t := fun t _ ↦ by
    have hlaw :
        sRCBFControlLaw bicycleF bicycleG bicycleP M (c 1) (ε 1) h₂ (z t) u₀ = 0 := by
      have hdual : lieDerivDual bicycleG h₂ (z t) = 0 :=
        (lieDerivDual_eq_zero_iff _ _ _).mpr (hlie_g_zt t)
      rw [sRCBFControlLaw_apply, hdual, smul_zero, sub_zero, show u₀ = 0 from rfl, ite_id]
    have hrhs :
        disturbedControlAffineRHS bicycleF bicycleG bicycleP 0 (d t) (z t) =
          WithLp.toLp 2 ![0, 0, 0, 0, 0, 1] := by
      ext i
      rw [disturbedControlAffineRHS_apply, bicycleF_apply, bicycleG_apply, bicycleP_apply]
      fin_cases i <;> simp [z, d]
    rw [hlaw, hrhs]
    have hz_eq : z = fun s : ℝ ↦ z₀ + s • WithLp.toLp 2 ![0, 0, 0, 0, 0, 1] := by
      ext s i
      fin_cases i <;> simp [z, z₀]
    have hz_deriv : HasDerivAt z (WithLp.toLp 2 ![0, 0, 0, 0, 0, 1]) t := by
      rw [hz_eq]
      simpa using ((hasDerivAt_id t).smul_const
        (WithLp.toLp 2 ![0, 0, 0, 0, 0, 1] : BicycleState)).const_add z₀
    exact hz_deriv.hasDerivWithinAt
  have hz2_coords : z 2 0 = 0 ∧ z 2 1 = 3 ∧ z 2 4 = 0 ∧ z 2 5 = 2 := by
    simp [z]
  have hz2_eq : bicycleH1 r (z 2) = -3 := by
    rw [bicycleH1_apply, hz2_coords.1, hz2_coords.2.1, hz2_coords.2.2.1, hz2_coords.2.2.2]
    norm_num [r]
  refine ⟨⟨isBarrierCandidate_bicycleH1 (by norm_num [r]),
      hasNonzeroSafeGradient_bicycleH1 (by norm_num [r]),
      by linarith, hgain, by norm_num [c], hh₂_pos, hh₂_chain⟩,
    fun t _ ↦ by rw [hd_norm t], ⟨hlie_g_z₀, heta_z₀, hfeas_empty⟩,
    ⟨by ext i; fin_cases i <;> simp [z, z₀], hode, hz2_eq, by linarith⟩⟩

/-! ## 4. Strict Inequality in the Disturbed Backstepping Derivative -/

/-- Formalization note on the disturbed backstepping derivative inequality: whenever `0 < M`,
`0 < ε`, `L_g h(x) = 0`, and `‖d‖ ≤ M`, the disturbed Lie derivative
`L_{f + g u + p d} h(x)` strictly exceeds `-c * h x + robustBackstepStep f p M c ε h x`. -/
theorem strict_chain_ineq_of_pos_eps_pos_distBound
    {E U W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : E → E} {g : E → U →L[ℝ] E} {p : E → W →L[ℝ] E}
    {M c ε : ℝ} {h : E → ℝ} {x : E} {u : U} {d : W}
    (hM : 0 < M) (hε : 0 < ε) (hg : lieDerivMap g h x = 0) (hd : ‖d‖ ≤ M) :
    -c * h x + robustBackstepStep f p M c ε h x <
      lieDeriv (disturbedControlAffineRHS f g p u d) h x := by
  rw [robustBackstepStep_apply, lieDeriv_disturbedControlAffineRHS, hg, zero_apply, add_zero]
  have hlt : ‖lieDerivMap p h x‖ < smoothRegNorm p h ε x :=
    norm_lieDerivMap_lt_smoothRegNorm p h hε x
  have hmul : M * ‖lieDerivMap p h x‖ < M * smoothRegNorm p h ε x :=
    mul_lt_mul_of_pos_left hlt hM
  have hdist : -(‖lieDerivMap p h x‖ * M) ≤ lieDerivMap p h x d :=
    neg_norm_lieDerivMap_mul_le (p := p) (h := h) hd x
  linarith

end Papers.arxiv_2412_03678
